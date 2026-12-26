import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H2.R1.H3`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3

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
def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 560 z.size))
    let off0 := Nat.shiftLeft 560 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 560 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 560 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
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
lemma reject3_sound {N : Nat} (hN : N ≤ 279) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (560 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 560 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 560 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 560 (g + 2)))
  have ha0 : Bit active0 (560 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (560 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (560 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (560 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (560 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (560 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 560 := lt_of_lt_of_le (by simpa using hx512 : x < 512) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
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


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 279 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 279 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 279 s :=
  branch p h1 h2

/-- Closed for colourings with the prescribed cells `l` whose first `m` reflected pairs disagree. -/
def ClosedP (m : Nat) (l : List (Nat × Bool)) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal 279 c → (∀ q ∈ l, c q.1 = q.2) →
    (∀ j : Nat, j < m → c (128 + j) ≠ c (150 - j)) →
    Fact 279 c true 0 s.1 → Fact 279 c false 0 s.2 → False
lemma up {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (h : ClosedState 279 s) : ClosedP m l s :=
  fun c hn _ _ fr fb => h c hn fr fb
lemma vacT {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (hq : (p, true) ∈ l := by decide) (hp : p < 279 := by decide)
    (hb : s.2.testBit p = true := by decide +kernel) : ClosedP m l s := by
  intro c _ hl _ _ fb
  have h1 : c p = true := hl _ hq
  have h2 : c p = false := fb p hp (by simpa [AtBit, Bit] using hb)
  simp [h1] at h2
lemma vacF {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (hq : (p, false) ∈ l := by decide) (hp : p < 279 := by decide)
    (hb : s.1.testBit p = true := by decide +kernel) : ClosedP m l s := by
  intro c _ hl _ fr _
  have h1 : c p = false := hl _ hq
  have h2 : c p = true := fr p hp (by simpa [AtBit, Bit] using hb)
  simp [h1] at h2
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
lemma pb {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (j : Nat)
    (h1 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 (128 + j)), Nat.lor s.2 (Nat.shiftLeft 1 (150 - j))))
    (h2 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 (150 - j)), Nat.lor s.2 (Nat.shiftLeft 1 (128 + j))))
    (hj : j < m := by decide) : ClosedP m l s := by
  intro c hn hq hne fr fb
  have hd := hne j hj
  cases hl : c (128 + j) with
  | true =>
    have hr : c (150 - j) = false := by cases hr : c (150 - j) <;> simp_all
    exact h1 c hn hq hne (fact_bit fr hl) (fact_bit fb hr)
  | false =>
    have hr : c (150 - j) = true := by cases hr : c (150 - j) <;> simp_all
    exact h2 c hn hq hne (fact_bit fr hr) (fact_bit fb hl)
lemma brp {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedP m l (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) : ClosedP m l s := by
  intro c hn hq hne fr fb
  cases hl : c p with
  | true => exact h1 c hn hq hne (fact_bit fr hl) fb
  | false => exact h2 c hn hq hne fr (fact_bit fb hl)
lemma fact_zero {c : Nat → Bool} {v : Bool} : Fact 279 c v 0 0 := by
  intro x _ h
  simp [AtBit, Bit] at h
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega

/-- Root state for a red first agreement at pair `k` with `c 128` red. -/
def rootT (k : Nat) : Nat × Nat :=
  (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)),
    Nat.lor 0 (Nat.shiftLeft 1 150))
/-- Root state for a blue first agreement at pair `k` with `c 128` red. -/
def rootF (k : Nat) : Nat × Nat :=
  (Nat.lor 0 (Nat.shiftLeft 1 128),
    Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)))
lemma right_blue {c : Nat → Bool} {k : Nat} (hk : 0 < k) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) : c 150 = false := by
  have h := hne 0 hk
  simp only [Nat.add_zero, Nat.sub_zero, h0] at h
  cases hr : c 150 <;> simp_all
lemma useT {k : Nat} {l : List (Nat × Bool)} (hk : 0 < k) (hcl : ClosedP k l (rootT k)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hl : c (128 + k) = true) (hs : c (128 + k) = c (150 - k)) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) (hn : ¬ Goal 279 c) : False := by
  have f1 : Fact 279 c true 0 (rootT k).1 := by
    dsimp only [rootT]
    exact fact_bit (fact_bit (fact_bit fact_zero h0) hl) (hs ▸ hl)
  have f2 : Fact 279 c false 0 (rootT k).2 := by
    dsimp only [rootT]
    exact fact_bit fact_zero (right_blue hk h0 hne)
  exact hcl c hn hq hne f1 f2
lemma useF {k : Nat} {l : List (Nat × Bool)} (hk : 0 < k) (hcl : ClosedP k l (rootF k)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hl : c (128 + k) = false) (hs : c (128 + k) = c (150 - k)) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) (hn : ¬ Goal 279 c) : False := by
  have f1 : Fact 279 c true 0 (rootF k).1 := by
    dsimp only [rootF]
    exact fact_bit fact_zero h0
  have f2 : Fact 279 c false 0 (rootF k).2 := by
    dsimp only [rootF]
    exact fact_bit (fact_bit (fact_bit fact_zero (right_blue hk h0 hne)) hl) (hs ▸ hl)
  exact hcl c hn hq hne f1 f2

set_option maxHeartbeats 0 in
theorem cubeAll :
    ClosedP 4 [(129, false), (130, true), (131, true), (141, true)] (rootF 4) ∧
    ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, true)] (rootF 4) :=
  ⟨(pb 1
(vacF 129)
(pb 2
(pb 3
(brp 141
(up (br 156
(br 169
(br 161
(br 187
(k 7 11 0x1b72de61c5141daa299e5f43dc678bebb2c6855b2eb9814ab78af8cf17d5bccd0d7b1a2fab79fece8b798716f63467b1e16f5f5972f418d264539b632e7f85396f16f65cc309e99734cc68c6ae6679b216a1b6768af98730c1b6af8d318d61c635735e4f5)
(k 8 14 0x29459ade2de6bc8f12e2e61a616a66b1e31e5e90e0d91a6b798637e4f869d6f17d0c3295ab1ab63c364538db60d5f15f0875bd9703aca715f31a66cd930c0e1594cd2cc2e4ae8b319a2de5e8549866d82cd6f31e2fa142bc85a8ed5943b5751975755f33c2de5e86d85eade668d90c1b9e2beb799e2de19a36475abe61b2a7f86c8db0af8ba97963cd30af96a5bc4f42558d36423cc79a6618b784fb1e75830ceb1da3fc6999a1830feaf86bc8f14a30d6f16f61cdb654f507f8b28ff59d790678618ff59d655f443d730be9a636c0f523c9314e61b0e1fe2f2758769790bc92661aca10eb98d4876ae60875cc619915e4cf02746e926618db1a62f23fc5a8c332a67aeac7a8a186067aeac68758c35f41fe6d8cf60d8f18f5cd59))
(br 175
(br 177
(k 8 12 0x36c6bd5d0cb6c59d18f5f4674765af6545f5b51890d6b06ce82d5b16a4c0aca2ba19a31cc3b3a31e6557d1ad175674c797d5bc5f4362beb06c0b22352362ce9810b335ec88b28d7b226755d65c18e8b8da9ad61c18e2cd170cd16a31c6b436d9d61cc35942cabf98130e33ac1867583335955245d4b295d0c31b238465db30ae8ad3fccf1b32959d0619973fc3647899e6684e8b2aba14215a2344e986ce8cd36c36c31cd6997594655811ad2ca654cb3b461c3c59d5f579)
(br 187
(k 8 13 0xbc9910ff674535c50bc9fed68c3aea1d636d8d1975f4304634e119a0ed3fc6196a0de1c2c698e3ac3045a8b498d3845285399a13e14a439d6d58c687098e0fe1c2634c726c73cb79d633d8132c302c68585ab322356ca8d5b0eba95d0b3b56644cbafa1e23b440821d7d3ac0fe29cc09d66d8758b32943b2e89bb1ab2cc5f4a13fd9d2f467414e7594a1c2678a68ceaf26186782849b11e6185099729c5d4c698e7f8bc8a699d50411eb79862f2334a736cd901fcc719a29cdb0cb8aeb565999e1c2698e7819ec6b9e7099601fd7d6acb30b363436ca718d18d2943a58127cae9d6b981c27f8c30a737e6d8e09da3e676cd5b5abc8ce8c08db0a763426cc330ebc8c084abaa3ac548cd3b54d0c48c49b6768c3986ba86acc69b619a7f86ad753b59518d0c69b6b986a4db1bb6ac664ed5e43fd97574f5)
(br 192
(br 127
(k 7 13 0xa10b31b159c548589d20d961c364e926cc30ce8a1166c394e2ca053bc6569756b41d24e8e119ac68c6b3a0c7384758d90cb9c272a9a1b20e531c6ca9a4caf20509bac199718218e668638c31966c86c8c698e18ebe9d21b20a124cc7395170910ceb9e66cbf8ecb0e2ca5999731c2cc65cc712a1825e8cd6343565988f2ce759da31a3b43ac748679ca3648b0a918d384cd19d5f595)
(k 8 14 0x698c721e61cbeb660c731a49a2e0c39b326cc729430e6588799ec786cd8d2fa534db10f0d324c6c85485099a3658f183161364b79b609d24c6357d31cc30c30b333465824c5998621e4d98e0db31ce53b46cc6d97d19730618a59cad870b3ad58c68bd1955f4e930c14e27c19cc3294674c68d3997534930ad36d7907649f63c19631d7926c19731c931b630c24cc553408f36c4f89709759dab2cced3ac61c61ccb1b30a55e4a718d14eca8c38a736c31c668364a91a62f2638c799aa699d09b2f2ba863b2a38a6546d8cab66c698604f9d66586349b31217926c7593e6383ac9131a31cdb054b12384c33b4f5))
(br 202
(br 127
(k 7 13 0x24204aaca5742445897a275a918d2b62ca56d8732e4585d48b31abcbb22920b55947a98e16626c22cc72f43a4c30e513a6d8599962986182c4c691a166708a6668b78f10ce98d3c4548ae96f394cf0cf1965f85945e9ca6d82a5751971c2c699a4387086785999d32c870a92921625e8e17657d)
(k 8 14 0x4784797a32c538668d927c59830661cba9da1833b49f26cc70638be334db04d9a63643649d0cb9831b23b48f2d43b46d99a11e18323ccb926294c730c2d420411e8792669834d8d36c870ed1b324c24c60ced17f2e6d9b7e12629c60cbc847b863065bdad066b1a31ab094adf9b611e332529975f418e4981fcb317d29cdb14c12a116c7b1a2ea714c7858b1a306be97a2d263cbe97517d634ad2ba18e32c4f86598676876862aea18e568768a76345cd5d0c70fe25cbd10f2942957d36dd90bf87ab1a14ab9b7e0ad126ba9731732ea5297d6ac5fd5b15b63c5745f56965c19a5f5790a55ccbf8beaba2fe1d2295730f55e58d0d992638ad58c69b621e3358f1b35f57579c6343d45e98d196c78db1ab5f56f21ceb))
(k 8 15 0x3048b8bc97531a618c697d2d4634ed1797345fcbc97d6c45e465dab574a08a683d58d5e46356518d574be9c22ea16573d7931a2fa5e5b30749c326c70b0617f594525c32f2cb8c699918d2d2e7b1e0b365d6f14c45cc39492826241c24e8d598d5f579149312504bcb3a18d5e431a708e561d4d19931a5e5650b130e1626183d579356c48658d945d7528425c18d32d972fee185d4bcb3663c3946e897196cbb560db2cc4d8a70cd9971fccb0b2af267bce2ca2fa295ab0b365c7bc7259b32e658bcb1eb790e1c25341673654d61c6c465d870bd2d4c6afa1b231c6198d16a31a6aced5943b4e68769ba3d4ce8c3952ba85fd97575d9)))))
(br 112
(br 217
(k 8 14 0x1c131ab49730b287a98161434e27d65302bca1e07f32c634c73fc43d7361c4ccc38c706caf23b673cdfae630c7699e172334558284ab31c4d8eb0ab10e698cf18687831d8714b32cff5dc0b561cc31560be94524cb50951b661849b0e6989998727c27c23cab3dc7f85e45dd7319c2ac8b0439a619c2d4ab30c2d4ed33c1ee3347593e18d1162ac4daf23b4cf02e5331732d42a57921cd3043b0a19e06d152b4926bc98687b1e1a666c66d790cb5f46fdaf1af0c0af2cd99e30233d7305e4db31c2e6559962f2698b361c61cff0634c71ee558b096560473c3d4c70cb56c678f75cc1b2b28dfae6c393e16569c56cab0a0ab64ccd30b29566d87698d33c2ac698db18133d790679265e4c343d7f)
(br 224
(br 127
(k 7 11 0x5bcd79962de2ce308c09162ca5a850b0e5f82965fc93142b299e18d0caa7a5499618f2f259c8d2fc27a5f96a6c827ccb16516563c2cd7f2ce1dab7b360ad33d4b050996c38c388b8c3916e797e668ae8c697930213e11649acac3864cb319d32cbc8aeab61422d5655fc28a604b2af2179604991af2962cac387ab0276ace30e30e6c8c39ea0a13d4c3b5e30ac08bc8cf09b60d4b5dcc7)
(br 118
(k 6 13 0x7484f8ac95d5fcf518759456cb99671655fd8131c5981dcb516f04589f2ce5ab0e2ba4e8bc9527a863b0261831d7313e63c5fcb784fb1eb29d63020b530d6533c19c1b5870fe0bb94a4f98e33ccb)
(k 8 15 0xbb8c3b0a32a0b916aa28bf27c2e6758b48eb05fb4663579514515c721c5a461d6526c30ebc811ec3a8ab287aade35ab498618d5e4b28b2b320a930c5aad20cb5045a4cf06cad261b7a2e62f2b7b2a2f25a42fc9316565465b0e8985bcb398633c5296919b0c35a421e61b0e49b022e630e4f823cd32ac34c3e8c6956504cf09f19e61ccb0b3ad21b2c3986bbb1e2ca22e15b604c33345048bb0a2fe594b3856985306bb861adece8d7a7a30a0c73d4b2afe055b06bf8b319e2fd7317f196166b9adeaeab22265bc5cd7714d16718d63d4518d2ba6b5771856057915d1735dd9501fcc71b28998f065b1e6057761c1b2c38bc84e97961d0f0b485f90f08f34d871695e49308317e30e47b06c7977043a1e2fd7f0ceb722ee6756917717ec3ade618c397f1955bc31a6caf21965343dc6cb1e18f2849f1132fc30ac68898a15757f0bb93e2265fb0e5bd73504db)))
(br 231
(br 172
(k 7 11 0xd78c68a0933674d91853d435e6c836563674326cdaca2ba30cf55fc186bf8ed6042265dd5d5cc3466756906c8a163430c558bf0d32b59d5045dd330c6b365cced63c5cc3b44599e19e19e3f99623c23cd315d2fc558c08508d923cc35bc6d48b93d04f8ab17e99b3a6fc5a4c31993b567)
(br 127
(k 7 11 0x36c830b552c5bc2d5852f25fcbf04597ec384f8d90cb3ac264db063cb566c284d933c106bb97f31c32c08524c65b3a1266556531c284cd61c5bcbc8534d9049966b2b0e0cd08d3648b16ac797ec681fcb91852a432cb31b60a12cc0b64996a2964599e2f2126bf85aad26bc22c2c6594a136422ca90d91425a85999ac38899951796056f2fc55)
(k 8 16 0x5dd7f21e2c25ccb197e0b192618d24c9b1811133642442348b1132d49309320cc32fc3ac1ea5a8166c292214220c9d18d22cd90a1334c305a9d60f92d424c9d30cd30614a130cab23c43c758cd0eb2fc2fcf70eb32c32d7727c18d2d2ca8b9aee58cb50a10459b22a4604d316943c9330c5e42a4674b544cb18ddaeea099ec7829ac085e58161513167514ae85e5bf27aca8c7ac61562cc638d79871855e49f5dc14249833469b1e30eb397723cbf96f0509b234c1cca92fc306c78c7a1e5dc0f249b0e4f9860c293a53427c528a1634d917732c2fe6382f2bb94263c9f050a265fae6a09b60db3ac3ac9f10f0bb96723cf505aade3b98621e1875e46bd77049b1abf9ea21ec098e3026781b66693e21e638cf5cc1363ac9f0c71ca3f8cf32ced)))
(br 203
(k 7 11 0x19b2e60cb5dd7d0bbafa34c0eb34c930bb906093254d330c5bcbb956c791e31c136639771d605748732d6f5f47f18f18f2846c8bb97d2bab98b99791135f42dec7aee408ae830d8163c5f463d790b55ccaea2658c931632ee31a5f57329466c65859aee1ca5f5812e67699e0d91fc32cb319b15d2ce5dc831b92cac387a816d630f5594674b28935758710635ebb9466382d251859ade5e45a4b7b1a5759b33cff)
(br 80
(k 7 14 0xae96326458cc30deade58c594595132e66357f5f461459d870c32825e45aa2616f18d61d136a58f02ac8f19ec786b4f7306196b78cf36d7706d9b23ac658b197e1b23ac6b4a35bc1465fb0e16561c5e5670a35dcc713d2fa5a83d57909992a2741b4b530ed4b1a7f8c39852f26749e84cce55f42645e5416345a94a1ca1835fcb7aba2ba9e899afa06d3ac638d963423c638c3275590b3a7a30ed687f98f5343fd9d133634674b798f5f581)
(k 8 14 0x15b2e60c531c26d0f19d33d7f2f221e3fd6708f2ee2ba294574db15d3b45cd7d0d963cc50b2b9a2eec29492cc30e63cdb1773b47f97d5e445c604d49da0619ea63d8d4cc605872f2b38da0f5062b0a658cea922fab9ade13a1fe6e87a9655745947a97363467499afabf8674658c54cc32d411632ee5ab1e065ac6be8658bf3fcd398f0cb5dd790878eb31abc91717d4cc5dcb559c8716f2ba0d499b396b7afe594c286c8f52bad78365af5dcb316530a6bd7d0d7aba1fec38588b519e30c47866d591fe598bf5bc266b7afa2ee6358f6743027698d17d4ccd882fcc08b53fd8759d3d))))))
(br 105
(br 203
(k 6 9 0x2ee2de30c2cc3f97a75afa19a28abe99e0eb0e91d6d99790bc97d514c35fc61cf524c65468cca97936647831aca91e11e5bc873ac23c19ef389721d4505a48f73c21d6f5dd8f)
(br 217
(k 8 14 0x1d73d4314748c08c09ea38ea297324c4cd590f528a5645e58156d8f07a90e2cc2665e4ad9ea55843986bba1e1ea30c3d48717736c3d4931bb0c32f456c27aad9d224c4ccf52ac0b55149b1d61694cc499872f27a8d605689d30c9336c2145e8fbb6e36e7a90ec780d67a8db0a2b0e49b1e03d53361d8f5ddaf23c0b55dccd17730ccf07a97731c3ac2f2999861261864bab61d60fa618b329c14e3e8b33d46f1ad12e5d45e581074ab650456d7943c3028797929c3a4bc8c08ce9793d50f4cc8719d17210e10e629d61260875d4c53d45984084d8f551475af213229cdb1fc21cac8598875145643a5816543357933d7f)
(k 8 15 0xbc98607a986a2b0e05ea1ec3b0210f21c1dc2a5951812f4c30b284cb024d8604f930c4ccca859ccaa1e23c930ab5e40c32ad815bc873d42ac24cc319e4f427476c619ea33c16a7a9f21866e90e3ad450a097a191356266438c89852f2b79ea364c30f5040ade2f47c91e5586699ebbb1e0ad30c66860463d795145e5671795bc63c3356f04cadec0b2a0a760447aee7583f8b791e08f6546057f29c66cbfaba1950996056f2fe126b39867a9b613d16f2ea59d3316f574f50322559854ccf5117605770d905d58f23cb38c89815bcbf9ea6185c8ae91e27ac09d218e18629c6695d36c23c9917f30259cbd3ad5908727a2b21269e8d596f36c2cc6586296717d4cd8132a302ac8c796f23c873ac2de4789316f2fe438bb8b797921cdb0c69774cc5a97963c5bc5bcbbab211e2d58f13359d3d3d589)))
(br 98
(k 8 13 0x1326d8574db1b23b5590cf58c11e1811b4bf364564cf0f116a768dd30c2646384689f15b2f21775e46d63463d4d36436ced10e7a8bb8bf0cb17e2de2fcb39b60bd36c5289343cc790e1b2479d60ce9b2ac86ca2618e13e36c36d4d364f5159226678dd0438db17ebf90f0db0db21d6f06da1ebb8478bf63ceb2843648988f2c62c61d28999e19e618b988f043afabf98f3ad9704c9bf1da2ee25c4394e44cdb09995615636dbf1c31b64399619a1866c8eb23c32c0c75dccb3d43d430e7aaee6d87683d4ed31c6d99a17f61c4b9860c712e6da264f861866aee44c5dd6333c6047a8c7867a262f2c0aea30232ac78bfa26b28c098f56c33c6d8539d6b986182acc744c24cdb61c0e92acc71d60eb1fcdb18633d7743db3)
(br 84
(k 8 16 0x2b661cc79673fc5d4b78a68b798f5d4f50768da4f461d672fa654374873fca517f2ce1da368870bc99631e52ccf18d6305745e9ea6d86c8c13fc3fcbf0bf0b936c609d61d6638bb99e4785985358f1fe36ca11173743fd9d32a3b4be86e875afa3b4ceace0eb5bcbb87598f59c1b6b38ed3d53d6046745bd3d0cb31e758a087faba6e87c99e13d61c675952f21feae9ca282374ca8a0b3a53461d3d2f2048942ce8bb96f30e7aaba6da261ee3ac61818e6e8b31b21262e6ca8ab32c76875afa1b232cc31bd7f06597d1b23b57f1fc3ac8f1b30cb19a3b57706caee4d88b8ed58c2ac769861266cd1333c32c5e4768cd13635eb18394b544ccf0873ac1b266c558e933c4b986c786bc6e84b8a7334eb0cb3640eb29ccd1b26187486e8e91bc3d4ed0a31326c861d812f25a4aeb822c659cb481f4e95f41d6ce8e9574bd31c284cd85099b3942f4ed1852ba5f4e90b195d1bc2cd6f6bccf3fd97)
(k 8 13 0x43cc317e33ccb98f364758bb86cab20cf5ddf306caee9eb5e2ee1d68786584f98e30c5f90f5fc39418ebb9b29e8bb8bba7a242bf8ac8ed58cc799e03e9e2678eb0ae9d66e90ece865ca49e218e18ea48bd39417e4f4c319e6c9660c7a266587899e0da6c8679da0b195d5fccb1b263ceb0ed07f8c31b4d93d5790ff07f9ea294c705f5632ba564f133c1fc11e3e58717727cc31661263fc634a531c1867c97e2f2679b207f15931d7f159226126c797e18e2ead79791667f8504ff2ee6045295933ce50bf15d2fabf90f1756bc35e658c765c43d773aca1)))))))
(br 175
(br 122
(br 174
(k 8 15 0x6d96618ecdb862fe13e3858319619160cdb19b16e698658c71b618e628e1b3ab98214c69b60b2b1a5b9a609b2dc6d99aa1b2a1ab1b6a18ed076a86cb8cbb420c73346e9fe60cc30b29d614e4f8c698611e7082d56509530c408619a124cd309513a1da758c50479a65e85bceb2a417a3158d2ec1ecb28e18a727c6199a6d82a46996e0932f4db14e2ec5ecc33741423865c9862cab9870ce12cc24cd331d8b0ceb0605db3a6dae6bb86685d8dd2dc30cc717731230ccb061850b2e24cc7384126638b29765dcbc8caade0bb2dc508cd60cdb58c37e66d692ee5fc2cc61af61673b4668136669d631d9d1b63827099160c05d986c5ad25d4bb97b067567316e099160c27cbbae6d08186d4b16186c89735bd59)
(br 118
(k 8 15 0x17666415a6389d182334664bb30c2ec608cd2f418609f136668c150dad0c7385790c71821821c2304e08dabcb121b630c369ad0c12f581030ea1b66665a12b21966642f4cc8a936d890c328632ac198918e4f86682a5d50ac93ecc9b62e6658c366c16e6684093e09f60ccb06913e6d8335a130c2e5896b5750598971432dcdb18632c175352c69b632cbb04a8810912f44f8b760cb98b3186638628498b72c6638d68950e156cc32d42f427c5e996608468599992dc29cdb0599b6408c30d09865cca193e0e22245c84d9025e99ab285dcc519609f2ca6d8cb2ec6184a8811862b40da4998a11e62440972638624618bb98a758bc9892ea2ea5c98e1ba5d9521832e45b8c309f2ee2dca93354d)
(br 97
(k 8 14 0x684d68d4b2a19a1764f8708d99b233477070b326285d86c8e16cd955e41a638431d210e127d790cfaf2caab636625462d7f2b6ac824c6c8dd67c19750d8d16f5dc63b2a31a2b466af21811f2e999518159c2f42a5951953e4565cd67409d6b4c731a3357956d750d319d16f5dc8d0a19a65e85e4bba8631c4d99a066af2c08c3aee19a19a6cb2aad85dd4330e6e8d48ad8ad99aca987635650971fe1c219a7c98d6741426ad9131a166cb8b4b3a30215231d692f63e58b6cc0fa4d9771ba1d608f754d90f4624c70d91762d2638da09e43c4b8eb1a631d8d0ff5ec9506e97606d26c3e89506d12a5248d1ed19f316316d9b1a37473364634a48f934c1bc34cba9365dca90b38da12a1b58d31c26c5485b8c69b67c949335870e1046867cbb91a369b21b666b5a0da63863a921b331e3fc52826cbb9b231c698ee16ebdbaa334a95e54d)
(k 8 14 0x2cc2cccb0db2ec1f2c09a66241b2598c59a6c6a9a05bb166986cb061b6b1aca1b6316e18bb8534db62cd30d99a64985359160c16e24c5e9d619a598c50d931c2cccb0ce91e33ab98c518d2ccdb09319a1025b9a6ca94e0468409421025b9b234d4d0b73343644e8c515a1d3594a699a654db03646d0e11b60b76ac5d9b242a9a654990b316e1d632c9908513a1766c85b94e132628cd36c638e102ee6ccbb14e6548d15a6d84696e69b1abc8594cb1c22ca698658ce8cd31a7585b9a6bc8658b71d634d750668674ad99a5b9d638418b2f565062dcf5942ca4ab1a5dcb734c2ca12662cad96e698e131c17918a5bab621c6342ed6524ccb654b5))))
(br 112
(br 174
(k 8 13 0x5e4bf959306e199719758c126638b309334c336598d30c5a824985b96328265b2e1d60c727c6354136c27d8370c704374635cd1c96a427c76b42c5a7eb9850cbf8e0ae616aceb2a0bf0c3284eb06d97d284cd18331c2e44d9a616a6347581e57311e33ac198e12a698638d361c9362c65c32c6db061da6186d9a6bb8bd8c58ddb3a5e4c7024da76b4cb9d6166284cd0c5b5265cb558d651432f60932d45b8cb19d2fc1d6d59972cd9518618370c33c594c765c06f60cbf98ed682746d98e2dcc358d49)
(br 190
(k 7 15 0xc68698c6a86d4867aee0b518e49ac6033ced31c2fce515234cca8548ac98e6192661d8101daea98e162728a93322d4935cc15227461ccd30c2f6668c745c59433d735e430c22ccf0c325433d4b30e5a9421775e434d4b19560c366bc99d58c67476ab229ab98549866585ecc30cb986d5863b0618131d171730c4b3e7f8d59bf058b3e7fb66bc859843cc318e2d2c18d36046fd9561d49)
(br 166
(k 8 13 0x17331630249833c63b3e19e19e7f8c7067a96634c399f11acb966d985258332e59cc58c0926316b18284d918a3022cc60d771775cccb0eb2fc24c09379462b02c185c96663af210f16ebc8bcaee0c397e6c8c38b124d8b34c990c733a59c1b624c35631493255810690c7254d962c33ac09a90605ad24d8b1ad65c24d670b309d674639695258703344eb025483e8c08da09d364a906d15249b9e1812a4b106d1b2c68668c097219a50849949274c70c39b6bbaf26183658b0c6872ad261d8b59430e5b8d99860d965cb31a6bb8ea8528e0b16c6ae60d918ecbac6a085b8db2e6062cb95ccc08b9ac66383698a4982e6528a91ca4999e1022ce728c0ae658ccb0c70cd1cab284e87298e334cb2cc274668a930ced)
(br 178
(k 8 16 0xeb1b21b26286296a1b335a6658b2542cc19633d795a43f85e5b31861865b861b1a2c65f96a36630cad8e0b1a758d995b2ee11ec58ccb1a604d32b417e22c63c2cccf0933fc5f96a32e758bb98b34c3ac2ee286e096a1d6c696e32a10abb9a618b2fc699ca4795a2f662c62c619b63fc5a4cab660cb3fc6daee186142758d958c8d67432c698db16f30c15a618c395b244b705b8ff2cc18e6798758c6191613e16658ccf14910a62cbb96319e2c621c772dc2cc5f9fe5a99a0932c4604a10991863166996e1ad18e2dd413ac2dccd374062d8d3324988b2ee58ccf2d46d8b188532c3164984f8930932c426c4998b2dd8306d16a598458b758cc70990932d458824cad32c16331c9310e5982ccc72dc6d85a8b333ce50b312a1dc1b41dcb531c2d48b03c8b18da498953ac31c1dc4796a4898613e1864d85dd432cc27ccb334ed)
(k 7 12 0x35a66819ab186caeebc86cac2186c0b3a166186638694c760c45cd309312a282126cc8f90cdb326cd7962cbb8bcb02b98b98bc99a30c5989d17912615a27cc30cd2cceb04e966564499a66586754116a30c11a3688518135a30ccd0cf1865a8c713abc9420b91432745a4b514a28422c509664a8cd0329862f2628bcb021662d461b5a17e6b4951b40db13a2cd4162c504284c3564f93658d)))))
(br 127
(br 161
(k 8 13 0x2dc5297a32e5bc4b8c185888d594a494e29229cb73345e4335950a7634d90eb0a13742c467cdd52406729ceb2f431acb8ba94a17a479b261824cbd2922d20fe5a83955d18d3b4c119ab285b8a716a6c8b28d91ec2d2728a919a3b4152ae85e9da0ea2f4be8a12d47f2cc3c44a8668ce2d45498631a2f2136285752fac78be8ce8ceb3ecb8cbade5e83346caf2a482d4375971fc63cc5b9e3161b261adeb2916678c78be94e33a618634a0b1e5086a55d17d655490c30c33ac5c86687592e5e866853972728635173525e4c15942ca634a7364db)
(br 177
(k 7 14 0x19d3060bd67461cd962c534bfb021415d4be832aa0b425659d30229a33ac395d60d9118f0d931ea695d65c364c0af209331c1265a9da0b124ce51993046c8be94233432ad686b5bb32a376d0b9a6741ad24c5db76d383b4c71bad48b70c11d52346e86e8c12dc668d96d58b05ab5275450afeb2819e669ca1d22ca6ea2e264142594dd30c3ac74833ac497a728669ba1ca374a957549)
(br 193
(br 73
(k 8 16 0x30245c605792b22ca3746757929a6343ac6398d18967ced0e516a6343b461a9ad882c42d56531af393f6546b43b54d0d96343a4509bac38675751ba54b520f11caa68bc981312366b2b622f25a85e4c73b45d4768dd31a8b83b47d12a6345699d655d50c0b0e316c6ace2b2ae83a4c70ed32c30463831ce91e23749b152618d2861cb11c5ad18b0c716ad4acabe861c6198e08d61c1f473ccf1ba14263aca2c4e515d14e30cbc9d60b531231d65316564468b13b4b7)
(k 7 13 0xd90d919a33aca94e1d232a6c96a1b62ca5f4e51ba8b82f5590e96555d0bb09b16e638638b732ced17532a0cd2f5651962ca5087699d5e417a675955645e4ca9591871595d44eb3a18e6c58d3642f55d0a10a13743744a8c730e6c86d8a932d4d031cdd0bd3c59d0669896a46c5812fa5086caf20f11762a57d3a54930c2a429ccb040996768594b73943ac6187596e6e84c84a8a91ba618e796f30e5b8a69766c84b88b97e11e5d8c336c73))
(br 97
(k 8 14 0x36418ebf8c68d95e41b45b8a95d49309b0a167ca70d92ec3a4ce94109719d31d950ce9656ed7918119a284604ceaea0e96059567d5b2fa2f2594694c09d26743c595524334284659d6136674508950cf62cd91b6152768638a489567425467b166ea9a0dab1a2f2a69b22bace86ca9233a2ec634d92f43646a4c88a4b02302ad942302b38254d9181182458bd19a31d8b3741b42b46e8c116a335650368cd16a459961362a44797a7685298136c564b28bd863d8d6043657906d17aba97d26cae81b57d2baa48ba979292316655653025f4711812fa549d2e98c68598bcb3a59ccb08b1872f4bc8ceb2a16732d8156c56c56c678a732c6906eab61ba30422cf11522d4cb1dc0953754d1815e4ac8535872ea302bcab6508b486eaea5640dd62d4d60413631d4d5e4ca82f2329b5234604dd33a2545bb1a6c8668db0be9426e875b2a34a574e9525c3)
(k 6 9 0x66c6a4cab5619619eac99563c6accb97f2f43b4a68db604394668be97936d4917518e0eb335651b60cb5dc1cabcaca179594ed5340e51d258afa65414ecaacaa487698d31e16ab28e505c9da32cc7505b3)))))
(br 117
(br 97
(k 8 18 0xa5162668a91d218e568dd09515218136c5483a58131d83047b2a1da3a46eb02d98748ad1baa48e78c70c73756324c29cb789314d179594a08a91a46095d14d0c1595ab0bf31e4a811a66a863522a5416745fd492b20cd18a19abc8b9534acb022f2ad9421670f622cbf18319c12a5f8ae2de4395b18124c12e878a908d15214aa199a538c70b11260c64b85c9a62fc152c098e29c29ca51bc19ac08a527cbd0b297a33414e1bcbd15b2b266aee35a14a1bc604bf2f5610bcb3e152bb8955346b4a6921090a8656cac99a32a564951b114e504bd6342dcdd3645bc2cc2349f15b17e2b64f916cf827d9f60c65424d9f2a43626558114a4b821ccd09f234234970a532e4585e8ad916628ce166674bcac629256cbb9632d4cb)
(br 73
(k 8 14 0x25d810bd12e2ca7688d65427eca96a05cb02a6af20c6af2ca8b4b16356bfa820b28d22d2cea8205bb1a46829cb116e568c597f2ea5e95d2faca8a095d56426c53b02698a08b70dd29c2f4c71b21da2ea675415641ba36c658d598a5e4ed6043b45385397a14e6284b8ae97d31c768a736c6948797d0c713edf9961b233a314bd0c532c13e23dbf31cb7655830c0a9a5f456d8d05ca9a18e37e52ab21622ea382a6b36625813b44fc534a50a5565411811490c56044d0c518e282c6863afa5283646bcc597ac68ad0b3316122629da2ea2ea62b3a9fb2a18e65418e6299d05c98e3146fcd31a93758b4fcacabab98534b29da173322ba82f59d17f6b56550459418ec1b5a23d5d17d1da5757914d0ed0dd2dd5d65d63)
(br 109
(k 7 13 0x534c68ce8c5aca19a284628bb94ab998129ca48083334d919f524214ad1432f4be94eca8053b52b2b16a18b2ac604194eceb0632a62c5eb562fe19d60cd5b2aa484f8c699514e31d3f2eeb9aba0ce9421722846e8b198ad9aca15a3a4634a10a56742dc509ba0e662ae631a316a69b217e2e658cb70ca8fe598725732c6b78c596f25c20d83050a7e53863853aea5297aa08594b314e2e620c3785990e31c2cca194e1412cc972f4ed)
(k 8 15 0x6b29db308d2ca768d98a765432d5d05dcd58fed9a820331fc3b443821d6f22c3581f4b910253b36b996660c0ad335730c199aa48a11950815e45497336418a674728ca9521025398160ccb0632cc7305f5af14121c33ac897960c504b7b163199758c16a4286697a152282528cd3745083754131a33abc85e8cd31a5a9b2a185a8c58c5b6631aaca8219b1fc2049919b2d41fdb317956c4ab2a16a0fa25c5f8674bf1ac1fc379665e94919d32d5d19b1491b25a94e6984d8bf01fd432dc2dd835045a814acd90660c3994e037a8229cbd095366a69660b76cc1a42dd790a75742dcb51dac18538b51da418c18ca97319f60cba95d1955e42957729d430cd94e3b4b33341bc538ed0c08a76fc3f95b0a960d7331c0de366204a72ccc18c09ab2b60c1574365411bf2ce76b062cc8332c9f))))
(br 102
(k 8 13 0x16e5740cb27c833b4698b30594ed1e2c19861665e48b8b51da16a29ccb0db60c17a5e55b06d8ce658d930db30698db45cbc95b16a1062cced5cc5f433c2d59d31a5e87698d16ab286d8b29866ca861ca31c2fa595790c7574cf09b30c0ee618cf37432a292bc95d33c659e218e176364a4986574db1650c726c5bc6797a19e618cb3b5630c18b33e414e6c8539e2ca85ec63a2e674e502f4d93c4364db30c05e99ece8c33c55d067867aee27cbd0bd31c29cbd98d18e2dc20c5993e65863463b3a2f6658368bd604c33b559)
(k 8 19 0x76865dad31e3b5415d433c6d865824c52c8b33cb51b607f24c1b649b522dcc73b436462cd49ca5eaca05b98e316b28c8996728cf0c8a8262cd9181196316b29daa68768b79b606d8bc96e7298e0534d2926d498e76aca0b9926768f133c5e43b57332d5d033d8f196c68c49ca1c33955d0d917a31e5cd410872c65dd5d3a45d4c68ba98d2ba2de5999619e196728c72f409331c65aea18b31cbbaba2ea574bb5cced56416abe98f2920ee2846783b96e6e822cf116a658a18c51826d86e9751e219e3c45ca9a6c8b282f4ce9a9332b28cea922caca97918f33aba863aba604930c0aee31cdb0bab3a5285aafa748352aeb3a0b731c2ec6397a11631cb5594c086099676833a3158d29a6c83643645d8c12f58d0d318ebe95d3a432a19508b634cf0c692222c69abace97a33a65814a2ecbd634a69b2788c684a98e031491674f10cf30433d810d296313ac098e5e8368c132ced564c3))))))
(br 160
(br 112
(br 178
(br 127
(k 7 13 0x24ce0ab6116bc832658c9308d3655b61c2c6adafe5bcbf0519ca364284bf0b92ccdb1932962eea185fac61432ad6f14b2de58ca314b1565782e58d17e534d933c5bc6c8614d9284518af32c28c5dcbca26316b1864c930ab5dd5b1635fc1772ad5b09361d9715b4fcc7)
(br 109
(k 7 17 0x2cc364a11462ac7690f15a27c29a3cb1e30617763d432c6478678ccae6614c7866573366c58bbac660d37047aee52c2fd6361c58d7f0ed15ab785e53730e316b78b19b35fdad02ba55aee639872c6365131831835fc6557306ca26c7863cc3b0a32ab997f6cd3f)
(k 8 15 0xfa1dc56cb79d61421f460d4d36457986186186b79a62b65bccb0d98c3ac62b6cb91330cb9861b0650c930c30568dd5dc5dcaf34cab043d131d32e669ab65bc73c6757358c226ad860d9d58c930b9b3a5dcc696350ccf63c0679ca4288b0cb2bc2ee7289534c34cc28950b33ac9106192a3e43e4cf0d3394b52b4177634c3ab658c9f8b98c1ac616375d7763d4d06798b5dcad81222557733d7319d60c65d8530e4fd5d033ca1674c5875b1e50cdd2dc0c33ac698e52861f5bd0eb1a61f4628664d318e36495674394cc867b0a30ace8cc8ccb1a6191a30a0cf62cc2aee69cc18b1afe1997056f27eaeab209f98e5b85b99631658c5fcb198e16abb8a28b5394cf18f0ee3ac4581dcb528c878b197731c32d6f30ced)))
(br 185
(k 8 18 0x63c1426385fc5298e658c79a65585755904e8f22bacb89ba9a614b70c715632ca52bc1da4f85295e15b6345a54d0c58a131c658bf0bf6755d2dd83069b1e049b2e44ccf97931ac798b5342d20dec6a9a31a528ed5dcac831eb095967463d8d18f19d704ccaee33633ec7af2a28ad846b1a16123456b1e58cacb2a18d0d32b55b1ba535851970c72de1a62ac658b35dcd39832dc352675973b4acaba678ac824d8b2ee18eacaba32e2958d45c33ab0863d3f296c68c598f30e33abba9a33aac9630dfa7e32a5ddab09f942c1aba18b6344fd5d5bcdb)
(k 8 15 0x52c18613ac2852b1aac8137314715972dd331feae8c1ac2bb8a5afe19f45c16e99aee65cc1ac60c69852bd77057b1ab78316b0ade4fd691790c35145dd8556c28563061af20c356d771635a54d63c16ebc85dd6917f2c2bc9830ceb06aca9631a5756f18332e5e563043cb701e443ca5674ab31c2dc870c727d7718630667831ca117f2eece9fe18528472833ce55e4698c563d5b32c2c22f25fc2fc67ccf63cc197718f30d5b185564306b097f2f25dc5856f1772de3e45dd8556433c3fcbf18a1febc8bc986adb1a1422fd6323431eb08c2ab658c65c60d5917716919f5dcbf986ad8c79592f2b18c2ac2ce836c7fa9650c5a4bfab22b2bb8acade04fb1e618c296eadb1a4e8cf9691691d51cabc8bcb0abb963534d9)))
(br 161
(k 7 11 0x16563c2e57733c2ee6796f05caeac78a536c5943958f15e1b66c86357734c3a4c78d905baee1e2c797a2ca31ec697267833c634d95dc1e236476aea6341e287b06c7986ac8b183658f1ba30c4fb0631a1a6b2aee13e2e6b78b2834d6f23cc189f63cdb3ac5bc1692b452c5dcab2d5650c695d3c4af33c0b93956536c16530c5d4b73742558d364ff)
(br 105
(k 7 14 0x31e0bd3c5770f931433a629d22b40b74cd772de1563a467ab637a575732e4634365770e95bcc303665659d13332d7f2e655856c8f0bd17736457986c78378bd05586c8ad3a58f56c63c5eab2678bb95b2dc29a3a57336d1303e4af19e0b72bd735dcc38364cf1b65dd7f0c5ab22b2b9b1e1ca3a40c62ad8f126678b70bb9b261ab6a28ad8878ad91e17a6196f5dc1b25956f19d28a63c634b2b66b997736ceb)
(br 98
(k 8 13 0xbd0ed0ed63ccf16e0d92bc364bf19e3b4c30bb0b2b4a63cb90c791ed98ba94a6d85c8116618cb2e67899e18e748594f72e61425d89b9866d82f4db0458bf2f426eadb1a5bcc33642c65bcc30b7986c686c98e31a6582c6d298d3c4cf2bd590ac95d2ee31cb19b6047ab6618bb96336cd90bf2ee7885b8db2ee6e82ca5ccc73a4cf44c21e9b823d772c621e2fd5b63c5cd3f1835bc4dcb182bd775fc12eb1b1e2b2b795b30c10e2bab996516163c2dc50b069f887aee5bc63d6336ceb)
(br 91
(k 8 15 0x75856ccb067ab6b29da1fe728c19692f233a28a6155931a5a4b294d0c2b1aadaee226514a68c6ac2c39b21692ca6da7e19e1653fd8718719ebb860d9d6bc19e728b095b31615b5a59d36460cc596536d8f58c2a4594ad98e18616f58ca29b21ba046ac66ca8a679f216333c0cf33abb8ceb1eb196f2b66c9ee17a19e17263aca18e2d4cb3b42ee5cc33d8f0cb2e5630c71422c6678b18ad9066c9fe72b2e0ceb1a5d5590baab2b98b98ceab6b48635595bc5ccad9775342265e8cb07597a33a65aeeae85998f3161d662d730ff31ece97958d89)
(k 8 14 0x7f86e95b0b917ab199e3ac2ea678b199676833ccb3942ea6343fd4b29abb85e4c317913a186a69fead8ac8c358cd90619d236457431e574e956ccf0ce99e31ea68a68e91da618678ed575630af1d23b4728dd0e532c17714a3656353418f24d750a5126b99ba56cae8429da67a8a1ca2ba638639ba1633745dcb1a9a6c8b19967f82c67597a1fe142ad8c5ac66e83656318b2c61b2ad9d61fe1b65c9caa685e9da0db1fe658ed113060cdb3ad9d2f55d624a9))))))
(br 139
(br 172
(br 112
(k 8 15 0x177574beae62fe5dcb799617231c628499a63356506599d5dc6fcce8dfacab98bb8bba7ac78a18c5366be95e06746697ec7ac61462cc638c315ebb86d8c359cc18578d95bc8f02dce50931425199e2cc5dcaf19630c19ebb97f13363cd30cb0b998f274b309d31a28c5ccc73142349e8ed2e417b7357d09d674a11e433c5f85099a31c5dc5dcc32bc8f76457418a5182558d2e4599b216e2fc6c8cd09f31ca10c1a9659ccb06cac61a6b3986e1827d7309f36452c6395e3e428433c2ccc736433caf5dc177266ceae612613ec1ace5bccb29433a1867c8e50ceb7ec293a0f90da5781324a8da332bb89d31c284658bf3957d065830c952fc254d359c70461431c69b5e4aaee0619b24aade2ce0a559cbf0d316eb79ca9e824cc70c732ced13719d5bcbf8beace5cc6fd8533581)
(k 8 15 0x58c658658659b25285297e1d2618b18cb0c7b12788cd0c70c719ebd8cb39431ce926c58c1636258f2f672872ace0ff3956f18936c2cec78c7ac631ebd82e5895bced2dc15e4f8509861854dc67c28da518f6245bcbbb1a5eccf3c427c2bc9315617b14a14a5ec8d2bc28c49956678bf02fcd9694be9867485cc5e99e0cd2e64f9967681b2468b9aca5c860b1230cdb3141ca0e55943958f0c12e429cd93fc3fccd0ff67cdb0be84d8a3176674598ce95ebba96165166bb9560bb99acf87895eb981775f59f2ea2fab295619ab98749732bd8f33c2ec4b863ce92acc350c33c08d314569d25797f2de0af63c15eb3b1631e18d1b27895ebb97f057b1215e61ade5d833ccd1652e4788c796f2bc618679f23c8b38cd02546197a166488c293a6c8cd3e41867cade1563e408a9e97230ce9604d3))
(br 166
(k 7 9 0x2fc2e6cb8b933c33c5eccb8db3358f0cf30c5eccf830ccd63c594146b9ac667830c78ac657aee2ee186b38678b719763d630cb19e30d7b0b28af52c2fc63c6c97d2bd6734d451c30b4a66bb94b0374b765c18e72833ce532e548cb9bac482fd9d0dd30d7b58cff)
(br 178
(k 8 14 0xc78db0a1a96768a19a62fabd85b8cd0638db3154b0bb97333c57a86b1859cbb8bbadeae9810508dd31c6758f1b216e36ccd58c1732fabb8675a158c33424cb53b4cf09315a5f4d31630ad142bb823d8b2ee19ab1ade6d84085692633abe95ea5834d8f0b998f2bcb199e1a619ec78c308f36d7750ce106e866a925b819ab1a920af32c5dcb199e31d4b384bd86e977051a961cf5dc1da395a95ec2bd932accf0a30cf07f0b917a519ca0b923cd95dc14e66d77334db06095630d6717705799ecd9d765d433fc1ca7f97b0b70518c35eccf05b99ecbac61672fe63cdd0bf29626ce534c0d2b265f8be98f2fe3365f4bf34c2fc63c598d364d8759c2ce498ff0cbb2667a9632e1fda30931793fc62d8f2fe33a296cb97f0ed296bc99eb19c21ba3646d83649304991e6db1e2ec63cd31631971a6bd8768a59fe0cd3b59b0d91f2d08e39bf5f434d8f0a586f384af5dccf50d45)
(k 8 16 0x618b18cf867ac6b98df867ae62deb1a96574a49c205a4c767c6696f52d810ce8b3b0238415270996a58c4a9219a2ba58cc799e2ce52458d8f36d433fc1430b5384c314336c2fc1d33e4619ba579a61973843e4d32f665ace32ea58b397f2f6ae8c78f958d450e11ba34c33cbd0ff364b1833e3857d33c36d695cc34c5dace1b61b60cb684364db4f436d8d5a4c297d2de1a666833d433165e4b39fe0a1aea1733858519d2e6be99e1fe2f22e6ce98533c6256f36d6352c2a40811fe578b5674e157436c7095d0c7ace584ae8b18a31632cc4f5612ba678599632ba638c30c316734cae9ba1c22c21bab39a67c95e0e52babc8998579a6b396132c6bc674cb9792cea58cb97958c2bcb39a61bf3846e8f909e9c234dad584d951577))))
(br 166
(br 187
(br 97
(k 7 13 0x196678e106ca1e56c43c578ac983365694cc5a48799f66c62c18f1fe6c8ed27c1c26c91e1c2bcab6c3887823cbc8c55a4af10f0c52bd590951f2ad8cf34c63c3355919e062ab2cf8bc862ab2c78cf36438428d5b11e33e30aad8c691e629ea18a3067095e19715e7aaba0cf1d62ec57b1e19e768db5953707fb3a0db1c247b1eb1865d0f306306cd8478af34d67)
(br 118
(k 7 12 0x16e6385983847f98e5b87f97617662aca0bb60c3348536c07095616e51a1e1c24f8384549562c6518999632ccff31c334bb0b3b3e14658d8f36cf5065d732c62cc8533c2acae82663c8a57045d93e13e15d384ff2046782cccf394cb)
(br 83
(k 4 5 0x16930e33c2ca678ff5e433d5d)
(br 153
(k 8 13 0x5095e1592bc52b3a0a1564529ea1c156581384c704f8b48d2ab6878ae850ab2578a5384cb0af37406b38463cf50f5564564c52bc2f2708c543c3466ccf51591e2c78e523cd30638eb070a1e69ae60e12b2878d31d609b3dc7593e6c826c214668a113a2a4e10e134c384ac9b2879962ba58c06b28cc71362f2659c20c53dc314b997932cd906b1f26986984dc6308f34d8f3acaf2dc136142558c38be96615e60c830f533a56cab384758e50830a119d2f2419466c98e0e131c5b99a1522dc284e52ecff)
(k 8 15 0x15b34cb186c98727c1c2c3a1e2ce57821e306579961735e4c73846e8878af34cab1650515ab59d791791ea5d8bcb066d860cad8c3996bc9fe1732b26782ca5cd0f165196284cf3842b6879d6152334699ea5b86583d4b298e708cf0e161cff0cb0c71660fa56c679961ca1ca5b8db05cd633945cc6d98e2bcbe99e509c21b60c73fcab0a115e5b82a5132c61c2226548af5cccf37432c1feb29731967087b887b066d8b98b31b667972067ab65b8db34c6f17d0dd10f1ee3062bcc73843d4d31ca5b860d0f36c3d4ff2655d)))))
(br 127
(k 8 14 0xc498667424c1ca70872d3318660cd96257907296e0bb16ece870942c482dced59418e6e8d930d631892ca312b1a961595745a5873169f81861a730d9f56c31d832ca62cd98d9861b06b18df861ac665b0ebd830cc3861cc3594186bd82ecd4b0ec4af2ad8cb97b13318619161d7b23419161c76ba61333959d62406cb0e5b986b2ac6c78d397b31e0dd1963648d18727c61d8926460c0bf60caf67462412a709723342ac579ba7a9655741bac48b319a306659653b432e6c83346eb0e2fcb702acc715e356c3b7e60d7b30d67)
(br 109
(k 7 13 0x43c73c3857969c3b5b333e0c6b16aea7eb987a97333635628acdaf21ea2ca62ccf8d58bb27cc4ae67685f8364cf8d318e49b3661ace2ce69cd9b0e2e659c59c43c2dc62a7e8985cd3f62d5d087acebc8768f561c36487986c1860c4c82dd8330cbf0bf59d630b1ace2c6b28595730c5aca6256716558ced0c39631a6498c398b0b758cbb1872c6c19861cf26434cc31735945cd895e58f)
(k 8 16 0xe10e159c26670870ab6c08ae84fcc726670a260b398e68c659c2365590c58f5136639da2ce33a9f9592f24cc2b29f9672ca63ced3ac2fc59499b1e3b56302bd8b2b20c7384ac8ed43d6733e2f22f67a96761c60467d5b2b29b82dd8758c6ac34c1b25bb86c599f054a8a67d790951527685656960c385870b718a334768cb9c20c4a666c8c098338414623cd924cbf0c51c257ac632262d7b1974dc32c708eb19d17b26ebc9673640e158ca12f60a53ad790a559cbf05f97930e6c8116b194561c668c09794dce11672f26991eadb1e61830d7b0bd8ed31eb2af257444cacb0615d51462ce12b260cc7866d45183564ed5cc28ac78604c318160c384c7ae676ab606c823d9d2fdb130cb99af58ccf))))
(br 178
(br 127
(br 161
(k 7 14 0xa32f2a58458508fe0dd8eeb796a0e12d58f16f28c3b4ae9822bcab0458b792e6e98619b2ac2cc538dd30c28d4b33425c25ccd3ac30c12a23cc366ca59b22ce2e42ee3359527e538c10cd3365bc4b98606c94ebb98f5e4db)
(br 112
(k 7 14 0x226c38d9ac6326b3863a9618e18f2fc1632dc9361c334c3956ad8ad8639d228458d7916659d451872c660c61c7a92659cbb8cf52cb51a504297e7281f48317e0f2c383e90a63860c1d255a26ad82e51359c60cad90658c24c24cc384991ead8c9ace5bcbf0b398e24cb19663362fccf2d40489663eb363365a97d3355d19b13f2b652c2cc4989b2d420c56c9f94b2c6498b1254c717733624c56d8719652cb914b33c0fa588b3334ed)
(k 8 15 0x1ba30ebd98e2262265f8638c39ba364c319d34a1ba395870dd284695796255b02ace561c6e8ed52c61cb38748adace618d298758c2c612e2fc12eb1b0e61ab6d686c8619d23751327e31e17ed28728619b2c393f18752c9b030cab19e1864baf62f6c3b2e468224cd18228a56cc3059d453046c86399ac389f94e18730430c2426148b061ab64f8ad902146a4b0e16c419b27a85a85f96730c3742fccd574bc86692e7585e8c397218758c61ccdade19b5756722c3645096a2de60cc394e7289f8c7063b2618ec197d1462ccab13f2fa4b82cccd0cb30c1724998e1826e826c24cb331ce561c3426255d0c1b4a2ccc7977564334598dd4fd9b3b4b7)))
(br 109
(br 118
(k 7 12 0x1665cc9f89face1723d44fceb624625630f50634c12e45bc60d3f3ac28cc75641ea5dac6176618b194b27e6698a0629463525c98e2142ba6286298e488d489f8852b4e50c5196669c219a2ee5f45dcab3365cd8f1cf59c3165dd4b2e6b78cd860ceb5cc5cccd4fd43)
(k 8 17 0x72831a5e9a616e634d93d43d45b9723140a1705b30a144c44cb31c15dc2fd6318a59c5bc58cbf62ce10ad5e45f54304a9ca28c68c31d132c630ec194218331cc392213f2e4142173284cf5dc59c58ca160c1d6c1a7e7087a89f97244cbd182d28b3873d6f5dcd30b90bf284518478bba26558b316f0c19d69f96e21e2ce9f97f1c11d662d6f17f2debb9a627e694c5264564758b7a2634ec596316f0c71d69f8c3ac6c1b121834fc69d6f336a1aba2fe22618a75a7e18a6045bc9fa261b2314f50c52e5891872fed997719529634ebf866cce9d619a3151307aabac5ade296bb9a61833aca298b1795dd4329c1590d36ad6743cc598716760c1ab66cd29870d2a8a5dace60d8f16718abf847863cc3b065fac61a638412a758d91a60cdb3a69b821a63646098d624624bb56415a698cd2c6a4ade06723c34d6f50cc3))
(br 103
(br 187
(k 7 12 0x2dc136a29ca17939415b17350cab63c0cd1ec810ad0af334ab16ed99c2057a9615ea19c2be96a2861c258c34cbcab61c2a18de1a61c25e5455f4ac9861ca15b44cb98b3384b18c98cbac62d26985bae61c2156b991317334c6f14566c384c36847049b8c5b4a5ec62cd31131ca3a469ae6ac8bd9975f55d0a18c515659852cb314b58ca19360ab3342ccc71765c8a18c78cb16f60cb194328c1b43f8b514631cb338423431ce118a2f42ad4330ced)
(k 8 12 0xac963044d9556ca596365c17958cb51633b456cc31b70c331a186d2b7eaca6e1592d25cd952ba18b384b19da17b3857d5bc3160bc9c2c5a965cd971730ce8b52f2b99c215e14629caea26bd8598b9b16768c34dc5f42bcc59131a61a653ab20e95644dcbe9c261862d5915930ced5bd9b145056cb9943514e11452de32aada262e62c5632d45141c2caab61c2a18caade1c2b19860c9ade5ec6354317b5cd5907497956c5cc408c5b5a3954351473d633b58f))
(br 187
(k 8 17 0x31431eadb8262c37456ccd1a618e28c698cd38432c6995e18b34cbd99718532d6f5745f433472ababc850cad9a628c31e50cb79a67a83e4cb364728878898d3146366c7ab60d31acaf2de7596a2b253831c518bd166878a1ade2de659da014650844cbe942bf8c55745f4b50a32bcc73841666396f19a72831c579c230656c728b72deae8a716a658684af31e6e8385790b9b7e56d5d0995bc37e5fdb3050da52d24798715b43c57b1e1453942bce15f450d6f2d41cab78f529cd318f0c55bc0ee28ce12fe638314c711e5bccd176769560579c2374b71a93b443cdf8e0874af6b78bb03a5a35bcd356418e6cc5796765c63d635143b46946948f08f34c34ad18d293e31a89b0ec7ab601dd7d34d6f13e1a65799b50cc3)
(br 97
(k 8 14 0x1da52461d63023ce11d65fab60758654953859743cb7a8615e66c50d0f17e4dc3e4c48899695ec5dadeac8899450beb5628acd98717903b9a6c3ba660d670e132a08f3854518914519a70b0213e23c699a3044cd91813848f61da51813461453858705e4c09c2c3a265f83644f98a61c5b8519873846057b4dc1a64b8478c097e1d24bb4606cb3a2d4e10e13a5871bf15a34d791873756956c346564c59a6167564704acb461dac59c22f6b0ade21e24c564d2b061ba5f4bb17b66cb7a8632e374748628479c23a5870e134a1b23348f066ab64f5812fc23c2bc4786c976d2bae1ba3ac628629d230e3025f9c2b485d8c11d750d7d58d8f)
(k 7 15 0x7a856cf52b21873656332c58c538b53344f431465818a9fa2662c62d672c6638c599aae8aeaf221e09b44d3f2d4e10e118b574b19ba3b41a55745fa7e1dac787aade18f50ccb8dc9a531ead8a199b1da574b4870b4a9fa1e19565c898574a18ed1bf675954fc4fd6f5cceb))))))
(br 118
(k 8 12 0x182758cd1c20b931c7f80e5604b938460cb998a6d85744fae60c714ab9b36302c499e336619260c099e30d770ad8c0ac62c6ce99ec48bb8b90b91fe638cd19e27cb707f8ce99e6689f9b60bb5dcc30bb1861866d81bcc333d8f50c36c6189f9d66297a07915d2e4bb17718336c5ec5ec9b30ccd15d31a1b66683c986628bd81e4db314c702558d5dc12ac697212a4e86289f88f2755d384f50bd2f619e31c669c235e5bcb717318f2fe14ab7af619e2e6b797f384b30c317b0ff27c6196e16ec48294790da274234bb9ca13e668bfaba70ace1b60a510ebb89b1864f96f0b915d304cf314cb)
(br 153
(br 127
(k 6 14 0x2ed7736419d5dcb19b25b8b183d42ac578d9674ad8e095b6042bd8b31c66aee708bb866986a18708669b2bd83342fcd93856f)
(br 97
(k 8 14 0x5bace384bf06cace8783a4ab17b316316c28569d2698615b31c20609a6334f562c788604bda7a33aba9b287aee31260c3066caf604ab06c09c2b78c8838567026d8b1c1334f50c0a7a6caee87b4e0e10d9181385370c09c255870a1ebb870843d773649b67c38418523c34cd91e23850f17b1c2b7aeecd8a182fcbd0c290f2ce334bd0a188f2e417a4798211e5692a7a82fc6cc8f2f4f105e93a17a60823ca315e669f269834d852ea13a10c11e698dece8bb8bbaf6668ba86cd772b658d9d0b1b0a5e93628617734cf50951e24da7a6c85784d847aee6c9d22b62b45dccd32a634be99d0d36643e4c095e09334c274bb9812bc4f462d81364953858f)
(k 8 13 0x3946298e0ae942181274508c514a578628a127cc73840e567431c372c995e13ac1ace34aad82fa6295eb99c23c4cb05e8de1963d4c08fe16f3c4286cd9b33d48f023cb91672f4f51853342b6659c28785c8408cd30a468e908d1673a43a4409f26284a8cd384334bd2bcd30758e51c2b390f0d909f3dc50c27d733ac3ac659c2c78ce8cb5bc15e6286750f0a321eb998e05195e0d9a7a4da1e302c29ee6c82fa4095d384334f932c7285bc579c211e729a61a631219b674d35bc23c2f44695e0e166c9f63ceb5dcb7)))
(br 174
(k 8 13 0xc18bb9673fc59cc195617f60cc331ce11833346fcb79a62de34c13a2fe4fca131c274d33845dc6997a334a189f97f18d2eeb798a6d81436fc61b36b3963044d8908b18670b36b78176c4ace5fc3856f69c1b6628b3b4a0c359cb796e0af0c3196e1ace5bce117550d830db1ca0cf60cc51a60c193a7a865942694578c3384326df8e11a560c4dd6f0c5ade69b8226e58d895dd9d1bf0c733c176879bf0c2b4a67aee05f96e6d84f8bf15e709432fec186d87087097b44d9b5bd73)
(k 8 12 0x3141a659b364dc34d7306753f60c36467ade5b8628d29895cc62431ac4b36b79b613f5ecff19d2f6a185d55b0c50c533a58c1766c8e79a6b4ab62c6a1b1e1fe16927a5d9832bcdf87094304d91e2bc306c09c29b823cc09c255b3ebb8b19835fc3646349e97d3845a4bd97d3145ecd3069a7ae0ade04eb4a18a675690e95ed8f1812ea9b8c18708c58c569456d7b63c5fc5fccf4dd631691b232266dc11cf15b635890c51d2322c798b5ed6f17b17d60d43654c3))))))))))
(br 158
(br 161
(br 108
(br 160
(k 7 11 0x52c14a64c5dab234aa598d5dc15e32e7f8cf5dc08323cdb0af30c878b899ec7ac621e5c4b0823d8f58d870a99b63fcc794b0b19b651c36c5bb1e384294ff58464c878c38c7ac65b8bb5b469465d995956f0cf1b62de5b8c59fe0792dc33c6d8b78a92dce10e130c2e25c8b714b33c619febb87f8b758c51c51cc396e64d6d0694b70d364d7756569)
(k 8 16 0x1994fc30c7face31eab82a472a2a55c45d4b31a29661cc7b32b685956731e55d7b1651b663c7fade30e1175b54b5dc16e36c67b2630e5d8c3a961531fec98bb17732ab794706d9fea58bd93f17752c6556f17617661aca1fe33c2dec3986b1b320deac6d19330c361cf11b31fe63c58c58d6f046ac6789862de52ca71932968bb1ab88ca8ff16f51c1b651ceb14b3fca71151656945d96f30c30ca9b0e1861ca5c54514b3fd175845dc5dcff09f94e4545db2a35e11ed28578d32eccd85da1e61830daf3860f269a2eac859c1528789f61cc31fe564133176ac9861b6c385bd332dc538b55dc1fe30c9f8bbaded1aca057a2a13e548bb0bb97647986052cb35dce133c5dc52ccf2ce2dc2a4b39867fa2e19e3068b8a751d69))
(br 178
(k 8 13 0x2c616f34670aee3ac354ff2d45dc17a30577306b79862b22d4bba2e18616f25cdb19e1ea316c495934c5d8644c18b4b127f8505953ac1c2698c30e11d27f8699d6c596a1ea2b2618eb304b1aba31e1622d45c8cc9d2bb8678c98aeb362eea5b32332304e919963d710e11992e46a8618ed2ba60867af6ac815edf85d99e30d77033d175dd8b0cf5ec9fad2a2869834d6f3840b55a4ae9c21c2ac99e1b611e34cb786d976c79722ba2bab48504a32e410a574b78910fe5c956146296568b50850b55bcae9566782e4b7a822de679662de5b9fe09736c36cd33ace5)
(br 122
(k 7 12 0x2a60ff5bd5d0b90c1514514b50d31532a4d882a4c9332ce85d9aa0ff5bd8911728e60aba18678ae206bcbb4ccc322e1af1aa608db17b34d5d05c9a60bb30cae9aa1aa5dcc15140bb30cd50c31a6ae9e2ac8ae8ff0c32bac187f861cbb1e25bcc35dc5ed470be9a65a8374609861766a8db45d69)
(br 171
(k 7 15 0x708b39d62dab0834d6f51c1991ca5c8bd1922bc3b45a99e28a694d316f30c5dac2bb87285b433c61a3a8a9a511d635890e56657d08b8c35dc19e30ce15f5690ae9172a66985a53f31e6d8608c599b5747282bd5d34c538429da2f62e4f133c45cbb9760d79d68a8d298234c3a4970e92ec31ec897b3c466d5d30d59)
(k 8 14 0xa6ae20f130ca0ac62a6c484fce50c122a678748e52ec2ecc30c33c5590ff0d52b26181e2acaee7b8d300c64fabaa3983186304eb02cd171412fa5a8bba8e2b5690a095d5a5590cf08f34ca905688b96ab48a3aba649c2115115564b38454c358c59c1865dab2a29d20c32da2b2b39632c28a96f0c4a2a5a8a938430c06f33c5c4c358c69a8278b1e57832a5b4d49835742d25ba8230c2dab7aa67591d0a9aba5c4729693fc3fc3fc584395593045ab1a2c28a8698ac9860ed0b5504d899eb18619fe78b1e1773dc2ba788549690cf564e53fc1aa3fc6dab2b18b7821e5d8cf564549e234c6d98616e30c2a4ac8c4ade4fcdb0caaa62baac91532451d693ac6351d674bd)))))
(br 105
(br 116
(br 172
(k 8 15 0x1aaae82ecb78b79692acb939430cc105acb93942455d182063ce559463cc32e46088e93a1ca56b024988e86946a8694b92b4e528a2ba60aca4288b96b1452fc69466472b665c8a29862ba30c27456926608b58c32ec3045acad0e52ba1b6609722ec8555c2d62d6a295a1d6648ae9c215d33d7b0ad30d4916b0b5941214468b593a408b394151c0409aab58fa504cf0b5a2a60416f5acc0aee5045a48d1564ea2e18e6195e0a09726785ac913542bc990a31326182bcb92342826d917274d9)
(br 142
(k 8 18 0x1710c3aa6b295b0d95bcbe8ad95716f54ca91652ee4c83b8850db1564e8bf98f24c2c4559523642acaf0c715e55cc496517b037956a2a92364990b78ee17e4985495e61ad61475a4b59530a3ad21a51fc5fad61862d2cfadea485bc5ddbf2fac09610c0b665dc6156b1d3182bead2ab8b58bb96b0a498131e4e8b115a234489711712a4e15a460454af65785256b0c9a8e5ad690af146b88abaf66c85782c9713056545c31ab78398e119f1a55bcbf93a04991a708a38ab274af15b2d664cd95a541)
(k 8 16 0x2ee0c4b3a048b12ceaee5c4a095e2ee24565292ae85ac63d4103549d574a38b594750577674574c79471775f462d6b55ca482ba3baee16a48acab481b49915e0fa588b59770771f4a916b2b455c2b88b962162a39532742a4342b59472a64eabac086d865cd2972ae8b518f30c166b297701024d90a9f8c092613627e43a922925958f1810a92c46a95e5582445c4b90912c4548fa678388569b619e072578d912654986b585982bd6b1f42ca16257b024c8354af1652ac4996aa386181364c86d97d30d6506192670b0230e2d45f56b1975c45ac5a8c35954954d450214c92661265aaa611e54d4102fc5790e5a8b115d5054716f1b224c579861862146c85fcb7aca1666c9b628e504af5dceb)))
(br 179
(br 122
(k 7 12 0x2644cd7715d2ee5b98f177057aee26647ab204b92a2bc47a66182515650a92d2a6b1e618152cc9814cc5c411e61b02c3aa61591595dd5d0d55a54714502bda53647886198d304704d2aba5ed5916535e08f30c1326195ed48b2ab22ca6c5b92a615ebbb020abb1ec08c7b1a266ae861b3e16a2445dca9157364af6256b)
(k 8 16 0x2eea3858ad654cb29611e25c8354b28b2a2e54ce51652da5ec2eeb2b4ab58bd986ac82de24d9b30c196998930bf1811924789330d531772dc2ee5955d51ceb16b0648b551ceb2bc15d23cc306aaba1811624c8b5a66574b70beb3619263d7719b152b8846ab21595756b0588995dd8145c6049995d2ac564b795d30caf072b022b2ae8489452bd6511528a1575ad5d1455c40c32bd175a4594578c995aac8be87295d59430d5905fa2ea385faa616234a61ad6c09261774cc0e62a4bf0a3b365797745c56460547574cb0b59b61812c2b5a8e1663165f83188d063354af45c5946a8b5aee2d4b70b0ade11ec0811eb7981254604a92fcc3364e1))
(br 89
(br 122
(k 8 12 0x60aca3545dd9b5742ee99899ade2d40c95c597177624ac90f575530608a95a43544ca8a182b78910af2ba5bcb518119731ec6aa6b58ae8aeaee0e61775bc2455d14e478514b49b31cc2a44890e9fad65b8a685fd3317f5745c4aeb0ea9854caca66c794b19516a2a6bb899ab22b2aeade0a70de226b7aba2ba5aa8e10e10e10e998b531ab78b717728e1e22a4cbb1e18910a304871592ca574a4a26b791eb595617f28e5dc32e37aa613a2a44cadeae85757f2de63c2bab7aeec38132d29775bc5fc564b2a7ea28bbaba16f5dc2a46f18b09121d3f5a429c574990993658d5acdb)
(br 117
(k 6 9 0x15e5aa8e2a629254c852c457416a65aa6648998b79971bc5f90f0b7ad2575472f44fc1772caa3aba336a086c94eb796e19154cb28bb8c3aa651d41059553574bb8584c9a825dca9ade3e83266c9495bc3653f29cdb)
(br 120
(k 5 9 0x292b58cb13328e5ac2d6b7a92558196bb8b905c97ab595654d5914133c15d33c5ed6b564af)
(br 112
(k 8 14 0xbf96f5ac5bd413941ccb50b91a92d55d0bb8a38605475dd9b21c2ba2bab794719352d1718c1aaae95931e2dec096506f1776045156551d6b16b04a9aa2b42b23c91a2442d2569528b94116f15d5aca596a6795e2de2de3f83f8b7abaa383181e48d21caf17754ccb0162c0ad6504999ca16b13a3e8b78a097f05bad6c78fa5485496f61c2ad330569528b88b99b0cf5ac5596ab48264579532a45ac73296a28488a916f17f3365ed470c3ad66045bcaf45c6d8ea17f51cb796b16b2bd9316eaea920fa16b33c5dc57a2e4085a9410a9177275170b59522d64a89d36c6f09504a8af1522751716a40b260db5ac5dd6f2a6366254a2a8e4c85dc990565775bc9d1aa13a4545956f1472ee548505771cc7d2dcd9)
(k 7 11 0x1b607f21cbd13f31e5bcb70bd16b63cb295619e2baac82cab7aba6d86a45eaba0cf1562656517f2de5eab2152372564c7aca2b26a867962a4ad62de2923e8b2b02196172b28bd574378ae9322922925a56b2d4264b151d130cf8a48e9b023b8378b73656b1650cb5754715954d45)))))
(br 71
(br 197
(k 8 15 0x15731e0a75945955d0d9504c7ade07aafa3c58f0ac9c22c23d4db17ab798615738478830d412aec78aba966785bcf515e0c11e2ac97a0c35bcab99e0d930c5e8ae9ea3183d4ab9861e233cbd21c1723045e8d91593d56f36c2f42b2b79b21c2578f52dd771650b93645e8a292628a5b8619650b71861526796f3642dcaf09355ce10be986788564950ab92a176c796f2e26188115216e55cbd0ac9694fc2f45bb1e4982dcd90bba9a5485c8a9514db17727e16e6256f574f55ac594594b92b2504302b28ab8a2aca5a849aba1b22bd41384504f105958128ab595d3d547)
(br 224
(k 8 15 0x1561321322f467aee0a95dcab06796a2f45f56b10f2656544c0fa6785497e1b21dc26c932d45584e8648b58be2debe97716c3b95a15a3125055b30e5bcb29772dce10ab16e578b59473c4322788db30c3642eea086c94e6d8608ae992a98b7986758b285a8c10a90a92f50f21c093304c917ac7867cbb85dc2358f2a45f1455f56b2963125245ad652b2b782a4c496a15260aa65585f4b50bb96a5f45a4b897d19f2fabb992548bd51c2d66c8604b88bbad22eeae9526485dd5d2f4db0c113a2d42ae25cc12ba3c4bd30c30cbb8654aeaeea385485497731eb48a4b0e30e9f8bbade634274638a69522f58116f31216ab28c35756b2dcf5)
(br 206
(k 8 17 0x5a4a295d0ad1dc2baa49560e12d4384384a29522d4cf0ab0b5384873942927096e0a3b3e708871812b21c2a2936498bb85b96a2ba2d56b2bc2445497a2260cf28e54cbb96a709b21923646398609d28a5687095d394539b616e2bc6c8b795d16f65c5dd870a755cdb0beaae61cb799754ceb05795630cf11330b49522f4aea8e24c16951cac95d5dcb70aeade6d863cd68bd5a4ac8c09475c45c4a2b2e2caaead618f6ccae8b8b2ea98608648c096f29a6c8ab96f1572b25756b2a66092a1125e9862ee33236d57296182a98a996a2aeb585a8c11922a55d624f5)
(k 8 16 0xa996f17105bb0e5f549312514bb8d298928ac78be8d197d5a5570f50c917a8e9776045bc5f5570f13d41ccc888e9c2c085b8931ea36472a8a4cad617766c5dd470c4aae3d5531492ee2eeab87ab02b5aba2d60e55dc5acae8c4ab2152a996f3d4ab4cc2c25ac5dca9b1e19eab8b588ea8e54d49384758b48b496e5745f5470ab312bb8bb89354cf52d4366ac866c87ab263c5dd7d29aab8abb0e0d968c624cb97766d6f0af15718e5149304a89d5a42ed4516f574f515d2f40bb255a936424c364f536c78ad610f5744557d54cc3))))
(br 62
(br 206
(k 8 19 0x16951cac95633c19e538bd5ac2ca54c8997731e55855ab2204438c79262f42f4204ad1452a4cf26c19643813a659492dd6f07295a09d3945b9963f85691533c33c524ad196549c213616a2dce114e6c83645482a5132b4e536c0cb2b25ad132ac678548ad30cf114530211aae8bfa822de2de708b117a16e64aee0b521c64843a1e2fab7aa62ee6184fca736ceb044aba2ba2a58915366430c4e8709522f410a54992c08254d915d1c24e8bd564152ab96f15726c16a63c564d92545485497a325771772dc2ac5b831c2d461ade3793f0a91b25792a2f56b16f15d5dc32e6386cadeb582a4a74fc2a58f36c1b22d6574c92542d4bd0c916a16a5b95d2a5475a4f5)
(k 8 16 0x186bb95328e04c986578ab5ac5a4a28a92dc5ac2d6aeb125a82bcb50b116aa981e23f8a395eb58df9476045147aaa61ea2bd7709763cab22e21e6186a8bd157384384d91e26793631e0de1fd5714729ac0830cf11ca15239439581385490bd18f394c08e1564ad1770abab2788bb8f163c3c5811533ac1ca5745ad8124c6942dd8f13a16ea69b2709720b59b2538bd0db1411aa5955916e5c86c849acaa28505470c921c51c9f96e30c2bc2deb094d594abaee7584984995e0bd5acc315933cf105196e24c4384999e2b455c9f8cf26ce10a917a21e6186d8578de16a438579262de0c71ad6b2dc6045795951c950b71862e216e6c8a95ac2a45ba8e2d4a73d58b))
(br 197
(k 8 15 0x36c8787286d8e52fd6519e0d2b021c264ad62d216e9fb1e52c67c385451d6a384cd8f28e11733d7d0e12fc2fd6b55c9315909b3c421e438f12e451ca08c32ee7597a0b2a9614e33c618a316b2fc4dac2df86d8930a733c29d6b0cf26d9321e1615ac17e2256113f29d472dcd904b8b793321d8f0b75ac4989f9b62ba16eaca8e7a815d2de2d4af3856b0af2de2d65ab1e52cab870861ce111d4fcb785684c8a92ba4a95e08d4fcb79eab596e21e2662b4af1ea15d0953d4a295eb581b2a09c22d45399ebb8b282de3195e31e2deb2ad62fe499c28b827e498bd2a43acc90c90b1282548f12bc3ac5944fd7128a5b4930eb0eb24ce56642a415eb5b027a86a9410bd5748bab2a385d8ad0d92827587597a24c302569c216e4fcf536c6b)
(k 8 17 0x33ca39222b433c15c5892253829d6b60424c5ac488b5962a48891772a46ca8a15d2d64d8bd09b2b559054a8a0af1cc2d4a48af5bca581bcaf2a5690b760433c8b83241bdc35fcd78ae99eb58bd8cf1b32825745aafea382ac2b4cf2bc6caee19e2bd8f26c16b2044892628c4488d1622b4364a916b2bc2b5812fce111314e54c504cf3c45bc28a5a85e8bb97b2dd5d0bd5054706042257f2f4870b153464aa604e8b7364a72ee5bcae9b67585dd892d216a16a5ed471b654d5d08715918154cab4cc16a4fcc790e26c1b34fcb52dc2148e8b71aa57ad616f36c2deb596e0a9325470c954c16e548364953257729cf5)))))))
(br 112
(br 108
(br 179
(k 8 15 0x2cc658b5812a58559604605452e2d78a92de6185b9170a930d9b070ccb45c565330ff5ac22e6d8b58ff31daf05dccb15e8b857ad6cd863d810d7b025649f15e336b78c096f58412ac0ae2302549863062dc598b09b130c1af2bd7730699ad241862451d61302ca89919f15e2cd170acb0211a099564b094d255a5152618514c6b261cac082344aab206d24c61b02302b0b4ab597e18660c60d692ca54c514b78a9963455711530638bf54cb29322d6ce830c5bad6186a982e55318e60cff6258116b30617ea99891895c4694c3585870af117189302a9b0e2d54b)
(br 197
(br 95
(k 7 11 0x6a8a294226458ca69521b455ca3840987584585452d40d558ca3a2a60428e5aade2a5711bf0932c636d932de28a508b591622a22e5bca1326b88b88a6ad25491a13628e5bcab96b17c1466791728e3fc6049322c31e2de6789322c6d917045ac2a39661526cc2ae6794722c22d9323c5ec63cac8d2a82b18619415bc60445ca08e6b286046fd8d6cd6b28495)
(k 8 16 0x8b13e638b515e30c14d2a4db11731c2bc5b9862d48f05b8b599e2ae618de16e302618cf06798e30d6b4dc2c27fb0e0af33d4b26c27c31ca306f30c27c4599e30e302b896e04aab209345d4b2e2c4822c6192a6b4408b7ae2b085b8a5a8261c22a4a986a691e14619e528b707d161234490ba17133c619aa16b312585a503e96ec0a9a2c9720c0ad6a68c0aae3024555916b16b1632ae6198953458d410af1b62ee3024546f30c454c7564950c089b9864aaca22a605450c48b5a9ac08a931a16b5345ad63455710c08c0ae2a696561c594c08b2a82a59420b18a91af604bdb1e19ebf854aee4fc605471bc2bcbb94716b4fd9b066c1bccf25466d71564186cdac2b78a68a0ac60955bcc988b96b605594dc5bc5bc8f27e27d871470931696cd1709f193504db52cb3))
(br 206
(br 80
(k 8 17 0x312bd8a4aae29ab186256b5bcb28d1ab2d29450b8986c682745b87f92a99863833d6b2dc7d07d09d1751715b2b22b2b79771a528ab584186f274c302aa9a3942e9451891864e952c0830c2d6619774dc53587137023c9516b5dcc317ed782758961c5516b395810b58fa50458cbb8c8b0e5ed4d17b1172d6b795762445cb58c313a0b5977534c32558169456430d81514624a296a1865c4eb9af16a504c3b1a3985bcc09635c42eeb798154cc68d7963302c285ad7164458c25581322a6a2a2ca2ee5954115b6045dc8a9815c54b)
(k 8 16 0x5485f9b633c2d4a30bf31c5785acb52dc16930219e4595222a6049f19b16361cb796e658b50679522dc4a9863e80faa694a324294cb0cf2d6578bf16b1412943fc4f8fa5b81e43096e5a8458b730c9b054ad62c62749b052936638c915e1d65a8b889b0c08ba4a98605d2d45bc6783796f14d174c308b16a19845b264a85a8549932de2491a5f91e067ad63247d1aa2de4e854d6f2965a8638cf16f152618578c318d366bba2e2b2998b494916f22ab094b2d5a909514a093274528d52bc0d55accf1f44f8bb96b65445d870585a51632ee36d8d52d411592a69984989f09f1266796b2d5930a296963c2d661b0e31ebd8a984558f5ad632962b245c2d661aa61865acac99eb78b58cf99ea39160b48a0ac6302a69523e8d516f163061adeb58de0e64f93a2d6504a52dcb3))
(br 215
(br 80
(k 7 13 0x29262418ea485faaec0ad631a605630b1a9a2ee58d8505f8c31cc645155640d1a92c4ad61776f5590d2ab217e31d6b264186ac8bb93330eb1833c578c730c725775ad4d60458c58ca0ab2c692a2a60bba9ac08d28d2b02c485b8af17e4cad62d4624a59772c6a08fe3222aec0a8a3622d654c455631155bca59aa0c34554d058cb599730d4d60437ab595362571)
(br 62
(k 7 14 0x524b0b4a17b695590b916b2a5810a6b022d57109b0b197736c7588b98e59827d612e222e5ad812e4584b49712d42ee5989b33da909b13e18e6d8cf0eb08336c638c099e59b260cf2e42e26054b31c8b1632d65bc5acc798722cc306247f5a45dd592de2d2b183fb020b31fd611611491615a56b16158c5ac525612c6a6b0e3265bc6c58116a1522d5155c4b7)
(k 8 13 0xc745c4c8b596f2fc2fc302b09690db5bd170cf0952fd6b6a417e4c85f8af45d9316b2e233c54cb78eb19ed482fc931d6c996a2c62b2b796b16a618b59631533ac638cf1972de619161322c644c4194a30c58c175612d41871cd4906f2a49d2dc524a99612962c2b788a96f564275811531612d228eb896a3626945a86db02b59331773662bd170a916b534ac986d485bca3ad645c29667aa618f1876056b0bf08ab1ec3ac61615ad6f30c8b0b192627c5a4b0a8e0b533d6b0a599e8b8db64c504264635412946a851c6f2ee58c5485dd875bc9d2dcb3)))
(br 224
(k 8 17 0x186a4ad659464cc0839ad6ac8678c997ea9815e8bb2630c4cade31e2d65653716b51c63d7727e2e25dd6f16d2cac396e2ee50427d872dea581521cd495ac5bd6516b2deac82d4bf54c54d4b22c1815c4b59656c416f6955915961416b07330c6d30af68a50b7395810b5b02c69320c30b79972b6de827c679863682e9523e84c94a16b61ce519b15b61c9d6045954b0c0ab6c6b1214531a3986395319156515354a105a8b2947296b49816c430e5b8c098607d26cc708b1875bc5bcb72cc2d4bf2641775bc55ca95a430ea995b326c68ac9572a68a82646d0990de9922dca91f43946194230e528d19572b2142a9861ab64eb0215e116598cf0cf2d54b6248f)
(br 233
(k 8 15 0x624ad94654c4c86d8935ac54cb5a6631e15955cbf30e618c38c684cc61cc35358108baf6c48c0ae20b5b62c0b0a3125a97e398b58cd8cbb0eb885ad5961430c1866a8b52d6b8b220c7a9a61863ad6c0a2a0d297b18758d812821636046056b6441862d630c7d604605b15c54d04dd815ecab8d29571bd6056b624a90d8b22095265a50d8aca2cac08c8ae29b8254adb4a15b4dccbb02c4834ac09865058d0c0b2e322c68c6b46cd8a49713023522b6c0b12312c6b0eb78505851656245142d58d5c46244cb02a584fc0dec0b1eb58c39815a431ea9829ac7b0eb185f8d298763d6b16b4fd8518706f614c6ade18715963d6b2ca1b95ad4718154c67c54c8ab1eb1858dcf1536356f6441b6c3a962c62de635531135ac5bcb1a6e1535bd8716f2c6a5b2e18f61c6fcc3826c5bb0216e61b1eb5830d8f33eb18678c35ec2d48b8d2a8231e5acc306a4c3254bf1171865ad875bc45d4b584b3)
(k 7 12 0x3e83e9422944e8a395326430ea99862d654caca6630264c5ecc9a6e16a5f8e614d604535710e52e2b085fd6b56416a63d6b5a51518129a29a1865358128230261d5328ab582dd3f5a4a918917e5a4312cd8fe16b22ec98c358432e5859b5c4564b29614dc292618c6aa65dd875bc45c5c4c09695dc2a6bb9b35054b)))))))
(br 114
(br 101
(k 7 12 0xb783c94a0f25b84cd692b445c2ba67aa6548a984c9532cac08a4a820f2132c0972177504a91532ee1565dd6f15222e1da265532cac0b122de1aa54cbbb9213245d812821562fd5d16f2fe3cab2508a38594a0ade282a38564ae987282b7aee10e5bc4ccb7956a98fe2ee15d564ed0a15042c6a095222ccf2cc54c378c38bb9563f8999172fd67)
(br 164
(k 7 14 0x9b4fc2857f0ab6056b0b30ab163065c991973123493ab5966ae8a59427f8ae9b6099604bfaa66385a45485591615254c28459b36166284b16045aad60b31460fa6388b284336b59521665aaba2de16aae8b6ad22fe60d63504cf0d50588c08d52cc568348a2aa6548ae926b58d295d15d16254d812848b0b79fe1aa574548d2b122c56b17d54d330b114a15a2d22b48f2a4624a150423c598ae88f24c508a98e60a12b4a92d4bf)
(k 8 14 0x153504695595bc534615412a40a92ba678992cc568b116e11e19b564a38c487b5acb384c96754cdb2e456426434b12132565531172d6588d2963189564a685358754cb931c19ea68598b729ac48c715d29a2b463ab21da5c8564ff15945c1fcdb16e4c942c084fc6a8db2646c4cf05ed17284bf16f09331c514a5b160fe17ec58c598ec0862cd8b12132c09420935846945b5b1302c4ace5c8264b30cf2b430228cdb18e5c86a8ad2fc34a398c48bd9aaae85ed8918ec0942ac8678730b96042e55d1a50b922ec085c8639aaae89fa9649ad2b28564a10b524c45cdb045c8f17e5c94635418b30250a2e5dc2fcacaa6638bb85088f1da152ae8b528c152c485fab2a985a8a997e58c9333d57)))
(br 138
(br 101
(k 6 9 0x6385c46048b09f0daac95e2b2639420b494d2ba3eb3a548266b195e15e51ca9ade31cb317709f3ac0b4a8ec9a2e16e2ad332bd67)
(k 8 16 0x748f70a10a113aae8ae8ce8558cf3a56b16b5345fd530beab613667c67831289ababfad659c61d5324c2a6bf8b5a7e2a6b38cd8ab5dd5931c2feae85f94229a2a6498a689313e4e874ade619d6c08598514b35acb78b79462d6b18b0899ab22b20a16bd4d58cb79861667b8b091729a2aca397e0c72641864c9d2324574a102eeaca6645c24c99ad6638b30a130c9d0bf1621d24f94a2d633cac863aba132534b90992fc284599864ab0230257461b5611752c28e312b59d2ae8b58b1986a6851c18e4eb12ae85f8c3255610b53120c33a4274b317eb49aace95e054d5d28cb902d4e927cb784988b1d628c8f181284c30b916a30ccf099aee336285591332ee186aca2e2fa5dcbf85ddaf2fec48bfb02a9833cc327eb598e15331c56454cc728454cc496a2a4bf099a2e33cb58116b597d1527498659c33c2deac98615930d6b14d644a12bd57))
(br 90
(br 198
(k 5 7 0x735845a54b0b59893a55d2bc5a4f50b597d5a45a54b19557557)
(br 162
(k 7 12 0xb4874aca644c704d893524bf1495c42e46a8c30c3524730594c3b5a5dc5dc64d656756906a8b4aca30c0c35a57f6b56b524c8874ae2ae8b88be95352409b3fcc75a415e524b31422ca5c99ea583d571026d1717d54cb898e30c674cf524a9)
(br 180
(k 7 13 0xa39d631c152568ae96667831e379862dc5ac7f97731c165574b333c7714905f9863983065ad13594b68c3b162caababa28e3fc16667a2ea58b58b7157166678b59865492614726c2dc678bf18617e4a8ab5bc2de292c197730cc98e61833fca386746196562c62cb35ac1d2b2851933674336c996630d772daae833ca38c92cc45c325770931367f98ea595e3120e65742e5891526185c59d2ba19257589047b125aca931cf5)
(k 8 15 0xbf96d1951ad3556b16b60c092226e8b3a32ae0aca0c71867a8abb3a2841da33d971b13fc9f85ba26b28ce876aaebb85f82e4548de68cc316533a55ccf0f537e1134dcab99e0af13330c898debf85ba7e2ca13a7a9fe638324619ea186abaeeb5b120d532aa49b11a9292748b5b121472d658d49163063b16b59772bcc48a96754103d46483d9fea985bcb338228455d8b5ac2cce098b595891653543259d644063b12548b91867a86c5895942c61e5653a5711890c90c951cb595e1a9392b594752561))))
(br 162
(k 8 15 0x39ad633d496049116319eae8578b91664e8c09590b4971354950c0aba564991621713a4b904cb02528b494b2c22d22a652d7d5242fe5ed5913f2fe565690790f5196b49615dca9aba1175f42924c8ad9861d25dd5d5642cc264265491d22c53306d34a5749304ca6661ad61fe15d3fce954d812742d674826461ad6a484a8a9a92ac84e85ad952da595492d217b525591845943b5532d2a5830e5ada13022d661d9552409d604e90c5b825ecd55641661ea2cdad5ac2bc6aab2595690acb02a9aba488ad8bb8bba3ac08524524b3264ce8c30af17e56c36d493a56b07aad632a1eadc865cff0ff59d7d604b699154c5f45f4e95a4137604e95c4a931c302638a9832d772a69993a3023022b2a993a618b88b8b020c74cd7d05faa62bcc31815dc2fd472a4eb)
(br 174
(br 72
(k 8 15 0x1d2524ac9422bc5f8a08af2a4186509661862a44e96e1d215eb386042c6b2859ad6cea921891fc5582cd892555907d3a4a116b15650411e2ac61ad615659a9219d5aca09a11e42cc990af04195e15e558935ac605533a41571e4e0b3a166c4841826caf2ace956430ca09590f23a4a127430c5b820caf26c5f8186c49495ac19e61ab2508ac9651ea2b2a49566a86185fd810691860fa3d5c11371bc9fad6c48a9b2a1d226e3d5890f55a57709b963525412a4c7)
(br 84
(k 8 14 0x1b1604ab8b889f2a6624c919d3122c6a48a9aae678a49811633025097e0ff14744c54d9732c54d570ceaee54c61d89604eb018ccb3ac5f85999e30caf08f0c4b3a133625a90af3a58108f5a432c6187f8c33d4578cb88f19360474aeeb882cc7a9fe0b3264af2262d2bb89984d94207b3fcf504c8de26c5595e15e1fe3d86917e4183d4264b31a5136242bc2262bc69624930932922ae12a5094933c264af0a1274c35ac352c08649810c09fe59859a261925087aad623d891570935c4e954c2740fab5a922925085983fc7d674cb504c7)
(k 8 16 0x28227c508b72e43d4b30931ea1421572ce378a12e41d25c93e22e2d661966302312ac8612ad7f055ad63025ad834fc2ce3a58109b524658a994603da92b585ad49504ab1810c48d21aa3c9ea02dafea996724c1065a56b3022d6605635245640f27aad6559667f98e13e35460c146bb96e2ce58c4cd773fc60cc3037997132599670b38418418c2748a14ccab16e12a20c0e23d96623cc309b98620c558598de49ad6126564c18c182b2418598decea66bba2e2ee2eecb9831775fc3fd631852fe0612ac61b3ab5a82638a095932caf0a494114132cc09fe1892825bb06189605770c91962ee59a8e2b25dcc30cb1812e4604c354ceb)))
(k 8 14 0xdb0a6b0e45c55cc3ad6266cd8d68955dcc714915e32c558a49851eec08ce8618a692a2b2c2b0228260c6056b524bb83a56b2ee5598e308598b71962bc618e617730c65ade059a2e22ec188baee638cb52c1412cccf0b33245acbf26629a4cc4cd7728e2de61cbf8af0b32de51ccb504eb03eb3607a8c08b32bd335342bd4b2aebb8a087a8fa61d8317719e60cc307ab061d2ad8a591e083675770b897d306ada921d25f45f58955d1706d8c355c67cab8abb4a58c186578e0926a6b020d21d22cd1d16250461a9229a55c9f95b3d56b31ca9)))))))
(br 182
(br 179
(k 8 14 0x22e0db1fe2ba36ccb70c6c9662d21feb887f8db0ff625650cb1b2ac83fd655ad9314d58c1326e8654ff32c5acdb10f3367587597e2d66caa632622ea586658f61c1b12e4f10365b13c4b56e41875bc18d61cf52ec45d4b36455d152bac4830cd51333366c8768999b2d29151a5304aeab21ba18222e574d532c3fceb0c11ea2b2788609ba618ae91736c1b68b8a69590f127cc3365692340f5514c79ba30e375b907aa8a6d8d894d3643321fea59873643d55d18f3958918329a63ca385d8c31b63743fce545d691172d629632e6657d54c34a6c8c147460ca99170d95ac7695d16b39589604a90595831b2605a518f1595bd9b1175a4332b296b1812ca2ca49b06c386e457ab23ad3304b86e9762a58f15b5bcae85497e618c394d58cb7)
(br 197
(k 8 15 0xbd0c136cb282cccf1ee1867a8ab9da3ac5a4dd22c2fcb18678db52c2fd6b364364b28b299e0c69b2574c315d355590d92ca6da1e1fe07a9653542fce53fd93039452c933fd9331c618c78c99572fca599e2b23c4c083c4c319eb4afa1333fcd918f07898658ccf43c9b11730e66c574b49472c65e82ccf11863dc7595e08bad2be90f55c2fa6d8c10ff1b6639891867a818952d412d6c994d364a91610b18584d95acff1775bd8703958f1712f56327e14563d4716530eb797e2de182b296b3022665ad8f16f3323645158f51d9b07293f5643d56f2ba58c58d6543cb7)
(br 89
(br 242
(k 8 15 0x1720b52e4ae99676816f3b5b932c2b23fc564c33558f0ca9412d2c799e186a49e21821827b9b60b7b7243ccb2ca7582d4ed05c9822d42c42fabfaa628e4f9d616f3c4574b91892d4ff0ed1622e4cf32c172c085885a99e28261ca552454c51cab19e659ca17217a0852f4910c0a1e5c9ca304db1870db17754d0f22e21e5a82949319e459b23f833cff0a49aa13222cd930c2d6679ee3ac31e789da1323dc17f3fc5a9aa14a67a9221e1aa5f97a2a633cd93949b0f115314d33c534c3182658898a50cb33ce50605532d6504e51826d86795e15e64c878c08cf2948b89916321e3acdb0b1a1e619b21455aca98224cf3fc7b8a99d61ca364679e2a49520cb16b514505630733fce517726651c2fd6b16328a728c3364594b193f1fe5dca39d60cb394608a93b4b7)
(k 8 14 0x7faee4fcb5987187296cf8548a3b6654d8f0ff0ed44c2fceb186b78356b7aee15d5dc5bd8f5649f86055d18f5656b0d92ee31a5058f54c5dd4b64c54c4ccbbb1e5eca596b0e5182165394c09da52d6f14b2d6c3afa14717b2a6c796f33c3fcc70e532c2de728bb18231c659da2a62dea39d61493fc524c309b3d463ce53541ec4984d99e18f5acc33648b0acade31e6d94b1411862b29995d5dc3645bca298163c60430c6aade3659b18f64cd387aaeea9a1e1fe5dc4cd8f27e31e5ed470d91ee1fe6cce55acb7))
(k 7 11 0x1172d65dc17e2dcf719f28e1162dd8f1767f85b85acb713e5d9ea05ba7e5bd8309996ebb9533ac2dc788bb98716e5bcf530cd90ae9da1dac787f99f2ee16b63d1339428c5acc33c41da89ade55ccf0f50b7294574bd0a516e7287a852d9321e2dcd90b79ea5e86c97e5485485b941292594e52b42b2768c3304db))))
(br 91
(br 196
(br 114
(k 7 10 0x16f0b3aeec08b587b9b6c78c09962d231d6516f2ee15b50456d810a10b7a666c94956461c6053f2deb2b06758ac8ad8c0ab25082ce63972284b4aca2ee56c4cc59ad62d22e5652f42d69f899ade6054917713f3025dc5dd8756c4cd6f0835ac24d67364ff)
(k 8 15 0x524549fe0b58b0b1659c59c24d8756cff2266e8579772ce5bd593645bc5bcf733c0af5ac8e841aee7b8d93542baac88ead66d8ac863aba21e1865bd5d3743fc56d692ce5bcc68db244354355690ff16b31c354c3196ae8ae9b64e86e82f6b59ba5dd5d2a45a860d670618b39fec390f1715bd5b2b2018e47b5e2cd6b61c2cd7b2b6a49b27a85e8ac9821726042d6ae9ea534a90659fe5a9da1a72ca1dac9ade141302b782fcb79823025bc9d16f45459cd956473cc085a95d43d5b06c86cb02b2831d5d1b2aca7ec185bc6756915d6049d15d2a4324ae96a2b22dec189f861b025bd5b18116ab39b27f8ad8b0ade5a4b386c876b02ac85e9811ea32d5d5dceb))
(br 210
(br 114
(k 7 10 0x6c9ee32c6381b263ab23d86c8cb0bb99628435ea68bb96f584d958c1cc63b16a08b18a30bf2c6c58b18b1ade5986caceb28b28c0ac616f64cc0a8e29262c316b7a822825949fab230ec0b060a550414aa0ade282b48ae81e59d5bd590ed604282ac8b50b3594c091ebb9d6302302a695906c9695342f44ccd95645aaee1491e42842ee6395aac8ac8c3ac26c8b0972b28b48a918731c2d6b198f52461c62d6f18b58cd9504ff)
(k 8 15 0x16f17b6545156b06495226581061ac65bc132c0ad6166b2a926c85eaba064a92372549b2b48b496a3026088e854ac62ba608549ea2ee28a535332ce16561c4ccc38585af11d675415dd631692c22dea0a8e1d358c63c136c7926099514b32fc58c2fcb36bc6bcaf05f8db58c45adeb59b216658c5bc54a825745a99e7b88e830d7d2caa28a688e94d186ad98b14d2d662d6319928a36565604574b2854895535692c21862d2c193316958c514b1ac2b39ba16a169196ae86da2a2d4574a92f45bc5955d30451ca6860aca6e85351518228e182acaba2d23e8b28caa8e5a8535832ee999921962d454a82042ac65bc61d615041feb197b5345bc33ab195b504a6b060ff336b798356458c998ac8675632145bc33a408bd58d615045bc5050f56c186b19335357716129a56499ace16f50547364eb02de75aca08527c54b02608b51612b22b2ae8a9514ed))
(br 203
(br 164
(k 7 11 0x6a8a286c86cad65749b3d43d4db0ff2ca58ce518733635ec19473ac1366c84986cac67a87f9ca0b52ba499333ac1ea26cd930c8f1451812c62c61fe30d6b514dd16336c30e7f98328e75830eb29fe60459459563514e52842ba7a8a28b59812de7a8c336458ce51473acb3)
(k 8 17 0x306498bd3fc3fcd91962ca514b9165172b18b191d0b32c6b59ee17229a6c9b614523ab39ba16f594cd9771672eea698328e758364bb061cff35e3746dad6ae96f2ce1af5ad6308b9b331ece96b306ad8658db51c1ba07d324d92a54d3d42ce574b7aca58c2ca7f98f56c1821d63fce51b2b2b062ca2b6575d933abb86c85dd5d3ac5a4cf51c3940b95dce558c0a930d631335dcd90e50d961d65026661cc93aca90c93646e8e55a54d6040f53245dccb28e758b39ba1332c6c0863d632ee5adc916921e1d69bab635ea39b22d22eead98d165604b198218d3642b67aad258cb522a2d608b3558b0d5654664b4aee3565dc305650c11ea6187a9aad4833cc10c32a581067982354b95745ac3ad470f531eb182a4c399358cd90608d92cc3658b5946bcc39331b62d64ccd916630cb1acea2ae21ba05c9eeb195d0b51b2b2b320a6ac66cb1a05999358cf75a4364b486caca2ba2cab78c7b5e3fcb939541))
(k 7 15 0xae8b493a30429c5a9172d66c8dd028c539b22c6c395d1594cd770d9166b58b599e31e2ba58c830b3ad6999aa7b8d98b30b58cf26d450b2ab2c585ad5919ebb860cb92d6b19ca1963942ba898658c5acaa299e768364578534ac9b2274aea1e2b243c56cd95bc5a86054d2d6549ea61887887aba30c30caf15d2b2b78bb8b2b0e59c604b3ab22b29fb0616f64c5758351ceb))))
(br 84
(br 203
(br 160
(k 7 13 0x16b534a99b2142ad96f14d2bc352b78b586eb52b4a922de659fe06f54931c5e86f4e934a1d2ce94d3643a4dd5a51d1492260c73a59d57433c5c4cc9b239419e7887f9ca18f3c4728dd1b1365af18f1ca3746db1607f99e78b3a1721b27f84748933c2bcc33a56907fa92292618cb57563)
(br 184
(k 8 13 0xb5ad2574575813fc304a69860de29a7f8604ff3241bcce812e65986b7864865aba7faa617757465a8e758ae8a6963604285450a12ba2f4574f5324ed169061a3a22acaa922a645c9b876ac6c08c096318154c6054518116b514b1a922c65155d33c2ac574cf186579d23122f431cf509998e22e65ace0c73fc515990bb093156639ea4548e8ae9171da3fcbe94519ec09420af18ea28ae9fe2d65d8eb3a4dd0a68a4ad6b49470c354c186a9b32186605630b5963524c98d3b023d465a8a2c63ac618bd4543fcb18a99372c6c086a4bd6ac658b58ceaa62a65ad891af26ebb8c33d55d36c4745dc8e8c356c2bc5aac608e9863fc7a8c391d58d495ac5acb4a8e2de2decc86d8659fe30d811870c76bd6316f19566cc099ea9858c759b60c961cff14a2d6678e48eb0ff1921b42e88d3c4c30eb4554d0db0db3a43a4cf1630e954c39274ad659cc3514d9)
(br 180
(k 8 12 0xc0aba0cf15eaeaee3363fc514d087a94b64d7717760d171171173d461afa2fac48324d91ba07d44c7a87f96323cdb1132c66783c54919231c524db189364b30d90d93d4c30d0b7a31ea28b13125dc30d633a56b0428f7324678c3065b3a29cc48f71866d8c38c1986758b39ba1833125f4c3061afad183fcc361c306498639662b66197b45ce947462c5996711d1d6648e51ba1b645c2e4b38c918e7f9b226645ccb1170fa29ccf0498eb2bc62c759673fc1fe3e9770ab5accf0638973fcdb30d4d)
(k 8 15 0xaba2a1135ac18e18e6d9575acf51952ee1ba32a6d9771fe7aaa6ae872a9a186067986c19a70768d930d8f58c32acda8e6243b414276a9a15e618d0ababb86745dd67514a394b0d9534342bb8ff574b7a2e28e0cf45c61ab62cea594d1675dcab96f0c358d1d1891da58c61c6cd890c966d9d0758c33243aced5bc1b6b79d230e3ad670619d6be8284c306c94263858d8732c748c3832d8731d673fc15d3fcdb0ae9b6758c723c74c30d7d336c78514abafa19536455ade58c58d4b189574cf54d81044d8918f604beaa60db4743a4694ff0e94747aafa30a618a2b2a16f3fc1bd3a51d455895ac4747a867a2618e33cff1d60eb674c309b19e2fa7f8eb0ff1b233cc33a55b0d908a8ca9e2dcaa613230d1d11d604186c0861b0ea6ac60bf9d6cd86488999e18933c6d9861ea1d27f98e3756b57549))))
(br 196
(br 122
(k 7 11 0x3743b454ccb06384c996b38a13758114d2d659ca59b62a632c54c27c479d6648b38a9afe2a6b797736c2ec6e8c30a12ce37e08e7f9b6638ed5ad5d1170605712855b0a5a2e30d67117186ab82d2ab986b583fc6d8379861665ec7bb02b58b5ade56d490b7ae22e21feb388bb7a5ac61cb390f30c30c4eb2a186ceb02a98368b48c36f430d67534d9)
(k 8 14 0x2ce55cdb0b39572ba61aee2ce32abf9571950c922a52ade19d11e64aba2ee3723a57f2ce5bc5bd7d605531810cb374176192ce847b0259cbd0e91ba5786e9962d6a4aba0b7a8234ac0ab61676042cec0992302c7aa61bd63cd2ad62eea685ad5b3022cea6ad26c829a5c8ae97a5a4db0b59532f45097e0b35acae96933c292b58c0aa65a4a6967364e53fc1810a116f33e5ed495aca699e728bb9710abb02b596905ac6f394bbaba6d87f8599532ee6d85f8b533c759b22d61575ac54cb5942ae9ba0a154ca586794d394ab86d8cf17f1875ad812aeae9da8985082cccf12614b09359cff16b284dd36459ca494d2ae6d8a08bb18131c45ccf16919e31c4545acc7ad2618618c724c5e8498bf19e1bd34a6c986c0ab6039b02b5861af61b2b7a920cf2d6618db0c324d573a418660c60d812eead9573ad1d))
(k 8 13 0xb18ab1eab58caa8e0c75ad1d06cad65f4c30678c31d2bb830c30d630ed44ccf22e0e931c7a8c32ad6b0e91b23d4574eb51c5ac2b663a2e1d261830ce933d1d0cb1ca33c264264c31772665ac8b9926ca9ac0860c60cc918f5343257730c63cbb99e14d3d51711d1ea3ad470728679b2598bf18e17e33cc30a299e74ad6b48374eb1921d65f8cb15618eb583647498e2fd1703a58f36464831ce95ac192a69ea2ee758ed30c18f3c4b598609b30cae8ed2c6a2830d5b2c68e91333d71)))
(br 77
(br 189
(k 8 14 0x2845142bd331ea638b3035e7a87aab2998b321e63aee266659561d21af26e2b2879b23743645f9d2c08b5a2a09f5dd5d02b2999162ccc183548b5acbf0d90e926660d5927c3644cd0f5dcf130c514515811593c44541da564cab1e146bb9e26184dd7729c26e2aed7aeeae8618c9aee63c30c768e506f11630cd951435ad78728d91e2378c30c32fd630e50ed6bd135accf09f196306558c197e28c3acb30608e5574b58ed33d470659aa196768e51d228a2667497e1d26782d4e930d17)
(br 114
(k 7 13 0x63ab263c67832d7f1812ba5dccf31e61d530ae99e19e5fad618122e638cb2e424ceb08312e28462ca71562cc56cac86c8bd5a45ad812ba17f575532fc2f42f45593a294694990e91537445d1691325a86057f1832d69f987594364c08c3acaa68a98c0ad62a6b2966638c08bf97752c0fa5e852cbd2455d33cff)
(k 8 14 0xc715e3dc12e5e9d63742bc3acb53023a62d4bd3a5690bd2ca1fe18e6493a33c3fc5a85a4ff1427a9aa1fe324619ba3b4564648649fe0bf90f54cbb89f324b53ac0f519d2ecc59aa7f8cf0bb1ba2d4ed09d3a4374eb2455d05acf531c618c09da1da0ce96530276ab2ae99e23a30cdd055a3a27c54c8e99e0bb2aeac89706789f2f461c6d604c33a461cc68749af574eb3041173245a98e09f3242f4bf3ac55ccf1962d2292ac9aa0cf1d630ce93743acf74546041868787aafe1813ac9f2b2a9816527cbb0c0ab274986c783d48f18118e30c095604604e930d5927d7707a86f17e61ad60ac9863dd812966780c73a55b2a6c985dd592b618f5ac5dd935a49f9762a61421d2b8969153585871535fc61d3f0a718630e99aee5ad810b51a55054b3fcd9)))
(k 7 13 0xd93ac5a4608b59b22d6564e91da2d65245ad692b2b786c827d593a5150ed57415b5649f3c4c30578b51ea177564524acb1e0b32bd6b3c4c33543b41664f8295593b5471152ba31e564f10aca66598c79775bc5bcae8ac9e23b56730c3d46ca2e6580f13a4a32bc3a51d063d593c4514ed2cc2d6ac85acac9b28a8ed0305593a55d0cdab229ac785648b5ac2aeacaee7898644ccf))))))))
(br 162
(br 161
(br 169
(br 103
(k 7 15 0x3563346445a48a95d66d7908fae2c68a491f5f421e26c69a3ec981467fb2eb983b45b4c33341da66aea0676cc7f86cc7fb86043b663fdc3334d58b9b9e1362a50f725790bcae65f4b69594545d43b5590d321ebc83fcb51a23b56d64d8f1150a332e12128cd32f26186695d15d18d5e57317365c30cd321c19aba8d9af2c7865cd326d570bcb325d41a6ab8bcae62ae2f2b98ab335c90599af5cddb0c68e7b3234d790d95a5150d964d77)
(k 8 20 0xa935655c5390e47cc7876c55b0e65cc793615647d771572ee61cc782a48ab1e0c79c254a1e0ceaba8798f61c13e689b759c9308a86c5573359b3762aedf9b319b6ac5d4c897d18f454ae8a968c31ecdb6e31ed79a70ab95233469aee31e4ba3e18f23c66c558d30dd25d1f65cc31773dc05a8a51da4f8ff32e668d306696a6c9661b73fc15743ccd27ca70c395732e539867586689306899a4f9970cd1a21a2574c13fc304ae85ccb30cd2adb30cb982334ff029d15152305731662f266855cc9af2344d3156bba3e31e47c47c47cd919a4183348f34c4b98730cdb))
(br 178
(br 187
(k 8 14 0x1865d831e5a8a722e15e5b9a6069aae6dc8f36c36e2bc4f97661b7e16a0b93b43b4a736c36ccc95933415736d7934c32266db719a19a578ab9a66182ec2bcc32f2db9568f8768a706c94e6d8669867f8558c79a61723a42d4f90a73642d569654172296599c22fa63cf90d929c2ec1fe53a96334e55e4142518b30c99ca55866cbc99163c36da12b25f4d31760dd3e46d866d793fc3e57d18b5654b45c73c1d28a9562b2698bb30c2e407f5e571304564cd0b30cd5e4e50dfa965ccbb3b4cf)
(k 8 14 0xb32e63162f2cba3e2baab85e5970b955ced1a50e55643947696a1595cd930cd0af64cd2b2a3220cd65d735e42e6768ab2ed8f05655d55c0cf1f2be99a45458c12eb1b225d81ba6799a2f68ab360ed2ec25c878f958cc597d2f6d2b1e59cc31a731e5f452c7582158f30458447c67ab20cf65d7933455c21d3f2eced02e65cb168f8335734fd5d043a7e09162da704fd752e55729c1760cd47c4bb3627d572ce619b634a5f4c599b09b049a9666cabb1615762ccdb1e6782ecd919a38455ccf12e6189f0cd86c9592fa698cdb1e7095e8b85753f060ae6cb8575733ac5cd8f1970a30af65d731730a33342f2669932ad8f33c5ec2ac2d46692ec7986066aba6d8af16e19b24cc359cff))
(br 172
(br 187
(k 8 15 0xcd1b61ca678394cf45c3d48f9861c229c728cf0d3071335330cf45c334608e53b4394394ed5d42dc6991714e3b41dad099e05c9da678678af3847586d8cf3dc2bcd35e5ef0af1ea674c31e437e3363351f36c1568b8728c13b4cf13334c2e2768db07334c67863d1f3846c870a2a6191e15e1b653861a660c136c66a3e0b911f2dc29ccd5e4f703846ca962ad1714b173156669da1da6199e52852c5cd1f31e31e8b827d8f3b4db072ae615e5599e1da0951b68f8af20cc308f23e23e618364c333c30caf34cbb02145d8cd47cb71560d91fc538f718f2ec69466cb70cf95629c5ccb9146668b99768f9b60db1c247870a3e2dcd304f97655c2ed1f0699911c24786c93e29ccd30c27cbd8699c21467b95e02bd9b2145ccab8d952d790c315e5d88f8a59b22bda133c364678679bf0cd52c33da5336ce838433cf766c55d4b5e436591634d1)
(k 8 15 0x6c94a182334d10a11a316326c35469b1a7a8d90d33a4bb0f51b23b470a3e18d2fa28c69868aea1a661aae5ec3845eced2aecf85395d0c119a768d15cc17922a64c8b3845f45d8c69935e4e91a2136326689ca0cd5e418d284cd5c45ccbb1a208d5e4e53b58f33c36659d8f076acecf99318f58c63d8b0344c7b3e31e67af233e0a71da3459f69c3542ed8f6cd1f5cc0bb63cd330c31e6dd7305388f9a2b98b988f99a76b3e0ba99e5f58b067aba3b48755c1b2bc85e59f21cc7ace2ae47cc366cdb0cd2c64fcc98d382accf66d7b0234ab5ec3445e4cf5cc2f668986c78578c11a230d673fc34c55c34ce10d93e4176ab9ca67862dbf2ce11ac79b617625c558d330d17))
(br 166
(br 180
(k 6 12 0x67cc3816ec59a28f85e51f33c36cc30cbb5e47c698be83457d2bcab0bc82dcaf5cc8f8bc9b26899e23e16e7a8d930c3d4344d90bc9a28f8cf9866daee1672ee33cd90d967c57a2e1a22e632e6c99e30cff)
(k 8 16 0xd95dc5b4c30cf1b66888b868b1e69c34e8f8cd8f963d8708fb0e1c11ca8f8f50bb19b1a6344cf0cd3958f1b21b27cb3ebb81b26d8d397634c578cd986cf82e6364db1da30d9f5dc878618cd3fc33e5dc7f8c31b22bccd63d675e445c23ebc87fae6d38b9b36ae8c794b14b31e3c95d1777243dc758cf0db34c619171a5392bb86d99a1b634c3d4cd0c33ad8f2e418631e6d9ea19eb99f23921dad487f8cf2f2b9863ce12bc374698b99b6dc830d8f1d6d5830ce10c33b51f0b918637465ccd0bb3445dcd33d4a90d105d861cbb3358f30c1a55ecc398d18f724b71b6bb81863e48f63d170b73fc68ccb9792ee679b2b8833ebc863c932e4db1fe1f22eebc99e19a3b45dc5dd7939463c769870cd344619c28f831ebc95d3846c4d11ba57859d791793363e58f2ee1fe2bd170bdb5e1c2cd98609f05daf2bb9b645c29c8f8bb30d8736561))
(k 8 14 0x2babe9730c32ba6999e2c6054ae25e49317159cb08bc84f8af5c4b09766181bd790548d355c5cd635c4cf63c59c356b38749675cc34430d6319559d8f5c4ff067af236c2ed6703457333c2ed675c42bc345a10af17633d795840db3445e4d333c33ca7176abaee0ff31e61861d8f36c6986c8ce8728ed1b33855731ebc86cac667859c7f9b233ec795764434c1ba6c99e1ca364bb0679c257ac22d23740a919a2ed67179574c31b67a8634396a5b3e67aae1ba19a13e5d8d361cc99975240af55c34ccf5e58f5f41764f82ed752c20f513e5db5e6c83d4bb976176668c136c63caf0f50cd63c106619b27f859d8f0af55c6c9a62960d35858f0c79c2579490cda9633663cd355ccf5c517)))))
(br 112
(br 182
(br 188
(br 166
(k 8 17 0x2e50f1a23e41bb67db10a56740d2e08d136238223ed8b3ecd82b5b164416b66c7c962c084cca361ccd0e55a41ca568b91322943cb920bf3344c8a5364334c0861ccd302688d92d2724850469723442dc66d67294be8348d93351503454734c19e33e69a8ed18cd99714767cc3b6606d9a6d98cf5dc59cbbaa630e7fa9633e34c1d13657717756ca983fdc30ff54d676ac644704de8deaced581eac8b82684deb3e22a6f421eedb82b48438a3ae25adc930ec78a396716719f21ebbbe610ac785f90e61d9d05dc70cbbb3ecd8e19b733ec78f21c359c1feb3aa619ebb91e28ec58e1b0e316282cf99b29433643d7729638630d672a65c59747c34ca98cb854d8f70c68b2231e28c20c2d665d0f2b4c31532fc34465dc934d7d17761d57030d5b63c3e54734e296cd84daa61f256c65d4b2ae19163d5333c7056b604a9)
(br 106
(k 7 13 0xcd2c42a64988d14b2ba4c9660851664985f95619a58842915264454428578d93349b5ac1b2b58b58d9174b90e519a5682ac21c679020c313627d8f19ebeaa617e326a09fe2a62ac26c669a61b259a8e08d136668aba2a1a642ad6e186986987f98e15a67936136618368b111a1626686695a65847c22ccf52c8a826d1f3341e4af0b55a46c9660b31e433c5996a22c6c8e52e59705245a9261ca4c8da15e5682fce5234d1)
(br 226
(k 7 11 0x14b0cf0cf34c64d8f30ebb833d4b2cecd8ab97d0bf986d28d28c7b26cd98105498f264c09f2b586956730e64c30d6b2ba52d7108d0b53e43e4cd2ba1b152c5dda52ba6042fec098f3e49905f9522cecd85a8e552cc0828c9f0d11a4cd2b459ce08d12ba2d22a4b11a52d2bb90aa38bf98f18734a152c7ab61f2a58c395b19d5dcc7b265ad41)
(br 216
(k 7 13 0xb29a106d11f302a98bb9531a2296de98151c17e36ad61e35aca3977684a9066d471b954ca95a42fab4833c4789f3345acbf1b451c47cab9c317ea996b2a4691670b39a166d471b954c1c155c8f8dabe8ab9b9302b582d4728bf1b56517d2d68a85ac8d1ca2ca5ac5f96a7c9320b33344c8234790da334b11812b45745a459866aca344792d43946908d3e471)
(k 8 16 0x2962ca16a4c8e094b525990a0b26102d2ad22d636a2facc8ccad6a499a2d2e48a38a395b5dc6e4a48dcb1eb581b5d10cbad2dcaa61b95a5412a410a2d2604688d22fa724c79e937a32e0a091eedad2dc9a11bd5ac0d243ba25495a2d2684336b59990a9394ae8d159c1b655a1e282744d0b263e48d0d0854a824294a0752a4528d38a32ca4298d3341f2d08668a95f413631c69c439662ae5f96a3365f47c94a14b0bb946be8c0b36e8823dbd644a90c31492d4698cd2b5530599521962cccd15a16634c2cccf1f25a855ca91573e4bf51c14abe8f915231acdad61862fc658f90f9365411759d)))))
(br 179
(k 7 11 0x362152d282a5b130ea582d4d50cdad6336c3bd22d6a69b23620b32d4d91522e414b2a419644965335b12b5990d89861a6355170d52d65a8c9b0e7c87286196b362549991b217d6745ac5ad473624c9f233aa9b021a635622ac799330245c605b154c1b6c99530beaa631ec98b74cc61aee0d89a245cd31bb3860bf1aa49b56998be98f54d471772a663c694c353569)
(br 143
(k 7 13 0x11e11e558b734c5342a5632b60a963c149334ad0cd6c4db06058f32ed1afaa982a5712d2bb986181063ae22d5c92e418631c66ac2cc9da1fe0a95a4c8832c6190ecb8d699333a6c5811995fd5302bcab32c2dcd30b4a9a61aee998525652e22ca5c46db1e3fc6657761c166099644a998729654854b4adc8c9861b1e1477a5a50c35341862e966177534b73642d4728a98c79472a6ce8a3b4a16e64c6c4c9b2ebb95219352dad5a541)
(br 89
(br 197
(k 6 11 0x7b8f92447581e4b931c594b50cf2965486e4b908d19a52c51d613027c87c9172ca5dc3347ca8ecc8a09172fab495e1a62eeb48b53d414158c5054b1744c8d51711f22d45ac5a99ab082e8a5534d9)
(k 8 16 0x5ad8f27e51ca5864c2b553604931530b497f31ea98af65c1527299e4cc08d1e4af17f3943e4cd0cd63d4732c3e42d464c8d089334568d56656517116b3346a86aa9a264d907b8cf0399aa99ad652c355535242d65045d34e67c5fca599f51c2a58f29a133296bb85cd6b14b2d6cd8a5aee5957f7cc292668b4828d472d6b0823565524b50cd224234a0952294594448619412a4ad08d18f5a54d6941ca2a42bcc30a92d5692821775a454aba22e30cf90bfad62feb28b5b1e2fe45d5352487066866ad6a48b50cd3e43c85ccb522a29672ad2364d567452c2dcdc9932e4296c98c788b54ca385696e0dda66c784cd475fcc3afab482354b08d244728a916a60415eb599a7c8a98bea8e604b59656642942d464d4b6746a8cd3641f21b44686195a334334d52cab58bf99d34e64d53525c1))
(br 197
(k 8 12 0x1812820db28e5acbf03358f2fc9f96e6c82e6b8b9235a6e58114d364b90cd3920bf365410bf5842fc2fcd317230d813e409f364499aa1ee1a6a385c99324d616641a758cdb31e18f0b74ccd31b631c24c6986ca665fad61a758cb9863d631263865fcd35accf0b59a616e99aee19927e69869869941302579f2a38d616533c17eb1a2e1652fc7b99716555c9fb1e1a6bb8618cb98f24c55c2ae698c3126c799e3dd6b063d9b28c28cbf0cf96a574a08af27e63cd351c8f)
(k 8 16 0xb28c39522fac08ae8d12820af5dca0b1e31e8b8a0afe31e1aa34caf51cc3ad231e5a415e5fa82326334d1147604f9057ad630e16ea09366c8694685932fe3365fd3330eb58c997f54d490c794768c5a4d33022b65a5932920a0b26302a994a0da524b51da2924693217230e5485c8a9326c7854b0215eb488b9531655ad490b51867a95a0e23d41eab495ad88c08c8b922eeb4a9a0a396a698428a933e55cc39472fc55ca49a221e618be86c8c7acab0854c6956b63cbe8b5b0ea48c08d351ccd16919aa685885898616e31ca51691f2364b51872c654c21ca995b63c342a4aae33e282c7a8e5f89a11645ca084d98617d524b51ea2e8578a0b7266432ec79650cd45c5ad87524ad6748f))))))
(br 203
(br 164
(k 8 14 0xc756cbf9690cd5c431eab867ab612aae863d630db5e411e618c799eab82bcc33a5714742ba6d98f15d3fc52cc395b2fe8b8336be9b30cd63ccf2d45ec63d5b30d650cf18e0ff31c24caf1332ac136b199e18e6d82d4e911e2dcd36942d436d710cf30c2e2c391e187674b30db5f414226dc933235469423d0f332568ce973365793343744d8d30bc9a6558b310f2dc1626790f31c2946c9b6c9823cd307259b5f48e98e0b366ccf067afa3a4c319b1d22cc6746e9621b68e85699d30d6911d39a33437231ca116626d9d1ea11623ac795abc95219935e1bad094208b3742a49b1eae08638a167458c2e6638d32bc6185796a748bf84d99e3fcb35756b06757952cb98b9847af2c786ecceb1ebe84d9632fa2f233d8f6bc33c18e5086199ee08e9067afa52d795fc5fc6ac4d866986be8b4b022fa67436cad5e51f0b30ce8fe658cd97333c6dc6698130e5ccc73fd53)
(br 188
(br 122
(k 7 14 0x9d0ad1842e45f49d09d2855d15d2d4274d903544c8d115a698d951c594db0db0d951d4d22e09b2c68faa6a58a982dcd32b47695d0a99a6ce86c88799615e23cd30811b630cb589331c5b8639da1a656a9a548558d90a99321563796b0992dc5c4a996a14d2dcd134c7b8575171565c4a695331c23c658ad1562dc54cc736c85)
(br 86
(k 7 12 0x14b0409170a69a66888b2e434c65849887946689711a485065a9660419634cc08d2428da1992cc1565c8cf2046896a1a619630832c5cc32d6928c69a9634828c658d352cb906896513222ca9a9a63451d9d604e50870af3442ca6788745c5c4478d130ccd066966126698c308f9861a649869a8e3fcaf0af1fe6588e8c30d354c55d7314b1a6302a997321eb48bb95358c282b99575accf16717350459c59caf51c59d4d0af16763d6b2dca9)
(br 206
(k 8 17 0x2ac5799a0f92143c96229a5483c93a0334cf17428d4d11a5486188b9472ca66b320b71964289d16a7c8678ab18e0cf32c6395230d53033cab33433d4d16e64cc08a939436ca39772a6342b2aba5086d95316328c5b8b18a316354cc71992ba6191e13a13a418274c7186508b2947574e905793a034c6191a548728619f24e8a999a298a9823c6199a18654aee1527fb7e11a23e6690e066ad6678ff2845d031c6794223e4e8af334468cc8679caa59aa0cf2344e8810ff19e728f930214722d4b03fc8b54cb28b98c35ac9999aa6833cbb8ff5341fe45aca19ed0aba59846859547147342bb87faa6ae8668a511a5745905dc9d342ae8a50d93348115d0ba08b5354b14b3542dccd14b16a6c9ca19a364c08853e418e4e867a9a174428a69465493610612628cb50832a4534a50598851fc678a923428c55c8d23cd1)
(br 50
(k 8 19 0xab83645490a2e5670668d92845488a8a91da4cbb219ad882e408b3345c942b88e51f2e480a99562bc36cc31163c9421424d99a2e44c9156c42c5690cd14a2e41ec30c8b1066886991e26c334a1191214a9534142274c709d36c474a918610a699d21a75ccd88429730f9132d8aa62e658ce918f5ac33cc791f1b31fec08b9ad6a68668e90853e5657342a66348e9652fa2a499050aca2bce28759da2e2594b5953334504b8b1a42845443c468af2a447c2d65099e6698628e26c604b90c32a41fc2ac8f0852bcd134c17d47d694cc18f21c6397223e6185a51f11f334b29812ac186508639722c4cf06691e31c3444599e548ff54d4d05889d17d2a4c715e132698c33a5e5)
(k 8 17 0x47c0cf23ec9aa6b898f3021b154c6c5c95cc58d4b18f5acb28342bb9472a64c9655746c41ca3447faa6c08659c913209d10a578bba1e5cabaa6854d7317358cb58aeaca7486696b36431a3c876b0231a13a3b54b09d1dac0b621a28a8535b113a2ae29ac0b8aae86a8d89426682bc991712e4669b217d0a6b3654d8157463c51d712fa1a652cbeaa6ab8dc95729ab5b92068a966054d23a362aead22e210a2d4ed2fa2ae1feb2aba2ba4e8578b53e4e97944d)))))
(br 180
(br 206
(k 8 16 0xdfb0e479810a0baa282aeafe29621ebb99b10f33eb5b162ee594d6a3e1775344cce1afab380a958ccf0d323c671d326658dcf0cf43d8f0a915d2d42a48d1222741ad244d114b3942142045f3a4126658cf2a62cc24c579a6122234349865495a1d20c74cc274568b534c2ac699872cc56cc32a6238678c71866e9360a92345742148d2d434c5a8e51a209333c344a09a6548c32b42b49d23c45c998f1aee5ac5dd5306daeec988faf6604837042b46d88b8b396e33c6192a29622a4a96622a4088a8f70a690a6988d34416e8785dd331865aca095e11a6c822e505770670dea396b2bc479a61a6364cf0a095e689520d92a4659ca1652dc658578a930c5dc5dccf1fe5fcb35748906bc87ac6c78b19335dc16699a8e54c54cb191e518598c78639fe999870db3663fcc79a24745756502a4aeaee7f99b0ff6cc7258f0a936d410a09b60b3574ff31ea982b4cf18e0cf15e54993177574b35ad73)
(k 8 18 0x22a15e5941a2a395347c5958b0e959cdd1411ad2d66859311f1536f45cd412a4c095a0b99b3342549660ff5cd1f0bb87fb7e6898759d4d1472a634a29ade83454d60451d150a6a8eae8ae9aa5981fe575735342baa69ea364c08a6b1eb38374850c79a2266bb8548c7aee61868b0261d4d47c54c8e95d05caba2ba5aaca74b220699932bcb9aee5c4be8b98579731fe68a9a16aa98454d2b626058f0c795e6182d65054d2a45f41bc658f50bbace5789b0d15f4a92b46b4beb2613a8a86797f52c3555d2cc2bc16730caf19e598aead6c58275b10bea8e16aa98c32b42e654d330c36fc604c798b0af5dcbe9a205b9a2b9b46316a0a9a8f8475b10b30f5234619410a9574b5a9a0cf16b5348532629ac086d86894134c36d7d09333ca91865691e2ca16a568a096b165574618b524c2746f4d695a5f51f17d36a28222c274c71866e8678c32b4af3a5c1))
(br 160
(k 7 13 0xab594594db18e32c3e46c815a5c8d2912cc8469b23a47caca0ad2e4d28f93923927488e94d3657121464c2e674ac61632d65cdc9534cc99533a5481b6bbaca2cab9a9606db221bae087f869ad606d94263ae6e48c88b5594e90a10b5977284d798b5cc264c8aca2e6214578cb0892859d6655d)
(br 184
(k 8 14 0x17214a308ae9d21725a87485c9530e95759914d3e4172b1850aba35e47d4d724850a991f2b419ea99d25ac3b47ca9a085664374e9574a9056942152c599a2d616b21454a3a334d908e8e68c5bda715b929a548d88d8ace23c428174b331659ca9167604f9042a3e10a335670d895210e668892b45adc56642143344a9c9534d90850dd2a62b45ad1d2a48a9d2da8428308a99572a4ad1aa15d534534ed069aa623cad72455cb39332d618e768c99152d430ca98b57241526eaba74864c610b396e5ac5299a08d11266b622aee48428a10e9295810b588f534ab8beace3a4a91b51ea5a9f21aa39a669b2e0838a6690a35418e7687b5532ce5695d29a548a688eb3210aae87691d29a574610569da574a92e40852d5990c9aa6548e48ff574e90354a111e6686aa3a3923354d36591)
(k 7 13 0xb394b45c664ceaba07c9428b8ccaba31eab88b88b9f2b3afa0748f95f43e59d23ab38b38ed266bb95705c9d2aea8e1472eeae836c7c972b9823cf956c6ca9a1da2cc36461c6c4ceace1323a4a6ae6639fe10e2e6638639862e6bba3e2ce3fc8f17329a2e6be95d33c5f4bbb1ea985c8598cb0f92e42bcc32641151f24a8ed30c12a6eaba7484c8e930e19a8b8ed1c1575990cd36565))))))
(br 210
(br 86
(br 102
(k 7 11 0x6d2e211623cb58a106127447430c284815f46d5e414732c5791f5e4750c08ceab2cc8921332d6ac85c4c36648916b0895945acc09710c398f6756523c52cd589b2cc45c36d6b17d2d433accaca50861a3e19d23a308a95e549)
(k 8 15 0x34c34d410af344458f70af1a6b381143454134c578eb23c2662046d8cb1727589991708f344d31242825c4eb1a6266332a08da26606f34c8fa824a9122662f28b8d15240ff3acbf19e04a8dea09a674851c60499996758db1a25ac136b599e1265341262f250ad632ab3a1e6181029995b1325b91719e0bba2eb4868ae222e5ad792342f2b58b5ace56ca698629228e5ad7916b5a42645acc356d1d34c28ebf8ceaee63c196bcac62c6b883457956c5a4bcad6a09520db15608a2045045ac8e8de548992dcd31590815e42648b941179604a932c5046582291d34cb916904792ac082bd6b0af6045091f2a4c30d31963022a4c35249d0a499e11d5ac594491471562fc24c34c8f33cb90bf3a4850ff16b0d351c47cc32e4186bc9321b5186b5a9239845cd31a233c66d4952c1a61a6a38ab95b2c65dccf23c12658ccf1fe2cc10a4996e688c309328219e618b70852fc0ea5b8c314124c30ccf34d6b2a4b5))
(br 110
(k 8 17 0xa916e30cda8a50d118b6c43343565b8ab34d67186b08549427c85c4698c75ac2fe5096130ce90b28674d12bc2bcb29320579a230c558a522451cb28b595d18657932b3ac22845482fc584c75ac284c33a59917119a264548e96442ce4c8b38b298b17759c619326759904aaca0a14cc5f86395e24c6d8559a633c284c35ace909d31659c56cb39522942c25b832c274b734d6717e2ce61932186748619427cb0217f1e428cbf97734416b4cd7311d2ee5f57f2a40b71566892a22e548578ad952b5b1e0d315e688bb9462d64fc5358f2a58b0429522d645c34d4717716b63d8b2dc9d024caf3444e82fcaf0f923a5dccb29a23a639521aa5742a5171a25bace28e1a62a57717715299a3e09d0c72a56b3a415e4a89d30d6915b0548cd18e34c6aa6615e2744cca93a4574c09422fed08c35ac0d3186999d2b88748cd13207fb0e5fcc790a50aca47d49)
(br 122
(k 7 14 0x1a64c9aa2d25a8a38b58698c32d6548d15a4365596740d95e56b06991a2146cab238a6c5716346b4264d6b026845754905fcf9635790db06a98eb5863977342bca2e07cad6c08b5ad2c787c96b01e4c71a64a8f9674674c31320892d2ceabaac86582b26aaba5e45a9a6a393a1c118b2ce2243559d5a4a49810b33024c87c8ae8f2bc93a13254afa0c72a4ed)
(br 74
(k 8 17 0x790d3674674b496a0a10c22b223cb5b1a5f8b09721592d6399866c8a91691b62921f2292d6b02b585a8bba2eb086aa8e35a19b674bb98f316b498d5043545c88b98d2ee504c756416b24c8fac25646047130c9d1470e495b584b49595cc55d9103fce9504504715771772d6a3ad2079275596740a10d7b32585bf5fcc9ad62d6bd9875245a4e68428e96442d5495955d0d5030c991aa47c748da07fad67493aa4afa31e644618c082d6df8c3605610daaeec580f2688c35858f0d164422c5789d16509d6048f0578d35dc6458f47cb90d1177186df95d59d691320e9b025c5330d504eb1e61bd20d5186605e95ac30c990c8b3aae856c8f8f211a699a2ac863cb38bbb162eec8ad230ca08bbb02548678428b49812ce2ccaf3dc618b49812742745486890a11ec08b334cf918728223e9982b661b1e19eb585f91f3fca391617e7c8b58cf04c87a7c96616b604b89420c35ad673654d)
(br 38
(br 242
(k 7 15 0x1811812facc8cc99d19157468ab20c31962d55d08d3446b46895d645690b49a33542841b2725912e54d1573a43557f5c406998d2ba3c85790a5c8d923453476842aba4c8c68ed2ba5a851d5d16b6b49d16b076b3234489335611992fa2b22feb5b922b25f5d51610cd2fa6aae216b5c4e90d123ab48ab8e92d2aeaf2019a59afe142adb5a2d28e8508d693a1aa8eb42b586a89d0b53a4574995f46746057d56549)
(k 8 12 0xd89d51771475955d2e26042645742154d2e41aa10aa691f2e571724604408a6ae26c8344b8a9a2e27685299a2745355d5642d62b26a9710c3584cd2ca574354bc8c0bb28ea920855842e2564d50a5584cd0bcac68e8b09495759916513a6347682746d574528768b2aba5a9d2112354428bc96a1771644494a16a5a45091a1120a3b364ead22ca7484e830c9d72466ab21413a4725690cd5656b5742845dcbc8bcab2ae8a57545ecbf8b5b022d6d384cd7f66cc78668b596abe85aca1474061224cd046ad65aacaa48146448ac86d98f28e5190a668a48a09791e4b507b8d31e48d3459d))
(k 8 13 0x2d44cb623a4112688b51616c4cd37a1672a47c85499a3444c86d1410c898b5a4d116726485068ae22a4a55341492d28e8a12ba5a8a681e5612d4548890449593027c95d089044936b5a92112548ea2c25ac2fc618b35648d3345646c8f91690a15244906588f986b4949030986196aeab24482249b5842b2504c71b67493a08f0b24284285ac85524a11121d42d4d51a20a92cc2a451cb5186478cd98f054966a3b861492d4126284bf3640af2fd692a56b0b51b22a4a50599a6156214504b5926524b50d310aac9a2468688659410d310a6891a284564a55340a31648d15919623c7910a1172922c8309f2528c09522b230c2a56b2245e4575592843e42bc8905190abc94909f0851465283c8ab23559344cd0d59d))))))
(br 231
(br 187
(br 192
(k 7 14 0x59b3a6891714b3b44dc4dccd0cb15ea5829a4c9f2132ea8429a269869b32bc8179344aea8e2ba2ce68b7e45c45ccf34cadbc61a633ad5863a6e21eb3833ece9cd23a68834caf574394759daa38ae8d314b3b4cf64c2dc7f8ada3a5643826747484caf26d8b395b2dcacaba19e2ce5b82b4ae99d5e5591793fcd10679422cc3aa57579564749dab98376adb66618ce8bca1e0acaf2cea9633ac38688679da33aac8dc8e919e2ccff5cd53)
(br 82
(k 7 13 0x1673160c71960c2c9a665042bcab8cb3459d0214d1675a106695a3a4282568cd675995642144c8e6a9a18d26455c5c90a15261c214d1534764cb6d4748234cb04d96a1368b99a09b2a472a9a3a429a549a2ce84295abc81d9335b518b374850508af2aebc8d9534334ad0af3a57105e4cb35ac98ca97958c196c99636742f21a2ce90a454344cd5cd61)
(br 104
(k 8 14 0xdb2dc1522d41acb728c4f99e0d633ca998e34c0cf5e57318b066b1e2b57928c5e45b859c55a660d62ce55a8ec79a619e63cb313313328cb186a8a306b2145688f5e42d46696616e146a3851c9511255866ab269b3a19e33aac98657831cbc946146678af0db34c33cc355c54c27c59cbc95615e6182ac812dd3317906693ec783f89f0a32bd9d169296574ce966a3815aceaf2ad84683948d10abc99e6585e54b0cb1b634c851c92b233acc96957451c9b9522d4f5)
(br 214
(k 6 10 0x1b92fe644b983551d1732ce6694d364594ae9d222e644b9833cff1bf63c5b96a1ea2dc6c8ceae632cc9a6630d6915d15d5ccc98b98d933561)
(br 71
(k 7 11 0x2acd30b719aa38364b333c156bcab614b2ba50437e5596a698335b32cde30adb6661855daf0b718633d5b58c0d9aaecc9ab5e433cd5b1a654ad8a09592d259d8f54c3ac31e559a62a60d6d59b60b52ba698b719aa3850836d170b32d4d933d93)
(k 8 16 0xcc8e6b22684c69951bf64c6dc5cd9906c8d351c32caf19ec9869858c853262b4cf196cea8215e2c66ccc98b333d170eb1a6998679860cf64cb98ac9734cccd0b50b316a2d25e49d23a2825a4bcb26ce813a42b3ada8755592f266445c5aae2e685b8c333a6e85059d186a68b88595cd64ced1591b92e6c9b1a39a36a73476af229ab4829ae8af26859d2a4634734c6859b6ab89990b996611a3885590a1cd5946c98d26c35438996bc832d5915945c5a832d5933261b3a186b099a1a11ab62d711cd56464d610b998b5c45c559193585b514d0d0b82ae9b55a4504ae8ac95d2b6e68da8e939a76b321c5284764cb19b30e382cf85cd9f63ccc876b26e68e68b31996d4264e90685cd5c4a1474342e68f557466c2bc59b1e2854d5e453428ee89a12a445cb9baa58429abc9862f2b28bc8bcb8a142d0aba2e62e6b0b3228e316c78c7b4236569066a662f2c98dfabaac8274e91592842855d5059d7bc79))))))
(br 163
(br 191
(k 7 11 0x12619a758ab19b0fe0b62667593e52c2ba728a917928cab0a12662ccaf32c2a6346658fe0fe5985e4a31662649f36c1b626c7f08e85caba4c89f96a2ce0fe8e95d33a6880d657b66379262ce1a21d21a23596764caf1671bc669563023e45795d19a3b9a62f22b2574b294235e52c9b0728af64c688b508e99d64caeaf2498c985795245c5e55d0af2d4d30355931b6bc9812e25755305194b2d4ae8ed15326c6cc6f2cccf)
(k 8 14 0x33e68d572a6c083ad8118167d6719d2e22cec886558158456c6046059559c59d915a5930ccb22584b896919159d8f067db356c5a55315369c67c67d5b68c27c47c5b9a636c24c4d8d333c296498db1967f856cd367c758af64c34cc78e1834d936bc6f4cea96cf82bd931a675ace09f33a33c674ff2baa9b36bc82cdc30d10c6698605796cc2dcad865b2633eb39560658c6419b305b8c633c0b11acb76ccd30f519647cc78d9b0223e2bdbf2ad9105999e9b837ab488bb3a33ac0868a9a55d911cd19d5a43ac34caf53464cd9acabc87faba1463fda366d7b))
(br 169
(br 188
(k 8 16 0x33430c930c334c8f15608b334548ab18124cbf0c31523442cc659024f84688792667869869b023ac9b1b719a372335930c6b9256874b0257430c56b3aac811663c9f3ac58ccf29413a3341ec27c792a4c30bf57424cd118d02858f5342a4ad3acae93217e5fc679a758cdb1811416746758d0cd86898143ddb10f634372c998133aacb1e19347c87b4e52c6348fb5e3026647245fb1eb98dc8acb8617e24c6dae60cf6654b55c37a6d4d88c7b4ef28abb1ac3b661ca3ac29a6d99a0e92a46684fb026187289f32c5042ac5950f2aec38d58f52aed797331c55c6ccb1afe10f6cd8f0569522d466986679da30257466cce849b025f8aeb5e09314667a961590d15cccd30209e54b1e2ba3645094b05f9b2669af61cff)
(k 8 15 0x2d21ad59463c0d56758f5a55b15b605870ceb1e16930e61b02b38b38a4b2614d382b3b0eb88c388f8c08c0aae4f84fb0ed9861d0f31a14a36cbf302758ab99e1b619d27cc684fad224ceb16933d8f18f0a919a282c3b3a604ff5cc734725ad1ad1651d2d18df96566cc7b0215a6041d2c0b9aca98d0c7b9acc83b4c3b022e6ccb6a186ce8b89b532a634cea823921936b5653326054905688fb9aca8df95b66456c6196567422a60466a3e33a74b6a35e6758d5657f))
(br 139
(k 8 17 0x6c8c59f266452cb30a5b4615e1fec399b0cd6dca58ceaba3c9935e45fd4901b6b1b0e64d492ced686b563296b48c58adb1e55cb38d098f1fec391e0c355c61d5b31652cb38b3057ace698ad96764d8106199f59c59d9331e61c0af34d67266c58bc8cfb2233ec585f8d9ba6126c5b0e316c7861aceb18698b199ea5899afe15d34cd5830ca10a158ccf0bcb6658c9316359d575c418f2a5791650ff5e59317917967461d651692e2c7ac62ca33aadafe1875e54b50428cce8cb1662bc2826393a3b462cb397f57467464cae85793ab39a6046b3a678578bf6fc2fc2bc47b3ab284293e6686994108f14b64d652b45744dcaeb020a1674ad93733423cad30d59)
(br 127
(k 7 12 0x5a4bd8b4b1e2d2c38c3863c3348d6fc6aae6bc86695b29664cb18cf99b5cc58c344cdae6c7833d4b336bf8bc8d127e2babf9aaac8c799f18f5fc32649b0e17f5e4c3a962f25fd630b4a9a5c458db70e92b217e33d6364c2b2428a92e2508534a931e31edb8c9b0ebc8578cb52c18e7493f5757350431e60463d7356c0c624c6b42fc63956c9ab6c38b99911875e433aa08b563d6317b0e95ccc9a7e3263661d2d6ac6336ae9815fd65)
(br 109
(k 7 15 0x18709f296bf80cf28c5f89362d3713f3ac5351f2fe1a2564a0b3eb98c5aae181594b89862f25945e430d4d59cb18316c89c359c2babc995195604cd8f92ca47d730cf58d590ed0cd1a63263aced316b39630bcae6ae8c35c5a71730c3b0264cb9aca2ae59cb9875aca768326b3b3e1262b251b16688879ab181356ab9861722fc6887699eb181d63dc855cc58d935058f)
(k 8 15 0x2b267c2cd8b0b894d5cc2e6a694634c534ac98629ab2aae2f212633aa09790b52ccaf0bcae65945989362c0935c5572b261a6e17356c8e8518b353428c2bd7334423c6b464c8f594b50292b29263459558c56cb295719f316b99633b42bc67d5b05a8c59b2428a958d410a686c95918753461ca96055b0e18c0b223e5790a69b2b29591815c55717158c054af26742a5915340d5285791d2b8aae2d229ac084e8a95e55b1692e2b185c54d0c8a9a4aab28a8595d323a70c54ace2c219e5357103459115b4dcb8847aae59d4d5e43e4ccaca0cf11eb098111f3446d54d1811a25699d564cd30d8f)))))))
(br 217
(br 165
(k 8 13 0x51c54c4993e43c3944fa3e1472a45e5531fc47c6596631628e659171793fcaf08faa62a67f8b31632e662cc3858d9f0a6af2156b28a6ac2c39fe4998e1da046af2c9855aee116b9aa62eeb1815ea3b1658cb9815257b3a33a8b8ed0ed196302578d91a22d5795dcb30d11bf64cad85e4d15ccc5855c1ac59b3abc9162ae56cb998b3b456c5e5630af2aec5a2e4999e12617215a32ca927c32cab04795666861d1f2cc3b4498b322e6782f25298b172498499561264798e6d8358bb8bcb16a382f25c54762c37ebcaee8b85e4ab0bcb3e282c5a8e066a8e54d7955c36d8723c2e219abca8e2f2a9a3e08f2cc5e40635dcaf2cd1733cd3)
(br 102
(br 188
(br 86
(k 6 12 0xca9b539a6042159d05082391627da32ee0a110c870b599e4d86995315e47843a3e5485ac2a53322e4388b899ad64088b90a19e56c8b836b1a4784f8ab344691cd3025f559)
(k 8 16 0x1651f238827cb105ac792c49b079274524735710c68f2728c6b32509aa1b22c4408793ca2745ccc696ab08c69490ecae2302a484d9f2345cd2144d05f9593b223c688559364284e8f96c422c274c304f91a294d15847349985c4796c4215c52841f24d8a905499e2d6998878ab54ca116b2fc63c8f9573442aec782c4c3850ae63c8f9152d88284a964428439452b921a458b1afea9a3281991e46c9530713e49b11f32c364bf2146045ccc68b59a251c790d1564564b998d3e45c47c9b2b084d9711f22ae548b99575ac61c5994a0a947ca39962fc3e45491e1623565488d079214d1535b51330698cf0d370c34daf156ed8a998f18d5ad0f26c5acb309f08d6343e4a51525f84286991e22c5358d3445f4b194d2ee17ea989b94a59433c6c89b21e1aa21cbf5ac6bd811a2d387286654906790f1e4e5152605a7284166cf8bf09f34463c8b5cc6dcc985285f8b2c0854c2ea92508728d11e43e4d95659d))
(br 164
(k 7 11 0x6bcab858da10ad2cc2b5815ac5c5530b88caaf63b247d81735590b596647d6117319b16e142b596a2b647cc359472456cb9b5666436cd58b32b62b647839b5e15956cb2a3e56afa2ca2b2b5817e9bad656ca9b022ca19ecd8ff31ebd8ad843d5b5fcbd8adaae5645ad655f59d)
(k 8 16 0x2b6364c59733322ae54cad9730b5ab654cb9b32ce8c594d1572a656cb9b3a7c833ced16a1b26ac2bcf719e598e28a6867aae548734d529a6cb22166bf8b985a8ed5958b5c42d42cc61ad602cd47344ca861ad62ca76b324485a8c396613e23c599a230cf95842fa5cccc8ad7f447d61061ac20af1b24d88f62c688cb032ac79a2b0a3e0d10f2b09660b362cbf9732845c4ad7342fa5698d32a3b4705cd09f39a2b4d164453430d6115a3222ca2bd612ccb98b28428ad604ab97314d3658b1991da11a68a3eda85acbe9814cccc811e27d1f2cc5683c8cb2ac5dcaf344604b597f2ee2ee69a2e0d12c68f87c8d156cc367559)))
(br 138
(br 110
(k 6 9 0x63d992d20b112ab485793a2e654b3a2e28f84fcc717e1a624cb104488b30caf1692a4e91530c733c675992e22a4a1)
(k 8 17 0x5c46c8264b092a1616d59956466436450ae2bc839aac874af2528b512abe99d1611716440b563d612e662d990b90d931ab8899063cb921454c8d664688b508b32a264749b12a42e45a8a96d5793020852a4b085e4b5664c0b3a2f20b31365ab3ab483a5710b0aca2cac7973664594b9ad22d63165fc59953264b4b0219e5c4a12551d15b2e60956042e64ab3a68430eb8933644d90c31b2345610bd97713363d9d19161c604c88c8b1e4798b5a45dc5c45dc9530cb5ab21a22d254c459522fa6a84f8cd9af17e63cc3aa62a66794a1a22a45297206d7041b2f2ae2116549421721965486bd5719e61c8b0b89b22d65494246af2a6863c2a59d2e632d692c2302382beab20285c15347557d1b4ce85c83a57d07f54c4786591f13623c50a9a3284d8a1674a95e42fe63c74b3a29a3a45cd696b4675b10c3644be85a54d061ad2ceac23225f5592549d))
(br 84
(br 192
(k 7 12 0x35e4cc4cd9d18b534a384e8df8dfafef982eee6a9acf8ed15abc8bb96b0eaa9aa385ace9374be87cd6b19151d9d5a434c5e4c31bf19e498678c347c24cc8a8eab8bb824d474744757d11d2fa30c7359f33ab586c8c30c33e439acf87157764443c69b1ebca9aad8ab9690c7b9a39a346bc98f53463d7d7242f2a697d17d2b46e8bebda6d4cab22147644ab97f34e2f2b9b3a19b5fcc7977034d7747d576ed53)
(br 180
(k 8 13 0x1952fa1635fc748cfae65dd9d17d2b6478685776445cc54d912fe5986383455306791ab59472142fc4d88f1742eece96b28e568cd8a997363ca398753415a3196b11e8e86582b56b3d4cfafabc85e59517732262cbf8654ad63c31e568569d2bc85693ade851c63d775e54d0e90e963cdd17f31667c54cc597f29256d8f5f5c9063cad5e47154931631e3d4a4afa23a748c796318f54cb58698cb0d3365771412ee17e8b9331a24485fd4731e0d151d777059d17f31e2927498b37593)
(k 8 15 0x16303455331ead9172ae23a56c684cf15b6fc56cc3266b5afa1b7344e48bb91d0d7afe69cc3aa633a5fc74a82b194729a0b998f4746ac6459f534748ca11e196688d30cf43cad068a9a2b4f509bb6e17f6ace18bfb26386db854d4166451ca0b3eed8db99f5cd9d56c5dc6d8b9893070d8f1e468986a6869a2e1862fc2fd9117f70c33daf14d15a699871915cd530d31266454755c34e326664d797f33eedb3a2ee6e4cf99d2fe7a8ce97f17f4744759f15aa4887867afa67c67daf55c1dacc8ad89367d735ad791732ee5fc2d656a92069b22478ed0ed47c5ac769d20ad6f4be8ed5e55719106795abc98f23e5cd631730bcaaec88b19a32e6c7a9a19e47c2f2b5a9215a3a41a6568e95e4a48a491f5fd5364d71)))
(br 66
(br 219
(k 7 13 0x5b9b23ac58caf0eb0bf36c5e4cb1cc1473024387b3ac6d8cf0bf2ac3ac8f99631d530b71793ac1bccb0bf2ac58c5dd592d663a6618159454d7f0acb3ab1862cf71872dc578cd99e2c663ad61991811a2c897e0c764c7ca6e1b91816455343c2bcc598f2a6cd8b1b0ebc87c88b16a34431eb2b160d6c6831d5319e2b57907698e2d4e91411411daac868af26651f5cc93)
(k 8 15 0x14d2b26d8ff14d2b633ebcad617234456ccb1dabbae60cf3dc3dcbf1793ac5cc5f98e1d631d0f08b2ac3a4bcb0ea9828e7585e56b2bcbf07597e5b8c38af32c09533a5fa9a35a674b73645acad9772e22a6ac8ad98b2f2a698e9982dc9505b9a24c84c85b9a223cb90991692f2689621628e84c8594b59325b8ab37451c5acb72a60d68b87c9324e8378578b7344ad34c5ac27cd918b2f22b66398709b98e2fc67ad643c93024d6b31c6d93a196062d6b4fcc724caf051ccf1375ac5acc724c33cab2d451c2d2a3a665dceb061c930605795fcbb9566383988b18e5f824cc708733c136639565a86583997e2fe639d6a987499d17f35e678bf9af19d4dd7930e35e61d1f58c2ac17243a8e1261772ad6b09f8fe23d47056af26784a96e21cb504e8fe2bc15e3591f2dc3a48705f8af4757926451c5796b0af1722b57945c2bc2342bcad24c2b4b70ad23cd134d93))
(br 57
(k 8 12 0x30e65843ccb0cb2ace516a364578594e523e1166585a9d623a5ac2d58d3643fcaf2fc1a2b59530d15dc23c68a8e11f54c24d6b16b56cbb8b2a8e4c82d65795611e13a17ebca8e21c9308f17e2b4b72d428ebf8af45cd30b58534bf3445b92213a30ceb09115a23e2923e49927417e15a5992268859a2e69851ca99962dc24c8f8cb36c2445aca391645cbf187056af2bb8d128e0931791dc995ac8b9a67280daa391734c32c1c4d314a3c95e0d326e284b9b3a09f2a65287c93a254254bf16123e12abb986a685cd4d35ec691d36581)
(k 8 14 0xab1961592d65e59b09d1ba7c91d24d7306888b2b45286786c97e5c8bc8f72ac5e4cb02e8e92e42f2ce94a29a294ab14d2f24c847cab274c754c15356cac97119b5ac5e474aee638b594d1b22b44f97e0875dc5689d2a665a660ad9722acc715e1224a85acaf2642d24a9491f24e85c899364274ad30c0af5acbb98e3ac156bc96932c47d630eb1962ac630d90711fe638cf0bf3ac2b4db09d2ac61c5f86395665aa62b65a4d78274ad16a31c2b5b117d15a474990b917e2b4d55e43fc558af1b633c31cbf3a45ac51cc795617f58cbf17f09d5e50f0ac98e9bb3a2d651cb2b1633215abc94910f56c54d630af5c51f24d93)))))))
(br 189
(br 181
(k 8 14 0xbf0a127e2fcb70bf2f27f82bae18bf674d78d7af26782842fd9d2fe15eb382fcff5e53319e558df9770a499d0b4afe63866cbf5e5331652923f9fe51c2846396e1567b81fecdb1e6bc9b8b19652babf8579812cab08c984599aa497733cb319f0a48fe63c2fe3596728e579562dc1665a99f33c19eb0aee698334334d933a604bf1792fec78d78c09bf31ebf8c7af21af605672bc6bcb0859afe30208d334aea925859d08a91a0b3234cd5e431c8a850aba2a4e933cc3)
(br 163
(k 8 13 0x15d34c5e4ae85b9a64dc41b464cc1461a259b860aeb2259cbc99d2bcd18cf34c63cbfa6e318ac870d5927e345910bbab256c535a31bf32269ce1ace5fcceb020d367c6fcff5e437e5dcd11bf4cc47da31bf5743fccfaf2b49561692bac09591690f55745759359c3fda311f0ed56438aacb022b2c9859a9a326b3869aae1d255cbfabac8847c7f98f15d266bf8689aab4b3a0bf34c27ceb2ca32667cb38c9aca5646695e1d6ae832ced33a574ff5e59b)
(k 8 15 0xc0942ad8af0b50c6159654c08a130c08d30c6997362d7909b3b4cf18b16133ab196e0c0ab6618618c64f85e4acb3e5580ae95e51ae60b5584b31a615d2849b986678bf98f2ac5bb360c72ac32d9f15964c34cc996301acd359cab0ab191535332bc181322aca661daad9862c6322714c599d4cc5859363c2b2698688d32dc1fc578c393e65a3e26e09b95d604768b52848fb4664c30cd333d77059d5d5a41332cd696042e6b398f5e42cc4cc2cd7313f28dbf09998e558558c8a663457706696657427e558bf4cd9b5641dac9866d79334ae93f302b29fe13330c17e6586193e1865b86195e2ee564d359c2ae564cd9cd1ea302b299d165791330ce96331ca3057ace698d63362c638a2b4a35c40ad58ccf18eac85f93315766d810be8ba2b65b8ae8ad564c328517)))
(br 86
(br 84
(k 8 15 0x47aa6beab65dcb38ad9335ac6bc459870bea3e326dcace1875f46e59556c54d7314d2ae19e19e768ff54c34d4770c0d35dca3aae2eeb98a690a29a23ea391d59c1fc67aa6688be8a3aae50455d4d15752c136ab98754c34c33d535dc3ac34ca9869a8e6dace4782dc57b1e2fcdc9492e655c3d4b994912667cab9a62a62eeb98beaae0a155cc31bd524cf5ad7915315317f66cd19732d6ab8a99492ae668a38a38c611f54cd127e5ac54d4964c32c69a96b8851ca091732c618579a622e6786859d2e253422c49afa186579a21b616a69867cdb34467ccf23c534a3a7e16e1a633d490d310f33c930348a3b266995e3d42bc63d4930d6b5a466c6181bcc31cd5e468d5b5ac5a44f95b2ce5ad470eb1b65ac2d65b9a61463b4cf16b2b661aee2ee2eead96b0d351d1d0264ff2fc334db09f32c0ae5f98605730c49a1e0a13b46899e11e33cd354d81)
(k 8 16 0x54c22cbf1b67586796a0b995ebc9593444cc1726591619e2bcd10a485b9a27b8cf18648830d492745e42fd6b17756419eb5b86173534a39652d6d19ca0af1b4488ac9a20b3ad636ca3851c7f5f45dcb7264e50db214d360418151c605591595cc12667ab6302b5867a9216b2fc678d6996b49ca2140d213a214a11660853b4c393359ccb0db28e266a997e7585ac498992d25f8b91a2126678b896b524b509316b2d415e2d25c9a2428be95926415e4294945c344ac96b06d2743449110ac09a6c9819d67cc982db323091208f2d6619170678c627c18f47cc323c6106d6042ae54cad93e0db55c8f2d668af218f2a615361d6b5942b6e4844b32be82d5995ccb88308f0afa6657916b16b4cd81524cd0d103493e2bc729961ca334db0bb8f70ed1a2b9922214564bc94928c524cd1791a25785c96a6785a84c91e0cf64c57a820af18d173020fe33e4988b8992bcd134d4b))
(br 122
(k 8 15 0x1babe846863c6d06d66c46af208d5e5a11695f431ebc8c7aeec897153433a29a688b55a41a2ce9996dcc697118d0c71b71a22dc6d8d32a42a469b92a6af2428b586a86cad6b88b58dd3623b42146a8ed5e4ce9990d96456706aafa3425f4dd05acd351d9d5a42742757d565930bc9961726d8ac8ce98d54cb29790a999b5e54d31c51c535791790b55f45e559344d352c1aabc859c479722ee5b85acbc9325790a0bc8f263942069b166454d2a434c578d0949152639220b38b5b16b48995f4c68b4b4228ec886aaf25649d0c58996c4b50595872ce152bb8b55a470d7f1596659d5740a91942e9320b59a64c8132699f22a5c533a1ad57471274048ae662d693754d0638b58cb09b92661952126698d10c72454d13a19615611e618b334c991b41733dcb70a68ed5dc2745cab21361672a4ff54c32654c930bc97f2ce55a66b598e2ee2ce9995328e658548ae97210e4c83e5472bc2645ad772dcd321581)
(br 110
(br 164
(k 6 11 0x16917f19d3a45fd5d04e9d2ca8c795b6045a5a15ac1d21d2c0ab6302b495d0cd1d2b58ae9aa13a5ac995f43a46856b5c45cc5fcc38cd5ac5cd3f1b763d65)
(br 180
(k 7 12 0x4e95ebb85ade75fcc388ab1e18614d2bcd111515e52cb10cb2e64e8c789d6056701b4b12d657863cb595e48819e579a22dc850b718e30c9d62c5344e82c49316e2acd147c21c33a68b1e37e5754d0c790a5345dcbf8999411772feb58a69a2b98dd8d5947535816746b0d119e15e8b857aee1775356b0af0d119e49b1ec58bb8a3863aa6688638b727ea0a3e548244b118e18f33c15eb597e31ca90b598e5049d09130ce9)
(k 8 14 0xad8e288559d812e217e3ac574af0a90a915e4c9a61873fc5759b0a15dc4dd6b31c59cae9772d66186756b504142c0aca1d60f21564298e2c433c504c71812fcb5952295713a459c428c995252c362b39573345ac2155b0bf15e33c619d21865082bc678bf5ad8b0214af63c45c870cd16e30c9d59d810c0a2e5ac2bc66986b28b586a98b1e5a116b2ca5c5413e452c2e64c8b5952ae854cb59523762fa9b8b995b18f23ab395d0a95adc52640ed5f456d8f54c26476aca57415269ad67483a454b8a26ebe8bb9477459d60599)))
(br 50
(br 116
(k 5 11 0x16b6041266384e9b633c604d34743024eb1a1a6be8a5181162768c3)
(br 166
(k 8 13 0xa15cc605910688618d12a59117322a52d8b17716b62d810658af2e668aceb4863ccf98b069b16b597360459c3358b5c4f917d1331775cc6185dcb996b735a3604244b48e6b02c8ab209d2e4172428e5724455b10508d11a47c86133418d5cca98689a6a585289d45422c116b994219699867cc6942618d13347904ea962965cad218b11f5dc10ac7ae6b4862cd10d12b6c7831e7f8af345671770af63c8f0cdace52b562ee5ac15ed1849aa634d8f55c2b68f8cdae65acab84993305d12661b1ecf9520c72a6528658a12746684e9f216b5cc699ca1a6294728cd15e688a99572d633e33e1bf34c61b36b5953734a960579)
(k 7 14 0x3342c57913a1f203c99abcae250981058afa47446ad206891ac6845826c50ad62b2bba66344cd063ad62f2664b4981152152caa2e2f2a0a3a2e21332e6ac97116b2b25dd793344e86689d6b45ac2d645d935e456d812828eb8a0ab2b2668c73b4850326b4ad6142c0a3a1422accd1da2e8316c086c98122a11a54af28e9ad06585f94a2a6548dabe85e45dc54d79604b289b31c604eb3b42825659f0af4745c88f27499)))
(br 206
(br 26
(k 8 15 0x1730cb0cb057ad6548bb8c9b1e688548d52cc8d0d510a8ead216b5a54908523a292aeaca0d118f5dd69534061335495f41224682448d28423c468468f2186488ae942344cd0af0d10d12fccd0cd284851171a253467c42859a2e6694aac8cc94d1c311e11a6896b5a46645a4b316b2855d030ca12342fccd0c323c10a2bccd0bf234d117719a52cb30a69a252ab2c582b25a54d152428a114a2a65dc2142cd33186ac97d14d22e5285f848966b582cd1705d30ca133581)
(k 8 14 0x5a4564b493a17429aac99a0a9504a50b715613ab59aa16e32c5f8a92142d6ae94d14a15d2a48d09b0bf1992cc8d0b597e428a908bab252852b026682d64da925a8b21532fea4833565199574d508502295d214cd13aac8aca9a0bfabaac949079117294b5b322925a8a49b215d524a91742fc7f8ae90a2663e54d604a102955929a5a45490a079332215590cb16a47c59ad2469a20b5a3a428564564a10b35ac2ac7f9366393a1fe142b585093a5a8a53a41661b22b2a69222c4cd1522d407911e46ad21a630c30c599964e85244e966b58ac87295d5a54d16b023cbf1845655d174cd2242b22b22755d3022e8ae8cd1b22a48d16a508334469362925a8b119611a5982cd5d0b313a669122ca5642445fc792ee112cc8b2a92ae915284d5048aba0558ff26c2a6498af2cc3fca131c0ba1a44093623c449a636c9d3a405))
(k 8 15 0x2d47c96907157913ac68ac8688e22fc5649b16531a4499a428c68ba153604b28a91671815ac64cc0aa6c69ad0a94749918d159068a2ab4b162b2152b4b220793345c8990cd2943345f90a08514a26d1f2a40b72143695245452847ca92ae669a2bca9a2ca1da5e410abc9326b42d51d7141792ca4c9da3028eb62177564234234428c7ad60d1215572a41524294a1730af5ad9f0d155ccd5e42ae6aca90cf866b1ebc991724c5ae25942e65dd9116b62c2a48d5a54d0d416a2f210ac096531ced3a5b5))))))))))))
(br 105
(br 122
(br 169
(k 8 14 0x3e8bb9a21525a814733426ca976cbb8ce266366dfb0e558549320893345a9861812ba2a45c9322d42a43265a8d561cc792603faeedf8c695d15260463d914cc366bc8bcb1ead8b28c8b66136bcb0e2665dd672ac2ce57463cb59529985c95d1524986758729cc343c0872babc864487605331670b918ebc9260b521c618439665382a4c08f92b2ce85486596a2e4688ad0ad16a53af22966056715d14e10edf843a6651cb31bc2e46d8399662b452cb50db2341726d90e1a26042d4850a396a2ee6899752c2e42ccc1574ab0bb87d17926cab0ab59c438db2647f5fc29c6ccbb8d98a719c29c9b039b6632e4d842aee3f8d999731cab01fcd11cc2cc19ac891e32253aee6d84d84a8b917d2645689d604398b50791a2136ac88933431ca930d1f)
(br 163
(k 8 12 0x2f22f25a85786897229c2a45384295eb58ce97d2da5a83f8214b523c23ca90d12bc11ea6972bc9260970b59669f90e166166bf85ca3e5383c8409261792d243a6617224d5d0b9126378bc9712d2b595e6a852c564cd08d2a59f0e188704a9aa4b84bacebf8de11e136136bc92e0cebba3e2ca33ebb8234b313215d2ccc108d2ca5a4b5044a261cc225773457f1fc25468810abba9a5c8cd0892a45e42a5692b24684a8b9354af2ac23c5384795d0b4a7eb582147f07323cbb9a2598478c5a3e2f24c88f83991e11a3f9a209959429cd511f5dd5d2e4db1930204855dc7f0732d25a86892e1a2c58d98b516b62c234bd84696d62cd1181316aea7e3262d425c5648d2d25dcd163c172c09712d22d62d22d2b59f26886c8990f9345790a91722655d16919a574b52bcb7)
(br 109
(k 8 13 0x1571bd322565770de991326bbace07f5dc1fd675fc69c5e5570b9132574bcaca31617628c594a715aabab22f22eeae81fd77345671592ca0c8aae47aee61a3e33661cae8d38cd8cd932aeaca2ce574bfab29f80cd5e42f2a69a247829a6191e64d8759c3457303225f48f264bb0264bb13a19a5691e61aaec7831a619761c159dbf2ee16e31a5d8c694e01bd8b29cb30932da479672e42bac59655a53f1690c324c34a4796d0b3b4a5cd8d2f217723c4caca5db1e0c779cdfafe37a5a4694b4b1e1665e57f65d6b)
(br 181
(k 8 15 0x30e152638c389b0669f223418d5c4bcace5ab3e176b282d2bcb3e61d7723c5dcb68d12f20d531c7d0c71332e5670bc8bc96a3e94e1f219a46844aee2f265cbb96a16ab291e878254688891261525cace13a16a498891f410ab398f2ee4782647304c9f223489099594bb05a57363c5dd7918f6fc524bc8bcaeed78cd9af37e5dd671acaf0498bb04298d24c5d85dacac78dfaee1653264996965caf30e2d20d15dc3e9690ee5d8bc92629c2e6df9c361c3665dd9d56c33a2d2bc8fa15e478b2b16cba1e14e18d24c634a73e462cb396d1b36348d1c1173674b3aca1816cd5b4fcb704998e2a4c5863af213631618b2f299952438549260fa126bc96e08d55ca743c10e18e49a1eb384c85d85d95a2664a84687cafe49ace0a92ee16e448992ec264bb94e1bc498fa5780e64a8991822b44eb02046912688b90c796a3047708d2b22ca2cab39722b2b492a5d84a8d116a3055d077077224cd23cc3)
(k 8 13 0xb28b291ecb8578d18d198d564a697d23cbb04baca0f2174b2976176266d2ab23da15a2e44aacac08a959cbd85e4694d9a3e4bab62ca2ca1764c82ed653027c8a90a95a57d15d176d082a569302326b2899ab6c78112a59a256c538644449a25d8d9842b4a0ad2158104095e3445388f33533040ace5ccbfabaac82ec668c087c99ab2b1e5741a2575790bb3027c9695f41b35e4d19763465e4b399a18b0d1644bb0d1334bda66136ae95b56454986bb831a4797647cad97b1792d21a223e56d5d20411a2b49930e30db90f9176574b55dcb7)))))
(br 124
(br 116
(k 7 12 0x588c30c32a430cb505a95e302618a596216b2bca91f41822a4ad849aa661863c5790abc85584c9260931f4b115212661ad68e824d1d0a90a916b2bc7d157304c30a92d59d0c30618619624aa3a2a65ab1a1625044cc910678935aca095216b60499099057976488578c7962c09866e81cd6b1812f25845ac5aad25f4585412b25784c8399262d55307d2826d8b096918f24c2e457b022d62d55751c9d)
(br 110
(br 179
(k 7 13 0x8d2bcb719a15e2acd10cd96b1562d65d42ac856045ed6103511a498ce842b0263c51ccb5a4af0af1265fa2e02356b5c45acab16b156c08932bd330c0813abe98f1c15dcb5b028b825887126a395e3022d60775ad812bcb726443c2d6498499b25f8399332bc2ca224af2ecc3)
(k 8 14 0x2e626c5dcaf1412a651ca70d999a5dc8985393615264c5395eb58498af16b2ee334b74cc5ac578c097b31eab9770a49763357f45c1cc2d63c8852bc3324699a156489a217630c5b8b28594735ac24d472fc2c4678c08d92fc5acb296e13609925cbf24c4cc678ab9471570cf51c9345c584b296e0a733c378b28892dc4c839926b595e35b162c2594618cf13f2c428e4985394133c594b715730c224b28449652dc498cf8e6b595e0255132dc8509530c534b10910933444e85dca3af65ad812bc55c878b2a7e398bf8bfaae1332dd3f25c2ae2bd4d2a61812bcb08d2a92b58c7858ac2b299a2b654cab8a99471b62dd810a395e1362bccf5ac5345885ac9faf65b855996b4952ce824c678c3302ab9731572e6604302578b75256b0cb0a933c196a69622d651cb709730d6908b95e0892bd6b1622ac618695a15ed616bc7d))
(br 114
(k 7 12 0x2a432d470a75ac5585acb314729ccf0b59772aca3867a960932c43e89d60445c9708b99e5d81f4cb2a49b13f2fe30253557051c7d07f2ad6d16e65852c1bc6a9612963eada165296a68b284ca9ac091e4982645d63416b1f493274b914706786794e3bad60cf1b62dca994ea485ba662ae8b82dcbf32ccd)
(k 8 15 0xb093a5e41f41f5795cc3024eace08f2745347d2c22d6b6839af2ab85396b021d972cc539675cc1f5570a7060573534ab8fabc90a09117931e4fc8553414e42a3a296b6aca5c8378a718612625cbf14d0fa122b69726a86785991e14d4fc5fc9fa920faab82244899e10a9faca538c33341cc4283345394d2157308910a1cd5707d19a244428b3524d10d107d1471ccb707d29c1523e99e1a214e3e82044689d2fc7324c07d604bcb1616ebb87326413f1f439a8e08f2ce10abf9662fc234bb0bf14e549b616b1f45a8b594e67a2617e16a235470bf2742147d0a716b1f4cf26c55c326498344b396d24c24d7952c24ca951c1815349516a2346742254d2a41cc935ac2d433c5ec7d2542543e9aa14d5e4b084ab1a1262d56d2642d6358b32741f48d45c0fa6896b16b16a235672dcaf0518af254608d293a19d1f4a69672a418124cbf16e11e538a917711759caf1cc2d4bb30cd9))))
(br 117
(k 8 14 0x18f32e2f2ab8408b30e919aa390a32c2ce74844952578c08a70fe28232e674b39790e9605951796bd7f03f8a75fc6045495ea38c0a7e49861c564af63c25c3f86c9654fc4ccae8b52f257a8e5cc6cc366bc88f5dc49ab617e266578364af5dc2bcb559cb715317e0de2f21dc5e48788724d532b2bf88a8a911e22a2fc548b73642e44a847a662a4770a992a2a42b647a2a25c9363c16a2a4bfa6655caf30c1bf61d5304cb02b38bb8df83f9651e45cd81037a920de498d965d530598932e46084297e1b253a8ebf851d8114e17e2fa2fca75fd570c30b3b7ea991e2ca13212661aae5dc3365dc995cc152304598479264c8c354d0f047aae15223c930c385baca3586192651c991532e6a0b1e2ba2aea38668c115d167604995942babf8575655ccc394e2fe5cd414fcdb)
(br 114
(br 102
(k 7 11 0x17728e54c2d623d492ac1aa156b590e10e0895948f36c23ea38a4ad62b2595772dc55cb2811ad09655ad490ad0b58ee4dab2678fa2d609111a23cb751ca99a22f221c6d8a390f1590b3224cf5945945b8db17f2b255ccf2a6a485b4bc88d36c588a396e8f8559965386a85e40fa4d8a755c7733d17)
(br 137
(k 6 10 0xd51810b152d5710f17f0b299b1fccb51c43d4931e5582bab5afe15256d8f05a9b2a399e15d19b2a56b16b55c3557d29a14e265470568569322e5811761662e55d594db)
(br 77
(k 7 13 0x2da5f8ae8de10e1265f55d0a710ec989751c5745fa2e2ca1dc6040fec9a8e16a21ec0ad623e539261812d6ab8359268b96213f0b124d8118132c16b43c9faca172c0aba1964b8a995d12e63d491532eea58ae89723c162a48cb2a4ab0594ad1f48b8568a716245d8116b0a754c55d1711f504a90b2a2e604bf97d14e1b2bb8bb83263caca5f4ad162bca962ca2a4a4957574cf)
(k 8 14 0x348a99772645b82dca5b1aa081cc932c49d0b39172d624c594ab2ec1626356507d32c5a40e66daca54d1f64c28247c6f0ab23d4b0b12ee316a38e098d594a9b0216e5495a1811a4bb866d812aeac8abad623ea088faa611f62c7357702eb82438bbaf2b2aba33e52cb28b31471662fd8b10f5dc2fd790d92ae12a2dc56aca2ee604ab23c5d4c094718b2dc605770bcaca5dc5dd410995741945694e6da3ea686047521e22eb38c596e19622eab9810db09363cbb8b70b751d1f0931762ac5b91e5686d82b4b124c5584b9aa0e6354bb9652dc23c32cb32ce4389a2d654ca08ab0ad156b286596116536c8714118b594b70bb2a631ec58872ee504349322961cc5d85051f25cd51f56d))))
(br 109
(k 7 14 0x17634e5dc2a45dcbb1f451c995742fa4c8a90a9475791a532e1062ec152638912ac24c6395a3e8995ac2641768993a2ca56889952049b26b990ea081812b42b5651f45649d5ac2d654c2690a34a4a8b2aee04d214489321532643493a0bb19ebc8bc9260a3132428a92ee4384c84fc875c59711f2cad289d1f55d16b34a13a3659307352c5a4a90bba3e23e4eaba04aad2aeacaa097208f2e423e4795a12a1465c8ad5fc5f88f8932a4c3)
(br 103
(k 7 13 0x2142bc1e45cb4a4a89118223a548d28911532a421cb905d8af0ac95e4285d9b24a8489621362bc5a458aee548b29a52e4214244811712a4ad5ac7d16b11e24c5c45acad0ad54c2aeb59265482a57d57457455cb2b1e5dc2ec5dd5b56463cc095d54c2ec1766e8ad0bb1b5a50d3b4a5ecbeb022fa5c4a9057b4aaead64a986085296b882c48520465c51d6917f28ead8c78c324c2bd6b2a451cd28a995b2ca6958f1a5152b592a1660af5ada557541)
(br 97
(k 7 12 0x1e51f54c5fcbbab211e2c4454b524c5756b16b2bc21c2ba8fab22fe24c23c389a547d7d0c09571b247ad62b259c99849849afe2ee21cbf976b595e14623e2c49706c89323c54d1f4541f43688709e17c55c7708f8ba4b9761764cc2d65daae1652ed672bd8f2542b454c930cba3e2fc57afa0bb1121bcaf05695e498bf5aca9)
(k 8 16 0x9990e5f89996623e21cb50730d992665c8715730265c9b2c42bc2ba1b4af16b2fc931652cc2fa16ac995e2a4c085aaae0fa15e65c950af2a4932c5470af2ca2cac782d4af5f42ba4285c95eac82e4811521025f4af47c0bb4fcbb8b0b0e59c5a487b7eb286b4c095d2146cc935fc5958f0d28ae9729f8598b91fd730254b91e42542cad2aba12a6e90a102488be8a0aba548408730a92babd8892742745ccb2aba5a95e0bfab69f99f15e0a926c5799f5f4594254b5152878438af63d495ac6cc4388791f09323cb909709716510e37afe23ec78b59933025750f18f15a47936a9823ca91812f632616aaeafe282c7aca1522e51f11d16b374375670c0ad6be95d17d2d4af51cab))))))))
(br 182
(br 77
(br 89
(k 7 10 0x18714b33c5dcb59ee2d651cbf36431c6c86a8cd30cf509f23e15306f47ca919a1525c85caca679da0a09b2a39530cd2fc639d61ee12e43c5f9870cf52d6507f8cf54c54d470cf5dd1f0a99fe19ec78c3ad6a48a3852d4133c61cb7364e5)
(br 143
(k 7 13 0x66986186186a98bb96e2a62a66a451c8b30464c296bcaa663861953334cb0791722c652c302b8aa6296ae9822c62f2a999a199386a98be94d2e22a6a097743c2a6639565499e768f714718606f30d5336421ec996319318f34e61d5b3fca38c9852afe18d3fd9731e2822fc604cb949594ae88933c51c69d9309310e51d9731e65aa60ff4cc33d535dce5)
(br 188
(k 8 13 0x618c70f531e5d93e2d63dca395e33c0f25d86092e2bc2b4c73fc51cbf0b51827c8a385a8c794723451ca9b867c823451ccd2fcf707c99e3fd4b02ecf963c7fb0e6c8595711575741a4ad17204fa1eab95218e2e260881063d533043fcbb0c131e5a8b219154d5d32c1824f85495731c43ccf14d0593056507932ccd3b4386a98d90be93e43ccd16e5dc6cc6c82fc9f335473ac51c58ccf2a60644cf54c931f2c08878678bb29658c771812962ec304cf24c2e43497eb28c7869cc716533d530c719e2fd6b52452c679871472d654cbf36417e4ccd18bfa96a38d9a2e09314a5f94732e1c35f4a5afe15a2a42b47d33d5314b19e43d7732ce5)
(k 8 13 0x27c5b82fd6b3267145dc30d6b61c335753645dc594cf3b464ca48c3aca364595571575dce51570c89b215e364a351c4cd7716345c43ccb8bb17e3dc99ad61472fc6794b24c3b42fcc39b21aa364f530d8b0d504f9b25754719e15d3546586c99a2a4f5089169574a487d24218e1f4810ff1531f42ad77282549ba0bf98b4cc5fd5d51c2dc51ccb17e31c2c4549ba7f89989f0cb2c432d4154ceb0d519619631ebb9535a42dcc39332d66c854d812a41934cc679ab32ea98c38b28d55f56b524e50be91733c6598701f4cf17e2ed6b07d45ca09ba19e2ec5a8bf05f99eb59873640fa5fc31ec391e2fcd930c2d6358c38b51863e84b8bb504d53e59d))))
(br 63
(br 109
(k 8 14 0xa332cb297229a72866ca59871f4429b21da608c399f11355c54c2e55719f3d4b2aee14b14b51ca9aea15d2e45285d8f734445ca096b3648516b5343446a4ed304b370414b2cc5b9b22fc3e45b8e517e4c8758a68cb394768cf9ea54867ca69ea3fc3dca53446e4bb9531b219754ca38cfad6c086057f3d4322a997755c30ea6aca5c80b965cdc94754d8107c9b951cbb9960d129454cbf55cb2982bc816e469b211a214bb1490893942d653917364364f90a59b2bc82ccf734414b344d9504a507d0dd1472fceb03e8a5364f905b9ba22e469ea29a7287a87aa9a689522d62f252982ce86e8f50e50b73d4769521762dc5f94a1fe608b283264397754ca3af25740a939553326a08a68a39532ae728c71472a6609da5ca3e1ab16576c32d9f66cc38bb96b0b90ed3056564c28e3fcb32d619689b8634e45d6306c8c15e42fd6b0d12e4172bc84397e64499193296604ed54d67)
(br 110
(k 7 13 0x2d6a38d185fa66292b591715730ea6b360af4cc332b5ae60bb4ccae946bb845d4959431c24ccf1962fe558bf54c244294d90871d6548bb5041562c4688cb1f4529f20a52fc5585fd531fe594bb98e18e2dc5f9d613351c3fd5332c5dace1fe1fea083fcc7196a9854ccb51d1f)
(br 108
(k 7 11 0x31c5d8eb0a53fc61c47c59ae62fcb71f2179294cf0850679664881a2599ee3ac5d94a2f24c89a22616e16e5a85a9767a8b9016aa59412ccf7294294c99873ac5d0cb17616e7b85d8cb1ee4c85b93e1962dcf90bfa82758504534a09a2ce8728b59f22fe64d412cc1cacd8cd9f252d7933c7d05489f1a52ce7f8b732c29a7f87faee5acbb1472fc15e44d7905b8d61763e9a22e4478bf33c8d)
(k 8 13 0xbf8c115d2f27f81fe498a69533d4b998e0a9ae6548b59655e4ab8b28b29575e455c8f2e4cf1d623e23e59d472a62a64c85a91f2ce0c12cc6056754c6797230247c58c6096717154c54cb296a7f8a98cba9667c304ae98166c75a8e15d65c688bb5dc3045d99ebc9967685d9492ae22e5ac2fd531732e466ca9a920bb2febc87fa922e565049aa6ab98e0bf95b2d6c0859ae6498bcaae2a65ac5985297d2cabca9267814a599fe2ca54c5f8b924d1f03e4b92662fe59d1351ca085f8898599792e57f23ea982acb917321d7732ce5))))
(br 70
(br 188
(br 117
(k 6 10 0x608c305caca31e7a99a19a5fc66d5328e182334549873fc51caf32c1726d8c319687854ccb2ca3946697e33661c6086097e0549fe2bccb14e2fd9d0a90cd5c47f8bf534d9)
(br 118
(k 7 11 0xf22d4728a9051cb5aae594db0ab8b8aca5c99e2d6689821a209f55c87861d5763c51c51ca99528f9b60a947c3348533dc50791530b8972b28679a26081a4a53946e4e299a6582d6ab986152304db0c1066a96ab99e1ca3346e467965304cb0a93d5b1)
(k 8 14 0xbf17625c519491522ae6684789f057b3652ccf067a262ec534cd2fcd90898cd51c0e6608ad9171a551d9d3641b267aa61b2a69960cd0cd32cd90bb17e579aa1aa5ac3545d8b30d92dcb914a2a6364cb0d533c5ac33d53166668ab86694b364d105399a344454528cd3042dc59c538b72e4d936cf70790b916629c4099a00ba4f99a478a930c23c7f9761865c8e18ff1712ee51d9b04c9fea58b88f9534cb36429a61ca597617230c5399a28c23e29ccd2a40a71325d8a69864787f89f32c354a69726c9b61b619a1466ca9a264186a68c399b2966db3e15327d7f14d14d364ff0bb354879a27a847ccb17e33c54c5f8cf1b951cc111f0a92fc2dccf0b73654d0658db54c21e6585b8a747d4d0a3196a396b04596632c53aca6685fccf31e17e19a67a8e19ab58b28cb14e2fcdb44c334a58c997616e2cc574bf14d2ec36c594bb64d1f0cd14b595490538bf2ecd93fce5)))
(br 164
(k 6 12 0x6c8bb16a1326d86c9861ca364176336679ca3e47bb3a0f73341ea5d9aa19e5ccc39ca598d0859b72cbad62ca2cacea2e1ad63c30d971b535665d9d067b1ec9aa611e2cd71)
(br 180
(k 7 13 0x6d9536accb8cb9bb77445db95dcd087144cc5ab26a98675336e4d0b1e32e6c459c2ed7734454c7f82bcb721ebba661760dd2bd8f1671f26c8e545c2ee5d91561d4d057b161a50f963d8b3643dc2bc364a916a7c85493f1930a9694d93ad9d0f71ca3acb305a9ca8fa821ba33e282bf85782a4f95fd9d17f59ccb047aee2feb39b21330d52cd7f3d468d91065a662cd7b1671b31674ccd1b4a4558f0e547d47)
(br 124
(k 7 15 0x16b1a568461cb58579ba0cb59cd919e2cc364b98f50f51b26ab161b20cb296608a31763347a8d929a688a698b29cdb5c433c5791729a31ea3833d6b14b1b6a3b16196394b35840e532dc118f62c3759d0678d29962c65b8bf67429c5f8a562cd90dd0b1b3a62cd92bd41)
(k 8 14 0x54cb2b22186b585fcc7987336b38c38d3ae666ca5b16117634b2b2628e8fae223e23e5d88fb4a36e2ecd28c5ac65b88f875b3ac9a821b21aa2e447c6e86e9d618b3acd92a42440b196e52b3a534d96b42cc2951f31672a8205499a75833ca93b45343b56723e6e8d51870d5152b387ab16d88152669d63742ccb28b59527698238a33645c695332d6b38f68bf17631e8a94b62c8f9b2b8b72047ccb3b415eb391f3741767699e344ad05285c96732c668b598608b47ccf3b41665a9d660823e5c98b3dcd50b38f5354d907a8d968430c728cf18736c304d90e55ad650758669cab2b621b2305710e518634432e66ad6a9a4222e22ec79470e55ac30c75b1618f6e43358b36430c6d94747c594b58b59ca0896cd471773acb358599)))))
(br 84
(br 117
(k 7 13 0x23c57a66146adb1e30e2e62b665a8266c5cd772ce7f8a099b2ee6d86c82ccad9570ff59d4d0a55ddb916a6185dcff09717927c3788709723c21cbf17955c3654163c266e18538cea66cd8bc8beb3acb9731795057f06192629cada1ea986586f1571b21b64b93e1669f827cd919b32caf1792ae13f4ccd915e5f8578d950547)
(br 118
(k 8 13 0x54d6731c59cc33163922eec5ae62a6ab8a985dd5336c61a3e0c9aa65dc8533c3fc528c10bb9b65c8dd0b3aee5d8374a51772e459cff31c2d636cf5334334ab8c3a3e61b7218618666c69cc8aa6d49991671472ae5ad9b0c72c461b72c0853431c1fe67a3e42b5211f6a58f11f17361c2b68fb1e0c75cd8b6e54105caa62a663828d5333c2a633cb58d2618504b917631c604604d130c55c54d9b2966792629a1472e4a08bbaa6182528b395330cdb1530b943c43cc315366c66c5fc9f52c2cca9956678cd86196354c5c4ff31d1f1532d62ec0a31d4a9a9a264428ad36c0ea54d4d1822ea5696b153214c73d579)
(k 8 15 0x17e23cc105998629a09f1bc1bcaf1f4cb17e6c82ee2fcc317736c32d4b364cd00491bd9d1f430d4d14b08f2fc30d77334d933c23e5688b821cff11ecb94717716618e9f88f2965385755347ccd08f29a2e4569761772dc6185b84f9960d1534db17529a6199a6c9ea0b59fecd866cff59c266b49b9322372cc9675dc14e6d8bf0ff59c2d6b398e10e67aa62662eeaea3e22e0a9b028b8c0ad6ce9f216e16e658c710e171294cba3e2ed4102ed411265accf17736d8b3743445886caee16254c16a518bb364296a494d2cc62d730b316a2eeae82d4b35051f0a355c14a688a71ba498524a31660872f2a9926504ad33c23e55d9b034a9a588a495754ca097e14d1f2539170dd29ab5829d4d5dc608348bca3e24cad0bb2641f4316b992621e15ac98bb96e8fa826d8a98bc94d33c2ac5b972176a085b99a2a650433c33d5314c2a6bcaae2eca50679792957732ce5)))
(br 181
(k 7 13 0x36c3d58b1870c31492ac5998e2e65d86c9ca7f86d9721fe5787297e2260bf364b333c0a53e4a4b3a62cd385259d1772ec24cc3316c387c88f316cb8cb8e5172bca1e1760bb36d732c644c2ed33166199316b98488ed1ca5990f226678930931765782bc478c610e26657926176b18439632ccf70f515b1ea668b50c3ab624cd91332bc3d4568771ba5d8b930d8f)
(k 8 15 0x22658cb988f85f8bcb0e59c454668bb58d8f30c226bc99e0a536430d790c32643444cb5a354ff08facecd817956cff21e47da70618ff58d971a318719130eb19860b5664ed0c3226bcb1e05ab3a2ccff4fc3b436d790ff2f289aceb28d997317916a17919e47c87b46ad97359431e66847ce55e462cbc8d11ca644d9040b4a2ed694cd7705786ea3e32c2ecd95dc9f98708f9762cac99690f71ba3ac294e55dd8f0bcb4e3266c99708999e34a6c8eb1130e53fcbb0d930d8f0e49a21b2728619f25757756c3fc12e7c8758972ccc587c98b2ed8f58d410af0e51767f8c78d90d923c093674619fec39790c359d5b1792ce33d7b0479861ca5f8ce8364e563ccb8b30af59cff18b16667ac68b87a8d90759b25f8c5866d8b0cd28cd91263168999e2ee4fcaf0eb2820993b433cb4af28986583787592e598ab0ab12e3184b926d983658b2265e5a30cd1d60eb15ecd9b22fc65a66c78d99a347d47))))))
(br 189
(br 91
(br 117
(k 6 12 0x15e6fc37e534b2ace29c2e6b3b2e30ead8598a69655cd3f1635dcff1632b62b2768c5b2a5e4366ad986c785986c8a32fd47)
(br 114
(k 6 9 0x66a9228463851cbf32c51d1f0309360ee1668f99a678b184b942146998630ab1cc458c99360d5524ac88faca0cd31c29cd51dc2a4a12ccff)
(k 8 15 0x2d630d590cd2e463c5dcb58c65cc4cca39067b87b87a93f31cb98cb15eb48b58ae89131c1335ad8f3dd490cd066aee5acf719e7c83fda32f261c59c61d5b30c2b661a2e51c1af58c998b3099b1ec3aee16630233457a66a39ee16635e266166b1b1e7b8c35ac28c5acbf0f76bc2fcc38af30c18756cc30c32bc4cc518b33dcb5b1e1631f48985dc7d11758c5785799a51844c7d1464d84d85399a5999e4fcf93642fc5cc3987ca661494cc4ccd90e64d98b16b44c2c63fc574cf5dca39463587b9330f70fed793f1a50d95846a9af2e27f85786895d28c8999e0a33dc2ba5199ec5856cff2d663cc59863e8c7861aca18657861ad61469f8b599e15eae9421772ac658c31632fc44c56cc33fd6717747cdd0d117923e65818cc10c128c5499e19e2b2428f513e35e2ce7f9964fc56467a3e1ea5499a0a33fcac93f23e594594cf0f5196bb87aad62b61dcc331ced)))
(br 70
(k 8 15 0x2ae668b49493746a8d903557904cc9f35559292668524cd2bc548594a69591524f8af364f508f96719d0ce99a2a4a1059a8e8f9ca136374619b27f97e0d5524578508d951c518b33dc63c3342c2669da0a315ecda8e4f81ea3fa8e0cd5dc7a93e14a5f8af07697951d8f186558584cd2ba30e5e456cc33642bc538dd3542f2b283c8a387f304aeab2769fe0bf09f12c2fcab4cc7f8b395e2f215e7a8a11ca5182f27f9ea564c345ccb0b59362c628c26c26d6322607d44d6b3e4d90a71933445a55d0f95ac5ad1337428c1fe51aba2ba89855b262ba51cac8a4856952b596616b1575345cd655e43fc584b19135ad490c10faac99a728bc8cc961334ac84584591326c558ac8cd28cc11632a4ed0ac9da2a42cc3b4a1334c333c30e5fc5fab60c32c2b294d0b298616730d4d36457461ad216733461cb3aca63d791651b263c32c66ae6ac9fe1961961793345f93e598a351ceb)
(br 84
(k 8 13 0x2e22ce6e8b89d215766ccf0d90b8986748eb0749867fb1e1ba3a475aee04ccab37455cb19da6386c8e532c3b455cb1aee2c6be99e2e261a2e13332c037af2758f50bcab676b1e6184f8758ed30d770ed1575e45e45e4a13942c68b8cdaf230c529b26786c86ea3a2b6bb96711d1a759d79075ab61d6b38334f53b4c33fd4d0a315d1b255c8f99e072ad23a47699e5982f2cd9f213e7a8cd9ca658c78b314675a8e09b15e302bb9d245c768588a498e29c4d85595e1491ea638cd2ccff1793c607d0d9334f91d23b4b32ee16229a7ca2667815a508ae95e6781bcaf1d229c534cf3647a8678c7af2604ed30d6b)
(k 8 15 0x2b232211f56d5932d330ae9635dc6bc664c7a6e2aced33c27c294d903055927ced1d22663045f81793b55b1b24f99a0d93a46e8ed0ed334cf12ec79862b22b218e182ae86e92e2ca5a8d930c30cbf16530e63d13326ad812ed989995663a7e7f83fc2fc9f15e998cf1371fe19e3d93328c2fc668ed1aa1da6781ca678f62fd5d2cc182768e91ba3943025f9ee2cc3b4cf2ad47072963197156264dd31c266728dd32c2b258ce533c3fc6e9860cd27c58ccf2f276a2e0d90a49aa7283d99a1493a4dd2fc156b285f82ad334fc1af574ff5fcd51615dc1ee558559bf2ee998f62fe8b98e18e2fcc30e505f9ca6687c8e51373347d1653b437876aee2ca5255d08b08b19a6c87498e618574bf1d25e41b239476bbe9b8585776bd630bf1650d93e46e8ed4dd1333d6b))))
(br 203
(br 91
(br 181
(k 8 12 0x29299855b1e31eb99ee2ce31ecd93730caf03dd332c6c78db23c16a1ba2d4449ea578d99633ddaf02e4f531c3b4d10b8b3207d30d492ca17631d6937418c355332c67b82ba4d926524e50b2af252420c1fd1328411a5d9866da1e1421aa31a5cc4e9b21aa3648d18708331d693d444c334c32ce6e85ccd9292729fe05c942334db0dd1425d8438db1eebc8768e51b22e60b66c9ee5986c9af0af1ee31826ca143d630dd0d92e45745d8d51823745e4ed1b24d92607d1ba4d8ed060942364639b61da498b344ccf)
(br 163
(k 5 8 0x2cccf0cb2bcc5844ccf27ead8c791f266b38c584bb260d91fd131466d81326e8b3a6632caf18b4fceb)
(br 187
(k 8 15 0x43d5b03e5b15957923ed18769db0af33434ab885484199a39e3fda55e5670d1604392bc8658db302374992e25055d0c69992bace99119d6055b1db2ba73c5aad2b9843d372ce6182cc394b495647d6764c43cb38a08b9ad2ce8b499547c7c8b990f376bc87c9690e4ae66bd790f9344ae83e4d91af3942ec5495d15d6bcdd504594ed78c5e42ec5e5c95cc9b86686343db30638504bcb9eb999e31e282ce97943cdb08fa1e282d793730d630e51633743756919633a6c95b0d90a96e43646582ad5d3dc47d915a443c57865ad27c85a4e519b3657953533)
(k 8 17 0xcd2ba518b30cea7e62cbc827eb894166d5d066aca8791f36c5c412672a82141674a4aca7f8689413ae47c5042cd650e5534ff1650bb1a2a6b66b4836c689335343b436d412f2b2b1e2e269c8f8c308f96644cb993363c20c5959b0eb2cc5e4374768ab5c4cd99531e5f41dabc8d9595730579062cacd9c330c61c3656564cff0b2b262ca578c32668bace2ba30c6454d17306f5c4cf0d1ad22ea6185a8ed0cab5e23ac8986b8859849ae62eac5836d736741eecead2a085cd9d23e352364b896962d6563c5cc6cd710c305799d5cd4109735eb8b1e1416743b51f2f2b28bc8a4b5ec39fe0d90b2af25c53733c33caf30e0dcace675872f27fa2eb1852461d652e62e6292be82cac3b7e3265f5175a59d061acab38d48d95342d2cea827f90f0ceaca22ebe99e292282b98375412face8a088f5a4c096763d5b))))
(br 101
(k 8 16 0x54ca38a50c30538fa26ccf0fe8e8678c32bc2bc5e45e4af13630ccf534d92fa33431c24ca984294d2344c8c3364f506f1b61a5674ff0af07f156264458af3fcae9330558a520d1759c14e7f8a0926508a995d30e5051f19515345c142b89755048f95d33cdd08f88f9b6126c7aa611f2946da8e45c1fc1fd532ac2ad7716316328e336aea2629a4d8574a69365d5410bc9462c6296a99362cd7733ce509705cc6f186bfaa65dc30c53457ace56c58cb3aee0b60dd24cc70991fd533fc07f54cff51ceb)
(br 90
(k 7 13 0x1860a08ed2cc479261265046755347c0c35e4ad11f5c45e4ae97d394a10ad0ad5c4851793640378fa33579364ba8852fa7c99e1732d630cbb82ba7f92612e26c558be9268faa6748d109333c5c4f531c31c7f8c30d951ceb)
(br 200
(k 8 15 0x55cbb8bcace6d8ae85cd9b3b4bc99e2f20d92ec5a4c71b6bb8cf3fc15d36cabb3619a588ab99e19a33c64cdb5dd470adaee5745dd6305d8b33fc57ace8b858c47c1d46d83399a7a8ab95a768669d60cf58cad9673654d30c15a678db0ba9da3a58f1b22fe1feb9aba18e2e6679ba34e31e6e436d7358d4d0e956d4107698e10626c7582b4d12cc669fe1da5588f8768ad3a47a8eb11f334534d930c31c29ccd1a22e62f2bf96770c2ba7f9d20b31ea5ccff0c328474b5206f2e43fcc708330c31ccd1a28f8b995d29aa08d90689fe478a08cd1a219a4b8c363cdb0cd8a11d2c08a697d1b53b4668dd47c39430ce955c3b4728e90e91da5985099a1fe2b5795cc3a4d933d53)
(br 68
(k 8 16 0x17529a578e91a219a7698628214205adb5534d93e5712d2574be8b597d1572d6b881ba1f57318655d7133aae86751d19d574568b4b2a1735757118f2c65ad75504e906e8ad5a43654d2ba1535257d394085126b9ae255c8f9da678ba8b186757357458cd950447cd08d90bb94d2ecf506789323e748d950461ad21f2186b4afa33a5f4ba8c30c354d49085061aae508528871822e4668ff5cc3b51f04fd4d334ae9ea2c611d1da428cd12a19a6eae61868f8619ead48b38a690a55c11e669eada830ce90c3534669b25257136c2ba6d9531b217151c5c43fca754ccd1711b23fc878af30ceb)
(br 211
(k 8 16 0xa982e66c97629c4b9fe1760b9b52b88b395d604528b58bc91f3023d55d03d88d5c443d793b4b90a31666883fd670835ac5fd632ec7f0d10cd2cc54cc125c2963f8ff27e539b621e2fe59ca992e5246c91f30c1fc768bb8518b318626d713021da3fc54d811fca107fae654cb1854d810ff39eb989e4987482c6b58fe72a922c62e65256b43c5c4282b19792e23f8bca9a56cb59b221e8f99e2ce2a62ba678ff3a428c418b58a09fe7485ac5acc33a4cf284504b595324c59c524b58c31267483fd6b5ccdb1531ba8f854c7f8930ff126a09795cc5c4ae96747ced11d28223ab58b58ff1266e9b21795cca99d62ba58c2cebca9a2c6b886d8ab126b58b89790c347d533d4c7)
(br 222
(br 35
(k 8 14 0x2fa6195d0f534430c679730c347c2d636cc71867a8a988ba9a6c836cf52ee29a469a2b488b8374bb0e931c2cc4699eb58b59860d15f55352431c1ca8b87a8e930c30c58d773b5b9076986186a694711f1ea30d7714d365a111728ee8831ce919e3651d0c71a218e6c8b98d933d530619b236cf95e42bc58d75017737eae8fe6d976364664ba99e0ceaba7498eb986c9861ca16b1fe5d9d219e6e83648f9766d86d9a21b2638c35a45342eeb196b3a41fe569ca1fe6885cd6b0c754ced5e541)
(k 8 15 0x4746388988d33d6b0e930c30d530eb1ba9086c9492bad0847461ad6cc8674e92ea1866ca821562d6364374c70a7282364b9182282c79b60b35ccca95d33c19eb58b5a3a54d490e914e524c305cd411fe6d8c347d6905085d8b33942848f9da2ae714d58d08f9534dc88f86f2b487847b1e17747cc7ae65c9b61c51535347d0b1aee54cad054c46973674b31532b4e51472d654cc10e53e4cf0bb8f95ac58d410dcad65dca09867485d8c718616630d4d36579))
(k 8 15 0x21e47ccd30c1863b55322e1532d66e9730b9aa62a6b18a9ace5ace90dd14e6c9fe638b18be8ab99d54d7917d5ac51c5cd5357445c19a30cd95e43656b3e45a45e4b98cd2fab59170b9af2a68365791955cd5314d33654d5d39454c898a70932a68b9ba2e251c30cb8ad60ff5cd533b4cf0ae96b2e45ccbb0b32ce23e31e49ae619eb590e2d659cff17314d5a4a31470d90c75256b44c43c8f9862922cec087fae647c2263389763c61aa633a63c508618c3aa6a48c7ae6b19b61732c67f82cc608ce98e7faa61663354715330ceb))))))))
(br 118
(k 8 13 0x1912c22ca2c22d647cd7ae632a2e4b2aceb88b5a82d482b6c0861ace54836c3ac8d2ee30d670ad1825cae2182b0b72085344ae8bb9524c8645713b22ca2ca19a428b52256117111f51c22565304302ad85cace5944495a28e5acb2932cc84e8cd17317132c5c5650cb2b4791320993d55d147282302b59a22d63d4a391f28254af219a08f88531c5d95a334b0ae25743d48f851cbc999134db19e0c33d55d3041965688509f2646045cc598731868f8619ea6082151f1ea5185dd730853d4234cb2ec32c0f28f889134c08850c13d4cd34559)
(br 117
(k 7 15 0x15b1632d299816a668c343c2cccb1b23825ccad8335592ca5a4adb3a584c5b1e0cd14636459ac6d7aee13363ccdace0bbab22b2b2865af22b663d4915b59ccd1872ce2c6b88b9aee112285653740a6aee99ae661c4cd630c392630c3759559cd93fc4dc5045398b4fc5cd8716763c63ca0ac61ab1eec7aee6d8bc8bcb165dc2828999363c15ebb9674cd47)
(br 122
(k 7 14 0xac9710a3af2081344b59790c31255967458c992345dc5ad8f19d5645ad47274564b385dd5b2ce1feb2b3a51c3fd6b0e2668b18524cd1b2b2824cc31672ec30d5b1633dc5a5655aca39ba2b22f2b38ac8a708d3442b25d986bb8468b29672b661b1e2b68b830d770639422bc30d796fc2e567167342d78578459eec78ad8469767f849a7eb5863ccb51cd51772e62e630d672c628e8f86898731619ab9a7e1733169f8f75acdb)
(br 123
(k 8 16 0x23eae9822e64e9722945685a424cf91735256b0b48fab18a71472ce2c2b58c3a924c8bba666e8b38a48a75ac1f2458a72926e8b585256b36d631812929999a28e5ac132bb8b59f25785ac5cd6321463d490b347cdb344057926b591f0af59c0c65d833c6323e558c799623e56cc7906bbae612636cb58c78c797334219d2bd796bc196bca1e2b25e51f5dd6309b30e23e15647d735dc5ad8b1775e45ad6718f51d333540bf70c2b2c5a66c786bd790ac9812c266c999462cd77049b5eb5a8e61c4ccb598756c166e1ace36662c8f899b1e31e1335351f19e5ad7711f31e57ae6067ae63358f08fae60d15e45a8c7a82655af5dc5dd8704d84d9665f86356161d6b58cd9)
(k 8 16 0x2d62d630ead94217336456ca15dc5acb98b5b0e292be858587594594b596963c66436569372bbb3a2c6322bba3e18618631c18730cc122599065ae244c499912a431d690b9a9a30cbb9652d66cace16b1764284499a1632bca90af316618548af32c2bc678c32842bc61845cbb96b2bc9f976b382922d6b098b0ce91ead96309989eb3986c78b082ec99986b398b18f4dc4cd632e651c30c2ce61a66bb95e15b61c56d8f2e658c30d6728e5f844d5b17951c2263ead60fa15ec7ac60c6146578b35dc1f46e88d26c5e4ad96b18f58cbb853ae61125999a679b204c91a594c10c12741a2428a12ec1f417933c7d4746184f94a6c8bb9672c617629d872f227e33c53ad630ccd36cf9)))))))))))
(br 144
(br 166
(br 117
(br 153
(k 7 13 0x34d770c3ae6674c0a7e33a0cd6757716d50c5ccbb98ac785a45ccc48c0ad2548c39732dcc90a91732dccd0ce8bbb0e5b85495e2fcd90bb8f6234c53fc58c5f9770adaee19d5dd6d18758d9f19d0b7284c5861ca15dc34cc38bf31434d4363cc30658ce96d2fc23cd318ac78c78d365c74cce8c4b02314674c0b2ec3aa62ea57462caeaee5a547)
(br 174
(k 7 12 0x18359c60c5dd972dc1a6c0aa632e19758d8736c34c51cb70dd30c30c62d4765c43d772bc51cbf061cb7334334a91872c65ccbb8c085dcb99532cd9711e548bd9872ee4d99230e30e658af314ff0cb06598b604724acae6594c50d4985524604b2972302ac99a0a960430d49374524525971c11e5644705850c198ec5987604302c3963316b28c1863977725733255f)
(br 195
(k 8 14 0x8f0a99962b81dcc50cbaa6e985b5a559d8304798a1fe31447862abeb18604b1abe23d8b0971523c4b1ace18a34c31452952a9926292365430ff09717b2341fec498f1925495f284334648ce9b2478c19ab1a954d6707f95f364648bf152628b28c18c5694324a10af98a695812e55b1811b62dc61865cb49522dcb6828553314bd9fe0a918acb8fb99d4fd832ee18662c594c082cccb2caf286d8931ab6043356562db30b298aa98d4b06af86d866a921772dc294c313f2be6d9b2a194e1a662416d604b29722ca524d30b732ce505092e312d28dc952628b0854dd309d3158118950cb38c0b1618a2c26186196e528b38c48c52a44298d2ca64413a62b028e830cc1a86314b398b5b4d905cb1631254d6315f2a628462b02181365771890c5604284b38c56951d1913022e48532499)
(k 7 13 0x63ca18628a985089314930a34b82366254d598a18ac18d98629723646ac6c92ac5b02af8b8ace10f10f63d970931652e55f087b2257d8358c60c60d6706cdc160d5f0a13165dccb94ebd85dd0f33e56c65c6445fab658ca198363da3))))
(br 120
(br 102
(k 7 14 0x1fe04f9767f8a51912c62f658d612e2604c316333cd90c519e19e69826db92e261aee062ad65c8c35b431e57c1dc8d1366189f16b33c2d6589724483a2be96b10215f33cb15b458d8509b60430a469811c133ab69fea48678d33243545b432cc53fc2f6659561365f823c57956698c784f97b29ccf0a318f50c58cc518d157674c291a11aaf8574a133a314cf0c7a6668d6d30d59)
(br 127
(k 8 14 0x5d8c798632c57c564a11872be659360a71962bc8d1490ee2fc30ccb26d7b0c31421672ed73196629aa16d1764685d9522be2a4628548972be619262e6524bf0a9214624b487f0b90ab0d2b495257857830cc49535f4a909f07f2cc8b17b0a90fac496d2b2b3996688628548c509913e29c8d14a2e4bb0a99332d65f93617e314a30a10b693e61d6732c18a6895e15b09b61c284c3aee2eeb3b1215e2cec384e97ebd8b3ada3165ac62d872ceaf85f8538b69772ce5849f61cc530cd9055aee57c57cc50b31422da65c30c59abe45ad62d657ca719d11e2ccaf8beada314579a2093292af8c5574cf)
(k 8 13 0x9308d18b5ac628a12ba678ab86355f24c5f8a48a494a14a508ab98a6784999210f33caf1830c563c33d5f32c2be3e828549244649aa21e11ec78af0a194a1722948d33c5acc098757cd918f05d58f62463d4934461cd91970d29a2beabe16b2946299e17218a18750ca53425acd943c625675b4c319b08d2ac5749f19b16d3444f99e19e36469aee1a61a215669a8e5ac63cbb8ceaba11a2cd6b33caf035e6c93e2bd770d95ac50c13e6c91a2d262b1e15e698b595b57c2861b2deb1e2ce55c6293e2fc31ad995b57c60caf34435432c3155715e14e6c91a18a0afb0a6a8c5634314afab6508bb850b1e1d4315572e457cb18c7ad61a2bb957294cf30d59)))
(br 123
(k 7 11 0xb71a52da2cd6b16b5ec0f95acb70f93158114715610a364b711f25c27d814cc4cc4cd810b71a25eca18bb35435426c59cd51a25bad65785acc197b17b5cc51d432bc6daba2ba5ac2d64ccae8589a25b825cb596e5745d9aa09943cc795d36c50cae99e5cac609f3646d83065595e2fc37424d8f2c62ccb70b70b496e5d9aa0548c523d9f36d6b060c9b18a6a8cf5751d)
(br 124
(k 8 14 0xaf8669a61771ba3351d2dc36457c2cd9f0a1a3e30aafaee66847ccd30223ebb972264db0cd2c626c0c59b24685f3342cc2dc548af94e2da5599a3e811a2dca73345492218111e23e5399a2da314bb1522beb19726d816e6c8c688f17e63c930d95951d067aae669a615633433c5b9b257ad615e34c32ccd4cc16b604930b19962848f9522ca0eeab8b5a3e2be509761522be244478ee3028f99a302152604cf16316e2c65ac20d812a420cb193a668ad95318119a1f58f2ce18f61d5f0a9b023025193a2be54d6b47470c33c5dd330a156cafb0219a604bdad60679a64a95f2ed590a90bf5acc386d8d29872dc26d6b1ed1816949919a3e8c55b4d91432ae1b25f8bd95e59c32c5084d9b2af85b8d908fa863145b99a11f25caf976b182ecaf09d10e19e47c8908711257844936244cd5dc16e32e2ec65d872242244dad6244cd11f15e6045d8912b56d374c3)
(k 8 14 0x19e57c8b058a6633654c694c3aca2cc33c695ad6d0bf066c8f166a495715f2856b56411aac865956688538d11b61a63445ad770c7aee99ab20b12ca21c34d6b1566685656b36d6d15f19615f5dc508cb2dc6dac65c857ccd17212629c3f853936638b717e177264605532ca14e2cc364990bb19a6aabe04296667af60ce9062acc398329c2ca458b92cc5dc992dd6b0bb96e6242ec5b9b216e6a85b86caf65b4bf1492da1592357b3353315f1892fc5c85f94e2be638428cd0cd302af8678fe5984c859c8d5b4bb16d2ac23e5dc6c9591ec564b496d0bb5dc8d093354234398c0922295892dcd13fce5)))))
(br 164
(br 117
(br 175
(k 8 13 0x2da27c286be96d2cc50ca11651815f4b6b821b33025a4b32f604f8b6962d99661895f5530a10e62dc49b06c38b489f17d09f1b6b6b0ea194e13215ac3823ac3bcac48c4b5e35eb08be8c1969654b6a8630e5bc61d6d2f632ac28e0acad8986192306658448b29a62c6658c38255af30a4c992f284c8c199634c9b0a1165324c706930e668c485ea86312508c33755d0669a52ca0d9475c52ba428d08b16c41ca5982144d96d364b70852fc618c711d1ca589321653942fa659e20d22b66199a568789a5195274ae8e562579)
(k 8 13 0x56cff02f55d32c6d8b794e50d830ae9fe1fe336b796e1b6c785e44fca72ba5bb06b283356318f56cb78c38c3ab650c65cad8d35942b6c38b78d359456d7b2c650d8f0a909f2865bc47b0ec1a3a618b6866d6f13f60c27d8f16f5e4ae96e13229cdb0b795b2dc23c568d3142c78c1a8661ab217d63c594beb0e13abc8b79630dd2fac08b799d19d6046756917d5e5970c3b2e5a4bab2a548ce865af21c933a66d335fc30c335795bc2665e487186cbada0cd23ac39971792dab7a8632e302998c311d0dac385d4b298619619643a66c79a6a98538b78cd2dc132cd9960b32dcbf0b296e334589a61962646685a4a916e2f65fcd328653b2a17d604ca8605535d4ac8d2ade998b785b8ca9bacb8c99835ec60cb7a863365ecd357547))
(br 122
(br 161
(k 6 11 0x1660d95643546c8dd57c5bc66aa66185f42ba6a84a8b73755f06c936ac9865d8126b685aaf230ebe86e96eaf8afab22be18621d8f54c57435455afa5d54734c61c2eab19a22c6ae85d96f0dd30eaf89f30cdb)
(br 89
(k 7 12 0x369865488d15f3541366a9762be27e4d96531c0ab2a45b48d3445b9960b596e1952dc469026a99a11d2da4989f0a98b6ad6c39860fe19a5b5872dcd9099afe2ea2ac8795f54c2f423c6cc6f2ad470732dcd30b69b2163364b70528bd1fc469761a21bc439a61a21aa5399a30cdb)
(br 188
(k 7 13 0x17d2c4f115e4d826c9f2ec274b70a9159186b68b73442045b98e0b12dc5499a16e57c15e30c5d837885195624a96fc0feaf8afab661cb709f1632dd93474594cd0b70c396e54ccb0a531c26cc35b4d90d92be23a2da6c8c707d30ca915a152668b195f2dcdb11d0b691d11a549a23262dc2be5ba3a5f4ae93216e4e830c5b9325a82ed5f16e1325788d354668ac9530c357ca38bf94708163cab0cd36c264b72b4d3)
(k 8 13 0xbb1a361c30c28e5596a18654ca38be95363caf8af97d594bd34c1866c96e13e2dc15a699866385e8b70bd132548ad36c0d2d88b695a668ac8265815ac2d6d998716b2de61d832bec49690c0abe312b596965416b6cc69587624366c48db7b434c990af2f634c2d64dabe2d661cb496e6aafa04d84d986c48d30c4b661aac396eb5869ab21e22a4699b354d751950af9a617a6d86d8c3375890579a64c85bcab2b21baa3aea0c71864d87f9762ac1862ec9530e5b8a397f2be699aaae82ecdb1b2334638c30c398658cb70ab0de36c5b8ca91d63cac84da8e186a99a61b63026985ab0a5f55f23daf))))
(br 97
(k 7 13 0x6c8ce99e54846b1219e19e54ac611e354364ff0ceac65eccf26c60ccb9795b465cd305ec9b794b08c389b0b55856d0bc95d26d630b08d35b4b157c06a936c3b1230eaf99516f16f5f44ccd5b1e312bc9831b12f2af833c4db3acbada2beb1aa60c2af64685bd9d2f2b68f2abe31e60cafa8616b55cc199f16d2f25ed8f2b62b62bac1abe4dab2788db)
(br 127
(k 8 14 0x17517a31226c2f4bf5b42f6598ae96b2fa54c5acbeaf657c9b35411a57ca917e0bb57cb3046ab25e45f8a9966b69a205399a1852755d1421aabeabe30657c29cbaaa64d851cd12a6548a98a9af257d6d32c57c468668ac8a72357900cd2357b61422d7d08b5b4b35ac2545e852ada234d10b695f60c57d631af2cd5d33c28c594bf03557d2fc33cb305dad630ea98acb3a2d631d7d624176caaca4d89f96f2ca2b2be9870cd91a159614d5195336be8be9622de674beb120a72cc61d635956b2dc05894eb299a17b65429c6896254c6557915361cb28c3b12beabe1663123666898757c2ccc38c495f2e62acc3962342cdad605fa665ad1f54c47c2ec59ad6b28568a704497a4d829cbd2dc22c5691a11266829ccd2c454c588ad3459d15f17b66cc4856ab20e6a9852cb1595795b4e5)
(k 8 15 0x6aa8e2ba678558b75ac2f46a9a205758917b354bd0bd9835748d19b5b4cf13e15d50c66cd351cf10cf06995616a678a554c2cc266559a6b582baaf96d0a72ba5ad7b33c2ac679a60cf34d5316d19e4fab22ca5e45959d19d6542dc458bc94ec2814a438db19ea98a9ad60a733cc38b757c34421d6b66c2f62c4c3ad65e5655b4e5066d7d35ab584f8e55642d6b6aa6c082c4b71a72d654c5a9652ba678db58ccd1472a617b2dea386a84d8d55ad8f2dc2d42dcd533c54c1832bca995615e2fc935acdd0438638bd1920fac4ad617aae95214e5acb736d1d)))))
(br 172
(br 153
(k 8 15 0x27d373d42bc2ba6389b9767a98a186bd8304c304b93e5da860d151cb70850b731c7f8c317631213a5d4c5286ce830d9d34a5eccd0618b766cb9ada6c85f42bd8b1672ea5ecc30c5a8e498c795618669c2ad7b5dcb58c7aa67a9a618a32454c9f17613e55c25cc509f344bd96d15750c6c9860ff3145ec2f46c98a5b4c32fc6243456d32c2a60b91fc4797b5dc23d8f27e5582b4cd2faa3837ac791e619a67884985b46399a5582f4ab09f98d21ccd1266986693f2de5b8b686c973624bd9fe7286bd432de3fc2dcb6943186c18479431a527c0894dd8f2dd77010a5bb3627da50c55dc63c324af2eea18bb9a6a3832d8f18f2da4d8ba96d3142fcd354ceb)
(br 161
(k 8 15 0x47c5d4d19b209716d3351f0cd1b2c18b18caaea34669d8d1a75dc5d5832ecf51d631a31ec19e215e47c1aa5c85e8ab95f334619f22ae7b8b99d6ca94e05d9ee34d7d0609562dd9d1a92e436ccd0f71776342eec699e5787887887aacec698618d34c634bb474684156bea8e54c2ee478af30631e60cf130c7285b9ee052d8367c8f18d47cdb0c30f12bc558e533da30850b319f36c679ee12e69857cf52c65d8ba86cb1a61851cf72bc674cd1caca9a22be5dc5b43168eb4a2beca872d8b32a6741a6678e567c34cdeb1ebeaae64c5f4af99558c336b68cf32abd8bb8654f557cce98f6341a23366199363c66c8f98f51c34cb9aae31a1863ac9f57d755e42ec6bcdb05eabe1562bc5b9aa2ec6685b8af34409534d5f060abe688bab0661862c3358347ca385dabe6d9ea18651c172498c1986af8a395e7886d99d2e635e3d5473ac1472bd1f0af3dc3c59d33d5d)
(br 155
(k 8 14 0x788a733c176b582c627ccf2f4649e2618618bb0af176574cf1ee6a8eb02de539b6668669862de6a8618b596f18e6c85bcc336c689ea17369c2e5650e67283356f14e2e65bcbbaf275830cd50f536d5d030d6f364578508db1af181674b79b27a8574bd1922f26c9d6c496e2f25ac66833cb1af21630db605bd5ad850cd2962c2c0aca19a3266059d65418f33d7916365433478ad617e33cc363430c2c25d4c317e27cd90ab0cf674609b61b207360c5997336cf70ad96f30c5dd8d2ba15e2b6618cd33cf118f0db5e42ded1aee65436d5d3ada507b9b630c31a618f70731eeb59b20bb93e5bc5798631c6d9ea2b62fcb78af15b27c12a5799e7885398f2ba5dceb624c51730f560c6347a91d19a5f4d117d2b6614604ca98f634c305fc71d8b635e90d498f634c099518d5d5d318d69d6b16f0ad23a2ea6c8e28a1335810cd2faab8be85d5a73ad735e40f162cbc9865cc5cceb5755f)
(br 159
(k 7 11 0x10f17f3065edc31a619a316c68abadaaf8bd8d1aea15f2f67f8e51b32be6db1a306b69a21891b65d8d78b687336d8318324c394af8bb2cc2e4bf1a70c99ea498604e52cc394c98b3594c70f10b9165334578dc8adb662ce579ea5b859cceaca3c4579561812e42e56519a053b165b4bf8d9932c68c73d4db34d6b)
(br 163
(k 8 14 0x2dc628c1abe2fa6999d1750ceb36c0865a963661cad185b8cf64c5bcc598329c474996941b23ad1d2faaf8ba8d51d61ca33cad18307c8d576452b4a70c7359b3357b0ab8c15f4bd98111d0b2aee19abd9930e4a3ac5b4a52c2b43d4c15f4a734d791a519d34c3d47295f19f3165dc579a6be85b99d2f233abeaea68821c2eeb397a2ce0de1a25d44c8febf95619d3544c95e2ee2bcb734c31455c2cd7b33c2cd5f1a52f6336c58bdaee699e22ee1a6d28b72be6d86d8bd9aa16e5ecd13dc57ce18d30d318a57d811815946959d3ad5d)
(k 8 13 0x8eb0618e3c431a399b6628558ce9b65dcd30698699b67a8e50db68d7d0ff1b633d6d0bb98a34caf8624679363946881827a9321b6689a6be83fc36c234cb3d5891a630258c32ccf9a6af866ccf19b32ca98af9b60cb57cd36ccbbb1a17f1535bccb06c99636d1f0cb55c6749f19d6f56d0c98c51a6bbacabc834c18931cff15e629aa0b31a66a98357c2ee18954d7f34cab099312132b68bf8d5132698c4abe6d8674ff0ce97a3242ecd526c2bcd30cb1a619a3065e95717267ada31a1aa625a91716855f3c55d))))))
(br 176
(k 8 14 0x18a31a306be861d8d30a65abe7f861d5f5941a268d5318361c19ac3acab691d0cf1fe3ac3fc5e4ae9d6c987f91d0bc8bf314eb6cc302196c19fe30630214ec1af275abe0a716a574cd09d2ba3263345b94e759a6a3833aa9ada1772ba2d4688c5334afa8e30d5705cca736c36c0e55cd5f15f365953125c4365653fc18b6cd5f1b31b351c6cc6d8d30c55cd5f29ceb05b483364638b69b60f90f95956d3356b4fc33c3125ecf74742caca8d98d2b26a39d630cb1a6e15f2de6c86c461d9157cf11ba31e1b630d5f1530b7abe619f20c32f2ab96f0bcafa2dd875dccd04fafa356b682f46546349f3655f28e5386caf209f2f55d0644d957cc30b90ceaba3146c8d3654bc95e759630ab94e2be5ccc786495e758758cf09330cdd47543)
(br 178
(br 159
(k 6 11 0x36cd33d409360cc4abe7586d8639fe0d36142cd6d57c1fe0c5364eb17334c66abe1ea36c75a8eca94e1953642dc6554734cb50930ca9810af15b6ccb73d4b69a63941ca5d9fe36d6b)
(k 8 15 0x1fe15d58d5f3d413663aee6a8cf09916d18762d5f16d5e41b2538cd2ba14e2645c8cd5e4c536c1b336cc58be8be926316316bc9b6af8a99567a8af17917936d7719e698624312b696a7f8c08304c49fe19d3fcc4936b6af21a65c9ca2d632e34c65cca85f9931a633634d812bebc829cdb1a6b59b28e823e539a67282f26796657cff0b30ca8af8cd5e4d932c334af85b95f364db0b496e2ac2d466b2a1823555d0ce8ab2bd6b05aafe136c088e8cd6cc15ac095e15a2ae6694b17f57463d935dc26466b2a12610e5d4d51b6c5af2699ea0af9b217e62b6617ec98b485bb025d4c99a630266829c8505e8c52f253aea1935a59d1b317a4c85399aca8c98c999d5a4bc85e57f18b57cd3574eb51c3142f236d1d2c66c8364c08cd314c30cf15736cb19ee1860c50af5acaf98652ca39b21b26382aec798a5fc31d5f36cf50a715f58ce517b3ad37))
(br 163
(k 8 16 0x5ec2bc32c1327b9aaca98b08703f9568e8af31619515eb485fc6f23e2bcb9059b16bc9aa15e5b9a62861955a4bc8990b962cd309f1a6549b67a8788ba91d05ba3a4c9a6c082cc6d8d281823fb52bf8355a92bc5fd690811522d57905ba3ebd9a67aaee0699aa0ab33a316a19b62a65dc578539aa69b527a8c90f50f15dc2e4db5e4cd02a46299615632e156bb95214647c28d815eccf3c4152cb9b60bc96632cf157cff1c315365cba985042b2218ab48c88b497f65cbd4747258b1695dc1bc4747f97f1772bd976a45dc5d40de318af2a41a6bb96e2e26d86693ed4827cbb982b48bb9321772645dcc15e4f504f953654bb87d0ca8cd9ba318d29975dc5fcd68bd8de286a98cd8bfaa6cb8a9aee64b5232a5ec32a314ff65c6b4cbaeeb49796742642bcc909b0c92a66e87f8af5dd9704fb86af8cd9931a660d7b604eb)
(k 8 16 0x5e9a12c6af8be84b89b1792d2be9aa3745f44a86a8b5186499a632a58c5c58b0499a62ecc336c3545d93e1953742ecdb16a16d30cd32dc5bc6197d54cf506d93e1b62f42ccb9992b782dc7f03d96e1ba618d398936cf50c927c6aca118d5cd5f3ac57c1532f4579927581262dd5f3d4d305e56f3127a9b633d1d0af8b68bf8bfb12678b183145e8b524ccf0c0ac65dabe7f9e236c34c54c196af8c59a66a92615334cab17d16d07f58d5318b18758d5f05498962d71065dbd34e352c4afebb9b62be18a57c624af9766a8264a915f3142be5db126d9fe7aa960dd0be9793d4d31972fe1a6649d632e2eebc98a1aa0d530c639ea2fe758bf855d7d23e7a9a6c487f87fb365ad6d54d3307ba3a0c58c4b2a7a98130d6b1d65dd37)))))))
(br 142
(br 160
(br 108
(br 180
(k 8 15 0x56c7d2a4b798b19d32e196ba94d33c61851cb513a09d2dc2dcbd21456ca38ad8bfa8e57cc1a7e19627da50af8bba8e5e4ad96e89857cb72b627cc191e548a38db1662bc2dc930b727c27cbd64c30a2e85b90ab79d62ea2d6a696d16e0a951cb5854ac6d2836d9717732eba8baada30ac4824c4d96e6ab263062daa38ceaee19ecba96312b79ee15e2d4614a396617218557c8b98f0d551cb58ead28599471b6b784283eb3a534a90499662d651c732de17e42861832d9d2145ad4d2a48b15b185166b794916f5c41f4534b90ca274a92dc2fc6d81b6c791e2fc9315e19d2a4cf18f28e10a6d93e30e2b6c796f28e5dcb714713e15e2cc932d632e5aca396f2ee5b9aac99c20cf6f4618ce9122b66742343fcb598f2a58509f275891bf0a91864f84489f22d5f0b90b96f417c618cf2a4d304e87318627dd3314e9)
(br 186
(k 8 13 0x18e5085b8cb14216e4995228661857cc71522dc58cc304d9426594a08933a5e5630cb9792e65494b179565890bf13e14222c284459366785089f2ec61abe18627c578b315f2ec52c284c8abe67a8615224c3549d34ce90b716f061adeaf8e619616eaf9531792da675ad3aa33acc9710b896e5e90a13e2f45b8b6ac6c982dcc1ac65e434ace85b9baaf8b7b0a0fe54d6d179316614b6a9a549d62b231eb1836cbc8b765ca69530b75aca90a92de2dc2dd6b62433a5485985e8a9675931632dc2a5795b4f7)
(br 210
(k 8 14 0x1a661c5e54917719f10aa4ae2286b6869ab22ee1c22be7498664c186749a6ad82b6c48ceada5e4a915b21457d8305f8c56256f17f2be60c2144984996d2a4c9b1e31e31ecb8b6abe5dc33d790d5312b796e2de60c498c796f2dd6b0b717110a508ce8b6a9a549b6708b796b19306f2845b9b60b7166478af17ec782fd8f24c74c5c5af0d55e42159d1892f25499e7b8b89a70c31791776745c952c487f8af19ea1819e428bb0892a4a157c2f4bc98a74ac62be16f614b89fe1492b6675891772c6b884d89f614cf1632fe5b45b4b7a8e7082e56d070ac6b8870ade6d85fd471772c66796f3dd4b)
(k 8 15 0x32e6bcc7b3ac9ac65bc57d4b060d9d58c5c55f2dec495908532616a64d9d5e4296af86a9895bd8506dad617331ee6833d71674625b51712e6bc8b88bf5b56316d2b6db82e616eb1af2c483fc6d98f58d9718750c3fcbc9635b458d6b0e10ff50c63d6d2e6a982f56d56416e758b59a62e6598458eb16e34c59b1eafade16f1890cf50d630c318533a5cc8b13eaf9d25d8314cb0af98e2cc57ccb384384a699e11a30a4e8c536c624af8a18d35c4e08afb0a74833d770c536cf752d8d))))
(br 174
(k 8 13 0xeb15236c5a43aca90db31ce10679d25dc285470e90c5142112749526d8549ee1773ac3acdb2dcbd0eb1d2384af0a905c9a60a6b625ada92a42cd693842d25e8a90a932c61c5498a7581b65495f2ec628d33a41c56a4b496b384384eb0eb314b55cc21c1b6c194718357ceb19e34c2dcd509b16d3acb51a2306624152758bf86db06638638d12d432e60cc7254c2b5e2e61b665d7f0e1afea38b0ade5982dca396a3ad430b58a916ac494270826cc70afad26a82acc715e34ce1060ca32d25d84d8eb30c2d2c99a62fe2fec28c1ac63126856b31ca93a549)
(br 180
(br 78
(k 7 12 0xb308f3166d869859ae614716e5985b9730a963d7932c254d28584b315ac29951930ad2a579524e107d15a614bc9aa04fabe126126c29c21c26d84d9aa2be5da920fe2fc30a709950c28eadea92698384c714716b28e709a657827cc72f4e9064cb796eb98cb0f72f4c5)
(k 8 13 0xcb05e98a17a5c85d42eacbb3a3e85798a6e9ee34c2fc62c18c4fcb72f4dd0932922bc5e9a61832f4af98e30c24cc505b8bd18ccb3ac19d34cbc90a2cc28e598ce91e29abc95e16d23c6954d16b09523c30c7d6740ca5faf2067b266984296e5682b5992cd49051c7d3068999703eb3a2b57932ce1197057cbb6748913e024a8ece9632bc2ec384af0af97634c9363c67458cbb2ea6146a463d9d30a2bcbc9a6b98cb8ca9a60c3b3acbb7a3267b47b59d38414b2dedeb2e0c3194e16141cc6fdbd1c2d2a9274858cb716d18a5cc5cc63c952e41792b4cf1660d65f9520fa674568ce92a04f8fa23d9d1242b57916612a32a694ad04a97e0cf23c618b72d656b3a0fa18e2e96654a9270823d9d18f306d28ad14716ec996f2e63145246295e27e5e8cb3acb5))
(k 6 10 0x2c64d9aa1630db5b469b720eb58cafb123442c61d6afb3a6243ac5eb161d6a18ce9426e8758af98f16b1763ad9d2f42f2b195e1b633d733a4a9))))
(br 164
(br 174
(br 116
(k 8 13 0x31cbd8428bb15e1322d64db26648af8c70c35eca1024c60d1726c58d5f31c0b1a2e639c25985acc717a6d8af97e2865d88b86d91728e34a68d6f5f4af9a64e8578b30c730a2d6c49a12842ac31caf0c730c26cbb0acb26699aa4885d83fc4c89f614c70d32fc1951bcaf98e33c4c90a1a64686d8b18b1b0a638af94727c2d63fcc75ecbd0db17a176678619a630258c64d6b32a624624a12be1c227d7d31c7d07f8992ec24c579860de1746f4931326382ccd318322e57cb595b31ce1254a9)
(br 117
(k 8 13 0x478cb57cb7065abe0912dc658489b6598afa861322bec49421b61322b6c4942c197a2f634ca199b1fe136c18b485b8a14541325ab0e16a30e5b8b314242abe1fe16eaf8d328612616aaf8a19fe4d8509432549d04985a92a61d5f071132be83e8c30d209361d5f2b606f36c9560c286be8c3b1228623d832be7f8ca99b06f60d472a4c916f10a1a63565f85499604e9665b98e1962cc930c730d5f05a98e2fc56c4a986063abe6189f284152214a136d830af166152658bf0bf2d4b0a8e7087f853abe30e5e45e585534725b10b3584cd)
(br 122
(k 7 12 0x2dc29a488a6952638af99630c5bc17a4e8bc84a96e54abe2de5582cc2dd4d3845a4c90992f5470bc9432a4c334c08f166b58c31993245bb120bca265b8c32fa08f1c44284296e11e4cad617f2f2d8a8e6996a16318929a214479a610a5d84797910a624c72a415761d892f431c5e8a9274db0bb28618e624a196e18e5784d8a734c1660f26385d922d78d08b30b3385690bd9a6a1979274d5)
(k 8 14 0x2f6c99830a15ac21c21ca10b590e624c91aa6d86a99a0a105093e57cc315663857cb18509aa6396e14259860c30d6b284a395e04d15f1f457c5797f284142d792a186478b58ab2ccc70a395e2ac618b70b3264d327460c2cc47a8e166b588b84aa8e13a28e4ab0a17951c51c7d21423d6b185126c48c08b49876a54d34c0fa27ec48a160c22ec193218660cb1abe18316336c7d12aa68d498307d684adad66395214314716ebcada1795b4d10cb99331266d6d2cc09326cd31832d644c57d6331c44ccf09f30c2a43f854956598fa2f20fac494235e132598c4942312388ca90a122306cc859ad2b092a5a850c5acb35842d6508d78558c32cd4d04ea9a31d7908b58585334e1))))
(br 108
(br 180
(k 8 16 0xa92e21361365c4b7176b58c31ad1976558708b82dc8529ca904d96e2bc538b18c319214e42870ad6102a69523e84d8812f45ac709aace85c4d78c330e388b683fd176bc8518130e1172a4f553414e3e83aca92145eb3a4784299b14e0b773c30d9b1835b466c66d8f6748f19616f29c4789f1762a4a58b88e207594ece90a12627c618b726c6a8fa5a81c4811921a11c4a929a1022a42a433c9b0712fce11f214633e4f89b09b2d4c92141365a9aa1ea0f5765a50bf0f5695c50716140c195f6fcc9b66d28c9b2a6a94d275791731f20db1ee16e638fab58af96b22c3d4b68b5b3a5a86147307f1527a85495e1aa708548af6751707106ccc97148529a16a6a86948508b16e6a94d2740de5a87c90a3559d5e431c4d98629a0eb2159d1172041743e8812d46aae25982a4bb15f0af34c5e8b345c13eaf8a922c2d65498622e33c4f8bd07d0a92f4c35c4e9)
(br 210
(br 195
(k 8 15 0xc1b3e06bd8929a49aaed98bfac68b85d873cd9a265b9830a727c1d650870b3a17f1c2d9af23a49309f1a6a1abe09331c24cd309318e34c8996eb58659831832fc36663abe2ae56cbf8ce84d9ba31d5f0ce94eb78fa2e22e25ecb7b1e5945bd830f90b737424cc757c2741dce12fe2356b28458c63cb595f1bc3d4c71570bb58c6755b09f2c6c1936312b791e18331ed18dd2dea185bd8f18317163caf926142b58a53a4c30a917918916368ca58bd1c4428284b1986748d55c417ad88d55b4146b794b5941a2b1a9a11e2fc33e4797f2de29c5fbca15274ad66d8bd96b2ca2f65ad850dd62432eb185baded78594a170424c26c5eca130c5bca32261465fd6367418eaf9655e452cb59652b658c8f05188b09b2858909b186bd95f3a4ff)
(br 173
(k 8 11 0x3eb0231218eb581c2af96f17eb598636619eb185b9fe0c757cb79868b9422be5bc2de618b797f6056b0c4aae5bc5c4b196f63da30b196e24c2de619f21265486786199611e6044297e70a2ece8c48c4afe1e16255f1cf5bc55cc08afb124c819ebd90a5bc2fd810bdb66654c0932e2830c7c8b58b72d44916b2be6ac34ccf2fe42b3a15726c384b194264c30d7b2de6aaf231e17932ac496b2a452cb7abe2be1fe604a92fc152619a63460d530d795ece9)
(br 63
(k 8 15 0x14705b94e594b18a18e955d9516f2c63626255f1895c46054d1632f62bea5a862be5bc6391e2b257ca394d2cc57c6e9a31fece9a218952c5bd930b99a35bd811812e65bd5f2fe0bf68ca18398e11d2698748a15cd5705b9462fc5bcbb1a11595bc5bd6533cca8b89a729a655972feb1a2e19f30231d5f063abeab875ade2de2f6af8acb025b819ed986797b44d5f2862be5ed7315f5fc5656f15f0db51c67aaedf831cbfabe33c31cff58c1242747106f2be4c8a393619d57cbd96f19d58c853e45bcb1b26bc8d78ab9bf2fc3028b8c0a8ecf870abe1a62c66dafe063abe5baf61c215e384d35bc36ce90db3fd6b)
(br 184
(k 8 15 0x31ebd83fd7b07faf6bfad650c6ac136675e70e93757b0c30e91febd8539816ccc739e2f2cfabe1bf24c638df95914a17635649b1e66cc318f18f2f25cdb30c314acd99e08f0de31cc31a26d82bc3795f14e618284c331c30cd317e33e2fcdb5ac33ed1849b6650c3e4d30db15f294499868baae3065ac2fd171fe65cc795f1850c715ecb86c4c322ec18f775c2bed99a718331e57cc30afaf25a85a8c368c234d108d16a19d2fce118f5cc6aa2e678d88e91a1354d7979655631571730cf34eb18c4aae8b868afe3fc45d5f52c68cbf8cf11a1fea583845a88d2845186791e11223cd167452ded07fb623626d87fa2e3cac78f2af21ba6bce5ad6c48678548378dd294c30c32f4e90a11d21b617e7f90216e45c7fbda4286d8850a722c5ac893556f)
(br 41
(k 7 12 0x28e26e678ff5ec67d6b18f26eb186fd6b2da15933d7355c1e55ec4dd632aebcafe33e3fd4b0b2af615e63c7f99f5ac32e66d6d3125e4acaae1a61fe60d650d32feb5846ab2b786cccf17f70d630b196545d4b6745fc186b58ff2b2bd837ebc9955ac2866758f5b45e57f55c63c8b8cf2fe3fd6319b14360cb59595bdc9)
(k 8 15 0x2b246ade55c2ded1ac60a398f594c1b465a8c48850ac99a3a48d033d6333eaf9832d5790b311a0bb5944797a11a5383e56d08f624b50e9295171810f95b4234bfac61ba1256f3441eef48b70f756436c469f22fe1f2468b76243125a9a60b526c599c2b58ac95f1952fe19f1c2c0ad616e2cd736bc5ace92861896542beab99e2aebfaf264c5e47b97f1171a267833cbf2be5d833d7922e2f2ca8e960d631172be2c65b4afb065954b0b70d114e678625793fc74af62be11e26d650b70b72d42fc8d1fe36d6b0b30e92bc32c5f8e928c534a90e929447a2e2f6324ac8f908d14a2258929c62428ca69893e4d16743d))))))
(br 138
(k 7 13 0x4f85789b11a09b5e4a933c2be4f9322862a45c4c396b15957c9b0478c2942d18c3936469860c333c57cb317652827c5985294eaf9470d58e7b2a136c3abe58cb796e28616e163625a31a650d8f0a960caf9867585a8b896e34661ada063ad6312619d22dc2d6548a734c595432da6d8a1861cb729c748c90e924c6785094330cdd)
(br 192
(br 206
(k 8 15 0x12616e508c900c730c1ccb7296709422a8c91f42dc1832e2d0baa0aa708c91f4a90f71d25e85b95f2f62a4a506494216e26ca50a114a1d2548ea2f5bd08b030c8f09f1c2458ba5085093615226ca50b71e429a5acb70f957c186b59c24899a2be5ec4d8d31c215f2a42fce12da2c63fcb707334d1708b9c25659908b82fd1716f2dca1384bd96d68c2a428e59ad6ca8b68e13060e158c7fa2ec39049995e413e0b357cb596e26ded3322e2548d329c85)
(k 8 14 0xbd5c5b1064b62bc82be378c754c15257d53356e98e2b5e4c85c44c95234c5fd5f3a438a2e61c23255f5e45adaf07d07cabe7a9712cc8504e87d73db10d7abe5acadb120d7baa3e831d5f35e4e8dd0735d95e48509d10a5993230e2b608f175972a4bd8c99a610a274df89f57ce965415f45dcf06eabe0cb45d730dd61c312ad86a5ab19eaf99734630e5ac67ae6e6870865d532758528435a7a9bd00ee5093aaf8a319ee68508a50cbaa62a64d8a3275855e433c5e47f2e21715ecc4946146c39ab6bd4d18330e22e51cb59660993e4c38855e56d))
(k 8 13 0x5ac64c66af2564c485b8e14dc594b79632d62a65adaf2d422e5e46899a2ec3acb557c11ac297f3123454b0c4899594624d8ada166c282dcf71c21ee5a87085ab128b8d1674674e91652be33adf86a99a5bc655935e43d14b2ca1435cd6d0cd5e4698c2b924dc52c4dc8d061ad6548b194b0af5ace11a6ce89f99329655cb7b36298538ca99d3441f4469522da32a22eb2baa4c88b96b1d2528c49852ca3681a2468a56f5791891533d451cf72d42de32adf8b796ebc96d1792f6b290a3f857ce9189306312b7b3a65421437e52cb53262f6668bb6744c8e95945bcb2ada33a57cb69655e587)))))
(br 180
(br 90
(k 8 15 0x558b72da166ca811e4986f32461823cc92acad0b7152bc8d78e20832c65b9aa13f2d62a4d319233a5e4c718605b8fa5e4d304f8fa6181f51333cad15f16109f6747d2542b4388b582a56b6746b2fc0715e51327e18eb5855887186398cba9659812626cc719534c5f90a2f2b685983785bb46654c385baf269868d8f2fa2b6bc99e0922a4bf07330cad05898628e2d6c795f030c7d2b57d71434c2cca9054b1e678c32359d14b0c7b3ab7ac2479c21522f416e0de5988f14716e4db2e28ebd8655af0ad18726d9d17d16ebc8b357cc917118613f6745997a047aa6c78beabe10ea3992698ce8bc95a09b27c9f8fa0fa4a8618c18e6478bc82dc8523cbf0c30e65bcb3384eb)
(br 78
(k 8 11 0x559ee6a8cb0b736c3ac2d66a9ea6980fe69ad6055936b598e1a61166391723c6947043991e2a4b79867082b4c91b61622f67b9aa19222e16e569a630c152af8548c327c5799603eb4a4294d31c10a638569a615b2b4a6986479c2bc85846588b8b75ac638c33843acbd0c7354b304d98e2fc5d8599c21922bc384c705786d98eb5b4a2f618e70b2a2ec7d08716209b3846998e2f42a41ccd30c7384b317d07cad631ebe9a6578699b60b134cbf45ce9)
(k 8 14 0x2d65b8eb0dd3240bc98f326b29a6568619922d622e09330d5f1b15ad652c431c30cbb27c31cb5af6748758d316b2c63acb72f40fa5e4649960951a51f4c917a61814e10abc8c33d4c90c32f4d30539ee10a352a68ad3d4db1870c930ea981f4f75ac8b832c2dc7bad63eb5e6e836cc70ce8b1214a68ad34c30219e3eb3a10abc8579662f20428fac084a91ece84a84989b2156b31d1716b05697e0fa2b4cb5e48b14d05567469436af229a2b4b330ce10c71b62ec57cc796b09524c6cccb95f1c2c28dfb2a30a1f45c4ad6945ecbd30c2bc4a834cc319e31c30cbb15e3e9795f41566f44f8518b32d67098e2fa6d8bd0e12fc618578695d50af64c51ccb85fad66059d03eb4abe9c228e604cb8b7ad6de9a68b8758c316b2ec8b3a4a9)))
(br 138
(k 8 13 0x11e50c2dd7b0b758c3358165414e33a5b8d9a8613214e6693eaf85b94336d87065cc91a6a98302e09952dc31cc094214d294648b73355f1b6bc8c49711835bc54cd304f9832a57b2da1a6af8b78b7b0657d43061d5b0668ee6ad6f63c31c49abe5b9861a617645855c9b152638558bb17e126698db61c50c136af98e08f31ca90b7b4e1cc5bd6530e162c09a68b8598c70c72ac2b4db0c72a431caf176b5850819eab952c484d8598c915261cc757c468b18c3adea185bc548931d4d30c795f28467af6619d20b72d4c3853ad604d8a96745b8c7b0e3e85b9426e85b8cd5e433c58cb7354f7)
(k 8 16 0xb71b62f62fa594bda866e82ac2ad432b42ac6aaf217961c5590a163654c2ac230630eb28bd961162b588bb0a16a32c5ac50d572257d0ad0b121431ca911abcb3a70836d8710e286528b10b70c1abe2dd9d2d4584ce98730c37e7658736210a3245fcb116328d9d5e4eb0d314e1a62842857b3741526d9ee17e31c598b595f085185534cf18ebc82d6a695b08b11ec39422cc26c50826da32b5790ad12219236cb5942ce859ac26186e9950dd0c318e0d2519422c42c431c5f94242b3a8b8638638d615a18e489660ad6748f344e115919551c6555f0e154c5ec6555f1a62be61cb71572b21fe2dc6755957d7929c60cb78638e165c56cb71a61fe60d7b0b333a3745e8c757c3856130ceb604cd)))))
(br 166
(br 108
(br 188
(k 8 14 0x57c63cb59c26687c8234f934caf97615f22e5ac234c31fe344cd5ec5b42da1ee3ebfa3e43e4f515315327461c4594ac29522ae63cdc88535a1527cb9230e16e26c67af650c26c63abe6687c87c9522dca18d31875b4344214f957cbb5d454caf8b59531af0c361d710bf5ccaf8b899e708d1075b1e136678698d698635a758d157d7b0a95d51504598a2ec5c89d0c53e408f1f4e10ba8fa214628ab93a10a2746291ee48ce97b5ac30c59cc78b3b2e5cc6319757c54c7c96723c63d6b76c314bb2a56909b142334628a51320a1314284708da1c24cba206d1f4284c51c24e812457cf52141a4c51692a64e8cd2a427413adf8d4875b7eaf82755f384142afb2e1921867099aa985299ec284287d18d3141662fc4d0b30a12dc7d15b3565a4c28c295f54cc30348590a2b48afaa66293a16d28caf8cf049b0e57d53744f90628c69ea4c8a534581)
(br 104
(k 7 11 0x52c52ca1aea4545eda514b1430469125b99a7c830d7b296126234a90a317223429429cdb52c28ca93d4176488d594b1764c83994b06d8e62dda5234f962411a5d4bb99a3065d8c48d2b06a59bd0529ea15f62c3167a91e50cb387ab2246852c8d3158d5646bc528d7b9a644b68548e685badad58b6946c58a98dd0b72946687d674634634f931581)
(br 181
(k 7 13 0x1a918131e61cbdb3a5b40fa2a67a8da09d644cb8c533ab4b5a0afb1a15f6446296d35ec08ee33a6948d2a60bb314c886293a2a5693e445c56cb7187604694c0b222be694ba972c2830c8d0499ba26c5f8c32a432e5b8c319a5381dca92d25985b8604c338475c46b4a322bd9421533fc2bcf72942ec63da50b3b4ac68cd2e571)
(br 139
(k 8 14 0x14a0b718ac0b5a5a430c28652926b88811752d254c294930b9996c09520b96345d428585624284a5ae22e2548ce8628a335235657d9d1ed5b430d532a42a46d1d118ac28cb96d0509465bae2c08488b699d2a4b8ad27a8c48324c7b12ab8cbaf60cf6256318913a1972a5b51b15b46c5a95d418ac48b896ec68bab222f634aad8bb05b99ec6ab20ad866b0a57cc8ba619ec5ba2356d7868cd4ba665c5ed9115730ec58c5ada30ed7bda0d5b9a618518afaa6c293a18a0fae88a167581047b2e21465c9108f23430c9d5a4f9)
(k 8 19 0x3e4c78c7ae2ab98328654c0de2fd8f58c55d6916d30a6755f067ac64dca997b033d632d24dd8f2a6b88674c789b98ac0ab633a6bcc29752da33ec498105db12604b89f22dab49530cf66d5768c2e6c1862926306169314675895cc3e4d32da6d8b703e58b2dcc1abe0ff314126c0abea98758db50c23c2be5296d32e5484789107d11a549762ce455ad03e5d33063fcc7ab6614314c5aca316b6851aae58c3522bec2ab62becbaa6c083685089d3e4274d7b0ac885b4a90a959c59cb69910a9274f95a462cb38b395327c284668a92fc152b1854ace7f823d8f50d7130c316c08a993e0a56042a4c916715b2dac08c48bf2a58f30c31ebb85487cb02af96e152152356c2953604c69fe06d6044e8851766359126587)))))
(br 102
(k 8 14 0x244c33e43155705b8d329c8509f32c508116b996e6a8c58e0b023826745ed71061b1e36cb5b1a644302bd8a3584f90c0952d4850917186649ba16e2be19e146a3b022e6abaf261c31abc8a90b58abb1abc8c92842a4cb18f2be55c54c1b44e9920c915ca919e508cb604579860618f214254af22ae64aba1962a432c4f8a395ebc9a27085b85b8e09750b76055f0a51fea985f813e3c94a5655f16e17b2be509fe53af215927c5b8d09712a464aba1c20308a728462b02548bd8af99657438454ca918a32d8107959461cafaaebc818aad94255d5904b93e3fc7730ceb)
(br 174
(br 122
(k 7 13 0xb716916e638c48b916718e5e4b48bb93e548a1a7e6d809f27e3684f9791f4c72a4e105cc9fad2649d60b95a451c302a3a7e28e4fcb72a4d30d30ff1a6c48d485cb1235234d690d35e4a902a6bc9891a95a4c92a4eb57c30234262d691870c91c2685970d31c2b88758d3605a915f0af98e708579a636d792a485)
(k 8 17 0xb9857857ae62fcd51521aa2a4cf1470c911a6785092a1965b8c517e30c2d25c8624d49725e47d1422ae284c51a9165624950e296b26464864942c089f8648b198324c65abe2d657857cc317954d57274c703156931c9103165e47d55c15f5e4a10d4b164ab021426244a84eb02c298e54815eb98b72aed78549631975cccf09315e214bf3dc1725b89f8bf06a4a96055f1732be5b9260a957ccb0c90b912ad48910b90b9214b759462cbcaae16e28ebb95e699c21322dc548549b62be179184b486997b16ec090a3140b9abe6596e2fc5ccaf1422beab84d8b718b3124a85098ac093a19628cb48abaf22eeb98d185095f61457c7d12a14262b025499217718b2fd471a928e152b48508851812d2549921c16045ccc3af2386b496eaf83249d06493ab48b99812a53f384eb))
(br 138
(k 8 17 0x6584f84f97960413ebcaf612ab28c0ab262431457c2857b2c615aba9692a40e62dd810c524c9530cc90628c7996bc863d870c0942af986179264bf15319655c2beab98d33a59426468b02172b4af20c954d87064b021dc54c2b6508c5916af926618b4861aaeb598e172187604991815e418f24d6530c33ec086a5813124a8cb344d3063ad62d258c24d5730c2e259c95302314bc9a2579c21720a3152d48629d659c9310a32cdb0e131e1d66243ac5baf2354990db29c63c578d55acf7)
(k 8 16 0x619723dc2862f2cb9762da639810c9172c48bc85b91e1f46a45b9a230cd33d4286678cb1a62f6b88c098e0bf45c7f8c5b02c385c4612a6b58c48c5b02689ba1433742f2a999275830cc70c75e41c2b59ee16e6d8314c33ac302698c30c50a734c619b62bc5d9f20b9214658112cba2e18e5385d419f5e49329c730a75ecd309f15f34cc30d332cf516b3dc34c32e5bb161f22dc5ad9d18a5385d91630251c638694d365cb38bb45cdd0ce9a9173694d30f531c2aebc831d5f3d431c932ce1665798617e459c218a674153384c099632462af231631417ea995f5e461d6730ceb2a569)))))
(br 172
(br 161
(k 8 16 0x2ea02cccf28c528b71768b8a7052cb333c5286799d18268b4a1a2ba8284cf09b5d5791866c8ba957026c9533c2ae52c5599e14a5eb1a0a336c599b219e364c305cd1511552c52cd933caf1a68b85ecabb4a1b2ba98d5e424434d7316527e6082f65cccf19b2bcc118634c5daaeae9d21a618218d57cd30bb36d5d0b70d12cc4f8689761752f25b9a609b2ecc3364f50b896e183304b29572e6ae82bc698c5147304c1aba364991712ba53869b460d1aea57d8330ceb)
(br 155
(k 8 13 0x3e4b58d51ee3ac31a3ad5d16f0eb574db0a315d3ac6399a18e30c34461ade2ca5bcc69930d12de33abc96b0af2deb18c3694f90e0af2759b25b8ab8eb117117604689821863026747318163445d4b19d19d30c4f99a6c84e8eb1ea3dc0c724d171aa344344db1d660836d6b18d3028b8ad8bb2de618d13658906d8e963436d811793ac1d66693a17917e6d857a2e13615b1ccbf15e61831d8127c36c61ade6c86086d9ee13a748eb575a53143042ae6099e0b35e463422d6f1811ea1bc73136618619766c82c62c67a92615b2dcc33643a55d31c5cc16e6caf275816e7596616f3acc33355f)
(br 159
(k 7 14 0x18d2dc6d836d892f631aaf87fb466c97519a0d36340fa5b8c69b66c86a86a8635692dc638699a2608498638b304289d2ea6358b0992bcd32dcd906398d34cdb3d4136638db0d934c264b33a56b0c0b0618e3146055f3a460ccd1a235455c2d6304e9594d30d318255cc08b73125b4db04f8b72da57cc7057cc12dc2dd4734c2dc649833ac34cdb3d55d)
(k 8 14 0x36c5b43d4d32bec68ce96d18d2dac497509334caf9b23341661667c832cb2aee67cb78f931412665abe1962cc314a313a699b218e30255cc10c703b89333c6384f95e6098a19e09b3058134c2bc699b20c1604598d957ce945c306bf8748ab982678c587a86d8e9614b9aee2ae6057f3142aeb998b18d5fcd306398230260ce957c55c34cf55b55d0eb1161a63a42ae3e5c56946059d0d318f26c615b95d4d90578b497b2ae2fac09a6748699b6060afe55c2dd7b34c6d9ea0bd34c3925e9963a464857c69844da95fcf50d355cc1069982e18bd9772bec085399a75aba0cf304314af8cf16e2be5b4bf36462c43855893604604af1c315e0fa2144883e8c524d811d26c9a618134cb69b68b8714ceb4a06d3d41673025dda50a56659d047b4ab69b2608cd1795d45ed5d34547))))
(br 176
(br 155
(k 6 12 0x33c6ccdb022e24d1533caf16a574c08db3846043445a8cd2ba708a58f71d6d9a8e0578b518f334ae9c23743042bc5db1e7498631e3362d5891635ec24c384c36cc33661861b66af99e2ca2ba334e136d57)
(br 161
(k 8 12 0x1861926682ca55c5e8cf335753e458cb78cc96a0935e4cc866424c952d4b933c0b317322d7933c61822d79186344af33419a2e230cb51b6ababa70815729d75186668b51c31a223c63caf09b15e30c2bcd133409b33d57574e134c19e70c528d32bc2bc67983173574bb95f2ec1b6c682551533c2ceb98c5aaeae8aeb0e22a5748b1570d68bb63d8d2ba61855cbb594c13a461c2bc224bd30cbc861982332ba861cc91831832a660ae62a6ababa18634c4286995e15e648bd2d42be27d7904795f5e4648bc89b27d570b9b32b28bd334eb)
(k 8 13 0x3156d16d374314ae8314c1375890c157c04fabe638ae99e4d836c274af98e8b8c0983574c53a43a4af8dd34c32c11e63a2e18e6886897d11760caf0ab8af2ca5c96a19e1b633c698c195e8b8cb5a4615810b533466ca98c3b06ae9c2023caf2d4c2ad233a33a5a8c0b2a32a604d10c095ec2a2a3325e4664b5179604cd0cd16a34c18ac08ab9a65784e8cd32d5d0499ba0c098215e5ad152ea749a62f2604699d618f3167596e05e59d2d4c2ad23022bc6056b1a22d4345574540cf22d81334e16cc2d215d3dcc51d68a8629822d23059d0d30cead233aab95d384b515d0f96658b5b4304678b31961d213a55ce111519ab28cb17a698538315795a4eb1991571c232d690cd5d4b557d47)))
(br 159
(k 8 13 0xdb2be312c198e5cc09b60c898a316663b023062dcaf0c4aca2e60b762d8124c51caf0db28eab9a61921362ca604ff2be638bf143060ca962c6f0c1a2631417ac1952639b61652142bc5ad812acaf8c9a8e699d20c91130b35ac6045a55f0b5952b8b165b8d48c098532e5fd6916916a498b496ea39a61222be5ac5a4b731c254af9710b751cd33540b735460c9d5a45a4c19520e22157136cf519b0e918234e5e8cd5c4336166d58e19713d444d812dc336699ab24cb9abe18e1922f4628c124c1bc2a49f037952638bf0cd29cdb60c5c4b28b28a70c92bd83183192c08c198d5ccff0c915b34cc198151ceb)
(br 155
(k 7 14 0xab5dc5fcdb1651d20e95cd7133ca3835e04ab125499e5fcc70c9334e10bda8e7b8bb9d613a19e548be98a0cf65c709b619e315472be74b0219a177604eb16a1ee3027595ebc8604b899e0cf5c57308f17d33cc31953021866bcc59a36256b065cc73a419a618c7384758b8ae6af830d8b5e557)
(br 161
(k 8 13 0x2ae3623165f55730e7080ab33cbb17d34ce95cc5cc214d5abe594eb0b78648b757cd30d330c688429b62de57ceb1aa7a875845cd318632e62c34ce157c6d8eb55c2d42d455b2e0c508b3524a98233657c913a457ceb5946341d6618324634b7304d357c32430ceb60c31ab79b61827f9eac48748558609d22be75aca0ab30ee6ae6c8819e69ae60ff17a67857ccf5ccc10b996a708654e955c31acb96f2ae6d82be699521766d8618b91a6609ea0618db34c709521a65e8698ff3045e4cd3ad71)
(br 165
(k 8 15 0xcf3140cf32c21cc48c117a3f8c718955ca918915727c624a7314db02bc9d6a45f46a5c52a43545dccf0d532c648db0d55f45f4af9831835cc21581715691a90b68910852a4cf15eb4b420b33542ac4a90a38a2bc42b02cc97115f2ee1c139a5b4a917f2be4eb021815dcaf0479a6ab855ccf0c957d65624e107f9760a9624152c49920c90c957d69354314ff31c15e6a9960ab6245d9a22d22d2d48b9865cab07f326a3afe57cc915317f24c624ab17f2bd7d34c0e11a6b4afe5c4274698ff6245fc5fc7110a2feba8c391e549b67a8698305651760cf62cd35a42a4304af8608c918e7faca18e594594cf285891710cf5946995e2be33c5d8db0c917f5f4d32e2ab8609711762fa69ae604597d58ccf0a91b65d87082a4cf2cc2755f0a992632e57d7d6ec65d6331c3045f4599522be2bc9d34c26c6981567098e2fa57cd3274c9604e9)
(k 8 13 0x1a61a6bd8508990d32ea7a96a0c93d4eb0699ea0cf2d4ab2bc2a4b297b15f2ca759961a119a699c32be316beaae0af9d6649790b773c6d8274d88af8af265cf3843046985f8c11932fa699367486acd33062f265c65c64ce15fd9b2fabb81af5fcd33d4132d884caf2708146649a65e4e968d8106c4c9059992608bd0c12be5b84295e698f70b690a1832145e47d3245a8648648b79a636cb33046c4648c1314eb02be699827a9aa1822bc304ab8af03eaca649a615f3241264a9a615e62b020609927597a748598cb16a2542d4c90b53142cc2bc4e9920c99a6b29723145f9d20a90af27442b0255dc504a9a632cd538569))))))))))
(br 138
(br 164
(br 117
(br 169
(k 7 12 0x1af27c5b4bf0bc9335fcb79871fc312c38c482fcc363d630bd1ba65d950b511e30c36c61966336bc9715b4a9061aea60425d69099b2ad78c7899afea382e6c0afecb85c59561c36c61843adab79a618f0bab1e13edfb0ecaa860bc93ec0866ac62c618f775811815346059d61c2d45c4c35b418e4584586d99a5386998616d364648ab99a5a8b499935661d656555f)
(k 8 14 0x15b2de6bcb709f0cd0bf58c58cb703796ebd9591a62c6266aca866186acad96330c698254c350d6563c186c78b7861b1e30eb1aca2ca50d8302dd7963d5936c334638d30cd16536c4994e30633abd9812c65b82c4b7195594b68ca86acb75942dcb12d4594db1ab28624c6058327c33a898458b71421b6669662daa194ec386486395a1922b59d0e51b23245ed595343656d0a709f2b2192b293666af21a631c3026e8c716a3025645a9921a632a6e8c9594b70a716e0bd2dd6536c1423025b8c1ab2648db27d5d15d08b1a63345eca916eca8bd8b76045fc2c59516f3756305c5613656d30d5f0a52d22d2b68a1aae1a657c5999305993ebd94329c604b69322fe2be899a90698c1abe5ed9566c57d5917b2bec0821470d590b7136c09922d45e8cb27cb6aba2d25bcb685a4b11ec5b42c4d366c2c4b70b316e50c9f4cd47))
(br 137
(k 8 15 0x2de1fc47956698bf01fcd48cd5bc5948f2ad6b18f16d2fd530cbaba624bc8aeada5ec26c11a568c495233e5ec9b1f45ec34d6f29c136bd942b585e54d2ba5b4d133c1691bf5ec50ad62f62f650aba1226fc244cd1425399e1265dabe15230e1bcb30b311e4c854af205859f1f44c9692cc63ad6132244674dfabe3122f4659522be244cd29cdb01a657ad654caf8db27418e36ca90ab1b632a60467ad62caac8c7986698698b557cad0d32ca15e30c638d35ac5acdb0d351c354af8d35655d3a418e498b68599322da539b619326c53854ada6785e56d234748cd3640fac497b0c78a997b5343656b2a4564b59366186186191664d6d033eb5a8e2d666cc496d2b2b78b586895ec79562de619a60598a114e6a8ac8c930661cbd936364b08d116234cc357cf1)
(k 8 15 0x16d1890469431436a58f14ab6aa630e17e33d6353431eb18c9024d8758db315d2da4d84d96d65433cb12c2af8678d12f211659807d33ca922c22c9b0bf936d4829a6795250833c8b142afac634d6b0751162ba5484ba865ec5741425d9baaf9d216b33c648e91ba3522956d16ec0851c51cb75b435426e67ac62dd6b0b71572d62ae6885398eb69b62e63541aacea8e27e33a50d472ac342539b605d4a954db9342528b28b2b0e10ecd95f2dc30eb59330b72d64cc51cab30e3b9622d651c678b590e36c690b72d6116678db58ce50588588db57c2be34cb15ace5604cd16b14355c63891027d7b1af26ca186a86c96d2ba4dabe618468a6891354364af1920a111a57cc32ba5e99e13a2b45e9a6788e50c30c3326698698cf0ab15f254c3574e902b4f115f19ea696d30c6d8e529431e29d7917b5ac2cc2ac9b19513653867a862da1564d8a15e41e4b70c74cce50871330a7266b58f2698d933559)))
(br 172
(br 159
(k 7 11 0x13323431e2f533354b2851abaa385c9651c25b8ae8126708c899b4ccb760cc702ad812e42dcd91671d2b287099a31e3846c9652bc3a45b8558559aa1aa2ccb70ab1a6b29c263ad633657cab8d916d1c229c31c5399ab582ca1a670b1a2cab6ad64c8e18c0b1a31c595130c7044d8131c9338450d57574db)
(br 163
(k 8 15 0x6985c9ca2bc57cbe9430bd314569d614a2a67885c9ca16e568d55b42ac7598133450c16534cb9074aca578bd196b48748d370c5957b050cb936c678cb15e1961ca5f8af3855718b33612ab29d62fe5ec59c5ddaf0e966cc583059b615c107593e6155f0e12be5ed916055d0899812f4354c08e92bc5345e9b217213e5b4e1191394395850e12da1c2c0ace658cd9770c5b025b56f0a9b722dcb697e3025dc9f1af0708c52bd9b16d2fc66c9f55c2fc384af1773142eecd96e16e59c9f09f2eea182fdb32e2b6b1e75a6614318b34d650d354c54c4f9e20cf574604d33a416534ce92bc16656c4a8cd59432c26ccf54c2bc9f38517)
(br 161
(br 93
(k 6 10 0x2ac63caf15f0af45c22d7933c33c2f4d90a163cc30cf0ccafa2b45f4c692a61827d5f04aabe61aba748ae89f04b93e619b60cd63c63cab88b33c29a6c866aaeaf9ca3065dcf7)
(k 8 15 0x22c2ad5d18236c33cd91ca19e66833433cd92cc558b73847b84f95f3ac1568b95e2be1b62ba11a334c117a29c57cc333c3366795eab8bd8708af45c9985e98617530c999d6c781368b99b33c45caf2be156c788f98f1ee384db1d6e18c633257416629ccf16e72863cb92ca6d82a660c5ba3eae8cd3dc2e469845ccf266598b71562aeae9c208b99e5745746997d254e115d3dcaf17715f15f27d793ac5743ac9530c790ab8c79ca6d84587295733455d5d33c334af85cb1e698af0d31772ac4a8ababa708ab8579c234c6d8d930c63c618c7b06266bb8508619b2af9d6478af8708bba2e0cd1d6af94e6d87596e2bc102395793dc19f1b2bb98f45c45d75059a2e63d8d18f2eebd88b88bafa2f2c6aae0d922d950af29ccf055874b82368678999d65e8608c79d63649530ca5))
(br 166
(k 8 18 0x1aa3155d1962ba69834cc319eb88bd98118130c1864f8bf4ccb585085dd81186205790b9aee30d332d615716b47cc31774cc9531c31c31d6b0a10cf2ae6698660455c30d7728d711811862ee998b9ad66986055f04a98613e5ac285815dc5ad670bf2be18667aae63aba19e57417112a99b1e60cc315d0ab31c2acd318618667aee18619e30d712bab595e70816b2f65a4c0986266c4899baa4a9c20b3142bd82c6c795730c5e57708d1aa0cf284c35ace117919b18652adab89b22ee1726d8cf0b3b061c2b9aba2ba33d6b3dc0c896d4cc4cd710a118aad986c7967069986bb95f15731e1776046055f15f5d4186af97755dc15e4316645bf2ae1a757d73574eb16706daee45d9f15d1775e46045dd735ac3855733c5ac34c9905b91e998bba2ec78c0853b220db55c704e4ae633633656b02bc8cd8a12ae12ab9aba2e634d1757ce5)
(k 8 12 0x30c748749a6d9831ce90c31d2698d962436469ada0b397a699ca0bf63c60432d8f62430a59cbd34c29463c9f5b4eb0d7ace5e4ae8b791f2ae2eec78bbacebe8c79572de31e312528e1aae5fada708594729965cc364384e51ee0e15fcc70d931a69aa60c6aa6b782ca669ca5399e2fa29c39467ce15b4db07098d13e8fabe1535fc54d572ee36c69c5cd7734c5fc3065ca3eb6863831cabae6678cd9735fc5dcaf38447d5f57434c66834ce92bc2bc0aeae65dccf2bce931433c7299f5b419e6fd7318b0cb5f4c4b3e11e33c5f4b694abb82bccf0d92cc5c4cb1a6b79c216634d5f45d4b)))))
(br 117
(br 175
(k 8 13 0x1692a4172508b0855c8f1bcd91264a86c8b6b922ce50d890cfb021b62dcd32a650ca70d918b6043643158119f316b492a33e2dab495261b0e0b915a35a628b28c3324930324b916e4c8459c229c8506d89319730d572a4204186ab863849986c08b70c32a4e10c71322a4c92846b4bb96d0a10da67429c4c98ac09b205298e2cc9317e126538334a736c594bd8932dce55e42cabc8ceb165ccb1838424da128e16e6d9722f21265c98a0b7342bc9423162e69b84f89526cc96055d)
(k 8 13 0x73d8154c56cb70a73066db0e2da36c619bf55c26567066d8157547062d810d316ebb89998660dbf2bc29c254508bf17755c324af30c36d830a718630626650d7761c9f18151d9f0708499964f816e36c8f13ec382f25b4db16e27d876049902856360c1912558115e2ee58d7104a91eb489baf2cb858d8726e1a6a992613232423c61c9f6b41b25085848f3149506c979285711872a55b30c3225b547062a8eb498909f06b11e32227ca12dc65aee2b613ec095712a5dc2e5630c892ab484f97715e548c58ad977316d58bbb825a57130c196b688f16d27d534cd8f))
(br 112
(br 192
(br 108
(k 6 10 0x1330c530c5ac6185acb96a430dad1372be172c3861a66ea86385c9865092a2d214a2fd531ad33c3aa4a9863685287d12ab882845acb32642e422ca55e4e5)
(br 100
(k 7 10 0x931a22ba4282e4855e427c628678da30caf057aba4e8578429b61b41464786196e4a8b334c2d6499531422ba0b20ca36b9a1266899d2141864d86186f0c31b4a127413a49861a3e11f322be8478b36a46d08f96e4281b4992ba11e28cc32849531c674cd)
(br 180
(k 8 12 0x31c1e4b31960cb57461b3a4e84e8fa1962c48506393a4886785796615f2ccc717e0d22bc589864a81e47d0368a331c18e8f9560c2578bb89f1bf3165b8579863c92a15e16b31c1e4af16e124b12142cc2dc930c32bc28c47cab1a491344069344af0d131c4e84e87957436c6182accf1861565acc71a49531434424c344a3024d6b344c71f42bc3e93a08f98610a47cd11af5756115f31ec5863d1f09d6b428e57cb35759125457c11e4a91f22c16e4a9a272831c7d3162bc72ada0c708b2bd5d314b9)
(br 188
(k 7 12 0x428a504e84e8b5b5a4c86b5b3284c70c5142578da16e1a615f1f4c72e433caf90a0da214a105babe4e8ab95eae85b8930a50932642e42dc99214c70b704990a23cb934c294af3442ac5f84c96e04d21418e4593a10ab69721a2264a50cf18e274a13945ac13e528f2274cd)
(k 8 16 0x2fd5d01f4936fc24cb591611624c9515d2dc5741f44e8459864a9426384a84a96e6983d85f916264e50a118a4cc3224aad6578658ad88fad613ebb85cccba3ea998e2a6126638a312a394ae9ee0519531f4d11ca0e547d6d18b0932dc9534c5746acaeac2578574b318a4e865cb313f19e3e8a115e0fa2848504e95e628274498850cf142b598e0cf62c5ac8f16669851d5d2bc950a50851a619f34cbb8fe3dc35e62c9328c7d15e6888f8b58d11342549d394b96a418e18e4e91f25428c9995d1a26996d09d194254e509531436c519330d99a131c184d33443165baba3e8638e52940fe6884992a0fe5b8a99a115d36c7a4ae9c12a6be88f96e6383e84994a2dc9115322c36c67d7d31e5183142447d3444a95d3dc1b46593a16e2ac31cb317716e698db0c3a3e659ca4c85b8bb9325f45dd8f2bd89)))))
(br 177
(k 7 11 0x1330cf5acd90c372462c9996b2ba2a6c3b522a6352bb8c30c39866cac219e152618729720468955c4b59864ccd964423e5f8af0b961c18ca9050c67d6736c61b0e4c85485bb0e6885795316e99857d65575890cf1962bc6d8c396e187254578579526185b822c2ccaf63cc34cc2dc6bc2ae65c6f22c6b55f33c364db04595e2dcc35ad69)
(br 187
(k 8 14 0x2bdb133e61cc68324c3ae2ae85cd3330e5ac5855d724c8833c6597b34433c33ccb1b6ab856d571ad16e6c8af30c27c578b74cc674ababac48ce86d88f986d786d8cf5cc55c30d1f15763d330b999edb8b586d8e78a16bc6bd7d0c357d576c46bcbe9331af26661b561a655c5ccdb13330d9f0a98c30c32a66393e1866d8b761c2ac364db1a632c5ccb295e2fa32c5f55733d4b0cf18a15e4e8ea8abb1265d7d19d2ca5b8678cb36c2dd5f575790d3034cb933c5ccab16e1725783e99619662aba2ae2d6678c515763c31d6519619f34c54a3e2bcc309f0cb2bc17d2acaf186698be98e15e32c34d1f2dd3306782fa4a89a12a6286790ace95e15e30c51c479a6c782e65199e15e61aae13e16e698254d3122558c347c1f42bc8907d27ccb34569)
(br 137
(k 6 10 0x618ae86c57b2babc8bc86c4b9574bdb120c357d695942d23345097e2d215d24ccf09936cb598e19e69ae613363cbd831c9f59ccb04f99236c30c4f9962a637e4f8db31d57)
(k 8 14 0x3645acc319d2a42d6cf854aba61da9061c991b2594b595d6a461ac20d9266ec85cd5d266d48c364452c5f4b39716c4d1867af60c355c57aba4cd890b9abe0c752cc3a3e1b2b28594a363c17e18e31a66abe618db55c18633d575ad7906956b63c61cb584998eaf8c7824cab95e28cd118f1a65c56b157574cf0c49a25ac2dd6536c18e61d1f09536447c2dcd95ac5f5570d2b1e2faab95e61ad23523441b6355871a330eab8be9862a631ebe8b74cd890998cf9a2c48728852e44cca96442666c4b5987186548998a998930e5482fd7b16b61cc30b72d6529b2b8859cc3a9619719ea5b620d599d36cafa96cf8678619c963c0a96458f2fc65d4b30e0cd30d5f55c392c78cf5ed790c7aa618eaf8a3869b1e9998706c88d2a42c5ad30c59cc395f31e5cc5f4c796755cd15a56d)))))
(k 8 13 0x1523448b1815acae8a10508d16043455708b08b2be678bf181284d930c31e619961a232e31ea18c530cb395e17932cde85092204f8d22bc0c7b124f8fa6595212622cc53442bc31e5795630cd344c63c89828656deb15333d8f2d61ad3655f30c32c17955c679520a9345690c7ad255dc11795c4c35f431e65aceb68c086041b6c0a3e32cb95b42dc3542dccb5b45b4a51562ee6d85ec54ada1a4cf5e40d52dcb90b70b92be2fd170b75ac57d5d36c67ac62c22be0db604d32e42ae6d8cb19ec48498b39965485f85c9812d6af8cb056b026a4cf093266b6ad231e57c2646743f8bf29cdb0bf2ac2da548cd14a67af2899ca2a62e6b585b89f34405bb025cad60f255c14e6d952bc8d15b46bc36d5d19e2d62a4d119a1aa3340b763cb936d8758cf7)))))
(br 164
(br 174
(br 177
(br 175
(br 195
(k 7 12 0xcb98e5983ac9b0c72cc394a11aa5b83951f2fc0d51ca2859d1a15e45996e6587f97610f1d6658385c916517ae39bb31c31cbf1760e10e16547298e3fcd524c0e12a50f0a08ddaca5e9d62ca354cd1a72ec504285651aa639b60669366ed8332e183334dd0d3b4233acb850b065e424c549d26386eade0459d2638dd2ec18e2d4e947cc3)
(br 206
(k 7 15 0x1661b65f8bb16533c3067296e488312548b73fc16e669ca1663025fcb599728417969cb32741265b8a160c624a9384c70cd0db0c714136d972a469cb30cab4e2ca7296e1c2bfa1e18e2d60bd39448a261aa6699e1666bcff5ec33c31d6b2262ca6487099a5a85d854870ca119a274549c26384d9e22f25fc384334dd65d0f1a10c760c78af61d23067096a618c48d7b2a165395832fe1975fc5fd8330ceb)
(k 8 13 0x2823ac282598b53843847498619e19a1267098e19a618bb16a6a86b58911f654624e49a91c96b41d22cc6db922a59565c6906e976274384c716a2fe34ed0a8232a19565dbb2fe18ed38b55942dc5d8bd0d0b4e1ba384374db18ecb9521c24e8cb9d61c369c226cbb626a4dd97f2f67287096b2d5891fc614b296f11f5fc1d36c4d6875b765b8384a116e0e12ddaf694ccb062ca176cab4e3321c270d890e1312c29a907491f6258104d9763ac6190f0e931c1aa6396636230ce496a12243c638b547d9565c95)))
(k 8 16 0xb2865d6538430eb29860639c2ce98762461c21ec3b12a680e1504db1895657f0e11866bd6f0549b647d870a0b5e17e2b2d7ade65c30d1f2dd8306a9ee2b2728d79972de70857843ce51522d459b2e2f62f643da533465cbdb5e26e0a965c65d7f0a969d0f1666bc2bc5489b96663865c931665a9c2678d796f1ea16e6685f8cd0b731c18e70d892a4599c26d861c26c54b3a788db1ba18717e4d8684c72a4e91872de5b8312cba1e34ab797f16f61c5fcc1833c655c935a87b2e2fec385aadece84ccceafe5bc60d971ad61daf384c35ac69ccb831ccbb4e5642ed655fc534684385411412dc385652f6d3b0e1892a430ccd1872dc1c2668c396eb2b060b35fce19a70c1b865ed8706397b2dc70b5e0c761c1c25ed872cd975acff0a928618e3746a97f3d43346a8c33c450c654a93a428c33c5f96a09361c65412acb9462ccff1792d660cb99a733c5acb299d0bf60c599795fcc738517))
(br 172
(br 114
(k 8 13 0xa10a121c2849b2fc13a284ab31c13a4d84d9425b833d7b17b2fe638872cc33a4686794734c51c5fd6b0d55b4ab2be1a617ea395f0b30d329cdb0b333c68c6396ee3819eb59836746fc70d7f2f62fec19561aaaf936668c98ab0c9a8e60ccb1830b31652f50f16b0bf68c5daae6d855d6b31c336b798328e57ccf04dabe2cc5bc955ed130b706396e2be6d94233416d51d9b09b16ec197a758d185b8ceade5b42fce1286c185d87089b1666396f5ac3ad731c9156bd85f868cbf5ed470b99d619b3ac63b860c73557b57c24c384a32e614770cb35fcff)
(br 120
(k 7 11 0x6248d3442f66786797e3447585ed4734c9505e9d615e1767f9a233428c50d7b33c32c47d9519e6abbe1793446a8b69362de3365ad3334c60d4309b19e28e578688cb3fd7b2ac60c5582f2bdb46b798617a16f2f26891a31216d354668eb60c9b16f0eb60d5f15f50c5acbc95f34d9d)
(k 8 17 0x1a63dcbd0a115f2866d8b797f6746984d9922be16e25434d9d13664b0275857cc72f60ab50c4d99215e699d22ae31cbd8124772fe18e0c75f5c11c15fc7932a7a9aa057996156674c197f31c4904d889996558c30e92545acbfb3a3087582bce91661566593e15e27d9d19d2be618c1b12c09c20c93ac64cb7868afe1572664d8af5acc09c21a62866d819e509aa1aa619c21aa2ae709431a6186afb3a186758a61431a630cf5143674346a195f3ac690b585fd6b14760c4cd6f6745acd5384384b58d15ec214d306894643cdb17b2862d651cd33d4ab3342ec558af0bb30c698618558c49d22d6ce8675892da57c3a5732f6d08b31733125ecaf97f28426eb597f5941569f85babe2be13abf942c198e0b357c678b5a66594a38bd9895bcd30b58a3afe5bc26d8317f2de61b3a30a306cea9a669c214250c26ca196d09b674cd15f28e69830ca119d33428495384274e93ac91)))
(br 137
(br 163
(k 7 11 0x3ac2bccb0b533c4db2e0cf19d65d5b34666c3543a4cf5ac1aad2ade698c98c28e097eb58d08d1afab78758b560c64d7919b604e11cf32a16a5acd4873d83605af0b5070b025e48566c26d9757c68c30233abcabe5bd9b15f65c0d53359d60d6d)
(br 175
(k 7 13 0x19b3062f67f834c394cf66c2ed836843846687a9a65b8ca98716f6bc2fc6d8709d61d6658c316e19632a618b72d58332e3781fe5ad9b61c67467474b2a32a75b061bf6a57b0ce9977157907093e13217e2dce166ccbb024286a4c39796fc5adaf0d78eb1d2ca8bd867866af6c08eb6746756d60c32c384c198619a3acb70b59ca67b2e4d8cb8cdaf26141c233c7fb36c0867afa61d4b)
(k 8 17 0x2ca9f9d60a129a5953f384b72de02dcbeaf69b96f3842facd9d26785bc9faca0e95bc5348516531d9730e0e13025b53f60cdb0ad874ae6a082f587187335650bd5bcff0f11ca1a933ca10ab0c72dc674cf0cd18933ca138431cdb0c70c736c0fa384a933ce9063b7e07098e2b665cd32ac36cbf0cb965384b71d337e1c2cb986878bd8ca84d8e16742f4549d21ca5998e7fb0e01bc3595624ce1152638bd15e0a09c26396e1e23a423c509c2618708db1ca5f8638e50c72ca5ece10a90ce952334284b5384384b3063952384e965ccf4dc32e6184ccc36bc0a936cbf6fd5702ace11d25eccf0e519a6d82d4e130cc4866ccf06696606f2cc618b533ce10c49526db520e12ac3a4cf31230c10a5859b1aa34a619896a4d35bd6b)))
(br 182
(k 8 15 0x47c156d29aa38261830da5674342ceb3632669c66d7f23e23ecb9872cc30cb58d584d8eb17f1a165cc36748f84c8d316abc8e485a98666c6a87884d8c338430ceb6741aa7f96b61cb370c67436d8732aa18e483adab50d730638c316a668eb0cd0b72d475b3ac1abe1662d62dc66c2cc758b76ac684c319d65c2dd7970c6accd98750c2458357c1d65b8c32d65e457d832d5890c1ad60db17f312af8b730ed586dade1b6cb850cb733ac182cd33306b59c20c497f30ed5abe30ec19d6132078b3a6885b8cf1bd2ece51ba548c399d354ff5041e2458f51ba06e99e7f9521a632c2f4c1943374eb0a18599ca7f97934434cb502f4e53fc578b516e6a84c8cd95f3064f8cd91a0b59a330670d7f674c2a820af1365a8699226a9c234a102ba8cdac2342384d519b0d29c2354384578eb1bacdba233660da10eb6b59d0d50ce90e33abc8b315ecd8999c36b46933547)
(br 192
(br 112
(k 8 13 0x55d730c35ec1d6b998736d9b1fe13a2fe61818ebf9fe30d9b0c356c31c186c3ab6c48d68c3986d0ad60c32fc534ff0a11895ad3f60c1c126cc71572bc30ec48578ff27455cd35f466a2e1572f6668d79d61a6156152274d32bc334ff0bf13e584eb66d47039583126508c183ad8318327c830cb24ca90c39d630e398a109513eb996e17e14b356684a9624d30d10c71d62f63ad892a43fc4d93a10e3acb497b0ff31ce507b0c72f63ad9d13e669660b31ab32e50824dab274c71a632e33ca90c735633a6799a1d60e1b3a508cd0831425498e11e18e5099d2758330d5f)
(k 7 13 0x22e51c30c375895ac1866eabe31230630d5f36c5ac5fcc304a986af94734c28e27c51d97186548534a91b63a46e8a69ca5ed891893062f66e96e12616ec48312d38d3b3631cbd96632dc30f11d2374c30e498e18e3a5ad5cd5f3fc66cc1866c30e4fb56e18d0827cc76ad731c330c5cd9709b0c909b3349f0c35ec61ccb60d5f032cd30cb65cbdb3618357c9f51ceb))
(br 202
(br 127
(k 8 13 0x61afe6255b28632ebe85fd4103557d45d975cc0b74fc335435cc66c674d2a7e27eb9b065fd65066b06306be868859b2ebfa8e066ceb70c2cc324599651aa67b2e33650cd151d7b065dc32e6ad97b0b299d56cb9b06c3815e6a899b121aa32e61d892cc6193633461c31cbd8bda66cd8c3b12548bd84198e30e594e50cd30c12a2cce535431cf52dc2dc1666697e1562a45fccb9651aa5998e1aa1666695e70ad62d61a1312342c2ad618730d7d065ccd2cd7f70c28e0f630dab0c3685c35ec674394d78eb30e1ca2759d2dc14e2a59d19d61ccd09530ebeb061833ac30d7d50c3ac6386e8e97242442cc60daf31cbd8639653ac955cd5f)
(k 8 13 0x6b42bcd55ac2dc5fccb17f34d4717d16b5d4bf98330c3066a8c357c30643c99ad6c4865c32ed7986b58c3aca1b6a39830c31b61896bcd357c8f04384295e26d7f22e17f2bc36c5ba7eb586d85b9a631d5f15f05a8f113a13254abec38385335fcc32cc19a2a55f0c35946bd4714715f3546196534c30cdb50c0b761d832fe056cce9434fcb760cbfaca2fa0e92fad5b86356bd831c9313e126599ab09535ad7ae61975f461dab2e6a1811e30c9333a5b8618498c931c31cce96edf8e484a9d2be8ce99a19d1d2ecb0ec1abe30634a50c66d5f6bc34ad7b2633a57c749a51932cc27c64cb33857f183057992335c3336bd834c674749bacd8cdb065959751ceb))
(k 8 14 0x13309b30c6bc374a38cbadebe854afe0c75ad870355c965cbf98757c66d7b0af98635e99b123e85acb7b1216b6242a57f17f0bf97eb58b5ade70a661223ad5f15f1a528e99af623d9d0375332a42de5ace52dcbd95f1868f8af8e499b0e4afec393f04dafea38336e48c357d7b70c57c3551f3121aa7a8e19e237e70ad60a916e0bf5fce15ac3c42fce55ed3319717f38431d8507098e5497b0708d531c75abe2d6535875ccb305cceb5f465cbaade62433c65d655ed43)))))))
(br 186
(br 105
(br 122
(k 8 14 0x61c689470db156b58688a72dc1f2ab861d331bd5bd5316a2a6b2868d6f2a61ad2fa6e56f30c1f2cab2e31e65d655ac67ccba8e2a615e4fcb7ad60ab54c21d6b4cc2f43e4b29532acb52cdc115318765c54d6f19551c2dea3866aa6998a996a0de2cc2ac61a6651c2accb8a9a8e36c4cc3729999a6191e32e5b8578b75bd6b6bc0ca90e5aaa61335ec63d872de54cc316f19567c2bcd151d430b593a54cb284e96a15a17f655536f41532ac618b728e5aada1b216e54a9a1522ca21eca89996f54cab1b90a9324ac9862ca6d8548852dc2bd4733579)
(br 137
(k 7 14 0x5bc29a09d5656f30c558b763c55c5956f36c5bc0feb788f0c4a1e379ca15a2fc346b794e6d8394ab63c5bc7890e08f3c42d57930c63cb70ad14e2d45f45e8b55bc16526c478b32f4d91892a4394cd33c13a16a5695615a618b297d33ce95ac5ac5adb92c216a16e4e8cd16b2f4f9066ad6b289989b19f2de19a67ad62d4d50cf50547)
(k 8 14 0x488b52f22a67885b8ce87caf2b58b5aa62ae69c3e56b29a6d8674bc9f22ac6cc5586588f16a50c8766d473341e2a396b08f1e26195e29a14b2bcbd0c333a4e815a5799224428e32caf2f64e85bcc32f4f11ca026d47355332d62661aa594594a75ac2ca87aa6558b596e16526c5944494e6791705ac8929c689b61e25bc8f98666ab22ca18629c1592258f5bcdb093064ade438538998a724c6dafe2fe5bcc3019a9990e65b1e1865bd6518f2da08f5b4932d55319317929c504b706dafe29c668b76541264485898133e65cb79962dd3309327e1623356d1952dcb551ceb)))
(br 161
(k 8 17 0x61d4d0cf54c21c0a73e54d67cdb0b9a2e36d63018763d6d3065d96f3645a8a68c3b1e2cab199a12e74819ea0b1e5345bc334504d597943d8f2f616f63d87306b69e26182f2bd8f73c466c654a711f33e6d9330cf45c67c7b953344cd1571e211f136ab9b22f61e26685d89b1e26cb1e1e274986ac8cf8db0d10af0d5b0e58d4d2b216ab296f30d8f0cf96f30c55823cc32ec1b6cf93e2bd83087986306c396f54ca3858cc330651c186b6b0e5bcb71471b62dea99ee7a830ea69861ba2da6da8227c36d650ac9862b2d78d9ae613e5346db0ec18c18e1b1e16a5044fb5e5bd4709f18330c30d57087986b783249f186c3aa67585183f99f2de33e37ab79a272865ccf99b31ede9e22960feb99b20bc95615668a8e2f2c7af60b19832f66e8b2b2e6687a95231e3a6c19973c4b79862b2186518d9165282729b62c6186c18cb9836bc30d7b1b35cc30d6f3acff)
(br 91
(br 182
(k 7 15 0x1975ac9f843c3dc878dd1b6c7ac61861d7364f91aa19a6d8f70f93956b0c1a7e10f36472b1eacb3a27e63c8fa8e1a7372ac99b5bc282cb8c4ade38666cb7a8e3f8354f71ea28e47cdd18f0ff4fca39ca2b2b795638234a34ace8899aa2cd6b2f25bd87)
(br 189
(k 6 11 0xb2863ad67a85acf530c32ac19473ac59432a728a909b3641ca5999a374334c35acff0b2a6e3068f868861aca19a1ea598c35ad8f58c147694853261d672863d7935e1d69f91f33559)
(br 203
(k 7 12 0x10f31e594a395b27e19a2ca5bc20c99ad6728a687aad6654ad85eaca6c830d5b0a95ac28d6f15b2d6594cd374ff060cb9b2ab29d629a3ad810a9093364518a696b2e6728b293716b6bccd16b43c16f16b43cf9364c318f2de18687866b5e244529b6061b1eb29833ac594166b8ad62cabc9eab1819ab295b28e19eb59b227e51ceb13f21e3acdb16b1665e4758db31d13)
(k 8 17 0x5bc2d6b88b586eb02c39630b5b0e69cc9ab62c62c68fade6c87a8b196b374759521fe16f6a56b16b60431d592c67284e94d11f2c62c629cdb16518f16b266e085999eac8c789983e9b2acb2a0f9365813dc19e28cf916547cdd099ab20f27c9ca6681b258ca53345a8529ba2b658c9d30c147334c39b2275130b5858ca10a15bcc33645accd0d959456c63d592de594c38c399b1a73540fa509875956b14d504e53fc1526d861c9f9632b66399a08f166b794716561cad8b595b2b24e866af26c8c19692c651cdd3d46cc6745656f2ca5cd8f0c0ade5e4c798766c58cd78acade32a2d4a0a7ec1866cb8b0656d473ada5))))
(br 77
(br 182
(k 7 11 0x2aec796b30e0d916b335331ab54cb30b30b3365470f719ac187f9173061e219a6e8d90d539460ccf5ac55c3957f306a98374eb18f1662fcd91533943ac7c99a0d9504d551d9d0c399a05299e66867b267886795331e51c7f9ca0b132ca38cd3ac1862d5c315343ca58618ff29652987365790d91411ca1cab58a59b2678a38cf2a66a8728d50bd364ff16b30d1f)
(k 8 15 0x29a6182d56359455b1e17e22656464c6186956336666959594cf06aab230cab5ac2f21aa99ab23d5470428e50e525cd50acb4a365651862d630cf13fc5047f88999e1fe3646798628e55cb1af654ca9061d530f15ad13067cbd9fe78b521cac08adab2196324eb03e9aa7a8a9867ad6061d53364ff056cc3364f51d64eb5a0cf3643a48f8adab22b27898615318f33ce50c78d530cc1865aa678863cc318f33ce944c31cb282a57d3a452cd514b3642f6b58b59162d6508b5afa2b6ac836465b0ea99e27f863c63c7fb0ea996515356cc19d60a96bc6a9ea5e81ea56456491354f10c79861527a87aaa62a67f9b21921927f9d605f9aa2a6639fe2f2679caa683a45096b3fcb18eb0284cb604c337589))
(br 84
(br 182
(k 7 12 0xe51d1312504d91b60ff32c638db19e598a095364c6186e55329a668cd866db95ac51c60d7f0ff5bc4cc4cd6963d530f71ba1ba759930c79d66da82ce8c9829acd94b36c196cd865aa67299a32614d66ccd30e75af208766c22c334e51873646d82ad6b2826e9fe19e3746695e30d1f)
(k 8 15 0x7a94d2c63fc2f26545e4eb51c1ca599131eab58b595730d9b0c399f5aca98a996b60416b33c6a4d93fc6d82d63e9fe7485ace506394264ce944c31e6bcb7aa62a6749d62d654c4cc75b02be97a17a0bd54c23d6b6bc5989d2f27a8578c78a98e935e8b9410db5acff0b1a82759ba1ba1172b636d9f3d461c6bda90bcb0e47d5b3fc31eab95b44c47d6353589074ad63342b463ceb5345f434e6388b962a6867a8ee88ca8ca96b3d41b6ca8c317b2e2b485ad695f4ff1690cf32ab5a26cd87f97d067c63b7a7f863a263d43fcdd5ac55cb1a9ac482e650ad6654344748cf0e90dd142ef9fe0de9fe509b6b182f46d8cf3a51350597))
(k 6 10 0x51c2cccf0ff2b25ac3fccf674564655472d61d6e0823cb1153344599fe728b79471172a65acb3141195282a39591975ad9d3642a636cff1ba0a73fcd947c32668833ca51fe72852cbb18e6c8b15e45041b27aaa65acb5))))))
(br 180
(br 166
(br 120
(k 7 11 0x3065ec30e5f4bd9fe30e58cc3063d6b34cbda26de833c568b1065af2758c357c31e3e830cc92b465c6accb9bf57d9d0649d65895222615f5ecc334d810d10b332c5eccf18731e57cc30c315a8786a8d10c330e58afa1521fe30cad162bcada0cb9b234cc30ad35427c1b4c31d50c36f48d054996429a22fa2b42ccd31d537a5f41f5812a46cc2d654854936c099f5e432c6990a648758bd96d0b357ccb2c4f5)
(br 84
(br 192
(k 8 15 0xeb13330661c51cafaf27087a89985b8a38c75ac678fa28e15edf9a204d8fa3289d5e4e11133944cc57cdfaf27596230657c26668cd998705babedf8afb06382b58fa0931b4ad0b30fa47c9d38431e65cc18dead61a17555f1f45683655f0da599ea6182d66189f1627a872a260a38fa47c17e8f986b585cd6b0b3186675bf3442d66199f61c2dc638ab9869986fd470c338a22cceabe21e38adfad6bc9c233e19f51cafaf275b3623e34619ecbaae126af82c5b361c3947ab1e1ee3ac6999216b68cc38d18d99bf5e58f1c108b5e5970c78db2fa5ac7d6a466ccb95f16b61d9d38553)
(k 8 14 0x1873d4b68ff14330c3fc0b699ea98bb3fc2c5133941ba589ea05ba8227ceb2da3367a9b22da44c0b318ea98fa0fa58ad619754cb589f37e66d330d98c7ada2becfaf25c42c6b8b0e05bae2dab06a09c20f536419ecb8552262544e8ad384c372417928230d5f2d66fd970b5af2cf81a27097d32eb683855f35e51ccfa26cd9731631c2282356a99bf3fc66d6d61c1a23756d15f3fc2f2de8bcada1623457d3d42ccc396d089b7abc8bc8bca1e5ac55d8737ece8998c31a2be9c2c7bb6063d6d36472a821831a91ab306b68c1b2eaf8c1ad6a09c21a21832d670a2626675b362c63ac3ad830c188d3856d30da5))
(k 8 14 0x18316d235a50708eb09b2c2c09924287c9221860a30732cce10698e12ccf50c33ac3e47095ec092a0db13e30c27c5b9aa15f67c8d1795b4f51af3fcbb0c19763fc898eb1c21d60b35ac639c235218e709fe0b7141186d4b0616e30d7b58da50d08c905b992619d61fe186759ba1921b25b8588b731c5e46c8cb22c3242a65589b13e638cb18f2dc674cb9872cd330b70c70932b48f0ad27c31cb30d918e8f8b598f2bcc3385812745045b579056adad28d486d8ff5b4bb069a26226688b16041625e4970bc94ec09d61622b4112ce89511f18310a6056b28256b4a162bc84a85697d604d1384e5)))
(br 182
(br 169
(k 8 14 0x32c34cb10b31a630cbd0ff0c32f4cf18f28632e64c429665e4d51130cb3fc619793442f4675bd05eb66368850bd354d90be9b91b92fade83d46d714ad1950eb2b5b117d0bcb7a30c688e163d9d1950cab666e59d0a0b3a6545e55763c60cc998f17944c5e4f5714852a41fe65d4105e9d6998599a237a15a75af233a152bc8bcb2a898568d51a232e35579056afa1a2c78688d55e59d384e509319e1f26c85f59b2e660ca383557933acb8ceb1e08f7059305990e15661ade70863cb3078b1ece8708c7b3a2cd6f19731e31e38abeadebca260d32b42ad6f3d46acbc98311e27c21cab97e0e121d6f3acb5)
(br 160
(k 8 14 0xcb27e7585494b17617a4286947b97ab09b20a393f21ceb0bb30cdd071423c4d90e63c851791b4674bc844cbf21cad07d0c1bda569c5694a93841d617aa38ff186658658c333c21451c6197a6c8a38d31fe30cad1432f218f30d9d15e19d6a4569fe689e208524417957ccb18f30e6a4ff0a1b52619e26a8c38c7b7a30a654d28d10ad2c41a231e56b8a549c21c2b0842810e549c2568911622865e9d630e16f51cab354e5035261b1e33c24cd13c41765b8cf0f12de619b23945fcd99ad32a2e657c57d4b30e28eb7b363262dc5e4d560c17e428558b35bd8f18f0c799e428a395a15a5b9527086b57f1b333ac785fd4731e356499791ab2dcb7abe2f2c1823cb7abe60cc33acb5)
(k 8 16 0x19d0e116133acd86996f3e4b51e21c26a8a199d1ab075b062ec385ab50c3065aa3e0b563d9d654384788d89521a4c314302cc7fafe63dab32ed98cbac660c34260db32867a85486930d170e50b50e135430ce49f2ca99b0bb1aa162354f16b587031c619c21c27c96a1c27281c23e46196e5a9b20e56840b5382cdb8a674e12a438a2d4549c216a758f12c40b72fa7c96a3c42d4e50e52b422c5a8f51e2589aabcabe1e20e126644cbf1a6728659333ac5f4b5050cd119e2fa699e20812d4ce9b2d682f5b11b21b96c4a91ca1d61a27897914323e5e5df21444c75875962385610728fe1ca5595a1960d32ace10d31665e5131d65a83ac6c8d35e41b1795a52cc704bc9a93c4a1b660bc90e2de898bc8d117a2fcff3943fcd90688bf384b505aa66604d2856af275b3acd8be8b705b90a99995068a86788568b15e46c8788558733845796a6a8674708d11ead1870a2e1b21b26a8ad113395793e547)))
(br 178
(k 7 11 0x89b7a654195694eb1953fcbd1631a53fc7a9ba05eabe5d82b4c9b2a758c98c9867a96296ceac65f4e10b5b7a6a43a45ac5ad6f32670874b2a5683a4708c9b2a56833ce12359d44c0c92dc30ce11a6568b795f2d6be9ea5a86541932359544c2965bcb51932de326694ad5ace167415a899950b758c758d2856ade70b7a0b595a709a95f4e5)
(br 190
(br 137
(k 7 12 0x3845e4b10b30fa6884cd470cf18eb58a39a630e162b5abe5682b474b7a033d6f54dab0559a6399c20af8fad28b5b261ca5db2a1923842b4d33d4b50c786a8ad2ac619a61aa1aa1b4b11a2195126658c32d41eab58698b1654ad57cf1051cb11473546186a9b6698b596e0fa23c5acb32f218e6a8a396a2de619c20d55bd5305b9a629c1b66b4d35ac34c709861e234a2ed9516a1e22ed873540f56ccd51db6557957c2d434d5f0ab18e36d6b3a49d)
(br 127
(k 7 12 0x2fce10cb2f4648999ba0c095a648cb19d374708e927418754cbd97f2a40e965cbd8419c254ad61662a432a54aa630d5f31c2be6a8e92ec4cc20c99ad616b3843a57b286df815259ad650c6042cd6b3859b04499e13a17e569c22f553070ade52cca8ca92e2ecd539419633c674d12a41866885899e2f215a274c3153344cb0b88c926c589aaaf85eda950cf1)
(k 8 15 0x3a46755304d9862cc658e90abb3627ca98afad616647cc331c9d1a51d20b734c9d1f438a6383e95236834c6193a10e2746d2c418636cd304daa65ac47cc32a4ad0b59532b4e5034ca38e1275330b357c33aaf9863265ec1e22f4a70dd0bd69414ecb8658e16fcad8bcb0650c9d30d5f33630e6bc3064eabe17972460cd5abec7863dc965d536546fc35e4799754c54c23cc30a765c58abe5a9d60b117a34c57c1f4d3286078abed78af166ca83c8b15e49d3542c47085996b19b6bca90d33c451c5a85a854b4ad78a9a1e34a1c234cb563c35e5786997963c2bd4316b43c9d06393e75431c5893a3b65aabe0b157c57cd32f278b2a1362be31cb50c334c57c8ba8611e50c708d30c7162599792745ac50d9b14327c66d792a59f2b4f5)))
(br 110
(k 5 9 0x2a6538afa821970cb57d1f11f5ec116bd9d27f8c089d30c7a84e8a08c347c31ca08a93a4e1)
(br 206
(k 8 13 0x788789d6408c095a141364910b58ca95a489ca0408913ad9509144cb50e91333fcc08cbac630c2a6488758e91ca3c5951951e2c095a548a082a651b9e66cb196a3943565a85a8de489c20c99d23945e42b6afb1e196a9861ad678b2a0d351ca98dead616aaf922296364488cd9411865486a9ca7083c4c3061b2eaf8c795f22e5ace158c24430c5eccf1967886e4910d2728549c27f91a0916b4192a38afaa635eb5b0215f3c4324eb30c57c8b98f2d6b183557b0b76b4ff1172d632e51ca338434c3fd7b0648ff3c55f03555f1a6789860f11a457cc93ac1e2348c91fe30ca91530c0aa651ddb0c32a4e16542be694eb35215b2a61793c55f654d4a2618f0a954ca396b76c2a5a51b352ce15049d)
(k 8 13 0x36217b6c4ff0713ac54c73ccbb2a50471465c54cd31c53848f195226a08698e15c5af18f0b7b7231d6b0e15c465d530dc8c75ac65d5307596ab88488a59c230d4174c654a0af25986d8d316b18654c2fd4116a70a3e5682f45aa8e1b651c384eb1fea086198117b3fc30c5a9c2b59d20eb1aa4e87a85db2acb816a7a95a1e21a444c749226045acc30b30f95e4f5274d30ff0619e2568d29d61b62c234cf11b22f26a8c09d24e82cc9d0d95e42b4b53d55f047c491cc1663028fac219669447d9319f5bc30d812b42de599aa1662d4639d24e8398598e927491385ad)))))))
(br 120
(br 166
(br 192
(k 8 12 0x648528cd33c588bb0a73ac30eb08b132c6182cccb19e36432ece9a2334bcada17e32c57ce79920ff79444c32cff54cd10cb2c457cc784e9622f2689861fe58c54dcf16267856cc32a63945c463d89153324529b215e23cbc9a20a530ccf68ca90186ac99e2be5899a0b333c4f99230e19ebc8a132c146152659861ec6ac30d5f19e4f83255f54cd906794e7293615245c2146189d21c624618c7aa6498c49531865582ad1315e30cb10b133c2ac64855a2e192618cf334d3)
(k 8 13 0x5c4c28bd866abebc989066a8e17b3fd870d54fc15f26ccd55d6d1891792f63d4b59620b161c2c57b5b40f55e55f2d619a5ed6d26c5b43fcb599ab0b3e1a36241ea3357165cce861d9d5b43248b8cb986c287f95f16d30a624c36d43946696d33c61c30ccd60d63030d7158cbe82848799e1872c66c8518b5af6679fe2c67594a2c215f186c2ac65f433c8b8ff5c4cd06999a57c30c55ad61865287f96b58d1306a8d119633c8b17b0469b2879863362862a4529862866aafa0ce94368c4d9020ff234529ab32e51db90c316b22e4d86a98718730d4306194a382b5859a8e46ae266ada16d2e6ab97d30658c3fc4ccc3143186266599a235e33d6b5ec22e345632f61a2c1b12acb4a2e60bca2633c7fad61af0cf5e5bf0d15f4cdab219e336b584cd8f30cbcada15b2f2acb12bd83fd6d0c790f5b456d7b30ca996b61c33a286b88ad9736258f16d1fec38618cf5ec18f30c5accf5b59758dbd))
(br 182
(br 222
(k 7 13 0x19323ea98ff11f5aca3b622862dec79810ff47c63d790cf5ac850c799758c2965994345cbc97d0b30ff5bcc799754c4ccb7ab23267056b05e9b234c58ccf47d8903fd7934419aa99d6179344c30b8aa62faa38bcad66995a0b19fea08b799b56450419eb7ab2c78cb8d119730c6d4d31972f6678a09c5372e48234c319abcad611f19ecb8e88871b95e57f14b0871fecdade32621eb196f63c5fd7154d9d)
(br 216
(k 8 17 0x1a951c5ecc31713722ae5ed473341ca548bd88d334234b10d52b4ff0b13a25c451d7f3066a4664d68498ff5c43fc6aa825ad8711f3020bfb66bc9713022f2b599a2de47d89061a8647c66b062d6c3b961d634d3f0c39fe4fc1febc96f17965d5f13f5aca39160ab5ac5accf126c98da18630e4f8cf1aa4fc47c33c658a91b26946a8fa1fe7286a8eb1865acb56a430cb58cf43c19e408b10b13366e56b0234ff5fcc1aa60ff32e60c812d6b88b8859962a399a2d62d66789364c8906aad6152394669fe2d4166a98669fe57c335830cd51de50cd1a65687b8b523d85)
(br 210
(k 8 13 0x2f613e5aca0b5213e5ac67a1e2f234469afa1a234cc30ac90ac9830e704c323e23e4f95af686789f05eba261840ab209f1965acbd032c931f4b58812d541069a7e17ab18b595966c5049f21419eb595f1861fee885e4cd14a3455913f19358d412343fc34cc310f19aaf8698cd186b595ace8af96b1592d636ab8b362c614a2d45eadea08ce8bda8661ac20e21a62ae5ec9b0af1c4ad0f52045ac890bd9660b5a665ed9d26c186bda865e48b0b797d30cb5030cb53646157b0c328644b5222ec9840853ad60815ac5ad592be2985e5596744ccbd89988f9b95ed6b1d151cab09f15a14e2c8568f22d630c5acd910210267936b88b88b590251c89334d5)
(k 8 15 0x32c5a8cf1b92b2618b586d19d286688678cb2c452865d8717d45c31eb7997286a9867ad65a8548a516272b1217d2f2a99d12b2668654b322e19ab58b79861472cc51d4334428edc9892d5610b119530e598b5a3e2be54d9d2143ac5f86889f32c54c729620cd22e589a61a62acc32b445c26cff18623eb582cd6b2b22d62d55f13317b64d7d17d5e59d06c8b11b419658a66336bd8698c324433c5acc328e5a8a631e2665ed6b22e16aa9850ccd51cab35445c5acf70b1bea1a252b3a066b3e8b8c32665acb30d91a633d1f0b15e581))))
(br 190
(k 8 13 0xd31330ca936ab9aa2d6c484d8af830d5f65433c2fd95186b5af631230ca195f5bcff16133e0c357cb0b2a7582f4c328e1615ed5f0ca96b5ec57d5726d130b98a1b1e66d570cb2864cc4ccc30cf68c2b474b2abd833cd3312b7ab22f609b57c6986999f2be6a8b5b127a8b58afade3342f6648b16a45ac30d5f654ff032ebcabe5ec57d5b0c35ac9b06aa8e69a262862661d22b4c31a2bd86a8c334c4cc30ca5142c4ab2cc8a994b1535bc1ea69ad61130cf3fd6b5ec50cb7863cc35ec56cbdb12acb7a2a645c5bc3ad5b2a4b5819e5491f54d9706789b5ad7b0bd8cb13e6884d99a0da27466986186344b599e196152619d6af85e8539d61622d655a261a217a478e930c162b099a2d61c4f50c311f54cad34d81)
(k 8 15 0x16322611a18615730c5acbd9fe1868991a18645d636249b05ecbf1867f8649d60a11b2618b317b1862d4cf23416a6a8b318628446996af830c30c728539b27f8898ff32c8d2a4274898c334c0eb57c3126c98618157ccb1a60bb19630d5f1a66a93ad68bd864abe2be6a8bd87a995186af9960c344c30ceb0b33d4d32b4186a99710c319eb59411631635ac2c6a98618cf5adbd15915945c56461ad63d5a56240e930c2b26196333c30c7f9aab58aca8ebd8bd82f64d9aa584c30c316a758694c09866780d26559d6c430d8132d5f0ac8afa26a096b22e30cd32f41feca8cf0678c335430c9b5642b26aa8e1761762d4cf03fca733c5a96616a13e539d615919527d7916a6586495916f166b0986af8bd81566a94ea395f2a633c6191734ccd))))
(br 114
(br 204
(br 182
(k 8 15 0x19a6a82ccd5264b58a99622be2c650d9514368c50d3315f1972cd6b0b50e14cc60460457d63166709a50bf2ed6b053ad666a3ed9819f5ad9b19b57ca98bdacad9af21812deb085b8b596f3fc5ad7d0b72faa396214357d8915f2de5ad651c910e10e5997954c7f15928616ab285993354c13363ccb85f5335fcb30b36056b14717d54cb2af25582b49309316f2dc7f9aa66c57cc78b723e3fc58ca5af2b286d95f6241b68f9651891c1594b35ad871470db28ed398f072dd161c2957957c4cd5917d30e187594b117b162dc9590bdaca6aad632e2fabf95f37a133224a58b7ab2c9aa630e14a3757d1870b75adbd6259d)
(k 8 16 0xe105a9c25acacac61812c6b586985a96b13270aa616b3855f28217b4cca0ab25685859b0a1354675590cbad61a65395954ccd15328231257cbd9fe2d6b18cd37461cbd82ad7b18e5e48b15929c16e1410c2249c20b323e50c3924461cb5912568e9312056ad65e46d0459c2334852c402499e32ce158c2ed5919a46b7a19a5ac38416f5ace12b458b7a0e15e41c2879a518361d6b58c4dda92b2ce8b1865d411635acff375651530a9b0e16267c57cb593218957cb5953344e16040cb15724ce1344354c48b7aa699ab21962c431c354b295332c604cf26c26d7b0cd0d551c2deb598f2be5882d4790cd2242d4b133c354569b6698558b7a8e10e31d6b08757c32c5f8a998e4982d56b089344bc99e1322b4db385131870eb56cac8bc8c495361d5f18759415f5bd9f5ac32a53844ccf17eb5857c5b34461d8f5ec3846a8d118e2ed333fd7d))
(br 210
(br 127
(k 8 15 0x60cbda9a302be82259d5ac2c65ed4d61c2fab78b0a8e19e2dc6386057d2da2a4669662de6dad62d62f6bc99557c2deb58dd2be2c657d4d6247b1610c1ac65ed891590cd5e4335330a929c2ec99614ca8bd859ad62d69994b16b61d6d2341875f55f17b0c73842845399ab585bd7d2f6ac8bdb2a0a718e11a5d8a63a2c3ada18e2d630eb6a6631e1b238585312b18398b690a17e2d65994322c5649b5ed4d3545343662dec39632cc52d1f2865e56d5041662ad7b0bb3642844d98e2be15a2857b30e30ea5af21421126682857b184334bc9870cd3a2564ad1e45bc654b6b0e52cd929c5fcc38a150565)
(br 117
(k 6 10 0x1890cd17eb298f04aab261d6f16d50417a58c654bc96eb28c38b732ac485bcc18a6ac65ba82af80e132a5b49961d650995e40b34fd6d16d306b1a826d85f9652f232a2c24fd6d50547)
(br 137
(k 8 15 0x15f1a6354b50cb2f45bc6596616a4cc5bd793025f87b05f8c39890b36545b452d7d5e452d6557ccb24c1815bcd35ac32c6a96517e21e2ca5f56f5ac604c72ac5ec29454af214a19d5ec559653345b41652f4569362cd7b1523e8668a958c2cc2fa87956b7ad603e91ab28b08ad38424c2a56b28eb68a503856f5acaf94b5f4b504ab025ec6746aada2f6a682965ed9d5b48d344cf16d0bb2fa1b2b2b0e31c3645e86794a2a421e5e95611e568cd17e2ca63ad61122faab83656f0a12f2ab9960d95bd6529cdb)
(br 112
(k 8 15 0x7cabe60ca387cafa14d1362b45f4993e56b0698c75ac2654d6245ac33ebd864d7f505c913f2f6d989fb2a0a0ad65599b4cc57c5bd412d62ccd991e0c1b6630259ad668c6cc31d3f1525bd411b34cd1f0b2b8260c16649abe0ad504364b336d870b2b4657c294568a90f96056b1a22d610ecda66ce8e29650b5355795b451c60d6d16d326624bd98513f594b7ad60b35b5950c1adaa086699d0d55b456af23441f23454d1325f5815640a5534c717e35e65cc191f2de0f9306a69411835958f06cb0647c3f8c49652da63abe5b84588d19d594c48b51a26546bd4116d5e4cf0624b6a9a2b5411895e45349936d63)
(k 7 12 0x16e2fabc8f215a14e285855ac234d108d179266439870a919628e36c892f6d98568999122d6c38999566a8af9790ab0ab30e4d9575acf95b45bcbd8564d9af617b1e41b35ad7b6c4a75b45b4bdaf2b28e4836c5b8e251db1161564688a96546cc5acf96040b7535832ca16e3455f13318e0f2b284596533d6b16536d63)))))
(br 192
(br 182
(k 7 10 0x60cce8478b1a3e2ccc1abe1a736234ece9c50f96855f0bd99e26428ea6b3ecdaf217d28e534af8afb0ece8588e2aa619aa6af268866d9d19d0f93365985ecb35f5470f9312c18244b71c254cc387fb12342cda3e1f2382684ceb3611366dc55e56b)
(br 166
(k 8 14 0x17333c364cf96631c1f270870962af8589475ec14aaf99b16e3e42be7596219754ccd8598674cbb6663d5357c13ace8ad2c4e15e457c7f8a9863ad62a67f8b7385870dd07f9af166c48b10e154cc71760569c27c870b1217917931d5f23ea99962f21b330e59abe54cd30b10e11a6598b7176b5932153153162af9d6136b58b597b0db0db5e4284bc8bd96267abe89830eafaa67f94e0cf44c2a45ccb71632e6599136242acb5889867b3e3d85991f0b1a3e5499d624e115f0993fc5282adc32ae708cd54c1a422c2151308f23e2f834d9f1cce12c62941eccd2c4d1)
(k 7 10 0xa3833d7b5ac5ad9b0bc8d9b3acdabe19d0e1335790cd65d53089ba234c15abc96b1ec2b4489f22f2ac94e08fabe638b7061dcd54c3fd6b2f4990e10e118e2a66dabe0bd57c5b8db3ac2a6639fe19754c3fcca8c399d3ad5f2b25382c55f14a11e2a6ce83999f47c54cb33842c4a9859b127f9a226e1365998310e35e2fc87859af6898d98678db3859f17b0e131236670d7b2ccff5ad7d)))
(k 8 14 0x5ecafb0a3062c6af821eb185ed9d55ccf1872ac30eb196eb58b1836643aae539b617f2f2ab97b51d6d0b5ac60b75ac5ad6361d651890b1aa657d850b18c796ec98cd1835bd6518316f1b6af86d99754c4fccba8eb69d61732bec497b0cd5e45bcb186aaf617b5aca98b9a9ac48374ceb5265466abec282d6ca99a30e11666ac615f58cbb2deb285acbb18334e282bf9730d52c27258758c2d657cb99769f8c399b1aabd8bc8c196561c2ecd15bd6d3fc654d9866aa637ebd8deb121a6a384899519aaf857d870cd58c2d661dbd2beb787f8b5ade64d7b59461cc48c38b187cb0eaf8b5af6ce8a999b28e2c65bd5f15f61cc9af22de5ac58cc396f57c5bd5328e59ada2d62c6b68c2aae37abc85b457ccd33d7b53513))))
(br 108
(br 210
(br 166
(k 8 14 0x30c27c67a8e2d65ed5717b0abb924cd9d63c3acc7b0631e2d6af9fe17b306688c18c1b1e11f30d575ac5ac186b597b63cc1a66ac84695f2d6584d482d699b3a36660d1f0c19d6a18ff5b58702cc579c230e758ff0b5b0e1baaf986e98d0870a8e60c7fb5e0af8f67086196e1864fa3e18732ead8618c1b0eaf86195f5ec57d736ac0af2dc4dab2334186c18ab9b613ea39c21b631e619d63fca30a91c21c25082d63e9c26185aca11665644d87095e3fc9514a67b021fe32c6d826d871fe5b88b95e2ec61c60c505af23e3a6d39973fc6d91731e518c386598711f31c5f9fe04da3e9995f15f50447d8760c35e11a7b96eb59170b70b723c638669662fcdb75c10a7f8cd1521662bc9b14a1522fcaf98619a7b82e2cba8231ec18578284379365b8a90a130c5f8b35ace133d63)
(br 182
(br 206
(k 8 16 0x27c2a4c30b509b204ac8c333407b18627c752d450430c9b06796a598fa1861f4893844cca08bf1665e86682f4cd1f42dc618e116b16e668b594726cb53e4186b29ba16e30c758599c228e186b28b2b0e2e2b599a1712dcdd0669f256451cac96b224225411025eac22b2504505ab28e5aca502a4497445ec2b25786599a19e5ec9b124f91ee1172fc618a9030e4797e2496a7091a2262ec3854b17a22414726c2be5b93e5a85c444d472d6564f923426c810c319e27c234a7224cd3542f23fd6505f96a17ecd9c21366a8b58529c2ac80fa548b70c716e4d8bf3842dcff50460caf9712b217f58d413ac85)
(k 8 14 0x16b16b64c60c6b4b2b0e2d6c9b6218f5c5c517128e2824289915f15f6c45956b61c4ccb79aa2c60f931e2f4cf8c797f335a15ac30cc39595bc10abd9812dea3bca598356ca965336b9813eab96f5858f1650d151d7b16f19f52cafb060b7986a08d5abe60d8718f30e57c30cb30bb29cd550c5ac385410b518733455c4d9860bf2342f45a9365787c8cd30e539aa1862be1aab599ad8858c6187caf6b58af96f50464d9515f1955ad875851f066cf56cc4d8c98b73847585d8b715e2fc29c4db0e16f30e1022dccd07d30cf909316e51cb58b3384b535438430e5b8cf15e29ccd1c42342d4d504d91a7cb620fa1343e430c5ad931b45ab621b36c48d0a59f26a86ccf49933558726579))
(br 178
(k 7 14 0x618b78f75647f8284af17e2c65a9c20afac6cb84d8b7ad6ac867859ad633ab18af97b3a4a58b5ade89858cbb30c5ec5ec9b2862dcff2f43a4cab5a2e230ebc810a234508ff5ed1308d11e112214a30c3285632962d65bd59674226146b182cc23c26d6b58ce1051ac67c8922f2acb3a2862b2ce9955842be2bc9b15929c52c9f1132c6509aa3e826d430578a7234d53d4cd0c32d61fe09b5accd0bb28633474986b18b1b2a3d4dd)
(k 8 14 0x2c66182c6529862fcff2260a130c5ac44ca92fc17e8996a708a5823ce115f3fc5e4f567cd48a5ab2070b5abf8c1ab21ad5fd5f58c57c0c35fd6b08fafe3a55f6b428d59604674ac8acb12de93a1d21813a4b198628251ceb08f37e6a45b9fe0e96042347497652d592f40b19c28bb3a1360c723e5b8ff186d8ad616a0c75c4c31871ad5c4ceb62af850ab2181226c38ac84588d3856b1632d56105a8a72f2af96b15f0b719e4dac61792357107f9c25084e8bc91a16b384a1564d5334352af88b8618ff5ad631ea33a18674899604dd))))
(br 192
(br 166
(k 8 14 0x1b630e2be7c9662be3fd891372f6142af986e98c487f18618330c578bb2545ad876bc5ac30d5f0284e12d66189f61d1f05997957ccd8999c22f25b457c999d63fc0e6c38b6a667093e057c9932c57cdb3d44cc4ccb72f2709f20bcab63a61b425436a3ef685093a674384ad99aaf97b30dab0eb34e66cc78c39fe45c2f67a8ff2da1661f455d793847593e1c23065b9170f51c258cdb3e458c5b857a2e51c7f8f630e47cab8b8b365ec63cbda6e56cc328c5b42545095e3127f8af9862d62bcf709b95233463c9507d0a10a11f460c9530c254599f2b582fcaf9731861f4cd10abc9c26785b55711f65c12a61b1e0ce9fec49b3050b92cb8ce9a6366bcb0e1b147c615871660f5714d88d99df3a6d6af21fe1fe30e619c2ceabe17e3ac5e4ff5cd53)
(k 8 14 0x7c8e904f95f1f22be61830c509c257d530249c216e30ca11a6acb3a4e8132a99612be70b5a1596741b332e4e97b6745d0bd3a5bd0549d2069932d68af9533849d1b457c16e2e89928430d1f0a99fe30ce937457c35eab86557b5ac22e70ae217f30c8b8a71a733c274488a96555f09b04e95b30ce15645c4af89b0a515227461cb59172f2509c2a9b3a1875acbd8b598715b6555f584cd17130e059b36deb3a1711c266d9d0af8b35c44caa64281b49914a132294f50a52145e8b8852ba2ce8356c3abe0da2156b2cdc1060ccd9c2b587fb0e30e2a458ca530d1f0851972be16b7159b30e33642932bc8384cd947070a2eafb3a19d68457ce15ac67587073cb315f744e188ba96ceae2166385613356d))
(k 8 15 0x2d6bd95f584136509aa122284668e937437474b7a091163294ff0b795969c58db314b60cb5875869d7922e564e157ccd6746742dc5b19d5e45adbd05b0e14dd591ea07fb3a709590ff5ec296ceb120e16746eabeb191a0853fc618f50b78850e12d59d23461c5d8c3b260ff3756f6f40a596a46b3ad685e4ee83d49b2ccd5064b0e2f2708dd2146cd6103845bb0e52cafa262be5ec2be618b522e5ace158c5ad59674674bca8666aca2b235452d532d632a4cc55cc78a998929657d433d4b18b993f2be52cb319b2be8fb6622e16e2ed4310a2865a8b1a3e1611b4294b5b12214b31fc2966aaf20eb57c5fc45d5f2ca5ace118f56452cb5b12ce84c99b065dd12de61865cb79c26a99b57c16a166b59aad688f85dad65bc65d93624326ce8cd0669aabc8b30ff2ed6561d6d)))
(br 102
(br 192
(br 166
(br 112
(k 8 15 0x3dc678c719b0b333cb9af21fe63cb5aa6366c384d84d8ad1526788796e31c33cb30b30cf34cb118f54c2f25b9530a11566791616ec38fa18f2ac5883095327c54c7b1532f21ec47946146579a215e0af087b4e63ad628cab0c7af22cc5ad1f2dc5ec2b4ce8a3adac193e33e13ed69fe2d65f4c798754d3315306488f2d63495f2743b8c189d10f54c13e13a43992c796b09d05731d5f28455cd5864aa61522ba3e0fa13621ccb09f1dc2b48f09d13e33a614910d593a4d84588f09f1a43b95a8f8c214231c3b87b063a3e5b96202751f18458ad6578ab90f0cd9af67cbd850a1eb58878a1356be82ac3b9223461ecbc942ac8af33cc3)
(k 7 11 0x1a210a47c699222d62443255318608534c244b709f2a423cbc95f31cdb1627a8538d13dc58c698b185b8b15b4afa3e1333e49b08faa6548578cf051962274b70b757c698649523e8659426e827d5317333632e6ad5f05394a325535e413ea99470b73fd330cb17918e57c589522c656cb718331e1595e55f5ec5ecd330ceb))
(br 182
(k 7 15 0x5e48f8e8b0a2f2b582ad790db47da10e0abec181c4db54c36c75a8e166b885885acab07cba2c38619332d6b895af683e44896e2a6548a98a9afa51c61d5f1a55acdd14733633616610e6eafaa98a9922122af8598be9a12a56b06988311728c752c45f4a393330e2f26956b10f57cad17919e0a3174d115745c26d332945ac68852af22bed090a708162beaa630eaf9713ad9d07c8e157cbe83851f5ad61)
(br 190
(k 8 17 0xaf9d62f61d6af9520a15ac1162c89985fa2e50847cb317e2844d84d887374af952a982fcaf8d599e509862747c9c215f1466e86195f3ac27c4786e90e0dd174175172842a41ba5490e19e43ca313e3e88b8b79ab30c9d05089d30cb1384490b11d62e25487593608f30ca99a607d2a41b4f903296214843c7d11630c3911f11e27c6138457ca583455f2b6478e086d966b586d94215f2d670a3eec8bd8eb0e09baaf8618b736c6985ac2c4f91f443c5bc87aa623eaf98622c689c215b266344e119557c69ab2ce95a1ab2843acb594b2cc22d1f0a59c26d8f51c41ab2b6caabe1c2a997b15f2f653828c529c2688bd8dd5ad61)
(k 8 14 0x1b630c2f275aa616e1525ecaf9ba28e66cac95f0af95256457ca130c152619995ac2a62be619428b83486388b22e5093a70865d5302a59529d5f3ac54c57c54cdb30c4cd590dd5ac8b86385087b0ea518488afab20b32456b0db284284b5959274c338449674564186a98ceae2cb867ad626c5ad7b0539d611630c8f9baaf86d9a62d60a154c8f887abe0db21e8fad611624436ca13744d9867095a1d61d6af8dd2f61f2698e197b15312232aaf847c9d564c338561))))
(br 182
(k 8 15 0x3541226aad60b53555f2a622e65cbc8af98f32e18663d1f06aabebcac615f173594a3b2a2e6b5a7e2e65e46a88bb1eab8b288fad651d7b0a5b0a5e4ab97b6c5b307a8588d137410ea19952d67087a8e15e4ad09fad6594a994709fad6c7ac22de0f27b8bc8b50b52c4e116b244d52ac3621c21c26a9661fe8f8b1af2b28bc8a188d382b79970c347d5f16511f2cccb8384b33556b61c31c61ca317d30e17f54cc795f30c5ec43cbd95f2fa8f94730e55d6b16f30e67c5bd5745c15f295ad2fa0b2e8af270854cdb31e2ca6b4589535ac5f5470d1564f70be95f5e43fcacb4616357d873ad9d)
(br 178
(k 7 11 0x5e42f26a9b157c5e57b2862f61462359d16350cdd06d8d55ac619a60b716ab18bdab27b88b96b060d3f33a63c43d6f5ad5919530e2de618de97b5ac21eb789b98f2be61d7b6746f46aaf28986185ad0f2b4102324ad0ad5acb515b33a146c390a16a33a1fec3ad60cf2b4af986bd8488618c7ad6bd8ce96a6aac67085a8ad99d15f58d790c19952c65b8d293e36d8719532e19761cadac60e161d6f30ceb)
(k 8 12 0xa985e55338451ca99fe1176e4af8a9b06b18ad8b799554cb18ca9870e16755f2b43fc66cd98bdb2a58cad5ac45c384c30a70e130cad5645acbd8ceabe2bea9b6232a32aaf8b1aa614e1c2b5ab2b08564792f222e408f70813845a8b192208144c3856316b5659d05ad593842346d95f58ca13542bece81c2569a2ac833e34d132b4384ceab214354caf9593ad6f08bab254c67465430d1361c1a2ceab256cad55c56cce87f8f55acacaf61530c396aaf96b0a155d130c35646d8b58bd98e09b5e42c54355cf53557d))))
(k 1 0 0x0))))))))
(br 108
(br 182
(br 201
(br 127
(k 7 13 0x478a5b3a3148f862a8615e22c23c50caf16e418658b895e33a5dae60932dc2dc65ab6c38384831265fb1e12617214e6584d8a931c52caf1612b65b8fa05f98756ca5b820cf2d45fb3a4784c89f126132758549b617e4d98a2de2e2196c7aa656c32cd2a968f85bca715e2dd4316c2fcd28bba965bc3826aad217e66ca5aea0cdaea6754b2d2595875e4286b998b2f20cf17ec7849afe396c399767563)
(k 8 17 0x5b9433161aab288bae616ec78b78b7a2e19ec18678f763c4988b98f27cb587c9772de5b84f863c5e9667b83f8bd14a26c36cb3394b956458c13e6d8b799e45c2957716e5ac6ac6a99d2d6bc89fb1e31e19e4d8af17131c6585c9b62dd6363433c1f4db12619f23e5fd4b27e16eb7b1a598b18638b745c2c25299e2c62c6c78cb867a2ea592605c90a2654b36c166b78bba96ac867d6331eb5b4a0af5644f84d8b19525b8215ad18f15261ccf91e4985484791a166498b088527cdb5a4e10bf99e2c66d8b29875ac33d770b719e5842dd5b04799eb1b1e8985b85c4b72de1712dd8f126c185b8394b75657715b27c36c4f98f54ceb))
(br 135
(k 8 15 0x2ee5ac3c459868b4a6141265997a15b2dce50f12de2f2adb1e050ccf63c932d631ea9863cb336c5bc6e5a52e263cb758cb906d8b719d65ca90e529a58db105c84998a2d457a96c685acb70528c1867b1e54b3a34e6286aaf2b185c842952b482e427ccb60c6789352da506984589932cb719e2fd6f38415263858ca59525e4cb17e2d4628b49630af976ba84d8cb52c31eb19692a4f91e2898b18b1b1e4fcbb96f05993e2d2548b496e35a18324d752c6d28c1adeaf824d752c65bd530b79722de5b8548d596369454c4cade598548992fcdb3ac16b6958731a036952af889aa6b487c833d9d29a31eb4952b182cc911610d1634991532c6528a95bc29cbc94d2ec5d40fabaaf22f22a5691795bc5dca196f0a531ea984dab2598369752e230ec28c796b2a54d05adb9175675ad1520b5b2edcae21262e21aa598cb33c314bf63d633c4c3)
(br 124
(k 8 12 0x2c2d28b0a9633ab48628a597aba85b9b11961aa59836cc515e1665aa9605d1aa5a8915a42fc1ccb316129a1f4c51120c50f4368598b71f49914ad280fad2b625a45a59d08d0d296632c7d534a938436c33c60cbb8ceabeb497619d58c2be5d96619619633c6d976c781262dc5d2a5795d42b66a8678ceabe1b6c7ac618f1b57569417a67826ccf2bc2ea354cf2cc5d86ad4719e65a9689817e4996a2645287d05f867ac657d7529a34ac38458af8c62be8995b5a4a91612d22d2a68a685aad2af85b8af58cbb0ad98714358cb4b1e16361cadb4a2eabc8af99b0bf61cb35bcc3)
(br 91
(k 7 15 0xba95b081070ad2728d10eb2f42d2c7a66635a50af9d63fc57d8b61c33a34adb8f763c3fc2ccceb1ec395f58c2c670858d873ad7118d11f1ab18562d5f07d5d42fc3955f61c30e5fac6d28e618762c0b557d8b18b5356918f15f2b660ccb98f5a472463d695341fec382bc3ba9ac795f58da50d2abe58d752a458c1771fee28eb2c6429b11635d456cc3ac22c65eb4a14357cbbb160a761cd55bc09356caf973161534e50e558cbb)
(k 8 16 0x59ac62d69f8c6856da558d8f0c35bc1fee382cd6363cb5b0e0cf5d4c78ba8a5abe2a5f31aa2d63fc57ccf17563c1522d569234c68dd2ec1fec3947046952c7b4a1630c5234c31ee34a7597a18f69433ea593f31ec6ae2ce82b65a97563c27c1aa7896f176c798a2de56c56cb7b1e5ada504fa661fe898c7aa630c8f078865b1a2ed5f2de2de57d5302e9c2a5966e08af8b30b89722967f8af33c57cb797130c57cbb15f31ec3a8613e0af384cf14d31e61cb88bb3fc5bcc347c58c2a46dc6d1aaba8bab9252c1ca6aade3125fc3449f952166c28628cb96630c6d1aa30ab786ab1eb487a446875a9a548a5ae22961fec399d1855bc27c4c952628bb8b094b5fc5fd631c7356c383ac7bac6c78618b19666ac5858f5bde516f16363cc3a860b5952709710ff3951f69475)))))
(br 166
(br 177
(k 8 15 0x186186a18789360a93c418e30ca91422ecff16e26c7d0f12be0cf3c4a90c51892fc5d8a13fc5b92222e1febb861b1e0ff50c5499733c244b72bc50cc58b0b1a0a189b6f4c3087986c69e20af90f33cc3694a50f10db1862dca919157c3c42cc2dccb18ad295f294eb0db1fe34a678879862861e2c79360c319e36c5da8646821ecb9661b630c67a8662ca91910549e2daabe2be1cac89420c8a86316b08584f76bc54b4a5b84a850952629721b5197674b89912a4312c587cb6a31615f62cd785ddaf316c792ac88c598a5842d6f48c895219e7c8cbae2316b4b3ad28e6831c579fe36d9d52ce1)
(k 8 12 0x1975acb48b5a7e2d2a58b4a8656c2864597357c384af85d55f5ccad9421c259431e6d8549a52dd690a91696956b14b36269434a70ad2af80a9694e15a4af9860e132eb58c685baea1e22ed695cc1431b331dbf24c518bb52c5cc61abe7fb160afaea5b8a198b36c2c22a4b71b6b4862d752942a6286afaea2661894ccbb61c2dc32cb297231250c5bb7ab4862553286a59fe0f15d4d298d05accb95278ad261833a725972d6196bc94b16eb4836d4b0c1a965296b16b5a5a50628b8b3a32ec2a965ad8d38577))
(br 198
(br 110
(k 6 11 0x5bc629430508af99e32a146b196e2be5f8508c532d6f0638c52954b0639362dc5f862996c99fe16e3fc42832d9318a57ca50678b763cb19760cf3fd4b44c2dc528af90a186163294b75bceb)
(br 70
(br 177
(k 8 13 0xd98ac92a6a8d8ae236619e4a8dcae2748d1850d7332eb88b88733a589021ebfb127497309562c1976256930e5ccc7a86067b1ea198b2e6b8b6a3725c437adc8b99a216f6f4528bb395890e50db5c4e95e415e5bca18b896e2ecd50d5095385a51932be2bed29d2c885acb998a30ea18679c20bb16a33d430c48ff74cc50f932c214e163d6108517110a254e115f10a3455918f0579c2679171fe2b263c5296ec985785e8d130c659e20ff22e578db52c226ac89114a19e578ff2ed9d)
(k 8 14 0x2be2862becf9e50bb6f4ff063ceb5843ad790eb57ccbb2a34a64d770399722ec30cf1326898bf87893a694694bb95f0f92759d15b2be17657d850c29b956da563d590358c53542fc314d519d21593085326b09c2196146678bf0519c22dc69ab22b25784a8b598b2b27098616e18b30c54cdb6b4eb0b98c356c2e6ad84e986af8c5b0e2caa19feb7834d6f3263261d6b78384af90a5bd5936c64cff1132ed3f0bb9b633c65810a4999e32c5dcdb0d314e3dc284cb1760b667868af2ac97212614333d592bc2841a24984993e22c5397214a2e4b50932bc3146b4e114a658326bc973624af9767f824c6799626c2f4a314e2bc5d8d344d4b))
(br 94
(k 7 12 0x116789360c799e36d4319157cb90b9078986498db0c3294c51a53265b84489f1ee2963dd4318a22e698b70f910f09b58cf104a89d34d6f30c3123c442936186645430db0db3dcc51a60853dcb72e55906189f3c45b863cbb93f2dca989f9a634aaf90a1ad2be6d8a19ad1ad62cb70c596e9fade7582dda51a61b610a67b260e957cad9632ec116619e20b2abe34ccf52d13)
(k 8 14 0x3fc24d171b615e4c8628e127c2eeb196e2b612ab18b18afab247d6b1d21c2186b585babeb08996942947c8e0b6a14ace8ac92a36a674564956942e426c5096e254e12142bc189394b958c28423cc517e1ca5b8c5b0a7587598606f22e598af18f2d60de5798632c5dc6555b16158cc298b2dce10b70a736c5f8c33fd6f06d04f8da628ba86d30c172294c52d218aac89b6143fc951a678830a5c8db14aac858c8b97731c5185993e2bc24cd304787f2cc4f8c714212a614b936c1066d87f15e27ccb3842fe63a261c2286142709b629c5a8498498399b6c998a1365782bc3689f384cb3fd4b))))
(br 186
(br 110
(k 7 12 0x733fc62c69c61b9ab185b9d63dc18ab099615f122678b785c4b72a4eb0549d650c58d5f2942dc58c6595215248857da71972be6594a7f8b09530bb2eeaf8314bb58cc37443fc8987f83f96e1b52e2c59910a93a5890c350d6316951c186a1acade8a98a99d62be2dc2be499d617661b1e2de14ac98c79521525b9fe0ff186a19890b99761fe54b2e176af8528c35bd630c71963e4618b727595)
(k 8 12 0xa58655530db58cb094b3141b6899631a53ac61abe22630cd30b0b2a62cb196e2be18e52d132ee5842a4a9b7a0a935ae88f958c54ca195f2c63e457ca92941a6788a998b2a443dc11133e4afb2ace8c988519352c508694c52be18aa58629e2c28578c33e559043cc315ea18678c3286186af9361b633c2fc7c9865485f8b933a628d285c4851527b96f2dc50c16ed9b9a1f21a4b79861e2ce8a18a19e233a7b87b98a34c7c87b96e57ab22be2dc52834db715f1cd2dc5659d6948501fc8551ca98c1ac6c9821e529b630c5c4b715f6b56f0a709351c29cc314727cf13ac3ac678498b299e22c9b05d91652cc51a612630ca90a904d95267b2608915f244cf0d317e548c50a930cf9058ceb6945d86115f2a4b744cbd))
(br 178
(k 7 11 0x33c17e7090a3a2332ac8b8895385a5176b18898ff0e10ff2bd990af176aca960b51c25659337a1d2d2885176b48b185dd59062ab2b785b874a2609919d214b73ac5ac5d9860b7734b958da50b916f19d694eb02bd9d35474ab2b497a2c6085132488ceb7acc850dbd5a41d6728b796921450d93654dd)
(k 8 13 0x8992234a5285a4f11931793c4eb654bb8122b485a5896f4f10af94acc8a5b4a7f82d85da6e18f7545dad21e22edbd17728e64ca59696955905f8cb1362a59329629629654b4a708564a99e24fc2b21c2bb87fa26295a552c1fe2a415b30cf144c3fd9365416a8987f9aa0f2d28a5b1618b2cca938430c3994b565692741612e4b487896f316ca8b7852d135a4e137a18952cb498b0bca26b0b4a4eb5a0f157c2a4c495f5a41d6b48b4b4aac852d5907b8e9565692bc2d657d5930c2c2694eb0c35a4deb162965bd770c315f2b261da544cbd05d1321d62c2ccb2a1520a963c7fb2a275690af9614dca50c4ab631e3a5696f4dd))))))
(br 120
(br 101
(br 98
(k 7 12 0x6d1752040bd5a47d027d131fe30c22640a1eb4ada2c87f96d1861862da499d65482bac49752a4226ca96d09330c6a4ff5a4690971931a43a8614ae89d1a48b099a262bc7590231a0c319ec297522c5b55d16d2ba408f2ac83e8c48c290f5848d13a1da2da564cf2ea4584987683495659aba0fa2742343e89d574b693e1692c25747d13a5e824d0f18f19e2ba76916a687f8932a4b9)
(br 89
(k 8 13 0x19d2d22c6c49feae87f96353417f3ad531532e454cb99fe16f3fccf08b51c1fea982acff33c33c2bcff62433c5bcff18618651c67ad2458a5af217f64c64d6f5642c633c2ad6f63d0f23433c2e2b195d3fc24c5c4ff54c30c534cf2a6c787f845a26a3952b684f8b190e0cf3522a56d1b302346f33d6343c3b57708d564c30878696745c8c310e31e4fa26162172468469320fe568c293a07d116234cf2a461c29d6f10e1fcb53fc1720a95d57979c575bf0796ac6cd470b1b5ab79d6af88985e8b954c1fc2f4eb03f90e5c8af51cd3)
(k 8 15 0x7fb26568c989f08d30c6795234a4cada1a22be5682b4d1132b6ab20850c6baac2972564354ba86a97564d6d08d13a6985b44e972654c28b6aea54832654ada11aacb3a2c8bf8b98c4a9a548b995d1735355f1bd1da32652c7156914b5d487ada10f6f42a575534534c48d319557c5a487854aeab6b1e0a96f41d6afaea655735e457cc4863c9f2a45e463c5a8b115d1a261ad215654c618cf2a457ada2be11633c5e863ca9344c358c2d2af85eada0f2bc989081186549d602d5ad07f344aeadab485b4795e4274588449a2c482beb48d9ab62f2a5ada1972dab4a9a29a65d5d1972b62ed632a4ff0bd2ba15d234d115aacb3a3e822c1956348b57c2e4b554c22c5a454c7f2e4224678991025aada12615d345532a41a322d6d1525180c65e831a559a66882ed6d574b95645dc7f9472bd1f)))
(br 94
(k 8 15 0x2cccf0469a22ea5a4cf1d22ea21e19ea19162d2d4b1e2ba172de8c7ad22be4f89904d89f33c4c863cd10d127d690993550f0d52d426427ccf1aa45ada618354af07b9261ee4d867406958d9d3dc24c9f26c24c3265ad9d2ccb9ada2ee63d432bccf0b68b79695dcaeb5264cd315b2ea26656d6d2c65aca18adabe13e67846ade1462dab48488628d215f58ca1b1e12669b1a2eeb7b5219d16d33c8d13631e306baa8687986ac8468c7863cab5dcaf8c798b51cd30b92b230cc51d22ba5d42fc579a63a44c9aa8982b25bc8754c2ea43a8e30ceb)
(br 143
(k 7 14 0x8d2bc2ba5c85798a26c9f33c0c513318aae846ab23126a56d2be5d9aa05f9661664f8b49262ad5d03498a2fd8d34411a3158d2be05c8d118a2258d23569028cb495244822c448b35a45c8429525aada15f0b4b26b696aba83456934e2cc2e44d8579562e65d82e5692cc674a90ce95250cc49224485488928c17350c890518ce54850d612e4b5574cf3fc0955dc574568b312a5c95633cd3)
(k 8 15 0x50cff17704696a7fac60b3136b196d18a2d56b04598aac8a6865d6b2c64fcbbada2b229abba8614a1862d2b585a46f2d652ccf1f4a915a68874862ab20f2a19aa1a95fc30c67aee224d30b8ada2862c61525cada0429525ca9a678548d530c33c51c9f3142244f833d636f47b8bb96d2c6a68498bb2b4d114d16b0ad565bd34d8f015216aa199ec792657c5f8c50af1bd07f15e5c9a610a11a6f45b55d2bccf5645ad130b686281521a49f314584a68d9af23f95f2ec93344314214bf35458ca68352b695218d6a4c9a8657cb30ce8b3152b68c51a731a2d5430e789e67cb6b2e15d73ccfabe16a69caf8fe4999e15627c2da1a2a695d50c24c29a499125499e2fc62850cb31766a95e7f857c933ad73))))
(br 114
(br 127
(br 178
(k 7 13 0x18d2e4bc85b80772b47918d284b756474856c9f96b2dc6a8db2e5a51790ad15b2d658cb91635e4b765c5a4c68509b62d24fc5d98e2d22846a4e90c59792dc6d972b18664db16e176749795cd5f08508528c1935a4ad166678d5159166172ae8a6ad2296bc8a131c2e4215691695bcae97e708634b495d0bb95aa586a5695bc5a4b533c14e24c31e5188514d1fcab36c5b4ae96f12e598b72e543)
(br 143
(k 8 15 0x5b4e11a41c2b4834ada4987096926c1c25b4b314a5483f85ad6d16d4cc32eaf96d54c9b02f25cd8d24d4b09b14b2e56d14b126b49c20d22d2428af96d25cb331c31ca315f2d258424cc9ab60955cc5b55b2ee5ad5d2de5b826c850c752cae82444f05b26ca90e116a45864d690a70912b54b2ba1751e4b5056ce15a45a952498b482a4b55742d54b28ccf02d21fd43174709720e12b4cf05c9c21425cd5f31c2540fe539721725195212a2d254849b0e5f9b62de16a19e535695aca595b06cd4b18d2ba5a55b6249b0a59935e434ec98b52645c9690c99b654863916b682e9b316a05aabad48a15ccb4abe17356cba85b5735745acadad25bc31d5f2dcbb)
(k 8 14 0x952862de57d850b78a1abec6af21b62be5642d58d33c6eaea31a58c635772ea5e54d0755633325d55f07318b5b433d4364c4fc1f4bb2dc5346885d5632da29ab499e19e6e9521c22f2c68c6a86316b6a9618b17e708cb9663a465ca90c9b16b69430b73326346344fdab32e73c6e8bb6a55f57431c5d4a59da15f5d42a5992b256833d7537464464c2e4b71842fc7315f11a11ab1976312a5b1a2be176172ba8bf1ba548afb1a0b92866258d52d4d2843a41d2a18a197257d751756645d458ca96543b5590a1b7a385690b31d232e33d4305998e166c6abe39a254e15743542a4cf0b30ac9665b9937041c2b4b16b68c68a917215ab48725755b54d21573)))
(br 117
(br 109
(k 7 12 0xed31a53461cbf0b196f2cc54cb095914762cd328657c57c4fd69191574a905cb22322548f75b4bd07096d5fc12616e2cc7f57453abe2d21a957cc1aba316b6a7e18707f284b91ad15f4fcbd5bc28430859b0e27e3f8a514e5fae604c9663a4bd07497a508d997e0c229c498ed2de56824c5390a2ee34aaf8fe64c58d6f0e10912dc5094316f57ced2e45dc2beca9d258c58d7917716357d8b1795b4244a161d65)
(k 8 13 0x528a70d992e574b30bd183594c707093f31d7309fb1623cd31932de2da2be5bc876ac21caf96f5cc1c25f85e89334c57c2cc5090e65b1ea985f8a11771832deb998f2f428458d79061ca55bc166b1a1ebb99630e1968782f265a1ebb850a7e2ee61d6f59431e34c5997a3863562cdb317960cb199627e37e336d5aba60c574930b31da2b250ade2deadae635250cb48c3b162eabcacaaf96e02b46ccad96eca9773166989fada3756516515d56428669ad22b25a56d2f45e457cb697924c63cb78bc96d1f45bcb32dc574a115f06f5bca532d47))
(br 112
(br 101
(k 8 14 0x5ccbf96f2ccae8b7aca2ba3321e5652846ccaf876acabc82a676ade2de33caf8bc8a116ead963634b0810a568d138abcad21b12b4b498d59410e33d4b2d2724284c2b4aa68285c10cf6bc625851a2aeaee2d231e0c21e5796342b5652baac8b78468b795a3f84c89314aaf8399632a421cb199e19e2d26acdeade35631ac7b260693e4528991aae48e28d5965355a51b934a54af20db15a468b716921c21c5b9362965a4549260da6c4991a53922a4a547d6d)
(br 143
(k 7 12 0x34d6f1930db5bcc38d48f916a10a5487c95a172bcb4ab68b2b321a616a5984d94a1f25685297e0d32b4b90b31b634d770b7aee2ee42834d771ccb763428e698c70428932b40ad51c49ada5499e1520a95b4b91770c3ada598b917e569b631a5342b56d2dd6905a96924c2dc57c9b31c5f849849ad20a91ccbf04e96e5c8c736c11ea598718f33c2e42e4639262fcdb28e169254b734d8b)
(k 8 15 0x59b0a1595e48518b2a415267a9a16634c6a4b49595742c25c8d55bc0cf3545cac615f2cc6389f88f2e54b18b2d21aaacaba4982dc9b0b4a9a5c847962428c68ccaba53457450d636c4a11990c2b323e44fd5963414b3e5990b19f2c699e2861f2b69636c43165b86d48533c33cb315909362cbf0a59221a45c9b6b495ab285c82ccdb5bc08736c34c7f13f2acb913f2dc62cbc98e296574cf0c98c6a966795a15957ca58439525988b8b68c22b2ae97e49821c558b69a61a63f972316638b489d163344a68bbb1a5b434caf82e55d4fd8b2dc14d34cc696e568768ab0c695a58d790fa2da15a76b161432b49533c634a695d2da5f90a18531a53453442aba6d85498d18d52c6655d33c5646a56530a2bac68aea9a638428a9159574bf28573)))
(k 8 12 0x5dabe63c1263b43164996e5b4c705eabe5faca2de5fcbb8b786a4bb0872dc1cca11fc63abe0bb0509765a47f18eaf865c7f1ee1772d63fade5baca0851461ee43c51ade5b8bb1752d21eeb6952c79b61421763f8af8930b32bed9843c9326656cb7b1e1af284bcb065b8d998f54c60cb78b785757357cb68fe0de24c3f9526d9961da5b4175286de830b1a5e96d0bb9631695bcb72be0b35b4d332d8f0c796f5a45b4a18b69a62de5baea16d5bc70d5f575730d30598499d262cd35a434a69b1a50c5bd6d59559))))
(br 174
(br 72
(br 117
(k 7 12 0x17f17f2ee51c2dcbfb563069fada16e2c65dcb78c1a7e6db122dea186189f818c891521665bb3a6d8d59a630663abe14714717723ce1674af0af8932e45b45b8b69ba50cbd02a55f4fcc71770bd57cd30ac97e284284b713f18e599c21fe2b2708284e136cc55cc5646a4991720bd34cb70b51a92e44c8c1ad2af86755f50d65)
(k 8 15 0x23e5944c82a4214624af8afab28f98e68889847cc49fe6388f8c517aac82ccc72e4166548bd1732b2508b92ca5d857d9916d0ff674a90b3624b533ced1653546981775cc58cb92b22beb297611f30cc73b4db02cccf35e31265d7f17f634312bbb7eb58598638b75dcff16b60c5acc698356424c69a8e02cd9d2d4a68698af355690d30b731c6d93218e3155959416a15263b3a50818a2cc2cc42b32638bf15e4c82cd9934c2ee60d9d0b515e1a25ac3e8674a6a2658ca13161425998ed49521a618a5f82bcc53162ee1f4c58c55343149d31c1973fc5b98b15e63966b4834457ca118a2cc142b295f306ce98e26613ac196f2bd595cce1))
(br 78
(br 143
(k 6 11 0xdb18a5d8d48d498a352c48bf97357cc73a43145b8b59526e8314ff1daac8748ff2bc32c6e8b91b634d7705b9ba564c3)
(br 185
(k 8 13 0x3b431ce90e91a689869ab22bc15f31ce919631450cd515f18a6e9fe1a627c7f82b25085098eaf9b60d34fca91692b22e4b715f1262dcc506dade31aafa86758ce9c93622a410a4c80af2bea6b0a5c8f2564284c5854cc72cc5b8142c2a9a5c8cb99654b520b59592ac2acff07932e44cb59261264f98e0bb99731cff2d65783fcc58af99324c57ca131c629b634ce90b519712a1566e8b589532e57862ce92e4c70af34c34c62ca918b2e4b70ff15e62cbb83fcaf65cb308b0b92dc5ad773141fe6297732e2cccb5a4e1)
(k 8 12 0x758bf8ca9c2d48c3997062a8ebfa261ba3ac5c8ed1422c2614e10e12b662aee0af9b6c58759856542dd772f436cd48698db6540db57d950e96a513034ca944d7706d9d622654ac6169152759861ba1a9374a905dccb98e30ca93841126e8d516b0b596e3fd7717751ce15a42d67094702a59731cff3a4af05a4db3ac6986383c831569384d50c53ac2ee709d257ab21525dc2dc7f85d952ca82a5770385850ff374a95fda9065cdd195384ff0a994738454cafb2a89836c44ce15fd775a438457d691890e4b86709695fd5932d9d)))
(br 90
(k 8 14 0x2a51311322411f3fca95b41fe8f9732e416357cb68b6b125c87932c2cab58af0c30fa8982ec694b198e3e9fe0bb18e50c548c53fca3b2a0b29633b44c98e23e619722ca30ca39a6748f70ff0bd34c6284486293216e548af86198a5c9967582ee34d471fe2ee3a56b0bb96662c7491a3c8704b4838876b0ad89a93a47b46a4e919d1d26a8f226416617e7f8499da38207d5a5a95ace92e43142cd85197322615b11bf67442b32b280793b4a39d21da5c84cb32b28a92842ac2acaf0468992bc314a31567f86794210a14621c4f942768688991420cea6e5a4b190a5496e1660b331c698599a254862c851435842ccb69aa5c8af9a758c352598c28a1185315992642c61fecb9132d6638af18a35a5f8d33a4935cce1)
(br 143
(k 5 10 0x1da3a462cb917f2e633c638b918a2be29acb9ba0b9abe624693b5a916b0e199e65cb59863756d)
(br 185
(k 8 15 0x19ebb96e2d2316499a611305099ebb849ac62bcb731c5dc698658665971973328994232ab198e6d85fcc71662bc5a4639995dc31d8b5ace115f093166709da1322dc14d2146b0b1b324a8428fa7084a9663142ac18acb926768629767f85d858ced36c688d30428a10c71f4b4a9a7097205d2e431c31c499feb1809b99e3fdbd1f42ec87172cb95f44c18e34d132ee58caf027cb5a262cc24d6331c5f8b595e709d230618e6d96d0c19b62fea9a262febb9431991916a46759513f0c72e5a10b75bc6658357ceb)
(k 8 14 0x6e8eb05fd1328431ca597730a599c20dd3fcc506d95f0b75b4eb04fcdb62451cb896d0eb5dda91370b9694bb8bbb2e74a265e858c5a4c333c468d3049947234e108d3dc384619d6314688a19831a61a6999132c63fc0e12ad6b0999567f89331c24ceb37415e7481fd7f21e2bc4f8af8db4fceb08799e1bd65caf8c888789f1f4cf3a46981f50f36c5b44f95f1d27587686d9d6c4a265e82dc24d133ac1632848d0eb03fb2e31cdb0cf2dca38fa7087598a1c2226758cb8c53fcdd32d9d))))))
(br 180
(br 78
(br 194
(k 7 11 0x1b66386e99d58423eceabe0d9b1e2a4af9d62ec62470adeca85cd4b16b2be18e2bc7ba96ce8a38384e1b3abf8634eb1a619670b1ec98748db2ed590699d231e6e82a4e15cc09f385470d557c6d8dd32d130db09f057a9647c20ca9384c70e93547583985b8af384dd089a962a4314eb1aa15f47cdd32cff)
(k 8 14 0x11f3e43147585cd953a5ad1aa0c5654c5963173564bd0f7034c62b26ca8a93ac57c7f869b7a748314f70bd3ac13e628d33a559674754585ad1f216e50c50d9d32e62c7cb7a6e87486a4e916f0ff52c11f31ce91120d32b469704e11b43546d8dd0ac98b47cb0857b1e2962ee23e6d96b64d733849506d8e9564bd0b727e1ba097314bd6b4eb0254ce95e2cc5b8bb8af314e10579a66e82de579c2354699860d322658d7336cf96340b93e4db05488531c69834d7714b1a6c5a3e1fe2dc6195e31e1a68fb4a1525dcb985e4a952ccb38418ea5832ce110e22631d8b2a45d9ba0b3384204af0a932c385a53ad4d))
(br 90
(k 8 13 0x354e90af19359412ac98c22e24283fccf1a6a588f95270834cca9d234a5ac7f8c98f912a30830d1f1855956f0748f9674da90a2c63fd4b3858d2340a91f42a4b90c334ce902458d1867c864cf967427c4a8f9614095116b7aca52c2c63986790a52dad0498bc90ac9842ade52c64c4f8771858d2e423eb99527095a0af16e24c549d62c62a454cb331e30a0ad33c5f8c33e428e59854d9d65c5685f8ad23c9f9528f863cd128647c17e8f88f8bf67438a5cb1e5490a2961f251c8d1a231e3695e70ada04d0b74fceb0eb3a4bd)
(br 166
(k 7 14 0x5b4cb36c27e758af1fe6e8d10eb0eb32c2e6b19ee5c82865baee316b585998715f0db37ebbaf26582cc34d8b2bc6f4ceaf2c7833cdb19b30e65d6d1db5ac392b6b1e30663cbbb3e3fc5dcaf96b296c58c1869b161a6bbb4a8f80c190ad499d36c3448f9873064fcb71bf1a233cff1831c965d6b19711f2f2e4b1ede808536ccf0cf47c33cff5dc2bd8f1c961dd51d51b5215ed5cce1)
(k 8 15 0x6d9f23ac5ccb1875b8262cdd6f46d4bd2f23521feca8e11d6296c58708b991f11332dbd2b44fcc597ac28ca8eb1972be3fc50caf9d66e83a88f88fb4a2266591a3140926548d3a43ac24c51caf44c7f9bac28b1863caf93f3ad952ee5eb3a19658c31621c615b91b91b5890c28696f4ad0d167411f6e45dd9d2b42b58f69433c47c7057932c1bc156679b6352a38af8d124c56cb734c6746757931c853845e823e674cb3842ec2b48f893384c30ce98f3845e99e1c2698709ba7c833c9311f37447c58c23cbd2e4db3dc58c498c78ce85bb1e62d3f2f41baa38a397a384af05eb4a16e69513093314cb3ad6d))))
(k 8 15 0x624b68102bcada6585b4b28fe2da26ccb0b287b2c6a58610509021e4cb314b908998a57c31c614c53fc5945e8c50bd58cc31a6748619f23dc0204ed5b479172658bd0c73a4eb0c505e9162dced0a59530a163ccf16d31c2ec498cf96d33d730b9a9a54cdd0b6a3e6d85299619d57ce93fc5343a5530678d33a55f0dd0579ba2f4d31967c85cc2e65d9baaf95317a29a639b615363c36cafae676a262e615f17316ac78bd33c28c57d7336c36657d7331ced0a317a0a317ac799d33c37ace8b931ce91770db63c1b6b9abe31c36657d730c8ae6cb9fe6e86387f9ba65ac61ba614b99790bb98f19d5e5b33142f4d31891893666d8cb2f2312b9814ad298aceac62e62bc294bd50c32ca98312c9aa63065b97ab68658898a52f54709f98f16d7257318f32cbca9a2f21963b5730dd196c78ca8cb67432c9308b1d25e8638cb2855f3aca9))))))))))))))
(vacT 141))
(vacT 131))
(vacT 130))),
(pb 1
(vacF 129)
(pb 2
(pb 3
(brp 141
(vacF 141)
(brp 144
(up (br 174
(br 117
(br 163
(br 115
(k 8 14 0xd92f62f4a18c597b22c5eca195e0bf1332bd370af3fc65cbfaa662b3a05caf650c70cb73643fcc598aa6b7a17e16e6c8ce9932a6584bd0f30d9196cb879af60fe5b9432741661662e59716e584d90dd172a195e29a2d222c274d90ff26e57b3a29ab884e932584c56ac32c6c85f8dd17b32ca92860dd4ccbd8cbb2654ca18fe19617e6c8d09592f59d143065d592f29b85dcd92b27f953674b098a0d907d0f32a4a19532f462b522f60ded78afa865c865d9d565715d467c7f8cfafe2bc5dcc18af0af5fcb71970ff64c2bd832a6584c50bf16615e3cd7f33e3fc67d835ec19c62cf33062eacfabe2be2bd4330454cbd98b1c31455ec670bd1722dc2e5930e0b26a98fe17217a31467070d452e45e9322dcaf0bd18a304c58a58d897567cb957cd3)
(br 192
(k 8 14 0x2e456cb397a17ac596519334e23a5958b19b3c4132ce99109966d5309770d7f17d1e2514af33e0970c53fc2dcc90c996e4f8314ff0de27dab27462ce18658b731626e5fcc5992152b3b56314af09baee5943fcbfb36ba8c5866da7133296a99c315ebf8c5b5e67cd365c2bcc981165b966cd82f4bf0af324548bf96e7985f97f0bfaca799a615e67d835ec314284629961b62dccd0629726984984ea6660c4ccc19ee3065782649334cc93bc1b2b28be8f10c91e6c59a61e634dc318b32259d831835d55f)
(br 49
(k 8 14 0x17f0d30c16bd8b7046758317f08b13277b262ee2ee4dc7fb262ee9985785fcbf1de69b161fec1b4a306a1869abe1ea524ce87f879b1628ac9aca5dd7b0b715e314778d30ff5ec2f46f4bd88eaea6cb8e1de304364af0dd1b6ba8a99a67a8de8deaf633a66d7511d34d4970c0ff5ed6907f9c11f4c906495ea1860c5d59d5ec2bc64cd2afe5ecd32be6c86083789f2de57cd904e982b481bcc117f5d4b91910d35e4991792d227c50cb92bcf51951c117b674d9322316bc96959432ac18cab26352b7834dc15dd496b4264a68a2b3a286264699c50d36c454c578579de3fd9d7842e4514c58ceaa64dc27cb919d2bc62ca9993594594659fef098216e0972f4648b71bc266bf8ceaa62663bcc11fc1bc3e88b27c2cc659fe33a33a5ecd919216e32c648c55342f67f933304af6f42665ecff1934dc2fecdb862ee788d78ef62c27cb95d597)
(br 38
(k 8 15 0xa13ccce9790f32cc2f2658d919d64c8d30606f2de305a517b3fc694bf17b2bcc50cd17232418257b067782ccd7afe2eebc85fb1617ebd8649de3165f4af34c6ac2fa4e8799726987998260d5f18b17913227cf529217a31657b3aa18648364a18dd2bc668af996d5850caf2f41712bdab1b662828a419b62bc3fc931432a64cc9f3041e6af8c10c52bc2be658c10c13246f0379823165793e598314db0b91466483ccff2fa658314ff1e25f49b95eba84b8f11792bebe98b1de2fa579452a669b2e1662fc578578324af0c5182bdb3a525e10bd0ef17e6d8579e66981a927dc736454c379d91a518a6c9792b2ce8ce9ad069af6cda92ba86997b09b32e7f86f0bf57c2e4649de14618b57cbf5bc5ec2e55f1de4f8a189f32ecf8c18469e63bc1ec37a860f6628648f334caf6adc3)
(br 27
(k 8 14 0x62cf31266ac5bafe64c3fc3156f0811a62c2629690d35257f2f21a6c5b4a179172264648579a67985c8c89795bcb70f31a6df8234cb1927faf60cb09b60c4ccb732428cdb0b9192699de057adeca98b50c62c286c8b5632ac1825d8b34d5f0c896536c0b325c25c499a6bf85157f2dc6f0db0bbb5664c69c9ba6618234d5314b1a679afe3f8c1b5e17d0f3654c5b56af83342346297a594b31af32c1b29b95f29c5d4973fc2f44e8ce8499725958b1334dc789451832663ccff2bd97)
(k 8 13 0x9997b33e57c1ea6d9de1795fcd39451651bc77854ca29371933fc7f18b1fecf982525f30f316e1824dc3d4b2b16f995e13e2fed882cd7f534274a98ac8d326e5157f67427c32c6f3043246c8c10799526585e98a7f83749b8b92dc364bd18a13ea68ce9920c53fc329451726095ede86084f8b736457829cdb1b23526e97a2b20f66c98a19d2bc0faceafe2ee519921b25c826c579e6b2aea17a19a7f8bb9e23923357d05e8c11babe85fd7d2be13ecd9022f65dd956a42e5910ce9fe2f4608f12a6b485f5490d97249904c8fe3bc5b8cd8990f65784c95327c23aa48af057a9ad48292ba8fe2bdb11f4474bb8bbb5254c4cc7995e379921e25145c9a95c5ab))))))
(br 169
(br 161
(k 6 10 0x197324738cb9b60479e6648364c930c538b98ce9751733dc7d1951b24b9b6b7861864b0e878608b79921a95f5870d307f0bd21c4799229c65c6488f30c73b561c732ac397336d5f)
(br 175
(k 7 11 0x991811a7264d3165044b1665d636c41c565da91c55e5871972f2594c10b1987196cb983182595891a90cb9736a4c50d31a95cdc1060464bcad59630c961d911871b25a4605891970e292a61dab6a58b53418132468ce19a936d9706db2ed38b98d4b12316625811733026259117d312bc8605e97141fda76ac6a4605795d5370ca87fb225e5ab0955dc5dc2dee0b2aba8d59773045e4c19951af3061eabcb22196cbac6060bced590f62d39)
(br 182
(k 6 13 0x304ff1ce5cc8787f8c09921811fc739971c730434c34dbf0c14ccc18c19bf6f410e69b2ece8bc8d698965cc1ac6a5869869b2eb9afe1596756f0bf8b8b2e5bcd90c0b8a5c8c099d5e545)
(br 196
(k 8 16 0x9b8b1987142739af36c352a593717eac8bf99218624c30e73850b026da1e30e3044686c8fa274488c3b264dcff0baa66b783fd971870d96bdab0d7b2e1fe196324498c6e9b3a32e7a88f1ce0ceb0ee9b021b6177364d5992024d973257f6043146a4459b27f8bf85387f3fce74dca9177052d975646487a98b5f452c649876041fc539cebf85395b43cd30c130e2ee60c70d810e71bd32a60597306db8604509921a6bea661261ce52cc88fe19299ac61ce65439d8161c31cc393ebf86491e2fe324c397e19218233a22c9d0c12543e9b211635e36e4cd7f17d5dc6b0c92cc5dc7d06b1661ce3eb0e5e85483e9b22f46ac61ce764c64d81196594c53fc2f45ddd30649776055b43c9b)
(k 8 16 0x21e5f4c384c832da932426cbe9793cc6fd591b60c6182649262962ca4ccc91652f230ead8c394b6fcdb2b2c08db9cebf8a68beb26304458738caa6ece89bac62e62c6304c9a6e6286a4c518118a5a431579674e289bb26c38648cd0c93645346093913216613ac0992e086d8bb98132a648c9ae22e27f93967439c7158133a33a60af20a93249c82e2738de0f11bc872cc36c4c8ac8609b65f46f09939d7934c10e264c91872966d8d49ce19339d591590d499d52ce19a61b6608d48ceab2b185e4db61c6a44e8d498758c6a4d33246f0638972744dd63182594ff3157f0c9173171674674998c13145e4a2b0e26ec99393fdaf17d38a674648c51730ff2a5395bd97)))))
(br 166
(br 175
(k 8 15 0x39d632e40b314263992d58be9ba0cb18169d63356628b18ba849ac6cb9bf1a360c18e3357d0c59fe5c8284a498e64b562ee374638284c73246ac6ac66afa5c8599fee48d22ea0c699158c58d8116322da70c92caba9722e6302789432ced58595a31e61ab69d7317f58cc70599e6166315730c558cff0c90c0b564e8dd0bbb5666873ac6be8fe2b20c331cdd0b19fe6c835230cc093ad599218117358cb299211618b30d63364b90d92fa126324274d962cd32545945a4594b91c32c6648c096330a62bca386b39430c90e89b2d080b93649f322d5b52172c096962d87)
(br 187
(k 8 15 0x34c5ccc284aafa29207d7057d30a4782dcb91c15cc352c09735f4a11972cab383e8ff0a107fb2eb9b4ece8ce9675842842f6ce95e2d2b2b16648618c0b0e26661d4917b30ed5861d7b17365d630b0854afaa49a6668b9839d670a17057d1595145a4b3ac215e39d8b3744ccb998b1fe2c6a597b16161c36c3c54b05bb0e7fb1203e95e7f8c2972514c58b3ac2d29b21ce2e62e66d85caca0b717f36cb93642b25c9ced3858ce716352c56d870b2b4a1b2cbae67f8d48579590af3246db3a0af39d7130ec581fec39a5364b98e7584c5)
(k 8 14 0x2c60629ce2dc6dac6d38c1afa1b6a2858c564c51972b618ab19b6d385982cd8958cff1813cc36c3243cd593c43c5630a5b125ec364af0cbb4e60d631972c6669fe32e32ecd97b5159d0adb4e3867387897d3ccc183e83e9922cc5c8738af314ba9fee083ccb1870d9d60d891836946fd7b62d7f073ac2316d09813521e61e6c0b2e624386cb87fb1212636da718166c69ca106fcc31267f98aad836c1b2605d3624bdb4eb182dd453165f4d38e750c3148e846b3a29665c56d8960434ec88e9b2e0ff6259d58ca1b06c385f434caf192df97f17e10f60c6fcc934e618a29832dc2fa564cf9ab2fed383149316e1baacb7e15e6f443d6330ec19ce30e3241966682e4a93642d254992cb88e8e718659459597314186d586fcc339c6fd731ab60cb2af615b32e6fcc1b3a595893fd67)))
(br 172
(br 161
(k 5 8 0x79843c78b0621e73b2e0cf9e6b3834d0f39da71a704e9eabe8f10c12c65c8bea925cd5f)
(br 155
(k 7 12 0x608af0af2e62e68785dd935fc34e87830cb33fd6365c2c62ca5dd7565d6f0f30ff58c58cb786ca66bbb121fe58c64cb185ba66bb9362962e6ce99313918264d771655d45dd6f16f1a758c2c67f8b79861ea998c99ce6057762439c18658cbf95e1866059f1c15bd770b2975326bb8bbb3a5fc305733fd9731403145c8deb19b633e61b4e1b6cd85ccb193233e5bc6056330c57aee778b98b90c68c0b425e5a71974e5631632e6b78cb9795d55f)
(k 8 14 0xff05796e58c3365baea19277ade16e5d4b1b3a06fd7b2dc6fcd333ab383d4ceb82bf86986196e2e65dd632fe2e61632dd67675970619de1b237466cd1b3a304b196eb7a8a1e62ea5b8b78d319b5b42f5895dd330c4ac6af839d83058cde9cec18f30ef18362c312c198a312264ce8c15e4ff5fc16d634604d319d1a61b662b2e2da65d835fda70db19b30239cd30e758c3bcc117b18b3146995e27c34c579e6192133674b988f17339cc106097a39c57b7a312b19febb8699a70b91a758c990684dd9966a42eda758d890e73055f52c314315851835fc70459d8532e2cec597b2c61a658d5f18d15f65d7f0b716357d6f3d41932dc31d8317730662ace5fc5dc779895bcb1b3a1c1624c298b069acebb869afe1e65bcc99832fe2debbb2e1821831e6e0acebd86257f32eb1aca06189f1a679817260986af8c5878b3a514beaeecb8b795f1862be6d8b1aee5d8af8b32ce2be628f1197514e75cd39)))
(br 142
(k 8 16 0x5ccc58beafe5dc2fa49abe0ff3155b15f34e2fabfb2e1963046c84e9921fe628c70ff2c25785f5c161d830c90b29fe15e648d36243fcd902fe549b6c4860cb2b127f8c4992192b098a3e826ebbb3e306bf860afa0c4952628d90c5304ff060afa1e660cff57ca715f192302183604b198a7f8c4ac2165192c4afa4c832c428659327f86d82b622c652a436c61ccb1f4599fec48bb9655bc30e25426e4a84aaded893211e2842855b0a3186265876242f63fcb7aee30eaf983214c918715f23c57cbfaf2187336bb8c4abeb7807f5dcb765c64ccdaf60bb9b63cc1f4ff61d8916357d3736417abb8c4b062f6624b35843065ddb12c266a9211210a5c4bd84c9a66c8a4869af2bb86c95217b364c15142fa17336da717d1613258361c3cc5d4c90d92dc1b2b88c114960cdb5bc2de648654c8b565f45f4c117d61cb757d43)
(br 175
(k 8 13 0xbe8d78d78e1b2e12ac1b2ab18348d8863b1223daf08f2e611e699631fc302b19952fa5086686913e18627c5fcbd724649660ff17d3746984c992d792ad5813659859b3ec4b0e33e1ad2f4d0ac62fa10267cbe9a1334b68e29a1605ab06cb12335875e460c305730c95a427c73829d8b2e66d8b6881085182b89872dc13e5e9925c8324f30c930cf10bb0bb17a08d2dccd6b42dcc908d36c1b6cfb120dd1893245bac65d4c386c98261ade19a39c39cb91736545cc0feb1b561725a5952f4a48608990dd62461c335ab2ea4f9eabea8614e68cc38be98b18569c594c13cc1b6c397d50c5f41fec497d61d8305c97d39c3d4342789ce1ea30e73b160b939c65afa59429c325e3605bf0b928668c5958b65cd307f91a11a4c85948d6246b4c48cb1835f57f049b5a32ed38684990d4912d88c117d32ce70d9594b958d4b)
(k 8 12 0x2e661c3fd630669de16e17ab78b79927f815e6c85eb2e32e6696e19d30e649de9b97d5dc0db4dda72923423fc32ed09c14dca497d5dd5b18107998ec5863aee3625c86d8f34dc43da70c5b3a58c2bc605876245e4c4853972609fea58b18d31720cd34dc1046b3a31a2f6ceb822fe698d0b2e08d705a530430c508b71a6a48204cd0cd34cbd8334db2842ee7784696e33a1a4cb9fe60af21e639c5e45d8af0bf12a6089b3fc32abf9af2de1367f8c999b0c14dcb98bfac632e39d875ec17f1f47ba720af2647bb3a305a52dc2dcdf8bf0db5fcd336545)))))))
(br 127
(br 119
(br 99
(k 7 15 0x52c2acf52660cd3d5390a31655349c8428b29822a43446492a0a32445aca93359d0ce9aa4e8d61862ea2ac2554d14915ec48658af264d10b72fe1361964ea922d4d50c90a599213aa4829d492442bc4e8931e40ea579326a8ac857995156132bf8a952458cc3a9a292b48bb9692fea59a2ce8b98b985a9aaa58a58c959449933272c58fa1820f25a8a914b27499866a720cb355490bea922bc2c68e9aa4caf209d32c518ab1324ccc5)
(br 102
(k 8 14 0x14906b5475bcafb562921ea186a4ade2b2658972741867a9331966080c1112aca72514f514510ab98cb17330613a99a925d8a4b0e0db3d4214bb08b594c3860cbb52430e4f8b505657922c9d17613e13ec394665a9608b2a43246197630636c9717717736c594bb85fade61cc316f1372de67a4629230d8328d630630c91ec1f48d13327c52ca4b0618a23c13ece93909f5347d28c1f44797920c5ac519160852963e82eca38fa4f8c532c11e1922e47d52c31647a660b91f56f3cc30e30ea49335ac6bc5d93330665d631493621775256b2c22b29cade2ee2ed3730caf)
(k 8 15 0x2de1735bccb0a4adec18a6b0e2924dc1f4a48ac9493456f30c1d460d7d11624d632bc26e338b7916998ce822c5782647d60ca39a2558cf15f30e17d60ca395e65a962de58ca3052c9914d24c2dc1f45bac62c64c8ac9632ee57d4b26614b19358d594dce731431427cafa9665824cb511a24423c5a92a2925499e1632924ccb990a32c5799205dcc1a9657a9a57cb78b585cc8515ebb95f58c07d6754d4cc564624f50baab2b99654dc5e44295951458ca585342bd891325d5af0992147d13317758c8f08d14b26579524d12ec0cb0469769b8af146b1812a67b16b7ab21792eeb196f0c319d5dcbd8bcadeac847ad6a2873a660a35ec99a8e11634419e7a8bb2e639c33c738d55e4590d50d52bc29c5d8a333c738d61461565d8db15e39c8f0ac97628c28caf15935265973075594176738a307a8e6558cb64cc552cc1)))
(br 120
(br 175
(k 7 11 0x6aa9207d2a45c8b317e272524c72e2b185994d14d14911f26c598c5354a998e18e9cb0e2721523524a860c955ec2556f524a69761723160fa6398729c4d8d58c71791671895e5ab1fc5b5710e09ab59cc18c49c5302bc8c561c2e261c8b18726449ac6658254b8ac60a958c2fe4a87f0d4b12b8b46d59832ed4b)
(br 98
(k 7 18 0xceb1231233a15ec4976bb86c8cb61c33d71030edf97719a19ab1af60b968567171302cb9b2316604bbad212212227567302c4a9a1815ecb1ad619d0af5ec0916744a95ec48ceac6a59972ce5bd5906189d1cea69634cc6746759319d52d3704dd9758c638bba965bc58d87065a960c3946a5b52c4aa617b2bc65857867ae25184cce72ad47)
(br 182
(k 6 11 0x4697a58c58c2bc66b06b58579890469a2b397704597a2e42f5890bb97f6fc99564c3a962d6998bf8cea965dcb7aa61b21b2b585adc52a4d09772e226545)
(br 189
(k 8 14 0x1860a322c5c95e14512a579766c84a8971472bc5142bc3ea9208b2bc74549534bb05796612e618a294908b2bcbb29cd50a5a3e11609535452438889334af2cc6acb90af1491162925e91f2cd6333c53458cbb16328c6fcaf055ab2c186c866a922eca6ad615ea399626658c33a4588f963524bb0bb11651dab14b61cd106181f5771234dcaf35626e4585256b5d43cc9194b61cd9065cc1a92b59450a4ad64dcbb0bb53448d4b0a488b2ecd5a666a82cc48d372bc2bc7f14615e5d99e4d8674b504fa9213e65867865a9a27ca5b1226427caf3442bc524a3916674bd0b58cf52432c57a9a6184a85a47d344c90a6aea30c519870cb1e61d432c8d0a6996b38b594d30caf1450af146a6ac6246196a385d94d624534a49895ac8b3642bc458999a22cc59c5dcb3a9a618cb39ca9)
(k 8 15 0x17ab586caa6534c706493a6ac17c5ac8b2e26ca6604889d1165d8b518e6a8c907d23e5fccb18311618e32d8713a6c84dc8b33d4b18729a1b2b78a98cea9ab1830d5314d36430ce74cc2c6a98cf4dc33c649c52fa5354928e2c619615e6886c86cafe302b397631c59ccf52c19eb7ad64cc2f2b194b4dc5fc2c667a6e1b2166b18d14cc3656f0cb26e2cd8754c0d159c4eac62ce4885242bc73b3a688a596332c5fcb386fd9d61ce69b23e8ceb02a6b1216f624a393326e51461d4d694a9)))))
(br 121
(br 99
(k 7 10 0x2657717961c598c384c8355872cd4918b5342d469c5b4d487f6ac5e58729d4b57c5243044c8d5a9211d52452445ad6c39a21729c85c8459a2a686ca665b8b59890a68facb832c4ab122d6b689c862c9d53457b2e6c8305453120cb65c30e3eb12a685e587524182c4a966881e44e8c152c302c3a9a2f21e54957ca9)
(k 8 19 0x32d4b13a04f84595625cd152d870b92bc16e68a660970cf17929c8b57c29c12a32cb8abe61c6ac1f5876248b2a4116b785156f5b4524a296e5185c823d4b14b59d8932e296b695e053916c38b788f86558361cb78a712aa49671674e40fa2e5672e6a681aa3e936a3851c7d2cea595e35651ca589b28c0d52ca234ce99151caf16e52c975ec25c26c2b63eaea1364eb125ec54d6d0b59521362d6cdaf65b42a54b2bc09d5dd9b2d64dca696e999b209b3645b8a71a23125f836c9f08d152678ab0a929d4b03457916d2be65a962cc7f06c8f54cc5b51f25c2dc4d8db296518bd96b065acea58b7a724cc13625ca584d86748d2ccd55ed472bcc1))
(br 115
(br 108
(k 7 13 0x5482a49707f29d4b18706b14ebd8c18cbac6bb8b596117b11aa693959c32e2be2dcb923e3156325c0955dd492e217b0af6957716e172cba9a2da65d534ccc304ea964d860c675675340992542645497ea683154d1525c8b3a72b18674a7136255490bdac626d4516364c2c6af8a704c98224c1f45cac60f659caf31415e49936a5847c62ad652c0b72bc6091a6542a427cc52e5774ccbb)
(k 8 13 0xa3966166c1862a9630c32659c2b2d48db196b98625a954d4b1fc1962bea9a96458598628db0c524d4b2be54c970624931162a4cb15e0a965d45024cb32bd370cb4e5630a996606b1665648d5ec5b851c579662f62cccbab224cc51535b45dcc34cc2a42642cc8d14b05ba9252d632f452409357d4b27260952658548992725a8a59721162d664c57c8b306bd8bd8b5a8ab3849857d835ec9b099ab25144cd492c65b9aa2d616ebb8c9ac60912f633a1e5635642bc3cad20fa266c095216e59c990b3af62ceb1972a684c89d266159275930acb2621c64c913045fcaf1a72e65dc0815dd594ccafb5215e30449ace31231234e2d55f6a45356758d4b314bb))
(br 108
(k 8 14 0x638624b50d5abe5d8a315e27c57ccf0b91766d8fe1631162be4b8368638fa338c4899274c314b0a70fa639b613e13a22d4b15328ccb07d13e28a6195e0479324756315e06720cc30b527c4748b2eca902649184b88b30c48c9f2ed7b06d867982e786a89922c2fe9184c87560caf0db1962ec6a55f6ad4b09b9591535dcbd85aad6618af02bd77564bb4cc13231ccb0cb2bc5185c9b62d661b0e4d8565632be0fe23c1445488109d26579524146b796b1652d6b184d96b146c3a8a0fa2bc1f4618a358d372dc1962ec2742759d15f5c413ac4b0e6d857cb38fe2ec312a99b64ca962960c12644f9762c661cc315e2dd3709351cc5)
(k 7 13 0x912725e8b19761492725d8524c72f42be5da9654815231c48b122654b28e6281c5b10a967461d3933452c4b8305450af059902244c707d1a25da925b83125dd4b0d4a96af93728a5d8126a58992ecc395e1772ed3315f28a52c61c7931c9b0c99761821764ea962b251caf14b14b1e4c7314d5))))))
(br 122
(br 163
(br 123
(k 8 15 0x2ac2f49b08b04db1659c8f2eecf86d8bd16e33c12e68ab20b25dc4d97d2657f05b9aa16e4d8336bc90665826c5b9b233cb30beaee62c33c9b34d7b0ab19e2fa1362bcd50579aab78b78429aabb9452dc1e2bb8d50cf2ac4d8c584c9366d98a2ee2544d8c584d8b919e6a859c8f156bbb3e172264d384ca8a33c6aafe69b4a0d52dc22c18b2f63c88f48cd50bd8bd9326ab06182c9956099354579963442a45bcc51726d85fc8713628abb85e4b90992d423c55982be8264458930a916a47b461722666a8ab16a4d85a99b5dd8b34cef19f13627c34c5a99e0971365e8b796e0c25c9b610a62c2e411e69afa4d9660cd99e27c9b2bd43)
(br 105
(br 76
(k 8 13 0xa18ef33e33e8fafa28647d7b0e730ac08c0aee16647d7f0b2b0a5ec2cd7f01fd7f54d811815dc354af0af2dcd90e78a2b0228a43bb63365ec515812bc8e86c57d0b53bc57aee2fe36e266d89c35f447cab91623ec98a295ec585c8bfb3657cd39770bfb4ed697d67d7907357b684316d3b0214555c62da70ab64d792fa3da5f57f17d6542ace484e972c28695791a7614be870d7d5fcc10cba8a1a216e6c8fa2f46a8c599f15e4eb3aac85dc1d4af17a6a8578b52ad49)
(br 106
(k 8 14 0x2e216e2544cc45982ac82dc9d156bc85dd971661826157d0bd1853040de4e84d97a14e60b2eac823c8103796623c9d5e46905e87311624425ccd204334af023c5791f2049718419a2ce39a9607323c3bd6522c488539335fc5c46115e3a8d29571a94cc4592a5c85c41166792a59836cb327460859c971161d44a9722dc1722747516e579b2081254244ab16e2be33c33d9f2f42acaf5242cc25cad9452e42e45a4679664a85993a13312a5c88b304172478cf97b47c778cf99e0ee254af2ac79)
(k 8 14 0x17a4d8a728a2dc1e46c96a17a2d46293a1c154cab0c50cf3658b0f117b25c2ac5dcb967c59447d8b1e219e47d530c5b4abbb261952ac678739e22e435ec9aa64582a5771721d15fd8b2cab38e08d58cfb9a5fda90ab13a2cc5aa92be85257d2dd750812fa2f20da5489d1a45b99d0bcace5f45b9561851a4a48d91c433e316bbb52364bcae2d884388eb3e17f0ab5dc50c6788f67da90e723a5dd6917f2ce615591572b267d795f439c25cbf97a0bf96525d1f1653bcab0b923c2e4564ab08f29ccf62c23c326acaca079595790a91722f2678ceab21de33c87126348ac84e8d492a5c8bc95273a8a17917509b5e4126e7b52e0afe15629c4d99e13662d9154cc10b70baafa474a28e2674af)))
(k 8 15 0x354344669de2cc62833e19ec5a4631655995355430d532c1aa304ab03c9aa08b334ab33c364789661231320a726c4c92e6a891aca5dc3346e956798558c18b30a713279982738418ce8c52ac354f332d7b0608cd15e6a95303bcd517a197354cd2bc0c12e45e85e99a2f6579162d4cf3cc22cce85488b5e45e4af18a54ccb0cd18a6daae1aa13a2bccb0658cf26c1aa5c8a73bccd0578ab3c44c98a15e674a90ce99e5a87984e89736c6786795e6c86585e89905c91632c9b5ec1532cc579ce32cc50cb1e633d5f0c997d2ac156679161e65789b17d32cef3054b0b79960a932c6bc9b27c39c629561ce1966a8304dd1aa5595e0d909b17b304d514339caf3cc14e6a89f3bd33)))
(br 164
(br 161
(k 7 11 0x5f4c985f4d528ad08ac97566c5f4254d5624312b585d56b5f46a94523acb85a4ca9aa32e1a615e7b9953556b1ab061a46788cf8cf96b2bcd562467c57b060af354d38d9475870c3ad669c16b3557d684c482ed1d60d6f1973065bc2ecd50cab56be85bd893060d3354c4afa4a8be96f0d335434cb761d5f)
(br 89
(k 7 12 0xb186a839caf19f34d6b16b5945946256b58d870d5197382625590b1b122c6c1a4634eb28a297d08531c58c4ccd3354266e1b12b5afe2461aa2725d45fc679aa264d3152d3869848d876242bc61d895ecbaafa2b25ac2c6d7b425b5455dc56416b22c6249d3645e8cd0c7354b711d31254ade2de1865f439cf11635bc26c639aac38c385b9aa5f4d30cf0b71766a833cd52fa264d32555f)
(br 188
(k 7 13 0x3543c46957d48c5f40a9364264b5069a9668b3e9196d078a4669d63624704d386a97d2de8e8b782d430ca93c5230991a22a57d625770d504c96e685451775f5650754b7b4233cbf98516f694d50d396f2f57506a9321b24eb12ac84e8d59635bc4e4d09892dec38c39e213a61d7d09909b16e4e829c264bd61cd33555f)
(br 71
(k 8 14 0x3bcc499f186c39a35acab8565a933eb780c7685871875bda957c146798c499b684a58355896ac684d5b264cc34ccf96f069b0eafb46bb8af86256b3c4a28365595bc66ada0beab2bb8bb98952c2eeacade60c1a63fabe19f34cde9452eab588e8b797d57c0bd30cc198e3cd6b18367d8765c2d6c386d8f30db2a4618548c31b6bb858cb72fa4db2e1d9272668ab15216e5acb50d12642bc4c8ab354ef17516b61c1aa5d56b5f470435478b2e38265cc0a8a2ae4cc4cafabb9a633e33eb783f89555c48c3a9a921e37abe86996e2de2d699956bb8186d5aee5bc60c595955ad876242741fcd305b8feb1833cbb0d930c5f469cb734c9557daf)
(k 8 13 0x16f0bb9aad086a8c3b12be8342d8aee2dec496e1811a7684cabda12a2de558f716f2dc4e8d36240fe5e85e956baab21aa61c5ed890c4b0ebe836d370e8aea6257d1aa0af4dd776ac2acc3b06918382ba9a11a16c42bcd51a6bb83bda158c4dd8917d35a6945dc79b421c72dd895bd650c395e6c45bd750f72642ac3749d0f725589061d231e61ee4cc6695639caf0b1b2e30d0f26c15e60cbf8bfadec48c4b421ee4c95232e342d88cbaea21e4c857b121ee4ccc4afe698624d10ab15e4e8cd1891565a8c49521aa4c9deb5858c7f0b72741fcbe9a60c730c58cb704cafa2dcd32555f)))))
(br 156
(br 172
(br 206
(k 7 12 0xbb986b79934dc3dcb7ace2e62eed7831d6f32ee1ac62c606c9e2ab860aa6386b1b124d89989b97615eb1857878942304cf19a16e30c5dd973646d98a2e632ec5887b0658cbaa8618e39c32e639821f41825dce7274186608b199722431c5dd970cf58ca1334ef14514559c5dd970e0aeed38cbafe21e19eb39bf0af1de43d772fec58c58c69975fc5dd0f54cd3)
(br 224
(k 8 16 0x3dcb7833cf70d92e40b765cd918639c9d1953342fe9b96f13a62cbb0bb983274bf8bbaea63bbe26e33c738c72bc30ab987b9335dc5ccc598519f5dd970af60c32ec5af634e54cc1afe0bb3dccb8af5bdc906293a15e5e842972334ab0bfb922a6558679972f65fcbb8bf956c59a62f66a4cb9a551433c54caf8cf06193a5bb2e186478369762ea2ead08a28c7694157275970b75bd8905096ec29ba18e16523c6d04fb42614bb850986669de19e57cbb97f18b2ceb295334c2f65d864da72a669983062a6e998af39cc1)
(k 8 13 0x77a6e2f6afb162ee386bd98959c59c5ed5f5fc66c58d5f18b18b4dd7715f5fc5dcb4aa6cb82ecef189314af9975bc5ecaf93337e2beb78609c937e738ba8315c9654655dd65d731770d4ace694b905caee0f32e4619773044e8638ef17734c58ccf25459cab62c0c559cab3c418b30412a678db19a5c9de17f1335ddc931418ab1b129bb0a2ca6a45ccd4b2e34e66d85066dcf5bc5bd7b2a62f634d5f6341975bcaf96562c1723cd8b5cc65cc596f2bebdb4212a2742ec374c706d1e26782ec4e9b630a7398a50834cc526457c4c96f16f2842844eafe19e2beb18d3254d90c70c72842be5fca15bc5fc9917b2fe5bc9d16f54cc1625cd)))
(k 8 20 0x73879b3e13ec59630d32ae19e3746c92a2c660986d08c3869b166d85c8ab9a6314b1830ead9973162f2b396f2f6a286d8c3a8a5ecb7b36654b1b4232aaf85ec3cd670db58d452de57cca96eb28182c58c316e1e249abe31657cdb6246846db0628a74431c514c59a616716e678e73043823e9b21023647398a1a65e8cd6842fe698284cd3bc4dcb798a6d8bc8db57d770c305fc9b3642ec61a6e0db2ed6f6243646e86c96a57dad16f60c176ad8b78d32e40ef56cd309f364f126ebb8d69650ef2fe0cf2ed6f625630cf06d98a9b8d328669c2866c8db5bd951870c4986b7b169186c8cf033d8b5fcb185e4b2b165fcb1b0e3526446b57931aaf84795f5dcd30479a61636b44799e3758916332c2b61ab61d5f19e698679ee1eeb7869ac63122a43165e58757c20423d89314c736d53))
(br 155
(br 172
(br 98
(k 7 12 0x73b121ce608bf99326652cab1972e60e72e4519c96145ac5bd892ac3162dd895fcb88c299716f2dd757342643c8cd0cf1ce3f8bb9732de32ebf96534a142ba8519652e6c2982e08c981842c8512743c46a8459ce2e94233465c810bb8f72ec459632645dc5dd6f0db5fc5787b93e6c8458cd08b2743bc993059d)
(k 8 14 0x13a2842f45acbbb5e0a133cc165c0f7704a15fc142638c115e2ec2842c6459826782bcc113e4a87b9332ad8b0578d9224b28cd86cad67b8618cf17a70d630bd12a2745fcdd3059d063b260af3123365dcca986ceade16f386ceac613e0a133d631772c62ee51ade1860bb58d6b2bc0e4ad6b198687b2e5b85d5970c70cf3045dade17633c2ec25d9718b684c30508cb96ee998eb1abe1a235413a5c84e8b9354668c28cb9332c6618ab3048f065dc109d156c29aa1c13541bc22c79b2e2c65bcc333cc11c10d5186cb827cc1614cd284264764b9028d651760a35bcab9866785bccf2ac3449f05599e7398219e186638ab04594227cc10c12e4d50c10c130c4f99ac5867830c6399e4a858c679820c72c6618b704599e274c12845789935419ecb85dc9d06db2e448cb977305cf0cf58ccd674ef))
(k 8 14 0x48cb88c503490a1ee2ec629aa26462cc15acbb9530a59de2841825c4d0ad648cbb9522fe36d530db57da90af85199e6e86194b3bc3743bcc139c57cd116e36c1ba345231e632a36cc317f39c3446da9604f98e6d8639a21b6618609cea99521e613a344b18c115e618618bb39c1367b96336c9962417f54cdb342033c9b30c578bb48c19e5d8af2fe2a56b09b13a30c5d9b6c48678c09860a133d6b5ec04dafec48c493e5dc58d712de6d8b589196b6245ad712a66198a2d66045ac30d7b684b88e0aee5b867cd0981316ab96357cd9))
(br 161
(br 172
(k 8 12 0xc69632ea2bc16330da72dc30c6a99b33c17a1326a8b934c5acbb089336579ce13a3dc5c57533ac1815e5c8cf0f72c667d7d304694ca83ddc15f45f4b5b1a2fa0f7755a531abc9aa0d7b52c697d1e21a963479baac48d390f0cf1231e633d9f34c2bcf72c6ceace0f762cbd86258b10f30d9f37e1ce09f2bc7bb1633ebeb0654c2966090f0db28c5ace797608f62c6199f34c60cb59533dda747c3120bb68464cbd99e6a97d48c6d8e709f1ce3822bc618305c13125d4cf1c32ea5159d65c2f6578679e22f6a298b172d0b36179674ca833c459863dc30cd365d5355c17d2ed75073a962ae30cbb304176baa1e19e19f5f4c5861b2ed48d1997352c486ab2a34e0c169cc3685630305c3189254d518d0c692ed18bab2ebe8224919825c58b04b89913a19ecf98233e1af6a58d255a734d5f)
(br 181
(br 212
(k 8 16 0x1671ee39a1bf2ce69b1a65c8fb0e1eebd8698cf58c0d11aacb86c9261b28f98639c08b65cc69426784d85e8b71724e854d892a4d318723e55a1e1863dc67c34c624cf16e39d971aa878cfabe31ab39760b967d330d119e03bb122e26784eb426cb9ab785b8f70d52ec2c6304d521e618999ce11e6c8459630f71895bcbb33c172c38c386aa1ecb879ace3d22cec4b1a4ccd325418934c6fd7b634354f70b48936fc7bb0e0f32e42e5871af654b48c599ecb9330558d533c354c30d561d1f0b4986186c48cf05b9b21b2679691a12e4d55bcaf)
(k 7 13 0x2bc4c96d17d16d0f762ccfb82316b78cb8ceade3559510f54c2acbe9530af3c4cf6242be698bb1b64743ccaf0d533c33c878b930e17233d8b1e230ea296f30c382b7816eceade578878af62c354cf04a99e789536242f6cb887abe61c1aa30dcd5bd713642e66a86a97d06096f795891a161d8b16f21e61c5bc354d0b0eca8354634f10f75bd8916f6b59f67569))
(br 169
(k 7 12 0x11609f43d87054b2ab798630e5586796619e0c36556f30e5186798b3dc624c598d04d8c323d8734c30e5bda90ab8c5a1e3dcd55e42e44e8c15a434c7b8d7869b56abb12be8c98bc84d9975c42f58908f9a661aae19757d870f75bcdb)
(br 145
(k 8 14 0xbb1e21e2cf823ce1b3e0cf1a631aa5b3e78acec49830635a90c4b3e1566a8c15e5675f40ab09330cf162469d831691ab312d497906a8578c313ed5af239ad0860ad209f6ada967d7d61c5d43dcbc9ab37ebeb160db52c878879861822fa6197621ec58788bc8d59876a4caafa0c6b52182bcb3e654d506a91e0ae33e19c9316626dbf10e16a6789762cd357c5f42bc2ec57b3e62cd50bb19f352be8beb5a618618618d55f5950608b49aad0b0619530c1462bcc362d7102bcab1aa15e6782bdcb30d8d1b61b27985186192a2bcdd6256f)
(k 8 12 0x5bcc5837ec4b8215e2ec312dfb0e19e36d9f2ded4855cd35e57d06ad875f42ecbeaded386256f60c2c64b8d30d3ac66a96f08796621e3161c725da758cc3061da73546a4619890c362c9534da10d50d099f69cc59265d8e08d5b162c61a6c3869963304c5af21ab30ec58f4b3eb48c486556309733e699aa09730c2c661b3e31a65c34c5db56a596f30458cb799733eba8698d52ea625876a57d06358b5c417225c5dae2b186c94b16938662c5e5a734d8736d5f)))))
(br 165
(br 109
(k 8 11 0x5e4675591b12e4274b18bb9de57cbb0244c5275890bb0bb57ca916d1592ca54cb6ac60fe5c55f15907f57c5c8af9524e8508a906a9533149d624d911f11e1593147917d2b218a2a6548bb8dec493a13a1aa2a6c48d1b4ec3abe0ac989314624a92dabf8c385c8a95c55f58cc71710ab5f4594b8b3a17a05597aa991218e136a99520a92f57d13ac48514d90ab19d156a998a28a5d8ad8b35f454cbd1724c85e59717914e4785988f26414ec596517f5651f1de3125c45e49957c65c23cef23e57cb9354d3)
(br 145
(k 8 13 0xa962c5e86595609b2be659aa1aa5d84c8b90b909317247b161795f4a98bcb621535e4305592642a6bfb3a5e83c4beaf21791771fdbf17756d7f2ac2fa4c82ad7d316c495e14e0b924c8f0c5aee2cec485c8995f4af0a71a90a75e4d591e126264bb57cd534c3446586997216a1832bcd11771775f4c10132bb9a6c598a2fa6595619d1ec4c8578c5972698cb18b33e09d43c608ad9a6bb9566a9de2be0b6982ab9362bcb19a715f2facf867426cd50d118a2d58958ccf86a86ab1257afe06294622d631821795fcd38beb6e16a5fd8933e698c495ec58312c69a65e4af96559ccf)
(br 172
(k 8 15 0x2be099126738bf95632cc50c52bc4d862cf319e306559de3061895dcab1e62da23e18abf9ce3bc3bcf317f1de3cd7706a9e6af9820c15942bccb34e0625973059b32669c8b0318cb304a733de109b1de3cc26caf9962fe1cebb8bb8c48c560ccf1e65782bc2bd773141466299e57c4d82e6558a31e6bb9de60b9e0d557c57ccb022c9b306c48bb9de57c57da733c60cbb95f0bb69ce758c0c297f67cc5a3e64da717d65c5fccf99b6fc62ccb9a72fe67862d973cc312302d3b1608933d571c111f62432c4d8cf5e4312b1865936cbafea9844857af63122f2594ef0e0ba65959d15e5fcab17f69c69d530cb9de5fc594af3cc69cb285c85992a3146094e67aee1a53526a831ac5afe0b919e5fd8d30a65da73043526088913a2658957cd3)
(k 7 11 0x17f19e15262cf308fb2e2c6bfaa62febbb121aa2a585066d572fe5ddc10c0b822ca382798cb8c154d8b0f35dd891aab4869869aa6152d385c9aa0e72a45fd53625a9060867860afea98d29326c4d31530b1977264d30e719654b12132624624ab3bd790d5b821716c43cc704799b162cb199f305790284599ce33d7f1636c42f2d89a7355a91c13525e458c5d95732e594c10c5982396d4b563825dd876255f))))
(br 162
(k 8 14 0xdb34c1770b53ccd311f36c991debc85a864d672f658cb79b25b85b8d88684409a62ec669aabc81345a9a62dc992e43546b4c69b20d9265811672fe17f5c4cd8c38b96b5972ded481877046a4ef32e5b58b1af59cb91a9186548cb81bcc32bcb78d796e09b66c304d333cd96856b0c12fa2ca2d6c08b5b525e41821824caf22fed4afa15233a644810c15c46445f5792659734c264b5adaa9865d6f17b5dc1ce6bc67b2e5dd630f72c6b582f6cdafe4d82bc6d1af634704d9172382275a10c58cd97765da10bfb9abc8cb9c15f42544cb1a6a8b58bb97b2fae09791676a47057f17b2cec69822fe0e75ccb58d7aa670d970abb2e5fd9b674d30bbb3a1ee17259cd315726cd50b706d0d52bcd31724c82ee8f84a99e6986696e60b4a1772c666834ccd05c9a64a86193a2ee5aca13545bc34ac5879af2675771a95fcc13bd59)
(k 6 10 0x2d20c16bd59060b5e0d96bc9b0c318e2c636462adeb58b59cec48c89591ceb68136cb977564312b5b5e6982a4bfb12157624156355a918b624624624c15e57f1573165fd9734d7d))))))))
(br 142
(br 121
(br 164
(k 8 14 0x5e9a622c9b04d9891f4b535416aa28a2b0e30e9b9b204ca8a61cd906514b17b32eb58fa1951f4bc8a155c5656f0a115661d850d3254d52bc688ab8678b75bc5f597057ade43857c8b15e4d99a0d51456f45f5ab55c0c72ddab5bc1aa5bd6b16e16e1427798e04c98e6aafac38ab9af34e65c15eb58bf17d57d8734cc305bcb71452ccd90624a11f44c815e509de1de2bc99354c704c84a94e6a8a934c624b50b79ee0fa638d315e5e8518a297d34c5e416e698bcb0e3e98e2ccd118533577)
(br 161
(k 7 12 0x15e30e5f4d317d18657c6082dcd32f416e26c5cabe2daa59b21bf5c4b397b30665cbe95e246b7b560be9a6cf857b0e15ea58beadeb9819a39d7d2b26184b9b609b16a2f45485c99a4582b2d097d31245982678bc97d0cf6845e58b0d52a62e59734c1b2c485e5a11725f5711970cf66d592bd57)
(k 8 16 0x7d1a23422cc284c718718734cbd972172b88ac85c9b212a55cc73458b0614d955c7b82d650aae6385788f15717214e6cb16699aa19f186c295315762ccd0c48c59b2468be8364b319a1232e4cf62c63abe2bc093344c71770b90b922c39b166c8c299a0db1ccc10d121c579520d7aee67c8f0beb563024786c8ab965304364b517a16a344930364a76acb28e712e5c865d8117a5948f57c29c23cb512a67b162c2579a6a585347d1ab1a10d31f55707d2ced49722642c25c89907d355790e71a234c15e31c7d2e634c55cb992a6a8698c1335590578ac96b5ec2de59a162688585e4995ec65159171354bc85cb4235234abfa9a3e9b2a285dcc71971a12e26c8cbb5207baa65f5975e4a9035462cd91861aa5a8c5982ab9361a239c136ab84eb0a6c8ab98254b121aa334126639722a431cb53bc0c75d4365ab09d334624625853055757d37)))
(br 123
(br 109
(k 7 12 0xbf8479662fe5382e58508f1531a7316a6b2e3e9522fe2febb83eade58c58c5156f65cb70a717529a3e8ba88528410aa694762c274508b9354ef0b08adafa17a30e6cade14e284d55241aabe961316ab868ca92c69bb121aa2fe364a10a12e44dcbd1373049b1612deb685fcd91634dc5345349f5cc3056f0625234dcc9aae2c65355316151cc5)
(k 8 13 0x55c2ed490a2ae62d6695492dc19e54ccb65c32c508b594d0af15b6154912a4db120cb53448cb5aae54ca398a14505e91ea3aae52426c275cd18a254bf0cf0c55e57f34c58c9198b13e1366786a84f8faa4851ade16335a166c084d98a302bda4618ab5a6e29aa98698b98d7ac60fabb96ea285e8b90cf2cc578cb0bdb16136679a60fa5ecc29522de5b8bd8c13141a6cf8698c162c5ed370b35bc34c5ba8ad2a8e6c85a85c98a16151c126a397d14762cab83ea92649a60c5a9a558cb0ac9795cd4528e0cb07d5e49916a1922641f4b523c32a329771362463e9422f21962aca16154905ad4734d57354ef))
(br 115
(br 105
(k 8 15 0x2b2af858cc3b5e177354b369c5cc2e6d49726286a58716b2b2afb16172b08608678acabe2b22cd7f69c6a867818245ab26a439a60afaaf8c68d4b56bfb163125f56152c67c22cc38cda9664d8b2c215f62d7d55c18765c2bc5d8cf6bcd502657d354d3af25854902e56b2aedf86ac5c5bf18d5ad870951aabe9de2facb85a99e2d65646a99118769c634cb8c69826acd7afa18d58cb757d4302557d16a3145e8e19932e49b0d1afacf8bfac22c22fabf979326bb815229a5cb525e5df09d0750fa274b90b92542e4b51522c25eb921a93144a95f04b8de5c8cf19f23cc10ef15933c33d9f2ad8b17b19f5841726a9755f4af51c12a2b25c8a95341475ecca99f1c35fc7d12a4c82f6578fa24417f1e5a925412a489726a86a9792d452c179204d51525782dcaf264678bc8b314d1793547d5fcd919114711ed495930545)
(k 8 14 0x1f4579aa0ab2bc3f8b734429a264af17a54851ca596a628618970bda8a578628d1aaea3851cab9872bd4314558c0b998aac98328e5583f8af1963262bca19736a49304995645859445abe306bf84dcc52bcb308f0975fcdb52cc10971452bc0c122d3728a61816650c4dc9b3545cc85943514af0b90cf4dcc35ec314a185c42bcc13142bca906a9452bc4593659a961b62cc4d8af0c1a96c5865c8595f25da702ccaf5ec85a8a0cbaee5795f4dd633645142f2a2aee5245255f069d5957c5b8ef18b2f2c48c48c131537057ace3265dcb996351412a6aabe16357d4908116e35eb5a6ebd8354778af99e18d57daf15f15f2e467b2eb1a863161730ef30d6b4dc57d431732d6a297d2c22e62e6a2aeeab860cc11265f43546c8c50a905d264c113622c9f1a32fab18af8fe2b216a4999e17d5dcaf52cbb))
(br 102
(k 6 12 0x6786797230c4f8c913414634d4728a30ea48c59a216152438a86169292142ac99e19ea38870af27c5b916328ab947292172bc8aba9a1a6c581a4d529a29a30cc91630feac942c28a696914d157584b9171564c5)
(k 8 15 0x1f4791772742ae4e98a07d3245cac633cbb0bb2d41262dca385bca35dcaf2ae0b758c5256f2ae57c15ea497514958d772ecd105cd6f2bc5ac5789755cd506296504caf22d54905aa92578a68c355cd103298518330e5dcad855891b0ed7864c995e4342bcac63e848c498ca1875ac3c8fa32658d85285493543141562d42657952457d573442ac116cd96b0b5b0ea49866aa6e0c32c66a82c664d493556b514c70af0c551c28e6299629a5f5650479613242bcd5161314355790af535570cf0c0ad657c55c2e4951562fa64db7356a38a68c95945857324d8b19b1b63362c2b997d24c57a8609556409155d5935455c32d7f157254579652e4534a9514132558b091a0fa2fe538bb9472bc30a4c93a6a8734d52d45482ad7d2c2029c55afa56c9d1f45f4b5354c9524d3)))))
(br 162
(br 97
(br 119
(k 7 14 0xab84dd652de2f6a69596fc21e2921ce9cb0e5bd6505493961d4d16332e5bd5969c13929216336d9d33418ea49aa2925a86859d3045caca172b884a869963674cb857869b3a58ccd0951a658cd117216f674c1564b6aee0cd684684c10469a217d32a3e831d871a6d09aa33a5841a62bd9d684cd524605711710956a4b919531a6046bc2c69b982ce8355650d3675a50bba1e55d735656b)
(br 121
(k 7 13 0x10b16b1712b215e6c8a4ad632c6ea1650cb6ade179302644b998742c39c578c0a162a4d2afa19d2bd6b0b5b42b6aae0a72bccf8bf05485495eb38a333c564345650a495eb5adebd815eb399e067aceac8b98adb02b5b3e2f60cf4e467d79292be8d78bba3e2fc5784ab3eac8df95b1590d667ad6ab86c8bf23e2bc2bc5e51f292be8b761cd3)
(k 8 15 0x33aac97d2e21a124c5ecb9ab25f4284a19635c42bcd097d5bd0b05e469afaab96f2b2a9808d2bd9d5647957d2dabb861c8b0549b2b187355734c1aaac9430cd037b2a3e8b536432c674b3234364d31a92a4af17d2162debd8acb2e0a965cd35243345c8d95b56b05aca99522ed9719721e61ca99775b45ac10f65d6b2a45dcb596eb1843cb5ac61ba58d872ae2ed430ac961053a1e47c57895264d113a1a254829c8fb3e12a6784a95e6c84d96a0952e423cb5b3e2ee8f9826985dd5917d0c1564cf0d30375a16bcaf0cf65c34dbf5ac15eac8b1ad6cf8bf5ece7)))
(br 102
(br 121
(k 8 14 0x14d0af156ac85c88d17b2ad471b616f2bcb702bd1f275e10a395e15e5bb562fa2cc578d49495ac25c519b615e5bb0e15e15e7787793a6385483f854a3e23cab0cb2ca28e23d1f15e5c85796e698a68548a69725257d18715e172ab86c9495bd6b16f0b934c5f4b5982ac82d66c91a42c778578ef2e4296594b934c6c4a951c26c5796e458bb8b59161472cabc9821522f25248d172698214c1172ac8b73445f4364364af152a3840ad628e5acd30a38b7364bc8a95c4b5)
(k 7 14 0x858ce95eac94918717f067d9d5651f15e23e5c9a65582b26a9a6a385ac5a96628e33aac96b34c5645659d3025248b1532d6b199e2da42c9f0c12c62bc5dc342342bbaf2b29711771a658d5936c678ab854ae2272b29590b1af22c6ac8af5dd0b058d492e650cb71a615734ca196333c1764e8d3136176538a936d6b0db16e27417955c5499e1792e4db34c56442d7964c34caf51cef10b09f14733da108589f0cf13e4695eac8b1ad66c8dd))
(br 77
(br 110
(k 6 10 0x34c8592a17e2dc8593a1562dc27cc709f2ec2044a9b23e85b8b5976a18578e70bb50ca909caae16e6c857a866085ad6328651c2c65d8ab0cb2a450caf39ca1)
(br 108
(k 8 15 0x1160af564b588b23417ec3822c8d33cd510b0cf5ac9315327c2d4598b597614313a2863e966578a5aa61970bdafe5dad642cb6ac60a9a3e039a3e3e93233cb302f68f9913546f2e41bc4c8932d42644a8379665785c8a90991265a8af23cd339c2eeb196e2ee5ac5ac2348b33c35eb1832ed7ac6bb9432dc07d24cd317b2dc59a8e7b8a18c58e711f70d470458b92bc36c08b234af51cac96b3042bccb04595e28ccf55c34aa38b719b50c50c5fd7b5acb69ee09925454811aa68d547c4797228e28ebf9772d66085945ec5199f51c7508f5acaf34cf3)
(k 8 14 0x11e14722ca10cf1322acd3069ab25ac29c5788b33c2b24c81bcb323e6792a142165234d3304b91631a60a11bca312e2145649d36c16b3bcc12a413239ccb2d45242441a4a75645a83cc564f72349902456b524304698698f729c634bc916ac8b507885a9ee2ec8d264591771655242bc5dcf7116ac8b50f1264a10a186f5accd90b2ee0da4c81e4f11e62fc5b839c679a622cb316533a608c71570f15acbb976ac83c8799823dc5d9724a81ce3487b8d30992bc5d8b55941a57105d85daee4cb42bc8cb8a98b315e2ed8b065dc15f4caafe1650af39d7f32615eab8bb5e432e66cd32ee15eb58bb1a162c284d0af2ceab217f66c5643dcb75dc64cbfafa0b523c3c45f4d31ee3ccaf0cbb5e37ece831c91684ef5ad491f4d5)))
(br 87
(br 121
(k 8 13 0x11a2a45849c92a698c109931cb901bcb59722d65391a03791a5c92a2a4cf05b8d3564a48a385b9a6549ba05caf2166a48b7272678d32d40d310b675475e41c12744c9a60cf34cbbaf62f62f2aba16336a1ab219d59c674b7b52b58ac8bd85edbf61d6b0c3ad6bb861c6d0d32646eafaa48bc8ac96b095069204d30d32d6468b5af62b22d6498aca8e778fa5c9aa1572ce34a30ea1926316bda9a2ce1f56510b56419e42cbdab2bb8b68c38b3aae5dc7bb4216d3dd8d08d59442d6f0dfaee59d7b5ac33a644a591a5dc1bf70c6fce7234a5b1619f59cc58b398b322bd9a62f633e65a16a38194b9061d4d2725c8fa2d65dcdd2dcd9)
(br 115
(k 8 14 0xbfaf63bc1af2357b2ccb68cb8d78bd9522dc77976bb811abda8e2c634208d2cd8d5ed6b70c558a38c3ac685842cd50d517742d591875ac2b28596b3645ac559bab98ab8a6b362ceac8c3859af630eb3ad6a180de3c9492541f42d651cbd8fa594d52e41e49d0204154b91f4d512a4c85847d0724ac96b292bd8fa4c9a203ea9a689521020b3354791712e44c9392d41722864a9aa1022348f02ccd55ac344930b911e33e52cb351c7508d07d24c2d42044a9726aace0b3af6a39652b22feb588d264344b7364d3)
(k 7 14 0x469b22d4b715915950cb199e19e0d7ac66a94305d9aab996e2c62cc499b2b58364a351c16a0d356450c658bb9666356b12616a5ad9b234cf16d2862ee354d30950b5234cf2ac1722544c8d534c54a8e06f16a32266c8d33c69831ca1032d592848d16a1591f456579264364235590b5af6a492a6aa1678828e29a305591595acd12ac27cb704e8b2845b3a558658d35256b1792ee5250b0d30d32e547354ef)))
(br 119
(k 7 11 0x6043ea8e3020d355cc08abaf2a3b4218b51c79ae22e26045c4e71812aed0ad61630c151d795945b4595795dc5cc11a2544e93934ce704e9ce0e72848d3040a1234c1594053afe5944b9a63e8a392a12a609aa1821a63e9795dd59)
(br 121
(k 7 15 0x50c2dcf71a60f723461cd287054755c51d7b04a96524cbf19e28e47851d7f039d47684952e2594ac95347cd311f15355cb7a86c58b586096b62d6d0f72da15733d430b591a0b897d47d7f39c05c5a551c7d5fcd50b391e51caca96342302b597d08faf6a38a3ae223eac92a69b3e16e28c23c8f9a608f9a61a65b8fa2e24ab4a5b577)
(k 8 18 0xbb96b07056b5dd7316b2eeb196e2fe1942d636d7f0d53647d0b291a29a56436c6aad62dc5fd471f423e6aaa6e6811e2cccf3649534c1b2b58ab99e12aa9a8611a5dc715535b425c1765ad6316e0bb58cb35ec12e43d972f62d65d9520b543c6095716b2ec34e67ac6a18688991e512a2c85eccf08716b28ec58a996b58d7f1bc28e5f4b89632b2bf8bfaa68f8a38bdad628ebfac213a34a4aaee2c223e32851c28e6a9ab5c5a93421aabc9611f4678d097d18b51cac92aa584e84e8d947c274688991345aca396a18b32e478a396647c950565975f417f47cd5316b8851d1f6845f4ac86aa8ebc9611f5cd0c099138233cd911e5e48faca6982f2bf9972ae1a95fd6b304bbada73812a69aa61a6b5832d7b09530269a8e05d2e24a8498cb97b51cb591a12aac99e0b8a8e3421a6a396b734735592342b25ac8d152b18d49790995f4b597114d56452c69b423e85d8d32b24a96d39cf1)))))))
(br 102
(br 121
(br 187
(k 8 12 0x4cc51c999a2166a583449f10b2442f2525651925089c8b2a92534a315f1de15f23c7798ea5b0e1573bcbd85ba662b213ea6939266638cb8639de57d4b27451ca499d1471495ec3bd4b354b08ac8bea922965ed8b2c2a68cba722f6172a58a589b3245b41c8c95249c96a1975bc285570c92b22dea4af61975f45bd5911e9c9862d22d2c586754d6945edaf0a92f6a58274609babea66578648a90c091f4cc3546c54708fb52a68a6ac215e9c8fa5c830ca31522664e85486197a5948f2fc2fa5651f152524579ba1921926194d19d3022f45f54915316a5ed1f4cc2faa485e99211f15ebe9532a4595391f49b05f9e2179234a48872ac28cb906923e548b28be96152452ca49612f48f344d3)
(k 8 16 0x7f2860b362d0b0bf13e778b705eaae5ec9b16709f55caf85bade302bd9862ae2d665c85b3e33a4d8ab8c71573bcbd9861365ec77821650aae2ae7797b30c55cb5885ae65ed9f22dbd14d17b14309f28ebdb864ccd5065d432ae6a8bd9575357d171286a58a39570ef52d8b2de2de18555d974e42865bcd51572de7888594362d9d2bc33ece91f16b33e33e35421cb965c8b02862ae7799e509162fc59b160458b927d5726c1426a86aa66578998354cf2665086493a618594ab99d244d130432e43847cb91566a8cfa1659433cbfaa617e0d25c82e49713a5e8b293615319f51d1f2ad8b14923e55c1363e97a618354478c92724e83e83e9aa5c95e6985fcc396f2bea49590bf9a62c2a48b5b0e2d6608af55c47c57857857ae2c38af867ae21a2a9aae2b233eb5a662beb7a861712bcc58ab86093eac861cc71723055f15f0b533d5352d6d))
(br 110
(k 1 0 0x0)
(br 119
(br 177
(k 7 13 0x34c2ed0b10e1a615e858919962b2439aa15e15e176b2a7233a28c5ca9a29a5accb0565376746756f2c233a6a97952442d432dc2462caaf96b22c1165d89b146a499e142172565651a214b1f4cb04dc8d2ec2749b96e5846aa926d82e69c89bb3aac9330cf142a68afa8618130a5e465c355955dc176afb0634869d832dec395b0d0aee30e4dcb7ad635eac8bda4630ec1b3a29a5ad61524c3)
(br 172
(k 8 13 0x30c1fcbbae613e186bb94755c51ccb19d136a48186cb9492745dda70bb93a6384cd6b3025c4bc97709d0db65d734dc186c29df0cbaae5cc55d8522cb8afade8614bea9a17328446830ca1050b0a6356b1a45c9aa16e14261a72197234648618bb94b2d64ccb7b5213e5bc8b28413e9b84f93a44b3a578e694726e52c1b69b866d3730c66c26cc3342c5826d855f4bbaae16b4dc0a130d5708d2bcd513ace8be9961972fad1977296b99820c119233d7d17d0752e4d504eafa2fa579861962eea4b4e1aa30c5dc5dcc30a733d5762cd3)
(k 8 15 0x286af8c196152431cb09435ac30ea19575c452c34cb0a8e09d30e5f54d1a652d7314b1794dca68b797d4e5651730beae66d8324c11b6146c3b26172324b08be96133cd317d29a61aae34232419718e3498636c1b6349760c730c5d85d8d517d5347d3241f4348c328c9d05acd08c916f61dd330c28cd0853986919832bc1226a8b597d2c21226a9862c22b62d4d5324d3525770a595e14357d570a58bda8e578b49795947242fd9d0db61c534c30d318664818ca718660aae17352c52caf0af51d715dd8b0850f115e0c33c49d0c933a61d37064a9a5257d0d39b62fa678c334d770698af5dc5dd8758581)))
(br 177
(k 7 12 0x15334c8705255f48cd50aca9a50c57c57a72858af8d310e42cc91392d656c534a186ad235249c8d215329a6cae22d6d097d0b9ae2534ceab21366498614924467457c9b22c524c08ac8aca86116176bd8c548d9d2b608b67422d815c4a1153286524674919532fa5dd3929a51850cb318a29a4dc9190b22caf0a4a465c4b58c92d4cf)
(k 8 15 0x1875ac5e57114b362af823e6495732e6996b2f2a98c18ce9952c2b5a9232e10e19e52c42cc767c3149d6f42749b17b0ab0aba86ce93a618a5851d7b3541aa55ccf50c5254d1972165b4a1b3a19e216cea725780bf97aa990e15e3250b05789129ccf67467c47cbc9475fcb98a3a9228e5795615e55cc30bd0bfa96ce8af1725357134d5916133a2da39e0d547cd32ac60c52d2321627455cbf91f34d9d5645cc2bd9d2da6ad7130ec58a480e25785593ae28c294d6f430c6790b6755916d325810aba7228ed28b794b65c52c525235b4112284c310227c5ac918bf67455861ae2bd842ca315e6842bd6b1922be136618ab2da42cc761c30a3484f88595e6c8c51924e82ac2c23e97aa384799219d19d23caf97a33c6aa9607148ca39612bc2e42245c95e11e64a9a2b621c2bc8f8b691e558cf0ac8c923cbc986a482b2bf97a2bd3934d77)))))
(br 97
(br 172
(br 120
(k 8 15 0x15e5e89d62450d75134157624c0b2e1ced49951951aaa48fa292b681769caae306a193709997e27c578ab9de2ee60c5dd971de8793a0af4e49bade2ce1af59d3330604da1eb5850d0f59ca9b2e13359ccb96b306cf8365335ddbd0a11832da272cb8d0a868784889d17ab78cb96f3157505f8bb8e1b7ed097955ccf8abb2e19f2bc5f85e93ab39a61832ded78c1ace33e3bc54cc54dc655730cb99ebbac6ce857c57d750d32eaaba8608d2be6a8b18e7869d9758d9d0b7b3aba98a9b808d58ca16745c8c5535710a1ace2ce8797b08f17e5dd331495bcab)
(br 119
(k 8 15 0x7384ccc934c9d1a21a62e6b18a1a1e0739a6a68a6aae4e58b2e429257c126d3b2e55cd33544e45096303e9aa12268a921aa55d8b31c2ac34c34cd52c64c8a10558fa0faba96311628c639722e655c34cab8a315ea192a1a62d26a93abe855c57b1618b55d4314358c999820b198e11a344af13a325491973056f0d504c9a21971855d44cc9d28422cba850a66b989195e58c19eb1aca6a8ba97263824c57895344bb0af9ce2eab58b1aee2bcc50285651ceb184695e19d2e6508af5bc66c678bb0bb5ad5730537)
(k 8 15 0xab8859aa2f447c0b957c3749d1a24b86a8b913e458cf55c57c6898e608bb9572f61bab7946133354ab96f19e578c58a6850845a86c58b914354c2844da6e59d5709f23e14327daf09b33ecd84da6e31657a662161825b82e4b70b7275755bcd905ecc5a66bb86791f35e18b59cd50af19747d7d55cd38a482724ab1634abeaae2f65eabe2be50c47d7d17a23e3997b03ca3ed3b3e17747c67aa66982ee59cd32f6a68c106ea861562bea18d31326285ed95143234d911f3049d11f0b88c697139ad3a9a6c9751430c52545d93a1bf1bf5ec7346348f985255a75349c9a6304b902acbd13217a4a9a61565786e93a286286af982be86bd330d3a8687aa617767c314afaae16357cbb0c52bc2dcc14dce7)))
(br 187
(k 7 13 0x6c85ead63242b6918d79875ad4901363e9b2918c499e5086bd9d30e534af153272be85ac6a57d53454d391615242bc99a6e7383254d1392f2b281f44c9a22a44e8a116a0c7654d5524534e716f29a246b093926e5f4af3bc1de3746746fd6b3c4b096f5256d)
(br 192
(k 6 11 0x17b30e4cc3c4df96755c32ac38c4abe1831b654d9715334e39c5cb0e30e30a78862cd925461c254c397262abe0af8a12e4c90c6abe6286484a9a2315873bc54cdd5356316b24633c738ef0c757d37)
(k 8 15 0x57c57857c649232e465caf5342e4cb0c75949b8afa721aa1aab08a696b1233065acd504e8d261d5f31c0fa1891f48f055284c72c264a921b632ab594d18d31636c21ec59875ac684b5834da909530e16eb89b2d38d09712ed4d2e413aaf9a715f1825c88fb0e1a2a6afa1875ac364a4b06b084e4c597957ccbaa617957c6bcaf4dce70b58c9674af81b2c4a465f4afa7215361c5ccb90d0b3ab395f5341ced38364648e76a4b9abe1ce6756b50c18933cb7b3a6bcc394d17948c61d5f065d9d1836bd6b655493c42f2ab8c38c398e1bf19e43d973c56b07798e58c5db065bc1de374c718719278abe2de2a6ab96b4cc30e4c8c10878c395eb5ac20879b223e5c8d5aaeb0ae2043d611a6b5b0e55843d6b0c11ceafb160bb57d6f0b5a1e5bd5306c8931c55c55f3422aea98b78c4aae15ec38c498757cb8a460ceb12c386fd87524625675acf150d6d))))
(br 172
(br 87
(br 120
(br 184
(k 6 9 0x1ce6a8f765c2f668d7f32e18a3558b51c354a1846af618a2f56d52c5d46a8739de9b85086a9a517233a22cc51f4197354314d967462cb92354d)
(br 206
(k 8 16 0x4e4d907b8f60f645939314cf13939c6486c93213e19e19e3cb5222c27c698cb0cba864dc5dd4b2de1a432ca76a42ce7b885ac6216b794b22cd514310b176508cb0cf34c629b21aa2966593246860c2ae5d94b36460c60cbb58ce710b31c2344c9960b39322544988d364d309f1225344c9a20c4a96bc83bd4b2cec196f14b1c31e6deb2e2ee65da106254b21e59cb1b06342cba9a19752d6904da463153708d18b5a5433542ac27c992ee42c799923e8858d300fad48d2c497606f3544c97e0990cba9a27c7d2966a9963062467799713e42ca19921aa284c527450c50d231a22ce6986991a0c52340d2468910d41164884d8a71a539045a721249533c2867b8b3a461ee48ca598a34cd51a118d4e45ac9cb2e60ce71370b303e91662a9618352c9b27cbd)
(k 8 14 0x17516f354292d2a9aa38a6a961ce5ed432721721a6468c91a25bc234ab08d08d6244c855d85149624cb8d7afe59c60d433546892a172b68685cd34a30639acb96f62450d6d0991a21ce5caf23ebea2ae306a4855c9b28679850cd5196314648d142c1e6ab94b26e4f85e88f86aa9246846a1629247cb3a862f617aa49811fc6299e306166a59a314b3cc60cb395750c629ce0d4aee2f6bf8c4ada2ee62a965bcb394d27250cab0cd9a95fc59caba862469b839c67b123546246aa162faa1a9232e55d39255df)))
(br 121
(k 7 15 0xb58ab9672e6a190b29628ebd8bf8d09972f2ab9472f6698304bd865cc1386ab8608a19365ecf7354354cb0dd182648354c139c3546099e1aa2740c26a81f4612acb8972264d35f41822ae2fea59493557d31c16e28e859b22923bcd51ba1b2375395bc28e7b85fd4755c9c9330d9157354738ab99e2f63dd4750cb68638d518285852cc7182778a58bea8e18151d7b17748c6756527217f51d6734d8b)
(k 8 18 0x23d8b08f28667417d2eabb9562ee5b89b93e31c62cba9722fa1c4991f4d10c71a6628c109d1a265c1b49516532e55c31d491f4296bb9472ca28eabb16156b7891a6e6a852d7f1435ac60c9f17f51c50ca3ace2ae51cb98bfa92bd8688558bd1c3264d30cf3041a64c8bd1492ce0daa192a2742e6bb97b2c650cd194b1f43044e963614d509b2866eafa21634ca38a389f50c19f5fcceb06534225430ef51cab8305472ce998c1ac628652ca39a6f485f460a8e266bbaf630658d6562c2c65ac9b182163126315891de17f5ac9996e5da6e7384c89f04d96f31c272b795615651d8b05bd8948c2ad6b28e9b9ba3160c55bd470b327c678c484699e9b84e4a32dcd9149055a8e136c5a460b7956a4b065cc2dd630c4afa998132be99d26c5d86758b1765acab5345ccb58a396b3bc5d813ec4a464da6e24662d43354f7)))
(br 115
(k 8 16 0x364970d91969986ca1e15319750d0f1714cd7502665c4c516e598cb9366c826cd919687ac629a3646a85088fa666289b07f2143144dca194d5c44a87f0ef4cc3149958c4e9761834e427c1668f92e097326469a217d25c9905589d1264b94ea5824c9755c58c3bc264c54dc3bc62a96132a1976095314bd84aa862a6b682ec953bc5dc2ed5718b33e8fa96999820ab12a09555c255933542fa326c2afe608bc99330a62d7551c2ac59caf879ae64a8309325d5430ab0c51736a4d392a33e47c17b684952e2c5859b0ae68cf99719f2c68f98d1673157f53430a62c2245c5a76a54d0ab1a71fd931a93826144e84a932be8c597f1bd0d294332e3e8956a4c2afa30ac98b897d2a6bc9aa08fb4e5cda91472a66fcd3b2613abe982a58615930c152c64d755942ac57dcd2ce07d18acbafe2c654d654e4d3)
(br 121
(k 7 11 0x7baee2de6c860aca15736455cc117b3dc9b045936af96d05c4f71828f822ccf55d4317506a9426089d3bc2444c8b593a1435cc65d5766c4e4a98fa23e1a49515f1cd1473163e89547c12ac59731365e867c2558b734c2aae6a86c8c597955c5b43ea3e2ae4aaee2f6254c99390d552c254c1594d3)
(k 8 18 0x29a275bd067aeeb1833c4f9531fc27c314cf5c455aea19e272bb84e4cf234a98bb8c0aa62f49934c1f44e8638a314b2c65daca34c27c58d6518b2ca354d324c2743e8b1aca6586d85e5372c6d194b0b731c18258ca11a6bbae613e1a66a866cc997d34ccf0bb97609d304a30692fa354b29a66daae778688c58bdb4e34ac9aca326326698d2b463161a6beaf2316c2aae1a613a77b0206db4ee08bdafe1c15fda90b9b4ecb8274b3614b38b996723e6a81b2d393e5dc6a98a11f34c5ec8d1573bc364c562d4d09f2ee34ab286d8c58abb0ab286dae6778bb8cf65d390b59972e632ebf9a6a98b289d08d28436c558fa2e6594d50d90b78de27cdb0509de558558b31366798a9b84687d0d979434a6a9533361aa1c93547d704610a9a3e2a662d5732543055d9b50c50d735b4f7))))
(k 8 13 0xa69770b899e5ac29a67abe788469de06c91a2fabba9a52ca19b60af9a6a684d8971a633ca18a69b648cf735418ad0877877b16a68afa96b28c38648d589cafa5c44c869992af9e21e2b68db54c19754c5c46157d0d10c15f5a90d4b165e5a157d4b1975ac52d370d34e416624c5b8d097d25c4d86d8b72d65f4d304c9b614b12a3eb420fab5976afa861712a40cf69c6d96b16e599b21a12ccf118715f30ed0849b923924c8c39b61b65dd710d52e25b96b34c6846856b17d2645ad7109936cbb534e7)))))))))
(br 153
(br 166
(br 127
(br 114
(k 7 12 0x63839cd12ac2acbb05597e2ec8d0a491a214408b914a6686681b25d97e39c1425d95e0a12fc68956159354354bf08b19a6896646af61891ce5d82958931c6a9de1420a161ca515611e31c578b93642925297e0a12fc132bb95b2d65a4bb3549b17b17615a2145d8428bb5dc1ecab31c5f85d8ac90a15e1ce599566885d91f159674d919d1b29c85c8bba922bc2e51f334b7)
(br 117
(k 8 14 0x5284f9422c6618ad8be97730ea48a4ac6142b99521632e65dd492dc5a4a48a95b42d24f97314230e6182ed3f17526c0ee5097327426caf624284302c48d5986b18c5ad213e285532a415e5689893662c524b9966b68285730f630c3a6b9aee5b99215e30c214b709f33410a57ada5c803798664b0e2b209d1ecc95cca115e628264c48a930eb185dd632ea2e6d2ab21b96f5691bd5b4e705c4a965c2a44d89d1872358918115914b6a4126d4b02b98624cbba6b88bf9735d42eaad963614c50b98816f4a58deb0eb682e2508af2a45d84697e17e1764685f936b6830ca119a274468d29326282dabbb0e5fc1dc62ac65bb3a0c3ac634aac98a32222c4fada18a5b49b62cd9)
(br 115
(k 7 12 0x5b45ec4fcc397d2a4b308b2c612e3bc1f4a92dac39862b26a81162548d5ecbb0c49423125c4a91662e65acb885cada17212a2ea2bc9f5644c94217717413a5c8635591e48d6a45dc0fa4fb52b48235590f25a4b72ecc506184a9422daceaf62d632261d531763025f8bd97217b1f4234bb17b62d6d2a42da14eb98e62ee578a992e1720e62548d2ea5d85d96d24cc51710c50b1b56ce8629775c4c32dcd9)
(k 8 14 0x2d2bd84686395219a5b9a204f9860a130d7b26c22cb3046af65d8ce8be9661522cc9310a6882949310a354c7149324159354302688ea284933145242ec674b6966468c5142669e218a16b30258ca908b14630e4baf630eb685cd5b1851895b5871730a961d71314c3050b0e2c6548c531c5642b65aca92ee30e25d7b30c18730c9b14e30e5c866b16b68ce8a1316639e62ee33a5b45dd6b61cb70a90b91732353f0a92f6459766c8116508b4b0e5cc24c2e649952689862d26042bd8f05fcaf1f416e5798ab99490bdb5a4297618a33aa497315e0e6524b99aa63823c102224b717ecea9211e27c2942048d28c23cd52bc2bc3d82bcf32344f9420af2e6bf8b991a0632fe5793e5d8b48b4ac62d61162d64497e20caf0af5cc5cc770bf0af18e30e45ad65cc63d63284c3334ef))))
(br 117
(br 169
(k 7 12 0x5f4314c4b0e2ee10eb18658d909b065b22b1992c48baada0cb21c32cc91b226262c9334c32c1b3604ce98d312c396d2ea4998abf86585a4ba9524f84fada34c30c3345c98b34c8f1872d2628c585a4816742a44d8cb06495250b121b2698c52fd8f)
(k 8 15 0x2e69f8ceafe0c52bcd3aee19a79858c2b6352b19862dd8f69c564e70478b71ced3aee5c824cc31ce18f5dcba8b4b02ac8c18b4b1eb18b98c398f39c1cec7aee17e63cbf9e62ea605472e43ccc762c564285770d356c13ea48d91961b245ada1a62eec38bb8bbada30eb197367c5b4b98234c0ae25b55b0b98bf334c3ac60a927d77066ac6316b9ad2c79861815a45a57751c2d2c198715931eb98ac98f5dc4fcc7ac61165dc1a65c8cb18ac7ada739e218750cb983b8478c717218e6e95e2925faee3820c75dd9d262bf81ba67caf0b92fd770d3077996b18284c5ac6648b189d334b98c3a8619215e478b908f335771bac798628663c19aa48ba942bb8b6afe19d63c30ec79425fd5b3cc39416d34d9f17e2863958f2e450cdd39c302b48ac99a2b2648b49e22d25cc65cd28e75c4b951d7d))
(br 152
(br 115
(k 7 13 0x1632a45d89c9591722a40baae25cb165d8b6aa6628b18469165d42e57d16e122789aa12e12a7784495e24462c8d07c9722b2172b5b4e6283e45b8c6ad65f4b92a4a98234ef18a2a4f10be9722acb105bb4e2e4659aa698b68788ab34ca982bca11221a62dcb9354e5)
(k 8 16 0x5ac11618e79ad62dc61b0e55c2d6638605871495b57d2bc3022b2ce8858c361d6b2ae4e85ac5f57f2dc216c3b4e21c69cc331eb185ac292b58c793ebd99a1570cbaae5ecc395eb88bd8578c761d6b06699630d633bc2c6a48b18b19925cd8908d2c622d593c42dc564ab93609a659ee2c65d825c2e4851227baea6a8156bb81bcc90a49815acb99772ad7f149126564bf09330cf11f20af16230c1f2334c3322abad677862c578c8b0e5dc2dac5afeb5953033454ad6564af67435ebb8bb99730eb58c097b2eabfa9209b5eccf85789b61c5ac6a9755fca999618b3343255347c62c6685acf92ee15e6697217f2ee64aa61922fcf11770cd5acd555cf334c196d381e2c398f2ac3bc638d369cc5ad60ab18b26cc70ab34d7706986ab3aac8b5996172c897551c1366584996d34c5b4ab54ce5))
(br 172
(br 92
(br 197
(k 7 13 0x754e08ad0ef216e696d05989739c578579e60c539c24cd30d330cbb0f331c39cd90598d339ce52543cc03e95ebbb1e3dcd30d33c47289f90b0bba3e6983e95e11f34c5791a2ea629ce558a58f6ac619abd873da95a4ba88fb1a2f6c0ae21ca27e63c930f3079b1e6995e0d51ee578c31a531e4f8bf3643cc31d0b0f92ee314d30ef30c5b4bf55c2ee5b4f347db3)
(k 8 12 0x8f863cbb39c5d4d91833dcb68b19c1166315850a198331e779771473dc2ee698d295e5d4e75cc1835cc5ac4f8cb614c68c294363c12ec29433dcd570c1433dc50caf0d133417756d1f11f50cd33cc11ec7851caf50c509de0d50d550c5ec9534c2ed6313a738d28b314231ea1839d7717563cabb8214363d6d3957d0ab2e26d4bb8dab1e56c58cbb87293f13a508659af23427c7398d13a62839d3f2cd850c518555cc7ada18a36463d6d2e6a19e223e27e34a7386984f9b2bb8508c563d850cb1ce63cef1472d630c27d7765c2ee738d916b2fac785d8f70e72ee698d95c543061845b3ec786e59f27c18134ce747c27d775cda7))
(br 87
(k 8 14 0x1865dc5dcab9e60c2af65d5c104a9711c1674615cc50c39d771772aecb8b9b3ab49aa1730c5184b4943354ab0f30b896b0e75cc7b91a2e630aab8c7ad6e08b998d18f58c2b5753945cc2358f5a4d570c3cc5ec2ea798c25a4d5069aee1e655c2844498651cef1f26686387b9aa2ac669a20d1132699ce03c9aa698bb09f3346384e9432acdd0cdb3a0e750d8f0cbb922865599d51c42c274264d539c39c4a96e0d299f112a19a2284ab13919f132e496934aceaee72afa2161a6798618f75dc4f8698d11b239c39ce523c614da8dd0c934c738d90e73941a6798a619a37452ce52d209f3bc738f73159d0f91ba18a738619b2394952740bb39c8d19d70455c9fad21e639c7793e17730c65cf31df2e273af62ee216bd9ca3dcd50448729ba698454c51ba143374e51a22f6699ce19234c6e9e6136314f72ad8b)
(k 8 14 0x34cd10629ce12a3743bcc934c9d0cf89747c264bb1751a66e9561de25c5d9aa181274d906a9de5dc8f98e11e27c67d7704eaae5f81b251822d7b235bd05691a11a6888b0bb91e3b9a60d518a3459d5a45f4b4ac6c79e21aa0b183b9a6618ab23c30c2d26a9a65f85cca390b22c9f07718e27d3f3c42dc559ba08f91e23e559a617e6a8c70ab62c5a4c698111f2b6be85fb165ecc293a2d660cbd8b49aa9f9e60f130c3cc3c4c309d27d570619e2658618618a3846986459e24fc5f49d28431a614610cb5a4469aa10b55cc70ab861b3a33ac0861ae627c6962cef0d319615632d4714721c30aab97342c32cb7394cd)))
(br 177
(br 97
(k 7 11 0x34caf16e6e8b49aa19165d5317218a2a68f863cd397217ea99b22fa5d83149d2bce70beaee3665dc5dcc91772f65b56b2fc5b4688739161621bc4d8a918a5f82a4bf2842fc3b8c93358f3c461cc18e70c3b1630e788738bb19134cb95ac0c89a673972d38478cd06a56927466b163166bc3257d16d31631569169192669e20cd352b49aa0c505d8eea19a60c89cebe9e25cb1e2e6644c39a731cef)
(k 8 15 0xef0659aa69d6b17d23ebb8b48629de638578cb14a3c43bc528a91b26386396e17e142658d93550b10b08734d530d91de0c7b0e6a97d5ac3226984398a1e235272adaa985b86c9a6bb86285ec6f16e6c91f07f17d3c4cb15e1521fc2a4d92da3545acc798a1b235462ae22da3557d2ec1f2c58c387cb22d397d23e54c62c628c88c689716b2eda92faa18b697d18b1bc21d4323c54cbea3ec78a996b14315ebeaee34e5b9a67382ee4785796b62c39cc534c39c2d6739914fcbf9761ce5b80de728f15fccb13f08f3940de72b16638478a12fc35ebf98106f55c5b82dda75cc32c5f4bb39cef42cb9))
(br 102
(k 8 14 0x1e223c6a8a98f11ba4e8c70598bf157156479e247cd30234ab34c6a95e17e1aa15617b5f4c69693556b2bc5b85798e18627c62caf2d22fc6393a17e0c08fab595e15e33a52468ad215ec08c89491dc8f0af0692fd5715731a1495f5811572a6c88be8d10c954d6947cd33cc166858c795631c292be96e0c72c42bcab5a4e505588f8a491e6985288f0c3324af5f447cc58d92e46382dda92d2156a498b3943941928f823d490c95a48908f992c88cb34d5318f0ab91e13e2dc324c3216c3afa0b1674629870c362cc73bc684588588d216208519658ad6162408a194a27d490b105ac6930c2c4f313ea48851691666591218f5a432cab13e5c823c9f987166a48853243cc294c78bf192c38644c74fcd93c56d)
(k 7 14 0x892f62922bc54d81152568c50d31e631c31caf34431ea99b213e0b11a2a4b1e0f222c49837818a3388b63d8717e6c8459962d637a6458f19155c1f4469b269b7e29218f1bd67cbd8fa698cb5f4f10d11b22d62d6458314558ce18a0fa54916c78a508b14a26454afa788398d31e2171694a912e1a6ba97223e5d8af39c2acdd)))))))
(br 172
(br 190
(br 105
(br 199
(k 8 15 0x9d33a4e4cd0ab54c4d8518b913a13aa489323e6182f6db99f30c2ed570d52e4354ce99a33a624af0e70b395662caf1571cec2a721562ec6d4e0b16baaee17b5dc5d5470cd55c186abb3a2e615e24d8b4e41724e58b11f26c758ce99aa994e0dd66455d470ab1766757519a1eea99ea17e2a64791517606193a2e58b11e59d3930458c2ecf533e33ebb8a38669e64d8eb0ad095354b897504b9ce608cf9564e4b90b1878aae4780ee568cd1827a82b4f52e47c8dd2ec1825c8ab1e26885d49c9722f4e71571a213a738bb3bcc306e9755dc6186a8739561aaca8449724b855a2a2f62b46199d33430c738ab0ab2e5392bd43)
(k 8 15 0x199286a38a397e0d495619931255a864e4c095e69c60452c6653930257b3abb8578e718617ebbaae10e2ee5e83ac4d97a798c30b39e63168582e4e7181624724272bd956a18c093934aab8558c0a92ba81e65e8ad4e466b3abb850dc91732865599d51caf6bc0e71cac499d0e75d461aee42c674a19e63162f6a183557955ccea8e0d151cbf055ace1823942e4ba956bb8a587297562cb38305572ea6757751c8f67c6cc2bd8b062d5735410e6aae65eccda8e09d1471f4b939c619de0b93c4ba9811433342cc2f4ab0d50ab50c4e9752e4e70d3972498b70bb1ce6181862e457aae56d9b14369c19aa198933a17aba9570cd605773cc1127a86a97219d3cccd1ce136224c354d1f))
(br 133
(k 7 13 0x37a668508af1966085c8619aa0bf58ccd3c4172304d10b92ec344c714328e2da5e44daae14363d63334ef0c10c11726a84e95e344e71630bb30c639ba1aa2e42bc5b8344b92accb05d92a0af5d46a97215e6089d1ba738659360871de658304cb2bca516f09c94abb81bca52e4c70c70c12dc5cc6a9960a532cab334e5)
(br 119
(k 8 13 0x182658668688e56246a8e73fc28c63b360a4ade5ccff2dc58c2fd6f19d18e5d5731ce0c75bd9b0b9182ab9860d50a531c304c355c3fc60ade0cdaae6a95e0cb15e524c0b7a669e633a326382ba8668d56753760c35431a688cb1aa26e136ab99d334c3060992334334d53fc32e608669a232c6a8af3cc2bce705ec9f334334334c133a5cc2e4e730d390d50619466886197639c334689e6a1b1e0c13542dccd07c89f334a30608af324eb09f0cd3544546695e13e608e732d47)
(br 161
(k 8 16 0x688fe25c3cd573045dc7397633239cba9d63dc60c1aa5d8b70e73ac619730bb0b4982738cc989394ab0c31a5332d4b3abb8bb8c355c3ad470bb9861927584b82acdd1aa5d855a72738374c1192334f36bcaf01d65c8af5dcc30bb9d6a386a8d10f530c35466c68986ab9e6cf830c66aee04b9152bc669aa344f30bb39d1f04f86a9821aa27ccd2bc6882bccd18222a1bd65ccd354172374354cd3d4bb1751e6688b19e26185b8c30970c13346e93e7582acc102ad39374af0b71821ea2e42dcaf354bb0af344274c339d8f)
(k 8 14 0x2aedf827dbf1cebb8758f32eeb78cc8ceade64cff0609ce1eebb8f367c0bb664c0b1e3321bac0aee1d6c980eeba9d62ee624e51aab787299a0b9aee7287299639c15e5bca12ce6ea720c70cd2bd770ba95ec78618bb95eb781427f9ca18e79861850b1e0a15bc578bd5dceb05daee73b2e09d1822ec579921d6638d51cec4a6e15e1772bc2bce50f33343742bd7719a75b4aa396e1660e74e45ccc79ca0ff3942b4cd524b75ec16e4b82ecc79fe32ce50f718e2f65d9ea189304f30a98a11320c75dce5192c49e21aa668bb8cc867c9d31ec48af18931eba8c132451ccb0c118f2dccd3ac63c15e509af5ec2fc37ebb95ece8ab854d9d63d6d3749b)))))
(br 182
(br 165
(k 7 11 0x394ff02acd118a1a25e9fece8ce9e618a1ce7f86cb1232c6996f47c39c0d347d5315339d9d65c5bc31d890659722bce70e727c5bd5355c6643324f833acc95662caf6fc3cd6f1a91a967c08d67cd11b203c9cede98a15e67ccd6743446c827cc139d933fd77)
(br 185
(k 6 11 0x18662c62ce763c37a738e53163dd77075b1e47ccf860aee17563cbbb165c8c7873a3e624f113131c2ad6f1310ab624ff)
(br 180
(k 7 13 0xce82ecd31e239d1f5dc6747985b9bf63cc190b18331e1c72bc5c8ff5ece74fc18e7985c9ce30d57039d772fc17a618bf04b9a230c629ce0cd6f4d30bf3dc6cc7589897e26c62996c784b8dd1973c41566999733425c32c5c9e273a3e0609967585e9cab78664c79a22fc63c6fcf119d334d31ca1822e4e755d53)
(k 8 14 0x156c78bd50c1a6a1a3e292326c788f82ac8fad6a4830d7b17b0c36658f0ab62d432b4216c28d98f163cc5aae3662ac5e9cef68b5861ace21639c3349f186788df85795742c6198e2161cac1ade21632673b163060bb05d91a2f58339d3f073a7e4f9fe15e39478aeece8c58aba16316b588f88f878b3a9fb060d991a294f1132214e704fa7e0c54fce73fc2f6df84fd9d60d6f0f15ddc513f32e30663855b1e326c585ace71867f865ade33236a5caeeba831d7517766434c66577073a3e7886fc2bdbd664304558f115ebdb1ea18c984f97731cc58f155c62431a31a69a3e312675bd65ccc9753260c539c798ba822cf112e335bd30c5d4eb0d492e31a669a61a67bb1ea98578759821fe7297b5bd9b))))
(br 198
(br 155
(k 8 13 0xe70e70bbb1e6e98528430c738eb0e7354694694af3942bccd6745bc6043358f2decbaf20bd0c313e7a8f73546e865cc33ac4fcb5827261aee176b59530bb17254c5dd393059739c272578cd1ee09f3c4c30bf15e63c39cbbb3a75b666285c4b79865ac334b796b35433ac196b0cd05099ace98657819a6756f30c6a9ea13e3e42c666986c084e8186ce97931e5c4ba9832c662976739de16e0b5875aa6ce878860b3a18f24dd55e43c56339cc518e04e9e261833a789865e8af0bb0bb93e579ce13e3dcf535589)
(br 165
(k 7 11 0xc085c85cb4e17965d5347c33a0f36bc6a4cb9cecc8698e71dd67479b16bb95e3bc1a20c52ece75ecd28bcb127f81127a8c29ce1ce5789f5dc34cf306a8d35dcc5af20bbb12628ef3fd9f07a9fe1aa3ccef07fb1254cc515365d6f)
(br 161
(k 8 14 0x11f6bc6547296939c6743751f1cecd86086e9e617a17731e5d9393d4d304398a3042ecc31690c13746895e1ea30c579a67382ee79a3e668668c58a539ce52ac23e688bb8334ab33611f5dcc30cd5acf534c2ec1d54e4c53ca5e4c117a34e1825d93934c182b4864cd498a34daf274e71a934e17b6a4695a739c728bc9a23358f2e40699eabbb3e33a2e439c5c85595a12a5e9a61de1af59c45986688e50ef19b30ccd63c19a3cc4c89334c172628d339d1f3c41ee578e505095e668508c31721723947795ec78334f317b34c2e4f747c5ac59c23c4f8af5dc17b34da51632f64b99b63cc31a719a304f33d425c58cbb1a62bc63c2ecf56542ee5785da7eb48d29ca09534c2ecbc8d3234b939cd5)
(br 159
(k 8 13 0x1752de30a42d7b0df9fec596708aaea1b36156b2de0ab6cd8b18b1d642c6755b65c6cc614ff5ed9b072864cb934ec58af1febd86a98b58c2e5670ff08d2e45ad8b66ce70728d51e63bd9d36619d2bd0b0d9b1602adb72ec66b6642d9d0c5a16316d9b0ab58c08d51fe5bd895a43121d64f98e1cec5834da70b395ab58e72e456c2e58533a1ce2d657b1633a4d8234e717b34c34cf33d43bc674f31ea669aa0ad9766a8688d53bc7585e98f2f6728b598517a5ece73fda5)
(k 8 14 0x619de668dd5bc56c1ce69daf6141a6cd9af62d7706057732e63c73b5ebd8738c797716ecb8bb9af316698665775ed670e70e76bcc781e2334758f75e41ced7aee6291f6cc32c6cd8f1a71ce8f9a635e18631c7b8d79d61ee32c6e8d79d64b98a0cb1fe30c7584b982629ce35e0f1302ce87999a26d1f34c3ac08b62d1f2d66996f66d9719716f23eb38b7b362de068adebc967136ce91f6bc6bc2c6304c51d67387f8116629e2618f735425cd109b3958f1672ee2eed7866d9d35259c59daf63cd3625530c785dcf131646856cb3b1e42cad34c31659cab375a5)))))
(br 186
(br 110
(k 7 13 0x34c5b85faee13a738b7aa627c1ec34c5dc7b2ac3149f0cdade5b83158b0b732e9b9ce31634c4fcb79567c82ac9109f284638d309f1968a8b48f92ecb79aa5784dc638ab28465451953314bd90b0ab50ca505ea8630418f2ad432ec6386a9a91f2699ea1aa31ec589b96e16e4dcb7b2e316bd84f93642c5bc5598a12e34cb7aa613e13e2bcab1690bb654d550cc3)
(br 94
(k 8 16 0x1fe5d8b9a7226ebc8bc87f856cff704989792dc3dd431532ee698fa1825dccb87f9795ec524a398f26e26ebc88fae6304bb96e18e54cbb8c134c1e68a83e97664d436d41aa2bc9c9ee36623e1fd9722a738b99793acc5097063c5ba2a699813cc34ca982ad8f2dc31cff3941a6799a23127595a1aa18ecd86a9fe15e7384dcaf5dc1b2cd8d28c75dceb0eb09104e4915dcbb39c6889c86113a3e4d93142245d9812a615363d3934c1ca558c985dc9f2ecd518f4e5436741426a86086ccf319b754d9624176738739b23ac364c309b51c3ad530738ff18631ea99d62ec639426286a8d93e41b23047b8bb3546946a9ce3ad430689fe34e4dc304739fe6c85785d9fe1ee5c9aa5bc3fc2c673a6e312b79d65b8d386948b16e12e5c9aa0bb7558b2a61829c86045d93a54cf934dcd)
(k 8 15 0xc30970b71f226ebb85b93e2722e64dcb730d972861e6859b216e32613934ed189baee5d8d9314659ce30208163d390b72726c9a609c95e24cd93941867790b0ff2de4dcb496e34c1fec998a1a60f2314e71ca5d9aa2f264c63d3907707cb1e9cb9a216b798232615334c638578d3354f30b89aa1aa31da70c14dc7f9de31e2ae5c9370b7156639531493fce517718618aa99d609c982618b718154c244314c71690f518448b4a34a5783c9a62ecd51533ac42c354114af2dc42ccb1a67281a4af0d330cd1674ad)))
(br 194
(br 110
(k 7 11 0x30c2ec8a95e13a37a0c558d974dc19ab4b1609d605a76745a4bd8c70af35465d371c59510b34a1a61825ba3e13f5ec858c70c1354a10ab18642d8b061b4e19a6044dcbb5ac28e67d990d311a42d8b26e1766aae6e084e469ae658c34e55af642ca304dd57302ce89bac617336e4e91535469d7b655cd)
(br 102
(k 8 16 0x15a2dc2b4c313e1ca558c21a60d23e427cb92b5792721737d44e44e5376cc55b2a34e52c228bca6e608b99770c79deb48b70c5ad2cb8c5a162162dce50cb04fb4a5a5cf0e51fe9c95e0eb2dc6a86a9de42d3f1821e630c2ac569393c470c52da71966a9a60c3316c783bd393fcbb89ca16b1b3a0ef1aa9b8bdb4e34a31469aee42c0cdb2ece9fe2e6d38ce9974dc1e66c94716363c8f9732ae29c9b9aa306216b1a72ca8705370b9b1e59cab855cb19de9bb2a61866cef13730c858d39a6186758558f91c427c3ac18e5089f3bd370d32ad9d05accb5ec47c579a61867789fa166a8c2de858dc33165ec9b81aab5a7e34c1aa8f847cab4fd7b69c5ec9b8bdb4e60851c354f37241aa85ae21aa608c30f32164faae1376f4cf8deb021022443548d69431e6190b58c1814fc4dd575adc167455c58d8f4e5cd)
(br 206
(k 8 14 0x5f90b09b2ec3c4b190b30c64ccc8c99634dc665a52dc6642446cb7a694c50f132c34a788d91826987f8788bb326de94b3321e2704551bd0aab48308997b43fc6c8f11ee122698c315ed29aa15611634c1cc52c612bc2bcbb0af244d50bb0e67581325d9aa7f9ca0bb1ee0c2e09aa30442c6a9690991aa5a4c33c47583c475b4a6584d86a8c72dc2725b95e0bb3550b05d9aa7f9ca5685a433ec585adaf0ef5cd992d2609a60c09324e4e718b34c1f2698bb97339c624bba96e08164f110b05d39d8b1feb498a16325c788b99634e4336ca8cab66099315c1216c0862a966c85ac32d9537aab87f83fdaf6542ed3758c3c46bcbb664216ca8ff64c5dcb9b820af184a38f11c36556916952cd51770af34c738ef09b3fc4e50b05da6e5a4b73949d)
(k 6 10 0x1e23547f86a94969c355370b996e1de31c2967795e3dcd50c33c40d5394af1472165dcb9186698a3864aee0c92dc629fe2ee31c9f186758c20c49d6142468f9182f69c11720698f13bc7b91a2e655dc1355cd))))
(k 7 12 0xf1179354314c4aa63065cc2ced7b122e6cdb6a10a1e21e2bd8e73542445ccf106a95e6c96f6245bceb1732de9cb9a1e636a5e4b9855cf32de34e5bcc59735edcd3549c850c779aa5bcc309c9d6395533345bc2accd136354758c3143214dd))))))
(br 156
(k 8 13 0xb48628669a65e58f3021811ce528bb81863acc539d690bc9ea698d58f716934c66b02c7b1a1632d2d996f0c6af20cd1a61d6334c565d6963d950bd01bc9302ad8b23d8f09d17f2f48734cf5015a4587aace17a7c8bf34d8f2de61866cd7b660fa374568c5056982c4b1e75aea026cd90bd39575624ff0d797f1a65bceb1fe18f3ac698c59571630bd3ac8732ebf8ff6cc17f32c549d626263c0eb58c872aebf9a631e618ff6241a666832ce558c58ce742d7d)
(br 164
(br 163
(k 8 14 0x3022ee63ceb1feba833e1a6deafa2fa0d55f4d365430269aea7a83557d0be99d604d30d53325bc34d7d6141a65e869992395754c40d9674be97e2fa779feb58988b7b3a5dc61466b2a1a6c086a96f5d40e75dc6a8699e62f2659eabeaae1aa2fa16a6a9a61a63246e8caaea302568cd0cd18f32ea996f674eb01e2d6985274d505b9a65685687baea64869834c72b3a6a97a30a66815e6686a8cd34cf31e20cd674ef1ce0c9162569750bd674eb5f5311750d31560b515a69b8a0f75dcd50a90549a655aeabe9ea1923340b13bcbd99a2f4728d1674695753fd69)
(br 181
(br 127
(k 8 13 0x1de09d04d93a5d9aa11a6cb3a0c7394ad06a8459e6bd8e50589ca364b702e98669c30d7b0ad2ecef3343c42f6cc8e52ec354c706246ab52654e50e5334394e72dc334a90c30c33341cab7866afe5d822c5798615e638e561cef5f43443541626a85eb12728e72ec3bc2b4624bbafa2f4e50911363bcd531c17a5b99d365750395734fc394d28cd224382be8d28798c31665f4cd7a5870704ef2b4ce8f10d131c5cc5dcd12ec7382ac5d95a2f4669ca30e30c5ccbb365bd0cd9b21a2728cd99a0cd3957d1990cd5f5875ed6d)
(br 122
(k 7 15 0x34e664d30cd1aa2b4ef0d515abd8dd07b85eb7ae287795a1431de332699690f161c9d08f334d55f41a617f1ce31d991a64e8bf8ccb3ef68bf8bf9a2deafa37a2d4274deb0e2dec2b5a386cab121ba1323557d18767c6bccf995625a51811ba1762aca9858b0245850c61daf2bc2ecc09debe8a18ef5bc3cc558e71dec9aea0cd17d34c8f0c79a631e5797f2ac30c588bd1562eebc98e54d6d)
(k 8 13 0xd316932a6a8d918504eb2a32a4688058f5a59d3c46e8374ab0ef31c5dcc782345ab3a7782c59d15a11ec4b0e32a5f9e231ea9ada077b0a5b8b489b8f12dec29861e61cac28a99a61a6047b0e6a9e61a62dce55f5770ce9861a615a61b5a1ca16279877986be8ca8bfafa1cace9560d35f5535b4cd0be97b33433415e669aa19a3557d34c354c70bd0d561430a624699aace8cfada17f34c32cc4b0ebe867c2ac64ada69985334f106584e8c71a611a5ab3a2debe9aa05bb0ed88b7985061b0a2dcd5674b68c38b718730d7d334ef05b4f12fa5e82ed9d0bb5f4d539c1562c4d509b16e568638cb1a60ad13a5b869956c28d396f2f2d08a988ab32156f6b12ce864c5b97aba813a5b9a73542acf10c711664c5b97a312a9b2a1871a63346395654d6d39531)))
(k 8 15 0x15b0d55dd7d2c618f3ac7f8759b23027a8e55d41ceba8c48c4b1e3fd9d0c49d63741a2c48cb9d6c38759ee0c93ad755f4a916f42c0c358d9517d5dc17755cf55fc32ac786a58f58c5dd7d67417d63c5e57f3ac2fe75b023027aaea0d52aebe99a69855db30cb1861ba758659ca186688ba843b3a69b1e1d66481b24d9860ab30cb50bcb1e7a831d7f17e5bceb66c3c4324eb1b218e729fe31e31eb18e50871925fcd33342fe758689fe3343fc8b09b0eb29426cff394334bf9a6a58132c99d63447b8dd03f9d61d6de8dd2b45a8c7875afe698b78698bf9d6d9b120b534d9d0eb0ff26ce50b11020ab64c7297f2ae5686488734ccd5f56d)))
(br 163
(k 8 16 0xc98bd355956b43dc3487799a2f4334c1075ade35a6a95332c22a5895315669b3a1ab3ac648758c930409d674ef32c738bf87a8bd67417edf8af34a5685f8739de609a60ef63c2bd9d077ad66584e8698d2304f505c95e739aabe83ac2acd319616a304578d31ee6647c9aace81a6c295a2f4614354ef335bd35a0cd6741de6699d355a505bd692f595060ad23163bccf9a6172304a99d633a304e70ef077ad219a7cb566642e4e71ee2d239da53557d5c46047a8be9d6394738c9856b4a6a8ceaae1575e4167604d33e4bd0eb5bc22a5f4549a6314658d51823956b1ad1fe33a09d15e8a84eb26d68c997a6a86a85e9a63d46582bcd339d7d5a575)
(k 8 14 0x1ce2fa6a8778c31753d430d8f1752da5f4e71852ea3121a6ccadaabad652c65c65c69b3a0c79aa32c54b120c139d0b0c491f2fc65d9d34d7d03150b32e624e71ca33a2cec49a6c6818ac69ce33a698c699d3ac6747388f9a642d7d5c431c558644ab1bd5fc5fd570de91f2f4334bfaae7985e8be9e65f8499ee1261265e8ab394d30870bd654136c795617d5fcd30e53dc5acf332c2fa2fa65afe33a32d6f0bd19332c32d9d0cb6258f3ac1d62d4c50c52fc156628ff17e6088f8e7b5655c16233a40ad2156c499163ccb16734ce75b553))))))
(br 181
(br 162
(br 105
(br 102
(br 122
(k 7 13 0x1471871472bcbf8479472b629d9f0bb0bb3441f4c398f29c5655b0d16350f2ac2e42d48d18f2ac224af09b56cf3044aca23c2b49f8a988d23c2b4a91f4689b615a1f22242bc8d10f244674a91f41f4a391e16511ad0846ab2688d988f2c661c8b0dd2ee5396e13619754c8f15e0af2248d1532742344487c8891f4a715311a549860e230c468910b522423c598c0936458d297d29ccf)
(br 101
(k 6 13 0x16200faadafe51c8d1fc4d8871472bcab04695e2d453a1628e28e7783f90e2fc0fe3e8bd83eb3ea395e7982bc03e95e58c8d5ec4e8fe29d7f15b1976bd8705d95ec78cb8e543cb7)
(k 8 13 0x5f8b117217e23ca90c32b45e4cb94e2b214ebc8d895ab285d8988871b65386d91e0a923433cb11793cc439162f22242b4bd8893bc4798615a2ac2c49b04d9e623c55ccf22c33cc30b997d30e7294e0b11724d84d9860fa4c4bc94e2f216336c7d2b4ef59433cb51dc0b336c7d046ab6b08cf0a911a2ac710ab19e568cf8ef17e16a679aa2c621ebb96e1662dc55861845912568778bb2045a86a87129c204a90cf09f96e728224cf3bc674dd2c4770b11972f26a86e5796c4b08e09972f256830ca719d2cc23c5395ab28d2a48618a908d0678c3234a7152bd81dcc321614e678f30772dc890cf0449de61aca17626c1c4dd1e611a2ac2357b112a3879a161e6224870a9112354c31491f22245eca917b1ca5c96e3e8ca8ab1622dcd10408478f951cf32d4af)))
(br 120
(k 8 14 0x588bf96d264548da1521326c8b11a12e4b885486a9621772a4224b11aa5786a457aea5c85785cb720cb2bc2bd575e4990a4b3e33ac3873ac6bfafa3e82646d6345b4688269623545fcd904dafe1975f439adcb425b462c5ed3117d704b6b02392b88735b934ab08499b25c8d086fdcd2e5591f54d0acac25342c2e6b2a0619521165c8b0b1ae6ae21723656d07a95e63c264e2adabc8254991610ab09f936598c315eac9aa344588b695209b2c4578264af2a4264d15e59d2340af5c48d1b907989355c7ab421562da59cb16043d43d5b905d604c31b916d23ca1ae25c85ccab97217f59ccb17f3d459cc3061ace5ecaf05c8af5cc32c67c9355c5fd9d0cf9567aafabc8468bf8b93cc23c6595615e618df97908d132ce8cf98649ab2302156bc8bc98633a5e5590bc9e62f2558c35f424cb1524ad)
(br 93
(br 210
(k 8 15 0x6880f25c89a1ce1865c8a91a2364955341351d11d2d42fc1ee16a738e62dabb9722b25245c8d52440e73546ca9a32c9b0cb0b939c8702cd671f24c95e0c13bcc323419e5c9770933bc4d8c32b40631e44a9860c33542bcd91521591e44895a1aa538d12345a810e9f85595e2dc2ee6356723c8d06d91a269321aa2640c359d8d2346d3d42e426456846891354f505c9b624cef026d3f13f2645c81ccb3102579aa2a4e708f04c9ce2dc30c1cc9367c24cb3aae579b23e8548c306191a398ab0a1a926a8810a49aa3e833cc31b224422ca93e4dd)
(br 190
(k 7 12 0x534b91866545241cea48d3af2cf98d0b69ceb18d8acabf86757903eac67a85f8bca1e58c5b57b594216b195e16219ebd858b3e5d4c09930cf15e72a92bb8b6843c4c97230c67caf39c1f2cf9ba1ba1995dccb98d19eed86a58d32e5e59f3d419e7a9ee2ca3d46fcaf0af6bc39d9f17ebdace1de36c3babc8ccb2eb985b4b939c2bd0b0478c32245a99e32e1bd725a132a3de5dd9904797233d9370557)
(br 185
(k 7 14 0x3bc31a1f24487c9676f46595e2861821f246af277b3e143044b7e5798b0cebba31ae08af5e4b38bf67d8f02bb2ebf8cf97f3dc14e618dd18d19931a5b97f3d430c931b61865c86a86a98d29c608cb829c5d132c6972172659ce8785c86cd995943d55b3162bc172558af03d49914e6d90e04a8e63a62bcb32645396539c4c4b76353f04386d8ef15d9708d19d2b464d1d5e557)
(k 8 15 0x2e42e4679ea56864d7916519f32618660ab2182bcb3a0ad152264f51825958d23431a65cd55342dc3e4c33741cd2eacc95706eaeaa4833d59674524acb2acb8ccac20b908b33c2e4c332acbae2604354ce816e3ea8633ab3aea2ea675951755345348e8dd5c453459df90ad21616ebd86e8ba54b02d0826cd91de39a7c832c30d57292568349eade82ced98cab2e5eddb1a74741ead38b727427446ab211a858ac97f21616a678e52b59d5e417b5e42c5c16f407aa1e3dd9927e55c52426ddb186bd91ace80fa6c9b95ecbaa9a6045e42f24689b675930e708d3651d595af))))
(br 138
(k 8 16 0x3442f24d81f4a18b9ace23cc79722f24d9260cf26d491966a8568af0791965a8b106dafe688a3831aa19795ccc09261aa584568c9af2b285583e9aa6597208d08f2b565304ef1b217f27e5c8bc95a172564bcaca28e17229d87049ae6cf95e0b92f2778af32c2d4588c995aa48438ac833c936645ed795944c4b39966083e8af18f1875fc5794e17947414e579cd5343426054d2c2b697205788f534b925423c579860a923c678a187d2bc9b364f304c8bf95ebb859ac2186608a98c12544e80fa4c95e1326089d2c43444c96a0b30c129d1d04c96657827e4c96627e5a8af1624d81bf2cece97d264b316e1b91e4b51492c47d3542d430ca70d11525785792a0fa598598a912a2bc1329f96a4d9b2738548659361366c8538a92bc0ad6059d52426ccf18730cdd)
(br 57
(br 210
(br 191
(k 6 14 0x33ae19a13926fc36565087b865ed7904cb86c682658d5cc70c59428e57b5e3e8d4b161b22e5670c0b3ebc9e61aa0fa2b4d10e7264db1651a21726a84d9b27b859da12b66e8bc8dface2cead8a4979594f5)
(k 8 14 0x7c8abaee2b45858742caf1ee0f92fa2fd57326a38172b3823cb955c930dd19d16d167584b91ef7058728e1c136436429cf32e4704dd5dce18d79a330e2f2ce97309359d572bdbf0b39261b2618db0932342f25dca70e70b918d172b3926df8c58ceaf21b25dd6751c0e71f4d50d5196132599b28595e12615e798ab1b639c5c8fe12a1724c8db1861ea4383b9433262aed19260faca8dc86c8f92bc24ca39ce12651cf5193136ab8c3a924691ecf86087a95a16e6e8b50b096561c594a3af662c136738f515ec691a1a15b4665650a6b52c683d4c69322b46eb02e083451d1aa3759516531a1675956d0c59eeb981f54d60459c5847d18d09962d4d39c50cb38c09ee56846846ada7a9729f85c85c85c9327383448d3d42e43d457932244d508d2a41aa264b68bc91a7395b2d42dc549ba16e30c6e8db2b50f))
(br 192
(k 8 15 0x2b58d1ba0cfa3a30cbbb821ad2d4534b69722da6c995332b283e46ea7e858172c5b665fda161c30e187264e52bc1675ecaf30e5c8df9671ee42c62d4767c2cae082e57756c3dce0b163425956d43d7d1c7068cb94fcabb7e61c6345fb3e18d4fcaf17943c6357f1ad0d9474be8d899d63439468a9a13a63415e7c9526e82bce51ea56b8230e8596d5cc59cb284fce50fe5fdbf0f90cb2c45fd653dc5fc534b932a33a72a8e1ca5fc8eaf215e4fc3946fcf317f39c7f5ec35a1f2a6a8e16a2b462d7d29ab2b820af36472823dcd17d0d95347d2e4568dd42daf)
(k 7 12 0x59ca495b28ecf856cd0b0ebf8674c59a15d4caa7e1f26e43d5730a739c39d4943c13f6357318b6bc634bdafe17728ecf8bf15743cc68cfafe33ebd8bfac6beb920ad2fa8596d01b25ab5ea3861ce50f91b25ab7e1b624cd106b0e54c4a72fc61cab8c38b3972394675b931ab28585872da738ad8b2adab9a7e16e0b5172738fe1676cc9318b36653816a7a9266fc2b4e50f52e56d15730e59d5b43d93)))
(br 84
(br 192
(k 6 11 0x558a709d1ba8582acaf51c2b4b90c333c172738f51b2186498bdaf210ea3b4e1321bc2bcb707d0de4d87790f24ccb07d11e12a5c96d15a13621cdd1743e4ad91d030c5d3e44cb3a1f25e56d0f52b4b5)
(k 8 17 0x6e45d4b69b22c67ab4227e43ccf9b910f2ce65b622b66840c31cec399f5cc33eb698736465a9a65439c2e45a8cb61c31a879ea2ce32c7ab3e58c3d57b5f427eb39972c65ec56ca38cf67d756a4654be8be987685490c70ce9ce3d459cd9292cf85ccdcb1a0ad6359d3621eacfa1e31e67d7b5e42e26e85b57133a7c8608ad9ea2dace82bcdd535a900fa5789b186b8a9a6741a965d4d3422656d3642b67a82e6b39ea6759f07a95a304ceaae37255d7b5e443c65c619795b46857d525a504ca92674a681b2b6a9a19d524a39715f42b4d899d5e59f06e8f543d8d1713722fa5e5495ec6945257d2e2674ca88e88795a5f57955c62c6956d14d132c6a7e1ba5f4374cf2162e22f2dcb2eb1b921a23746589307d13a2b4b91ea1726c8b88cb0dc972bc85e4ad3d45e4d90ad9ea58d8d2342f246a920a72b68785e50f6fcd786c8cb2fd531572923642b4b533d93))
(k 8 14 0xb29364c8bc82585990e26c618a395e4c862c4d9262166181749315c7049d07a89b5b426d1d0f5274993e45e4712d40ca3683287d3e45687293a5881f45796215e4a85795a2fe394990bbafe7a84999530cd102748f3d424c4e8fa13a4d82cc7d0b526c2fcc3264594274b509d5ecaf0c3254d90132e68870ca858f513104c9f27a94d7049d062d4d2fa8584c867d472caa6b823e823c594658bb9ee3ea9a29a4cb4a1de23cd29672f24c4ad14d2c259d7b03a8c59322e82c49316529c1fc990a72bc7b8fa2f2724ad5b4b9)))))))
(br 161
(br 123
(k 7 12 0xf334425e27e0fa2752f214788c6ade599b2022c6cae65c8c11ba7986c96e5782bc15e5b9aa15e32aa49a2878bb8b119731a6a8dd5ccbb1491661a22ce7a8bea925d99e19b4fcb78598b91632925b8a49dec385b88aa7eb98c68ef2ecdb)
(br 135
(k 7 14 0x3d43d4d515e1a231a399ce31e2bcb783d4f11ca2bd9f33c668548a731a0449ba4599e0b939c7a87395e6a87a84495e688ef2ec33ca4867aea61c33caf1a217231a688cd061cf131a5bc8b0732bc634235592ecd53d433e5d8dfb0e1a2b78cd3bc19a3987a8678b722ca489d1822bcbb3743741826e976738788634a11dec7865ccf5240b133c548af3c4b78cd0f115e334d53d4334dd02a5973c4e758cc3)
(br 159
(k 7 13 0xb714934423a354ab2bc668c6859831a399562bc538c6966d28a9304e70b995e31a668c585ec2e5751f5af1591323658d0a9374e72ec2cc684af05ecaf6845ecb73642dcdd0ab344684c797333411522cd50b315e6c8609a21662dc5799ac68578d95bcf30b1b1a31e31ab997616d694c3b425bcdb)
(k 8 14 0x65c61b5e18639d8712f06199a16d63cce9e26782e4e70e71e267b7e1ce53815666cc307f39dbf1bf0ceb36c78ac9b934abb99e25e1e639d8729d8d073ace1e2c79bf02adbf66d9f5e408d3c4cf19a1ce1ce6bccf30d975ec63c578bb8bbb1e1773d497857b1e3bcc32ac186b38b38cf65c12a619b70c365d2f0c33322bd8f39c5dd6305f4e734e067aeace8ac97563d7b6840af58ccf0af0ce15eb187f39d976bc12f65c31ed0956bd833d970cf5ec55b5ecf9732ec2fa7a86796119d6bc674ab2bc585870beb5e19f5f4ab17d3946bc798beb0e33a5f4355873bc688dd17d33c156be987394af52419d32a5d5af20c585873656f))))
(br 182
(br 185
(k 7 15 0x5946fd3f061d9753443d5b1ad10f27e36e75ce5b0e1cac9aca31e6dd8d09965d9914d0669ad1ca44b32e486a4a91813324c89f961594d90cd0cd4fc7b8bb10f30c65c665652bcf96746047c87b90b0c9aca334ef664635c910f3666dc31dad2e21c95c5b165d8b06d9f232e3e4e50e566531)
(br 190
(k 8 16 0x6056712f30ece8b3b2e073ac6e38c5aae1eec099d724594394c08f526415e668449a20cd2b4e50569626eb3a058b3a33a669120bb2c40e636932b298219a2ce4c4ad2e5990cf15e2c661c3cc22cc355ccd0a50dd2a42bc729633341964c96a19a60a1e0e56046e9ee04d8cd162ce8c3132cc8f70cd30464ce50cd2cc6844cac65d9f21ca1ca4c4ad0bd9933947bb3a3323dc2ec72af619ac399359454c1caceb26cba920cd0c130d9919d2920cd54cd1a1e0b298687976db868c79b3acf887b8619937aa4833acb8a48ee9cebbb3287b260c11e53961ce70dc96757f58c6846f477d633163cdb118b18b3cda5066b3ecc8668e519f33c67cbf386ce861b2e09b43c2e4ef0e733c2b4668cb2fd9355d79)
(br 195
(k 7 14 0x2e5812ae166a4b7e36266436c7b8e51992e4668f92cc0cd2cdb1525650edb326a5970b31610f9166d88c58b3665650ce93631d5b0c70cb43d9764c3dcc68878c7b1a6195b70c5c431e5783326c98ece85cb021b2a48ceaae1b27bb7e0cea92bf8ce9b1302e08bf9c12647046c8694c0b824c81dcb13359919919931c578cc9ee5c8704d90af334f95943647b8c98f76646747bb52352664c756cf31993521bb65d9d0668b30e56759959563)
(k 8 13 0x55c36c43ccb30437ace8c10c115766579199182b397625e6383d55b4fc3dc43d790bc9f2ab868a7e21e664374c719d0dd59d3f64c17ec983747b97e7c8e762c9306caca65cbc8e1ace1ce1ce3323bc8b0dd2bdc319937a5faae31c342c587a9650dd2bdf306e95e305e10b2c021f2ce9616650f30c1521accf1570bd96533d670d0af62aecfaf2578ab98e1651ce688dd1b62bc63a7e1ba36436c33c7c8af70c5fb7e316d685faee594f73cc594788cd1b60f11e6bd86c9ce5786d8df9cec981362357b32615e5c9ce5d86c98e0609b6558d93dcb30c79961a163c305bf3cc6188f0c32fc19639c292788bfb866796606cb7ebd8b3836567316ab8b533cf30a9216152b399737e55cc32bc6fc67c594cf2ae4bc55dbf64cc706daa65ece18cf97b19d15e605c32cc18f2f6b29812e4ab86d9362ee6c86c8f12bcf33dc3263264d9960e5132c99b60db2ac5f8cf18ea98e18af0e70f13446e91665cc343d9b))))
(br 133
(br 99
(k 7 14 0x2c6c3861ae60bbb3615eab8658af5bcf30a49e6264bf30e1e664d7335430eb78af06f23c599b2142534a4858d5933430c2a6ce961061b9a5ca9a6c85e4a48a930c5e499172568cf3c46d8dd15312f1930f126d3f15e3265988b66c2ca978af5ccb18316b19722c66c8b361ce5)
(br 159
(k 6 12 0x304578cd0599b219a0c08fa335611612ccd92bc364609ba798ce8579ca1591cc5c8a930422c595af2920af5859d2ce62cd939c0e72cc732c66d86d8b298b31a06eace62da564c5956339cbb)
(br 93
(k 7 13 0x788ef1c333d792ce65c0dd1e2161334609de6190617d2bce717ebd86698b1861b20d51cce719657ae61665cd930b098617530daf17eb785dd653165842623bc47906cb8ca8bf5bc774334334ef1b219a728e77343bd1d12f1de09b0a13348316a2b4cf0cf30c234e7675790548d19c30d56bddd1652fd790c13166bce75f563)
(k 8 16 0xb998f3345496f11e162284284d917b394548b519d0b9334c133c304e714e0d79167982f22d8bf3cc2fcc37cc1967886c9663161966956129279b86196584e51791790c7af266949175179584a48c796f674334b3364f3035eb0986669de17e0c7916619aa1866587999a1163cccf1970ad524b33c41bc22c7899e728b09970f35e4e75ec3cc618e1adec381e25ccc33647283557308b186669de1e2678459ce1e2364619261aa1721b2658fa3ae1f4b999a79aae05f9de2de72af239c5e45bc33579394234589e20669ca16a78906678b28cb0872d4334b7182778bf14d0d9116788654cd2ee779860d91cce76bc33430d970cd5858758caf))))
(br 119
(br 121
(k 7 12 0x182334304594cd33c182334cf30c08b26c5f99a1165aa7e14719d55cb797d4545bd7b17b1af17e61d6f08927e5bcbda8e66851cb7af20cd5bc5ed471f4cb2bc2fed2854b0e33424cab8c31493546789f99a32ddb06585b30ee0ade19a2923353f0cd55c316e09875bc5bcb919e458c685589335452449a3a5943fcb7b2a2e42b4cf64cc7)
(br 97
(br 93
(k 7 15 0xba9ea1f230565292060961224cd2bc3d465cb09795945e4d116115a345490524cd0cd5dd3715657af60c1234a69ce5cc334334608af1ce468579a22c25d5950e72e50f0db01122bd65674cd0cd2b45cb325d45f4234cd304664609752fa5ccd107926e22c15a335372fa608beaea678274b918273aae19e2c25c833daf0bab2acb90632a32a66855ccd08f31a5bc8d15a65ccf067aae39cb94dd63)
(k 8 16 0x15b3042b6c799a19a678be9755bc0874dc65cd78bf30ee98372a4b82e1ade2ee137334655791825856f0bc99a53819a3ea6ecbaf657833cc10678ae63ccd0d78345371ceca98765caf1955bd631572e60cf2de68d37066aaed797316f67c8b06a80faca9a2458b98b53354908b2e5870594cd65c334a68a90cd4dccf2deb198e0cc89d334548c116a32c29caf70c32a498b90c119a2a41060ce5099a2d4548cb65439c6594d2e4654af0cb15249b2eb18ab8bc9a21e20ae25418e32c792b44e8b515e2e4d50cb16268868952cb83556f1ac16acb8564f13549322d0f))
(br 177
(k 7 13 0x1a2ca8a51ca14a2d4334d1234ff1af16f0e51a22bd974dcb71ce1763fc1fc870bc8c65b96f0831160b70ff654836bc1165bb0ecb81fc2d49b43c2943e97d2ece732c22c3345686691a08d5240d26697d5e431cb79574dc165235572fc11a5097d39c8b17d15a234d12eccf05e5373447387385f57943c32eceb0e659261722b4688a905b8d143ccd0ad30433424cd12ecdb)
(k 8 17 0x1a24bc7f83dcd52ac2944585d88796e1ca528ab1f43dc87942658ab93f0bb0a74fccd0d11c32e45d9ee2f2609b632e2dc6d8a3a7e19632e5daae15210f5bcab026c73b2e8799633c0cd4fc6096e32c3d4ab1ce0559a22f9b611a2b422ccd33c32e33c9b394584ff2ec2dc2b4cf1962acc764c830b99a217216a1aa5c8cf2ac5f804321cab354688db76c62d873dcab8eda1e15633e879870b99aa9f95722c16a6a8d10b509b30e0b726d9732c6da1e196abb2633e1933549b31c2e47288b07aae633c7296a3666889b97362cbb08b0ab3442ecce9795cc22cc72bc93))))
(br 189
(br 121
(k 7 15 0x19e30c4c46689894e14e599670bf94ebc822c5e4c6965234674f159c0e722c56ace548234f115a988bf9672cccf0b2ace37abc8bfb3a5f5472bc0bf0dd19d3647d166f095eb786885956751c1653447f15e598354af0c119a364b317eb7a7e19e08e1f4af1672fc2de4596e292374ab0af2cc2dc578d517f32c6e8cf26cf7)
(br 89
(k 7 16 0x2ee0d16bd6333c394ff04699e292136294cf395370ff0c116a22cbf16317e304a919e738788bf86a8812ec1aa3e9e21e25a8e50d52e4e714d33c204cd008b634e70e7564bb2de6a8116132b39766a9e2149172788b533c39c564cf0cf0990fa73976728678b19871867a85647d394cd23415a688e708114d294618cf364a92bc1ca9b86fc674c984cb1a468d92ec234d10af16e538688d951ce74fc08d3c4cf0f516e6885f89b0b717e4c8cf364f7)
(k 8 15 0x19a678dd17e3942fc6791a2a45589f96e1361b215e15ed785097e469fe0e54dc3fdaf2dc1b2ce8dd2fa07d1aa4d8b917e2fe6e9976bc6644757931a65c5e4c1284e709b82bc8b08d20daf1ac12f20d790b531a11abca6e508bea6267ac65d82edaf0cbb5e5b8b087b96ec38789fe19d4bc3f97f39c5e49899e0fe2fc264234cf04699ec792f07f2dcbb2de1af33ccb95e419960cd152678304cf39c39c548a689d19a19a0995e4b89524687aade6c8b78b796e6e82de508c6952468cd15a344f12bc19e7a8f10d10af0ad33a679ea11631a674b39ea6c91a2ce26e4d8af3740dd1dc5ca5e29c37419cff26c1166e95e0ce91a534a107759ccf39c142608f10af344634b194d2ea6c95235e0e6738d7a6e3fc39c57a5e5bcb72ecc3)))
(br 91
(br 203
(k 7 12 0xb982ea7a916b78418b995e26c1b639cbb30d0f06957322d8703043fcb79ca5d8608db0c732d0f20c43c93166c98374c3b3a1991651b62cce532a2ca2ead3b5acea6e1aa39473a620bb39443c43ccd0db26ece98d6e473af20b79067286a8cf3d45c4dd0658d91ea1b2394af20c63c618cf374bb07f186738659ee1963dcb36bd63)
(k 8 15 0x18625e33c8b0932bc609ea03f88b3fc57b0e7998e19a3740479b2579e6f0830c374af3cd87176b781652bcf93546085c8d508b15e46849982534e707d11618e2bcc30af284224c13750f04d9b61ba2e66d9ea1825986345951d304354bb09b15e6e9ce1a233a1fc594d13341f4458c1374524334871fe548b507f9a26381f4dd2bcf34fc2f24fc2fc8793f30e59db324c19e4db860ab35421cdb11d0a13543648d1ea0d51f4b90792b4364c10cb34433a9f9b6398568f518e304658468af344bb08715e33a63473375730c109b2fe5bcd919e0731f436577073234d10529b26e83e88f07d374af3ccf7))
(k 7 10 0x195364c30f933d630c339c30c738b78cb2bc1ce364c317932d6322c39cc98db19e1b6b18b18d10ce9e2678db30d0f0c313224c678cb1b215332cdb1ba6386e85ccc99495f413ace8ad182bc8c98679862f2b9aaede83646798664cb7aea3421feb887f87399ed78d798d0d95e5b958cbb))))))))
(br 164
(br 127
(br 159
(k 8 16 0xc719d060c732dcc739431cbd1923342b45386c9421a21aa39450ae609b16ec19ce3986a439cefada0d29ce34a7296e36e778cd2dab28b6b4ec19065d8398779732ec26c28454ae6639b60b28779ca655af137284354e70c1942af8afad25d8c758c17b1fcb70509b2324af0578ad1f420c22cb71b6478bd9422accd07306a8cd2b42a4a116e3e81de5099a458ca87d344c73cc14222cca8459762be6382ec8d33431cb73543c43c5950f117b234cd176688584bb36c60c2ec4d8d119abd8a6abe0a5132638d48cd2ed6d0399833022646696f31cb7394b3)
(br 99
(k 8 14 0x419231972fe779892da066af2ca8334728db74c65b0a1162648fadaaf819a3d4d51c13655f17d0bab123649b3c423e78ada0539e6409532a42a65485094e6d811d2847306b0731fcd1116798599aa5b816c5096e2c415c990d557c6d83f95609930639839aca17d6942948b14d264b68bd48c65d5326ce515b1360fe29cf315b30c2143348b59414e7984d986cb865b06186b19dec38798ba88e9e63643d5876942b2599970732ace517530a5f4a9050aea1b25b830cb727472b1235a1b661d7d0c4afa72abe38269c19e1dda730e61822cf3594106d396560c3cc20ccd32c30d633bd6f)
(br 93
(k 8 14 0x15677835ece82f8af2acef0419de1067296ec18b31831caaf814e3549b3945b873872a6e578db9af26e3457506a91a1aa07d2bc9b39c264668d119e2be5384597e728739521fcb304a9aa1aa1fc1fc5783f96219e354589364583e8a12dc2dcd106c9361a25b9327283f86a94e136579793c52304589d3bc19a7795e1deba8d9077b3222c5e57503e952234448ad2bcf104692f22cba89539cc35ec22c688d91b6116284e70264564d114272b2e1427396e19e3646bcb70b739c2bce51b30d10af3346c8458af3c59d17e468668d10509ca6c8febd8ca84e8e519ac2abe1695342356532a0fe4785b8b79161af344728fa13a0af1f48d3346bccb8468669ca2bd3723d9d0b70e516e5884e8b115a66af210a2c4214588fa2640d258986509de1ca23e1cae48728cd5e55f5b563)
(k 8 13 0xbe8cb0668a13ccb70ce9e63c472b1218722c30dd30f370c225833bc36465cf116e30e3c4cb0cd2de0cb91e2186b2de619de2fe23ec3ada1ce30eb6966b185bc1bca930c658b68c3923187694b78fa23a2546f48d284f30d10850e64d81166790a344b3394187535850509875345eb4a654262604a118122cd4824b2ace83065e82ccbd65da91422b460d4d5d437e459795b4186778e719632a6886a9ca09b2f44a99ebe9e208b2342de29cf1142618bf0bf32c04730c7d08d5e49189194222cef1560cb08d2247d08d28461c8b1562fcf33357b))))
(br 122
(br 89
(k 7 11 0x1aa2de08b5b4f10c39aa668c38cd5f4af0d50d991a1ce4db325f433d6f2ec36408d2f4f134454c5dd6f1566d9ee1aa2be6c84e84889d3340de4e9b25b86889b5b45498e0a71763342ec993545d44d8d3aee7882ac2b4cf67cc98a3b021aa136cbb0e33ebaafa19ea985b8cf31cd3)
(br 161
(k 7 13 0x2ad7b30e1a63325db2a5bc1c534c6ab3e05799e7885799a32e6f4bb19719f51cd35ec176bd9ee1772ec5a8cd1ee0559aacc95eb78c48d51e269434c5699ac3afa0bc956cc8679e254c2bc7bafa33615e67d7b1eea38878b18d30679e287bbe186978beb0ecb89785d8224dd33cab30eb7aea15668461d832fa54d6d)
(br 152
(k 7 12 0xd51e24e9bd0408b1354d899a0913545886995a625992de19636c10a6a98e147604354bb0ef27ec99a68e831c5d8d33543c46a95a34e2f60d22a58919734cf12f4b7aea0db5bc31cb799a1a6a9aca17543c354ba8619deb783c45d9aabd83666559719f51cc4aea60465d7b34c65cc0856af60d318ecb9475d5bd0312548f165cd09a609d31c789aa0b1354cd61d7d)
(br 188
(k 8 13 0xd885f463aaec486c8cf86aaae26430d6f2ec1936845bc813bc5b98e1622b50f6646241aa3357b15a264ab8beadecc95e197614d29892f634ab6824cef5f418ec097b2de5b8788c28c9b326a85a4d519ebe9367b8e18eeb3223a625950b730ad686686a976b28afadab1856843cf12f458cde84097a5b8d28b7056a1ecdada18e1aa569de18e5bca95d4274ba85e8a918126456aa61322b59908eb266a8568bd3c4694cf8cf0d5664152c4b7a16a2a5695f4354a997d334d3)
(br 71
(k 8 14 0x35ac18d6adeba8698ba9896042ecc9aeebe82c5750c34bc4758765c17aba90f2ae64c55cc9afa60465c65d7d19f186c1b0e3359508793f3342acbb2deb28789a12fa30eb2ada09d2c661dad1970bb0c493a2ecb712f176306c39de28e69b5a0699e22a5970bb152c196f2f5750558c33545a9b133469430e2ada51a6c0861da52dec486cb0a8e8668c3b4a64c64c186c3ac6778c39a534c34a55830cab3bcbb0bb2dec4aca0ef2ea5d8baa1e2ea6385bcab2bc2eabb84aaae6982d57518348d9f0aba8e15a25ebab2e2aec4b7a0d372434cc492a1a6559ee175177355c119f65c34ca9b12695875f5af)
(k 7 11 0x9969434ccc98735461c6656f32ec48c485593f1b30bb2ad990ab34c2dec4b0ed2a3a17d354d88c1b12ca834c664cd2b45a4654b1bda6a858ccd0cd5ecc98bbaded885696f16f6c4334ac9aad285d96f37a1ee5bd87625650c709b61c5d8c3aca51c2ec5f4af18ec184d84e9a634826cf718e978c3ade039b06073354af3dc63cbb21e0ef2ed650ef5bc2ecd32ad75))))))
(br 142
(br 123
(k 8 16 0x2742145695218916318e5b8fa34ab689b2f461cd789f89fafed28bb3260bf8e6246c3b4a2ec4bd9327e16ab196f2dc2465b8b199605395e91976bd8c99732c62f224616eb1b3a4296f3bcd507d16911e28ebf85b8cbb52196c9b320bf16eccaf26a861458d793543544797ad387799f2fe28ed7ac215a5fc5faa611e0fa2b4ef1a51766aafa698274d316e15e1b62c664cb3624bda6e0d31362dc9966417e39861c732dcd507354c2a415e7996e2cd6f3642fc5d8d30d318e2aca90ab0d926c22c732dc578658649892a44d8b72842345f4bd848b124d8558b734c31c2acaf1760b75ec61d6d2144fcd31890911a62dcd519219255b4ace83dac495310ace9812da694be94d2a4624be82dcd5694a11f4dd)
(br 121
(k 7 13 0x5988b334558bf17a1566eade1b25bcd506a95e15e5bcd90cb15e66aae2ee19a66457857b5e15e5f95f55c65c1deb495e57cd2ade0732a4af8b71861525782bc5099a5dcef61cc71370af3746d8d10cd35426c5bcaf36460c6a8730d52bc6d8579b20e66898e9f8c78be9972c2bd8c9b0233219a6a95355c18ecc8ad9aa9f831c6ab42584a98d28a95f4695650a965c74c136e0ab665d930bf15b23c578688b51fccd61cd3)
(k 8 14 0x4283eaee08f15b2b57d17d0ab64cc715b326b09a62bc09b2d43264996230cd3069a2a132284c3049ad2c98b48caaf2b198e0cb1568a95e063ad261ade6a864c612de0c315663863b2a8a8638b79565a8ca96f18e5482ad9917f5f423d6134c2ee5f5952c20fa63976688458c30b79992fa274c319657811a58a6e28658c61ade5d84185788b2c6618c984dac630d2331c10e6a8db186698638af1631a6478b196f50d61334137344b095e2c25e89f85995e6a89d1521161522dc6648a9aa579b20dd2ee0ee0816645aad24d9aa13f2f616e618c4ac66e8248675633749b1635dc26cd54dc1326a9575f4b09760950594951668aac22febe9a2274184bf9522fa584b501f593073264b31961325d86240de65932ce85dcb09026247d2d44885d92a6a85d9a7165584bd34ce7)))
(br 152
(br 120
(br 97
(k 6 12 0x2845e8be96a1924e8a691a578488bd17d2d4c70ba97d5a4469766a8087a2a31d9d58c43c1368791631d7515e5e85e96d2d4cf0cc87796f32edcb0a1debe96d19266830e2a4ef65cab8be98757cd3)
(k 8 15 0xba97624613631ccb394bd19232a17531c57b3a5341e6bd8c75f415ebe8ce94d2fa4d8a691a5d9aa2fa668ba82f57564c6245d4c909d3557d0cbb265682bd6d2fa668675932fabc9a60c917e39c284cb12333c32ccd05f8cb5ec668668cb61d7d2bc1964d8648cd2ad0f05e9963347397632e1aa3e8528ab1926683949b2f42a4ad31c2dac98cf95a13a64c5f0ab0ab3542b4c933465c6a89d0c9334bcafa6994e0b1936738a68a517b042af657848c9b0cb58cbea1e5e8ce97d5bccf065d231965e85595a6384544389b67450cd699d15aba94d0c75f45ec468ad187534be96f2bcd5061c9b1565e84d8ab27426ca90912b4d319d30a18519ebd8c29a6dc82fac3b2ea686a94d2deac8e497917b5656d3348b0d52ea08d625850658c76256d0bd0cb5b46ab2a6e42ea678c719a3557d04d98e15e334ef0cd33c33d6d324b5))
(k 8 16 0x17a5f587187334c99a61a6ab8669994fc5784e8638bd8cbaea61cc0843b2669afa5bc61c5ec30d87274162a69a629a1e6d38c331c0c72c4acb3a215990b1aca33ac297d1852ca5f463986b799a77877832caf1862f661c55cc391679877a7e6685f4cd2d433464d0b06599a196332668b198769d9d061a2a3347d06199ab7861c619933357d0be99aa69de36cc7061cd49de09d3bd934542fc578cf03b94e2bc33c539627799a698bb3542bca985e9aa3262a62a4bd1935f4d302f57516a6a86aafa5d9ce11534c0a72c4d333464c668d50732c45b469aee638c390f27e5ec19a6a9a65580b1615cd0b10669de1a62ed7b614ac88ab12ce87759d1156257517530aa69aae18459b115a6242bc34cb11220c2af6dc9892acacb3a654ba8df9a15b414ab68b69b62c4c766465cd08d08b161433c2c6658bb3bc326bb8c48bb58c58caf2dc33d4367450cceaeab7833c61d7f34c64c58d6d1a66396f54ce5))
(br 102
(br 172
(k 8 14 0x34a5b59b16d5dca98558ad594136778779aa246578c99572f6bb81644491a33a6a9ca1aa674bc9a62daa98694bd9ca5bd6529c34ab09530cc9563cc34cb19b618e779615945ecd5165079a7e3bcd565466c2de58c7996e2de0cc9365b8db58cef594594d3674584694f119d3554d1f433c778598aba46df84fcef2de5b86a9562de79864d3f0af5ec4dd572decd863d990559e69f879adeb286996d54c8b10f0af1a6332b08578d335455af61376f45b59955c32a5e4b29de32e31e5dccb8bb99e0cf6648d3bca1b3ab18665655bcc3)
(br 177
(k 7 17 0x30a6aa461a6b286796d54c48c26c5088d33cb108b1a72c415e589a25b865cc73060af9624dc4dd771372de469760c75945e4b132cb70b10c7306919aa21c34c59469c9b96122cbb33c33cb285099931c4e86656530a655370c90d2284d5183044b06ceac2619de36454cdd0778c3674a685db0a5b40bb2b4619de1aa6996d594db15f1960b3234c30b798660c67858af2778d319d30a2d26759753433ac19795b4f1)
(k 8 15 0xc307884d9aa5857b0f155c30abdade7995e0be9e617d3cd7b2bd430cab3e0d5665573260c93c58130e19e3c57b34c3265ecb7029c916e435444b4215e5885ecab16e689a60d35f543394186638b78c39e65782bcf355c18e4d8db64c65c1f4f30b78a71371acaf30e61af62d20c355d733263945bc4786196e579432ec23c34ecf853b0e19e30d7b35461430d7d3c45956134cef1870bb9deab8729b63cc2bc2ca65c675833bc6db0e1e6665570df9e69f85b8be94a2ae678bd1b67298e13f13f47d9918e34c2eed38c39625f4349ca55861c7293f6fc4fc655876746fc5ec61cd30f34fc72b3ab282ece50f34fd1f58430c638639ca34d530b11f50699022fa5ecc3962cb8578c393f60c2b4d33259d13f50c3cc22ccf47c675793c56d)))
(br 97
(k 8 17 0x60434d7b15355c156778dd19734c54c399b22a50f15f0d13bcc0877aea2fa6fd571ba63855c8f18e21e5ecab2ec61c0beb32ab90f1955d597091b2ec3b3a2f6c1855d895e4f10af0579aa778584af3642bca91892c23bd0f09d0cf54cd30d119e2a4c70af5bc5bc639371ce3646a89b9ba5d8c3865cbd037acba1e5eb66ba843c10b5d4bd6bc7d30a18943d79654372cb8ba9531b95a5a918913ac082750f01f4bd0bd285df09d5dc26c3649d43d970cf31e61d83654196cb9832de46b3a30a5682eadeb2ea686f5795b4f158c5842a6688ad0b0a2a5e9a617a4dcbb05da6e1a6559ba15734cd50b71de2bc878648e734c9d0bd8d52a68a84dd572c65ec87b022ecd90ef302638778638bb1b2ba8dd5bc32eba826c4e99943c5b4a695e15631e5d90f5d57b17531c5b432acbaea6655717b2ae698af86bd971a650d7530a33a33a615952746154d15ab196f3c559)
(k 7 14 0x15a85872850885374ab0d2a7e2aece8f733e30ab185d859a9abd8c78b72f2ba8c28428d33741166e9760f28ab326a82f650cbd336ba83954367437ede8c488d216ceb86183674c0a9a0a51f42ec8d19b17748cbd15ab682956d15acc9e223e085b5eb1b061856fd3f1a55ec2f46957b595610b19ce0675632ae5d9ce6045e4f16243946a8d13bd370c18d79ee18338672a1610b58cef1e6ce82ad753756f)))))))
(br 166
(br 97
(br 105
(k 8 17 0xb09de17254d8709d15b16562cd518e17215b3bc772d2be83e58119aa98ba8cd13a2a4f155c4541bf1acef0893e58b0c59e6398798ac8c90ef0c95dd6962c8f05db1633cab1573022ac3b8ab9975a467afa37e3ccc70ac8f9634b4ac20cd5a4ac87791a33cf1169594af18733e43c18167d5f19f2c615e2d26859f62d8f0629312e435462a2a1732e4a961c2ecbe8a955cef16d16956455d81131302c38c095758cf10733749317b2ae17ea988d09b14e5c84a99e116286314b90bd9876fd6d15959cf13645a42a4ac8ac8955a4d10348bb07d159274f165c50cb393163433c5daca5c82344e85d92a594b916d54cd917130261c5a40e65c92a5c42e447b0ec58548c3b16558635812c631abdac22b25a45c8459521d4565673c46355315315658565314e7)
(br 177
(k 8 13 0x73862c7f9611aab48cf19719e3746a916668a99b20629ce36c4e9525842e25c9613645846799a2daa9a1e08d3bc585690ff33c36cb91aa3646e8142d397218a2e49d17162cbe8629fe739760549a22e455ccf0cf2d2594cd3bc6c8db31c6442ec6bd0f63c644c71912dac399d0c79532d2ce8614b961c6455f63417d33cc5aae19639cab9722da6758f0c761c645696841ce364a1073b1e458b482a4e72e41592848b08b3144d99e878284a98a91726c98e37243cb48e719d61caf65cf1)
(k 8 14 0x17718f03358f5851d0d2b1eac8c78c79fe2b278ada31e2c2c1b3e31abbaf61aa08d684f12faab8678ef0c89b91916bc6456977c6e4b696770cbe95e3163221aac595e0f95b466aa61ce5d857afaab862caf0cd3bcbe98e1e2564ab98117d5dc364604ac9e21b2abada87b7a17d68462cbeb2e262b895b0f10e72ec1e2cb8bb63cb2878aaebd8c08f10f95b408b3c4b90f131c30a788bb3555943d75066ad25846c86c9531692bc78aae15e3025a55f011649972688cd3bc6d8dd0cd1725b4f12a6638302364b918e5f478ada54c2e53143d87)))
(br 76
(br 127
(k 6 11 0x1530b33940d11aa579e21766c8688b30bb364e55ec31c598234a108b2e439cb70a11b272873afa5dac61aa172159354b3159314e70d5181394c70bb36c1ca5d96d1362bc2ecc718a1ce5b97b3653f)
(k 8 15 0x1656442da594be9763c5b11911b934eb2b020e55f5a108fb222c2216c8b023425858508fb02be8a18658e747c62adae4836c73981794628c08c53e4645b96341567287b8bd9ce30ac58d298d674d50ef1ee638604e50d11cac6872b3a08d39c72b4ab0858d230d339cc68ab0cb96650cb3af67882c6638d319655ce518d354196729b61aa1b96958517734ac08c2b1a7b82ec9309309343c578bb32e728cb8cb98b634d318d58ce70c0b7230ae28c28b19ced08d0ada0e711a698738ab4fda50e7634f12e55906999201fcb958cdb3e46a8634d30d52ece70d50be9aab1859d5734c6e5873020ad34cacb1a78a6231654c31a6155934a644d516e18b159192b09a6322454d53bc2a66c9f20d52c65d82ac634bfac2628459aa6981f269b1a694b90c88bb354d939d1d))
(br 69
(br 127
(k 6 11 0xf10cf3941973c4cf2cc7382e5870d53c4f3091ace51ccb9b22a62ca5c98e0d508d1aa594e548c7397611f0f165c6a96611a3c416ec79aa32e7797615f2ec548b73642ec6c9ceb185942dcd91aa7982ccd139d3f)
(br 152
(k 7 11 0xd30b6aa6728698559ca5d87c9aa1aa55c2ec32cd30409aa578ab3e4cd1530f3334a9087ab215963d630c7ab2bd9873c4136638604a98cb394b28c5aae6983cd5717b2bc5d9aa19a30eb286397d14734c31d8b60462d570d32ecef063455b1e678d30c699e51ccb3c4b9)
(br 142
(k 7 15 0x7043345d8b99ee5c9a90c51911eecead20f72e4d90354e72ec2ed5719f0dd4fc2ac244d539c60473b0e594355570f32ae5c9a61726c824cd51b22ec5f8779567bb162d21573cc5a4ab62cc7034cd505b9aa5d9ce3dc58cc71731ee5946c972d3861cc795e18f5a4bd863d691652e58734c61cb48c7af6302cf9ee31eb1ac21572fd53)
(k 8 14 0xcf60454c65b1e0a142c5b8cb162728ab9a615e2ae63465878b2e588c0a1677863878a16185234cf16e6c8658ef35469cc5aca1ca1ca5d8b29a67c83e57b0594b931c594d361c2ca3e5610b93c53f17d1f2ab83c4bb0b965c18e728859de588a5063a3e5942e4ef2dc2848f9572ca678be95214a33a679b217647c858cf2ca2a6cb9f2b18638d30af8b358c6999e2ad8b3340f969d8f16358458d9715713f2aed29636146146c98f1a5196b0879a3ec683148fac2c085d4f727e58c695570f71f2c0b1609d614b98e69856042358f0b191a659e231e16142d631aa1b29f85ecd534c216b198e316ab99a30a59ccb8658f363c50cbd98513f28659d8d17565cd518f0f765c1aa73a7e55d8b18118f36613f18f5edc7694b399f635612bd59))))
(br 62
(br 127
(k 7 11 0xcb0f31523343446a8799b20c52cce717f2d2ce9e2bd83348d08d36460c91b7a2c22e27397d2cab18578c596158d690b92d2ba9761ce364469690cb1e666b0e2ca1e61e65b8789661e24d8ab1b6c398e05d9ce30e62d736843920e76a4bb0c75a573159675832ca1b626c5ccbb3653f)
(br 152
(k 7 12 0xc92fa39237a274f92e4a99a6c082e4af0af3bc738699961a66d9520b2b022a4f331c51c878778dcafabd8a998b55c15e18e659de1de69ac62161362bc598c73cc3ccb7156c399a2fa0b92ae6a9ce5d8c3981066b025c85fcb91921533256d7242aed0ab25d4f1)
(br 102
(k 7 12 0xbb9595ec5ed812bc2ec798b6879b1657aae0ab2bc7c8a399243c32c5dd8f0a395ec08b0acabd82bc5859f5dd691532d256454cc5adaab9a60c7085b7257857b92b08b2ad218ed484d8ab0ef1e6578588d931c31c5fd7d0ef2e5a916119772465da934d6d61c33a2ca3656d69c3cc2ad6d3c423eb696558415e698ef15636d8b4fc15f216638d33c4354b707f2ca6d860d7f19d62c62d971a91f2b69653bd63)
(k 8 14 0x342be8bf8b4b165f45f5152ead48d0857c85b52c5b021f2594778d49a61a62ec34dc939c62cd95b439cf118f23e3528aac22fe2ceb68e18e7674694d48bf8b49e26959d2ea6a8235a51a51a6b48559ee55c39d632ea2163e4d29c16058b16330260d611a515b5d4694bd8cd9771ceba96369c13f2ada51a95d58b1a51cd1ced09e22fe56c37e738f962d810bdb4a0dfb4adcb02b0972ac88a88ab3a2f65d431c7bad2d28bd9760d28e65941ce51cab604d30e71b22aca90d0a7e2ca2acef2ec48cb298e3025a4604f9069926d48549a53026c9eec585d83e4cb34c2ac27e5d9aa1a92ecb939c4fc274549a66c8b99812ca34a2a4c09b27bb4e2ae61c31e34d813dc604c754c1ee5784e9152ca674d31650dd604c70f71ad5a4bb5851d))))
(br 104
(k 8 16 0x8f2acaf34c3945dcd355c0d323caf0ab10a63b0e4fc2a415a255912da584b90b924431c6a9612dc2dc668c6ac2528af050da12e4335695f41662548f86c8e750cb697216e2e43350b1aa39caf6a5630a9952334638bb0bb3242945c9b22bd1d0a91963065584284296632c2cd63156638595630b1ad272848aea5d8152739662dc638b29e615e5583bd652ec3ccd94fcff1610d29ca316698c58d960459cf10bb96e1fc6345991a2ee699ee5c8c089f9571a6166c08b72e41725bac663817c2b56712a5c8788d521c2e4ab16e5d8bd8558b34fcff17b31a1fe2dc8507b90ac585eda558459c6a8635612dcbb0b70f762c34ac6ac2c08684de97b31ab38753c4af13f0ab2bc2acc71a633aab96333559)
(br 127
(k 6 9 0xd51e63bc728db061caf0af39cb306a95e365230d93cd7b0b29661aa738639b615e2e660ca11aa1066c8b9aca1b2314e72ed3f)
(br 142
(k 7 13 0xdb0c5972739763553f0bb364c39570799aa1767395e17233e7381e6578e71b26ab8633a59467d8d11561c674c3862b3ec0ac22e63e46c85489d1aa2e4e70f95943355762c61c65d7f54cd315f30e34c34cef31c2fcc38c3afe0c516e6a85791ee186c9652e62a63559d69c33ab49872f6b0854cd92cc34c35469ae659465d570469a63e4d962cf7)
(k 8 15 0x10b0abb0a2f6bf98f3542febd8f139dc30399f222491b1618367c6958d27eb08156488d31b230a23e569763c40b339c8d15a578c770c6fc5d8d317b0c534ce70bb1ca34cf92eed38c08c0b3e18ac68bd88fa7ed2ac217127e3e4d318e1a62acbb1bf1aa1b3694f93dcabb165c847cc386795e594b90d3324156c38c5a7e2bcf90f95ec18a23cd355c4fcd90c398e5ec10b2bd7b0af61c5f4c5aae69aee18143c5b4c28a1ac2bd834d8b37aab86d86da862cc69a7eac99a05d15a19a5589d0cd3c46357d6040cf3c4af0d335415e7799a1f234ce50e52ed7b17531c3c4c08559ca1725ecd31811762b278aea8783e4d30d315e2465d9aa316638698df8e7684f119754d5710f18e1e26685c9ca33a2ca395810e53342a6648cd3c4d361d31))))))))
(br 172
(br 155
(br 175
(k 6 10 0x31c38e639cd5d43462ec2cda971d8d0c70c75d471cd48c098ec6ac630638e176c5b1a31ac08c0aea654c28739852cd3f0cca3a0c32dee09a11a35e5750dd65557)
(br 119
(k 8 12 0xc518f2ca2caabaf206797661b0a2ca1b622d630c7176176609ea18236e19eab90f2de5d85bc6795a639860c33c4b78bb0d5394af674172b18284bb55c3246283098ec98639a55bc6149d0ab97658cb795e1b62ecf747430c22d850c315727e58d8528458cb795e16e31c654639862ae4fcb18c322c19758cc32de5783245b88b674664c32c20bc906d295a5daca6682646884c87398a34563057ac6619760e72ec878738cf18ec99e218a15a5c8d10ad395810cf1232ac6d8f30449762bcc30af316584186678469823959d5956f09f96f2c6458b29762bc2bc32eb1a1e31c2bc509a55bcc33358d)
(k 8 15 0x36417e6c8c71923982bcd92ae1b2b19930c343c63b021ee11e2bc7f83048b33cf513f13f64c75cbfac6739762ae58c675bd15b5d41ee58d9d634f1011a6c9862ea594c70c73042bce506195e5dade1ce374668399b60ce8fa6688b3cc36cb3039c7309b6758319d2cce504d9ca1367a98e0bb60caf4fc6cc5d5731263325bcba98664d0f0baa1e1835fd630c118e0bd3fcbb0bb2bd3f0d904e8c1674f50c30dd2ecaf5bd891930654594e53fc6797f58cbb16343c16663863ac62ea58c7297617657adecb96e1e23345fcbb0ff0c32bc3fc579e2cb83d4c316519e57ade0bf2de6c8af19a36c39c254479865daae18339c304789660ceb062cce719a2c2b28c99aa3066e84589915e3fc594d91bac497619a0ff694bb36d3f0ab1233c4678dd16536cc70308dd2ac2ac688af2ec22ccf04c9b2344b30b30e6166b79631632ecdb3dcc5)))
(br 169
(k 5 11 0x31c62863adaab98d2861bf0cd33cbf98d4c4d30cbb7a18e34d9d31ab18679ee1b75d50f0654c531d6f)
(br 159
(br 127
(k 7 15 0x2ec3146d9ce1a236c3142dcd139cab05b9ca39c778ad98336c5b4778c19ce6bc39d5f2ec831930d28a7326609ce31a578f119a18a6bcbb15a2ca3d4c716d1ca2ec5685b4e72bc57c7298ec19663125ec6355f58c634c482858936415e6c86c98e36c68a3a0af3bc4d9aa0b736466cc70b7156668334364d12ddaf594f3)
(br 87
(k 8 14 0x2de0b36bc2de419653bc28677b361de5fa160e51cc5943446a9de49844a86558634585650b08b0aca558fedf86884496516e354ab0b72645845590e5d8a70b6b4263459c235615942258b24c30a5b4f131a1aa7ca166981cd0b30616d60c1166e4cdbd20ab225a563431a3986ab4a33a69ba6c58344b90c499d31a2498a3641ccc10c11766e84283e96731a5d91519d594d566434ccd8bb3021128a868c635b323434cbd5956116d08d13a398b6af6789ce0e647c3a63545b56524c264b28cd42c3551f6642f48f84599a0e660466b1ab0830a5b50b684f110b16d3c4ccb061b23bc5fcb75bcf3)
(br 102
(k 7 12 0x3bc8b17e0ababe344c73cc6d83bc8b0731652de458c73ccb70b70c73cc6d96615a0f52dc8b17a6985945e9a234cab02f59d694355950c708f1422c24d9b616e43cbb1612cc1aa4d8ad34c26c798d50cc97f2c25b96d36c1e626cbd34cab5947d0ab2161126d8b305bb1a698c18b307ab4a69969594a7)
(br 142
(k 8 13 0x336c69851c76941a6d28c198d2ed9d16d30a3062ed9d1935947058119b5fcb198e35e66c382b2b4a0d36958f0c69b634a739765c8634d318e39cce8458ce95b34c5a4bf98e19334c5586996e7b9aae183bc5a45a4d50992e4e72ec0ab39c73029ce72e4bb304454d2839cab3025fc1ccb9634d306d9ea638c08d096d34a35ec198d36cf762c16d30aab8b6b1e365a118560463c6958130ac186a58f6341765586ab1a31d9d0c738231eb682659b6156566431abf8608f7674638d2b163656f)
(k 8 15 0x3bc33a6a9ce22a156c696534c18a2f46a9ce5d8698de8bb354e50db5bc674698e7073aea5e96d3c41e6394ad2da1aa5e864da7594c70d51a62f669469aca1ce595750c71b236650cbd0e70c5b9ac0abe1b22c25ebba31e2c2c0b0a17a34c264c98bb39cc50699de10a2ece71653367b8d9234234b295a0688e61325d9ce2ca7b82ece734c0c2698698853dc594c72f447cad6958d0c28d10e50ef594594f317f30a6db4e568569853c41168a8cc9752b4c2846b1a6ab7a1f22f4c78ba98d39c63da70e39ce55c0e62ecdb18e8f8e08c7b3223eb0aca0e717ad9873982c5b4ab69721f233a739a12de1f233acdab617619b2b44686d86a96e30273878b364eb3ac281a6d28cc98ece96f59423436cad0e718157c62d9b27417ab298e0469ce2dcaf976366c98bd8f7046885675a70399a6c5856cb3985316d3976d29aa316b7b1a31a0d32b460b4a31c39cf15b4f5)))))
(k 8 13 0x18d19d3867b8c583c59d078b3acb9956650f1c70c3654354cab1e19934e878e183c46a4d52bdb959c0d3694cd9861a5584af63c695776341a563cf523e0cdb32c791f2e41c55dc61b4a39c156e2b3678866d1f1e13921a6e69a9332c7ac2b6af631632ecc8f10778cb9ce15e6785d98f30c699e216d63c15657a3eccaf633233210ee18b71768f9ee1563861ba67467dc32ecd5073b2e63d8b1891362ac2ece70dc98d63cc33c50f5d40e5b16af99733e69cdc8d4b1e078b72352af98669c30d8f43d8d11f0d531ac799d6543c4d79b90618cf1ce78b3a31a47c6358f70c3dd8b5d563))))
(br 152
(br 161
(k 7 12 0x16f0cbb0e2d28785dade15ebdafa0d30ccade43c34d9f30ebead2ce8789872f6b698d0f10ceb3e6996f078b0e4fc34c61a1e18f30d6f57d7508798f3c43bc3bcc30c69dec799a061ad233d9d3546985e9b632e6342ec65d9d5d4b69ca0cf6345a57d1690f133c354db19d34d753d45b4332d0aea17630e78afa65c2658d39d63)
(br 163
(k 7 12 0x3547287999a1e665c354788788f333460ce55ec5ecbeb3e5782fac195eb78126778b29752d2799aa19d304e70b339414e668c136d3f17d1994fc664cf85c98b0f967cbeb02ba85d58132a2e2c28baaf25f5932f61165c55708a8bab263c44559570c454b9865b2637e3355719d6e5992a60ed9c1674ef15f07a96a6f59767c6fccbaf6bead23162d23bd93077b26ba8a9877b265f5810f93729f835467afa2ad7b594d3)
(k 8 16 0x1a63166d8c75b45b59d16d332c285b5995d41bf3165c8ff0e73c46c4f90e49a13c4c19811833fd890d319accada0f170c624ff34e2da60d995d4b7abe30a55cc6ad2063885b4e6456d1ca316ceb42172ba8b6b062eab796931ab19650b69ca2fc136728f333c152ce96d39c23e6d878ac6394394b1ada1af59462872ada19ecbaae6383948598ec38c38625bd32e6b43359d1975f46cd8d10b32e5b5635fc16d1935955731a5f8454c0aca2e2674b297ec3b7e0cbaaeb682aebc99ab297d163664b4855cad604c699e6986390b5bd53)))
(br 178
(br 159
(k 7 14 0xd299b26e69ccc81726995a1725e86999ac08644f4ac262426c58447cb90b9214639e63666d8d906986d98ed9834c599724d9ea19a19a7995eccada0c73947383bcaf0cd1b25b8ca98e798629b6156584bb0d90ad9e6ccada07296e1cabdac21b6b6872b12599fe1b20e67c82ace71b61912e439c5cb66698c28d2adaab85b5b331d99073ad26242ecd93fc2ec60cdb060b12798b34dcb7a3a1ce3129b89b9b631d63)
(k 8 13 0x8783d50f0b33dd8131431426c6298611519e618bb3bc18b3bd6f18b0cf58cbb0be9de36581062d990c332a58d896745e98a7a848cbb023cf93bc1f267ac6364629862c66d8459e666824c39cd92ec39c22c5d8cd314c31e61362ecdb0639862ec7385d9b677a3aab88e8b491d64c36436d1d6040ab604ef2ea1de7a869cef1773345d462cd39de7ab266989b8cd0579776645dd7d34c2fc394798e72ccc09fe1ea7baf615e2a63265c85dcef19e3165799a69832c8b0334ef62c33d7d34c3ccaf3d5570bd8ef2bc474f75bd47))
(k 8 18 0x778658bf64c6dc3dc3dd950ef6dd810c08e70c532cef33ec98474604bd196cf99a6981fed295eb783cd6f17630e18767cbd95e6982ec57a3e06c91530dbf61c18730d0f17b2bc7bb060789ce2f4d31b22bc63d7b0d918f23e3657b3358d5b40d339c5dafa31eca8c7b5a17d7256d0c7863cf161d8d0e747c6356f30c5e4b78ca9b263c1c367cd791630d1f3356307995e1765dce70bd0dfa2a5786999ac3839d8d58c2bc3cc5db2a36c046912204648d13bc6a8dd2bc6db3ab7a3aa187782d2cea3a69ab611d34ca1aa603dd636ccc516f51d3702d2ca9712e4c4b1a31ac281721f21625c95ec68bd0f33643645eab61f239426c539b68f99ab683446297a1766c83659d6143642bd8533418a2e4e71a208d2cc7985cae66084c989394638468bdb126c82ecb31ca0832ecd9059ade7997a1e614eb98d93358d3fd3f)))))))
(br 104
(br 162
(br 172
(br 202
(k 7 13 0x7794a0d2488895843cc85334de842b3a0ef5846dc5e59f32666c3fc2ed630ff64d730ef5bd9d37a069afee68c7af2c687358d5ec8d0d49c10997b434d9d0af1cd6f4d51f57d06c9862ec16430c892dc334a18428cd5ec5d8c323423447cc334cdd)
(br 223
(br 119
(k 6 11 0xcd304f55dc5e4304f55cc3d4c30a5982738bb8ce94d19d5e427cbb976b98b09865785782e4e70712bcab17b30c6d9a614734c5ccf727e4980d364d9d332392be86bd9d635770b99762f62acaf1770e75ecd363d43)
(k 8 15 0x5ccff2cc6789f9732ac2ecc30c328c33cf705ccbb5ec56d0f17b4fc33cf70f715eb796e0733d467c870e79ea64ca597b5dc1cc930b99cf2965ed7723a57833acface3c45ccbdaae6188785fd4b0ceacac995617f52c9354c0732648d2fa3346085d95a6d8618bd91d1cc579772dc2345f455d730b964c366c9afe31a2e6d291a3985847d073073394990399325c8578ab1864a8d28f12357b09917f172608cf9662fa5fcaf52ce734c1bd1eebeae6634326b9b160b31567382acaf1a6c78c7986bd8374c6afab382aeb99930cf52d9d0ccaae52c7057b326be8cb852d971eeceb4a68452d8d5dc15e5ec73b9e1e2de86797b39421ed399f0f12965687315e5ecd31532ee5ecf75e543))
(br 188
(k 8 12 0xce85c95a15a3353723a07fb7a19e3d4c7b1a4691d5ec52c67d571461ce87830d0f2f6c786d9761ce5788e94b0c16742957d0af2b4cf0beb3654c54c6791a33e33cad0beb3e66d773dd4311d0fa0c31c46099a18e1fe2946923a17628cc30c30a351caf0f724cad0728f7182ce91d0c133430c3fc618d22c68e98d2b48d11d06bc6923c4695a0692b4cd1752fa1ca6a8fa5c9de19f1f40695dc6941d5bd594b92a61de3c44998656847cad18f3d430461b7a0ce186cfb3a4683882dca711a608798b71865699a1323263bc8d0798af1e4ad1761e62e4cd474d3)
(k 7 13 0x5dc6756f1ee58c1468f83fc618fa1468f91abd85ecab9e62c66d8c78af17d62cbda8e31ecf9530d799a302674d28d299d3359f16e64c7057d5dc34a3984799a8e9a612619a7a97d14d17d5fc59415e8eae62de618b9aee23abfb3a1930792b59d1722dcbe9aa296354ba94d1655f4534ceaeec58fa2c25d463d6f0f55dc30c7f9472bc24c334f533abe91e77832e57b3632e336d0aee6346345dda15d45ecc6867cf72c652d1f5f543))))
(br 76
(br 188
(k 8 16 0x2bcb195a1feca8234d3286a9833e469a6a3830c579a6b285d87b9536c4a383cda122ab28b1953061aca54ca19a62a60af594d36cc2ca69b4ace8a99522dc3cc698a18d33c41c4e52b41ce186a9a8634c1ce57aca36afa07bafa56864cdb2358d05fc73126698c78d925c5481f4d328c5f4594b731c55c2dcbd95e16e2c6be81bd5763c5854734ce747423458c609722bc2fa43d910b1b2239463c879eee485caca2ad530a59e6165304e71ee5f52f16367d6d)
(k 8 14 0x3420fa1a63d46191ab287047d2da23a51d9d60459c1f565061ace34c1a6b3b4a2dc61cbda86c8836c5bae61862dd7b6043fc5287288d6856d5342e66458f15a16ebe834d7d51c5f46056d54c36473a3ae481876954d584ca812a28626a9a11ac691d3659107a96e47565032a3a12a2686d15ac0bb22ce67cce8b68ce96d1f41f5530f31b65680fa0da7295ebea8e698b688f8af1ce3d57d50c5b81a6c6864cdb6745baca54c54cb2ada51c8d05b94339c2ae738a3ac227e2e4798bf15eb29a611a6ca3acc863c2359d584ca872afa17b1ed34c30d6d1f430cad19d235650a9046b3a1eea1ada1ea69aa61815dcca8698930d30d30bfb3ad29e618e5996eb283ccad9a6be94347549))
(br 208
(br 163
(k 7 11 0x2ca59cf72de2965bcab9522ae5d45baf216516e51862cb9332798469661663cc6a57d2ea5486683dcd57345691d5e57b0475790f35f5570f308528c44aca2ee6742ee51af2ad9de2fe62c534bdace33a535810cfb525957d0c9aca2cace91d5e459cbc8d8afa6757706eb2a5e5750be88d39c39d790669822b415a399772e4db0db21c2bc5e4cd0ad2e4b155c5fcbe8be9625e48e8474931ea438468ba962cf8bc8f50b73657756cd3)
(br 166
(k 6 12 0x15b15b52cc38738738d32a415ea1b0eb381a739cc7972c3ac62ca58c11a68d6503fd676fd915ec08d16eb29572b6bd8a19b307f957644ceaf65956761c254bdb022f61f57506994b6fc16650cc5b7e3fd7b5b4d9)
(br 151
(k 7 13 0x5d464cbd88d5e430cbdafa12630cb7067afa21e738d907397b5f4679952bcbba8616f2f6bc8c7b7eb68665a32f21aa1babab2a1520a33d44983e996778cc9790caaf2ce8548b92f27aa86be86c9795b5632923622bc6c9810ef19d1ce332395495b57d079afab7a961e62f219aa48a597b2e48d0c106091ab69b227e5ec5245c8a352c1265cac67785ecb3066a92d1861d4964cbc839c778bb146bcac62da334d92dd65)
(k 8 13 0x664675811571b2bc8bc8528db55c6bd635242fe61c930ceb0e6583cccb59cb186cc3bdc12861a6bd9e61a66d97755c2ae7795e1752a4608bcac673afa0850fa5f4bab821de2bc5688d19a15a8eaf208d30433cad08d6656d1c108d1a50f334cad0f30b18c32359d5ec23473a3abc83045c91a1b656ada3c8234c12ea5b48903fc61b3a4685e4c15b4674950fa16e669b20669de2551d04899a2543eb3a3544286c4cd33a1ca6a91a3362eea58b78ab6c56d0619a63347b8699ca11e5fcbb83894b2ee2157933a778778a5af236c798b35b4ad52565))))
(br 88
(br 164
(k 7 11 0x5794631c5d8d33bc798152d5b3a0ad30c50cf355d7d0bb8ef0c7b3aa18c7adab086ad4365433456afa9787385b8e734c64cbe82248d6740e47d0bea9611a5d88eb2636266af2778468ceba2654474be9bd6642b466af2bd8428e887fb6230e5f59967458c52db15e56d59419a69866d9d19d5f433abe8d35e56d0be9ea334334c30c324c5d4a550d53)
(k 8 16 0xb098d2da5f451c8e83e85d9aabe8a998f5b41f45b8e716707b8fa1357d2c25d5431633bc39c50d8f18f59d6d08519a46a9a0a18ef1f4668b19ba674ba91d5f41a6b397551c5b46e8699ce214baaa60d347c498cb15e37434ce70e758d4d2a5a906aafa2a60f2215652b41e51d052ac24682ca374bb4745958d07d1ba6687a9a95f43745845da3a1a63948d0a3ac266b3a2148919708910aa983941de7f8b72148915ab28ceafab6b3215a5f45ec7799a5b40cb1ea15ace9debe97758c39c2ac668394cd6554311a2a430c568cd34d531c50d36743dc15acb9a6bea8e18f28e2c258caf0bb2ae674674af5f4ef0be9de1e6699268e8ce852ca39e624c5f4e734c6044b885176334b70728cd0ad1b4428d2778394ad0e72156d59579))
(br 232
(k 8 12 0x17514d16a32a31a604b6a9a528c103fd655b46a45ecc316ea691a6c815e294b72da97879877ab65b57d0b6aea1a656aa61aa0bb3fc8d046b3a8e96d05b9e65b44695ab2a9218225452859ca3af66a4b091a0a564414aa69536a54314317d19eb68ba97d2da2b5530cd15ab285959d32a46a923486e81673fd915ecb6a9a5d46745d45d56d15aa9a9231a29ab682acc118753553039d4d153304bdb5625e54d8706ea9a675635f41545b4a68fa2a636aead486a54d2ea1825d57d51ca9)
(br 52
(br 256
(k 8 16 0x72419550c77b1e172a383e8cd5f4654beaea17d2e4778c6873afa172b9a865d54d0b197518f2eac3a9a51c0c358c368cd4bca991d0699cea68c39babe86e83eaeaca95217d30ea6867aa6286286a696714d5f4b95b5a914714363410a6087795a2a62aea39952a41de9794a6681f4528595c12b4a39de1822a430cad34c15a1827baa6a1afa2a61fe335650d319aca87fb1a4683cc5c8549de3e85499a19a2ec8d1631e62c62343ccd3594ad17d2951d0a598714b30e7faca2cac792f06d99a294674a998f2b57d01eaa99eebe8798d8b26b29875dd6d5e42a46552f0bca3a6545e57d5dc19d6c48d1615b41e6b685b59d17933a63db13bcbd95ab288e9432da2ea5f43fc66ada568be8be91d5e4a954d49)
(k 8 16 0x14d3024741b3635a90e7644c095324c5ccdb0b9b220dd2a456967605470b395719ae294723abc8558db193296334f30ab51d650619532b6d4860af2be8176bc8d92c2b285256508d5e58f0698c115abca8e5f40c15e5470c116367456afa5482cd911c559d4d5ec58c31ece833a7f8cd23464c64d9d2b5795942fabc85f4c1292b288e8bc99ab0a5e2c26a41a6468ad23a5f57951c2e654a9a7782bce71670d315763c5f50f1573dcc3af210e30d6f54c5ec654b90355636a4b3afa0a565428c57b1e1de3dd7d5e52f0d998f18f1ce2a57d17d59da92c2a6a862ca2aea998738a0cd54c19ab298258454cad36c2aee28d4a9a52861d4d2f232217f5e4cf08d365653fc5e464d6530e1655e4ff14d2f252a5e179304b283047b91a2f25699e4bd9b054ca6b226c854dc518718756d4d6a454d49056aa633d79061d79644b08b0a92b2b1e392069ace50cceb7ed48ce8568ab305795f56d))
(k 7 11 0x2a618633a7faca51c6bd8d2342bcad1431821ea5aafa2da28e54cb287f9262bd9d12f2a616eb290a448ca8e28d314a2da6554354c5e54705e4ff0c130c8d085042b3a5b99ab28b68668d497b30c8d0bd9432dac894a6054d36432a54c1fece97934a6b565234584a99ba16a37452afa14354c675652b549)))))))
(br 164
(br 142
(br 161
(k 6 11 0x668b19760b53bcd31ce05daae17755cd35f434cb08be946655872c64785b46791e11e3cd9d0a35f56f0af17d52c698b0b0e4fc2bd6f2ac16e5f4bb354186ab85f55f34d53)
(br 89
(k 6 13 0x11e3d56f0f352c1527fa7e057cff2ee16522cb75bc6553f07f52cf331c578559a627e52c2ac479a67384c8d50d339d63)
(br 188
(k 8 15 0xa92d4b7857cef4542bec38ac95e34c57d9915f2b2c087f9371892d46a86aa2ab1858cb51596956f2dc2d4cc97b15e0d9332458458d2b326386397618e57aae2a61560fe22c499af6ac5947fafe54cc717718e518af61dbf0d9852abe2aeadb4a34a54ca91bd0deaae548abb4a698638d51b65d816a7995331d6f5f430e2b431d890beb0e6a96a16acc8638abafa54cd30d9989332354b51ceb18778f514a4dca99991890ad34d7d6f42ec42c9198e18e699872ded2b260be8d223cad16216f6c4f306911a15a234ef674cd)
(br 206
(k 8 15 0x4fc7390b0e70d92d56d0c79631935dcc3ac254cbe9a6181306b1835ecaac664cc3aee0c761d5b1634fc5dc5f5932c6ab858c5b15e61d6f3bc16e0bba8eb085aafa698a939c6c86c8638aa0910792b4c715628da51a52a427e399772d454cab8bfaee4fcd33cc2ec2a9a517d156354b51590b7b4ab28cdaae30e5bd5b0c18aab1856d652ae58cb51a72462d57731c5bc6a8c7454ef1f422a2c224cb507d34c1263e8a91226382a45a98e34c7504496e3fc4f8c33342bcd50bb1a6469de36427e55cb19762c6668d336c157296b08348a931c6cbaa2ee296c4b7a08d152264d918734da51b32ee2c21ccd310e5a8d99a5334f305ed4734c1a6b08d555c34d4b39c6b)
(k 7 12 0x15e5bc655630c715ec39de1562ee799a60cd1a4db0c3aee5bc3fcbbaca6c85f5573261a6b198739c5dcbe8d2ade58c60cc49872fa64d653d432655caf97d694b08be93f15734a578d316161d891616b427ec48b0af661c15eb0b02a682ed3f1890d36945a8ea6645bc698694bfb669f9632dc2dec48b7b4ac997d0cc9de34cbe8518d3624356638a31a6d2b0eb2834c604a91245fc6258718158cb096e187594b1851cd317658d6164c5857d6547d)))))
(br 127
(br 188
(k 7 14 0x3bc5dd9d312a5857cc39bd52c52da53322becf9691891ea5656f5f470ca98ce84c8ad66448cc195e156728b791619d60ccd52c52d875b452c2b25daca1ca5b466b2abd86f4ad17a5b42da5d96e16233a0d256aca66ac60ac9de3025495a5b575)
(br 143
(k 5 8 0x19705bd975f4a9187296c48b18bb5ec1e231c728bb5f458d4d17d6555f)
(br 215
(k 8 12 0x2ca5bc264668850f119a469de16ec48b292316558c61af62a658ca918306959560d6519705daeeb2ac60cd60cafa9629632eb1b0e0db17658d3f5d48f077ade5ed7d0b796e37a3bc5bc5daee27e2eeb796e30e4fc5dd6f0ab5eccd0bd0e52b42c45699ab1aca0cd1e2b186c8c195636d3f0d5a7e5a43bd6331c58c1cd3f2ed4d0af99a0ef675632eaca8d398933a5d46ac728ceadebd863b0ebe8fa29a165334b715212e3c466ac62fa534af16327e5bc7a8a9312638a68a69525d8ca97d57cb3)
(br 206
(k 8 14 0xb796339431cf309909116266844afa778c18bb2de52cb18ca8ca976bd91a2fa51c30eb1a9a54ca913f17f1a72fec18dfaeea5860d651836fca9ade65465563123306c3ada1b60cd36c334ab52c334af03956d1dea597602354b2ed830cd0d92dcf314b1b6b1a7e4784585899a11a156788d918e2bc5ecb196f2ee5d8559cab68be8a5ada30ea98a996d5bcba831cc35a421d6314b2eca918318331c2caa595e1569f8334f31592cac1ade296296b28b2ab62eeb7b0e1962bc2bcc358c2ac5dcaca965d82cac3ac6ca9de0b1b0e4fcb78ab31c70c5597613f31cf30c3a7e6c8e71832ee5ecb7963394b71f45a458d6532a19a1ca3067892e1e25d8f599b30e3fada0c754c5d8cd2a412e728b28c3ac65bcc72dcb3)
(k 6 9 0x1761e22bc2ece50caabe2bdd35ec2b4654cd17b2e660d4d17b2deb6a7e3125ccc18b297d2dab78a931c604ba9651653346256d392b183954d0c09653353f0e72bc0feaf8b28b08cd17d6555f74cc715f5b587)))))
(br 122
(k 8 14 0x1aa1a6ba8cd1592a615669825cf70ab2ec698578bb0a3aa669aea5e84dd95335af2da0698e261daf0598aa4c8af86ad811a3694deb5e17b57cd78d7aa6c3b121a615912f68cb795730e1a6a98fa3065dcc395323daf5d57d1470bd5642debb99554c0f42a8d58c3adec4828da51764c82955332a2c4c396f5d43123e81f56916f54d752a42ee2a6b7b122d22eea9aea5a8cd5f41c51ab6255f0852eaac9e215e558264c4b56356baaa668416630c5dabe16636c61aa6b7adaa182ec564f114a2c5751321326986a8d29d50a58a95ddbd6257d11a0558da174734b562454c990638f715ee28f12145645e92f162baada33579)
(br 97
(k 8 15 0x2be30eb7834d5f02e8ad57cc71872debb97b0f155c2ae67aa65d57903c54d2faab8548d354cba85f59f61d9d0698ab176be8d5ac221ea996f1ab24643c31291aae5a461d7514d2fabd8afade1a62bcc93c54318733a34c0692b430e34ac260d4312f2ca54d9d0f31e2bcada1a62bc50c3c59f0f15ecabadaa68478670ef2bc58423d8734c2d257a9a057a9a30eb0a862aece8ceaf2b6afa1571572a6b6b3a16534c50d570b15b561654534684685795b42dc778d31ba58b02668bb86682ee57a8656cf11790bb9e2a1976bd887b0217567c50cbcaf6698675a117d1536745d48f65c5f54323e0a515aba831dbd5f466af2ab83bd6510b2f2ba8baada14657adeac8a98a6a3e3bcb78779532de2ec8f26e3542f2b694d31c28ca185846923c9b8c733454c9b9ba0bca46312afada33417aacaea14a31e458a996961c6bd750c7959674c096d3354d3c563)
(br 102
(k 8 18 0xa90579de50c558f118e2fab786daae54c30ebe844aae5a4d36741a6588394b11deda9b90b1674d6ac219d0b73942dc4f95e778beabe1e6bd8be8ce987584d359431c578bd95734c16e638d31b6c3a9a16129a349a119f16f4bc4bc34afa13e4fccfa9a3365f4c38be8db52d650f316e36c69aee1ca34d536741762dcef15334c2acb795336d43031c919dece8919772fa16ea19e61e6599620d26c425ed08b1675795b4594675691432d2be8c382c5870d26995758461cab816ed5ac260c60d7d2a6a18ce858ac21b69f9665e56d1612fac0b2a0b329418e779620c72be58863aee4dc4dc072b298e584a69de5b8b093736c2c46d8a554d630ce9a633a2b4ef0b0912be82ad7b18134a235a3534584306b1981675950ce9772a63981a49f3c463827ecebda5588f06d9776759f06db3a654b35b458cbe96d5e559)
(k 8 13 0xbd0b71ce295750f12b42b45d4d51e25bd9d13f2f65945997917b50c52d9d15729630650cbc9e2286ccada33a306b68b35bdbf0993321462a86d37a0f133ca5a86286374624b08fa22428c368b30cea96a18559764c852c992b4e51771a66f432ed29bd55cb7af25d57d0b70b716f375751632f62dd4d0264e50e542d6f1755ed7d0e72ca16ea68bdafa698a59572de2debcada0cf2ec698ba9560cf3c47b946a1b463125841de5296d17d39d751aa1755f4c0b3a0d339c2fa699e2214bd0d50851125b8d337595))))))
(br 166
(br 195
(br 142
(k 7 13 0x3245c92632c798156bf9de2e47395e0793bca30294f31573024983cc7d32c6e98e548ba8b9115644b08584a9ae62bc658549ced48b093217f39c3cca96245845c8d4afe649a6152584d499a18b6a462d91079a7e296458d792e314579fe17f1464f89308f35e528d785b91e5c89918a638cb967286322d796531a674c08c554cd9)
(br 127
(k 8 14 0x302694c70f30a91e6638e56a42da314c70c76a431d890f34fc579b231a674b6872b12b480a9624cb52c2ac49a7e0e74fd690931de0a935249ae62be59c152c49e23bccb31c1263e8c496d2d2312b39e239caf0b323e0a752ccb15e6684687f1160ef2ac933940a931cf30af2c66185fc9736cd967c36415e36cd958c33472b520e51e2b1b120cb6a43cc2e4db36411665b121de57a961e6166d486c9b69fba631607f3c56719719a32e7286c8e70cd2bcf158c2ce7387797b32c59c559e615225c6c9b6a5814eb98729265586c8cd3cc6da7e33a59c2b613e799532a58915b2ce54cb1b2e18b24ccb95b3bc3bcc531db9)
(k 8 15 0xd30459e2d5b3ec48468c76a459c6c972069a2a1ce5783e9893c59f5a46b455cb9b6a6cc7a4ce98f0c716221657a4636d9f17d0cb17d2bd9f6a467cd90b923e214b482e51f0b92142e4af11f1de54b7215e31cd95dccd077ad236c4bc4bcef0cb48c32cd50499e21a6779921a61de63a1609314650c1fcb33dcdb04696632c42cbe8d092663cd304c9a66d9ce5c82cc0ce499a6738598f736c9106a8d48b39436e4e50dab726c850c85126778728479a6739725b89197714319a8581f466b721966a96e30642ce72bc3643bc59c729961960f16e50b31c32ce72e42e47b8f11ce5982a43dc3f9b25c9b65282dce708f1721727395334c63463d533646342a49331c31ccd08b18f5a4372deace0da6257d0c09720a925d694542e432d696345a4af0af0cb18f1a569334f130d63)))
(br 223
(br 127
(k 7 12 0xf128e17315678ace5786702ecb759c599ca1561ca5d8fe2ce0e759c3c4c32bc8b0bd96d0a90bb314af3c42fe48c2fe39ae6579de1763065ccef3945b4d59e6a58674b29561ca1ce13272862ad255ae60c51deb987282359d60c628638bb62c234728e759c5cd8f2ac93073ace156bd82ac429ca334093624c73c423478976b98638b9976c196616e0c71ac59c935cc31cab0a93125b4215813065ecb33cd3f)
(br 142
(k 6 10 0x6ac364638c088f2fe69a961debd82dac59269f8564634c0ac22c2598b68acb4a5c9a6172549ce1aa296b095e1aa54d57)
(k 8 16 0xaf2e66045f4624579e2ab83c4af5ec1962e54b27e2962965ec645576e5770bd93f5b4d90d30cb0578ef27c55878986918778e52c56d05ecab16269a8e2ee5bad26683bd3f0930c6956789a608d17d37a0e65dda50f4694a588d634d310a364e717b34a1dea598d1692f61ceb6a7e11e2cd8116d55ce51811731fc60c234b31a62edb33dc2ae32ce51de0cb2ac439a66680933c473b3e1e2ab9a6618a58858d339452c254b68ad39466afa1ca52c3953f5844fcab98e1ce1caa597b354296b08e73640be8d27295631c6a9ba0bb5ec2ed3f0bd9614fd8119d1835dc34d471431a673a960692945c8b7186669de37a5a46f472afa6241fc558c7a7e5a45ccb6aaed281f5610d32cc62b0217f52d8d09908b31e568850e74fd9d3c460c5dcbb1473c470d8114767c50d8d0691471fd7b0c555cf72bd59)))
(br 209
(br 102
(k 7 11 0x52c9f86d8a955c3142ae5cb16bd85c847ca9645630b99614fc2a54b0b958da91570f34fc2947f8b72bc14a28cc316e36d633643fc16e36da11624287f96332c12315651cb167caf0b10ef1e62c6618ab0c33fcbbb3e3481a6ab9652f6bb85b8ff2bc9f8cb99d10b2ca65db358db95a42bc47c5797b34c1767f86386394a8582bc65ad2618db58c36c55a961b23cc5591f4fc30c5dcc755d59)
(br 127
(k 6 10 0x18a2b65d82bca90972fa7887798e18a56c8f85dcb70e55f59d2ec23e6388f9766581265d9526dac60cb3c412e6d9b20f122cbb11f15672a9603e8e61833bc931ce55824c7288e95e364bb2dc2a4594c73cd3f)
(k 8 15 0x42c196858d3394a1b721ca6cd691436a432c5b8f111a33cd910b15f2164bd8b2867786994325e73824cbb1a66d8a1863d435f45b852cc70ab116c58368e558452d7d3bc1a65d57d0d32dce70c914a2640ea3e8b4a86ea8c7916286679e21831755fcc08b997b5f4694c0ac2635af0ab8e75a4be842d7d604ba8c0b1ac58bb96d17b2c67398f50c34c58ca59ce8f972ac8bd9690bb87397b57cd35643c4458acadaab811e8f8b09de6985c92e2c2578c098e2ae2c25797618e0af63cd991615e6cc6cd5f5f42fac88da9e56246ad814bc2a633cb4a2a6359d2b678ac66185188b2a61e632c2c622cef55c6c98e16160439d3f0afb16a582ac9314b2e42ace70931ce312ea93212639ca91b23a8798c597254c478ab0ab39c8b0b09ce50cb734c24c2e5632ae5d8459a91632dc52ce71152c22ecd52bd1d)))
(br 127
(k 7 13 0x1471cab9872abe078b72624af0d931272ace1a919e2e4bb15e39c32236c973642da4c8b9394234cd0d901f4a936446b3a3226842a5ab0b3b22cbb7236a644b6b1278ac61a95b4b382dade97b59c8b0c198b57cbb97317d59cc496d6ac5b459d891ce19e778db58d4b06245cace1ca5b9a91893661cace96558c2dc395a92cec19761a12ec5b583183594ab0e510a1e25786e4f139cb305c98e07d2dcd93cd3f)
(k 8 20 0x5dc5dd4b2ae2ae548579b218117d2ce6cc36cd918aab97b5b4c30da8beb1659c316c09752fad49431810696a4a90990ad132214be8b712a0692b44a952dc8cd192c88e68b30b316e324c5b2250d7b085b0260c669b531ab08306428cd31ac896523462cb39435b4b93120930932ecb90af126638a98b939c1f41a56d17d6042b4b93c42e42ea3e87518a78895364364cd30d6319114b6a4649891610b958cab976034b1a5d4b92a41aa7795e0f34fc3cd5f2ee3163cd571ba638ba83e8c588d5b4b92a66c8548b93351d)))))
(br 172
(br 188
(br 155
(k 7 12 0x3022bcb783dd8f0e50ad1326295f1dec08579cec68db83bd6321ec094b0d99bd3bd575942dec69636541632ddcd15f4747785298a17a63d8d03e885694af8793121a4ad5d40af52c2bc73ac619363d573bc55c738e557d7d)
(br 163
(k 6 11 0x674bd8c5aaed28a599d64c3dc584cd6041a61963167b85798b34d5769433452ce51eecf8698ab9cac98ea95f07b95ed2adebe8b78be981326156bd9a68e82e4d90af1e24746997a67416e5c91d2b575)
(k 8 17 0x16d16d34a6541eec58de8deb92cb98f1bd65465d9d1c91c93dcea8679ca6f59f5f5570c5857acedc91f31ec68b6855da50ad1776cdbd2e455ccd1a537a8e98d64c334789b923a65442c67cd1abe31a19aeaaee33a6cccfb26392d38ab9a71c95ddbd5f563057b363365ecc32be3366cc558578de972474d570c2acb698d23ac582dc5c9932f56119310f55d535d434c5cce53aa2ee15a39c659cad286e48d1ea11a17d11a4c9ea2b4d30e718957c2e5530f55dd6315f3fc2f4568e72bc604e5634694182469776346349f33432e56873afa17a3fc5f4b935447c1fe568bd5f5896f42f40cb3c48d3d43bcad2fa0e51f45f47295a5784699ace8429a50ab9773d455ce70f51fe3359d3042aec597d34c19ace8e72f67285e8e715e1e62bc5caaedeada34a2bc64cb699d5dc2aede96d2e413eab8f33346f5975954b)))
(br 223
(br 155
(k 6 10 0x1812ca0f56657d13f13f29639cef16f2aeafb5e0f75f4b28b795f6358b0c70669ca5b9661bd1812de5cda5474ca8b087aade31d8d19a3dcc5)
(br 159
(k 7 13 0x2c22cede80ab2ecc994b60cff2dece87f96733a2acb099a2ce17b17b2e4e730659cafb16316b785981565db062f673ace7f82f57b3022bc394cd1feb0b1a1835943fd7b3161ceb382cd8d2ce594b90b35bc62ca34745a43866d8ab63c2ac214695672e45a4f139c674878b298f2ac73b060d2b0664c930ceb8664cb33fc3d4286559830d3169674c1b16738126ceb067fa961ce1827a95757d6d)
(br 161
(k 8 17 0x354569cd156bd8bdb52cc8cc86aaaece862cf70c11a60993d433c5c9ee5d8cc9e23122543c5cd6f41763c4af39427c6985598666af60c143c33ab49a60ef5a46795e0d32bce519d2f67bb3e1ea2eebd99d64c64c664f10f11860e6578bbb266983687a8f7694bb199334de8578cd39557032e73b325783d5991de5d8cd18233a728af97734d4b5f4306a59930cf2d2cf97b17b59c6f466478b42c78624c7867af678aaeb6843ccf97b5a45ed9307b9935f45f4bb19aabb2a2ce43c664d4815ee1aceceb3e64c39c06795634d8f2bdc71670f163cc33163725f5775ec1830c157cf50cf3647397b664de8af9a611e2da43b3632e578739ca1de33c728e71a62bd7752d8d)
(br 165
(k 8 14 0x69869b4a7a822d9d0bfb3a699ce2be1231a63fd7b1de1a96647283f8c734d5f5fc15ebfb2e1de5fc39c578579de2fe69aee5bd9d0ccaf61ce6285fce70ab5ecd317f2bc32cef08d395616343fc3fc634f515e6286d8ab0af39cbb9a6394316c68674af2b4669deb28584c499d1232ee47439cb919b028ce95b664d30f503e9ca578cd11e15e1772bce562cef0bf966deafa1ce157166bb8ccafe1fe15e72b1219f55c5bcb37b5c10c49ea3c4304ff2c2334584af31467c39cd09ca39e7a864dc76645bcd0ae61895bcbbacac5833cf50af1ce3c47fb9e1826282b4af19a778468579e21ea778599ce18e6e84689f335990ef15e7285dc2ad2367c5786351d15ebf9a613e2f409317a5dafe22cff0ad2bdbd6756d)
(k 7 10 0x57828d5767432655d9d34c302674c595764c18277ade0852f4f7199182734428558d33357b5945ec584ce9930cec0aab8788ab15ebd9a63821deceade1462ee3bda52f60a33bcaf0d2972699ee0ceb265ecd32ae3dc5fcaf6657d)))))
(br 202
(k 8 15 0x42b422aeba972b68374d565c18f5ed831751752ec72b2e64d7d17d17d32eab96333457cb398f1ee67c63c354c5b2e5f57b18f64c66831e6a976172c98cd2c2b1b1a1990b914aba86a9ee33a584e55f42e46982aafa2bc2867b8af1e20f1295cd0d3675752f4156699ba19d5bcbd8be9a666a8e0b92c21cd2e575073b9a5287395e33a594ff2f42fe60d9d3340ab47d9b2ca1a6334b39432e4354f507397a578668579cec58584cd3fc1765bd7f3521cab08cd0d53b23fcf52358d0af1aa2acdd0a730633e16e578ce99a8582e4e757cc49655b53f0bf96307d3bc5bd8913f18e5bcb1abed78af88d15f334b30b196f2ea778cd62c31a5e8cd31537)
(br 161
(k 7 13 0x1aab4839d4b18f2c2b188f9ee64d7d1935dc51c5dc51a3e23e33d8d5ec316b48c1aface860d9d31a32e60cc6af62f658d7d4746a43dcbd87b845976176bdb326a86dd8d584c595306f4afb52116e697a674569e21a658c7bafa18f634cbb26ba86857719f296af89fb3a3263355715763d6d)
(br 155
(k 7 12 0x2ca1debe9750ef63417531c57a3a3345d55f0ef5f47d0b0ade64cb196e34a2c22b42ecbe9a54743d45799a77856da5624694b1abe11d15b1f4ef17a1de568ababeba82eac59de57d8d23c32611a7a8b19862bd8d0ad6f40af1e4bb18d1326c8739828e85685d8ab2f57518d334c5)
(k 8 14 0x33a15e2f56f15733a668605cd5ec584b483bd813dc5fd6f18b5ed7d0ccb26326584695576046957b2de33a2bccd47418947c57d7f0d93158d0d31a72c262d8d37a45862c5bd8d22d9d05cd9d59593023cc11652a6699b62ca5599a0bb1822bc5fc579a67a869abe15619d5fcd315e73a3a057b3a7785fcd362c54c7398947c3055f5f40d355c67ccd326c583958b62419e624f50c13fc39caf19a628c195708b2fa3356f6756d52c59469d8b17b18d60561079ade19ac187fb16ce86a8e70f317ab290b5d43745e8e70b737a3345d4c1b3a58565316dc96d0668af18f5b50b08b33a64ce716d6243fcc48de97b42d7567c1a6ba834d7f1466287fada2fe354b787998e1de5b4ff67431c698f516f3cc5191e0b934c1ce6995622c5d8a362c3cccd4753f))))))
(br 178
(br 159
(k 8 14 0x3cd991721de3343355f2162d21de5c96e1665b4e70cd2bd630d9191654265812d22c633463d9d66431c16eb3972b69ea0479721ca365956340b73ccc09b25e8364b491ace85b8cead232acc8799b2668cb9910bb6741b25d98a19a59ac60ef1b63cd8914b32230e08d6fd4b176c48c967464c31cf359c3cc2242246691a3242345d9b2ce8468d91ceb3b321b262879864d6f2bec4966b69fe19123c304b307f9e6b380b311a799fe60849976c4839d8905796e639320e758c12ead84697618a6d9893fc28c478b318a9b96f09931cd909332416e5c8ab18e33a778798b934c3bcff0b9a8e578609b609f3fcd90b10b7264d098f1fe36cf50c49561a64c8c8a6e08d2cc34c7d2e4e76651d)
(br 165
(k 8 16 0x699e636c36cb4836d7d1e6bc9de3643bc3bd791b61de3ccb91b2b682e433c6d8cd32c579de39d630f319d1ce16a6c85dcc39e6bc829c2ecb5364b38b90659b239c25cdb0d92ed990b9332bc91ab686c85384998e2f2304cf3cc2d4568a732c334bb57c6bc39c649892d2ce85d8459e6c585caf215a19a3049f32c2ec4595e778738d919a629fe0499823546341b434d235b4634b69b65f4990cd2c59906d8892f456c6fd8b6741e654d23069a46558c59b631c2ec579fe1261567f96ab68c587f8b55b42358d36416ac596d132beb1218962c2dec58cb8f36fc34d776756904c9a516a5e834cbd6f42f45a9bd5f4624588a99a52645aada0692ac468b1335793d42ac116cc85c932738db02be598ab304699cec481122d4cf6243fc5c9ce264d90684624ff22cd918b16659c3fcd91726083325c8ff30433c599b2bd86c846961362608c5b12af8664932fa624d33cd1d)
(k 7 13 0x7a95f19a0bd30c36cf51812c6be8cd061893146778db0d91b6334c518f5e42bce70cd0c71f4335793cd1d55c3d4314bca3a5dcb1ab60bd3dc6985e4d33341823945797b3347b8674bd85c88f55ccd34d7717d1795d4664cd1790d33357b0af1eab7b160d32f4332b781a56134ccd60439c478bf1992f2778778bc972bd855873b3257873862d9923c19319a69ac2bc95306cd99316d2915182334b955c3bcccade8e82acef3fd47)))
(br 102
(k 8 13 0x2964fca19a514727e2c6a1b2a1626e57d0d31e652c6553f1432cc27e79962b68654b6832c5dd6d05791ece9de3ccb1224dcb322da6b4ce97d0d1ada286d6852d236342daa5815e69aeea3afa588b68a19625f5871430af0f351c7f9620b7a5e51cb14fd951951ad52c6b4be8ab9636554328e14b3fc3fcf328e588d21570ef52cc3afa655b95a44742e415e778d2a18294ff1e657d4b06917750d5315711d34d475e463427e79ada31a468a3b2a6e4d9)
(k 8 15 0x32a5b4c19770598bb50cb69375f4316b690b54c2fa3142f4be8db0d916a304639963522e4c097d2ed5f04891a5f59d011aceb1208d675834bc2bc9798a54c2fac5abeb6a960bb1666547998f5b41955cc2ccf36343ccd1973316b6abe9f83bd7d27ea39fe0bb1b61752aec9857adea385a95705b8558d351d152bc1571cc930952bcbb50cef29605e8cb304af8bf97d2be69a962ce31c57cbe9a65e557067aae29669a86798a58af09717551c624c199d1896346357d08d26411ac6972a59822fe0b95f4bca860c4afaa58b757c64c2bd4b55c604bc94b16a2bcba8c9972a39a673a3a0ef5f45d44bd7b23a1e267c5788aa3ac3866491891b12d585d915475570af8c892355d6d0bb2f4474af5bc2ec5f42fa5e8beaea789954bd6316f2c616d3c4a31a6bba862f2ad810f3c48aa86ab96354cc3)))))))
(br 97
(br 195
(br 162
(br 166
(k 8 16 0x56c34cf12a434c1a6b0a865b41fe75af60f11fead94312647c8b0d355c29cbd8932bcd915709359c34cbdab69c8ad8588a934c244322dc9522e2448b195b1f22bda91572c62caad8b2b2e9c99a1f250c8f9ba2ae2c650831e5fb3aad8d0b166bc684c799750c3cd1f364a30699e219a7c89c8cb99a604dd0cd1673c41cc9c9badc82bc669f2d48c08a50cb1a6788db1f254819ab8a860a750d7b0a516e0eb684d9af61753aca902849f42c5b98e34d671671a622a1fe73af6b283fd7b32ead8644ba94a36c5c4b397b6846458f55c5c47cada6cb561f236406c9e2334ff25ecb95218f364698c8a1e5c54354c31e6980faab9a60ef24c6991a1a673b7214a254644645a92c260447c47c970d328649b662f650d8f1a4322b195b2ce11ab2b4231e39d6d0e6952234b683ac46ace23e59d570eb1d5a517360439cc092ab89b218f3acdb08a97d34c594ef3540fa1262ca56d811cc4b8254e72a4d33e4b9)
(br 142
(k 8 15 0x18f0d53cc69af236c6e8e70669d61f26e8e759c2aee09811f234ed48758d30893bc3ac6d95231e7cb3a1aa6757956c65ca1ade2f239cceac605390b32e66856873982355a555c55d811435bc31eb7ac62deb0ae20b3af65796f0930dd5ec655972e25bc374b7a867586cac69787382dc50b3a099674b785098246826ce713e5a9b21ce5c82d56f1de36c16ad29a67c8b0844850b2e3e4142778d323d9d1492b4cd59436424c6c91e0a10f9365971b65485ccc79493acab8d350d53)
(br 151
(k 8 14 0x18d1e26a8e70758a1ade469b21ce16f132c69b24e8c78a516e16e758ef3345dc50d6f2161d6bd9ba075b2a668c78654eb2dd9d0e1b1e31e75b1a0d950c858b7374654e9b4216e33485875a860d9694b79bab887597b0cb9d66686aa862726e8bd9cebeace0dd1b2b397717323e59cc0ae25256d0b705eceb2de469b204d8eb674b09b2668b78eb2f67982bd0b16e6a8ef0eb08d2e66c9ceb28b78e716f3ac2de2e2499d6cb89b54c5b4364f116d2a436439d6d1433751f0c73bc3c4758dd5bc1de294cd0cd33a6c8dd42d63)
(br 169
(k 7 12 0x2f29c967152604930f11b65f8df8930e09263d4704e743d7d0d52ae17e22a6046691e302b3b561aa2f2ab99d29c6755b19118159c6b59d2f2dfb1e06dade0c1097334eb19d364ff2a59705f42ead5b1e478d61713346acdd1ab3646d93e65c55c738a109caeac78878cd27ca7039d0f22a3c4d324c0cd524eb097374674d95bd43)
(br 178
(k 8 15 0xd52d42926a9a61822c634a362c09a61666c96a2c4584b95b41442d4d50d53e44e4890af2642d4a10699f25896d03bd153024e48f9a631cb68eb2e416a5bd9d3647d0b91a73b26c8e6a721de6a86c9393d43042d42dc6d897304a489969463c478ff2c617b3fc7336465ca4ade1120e734cc11b61a523c7f997365396741824d85e4e72922de6c96a1a65bcb11612e56d23415e47c8a98134c0b3b1e2bd3934c5b5813d422a2b69c981139302c79a631c659de22a6042724498231cdb0c11a67595a0f534c1f211e799a6be83e4d32dc1360ba45865d992924e4895f456c346ab89cadec79631630539a62eaee4784dcaf2c65b9de0d323c5dc69afa2dceb0b18af2dc2c65b91a284d90224eb5ec5b82459d15b19d162a494216322d7916323cef04f91a6c9fe11e43cb18598a73ac3fc2356f1824b807c86963d5b23e4794629c24447c892b4d30c79de304a136ccd)
(k 5 8 0xf159cc082bccd0dd32e3a6beb4a2dac0aae5bc3c46c8dd18f33563))))))
(br 164
(br 117
(k 8 15 0xb08baade5b415231d832e65b41dec1ac233aad8c49835bd1d0648cd31263cc1ab6584a1860d612de97afa2da5bd7703bc7d2da1750792dd6f2b4c904c8a11f4d917a05885d2859d047942324ad2c26686696134d65063cff17d1461465b8d36745f4b09dead87fac616d3c4306d5ac2a18b186fd7d50d695345340ff18cc0ba6ce89bafa6e443c3248f06d63cd30be8c48b4b3a5f4ff2de548b4a5ecb8c485f59515ab48c1aee13e2cd611835d443ca717723ab7a86a988e854d3117d50c50d695343762a6ec8674bc535432b45b46ad7d0ff0bd31cb7a3a54cca8d28ca9e23646e8cec482645699f5b45b54d07f89d32cb786493e8e88aaca1e2bd9856c419a2f4192669a527d435855f)
(br 120
(k 7 14 0xbe8a1ac25bc18e43cb19361aabe94317d65c69aa62b654c54d9503bcd356d77066ab618156cd32a60d35dd575f4b1a462861625dcd31976256d05dd0f18e16a18e624a113a1e44c48b354738d35f45f42f41c4c299a6396317d34c275956b418ec48d3069a86b08ad5b55f023d8f2bed59973061835b46755b5dc5b4674d36041366395b2be5b4ff1530498c96b4c1ad256d630cb8d354c518ab8d30d357dab4c54d)
(br 119
(k 8 12 0x5589d34cb518e0932b613223c568adafac08b08752fa4e9a62a4b799216a0f211e1eaad84894e3997734c15b57c8aa3a5344748a8a72ee58c4895a274c7063aca18e8e857cc722d6f3545a423c69abe56c15a8e847aeeab8b1a6e0478a35dccbaca57d6f16f19518328c56c8b58cff09d05dc6923caf11a2442848b3540695f41c45f4a12c455c1d49d1a758cc923c3245093607f8d2294a12441a457d5b22cc70c185b48903b91a58b3a112274d79924785b5ab3065bd43584cd)
(k 8 14 0x15e08d1cc4b9572c6306a98a993a0a958cff36454c23c8f97a6986c89d2a66e9ce14e05b9465dc5856d3656f0648d557ca9857afa4dd571970d50a1334474a6952af96d0af965474b731c54caf85ea625b45b454c4d99a648ab86388f57c2ee4c9aabe86496118e5b9a67986e85498e06925c6e99a3542ca8e8b2b2a2cac288e98557c35e34abca3a375891531baba85d59550c63c7f85298eb69b211d2d2be9632ee56cb28538be96532e47aa60b75e45955311e2ae6957d04cb4a5f4264973555f34cf5))))
(br 166
(br 169
(k 8 17 0x3643646e44985399639c5c4d93acff0b8926978cb8c68ff16529c14e25cff0cb5c43fd690cd302b2b2e12e6046691e14e364bf3ac6cd5721e62818a59cd92fc4999734c10f39c78ba621ec1864863d5b0c5584ce9d6c0863ceb5dc36405d284b39b22ce302d498a324eb18e7f8738549d634d316240c0915314eb1e20d93acd499a338364335973224b8c59d6b18628c8ba659d0f0f114263819ad5b166a4b393132e69830239d3134c1e2cb8499a6b18b1a1e1e24c4c726c364ab8588c8932097314c93ac638b284792669a3aaf8af823ad5abe2ea5dd8f2e6152739d643d43)
(br 180
(k 8 13 0x39c54a1e1611f4126778b09ce62815e24d8b3bcc901f56d3257d11523a6a9a62be3cc6a98e30231cb69ba11f62c578648db17d3bc8f08f23e15ec084e98132d610dd2ac3bcc70ad1226a82bcef3fccd04e8c8ada355570dfada1bd0fab19aa5783e99616365c7f8339630ef2da7f9772bc5b4bbaae66865d6319a1a6ab858996c081a65c8c558c3156d39cf10d083c9fe33a625613142fac095a13a548629621965c4b903091e22a13a3092613a4b86395215e1966049d12e24c31654ae63e9921630935cc739721cec58b98b399639dbd1733162c2afb0217537a3e88d5b4f10274691622a4cb334eb)
(br 213
(k 8 15 0x31c69aae59c47cab8788c92bc34cc73cc34cbe82a50f16722cf11672fa579ce1a611f34cab8ab95e2be63aee6686a827ca916e63857cd934c354af0d91721a6b09ce8e83981166c84594333a08b6449b34cf1115302b0b121a65c855c694e70d943cb90d31ceb083650f0d92bc458c78af1162fc6fd5f073a86be9a6334f17242e434d616a411e6c8cd0d914a2ce568cd3c46d8dd31d6d0b70d957c57cf11b60549e239d672bc519fe0d91ce11e189294d91ceb6a865dc3b67f8b90c687fac26c8639613243fcb96941a6325310645b34bcdfb165b4f10a90a191e65cd9335670c0ac21812a4ff18e32214e3983993e1fe458f296724d9f0d313231a2da788ff18b584d90d96246757c2c269d9f1bf0c08cd6fcb708f3146fca90b75dcff16d1e269c23d610a15f58f1671812855f56ceb)
(br 92
(k 8 17 0x1633e41cec0ada0b1926739de0672a44e9e20956041662fc47ac62c6459e25dcd943c12660d63050c85a5e2fc6855f1a147c62c3e8a118a47cff58cb69b24b812f42c548c52865b4f1364a302947d16d0a53cd0b15f2dc2849b3647798e01dcef11e629670d6ae631e73a8665c2cac58c557c932160773bcb3ab647c2b66298f1ce364ab8b9a8659c3cd1f2cab685ccc79ce316b28e4aae2be6ca3a1bf1de1dec09261265f43143e895684e72e61de39d650c91ce8fa626984c4b699724c65d8b3020c8b2e498499ce18a18acb9963166cabe31665d7328619731adc97331eb38604af91524d650338ef0ef34ccbac650c4bc2a4ff31e5956774c39caf8c58b28c5b02d982a4ff5cc93286df8cf9311673522eec896174cb994360c6041a162d5f2da6c8af9ce5ccb294e1fe0e6c0822c6055f1fe6299618ab282bed098a6c8d2854ace3141e2778c5604a156ceb)
(k 8 14 0x6c8f10f155c5cc24d8d0afb1a55ca715f2ced085b46cac2b28bb96d56c5b51f34c584b6a1e1152646245858b0c516d16d27c5399a19ab09fe6c859c59d5b2da6c9523722ce58460d6d364f13ac1de63c5851d56cba97115b18e3fd650c716118f1e2ce91f2fa31d5b5b456d7b03c4d9142ad8324d347d771770ef31c33463d6d3c46043c56d5f5570659fe11e36cc90cb1a6788c08c90d33c49d09d1e26c89c9ba0beb0685878983684b2862ab623ccb8ff23e66ac616d3c4334334b69b2b091f50ca3)))))
(br 161
(k 8 15 0xd50b49aab183d55f3ac2ea0f123cbd57cd30930f117d34d5f39c0c95c4eb54c5c43548a8f15d4738cc8af9e2b68b699aab8be8d317d0d5afadc9712be5bc22ad586c99a2be53814a6ca2a39d832deca8539832facf8ce9750a75f5773ac2bc6d8dd11f15e698eb02dcd30f955c7592f23cd90ef0c92bc6d8399b21922be6c9e21ab67ceb29412e4d86ac731e25a9ceb688a90b23e5b40e76cd2f0f163c39da76345c56f58c19a34c24c9755c192778479a614e6e95e1b6294bd0c93ac29cc19ce8eac210f0d91a6afb1a5841a639d6919aca81a6a984fb162beb79ea1a6bbaea0af2ae668dd1cebe8ca96958d39)
(k 8 14 0x3bd7d06d8973d4b1823a629b2c0863cc51de66aca0f31deb2879b7e1614758f5c458c6042f4324ad18925ceb0f9334c51570c52be55ce7078936638cd02b44caca628335652345f432cb88c9474a90c6952324beb12758b28b28f5474595ad17e0bd3125fafa69a620c69e231a6ccb29d6334c5585530c70c09de69831d7557c6b56306d96331c58cd903bccd5dcb19a6b282c2c299d5dc57c1de85ac6be83bcad0b09a65e8d908f1974dc36cc73347383bc8f0ef58c73afab2aae0c105eaea6542f5650639eac69b22ae43ce7163375890c685a8a939c66a1e25c2ee6c8db28c32e39d6558cc510f0bd1b263858c7f8c759431d8d33455c879ce15739d7d06393658cdd57c3126cc5958d1ab126ba9ea2ca5e4bb96363cbe8bf19507a99a19acab9a0f52d5ad18b2eec68bc9675d458c2f42f4bf4c57d57cd354d39)))))
(br 216
(br 166
(br 177
(br 120
(br 100
(k 6 10 0x2ce1965c8a3057cd32e4a99262fa5d8638a915715e15e31e5dc8f34d7d0a918e2750f04998a2a4b6aced5824c6c97d7ac3bd0f2cec18518ad1365b4cd)
(k 8 15 0x9c89c91e604c48e70c89676ac4bd7318d30aaf863887b4e19ea9b2e2bec18c28dab2230a604991812c4b88c8b1218a18ac6b72062b2e5c9b55cd8f0d930213161443c9c96263463ae618eb38bab72d086989d07536a30a2a96d2e45486995a3557d24c4bc6bc97ace19762443cb3b72d98ab8c2a92342658d957c1165c8a918a286614c59910bd95ed7b562e222c6bdeb21e6459709721ec186c8b92726256763c1522b5b92723562b58913a3557d1bc32c5b5572e630a6c99d17d3425c42ed896d46758f1b31421493345c8d20b333c638638b343cd9185302ce85c8d95c59704ea9210b11a509b20c7284cd1622be56855c639a6234b905c8d922cc504e8c757c5796615e11a67952d58468a93026258d48c3645258515a12e5c83e939197524ef0ef6241b23e86cace65c5ec59d972e4614cf2a4b6831cb33160d250abe0a13645c4a9314ff))
(k 8 15 0xcd13918b2dac08c199a2865dafa13918f605ab0c7b865d85dd892ce63d836443025150f18f3223fdc365c43c6246ad6717765cff0bb0b965d8f5cc0c0b56c593a3567f8658548c517b62d8127212e5d9720c94c465cc513962d530dd14215233591272594c757ceb028d611b236c2be6d8d354c731ab0a317d3342c25f4af23ec089c8a3514dd0dd54c47cc199714618f605ab1ab2dcd92743028797217612e1f4d919a6a9f21fe0da648d50bf17d2841629c8f915230664bda6686286497631c55c2624984998ac096534c275390bb1a6314a92e44e45484797d0c79467f99a0a13fcbb33cef034c7d2a4274bb0f90f95842be7589d17134c24cbb2e443c698db54c1765c85d9327f98a05db024e953139514dd15f31e0db54c9d10f1732be49854b1e2dc234db2e4605610499524e43225c8b71424b88b0a92bc1525c8952ecff364e7))
(br 171
(k 7 14 0x699ab32434cdb0d31753bc638698bb9de6a831654c398a9b026985799a649e62a67386cd670d3366b99771730d365c4eb0213ac28d9834992ba8bdb3a78a6219d5cc54d811315d4b28a9ae28e8648698f319a3742a4e754c19a778d931c31424cd919217d324568c52ce6981dca49a6668b3aea7882ecf4b661f2b88154d3724b95b43223780d36ad7d3c53917d37403b95a1de3e9a65d4f12e4334db02e59734c2546a9761a66e8cd3e545)
(br 189
(k 7 13 0x1612ec67ccb95e0af0cd324beaee1b20668c8b7a4695e7882bcde9b22e4e705799f39cb99d67f8648d319a35434c6e4cb1b9192d59e298ace32e2ec668dd165356b3ada31e62c334beaee4c4364a48e7356b6a860459fe6c8ef1ba1fe738bba1e1752ec13a3fdcf60c172be8cf9fe324474b76aceb1812ca262a48e734d5f)
(k 8 18 0x2ee1b21f2a28ba9ceb39810c53662555f05794559c73cb9b022a663cbb83bace315750c783fd732c2bbb0208b13a19a6383c8cd0c7274a916e38262cd30d48c962d6109511d73cc560462c274568dd0d33358112f3146757c5dd450a93521fe1feaf8b718a9cace15f4bc62862b1e5dc1b2549b90c537278acebab5603bace1b959cc52ee5cd7512f1751a66ac356e4b82c0abe32e3166055f4e59f3ac36c2e6b687886492f3147cabe0b95b44c4f159c6ccbe8f10cb9e2b3aee1ab306b6aa6ba818a788629d6b38a998f2fabbb1a0c708f93134cbe9720c534d610c519a78878aeaaf8246458b99a6af98f0d35dc5b57554d8106ea860de1433e49306ad8f24d972da1e254ace2da47c498698604f924d8f18f36d535150f))))
(br 164
(br 169
(k 7 11 0xc096d0a9514514b2828ad59fe3256d5bc2dab782ded79d6a18c75d411ec79972be698ca96528a2be5dd6d0eb31231ea196d5d436d6f43c47465d450878cd3c434cc91b63756d16d39d571791a61b35d4cab122caaf8cb9892f247cc196f5b563)
(k 8 15 0x2f65bc5bc6ad432e65ec8eb1e1435bc30a8e96d5ed8319f15a374366c28d798565c3ba7898134210b6bd9567577078a62654ceb1e18eb6833a9b8674ef2f666b0609560d8f475630a2ae66acba8b081b25d8c94743ac1a45797666a6e2ac3d4d55ec23a5787988eb3236c8d21633a4c432ecdaee514ef183332b68336669ad5dc2eccba3a32ea28ceadad58ce9455d56f07f9a76e463d7319718f5cd6f0a2b1e1d628a7799a1de1de3489506a96ea297632eb7b5e0cb88f334ef12e16e19a779765bd3758d650674b69e291aae0b1b0a0e2b69621a64c85b581139664654c2af62f255cbd91f34c23a07f9623899a3744cb0a1e2b696558db3066ac65bc604d68dd65416532a668ca93ab1b0a21e19aab8788cd58cb7ada348b283351d2dacc8d09ab5bd2f18532a30a1d62d458cc765418ec098534d1d2555f))
(br 162
(br 169
(k 7 11 0x788cd1ce11a758dd1f20c716339c6e4668c13aca965c1ce8784999e5dc30231673a1e33ab1b1e3021391e2d5afa19d39c33cf15e43923350f19133d6d55c2f2c7b2e1ce8f9a61a63741bad5867854a1e699ce0dd39ceb0dd5bc34c3ad6f36d43)
(k 8 16 0x6591f5bc24cb7ace1671795cd7d2da3341767c9ba38666cb99b614363cd99730f924c24d790c11726d86657338262c16a698cd5e57d475570ff1575f4b783746d8499e2b8a160f90bb724668be9e25bc634475af65d7163d6308598f2fa3565bace19a3754316f5b41bab7ae61fe0a318e778dd0bb1ce4d873952be85ccef19a375950ef1aa3758f0cd1de1bac796e1aa3346ea1617d39c6eadab1a5e16307fac62dccd163374374eb4bcb7875ada1ba5b5612aebb8b981debba6e879ab16d1721a65b44b982354182779971735b5b70c7b6e31e6d9793345e4be866ae69cac61d65b43023350f2722e4d359c079af2d2981272334d318f36c738584c88d9af2c786686db3a2f26757d5dc6cd973bc3346445dd7d5e56d55c2169c8b98ce9732c4304b93bd6f034c7d10f2162ed672debe82f2ab9a68e8264b5182b680e2478d32c43bc34cb722434c25d6336ccd3e565))
(br 161
(k 8 15 0x7397d17d4bd630db5bc57c6d83355f3bc79878869aa673aae25e63cbb95718f2aeb785d8e70b79766d8c91a63325bcc157d7516f03655f246b785c5952ee2a6c89232faab8ab8ababe634bb99f34c2ee91af6b68b68e70c5af631ea996733eba9771ab57c364af8bd5bceb1af0c792616f6542e58f2dc64a5e1ba1ce978b90cf1ce63cf15f45bcbeaeeb18b1831e77992264af0f92f433c668dd1b60c93bc5f4db2ed57063d632ae5ecbb39d1d58457c584b386556157d8d17b2de55c3bc3c4d358c2c6669b619a6e82f4375ab2e6af9d62c6374e75f539)
(k 8 14 0x3147797b0cd5e51d1795f4302b182faafac6668608c519219266814216a38ae22641bd9d3143345a8c533a2646093631e1972bed1b0a5ec8d3651d5941633c57d05cb162faca9812f2af89b8b79636745e8bb9633342ee66afab2a7233a988b2866b2e2ea19ac09613ac6250f057cd90e758d6555c5840afac2c58d5aee2e6ca85e8dd12a2b436cc5604eb6342a42a56316321e1bd5e4b3b12698788db1ce2c66e8d585e9a65bceb57d7d062ae61ab3ad8118134c2be2be62af2b1aca9c96d18d1ab0c757c58cd35f4ab811658cc53ac608c71811ab59ccb98d34c192798304bd39d575942ca75ade0a33c46243256f3ac33c324eb0cf1d6be8db1f216a1e2be8c139d630cd0cf3c4798e755d6d4c553)))))
(br 209
(br 161
(br 171
(k 8 15 0xaf19aac85daee2ee262af9530ceaf236ed08ccb2e1428a8509e2acaea0d9564b7819a34c8f57cbb971246b0867867a1e17a334d33c40f934d772d20d33c46ea461821825c8779ab5846248782b4d3334f157cbb0bb0b910f3c4d5abe738b789b16a33c73aa6b68355750668bb354a998b5645d5610cdab2bd85855f2a6b6848cbb0bb354354cd0bb392b0ae22be5d4b08ba9615c56f474176c786bd8f56433cb8b362ea5e4b8887adea98334bb15e66c7643e4bb159334d35dd45)
(br 135
(k 7 14 0x2845f4f517a2fa678e70f11b239c9358ca4a5e18f3acb78b4ada1ea47c19e29cbcb56356b7b1ea2aa6073b4e2e2356be91f0629e2678be9712e58f19165d632d206a9452fa6458f32e1b297ac6ba9831635ed4d0a4ad232ab79751790d36545a57d1955d4f508f1aa356788beb320f108f3d4d68e72ead5ad21ea2f43d4c117d5d56f4c422c1a4d31ce5bccc8d992f5d4584c15b41e2534b7aea5c4534534f15b43c4bead216d3c54958d5f)
(br 117
(k 7 11 0x2b2ba96105784792e39cbb32eb1873aa613a58c6bdb719708f32e69b3ebb813ab0af6978478a4860a7225c2847a8d923c6ad7567c25cd5847b3e2ea67d9758d5f1912c254c4e46acbd0b6ac26c8b49ea35603499abe9161324e96352463d7557c57c3656117d524525536bd6f)
(br 177
(k 8 14 0x56435e5d87a8e75f41aa418549a678834c9b04f20c8b0f128d8f03d4d367c564be8a68634976bc25c69afa7884b9cec791e1ce33ec79de12633c176d58cf3c434c67aee18f2ec679ce1e263d0b0e765caf05ddaf31eac94d0dd5f417d2ed8f2ee73a3e17d0c79b25f4f11ba4b8e717d2bd2f0bb83657169daf5bc05733d9f0f123c23c3c447815cf53bd9f0d69a15d4a4ade5d834e5d8cd2de4e4f51712f262ce70ba98d2da7a8e72927889e3560f53bc254788ef23cbb1cc2f4a48ef1ba08f3c4d922c0bb3d4274e75f414d65c0ec27976738f52e409b2ecf52921ea8f9aa292b785c58f1ce524f125d5f)
(k 7 12 0x2b2678a7073afa514a6b2e5785b4beab258467867a9a5daee1b21492ad592464bc2fa5345f56d08f1792ec2f2da99e11e5f4224bb47c28a47b2eac85d979585770ba96130434a7a92aaf9a6cf85e9490970dd2ad531230f11692e22e2ba9ea2625d4a123e2c26c84ea92af97611d6bcb49232bd6f)))))
(br 166
(br 177
(br 120
(k 8 13 0x57c67cafb561a667867b1e1b24c4778af98ecb833c73a5e2be5b44c58963c21633caf2b6bbafa3560cf57c67d7d4bc6cdaf15f1ced39970cb19e6bc5a467b3a15e3658b0d51b247b1e18f4bcaf98a458ac8af823d772beab8a51dc12e658d233aa483e88f08f314d90629764bc42d7732e33caf33432e32e5ca6231a684c78af8739775c5973142be2a45c4c524dab0c50458af314a933d0f0d931217b6ac6ad5f3fcac8af8c4b1ac7830a625910d54c469191514b8b2e0c7b12d58d5a1631aafafa2fa2fae197356ca1)
(k 8 14 0x3fc698c5ada6ac63cceab62f6285770b99fe5d8c5abe15e0c2abe98942cb8578ff17e2c28785c8bb9973fd730c5b5612e67d9757cc53ac3ac2c212a5c4afb52698cb8578ff25e499d63025844c9691522daa9a1e628274b70d598b254b896915f1fe284b92c26297606e553624af98b24c43c2bcff2a6cb85c8af2ec172c589d15f31ea9a3e14a2bc5499e6c9ce28a11f15e6e823e309ba5d8374af34c9d063cc534c5d97205f98a698cd17657cdb1ab09d2daa98bbac2514d90d911f2ec2ecaf354f91611fe1463da508615391524699a176594c909332e19723ccd161314126c790b62d690af97619a6985098e678508648a1334d50c509d17328c458772b675849849b1e1527385498155cd307718a0ee5088f2ec2ecc72e4ef))
(br 171
(k 8 12 0xcd3bc1426c8ea8322b292a7c9a63421ce6d5693565dc9d1ab1de63b160ef65c3e58b0db2be48c4c58f31618e33469ab2e18c59766a8bb8c4b561bd5b46e8e722c32ec08549811813e56d1395dc669a62e2baaa631e62cbd9971815b46845b4a531e7981a6c799a18f34cbb97277a8a15e30a19e18a5495e15e63b7e1452bd0f1591892e2d59420c71592849b0a33bc284a918a43d750ef3345646693a0a72bc5dcef066ada6045c4baa8a31ebb91e1de34247b161892f6b698b302564c50bb8c298957c57b7e3bd3134cf1)
(k 8 13 0x1fe2e639cb2aea33e16e7fb56af81b262aee47c292b487385f59f1f498af60a4a6239d7b2da4babe54cd31ab32e578bb8a4abe63812660d2f17d2eed58b69cf63d5333e5ec63c314bf2ee1de4bdb70c8b025cd9f0bf2ee5cc4b8d35ec386978e1b3ebaab619f04ab56c58b298ab4828412e6598acf9315d45a45c9ab050b3e25dc10974c4c5af6af9d62da0d35dca28ba96919d6ac1523e4cf47d6d54cbd8d585d8f12f62ea698539756ad3117d67c3c45d5ab1c934c5a5a517567d6d57d0f)))
(br 162
(br 169
(k 7 12 0x3ad6f18d58c23c2f249829d8f3d50f2c60bf29c3c49311e33d570cf65c58cd39972ae8f9a615717e17d3d44995743cd326c26433cc11910c15bc7590f714182ab93604caaef69c534c6046fc698a964463c6d99a43c604f90b55cc58c6acd35f59d0f95d56d)
(br 172
(k 7 12 0x1de33a5d59f11f05db4e33abb8b9b1e778ce99f13919d2fa788ba9612ed8f42c5cc5cd7565d631750c6a6e2e6ce9af17365cef0608c7973674ba82ca33cbb5d57d3bdc10ef33a305a50d918217658565060b3a6586e59d4e4364355650c132c32cdd5d50b5bc2faad8c59790eb182e78b095eb78e097965d7b0deaee19e1e68f867cbb0cd47c67aee2f26958f34c63c8e8468c795a3559d0675af2e6bb8b1b1e669de65d57)
(k 8 14 0x1631b6b783e47896158d8f2f65cc2c6b98b1ae22c62bca48d95bc5e55716f2c61f22f2ab8c59795857163d1d1635dc2f2b798b0cf0c89b23743bd7d42d6303bcd51b23756321eb9836467ac615eb98bbadebd8b18dd1d62de58cd95b52f04e56310f5dc2f2c799b55cd30979aa33d7b0c11a65ec34ccd2dc216b78d318e1a6ab9e60d32da066a6e7f82dcaf4bd7b0d30deab9ea2162dc16e469ea316b6ade2de1f41f56d0b7334f93641166c8cd1821b2cb8b782dc7f8bb234d90a716e66af65b417963d5b34ceb0d516d15a60815a8a8ab87fac65eccd302bc8d208b334334af21e34c334c12241a61a6569825f45f42de5b8af4dcc782c579142b989b9633fccd4e41826a8ab9a60ba2dc2bc7d16f23ccd3e4ef17717343c5d43e4c10b918277ade0c798277aae08fb36ab9730c0aaebb90f34c17e698518d317211a6086997677877a165b56336d65)))
(br 164
(br 105
(k 7 12 0xcd26c568a9aae678b2855aa68788e97d2da27266abe15b3c4bf0bb96343c2b248d9f31e43d5716317b584c48c497b272bc90f2aeaf8fa2c62f658ccf21e27230ab184e8d55ec3355757d3115321e31ecf8879af58c724879991396accfabe08b3d4878cd0cd3c55723c39d1f)
(br 177
(k 6 9 0x31247465c66aca1e24dccb93633a65c8e9521fe0af59487aeebd8a991f33ab690b1391a759432a8e8cab5abc84ab1209555d850695b55f)
(k 8 15 0x584b697b19d5a4176bb878ab2ab87a87aaae2ca2f655cc4a3a2dece8ceada6c8db05b95e274dd16f2ae25ebd818eb790f5f55f19d5b4f11532de1975bd2f19f1615a422d7b57c5bc2faad8b7ac29795f2dceb6ac0e75ed9d17b56ca9843d535a41812f2b6aa6ab84bceb15355cad1652a655d396f455c176b784749555cbeabe1365bcb08bbb3ab68ad95f0dd0ceab25945855f2da758d509d36d6f2dc3c41aa78afa3750b05b95e15e57cbb16f3ac1aa508468af6743747393a4c49516f2b24dc4bd5f16f67457c75ab62b2ab91626e4bc2755f07a9763c42844a9b22756f0afa1e2ca57cacade4589796512f65c67577064aca9b95e2b24755718d7b6645dc34a978cb99d5656f1530dd55c9b1372ae5dc2dd5915b4bd7b043d5726cb7ada42c5b41b7625533ac5b5572a575)))
(br 156
(k 8 15 0x131675891cd57c3bc30469b3a1e65e8b19b20db4dc23d6118e6689b8bd39d6506ca5e0c096f3ad2f2c6c79830b0b0abb867d7957c0f50dd58cc0b1231d2f19f18e365772de1b218e314bc9ea1ad3d57757d750b08c75dc4bc34d775ec5dd5705cae625e36c334ff4dd635955b07785ccef5dc5cc629771850c56742857556d9f3ac34e62862aee1613158f2fa2fa9883a6e6aea5f55f18f2bec585f4adb1e67cbbb3ab1836439cbb0c69cd314c59ea5cd5f15ebd8558b18c159462c74dcf26215e6285ecf52beccb1a2be1b6c68d95d465cba9ba262be8788335810cd2ecef6756f0cd2ca1973343359534a37e63d65734314334ef6f4624e7834c7799ab2b3a0ce99ab2adeabab20bea5e5dcc7b12062a5e63c9358c58d9704b96558d5f18f15f32eb19a61a657cc70b99370b4b12c798a1ea62cd30c6b163a6ba85388f6ad5f1755dd0f063cd35945f8b2abe21e2f2c7b3aab85a93119731a628a95bd53)
(k 8 16 0x1b60c157ce717d2da2fa674b692e78ac61b65185b55f25e38a19557c2f465adad3ade67457d893ac2fa2fa564cf58c6251f34c3343347c9b62be798b69e211634ce755c2c63bc664b198ab895f1790bb57d9530208d176ce9811892f4604cd0b78bab022be2fc73364638bb0629b2578cd1b63322bcba9de8e82bc932be3246dac6b282ca87b020933140cf6046698a57d6532eb1810f3158119ab2aaea98578ef0ef56c5d45d55b67c08f3059d06e9423d575197066982e095e33a246ba8baaca62818f2ecc1674354304cd2bc2b45c8c111218f19e5d8c10cf31ca10bb182b28af5d4ef1950f51c163cb9aeaafade0bb26ccb87895b1a72eacb8c49761e26798a19f5dcd986795b69cef1d332eaf8afadeb18b29bf0bf1762eab78cf0e72bc5d4f116f334c50c50c533c57b2e2de3c42ca65d9b3345d85d46088b2ec2ca5d99708b6f4cd15ec79de0c1142ba98557d5756537))))))
(br 202
(br 164
(br 177
(k 8 16 0x59463d5315343c63dcd15931ee185dcef0ef63c5dc8798f3c5230c199a454db8b095339c3bc22d0b3c434eac977605af10f33e5dc5dd7b17b33c31d834dc17a758dd06cb3a1ce8e87a9aa4e87a96a4a869d5f18f33e5dc54c605a71aa21e375890ff5d59713918e3755f74c6242f57513a21e5dcd90a135466af219f1a719a77a6e33ebb867d773fc48c698e7386c78bb99717767cc7a1ece9431692be8f8a60f51ba698eb18e04d9a6a993a1de2a69c99a19d2ee2a4bd95f33439cbd09d324674dd0a95d5370699d630677ac205dca1334ef35432422cd51892f634c859232f4468bb99a35aaf8ceada788d219a374d38d3aca54c5946eb1e1ba54cb2aea2b2bd8674cd5dd45)
(br 171
(k 7 15 0xe71976ac5b4f110f5ec564ef0f11de374d31ed05f4d32f46e84c93ae28bea7223e1363bc6e8a131ca99371751755b4508bcafa334f111d0bb14e7a8dd275b30be9a61a6cd8cb99b5d448ca9b565ecbbb3a2986e8bc997334bd854d9d0bb99abe866adad58be8c709c9a6a9b7a2a63d41e2ac9370f11b33d57d65c355795d46917d17a3cc6a8d909d37465cbe9ce4a86e8b98d356436650d7932ea986e97d5d46fd7b1435dd45)
(k 8 14 0x5dc0fad98a192aaf8b293715f1ce36457cd515f4dcba9771ba1de39d432ec1aa5e478abe65ccf8a1b1e69af631e2a6bb8668d792f0d34e427cc76045856957ca185a58317516950c13ac79a6a9b6e1611795a49c897b3234d5f15f5dc19957d6950c28697aeacf827434d5f5f47f94505dabe5d5375eceb050d694bc5d4bdab226eb28b9aee169356356bab1e1ab63d432ee6245a4d5adaa9878831ca9961604d30b093a3742fa9c96134d6913909d4bc4a9696645f57b57d0f)))
(br 161
(br 177
(k 7 14 0xdd1ce0e735e5ccd91de3546ea5e1ba354b7ae233abb85d86dce70e737443cd797336477a5e19a5bcd7ae25dd612be17a5d43345eafa9c865cd39ce1732f46e98d17522a6ddaf06aae6668c68c697637a39d1f5f58f0c799a3650b0b91a73546d57d57d59)
(br 171
(k 8 14 0x5d97234cb78475753542deba8db274199364578d31ab3346d4d59765bc73ada2ea1de39dab36e1768a85dade8eac219d5f5390d509717d39c392beb2e4e4d30d322c2e4a3034d1f23c1aadeb2e668584a517523ccb9b206c9e63748b45434c6f4cd2725ec8a93a3322f2b085ecd33326f4705755f4bb56434cb88d917d3340d55c4f9374bb86c8529e634c6e8699ab15273aa615e1613bc7999a19a5ec9d17219a6c822cd9146274698699762bcdd56545)
(k 8 13 0x57863ccd0cf1ba1b215e6a97363c77863caf39cbb5641ea668458778db1ba4e86d8dd5d4b09762da4e4a29b205cccd3bc918d9584af5bc1ce5f417b63cbb5cc1aabdb2e19e2f65daceac9532be6acd309c97557c2745e84b85c9766aab21a6678ac99a09331e698b696928a584cd2de7782bcb48284bb5d5592da514dd0bdb1a13aba812a9cb1aaf96d15954c5d5613644e44e57d17b1995d41babdafaac8c795954c272acac21baa29ce8784bcbb8b08c7b22af97d5d415e1766cac2b782f5610bd5d4bea720bb172325612fa5bd6704e9ea0e74bd612deb480bb2deb3a5e6ca8a17563c5d497b6e31a31e538478a76ac31e9cb06878d586ad45274baadea985786fd5f3062eac78ba94565c5f40de22d8f2e57b43c63cc18a2acedb8ba8275755846fd7d0dd65d9f564eb)))
(br 162
(br 110
(k 6 10 0x2c22ce58c2856f2162ae698ba8a15ec34c9156454cac8b18a99596059d0972de294448a15d42de8584e9a6b09b217b10b55d71085ae2b19770b19a621eb997b09f1a6ab8b197b5bd5918154cf9)
(br 102
(k 8 14 0xb0865aae58c3e49b038af22c60e2abab23165e5613bc6985842bcb322454ca90565392941b2b091214a2c25b8d31612ae778e22a65486ada832eb7ab25dcb296707791aab8604ab863ccdb2eb7ab254c9d1655ec152152beace55c3e5652a6d582fa142ac9e2858478bc8ecab2508b28b0ab2449de1a92b24489111a5b8ac88926c18ca958c16322448ae65f4bb865d5754cb29a6ce8b28be96558ca983bccbac65bc57ab211615e58d0b5845843bd5734c31c7c83888f922285590bb0af42c4d8b7364d516f1630bb5ccc78779feb28b9afa2faa98798699e21975cc4dcbe97362cc08b98b9ac6604a13bd594e47d)
(k 7 13 0xa9952659e236c2ea5c9a61a522a698f11421a64c8bb3543cc1632f65859d4bc675770d354c0cbade57b3a33a69ab2788216b18acaaece85dc3cd0b6756f19d16555c675532ce6982bcb19652eece9595ecd923458417b33aacade1596756710b55cbb9b217b22aac8bb0f91deb79aa0932d458cab9361b254aa64e87381125ab3a1e626c6748d2643425496f0cbaa6342b2b3a2f2594991f44e9b21a15d4b09721a61a6778993551d)))
(br 169
(k 8 15 0x163314eb18e43c66460d63584334b0aae0b19d66295756457d751631d61b221ec68548eb15955c62cbc8b7b22b197a1d6173634d92358918f0b29756cc5cd8f43cbb8c699d5bc2de45b2e1163355707899e4bc63db304699ecb96f1373356331455c1ce3c49718eb1813ad68738bc9b2c68cd3d50f0669991ab5d46ac5e4cd58c672fa75abe3663d43ad8f15f058abe75b5631ecb8c79970cbabec5ac637e33cbe96335665c4aaee3160f51a5790cd2f232ebeb3aab9a69c831a5b48b13a788db08e89c9816f4548478e72d4b689d34c638f155c13922c5f4b39a6d58b493a13a5b56f3ad31)
(k 8 15 0x1631992ea58d790cd1972c6778649e639d651812e60bb09d3bd7543c0ef2bc6eac21ba274be89197a5957517517565d9d5bc26c778f10f128c0cf3bdbd0a5664cd0c52bc0af315732ed570ceb0667c33c5bb4e1761e20c539cbb69c668cf2de2c2675833bc69c584ceb06d986a9892eaaf826d7513a374c68cd03fde32cace860d9d6f58565d635642743355f1235dc2c234cbd0bd58c31c58cdb3356501e239d7918b6d55f58d7d0584674f1314674d9234be8b99571963d4674738ce9a66285ccb7b3a6c93a1ce2ae5bd31062a6e5bc6397d5cc58c6356f0c555c364b7af657d8b1632de57d6104e9633159d18b31e5cc5cd9717d55cd32f43d462dcd3826d4b08c597b2ae3165f56f18b2f6c28be8c599718f28452b0ab1814263a16142778d318ab9b921575cc664c584e9a6af83bc63ae6614b0ac6d98ab0b29830bb42c31ec2b2eb18b18cbafaab96f674cd56539)))))
(br 162
(br 169
(k 8 15 0x39c6d8ab94631c6ac6adb92de474eb0284ff6bd631a735618143d750d59bd2fac799111d2faccaae16315a5f829d39302172548cd17e23e24cad43c23e5c8538cd33c33cad0db2fd576cc2b45f49c9ab2c64791f65cd30ce9b235658c1e2abb5e2ae8786cd5707893955dc3066aaed5b1e0f155c9cb2e699361ab3046adc53321a6cd83056f03e4a96ac2a4c11632ae69aface83659d0d3ac655cb79825c42fa2b59d16f10f34dc5265910f95d56d08b0e707911678a1e28c17d4e48f0d5afa678356549ce879a60b99166a8d91b6b78739b72e643c5cd6f3ad43)
(br 172
(k 8 14 0x14a2647d0a327428c34c63cbb16f1766d95a1462ecb793a023cbb3bc7995a6798231a39a39cc10fa0d91a61deb19761b255c69b4a1deb7b3a0d317658d9d18d5bcf507317632e19ec686796f674ef2b48d05bdc50d36748d02bcd317631c34c8d75c34c15e698f25195a294f10bb0f134c69462d5710b70c33e85ac62c6cb82aed28ee5d8878c7aae31ab191a23a6357b75c2ae8e8abafae086748e8ad2bc638d3176304cf3547142ecd517b0993d4b7981634304d283acbb34ade95a0d53651d047cc7b9a3b27ab1a31a5686a8b2982de91a5c8365612f60a321e778858b99de50caf09d157284569161a73bca19d61d62865784eaaebdb9e14334e508e691a316b086795a10f2ca69ca16756307134c28408f10e779425185194a0d2568a18eb16e106778249a63b820cef1a667865865d9d3bc8d304cd)
(br 178
(k 8 14 0xbf0ad23a5b96d59c304668bb1a665c77ae62da2ee7783bcbe8cd6645b9ab08f34d8f56c182758d5015e7391a11acbb3a2ea8e9b21972bc6099a172142173334ef3fc4d8b98ad2dcbb05bace69af60ef4dc23435466b56b3a1e36619739c2726048b1ab2bc334a3176c786d97d5dcef1bf1b31e61f29bb1ebd8be98f1f2106778db42c126126568c584caee65d7d1b6d29810c1162669a6ab84bc5f5772ec1325f4bb0ef2b4b6b4e1b70ff6bc4bc234cf69cbb6740a13fcbb65c3542b4c14542b4cea721760dbaee779fe3647c8608469b21c4b7028cef284db33563)
(k 8 14 0x699635f4c6ace2ce568b3ada1b60a11726a8cd182152332d295abe83ccad6f43056d55c1cd6348d5845841e6ab9aa0cd674568858d32c61de58d6f3557d0584d55c43546c8be9a62fa15e6999aabb1e8e82ed672de2ceb98a1833cf10bb3bc73ac632e75875ada2e658d6f5f4334c685cd0f59c2c260ade07895ade98d0bb19a33d7b0b79aabe90b2dab1ae29782dd7132e59cad95716f2c6ce8675612e258ccd03c50b58c6996f2b6c682e67799a2c62ecd51d65bd7d1575b577))))
(br 161
(k 8 16 0xcc8cead2b7afa34aab854cc798b0c12e55719d6641e23adab15eb7ada356c68b8af615716d3c42c56f57d751ab2da06aa62d5ade0d557c5b56966457c2beb78f15b59f16f5d42dabe86656d57ca98a9a3a0bb5f469aee2ee1aa8eb3aab97b5245d457cb7afa69c5f4afb121aa2fa5cae21cebb94958c1d6c78759235bc67d772ce2faab83127aade34c6ac36d9f3ac67d7557c6a4754e6b12366d08608cd6645f5b517d6b5634e439c5f57106db1a58c67d7d3ac2ea19abeaae132578bd1d639d1d0cd2fa19f5f5635dd6116d08788aaf62e65d82ad0f2f678b1e2f6675970eb1e2afaea18f5ec57c6e43c4cf5ed0f18f67d8d060b4a674de8738cb8af37ad286085d99e6f59f048cde976cf99d0cfb926959734d7d1b33421e2c787358b65cceaeaab811f75c5dccf67d7d17d69c33e625c931a69d5f0daabeba99d58d59)
(br 164
(k 8 16 0x15909934c18e2bd1d4541751e40aa8e94263ade0d3564971692745d84e8af1b62ea6a8ab8559ce69837abe96d2a49b97518e1524e8d33acbd15721e58c39cd307996f0f355cb1a3a6a96a13a0d295a5f4d51e46e4be8b12d41a62be2ecd56942f46d0ab2d434c9d2641b64e8c70c734ca93d41572debe9636e42ee295392c45dca997d6745dc1eaadb3e2faab8ceac6c48979832a6ba834cb19756256d1631575f42f56d1636742f4b68a513a17b26ca15d5593c4594624b7a3a34aab826cbd5d456431e8eaae19eb18acade09d34c6f58954d9d0a9b3ab6857d7b2de5b4baa5e1aa564cf9812ae2beb79992c62be2be8e93a5d55b3640d2588bd9aa17b34cb783556558da70d555c3c43727f8ad9590ff58c565573bca117d1b954ca90eb16e2de2b658cb29fe2debe9de34cb16742a43483ac699575f41feb18eb594b14e4cd)
(br 156
(k 8 13 0xc496f3d59d18b18b0db2f46698e58439d37594332af8778d98d58b93bc6dabe2be73ac6be8bd8f50d90eb3d4b9831cff48d8930260c15ac685e86257b0eb67d8d3d463469b02af86145bd230bd5d41ea91b5ac4ac60c69822be669d628c2dec698e55c675631a6bb86645c95a6043acb18d39ea5e81fe778479d65899ab2ab610f1b62c655cf11631ea6c8eb62416531cbeac63322eebeaae1ea8782fab18c688d6ac673ad5f0156879893d58d2ea0c7b1687aca2eebe862d5f2fa5dccbac62fa2b45f4cd33aab9a60508e73021a65e9753acb1163131635890eb6740b16f4bd33a3356531553)
(k 8 12 0xb69891b60ceac67885b563304970db2be1e24d98e25e23a25e62b2e30258cb7ada62469cc4abe7582ce678beabe47d6319d604d30d30d322a1b666aca0c522c34cf91e619a78adaab85c9232be5f41ced98b08de99ac78b0abe5f458c335bd5c51d1651610c4acab19753ac638c4a1e32e33a8eaaea98674de93a2bc34ead9532beba87898143c0ef475750c4b1ec697d33ab78608176738cd6f4c50c157c2bc65dbd1b3304b99de18254cc5aeaab8ce8b78ce9e2c48ad9710cf674c50ba9723c45bcd5067976608ab8ceaca669de2ea2eada85db0a1897558d57d6356537)))))))))
(br 188
(br 69
(br 172
(br 165
(k 8 15 0x9f65c798a399e17b50d9b0ef3fca98678ff3021e6c59970bdaae605cd59455c6a8c999f1a5302cdac2c283146ccd355cc49932f465c7f95301de7fa8ec98a9b2eb286cccd0ff625856f4624df8c4b5e1e239c34d8157c0c53d5891deb7864db9302cbb1a0c10679e24d8e56240cf55caf9aa2be668e550c1726a8cf19f2ae2c6c999a1736fccb86cc6ab2e64d576f459432c559aa39cc49ca778df8c9b3e1de19a67aae3368f8354cd172af9a6be8cf9931c518b54c65ca98a98e51dec9891b3e60864d5339d570bd07f9ce54cc118d3646f4c699f34c72b12b686a9470d93cc26ce70c52bc51ccd16d3fc11a1e6b7982326de99e19733d6319f32e36a19ea297d51cd303bd6f2bc2bd9b0af136738b79fe173326779b30ef26ccba8e728669890d99a6cb8cbada0cd33cc554d9d)
(br 155
(k 7 10 0x5cc2bd6f0e758c6243266caae58c9b091ac643c334c99d6246b78ab936cb8354f71d60af58cab9ce1ee2466cade1633c4cf0eb334c50729762c6638738639e6335571810e675abe2ca33c55cb28e730447458ce71d6628788ab2ae64cb78f335464c3cd570f30e6b7963334ef)
(br 163
(k 8 15 0x605b31e650c23a6586cb3a2ea3bcc50b096e6697d64c2cac996133a1aa326be8be99a19f27467ccd6743cccf95aa288e8bd11d62c54c3651d0f32b458433c9b2f5935d4d319d33e1af1a73bd931935cc64d8b31e326cf8a18ad3c5750c50c53646782b51d33e698679a51deceb027b8728af0b29d66083acb7156698699aa0cd86a9651f2d28e75d4c08cd734bd0cf8eb69c1d6569e21e2668e18e73fc326b2973355bd05c9a6067b26739aa2ea31e6a9813dc514eb0e29d666a3abd86c8cd07ba3ad2872b3a6542dc7795f5f42be5e91d5d56f0b297a2fc364cb1de1b21b2579ce1ce2a6659ca19310a5e96f0a316f2bd1d1935f4cf0bf0bf2f45c84e8cf97208f354ad1cc6cc6958b326172cf8bf25c1365e8ad172c09a609f28c858d519e1ea698de9b219e1aade8af99617d2f4d33cc0c6658cf0b934ce533557)
(br 161
(k 7 14 0x57867cc795e1667b8b73642166697631e57ceb0eb1e6364c11571b2628779ca09b5f4c69531de19f17b63caf0bd3dcf335465cab88733663c4988e92357c57cb715633e55c3045c8cd65cf334c0b9142c6a1e23e63c63caf5ec2ce1b959d9b514c598f2becf847cc7af621eafaea0c157c1aa5e8b921413eaf9232ec2845285d972be82f6418d369432edeafa66aae0beaae2ae5f4b948ccd8cdb1ec98d390b58ccf)
(k 8 13 0xd33125b466aae23ec687287598a42d6f01768e9aaaf8cb99558cce8ce8cd60433acb887b1eba8ba97b2e6c988e8394cb19a3547bafa19334a724e519ab683cc294cf66cc7953216baade216085b266c96f31c7346945d9932dece9aa2da675530f50d9b4a6a8e55f427c34c569e654ccd55d49051b3614658cc99fe166304e7033d930af326bdace1ceb983ac729fe23a79ade366b196e18f55c9b047cb359c7987398f55c43c1265faae47c604c995763ccbaa619a1022e48d182679a61821576ccb796333c39da716f3fc1822e466aae799de1a616767d7b17d19f326d7ac619f59d9719f2f6c78798799aa39c364728669826783bc73ac61deb99762e62e67298e1722b4669a6ab8304578e57a56f42d45)))))
(br 162
(br 163
(k 8 17 0x5ecd909b1d6608e519f12e698b29531a6cb8182c99d634ca90e70f333c39cd317b3947786999f15ecba961a60d3594d90d33541b2b29a733da506c8bd9ca684cab86b785957b03bccb3c4d51572ca728316a990b1aa316b28b12e47589b34c55ca995215334c3bc6a9a532c4c86a8759a672875952ce95a032c73b42bd8d09a665c34d53069b423bc2aed0b2e728778d30eb65d956749d0d50549573bc354549ce698eb064cb717e75863d9334c60419eadb4a7b99f2de34a39d573651d0f70ef3ac173354ef394394bf16f1aa608c999e0c9ab659ca5bb61522aed294b1c132ec9b161de758d2b3e69afa2162dc2de858528a59733cd7b0cf65cd90d93c433c6590b3941975cc518b095ea5827c6794618b2bcf31736cc85aae16128c858f35bcef1650a53bc5485ccb2af65b8a996565ceb0439de3168f87a95732e678cb8cf67c6c43e458ac22b581079b1626c8f34ccd)
(br 169
(k 8 15 0x9f3342e2659620ad27cb918209f1262e27f8a532c599b21b2678e70978728879ce3ad672aed98a58d5ae27f8326b3b6662c55d910d9b22cb8ce9811ced383fd6706599eb78b78f765c738668cb3ad9b7143dcab85ca1e19a32ceb63c1d655cb7996394152759573341525a8a509b3946699ebeada16f17d1362e50f18b2accf0cf3cc2946686696675a861aa14a5bce51e617d32eab8335576bc5f56f055db36bd6333c33cb19ce858b39570cd1ea678ab9ce43c33c2fd6730e1812e50f0b947c2e48fb2e4987a887aae2ce3d4cf1633168f8d78b399e47ce710f09b39cd7b0e2ae3168fb2ebe87a85f5570b937ab6b1610e8e83cd8b33470cc09971ce4d83d50f0a719e4d84386c99e24cbf6cc23ceb63cd3)
(br 178
(br 102
(k 7 10 0x25e1573bccf1a632685855d8f1a60bb19e77a5e0d363d0b1e62e85190b067a16b18679a632e1a66785d87799e3ad2f6cc2c65b475a5e1de85afa19e34c5d8ab0d342c75b1e4083cd870bb1e614677af632e32ed3ac61823656d3fc1e63ad67197176b987f8eb56c2eccb9a758cb7)
(k 8 15 0x1b32726987393219658858cef0e732c26cd3304284578c9850996162699ce42c33cc11fe1fea59ca10b2bc5b8eb19726c2fc60b421935eccb8bb63c39c5d9973fcd904da160b731e4dbb66946ccaf05dac67f8578ff0af6854b3543042dc7790b05dae67b8639e66a86390b3943ccc79a65686982c4d51f26c49c96a1ca14b3bcd528425e7790b2e4354678728589aa7787798219e34d0b1b4354354ef10b394694d32b57d04c84c8793d4728f92d414b39cb50991b4174850af0799967f87f9663ac4d91a608a58a591a32637ea5b3a588759721ca34cad1673362cec9869a962c6cb869873a961f2b1b0e0e09ce33db3216abb62b68738d304bc731633fc5d47d2d43fc8594214210a5d82fcb72648d364568b10d92e51d))
(k 8 14 0xab8ab98e2ae67855cb934c55cd904f98f19f36679aae16e6c99a17d55d6f05b99a19a5cac21de2fa354f109b39d63055c568abae66696f1a758cef0a93ac55ce7033c698d99de79877a161a673aae2ae3dd6f0f7216ad8d9ac66a86c8668d90d939d571572b40a139da721603795e798e699e16a34ce755c63d6f3543645bc858b73542dc549ceb3814a2dcef1fe668cf18f34c734d51ceb0ae28e8c69430cd5cc5cd1d1732162dea1b2a046b1a6c91d0b9af6738758bb33467c5cd7b32d8f0bd95e31c5ec2ece721ed99430c764c31cbd9e60b36cc7985ba8675ace14a5b47f8668cb1cebea9604699e3657b1d642c14ab99de0cb1a73657b067af66a9ce2860c3926658679ce77877a16be88586accb17639e6790b3bc69cfd9e3216bd839d1f5b57158d2f))))
(br 164
(br 142
(k 8 16 0x33ebe9a654cb796a2ec6585a98e1ea5e816f1fe389ded882a44bca390a77b3a2b4cd0b18ce96d54c6955f189274bd2fa165214ce85b95a668b98bd2c65bc6c4b6aa65f85e8cd34c0d2996af97a16e57ccd31ceb0cf1a6738af8cd18e066b66af9a61a6bd86b469db32b66383ccc716a335570afbb60f355c33c6689357ca3b66699de2ae31e5d9ea5bc0d357c34d572de778cd176cf824677b2a54d6305ed5f30e55cd32c604dac6af97673848c79afa1a6a397b2e634e2aebeab654cb79ee6a816f714ca953204711b12ded08a98513425bc8502ed7b32626eb1aca0a2a9b3a15b2a658c8115b684d51471871e61fe75abe176b28af98e0eb57ca3ade1362be61cb79d63fc3d56354c9915f2b62f655cb1a6e26ec98b1891aae638af95b2c67f96f624d9)
(br 127
(k 7 10 0x5d54712f62430ed6abe19a57d9515f58c655530d517a1534c4e51b21de69c2f465cd6b4eaf99a2be19a2465d8d95ec139335970cd57c2f466b4eb1b2ab28a995b03c475b0e98abe33e3556f03adb357ccd1ab19754d955f452cbd8af8f12a61d6b79962be54c52cb78b7aa67298e2de6c8a999d15a6685bd5318919aaf96558d6d)
(br 122
(k 7 10 0x678c39aabe8be95b63c19e5b58932a5f52f0cd0c72faa595b2c6b285d5692ae326b28cfafa2fab7a8e16618e31e698cab2e4d98118f18f26c19e4daae5bd6d1652ea1a643c5f55719aca83dc698cd63c33d975b5b30cab12196b68d910f34c669d632a65cc396f58d53)
(k 8 15 0x1e21a73bcb72a60d898eaf840aa65f42c4f15b409b39c39d7d34c33cb69e90bd34cdc833cbd1a62b57d0bd0ba97a1632ea5e9526785e9a6c49e20f357ca39530af9534e430e779536757d09799d5f4a996d3727899a0af59428eab9652de54d9d078abe2bc57d4b17567dad078b0e64c67ccb8af30ea5877adebe8b295f58c3dccf857d7d52c3bc7bade2a6ab8b2ac6438778a386cd85204f315f1de0af61cf35f4cd3541a4af831d6d16f51cb10abb3a5b58905e9a735565069aca162b68a51652da63c9b54ce54c41f4568c488128e2fa588a913a5b4cb0ad2fc2dea395f2ca32a28e69afa32a57c63c5955f2625d4d30afb66b18bab02a989797d2be102b7ada5e813a588a516d1a65eaa67287985e97d2daaf852a5e638b692f2ca17e2da204bd14aa99b21b15b45b452aa62be56ca9a5e06988554c4f8ad16e40aca2caa386acb7a722beca854d3964c54ccab3a5b57d334eb))))
(br 156
(br 169
(k 8 15 0x2f55f2fa2fce510b1e2294cd04097d1e26699e39c57c628c383ccbd1e2af9a62fa6681726997a3347b85f5ab31e674f133c2f4c7865448dad30eaf9895942ae69b3a72a6219e195312c79a60e76242b46f4bd18f334d3594654a186999730ed98c3b161361b239db36258d3d41b29b86acd6abe27c35ad5865ccb4bc4faca4086299506997a40a1e32a5d443cc48d332e0d5b025eabe498cd7140b90e73158d2343026c84099613632e409a619621e699265e8499812b46acca9972de66b1e2be3026286cd756245bc4dccb8c6abed9865b1eca94a19a05eb2a6a4b196f32c2b4c116f0cb0b12f4294a96accd57c58c63b122de2f543039d952c6af865d9563cd35f4eb025c9b99a7583ac9b0d91d6658e50d931c67b120be83f97ad596f31a31a162b28bd334639d619a2f417ab298e728668dab1a6c82f4a596332ce757cff)
(k 8 13 0x2ecff0cf1fe2958d2c61ab06c9eaceb3e62c33ab39fe2deb1a96262ab862d4b19a3ac62cad81de66a96c39673fc1cec387fb4eb18668c5a6218e62cf555d6503bd63077aca7f8e752c48d575f4614b28b1afa0c0aca5cc33d633bccd16336419e1fe659ea33e604eb0ff33433c6c8eb58d5b4bc304678e70e70cf3c4bd1ca1e20c15f46acf134c63b5a1ca32ab18729652c6365ad0ab96521672afa634b907786597310b55d6314b3cd7d033cef58c79aca634cd06997a3645cc6c96e56ceb18118e3ac0f30f32f4cf1a90ef16339d7d32dab302a5819a79a9658d653fd5f))
(br 178
(br 163
(k 7 14 0x1816cc8706cd1d54c9b0b919b1a66bd53195694cb8ef3ac7f862865d750bd19ed99a6c586f4ef0bd1532c28e9a76ccc583d5bd0ef475813dc62c31669b261a66686958b1a70679a6c599a98873a3a066b165c93760434a6543358b19764c6c5812e4eb0b319a64c799febd8698d9153316988698d9a621e6c599a3661a6a991d6046d40cf6ccd354c326d98c134ac59eaab87f8b099a1b22be7f8669de0bd64cd362d4b)
(k 8 13 0x48c1de678668679b2798629ce8e86983fcc71ce326758c99a6c3863d931a61ce34db355c1a61cec9b662be61d7d58c1d662848c9915a698e56040f534d7d31e1027599a0cd30219a75abe1d639cc54dd5302e4cf3bc204e50b93cc394394cf02eccd4bc334cf3bc73ac617a3bcb185b55334c15734d530d91aa978699ce1ce0c139c2e4cf5b42e4d324c3bc6985a9cebeb6630e0a99a6beaae1aa5f52f62c18b0ab3058732e778cb1b231655cb399e919ea1e63947385a8f30cb39c72ada1aa3346c86c8cd3cd5f0106588c10c133a5099a354690b69822b458cd52e4ef3fd4b))
(br 176
(k 8 13 0x5295331e0bd3344bcd965413e66afaa1870d7d05eb2a64d75065b2ab7a8e1de0ca99ea197d0d98eb216be9953352f24618a3ac6690b312a9ac60cd33a1625ea8e52c1a6335b305d4c50c563469b6675aa6c0814a2e57d09b2f414657cef33436457cbd0a5189235a915f2e4c0814a79abe66b1aa5857d4b32633ab7a8e7f83bcf30cd0cd0b92ec628cf3bd431570f363cd30699e6a98c98b78c59a655c654cc8d32de669dea38335430d30b99de67ccb51ceb0c09931812d54739d1d)
(br 163
(k 7 13 0xad06a8c997a34ecaace57c2be698f72f6d696f0b797aabaea2d25bc5c5573341fe66466ad254c42cbaadece86985a4d3326326695572de6a8658d33ac3ac6a99a8e832c3bc7599a34c34c65b2629664c3d56f1433dcd55a57d)
(k 8 16 0x5b40cb19a34cef1ce312728335a1312788ff5b55f0cb0c49e23355f0d5abe6a82e8af873ada5e99e36269afa2fa57c2da624cf3c45f45b4cf3bc65caf9aa0608d2c49ca918698b1863cc56cc3ad9721636648cd3634674674eb47458c17ac4b0ed6830e3c5c536238a6c4e757c31d0b1a66257d034d6964c35472aae5bc2be658d33ad950638ab9620b31a4bd1f22ac2f4ce9a633aca85e8b90a53e4cb0cb0cf1967cb12728c489904cb62625ab09b604c799d3c43025bcc78b7b4e27cbd15f2ce5bccb3ac2ae69814e4399e10e628af95732c2be699360b557cff52c5f452ac6152314c78c13ace75b553077b1e176be8af96e30e54ca59573cc2fa58c5f55f2a67898f2ae67833d5f2a6728af8abaea4743bc798f75f44bc9195f2ecd50b395748c48c5f4ab878a465e855cb924cb9abe2be55d5334d43))))))))
(br 83
(br 162
(br 169
(k 8 19 0x1b6668c72746083aca517d32eeb8bea1e060afa7584da1e738be9b30e743ccb8beade3dc0f526cceafa75b861ce32c6d8cd0e730438a305933642c44c9caa5ada05f57f43ca59ab2e651cc98c7b0eed8ac88f15a63461d1d2fa0fa3d443cc793673b1632a2fc878b297d2b2bf9473ac3263359917d2fea5aee3165dc62cbbb1e0e75fceb65c55c3187f0872fc2ad1f0cd43c2a4cb99e09915a6d97f11f2acc790f0a59ea3c4cf1e42b43e41c48733a10e678b1334c687ca3ac0864cce86a865932d89391f4674132ce9622a4354b52343d44d8b5274e76cc55c408c999731e4c9710e4b5666431e67443b86193664e75fc7247a8f113633557078aae16a33c73b26bb864d7f19ecbafa0c59cebf9972eea5ada69867855ccf0c8b268f9a61a636cf730e1eeb784d8cd18f34d0f0c119a27c39d0f0d95bceb50c31ebe8639c308f8cd644d31c333c34ce70d319ab9aae61d0b)
(br 182
(k 6 10 0x5c8ad19330434ccd0ff0b53cc64c2cccf0cf34c39cf35dc1de858db17d63c2ee6db461a618273873a1615a6db660f92d4568c13cd575940d0b3a6c8739820c13bccd52d2f)
(br 171
(k 8 14 0x77b7a19ac785787386a8ad795b35f43666a99d18f34c5f45699e2fa34cdb17d0c13e4f31930b90f11ca568c15f428460b3a858728db13e17b42ccf335590f3034b260c115aa59b90c16959d0d313e66837aa19aa1eed29930f76743dce55f5595dc0cf3bd771ce42c798c786fcd33263bcf319342c2e4db2b41b61ce85b260c7b6636c858fa216569a61de79afa18f34c34d0b10b18f34cdb335650c10c11aac98658b939436ca90f50ad26c2b4af0ad0ad52c26c4eb263e4d309b0d92bc2962a47ab266991ace8778e518b3a665c65d731c970c1ef65dbd3327059307d15ad29a6be81ca679461ca6d86a8b121615a6d9a666a8e0579ce3cc674799a6df828e6c996302694d305d8d32e4db19e7c87982bcbb1a534ce70db284d50d52860b90e725c5d9aa2a4d35f42e628cef19e34c32cdb3351d)
(k 8 15 0xf11de0e691ab8b1a5dcca8bb9b30b9976c7b3a978778d29d633a6994b51c15ea187b86a9763ac2bccd1a6b9a3a19a1761ca1d6102578ff6748d0d91768e8879b7326be85d99ab98d9afe13761d771a508f19365ccd17b60415ad297d193334971971ce6047995e1732dc23a6caf63341fc7797b34ceb51c6cc1d6c995a0b515e6a879972304ef1b3058b26a38388a39e65686cd8706d5dc51d970f32b57d34c3945cc33ca33bc33cd31b666a96b2869465d735bc3345cc5ccdb1563cd6f3bc858be85cd9d2fa5fd9334c63c34a64cd31d934a66a8ebd8b7a6e28e326bd86fd7b5fc67cbfaee1776cd9d0bf9a62feceb2e15a2e436c65c739a66a8b299d3042e4609e677a9611f69c6dc2ed9f15e15e698699eebb87590f63c63d7b50d59))))
(br 164
(br 142
(k 7 14 0x1d6274678db1aa2bc3ac7998e1d636cf70f72ae2be5bceb1572de5784d8af2ec639b21b61b67b8af8bd95f4dc57cc72a66c818e8a89734aab9aa33a1aad2ade0d56149d2841872de778f531c758d31d42f675832c3c9d6355871772e67b86c8d527457cd32dc2d431c31c970c393234a2749734cb784c9766aafa1aa2a4284389d6364214568d52c4cd)
(br 102
(k 6 10 0x5f4b28274db1532ca758af1a44bda10578693555915936411aac8a934c23c23ce50f151c5b8f5023ca35f434d473bc16e479d62da1d6479fe0ca6145696d294b1)
(br 122
(k 6 11 0x54cb288799310f5d45b97a1872b4b48698b75d42b5656b42d45883c86595234c6795a13a13a6d8d32641541a49d3557d05d8cb1b64685d0a91b22c5890b719636c9908f2b46243125a95a6985a5535d56d)
(k 8 14 0xe189193a14ab687895a12321e788e71aa5e9370cf5bc39c13a1b4d51caab96f5f40f121e5f443cb496f5d4bd33c698db0bb0c70bb1b4698b55f42d45f4bd2bc15ece8b523456832c8110e0c73bc691324e9aa28e15318eb68ad2c42c454cb295a0ad56431cb15b4790af17a274a1395310be854d6f3dc2842dd37594bd15327409b1525e96d54c57c9d32c54cd304e9b62ca54c5485098757cbd31c34c568bd05e89895a162b6aa612630e5e83e962af85eab2659e22be2b226eb296f2f414a78887aa6b69b2758c38bb13a33c312a9856abe5645f458ada17a679e21766d8176be9e26a861ceb2ea0fa2f4f10553542f49d31c2f45085656f2dc2dc9d36461c51d7b1650cfab2bea965bc0b3794caafaaf85f55f54c57ca9858aca2dd6d394ff))))
(br 156
(br 169
(k 8 13 0xb11731735f4c7832e5eb66335650cd0d365c1ca5eabe315810294b163439c5e8cd5f46b5815dc6746287d17f17e5bc878879ab57cbd065b2e34d7d0d3335953ac39c678af9961821823565e8b299a3cebeabe758c0ade18757cc70eb0eb326b2875adecb9fe07297aca9ad3120bd39462864ce52b5650609ce33c69afa1d6668314eb0bd36c738d319ac6a6219518e628d30c9b9a31c56b12674654c58af90230ec4b5a1b629661cc719543c2344d9d6314334628c70eb6559704e8d22645685499a6986286d8eb1ce5486c98230e4d84e9a633d896342b42b4b51892f42045e98a0d31a4cd594f5)
(k 7 13 0x35a68436c3bcff0ad1fe2f4f50779fe66aca62459433c5dccd2e6778b29a6be96f0789773d45dc42c7998f62c3d46698e4dd652faab859439cef3fcabac22ee55d431ad2fa35a5f469a6232ac6827c589d6668b998d5dc3fc6ac6ad8906794234c66bc67a83fdab0e72f466afa19ac087a85e9fe3343357d5954b0b28f57346657d55d5f))
(br 172
(br 155
(k 6 9 0x64ceb21e1d60c152cc69930af55d8926c2ae738579d62a630231eb79b67b87398d3043dc594eb1ceba98a18e23a335571a73ad5f)
(br 163
(k 8 13 0xd323a34ab28b08e2af634acf875b3ac08bd8b298134d930a3066afa7286697d30462c50d7d1a52fa7392317d70caf0da9536f43e4d2a3a17211e6a8db33419a5c8b889d3545699d182be9a6ab835439ccb9820d517233e4e9ce15acb9a6be857d7d17d6f4355a53341de6957d67433a7287799a19a6083057d17d326ce8cd34d6552c2be15e77afab78788608d91e2ab99315f5bc23a658658d92f42845698a304eb0d285b95a5c8c51533044749d34c1d663c70d976dccf9930ad2a66996f67575)
(br 161
(k 7 12 0x2e630687839c2bd7d5dcb98bbb3e0d92fa2bd776748fa9619f47d7b0d29ce1c167d7557c6dc15ebaaf61735d5930bda1e2bd8d63c33a62c63c7399d2bd750679e2b68a98a999f1823925d4d2b16b69721a636cce99a34a2746685daea2bd1d0cf9ee1aa304d31ca1ee578cd0cd1ca1ee2e2698cb95e0fa204bb35433c6a8cd305bd5f557)
(k 8 14 0x34c335bd3262dab798d19d0db1de39c6747f87799a6ab7a17b1de1de919aa1b211a5dcf133c1cc498b339c3bcf32bc28457c7384daa6658c296533a1362e47fada6c8cf06399e1725689d3bc0f52757d15f2f4d507f9de13e7599a608b299d0d90d2b26c58c118b2e56d09d15a62c6d4bfb263558d07391a675610d51b617b33d5f33462cbb91f18919767439d6d5fd530d50d539c4087d0f515e4c8177246595a53547d0e7274b90c11aa5682b4cf1b62accd5f4d302658932e4d82e4e719e19ea99a60a12ac28ccf0cf1ce65d653bc1652b432c9919ace8a999d55c60ada1ce55d5f3954b))))
(br 178
(br 163
(k 8 14 0x316bd85c99a316baa620d29772b5932fa2f6669753d43351d06697219ac9b021fe4c48e87f937334c095e1fe2e41e43fcb0b3a32e5e97d64c16ebd99a34e6c419ac8b26c087f89b98b2a6302cc9616cc314c78ef5d4334c16dceb0d31531aa66866836ccd34cb90c59a62a6669ea0d33d57d03e5810b96942c4cd34c34cd9475570ef18b19a0bd62d932fa7a82b57b0c51dec595f3fc1ea698519fe0cf34c6c99a1823ac1726681fd7d3d4d30cd2bcef5dd4b)
(k 8 14 0x1b63cc738798c50bf9a630234cf70e50cbafa62c5f87c8e76ccd319ac383dc26ce536c314d51ce3161f2172c0b666986d99aaba6230e7f832662b0e2d2668315874dc1325d4c5066a6eaf8d3604eb54c0a333c6d9de2ee6f436ccd10f1b157d6d09bb62585813ac354668c11971a43ac7917d31615333262dbf2fa698ae0c9972698569820f25a9e619319ab69b27a8326779613020db3bccd61c62c66abe0c4982af9bf3261d61726d8e51b264c66b0eb6815e569de1aa304cd0791de364364cd6746ac66abe14648c304f3072976365935b5773fd4b))
(br 176
(k 7 12 0xbe8d350c1a6bea8e17a334628d331207313e0bd69c6cb2aa1abe3160e72f4c5aea5f547057d8d39cb9a96758a384dc24ca598a34d5304eb0aa39d6c085e8302af81a5a96258d52c1dea583954b30eafafa075abea399a2be5ed37066b1a1a96358917d05eb1a638eb57d533fc3144b8eb0afaae5ec62a6e0d30ef5bc75a8e668698eb54c34c12e6986999a2ecef04faae6d85ecbb39c334eb50d1d)
(k 8 15 0x5b4bb8bb8d3474355710be9ce0f161cd30f116d1e2698cd55c172738d51ca36c699760bb1ca5ccdb5bc13e5e8ba8f139cb99d6af8ba8182ba9aa62c78aae19f5d4eb0e51d6b78df85b9a61e2ab8cd19564cb785dc7399f34d7d05eaea2de8e860afa172669d6b4a8e0918db19ac698319d28615e50cd518265c69afa35a1a63bd7d51d690665c50305e36acc38d4b32bf9b1312be8ed8f119a2f5ad57c48c4bd0f1571ca43c6fd810e51823fce70e52f55f1235dc3c443cbd1cac4816a73982be9930db3356d52c31c2de628d53dc61cb79d60d55f475875b1a6086d99a33a296be98d34c3528e817cc99a623a54b3a058b3a2f8628d332ec9b1a3343268595f28623e64cd35f56917d0c09d63942fcbf9a6c986d8d30eb32cf7072a3e38a64d810cb97164d9d19d17abe85299aa583fce51ee3ac6d8cb5bc34c788c499d18232cca9ca1a66686999339d575b553)))))))
(br 76
(br 142
(br 108
(br 164
(k 7 14 0x5d82cc5d9ce3fc7995e2c66587597e31c7b87b81ccb18d2aca75a6e23c5bd990b32de4e81e55f2de274ff08a9a5594ac85fd9d56cb7a8a0a157cad9632de6396e06595e2fd572de17e2cc658b796e7b828c624af8e6508b68af1ee658b313663857873aae5bcbb1871fe2caa28b795e2de7b82dcb31964e8b296f6642fc5eaa675b7e14228c2dc9b17a0bd23cd304f9365d85dcb71366382749f32c564a996312f5bcb30eb3121d6b68e72fd93)
(k 8 16 0x1663025f85998a15e5b8bb4dc63864c9bb0a5b42bc2ae6aa8ed2953286163314a198963434a9b9436755905b9363fc5284d8f71652ec578c710b2fc650bb1342b25d8bf18e15b26cb703296e31ca1714564a988584d14215ea39657643e9960b71ab715671c554cb29472b25985d832caf42c1ce59a8617e699aa1060a91a642c104b71cc579660d32161a97e21634c4d0d30cb8bb0d4cb2342a66991e1812dc5d8a190b2b22a45b9472cc7d07baae51ca985a8c98fab282ecf958c21458c7d2dc64d5926c02a96e50c659533ad8710b1662b2a195e0b339ca99591feb185b9633e42144697b3dca167545))
(k 8 16 0x1571592c2a198a514bb0564ef0beade3bc49a86578ac85785dd5b17755cc987fade326b19dea494531c2862f642d452921632e55939cbb055a9217d2462ed5728e4d82149b176ac8a984ea8e629453dcd51231612aebe8ab848d5767d591592c2af82b2beaae61d8f1991aa62c34ac99651595f55730219339c2d462b02b0a8e1ea17ec98f91313cd530af82d457b4a2ed5735454c0933bd5717f56c48d632a66a8558d52a67a86a97ec9857cabb4a2c42bcb51d42be5e96ea481a8548736744545d8d28f70af4545d8b19cebe85f8e764cd50e72e54534c2742a6658a1865a8eb0965314638a3858c7baa6274a396132cbd05f9432c25e817ea9b265f5490c093aa394534ceb))
(br 182
(br 162
(k 8 15 0xf558ccb1b20a599332cc118e3226c8879ee0cb1b4569ca2ce65cd398f34c1363643fc75996608c704da3e63c2a50f34c36421cb53dd9b0b512e28c7b8eb1c507a96a2b59d0bf8b947db134c3c4bf0e51a66d87298e0e51a6ab85a9ce67434cf53057d54c33216ac98f75f465d4b07bafa1cac89b6191394c704d8b3714714bf365770f50d99ce5dc5b8f331e2ec7c9a62c42cc2d49b09b1961562dcd309b36c5795a728729720ab394738d30d316e4684283b85d956469b616a34c4d8739b62e98211a0b723c5d85b91a2bc3e834a5b8d29763e47d26d9d36565)
(k 8 15 0xab8408e718e7588a8b18872d46058d0b555cd30bd16f6342f58117d454db05a9a636cc585a8bd1d630472afa0c53ac6daa618a6382ac799a632c6395e1533265f4bd0be8e72f4674d92bc17a638ab0eb0eb635531a55f447cce9fe608468a99a6628684608cb674ab9caac8234c10758e71b6d8aca714b9065a460c732cdb0bd18232cf315f0bd48c13665aa678857cce9967586286293e34c1a65c8c10c156430469aa66583fccb0d354c5c8c52d4e74c54b0bd1570569e23945e8e75640b52f4aba623d55f2a6698698ab06d85a9ce988a99ea1ea7591e0db564b930430439ca99a62b26d8eb31454cd950c0b53d42bce534c1a65a87590f0d32d4bd0bd394326658c097e6caa60d91c52d4f506597a36ceb1cab78699560e52f426cdf9b27f8758564d912f3ada516a15a2f442c9195e0a5a466fc5b95a54c48c9b3fce531d49))
(br 190
(br 105
(k 8 14 0x54c32aababe594a185e8d51ce18250cb92c60da2b439c7997a34a32e8a9852b6304b952d590b32b2166a38bf1d50d227431658d5313415472aca5c851cd50e52e42bcf12b41ce59821ea98fa594b909d2fc8715732e36c1b4e50db3e454cab0a59caa3854dc33cc0fa2c6564362b28da8f88f06d2b2579aa2d4e726d450b3a8a0e515a3054531658c1f4634b197acaaa62c22f41632f539654a4abe17ab2852cc11ca2f5593ac67cc385a84e9aaab85aab619f59cab8abb2ea28a285116a3e460aa603054b2f456aee1662b54505da8a362a596ab2811ed297a5141e47895a2ae58c1de57c47a966093a0c22742fea597ac6ab27a817ed9afe1a50e76aca99975149cace50c64d4717352c1b1454d28f10f117a9cb0e67c30ea483cd87366d58c152d5f1890ef64cbf99d5642ee48d4b1ab57c2ca39d5f35e2fc24cc5a3ea9847d5317ea28bb8738f557d4358d31)
(k 8 15 0x7f9822be51c2f5311496544c4c13ac54ccf9953d44e42be9c9ce2be18273aa6b187b89d15358c30458c9d39d591530eb2dd4532c54c7f96529232c0c7182afa7218ea49653ac6343fc528b72b414a5699614a32ca197a305590c7514e50c39fe05da623d54b1310f70bb58c608e55658926c0f51727392e0e751426c79ab25784d8b92ec2e42b22ecaf26cf750c2ca98855caf1823dd590ac8b952ca1ac6779aa0a51592ca54d311d6514c10bb1f40ef564c10e73aca2832cc14c49d02a85f8fe272564ef16e4e9722b2514ad0a494a2c65c856ab214b26c9c9fe16f2b2a1a8a728274b93d45641393ac7a93126d89024ce50e5184c70e51d64e8ac9313044c4b18e525c3d4bb161272c3abe2722c6989522c62ec58ceb0b9274654b19593943acc116361d432f4db))
(br 198
(br 162
(k 7 14 0x18216f36c2ccd550c8584386c8599ea6d89d13669831ce51b635426c6d83889b152499a656834c6a91aca85b8ad0b73642b439c569ea69856857a8642cd51ca0f11827383d4b915e2dc3c46099d39cd30c11e234c15663ca99a67a87a99d2bc54cf73541ee3ac9f1fe0ee5b85b8bb3d4d90c79b93042dc2fc4d9822859d1aa39a5c8ad0bf9a67a9b6065bb2ce9ca46ab20d963ca9816e469b2ca85ed8f3552f)
(k 8 16 0x4bc1cec48c0abe654eb06055f312a59fe0f157cd3832e6ab723368f98f5ec1d64d85987727427ca30ff23447c4e9720cba4639d89073b2ed995f0ff1b639d7758c284738c10d532c1fe4d8a1364af17f1de0e757ccb8c5afe1b36d5776fcd30b7a4639c6d4b7aee172af8739892be5ecff3954b19716f62437e13ec9b2e32630465c8f93639469b12a590b286a98b185b9b22c62bc58cb70f726c3947b9d6ce85c8d915e2c6738778b7395810758af3dd8f4dd5917319659c7386ad771770c157cb91674c4eb0eb0989a63dc6c8c554d810d90d90b98879a67597a2755365439c6d8d90c709d36460aa67f8698658db1a6ad83fc6d8c567c3fcd91a660436d8b0d91a6caabe09197a63cd30d33040fe698eb32c34c5bcf736c1963149d365533d539))
(br 206
(br 162
(k 8 15 0x32a51cd905fa8e2a6598a9aee176ac97b34c5643ad5316ecb8a99591530c1564f550c3ac2a66c9ea304a90699aa1a61a6216b2959355a505ba8e1a6ac9ca25e34c6d9525682dca10a30b72bc9b051af642cbf04d96e3fcac97610f2cc3cc42cb29592ccaf17b2fc2fcf70ff2ecd50758c128428e1668595e6a8ac90b2ece50b703ace71f23957b0a5ae6cba8e0ecace3e42dcbb5ec2cab9b2e97858cb29472bd0b0d90af42d5909b1d63fd5332c54c182b28b1b2e32ea396e1d60c127c7bab2a185da166d82b4598bf36cc78ab1933cc3ac5796e1ce64c52cdb0db6955916542c1667a82b4db3ac3c49b0cbb2626d5954c23c5f8cf95215e32ed897b33e23d4b06f33e2fc364af6954734c8d)
(k 7 10 0x1433ac0cab6650cc4a725e869869a861aac4a62a98a48a486aa9624652da556455c355594c41e25a9473d451c2c6a49fe1d618aa5834cd52bd591472b2988ad92f29651cf52740a59cae186aa6eac9390e1aae6ad312b58503155358cbd86a9471992d4f5069b260d354cd528e55c639b54c455c52d3756565))
(k 8 14 0x2f657c9c831d595245240b936c63c813ad392b24c55325e0b71ee1ca6d8e758c52cd30304e756431c69b0257858cc0aa610f18ac0a6e153604a598e18151c9c94b2e42c2c097b564eb18b22a31c354af1b61762d4354af39c2c6a99873ac54cc14c454c5a9eab28a496116113760451c9b89b9d630559172b28ff18b3d5a50a5abe5bcca8c2ac605cac65e9854e416e75ac228e1d6a9854ceb0428af8b74dc639d616eb097ac0854d81654182a393115b4e42f54b2e44c44c45ca72262a485ca9607c972c09312b5630d50a5b16665a52a62d4f5595ad))))))
(br 162
(br 142
(k 7 12 0x2bc1e4698a48a10b11424d9ee1a65c9aa08526c2ee3ca922843cc558a49a6478528812fa668ce8ad2a433c15634c7d354b29727782ec0fa4d9a63c8b939c2ee54c8104db7215e2cc214bb0b334c8139c34c15e409631365b9ee0abb9a6aae26c85f823c730ce8ba549a61632dc6045847d34ccb1760d31dece99a0b10d4508b933c2ae1772fa26d9d58cbb15e2ea172ab9a608134d6139cf9)
(br 190
(k 8 15 0x2ca9c85793e2dc528548790e22c69c8659821827a87f95a6789c83eb3a5b42e4ad3943e42bc6d1c50548f96745d0e54e45b4c113a659ce15e1824d839cc12e43bccd0408792b4609ea2da10e5489b1827c9a61621a6668af0d30f726c7789d09f1ee31c42caf0b33cc728a39713bc7d0ef3fc791970a59621625d97126c668b20cd2042bc658fa0f71f4a13e40e0aa61f2b292612634c1a6738f3594ef0ef1a6a184b8479a62ed0b1f4b90dc8b91425c42ca5c902d283ccaf136389492b4d5)
(br 182
(k 7 12 0x304b939c294d947c59c6cd531fed58c88364c142d5731e1a6568c794b06ad676942e4b3b0e30ea5ae20c72ac39c7290e26c1f2548d999a69887b160d95bcff0c10609967387385691f24c3657f34c234569caa587b8334d320464d716455371463c5c8ff07c9021ea394790f5102136738ff1f26c8b16741ca3c95a0f22e47c8ff6c565)
(br 102
(k 8 14 0x654c78ccaa62aea383ccb99de1fec3aca2f665c9798f2ee1e6b38b0a8e0ef51c2e63cd4742d572bc2dc5286c9feb181627c8a9102799a62ca61c594af16558c1029c9a67a8779631b31732bcb18779633fc79aca15717b594af51c3e451c354f914a5796315215e58cb09b2b8953165040acac787c88d0f923c54a8e1eaa99a6e68bb86c85ccf951caf0ff54c42c6c81feb9b2e57aca077aca7f82a4ff5dc5950b2a62dd630f516205791e409f20ad51ca934d9d)
(k 8 15 0x6a8b2b4a408594810bb1048d069840976468ba1de3cc751650af1a60bb3545b9ee0f3234f51dedc8778578d31ee3fc594f33557104d87f91adc9ca3c80b751c8d3d4a906a8a39de2ca698f22a43d410e1cc54b66698878abb1e4d8ff1b908f20452c578b10cf1ca2f66cb7234a1b96a4f4a96698f21ea54834cab95e26cf951c1a6a98a99361fe51d7765435458cef1ce0bb26cd90d52fc43c7c96119558ccb4bc39c6a8658af0bb3d43fc27c5126cd9073a72608728204cb16616679af60ee0f52b4811362ccd31e433c69962b291ace87387cb2a1f250c5b9b208116215b26c579f2ce99551c0511f226c3659534d9d54c9d)))))
(br 164
(k 8 15 0xc98c4858ca921c63857d6d32cf104eb3a33ac496d39434d7d19511a1626257d3545b4a9817aba96d15aa99a61522b57d0a99026382a6de82726995ad69023620d316e40aea2b4c4ada15abe99e02eb122dc40ada6c9ea1ea0b73d5692ca06aad298afa0850cf2b4f51b26256d16558caf04796239c2de58c408b109b1e4c70791962acf70428f25dc7b8bb96f2bc55cbdb2a798ab9ce1361e4bb3541027a8be84084d8f2c983c9766a9a60bf1422dd370f30f754cb79022741c4289950d334a409aa6ca3a1de3540b728e778558b7354391b25787787795e2ee157474af3cc2b457ada15e15e479ea4085986389b05298ebb85f51d11d204b295e798ab0354b12bcb761c20452ac627228e5583d48154c3ccd534ccd)
(br 156
(k 7 14 0x17a678e70bb1e23bccb0f10d30af23c32c594a115e7f8b73bccd0e52ca19a59473afa9883fc988b10a59fe66aca0ef3fc0ef58ccd2c42c5315f5e91650e697a1e23959d4c45f4a51722fa30e3cc19e5d8b7216b18cb15e778799b234ccd0cf1b217715b2a6b2b5a69854cd318ece83bd651532be6999a7a90214a2deca831c69aa656c56d852ca0d92746d565674f51ab1536a57d0d31ca0f12f4304678d35f4e74c589)
(br 152
(k 8 13 0x5a40b19ce77ad2be8778e517d2e269a4625e1ceb8873afa6256d0ef1aa3942e4788b18c15f45e9ce0e75f4d3073afac2abe1821e434c12669b2e624f719d3c42b4ce9ca0b1afa4b82c45589307126d7d34c2fa5497a7382a44d9a60f2608e503057139cb905d0ad394f90b93dc624f15b5531750af3345d51d1752e22ea8e9a6175475950548c10d51a639c355972c43cad2ce85d5810a99a635447466972c9854cd50a362d5759464c34cf70d55bc3bc34a738c99de6995f52d7d51c2a4334142438499de5499e09b164d30599523141565497d136699ce1561a65d4e70e71ea678e519a354f90f50c539c39c7a99e394790b9afa474ba88e9ce1ce17539cf90e75c56d2e543)
(k 8 14 0x3cc2bc5d99e39d5707c97239d631fe1573cccd0d50f21ce34c2045697d1e46c9ea6042045f4728e71e43d439c9b3656d0799ea1ea6c95e3623541fe7787f9e6569720bb3fc3bcd507cb626740f33bd772c66aafa1fe6c99aa585d58b14b3fc5f47faee1fec08394204f52b4b908f0731530b12ac2b4b964cd319d07ab72ba9b28e83bd4b0799aa364af0b11f2362354b934ccd51c1a55f47914b364274b91871a61fe0d3146779025c81de57a8e50cf90ff2866c8be8659deb199a2be1367982acd31e61a63ccd50b933d4305d85db26a19ce54c0853dc6687c8cd60417251ade7783c99339d4747561))))))))
(br 195
(br 83
(br 166
(br 127
(k 8 14 0xd518b3641b2af9e21aa7782ccb2abe3bc4d9ca18b262af8ce8db2a462aa6142334af013e66b2e364a91750ea65c132c49752ca508cd3141166c8d393119662cb28f324c4c4668a1316a98594c519a598638d48b719a284b298ac1abe7581de33464b1618b364c5312b28b297b1de18a1cad4b12b98669a50b95ec3946cb12324324c58c53bd610c0b521b24e4356c0b52c58d18f35fc3cc91b0aaf85c8df9a93646583c8753146486c8c93356d52c142366628b718e498595910cd5b46ac518e52caceb061462843bd8b18a0933142e4629b2142669d60a318e628a10c5334db5cc1493345c8c53ac2ca669b61b6354e72cd3f)
(br 142
(k 8 18 0x34e1b2645450db54c578eb0d915f2dad38b9969354604579e50cd595610eb1712c2f2aa630a1695ccd518d54c54c759856a4cb8604d319a3dc75ac2e998a0af5cc177625572dada9a71912e6a283254b58465d5367454c1a6778f715e6a85b9ce3ac3accd4c415736cf717e0479e66c82e4f324654caf862ad23246c8a99f2499a615708b24d693521e66c98e2ae364cd0a91b21652be4998a334eb0cd15f31c18aa995f3aca10db0bd9726c836cd30d324cc50c53ace762c1e66c8628d916e7582e56d14958457d5334c1a6798e72bd43)
(br 152
(k 8 15 0x64a9634e5f5810f1172e4878a9218e19a788e519614b3c4e70788d519aa48649a71ab5f4c5b023163cd1f04d8b924c5b9ce698798b70cd27c7387397275abe075b4e5c8699f21e2a49895cc334798629ce3ad710629a62be728524c4abe6a8699920d357c7599ab281ce62cd357c0b93e4d318e09b15ecb8e7354f30699e22be63a46ab8a1817e69ae6d9865cc6ae6c589b062ae67597d0f70c90bf6ccd30c53ac66aca31ebb875839ccb9a63ac66afa5946b46c4395b31d6cb8cbafe6a5810f11ca1ca638eb0eb3359157d53)
(br 162
(k 8 16 0x21639c34d53157374668695613221612caea9bf2fa3358b1cd2846445cd0b14b34ab0a3e1b639469a865c8a198d085b026956119155c395651524c824ce71b60a51bf14ab69e639ca99162e25086dac22a6668ce8b0a865b839cd30598a55ec8b1422a65eca905c47d2e54319a19d594b76e4d904fcdb16e668a1b6e2c2316b986ad6150da50594d30a9aca6db1636654d9716619754d9d604f90d32ae322674c5ae60cd5ccce8c08c09b61e6d0b16b2a7227e366a585b8cd0f36cc634db50c858b98eb15e6ccd5b1e27e52c31e698d998f3642bccd50c52cd5b3ab685c4b99a619d5fd9718d2e25d54354da9)
(k 8 14 0x63c24658b66292528ab06c8af3148fb0a30a48d8b0588ab14a85b3e3160852e59f0f92ac639b62161de5c86498e2ac2acd31e248c9b0a58c928c0c647ca49b611e6488f9562dcd315e1b6638638789612a66997d60436ca55dc3cc172798584d92dc6da860db50ce71a92d21e211ab0878b126c98a0c71e23ccd3ba2ce8629491b22e5650594b969c1cea18b758439cf11435f4322af8af9ce32219a4fb1ea9aee16d30a629d303358331452dd358431430632cc53a6738f33c42cd7d15f18974c5846d97f17f65cc554c60c142c497d54d9d60454c54c2e55f6a4b282a4d317e31431457cb96a4e71431ce2be13ea9926172352af8af3cc594a98c88a1352af8a997e6d9b22be1a6798a99b61a6314314db39d6962ceb)))))
(br 162
(br 169
(k 7 14 0x31a7f97d0ff18e0ba75ae20989722444d92618162cdb18d0d9a723e4668e0afab28498db2fa5c5975fc47849839d8b2922ca2cac5b82bea1e2ee23d8f34c0d543c698d5b1eba977078a1eb8879ade172172c79b6a181e2c59a631d0b)
(k 8 16 0x6e98e32e658639b20af5ccbb8668b728c598c78e750c42c6354318d27450c7799a2866eb2ab0833ab09731b516155d435dcb7867577292bea3a1ba3bc2e543216286668334b91f28e82bd4323e19a5c873a9631650cd918b2867cada31e23e50d0b0b91f2364e714319a6daaeb887f8b691a0db4fcb704d82ee69cb928cef36c558519fe0db28c36ca10779469896ed187f86c9ce16e7583644fc6c8f92e56d16d3346cd9736c1422dcdb15724cef64c3fc5586c9ce3ac47466875b3a5b83accd0b539c39c598ff3166cada1461aa559de1723bc18f3bcb928c28c3ad9d2dcdb5cc52c3bc8f838956bb89316e08f5dcb98ab63c1b2d997b08fb663bd4b31e5dc2fe316b697d6cc9caae22a15ea5ae6739a61460d318f28d5764cd197342c26c162659d61822b452c7c96a0fa4c49c98f29647cb934c34cdb17d0ef1a6a485fc7d0d32b4b91f26a8c78ff046adac98b69f21febd86956f2dcd93cd65))
(br 164
(br 142
(k 8 15 0x2ded28c2b022beca8758468b736466aca1a73557d00cd605976555f1a30c70b7364648cd362694a1594b48d386e88f62465d575f468c5f5835b5c10585830f31bab6a962da2fac09970c0ac2c1b5619a30679af60b75bc585831651e6bdba62dee184597d11e5ec6685b56f2dc312b2942d18ab97729691863d7d066aaebb96534c31e69aa6ce82dcd315f1ce5e8ab865cbe9ab34c5aabe54cb79aa0d33bcc90a309f3ac6999a9886a8778e71d6af8478ab5b4a986d8d30cd17a758e758543)
(br 127
(k 7 11 0x27e31c33a6c8e55b4b78ce8638e55b4668c1afab08d68f31390f369cc488fac2be86686aafaca8196ca8cd166d88599836256d57c32e3bcc70ef3346ca4632e0ba98ed59972dec4aa617a0b13bc598db33436c654c70b71b62accd2627282dcbd1961de2dccd3ac2846559d36439436c638e52f4674589853346c8c95b565)
(k 8 14 0x2dc788788ab5b415e9189f16e778bb80d2be9a6af95317708f3bd6536c34c3356d16f19a6c82056d2f44dd9516d16616d624f12de19ab08669c15f432abe8698bd19ab6a86af8ce8beb1233ac08d99435d4b2873465caf9425e85ea8631ece8af9433742ca6d99a142beb2aa99d62da4bc3acbe8d304cafa59abe2ee32a59aa60d52ee5f4b308f5b5653d416eb78e70648c76b466863ada2d2be96f0d52fa5bd654bc2fa6a8d32ae5b4b2a4619a1ce3342fcd31d61aa1aa654d319a3ad7f5f43341a66aafe1b1274669a76b5851a72de19a3958516f3acca89c8cd0eb1aac4afae68698294c7394668658c498e334eb5b55f0cb97f5f42debeb120cd5f59d0eb13615a5f4af9a63356554d31)))
(br 178
(br 159
(k 7 10 0x1ce1b6c082cd8157cc18638d309c9b6668afb2a7a86d86cbd21b62e6c78584c50f547db366431d895b42f4668d9b4e5bd3106d9a62be778559ce18e75a3a32633ab9836cb36cc312b9822cc9b12326ccada0b9315b352c60c2ccd19d61b32ccdb57cff)
(k 8 15 0x7998e1b63cd37011e28cdb5dc4fa7248ccd18b4c418a4d8d309b6041a631ad98c09b69cb161ea17d5fc5f9a619213665cc5afa798d986aafa7382b4d33953109c98e1566987aa626683d4d31b68e84c466898936314c73fc34c136988d36241b6c08c4a62334c53ad530354ef36c3bc57c79b320cd57cd9161624eb0d91b61b2758be89b6256d18b0d318211f2b4b90919b364c66b160f334c99664665810d315f15f34cdb4e4316c68cd2da6c8be89b16a605893d43ac2e4639e60c5abe799a60c5584d08b92fa7386298936d1d07785ccef6757717757c1ce5c8d93143ac638f30eb5ec364e70d91d61b27398a0db28c799dec5848c68c8f2e639cc9b32b68628648d918ab6b1230a31457cb08c562c3656d16d625813fd4b))
(br 156
(k 6 11 0x2a62bec5b1a1661c1644635b32fe674c5aa6ba8584c283bd4b15731c48caf1a6beaee66834d532fa1a618ebe8cd57caba620cb98ea98c693f57c5846055f52cff)
(br 176
(k 8 14 0x1b62bcbb8558b734c64cbb8be89f43c3c4d287385c93e36c2da4096e6c8cd0f15f463c73873b565eabe7586e85799a3ac55cdb11511e6983adb739d1d0634c29ceaf86fd231ce60c979895b43acbeb020beabec58c5077aface8d48d491a2be3bccd0cd3158d077a5e33ac48af98339c91ada7f834cf3302132624eb19915f1825c8ceb1273a3aa586259d06daae3acc50655b30eb3fcc554d3712f31e1ce2cc519fe3ac0db364738933ac3acd30e1839d8d6cceb2cc2ccff57d3f)
(k 7 14 0xf348c2e4bb9ce1a65a42f45f4e750c1a62f543078a8665dad0d318e3ad1d5d44fc4fc50ce73ac4fc739a6b6823a499a648c79aaeaf8cc8609891aa2febeb4a172c298d07884598a0d59fe65999172609ce1ce5dc22cc4abe312be9a6332624e5077a466683ccd33256d52c5f46a8669d62fa34ce7073b1234d8d18931e1a665d7d06a8e75f5b50cb9d6668beb2a6f45f434d9d6b4674674d3474196728629ce34d8d5a553)))))))
(br 76
(br 162
(br 166
(k 8 15 0xe70558be9ce789a61a66d8175cd05d584e50499a639ca910b0b29662fc6cc9b5b435e5ecbf16310b594b30d359c366b39960eb14ad98ce8a136c294951b31527fbb2c882842fca907394a36cb30b36fd916e416626c5090a23a26da50852a46ddb91af604b70699b359c59d7f16755cad885ac650c2dc858859962ca598e71febdb420a531c39c34cdb2cc36c7f9b92fc5bac26c81eec0852d6118b2e656cb096d604d32e436c2e4e532c0a32dc1f4b326c1ced285bb02579b22c234a6d9aa7c839c342699722fc639e20c742c5b823cb934ce504d98e2fc6985b9671fe3225099615242c5949b09b2dcb33641366990b36d39)
(br 142
(k 6 10 0x9b3cc85832cbe982738798f905fd4956c7cafa2fa7385a873982b29a61967587598118e0b73ac63b2218e2fe2eead9632dc9b16521634cbf0a1302322b399602359d644b7634d9)
(br 169
(k 6 10 0x272c69910498db2b581065d7f17e6d98f674d30db09c9b96ccce94934c36c604dc8b295b32ecc94934dc15f45f46da8613631e5bdad16f6350b)
(k 8 15 0xb6ace0f332cb68d55f431eb6ac618f16e46819685b2ac696d58432c3650b1a62960d53cd7b32e1aa85b4215e32c0e632c7d17e2c6478891426c96e1a634a609972166d83dcd51d60b73d46b4d985cb1e7987a9b66986986996e18e17269a1618f34cdb394ad07386a8d915a798738ad2ee69859cad1ce3950b6843cc6a86ca1632c59c569a6c78b184e50f34cdb0ad0569e6ad96306c99736c72a6e1c732ab9963366dc96ec686a87396e0704792ac738739726a85c9ca36215ea48d89496646d0355491727995a6981366a8b915a698d9b2e6dafa1bf67432c0f32d4f534c214214eb36c2347a89b08a9c12dc658fa2ccd90cb06d8da4d87d0db2b4e5036c8d05d2d4c11ca5cb3230216a1723eb3216a395b13e431c698db02dcb30b726d9d365495b565))))
(br 166
(br 142
(k 7 14 0x17734c628918c28c697264448c7fb126a87b8b298134c5c99277848c5b9ee62c645531fe6c863c5b9a631e628d939c13e1367f87f96e24cc582149b58451953324364325532fc2c2648b734c204b38204ff284284a9967167274b0992658498cb14622ab08c498e3123649d03251560553314eb)
(br 127
(k 7 11 0x17f0598459966a9e214632c39d6d1b66c85b4db02b854c9b24cb314259c2ccafa3e639ca1490b32bc2bc2cd7327c60442aa62a65099209d0b72ce2858939cc51890b32e42ccc4854aa66486049d152628284c918a519961672e425cb33943145dcb70c560459c5094a306314658bf31659d6d364eb)
(br 152
(k 7 11 0xc50b93c4136a99773241a67b8136eab1278832cf127415e26d9121409b3c457b12a587887795e2be3c4c71231567bb4a6a82dcc51bf1436accb9830d38c72fac18c89813122755327c0b915c5198f4bc624c795f18aa992610a31cb7324eb06a9e22bc7583c46a8ab2a6be82c4d501e8ee3e44a972498b734ce7)
(k 8 18 0x9316509d10a7c9ee31cdb024cd33bc32c54cd308536cf7354342296c69a621434c9d39c27427439d7d31a698bf18e324f10cb98d2cad89a10b0869b9a2b5b930ac08254c8849997614b30e723c3226aa3e285c90a1b92b68d09911a13165f5854e4e50910c919657c32cc529457cb91831725b8728c51b92e418d584a53642e4c94bc2e43c4cb161314be9ce0b298a488a50a12e4be9b60b92a6698db165314594c91613658b15b0a55cc1a6738d9115314364c95846e5650e5192745490851e23642e4c9645770ef16e32274cd386155f3c4be8df8afb561a6e98b7584b30adafa03e992c4ac215234d536741b21b3594c95858b0458978e74545b86e47d6956115f62c37ee699d08b27553315810c90428a1b4a314c914318307d14a3996633a658bf0733126284691e6c8b10d319672ac262c27c25e59a92181394ce9676246298e1ce788d5873a86314b95b4eb))))
(br 164
(br 142
(k 8 15 0x4b9965cc3fcafac610a2de9894630657c930ca952a98b996312628ca99421612de5ba8664832d9d0cb4c41f4658b7a625b86594215f32c26c5089faca4998e16ea197a1de16e32617731cb73ccbd02f4933ad532fa19554c6257d3d4d30bd39c26c578b095f0932b6779530bf15b3bccbafa32e56cf519739cd317705088f1cc9188b0a124c658ab3bc24c9b31c1567789189b6242fa919772a6699ee6a826d6509baca5bd890af16e16e3543547d1832b67f8c72a64db3a0b79e65b8a99a64785dca9b3a6bcbf0c2abe0b798e5baca0ff2dc5a87998e32a694d52dec49420698e73558950cd9)
(k 8 15 0x9b2f55315f5f4d30698d2b5a1232359d59433ab295f6141a6af96f5f4d505dcc095a15a1265dc6d95331c54ccb5f4e515f2a6262b28a996109d1654c4cab2613a51afa648bb82957d32a6958917d5845dc5dc911ad6544dda559431c595532fa9885f469aa657d812f4eb0d30e50798c296e6482cd6536c5f8cb5bc25e0fa0b736cb35945f9b22860da214b314a6487397ab09d62ac1922b427d5f064aee979d636425e5dceb2f4c75b45f4275531b612f5b4be8afaa6648e517d35439454c77875abe2a66d85bcef3557d1772be48c798ef1b6b698e05fa3e6756d16d604ca9b27f82755f04e9b618957cad9a615f34c579aabe9951990d56942f4b50b55f5650db0624b55f4d35b4f5))
(br 156
(k 7 12 0x3425e82acb506db9a34cbd0a98e72d432cd917736d9d19515315362c569a61cebbb1a7a854ce733a63531594196c68bd3fc2f4658af9b60c78ef6ccbd8c5abe50cb90a131650c7f9b6b1852c24c5eabe0f357d5315f39cd31630d357ccb4c57d)
(br 178
(k 8 15 0x3ccaf98917e698c518e32417e6986992e31c34cf735432e4d8c497d57c634c53ac36c18e758c554c2a66ca3a9b8778919a62b66d8be9ce2ee0ad62c674d697a635d11ad0f362cb90b95f418a488ce97d6245cac61892f41b6b0afa315810b79bf326cc8cc8c56c4b08598599361923948f18ac4ada7582e4ec9a617d3ac314db1aa11f5b436cad0db67416a614ad5f4d36645b4c69b21b61b6c68e6b660b56057d0ab1b65f56d624f50c118a17254c558c58af3cc312be8af39cd318e1ce32c284c7364324182b0996136638af9a6314eb4754b06c96a17ac08b08325a521457d6f0ec9892c25eb02758b08b91b31b6085674b38d298a75b32b683cd9918e2be34ceb0c7364156699ce8e86a8eb0c09d6d396f4c53f)
(k 8 13 0x296cc8658738f934d5f06985ea86af8605231813ac778759961963c4629cea5b12332625571892a63121d6ca97a61454c54c6cca9897a86ca8739d11436555f3ad8d1430d5abe0d9356af83252f6243c58350c62450d5f52ceb5b42e45e99d18d2be18a57d954fc2bea583656f16f23e60d4b4bd6d15f54cff01e6579aa32457cd350ca98314c10cb1e66a8739a619633a648af92f1fe39cc53ad4b475610778579e617a75832d990ef196c49cea5839c474b90c91b675a860e750d53050cb958c4bc75ada11f2e4658e7372136c48ef3fc39c3accb4754b5857d))))))
(br 115
(k 8 16 0x2a67a83d565674594a99fe29232c57cba82055359454d9d4c452cff2f458c36465826cd32c61b25b8ff0b752565143216a9b3aa2832d0f065a621967f8f515e196584b952c2ce2947a8a293665aae13915f296988f528a43ccb14315f60cb358c2a64c4b19963fcbd17e07a93132d4b09d514a198214515f65d5307c93154ca5aca0d54c56309314957c514a4aca7a8a58a48f9514af1532965946943554b13a60454a8a4e4b934d7d0699834c4156988609612e4116659fea589787fabe5853f0cb05c9b2305712eea28cb95f306a486254b0b307126c136ce9b229265a8a1b27f8515b106ca96b08d896155c214b0a7e5cacab68af8b0a8609b28659c59563365450b09652ac4da9619d58460cb08b95b42c2448b9594a29960bf1366a8c1996a4858cf91a52e423ca929232eaf8af81f5455953f0a4abe585430b92925145f42e55f58462cb097d5954b34d1d)
(br 114
(k 7 10 0x16e0cb3e462d3942c5f4498b196e4d8558a50af2ca5f4b699697885850c9331e69aa614a2ac1a9354734a55142b4ab5f425eb08ad5b4b90abb3a33a32d2f2be54c312a9834d23674514b75941a67c8892f4162af85c8c715624d2f065a962ac63a4613632cb75b53109c8c4aa61265983124d9265598e364ff)
(br 108
(k 8 13 0x14b27e7999a1e64fcff2a619a0af334f326e0f352cf50b90b733434cf54fc0c99369f9e652c22ccb3fd6505dcb316e66a8616515334c274b73d40cb2359d3fc26cbd027c4fcb73cd65335390cb16e1661612bd6d1962fc32cb73343dc2844d8af3cc5f8509968ea9218f7347156d026d6d0d9ac2598b6ace798b3852ada658bf1432ce58cb74bc2ee7b8bb8a19675c4f347434c16e5b4f74bc16ebd8c79a616e5856d3cc36663cf342c12a7983cc8b32cff5942166583f86a91e6986997e1664f8ff54d45)
(br 106
(k 8 13 0x2ca2ca58c3bc0d323cf359427eb29366499a1612bc698a1ac62964fcff2e41723ca3a2ca2c6a1ad21432965c8be9e214b3bc4fd691535f4b2992069972a99ee2fa594ba9f298858cef04795e08f204d33cc31c34c48c9b12677877877877afa4d9921a63124d97d3dd3109b126136698b08cb2d2126698b78c4ab6559de1612bcbb847ad232a63c23d691264d9e61a63cc3cc3ccd323c15a284f30ef26c791eebea3aa488e82dccd59450d5311d08eac25c4b29e60b79ee3cd7110b1deb295a5c81a67b8f339adc832d536a4b8852d652de1e6ad83dcd354d495f44747043cda95f44bcbe87baca54d491e42deb085baca0f35957d085afab89533e545)
(br 105
(k 8 14 0x4d8b195f12315f2c2a4a3a5149315b15b246b29560b2afea9843d535f4c78a98a99522be9c83789c97d0a924c8f1812d25f49d48cbd13f15f1775f54928a5b81dea5aca15b17d15e62d4b5952306cc7f1b343cc4aca31647aa6559ea1261962fc47cab17723e2faa491e17d525530beaca2dca9a8a66854c24c3e57d595452e448c4e45dd6117d19aa2aca57823d490b72faaf817abe88d15f24d4b2ae16e63d3f0bbafaa483e57d09363c4e48d13908f3e4b75156509b0ab5f5533d423cb093f0c5926a29430710bd58456a92296524a294314b584af474f3)
(k 7 12 0x2c42de9c94527e294a304092e2c63fca3044946398518a4a464586395b27e5149b2dc17226c585433065793e2ca0a558c5955b5145144faae4fc2bcaba8685831d6d2e25141fe5884496e12e6485793eb286488118e3586396516113f29616252c7514b32446aca5791e05948f2bd4b0a55158b0b29774e423d4914a2724f9420b72ee5789f50cf3))))))))
(br 90
(br 202
(br 162
(k 8 16 0x34c64464cbd9775241a6a49321a61a65b8ff4e40ff4e4e5225651471ca0e542d5310b58c3e4ab9530f958cd50b7aa6354c708799354ca48a9aae51cb19a6be87389314928e2c6be81323993934c5faa6132659ca2c22925f4b09991645f4993542eaa98c0857963136978c0aa6ce9613649d0b196e17d5247c859d7b10b2862dd6f0cb136ab9b2798a988595e2169f885ac626cf116318f05fca48896bc7d2dc19e4082256316f2bc5253f2dd9d1393fd651735f42ae585cd5c4332ab99d2c2a39de1962a451c810b0a8e778b29f26999a10207d1ee5c8bea926a8b297d1122a45f4d51572ca5c9de17d524e70e716732c264b28b2ac269820561334f90d4b3a1322ee1feb996f0f4a8eabb3ac09630ba9cd1f5711b5191675653651d)
(br 164
(k 8 13 0x5ec3c477aae2c269859450d5f5853f0bda4615e798d90b09e62ae6a8abaa62acd317b1995b4f15dc146778639611aa5dcb70cf0c1b3a77847aca9195358c2a65f47d0bd1435b4cf16d31c5f45f46cd75132a984c85e97d5d5470c98c72f455aca69858d5336408523db11632ca2c61a62ad65205391625f4cd3d451caf8cead25945a4ab8f754c2be54c649e231d6d0919691c15d4b2b3a6a851cd32be2be738b49aa5b439c6aaa6bea622a632655d610da858d612d25f59d334132be8a186491eb08ab34cef1732be1933bd6319d1eeb08204ef0d30beb3a778bb1f5691571894fcf33542ec1c42ac9934c34cc73d42ec5844097d34c2ec33aab96934c6253f2c66a9ce33a18134d5308f5b454d633651d)
(br 156
(k 6 10 0x3fcbd19a55c2ae66ac20b199ab996113717a1e66cc3cd233355759417aaf8cd50c3346646d56355d7d0f504e9ead685944c5692ea58d9d34c136728102b299734cf50c73fcbd020434d8f3d47faca668b18cd5f553)
(br 152
(k 8 13 0x165073ad22d269869873b261a6395812deb2834d691eebe8b4855cd339c72adaa983e464a7e0b49aa3253f0b2a7e5a4ba9a68e97d02e4e71929f85953f34d6d0b2aa61cab6867a4632e152a99a6ababe0cf55c5d42be69afa7a82e55739c15733254ce75b46998a2be648ba9ca19d5d4be9aaa188e83262a4d35a45a4891322d2648b4b02ce819334cbd33a3262bcd51eeb4afa1b16e45bc64b3ab28af81523d4d3192be82c9aa2fa78ad21695f5995d547)
(k 8 12 0x1f2ab9991576242e410a5bcd90b931c36462937156738c94741de6a99d3341766c86cada1aa669fe9f86c86c83d4d96451d11d5a45bc9f9693fc1b9674d90b79deb48d33341de6a8daa3acca8e16517a166af86c86cacab6a7e4dca9833cbea8616d3fd3f2a6b18b182bcf350c1fe1e6af9b29f89f94734c50c5796516555c23c674a319655c6993f51cef3343cc2ac798d31572ed430bb1630d364d4339c35553050d9339c5a47b84c8f76042bd6f0cf12639d573bd4747561)))))
(br 162
(br 105
(k 8 12 0x5c57717755cad863d7716eb08adafa8e8a586c8b91573e58f02edb32046ac3d456ac65b887956bb847cbb97f6cc64d8f18f55cf30579ca3e50b1a72ea64cb18b19f20d507d67476cc9aeabbb3252c9cafab286fd7d1636ccc085fc9318b2fe39849ac68f8c58c0b66ab86047aafabb8b19cf0be9ea1933d56d2ea6050f1153dcabb1e28663c2c649afe17158d1f65d5311f07a99ab88ce9772e22e266aae2e2be83359d19d2b423c8fafaad8c086c8f96748e85799ab08c9961115296ce87799a0ad1916c44c4992c25c99d6e44743325c4d52c2669f2199674d959547)
(br 114
(k 7 12 0x322196cc96d5f432d610ab17d0af2dccb057ada678234d90c74e4ff04e56318f5bcaf0b99632bd7d1af27e4da16b2833ca306794619e5d8579561b27f85d8f90bb5249cafab2aee302302ce82e4674f95957d2c2a38638beade14632c558c11b22fc264c75b431c9b065ada5f59717750d53)
(k 8 14 0x2fa14b5b4674baafaa48286b6ae25f4b90beac615e43851851916176b18a3a7e23ca196e1462ca9c82ec51aca5b9fe1fe196978b0a8e42ca515709cade55caf07c8b95953f3cc3d422ccd1572a458ca19721ee10e518489772ec22c4799a7c99e778bb9652fa2ca2cabe84d8bea86798baaa6a48216b19471ee2ed711e65841de66aca093199594ef0ef6a4a187b936be9722c20ef585472a60fab88cb8bb3320f31967789b335653e4d502ed6f0ff176bd90b5944e82dd6108f594c08bb5dc42cbd98151ca98b089d2162f6274b76b454c5787997b286b081e657a1615e23cb759451c11e79aca9f85b97158ccd08f18110b23d9d0bb62c24c2dc5daca5c45c5751f40af55cf350d1d063cf31f2b094b0458813223e59d0cf62d6505f99b29611e7f99e26c55ccb54c52c2dc7c982585715b4d9)))
(br 152
(br 115
(k 8 12 0x25e5c4c51475a4b2862aa65581756d2ea4d852cab1726a86a8a48ce845ada5f55315f51c9714943c5242c6bead25c457d1d14719957d8507fabe36a22cbeaa61fe2aea9b5612ec1adaa59960c552c08b24cb1a961895b53f1631aa2e2a597547452cb18d52ea4e57d57c1e2b691d2e25955711d11d5d42e57d2e22fa6aa865d854d650abaa608b326a9926b6864d6551c33aa397a17224c62d471472e26aa3a1aa5b85dd6315352c2e4a9abe2c65dd431972caa4867c67d9d182b482bd6952d475f4d3)
(k 8 14 0xaf86056554c595471471652a63e41c4a92f4594995f41630f957c8f5f459452d7d54c0e2a4975204cf17d28e5b82fab4a8e558478b4a7e0bba3a5f4b71772d258c9b14734d491492fa55d430b49a6a99aa2d21961532ae57c5257d31c9b3244c8b18cead22be5a4b1afa17d312a4aea19a2a6459d12fa0cb2a444b12b699e788658bf92f18357c57ada4fc2be1a657d7d0cb35457d8952d690beabeb1863d6318f10b5bd712d21a6afa8609319734d5f55c1a6afaca17d17d674608c78cb3556917155c5bc3353f13f5a4334beb2e17d26581595473bc55c18f5a59d51caf8408f90559f24e4bd13f0d55247c98927254d9d5944bcaf8a4aca292ceaea081162af8b4aa6182e88b90ad0cf54cf90678bd196448559f2c48525890ad3e5655b4e5))
(br 164
(k 7 11 0x67ada17b17755cb29812bc2a62ad6d17723c11ebbb02699e619f15f5dccf16d34c4bc55aca19e34d7d0afb3e1895f46b4be98923d776bc2b4ba85d9b23345d4d30ab05daee698cd5f5433d41b3594f558c2bc4d8bd9a517b584675892fa6a86a9421a632c5bc9f9aa3024fcb791e2f6624c097d28458433d6d2faa19e611e5b4c4823cc72a635e50d7d34cf508b09319e5d96109934c558c483ead26a85ecd30d552d7d39d1d)
(br 156
(k 7 12 0x185056cb758c79aca6681a65e85b8ab33454d9d15b15b675770930d32ac5d8f318e3658b59436457c6b55315a156b29a62a632c54cc72f5753d4264669435f456c32c58c5e9b2051962778ab1e6668728ef62d650d90d956c31d5333aba819a32cef52c52ce75f4ff)
(br 176
(k 7 13 0x33e19d5bcaf19d55d4709f92f2a6ceada1a61de3cc6c9572a6b6b160ef51c19ac297d12f5b41b246872936176738519dec58778558bb39cc552c624314c5abe51c0d939462ada335654fcff13f18912f0ff6756d52d630bb84bcbb9e65f4af1b258ccd50c09304785798ac09ee5bc24d5751c28c5d8d350cef0a1aae34ca99e61762be2d2ce86247f98ab297d0cf15f2ed8b52c2ec69a861a616955d810a19a6c98ce98b52d4739d1d)
(k 8 13 0x2ed8f3023342ec778779e639d1d55cb1848cef0e512f3bc5b4e758c0b9156629ce366366b1877b166785a57d2ae2faaf8c5a4669867923364f50d9062d5f34cf912f17d57ce74745bc26ce51961ca57cbb09b3543142e4cb2d2112c48d939c3242ed6f2d219e32537051a6ec48b1abe779fea586c47c8d9604b48b485799d326302ab99a19a6756f5dc2d2778c5af62dec08c0a967f8b78ceafa17339c698698ef62c11ece9b2cc991073b62156322479a61b1314e69b2c0a3aa38b6839d6d1e66c83cc3fd9d5b4cd16d0bb364302334b934cf50738b70cd0364b7315b30d92841b2ce87398a499fe5d82e4e734c2e50b58c26e26c13623cbb3fc39cb93646486386391e2e4d30b49ea156778cc93705d3fc3fca39567398a0f32b4cd4753f)))))))
(br 172
(br 102
(k 8 14 0x1a65bcab8b6aa64dca18a19453e43e43e4b71563fd3f09f9e228a50cef42c3d4758ef0f509f3bc9d1452fa698e567465cbd8ab87ca7e1cab289fa16ec85953f674af8b9a8615350cce9495b4850c50c599d55c2cceb51c2caa3ade33aa4847cc5b4a18b55d0b5145b4b8885971514be98331aa1862d472be3fc4f8f916542d3f58434c8596f2e62461a6afa9214911e6999754c65c62d571971a657a8e2de55d370579a636c55cef50c2cc316a39a62f6316b4a1626ec18b4a8616650d5f4fcd515f16f584584c59855f4628c7a8609f63c1b6b9abe28634d532ca8a8a989fa163bcc710b1de50c69b3a2be3fc3bd230af9ca858b9a8613a395530a291a21cd365d39)
(br 110
(k 7 12 0x2dc2850b18b1b233a3e9360db0bda7e73976a18514e719223428e648e714348c9d0e71e65088507390a4495e13f36447c890d913a509ea2162eaa189b0919aa33caf18e314910a29b267454cc511212262c2759d1645f463c9fac2176a28c7aa6a18469430a1a8a4dcb796e0e6628c7284eb)
(br 94
(k 8 14 0x2de4585d4d51b65d89d0c51b69f89f98e10e1024d844ada728a196513a1ee1eea193f36454c7995f1366385b5533c41ee6c9aa0d943ce705196e1ce1ee6da862624d8a998e7297207baea4fcdb1aa1760b73dc4d9b64e84d95f1aa63857cd518a1ce4d8c708b146679e27a828e6c8bb5bc5bcc70b2a6e57c2cce718e9f9fe09cb123947c99e2ca2ca28e9191662448d0f1f26c8a18a1af611e9187f9432ecd50b30a3966bd89ca86286799ce578b995f28632c16e598ba96150c57c98996738afb1228e4fc9baca2865b5530b7b12312b684fd8957c6254315f27e2bea19ce286a989b8cbade4fd6536c142af98e3122e6a995f26e15e15ea19ce31239d3f0810c236565314eb)
(br 78
(k 7 13 0xbf94717555c9b8c997517631ccf89c94528ec089c9570ff605975cc2dc5ccef312b78cbad20c727e65d5f28626250d6915f1ca1ce628d54dd8d0d315e1ce1ce4c8db0d3324b919d17b61498865cbd8d3286579311c45d4f51fe2f615e26d571761368a8a28ff64cb7b826a8b0863b3a1ce4c8d53957d)
(k 8 14 0x57c9f857cb950cd91920b097536c69810a6d9caa19720aa1a6ba99215e2e42e53f3647d039d431b22e839c7aabe9f98ab68c78af862ade5ed971376a45c41fe9f9235ec5ed5f2dec584dcaf9d962cf29315fc5bc6a93f15e27e5c8a19ca2de4fc6c8d315e62ac22ae4fc9b9612e22aeb9864d735145cc32eb9a8acf84fca19473544282c9cab4872adece8d291507fa7e50cd90d93c471436431a9f9a6b097210a364ce9cab691a02a9a602a9a6648c72e47382646484e4b954cd33c415450c4d8b73dc50c695470aa4544c9a616634c649e221657cc703dcb950cbb3540b09b6ab8af1752c27397231c6586389928450c558a115e5144a899354e51f57d)))))
(br 178
(br 142
(k 7 13 0xc536c668302698d955c6696f1d6a982dcd319a2ae6c96f17b2de5a4eb51c19a4dd7b17b665490674b709934cd91622c2674cd51460c2f57306d8ff1365d8af1893acc50c534c57cc71730d33bcc90a2ae616e508e71663145ccd309b1d62cd5f36410a5a59d3353f)
(br 102
(k 8 14 0x1731a6a2818f54cd32921a6af8699b69c838a8e1fe2726d8d34fc15f34d3f16951ca49aa7a83547faf60d55ed492de169675570afaae5cd3908b15e1991f57314967451cd35142e65b8c91733fc2dca317336c21cd34fcef08933a28e588a10a29b63725a4a4a8e12228a5c96e3e8a4b0a0b4912ce8b91420bb5ecaf8fa27e0b15ed49614ff13f5b4e50a393f2d25248514513752454ca3ad2ce86c84fd992244fd49584234366af9b61b6a98af9622be4f8698d98d357cb71370db5cd454e4eb)
(k 8 14 0x704d9192161694c54fcab8b7aa616f1735145ecff36417b4dd391326245ccd90d35a4e51531536247a8ff2921ea6c86ca8a6a84898a27e6456d6740d34c43acb086c86c8bb57cff4fc18a34d532c21612a6629722a66ca72050b9a6ca8a46b1a1ce1892be3e96d394524b78c78d9abe1026d84098a51d530c494936d3713f1692dea998e7582623155f0db0613154707f2bea99d65b4b90eb28e5783ad5326e1b69f9472927a8728eb1812be142dbaa60eb5ed47147272c98459471cab78bd8c18b357c60ce7044ade1125d8c90c5365730d964d3f3fcbd)))
(br 176
(k 8 19 0x48c0e550c69aaeaf92f0db0d352553077a861b6698b315f42c1deb9a5e9f89c8cf8c9a9250c9c9a62beb785f95f1a633a918a1ae2abaee0ce8dd2162dc2dccd5cc2865bade978858d31babb83bc2e4d33346c8dd33aa3a8a2e61812c46cb662cc272b9b160b6b16d989c9e95cdab2921895fcb6862b1e31a316d5abea9836d8d31e1ce27edf9756cc6cdab066abea9a862e61b6a1ade19f2dea1b0618b57c2d2afa86be8af8afa86515770c68cd4fca98a1ade515710b30af96e62ccd0c5abe5e86c9ba0cd2e46c8cb0cd5a4c50af966be8628739750d96049fb66ce818a365752946dcc99cea1a8e758624a38c4a6e16962ccfabe514eb1455bc33ec68afb4664ca383658d2da1de314cd0cd18a31ae9abeb9a7e7f80d36745a4c53ad470eb1ee069a8eb4b3aa4877ade19a3146754755c34d450b9ade28eabb1615e1de2bd57055ccd3bc739762ae39cd30cd0af5bceb50d1d)
(br 175
(k 8 14 0x17f31619a2f5435f42f42f5c118d2faa1aea1d62faabaee06c8c72744fc6397aba8cd3d45f4cb97f3167f8ab8d30bd0b3286668dd3ac55c4e4335433ad7d0cd5b413a2da9f97d1a6599ea09cb3e598e09d34fc23e5d93f166bd9fe0ab93a508638eb4fc3646693f0852ec639661661666a97d19a698bea868ea922861736253f2ae5ec1f2baade2de9c9812923025bcb485ea722f65a49c93a2d24e43aca39392f44e49d5d57d027e6aa924e97119935234c6a43ada30d3b2e4ea7e13aa1aead68a48132628c96c4c48fa1745e839cbd3324285e85e9967283e53f05d665755b404c9ce9f9493543d47798e27e1e6ab8b49751522e4ab9ce604354f534c54c2a4c518e34ceb47531)
(br 169
(k 8 13 0x8a8699911cab68c886dada312728eb5bc3dc69b022debe8738ab9a6312324f71893ac0ba5489d6742da5e9ca1ca1ca6590a1a655cb79aab48b48ceada0d36045a57d2ee5b4f716943c2faa18979775b5931931472fe7590f19d3fd751692e62da2dab98d34c44c49b11d5dc5b4cd0d32627aaaea4866834ca19d6334bb8a18cb99ab7afa0f52e43d4758f72f41fe5e9ca1a650ccd02448d13a32e66b1a62ad219d0878e72f58d3146985e8d9b1e5fc34d7d3ac5cca1ade2ee5bcff5d5390eb0d92fa3542e26d99a2de67a8619a31cb9a160d5b2262d7519119d64c63cabb16be9971755fc6acc99b95dc6fc8f97f0ceafe3028faae2fa878c697563d7334d45)
(k 8 17 0x2cc35573065cb99aa97b065dc32265c0ba97d3c52f4c46695ebd86a8bd1ca32e698cd4fc5f42745e9972fa989913ac33435a4ea6226275b265bc3d45793f19a0dd34c7a8e519abe8eb0cd17b3acff0e55bd9d51c5dd3912f2fa3323357717d19a5bd4717d3ad430cd32217d5246682746a9723641a6549ba33a62ccd5143c4728d319ab4a8e2921a63c42926ab3a1aa5ea6229266a4633a1b25dd8117717319a6757d5245f5751735c45f56d0ccaea246b68b78d29aab8a6233a4fc34cbe8cd51d6947557)))))))))))))))
(vacT 144)))
(vacT 131))
(vacT 130)))⟩

theorem cube0 : ClosedP 4 [(129, false), (130, true), (131, true), (141, true)] (rootF 4) := cubeAll.1
theorem cube1 : ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, true)] (rootF 4) := cubeAll.2

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
