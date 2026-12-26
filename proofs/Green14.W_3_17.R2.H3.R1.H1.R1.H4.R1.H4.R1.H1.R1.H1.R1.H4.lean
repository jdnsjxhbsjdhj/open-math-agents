import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H1.R1.H4`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4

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

/-- Root state for a blue first agreement at pair `k` with `c 128` red. -/
def rootF (k : Nat) : Nat × Nat :=
  (Nat.lor 0 (Nat.shiftLeft 1 128),
    Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)))
lemma right_blue {c : Nat → Bool} {k : Nat} (hk : 0 < k) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) : c 150 = false := by
  have h := hne 0 hk
  simp only [Nat.add_zero, Nat.sub_zero, h0] at h
  cases hr : c 150 <;> simp_all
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
    ClosedP 4 [(129, true), (130, false), (131, true), (162, false), (142, true), (180, true), (157, true)] (rootF 4) ∧
    ClosedP 4 [(129, true), (130, false), (131, true), (162, false), (142, true), (180, true), (157, false), (163, false)] (rootF 4) ∧
    ClosedP 4 [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, true)] (rootF 4) ∧
    ClosedP 4 [(129, true), (130, false), (131, false), (154, true), (120, true)] (rootF 4) ∧
    ClosedP 4 [(129, true), (130, false), (131, false), (154, true), (120, false), (170, false), (175, true)] (rootF 4) ∧
    ClosedP 4 [(129, true), (130, false), (131, false), (154, false), (122, false), (142, true)] (rootF 4) ∧
    ClosedP 4 [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, true)] (rootF 4) :=
  ⟨(pb 1
(pb 2
(vacF 130)
(pb 3
(brp 162
(vacF 162)
(brp 142
(brp 180
(brp 157
(up (br 90
(br 170
(br 140
(k 7 14 0x18633230e678bd0d79612ce2ce579871bc27c9b30ce10379c25dcb09ae3541f2608cd058cbd3346a8c1156b586a85eb62585790b70af2f46a8930d527c67b0e7183e4c10c11bc3049715607c9266097e2d60cf1f2378931ac408d589e8e2b06cc9ad2cea384997e3065fcb394730c790f91aa33ca38ddad62c2bf85faee2ee585672bc3e46a8cf1863661124d926136bbb0e6f89e84993d35435c24cd559cf3)
(br 179
(k 7 12 0x599be32a5843ccc1314654b70851aa1bb1e64298ac387b91b3421836bc3846fb860af1bee199f0b7385bb5746bc16e2a5b92ee3cdbb6547143d4ddb5ec3b121aa14737c61daf624b08c3afebd8d08548c965446d9105bb761c92f5af0f70f7384ccb7e18a3d5950e4b76c3b1231261d7f0b73126b46fd991772f4d50c50c51956e4f905edbf6e4628cabcacc9ad17a1872f4b73056d)
(br 75
(k 7 13 0x1ad0979c22fe6490a2c617e5bb620e7314c107b96e6a826d871ad37cdb95d15735e4bc37cc3afe4983dcd71c637c384d563c30ebf96e35e1ab6b57f1831be67d5d31ea3b121c61aa6f8b08899ce31e648d73142543546b9161794bd630f361ce113d18744c5fd2f17e5bb660c11be898665135fc61d910d531e55cbf0c3b127b82f4d530e62d2f5b438e67d910e31be1da3ccc11aac7828db112a1c689afe18b35e3cdb10f36243cd7f61d7b)
(br 62
(k 8 13 0x61ce10c3b2ac7863d95372306f2b322c633ebf9876b43047b85b8f915d32438cbd214665b90c111305e9aa7b96ebb82bc354f72dc9b06b96e1924295235a18f575ab0a390acc8b19aa1022f42f49b18f354f7385a50739821826e51305b98238a5e9ee182384c18c917a4292f19925e16e0df26d8f57419b51c9b16e6e4f709b25e5e9aab68b08d68f28e3b5ad88d8b4a9e8718df1b11b1664354af63c2dd7f17f39c5fd8744c362bc8bc9aa2ee63d8b0b585eb62c7b5e1b963d613dd7b)
(br 205
(k 8 13 0x1be3242fce72142f2b097f30e3cdb30e719e1be498ab3041a155d991a15fca398f18f61c1bb63cc394726d5d624332bc8b1b62147354d8aba1996842c2aea8ec485758b06f9ee58d892f2c78332c5b1e624bc9636cc1996ed8961ce11950bfb32dc9ad0aeaae35abf8d6b0e4bcc8b8a1ee3328d8c30bf04db8af8aba1c251cbd35461cca86bd47342aeb12b685fccf9da372714bf8708a30bc9c266b6215e3dd890cf3040de668cf2f46ab1e0bcb62c78c7ac25fcc91792fec386657f0df46c5fc63d912bc6081aa6f93638cf751d7b)
(k 8 15 0x18f2bc5fcdf2ae1e61e670b0e0c895e1366faee2ee6dd2f1ad31e6dd7f18f332abb4a2ae17a0f75c5af07b9e6ccad618b6bc1eeae8d695e6dd7730e35abf8ea99937da101c457abad78df2fe665470f71be23c5b835cf307bb5e708709c61c26f8b71bc3847b95720c0f72f45b9ae3546f97e1ad376bb85e97764435ec89e6c3b1ec48c386b5c72f26c58f0df62c2c235ac48ebb62c787b8eeb222c2d6aeed78759875fd7b0bf8df44c30431e2dcc138cf70d6b129783e5891ce5f83dc979362fcd55b46c42f45f97735425ed997f03789f1ae2bdaf106c78d5aee61ce11ad18f316b097f0cd694c50d7b5a31e30e37ec7b5e1462f47bb16d8861c9b2c2bf82dc9b1126aaf60f726c978bf5b5e9))))))
(br 175
(br 178
(k 6 8 0x68cad9af0cca26c58cfa3236213f7144fdb156c2f5b3644bf8c597d0d785fb32be8be966d181eed88c1312d18d72dd3d)
(br 122
(k 7 13 0xad2c658416727a49835b7e2cea395b161095142388ad3dcc30790f731a4a8b6ac612ac38b19f22cecc99e708d58b3b0e31a68c9e851da35b4c597916117d625673dc59d3f35c324eb0be9ad584715670e28c4baab38b39ab2f21865fb5a44c624e299116735ed69eeb6858c8f19962c599670b12fc30cd74f4df)
(br 226
(k 8 17 0x46435a10acc8795b1346ae824c6355337c33ce10d538d1b0574e11c4604d53dd131a32fa6e45758d0cd98d2fed698f11b2fa63cbfb5668de518d61cd998159d791a31cd6955b17909559cadb22356356c68c6a362fa6ac8d95231a68c62baa3465e8315d50c16045e91b6b5610bf98b30e356c0952624c68c68d1b12ae8bd061c6fb465f9616b41be8d86adad2fde5046d8f31a62cd1ace61dc918d0d50d699e59ced1470c6b36679c238d1b0e368c346ae9828983258732617e9fb2218b5e469d8735a3052f070b461ab316d78c498b7943cad79ab6340fac59792ced1aba15a15a6186f9925481a51f5a32f26a8389c25e8ae83555d26c4b86089f12e5e83885d2a4d73dd6d)
(k 8 14 0xad861c68d9944cd68b10d39be55cbf193312c889fa5e5856d17907d59c2f56119918f754366b8b5a0f724c68cc387b98763dad1ad2dcbd4f463c1866482cd8b3b462cf2b1e51c7547958916451cf2beacc85e4930e3179346724ea9eec78d69791893dd472f56d07b9676bc35ab3b4662d5d3540cfb369f86b45b95d2f68d8cc8aeb627ba26bc87b8eaab6c581623125fa7eadb2204bab6c8afe17b6c43dd890d197a608608ccb12bf8b198933235d910bd0b7624cc838c7397a60b169e86b8c68ccb1628e2ae7bb4700863d5d1b9664326d79796b4979aa18212f3559935abf860bda193644fd5b5a5))))
(br 140
(k 8 13 0x1a11c563c9eb1a39abf9790c4b8a1cd66444dc51897558f342b68e68d198a3329e89e93f62c714664d55e4b6b4a0e11aed19790e2af2ccaca0d1986d29650bc99e1672dcc138c08f67c4b9c66a8618d530e79830c7098a5e4eb56c714c69ad0d5655610d50584c163c38d670e358cc393f6545e56554c33238abc93d035dcd5fc2f53d0d75b433261af233da53844f433c36e37982332cf8b3a7e58da30d882c64fcb12f4d5695790cf1aaca9c606aa7a18a589672f24b8ca97f2ce10e15e518d6962b6b362f2332b385b4d54fc5b4af06d304ab37d47)
(br 95
(k 8 16 0x2b635c6a8ab9b301daab90a2ae60b4a3225e5534c471460ab60bcb2aabace1be32aabac262831aab8a0b1e2aeaeac264455d7f06958b664bf8a94f462c26cbe87a8a963cd756c65435cf559c58455d670eb1be2c273aba18635c574be9ce33d5b3142c27396719e0c127ead8cf0fe6b8d52dd8915d30e1bf59d5715b2ae9f8bb855cb18359e62cc9b63c0c7b167b9790892cc63d5d26c931ce0b20792ae4daba768bb8b70ababa768fe6a855cbe9ce3d438a2cebf8f2584609da16e7b99e2fa2ce4082fe4991a204c307f13611a624235610910f23f926126619f20af58410a57479714609da17f31eb0962183063c595758b2f24982c8d617724c7f19b2ee1ac3f9666a9be040ab6574c5061c9f8f7174717141527a9572feb083885f2f411a2dd5d3042dcd535d6d)
(br 160
(k 7 14 0x714ca9fa1ead28b1b120ca9ea7e87098312a6b4255670bd1ae7ab12b095b059c665577958918b0cf1c2abb4a9e8ad8cc8a91a52f4e15e40df356356d7a26226c38af16215d6bcc49eebb8754dcac2195754d50b11aad29890af30e3ddc563c1892c2c79ae18f58daf6b40e11aac7b121ee6ac63d8771430c579633126face1673066b46ab4e2ce3dd894fd6d)
(br 100
(k 8 14 0x33251c65455dd517a9883dc62aae54d611c51950d71be5498ab38ad85495b06f98aaeb165fc55cad8bd0c557455d995e5a5046d95584ad8b0aba2b6c89fa2a616554d791a717936298aba2a6c8819a59c63cf77155d5857b0bd2fe322355d517f1a759d9919939205db0e3ddc50a918f7259559c354b10d518261c2a4f744d5719506b9ee654a917ab08568bcb8638a3aacc9022c60ad5e4ca9ee3ca37eeab32548bd54c654146c68785a131ed1b8a059dc56847960c6941ae2e961714f70f779404bb8ac79ee694ca8b398f60c69d877255d1a131e31ed38578d0a7ec18c3a262c42f59156d6d)
(k 8 14 0x131089aeeb68356bcb5a312c396d56c306ada7e30e9e8575890ed0d595b1fdc55b45e57b3665f45e45e55b2dd671672fe4fd630b39be6bccf95b2c6b085fcb083159559c314bca26d982f2628c12b689b4a2ce2ba585a12fac4870a7a1671995f47916727e438a3226b6aae34a0e6b56bfada12ab084aab62dac88d59992fa32a6444fd6d6246256159c694695790b3b3e6bd89057b1255d6d1ad1b11995e4116ccb46d2afe898cc860b4a2fe6957b06f9a3695894f547)))))))
(br 102
(br 140
(k 8 14 0xd28674d29993bcd532a1b6aa8aa9d618a5544fcab38435c33ce11d63bc654ad020cb117e284ef355790d509b554cab0e1b6384b08a3b4a28e12ab0b2a0e128e2d651cbd38c5b8bf0cf96e75851cc499f2c6c7863c8561cbf9b62d610abc9deaa94e0793e42c25eaaa30e30eaa9b630e2aa7092a0b725451ca11b66a8354228a91e44a85542cdab2548b0bf2bcef1792fe2aed2995161554eb30c5c46d859cc575416430cc5714315a5033ca91ad3559b1991d53155f156a381bc55a8eca81bc911b10b32441bc851e4354578c32242343e46f3041bc7c8cf1b65481ac6f18f5dc67c8561c2ee5384296626cab02246f30cbf554df)
(br 100
(k 7 12 0x2f2cc827ece9da4a82fd5318b56c665795942b6c5861d5b5e4254569aaae84c59d0c356c664ae9aad28ad95d0ef2f66756717b2542547e9b3585950c314e12a768654c7af637c8d061daf31e2bcbfaf64d83ac3ad8f1bebd9521790aeb1ebdac21be429c20ed2545084a94e1be1bccd93616e20c2f49b0952a4508b094ee184195e15ead84a8d515d214bf3bd55)
(k 8 15 0x850df3dc33c5ed77053a8e6f876b3e186979677dc5e44d82049b1526fb0e1895acbd8bcb0e0de14e67aee2c230caf2ce1c2cf853a5e2ee5ec4684d9c228e549bee18385670ed2f22cc6fafe61c8b0a71612ae2c23055516158ced1be1552ba3a84c55d0ed56c31eaa957674c505baba081314ed1be4287b9aad285b84a87998a2dc17aad9d659d5d1612aa538284408ce2dcc30574c530c6c4b1aaa6f8b58df3558903acb771437cc31c55742ba5b85b835936574ed09b37cd507b9aad282dd5b5955f0ca92a31430cad0632ce428d50cf98f554af85fccd8cdb1ed5ab616e3542555d1ab555670b099e1da428c30ad3555705d15a19e428ab9553559922c2aa664850c31162345b98a15d0e4aa85b955694d51e42dc29d7905390a7685397a2b66aa7e2ca5843124aaaa2d616722cb7354f70b08d53cc5e8ad96730caf3bcbf)))
(br 126
(br 140
(k 6 10 0x18aca831461c3159559ce71ae13e5fcdb04f9b66a9860af182314618eb2c42acb08c3ab66d8d75ac0a319eb38ab96212e6d8c2ac2628b5893062962047962c2972a38db354df)
(br 115
(k 8 14 0x3b5852b45c828d670ad9da37d85324324bd0bb17a6d90a1821573056715d0c130cb90c1172ad81a351cc338417ab38db57419e549da0ad986b197218613e57cbdaba60b0a4a8ae8ae95717d2cd672c22ce6156318356c2c6adb221a31c53b4614df0d39857155d59c791611610fea382a44b986ad85b5951da9f95d04fd5d2aeb696127c0811e4ad15728e5485493e6f9b64bcc515b0bd1822ecdb0db58418222dbb19215e30a4bcb30b3176649633b4325870e2b125b425595505670c91726f9aa18a28d65)
(k 8 14 0x19925d9d1422c22858d1872ce0bb36c679620c319e588a15f46b56d04a8b125cd509706bace3843842ac4b9126db3a5e9ea2b63542846745098935454acee2860c27e509b6adb4a12e284b38678df1aa58b2a15e0c198a7596215d1bc16267b0e13f33ea092e30cdb06fb0a2ba0eb2c5852f6c18618a717b2d65045e9ea3543159536d6125e18702bcc530c6bb0a2f55b14e37d9103587d26c538d717f31e69c69d8731431e57453a7e30456caeb0ee48e19470b128ed7863dab1a558da70c15dc3153f1855fc56caeb0ec189f95f2b6c8854ced4bd6d0c6aba3322daaeb2a19e15a28c6b9be2c269d5d063487284c361428437c7690a1b616d614df0df61c584ed0d718f36d9525cc515f0ceb32a086189761cf559cc9)))
(br 96
(br 140
(k 7 11 0x2a66daca1ae55433d651550bda7ab59c616530cdb2f451c12ec39c62ca29d6b13f28e6d82cabf98d36cc3254187554b09ce15527e51cdb5acc50664892f6b58b59e66a827ca39b624c67851ca92c416d51c70555058a8ec28da08acc9aa1262c46742ad990ab12ec29aa428cc91a0d1aaeb28c52b4df)
(br 95
(k 8 16 0x13e6b8951ce1d6488cf31459cb71832ae048ab69f9b6d28488ad10a15a6dada57c2c20932b63989b1222ceb69b66286299e18a39cd70953ac8b0574b719e6294e3545b42155f2ca2fa152306589b624cc50499622bc488588c502e922324ab57c36c2be8d82c214912c48af86acc1912b6aba499366a9be16e0e61d5af33209e95b25c36936574d52ae185152b08a9a6256cae98a55416ead8cf98a18a55d31097554554896941e42346947569c6a80c4ae93115ad38a921434a5755515d354895b4ed)
(k 8 16 0x2d60b75ac2dd5d38c3acc504daf6314ed04daf66f8c38c31da2ba34a7b8d29da5b84295d5b4629aa10a614214538950a13b40d53dd6d574b704bcd530a05b37c852ba2f56d26c2aab69520574eb2f44d88555457459c979da2ba5eb0a2aa5fcaeaca2da51c26d552ba6a86d8eb2557b06f895167574d506b98609b214ed1d62ce6fb0a5955f32430aae93d2c21610cc9da3246f90a2f58557c14676aaa2f61675ed5d25437c51c6fabe3881be10a5eced614aa91ab6844c979da1924a86a95b5c4192cf96727e57d5d0952ba5383246daba5e96e2aa0aa1423a9da1da166a39551be4286955517b2159518d2ae2f65392a548558af96637c2cc1e4ed0469666face27e27eae8df0df27c5756136c554b0a5e0b71bcaf97b25428e55d131554bca7314e7)))
(br 84
(br 170
(k 8 15 0x5396110a648bf01f471324b098618936c7b8e11890d28e25ec2fe6d936d898634a1ce35c77936bc81ee17ec4b62d2ad60cf29d77054cc29ad5e45ed6b6f5610739160bd9b67394e1165f90a5e839c708bf10ac383bc214e13256b03bd7b324c325436c6b86d8dc8de99f58451c6785587597e39cdb2157922c5842fc22c579ce4282fcdb16325e738c96542fc64ad617e18b1ccbd8bd9b627ce719233c0ba6d9d6c394e0bf3cc5e45eccab7ab0986051ace13e21449a266481bc852c21861f44d9926d84285d08b2c6214db39c324738738db1746197e6f98a18a1ce1b45d362064af636ac2694ed)
(br 122
(k 7 13 0x1861eeb58b70bfab661c624b6aae0855b4d2af227e13e625572c2b59b6162538ab9a51a75b4ed06b15f2c2438ab8871572feb09b61572da6d96215360cc31ee6f85384c47094e2485981bcdb29c5f95a1b62beb5ac20e20e25b5570ef0e2a395b16d2ceaf83795f2da36c5f95a06b9eeaf89f1672fcbdac2618186b3b8663c5855b17e7681acbf0bb16e3e90a648a9861cb39860fa3b547324ab)
(br 98
(k 8 16 0x408ed1855e46f851d7f1be1beb398717928e9f8adac60ed0855e5bd2daab8d5963584db038986163214ed2543b52f0ce8a390abc9671475b451d5f0deaf26555b0d3ab6c3a262ce10ab695716d57c5b55b1575f4215610e71d621415a28e54c852bebc9be2262b6585bd3b585026d6d15a2da4287795f56ced15f15a5844f8ef30c2da3c88109b15e429beea837c10a6f95a988ceada15a215670d9baa54cb6ac256d9515b0df1835b4ad851d133b48516b16d37c7146f96d5e471694c902eaf21e612a738de9b6b085389f99f28e6d90a2ae0db215471bd2aeb09be2f232a5e4e708537cad4643246f8b08df1747683986d8399ce4596b0db37c0c65b4733b429c22cdb07390236ced06daa66fb4e4282f2459ce4f85841d6d98ef5e461cc30db37d530bc93106faceb0b2aab8b39613b419e36d7907115a618ed56dbd042af22f29896d08558c1da428c31956255b694bf)
(k 8 12 0x15a08559cad85fac215a2fd6d3b45ec1deb395b2c24a876ada64b2a0c3093504708eb1ce1ce2fcdb2f42b45f8569b67681b67397a17a70819437cafa820de3c95a6480d6af8439de0e65697e16639c3bcbf0bf2b4504ad94267846d9b0ef2fc226a39360f25682da4395a2cd6703d88d8bab3942649da42810aaf98d2f6768332b38f73bc2b61cd5f39c54d7b1d6648649ae1862c21dac795b3243248516708556caf8c6861c8556caf9920ef6ac3258f0f757d61504e125585))))
(k 7 13 0x4d8578bd51cd506fac2b385b8bd08933d771851c212e185625671131b6b69aa2ce36cbd50455436cbd18a354a10254c33845c8a38cf2f438a5844aace628176b695f2f6254ed16e6a85c8d50ad16d2bccf18a8985e84d9722dc584d298a2aa59c56b1230ebd9b673827e75859d611b66f869c3795a2ceb09ce628628ef0ba1de1be8d87918622c798af24c5b4629b62dcd50af1de0db314eb2f4bf)))))))
(vacT 157))
(vacT 180))
(vacT 142)))
(vacT 131)))
(vacT 129)),
(pb 1
(pb 2
(vacF 130)
(pb 3
(brp 162
(vacF 162)
(brp 142
(brp 180
(brp 157
(vacF 157)
(brp 163
(vacF 163)
(up (br 159
(br 90
(br 173
(br 121
(k 7 12 0x5b9da0cb2dcc499a39c2f2b69aa38438454ca096e5b431223cb732ac796b35c0af15d26ce71b12d66b97e126cb85b424d9b3025f8a319a32a5b567624c5056840b12354cd03591a21cbf27a11a15a6689527a2f2bab4218a5e410e6693d7056b18f062b4a4f4ba96d204b11a115d66cc483aae0b626258f0e09793e56b24c2b4c48b1989181196cf8d72fc5ad3d0cb5d432cb12dcd3)
(br 115
(k 7 13 0x16d65435cb397e4f416e05b922c798a5f8c498b4f4ba8e2ace4982dd67068d7557cc799234c628c79a335c7b05d95a57c5f89509535c09124cbf31435d3d06ba7a69b361762ce57cc915f2fc57cd705797e57cc506b8af254439a6c1864818ac0995316c18629952eac892a2da5186a98f4f43126a82155d3126297e15d2fc5193d2dc9b)
(k 8 15 0x8c97e314708d7062d1915a668951192c4e31b13025e4c883551965435cd30d29ae3acbf0eb1c235c5699a3fa34a47cc59f25c57518b1a531635cd34f4b75ac3d4c48c484998964418127ccd1a738a382b5962cf838cea93ec183aad8b1631676a7ad28c88e284996ecf8d75942ce644c484997ee28b389f69d6d0d8991372cf866dad5e424dc75d55f057ced62c60c3065893d2eac58c92c6718334548284fd32c5b96d3b4bf0e10ba9c25b8c199216e694af96d3d4d745c32abc83b469cf52fc34c6ed6d655ad0ca9c235c654e30d362c2dcd382dd956c45e9d60e31d6d3adac88d386b8ae9d638db1069b4eb68d8b2ac18bc8e398b0b73ad192be32a69cc8869d9162d6d5d553)))
(br 169
(k 8 12 0x19b1c25cc5e4c69950ed5d4fd0b99fac88634d306fb22574ca9fac58659952e662d970718eb7143842b4f91b318f62d735d4214568d50d505b8d3214e10d747d73655191991ee60c6cc4bd8b634b286cd8b654bc8b28f71bd60c2acc1b2a0c9594ca8e34bd971bb06495a6c4d30b731430e5adc11876cce10b71922e2d9b2a0e13d4e2b1a1ea654fd645310644c79ab714c1a361a664432cf70bd1f23b45b97edd8c588d8c19963ac7158b2fc71421c5b97edd8b1845b167b87e83c8ad71417ac59aac8b4e0b7354192c59c6026ce37158b1aa658314c91962fceb4bc31e14e0d6df8f5b06d79733ac60d1b065b1e5cc6e4d7b0635dbb0ed9f22f23e4edb721f53badfb3234e31aca864864b22df8ed7558b5d56d)
(br 171
(k 8 12 0x1c237d3d0768df4f58b1d61d63dcc1af217624c7b91b13d60c4645f8384d71fcaf8bca6223e60c354f70ed1aa5f8eb5cc2f46a8c69c21a562d5f4f56b27c6cc6996d1831834f4eb15f2ce3b659d831893825d5732fecd85b5751e70bb136c785dabe9e85dace34a4f4695d52cec1b1673837d1919618362c60ce14c45ac658bf1ceb985d58b5b468c8d834ce71aa3d4684df0cb2be76b160b3384768549beb5a7a8b8b99833362e6b587056b306624b6a7a59cf3)
(k 8 18 0x1751837141eac5ace0f763c695a7167071a5e166d98ea8b71c6d29a30c1b8232cc4b3e69d8b07bb12d5b8a0d72f23aad79d6ba8c88754bf624c18d3a5e1d6baac62ea7140df714b1312c5a36b6818f366c58c79a367da56c4354d8b4e18f62d890eb5d4312c5b3636265c32eba98d68c36276b16b1862c6bcd18e3b165e8cfb82d2ad69e831a6953108ba622eac5b2e31ab98b3af2b18c5867cc497e1796b4eaaea16e7bac6312386d69bf2c670432c32ebaabeeab060e758c382afb16b3adaa08b182dd6368d6508bb1659c3163dd6d189236b3abe5cc798b99671c557c79b3637632a1a567cbf5cc1d42fd9f5fc1c51aebfa327bad616d1aa4d87598a3845b4d3079870a32b9862d195fd6b1190d34c447d7f0798f91da5f8354bf704dfada8b81d6bfa321c2989792ce5b4ab16d1a50e2afeb693659c59c4db1234ce706adc52fc316c4ace5e55f60d5d))))
(br 102
(br 105
(k 8 15 0x538a6a2e54c35cb716b14d2c6539b632aae8534ce9f21c254c2a4509b62a6558a996eba8ab845aa66a86f8f90db2c4c55e42ac8b81c2c594e6d86d8f357418f76d530538ad36d7316532a382cfb3658c1b654c558b75d58b5e51f1892b222ec18c386755365cd188bac65ccbcaca10a38217a479795956b16b16b184ae92a2cad2862c62d5d2f229cdb2d60b59167995662a6216e18362cdf053aea2ca316bab068b83126ab16af9630e117a7944c45c59d19d312c58b8b22ba9a519134a1f2ce8ce847b46e0acab5a7a0af2b436c9b0ad056aca31669ccfaba2f2c3863d79654db15d2ea655530b708736d6b22d5b)
(br 140
(k 8 15 0x7095363c3e4322b99793856b08f870ae65e56b0ef54cb715d0568de26c508ae96b2155b19f332bc847d6b17921457414e8f92aa699d5ccdb1ad1f235a708d69561b6cc85accc98733a6d8c8842b327088b9561b66f8c212a59c47d530b1a2eadb2a1c20ca588664559c21be1b4664db2c4851420b10eb2dc650f95ac37cab0348ca6d952bcaea3ca5e479433a7956b5e5756942ac0a156c9b2f21462ac4fb166d8bf0db3ac384244db2dc0b5ae67586babe5b8ab16b16e70866d4d15b1955cc5cd795ac1bccd9735741735ac652acdb22c1d658cca9b618357436d6b5fc58cae8eb5e40b757455ad629a2feae9b67094e0c5a9a06f62d5d2c66d95f37cc502bec596362456a2e12a384bf8ad16f3bc2acdf5ac2ad67063d8b5ac568ef35a6955b11733ab9835a4aa2e37d950a99e52c4508ad5e4d5)
(k 8 16 0x538df15d1be988ce8ce90a332574ad5e5650bc9672ba428cb92aca85b9aa2ceba8254db13e1da5b85683f9b62ec6b8b745d5b175079a2e3ac6f8ed62412a4d85e55b3ac1a52eab59d62547b91629c3124a9da5b88b8ae95b2dc6f9aa0bd156325792ba12a768254429daca8aeaca35c10a6496537c346ad9aa7e85b8ad97915b22c539d615b15d2acf32a64bc156cb85f27c214b73b46f98a0358bb08d32ced3cc1523dcbc96e1e65e55b5ac5ad2f08518a1daadaa67797e17656c59d751a51aa5d456cce9da45cae8df1170f735437268d753b43b4df4f416e2b55b09b1566283bd5b355792fd5f)))
(br 126
(br 179
(k 7 14 0x196196cf8d719f2acc19b314115618a192c29dac583558b37d5f07f0df92e282478df62c504d717e17a316548ad1962ba648c12b643837cbf58c1562ba438a33243d4caa821be1be3b48718210e4b97ec186f8c6aba0ad37c51992d39b64bc1fc66c16e6a98532a4286b8b768d5b15d12e12e5b85b8bf18a548654872b42f4649466d83545f8bd18a429562ea574c28c50c965412e6a8c91a3314559da1951aa315830ab5bcdf62ce7)
(br 173
(br 115
(k 7 13 0xad17237e628e30c918a172654bf28431e6d96e085324594c297a2a42ca6d95a254284bf17212e2dc579aa31e1a760c5faba6293614212e6a850aea6fca09651bf306505951851522f57916557436c67d5d315e50a30a3284304548609466b8ac96e1aa1162dcd72fc11624cbf315a3)
(br 109
(k 8 13 0xcb17e5685e4972f432a5f95215a64822cbf19225cc50ed18557461462b4a654a10c597a304574c50ad32a17aae88b942648314ae9160792844a8a9192305172fc31462c8b2f2698255950973554126c1aa504830a10a90a128c6f3241466284d9821426488c8c92a410a26ca12b59b0d50694f5504bd1820d56fc429922ba6292e0c108557410a4592e508b58c4a2e548378379425684b8a91820de5696e5f812edf8de2825e8628bd22c10aa094215a284b734de50bd18a2f208b2f54125c62c5b4b70bc97a2f2ab96d32a4586a8b7504bf06b54125cb58c28c55e45059528425cc90285411cc5049b34cb1)
(k 7 11 0xb108b0b1284d30a11c635c1412f4cb1aa1822f42f48b35c698a08c93848754c1792fc8b19550462ced0baa3234c465590b12ea648458a91a635cbf5ac3acc5959058af20e1504931a33b45e462ad6cf85f9aeaf96e05092e5f84585f8b918217e578284c928ccb3b4146649ae1620a3324d738517)))
(br 143
(k 6 13 0x2b208754c26cb295630a3158b37c508e10b13acc91532b22f4709ae1ae384b70970a908532c629da3247581528b97a6b8b72fc1c28b8709562dcd3)
(br 140
(k 7 12 0x1ce2c44a814260cbf2b25cce71622e62e6694ca962614116df95d142bc9b66285cdad0e3254574b998a608254284db6142541635e49b2ba6d98a5e82e4589be0a992e5884b942bc87782f4ef5e56b054ce32c425cdb5ccd5)
(br 182
(k 8 16 0x3145e8b106a956a086f8549872ba6d8c3865de945c3ad412c42a4ed2fc2f43b46a85e8ac9623b437c6b9261be55b2e0a732e54d8b1536ccb1862ae66d97e1aa304629ce16336c65d5307099124c45c49b2e14e1c2cb9b6c59a61172be5f8db0db1ceb1865c7ada736c36d9154dab22c22e648d30316ac92eaf89b0ba93e75b060c5962af92f2ac136ac8c58eb0eb6458309b306559ce15d60cdb12f1b6575730ba9562c43ac26cdf09b36c0fa3f86b16265836ca912e28cd70df314c90c596209b2c4db1722b4314ba95669aa6df82c46b8c538268d4d2be29a31269c5bd4d36c6fd2f16f564564564931592c445d9125e2ad5f62c3ac2c4d30a739c504539b6b188b8659da2eaa08758d58cbb163f8571261aeb797e0c9214ba8d518a5582b4db34d532dc2f4214e70b10c10bd2c4ab354354588b734ce3)
(k 7 13 0x6596e0de9ad39250aea5e82d6459ae3b40c529ca90bc962162628388892f42f462862aa6549161da18d2544daba609b603c98a6d8459626f97e0eb06f14e628629da37cbf2ac5643d470aa608b2b422cbd09530422c629622d629c38458a82574a136c58c5ad5d0b192a3d5532dcd30b9aba12a3158306d89528462c655833145cdbf55c2f4d298558ce7))))))
(br 96
(br 105
(k 7 14 0xe30d73cc0e760c25473ab23dc2b426cf736d850f31ce32436c7b92aca82b422c954c436d5b5942b2718f31ee6aaba30658c254ba86dacab9836cb592a15636ce71c6988ac82f55f32c5ad651752caaba7a8b858895098973254e729c15d2ea399b6162192398cb2144c49eaca0ab2ccd537c08f8ea6d9be1be6a86d9f21f25886d9563ccc5)
(br 140
(k 7 14 0xf72dc49813e48aba45cdb0a12ba738a72540b998536c9557439c14238c738b7244c192aadb2a07d14e36cb71d639c27c3e55f1ce36cad5d42dc2ce42959346738ad813eadbca3322443e8758de8f89b574b19b629c2ba6d8739262c44f9be6281368b8a71963dc10e26d5d22e6d8d7614bd15b0db25c56ce30c2b1609b225891b66f86fad60b138d9f16b5ccd5)
(k 8 14 0x56cb3b124aaba1736940e626c6f0ab16e75aba628508b745cdb08511f1e62156d16d10a23e614d28b690a5485086947347c4298a6d9da0f90b59f2629166b855836ca92b42be2a6b69da4681cc5c4b11526d98a6f836cdf0428e6768b38ab1da3dd5f0f722e37c9b076ada2baad96e6a8a984a8f71aa2ba758429da2bab696e1c65b4354df26c2da428df2a416e718d3ada17e5b46a9753b41366a9be1be16e6a97559d5f324122ad95d1832ae5486cda3185316c18214aeb16b386556758c55d730b2aba0db575a556cc518333659c0d54f437d9d34a4286f86fa7ac6b161da6942dc6290aadabe2be15f7a44f90a15a3b57515d13e6a8c286d9525742146a854ab60d53b46fabec5854b060df32abaac6d38574ad95f7a458cd18f369cc55b4e7)))
(br 84
(br 122
(k 7 13 0x5ac5388b9ae2a62daca845845ada69579045b4ab58568b732e8b9b60ad0853141d4b108759cdb0db3e4df0871a509715acb842ada15a4f9b676850865aea1ae7086555b0ad90a509b60a1196708ef2beb58a98a985f175284db29c56caf846cd71968b96e1d62fcaf8af96e7696732424c2b415a7094e15a6f856c8b07537cc536c5e8c91312a656d6b2be10e7981964c4b1aa65395b2be14e56d6b2dcd3)
(br 98
(k 7 13 0x4f8d719225e2c4534c797e3bc7996b0bf1ce6b85f9a61a553456827d792140b9a3eb5b4a2e64297e0855e4d3157085534e736c8b0caa9a32c2149f25e2e62daa68ca94d62c6556339c10a6daa653859ce70a9b2a10ac296d34a2fe62d4d2c617e6ccc5ace6d9be1b60b18e66d90a32455857c851830852fd5b05f15e58d6739ced)
(br 74
(k 6 10 0x29cb39de1926d8649a635c768698af8d339c65c769b635d850850ad0db2142ce428ed324c6b0a708648eb197282324ed0c2abe4c46d9ce192698d705c8b74c429c7694161456cc938575)
(k 8 17 0x15b0da4f4a08e719d2d629c3ac73a821a639c6d95a5e815a6d86db125f9da1de34c4c4e11da464324674ed5b40db2d65f9d639c39ce10b708b1b65e9a62a657cc91be17e2b6b38779c237c1972fcad36ced6145ac57ced1410c93b436d6b56c56d9569485027ce7324658d311917e136648738c9214db00cadc9b62142dca10b72f25acf734c25c6999639c2da4c48513130a508a0ace649c219217e17e16eb5996282649d612f2ce649c219225c29c5e472464adaa09c2179534ab0a11927584597e6d8459a61c23ac7387b86596b3acbf0e735e6d82c46d8b712621c509c23dc5b4f9116698739563a8758569c20bf282758a09de658b6826cab5043acb697e2ce649b61c236c5b88b1ce3e4d3214bd05682856715b1be56856ada6490a0ad21c614b68ce96d30a8f9b611615a6d8ad96e2b664865d632b657d67214bf3b575))))
(k 8 12 0x768bd0bd15a2ac5c8f31aa4a82f58505d8f316eb685dabe6aace18b0951dac19ce28cc50e30e31e6698df08517f12a534c539c768b9069cc19ceb69aaac805092a70b0a594bd09b2325685d8b73543841c21c22149b614bd08f354d307308539c7583991f18929a1968f84a90ac588f85b90a75a321a75b4ad9890732ca6986fa32232a6936629b604088b39c136c19be19f5944d8508e66d87393e1a736caf8a6aa65acb731460c2a65ac9f16e6582849536c6997a1be1e64784f8f3314694c5ab61422dd790af9be3cd67354bf))))))
(br 158
(br 151
(k 8 12 0xd98bd8e32dc58d871873dc316599d617b6956b0c1059b32ba9673b42c65b8b1859aea768c69c15acd516b05ead6548619c235465c3856b33445d6718f18b59c5bc3842dd8f5ada50e11da5ac5ad6f65c66c584704c73842dccb0ccb16b3b125aaaa0ed57c60caf9861c21993b55f17a6a8584b72f61da634618b30b358430cb757cc1065d6f30658d550b518216a61abe549ce1ab0d596e2a4ed159186b798762c354778ed60c1de63ccd0c73b46d9590ef3556b16d2d6b18618ef1873acb58678b5163354694ba9633346146a8c7304ed57cbf)
(br 141
(k 7 13 0x2d63d4b5066ca92da5a9da1865ac2e45e854ada6d8d52fc7782545acb568c33c0db6ccc5867b2eba9523558f3842f4284b531e31e34633c3166789363cb5384779a61872d45bcbfa2e1a52d58f0e1306698708718e12d418f15e5bcb52dcd31deb5845c2a56b0b596e5a9ea5fab615245c3b4b50c30b560d5b59c02558f384cf0cd99e34a70952a086f97e2dd63)
(br 139
(br 173
(k 8 12 0x1b6668e31aa19a1aac3b1e17a2ea668d50d50d5624f506248b3d4db18919a2bc569da5f8798254d518f0750cf68c63b1271a320971aaaf9893b4c12821892ea548c386aade152afbce187464af8a905e982d59bd63c18610236ca92f5a539c65cc19211973d415e4b8c115ac7835d7569435c595c118f59c35cf56241aa2ca60b82165624d705e982d296760432e695c11ae17a608624f561c6fcc78618d6b12bfaaa17b5557571c3566a9613122cebaada0d52c23c8c49bd1aa3d45858722c2f42dd65304624624c169433cbf85f9ea6957562cb5)
(k 8 15 0x458e70d0b323327a9520e119e32ca95d433d870e10cb2f4d30b78cf0e129cd31422aa595bd0f33323b4bf16561c465753342b4d89993120ed5b4c39aa1c21c2d99a11a1625bd0bb1191c267aea34257c29c738f363c684df0e124c3857d34cb517516a31e0bd625a1165704d30df0e731e678d50d53cd190bd16a39c6d8ed69435476abe60b162be0e3aaa65898b46ba837c5a99639c5d9820cd1823426a8ea9da1be739360609be8c95f32c70b1661c66c24cdf34c39c1526097e17e3166f9a619a709b6c186f58f1a135e2fc6bd8f67461c63cc3aaae082ed191a61525f85f8d316a6f434d7563c354684d30d36f4c3b82c58af9190a134c34da118318b2ed7568d6b))
(k 7 14 0x16a2822d58b19960c37c768e11d64986a835ca91f24840c7384f7182355c102d9ee2fc3ad5f68c9f5ac61c60c0f757cd096a2fc8c8d362da30af86aa322b269b16cc834c6a9a34856b30c0a960c1ea2b4a963cb697e1835bc2c4664d1b066f8b285d4ad3858f34cdb0624bf15a17562cc32a41752a4db2e468c4295512a608909aa1b35bc7583549363cb50b556ce7))))
(br 160
(br 143
(k 8 17 0x32cbd15306db2e1b6b697a2f254ced0bd2d62da7b8eb0bf3b55f0cc9c2624a987099d57c951530850d336cba8c582eb3e38e33ac59b110a2b4baaa6624953842c47b8eb15b36c56d6b2f41a6c18cdaea2ea758f757c2543248516d37a10accaa630eaf8af8955d4ed61435e5e85e88556c3dcba8ed57da52a45d45858318b34c32cc5b2e0d36942fc584c9b5a2c2c1adaad8634cb97555cb6ae617d2ea17530da53845bad6061b1656ce116e37c0af385c55b5670d58ab19619b5d4790d722c2fcd31932c25d4f717562d6d0c906ad616b4f565d530eb0d360c34c32ced0c318f66cb59c22da75aea1c55b4f70e12eab398b57cb5)
(br 141
(br 90
(k 8 14 0x61ac22c2678b7863d7533d8b38427c384cf5cc306618c799ebc84a9da0b771c715ad0b763c1ee6b4b31d50d509338426ced64c3dcb196e09f16e7b8b138daf0ed2ea715795b42bae298f1995e58b18b2ea16e64c71cb32f2d6ac2af81b33857532a4c5131750bc9c2caae61aa16e32a5d46bb1e7086bd750d7354df1c52ea76ada35e65416ec79ae3b46fac2a98c39832be18f2fa31ed2861ccf574a9a2616d695830549ae5e5953842daaf98f1532be679833b55b)
(k 8 17 0xb695b2be0a1614e10c4b0657cbd0d71532c212aad9de2626f8214ad8afb0a898ba94610a55cdb0ea8ccaea19d215534c454ccf9832d663cb7854dd565463ca98c78d3192afaeab0842ab64a9c231e2fc7b8db070ac231eb686756d57d75185694bd0ce86755f58418eafadaba8af842ada04aaeaafac256d853b4a90c5ab61b6b69aa31e1b630c679c265436d5301c2afb5a54855d8f35a31ea99632f46481524a9c2caac20a9071b1e5e8548bd54d755b43855b0b6aeae2863d6d10ad2857cbd0a117ead895354fd))
(br 139
(k 8 15 0x5d40df3f470ace196b9b3602ed633f5672e62f22542ce5e4e15d4d29526d86d87e8de9ea08b3f4b39aa5d8c79c219e1367096a332574df2be1132d4284d50b55d4d3063cbd30eba8ccb2a694a962c2bc1ceb383256733c08b36cd50b165417a6d8d73d4bf3f470444d9716d16d2bd670bf2cedf96a0fd6f43f5671892d459d8b5bc2f41362265b9c65a8355673f435a2d4c913609759cc19aa7380bd62c8b0f532ac38694bb58cfd0cb5b417a2c66a9fa5b9b633a70412a5a8f212a25c44cb522c19e5aac61e5162b38911672d4af3858f1670b50b56b58757c1fa255950c91ae5a8b69a50b516f04b916c78b395ed6b2a70952ad8648d9856aea1524a9853847a8d50ba87a992654e10c916e6a86a86a967324df3f46bcb98ca85eaeac5931175196b38caab61a658c6bcc5aea3425d4b39ad64d6d2d553)
(k 7 14 0x16a2ea1d52ceba9925485a862cb518f56ce70ad0a9254db04f8c7af25a9735ace115b08f1be6182b4a936cd30cc9a506cd995e58d2ba5aabe0619da548b51ea2ba6a85a8548b50ad59cdf1850c295232a5ab2e6785485855d30acb84188f6cd8f3841c219230c6acb197e769523d418f3ddc50d7031cb763c63dd56bcb398b5d4cb96a16a6aada0a916a6658b1750e10e326d870649567b85aac6cd85a8c93ac6155b57d53))))
(br 166
(k 8 14 0x1672f4b985545d4db2f41fab9836cbf54cc52a40b73acbf33418b1b6c397e187155334ef0bc99a17561ca938430e669c664826cdb1c212a6487e82157b17b3f587314e70bf18f1735ec709ce0b72fccd654a705f9e638c59c5b459ccd38cc90489b62be6483125d4db2f4a909b192bd86495a1fa57cb69aa73a2e04a99a708d52b2054854b0e58ceb3143849505b4eb2ce629fa35461c14eaa8ca5e4224d50aa94e4a99a16d4841c24a96d15a548d8854af266aea648324548bd3ac61c60c5bd5318358ceb3346a8a9861d6d3f4b19b65f8554a911a0752a4484550b3952284fd1a5244c515a0378fd255a10a92dce10db1752a4bd39cc3)
(br 95
(k 8 15 0x174568c136c768588ad0ba12659cc116a6f87690a0df554cd0c11ee2d436c5a8b137c7a8618b79be45db334c3b412a609d61da428768b28b290a7599a1d65a82d4ad0b52143ac6f99a0ae99a768284c79633b4db18f0b54bceb0db37cc131430c5e85a98a0b537cc10df334d30668a7186758df0851e6186174655a737cc506495a1be15a6db3a7a8aa96a54b2e05898a6f8614852aa3145a9da16a304368bd1da1be1827690ae2834e6f98a214234ed0ed2d4ad1556756d0618df2a426c67479334ef07696a0ad3b4850ef1b631a614ed2541b64a85a9da37d9505ac28579614ae863c8b186ca9b63bc1e4ed0b137cc508b30e2d42a5950b55ac2a4df3d4fd)
(br 105
(k 7 12 0x335912365646d83f4629625646d8b299a6f85e9de0b56441fadc860b1a2c4db1915648b86dae62b245c9b116b78594cd0cd16a3d4f70cd7142d4594cd05599a6f8f50ab3165ecf73242aa3d430cc537d590aa9be3141813145e922ae819a6288b17929c9b0df62ca907a9521524a85498a0c52b4cd30c3142546faba30cc136d1f)
(k 8 15 0x36c2f45acc52a41c238831458cc70a933ce107938c852d418e58ced1b637c37c6d8a90c79c636cb70ab25d970cf1c637c6d98f5ec3265599933ab69820b71c24284d84d8bba3ebd85b96b33a708c52accd0628ddaf6608e10873340ed305951c25a9422aa30ce286149518a215b10c2986bc8758569862de6b8cf1dec3861b2a0d89c2aa859ce16551704a8f536c2b4e129c09b1b659dbd31459c8537c6342c6c8aca0df46cd88c69b11c59711b085714d8b662ca5557b0c890238c4a85eccba3659c204f712aca87baba5682a4569951ab574f72c6b696a1c16c44a85e4df21417ac3b3a09b6c417b6bc5e8a761c7bb3aaa815a70aca38aaa96a668bd8a904d9da37c850c29dab68ae8a96542343acbd0bd2dd650979d64a85e96d0952dcb5304c9))))))))))
(vacT 180))
(vacT 142)))
(vacT 131)))
(vacT 129)),
(pb 1
(pb 2
(vacF 130)
(pb 3
(brp 162
(vacF 162)
(brp 142
(brp 180
(vacF 180)
(brp 144
(up (br 115
(br 161
(br 90
(br 93
(k 6 11 0x55c13aaab1e0d75f43598933c33d630bc99558c32ab185b8d52f2b9ac21955cd554bc5ccc48d98c966c17c50868d8f2eabeac62ea68d9318b356c0824c871a366c35aae2dd5f0d70c558c2f23c89793a2e6b1bc26256f)
(k 8 14 0x15ebe98731e0960baaeebe857a8e2eec796f5542bc8518f2fab0b962da28eaa8b08d88af1b1655555dc2bddb05e58f32aaa8648b09a2bea2608f050b2a57b1e31ed792f58c7b5ec30e2fa24c608b72eab6abe2be2eebd98752431457c6457524c1be7149361c34c60860ae6be86ad2f2ee57cb719b51d6106a8fa5ec6985f56f2be2dea38b7aee6085dcb72de5782f47d177244204af17710a3cc930d15f5871ab15f44cd998b0cf5dc17a3eb0e30e3444a8892bd75554ab17d0b79872fa9eac65c427ac389d16eaf85f4c39fa2aeba836ad5aeaaf85e8c56256d16d3561ab069926dab1ec38b798762c5b437c97b0e51d9b0c4b0e1aabd96e2ea5b4c384e98706b5b5ab16eaf83e4c395f34c518d75f56106495e19566cba8aa15e66c1923eaeaa38e78649be32a5d5570df64c34d7b0b6af6578af98f15eb1838d9b0e36ac358f315619249b0eda85ecba85790a648649ae1925e82dca1354975549b))
(br 111
(k 7 12 0xc3857d810b31552bd6f0b90399d65387595e15249b0e3226d82a9ab18f36c9f1551572da59ddb1935643ac4d8539b666cb3b0ebd98a15e2cc5c8608b92b22ccab04b9472e45bc215552bc2e49126cd5028e559aa36cb918234426c5388532575)
(br 104
(k 8 18 0x324b397d17d1d4194c883d8eb324950c90bdb7213a5842756d644652f45b45cc62d7d0c3ac25597b3222e6a48649915d49565417b5b465322d28468c381b6d3ae630e399bd654bdac257c55da50552da245910b9b2a1d6468c8ada69589032abdace4e82dd8715ed2a9a2dabc84e8d291aac98a1591911ec584585912b2558c92bc0ab15ea6b224e9aa0af19b61c5f58b1871872bd770b095e13ac89775d4ab1630b793abe9930beb62ba8b997d61ceb0c12de2fa4e8b795217a5185bc9d05528d8f36c2ee518c10ab2745645b8bbb1e4885b86099e5bc730db58c64c5bd7d3ac1ec1ec6119e12c5586547515938c63d7d1ac6fc4e89528caf5ed55)
(br 83
(k 7 11 0xbd8eb2543a88513a060b2a5d426c5d5955ec27cbdb0e4a8c38c798b5542de5d81ed8f18f12ab7af60fe27cdb6549d3243f44297206948936cc885c9922f667aea17b32461cdb07b33c33d79554bd0b6af655c5b5632f22ae535a50c5981584b697b1615bc58cb68c08c7adeb09575cd950cf0cf5ec3324e91a2de0eb58d7716363c5bd992ae0a6b1eb9af6caaaa2ee0b9174db13e1564d85586093e36d8b08f15e7587584f9362ad7b61cc5)
(k 8 16 0x32417a2a4579923545c8c526c6646a8d319e17d2c2699721a6244c12ac5545085598a3326b85bd552f4eb0d59a628e6789d10a0b919eac8d5850b2a33d553142842bc699572bed29910b31a510a61caf55432a628b3274694aa8932ecd55e426c51858d5504b90aba9761362ec9d09309d1ac5d95e0acaf657c58c2bc9b63c5ed990cf55c66c55b0eaa8d084d8bb63cac85eca309b2bed584f8a32ecc907b15e67aea14627a55451b1e6d97a1611612ae4ab2a5c84985545785790a4b9762ea554ab3041422ec4b8b685d936b185d89b24457c4889761d9102e5630fe57cbb1662ac63c4bd631ab57c9b1746042ad872bc5cc156acb0e30eaf95727c31ec89730ca9636446fd735b4bc9711c558434ab98cf5642bcc78cf5557b31430425cb90438af8fe27cbb0bb0d6579920f626c678de12e2ecdb35517)))))
(br 151
(k 8 15 0x6293a64438a3155f61c5bc15931464b165ed875b4324654b70c88c332a628bd1a2b68b6b0eb185fc679ab336c38af8d0adab785e85096d16e648d505bb2256427442ada62ac6aa83257b15e13a18ac896f30c62c2a4d1186ba83245e86198a2f668b22b1818aac9a1192c59830ab0c930d7b61d670a714230c32a61829cdb1862ed630db16ed586195917b2dcaf0b70a736c2ac4598615657b0e6285387b0c314e6d8bb32411636c9d0c516e578bb3542dc62830c9528c22c629521852345ecc92aa18559d91274d15cc2bec38648c316a3456f0a70b3b0e6484a9a219257c5f4d130e26cb50afb0e2d4d55ec2d4346bd9873246d85559b1b60c12d4694af13abd9a211615e6557b1b632a5d9aab9a9229a5e46045f57b30c655751670ca98534a688d55ed4917b58c30a60cc5191604302d5ae6062b12b9ade32aba8b55842d4c18694c88b53156f55547)
(br 163
(br 185
(k 8 13 0x5f457c57d611612d45ed5506657b366aa8c8ac2b78b7b461922c2629de61816ad282acb096aaa9855bcc886d95555c6d4d28664e7b62aaaf62aa2f6378c8ac22aa6fcb55d4d11632de1b6ab8b18c48fd0c33bd6f2ae3556116113e1aac8aea0c359d7b1611492acb50458ef1996956f0428b56c42746098f6e4ccaf6aab2a13e0b515e30c2d4d117a314c8b36458688c31722f4584aa96a2aa584c52ac322689d61493545a8d8868aea35430c578eb73d555ed79)
(br 170
(k 8 15 0x574326ae8d8ade628cd9a60baaf216aaeb36af834434cb518abc86f4db6542facaade1a531426d971bd3bc5845d4685ab26c6d9a6aeb06069b222bc6ad8534431e68b32332645750c8a9a5d4c30d30dc93a2d4d118a354609dd31e6659506293a0fa26cb50bd0b22ea2742744a95e0af644bd5dc2d4ba89d28c6140f6ddaee379a20d12d41a66a9662ee6286a8c526cdf0379b92745a89b09516aba8c997a61b620d565466c65cdd8e7afe39ec285baeaed810a6493a2d4609461365eb6236232aeeb9232a1bd6545dcc16c473d857055d09d0698e226c4297a1a630a132de93a2bcc50991932f46282f4996f5b10619021462d4a10cf2a44e8d15d42dc2dd992ea0d6578379a61a60fa4e8af26cd55e57b)
(k 8 14 0x1d46145c8c92743ac3acc10358c930c59c59d855757b0bd9865c92a1672c655cae97b254ba9a22f659c156cd8e08baacebd89b5749e9612d46c46a8b38274d10de98662af61aac08b3aeaa683acde98131418f58cc5274428b19aa30ac98c4ade2c66543bcd15d466c5d4cd9365aac2c882f2604ab199322b78584ab5d45e4574575792d461936cd80be5a99166c1d6b0aea1a61a65a9990b52f23ad7526d831491d61869eac62ea2c69eb561aa2fad18535a359cbf8689a361468d3d0b534a5d5795ed5f)))
(k 7 12 0x36c34c4e8b518935457cbd62c62c2aa6d8d516a4d8b9186182beaf62be58c2ed9b0d516a4d8db5245ecc386db165cd4d0c7af62f624d5f0b526c5ed7d17d0bd983554b297a354db09d18219532457c61cdf1a630cb50b335437caf96f3057b52513))))
(br 170
(br 161
(br 105
(br 189
(k 7 13 0x31e1772dc2dd472bc0b763c8f0ab1aa2d65b95e7a82f49909514723c5596a1565784885a94261cf50ab29ccf05bb1e22e0993d4b514e678c7ad67c8689b605a89b176c791e0b53543544d99a29caf09933cf309928e324b5832a6aaee33c27468a8e558669e67782acb504d96a314c908b8718ab1bc9b3543364685988d11e5599e1561524d8a736cdf)
(k 8 16 0x1e60b53cd9f17d15b5dccf16b0b72bc32a5ac8f3cc45ccf63c2645aabe1b62dc116509aa1aa648c1064b221e6644d125445c6897a1473d42f271b6a31e79824c9b1772acdf2d60871f22a6478e30e32bcbd0ab37c38cd509b3241427a8df33c33c579e6cd96aba83346a8c93bc6891716a16633c264b51792f4f505d9de2f2679e609b66cdf0bc91e18a678df36d570cd0ef0df1de559920459de38c5dcdf2ac37d173545e8578628cd2ac2ac778649c6284d50af1565eb220a937cdb0689ea2bc6d8579c65b84c8cd0cd2dc2bcd51827982b26a92218a7a8458628a112a1bcab048aee5399a2bc54c2ad771e6398354a10953242445798ac88718db2f4cf055aee1566786faa61263e42acf557c24d8f0df5ac1923e471b6a33c558498cf46c31c33c639262ac5ac55aee5859f66c1166789b0ab2bcf32d587))
(br 85
(br 183
(k 7 17 0x116324cf829ccd5cc67c5ed730438af18228cbd2e62fa2bcc93ac67cb70f331cd119e354068a8e64ae633c57cd50cf28cef1791120f3224d10688e3af25ad996442d6cc87598b3457b36c0d15cc5b8af1821a2638cd3ccb5029466b221a2bd86896a2cc6f0cd192518a70c71921611f4b5224df)
(br 195
(k 8 13 0x4c82da4d96a6f86acdf18e6a837c9b36c344f31ac1826f8c516d324244628b69927787786fb323ccd50df1366d92633e2f6122d7863b3277862ada3e46d835845b3e1ea479be678584639ea3acbd0c909b2d466822c579aa334609220913542144599a1365ab320a35dc4f85b8bb91a1024da5e16e16e57b3e5e826cbd10a16a648bb982b69c609b38c2d4c918a17338ccd1a231c38ccf0b51362d6668688c10b53257737c37ceb0d119e778638c13cca7)
(k 8 12 0xc88db99f62c6457719f0d1322bb8cfae60cf4bcbbb16d8837d9b0649be19e38cb564c1deaf8f367c1a297b160c937c32228cdf2d45e8d51af2da2f4d15ddbf19f1996acb9897b2633ec5af21af6f431ca3877abec897703565eb96c8b3e6dd6b0e315937c798538d106f99e8b99f0af182b586f88d8af3bc7059f65413a37c37d1b15ec8877b260c975c5797d654cfb7ebb85dc2dd9f38c18a354af3bc67cdb053b3e758345c71d606699253aee3725dc38c8567cdf51d7b)))
(br 90
(k 8 17 0x18763ca98bca8e14267851cbd27c1166794a30e33c990a309b2c23e96e6b845c598a993e175324930a73e51b0c903a9aa258be86b14735493157192192ba90e12619aa993e2ea304f926c30424cc90b33556b02bc48b362941bc9346ccf37c51cc78a9b1619ebb8b595e13e2dc336bb8d5b2e67c67c970bbaf6c789798f5cd170a999226c5e8cf9772ddb114718b15e0bd2849b63d79173336b5aea0b71ae26d752eec985b82ed7307f1362ea22cb309b31c354af66d2f11b0911ec63c6f33c33ecdad6b185e95325e182498ba8478de24c4c8eaac26782d99217a4bc304930a732423ccf2345dc5c427d7746cbd96e18e0d606b2646f2f44bcd509325e27cc91532365b89726c23c5bad6c39c612f1735bcb30979662de2ec7f11e0932ec9714e0fa31e4b88b2dcd10a1136578598599aa608da8dab0e0a567c2ab366786a8498b71aaad8689766386a99a15730e67833d8767c2b6c395763c56d6f35cf3)
(k 8 15 0x25431c63c951822ec4f89745c18b29c9b16e18e14e63ccd27c3344a88533d871875ac18e0b65da5e33c14ec399a25d63067b0e5d5930c3831e53b0e6699e0c398f29ccd17625c9f5ec28c4d8548d591b29460af611b5bca708d93635eb7860adac98326a398f5ecb695f2d6cc8c586d98228e66d7b55c28c136bbbaa09f26d9309f3542de5acc9b323aa215912fa5286d89f14626c5785389b2a426ca5335870a517d29c518851521b12949b5d4df1730ad93e5bd7709f57c5f52f1750b75bc5343e87193ecf86656f0af93ebaa8e16127d735ac2fa2d6baa5e2eab78beabe61c274af3441364f96f1531b613ecf89761cba9be75863ccd0bb1752a431cbe94a2742dcaf3445ecdf0dfb22684d88bdb566646acbdadeb5838c4996e13e578b594e0732a4cf61cef))))
(br 163
(br 105
(br 174
(k 7 12 0x1975d4c299315b33654d790c31aa2bc356d0aeac18d89c15ec5e4c18c18e3b36ba8c2ad638ebd8de14e1aa598d71cf16b37ccf8d8af61aa5d4af38c5ecf70cd18a14e0e6559921aa579debb8cd97517564c1ded0b060e0b7ac195b33654d791c70df64c3bc6db2e63d7b0ef15e2a66f8578df2ac7c8bd5dc60cc98e08c15ed9526c54cb58bbb56356c1816a6f8ef73d9331e1ab37c77b2a67d61)
(k 8 12 0x6446f860ca99be5a8df87a8df6aca99a22ee15eb9868ab654db10b52a616a6a8bd064d5b2d4cf5e46ac3044e8b517af2ad611e33c5e55f0af63c32439e619a27786f8ba97308f56cc319d15b6c42d44aaea57838eb9b620953245aaea32aceb722c85cc7b8df30cad8de0e332a5acaf0e316a67829ccf1566faee1aa2ac6f837cd545c09e54cdf1de648bc97a1be274c30df36c9b5ec2d432ccd96b2f6af8f716b1775ecdf15b2f6c785ec56cbd99a618549a22f2654c51771426a9de17756c20d7b33d57))
(br 85
(br 189
(k 8 18 0x344669d63dc344539b616e7185486493a354ef0e30c33ac6f86a8c53bc1707b8af09d0792bcef3542ccdf8ef1aa6f8579c619a344654ba9927583d464aea3346282eb8a17515e5289d16a1d6628e26743226886893a1d66282bcdf3354d6e43ac674345913bc14ed899e34a3246a9bebb8b213a1de2845b8689862f4608c516f2be669d60fe6a8cb19e16e1aa779ee1961a52a4d11aa3bcdf05196e3ac2545a95e1debb9c63782f4af1de04c9de5782bcef5dc5741f4b716a7b85b97738cd51b60779923d46a906334a99be062b4a38c508ef3241bccd1be7590a1822bc2dc1bc5fcaf38c7a83dd6f30cd50bc9aa30cef19a0bd324574cd3ac29cdb0991222fa354294b52ea648db196192354c306b112244539821a5564cd37c9b)
(k 7 12 0x2bc29c6496e3225e55f3ac5acaf9ee16e3dcdb1c737c1793557305782c96127573344b59de0fe1822d4df0c93ac1921ee60ad619338cb52be1c66896e2be37c9b0758cf57ca9061828ccb2f268ae610a5dc64ad677aea2ee5bc6ad7f0c916119334a705770e093a382d0848b4ac19aa7781e5830eb694c5060d9f37c778eb57d5d))
(br 90
(k 8 13 0xc317513656d5f15731464caf9732dcf511b1735ac5eccb0cb16e4d8678b757c32cd73dc08f30c5189366c4b8c115705dd9b5d4b5952cb864cc526c26c4c86087b07b5d4c90c918a19a4189727c1772cc478af1bc4199e1791d4c986b3542a6cd89732661af6236326658cf8d15ec20c9b2eaaf9be3621cc1be3d8991922f42a637afe4d85fc6f11a4f8af07315e678c98bcab65ac5fccb9932d6ba819ebbb862bc15ee1936bd82bd7532a64d732dce3)
(k 8 13 0x3222beba84a9a55ec3146657b6542be5984f8b35ec664af96e2bc57ca997b152baad634a5d42bcc51b15ec5d55f5740a757466d6f31412e3049b0a510a6284d84b98a5784d8cd1a2314a90a50a91366694ebd83151b0a52364d99905293660854aeaaf9be0509aabd8419be1aa35d5f3dc12eba8c10cf0cf29c1ee4197312e4f8df5ece3061ae615e0f6ed84e98660c5cca70428c3295995ec3dc2dc668cc9d630d7b15eb58b58f70c332a2f65393aab86bc654c314e4e85b9ee33657aba17713a2546fc6595268817b6adb15dd6b0d510a5acdf0af1612755d5d4ef))))
(br 158
(k 7 12 0x718ef05eaea1972beba8e32d4b785b8d55ed171a6ad82fcdb16b17b2fa5ad5f30c33c6da362d608f34cf5061af6342b59be33c7996a05f9e6698658c596617b2d49b17e6f86987a9aaafa2eab8294b58db2fc2d56f0d70d70b19aa35d1b2fcb718719e15226ccb9be1561566f8db07196a5bafe1b32ac2d46ab2ab785bb1ebd88b8c30284c33d4d50ba9ea5a8eb1b318b2fc559beaf833c45c9b39e0db26cdf61caf98f34d53)
(br 164
(k 8 16 0x30cdf04faa636c678b72b664af614a30e428ab96a0df55cc15b42f6619a61ae2d65eca98cf37c5e4a99853555f0bd99e186c195b09f16e1de56cb397f79455c778b731d6b05a9a61aa6182acd53440c3294b58c9afa5a86189b2ac2dac999e0a519a64c9b1a22fcc937c3045fc61cb589b2ac5b8b5354649ee10a13e09b5fccc9566a8b70b733461c6499e18e33cd13bd5f02fd970b196e5a85baf66a8cb8d32f62f65a8d5060adab79be2fe6d85a8af8af97e34cd53d55346c61c2c6688c395b2ae5a9e63542fcad9b60b52aeb69be0cb2fc2d4a999b0c95acdf0df34461c6f9aeaf866d5715f2d654cdf34c30ead9c68b8bc96b0c18d52d6d287babe5582beb59d636cc90e30eb1562bc3249d3443ac7198214e668af85596e6a83bcc926c1c636cc90b71de6a8cd2843546d831d6b13666cef1d65fb0e026d6d38d872d52f)
(k 6 12 0x16d324d88779aaba8694d8ae61dec584eb4260c57d912c668862b2a2e664416d2ace31d65b858ceb31417ad8875b22af830c354ab0ab33c53b1677b0e1a13cc32a61cb29862ca689d63556f)))))
(br 175
(br 100
(k 8 15 0xd118b61c61d7b16130e2f62dac38b6986c59d63dc34a34a46d7d37c5b8b303eafe508da8d52cab385f51b034c992ba302b59aa50821cb589b46cb31993025746d58759cef17b09d344304c2ad661ceb15735d4906296d3ac61c14a6b96737cb28284a53ad4954c294c295d2ea3142cec2ac20614a1524b09ee2cc302c29752bab39aa0ba96737cae99656cd70694cd0c534cc32ea3325d4584d334459cba9be30a186b3aba77858d4d0bfb4a35ec2a9230ab08bf8df5d4ae9d6a38558c096d3142cec68da85296b2b461cabac25657d03045c9565a8609362156d0b796b172c69813545b4c537c53468862b0e16a2fab796b06a936c08c6981534df19913e60475ab22d610a29416a4d982314df5b5a511b11b0d9b56b6ace02e56d2ad675ac4d8b58559a21a2a99d6ba83026282e58d3541a65258769499052b4a354d10255d33220ab2956d345750ab05c9566a89f09f31416d2ad675d4df3bd43)
(br 105
(br 161
(k 7 12 0x116399be2dac898a09b24cc896b3542f41722c4d537d7502a6589362ea6a8c399e2da30ebe98128e558c0ad66f96a1792fa398679be1beb585f425c8d2dc4c8932ea2acd102d62f8a124ca397a063b02498498f60a124c68d7d2eccf01ed9f17618eb5b0258c36a8db0e5b8499471875f4604b717d0592dcb5aea5596a7a8c3834a4cb0e6286f8c6855b4abc96b35461c31ec399e15a2e575644ef)
(k 8 16 0x1be8d815a8d96a17b2f28d9ea618b58598a146c499aa0b523c5996e1aa8b85ec8b89306197632cbdafa2ea5f4c4ad6aba7a05aaf27a8df0d74f5530ba89530c162d28bcb2215d26ca10c1aba5cc66c5b8cd942bc85e4ae942bd8a493d2f2b59ee6a8584bd986628f907b9361623145b89e96a6585d57956cd717d16a1892d42c65aafad18be9492c21f2132584ba96e5aaf204796aa497b322604c295917b0b7525792ea2fa55c61575584c30ab2922925b85bac2689ea0d760c60c6ad7d32616ac0ac22ea3068daf22925e56b0d5186bd86ccbd96635d3d37d47))
(br 90
(k 8 17 0x30e1365d46941b57556d472a63120b726d8716f51c2a68b8c197d1b151d5b5d53d05b8678b761c73c6389733e3dab617a3565b9361ab2dcbb50cd708d8658bc9261362fe5096ed28b5a7a27aa99aa2d635c142c49791ae3025e4b70bc989354cb5245f40b9355795d5610c485baf26a86a8c359d5d1671061425b8d733d473dc19eb7961312594bc8d4aba2ca382be96b17d59d871671875f4b5ada2d618762cbd8baad69e86089e865b162dab598629227ab59aa89aae2ce0d70d1986e096717b33d493225fd7d1a95d4575791750d5baa2ea68b065ad6116b2de1ae59d751675ed3d51c4f45c4605491675d4a531ea985987c8439aa4d8a991b27c6780e6c399e26c5d49e9aa498294499365b58b0c0862b56304ba93eb58112328f22ea8d8beb0e17d4f5990498a533d6d16d304ab50cdf)
(k 7 12 0x18734462c17a8b8f705e96d56d8735c264274baa2e7a8ef1d618b30c14aa9a2e16d62d6b37d3d0234b59ea214b1066986528c68790916946f9aa04f8cf46c142bcaa66a9ee19a33c5ccad96b35446cd13bc19a3452f3ac26cad95735d49))))
(br 105
(br 190
(br 161
(k 8 14 0xc79170f333a1e628e77ac26896b1be1927e8ad5d41e631e19eb1868aea634c3ac22f6ab8b58f35249565419e22e4d83259719e2ee498bb956302a3ac23022c4b0ad66f8b6837d1716d27a34e66d8b33c2bcb758433d5b08f15eb59c618719f58c8f18f2925b42e56133c584af3ccb50ad96a2ee58d9f0d163c37cf90df0af2dd6b08f09d2642ec63cb70971613bcb9344568df8b0b3e15ec79572d4f30152b085d23c6f9722b4db0990bb95b2e258c66c255812f6106ab847b0eb093231e18b61d612b655c56c55a8e3c8ad8cd9a728eb09723125096a06f55c18f1e4b55b4ad33cf5)
(k 8 15 0x18f061a7a186c0837c5ecef5256b0adaf6ac80b51eae0a7ad199130a5ccbcac62e6ba865cb50d73d430c6f9970c7b2ecaaea19ac48ca861aea778c4ac6b0828430c5b9ae5a87192a3bc5d43bc33c956145aab615e2ea2548f0df2d4598599deb083e47b8c19be5aaf2aea8e16b18b4f45f9ea33c6d8b58db16b0a10df63cdb4f5130f92920e0b165f9e633d1708f08f1867a85ecf50f556ccf16b2925e466c6dac25ecdf0cd1732e44d8b12ee324ef51d57))
(k 7 14 0x1e636cbf1de2c25d47c9632f61962ac5a85aaea5ece30c305dd492c2b58ad9615e456411662ac261b02186ab8bc9615d4ef1630af5ed8f51c2f235cbf54c51c61d771e60c0ad62c6bb9876bcaf077b2a1deb582acef61def057aee0ab2f677a8ee783d42f6559deacb7e2b25ac1873bcab1bf1c63bd6b5dd9f05d9e61e6578718f31deba96363d43))
(k 8 16 0xba8629b61fa6a8c39ee2da718bf92f0a70c098d3f4c29426d86d95335c1526b86d8d54bcf716f3ac1673446156b4bcab9dea4859d7b199564564b1b0a0c51eea68ef6043f4d2afa11a2f638c6b8eb2dc34a614d188536cfd1b11855acca9dea483dcb71d63f4654ef5d43ac5bcc50c31d616a6b9fa09d35459d7509d314ef58547018a5d52f2de654a736c16d2d5750a72de6d95632a5d42366556130e5a866ad60a929cdb27c0e65a96b1825b8af0ca9c62eab597635c54c2bccf9750e361cc7ad61475d4c78a394d1915d4a997d5bcd13ac19965431a4faea61d6b0ca99a30eb594e14e4bc2c2a382bd61654c39771755acab0a92dcd13bd43))))))
(vacT 144)))
(vacT 142)))
(vacT 131)))
(vacT 129)),
(pb 1
(pb 2
(vacF 130)
(pb 3
(vacF 131)
(brp 154
(brp 120
(up (br 158
(br 181
(br 133
(k 6 10 0x67ae6c98638d50b333c65861d732fc2fc6346a99631c32ce55fd591972e61aabfaaa1ca17e678609a618616d33e5cd872fc17e61aea6a86a8bab3e55c8f0678fa2ea3c2d2a7e55c55cc332d5b)
(br 145
(k 8 14 0x1c90c12ca5bdbd067afa2fa6156f6c432ab896d67c0c15f587694196b78274c317a7787e99e35c6ec59877b527441965e8599823945aa621fa3b5956c435d9f5d45fc186698ba98e33d5b0b716d33cb985b4cf68c618baab631abf9960e50b53a4b69862f42f42f4c331cfb0c105fd8d3a4ba8c130cd70599f635c3eda90ad8b31f6d4aea6aabe18d1ae678e90b519d16a679821d232c34a6047d16a60835ce918216e659321d25085a93a61832c539fa33c6b96216a2f62d4c139467430c16f13e748cf65c29c5bafe658fb634c08bf8ceb4a6097a0fb196c286ed9d0459633a4cb0c3b3a59823cc30b115628cef1667d813e72b76186b18508b72743bcb335d8d17f1de0fa3bc23c658b330d9d0c693a0d62cd872c66b84793f1de7db7a0dfb767782ccef68c6757f1855cd8135559)
(k 7 10 0x17a34c2f46a4c396d17a748d356c0cb37a74aea1de1f457da91876f41f45d5bd061abe61da956cc09666a82c44e9962aa2eaaf8e92f4eb0bf0c3aaa778ba86ab0e1aaaaab613e091354b2b962fa57cb10fd0d556d9f62ccf)))
(br 171
(k 8 15 0xbd9fa5899e0c0875aea588718cb17333cc13f50b01f58d2da5d4cf0b30bf11e2cccf1826a8678cb1ae3a435c3f4cf0ad9ce16638c6595b33c2b63ace719e27cd75d4550599ae11a2c462c4ab266789f0d72dc604684d89810c099eb9858aea3e874ab25b50b3042ea7393aca96a05499619c2b65fce958cbd1a62fa56ccd95f15b3a45b9ca1834c42ca5f4cd885afe7284ed972d58130433c594c1ab66846089d8304b364c30583336c09aa1d22c67e8d307595b1af33c9896aba86b8cb0cb33619e27d733f4c10ad8cb2d43f4c1275950b98b99812da65a8e17e2fe33c60996af89b13166cc186a8cf195304b6a76196758c1ab6d19860728e329d7b0c162c304bf0c126c126719d61865b55b0cf32ced)
(br 121
(k 6 12 0xc317334e196bf865b4635e5fc11ab19ae1955ccac99e5bd4928e5941f4acaaa5a8aa85ccb19661592cd5519e2c651ccb186d19aa16a354ed)
(br 126
(br 172
(k 7 10 0x2c4cb1da1d27396a35c3a46b85fccb2c4c319530e2d424458b4e674cf0cb085ac6216b98c98b1afe61b2a19e5fc18674b265a86782163e99eceb0e306769821da2be2d4b30619de2165f872cb98ef26456c57cc1b3a61966c38d71732c630ead93f3ecd5)
(k 8 15 0xb51820ab18e2dce31ae32c618c097533c1dac28c332630e62ccf05a9ce59a92b180c335d652441ae5a85a9a30cb1aebf98630e316d199e1960ed32d8b17e35c2ead19872cc15416661a467d9aad486a9eaaf80ccb7ac39aa2d56505eda934ab299d16564cc898665448ccd83e8ce9a930da31bd2c65fcd8993186ca8fb026d6331c618bf196354608a13b5710d098e30642c738cf61c31c6b835ce71f431c4088596e32c31cb165435c6bc7d33c32c6781d4408a1654cd9ce9896a0d216a4c85a94216a4e85a86913a284d51870695c43a46c4d1b5ecd9a16f448c2d59b0d716627450abe142d08284e935e3222de5fd9b5c4a3b7a3e93110b1231963a8d78e92165a89d6540b312ed49aa2be6b99560cc30e70cb66c66435ed48f66a8658cf6540a130cd560ced5d55b))
(br 116
(br 186
(k 8 15 0x2165a80fed49620cb2dc0c211e2bc996a4362bf87b1f433660db105789ad0a625b46c4b130c19531c7539cb556c48c116cd830d9b68c7d9871b10c3684c38618b56a43aad4adac1ab630ea39aa09f066d6d2625ab463a20cb66c6bccf97f48c362d7b0651da9065b3660d6d30c07d6c41f5a13558756cbd00b72d5a330e6a87d8c70fb32cbd03acc38aa5a81f6638cb48cbd05aab618e2d44f85a97a13e2847d13291861cb52243462a9666a986d481966197a1f62d4d55b55f)
(k 8 13 0x5799630e728af96318e2b68597a28e1962bcb51551a330eac96339432c2c4e511a08f26e4f84798e2bcbd57cc31710deae22bd632be6346f55519917b3ec6f58717b6355902dc5a8c757cfb1d561d6d35417e166394d71822f5871bd05ed23564c1b1a36231d632b616317b57c2fad8ab6589ca30431aaf96330e2bed28b89552bed897a618ad8919871951a961d711955544c45ecb1ab2c28216c3ab2b6b7a30e08d5f4a4b2ad284c442c9132aad848abe32ab89556c430c5ed592e65bcb695510b1592be61ac64c58d2d57f))
(br 106
(k 8 14 0xadb7a1f4196c29220bf1962cd5f634c085b42ccc08c0ada3e9ce12332caa96e2b2244bf12326e2b22b21962cdd335ec6abe37a2bec6aaa58cc368c2462cc0b5634d74ec2fd0b5642d55528e0919ae5a86b8b52cd5f0b51bd48416adeb62ad8b18675592aa9d9470b317b48d5f05aaaa85812e48ab26f55b30d8706097e32cad9da18f2cc659731ae35216a30cb307687d4dc9b17e5cc30cd70d48c70c70b51f4c308f1ae31d6d48c43c3487d10f5b4b33ec246d197306ad2330d7f32d5f2921233ed650c198708913a5896a31c2cc25cc3196bd876861c7930d210d70a13523626a4284bf6bc6b98617e306509da2be7d8d20f61832d42c52122cc98a11a130e3b42f40cc99121284c30358e230c28c890cf2c4b56a47d0fb18615f33ed49a12d43ecc71835ed6d56d75)
(k 6 12 0x43c858cf17ab1885923085b6272ab6056ce56a4b6986af8654cf03eabe5cc57d7f2de2fe362afab62da57d4730c4c5650ca8bfab6c59731954fd0b2d428c2daaf84fab65e86196d2d42422d55b284ed)))))))
(br 173
(br 118
(br 95
(k 7 14 0xbf86a8a345c45d6b27639c32c5fc93025ccb5dcc185fd5928a5b45fd5f354b7013ab6aae514d513e8b93b0b69aa4e427ccb54c2e6624d539c9b05142f57527c5b9963f41832da5ecba93e1a4bd0cf3053916b55ceb19904eb3a31575322624b88cd8abb22a28a2b0a0cb55c315395b4c3)
(k 8 17 0x33cfd16e15e6a86282dcd519e30cd2b3213664864b0e34a5785b52316b2465cccf32c3549d0638629866a82e662b76694cf0fb06199e0fabf8af48ccb0cb1f664aea186325831c65180bba722724aae66784d9a6097254508d31462bc28c5d4a133c0972dc4f85baa6639366a83f4ba92e16e4d9968fab216e15e718ab99e03364789726cbd34c67a72062aea578a12460af2d40f6c298a284cf15328e1f6c497315357cb70c51471750914e4c52bc9f0224af2d450825c50aea27c4d8ba891614c530c5c4ce8af96b5b433d8906a55f26c71aea5e99619e0972846789b30c26cc70508b9b3a33a62ab2624274628955d456424425c9b1a6a2b0a5b84b832d750c35c45d4b8936d48678c365c6a58909b18a322a28ba95928a65ae62b21a63066286999626d45614af35521))
(br 126
(br 186
(br 97
(k 7 12 0x328e9028c8f1de6a94214728cd716603493a2c45eb0a6586a8cc9420f6598cb0a995f484d708f05ab52295216bc2c5571dc2de57cb315f15e658cf08b14232cef0d4a426bae61171ce48c7f1231ae32c48cc39af3545fce723c1853a4c70aba46738a99ae32d6f065a46304ef26c28a6a8a91422c435cbe86a96e284a513a2a60ca5296a2f422e19145d9b25c5a89d55cbf)
(k 8 13 0x38ccf0cf09b42ccb09b19e6481f4cb35426c166678fa7385285299e5f8af9ae1aa2a61928597e17e7582cceb2dc5643e9ce1de2f40ca264a52fccf0a399e54c748ac99219e54c54cb72d42dd8335d8707d0cb42c0b131c648fa2fce70f88fa674cf6540b997e748ef1666487498e07d32c31cb31453bc42c5297e6a88582cd730a52fc51d8547c61cc88cab52c584c9950face99e15729425451893354d75ac16231c0b308b12e4ab0a0ca5f96e528d7354649f61d21ce1f4b30b30bd26c1ce3e8b109b2bce931c26c5782bcb328c26c4a85797f2cc2245091e638254fb1665b9aa0e732473425c0c6b99572845ccb7294d4945354bf05f8b12cc5cc7d0bf23ccf02dc7b2d40d25b8565731ec499821af2d4cf0a315f19e2cc2cc5f912d49453540a351c66d73354355912ca528408a39aa5ccc935d17))
(br 172
(br 206
(k 7 14 0x1770eae684d8fa5cc52b321ae26d830c391726c61cb995e136529953a4075664a50a51b461c2649721460c9d2fcc90578a508d0a314a38b9a1ce294648fa0fa4e86792a1c64cb320fa61c61d953a461d833045ac618c2a665cc26c6657332632666461b0a3d85fb061860ee5ccb30a52fd870fb0cf16e6186194a2d6578998fb06d30c5b8a50678b24c97e489aa16619e15e6a8e72fc2fcc30bf32c2e69986a8c361c8b93638cbd)
(k 8 15 0xd7262cc9a961c2d591047ccf1aec3b0a0c948c2dc9193b354fb2660428fa64b2a1ae17e35cc90bf33cb9a2e13b2467d8c30c8b7a665170ccb7a654186355990d56f5cd0c3615875fc1774cc5cc619f67341aa2f5cd0bf33d876642542e67d833c7d30cb10c718635c679321aa4e8a51873066b4b564419e588b56542d46184899e19632a678e32c430c598c396a4cc3065b9f66a899867b0e5eb0a9c8618cb1e51a9254754b99172cac896622e60caf8639d2c2865a623ed930bf05f9927482bcc316e0e930d8532c2dc644c28c296e7d9aa15f0cc966b982448b2fd1f33c17e645bd0bf69430d950c91aad48678cc9aa30d8535d6b))
(br 184
(k 7 12 0x3060d57347184fd9507d6f5910cf18e32c8b9ea1eacf84fd9f306c29622c630c6446451732a9f816a85a7ecf86a4c8a2eab97e3a217b69407d6759955cb185e99d16abeb5219d3546796b3d43bc6b8cf1c651dbd30a90826448db167438c619a969455cce8fa1924fc5f8e36f45cc718deb3aca817a9fb9251c30d95614e9)
(k 8 14 0x618c912a748b50690619aa48832cb53a46647494ac286185f4d72dc6a87a992c18294b51ad1ad61cd51861ae19b1ad61db13558305b96a294e96254905f8b59bd16b4fd8335454814a5785794664afa39a0e92fad8b0a22e2fab59956a445d912c54507ab0e09b1663bcd511735d830c1b0a22e614c3b220ab99e8b8658b35acf52c429416a794c2b82c49b11851eacc8264d522e2a43549167409135464b0ec8a421aa29431214ac2b7a6740c91aad8b3a624f53224c85b822c9308b2dcd51ae1a933a4899eb58f298509114ace8245d137ac39863ec2d434a6ba7e0911eac38458b73129f9a93542c54519155d172fd65))))
(br 94
(br 116
(k 8 15 0x62827d172d63eaae2942d48b8c309fb521ce30c65b2e328315312fc27e8b9c6deaea09b2f6d48cc8bdb525f8e35640ab936be9a303eafa7d8bead6d4ae23320da2d53104dafe17eb5866cbf1c66657d2b209b5fc26cbfafad0b7a37ab8898b12aa8d48af1754c4ac8a505d5b117561cbe8d4ae230eac98618e9985282fed4aae35261aea5651726c186ba8619892fa9888bab25f88b95908b2944c87d15e3ece3674314d28bd987362d4866cc51470c23124c8c3b62ba971159555bd2fa22e52b0a0d52fc4d858c57a2e5ac9998e13661858cc704f89b324eb19929426cc30a4116dc84e4ab98630eba8aba2e4d8fa1b92fc2ea55c9b68458c30c6385797e32d9709b19631dbb624684182dc85fb42baae627e17e57b5213917ee4b0a5a816ed196a4cc57d1738d6d)
(br 156
(k 8 14 0x61cb296b6a4c4861c99ab22b258b0a2b21650f533d8716b5fc61d774855516b30a242c3aea36230e1a61eab5b1230d2135230e5ac314c35d461c1d6b58c35d47a8912fc01f5bd5ad99342909895545d58516b0c31ce33c6843697ec3861d7534223ecc84d986bb839d992ea38d7f19f23ec2ab2e68908484f533c17e9085dcbf564c3266ce8162c393638c61c6597e061c8b33e5f8b133c698cb5ac3ac7389b1c63e857c9b0a33bc598678d518723cbf0bf32cc30c2ab267c718bf4cd6d)
(k 8 13 0xb32ea14232854cc31b15ac2c4fb032ad6ac8ba97e0f55bc1863eaea624bfa426586192135219633e5faaa5c4c1861587187675590ac9861463e81f4ac96a2b2484c322e4d8bd89b5b416a30d8722e0fa7dae630e3ec8b8c30af13230d592fd751592da0fad48658659462b26187795e32830d590d2ab24897135237ab69752fc674554de98333ecc98930a19f64d652da7aad66a81eacead60bf60d170b117e1a53d4d4a42b881aa2caceb3290aaa1821631a6678679c690afa0e31a6908c15b41735ad310194cb1f428c4d86517e61b52182744155a91894c4b51731892d45cc4d8bf30d6d09b1317345f82fcd55b41362da5f9aad4833cc138d175d557)))
(br 182
(br 106
(br 186
(k 7 14 0x2d435c6458706b8a30b12cd731732fcfb1915ac2d48b2944d86786b86b9bb644c496228a55cbf45c17e2c4b50b519616aea94605896a6b85a97ecf82fd1755c9d19f0d60d7224a31172fcc30c719f6f42cc508b999f64d9109d6b4645c919f22e5ad9919f22c18e3ec61b3eac85a8cb18e18645c9b1933921a3775a15cce90c8b7624633ecda162f6c3845c7393ab98919171f661cb328c7d)
(k 8 13 0xa317e8bb22cc899842a2e2d467c7d9331865cc30d1764ce9042827e8b96a4cdbd036b7a4cd873a5890cb1ab2c66b8598d716ec38608c393a5184598708b1b467cc393a5f835cb50b99d25b84e8b72c458cc709d28c57cbf1593062942dcbf2ccfb0b50fa1bb326cf85989d61d5919f216518cf836b0e5f98633e33e1ad2cc5bb0eac97731257d334e464c39acfb0e60c2fc705836246a4e4b0a1621d22c45f96ac885cd591bb05cddd3823eb2230a7b55917e4289999f0612fc1de1f4a30b767c588bf6449d6640c370ca32660c113a2dc45a72cf8cfa7e19f66d93061b22396c19590c32fc27c5a8b711628c5f8c367c67d3361dbd1a95156b))
(k 8 18 0x1620c35d45cc14522cc9048d751f4cf16eb59330908b1146ba986658ab93322e2ae22c42c61859a2e1de73b263264d8b75cc326b9aea0da0ef1365784d84daea588fad48324cb0cb1de26cc318e13673b2e19314a369756144cc6f4a2ad65d4bf3a42ea679330ba99e3e98208d23c6b8a30bb8fa274cb17e1968586196e0da28c32c32c8b1732c45fad665428cb58fa678ac866c5891e6183e9d22fce74e4c506b93a242b180bf1743523e962678b71863257532c33ec3828cc916b175750c355cc104848f18757c518cb15e2fcc30c115e2dce3058b0e1a92c40cb42cb164461d212242dc2c4cb19728d7307d38c182b582eb0e5f99e11e15e1666794613635e57c8f1c6588ca9872fce74e4186648649ae0d72c4619ce27e4f82fcc3192528618c10b1a2e1968588b9c658835c8919618e6e49b1c6648fa0cb42c26c7196e1c635ce717412e30ccb0b19124e4d70225bd64cab99238c8d3a4b5))
(br 190
(k 7 16 0x19233c2c44e9863e85898a2de4845f88589d5d460ad616a3944849d0e51a6275830b51953157503142d4955d426cb16545f98216219e30c4e96b5d42752117e65aae1b1322aa94506189139c648b10c3162a298a1952c45794513609f09b2bcc905793638ce70458c126cc32d47d06186085ccc4a92579312d49b30a38c8d07d0618fa1b426cb532442ce32942aa11a62846ae6025d5713e5eca294a0a527cb526c578fa2fcc306198a5b8b1394e9)
(k 8 17 0x16b0c30cf1866584a9212dc18633d3928cab81f5710999856f49c9d5564e917326645cc131428c748c129432c30459a722161226246a44dae21592957330ce9394146485450a324261c484c8ad63325ad5759412251848a42c489086092155d710d487d5c4122a4b0a7484884c8a2ad62d699874986c284857f26c1ab5156b5cd5935439c2d4c30c32720cb6a430a65ab25aaea1ea2424e4699930911ea2fd9917f6455502c47d11718733e3e9462d422e3ea42d48c2ba216aa4aea1a95d4aa84c9eac48bd9770c2a72c38d18d35d45ed33564d50b70bf1571951029c8a5314c31820e54e4609ce15932cc90cc85cd6b0698b715eb595322e7aa422420da2456b2fd550ccae226645c61a4222e22eb897eab8c19575241de5cc5ccd31992fd6b56426418651b3e15330d211a330ebd8b5866d6b6a5575d4d56749d))))))
(br 155
(br 126
(k 8 15 0x91b5212326c38d7b1d6d186481811423e96a638bf39c71839cb535d955d5570e68d76445f97301ac509aa5f85a9aec38c2864b2a1c63e9daa9829cc91ce1d64ec6149b35c354bf0c138c17338d0b0c130a08139cc72d429cc965404f9e64d93b35c1de33a4d8b99ae2fcc914e758614d716e2165f89d90b2ccd561c1826a8c917e33a719da1772c660cbf9921832ccbf81369198ec28136c1aee58cb73546b9f6ac81e66b96a1ce60817e598d7564312b19592be7d9aa0e92ea2b2194a32d4c90f32165382c67989f35c648b761c2fc638c90bf304355593b549)
(br 121
(k 6 11 0x30d7516f2a62b261d73186ce8564276ac93a5982cc9f30cd506a985564ba8354abac60faa984d89d5645bc4eaaa2aa5658563422c7b9532ae4696a1552e2564ba9a631ced)
(k 8 20 0x2742742fd9d05f93a629860c92742fce52d4604bd0c304d99530c5eb3a6089d81864d8bf6543ad59304ed0634619ee60c17e3dd8d58d4907da9230d650c6b9a30cc085e98d6f4ce84d8619934ec2dd0b61c17ac28c398d0b764c186c6ac633ac09367dab216e1f62f45647d2d442d8707bb1a1ee5e986aa8246c3831d233ed590bd986a982fc614fb03526ed231823eb3a1f630dcd30a3149b1875cd590bf186a997a12321630a5aab23022eed48c284cb3aac8bda92c38635493ec9d5d40bf186a9aea17ea49550638c305a9f6ba8ba97e4b85d49b27660ab276848c4ec565236745ec30d9315948d8d68c304ed55cd503146a4e530d57072b2a1923546a4ab986ba815e3e99211a6185cc244a530c589ca3554963442c1753ec859862eac39aa0988c765c618ba97f6a47d1752aee696a0c330e6a8c3842d875cc7191aceab213b0c33ad5719d54c4ec5cceb0e33ed592f438c61cbf554e9)))
(br 152
(br 116
(k 8 15 0x21ccb13e292638a50c930c58d7d035c58cc9186a4845aa6c691a0d72dc35ce70ab91a6181aebf8ee64426c5384d9963e89f9c631a3726f4e08fa4482256b2ae469921961ae738bab682ae5cc635592341f4b530ce50bfaaa1865142d45d0659e615e648e7065ae6618fab685d5730c36145b4bf5ac54ca48b5ab255c8d31432c564e715730cfd073b0e2da1ce48c718c35d439cb5866cc4aea8b84d89f17e61ae6ab87185ad575cd471871735b55304fae62e67d8b3063afe55ca9936061afeb1885ad655cbf16332c55ce3554bd)
(br 126
(k 8 16 0x60d632fd492d618616ad18678c30bf1a31ae4a96aab8ab8645572e62fccf5ad7514954c19e2fd971c66145d573032853ae66784fd852fe32a6157332c32c9b17338c2ea644cf071614bf2d430c33d6b35c33c39c61cc885fae66796a4a82fc718c397a17755d7333c30cd72642e635cb52740ca679850ce99e614bd1ae52867471d6b47c71866d8568c32c6bafe18733c43ccd9ae38d9705ad571dae4835d870ab5ac76b320e31f4ceb2a0c3654b5aea6157330559)
(k 8 12 0xd75cd9917eac8b98c2b7a16a5f43b49d2fd5530628eba828e5a8bd58c185554a3155192174554ed17a5fad63dc5cc3b43b4bf2ea0bf2aa5ab1a18d332aa97f2f4b9ad6ac9961d633ab58b986992ac184e94616b2f41a68b8c32740853949b3b47597e17a19e38c61af617ac58c5830cc493a2f5735ad750174b519716d38c2d6b6ae65eaea0e30564e345c9b2f4b5b3a0b9aaa5f8ce9a5564ed3045b419e5a85f97a18a2f45f986ba82cc628bd30c2eab6861b465a833d735ad590b6959644ed32d570a30a719609b1428f8cb2fe60ab213a3b41825cced0c15b55915713a2b24a97d5d40c12eab999e16d17d5d56b35ca3314f3)))
(br 143
(br 118
(k 8 16 0x32433cd50c9ad65dccb06756d66553306065ada2759155c302c28bf95751432c11267aaeb6867aa6908488a4b2a60495060585065b0aa28b5adaaf862ae619306aba26c4d4821ccb1a61966ab02c2860adaa3832c16a354876159b19ea4ac63425dc2be439962e616a659d6ab85cccf54c1e6cd84babe18525d531d616eab821c5baae57cc126d7517b17f19b32d632a65ac6142be608ab92e6580d6c2ad6678ca18e3ac7704a8bb98a6a8699822ae54c55816d775accf0a718a75ae617557c3cc6155f30416e34cc118532d5304f9961965baee19675936ac85d49cac6554674554b9a7228abaabe2e6065ab2608ca99eaa833d593ac9fad612e12e7e87e9820c1624cb54c196b58af82be6097318325cb75dc2e6bbaa64d8648cf0cf304eb55cbf)
(br 125
(k 7 11 0x14ab9abe564e927e51c32c74ad62aa17f524aa96e2ee2cc2cc529b56140c764c9f05d56d514aa96eb9abe08917e2cd551550bf2aa2b25b94ac2ad62da2da60cb589115f04a98eb196d16d274a56141a52dd752fe5b4b5aeea382ad594fcd5)
(br 181
(br 170
(k 7 10 0x2fc3542cd931823ac1bd6658d33c7d0c11bd19230432ede8bf2943569c8c12d4cf0b9ab20cb166deb222d45f9aab683dc5dcf51775cc5f8658bf16ac29aa1e6758674d53049d0d50c11aa24265b2e3dc1aaacb0a1d633d7304f99e32c6a8eb2fcbd)
(k 8 15 0x33c1822fd712ea182678c885b9ca305930e55dd5727eb985d56554c17a0bd73435267b3abbae6ac83558d0bf0d53bcfd13a17e5e835c6a9fab9866d590cc9aa17e67877b1a19e65b22392635731bd17a19e778d3ae6baaa657c3545e8e9033cd71967e86ec6a5731967e9aa1ae4eaea17733d7d51d8506b828d91042ae6ac8c3a425d4cf01b57329ce909c99e5f98a17e14722ceb1212b25d4b98458cb2fccf2f46a8cd987060b260d533d7727e27ea9ae60b9b22ee859b520cb644a3b7a3224fdb92247d1872a630ea395f06796e3cc748c999231c57cc998239664c2ccc7355730abae654ca390f14761d970c38baae657ccf1d62e61aa2c58535c66cc2996328645cb19b1a954d9f1575ccaf8c89751756f5472240b733c42ccb564ab833cc154c24c35973354bf2d56d))
(k 8 13 0x5f86596e33d5f139554554244b6996a3832cb715517566cb98659aa798aa9590cb29c5fa16326678be96d51d630c699e1632da678679823947b0892be66cbb8bf32c2e62f4c1079aeab687993a75aae2da3241594e47491a2ae33d750ba9360b1305731d20854e47491ab698a0b134c234cf3941964e4c51ca3249d033c3046799219ebbae6ab9470cf2b262cc2ac67e8658658fd1573a4c906b9923f5531561ca1773a4c92dc30a658659d617554c54ccdac61556b45d5530eb27ecdae66b9e603cd735d58d1731124681535cd753cc51d391631af2eebaaaeb68ac8b1b0a7e99e5ab2a15517b61475abe1aa34c5197f2ac58d0b14717b1fa5656333c2c6ac95514729c58cc53cc32415f5ecb191e28c42d9333c74835d630cf554a39e617e51c58caa95f26c5650b0b32acd52d587))))
(br 170
(br 116
(k 7 13 0xbf96b0c342ca51a118d1bd285770b30d09666a8eb2d41d65a85a90a648c10b317e1662fc6d0b535c2dce31c93226494a07d88b2149b182294484c88da17f2d6e6b7a2d4c55b41944d8664b89925f85dcc138c618b197d2d61635dcb7b4231a5285fdbd5c4c48d21823425dc5a8eb1822949b17702858d2ae58cb5684bf11738d6d1771732c6bf96b564744b8825d7b5645fca5614bd)
(br 121
(k 6 11 0x1964e83e84e96b2e690861c9d564b30b3196b68648909aa2c60a56157d31a242b69ae31a2744856d32c564b6ae65a82d6ce9730bfb26b6ab2628ed)
(br 156
(k 8 16 0x678bb81f56d30ab59aa15e5a8ed0e719635c9d0b198a0913545a819634aee3d49710b35a5985dcd51ca5286a9824e8274693b433eb58ca98a1873541866a93a3b57702849d5dcb196a3ac5dcc15b425c2da4599e5e97e1772be5985dcd50c9ad635aaf8c68c55dcb3274be8409775b40c31364e8af96b2ccd52942743e8bb8cf5b4b50698f52cc2ee57cb59660f562c62c9133c528c59733acbf0cf38cbd48465c5a8628eb0b52e6678c98c52945ad7719330432ec99772e66aada0a51aac28294bf196bb865d9316b5dc1a6b5b0a33ab99661aa6093a037a67996b5b2e39a34ad08c3993675731bd332276d0afe17b4ccd19c60e358ca985f97f2e6b5b0a5e8b98eb0a71c62fccf1731c6bb9daac834c6597a0c58cb2fcbd33c2c60bf2f56b33c5ac61aee2eeb68b694a6a8368a3304f7)
(k 8 15 0x1ad13b2cc5b4c11635dc6345fb221974ec634768bd58d59052b0a5dcf71330c6b0a26652857d8731a45c685332cc9d33a2b23d4bb97a90833253ae63bc6b84e8ed0c10bd614b9ab20f52f421ecb99e615211ee6583d448865d593acbd0e516a3b5770ed1bd5b43b5590c9274c12fc1992b2ce8ac94a1861225f8484c31de59b1a4e8ed087ada24476821eac97a5b4cb06d0f72b23e9ae3bcb999e2b22b2de98210f65c634b69de0ef62ccb9660b3485731593ed9318d1660c35b47b9890cf564cb1595cc1865f9f637a5b4908c58b32e6c69debb9aab5833a4e8b50cb1c61a658ccf2f42e25e9993552104c864b3a4e8d506ab32b682fcd53323958d0d519676b2230557))))
(br 126
(k 7 15 0xc29ae15f3ec614d73541ae12a598d7aee181254c109533d630951d618b6bd7755c35d535d414a312c28bab5e1f6bb8d798760d630ba97758d73061ac6b7860d7f316af8c58998a11ae5b8cb54c0d526d7718130475aae5f85d4b9aa660ca308bae6192355870c396632c778e36742be58c69d73614d70a53ed5906b8cb2d41864d8564cb42cc10a5065634be85cd632a6ba8cb9731f42e62dcc3aee64d59324e9)
(br 171
(k 8 15 0x1ca2ee99871a2e0e566cd489d2ea6ec2f65d49f2decb8bb97e6185a8658bf3540fa58c8b9aa338d30b118605ba16528b13a41ae3e9592d4e50599aa30c3acd717e32c9d04e9173541a332d2313a1ae1964e8e366c6a4caae65aaeac686a8c108b8c308531471b322e6314d318215f58cb53a45f8748999821964ccd516aac8bb8528dc9893365aa460cb8cf8cf2d52372cbb85ab5eca8d792345d755b4216c180fa619ca2d4e910b1862d439c658f30b9982648cf17b09f48cc31f575060583305330719820b526ce917e8bafa2f63ac60d8b03486aaee4d8c59d65f826cc138c27c66d7f32ced)
(br 121
(k 6 12 0x59435c5bcd516f18706bb2a624c396ab1afe17558c54cd55cd8d0bd96348c35c599aa2c61232d4634bd966bfb0e06a8faba9590b53a5730564b35cc5cce91593065d4d72945cc5bcbf9875645fca33156d2fa196564ed)
(k 8 19 0x5393a30c31ab19530cf174b50b18b996d33cb50cf186a98fa33e22e61d6d33a30a48c7d9870b7ac6b9b1a6a833ccb3b41f47289d1da2b230aaf8afb060b52c65bd81187564ce8afb4a5d49d01f6c2abe4edad33e1f622e30a7dac6c19750d6abeb996f1af18357d771831f6b281853ed6348c3ecc2abeacb1a0e6b1a6a457c7dac628d831870b51ae32d5f3dc30227460d63614bb97e1863ec3ed5f09d8fa3ed9956458d755b457cac9da6aafe0a561cac8afade54c3166bc186919855fc5fac60d7166b1ade0ba9de919872e6a984887d1ca1855fc3e96aafb1a30e16348cc3b2e37a11abfb0a1632bec9ae61825f9750b1b7a0e357c7b8af1bb17372563634246b197330ec4832664bc2ba96a0850afafec6a46246ba83ec578ef5cc3ecc39cd0c6a466647d26c57cb364c5fc5fccc91a624bab0a6aada5f4e9)))))))))))
(vacT 120))
(vacT 154))))
(vacT 129)),
(pb 1
(pb 2
(vacF 130)
(pb 3
(vacF 131)
(brp 154
(brp 120
(vacF 120)
(brp 170
(vacF 170)
(brp 175
(up (br 101
(br 158
(br 174
(k 7 11 0x33633a75868cfb091332b98b9aae0e527ed187d9d644c6ad735ad8d1131a11a15d4b5ae634248da363c122356e297b6846a4ce8d49d2b886ab322f6d885a8d88eb5c4694354b51d6d4ad60cd93e355a1332abb161660793959d316122394cc9aa1c26b86658b3b57f)
(br 186
(k 8 15 0x1620b94345983d9d248cd50224792e656c43c2f523674e51ae24616614a7e85aa4214a72b4616a609d205e93e2a45289d12ed18b53ac0f22a5a32fe709862e62da2fccf0e92c455c2a5231567086b8e92d456c5f828e74ab65a9130e55ccd50d5ae62d4d185f8b51916accd99356cc35ac16a11e43c3e9a9674e50618d5a4617b294bf5fc3364847e8e8af65280fa6182a9aa2c4b51cad4ab60bf0d52d4a55cc63456da9242b69d212e394638d313a2a4e145c2e43a5211ca0a15b4c117f0e92e43a56d2d4ed0529ca0b50f25284c85a94a2a4e530c2d42d4a52c42d42c46192110a7485a95235c30c2d4a5394bd0adb521d25285a8d0856b523c9ca0fa2b6d493a1d2b69aa04f95a30c5eb520aa5a9da0fe09f1fca92f61ca758728eb1e41624585cca51422b4af0652ec1aca93f40f23523283c9420f6c89fa07927ceb07d2a49d384fb)
(k 8 17 0xbd9735645bc68cc31a35ec112bd9f6186b5ac22f613e5e8b098674b4a0d096abdafe17d6845a8b98b0b46316cc97f64d570b52fe2d655d7d2ca17b44c5eda30c15acad859afe0ad3558b585b107d8b897d45c5cc48d7f30ce9117186ab8d187db22152b88618bfab25a833d230d1a4661afab5b1a72814a21cd5162050b226345fd9348c5fd0f0e51d25f986d1834ab0874b1a1ca3a57148c634b50c11d2385855ac2b65f8246ceb32634d285bd232b6478ad97e1aa5a9ca0c130c326614c69865a8305a530a664c6962748c59852fe7085bcc696a6ba2e0b10b12bc5b89f14216215e6194a748d70c5ac617330d8d061ab6bd9ca1a55cc5ad8d11716e2b657af6709f633a332c29911a9172b88a13b4fd05ad8b091a2e7a9aa35c758b59f62da66c2149f16e2c26145082a97a2fa2fab697b193362c296a618c9961354e918f34216ab88b6b322dac89853b521)))
(br 173
(br 144
(k 8 18 0x5b96b16130c4f9920c32f4bf0d2b5202b599645395b45ad452e22f630cc9ab219b1a93227342b56d1e43ec629924f8568b696a2da60825d451125645f96d32432244942618332bc99117eb68cd8e6b26d4aa6ba830d6b1455fc37e66c6293e2da61aeac29da11630c648ac84e4ad5b42d430c4f95aba8ac96d2fc2ea61b0a7699e2fe0bf664644d35d41a6a2b0a5c4d51ae0bd5e4b89450fd0bd5b5750c50b71af64d6d5cc314192c9ada3f45b4bd2e217a2d5796a464c325ad2dab08768769863f5850b514a2f4a2afa748768272768bd6652316e64cbe8bc8ed2fcf5)
(br 116
(k 8 16 0x674be84ccc90c93b4324c330411a72b4a0b91915b45e816eb08c91c6b684397230caca1a5f5753625a83259d19d392c88645591915e5991916144fc27e5f858ac25cd1724630a61b4a117362bdafa162284619230b10b130c768bd2d430454d73153224c90a3b0a5cca508f2a630cbf5d4fd076b4a1da5fd9d3265ec6b57910d33a34a5e4ed644186bd85a8bfb5ac9ac210a64cc8ada1862f6768bd05b8872d461a1abaa720ed5ecbb97f2da16a17e7eaea0a116a5d4ed0c33f5850fd5f545)
(k 8 16 0x1fa3ec698a296a2da9c8332a293f2de28abd9fa1775b4bca7228abf827ecc9fa1ea2f2d297b4e43ec76917186a2b225f84e8709fa2f43f4d513948c5e4a10a511e30c5b96a34c2d4e30e50bc9d6678274e530c2d47596d2f4694d511738c4e43045aada0f23044e972332a284e9867697e16e3ac5f8e11453b4c90a996a0cf2d4c11f609911e5a8bf30c2f4c909f1392da6197718533264464a8a768d30ccb5251428464ada6a848c2b4a51921852bca10ad2464b9fa1da428649a90fb5149193a34c3b456a72708695770a29fa3b59107f2662245a8d68b527416ad29793b425c4e8b53f42d4cc97ad482b5455f4e50609927190eba819d5dd990bf5fc28a664fb1992fd910675995dcbc97f32469cbf8c35ec3ac768c964c694b53f417a7581e4fd384324ed5d43f4c107e9612f2d685aaea11ace9ca0384cea4633a5faee17e3b57f66430c2dc4f9f63225faf616a38d934e559)))
(br 137
(k 8 17 0x193584694b1af20b5ada5a87585ab26b084cd610eb326b5982c08b89811855f4b986156b5e46057f4845fd5d021eceb26584b6864d7330cc116b2cc6782e66ab962fe64ddb071982cd96d6840cf3546c4c32d430276a422667d871a1ec285a8b69923361f6b99931933249f3ad750e52ba30a5a87595d0cf1d65756d0e319e1c635e5f83c81e4cf2d5730ecae6649d6bc8734635792d45e5b11b12f661b0aba8bd8c09755e56154cac86a5931750c58cf1f6728e91dac987d821cc92d45751109f3b43ed932d675ae61da44474833c47c5a92e76aeac283a41eeb59753543a4ed6143547a85a9d23b593076ced186ba87bad6678324b51da75adaa28bc8c68e90c130c7d8a29dac9831a74b26d881c68b8c351472b3a22e3ec604e558549)
(br 143
(k 8 15 0x17d55cc58759775b41da0ed2d5752d6b685b4ed0fb2da2b25b4ed5dc7587699e2c668cb69865acbf09c861aa65f8a986797eba96b17526d7977c5e4c98c9a922ea5647bafe0ae9d2b69791912f2baaa65ac1da2b47ba8a15aabb162c62a6b69790ed0cf2d4ae97962cb597ee682ae3f4bf3b4ba89c9ee17e224224b53a41752d4f70893a45f9ca2f23945acf72cc2d65e5212b216a16a4597e0b196b2ee5e4b53b575179394cf1392ae64cba85fad675b520b33ecc58c0aa62b2b58b5b2632264cc35842d42fc58d593f43f43dc749a32eabd8ba96aa2858cfb1210b53a4ed51c3f43f42d5933a4ba9862f21da5a87e96107697eba986a987487d8b505e982749935d43b5215ad85)
(br 164
(k 6 13 0x28a3043b4fd0186488a12fc2c66196a14a649fa2fa729453a43a4b10c08c0afe5a8bc9ca304f712322e1fabc8ed0b096a2c2728fd3ec1f65e45bd173f4728ed5cd59)
(br 176
(k 8 15 0x19d372c99a10c31cac8a66b98c897f5ac5fc3946a8d09235fdab31e7d8bd8748759f63dc674971a635a1d2b690d1c65ab26d185d45b4c8891aea5a85dd755eda30bb1c68b8c08ed977186c897f1912ead185ab2699aae17f1af1f63ac16ac8962b983248bb5ec9aea3269085a86acb36842d4bfb262eac28619827486acb58c15fcd19eea388b88b9d2c585a87e8748645a516d5d5a32d416aba9815e57318f30a322d581aec7ae6ba856474b563dd93173604fb1b10fd3ec2c4b50396e99fad285bcbf6c43acd8b02d6845c2c44f9a9694fd1932f29c85ab62748559eec587d874ae61fa5898b0b50bf3f4d89aa1d6c0ad69f86485cccf2d46bc62cc2b024593319d30d53)
(k 8 14 0xab8ac8bf97e3467181da6797ec5a721ee3a4c106485ab0a7d8769855fc3ec5fcb52fc3b466d7934671aea27e0ccaae0b15e53f3f43ac5f8ed4e591055cb30e34fc679620a948c2f44c97e3ec2da5896a28e619d62722f2a99da0619812d4ab9da38c17a5a8b11c23ec2d4bf3ac871571c61da2d4998cf2fc55cd31ae1812c46785f93e30ceb30575057a662d4b58c31230b3192a381e4b54fc0f2bcaa612313f21cd517a42aea24417aba8a39865f4b88649755e4c104b9da12e0a55b4d52d42ea5b4b530d393a40cf3b410ed59d638d391396042d4fd56573)))))))
(br 171
(br 143
(k 8 13 0x9b2fe2fcd4b360f930c3e4d71a631a3e42e67c8cdaee6197617ebd83a56d62c564c18ceb22634645752da17e2b21c2baae65b4b53ada30648d296a5d5730b999e5f85f833c6197eb69751810d52eab696a7c81c2395911d2b98c896ac9ad62ee5d460cc58ba9ca7c82d42d662da92da5f9f21362e65d8649a630d773a436619ed3ae65d4bd8635732f6d1864b06192b682fce962ceb5740c33048b16e31c0b93e48b2fc09f62cc10d7aee12e1215b4c162c5cc25d7766cbf090b266385f8971211d2564c130c9b08b33c17e7c8b683a56d64cc35ac3f41ca5fb0613aac82fd59304305753aced)
(br 155
(k 7 13 0x908b50bf3940e55bcc1af6598ce9823ac6645ec2f69189eb425a8619d6ba80c12f5a51fa5a848da91d630d755842ea5a90d0e5675711631231d6ba8b89751492d46a5593958d68c39c18b684e7304684d49f217e0d73ad730b9b1ad197f2f691aba2e62ba0692fd752769181aa5c8f518631d235ecc5860b5e64c7c8608b73aced)
(br 113
(k 7 11 0x322b69752fe62c22c5d8679d6b985b4524b6b1a5a872ac20d0a7a21ab0af616acdaead185a93d6c45d45d466cc116ab69734cc1d667aba05ab06574d509e9aa2ea3169eb5e6086985f56127a60b261a65ec5f8c5976bb8c18e914a2e65d4c166d17)
(k 8 15 0x35e6782f6738e168467aba1ce8b8ae9d618e1ce75a66073aded18cf1d6618679231f234d6b0e12f60bb09d18262c6b2761829e96a45ce70728e71d29d986bf826d8304f4d539466ce91da39cbb0738e51f25a860aba09b4f4ed0f930d7b1611ca4f53b0aeade394768b086c4d2ac28b95d1dabb8604ed2ee1da7395d1ca67834c524b68bb355171da2daaeb421da574f90ed2d6574eb62c66c304918679165eced0a49f212368c738cf2d4bb05b9da75860da330c1810f52ccd518648cbbb065ed170c11663e475aba1ce18331ceb18666d3306aa1ab5ae65f89d99b1611a11231ce758ce9f266d734ccc58cd96d0c18c69832fc74959524ba8baada5a8c78d8b2233a3ad830b696a9d89098362d610bb1755849d986d186bd6f18b332b98d0b06182bfaba060a46b993d5acd7))))
(br 181
(br 143
(k 8 18 0xcdae6332c882ea638b35cc5f4ba99e16a1fa7082da6186aaea7685a9c2678d702957530c7d9d2c28608ae9912da31cd50e906a4b68f657464cc33a4c716d354b516615d2d460cc72dc6b82dd7d16a674ae8baada6781867296e09d23c3945a96e6a87296615d3a4ba98e7d9f206b96a16a30ce90fb3f5850c1326b08604c99823f474831cfb1df3525aaeab99d6a3834e639fa2da362362c2aea68cc883a41fa67b0e18ecd87eb0abab52185352bab4a1a9615932d4648bc9610d55b461c64dab3522c2d296a3463466441d6b68619da19377cad6a4b50eb665750c30cf1aacc8c39612f2d28665a730e1d6cd9a35d4bf4e55b)
(br 137
(k 8 16 0xa9179076a42ba96d34c484eb0d52743ad8101d6efb522b6c88868d56141d23b5855e4354c2adaba8b68769aac096a2da0e95d4c08eb1aeb985a8d50c09da5b4d31d23ac2d4d76146046bac2608b89930f9326b0860afa5fcbc8baab6728d4aba0cf17519d2ba6358116a7c9aa1cd3021a6d48c18f76e430d9306a4a13e4b51666a85ccc98f517e6a99eb68eb0b716a1aa5f8c51863ac1865f9da0b68d7354b533c38262cd19731ee6a9a6c280d89a62742b45789d665852ea332332e0ada76872834d991cad3b3a6a872afaad856cc30e53540c356caf3242faad9850b30b330d6d2d4324c29ae3261aa2d4628cc84fb06b99f22da05a96e76b0a6746157d16d33a5f4ad56cd33a5450b68d70bf3ac2c25d4b53945647c8f716a699821a91936345d4c2b625a8c89712ea1a6c685d5932d4e50c6b16908d8834dd16755d3553d)
(br 173
(br 95
(k 7 14 0xb88fd2da6a9452721861867c830e30ec8ada5e4d28628d4af2515754e4d305caea5c45cd5915928a6189c9455b4d53b43e4d713d05c85e98e61d3d0352bab0a9e9aa908649fa33215e768fd4e4332b68648f95f54508927234a242ba94534c61c30e369a65a9867489c8c11fa5d44e45b902336b985889f3243f4c33ac4e4674b8b626645bd7d17d5146a46449d166352bcaea1794e430cb713d3a4608d5694e5)
(br 125
(k 7 14 0x6a486aea5b4d34e41a690838269ada1a69c96a6641a690b4a2722724f4c716d02f4c70ad30da94f5215d45f4186be95a352332c2adaa29d22726b85b8ba8ccb3e618d30b135ce50eb15e0ad394172728e92dc5d430e57b0a709861d217d3a4e397f30cc707092a4f4d73f427c5b85bb6233e9c8ac9710b55d4e509d1ca35c5d9fa05b91e5a939332638ba96d514d5)
(k 8 16 0x5d43042b53928a5d4cf17534a1da22435244ada2fa5b4a295a0b95d53d31ce90b699e758e11ca0d548415abaa7215a0ad7058551418e9c83b49e97d2d45f46456d5d5210c29da06195a508d496ab697d514e913928a708e534c3e430c2d47c96e33e639d233c1216a4c8aea4e4d51393844f45f4ac8c3b52619ca9189e8c719e02bcba98631cfd3324e5230fd324514d33841424e4c716d16d30c4f96a16e2bc639922ea1923552117d514589a67484f8b518e7585a80c33f5a956434c2d4c89869ea467296618e5142c4e50708b69620e12c5a95d42f2589a560c385590b9961434be9d21fa1c236274aea9e96a0e95f419f3a56d4e45b42d460a7a27a2d4e95d5230cf8eb5cca28fd324d7)))
(br 107
(k 7 12 0x1d65aa8e1d23845cc5cce91733556d1733ec1d2b698162d3f0d1ade2469c8acb023e4694694c113a1d25a8c089cada588d899f35417e3ed9d39416a749fa3e53f58419148cb69aa1aac28ae9f230a16a575231d65b83f5850b518213a304304b5575235fc1d22c2d28b8b3e1aac69ca0d8a466aaba27e614fd62c3f43f58d0fd5d45c55d5cd3d)
(k 8 13 0x1fa70ac239431c678698eb27c31c679aa1473a4c31f2b986341427eafe708609d215d1eebf9ca0c75fc634d2872afe6196a2421d2c69a69e8648d30c19861c74fcc99a64f89e99e19e7c830a708e90b5394c35fda31611a52ba5fd3d62c0d55cced0b9a7e74816e9fae67586745b4b10ad3546946a9815cc7ca7eb08b0afe33e57439474b1a0fd33d7505ccae9d67e8758d33041f2ae8ae9fa6a8245230c133c634d53958b0e5072b1a574352ae9f26aafe9e97e1391730f7614b535461c638bf18748cc28b9b260d34e4728fd4fc484f95843225cc5f8246509853f4e10ba8d18915f4b99ca484e930c2bc615631735d4c70ae8e5242749a6171634644dc8d197339468da905b96ad8aea0a135231a6c4b548d5d0a118614a4fcbf18e0b7384b33f4d54f4fb)))))
(br 91
(br 136
(k 8 16 0x6b8b087eb52ad84fcbf0bf5248983f5850fd584b297d56c0bf5d55b226bf813f6a47097aba8c19750a52fcfd060a92be82fc58a9244d8d07597e13a3255b0eb44d4568cb50eb05d4bf38c2ecd73f454c3f4b1394394f71d20eb0eb3a4d71376141aec0ac22b42ea2c45d4e935c7b9363028984882c4914ec2c46b8e9294bf0fd1c23942fd3956cb50d70b54dc5989f92e2943f58519e1fa394c10c917e35c524b0b16192899d616a2fa7285f8d71c22ea739fa1a62d53956c8b5e406b9d6b997f5846145157d0e75b41c65886b96a18a11e35cb12da738875d461c24da30eb67c28a648e518ac897e16d514e956c2b63246b85d55b3554518228a5aa269982266a9ee0b3514c687d1452b45e9c61c66b85d4e356c0a2aea5fab67287295b3a51718b2f63ad5d)
(br 156
(br 143
(k 8 12 0x2ba68c57434ced09b30c2ee3e5731365a83946b936c1b561ca2c258cf902d5751d27cae67d87c87c98e33c5faf605a9da4d85cce91667db260f534c5f8a50ed33d8b0e11a50e51a63c85fb221d2468698e1284c30ad0baaf651460cbdab21864856d2fced06a58368cc885d4e15e46447cada1935b4ac84d87496d30c5b4bf16d352c1aea7696a05a9a6708e51990e55e4674b2b2619d2b57530c0b55d4ad1653f4d50d28d496aba8bab225e4ed0c715a3b45d45d591326166cc89d3556d3ed5b)
(br 134
(k 7 12 0x2f654d790748e75e4354e30759c626ced5cc0d52d4e31a62fda3099ae61ce3ac2fd3b68cd70c89594ec38d7b5fc3541ceb99d67d8c385f9da3ec0bf54ccf5e58b1ad2ea684d283a56d6647442e6588ed5b45d4e964416a768d330e30c31438cd53ed590b11912da1d2c396a32661cd3073962354fb05a87d3a5a55842d4718d31ce16a694e95e55b)
(k 8 14 0x30e5f4d593b0bb60c758c19ab1661663ac5659d1d29991717d1aebcae61d619eb997e05da462cd591a12fc2cd3b5fc7183a47597e2d4718748b117e6bb161660e11667e8629d65b5591f27d8b08ba8af5b41da5b4bf33c5845f83a5753b4d50bd16a6b85a9751fa18a6b8449da7d85e4b69d20ad5d4bc85d4ad23c2b56d199145644bc97e768769ea6982fce51ae0e13f42b5ad1d217e34a74b3abc8748f56443846443859d61d6106a4e53f43325fcc30c361d9d17a2c25cce15643d4664d5856b0e74ada1ca33a352674e52b418e35461cb53a56d07496a5e8d29730b52b4734bd3857548d5b)))
(br 126
(br 191
(k 8 14 0x30cb30c335c18262cd706a8f2324b30e756c8b156266718618d50a4ae6584719661aaad86aa467d85a83a55b1662b66b9161ae13a598c70b330c919f60d525471856d3d35c749761661ab12ab99f638cab0b19ae1aec586a8e756c22cb31561732cc2cd8517356c919f630271be61983b459832448ce52cc23ce94ecc30b30e9324638e50b3354fb0d51827189e1560e11ca3b57556c19248c528b33a4254589aa04e9c2599861aa31ced161394fb0c29160b55d55b1f66b8e360c3043955b1ae38c172c397528a6184f55d2ac192ad9331c6bd830d493ecbf)
(br 201
(k 7 13 0x2ea70890b3e34aac825c3d986d496a2b645c1ce1fc47ab66196662c67c11ec29861d2346aca920e1514ad1495842b2a4ae61ca0918a52b4e530c748274b307708f56cc31752c62c623cc2986d78d7847986c19c205a98627c589d23acc74f4fb01756a5593245d4ac9aa7d8ed4dc16a678649860a49ca618e10e93245d4d53ed1f0fb1821f63047d1324cce3)
(br 211
(k 8 14 0x5f53b1d60d1af65a9c61d21ae9eb160aeb167597e0d193338c75af616a6b84597e1535e422d5d62c5249e8e92ed73045af21922d4eb0eb0eb35d5d08f18535cbb1da38d370bc95d2ec322458e962d1f0c91ae246708e707599248c3a4758e32fc9908f30e30e5f8e91c630e6b8748ba8e935c39cad1c62fc90af25a8324909ae38d33067a3e1725f9daad8ba94533e1ce38456cc71ae0f616a56c933548905c9ca38c648e12cc4f430aac93d384748e318e2fca5059a6e23c192908bf35ceb0e913d0b99ca59895354638bf48cfb)
(br 176
(k 8 13 0x31e60cd599f0d717ec38d7b0227ec583ad370e947c2dead98b074ab6c39ae38c564c09872fc1aed48d49d219e5f8e30bf1ae38d591c2d196a2e62f667cc3ab69985985c8d52fc11a354b28bf56c5d9ae8b86b8bf23e1d21591c247ce92d4738c38d51ce5985999207b2d4598c935c394bf56cc313d2b21c6578599ca1662b6478ad9921666a8ad97e2b66b89eb16c386bd7730a35691b0227a5ec67c9e8eb60cb9861c2d5834f4cfab633e3ad475d4fb)
(br 186
(k 8 17 0x35c619f616a9f9532b20b50e16143a491b5238c7391e1c21aaa3867d4731cfb04495a648738c32cc694c88a98e9324484a10d49853a49096a6b82f25caa6564a297ead85f830663b521ca528598a535448c6457b2c60d5372684dfa4658c6a58368c166d0ae6709f61f66b87d9c633a1216c59f061b4a2d5a1165664714748d2b0a14238ad2af637e2f63845a8bf78c6956560da902ccd50b29f635ce16a4528b964438414a6a8c899f2f6709f61d22945c8c287d8d7142c89c261ba2ada7a1763066455b0ed2ac0f6708c7147147614b99aa7d8186728ed56c7d97e8f8d48a997b67435c528eb1c2574b50e90bf1ce3acc91731926b85a8ad38471af235216a38d9f0d516ac286a4d50509aacf8cf9ae9e95d15a7d86acbdaee1c2ad8eb3b537)
(k 8 15 0x149354614b991f26e708f51c626e14aa481327a8a52ac524fb1d6cc8ae8fb2f63ac9105149127e61d9133ead8ad97a1492b6728ed1ae3ac71b065f86955b0e160c6b85dd3723e12361d5b6a425c758ad98672cc18fb2fc7182f48d3223045f8c91991e57356456423c5fa4630a2a630c99ae62b6aca1a17e61471a920eb5e47d95d2f69b8b98ae9121924b8bf14a3043ed8547ce91650e11995659102fcd53b4758e71c6183304d71d2468186d29915ec5956f0adacac38b99875642b6b797b5c438cc58fb5747915b03caba9193f15d30430d852853d))))))
(br 116
(br 186
(br 114
(k 6 11 0x8f8514bd9231e44dd911452d4ad1455f447d5d02fd3748c2d4d52f401fd2330cdc95a2c430cb56a430cb9060a463ec3326c5232f6618b505edb1354792953d)
(br 144
(k 7 11 0xc9a3e17d1f45e8ed56c56d7b1d61732b45b4b517b12e76816ad89da15e16a37256b5a142b697d6a45f430c30d6d2b4714ed6455b51458447cad05dcbb2b53715d15ab98b09732f42f2b68dc8325335b45b4b52b55b17b1760952d464ab676aa608ba4627c6995a0769861f5a92da5a8b914a0c30d894a4fab65ec352ad8d08d4ab63e96a6a83081f4b5354738c12f53d)
(k 8 16 0x648d323e568ed07096d0fa4b8f910d2daad8a516d2b6a285849193f2b63e86a81355b2953d0650e20951643b4710fa189c20ed56d456c42b65e8649b121a4dc313ac17ad085e95b6a4c884b95b1f2a38354714f456d450718fb17a6488f89ea464fc1ec684288faad9423ac2c41d6b9961564a287d2543abc22b65149e81f43897a70b620d51f49e9122482f57b070a7a584b689baa69186c53735618625d1f5dc6e4c88648dc9796b45b4d32b4614bd1455f42249b9da26e7453d56c4dd3f0ed3e46107693d15b2463e93f6a41f4614bcab62b65e464b3e4cd6d0c93ac27a3e9c20d8912568ed5144f4a51e4b50192adada3ac7d0b51921f42d5592f438ca518a07d1625a8bd4341925ec9b064adaad8bb3b4c1)))
(k 8 13 0x3142d4d50b695e64830dab05aab66482b4b5112294fb47c15a2da76ab60b515a2456d0ad3b4fb34d451231a62d42fa2d53d23e56d7117d5144f43ec514c3634bea920d29f69e8e32e631a9bab27281a6a2a3e4dc1820ad3b4d3192b68c2afaad83ed452da35a35ab69710b55f55b5cc05a9f6d79372b6638ad9a69ea4209e9f2176bbaba2b65249e84f5875f46a460d492f2c68ce85aa7aac95d3945c44f4b531a28ebc8bd87ca7aae85a93b5b5211210529f62b6648bf1e430c7d9211a50e22ba5ed212d42faad9925785dd1f0628ad5f55b6ac090aee4d9853542d46495a2fcf715b14a72a8abf867cbda7a2f427e8b9a96c40d527a4889eb5230ebe96d0892f4b548561))
(br 176
(br 144
(k 6 11 0x678c509997a2666b84e9f66485b4c516a7c8f71a607d3dcd50beb0e45cf506a86b8c52d49d0b55b49e8c38c99665e4bd0bd3ece7)
(br 114
(k 7 13 0x5a99d0c145c5e81229eb9a0911c29eb222d44f47d05ec914f47087d302d682c45f86a5914f45abea5685a97ad88cf9831ee2f69e8bf5f41ae5a8d68304ada2e2cc61cfb4f45f48d2c42749e97e1871f69e860b3aac88f9eed282d4ad0ad6040a25687d9ee3e8c0afa2fa5e856ce14f415a5f4b117e2f49e97256575)
(k 8 16 0x4cd6d08d2f44cd0d05997a2748699228ebe85e91721ad283eda922e23e3ed470bf1a661c61d131ee1c68b9335b45b47d95a2fa23e7b9597743148f9af31635c32499ada2663146b93a6c43844fce345c39c60ceb5e41c2bc8e32663ecad6b43ec718d717e5e8718c130e1c67b8898e330e759330893ed0d2d42da648998fb0650c35ec9995a16610d7647d133254c938432415a35cc91f64f4e12fa5e85e451cfb2f44e86b992254eb0435532f40e3434d6aa63e860cfb2a62a6435ab6040d539c71ab60d751ceb5b460c698bd0fb2b45e49986b97aa99c23463465ccd70e1043ada86ab69f8c287398a132224bd2da2b686ab203c9aa35c3547d6a41c6d78549ae7086aada9e96a16d4cc5b4bc91f09d2fa2da5f4eb35c9e96a1473ac7398a1792667197b16d3ad0d0ad96a5e47b8e72f64cc1922d44a9ae26c39c434b696a3e8b33acbd30575)))
(br 191
(k 8 14 0x6c438c3ecf76b5491875658118d1ab2f6a382c4b556c362bd86390f0b55ecc11761c230c2d5172746c55b4f57509189196a9e86c417e48b529e9813e4bb8d5870a46acaba19d56451d750316d896a43cd70b5362ad8c69c617b30cb34f40c3524fb1c67b8186cea924ec0912d58b2f656d3d2fce51ab28e56c2b676a7616a15b45daf05aaea768d70f957459a7a9087b86184a8529ee7d8c5aba12e76a3e11f3dd6d17e1c63ec1835cc9d2f61cb5ccbb1567c85a8a562c5ecb344c4cc2ea649da12a19919d6449d44cfb09d2fc5943b5850ad5d4b556d45)
(k 8 18 0x3b4ce839d3735c718b69730b535d130ed0b310d26d731ae38c18271a7a18233aae99113d68d376ac2ec868645131915cc644b98c8a265aa7a33a3465a8c304bb5276a6e1365ccd195d47d7b19f1ca09d0b55b4f916d3062958551c3847283c87d0b55b42b44e8c29a32d4e148c7c8d18d18d89b9614c896a2144e96d2953d0528b347c5cd9d0c2a3ec882d4f95b5453ec2fc7d8d285fb22bd93309eb261f674464b0e5c411f1e499b52c28d4b4a6e45b45b5130a14f5a110d2da1c63cab21da434e4b2227a1c2569a90d7295b1030ada564bf2d42b25a9b118e4ccc10e30793946a450991274648c28d495a5a85a873b22b685a991089324ed5140b560c47c21ca134ced4855b)))))))
(br 191
(br 116
(br 95
(k 7 14 0x4e4bd856aea61d5b0c306a9da3f4244695173945ab521a561cb187686095b2d4485875d4c69720908d096a6a81e4b530d752943e55d4f430e9095d18b6356d17d31a186294fd524272c69870618af3f448b322721f6c68b53942ec9c95b5d4664ba9825755902bced56d45)
(br 100
(k 6 9 0x26cad8b6982a3aea13b2cc638bb15b35cfd09b0c756d212ba1662bc47d770bab5238c7e97d15a0ad3ed9d56d45)
(br 115
(k 7 12 0xbb25c3268b88b0a3b2661cb508f30c64d3b15927a1f65ed750bdac29c82d4d517a314b6a42d096609d9667e859a421daa2b0a18e24216aa298a7c8bc81e4d8a7a5e49c83149e8c30e16c57561cb508f0af06b23cc71a52ea5e4d73f45f54556c2ec2ba9eb1628e9d8baab644cc1)
(br 145
(k 6 11 0xd0ab64dc9c96a11e7e8c113b13609b524fb09f56c2b64f94923ce530c2422c29c856cc30c34f4e51821ca6293e5d84ec4d9ca272484634e52665d8be92115b30eba96d2720bb4f58d2d4d7)
(k 8 15 0x1ca618634bd92ebc8bbaba13d0932bcb69390499da45cc138c0b30b13049b13d08b61d5b45c1ed3b35c0ee4997618d13b61426c166c3a7aad9ae2ec9f02cc2cc6b24c608f95ec3e46a8609264d81c6769263055b09eaf634a4855b15b2cd170af0cd9366085d4a293926d5b27cc706396623c8985cd1f2c24f4bd93611f23c8b1731360bcaba4da261366b93766c5dcc297613d1a96c46c46c53d2cc685795d47281ab5ed3d1cad0b4a2c22eabca7234a15a6157d5145d49c8d4b4a3529eb0ead82b6c39ae9d9865a81662eaad91e056ab615a5283f9122cc9f3942cc2cc7f3dcc31c60e515d2e66a8ad9864f97617607c91e224c338430cbd1c65788b89f09f16617515a5749f3e47915d28a13956c2f4d2937225751666183d8449865796331cfb)))))
(br 136
(k 7 13 0x4e43254556c2ba718c707297e31c998b52ba6a86085fb4256cd70c715b35ce160c57456c56ce55142b6a295d38d130b307e97d1caad9ae2b67181fa5a95d51c13aad8b3514e705e8e356cbf5d417551cae9922925745f9aa28e6b8648bf514f7)
(br 126
(k 8 19 0x6385655b30c9e8f51660b330c30c56d912c417b2761e4559661f62d55b09d9664b9863242ccad98eac82d4276578d796a599869e9c208f1662b6568b095b5642acada7a619ca24207d92abaab630a3eccd861d854ec30d5b192ac814a7096a9e9ae09335cad8ad9f635651c2cd5b23c25c11e618619ae2ea5dab635656c5d8c71862b235c911212f4b31371ae15935cbb2b66086618e4dc6b85a8b9159244618ac97a5982e53d13b564c105789735c5986b92627a5d460986ad8d6738ad856c6097a182ccab25d418276a7a718638c316635c16aad8358639625d8614b093d2cc2cc4789756cc3061ab22b64a9ae7087d86196635ce515d1f615e558ed38d830999172ec27cd71560932cc2ccbb17556c56cc10b330ce70ad92315b1924dcb9354619da1231a918b22d3d35435d5b0bcab62b691986728738ab38cbf)
(br 156
(k 7 13 0x2ee618b09f23ecd51ea1625846842cd61564e102d51f2c4e50729f62c2708d73dc1621f6564362c9a765ed611ee599ce15931c166869aa16a609c60b3434b697e1aa047aea70870ab2394c3099aea674354fb16a434d705a9da6386a9c61ad33aac9ce2f22b4ce8bd1da1ca1da30cd51c639d752fd5b)
(br 106
(br 162
(k 7 12 0x47c7b8e317e1861eec296d14938ca5025c7b9862bc55a3e38c62cbf5dc1c28f864d133942c4ac84e97ea496604f9f6694468a10790bb27c3ecc59565f86a56d2d5133e41ad3ec9d09d45c5d4b50192d6aea4e9860c9362ba8d599933ac895a2ea56444d990974846c4bf3b55b)
(k 8 16 0x86a8e3b46856d2b63c20e1684385a97e4166f09a95ed3d1a111351c1876b5493dc21ac38ed56581091a7a1da8f89eb422ea4f5876c40f26c4c0a8e21aa4b4a35678435c48dab1a15ed3d3024ec3dcaca92c68cd99d31a0c59ae2ec3165a97e9ea4627a598898bb17e60c6a49d16a7caba1da3dca38618ab44cac830a58464a66a395b2f60ab2f65087696a31d3d5d46b4ba8ed6943dc0e32953d1dabab621172443b4c7050a7a879336644f431d6d1232f6acaba6086043ed4731a8995b1ad2b258863471ab2584f717e4ec0b117ec6b065654915957456443d750618ba95a38c23cbf1e46b8bd98f645b104f9f2ae830d916345ecc395d2cc0d7316a4b1a644b88c3aca09d6bc9186c4b3684ad8685b135d75171352ae96a9e9ca09d6b42d473a8e18e26e1566395b5645d8bf3b4c68919475742cc2d43d45a9aec384e8f70c139d1712318d3e55d0e71a92fced4f521))
(k 5 11 0x9e8b92b2604c317e17235c395753027c8c917b3dc5d462d930c35ec5b58139c346ba8c0a2e4cce3))))))
(br 201
(br 116
(br 71
(k 8 16 0x1aa718af02b4a39332cc2b45995e1664b96a16a628ad9827386155b11f26c1da4f8d51ce7d8ada661f60b54842d4b6aeaada2e6382f4ac93928a44c609ce2f62da1d6c2a3e09b47d6127a2cc3b47e844ada2ea2dad48d8afa5c4ad08921a3f4d28bd2fa5b5610d49a35d4b897d2da9e845cd18bd5d58556cb51611751fa9e94916330e31c9123e30e5d4614ba98ead81e4c73ac2f6514ba8baa72ad95e17b4f447cad93e729f615b2de2b6d19ca1ca608e6aea9b98622647c9b8b694562c514b08a2ae22b6beb623161451ca5a92156da31130b6a4239430cb556d870484ad1752c2614be96d27a1b47c96a618930ad036889126ad9862cc9f3ecd3)
(br 51
(k 7 12 0xad84cd130c93ed4526e579210af304e71d60a2992598304c944c14a13d2b6ef93e728d78e52bcfb01bf1fcfb2b64f9ca3ac578c14dcc31a50beb62728618fb0af09f15a76a3ea28a28d51371aa61830cad31430427cad3b5210fb14544c9b91f634d3)
(br 61
(k 7 13 0x8b8d309997b5ccb311709c9332ccb51c60e745cc70578324c726daf30c30cd356c186a48eb2b60c52bc2b657986a2a2615e1a630c34c9f68d37031c4b9363ac2fa6a5b156cc347c16d2d49c8e530c5e8c913e18627a20456c9b95a2b6b993e6980fe6196a27ce705146b30c4f430c7c9ca16a9c856a8a698bd08f8ad91f2b545324af04fab216a9080fa9e95b23e5aaea0b6ae65d55b4e405a95a618d547d4531cfb)
(k 8 15 0x769a632471ab662c34c7198b2ccb9856cd30e72bc61a2618b2cc3b8af13331cfb08bae662c15e738e311731c1fc2d49f15e618769a6ad82bc4f4c713d27d7329213ead9f60d3186a2a26ef839c6196a04eda113b30cb568c9f06993e7681865a8c13b4af05d55b3b4c709f16634c484c715e7da6e15b3241ac2b64986093e4d96a3ec7582bcc90b9b5617515e6389f56cb50514b695e13e6383f8b515e7c8514af2255b0a295e529f62da6086486acb996a192ad9364dc970970972d43f85890e759860d4b0630c45830c9f26c1924495ead826cc325c5b4c134d1f))))
(br 136
(k 6 14 0x16122e62c38d5b0718c74cc8b8d19610e70e722e498b508b93339c7b1a6adaea1d6c18f72cc38c7595b18d5242b62cc728b916a738ad9922da2cc699aa38c75a8a30e67a261ca1a627cf715b39d37)
(br 126
(k 8 17 0xc32662ac087384c91ca332244618418f673ab63ac5cc5cce76bc3541666a8c739c35e708b31da3ac744589ce2c22b4bd073966ac9861162422ccb533c8f13d1d623d8b0d50adb8a2f468daf2d4769c61492cc10e57ab63ac52456457ab629227a2bdaf13d6142cd610ccaf60af23cc2b06162be82d43b4ac95e2f48f5d55b0ad95eb99c20b34f4b99610b956ce530c7180b34f4b091e0ee23c9f30c524b095b39cd50e70c91daad84a8b33547198e7d832421a3ed592d4e715b1da638e34dc30c3945d472ab631c384cf1d65a830c2d4cf0e1285753b42e62eaad84fa92618c73ed1f)
(br 156
(k 7 12 0xef9331565ec8b8eb02ad331da869c61612b2b99f61211eeb0b161aa1ce998d19c618a11e6bc2c4acae66a9f61623dd8b5b461c354fb1752da1621aab68738e30b335559434b50ba96a08f0ad18aba9733b5211a960cd356c0b68e156c56c58961394c32d416d16d5ccb53b4c702cce507684795aba96d56cc30d5314639f615b48415a5a9875d4cf04d9da62c7d824276aea594c184786195a3d458adaad8f734d1f)
(br 106
(k 8 16 0x47c7d8c3a1a192ce82d587266b6845c7d96a4e830d3d19d191079674912b4718709661132f43ed5935ad283ec8f8b36b4c3b0272830469b5a31647cf727a9084f517055a2e4cc59ae61ce38da306bcc321a4784d98e0a118a909a618e6487096609b2c42cd1739c3b49991738d5b099ab61da30ead9a613a2b6578b31826489e827a4e8c8adaadb5e43460c619665a85156d30a266b995619239c1669e96abda2615b09b1592bced34c56c304699da738e31730b56a4c715b18556427da330d3707096a61c06088931c5796a1864b9361826985b4b519e24269ab676a3e13a18634d5b09d5b426ec88d488fb22b996107f2f614a6450f4f4e515b39a23e4dda910d6444fd610871ce47d7307396634c61ada1ee30c5b48f15b0e12cc6193e9e96a15b514c73ed75)
(k 6 12 0x1af2da2f4b32b62b6898c0b1616630c639d623e44ccf18b2b6698565a318b45ce3017a5985991f694c32445d42d53d2e42f55917d604e5))))))
(br 211
(br 136
(k 8 13 0x17a2b6be83959f10f38c5cc54d133acc11536341ce2fd5b0baab6718cfae69c83255b18b67c56d913f42b6324eb0c11731c67e8f75e444cad8d28c0b225f579394314c39d24c85f54918d1815858b18d2fa898c293f4dc3acbeae62fa1d233c698bf5d55b14914962c5d4c89a92ca5f55b0a2a262fa7484f86a99eba85f55b3ac524e768c2c4738cf87eaeaad8be98d44c60417ac2aea708c69d21ae2fc899d6bc91e5a8314e70648c297d2c474ab66b8ad8eb26c2fa2faba9ce35c7b9660e756ce302cce756ccdae61925cca3a269995d)
(br 126
(br 61
(k 7 13 0xb31632ea6b8ad91f33c0fa679c602d4cf38464a3e1595ecb30cf0b939d5b0b99d656c56ce115b39c649ae2b219e878e738d7911f11f1d633d7319d3469eaba1c6998324e713e17327cad9ae2b62b66b95e1d239c5e8d531cfb)
(k 8 13 0x1330ed1769b95b39c13e3ac990993542ec1fceb18756c8b0a10871aa3ac8b3b4bf0bcab60768d6878b347c0be9d63948b5e405ca7a45b161d6b9aba0b962ced2fccf0930599167384599e3ac39d5b0eb2e656c24ce932419e5d8c59733ac26473ab65f9ae0759ce6b83acbf08717eac85f8eb2b635d210bf15e7499209d2fc48cbb354fb01166084dcb93ac2f55b35c5f8c739c6a4738e33b42b67687196a12e56cd738417ebd85fb162fa30e5e4be96aad82c4574e51da5f856d65185179585532d462ce722c3465a9c66788786b8bf18e7d8608639f65087da7630a43c9185aab64ecbb1231f61f65984cd8535c0cf17e91aea39d5b0e74dc8b08b27662cad8bb0b33ece33548f))
(br 156
(k 8 16 0x759f62c62c6d18fb38c1c64ccb50e71d63a5791da3ed73071ada33c33d7962c5d448cbd9f60e72f635d330d53ec33d795cc266b99a31a32f67d9c61872d443467dcd2fabc87b99f3ed8b58438c998ac97e2ee5841f619e3a52166467cb55b42da7d8e719f3540873466aa1a5a83542da7c9a633d2134a38ced5d59116d0ed13f2fc6bb3ec58cc82fd756757b1ad33a12106a95a7d8d71dad481da90b5267dcd3223964ccbdb3aba83b52119e39c6b85697e0ed33c6bb3eb686bacac38728e90eb0e32d47a8e533c26c31c8f0698c71a4bf0bf27c718cf3b41aecf8e93842c433e35cb53a4e75e55b17917b0639f2354fb2f21f2ae84f9da2ba5ecbc99eb983b5770ed17e67b161a619ebc8498b98cf17515acd8569265f9da2842da6a8569c213e2bc3ac498f91aa5f9da7d83b5752ca0af3a56d2f61c21c2c3af217e33ce5b1605fb364f8e599ec885ed8b0a1352c385d5a9644931791ecb556d1f)
(br 176
(k 8 16 0x116648b68bd1ced489e9a938454c588e738c2b4f90ada8ebe8324325752b4324b697d27a5a8e70c92fa1125a97a9081f2ba96ad28e513d1870d71733ec54d870d49d561c67d85242ad89eaf6ba8c2a662ea384d68d0a7ad885e90d694b50b696a6c45ccd7a66c08878c390f1a55ecfb18b30e2ead68ad9b13429e96a1ad3ed8119d4cce535439439cd88bd1925f4565a517d4857919d0ad17a1d686af2c082fac09a562c17e38cad21a316ee9a517a484beaf218556ca98a98a9b5656d792f6ba81c6568bd605b11d113d564b6b465a835ed6b026746057d0b51ce325754ccc1)
(br 106
(k 8 15 0x3425a9450cf54d133461362ec4353318509f3e4919f668caeae62a62ba5d8a39735ec5ec27d733ed1f1591216a46a55d1911a3614b51633ec38d7b4dc6ac17689b365cc4fc342b9976342d596a10f1667289f8c3a462e6c296a7d8d49a11f63426a4b530abda7a1a11d16c451c3a53d1cd2f5a92d4c899d0f95b461cd897b2422daa2b460ac96d2d490856850b22a29a619e5d8a29ce17610e4d8c931c1d2908b90d3332ac8509911d2a285aada5f8608b538ced02e6509a62b4598e709e93e6b84f4a52fcb50e717ebd82b44e97634c332b697e176274c9166a284787b28a639f618e614738e34cd5b)
(k 8 14 0xb68ad8649f6568644c93b4336cf85e46489b31ced0e32b2bd8b9a666095d09b82b5a956cc91ce18e3042e63e976093314608bb96d324af17e768b996d2b65e827cf91ce3b53d4842fc2fa5ea46728918638bf54c3241166493d56c9f0919c258834c6093e23e6384997e48c31d531c67684388993e2a68f9f23464dc66d1311356ce709f15e39c44cb31f61ce44ce31ae0a398e2ecf947c5e4c88698d754d371912e661471839d851c9644ad21a2f423ea2afaad856cc71ae3853d1ec18e13638d533b415a38d530ad27c9e9c20ad8bf48cbd2c42cc27abd98227aad9ce0bc9875b427c439da5f55b15b47cf923cb5))))))
(br 71
(br 231
(br 156
(k 8 15 0x23e1834fce31a915a38cfb5b4c5819e76a421d235d9f0748bf35a6a5991ad0ed484c8b0e336cf8cf9c6bc8322336cc97e38d6d62c5b5830bcb3e60c2fd875946740e961cb55b4224ed17a1f227432232261a421f2d285caf27687697a5f82f2639d21913b46a4c8b0e6a8cf1a9322728e12b41dabc9c6baab633e13f1d66b93b68c68c3558f30e1f2c19f63428f8d299f62c186b686b5a360cc58b699d34a3943f4e11f2c3868c7db060fb30d870bf5e59f56d61)
(br 136
(k 7 11 0x2c21831c6a48c193b585a30b107e867cb5395492fc2d4e916138d8b05f4e50fd5d45f48ba8a5f8d88708709fa434beaea162a296aad82da608ae99ec585a871982515851761ae2fc609d617534c6c4d497d2d417e8ba8aada261824fc68d850bf56d37)
(br 176
(k 8 14 0x3e461cc30d19ab1f25a82fa6a5b12d463830c7c96acfab619f26613d30da31ad1f2c196a7d82d4c33ad7516d16d5f47c8e7068cc8aea6195a16a5ea423562dad1822d871c660c6c4f956c644c398f1a127ac19f602d58733ebaab663c362ad8f960c5bcc3b16728c899d22e62cc3b021ce2b6614e918127a7ca426a860d6f0748eb485871370e534667c5b4f916d38d5b35613a4f4869d65f5750c3a42c58758c1b564ec61d8b22ec098234619f2a6c28385a364468d8f5d46acd198f5bc1c247c719a30cf9c2ad9595d58309fb4ac587d98b2f245d810918eb3ec694e89832fa6a55b0bd27a3a58b61cfd)
(br 186
(br 126
(k 7 11 0x70b0a3ac31c31c61b0a48c31c384d719e2466ab523221c2c28c2b5235cb508b0cf354644c30e9284d497d2fc71ab619b2fcc2866c6aab6d486bb469b8d18d18c32c60e16bc385a360cfb1831c67581c27db06cd85c8e11910d568c3a5876a445dd156d3d)
(k 8 13 0x2ec75a3e1763ad6d27a34627ecd8eb4dc5b447d8526e16d60c7085a8c748d3d3ec30c694c897d394638112644c32b4314ed14a2f5210619422467c87cb4a38cbe98227a27a434b111727c67c3859b2a65e8699533b4116c28b694215a17a76b5230e9e89eafa6187696d16d6145b5a91a95f4f92d55b09e9a31767186147c830cf94f59b44c187346c2b368f85d868d9b22c50a6e16a51416a48d6d4f42464fcb528ad191f26e246c889f8b1a7a47cc19371a323ea2b0a7d89e89eb621a56c45a921332e68734c736268c3059f2660a127c91a422e26e41c68b871b46d09b11b96a43e471b3e5ab0a2663624f4b507c8699dad4a42c38cf8b68ed5141a6a293d4859156cd5))
(k 6 11 0x10f3522de61cbe8adab262cbf1850ada6e5fb3e18156591056ce1614394bf1ae3d42fce360c3b4738e108fb0a2fcbc98674831ac58c7abab88d195b316b78b2b0661d3d)))))
(br 136
(k 6 11 0x5a8bf68c58460d4914962daf0d70719d66087599e898c5a7e1a34fd371331752faa28d517233c609370bd17d394674bea8a15a7e97e1cd5d4d486a5753f4be9452d55b)
(br 176
(k 8 14 0x3e456cbd986070b0ead9af0c33ac2f53f0ada2e7285696d27a7caea1872da5f4c31f218e568619232f5210694b6b0e68d5b0e148c61d3f16d3e418b6c46c46c57b6a45ecc5b4aad8bd9750e16c4f90e34fce51913166748b9330e561c3e49d6043e45ec56d8716a9ea426a8d698b13d694b697d0e71d638c16a75a26c08748e71c63464ddab0d71c639d5b19f19e30ceb5d41229e830da52e456d5919d604604c595b5f4e53041ce384eb19e17b33da318762c3ec3eda33169186199d32217a60cd183a4c1b52c8af65bc694bd9ab62c60c3ea5ab52352beb0ead8d198b4fcfd)
(k 8 16 0xad1ea0f2ac830cbd9592de1aaa2ab61da9b93f2fc47c5e4beab61ce30cbf1c674856d6f0a157430c7d9872bab2862dcd0bf1d2c68c6b22b8a7a076a6e5f8709a918315a638d70c3b5267825ccf1ae1ae6197ead86386a450986708cf1ae322352c399b3321c230cccb06336e8ab69e89e9c61b944c61d5b16d1c6d78b6b46183147242c3ab615b44cf919b6bc186adb46d4860da930e68cb6a3e28a19b5156d15b54d910b335e19b32268cf944c1426a5231913e4fb0bd9836a431d6d059b526c490b0eada7a39a284d185ecd1a4660cd7b529b9aa1c602d4c8b367cada3ec75a261b95e45b5a30a1674d285a945145242b6b225f415a61cb517a2f27697d28a17e7e85e8d69aa90b52ad83525e4c7061b527d8d197ead8eb47c7343ac34676ab64fda92fa9b80c33ec5fb46918d19d6346d782d4bd9836a4ce8908c168c6a599061cb52fad48e16c4e8ab60ada42d49b95b53d3a575))))
(br 156
(k 7 12 0xc18fb0b51f6d187399b0739ae758fb5cc1ae60da317934616a1d6bc9ae17659ae61a5644c78bab4660431d9f0d760c5ccc1b5e7dac216a0e530cfb0fb34c2d4cf0c738c694d88619831215d5911732da306ba9f60e32d47d8a15e4d756c1b11f6b0b0666c346758fb0c71861d25a9f2b98638d50d29866443a470af2698322d1aea60cb556d1f)
(br 136
(k 6 11 0x1751761c23a55b3063dc33ead85a874ab62b65b59b1d6c285a875991306bcae66b85d4728c15e445da326656cae9c61ae2b61ca5885a9d23dd794dc2fa7293316a0e74cc5a835cb53ad7531a1732d54516d57513)
(br 176
(k 7 14 0xe90d719ed1847cb50e53a5b10d1985484c10c79cad2ade1732b660c6c5532d456d9f2661532d430cad1923152105a8e331c2d4d71ca758878c78e6b0645c755a30a99c24f5b12d430a5aa6611f2ecada426a85ccc1af245c5cd3316d0b5565a32fa60aea07590d5e4c122e16a7db020b9a7ec886ad791f6c78719a91ae3225d4bc9854fda31915bc5d45d4d71f61c271b062b63ec39d371c6cf85ccc19f62e6bc917604fd)
(k 8 15 0xc295b08f9f6b988f8d72e615a2b2b99f638d8315b0bb1868f8d09662b6614d71c67486b8cf18618631cfb4f42e68f8b9a6e38c4dcb99130c29f28f9761262ec6189b8e331c4f9d611f30c2cce71a630a4f4af12311f2d4c718318e4f9f617d27a9086bb3e4cc67ce5031cad30c13e56992a286151f0ad0feb22d49851c6b68bd21a5f433660cd1b429e96aad816a4f59b44c35ecd9a3176718898d4aba13d2eda35cc5ccc2a3e27a3026a55d1852461c6cdb469b834c384d72d463812e8bb467187483a4d722c384a11ca0d36c4f930c99ab615a0b339c7b8c29ae4f49d11f19115aad93727a7287b8b98b99a32cce7043ab64f456cc19664f8c296d2b66b96a1472d4ad93d28a639f66a81ae3ad792664f57307286b9c25a874992ad89f95b17335c56d850e11aa1c26b8c74f4fb05cce91c25a85a99e2f27586187598e7da3e0e131c31ceb17339c39ccf9ae9b83ec6b0d768ce33f575)))))))))))))
(vacT 175))))
(vacT 154))))
(vacT 129)),
(pb 1
(pb 2
(vacF 130)
(pb 3
(vacF 131)
(brp 154
(vacF 154)
(brp 122
(vacF 122)
(brp 142
(up (br 160
(br 180
(br 143
(k 8 14 0x31a65454c2ed7b316ba8b598b614e10f105ab166987096b069a161c2b5ae6ba8ba9da0cd3bc708b50d316a1763bccd1793b434cf15d4ad55c16a668f70c2af62f657c6158b59c6156b028cde97ac285185699a6757b2daa38dd8548568d317eddaf21995e58b2da1de15270851cbd3c476b0aa9aea2ea0cd6545a8c58cbad6baaf2ab82a4152a998b2f6214bd5d43acb50b597ac2ac26585c8b115a35c59cba8bc9ae2eab68ad2c25a8ba9861da6582c5571753b45a9a612a1732ea2b4952d4b08a2825c5e4c316134c9515aba95215a2a61867696115a54b0a708a28634b52ea2b4caae632a28ab3b3a10a5d462c6754538a332caae60cf2dcbe96b2b5790654952d561334f3)
(br 158
(br 90
(k 7 13 0x1615b42ae58dc12e2c685acab8c5a36236cbb6217ac4b4a0599aa1aaa3a36346ab8c6ac21aacbbaa0cb166b183ccb365c51c33c5b9471631426a97a2c2afb5e3421e61aa718bf6bc32cb35cc354af8b594765c63d7335c32c6cc694dcb1e5acbd62c18b38d630c7996cbae2ba831eea8788e3684684f331231e62dbd5d567)
(br 102
(k 7 14 0xf1058ae62fcb396e2ae3bc59d633cd750b190a33a1deb9877aae5ac5858b2ce15e2fd6316757d7532c62c62c9517a1c12f6478abb3262c6b9670a397a50b760d7284142ba97a16b3bc6597331669b1e2ea664224bd142b1862c2eabdace4a8508892f4b316b5c4d5)
(k 8 16 0x31e3846b8cb51c19416e0d763c77996a396b16716eaf835ce117e39c77aae0fb38465ac65e8754585c563c3eda330a1a36c46c4b0b1e6146158d2dc5699d25433a376ccaae76aea17532ca5038c658d746c32c2155f5ad85038c810e315f17e758d31d45697a2242ce6785685e9963a9521ce17e19eab8d3059a8e33ccb0b759cbd2141a6548cb04499633c853b416e54834d571632ae6797a4a8658a38d316e2fc638cf2142f4d28ea0cc9a6ab86b9e64a962ba87d8b988d8d331ec58c7aeaab86155f112b58baace2ea037b32214b1069a7646c5d58b255572cc2c42cc951752f408946c225753ec2ea5896616b2c4d7615470dc859cb71a116ef2b32ba8bab7a15e2445889563563354f1)))
(br 176
(br 90
(k 7 15 0x372112d0ada30e18d12a1aeb69eed187b98d5cc173254d704a9eed7b5a1aecf8c697d19a3e2aeb16e28ea8e2b425f4de9ad59c1473aa8d8ad16d3542f4b76bc3aad79795cc1b9755af2f2658324d098f2f46e5d50c6a364a9ae342b382fc758cb5cc31eb996615a2cc2f57938c5b44a85d97a6b865aced681926798f2f58b5d439c19adc870ace37232c2ecd72ce2b5ad2a46bc6b98b2ceae86b8c19aaea8d68324d70d7385d525595)
(k 8 14 0xb39522ce5b869869b0659c32c62c12e8d9de3aab392a196428ad2a4e10b38ae8cf334334eb0bf39c2ce668658ad2a4e121438c798d30b399a16762cb718b1de8d9c20e31a6668384cd59cad18b1b12a47e9620cd1ee5b87ba366492aca8708950e31de39c708738971de4a8a30ef1ae648684751a1254bf0952c4bd0254b3384758708679c63245f9fa3cc12a7095a1022fccb33417e7583dcbd17e6b87e9c23fa6683ac7797a648678e12b41ae5e8cd0fb09735c658b319a1a63ecad384750e10e71f614e32ceb1673bcbd21433431c57cb30c7a367787795634c42c51d1b18b2dcd738446c1668d8b7384738d7324952a5750b19752f459c714eab0e6f462cd31eeae8558598d37a4112b397e122794674890895d4bd055baa654754ca97e15a59aba324cd187614d5))
(br 171
(k 6 11 0x70b326f42b465c19e56b1e65867ae62fd751c570433442c5699707995ac5870ae60ad63c384cf66c23c778cf32c19e7697eba8b885f9715d465d993559d)
(br 121
(k 6 8 0x15ec496a0ad64d9518915ac281daddada326c29aa1da0cf2b435476adadd8708709da2f6678d56142a666cd9af2685735d43b43b4e105497338456a8a2ea2e6a299a0779dadd8b33559d)
(k 8 14 0x3ba16edf9bb02ad536ec5ecc931eea8bd674b88768f104095a668b50f11de384a91b31dd66cc7856b5a6e4d097a1aa3c45e8788e117e5481c242aa62a455871abe66b3a04098938cbd0619027686b4b51621c65e8d515a788788cb9ae54ada6586ecd50dd8cb3558f18f1525b8384cb3b42a66a98f06a8d754cbd96e78b0a0bcb32e28b6b5a1c238d950665e53543544a8a571433c77832ccd3c427e788b99ae6485ec2dd9931e4a8c93542545484a98f15210a64b3270a8ace8ca82d46aabae2b122e62e6658b98b99922b42e6c796e7084a97e1b95cc324bf35c376a99de17a1622d45e96e17a529c60c7254ed0678e31de1c938d5f5ec6658b2e61de6f42f4e30c73845dccb54d9d0a5032d8f2f4e31de2a66b8c91aa3b56d5d4fd))))))
(br 102
(br 159
(k 8 13 0x31abc867573067ae6778bc95d38cfd17135432454ceb1530cf16e75ae62e662ce31aa13e2945e56b1732dccb5d4674b595d034c55a8acc8689e61792540f26ab3a2f256ae65757547c3562b4cea8a57442c5156b15f16b2e6a296eba858cbb96b1992e6afaea19d5ad711a1574d51911756746657919d6b419133c85aea32c2eeba96eb18ce9912161c642c5cccf1732dd7916b5c54507086ab12e097516b6a55d3f42b42b5951955c458cb5aea2eac48624ab0ad2d4baaba156ce9e6b384a8cc8afbca2e648b1a18b5e41de7eade0c19c6cb98b1e6b1b4a16315d59cf36543f46656767549)
(br 117
(br 101
(k 7 11 0x17e214554554853c430c419520651fc554a928451c5d5531551555d57317513e2955f1060c36bc9e95f28417962d5317557c3324f8c35acbf19c332575551555cc27a554f1065285750abaaa13e30c5baea5f8112aa9e2284554bf21455430c5b97eb093a1792ba1de62c41aaa5856b2a618b554a98aa96e5f8a385b94763c31e51d552ea2ea5093e2a630c5b97eb982e66197e17e35cc591f27c2fcb757c8b)
(k 8 16 0x85067992aab3209f19e16b5558f2a6b9aea2a60e3192a9aea15321c2d45e99e1ae6486493eaab0e142558ba8c597527a26daf06658b2eaaa93d15f2eea497e1950d996b6ec4d89e90a2fccfaaacc817a538bf55457cb3136baae60224bf5546baba1ae2aaae96a1af62c1942f44486b95217a4daaab988f0852cc2a4102d9b165faeab0832a42b322de5ecbb8ab0cc94ecf989554b097316104db3213e2a6a48a929d5561c324225730bd15616a5494e2a64782ad472d6598205530c951c9b5d5432dc14a6f57906f5792a5750ba9de19d35d7354c17517535d9d5cd5f2ba2e65d58b1990b9a8eba833c5e519322ba8ba98d5cccaaa62a6b88b9ad6a18306ccaae2d5490448b50778bf1bd35c652a57519d215613f416b23c5d45d4a10b709d2ac9b0b12cd6f17533d430891572bab98ab9365845d4cf47c2842845b8a95d466c5e4b085b8755549eaea2ba2922855561cb535cf3))
(br 103
(br 186
(br 179
(k 7 14 0xef1730a912a0f22acb33847b8d71da5b8ca877976336bd8519892e6558558cd8e32eebd8ef2b5430448bd194794a90d08b0af6156bb8de1c25b8bd9da0ab1e5912542a42a4e11922f444b3a0b71e4648b50951de0f271af60955ec5e912528558559c63bc5495a7e87195d17a1912f64a9714642ecbf0490f25084497b3c42941e5a10b32dc2545c9da559aa1122d41665a9732ecc5878a160953c4509775ecf3)
(br 161
(k 8 15 0xb9838432e479da38c38cad6bd9b1e6b185851b1af62c6bc384718831af61d615ec684396b0b5eb984799904583791e8d8ad4f59b63c12ab08bd3266643bc799632a4cd82a5612ad770b51fa2e6bd96151c5cc3aa518518deb62458b198e67c5dc7b66c58466db162c3ccbb9612ec51cbb99b2e2558cd86651916310a23d9b1e6d785e8c7ae22a5bd0e30519c6cd9195dd7b5540b091924c418f35ec63c41b1607791e37976d782845e8519529e8ad23208f2eccc88b20d9b0bb2362b42f58b34c45c6859b5cd5706495629c528a1037956478cd946322588ce99110e10638cc9224324385ad2e20d3376ccb225e45495a0e125456a3231e16a378112778de6488306d17a3424a87095269864956b08cf8e99bb63ce381eca706492a558bb10621daf5cd53)
(k 8 15 0x16e54c675571ad17b2a6cc95f5e4162598418bdb4635ea99733bc2cc63c649dec58bf0c998b1943249535c2d4558b119d0ab254d509546c254a30d5079254ad38d610bdabe079166354509c6b183c57b17b66c2cc50ae62e66baae17e33663ce30a955d8b4f463c66cdd84aaa6685990e31b43bc224e31ae342b9aba1725e8b98af9c62c61c6cb9a32e60de0bf58da307931c8f1530a112a5cc7b3bc2e65083797e1166b8893559b17319b3bc8546c316718549de342b994607b384788b30224f162cbf1ae5b8b999b0a13bcf35541c22165ecb755c2ec574ab316584d505855362cbb97b1530ed66d733cd1f)))
(br 106
(k 8 17 0xaf96322417e15f2ee58cbf6648916214a1c64f5a12458d0bf2bece8bb8d09475cd95524112ceace2e64f413d58d8f50c32acc94533ab38a18bf1665b89e9673b5710c395631e2dc2445cb42c68c38a4b1aca8c78890f2b8ac22ce332684b39770caaee59d45254244448336ab8a3664a292ab9847846478b1e4a8b3966bd8788da0bf6644497a34a1bd3c4a28a1b4a448b915728571554342508e3166166b084ed6135c3422dccfac2c58b98b997e1de2fd9f0bb97b38c598c797335dbb5542ec55a3e0e29956bd891616f4d49991616846655759d5d)
(k 8 15 0x199524ae8664ad0a4b32292aea3677859cef3f4166779673dc2dcf31711b14f4f10709c5214c49b12c20a916f22561312c6862c6ba3655c79aba07197eb0838d614641c2bea86332bc9fa4ab2a12a2e6be9672c22ce0f3254718ad5855d04a859967574e10b095d46c569c6058ac26b9e615a167255611ae12a719fa27a78b2a0e358ca493d2bad296a0a19712924f5570891c6312a493d58da515a528575731731a62fa5e4cca3eab86bcbb8af1ab5e42f6bbb327e8bd8bdb42ab8d599915a5c479b26b3a8a16e15f57438d771632f65dcf146c3325b8cca363c5571993cc3bc798254f111b65c890a19e29e8a18e117b05bb32ab859a36788508b73cd73077877ade1e2b9a365f90a1de11e718488b338438ca3023c79234f358555)))
(br 89
(br 201
(k 7 14 0xc684a87eaceca9a51493543b22cec8abe2ce9e89e8ad58c0f24a8d10ab1a62d4a95857511f2be0af96b30c56aeab3a8a19662432d752c212a664a49aaaa9c235c20cb986588f8b595eb396a2e6559e619955c58d430d110a4ccba8999aa10222468996aa81735d55f15f5c45cd8f32d3d17533a1aaaf8cea8a1e62ac658618ab354afaaab39e208f1fa3555f15f45c2beb3a162ace3)
(br 208
(k 7 13 0x5853b21621646c5dcd52fc46c7e8b19473558f38c55c31a6a8b9aea514ae84f861996aaad617e5cd770b996b2f66a861996a388c85748528a6491b17a9d9de1772ac1e4d505856f2e6aa8d127a5a86a8b08b70aa956688509aab786aa3e3bd673cc28abc93d0ceafa55cc4ace58c05b9a6ab94319946c6656b21455cb1b123326aaaa1123445ec31eb99962ac2aa68ad6b38408d11122553d5d4f1)
(k 8 14 0x50c3cc63d611de0ab1deb08b39e6cb82664aac2c8879877acec583cd6747c15e7086993e2dc51cef1c62c2798b791f2ad435d459c58d430fd5843bd5716146c384cb0b392a5b84a8b73cd950cb078aeab388f97355c384719fa16e5f4b59e6a28ae816eb88bd5d42555d58419158d750ceaea6556150c6542c444b1a2aecca9219117aba85ecc8aeacc8cc82dd5f5d59d171332a28c49755756735438c779572d6574674f10b75d43c4f31610ef5ac2bc779e6b3834c750b73c43c4d50af3cc3ccef32d55)))
(k 8 14 0x6889b23e055a864d8b589b30c11e1a2579562844f91f32ced06aaaa5c4ba87eaf22ae2a651d5550c2dd6735c35c4d91b16e171354cb3dc23c59d5306a91eaa82ad632ce57868c6aaaa3a2b996715a2e662cfd063aaa8dabe7186598b05acd5584bf1420ca9aaae8b8a8a0f62ecb58b591732c5b8f35d5670d50d52842c2aeace675490ba97e0ed2fd571462ea798ba96e2925d4cb0ef1c23cd6147c0a9654d0878b3a64575064871a32645756641aadd99119d332645756342eab1b4aa185e8a28e30f75d4d5068b4a5d4549c214e31c15d5acba9aa5f85d4b517e659da17e18e5184f9963245c46896e7886382dccb47c4f87895e79aaa17e14e1965f8af38c59c57c3d9c628c5b88f85d5673f4bf17519d59ca48baaaa659da2922d65d56723e50c1e478936292658ba83c95e554e33545ac5d51f0a138c4d871a362aa659ee28a69446c6aaaa2aa51c30ece991316a9aea1753547e8cb59cef29577)))))
(br 126
(br 179
(br 159
(k 7 10 0x624b55b412a5ad5d354384659a90e119e0bf5accb5e4c8833d935c54519319e384276c49aa2da64b2a1da2f46486595f3543254567432c2ad8b0c90c91dab1855aeecd865abe19e798538d70a73856b058ccb9e2678e142d75)
(br 103
(br 201
(k 6 11 0x6a82c4d51522b4324b512aca8bc8c9514156708d517a2b42b432cf13243246ab4219619635cc963d7502ad75224ce96d16d1715d45a8bd38c32cd72942bc518ad05d4952b4254b538ced)
(k 8 14 0x674ca8cc9ab514ae8aeac617d66c332644dcb3676825c66cbf32c79bae57d7501e24a8a95d4b508b0a93b4a51452ea2d43c45f94a648528529992bada8ba92a5e84784597e1f4244710a5122448cc8910912c6558f12545d42ac38cb517eae8f26ab422864ecbd8c4aba6543564ecc49431956ecbd8cecc8da8b085f5452f6ceb5632a61c5aaba0e12f6ab99d14a355991e41c61616ecd71669d879af632c5ecb699530ea195e2ba3556309517a14a558bb0bf1e608f2945b9c65a87799264442c5b8ab0588a92ac2a4b55f4649c21622f42bcb50a5324cb0ad1926ec548bb0952d4224cb3b41aa2f45bb4219d3857d0bc92a2b45a9da1621da4a8a917a528538b11de64af6bab5e0ed55c2fc58ce30a95842bcad2d41dab88329521de0ca6d4f12f42f41c6b88778f12f5b515a52aea3545c4568328ad2a5450a936aca8bc8d50f12e217e54aea21466545675bd))
(k 8 12 0x2be658c33b431c42d8f0b72bce305b9c66b81f4528b53242d45bcc795f2d6ba8af98f514e1029470abe2f5931932dce30d596e332b58b6ade0b73ecb5b1e063956b58789863128b81e55d12a7998f684d52cc356638658af0a52fcb70bd96e14521c528b195d2be5a99614521cc90cb0a52acbf3b432c2b45a8952bc32c63a8a57c1961965b8bd2bcaf87d8cb3257538432c3325d4cb0cb31c59abe16614a6589712a57832cab12e2c60de25d8f175166af96e718658624f12ac224439da1754cca28ba8ab574b196e28a5756b2fc5ac32a55af651418e324ab15e0ab50c6592e15e25cf35d4ef35577)))
(br 176
(k 8 14 0x65835ceb60c635910eb2fc60cb303add52d428c5f8b30fb1d66387585b97e678b68c98bf194194b732c2542a4449d664cd70753bc2244a8cf04a8b217e254892d4e32f412e6585482d4a95dcb307d0ca7582ee549664a8ae85a92a2b42d4368451121f4568652a4cf38575017e3ad835743adad2141d6429752a4306ae8bb9431c635c5992a306224de95235a1936b49533a15256aea70b2a1c62ae324b333e2bec88588c91c60a316a2fce32242f45996eba81e5830955d45d489122d08ba8588598579c63ed830b328635eae97117a2dd750e32fd7725c25460cb30bd5d593038c188612545a8c795d2245744a8f2ba85d4956442dcbf33cd5)
(br 161
(k 8 15 0xc78529a532abcaae31ab683acc90b5ae26ab221d62c439cdd864a322fa2c4ad2e6678dd86aa32bb831ce71c22366fc3b4bb2fa22ccf1ae4a86fc39d6f2cc39cc9b1e3221cec78c79993aa644af5dc29c64495095022c6f66cb11772ace31470833361472c4ab6d5970c796619964cb114eb984a8b52b4cf58c2bd6b0cb0d526c384ad05298e718285770cb3ac31e678a52ee718638cf64cb10568769c622ccf17617738c6798e19e6b92aa9aea05a9951713559116f3761d635d731733bc17961c5cd4733c2d58f38d7554ca3)
(k 7 12 0x548c89a15d42a42a4b11ce35d7915d28c0eb54d4514a5f8528b6b4a5e8306196a99d60b736a5b4eb2c4c95cc5c45c56d0162ec8fb13f6449533a0309663ec952da67451baab9aea6a87783553f574163634ae8b99666a82be599aa7185a9ae4a86ab4a1d62ae1af33c2258909d55cb53067685cc62cb98cb306af8c5ac69f8ab9531570b3575836840a9b4e338a318b55d835dcd52fd49))))
(br 120
(br 161
(br 179
(k 5 9 0xb69aa2a6064aae658cf9560d61da324cb5eccf17b2cd750cf97b5d577)
(br 158
(k 7 13 0x17b5d4554b596d63c2eaa38aab1ec9862d8f19612abe8685755ec6846d5710d18dfaf6cd971038daf3265a8c7057b5e6f57b63d750b55f5630ce97a17b2f49915237a6a8b504c96abe82a45e99966cd097105ab360f6bd8cb63d75554cf0d9aea0b72d44e8bd17510a2d4cf554eb)
(k 8 15 0x3545f5570c70d11ce5a9571931a23267194a19633635eb1868a8e54c6bd732d4638659af55ccf05e98d2f654c38d6d33cab96218e75431ccb0639a2cf8ce8a9996c68344cb55c33c33cb8b2e2b45b4d12d45c4cc962bb8678a396e2ac7996b1771e65accb0cf1a20bd5cc5a99616e71aa62da589d60d168451c8b8cf5cc33c68aee1520d739c658b899e5a8dd9aa1d633cbd02bcb75dc758cf0cf1d6458e59771f631d9334433c768c914715e33cb50ef31e37ebd97a71aaa0d12943bceb0a538c116688458b75cc2945a9c667aa65187185a97b2a6c982aac795338c6a8d31a134435471869b32344344718d354d9d5dc634bd8ea9b13425dc2d438d7b2e63f82d5972e616a68868956cf85a8ab1775eca30e30ab344c75545eccb854912345571990bdb42b985b8ceb26688bd9c617b6857954ccf25575)))
(br 158
(k 8 15 0x5548da8e17b57c2bcf359c2d463d7b1855bc1e6d786aade1aac7ac62de58c614bdaeaa38326b79e65ad6718517130a6a832d7b17b5ac31a658e8af6c9aeaaf82d4d53422e62dc63d675d4beaae59862c8d88db262365b86857308559ccb02d57b326b396f3cd5517b06bd752f65ea362ea4a8588718264c6b5eba8baae62eac5a365a85a85a9962c4f318b0b35ccb385a97e6aac619618532d7b0cb2dd5f1730cb1af5ccb398b5d458c1ded78d0ace255755ec2a416e5492a12a58afaab99e05b84eaf60aa97ab9a8eba99602e65eaeaaf99614732cb55ac5f45cc1965eb32196d18be8b762d7555ceb)
(br 170
(br 186
(k 8 14 0x1b75ccb582557b2e662daf0bf3acbb84e8328438ea1f4d107599254821ceb02cbaa678b89d50f733d7704c99e1d65b97e1d65c4852d4344c28428710bf2a422c990bf0851324399267851c8713610e6886bc875cc718bb8d7aa65acbf3ac5997a6580ef28cd117ec28d70449463bc27ccb0b538d770a316a1a20a3344e35ecab92e3622d40b72fcd155cbd9661de62c14e52ae617b3bcc58de1de62c5ec519c6bb85a95717d66da333d1b0658759ae11265ccf2d410e3acbb96a0877549d12a16a679a2798c7967392624b889517a08912ad09991a55c5930bf09d2dc1462ce5bb3e5143457b1865285298e38a664e88b394734acf98f1a151454cbdb6231c9761451ccc855d995cc684ab8bd2fcb882ad9f19628c32d4518ec2855d1b0952ac264cb34428c8f8b39debd99e17e05baaed0b320b755cd12e22e62d62dccb614342abace16e59c59d855ec68428c725675ed932ccd5)
(k 7 13 0x274eb3161732c62c64285aade2e25f4b9aae678cf8cfaa6c2a3616a55cbb99630a5cc33d6f2ee6a80cb664de93a75ad60c9b32598c9b7a326658bdaee2f60852cd9937ac2812a274b33546646a85b92a1664e9a219e16635c67b265a9e60b304296e2f4cf1931935ecd509d32d9955d67012a5fb0a196bb9aa0e333a214c902548532435c2d4bf294cf07799e2c66597a0ef1aeb78778d761c3bd7b0cb64c2949b0ef5dcd546c3542d4cf3ccf7))
(br 179
(k 8 15 0x30a0ad614bc8bc99d5dc59a8a19357c0ad2dc55a8ab585b8c295642c9718619212e38c5784e8a71c64396e37632428a439da58cab5dc1565a96610a10a2dcbe96a16a7699eba833e5ed5f1da30c67aeac48ce8cc857d3318e1ab704d09bd514ab1bd5ed852da1d51af1562d6d0b0a5c545197199614dc8a9b42cf86ecccb0a0a5615a15ec67cb59636d4344d09d52f6b6aea17b2d6afb126a823e4b8af2cc12ea28d532c354c70598b747c5156f1454fcd10c98c98b5aea9f985514d70c71625f432ced0b31626a8448ba9a25ccbe96a2f6c499e798674ca97d33c1aab581665b84484a9a2d0a16678c7817a4bb5e2a4cf32d7519964d57)
(k 7 11 0xf71931965e40599f6b99aa1d61b12ccd55ac2c42dc658b33557b615750658c2ae61eeb69aa19e1aab6867af219e3445884395a1a2768dc8d897b7f4156698a36ec6c58f355855d43445d4b50698448973446baea5b8588b533cf354c2742fcd310b2fa5ec758688b517ad0aea0b71963ac2f65bb42ba8ba9a61ae34d835e557)))))
(br 162
(br 170
(br 141
(k 6 13 0xbb98b05dcc2996768d117333c2be7d8cb3546b85aca99aa33c548d1192778af82dd5f354254b538d750af96b61455ca995f33cbf1770e32e665c778a39532be5cc2fd6b614d51852e66b82ee6ab2e16e5f57333cf7)
(k 8 17 0x1ee0d11d65482fc619d633228ce127575017e758cc9122e2bb9851995cc51aea4e9da0d15d40895c5753b4b503dcfb0c32fc2fc665673bd851670f714a5faee30a1c2cc96636214a14a6785f9932143245ac796842cc9d6646c5771990739721f61427b8ef7e42259904ab326c4e12142e628c5d8bd9732bce30dd9da5f8d70e33ec774e88b318b63cef0dcb326c4e11e5850b5345753545dc5dcef1ce332684664b597b1af5ccb70d113a3846a8ef0d133276996ba870809535599384cf06a99e76aceab85d4a91c519912a2a5752742ccb516730a30a5d5a11732eeb59aa1852e6ba8698cf2a4172ba9aa0a95d46a8b559ced0990b5354ce828c2f667977254684b52a4598758b327575344f3))
(br 143
(k 8 15 0x17b19964c5ec2e67b8e88f75ecd51dac2812e4e8d114ac2831ece9914fc63cdd8658bb16e34c50851dbb2ace10b715632cf7614d51790dd8a3355853b5530ad1a227e64c3bd7703c96ec29a1070996c78c285baf62fcb99ee6a82d4332c293a659dab38b98ef0ef1aac180ad6645dc9533ce15d43265f4e159c5e42f667ace19e5f9da3ad571752fa16a2f65d4971a619ecfaf22ea196568598cb3846142ac30a5592a12e674ad2a45dcc984bb0a4e85b96a68864c5ecb9aea4b8b51a12ee55855ae26aace0d1069aea9f8c997725cb708909525c768d56142d428ced33c244768b5185355a154c60cb398b574f3)
(br 179
(k 8 16 0x8505287795ae2af2cc856b6a2f2d48ae8d1684b897d0d1042bb270b0a1993b44e8c29a2199076b32c293a7087696a1c254aea0e1244384a967435609f9ee4aabad099d03dc1e46acb99ee5fa7e0c72ac2fc913bc2fcfb0cb1ae2fc5ccf71f65284ec3bdbd1e42ac852cd856646157107259125464464419e7790a4ab3237256827464c9307790a5283ec852dc5cd6b0528e276b32c282b4254b714a2d66ec5990a3461ee429921af65d8f664d0870b92ceaea6a8708ef0ad17b196768cc9aa336ba835edaaea31ece9950d7b1ebc856afa7099eab8c9825c25cad3845a996077aee2ea599c26382ea30a779524b82a4ab1969f8b796627e4e89f96a688b58b30d125cd71750cb0c5952ba9da64c64c2b468aea5a84ab3a6786393f19e0de2de274ab2cc2b4ba96a18b17b2cda11933b497354f3)
(k 7 13 0xef2d62d6708f73261de7985ecc58689d6664d0aea60d57015a344c293a2d454aea574cb0e104e9c2ba8f71e60b55d4799a2b5834433d996bc5d45d5992c43ad8355c12a2a633c675936646cc3aad8b1ec2aea30ab595735573))))
(br 174
(br 72
(k 7 12 0x1d61c68d8758b6ad60e735416e5e9d65f8c78698bf5dc1e6c38d333c2d4589d6b0b3e36a12a32a6157304a9a28f9e604a8bf614970d14fd1b051d8525c38c38c684fb25d610f330a8f8c5879a3e9f9aac18615890c2b126883327095516ab599627e6143bc19f47cab32c5a8bf18536a7246d5995dd6b3545f4554daaee2ee2ee6a8e89c2ca86a82bcd516a7186a9e6d083cc70b5635625cd50cf61d855840bf684cf55d67)
(br 78
(k 8 14 0x384332769960d0aaaba8ba9c217eb39aa0b71961968f89b16b2fc5d599354f70bab1605fac26a9f67387d87d9aa29c58479876aae8f8b086a9ee1553b47baea658ab8769960ed3546996e5f847cd09671e632c6fc638cface1a75cd336657502fcd51c25b8cb1e6b083c8f746d8525c55c584146b0aea2ea5f9aa3dc5d45d4d50d159cf3155155354ba9c21aa2545d41aab09c23c8b08e13dc354bab321c21a9384ccace344f3614b30e10cf9da2d4664e15d419f2fc146c2aea1735acc29893dd1f18930a2d6baace6a91b0d716a2e63b4698d71a28f9e69f8588589ae0970c29626b8baae6664d13cc2c26497e0392aa97eb58aa8b15859f1c91530c962d6133219963c5ad1f2be13e30c5b97eaa88fb0a0c92aa2fd995cd7532ceb)
(br 117
(k 6 11 0x3061a235cb9aea1ae38cb71730aa96d16f31eb09461a28f86795f32d75049a3e38c47ccb2c48b0cf17330c5b97e2ea5cd3f)
(k 8 16 0x16b0bd1aa23c519c632c5b4724aaaea7385d4a32ce344f311b2c25cc46d9711b62c3dccb06586595f38c79aea196b0ace2ea2ea7ba3e1aa3b4bf03dc8f96732c5f83b4bf1e4d51612ae738342aa9675d417a32caf5845f9c64485acd51753842bc8d95f38c7385acd52fc384f72cd770798ab97ecf8312689e62ae76816ed097d4ec70cd598763c6bd770793856159c2e6624d72ce0d75ccb386a97e1aa65ac27b81aa32dc93421af5b57b59cc585b4ed47c23ed0ae635e784de85e9732320992f4e317ed88264610cb325c93420289a23b464b9278438db1342188354a31322dc284b98e33b4708769e63caaa1ce2a66b8b71e62ce3166b9c2035b1eb19672a65ccd58cb2f6362c59c61a339262ce15f5615d4cf0362b9a3eba8658c59a15d56719717e5cd1b02fcf71e68f8cb11f35c1aa3cd8959c59d8b5ad3f))))
(br 84
(br 118
(k 7 15 0x2f233c19eb9aa67986bc7d8bb9de8d8678618bd99eb99e6aa88d8d15b40cf22427e559a20bcaf667ae679ace2ae11255d672b41af46c7799e3ad3d1770a10ab2d4156778a103db5e53ae612a2ad970a112a2d4ad051b3637a6e42bda163c36ab1ae29e99e0684a715ab999e648518950554c92f2684951ce678eb34433ca550c3acbf0a395f1a67d85e5533bc38430c67a3e12e097254d11a633d553cd85)
(br 112
(k 8 15 0x225552ce194f30be9e6b093d0b59e6c28585850d7194b70588ca162c29960a391e27a1eccf50c06d0fa67a8659c2855528c5dc2d6689d64fcf30cf27e5b96a0b0aaa5a9852145844498514328c5851b1610eb08951cb10b59d69e9965e85084496e15646c8515318b5845851b61423e5b98f0b71462c23cc7f15e30a34c8f0f347cb30336459461ec55a860da35c59a3667b260c75845acd1068a863162ad6128c0ef19ea1ac28d9851852dd7711f4fc9508512e2240e43a9664fc5dc64d610b38aa214cf27e518648d3143143674bc91f17d584cf0a199e2cc44b2623e9f92a1a659caf8438778e71a64aac2c281944a96733c59d854f4ad)
(k 8 14 0xcf1610b099ebb93f46cef13f0cf50ce725419e5984583e9962cc9f9ae5a835ca18ab9967794a0b103296a26ca350c33c5e4b696265832c52aaa5f833ca305896a0ca5f96e05f90a4e996b09d62c259cde8a19ce568a18294659ee6b88d8e733c6989f832c5f8ad34d7709309306f54d8f14a17e64864ac21432854733c50c19267996b39de1360678a5554b597e192b08778bf19e1f6afa7a6585386645accb5545cd610653245acfb2fcb7067a862fc324a3996519d65e82dc39c9727e08d9de4c8a316e6792a1967581d4870cf12e12e5b93f25411f224955acf30cf08739c3cc9513f16733cef2b4286738b705596647c6cceb19e4fcf32d432433d1b1d60558c91167799e658b7294d1)))
(br 216
(k 7 14 0x584aa82fd552864f4ed2042c2d681da678649d6d68d55546d11f0e350c0b99c28d8f32ee2e67681b4e12eea1baa67819e5b992d093f2542aacb8d79431d657d3d2c2b8826c54ce350c196264eb19235c7387598d2dc1f44a9c616e5dce15842cc63ce312a0a538cbf0cb1027b8518bf3ac70aaa0f71c60d72643e8920d7264590e2678eb4f4bd)
(br 60
(k 6 9 0xc90e146c798768429b950c1c2bd8e75847999e19e2dc799d64fc2ce598cb8a1867b269e9da35c58457d3d39c758bb93d2ce2ce2aabb9531d6a196138d71)
(br 48
(k 7 13 0x392da96d2c22f27243b442979254b099e19edc8d78718519da2557702056d7244a850c952dac893d0cb3c20c932dc909526db5065992b0b26ea8d68954fc19e2bc9f8e728c38c950b391f354136b989f9c6659ee3729e832c5b99e23633ce3089372bbac219335c2ccb384a99e4f42656138c73b9213f38c6353d384bd1671c9554b093d09f9c60e3554b09ee4f4bd13d3b571)
(k 8 16 0x408d086347d33c9f832c7d3ac39c5b4aa9aa5ccb3989162634d6912688b090a2da2dab39550950d16d4345556843ac1b33acf309533cd1585d506b8e716138ccf071b6a1ce38ccf22435c224e31432aa73b4223e9f8658439a150c50caa9462aa5f8d0a7a2da6d5613acbd161051b1e324554b6adea18a196d47c584e31422f45f862cbd2be23e23e5e93d17e4e9961da2aa1c6b38579963666d4d7a86ea8bd0d147c38cbf1711a22f4eb5dc18b58cb6838c7d584b397a1e650c568da1572c69e9430bd1dab385e8da50816eb097a3cc7692a6783ac8f86a9c61c63542cc814f43ac38459584354294e359c35c7189e9552c2759965e85e87189b0eb6b465143254c90cb0599426a8d70b39972847699e1425845f9d60d2aeeaa8b1a7a15e33d430cf59ce35c41467187088b8950589aa2dc519c632c7d33c354518519c6598aa8b129433c5b867a8673831ea196f17e47ca33ac45cd98953ccd10c5c9)))))))))))
(br 120
(br 158
(br 181
(br 117
(k 8 16 0x1e605baea4e8a90b72ea4fcb532c30c14e5a85d4b1274cb2fc29c2144e822c9f09f0b7554fb3365cc2dd5f14e366594bf5d461457c42b169f9965e8b88a90aa93e2c422ca38a7214bd17e14e689821821527689507d09f3045397a6389f82f4ce98b286d18aa9435ec555715d40b717a4f99616a598ef0b70c596e7697e147156a18b885b9472f4cb29c8517f0bd1662549f04f8b8adeaa9650bd254a70d19862dc5891e1da2dcbf304cd06f31a274182c28b9a7e7982d4ba8c14fc51d852c4d7)
(br 159
(k 8 15 0x29c409da6145e99618b1b15ccbf0bd32a14251d8532ca18b31693bcd508f0b4996c58b31de169704538b35cca19a60a10a72cca19a614e0b65a9ae3622f4362c28e0ae2a2891058cbf62c6bad20bd32c6b96a6a9620ed08b0bd0e617ab396a2cc362c29226a8c58931732eab38b3344bf0ef16229c42cbf0852dc162a293e658244478b756c23ccb14e0ad1aaa2b821225994334c0b65a95f0b70b52be4f8cd9266a9aee782dc668c1049b0659c48827d832cc5a4bd2da6a97e0539da438bd0bf42c1b12ccd117a5b82ccb75a42f49f32c244d88254d55142dc5e8afb1628a355c15a4a19a6d1865832caf50c126cd9ae2eab38bfad206bb625a5655ccf3)
(br 173
(br 88
(k 6 13 0xd5605c10d31aad4a8a2e21ae0cb68cd35f5b10b8b2ade85e8c5a425c4de9d11b16045c490b5233ec88b8b2aba8659675941752f45b99616e90b4a18235c57cbf84e9ae1825789135585)
(br 209
(k 7 13 0x18234c1967d8b79a65b91e1aa34c2243d99611e32c608b396663abe19a0c31667d8c28ba97a659aa1aa6386085e8cf8e6304304c319a478399060c1334cb1666993e2162362249f0aaa3622455cb69aa5d4c30d506aada6196613e21627cd5304166244d51753342249512134c254c12dcbf0bd1a20c35d4cd0669661663349f1a631c5f8568bd0bd157274b3185224c3354ef)
(k 8 14 0x2fc579962dc3ec4f8af1710951cc488af2fc2ccef3541a5244a2b0a69815e6593e0fb33634caf8f66a86a8af96649867d751a6858ba84c9a65e85b42247b1751663c8b395e34cd530c20c224fb19f2be4787dace2ccbf96e0d52cc2cd75061ad25bcbab0a17ad29826382fcbd0578b35d4d50b2b82618aa8fb1665b8c08768579aa2dc61aea658ba8d4afa1875d5a159c342166d888cb521a6c899f5d5710c10b70c323c30cef0912fc15e34d2114728cb33540bf3554532c3b45e8478b30932844a8ba912244d5076b4a2cc694c3304c70b686385198351547354d7615cf)))
(br 96
(k 7 11 0x604b52aa18155d9538a17a0e234c6b92a17355c63d55344215715d45fc1a2aa8bd63da503ccd15ec5d4bd9aa1e66b8ba8619471c72feafb6260428e42955694354d731d85055c9f18e2bccb15f1955ccc298f35c18e57cc313e1a2578589ae7d8af8bd2aeb3b2609f12a2dc5fc6155f2cc306c297e6a876863d7329c5ccb308f03991ed18b11a3254429f669863869ae22a422cbd32c1e6c787986f2cc30cc735d69)
(br 89
(k 8 16 0x2425c45c4c5aea1a3316ba98d2c65e9aa15a3342b4659752f41f6508b1354d305aaea32e60c4a9aa6b83457512a2ea3ccb505b9a64287798b09f2aa3bd190ef32e62d690b497ebf85f8a39973bcbfb222d25fcba98d5cc34c7d97328ac79aad086187d8d19970b896d17acb95659cef05e9f6b78af09f15e3ecc596718eaf9aa17a1324f82648718e6a8b715e69857d713162e6b39ae2e623c68c3558d57c6386bade2e659caf345930688244ef2be6597a1a257cad05fcc71de5585a4c70c7554fb14516930cbf0b71de27c5d5475cc18ebaabe058a8a4844c8c721cd30bdaaa31a30d5f0bf28c9d0d32ce2fc59d7317f51c59cbfabe579aa04eaaa57c4a9aa51c354b135d85)
(k 7 14 0x2d4ed2aa0cb07b9652f45896e699f633a6686985bcb1b4613e1225b8c763c63c3dd6f6ec27cc796f65cfb15f5fc27d733542d4284cd29c3344845e86392a1f6568b1354ef0ba96a16212ac79aa6b8ba98b3821de316ba99a16a6b86699d2b470458d710d73062458535489))))))
(br 118
(br 106
(k 8 13 0xaf1a60e723caf96e2ea678bf8285212e2ba8519a213e4d98628e28eba8bfb0657c5fcaf93663ab616e0f6638479ce08f2bc5ba7e0952dc5a99e0d34ec9b0c7175344c150c5cc30ab98aa8b9acecd9831692ceb1a5e2aa2d2afb162d23025a53b55c60c2bc4aaeaad82d4c3044986388389562b62c66089726c2dc4fa42bf97e09730c30cc116728e58c185284595a416a4d9821a2ad8ac975254b71852d256cb197e15b60c56cb4a8e2c63055f31cfb0a3afe2be2eac298f1635c48918f2ce0f359d592c655c2c6c298b57c17b3ecb990aa392e2ce58c62d5f28e9f83d89f2bead861891156122578b896a2ea3e85f85a9e64482e6579e64c84c8578c2ae628c57cab173244630af27c8533ccb)
(br 96
(k 7 14 0x664a907d29c4f8549711b42ea2ce57cc72d25486d17b0cf0a706d2ce71a5e32c79ad21c632ceb16731c5d4a9614850bd8a9754b88d88da332668d8863ca975418e1d6ab9a2cc84398f5c5750a3aea0d15d557654554d0855cce912264bab3256436b4a0a95d4850439a632c61842aea0a316e7187197b29c658854bc1634bccb31c3442eaaa99679b0a3a8aa89b2ce2864395f031db550ccaac60de0a110aa185cca73ccab99e26c26cc71b4b5)
(br 102
(k 6 12 0x2fa564b89690eb1a122429c5f89f1a20af17e4a902045204a1095225d508166416a508b1912b8aea2d20f35a54515716958caf89f8eb20416ec5b322e2b3aea56485)
(k 8 14 0x56cb746c1ed4304dab66384a8346aa97b4bc2dd5717550c4bc284b717550c8517b59ca733c19e554665572c69797e0ba8cda867395f12e5a4c70a2a862b6ab8ab92e2869f9a62ae5f85d55f0811b91dd6645b4811675c5755a45d45d44f87da8e428b395f515850a195e57d5b32cad05c4c195f5d457ab62ea18e3cc8117557c758afab62ea2ce5fcc5ad29f84fcf35c4cb0af9965f856ccb30c5544c8c72ce3cc3023884596315e2849950cab8264e31422de53a3634a5c4b699521418f2c6b89122e24c8d195f31e38829c50a8632d2108708729c5f952ba99e5a87981124c8c2b3a3a8d28aa0c72646d55419ec88132aa95f6c5851435c545067aaa2aa3692a1550b751c3ad570b756caf92a15b2642653f1d6224750b703a94e97833d8f50ca95d427ea289f84babeba851cafaea5155b2b4d1))))
(br 104
(br 172
(k 8 14 0x1862865b8c98eb30a9785ed430bda5e2864d8c73043045aa3617a2f6c28c2aca514664c292a4c8b699955c2544cb1a2fe25446d852de2aec1b3a0c72f62c64d8bfb1a4b8bd95516a27450d91042cbdb26bfabe5982454556c30a488a18b35ec55ca18abace4c8b197b254cf1bd18e55c5a8deaf6609aadf8cc8deaf60a36f42fc9d35412a2757b6143366445fd5f3558d0c133a182264756942645b89f9aaa28684c9b1a201694c12d5a3067b4228c50ceb09d1aade84e9bd091355851431435eda50c2a3650d8d17b5945946f4d52d587)
(br 184
(k 7 11 0x1e62f4b350cb38bf8b39e65d4275435542d4b2ac657c16a2f57515b112274d50d51752d44e8bd5542d42865e9aab1b420c12d42d5550b50b51d57528a16a2be6091a16a2345d489182668af95b16328a9f82a9665682ea2d5af332448bd0972b4d52dc66c2f42f4ba9aa515431450b535e515b11b1322baaca1935d46a83cc5e96a1e664d7b199354c10d561435e5a8ba97a67aaa19e17f64cd557d8f)
(br 208
(k 7 15 0x66d6708d17a3326a8634d532aabada1a366c19732268d431f6c7ac60cd55d831571f661d470c7a42634ab9a35cc55ca3ada17b30c11624cd539c2dc618cf05aa42615b90b731c31cd50c71aa4aa8ead838cdfb365ccc3aceba83546095b5fc58d851a317f51c61d8f5cc32e5cc37eb197363cd1c1a1e651ccd5d555)
(br 204
(k 7 13 0xc78d78758cf5ec68d9357c6bd951af0eb55c7d99551c55c38c5b99e51c12a67b264fd630c9abe4fccaace2ce66c1d633d2f18255d5f0eb1e61ce5686c53f1825b8cd0379825e85b9b133d435940950fb16e6a85b996baabec2813b55d4717f57cd55b46744c8d52ea28e6546558f09531c55d653042f44e96615757c1124a99e15757ca39826543cc5e8cd595930a392a274304bd3ac35466b7a12a3546549d61555)
(k 8 15 0x1872dcb5132305a5060b4abd850d7363c2b617a9f850cc163c75060b1e4ab3a2bec2aca3362f663c16a4fd8f18f33d6350c1f62fe6a8cb6cc5ccbd96e1663ec6598563d5f04a9d663c31e286b29a36bcc155c17aafab60de30a2d5630d356c61466d5b34a638388756e5475d40254d55d58557d8d0d537a2d4668c78d297a1825aaca0954bc798d561463ca3aeaaa8ad816e1c697b5e34d5f2b60d573c5ecc71212f6b1a8e19609533d6363d7505d0bd98551d7505b8b79752be6792a4c84a8b513a244d514330ac7aaa17551c18ea398f3556d05152f254334f311a16e63cb518f0c750c798cd18f2d57519305ba8628679a7e614ad59591)))))
(br 125
(k 8 13 0x3acb52c45696e2f415ac28b495b2f4b18618b75ed470b763c1693264985ecc10bd9732cd851635a4b757c6843324a8bd9972c65ccbd5a43765cd690c7ad2b1b0aa38378b7030dd12c62cd8551d5b35417551c67c5f56f2dd5b0d708f51cc105ba8e0c723cc1355430b38568d716a17e6aab66186a95b2ea1aa63d7b2c615516a5e8d51a634637663cc19aa4f84f98f35d69069b0a0b52dc13e6a8b530c354d75a56f51d1b05e89d5ec2545559915931e2e6aa8c7a8e4b8c785145bace18f5cd590b751c97614d50554555690b75649b3540e26a986608388b516528e302ac8baabe2e614ea38b75a4bd38d2f)
(br 97
(br 195
(k 6 9 0x1855a44b8678b49aa3ad2f15b2b41ae6a9821552f66a9652ce1ae56d5f051ab635d475d413e2aa1426797e17533c8f56c1464e8b535c3066b95b59d1b)
(br 209
(k 8 13 0xd304d92f12f32c33d1b554bd03697a1d4cd15b2b455d450d3060b065e8658d997aaf83ac59cb1664448ad99d5c4204a117a0ea6099a2be34cad5d42847388d97333cb386797e060ab251ccf11e2dc2fa6797e6596a19634217e5b9472be4485f94213a58c2e25fa363421ed7556c112778ab86f13b24cbf0459421224f8991732bea399667826c8f30460c0bf2aeadb06d085fcab97e5ccb70c2afe6cc59cad97f2dd5f17f09d16eaf8b3a362beabab22f62aab98abb5e2fe6155f1af46d472ccd5)
(k 7 13 0x1652f4594ad30a1d63045d55b0fa19619a2ca1b4ad56c8f0bd196c28d71d40d355cad5142c646c6597a3055504dab619e5f8a395b32c182ba91b2ae6b96a2ae30abf8608912dc1c448b422b618523cad0568b51c43c8af97f264b996632c2e65d4991826ba8e6a859d992e20992aead93a14733c6c55b15b1672b6408a9242ba96a2b6166ab95a0752a456d713042e2604baab65b456d7319b2e6b38ccaae34225e5b8b8b3a51d5535595)))
(br 195
(br 90
(k 8 16 0x5f8a3ab60d78ac97a58cc104285e93660ad23ace30bd16338cb98b1ace2ced78b99673165399e2e22d25e9aa978d7011e2dcbd38c6a8b199e978d764c2d25f89b15b4fc1c65e8952e26085e8d53346bcb69aebf851cd70b4aaa4fc6b95b2fc2b2b98d706ba8ead99e0d727e5b82dc479822aa51ca717e5e84c81b44a9633042f448932378b110a0bd56d7531a679c68d87387382bcbd214558b696e13b2dc9b0b72c46b9820b73accd0e70e756cd50d891e17d2dad697131e59c6f0eb29c1ae6ab721aa29c3043046a94237b460a3aded296234a428cd94731e56d7504c8d558d8d33d43)
(k 7 11 0xbd1b4634970bf2b64fcd51ae2be56c56428c2f4915540e351cbd162ada366781b4519c634c6b8d52ea608588ab13617a2c66a97e0b299e28e5193f2f4588ad38d2f0554e34bc55459c2ad73173564bd9634bcba99e1de38c5a51b0608bd46d552eaa394e175304568ad9591712f6aa97a3025d463d711bd564c69aa0bd0850953045ecbd33d5529d43))
(br 202
(k 7 12 0x5542dc67aae28e17333c69aae5892a0baa8e2ca9f96e16517b2dd570cc8955d4554555472152f33c254c13344fca39572b43b2b39550b1bb22da6b4c09213557f0d08cf55451cc1ab68d8aaa5e2e6236216beab62e656d470f31734bc254c1236aab622fa3046a8234c16c5570b9b420d751c798ab95b39c810154cd55c9524217d56d715d4b5)
(k 8 14 0xaf92f12f03ad431666083055756ce715f075a862fa599ce56d7531c4fc57c155715d4cd051cbd46c14e5e97516e60858c565812ea60862cb73ad2f38c32c554b897b2be2c62c6beb1635eb98604c159d2f15515958c5ecb7a8e2e251d5b46c2fa302ac9550bd5b46d5713043362fa5bd4720c8b27e2fa55429d9b46d4300f61aca71965e8c092a6098d0d2ad28daae2e23ac46caf96e2aa50c166a18ada36d78145af29d7d1af1af1af50cb38aaae6be8bd68432c439af15746d8f5d4cf0166d68bf5a45a4508cb17ed08af88dad22b22e6b499ec68cd8388916846096960463c24cb30bf196afaea2d23041ed3f1664d97a2ea32c5f8aa9752b6196678f62d2684b348428456c9b1732cc18ead8cf0ba89e2c659da12cc26cbf6bc56d8306796963cac85d4a168433c6096e5e8a19812be56d6d5c4d5))))))))
(br 161
(br 170
(br 102
(br 96
(k 6 13 0x7580da214cf16ebd82ad7b3ac33c649121d6b594e17a0e328d7b0cf55c5c459433d7b12ad88da8b82ea448e31a55cd711967687687994a08f1bcbd0a52ac2acaf15712a5ecb7344624478c792f5c533)
(br 106
(k 6 10 0x658d718e22e578b701b4d72d4639120c715735c77ae2254645213325287688917323235c35c892d4cf06f17f2e25dd171a65ac26cab0ab97545d731894ccb3)
(k 8 14 0x2cc758d12745083ad912540f32cc810b3284284cf2d43324649508f17b38c2d5730b532cbd1a12242ac438184a51125b829ceb2f4d10b71662ac5e8478529e62ac8db2e38c8cae208f1662aca50a717531ced0890a516a2541bc89344b7050af65c4488b5175224cc99e0c71465a8b712f16e6597ac486a16a2dc28c658b72f432c61cb1ab614e31c6586596e768ba9e644828cbd0791125b8519920f25585a8a71e63245eb0e758921da1221425a99e1666482249b0f22044885cccb1364e84d9a20aa5996e19e16e599560b31192dc45cab18e2f267ae22ae31c67cb99e6688448799a2cc8348349a29094a2e85982945991e32c58cc72f445caf0b31d6538598eb2ac7987589b0a716a448664eb2e28c96e16a16610661ccd94e448d7847b3634c558598cb95623c2aca71a6bc8498a114a2bc46ca70b517a2bca30470c655b0e718538bd85096abc8bb8b345d7333c85)))
(br 144
(br 106
(k 6 11 0x1361368b826d994cc26d870b35dcb58599775cc64c5bc8b16614a2444b96e1a538ac89d105eab62cc4e84b89533c22ca56857509506597aac848b22ce8458488bd94a275930b9b425acb3664d1)
(k 8 15 0xf30a308b3cca5097112097112ba8d884baea3894a5b8644b719e19e5782bc18cb75d4a52641915143457525418e26d75175254579462f612abe84aab20aa0eb3262a94a695991930b35143aa4489b1a252b224c8664ab0892dc5988b99e166528cb214c90b309917532c5d4b70cb214c927461c5785b8e71a23884c98733c2e245b620f335c324e319733c1e62dc528cf684f099134456c6799618f2fac8871bb25c456db11572e665c71b42eaaea04499e38c5acc70cf32d750cf15b35c38a6791617933caf264a10e7051c8b224718448a3b2e5799e13638cc90af32c852d42dc2cce709b34c29ccf0851365cccb17f15e25e31ceb1755dc2bc429660a71a45089117930e4c99e718bc816e5ab4232d75064dc55e4990ba8b31d638a528e2193294de932cc8368369a526422cb507d0712d5756c41d4664992ee2559d344bd))
(br 151
(k 8 14 0x16e09b2dcd11c615e0af12e688a72dc15e5b8bd16a28ce35dc1c65b8a532417a3326a96e05a9da538af05195e26628c5dcb52ca5397a0ccae69984a8c784aac64d9712d4b738c266559ce60866c5bcbf95660829c71b36bb868ad6638608d88891973047185eae6ba838d7758ccb08904b96e2ac9b17907daea61c28a5d495324b738c304559a217a2dccb1991825ac3456f0951993457531ceb1871752de08b29d8765c1565388b196b98ba842ae65dc156bbac61321223426bcb51d64289d8ab5dd8738c122558559c62dc2e2c39634ec16eba9961a30bd5c4bcb0e58c20d6f0f35cc8b344cf)
(br 172
(br 204
(k 6 9 0x38c68afe6f4c10c132c34430468af637ac399e3463ec1363eca361c1ce77a66c985284a8993242dc9d11f1475fc1a2c399e60861cc12f65d42dd6b2f4eb)
(k 8 14 0x678c71792f56306796a2f42f4d5182bd82d4d10b53040cf265793422eece97a177674b89aac3833cd09770bcb3ede851833cbd3045b8c93ac13268b223aa2dab88765792e25e96ac39630b89aa33c6488b96b31e31ec98d60bd18f355bd17761c5dd1b0af23e30e6798f304a35eda50428af2d42d45792a294264579a22e65dcb89aa099254428b59aa344d351468c15ec39931771a161ccf2d41c6173684d11365ab1e19319e63cb518f30e5e82d58731e6894612a0d71924a9712d43424a8b314a2d4d15141aa4b84a99e1a1344a50684c7344c11a11b5342ea871895182182688cf6b4b50344cb19e11e71a8e1825dc719565eb3e0d71ad33c951820cf2d5710b513616a7197a19e19e5a9921462f4608d68c3baa2f4d296a6886087197a1e614a6784c97a68b7a28e2e6798b719e659d62d619e0a338cbd0294cf28cd16f435ad299756c69465dc90dd997784f8b5abb8768fb2f268d935ed75))
(br 186
(br 67
(k 8 14 0x75876baa4a822c2aca9b263cca50af254294b7193274d1068b3e6a83ccb316e2ee638638e730464864cc89a25c4d51ad2e23445cc66ca3b264599e0bd1422a64a99e12a688b79927596a06b5bb2ac3bcfb5dc14618e799a21de649d633619b6fc769872ac29c638c91c67598228e31ec38d7aa628e54d790cbb1ed191b04596acd99ee982d4a909d1d516e5a9a20c71873ace313616a6c4b89a25e86899f355bd0d5067ae2768b58bbb2e204b996a09b19eb997a38c0fa6085b96a2ee3ac9d025d1f326a38a38ef5dc5b8a399e5acbd344cb)
(br 74
(k 8 16 0x31e3fa2dc5e9a308cb46ea953684685c91530cf1d664d8f5e417a31e5ddd96c419e3891918f0a63d8a70712f5a16b467c14e6fdad2ae6786797a346d78d69b10cf6858f624b53321d62d4ea87546896e2f2344528a10eb3aa3449931c22e54cc7baa33cb51540d163dd56259104d9ce3cccd8bf993147624678f31b166c65c192ce864baad08eab12bb851ceb2b6bcb5a3261b12f2a38f33ac3eda119366d990eb2f21a2c88bcb32a982f4eb0d5b42645a31a15e42ae4d99366c0eb2dd473ed8f74c2a652863cc90f3344eb193304346c999e22e1bf744cc9910528c133db163c37ec7b36332192305b15f46c460868b22a9b5e1b1322a3867afa54d5b1dd35a376344d6b12192345915dd7b)
(k 7 13 0x19e10233c33d1918232cb509b32439c2d4cf0a530465ae62e2664d50cb15326cbd05a99233c528c117b04db1ec38fb06597351d790c92acbd38c2f6678970c90712ae678b70d89a11c440baa18203e8de38a8e2ac4097a5a8ed0c922e0de47c6399e18e3ec4b96e2f622c718b72f4a50c10892dc1dc3e88964c5148b35415639d93274d1)))
(k 6 10 0x35c738cf18e324c38758cf6643546b8b79ce4d8bd94517b46c2bdbd0b7b7a64c8b02dca516ad29bd61c0ba528d56643549d3442642bc6785eccf46cb5177254344678c9294e3))))))
(br 162
(br 105
(k 7 12 0x32216b2ad9b0658568cb2c4a70a716b1ecb754c32c14e588bc99a3440da5895acd8539731a2b5aca0ad2ac689171574ec5656b2cc2c45b8d51652422f25889faa65692e0e3264b98a70b98b99324a85b99a2a57933c0ad324931da2b2738cf1591a22b42bc67a421a26696e13216e5696b2c55b)
(br 159
(k 8 16 0x2b60d15e4c0ab259c59cac8b297f0ab5dcb8a2e16e16e668e704a8c59567197132e678cb192bc8598ad15e136122ad84b9965b8ac95b39c244ab0b39565bca7345911931175fcc0863c6458b18b32d535d42a6c8ade1965955b2ced785e468aca1db5dd592e2d28ba852aca0a96e425ecb99f5947a42add75dc5958f5e4334ed1ab2e25dd675cc32c6b81626585599253ae6b58568688af14e12f29c29cab3b4cb0174b52d679853a2e6b8ac95b39c2b65e4b397122c3d8ab0439a2658658d11da15632c76aceb9826465aa65645e42ad7559ca733d9b)
(br 186
(k 8 14 0x2d42accd05ab524a8d495a0eb6a463cecb62b986798f6d45f4d083351709533c6c5736a4dab5e36664d7906757d484674dab5adc82d4569520c79aaea92a2f63ec5ab5a1d635231ed0b5e35e679a28c8768af19235429cd106894e22e71855b2e638689ce192658718d51a232c45cd71cec9808f31d176bc73ab604bab62ce65c539162ad1717168c2d4cbaf22f254822c9715667c56d793445e57333d9b18f2e20448a56bd8f3441563eca50324e318e354fb0d132d771711a22f21da689962f25599eb3833d7d09096e3ae684d10d7a4267aee242cd8e756c2b416a2ac5bb7e68831e8c9a2d88484cf45c56c5cceb0d133d7954d91)
(k 8 15 0x7195a0e32941ecb30ef2ac5b85995a648589ae1d62dcad8b315a668b986bc39c9156c5cd93604b89aa2e60f62ac358b345c7699e0bc9626783cc5b864cc6ace5bccf194b505ab36644d115a3542dc17d322eb8cfb36b3877ade336b999e0645535e432632ace2e66899e4b8b28558bfae6b58678b754ceb0cf2cc0cf245d716f1ae45c659f666d5b6ac8b0d1068aee978bb9171a26684ecb30719561a27d8cb5dc45c6fc971ab0914ec658d0af612255af22eeb999eb388b86a8b314ebb8bb94a2422ee4a8bb8cdaf66897333c3b47d9710711c5264d164d59089166b58322bb9da1a24ecfb0cf0ed1f65bb5e3226bcbea2e2b27396b56caf))))
(br 172
(br 186
(br 185
(k 6 10 0x6092f23e1f6e985999622e61cbcaf616a1a2558bc9961da17a12a68af2bd99e2f651c738cf1650b533e5597b45c4857905a956c3b26197342798cb88fb42a38d0aa61a15e58f18f5acc98678ef72ceb)
(br 140
(k 6 9 0x1ad17b61c950d696a40832ed499b2d42dcfb18f5ac33d875c465cc7825ccf8fadc86ab3a25429467ccf182cd85197b61cd1)
(br 205
(k 8 12 0x8f89fb2e136ad812ecb936608cf0d19872ee60993073ada242698bd56c1967e8bd0e72d53f15b0973049f9362f261ccf6a417a978d48b6af6121254b696a6758705b4b533c2f4c16fc16a67895182294ed0bd97a35aad8294bd8cf2f5935e4e315b13f0bdb264fd797942bc2424b97a342528c993f0976a45e8bc99e5a8fa35a68407133cb52f625cb2b524a82549714a29cabb3a0b5254ab99d30461c68c5e99e2ee116678e329439c67ab608f21cc15b4d1)
(k 8 14 0x65d2f5ec3458f17b2b6cf8718b8b3a1a34bccf85e9ded48dd8ef5b57707d92a3b467cb5039d770cbae2758cf2d4648c119a242346b894a3b24ab6a2caceafa0cd0d32f467b2e35a3424a85e866b7afe9c61212f4372ad9a15ec17a3e96a6886b49f86899e3adbd0e29a21a26784b8c119e5e8fa3aa4846fc192eab4217abbaf613f754b5255a90d10519216f4bd1a6ce8908c789096a3acd107396a376bb8d126c3043049096a294e30e70d51a26b57717733d7b5b587))))
(br 106
(k 8 13 0x4d8c89a2cc8bb8dab2e1660d15dd6d644116644d133c39c4cc7d92e1a267a32c68d491909b5dc39a326d48bb993345d55b5870b897726cc8814ab68458bba36cdb1a688304578cf9772acd117746ccb89b61c5c4bf87daee5ad1967430e5ac4c8fb266c08c78eaaeecc8daadab98b891f1de32c15e328bd17313325ccb65c61c6656b2da6b8c996619e5dc3044ccb35cda90659da25e7d87dae617135cb68bd921285871dc1aec3847a663ec2e65bad68c8798c9a5e25e2bd7717756c2e25aa7e4d88d89f99361c1acb8ab632eb182dd3f5ac0bd2ac2424b95e3a8ce96e5b5770cf11b16d665930c11d4644b696ebd85dced24264d73345a5)
(br 178
(k 7 11 0x265812d4950fd6645285dd991735acc908bb32668664fb3045ac4bc38d172d627ebcb4a0c730423cd31962f22f6d298d33d190bcaf6b997a31a17b6f4cc8c9b1a388155bd19d332528c8b1a31a1b49526433a12a4baee5ecb6973304d1)
(k 8 14 0x33460ae66f4cd9916746057d31a1815f4b50bd1923345e464caf3226f45e475b0e1ae32c689cd27433d1b0bd9d636a5cd935f433661d8d0cf4856d27e5ab8a17a2426484299a1c62e2638d730417a6648b2b66785dd9d2da68819e3b4c39c6b680d660ada688648e319a3442dad0b8abc8678ed0e31f5b55ec16e688cc98e13217933ce305b9326897a16e31c2e22f4e316d3448f3045e4c91cc33a668678cc99a428c91a209114e689710cf664996442f639a908645e53b2d6971194324718cf0b999e3b26b49097138c8507135c1a938cb9ae2608fa07707d38cb9ae2da864838ccb2f4638d70bd33c2cc758c3a7e2e667b8a30e19ec98c9ae66b438cbd3042bc33d874856d16d17b30e4fc68cc11c4d12d5a5))))
(br 178
(br 181
(k 7 12 0x322ba95b0b18af2eabb94a2ea334b99660c72dcc13446b87795b1826982f4578538c932c7986588fae65b9a2336344b99ae12269a7e2ea1ae8c97d0d71965d57309fae60b75cdbb05bae6ba99a2fa978558b70951626b8c719932c6645599a1e65d4d1644eb)
(br 139
(k 8 15 0x16318219d5cccf21425ed2b7a27e69829cc108f14e3364a8c89665cc29cb133c1566798e27e146679a20c12c4d70cf2b625e59c6b82accf23d930bd99ecf8c98b52e667d3f2ddd70bf96e5cc31c16eba93f15e68866d3f35ca517f2ea59cb30cda362ce5cc8b0d12ac6449316732232610a52ae65b99ee28b38978ceaea35c688cd6943cc304e319a27e6b8d35cc2f6b999e19e37633e5385399e668c68cf59c4fc6c4a51b533c5c59d18b5e57566c35c31673aee1ae588cd977334334a508b08f46ccf6458f04bcad39c6784a9ae34c1523624a86995aba99f0c74bc35c2a4a733cc10b714a12a678ad3357d)
(br 125
(k 6 10 0xc886bace0d12acc78638ef0ab2bcc95dc64456d670758ba9a2b78df88716228caf06895eb3aee5b85ccb7016a52b265b8af0d2aeabb9a22ee0ba92a5b9d612a608bb94e2bcc90b732d2f)
(k 8 15 0x6342e2332cea3209f97b3259b6a4294cb8a30f316e4a851879b3e56b22ba8146678f366c2d5910d49915d4cc92a1e62eabb95ab38799913341d6ba9a54bc3cc734ce87986096e6682ad7767d730979b3674c786f4668a512ace8cf66d750c697525466864c47a7e1b45696a27e23cc996329415aba8cd1752959905a9d66bc1b452aeec7b22d88332d8ac61fac082f5b11916042f42f456867a5e4c8cd12f11652b3234a33452866b3268b2625e322bb9d633e59d5b0eb99b31e1a263ccdaf6cc8d312f3365e95b5d40ab75d2f1bf0d365d531d769c6c5771c31996acddb1e3224bccf87edb15dcba83acddb320a57457563d731d71915dda50fd0b117333c68b2217333d9f0eb9fa19ecf99a2ee3cd6766d3f0cf1625f4ba9a56f579))))
(k 8 14 0x163058b220cf3f521694336e9871af6b38b184599e19633caf38a15ed2833c57ab6c3833c33ce33f4694c12c42e2ad9a12d6236e2b221c619e3364ece36d5672d431ec99ad3322f43b4b58ea8a38d13425ada556c5ad636442b4c887549d0a998f64cbbb1a6898759cd518f2ee28e15ab58448a30d52741f6518568a354c28d6729451c5bd5331e5a9a228e54dd51172d65dc342294cf54c6bc7597763d2164406a5ad392fdaee1a96b4c4a8e16eb5ab6c38a98e28ed33c2f2a9b1e2a631276833dbf3463058f1bf51daf0295212244d859c2f52133c609c60164a310e174b533c28c2accf242529a2d0855da95dc28e67c344cf28c16a6796b48435aa3962adb3631e51c5ac5ada10cf45d535cd75)))))
(br 162
(br 173
(br 171
(k 6 11 0xd1af2047a42568d530c2fa909da36234611933c5fa2e2aa76baa16a67432eaab425f4355813725e43b4186568b166c2b57d17d2d5a9485750ce9773062aad08675d1342cd8b9b2aba866d75594d1)
(br 106
(br 181
(k 7 12 0x1732fc6386393e30cd0b0a0b148428458b0a0732fc9506f132598af34c5d4578bf34434c16635c9506b12a12a1ac61b92ac87d8d760c58b0a302335c11810b76742be5ccb311e18677b0a33a66cba95a908f633a34c33ac0a422b268827da119617e13e778aa9963ed5919d60c6056761491)
(k 8 14 0x2b26447b12216e37669491166c2b5630a9f8d695907dab228d8515925445d210d103459d0d16b55919d0956b490b02d58bb890b4230ccd87dab24fd852441da908caa7ed7afe1696140d75fc59b0a9fb0630a14714a3b468468afec2b063225a45fd816bc0715fd8512a48429448497344912bc69826c528a39662dd2115a0b3173675211a92324a82bc568d628c5f89534422e2d25cc7db62a38294fb0a530d5919b6842fced615830649f612a16e8b8c375451c5b85b9bb1666851718615f565a36146ecd69da15a16635e6b89b15a8b83e84d9322845698632276a423d85682bced614242568909426189534d75))
(k 8 14 0x9f16e1865f93f0ad2bc2fcd30ad2c422c2bc5699d4849f8769a6344cd0b70f617e678684b715e33daf0678ca1eca90650f642c588d199e30dad0b73441a25b8c91865682b42f2568af1ec1ecb5484689853b40ed16e9095a2c4d30569a266aea024452b0a08b5e45992a678c70cf38cb106147915e6381b44a98e7195a1462fc28c54baa1462b4e687d33ad699219d2ca15ebe82ccc31daba90216b2d2458d795e5e41ed7d7045d44a82ccc32b5ad334fd)))
(br 140
(br 171
(k 5 10 0x4a8ad5e4ba83acd4aea0b72545f9835e4668baab217b5fda134433d67)
(br 121
(k 7 11 0x5542fe658689660d15647b86a9626bad616a31e33ccb0ceaf232a30abcaea0f763d6b5cc15a538b506792a16e32c8714668a3ea982946b96e2d42ea6896b2cc5786b98631c2cc2cdaf0970d722d833542e6688b314e1a25e57533d67)
(k 8 16 0xa91a25b8ab2d458817954cb72aa57cb50b996ab582a4b530d750b9859ad65b97f2b45a44fd9f0c29a630ab9ab21d16158313f306b385ccb592a1676849f8aa9676bcc19a22be376a99590d163c5ccd30b99a6b5857cd12e65ad83615750aca7e0bf3442dc951af17e17ec1b0a38822c5794a30ab49750b12b2156b3a7edd8c28c2aaad285d55518557cac96763d7f35422e678a717e30c22c3a88532c27e2d6ba8af2545cc59c3ec956bc2ac588af9592ccb58c360d8535412a6792209533c2d6b395916b05ad672cc25cbf60d85354990c30bfad22ce60c589750971664a96b614d528412a6785a4952ea2be564b58c1acec29aa52833d792a45682ced5afa2d6b4845cb592aba979334fd)))
(br 143
(k 8 13 0x216bb8b705b8af9ee2cc5793f5fc15e28d7f3444fc578d364cd515732c33c0b75dcfb0dd97e0bd966af9f6c28b50a395f13c2ad83146136ab9a26a84b97b1472ac1a26a86896a6785aa160d11f63b57b57c32a68868af215ac2aa665aea19e324b29570b70ab8d39752aeb9962678b3992bc861451d753546155f3ec15a2ee54cbf32c5786596e0a5614c70a933c2a4c90812d25e4cd3b4fd0b985cd935e41b15d4a53456517916a16668b060559662dcd105ed752e66794e1566a8c28cd9a265ace0d714e588cd05b8cd5e4ad0cb15a7682f26b8cd1aa4d97315a5a86588b0cb0952dd750b72b42dcab1a668aa60bc868ae6d7868b425dd7555cf3)
(br 179
(br 171
(k 3 4 0xcd98b0d15eccf)
(br 106
(k 8 13 0xa50c288930ca116a0da568af0c9a165cc658fb27659818f5d46b644d10368955a45d4cf1954fc4fd731ab30a1de3ed2f0655856ac68b3a31e7b8bf95e32a21632d532f668c25cfb5d5af068b42b589e0c8966c985f8ef166bb8c8a7e5a427e5f8b30bf92f645ab052956578f70b35ec25c2fc8b1ee7d96b615830af1550bf1963459d5dc22c22cab1862dc57814a558b72fcf70871ee7d8b5996c28c28bf0d1674cf1855a416b32d850cb32a674d14fc91)
(br 126
(k 7 11 0x4fc870588b731ce305b9965f8c30c98cd97b326bc8a709514eba962678d716b1ad6ac35c810bf96b6d571067afa4fcb497925430c2cc44b064ecb58599795ecaf1a135a0ca2b57112a0a5254b594eba99a0cb2046b4d70652a42a46b46533cc9)
(k 8 15 0xc29770539562e62b4b74fc087344b58a72dc2d24fcb710e1a25596a0b52ee6899216a618cd08727e25c558c33b5750c6876aee2c4b50ed214cf066d7727eb5afe19e19e558bf04597e38cb702448b33c9918512e5dcad1961c61963441da29442b8a29ccf22dbd19d1692b45285392e356294356ce8a7306bb852b266884eccd9c60855e4cb33caf0cb0d13241f65dcd114e3167194a0c729585064996b486acb703b4b521c5599630c32cc925c25ccd8caae62ac3165c4b996a344549961a2bd8ca97b2a668cb98b9b3616a558214ed32ca733d7502b45390e658b70b598b0e35ccb705acb9b565b9966887784a9c635215ac88658af14ace9a2648cb8cab162f262dab3261794eda30c9316b983258b32c5cc2d4cb66c2e6cd94e67a7e9782ea53ae6162c28b98568cf0ad29ced32c2cccd0cb0a52ee2ea5994e1732ea45859b26674cf0ad1969f9a20d11c42d4529322e634432ca91855ad7535cf3))))
(br 106
(k 8 14 0xc325c5a857d752cc48426d851a25785ada106b5733dc5ed755a40f74cc57d8b2f64ed7f04499616e4da5e316362b997b5d5af13c2e2b582bd6b61430a2bd6b5cc22c5c5730772bc2bc909362d67b87b8599161ee22cb70c30a15acaf6157f17f15f68c7d89b16b65c3e2c2ae6ba8f615e32ab996f2d2177644d084aad215e68afe3425a56b05cd2f3225645ccbf0bf2b2b5b560af1566583bd6b2e654cbf0bf1f65b9eec29221a25c4d0aae1de26c25cfb05baa655c6796b2fc12a2656b2ccd3)
(k 8 15 0x5b88719eba8c90c315e3dc3b426cb70eb28430cb316b142bb8cf5d41ee5b8d199e4296a1a2214ba99a19e13214a578448c5b2232d753443442ac5b9c63bc5d45297e1ab0f64a8a526c6587789b07b96e718cb1752fc8517714a539921ee2d62843245e4d117733d8b0cf5cd751730cb1c4af1752643dc658c596f2e63dccf18b32e2fcb9aea19e5790a5a84487b8459962e85e4c90e317e29ccf214214af2ea66a5e19a16b16a16a659736c4d086897b5c57555c0769322b25e573152ba8b992a34cd1030cb35fc224ba9ae14ab999a2ea35c5e4baae60cf32c850ba97f22cd12d4f3))))))
(br 157
(br 170
(br 151
(k 8 13 0x9b0cc94a266609a25b8b49867d81aa99b321875fceb2ee10a16a28d670975dccf1b158c304bb867aceab8c586099a31626c5c57f3543057718731667ad25f810a759772fc136b49aa116668664bf34426c264eb30c65c6899e77816e34667b62b18be9632fe5c4bb9820c96bc5f85e85bb5e0f74cd993040856bc6bda31793125e9772d4342d18850bd5dc9116728ccf04499212a5e8c497e17957c2f57733ceb61c334c484d84dafe1923ec76aee6087d86791b163304b5179324855a4e3)
(k 8 18 0x17e63c3325fb3e3dc6656715b1ae5dc778bf33217e5dc2fda35a41f63626644cd692fc8515f1820ef3346b4df8e716e30cbf5a5a31691890c916e618b531e3b4cd05fad2c89361631636c4bf33ebbafe6a82fccf0bf58c346594d71de16e33c624c110a5fb32059afe6196906aac61aacc84f8c3304cd6ec59c7786a84c8b89da1711bcd11712d4c11892e21d6cc93a3326997ecfaae18768c17b33cb51922f40c491e214cf2d45799a718678cd1ae6881265dccd2d46bb2e1ae4d866afe05a99a719663bc0d55fd692be2d2b5816abfb620bd38d6958c214b88cfb46ab97e3320d755c2d58768417e15e2fce31ae5a8c35a56746c1572d4cf1aa1a265ccd1361a232e5acf70608ab99ecc96908cad255cb559c5fcb296b0b559cab826d7f5a4cd35cf3))
(br 182
(k 7 12 0x35d6b17e1533f4b5b061572940cf66d571c531e3ecca8ab9dab49aa02c51b35c60aae2ae6782fd57354b511b06b8bf1866aaae1c635cb554d67157594604322d29aa0e73242425a96535c1665a99e11e59cc89aa7e87e8d5242c48655631653046952155d5b)
(k 8 16 0x3760ed186a997ece9aa0dd8bf674d555c1926ede517e2ae1122d42bd210b528c33cb13f455cbf0e70ef1da324484b726c55c2c56b2fcd56955b0bf37638c46d570c883d98325412ad7b3a7e84a99d1a659d5756c64454cabacec58ab8b1ab6bcb2a02d4cf3f43356b56c59c30d9d1f65ac6545b96b2ce675a30f32d6c88799572d6c59aa2aebc806b8b72c45fb9ad299d354112675a53346946a96abfa321a2030d874bc674c16bd532d62ce2fc3223286695a06ba42c38cd186ce8778d75acd49faad84bd8727e56d790b5823cad30cd318234466d6755c61cbb8ca98756c7d85f9675acbcb161571c624255cd71572cebe85fad6ad8ad9a2bf83cd6716755cbf8b38fd56c35d6b46565)))
(br 159
(br 173
(br 178
(k 7 12 0x2b217eb58ad16b33433c334b73441952fcb98ad2d62da5896e33cb5035d6916d17a75ad62da254b530415e14a324bf05a9825b9c613e658489a62d60952d4b702e8952da5a8992c4d71912ea091644ba8952d46695933d1b1790bf644b38b38d70b517a5b833d172f2668614b72c5d70b38668b122d7916a648b68d48deaf25e8deb0aac83246697e1852dcd75acfd)
(br 172
(k 8 11 0x608d39911172f4fd1d51935c464c64d6d2f41ac5885e96d2fd1b2d41172f4fd6742fc6b85f96a16a68ad60910ed5a51b069cb10bf2f44a99e35c2f4cb3f58518716d30a30ec8a360fd61d930c29da3459d085b0ebf8c288f99d30a5fad66a868d5f33661c0bf5b4b516d32cc299d67c13e6586596e7586a4bc99d57c12a588b59aac28254b566c5ac17ecdaf25e85b4b111f2f42f2614bd33ade86b8bd2d5873f433a8b88b9a36145b4b50b561c6756b5a575)
(br 180
(k 8 14 0xbc9171dac2860cfd1aa5ad950b50d698338cc91791926b8bd0b53042ccb58d70c926c769aa1da69aea2360cf19235460cd746d171472da3242f4d505b8cba8e6b85d4d716d2dce314732d1b2d419e2f4718cb5e4324678b69965a9fa1172ea34a6aa8e6157f069aea35c6a85bb2a2b42dc69b0ab59621fa1928d85e8952dc2542dcd717a46c5b47e97533c46cba9892fe42c244cf32c5d4ca96d354b50b71a62d42dcd719534a316c299d3556b08f0d1b120bd0ad69cd55d4b706ab06bf8679a114a324c18648b135c294695a11922ccd546c34a674599aab5a2e34e654c184a8ce98535457ccb5d433c2ceb19aa306dd84f996c486aafe2eab59da5f83b41425a9cd0b545d892f228ebf876b3ad2867571654346e69713826756b0569aa3226751717316a5b8a399617a16a16e5e996bc8ce9da1a36756b5d4cd)
(k 6 9 0xd519e34a0d56956b0a3b4a1aab59fa588b58b58ea9ad17a5a87eaf258aea2d60c11aa3b5a70fd1aa32acf8b55ac5ad9d6943445a83b4b59962dceb0a916a1aac28458b52f4fd5d4bf))))
(br 179
(k 7 12 0x14a5ac35c5f83165f9da68ccb1a26a8b50b50e29fabc8d15945ccd18cf8cfb7eb5aea33616a6158b5a435446c659a21aab5866cc3aca3cc326ce85596d196b59aa236c2b3e19b35446c85b0e0779aa32d855ac614539912d65e5653f40ed46d855a45b4d69b52d559)
(k 8 14 0xca99d5e41eea38cd3060b532c698cd5e56b1791792dc5accb179614332bcb1657d750d55fc18b2c4cf0ba99e3165896a16b2d4c11530688b52dd7528e16a1eebaad6658b585c4b50d75acb115f1532d4b597e6aada3465fc3bc6d57f30ab58d29851a35acbf87eaeabcab22d630a0bc9d6668b999e1926b9fa2d65b8bc83b5636145882b579334cb5a45e47e9750668fd5e4bab221a26156b0b71fa1aeb5ae603357534d791ae3b419e16a6baf217e16e679da7e867d730b735cc2ad60fd15a1166686796abc8669da17e6156b32d690665750d73f57917514a7685cd9f0cb6456b5b55305a4758d15d47eb0a1e6c3833c6b9fa1e6ce8b716332d79179336336d19875fc065aeabc9a534432cbf0bd06aae25f9995b4354344ef6156b5651f)))
(br 163
(br 170
(br 106
(br 185
(k 7 12 0x1856c46c5750909752cd9905d4b4ad6658950b4996508ab890ad65d4b30b3089087254b73ec85055b0e5a45a4fb05ead265aee0c30cb3345ecb4ab2bf8bf877996908b4ad61f632d2f68c14655c6c4b51855ed753263351f)
(br 104
(k 7 14 0x294b72ae2ae56cb515731c32cc78c95ec37ebd966ba89d06088b3263225289d199322449461f63bd2f17b565a509d17f1ae2eaad96a2b652a421882ccab8c71895ed751a15645d5210ba9595ec5ec91175225a509132c15b294af0a52dc59852aeac88d20ef23e3ec56c9096b2cd751990c12b60fa59aeabd85dc9732cbd)
(k 8 15 0x28c598da19a4a832c5b9f61f6334b30cd35c8fb3223e2f67daea2f60c75fcd187bad66b82957b0a55acad9de2f68f84a8d717a11e61821c4e92a5b9f60d19422f5690970913dc3dcaf242bd83b93a658ac89087dab2bf96b2cc196bf866c8f07b35c28ccb0952f55b0659da362b5a3e1ae30c5e8ad97b31c32cb73ec47c56d1717b3ec5ec32d6b6c4b35d40872dc3dcba9566586584a96e7d868cf714631cd71752cc8961423c4846b86999647ca10af2545d4b596614a19e23e578ad986508619f616a6b85a84b97a2bc2bccd32c650bfab61ad56c66d85326ba83bc59afe19a6591b2ae64d7b0ed1f6bb8ee1994bc2cc951993348965c37abd85ecadafe2d2665891990cb2f56b33519)))
(br 141
(k 7 11 0x5d4cc912304cb30a18556c659a62ea12f32c59b2e17ac299e30a19a6146f32e6b832ebb9961772dcfb1ae0cf5dc66ab608f30c35c4796e2b267865a5ed19a2065ccf215870cbaea67c10a678b761d5b0c90c95d57f1b130e12ab4857b26bb82ee9785a9693362ee5b4b4bc667b0e5fda30cfab62be32e6790a5dc33667b465fc5fcaf5ece3)
(br 151
(k 7 13 0xab5d4c39776bc16eb79f61f653861d691f65d4bbb2e1920b738cc1186344539a318ebf8558e330a344ef05e4855a465d572fe5dc31d7532c2dcc287d9a332c5dc7d87d94ecb82f4cd1a210a649deb58d1868c55b36678c1060b46658658334f719eb4814e688cd1de558c299ec3aee0bd15e32c5b9821f63bcc90558cb38ccd0a70892ac66ce317532ccf21573)
(k 8 14 0x6385b9f66885e8d356ccb8d72e62322246897b33435cf70f71912d45e8464b997a1826899a2e668c65c8530a10ab4a4218f1b15dcd111f6ec2ee688619f61467685a4679c63443b5855e43b4688c33357b0c32422426884f8c3336518618d13355b0cf1792421dac28c2b6217a33c3acfb0eb06797a518b56c48573d730c29da2d46688f97a0eb2f431d21199335970665b1242615cf5cc30c47c872ee2dc334c73456b5d4cb0c499a08fae65b8b59732f690b32242698b995b09f32c47d7b3042eebd95b05ad99312e791f2f6b98ad9971775ec5e433c855cccb5d557))))
(br 172
(k 8 16 0x2f67d8cb1ae0d55fc5fcd70cb0d5182bf8529aec28528c998533d793f42d2b68b9b4a2c6bdaae0cb0c2af247b4a35c17b346bcb4ac9816934cc119633d850e317a5a8609a28d84a8d73260fb18335c4a8b361468a366a81da6a82ccd53ec688d70599f6658fd6157f0951ae0d56b4688d297a7d87dbca1833b445cd717306a9421465e85e94a2c5a52c67d8d10d12cd851971ad6fc3543b4284d517a2cc589f6c29170c291e38c354d761c61c658d53456d11b18519b2f4cb05e8b13f466c66ccf32ce30679963bd730b5061b7233ccb18e68af2baab604e9bd5ed8530e1853b465c66cc38d28b35ed852e67d866cc3af65cc28d5b3445e458c3ec68af6c287d8d1336ad8bcb2e65aea1730bd5e42f5a95d42944a8d70990c716e7d82dcfb30ebf9aa0d55d4cb61435c6a97512a12a35c254cf6142325a876b0a65b4e7e8bc9a31633325d57b55d1f)
(br 182
(k 8 15 0x2d47d96b31c5ac568b5b0a54ccb06786785e9c65a9fa0e32d45e9822d2568704608da2a4a50659a635c5e4cf05496a0c90d7164b5152ea8d685ab725e4bd56d7503e8778ad1962cd692ea604bd07b08b1f46d08b664d50d50779aa38c659fa306bf975614b10b52d655c1855acd715733c2d4cb47c38c679750cf32c85185187166b49911855d4d5169302236c888d96b61c69cb59570c319638c27d8716e30e67a36cf866c54aa62f4688d48a930e30e5e8bc9a2bd87d85ab0e23eb986590a19e3bd9b07d9a26ab5a17a1730fb66cc38c26a86b8fb345855d55b28c614f7)
(k 8 19 0x32466856af20669faca867aeab9816eba94e35d8517530417a2b5750508a30bd2c4568438ad3b5756142c59119a658dd9ad1ad5cc0bd2b4cb6e46e5a11b137233667ccb095684e30d7baac880af2d5211625e4e69fa58c698c187e9628d85e9820c896a908b997abab4a0bd1bd484ba89565c39ad2ae62b4d51755f42e6548ba871a36d68c38ea9ad60c66b9a3aa6b59165446c2f22f2508852f42f4a51da18e5685e9aa0fb3546c4c116331c9517934d750d70d717f25cd523616633e4a91f305830214cb2b418e18e619421de4a8ad1660ed2846189132c6b9aa9086f460ad60c130ecf86ab067e865834c6a9f645db117930c694bcb72ba962c2ab6185182698c29ae15b33c38c2d4d760c2c595179179654cd3f416ad2aae0cd306ad8cfb0a0cd664c2afe34a30abfb222e61876157f6b46b4cc9911916159535519))))
(br 170
(br 121
(k 6 8 0xd51d61524f8508b5152b483345593e13e4b9826581165289d344a706f11e2d23ac60ad60c3b2e5fd6b27c6cce58458c366c3356b0c162c66c9b5bcd7)
(br 171
(k 6 10 0x62d2f31e1364bc68c2cd712fdb12ce0c48cbae256da51af33639c694bf685cf274694d08c17840bd32c2be59d930cb2424e9aa5986584884d90a32cd55a417e97857c2dd6b2fc2fcbd32ceb0538b997e9796730599)
(br 151
(k 8 15 0x18632c136665732ce136659aa31c3124589b19a1125f8c319219a324e30850214b7156c29f63bc664b797126cd50e33326394a18931e655730f72e2c98c9abe5acb789f19609b17e6a8d10439562e64d82dc21cab214f738c30a5e89d32d9905fade2e266461ace5adbd30408b2fc779aa30c28ce30428bf22ccd0b98ef354618649c64d8c585b8fb0cc9aa5f8e72141c6b98c326cc10c11aa32e5cc9b32c59cc75a41bd62cccae20c719677ad619962c65d6b16b30426d875a411e718c497e32ce39af57c346c386196b6657f09b5bceb)
(k 7 14 0x1962ccd50d53bc192778eb2fc18f32ad28758856657315617a16e4297e1ae04289d2e6c29bd66427c77b265983bc5cc9f64c6258756cd573c3ac35c30d5b1bc658215992fcc119915b3043045face6386b8c719a0bd73c2ac5b90a6585b8c3b1212e30c62430d5b78d171716cc56c85b3663c04eb7ec2b3256c6cd9357c1bd59c2fd216144845cda12cc312c3ab65a56b3557f))))
(k 7 11 0xd50cb1ae3bd932ae32ab5ada2b22d63266aadac281fa3558529442c634cead625d871912be196bb8c896b6156d0b595f5b45b58530419a38c798d71dec584b8c132c1962fcd532aabad2b38cd96d2d60d756461cc8ad65a5851696555b))))))))
(br 115
(br 161
(br 144
(br 170
(br 117
(k 7 12 0x3ec63cd70b78ba89d3ecb709710ac384e9466482e616699aea12ec39922742f42f58f0c797a4e9ae33c9905b93a13a31e5ba6613a1562c24bb0e0e6b98deaf64c98a11258423c4f9970d67d84fae613e63cb984788914727d6f4ccc10c10a31b313aac8c164c30595067b26bb860860b2617a23ca363cd1)
(k 8 15 0xb704c93a16e5a8a33242dc6495e1a21325a98e17f3ec4c8d12f4156c38354e345c13a6a8c915e2c6354e318a5a84d824cef2ac2acaf3442f45b85d997314fb25c1733144ccd508f3443bd772ac5c4bb97d1472eedd864d476ac9b0bbb165bcbb0d50d55dc5dcc91773457b2cc0b0ae65c4b717f17f61d590b51c6be8beade042ae627d930b52c2c38585875bd472ac2d463daf1931ac5fcd7956bd8cb871ac661c214bf84f8a363d7304997f18f5ec8f0bf855ae642a5ec983597d2e616ad0ade7d85bc6b1af1f6b99761bf35e37e558bb0df98777ccb9f65785d4fb5fc1dc5edaf32eb7aee6085dcb0861ce32d4bc91717718751cd12ac35438cc119734635e8b9791ec1eccd93231e326499a22b22eea3956bd84c8b52eccf))
(br 172
(k 7 11 0x18f0dfaf616d6958f304bf8304c795e66cbf8d29debb83041f664c9532476aea51465cc797f16132e6783058f2fe1c665ccf5dcb55f41a21562bd9b2f64b827c5842bd7725cfb0d516d2d46297f2acc10e29265d4584a38a391e3bcab33c7145eda503ecc909b35cbd1a2ba9d6c38315a536a354a282d5a12fe5985984cd755ec4d8fb3361564bb2612f6942da9787996aba87993e0fb27c214ab64c3ec5d4ab5fc65cbfaee6085d57f3ad73)
(br 171
(k 5 8 0x3b57b16a2f219e76a761722c25a8c12ec2cc9b0bd96626c4f85d9de5fd731972fe3bc3bc6b8b933d9b)
(br 176
(k 8 16 0x2f6628d50d792e5a86d48932463c3ec5b8d9956d798212e3059305a9f616e1264d98a5ec34cab3e451c5dd7b33c12a3662acc565463c1a2c797b325753ac15e4a8b716d0d32540d32546a45b8fb275770b73acc9aea648bb89992a5c87c86bcc919763c678b18d32de33cf96543e4c38c0aee5edb50c7aee2dc33cf95d45d5932d43020b73ac7cadeca87c83dade5ec75b1e1632deca863ca3b2a276da85796ed78d35dc1f23ad8f0b75dd6d3146546885bcb3195345770cf45cc985eccf61cd56443040bdb5eda9825dc7c96a2da1debb845d6d30ec798a05a98264c75b1e31e396759920c163c75b66ba82dc61d8f5dc0af2d5af28e1f62ed8f2de31ec99821a625e63c0f6c7ade629f20fb5dc5d87d98264835d8f1a2314eb655730328c92742645488b9a62745185d5af3047c8999724a8cb82f671847aea608c7192d7863cc164c1726484798235ccf18f18e2ec21c5c99e17669858cc726cf92d57d)
(k 7 12 0x30e30e5fc342cb9af33c0c16bcaf5cd95038c5caea32a6485a9a23159104b982625870c10e316626c5d96a1fa62ae6b68598da9a13041827cb12be8264cf05a9735c46c4caafa60816a6857d2e6608d30ed33c68aea16a16a344cf18161c5c4c13553d)))))
(br 186
(br 162
(k 8 13 0x8c867b360fb2a43e4b50bd9f66487d97216f36263d9115268aca2fe35abe8cd98e34c5f4cdb5e2fa66db919b2fac886ed9d1af0d1644dcaf635e1a2c8b6e66c69aeead84cd8f02145492a6482dcf90f95e4b51f60b72d4c79a2b2ae60bb0d533c2b44d9928b89e9da2d42544e9a20d163cbfb365cd57069992354b88724d897135e578b89a6254b504db1e564d10c89921c2325ad1975c4322bb8b33449d0708ed16ad8834dad0eb63c5ab421dab89520ac92a428684953844cc679aa1662a4d166555)
(br 126
(k 7 14 0x17317363c352bbab66440ea2e65a952192304304568c92a599028d8f3ec325792f56516555c2f45aae2040b1e5f4254a91921520cf182d792a5b4b575451c5ccbeb1e5b463c33c8b864a66be84ab2ad7b5a0fb26661cb9182b8828e4a96a324bd58435c27c4e8b9b32648ed18219e31c9513312a2da2545b4c10955ecc79f612a5b5871a55c43241827db4acc9aa099694194c92e65e82e6d49872542e6448815b4b896a12a1825c8b55f559)
(br 96
(br 90
(k 8 13 0x1662aa18e9e9615c45c8ad05ea5e2bc9f9c60b31c6b68ad3e45c4d70ab0ab2244fc3ed2f24c24c24cab09716d24caf1ac63c8734410e448564e31ac1ac5188705dd551ac7d9266886796f0d163d610fb19b6a46a5591a235e3ac6bc7b5845644ccc3ac25e8c49a1554951b50cf584b69f20d292e6255515a5f4b0ae2c9809761cb9ada2545f4b9b6aac838d6d15aad8d89590fb63c34d950d78ad1c57d1955b56104f8ee09712628c5b8ee688638772542f43b89991215676cd8ae610e64cd12cc14657858c59956978d78fb2b62663d92a718b09aeaab5a2c62c6b88ad9a22c65e96513d55c38c5fda956466cac98f5b45643ec75b1e6d463cad28e0f915438afab083780f637a7a18e71ae21c64a89e8e32f427ab88559c65644a8bd2141bc5b9a21b563c72d712fa51d615548f)
(br 178
(k 5 8 0xd88c79f60c73ec2dcc79a28c8b99922f6176c78931f632463cd12b4254bd)
(k 8 14 0x1771552de2e2ad98e31e31ed7a6631e0eebb88b8ad8d1ade7d8ab31c146b085e8ed555b10c9aaa31eac8b7ab69987d96d0b314212a6497a3b4eb27c1765184a95905eaaa584a33ec2c251b621766bcb082ed552f428c554bb5b464c5ccbb18f5dd590d1142332b6956998aa8bd0c9aaa6883ec64cd1554b992a1a2b09d60c49a2aa8bbb0e66c66d3356dd30464b993e3b423cd13accd823da31555c55b16f2ed5706a8fb31c7582aab89aa9986aaae1a655c6a9a20d1564ed0266ac91232e68c8b98b30eb0aaa2b26897a2fa55cad6f41da0ad2bcd11d43b4b890a18e4e82bc6788f344d50aab1e5e83aafa18f5c426671b3213a688aa8aab1e5e8c7afeac82c24785788f5558f0cdab251cad863aaabf8718d533ca315b0b997aac8cc9471331af6258f193332ac86bd895dc3ac28e5eab617a1e6b9b5ed8aaa15523d5718722e35e2f577584951591423322f468b4a5f42b24a8ad324345634bd7b)))
(br 84
(k 8 15 0x5ccab833d632d4c38aba321f23ac18f3b55733d7d0768d118912f684b55cd6d0c394633605ab36d1afa17d5ed474f55b03ad8f1728c8bc875ae63ecc9036a7c9b36c5732d4384648ad1b105cdb163db52d57d5941c2328d117a31e2f4b68679a60f95bc978176c796667ae631e16e6898718734daf2d434c07b21ccf2b44e82b5a31724a84e86792a31e15a6796a70afa4645f43d8bb1f612a758bb867ae64bc68d7d2d41d6146c9ae618f3ac51b0e12a19e51833ca32d57d0eb4bdd90b317d4bc0aa344b5157254a3684c95842646885b8d88893121a63dab62ee4b88b9332cc3b42dcc91ae344eb0991ae23ccf2545dc2acd11d62647682a8b992a2d4c921c3243245d9d62da6385d8eb33d2f03ad8f21cbd0ab9770f64a8648ca2f435c136584c92d4254c70c73b42d46489916e6885a8d11da67823c9b2f45528d55)
(br 60
(k 7 11 0x11e6849f8bdada1ad5dcbe8beae2ad8cd8868d32dac38da8bda1abe864cb31d6b98daae2ac8c98d99d6684c7863ce15f42cc568be8ad31cb684a9a67c8d89874346bd715845f4478f92e2ab823c639f20953e4d31ae32565)
(br 192
(k 7 13 0x649591611920cf564564c70eb2ca708ac99215b18f64cc935a35e44ac2ea92a06556330e449aa193584c906aaeead9571875650d1af30e5f57117716f56c51cacb0e136b98b998f584bd06992a5e42256104398e568638d35b4f9)
(br 48
(k 7 15 0x1590f62ec1ec8f08f2ac2aad78c5828d552e20f62f5592c2bd8354bd1a655b261b364d91064b26be9660bd2fa438d3026c876bc62463c872f433cd35542c23455528c34c5e833dbb21c3ed6158c2aa4daae322b286b4cd9a332ec78dd99733cbfab2bb8bb8326aa831b0e57b7e2aab78aa8a3b622e2beafe2aa58451d3d10ed7868d7d2ca1a6bbb2210e33c5197f66d5b0bc92a2c234cb1b6a7c8b899b2b60cabaa6c5911735e5651e15653f)
(k 8 15 0x5786a9122de6885e8c792a1361f43b84a9466482f58f35c2aa978aa95723cb29a2758438578d16fc1a2d6adead86ed592de1bb564bb055ade38c254bb58c66d5b4fc434434e30ab05523cd108f2f456c5d9ae678c79911ad322b08b0b6a0d7b1e4397d2ca569f204f9924a8d11421922ae688a125c26c21c4ab5e5bc6957f56c1ec1f4d70d11424799e0518fa3224a8750bbaaa248b73441942e86485d1b4564952e4324810b318e33c3a94206517255cd50ea205710c4644c39f2e48598f30852e46889b15b17a47825c952dc5ec35ecd87b06b1361ed470bd17c28ccf09510e4bab62f62f63883eab65984a8a35dcaf08f1661326d4f92b62b60ab23ccf66cd3063cd358c56cd117a1733acad84d8c966d654fdb1))))))))
(br 158
(k 8 19 0x68ab22aa3b57317b55c654c79715bc2b468863d3f19e5aaca1595ec2b4578569a6be8c8adeada8a0ad92a22eb0957654284bd0da694376d78609660d8982d7ac60759826b5af58409fb623059b56c3056134c2f6ad9972e6ab83059527e2c67d886b222c258c7555b61cd51ad18235e5e8c388f0fb156609a31876f433da117d2cc6453f58c305590cf1a6305576d41731bc68cbd0bd112639820aa1b430456cbd2aed89320991822f55b625a52d463c6bd7d0953ec2b4be8c10c13ec5e96ab286a88b9a30d561c5f435d871f66096a0b89aa12a6096aca93a1571323ec950b099e166698ad8b358c9f9652d4a909d16a1527687d8ed2b456cd551581)
(br 151
(k 8 16 0xac8688f08911a21aacc868af2ac89fade5c5911650ad5ecb7afa0b54fc1569f9a256467ae61cb1953ac67ade664be8ccae219eb9aaaa28356b2b225f4c39492e65bc565710c8aca3556302b467b765cc61ce3187625635b42c6d782ecb9b2a1a36ac2649d5f4f9062cc5274eb0de98a3e467b0eb085a82ec2edb509162c5f56d3142ed950b5355610b56942e6daab21f6b298232e18ab29732dea2b020ad33c38c63cb30a9684b527e1712d4c11910fb63c63d731911f6648758608cf45c3ad795f5650bd9811bd61cc516332e5cccf0cb8bda8a635912c616ab986a823ccf2d58716d305a106ad8726ccd8d5afe38d3f0b319e28a594b91aa2f4608e284d8b5695870bd8f0b22d485f57b65cc50b52f6156598c15cd93564fd)
(br 172
(br 126
(k 8 13 0x45c5a99e254bd0b531c2f4204b896a2543223093f0951e448973514b90a496d2d4cc8be85caee0b3204b521c16abe98727e664a30bd1633ecccaca648b685cc7d0a3b4a2f463d735b4b512a608bf9770c697b2641deb885e8ef5dcb681c677aee56d7b695870b31de63d3307145eb9a0ab64c9f95b5b5872d405599ed296a19e304ed059b1e2ad335cc664b195b023d6d12ac79827d9aa0af25c608bd9ad2e22551918117b2f2a28a29a52e216626655b323cb220ef102558b538a254136d2adac38bc8c9b3a177166a283d8b312e1933bcab136d28f2b98a48a48ef6f4b88a292a0f27649130212a6f59909528e60afa047a32678585773bc61c64d791195dd3f0af13f2ac5984b94726d7f1872fe64d731acc5)
(k 7 12 0x10a274cc84e8ed16a5b99222e4cc6b44fcccb3a5b98a19d244d117305fd914fcce98a15e34c3c93f324274d1062afe2eeb9b324c8122ce8ef5dc2f668b22664554c8ae20fb3324b99b5fc1f6bbae66aa8a3aa0b0b1eeaafa2e6d282c2608609b533c45dc55f438c3058f1737143053f694b50ed18f3ec998d2b0e6a8608326da9828b8cdaf2b285a8990b76746a86a9da266674c551581))
(k 6 10 0x6795e17709d5fdbd56c9f999514784c39815b43545f4b696a0bbade61cb51771f2c7b02b08648648d1068a7e5aa8a31e6643253f3f565))))))
(br 151
(br 170
(br 162
(k 7 10 0x1570bf5bc30ab799365c5f4102598bf5bcba85f97d2de5d55762c2fc3ad3b077a764b8664cba7659afe199324314558d10b91a2314fb0d50d16149b25c6146c5750d10e1355991ee0f31364e88b15e5a8ba8b51ee1ee354618e1665692cc2f2428f333d73)
(br 144
(k 7 15 0x5cd8b17d0c15cd5707d8bf32416a609b118b0c13ed9330ab9ade1de0c38af3145a8bf17a0ac96a62982344fb5bc5d418a7d92e22431428c5b8af1567182dce32c21f63b96a1922d4bf30432e72cfb1af2ec62cab2cd730d18eb35e598182629f6c28bf57d332c62e618730430415660ae6cd9c62cd47)
(k 8 14 0x51ccf1733ec66cbf0c70954ccb30344fb4cceb02c26895f4cca39f62c63169997e0a394630a99855b267d8b685bb3255cbf5cc4cc28c2ec63d9b1561567ba66b996318e719821560fb0950fb344c15ccb1b421c65cccf07d9660b9966999c6c982662f5a31a357ca39f65fceb2d4276bf9970b7a6617e76b160ab66c1c6585331863dc5f9652ec33263d332e2c5ae61c61cb4cd6f18f30e65d470971472446285984a96e2ca254bd19242ae61472f4c7ac27d8324629f60c398f32461c6098aea864b261922fcb75ccb1861cc562c58cbfa76548b9822c5d8b7182b997e31e5c49d8b897ec58dd96132e1756e4324c11b92dc5d4c393618f6cccaac2b985cc8564c5bd8b2767d8182c79ad187095156608cd95e4282ed8f5843249b5cc61d3b18f58ce32d569)))
(br 158
(k 8 14 0x1f65943165f8b18b330d750ef0ef5a4c71a2548b18a39aa3ac38c2cd7333c62c6aa7e1f633c5cc5cd572be5985fa7eba84ec6bd8338ccb866ccf17e26d7305e97e3558b1171aa598618af9aa1aa1aabaa8e7dad25a8bd95f2fa0d6142b997e2ae584bab1616a2be2d4a39732c6ba98b38c3462d55f2b21aa16abaac27d861866d732fc22e3b4852c22cd8b0c198b2c651cb99e52146388bac27186a86958b0d551cac90a1aab09f6b49822de097354688ef5ec5ecabb2e1f65eccb8bf66c276af99b5fc2ca5a5af32e2be38c59868acabf8688af9aa594fb60c09b3443b4d557cabb161362aeca85086a8cf62ced186157654b3070ad2166614d51a23e4fb5cd45)
(br 164
(br 185
(k 8 16 0x488b31a32c27d8584d528c22c59aae0fb2cd7b0bf09f8cf22d9b2f62c25585f93f2ec314609f60ad1327c8d526c32a68d7d19264cac8acb424fcb32d427e654b50c1314a96043ec2de2ecbf0e3176c58c28b50b72b2629652c27d98216a16a354c909d31430ab78694fb1e662d931a50b55b4b29b530abd98259a420c9873694be8609875ecc50af193304305a119e342c38cd8ab4fcb50afb0234a685592e21664fd8d354314768c330e304565a70d518abd8e16143245a8c393f31461c38cfb305653f46642f2648ed33c5647b999614314689f232a5e42eced4fd45)
(k 8 14 0x5ed475f44ec304be8bf97d0448d1694c15ec324beb0662cfb5bc5fd9b06485bcfb1c69daca2de27eb2b065ed87013a628b09825f85f8c133d8b55c61cbd8c6b061ee15a1653ac2de694fd4fcc50b534a584c10ed354514d10ad324bf62c2d46885798a3542ca648b509d344614c50d130a2c25ab0e758d7993121614355990892ca2f6c28bf10c2d5611851aac0982182514f93ec5fc60d450bb026d8131a9f96ac580bf68cb54fcfd05ab0e604c138d5f))
(k 7 14 0x2d25ab16b6867aae2be5a5612b22c60b348559058cb566c3bd7b0cf1361462d57b0b52ac5ecc35cc2d4bd86285d4852d4324694d526d733ed6903bd690654b55a573356558eb07c96a35460c6c463cc11f2b9aea30e0d52d4609755cc2d43046a8ba8c318a304b56b41aa3257563c30462b0ac1ad27dac2a3945))))
(br 126
(br 164
(br 144
(k 8 12 0xa1734189574995f438c8d254c11922c657cb99870678ca46835c7d05bb4a1c6be8ea31658cbf3045f464952b282be58cb31ae6487199e0bfabe599730952da5f8b296116157cb98d1aae6b8da8952da719825a830ab2b0e0cf61d6316f6946845dd6d0ababada860aca2ae64da50bfac6c2ae61820f22840ee609f6c28649650fb615610d70c161435ceb0bb5dd7317f0b9b263b9610acb4ac29661da58c305731921d65b97eaf98a19e0af97eae8e33040e34ec5589d93e6084f99e30a26d7b61c5dc8b8d784cb0a45d5f2cc61c33cd71772fc694b32d4d5)
(br 172
(k 8 14 0x2e661c5748d07d1651e4c096a15b07935c5996ad284699d0bb15e26c7d13aa29922546042cd193325f41aebfaba30212a6855d17369427e1c6c9b4ab696a15d2cc5b4b5594c113f33212e2b65d868d190ca4e932102604b508c96617f2cc3495b0b3204af040ae61f6c396a48813eb98c3ac25a83b9321bb3ec59a32608e282444cb0a8c85784c9821f6bb9850b556cc39995f4950eb10b64c15e4db061735fc1d6b98c2af6af9662be5cc5fd831a558c60cb787f17312e57b267d8559de28a5f42bc31c4db262dc31c4d96a675a5059a3266dbd56c7916319b55c2fac18b315d3057f17f34e1823ad575cc0f2305a71220f224460aca30e594265a52d55b2fcc51a30b32b62b6c3b4a0bb99360d872f616aad8315875cc990c53b45cce08d7166ae827caf9825dcbd8c2ae634a615631631732de60b2633a33a69da51a558d5b3ecd5)
(br 193
(k 8 14 0x1da0c92feaea8e6a94517f18230eb096a2fa325650e31de2ba6ba7e1a530ecf97f09b09b35d3f1dead86a8c52ae2c655cad96a17f3ecc387504655b15b3ecd569c55c9f1262b624cb568458c284890c12d457d850629569f8629d605ab8a3555d30a27ea298156ced0991d656c13a7596a049aae62861cab9a52d55b30a2bab2982be84fd4513f69c152628ad59414631a7d8ed09b5748915d264304a1354c92fc1f66a8615a128eb9860851cc157c35573284635870c298631ce104f97e628c08c0a8a15d24ca38b1986c287d89328e61cd54641aa31d8518a7687684fd5f71457c312af982182b993f30eae96a0fb1ae608574c115f66470b0a1822ae5f85f9d66286643c98a39e5a8af96115d55cc12cc35e6095f30e5fd5b5f495)
(k 7 11 0x2ee2fe0fb69d7d0c116a3b461d7f192c581227d9822de7596eaf83ec3ec891666a8695a73143124785bb4e34abf96a34e5dcc958c5146a8bf85484f69c2dc91314694891770ae862922609875f4122bfb4a5a8768c90d52d42facd9813146556c55c758b08584c16142dceb0585a122c66ceb55d8b0afb169f86a9bd1a52d42dd6534e1a768416a6a96e4895756d9f))))
(br 173
(br 159
(k 8 12 0x69d910b4b4218a575a715d51c5fc574a33258319164c2d42ba328bd0a32b4c95d431469d175645e41aa564b3146c1851851851b06565a716e5f8ba8bf17518a1925fb4e64c324c18649ae1925f9462ca5b8315875649b7ec464624af97e2fe2dc5fd835a422ec997f0c916abcab22f21aa8b85e9193aa2d2c28de575751690a112620464a2e16a34e629935646b579645e50d3b062d428c624c19da18369cb55a434eb4af217a1aa498cd96a306648cd9da2dd7506b8bf60c66c28d8311969d7557469c5e5a5193614354c2b3a23266d7505eb4a5d4b5565a3)
(k 8 16 0x68d691ad2d25fd9530a15e58c23d8757461cb08585bb5f4376c28715850c76b5795a57502e4619de1debc8df9ae23c5e4cf5d419eb498767c0c75e4bd1a52f2575830aeb06615615fca30b4b3a25433c1f6609461726387695e182354b71861125eb0a17a16e2e98a17d2f2615935ec17a6a8355a561428d7b2f22fa4aaea3262f2ba8baafe5aab21ad2f6d384ab2209569d8317d0cfbaac18bd9ad56415ad697e0b918aac8acafa179694be9b11bb5a5830d8be2c8b0a1de2ae5f952de83c8bb84a98e5c86787d9aa488c915f1853bcbf8c289b244c519130a5dc2dc912fdab0644955ec3245c83e98e1a72f6648e12b40f22e4c71c24a8ce870afabbb5a1c20a135460c9515ab485c9a13068c9916142ee708614e131c614ed19254aeaa286182f4618bf9825196330e478ef15d1635a466cdf94635ec395e2c65841855a4b0b7a61ca30a32dad19716453b))
(k 8 14 0x5f8325792e60b72fc64afe1922e660aeaae8b997f031c71ababf92aa386acc3ae62f2c98574c11811ab37ac18744fb5ed855fc5b4325794fd591792da999570185304618c55a4b2afec1a761f62be306ab97e1f6b98c18b9aba2ba4fd7f17f0b35cc950b31733ec815642742ba5a559146b983ec99ae62fcaf17f4fc3ed752e425c5a418557cc796699ae66a8518b9ab22fe2ae5fc5753f60cbf325450c19821826142d58318abe860c12ac197f1466ba7616a758b48ef1d64d83145a9ab35d7317917d3069d832ab495f4ecb538c3542d45a4d50ae9aa6094614661cb1b0a17a0b517a51b5a2faae9855d4fb51c1955a53b0ef0c135d7d2e61669983bc655694ed832b22baba8bf55d61)))
(br 121
(k 8 15 0x1a25f47b9590bfaba17f2d4aeab206bcaab42b79aa90ae6a482d4638cf1593542d45798224268ac613e0c1149182354b51553446f09d27d7f17d33d574f45f4aa8bd8bf8cf5cd5718f18a2ae688cf62d451730b75253f0c59550b9afa56427d835242d427d831a131e0b55fc304cf3458b4f499aae31615215d564c11592d42e660860b1690a922e63ac2745ab169e8608eb15562d335bc2c2908304304c31a2bf8608b562d3d0d105858b2febea42aba76173524aca7e6b89082ccc31a22ec60c458679a2c5a8a0baaae5ed554cc9e93b15d4fcef)
(br 106
(br 176
(br 163
(k 7 12 0x2660a3324fb0c29f6ba85d461ce32ac9d83423445e966ba85e85cdad5d4c13ec362c09a335a5646b4c099128d5b2d468c3ec3ecb32ea5e8266ba9f6c2868c304fb0fb3dc68cb31335d45197a0a32eaad8ca9663464d8224f71955d44b9633ed0d2d569060ad2346306ad8ad8c79bb2fe7dad2554a30609c63761c6c1ad25fcf75745ccbf8ef191067ac633eb49c62d27795f1695fd3b05aae61935cd5f1de32226cd76ad21)
(k 8 14 0x17e5ecad8648b5157192c1ae60bf2d41873255d1952d5770b51eeaf827461d5d324324b560c615596045758d02cd771822ee5bb2a57cc3a422c6175305af13a684342b98c18ba8718b36bd8f58c63d5f2d410d2e257d752b25aab6189059ab658da10fb63c24c63cb757cb51d512663c3ecb7305694f42be5986ccacaea30a2b2c9abe6085c43055f5d4b5189574b4a66232484604b519216ac683dc28c7b96a2543ec5a97e32a9096eb48bb85fb5e32432ac098d16f2422ee5bcf72dd695753b))
(br 171
(k 8 16 0x3422aa33caf8aaaee0b52422ed3d5a58b0c113d5a4332b495d5553b0c109d1822d4c1891116a493d28ab98cc89ead22d22aa31e9e96aba89d1932aa0dec5837866d4968d731a351c9d85ccb54f4c135c19ec581bcc109d68c2aa60b16175182aa96a6b84489d97e18235d3d5a48f1a313b13d2fd8b0ae85aad2448975fc183524bf5cc9b175155242514a30cd93b574d313a7782ec6258b17551c5ccc5a8aaa8b99591822f61a15cd8357432e5fd592d4342514575a5117132ca85f96ab984e8b996a688654b9aeeaaa42a493b09d1822be3423425a57f68c2bed1ae65a85ab2a306216c7a2e9e96637a60c292c185aa7ac083b467d4760c3b42d5a34f56915d5142d451c5557b0609662746fd8368d3d06a57b345451b11976255d19f4cc65d715d55b)
(br 186
(br 158
(k 8 15 0x1822cc5a4fb58c1f6c2866d85342305730b517338c304fb58c3044d8c712117a5a8598b509b1822dd8f3ed6951c16a5ecc12d22f62d2d18d18bd27e18f68daf2d4e317f35c18e16ebd982166346c1860ac6b49f61da1823b52113f2d57357c0c0b0610ec485bae2768bf99f322554d78d305cb1260c38a1ad08d197b16e5e814686a7e5ed4718316e24c28d47344b50d0b0a376768b5183345450c70d12e22f65eaaa30a34431c9316e8c876895047b422dd710b52f5693055b)
(br 159
(k 6 11 0x4643056d030a1924a92e2fc56a2e34545059ad234e0de599462fc5a4d73055b063d733165fc28d69434c88b98c58509462b23c9c62d20a31f4e31690f24dab634257c2855b2b25f8c585a49b56cd75b4b5)
(k 8 16 0x1975c41f660b261dec7860b0a21617ecd87187d8dcaf6c984845f2dd8f5cc5cc7d8d71732cc0ed305730c12dc305a361464daf57c0bf146cd9821a30b7b5aacb365a8b799f5c42dc2d59357d5b0d797f16f4cd5515f2b216e30aac864d5931eaa96633c31edcad2b984e8254254569926e5a90c967432e6ed9d5a42b4b50af9771ec4e8d3555ad0bb9a74cc7d8d0b062dc13ac19da34d850aca322d4d156d45028c6ed8756c56c56cddad27dada2dad79b50ad8adaf6c38adabed48b68ddad2ce812aadb0e09556d6965c5ecadb221f60fb56d691211f65a5a5322c282f6a29850b530ab48c3abaadafe24216ab48af9af56ce7ae60c3b767d99712119e1562667d9826842dd695cc30e4cd7364c0b326c2d56918ebf8bf9de12e5a4614c118e32ebb9f6136b9af632621a6b44286893a13a5e9461892755d12a05eaee5185a4852ee4a8c73055b55547)))
(br 162
(k 7 12 0x2749e8ac93d6655f0b993a2f65781ecaf2d55518f19231c5a8af1661367bad22d23ecae9730bd8d6af85a4aaaf666ca30afab25746f56960c1daaf9694ec554af8fb3dc970c1aba9f86887693d306c295d17e2d2ac8c08bf07b564aeb5619126cc19594fd5b)
(k 8 15 0x5dc57cf718ea4842876a7eb480ccb4a7d98560d6951c10a9daaa3022321bd0952155533a5b476ad2a394956434268d690b48de51845d6931d3d3040bd554b68ad8dd9913421362eeb99ee17a3dcc3946aa8d1adaa3ad20a317e5b5692b29f85ec9d93f1bd1ee61d551ad57c555635a458cc38d7b02ad98d4f427a17eb18f72b2c0a925a8b48b4a7e306b98b493f56c136b4aaa17757c9f95b05a9da18e64b060c960c30664955274951832b62e6bb94617e2ee5a87d9825ecf75240e6b0a608e6aeea49732d2acaba1952aa2ba2fd5f30430aaf97b2de5646bd5d15f554b31735dc166305630b55a53d16913d16966c61cab5cc12ec285a8ed30e26d6915d37a664b35ed4715f0c3b0a5dd494ed21)))))
(br 171
(br 96
(br 107
(k 7 12 0x18a175242aa824d5d242564c527a2424f4bd10c32aa492a121524b50bf05f416acdaea5fa66aa973090aaaa38be8aeab20891a25ab0619f5f4b78b78b55cc6858315d56cbf5245cc2eac595b0a496ab9b2a2e64ecad9869e8de1732faca8b2b02183316c095b0bea4268d3b2d42fa909554cc2d42fa5aa6612a2425a98f655690b5266ba867d6908d5f44ec316be8bf17d5cd832d448427d7d1832765f98a242aa97557561)
(k 8 15 0xd7947555751692eacf8b2868c951193e45e8d15d42aa2542545e96ad187c9dab4a7a27a1af524a38564d7a921d6a3abe17535eafa7ab982fab7a7a478bd8484b50b50eb554d1037af661a7a0beaeaae863a7aad82beae9952d432aaeafa0c5485a52aaa48908d14ed7f2cc05d8b35f4c515d6545f4b5584b687585f4c51d61ac314bb0be8c95758362d4906fd7d5742e25a8b0abab497556c4ec2eead8c5a76ae97555416916ad191756c1d6ba9a22be45c5d4d10853b58b4f42de2dec595b22c3445aa7a1550b7315493ac314bb5cc2fa6284ed8b2425d5550be9715555b4ccbf))
(k 8 13 0x13d5557b0b34ec3e45985faeac58a4875a8a4cc30c27d0b09e9751a2bfade2fc99966b989e85aad213aae9450bd9a34f42d42f6598ae91ea3afe2fc999455d55b05a9d62b24f4a2a164cc3ada31a34ec4cc9eb161694f55b0ada7a5144f58b1a32b699aea6b8bd859a8a173514434435af33a5157d19b5a55b266276274a29752fc2fa17f5dcbaae6598be85ccd32faae8a2aeaad8ba8b511217d56c649660b5524f92fc28ead84ecba92a7785a97eb4b062b60c31c2ba9450478ef17eba9453b45d4d12a45a4678d118631c16133c638d31a35a55b23c5f4b493619e5f96a28a3449d4f4ad))
(br 96
(br 157
(k 7 11 0x2be35c5f4fb19f0910bf60cc519f04398b6ecd3b5ec282ee5fb1609538daf0c53ec60cd72d55d16d2f617a35d8918b5f4bf8bb8cfb065bc324c1864a42c5b2a10a35eae830d471a733eae92a10a7db0a32a27c60cae99f2fc575213156917b3161c6ae858d5d2fc2fd7f5542fcb28c506496a12a35eaeb2a17ec2ad21eeaf8d786bd5b25460cd70718fb1ae2fcb57142ba60ccf97e629655f581)
(k 8 13 0x3465c40bd485a335eaf98b0fb5ec17a67d931216bcae9695cc17eae8be8c3b2a57c952ca15b24c62c4646f58156cbf0b9976ac98a316714da8e286bd9560c7143149117f60d5d2b2ad96a30a314bd8c70fb0f75ccac96ab182555f18b18b16eaf98a1633ecbd85b55f62cb5064aca2fecaae62f6bea42a48ac85aaea266c195d17316908f5d45fcb560c30a554bd08f2d4f71851550bd2d575564fb017a9089d5cceb0fb60c2fe4aaea14613e7596a6b87d956095314c286497d5d4255690ba92aae8bf8af8aeaea4a9592d55b51c17d56cb192a2fa316afaca28e1733ac2c6a4b5e0bfa8eca84aafaad8b297ac095f2d4b483ed6918f2d2b18b4af6aa8c78d0ab6366684c7aaa0b563d470d08ea0eb57cbd96309917b30d5b2541864a95a2b65aafa34251caf87db1e1172545a9a35f5695d53d))
(k 8 14 0x2d430ed1a42758b9b26af8ca98730a09517a7584a96abaade33eae969064a4224262838d210b19f25f96aa48ca848abaad809556c2bead8d12cc2f4519f6ba95202bc3eb5abaab611e1ee7dad235cb516305ab0eadaba059ae6d5862831573173274d73ad2151c2d21f67b96a18a5a4bf1690c91c62fcf75742d4d182f4d7aee7d8be862ad2bfa429d8ad830ce115b2d43ec2b6c38adb465a97aba8554eb16a90870868cd32d41ae56c5f85fac65a97ab4857cb53453d))))))))
(br 170
(br 162
(br 106
(br 105
(k 8 14 0xb58b59f632eb98e31531975acc79de2d6b7809b334ed5dcc283b4b715eb985ac1e4ed61490aea38c1426186196b2bcef0b50ef2bc5c8ab97e11e2fce30af0b93bd6b1b55b1170b5a2e2d6ae9c226455c2fce32ea5acb511b2e612ab59f62ae5ac09d5d5472767d9de5985c4e32ae5bc55cce9935dc2ae768f75cc7985dd95332564285712e6a1807938c5fa2e4a8598bf1c65a85a9422642d4ed5d4cf15b15f28e63d7311b5c4a18b8aae17e3dd771732b628e7d8bb98b31e8b88b9320e2274ed5d497)
(br 171
(k 6 12 0xbf1daca87687691b5dda11671773bd710ed0909de16a68b42ba82fccf2d63b45ac5acc964d991992d61bc18b5bcbb97f684b89730d12e2ba96a18b684665930b55dc973cc654ba86796b664e1)
(br 61
(br 125
(k 7 14 0x46d85065b0ab592217f24465aee07b922618bb91f10a244b90b911224435c27c7bafe1eeb791f16c4396e10a2ee7b9920a39c6bf91f0793bcb328c16b64c5b8f20f2b397531c2b2bf828d7f2de5ccc99165ac5c575071afe8d8b48bbad67b96a2e2326c88c9aea2be2ea1deccad6598166b5ace5bcaf85acf719959d7f1472d66645ace15d5850b8aea16ec88b39de11232cf75dc9d)
(k 8 15 0x3bc9d1121de2bd970a389f15e2ea4e9deb987783795f2dce30891c67b8645431972e67083c89e9c22421dc9e89b2bc5245093abf91b0d099735a769215d45cc167685714f40f23797326cf308b0b996e2cc25c8b5fc12eb88508b9b4690aea19e1af2b667b4257c5ba36718ba8cf04daeabb863da32ee66cafafe2eeb59ee5a8a19331862d42863c88b38c19e71857ce30bd9c62f64bb1e8b8af89530d750275472ea619de33630c2feb39752f65dc971672f6378b49752d4655733cc5cc2cecc8b52ea0c33bc953856b4641675ac5b9c22ea8f809f224ed2740ee7695e5d4cb005b92244b0a5dd7f0ee659ee0999eebf87697547c2454326c19647d67286798b98a3aba2fe614b384395965c5a5731735dd6b09109b1424e848a7a769de02d46f1e44796e2ee22eba99e2fe64d5f1de1335fcf738cab))
(br 72
(k 8 15 0x2fe718ef1a12d67b88d8f75a41967b8b9851d732d2bf857aee7189d9de2de15ebba861de3dd6b6941172667b99606894a658c319e778e209734432c892865ace1057833caf6548d9c611b1772bce32d6d084bccf384654679ee5a4b50bb09d2d63228d86585c93e0c2b4a7b87b90e17f26c4a93a5b8c75dc33a6b4c297f3dd691d9236674c985dad6146bf8c7664890b99674bc7b85b8f75dc18e3c85b9773dd7f06ad67326979470d0ba2bfa364b828cc519934431cef0ef0c5614c893a11b2dce309508f19625e5d8c3614f711b1913dc68867c876144e86ad851eed2aee529f60b3ad28d97705a96eb985cda55fc5fc5a45a57f1595cc275774bcef09d1771a13324e93eb5822eb3b0a5fc68c1a573cd1b0a1bf34ac2b3252ad61855ad773dcbf)
(br 39
(br 215
(k 8 15 0x649ee658bf97e17e1265d4b50f72ad691331332fc7784e9a209d3bc669861932ce638cd0ab2bcf308b971334e317513a38c5785f85cd715a4f72d42d4668638b71e41e4af1422ee5fc5dd3b2fced2942148c81bc951126686b84489338c6596a07924257850cab3341c6a196a50824d1b2fccf06f17728e7787795e15e5d4b50574792ac2ac9d14213a5a9c23421732d4aeb1e32a559e6598718f315d1867b84848b85fa665785c8c917e5cc999ee428b384d96715e2fd330f31f44c9171860de17e8b85f98625e999ee1de38c4489b17e768f22362ce658b71753cc1da9d97b0bab429985bae6bf82cd672ee5cd2f17750c4cc778999e62ce5d4ed64c9d0f313b1e6484af0cb4bc5ecb99ee1e62bd430ed1336b445d211b1345752d497)
(k 8 14 0x485911a1322ba8b396b0b7b1659c5fb422f65acba9f657c5d4d8ae65982fc5fce32e67046d059d7b33e62c5ad7f46cc78c7aea12e63cf72542ce8d85cdad5fd5d5a413a688638c515e13b5fcbf0e317e5b8f218a0f263c858c92556913203893a6888517e13650c718af96b13b3bc718cd9752d67697e3c830cb58f228e77a3216b3bcb987b86119ab49925286589b17e13a5b87683b49d0f2c294a2e625c5acbf0bf28c2fc5b98e0bf1e4ab5a4890266b3a5e51c3bd6b2ac4645acc931eb987197e23238d5f09781bcef5acaf9472743089793b2be5ac853ecb36642d2c58d096959c3456f0b50d1aea718b4a32bd88d97e0ed2ba2d5695cc132428cd0ab15e15638c971e41e519664cf))
(br 204
(k 8 17 0xec9934bc3b5750895fc9d0bf92f0fb5d49d1e4274448e12143447d8b732a68438d470fb0e4950ed2640e24bce10c23242324a99a0ab2547d8af85591913ab588c89d51c275590bf93a62b0a31e25ec597f28630a167254c7a322fd6b684790a325e2d6798bf0e1072146648b593a3c838d19192669121e61f6366654b5b0a3c93216b2ac2acb59e6119684c913b2fc68451c9d1927d85b9851476844c9c64296619a1a10b32dcc98f27d86699252813615e378e263c648a391b13b5fc9784fad6232708f32cc790c792a0723cc62cb59de5985f95307d12a7199218a7090a0ab1f60e22cc31d191563c8cd2541ae16e718f21c66699219a5acbf8852fc890649f652ad20379122ac5299a26430c790bf214cf)
(k 7 10 0x17f16e2ec294ef0a53dc3dcaf04a9671e45d8cd0c2ad219ad8aea8c87b8a499a484a109525e064ace3c83792a579211773dc970bb8cf11b2cd951215d41e468b2232217f574cd2ea17350d212bc4bcbf890aea7b8bf826d7f3dc6b42feb3aba8d9755a4b5)))))))
(br 186
(br 118
(k 7 13 0x17215612e17327c8734c34ce10439a6678bf2a4264688548fa648224112ab9a25494a0cc996648c71a135a185684a90659d6cc9c212e324c88758ab92f25d9934407132cd12fc2e64383c8a956c5f9a64e85f88913a0890f63a9522842b6549a6324cd0dab1e17e31ed88f32d21360e2658e317e18b5a1361b96ecb917e5c4a90c7b427242a5b5284b5)
(br 102
(k 7 14 0x64a2e30c0eb4bc6c51b6b42ac64b324a8810204a56c43ac294e32d5717e45dc758cb16e8c85aca30bf2dc4bd790c33bc1867599634c32c1962d57328e5b8ef35ca9081064864946d884bc855e4950cf0953ac2542f24aae6204b31125b8518ab0b334cbc95215234ccb0428719734bdad2d4e101d4cb3ac698518cb112708b73441736b4b50b53845cc5595216a294d10cf34cf3)
(k 8 15 0x778bf0cb1d654817e658953acc316e13a0972a47585493a558bb9a6152529e60a538c2ac5b8cf14a644f32d40e24a8bb86894a548cb07b27433c8502fd791a24e8908fa2e63229785494a3224e8d19424c8b51730ab1669785ad2125e33ccb0b99965f84596a4283ec67a8632c33cd717e5184d91917b25410e65ae62e61ae5496a17927425c852fcb73ac1966b9ee08928c46c28d2f2144c8112a1aee56c4b8a199e32d211a222e35a63d77117117684cc9b11995e4cf1de16a0da14e2a82a96a9085a8893223c82ab3216a16e428555a52f1ad3626651b254344a538cc90518a18b99974bcc2952d882e66995279830ad0952bc8d10618ab2a4610c71723421de3edb13243ccd32140c212f1d6cc9a2d69b91996440cb325991a2196c2af24e8d886c5692a425ec785f58b12f66ccb8b497363db10d708550c978d1685ad2d4e1)))
(br 76
(k 7 14 0x48897833cb522c5e4d31b146c4bc52810a8d92a67b3264832cc317319e19e5592f0c325e65865aae628908bf1ab16b6645acbbae6a1818ebf8976ac5f9af15f0855ad991492752f179332ab992758978b39ae0cc9565489d344699e61992f26c4c899211b25c528ab13a30acc8bf1992a4d10b5ab613ac28294915dc244ab142112648bf057b62244448a52d4cb0c91222a4284b51963ccab8cc8b54bc55cbf33c33c2a53d0a92b24b8bf34ced)
(br 66
(k 8 16 0x8b1694bcc93bccd1731a6054d792e666a365f82b2b996a798c90f33dccf0b98bf33c558f30892ba2ae4bcbf1560f25a8679426682be9096e2ba5f89d8bcaa65dc5cd6b50c5bcb483bdab5e42bebf96b66412ecc97e9785b8cb8bf4bd57324eb1790598bf0bf5e51b286678664b7026ca487d294664951e45cc5f9162ee7ba5e116658c88fb07d92a655690955e414a57d1715f3ed99169342aea3664812a67a360c93352f14a28646cb72e41731e42e69795e34c5c51b33c2d257d1b11b5fc5ccb4a5e25e7b8679a66496a7185accb0d30cf8ab5ac69996069ab616e758cc99eca8ccaf2a199a0c719d5a5671127982d425d796ac33caf18f32e6f5690d89f6c289d0649d612a3acab11225c2f26499ecca5e19928c3564a89d0ab13acca5e25e658f312f615910cf3dce1)
(br 56
(k 8 13 0x19e1221671d6cc9a10955e49d3841c23b49115225e2f232cc30bf3b43acab0ab3cc9d34425e15227479b322bcd12943ac5e4ed12f3842fd7d1672e6b496a12f0d08f25b92a0eb4bc7b96a1965299225e05f9462a52f3ac7b85492115e2542a4f33443ac5e4b88559167996a25e3725a9c21922941a29783a9a65484d89e9965a83c91b16a5183c8b52fced065a420689523cd1b1222365a86487797333c688759da30a7085a9e64586895e9798ad88678254458b496b17e286acb32758f73242fc2fc7b9926b82fcc51e66989791b1961a6798799d66884bcc505b8b4a5e6486152f314793859d)
(br 46
(k 8 15 0x1c2cc8669a617e152cc9da1d60a7334e11da2d44842ac778709666682dca93ac3aca55ac7b9961921c65b85a8699da9e8459730b996e6999a28c16eb996b665430b50cf3147180c925ceb2dc5cc6599ed58c288b38416a709ee0eb1c6648649c219276b329783842cccd066ae6558f20678d71e45cca91c25a862956458709ee2e61522e4cf12e699e60f30ef1c664838c5395d2345499e668648649de179334e31725282be71a925a8648f319a19e6b98a1732a46782a4d33342a4c905a4a96b4b53b51b0509d61a65482ae5b92f0da4a8790fb2a4116758d35ac6645494a6486297216e0a73251b0b98c73ad9916b3bc38cd30b73dccd018f35c79464c51a6798225991a60b9b32629851e434c9112a12a1992543a87991a458ab8cd34ca93859d)
(k 6 12 0x6591b334c30664890668f2468a13ac698e32dc3aca9026c658f67788d8a325e334e30b5b320e31365ba5e32ceb324192718eb344332758890a30914bc3accd314e1)))))))
(br 144
(br 121
(k 8 13 0x2e626c0da274a70c10a718e4e89550c524a19663bc5cc29d6709d3bc6081fd771823bd43294d109d16733e5fc7794a658344a513d2cc525730cb26c5ecb79732927784d977166a19aa30e31e2944f4cf12e5cccb028452ad26593609b0af5cc4ba8632aa496605b9822ea6794e18219e304a532c5dc30565193564b596606b2e625cb30c72941d42acc7304304b70cb1873364599ea19a208916f13ec98b392e13613eab982998b79492eaa98bfae6060b2aab8b4ae69e85d4cf18b5bc5b5870ab9752ded0982a19ae5a8b18cf12e0b096a67a8633e4f463d7309d32c67949304d3)
(br 119
(k 8 13 0x8b19b15b1d60ab38d7709d0a551cd10459a2678c38598ab51cc78cf5843ac6895b5acc926419a5ac594bb8b32640855ad992d22ee3366c5470bf5ad750cc9322665f8559c6c39d66485dd4304ca86286584ab61ccf4bc1565ac679a23145a4c78b9a862ea2c22fc284c990a99ad633c1162a4a52c22c25ccc50ba9d6156529612745fcbd95d2ea10eb590aa3992658978979665dc27c4d89d18e2e657a8e15e142b584a99a17556c9d30c14a1a15ad672e69e92f17712f19b5dd872d6a18b98b09851935cd6b2ba15e6885789161c5ecb5859ae64ea8e558358cc9661225a4264b34f45a4b9835ad609f5acb34bc3424893d56c678abaee5f82ba2e661ab6a38b983da8e10e2ac4f966b59490598cf2654334cd5)
(br 117
(br 161
(k 7 12 0x31e5b97a0cb2dd2f0584a733422ccf1872661d4668478cd29c6382158733cc10264cf584c5033d4718e6088f344ab055a8e5dc4cd2f0225751b561d2f0a389761c61d7f19114761c61c895bc990ba96f2fa978b9afe1ab5fd8f4ccb70559362a66b8978a39955bcbf98f4cc12a979733ec9f04f8cb1612dd4717517632c558b767c664baae6b58718cb1160d761c9933cc9)
(k 8 13 0x5cc688c70b99332ccc90c927a5f84f82e6af96b2f4b718616619e6086097a314ab16f0b72e662d5f2a6099ae65bad65f8254e30d713eb996b02f57f30ea3835c9f304a98644bf5ac61c68d75182afa6664ac20baabe5e817f2f56157c57cba97e5b83049f0a515d2ea5e97e066a665f96eb58cf027c5fc5f9532dc61aea10e2c22fc9f2fe63caf8b99612dd6b4ccc915f1335fcbd84fae62feb5a8e658718a3863a6616f2d668ccba6662cb33240953245e8c52dcfb0b48c10b7274c905fd5f17f51ca9992ba9960648b757d3318632e0cd29464b16a996b2fd2f))
(br 113
(br 151
(k 8 15 0x1662d408931d750ba912156a390a28eb08a38a3aeabb8bb9472ccbd1932ea2eab398b1a158c2d46687d98b5d42ed635dc3965cd75187196a3864cb997f316999872156932462cd50999560ba13c0ab2442782e8f6b9864d73155ab2d45d8b98428aa2ee0635dd732d264cb502e88d176b992a7d8a186949109b0f65b8931772d23796a0d28ea214b72ac17530eb4b3632661cab51cbd17308f01bc49b36579362fc5b96a2ec2dc10a5b8999eeb98931335641363dd9b51c1223e96a5582fc4d86b2d43dcab284d505b55330e30ebbb3e1430a19f64d96e3366385dcfb29c658aa15608ad686849b0d2b5a3e96e18f6b56904d9f6c989984a94e438b697e07d2acf75cc66c65a8e649822ce2c661c23c1f8c38d655a86019ca75dcab08b1af2ad9b51ccf)
(br 161
(k 8 13 0x25c45c5d4bc8d351c6a91e2a65580d356c56d5367c5ec5ed8f6bcc391e5dcb705ec6f2f41a12f42f55b2d51706088bab63799217d097685172ac1ec448b30c11cb56c970c115661d472dc0a366c7d8539562dd755dd7f06aab65ec3ec26c254fb3044b96e30e1aa688cd17a1872fad797f0bd97a61d7714716a5b9825595e19b63c08f146cd8971a68baea08551c584584378852d48b61c0855d4b696161cab0ba82d5bb35e19a5382fb36c395622e61d5b5dc175132ad96a32c334ab5e408f2f2cd8bbb0e32cb517735e0c166d9f1df14ea39561820aa1225b45c98235e5796a324975eccf)
(k 8 15 0x2d42d4c908ba7a0892d5470c12ac5f8cf2f456c998b3868ac6c785f98f54cbb8cb812ecb96a0bd33d871a6ad8a9b1e08f19ecbaf65cd4705b8336b9a66c7a2e52419b30e478f715e5a85a85aab64b824c24c6f08f1ee3d96a3762d225d9b0f75ccab26c32c5cc2d4559a35a57b05796aad96ea38ae97509758d775fc4cc2fe2ad47061d7551cb723c51ccf64cd519f2e62e6bf9632161712fab399e062d632d4cf63cbb8d7aa61952bc64ccb1735fc2accf51d61)))
(k 7 14 0x147153186196a398205aa8e2e6618b0aa66b8192244970d18f626ca15a468cb589b25e122c28618afa66c994a6585b85a51716a1672e657d854cc2d499aea528998af936266558b7304bb9492fcd50489963166b92f33c28eb085f9aa5acd3)))))
(br 174
(br 153
(br 96
(k 8 15 0x19a0ab09b2d57532c2ea57c9db322bec48cb0dd91631c6ec9b27657d571675acbf0ab17a11e2fe5b85595e2a65fc5b97e6a8a38a397a3242fcb71475fd6138c2f4598bf99217e5b9ae16f2be2bebf9aa276b09f616e09f55cc904f99213eb9ac22fe558cd835cb75bc4798f2be0fb254af93e15666aea16e19f55d5f062d9f2e62c2bf96e2ac638c95acbf3ac0b596a6b8d159c6686699679867ca38c958428ebf96e0bfb1e2ac649c60b713ebf95f3ec57cbf97e6a8ccad627657c5849f19b5fc2f56b1866b85acd73ccf7)
(k 8 16 0xe117ead8ad8b535c5fd611ee33e718648cd0bf0cd0cd13acfb56b08708c9064b925a86497e1615cc558bf335753ac2ce5cd7518b624ab85597309f2fd6b0cdafe0ed2fd6b03bcbf5ac3b4b5b3654d7556c7b82a6adaea5fc6bd6125c59c624cc8b59673bc9d1eec28336d19613dc2feb38f72bc5842d65f8e36f4584f7334ccad26a868465cdd95f30a6bd991af2a6adaea24457c5a4579da5a85ad5b12e1de599460b496a76857cb71755aceb2fc2cc2c26a8d72d4f70b9a2e17f32eb9ad61da5f85acbf2be11213e30ca10a12d5750af97e2445093a758d794731e2d4af9661de5fcd787b8af2fc6f47bb1eb4859956669960ab33417f35cb51a24b835c9d03357535cb53acf3))
(br 157
(k 8 17 0x57ce317718b30475aae1c655d890779aab5835460aee3bc2d5970bb8c138d9f1d6b0819e324e31ae608e11de2b62b61927598235c77aae2c21c63b5770699dec49aa0bb99e15e2c6376bb99e2eec395f2d4bd9c62f677a360bf56c708d71d63bd6b0cf1822d65a9e6668bb8bb8d73045dcbf067b461aec58b48b71aa3245f9c63bd1b0b7025ce119e5b96a1f63bc5f8cf0c796ab48cfb0a6a8c78bf0c7ad66b858c64b5e67cc79c660ac22d6799ee0cfaee6a9a11852d23ecc7863cb715e1aa679c2182342b49ae08f2f46a811e5a8bf1922f4c133c33e6094615e095304bf1632d4b71af0af0cf305c363ce318f2d677ac203797e6b85982cc5a4bf684b51aa16a57cb7169324e30e33b42ccb49de8d86b8be97e17e6647099e1aa584ef55c1a26b8688d75846bcb33cd67)
(br 163
(k 8 15 0x2f217732d610bbac2608bb9aa1a6c497b0c12f62c2304cb03bcc956c30ead8ab38cd55fc32cb48768708d332d5b0cb2cc344c11de19235c57ccb0b0afe5b9d6b5862467b7665c6580a36ed870a70b56b57733cbd95f06b55b2d57f38d1b15b23609d0b53ad6b0c90892d41d64e97a67d5b0bd1c24299616a16a708ef1c66a88d8778e1354758b0866ce346cd096a4a86155b16b65c32c4a84a992758d71f61d656c312bd92a7198233e336bf85b8b593a189304bbaf630a30a608e356cfb06598238cab09b15b34423e75b4258406ab76cdab67196a518b0816a67864af671a360c91a6ad8ad9361972ee684b505796aad9c617b38cb32c26a83b4890d10892d55b32c21c618b73ac3b4648214c92c27598266aea1850c7ad268d7f3126a9610d70d55fc1872d42d4cf2fe6bb4619b5fcd19c68d8095304d52dc698668b08b0ad2609ae089354cb0d32cc32cef5acf7)
(k 7 12 0x5f42fe57ce33043926c47b8e49b16b5773321eec287ba366a85dd5b0858cd56caf876aeed699f02dcd557cf711b0c156cbb87190b685676242d45fd6707b9823365dcd0acec49e605f982768e11aa1822e667860aee3426255b067b36316af9772fd9f0be99e17ed08cc9171893ccc159d57))))
(br 180
(br 153
(br 121
(k 6 12 0x15e31c4b8a90112ba8eb2d48316725c2d4a90b5304cb1de1a31751eebf8669871825d47bb2e10b376bf8af59cb535c65cb38b3afe29cab)
(br 96
(k 8 14 0x14726cb98952dcfb17f2fcd505b9aad186193b12f2a61f6a38c9354b5ac21f60a39f6ba9361366389d89f10e2a6ba8449925f817155cb590e5f99a10e13ec78bf09b17e649967689d8a393b156598bf16121c5ccbf99228e45c5b8c90b70f725cb9afec78c785985a8a51565e8639dac482ddcb18f7ec29cd799766c2dc2dcb32acb0ae6053b5ec796732410e35aa633616616ac78ab62464afe37617a2ac5385399231d9b0c396e0c91665bafe0b52f46494e7da8e979c60c95fc5f95919913e2fd7507196e13e33228e5ac9f5fcc90bf9c6638438b31925fa5e0e35fc4f8cb04fa5e7d97363ceb)
(br 102
(k 8 15 0x1751c22d610a5782f4858c32a6d78548b55cc38c7697e1c23b4ab5d468c30c9b3dccb0b58a7196708312bfb0e5d4eb0ab38c77ac21c62fc29ce10bf3bc17a14e4d9c6384214ef0e358416e5f9d6c382e63d823c2a96a5e8ab38c3247597e12a2f4619de34a324ed1730a31567199719670aea14e14a718cb1da578bf859ae63bc659ee97812a9793668cb08e10ef1921ae2fc3245f9de3c8649713b41c6559c2ba87086f57f31e71864864b7a778295c50c79c65eb0e4584bce30ed2fc5ccc38bf3bc43436992384af09b0d7196448a50c314a1963d94214a2d6bf97e17e5841eccb17f26cab3dcd5)
(k 8 16 0x3bc5f8b709f5d52f05f8c95d4cb1751ee6b8ed1611ee0851732c2ba99231d2f05eaea28ccb3842d6bf86b8e155c1c61f62a659cb98b99933165b9c6ba8af05b9d6c38b09ee648b085b9c60f71c63d94e31c599c20e326c639da978b08458979613dc5f97a0bd5d45f9d635c08731c4daea769960d2a1a2f4b8aea1c2c3831ced1ae578bf92f0a39ae3c8b896e0a55d4c397e25e579c607184d8d7225ad17f2d65f8da2a651c26d8f1a118f54d751475fc51c50b125ad0d2e2048afe4d8e317e0d6a8ebf8bfb1e1c613665a5e4496b0cbb5a625612f4f7354b5))))
(br 157
(br 96
(k 7 13 0x23c978c58b0ad66b86a97e06f2c26bace1672fcb086a83256125463c2bd1b2f42cd712d4156c38bb99230e62cb88c4ace5aa5e2e261d7f18f06a97ebf82941bd8f2ee5e85996e9785dd2f2fe649f671833ed1aae63c2fd7f0bf0c93ed2f09509561438c7d8d72f5613ac2d612a5c4b535cf30719920cd5fc58d3d08959dd317717767c5dc972fc4f45c5671ad2fcb51675eced)
(k 8 14 0xc9067a3677833d2f3ac324ed1a62ce4f43ed2f167214e11e62ce1f60c938cf72fe0c92c670ace1a66bac217a55cbf96b2fc584648678c39c6708719ee2fe38ceb1da978584bd35e10a0cf68c66cb3b125e9c63b51b059ace1675847b8b3a7a6b9e60f7694b598913d17e3125fce31ee09b3b47b96b7c4ab8d30e32f57107db1e1eea397116e112384244388b09127b97a0e317ebb89b3b5ad354b50ad85aace7086657f3ac768618624c3584186cd8ab17e58d7f32a61c34c2ee5f9875fced0ed2b635c2fcef0e12cd6b3542fc33ebc85a8d561c769c616a65476ace179664649de97861c1bb61cd75fc3126bace5a8ef3cccd))
(br 163
(br 96
(k 8 13 0x16a27cb70bb96e4a8c397f0cb5cc346c398f2fe7d8cf9615acd70b09ae32cd309b19617332c5dc659f697832c4502dcfb354114c7996c28c95645cc7d8678d36953d0a933425e25e6596b5cc32c4dab62d68f90e768c4876aea3466ed7b30e2a6c7845cc3aea5ec6585a9770c961d1b33c30ed78b0b1e5786686488a16a45c7db4a159192b99561f65ed8f0bd0972dc648ab2cd7f17316a0bd19216ab994e1db63cb73ec3ec5597765419237655ae6c38336b996ac982d59530ea9a5e718648648ed6c4584ad97b3ec3b42c27d8d6a7a5e8952d42ea54d61192c386492f6543264f8cd16e31c324d75aceb)
(br 102
(k 7 11 0x2d4eb23e0bd5acb32b635c5cc2ac204ed5d45843b471aea4583b4b507b2acaf05e96a30cf703b4ef5cc5d55b0b35acd332c1aeb98778f726c45c599561c62fe5a8779922cd7b117186136c3ab61ee16a434a10b32ac2f4d332c17335cf717f2cc22c2f4d33bd6b044aea2542ad99196769aa17915632ec39c63bc6647083b4b51ee664cb019ed68cb5d4ccaf21eecab36b98658ef5ad2f)
(k 8 16 0x27d7534c2f425456c3ed615d4e113d3b4b70c916e7b8324eb27a0bd1a69e9c20cf35cf732c33c5aceb0ef0ab5cc30cfb0ba97a659c29789789784ba3667847c31c869ad3b42f27599eba91b089312579960fb46c659a617532cd70b099e25c979c20fb17532cd69da2ea5e9aa0c961c33c5e8d685197a35a579aa1ad1e44a96eba8355752a6b0828cd68ba88525468cc397a678d795e1aa1a31bcbd5fd1b029c5bae664d750d52bc2dc5cccf0a73258719309533c5ea36979c6153027cbd0de61b466b8cf0e34bc30c6ecd1857ae663c1eca10af2f4e306f17326cb09ae6a8324e302c88938cd52dc38c35c23c6bafe34c6797a0b228463cbb86248919ed18a996b584bd354cb3dcb5)))
(br 102
(k 7 14 0xab8a763c0e1354b542c1c23bcd518232cc317302adbb5cc6656361d2f0bd92f0558b54bc2fccb2feb986aab67195718f0d355c978cb3851718f0c7b32ab8694bf19662d2f12f58ced034d572cec597b0f72ea66469ae616163c76ac6798b08bf06a9662c2658c7384584d717530e2cc9784bd7532c2ac5f98275832cc31aa778304b1b825c4ed1c11a6196b88ef3cd6b)
(br 96
(k 7 13 0x18f16f26c5a8b197e0cf2d6d1869867b465ac6590e2d625e4db1e136b187d85589f25e65821d6b2fcc73b42fc978d192f33ceb16b18e63c3acb335c0bf21c2fcb39668b8c58b0ac6c7861c29d8f0b567c0a73ed8f585731610ab21c598d7b4a10e2cd6762c5947698f58d2f38c5fc2ac62cb559cbd86a8b50b896a768d71a6b98658d358c34c5c4cb0b8b1e614d75acf3)
(k 8 16 0x16b05bb3e5fc9785e92f336dd9670d717326d8f12f1a35ad63354354d31872fe59c102ba99658445c5c4c4a166a835eba9aa19eb08bf8b099eb1b1e30e0a535467ae658d2f38c63c31d6b0bd16331d2f15717a5184b8d716b142599aa7085acb725e758b9862d8f55c355631890b335462cd759c35cb8ad679863d750d358431d2f1750c72d65b862db92c64bcb5ac25a8cb0b50d746cb085aa5e16a3ad6b0978c78a332ce112f3bc2dc979d6ba8852f4a90cf0b5a36698ea85cd8f58c19633d1b1572d66998f34ac48362ea8cb372c796b2e26957502bd8f4bc31d6b2ea18f285711b96b4d52d4ed))))))
(br 186
(br 102
(br 153
(k 8 15 0x3097a1e61e65a9a21e45483c88c93a1c6c7ae20559a12dc659c23426a8a38ab18b4bce30c79aa5ac8c8bf3bcb3010e5e956718bf065b5e7686b4a71ee3b4c91e66082d6ab96e192608528b51c26585f9710b5384d51ae2ce54cef05f95f32c3128b9aa71ab62fe3b45585f98b03255f68c51d7f35cad868d5f31e2fd732dc0d7136648b996a2acb750c2dca18f60890bd15f2dca92d42f4a10b72d654cbf32c2dc4bc4599217317e5b82d4b75c4791964282a49f1a216e4d8ab19632e509e613e10e2ccab1421da5f98f09509f2f4c9304eb)
(br 161
(br 105
(k 6 10 0x1771aa3cc27c5b8548e30a13cccf1665a8678ed1e6344c10a90478e32d49510a16a2dd5b1661da19e71982d887094722e2e23367099e19e7786799b3cd57)
(k 8 18 0x60828db145ce32d62c234271871ab6bc84a8a93b431c224718cf28ce1033c5b90abc8ed3ac08f28ccf029d2f12f2bc85066c8546ccf0bd179192224cf28c1e46c4bd14a3848f38c5b83d996047a2e2bce335433c5e8d535c26c718cb0184e333c2a48914aea8cb8c799e31e71ae27682bc5b91216e688da8cb0cb20cb99662ae62c254508892ec1ed7b33cf3054b5e1527684f8519523cc5bb0e2e661d6b0c3952e497919213e17a20ccf0892dc152679530cf1ae7985396e32d7322c2e2798850852dc793acb50bc99e0a332467cd545c688bc8bbb0e18729c5a99e16a6485bad675829c6c461254255991995e45a8d1385190539c61a25ec719662ee76853829ce31773b57b146608b988b87f1460f25a9c661c33271af26782d49514210a5382d5792d6599c212a35a665792d60a91d4b51a20b75ac2fe5bb0e5e4a73acab))
(k 8 17 0xcb2ac3b4b5af62d43cc4bcb1b6217ed18b9a2e0bd38c518cb1aa1af344f3193384b50db8c716a63da12ae5ed6b2cc2ac0ab2f4e31e6368684ed55c3cca33041a3284d88b88f21c25496a0b99ded89860a93842d4e345c2a4cc9711567699e065a2e7196b17122e33c7095f2fa5acb506aad630cef1710c718955cb197e5ec508ea96a76ab60b9956d885497e12f2fc559a21890b9b12d99a112f5f5a315b5c4b530e1523445e8618bd5c4152d18d117a5c4bf156196bdad6156142b88b53b4eb0bdafe2f6cb9732b635422cad9c20c3354ef04d96e5ac16e5e4b330ceb0ef1c61c656c953b435c19e8d86791b5ec093136d68af17a6aab62e646d2f0bd1791a252996718c984daee2aead8cb3b433ce10d708923e6592f3acb50e10b71da8f8b091f3ac2dc6a829cc13acb30c132c19eb98eb0cb2febd9c655871811e2cce346cb505e96a2ccd515b32c5acc10598c16655734d47)))
(br 90
(br 153
(k 8 15 0x354549c225e1ec1ec559aa7184bca39c605e95618e9789796e718d10e335432c719da1a23546b9e6c994a12a43431ec4ada07b936156578c738c3dcd72f454cafac231eb8831e51cbd09b3242ccab38c6b8c49e621a2fced6bc5c40e2868f72e22f451cfb35468851cd50d545c2e63d86f3241bcbd03c8c93ecb704d992558d7aa67184f8b717a6b827cd712f344f3684c10b70af99631c5b8c13b443470971354688d705fa2e0bf3555f38d5b0d10c90c71ae7984a8c92dc57ccb1971c63452f12431257c979a168c32c68b1e5c43446b8cb22ca90ed16e0c332c38c4ea5e5e97e1ad384618d70b709b16638d2f3247905eabe2dc2dc5fce314e17a6b8de16e4784a85c4e331c31cbd1a29784d8254bd1926b93e0d72dcbf304eb)
(br 161
(br 117
(k 8 16 0x684bd1a23121e6d196b16617a6242dcc3b425ad8f0bd5c42f5792a41a36e468da1754c90679a21a23425f4a9325c90990f334423ce10bd32c35c4f9920d69921470de2ac713442f4996c4cf061c8f0799792a6b994730e5399e35c6584f8cf324a922c12f2f4cb1c20926884a9924e831dad1ad1da6785b82dd471ae28e4f87199ed69921c6869711e43b41c69789f3ec16e7d8f368c5c42fa678b725ed185b8cf17ad8b5e0bd146a39561ad6c4344f319e54d7304799e19e38c5088529c27c6b4cf0872dc33d2f2f41736b4bd3246256d61c35c6888f5acc1)
(br 121
(k 6 12 0x1025d9c2638459a235c1d46a9965ac6e4755a10d1055887345af0b33546b8d79a6255ad30413d3b57108b2e2c387692a1ad12a459a21a2bc84a95267844832c558ea09547cb7344344e11aa1a26786b4c134d77)
(br 118
(k 7 11 0x18e0d538c16e4498e34c171224871c665aee09b21a698cbae21366484498e09b4342acaf2e271863847ae211257996608284d315326c5d8bf8af38c23c38ca112a26cb70cb95e2fe9e996ad8106d79730a15ec29cab2245c40de5097123c434684bd9525c4a74f4658538c708912abb8c3b2621a31e4a91e35eb897938ccf)
(k 8 13 0x28e2ee23d1715618f22e1e44a91e5b85b8324951590c163cd11592f4b8a2e1a56b45997917a3625e58f51d7f04a97a31e2ccbc8ab1aaa385dcc12c65e4b72bc2bc294b70af2f429463b260fb32618f6b4a711e31cbd07b04db1e7d8ab2dc0de2dc4db5a31cc93042ecb34bc2c63244485184b92a6084a8f23366bb5a5c40c2478df8d6b623e81bdbf2240dedf85ddad6c49534423c69410a5ddb134264b5a3425ed8f61c0c2688d697a3262a6deaf62f637a68b1ebc99e16b2a65e8a9b5a19118412a5b8a36c42b6638d72a497063c68b42548b08d11913424abaa1a20a72dd731ae12a344a36b4cf0b989728cb58d52cce1))))
(br 158
(k 8 15 0x17a31eb8814746c4c97a718d505cd5718f6bcd13cc18e549c2598434d09aa163684bd051cbd2cc1365edaf63c5f4afac625e58da138c6c4196d09b1344c49711715acf309b18e142c48b5ae2769820952e258c346869aa12a23c539a27187196135c304d88952e27982dca938417e868ea9c65c46585f952768284609c663ca3858ce368438cd72f4cf05b8ed32c0bf2a4b88cb3b45e99e17a688678ed2e2698684dc9da3445e9aa1aa5c4d70a395f38cfb0d70d1354e156c61cb88b88b8b16d88608c5ae23cc3cc5c4bd32d6b0cb1e6147305b12d6bd8978f30d115f2f4cb19b25e17eb58345a557cc168ceb)
(k 8 17 0x1534bc4a99e15b33ca305fca312a8d8b9a5e0cf28ccb3244bc5fca30cb56c224952f432c64d732f656cc10b72b67081932b68d92a719a60bbb365ccc9819edd99f2fe5cca356c09b6b55b3265dd7b38cd50e305b86a91e718d156cfb035451ab6718adaa63ecd70e31d510d38d931d532ebb83a2644d89aa31c4d8cf434548519c61b17549556c5cc354659361aa32c890dc9722244a9c6d69da1f638435573061cc15ccc9860b5e71832d7331e64ca99ae7b8b085ecd10c79971f6b98b98bd61d610bd1a2b59820d899e5188f8a999e439960cf38ccb97f4bceb))))
(br 96
(br 153
(k 8 13 0x27c59c0bd51caf9361924a8bf3ecf7053a5e6884e8619ee35451cfb1422fc64c659926b807b26cb718e7d8d6897b325c45ac54dbb434bf0c71562bc21c868b993612621c5b8ab224bf04497e63c973444bc26cbf14221c17e4e95663ccb10d196284089434509aa1b4bf324ed06f1f630a508ab09f32435c768f216116632cc91a2978658b71562e66497e1922dc8685b97e4a9d628e15630e30a6bd7317d59c2f4a14bc316978bf54c2f55f21c0f61bc5e8bf98b2ac508bf4bc3265babe59837a8b84496e5ecd503795f2dc2547685394a2da6a82fea38de5ea5e7db1e28e57c32c5b55f2a65f8bd0bd10d17a1b4428720d54345e84d8868f2ccada1736844d9613324a80f64a96e12a664c714e372664bd1552f324e3)
(br 161
(k 8 14 0x5786786794e32433c558c95ec6d0324a717b2f5870bd45c324ab28c324294d131c56c5786385b8ab28cbdafe2f623c57b1e18f28c28cc94bcfb0fb1962ac33c2ace3053956688cb67c3ec518c9196d883ec7b0d15b438cc916b15653868855ae26598e1561772aca3192bd9573b430e67855c63a7a11e31c5cc9f09b2e6ab84e996439da698519ae05099e27cd31ae0a531e68834cd125476aae1a22ee344ab5ec0ed6c4ab2d61966998e79814e31c6f34420c12a53b0e678b70a38439a2539561c67682546b4bd61cc90cb1922ad6b0b714e0cb0d892a6493e17a29c2f453b0e6656f51c2dd6b04496e32d2f3eceb)
(k 8 15 0x2545284a8c72f65b845d8931e6a856ca318e156bd97a036b123785f88bab6312d1aae19955c9b17d10d0d36156b043ad6c48beb3263863ae22ae31d8f058d853267daf6768d715f1ae18f5cca30e35ec35d6b3dc17ab582f56b2dc5acc31570d157c2fced33c5ad2f3ac6c4345a12fa2ac2ad8916334c5bcc78d15ac34d713cc2d6518c2af611f09b31cab06d09b15b344a30344a35acc73ec678274c70c72ac12e6898528c508c932c1a232d5b2e6699da2d66b81856c4c9ae656ca315b31c09b6ecab31e2cc664c95ece30e3076b622da2f58732435c65ad61925084f8d72b62dc6156b0cb5ecfb3ad47)))
(br 118
(k 6 9 0x12aa195611b30c50c9eaae69856cc28b1a7a26cd331c21ccc84bd851d612e3ad6d3ec27a4b9a6688638b7052a5e9997e32e11b3bc51ca7136b9819ea1b422363624c8a71b4d10eb2fcc9)
(k 8 16 0x7b84bccb1460999ae5b8a31325ac1534ccb732cbf3ac5cc3ecb587d99619e136979532d625e65932758d704c8b73a62c21865f99675a662f20cf65c4bc50cbd92a4c8a316e146659d635d470d73dcc9012a4ca8632cef1e669832cd72e40bc9562fccf25428e286678972646599212f10e648bf1560bf32cc329428c6f52f05f98633ccb0c90c94bc953ac37aa181d452a86558294ab11216e4b92a34cf334433c698ab8758c750c658758c90f631c538b32ae978324688cb3ac21d5b4cc0ba1a6d09963425ba7a4e89787587d912a38438979d6a18759960c92eeb094625e19628d5b0cb3ad3d2f419e6b8c71660f6558d19a11a60a73ad6111f1771d6b08649a21f644a860fb6c53d2dc0c93ecb71d61f66187599e31c4cc33ceb18e55a5e28634cf3254e1)))))
(k 8 16 0xb58e155c1c26a870a861aa25e70aae1c21aa79ac6d886c4e31e64284657317e34c63957119156b396b62432438cab1572d659859852870a3234c1733bca5324d530c1667982accb16e8c8709a6688719dac981225e8c961c29c5f85cc8faae4f81364ecb597eab9120bf55ccb1227688b87189b23e76853992bd86a81c66a9562fc699227b85184f8d72e647d573ccc10e11aa28e355731ae2765f85f9de15731638cb98ab9de5f8c711717e4282e6539c20b2214e32ad2f08faae608778af96338c32438ca71dab98ab05bcef24457ce30a755cbf46c5cc46429d730855e4e10911730a3215871bd10abd8bd98e71a863cccf0c38cf30450cb9ad62fe5ccb713d3cc978768718ed4bc26cc10609aeb58b58ef30cc90609865e4b58cb16b30e16b2dc6794e345434645bc624ab830d3d5cd5f2a62fe9d96b2fceb))))))
(br 140
(br 121
(br 162
(br 106
(k 7 12 0xba8d163cbb9732d6306a4969067aea614295731755ad5316918b25c598678478d12cc5781bcb32d58f1950ef4cc3449724c1e42ccbaa2e5a4c28c29a20971aec2a662d4a50b9b0ab5ace2ce15eb58c195625c524b50ab12e688d19a64cd59)
(br 112
(k 8 13 0x17317328cce98a2e40e24a88d169095146578bf9ee23e6995a4880950f959d8f057ae6bc94e628ad0a715a698cb2142e67c87106992a314851d62e659c1c4d71a6b483dc9e9671c4b31930d35a44b95a5a842825d1f34c09529c47a8659c59dad0c792e688d70d7aae59cb32d45a45a95aba82f22cd8327a0853e5677142ce5995a1436845fd99063aee63d672e60b368d9130a2aebc8b39735ac5e4c28568d0af2408bc9852dc5cd6b54d750ad5749d)
(k 8 13 0x2742b24e8518a92944b9fa6b8c71962ba678095214604c78caae60af5cd795d4a7316699672d435c28c29ceb66c59ccf0bc99e15922c549aed58678548518ce952b383c9626bb322ce1675e5732bc5640f2ac8a33ac5693a0f61f2c182e99e564d33141de2a4a512a14a04b99e4a8b5065b6252952ba8518a50295655cca90f91662e64b8ba99e2b4b522c5e466466c1bcccb2212eb985e4f9185750d42ea55893124244549322b49d09d16a12a5dc5dc9d18f5cc9734cd1)))
(br 158
(k 7 15 0xc08ab8684b58d1ab255d81354689661655d4ac9d62ce1653455733c354ba9595a4b50d522e036b6a0dad2aae59c355632d435495163654b29852d633219e688cc8599861667c85ecc58de34a6783ab1e5ccd12d6ab85bcd11a6b1aea12a59c354678cb0b535d575a4c1)
(br 157
(k 6 10 0x2d433cfd182588614d718519e2ca6b9fa3023543f5656f4604344524d7654605652d42944e8fd097355990b518f3558d19d2ae30455cb55a567)
(k 8 14 0x65cb79af06096d2eacf85b59763ccb025cd5614b49de1812eab59bb0ef62d670b18d311f304294d71de16a35c709ee1aa34660ab20b52f6ca860860b2a61cd559c182c19672a5810658cf564595670d72ce628ac9870af58c33c6b852a2e326c3ace6a9fa16a0d32d45fce11ae2c66286b97d3058302d55730434a58cc13155904a9a2314624bb8cf2d45944a8d718a60aceaea921aa5dc7585f4b3ac2594cf0c516635c678654b52d66ab0219e1675dc1f4cf35475895045b0e1d66b8b908b1665dcd53f55917d1a31a55f4354355816755918159435432a6a8cf2cac0ace60812a26cd32ee3ac1bc498b733cb509530e35c2fa4a84a96a699820a75dc5984a9a635ce11a10b896ac79aa0cf1a65e429d6b3e47e85c84a9a6548b984a9a635cc10750ad2f2548569822f21771d6294a92f2cc860b5219e3ad91254d15945dc7583ac952f26784089517f5c4b50cb97f72430e3585cda1254c1345595d543))))
(br 117
(br 161
(k 8 14 0x30464aea334ac8594668e11650a9182cc961181564c927c156b294eb5816ad78659f6ba8bab3213ec38c3a7e2ea334c10fb31e4fc3247caea19ab899916533260ad65b85146b98a19928cc91a20b755cb099a19a2ca9e9829d816a708a518e4386383048729cb106097529cab0b798e64832c588b50992542d4a332416a6499a4f8b282144e9922e6254c119f0955cccd5d464463cb79595e425cbc8bcae6ba96b514b754c3042c2668c10b099a175584b29824a863d6531463c34a62ab206092abaaa6c38ac94a5381716445c559314fd2ea18a5485cd750ab2ea2ea53ab22eab099abc8564c782acc10c154ca55d4d10b88b2956458c130e0fd4fc56468daf30eba869559305771953025d45d41bd9521c564c09755e4584bc95961d531652e22ca2a64b8b2ae6ba8608bcaeaab807d0a72557310610e4bb2a5e575584106d1ab22c216129d7561d8f2d4cf)
(br 101
(k 8 12 0x2d4ad8609575dc274588c10c12fd5f0c33345642b6af9621925f8458bf33466549064a926081af56cc5aea998c515d2eac293aa9830d532d615363c2fc58abe0b73356b22c664715590629867e93a0d119a4e8b5b32ab86882a4c333442832454caf9862dc652746b4324d12d454caf8b59a2295855d545056cc35d45d4b7066854aea3045a986171334b75ac1a25299e9e8648528c533c63ca70b51c20a9aba4f84e8b52dcc9066d5b16d54cb533d750bf1730b132414eb999a15b324bf2dc1824e8a50bf3349f0aeaea334e15ad3f)
(br 126
(br 100
(k 7 13 0x15715760c2fcc18cd57c314b2aee16d2eac58ba9de17e6b8c3a92a98668afaba59462d530aeb06ab96b0548c333412e338faba814627d832eacc8aa0a3564ba8b117e4e8a985f98f5ac5640bf665792e6c18b9aeaab8b58b5b06bf8ac86baea2c42b6bf97eaf916a285a8ccaf22fe1ae5e5755b46446657516d5e4acad63062fea297509b0c19466b96a2fc2dcc55753f1611a31f656ca31612b614656d83322598ad8fb2c53b)
(k 8 14 0x2a616b315590b5ade4cca997e17e292af843aa64ece318e2d61164cd8b0c78a2abebf8b88a95e4a49ae2d65982fc6288f5745998956c0b35753f13332a5741e427ca95e5450b32a6a4ae66685a862b36514334a28a498aaf82e6ac982514baaae29219abcaa612223e6086694e2ea4c85394a19a29ca91792ba29cb10c4ab65b42babaae65a8a995b2e662a7e16a2c266a7667855ca99733145e54508f08f3bc2f6528abb4aa483d816e4a8f20ef1e57b0a927c7514a1991e45991a0ea16423c792c45d4a15142cc778adac25fd3b334c3))
(k 7 14 0x668669694ec062ab65a85fb16c08c5aea575530a997e13d604ae8aea8a4e85f86254928a6693d66456c5157327abaaae3162eaad9731692bab0ad62b64ec60cc08cab5a6142ead798b18a35c324bf54c67d5d1831830cab065a8c50c55658119aa4ac20b70b53255d0c53342e6ae95b5d42b666ad22b65fd594fc35cbaa7a0c1986c08629772b216aaf9835745fcada7616a2ba62a6605399ed196b1a29e8186d18d12be17e5ed6b4f57555cc1))))
(br 119
(br 126
(br 106
(k 8 14 0x2bc2bcab14728a5184f93b28e4589d859ab60cb146c28baab6a98b9a8e9985d45ad3b56c9f8614ccad6a28b5a8eca824c4d84e946a994928ec38051ace274ab5dd450ab1622ce25cb34ec2ac584c708b565473ec59cc38bf13f1850af6754726627eb5ab21595257113f5d4990b3a665a417212a50ab6a29491bd2b25a466a8e19a28c1c4790990f24e83892a5280d6aeaad866ae65a5832ae342654acace2f6664c29675ad45167524b30254c71463c89933cc3)
(k 8 15 0xa28f228c4fc61c3c98628ca535c2e430d4513230e2765e94a1475745649d97a4a851cc317a548ba95a678528c30cf27e5e9620538ababaa285e48b294cf3242ba33c5745e4cf51d9513f0adb566797b26627e33ca70cf2e645a8a28a192a9aea2ee28a254cf27c17322c17b1bccf57453a8a214b116b14533c33cb594e4cca51a52f415b5cd450d784aa8aadaea2d2332a29492942f64eca5037af65cd452ea67834ea2ab617e13eb99675ac59cb09574ecb330ccd))
(k 8 15 0x27a056d3d30c6799aba96505d57934cb585d49d1a62ccc319e0c334c1a6ad8cf5e45acbc95d66456cbc96b5d4cd0cf0cf30cd15141475ac51c9d5745a44299a1861c23256b16b1a25684f9470b9ad6618a533451c3346485a4ad14a61ad65dd7f5140a294a649522a60c3294d115b16b614ae93d3849d15316b30c2fca53342ae6899eba9961752745d4cd58428e2b25845acabaea618aca662ae4f4a382cc8927608b225470cc9712cc4a8f212a509862ae31ea998717f2c2a3a66b499a1563ec13a4ecfb0d12d2a3afe2ce30aa99474cc1af1e55b2d23349d98301e46992a1af6b49d09d61468ab6ba82544eab6615531832d235e2ad7559cc317b2ea345570c0ab636213ac08c2967684ce8c0b2a302c6b860bf1852ad6734acc8c286590e2bc56cbb99919a4f86155b0ad93a615a331a61864cb3b5665c615832ad730e092a1733164ab3212a698cc98308534d855a56b514d5))
(br 113
(br 126
(k 8 17 0xa298e32c5f859ca513b5943ed5d1771612cea98c2a9251c5853b254276c794915d292b196a608af84a86096a35c3343d94e2b6578539460a723c5790ea3857cbf0ad8fb51cb1ab254cb70871592dd330a99a5565430b2ace2ce518b499a9d97a1650a32d44cca5304574cd2ac4ecd282bcb551c2bc63885614b2856c4fd530fb1a325547304a28c2a765b962099294525651852ea4a84a859c953359516d36a13f5b4a4b462b630e50d59694525650955d4255952d42ca4c84586448b244cd02549f9225e96a03897aa389527e514b15e451c17956d472d45e45aaa634e16762cad96a9f863d732b6ba945574cf05b53f57c4fccf15f4ec35d4709f9435c42e29f851a8eb683296d36a6354961c1850cf2f460547306acb0e4c82d49f9435c44ab2a27616351c9d96e16e0952dcc10b72ed5f058cb75dcaf97e7d8514ab1452c29d8b0863caf5654718f18f57c6ec528b72fd534ccd5)
(br 161
(br 96
(k 7 10 0x16716108b9876955916a32a565650bdb2a35e6556517d5649505a8b299533c9514a35459cb196509b61cbd4f58116531e1612b2c791e4fc6b45793f5dc61c1924aa2e5dc16134c9563c12ab29a26787c8b087b14e34c951a2a982f64a88b98eb293366575)
(k 8 15 0x1610c91325844ccc39aaac83e8e29611895949507d355670ad9633541426a97a2cac48b28d52653d15902556163c325591594fd170ad97734463cd7ae21a67c8c793f15e4a96e03eaf625461dad564c79672e203cb36b397b2e2b28bb8c5b1e31eb8ac26785e4cf27e19e6483c87c96219e34c9563d535d42ac528ac8c3aa62b233d170ab5dca31610c3aeaacb1a17161c8b84ed8722ec69333540856546aacecc99a1a23241e4a513d3220f963d752d423c9d8cd93b63c29c2d4b718e16e354af5dc2ac5d57b0c79652d4d109918f3559505aa7666c66af267ace0699928b8698bf92e5ccb717712a0c22ee489a267ab21752f25dd9f19f4ec4ecb70af1755dc5d4bba2e33c9756c1a65b8bc86885b96a7c9772e6c782ddaf15616ec885385a92e648344b763cac9811750ab335791810b75d5734fc34c64866b2a0a3324c796a2b231eba9a21672b20d63e5752d45cccd5e4cf54d45))
(br 176
(k 7 12 0x30e19a304bf06097e325af0b70b73055f059cb70b396e3245b4d5604b50bd9aa6142dd5d0b72a667c678b6afe57cb5304574cd524254b686a9955a43dc2f56932a3622158505e858b0ab49aa35e4a98216a6680c7b0610ecf96260b0a0b12b6608cb19a5a832ad7ab64aabaa3859d85016e6a9f6c2ad25942c64cc956546546544a85fb02608609672d232ab196e634b50c13353b)
(k 8 16 0xc118b35e0b76bc2ba67af219219ec7b169f868a8a1a29e96a0b12b22ac57ca545c38553334634a2826cd28bf45cb18ab30eb485f89f835dbb6642fc5bab616eb39595145b4c928c514af051da55a4ac9490ada7a5a5450d2ad2b696a33a28ec293d0b4b0aac830ab48d1b4aa3ada1462d4d2a926083057b0bd9822dd5b0b31b31a363d5f2d457c57cb559c16e5aac615b2a62b69e9712d4344c3ab234e15b5c4b55a42b6255173353f18f05b8bf3056d4cc132ce87d85997730654c6498f25c33c6b2e64a859daf15360caf87dab22ce4cd8f1a6c28bf899ae60bb45c6688b8bd92e429a31176547dacecc8af87d345455d4d5))))
(br 112
(br 106
(k 8 14 0x11212ac68c698606d2cc22422e5096723c284b32f455cad92ab4830cb59692cd61056cb34fc9e943332ba99a0a49632b69e89e99559cb0b0213b28e5e93f0711429ead215b19e9e8c78d150c9faea5a8cc83ed6715f2d659c7b16b18e2d635cc993ac18b99a60855ad996142d69e834cc1ad64a863cb718e332b58b533ab3b020b596218e5ac8561418ebf8da0d3186ad9732fe4aad20cf5dc1f62d48bace63ca98ccad6c0a8619634c12a4e8b5604ccaae0c3254684d107d9262dcb5b0a12a1a2c882dd772d64fd990a995b2dcb59b1615fd06596b4fcb482dda12d6adb762ee30a0cf59cadaeed0856dc557c274568adabe5b8afad659813a56b3214345c9530a30ab58b50b53458f5d545)
(br 161
(k 8 16 0x5b8ab99eba92a5242b617b29cc799e196bbaeab08c50b3b12cc86789e96104a8c39673e56127aca82b4c4aceb2b022b622e54c0ad3e5532ee5bac20c954ccd8d6aee1ad1f2b0b1e6781f2a998f34c638d71660ad3e4cf1531f22cc679a2b2aea5a856c6656b3343324f57527427e116ab9536c4332244c56741d43e49e96a2f23245992aba8ba8cb1172a66393a51851834cd89224a85ad3f09533c12a205753e463c6c4caaa65ad7309527e18f5d4af25cb50f933a5d45a8b98cf2544499a2ce2f225454c972d6ba8ba9792045ad73274b705e4c518eb383e4cfaf26689f96516556d9102ee664950a754cc796b34cb70a72ec638cb33aba90a09d1762bd5b1652b613e29d5309d19a5b844ad6658be82dc8b92a0daa9aea19554cad8adaf26683449d0da0da489620af56c9fad66981564a94e2b62eab384aaca8b8255c1332bc8ba891344cf2b545)
(k 8 13 0x1671772b6aea92292668668b507d9ee3355d51c2d53b035c8b0d734cb515d274314b386990a2542b65cc5989759c9d51427435cb54f42b65a82ecb593a2d65a8bc8d156d455d45ac47c4487b19e4eca706f106b383155d28a5d55b0ad92a15d17545161314b33344ec56d750ae99a2b6a2856cb499a5157508f17547c6796a6185391f17528a6797617d2ea66827d5b13b33cb314e18b175306ada8a8f9a656aae0ae8ad2c49e9225d44f45acad2ba5842ee2d6c284baa656c5acd15145e4ad8d12d657cae93d0ab2ba51a7eba93a0b35145e55b059a8a1992b4c4a7e5e49ead61770d14fd452b627eaeaea2925d56104fd4517a28eb99571455fd9917f1734fcb0aba5d569334cb)))
(k 8 16 0x6f5a44e81f65ea8eb08b486949e97ab582c53f2922fe68cb0a8eae96a59417ab494a5d45142d2b596a2fe16a2a44eabe6185e8af9535d4cf32c584ba84ea8a14a54851c28eb0aba5acc517918b575450998ca2d6a2aea6684e95d099aba147574beaae30234aaba925a4c514a5943164cd575d41733dd690a3abac28a395713b58451d693142ae9e84fa7eba8b4acab59820a30b95d42644e962a28146c0aca6085cd451455d42ea5e54528c2f2a9ac22c26099aa19f23f4d7))))))
(br 125
(br 162
(br 161
(k 8 14 0xc92b5990ef344698ba8cc86496e2bd2f38d7709798a17f2f66652f173644c93ac5fcbb85aad64f4f959432c2ea648b50af344e31a62fe6a8768d53bc196768644b7344648488c9b326a94a0c90c95fcab0c89735fcb73ac344778688d299275ad6ac89789796e18e1760e15d4cb0b734412e5d9aa0a52dce34bc3245cccb8449733b4cb076b5e688294d138caf1731751aa324d13bd770e11ae344f959c35e1a26fd912bccf869ade1af5d57f05b9591915dd7f0708d7396bfafa18e23c3b432c64afa57b5e8b828cc71cb35c5d47695ecd86055927a2422feb3856870a7a27a77b460d3705975f4cdad60d72d46289e96e5946957909099238c2dcd30699c29eafa1c61a328cd71aa1c635c6a8d12dc2fa5e52134d914ed5b)
(br 173
(br 141
(k 8 15 0x35e1462ea7093e1752b2e5863aee6fc12abbb5e2fd1704f57d384d78bf30c35c1ae73ce10c28de34c68986578478324e331c30cd70ed2bd7f1de0e12fe2fe6a98635c9f0c9186354bf0af5dd830c31830990d12946191e638768e12dc0f630d7f35c069ad264465b3e768ba856b064f4e127d470b737e1a2564c1b4a18e35d7f1692ba34ac29de0e159c778779a62cebfafa1aa5f82ec6989d2ee5fc9f0ba8d33846a4ef09f35d9f17eb9ad6186186c28b397616a718cb059cb72e46bc3d983324c717e1c630aba8bf34c644d103d85a9592445d4d32dc638bf354344438c18ba90ec28d4831c87614c886a4872bd673b55f)
(br 126
(k 8 12 0x67cc18c1b5a684605a51830956b5910c90bf35c3064a8a33857d0c316b354306244d53b4186c18c0b2270b0a1de47c1923286bb06bf830a51afa326c893a17d30cbb8c1ad62dcbf6f464caf97d2d618a1666a852992ac857d932fe565910e30bf8d72dce1159354950bb96e13a6184ead6244bf6ac0b72d6768a5186658224ed32425c6b8bc830d8521c5e4b495a2fe5ac5b92ab38b394635a2544ecc1b0ac89c21c27195e1773543243859d2a433a2b45499235eb4b5a3422be7c5690e11aac199161575)
(k 7 13 0x5693a768578ef1c248be213a13a1812bc2957d484ed042ace70b8a0e14f43b52117e698274569922dc0ad5f46455f044abe64a42614689da1b91a24e8a9385750a32b230ac182dcc732230ab588b6ac4f45acc29222d66f5830d0b921ad73d816449d0b316918560c9504fb0a255590951665f9a616a32468569085169324c892a0c19a116e3c8c193adc85bad264585016e64b5a4a857c5bb725a58534c2d4d15d4d5)))
(br 143
(k 7 11 0x7697b0e151c2dc2fd5f0c93ac5ccc18bb8cb064c7b614b9986b39c2192196ba8b48c95cc3258351cfd0b99775645fc5fcb71bb03dd9161425d9330d8359c322b3aea07b96e04eb0a5c4f729459afe16615abbaea1662959357cd5)
(br 158
(k 8 13 0xd0b765ccc19715a4d51690ed1b13557318560c3b41666a96ec9abe08516a6582dd7504a8ad2dc5aace5940b395a37986b49c21226442dcb513a6882ce4b8cc87babec8b0a1732be7b9bb5a45a85293a1995ccaf88517503c946ccad22be4e8ba96a599aa9783b585185052a5ecd8c2afab39650e10cdace6aad20e10e130d6760c3063067080b75ed9f27cd55a54746c30a3ac30da1065b46b49c23e45a43ac5d4a532ced0a10bb18e30add84a869b0a214b35a45a4b53556b)
(br 179
(br 106
(k 8 14 0x37614ace9750c71b925c2eacd93a508275cf1991cf60c9719b09792e57c63af61da684665d160d7f2eac889784e87790a528b515f31d930caaf662c9d84bb2630ab99172d61910ccb22c29dec1863abe2d4b3028c59a5ee78c2b3a64cba8cca920c746c5d85f8498c2b06bf93a17eba83c860cef294499592cc0951e4e32dc2fcf764428c5b8bf04ba364885f9ee09115f1ecb70912fc644b3274639422ea1812b52f17e5a8224c896e2fc2fcf719118e77992bb85fd3b12f376c182cc2558514a2b464a5e0a32ccd08c7192bf86fd5f0df96ebbb3a3064bdbb66468cdd9ee1de45c6fcd085ab2e97862dbf166af86652f1bf57cc912f6ec68cd69a130a186ddb068d8685ad3320bf1debb85fabe599bb5d569)
(br 126
(k 7 11 0x9d2940ef2ac5d4bf22e0bf2956b0b48a521d5f3b4cb021caf146448d732431c769c62d632438da10ad0e08da15a54b72146d186590a06f30c955a427429cbb0ad2bc2bccb5dc12f25c12e538de1662fe4bafa5ac2cc4b96e618d7614e1)
(k 8 14 0x322bb9852d2768bb9a20ef5dcaf9c22e617716a614ed29459ad60c9b22614274c296910a658c28b483d89d5dc52996568bb8c89a21a2c2865986ba9da0b32d2e28c18d185bb0a59832599064b32c89815dc2dc10a65b326542a5bd0b51c55e4c95a4ad01c45995e6282bd770af2cc4b8b72b42d25684490a64b3a2d20b32d256992192b98b498617932cd096b614684648b5345753845d4578e10c994610a28c5385184496a5bae62d25699271a5e2ee0baaee528cd92e97852abe38c0bb4bcaf8215692fc28cb718e2d214e2552f2d4e332438c275910b72d4d10c8843996769de1922ec192558cb176b48c30b48569924495e15a2744bcaf8f65b84a8d1042b3a629f20af4bc6144bd735ac2bd5f0e30b957cb72cc32645caf2fe22ecd81732ecaf3b42ecb74bc2bc979860ad344674c360c973842dc60d6935d1b)))
(k 7 14 0xb281a55fccc9d6648d10c99aa3443326ab0a0d11c2bbaca3e5734bc0be99b306649d6314768d51a297ade0c1959324eb1c63842dc16e16e4d89d6a460cbf0b3384c919d0eb264d10b717e15e689c697811276aee25e17e4bdab3acc98f732c64c3725b8a10bf93a648bf96a2cd770c2a5e5fcc994a6a82fc689f23541ee6ab0a25e3e4e146d5f))))))
(br 158
(br 96
(br 180
(k 8 14 0x2149f18f05cd471c4af936136b185ad472c663c5d55f68c16ed195f17eb09aa25e48451c1d56b027d6b2be4bc8515f31ccb61434cb5199085484c78c7a8e31e57cd3063996b1aea1a31362c647b1e6a9da1a551c2dcbf05a96323cb3b1e14718f1b158d5f5d4d501ee16a5b8bf62da50d2b1659abe306a386a8bd1621eea3ae69785b8d08b52f421aa38bf25e28e2cc26c5ab1eaf9aab09c60b115b2ea5ac5ad6f2f4614ba9212945d55f69451cba96b2bec7816a5e8ba8893558f584d7)
(k 8 16 0x17d05f9c62fac1b0e63d611615bc38cb0ac61d634d6b1851d634c6babe0c709d3aa5ec638599465082c64d96e12f6bd6118e2cc5f96a6a8d28b532c51cd713b28e28630aa3b1e1434ecc795e22e584bf1930b996ab09592ca979c615b2d461431cb55ac2dc5eac216a2cd6512f254eb6040e32545945514abe9cd1630a525eb295f6946ab321120e3594a509795f38c8508b8908d71d6b58cfa8ead83ada518e1da908c2ae22f617a215a518e485a957c31d632841520f9594af95b29456caf92a6b8a39612b657ce309d34c5c4528d3057d21294cb3b57d12f09b0b9afa63cc99c6af84bcaf9c6685610c4abe59c909713b463c63d5f0e317a2fac7ac2a383551728e57c4f8c31aead8bd8b0abe68c2dc9509f2de4bcbd15f5c4eb2d575))
(br 106
(k 7 13 0x1630869da2be71ab613e2d6b78891592b652831d5b2c258c9760415917351cf743415f584f72365acbd0b5a5e25ea39610ea91261cb5abec78b585eac2dd8b08bf2beb18b190d08928e28e2250d63c2c6afae2baad22b657c24cbf1752d227ce12ccb5)
(k 8 16 0x50aea2d269809f63ccb16eb49ae1652b46e4a396316314719f56c75b72328dcabe186254698f20ad8ca56834d432557d0dd8ca2beb185b8c30cb5841bcb09a65686192ab4aea708b4851d6934c5a4c73b46895202945b8b15ac5eaeaad8225751a202745096e758a55d4bd57c0b4aea5e96eb081961da8baea1ae5d4bd56d434842c2b4856c56c59a8e8d82bd5b50c979c6027cd317eadaea10a5d56908116948457cb4aea65865858d750c316e908ba8896955b065aeab498e7685d4bd09d05f97a2be97aea659d60a525e15e498ab5d456cb71d6634d101aeadac25b92f1615a45a4ad15f0d13ac1a2a396605e93e2bd1b15a17a344b756d75057d615d58d384b5)))
(br 157
(br 161
(k 7 11 0x16705bade909991a50e31fac3a9218234c2fa7195e2da5bac6163485710d10e358d8d02dc1953ad6f325211aac898d584192384fd59435c6a8e306952156d490d50c138d6706aaceb887783e59135c38c6486b9c22426996a35561199034abb98271a5e2d43856719916a34d9159581)
(br 173
(k 8 11 0x2c42c56917e16a1c6b298548448434d9f5742bc2dc324bf3ac0e32fd7d0b517a324698c55a56116f0b518ab486fd835ac242b08b0ad26957f35cc10698d293ab58695490bf574645612d42c22fd813045acb087198234a614305612d65fad26a8518b30448b2ac2354b708b13a59c589de6485898512a352354c284ab221aa594b12dce11212ce2422ba4a8de18657da3185584584a335c24c5fcaf84a8af1212fa58cd2afe162af9825b85b84a95e28cd738cfd)
(k 8 15 0x32a6b45e8872d56905ead26a810a7187b96a16a698c50bd1ad2d4d71830c28c2b1e36863d9d3465e9ee6aad2608b48708e32c4fd584304758758c50d71c660862b0a0bf0e13dcb530a0af2dcc518516a3246985bc6496a6b87598a60832ab785b4d73762dd8f3dc38a7b89767c3bc6ecf717e67cd30ddade1853dc6149f63ccf9826aad2b08be85a9651c25ac3125b9aa182312c29ae7e86085b9c21826b86a86a9ee1aa3242dce330569585675742dc5a8e318a384214132214eb5943acb53242dc574c50e10c09d65b96ab08655772ba6a8b399f0d11c62ce31659ce31d6c0859ce35952f0714ca96ac0ac216a3143159f574c102cc5b9122945946498335c618b5051ac2629d625e59cd506a912584255852ce7082da3a8b194a254c10b19825a85b8c1354e33f549)))
(br 163
(br 174
(br 123
(k 6 11 0xd52ee2d25a86b8355af52435d7f14938c5f417f524a3694b4b0a60813e1bb5bc60d9f31eb482ac998b75a5af354c101aaddade306cf86a8d9b02bfad25dc1fc35434c304559c6c191ed796a13a166304b55f561)
(br 172
(k 5 7 0xcd9872d21833acbf85fd85524fd05a8c15b4285855d457d1b)
(br 186
(k 8 12 0xdd97d060afad78c19bb30e2ded796a1a1694182d2aee1d6c395f0649622c25ab5eb68bb9610c116abeafe0c1695850eb2c2bc8355871872d41aa51835585274304b705183e6c2ad67593a6586a9fa1d65ab4a5f51f09f17f17f27cb50eb32434d1f0fd3bc3ac63821cbc9de7e8c11a91a95fcb50d49de64b361d62d43bcfd0fd67c3f465c3bc7eb365dc225956a4b10eb08f38cc11c70d547cbf8d49de192688478c138ca36945fc8f8fd13a2c227cc15f55b)
(k 8 12 0x1d63045b434c23ce356cd5060ad218a998c39332d45a4c38c15ac1c6ad8adad26aac21613ac3855b05bab6719fa13a30a1d6bf861ab67e834d5b5ac2fe7198230a56d1b1851d616a718bf8699162842fe2d4d708f25ce33541426a86aac22b56b0d70951aa2c25a9c68d8778619c218e719fa588324eb1c661409f31464ac234416d63c8f38cc10bf93e31c614d70930de718718d763d1b0608b32eea48c397f47c12ec389d182b08b499f23e142778e356cd528d83))))
(br 126
(k 8 14 0x2b61aa08f61ce35842d6b0870ab635418ead9c6b484f8c7161028cd761cbdab65a4ef05589f18e13e519927585a4971853ac30d611690a356cd73845845a4d70b49612f4c738d8325e0c192e30a5ec3b56332c5dcd547c2f638cbd0b10c738dad0cf98e1c28f86a96237a19635d9f5e4b1b0a0ef32c2f45a58535423ce31aeb6ab62b60b538c10e5a9d6355ad0d70b517d60c2d5733ac718d69aac785b8d51c6c2ac2ba8ad88b0d28a531c79089324b48c389718e18e182c28b70c716eadb4a18e16e6095b3245a85bad22b62e64b8c10469822458505c8c16156914928ccb3b40f261d5b2d222cd70b51822f422c22cc51822d4cb0658b52f5751991735242ac6b83c96e6285ecc521413ea18d298a5a86b4b514aba992089162658659820f25f41e569315853ac1496145e85e96a16e4a98216e304b48ba96d2d423c973542fe2f658d5f2dc08f21d692f4c738d59)
(br 180
(br 96
(k 8 16 0x5fcf71ad0e36152f17f35c615750719aa063c8f38c13e4d9775d4d53dc2e614a5ccb705294ec19c637660cbd82dce3186b99aa97ada16a0b13e421a648f95d4ca858b0a31e35a38833ebfb5a1eec79635d4215852f4e30b134c1922ea3683dcc91622dd8f2d4c29ae16e6284341c4b197a5b863dbb35c60c5e85b8a343460c51b4612f6b4baae60b163c59b0a16eb19c66aac203b4b1b0aba99634cb0a3e1922e6192b09ae2ea324ed0d2b0a6a82fe6a825cb35d4950379615fca30c2afe18e2cc614b757cb138d5b)
(k 8 14 0x569ee18a6585e8d70b08b09d6224bd162294cb08719656aea0bd5846584a8c2aea698c2862ac26ba3619615a2e65accb0c5325614bc35408f38d1b15a6246aab635a1a33dd6d5fc34c7187192f16e32c57ccbab62b43544fb76b6aea0b146c1c66b55b5d497af2068d7f17730e978d6aea869aa25e65ae62ea8f8c3830d9538425e192659d6ba89786496e718659a60a93aa1b51b0b12f42c4b735c3dcba8978755751d5112ca9ee86838d6d2f4d5584b5))
(br 186
(k 8 17 0x23e17731e6f5b53521d6d084a85eaf61aa2d42d4bd6b4688bbb320b997a4f84fb3217a3457f04fb3ac79d660a8612a2f4688d48d49a20955e5ad2d55b0ad9420d547da56143b4162658ad992758ad9ae0d70b714a718f22f66a86a8e321a1d638c6a8768eb695850e31aabd94213e434162afab6649821a63045dc7b9aa3e42f4648c13ac6882dceb35c163305a135e3e4bb847ab64bce32d56d0568569f23297d1923043e45e8e13220bd304c92145cc38c6ba1a6a83857d17d3ac3c80b763c653acc91824e8568b71d625e7180b327c549921925b8af97a758f91a234c1f2b995f38dad0af9821c6ad8b98af9c6d69aa18215f25ee594304fb96b98b73ac384719f21c61f2368eb0b99d6438599aad78438d55dd8f2d44cc2b4c161561)
(k 7 15 0x38c62895159355431831852feacab60afa365fd593062be2546957f3dc5ccc2a5ea48a496b2b232234aaca860e32ee18275ab29796a0c79ae628718292608a49c6da875b2a648d30649d60da609ae2fa25ea49c21d62b67197a29238c3dcadada6a823ce314631e9785b9c27c96a61561)))))
(br 164
(br 126
(k 8 14 0x16d2d44fabe17364ca517d15f3155b030452acedaaee0c157d850c116760cb197317317359c2fd635dc604aeab61631e458ca125ec282758505296a0bf30a4493abb95b18504f8e65f982af9aa18a0ab12f274c3aee2cc4bd8309d30cd53bc30c0a54845fabe5b82fd7702e6b296e2fe4fa4221c1835957f17d294bf57c5945945949b5bc5f830cbf57d2f324eb02b6909592dd5f1aa16117eafb0630cd7059d2f30a6085aabe16717716aaf97e25e57cab35430e2ce97834a5a963294448b357cd5057ace30e59d2f0790912cd5f15f58cc12dce30614b192a584c30d512e2bc2dc38cb52caad85948712a16e6a966b385986aabe166b28c94bce1)
(br 174
(k 7 10 0x5edc51836155f1632bebb85bab616a15b2dc45c38d673057d0c935432c3ac708c52dc324146c396a6a8384b51673157d5dd6117d0c12b666caf9a535589070ade5fcd78d78bf8e306bb065fa2ead8c397d15b1f2c1ace2cecd80b53dcd530438cf957d1b)
(k 8 15 0x1d62dc698979da32a25e7192a32412f2ce71831cc957cb1b6a1436d4eb09d1926b94a095735850564e3294af86155f2da09f57ceb4bda515f15f2b207a1c5d50c758ca10da32a2beb693a32a17e3696d2f631cc91170f757c0f76155f4bda5354326b08b0ab62b2a186a9632b6c18b997d0bf8bf354a1b2abb87b9a5062cc12b6e287c8b986d305b5060ada6aac22c265abe0b7196758b09c219230eb38af96732a2ceb69a530436a254b69823dc5783197e1a53046496d2dd7338c15f6bcb09820f757c5cd6d64c655773552f2d5810c10e32d42be5b98a0e356c2d43acc50b1afe2fa3b4af1decaaeea1816e628b5584cb18503b5852343bcc934a2d4d102fca51bb17eb2961324594658b795f2dcc50c9344eb0305732dc304ed09532405badac3aee16526d932d4e34bd21)))
(br 172
(k 8 15 0xbb86a5770b694a14a14a68a5e71aea16b22ebaab61754bc1366493e758d288b81929786895e25ce35dc19634d5b1a276aea0ef56cc50ed1a25286486897709f15630e5dcb73257518731465c2ea5e8d1694629875aceb48456c27c65aee2b6012ed4926558c7355773bc26c5d4cb0ab31c2acc53ac6b8e33f44bc5585b48d27c17a2fabf91e31e2c65d57f5dc2c4528af0d29755ccb70b9aea1935cda52f45d42c57d2552f38c2ee17a14a538c08b9aea4aa5e7189f15e6485b82dd752d4d10d28c996b5cd7513e31cd509093e698d70c38baafe5b88f2d62ac5d4c383bb4a1ac9f04f9755ad733acc1)
(k 8 15 0x14a2b6ba8d707c96a56ce345c27c3ac3ad212dc304909c6bb861c35c77b522ea68ab60d15d4eb5ac0950d33e59118216ab38658694c138c70a5e2ce4bca96041d6dc8254eb04a99270afa1c62b615ebb9a21c27c827cf934c1a2b59d62d66b96a0a50a51b12557d12f2d4e31a234c5f4c78b5b4a2d4d701524fad675871a5e64982ba8bb96b0e13ac2ecad8ba8ba9561de979d6648b59ae38cfd59424cd08ba9920325915bc578ef071992ba8314eb1de90aee5581d6bb8ef2ad7d0718d32d490977182c786085896a2ea70814eba8d55dd9f0b51d6b78908304909c6bb85a85ab02484f90a73ad8f2dc2ee56cc885a9f25883846a9627e860ace16f31477a4216ac6ad618f2fa30e628ba952648ba97a196314b50ef3443721d65aaea7082bcb50eb324e30973543022da23c63d812d4324b98648479732d58f0b55f57538cc14bd61)))))))
(br 175
(br 95
(br 118
(br 158
(k 7 12 0xb98b516748461486ac617f1752d5630c8ab61735d5851c50d7ab6baad2908b4834d5b5d5893546143c8a91893345a9630cd182d28b385a99919ac598318558c18233a624cd62cbfb4ab48bf8d8ae62fe5cd835d52f0a29212d26a89098234a58c908c132c34c2c6b492128a6a8a28ce86155b2fed2ad25d4cb2142d2304ce91e434c717516a2faa2aceb585b4c4b162da5f5990ccb1616a305a55a4ba8c58ba9f21825d4eb5cd57)
(br 164
(k 8 14 0x1811215b4bc890afa634c1b1617633e60d8b0c133275867996b98c184ec972b62422d4a515d30430490b0a6aafe19b2e616ac599d604b7890b0e6c4cc8669830cb5cc335791922144e8a90a54858d199302635850668c91736d58d1c52aec09851730c962d9918130ac1a8a97822cb505ab0616ab99d61d522d8b18b18731a674bfada316ab9637a45fce28c496aad8614614bb98218a458b6a7ec58d18bb58c22c332c2af2b98c38bea8aadb4e11a2741163929fb3e484a118b1a76046d4abb1a5fc5b4da9636243559d2242849f96361410e5a8daada614c132cfd)
(k 8 15 0x3465b4b3ad65fc59c33e65ab61852dab3a762b67eaa60b4a5ec58b598216930631a5a8cc98131ac5a5e16ac48624fd2d2658634b519930265ad6b38604c69675ac97ae62d62da658b5aceba834ec299d0b69aac4ad260430ab58d396b5b468c6156b5a5a50c196967432d790d51853f4604cb5b57556d3f0c5a76ab8c598518b159614c09835ac38ac08c0b56bf85699130aba85a89d1922ea60c6459935413a3257f1812d2112cc9967e8be98d3025a40fd324614d514ac884e88532c33c448cb2b5990c59ab645834bc33227e529966156b59c2b6332c2b4e30a6457547d45)))
(br 113
(k 8 17 0x12f236524122b38355493f42927eab64f4b089faea5e4a29321495fc5147e9aa29235589185185524615450c919a38a19a648b759cb9a7e8d8b3aeaae87155d12f0d542c182529d613b5dcb718156c2dc574c125e7ca9212f5e4ae97554c29259cb695915b24c2ce85aea478b39590cf5d4cb0d197956c758b38bcab67e96e2ce292d197317917568d6d4bc316ad885862c93574baace19ebc859d870c38b6c596e8da7e2c25a433da530e0930a533da32fa3465baea9e85b8ae91b35460c4593f4bcbaa8a5a8d595b0cb16e3053f0b39969e85a4a295b354a4afe19235e244c1ab63e4355850c196a306608cd4fc16e2c4529820912dcd515b324324cd5251b0b4a7a27e6682d2c5a7a564b69532d433430248982a48648cdaa668c24466b160bb35464b06a2a5e1aa2d42b65aaeab0a2e1815842ea52852a5e1825b85b52f325530d51ab4bc56d7505b9aa3257f51533)
(br 123
(k 7 11 0x13b5ac5dc4f4a2aea18259d1b15d2ee4f4674b3a8abf8a49210bfa92ae85d5214f4998b998317f2ce8d975515850bf8c92eaa28bfa7a0b74ed615a459c11268d691693053d1695156b0869960c6b162d256a7a16a2e266ae6b582ba4e9910b72d4634c95ad674fcd5)
(k 8 19 0x4e96e9e93b2ae28a27a60ad6192192b084289d2ae62830d6f2662cab099a099b025a56127e2c24e96a2c22665e8275612d58909eac24ec99afe0c927ab0aea2c25cc6155b5ac30a4fcb993d5ac2dcb58cf2d4292292678c955d5d15b0c95b4bf9734ccc10cc95730aa293f02948f4fcb585cc5aa7e54cb70d19855d4c31531452dd3356c30430ccd0cea8a314c91870c1afeae85b97f30d650b70cf55c55ca52fe30e6196aa49fa3165e4998c593d2c25a8664b3346618314b093213d294b533c30cc59613252f09d09d2642755d02848b56c9e97a28a9986488fa8a28a2f57530c5d456c4fd792dc5cc5148b13a0a14f57530c515333342dc2f57519e2742dc97867aea5ad3f2d41165a8c9266609967582dcc10cf0cf18619a5284e99265864ac2196b584858b18313d192c5a8a27aba8c14bceb3442b65b860ad6698d5))))
(br 90
(br 113
(br 151
(k 8 14 0x18b30e68d3f336b68d78c14ec276b489d9ab18d62cd1a7e3361aa33c688e20cf254689923565d5a30d12cd4559c31aa9ac218e2bc62433da5244598142b9967316388b6886967714c90da96d30e33d8b2fed28b31c52e63e4bbaf2c08694b71821a330ec599e2cc33c6953f5e4639fa1732845f5a31931ab68d6708d96764cd19663023626d5a50d12cd8b515491611aa30e678d29631734fc695931663ad7517319b64c6958b0d160c60d7551435eb1827ed8b4ac59875a53d)
(br 141
(k 7 15 0xcfab664d7558464c5984aab6b495d0baab619f56d695e456cd7ada0d697b645af33e60c6445a5937042ea32c688c99668b8c99bf2dcaeace16716724cd15fc2dc714688b759d8b2e6a28714b73262da5e431661cd89622556928a35267cc198718759cbcaeaad8c19792ceb9a7e0c4aba2babc96e2cc312ae9692bcb0a762ce2fa2fac9971362a283dcf92ceae8528b71671672dd3f0c399a564cf0b73e43e56d63549)
(k 8 15 0x13f19242c5e8a2aa6b38b39a3266b6823c3e9625b42c56721aad863c10b68ca52f4b6ace0b72f50d4f44fca389fab6bc88689f98715b68c56d335b463c5b485a7e15aa2ace31e51c284b716617335c24c68cd8858ab6478c16bcd10d159c13c688b730e86858daf2ce1daadae29e82d2ae95959c5b54714534a5b549068a8a5d55b057a8a5d468cc12b60d19ee5b8d8aea61d694f57f35433c2c4c689d85b858adaa3b8a16617ac7a7ab48326ada2e19345c45d8f067b1ed1a7a27ac38adaf254c16e2b664b8a2f4d79474cd7514914956c62d872f24cc354a4ab20b74cd530c59ee9db02b082d25953f2e22b4cd0c59794fcb113f254b085d4c9a7e13f5e4b759c5a4b68c397f59cb0a762ea1615d42f4acb4aad856cb15b54718b04a98e35d8317f2b64fcb099330eb38634c3ada5e4346c9b4a25559524fd)))
(br 118
(k 8 16 0x2360d55b44d8acb4a236a284856d136bab520d55d5731212ea2ce4846aada5242424791b514ad0bf847aea6aa7aad8ad8b89750484a3ab6baada28a1826053f59da90c596d2ae5fda952443428a5a4c0a7eb394915b28e112a2860a9233d210c0a92514b4a5e5680b6aeaad96e3052113f4bc66886897a924383029f8574915dcb759c5dc5644394556c21cb38cd4fc2cebb93f18256d492bc25e3054912f28ab38b3aea1494bc51d7518d30c8733d7319309b5146946789b18b56cbfad21a5434c708697f285750912dab3a7a65860d4914915a7e8ac86aa92bf96b28a1695b4bc8a396d15ad49735d51f)
(br 117
(k 8 12 0x1735d46042b2c09692ea13a9e9ae1ae51c9b58447c33eaea922da47d751730b15b56b1690a4b02c18688b31534cd755844fc605495646945cc8595b5d459a7a60847d7313f15952451c4a8cd224d711f0c6987334ac9ae59451d750cd27659ac27e8baa5e0a399e4589d09d11f2b6a38c995752451d615642dccd060a92978b4a7a0d11795cc6c463d795854725e1a247d4502dda319e86a7aba85ac17cbb27a312a396e27a4785e4d1aea4bccf4fccb)
(k 8 16 0x52430c52446d453342a5752b4604baac23441a2baa7a2ea55c1733f46a96133419eb9a5ea48355931b11aad78978b59aa274354c75fcc5a7a1aa28e4fc344d55d4524fd56cb316118d302a48aba8a8f8c99452d20c0a92ad8ada8a4f44f56927e478ba96b0b9a924fcfd1755845d4a295d18f4f45756b354524a2a3659ace14955c14933cb758456cb4a7a15d292584b1068aea624b0a7a5a4d535c29251446cb095a5985e89e8b0ad2618b996133c1ec68d3b13f27a5a56b0b497530c9b304d7062c9dac2608cb34c1773262bac59895245aca39495b42d6b98ad59c5d45d4868b5ace9f8b5b165a53d18b1a328e67ac22d22e20a126d694f4bb9495fccb17f175326b993d13b19662d6113d2c25a49fad66b8c985157f5dd1f354f708d92f524525611692c2ad8b08ad47cf9))))
(br 105
(k 8 15 0x15d2d647c2645acc309e8b4ac2c589e8baad2ad96b13d0b4a7ab58c089e97528e56d7d1175a4b5ac2609f232cd71610d50ba99a1855ac30cad5148f1753455b0d51a22ae8fb161691aa3455b2cc1aaa386a89eaea1aaa28ab8d5574b35cc27a56d7528a6b8a288b8d12c45249f8baab62b6585693340cd5a517045ad6a2856d6b5d4514d14f4cb3842b2b494519a30a15a9f8d127a18254c9f996515751690c515a6a8429822d22426094532c51c6598eb585786049f46c6593612123c658608668c132d3d62c46c1426689e9455d427cba98265ae62ae32d1f3b4316ae82558b3045a4a2ab62b66689e86388f30456d455d40c15d4a29da14525c5ba2e18b5255d3542ea2446398263435569584e3)
(br 113
(k 7 14 0x21431d1b14725eba8558d7169574d505d5692665655b099aea4bd6d17f25e2da4bd331694fd670c72baa49820cd3541af2fe1a2c198e8b8ed46c22e344bb2ba176ba9932fe2ba6385da5e2fe4bc8d99ab382e65d8c74bc4bccb1172ce2cc68a36a4a8a0d5304b486086a86bd53305335d561)
(br 118
(k 7 13 0x4e97d514515591492e6909751450664af0d10875cc9751467aee1753f4604c6867aeaa2a7e27e5156959c609960a2aea46cb718234a153485750870d117d6a5670ad0e2b2290aeaa2996ad855d4515a30459cd506595752455d4521c142b98b715b354cd1472551f)
(k 8 18 0xbb93f0b5acea28b0ad26585756719a2546289995d2e63444bd4923e1a2ada8a13a514584a910aba8b095b1524fc1a29f8bc99a0fd4fd5d0fd5256518a0594b488a574cd0cd52459c8f9491b4154a92b419a7e8ad0ad19d15a7eace468c505252f2362dccd0ad2a4951a2a29667084e89503d9aa5cc2d660ac216930ccb3dc2a44e9fa6b8224fd0a90b99a35d4b71473043056558428e2ea9996e12119a224b09fa4bd49175292609661625fc90862ac20c15252f1475d4cb173030d652dd6116b1122e65b8b285baeab0848561264d70a3899966ba98229251c9b04ccbd1a2ba86bc6b96d5d45d54529290854d3311630ca48d12c4cb56c18a7e82e6cc8c33f545161524594c147ceb))))))
(br 105
(br 180
(br 158
(k 8 17 0x1e635c354668d756c56cab8f30ab92123cad3bc35c11e8d842c5bab619ea39c628eb08598cf55da31ee2e67996a31e0e351c38d5b1de8d88586b91b51d6161c27ed19972de5cc2d4658bf1832cd57032c70b3e33cb798f55d8b45c2c25e8c59aa2e627e65cb99661612a455cb096a6b82b45b93f23c2dc5696619a2ccd5196ad9c204a965304d73e430413e608608b527eb98668b562cd713f32cf301265c8b107b2448b3545e9deb58215851450215832d6ad9522b411e2848715b085285a53051b0304a115a2dd5b5d41825a829ccf0c116e5acbf31e15a77aeaab8608ef31679819b56cc5aea5ac23c4daae17e5cca11dd38a644951e455c910911752e25aca151413e56ca10a1244cd1630a1066ca15d48f56c10a5097e1af56c9b2d40852fc7185f936509826a82b651c852845149117128a62c5c5753342bc142ba98b4fcb50c71e613e429750bf2d4c132ced)
(br 157
(k 8 15 0x5f9aa0bf30a384d52c42ba5f8618769366a8b7062cc999b1aa909951c160cef1652f21dece99567c334e12b5570cd05e8b119a30cad0b13ccc50b311b314950c561428e5acc3354060b0ac18d504796a166aeb2ad782d45bb5e63d7938c2f20c160d5d32ad78c535c61435c16e5a9c60f329cef6541e6d79850ef18324270d8563cb78304d716f2fcb50324ef7cce18669831eec787badeca8c2b3e1de2d4599aaaeb160b52f47082d4e115d38cad0d79c61f25a98215d3bc3bcc30e32d4d556d61)
(br 159
(k 7 11 0x66ccd5e412ac28568cd1dabc8cb9732d42a6bc85bb163b4cb5d4c48a998b05a9960d53dc3dccb0ed2dd6b5cd0d05a8659aa2a462c2d4cb3b5755b43b410a768b72fc588718e116e1c2b58182ba90e2fc2f2b599a769962da4342b4b9ad62ba7782dcbf0b515aba8cd16b254ed3542b254c1c6baa8e2c4b505a947575830b55ac2d6c28b590e2ea68c9509f60ced46d5b)
(k 8 17 0x11630cd3ad60b12ccba9c238c5aced19f04a8b13850b0e11deb58b59da8d8768599aa5b8778cf9da42ccb56c18232c8d9ae1750b560d1b38c334659de15d1f25784799e1966bc6145b89095a679da30a08f2b49f19e1960c132d8505d48f30a9095a7686b57532e1c2c29aecf88d9751791610b546c6591ecf85751b1966fcaf38c314322b598331264c336de98332aab8b5aea19ec39aa2422b41ecd51da659dead8658458c316a2b2768ef56d6d0579961aa7783b4cb19e27c2eaab86aad61da659deadae62ea384614b7196196304ed47d4705d43b5af0e167c8f56c1c2ad9ae19f0cf5d55b38c2b667ae60649aaad9de16e32c5cc659da8f8bc85d4628cd1dab989b19d18f61425c668b75e47695a798b58619de38c5d4ed16a0b1384778ed46c5ac2fced32d5b51553))))
(br 190
(br 162
(k 8 14 0x28e76ab60484c93bd5b5ac5ac0cf2d4cd1f215d6bc6182ccb50b523c2b4c333ce11af0ad33ced17e17515a769deada361492cc63d3d11f3b447c15a8f93d384cf06197917730676a922422fc6c4e1306aeab614e147574b58cf14e56815b62d2127a569da1792925755b30c2d676996778524b98b595b4f4b73e557056aee19e4f44f58b0cf19f2ea60d7347d572d679833cf92b232e3bc674e30cf19f1c16c4ac86c4dfb32704cd5e5650e11c6654d18ed5d5772de2ee1735e45cce133c7c87c8b999e7987c86792126433d751212b4bb9da0c79c267a2eab8568779da0ed1c65696e19b68c2b5791322ee24256856b367699ead85cccb8ad6643e476ab61a356cef5ad43)
(br 158
(k 8 16 0x21a4842ae8b96b16b61ccd5940ea608304d09990b13e55731a66866ab61f21661c27caae3049d031c90ad651d5b3b5750caaae2ae2ae609430d7286798ed4842ca3dc799823858118f28e0c59f270845c76b1e6645999a1f2609a155c2d66098e0a968d5b0b28f70ab93e798e330409f322ad8513b4ad0f32c45ca42ba82dccd1753858d2542ea2b4e1027cb7a8632c26cbf3b4326ab8276a19496bd6f3cc51ca19c6608ab87694e3cc2a42eac796523c585ad047b1e14218e2a4ad58cac9da0e14ec31e7091e15a59b2618b31e479ad3cd4317e2c251c604c384ed8f1af66d631af28e61cc7b262b22658d50ce333c3025d461d4333c3460cf6bd212e2ba8625212365d4484b70bf30465b4a768ba8b59752dce156cb5)
(br 157
(k 7 13 0x31a6255d2d655c19204a96555ccd33cef1ae2423165a8cd38c062aaeae9de1c25a96609515d58c5758138cc15842d43bc0c90cf385bb0649de1b13bda760cad5740cf484ad3b5570ed17e2ba385612dc0cd3bc9095a3b460ad6ad80ef324c9ac290819e76a420f3584cd2d462833d995943345b42c24ab2a9096530543)
(br 164
(k 7 15 0x2d4e33065cc1dec183843bc910bf31d5d326306c3ac22ba61d2156c798bb8608ed56466856c2c271b0e3ccb54842c266b1aa1833c2b435e90ab629c4d8cb0cf2fc71426d2115b574c13b42cc584cd1627084a9f25a8668768c10ad182678f9159162334f3574c511f0e10cf3bc2b583334304c197e19a1da6084a9c23bd9f0c10b53cd2165557)
(k 8 15 0x694c1a36ae85a98355d5b2da00ad55ccf6bc6b8659deae91f3226755b5d42ea7c8ba88d856ab6ae8cb3841824a85d51b2b65a9c60cb5d4ef0669de62ac20798ea98290867b1a1871c66485687092a5483cc9530433ccd5d462ac215705098255ccf0ad2d6ada421a331e0956b42b4a933c7caea15e2e263ccf38c3e46d460aea2ea679e61c23cc66b1a0cf68cd68c59a30f90bb3858f0c79f279aea1f23cd21605612d40cf2d45d4cd45c0cf55ccd1575e4304668ef19f3e56b6656505a85cc9f304ed0b505a9735d4629da0ed23ccd07196a3144a98267833ccd3bc176678658cf304f356543)))))
(br 162
(br 161
(k 7 13 0xb70439921e6324719620a73847196e3b427c76864af22f23447696e66aa69f829c649c23bc798a9b1e1e6ac8ed5dc3cc5d419ab2aee1755e422ce354cc905aaea14e3625d47196ab2b1e06497954ccd27a768c9846d775e55933c05f67c67c9f1ae1753022eacc9c253a7e2ee77ad634a2d4ba85957731e5b8b78c7b3e48437263cb55d55315319e7682dc19a5b93d29cbaa7e0bb27d8f5acf9)
(k 8 12 0x34435c59ad655ca395915319e3267989e86785b97ebb99316616e35c769f2aba922b22162cc2b4cf55c55cb71770b709519a67aae2ea33d850d10cd96563d754fcc99e68f82d64f9c21752dc18a10a695c130ab593e7686b8b5a8e54c284a39533b4ef0a39de0a108b674ef5ac718605c117e30a47d753b4d50e318335e2645baba2ee688b58b71c61792dcf919e5a80a15ac9f3bc5785096e142679da8d866813e778bf5acbbaf213e33e5695d60c4f4bb876b060c33bd6b18327a7085f9f2c0868d6b03b4ef27c5f91f60c33d9b1816557555d5b))
(br 159
(k 7 11 0xcb2ca54854d1b15350c798c0860acab585496b6340c1434c6ad646d5d1b43ccb581aac6a921992dc8d8c79793cc50da5050d916656b594cd1830cd10d60d6b1e6ae92231246c16e3ccc7b1a54c7356550c56cc6ad636215338c768f35b44f54715328e5ad5b0689e615365429d1707cb6a6458f50c50d6b0b730654c67d8f5e5655d419e3d827c599c222e718ed46c2fc6591b2dc56c5f8f71aeb5812a2f95631e4d91b1ae5acf3574b5)
(br 158
(k 7 15 0x1570f3594cf1653e456429d572b619eb096b1e616b384b36042cc19ea1867aae6696b6341aaad9851653e52114317e0ad94730a679c63b4798cfad6c085f83b4b5605570c091a302302c48c0b2a2b6b89652d5b1165157735990c0ad655c302ab96b16b5b4ac96a595a530430616e85ab62b6b28ad8b551c3cc3262a4b533ca3b1e1de63ca3ad62d62d6d08b597e6bc51d6f1de28e68ccf55d75)
(k 8 17 0x5d46d490ab255c2b65ac6596a35411f56cb515732d750628b33bd215842c22eecfb020ed095584cf0a13e41daab982182b2816d5bcf91da19ed0867982a98a9a8e2a60e11c6a98f3396b08d88d8b2a1f2bcacac796a0b53e460ad6ba81c667aea0f36945ad750c50b51a2ba9da60ab2067b22b28649910b7055ab231e5e56133c33ca914722e5996a30459418f19eb29f22ccb56c4abaea0acb3eba9632aed28b58bc8e31de3cc7699ec699a1663422d655cb88d0aea7698218f2d6b09f216677a42a181c63e4b50c160c3b45b8ad8f92c25a97e0a396ab09ee08db0a314c156581055ccf0cf584b507cac2b283b47999e3e4850ed1926a8c498d15769415a67aca1666a8ca9653059933438c3b4c18c12b2ab8c18779921de19e60ced55c3bd59354584cb0b50e12b2ab96e2ae8d85bcacaae1de679e6ae84f85f8cf9c6b086a9de1de5b42cc2fc62982ca9a555c304f348549))))))
(br 100
(br 180
(br 157
(k 8 13 0xbb8b33847b855ced17f16d55cd51952ba7b97e32a3b42aeca8b533c3bc2b4334c31953bcae97e6a8d70b53dc0a70af2cc41a8a2acad16a70b7616e051b32a2a5e1950b57146a8ca8b52b46559d5151b38c2b4b1868ccf1ae3b433422dbb3bc3b49b3f412e779aa15a58c33455cef0ed5fcd52fc1aa5f98230e71ab61ae3ac57435c35d1b1c62da574c106b8e3574f70e33acb57142bc8d8c791b095304e30b53dc16a28e2d46055d304f711b3bcd70bf12a182de9d6ca8778578e32fc38c778bf18f59cf735561)
(br 159
(k 8 14 0x6ed830c1a8a654ba94e1c65a8c19591952eabb9da0e32febbaba0768cb0a39965a8d55d41ee6587b9aa2d56b05f8cb3b4c15cc2ea575730e33057f43414725e718cb15a5a87b876a5e6081c6869da61c19676862ce33dc6b8eb2d454ca95d47eada0b99d6608ad18331634e0ae97ed3b162a6659da35c156758b9a8e35c5bafe0d75cd6b06796211666867ace778e13f51f0830a12fcbf85a9732dc22c22ccf3bc6b85957f384334bf9830c52fcca9da15d306bf87e8bf97e769aa075862b5abc9fa18a354a99dace84a8b502f4eb1debc8d68bd2d4fd16d1fa7682fced30438c2d4b98bf5e42f5170853b4cb5d410a6588b84b8b751cc19c61825f860da305a85a96228d470b560ce335c60cef071ab21c6c188308732ced46c7042dda30bf47c1fa334bf0bf3045b83049f1a32dcc1ae6758b98d73841267e8d50bf32cef5ad5b)
(br 163
(br 143
(k 6 11 0xca87095a668cb07699e0e6a8a76877b2a668669ae32a709fa0af65412a669c2b08658514588c53f4b5b3261c61cb08caae6519d603355d584b6b2a3b4c1)
(k 8 14 0xd52ae1c6608ce9a518233a0b193697b4a6a8c1b2ab986e573076ada0b55b4d538c1c65a996ba832d952eab586746686684bce32d5755cd790719820ed5cd751772da32c2eab99c66aafe19616b0b546d9535c0ef1665cd9533ab587b89732cd502dcd7196ca9c20cf196ca9c630e0e316f19eb99821de16a2da5b9aec38cb654eb0c79d61333ac70afe1d665cb985591b2e6678266d69213ac8dafe71827cb530e0ab96a4aa36354d70429d6354ef0c30eb1c65a838d7345c6bc7797f4cc2145a864ca90f72d4bd5e4cb5d5611611962ea0b5584c13ac46cba86b8ae98e2dce31da13e2ea5b9d62ea35a574e31da608618d69aec3afe2ba5e4b086682d59f06596ad7aea1825746bcb546ce316616a2c2ae88d97538cd70a319a708d78909967699e17524226cbf9da35caf0cb090996ba83342c4a918eba9fa0439da10d30ccd2d6ba9aa12107b3f4b5ae62e66a95e1863f5873bd5b))
(k 8 14 0x1833546b4fd0951593b467ce33060b154cc19de1de1c658b5e1ad45cae8ef2fd1b0cd1de1aac18bc9da578346d798633a6b45cce11c632dfd0c31daeaaea0bb9973844bc3aa4aa3671a2e15a0a71c68db5a0ad64cbf8d1b8acc9da1da7557507149546d9506191b6540a765cad04bcbb254cc8cd38c3468d8cb3dd176741993bd9d015add90a2e6ceb329785ed995fc1ae3dd730f72b4778428cb3b46742dc9790a16e664ad38c1c6c197e8d8095384778568ed32c8533accaeabcace1532a417e33464d675e41da5b8a9b7664d732fecc8cd97715b60caf47c5dc5482b462ce3664578bd98b5d52f2b63545d46a8c10c785f8ef6bd750ef55d6d0d7ab6bc8ba86a9572fc55cef0ef1c6304514cb18b5d52f59c1d61af34ec59675d4628d54bc1aa654cd3bd6154d33))))
(br 162
(br 173
(k 7 13 0xd78d13221a2ce97904e8ba99a618c09753067685dd7f33a719aa1ae0af1967793f674675a90a95e56b0cf10b2a65acbf1a92ca1ad5f59d2922babc99a2eec88d1877af25ac6b4ed56442c1816b5cf30d830ad1a31a3675ad152644bcaea7e868d7517d1a360cb5b52654ae868cba9a9275810d18d15d45d59f5e5570778ce9c667877aa619a38d0b0ef1c6c18ba8ce9793bd6b0cf96e33cd78c53b51b)
(br 117
(k 7 12 0x2b21575241833345755955d9927e7e8a38c316ebf9752d63320bb1995649f5ac2b2b596e1751a2b295933c09b2647793e35c4384589933c33c4fce30d75bc5d58f0ed6bcb70bb99e13e3b82c4cf35ca354d4309d09d16aba82a4cf13e524b109f14933ca30ce95350d211572fccb)
(br 159
(k 7 15 0x3442ad6b3bc152bc99104a8ad5e5993846646885a96e7185e47b33a1da3856b0d4ad6645b30d49815ac2a43bc718ed66468870b36bc9560bc9fabb99e0e146d830c09de0e12a43859919d34579177306344e317531a2f2cc9da97ace0cd0cd042b32bc9c635438cd11ae19a5d4116ccaf217929d6b0ad344e11793b54354c5fcb5aba31a372ca95d25e19931a6052f1fa575830cf2ee1a23846c4e34bc3bcfd59549)
(k 8 14 0x574cf8a19c22a60a7674e159c5e468a5e2867182d495346152bc8708a9345750d599959cab8569b55d48d9da3dc1a24bccb23e1570ab50c9799e538978b395d1674bcab99e59859ccb3dc2ca1766648dace9782ecb72a634433d1b50cbf9c615a3f46a8cb1530ab2bab3a3615e12f59c9d3442bcb3819adaacecc8b3af2b59de09b2fc50ce317614e1567784bccb25c524b717615a5f93a2b259ca18cb2bc15e97957286678ccad632219a564b3a868d9dabb82ac38d2f19b2f62d4ac85d4a9344cf50c1b55e438c344ef5952f0ef1c6bba920e32dc3b4ef0fd31e678778678ef2ad2f1861ae33d0b0cb0cf196768d7051b3271b36b38658d719e25e77aae1de1de658d75ad93))))
(br 164
(br 117
(k 7 11 0x31a2dac38ca85b96ac095d18106296eccaae05a983604d72ba1ae16ab786b99eab8ab97e2ee2dc6b96513ebf9821614842c2c0aee242a98664caaa66685a9653054309f17d2ca574c08ab8c3b26d2ab215d3bc5b89f36a326b2a4218636a5a8c3aca668b28c52fcfd)
(br 118
(k 7 10 0x33450c6692a097484c5056859d8150ccf181242658e2a5e5a829c6599e07d2fa0f25799e628be95b27e2ce5a983714fd1572ce196b695d157654c10c118305f982ab97f5740bf3f56d66417e32c5d8b7156bb9536342ae608b396a2ee908cd654d5)
(k 8 16 0x5a82c2538b32d58106795d2b4b099a2ca58429cae95a2ba6a8ae8aea7e1595fd811672b2584668aea366784fcc3b026952f2d446c46c978ae99e6690a34a4bcb398b1a51b419e5aaba16a16a255952ca302d28d1aba51867af66084d817697aee56c4bcc12dc2febb8979825385952f2fd2138c146b08334950c129428c669aa2fe17e60a4215b5fc56d6127e27e60d1b2d4e335c0ad2d4a305a94e2cccd3f43842fcd516d1c635cc10bf32c678304355771665583557732d7f0e10cb354d29654bc16a609930d733d1b3dc3545e4186b295a3326a95d15d214cd1612ee0b3655470c31773452f48434a62852b6a27e5dd650cf2da1671166799308b3356561c2ad5d0b0ab62ccc33f4ef)))
(br 161
(br 172
(k 7 12 0x10a64cc11210bb96a24229da54bc12a609935d4bf9c61753b4608ba8429da668fd33c3b4d50cf35c1aa16614a678ccaeed29653f41da6687e99e685750bb993295213bc0ef332558cc93e33cfd182133694b598748431448460b4a5ac5ab0217a5b4254b69da3443bd3315331ebc827d8f16e3bd6b5d4eb)
(br 176
(k 8 14 0x2ea538bab4230ebba5e718ba8e335c0e132a5ab0212a2141e4c08a909735a0f2d09c61c651d9319335cb515310a60aea14e5d45d45eca738ccd0a919a7e99e064cad12a214cf5d45ac29ccf334bb9213bc61c27c7782d5a10bd61c61c68b5ea98b786899ee5810a2a4cf54db305497a30e4c8e59530d730e6c47199e5a8679a2c7aea2ea54c0cb33c72c9f5d454ccd2a4b5b1a16f0b533d752d660854cd696a1ad19572d475d5810b78ef18a63c27d6b0ef35e4ab2a077b5ea39b30d163d75484eb)
(k 7 12 0x24254c2a651cb55d417532d3f1210b738cc13b4484d10c10b91da2a43b4c15d47e99e0b72d44fc719da6a85a92135c16b2c4fd24277848413e90b2aa98a998232a3563aa6b4b50cf34428ced54d753ac3ac54db106c59d344a90eb17a1d633cc9952bc8c793f5ac38c75854d99075b32679775e43bd6b05599e35c28c569c65399a05399a7782f2a98518cd5ac9f3ac2a4694ba822cef1d6cc8a717abc99e7e8cf827d6b5d42d4e330565)))
(k 8 16 0x1821da5ad755b47e869466ccf306b285ab022ca1c25b5953360cb3842f4b69d6b588b875ad6c1aeaad832d9f0b6b422a6d496a0b532db11d615645cc1afe0eb5dc54d7530659cfd1972ca2eaca9672ee2ce14671b068d87e88f86697e0ad705671ae6a86058319a21aba865ace2ce5d9da1960cb31a4e9567783058319a5d4eb5ad5d4fcac95713f0cd594ac9574bc674d28bb8629d67e8c11a53266a82d4cf5d40ed1deed877b0e5e5750fd0c18bd3f4ef6955b0e31da2a4758ac92f0b15d4549fa04f9d6ba8869c6354c10619facc832d751753043acba92f3f46ab02b6833cab0cf1b13bd5b0ef1ee2d4cb05d49796a708ef15b38c6ab0216e1c616a6b8428a316a65aea1ae669d62ea0a917aba9d60d73acb50eb3146a9fa17506d2d4e309f32a19616a2dcb309992a6baea758d530425e71864cb30d50c35d55b3bc2dc12a998bd1a26b8d89660d71664ab2a16f2dcc53ad2158547)))))
(br 158
(k 8 17 0x5a9735acd5564b0845cc13e42c61aaad8858858858de24cd50b195b2ce8d96e2b642c5298316ebab46584b505d58b59cc185f4cb0cb2dc3426a82c4d53057f0122d097a5c4be96a08f2945b8931716bcc10bb60d1b56c304304304b556cb996725eac8ba8c49aab0a2e7183556b0d50909aa488a917f16755cb592f14632ccd30cef0ab92f0c30a15accb2f455c30c34ac58b35ad2f06953f16e2ea61ad66599a05aab6b596116b55cc13ac030450b8a42ad665845cba96b484d50c5a5e5d4d2a8a1aa2d6d2ab225e5d5631213320c4a426a98258c17d33d213060cb4856b5d466421466aea242316cc973189196d18c7305a555ced)
(br 159
(k 8 14 0x216d199538c60d7905b9c613b3bccf29c60c60c9d90e15a60c659755e4b19da21619e7e86853b2dc42d7f5745e476865aea2c62a65a95d354b5a1a3760cab765aa5e1da17a65af21aa3dd6b06aad62dd5d15d16e1951995e52f17719b4bccb16e76aceb98a984f9562f26eccd8b185baa65599e306758575731d6b5854c62d7517758ced15d1dab59960b75acd747c19a45c16a5e848a1660d1b0cf16e14a2c42d4b742cba9821162162165b8ca99e5a9833f4e31655ac3362b22950b2d60de5e8b13f427c679960b516b18c5b4b13f46596e75846ccf3bc1a7304b73065745c45e8a52b216e5fc932d42fec18c1a16376a98de3bc4ed6b3542dc304cd0cd1bb54c5ac931c533c68d17153312b688bb067e97f1532f2306c28a9adaba8c2827d850e465425d8519460c608b55b4d53b55b)
(br 157
(k 7 12 0xb1304e31de16a5fc2dd5d1da6a86a8c10b52b4354634853b4354ef0779aa0a92b4ed5152f0c50b50c532a669da060b3a768b53546baae18a15e16e2d637659cb7574f735430418aae9f2354d717f1827582d419e5aaba608cd17a16a16a16a60aba5b8574b5354e35843b43acb19612dc3142fa678b716a758588cf0c52dc998598cf1ae5aac219ab5855cc53b4c10891260e68c155dbd2fe768b595e2d6c39630ed17f2d4e33555b)
(k 8 14 0x3ac6157506798a2bc30a2a5bd3b43b5753f41591753b4b5b0ac19aa08bb066a8a99de3e51b17730606ed835fd991172bcfd06aa2e2d414e30ccd16aca87eaf23325e4ed5d41533067b9aa2d4628f91de18645c5b9ae8d82ccd519a2d4778668cf5e4322cc8c5866b324585799630aba9da97ace2a62bccc83b4fd5d51f0cd1c616e3b5752b62ea1bb3b462c979961daabace196ad81d666a5e1c63accb0e32dc2dcc1585530376c2a5e25ece8c2aeab396b0ef18256c2426bd675d4b685acef58485aa62ce3bd5735533))))))))))))))
(vacT 142))))))
(vacT 129)),
(pb 1
(pb 2
(vacF 130)
(pb 3
(vacF 131)
(brp 154
(vacF 154)
(brp 122
(vacF 122)
(brp 142
(vacF 142)
(brp 134
(up (br 170
(br 156
(br 106
(br 182
(br 187
(k 7 11 0x3042ea73863c973dcd10af021caf39c5f9a2c38c78304d115ed2b2a1d215ec78d18e91ad61d5905f95e7396a0f7704705a5312ae85ccf70c11ee2cd971a231634abf97e0c36e4c89d2b58ca81e431edc8fa60aea6341e42942e6528893043048d2fda50ab1a6694ae92215f2ea182579362e414a578d332c5d4294af38c34aaf9750872bcbf2d4ed)
(k 8 15 0x2dcb38f71ad2ce5d47babe276c78b98ba9da63c638f70ab3bd2f0738f73442d59515f15f316c49755742fc694c10c15d4224b53b461cac868b1ede8316cc97e3456b33c694748578b71a530cf718e1593927496a15f216578af96e71832a97b4a3769d99b2d662426c34ae0ae61ee6885ad756258f0c758cc10b52d63b435cd10ac9a22f6c699538ccf1591954ec3a4888d19735655f1331593458f0ba9deb58b5913624b364c61c9d89db2a1875646658b3225d59b1731d1332ba8ba9a5173197305993bc5d5915ac0ed66c37268c875ad7513b2d62d567226c48c99870ed17533e7190e0cf90e71ace0972d4b99d2afab62e60e72e6dd92f1731ce85ab21b966c2d4ed62418d5d4d29955ccbd89787d9eeb186f5970ab3456763d69))
(br 172
(br 70
(k 7 11 0x664ca86e4d090ac2828c1ecf715e3a46d06d0f45ac7b8fb1e443c3444cb3e5a4856f41a630ee6b420ed5a426444b42d68169244af6e469b2a09922c3a4af0449d269b0a5a856d7f0cfb2ab99770d1132c283d9950a515ecc8e95ece5)
(br 224
(k 7 12 0x1770f20f2b59a115e0f24c80f66f499172c29a11b43445ccbb861cbd95e689a339cb58664639327d8b99851855acbb9ee428bd8af857d995eca51720cc90ac2932728bd82655b15e34d950c3b5a2bd691915dc224b9850b0e2645cb422e615e2e6c39ce1ce2f56316b1365dce50c30af5ccd3614b5)
(k 8 16 0xaf0b52f616a5a4af1326f5950f715e32e15eddaee2d66986999e6f428461c915a58d068b2628464c635a32d6598dd9bd18737ed685a8a16e46e5a35dc67ccb8ecb466f55b0a11b936a284b55a5750578e517a4c84c85d469b5a116c69b52d4368584b53948932a16a5083cab4afe5dcc38bbb1a16aca922d08488bd1121865085cc684685f137245912394578a10e704b9c6579225a8244893440e32d5a11c52bc729bd2658506d4d1ae6c998f2fe2fede8deb0e37a22218468891142122285a11325ab2a2f60892d44886895eb4b5a0da1324284c9ca090b56b996b0e912f276c395e15eb18245731862bcd30c9b72264e52d5850850852845a4d09850a112e26c72912142308309a25a86b5a11ad7143945eb7a2d67258526575075f9)))
(br 92
(br 196
(k 7 12 0xed1ce214a304d87b2223695e0c318d2664292e1a24ccbd3dc3dc7d9a60c34445d49e8559462fced0694ed2fd571a61a61ecfb0d33dcc1030867a7a28c448d79572fced1a628421e4990a1da7d96a1ce2fc1ee558930932765f84495739c254b76bc4cc5dd5712e3ec5b8ab9ce4285b8e71f61569995712e0da5a8f634ce5)
(br 224
(k 7 12 0x16b19f242bb8a987b17363c3dd6b04c8b56bd770f72f42d4d318f0d11322d5772f64db0a17b30ab187687b1a20f65aaee0f6b585a9a61a25ad576441ee6849314a13363cb70933465dd6b07b3b56908b0ed0b7214af08b16b2f4f707d90a698578ed2d58d)
(k 8 14 0x2ba2bac397f05baba1b45a8e55ccd68444b537a2f65dce50970f728c856442e63b4af0b99d23ec8b1a60cf2143687494a7bb1a0d090a2dc88aba64464463da10f75dc9705bb42b9b0a1bd65c64d5f16b56c2ae6885f8d168c7456b18d3b5770d163c63cb58c88c8a7643c3dcb75ddb115b2c62e610ac7b62362b5b0a08915d2fc5fccbb6e63c142cd9bf6156b0b717e26c8f8b5b1ab99630ae876aeab9abe2d616b614a121e222ae8b987d2dc21eba8911d276aeed082d47d8d163c28487aee2945dc7396e0d0aeabb9dab4b4a2d61331323ec856c45a84442bd772d47b4445a51b422236b7a0f73447d89916a428deb0ac88bb9113ea32e32edd9670bf5ac54c1deb597776d851ae16a4483b47b8e95ac44476b76b9b42ae8738778c316abb89b048b5e186698bd3dc5745a9a53b439c855a48d)))
(br 202
(br 72
(k 8 14 0x199362c28ad96b6841c6908619d2bb838cd35a4242284ef17e38cc10a11872f60e964c294a15dc38d692bc2bd630890b5b72529162e65a42fc8934c68425e71b72609112d41867b8698bf22431e7b9210bf2221123bc71942c3ad212f5cc2bd770f71c6b494ac684bd732d63265cc0fa07d3dd8b376b596318f12f1f573684c107bb1e5ecb18778699eeb5ad219133eb5ab615e25e2fcd091138c38ced09798230c579de18b25c25caf0af1865285f9871a6449d20cb14226c5f986344f75dda5)
(br 82
(k 7 12 0x1865a417e7bad65dc1e45dc4bcc12fc28c5cd6b2d22d25ac790c15dcf70bd9692e660876887982bb9c63a5a503c8af2fc9e84cc791822649b0793a40f2579420f67d84c8790b19731e4a106f30458c42c6f2bc64c57aee7196a3262ee3a59f1910991e43d8e92d431e68d7316b3a53305f9d2bd833e7d8bf5ac17f2ad731732fcada661d2bdb322d65ec2fd730b55dc4baae7282bce31ee3a58d)
(k 8 14 0x970792544c82bc8892e2cc224224e515e5a8598718e52d4d103c8a338c2d4af04596a7383c9ee5083bca12647d0ed1333941748903ed6b2342ee469da3c911132254284b58718508de1de1733bcab5ac3ec7196e3b5a51570ab5ccbb97b3942ac579770ef2e64f45dce32855d11312134224ce31425a85aa223e98231e1c12844cad60e0942ae8574999423226e5696942d2ae91a1462bc769323c85ecaf16e16b254bd85faae599ca1770c35ad210cf4f42d6d2a5e0558fa908b5ad22ba999ee16e1a6b59f61f64cce30bf12f2ae5195d3b42ac5cdaf12f55ce530469)))
(br 82
(br 222
(k 6 11 0x1865dc3dc55ce53443a56b1f60fb0d13942acc397f1865fad61675fcb5b1ecc83dd770509eeb5b1a1bf06d30d6b2b62d6cd8718d88dca667baa6362b183947b9a2bb8b59d2c28a98f71af63d69)
(br 232
(k 7 14 0xaf856d5f61c56d6b0748ed0d1395a51a530c7baee19169442c17e60abe07697ed2aee71838d87061d5f2ce5dce32bcb18214e30c227a329825a8d79773dc5ec2fd571770b5266af8cd97b59daf395890d0b122be182215a116b56da56642e67483b4488e92bd770916640c32fc913dd8d)
(k 8 15 0xf728491057ce359cbd9690bf5ac3dcd116318d3dc489f631a22ce9214f68b18af8c8aee634e31532c65dd8507695e1c660b1217f22c644c295e7496a3822f6cc8c9ad62ae112bd87d8bf4cc1442c96a265891895dc264332c4912d083445acfb1fc156b5a6609a224b5614e51631b3372684c4abe1eeb487b8ab9ca1d26183a57b3b4774c48c13563dda35dc4bc728689971427b85a9d20d11427b8e96146fc28c5a986342cc97eb5b4a0e55dc2f65a857daf2ae72a7a0b564c71871aee8983d82fcd16bcf70e90e92d64289e92f0428912bcb19d25a8fb0851935ac6c5631a55dcf71632ee2c667c5a987266d783daf65ac2fce939585076b421c6da89796b0e358da5060868922d29ee1c6c2ad215f61c76835eaf9c6d586c5852ee15f2d645b562ee30eaf95e748688891420ab17eb5868abe0c32fd770c31f634569244f7635f9)))
(k 8 15 0xc20f2b583caba30c5745dd610fb18b54cbbad2316584285855ac234448a168415628c38ca1194574855d4c104296e182b597a2a61876458f17531e5fda10578b317e49897b0ebb82ccef17e3ed6b26435e67ccd96917568461d910285b95d58b050ad2c6aa60c15fc39c2f4f75a42cedc99109995639c7db42bab1e1750c16855d0baaba5082bc5b9c6242738f7344394c35dc1827b89e9de1262cc468779327dad63eb7a077ad6362bbb0a6345ad6916b077ad6d08c997b33e5dcb1b0a2c633e2c6bbb0a17725d912d25a825c7baee1333dd69635dd1a10bf98b3dc664c598256d6b2f61860bf4bc305bf3bd8507496a0c13bcc30e7344142b59ee32276aeed28af8aead66641eeaf8b987b8ef5ada16942d43a4c318d34431a4bda53b4ae830c9b17e2542555d6846acd08d29a61a63a434ce363430cd29ee44871877871aba3b430cf76942d5ad305770b5aba16b665a51772be5ac25cb56455b74491))))))
(br 118
(br 103
(k 8 14 0x2d434d5950c559970a50b5ada294b50a52ad6709502dace438a325ec58a191f17b08b6bc878ab59c28623d1f01ecb559c5594ecb9720a185ba3eba95911f59cb95cc59cc697732a65847853852946878ab0e5564d105aa5e1522d56d031aa996a1e52f156528548b50bb9822a47d5d41f4224b50ab31a156c3823c6b1462245b4792d4a559c0f214ab196a21d5938c1e4548528ca95221e4c82e48f14e5a8b21875642aca532a57c3bd8f1bc2545284799514e294b531d3d055c47952304e52b25b42a4b917a2e658c2e57715f060ae65c85ca7654daf0b95ec20d95087172265592d416a3c8bc86134a608c6b3230e2ce57d991af2eebd816d672a65aca71771b75cc57d9908d5ed5739415732ce506d2a423cb506f30563294bf)
(br 96
(br 202
(k 7 14 0xef66c5745a8cb13ebb96b1c954c618c70bf10f2745dce50e92d5ad055aee0692fd3b13e26e6189b89d54d9f16b27631ea99462d21733ec0ca7197ed285f93a09d2ee5a4bf32c5dce50cb1362fc6e4e32d45ac34a71ae663a5e2c618eb58b512f63d3d)
(k 8 16 0xb397b4ec59d6b25ecc865aee1d23aa3a4655e46840aacc8d31996956b2ee0e32f4154ae8cabebca09b06f3a471afa1d26b5792d25a9220931a42c671aa627c27c68432d770bf5f47959959c871992ce3c82ce63ad64eca9946038c936244689f18930c5fda109f186beabe0b531d6b4f43ec5a4bf053aee2fccb0d126c2fc4d98e34216a3562fc8718b694b1b121d56857d08717e58cd2b3217ebc9c697826d790bd85e96abc9c617ecc9d25285a85b88725e122618bb97e68826cab27a4bc4f8ab97e6585284389f2fc5a98e2e616abc85f9967497235e5dc9d8bbad60ab0ab38c43cd3056d0f34c550891965a90eba8a30bbb2e11a30cbb9a20cb57c9d9c610e2d45297eb38af89d9b966cc7831d935ac6b4e8aee0cb2d4c33a424c29cc317631c061294d12fc2d42665ab5e2ee16ac7ad2658694bb09b0a531c31d7716e5a8af9733ec34a528872fce34bd6d))
(br 187
(k 8 13 0x5284c8738bf58c17e38c995d4c70bf15917e7386b4c6ab213a294bf26404e94a1b4bf26471a5e6885f87b32213aba82744897aac9a61ca25e2fcba8529ca688ba8d117e718448d10892fcd32dc2eab68718ae97306b31c89097b3634c9b1592fc4b96a0892d4c306857356cb914a7481224b8a521c5642ce4394a4e8528f20c325c2aca703c9c61d259d732dc5cc5641e5672ac6195e02949d1ca5b8af5cc29d970a538d2f2d42bc4f821cd125cd308713e2c62ae7289f13a2bca51560b393a4b9860b9394eb2fccb)
(k 8 14 0xfb2544f4a73944d9862be718a9857cc356430c63a7a18728ca996e0b71467d85b9c626c63a5e688af8b70b395e28c8f9862bea989f32c38c0aa654a9163244d104487931cb50b50a9b1e4796b0b596a5b8ca952698c7861ab21532d6698d1244bd17518f58c518b70ba9637545e9a25c830c978b734438d872944bc1369789792229431a5798654cb50912f45d45d4b505a8f65797265ad21462e4ac8639bf35e5786884e98ecf8688c75fc2d46185b9a20a53eccb08f1de69ad610f316698c30e95e43457f4ec2fe2e67498e0b55cccb0e716e7189e8658e718e5c85b8cb5b418639c9d09d31d5934431c564bd0c71d25645a8c3922449a6af84789f1522f45b83bcd330c28cd109b32d5356c30c65830c30ca3344659160cb22cbf0cb17e3c82fc71ada15268829c6d0549ce639722f45a830cb532d750b90ab3445d85396e16e23cbf03c96a11a5f8870a527ccb394eb))))
(br 115
(br 114
(k 6 11 0x11e20559068cb330c6b93210226434d596545f816a679572cc698898b52ae6b855c692fca90f717e32a3e87d857ceb2cc274bf15eac8ca9592d42ccad96e32aab9a20b725e6182dcd12fad78beaae34cb9)
(br 104
(br 66
(k 8 14 0x3665dc5dd8f0498c71462cc990ba2f47d0910bf1ee1ee3eaee56cb70979222fc6989b0f728c26c970d309eb1e4bc9d96631e3dca3174624c785192234cab92616650c6995b2ae8889d90b1f625c3dcb32b65b9722be2c6166b9851a86c784392f0af28c5fa2231e57cab93b2b65bada2d21662ea518ba2dc28c21caf17e2cc678b761c1942bc9105cdc52bd873324c8c38b50499f6598b72346d44ecb90d32d44ecbf1692dda319f0992241025788d1322dc9717b17e67b7e15b67c615731d63466fc972f559)
(k 8 12 0x1592643dc40823c55564911932b626423c5dc23d5b564bd17b2ae17b2bc5faee2b2ada224e85985989709d95b21c25dbf564bd0ca5184b8598aa5b84e8a313211625c4885193a18528c6d1d51852f4995642e45489909d2f451b1e136564978bf1468880ba2a8f72a42a4599461664896e4682864b97713c5f95b05c9262ea2fc8104b8ea2fcb70b713a46846843ab6ac85a4912da2d2ac89eab633cbd23c2bc1a6ac88118f2b25e8b723c710af056d75564bd28c21c61ca32ea4bc2e4bf444b5))
(k 7 13 0x1a661d592cc224afaee0892dc6b8699875655b0599a65c8bf044ab62fa598ea5a834cb531c0afab65a91a61868438c3eaa6de8912da3266142fd792b610a10a3e8550718aaac99e17e6393212213a17eb18adabe6b8564d75d4336ba85babe698b6af20d71661462844c99e1ae4bab22d231e448cf5b5872d41362a8b912210228c47b661725b42a5bd5f419b23c5faea57c978a315b26426423c9716614623ccf61d5930cbd)))
(br 103
(br 114
(k 7 15 0x5ec35ebd84f436af65394a32a32a6884f4d12942942948d132215991fc57c3c8952267581872eeb396b2f25294e1871915dc54c97b0a5e4a50a5234beb5e2f644444c44d7712a13244d736bd950b0b2a5acc3899564b50d7b125ecbb9612f25f4caaae1572a46642a5570c31a20826091a2559516a2f659c5dd9116a5e42ee58cb3973344c39796bc5cccd84287f4bcafb3230ca50469a2ac8448bb96b5642955318614a4694e5f856488b2a55cd3)
(k 8 17 0x6895f0f21a2428a966416b214bf16b0cb1565288508d2fcd10bd2d48b10f0a90bf10f5e4852f42d65e96aba84f8bcb120d75cd530995dc5ccc3051ad6294d11752d6226b689e94a5a88f97905b4539125856b2a689889ae65585cca50a994abc97e0b50b55acb973427a5588d08d2da5a8b9afaae8468952a62ee16ab08509128985aa7a1992944a97eca98216d5e42ac7d053af22f2378518a92fc698a12f41f55d06b47d07d15325eacb0e5e96a0aa2d43eb2a17e2ee0bd26587097b2a5dc2fd7929cc118d14631a478c10bd21430497aee25e31d952f25a94a2b26545648790a2da0a361d592f419628c609062ee3224282bd8933658cc39954f461d590b395e304a32d4a50b51215dca992e10b2be5641b52f2a65dca52acd138c294f70a904506f18f5b42fd6b1732e48517a1724a87d304ef))
(br 133
(k 8 13 0x2ac6b8ac96b0b72f4bf22c2ac564b597e0bd16e5f9aecc82e4bf0bd2d575057c8f19628c4295e14a5b8294991220af244d10a361c508689a65e8e88beada29423c4bc57c2152f2bca50af15f23c2bc855644bc5296e30e519a25a9c60eb564658b908725c68829c0de6ba7a27a21ccb0659c69796a5285a8a52f64cc2f6528294d12d4e31763acab15b1d66644b8659561774dca730c1665a8b934ce50ac96a0ad89b2d4b735c2f69e9970af03c8af1bc15e389876344d9ae5a94a0634d7294b52f42f416a298408c3ae6378c3294bf03a825c752dcb51422f42ee15ec7857afe2c69785e4af1c6af8b189d1772bcbf2d42d42fc2b92e5394a65861823c5dcb7224b534ce9)
(br 97
(k 8 17 0x4596a116116b59772a62d6ba97e7599627657c3ac43c584fb5ac88847ceb2ee52996608b593b2be0ab5fc25d5f11a11f2e6b597727a2d6518b5ab22d6baa1e0ce22cbf3ac5fcaf86085f8c1276529d67d9a216b304d310f1d611a2766b83ec43c8d35d6b3045c8b482451113d05526cbd0bd1943dcb39212344a982699de08b15f16311e27d9330a2bead830a5ead656c9dafe6b8c70cb15f294af2d42e434a658b52945e97e0af17e528c728415f234c10752d4d33a467cbd85299f0b73acbdaee1d62344dabe14a14e6085c84d94a196cf8fe06f2cc57c9b1720cb2bc4d94a29d3304c8febb8778a72ee2557b0870a7254479d655867c64d2f0a514eb595f1fc5ac2555f3ac2dd7b3ec1d6468a90cb14e2dc1a4448af0da7494a1d25c97e1d20893a44cab21f45c823c3f8e226c2bcbf912528ac8af11315f3a464d2f27a26ca517225e25e2b24495eca8f65a85788934ce5)
(k 7 10 0x4697e688489a61791a1574c10a916312f2bebc982529c61532be6b82f24c94a3444a9c65b8304bf1a217e344a51851d633e10e759821d65f852996558d301ecb714e34d5909b0b73445f8d7294b53943bc698d106b9162f25d4b597e304eb17903acc129cab15f0a52acd138cbd)))))))
(br 174
(br 116
(br 117
(k 5 8 0x638cd13e2341c24e89511a32a5a96e03624891a6b96e8585084c8b31965a88d05a9ca0ca284cd2fcc3)
(br 173
(k 8 16 0x3626859b1b119719b16a6a9870d567da1332a38d08c31dabb838ce15f4362335975c438a7249d05cb925a8142e49aa3846199a1472d47083850f0892d4cd6c4334738c316e42c3354766415e618468ed146778768a316a4f8638b52dcc16244ec13ecdafa3125b90b1795dc67c5f59b1751ca3058919b66413e5a8c91ce6659751d570dd9bd2f2a48488a396ad08e4b1212217951c5c96ad88362579a61bb35eca96a3bc2dd9f4ed110a48c739c5cc71aee12231c32a488b919a5a8598cab2e38cc951d7f0379ae13e4ecd30bf8379ae5a9861da34cc70479126149e8d32dc1a64f8c498e33ed09991de5082244ecd76ec1aa5ab2e5cd0f0d70c71decb9733256b)
(k 8 14 0xc48c49532f6a38a395f5fc2d45fcc497299842cc7ade2c29d97328e216af86fcbf2be16aa393b0e10a1354654b54f56b0b599a664b6b120a395f276654b530c8585c94739c2e4a38dead64ec2845ab2a6a8a3891385852cc0de508e504a98654c6856d1532c2254255a1334c915f16d55c1475fc6f1366181bcc95ac30c30c6f1365b8698c95848d0b591a2545acb516b3249f0d8b3630ca98639721532664d8c7624312f2b0a2ae614615896546246256d0c75accab427698216d724de8abb2a186609a10c1195245b11b1182c48c597305faaedd97f19631632cb72162e6619662f62f66586197b66c192608b35ad470af0539922dc3bcc330422413e6a8c35ac3242246a8c9216c596e112ab97e0d355c5b8c138c6ec192ab96b0e52dcbf0e11aa30cb59de59a763125fc27c182c497f30dbb4dd77)))
(br 136
(br 157
(k 7 14 0x38c3046a9220a33043549162c1cabe8488b518b2fa33c2fce4aeeddb422eeb083446ecbf1c6d08d7ac2c68488b56143762d45ad9f146d09821c616a304e51c2c481aa5c96a1de1daca98232a30a15660922718634c29221a21566086b86a97e5ab2a728e16c56709d17903c9ae2fd951725a86b8e56146542ac6f45cb3e3686b89b17e5a8a3304f7)
(k 8 14 0x724d09bd2d46545f92237e66cc1192122708274b39c235448c246ab9635b4c116ac48c49b116d173336cf97e15b2dc65873ade16a6786a97e898ca8cb3dc19e65853b761deb98579c61732463046799642cbf59d7711316d3043045b5136247b9671675fd5f068cbfaf6608b50ab1aeb5867c759bb0ef166d596b1532b66582d55b65d7517538c870d70cb97230465ce15d4718bdb2a4a8614b5b2e3766c55b05a8c123c56cd714e32c71b3e5185a8cb1850b56242d42d5776842d4bbb2aad863cc12ac5842e5850d09ca3ac5dced32a5a870942b5830c758e70c104496a304d526c26cab6ec1366084896a2e5850c138d9b44d47))
(br 106
(br 171
(k 8 15 0x19b2e265448c27657c9e891a925988b334246524912ec22c4897e19a42b320951422d6778e33343342e5472926785c8584e1334c4aee3362be668b9312312b683e9ce5aaea0cd2ce9d8b4866a76c5873838cbf4ecaf96a31eba83b5bb0ef5ac2be488cd16a5ba7a33619a32a334b55dc33589524d31232ee5ac38d470e34ec082136348910bf2e4ed0e30cd6253b23c2764f8cf28e77862d6d0899755b4ed57cc10bb8dda465f848ccd08926c2764d98232a4c9761991c24a8b0999244de8918458499365f9825b8585d11826f42ea3c85f82fdbb48c699120bbaea5f982668b594744c63c31666b1256c63dbd4f4b30ca9225a8cf848cbbba2ba98d025c5d16a44895089215892e4e5)
(br 181
(k 8 16 0x658c286090f0cd31d971972d5751460c11ca3ed89332384384cd6ec334768879ca30a394b096a89855a420ab2d232c6b85b9f6dd97707d96e335610b5614f704c85f97219a50b8a3945a8d896104a8ca28428c7d7143bce290a31cc10394b31de5587793218d2acb90ef156468519f61825087b8cd1725a8f610a356b08395230559de608b50c7284394bf684305692442443dc850b499a122708d09da508558b93bc334728e1142599a69e85f856d71085624b08c2b1a122d1a7a1561231233958b2fc3bd5b0bb97e7db3e16133c584c10ab0912fc2fcb71761de608a366435c3343bc852fc4cb62b38d185faee1ae19a5dcbf62c2d5853dd3b15b072a462464f9962262466598e1ca2d4d7072aea59821ce50d897537672a465a45997e2e628c5085cd2119a5981422cc6f48cb489f2fc2cc5085997e609de16110a609853dd33)
(br 191
(k 8 15 0x42c58456d891af6346259518f6652318f2b6cd9711713323463a2cca46af82bd690c72d25ec27d7766c34632d3d195484224cd0cd5dc32d6148c16a47c3059f624d88cd98e362bb866ae223e31d9911f6555b51c68cca8d18e11720de60b1232ab0832c598c29f6a38cc98557c16e709890bf3bd232140bf30444c5f8cd3947bb125c46911309132c7b8af97e2cc638919473bc224e115f38ca14cc246bb85ddaf5c45dd6903b47b9725a86687bb5e60b129b8ad82fc37e5facec4a46199312654618e756c6252366c48d5f0cd07292259c58d2133e3047b85fb5eca8e8aea5b4305895dd49)
(br 186
(k 8 17 0x63c59cb88fa31e16a21460b125c856c8597b62459c6258f48c5ed5f334334d09b138419e376b684d8cb6bcbdb361895ec70b0a1bb5ec65aee1f666cbda461ca3425a86b9821de5c8bd832da163ccd06698f6bc6c5bb624334e1071b42b6aa60b51ce385890b9614362cd8edaee172b88d88e1625970dd85c8b50b533589196bb81c65bb12cf8d08c361c6242bdb166daf19f0b5182d0ada1973359956d4705eda56bccb848d8f15b5c43ea5c8cd5ddb112303d9723b49196a146334c116ec481ec7d0518b76c41ed212e410ae88919536f4c168462417242b6270a6e35e312d8865cb30cd362c799968468cc58c595f2fcb98c4b361365cd8f05f90a384214cd6c4cc96148c1a118931e54db1214b91a12d58504d8fa2be1bb1c628cb9b1ed0ada10a1ec1ee1af57ce32156d0852842fc6ed6d1a428457cbf33589305330c5ba2065aeee8b366645dc1ee44a8e112918669c22466096d62549)
(k 6 11 0xb71776ed531f62a665848d8906356748c62c334488c15cda163ca3a7a0f72e2c598f051982c498d13d0cd6eccfb2a33ec28c798d0e16240ef5ddb131acaace9d89d866b1251c65cd799f54d33)))))
(br 101
(k 8 15 0x56c48d670e15f485830466afa624d8aee16a42c2e6cda462261da3857519abb83b46497e48466abeab8cd98906199abb95f5fc39439432a7296a6787b9a22d67685acf7324182618719923946142a8a309d0c1624624b55b4ed5d40a70214a329c771a258575274e10284eb43c708b50e148c2845593e16a5b99aa387087099a189384c705fa46634639da17e334eb0c4899634e509f1561d65b90a2d27b86398204db123d827c559822d56d0ad9231976849d384648919852e619f56c9b09b57cc319f3421da385890a363d5312330a85aea16b27c27cc4a463125b84f9921c285aae09d27c234688758c1334304e50cd384c30ef1c26bd5319242d614cc2e4334334751026183e8c31892c230cd10cf2e48d0e32643ac274668853047293e1de394ab0e52dc3950b0af861624274910d09232756109d3940f2245231a6284cd3842ae6087297203d9726396a16936216a63ad630c913b53d)
(br 96
(k 8 15 0x11f30c2ce6997327a1954f4558bf28e6789e8be986669de0899423346553d2fa4eccf3ac19e5dc639d65b84ec9e9d626612234986728bb844ccf51c638bf26632a31c31cb94f4ed0518d211a1a53d06951c6547d03ac69654cd0468cf3bc33e349a63ac2ce469ca334c35842fa66866b2a1471972665cca13bc76ad61475ad7532413e2ce9d9de28e38cd70bf16a17e51ceb0bf2ee51cef0cd19b51ce30b09de2ce7184f8bc8b967cb397e9d82e8cc9890873ac8d4f4cf0b51c62ee648eb2dc5c4b598f11f13631c718bd93b2d65fb7e2e25a42445cb62122cc8b49954f45b57517157d9b0b906890eb39131372665f844d4738c5acaf98b4f5890caa924ed773b557)
(k 7 11 0x2d57513a0d31895d4b53b43b4b90e31ce0e734cba96a6883a25cd7527a6249d10a70834ce10e1624cd0c58d8afacf8ba97163c2658d32a19acc8ba96727ac49ca07933c234728728e72445a9a206194e18634cb307935c9d384112758538b316934ce11ee668738e132561))))))
(br 114
(br 186
(br 118
(k 7 13 0x4bc993446d44c89b0da8f21c84c839224b55645481ec5584d9af26421d5715727ccb05f87932cb70cb30c7d4dc827a5f91216e55c3d889255890c28bf1e472573694d52e429c3e85cc634bb8ab1dccb0a734c9d09d22422232c9d16e68827a3d95732cb90c3254e1027a3d8dda661d85f8c322408924cbf55c13e51db909f10e2dca98c326c51d1f5cc174186448da1f4a72e4c1)
(br 106
(k 8 15 0xe42c22e2718f20f2dc8d169455c3c8e23e848c8791209b224a38da1f40b32fc891561123ca661a648c5f9a13121a61665f91217e55ad66684cc8795707c58f1f16957137235a5c4a98b7584d08fade855cb310f1af2fc17e429892ac2465faae998448ab30ccd304182342d2855cb31563c82aed2982684696f4990fb0792d41662ed991862d4990791120f25ab0e1562dc5aad6345590558cc8448aba7a309b12cc5792a214e10998b56bc2250f1af02fdaf4cc851af6e5b10b53a42dc61d472864cc2e64cda16c4b8816e998d8a8e7d96b21e12621cb51ec1714cc7928674b4a2d669863cb59776c43057155c12ed888507b2663c8879a6372ab9c20998971f64286d6c44c86189926630a4cc9190a2d6a182cc8510f5cc8f97751c6104c9563ec4ccbf16a6085587d8f64cc39d5708f02696a3d86baae2fd3d0fb156a184f46134c89624b9)
(k 8 14 0x991862dc16ac38fb0a9182bca8ede835e658e951cb9064d110f25a8995642fc15661a8e0c351cb70ab4bccd0a71a20fa5a83449939c344b750c3441f65b8eb50c979c237a14e1025b8304ab0919965f98666813a2acb72cc2743357348ce14cdad0810d88cb30c5b9721960a71f42e96e0e32c25a85ac7d1f6348658c3265bd2a41572a47d1726084cc5582fccb30ca90ab99914e30ca933ccd2b219607d4f429c87069ad607b174fb0f21566699628632ca39335844f45aca703d8d31743e9f6479112a44f488861933584953857d)))
(br 216
(br 112
(k 8 13 0x1a250c1d666897166b08739652ae2ae295890a719e2ca30cb35853d0d72761864a8bfa6e1865ac2ac55cb351d130c30ef4cccd0778d35ac30cb5922624b0868aae9e9aa1a144cab82e632e5cc855accd0ab16b21652ace166b0a6619a19a55a8614750c14a16e48906b58b5aae14721654ac29e9961860a7614b994744c68a222ce5ccb18c398d26639c31ab296128e266b783dae60d1174913ecb30cb186276598778c31962dcab5dc2cc688ef087963614bb99652855858cab1fc8795733d2f)
(br 102
(k 7 11 0xab0890d70ab32c3a4c348c810538ab0448a943c2a44f97e2c6559822e82cc5acbf22c2a4a72dccf0d715e2ac2accb25e01e4a72ac5fa5e14ea183044494eab99e25e059244369d208f2acc130ca50b327a2766983697e51c2941842946d2fc2765acbf13644848848cbf224d330c0f225e5f9660de2fc9b98256c2445fc8903793eb98b993605baf65fb1209b13e448d2922c6a469984cc4ccb3136608999720e31f438c8b244244c32acd5)
(br 82
(br 136
(k 8 14 0x619d21d20cf64c5bae619e35c8918d1121aeb9ace26cb51532f65cc31ab38c3ae6978b3ac655838c5baae61c2dd531575ec2dd6f0cb14e196618ab59cbf0378658b98de3b8979a21861bc890e926cb50654915ccab0559eebda8e0ef1c61c66145398d59c4d9560f731a55cd707929c4d859a5e5a84d8d524616a619d214e0f2748ca92208929c48b1a2febd84196755cbf4ec29c224b509b156658184b53454305989b2d42f65dc5b85ba765f89519717e7483d9366185f90b10b6145b8c28bf2de6189b35c2ae5f8f734537)
(br 106
(br 171
(k 6 10 0x18f4f42cc5b8cb51c2dd6b0979da5ac3445dd8b4ecbf2662769b8b989b8b72ce5f82fd3308b2dce9322918bb81853d16ec49493220e94eca382fce32ce1771e4b7525951495c4b5)
(k 8 15 0x10f05783891e1643696a18830c5a9125f85dc4486d0b71962c8478b726c614b89951e4b50b5276458468b988b1365ba6608d48c5a986c982ce5fa6658cb28b3b1e17e3a461a6e16a4dd0b05f8e948d490b397e1a26e4b2a7a2462d430cb73a46358f4ec30c186b3a9226ec98b398d4ed7713d1ee32a214e951d7f0b397e05f8c3665b943c32c6e4bf2ac16e5fb1a10f224b38b397e0bf6e5731bc2ac246b397e428c28ef1f61de244ab0c6b725a84897e9e8878b527a13d2dc8790a16a74a8e18d35c664fb1333161867497e1666142ccbf3bd3b5ac614cc9651a13262cad782fd991f6c290a12e594225991732d58d06f0b5b1a30c999561c62ac8d0cb25c58cc69492d44f0c296a1125f9d20de30c17e9d82fd3b635af5dc1961967d85cd852fc8505f90abb8c982d58d5dd490479563bc658bb8d12fd652452f))
(br 103
(k 7 12 0x182182cc85953d0449ee4f4b550c58c1c6b1a162240ab2658710ab98428b564c30c4c8b5634382346b9a1e2141325589717ec6b3216b43c26443c8563430442c712d4a74bc10b625672ee037885304bf4eca394312a16a224264879c61773044296b2fc51c5aae69799116731e182264b517e5f45ad654f557)
(k 8 14 0xd14bce317609103c98271a5e5b84ec4faae2dc1b43c83511e9797e13d0bf246ab92f3041e44f8872262ee978e20795245dd2f27a4c99612a44c378c28f732c5f81bcc117e2653d1930b9afe1365cc4491a91834266cbba765f40b29984d5ac912fc0b2c28a3ae64f42762697e26c1646544d224b53a432c1c42644ed8d3262d82458d1bcfb0e918d32c5ac8f0e9224b51a5113196b992e1770b64c84c9662ce478c12ac2cc65ac609d97d2d6489d25fa5e6182924ccd7061a7617f5ac61a7a5a8cb861a7a9b9d21322cd2f05a8c34bcd10aba7a0590f25a93d3a4614bba5e2e648d3332d0b))))
(br 92
(k 8 15 0x1571d25b855a5e0bf2dc264c2a5e738594b58e9264c30c6a7a2d6c486255751c6345ad854cc1222641562fc913ed7f1932e299863cab16324c244b74bc3447d855a66c48688932462dd570fb0912ac4ecd317eb590a063d3b5dd8d18d55c4f56b08534a175850fb1570f75ac9e9120ab21533625b913b31e122b5848a7a2ee614d7a5e34c0da6889955d6535425ec2830c8962432d5707d13b0fa6a86a8da624089624c11962eb7219630450d89754ed)
(br 72
(br 232
(k 8 13 0x16e34c42ccb09930c167276619950cb3b5111a126430c659572c246832ced614b5097932214658175852dcd1061cbd8ba5588d1872ae5ec38d6311f5acbb8b38e35cc15665a2612f6153d3b42d416a1c9da1613a42cd6b2224684bd112642356530cc10b397365431a58d8f09dafe4bd6513b4442ad6b61451c30ea396b305a105ba2233e30c26c444bf25c30c444b518b2fc894ec215470c3342a4aee1772fccf86ed7b2e658d110b516eab85f86ecbf4ed6b0b71561564dc998b72fc24caf59c5ac5ac8517f5953d48cd5)
(br 202
(k 8 14 0x264e90d730a8896a0e92d4d305b8e7444bf0cb10209a584a496a09b07488f114892d43298512a888438524e925e5a9326182ac5d0c28ba5b899344584175a10978fa254b70c30c32ac4f9123423424496b2fc16a16ab99d213b6945bcbfa6e58cab89dad65fa462e61a13a44496a09b3a44a95ead81124f8ab12e2e88d614d50b084d9ee468bb8b98b323437a5e2cab581e4b716128e7b8b097e17eab8594f75ac16e7187191e3bc1bc358932fc38c894bc1372fc9f0d1137224ab15726c5d12a6a838c618cb2c69782d52f21ced0b98e330a186b38de0d53dc9baee1732d52f0459aa2dcbf13b1ee30c9b444c1)
(k 7 11 0xee8ed3326446b5610b52245ac18699ac2444634b568423476b0a0b725ed097712f186c29a21851475ec9705f92f25ca4aee09b3a4c28bb97e31e9e85fad69182eec69852d4332919852fc8935428e76876ad630a1ae2fd6b0d72c25acbda8e6a8584bd96b5fcc29861ad1114dd855dcc1)))
(br 62
(k 8 13 0x19e44461a8e21e409522d40a75bd2f2ce61c2646884c9475859118211138cb08d15c459c21e61a5e1c44cb32468608bd9af2ae35e55c7927ab884f4896343163cb222de31ebf9570c15ad990ef13e33c48ccb12f2bc0de16c410722ae3c9664c9aa0795844bc1c4b52046e4c12222657d0cb16a0b519630c9b9528885b937344264449aa19e2dc2a433cb54441762ac89354f711117f2c24ccb59aa33c31e999112d655c584bd9574ec9bace608618266b098621e6798215630c73a2219e19e609112d45245cd1126426c35c790a496a448cf0892cc4c9aa898444b51123542244c82e861932549661122c6664ab966688688408d08ba156889520892e6408d52d4634ab90f264cf0ab16f0d11c6bb9610de878618d52d416a6797355cc14bd95)
(k 7 13 0x26c4b8092a49aa1749910216e33c10f2cd2f28655c9907b2c204399e97b0a2e95222430c354bf04f82bd610af1bc8d1326a854cd526c166559869984c85f85f837a5e438438cf5846b8358b330c4d8e92350f0890893b41c626ced0a497e6791a13659c9955cc104ca5e2c25b844c2ccbf1562d65d8c3224d508d21e2ee2eebf9612d60deab9aa17e6791130495)))))))
(br 198
(br 204
(k 8 15 0xbf0dc93357c1a2ac87dabe2b2c2a762464f58f12317e2cc35c57cbf16e0c32fd851671ae678ef4ed6b15f1235654935417e9182c65f89519a91899ad6264d562448c334214d11225f89993d32c2466a85fa66c48b58b59676249e8999aa5b89e932ab81963ec9929408910f264a530c708cd2cc2e630c6691217352499052932166448b2922c28af93b1664b9aa14a0bf1666a85390a4482cd0f0a52ac9909932a3b4b59892a4cf4bc0d748c4dc1955fcb58a2624bf30ca5189149266919aa7481d65599e39d43)
(br 72
(br 136
(k 7 12 0x55a920cb2ac32c4ecb309b4dcb50870b34bca930c16132c4d96a5b8a48a91854dcd7059a2627429c3a5231665a9a62d616e26e1776554930c4096a08a2dc4093a5f82e65a8975249b8bf0a70d71772ccb51562ce5f96b0f70b72fd3b15913b6852f30c17e30cbca92292559965285a85f85fa46615592c22ee3b41366145fa6e5a96b684d5)
(k 8 13 0x14327a4c9961322fc4f45f996ab85dcc289e97330a619323345fa5e14325e73897986186758658c305b92f754b2966708738e16156109796b1867d83448f112558b50d095957c7453b04bb429782dc77956b596161426e6857f0891c62fc6857f52412e5b889b72376aca8655c322a1ad6bb89d8d09b94f4376ac86b8c79965ad3d5fc5accd13316b292d296309dafe2d699b765f8ac96b16b15f2ce5cda14f5932ae919aa1d65ec6e4d09934f429424d7f4ccb086e4a505b94a5f82ce5296a9ead61665dc294b512e9784c864c7712e1233ac659772fca525ea4899825c57d7f48c5257730c2fd6b1a11a50e2dc96a6a82dc61a460d70c30d7524978a4996b993d06ba927194a1a1524d52d42ccd342ce9))
(br 84
(k 8 16 0x5e4cd13d385ad0e15f4b29950e14cd610855ac334b38bf0e10bf55d3319f524344b0a7ac4816a5297d5ac24655d894cc2040ba9e9c2b08c4a92658678c48cd2dc16a678e7585430684a53129e9320c313d33c615ed2643b4294449860cb1863d8bb94ed08264c364c43cab8ca8ed132d799ec48c39950d78a76b4be995684c2ac29781f42d57d6f430c39c558c344c33d6705aace4bc87073aee33cf70e4a92684bf6541bb525133841ee618a185aa926455729511)
(br 48
(k 8 15 0x294d56242952f2c214a1ae32c5f829559344b544419e14ac4a5e25e564cb0ac8aa16a52a22584624d52640a54f44cca4aae312a199616b15714ebb9af6252f0995840b326470ab2724e081125f8b5a7a9199313b19abbb126a83e8408448faca83855911317ebc88996725ec494a17315934ce10af10e2fcd12741965a8871614bc99445f904a9722244c8ac991099a46c49aa1492646a96a7486bd111af35414a888cb524525570d11592244aa861676bc990e71c22d619a5858f2b26a8b58d116a888444c31aa4c8618312619561111ecb54bc4f4cb0ac89eb123d9aa16a32d5729407d2d5430990b54454933c30c34d0b2d674b2613d294112ac89d97e88868ac20bf444851d21964c9d612a26434d6b0aca9214a5fa2212a2644ccd53a42fc6a8953223a55748de1)
(k 7 12 0x33425c5a84cc7b2b250c27a3d895624b935414a14a5cb1297868840959081294b5444205610b702fca53553316a7482d4688bf0951326a8264d55ac5249e99632aab85a86698674a4612a1864484e9c2093274d116a0b5564992cc49)))))
(br 204
(br 116
(k 7 13 0x4d9224dcc31320d748c4b89984689f64c67cbd9335fc4cd6b0cb91a9b83f8d28056dca76b589d82b13b5ac298be8ce4692f244bf30c099ad62669797e618bc8992d62d630d3348c2fc9b2dca50bf0a4af62f6cf98661c48c1ae598b707f0f22142d6919225f84888b0bf1663c86f43ca54cc2ec87897264d5)
(br 106
(k 8 14 0x5246152f16f149276bfb3e21663d9319f28eb58b5a8612367c67d432d63f8918dc9a356456466a8e11f51d8f0b8b469e8aca9213213d344ab1f6a18898768d12865289919ac485595f5ad7b12f39e6e4d18c9a8e2fe346bda7627ac484a8778d74ec5fad68785b89785ccb73ec3ec6f0c296e3c82dce31a25589b29435c37851cd71767d84488f1a25589b30457c21eb797f0304b72ad731a157d2f2d65984bc870b589321c910b393b3362d6af842a5ec285ac89624a516b12f294b32fc2be5f85f92a67c2dc59cbf5ad234cc2949189e9662ec34425e68b9a2ce5edbf0d1654b70892460afa76529a25f8918bb1664c8918d317eb582fd234cd57)
(k 8 13 0x4c84f4b716727a1a66685b97eecaae16e33c39c9950c16e14a2ac73b0a2cc1968782cd0f68c4299e0a524458cbe973292d193330c994bc38455ccf10a11310a152468cd12f0c2a5eb9967274e132c05d654468709da5496e1a24c82a4bf0ed0b59c230c85a6619aa3868a7a658b59630ab18532c1bcc317e998658c597eaba5e19ea194ac48c7857c33d4727687876a46052a76276ca93d33cbf55c3443450f30e2661c6878718de0f25f9da2ac4cc8785faae5ba5e2ce47c5f8dca5e2ae1d65f8c492f2ca8794333d6b08d0489ee4ecfb06f2ac32c65443c6f3ec5585586f4cd2f30cc1)))
(br 72
(k 8 13 0x2c65ccc996b1635fc58db70cd1a14bc342978c3304b29630d52ae1ee888e95ed4965455c276619820e11ee5285fb2a888bb8668b742c57c5ed6b2ee619d2bc87482765293d1da2666aad62c63a451d6f5fc5bcbb8b7a665cc43d634bda161427a4c8614689329785f8a397731ebf96b25e0dea19aa2d615f2d69998626e859d2c882ac35c6696e2224ecbf3ac34c5f8c335435446b0a2f614e1aa5a8b768cbc8b2b0e27651d9525c3a4688b29322768882dcd119a7096611a1262764bcb713b5ac2d6b798751cd530561)
(br 96
(k 8 14 0x9796118b2865aca717306796a53829d4743d9516119351c51d952fe1472d5436bc23c4d88d3a433c668b0a7a35e5f82fc67c979432adaf1b44bc585af0b71dabf96b43c6548881864ab2ad78bb94a2e4b51610a533cb58ed0eb444a709d89b2ee5296b3a5870749852f25286a8e913b4bc30d6b43d630d799e12a4dc7d96e2ac44ced09d9470f66a889986bf82945a9ee2fd110f717e4f56b09e89ea865289e9da5381bc1bcaf2d4e90cd5857b0bf0bf6544bc2d4ca97e5acd518b1955cc6685a93b1734bcbf0d196b6253d33c312898bf0a52e69e9793b557)
(k 8 14 0x2ac7b12a2e63e8ca8c494a2e4d135450c6252f1c40bf294b517b3451119505aa165285c426c2d5331c42d58732a5285a972254d53a43356112f0c496130cb299a19a6a9c90d50b316a4c8951573929784496133430c234d53a59512432c2342d5950bfaf22666594a16eb59d250c2d52f071a862dea38a3abe63c25eb997b2eeca96b2ca1af51d850bf87494a99874af62662fd571570b934d6b0cf07b2ae2927494a2e4b55c4d504489913aca86a81bc5b9ae0d51ec9b2d41125a8a733c1472d4a4ade16abd9960b73a42dd5714e5f94a38511025ea193b654d699e0cf1572cc7d354274e1165133354cd58479)))))))
(br 180
(br 153
(br 96
(k 8 18 0x16b2ea758b58a9ac26680a75843dc6f136294438c74bc5f826d2f54ce30c5b1e26c26d9b0870cb4bd4713e48c5b553010eb69c65eaea2f655c4d8458bb1732a64da5e66854c9799ab082f4cd32a21c334a55acef32425e2a616a46ada3dcca8cd324b706492f06f18e19ab0ad6778d10cd1215ac3bd753acc301bcb9b422946ec528c954c5b9c648c156718bfaf6a382fea38b70c91732ac23cbb4bce318ec785f8d75ac0b328c4a8bf2dc346bf8648b9b1e979ee7d87d89b19b1f6a388707da8e4f8a399b30c28ebf9893265852319325ea98b9864ac20b31acbf5acef3541e42fc55c63d2f26c63ccb0b768c2fcb398e5c82fcb528e0a516a16abab12438cb992192a987546b5b95d48985b8ea8eaaeadc84d976136658c74bd8f5b44bc0874bc9b2ce2fcb5654ed)
(br 102
(k 8 12 0x1aa708e312f2d6778778a51562f47087596e4281debf9891c66a86a8850529aa71a5e28eb095e0e11de5184bce12143846b8bf0e32bc63c22d2f2d6779aa17f3acb761c1c67084bce10a39c65e9460ab31c4bc2bd4738cd50648ab2cc5396e1c21c21c287848ce163c5f97a2462ac719aa658d705ea46142618c9064a8e54cb584d863d6d5ccb0a462465acbf354ef0ef1715fc2f58f3ad750c78648ab2fe63c63c9b51c3245ccab4bc5cc35c892c22fd6b354f7)
(k 8 19 0xeb1a2ba82a9c65e86185adbd2f438cc932ab083e8c90a1654664c392211661c5fcaf2944bc29547048996c78558bf5acf704d95e5ac1476bc9717a7b8bf2e40af32aa3956719aa1752f454c2ac51cb735458418d294af3542da648af14a5b8458af14a5ea5e7186586b56d0bf0a54bcaf35432417eb69961a55b4d55d4ed0b096e01f4e32ac4dae611e5fc6bc5e8978af2feb689112f2fe529c6a3863ce354c4bcc30b75ac5acbf3545845fcc792f147294a996b354cb0498a996e0972f5470915acd53445ac659ae7b96a09f38429431c649c62c217a30d7505eaea2acc73852f17512f0bd12f31d751867085282952f38cd116b35c35c709d63125d46641927daea978bf3b47b96e0c69c22462ac8590a3125eb320619d638cbd1922461c6584bd0a990ad69c2ba8344c316e2f4f732ca9)))
(br 158
(br 96
(k 8 12 0x8d06991ab587783bd6b3341543bc15675ad6669865e81f61ae378c75acc32945b866c61d473ac1de5cad60b59d65e99a1a329c618a18429a32cab59d616a6394a2c268cf71651a22d41874bc8518e31ed194a7199e07d1f630e5fdbd684334c315e1861863eaea0fb51c25e4d96a25ec782d5a35ac6f561034c9b2e57519a7b8c789114a157294488ab3444bcfb38cd51b509b2d468468d8969421c4bc9b1a319ec79632e40b92d4d28b59631b4a531ced)
(br 102
(k 7 14 0x5587790b0ab0bd08b6256b189584e132c32c0a521587187384e304296138cb599e3dc5acef4bc2c22ea778e132cc310b1861611d4e10458e1624bd0e130eb28f72dc2fc0f26782bca112252b0e0e34bc68d47033ca12261226b8cb2d414a659562fd6b1472d62d6b19867b8698c33bc34c316698918679a6baad615634d87384d5)
(k 8 14 0x19650cb59612f4214488698698913dd6b08537ac38489866a8564336624ab8c4a164294a71842dbd0a197ac39d62b22e4e705295933c2e64d961346a38c5a5e1a12f4284d318d1ae48ad630e15961c791593445fc508d7a5e15e6895729415ebf8578c7b0ea38c3a5e489c612f2d6ac8c79220a54bce32ea7d86bc284d32ae5c8d785cd2f0af5fd590395d45c9571f4e735413618e2bc26d8729431c31caf0af61c5acd3564d50c49aa28c65aea7696a0979ce4285c8214b95ac5a97a2d6de810b344856c43ec35cb51a2c494a05e8a5635890de96b23432cbd5841471bf216b592f1866583a9465eaea31217ab083a8bd07563d7514a5b9c231219e25e6385b92f385753b4a9)))
(br 155
(k 7 14 0x39d6330e3dc42c26c484d10d52fce755c3ac5dcd5304624c787b8bb98f1de3e863c55ced3043b4b52e456c2eebf8a995b67c6eca9b1e5aab215330ccd197384d55d43b47b8eb1de0af6cce70b51750b53246a8769a65b8909a20e12dccd0d51a23bcc15dd43073865489142ac8a51591ee2fc910bf15b564ed2d463c778ed2f46541f47b96a6485d90b0c73b416e4a8af30ce10385670e15d4a90ed2fc54cf734459c226ca8bf3b454cf730511)
(br 163
(br 96
(br 113
(k 8 14 0x61ca532a07b23c978c396e0b74bc599f618f18f0b72cd6d3ed7509092f2c2ca95e2da2445787b9f65585d4878b55b45d4ab0870fb2dc559221ee5284d834956579a26a8294879a208f1aeba8489ee7d8baaf215e24228c7b8fa5a97a0a716a1569785599aca8bb84296a1d6b0b0e68c3344bcb68cd2f4ca8a55e4cf17705ab3632d2f1bf31e6ec4383eaf2ba9da1b95d4d184d85a956c385d4ed17a254528684a51535b52f0bb97a294cd5e414a5cd2f3ec19eab961654c9)
(k 8 14 0x4d9aa3242daba98e0892e6898439722d65cd2f33c14e6183b5751132e423e5cd6b20c654c299729c30e5e575584cf0c7156186538cf344eb0830bd5d404d8facbaea2eac2831eb6aeab99da2ea3b4d10329866699625e1a5344b71d614e32c638638cb18f3456d1d6ba9f61f619e5d4b535c5ac5589b06199626cd70d09365ccb085caea35cfb0388c33ec6b9a27b86a9572fe6142f4648ed16d1726a9855d465d2f1ee0d543c9199a1970ed32cc9aea334979360cb3245587b8cd0cd5d45ad2f30c186909750c93344bd9522c32ced0f73ed730cd0cb1a15acc31f612f23595584ef))
(br 102
(k 7 12 0xe32d4708ba99209b3ac2cc61ce1584384c31a216a6b96e0c938c34423c14a6790a718c32ac5cc64867956b58ef4bc0d129491868956708b51611772d65cc558a116aba986658678b09872bc43c5086642857530cc38af324ef033c449422ccc3032986559c26a8658618584b9ad62e626c71b3632cb51731c626cab354f7)
(br 84
(k 8 14 0x38439c679751166886797a0cf5d4c918906890a625990648e117ac3ac217a1c2648b59ae19e7185a9a210e324ed5d4584af2dc0bd485bd0484eb1c65e8b9192385750c944c5799619261c3245e8ed0b310e324c79c2ba833ced0e70a7384c944c44caf4445d4344e70b31bd5acba9c21bd324ef0cf38c39c11688992332678768719921c6688559c2bab360b510a2daba9a22f41c6b68b314a649f60c938c688cc975384cb06595638c66ce71da57a5e11a2946546547b2da1c6529921bd16a32ab096d0d75d4c932c5b4b903d8cb38c32cd72f4f7)
(br 90
(br 123
(k 7 12 0x1a21ae2f4b09460c91732f4d74440973ecd12dc186b099614632425e6496e32ce30cd8fb5bcc7838cb71ae18750cb995e5fc35d110cd95e509222f617b26cbba865ccbf85bd432e6d1ada33650c65468ccb5cdaf044ab21732865b48926c564a10e309b35c344cb0893ecb58fa1f616e718d717b2bc912f4d5)
(k 8 13 0x3246a868d7f0c944454d6139c09139c76a225fc4456b25e2261c697b120c9655610679c61221221125e8ae35e369161c6b69aac3835ab699209799e3e97a19e32c33cd13ac1965e9ae15933cd509797a0d519b4bcbd564136518688d52dc1aacda5eb68b939c21c1c96d0c926c372ac8aa1aa5c9daba89782da428b6936688d78911875b4790cf284d516125e5e86a86a9595d4978508d544447c6383d9751464d996768d71130b730ebf889b6215b445931136242e42f5591135b40fa6a9462da5baea1bf3446e463ab60c91a2df99730e6bc9b1bf2ad43071b362da2ad734bc2256139caf))
(k 6 10 0x65437ab096b2f438c6b8e718617a64aea29435c758e72e40e30d29727397aba9a215e14acc8c32ea17a24438c850ef30cdeb0e07b922d2b2a1421567b8c75acd5)))))
(br 90
(br 115
(k 7 13 0x2c25e82f57532461c654a30972dcd11771bf1c667855855b2a62c26c508e32ed2f58c23cd796f34c1466885c99244438c508d796f26c66c911591925c9aa1f617626c971771ecb73dc26c3d83363d936508ac9662222dcc719e2b26981366a9da5c87185992225e4497a0f63ec4d9920d50de25e40b420499aac9ab2136649110fb11e26cb7344af)
(k 8 14 0xc10f23341827d8579636542bcb9b0e9782b25b860b0e31d2f32461c192ba96ea9861d6d1872942946a99a30e30e6aab20af66c35553079182bb9891535859533c16e978c10b9ade27c5dc5287192226c5dd750ca98726caf2a65b85c49b18766c61c38ca509b25cbb04bb2a658d08b989710e5b8c914a7d8304bd5ad2f0a132e58422cd10d132cb999e6a9ee0cf0c15d5770c154ceb0d51a62ea444518564af354609562ee0d5192baab25b8ac8445591822da5657522466d7317738ccf09f16e33c648678c95d5530cb85294e6586596e196638ba86398218e528d69632bce31632ea61ccf4bced))
(k 8 14 0x17a30eb699538cc905baea324344159344a30fb2dd752f4e705b8b339c678a515e15e5596b35425425e1c667956156709a225e7d824c8885996e689ce1613447d8c6b2a222529921751ce7d97a2e60bd11655975175095634c90871992cc6496e708eb1131de69ad62221a2c4839cb717316d33c2daa994664aea0c94bcaf11334c445633b4a90a70979c63bc2c277ad655822c539de6480b72229797714a11a294cf38cab3442eeb6832a698cf6ed131734bced028ce31de2ada10655a54bced0389aa0f712f2feba9aabb96e1c62da979920ba8b92dcd55acfb3041c21deb08e33245cc5d427c679a6708304c92c2778eb5ac38c32c598cf1751955847194e709562a62ac29d2f344cd))))))
(br 186
(br 102
(br 117
(k 8 14 0x16b1475e4cf0a916b33d7d0a10919965484dd7d3043a49530c16b2865399e2e85a8bf17f2e663d330b52d69e82d4e909e97e549862ac7505483d94e658659861d29b8b70b59d209f51ccb43c2660f25396e559c215f48c6185bc6c4bf142b584496a7480fe284c332c918ab16aa38538ab16b2165f835c65a8e224b52dc34ab582756b0855e547156608548a997e2ac17e918619422d4cb16136215348cb58c32fc5a9d20ef48c50982998312e48bcb32748c14dc28c508ab50cbd)
(br 113
(k 7 14 0x97859a1617d1aa9e99e18202acd550c28e6a91e5a8c133c858858558408c91aa2acb521667842cb55dc33cc14bd8712f03047b25e64a8e28e17351d2f33d791a20c92cc558a985d84198729c5fa5e17eaf8ab3041462fc26c4395617e6498225e2acb335533)
(br 123
(k 6 11 0x28e4d8bf1433a430c30c6d0ab17e998266be8d51b45dd7b324c1057c5f8b53a4c30ab51c5b92f05a9d2345772cc06117235cb50b52ac4f4bf354cf)
(br 119
(k 8 12 0x2f66092317b33c2f2979161aa2e6649430699aa2f53d0cf2fd6b0684bb17b51cb585d8bf54cc105ada1182648a117e6a95b0598f63044f85c83c982342508c488b2d65f9aa1972e65e85eac22fccb063c7b5cc54d6138416629c7b0951426a8c9982182b599291a661422fc21c6498221e1333049ead63d8cb81950f32c8f04d9825183053328eb082fa6492a13326e5e832afa509d219297832e328bf1360ee26c7d284166648e10612849506492a26c43cbd973284c1354c3)
(k 8 15 0xd526e30ca385a85a8c951c26651cb530c4cc65d3742c5cc9ead60bfa66266b9a1650c21699abe1aaa384cd5f2d616aa3986d088589b98661c50d6b5dcb30af95313e2be5aca39aa27a858449730894f4b72d457ca9a660d88c75cc478b32545cca1064a8e4dc8913316a34c9b0b54f4c356c1844f4a39122042242845ecb52fc2d463c2d5893545e85e94e9e8354b50b53254968c6246185b8c31aad897b5ac2e6b797f17109218442c3db625e86c48912a284c315f17e54c3d84a87530cc90c716e16631251864936284bf04db623c9aa99a4606f14e324bd17d1332f4c330433c518890d311218eb9831e53a462ae6985599e14e63a7a13d1aa67a5e1122f6598c951d6b02bc49284324509d20b35cd2f0a3a4665855ac215234c50a7a6185ccb32c256d7905b9922ac16e55b422be54d5b15b32c1865385ccc72cc31c5b8b097f31e53863ae61425799691a6617734c34d5b344e1)))))
(br 90
(br 92
(k 8 15 0xd8a222daa38429264b824cbb89b10e448bb8fa1a6429826a8c9049a8635c6999e0b58d0a463aa7a1269984845551c60848c115ad1dc18e4d8ea0eab997d3244dc99859a7a26ebb859a8e1333122fe9e97e35d230850850852644d0a11442146d1364b9aa7488882244a88a2fa4c99e7586484c8851d25b4451930613a41922fa862da97b5a09ea4651c5ccc93a43a4992ae362888c5a5e3a88788795e34a625930391361ec751872845dc2accf3dc4f461d4334cb69aa1461364cafa7384d848c87156658bf1863241e4d51d618e608679111733a45dc8f9aa0ee6584491f18e08731d73304065ae64398e1966184499215e39cd526c33c6a8658c73a58551c1862fcd51921aaab8bd89197e748449829b8448bb89931c6a8cb1d619660821cc15cc1aa26421cc1224cf50c4bc3a41349925e304c70e930c2646099e136224d54f4ed)
(br 172
(k 8 17 0x12f075aa632658d770d356c64d2f3b41b41cec99871b95cccb98d1c41c63c912326b69aa17717f48c32ed6ab6309d20bdb4661ce705e96e17a2dc6599217f1872bce71f6142324449ee6a8d69d233e342da9dabb8bf85b95367d5b0890bb9da7181f4e3354366f09731da142d19ce17a68832c509aa7b99e17a0f2679d6a186a8f70559667386aab617a0ab16e33cd08adada719aa35c1976b5932b65dc2f426c26c971126ab0a32ed09ce17a7583249b0c91aead8eb3a5870599aa1aa4486a8d7264724d09921c63c9f61ce17a648eb0e717a68817a6b8c707530c6119274af23263a26ed9b0cb03cba27855b1d633c44b5a057912bb8cf326da81d63c936614718e9142225b93b5470449d21d264865c76912698d707715b2846b8619666a83466a9ce16e354ed1ae4d89197e1ae0bf354ed1cec282ccad9ce2dcd10d13ad37)
(br 182
(br 163
(k 7 13 0x19f065af2cd8d7b1e1876bcbb8a9ab6c4876b2218f1125e8609aa2bc63cc92fed08919772b631c758624ed33c4bce719b2f65ac136618cb56ce909995b26cd765c304679a113363c1d2d0b2e5acc38d6876b5e1da3ed23342c4ae604d977354f72b635c33ceb3443ec68410ad08266c7b424d9893545e4ed3042accd8bdaf2678679d6336684c485e8b7196bcab637e3ec4bd875dce3)
(k 8 16 0xd1875b0ec7819e5dc63912608449c6768bb83ac8919e1bf224c13b41ce2a65fcc79aadf8eb3446eccd8cd9bb5dda368419ed09731a23ad6b0b718738c688718d53241d64d9dac88718d69da1233b4224379821826ab120448c135add860b12744ed0609da6a8dc9ad3257752418e608bf0ed0c796b3b430d5f31c0f6918c71865e84d95f15e648bf3a4684448439820af684e935430c09b684d5304f71a20c948c48cd513e1363dcc31731365b9ae16e18254c2dd5f3241362ccab0c12dcd538c07b1c6748c10e32dcbd0cb182768c33ad33))
(k 7 12 0x67a2208933cd509b15319e6b9821772dc679a205b83d8cb5f5473243a8a18678c151cbd2160c14bc678305a50af2cc6783951c30451c791473dd77354e30678284cf28c718b08891964397a1463a8c30bd344eb11113619238c810b71924484dca3912184d28713545c4d08bd2841ec5b8a197a4bca91110893541d44984b96e205430754f42cd2f344e7))))
(br 144
(br 92
(k 8 15 0x32428c978b73441770e4af13607d0ea16e4295e689aa16ebc8c304b8609866a8cb04292e14326ce71926886a8d133cf706a8c13dcd306a9ce6b812ea19ce7d832cc918f1a1372b985ad4718634299973694d50951aa679de0cf2f424610a5f97a0bd344cf32c33c4a98275850c50cd55ac6485f95321617e176919aa09d1d41362a8612f426cd5325330bd09d324a70858cb09b31c551ce28e2ecd502a9366486a85acd521426c55694990a115f25c5f8369aa26651c9530ce9)
(k 8 16 0x266718af1824c871987186266342618509ee60860ad63e9aa091947264b59aa0c2619d203e9826a9a23721d4694d51c6648308a98999320d74cc35acf98f16b65d475e4305711a2328bc826561099147684bc93628e718d1147284550551a25e4356946a81ce28e6b8ca5487198209b1867384cccb1826b8d097938c324d09a22a82acc1060956718e73547d2f5bd03bcc91ce4e86b4d099274839cfb0bf1793a417ed09ae38d33017eaf9d2196304eb1c69983a45fa66b592f664bd0598b719ea18c90eb0d09cea19792f4d15b405987199e5793234d870d35ac0cb3ac9d0ea1f444833c354a19ce4c8b7214d10112719a218733ceb50c26468547143344d50eb32c33d2f0e704b9aa68a6e5e87196d0738cf50c1552f1965e8d532559))
(br 96
(br 92
(k 7 14 0x30daf13317eb69aa33c6986186793224643c7d85cd0f09b28c7b17e34cab81f5735b4d50cf06d3545195677828e4f4cf13242833c5f9324a8c33ac748348b68fa1b43c84b86797e4483ec21cbf275730cf136508878369b96c42857105d0fa2256d09991228c146438508f62e85f8a11a42fc6d04d07a4cb126a832c4f4cf48c3444f4cf43c344fb154ed)
(br 182
(br 153
(k 7 13 0xc21149b3a46ba465e8e312f10e2fc5cc43b1e09b3ec5f9ee0ab16ec7855a8e0c79562847d684e33542cc4d8bf15335c1125e9d22a64bc25e3e83eabe6a9c6648578ab09b3243c826c9195e1c65589f17e1c664912196324a104bc61b72cc9d13120439923e88968455031e658f62bebf844855325a10509963445fb121961a24bc20ce9192638bf6649d0dc84d8e366448c558a11731c664b423e82dce318e44813664887224bf354ed)
(k 8 13 0x5dcd330e15668869ad61d67db1203766aaeecf9f615676863ad615625e7d9463ada11bb1c664c6b4ed0bc99e30c794e29da2466ab121a36e4316dc9ad3b430c9184e9dac4aeea48b98ccb2e3241d6b981f4879aa2b65ecbd38c31c3552f65cfb065d6b43c1f4274c33ecd10a32f6186878eb61c09197a30ccb65c2f4d719e1d668856cbd38c31c35c9d32579075b323241864bcb5b321a238d791f419933c7d1c6624a106fcb5b72cc9a53a25e4c48aa1061f62ac509962b63ec559a23249d043ca162415b6b47d664d53b547))
(k 7 14 0x678873ac48ce91c65e8a38d11f64cc0ca998a12f6156369ee6a8688878d11f631e9997938c26ce90bd3ac850655f4444be8c319238c0c95e4878fb51c4bd330e333c6887b9ae19e24643c8706528c28cc33acbd0ab21e13328ecb8d0a7a38cef03ed4725e71b4a055b1e54d331465ac6e57b3dcd51f5bd)))
(br 112
(k 8 14 0x16612a6481e4c933c5e822c758ab1f6a39490c33129e8ab861a46998a3ad618e16b5dc7b12e2d67585396b2cc08b3244b92a1923e8a733c214d150cb71610688bac48b589709d3ac66d231865e89e8f22f20bd27ceb0bd5dc598cf44c07b3ec2e67d93e2ad132464284f8c315648c679466585385249517a618d108908930a3453715626e699da18618e768d12d6a3a221962247d831c9531a12a31c99b4218e55d772cc2747686597a31d850c596b2161465592a08b2ac8533d2f)
(k 7 13 0x1ce161196758e32864bcbd0990ea0cb3ac3ecd71c60a350ce70e34bc9b97a3e865cef11139c7192f325bd0e70979c6222c48678d71ce342718fa5e85e8cb8679c66585ea5ebc842855c1465ba86428d09934bce734438c5f868d492246446b42fe38d776e4c4a9268511038c7b21c3247594633d43029cc933d2f3b56d013332cbf3ac698889ae5e84bc518ab96e688c339c19e9783d8d119e88839c9b98e4f45f8c3075344b73b4b9))))))
(br 144
(br 161
(br 115
(k 7 11 0x5b8c905985799e6a85bd7730e1d66797a1875dc679924c8b798b12f64c355870b70caac2163654e932458cd502acd52bd870b734d771870d56545c99e5a8b798b05b8fe396b787d86b1561bf26cd50892dcaf5dc4bcbbb26326678c389d3acd1)
(k 8 17 0xa70b09d634c29ce3304334b50c111638cd118716e32a4c856cc70c75dce90a709b15632abb96b31cc10b925e2944f9531c613eb59963ec3042d4c38b797b51c2ed7718754c6e4bbad6749ee30e334cf1611326887495318d5acd31330c161c4bc6589799b3a44bc992ee1663056b5cc5dc5784bcc12ee66ac27799230e30e156c9a5e54cbb8ad9775ac4bcfb0e90e95dc294719827b85a9a20b561ccf1a63acbd0b30b99820b55ccb738c2b65782b65a96e71857956a395315b1a6b58b1834460860b2a5586096e7184f9a6bb84c8ca96a678458ab0adb0e30e60a8e33c38d770ab2c2342b9ad6778bb86082dd7b51c12e5b8d3176bb96a182b5832c508b92d4cf3dcd5))
(br 151
(k 8 15 0xab61413216e5b41bc638b69365a982187304cd1875dcc90584552da334c12ee5e85a82d42e65dcab51cc161c2e62e6ca848b0a5841925f8b759cc14ccd50caaae61ca38c3aa658ccf38c31c718c28c29862f4cb0a399616a4cc6196b2ccd50334a542c5b825c5ad733545bb0a1665ac529861aa30d771825f80cd6657330e58c4cd8b0d0ae651d6b2cc196528b50cb30c664d0ada6086184db0ebb9927480b5b26748b5b0e264b30a5173664ab871b0e2ae64c5844d96b61ccd304634c3aee648528cc9872cc22cc105aca54cc11626d33304bf1472d6634ab354316c399e7783ecc596633ce7)
(br 171
(k 7 11 0x2d632d4713d0c15accf18f16e19ea3860aee718332b999151c5f8648304bda8e182b896a5dce30b59de999aa19558c4e8d32f226e689ce11a2461deb585b8ef51cc90b596a1475e4bd27c266af9470cc98f4cc5cd6b48cd502e65ba66658ca8c9a666b8d31954f50b0c10c9085b2a6c4b5524bcaee0b6a4626e51c51c9ba46ca8a48d35dcb539ce9)
(br 181
(k 8 14 0xb9986161304cf1850cb5ec0b32ac488cd3bd8735416a6a85ccc314e31c779920a51825a8c932ce90a7196334748539bb2b632ccf16e19e2dc6597a7586982aca71a1254428cd172678294deae20cd5c4615bd3bc14a3bcc5b7aca8bf8ef1bd62d910850b515661cf76841427b8779a6c69aa19b0c599eb287d986684c118b31a1a22f4cf16115f304c332ceb0cb0b18b532cbd04796a618668b198742c58cc32fc2d4c718731a69858d23069b26b8814a42b626e58505ab0ed098d354e94f4584304c30c319618e192608304c92cc509de052b323043324f916918b31ee2e63bc30c77b32c297e6a81ac6594a6882e630cbf2dc194a98608a130c5ccb732ceb10b0cb2e65b87b8ef354354c708b0f718e5a9862e613a6685844e99a5e8c70458d661448d7308b2ccd502d4a5614354cd916618c12fc30c30c639de1ee30c0ee619de33263ae63263356104589d172918c1091ae6528c32fcc93a533)
(br 176
(k 7 12 0x58c33460afa1d163463c60ac65bd9505bb4a5f4c88e8b1a64c3accd57c30419239c61b263adab0d51922e66199609b354738739d60c11d661839c718ef1d6ca956b9b0ea380cd2dccf3ad530334c33a4758b996f065ae6618649de17a19332a6098674a461852dcd999535464c3bc2466a8c3192c999616f30ceb0e31d655a8e2de1875bc3255f3a50b0bf195304758e354d33)
(br 116
(k 8 16 0x1472162be42d8719517b4dc4dd6329219b6546557b51c51c2dd5f14939d872d4196858b728e24673af21852dc3254708d0d766c176cc9aa91857c57c812fccb98505fabeb9857b1e85a6629239c85853b1abb8324990bc8499ce2dc64ada2a6ca8afafa5a83255310b5dca706597d5ccbb816ab68a51733355f15b54c9b30c2e6668a511a25c7b8654c93041e44e9321c63361ab655730e35ec9b0c9186658deab65a86597b2ee53837a618b9b2a4d8eb61d471531ce32a68463d992e244a6e14e1475c45e8d097142c42ca3b2a5a8668b7ae22f65bd470b1b46af9869e85a8d0a8e24c2dc6b82dccb2f45cc6a98e9185cc5a96e2de57cd742c26c6084d9422de30aaf8c72d457c67c9b25cc30ef16f17b19677a8e54c31d8f09b57cc94cd93)
(k 6 10 0xef51cab21616651ce7031e9eac673873a9230e39d470615a351c60824c5bb46af9773dcb505e9ce1cea3873a6e28e719a22e6332196c2abe2e61965ecc2a8e7782ad7338d33)))))))
(br 102
(br 198
(br 116
(k 8 14 0x6485e96a16a9b8c30419ee29cbc82454930c1222c6858af06592223c579865a8830cb14e30ca10578c36c4c964ca513713363c3d89313e2dc42d2f1491594f499abe18b4f4cb9735ac50c42d7309157c22c192248912d56b0b529261897897ae62e6c78bf9872e663d6b0b5122afa66d08a48a497b30ca196b5dcb305a8b597e8584593e21627ab58b52f42668596e1892fe9b85086255f2941425e916584b597e619d614a189354b18bd2d422c1164e97a1666a9630509aa69ad60b5655491493121de2fe52468d6b2fc8b1672926985395f2922925fac6618648354d32c65a8c48c4b2a112d88a4afe61a6e0c23244886b57f2f635a625730bf1163aeb9ad6d58274274bf5adbd4cd23)
(k 8 15 0x9e8758e11c6ab8998eb0d35cc14a045902678e1214e31ee17e77a5e26642c618429c265b6219e1733ac7185299234c3846990ad8a8611e14a5381425594e4cc214214810cf1125e96a718f71de0eb30c68414a13a91a6658ccc8d35ace132c3ac166979c25b8718bd19e2ee33c878b9a467096355c156718eb13330e14eb58d30a5344266b594270a86c4842ce302f4b538c6554333c12a548699661520a9254b3324e1033cbf4bcef0c31672e6048a66133654a91944299670a4602665f84496a4585f93a5485cc8b16a61c619225b84e8419c230ccb3ad6103e966244878d312314327ab594217e3244ecb5b322c257811650ad62d6489a62ee33d873bc5a86585789796615e919de9982acb309303092667815e30942528c91225a82bd875dce30b718924c61861ad61af2d42545f9922842ac0771649b86564cb5244a50ccad6286126448a12d4cf3dcd5))
(k 8 17 0x66c9d875a860cf3852f13b2160e33245fa5e0c94bc859d225e27651cb2864a5eab98217350c77834c5fa767485f9d61822ad475ac8b1870b706497b51c5b8f642c5bc9f64c32460870a4624666d470bf1c64f4bc88533c3a50b55c42c3249183253b0eb4dd0b3a41d264a8ebf87b8cf0858ab64c28cab99e312b19c618b324ef4bc33c33c4f871aca648325874bd43077b2e19e5f97f0cf59c4bd8b0d0b2ea3864869b2e33d435aca710b04dd892dc2ad2f12f50ce1157304d115b1ae2fc778448878ab5cd470ab50cd5055859a763bcc10a3afe2cc5ac2bd7b3bc5acf7354166708ef4bc28e5ec9b9125cc4bc9b07f09b5eca50af0a50ca3549106f28c4d8154b331c4dceb28464cd30bd852b129189d97b1162f6c496b3acbf3a4c3))
(k 1 0 0x0))))))))
(br 180
(br 161
(br 115
(br 125
(k 8 13 0x654b19da0af2d4bd065c7196d15abf9da2ee0e36cccdafe51cbd1b3131172be85695b3b4a3b5eba826ca918e2bc2b4579fa1721752c63d93f26c0f60facaaea5696a16f0da0c24f95a1361d428cad3f5651732421956645e94613f25eba96a1362ea5a95a4a99209fb2a091654af09715e1b56d2d46645a8548b51922dd6d08516e0892dcb50b528cbd5d4b29a232a48465cb9ab224215e5a96e5845642bc5cd7f2de5b90a1522444f96f2b42e64b96109092e3264d9615d4c38b0a7e9798a09f972518c71762b46283ddaf0baafeb683dade0f65b4790c961cb18519af1892eeb6a7e1ee2daa3897855a7eac97a5a85c8bd05aa8e5584fcb526c28c9f0acb26638638b518a2e4970e32ecfd02d53f56412e5cd590ca96aa386d3dc5fd63244d5)
(br 118
(k 8 15 0x5696d21413f31a5b4910bb2e5590b909b1e57535426cc5066d752b45e8b94f4314314b70b697a31428ca10c917a4aaea0cf5d468809b1e450ab2ba98a42813618a13650b363d98b2bc1ec3e8912ac38cbb3552118d07b324638d30518d15b42bc23c2ace333c5b49794731c6990a1cd1ec3456d1a6ca85197218e15a678ce9a61deab8679724aaea11315aca858c7b32a9785c856b2a25eb6aea629521a62b2c68c695e4fc34c5783544db1a25e56ac64fdb517d12f58c9fb4a15e2e45682bcad0a1214cf08f34c2e426c58cb9316da9aa9e85782bcd526c1aa4dae61aa272579c6242c4ada0c5244b6821ccf58c15a0c71e43263c9aa1aa648a126c7b19e2722b4892bc226d78ad09b6fcb79a616d5653f65411e5cc1ec579c6b68cb84da7a2b471b7a32211eb685699e4fd952b212f26c2f66a8d32841e4c515734a21c2ac5d89b58c1ecc92e438c4bc9b04bc9b76d735b5b55d4b5)
(br 104
(k 8 14 0xaf31a28e1725b85eab2ba8c513f1755fc175215bf2bc2bcac98ab682bcd52443559501d4b921415e4d9aa1662bcc51bf2ac2cc578c565414625c2acaf5ecb74842b46284445baca42824c8512f1d4628b7075325750750ba8899366495a2dc46b2a548558c48d18f730ea3ada1475b5a51932fe61cc6ab20bd5653d0b71571b33425e9591f45c8c399b2fe0e333c66d2f14735e5797f6fd6d5d43ac324ba8978c91ee2b29f9aa27e5b87b91e1aa12e3a88f0b7204af5b458d5708f16e6985b8579aa0893552f0f72b491654b5)
(k 8 15 0x2f49e85658d0b96b5d516107e97f58db55f419151cd50af564be8c936ab68684b69593545b4c50b6b5e648b69310890e333d590b31c66497a2b269aea08713f1f42cc8915b2bc4a8f63226bc2bc69ade1469f9360cf27e34d751362bcad0488ee122568488751423243f43f52f12f23c5d4b72de3c8aca7e4d85b85ba5eb098a2b614221c1ee449362b8ad889136c584f93f3240e35845689b62c7906119b0cda7e4d9120ab94733c890f8912b683d96d4fc7d03dc7d4fcc90deb360c90e351c7d5b4795d4684c58aca7e4885689102c8ad1ec26c6b1e407b0d64887926c7d11e0b27181471e4484ac8b24d8f633c4b9422da2de5b57b1472daad966579aaca8478b6ade6546559717d2b45b45f5a532ab08c50c385d9971d6bb856b7e17d23d9b33c3ad7f5d42ea5e85c8ba9666a8d34f427c9b0448ad2c2598d797732a314285591372dc9b4fda3))))
(br 125
(k 8 15 0x13f1752bc4f9da3ac7787787e95e70838caf0e35fc27ce12de5b87784f96e12a44c5fcf7304d50b086096e142779aa0cb29c6a8c70d318231c304cb048b7e304d527c18234a69b3e1a629d752fe5b9da09f2ec19234c9f16529ca9043aca324b73856b0ba8c91892ee5b8ef0bfaea624bb98e14e2ac648ba96e60830464996192ba93e7681ecf71870bf96d2d4f710a13e5fd7503d8933dcca93d09f2fe2e575304b70d7aea638518c1043aea639de16e5fce3354354ca854aea70a8e0548c12dc34a2bcba90a182bb98d32ced05b98214e2b46089506094e2ee4d96a34a1122a498aea16a254c12dc2ea5baca0b29825394a649c60711920a3ae64d96e32a5d8c085bb2ab082ddbb0bb8f751da50d296eb08a398723c2dcc938cc10b713632c5645648b09b2b20c9305611612da26d752dc16eb09967b826c5dcca982294b70b71fc61c8f38cb53542a416f14eb29612a4c93852f)
(br 155
(k 6 12 0xa718e768eb1de13e3bc12224cba8559c253824431a6aab2136ba9da4f8f71de698539d6a982aca7066aa668856d952ea62c639da3acb7)
(br 100
(br 118
(k 8 12 0x21c51da50e3136be96a19628cc508989b17759cc10608f24844a96e06099ecd860aa65199d65422431a678c113631ca3026c892d41362a92a1c63c8449825b89085dc772d44d996ba816ece92a19e1c65b81ec9792a13f07b4bce32dce103e89b1ed6d182ba8c52a415344c2bd676545c98d24209f65470aea19e16b4fd951772d654cc087186289533c66cb59a6ca8f65482ce3c8872eaca9825686986993f2dc2ee7189b30421cef05d49b2d41e4449826385dcb50564b51ecb6a8e07926cc12bcd5)
(k 8 14 0x4386897628c4f89795e04b9965a8cd1825b865ad619a1725a9a60ad59444456b3231c699331110b75d4529650ab2d633cad29c15a25e998bead634575052ade2ee54d3f022ca72545299e19619e568a727d9506796b29c32d7312f34414614e69ad613e29c6899e56aca548ca94725e594ba8654cf18e18eba82b59914e32c5ccbb0a731d655acfd3842423041eccd65405592a2b4a76557516302b4cd654a9aea304b50ab0a99565a8a9916c382ad773162eac38d117504a8cd2ad771952da56426d532dc32ca999e5aa7e2421a2bbafe3366645b46a98219aba86d4ab15362c28c2d4ba94e33d9b61c2ea9084d96a16a529a2979c61fa2ea254c10a9987304e3060956568ba8a9b2ab086697506999a6a85588b3042a4594cd19629c28eba98e19a29c8b15619a654d32b45d46a8cd2ca31a19e8f8caa8e45ae632a355615ac3345d56b1aa1735ec31d6b0c132d474ccef))
(k 8 15 0x15a2b2718708e329c29c2d4559c6c384285a982254654ad04398224256aea2e62b4c5057913654b685aab26a9da1960cf15e5a9c63bc0ad2dd953845d49085d4336ba9aa558cb56433c2acaf39627e33c57b3623e65ac67682ace10ab3b4d15dc2b65b85d55b27c694ba8ca98d5653f054aea0b296eba91e10e0baa7e5399a4f9c23023becd8654ba96a2145390e0ad5d4e10479da22c669aa332b299e0ed354b2ade19e04591e679611265a8b73dc2546a8ab1752b2768bd0b299e5c8b996115a0892c24f9aa669deb5811e439c21bb3341a233ccd38477ad619e37616521c21d75334e129c02e58d5acd53dcb508f96a59cba847d5926ced016acaa3e6342ea67c2d4ba9824f936768769c61ee38ccf48553)))))
(br 163
(br 115
(br 90
(br 173
(k 8 13 0x13d0c2afe5842dd3d6f444d6d1bf5645641364e5136bd952bc28c58d1327a2c6ac8306ab9aa226565110d55fc44c9eac2de916088b76c29610dfb0ac985848f19e2bcc9b2a17abfb0e2b2306518ac8b686ab062f4a34e43064d8519594e4b713d62428ccaac230a1c6d2afe9f85c9310b91c764c1724ab5e3d8254c919516122264b0606b0b928c7b35435427879111255af1f4564bd05e94611e28cd50a33f44fc3c8cfa265bada22232ac18f89fa306654d511111e3f41e4d56bc28c284fd1aab686893d1aa254bd66c0e32e272d9f6546559b55d75)
(br 125
(k 7 14 0x2c617a31c5ccc901ec9f6ec11e2f43d936518dd9732dc2dcddb0a4f4d55d418338cb998535431c226639aabaafe27a2ea22cbfa262ea22ca305b4d518eba8c51e45b4caa7e376b1a7217f0ca9aa2f4a30c52ea5bae616d19f5d47d047b76cab0611eb1ac213f18f61c63c3553f1ee2dac3861b2a2ea5e93617a192ba8c318adc85d4d2ada32a62ac2b98458618c56e43245e8c30b33546293632a1361663e9aab0b060bd5cc2cd6d5ed2f)
(k 8 12 0x16e28c0f22548b1464f59b0a358431e23c57b2e4d83541eeb6af6bf8eb2cc17555c355bb2fe4584db261365b83b97f0ca9874bcbfaf63acb35cc2e6ba8c38f75fc5ccaf07d12227a2c2bf81f5955cc2456d15e6a9560f723c9f8af0ba8af5b4afaf62f6b993607b0d52ac63a5e1ae0f75fc1eeb6aea6a8c723c5d45d48b1566787babe1af22c4bd730d52ac2da44afe57b3671834466cd50b69aabb8888d531c2446956d584ab0c50af3542bc1ecd51312f2888354ed0d56545d57930e97b3655c9b0ed0c522c445873ad13)))
(br 106
(k 8 12 0x1361f426cb916d16d2e45b575242368518b316d56c5fc7191306b56c4d95e4284d97b0a356c44cab244226b69611b55fc35c719970a361422d7f055ada89b361854f4325871851bd6942bd9560c2bc60da52455b0b695e15e7195b2febdaba15e2e431c66caf12118a18ebab2a2ea5cae62b22e4caab60b91363cada27e2dc26c25e4dada5dcaf0af2da56cc7244ed05c8c796e7e8b9a5e1832da598508ba96e5c85fc950893245e85b9727e94617303e9fade8284fd6542856d5d4b198e18e18e16e7ba7218f2dd2f244fb)
(br 98
(k 7 11 0x56c2a44d87690a3ed2f0b31f656c22c654af44c2cc4d8fb4bc26c768c31a247a720899a225e26cc32a4214688b69525787685498648a2218535c336458d75cc5ccacab617322c22c61ab64d8c289b25e16d32a9784bab2b99f67e82a415756ca944c7eb2a226574911390af0d131d2f1faba95a0b71fa25d950b74847d85ccfb4bd61)
(k 8 13 0x31c3ec3eca30c30fb0fb22cc92b432a5b4c90bf946639da16e30655cad344a90ed1a290835cc30c308f25e5e89f92f324fb3f40f72a4889a2054a5e689da1a225e5497a07698e548c1939344ad6143b42a461c9f9462b425e48897ab2578ac85b55b2bcb73444bcb189795e3ecb91c20ad25e7684bd63344c70638718b698e5486397a768126b687d96e548205391bf5b4ab8b72e45fc4589b1d616d6955b1f65e9a2ba90a17318e7e8384c31a319e31c2e6639da22238435cb730d952a433c1fa2a4c33846395a25e05b98e35a61aea7e97204c4c714625c0c72b55b0c75ccc30c75e4b0aea7e97a1520baa222ae569525859532495))))
(br 125
(br 106
(br 96
(k 8 15 0x9e85185d57309b5b4b30b34f41365cd2f2ea14a9e9567788985192f5b4c28b68518953bd7517521eb98b1a7a618bf8c92b62662fe62ae61bb192b6aea4f4b70a327a5d4d706b4c2b065fcb9a5e57c4a8ce860cb7146b689eb465fc16e4a8a356c8f17f25c31e9e9a335ce30912661334bc1f448863cb74bc5191e27a6b89e92e71ac22c625e016e99936c184daf6f2b763762846ec63d632f64daeab697f13332ab9871861ad62d65b8614689735b57f68c175284c31c617f5b4b75dc0dd9567193624c4b87194627c2f44f89997326cb716d30a65460cb1baa69491584f7)
(k 8 16 0x1bb5858718e31e69463afe16d13f63de505b9c6225a316d19960da50b6b0656c870b726cb08c90c531c2dc448bd0ef0a3112638e12845caea27a4bc17a2e55b2da63cb9aea4b9fa0719662dc628ba98e3c831d5915a4481de3d98328ca10da8b9b2a519852942b4b99832e40e35d4a318a0b738c6394a1a25cada0874fcc7865b4a58c9106957556cc78c793f5cc31d7b30e2dab192e1852442e45bae65fc2442fe4896e1365cada16d34a65491584f74e412209b5d4790a30a507b5d47938c26c8b2dc2b2192b6aea6384d85cc7b28cd70c197b2c66457534616e68d731cd0e35b57f133079112ca85e9a5173306b6844b2a3e82f48925c57c99922b085d4caac212e2dd6d16127d773dcb5))
(k 8 14 0xbd0bd0bd14a608c55f43a986173196b596116128c7e9922dcd7027ca90873f5752c20518b510e5dd752c2659860baa7a28cbd14a6085e96e758608b685b8c11312d430426cb55b452b0616a5d5734bce300a51734cd2f2dc4bca7304304ba98e7182c663a72272272ba96e097a7a5282dd2f5b4ca8214c715630d75304d109fa7227e5a85aac616a0f26397705096a42aea0a711e25c5f4614b5862ae64293e978a305098f214639634f45dc2ac855d4c132ced030cd192e05089530c6f28cfd0ba9862f45ba5e1fabb830d7558432c851951b90b7585750b09775d427c8514a6586dc8509e8656e460cb9ac219642aea254528659756552f2a4e1))
(br 135
(br 119
(k 7 13 0x5b57514a60860992179173052af64d9fa584c30c32ea584ab8304c35acc93347082940b997aba8ca668194cd314c304cc194c35d4cd384484c932c55cd18c181eccd5ec2acaf0eab0645b7618e18645ae62e62e66199618631d6b0ad1262ea5acae98728c4f8459962cc07b3b4c72bd5b1e51a168c2bcde98e186baa7a18632c5ad330659864ccaf584d5)
(br 118
(k 7 12 0x10e608b59860c2982b599e898678ba96d1bd32ac29822da2ea30d734e51f09c98e0ad4e45b4c2913304cf56c28c28c61a266a8ba85584a8a533c2f45798e9c86789b18e9789e92f056c875b57506255b294bc97315725eb6b4a6142da56ca5654c1021ca33045585b48b2e65dc5b4ab19356caf354e3)
(k 8 14 0x5d57932a6083056103352f2b422c2549b30465aea6481755b48533cd10a309522cc297b0ab9a2ad8cb2f414e428950ad12a648d10c12f4ab0cb0b9a66654c909c855a5e32a5499e6894a15621c2ac59aba33434656ca31612acc10af982156ba92e17519ab69614cc10a2f6999775b44cd7308756c5b4bb95b57434455933196b095e6a830a638e33f45ad7307e98e2bc3f4e356c6544882f4a35d4cb0b5a622d6b0856855ac28f86388f986b9829d310ab5e4b09c61aa2bc5b8e356c6546a830d311312e65eaea173344a532ccd06385e48b32c6644bd6334461b0a0a72b638c951960c732cad94aca952708385132b60c30c316e62aea9c861452ad61861216156b2c2de85ac7090a31429ccd1a219a284c35d4cb08f84f996618b71750a70832944ab2a1c6c38b98c2a3e2ea54d5b0955856b0bd0ba94e428955e4cf304eb)))
(br 145
(br 119
(k 8 15 0x314d2861b2a2da2fa116c99823265d4c519214e5e8ba9a51612e6ca8ca94a1865e830ca5324cd3f415238433ced17a09530c768cbaf260aea18a35d832b2888644908cd3141946686557319299842af21825dced5d45646693d294cb0668c9aeaca8cb07e860aea519890bd946d38cb04d98632e1424cc1ec648ca98661c9b6ed753356d175614068d7b2256d3357f0c32fe5d53d065b2633561030d993f448466b122ba19aca98261c30e45ac209509b18e5083e982ca9871daba97f56cd5)
(k 8 14 0x2e655966708444cf17518615f23cc735423c66430ccd2ae67861867c8f354c73855b030ccaac214e5299a4f42e6909da13d384b0b0a2425a8ad83355b30c5dd7f026cb55b433c66caf0b531d5b0b52dabf9da27e63cbfae6ba85d52127a19a4f4e10ed0ed5d5730cd15e3b57f354cb0ba9526b81ec5fcc12f4584b7063c63d9b65c33cbfb76b68baa7a27e5fd6132c16a9f8c10c116e678b793f09f97a3b49f05293e31cc118f18f27c6553f5d416a30d7533ccb5cceb))
(br 100
(br 113
(k 8 14 0xcf0c3ada9797f111066865adab096a065ac216d5e4c12d52f6941829780f69999a1c4658bc957055af29785ccc39774bcbfa6619b22da50bca5e3dcd397f2d4c15b4a50bb99a27e5b8568cf55c5ec45822db71536855b1566087793f32d95077b2a2ba66856cb30a5133334ab15d2dc58457cb72ae2f6bf96ab69aa2a63041f466aee09b2d4d50ab1331ec2da608bc99a2d52f0b535416a16a3bd335b4bfb7a4859b0d11aa5fd7b0ca9531aa5a8d156c5b45a8a303e96ab089703eac2608870ef25e4d84389796a16a4baee16a90807926cb72d4d532c2da9785a97732c2dcd53b575)
(k 8 15 0x1611615ac1ec16b5cd1122cd70c32cc16ab984bac22e66b99619e2dc2b4c108999e26d7509b31c15f15e4dab66a8ac86ab2a11f2b44bc9b2d44c4c10ad93609b5ccad96a136b68c1197182bbaea659da25e242584af1331735ac4845cc4d84d986669fa179266b6a5e1ee88826cb995b334ad16b18625e20c8b1732bccb294131694c106187b08b584ad89b30595055ccd654ad2542da30ead9973042244d9fa19a568548c10c312f26c6399ab9866ac21da18a5483e98265aea0b0aea5645d43798ead81faba8b095e36a584c16557304bcc10f24d82fe3e9825589791618257ada08917322c4cc9b5b431d6b2c232a574578cc8af173336ba84db0e61ab6669aa7787e8c50cd69412ab58568b73347e85685496e1ae7e9160c34447e9561772a4cb65418eb988b08b2b4b084a956173444584b72b616b33c584c32b4cd0d73f40cab08619773f4cb5d4e1))
(k 7 12 0x113354b08618d55fc13ead8c31132dc1828996119634a5e55b33ceb05d59b3344689e96d19ac482dda32ba5d456d911596140f768d9b18756d6d0cdadabf961354e31790b90ba9aaacab65fc8f8564cf16e71858ca51852fe56d590ac986ba99618635444ce35b4ed))))))
(br 159
(br 176
(br 202
(k 8 16 0x1766b835ca356c5f83025f98a7592f0a325e708b985f98b354f719125e3447b8196ba9aa1736ec4bc5f8d762c324979f60bb35cb717556ce71d65a8e10cf1de095354f7305d50549c22d485832cef0a71222a42a4d33857725eb38608146979ce1ce56cb72d463425ec592612f3aa448951912441f44a982d08608790b9b1e5a8d12b65b9aa12a34ce10c592a07b196bb87baa65a825434d7554c3dc4a8bf5dcc10f8aa61532d56d28cc938c1c6648e11560ef324708b39564a87598a1922bc59d8b0ab5acd50e306b992244d51d65a85f82ace132c6b8ef0ef59d230d51de59c658354cf21632ce30b315a29c2a448996254e134ccd)
(br 106
(k 7 14 0x1a6668f717e19a7786b863cba84d98962ce724619617e334e35dc5b465abe5ada32d41856f46456d1bd1c6ba86499a5ab0e1ce2e6c7868d8948c35c718c5b12d98c7b4217e16a694cd1bb3dd770c78ef1c23167b9856ec2fd9f54c3dc70ad6ae85a8f70ad8b71ee5a8978f7175324e3182b68ad8e31ee488e13442d42d45189138c1d42fce32cebb85b58f0c798224cd98bb8c13258b4bc16a73b120b51826498f366af82d5d511659d2319d5acfb)
(k 8 12 0x1670b719263d6d05b4cf08d39cb512f3141ad2d56d12a648e10a70fa1ee1ce978c0a7a5acb518a5e8678c91c231a2d65a9792f4635ad335a51b32b625e56cb716362416ac4a4616a1815e4bd0eb1ce628719a238553073a5e0b51a2739eec787b92f5ad8503ec689c2c78cd070ab6fa8ad8b98ada160b563ce76e42c6c78c79ced097a1c205eb16dc82f5bd1c2d39a15e4384366de85a8c91c20fa2d4cd6e4bd0bd19ad0b0ea985687d9c21a23ecc91821ce5a8cd1a31a161c61d6d0e33ec1f6549c230e6697abb85b43f4bd3ec6084bcfb12a1f653857cc79f67e9c22ee3466856d2d42d438d8f17929ccd6b575)))
(br 173
(br 115
(k 8 15 0x2d43444f4b52dc16a16aac9a216e6b946314564244ed16a056b5e4382e53d19f1deaca72d3860cba8f2254b707d0f660c5e830a48ab21a75656d17a15e564655a11dac1a72519aa0a306296e19235c6898928cb52ca1953555d30ac1834e4d96a16e6885ab0aac83363d86a9465a8519a232a6484a98a0952d46896e1952d4628ed2a57544416e5a82bc5b9aa2f46290a1662543553d1a725c25d5968c2b25a8bd1922b26293605ab2a5942d583324678b918315916d142ca84db065a8cd9f66a87d97a519fa1f60a30ed60cd56e57f)
(k 8 13 0x1ae3ac76818a3b4cf09b35c32cd38b71a52ea9c8668ed624e357cb5033ceb0cb3b4b50eb5aca10379824442ca8888890a222568345115d4e10cd0cd5ac0a122d6b3bc5a9aa21633ce30334d12ba06899666ad67083c85e92a5a96e2be0b7196afaea34a444dd8c2b4e16ec485baeac195306aa7a30aac8ca8e15d56b3b4d30d50658304cb1a52ea564d35aced1c24f9f61521c2888889820ed30416e7196a6a81dabab065957f06baea33419e6086099a77ad62ca16b2ca22ccf3bc5ccd189b35c1bcb73f4c9))
(br 169
(br 185
(k 8 17 0x1750689ce1a21926a97e35c718bc99ec58c19373ac4dc6e4ca9af36663c768baa221da9c83dd5d0bf3b59d18f35ec4b1617e17ece9890b517eba93717926c719d65b8192ba9a23623dd5d05fa721a66bd755e42fced32c22c1aad08cab1e294654ed4e46558908b0d55746885f9da306708ae99a88862d790b50b5324688634b51966a8e16545b4ed5d5bb0e116e1de1722ea6559f2fcc899e47c2f43545b9a67b832ceb0cf3bc32c34c31add97e6a9ee66ad60d126c1da719760d10cd9362ecb539c5e4e3038ca5634ed2fc3342f4768d56345d5ad33a5b4345653252f)
(k 8 13 0x18532e05ab7671a5e31a17e1a688b0a6758b0ed32ac48c58bf1791da9799632a5740bd2fc8b614634c29952d4fd0758669de5fad63762ea7683b42dc669fa0d532add86499697b5e718dc9950779926585f9da1b51b55e5a7175654fd0fd1dace8aeb1217e0649c6df9a22eabc8688db9a12fc76b2a97b1615d16a7e87eb3a6246ab2eb683847699615a2fd6b47c35c69cddaba2d42f2738e597630ac587b8e11dadda221a232a66b1216a3b4574fd33a6a8ae8cb8634ed62db533a1aa376768688ed2dd950d51de31e60ce71a73ac39cb7615390b51da1d6bc83359116e68875b0a3721d6384a716a1c239cc78c934434e5f9da34e1da5bb2ac58708685916542fcce9853b5bb5d537))
(br 172
(k 8 13 0x59c69da330a30a2ba0cd6643156d68cd55fc196b39850af2fe3bd9b44416d61c1b92d56d5fda35d40e35b4b530a30a69c1c6ba96a7e8614d50c69853541ce5ab6a0739aa5aaead185a9dabf85a85aa6e070a6e3bdbb644cb839cb52ba3b57f0ae85f8ef6d5bb085b76c2ace8881a62ba5fa166a8f70bf3ac1765b9da1950314b56d5bb4dc2d4d70d18bd1dabf9c673a72c182cabf97e1f617e7eb0a0698fb675bb0fb6142f427c5f9aa37e2f4669ded185f8d55fd3d18547d6b0769950cb61539098996ba833ced1c239d111674bc65476869b463347d96b1a332226ecb8d1afe36a4bd67097aceca96a6a8718c28e36542d4e73f563)
(br 174
(k 8 14 0x2da19ab98af31668c3063a8ce98159c304f70e31ee62ccd5dc27ad185fada5fc6546aace16e62431aafb4e2be59d9b0538b53357718519a3558f1676558b06556719d3357731eb981c65fcab3342da5f9aa32a32a6a8b939c38c6b8cd384594c960cfd06845b85c87196e76abec58354bf0d29aa7baee0b719e39cf763c2ce7697366c1eebbb2a16a3046b8738b71da688768b99ce62859dbd18f18b38c1765f9dab683b45badaca9aac1a720d317e6085f96a306668768dd8da97762c2fd8335460ccd98961460c6ed8b0508b562d77216caace3061d61675dd8b2dc63c3357732c19539c16ec59aac1832d6719a1965faee1c21c266acadd8bbafeb9a22306334334c1b1617ec28b28d516e336594778679c2668778c68c5595835cc182b981922ac699aab999a1aa5a86ab0a7b8316678ed1c268d8505c91a3b470b4a2feb28302d0b4617e2cc6bb166a860c3bcd33558d4f56b)
(k 7 14 0x85b4671838cb527213934e5ab46272c383545c97e768d282dc6697e2cceb0f7354634e118d1aa6bad6c582d6c598f3541ae2c6719aa2f4a50fd384fb069ce36bc2fc65b460cf97ed387ba7217e6447bb120fb0b532ced0bf1aa7382fdb51b52d43b4d5312719854bd8b05bb46312c5b06b683dc3b4bf69c1eec59834e460cb1aea1a23ac2fced3065ba6e19e1856244e4cb0c69dace92f62c32cfb0659c6858c48c2b16c187b8e166d67))))))
(br 158
(br 106
(br 175
(k 8 14 0xd10d33ec5fd87068afe34649863cfb16a5b8d19875649115904999ed18913342bc598cd34263c5baba05fc4f2ae5a9a33440e2609633ec3047e8b53063358729434c31c4b92215734cc3867ac65a8346608b198e614ce90a26e2d65fd850b89576d4d0ac65a94a5d41166086796a0b197e609365c9da1a664461d7f0b1afe2febd92f19b55cb513956c614fd0af16368c6986998b574c385a9da5c9ce3462fe16a5cb422ba2458f0d18b95ec2e58b2dc196698bf85ab1648ad61a358cb59371a32ba5ad8f3343444bcb51f617f2d56b1a31865accd2942d416abfad62d666ab27b861c68cd330c7d81966999a31d6b04895e31c5acd3574e1)
(br 171
(k 6 11 0x718ef1a621660d5d0c196a15b1365a9a666468d6339c336739da1ce09316e7396a0da96ec198f1995955d06589b63c14a305b560ced62c3041a32dcc49ce5a82e5893b57502dd8b0e15d4d30cd3bd6b)
(k 8 14 0x2c64bcb399d0ccae659cbd96313968db50c1b2e346b18df8df96ab3bca2c63dc2d4489a216a635870d33b45cc3b57f17361c5fd6f0b5272d18b1b06e687687d87d96a7bad63461faf28cd1632720f72c6bfbca4bcb50fb1a6b58bd9732ceeab422b82e65ed852d477825cd12cedf87798616719b5ccc1a727695e33a3062e659d8f4e459d8906395e62d7f0d319f37e3bda10699c2342c6b1631e31a699eeb5aba21663c60caf316b08688b50aea463342d691aea2ea574d33842dc919f60ac9a63ecc30609a116669869aeab58bf87db6e3ca5ada1069986ba8af48cef05797f60c919890c59a6b58699893061893045a972ba9da2c660cb09890bd1a660c15969dbf15966cc195e3aa2d5a14e430615e214b92d470aea30e2e42bcb50b95d4fd39d5b)))
(br 178
(k 7 12 0x17a7d8c302145f8ae98e609753ac19a5e830d5b19e609de18e70ad61c639d2f0e30cf57433431d5d3842a4e708594a38c5b95d30415b15a378c73846787597eb5aae0c733c2fc2d66794e574cd1ce19a618c38ef186186739721f61861f65aca919a378c7384fd)
(br 186
(k 7 14 0x1c2d0839d8942c30d233361c205cb427e9ce0619c22e4668b51d4b760c3856b06199618660afa1821a66187096e48c738fb0d35ac5acb52f42dc2a4cb060cad9427e8ad30c1f66597a16e1c232cc33343ac709a22261c22f5a306999aadad60d139c2f4c32d61fa70972af867cb198e0b70d139c69b066243bd6b16ade860cb51523055f1c27685acbd1ce1a25f4e10bd19e1722f4e72d65a82a46242ed8f14234c856f42fc4b98218e5a8e13b557)
(br 194
(k 7 13 0x7e863ce71faae8c787b9871a6db8c3863ced05ab36678e131ac5abab582bd731fa2e65aa5e25e4e46255d59c18617a73a723f5630c10c134c34c16a344e75642dc61b065ad390c31c27eab60c330461cb18d33b47b8e1061ca52d47d8305a5063982b19da172738e14bc16a608e13f55f)
(br 210
(k 8 14 0x57c57ceb3047384f8e31a61a6c097a302157272c09a62e4ed0b90cf1964bc2e4c13b45e8d718f07e99aaf9c62be39cc358c30610a768738ed63d570ed5acb09ad6f42beb09ee060b1242cd11c212f31e60862497b7ac1860ac67696b0fb0c1344304c303450b68ce305edbf3043052f0c11991c632d8b624ed1ee3855f1891fa19e48c3b55f0e342c619820fd48c35cfb5ac6dc625bd2bc30d6307d9faccab65282b6172b1a727683bcb08a51d6618d195d2d6294cf3044bc0d356d814e44296116b304bd0bd2ba30c2dcf733419ab196138495)
(k 8 16 0x22cd11632fc3b4bea5e18b2dd832160d13343ac718b18429a355ced3043ac7183048530e58ced4e435c619faaf8b1831d631d635c708f757d6b03b4489a29c858ced1c61d66690aac8c181833b4679a358c69a72ac8c384698256421cd31ee25eb1ad607391e33d393122b45b8cb068ce319e4bca530419a718e73f4624244c12f418275ad61960cb1a69cab22c65c9daaf87187199e1a27386997a14a3acc11630cb1a6c58c10d31373058915957ced55cb5))))))
(br 156
(br 169
(br 186
(k 7 13 0x3ac738c32d65e89996b3542f27598a17e59c6bd5b3b40d1214b097a17a5486895a1a2768879821421c6878689ce6a8fa12a0c33acc51ce34263c5cd6b3541d46a9a20d339c7196a39a67467573068aeec88d798d5e4ad9daca8758d11ae2d66a85f9ee16a4dc0d54dc65aee5f86a8b5634ed0ef34c16e3145eaf22e6769ce5c8cf8da8bd32ab985e85e9a21dab9b3a0ef34c734bf31436ab996a2b6c28ca86a84d9a67686d57334461d854dd59)
(k 8 14 0x3dcd50d08b9355bd19d5645cc315bd2b2da9e50c09da1376f4a5071ace26e244f718b2ce69902ae62d6b09aa14a14a768b561d8d0a50e30bf1673bc16e71ac2de9820b70bf294e30c79de6ab0e2b2b18314ef0c31c65f9a618a3045e8e31a619e5a9ae1821a29b8b99371ad5e4bf3ac29462c4dd33354699ee0689aae68214d12f42f261c8b0d3344c50d30b91d45e98635e34cb196a73b0a1c60bf1a62945a982678688ef30c16133c1a22fccf304619d634cc50c5a6e1373047b8619a6778998bf1a6719aa16e24214230654b7a1fab184b9a662834cc52b41a66295b16a6a9ce2f6674c19910c139a61d730c118abc8dd8bf0c15cd8b09b9aa3042d4951731a632c4dcc12fd771bd30ec68c38c115934d5b3b595))
(br 171
(k 8 14 0xcf12f15b5acc19da87838c76a5e33cb597e0bc9616558339c2165b85cceb16a678b59aa16a2dc574d50d516eca9c625e38cc18beace2d49b833e6955f25ec58242af92f5b4b3b361a54bd7319560c6956b2fced304354678be8ac96a1aa5655d08f33656cd139c33c16a6a8ad18f344e76540cf2d42d55f3545e9c63022e6ac81ecc50c536a5aada2da644deb4a18a2d613ec5a4219e5f8b996b565953b4d317d06455f5b457c38c2fccf5f5b534a768be8c497d36a5a9ce0bf33c2fcc79ce19e2fce365563)
(br 172
(br 106
(k 8 15 0xc3b72684e08b1b6a36ab58cabaa1a361434d6b73468c724c1b72654d08b58d3306daaea36aae810ac2b721222f5cd2c615e2d6878c29de57cd31a30b59de3ed8519f39dbd05e9ce1de6995f6b46e4ca86dcd1b0e67ccb9ad7342fedc8afb4668434dad2d442c12e5a9ce2d677b0a1de39cc55d55b0baae66145fc60d7339c39c734c1aeaad98f18d0bb5d57715b57c5d45d4d12ba85a6e1a23ec6ecc2aba3063067bb1ab3868ce30d19c6c18ca86557366c5d57b10b37666cbdb0e978afaee34e1123443b4cf16a30dbb0ef2cc6fccfa162ea372c3abead8578c1b7661cc78f759d6d)
(k 8 16 0x14a0d722c39cd305f9ce618678c3071873ab65aaeac383ad5b0ef1a6c2ad65e836ec88be8cb6d42da58cad98e33c58ccb2bc33d8716d2e60cf56cb996b654d30719122e656ccf0b99126986787b32c5caea5a85fcb695b2246e5732f415f32db50bf33ca53b45b42958d10b19e0ea5a87384596a34c7591a1d638ca50f70b996a7385cce72bcbd6141370a339c9790a5e85b45e9ce2dcb55d45cc11e7396b15633c5b92f2d40e756cb55b430c738ed2442944887396a46b2a68830ccf091048b3a68834c91654ba8cb897ae66586899e768619ae2fe1da33c2d4c317aba9d60daae660cb1a6e1da0793b5375d4122978c79834dd9512f07dac69bb0a17e1871b55d573173176cda5eb68ca8af93634e16acdb0a3362f57519b3455b39cc5))
(k 8 12 0x2d4d31a53b4ca8b68688b50b56551305e96a2da6886b4873b57539c34c34c5a8688bd39d7542c34c1aa5d5731d608f2ea6a8d338cb70ed27c0479f6cf85b8d147c5d57f3b4c30bf8af4445b8ae9950b52fe8885996e6a835aba9bf2bccf8baa1e4381a242aea17f344b50579bd6fc2166957567c6857f0b361cd528ce760c242768372579da15a344b916d39d7503b4875d4d29c6af86a8db867b7a0ed6f4fb5d43bcba9a61910d35d4ed1753bd950c19f60cf484d36156b))))
(br 155
(br 171
(k 8 14 0x5d4575731a22ea5cc48d5b05cd335d50b1a263863ac615a19a2b42a65d96e688d534c0c196ac5b46316b297d0ad15b15b34c63d8b2d4b1b2a17e15a6982d4c917d3142fc62b2a458569a2bc862cd5026cd527c56c8f15a69817e7e98a2b4648d16655d06488595b344ca95213604a9925cd951a285856827d956ecb98bf2ec67d5b2d57539c2f24585d4bb54cef0304d52be16a7397e0a997e4983046a9364f85689b39cd30bf1aa1952fd530bf39c4d96e2ea3161824f9361a6c685cc9f0d52fd231753165b85a8ad0852fc2fcd516e7397607358967d2306a96e33e73b06ad9da0cd42c2ca91866a16cc82dce10b996e3445ea163b5750ed0ed54c14e2dccd42cc105f88b16a5b82dc628d12d57539ceb)
(br 172
(k 8 15 0xc396315d15d39c30630d853b5bb1ee30658cfb0af42c2ec64cb19971850f6dd87b98f5fc2ec85ae65a87687396aad836ac286fd8532ede98d3425a8951b42846d4d18ed30a5a8f218533e7d8d11c20f62d4699da4281f4ef1ee66aea2fe2bcb18daaea13609f15e5bdbb1a3136ad9da2fcd30891423762bc32acfab6738da8ed5d4d50b197568cd70d53dc384195284ba8ab384c33342f452873869a165a85aab668a2219515e738594af33235435470b0a58cfb10b1ce2fe1aa385970bd614fb0e715b3ed955d41aa5dcfb1d6c38bf8628c96655d0c99773ac60cd729cfd)
(k 7 13 0x35c335753ac2d45e57539c7083bd8719504bb1e172654b53dc7785a85f972768b99fa05ecc348cc79de6682dccd3857535417e7586684d8bf0890c34cc2247d0779867b8d16e43b461aeeba9aa6085d8e71bb316334739aa16a7682d4c69aa3445e4e71bd0b73042fcd33b4214e1614634738e15940c530d871a6304ef0618709da1c2689521da6087396a1c235ccd5d511)))
(br 152
(k 8 17 0x444444ed2ba25e0ddaf2cda220bf6ed8b0c564c3b4b51bb1c67e852b120ed2d4334c38699871ee5aa220b512f61d6762459c529fac681da5ab1a0a56351105ab1a7e85dd33305970608ed2fc61cc90c93dd9d062cd30ed444b51975ac38c2f27698a608629faaeb6a1821672b42d4b70ed0c96e42fd773042a41a64d9890ed304b56f5570c10e73152f0dc98a1c6608c1b0e7eb2a2c60c6aba35e63c64af2668db98619a62a2218b0cd3bd571ee0c9444e330455c2aeae9a6658b186798218b3343342a57938cc918d38462ce74bc2fc698b9858d8d33432cd338419acb8bf30432e5cc5598275ad6b2815a738459633b4b50cb1a6b58718ed0ed34c7087387395262a2231614ac3817ebc85f9ce4598a1ce38cb50e717eb19fa0ed0ed1144387191142c2156b0ed58cbf30585)
(k 8 15 0x6ecd52fc25e538ca8cd2fcc916e718709ae17a57ceb0c6b167b85f85d4cd0bf304d51753842fcbd0c599a32c62826cc117632d950c1354c93bc1aa7185f9d60b52fc2fc35e538b717e649c635c62ceb0cd0cd63cef5d42eac58c59d617e0872fcd508712e6485f96e718d7055ccd3243364da5e175324bf123192b09de608c78ef0bf1de63d8b3dd6d18b0bf6ec17e0cd5d45d56d32a64b161965b835e6097e0d514a5da1edd9c635c38c0c962ce35d46b85d4cd32ce10584c92ec18f48d75192659de0bf2ac63ccb3dd6705a86499ade8648b0b2a609850584c912332c69c304b69926a9de0e33255f0d70d538d0f5d55b))))))))
(br 100
(br 174
(br 90
(br 116
(k 8 13 0x54cb98c09a52eaaf8ba93b2665acb0859d3b1534dcc116d51c0ee1664d8e369c30561525a1030cbb4dc342c08ba9822fe1ee4bb2a21626e3d95f2ae32cb35244dd3b17f51d7706197d1771f47158307d1736c46f58117f305950b998666a9232e5cc619794dc44439c6baae38cb5835cbca1eb0a76195179196baa1e2c22c2d097961d4756c584584d71bb05d96eba9c65fc5842dc2dd8119b1dd830c09a1362ba8354b738ab08cb54c2c2d2aee2c238ac0ad6b98604ac9a117363cbbaea2eebfa6e1a15d45cd6b57d3f)
(br 115
(k 8 14 0xd70e356c13e4d85f4dd750b699556c146918893ec5bc60d5b1ae38d3b06c55b5d53f12152448c35d3f13f56d8158438c0be16f48c28c9bab64c57526c15b21d752cd571ee568a48525b1342604744d0ada9f854caca462bebb85ba7e24651a6e0b35245dd370ac83cb2aa49814fd7f0a4aea3025b4a356c5dc1369b8bba92ba8a498156d5716d058a469d87b9754fc5dc48461cd28f2ca8c3889604d096d52561354484bf8a327e4ec16228d472922765985b5594fcfb0a48a368460caca7e6b843cbf8a4aea1729f94615e4ec26d3f2c55b0918890b35dc4da422b6136d3891aae438b10b32462b65793f28d373f45d4c185197f4fc56d4705bccfa923069fab64d84d83d860c892dc950b98af60ca306f1362924484d84dae651851ac22c57535d11)
(k 8 14 0xfb14717533ccb0609616056b04fae65f5110fb0a33045ac7d8af8558b712eb99964dc1ecb98b9ac26ba7e6a83ec2dd734fc21ebb8cf52456c5b4d551c5243553f5fc4fc2dc67aee1f69d8ba90f51c19ab9aa6b085dd0f056a1e6797317757c5ccc155ce31a92f2196a98aca6e0d55dc2ee59cc597332d2319e3054905699638d3f09f9aa0cf14ec0996b5857c524ad1726a851986bf86a87185d4d556c1aaad9a64c49b1732be48c6799614e1a64d8e308757c33ccb30432cb955ced)))
(br 106
(br 126
(k 8 15 0xb696151c2bd3b0609862d69f9535cc56cb595328ec384d8c116222cfb04eca399a4d8a382bc639621422bc4f99add8bf5b45b57f27e59c4fc1729f96227e669595cc32a578b119ab0a461a748c4389f0af24c458ab1671672f69d98f0af2ea31d771752ac335531ecaba6e1f61362fd771832ee242af9662c25dd3b0a3aea15e16128d3b60d5b0b9ab20fa044aae5d8a326c57a460f62ec6bcaf5dc5d55b4dc2fcbf8c195b28c1163ecd2946b685b4a316d22d732c22b25cc974fce7)
(br 144
(k 8 17 0x34cb5a1e61c56c5982eeca857b0277a460cd5dc48d9d6956105dcc7ac291ace9d8bf8c086c4ab97f7d577342b98ba85785d5771bb59c7b1962ee5ccadb4e778d49833b4ab85dc655832bc76afe11666a460bf3b417f5dcd0b2ab987799a608598c157d490c385dcbf987306334ef48c60ac2166175306196bf9de2ea6ba4657d490779720e3694cd56d470e72ee18b0ed1de4baee08b3bc5d84ccb78aa4d82a9da91aea1da6085d834c31e4daea7398148d5715756d37)
(k 8 16 0xe351c525731754dd5b04996607f2cca103c9664a89b89dabe448439c6bb9231730951731fc2e6b5abe28ce94fc5ac59827c59a8ead93b1492eeb98a995b4dc9f8ad85245247d1331d41fcc326c6949515b0f64f8524b395b1ec935d45d4cf8bfa666348b13327eb5827c618b1224116308792b44aac2919de18b16b16e2d6c6ae64dd3f3dc13e6b8b98b99c62fe7da661422fc2dcbf9c6bd8c714727e5cc9b85853f38ca3099ae6ab85b54705ac7d2ac4ecb315e13b14cb593e36826c5f8ba962918baae628e30d7f058a46b5a660fb5d4112b38b1524b593731c4dd573bc10e2857516d15f1545cca326cb3857cb590e2ae16d55d5f26cbf3b4c1)))
(br 98
(k 6 16 0x34c2aea48ada8e6582bce75842a60f2b084d861ac216f3ecaba4215748cbf39cb70a3a4213e519964e84fcac85989b48414726e5cc810ca1b43a8a14845885097e5789b8bf1025d9ce28cfd)
(br 178
(k 7 12 0x1462542ea13f5ac951b4bd9213bc12aa484aaea719820ef2b460856cc11ce38537262ab89f93b0ad15b04aaf2609de27671aae1c215f34ce327e8899a2b633c9f89b95314956c15e48dbb32e24660a760f622c498a74fccd0cba7633c29ca48b3a76bb8b987519a9f843843a7e16633ccd2b4e112317f0a35cd3f0cdaeaab82e651a7ea982e451a7ead8bb851ab69d828d3f17e17e5686a4752cc5d42e6ccab22fd7717556d4939cfd)
(br 186
(br 58
(k 7 15 0x38c5514934cad55c26e5b8af0b729ce10e328c16271a2205ba1e2b64ba8e1951c2ada924dc29251ccb0f626456828e4cd6d32ced19516d51c9b9ce0c75ccb09c2919312741c244442c42ca332c9d4fc1545849d0ed14738cad1372c25249912328d21045a7e26c55826ccd51c51cad9860ad335530c305398e35c890af19a1865195a708ad85197d0bf15ebba9216d306518d191607dada519622b64ba7e08b3bc28cfb0b156d4739cfd)
(k 8 14 0x71b8a0e91545cce3654c10525a571426248c9f9ae1573bc879a613755c2dd5b27e292889ce29251c9b89baee74b2a4e80e233d49304a3afa0c09593a46bb8a0af15ae29ce352be9fa0be95f55c524ad38c186a48ada6e1774dca49473049f9d22b651c9f8bd8a9a6660833cad182ab8618bbafa7e9de668385610718ef55cad05855306f51d5b1375dc9f9d21c25f471891b2a888568654ad39c3bc2b557384654d28e128c13f26c9b87d9c235c39cc08e1585952dc744708ad96e7683b54726e1469f9773a49d0a49d2195525a50768e895ad49591d56045f442d9558439c718cf3425185dd953a4554843dc698fb16115b51c5ad3f26e5f4ef1810a4ae62a69bb2a57ce930495))
(k 8 13 0x1ee6087d09d9de2ee718a3334708ad860a8e0a33053f5ac2924c4af9822755705e50f2faad973068487a7666ac24cc3345fcb0afaa49d22c25cc4c57d0e31de60a221333bc7d973099aee35c292b989d9de246998f730451c9d95b27e738e15845acb08890c32fe224cd1662e630c2cc7b99abb84cd7326e609d21370ad524cd1d20b33a5990ef0821d2104d717338cc10e91610893a55b07095a919310e93049d55c0d19c660ae628e5cca49ce0ef304708e71e45cccd44595))))))
(br 186
(br 159
(br 126
(k 8 14 0xb305dca7584b98bb853853a8e5cd791735ace916b08b2c2708b557c6a99617360ca38b9aa61d22c2adabe26c5cd6b35c19a162264755e4538b6ad65f82bc871ae0ea519f62c25cc2c2a392f0cf59462ccd96548ca9af20cd56419a67ae6b5855a6e09b5b46b9f6778dd9a915b5843bcbf1951c2b98524b28fa568bc8d4a9210b5e4adab24c82c21f55b2cc2b65186555b584d715b19554c35ca18c3ab6ac861ccaab65cd6126cb509b15b21c2d42beb995e978b10ca9615bcb684da8e5645ccb0ab65185bd6d2b228cbf3ece7)
(br 90
(k 8 15 0x559a32b6b981ec1e4b717210629cb990e13e4d9d2216579a60b72e62c24ba46246a384d9c60e92dd5f32c1535cc25ccb1f4cf15917360c196b0abe2daa98af8659b15cd4706aabe62ce31475acd717717335cfb02a665af22ec66da309f09f0cb51cd56541f46a88717255ae60c6aa6b9ad60a31326584395a28e2da5652f38c5c84f96b35cfb1534dcf704dab65cc978b1a860c3b5aad8d4861cd5605832ee2b650c6043e9aacaa922e61832e674ab628e6aada1aa5e55315b1f6af87d9370d11d238d7f1470792da604d556c1aa6b84da6e5b92f0adb0e136cda86ac8a1872c9b38c2ee63c2a6c6976a186349b2f271b161366b8a99812da28e75454d9f1475b5950b769c67d5916d2b216ec0abead85888718f50c5b4a315930262d2f3ed6139c29c7d82a9592da2b6196ac90e1965c8ee19610ec095a38ced)
(k 8 16 0x9796b5cc26c569f64dc25e654a99161aeb58fb1a23286b8709de38c5cce71f61c29b8ea0e76049898a3b418b346b99c63a47684a8e30952b60cab09ce09b2c24a9ae3b43a468c7d9c63b4c16c45b49d0e114e6694607518a65838471af2254b58a72dc3464c49518a4c8978d113632c538fb2d6568b69da09f0a74bcad16b4446d0d71de2e67487795a2fc1b4b58e95e45399a1361f629ce109535c384ed05f8a73a47199a51868ce30778979f65adc502acef5ac7d8b98fb38d651b45ace90fb07d13236877ad66a8ed3059f0ef1ae0d72dc5acad1d22d6368719464583a52329c384b683fb2a4c4524b095a1c22c2b69312f40e34bd792d6668a48caac24a827c708bf146568708a30da7445516b05396b2dd9525419139c979f661cb5a621435accd594769521ee166778bf3558d)))
(br 164
(br 96
(k 8 16 0x1864d99a778669a619a71856d0f1335dc0fad697d02a95343c4fb2a748b989f30c38c85979186698f71f64a8ed069438b021541440eebf8a997743c550af21e6947965464c32d0f2ee13e6e46556148d6d3a432ccf0e91952da14e76a1e1861535b4be9d2b78cf34c7d86b9731a67b817725c97a1e15343ca716e4d8d72fe1ae679c65a8508cb16e1963349f1332fc12f26c4397743c5f8b738c2d4cf0539c630cd30a73ec32c9b8fb1a67b82a9330d32743a4c315319e3e83d85f8af1769984385b53322c56c8930c246a9830c99ac25b50f0b99867e899a5e32aab936669de328618654fb51c24cb985da5e7b816e1c57326c5f9da25e25eb98b0a8e54d93018e77b2a0ef54c85b02b9ab630e1f4ca98109530d770ef3061533bcc32161a93b4c08cd17ebba6e0fb0b53dc18eb99dad78c3aeeb68508509671332c427ccd3bc5b4bf48cd5)
(br 90
(br 113
(k 6 9 0x4bc584fb0d71314bd7d0cb0d1a6297865ab6b9839cd72eebf8564a9ab60ad9363da8e14756d570e9136bb84d9774bc25c5dc9b32d0f)
(br 115
(k 8 13 0x26e136898fb0ad2c255c58cab8fa1632bc55d7f0bb43d9515760468c43c858979f6c998756430eac9475b4b310f0b1b162ae859ae0b355d7f0ac8b31aebf8ab9362b257a6e13e2c25b9f691810e5987d5cc1f4ad0b3176a1855c3d9125ccd733c744e68a93b26e427c9709b06109b1e4ad07e9362b4890ad2bc3f4c31a50bf857912ca8d29aae6836afa2262265b8be9fa3a5bd15581043b7a3f26f454cbebc2222354748ad6e47916f0ca96e3c8d18b122db10ad28632a3d8fd16e548e29832ee15ab886b8449aa226568e965455d7d6047d04d9d237a714fd07b37a7145b8cda862e66a8f219f2dc1c4e91ad38a7e8449aac0ab2ad8ad8c1aae222286ad8cd8c518b2cc6baae3a86b89b1b11732a42bc9b4443622a49950d9504dd83336336caaae19526c8994356cad15b5f531)
(k 7 10 0x2a635416ead8a9a862b60af26d23123224d50ad8be9235dcaf32c29c6583c95a679da14732c30ca396615a2166546557d19551ca9ae617964c64d951961962febb96e1aea9a1ead827c30c274859ae3b8ad5fc4d821cb30638b756c9b05893632a3d9ae0538971f47b1772e64d8b132d0f48ce9)))
(br 126
(k 7 13 0xc33847da5e3a45e40fab79f65ec859ce26ec18738fb35413630c5f9ce0b717616e3a9122745f843821c5b9122fcc7354fb0878c330e4b9d218629c274fb0fb2cce15dc3bc9983bc9b0ef31cd19860d754cbba1e5f435c116619dec3851d733ec56425c438a330c68c4daf214621cfb1a31f610e28cc3604e756c264538bc899314cf)
(br 144
(k 7 12 0x4e82a89d2dc4b83bcd32b421e61c552da748154ed13230cd50e312f0995dc698bb9c60aa7492a2ee1a6c39aa1326296630e12a768ad33c55c26615a1b4509867783e82bc9b154ed3544cc58ca99da3eccb09534a09518e28c4eb2a604552da74a461d23b43ec1b4d51232e630e65ccdaee6b4ed38a12a0cf2a4ed5f5810e30cb3b461cd55655b)
(k 8 15 0x55c4bd0f0e14dc3852302559548ce90c9a8e4bca98718e15dcad8878bf01e4ad93e6a9de385234cc0ad966332568a1354ef1a63845dccc85985f89b13e9197d1845089192a749860e106792ab9a222dc748988cf2b41de35a74ae6adaf215a19abd8669461792b4c718d18e3e86d0e71c618638c29ce14c430c718ef3345cc5699e15739c77a46328ed07390b2b4978718ab9ce12f594be99a988708e75dc39c1ceb78ef5cc7dab615e2fc77a4617d1ec28c5b97717eab92f246768ea1111731731fcb707f2b4262b9a5e116679c215355c5e45bcbca624c8b792f30c5bc979f673864d731f671839d4317e17350ccf15b2dc33d2f3b419eab86393115733cb734c9509909915a618d31f60552b4ed15735cc52a45cc38432a999d2918654e11de4480bf2dcab9ce0ef3344a9c291838477a464b839c9195a4bced13702dcc339c658d30fb1de32ce11da91aee5485485cccb35c654e14c49d)))))
(br 161
(k 8 16 0x5a82b4a733c33ced1651deb58b08658e30ab3bc768768b133d47060ac29782d4e31de33d532ca2b218eb5816a63ab2678978c3b1e12f2d4cf5841aac78b0a5e30ea98a99da5acc16844bcb28658779565645eccf51c33d9b64c2d6548b598e25e718f74c5730be8ef58438d650cb93ead8b095b1c225e71a8e0609ee6a82bc90ab2768578893840b52dc584b2982979c6bb80f64bcad384718b54c4fb15b07096e3a4564ef0d354d774dc1767e8a904a98e5ec2bcfd19b28c2422ec21c9098ebb89d2242e64a8c8827d656c45958d2b42deb2946989f615276828c7d95212e4d85193a688d09531870bb25c63c5dd8b2f625e5d966b08b786fcaf1775bd6d2fead8654b6ab62c25d99e30e1765ecb30bd96625d9303d8e35eccf0df99e37ecd8beafeadab231a1362bd5b0ac9f61a356cc6b2a1af56c9b1ec698ad97a2b22dd6d04d93207b68c568d35f45eac618f2a466c7555d312d4e7)
(br 163
(br 152
(k 6 15 0x38435c63ae639c71873aae11326c718bdaae5ac4455b0a712e6584bc7d15b39ccf0ab9ce6b8739f61ae38cf72d42e635ca92740b731c619c225e718ef33417132a5a98738c2d57d0ab9c6b98fb1573bcc1)
(br 176
(k 8 15 0x354ef12121e7182b4cd1fa7082e60b55cce7152598619333bc3bc5cc749863543bcd7305ab0ef38c9b0bba660ab38d630ef0878fa748e30e92cc3bccf5cc2eecab2216a30d7d133326af8b68c117a274136264b984bafe5a8bd16d1776546f57913e4e9d21fa2da5a9aa918918c79533f4e132c1de668be9c23c23f421e609d23842c4ef02a4cb3bc28c1363c8fa2c443ce303ca1e304e92d5bd19f2fe1ce3264da1e3847793eca82d4e71863bca98878b5028d532d4e71b730dbd0ef1364f8aca42c38709a221e6dc2c46182dd8310f61d536f430435e879a56f5ad06547d39c748e127d7956c21c588ad8b698a48ca90bfab61c2919460fd39c70851a464e8bb8af97f0a30b72c52309b5dc1f4b339c166979c65a81623e8c19734bc6b96a3bc0aa4489b26608b5b4b10e31f4d5304fb)
(br 182
(k 8 17 0x177664de8ca03d96630ce92b635c328749ee37a7199a1ce628ed0719774ccad8ad85095b3bcc33541a2738ef1da2467493a0cb0a7054b2a619793bc738fb48c4b83bcc337a21ebc8b956c679fa1bd74432a37665dad5643b5913722b61664db420b139c2242749b3a52312f1fa32ccf7842465dcadb5a2b6768cbaf20b70d735465a465dda90598fb2b673b721236a4e915b37a5dce315b64479195031e7d9ce32c9b1d2918c3aee64465457d9156c09b3ece71d21f671b42e484d8739a237a718ed2a4b50658654cb0cb5cc0fa5e9367496a15b664335953bc14222430cb5ae67786656b30e5984d9ae12626cfb3541f661dbd38c15b31c9b0c30873bca10a338c09a3c84d9125a9793b4c1)
(k 7 11 0x6286a9a12d41aa619793341aa2f6748749966184d86a5953a4b506596abc84d8b796a7da4619655c3bcfd33d730ed05b9363b4b503db3a664d519a1de2cc6f4d69b92d4e902d4fb0b161d970a31ad61c735955cc2d4619361de35ab98b9b2a2f5793f55b))))
(k 8 17 0x3f473839cb50b996a3bcb3061a421365aa460a730c598b98b98c6afe9196a16a42d77123274e91870e73ec2ee65d832c62f21ce5aae6598bb92e0ab3ecbc8628ca9732d41365ab462de1935bcef3ece717907732a5a9d21f670a467eab20c36bcc103ecd52460893ecbc9fa0ed35474aeeac8c157c13631417642d953a436eb997b17e34c6baf238476a46ab866818a3ec5bccf96aac9ce7e8c1034d2130ca981a35ccb5564e71da6a8cb8b50fd5cce90ef55d5b0c582dcd756c186608d38f64bdaf0bf5dc304ad8659c235e71abe1ae1ae70862cfd2fc27421cc115234e6689f3bd230438bb97e30c6b8ef30432c608769c6af85b8d70b743c7184f9dead843ce9062c668ea7497e0f61867e89d09b0f6608609962c2549de91adaa9a6602b4b882ed9518b2b58f2d4e71820c183c93e4d96a5b82a49f1de698738c1ab66b8e155d31)))))
(br 126
(br 115
(br 178
(k 7 11 0xfa5641c2568c54fc565490d89726a40ad9365dd49664c6ab2654990a317f1234dcadab22b22fc2fcbfac61662a451b2656d490b10adae65fca31522e62bd2f0b90a35bcbf4fc1462c454a7e322ada867d85782bc5bd8712158cb35249185185696113658ab654cc3)
(br 106
(k 7 13 0x4bcb084bd6d524ac96627e30eb69ae1815842b2c38c396230e97ada4d96a0a3ab61912d53f5b4b88c096d5242d431d8d1372ec634a3564fb09f8f23064845996a04c9369183dab62cc5ec9713716656d730790c3ab650d992255913715950d8104bac21995655b5c41f427e2ccb51e45f8895b595)
(k 8 14 0x1952422fca48ca809b1ec5895eca9f61236545c89d12e4c8ca8ca92e61ab20b3524a38ac84d96227e5faf2186ca8524ad93f2bc29259897a7e4d8bb13a27e5f9f6b682cd813063a44dca1ab2292b8868cc3b020b32e625c67b8aacafa07d69561074857b02ad9532ae19309b55d2109b1812ccad9d2a18b9828e878af26c25ca39aead84b9612cc33cada86ac826d230b35ccada6e2de306bc9614fd9518704db46ad84482bc9b56d951233ec35d490b1a425645cc44abe56c524a31494bc58d572cc30e55d5b1233ed4707d16138a0a3585951e4654a94fc2fa4d84d8408792c65993f1212259513f3ec2ec4b89f94627656cb361d435b4b5)))
(br 119
(k 8 15 0x33c173484d72f2b682eec6822d7d55ca50919492e65283057b30ea389997955d6d6d4099ada2da6189d9496045b4b9ae25e55b1932d65e557294b0b4a13b28e4fc5b459d3b197136ad85ecc330eb993f26e50d590c9ab25dd5718d13f132acaa652861ac2ca8bb9530cd0c76544b85ccc32bd590a3ae65257112327e04ba765984493326c564ab1673062766195e1362bcb165561147066b3222c9f8558ab93f22cc15ac6649f8c315e0fa608ab93f22d950c314328e186ad916c382d64389793660851d732b64586095b61c4b8a3a462c257a6618226cfb5b4d5199058a764dc1f6b7a926089d95e2b64bc9b95361c2ac5788717e4bc4bc971529f84fd73022c54ae69fad62e656ca4b0e6785653b2864fc2c29f89dab654c4fd435ac2e69faf20bbae630eada9254cc333565)
(k 8 15 0x14e4cc5dcfb5242469f853a6e51c3ed73654564565735f40ea5993f030ca913f2bd670c33341bca32b429c2ecfb2243ec2ee7d91230c56b761f656c29d4926ecb897822ca55e44fd6b12f19a61ae6b284fc3ed3b6c428d8158457c538a19475ac43cafa6628e2764d89f885a9251d7335c6344cca9ada564bf05f97357c5255314956c9d8332b6ae6a38a3ab2618e285dcc0ae65295f197091b2e9f8a3844a6e26eb9b2aac85cca519a61c64c6055b5657d05cc9188797d1b15cccb0d8baaada8e13ea193b654c6ac209b2b250c9f860abed4863826d4743d9713325e13ea18b798751c9fae61216542e6d289f1e5610c714727eb9912b696a748d5)))
(br 144
(br 178
(k 6 12 0x1aa0cd1aa2652f15a1aa60b0e18d34a1822465399a5b587060ada7d862d5331acaac21ab1c634cfb1ee30438c32a778d1584ad9aa1ce3ec718ef4bc1a2718ef55c584b38604d356d6b4ec55d37)
(br 182
(k 7 14 0xab9430c9a464ec2eeab95f4cc56d871955ac57ca9986133525733a439c2dc979c62a601e4cb55d493b44cca99571494bce330433c19638d731f6608e750c25e3265dcd084db4ab9826cb32465dd970b325e5dce30d2b2a5f4e2ac2a4844855c89166da8b08b09ae618584a995b195266ab9ae4d8e34ec166738971952ee4ccc396b5cd433a4b50768b5091ac24e8ab9ae5b8b996132cc5)
(br 190
(k 7 13 0xca8ca8ed55c694669d25640cd2bec99430994bc3a43a55b2b43a55719534a1c63b455305492d461c4cc61d475dc3a59310b1ce1821826190b64c6044cc61baa33474aeeca86098156c09738d770c31c6ad8ca861cca8fa719821c60fa609ee1774ecd319e18651c9d9ae1d23265985999e7396ab0855c6585f8a730e2eeca9d21932e6748b9afe6b8ad524a5)
(k 8 14 0x618ef524a194a1a51c534ac083bca50bb97f285a91542bcc38779861d25299aa48598a550cb88508599321de918a5564d5026e919aa246a3afe2e60e71dec9a6eab830e738c9ae6598cf50c32621ebb8ab9822ee1ae73877ab29185a9f69d8718254c13bc64c38cab1935ac1663159332d730b31774ec679ce2fe2765fcd708796f2fe5a9961860d564d3330e77a46a3862d7730e15628e354c99821765ad775cc39cfb50d6117306a93233c60a8618d64ce917354c63474833d8d50d6717755c2466a891aae2e6196bf8c997350c995645cc51d871f61873ec3050f065877956a38e75cd930355331862d5730b53ec2dc2d4e943d7718733c5fc6b98718613a16635c658a994e8789f17e748fb19331a61cef48d6152595))))
(br 102
(br 204
(k 7 13 0xb3855c888e96558d0af8a50d53a58d0b98b9ab674b2a61855cb9b2a0c35cda51112ae2fa694e925579051d955fc3bd6b0a530e2922fe524c316609b48c26ec9986528a4ab6ca8a1ad67485acd56755913b0c5a767797328621e57d471472b628eaf844a9261814917e9194729c224c33a430cd510f27e2d6a3874a92186979432ae10f55cc13bc29ce32956d11127e27e0ef4dd575e41c653a5e0ef0ef355492b6618ab89fab6b583bd7350d65)
(k 8 16 0x5b4b894a56429274b2a2b250c9f9aa1573bc4fcd559450c15a7184493f3a5611611616549514a14314a48d590b0ad69f9aa0e95657d0718e912ab0af21c654c16a6a83e8b53a53f0e91aaa186a94ab68529115241435acad1aa0e3254584888fa24acaf084cc33d4327eb08748a994327e61cd55b450d950b530e654b0ab2e48445312f213734cb1aae1a51c29dac20ad38c77814eb188b09b2ce618b3a5e32aa994a14a4a9d2052a6ec989baee2c20fe1f4e948cd50246779aa1aab08d330c71acaa48529651732c2b58b550db11110a4a220c32a6b092aca82cce11de1de38c5acc393f5841947793f1ee38cad29c524c359414955cad2d4a9))
(br 192
(br 90
(br 182
(k 8 14 0x50c76828ce726c7b8224c389d92327e5b9ce32d610979da136ab94317d276b09822924fc2dc2ce6795f3055704fcb1584518c150c03b94a26cc12c2a48b1a861825cd530fb19f57cb9a7e979c604d9da25e7da922b61ce7d8d74ec30456ce750c5fc978ed0cfb0e3ed614fc26c5845892f3ec524ad95713f4eda32661ce1465bb0e27e57ca9ae60a52c4b392e718524a19822be2beb5a7e12eb09ee6a854d4910f58c9f97f04d9735252f0b99914fd6b0b9a7e2e6b594957cad85f46d5231236954955c32e3b848cd7166da8c30da99335c9b1b538d3b0b9ad639d431e51d113b68c56d6b15b5f5a516b0afad69fb8a2be54d33584e9)
(br 202
(k 8 15 0x55d370b98b9b4264d3713756ce90b9b261ce64ce90e756c67a861c65ad3f064428d5939c5ac7d9ee9f957041ab659c186749ae3ec2b22c428c7495ead8749ae3ece71c69d82d674ae63ec2bc5987d9122b2629ce0a74fc679c6a1ac216656c6845cdc11372e6e69d2b88305534c43dc2e6768679c6226354ac9cea183549b19e32c306569ce15a718254cf1da60aae17735408927e6b96e1661ae449aa18356cad39c5cc39d0f2fe33ce358418758cb38b3ae6c98cdafe584ab85dd7329430c568154e315a584970bfb42b98b994aad855d0f1975fc29cad05299343c9b035d7f2b6de86b89b19687ac29186ec4ecad95a879730ad9612bc6113e08d564ddafe5983e8418ca0af30c91887a7642c4f88d1842bc3086224616ebb8879612fe9d88fa1615a5cd53085ae65849f1e4c13a549)
(k 8 16 0x59c3ed4326e6a84fce31aa13f5e4e9714276918a199e0e95acac8355a557c2d69797a1f6695ad065abe2a6bc816eb99d2b5b8a9fac24c44dcb387da862a6b9ae217169404e94ac9aa659caf93f714d6815e58ce90e9714a535a388ac9c53b4131255c51d2568c195f2b2b0825e4d8f4971154ab9122b44fc919c5194388684715642467493f09b3ec7b8fa0b15cc9195f1f6529aaa483a53b0af8e956c71ac21c625e5dd610c3ac2738b0ab215b564e950cab8e28e70e71da18757c7698297876aae34a61c6b8609f62b65dce35842ee56cc996168c4bdbf15b61ce95257d)))
(k 8 12 0x57c9d9570fb50c1069d943087aa6998694e91f6a48998fb0a9ac22a8a493b694e36542ae9796b2863a452455da51ee29254cd28af9f65e4e30bf2e634aab8a314943c999d2b687b8718ab8a71862a648cb9a6613b64c53a1e74a92ca94a2c659c31c38ca314310f54d33584525571735c44cc2766b8bf1b44bc1163e88917e369de2b655c71b4a1f64ccaf9ee3aa2ae50da53b56d35410f29ce302c251a7e7184ec28d2f38c69a867d80dacf9672a69d92f13b55c9f8aba6e06d3ed433bd65))
(k 1 0 0x0)))))))
(br 90
(br 115
(br 174
(br 171
(br 114
(k 8 14 0x9b65424c5d8b719e3e85fcb9a465dd590d52e469456cc59fa2b462ce09712f288a620951f48983ea7a27a4dc1ae2fd7f48c65573564226caab61aa5c82c4629fa2e6655111792b53178460c9e9750b715a3e8899753544c84f4d52e5b114713b2f2ad9311592f256d370589ae2645686bab231456435cb12dc2cc4445b9d65f82fd232b66aa924885e5372fe2eeb986b99e56d390ad0b13549d83552319f56d371754f415aa4858a7a4dc354b96f415c355492ea57c2b26aa6e448234ad0d718a7e9114c581)
(k 8 16 0xbf056a6e918d70d10ad314b31371111326b8734a393d56c9b9aa2fa678428ad1326289b8d11ae3149d6f433e65c6bcdd923654beab616d56d9b2f60bb9361022dceb3141da2a84d98a1f55b17738c68c2dceb2b62c4d70ed33c17e1126ba46312d78bfaee6aa9254c1a551c26c5c9daad8c498f6bcaf8eb4f45f431c352ca936095654c51ae1765fa463442b691b5e0c79593552306aa46ca9121aa56c628d12cc162628bf1ae344eb4dc09b2e65b8b105ba6e3a8ad315315d4139292bb9372244e49193b2cc48c9f11e2fa29219f5259b162ca82eeba93d43c73447b3ec096d17d1265cab60791222e4ad222988598b933cd3))
(br 156
(br 191
(k 6 11 0xe52ea758ac94761416e688c198a9f8bb94756c0e956cc73b4614564c55f45d4d28af1472b2c28ba9d61722455b0488b9354629594fc850c28c2ab26a8c51753ac1d53f14756ca111327e56d11)
(k 8 16 0x2fa7189f9f61d6b987593f0bca7eb1a6e2e626ebc96d57c6847685ca7a3a55b15b44438c2be7184da264dd7703e95e09b3a45b4b12264bab612218a26e3c8e926c16cbc9c60be0bead9ae27642cbf4fc5d49f85f9ca7596e1bb56c8885dd730d0ae66153756435ebd98f17558c0eac7ae604c9aa1f5951ae5645ccb960c2e6ac9a9172afa7a26e2cc5dcafb5e18a2e66ab0a33d2115b1372be4fc69c5bab6b986a93f38c58cb98a39a156c5cd3f2be6b9d231e1aa2eaada1e2b6578ad99e898f61832f6599790d799eb0833cd7ac6226c397b27654d850bd963336c295f5b422c729d62a61d6bda6e33e18967d370c1b7619f4eda761c67c342cfaeacd8b699e2f65d45d58333632e6985c96d32ac3a1ead91e16d32aad8adb422da67863cb31d60fa2e55b07b33c694791850c3b12adadaba8ad93a07d30e1365c8c3adaad83d96d33caf067d6d56cc799b15b4dc3a433d8f5cc35c35c68ae62fd834fca3))
(br 136
(k 7 15 0xc30b1354678c2a2618716e5e55b35c30eadafe30648c1aacf9af56d610d70c39ae1d22e62fec39aa1ca6183c9a62fa67ab62e6b1b2a17d44c3ac4d96219556cbb9d22fc9109b32e2fcb9ab2a48adaa630e30e5f4baab654c28cca97d2a61ae5b85fafeb9a620a360cbf851848ac219528d7310b1a25b97e316116b98d1961060dc55e5732dc48c60d731a366d7f35c2c45998304d8d760d7356d3f)
(br 126
(br 191
(k 7 13 0x1c556c598be9870a33ec448224d538c56cd751c2eaa49d61d651cc2ab21d62ee3ac24523565370c51222faa4a6216e1662bc5c8c348c2346a995302c28c1a62075394eb4f42dc508e285f8ea564ca98a2e62b2c39c616e51cc199b35d3f)
(br 211
(k 7 12 0x4f438c7d8a49aeb185bcaf9f638d3b05989b1ae60caf0caa7a5f57556c63c4f8d70499aaafa6e27a564628cf4fc1d62be6aa6e38c12a2fceb35c27a3a4d726ead82ea6a95b4dd3f2dc17548c578c1a7e6a8d718651835c71a762a667d5b13119e1d2ad867abea489d87dac62be6b8ca8b956d3d17b153314af85fac635c3155b4dc8f)
(k 8 15 0x1811d22a8234e926e15e354c0a7a5c874874ab64f5950c19aab682922469e9aa7d857cd538c18f73d3f5cc5f49186ba8e4fd5b05bcc718a5f45dac65cc3545bd5917b2e6c7b7613f39eb995b35d371470d561418e2c54756c9886149195b0896045c9aa6553d091ade376bd95b4dc376adaa647856d950ea33c28e2b6919734f4a48ad8891592cd370a11b11d53f354be94613228e4f435d3f05898a35d376542643cafa0ad8de6b90217e2c42fc2fd31314751850519361365f912079146448fa0fa58856c551851e49f9426a96eba8908484c5112ca87909d8225752423d8a3b06ca8fa13d354ca8b12fac081e41e5753556d0b30d756cbe93f3a415b3154707da8e56cd505898a2466aa760bf2dd3f24561)))
(br 116
(k 8 14 0xb697b1854f4b98b88d89a151c68423ced6055b15b54c604bba921a12b25987699556d370b118f0b72dad09472b26a8719da9f97d18514906bd7d5249dab62b69e816ed79aa9fb022923926055b30aca81da9e866d0f51c51d7d302ad93f2e451c56d815b58913b13d17d4ecb330a34a34a5e4b7147051a8e6a8c316ec3869549342b98a38c0a76beab616e0d0922b685bb026aa7eb0860476ab657c5f45dc970b735c2faad966a48c79591ae9f85642dcd74fc274b34dc18ead8ad9860b35f4d751d7f)
(br 106
(br 191
(k 7 12 0xb30b12c20b1b2ac1858d835d54948c3ec246b1a9257d770a30d29953023e869549244b156c24624659a8e5dd590b3147312172c1ab62b2c2a7a0b9ab2918a49222b2bba6e1720fa5884897e1493123ab06306ba82dd2330666d590910fb336ac9892842e49b9733dc564718f76053f)
(k 8 15 0xad8b99ee3aa1f462ccab029e87baa60fa6ac34a3c8b6962ad81f5a13ec2c49151c51cd2828d5b09f946c5a469d82c5951a51e4715810cfb2a684589a55b461c2fd2318356c9f922a48bb9bf35e0fa1422258156cb78d58b19833ec6bc38dbb0cf2eecb8919f6b68588792c2c2867d235240b132a478fa0b1694b719b0e3b4a3e9461621e56d0a32e55b51c35ec7851cc29236a4b98aa56c2ccad99b0cf2b6c39730552b691b2a30a1f6918c49a116ead9736045cc918d098956ca39720fa2e55f4f45642bda10b99462f64796f48cbb80fa588a148cb71230bbab248d6318f5ec48d731ec6845b8cfb02ada6e0c3adaac85cb125841465649b07b2e40892ddcd67c6157716233eb69616042dc0ea9b9732e4d29950791951732dda51f5b14fd75))
(k 6 9 0x4c9ae3dc26cb127a2fc48ca995b0af4ecd10b99c627a5d4d74fc35c60c9dab654c654588ad9aea385fa7e0b79f69d947484c5)))))))
(br 156
(br 172
(br 202
(k 8 14 0x1612342357f0af5cc35c69874922d0830ed08c9aea448b08f2284d50b098a408b08d518712ed08b09ca55c991970b6b262dac3a8616654cc7ae6678c38584b34eca99370b31461ec3a46798618a8884bcb364d730a396630c63d7308d3a56316d0bd95e15eb99632444c8469d24bb0a18a33c1a260c552daba8bf8c2ae6458bd97307b5d4bf8b99322fe23d830c9ac25cd57394eb17530661c58da727666c58c2f6c89872bc9bb7e2fe5ccc393e2ea166bd8c3ada216b999e30e35613ac391e2166ed7513e2da6793767c35c60c4c9472cc438598cf1471edbb43d5b0baab650c19f735754dc306baafe2b630e488d358430e5d5b95b53f)
(br 195
(k 8 14 0x3f45b44691e1625185ccb19ae74817d3f12e5b8314911a6888629db26428e7499f0e95cc2c64b95b2442ccd31c135a35ae49b95b4d50a3ac6be8285470af5f44c8b09637347342f9635ccbd61450c5dcb99661435dc9714333c35a598d699ec98a38e69b95cd8518d4fc1977841aa7d4e30fb6b5b95b4376cfbb235a5b5c916135ad086b5b961432e67cbd7355b5d45ecb694316d5cc2dac98d0ae66785ed6d10b14715642cb35cd8505b4d768c5b5434fc33eb08d1b9a13b336dd8b317b42d853221a332ebab5a0b1644162719976b42c45eb0a3f56d56dc5)
(k 8 15 0x17f2be50c2bebaab617f5d5370718c695eb6872af6c887194326e3229e831ea18bf3ad7d0eb27a5b573062adaad8e694309b27e3ac7355b4dc57d6d1a12b6b9aea7687355b175071aea5fd932ee326adada4f43ac5b53f6343025dc6157b1d6b08cfab615f7147d4c51ab1b471467cc56156d17b30a9eb2217f58c2fc2fcad85e9d6e4875a263157527a306c6a6e1ab2b6e28e6aea2eada9a10bf8fe1aa31c9f0b72fc2cd2f6146153d5cc38c58cd71630b9a5ec997f2ee10b64c9d97b3b2af9662e650c11e628bf6ac11e6285cd9357ce53ad7d68c5cc23d6315f09dafec28c9ae61cabd8a386aabeba8c183d983615632cc58c5cc578449ca59b4217e0d122d5f0c51e423c60d5f394eb0dcaea2be5fdad32213767c58d7f61457d6d56c56c73cc997558c56d811755fc64d6d4fcfb)))
(br 182
(k 8 14 0x578cf19363c44c38d2f1872bc2c49799ea38a39734fc18f5cc5d54718f1af51d63372ca8a3b4628e286bbb0e17764428eca8cab1eb983f58f61d3f58432616e6b8c9861d3b2dc2fced38c3ac768979f6b9a7e5fd5f1630b31c635c3b4bf33c75869aeeab85cc43c9b0a338ced08906ba7e3d96e1da0b70b71c6bab8a3b5832eedb84fd831b42dcc50ed1870449dad7876b7e4fd830b71dac4826ced5dcaf0c9867ce32e61d6144b12ddc50718d2912749daaf8bc87d1722bcb18d71872ea15eb18c39952ccd5186286286579570af1d6224b72c46ac38d751bf2bc2bd8718716ec2a260d543c2f2ba99e4fccf85e8af0af354678fd61ca351d5b)
(br 176
(k 8 15 0xad8ad9aa33c628c324c224c282249b4fc30ceb2dc2a57d054d856041a168c372e6b026a8c08d0b465eaea0bd302d19876342f4c0afa18f4f49784d8974842cc9e8d52a63ac2dd5b60c2ec9d840ab66983949918aab8a38bb27612ead9d216e30ac78c29d21212dcc79125f581654550afb5a35ad48c6bca05bb1e449770bd2e6372af9776a5a518f1536a5c50c393f6e4748224d50d5b5e56c3db722b6c18ad9d2ba8a3844ab635e9f95eca8ba867bb2be84d8d71d232a6a8bd6847d058d471473ec54d816145fcb995312f63c3ed854fc31ec29a561c0d356d0f1851815dc6055b062b029fb220c99161629f8629a6ea84495e1d2d0ae627e63d870d116327e6289a35631456c599a62b657848497166c3897a7edcb2a195684bb9850b1166628eb5f491)
(br 186
(k 8 13 0x3ecb98d799e0bd99ed7826da163d4314317333d930fb61419ea18c7b225fd77019ecd90e3a5434fc16e3461a326c554f40fa9fae6d48a38ed1734f427e3d9931d69b83469e9665dd7f2e45cd8157c6141ae37671a7e0e34bccf05f96e28ceb5cc19b5e451a7e1777359505caf2654eb4dc1872ed3f0ab176678eb50d531790512dc44828c891d27684da2239a3b44d87544dde54f43aa9f97b26cec8a38ed136e6b2a21e306c0b461cd655771544440516e488888b22688589d2ca8888e291160423cc0b226a8748694c8b2a6ab421792dcbd1f45e4685a317930e68d1102d2041a2bc89b51c0af3549b19e314ed1cd28e3b4bf90f5dc24c4c8748790448f63a5813b4c72e55b)
(k 7 13 0x13f342b183ada90fb644bf973025ed0ae6a3867838ccf346d7a8632a31e68d4364c15e33d4317e4dcbfaeeb182fccf16617e2865cd953942ccd355d7d1950cab4215e34ad096ec1ab6023da91221f65cafab195b6142cc6793f0bbb02634302caa7e3022e58504fc4bc74972c2ac62c6caa8eb985dd9519e2ee33d7d1d6ab8cf851c88a265c8e90b10b160474830a6296248b2aad85ccb91836a4715810b9afad295b57d79)))))
(br 186
(br 152
(k 8 15 0x4fcb98c3864cc1ade5cc0f262b2a9b9fa1fabe8bd25e2c60c566c7da5e2e658c564fb3f4b68b18b99634bcbd51c18a8886292f17d3f55952433c30e3b8caae61324d81324dafab18b9ada628d31591a65ea861662e66282285898a4d8d18c51d42c45984c9733143143147b16e30c2c4d326d952fa1773142c57d336a18a397a14927a618bd1c61366b85885b4b126c1dc1ec9b254c50871322c4c73f55b062db7624ac86954960c62d8f0ad91e11e628628d344c314b30b718e2226993638c2b2b985893638c5e8a309b17a5b9ae35e17a13662a6e18a35d733363ab461a62fc4d8448449fa2a45b854902136589ae0b31ae1ae16e9bb46b98ad0eb2fc16e3c83c99b264264a926c16e4d9370b735c3acbf2c4c565557)
(br 172
(br 155
(k 8 15 0x12327e3acc287597e1aa3067d85597a3f2769122226281aa85b260d61aa2a8c54fc2fc4d8fb32a17ebc99748c64c63d4332e758d185bda36ed5b78435432eca9850ab64c890771a61aa4d8bf07eb2a6b826cfd3153f0c72f21763ede30c71aa1a33549b654654d709093238a5f47916262a463460bf3522482fcc52c4fd17a75b3e1ae6541dc444bf3148101ed9b48c598e90cb9d2ad8a30e92dcc311133e12167cd5102688c9862b4665417964cfd3ac3ad850d718e0e69126859535468cc29b539a628b78e6b2abca4630a111734c50c55e467d9556d73)
(br 163
(k 8 13 0x35a2c21d6b9ade1ad6fd5b0ad96635c7da464fc18a408bd0fb355a10d53dc2f4684491a12645b4249621612f48116d2e42c40e26a8b72f4368b9345c9074af21da355851736d41d2bcb2a37a614bd1232ee6a4bf826d935cc32ae69ad56c6f47dac22b65cc23d87615c90fb02ab263ecb31b537a154cf0fb4fc1d2ca8e6b5aad87d9232b62fa2c2c3b7a7ebc23087684c87b0adac21324d9fa6b8214cf2e43b4ad8fb31c1627e8d69322c237a4c84d962ca84c8ad96e7684d8c7b2e32656d732c2be98a2e6336ad859a462be5cced12337656c9f98f17b2ccfb1cd2da15b7c4b9b0a2fed48718c29ae26dbb18563c5b4bd9832cd87354790b3286376376599562865fc48cc2ae6bd867867a8648c5cd8566d21)
(k 8 18 0x63c598679d6166bf833d4317f48d631870718cbb1ea1afabd861d430daa865fd7d5dcb786858f19b246326ca9431d6a49855cc66c654d38654dd8e36f59b197069b365dd873c230e91b5a044b026ab9a32a66c725a70a33262dcbf8225e169dad5cc3543b46a8888719aacf8f23a5b952466c0796ecc098a42c74a92beab657c2fa7597319717e5fc5e43159535d230cf50c5257755c33619750d7b33c3ecbd94364cc2a5e22630e4d8d70cf2fc26ce30d710f1b95bd5b0d533d7318731ea1867a5ea983152333630e3065fceb3366b8c39c618725cc08c38c3b466845859578424c0eec39363066bb3e33e6041c63cb0edc835d9f66d5b1932de58c3f4cdab67d81adbb1563ac678e32b63ec355b550d3f)))
(br 182
(k 8 16 0x2fd231d231e1950e5b2a44b1e6856150c50c918deb1eab95f18956c5cc685612be2e6aba5e1c615b38d950e35e5530af0f6396758ad9122b65989796f1d2d78cf0e948c16e688e96847b838cb114230e748509da1622864bc493445cb9219533c35c6896e19e978b105e9167e82dcd119e7b9522461f661c1b4b1025c9b2c42cc4b88b126688920fa124a1172e49aa12f1da6784d96e3a45c8e3066ce91d4bc8749da63827ce935c2eed495b1f6644c3848da9322166bb95b65419ee28e4ab6356e889195b655613547951c63c3dc5896e1a23ed2f1fa18f25e518628d73f435cb72a409b3145f8d73f4768f20f238c1e4d73a434254c3c95f7845bcad8c3a8eb08685e1644d50c395f2dc57c3ed6163cd08b0a461c62fced6053f)
(br 164
(k 8 15 0x2de4fcd318615b1d63a94208706a769521bd3b47916238a1d27697d1b4142768a228655c5b9120da3663b489054d890f6448af48cd5019b695231e448d81035d2369426cb365448c71123123604605a50ad9236959522432a3ec4f0fb2dc605872a6509aa0adb2a6b813aad98e2b65dc971474fc750d2b2a6a9d21522b648ce930c1666a8d70ab87b35c54b2a5f4cf1f46042226055b1472cc18e878479325fd2365422411248d8161c48da912330256cfb0919321422cd2101f523242288f207d1e5811470d99237358125e44b2a6a844da90e490226451cad25e15288b2a62861d61075157724549616544bd815f42ae9182b487074b022dc9b56c56ceb1230870a93024dab64fcd30c0ab66183c8e49216541f6bb8caab6c09aa0ee1324d8ad079604c53b455)
(br 158
(k 8 14 0x50ced1aa68c2e225ce907492e6a823cad9aa2b67492f58c0bb2cda119e0af136a3ab6a1b2a1da1a126cd557c0de6b85b9d61a36255b55c12e265951a20c22643888912319518c79354be84c8612f5611a10c7ac29f83a5a31da35467c3542dd610ed31db7067d9530e68cd54fd831233423b4d1ae2286beab604d9daadaaec08af97d1fa2fa51ce909334211326d473543b4bea861d21d276848cd503d9d21121e4d53b49b0c098ebe8a390aad8d195b063ab633ced55cb90c096233c1ae6056113f2b6a192f0c715b35c919d25e83ac55ccf27e58b2a181061112caab616e688749723525e8b089f9d228c584fd35c58c08f1ece91813f55b30c751470b9ac619b58d4733c3ed230c7ac21c650ca3b2a9f8d09911a160c644684d8b2aa3ab614756cc7aae0cf6a55f3547d)
(k 8 14 0x30e54db32e21b325c64c204eb63d9534225e2f57d0bd12f19363c25cad96e688498b70b363cd50499aa2e65e99e17abe8fa1ad6cc33d7d25e54c30e44b1ec087d85e9d61660d1784eb1f624655ca92b6ca85c5bd056ce96f58706f5872acad9aa0e956d790c195b2ee63cd53ec72cbe9232b60b32acad8eb61c2c4549f637abc97a0d29126a9210c21fa40848c888cf1666a8f237268856d572a40ea2c46aab674b2a3ea8e0c6b1672c7d87915b25c54b2a2f41c53a4d31ae162628bd038d9f26c176c396f32a3ecad8aa6ab020b765432a3d9ae0ea718c59d225e0952dcd72f417a718d733c19538c890e21c6308e905dba65bcad8f217656c2dd6f604d51f53f))))))
(br 144
(k 8 16 0x684c98b98b34dcd56546152f0d519ea1850d730c5166615373f4614ab92f286be8ac8598cf51c0cf2ac9da8e1561d29dac60991c69d85998a62c51ccf55c2eea392354c97b2a2c61aed58ca9594ec355816142bcbe8c396619521c344af33d435841222c2de87d3a41d2b08509aa55c16355c2fd6135458c55cb19ae2fce948c17b2e63a9633a418a4b93207d58cd52cd950ca943564cf52450c605231431433545c4919fa0c59aa3167486aafecaac22c22e42e25c9fa6798558c1f4b085f57f2e55f0b955d3d17d17317eaf85dc3f4cf50d5931218f50c518b75842927e8b755c684bb8618469a12cc58d231daa49d22863f5530ac8e92cc17b564b0966a1a5e0c9ab2598cf0b33a41f65b8b1b2ab086b8e316eab8628d10a333d431230770ea598c30b335c30e6b99e2ae5646b8cf654fd4ed6d)
(br 126
(br 158
(k 7 12 0xcf6c5430499aac080c73a5955c45bc1726ab02695890c0afec2ab62fe4fc6795b52462431cc6ae2af86a8ca8c18f237a729a50d73a47d02bd952dcc7923605610e4b4631a2e2634d517f615db17b2e6ca9810f0b2a162615813a42c2ca8f08f0b2a2b6c09aac1ab20c8ac25edbd2c632a604604d568d57)
(br 182
(k 8 12 0x1c62aeada8e2faa48564af9161594ec6293a28eb18b189d525a31610c55f54309195f2fc5e8c89490e31ae2b25fabe25e2c4564bf315a34fc634a1857ab60f2275471bd5242c4978bf1912beac8589590bf694c54fc48c5fac67d84085798b09f84da625898a3c82c55b0b19612c54714755c355432442c4354ac922c68a913b08117351d5915950c5bc4eaa655dc965460c0b350caf05da8662ab219e51c91ac618351c7482bd435655b0b0ab638d5f123181286be95f0e951c2b648cd530a1126783c98531471ab29d848d6131e3142fd5f16151c314244d55653f06a97e1aaac8e952587)
(br 164
(k 6 11 0xd72444c85f9a913f0972644fc9156458cacb026a8e907297e30e13261ce50e50c33ac679776355917b34a55cc682658d2eeac8d2b0ed4807939499102acb7a4c436ac38e56057d)
(k 8 16 0x1ae9f82fd3f354a989f82dc2dcbf4fc9112360cab861cc1962a385786ba7674b2a0cf18a588e950c2c654d310988aba8651cb11912fc978e96557109f86b9d22fc913020a38c318a48962162c18e94ec2a617ae49814c4ad93b5c5850588e90b198156c915840e9162caac2a384bcc550d7d02044d899314790c3973715c90a1973394b18a1b0eea8de9c56045e42f5630b1b7ac98a3af61d207911e11e28cb919326d4725e3269db92c383ed6126e5cca992f6058502693204d05360c4d87b314132d18c1b723264d9610f66b8c287b1612b6c19aa3c82a698ade2fe9b9431371534c431ea3b0e50d731731c65fc5f95b30abdb9217326437a37a4d9731e44898aab8314d08ad937614910b109d315431372865cc678d715e44b020d7162c08993a5951a313f1852f4fb0d72a6988ca8c884bb0e6aa862fe31c35d850c730abc85dd9f35435c5f8d56553763559))))
(br 192
(br 176
(k 8 16 0x6b45641224e96eca848afa13f13d35cb72f4654bea2238a654d295f3543543144bc4a96e23c4fcad1aa0758b9a7e5b98a2b46a8f214658b2a0d568cc3ada1236553d1442866790f1595fc2b648d3b3a4978ad867a866258b18754c2dc3552318362c355594f432a624748ae9f89d94313b3629f8ac83559550c9e93f3a43886796257874874923035c793a48d65458a9225e564c56f41aa1aa91b462464fcac9f615b3a4678ad9aa15b35469a7e1d25645ba760bf48c48d5916ea4b2a0adb2a316c39d21951f6306c3848d955cc57069a4661d493553d0d50c7b4ac3ada4487499f05d8d565491a761864fc4ed9f5642f25653b30eaf85b8af98b4fc62aa60acafe9d98b13f57c33d534bd85)
(br 172
(k 8 14 0x2864bc4dca184fd37292d18c98de8af32668543123112a487159f56d950bfa92342a1ae609763cad93f1a35fc979574f4276bf8cfa6e5cd853544f42f2c6a460c22345cc4dc8d292918228918b99372864891ad0b2a5dc64c35d7f13d50d3f067d371b93ca31d3d058b7aa49436555b09d93764c34d4319556d7d1930b19869d93d614e917d2b64fc3269b99713f326bf97309fb765fd5b6543224d8ad9a35f45f4cab2e2fab9a8626e27ed389bafe26ec992f61511)
(k 8 12 0x32a50c3540b757c6b9d20ed57cd54fc5f461d431a3286c4ab61d2a9ada25e246748b72864c41d29daf25f4caaae076a262fc3b543076aaebe95a0951622fc1a68995aab96e1da57cb68b98b9aaeca8abafa9785dd7f1630915fd9515f4bc68c58c91b2aab87698727e48d6d354354354be8bf48c57cb327e30ead8918beb4661c5cd3f5b45dc16648c550b315b48c18ead9da16835c7923458b7a18756c24648ac6d0b2a74a92058b5ead833cad95a15b3ecd1987173654d5312a181aa30d9518e6140c73b5a5089655892fa2faa1ab6748758caab624c31c4d9950d3624ed0c8ac6c797d55d3d)))
(k 8 18 0x12f22217351c5b889b2656c4bd3b28625eab8f22222dca39570b756c3dc5fa7650c276599434bc915841e4889575e42dc2c23ca221711e4d5097ac2488b08912654904bcd6a8eb0b0a28644419551d8758413217e4bd61655575f42fa5ba7a14725e54c5dcad86a8b70b34bc2b46aa923e8244d516e9f82dc7d50d95584286b886aac29e850c32aa1922b086a56155d7d6c40bf444af9575c4286ca850c97a223e81aaafa7e27e9795715f2fa9d922b082c4b70d71362fc448654be9224787115208f244b14446545495a25e1624bc9119e4c83e86553f246489aaa485b84896103dc35936488a19a20b378489154d502ccfb4bca18a18f09666a8d72645845849917b0d72645f56113f57de10d18b34dc98943102345c909b0b31853553717e27e4dca497d35c35543245115658d)))))))
(br 118
(br 105
(br 152
(k 6 9 0xc10aeae69f865aa61671969185386097ea98cf0c592226e4396eab8a99491830795f45dd3f2a6ae8aeab28885658d1770cf66d8115954d43)
(br 72
(k 7 11 0x5ac6353f0e92d65dc4855350c59ca198d55c3a43169b89dab6ab8adad62be2ceb58e94fd5d13f26e27ea184449fb0250d5b56455cae959087ab20b75cc61ada2da694685795755b15b1432e657d7d061ab62ee314afaaeb68da97d59c27c8f95f574c11731831a159d5d16d5642559508715d2b24a8b984fabe74b1a9fa720b709f1852156b574c08ae9812240af60d3928655c4fd6b1ec3a5230c093956cae95708f5ac10ab593e17d4e55f3053d)
(br 42
(k 8 16 0x5dcb713d33c11208d225832bead83a47b2222b46a889143272bba7616e224574c6a769f83d8a1a766795e2be0578a91ec4a96ead89fa7627e4f85384a84492629ce9196bb8cf21c32c9e8ad87494e15e6590e91829c5dd3b1964383d93e6081ac449132b416e448cf2542545684ec8f22427a4dc892bce930c2241ec578479123553b13727a14e9d98213956c304a754c1d2ad84388f304c30ba9d24dc32a3555b4f4604ba9372daab8578ada7a65a461821aa2ae64ca99823c84a8f622255d2327c9b)
(k 8 15 0x1b11732b6438b3a76043b2aab81ec184c139a5cd953a461c1362255b2ce32d2305bb06b98b992354d750509d2c685b8b399e15aab8cb1c1246748c4982bea9228608912ae6ab6182bea722b655c5acc09aa2ba6084285fa46196ba8609aa2be33c91aaea48ab86584d9d2a4aa609f3a46043a4c0ad62beba90e9f84489b08719eb9a8606093e5f8a715e11e21c5391209f3049b08918261a722ee50c678ad8cb13f09f4e4bf14e2762ac890919962247b21c2ac32d230b994327d5315d4ec4ecaf89f4e49b1750cf0f69c89c91215d4ec4f9d257832b6810e7d96e2d6618ab08896b6042e6578a9936ba8b9a722d64e48709c936284c31850578871863baea173605951731869c912ad8525110d55d4ab85cd7550c56c44a72678ba84fa721562bd370b3ad62da56d7515b60459c9b95b4e55f4fd59))))
(br 175
(br 182
(k 8 13 0x4389195e2dc4e42ee9c9892bc2de9fa5e0c12bc2bc9792ebaae60c327e2dd752a6c28a395b0baa8e6585dccb0cb56d3931c25e54c21c5b92f2fe30d4917727e9c9965f82ea8f967226608ba8baa7e6584fccb4bc12f32d734e42766092f1496240f2bb862a7e9c89caea5f99e30a30a2b6d288fac6618c299e13656c7d98e1812ea2c669547614cb13915b15b1569ca3e2ea8984d9f614267832656d3929458c21caf25c2bd3f17525e4e4cf32d7304ed6b2ae5fd5d055cc12c62254918d4fcd2b022c6ba8bb85cd3f15e13ebb90e27eb1a725f9aa026d5311a7484ecb713f16e658c719e978bf89fb1a2ae4d84db0e6ab021893a431c678bf55d5d09f9aa4bc355475d40529d2d2aee0c1294bb8cf0bf15e32c67a7e0b73049b4bc08f1e43a4916942448907926cd54e4e3)
(br 172
(k 7 12 0x678c896726e6a93f63422272b0a17f2d6c28c2996908bf8eb19e6346353717d59cad833d7d0eb3224fdb51b56853d4e40b73ac9f97732c4e4c713e0eb4e4c316718d5dc5ad8535455ccf5743a49c8758cf5cc39a9cab630abc92f09718556c75a6e4fd75)
(br 192
(k 7 15 0x32ce90e2a5e55c9996b5ccc8897957276c5874ace186ad86bd891aa39a7484bd491493a49fae664433c6ab1638abf84bd4959c2729faf239ab8b1a27e59c30474a925fd5d30a0bc9cd56c30d674e4136bc8c8ab659c8faa655d75)
(k 8 14 0x484694c11d205ed8b346d2861b729ea72be9850a9272c681d5685394f4b884e4c317e2e64fc6193d3544f46198e2724fc7495732c5cc9e95733d750b39735d44fd79634b901969ca7abe922019ed0a7eb38c2a6e0bf4e4749575e4bf8d0ae60579366a8cf18e18e65a7a5caba0718c35d4678618cf3aa6d5794e430c6797d69419e9c86389b1c633c58ccb5d45d474831c99112c4b4a9e83aabab5e1823944f49baeaab8e909ea725d44849e8bb99b5d5570cb3a46ab4aae8ae9750d55258d13727e5e4c195713f3a455d7d17f2d62d65fcd51960c12fc6785fa26ab8658c33a4b3aba18618663a7a5c82eebe93d4e413d304e30bb98e7485b91f1865dca99963555d245a9))))
(br 145
(k 8 18 0x1532fcba9861864da2217eab8428ae975444444a49532fc2b43764f9532ce5faae1672ba888a4aae5399e3a400cab3630d753123da7a47827cc4a7a4dab674826c0aa3024daeaad9d2a485f93755cc71671311532e6a3867ab655d6d0b692151d5d0b3aee17eb58b3afe2ba3a56d03d977575754fc2ea5b45299e07b5d53f0c695a063ace5689b3165b41e57704c982b9aea578ba9215fc5d44696d08130cbf17f0c32fce904397e18d17e484a510e67aaea485cccb8c35d4bf96705caea2bd5b06397229d5d09103daba63ad69e9963023ec3ec2bca35749b8ba94732c55c4dc5b5475d49b05b457a7e4ec9baba5f8302ba8ba89b14a2bc5d4b96255b0912fe5d42fc2bc9b2e55d4f41542ea5f8c093e4d83049b2eab685b4bf19617e608659322ea604a12bc2ae5cc16444b622aec0b2a1d2b68604bf634a5524d5)
(br 135
(br 106
(k 7 12 0x58d8d0e32d64ccab8a9a6e4ed5d05c87d8892b62e423ce35b5471534dd750604ad17238d5b15b54cab861cbaab615ebbaba9c8ae9570488b95755b15b60451c60cca947172adaea9e89d8c6a5e25ec08a3aea5ac156578c318ec988f9370a117551cfb1c62fd7705788931d5b11f17238c55cbf33d59)
(k 8 17 0x27a5641950ba8a6cd8c982e5ad5d473d890ae95a2729e88966c8f1ed5b08fb0a13e0439bf5d59b32619b5d5af014d9b6ed971ed5b26d471470ddb2e2dcbfab6bb8aca5e28e14727c172ba856a7247ab6b58a39530bf0ad5d4524b397527a60aae29254c525130a497eb685d51356415ea48a4b165382b45f84391611653a92b3a5e2a647cab855cbf5b42eaa995959c2241ecad56c55cb39592a653a72678524aca5e1572b4cf067aae0f2294bf2dc0c359cbaa925ac4f557304e502a96d5d49c852a5e1562ea2b65d5392aea385b55316752462d574bcc114719b59c295531391d6ab85642a4a522d2f33ce3))
(k 8 17 0x2b6574ac93e25e578bb04898a4bc4bcc12dc564bf1430baa7eb58bbab211a0af50d772dc5acc30c291e11eae85b88f5d44c47f1752c69fa8e1591852946093d59c5ccaca7e2b2a185d55951d2f32c4e44ec28d47057acebb85dcaf14e978c4aba6089797e718b684fa7a276c28aca8e181564baaee2c6302bb8b1aeaa485f85dd7525d5d16b0bf59ca185b8c751c51c5fac66082b2978b690e5dcb597e9f82dcba96f2fe4793f05b9424f45693ead9aa2ee27c09b5ec5dd5b0acb067d88b2dc1822ba7d96e4f84d95e4ec1592c64d98e5585293f1365d9aa08b14a2ee4d8ac9574ecd50a52dcbf18a17556ca49590c6ab2272ad8564448b956c2fc4baa627a60aea2426354913b17556cbf82bd3907b15eba8acafebbaba6a98604d92a3546096e1d626c6a9760ac96e55cd50ab93e1825baa65f856417ec6a92888a495d304574aca720f60bf2e5835d4c339537)))))
(br 116
(br 145
(br 106
(br 186
(k 7 16 0x61c61d5f4f456d4717e2be565370bf13e9f8c48d4abe02856d654cb02cd0f6555b51cac953153153585330cb16d2c26ba7e2b29b8f632e0cb1aea393f5ccc59676cc4fc564bf0d71ec4fa920d735e2b25f82fd5768d49032d472924fd73584c58ca85fa9268ccb98b4dc5845cd471a357cb5a7ae685b8b092e1a52da5f86596e668b697227a51c1c45fa9227cc30154b68c21c45892e1611543c94627e51c890bd2924c89f35d7f)
(k 8 14 0x6241322fe4cc9dac22662c2a4aae17358cc394951d210b1a929eb2a276c29592da04fac26c42e6b09229f9371894f457c1c448bf21223e857c91334245950bf5b5491611225249b89e94926e5b5e15658d15b0d739a2b635d855849985cc5fda16553716118f2b20b7584b3ad6c6a7e1612b2d193305f94a0792fca105fafed0b2aa4862d3f0b9a7eaf9572a616168d490ad9536acc3a66b68ac82feca8cab0e19f35cb39735ac61c73595585590655875fd5b15c624adb161635fc64d67312585494f581))
(br 97
(k 8 14 0x3056d35c584bf065ac22c2ad85cccb16156c5e4615615fd75057d5b2e61aebf89f5d56d51c1a6c28ad8d765460457cd756413e35d5f2feb68bf97e9d839491163654bf8b999718d2fc2fcafafac085e4b98ee0c239ac08bf93eca868d7f2fd754dc099244634fd17f0bfad6368d396b02c9cabfb42c0ab217f0995bd952eab0839499063b3eba84f84789f5d46045c57535d7f023cb38f6ba8654beaea2eabf96e2fe4fadead8909870611ca6158d16115b5acbf9876940ea5c8c385e93768da90613357557d3d0a986997519622d670cb1bb16732dbf58cbf1970ddace9b89b2e62ce658a984597559cbd8c69755ccbf18912aadb3e04599635c5faea1772fd631820b723c27a608caac65d4d76045cc3123fa7a0ad87523c65a7a11e5696e2b227a6b8de2b230232ab39222eeb197e17531aac93e72afe30e30e5f4b6b4a0912b27296330ec698157d49)
(br 94
(k 7 12 0xb69532244fc612fc2fc5cd3f0bf3965cc4bac22da136266b6aea17f29d6151c17568d5f2b251cb08b14f4cb0b693f1596158113f2b2c689faea2b65acaca7a2c60b1634c28b198f2bebaa7e4cc9e8c698515b2e6baaa6b085fcb6861d592dab98b6ab6baa8e6b8584136bcaeaa381857531a6055916b0608fa5889f4f4c7)
(k 8 15 0x15313e2fcbc9713125f4d28cab1a1372444dd8156454cc68c2b022ea69489132b08c091a12230a5d46058d5845d44dc9db0213f26ec6922ac96230a2e62245cc9b1961225fb1a30a32d81173334a509e94929c5ac5b4a993d2926597e0afae62fd490bf4dc3464dd815641225656b4f4d704fd4929c18d59c525530c0a92af8312b6ace9f93d32c149604cb564bf0cb85e55f2feb98b197ea48c09495642b2b18acace56c2b6c0ad630eafa7a6b94a0bf8cb56d3d0d18baae6ac8acae259ca989eab69b8aca7e1755cc4d8bf82fe26d9527d7335c9f83c8d72fc2fc488ad34d492dd0b))))
(br 155
(br 106
(k 7 13 0x528295776045980bf5dcc9b6252818652b262c6bbb0216e42d3f6354905d90b61c56c2e6c0b26ca8d199517356d395642bebb8d08d1aeeac8af9594fc224ac85bae62b55b5d42945b95f1810af166caab230216eb396317b57da10ac96e57cbaa7e3626044e457b2a624183655a15d55b4f456c15e618bf5dc42c18ecb93d56cab97f17f2bebb9262eeac86995f0c48f6312478af56c23c5f92e5b85b85b8d7b12c09594fd5d)
(k 8 15 0x1ae2ec5f8c70aca7e302ad96e1635ec64c1a168d3d5ed5f2b2175305530cb86b525770a512e27cbb1952ce54caf859ab2342ae82ccbf2babba762ba2fe57d491735642fd533ac5d45d4655595cc1952dc895742de27c8f65c5685785791e0de4f95f4f55b30c35c638d085f457a7aad953089afa17eba98d564c32f4091634baab257415e57d3d193524525670beb021ca64d9519332ac68ca8cd5d55917519a1ca3057f574c30b703dab64fc618ea0224c32aecab0216e4e57d03d92230d5d2344fc2dcc127c0b73269fab23042249f8bbaba4882dc912b2ad9626986055f2a61d6ac8ba9121a16542dc5897eae8baab60c9922655492a63421934e57d2eaac832a589d6ae8aeab6b985cd952ae1575cd4906f05291ec9ace16e2c55d2be2ba15e67d9556d3d35d0b))
(br 135
(k 7 19 0x9d9ae27a658978ac8af9269e86596151c9d9662ba0b34e4b5ab21c6a993b0b08971222dccb1c6a3813b2bc45a72272c6ab22424e547295850b5ab257434d532662d60af2cc32eba95d25ccb51c9daee08f1ec09e97315a638b71ec59aea61c336ba83d996ae825c7b38d4717528eaf8aead654c9985785ad7515e61c24d5d48460cb58b6abed28ae8ae8ad5ac24c8934c2bc5ccd321c27c57c932cd390c2ad6654ae83d85baba6b8b34ed5b)
(br 175
(br 106
(k 8 15 0x48a923422f6ac9713129e89eac261408924da127e2dcacaea19a4eca4b4a1c60de2dca48a4ab26158d5b431e1c65b9475b45d5910b94f438ab6b1a1a627ec697b27a5d55916d34a2daba89fb1ab0a721b54f4c08584a3ab62b69e8ad861966bdaea139292adb4a2922b667d391475d56d1850c5ada59d3f1855fc4fd4963587056cb0aa6326585475d4634c0b0a0c697559d53052b029d861cb0b022a6baab630aa3ada998b68c2a7a03ba72b99611852729e8c69392c2272a3b425986153b1732c22dad2a724f55b012247ab6698b398b18b2e6698b99665f8458b99611ecd70b3ab26042dd611852e62fd6d32d3f5ac28e1729cb4252428ed09af5b45cc565850bfb0aa3858d4716ed792e2da54c6d5491592cc4453b5dc2ea5cda10b58916856d2ce52462cb3b122ceac82dd6d16b5cd814fd5d)
(br 133
(k 8 15 0xde24cc138c5f44889f96b34cac97e2fa09d2fc1bc8893675860b2627ac284449125c5249eab66b8244c10b3ad69f99618532c0c6af2a49592724f4c28c58b3ad69f9965f89c96318213f5b44fd8d0bf97ec085b4be9969caf217e15e6089761ce30244c9b1aa482f2beae69c868cb5ae61c534a2fda352460468d3930e346a49c6b69850d29855ad3d35ca509c93f38c4e4b585cd39294999ae2da294bf05297e61c35d6b4f4bd1931810ded084e5771d664cc2ab229249859ad604db1aa48525735b4c294a4cc5d55b1672fe56d3b0a530a2fac38c99395642fc614d75ac234235a15745f43789317a685754f4c3)
(k 8 16 0x51cc6ab25f4c29a5044ac2c084d82ba4da7628e2ba9f94927cd70d32925f8c71492ba3ac52996588a482e6b0a7e12256466a92c6830eb0a7ec08a995916151d7503ad7d244468cd13b6055d18130aad96e15b484b68d697119a326ac9850b598530465865966166758c2ab6b6aea2d65e4b6aba17e2ee2cc75b1a5b417ec497f574634ad0b1ada6942cc528eb6347155d5cc5b4c6ac2a4816eb0ab631a6054954c2ce56d2112161430abf8b08b5b0aadb021ae3022c2c2ab6d2859cd75753b1752ba2e62eab0b2617d64cc107297e2c28f9d62fe5cd7717759c175302b69a55cc5d42dda55855b0ad9592c65e5730a3ae6be94a9c8063ac6598598eb2fda3185346ba95d5cc694b18728ae852b1ab593b2cc2cc18e59ad6478728971665f81acbf3ac2c4c2996bf8c9ace27216e5ac9c9876943342e5d15d55b4f4c3)))
(k 7 11 0x15b2dc31ab095d4fc13f176bb860d1f56cb706d1531ec5993e13e0bb21cb313f16e5fad66a85f85ad390ada724889cab2588a48ad91210e0bf52491304b70b70b72fd3d42c5645642dcaf56c27cb78bf52456d3d30c29218627cb116d15729250c912dcc11111491824694327a0af1492450b28616f5753b2c42b223e3da923042de6b8af4ecc356d7d)))))
(br 117
(br 103
(br 135
(k 7 11 0x56ca985f8e51821820c171c2fc60af2a4aea32a2dc6045b9ca2fabaa7aab89185f8caaa65b95f0b70b756d3b0ca8b75d4aea8e17e16260a7a0aa4cac21ca0beb36ab95f4f410a5e8b10b11322264b861946a3aea0995d42c44c982a499605e9790d1655751545cc2b2baad62eaa98ba8951c6ad82ddab5e48b1952fa28e5aca9aea0872ae2aec0b2a5b561058ab62ea2c5532ae2fd7930539)
(k 8 15 0x2e6ae94913f13f5cd610bc93f3f42b29fac216d18b5853f5d55314955cbf0ba96d0baac2cba7e2eaa38304b117954cc59615249e8ba8a48c0ab235ebaaa608716f5e421d955d5470bf2ea9f85ea7ab9996058ae6a39530c489f0b751d730bc98f5d553584584304b093b57458498aa6b58cb8d1aea2a60608e6baa92b9aae6b85b5a50fd61c61c17abcab216e5e4162c2ad6b6aea23e5e55d0fd0fd61c14a2c4acb1a728c11876042e6ababaa48c3aa62da34a326c0ab63127186048f1a335d6111116d304bf4ec604a495d1890d718b2fd6b0e318d62cc0ac2b68c495d1815857315d3465857501627eadad28c296d5845d58156d3f18530e0cd584beb4a2ae3f58d08d2aeae81aed497a17a5b83e8b932d754f415927a16e58ae60b110eb996132c634be89eb165f8b9a3eb58ac96d0beae6ba93d57434ab597556c16162c55d732b6cf85f97d64418138cb0ab63022f5735d5794e55f))
(br 133
(k 8 15 0x274564e50d717330a1951ac3c8bc96f2fe5b9ae2fc63ab218718b4fd5d2ae56cbc8c9ab2669fa3025c49e95309eaaeae98227e56c2dd4906096203792a6b8bf99a5baae0bf2dd5304d8ad98a55c56ccd16f2aeb98a997e5bab2ba86255b0d70d72dc2dcbf54c5dcad872ae62fe5ccd15642949e8ae93d304acaae9c82f5751810c75746253d13727abaaae13e31c2fa5643c9626b84797e12a2fa38cb10a52fc2c42fd9f2eab6868d7d06bb125295d4f4c14e40c131ce30c727a27e5f99a0f22fc1eccd27a2f4d73f4272b981af12258ae69c9ae18d2ba6ba9288abe3162626b81aeba8ab99a2fd5d17304d91e2be668bf97e7eab29b82feac97e5753f0638bf5745d4ae98219aaca7a0a513e2ae23c26c9f17e5b8b98bf89f55c5755f304d752523)
(br 136
(k 8 12 0x1595fca985758b2fc13a5d4bf0588ba97a65a7e15d3345fcb709f9535d4bd35d6105f9ca2fe2fccd1830baaae13f5d4beb2e584b13160bf2c4b0afe6ba920a9aea1366696e56416e5d53f2660c3395492fc1625ad3f066a7e5d56109f16eab8b0a8e0715d5590aea7ea99aeb98575471810d130aba97d56c30aadafe0b74fc17aba86b9622fc2c55d2fa9c8a395d5657309db8a2b2c297513b13f6145dc32d535d4bd2fab08d098931a294d28cd05faba182d49591873357d5255f)
(k 8 12 0x9f5cc9baea26e27e5f9fa0a733413e9f95335d610a3aea0bf13362d6d2e617eb0aa616e21c5cc2c2438d65f810ec5ac253a7e6581aeb6b0218e13f584ab8b0aa66baea4f4c105192e2dc4382c29e975292af8ba89d2bea997e08b57c58457cb097e5b84585d45f916af9966685f93d0a997e1492544393d149047b069e97eaf9fa0cb43c2e65b8cb2fc32c3f4bf0999592fcad85f9965babeb084f85656108723eb993d57c2beac8a9ae65f85fa6e9c9ca1625d49e8cb304c3))))
(br 114
(br 103
(br 105
(k 6 10 0x16208b16b5845653b2fc872dc11a2a82048f565390af50c2fc29c5248f17e439130a72c444c408bf162166b9ab215ea1a220ae97e4384795a2c438824c55224d5)
(br 135
(k 8 16 0x91aaeca8b725e1612dc979621821fa1612b47d2ae46afa0fd2355915d2ea4bcb09572642fc38c5f8a74bc65465aae52a921632ba4595b22625e2c28995615a22d1f07146b47d6b12f2cc58425c6532c0ddac664d612eaca9310599795d5592d60cb5655d1ec21c2b66a8875d4654a555c5ec1f4ab08132cb58a529d470beac22f22cd5b0acac25fa76157196228ab8c08fa564d52fa16e32c31ec09592faab94a2ce302ab95f1875652f06bcd50d555c7d5d46042e2a398f35a3e9595853d)
(k 8 14 0xba8bf088aba2b25f8ae8bb1592fc132ac9965d53f59c35c5bab615d30465a6208f16632d5951c5cc2244c8d55d4588c988f04caea10ec6996b382e6aca225fa920caab2a39670ca95d54d310870d70a532d671750f21aa44ab214a588438cb2fd4955c35435e6aaea9e83124e55d07d2ea9f8b3a920d51f4b58899610beace3e8f66bc58a7ad485841f4aea7e2ea9c949714575af6046042925848fb024389e8faab8ab97d18d2ae9e98117d4e4a50715876144ec9e8e2a923267156114944d8d16734eae8575c56042f2a39735d459cbe93d2b69c82fd7319335d575655f)))
(br 133
(k 8 14 0x4a8b3a7a27aad89e94a0b9b26614d507916ead85cd950796146557d31a27a4894aac84f4ac9392945d4c099512227252ab60abb2aa49750a554cad93d2ba609622225d42945b93d56c2bc479390af11e6a85296eac8bf939574c306192f2ea26e56d590d506f30423cc31969e85249e94a1c648871ab25895e09510e5995b27c2b24d84f4a52cc4f8888ad9aa1115658515d27a609622b22cc6092a6babe2922e62ea4399616632d3d14927c4fc17359c5cd5932c56c955242eaad9361962ea4da7a5b8244b38ab8c699544559055cc5565754dc31a888ae98d354654be8f2088922c685658d55c55cbf86aab2ae9622b22c57517509b57412258aae4aa920c6aba604d516b2fa6086056b624355754f4d748c1494448f03d9569c8cb05390e15a5d49e89510e3d8ac856a924f5232dc4440c5445590d72447b2c42442bc8f354d3)
(br 136
(br 155
(k 8 16 0xad80b717eaba6258d832ee57c1f5535d4c68bab0a5f40bf2dcbb8af96230d7d04496209b1124ecb135c3765fd670a52fc5896330c123724224b1244d56345dc246588d515630d832a6baa92195604d297d0a99ee55c5fb1a0bf30d755c45f4186c283158568d3937a30e2fad18c36042ee12326cb11aad18cf9862926a4c2b0e33656d795d42fc2cc448b79362fcc30bf09b35c69962187244d515615668b1a1aa0d717e2bcd503c9364fa462ac60c60dbb0b7936cd858ab66185986185b97e918cb9796f4ad8cbb026153b65559)
(k 8 13 0x9f09893e588ab09b21c35c54c871625b84f8b72fc16ea493b166be8d497517727e56cdaab213f2f2bab021495f5a51492ee1aa17e1aa9786a9ee12258ac2167355594fd8d1492e62925f94a31a4fc34a13f694d50d563491584ba81a69dab2c08a394ac2817e48a92614b38b39732eeac8156b5ae64ed815755f0ad9ae32ca98b3863461a764c4d717d1855d55b0cb0b74ec9897e28eb9ab21ae0c32dc6a85ba7e5f89d94756c30ab389fb0258832d3f0d759c244bf5cc2c5310634d117eb397930a5cd5957412aba826cc317535cc6ab215d26c58c56d752b21315d57909b57406a48afa6b9620f634c23cc359c574ac98d2ea27e31a5797521ccb0911592a60a2b38479126184895927c049889575a5244ba9aa112574305790895d42ae60afa588449a5294bf52523))
(br 97
(br 156
(k 7 12 0x614a517f2cd592ba0a52dc2c4af159306bf8b095927d5b11f1960fa4f45c98116260847c7b0bf1a34f5832ee15911a4ab265985cc59d3d5f4a502c5812b2baab6af82dd593022ee16256d5f1ec564294acb0254c564be98157d834dc15e2dc57d5956cd3)
(br 151
(k 7 10 0x1664ec44c564cb51ca98b39610cb2f6898ad17b17b32c8f0a52fc5ec9d9732b259a9217351c177654342b9aea615475845cc5d5471615bc5856b2ce9e8c996705facebb82faddab2b78c0879491684ca8baaee56561524fb0ac8d79932e6c08acb1a17e52a9254c0a56bc489836140c26bc548916345d5612cc2c4c14f55f)
(br 176
(k 7 12 0xb705b91e3064fa8e162b58bbab228e64c5fd7d1472dd5b0b316f51c27cc1ab62b63056b4f42fe304af17f2dc4f56f0c127a2dcbf95927c354bf4ec1129d8b3089aee1aa59a8e09519544d472ea608ba95d32a2cc28ebe975305490911829e8276488990d551cb32eeaca1e0d72dc449a628e6946a4d2afa1820915f5a54f40d5524ac966c682cc3e98551d750be987524c29536055f)
(k 8 13 0x2760afaba60a8e56414a608992be9e8a982e426d5951c9884ca9207526d3d32d75021cadaea1955cc7258517930abaab212356cbf9855754704d9855642bc6bace9d87155931a0b9b2656d592cebe856c995d5490097574be8a524577524565312fc2b2264adb5a1812a42fc4d9223a85786f0afb1a2784897e29215ec28b209e4d94a159164388952be0a557cbf2c53d3f45fc2fcad8bf95b6145cd4715d31a9bab21230878bf2255916e9b857d5b2e6a3aea17e0fa48d75091564634224ca97e1121225faba5d45dcf75fd491230afb4217e91afe13257d6b15f0489ae2d65fa460b5ab252b0a11e2bd5b1645ac5ec57d6b244598599823783782c972305750c10e22641f45b9475d49b4f4d5))))
(br 145
(k 7 12 0xde24c912fc5884fd751672ea3c848962c085893b0e4aeaad82bc6b2ae18135d7f4dc1364dd755cc1362ae5da6e2ce9d97eac8ae8da98d60415d1e45ec912fd950891622fcae9893022ba2ba5fb4a2e612215d245592fc2bab39591e5955fc2fc2243cab2baa921225741b92447eb1aac9850c1aba17f30a48ab2c085fd5964c154a48aeb02c48ad8bf0cb92236ac0b1a6242e6ac95f614604604d75756b06b8b21bc5882ba2795f1f49b5d53d)
(br 155
(k 6 10 0x9127d5309d97e5c42be4fa7a528ab0fb13656cae84f89b09f34c5faa62ac2ccc284f9855fcada760d317e4f8ab5dd5915909708f2941e49b4f40f66b84883dab20f2529365884d90e0a526c4888b2fcb7)
(br 135
(k 6 11 0x16117e17ea9859ab22ea1622b6c2aba2eab98558af09716e2ccfb0972b265ac2a38ab824c60abe166a3b42171302528b315917551d6164c4eca38a3ae65bcba9671751836355f15957585065a8e10e5b95f56d3d)
(br 125
(k 8 15 0x59a762be17e9782e64ba5e43ab207f35c4b8bf1590872fd2f2940b7a7e5ccaf9366b8528ad9ae38c8f0bf89e1ac7b92e2c2438b351c244b58b1ab22e44d88714a55826cab10e1614ec2ba4893f1662e452abe27e5dc9dab20a557c43ace13d57c57d3f276b597e498ad93d15f14aa48635492e656c5989f95b1669e8c6939302c28a19732b62cd755642b2a497f13b5ad5d0c1b023aaa381c97e27e4989f897564558bb0af96b4fcd303c8aa06aac87d0e2264b35849f0162aeaee48823c2be27936136328f21223b8574b09ee1263c93d1f45d46055d1c4c11591221e41dd6714918f4f55f13d1c4a509109125c870af90e0912c5a556cb7)
(k 7 13 0x1530bf5ac1614fc912dc6e4ea89fb023025ad5905f9722722b6b5b0251c61c5853915b4fd595d430aac848973173604302b0ace9f8488d1ab2a4b1a30e0bf13f2dc2fcb330ad189fb0e17229432db95ad8d0daab29c813656c9331e51cb95d53d05acbab429e8ac9a959c6a4acb0a18d69cbf98952438aa486156b4fd815755f)))))))))
(br 113
(br 133
(k 7 14 0x2e619eada7217a33d570c6a7e27e34abc9872fe1793022b2c381aac697ed1a7e978bcaaeb684998f15b565750c4a7e5d4bf957574334be86a98f0cf5f4c3aea1873f5591851892ead0aba31a52a7a2da604ae8635a318d2bad084895d302ac9aaa482fd6d04fda312f61d6d294346d0aea2b62eac382cc6b9aad1ab20c698332252b8a684baaf21a32feac86a9596855d0bd2ba1222946a4bd68d7d4e55f)
(br 106
(br 135
(k 7 11 0x294564598ab85d55712f2aeacb362aec799e0b392f565632ac5d4ac8930cf57431a7e94aafa7a0b6ab6564bb8bbaae678ab9672c2978588d0849ab2294978bf95659abe1222b6ac8ad926295534e43045d459ada139295850b3584182d28b30b31ed5b13904f1731ac304a31f44892e15b24c13cab05517530456d8728c1f49717522ccf16d15f2ba2dab1956196b98ddac22e6bd8c38c9b2a5755b2bd47)
(br 125
(k 7 11 0x6355f2fcb695914913f2feac8598d2856d756453f51c35d5f1ec11eb084b8b191eba84b93f56412eac9222b25295617e28e2fe17eb6abe17eb095b6941fd8f13b28e4b8b324c51c5255f12e25ea185b0bf2bebb857c1e5591ee2d94a2761755854715950cb3860aba27a09ea38a557d8f15f03cb4a47ab627a57c5b52f0bf98256d5d17763435c4b8978a382aa5e57cc126d751c4b7)
(k 8 16 0x2b21120de2bc3b8bf244b709f8ad9634e56d31a0d308b5b4cf13b0a3ab6326ac8b694a6791e0b1ab2559475fc2ac604b694a2c62cd590af26d2f18127228eba82c5396344ec4ed5b292d28b3b1e5bb0e27a049a7e51da55b461cd296e055c69ab29e99e17e22c7b8d313649849a7e0f65b8c28b0a7e5642c4b74ed8d15b09b2b6498b72b2ba86353b0b69265f84fd8d1a55b4ba96e9cb460baadac286f0ba95ec78c695734a4e44bd812945dcc28b69820ba8b658ab65ba662f62acbf89e868d3d5d49c89eaae2aea48baace2725257f24c0795b44fd8105b245d113f276525a513b27ac796e34e2ae5d57713b2ce9f98556408998233d9b15768c9dada0d1adac2afe525475755f)))
(k 8 17 0x2ce7eab22b2b0840893060b02529591632eac7aae2ea55d5b0ad96d2b27e87e88b182ab8264ac9571312e658b2a5b44bd870bd1824bc58af2ba8654b69821ec5586557532c56c5899ab08ababaa383d83daee2b49789889794a32aab8908a55b4c15245ecad8ca8c15242eaa3916a982a65eaea61c51c51d5b07d54c529160b151c2f5592bc2daa39572a6179162a38fa18956cbb9672a6529829c8979571675645645eaea2725844e4acab618b14756cfd1475d416e589674e438ac5a5eb682ce9da5e27234ab0ab605b56cb72f5870d7a76116428ad0d393f32627e97ada4f464d593f463417a4bccd182d2ac22da58c6bd8d55c0fa334bd15b4fd7568c60413f4ed8d302b082f58d4e40ab4fca39fa38ac482ad8b2ce56d395b45ec3053b55c5b49f85ea8ebaaf216713d55cc113d5d416e2fa3e9625653905cc23cb1714be9573f4cd5755f17727617d1ed4315754c9c83996e304d3)))
(br 106
(br 125
(k 8 14 0xa39430c09592de2f95d2ce292af97f2dc5f8b185257758415950d770d5aee31eac96351d751611612eea38a3afeae92e28632a0b757d6d52403d9aea383e96eb0869a8609b13ea3abeba8a38c31560d11f457c9b2dc1862e54716e4f89d93724d5d3040bf57c684af897564a482ad5f2b2b08b596116b57c9360431659cb69a52e6b58b5a8e1a55aca3ac2ae8ac821d630b6ac66b865ae6a385c9561675ac935d53f064d3d1594fc565436040bf57d815b4a5)
(k 8 13 0x5d55313f5dc54d4318233c19eae9430bf2ba9fad627a52461451d595840cb2ce2fd6d4fca4b0228e5b5a5068d6116d5cc5cd814fc9e859d3f27a5fd590cf0cf2c6d1a92c68b685ad6d1615fd47173564a985ecb196b6a41426799a1825ca7aba8525731731a14f451d6d2ceba866d672da27a5b5a3316c487154928ebf85cc6b8b397e9f8c113d2764fcc0b0ab5abaaf8c08afa7a3421535d493574126af8afab24ec302156acaeaa9b0a30a62cac8c697557d3f050d3b2a657d8129537))
(k 6 10 0x14719e0de276af8cf5ac27a27a5accf0a38cf18261953162b0abe658a993b19e26eba8baa920f630a4fd7557c0f65d55f5842769b8acabec08af8cf1321a64f8c357511))))))))
(br 190
(br 114
(br 115
(br 86
(k 8 16 0x14317b1fa2923693d30c28e444c32ae9189708784695e2c4c30a3a5e5483f497a9251c5244698a226ae922136132488f211644c3f4c3384b30fb2b630c2ba628aeaae9185888d09108d0d2244b1314244792ccb715b2e42924f4919865d81de44d491daab844c588ed55d5b0459625d5370b14e455d3d15750cd31571862ba2aea4a465f851d6111319530e3b52f52430a97a7a1753f55b0384b117eae82ec5fae656ced55c27ab18654de9325858750ccf)
(br 98
(k 8 15 0x524ac84dc5f9735d55d09b3b4564564b1058aba30a1855748b0b112a7dab29b8588cc8791225e55951c56454895524fd19f0ad8548915ecc31daa485e54955d1107d86199ea4a5e0b73acad8ab9da0b75d43acfb565430a187d9955ccc285c9daac84d8ed1955cd570c326e3ecbcabe1595cd5d4e42c4ac858a76276489110fd524186ad97318115b5753b0912767d8c197e15d2c43ca925b8a38408fb564575574e42c54305998697ac22ba04dc9b2c4b9913575570caa221624884d8b12262ba48aaea4889860d73226aba72292595431371972b651c65d373f465d57197136a1850cfd1792baabae613b2e67e8aea6ec285cc9709baee6f4eb19e1834dd854e5590910795649d8564b12ae9c8c3a86b0830c684d1966b99610b196151d854bc99)
(k 8 14 0x2b63dcb2830d4928e3dd612ae50c9c8b986185ba8eb09372ae4e413267a86ba816661ac2978685814f412a186ac9fa4bca18ac8598972c626cc30d7574ab9774e4699722462925843b5572a4524912fc12a4dc3ac9b0b09225f96e33c33cfd0bf23c2ccac8b08ab89bab2888ab8b99d64ed3913728e4ec3ad61244d70912e49908897e56c7788f1c216e699160eb0548a39221471947f3acb735cfb060d7f04aab2a3ab608d0ca4ca7209d966254fd58411a9c91e28e12a27a524bf26e7584d92e071234b32dc56c489592728882765f99e1b42925648d2cd2f30cb1)))
(br 145
(br 158
(k 6 13 0xd48cfaea5ecd89811b13021b115b2bed18eb2a460857c87b46568af932ba82a56b132c68af8ed2b64d9962be2b656457cc684c8a566466460aea1225fb462b256d813621a52fd6b30ce9)
(br 164
(k 8 14 0x4f95a2645dd4713356c132568a959c1755ccb717e2be33e4d9821c256856856ae6678b398317ebc8569792642c42e66b86bafe5b8ad09f32c5fa661960872b4bf05face26c21ccb0875d4c13b557067caf8c6afeac95b18131ab38b3aea619d20bcaae488c118757c2c44caea372384ca9522f62ce2ea2fd574cc55ced1a561de10eb34a0bf5d53372426c67c5f858af2ab9596f460ccb8ac8d198759c5ed5b30c254b38bf3b4bc86b9672e62c42ce488b12fc5d55b4cd990910489866684897e332244b106515a4c8b3952c68564b107789f304acae616226c4a85fd73244cd0c10b1244304cd2fc0c16ec33c704b11e44899a122655670bf60cad57511)
(k 7 15 0x6689daae0cf59c01fcad156778cf6ec5bace7e833dbb0c69792fc2442bcef6ec6bace888baa8e3761bb2fd6728eab809f334c08e12c4698bf55d375742349d98103bd5b1362e626cbca8e618529962b65cccf17e7e8d195b0b11aec395d2f288830d735d42ba9daae1731995fcc3099302132c6a225d42ba264c53f4575574dd59)))
(br 125
(br 118
(k 6 8 0x56cc5075aea286bb9962ea2869e9820c094a9e8694c0a7a60ad605b2949e8388a52b2af8186dd982a4a5e1333045742fd593ad39)
(br 97
(k 8 16 0x5843065dcb38c15842bcb382c4af56cfd57425457c5fcb39225f8589672be15f3dc898ddace608758c160c44d5b5841fa5dd5b5d54915b276276091524eb30a5dc12a2fd4929416221c585634ed5b3f458452996ac81612c457cbb8b10b1584911612a4b30b315f2ce2447708d0d7af6d29755844a9821822dec98b9aee52a929793705f9d62cc4ecb18c0ad6352af9821612eaaf9962de59c3046a4b357c64d594bd3d0d8a7a3044f4b9865ab6ba84b860ca90a915aadaea32a244c105b860a92588c515aae82c4c158d610a48488a92c58315b2c632ab9aea1613acad897564fd059ac297a8e1732a4584ae859ab2c28a513d057cb3565732d658c2cd6164c4f4ac8a3858ad6162af8a958451d733ac3ac3ad5f30539)
(k 6 13 0x34c2922c2ac93e2c2439430c68a91224f8a394a9e8b09590a95249e8a52accb08712a2c4fd16b28618a4a8a390e27a10e5489118ab0859cafac20c51ae2456156cb58aea664dc315470eb4f4315432c4b7)))
(br 135
(k 8 15 0x2b22fc2642c4bbaba0ad574cb0c0ace294ac9faa4815aba9590793355d1594ed5713b0e31bb59cb0b0e978af85589911697a7a2261c6564fd16e2ba568ae9661fa5382b4b31c629d570acb2e29d2f1792ba65a8e056a2632c53a8eb585fc9bab2048996af8608d2b46b0a7a2fe5dcaf814ab397e7e85855f2ce608264c1162ba8326599bb5fc5ed670b35cc6f4d09331a15cc5d57732d2f5241595d4cb0659fab985cd594bcb58b5963044dbd3047d1910b3182c1860a26196978305bb2e6bab2a1821823d8ad16e32ccd2b2b0a8e61829ccf0adac22b629c6b8adaeaa4875a6e5b828e5399e1862e4d73f414aa4967061a92294cd1795649999670857c29c57ce30ad2fd492b29789796e056ce333cad18a15a5f82fc8f99e1226996e0de2eabb93d13d26cc155ced)
(br 155
(k 8 12 0x2863f4524ab819f61d855653b0bc982af85faee13eada221572ee16e2be559d62ba55cac97e2ee4f98a15756cd33b4594ac80b13ad5915b25ce964c362528cd93b25c574eb5fc2ba46911304524acaea2f63063ad594e4c305892e060a6609b55ca72c44f85c8e91493049e939294d71492b22b657c33ec988d5642355d3a42be4ba72618ab830a58aba2ae999ae2ba5646093930c30cad9592ae4b96e2b24e4304c32ac5dc634ab96616e30d5b34d0b)
(k 8 15 0x2b2a48bca7227a334335792b2678b58608608ab3342545699e116444b15242f25cda91729caba2c22fe17f15275b065ec1625fceb3a468d615244ed2f058ab22e452a722c214a748cf0e93ac3ad750c29222a56b1a14e53d30c5242953d0c515a2953913b272c0855d3d2e42945cab2768bb93b4cc11ea48409610a91621d236895524255590cf4f58d27202b4cf29c6356b1b54315d11159c2ccc9859ac2a482ba61a2215a44549181292362aeac2ad857c4b986186b0a7a2ba0e1a7677ab6b58bb8ed50c9118b27227266c33d8b5dc59d3b10b0a91792c4cf13b09f19e2dd5d56c8b09e99e162adad60cd15919a588a19c2041a766689ea165699e10e2d65b8dd99327c3340f2668952c44388d33cb329c2dc57c9d92e08d2a44f4ad33ced55cd3))))))
(br 98
(br 115
(br 126
(k 8 15 0xad94308b1662fc2fcbb18f25d590459595242b26b81ae4589b60d5b51c116aba72bc82bc4c49b12e3c85f9422ea2bc4d9623062fc5e469d850bb5fd592442bc1d455cbf2442fca11312044dc3523688226eac83684dcbf3ac91262589161495d44c4c19752c45d4ab97e1234dc48d7f1375cc2ecb187913724531564995742bcbc9370ad95e2bab085ba8e2feb18aca6e2b29c856caf50cb103ad612b62b6a1962525750ba9815645092a1592cd2f0992b258cbf3ec16f6ec59ab21734bc2bc508bc9525f97512aa496318117f0ee2b44d9612c42849556c2c257d590b35ccb1a7215e02995e26c25c8f56cb10acae61d62a5611364a92f51cc3)
(k 7 11 0x1610759323b5430bf55c1a6898bf13b06ba8e162adb0617eab96eae859897913185564694b31130b122659aba4886b957286678458bf1a52ba2c23062fc89aba5648b244eb0eb1bd55c23c5b82b4b35dc22ccf5742c255dbd2ea16625d5d2641572fceb3b47901d67691eac9570aca6e5cd5d1b539))
(k 8 16 0x55cc08bf3045481a54915232d750878618cb156b999e9c82ae2fd5d11350c26ea4aea608a90cf1223053934c21eb09570618538a4ae69199626e292b9a222ae664ad0cb574a186c451c7948d61334e11fa2722ea4e45ad5d304584e13ec48cd70a399633c6993712f2ea0d72c51117533cc10679825842eaa3996ae82eaa399e2921aea39867e89d82b4b0856a92ab94334c9b82ba9dac25ac584a385099661a4621e08b51d23384cd0d30bb9a6768c315733d393bc26461d610cf2a42ea14eaba1e4dc5f82ae91aea10f30d4732ccd0bf03353755cb08ab5742c49baea3b45845cc87aae0b12eeba95d51c0b12eeab975524bf33cc1175032cc317918629ccf51c16260d612e6ae95748c5f85185fc67abe42cbf52416e2fc6f05b9ae4585f94e2f5373f433d430ae8aca6e858ba95930c2be5f8879755cccf4e4eb))
(br 82
(br 156
(k 6 10 0x186af8fb35c65827a659861aeab861ab27587599e17933c5e9c611f05dcc117357d572b25f99e2e6564182d2ada19eb396309eb4a1f69797757ce30608aa0b98792fd5f694c68ab32ced)
(k 8 16 0x618fb1de3a52f2be5ac13d5ada556c0ddb7e655493b4b5867a7a4dc99aae25e33d43038491b2a2ae9b96529c51d6b12f0b69222925f9d26199a08b15f07697e4dd572d650d81304a9043ca493729c99aae4bc05f986af8ccaae9e84dc488bf30d493a4a1b1a06545507d95f2ae9eb4a60815f4f56b0bf292ab9822b4a199e768618a13340d2b12afa7a51ca19d613715e2c65f9862925382fc66a7a52431a3053d157524524284c33352332ce90c30e955c30cabb126ba4215930ca48618bca9250ce913704da46538ef0305490ca879860eb524bf10b0bf30ce93343ec3ed490e917e9b94735c30251c61d593bc6b99e032d4729d0f0cf57ce304593b14e4c415e53a6eac87da8626e5e44dd331733ed49384fd))
(br 74
(br 178
(k 6 10 0x30c758fb1c6ad9431b1182292305870c10fb50d6b5d40ad55d7902dd4958497b0e0d34f4a1ad61231a65e982668978c10e31ceab866a929086a4ada761826681c69d982ab89b9113855d)
(br 186
(br 102
(k 7 13 0xc3033d5d55ca18a1ad630cd30ab0ab26256c698559d67087498618660a6e1c63ac16ea3858547262568185c9332a49c24bc1d6a39493a460a1e26e18628e4ccb314e4f430cae8a74dce117e157524d302dd572fc14eac95d0bd55d373ac2a4678c11d22f4d70584c32baa393d3bd23)
(k 8 15 0x2dc31cac95739c6783ecd48b951c1f658d47039c7799ea3ab69897a0e731c39cc33a414e6381ce61ab635c584e316b5cc2f4619f6a39c20b19593ecb598e3854318106199e56a9232a68ca481d6ab9ce4bca498e30c698b92622b616639c7da924dca193d0b734c1daa487696b34d57034ca7524a3943266b09c2548ac8ac97a15a2e4e90a199e15a157524a9604524d0b2a564ed4843b47583b45c8e343c6999e21e34ce94e40bd3bcd306995f2462b6524a39f643cc315f28e2c29197a2223024c4ab97a4f87d8c32dc4dc48c9b9d6859ae21671855ca19a610f61cae9c61c65f856d2321e6b8f716b1862ae53843c9920c0aa878f22e6508ab95f2fceb33cc1))
(br 202
(k 8 16 0x2d6584c3097848d5d19a26ead982619de0aea6e7e9430c358488842c469772c230cb7304589d61de27651c6b9822723345845cd5748ceb33c2ba3342b660986779a61822c655cad9611fa5746699e718608cd0cd42c878584cd18291856c30d2333460860860986589a6748e718d06798d2a53904e4d32455d3b408b55cada92332445590915843345249b8cd3a4245111b15855d161604334790d88adabaa383acad9623ec9bab219ea19fa088b32a4850ca4b1a605612a4e1)
(k 8 13 0x584708c105ad3d286186a4982c08ab8245a91621221f45ecc33056117252521067899b620e9182918fab0874843d47182b095b30c51c12270a92bc9311610e130c34c60ad69e99a1c2334ad9230b13041d233c8899a0e317e858d4abe17e9186999e6083a488922584669c2a48304a4860ac2d48b90699d23043a4b72226687e8699c60eb3a561137079584cd3853b0758e158438443ccd3f43ecc151d5d0d316105f8d32c461838d0f33c88b5260834c3050f1422a86b8619a64897a0b9ad6ab8ed60415f3acd70e93042be55cbf33c30cd32e539))))
(br 178
(k 8 15 0xf22b6518618a49111962860c0ac2918bf3bccf0b0a7a55c524fd09b574d7069aba3ece33048d0c08c330454921059a767e962122181304ae99e15d30c709a60ab982878558e134c7d9c6186574e70619c2286678619de19e739fa56833cd31ae1fa758a19ce1463f4ae9c25c838490ab25d4608c4858cfb30e7e9b10fd6041c6ab8fd6942423dcd719e38cc10b09fac6a762ae5ac5843ec1c2658c130c2a469ad632aea2d690a7a18139c3acfd0d35ac60a865e83ac7093d55ca184ec97a1e14334d6b26e1de9194e19e3ac55d990d3524445375e41c61de5699e15b0c12fc91a22a4888a622b6524e10911c21d6aba6eae8658a49de0cb524524eb2765f93714926e708305610ad444d330ccd)
(br 58
(k 8 17 0x1b417734c5f8e90699d26195a2e41bd3a47185531c6b85b9a65ea42384246658d30e7091a8e4e5bd05ecd8ab69e9c25e832caba7a7581464d87d15b246569ce14948c16e4385ba7aad9a62f45241d6ab93d604bf0d3384619da2722b44f4ed2e40fb56ca197a989520a397a738759961526b82b41e451cfb2c43eca90fb284cb1230a713729250aba639c208f39c5fc25d73097584e11ae1f610e73a9229225ce930cfd0c308311e14e7585e8a483ca7a709961621523c9ae15d0794cce13bc1e4b59d22162f4bf0569d261a460ad0eb27c0faa393314e196a4962708b08cb26e162758a4858996779868788589ba4630c7b9560aea92ab8aba7a30ca19a66687482f4e72b29c8444e157585)
(k 8 15 0x19e0bf42c559c63a47395a2a414226455073b0e3eca1830d5b4f4a9058497b0edeab21a92b21875655b51ca19fa2860b599e7ea8e332aca621d69c81a93acfb1234cd6128624634c35cfb0a31d661a7a1371d6ad963286989825e81864395e10e5d8cf14726250cbd0f21622462463acfb06352329c39cfb2b46185e96e9e95270859d5f2ae27a34d5b2860cd9a66792326e0d299ea4962246a3aba07799e27a5ea461de2d675962246508699561525f8758bd43c3ad3729c0cf34d3d0cf13143c2eea4a464dca7159123584b58859161fa50b0e7086b8e31490439969195f26e7083ad612f485a661822b21d23bd496ecb184086588f136588a495a1493bcc143c246a48eb27a5587489e8a93acbf0dd95b524d3027cc10c1524e90eb5653730ccd)))))))
(br 200
(br 156
(br 186
(br 118
(k 7 13 0x2ce62d532da58caf859c2a58d54cb18af9732daa385eca99cea199e17226e26e5faa65b4b58c7a8635e54cb596d51ceb0c30d154c1462bed1953332cf85b8a9946bd85c8c53ace70cfad619967cbda8e3025b55f3ec1aa2744aa426980bb1e4d518e33cad1952542bc4089914626cc50993443449d0578bb354678c7079314b943d5b)
(k 8 17 0x1ce4e869835e67aa656d0f15b3ec27e242a1ac20792c55b075b66a99ce628589d22a630c35ea99ce5841d61ec6bcb739d5b0a73ec699caca81f4e70c31de1521e44c9ce13215339ceb0eb30c57c1e4e733c39c5f9ae34c5ec759f63498a057d6d39cc52140cf1867598a2b654ce72e417e508d3254254e9067c5d2a41d6a99331535ec18654d9551cb59671811a90ca62abe3482a47597b39c7d0624e756c1d6738d2986af97272b8a04f6845ec2bd0f51c1ce588ad13237a5b47d16d1ca5c9a22ee5848783e9a2132adb2a2be5dc28469ab651cc303ca420c70ad12a2c4e956d0f0ef1ee5089090f2ac54c9f97eb58a39850c715f39c31cb68a351c1a687ad62d661ab631e31e57ca3b3e6353f3ecd5))
(br 182
(k 8 16 0x1f61d287817e56d0f3b4758e30b73ec3ec57b2a6894a1ce14a15b2c4578cc91a739a23a5850578b90af24456c8506d234d132a18d5ac619a614a1c634c33cbf6fc12e31cd11a6d184fd8d61c6183b4d35ad5f0ed0af0689c652821caf25c910ed1e41da458af16b61c618d12e45aca143c56c2e69f963061dad28c9d83bd4769c58d9b306ad8c99da27ec7b6e2c22c2b5b16063d9f1a648a7e1a6adabe7d9aa19e43c2b633c489a60d525c2fccf43ced05ccb0ab6619470b98cb9463455b3b4355850914fcfb0c31592fc234589f6758c795b15b6542b660caf96663d590b751c30a228c295b2b2ca98622263c22ccba8ebc85cca19d656ced05b84b95e428a908d27423c468d51b4d139cc5)
(br 176
(k 8 13 0x30eac9cec29950fb0c319e34d9503cab26f4c08979211210991e5bd15b3f42649d65416e2649d10a4684682dc5f93a16e3cb2a07965446932d28bb9570fd61cc0b3a7398a19e0605955aca39f657cc305487e8eb654c30c50f61ae1facab067d85dcc1b2a15242cadaae5ecd139c39c18a7dab21c53067387391a2c64c8d365585394714c299504c9ca2142dc60ca323425c913441876346956b57c61c6355f564ca97e30e634c28c3b2a15b39cd10cf5ad0f0748e556c2449706355f21eb598532a459a62c63066042d6c09871caca8b5983614b1ab610a05528c7286d264588c28604acb0a27660c7eb2aad8f2598b587193b1460bf18a9d9d52445acfd6544bc5653b0ef5ac5ad4731ec28d082fc5d922b59596353f3ecd5)
(br 194
(k 7 12 0x31c186778bb9d61ae29c33e4c9861d6689ca2a61a268d9b0993942b6619de6aa6e0d135461a1e13a13a508488e52343143959511a17b394678bd99915b244d50ad9fa62b0e4c84284c8910972145ec9d09713a3ad731944bcb19770c55ec8d344e70d10993941952349114a2843aa4686b48509a7e93263425e2cd732b658dcd3542e663cb193213219628c8d0da284c30e731e5b80f2b99664dcb18d3354c53ed59)
(k 8 16 0x629ce0a317330cfb0588f20f244ce539c5ec4aa1e2c669ab61523a42e6162ad9ce0cb56ced0b13ac6798a2942265ec116588ad56ce726e72aae1ce37aab97b54c1869b95b30e1d62a642c344878c36ec39487b2e3067dab6bd8a195b5ac67c39d7b0c3b421aa3957b2cc3f47299e0c367cd59d6b9ab21732f676876ad60714e31ee529a135a4289f8d090aea8b5b7a1733ec5cd872d67e9aa056da339c754fb5ec6d57f1873461a2326618588993edc50a56d5730619bd36a7d8d35ace50b10adc0a2f6ea9aacaa7a039c9904b9a6488c39421664fcfb16b30e7e9aaacb1a0549da0aa2740ad56c692b211a76b7a628568ab9592c4289caca85f8468a16f4369aa27e43c6f5950ca9d23946aa6e1da31aac9f652863d630d536a655590699da30c3b472ab2ad82b66a9f63956b4f581)))))
(br 126
(br 125
(br 112
(k 7 13 0xb1860cd74dd8556416e2b66a8c34ed650d55842ea1666aac20d5664588b932a635590e30ab2d665aca2b26ba7e17616b27ccb50c15e57c58ab25acb0856aea16e57d650ad83c94a5b8a935c2b66b9762b256c15ead8caab24a854aca618658134b11e42447d0510f24a88d0c5b02528a13553d)
(k 8 17 0xb72c413252ab258c244664a5152afa7a1365dcc295f0c3ab25ec56d6b16b5c45acac8ac932b7975058ab6b2848ac2246b1858891922122528c757d3d03bcab13ebb96b50c56c56cb098725d3b0790b31592acb09de38c6b85197e1c65b49e857cb597e31561244286b29772e65d4b6862ac22c2ad92e9f9aa1655645b417eb6a7e0c7962b2a86162132248c29220dd9322dec9aca286ca84fd9961479302ac8488b689f9221629d9591e56131426c6b85f8b09593153f0caab25854304e9869e9ca0ac8a356d3b05991e57c5083cab29e8564ad92ea18b295b2be162b0891059b3237a314795653f354e7))
(br 155
(k 6 12 0x58cb787287486b9ca858c29c2355870a51ca13262af2ac8668e1070a4639d572ee59cb195f2a6355750e110b35c1ae2b26a8eb61c9904c9d63bc6b8564c50dfb2a56499172738e15e565)
(br 135
(k 6 11 0xaf8cf14e16632cc316b27a5b456c6aac29d8b69650c36142f6728529aa33c2c55b4f4bc89eb2aac89d96b55c070a46b0a662944cd5b19e4bd53)
(br 145
(k 8 16 0x65cb096f2ce778618b596629d7f56433c142619de0c3314e756c067adab5ae62da32d790b98e91aab6abe2fe31a5b4c2ad630a2fd9519531abcab20ef29c1d6b59960c51deca99a1965d4e10ef355614fc654725711955b42c62947298618a4cb0a988668728739aa19e778a71c2335870b70b30a50913bccb18e1325f9aa1160ad0a5264791622a4e51720fa3bcd514e6785f8cb14e758678ba95f0a933c33c8b32c5d4a73856b07797b30e30a664caafe332b78c68cb57d591751c2564b7ae61c23545ace558c5fd650ca9c2b084699530a17f2dce50489c26a86a9de175166708594b7394e70e12855b30d3d0c51d22c25b45857533472872aae38533)
(k 7 10 0xcd5943156d5e402dd6f3acc368d3d0c30a5394334cf1aa2e6334748e51aa9fad64cc0d563559131614ba9650614d5564b286babe2b2ada7a32a3945942c42e6b293238aac98a9faf22e63bc16d3153b5640c50c55659530a2b2b2a76ad86b8254594c09ca5b9a156c2e4655815653d30ce7)))))
(br 144
(k 8 14 0x74a460d518a1a2ca9ce11a264cf05b8eb314fb50c0a30eb2dcc50cf33595048d95344b59aa1231a6748c56153b0234cb3147497521e1de43ccf09132a32a3a52310f5d4af87b92e6a8334cf1aa5583ad9519e0b7314c31aa0b7097355950eb5d4d139d470fb06898a73832ced4cc50ce914319e2952f067a86ab81daab92f0739f6a198a1a2528619d29dada0d525e04c9cebc8d11c6ab8abad69daca02aeca8853b5752a40678c3154ed5d4ad195594594b90ed29414e678c333433cb089198716158c58d7551cb2834cc31a2ad873aae28656c302adaea14a56cc9aae7683bd235ac5d4b58d130e3b55f3553d)
(br 114
(br 158
(k 8 17 0xcf0d315b345752ca3462b6ba873b02594b70d35ac1c21222a4c31a20cd1e45481e4d31f67083c891145c50cf26438a5d4e117430c3acc09f65ad652dd610a515933c16e26451cac99ec38679573b4664d139c3b4539730598a733cd118b1a22cc559c60a933cbf07b15661a1e14a3842ea166c2abe0a5665592c2619f6978578768d139c39c679560b727c6798f1ce69a862161a21a21d66197e0d35d4ed57c6c47686c438aad8d32cacfaea1a6c0ad60915acacb1a918584d10a50a3ac25d451d6330da343c20448857c5d0a715f3ac9d2f663429cad0ad2c2489c22b24c857cad3b4564b287b0b5b0248870b1a529f665817b64d592862f65fd8514331a2fe87ac62b2ad87d98759599165187634910915ac3856116b55c5ac1f63cac2625b115f28e5acc49c90249c2265b13321f63c8c4aaeba82463caca56448d6b30a16b122ad94a2b65ad57604d5)
(br 178
(k 8 13 0x39c9bb024bcba86591126ec688898d332ac85380e74c58b06995aad9975e439c26c8595b176918eb345370bf5ac97aae0c68b709f3ad773ec1a21aa7daee9b87582fe75977314b70b72b6122598cf08f166759a27383ac16e75b327dad6a186896b0d71ce354fb0314fb7158116b34c2869b94e14e2c24bcd12d648850c6aa6e1320d158497943244e709148c354fb06cce717363cfb15b26e3ecd12d626e539231fdb10e70689ce14e5fa2232c61c5396b2dceb091ad615f384384d53ec3ec1a6b595ac08ba95f2c2c38916353f)
(k 8 15 0x2860b74ccad96b51dc51432d655c66cb997b2b62ae5896b51d95063c978bb96e2b66a875ad67d8cf1950c53ec384ca8ab96e244d1187634e750c614362ba8c3922ad95705bb2a30ceb068ab633c618eb053b2a4cc32aba96330ccb0d28cf6156b43c0d544c778cb2d687848ae6558488245953142dce10eb35c6583ac0eec2b0e5b97530c56c488b3354fb51c31a36228675817e5bb2a4882fd53634d139cb58654c68e7344d30244c596b4bc63d7532c4bc34c55b3e14732c5f9222ceb59aa1561ec6a4c9922738b5b1a7da7eb084cd75131051d95266b0b4a3c98d0e2aeaccae215748cde89bab618a67d3f06aa6ec285ec3acbda22a38879d25ac97b320991a23ec3ed614fc344738679a6a18688689432642fce94dc1a291873ac21a2a19310c3111186668889a216e264d54dc6563559)))
(br 102
(k 8 14 0x529110a5147445a55b427613f57d6b5b4d5056a1e48c6a93727a4fc38475a2226ea1aca2b22aed284dc48d6b54c9d8b59874fc4ecb5aaeb28e9054c5cd5f5b56b26e1595ad3d3545946893750c1a6b283ad3b43c3a4b28ef48c1a627a1de9fa46489aab0b1a1112ac2dc1c63ac68abe9f95713f26ea997e0b14442bec695738411634455d6b3847496e14e678c334c2ae51c659d63a458451cb5aae2c2a99c28789e830d3d27e6989ea1e4dcd504cd6116b2c29eb8a2be5942ca618a3a66b0832cb98bf4cc9baae75829d6113f27a54ccb2ae0a751ca98a3aae4dceb16134c2540f25b952204d7654284b59aa14730ca98a39aa778255950c3354e948d75)
(k 8 14 0xb28ca16d0e74c426479142e289884c8e74fca1aca2ca7d873830c58a46659d662833c9f84c9d64dc6503c97b09955ce70cb48c48c739ae1ce698679423ec186659d662b2a13d13d0ba50839c6995a1962d6ad9574f465099abe1a2c78af98f255617142e65b891ac21a28883ac99ac2658ad93d12355c30d6115734c950d3073a621ceb08b089548c9b8ca56b2a0abb1e5842c4b08fb1ce3e832d475e468b8a42816b2dc9507921455c6534c558344344ad194619ce09510a1d6c7a867daca7085f8314e70cf4bc5ba8e2be31e2841c66790aaba7a18f0a158c38c67ada344629ce4dc2dcd350ced))))))
(br 210
(br 80
(br 174
(br 106
(k 8 17 0x1574e49f8ed13b0668fd0e3244bf4fc3049f83a4bf684684e35255f15713956c2f6719490a356cbfa8e1835b4ada762722e65b4fd18b18f5cca309b166ad8c18b9a722447bafe9f9ce07eaea44c38ccd5b439c2725799d0cc8b88fa66939242baa8e3b430aa396e14723d6b56c32ead8599c61bd22d391a6ab871871a729982255b05bab65985797e9da1e2ea5ac3429f87b93f0a318eba982b6822648831c6192e28d750a33054756c998c196d4ec3129f860ab66854916d0c7ada5d58507b9755b53f0c4aea60d5b4e4fb15b0b76146245ba7e36627261aee2b64fc245851bc17e7e8bb922305a113f2aec7856d573b537)
(k 7 14 0x6093a1ceca86184dcc3654589113342765249f8a49314444c939114114c102e65c9d2698e123438c738b1012261a7a2e6639fa709110e72e613b3acad9774dc609d2ca92a0c31724a8c13b416274863975384262708afa2233ccd0af99e6086087388a1d270bba1823a47091a26216e7084f4d3244ed2140cba8e3bc7d9966184e455cbf3accf1a613a11a226d082fc916553909b8bf3ac2bc48a7e27e989fa73834cc113f32ced0cb384c5))
(k 8 16 0xe70738e930c3a4ed56c1c27dad60cf26e5296b55c18a33460873986ad8ad866abe1821d2ca98632a26e669c219a2be1d6b59825e86a4853b53d0605cd5cc2d6b9b520c52e55b15f0e72746097a18917268438ae6b02ad9431731a1172ada8e6a8628c11d935595195060b2abd839cc7355634e44c476aaeba858d471331daab8ab99ab887683a46686099eb58ed43c314769ce27e19f2c4fd2420d551d750629ce2d639cd50e738d393ec0fb38c38ced1cea387da7eb18b1856cfb39d4307196b43c24251d0f3b473aae2ea2765f87d1d234c6a83ac6aa8e619330d538c39c7183dcc1354fb14724276abeb68b88d32ea58c4dc878e72b661874870a6e34c3f4e761c998354e10d52c6609f61d20bf3a4a5187354354fb0c33046349957d49))
(br 50
(br 175
(br 158
(k 6 13 0x304182619ca4882d6ba97a0fb35c10e5e83ecbd35c5accf3ac71982030cc15d413260b12182b0b8a72b52162060986ba8588608e96255d7142c4584c35942fc6197a6686585accb39430ccd3845943a4c3294244ed)
(br 164
(k 6 10 0x668719c2294608714e50e535432c5f9fa0cd48ce9182618484c50919aa728c13ec186488c50b118ad487494a3049915718a17e7e85f93f2466a8d49892fe5b4c11d22ca19e4fcd50cf13f2fc75a22189395233355d)
(k 8 15 0x1391ee1623027481825bb029c9650738ba9c69c96b068a7276ada06aa72b6a66ad8605392ba9b87593905f8b116eb98918304b116e75a6eae961060a42b685fa5e3323942fd374cc2ba68cbf0d75fc718ae8bf4dd3b55c3f45ccd781d6dbadad48584fb5fcadaea1ce3dc17a5b4eb0e756d754e4305890cd18256d71038d5b5b491af206a9ad1c272ac20c12f46a8e15d490b0a23e18248c304ba8b16156d575470cf8fd5940e92dd8b574c2812f3f5795943360e176ceb5e47daea5ac272d48d4aea2ea2ea5b8d53355d5cc604b2ab61233ac2fd39139139574326609f66a873a5e25e2f25f87199a7e87586a9ae10b3acbf5ac17e354658e34e4ed5b42e662d790919966884bd8b18b5e4244991795ccbf05f8bd0cd3542fcd36341ee1aacfb466b83a52f5cd6b05b8e939d5b0e715e1aa32cab0699aa5885892f3845e83dcd5304fb5853f)))
(br 145
(br 164
(k 8 14 0x19675817eb096e15d2cabf973444655571753bccd0b09212dce70b298309b48433258c9115e5faba15e2c2c3861d61334334b9822c66a42bf9835743344285f912265753bcd518d1950c3665753841aa2fc66a4230ce91952222b67482fd892e61f656c998995d4d501aa8897ec1888b120951626a4d5132306654b75d4624cb5743142dc5d9360b7334cb0888cb1833555d0c49aa9997eab9ca19a2ae2ae7599e17f334a71860cf28e75875aae658d3055c8b2fcd50ae9aa7d8618c3866986654b2ac232a594575754446545d5610d4afe5d427c5199aae86a5752423356513b17b51d6d354ef0c49612ea58cc33a4c1)
(br 163
(k 7 12 0x66ada0bf94e32d570c519a5b55b5d406ab0e7782f58739d210cb0cf186608b999a1ad2f4d70b10c12da6a86a8c3334334bd3bc354629ce0a7334c79c2baac2070ab66586185399a2ea7086697ab0a7a19a1a22ea3457f17f0cd654ccb76b685893d68cc29790608484af1826a8618dd9aa669de3ec19abf9ae18a354e758419e162629aa30c5d4628e51da658394c307795e6a8579da608738d11751626a96e19e354cd56d5d)
(k 8 16 0x594fd1962c40b08cab467799eb58589ca11a654b29863b4c10294fd0cb384604e919ac4870ac21823f466aca0ba9bf304589962ec2f4d30ef30c384698e52dc1ca5b9ae362574b2877ac230ccd5ad5b05b8e70d10cd6255d30217e1ca5b8e75c4575790ae9ce1d6bcacaab87e82dd5d2caabab69b86b873aca242b6835c3f53d68c5b46a9f60cf1fa9eb1661455cc4a6e2aebc86685f9aa18a2ee5bcd50c11aa669deb0aba027a67cc35ac5accf3bc729821caab8b5890ac260430466aca5b4d506689b14630c5b9aa1de678e71c27e860585052b029e9d2ada761650bc996ba90b13d2ea678b73ac27a2e6ba9d6354a31d21a21de5399a0c533c5d4d517a38432ce90bf0a73bccd3f44445cd6b0678b1222758589de6687e862cb097333cc11da1ca584b14f42da32ab9b3e6a85ad732fe1111aae89956c4c497960c31435233c8897967cc11113342ca33cc13f4334d507d6c5755753f)))
(br 135
(br 163
(k 8 15 0x60b2a0ca98a73a72bc860830c5898225433c5acc14bce50ef1d690839c910d5394354729821ca4bce16141826a8cf3356105ccc3584c2a7a25e1ce4bc6a830e6aab651a721c65847599ab685786896233c0e74e4aba2628cc1873a426285885c55b28c56caf048a26485611135b4d5071ab63accd5742b66281962d653982758bc9c6179304538b13945b4d10a70a738ccd33c39c2c2609d61821f4989ca2c22c23adad334c30b10b73347e89d3842741d66087582c561304989ca1961d63bcc1334c304c98a1d666829c9916e182204cb394cf0b09961315ccb096e70b2a2da2daab85e56d19aad8e12f42bc5187199a1ca3bc28cfb089335610bd162c283bd613045846555b30ab9828c890ef3056d35575)
(k 8 15 0xcd06285f877a426a8394cf2ee66ac23a53b16b0ef5dd390cf3060ed35438a18a76b067383b4e75dc2dc16e69847976304d55ad3907dac25e4b88bbaba594528b08e1099304748ae96d355c51da16e14a28cd519e1aa334bb17a2425943a55d2c45b4b0982b587482ece95ac738574d53b5394ed5b0ed0d50eb2dd6b0bb98a738758caaf2c1876a7a2ba17e7699e13d3b4c983b56d2f2bb8cf4bc32a67a621c23b5370d519e1ca1ae6796e06b99e5b8e15e4384a714a3765b56b17906297eb693d3b53b55c18261824c38ca53f49d99e1960cd384654e533c394c34bc1d2d98b739d49))
(br 125
(br 174
(k 7 12 0x1463f432c728d10518b14ec0d2baa8e609860b112e56cc50ada72688244c5058b2a7281a595304b289c8b09ca3f46091a6196e05faee16e28cc14ec1852c4970f70fd2f6ba89505b922588ba94660a8e28e28e30c9d94614644cb7147060a8e5b8cfa765896b56c2fe5dc930e31eea38a38a39c663d7519f5ad3f35451cc186a54727a1aa9dad612a17e2b69098a16d60cd54e4ed)
(br 173
(k 7 12 0x6286a9761c6588bd14ae28c985286a8529fac1b8a6185c4e51fa13d6bc9c87e86a8ba91e9cb3e5fd8319f27a242b797f4ecbb96e33e33e9c88989cb061deba9861dea18baa7e1fa182394614b730d3d5ac5ac9089d8b68c095ec1a72286b889c8618b73053d3b41469c872a261aa072b3eb09850d55b5390e3186609622c29e86b86a94632c6183846aafe3f433e5893a0eb3949f2dc30c588b7304304bd5d547)
(k 8 15 0x9ea8e4e43145bc5d4c55dc5dc394ba96e6a87286b8e50fd1466a98227631eb1b0a1c2162628bd17330ceb51c13b5fc930c517724c6a82c4d112f3158f39c1aa588cb0911ae60a8e1fa5e86a8fd18a25e589753853f58431e1aab0a861621a2c28eb1fa1aa2f5750d52c660a8eb682dc708c517a09151c51cc1355610519931c2072a766a9623045eac25e49e97505eac25b5474fd6b050cbd82954328cd53041c65d473a86384fd59416539c294d53f4186b08d539416d2ad470b1a8e618728d52dcc10d52ea0c551d6138549)))
(br 155
(k 8 13 0x2ca27642c3f4e70748c13342ca608eb5d4c35241392043a49342c9d83147e8e91aad985fd3f63ce709330c62cb981a29f9ce3558f2f62fe2eac5aee0e96253b2dc3a4ed5741a6272146689ce5b860d392ea6186b8d32e216ec189ea760e91aa5b8c50b75e4618d139dc51790e9574ed56c0b73555d0538ed34c7787697ec181daaea76c782f2629d61d60c53acb15742ec2c4b74c43acd139c56c5942feaeb1e5d4eb15d1aa2ba628d139c3a4759820d156cd342d57)
(k 8 17 0xb727e44455d0b13927eb58ab99e15b2dc33c33c3a53f1c24fad61435acab13d2d6859162724fcd109cab6524c30e912156c2dd572864f4ed0fd0c54e4748e51c217a27e55c9898a4c858cfd27a4e428c51cb756cc30bc84ca426284c81d6c9a8e618524bf2b65b9caca82ad472422eaa18ba82dd955844fcadada9c9a227227e38d110ad93f18a355832ca27ebb96e0e316e9fb1eae85b45b55b0bf5e53915b0c1afe3a53f27aae9da1fa4f45dd39055a862dc978558688d551c50cb725e908fd14712e9c93d07284898a4c8fd0bf3453f5840d551c3acc5585490c485ba8eb09430d52f6112518bd85198667d474e4314264bd3f45b4ed56c0c53f5492b6b284e481062a727689fa2208f1fa62856cbf95e6aa8e0eb4ec988524d518aad85f8589c635c2c4c54fcb715b17719f56d3916e2b618d4e58319f5d53f3455d61ce7))))))
(br 60
(br 125
(br 115
(k 8 14 0x50c9c9722721fa5c9ca19519558539051d954e5750aeb0a50c4ecad890a8651d612dc5b4162ae851cb161451c27e50cb17156d11428eb080ee5b962ad95d6542da58aca034a469f8992725f9fa2be2c29f89faca9798a25e3f4e11832c22c2a485d55b286176306598b7122a4848ac2728585752ca2c218f38d3f5743069dab616656d4909350c28c1364b96216e638c19752e5473f461458cb99754fc51cc7862b06ae89fabe14767cc18a3aea57d5b4e4d5)
(br 118
(k 7 10 0x42a7a33e4f53904ed812e25b543272b185b5390b68b757cc151c32ca18519aa1aa2e438d7905bae62e6628e35b5390c09829eab628e13aba8a381466aa8e5dd7530451c4fd5f30616eada7213f32c3144298216e6a93b5ad5d)
(br 106
(k 8 14 0xb591316b28e44d6117f60c5745acbaab62f6a185b86a56548c56c44b2a06d2c5810b72444bca552450c2fc599261a617e48ad651c30a56c912dd6139457460d5b286147575751435c456c9d8ad8e318ea3ada2ca60c6a5752daa48588c71660c55d4b713f2fd613f40ef60c51ab61ee56d6103dd612beae8b19730b756d751751752dc978f70b3156778c75b5471654dc56cc08cf8fd5b431e1eea39c609f0932fc911469d8bab26b0a7e033e31581244638fd65427c5baeab085d4b71eeb2a860bd926d48ba9652c2918ae961071a8eba92f65457d81035daf0d738d4732648d6d0979c652831d6509118e5ed610a193b595930c71faaf848a462be60d5b2dd493040a538d6d16d604b18c18af9475d430ab58cfabe08f38d836055b13b0c12b661c182caada33eba8b6b0aa382dacfa7e33eadabe2da56cc2ad6b082dd3b16d1611c6ad8cdb0aa385853f2b6b595f57539)
(k 5 7 0x2d65d42ea4ea7a13d5754732c1962dce517525e62ac213d13d5d4cb0d72e4fd))))
(br 145
(br 118
(k 6 8 0x1969f94714755cc15b43a413e60aea9e85f8b98d3157394c10bf2e630a4ed5b1a94dcd5090a8e658214c14f55d)
(br 174
(br 114
(k 7 13 0x55d7f1575dcb58a497344418a19e5f9fa4446587e86b8bf55c4898213317f524bf3546542fd7f2d62925cd113359f15b03bdbb4442fd7f52427ed88fd0d71aa9982ecbf55d730fd1aac2b062f26a416eab9951572e617b55cbf30a6aa6e56c2dd310bf4cca383043059560c1f426cb989997e669a93545ed655257509917b304714659653f53d)
(k 8 14 0x2745d93622c4fc9b93b0594b126c5f9167e8488989fa4c8b9056c9514e4dcc70538cf2222dcb092a668ba9962c228e6598a70832ce134c2642c2629c26b82dcccae63066c5850ccab62fc22d730b74dc2fcc296d4ece709b0abb065f82fcb70b74857352426e9d947157525a91472763844fc6599ab09aa0c12541732d65848b4fc19b2dabab5208b4856151c56cb69110bf5ac6ed614ecd505895e27661451c5fd496a4b98a38dda765d5613542fcb099e628658c19aa70856c376a395b5d466cc197b17ea496b059a8e4fd7f1495cc51c5ad33584d509f0629fa5886a45fada5cca4961354cf334ef))
(k 8 17 0x55c2be55c6297e758d30c11ca294cb0b999651c51ce53f45d4ef15729251c55c2c5471652dcc539c708709d216238405898a254eb33cc158435c2fc7799e0eb1ceb09574842ae56ce73f4584d50d53a45e44fd751622ea1955d458af2a4867a7a7293206093b28eb086798355ceb09baae111655611de668529d20cd5849e9c25382dc6b8304659ca0d7294e94f458433d3d3bc5849e932ad95706a9615b4ba8b0a7a5953f5ac384b0872861cba9aa19a70ac2a38668d55b41d2b6abe1ca3345bab61751d26a86a99a032cd55d45faae5c4e552533)))
(br 155
(k 7 14 0x2c466a222b6216ab95f2dc20416e6285b9fa588e910a254e710b2941652ae7393918214a728e95e463cd52642762f25d50b55c32a85885acaa496329c55ca4a66073aeaad95f0c14f4c29713b418a63ce7031cfd39cb10c713f2ee749c21a92be334930935dc5dd3b3544ec7086a9a62166b826c5f85cd951167e98a4e455ce117217556cc28cfa7e6a9ce1aa15f35577177182469d25b8c2856c9f98a738ad9aa1a94e45fcd55dc56d3b3b55d)
(br 115
(k 8 16 0x1490e151c4bc4c8caa721492642c2caa8e4e4b731427e2c48b04c98a22c81177183183524bb8c1a72ad87b8888a333e3f583055966d9a7e5b82fe718b74fd8f5740b755cad9433142dce50c557418356cc0a725c43069c957574d53b455c978fd0a398a27251cc29ca5889509c98a4c86a91313f68c4fd7311127e1fa5bb165fc4ec9faee1ca31451cd56155d0c50b698a38d391132e49e86a86a972ad9daaf82dc7e98a0fd3154712a0bb1627082c2a48c2b52489aa0d52dcb913915b584c50b715b19e272584c52fe37af60d551d2109fa220b311e5899e08f2bc598ab136628bf0b307d1669f8ba98356c5f8d71311166296e16e56cb93f55d02929790207eaca9f9490aea7eb08caa725b8b995b1662b6b088995626d472861229898a28618a2c2598a3122a39aa3a4990a198a18aad95d15d0915b4d53b587)
(k 8 15 0x19e44419f4fccd5ac19eb5872aae1aa9c85fa7e5b856cabb061432ac5b89f93eb586a8b5aae679162d6090aeeae85bab69c93d17750ced0c11d2276888d513b55c4ecb718b27e6145249d8b70cf55d792424584fc4855b22d6b0c10d52eaad93b27e4f4ed05b98a1d630e7194a3a46a8394444cd09fa721a74fd4935419a718b589daae7299e37aba2d60589ca888d503f46ab162e69caba6789c9d6d789eb0a0bc90a3342556b3ac216b598a33e33eae9aa9f9160d50978d51d63156d4e4272b6aeeab85ac65ae62da75a7e1729e9da16d4ed332fd5f)))))
(br 40
(br 145
(br 144
(k 7 15 0x2ea0c12fc658609de39c688ed5740ef2556b5841aa3b5574dc19a2953d1d2ad93316d0cd5840cf304ef1ce3b55d069cef584d50c319e35c354749a61aa76ab69d8778aea7a12a334628e70ab1ce2ba6097535432c254c13ad6151c3045285d4b997f57458451cab1a6c39aa2c2196629d62ea187264d539c17e30ca51612be5d4d53a549)
(br 96
(k 8 14 0x2ae3a53715d4fca3830c55c589831d2b984597e72a9217e6b42c56510a2543a4a50e535d3d08d2e61969e89e841a922c22353f28e6b8574a48428a55e42956d0cf19a19e458b75cd3f1832baab8ae96b2be2953d2765f8ae868aae9b9d62ca186186b2a7a19e2eaa38a39aa14e3544ca7eb08cf86ab06156ba9370ab1612c42fcd54fc6393d57461c4445d4d51835cc51d7f57430d5b1952bab0a9277828c5cc51a8e4dd7517526e2aeb697e3a46045d4854f4ed)
(k 8 15 0x12a3542543f4c52743f4b993115d56c2553d0850893556d15d1de355650c304497e5b8b11d2b099a19a4c43358927a132a48448d1132b28575a92c4e50595491d22ca5f98527a728a4983032d9f1a6d497955c17e658d55ac2542fccd44426442a7aae82cc6589f861b2a32a9e9ad3ac749651aa1467799ab081863849515d18662b4218abc873aca0eb1de384950cd3156115b2da17eb09aa7e92209b0a318e779aa0c55d460c589c24e93d0b89650bf4442ba2fd49149594d560c2546a8bf1312c5751d21d29e9ca0b287389b17eae98ac1858aea2ea0ef244b6aba6a85d55d38430c52a7a3a4fd05d5475b43a468ae213b56d650a398356cb98594fd4dc3f43f53708951d755749e99acc89e84f56114a708a48294c31963b53d3944ec7297535581)))
(br 155
(k 8 13 0x68b2a0eb5d418276a7a5c41fabcacaaf84ed430e74e56316310b30430eb287498672830d653540c13a4c357d4906aaca50c3a53d0618d31cebc84a8e50c33b43b4e70c2b423b4d55d53956c19357cd50d32be7084b86094e32669869af23450b1da0e15953b15b1a21a2758ed1754c4e755c1daba82767084c89e9ca18a708d139cb707395b1825b99b3b41daad9aaab84c8cc9ca3522fecc9a124430c468ed30421630d95091354cd3a42ac638d505b9aa728e10ba921314638ba921354459ce7e8618b9072986608728c13b4654769a216e186316af985684c785bb126a4d54e55d)
(br 135
(br 163
(k 8 15 0x688e12742c2ca9313940eb2dd613345b4d50a718a2544f411a618cd0c31f561394778c397938c1deb09711615d4d516d3b4c1038d953f49e97905b8cb394394c50654c330e728e330432a6199ab0872866ab61867e8628e132c614b08d0ab66aaba488628768d12743147e92212a608655492e21fa4f44f4cb574e503955b574306ae9222ea609aa11225452838d6d354cd6645243b4658255753555d13d304254254c51de1de5d4c39aa30e30eb99c6b0a420e30e3254769821ce6886655d3120c15d451ada2eac28baae630e1c660975584d50e31862666a8ed29539)
(k 8 13 0x3542946a91610a1da4a8cf34c4e8354ca9813b4c10b914a19e7685cced2dc738768244e91a25b8bb8b739c2dc18e5babac18b6abe16e1d2698ef5acd556c166688b90cd182678ae92625e1caaf8394d139cb70658d70cb3ad5f30c182c095b2be574ed0688ed55c61d5f2953d16116b1dac597f0e11dabc8768628e119a354ef574584768618cf5753d05d8d35ac27a6b99e0b7264e70478d55745856538465c5fd8527a26ced56d3b07599e18614e5b83052f12f16130cb72c4e51d22761caaf8ae9211fa7384e8e526230467a5e6284bca70af96517e728b99654bcc31d252858474aba2749787292f5d4528fd38549))
(br 115
(br 195
(k 7 12 0xcc85fcd50cfa7e31e6a86aa8eb09221a21a2cf8af9612b6132bd8574bb1b456cb09466a8574d5635390a4965664c1857c6d2b6cf82cc50d772b6bd8922b627eb08ad97b524a1922286147244a193d302b09d62ba27eb08488d5524a1b1a7282e4524c51493549904fca318328e5897535427e6a97e2725c84c8910b72fcc55742b65849d0478b72c451cb9394162ad848a92629867e851cd10aea8e122b09aa2c20fd3ac69a92628688d550d21)
(k 8 15 0x3954918551c9e8ada722ea13956d4709cab69f89ca7a688428a39fa1a29c87e8b92557919b2924f455c5c8c5ada2264897e27a3445f97730abf87089116d354e357438c9e89ea2656ced03955f2dc6893f0e5242a381aab686aaea68a7224218a1666a9a228e4884a9fa25e51cad939139139584d139595072848975355393b41622e41ae70a8e7e85244c4ca9327e98a4e57913f091091524d504ab0609516228d834fcfd13f5840d50d560c910d52153f3a406a9facca7eba8c1856d832dd571991fa9e921085099199342489a93546a49d0638e52dcb106ab521a1354b72e53957573))
(k 8 16 0x4fc2456b0b5922484b70b755c3a460a7a0bf1626a8950d512a6089d1ca9c855cad96e19f2ae6a8e127a2ae4fccf286b58ae9570bf5ad0b22c42cd109c87096ead83a55b524c304896e2744f4a1956768748e10e918b2dc3547b8489ca458ab8913842c4558b738d5d13d34413f5ccb31731ae33ead89d8cfa7e6a9161c268ad616e3a49c84789b4ecc30950914fc9d8ab27a7684858b0d52da0e51aab996114a1d608d0cca4267c853044e9dab6a72ab8678eb2f21224c8628489ca3525b4d55741ca274c318252a9202445c9ca12a66986344eb18219a19a608b933c1ca5c9da1d261cb58d11da52876b0a9e8132528b09aad183f49c93216e3548886a996ae8758e53445b4d48cd05299a9ead6c5835471ada768768a50a4aba3b4306ae8ed72cb71794bc08b3546799a3b56b5cd3f2fd5f)))))
(br 174
(br 106
(k 8 16 0x15f19b4dc5853b0d09822fe9196d5245cc5cd772fe5b45b56b4fc27e43c7d8688c548c911122cc4fc598fb4e43ec5fce330405196b7453f0b72725cae65b426444923182a497e1392e42e4c10e53b2ca8719c24ab0627e0a35cc2256d4e45fc5ac519f65ccc11394dcf70598584af244584c151c584ad9575242bc728698b095e3955b1823dd3944c5249d8578e51469f834242972057972ad93f245393a4584bf8b5843c48c913bc71a8e12269ab60ed34d730c11772c269aae4cc30430d5b4dc0912bc748e75844d84da6e2ae246305612fc718ad9376153b0584ef48c48d5b34216148cc152521)
(k 8 14 0xd34441a6b59da2be679820eb33c698e72e43b4739d20b11d2659c21da584584b704c9ce1325ba721ce888e13444f49f8fd0b595733c6189fa226083f4b13856503f45b95733c699721212e4e910b1ee2466787d9233bc246779a60b930ce90cf38cc10af38495055cd33b455ccf0ed1990913ac60aae5b830490a8e55ccb04fcb707596e34d2124460ac208b30c182908909a628c1a4bf3b448434ced17e778898b933c4fc2458309d1952dac197e13213a5ba262c21a6b697315e909ce9c98a3921fa4449103b5571a4489821829c888a620c1654445311610b73f44c826cc330416ea4a22489392c43f4888589824e49502fd231f66083f460922292888e1262588caa72c18182b095751c5ccaf947444654d48b14e513099a727b84dc910b10b730cc13a4e5))
(br 156
(k 7 13 0xd4839c910911ce9082428798234c132909ce6a8d09d21824a8738979f672b2a1831daad87d8a55ac29476ac607d9621ca6089518acaac2c08c38b0b025aca3b0a19956cb08618fb09789f97eaf9da15b186688e91ae3323b4cf43ca50304cf43c10a2be25e65982769f635c182769a624244c5f8fb3ac23c7684e9a2654e73141a214a7690a0bf2155f0f73d23682ae879da2c27d95f0fb3dcc13556d)
(br 144
(k 7 14 0x182ab8e90fb50caf83156d1aaa4828e30e489aac28951472da62875861cb739c15730e4c8af1a62a851d87244d512a075a46a3957305955842540e3304951a2b09850a499633ca54f43f4304294919aaa48b58cb1a6344524d51c6ad84dce755d65)
(br 126
(k 6 13 0xab8b984fd8356c3ec73a86b29850c116b2440489862fcab8a73959f2c467c951953a5610ca98238414aab833d6b052a463ecc356d810678af986528e15953d0b29822ca7087d89935549)
(k 8 19 0x4fc27a778629da6981c6ab9634f4a4a1e0e957c34d4930c3a43a4618ed4f49f8778e95843b5570529d23554948c525370b593d56c595430d55242fc2864fcd54bc9eac213d56caf9da7d814e898910b9b3e9f8b5812229ccb43d63062cfb2e648a7e979330978d53ed3b0489cea1ac20608912c5611d2ad822448887982b0b0218221eb0aae28658c30456d233a444c244c10b9a7e266c3a5e3a5610a755d49029d2f1624fc63c186898e70e721e58a8e28eaf874ad64cc3a53b2441ad3ed3f605616142d69782451329444cd112f60c6089f9136b40c13ed432927b868868a7e222a497e22220444829d3132a584264d512419f4fca19aac08524c30fb2d630d7b1d629287957304951490b9a5e5b843c48961524c12ae1cea181cec992330c6896b2ae50d110c10c518630491264b1594e50a49863b4384748990e712f3841622645f8e92459505bb2ac0ac232a605713949d)))))))))
(br 80
(br 186
(br 230
(br 145
(k 7 13 0x17a32a19ac49993541facc9c22ba738ed06a8c13bd330cd0e12a618a73866466a7e6aabab98b98a9065829ccb38477b2a668385953a430c3bccf1d2608ed1bb0f0b76249990ef16660866ac61d20aa564ef484d552419a19a7e8ad996a38c12ae98832c74abe2be708ed15f1f66a86a8708c08e1354fd19a3055d1a90c11813855d5ac0cab02709fa1830b3624cc9fa484d51821aa304ed56d3d)
(br 135
(k 7 15 0x2b21710c718a2759957430e718bd4841aaae99aad8ab8719fa1faada620cb1c633c758e74c57351c48432c738c33f46546199a16e60a9219a304758e906699e16ead8c13553d061aa65742f55907398a2f55b193159614ad96b0acab61a6448a995b2b2c28f22b6609aa9c8a48304af857cc156cd54f4ed)
(k 8 15 0x57464d132b624276a7a47cc2875afe2fe272ad850d592be56c2b29094628e524a99fa1833f4c595b0a32746152157463433d213b43f4a19d6c39ce0cb30c9982f4eb1d2b58cd2b22220ef2426a8e918d3856b1492b22dc9e93130cd3060856d53524d32b27689082b6a493f18ac19532b238ac7aba0fd56ca9862a2251c2f55930c354ad8e126226262b2a18a484ed39d73018a73a7e27eb581fa6a84e9c23159b51d5d09e86a96ec19770b70ef30c6aad617a11e32ce118a0873f4d551c274ed56c1aa286b9b1e1c631d470538af3f4c79c23b5630c50c50c31aac295b4e5590d51c21c2ad95913d51c9c84f4d51da6097f30a0c117a658d31c6272738ed1c25657357cfb)))
(br 220
(br 118
(k 7 12 0x57c30543097a1e2be6586099e31e62a8e0b59a633d574f43126783848534c2e63498a2ae9b85dccf15735435455d371f466cc198918610abb8d55b4c1524ac8698c1274292698af8ada926a83a86d5644280e73ac6795b214b998512f1b55931521)
(k 8 14 0x57cd52b62e42fc6aab22f47087094e15b1d4ac8ad89cabe564d530c352a49472ae57d33061a722b250c4e55b3549ead615333c7085e86a8e91d69c8b68d5304304cd1c2b586285686a8e917a2aa420e74e49d0313343acc130c2f431c609aa384fb0d54cc4507491111133ccd0cd2744f4524a90ea0652a4ad3841d66786192139c3bccd1c26283acc53f42ac246b684598a678c33042a60aa90a924f44dd590c10cd4dc9cab627e4e448d3d21eb582da60aa655c3049b891a42a4a662b61e47e9f66ab2a0564c3335370619a94dc9e9c226612130ca98a48619de60a6e27256d6b35419e8786a93730d7306a89b98e32ce91373844f4eb57c3ac4cc3856b32c4dc4dce130c384334909862f4e91731c26785252109b99a709aa099860986b6aa6186565470c106a9821aa90986a49de9189e8524c12726a857cfd384fb06a9f621e33d870fb5ccaf9c61fa1f6638cf059ab256cd539c7d))
(br 240
(br 175
(k 8 16 0x759a94fca385f8d0ae6312d4a6e59c38c6bc62573072d335cc304fb2d656d991c61f64cc7195d685470e91fa15d5cceb1c61ce354fb1da9fada0749d69b96d2b64fd59016b564608e918ad0ae64ddb518159cad8cc9af0c130238dc51596d56d16d6741aa2f4b69c62f63ec9b9ce1867485e9d6d4a720c16243541aa618d1abac499a18639c354608fd3a2ae831cbd87d354354c317a66b420674678c15ecb59231a16255d35419a304d51ce26e758fd30c3540fa6a9827db521727686a4575a11244e8fa8ed1e43b4a93853d)
(br 155
(k 7 14 0x15b074ab627a709492dc3169e8748c18c499a6aa9256c3b4574e155d230c315b3843a409b66ccd355235642aeaeb1e13956c524fb0429f632e30d21564314ed15b091b121a6c7aae18a9c85bd2135431e638cb9aa7eaba7380a33f4d53bc354e91da2ba7386a9860ef1869199a1a630ce119d56c186709d61da14634c3bcbf0ef23e618624ab3dcd530553)
(br 185
(k 8 17 0x5b59939c655a931430c739d234c6789e9a93843327e9a92426a86a9952ba2bacc9591894f4cd0cd1c26a59d0b6959484ed0ca8ca9333356d02dc7086a9ce9f9faae8188574d53353d15d2b251ca98a398a4e84fd5d21439c4299519510a9e8a19da5480c70cf5ed5d2d63ecd52145e8ae8acb1e58cc50e9275396840ea5e8d30b699e0ea699da16d6d4ca8428ae966d483e9fa6a8429c217a19e4fc28e77a466a99a44825e54ccf3b433d6b0e33ec43cc30b59de1f6718b18b6a1e314ed17e6a8314cb042996778cd0ef0ef3122cc7da926a865854cbf33ceb0c33a52316b1862dc30cfb1573b4d33043045e830c66dc51f42a59519538aae9c20e896ec18878fb51c4fc67860a1e1865fad606093e33dbb13a18243b3663ceb15b2c616330ca90e15743f4c539d31)
(br 195
(k 7 14 0x9099e3ad47060cfd39d3f0d55ad5d14954c1867084e9a318a738cf56c4841215ecd518a18a4e9ce33559073aba564a997e2d6634d30b5ab615b624d09b51af6a4ce8b6a3e4c465cada7aa38d0871ab6a9876a9287835218951cd49aaaeada59c2244dab654c354c68890d52b43549b5243ec3a5670fd0853a55b4f523)
(k 8 15 0x15b1576253d1575245252f14954cc7858ca9b2a56c304ad9f60adbea225970eb2b6c198f34eae93351c51c65c3558303b59756d8918b3126fc335a954d4901aa668e95249fb12684ca98f59c59cc18355331332fd530d50dd9961aa7d95b26c3548951c3543f4e71da9fada0659f6a39954c4354575670d558c384748ed56d3d48c18f2fedda8e65c5f967039d6d2b2dd99756c1d63842f6779aaae86ec909aa56d330a32fe2a6778708c556c10a6087093a659daa48655474c428e6583a4ca9863b55b0e11aab385f95b15b32d6b4f459c1cea18718c72f6a3ac60c539c304ed031d6d16d48d470b1982a487ea7e6a89e93f3855d19719739c65ce10eb1c218673a7a38d5b06aa72ac9f618639c76838d6d29229260aa612133d2f1890e356c37aa49a165cda9a933a47c3ac56ce71da38c48c719a1354304cf5b547062a8e2f451c5e98265531067aba30c7d8ed4f419ea39530e756d3943d9b)))))
(br 155
(k 7 15 0x2a6444c30bd3ac4e4314ac9f62f4246908fd654ae9ce0cca46668eb18219a4a8751621865b8638c339c4f4bd3a4484609590c1314ed1592222a4768564cd2222624f49d65466466aba2ba7e9c219b0f656cc30444ef524769632be55cc10c12b23084ccc1214724918518a9a6655cc15744f44f589352524fd03edd9352ac8a99829c891857cb3246d585784d92e3059b1892b2ad856c9195e304ed484d5)
(br 175
(k 7 12 0x6645cb0a5fc6647eace1233ec19e75ad63b4266ae9a915b30c76aa63121b7305a907d9335cc76b321ce3a46a8d49993b5851331f671a8eb686685b55d1213b54756456c34c739d20b36a4b68b99ee39c7d9aa16d6a430462ae67586a86ab521aa608bd38d390b90e908a1d5a9095162668272758e930c30475ad61c67d97a0976a425c6a585484674d499a4e4d081bc4d9c6609aa189724548794a9684e11213b53d)
(br 185
(k 8 16 0x1492b258c484a9983091a4260ddb6dc5643b4b5aa6dd86ed87266272caba60ed0c751c9cab66a42d65c8b5adaa994906096d262b58669311f65ac61060a622e4990c13b58915357418568539565c515d30a306d496b1a951c242d486a8c54e5591471fd4c5a166415d54c98b4215d68470b060d55b4d09496541863ecd18cd665591590c1264564fb14968c182618b19f61844e8ab9fa2a69c8608d54859526618276b520bd4c4304305f10c14c5950a9b52524305312645b4ed625d515b15b654a49570639633ec2c661b2a4cd470685bb65553061ccd30cca8fb56455cb18950ab9aa6095913a7684c4ccb06614d08d0aa6aeb921da1daa487d9a12c6246aba8e24252460aa6087ada2c67d92151c33490a92292a98609daca8a3848595525871232b617eaba660629da61d2156451c9f890a7a152d0843d4766498866ab2b58d098327a524ac953575d1)
(br 195
(k 7 15 0x314668c119e043a726a8e30a90bd33ce728c39ceb0fb6349985247d9533842ba598524b728e7d8c135439cc53f439cac8b3a9254cbf05b34c0cf50c5754714354ce716b34d210575a14f42dc76a925641aa1462cd5b0d53a4cd0892627e84f4ad9aa908c151c56c54da93422b633d594e50f074860aba3426aa7a1890d54f55d1895b5470d527e56d592a60709d2668609aa15b65ca90ef2b63a52152523)
(br 205
(k 8 17 0x59c98860a9256c5259715b2d6392b3a7a2ce2a618632e54a924f5951532aedf8668e11823b44fc9e9aaae89ead615b54c2a5494cdd113d2922ae176b38b3aa6292ad8b3a7e28e9893d6543847e9990eb3340b61eccd35435475982ae8ae8bfaae0cf5256714956da30ef077ab6a98ab97e9985f93f27ab5b7627a1faae81aa7eaba7396b0bf3a42daab9dab18b89a915b51c0b690a609da3a4618619aaa48ada6690831c7eac61963549c86246ed991c6b697f51d5d06595212e2e4628a393f2f451ce13f49093956c3b4314c118618231cd50a938549073a723846aab27d8354bf16d38c654618e91ce19a7086246298276a9230a3120e354da93420669aae8b320e323ea99853421aacc982b68908cd18219e76a92090985714deaba684e485ad85664575bf15d65438cfb0d53b55b51c30c7d86a971574484ed3429e8a38d084854735467ab62b6655530d516b56d594e50f)
(k 8 13 0x3b56d0e72a63841825bb2a153304979daa48ad92f3069e8aea721861aa58cfb16d2b6768dd8d099d33e3e667d9556c685630cd2da4f58330a185354274e11633359957454d3351c1d23555b0768e956d890d558c1fac19994fc1a11aa99899b52b6aa6153306b699727a3323b41aa334ef1c23b55d56c332aeafe18e1aa5b8c10ad32cfb51c5fc5755b55c19e608cb0c131421ce11d21863327091133430417e60a666a8658659da3a46547647d3552152523)))))))))
(br 194
(br 220
(k 7 12 0x5ac57c30c604caa66a99fab68b5a420d316b43c738b69f6ad9534e40aab592f0d50f218a7d86a89b8bd973654734fb245d54e418739d391b44e45383325eda1354fb0d53b485026e909863ecd506aa72428ed6341ce9c8e927559)
(br 250
(k 8 15 0x35460830ee4a7a634b195b2a67e834c738b39f6ad8528a38e324657c0b37255b2be7d9aa2a660ceb0bd1aa15b3559539c294e93f44e474a422bec6ada30e06a98618a7d92210f26e2c67d9aa1ce628aa1f63686a90f0da315874e45ac97826433e58da1354fb0fb132315871d29c90a0e74e49d0c3a6e1871673ecb59aa9cb1aac8708638c1051ccb3f4e11da04f982768699c27490a39224657c99947664304675990c1b32d39fa0b39331d248b321676656d0b19d25cad615e246a3afe33215e4cd211824dc3f56d07eb925c8e49c2c482d6af83ed3f6845792215e26e15e9f922bfab215b2feca8e0874b4216e5cae618b664654d0b0e878b59a126628e5c8b19227d8655a116e9b82ceb9885a6e578458dd96326e48b4210a3422b9f61ce4cab21ce1832bcb589dab2878b59f621e5cd335b5393555d)
(k 7 15 0xef5ad3b0d54bc61c314fb0910ca3147d81aa8798618a7d8aa1b430c9d5cd3903858308fa8e908c1090ab64893935469c51cacafe5ac61d3931401e5831eee89aa9f9810d51d27085acd51d2ac8b5874874ab29caa64cd735743f53112130230571)))
(br 202
(br 106
(br 174
(k 8 14 0x4e416ead922484272ab8a489c93d6845ad3f2445cd2134c2e627ac5ad60915257f16b2662b6d0a727d89c89caee2ce62cb992e1c9624cc834c63b822bd3956c1229cb42878ac9672423065dc2fd6d1f662c4ecc4ace2ae1c2669211573054918b2661223342fcc15257f6ec4fc66848a921333bcc1242b98c496b4f52303b4c10c159d891fa1bb48cbbafe4e4b89590b9a72d0a6e272272d08b99821822ce5fdaf4dc39c2e6519f60cd5cd8d17316b2ce314fb3f43f5374fc4fc5f8b39574dc4dd7f1a95b44fcb59332ae54d7319d31219e3b56b0af5fd3d48de1)
(k 8 14 0xadb7a2463ed491632ae1f61ceb88c356c28e918b19f639d6d3f455ca9b1a1235b45b46189f8a385ed592c6a48524ef5b45653d30d2316d18687b321a62b23bd2304f5235642bd370b39632fe2fe77a46a4986057a9291a66c699a2921363aa608c6aee9b90f0c6afe55caca4639ac0848c60baa14a66848ca5634acae617f524b59574f435e64dcd5c5211731575b43aa3f56d56c21e5b5870b1b7a3424896d3ec754d0848b26b9ab2056d7330d594dd39))
(k 8 15 0x918ed19e1d2196384778245493a5230888e929cb9874986cc80913a4c3665370a49862da1d2a48ef625213343a5810c310b16d30ccd163384fd0748a48aa1de66b124f42da2a8538b69866693d6641862aecc99ab88484b89373ac5b4e91c67e8155491c61c631c7e8cf4f5813045b474a720a538433418614ac499a2658d0618a5484c1302a4939030c31d2314a74891a22669810e96349cab20cf1a638cc10c31ce18e709fa0cd4fd112721a64dc609d22e619e7788899a38c7687e9893840b73850f1772b65cce71732b65dcd0a6e304e97d55d2541da6084c8e719e19691ab239ab881d63b4c15b4335596645c4acb021d6262604e73f419e7581864889d564e74e41da2aeb998213755cad09baae4fd9d1471734fd7f0e70e733c4dceb4e42422fce72ce334fd574c5))
(br 106
(br 174
(br 250
(k 8 15 0xbb9225fdd11233359d05ddc1246ceadaa482d6c697f2e6918ce8cead633abfa7e24215e9b8a49376349caee33a57c57adaac85b53b15f2fe6754716b4f45dd8d26eb88b387d9232beb58488fd5b4246668b98b9ad62d6af96d244384b68cd3f53f16755c2bc8f96d51c5b460a662ae2ae2fe488fd57c244e730e2da564fb0cd48d49067b3627eb589116d565396647343056d0b3abe4dc9199a2725c8485bd06930431659d5f15b48c48d3733457c2be9c8cd246588af9823a4e4adae28e28cc99a70b1204917713f54ca48c3a8e4884cc63abe48cc14443341225fa7e3043043a4914f56b16d069cb592ab996d60c0b7254e159c1de9190f3345ccb896b1821f53d3f42446088537a1875cc5dcc18cf59d594e5a1)
(br 240
(k 8 13 0x3a2ce8abab213d3f463cc16a43f4ceb021fa5cc3346089f93727a48b3ad080e92bda1182bd9834e433a9189f9235b43349f8c10c119a91a922ae246b39a14dd890cd98f664c089e8af93d26e7e88895328e4f4c10afa7a2b2b98c14e5a10d0a9251c242d7aae073af65cda11af5b5391735accf05cde91facc8518b9ad62ce60cfd684c082fecc9d12245b4bfab2c6a7e2923365acc7ace37a9e9832b20c39993bccd27ad09210bf1832e65acef24227eb393d305236d4382c48e0ada5cc55d810cd18127a60860a8e27a305390fd0fd305376842dac49810bf68473859d3d43c68456460a725257333c19d4dca32da3b23059905ad732445cd6d19ad084896d33a605d51890e119a5b5a10cd664fd16d1fa76426eec99a2d63f4b6838cb9abe66b42c6a7e14716b4fdbb26e2b460d49060d492b25f9375fc664c496b07dad6d0a7a3120de33cbf29227a684e159c2ce4f44fccd2b254ca4b424dd7348dc5)
(k 7 12 0x2e6525a13b20b5922d089cb121c619a4f5d11a1385991a16055b056d6b2e62b2bf9221a1384fd048ae6668d098d6053f0bf9c60d338d731392924f4fb1ee6086a43f5a131235260a92292625813162ee182485890cd60c55d8156c1f65647eb426a4c099d2aeb9baa266332605490b996b244524fd272d08c09a1272c581eeb5a7e352a4939304244684fd1824e4aba7a2ee4fc4f5235fdb5)))
(k 8 13 0xaf48c26e6687497f48cc31371ce2be1de91891335871da2ce4fcb19f6186186918b3a6614a76a42a483ed496042d63ec55077ad62465dd871da908448fb14a1f69f9232445243a47ba6e2beb599aac861d490b995f4fd6b0a495748d3312309f97e748b99ee24657ca498614730d8766421e57ce91ee21e998af9862b227eaf8b98519c6ad9f69c8794de9d5154c6b0216743caf8b19332be71859c978f70c79f6718aac083dd6b334c113316b51c51d231230b35ad7318f28e2b6af8afb365cce30e361c2a6919863062fc38c524bf59cfb19f2c657ce73f56d18719a3f456c4e4fb03055b2aede9da1f61f6ad9fa2466d56b604246484488fd524c38b195f3ecb5b1a03ec9130cc38af9395ad8d17b0529a13ed731a13340913a4cd61c76b321cd3ed8156443c668b5b1a0e930c769874840529f671abe56cfd5c53d))
(k 8 18 0x187524d083f41117d5871874cc2bc445876e4cd5258d0cb0b5a4657c3a4c3334718ed0e94841dc4d8b999a2fc7198207495f524fd1492d61d26199ac6b321fa157664444918c2668a1a423b433448476b1a0e1634fd1993054962471424657cc10c13a43a4fd5b5810a19821d238cfd0b58c315f1859907e9111858d33454ca4921735710c32421232be5cc3a4c333599302ac833cc105fada74a722ae1813f4312c399a31260a9215f1492be7498633c718ed5c44e5594f40879572fc30d7313927e1865fabeb585fa662162d667b0e75853847986698759f625e2421f65f9fa2b65644fcad8b73ed3939c484304853b42e61824e4cf3ac698569311732627e8565732fe9c9ce38a7085cc618b109c9862dc4e4b17142fc9ba16758d319d0b6b7a6853913926456826285921714fd39c2b438a4eaae7082b2cc8d355c484c13b5e1574c5)))))
(br 70
(br 230
(br 174
(br 106
(k 8 16 0x3321a5bd0c192a70860c792263a49105acc18911829eb42139122385a1139564d4ae6222cc86089130e66549137222bf816e9f9824f43042e6a4aee18291aae27a182ab9fa1b14fd1109ea4630463d3f5fd816d431e5dd391a9272c48708685212e4675590b960cfd05c9fac0855de91811812e626ebbab27d59d0ac93d3064fcbbb3a222d385cd3f4e4352bb983584adb42488b98625612ae312de8d21c6488bb8f72e4c0982ea8bf9490acbb25dc62cbf8acaeed49222aeb88aca4227e27a5249fb065c4bf82fc911eebb848b52d889f89bab64f58109d9ca4fd8913f2d66a4484d89811495dd7f13755c6bcc085c9a926c8fb1260aca226246181122cf8b92fd3f1ee0d35cc2dce727243ce92421a63ec8793f564246a9a66123584585211d25653b15b0c18e95ac385612b2878ad8b0a42565232be30644cac9f6a385dd5934e6c42c6ac834d595dc5b848b629c869b122b23dd7f4dd85)
(k 8 15 0x1b13022e6d49820cf305571491a2888609723840a393a659c20e1272c284e585244d11d43ac089959685777541f61ceb9ab2c2a721d66086d5395fc1ce6989d182ab8c28ea92227ec0ac22c27098a0484d32ae609111c2b292a1734446048f0b128ebf8c084897e664538d35ac30c5accf32c24457cc126e222222c28a4b02594c49312c4b715f1236045fcbf1815cc332604b14dd570c10891c2304b1254314698bf0bf181584584989625b85f830d812c4fd13b2462fcc10bf0a39627386055b2e6255230a497eafa22c18488bb986304292c09627486a5391d255c524698df97339d1144c4cc9b8e73dce5))
(br 178
(k 7 14 0xd50eb1aa6186987d9de38c550a99de25e7d89e90f1d63ed6b1b4097b2660cc30a521ec3848c5898648a9217344458498b0e2e643d2f2d6a98b08b1226ad89b96b2fe276b085888896b60d5b6041ced88cf8688e16c4fb50c5ac35268b62ab9ca0e356cab86aafe1817553d25e2ae9b8624d552521)
(br 158
(k 7 13 0x186ea858c7e986c09823027081c233c61b2a7e83f5955c42d658c3b5573044e8b196b0c16544e9d219e0d73ece119530cfd604a50245615ccb59891d50eaab658c654b99235845850f0b99daab982c08ca9712d66242e581076b020c15ccc0860ade2c2abb2aeaa420ad9660bf5bcad94632c25cb715b1632b6919762be2b6c0963304fb1471735646047d98756cb195f30c1dec0961187176304fb2be2fd6b3f4d5)
(br 194
(k 8 13 0x3f55313330219f6053f2422a61d214697a7e1ca39d470fb1ce7e92161c2a62a672a660748b79c261db13943552151c54cb5b0218f604655474e50f1830658c51d2a3a424fd235843bc3026aac20e72c6b0a8e28e978c3a6e0b99221f63698a18a5e8e90689ce3021b4cf8b18d1755730b99462e6cf9f61a23ed0f3553912f02644586196e7398a9c8e927421e4dca70b91767d8c098638c7487080e757d5b61c61d7326e4c8c39391395cc9b8bba7e2e6cc9633ec4ec43cef5acd53f559)
(k 8 14 0x60aa61caab83555b0919daab963074aa621e15b2b460d895cd57157302b184bd575c4e5074b120ed295730c4ae66aa42a48fd27237a0d13543143d12307b94a688aa9082543acc54e474b022462b63153924430c1462ec891a1244fb1232645ac2956f3025cce10c33a43a4b13f4246286759324e4748709fa4eab21d52726a86a8304911d6c09ca33e56451d833f4908b98c12ae4e43547da42698244759f62e633e55ce518a9c830cc50eb19ec38d10cf355211873f4e70c32d61863422a655cb9982ea89d4e40793547489d4e44bc75d3b395bd067a7651c9c9fa18a6f46a86a98290a1e1aa30418a3553b04c8e7314354ef1d2345470d55252148d61)))))
(br 240
(br 178
(k 8 15 0x1613ec143354fb1862a8db87dac259c48d312762d627eb0ab62b6cc824648a22262295b11611aa7da921ce2e634db150c3329195f55c15748c9face56c5ad6113f3ec44531286c09ca16727a61856d9917e66cb9ad63022c66053d070ae69f85ad7350c6cc5cca52b2a49f615b2b2cc8ad830cc166470a7a14a14aaca92c38c19670355613ed3f15b18258d3d16754ca18c3858c6194a7da92d89fa2761d69f85ed115241aa33d230fb0e548d7b1113acc10b3a7657c2dd3d55c30c7085249ea460e75fd3f35448c57d3d55c6044fd9d0cc9aa3054944491077a462b6518738bf08f9822e470ace9f860a9219e12333cc1a7e58827ed4ace5cca4ab2065304246609aa39c38cad1c22c53d3f55d06655f3ac699491c639c57ca487794948cd50d54bc3ac7d83acb7187564e72be17f39c5fcd515d3bd234ed21)
(br 202
(br 145
(k 7 14 0x384a51832e62d69e9673540ef19633d471d234455c39c4ea8e62ac24f5210529fa354e51531820528ed56c6a9829e86aab2395811530c555d6d16d3060fd6a45acaba76b38354b72ce5657313b2ceb080ef584d54ec2fe6aa8e908bf9611fa1de908950d09226884a8bf9da3acc14f55d)
(k 8 14 0x18a9caae274728859311574f4362b5a7eae84f4c128664d210678a19d62fe9fac20cf50d7b0a197f5656307eac218a9cab60c5585810d7a7a62cbf89ea7e4c428eb08fd56d5d0b08e957490ada02dceb48561121564c08619fa2b654cab86aa7a2723f53f57451c9f95d1a911331e17697ac29c8585931aaac89c89cab2d08aea6272ae6738294c11aa0e50629cab9a720d54e4992420b32e6264d50e12c4fd5643443169f9aa2b251cc307393a628484e70c328e4fce50999824fc244fd355875841aa2b64ea723aa2724e982b68394fd18215b66d390e75842cc584cda7e6a8ad8b5a7a2d69fae6ae9f62b61322762e69893d3f4908264d54e5590cf0c12423f43f4cf3542427393a18355c998b98759bd19ec396f51c5acacb0272ac215b1a29c89c93ab68344768c51c2ad81327e8674991e4579aa3147299e09131456ca39ca759315750f))
(br 114
(k 7 13 0xcdbcaa49592622e6d08b5b523322465ac3065ed6b6845acddb0e272c7ace2223844fda91a1565730eb28ebfb6a182149385b50c14c421e48d6b1134c42262d6b3922c38b3ae6122bf8665d1342524305310c1584deb0610f44cb39c2fab3a0fb33a55caface58460cac9a10c1795492621629fb0211227e608b10748aad49f501fa9f95f59de538589)
(k 8 15 0x2442e5396843aacc8768b39876f4ae8bd98318357c3058f754214eab329c9115b41a16d53902be7590a275395b5592c23aa242cc89d93f272ae9492c2ce831e60baa39c4e848876982aeb020fb2b2123071a1e769821827db0210f1f6b690a183524fd6d4a5043cda82ae609da14a0ed55cc16d42ec518f7344855b5391593f4122ce96d58468c3ec58ced3045ac564b19f67e854caf92305d7543ec57ced794c15b5810306608d4a4291b122423a248c910b092227a5c96d3059d1230c1674deb0229233a1f6a49fa33ab98b9a7218230642a7ad085259d332604de82ce5c9fa24463cb98998fd57cc168431e146c196b5cc2d648b0e2e67e8664fd57d3f18118160c1dec19672ae6095948db5574d5))))
(br 178
(k 7 17 0x2a661887ad60a496e9789baae2a62e656c162305955249b9312dc4dc5ba86286524a50879a2abb6225e2f6a1ab22865cc4ed0f5ac2dc4fca19f661c2c2a998613b43d6b16130aacb0272839d4909e986186ac89eb02c38878c3654604664af8c32945b8618b113f2f45c87956450c655992a43545b9822860a539460a92d89f636213d61d815acfd026ec396e688a50d1564ca8b08ac9ce3f4c30ac8c539cfb0d35ad21)
(br 182
(k 7 14 0x15f0ed43c2e657ced1f6ea8abb6a2762d6a9b0a0890911822bd733b443cd10bf31e17e3dcd157c99860d5b18f57cac9f610a6642bc6d0fb0af8e276982628af83acc1214368688ed0ed3ec8794a05cd9f4fd5f1991a6ab9aada8354758e943c314e705b9ce3326a9f61d6332878bd8acb0e332ad9ce68b0a0a507b98226630457bda6a8aa14a4e8ac8564ef274c565539)
(br 158
(k 6 10 0x26e56d9560410a689951733f5592940c31d2345730d159d392be1592be5c8af9c27eb0a0d21616547915f2d6604619fa18625c3ed3f0b9b6a6141fab0b2a9c8618ed0a53f5812443066255b2be30eb096b484d5)
(br 194
(k 8 13 0x7ea8e4e4182999470a9a6630e226b787e9c2a39ca48428e5ad930e761d3943c16b4ed0f6044e460454d3943cd3063d3f61c9d87e98751cfb13f28e60451cc0a42af84446aa762f63a54716b17b3ec724489991aa0a551cc361c3a4244cc9ca27e4dcd5654fd07e9870fd1aaca8889da2c27da761fa9bb020d1584a386a9734bc2e4fd26e908618c39ce17a1166aa1e2c25cc69810a73b6e879a21861d66881d6bb986d1861b2a9b81ce4898a16e688655a1354fb4e559)
(k 8 13 0x15e0684a3344554841432bcd09ca489aa1814dce90a1af61f65ed5b19319304898ad4b420a527472b3ab9a7219e2fcb98589863a41f652852a6e7084fc910fb224d53f4342658c50b3a7e4cc7e9810e51829c9aa1834e4c3173272484d309d30e27e4e4c99570a1922c39813947e861cc5484e709d13b35433c5ac2d63c8aa244609aa275390999827e82b6c096f0a755c5fd594ec1932e6599862ae2a4cf173305473950f5846f42a821eb08b0ae655ce56c42949d0c385d15a729520c31aa15a35474957624e5664161754d50c390f584e530549)))))))
(br 220
(br 50
(br 125
(br 106
(k 8 12 0x9e8b095b5d4654384ac82dce11e575175292cc84fcc297b585812c45b4286ba8c09375946d09baeaa489f93728cc115f292c6836857d8d27a2be1a9634bfab2a48acb0a3020ab4fd95584e52442d65d561062ab2c28a50634910d32c53f57c5b4c28c796b5d4c1195048836962b695921c3945ac5b94621448a7a6149b85889f0972dc608b5946baab69c8b393d18f5d4635491495b4193295490a34fc60aca18227a558a557c0b22ca12ec28f25285b8bf2245e89f85257727ec684ecc539a2be9bb0a5b491564fd)
(br 97
(k 7 13 0x1490c104b8fe27d471472dc5252f01d6ad9964ea7a4dca95d452430ea3875aea2c29e85d561524b70ad854a7aba857d3d28eb0996195524c1161564e51752920bf5255f2ce2ce9d8244c517aac85d49d0ddaea594a914a9e8b29827e8af8315595ac565750af9d6b68acace0c53acc2ac2159615470de89d654564e505498a0da5ec5193a3057505293a4dd8556d39)
(k 8 19 0x5889eac2564b705ba8e4bc5b55f2ca2723f40f2bc90a10a58848cb7245590eb0b79d6b09652daa182c4b70b71955653956cc516105ba764e4c52fc654ac98d05b93f0c9952a1ac2ba85d55915b5cc6355f0c51835d4c2ac29c85b82158518a9cada085485653444f45689194317751c5cd4915b15b5acaf9474f4cb1470cb4fd2f1812922eaac825cba8eb30a4f4b758416eba9851853152f175054aeaa489eabe3022be51d75584314baab2659ca16e56457ca1851d61292438c4851cb595f2a4c78ad5d4c08afb0a59452a7a2ee5955932cfd384272ca810ab6a72628acb0a7684fc60559614b68af943594595210b595f2a41965847e95256d3f0a918f39d43075a863f55902ee67ce1584b695228c2da548d109e9527093aa3aea5e810a654ed5b4c2875aea594c1)))
(br 145
(br 186
(k 8 16 0x19556ccb04e9de59d3f0ada7a6b82f25f9523a4708d516d3345b4bc98219617e678729ce3a470a920384ad152274b719e658ef0cd2fd3d1590e534d370cb1c219667a8e458b394926e4f43342fe2f53f12e658b0a7a1c29b9d62ae698588bd26e3849e9ae196a38b386787599551d6127a222385492d67794e0e92c456c4499a2b46649d1110bf32c32ccd1465482dc519523a43a4ac9ca19666a8e17a3322a4cd054abe51cad9ca13a7ea7a05b451b7677a923acc106c4d51d2304cd0a98c1524e51995643049d0bf2a53730c15f584196708d51867783a477ac2354bf54c2da6587585e8c31c265ae617a77a8e18a19630cc10c13a41965b8c31d216730cbf334137394bf35415e2da5f9aa778cc83bccd2a4e152533)
(k 8 16 0x1d6b2877ada0888d5159524ad89dad61aa312a4aae149444c48d55b5950d54f43bd65335991592922ae1aaac93d0889d614e7085f8c33a549654355656346142dc568e928eb0816e628c11aab083b55719a33c628c69aa585496544dca4856d6b3bd650c09655ac312c09da9ea420a993f3bcc69aa1c25b4584c50ef1ce32c618539c2ac8b09d21866ab0a1aa1c23556b4f429c6584ec664d8a7e679de5e46a85e9ce30d653f4054b2a55c55cb3b32c4a926045fd8502c430c5f92213a2b41864899a2a458a22b38489953a45ccbc86ecbf59d5313306aa665f8ed55d4963427a614ca89eb026656b026261595245111116041c24e8b1634274fd07e8c6b32604c28af244d530c30a8898d199354d1564e5))
(br 155
(k 8 15 0x1794847282c459cc31da12230cb7394394cd0c32942bcbb8225676549f9aac6a926142863341d215e6a92272b1a3f45fc64d954e40d12e6295111d2cab3232a29d811955e448416e688e517a1a230ec69aa18653a7213963431472922888539fac2ab21626345658118131a6a84e4c3654272acb0a27276a7a2222165b8758fd19a35e3bc30d771874fcc2a221ce3944cceb13314e30d4905f9d67e96ea982dceb55c4cc5b8739a212e22273986ad89993d03ad39182e2986af82a699995734c293d15f59cabb1e1d20eb3143ac7e9c22f4a70629ca274758cd30c6643943546d0bd3ac2b67393a9c873a4268ab2ba8ba8e70669c253853b0e19a304d10cd30d65)
(br 115
(k 8 13 0xc297512131a27e28eadaeabc85e42a53f5d4c69210ad8d55b42b2ad8d1adabaa72688c293d2da76833d4932661451d5b26217a9f85482fcfd3145d456d952742b2ba8bc995111635491611fa9e9ca2ea6142b462b2a9c98630a13f4bcab8654a93942a5430569524eaea2da5d4ac98504b9aa13a439571d6caa721d6909a22b22b29c8244d55b43ad2131a614ed5cc2425e8244fd31427e978fd2a44447e8acb1a7283f4a90fd3144c4910c54e4384628fd27432aa483ac8f1fa2dd5911116ead8e293d32ab09ca6182456130a0eb146b0aea1950ac99ebaa869084fd9516115b5ecb9b0a17f56cc68a18caab6bdaea9c82ea9f89fb0a0e367d5b4e56d175594d106a9ca286c693927a13aa496d0ca9ca6155b3b587)
(k 8 14 0xad870a621656353f0d53bc2fccf0729750b3a222dd8d5242dc74a7a5ac314c6a7261861819eabaea484ca83a595635495e42a62dd3f2b255c385433444f44e5591596144e56d139634ed18127263418d4e57512113f6353d2da242c2ad630a634ba8b2a7ebc89f8b2b1a4e42429caea6883156d2764fc4854913f6149e9da2ee2b24f58513929275842d3f17518a3944f4a933c2e69f9aa1854f4c35ac2ca9d8594cd1829f98517a29261af21213543325d5593942da6a8e54e4614b28acaea2e69f9d6688c2875ada9987298527a5b4ed2fd5f)))))
(br 125
(br 118
(k 7 11 0x15b5d497816e629caac857d752920b95d490ab265832ab3979524c10acb022b61c460aea6a804f973214cb1c62926aaea60ada0c128eba828e60dbd0c56057533a1aa182315755b40ad21c4eaeacaab60a53546297556539)
(br 115
(k 7 12 0x7e85d4b90a90a95844e96e728afa726b8ac98e17325e2422e625d4317551d612dc5d4ad0136a3aeab08b0a925941161624b85885d26d7509ba466f59517526ec2ab27e8a385cd930298b72c442b0aac875abe1952bcaf8ad56d39314604524adaea12e2be564ad9ca3f84e4bb14925d7b15b175564a315b31c2be9c9221cd137306ba8c52f65cd5905caeea194913f0c72cd5f3f4d5)
(k 8 14 0x53ac228651c6990a2b21652dd4305b85ba8e628bb0b334d611852ea12f5854709f14a58462ab22eab281ecb284f9653ad754f4cb39414aac9610b99855646153d32c27e65aca16113d0fa54996173594b9161275753f45d42eaa193f5842864fd815944dd490b72c233e31e1876c56b5853f02dd656054315b2be302b0a7a32a665490caa9257d5909fabe2665ed4309b96ead9491731952c5595d4e509dab62da1caca8adb0ab5862ab227e304598b9a7aaf8ac85bab657d754e427eba817e558b3077a462dab59629fac218259463a8607d0a52eed8aca5d4b6a922ca674ca9850b92925189b93f5d4638a4975193332bb92e1770974fc38d435d45d5cd0c72eaaf9622ee64c2dcb996d17ecc861dcd614ca9220975dc4dd85315593f4d5)))
(br 118
(k 8 15 0x15b19b3061aa6d557395814f429579029511654c28c518519932a2f6c28b9394d556455d6d0e50acb6ac08ac84eae6ca86a8665b517321e2e6af9aa4289d5b539032c71a8e0cf1ce48d4755d6d0e72be16d5ccafa720b69822ee1c6b69aa15f3049b09b3144ea7287860a461aa3153756c55c51cb595a1832dc678272ca8692b4c719610f60c919953555b0ad57c32c1ce6395257cb94f42b43147289d152bb8b9856862b0617f2b4a948c39c629d615a27491aeeab887897b2a60c2ac2fcc99a948c64d0f5dcc104f863952304628d548c30462a1e18e152728c513a73ab617716748dbb0d31ce54adaa484d8d317e57c4e4aba6e384614679aa0e7314b956575)
(br 153
(k 7 11 0x1772ae56c5d4354bf54c5d46ab0a18a3541c616d54cd51d65faea6155f09c8e32a6b6857c9d8608b70b761553355610718a9a7257cb09aa51d75292878354c083ac57ce10cd1aa77aa6baac21d23541620cd2fcb70bf354e51de3a575524175334eb0b719a748a98a999a3f4d55b523)
(br 83
(k 8 14 0x1850d3172222668c556455c395595d40eb1cacaaea222bc888b0aa989e86151128618e654fd564a99c22861c23acfd5943f41d63f587334664334182678e13bd751d24285b8e909eaea19a2ea4eac270b2a1d23f40c3a7a709fa485592f26040cf196ac9fac294a2a628e54cb59573ac1d6679475d47098a1fa304334c599eb2a4630a5d42c2a995727228eba98a2d6528ba8b73344bcac93b09db2aab8b796151c4bc61d610ad5d5531475ace50cd10a17b564ab8608ad54ce5157294e31530ca9faac87eb0a6041caa3ac2065ac2a382dd3754d753850f)
(k 8 14 0x7b4059d574eca4aca30ea39ca335b1121062ac2c2b7a37a51c6153f091b7aab84fd656c4fd0e92ca3044dc2aeb2843d616153b157564e51372223a4a560466c3ace70e756c2e6dbb260eb31433ccb1c218a72a461ca1ce384c561407d2a4ca9ca37a654c105f99e39cc515a335491474bc182918334568ea7e8d31ce9f8728614b115a7386b8caaae0eb3947e9ce5b8e92229baea0d54ec679470ef19e9c833d395d418a678679ca27e6a97e2862da55cb2b320ca9cacf9572bec08604b6aae9c81deab94327eb9aea13956c988cf43c2ea7786a9d2909a6077b0227a72877aeaad8598bf27a27ac0975564ab9531b127a2a6c0a620ba996758d50c29965d4e10d50cd564ef4fd2303bc919aab687285293d48c4e45649f93d48cb69aaca81796c4cb33227a758729ae91aca0cf4e42b29fa46ba81aa9caea4f55f1f56b))))))
(br 175
(br 174
(k 7 13 0xab2760f71f638c930932ac889aa13b18162cd518b54c4dc9d8fb594b707ea6e4eca3b0a21651c9d82c455c719aa07d92638cd52ddaf304b305bae62f2a485b98f2ea9e99e0cea92292ab96e5d42dd7f0d52ea9c870949272ac82165fa9239c9c93b4457706aa7226eba85cd112445cc1d42e6cc9aace8e2af21c55e4ccb0a7e8698d197e33a9e9855ad3f)
(k 8 16 0x1872421aa1aab8b321995659d09c9cab083842d6cc8cc8d561d593f4564cca42c284bc27e729aa7d8acad63b499b02055ce5604604729823357905853f604fb5945e458461c34ccf1f69eb26073ae64cdcb0fa979315391af4dc9e81ce54d393149e9da0709f69e89ea6e1cea3b267581d6aca6ebb85e5d1069b6eac9710b7594744d50628d54e5811813b40b939d471da1529c9336b44e47d8315393b4605330ed4dc9eb32ad84c8ad9da5ac18a4c85ad732fc2fced26e7585c8ad1960ed32ceb0d3354fb1871f6564bc87dac27ea7e15b24c9982fc9933c27a67ad60b73ec63c999c65acd52223523529e9813b4c109906aa8e7d93307e851c9b9fa7598a1323ecd513a3b55961575))
(br 155
(br 118
(k 5 8 0x2a69c9212b2ca97115713f1d67386a8e756c172738b75643541d6ac98a0c526cd30d3305535d456585)
(k 8 14 0x53ab27e9652ba0a1aee5b9535d4748ad8ae8b70ae96ea495b05b9f64e43bd5d565771711215945fd810adaaeae87eb0a9d8ba8b29591712dd871392ea2b22ead88bab3a6053f0c0b1e1625b9821a6ad85faeeaeaa66a8ac8ab07296eb286c5652e21c21812aeb29cabc8bc8cf94eba82fd754cd531594ed111751fa1495d4e90fd1753a55d11113e15764cc295b2ba6b834d572dce517317554c7482b262aa69c9492b616eab9653ad0b0b10e534c708c71570deaae5b818e55d592caba93208b655393142ee7e84e4c518b55d8f1d22e227ec78c7aee6a822c47899314708276c29664fcd55641ca98855d3131469d5b18b31e6a8c595b5941aa565750d53f4bfb0a18a2722447e9aa265772dd5d05c9fa16f2ba2c6c28acaf228658cadaea7e98a2b658d3905baba0adaea6555915d614fd15b4e4d53ece7))
(br 135
(br 118
(k 6 12 0xb999e30660830575655570cd9823066aab62a605c85c9aac08cc98abaab69c8ba851d753157901d2528e5655810cf2b632a60aeaa48304ada7ab88654ba9aaac985)
(br 115
(k 7 12 0x4a85b8629fa5885b9ca18a56872856cd51ca2ec394cf61c2722c2deaf24c4b298a4c87086785996e728b09132e662c51c9daee2ea1995d4cea8e60430ece999302e2ab628e272ad8b0a76c29aa1aab284989d96e2b60b756c8b51c988993155d)
(k 8 17 0x2ca0989525385696b1f44c4c09121795249e9822ea1494bc9e8fa4c85689e8bc95a4c89513d2a4690a70ad4c434856932589ca2e45945e4ba9471615aca7029c5d2b4b0aba14729ce33345749893b31433455ce51590a71c697b0e5aca517516105396eba9ca3342eaa989eaae5acc117912a37a12abab2a9c9d62c20e361c5ac5d4fb0b319556c67b0eb081d16ed7530ab08b099e30632e664ceaea33ac398556d5d51c5ac30659aca1deb89590fb1c531e31ec2abab0a7630a30ab982d6c08c556cacaea0ac94761dbd1853f41f6a398f5d56116b2fe5dcbaaba9c81162645bc51d756f55d33cc98a38166c1a8e33a6059b0b328e594b75755b0a3861d472cc5bab622456ca51827da7a6a8314354fd32a2c23543146a8cb39414eb095b335750b719632a2eabc9fa664c2ab2a3825c354638cb16ead85399ea38a3a66ae8ae87e8b2ac2ad85acd515d585854ece1)))
(br 125
(br 205
(k 7 13 0x1392f25c418a73831ca393e272739daba83f53d2726a873b0aad87e86aa7a28e242768e1147355750fd615630628c39aa2b64fc6f4c51c2ca9fa18a30a6ab3260413f3145dc9f9aa384fd5d41aa9f85c8b998aad8b9b0a9cab20fd3147083f4c51c2ba84f4305492b67e8dd98f5fc9c9aa1aa1aad4ad6ae8574d50e15d41ca6aa8639d65)
(k 8 15 0xfd0b7314524ac84f8ab32a2dd611596144fc31eae9822d658539362518ac9770c11c456c5aca1aee4f8b0b1e2d6122bb95b21c5dcad96ecf8bb95b2929982c2b59632b25582456127c4f4b718356c60cbb9712ea565493f4d50bbaea58cac9da069166245470fd162ac8a393b2865b816e72ac216e7e9ae1fa708ad972272768ac97e1462ee56cfd0a360c574575611612bac29226a9ce15e27a2ba4fad62c2b28a1aee2b297816ec98ada7250c9fad616b2dcab19363c32aa495d0f74fd770baac21faaca5e6a87e89c8e5354187564d56143545c86a96e1c2628c75d5471471472b2ba8638c09593556b25e1cabb9da03d931394b71852b6272ac93f0c7aea565433142b251cc52e45f850ced1752b256c2dd47314c70e515b1667e8caa720e30b32dd5961463d3f18f64cd539d73))
(br 115
(k 8 17 0x1c21391fa4c87e855c692a64c822cfd4fc265395d4c505d5534e43f5490c99162dd4711113217e5baae728728e90d4a9263cad9850e34fcd5034cb13947087188b1994e4d544430a9c93f31438427e614989ae2fce50e15941669f88b199302ad89fb0a6a89893f314b75740cf2b654aea32a272ba9aa1754f4354568b717ea49792e272856d753025c4ac98a2b2c29da0a3a22729390b718a548ad1d22b6584ac9853f42e21bd48422c4c4de95b654c28de985674fd56448561314b28615470deb2a146c2891564b281bcfd0589faa3aea15e18a4b8b3484d50d4aea1d6ca985122362b29ca4c87482dce518a59451c5653f2b66a9221c23a42ec5ccad94627e614913541229c98a0e52ca27e6a9225bb3e147615210c19610912b6e88c2ab235ed49aa2e42dca3959262629faae8c2851851ab6ba8911d62ea615213b587)
(k 7 15 0x74885885aae7287299e2ee2dc9e95b1994e4c285acb719a9f9aa3143549f9c221619f4445747296e2ba8592217e3bc0e11aaaea7e30456d3d19e64c98b3eb5885835c8fa165b8ad96b3543bc54cb59ca67aae2a642c5ba4245855d831832b2ba85d55b2b2b5839549272bb84898133e5d490aa6614ed)))))))))))))))))
(vacT 134)))))))
(vacT 129))⟩

theorem cube0 : ClosedP 4 [(129, true), (130, false), (131, true), (162, false), (142, true), (180, true), (157, true)] (rootF 4) := cubeAll.1
theorem cube1 : ClosedP 4 [(129, true), (130, false), (131, true), (162, false), (142, true), (180, true), (157, false), (163, false)] (rootF 4) := cubeAll.2.1
theorem cube2 : ClosedP 4 [(129, true), (130, false), (131, true), (162, false), (142, true), (180, false), (144, true)] (rootF 4) := cubeAll.2.2.1
theorem cube3 : ClosedP 4 [(129, true), (130, false), (131, false), (154, true), (120, true)] (rootF 4) := cubeAll.2.2.2.1
theorem cube4 : ClosedP 4 [(129, true), (130, false), (131, false), (154, true), (120, false), (170, false), (175, true)] (rootF 4) := cubeAll.2.2.2.2.1
theorem cube5 : ClosedP 4 [(129, true), (130, false), (131, false), (154, false), (122, false), (142, true)] (rootF 4) := cubeAll.2.2.2.2.2.1
theorem cube6 : ClosedP 4 [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, true)] (rootF 4) := cubeAll.2.2.2.2.2.2

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H4 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube2 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube3 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube4 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube5 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube6 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
