import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @wholien
-- The progression checker below is adapted from @GusEllerm's #357411.
-- The H1 search tree is new. Each node splits on a cell of a 17-term progression
-- with few possible red cells. At the leaves we propagate both colours in parallel.

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1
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


lemma land_idem_right (a M : Nat) : Nat.land (Nat.land a M) M = Nat.land a M := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [testBit_land', testBit_land']
  cases a.testBit i <;> cases M.testBit i <;> rfl

lemma land_masked_left {M x : Nat} (hx : Nat.land x M = x) (y : Nat) :
    Nat.land (Nat.land x y) M = Nat.land x y := by
  apply Nat.eq_of_testBit_eq; intro i
  have hxi : (x.testBit i && M.testBit i) = x.testBit i := by rw [← testBit_land', hx]
  rw [testBit_land', testBit_land']
  cases hxb : x.testBit i <;> cases hyb : y.testBit i <;> cases hmb : M.testBit i <;> simp_all

lemma lor_masked {M a b : Nat} (ha : Nat.land a M = a) (hb : Nat.land b M = b) :
    Nat.land (Nat.lor a b) M = Nat.lor a b := by
  apply Nat.eq_of_testBit_eq; intro i
  have hai : (a.testBit i && M.testBit i) = a.testBit i := by rw [← testBit_land', ha]
  have hbi : (b.testBit i && M.testBit i) = b.testBit i := by rw [← testBit_land', hb]
  rw [testBit_land', testBit_lor']
  cases hab : a.testBit i <;> cases hbb : b.testBit i <;> cases hmb : M.testBit i <;> simp_all

lemma land_shR1_of_masked {M x : Nat} (hx : Nat.land x M = x) (k y : Nat) :
    Nat.land x (shR1 M k y) = Nat.land x (Nat.shiftRight y k) := by
  apply Nat.eq_of_testBit_eq; intro i
  have hxi : (x.testBit i && M.testBit i) = x.testBit i := by rw [← testBit_land', hx]
  dsimp only [shR1]
  rw [testBit_land', testBit_land', testBit_land']
  cases hxb : x.testBit i <;> cases hmb : M.testBit i <;> simp_all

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
  have hst2i : (st2.testBit i && M.testBit i) = st2.testBit i := by rw [← testBit_land', hst2]
  dsimp only [shL1]
  simp only [testBit_land', testBit_lor']
  cases hst2b : st2.testBit i <;> cases hmb : M.testBit i <;>
    cases ((st17.land b16).shiftLeft D16).testBit i <;>
    cases (b.shiftRight d).testBit i <;>
    cases ((st2.land b).shiftLeft d).testBit i <;> simp_all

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
      simp [hmi]
  have hshl : ∀ x, Nat.land x M = x → Nat.land (Nat.shiftLeft x off) M' = Nat.shiftLeft x off := by
    intro x hx
    apply Nat.eq_of_testBit_eq; intro i
    dsimp only [M']
    rw [testBit_land', testBit_lor', testBit_shl', testBit_shl']
    by_cases hi : off ≤ i
    · have hxi : (x.testBit (i - off) && M.testBit (i - off)) = x.testBit (i - off) := by
        rw [← testBit_land', hx]
      simp only [hi, decide_true, Bool.true_and]
      cases hxb : x.testBit (i - off) <;> cases hmb : M.testBit (i - off) <;> cases M.testBit i <;> simp_all
    · simp [hi]
  have hlo : ∀ x, Nat.land x M = x → Nat.land x M' = x := by
    intro x hx
    apply Nat.eq_of_testBit_eq; intro i
    have hxi : (x.testBit i && M.testBit i) = x.testBit i := by rw [← testBit_land', hx]
    dsimp only [M']
    rw [testBit_land', testBit_lor']
    cases hxb : x.testBit i <;> cases hmb : M.testBit i <;> cases (Nat.shiftLeft M off).testBit i <;> simp_all
  constructor
  · exact lor_masked (lor_masked (hlo s.1 h1) (hlo mask hm)) (hshl s.1 h1)
  · exact lor_masked (hlo s.2 h2) (hshl _ (lor_masked h2 hm))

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
  · simpa [width, Nat.ble_eq.mpr hn] using hn
  · have hn' : Nat.ble n 1 = false := by
      cases h : Nat.ble n 1
      · rfl
      · exact False.elim (hn (Nat.ble_eq.mp h))
    have hlt := (Nat.log2_lt (n := n - 1) (by omega)).mp (Nat.lt_succ_self (n - 1).log2)
    simpa [width, hn'] using (show n ≤ 2 ^ ((n - 1).log2 + 1) by omega)

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 560 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (560 * j) := by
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

private lemma stateOk_land_fst {g j c s} (hs : StateOk 279 g j c s) :
    Nat.land s.1 (tiles g (low 279)) = s.1 := by
  apply Nat.eq_of_testBit_eq; intro i
  change (s.1 &&& tiles g (low 279)).testBit i = s.1.testBit i
  rw [Nat.testBit_and]
  cases h : s.1.testBit i with
  | false => simp
  | true =>
    have hi : i < 560 * 2 ^ g := bit_lt_bound hs.2.2.2.2.1 h
    have hq : i / 560 < 2 ^ g := Nat.div_lt_of_lt_mul (by omega)
    have hr : i % 560 < 560 := Nat.mod_lt _ (by decide)
    have heq : 560 * (i / 560) + i % 560 = i := by omega
    have hlt279 : i % 560 < 279 := by
      by_contra! hge
      exact hs.2.2.1 (i / 560) (i % 560) hq hge hr (by simpa [AtBit, Bit, heq] using h)
    have hM : Bit (tiles g (low 279)) i := by
      rw [← heq]
      exact (tile_bit g (low_lt_512 (by decide)) hq hr).mpr (bit_low.mpr hlt279)
    simp [Bit] at hM
    simp [hM]

private lemma stateOk_land_snd {g j c s} (hs : StateOk 279 g j c s) :
    Nat.land s.2 (tiles g (low 279)) = s.2 := by
  apply Nat.eq_of_testBit_eq; intro i
  change (s.2 &&& tiles g (low 279)).testBit i = s.2.testBit i
  rw [Nat.testBit_and]
  cases h : s.2.testBit i with
  | false => simp
  | true =>
    have hi : i < 560 * 2 ^ g := bit_lt_bound hs.2.2.2.2.2 h
    have hq : i / 560 < 2 ^ g := Nat.div_lt_of_lt_mul (by omega)
    have hr : i % 560 < 560 := Nat.mod_lt _ (by decide)
    have heq : 560 * (i / 560) + i % 560 = i := by omega
    have hlt279 : i % 560 < 279 := by
      by_contra! hge
      exact hs.2.2.2.1 (i / 560) (i % 560) hq hge hr (by simpa [AtBit, Bit, heq] using h)
    have hM : Bit (tiles g (low 279)) i := by
      rw [← heq]
      exact (tile_bit g (low_lt_512 (by decide)) hq hr).mpr (bit_low.mpr hlt279)
    simp [Bit] at hM
    simp [hM]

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
    simp [trail] at h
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
    trail [4, 3, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectCompact_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectCompact g h code s = true) : ClosedState 279 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 279 ≤ 279) (h + 1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [4, 3, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail


private lemma pk (g h code : Nat) {s : Nat × Nat}
    (hk : rejectCompact g h code s = true := by decide +kernel) : ClosedState 279 s :=
  rejectCompact_sound hk

set_option maxHeartbeats 0 in
theorem cube : ClosedP 4 [(129, false), (130, false), (131, true), (135, false), (126, true), (180, false), (200, false), (190, false), (198, false), (178, false), (96, false), (176, false), (92, false), (196, false)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(vacF 130)
(pb 3
(brp 135
(vacF 135)
(brp 126
(brp 180
(vacF 180)
(brp 200
(vacF 200)
(brp 190
(vacF 190)
(brp 198
(vacF 198)
(brp 178
(vacF 178)
(brp 96
(vacF 96)
(brp 176
(vacF 176)
(brp 92
(vacF 92)
(brp 196
(vacF 196)
(up (br 145
(br 174
(br 112
(br 87
(br 90
(br 152
(pk 5 7 0x2fcb992acc85dd634f41af2eeb19ce3322da1fd664956557350439c362df89330d3b)
(br 194
(pk 6 10 0x925e96717360c6c4392205395dc5ac07b1cc7108f2546bc3dc6bd6b5dc4d655814f46c456c4f4d339c64c30d9b17f5dd8151c4f430e359660dfb0eb585186aa7ab39863dd3b)
(pk 7 12 0x5f9aaa082762ca82d68b98c9aaebc84ec4a9b56b44ecda9aa13b73439c954d59909e9574d58104f4a165417f2cc5f8b21c9165ad1731730e0ade9cb92caa821393164edcd030d3b10a4ab6a13b6b451d955b59913b19b51c27ae0b2ac0c22288604c30302b39566192a1a922c51d991e430c664c092a0b760451ace2c810ad489228e14616330d736a426a12859c3d85a3cb82cc83d82487530d81284dd)))
(br 106
(br 83
(pk 7 9 0xbf13d2442e6cc8675991646749125418b664593742623483dc66b3a1850de4ab322c8598cc8b224827a3497e4891a06192a3886681bce791a4a8b219a1960ee3d90a1954f46159923449018627b3a9e80e26188b254bf244a1)
(br 53
(pk 6 8 0xe4b3a2c80ea58c8b16d2f4bf2442444ed990ceafe18660cb31e459c9e83dd9d17a4da821ab282ce85bcc35ccdd2544f40f23a96622e0c34f4428de458352bb9861ce16f59cc35cc39c67442d3d30c6f254a1)
(pk 7 11 0x2340924697e08b08b164bf2441ba2760c82fecea820a3b3aa08e7861a76468622cb3214713b28eceb3223c27a459663c92a034a1bc5ed5b674590dd1a48d6c41ba3429e9422fe38a166d28509bad48a38675774f5a1254790a10f217a284bf19d0a234ad48d28a16849524475)))
(br 154
(br 97
(pk 6 8 0x5bc39ece94d08f55d9f04ed9d13b3755b14d1730a34ecadaf65bc6b59c2cec086059d5dc142ce81b4c934d871a50a115634a102649463585fd6b29d7b19d5bd3d)
(pk 7 11 0x13d0ab3745684f51732419608132c8728431cdd032c8706992a53819d28cc72546f2841a6358b39520952ac6985bd3d32ca1375771a427a27abbade1ba2f45dcc931c2aedf81422b59d4f44eca35dc31c156bd85e9465f8de02cdbf66d6722cf71ec56c56d571950d31acadace1121ab604c91670a15dc0da64b026c4d34f4e7))
(br 74
(br 210
(pk 6 9 0x8f0b311e738098aee37b429e9861315ccc7044a825e85acbb8f20bb91a548b986ad734c49e8f2d08186bba8e17730d3b664cd)
(br 202
(pk 7 11 0x164cd4e44c40ab2fc5acc35dda12a428e4e428ed7b3a2d67153d68459d4d0a90a95353114726228e30a15b4e59d048b3a9eaeed0869855b9e13d34ce715729a33a9e986c0bea5082cec0a7a1526a4c0a9a17e34c0e2519865586194d055b0227a61942639ba1a62ce1a64297723c2ac2ceb1bc230c33e6d4a931d7307bb920dd725cf67541)
(pk 6 8 0x4e4186268618811659929a1ee0592fd9905faee1dd51c9db322c66054d285cd0e718628e142d091a18e186186638c59815eca1534dd)))
(pk 7 13 0x14d31c5fc39d4716353428e45b3e5f858ccb06e8de51828cd31ad67028d9b1ec2ac22d9d234f70509a61021fccb0504a131c18ea687259d5056728c2823245098e7b85086e94107b0d6892469424582ad730dab62a086acad8ab5045050b7942ac5050b72459c59d8514d4c439c505997948d2a4bf09c846a8e8b80d2cda8e1813754d22ccd65485)))))
(br 105
(br 95
(br 171
(pk 6 7 0x376d48a68a6ace6182d56d33ebc8cd9531c16546e856d470dfb46a996ac089c8ce82d47f6942d5793dc6745e4bd0285c166d3567d77)
(pk 7 11 0x5bc5dd5b5e41b55b44a96a12a6ab161aa25422c29a489aa508a98d8a8e5ab0a0a6b0a4286148b354cb1790858ea6380c24ab0a0bc9224d9aa14714730c9109aaee9c9422d6a097ace842cb395a0c30e6a393d1372145340da618c70c32a639bea15321c856141eece89e8a99eefaa6a5084dc6157754c16b24d0b67c51c0ea216c58b249830a5ea6e51da77d4038b3ea3986057db569d8b54c9519f17a5ad5b2d581))
(br 175
(pk 5 8 0x2ee2858b05e53562cdb1960a162c2846daa627a27acf996ce828466b5613536d536041312d56d13536d57)
(pk 7 12 0x558738b6aae5a81811c4b53dc16ac0946066a8ece91a5e81771b5353240814f4e704ab02ab96a32a12acea82568ce82f59d5dc2ac146348cd2f48b09e8302e8a8e53585254334ab9aa3022cea68b3aae9a98630a28e4f4e717713712a69d476046545e57755cb528451c30a6d8c59eee784e5790bb966b6b362ee0f75dc98aa61aa1aae187259b0c3285a951d9d04d47f4f46143541aad4a7abbb3a658b39790d29793dd7755d6f)))
(br 123
(br 95
(br 94
(pk 6 9 0x6841565489561467429c309566a8334459aa33a2a6c0a6a5089a99216d355410c0bea1ab51d850147614597d581254b5)
(pk 7 12 0x6485983abea0b713d26e3d8b24a96a17f5dc2ce5ac7b07512a2c637858c58c3d92ad3834e3d966e496abba7a26a30a126bf8c2b925aaa65082dcb50b550406f104ce91a08b54c2ee12ab1b2aa096e0a35dc31c2ee518de33e458e65590a0a762c2d59f05a86490aa0aee0a0a624a82cc4c495504b55fc935cc5dc2d63c22fe655c95ecd516d2fe06f28eceaf6cd8bc815226adab4ad18e65ed7726d57))
(pk 7 10 0x3242f5410db0ab82d55724d7726cc705ab021412f42a4730b996ac9aee0a70a7284c928c1415dcb50abaee9a8508438bd2d4cd2cc10a4d553095504db5fc2841851bca128c6c4b31a967450416ea098e0b7504db04dcc765434ecaac637ae60ae26a655771352a66d8b355d6f))
(br 99
(br 177
(pk 6 8 0x614534535852fc29a142a090a04597e509aa658bb94d26e049aee9eb5e29aafb020a11a70b51bae0aceca8c2abe0d399f04ab4eb3b2aa08c283d8a159d4d2fd73)
(pk 7 11 0x4f4142af95767c28232d6f1932f2ab89e832cc9adea0ada027a9a9520fe27a37942b799626aabaee3c809aaeea9942282d586b55f0a0a623cae6b786d8bba722be67d371770a13026da6aabb320b560436d5705a92630224cc32842a44c49cb3a1a75046b4b38beb9ade2ee6ac36d571530a15358157d87))
(br 81
(pk 7 11 0x4ec2ce9d9861962ce32a1969caeeb981852f57714156cb5173302534950a090a65b9e5f84f4b989eb566184c4b390a658d389e97365432a429963f86ac2e6caab65a8b98b3b024a82cebb995214cb2fd7f15318b36c39e5f8306e7ac66db560792dc378a99411fc5049a81632559550454d35284c35cc2fc30c4f5774d4694153675774d59902cefa9954e46a5412156332d6f)
(pk 5 7 0x7f0c091e61816ac0ba237429abf9796acbf0cb085b3616a479862fd67))))))
(br 152
(br 109
(br 160
(pk 5 7 0xb18c705e8378bb3141bd8358d7f058c6f5fc25cd50d51a15d4bd0b18de0797246841e5c95d4c35cd6f)
(pk 7 11 0x5fd4d09b254cd039ced58c5fd571634ecc517f15f17f55d4d0b1abe9d9aad28b18604d32c661827daf0c757dd305eaea2f25fcb18b1a7662855c30cd32f53513458c1eebfaae4d82de9a8f22c62c6c0859d814d46047154d5d4bd14d17a6682ae638ab8f725c490b19a648819a7ba761ee31cb1aa6cc9aafa81755c4c758c19931cd51790d0b92c2aa6b787b8355535e557734a1))
(br 115
(pk 7 9 0x216e78685cb53459d3b01267893257a7a18a3564f5770c39a15351f0d51831835fd410285833b54d2fc60c9d89eb420bb1224ab0e0a0a16cf97f314af58c2e62fe5e5ab53435668d730285a966d7f17f17f355355d432c6184ecc51c330c3f95e26a19f5349ab2a5daceab8a6826ad5b3eab8b18ba8ce8af355774f429a35816a43b36858ca8c9aee30c53432aa68d629a55c534ab8fecdb7e5782f42f4c32851f59cd3)
(br 118
(br 101
(pk 7 10 0x15700ad4f48720463ade0b5335571e42ee4d816ad2a7a27aa082824396a16a2a66698e3cade2ce2a666aaecc89d8afa7a16a0575dccd1fc6b45bc9b0c50279662824096abb90e2fc6942ded382ee8f90e17a5fbc65a85fd411a708747c8b06146f3c4bd314a311f060c7b354cd31d63)
(pk 6 10 0x13b27a15358cab97e4d82848b0972fc2ed3d30c12e3bc22c29ad290212e3ca3e23e54cbd1812a6079714c5097354a130c16d54c19954c7b224b518117a78854cab15347c7931ccd))
(br 119
(pk 6 10 0xcb095152578ea66857c33553062d6f5d54134cbd0c30bc9a6a984f46932c19a578126bb8359775bcaf3c427ac3a821ee1eebcaa6ce8334f74ecd5)
(br 120
(pk 7 11 0x47ccd18a15a2ce6298614104a9814d55759c3022ae57dab5341a15bdab505752f45040af6855759c2ce306156b3a825798e2ee166c381bc24d77254d3187053b52508c9987254c70e698e14259ade059adece99602ccaf5ecb19869da7a0bd34c29c4f8ab32c18e8f82ae5d93e29c2cc5332c891c518731c1f45ccddaa60639772bcafb3a9eb4233a04faa62f86753d31dc5664a1334d5)
(pk 6 8 0x8f85382888d254bb0ab2842821412ac492fc5095e1423628f86641764ab4abb8d299b5355716309f5dc12a46a3e13e58c09f5dd3d224bb4ec9b))))))
(br 157
(br 123
(pk 7 10 0x5041c4a09760990faca804a3eb529a93e579ba1761422d61b15ed470990b596e3eaee7782ee8f9325d95e17b1e42bcbd03e85aad6248d498527a3c88fac65b80fa4693e47c27c2d427d3d16323449264bb26cd50a097a0214a1085374576541426c42849b15cd5334db)
(br 177
(pk 7 9 0xe0ab6069d8756c9b36c3065dced0c3843b2a2b6bb99a2e619f21d5b0c2b4265567374c347c61cbb84a861d67334ed14136c5b46146bcc34f4614254509866dabe04099f30cdd0e70ca9ba39ccfb62b3a3e5d832a61aee27a35413d5ad871851df655670615a14e49530cdd06c585306b38b3a7a1854f45dc6c4bb59d9f39caf)
(br 171
(pk 6 9 0x76b320d29da1cf374af56cc31811711a90813156d61cdb1a1195073b2a57b5e1860c937473976bd822cc31760ca8cab42e59764f89a868437ebd8eee19ba09ab52df846b420bb2cd9539caf61d67)
(br 93
(pk 7 10 0x186334046992b39ba2ce2ce1e2085794c96753d39caf0c919a12a2b66686689aaceaf9da33a0d48ee4a8d79674f47113d11a19a409926e811ace95e08d2bd670c90c92bd3d39c4dc33a0cd1bad0acee593e2ce0c970d9d1a93541a71dcc930d5f19d1671c409527cdd3346736d87)
(pk 6 10 0x6c419b77d9f2ee13d272c3817acedf8a728e6e86bc1e59d1376c53d073d4726c30c8b334ef060cb359c3542cc1af604ef1351af26dc30a7078bca3586ad351e5a93259d4f4e7)))))
(br 102
(br 182
(pk 7 11 0xda7883a9ba6280af30c7937408118ecaaee1772246559955ced2d45d42be0439773b47f5bdab0dd0b53b56732d3d05a9ba03c8c96749b3bc68433aba9963920f217f26cc91bace95eb786958b3020d53c51f18b0c96042f51f5d43542b4c91b6081314dd674d30d50b52f4f703759536c144ed0d52e20af6ac1aa44afe3c87682b48536cc9057992314dd6745fc186d58649a6bb8d585e9a60bb93ed58d59a530ced5d51f55d47)
(br 177
(pk 7 11 0x57cbfb021862e66d8ed36a11f3b40813b51f704a9b2a9c847d8b0c5a3e0f13b57365432ac384a861861b0e6e8ed62c1866e8ed06e9161ba8fb0e2f6caae6d0847da50810c32843743b4a147d950af23e18356da1355c108f89b61c1e49505e99206398757de1284db0c9142192254d53b43141876bcbfae6063a165b8409868fb2a6eb52a68355772fe2cc65476832a6e95e1863b5776bc3b45dd750a99da59c5ddaf6557f6053d)
(br 158
(pk 7 9 0xad9ba3b5950618ef5d40f75ad670bf9ba3bd5b6542846486182ccc305392a639aa78812a3c98611209f26c85324324684358f26a9dece95e0d53c413e6a94259c2cc5b8779aa6983b4871661715d43c4ccba26959d5bccb)
(pk 7 10 0xef61c05eb56ceb0269830cee8ed68408f2bcc301a4f119f18a50986778ab8ce8c761ced65539014277aeace8538cb062d7b079254c33741b11469bb3a04ddcf6749b5ecef2bc0af56c4392a17e2bd5702f5ab0a155c2ae2ae47902579867886a81d32bd9d62cc33bcd301e59d2bc5586a8ab16734cb53dd47))))
(br 182
(br 158
(pk 5 7 0x2c6068475325750dd1da5ab020648ea3420af325812b57517f0dd2bc3247d2d4e7)
(br 160
(pk 6 9 0x56cb38ad96739c59d8b0b88ef95e59c5c4b3b16cf8b99ab5fd631a931605798aca84b8a3704cb1ad163654c5ae6b787385e8ef1ba51859d9b0698bb314e736d87)
(pk 7 11 0x1ba0ca98a738629ba9081ba578d3059ce7614bd2d41ba5783a8dd484b398aad890836dc53155f19d17f0478c95dcbf39c33e4583259d59cdd0cd81bcc56accb0dd0dd674af5bc0db6acbd23e0dd2fc6d8648694db1bacf86eace62b3a0910e71e4ef0d597ab78604f10db39d9f5d4d305e48b39c34c459ba17a19f26c8b02f23c96a459da08b3b4875d45d426da90dd17a0e0b3e19567da326c8f34cdb55d47)))
(br 158
(pk 6 11 0xb78bf0a92bc5982bd7f0af1922e21760a1166d595ebb87d2d5a905db5e2b618756d6767c6bdab654e7177031cad0d5aee73861d6b374af6bc59c5d85dc59d95374af5fd81)
(br 166
(pk 7 10 0x6145ccc584a8bf9aaba8d0826c5d51f68585245d11b51733aac3839cd3afeba812a0811e4a10eab56349bad0b0ad481766e92a0af59d5b35604a9ba5f8314e70d4a4259cdd2bd7303494232428ced18518759cdd47d9505e8909bac2861462d7f2f43b4c95d581)
(pk 6 9 0x5e9da04a91a6b5a93742fce7057d7930ad5aa632a62c0ed5d5775fc5dc2ead598762c2b6caace19932a57afe738da8dab3e2feba817ecf97f6d5a905d4af04ab9e5f9ce12a362b39ba0bf9466e8c736d955cd41))))))))
(br 177
(br 166
(br 192
(br 97
(br 186
(pk 6 9 0x749cd0e95ac651cd3421d2b58bfb2a508c29cd05e9b632a6ace9285f506a5ab11f2fecb9d232e36db10bf8eab2ee6b2ad98cb8caafead839a4a8ca94a325d50a111f17f6bca5614ed)
(br 122
(pk 6 7 0x2be12a11e2bcadbc666861ca10950c392a5dabe0bd28461cb1335ad10b0af0dc9424a8d78794a1655ad5fd3d)
(pk 7 12 0x15b1da1da7053d0e934e18b57c3757f78c17a61dcd6b435abfa7a4a86d93d1874841c21bb47ce928435e6b5732fe6e879d7f4f4956545fc2ed5f195176748afa421a91dd6e43b56b1b96557f4f42f4294e913d026ce14f48b0579c25b8516946ccd69950e10e8a3e7482be639d2d09210db17f3a462ce16b5cd0639b63b434c2f451b7674b725085795f1d20d5b5ebf8684bb19731d5f2846e428cb70cab2eea861dcd0a1655ad47cdd25585)))
(pk 7 10 0x1eb285cd0b10509ba9eb0a35e0a15fce0b2a6684f50b054cc97549908faa6b58192ba9ce8b9ea2162feca885854d6b5d4382bfb2a6688b835a69a1654d873d430e8b8c29a60cd5fc4f45b51734d5317f062ca734d8742dcb1ac064a2e7388599aba847d870db11f15f36ccd45dad5cc33417ac285e9ea6982ea5e9ea0c7614e95ac32c638e73b531))
(br 186
(br 102
(pk 6 9 0x5fcad85fdb36d4b582a5d565454c32c54db5754ed68431462ccab721da6b4790bfa2e23eb5836c64b5acabc2d48768d6b4a1532f46b4f53240ed6d4bd3c5b1)
(br 97
(pk 7 9 0x504dc8bf36c684654af39c0a165cdb0af39ddb08fb2a1aa39c61439cca9428fb6e5d836c244e72a4314dc88f856ce75fcbb6b40bd684e906283c922d09da3426c4b70a50bfb723cb52c2b4a2ce57c57dab0caaae0cf98ef5b5632a32abfab6173614ed6842ce5fd95057b56c5890859cd8b42c2b6617f614ed6e4f1)
(pk 6 9 0x117057a2e738d686aa2e12a17f1fcdb1a6a0873ab65d830a5791639c6145e9a6788748f119706db66c7854836d7f6cda150531)))
(br 194
(br 216
(br 122
(pk 6 8 0xdb0d5b3e5da2e0f763c23c6ea2e11633e6d823d1f59cc36cc63cb3839cb39868fab60738f747db711f10b2653903756747c9c8b3b5aca8da8cab2e16259d0b0b71cb59dad7b587)
(pk 7 11 0x39c36cb71b959c1ba5b82bc8f97613a6e856caf3c567654324176349bad483746d9762421b9655673c4d501dab39e25e86d82dda539c3b436c28ced69479076ace7898a1b627adb848b4a1ee468598c786b22cf135531063c2a51f016e6a9eec3b4a538ed214e1))
(br 156
(pk 7 9 0x36c2e6509c218e1c12859f0e0b865cc14262b72bf9861ad37423e8598f6942fe6d8b3869a3e61b7235a2164c8d69c21ce2cebf91f30da161c2bc33eb38639d28f87397f03663bace6e8ca863b5274a3ec386acbd0ca863b728f9d219f6a4dd25517)
(pk 7 10 0xca81ba4ab2aea8cab5227a63c3146ab0e0ed4c44f43a49e9221d21aa76a621da2141869e952709160749228b8bf8bf9cec396ed08d98768bf986b587b8c3ad63b41aa11f6cd0b61d3108fb6616b5fdb905eb662be3a49eb72244bb30df96a5a5)))
(br 212
(pk 6 9 0x30e63c30e0a51b4f5784c92423aa1da63cc902945898a6ea426688b98706198a6e80bd23d8f3d41ba18f1bcbd3d5670c1995704c55053908f97a2fe19f56d8f17f0c563d83705a5)
(pk 7 10 0x31e5e9e20c1b56bf86295b63da51830c7a822fe618c5694057986294cd3c42943d4c5505954e41e21e25ea820c5997504bd06d8f13146b4cd655391870e0bd6bf86e85e8c59da6d8cf98a9c8cd01ced698f3154106ab5ac3a62d2b720c36541e22ce618cd3b450428248bca6a81b653afe5045055b3d5bd06688fab66a8bf8bd0ed054b3e61bd62166b43b4a9334c5695a1)))))
(br 158
(br 160
(br 186
(pk 7 12 0x65c3c45fc354af39dab0db0bb03c4af1b32ed99254d563c3b45782deb3b32dc82ed670ed5fce730c2c42ec2ecdab726a86d81ce2e9a62fe0d32bdeb0da82edb563d77078b6adcbbe6a92a31e0bb3543c59f1b51b915e78b1eb3b66cc8648db0409921626dade19234cf15c4f5)
(pk 7 11 0x4c45282147d3c45bc64d3b6542bc324d30b136c34c0dd2c4204428e7325bd06196a1ba58b62579e20b39b128c579862ce3625a81677ad9964cc934c66410a58b626dade7a81c2c79da0dd5c4a51aa316326b38d386a9e236a1aafb834cc391eb3b26c7830ec7b520816a461dc169d6f3d41b6c782d5ad5fc39c32434cb56b58b0b54c411e7a87a865b4eb7876839cc90ed32da7036c8f73d9363dc16956d))
(br 175
(pk 6 8 0xc5b6235e1ea788186539e2c5b6a362c28768618ed0ed18659830a6a9e2989961aa5acf55d41864eced0d6b725ad8b0bfb325ac5ad3b4c56d)
(br 169
(pk 7 11 0x17f6543b5bd68464c204638e73b5990ed15a2d618f664ed32c3b4739860e72045bcc32d67aaea0d8b0a2ea61c655973d56f5c42ee768b3b2a0ed73459d870e12d66cc7697ec7861d0b1310ed2623fb2e0b52cc6d8b597e7bafe16a30a0c36559739ab889885a98e768bf8186f28f75fc2d461b2eca8d68704b5186c38568ca8ca99761cc36e58528432e2ce4a8cb9a66196b17f02dcc36e59761cf55bd81)
(pk 7 11 0x19739ab7ae20639c2c08c09ce37669c39d75031ce1605c128463c384e718e7496706ad755dc15ec0afe1673d46c42ead5aeec0ade61b2a27663cb382b41cee5b62c78caafec0b0e0bf10265845881050ade0bf28408f334a1255776045fd3b30c2fc4ec4ecc323cbb0cb31ced))))
(br 182
(br 160
(br 186
(pk 6 9 0x1950cfb5ab786b57f054b2a3b56f6ac1e26296718f2a4356d98b39da5eb420f12ded683c59f2deca83b5ad5fc17f1d55bc911e25e85e84885e9766db5a31e755b33d5b9)
(br 156
(pk 7 11 0x17a33e5fc67cc539c39c2fc73b4a7093b06994617a7b9ea06e59f245a50c51c16953b0cb1463dc5fc3725d8d4b0eb79b67ab060bd30e7a836d3b316d281871dcad06d86d2b5b53d40f52ecdb1831da72db9695c10ea8b12f40c567c3147975418a306408f2d2b820ad95e1766d9b91ba7a82d4816d5676a58f05f96a0d336c8109d9b60bf294e12a595)
(br 210
(pk 7 10 0x814c433e639c205d85dbeee7b1e19639e7aade1da1ea654d68fe1ad1fcbb5fcdb0b7869b1e18ec98c78db0548c761ce12cdc101aa3c85e922dc9eabc89d8d54c4f702f265ade15b67c1ee98baac7b4e05ab5a708e09ad0a9314ed5fcbf)
(pk 7 8 0x326c78bc878ae2cf8c38b8b1e3b8cf98f0b8b1e3b94a04d94ac984d84d95e1763c55b060c9b64c63db561cbd3540eec985e8b39e21cec991e3160bd34c372699e2d38cf9df06d4b123d6764d8f0d6bbe35ac385e55b1c161da75bcf5))))
(pk 7 10 0xccace0cd31cf115f35ae683c4bd0789dacc8cb9937546642d581326daaf25ac17f45c2d4e16d484469452ba23326adf530c2fef299f6e41ceca8858dcb56cf8c386559f30e73b8219739d6763c67c8f842c6d847da92ce73b0e11f654739dac7ab69c857861cbb69c61c61d6747c0c391e6a9ee32a63d6755d3b))
(br 186
(br 160
(br 152
(pk 7 10 0x5bc2f46d9d764d670bd1b65bd97057ace7382fed9b620953559906d946d0ae602bd7f314e705fd990bb7f4953542ce5fcbb0bd0bd5c4a336d8f07385e9b61b6c5b1e31e1d236c7f0764db0b9bfa6ab324a81eaccb2eb8ade3621b60ba3266d8cb9aa4ab320bb2c5ad5fdab)
(br 122
(pk 7 10 0x19962cb383b9af2bc34c2ec0de699e2b3862cb39e257b1e3260b98d79666a92acc8628f11761766db5abf8ca8186b7b2a31ed9ae616f6640fe17a4a8c793669bbe31e19513669adeb8b1616e18f64c2bd8b6e41b6c5b5a0bb1af3166a92accafee6832ab79a62de32a6d8fe32a0772bd9f1cd0284bb24478b726b57f6cd79)
(pk 6 8 0x1761b35e436c5bced5fc62cbf8bf94e0955fcbb39db919f2de17a332f5afe1d216f65ced17f6cd796ac1b55fc18ee6ade685d1074ade17e3c5b365573)))
(pk 0 0 0x0))
(pk 6 10 0xb7b262d6c08242698698698b998e7096a0af39c6cdab07095eb9834ce70589427082f4e11d2d2a3e19f7356f30d7716f54d39)))))
(br 171
(br 182
(br 157
(pk 7 11 0xe10dd2fe61850c0ca538c574587017a6a94e3b5d163c356618274c972c61c68dab65c34a618d587f3145c5871e57f0ed03759520470423c3759d61c670c3275cb2ecdb0618bb5ec6543846e986c38386df97605db7eb595e0dc9aa27cbb36d8f1991b361c0b35ecc309c87330caf0cb0cd996458fe3426ccbb6fd7f59c27c30eb59aa0e08bd6d42d53135427c4d8cc9310e0b726548f29cdb63cf7)
(br 152
(br 169
(pk 6 9 0x5ac1c2458569a66187085e4db3147905986593e768d301ccb316f30d990c334d673c4302cc8d307383b51f32c326bc9a6d98386bfb323662f2e1b2e116cd986b3824c152ca966cc8d53dcb5)
(br 163
(pk 6 10 0x1e4cd1a66d863ce70619c2668f72d436c7882ea458a90a9384bf0d53dcb56543462e2cf8ccbae1750d53dcb51e2cabaa17e36c1165f8d53ddbf5e42fe2fe356ef99645863c5fc8b32ccd1711a52741e4cd36ced)
(pk 7 11 0x1b931e0cd3b46d93e30eaf836d5f05db1e1b61b6dfabeeb8ee0c099a1aa7b96a1ee0cd1ee5ab3e5c4c7b0ee083c43358757cc7b560db3145bcba8638d53dcb5654122724c08628f2dc8ea8cab82d28d983b5a11a15d56702bcc3704354685752f4cd3c54d)))
(br 156
(br 122
(pk 7 11 0x2f423d8f39d2108b1a62fe57cdb16f2be909863521b60796a4664cd06ad4334d2130d5f0db04d9b64f90b026d2129c485ab39d8f011ed5bea618738204c31bf0b56a4bd34d210e13dd7761c3c42f431430da336d5f121023d2139da363c0b52f5215dd7906181acaf334f101963158f39d212d595)
(br 112
(pk 6 8 0x658bf0ed1e463cdd0859b62ee7bb4a5282bcc30c32862ee599a60dd30c42c2bcc333432aad8cc9955e48f97ecf8714d359cb5)
(br 102
(pk 7 12 0xc31e57f054bd26e82a4791e276832c484c3374186cc85e88fb32d59da5a81163c9ba16f1863c9b6069aee61810e619ba36d170a51527685a8ed6d41021ba1ba5aa42d481b68b94a2ee76b3225b561b96643b58f29abf98a1523ea7948fb32047c67664ed3c595)
(pk 6 9 0x2fc29a3c9a517a6d81ddbf2865dc57cb3a426e86e86ea421621ce375215dcb50485ab61c3746dafe382242375a966cca86e822cdd48461c699b6af82f46e97e19539c6ea4239e1796add50b5484484dd0dd34c755dcc5))))
(br 161
(br 97
(br 175
(pk 6 8 0x1b6354664ba82b4d367d810d19215e45c42eda37241b65d86fcf10db2edbb3463b8908375217541e20a5694dd485716ad87)
(pk 7 11 0xc38205c965430e7881ad872d4040b4a359ce3759548577076b0219919a5d81953354734c4846545f061334bb23c3742ec568ee0dd484664cd654af5dd9f0db2ea1b968d53033a3bb46ccaee2ce28e332332bab9a1ea3b5a53345d4cf9b609d3326ea42caade07ab82bb81a6478ca95ebb99a05e90269817a604b5334ed5d51f))
(br 102
(pk 6 10 0x5a9aa1872d4b31950bb05ec9b68d6f0d5a2eaf8f613632a09b14e529926e86488f9367693e63835425c5d49b2f4f10cd95e7084084797a0b53859505395e2ee54d5f45c8734c0896545e9360bb23cafa2e3b4db)
(pk 7 10 0x1aa32a59c216578bb63ce703c9aa0c90c92f4f707897a90867cf702b4f12f52161c990f710e2ce408908c097154cbd1210bb63ce72d4d306733e32631e67cd326c31e4db0e0ea2ed1736c22e07726cb534c31c34d6f59c604152da854b2a53854c64d7714c2f454b0e5a9ee18e14e3d4d336ce1)))
(br 163
(br 102
(pk 7 11 0x30c75430c6d83c9daccaea05798632a6d82d48106197768c793b427c698654af30cf1665e503323c9b62fe4582f48f34c5c59530c1c21b61b6528f2d28578d31990d5afe3c8d336cc90605f55c411669445664dd45c3145f82942e2bf916659b91e4649dace85dc870bfb364588b9a609b0bd23cd33020ed25cccafe61869817a8b9a6788ea84f8cd916cc83c85e99914d23c8b30ced5d51f)
(br 97
(pk 7 10 0x5fcca8bcbb603c952458295813742d4549c2e086285fdbd69447c2fef2af25a97a19b5fc23ebf87ab02d187382f4b50bd38478b6a37a7aaf25885e49d0629791e5a918117a02f5a568c725811d48f34cdb0b10bc9ce54876b3219d0da08fb368bbea23e1e249b2accb5215208747dcd0a90a976c8b18145c23e23e48b32ca8a985bca96557975575)
(pk 7 10 0x45af26585e82f5a905897abc99617a69aea0b7af25e9ee0972c41a6538c782f5a5275171d4db02bd1732c11f26cb534c45c63c604d2af2152354cb22c604bc8604bd45c6048b34cbf0a736c5dc6985dc7f1a61aa16a694d322d793dce1)))
(br 97
(pk 7 10 0x47c485bf090b2aba833595090b2a19a654bf6fd7b1a50e69eae480d2de87ab92e09520db2a4315a50cd3c4bd5fc18a9088f9955d457c3aa66a3e0dd2ec4859559d870d28d2995725c15fda90f10668cfb927ab821ba0a9334f52ea8fb0218167c2ea59cf12f436c67c3b664acede8738feace0afbb66d8e7755752a579)
(pk 7 11 0x529810c0a3e36c5ac6a9eed28408ca8408bd724909920a569416262a426e86e8e7a420d563c63d5318f1ee5d5955ac1b65486a82ccd33c4bd45c3145e9dad088f9c10f123ebab0266832a66823cbd78420439cbd724c91ba06d932655c90668b3aea7897a39a2ce0f770595724655752a5a101aa3084b8992a5db324152655d53c57905d992078baa648ba8f12f579067d796cc16b67df5725c1604f5)))))))
(br 186
(br 152
(br 202
(pk 6 9 0x3c415a294f103aad65a9d205346f136619426d81a4734a70a917f204c328418a3a862902081152bf98678815ec798a08b1525f84d8cb9a64aa8e1a69a96a738788a38d49730a150c95664d5)
(br 191
(pk 5 8 0xd4839ccb0db0254b5795a930d3503c5a94d5870a6b5266579)
(pk 7 12 0x2ecf71e26a8db29c34c3dcd52d41e2578a38bc9476640f134669a86c3abe05db0e74a3e6181ce5a97a15f50c1d13c53574c1353c4c30d313535461a3ee4b52087063b3a6187396a3c4bd5e46119719f50c5dc5dd990e5ae2cb9861a539c25431cf1171336a1b5228618e39aa6baa05996a7483fae8abe78a6a23e0d199d3c4675d157d436841ea1d2745a50e69d2afa86b8986c383c4c31aa366c78d48739523c54d5e5ab)))
(pk 6 9 0x60422e342f0873992d486f4a105d942d4af22f23a65e553604bd18f0c3af28b86a5cd1a13c5ab0cd1a9255950c78afb42bc85289565581754f5))
(br 166
(pk 7 11 0x1b61927b815e619c217a30e619b60708d522db302bcc33846d815e6183f9b6d9b825487b87096208f36c2ecb128436cc92f5bd67c1aa488dc90a0f5142489760e13d41b67a86d98a5086db9a54a6212a4d42545cd355fc0af56d6b057b3e5ad35704325790c31da2fe4a854b2a0e71b65e86d9da9aa622fe2f25fd870c30bd05e942619a666867d79023d9f2f45e55f34cdb06993209f61c13eb9b925385d96b374f73d581)
(br 152
(pk 5 8 0x5e838847c7166434a5a8f2618769960c396f30ce90ca96ab39a60f22ec699950793b4db)
(pk 7 12 0xf72ec3a459c790c3ace579ce0579ce5d859d810e91c918759c9f2ec1872ed672bcc33740bb37476b7a6584f8324790e708f3246acc361c97037457ce88aa3258730cbb36c22c5ac7895e0bb32430e5798673857861c8b04c9e21625fc5fcb7bc6c095e6182ecaf0cb0bb19257a2e17617661b0e738c3821cdd192ca9a6b382cc538b597a699ee027cc359d8117f0705955bdc926c42c08f7058704784facec39761926998645d9f36cf5)))))
(br 156
(br 166
(br 182
(pk 7 9 0x5e57b0588cd0dd6a51f03bcdb3d57961c0dd30c47cc7036cd323e6198a0629866d8334bd34cf561d5f02f4f550418a618f55ec66c1eabc81b36d585375a963c35ada86281cebf98ac29861ad2f408f2f4d30a92ecc33d5b961d67)
(pk 6 11 0x47d6715f5e411f2f2c38618dd05e9d2d2af6ad85e5871ad1794d4d357d810bdab633e1e23740db0469766eae6cf986c3ace2be2cebd8284db0e15ec7bb3ebc82f61865e5872855b0bc9b6050986d68cd34d5f604f5))
(br 182
(br 173
(br 183
(pk 7 9 0xcab1e31cf10dd08118e7696a1c150419a5589b09b15a204d32d4e10af33e1d534d9519d11f6158717914630a5e8708dd47dcd17918711f1a6d598aaf8654c519f5e465573504c309e9a635242cdb0b38b397a6996a1a673c346deb3608147c9eb9a1ba0ee4f4d357cc302b45eb5abc8bc83758f6a567504f5)
(pk 7 12 0x57cdd11f27a7387a8a095f4ec18a3755f30cdb05dcaf23e6e85a82bd7323eca99a30233a5791f0ceace1868f9ba7098e14108f936167614ad2d4e108fb1e2825785e93d179485773d43560c52059d0c530a1213144db3a7787aa3ebb847cdd0bd0bd1dcc504b98a374f557cc334d870af0af10b09b3851f09e95e73b0e23e0d347c769c21bf6ac67cc519f674c30785ab70419acfb3a1a68fb0ebb8314478bb39c1213d423ccd61cd363d7b))
(pk 6 9 0x1761767a9b61ea90b0e1b61620dc8ca5d9b6c381ea1446a5a330d8734c770c39ba15a1ba908334c52c4d36ac59c30c18669a861b61e120418690b520812d59934d873d53d))
(br 194
(pk 7 10 0x1ee31ec3830c34c6b4dc92a0b734c61b0e5a942b780bd187604b56b56f5e459c59cd30d33dcf502cb2a0b395e618578d681c5ad61cc331c6546b45d34cb519f0bd0af0bf31d9f2d433ebbb4a1b61c2bd8604cf9b6b78b79670774ef5dd2134cf55e55b)
(pk 7 11 0x5a8699ea034cb509530ce128416e5a8708b517f33a17f3845ab2ac3832ace8b234659cce92a699867aade0e92d419f31d870af5ec2de5085bccf98e2545496aca9c21cf61c36c35ae7986b78334a167415373d8759cf556c0b1605871ab1cd61cd306cd670d362c33aaf96f30ca10ecb5a5aaa6057c0f2284a367d9d31d87030d9f7356f56c34c1b6adb4a1b605bcd330ca154c0d336cc356ce13d579))))
(br 122
(pk 7 12 0x1e4c336d6f0db0c306e8374936acc361cd357c066b6269abe08d2bc57c362ad95e6e8ca9b6b78142669e219730c7b8789a6a9b0e0579861b6186cab32b7816a13a6e986afb0eb686d817454d9534cb506a42ec254489a6d09e22bedcad61b928427c2ec59ace1762a6279160aa509e2619aaba85ec13237247b3e699860c3ace12a284d30b13bc5d4b3866b3ab7986ad804ab2ad39ba618f70b534d536053d)
(pk 6 11 0x6eace54caf816a698c38db2f55f50c356d49812f61ce07d324754a56058753432a57830e61aa62f633aad95ec0832ab79962de0db2f55f50c0186789025798a15ec0af617a0c32bcef0af2ce6e98161d4d5b4cd))))))
(br 155
(br 174
(br 142
(br 90
(br 236
(pk 6 8 0x54c7581fc3ad7f57ce70af93b3341269f8b1a427396e15f5249d8a989d99a758bb8caa427382b5533dcc90649ce0eb5cc3ac1be56aea598abaa65f82ee5bae613b314b3334ed)
(br 68
(pk 7 9 0x3b4cd05e96e324484e703b9926fb020eb2d6d78738df7143b47b85ac6b4cd6d5af665490df1493b426c3b4b30930eb5dc3562c1d6498759660c73dcd51f416e1667699a4ab522e6604335a50eb1aa1ce908fa0a499acc87381dcc937d816d5c1)
(br 250
(pk 7 11 0x704a4873d8b07d70403357f795b5255f10bf11e1f48509d8a39c27ba92cc857c18b334254d367d4738435e1be4f8ca2423e855873b1656854c9db8a59992c085fcb9b622fe5cd99048a8ec08147384913345ad8152435ada8590e1204604a170435)
(br 40
(pk 7 13 0x485c175433e6b57907392a48469dd117f0df0eb1dcc96b4314384f75ad816d46b409f51c1931dcc96b5816d5751d5173704714df81f5c573413b5ac62d7334ada8bf96b735f10d5afe1a55fdc90c53348566419351d951ad7141a62ad4716b1ad0255476b49b62de16d407598abf96b6d44ec28e4a9bb38415364d2119a64b8ae6b0217f2d67b8b58cf9217158152419ada8c0aea3ca0e72ac325756054709308b6b455ccd0a15d4ed5e611)
(pk 7 9 0x5dc62db534c34c9f9ce06393f255b53ac2ee69817ac59c2669217a43dc19a6f9462b60bf2f5533ac2f25d4e71791935dd491b51c2c09a6a386f8604d30b9b2a10e4ecab0abb161a6cab927b9c2b58bc870ae60e15cd9f1730795e417921ca10df1e5e133431c284cd5d4ed)))))
(br 210
(br 98
(pk 7 11 0x14234c18736d9f5cc67c2c66d9429d82dc992422e62c634d5b36ce70519b61b66981b6cf9a6b986da761631a6ad82ed630749221d2a0966769ce18834ce713b2e65585cc4ece92dc5e44fc4ed631bcdb56c5dc2ee748bf96336dab2ae0eb5dc58d854ec4ec4fd9f5cced1cc3b436c61cbf13b28da30a3afe2845585fcbb9d273b2613f3b455c28cdb61d7327c1d2738ab8519c13a5a11475e57b)
(br 106
(pk 7 11 0x2642923592217a19f17abc9221ab6a0c592230e724e0942d085b8669da346a39775e4651792921767b86d82dce71b65d9222fe6843dc90b521ee4857905e5756ac2cc55b160b32bc2cc61d4931c2d7f4a11f40b5a9290855826dc15acf726434c4d82fdab62c6ad792442441ee30b922421a6e48e485dcb19c96ac796842bc76af2328535a1036d4d34dc90b34848528585)
(pk 6 8 0xd19573342e6356c2b4219a51c36ca95e4bd1b502ccdb55ccd1790d31a119a32b6a5e8ea29a3343847d17319f36c16e0be4697e14d6840f269b92509c21473dc1527b9b606f2a4244d3234bd61485)))
(br 160
(pk 7 10 0x30e5bc35ad1ae603c9d2bb8c98c9b82b9baa04ec793a5771ad0c3b3ebbae6da8bb98b0e72e616b7258736c16b725873dcd505bae61ce1e49d9b66d59905d82bc9519f69cd33a4bf830e15eb190a64a760af15a31415ad89a9254e90e905498ae0b3e3823146a495018ad890a648244c5062b82429b6fdb5ab9b2a0b365c69d8b18b2fe0a3b16d6869aee1d758da76ace71a35cd75)
(br 100
(br 98
(pk 7 11 0x2eed09812841460ed214eb2dc2c6c0979285ad18507149973414269b0ac083ad870c3b6a30e6fb260af10a36a3e9d639cb76852109f0654bc90acc86c5790ca90accbb20df54c5e4851535dda164c2bc264bb0970fa17a4c9d61770de579ce5b86548536a38ae68d383ada75cdd93023321871bc1e5d57346042bcbd6d5a14ece915306993629c58c356518d39d6c38de508cc86f84b8bb1364fb0e0df61d634ecdb)
(br 106
(pk 7 11 0x89023c8506995e50b4217e21450af23281567b8f2077745210a48b34841ee57890936276e085f890936c586d9670e90a2422424b87b8a492e438525212bca16146d4bc86a4792f2153276559ee24229ad889085ccab3dda9654850612921ee1666d92e1ee484af2847d)
(br 66
(pk 7 11 0x13b0af4840bb07caf3a41eec0b5a1733dd4d17b0d32f6d593b059a7e17f2e6579d22fe35ab98b9bfa7b861c61cf755d211f5a90a68adb4e58c2ac58c8f142dd861d531812a670b926d81a161daf525211530302caa8e5ad932a6558b596313b54d873dc5dc5987687b9d90f717ee0b326c58b05f949276cc84ecdb16b2767bb62f284fc23c509c26d89d868d6b604f77243dc6f97719351d217d585)
(pk 6 8 0x1213a43427757705598b54de160435639238abfb02508c08e71423925eb16c28684bd2ae6041bcab873d4715f06d97e37dcf54d8178579))))
(br 80
(pk 7 10 0xa69ad714bc8352315ad0bc8f2e2b426a8708535ad314356bb97b0fa30e18e7787b95e6a8385731c96845dcb9a9a4ab52ca817ac0b42195157794956a5750bb9aa1ee152c587bb922c61eed5aeac28708458f70379ee6d84f98b2542a6bf87b8c5b3e4a9c2c2b0230e5dc724428d08bfb922c61aa4c9ee0f7725216bd85525f5)
(pk 7 10 0x39ccf8e96d54d05fda77159913b2f25cc2e673b4e0b713b36c39da71a5b517717374c2ee73b4eeab420c529a0bf19451c99525b50abaa67543145ddcf1af1dc09f62d5754c95684d50c597e0a3af2328bc8db1cf1ce292bc97e488484b31c513b54c39da162c953542766d834c34d5b39da73158502a4bf3848d))))))
(br 117
(br 115
(br 95
(pk 7 13 0x6e8468db0bd90a27e58cbdb166e8ba8d5aa658c58d7b0a09b69c98aca83747f030a6494218516a50ab6e086e84d4892bc1d575675eb19b0b50dd22d996fc31418a4c9ba1522b6b18bf89a9125799220858c54ca39e26282a64590a26a2658b1532c62c6bd98a6e8d2c08284bd1530458fe0e632a3da7e5b816abba66a385ccb1a7227e1bc7336cc52444fc2d44aac617a0bfa7e5b859a6a4ab5a15e1cc56d63066d7751d3367ce1)
(br 109
(pk 6 9 0x2be69869aa60d360433a9a86eafef49122be1731c9282bf98acaa7215b2a6628ad99218a3245515f34c60437d530d49daafac615b34c5e5634fda7)
(br 144
(pk 6 8 0x1770af5d4142b19ba2c62c6c28d482bc64d475ed9d5d4c90b18fe09e1812c65b8feaf8599be13634c2bd7b51cc5)
(pk 7 10 0x1ec913b4c50d48fa56c2cced0af0af8a65989f9371599213f2cc1a129c4db3e1d529d3f31432a9f8cf91e69b4e0d4b5654cbd0ce9222a67889f8b72842ee655a15ec1226d4c08a2122c296a6292a00aad392a50ac61812545dc12adab0a0952bd812d4d30b52c615e285950af16a7089f95301f47526c0fad398507d5d4a158ca90d315e1a60fa3023a8579c229b3a3b4b33253d))))
(br 109
(br 160
(pk 6 9 0xce942708598bfb822fe61db50f713f31c33e7bbd6ce99216e2a47ad9b375730549922f57513b13b0d2b169c9220cd98eb98cf8698c772539654c5)
(pk 7 11 0x17328e13f5cc5256327aaf8ab96f0bd3dc4fd731751ee27e13f31cdd5cc6966c37c57c1cc3dc8515f14d9d0bf61cb30f70598e11d4931a70ef3dc852a43343dc3dc6f604bd1630d596eaf8ab97e6e8bc9630df604605c50bd0ed38434c5fcf760585066b3258c0bd3dc6f0d38866f8a38f75fcafb02ba819d604d7aea6f8e48c0aea7787b86fd5766458c7b8628f71a5815fd9528553))
(br 112
(br 157
(pk 5 9 0x2d40decd8c9aee578469810bb95e2a60b52bd77665353a42e6cd9ee6482d4a707f2dccd)
(pk 7 11 0xc9830aa4b7632ad685249e8fe27ab78aab18318538632fcd303792a0f65a82546f07b2d53d2bc30ab184b0d893d58c7b017a63b4ab185a9a61a658d3d24d5f02fc851572d4c90d31572fd35069cf73243a55f24c35a16ac0ac617a57c0d65f96a6996ea98bb862c9530ad08498f7027a64b2acd8648319a61d299aee57b3a14d6154905e95e1a61421a62295ebb82f4d30bf3dd5360547))
(br 100
(br 157
(pk 6 10 0xf60fa49aee0cd3b55f0379466fac607b66c33ec9aee07b19f5cd9b0c985cc7d6753505e98ac0856c6bda91542e6778facaaee7495e10e2e67785cd9b2bcf7)
(br 163
(pk 6 10 0x2ea142c28cd0509a63345dc505950930bab5a19f4d5776a46c45b80923e90249b2ac995ece8c285086749995e3e85b87b3357552434c19d64d3d2bc1e335657aee3d86f86acef3dc3dcd354d81)
(br 169
(pk 7 8 0xc5ae62ee2dd9d24c2dc33a548ea508ab8abaf22ae2dd7533417ec383fafe1cb5fc930705c95fc3b4d0aeaabb2a2ea1fc58d5f0d5ac65f81fcb30993bcd315f30e0fe6996e27a34e7b9750f716e1ee699de0a62c6908d39ab5d55f24d81)
(pk 7 9 0x61c5d4cd5242825d47f0baa92b782ec90b0e5ccef154292319a632a0449d21f4932d40ee7481dce96542d4932341fc2c6b78a63d95e0575dc0cd58cb304b966284d378c292a08c61420a6b18f62c648458d75058cbb1632cc431210bba6a2d4e9155a9058c7b6ad8124d5f))))
(pk 5 8 0x2fc5d4a986fa7602f59b5d5330afac69d90e0bd2fc4ec8d0bb8a9936298a493b1ccb52dccd)))))
(br 112
(br 106
(br 123
(pk 4 6 0x4aa662665e8b5ae64ec37c2fd530bf51cd3)
(pk 7 11 0xca9a109a95e2a62e69a98e0a9922bc995099aa6ce9a6bb84fcaf1be34216e08529c935cc5cd9d34d8b0c7063ae60932bd332ac1365e812dcb45c858bb829d8b57c0616745eaeea392669b3e156177674d304d8870d48bd674ab34d470b30578f217a5a9a65b99a2c62a61572c633ab78df8d6b59352ccdf0a1193166a496331c30a7384d850a6a2160dd42d5717b39c9562c122615490d091a26a1225394216e0af61c6308d6d5416757734d3d))
(br 154
(br 192
(br 100
(pk 6 8 0x31c6f8739ad073b365ac16a37c9f64d3d2bc2a604488a57aee9e9a62762d66d84eca3051a8e1bf61d6b64c9f0ab8c3b16bf8df54cf7)
(pk 7 11 0x1a614d2fdad0bfbca2fe5e4511ad684f706987d0d40d21bc28c4f8fa6384a9e854cf7057cbb8afb8a4ab3e0f705f90a6faa6d6b3a1be1f41535fcc70953d7d42a60d6b169e9a612a3169e84f8c396630ebbbc207bafe9ebea5f8a25a8578a90f71531658b054cf71f45cc5cc9f0f754ca131c28462d5334cdd))
(pk 7 10 0x19b1730b35ecaf0a98db55c55cbf0b5aae2d4bd3dc2e6cc9790352b992a5a8a38d0abe9e9ce6980796a4a9b3a29a67c37e67d873a57331c2f46fccfae60a39ce5a9d21920c96a4e74f4d35dc0df2bc7b86f827ac997366cbb95ed486f86f9b63dd993253b))
(br 90
(br 194
(pk 6 9 0x3b434d4713f0c0b82302c59be0f61667397e1773b4142a98ca9635ad8131c32ad894916b1af0b32b595604d34f427617e156c993ea384ec5991a1664fad60b36044ecdf0698be58cbf54cf7)
(br 110
(pk 6 10 0x36a0952fc5aca09a6e28d681462c8e92fc14264c9331c17eb59a6e2b020a90b23a4bf0c092615e27ac09566388586b440b1616e24ce902849331c54c817040c2428810853a5b55cc2fd8134d95)
(br 250
(pk 7 10 0xa382485dd3d4e5c10c70a12ae668b993b73458ce2a922762767483aeca92ac5857d7302cccd55d8b5fc5ccc9aeedab3206989f07bafe599929e815e2a67bafecaa8e0bf51c34d5f71581076ae6276525770d3604276a3b4a2e617e55c0ed2fd8b5cc8507bafec08d8834d476053d1773021a6738ed18151dc165435)
(br 40
(pk 7 10 0x1495dc272d69563b412a3b45cc5fc5fde175dad2159907bad66b58115735a16b75c3a4ed0ed6b59969419f34d772e62ee03e9d25bae62e61a6bba72e081575accd08d38ae684ed6b16b26c26c4085f8b59a64a90adab1639a6545acc99496d5776646b451c51dab1ad069a8e34613ed7ad69ebc2ca8d6856c75735c560611)
(pk 6 7 0x2e65dced13b292a087b87bad6c089d8bb86fa76b59ad6946042ccf705192a2ee3b4b32fc5acbb98e2a62debb8bb84ab02a388597310b6056b34d95)))))
(br 74
(br 210
(pk 7 14 0x2ee14623c342378ed1ee36c39cb72ccbf011a5793d5ad771490a739cb701e41cc1a8b98e21c90a185664591dac5853851caf39d772fc0e95cd7731ca119f141184505c9091091615a9048b0a235a12f410b0489423756b55da917b0b59772bc3dd3b6c4396b587b9cb66c34d776a59d04514716e2c8d688d1e42ee6382858b17f0a3276b993e6d8fa15731ced664cd)
(br 202
(br 110
(pk 6 8 0x9e8e91812845f82bc7bb3a0b23423486d8578aa54c1549f604a131c3166757307d6640fa50834caf6c44fce4957185a902b9d24f42dc54cdb0a151d9d604cd)
(pk 7 12 0x5dce4859855c16b35e3498ec084ad0a7a055c392158b0e75dc10a27a5f92227a9cb421774e54d6a41ee64c2cdaf6042de4289eaee35a1b61eea3bcac0b3a15e0e2538b986d8a9342c098e302068c6f4f451d9f6059d0d086253476b165fb0afa942067d4734d7719f099aee5f9ce02bcd33a4b709f8bf62cdb5cd41))
(pk 6 8 0x1390e61f11c4a734c67ca698e2ee332684245816741a10c48d1dac597e3161992fc8d73431c2fd8b0c7284dd)))
(br 66
(br 202
(br 102
(pk 7 11 0x1ba089325b151c27c2b4db55c55c4fcd8b161923759d05f9922a66e87682fdb5177375c933ecc850a72e0827cdb0ab13e748534a1177375c90648c59baa6b5ad4ae61473a436c34c8967455c7482acdd0ab1f5c11471c90ad54d57674c9063ad61566d82acc90f736cdd0db06eb767256b06f9b60df3dc9f51d9d28581)
(br 100
(pk 7 10 0x2c64785588b9465082bcc76b41424f80a166dc9605470df2e634c10ec0956a99ee0d317f54dc90518bf62d73047baa2e6df85586e83eb5a1baccb82392ce942c09b630215617e5cca3063956579ba15a1ee2481a656902c9b6a3922ee1ee2bdc96845dc5786d4d315e3aeb5b26d885ad930579ba18b02ce85dce4bc20ab1576ec612242ac51831cab2bcdd6a4e9)
(pk 7 11 0x13f14216b05b8fa6d9ba09f5ac27c54c3dd6b2ace9085854cf727d8136ca131c14e16ea09b60f76fc0db1dae4ae61658b073a82479521b62b46040db5cc490b262c3b45172585057b4218e36c490a21da36dad1a17259d284bf)))
(pk 7 9 0x768a397a0a91acdd051b7e15628cb18d62c6479921a63b422e51992508a68bd0a93745345685686f9521be4d8d61561be5f8548a997e2686995a479922760bac08cd853a16cf8518539a64ec31c37cd3605c9284db13b16b64c4ec2ad6b5cc34ca393b2346049d89db2616b27655ae6cd84ecc954cf7))
(pk 0 0 0x0))))))
(br 157
(br 102
(pk 6 10 0x599aa1ee0df5ec2d6459ee6a8bb81566486e9b67bae60c9b3a6f8215733bd7b655b118706d9ee2be1b677b46b99776640833bc27cdf026c9f37cb532437c2143dcc91731ee6e93e0a3374c536d81)
(br 72
(pk 6 8 0xd0b6a16e15e5985b867cf1684bb6546a851d810b53b42ecd537c16b314605576640d52ec9f1bec386155f1850bb284df58cdb)
(pk 7 10 0x2ec354ef05d858dab1632ecb335434e10a6bd9558cc937c0d398a1a756cc937d6336c0bb0ef5ad930df58cd53dc16339c58cdf3245dcbd82c66eb0ad4837d930d8af6b1b2a6a8bb97309f2c66f8166bdb26062aee5ecbb58c064b5218acab3ebdae6739d2033e42b2ab9a8217327cdd16337c5ac27d730b1b5e07d325952ecd53dcaf)))
(pk 7 12 0xed36c36cb9834c6047b2d43b4d5525ad02dcc7744cbad60afb5abc86f82fdc12ea648b597ac0aa604fbae298579660752bcc9045caf0b31565a9927485b8ad85195e649ba1871e458cbd05bac62ea1e210a649aa59a927685b8ba8292baa2e16f6748709551cd5059a2e1172bcd5324f10b715322e08f142a4aea0872bc5cc5d5491dcb5324e934c28c2bc5bcbd02244b2bc54c9b324d33bd77)))))
(br 186
(br 142
(pk 6 10 0xc799a37c6a463d7906fb52c29955ac0b98cabc9921420a9b6e1a1195fd285791792fe5397a32a37dd555c5e465c33ad2b3eaf8c987abbe1970d517e3166fb5618364d7f39ced1830db244332d59733b57958d41)
(br 122
(br 164
(pk 5 8 0x4cc3549fa7ab5899aa631e5aca9aae1b60eb2dc6dbbeb1863d570db58c1a66696354c8f)
(br 166
(pk 6 8 0x5cc1b934d8762d6b18b32a3166840a1614ef605530df0c939c324735813155b4cc42c999950a9baa3aae6b0214216b284bd6a557)
(pk 7 9 0x16b58cd08d094a2ae1ceb1b2a3421b6325630b50b53246855765455c55d8b22e362112ca96a4abaa33a57c192978739be12f54d9558c3361622d55368c16aa9b2aabb32181174204c0b2a11229437cbb36c55cce834da90ef6e42ecf15ac1e2488b10d3284df355210f10e7062b3a0cc96250b166faa60b734c0a36e56f36c6643546d850b2ed786d87f315df05fc342499e2649d60355b92856f36d2f58d41)))
(br 117
(br 109
(pk 6 8 0xe737c3254915b2be9f86547694218a0c5284ed66c12662dab54c66cf755c2b66f8739da1b968d491950df2be76824c2c4bb39d2f50563)
(br 115
(br 98
(pk 6 8 0x2a434e48b1617e1be07f2a4bf51d9554c4bc6546b4ed2d475425ec9ba225ecab4eb1834e1be6059b67c63c6faa6998c085cd951812f5fd55d4d)
(pk 7 11 0xb34d4504538a097a6983b8a10ab85a9267696612128426a5a966ca851ca90548ad94232a660a91941d4b32d434e548a9a6620b0203189e5485eca92bc50454c4ccb1bcaa497919405dac6a08589be40854d630909be0ba329421ab29254d6364ca926c1930ca8864ccb9b86548ea13555c6052f2d4b31f4c9))
(pk 7 13 0x2543c4254a17554d02d4b754c2d4a9ac6a499a13356c5042de76a92b18bb94114128458cc089f8c0ac6d3926af899a8e2661572d46bc2aee4afe9990e0c08feb185257f0bd292e7a665b87881fcb362cb1825cb3058c90a92c996ede8b18f11a764ca51571333bc4cc12e59aaec7b2a0afae6755570b328e16e77a66c0926a98505634bcc9)))
(pk 6 9 0x1810b595332549037d5336c5ac1be6d876b32a9aae0bc9b65185985996e36a694db35416632e6da7ab58768699d208f2d412a5a9da5baee35e0ed326c1afe1b61b60a5284ed665dd19373d5352563))))
(br 194
(br 166
(pk 6 10 0x17ead839d5b0c09eeb59ea3161b61ea789c967c475a50b9b4a18a316d89ea2f61492e664b621b661c1b6d7a92366b9b4a8ead69f862c70b0e0999420c7a66cf8db31432a78af27584bd7b0db7dcf556d39)
(br 164
(br 177
(pk 7 11 0x5ac22e64836ca53b46315f2de16b5bd930910ccad63b4635fdcb07b99216a4a8a997761c6f436d1d3b41dac1b2630619972c60cbbb3ebf89e9531a112120c3029e8dea3a4d95a11d1e527ae8b4a266ccb96b59420df384665cb1870ed60d930951532eec38ed6c44f48e9531b934213d5dc412b4192306708f718c99b9607b91ac186f8c09a53853d6d56b2cdaf06496a3b42f65ba3a11d57c76ad61215ac6cd8364d79)
(pk 6 10 0x758474759bed788eaf21a50bf3b42acdf4753f57c1875fc0f736c6fafe64a3a055b26694f70db66c5e5b519d2e6bfa7e4cd6b))
(pk 6 10 0x31cb53853956c0df62c4bcb5873d8762db554d63039cc512f3c40c72dd2f3840b16559f1a536c16e1732dcbf3060b72fc25ec982752f2dd81734b53855b4e579)))
(br 188
(br 142
(br 166
(pk 5 8 0x2a46a8a4ad61aa0db6cc316d99953a5d70db1490bb39c14936ca742cd367c314314c960557)
(pk 7 11 0x19360ca965436c31460c67da72f59d6941836ac1665e9d2d2abe1736641b6c18bf9da3063265e84fcc1b2635b56d2ac62be33eab85bc5f8990abbc250a426a8ab86d9d204d8ca548b199d2841b6c18778eb1632dd5f6e41d6d98cfac61be18e599635ade93342d6242c99a628e12f57cb73342c65b8388a38f292f5ac656f4e12d451cab83dd6b0ef2beabb661b61b63e85b8db33460d8758cd569549))
(pk 7 12 0x65436ac399f1d299813f0fa2ebca50409a2e9925482dc7d1571bf19a28254a72da94a1d51b4334bd27e55c73437d3f6c4d53842ae28254a7209cab62a6ab8ab9811571414e4b1214a9654302ad93f0af845b0297836ca12becfa7217a1b632a73b3eab98a75935))
(br 166
(pk 7 11 0x1c10bd18a37d5b03d5cd37d5f0498a997e1ce7a81ce578668bbb4a5092ad482a619f2e65f9ce7598ae0ab60f70f75fc3dcbf92a382ca9c213e34c32a57b060d3324f73d56b4cc06db66e081ee75aa6c3885a6613339c34cc386fc6fdcf7059542d9f5cc36d5f0d2b7607b9366d8698db0db192e4a3a778ca836cef3d5735ad57)
(br 158
(br 177
(pk 7 9 0x2a64bc62cd78c5baad6b0e06fab670b4a1b64bc16aa9afeca86d86d8214df16664a760739be648334c90325972cce12d4a902d5972cc952b45ac1b33259539c1a65ac6bcc95dc37ce75242d43a43245ab169785a8909d21eec5afe19217e1ee649b61ab1c165db339cdf54db5)
(pk 7 10 0xa99be1ea32a2b4e112f17734db30d363cb556c3d43d553051cdf0b7942ce9eaada4219b5bc3465d8549950af0f76fd3506f95e589921b610b2bc6f8d60c936cef3d414a6495304a99aca8598fa052a925a8aa14a07b96a54b2a35e36c5f824d5334d352b4e15ad57))
(pk 6 10 0x15e07799a1ea698669b609b34cb997ab58b59870d1ad6dd8afb3eab834260d6b31c0b531d836d46857358da50d79b62a639c37cdb3ac3920c92cd533dc2be6f83249f09f1dc37d535acdb38535)))))))
(br 160
(br 174
(br 157
(br 187
(br 123
(pk 6 9 0xe103c8932544f8509de1732ec778b186748d5ccaf5acd507d07d2a40b993ec3976748e499d0ef5b46bc27d9f0ef75d733ac3ac1c24f9d25a829cbb0ab0ab5ccef354c9)
(pk 7 10 0x27a3747113d1953a4c91a115e0af2cc2bcc93a427cd3a7a73872da70396e0ab6d394639c1af6653d57c56c32a1953a5b130d73061a72186649ce0f2035ace378cbad6618e76bcaf58c064b3ac3857ae6cf827d951c215f58c0e161d5b2e657992748196579920b330c57d6318764cb54f4eb))
(br 195
(br 110
(pk 7 11 0x1675b5ad061b522ceb6b8a0db5b43c5b50102619e2342186b3a72d484e4db5b5c5314392b68e48f11675b5a909b13f36c7884c84299216d325b513f185c9674d519f1be2bc0a1674e930c3423dd9d2343dc3156d0db1e2ce9aaa28b98e296a15e5b4f706d9ad1a160d730d7b425cc37cc359c1366a8b98e48a92e6579927bb3a27a0c93ad7369d95)
(br 209
(pk 5 9 0x306748324e907736cbb06d9aa324f75cc674b8b3e098b9218a6dadaaf8748648e93ad3f)
(br 231
(pk 7 9 0x30ce72bc27c5a86484f5a73b4d50af13d1392bd6313d15e619ce02853958c9136cbb05ccaf0af2d4e90bb35428a7089b36cf70324db26c1927389c874b4e319762e2a9827c4d8b38e92d4c905799236cc528c0c556d6d15b59ca98b38adb4eb18b6967062adad38b699516d1e436cd56758330cdf)
(pk 7 16 0x1b69fada0df69d630e91633dc2347b8386ce9aa9e9beb5815ed09d22da0c528c2f400e4b36d4d292e76834b2a62bb2488e136c60c5b5630e905d9927bae6d38c18342244df60d670db1ee33e1c23a4f72bd736740bb5cc2e65595e6a81a926cd52ccdf5ac85))))
(br 159
(br 193
(br 202
(pk 7 11 0x1ee1ce62825c4d8c66a842c254e7315a1048826c852cc2844896e6a8b681021a5c93425487cda12459d0a116d73c764e4829ce73ac851369c98a6d826c8523a5b47040dd724856c55b1a13ca10a1d659dd708515210210a54bae6e873c85685c9674c9)
(br 210
(pk 6 9 0x1af0af1220d5122cea92eb8598af18ae0836c76b2e3ae3aecb862b82adac619f354314ce832dc14755b5c402f497354cb75c7046749104bb264d8c536c5c42f4324eb08e9926f81964e5d725c474ab36cc528d6d)
(pk 7 9 0x1e5048b3ab687256d025da7475a1036cbd1dab6b3a5184a81b63381eed5bae4dadace9aa076b321664c57132c26c58c59bae0b3254ed0b31b12e2469c15ac37c10a23ab8b621be3759d25cdb3545b439c7596e2624e4db0ab16e17a37ced1cf1ba19d5cc9336ca3315b5)))
(pk 7 11 0x6d8eb9975b4b5837da90971bf0654cb1bf28dc367c28c4bbae4d9b6ad85986e9b61c23325c4709aa7b873832c5b9aa0cfb3a759927b865cc51c90b3192d88649b10b198a48b9e428628b7374db6557316b0e75cc166b9ace3260b325c25c16662922ca86283f9661c2649463757336d8b))
(pk 7 12 0xb51b608754c6c46e986b8b5606e89f2bcc90cb9a16bd630342d59ba61b160ca8e66d8654bb0d7976d595e342b18518675f506e8c5674392e7b6ab682cced16d315e5028cc92bd956ac0a3684c51956bc73ce758cdf60d67))))
(br 164
(br 186
(pk 7 11 0x5e812a3b4d2b5ec1876b32e881d5a5073952177244d507397a16b244d57259d5b43b428e5e85e87d4285dd3247d7457719b0c18bfaee5485eb92ceada75873885ae60e75fc0c309726ce769c0d5255630ce9961ee254d54fd8317f065db13324aac6bbbae5b8173724c9afe0cb7256f66c19f25c6d4a31965e867418e509eebf9aac19b60ef5dcc3817ae496e069ba25eb3a06397a65cb76c4615ad31)
(br 106
(br 152
(pk 7 10 0x6187091a0b1afe5bb4a011ada926b1b0e16b7157f02535615e057a66bbb3a4687385a96ed2b065f82556316f09558da51c104a912284b75dcf70c704c92e050b92255a56ad830a1062048b0657d9d07d13f245c9067d3f2c6c195f255a55fcdb)
(pk 7 10 0x956bc0bf9426db4a3e8c38d2b32d4860c24c2d4f158d87061d830db725a52cc236c18c1afe0f216e489b6ceada1a560c3dc60cda92ab58285c909e9a64882cd9d19f5ad995dc4f4e48e48d2922ceada708d08f70e4b0e30e7b8ee1872845ac5acf71dc5acc38bb85ad870c3ad67b8eedab32d782eedab3217f06d05acf71c4b56d5991746645ac5fc2ad832d67b932285c97051d))
(pk 7 12 0xe908d08d284e10b7860cb719b3066d95270a620e13dc1ee59ae633e23ab193160c3262be59a3a1c21313b4c9b06faaee1c207d325ad262070ad67b8b1b068eb4a1e51731ee98afee28d2837ebf87bb92d2b0613d072cb7ac6d3b4ac38b1870a7e64c1567083ac8932469d47695831931876d43dc27e55b062d60b2d6b0ed2966e08e4860dc92dd315b4b5)))
(br 185
(br 162
(br 109
(pk 7 11 0x58d95034c384dd18ecabaec397e186272f78384d36fd6f01ee5b9ab6c46643dc8db2abfb921cd2542159d0b316f42cad11b0eb216534a1315ad54c326698385c153418a18ad48e12158b050a361423dd6f0c50c514d284c74fceb0b79a661b361ee23634ca68699866e864c664a167c5fcc331d6b)
(br 181
(pk 7 11 0x30e063b52ee9c16641861866eae20dd70436ac3bd6ccbce5343750b0c30c32cc8587090b674e903e830e4cb3a33a392cc8cc8e25095e6a8166bf8724d7aee39a388b3664a1384f713f0eeb6a46867c3b47099f774a10638cf8ee4f87696642c857044fccb85dc579c24fdc10704e167d0b67567)
(pk 7 11 0xa116674869d9f42c1d2779ad0eb18730d7f54c2cea68b785bcdd3a50b0e935aa98c387492617eb187b87bb0e535530d88704e924d4d07bb320dd3a5950a92fc0a13a5c10e11aaccafeb1aee1630d362c1ba69b0e5fa16eb96e0cca66332b1aee16f11d61d536b40c358d7759c58c314c33a4ed)))
(br 186
(pk 7 11 0xed5b48e874a6232a5b457c3a430cc18b1a1673bae30658c42cb19866da621d234e34eca8c19b6989994746f069ada1950e2b4ed08e4b3ab69d632609558ce94745ac27cdb17f0bf9d6afa9a16b34c2de6998685869d973321a727e57c95685634c5a31951875b42feca86d8684a906d95262b3ab69d62d642c354354db0d897a2d4e930c36ceb4c4c7)
(br 202
(br 109
(br 66
(pk 7 14 0x3243998a1d218b14cc50e935a0bb3a4ad0c9152628fae082a4d699227e58cc55b41a65b59f04fcab051a7e4f9922362166997ec585f8c70bfb6a15233e50b828bac67083dd7f08d87bb8abf81f4c52dab7b9219d16ee480a91f4c9092df803eb92ce9925353f1de5086e82ccc5204b77040ef7259d0dd0c3b3a649eef5b060ce942e4831417e1065094d31dc14fdd766ceb)
(pk 6 9 0xb19a66186185bcc3284034a6254942639c2054942709ba3462c627c659860a125c48824531142d1a3a6a82c63ad395bc53458d1d0cb2c634cc373c2841a53931c196b18eb374c5))
(br 208
(pk 7 10 0x33e5f85dc69d6f59c0c54e4af0950955dcbf67d6306198a13f34e2fcc539c30c428858990c33c4c53a425467c5f9ce3dcd54c45b434e27e2ced392a7398a0d8b065f8bb8d192a7381f485142254f7354324249d28e8738c385f81423e96e7bb920bf124e90748fa129920a930c2ccb70c30b70b34e5832fc1925b82bc5530ce9314eb)
(br 100
(pk 7 11 0x199474758758759427483a48510b4756703166e90a7087643b25b4853dd533adc90dd0bbbb27480732acd53dc0af2b42247d0c56a4853a51d0284c70c759c1ba674a13dc34c4f8bb98e7490a70bf60c73849f85b8eb01426390a7085fc9f96e75b92c188e84998a1ce15e1deada3a11b142ad831caf61ce1214bf1710931c2e48bb833a42b9275b067b84f8569b52bc2bc1021f4b73ac8e98a15e15e35277ab615e31c4f9c23ac853a5d7)
(pk 7 12 0x30e2b6236d4842caf64c3ad875fc3523ad7f7247b88b84c48b1872fd0b069a16c9b3e0348618b5185310b53ace914d0e145c1ba61a16b381c2a69633a42c6e7ace1c21633756711d2c674a2e2c631c58caf01ce5798aa6865c186d5b5e57ac674834c5983557f24ce10930932bc332daafeb19eebb8b385f9ba18a1165fcc30d32bce942c61c2664fce706c4c52bce94c439ceb09505f92aa68392548956d4853858375cb7))))
(br 218
(br 98
(pk 7 10 0x17767da104e5872ee57da10bf0bbb3ed8ae2d483b4c90b517760c5dc264dd67cbf0b196e6dada1b60ed5dc17ebbb42488c58324c367c74cdb030cf15c4e96a4192498b70bd067da758ce716e5f8769b6b69d610b61c5fd9f0758a370583079045b62b89d22e266434eb1b0e13f2c62a669d876b4c1b463782a458db15c424c58c5792a30659c916840d39cecfb42534691711631de54c58d87684bd5dd1d)
(pk 7 9 0x7d057b3eb38bf8b1b3e1966dada16319d74cb70bb8bb966ce8598f75b56b38459cd18b38698f71a1254bd5dd1d18b0b1ace04a9a6b38458b190b59cbf62ce10316cfb620dd3a43e9d6d487b96b0b33b51d5c43ac215ad13f0b1b3e0b7715ad2fd8b5b4b5))
(br 226
(br 98
(pk 7 11 0x649a104e475375a91a716ad68c38c396e6d8d486482dcb56b466cdb5b4eb10b03acdb7244fc75b5a1670b88f2749863ad871bc39c7590a2161b67598e988d68578c38b793f1cd8b1871876b5a36841daaf9a31a91a959c4d16719f167175c10eb1671d6af876842ce759d316a4856651d)
(pk 7 12 0xaf3246d82dd672da7087b87b86db9e14216766457da916b7f49531c36c64c95142e88e205acc7255672cd3105b479346d082cc9510acca3a15f6a40ed255c94c41561424a81bab5acee09c210a8e87b8af9a707090a09531ccf8eeb5ace98b320bf1c962dad5b4b5))
(pk 7 11 0xeb92a8e8cb9c94c4b6b5212236c7086d8b34c59d18704aace04ab3ebb95e02bd77255671b648a62091352262d187359f0d315e59aee4aa3ad0815ec9a6230e1e2c9b521d61830c98d23b4857651d6c419b64cdb0352ebb0e5f88eb26d6ada1da1d2d4833ec1a6617ec3824c34ec197e2be6dbae75adace8c381d2bbb527586a5a70c9b5a1d6c1b463620cb60cb3b4ebba3a0cfb0ed3869ce910b31c67d7764d31684c5))))))
(br 206
(br 87
(br 162
(pk 7 14 0x70a663361ce375a159c1d2998708d53743261bae0ace46ad601026fb428bace1ba3a418eb3b26b5b0e0f397e1d2618d50cda661cf59d936540de1be7398ad6a8e0d559c0e937cdd30c3741860744dfbd644bca5f91a1672a5c53843dc37cdd355335ad7f0b3b560875ad9f0ddacec980f27091a3561eee88b36546acb58b5ace0b5966b38f7704d54cd77)
(br 152
(pk 6 8 0xd50749ceeb87484d9aad082dd0b042cb731d834fc2f4306cb88d87099761d3d13d0e160c5998e19f1d164d3d0f15d5773556b)
(br 117
(pk 6 9 0x3dd6d05b58319532d4732416e152a39c20a360c738392b6b069f85fc4f57764c70c67c24d7f704b6b06a399242806f30d955dc0de619460bd0816557f1830e92dd774e4c5)
(pk 7 12 0x2f42723684e4e71473426f8de1de27273aee374c50cb0628df1e5670cb2fcd506996e1c960c187725835dc5dc3a59306c4a33a58359cc90bb952362748998a97254705bb0619334cbfad617e17f0d3244892f5770a3ace0de1a64385f899986a3aeeca92a17e2dc0d33754759c694368e09bab58e486946d2456d0951262663a8c185fc874cc3dc4a8392bfa661e90957d57f60da526c09ef59bb0d31eed2b3ea384a8dd3a23d23dda55ad77354e1))))
(br 94
(pk 7 12 0x39cd08788e71b6684c50db17721c3c42fc9f264d50284ed74451d8b0649a17256d09cafe1b6af85d5a50c3b424e41de51996e8aee0649d2bbb520bf03328cc927202448732d756856d314eb16b0a39460f70bf34db12257708d97e18757c7242d6cfb165f9a605972417f5ac930bf34d773dcd53842ec16b1d45bb065f821c489126d80bb27dd739c326cf86d9462161d6c18659b6bfa7e19f1966d8d5b42af8d8906b921dd6b5d531)
(br 101
(br 162
(pk 6 9 0xe11e5331ee1673841ee5b9aa33e3dd952fc2dc0df284e12b413f5aca3a66cf86f86ad472d699837c6ea6661ace099936e49ee08a0817259509f89f8d2ca98a1be2a68d9c20cd8c7724a113f244d536d7f)
(pk 7 11 0x648375ab3142fc6283aebf98a1aad0aea9986a836d5f3151b17f0d3192bb82fc2dc790bf34d77354e103dd951c95b4c905fca138433e1ee9eaee0bf46c7bafe0f75dc51c2a4a99eebfbd60f77256d324850e89da1ce28451c916545fc245a15b424c10ab699233e352bf9865198a75857da11772141641955fc851245d457d3d6643065dcbf15f4f460c6db4a27e2beba8cfafe0d367d7721c9135531))
(br 112
(pk 5 7 0x30d472fc15361ca297e758618c937c2dcb683555f5dcd3)
(br 117
(pk 6 7 0x5f81645497e2fea29ba1834fc4f5a70f10438fa54aea648514a91221835b416e9fafe6d833ebb92639630e3069f8c65fb4e15205bb2a9fb061955fcdb4e4c5)
(pk 7 12 0x342548c9059cd31832b60792fc458e286eb921bad0aced58598e66fb4e1ba9c98a13f30e6d8c99535fc34d7717f2ee0df2ee748bb8b759da71670ca9bebf83a5955dd3930d450514c30e934c34c34c74aea4489f2b433e34d770df05bb069f93613f36c57cbb1532660674cd772fc9135531))))))
(br 115
(br 213
(br 186
(pk 7 10 0x62dd10df30eb68619931a62e2b18d19a15b51d06856359c14236cd357c5b4b3aee988b38b1afe03b59730d6773c2da5fd6326c6c457dc90b1858db5474bb16d16d314eb3b4392b6b42bbb4e17e3426f8b385b4ed37d630bb8b1bcabf84384396a3156d3ac2c6b38725675b51d03555f15f326b682c63faeeb3b4210b37cdb4c4cb)
(br 184
(br 211
(pk 6 8 0x1aa5140bb204c5474648ca96d1d616d4fcb775c61c1d6a9a7a09fb626e9313a5c50c1997042b6ac5b9e1632ec4f4eb5dced)
(pk 7 12 0x8e8a99335158b1a35fc1d6a9851d8b4fc4c4a29d2c98bf83b5313a426242a7a5a85dd3109fb323a447470d456c58b0a398364c5dcb35fc64c374748da83ba62bb238a6ea8ad8b162624f418a75a8e3260da98a98b069fafe3989e8bb8eb6a48e8a984f4714a1664ed4c4b57a44c4306e09312fc17f1cc64ccf92e9f82625082a49b131285cf314df36ccb))
(br 182
(pk 7 11 0x5dda93923066a4ed0c30d35dda10ed0d398662873cc32d418a5993318373dc90c99b55dda91c568479062b0e1dac18c18e2b8216762cc1b42d3858c3ad3f704df80df1e4ed60c60ce28c1a8ee0b5a2ced4afe5f8bb830d676b4715a91a50d568459c2cd870df54dc969d3d13f025d834fc4c4df5fc32a2cec18c19d6629454e4db)
(br 202
(pk 6 9 0x2c6186578b1815e4a98670b9ec1ace1a661c2727493d2bc34c27c7f30e4f41a9214e175cc9064a661d26999351c19f34d671396a458d3d68577)
(pk 7 11 0x15f2ce1d660c6d459963272b3875a7abb80e68e9660afa6276824445a3a629864e469c4743b53160d3f1a707ade53b58314514536d390c31834fc1aac195e5bac60a91966d4ed069c196f4abe98b4a9e8da860d3f2726d98a1b6a29d6bf86e88e9a560c59c59d1d0c9ace6284cdbf316d28774755c159d455dda1)))))
(br 227
(br 186
(pk 6 10 0xaf06fafe488ca899b16b6865458d771991c927af5bcabf860c9b2eec58c989f98b1a532af2b92b69d61935fc62d6d4740d39832dd7f58c4fc142698eb57da3133032e69a7ab18355954cda15dd31)
(br 182
(pk 6 8 0xc565460c9fb4e30635260d635fc32427e65a8a354153685932622f860cafac634cb736c61c61c5fd632dc30e58d7f4c53d)
(br 184
(pk 6 11 0x1831d25aab60ea2c65bb1609889f99f5158b16327e658a393f27cdb14513f27c5a9d2c98b18b186d56362cbf0769be3169f8e488eab61c928aa999562cd33a41d6b1a7ad3864c98b3261c60cc986db0e75851d934fd7f)
(pk 7 11 0x2bd31316da8ad82bd31316dab421b53ac316dab321873ac3169995eca83b664c62dcf654af0c51931b14cc77b2a699d24f5770c31fb54c1833acc3074b26a395e0c526223aa3b269f86fc1226a84f4ed2d53117c1b67596e1870b515eb196e1bf2622f860d632de0d13417758da904c44c5e16d58364c1b61b62a8af3acb72140eb60c34a775a7306b197e13f13f6b5451634c451432a9c98a759b615307d2d4eb0b196a355314f4a16657f))))
(br 195
(pk 6 10 0xb1ace352ca8382b69b62b674830647ac6055b2a579bab3b2605dcd368d3116d075b46bb8a9b5a2eed0868d317fc9f0bb8262afb6ad1b925aaea2ea0d49c16857756c65434675837c8f58c0df705634c53d5b5a7)
(pk 7 11 0xd1857a663624f42bcb393d685630bba6658c0509aa98ac69eaea16d58c4c4342d3ac6b38ba829ad19a6cf867caf098b46baa6613d32e34e4f5a16bc70417e3825c53d2a4c967d635dd950b1ada56c56ce90af19f34c2c6d0acebb859da15d593070ace39eb693d0315955b57503ac3adbb062a72e0adacaa7e15e32ab3813d69dc15c56d0655c167c0eb705954fd5b58d83))))
(br 94
(br 186
(pk 6 9 0x1b6316e881da65bca1b6c59d61da36c36c6d061da73145fd8b3ac725a15b41ad24cc99d217e1a661d530d2b92a3b16386b381d43ea5bb1659dc95b51d0b3b920cb725ad0af99b59db10cf97776459d6d68531)
(pk 7 12 0x2a40db4759356c5dc1b68e8c3a62b3b42326183725a7352b681b6ad8c9adad48bb8cf9631e2b3b426a8788fab920cb0ed69dc931459da903158b3ac36c36c6d31606a06d69cc53ad6d0e9074b16eb8629b68e854a62b8b6a3161773145bd8b4747d4314db5c42d43dc2a56f076b065f9c21837ec1c2b7b9239208960ced794b301c9122fa9c2354b72fc6db1604b86f32ceb06987885b9d6c1b4e4e4bf17f18632466d3936cc55b5a5))
(br 191
(br 186
(pk 6 10 0x768b3ada1b55dc2441da48b320ed5dc3b5832dc19b1fcb69922da76bd6f29d62ce32616a598e4acedaa3a0a106ec6f284c536d31)
(br 204
(pk 7 11 0x7687693171436c262afb8a628c187091d2dcd51771472ee5fa8a1da1da6bceb04f4e298676a621310b7474db06da62e298a0dd734734ad0cd9b6374c55144d04f457c4f4eb30d313b41b60c30e6378eb3b53131438a98860d632dcd51670b73b424c6ed6717717768cbf51c5c4cd9b6a294202cc7d3acc9056a3a02f9d69ea627689882dcdb0db1dae2a3a6288e931064a3a5b9aa17e1672dd171af32635e99a8e2e266cdb51485)
(pk 7 11 0x18a386b384d858d9f2625f8f1061ace1dae296a18370c0c32bd671311e59b315c107696a31437e76a6217e0988c53b58319366df10b707696acd8c992e2fc85705a51670725c559cdd6a46a451c314eb5b416e33e6da7e8e8768f719333e6da8a3521834fd1d0f7515af15f05098a6d8514ad0c32d418ad49a5284ed4c571)))
(br 193
(pk 6 11 0x5bc5d55f4c447427e7696a2ea07246f1d4b53b5e50eb1a117112e1526484b8d2b42769463a8685c91b65b98a13f3b4df83b56f1634fd934c56d0e795e195384354f70c73b57706d4e0b32684ed58d67)
(pk 7 10 0xebac62da7b8a39314f410b58d67098adeb680c554c54da37256d16d23a0c536d3159d950ebb2a2be2cefaada0c3332b3a3acbaea05d5a15b56f1750ed4c45149eab61756841da8e8b18f615e6196eb3b323d64c44f55b0c5262b6899821cd30c32663ddaf2bc3844f8c72fd676543147b870830d9b0e157cb34f409cb3257b5e57d6765d77)))))))))
(br 186
(br 177
(br 164
(br 152
(pk 7 10 0x9fb661d34fd931a336ac78cb8cbb622160a5695930e719336d834fc64c2fddf0db1beb8b1e3086986fb1e30c5c46b4a136ca30d30df294664d998630606f9aa50b1e6db560d53bad9817e529d21ce1ce789aae88366739e202fdb332cf12f5ad06d82fcf71a7774d52559906cce763c3547481226ab4a738658d52d4b76c57f)
(br 122
(pk 7 11 0xb89becb8c19b35e4366bf837e012e25ac31c6993d6cd9705a9ce06f0ee28cd32f42cc34c39cbb254d513d1be15a29412a6997a0e7254d53c60163c8b0bcafe63c63c35ebf8cbae239b4a0c7b5a354c917934d6f2dc34c16e3de0d35416f63d430739aa36daf6e41b6d7860cdb5e5df13f0b71b6d78d30d50399366d9ced980c7204bd734324f15c593)
(br 97
(pk 7 9 0x7683549102856f05d942529dad7aee34e1b53c57709e86d971695af5bd830d7ba20f16bcaf0d3bae5c4df07acc76bc27a768d35dcd68b58d79dad3adecb869d991af6e41b6d2bca1da1da0ed1ccd532c6cc37ced69dd11990748b5255a50bc8758b79dad78de1225fc2e5b837ced0951f46643c41f4ed6bccb7ad7f)
(pk 7 10 0xc7b5e2e217e3c5b321cc916f19916f2e63b85d8769f52a40ed2a58f6f5af1795b4c92dc2842f21762a47d6ccc90cb19207d6f45e43e8bd32ca91d45fc1967890e0cb1795b4870f40dab5ede992b8864cdf3b4b539c0a10a12ec7d32464c5e56d2f40fa5cca109f85090616f2dcbf63dbd294db))))
(br 234
(br 201
(br 115
(pk 6 10 0x1a32f21796e46102e2e7ace6f81b69897697863db5058a626d5bd23c2ce978b68b8b9a6fb4ed58b68b697967c25e498e98e9b32152bc962b9b2a16737d53)
(br 105
(pk 7 12 0x950f5354324354b137c4c47a98a0db3143542626a96e1ea6d92a2da342bc86598a5e9220bd6e45cd951951142c43d4c904ab6a5b51d0f53546846d86a8c91b63998a1b62e2589be3c83d41627b9b64a86d86d9625e922fc83680db2453f184bd0d9b6a1b53545eb424abc22ce02ce6498e7aa169f87a9a15bc1452c57363d99)
(pk 7 10 0x63c1b6c7a6236a3b4c90f50ed32c63c6d52f3acb51a127a28627ecc8ccb2ee682f4f55e41ea638b69aa2a66596a25e3465b58f097af27a99218f54c978c78e68df294db09325e1961ee6a96e5a86d58f0eb0c736cf5325af20c24c8b81ee7a87ab42978dc8dcade2c58f36c2164bdd70cb63cb51a11da0c736d2f32573)))
(br 183
(pk 7 13 0x1d61d2b98638e6ae219957ceb17134cf50979ea0f56b5973060d5af23dd2f062ae22a6a2996095244cc8b89922a6699eaca8ca8cb97a32a32abc8b9ace32e32e6546f2e61996e55f2842a665dcf34cf57ecdb1790d5b2e5e85dd970db2a639a52b32659da32e0c565435a6bdcb6657968434c36ca1034cd53d53d06f8e19b698b2e59c314514d30db1ea50da35b44bc5b4db0515b9735955cd8f)
(br 111
(br 199
(pk 6 10 0xd586d9ea1aa9e8b88b11b61422e27386d94662a6218a60c18a54b6ab68cf8548b882a45797e1f8de176152665451995c4b10b103c962b88648af2a6116d4058b5e509b60871eb2e2d598a3546cc355712c4e74c567)
(pk 7 10 0x2da32ab38cc9da0a9332bc86cc116d996261b2e2a60a518664a16b3b560b8962162162b89865281bcd506657135416732e57c59664b1284db3d467c2f2cf82a430cdb2c409d2a4c31bd6765431457c4fced5e58308e9311865482e261bae34e9e8619b6e7836dab0474a93246126c0ca98a439521315c40feafb661ea2e261b2a1713d53d36cb165ce7))
(pk 7 10 0x9791d0cb2fc3b418ab3b2a65c17a7bb1e509b619530c579ce2e62dac784741533ad8f2fcbd1972e61b91bd8f284db0c1a5e2e6c782da97b2a2e6c796227a579cedb81ce9883555f3d53d061a7a0e74f5770509b618673a5eca845898b561d22da6d9460d51b64786d868c95355314f58f19f2da1a60d359c950b392a73b2a1a62a458828cb15cd8f6dcbb))))
(br 184
(br 199
(pk 6 10 0xda82de509b60ba69b7a0d307a89ef5b6a5a86c41aa459e27aa7a36a1e29e8d2a621e26d41ce354df4c5eb65c1a6386b78738a137e0162c1b34c4d89957643aee7898b5ede8348d887acebc22349620bd3d4f16d567)
(br 213
(pk 7 15 0x5bc5bd930a10186e68b73d56f65465407898eccbae97b269e8c988595a0f557cc336a14a2deca83c5d90b11021be0f11be58bb2ee8b7837ca530dcd6642d458b621e2da9ea9e837cc30df6cc1a557ca136d3165c2fc35eb79421da34e6f8c1adf008a9897baec9b161f137c376ecb3214a0d278865498bb2cc8b78f11f13d5bd073b2a1b37f4f56c53d1a70102589ce7ac221a775d8b029545764f16d567)
(pk 6 10 0x197316309530df4f439ab786646bd3d4bd930c99be0b11066fa62058a62e6837db3774d89b54f5971992de2dc7359362cf5)))
(br 204
(br 122
(br 74
(pk 7 10 0x74cbb01bce98e66385bcc32eca136c05d9225b873861ade4096a6984c45d9ce1660de5b9a61b639a6987397618e39a739e20bb34c2ec6385989a789122de0b339d3f0684a131d2f1cdd30c3078912775310d9ace116eebca02a6399426394ae6b4e06f1cc2ec2241bc912dcd33dcd5)
(br 151
(pk 6 9 0x1b616e284d50af0830d797331cc936c6e45fd830b731c31c2e6419ee6d9aac9857c57cc936c31c32ae6863abe509aab78d78409ce354f1)
(br 162
(pk 6 9 0x1966f818f64c8118f1dd59ca136c142204db39c5d13f17637c31e6f84539cb11791a72d6e68699761861762c4e718f19736ca137cd5)
(pk 7 11 0x1a60bb196af9b62be64c5cc5cd8f13d57cbb13f3263a64fd673c454c22e57ca55e4df15f13f64c2bebc8cfb2a06d962dca7a5d8af832c32cb1204e706587b942589b66f8fe02c4ecbbacb9676ac2862ddab023d8f37d536d41a61626f8f287bbb306b56bc8af822cf10284b136cdf65c67c06f91e73b5e0f1205b56e4372f28295d36d58f59d3d0f5b3))))
(br 80
(pk 7 10 0xc56aca537c5bc294df037d7f735b93b4654658ed5cc3b41b662832cdb12ae692212a3259539c1963f8e68548fa3b231e1362db9a5299213d0b9af2629222e64f432dcd294ed3ac073b1ee9ae60d3b56bf83552f5cddd07694631ebfb2e1d90a9794e1b6612f6cc4bda75cd7951437c176136d6b1e152659b6069ca921c5d39c36c37d8f037d8f18f36dab7347353d06d9ee1a634236dab031da1765731cc9535531)
(br 220
(pk 7 10 0x14a7681dab39966180fa629da16a0c53b4cb30c2ce3b4cb0af1961da5abf252859c63dad39c1ceb399619639ced5145cc74ce70c78e764c950cb0df0d50599125aafe739da8eb6a0af9dabf83ad8f74c0d5081314e706a8c515e48ade288a52dc31439c529da31e057b1e589ce62d4564dcd)
(br 38
(pk 7 12 0x315a1073b42b9865c3b44c4d526dd163c63c775798041aa32d6f11d0648c339ced2a4b70fab4e098bbad396236ebb87d5a70cfb665897732c7958f0ecbfa7757359c3248e87b9aa39a12f735950f106db261aa5b8e6d1ae604a9aa988988619312a4b539c3546cc7640b537dd71cb695e56ad790ed28a28a6ab9a0ca0ed244356caa8a4c4c520447405d37cb5098962628a605d39c6548e9923f826c5d514a932e0d)
(pk 7 11 0x25e3542d45150b37c1aa5a86d9ee0f7354af5cc324254d5026cbb255310c7b2a4c407e4ed5fc1125bb56daa3a3661aac7a62ff96a7384c57f17f2dc57c75ce593179437c9899f7341676ccc30e772c23a649b6548cb8d0873b2635e5bafe2a65dc67db359c816ac06f98a738102e68b7794ed5fc15337deb0d98ec8de36698bcae1acec78d98a2b1e0c5654d986ccb757da3036d3157cc75cccb)))))
(br 214
(br 216
(pk 6 9 0x39c6cc0953d48139cf1036cd33d46ace70b769c1cec7839cf15fccb3142fe738c783145fb66659e25e831edc8bd24474d451970bd63d310989961da26232d8f8048b0c587a8c59cebf9760cb7656f2ddcd)
(br 220
(br 120
(pk 6 8 0x6986590262d450d345c12a6997a0579d69782edb50e998a6f481514e707398a16a28a22c39d93314eb0e73060c55b57f30ced)
(pk 7 11 0xed314bc834cf50ed6d5930e91621ea314db0a13b45cc6581b631e69ace62adafcade0a10c51fcdb0628d2474ed37c0733d4d312f12f2ece702bc2d52f314e70315452ecd30810f5054d676d442d6d514b137d8f0951951675144bcf5085ace28a50996628b687a8c32ecbd36c040b064399618a18330c63d45734a10af9be1861026f86f84a96a474735fce73b491))
(br 188
(pk 6 9 0x3d56f1cd1da18a3d47683b5a77e46d37c069996ec98a3663b47a8da1da17f6cc32cc507abb25a9765e922195764f119501b4a174439e7a8e89da48ade3c573)
(pk 7 10 0x988f216732c509da06587225e739ea7880eb4bcf13d418eb3ada64854cf50e74c41ce11664cf168c37cdb039cf15141e2a2863aceb683b4df0b38b3be2bf9e2da8f26598a1ea17634c6391228a18f39c2ecd59e29898a4a863cbf85bd9316d2fe63c9b244bb0519ea19334d31032adade8d58bf16d3b4cb3c4bd))))
(br 94
(br 254
(pk 6 9 0x366cb84bda560dab0b5b161b36ad9717328616e1e2da9ea1b66ad311972e6f586acb79774c56763db1078b1e65c0d33c58f59da1)
(br 201
(pk 7 10 0xe75fd83073a5ed397317f0c75cc6d41fccb18f10b5bd435b4744b9af2d0836c650f1294196629221a60c70a4a11b32445ac39d2f366789ea0613d4254176309b68e84fc4fcf5184d301a92205d24434c810d303148b204e71a4f53c5b50f10a50cb3149137a2fe8e8bf83c56b4bcf55e5b9)
(br 245
(pk 6 8 0x1e2d9b2e1ab5fd8311d1af2dc7943d4c51b34c4cb63c6bc5b5831730a51d32867ab9a286b6b1edc8176c7ae61e224439c78869946629435b5a1)
(pk 7 10 0x68c31ca934a13165c3ead3b16d883166d95231673b72069d8b7746bc1ead3b16e6b725082c5a730634ed286ada71a7356cb862c34c65b2ee68112489a626265b6ac784c59706486a8d3245cd0e71536bc9b62cb76c416d695790d31422863667e428cf5735730d35b58f05b9ce0a92fc0ed6f5cd284db06d5a71b5225a534d8b6e601))))
(pk 6 8 0xa10c3040962c79be098b42509b635631e59c57b2a738af85886ccc332cdf13d306362ca85154d32ac784c47518f32a1d4c51ab59da139cf1)))))))
(br 162
(br 169
(br 122
(pk 7 11 0x659a67385bd6730dad0f10dc9ce0df664db2043c43686d859cc33c48153405b4db5bdad1e41cebf8739becc86f869956788ba62839d7f03c8b996d6b4db5bc22c5c4204c539cf1055b5a66466412222b5a5684083c45d6b47254d314df2c43ba6859d2e20c31623dcdf664d5)
(br 115
(pk 7 10 0x37c19630e779520ceb2a28ec5ace6fa661471e2c78628316588aaa3831662a16c39be4d826c30cdf2fc1ac63cc98fa5886f977066454c02c58ba2fe266152dab1e17f6cc152478df63cb1054b565fb4e2fe17f08b63cb137ccb314eb)
(br 101
(pk 7 11 0xa1045142cc9710d0b1e0ed4cd7f025d7f3aca9026cdb27d9316d0db2a4b8863cef80d6f04d9460ceafee196f1bc3321523a8618db2059d25c699be628c997135451c768bf8b680a351c7530d7975428d675bc354858eb64cf1)
(pk 7 11 0xd7818a75b1e8d86d8588b766463dd56dc5484f85e4ef34c13e619d67886d86f9af66435ae499962c18a6d81933d652b92cc9aace826cdb0769b62c8d78999361d639a4cc9b73cdf04d9be09f36cc52a579063cc50f7355991af0619d26657f31e18635418a664eb73d9d7240a39de63ceb314a918f1d335aca836dd50d53dcc7b725e56f5cca1))))
(br 179
(br 122
(br 106
(pk 6 10 0x18e6d8598ded59a10bb1777259d177034db31ee4b86cc9718f34cbb031efea6233ac992e25b562ee67d7f6646ad71)
(pk 7 10 0x28cd330c3566984399673b5a1e21a61ab6e4e70c71a62fe6f9b64083686f8bf8599be6d902a6836a40bba06d98eda8e4831dc90559a64cdb92056d6b45d31413abf85185195e6285344e8b215a6748130c366658c39860974cdab0bb0df30d7f39c5bc0ceb66bf8e65982ed8f0e612e1be1cdd3176c594609d37c37c6b46f8e65085347325cc336cb1))
(br 115
(pk 7 11 0x19530c813320bb6ac684ce86adb52dad69026282e8ed0ce98acc9521331a6578d582fca91be10e655a74ccc302a4df30c2fc2cc6add321c5d05f8b33542cc4ccc302fd31655d3314730548629be99996d98de19d0579e2d5b3e0af061b56ed98a32a5d82bd8f64d335dc1026f8ca8cc9c91a6d58cabaa39831e4ab326a8698cb06286f4cd8f21c0a967595099a8e2ec9f2bc4cc5d8189be0a3952998ce8db28e6f98a1a633a6f8654df51cf130cb1)
(br 101
(pk 6 10 0xd30d342c22c378488dc90228c9730c0a36ac2a5734c4294ab0ce98617437c37db918e5292e6d8c78366cab72619e21934fc2ecf70feb32b89aa022b325c4ad1711d51776d5992942de998df30ced)
(pk 7 9 0x20d37cd56643551d19f0df71454af20f70c537cd54c4664768638d6986748122e9b5a0c574c315d9664097355990c37259d0c31da1aa1d567ca5186ccaf26dae611230c31425c5accb9e2619be0b993e619d22e20509624f8c7b3a6f837c5bd732acf7354af))))
(pk 4 8 0x1b92a57701b663c81315ad1ab316dcae618f5e56b)))
(br 141
(br 117
(br 169
(pk 7 12 0x1e2ce97aa18ce8a12bebf82dc5fcc73242fe788bfade1d5724c982a4750724b15cc9e854b3a3ebd664996ca85e85fc971832fe788afade2fe5bc9e9da6586281bd8f16f64cbd36d6d1b70324656b434c5c4a5674a10c915209763c33a44afec99961730cb1b13923ab3a2860a650c32c32c75674915b49709b2da0cb17e324a5674a92f51d)
(pk 6 10 0x13f17730c3065b9b60e492e3c4bd1e75cc5bc31416ece8ddb1ee4ada35a0c92a41da78bceeaaf20f15e4674ea878af2c185b878962b9896658ce831531131695ad0e6b320c31712c4cb7241731fccb3c5eb5fd5f))
(br 142
(pk 7 11 0x1b61ab25cd50b6b925cd6b0bd06e4870950b72f5c925cb79aa1712840cc966dcb861426958332ced0bd18e1732edeb3a55f0152649b634d431ad5e45fc6dc735cc2a4bf97305fc8732672497152ce82864b8489ee6a8599b6b697a0d5674204548408bd152ceada09763c3b46ccdb5fd9332d53)
(pk 7 9 0x19d0932fc54c5ac6757f22d4935415f6b40dcbaaaf90e5e9967682a4cb00dec192e18357d6f32cb736c1b6c982842f59336c610bb9aa0c33546da860a49e26a89e89e9766dad6a68748b78588730b121c970910952f43aa5eaee789aa1963062f4b705499d2f467c6198e1991e4b1284db57d31)))
(br 153
(br 169
(br 122
(pk 6 9 0x658eb0eb0b162cc79ce35e332bc8d7aee075b26bc869aceb6ade073922d6863cab050962bcb320599ce6281e5471b959cc31676658b0b798f5e42ac738d564c1860c320430cc56e42ac51c1e5c939cb16b5675b4df)
(br 117
(pk 7 10 0x1936d4a5324a903b5996bd6f03265299254afe0a116f12e438c932c31ecc851ce70c79d56ccc92a57965409724cc90c93262a4bd0bf073cbf2a57702a47d3242dc31ed3b2a6296273b161c91120e498ace902d6832a37992548c59770408314b125dad06286290e4b952c79ce064db35e4c952431432cc7863cb10b3205c917f0c563cb7865b264892e0f73426483dc5332ca92f56d)
(pk 5 7 0xa48116b38ef39ca90ed5bc5bc2de5fccb1d435a6e58b0bf17f1bccb59cdf)))
(br 166
(pk 7 10 0x63c6f885a6204c491355490e70cb1ce7595235a39cdf1b332e1aa1ce98b1e2fe1ce54bd62d62fe5adeb6948b1b90dab72bb8bc9be2ee0d55dd31064952a1b92ea8524ed16b3bc3bc73a622fe1c37258f02043299254a7e1a50a96adb9054b56315c95dceb2dd6d)
(pk 7 12 0x1be7a8698619be988778df0df3d434c30cdf4c461065dc932c314102439966f81bedcb167386f863cb10cb64c6f9aa19730cb981932c4ab0a91be61baa06f4d52c4af06f96265b1eca85782199615e0e9162409be61b5673a6212e17a32ab79860c31bc30cb10628952ad9339c31edc84aade6980cb0cb2c48139c1e431618abf8f240869d7f1a762c724a12c4c36b4df3d567)))
(br 175
(pk 6 9 0x34c366598439a6b686f8cb3e634a37cd3474216e180be7ab0e69a620db0c18d36e4872f434c50b3e076adae485c4cb1a63a5a50cb37d1d0d30cb06f36c36cc7048b2e698be16617a698658d368c870b89ea60c734c461)
(br 166
(pk 7 10 0x2f28e83366ccb36e42f26d8738519b6dbae60cb92eeb8d9afe33e32ab983c59f2f5793d5671ad14a3542e660dd71675fc0b39963065194a6d9525e8598a48738bca925496e18b63d7302f5c9292f2865478af2ea862c409525bb067586a8ca8c21aa36c9119f754342d9ace059b2eb3b9216736c60ce737c049b1e7390b22c42c42cd359cf13d56d)
(pk 7 9 0x655930d319b3662f2d68738d99aaca962b9832a65b7233e39ece94636628c3326ab2ab9a3a1b61b32f4e796d05cdb373c2d5b9654d33d4306c98695935e432697ada1be1be0bd64cd342c04397ac99a637c0c764cbd36c614c549)))))))
(br 182
(br 162
(br 184
(br 179
(br 214
(pk 6 8 0x18639c813d4f10bf99f0e764c790ed0d20cb1e4813c4c500cb64dc939c790a399337cf51bd17f0d36ad473c4b1)
(pk 7 11 0x63c64c64dab7e42a43262eec7b56fcb760d3196cf8999d764c64d8770464c1869d94a0a5314790d5b3e1d50a510257baec9b920f51b41566a81ea369aa619ba0619ba9d94a0a51e47b48131408507d374af0619ba7ab8a1476f4214f535428c30d3b294b13c5a9073861c58d8f294dd05285895ec793b37ca90c7afe18f07ab66bfb86cfb920dd2c4754ed037cc34eca53c5b5))
(pk 6 9 0xc58f13261ba1975e463c3998a0d34fc97b263c86d8e707397e76836ca5374a9031e6ada77045cc3158f6a434e64dc11c116b5e5a92c59f3c563))
(br 84
(br 179
(br 208
(pk 6 11 0x39c58c6d837ebf815e42902c58ea35631663d63534e73141966d87395e6e8c78df056cdf69ce73b42fc32cdb13f02e976b19ce13b274579ba05fd6330ce73b5e9)
(pk 7 9 0x1962fc757145dce185ddfd6ac38436c708bb32d93294266c786193361db906e84485f8892c47519f18f61dd571461c2cc6195e1b6326708bb32ca57041e26185f9c203c4b114cc31b60a503294adc8bf7cce132c1636ac64de96f463c534c57b431ee084cd8f7a463d8767c53430c7716354db939d79))
(br 151
(pk 5 10 0x18f2e62f20db37431e628d28276276f29da27664c5d315e95fce768563)
(pk 7 11 0x196c786194a0c3295c10294c33c4708a69cebc814a709962c67380439da619ce628708999ce0bf986739da458578e76fdc10578ed7042c65199d63c1c2658e75e5d52fc3260b194abcb4a708dd05298a1934fcab4ec1969f813b31465b42b1afe2c6a99ce2e60b9963704bcb1eea804bbaec7af22d618ac7b829f873ac6c9b3e062832d3f674a563c1ab4eca50c9a767680df63dc12366aca5675530d598f2dd4d724db)))
(br 214
(br 64
(br 98
(br 109
(pk 6 7 0x27e126739220971e458d5303d4792ac1e49f82eda158ce75fc730a70a9922122bf9be09b4fc26c3998e5585fd3f064d5346c2cc29d7f4fc7925ccb)
(pk 7 12 0x31e789be858c9908b4e0df69d6339c30c23c69cc33d41964882c4af0f534c2c6bf836962789866f83560853c46ada15fc8732ced18f19f356bf8bfb4231edc8163845b91a72fe15e34d8f724910d38da789620d0a7e4b863cf564c5fc1a6c7b4e788c78d389996363cc38e7b26e095313c7939d67034a3cac6bf82ed6369d2f))
(pk 7 9 0x4fccb13918e2de64ccb36c27261810e6f821c855fd6732ce7062cf530c32c31e6590e7387382624290e659da78824830eb398e6d862c7509d36c97069c4937c16309fb26439beb399673832c5182b58b34d0b19d18b58ce70f51860ad34c63ccb39d673c4b1))
(br 44
(br 98
(pk 7 11 0x2e97e3b40459cea686d63c59c5fd9f51cb13c432c14727d671da058e1169ca6b1e589e237e0db67cd593e422d384cd6734ec38ce908b4e17378508a9ac7922dc8768d30d317f4fce707a8bf13f39d7f0ed69c730ed13f36c5f86ad5319f59ce727c09f9b6738d218f34cb132c27627e73afe1ab1a61a62cec9a7e73b4e1675fc16763c3a92ea69963c833eb38738698e769c65962c78ed3c5c9)
(pk 6 9 0x1ea6fbc20bf9963e9e213133ec78f109715e32c25c790db13f3262cecf9ce4e9eae4832c7d0e7073a723924e58f384756e4b1))
(pk 7 11 0x1d618e34c852c42cc1be7382cec7836d7f67dc9167048b1ea9b724297e0f21ea1b661a721861be31cb3039d7f30c63cd326dc927434c67c1634e58f6e4bf2b4e10b113f3c454c2bd6728e7386f9170258b124c58c6a4a997e0f13922e9624d8b39531a913159d636e4e701e4f530d4769cc5)))
(br 224
(br 64
(br 179
(pk 7 11 0x39c1f4cb1870db31c21ccb3d46e42c6c7a9a34e61df53140cb0c33d4f12c47d5c93742ee658dd0c70c7ade658b186d8ed5bc356738a50cb3b5930659b639c0f57d58b0af63cd3724c51e430c528528659da0ed30c372769964380fe7699634c792b467c69ca9b562b415af2ac60ad39c29a1630d4ed21ccb1e4c53c5a101ba2a9e12c5c509f8cb25c6f86285796278837cc3193724dd2959d)
(pk 7 10 0xa57247883c85fdf57240df295633c5a90ce9ba1961967689f875afe27e6598a3c831ead96327662a721a93740cb315a91e418756cb198a9cb3e0c563c63c17f32cc5685531a11a963d4d724db07a9734fc2ec1e41cda1314184dd58d2f))
(br 206
(pk 7 10 0x7144cd6b0354c522d8f0e2878ad6c38294c563cb10b5b0e19335470862a72c79b606ab1ec9aa60568f21e258b8a0f55ac0d32bcb106f1e228e58b56f08bb86f59f63c0f570cc9ad61cb1cb70d9f63e0d724d513f0ad9bec381e4d50bf384af29567)
(br 210
(pk 5 9 0xd31b617e5287884eca507543de0d63d4d265c9036d5b25c788f26a84bc295391e4c5)
(pk 7 9 0x1ee3c9aa272708c98b1a5e03c5ab63db959c0b1962dc9aa1b6070baa58a66a6b3e738265390d518a2e84e8ad1e4f5030c2eb8a4c8528528d21ce05d13b294db4e47931430e30e9db4e0f26d864cdeb1e39267c2c6326ad936c7b4e7396218f12f25c791870a68f2dcbc20c31c47382c6c79ce58863c30d874ec0f24c9eab39e234e34ec984b8eab3e0795cce6864dd76f60163dc9355a9))))
(pk 0 0 0x0)))))
(br 156
(br 177
(br 224
(br 202
(pk 5 7 0x366c182dd833aa7383eabf9b63c53b034cdb31414d3ace70bf1ce709522e856831d2f37208139d8f2d5ad)
(br 122
(pk 7 10 0x1b606eb066d98614a6382ecdb1a51d761c6958f1dcbd01cec1bea6282d4a569430652856820475314e71b4791b51b560c5bc25e5e8bb63c63c33ec18a684d976c7c1a0c50bb2f4e71b5d56a45d06d836d9f1641b61b6369864c9ba12f0e736c31c618db6d46d2b42dc2dcc301bec192f7d4c312f39c812d43dc2ecdb0e730e3b8c78c38698db2045d1870ad63c778140db2058f1791dda52f5ad)
(pk 6 9 0xdb1e5a91c3018a61b067686d39c39c61b5ada82f432cdf2fc1872fce731e0c31c276830ccb1ce6fb065a8c58204b70e74ed830979ce073902da873b3ec78788bf0c78ed5fce760c79315a5)))
(br 188
(pk 6 8 0x1950d48ba0b52dc39cdb6b4063b52c18c1b5a5ebaa7a8d98694a557c1b6ca8de9da738588b50ad1b5ad18318337a183755ad3d427f00861a016b5a52f5ab)
(pk 7 11 0xed029abfbca7398a0c73b4316c194a5a9520a90db2258b18b0738ea31616e629d6c1bca5e817e528529d52c41d65886d97e12f4ec5ccfabaa7398a54b2a16203756736c6d18f0d362c31e6986d9ceb397a7a861d9708117ac58097b9ef091240b1e065afe488276bf89d912c1943316d29da5ab5a0b116a18609937439cb53d5676b41a631e739623aa1b6a18c386db1e1b631e0af39c6d1bdb90d31b663ace7a9a52f5a9)))
(br 166
(br 207
(pk 7 10 0x31e1777557938432c6d82ce6f9a532c5e9861732fc2fc32dd50bf0b39b665b82548c597a7094a031ced60d3f0bf0768937045e9ce3a89784cced1c124ce722c116dc8e497a2ce2ce12f22d7373c6d5ab704c331436c1c2e094a059c796d4a506f98613f5ccb39b64098a3063820c359cdb6b4186b384fcdb07092612e10625c9136dad5e5d52f4f5)
(pk 6 10 0x18b2f472436c3b473b06e098a0bf294e10bd0b3b722f4c505e94a708039c6d92262b92d486d8dcace17926e056b4bd3d587))
(br 175
(br 213
(pk 7 10 0x1b90a518b0b760db96940294cb30cdf0cf8f275af2ea83ada9063c8b3ad9f0069b9ebc9b6eab527a87583ad8313b04ba7e52b926db4a5e834ce118730c2f2618ea9ba588738e10cb30c3ac6197a5f863db907546d2f41bb59d8709f8d359cbd6e4db3d5ad)
(pk 7 11 0x18f05f9d6c18126c18f5036d9d60d794fd9f06f9861ba6d817eceb4a5eb0e33e2de27ecfb1e0c336c0c51ba6d97617636cdf4ec06198e978244bb0bb37430cd336dad3d417661897a7618e694bd7b5871dc30c6953b09707a9866397a1674ec4bc0c370db936cf56b57f))
(br 224
(pk 7 10 0x3bb1e738e1215ad014b028f2408528528e21a6174990a50c31a42766d8f236baa0df1d164c7909d9a761c3ac518db0e71b58f7159d31437c13b60c17ec393a6d97a19631e03cb3eceb065f9c235613f4bc63c5487097a5f91e5a89784fd2f39c60c2958f36c73c6ac1be3cb3ac398632627e978c3861814a6da7e4b946c1a7662b4a1022fc16a2e6674a52a4e10db18604ba766d94a0d29d69f86985b98632661d3b36c8131595)
(br 188
(pk 7 9 0xb1069baa1bb3d6112d4146618ad1b427e1b4e706db5676859c29466dab754c530c2d419615e5fb4af49c254830cb10b167414af29ad6940d31b613262baa091755bd17461c13a6db3e069b1e6db560cf9b665834d8f0d336c9b28dad3d4bd)
(pk 7 11 0x356c79b61a627e3f6c79b6518c1bca5e9950dd18718f6acf559c0ad0ad18726418730c99164dd3d5ad04fd8f64c09db1e6d9220bf3842fc12e51a7e0eb25c3464b946c79b652b4a0c78ee9787086296e1c2c79461461931a61a6264a33158f36cf52f59d01326e9ead68308cb0d69367a860da5193754326fa9626297a16f30c6b5c500d26d899375ad0a30db17728c470639b634cc52f4f559da9))))))
(br 210
(br 177
(br 120
(pk 6 8 0x3d4df17f0af32c0d3b82e7b0e6fa7618a31e988c3898b1f0086283b4c32d5ad062b825e42e2bc83cb82c1b525f818f4edc1042b5a7a99218f704102738c96b40cb4edad18f704ed2d53d)
(br 84
(br 90
(pk 7 10 0xc32f4738bc863dbd7047397e32c2dc2fcc30ed37c4ec1da6197e7389d86585b8ed39cbf05e55b05fc433ad8339d2f025e50628f725e6489d86193b1ee649be25e7382dcbf276708628619ce768f21ce38437c294e119607697ed38192218bb60d2f13163ce77053d)
(pk 7 10 0x4edc13242924bc32cb738436cbd09da7a0c7a769e865af225e1669d9d63b85f83a93b79426c659866f992528758afa7617a5f83d92f0d3a5e4583f8f4a5e1da13f69d2f60d3b39c28c12f4ed7f39c30c9784c460ceb4bce769c36ccb1e4c5))
(br 72
(pk 7 11 0x9d8216dcafe73834c60c2dcbf39db969c1be739966285b89e861966768768bfa5e4096ad689e8e10e88b787baf23cb0e6aa9219f63c69c52af217e2d431e17e1eec7873b06f5b421ee149214bf0ea90a73af220bca16a0db34c36c6998a0f71dcb52ec6e4658359792d4856b4bd)
(br 60
(br 264
(pk 5 7 0xa50c79be14ab8829571524d513b17117125e409ce0eb39c356c784596e5fb4e15b0ed37ce732cc5)
(br 240
(pk 7 10 0x1d72d607397e70852b72c7837ca5205c10429921da2043b45b87088163dc12d46e44ec810409ea08139c512d40bf9be739b66598ad68e0861a3a1be52831e42b6618f2865e5b306d90ac38ee2f2326529be64836c16ac18f737d8735549)
(pk 7 12 0xcb06851d2147707aa5e4ec30ea48c398f5c4db0c9a92136a19be5282bc5f9ee0f72643dc6f8bc97e52ae203b93a7b81966d94ab8a926a8658324eb0813b4610599d635439c5f996428768262659da39bfa21630c18f2e29d856d714bcc93ac2b6979ce1ee6a8ee02766194a5986486194a63a9209d9dadc9026f96a1ce4bc2fc6f8cf87385f9da9890a1886985f9be3685a836a5a9d6306399ce1ea1be9d837ce732cdb204c5)))
(pk 7 11 0x1da6a8225e50c78b7705ad2d42d43d4d5017ec190ae09c216a2f43824286b4b51dcc91311312ecd539d2f03d48532461ca48382ca9ea4096a9e85a85f82fcf75c418f34cf72f45c45e96a4c818f4bc773ac18e529ea0d3b0e52a920c32920c7294f55e5710c79ea0d3b0ee0a929e99217e2f23b817ec1af22085a836db352412f12f2cd8f1dcbd794292528708ca8ed204b51490c199561dc13253d78461)))))
(br 159
(br 173
(br 188
(pk 6 7 0x15f1b6d583b4386659b65286d85e86585499251b0675b3a0eb2dc1e926d8305e99617a30651b3acf9b60e72d42f59d0c1b5a1e4c54bcf5)
(br 206
(pk 7 10 0xcb2764bc5acd38db61c68c758d98629c964cdb04bb260d5225a34bd8f075832cc91cc1c925d3b35418e5e9ea6d86d8eb3920ef4ecd502a41be4d8f26482acef3553b185c106597a1be147276359d6648649ea0db2a42a44ecdf69c25c5593b32cc528d83)
(pk 7 10 0x1a6c9936036d930df326c193664a7616e1be3ad8f06f92e9d813612e7a84ba76c99966d851851b06978659a11c9075b4e0d39524ba7651b06f2839c6d95218339c60c65b1e1830cb63c79754eb073c9732c1cec9a5e032cdb25ca360d3b704c5)))
(br 175
(pk 6 8 0x3662f2d182cd8f3666d83ac3ada361d2f0f5075b3a6483b4e105e9da7597ec184eda31dc68c1c24984c4cb3b58307096e29ad980e62dcbf3858336dab)
(br 166
(pk 7 10 0x306e0b921a936ca517f3165e8bf9830392a4b0655b820911b65eb166a837c60ce72fc70463cd996e6d98a1920bf295e50c962c4bc68ce731461c3165e85252f324a501ccb7196d598ac19d602925bafe60dc92942942957f016e5297ea485f966c1b8202fc852a4b762ce1)
(pk 6 10 0x1aa0d54bcf50638bf2946ab922762fc0a5384ab25ec781c2e18d61b640b06f28324db1aa05fc79324db00c760c732acf71666aa3ace870860c77b862bd7f1c36fc1363d47964d79))))
(pk 6 11 0xc18db6ac4f434c62b1ead81aa0a5724e167462c192738c597abba9a072d7730d9d1ce2f2d6ab65bcbf0a19aa0e4b3ac39c20d54c54d3dd33)))
(br 228
(br 159
(br 201
(pk 7 12 0xf10990f71dcd509798e7a84ed950f51e91cc0db4ecd6b2a65b3a19639c7081a6d4ae20c91b4146674472f41cd712b433eb89967aace06f9b69d8b89ea2760d31befb9ead3839c25c7d36c25c0df25ca336d3b02dc518db25cb9b5a16739c2b46d9be00d47939cb114cb890212e3c4bd3d4cb3155b)
(br 195
(pk 7 11 0x535b515b1b3534f514d13b35429ac19ea238738afb660eb68cbf0858738eb2cd5f4bc704535b560c4bc3ac4ec57ceb4bda314d0e084ec6d0d52f59d7555b60c4769c1b61e26ab6a0f13d45782cc51b06b3a9a0e71d6d1875b06af93e1ea1a631629ab390a1a66fb5a12221469ca9654e1)
(br 183
(pk 4 6 0x32d830699eac581a632cc563d5b0c19a76ad5f)
(pk 7 12 0x28c1a7315830b9b3a3158f56c18f69cc52cea6834cd50d52fd490ad98b34c18ad3885862b86ce862b52c183147919d754b3a62069c36d83705a93140c18cb6a5ad0dd0da30632cbd7559d56c1ce998d359cf525c116af86997f59c14aa38629ce2be049916629ce589d61a60c539c18a739d61161cea696732cb13d4f10e105c58f32c8b065a66b38ce8c787729ada98a2e606d973674d3b82ad967654a9))))
(br 153
(pk 7 12 0xc795630cbfa8eb38d3062b1e31e60d5346c0d52ace10ca9bd39c75c15e589d73d56756c1d6c782de419968d84b832ce739e6f865916b38324b30df32cf754d930e10d50d53d4f70b5b821c2ce8b5870b3a5f8738738699c2578b5986b3ab617e0e130c0e16542ec628750dd204f56b4b11eea18578315ad6553153587)
(pk 6 9 0x10262dad0db0db2dc36c811522be2be0c332d53063d5369cbd6b5d53140de5b89919307b8c196ef2956a48a4b526a8186cf98a1c21c275836cc50c7b82408708eb06ad314f5eb2a4cb54d95)))
(br 177
(br 122
(br 120
(pk 7 10 0xda86fb261be9d80812d66fb52e08b8b6a186286326bcbae18f2e3008b8837cc31dda961c2f24588f0c9af23b9cecf9620d0b066186fb0e17a30cd305298e14d324810c3077325ad1e463c35445c6ccc337d870c91710b899702b1e73962b38a68d50b516732461c2dec398b32434c6a4e763e056b53d)
(br 72
(pk 5 8 0x32c1aa1aa42b261aa6f86f82c4df36cbb39c35a5e8d386d8d4acec78590e70d497a6d9370285a8d5214d3)
(pk 7 11 0xc3b06c9864c1be39c8f59d830bd0b12ed8f6a42c5790bc825ec998f6a53d0c9af214963cb8a7a3b9923720c9b062eaf20409bec182eb1edabc2308354e7097b52c7897897a8635a21697b0e3b8698bc8859a61027390a35a3540f4b1edab52c38649871aabc8eec980d4b1ec38ee6486a9a61aa2b6115bc0812c4c31aa0c326c6a8ad34c08313d136c39865282058f6b4b537c79)))
(br 106
(pk 6 9 0x67dd760cc797975430e1bec79e20c7c223c85e5f964dd55c43841ce979760bf12f64ce118434c1365dbca2620db39c3dca98ba4d8a997e429220912fc39cb100d567245e53c4bd)
(pk 7 10 0x2a418654878ae231e070b1e59a7aa49da3ca0a938463ce72c421433e4d8eb3c43165c4bf2a45d0cfb6625e1e2b8b0e0b39e2b8b1e3b8c78c18f4b1eb38292f486abc9225e82ce6fb061671926fb1e065a76c18979b70ed2e26f86f9e2c784ed830f10a1ae2f6b1ee19060b59be6d8d3971060d7134ed49be9d85e85eace06e9766f84ecdf3c57163d8717906da7ec5869d7952436c3246d9663858f2fca5)))
(br 159
(pk 7 13 0x6d861cbf385490bd1e214961c1565e8b395237cbf3854d18b068d7964d491a9054b1e15270af2ad8c5870897b2625ec3a92da96a3563842f46fa9a1714ed5b3543069986758b34c6d4c383dc97b26bca92017a30baec9b0617ac381026eb520f164d7159c2b467c30ed19362c878ae21361a615c971e200b180c5f75d9f64c67424458b264dbaa5eaf2ad8589670c92145e4b39e206fb52b38755835e587534f5)
(pk 7 10 0x9897932c30d4904c4912b65e9aa1ea28c2fc611770c93ac3dcef0a684890a5e9492fdb70dd0dd2d430cd50bc8bcab6589673d4f11530f17141a6c7a86b78e28559ea1c539c0ab0ab32d17055b1e739eab3ab60df0ab274cb1c118f5e4b109716f32c32c35432cf5274df59c0ab32408f2acbd3558f3dd5364d33)))))))
(br 184
(br 162
(br 179
(br 218
(br 120
(pk 6 9 0x3b428e17327cc51bd34ce72bc31431c69a1616219635a628ea739ea32a33e6ac73b161473142a4b19960a558d730df1875ad3b1a465c3b5877546b433e392d690256851c58cc39026f9620dd2c48d3d4c3)
(pk 7 9 0xed31e2140dd104c50e71da11614a579ba429520af30e1ceb1b1e33e30ebfa7631e27631e316ffb9ebfb320dd0db2c53b0c30998cab7ac79ce5786e83a86e87502a98646862589ead89be3663745ace19733aa998c597f4fc3666d83dd3b18f19b5fdb30c79ba17336d3f62c970629ce15e6e85fdb30c517336d8b4fca96ac1bd63dc10c78f55cda718f063dc518f65573835b10cc9864cd7f67dc9))
(br 212
(br 110
(pk 7 11 0x2de6ac5bd8b061ae65bd87187017658b620bb62d993d59301b4990990b4f51ab057b26b9b321ee30b92ee85cd8f061857962d882c42648527cf161c32cb98264f12bd937b463c1ab205c977458c724214f16cc2c43c4312bc724294184990b10c5d530ded6542342346a95e01867891628c7d11a189ea1ea30cc984686198f326e48c250828cebb1e19372418730d3b3c5c1295bd)
(br 99
(pk 6 7 0xdb31464c7b5950509aafe830ce90b332a6a92a16336c5798ab98204db0665ad36cb1059962284285bd354f5)
(br 231
(pk 7 10 0x1965783c4af16f284951c90da6f4f53542de188349e230e754b9b5a62836c2bc37a3c94a658b992a37a7a9aa2e61be32caf2622e61ce578fc8664db1b4f56b4c521430c31e789961ab2de1a678bfa4a81e2f694a1935cc34e618dad698a3263fa1b61b66fb5acc81e2b18a130c63c58d9332dbd3d4b1)
(pk 6 9 0x1762de6588e92a1666f4f53547b437c3327a9b6d698a05addd3d59901764a9ee6a89f8d9afe6d86b4f537dc90579aa1634ec18632dbd3d4df3c4b1))))
(br 188
(pk 7 9 0x366c983821d2d7b26b98d58cc9c169dfd0b11d2568529c11d90cf852b56f6baa788366eeb26cc98aca86545dc6595ad585dca50a10c39766d83553332c7d0d99b634c6595ac7850851d93059996c784286191a10b74d93664b13d5bd)
(br 224
(br 214
(pk 7 9 0x7936c33e33ed5afe658c38b9b2a0af2fc0ed204f132c8573c326b98618ed3c4c7036d9f7243c56303c9b6d583d56f16f15e3c85787a9863b4f173c3b46d9730db3d4c73142ded88659e21e25686f8af057b2636c7906acc351cf131428e6181e262b161b10c437ccb64c64c64d4773ce702ac316c4db3d4b1)
(pk 7 10 0xad3fa0e92b47a98e15a588da15206b1ee579320c3264e90b5845c4506d3558f2bc0c3834553d4b137437439c3a4691ea5681be9db161d20591dc1b4d5374af019030e6191a788b21aa234313d4b16f46c4c3874cc50b799674c7c43667495a3a66eb7ac78475d30db1ba6c5dd5cd930e90579aa738c79e21ce0a562c32c5cd3f2a60d31426451caf19f27e2a4a118f0c7b3eb9c1a6e8eb842d9f5ccad72595))
(pk 6 9 0xd537a18b3d414658b1e1b30f562dc5725fd1930957241a65ccad3a40db0b139df12a41b6639fd664c565431c02bc8164cc576599085ae61965cced0639fd1e4c517f17f6ac2b41b66f9ea1b63cb267f4b1725ad)))))
(br 169
(pk 7 10 0x1be236bf87aade2e6326c596f11b5fdc909d9736c41a637cc30df4edbb1732361a60d339d8b177236b9b56e49d22de332374db17f1791eab787a9be6a9ee2e630c7883c85184d90a409b613e1be9d8c3ae6748b79930ad0b792a16f25431735b10ad0950c99cea389d8699ce36b9a78861cb799336cf52c41be3d5930d3b0eb98356a3ba61da356a3b4ec58c986f9a761d7f315ad)
(br 185
(pk 6 9 0x3d6e99a7057862baad887b87bbae97b0e33e4bc33ee0b62c789f831e62b3e658618738cfb1ed4b4e0352399ba3498663d2f3c44fc1969fb5a31e1b6bc836ccb6b59f18f18f05d8c71a9374a736dd34bd93)
(pk 7 11 0x64c36cdf664f51a739c0df75c3c4c98e6e084fc36d2f64dab0618e74bc37c69864ddd174326cc837ce72c5ad36cf50f10deb525bd2f1c137acfb1ec5816254b3e3261aa6da5e0d5037cd5174a10e72c59901ce41b26de92f3c41aa1aa5083ba97b2658b32ea9ea2de67c6d4665a58046ed930db0db39d2f6ad79))))
(br 158
(br 177
(br 222
(br 122
(br 120
(pk 6 9 0x11a61865831c24bf235eec839ccb1aada90a19635437c8d0e7206052c40fa5883c69791e428b58b78d61675bcc32cc2de11e97849b260b304d23c310c5a5e5790a758165930af214d3204c9)
(pk 7 8 0x11a35469c67d9332469c61d8f18f0a531d938145bc192e09420db5bc36c5bcc30e433ec999218b2a2de0812d439c8508d0c79ce4286258b6230e63cd3873839cdb61c69ca1b1e58850d8f0c79a625e63da972c34e6a874e052c53164c31e6d9eb5bd99))
(pk 7 11 0x58b269d814363ca16653103329790a1daa4b0e06a95eb39d702a9aa33252b0ec78c584c4b50cc8e759d3b0a55258702a4e72d43243246a82ed43295874ed8f37c204292618214eb324738fa07d2ccd53c5b50bb9ce0f12ded598606a8c9214f118718f6bd934ed95))
(br 216
(pk 7 11 0x1aa29232c154b50850f72924c81c4d51e23ea6f87d2d5ed6a5b50d39860c32646cc812d42ce815b308536cb107b9aa31e5882c43748d30c38e4c9aa1aac79e2da9ea0f532c3d436d8f5bc1a6c78b718f16e6a82ce7b8cb374db64d95)
(pk 7 11 0xc9858b9a061b0e36d6f13164dd50f5b561ea7880eb3d4f14bdbb0d1a7663c0b54ec2d58f764df0ec90a78839cdf4c42d46e8458764850c4b101924c97618731eec962e9839c618c9764b53c4f550db50cb06d98f50d6f0c39af4ec1a65b8db0d30ebb56d198b72cf564d95)))
(pk 3 3 0x32a52465531))
(br 177
(pk 7 11 0xa91dd0b11935cdd93aa31e10a589aa1022c41b6a1ade1b663c2e658af2c99eacc8ad8f6b6ad883dc9b0bd2fc1ee5a87397e5486a84cb6a1ee31599152208628b5132179315996b40e76d4b50f70da9793dc0f7734a1185d70f4a9218330dcd0c1a92dab566a85e44fcdb6ac16a9d946628f206fa925f827e73b2616ed398a0e7315b13a5a5)
(br 159
(br 175
(pk 3 4 0x366b38698638d33a5a5)
(pk 7 12 0x3d43dc6986ab06306046d7f355af72474c224d83dc184db2f41b65081f4ceafe3c9aa3a4c76941a621616e34cf531db10c518f5bc34c7386381ce25c9b75ccb0638399626ab7a6db26ca86741d66cdc90675d32159f63cd306998a0b726c2dcc701069d9963ae39bee4b825ccb0df8e6628418558a10f520dbf31d9f36d930704cb4ec4ec3ad8f36c69c758bcc224d83b45f9960bd6f425ccf9966db9e1d242c6f465820cab6fcdb31d836955b))
(pk 4 6 0x2b6e68cf874ab6c786d8c18f70a136cd5525a5)))))
(br 162
(br 84
(br 179
(br 112
(pk 7 9 0x1ce10e568dc873bca08b194ce8f25085098e18e3aa27ecc8b1b0e368468a51332ac1b411a368de6195e13321c2bc2ad471b4e704d0ba37a3a8b99637fc175870dc8998c3195e533a3c9425f89f827ddb67c2bd9307939c70c5cc9cb3e33a27eb9b2604d22c4287939c0af2944fce71e4397cc0ce8f22f854dff1ab75c2de61b86f2b7a0e290acc8cc9bd2b531284cb)
(pk 7 10 0x2c4c32bc5f8a10ca837c87174a104c469284cb36c23a6ac870caa6627e216655636846f0af09f8e665899986a389f9631632c42c627e58d951751d0bb09d37cc336ce70b598730c2c62c4c332c0439863a81e4c30ba628c3b1e37832d9351ce73c46f42fc4fc715d328573059afe2c61b915358de537cc339ced))
(br 151
(pk 5 10 0x32a618cc9952fc6d8694ed17f0ed01dc5d26dcd0e0b26ea98ad08628629bd2c59539d63)
(br 207
(pk 7 12 0x9f899b1e1b61c26fdb55cc1860ba7398a11b67418f4cc665737345d0af294e11730c339ced032ca530c30c6f49f99628e14d22c93314e70ccb9a065b26de845b32ce9c25885d8619ce5cc13f32d931dd37a1955cc2fd8f704a13843da5cc675e94fc654768ca8326c79464d8ba5098a6dab61b60a53846d97e05fa16708db5cc32c2bcc50c32fc64c5fced193654db39d63)
(pk 6 7 0x4f846d5338423a534871d66282c630c692842c6d28194ad11b2c642942709960eb2143ac6198a13164c54ced58ce7))))
(br 204
(br 44
(br 179
(pk 7 10 0x18625c30c8d01cc5d284db02dccb2ec32c9d39c1be46837db329434c328c7b7a05d1b42dc6386191ade9ea09c9624682b8ea96252b3a509c2098850b7ac79be176132598fa0991429884899f0479226982cc5d0c9ad6186d7c1a50b7a7a85f8c716606d5ac3dc4bddb6ccbb09f9962d65dd7364c34e0c369c5d922f2834d4733e589bece9aa17336c764e70b99b66384c84c869c67c6fb66f29221620b1775a71b4d50a10bf37ca5674c5)
(br 173
(pk 7 10 0x13963c61dbf0e6b1e1b363d9d284c9ba65ac38437c629de19d0df734d50e706a8dac798a45839dbf09118f174805b70c71be14a2c6ca98a9c9426d86f8f5039cdf34dbf0a51d50eeb4e6cd9d7a41a6858eab8219d785b363c8b19d13363c3aa6da7219d173805d56cc18f37cc57045ac5fcdb774a12c59f)
(pk 7 11 0x1ea2942fc37d6b284e10bf0bf37cd53dc5dc315950b10639c219f39cb17743dc7956b12f7742dcc9b9a6f4d50cf86aa5ebbbaa7a84bc33e65b2b068bf99f25e1767a5a732ae6b5632633e17627270a5ebb8326385cd4bd955cd63)))
(br 34
(pk 7 11 0xfa2ce658ed0cb19d2942eeb38674a531c59cd364c15a1dd2c429479674bf19d6942b42c47a98e0ad0ad1d95cd9d59ccb64c850db052a66b38ad8ceace638d34e4e105f9ee33e2e65f8126578bb4bc2ed9f39d630d31760ce97edbb3ead83d42e61ee39d532fc3663c85cd6b2c4b3675b70589ea1963d27756b6759359cd5)
(br 179
(pk 6 9 0x99142fe8568996d42659d0ad05f94ada86a9222082846a9ea3145d0c30f531c0f531cdb0f514205295ee797e14a1ea5098e70a723c839cbf00d4bf1c52859d1e436c2bcdf06a1ce599aa14a0df2959d314b1)
(pk 7 9 0x508d52fc24c509620f537dbb0e6b4e5dc5ddd512f12f5ac1a6b59b67a8cf864ce14bc1da97b4eb9ac60ef3ac1aa589ce1aa7a8e69dd0e69da1c221639c9b22d8f0b58e772c3c23762e6e7b9b06b1e588ce869b1e18f2c4de8eeb3adb837d8f4e4db67d5b))))
(br 122
(pk 6 8 0xd5062a9a9c81b65098e354284c517434c1869c83a8a68639869c9427083dcaf097274d50a10d569c5353931479)
(br 185
(pk 7 10 0xe90e2ace3c8c992f061b8ab3830d670b1b3ee6b4e7886a8c50b118e35458c58d2f01e46d94a638754f12c59f315cd6a41a6385bf13954c64c4bcc9b4eb185f8e916210a1e25885289c9c2568be1861da7385d88536c7d59db5)
(pk 7 10 0x385390e10c5354790b38708c51a6b78f20eb0a52ec629b615a70a72508c98c9b1e23a34a6283ad8f36dbb0bbbaa0bf1422c456b7ac7b3e23a23a618186d38b3314ed17f3726dac618f09c8fac38ad714284588ad6f4030c613a51d2b45343c8f12c5b559ce7)))))
(br 166
(pk 6 10 0xf518319f3d436a8e8f55ad3f0b39ad3d46540c50c52bca96543155f3ac1b606dace3698e5083c98a18657c384384a515f2ce6db561b62b627e6db5a14212f4fcdb175d52f4f567d39)
(br 177
(pk 7 12 0x1ab2a4073841baed597359db36643b43b4bf0ed6b43b45487ba923c8529d20c57648d9311d23665acf72dc2d66d8664b73dc2a42d5430bd36632e1ad245872dc39ced69db907687bb2e1eecc89fb06d3b57008c3869839d8332c664665ab2922084fc1664983f94a7ab3209b2946aa923c9b630e5ac61cdb3dc1af6acbd09b524e964da5)
(pk 7 11 0x6645ac1466fde567da50152ceb26b38c982d4a96555b065ce7b3ab38c1abecc87483a5e167c0ceb32d4b061c234c332d4b064682ccbd29274abe06d37a748216df98e39d830ceb06356ca85eb52758ca8699d2ed83a4611a72443265295233a794d1870b060db16b2ad836fc18e6d8e964d4967d5b6953f))))))))
(br 175
(br 158
(br 174
(br 157
(pk 7 11 0x135684c35ec38613570c6b30c2e23249f166c59be076986186599be0c58c5aae9a837d8b5c41660b3355353c59d30d7b22c2d4c28bb9d61aa1921766585a8bb30c1da5aaa6bbaaecc81166f9aa04f9be342abb1659cdd0b50df384324684dd09717606b6fc709be50b529a85d8649d6342342ab8664d0aae988d0885916ce986d18614ceb425c55361c34acc97b05d8c31a92cdb51993425ad3161c3746a4e886e8df30d6b61563)
(br 164
(pk 7 11 0x489a6d08558b31991a136ad49860c93b4bb0224f1324d3334d51871a60c368c758fa9a670b0a0d29567243b5992d56d1990e11f535ac380cd1c2c1b42d792ad28c386699228418e1da668e160cccb5e6a8d7876aee3a62da768375a906eb52d792a618d48768d55ace161563)
(br 171
(br 204
(pk 7 12 0x3163163545d40d52245a9a6648a986ad53684ed5dccd0c32da12abb80ed0ed5d4a124c16a196ba94261aee16a1da5bdff62da303b4a1076aea66aee2eab6aa6758b69770e72da2ea6985387685a82d5a90cb16a50a6abf9753c4c370c31c1ce5687396a69824cb50284d53b45a9e26187680f2769e2618335a15dccb68c16a0f15fdc535403b4cb19706b6fcc3284f15fc0ed775ab1ab0c334dbf5dd3554d31)
(br 208
(pk 7 12 0x1862d6e1b160dd5ac68c18663b0e0509e261af698866ada0755d30a119cc31a32ed8719d02cdd36758718b0a168ccf830ca10e12cdd3754d35dcd50619c21bf1a61a6789869881e2ce80d59e24a9aa9885684494270b1669862c30c70ba659b0ebba6a1a93241e2619530f10d3325a3334b683a4e70e901d4509027899a618d1866b2e784186538334892cc334393c4d54c575)
(pk 6 9 0x1773c5310859667084d5770699aa989860bfb8a4d40a131c30c5ecd34d4f13553170c68c3c46d8d182053530cb51d138a2d4142d18449a35ac2cc5a848c329a9e26aa62ba96d)))
(br 115
(br 112
(pk 6 8 0x26a6f8d314738ac283249a9be1351e44d4c904d479674a134c1aac296ad4834c2a4dd254142699aa0d35ec34d774d5a1)
(br 117
(pk 6 10 0xaa509ba1773b41dab1b5e1a626a6eb1626a32c7d0448ed06e902b8b16b6832da309f17f142112458215630934fc5fdab204cb3b5312d46a41d4a11710a15d5631754fc0752d58b5b4c9)
(pk 7 9 0x69b160cb1752d4d367c31669865b06056b8a71cc1996d1a7e1d20d3284d50bb36c1a72ee6596a08570c36dc70d896aea9aa76ac60dd59c2b45a9a62ea28e3b4b537c2d41e2bfa6a0ed0d4aea9a96ac3a620b512ad582a8748d230a5d4a102a9424c5d505ab5a16a768be5d82ecdb1b10568a12eda33b4df58cc3)))
(br 206
(pk 7 9 0x2dc2eac18c73b439e2fc1665089abc6d49a6708284649a60f13341d4c95d4eb1350ba8ea6f8d5aa61d15ec9f86a8708669da3cb621a53b42244fca13559960c384384509aa6981bed09864d427e4f8d084d455664a1034cab176dd90b244d53c531)
(pk 6 10 0xbab52bbb2e076aea759a90669da06f98676aeab18769755b4076aead4aeee996633e384618638709a6bbace0d09aaba97b0f11673b58303559919c4d43326a9da7886a8bb8eb09709724cc33b4b55fd31))))))
(br 182
(br 152
(br 171
(pk 6 10 0x1c239c78b421b60896943c468c335b578c37266866839cb32244cb4af496a7681a648baa0659121120cb2d4917542d4448788910b309130cb5754596e4ed35599)
(pk 7 10 0x39c30a7685282761e27392f3b5852d5b96940f1355a30618244d53c4186dc96abf9da1661b93b429c659d621618f2cdab37cb54ec0498c310c6f96a7682d4df02c4a722da3354e7664346d38dcb0630630608b24da321c3b56363c66432c6d9be19635432c09332da7664b53b42c41967696a7580b51e4df6e4e139d3f))
(br 161
(br 122
(br 89
(pk 7 10 0x5bd8b1b318f134294b573463c4bda518f58d6b0ba9926a4192d9b328b8b88132408e1858db563c896b41634ecc92959903344fcc97146d29a0f23ea1922396a1be2d5e105bdbb58c5581ac7937cc30d46642d5210788b56642d5216d437c4e4b5784896a587)
(pk 7 10 0x5889f992199354df0bb45c2d4484b1b4218f37c2ed1705ab5a12e16a58db5805876644fc2c6b59170cd37d8f0c32e216a37c31e2f82fb5a295e76658720cdd0a50d32762958b09cadec185c478c63d6f6a5ad0eb294b513f15609d9b6388a562c2d41a65a8bb1942ac5d9717358f37c324d482edb3665170d696a16ab885bc5db5a16f324a566419a55830c473c42ec2ec990f3ac62acc3324324fa86381c4df30ca52d5a961c8f))
(pk 7 11 0x4e46a834c13e9f9925a9d61a60bb1dac3a721da3cec3ac62c6ba9860c32a413f1bad2bd231630d2168414a2d468c0c337cb561ccd485a90668eb06f9a1334c9018e204dabd26690a6e94accaae1a52a41873ac6e4df075829db937c79694c91aacc86e8d29be0dc8758e72d5b579d8758d3b))
(br 179
(pk 6 10 0x1ba2d4c33d5870a50ad9867a99f07d5b930c34c618375ad66437c69816a4b9660a52d48f30db93d5874e460c7084e58739c2d6386c396619962c3742d5b961cd33d53f)
(br 197
(pk 7 10 0x1861daea82a4b7069902d69ea30e1d64fdc95c460c12f5ac856941861c227ef4b66d282d6d299a90aae097ad60e7214ed6956368439c2cc3ace74fc18719a7aac6bf87682eced2ded18458324a56943545dc8594adab0eab8738694669ea9f8192334f558d7f021ccd2241866e82166f9929d88586e8df0b369485334a555de90cd04fc85b726694a08134c36cdd0dd294f54e599)
(pk 7 10 0x1165ab4a1a72c6c2827ee4b1e2d658d83075a7e58d85695490525b34fc19aba817e3c8f15fdb355c1921b6325a55ac1e2325a53b5636841566a86196a1772d4738335b34fc1e22d48b17f0b532ccd0e59b95fc3565a9be9dac61920cd1b9294592d5cd3b455c0f20893b4b555ccd45d99)))))
(br 186
(br 177
(br 209
(br 122
(pk 6 9 0x5a85a99a1763545bc294b52dc19a698df63c8f03c4d99622d59706f9123325a99aa186a8589ce19a78839c199204c3335dd2d5311b90d594d65da93421ce32e1ab1f57b30c294b5664a1)
(pk 7 11 0x1da54d571ce0cc942ab87540b5284ed6655700decc942ab94af28ea9850b108b2d4665573a41b32d59750da930c2a6d080619da54baad081427897654d9955c2a46a57132ccd0eb878b42216c79960f16841e261b32ab8284db0d3196204758b8b1e5a85a81d5b33c4c339d31))
(pk 7 10 0x1b30648738f52c5975c465c0e76a5975c46bcdc839d7765d99073b0a196cc8cc873b0ad486859705a996cc99aed9da0c33c43543eaf286f8489dadc9865a861a620ee986589ce1ce08133465d4d0f1354c33d5b106c4c70c742c0f56c4b163d9718f6156b))
(br 152
(pk 7 10 0x1b61e21e2d18858788285c35c56b674cb06f9aa332788b53d41992d474c37cb534c2d4cb68ce703542a4c368dd50619e23e85a83c49361c37c32cc39ce14a1871dc22ce72d4e90cebc217e48861cdf2d41a430d870df09d30c2ccb5064f1355356a4744196e28d996f66c39c34c1429a8d53c4c35dda366557)
(br 187
(pk 7 10 0x274c905283c57b354c30d30bd9a66ab0e7a85d9b30d3176d1850b421a13c4324bb0bd986342c39a6d489a850da93242ded48d085bc6f664a130c3465ecc3030cc72eda961c29432c4d4c96a4ed3ac064895684ed7541d21126a87794a2a676a2e07596a354769121921866a8354c33b4f168d9933557)
(pk 6 8 0xea9a9117346cc85c4d294e332332ed85d14a5aa7e38a2ce1425296a0ba167095714c32c4e70df0509be6985382ecb11426f84f8a130cf135521))))
(br 184
(br 144
(pk 7 11 0x18539c32ccd061d8b39ceb1c519f37c286e2ade026458b7ed683e899355b50c333ee29e228662c30c6f82a4c33c43c4d56d41aa30d67058986167264d562c0bdbc653b166eb8ad88b18c78698b34fcdf1671561a6788c59be06da86d498b5bd87754f5)
(br 177
(pk 7 12 0x1a76a543316c39ea13b13b3c5a30f51be1ce1bac789db462622160df75d310f16a53b1d91ad0d6b760df75da3765ff3d5872d5436d429263cf10ed18b08d0a4b0e1326f8f1154b530c2d40dd524659aa059a926a96a61b0ad483b4791e21621863b4810c31aa3b5ed2d4cd05aa8616ec58738a19ba1522c41627382ccdf3426191a16624cd53c5b53d5b1)
(pk 5 8 0x5882ccb537da901b52d54362d8707885984c9ba1ce5a9a6c5b627a87158b18e0c29cd354a172531)))
(pk 7 11 0x30e06f9ce70a7e1c21860a56e4b30ed0274f1355b14c4cb06e9860598cb355b14c461c186d28d296ed89c273ac60dd30c9f8d78284d50b50349e21e2285873545530c3541426a8d48cb2d4c324432c12a61cc3694a50b592a16b6cdd10a68b530c911a12a4e158d49)))))
(br 169
(br 141
(br 166
(br 192
(br 194
(pk 6 9 0x4c43840c9315bf3ad7922e047ca173d9b1bf61cc30eb11f34d750649520ed13c7258712e50858dd50384c32840e161ca1325c965cdb)
(pk 7 11 0x7699a356cb865d170dc92e8e8bca624381e298b2e1da36d790dd05299a78ada61890861861a4212e6ad8332c5b4bc890b2ed39d61977542a41926cc31dc565c17ae2b428b99a1ab5e40c928579064b428b99ad686d85498631c3341d6e28619e2bcb0ec19ea2e60cd3368bada0cb3a6cd8192329ead08284c5066962788dc9920c519a508dc99236b5a0c73ad5d5e575))
(pk 6 7 0xbcaae0f1615630769e20f145d6d1850f158c61477a3ad886b4cd0a91b915278adabcaea08eb4ec287586db0a58da10c51871b6ed9775e55d))
(br 164
(pk 7 12 0x1793022f26a86059d1830f5604cd0db1a158c36d6f0d996a0a5334f1664c0af2b680c93a5e930c30ee687496a1a716ed885b86d852b3ae48748aedc874a3e61a625b41d25e5bb06d860ceb0cb1ba6d96eb785f9e2d8ac61e2117734e11ba0c95e42f270a2e4283d5790c90c931c6e9866d814a6e9863666b43841928e8429c2d6c2e508758708c70c71d664af20c732470a2e116184c36fce960585)
(br 152
(pk 7 11 0x7ab9a0ed6058506199a055dbb335992d40f17556f03b4f13355703b4f1315815e56d0e10cd3a4186509b611f314684c291a2f21a15e436dc535436c2ac685c9354354355a10639aa6dbeac29425f83340c327ccd3b4c51871261772ac284c333430c24466996c19aa78815636261b2e0c336a8f8da9c55e5993b416e3b57907096e0cb0c347ccd3b59960c1576642accd031c36a45afe8fb32614c33b4e92d55d)
(pk 5 6 0x2d4332ba86996706e986c1b028b8668c0b7233219aba8ccade5a81ea61b0215730cb53c579))))
(br 171
(br 186
(pk 6 9 0x8b88bb321d6356332669924f8c0845868db37d5992d42f436ad5ada1b95ccb6b020e997a7a88f99a58c11f2f4cd5b5a153460535)
(br 144
(pk 6 8 0x30d1f0789ea0619ced996abc8332c598635631e216c5b326f8628f10d5b6a14acc96abca86b6830d6d16d6054d)
(br 116
(pk 6 9 0xa494d11d1ba27664818162d310df4ec604c33b4b557462cda834c9d95a9881c93257709d992da9c239a1da30c34c264c37345fde52d53166535)
(br 109
(pk 7 10 0x1ba4eb7e069af2c0a9a1920d537c6e86a8c334ccd0cbac613b664276cbac66286f9eac0ada31609a9429893b13120433b322da32ec08bc8cbb02c59a6ae85fc61d975344c44c46a9421356049d992ae8668d31be19a14313b32cd566431eccb6a3561aacc862dab0a51aacc9bedc8f206a8d3334df29a0a566437c9d4ecc95b5c9)
(pk 7 12 0x1f50df1793554903d5792c6c0a9a31e1a162c3b58f6ac3243b46857958d8107884f8c32d4ed0f11961623b46e8c905a9be32c890b51ba0cb4ecdf42db52943242957104f9e21865a9da6ab32b682f245b1608562c9d830d3131c4c42d4c319c0c35fced22d990c934d5d)))))
(br 177
(br 105
(pk 6 9 0xd6b023423426a8d58b716adaaba0db35a3f8c08d6b1616ac292ad88988daaf21921be658bc85b9d25ab0aa486ad794e4061dad62cf5604ba8ba85d5176056d0649b60a137ccb1ad02850b6b4df181574e16154d)
(br 117
(pk 7 11 0x4c437539179262d886046e4574b797e2d53169d6d0db30e316316d19795b4f50bc876b3237c5fc5fc2d5a75e5815b44ec29ad38a93744ec2f29cb5a3621993b53960cb5575b5131183302a495d0c1a620618c097a74876b065aa92d88605ad1b160c60ccb5345bc33268d6d2d52f6146ac63c3b583356628c097f69d75)
(br 99
(pk 7 10 0x658669e21713b423e97b325aada18a1b6508c29e21d21716d419a6ab627696aaea621cd36abc8d08f55fc3b465c2dc30ca16b58106497e1b61813a4b530db16154902ba8fb0ad1819232c70b62c28c2861b72c0b2e19a47c334d50baafe0df385852842bad78768f50ed384b31af1c21ea605a730cc90bfb02302b68181284c338585374574604ba8605e53b56d0cb614f16854d)
(pk 7 10 0x5d4a918f22c6e45345742de39b0a989426d8668989060988fe509b60b5334325750384a11fc42c8336c870ba9971fc8b32c08132c30a739d2192185204e90284c539cdb10d9717906154928439dcf3b58316d30a4e4615495bcc30628db65c53476b0619a306738ae97513109894a37b0a5097e1852ea508614e118a30a3b4c33a463c5251717535a1756cdb930ccd2d465c3d457452460d4d614ba9865093b3c4b3))))
(br 183
(pk 6 9 0x1be16a7a86e9790605a730ceb0664c32d4df50d6d01eae6b5abba7219a23e1c274a6a26a26a5a8284d336c18637d990674db5e436d8534dbb187177664356ccb623ad834c55d)
(br 195
(br 174
(pk 7 11 0xb8b162ee0e2b5ac58daaee6982d5b511d262629d6bc80e95e4e1272bb8698d68cd5e5316745e49a89a8699d2708356a69d6bb8c58eb05b9a6749834c4e718b1d65d430c75875aeabc87581d6e2b4ebab0a07d5a76d4ed0c30bd31dc5031dc53c5ad0ce98ec1a620699865f8ce8d69b60bf31d833841b6c5860cbf5e4eb4d58106e9850c935aceb020649ad6059d3ad3b)
(pk 5 7 0x23a0c31d6e6b02a6834d9d31616ac0862cdb3d43d46b57704bcf57358153539))
(br 111
(pk 6 9 0x179014a5a99ae6a860cbab661a9a0e76cc5b4c0a9aba82d43d473579535814e45b426acb89896d39c4316d04d48b65d813ac9d8988708748db4c4e708b1d236d3b62d5d)
(pk 7 11 0x7157906054d30d750e93160ed0e6b8abca9ac0a720669021ce1863b4f1284c50cd27612a0cd5e4ed4e4b50c706f0c72d43429c85f8b509730dc5284c518b0bd60474a6a698618b71392d434e2f26054d314bf024c9aaf20dd4d57362c06e98a61b8ac09d23024e52122c5e4605355d55d)))))))
(br 191
(br 177
(br 166
(br 192
(pk 6 8 0x4c5ad0e6b5ad2898b1e34a48430ad2aeacb87392f12f0d6ada524cd6941a7795cb5d42d661ce6bd63b673da90b9831cf10e9374c37add1615a1)
(pk 7 13 0x3343b46eb529c84881866e8e736c97b722d635a62b421aa32e13165d496e4524d6b4266897b52d2ada1a95742bac19b90d7b061ce65db90730ed2a5a12dc1d711f6ce116ec47c18e8f9c29788f8e1986c1b52d2b0a061430ce95ed1708f878a621b96adfb7ac0a73c447c63bc2d699ad1b420e695d284cb15d0539da6f860cbb1be684769427387486d5a31db65da707697637c37daf32cc96a575))
(br 164
(br 194
(pk 7 11 0xd28d7850a62c086583b5e710b302664a16bc6a41aa399ce989b61d630c6646b581384e90eb4844841ed745bb0c90c70c092a618604a113b4c4b32d5e93a59715d33216b1af6cda53330b8ae86486a8dd13cbb0c319957412ad7b4a6396e23e0df66412a61b4ab582d5e90ed32db16a583)
(pk 7 10 0xd98e6b5a26242cc18649d23660d3bb261b9a66af21ad30e0d51833aed69b605a8fa11a354cd7d56b2546b46b5875e5a557417929ccd078af2d68d08d6b327a8bc9311790d54c4db18302d4b322d870648a531c5e587354cd6956d))
(pk 5 7 0xa51b63326199a1b63d52102d4cd3b41ce1b67685ab9acc98a0c32d41fcdb4c53b)))
(br 171
(br 185
(pk 6 9 0x9a85dd995740eb0e7695315741bf695390d297e98ada14d0ed08d9dabbb4aae9d2e48b68bb91d57521033a61b328b863847cc345c908715310e2b52c0abaa686a4c30675a930d5d4d575)
(br 97
(br 186
(pk 6 10 0x1c5332b681f55b498b32cd96a262bd8b8b661d62f2bd8dc82ecf133412e65b52d18cd8c926220d0475c932dc56a5a35754d0b51993c45ec1e2d5aba6cc15d2842d495795a36a535)
(br 116
(pk 6 9 0xa68a386fc66a8ebd9390c0a8e5aaba1b32e2a48988bba72ae8c0a9ad284c5bb1a905ab4a98b322ee2eed483e25ab321e2095794b56a53157535)
(pk 7 11 0x5c5490b8b4a0c73b59905c5ab51dc517129229228e4c57169403c93e244f13b5993556d13901a4dd5b447d1d51c34aa48b6a8ed1aba03593e6385b4dd22c694272714a50c093e2fced19d875341a16acccada35229a5c4c91a92fd790674c418760461d6d6fdb30b6ae210e1764f9ba1315c46054d04ab8a1ab28531574b6b52e1818e988a393168d5d0c91713742f4648dd6944ec5744ed994e4c51a30cd14725ccb3556d724db)))
(pk 7 12 0x4c55d02eeae9d6475a53a49088e85aa62ba82dae49756745b4574baaeeccbd61b62ba3326d86d85a996535754c41b31cce70e75d51d0c52da18b61c39dab5342baa69d21922ba65aea75b5226a192b6a762622ba858858d59351996e4db62c36c356ae89aaea46c574babb6cd89a8a68d5a6a6db164382f2d2a921bb5c5350789876054d1171bf0c386ab923c9ce18b61cc936c37c39d390e7525215b43c48e9172424d5756ccb3)))
(br 141
(br 164
(pk 7 11 0x61af2d28d997313130d855ec05f9927586198ed286688ea423d56d16b1d604b8bb294e919737e6d9861d60d79ba6d8bd8e13a4c36cc384475210e945d736158106a9b60b50c936c9f3ac3740d551cb5b4a6685a9d218e2da6e9b661898849827d8536ceb5cc142c2831ce11b60639426d9d6031ca1674d5063b7ec2b8e98816b2d4c36956d60d5d)
(pk 6 6 0x23e23ebc8b5b022ea39e5e82d49747d5d0589961aa33447c47d8525d756cc1e2bc8cc830d1f62c47d6d57583))
(br 156
(pk 6 10 0x5740c19b30f562cb316d135604c337c2da2da1863b5816948b3adab06f9660f55e46b45e535074b5ad9b02052a3e346d285d8dd3d5e95b4c361d4d)
(br 174
(br 164
(pk 6 10 0x1810302509da619be0bf254618352f297e768bc8e922ceb026436ca130cdf3542626182845a9866f8a38c31b623a30c8b3ada56ac18ecd8eb98568c2621bb725813a47243a47599775da330d87)
(pk 7 10 0x98b92618242649967585d4eb060de16d4ed5e43743c4ed26a0db0c766ceb0d39d66189891f5cd75605ab18b0e723ed4863b0213562c1c2d588e9a747da90c913523e19230a63b4e26a708dac0986074af23528f9d61a92ea262d6af21c56a4262d48d49d6d3a3e61b46c386584d42fc5b49739c47418b01ada65b566181ce6e83348b47dab03358b665833ad47))
(pk 6 8 0x61c5cd8106fa3a166c3b0a1be0c2b8659b0eb6a920599d6ba837d1d5ec23e758352b68d3b0225e5edb33acb361d4d))))))
(br 213
(br 174
(br 26
(br 210
(br 163
(pk 4 4 0x276bd8675835b4306cc8dd9836858b)
(pk 7 11 0x6a91d2fd6d4fc2d474a762f62dac38bd8b6b066e8d48c3b4e5aa922c62f22f273b161869d94d0b5525e914d0749021774edfd62c60cb9a921c204998a5f9494c5791831262ea40adad08b6862d7353413174cd55243149893b13b8341a7314eb214e716d1311aa16d3ac60c50a6237a7e316a697e2da0c55b58313f3426a58b374db06d97a0479423a4d33842ea5e818e18669b52749c2bb8d085d4a1152aba620374bb62ce94ed35))
(br 110
(pk 7 10 0xa12da0952dc30ca11d416e668c0a7602049730cb751ca68cc93b28e5ab6a2e228e29a2e29dbaad485c5475b42840c25b868479284c70a112651cb5384d507497630e30e604df59c758302a698e15a30217330da9284d338535)
(br 120
(pk 7 13 0x30d31061868cc361d315d41d6698b69b51aa1a15b5750c5b46b8986a3865860cbb58c01317a4872fce7315831475d4eb04a832ca158c3541aa50aee5990e0509d6c18759664f99a17e334262f283429d9be3c86a5472fc284cd1770a91e41527397e335b53142cc5a808643a62509aa2da36aa6aea619da0674c398137d6730c0e92cc34c952f4eb0d50bd34c03cb4250ace3a4c34c535)
(br 90
(pk 7 10 0x1a913f362bcbaa39261cf48619634ec60cc3a7e306604e4a8e2ee11d1e5791bb774066ada9cb3223ac0b5a76b6a0a3ae2b6847d995d43acb1860d9918b5c53f0e11813a54908f9bb1495dc12665866a92c1b320c369c2c6d3a76c09da08f986b88b6b061a60c334da7605476d5f5)
(pk 7 9 0x19d1c306198134ce11a11b629a69a629a8a38d094d4c5750e116323e5f85d83b4c32fc671311d226269a6a13f33abc836c7699a1b639d3168439e60c18ab3ba6d08989771ad74d9d3544c46a4e918713b37d670b3aee1a159d3134d35285e1)))))
(br 37
(br 186
(pk 7 10 0xe930cb50e70b519b5ecc35cd3108eb4a23a6485e84c5a52fc3145e9e21d619a8e9924f861d310c51a95cda50bc85dc913b4c53c45cc3ac669da302c399259861cf10715cd5cd810cd9c565c2f4b9b9ad4836c61cbd4c401d4c361da14c4f15e4a153437c2d447da160d47)
(br 154
(pk 6 10 0x284df34c5e54d03f8f182dc7f22ce908b30cd362c05b9a6d49d20c936d813ac12a6983c4eb1a135236cd32f40d322c5e8cb8cbb52316cc96a74aae9893b)
(br 98
(pk 7 12 0x12e6d8dd04084093ee29773341dabb9d60eb23a1d649b061d617a8e9a61813b28e85c4d2b42b6986a3860c62d734c403c94278a620619e2988d1b16c3af218732447c14263af275830e34eb998b78431cf1285316041d2474c91e2da860d310b98b199a98b16d2a9a16d58d3b)
(br 90
(br 226
(pk 7 11 0xcd1795b416ec083ad810759d25bb920bf3ac1834c4bc97e8e8302989d217968cbf30ced5242f2708c5ae60eb3b461c2da7591d3b4bf60d3f2760dd055da362df530c4743a412a61ace16f2fc1c249adac5bea698b38b398b18b254bf60d47)
(pk 7 11 0x1993a549075a3a9f8c189db16276b88bb8c5bb2bcbd22c62cc5e4c3a926482142cc4c4eb27c19aab8499968e82fccb39d3f0cb9669d8988669e23b2d6855c79498b06cc830da7605f5524ed181030cd3604c1ace0b734c2ae6e986c5a8e29227630ea4b4e2769c832d63276525e90eb1713a43a53b187524c9062cbcada23a1664f99a316748c585faf2c1a7e1972cd3b3b41bb6658b51da5))
(pk 6 8 0x25c34c34c793840f26e99a2723b26697a1c20699426d86999ad4966276674c382fc619ba0cd1bab9b42c5ba618b53419a63a920ed334b308d14d384292618d3334b70cd2f4e9)))))
(br 48
(br 186
(pk 5 7 0xd282d4e2b2ed481a6c0adaa38c0827cbc9e26686482f23299273a3a0db1aa508354a16946c4f14c54d)
(br 154
(pk 6 9 0x3020598a6986e8b1626231c79056986166758509574c4d336c22c18e34d771775cda90e10c90c93ada95e4e9033ac39869d8c703258151c61d3134d67)
(br 106
(pk 6 7 0x28e28e5f851cbf6d44ec62c17661a76ceb5223a1b562ccd0c351c142788ef1d336d3b5c467436db511d0f1335710c1b16e281860d35dcbf61db553579)
(pk 7 11 0x9882f4c318b2e66d89d89d931714e96a40db335315c45e465c33e9f93b62c4fd6d2f2d481a967cc31a916ee48d3a8e69b022ce0bb99a4c5875e47142cebb9c54ec69d4760416d30d47061a760dd30d471470eb4edbb33490ae2da860dd11876a462cb1898830675a7ee2b0ebc89d8e1b2e48571694b5))))
(br 59
(br 195
(pk 7 11 0x498535e90ebb6aa4aee04751f6a41a69aaf2a683d2da9a92d418ebb8bbb426aa926186d93b13516704099aa482d4ed47c59caba6a9886e8ab8374db355495b405d9b6b6b3a116352674bb59c2ce64a3e203674674bb4d53b30dc3019274a3a5d81d249a922f2a69a61769d836d3b1771c51313c54d5e42d447c116ce86db42694a13554930da3)
(br 192
(pk 6 10 0x6e86744d59f30c31433e61aceb69a633e19f392699863529a8e68314e71e298aea26a5d5795342166184d43b49a916619be58d3b06f98619f30d4704a9860d33843b416e69b861263b48b30ce971549)
(pk 7 12 0x33a69aee0a10e92d4ed0a1534c31492762e61496bc7147b4e1ace5cda96844ed710e91a967ca3859c22c59d3b70cdf14923a638d6769860c35243a43b5494c409ab866f87481429ab52b391661a76ceaf60d49c29a8b1a762ae355491770cd0cd58d3f13119f334334ed0cd2d5495e599)))
(br 154
(pk 5 8 0x5e8b50df85baee2a992d49d201bed0b5261ace9d81cea6830ce734d6704896a08b2d4c33a531)
(br 106
(pk 7 11 0x5349d8bc83b4a6af2d88bbb422ee2eed092a05b9a6d4845a76ce99a3a228e3744ab427085d82d4e113f4c5670ed29a33a7086193f4c4bf05249d93e6484c5490459669d9da276a399ada860c931a1276a382fd310509861865f99a7685e58b1a70d0a3edd99a485d30b32d5a5)
(pk 7 9 0xe15243848e8a492a76b061575257716313161c76af210a0cd62d3b0cd51d711d91c24c44841ce4ece93b5e502dccd32c1924f9d23e80973a5a930c98822cc31a60549d661b063420eb6845ab065f9c21860e930c4eca4af65b82cc5b8c34eced06985e96f30d8b51ccd255a5)))))))
(br 182
(br 26
(br 188
(br 210
(pk 6 11 0x6fcc90b51b60c317add96622c68430eddb725299a34290a921921665a839db30c3685210c30c32d43545a99266a8610b3345f8c5b423062161aa6d85f85c473294c975c56da137c2c635a5c42dd1d3add72d53f)
(pk 7 10 0xadb1e272c18c08c0b3e1a1334ab8ad86ab429fbc2648b394d0c91d52d4196ea869a36a6aeadc87442f5a11a159c0f2d0b52f68684cd79412155cc30c7971664b50ed12129aab83acb34fccb052983745397544fca685e8619527689882e8cd3b4b51d535427eb389094917a61850c9cb5275824549372332b899a52b6a3aa3aa186372334cb2f54d5d4f1))
(br 195
(br 156
(pk 6 6 0xc30f11b61a76ccc348463c618708629866d837ca51a76cd2169436c738dc8b39ad6ccc31ad19a18f6b47d46ccc36a5212d4f5)
(pk 7 11 0x3522ea6b5811170d994a618db5241a61c2618ba96a5884f82d5b308f96a7698666a8618b186a681866e8c927c17130dd73ea5a8e88e8b1e6a5750c718134c6d43ad710745716d5b330da750d210ce98623ed183b5f550c2ea9886e5750c31b37d52150cb51b90eab5213e30c6da92e49c2ab85c5ad039d432d5a90529da31409f3ad430739e25981ce599e276b6ae482164fa861436e4b31833163521a927ccd50cb56953f))
(br 209
(br 90
(pk 6 8 0x14719747c66463ccd2ea9898b55c3063067698f47c0ed6655762d3907ab7e2e2669211390cd3b5830dd0bb3b458d7163d43)
(br 118
(pk 6 8 0x1392ea6d85343153947c18a9cb165f829a618cd354306a1aea648c18a682f4c54e4c30c504793e30c1a4c5294cd1435d4f1)
(pk 7 10 0x1a627214367d8f036cd33358b55c34c50ce10ab9b663d3958c4c44ec55d9f2e2a18b8836cd32046659f0f5121684b888ac584fcceb060eb2765c54363c55cb8b1630842cdd1921b6d286e9aa0e750d751f4df13105daaece8664e1272c58ba8baa62272c18b8b16308588c9058aae2aeb89213744e4374db6941b6ab9aa34250d751f4c3)))
(br 223
(pk 6 10 0xd32ae29a16766539016a9ca76ea84854313f0c31b69c8b38619baceb867ab1606eb661b33d5434e43ae6cda54fd8337c13962c5c59d13913962d99754ed)
(pk 7 12 0x16366413962db93523762eed3b32ea84e44e59962c46c17ed6ac6c0b6a3aa23e55cb9a8e1ad30d435d40f299aa6830d6706e94a66a86c081a678a9a1a6a1aea08faeaa686398b50d6318b55c316ab8c08628d2618cc8d6876b02da99a9c89c821ccd0bb50c4e41a61432d4872c4cd1576a5b304e4b114342c50ce16d56363c332ab855ccd50c214335574e58b81517)))))
(br 37
(br 90
(br 161
(pk 6 8 0x334374eb13f076885334eb0e70429da669be598738c383151d073a427a8fe499a60d34e439c11e7a94a13e1e213e6f9026ea4217a3d4315a31ba66837ca50d30814c4c518733222cdd2c4c3)
(pk 7 11 0xb355c62c59d750c318f4c4346ccb16aba8e1573b43b460c3765c5a53349094abc85e963181714c18b18d18ed3ea13e30dc955c27c38452986d299a98a923165e430eb886faf2da8bcb520df62c59d7906f9a32f2abb6acc8c38c59796b462cbc8bc8c19664f8b198342ccd17917962d216953f0bd0619dacc85e8fa9b56659f18b03c986bca4218359c27d8b0ed1210bd744a55e53f075af25cc1ce2f57908137cc356d39))
(br 122
(br 139
(pk 5 6 0x1c218632c58cdb06499a28e65aeaab80cd30d813751b)
(pk 7 11 0x6d9922864e4d49a60c93ac0b325cc936c4844e4db34d870c5ac632e62d570ab92e352698d4b8a9c8294b309ca4229a648861491e26387392e34c771a71752aea681a63c8f119d3931579059a9a1a69c81e2a698e1326984f8d6a724b8ee34e34ea6869a7262b0e6186d8c305d42ce9cb72628664812b45344fdb92c47939c5d459cad0b30b332cb10ad14a0d09025686294a9086b54d2c4c33c416214348448567294c3374df))
(br 98
(pk 7 11 0x1432361a63c430dad28e09f30d430c3b020d99e2c0824cd306991661b0ea1a421da2f2a1ac6d388b8cc867cd363d570f111760419a6fac61923c4bd0b716737d21534cb012e34cdb6941a61a658986045af2589d67897a1be0b339c56d793ac29461c61ce71a6d482f452b527881be22ca51e424cb1093604dd30d210ed07589d9be7888b837ccb08b24cc3374a566539)
(br 186
(pk 6 9 0x76839d6369c3ac48413e7597a7894a183186c383b4eb242528c397969cbf045ccd0df58dad0bc9e218639d170f13b4bd0b39be9099608b97a664b999616745d1b51c1be352334335a155cc90df0cd34c46c9f7fd43)
(br 210
(pk 7 8 0xc309f98e224b33345e442d6327e27e0eb30cb33348e99219637c1dc6598622e12e2363b98662cdb08b18e14330cdf484dd06f96613132cc30dd1be0cb19c51d1b30c3318731618676837d636ec4fc61d4960db90c9474bf)
(pk 7 10 0x6f83086193f27ccd5243026697a1be27e524cd0bc855c9f04f8ca6199aa4b723c8534186a19d637d87066827d4337c7955c3845e4eb17137d633240ed3ac1da7596617e0d63b84789f2f4c3334192758b314930cdf3c44fc186a394355c55ca18df050dc955da313f0ab986a1b0eb88a68a190b0cb30cdf484dd))))))
(br 48
(br 90
(br 220
(pk 6 9 0x19ad29da18171432c32c4499ad294a272ea95213f59c4fcba9961860eb2cd3f33431646d4705e4cd6953f2fcbd0c3b4a030dbb295a533549)
(pk 7 13 0x27e5e92118152448447c47da7525a51392920dd4e5211755e5a9050c90aaeea819aabb9211d0dd0dd294c350d216d41da3aebcb2e34e286ebb0e0c09872cc14a619baa1a42d2ae217530ebc813168cc3aaee4ae21212aee48485875c41d618628624261b466f866bc20e6966a18b8a7f0094abcb4a2ce2ce1491d65988f9865f861a42388a48fa2924841753b4c39662ea4851f69489061a420d3186c3ace6eb521521861866e8a194937d21605c5))
(br 186
(pk 6 9 0x1a90dca2e8d86f8112e897a1a690bfea183b4604c92a403d9966197e324196bc9e25e86f8167294df325a94854d)
(br 122
(pk 6 9 0xdd1a63c9869c8c09630569867085ea722f214a3c9813245c4c589cace6e9b60dd2a43249f04fd9d32d830c30dd46d8133417ad2827268c6d714529e209d0df294c337521)
(br 106
(pk 5 7 0x5e43342f2d397e0aba9a619967886583c4d3b0e18f32d576d4324324194f129461cdb69571)
(pk 7 10 0x63d575c4908a48bb87092617a3b4c3195b90c30ed090aae30ed3986669e20a49861d68eb0e06fa423caae0df78c8eac66488b98708baaebb86057114308b4e52130cdd061844966668bc885ac64fc4fc30cb33348e9921962166f86598610b45c46cc33166d80ee619be909ba2c630c28e61a361da1be5989c8a4866a6265986338d19870d3baa42d8b02f25ebaac59876ec61c61d3960db92fda5)))))
(br 195
(pk 7 10 0x6d9430354932ec59cd36cc2ec3c4a48e72cc534eb9b334d770db0739ad50cdf0b39669f86daae9d869dc50e16cc34ed98708dd36d4907096211f3b43c4a5335430dd0648dd2eccd052baa524ba96a1b61d542ccd3855711f1a753409314afa96a0d322da750d210b116a0b52c41027a99a5e837469b8a047b52e2b46908598dd06e9321325e55b3d5ad4e4c3)
(br 188
(pk 7 11 0x67c675bb03c4a537c69ab612155c38458cc90c3078b32ab96333490b76a482a4f10f16046cd570f51ad3c5395341cc32d634fc1767686eda758c34eb18ba8295393c464b3a11b59c11b66cb50a53c4cd3b4c30439662361be1397549367cc3030cf14e5676cd43)
(pk 7 10 0x67490aaea48186528ed55c6ccd34e42ae62869a8627208750d571576a5b30535eb2e2daac6286272286abb663d65c5630d30b52cc9889d8b1ae26cd4337c13f21db305a99aa19dae682ed311a950c1b6aba7634ab1b46c7867cbab522924e43bc3bcd350ccd11b3b41865349d98a16a988908d312132431e85852bea5aa866f818a61a9a0664dd22cdf0db34d396fd81))))))
(br 186
(br 166
(pk 7 12 0x1861cd754d374c1dacbae60f14c432cd0878a62ea8dc8c90c33424c4f12f5790eb1b934c1d66583155b3d4c91770972ee989e206dace4f8adaf6c38dc8db1810639923c5b30f51b60cd604c91b5ad5e44741966d84f9e27aa2e3061e2754eb3b51b1a905f9aa3251d0d4b021a50bd30e5083463e94a64b528e986908d98df1171a968c10b2ecdf0d9b2e61ba6a1832478b623526b5815cd63)
(pk 7 11 0x16a5885c5d334c2c6ff878839cd3085976b19be16314704b962738d69e2cb8e661ba61aa0d29a67a9860bcb320e72cc61b2ed985c5a363d630cc9ce05c4c36cda961cbc8d286cd875e468c30e4abaa34661d716a5d355cb550c0c316acb85d85d8cb39c352664e72d42f6cc8d4b2e61b4633a0eb39c39a5a986d48735a965d874c535))
(br 166
(br 188
(pk 7 9 0xf50ed6e433e7a992030c9f3553104fb3e7a9e21c20eb37d1d0f118b37cf54fc52419aadb5a0e69d618678b5a19a52432431e669e2d69eae2b020bd0bd34cf50f526ada817acf9ea06997a7ab521bb26ac0b8a50834c75a6a18633e4d44d4d336cf573418a7580cd34cc32f4f53c539)
(br 210
(pk 7 9 0xed46c30e6186bd1b6fc30cb18184c348446c8b92b0a845daf7954916324211d62c384956b43b462d872dc56c35a8dae6dfb9a0eb25460d350c3b068d837861a2e18378c30de922e5e8254c3525630648a108b294df485a9)
(pk 7 12 0x56d211734c42f405930ca10c9173076992c192e3c4bd11d0c34c5ad46c37c37d1d0648a137da94844b1871ba1be316c392f73462c7941766da2e1b66fb9ab18588db0e6b5a19a1ba4abca35a6a43749519f56dc51830db6b42b6d6b8ac39861760a130ccd0a498635a30cdd36d1746cf50e118b37535)))
(br 154
(pk 6 9 0x13133a36c2d4694d498606e8c927dc9064b52d2a760b5734e4839c61c5cdcd30cb5695313a41c21be739861c21a130d8134c1b66183a4eb0e934d7756d39)
(pk 7 11 0x1eae68dd83b4b525e16339ce950c13e7692f12f39c0a558d792fd3f69430264832416e14a66992ccaf26a8668da8599be4bcb51a331e5f81d266a2e0e930cd983847498e8ba361a761d216042c63987096a324192758e929469ce28764c3a42d9874ac65b837d21037c468ca5297e2ae1d2c0992df85a858db37642845a9921d71a76cdb919713f67430c324df05097a7598e05097a75869cc33a4657a4a53357969549))))))
(br 70
(br 235
(br 174
(br 194
(pk 7 12 0x11f1a13848e88e8649d61c21c2cf91b0eb0309a67092ab9a9a0873541d6c19961d624c0cb1cc29a32c9f3ad9f60d734fc484485a90e90c197e199284e958ce10ed0b184fced3540c31bc5aa367097ec18699d298834c10e5e860cbf384ab6943b4c90384e934c954754906eb0e2e69f830e4286496e0bd2d4c33ac30cdf3a53b)
(br 154
(pk 5 8 0x157030d7355c30d8704888f9d2619a6c586482d4c3b5261837da159d3b061cbb3545cc2d55734d31)
(br 106
(br 210
(pk 6 9 0x5d851c2aea3b1612aa49c21de3b5312fc90827e9d9da069aaea38b5a76c58ab96328ebc85ed3b1830c9037cc930c4361d63524cd)
(pk 7 11 0x3524ec095524ed1495dc6c4192cfb3a9d99a1d16740a158c1676754762c671cd1bacfb427085d8d482cd631263a2b5834d5751ce111f0c39a6bc93f060c973b434ce1525312fc28e5dc37d3b3844ed3159c3244c4b98699635245c4b5867d6b22d3b10c62c9d84c4bf1923290a23630634cf147c16ea482dcd353577335b5))
(pk 7 11 0x9f8c59da13955c67c23aecb4ea4b0e1874fc30c9886c59731666a76b8823ec5a8e0df59d3b0748e1177795f55241a67086b4e10e10cb334ed02c6768f266832ced4c434c5f9c2fa86a42b322ae5c45245b8b8a8e668a48524cd2dce90e91c24c42924ece913b3060bf55d793b5e51341714ec16b61cdf524cd0649be276156a4986748fa0bb99a9d8bb8a38186ab99a9db322ee1869d8988bb99a8fb42c5846ce11633741a14c57b34d49255a5))))
(br 194
(pk 7 11 0xd2839812ed999f694c352447437c5b8cf9860e91be64a3aa4847ceb0c30c30619d264a3aa4b0e9082fc2fca91e9116789861c23a4186909e2698c190b1710ed6644edb13a4df0eb0df0df3a421670842cdf3a5870709a64a92f69430e37cb306a96e98b62a6ac61da3541b16d46fac60f537c63da54754d1210698658d317c34c65b32989e217e4ec3843a4d34741ea1ccd326409897e708f534cb56940ab34c872c64ecdf5253f)
(pk 7 11 0x698126d99a6c3868d9f05a91619a69b66ab81c2658669a6cfa7e1a61be1d2334d361d636940cb67cf50699ea9ca9a1a63d5350f5066a860cd5e419d214cd3b53f12f0df33474a92d283d5730e96743323c427d1f3a5a54d571)))
(br 246
(br 174
(pk 7 10 0x2ce1312144c4b1a92c18b9ae229223ab18524ed4c5790dd14912a7093b052452495684e1276176276b38708ed0ed47cbf4c5b535435a1bed0ace13b2ae6a8b9859cbd5e4ab9a698a6a0b9b4260ce107492234212ab59c2a48d084a9861423a4c19c2a68d089105eb620c9215a138461c48ace9d81aa3859925416b4ec3a2c1a92cc83a5a36c4b50e92d6048a92d09aae683a418368d9d21d3f0e9524f14c585)
(br 194
(br 177
(pk 7 10 0x12a0dd6cd8730c1c24a8fa9b31b31764ab320dd0b7354f54856b01d2c39226181767697e16a74a621ba34236665a427ab62a486a473da10f15acc306a82fca9384950d9ad636612f754e161da1097b663664bdd33060e96cc1c2d9a5e48830e97b660df385837e5a96942dc19730c7091634a5b96605b9ce978384852fd316c54d)
(pk 7 9 0xa48d28748684e11b330da50c3070986b586196eb7a92988bc851cc35bd2102c45f29c306196dfaf2a482cc70a5e9d8b9876b9e25e2de43821d6f0b31a632cf16641a65a8bc9aa1a61326a9ea25e25e5385f8d32d4e1695494c53f))
(pk 6 9 0xeb1e43e96ad28d28cca621a54c59f4d434c60cc906492f3c53f1a34e45247aa624d45342941a69fa9ada8334ed07099a1c23e828e3259f6fcf5525a547579)))
(br 174
(br 154
(pk 5 7 0x6f967047cabb0e122186749a6c59d60e955c59c67cd502d4c33a55734d31)
(br 106
(pk 7 12 0x5e45e5a903353b3b44ed476742ee6682cecea8e30e1a633e49b16a69c2d080de33ea485358b5ac30c674d3306a39c216a18333ea4b425ad312fc13f276ce9da51c2cc8f8ceaf65dc1dabb9635e434c2cc34c6521434d1f62dbb0b199637c5dc51d790b1bc2292c3b422c64fc1969f8bb96352443664bf60c32451cc18860ca4297767ccd6d42cc69821c32ccd4c46653b3b41311c249b1619a19a98a92d0812a3354958c62d3b5ada5)
(pk 7 11 0x11f51c9db1630627647c1c2334ed07097e16666bea0bf384ad2158b0b1b066b54966403519b30642a7e30e55d493b42f423e66a3aa3af219a7642aebc9da2e64ec60d495ac4ec664bf02c9421736653b33427646cc35ac60c5ecc1ae61c219a0bf384669baa693b62da1255a5)))
(pk 7 12 0x6499a36674834d213d419af08c3ac603a4cd5ed1b05e99aabb66dc846cb7834d9f4fd9b05ab6619a37ca5262c3bd2d28708d692f33e36a6b5873d54d0e91ea9a817973d3f03b5bb3354312f19a3a54969430e18698b4a1876959f4d571))))
(br 59
(br 235
(br 194
(br 159
(pk 7 10 0x8e9aa558384930be0ae9c2b98859663987081c24bda324d0b58cc713b2166f84eda313111d03c48b2c49367c2c53b5cc3c56332c2c43c4284789262ea2eab596342c870b19d22c4e10731be2ce859ea1210e13a41ea39932d2805090a70a9274aba1922c4df474d3)
(br 177
(pk 7 10 0x5d8619b11be7481ccd521609530c1aa618e134d5d0e110b324df0789862ba17a1a68e90b6956b09896ad89d20284dd6a4d523a1871a96c4c33c521524366d28f1175078a62d2b722620dd3848b0f52ba1c247da52ddb11a50979c264814a8f9c26eb520f157430e598b76940df4c5a56e43841a6c396ed886f8709ba0db3142546f9422ea7a83755d10b694e134da974c2ba6986f870ba2d9870b0e0e11eac3a160f531d2f6854d)
(pk 7 11 0x2920cb0399aa45cd353575061cd31d22ea6fa9a16633e6186f9a50df3251d0d30cf9775e4f506f8bc96d3c5b50bda3a5b49730d875252111b01b650b3e3c5734c4055b3e69ae68e8474d351c18667d3111b06394237c61cc9475210d31870724a112a709a68e830cc705a9a65ba6274a9207482d5a92ecdd0db68d874ed5d)))
(br 195
(br 97
(br 174
(pk 6 9 0x23eb6a7212e376458375c336c15a6e8d4976b3a7611f58c3a6b19ba1be08f31c8f99a2f2748374749261d28fb4a5a8b184b86eb4eb68bc91d4842f663848869b461926394e47ccd35549)
(br 182
(br 156
(pk 6 9 0x4855737c47ccc9ba03355766468d213c4116cc9ba628665670699c23751f0cca42ab8588714cd55db90e12f4b506999948433afa8dd36c36c33478ac60ad36cd350c5e4334bb0484dd6a5c356cf5)
(pk 7 13 0x16a458db55c35ad986991f48437e09747d1b02999a5d96a0d53843343d26a42ed71335a50df0d5335992d5bb05daeed1aae1d579c1e22425c40bb6cd1f664b57d43843c43c470b32ddbcedaac6a186fdbb11b1c26d83848f99ab1869cf10dd1b346da50f11ba3864f9ea1ba47cb548549))
(pk 6 10 0x6686f824cd36cd210d399ab1b4a1ea9a81d2aba8619a1ea5aa9205db4a7484c5a5525355c4068c3a46989a86f90224cbb6a5574c4b550d75)))
(br 157
(pk 5 7 0x2da06eac64e56d2ba5d86d8bb05d8db5b5430d52ccdf)
(br 47
(pk 7 13 0x6d823e23e8e9165590b31c3246382162d4cd5b5392ec5b4534f503748b42c2da7a9b663ac616227e85874a3a2ba19202254929d6336c779aa1ba5a842d5710b4fd753343a4366d294d3344d5390cd0cd55c2c5395b45dce1aba7088f9432ea34a8e8272bca9a524a73d4d3)
(pk 7 11 0x5342daa68dd334bb07aa4229a858149334534f513dc336c1b616a70926479a62925340e124d4957438436ccd3522422ba2ae9c88585351f29cf56a41066d99adaada638384c711b50c14e6d8a19c2126988384ab0e124d1d34c1666388e8909ea0b729ccd34d7714929a1a55255d0525cb3d44bc4bdcb6942725883849306399a6d86989c9b6f394e1c224269a3e1be34c3466a54d31d0b6d56d58c4b))))
(br 199
(pk 7 11 0x2b69f824d3f0db176a1827ea199a3d41d355c9f9268e9a61c215b335ad11b4c42e6658499a68e8961761b637c5b40cd5e5d35d4bb50c4fc4fc4fde315727e6a99a27e0a768d753d424d1d34c8767c4fc69442c354db55d6d4ec13f3a22626aada0bb37c4846954934d1d5c563)
(br 204
(br 188
(br 120
(pk 6 8 0x55cc30b512214251c59354272ab963024cd51da9fa62ae8d386759f2c608b30c1966a85d9da66b4623855cc30cd06599a6a82955730d7102ed5730ced1956d)
(br 100
(pk 5 7 0x3aa6391f0c752450c34a66866adaa4aae2c625e1a6cfada9f8a393f33e27e2aebbae658d5d)
(pk 7 10 0x2ba5585dd5d1394d59d0b9b3e27e1aaabae21395cc9f84fd6b2e6cfb3a17367c16369d5d5c45dc5cc4d4384d54c59f674a17341566286191d11d3d49910b1d2334e105bac636658da70f532c16e489c26ab4a0ab9beba827e97b461391daea87a890aaedabd2b681d2ab9daae85ccbbaae0a4a86b5876ae6cf86393f13f5c5637342949f91f1b32c6a48748748909aab887493f3b557694b5)))
(pk 6 11 0x15d2362ea292aeac62da2dab9813b1ff30ce92ed3505db7e1a614330cbb33417661a42b6834c34cc350d7568c19a5d8508525b530cd305d89ab6a74ae6aeaae26a13f16b51d315d57b))
(pk 5 6 0x9fa3a26ab886949aaae1be9faea29206a9a6a4a624ed5d)))))
(br 182
(br 194
(pk 6 11 0x2629f81e5492762361ba1812dd6353458d3b3142766280d56cd4d58da54c4db08bb420739ea6285cd990b539d314fd2f0d1a7e0b546c46cb1a9a61a4227e4ec4fc788a686cd994fcf534c4844ed5d30d67)
(br 195
(br 151
(pk 5 8 0xbb03eacc9c25a8cc9ce3aa3aad4a9ab1873855a862cd3f)
(br 179
(pk 5 8 0xe74fc9d86a55d1a91b96d466c1badfb52e2a7261834d3f6cc33e9f8d986cce2b9e6e5bf4e543)
(br 109
(pk 7 9 0x3253b0d30cd1866ea722721929db3a19229a698a4ac6bc8628cd1630e71aa15a29cc334c7906f9c23a2b1992a1885855d3b15d69cd51430d315d375390272738f26f8354324c324cbb4ecc57242f26a8bca9a1be17a7a8334c5375390385bf1e458cc950d9f)
(pk 7 10 0x16317975458c6cdbf50c3c431c698be9f866450dc530d390354ab50c2cd3b05986996e6aac638a6cc1492d4bb2deb185d8e108b0810f150cbb14342cb555c2ec0dd68c47b8a52a726185d89f03553f34cab14d14a58c29a50dbf55c143714a54e4c367ccd))))
(br 199
(pk 7 11 0x4fc0d34fda35bc55c55d816cc4fd3b16f13b55c5bc3329daaee49b659c27e6986953f1a35bd4313f13f68db316b58d2111b050d9935437c50cd32d4b106f86a976a18b389f9ce6987388ba862f8a1ac67a85d8b1996143714534c534c50cb1858da92f271458ca393f5c5e335428ea186296f17155cd366ccd06f99229a5e4e70df0a69766480f26290e28eea9a6589674759f)
(br 192
(pk 7 10 0x14acc91b2424bc5e430c7885acc33751b1790f39ce3343d5210cc99297b42b1b4e04e4c334c08f2e2619a6668d98d305a9a661a42ab85352146d9b0658db55c1f5675571b55cc0c91e26fa421921b330cb555d4366418a1675acc33751b0648aa17950c374bc95d51da708e8cd51ccb0669860991c26daae0c350d213d44842d637d2150c1c25895d51cb534d9f)
(pk 5 6 0x56d6f14958c2e2ab84bdbb58da30d09e236a37ed0bc23aa37ed0b9acf834ca3ade15d29a6994367d9b)))))
(br 174
(br 179
(pk 5 10 0x9f861d4d30c61c13539d7367c5cd3f4c40d491605ab6a675810c96a4bb61cc313f5cd3b)
(br 144
(pk 4 6 0x1bad08375a1535852e22f228e18a31d9f6051d)
(br 116
(pk 7 10 0x1ad604605730e15e433ea48c089fae69d8525814c5c511d1636041a661b8a0a68b73251d5e4c51314d43145a87887696a0c53c44fc6f8a49a65a90e988a68b186e98161c302648dd0ed2d4df4ec3c437c3b446dc5524b54c4c30dd0c71a664831c14d605c77d4a10c0a9a6e92a186292638ed14706f98676bea2e6173665490dfb3e33ea3b020c337d3b714b538585)
(pk 6 9 0x3425092ac281aa508615a93749552437434c851870a11575ccd34d46ec03cb425092aa6ac6708ab82558558c064976e1b3ac3a760c2a9a628615631810d53eac2870824585355491794d4d328531))))
(br 194
(br 166
(pk 7 12 0xdd0c351c061ba66eb021a69f9ea1b69881d21c23752f6cda518f6c40bb06db3e618b7255a51b319f1d217697b4ad48c78d2ad63766b5b31a961d8118712f6b46943841b65d9ea6484c4d53c412ac08c3a3e6eb66d8ba60e66046b5b31d361c61c7088b987604e9037478ba2d9a4208f9c2639170dd0649c28f82859f0e75ecbb30d2f68563)
(pk 7 11 0x1d20d32c4874fd315c41a630ca12620c34c428430cdd604db05b9a6069b325a93b38439c31c31cb33841ce599ea97a7e0324a732cd50dd0dd4edad03846e92a6185e9ce0e62de659aadd85a84886b4d996a61b6274ac61aa1aa4a8b180f24a9aa16e5a98616a16b6cd632cc37ecf9635e4f548549))
(br 166
(pk 7 12 0x272d4b0e1621ea78832c931a69f8c38c34e59f061b0e1ad61da90d35cc1bb714d6b0e1eacfaf206a59f314d34841a5474284c334c0f51b661b0e18730c61c4851d6ccd36a461ccfaf22f2062b926184d5d567cd35cd570990619b63c531030dd32e67092106ea921120611bae9942d499ad28a18c306eba66d8bc8dd1790f145c1f45e4a130ccd6b42926e8179284db30cd367cf546c694d49870509ea2d606eb5a6d9eaa4845da55cda158d81)
(pk 7 10 0xe681da4bd794fc3a44fc749daa1b4a028464864b6a66b3ebc866863ccd2d40da992c399a0913a6668b1866bba7a58767d7912107099a1be0bcb3ee79a69096ac0b4aa485a830d9f3d4324176c386a4509c26998618732436c6186d8c361dbb0c303a5bb30cd34c57155d35))))))
(br 184
(br 174
(pk 5 6 0x47cd308db16b6a8e2e661d3f18b30e156316674c367c61c61cd536d3b)
(br 186
(pk 5 8 0x1a961c7559709f963354df09fb2e32ed489fb0ae4b9a16330c32e9f96335455da31571574fd8769531)
(pk 7 11 0x19a01a97a37ccd0a48285974fccd4c4b56940a536d630db1734bc1da3926ab4a98a7ec28988db4d4346da819a37db56a5870f11be33ef6a7e27e28627ee2827c9da7e27e19227e7893e52818690aae5ab6a27ec2b0ee48758c308f9865a88faee14378c13ea1b9211f3aca1837ccd069aee30d212d58755c61c475851495e46148eb2eb18768a18adad6c78ab8375bf50d871975e53f6956d)))
(br 188
(br 159
(pk 7 12 0x15b18f5b4064b06d2ada17e306b685b5430c760dbf61c0b561d6d4bc2425e8748cd2dc5740cd525a54bcb515d2da64a3a7581aa69b723bc6d85f8b50c18cb695e13844bceb09796a19a6e56d05e99a16a17a78ba2ba86a86a956aea6214d31c2dad285e9a64c817a69a161d69796a7a8708cb0cb3ac1cc658558558e63062ac830eb24cc732448461cb5074b3a524ab0649d2ae82f45590e669a68eb3e32e4bd63)
(br 177
(pk 6 8 0x2ea07596a9783725abaac3adaa18ae86948eada23a0c9475b1615b315d30a2babb86382d5a52dc33434a6696a618908cd34d1d61d49)
(br 171
(pk 7 10 0x1a917563c051cd32f56d695b30668ae9aa69834ad9a8ebab3a0d1abada86ccc30499a60a5484669868eb4a0698699866d82f41be5ab8a61a42b6a721e76942012d4a508f36c3c437cb54856d061a62baa860e10a705fbaa49b46da89c8c90d5575a953587)
(pk 7 9 0x5a9a506196ae2b0e0c29a68e834db30ee9ea4758505ab4ab6b0ea483357729228ece8988cf94933a69af60c93ac30cd28cf8bbb46c2a92c3aba1ea30c5357b1a623e33a16a26a69a3e7085e86f8d34849a82f4d3534f561d39))))
(br 186
(br 212
(pk 7 11 0x3726751b2c606f996858768df0df2d51d4fc53423aa6aba23e50c5cc5dc3d51d3254d46c1ea6941ea6a992a6ac633a0f542c0df755b12ba8e98e1be14d2ba8eae6d1a7ecb8dc9431d355c0a750cd35dc4fc2ae4fccd1ea27e5a9a63be063b2ed98668bb27c2ac6996aeaa862f84d48d826a12aea976ab91b2d54330d8703068fada8d83d4df074a3ed28b988e9ea64a9a07894ae886f9ea0f53251d4fd85)
(pk 6 9 0x14d04bd73535633342f41e4d505397a78858d2f2ee649ea1854fc1ea5ccc909134a2f41ea5b992c2a9a8e8754c791b50c19ad285e8c28c2ac6574d53c54d1a50bd0bd0df754b39aa7888586997a0873c4d52d53f4c5b1))
(br 182
(br 212
(pk 7 12 0x9f81a350dc955c0ed3acb5b062161bec1a869fb4a2722e6c781e96956b4fd830e794e6d41de9fb06a1b3e1a54bcc799706956b53583286b18ae84fdc575403d2dcc06d293e7593960c4e44e52f0dd0d31d61ba61a921d6a6a428f834d1f1863669dace016af4bc26697a16a17a2d42f43c4a5745a55241866688e9c906f9d6d29921e27a830cdf2d52150d87)
(br 220
(pk 7 10 0x1dac1b1eda823aa4b6a36668d8561c0f1525b555c3d539032c2fca512f2d53f6141b60e894a6199ac385ad8311d61d631430c194a306ce9be10b63c42d835ac60c33ac1ba24741d65aa5ec3a7ea4827c768529ba1da4bcb52a462c1da9fb0627e08b295e1724bd4e5a5)
(pk 7 9 0x1871a7574ce84fd8506e986061ad6dfa86c38758d18d99a361d3f4bc04fa8690b0e0dfb0e474eb4fc29ac3ac6c1b4a18610b10b5ad3f13119d1be9fb0625e374346385e17441ba9088ea6211d4c5d12d587694242c38789a516b57531615c9)))
(br 194
(br 164
(br 177
(pk 6 10 0x34a4a8cbb0e34a8e830ed4aba21623ad983a44a8a530c8eba2d2ad606eb52ae85f87a8d29c263a161216e51d5342161a6aebd21d20d32d4957443d485a9a0e94c43ad773b43a43a4c9475b1)
(pk 7 10 0xe91d634d770529861a67a834ce885bb6264a3a34a67c0f134ac1a62618142758e96951d46d7b0b30e90ed1ba4a986074926d19d62f60db67d0b0e1029da361cb75dc2f61c2e49d28e9a61a538ec18744e296a618748c94751b57404b99297a760c73a46d8694b50aeb066dba21a53846da5e1be0875756b42d310694e13a437cae86f8748d4a9a32d6b694c94753f))
(pk 7 11 0x1da4a9aab18758cf9a54fc0cb37c74c910c910b262e9bf2d2ac6d48196648cf8489963d51b5ec0c92cd1d4fc32c2fd3104e9ba1c21d34bd1f695a911d12f3848b12f12176c0e13558325ed296eb1b620e3b4e1e2cf8355310989dab1a3ea681cd67c3845e8d574531183475734fc3b4354474c91ba9fa7618b46c1d6648dd11d354095384dd5cd4d08eae69f86e9a310b4fc0ed324e958d3b6a55d))
(pk 5 5 0xbbb161315ed4913b0b3a76d49aa31617730c59dc361d35))))))))))))
(br 185
(br 100
(br 174
(br 157
(br 159
(pk 7 10 0xb70af39c0ca9a12151d2acf71950cd06e99aca9a95c4d0b3e0519966e81bf6859521432cc53ac72470c2cd71354cd674352b8860d1d35447c65862c8538432c8eb42c281ba429d6cab6208e96e7b8db0d51b60732acf732d6b)
(br 87
(br 179
(pk 6 7 0x748ab06a9961ba354bb3dc39c7b83746a9eee486e8cb09f1aa7b956d88654d0af637e354f71812f6e1865447da15ec3a41bd850bb354f76a59d)
(pk 7 11 0x186ce8de3064f9d27586a8eb3dc3dd9f0d7993073ae207d16a74b62cfac60ab67c5c43a4ab64c13ee4867d955c432ad09560ab67d6b0d0956c98e232a2d46a8d78cab26b88c283e9aace828cab67c355c96a4f75dc2dc738498ab3dc27c668d489a9c2342bd9d21951951955dc9f195355a93dd9d0e906e8d52ecf75ad87))
(pk 7 11 0x11da736cc306e86a9b6e199a26a19ac1850b3e75b0e0758fa725870db0dd2ed670e919a1ba0731760e2ca8fa429b61421763e8b53ad9f3dc1930d51f4ab19a0bb16e429d67b9de04f874b4e618d384f99a3a4eb61c19570db158c1566a82acbb33427ceb3dd1f)))
(br 166
(br 142
(br 173
(pk 6 9 0xa119f5e423e06db8290942c290a04b9426d8e08c2af2779aa0792fc1d6c3877a3617622e4b8bb95e69c496a41e438a3c83e8310f2d69d21872eec2a425b82a8778db1cc654126215c5605ad0215a961521284c5)
(pk 7 10 0xd886c41d6e38704a1265216148504fc9f3a461415e74b8e3784fce931415e908db14907d224f73541ee2361de7ba42242d4b2a0e66285f8699de22e6d85f88b9de5785f8a138585214ab1e118560460467d7968c1673841567095e1a9484a1614851850851212847d0dabc2bc83e83e9420fa61485684d50d6bc21e11e12159548436a548dabc2bc825da915e09327e758c368c34e7385e9d28fb4230a3c22dc6a51f7158131587))
(br 112
(pk 6 11 0x3eaf26040e92bcdd0795e4c08aa0bf6d428459c2dc5587d334285c93742841f4b39ad167724dd6a41da5f85f8dd59c32c7d6d5950bb8df9bab382e9c9284167142519961d61a531c792fced61485)
(br 117
(pk 7 11 0x3dcdb33626abb85fc61d2139ccd89a84848561577154194cd0c507b9ab33ebb91f09fb82cd90a11f39c30e73b061857255368418730d7f13f2b6cd847c57a4234e30e908aa738628c3a423dc72461c4d5c93a461d211541f4cd5dda96542a6509790c71d467c714dd30a428614991750db7147d3146b417ee48d37041f5a94d581)
(pk 6 8 0x17b1951da32d771751172fda7061829db53551709f0bf07d6a5b50559ee6e83bc1de42b523e8215b55e4d55dccd))))
(br 159
(pk 7 12 0xc709f1bd9536c6741567bb1619f214db00b7214ab6c58b38412e62c8518b0cb1cc579ce8e8ca82fc50b2a6382842a40e67696d1c24288e5f9ce0fa0e769462d750c56756d0f726610a3347d654b73ad830a708f86e8428e63e98e2cc6d93e0d304fb2a6eb167083a4af0cb27c1eeb396e0d30cb27d9f68c2ad1f4756b)
(br 164
(pk 7 10 0xd08684a16143b461d5b67c714bab0218634abfada30a0c1afe63ada0bfa3655c1f5872bc2dad2b3e18613ecf88dafed1a3ab581c4ad1d21f53dc38b5e0ab3dc748c09a961caf0cd23a1e2bc96d0bf0d3055932578774741664282cc9f2241f47691a66b6a6a8618e103a4b773db1074b0eb5816e6a5dd6bd7f61577)
(pk 6 10 0x13e6d80b51543eb5274aee17565417e77b02a98654db02eecfb82509d217ec082ce5797e0d35ac34d9b36c66c77475aee0c20892bcdd654e96a417ebb82fd8b0d3285990bf6055338535)))))
(br 182
(br 171
(br 144
(pk 6 10 0x2925aaee738d18a736c2d42d5950ea1ce1ce5a832d952742bc5d8db27dbf05a8a5073b9215ed2b2a1cebba860c532d4d6a4c309993e27e42c6d93304193e6194a2d4cd)
(br 186
(pk 7 12 0xa4866db90ed0ef0ceb36b7986c08ca816f366cab32588a68c0b9adcb162a6a18beea8ea83ada30fab325889233232a6e5476745bc1b36659573d436a41b64f8ca9b903bd6b664b151c28ecc851d992c58b1951952c412e0b127c813bd5350ccd)
(pk 7 10 0x538c396b0eb7b49f3342d66db2627e186a1828ed49866588b84f89d16b4fc7d13f1a67a85486981f4a54fd99654e102ccb554c196bb9533ac0a516ab596612654ceb27c29c32662d3f5acdb3ddc905786fc355c9184db5aca48cc8858698cab323999a3dd430bf04b8b132dc111747c6058b5359f)))
(br 177
(pk 7 11 0x36d8f0ed4bc3140db314a368d3b09fae235ac7a9232a39e3ce342638f68664cd75d874bc4cd3f5c41c251861cdb34c162498eb2bc4bc4bd8715e1da15e97b4273b1ea18c783b58f7044bcba839c39ceb2a5a5097b0a654ba8ba8549174bda52dc35445cc30a92429799ad0863da51951950709ce18a6d52f63da578412f294cd1331865da42d485fda706857f6b517068d7f6852f6054d)
(br 159
(br 166
(pk 7 10 0x25e73425ed2b821b31bf7b5951331d625ed986a8628c70e747dbf67dc90eb19550d75066a421aa23ad9ad62866e53312f08f9ce7584299a76b4ad08a186d0a19de4746147543b4c3b0ae490adb8908539ea063b0e97aea668978c38c3a3a4bca50ed0f20e16145ac33497902e0b9223a1d639d334848501f51d32cc5695a9)
(pk 7 10 0x66436c36d21065a76c1b4a1756a461c7719912f24214a30631cd5335a57054316b051b4a9d8b583b4cb68da10a31d6cc8b58b585ad216947306dad69d8eb7045ec34c36c36d1d32d6b0a3152146668548e73aced6744ec1d651d7b6743856b47d5b))
(pk 7 12 0x69cd0ade5ac30eb581bf7d5872eab5a86a48a18a1b5223e1eeb5b02186bd84bcb5b0219a18a1b62cccd29c146d3986d4b0ea68665b91215dc1ee3a8694dd2ee66a8656c30c1d67697e13e258578eb1dc63c63d49075834ccb24cc5605c1061ceb0eb0bb95636a6a58730d9f27c3742cc628618e11dda902ad495ec7b8ea0d33d4708619ba6695e0eb186a38bd8ed63c2d6e1b0e77a8606b4ab63da5061dad6fc45d9f6058b53533))))
(br 166
(br 192
(br 177
(pk 6 10 0xca8ca9ce5dc654bbbe61855fc3a630e17e398c785cc307a9125fd176cdad1af1b307f69c6cdaf5fd751a31853461a736d171750e1614ed6ac242e68d58214e161c0f5175cd5fd856852f)
(br 171
(pk 7 11 0xca85fda532a0e08c39c1284c5655f3474754bf83dc3dc613d43a45adb3655c10e0b2a11b27c26417c9f3dcf5735c901a6dfb4ad188bbaa19b2eed4868da511f3d5cd5fc1eaea83667abaabcb2a1357541c37d56b26aca8b59971172d6df81b670b360cd6556b7247f1770db5ad5b0ef1773aa0c72bdbf30c754658629a6196162e9a368bb66e0b3e346754908669d55e47343346dc685cb6a5af5fc3dc13e758dc9a174c684f73bc7357f54d75)
(br 141
(pk 7 10 0x30e0cd3b41dacfc120cd3850496ebb8334ef45c23e66870b0a33e724f50156d2b7e30ae4aee0334ab6fda567c4b19f2422ee10a3d4cd704485856556b0615a73ac10a27ceb6fc1795d4224f50f73ad8704f99a2f27baee7787b87b9ea16634d7747d53)
(pk 7 11 0x5d4c394a0fa0e9265851872ea1460d2ba6a3b62e19d662986062b2a758e68c39d661aa632a17761c1f43a5773dd1d5ac382ca8ba84f9ee1a6558c297f61cf503dc9f2a4382caaee4d4e102c57f5ac1debaa2e0e91eab585fd6b85d7756d33))))
(br 186
(br 142
(pk 7 10 0xd2a42c398505d8fa242334e968c1ea2f58724231eb1835454d8b2dd856c41b91858504e8754a1185851a51f5210f71872d63e94a30e6e4588b59572ecf56a46c476cd88da2a6c283e854db31d6328f52a41eeb5a7e1a1194066b66684657f4bd55d79)
(pk 7 10 0x36c25e69cbb6a4694695cd65407697a97b6a668335530e71a730d631350e2bfa5489a9216a42a4485a93140fa548f101f5574d490b52e6b2a758d88d6850b0a0cd205a91ab6c4b109face54db90e725e2ae2f84bc9f12f185ab2fe22e266ad946cf8bc8142e4b52408295792a59508b98a2920cd45dad6cc28c28db106d99a0c530cf145d2f58cf5))
(br 188
(pk 4 7 0x2ce7a817e152334f567d5b4cc59d3f)
(pk 7 10 0x3a5a71b11ee7a8d485285096705198ad8b6e2ee5ada54752112f0e9362ca830d2147447490acebd8366d89ea3b409f59cf523a1a90dfb62e0a3ad2ad69f88f98f06d94a54861861b521a161d1d6dc25e52bda3424bc39ad0a3a0ed684e1045d2f29418f1874bca5185f96a5a50bf32a47c25e7b8618e16dcd288f8bed48c38384385a52fdad05db2a1ce2ee63db7475210738e16952f2dc0f13559512f38425e469170bd8f72cc993d5676c563))))
(br 164
(br 186
(pk 6 8 0xa395706d5575e43b4bcb361d2d1aa619b54c3babcb462a65ac54d5731c19a519570c72f225ed7ad6cf9ea0cd3b563)
(br 194
(pk 7 11 0x4ec2769fbae54c2769f8c7b26b18528528769c26045d1631eed684cceb0c0aee5ad1d484a11331a52769f86da4254c31e2eec0b5a1872dd2158c4bc384c08ba302909530ed0d68f7242bb876b1ebfac650b5e2c60b19422c69db9afc8bf8998d696a1cd284a53ad81058d3b7444fcb187690acc8a9963604e10769c2099284af16316330c5ec992951d0ee94a209d233e1b354d811a509796a7aa7e1ea99835ad89ea1af2dd7758d79)
(pk 5 8 0x48433475942306236b59d2d18ab86c4d0a7ec187053f0302dfb3eeeb46b5af21775e43a56b18155d35)))
(pk 6 12 0x7aa8e0f20c36a409f0c393ed5b6ad4b9208f96a27dc9654e905f9ce0e927c27cbf5dd9f0c095e13ecf8699b67a81daeab0235617e17e1af25c1de3e9e2e8a8e39a33ae481f5cd3c59b655a95d557)))))
(br 105
(br 87
(br 81
(pk 7 11 0x508d215d59c6f4cc2ba4a96a708162998a28142a6a663495613956c28458a66c79c25b82d55b15b05e5454cd673854714514557418ead8d5a3e9c8a18908b19c918507531521575396845140952854d5745e45355d2ce9ca6a0c09955357b16f16704ab2ea68baaf2bda8a19a14533462d6f59d3351cc303c98a26aae81a44b1472c458c5dd3930cf1029ad0986b1858d4d474e91470c2b1ea495d38517)
(br 70
(br 174
(pk 7 11 0x8f92a1d28bb2a5c412a3756706e9420dd6155b4840ee24c953a5770748a6a3e85821490b2a242c28d899f30aa4aeed0842d4d10b06ea8a61b3e1ce2f21aa73a8ab382d5313a5350988e12244c4384a1098a9a032ca11cd7742ccd0e114d216669d2cf867c6e9851d3079375a9342a6ace044b52525774856b)
(br 184
(pk 6 8 0x326ca9a555c1ea42a920cfb4a16a74a92c282d41e2cfb32aba6a366156362b1865aaecf8738374cd1e2618cb59d45)
(pk 7 10 0x619c21860b14d4a1050b1eb1b3e1ce0b72ec4e4e74cc2c44e458c5acbb3749530d671ad0a14843628e83858f58c23a9fad674a92142352b18284c30619c2498d8962cf8709393a4142654dd11f355210e70a2a8e09a9625081ccf50a1374952ecc322eb3a9a32a2c63529cb0a4d44d4a6b5a29a5143bc2d4e911716a17a7097e4985a9454d59f13513f272a694559c3d416e7ab0a0f55dd3948579)))
(br 59
(br 97
(br 163
(pk 6 8 0x2f2b79c21673845d5795ec19ad78bda9a1955143857959d3305157975c5243c4910ca8e63ac9517b1e21316dd7975d7555c5dc2eaabb5e0c2b026557b53521)
(pk 7 11 0x38453455d350a689755c6f163163534b796e748a484e51f1390508f12c57b6cd4d04a8748d9ace6ea9a5b858a6a8b818ac3ada070a9ab1870a8a28a24259d4d4e58509c847d395749515d16d2ba70874a7240b421d216a374990ad244514a6863a724a96e14d5146a55703759553469475ca155ce90a1145535674d5770df9d215715d6fd310cfa926e96a15775cb38575d713359dbf0730a2861d4d5746b5dd9f3856b))
(br 133
(pk 6 8 0xa722e22e9a85a9c203c99a2855d0a293555c12a50a9a58847cbb86f26aae9560ad095224990c7af62d5491950cd61d4d2dce9)
(pk 7 11 0x5e59f514a397b2645a9aa167254254748cd0cd0a11674e4254cd5dc69042867ca1534952c53308e834a22aeeae92a5a9c21d219559c9096a4cc3a46a8254ab0ab0951d2ae8de12a5a9c2bb8748998b115d15d4cdd70ae8de2ba5aace70ad65b8534b10690a11e26a8961ba272255772ac254b71670c62da2ce2ce31aee348ae850895334d51351575b4b138417a66855d4d2c416b5259f3842c418aa6af602855d61549384e947517)))
(br 37
(br 202
(br 90
(pk 6 8 0xb8819a6aad6ae87a87aaea26a0e74c575255470991390c31629a98e1314d41ce28eb7962ba89a8709261391cc99574950e11750cd3845b4ba9ea6181ccba89aaba4a84e56d2c4e720557)
(br 110
(pk 6 9 0x117384484d50348933a4c305ad450ae9635dcc3030d63535171cc0496fcc30c345d7b061861acec085ace6b02a681d26759f5ad5d38495)
(br 120
(pk 6 10 0x24c24d4d0498c290a13961495514b142c02c8ea28e4098a908535452c4e705145155d254ab12128a142254b142c990a39aa8b8204a2b3e1bf534515350359026c5475ec15d55dd705dc8155d214e4c3)
(pk 7 11 0x4887097e1c24a9aa18618640839a9a64c4842fc4a9223a98a12a224cd0162429c215d384b715d39c9504a9c20d54841c24a89090258cb139ca70254e942c51cbd9aa4c85f8e90d53344d44d55d3851715d1475bc2ee35ac60dfa9a8b8a696e0ad3a5350514ab8e6df84095aa3af61d219a408c08c0a9a14d31c53535574953842042de3585dc6b1c4950b74853930ca1))))
(br 213
(pk 7 11 0x3265d55711759c2f6a2839aae2c65241cecfaae85855cb3a860ab986cfa928bae226a0ec5746fd870d4b4213212161c6f75c5744c8c367d5742c2540e6619d20e9475bf0cd0c53a474c9326acfa2ea682729a9d20cfaf2d9ac613339c26a135614814e4c359c58cc9a922c6067d17615636cc2bab3a6aa68a28cfada2421795159f24c33eae8618bd34a9cb420b5081186ae9d29aaaebb8336a2ace0bd9864757545c09562dbf4cd47)
(br 179
(pk 6 10 0x3021eaaba6a031e9c9ce40a661062720c54e5b90d8b5a78971204c35141475ecb198645c5dc1e263a8abca9a1311bf2de9ab3630a4d43262f2cfa6aa2aee0d54fc3541326a9561020dd1ac9930dbf5ad5d)
(br 144
(pk 5 7 0x5ad490998c0ad6c2a9a31e18a272bb8a6b1e9987a94d0b732d6b5b46842244e5a15dc1855dd4d5ad5d)
(br 116
(pk 7 9 0xa28dfaaeb895d05dd5d6142baa285754566d8153430a126a6899a8ab189f8cba9a6845bd35575ad09ab6609330c30cc75144d46c4c98abaf6a2ae214d58d8514509331447473a7e126142738c597930d5709a90216a4c85591216e49aeeaebae0509ce10624cc33bc45c2c44c89330cc718f0f15342ae8b97b5c418a788558c3334186a29352855d2059f)
(pk 7 10 0xa6a162ba618b718f13f13f2ee4993557457463d63534bf09917a16a7086a8285493851704c8933bc5241e234a9a5e986073b1ea28385450cb3155716d1793c46cc9a8314618ab6fd6b6054d2c42f4354619de1860a130cf10a1384813359f))))))
(br 90
(pk 5 8 0x254216102738ae8ae9d25d4c34d55703a4c355d430186aba6258855d355c44d41a955d315d43356d20547)
(br 110
(pk 6 10 0xb70709d25587098616b02fa6a5acc30b1a9a8b8e622e16f14d1d54730d7b1b116b0d799f2ad77186c0817730d856054d0534b71a529a9aaee2ce17730d9f5ad5d38495)
(br 120
(pk 5 7 0x58851cb11027384a89aa1628a0c6409ce4c857462a9a4e51709a94720c1d4c70c51320f5334ad204c3)
(pk 7 12 0x488a397e1c24a9aa06f1864882dadcaf630c813142544499a04e4e12dc214e725416e16e4d4ad04aa8a429d22f66a9321c208148413525440aae589ce5387781d2488588b76054d4744d427240aba70a2e0709470ae9aa1c92a3586a92e018167c53385350d29815ec70a8e4a8e60e94d42b5471354e43a433429a349d24a9c2418535210c514d15a74af615a334e101254d254575214e48130ca1))))))))
(br 95
(br 97
(br 94
(pk 7 11 0x9a9471062724985d53513314d2ea90a8e75858cae89728412e50a726d84a815d615672d49115d06155c16ac3b5a29a55c0ea5a815c912855d67c9315309ca6a142a685353557567030a6a15d15d234a15359f22c061614951ad12a5a84d49115ca338451c61c17767c4c587524a692651c471311461576fc5b56f51d7b1354e4f1)
(br 73
(br 119
(pk 6 10 0x17951c604aeaeeab851cc50b585acc50488a68f2509aaae874d6b0bb8b16ad533c587515a71572420bcb0ea99773a539)
(br 109
(pk 6 7 0x9c86b54d69c406d3aa62722a60574e5a91bd5709a94258c2bae4aaed782ba55d9551457469c375d50710e650b2aa6826a70a9234e3854d1859f)
(pk 7 10 0x2ba13567c4d4dd1633a4731353845244e55d13918aa69450e798757429a14d55c7360408b82caee388e650abacf9c24a858d0b054d8769daf0a68b5a8ad3b3e26629ab18a99571572c68fa421572d422ea682c4c523ea2b4ecf9ba14d45c73c54d874e415d61d312d45348f8a68aea622d6356a9a8ac3b4e748ae84e44e46561c5355772414d54d876b429a2d6a2b4e45d9f3848b)))
(br 80
(pk 7 11 0x9a86a8b20d503a9b6ca9220733540d228e708a39aa39b2a4a851c4e4633bc7091a5389a828a33a8e7789a8668e118c9528c28e4a80f2a2962145315391350c52c47336c970c50960cfa8a5884e1393c4708a98bd8e167c30e2754575c3f15745d3517b17b514384385674cc0730b111cef5d55751c8b)
(br 143
(pk 6 10 0x70a8e07351c6689a93918119a09d162b3a8a18820d451351cc5dd391a4dd0b707360429c5ba9a7092a1392b45b84e4ad1312d4272a29ba2a670a6a28a1ba3855751c8b)
(pk 7 11 0x5bd451453341e26aa62022c6511a5199a0915d41226da8a569d216f51d7b0a296b2446e833eb5aba469c21222540cd3a46ea8e26a9c846895384ad0db0b3b026e88b8b7a8e32a6d9624b84e44d4a3b026e867c2544e499604dd2748b06da6213213a9a82648312dc103147325478b2a1aa67c8d29d57)))))
(br 112
(br 139
(pk 6 7 0x13515328eb6835467d774d42d55357458c604284d6aeed7863da704d4935dd570a110b7245e46115d2356b67d49)
(br 109
(pk 5 7 0x8595a1421ba3082c6428d612225404917c6b214a1654a7)
(br 133
(pk 7 9 0x163534d50a71854e45245bc9ca8a37b1e1775340c712c53a9acf862d6708d0c712c18f2844b22d9f5145dc316bba9a06f35433467d5d235454cd6b0998a684591ab195d6b45745756b029c854cc0c2458458952855d53410a638d388522d4567c93)
(pk 7 13 0x8515706f4fc733dc5b49c8bbaba63c574d68174a131d790a3aae2f261cd68c79eec5916a988f8a106f0ae8c28b24283086b42a6c5ada2c90a49847d6d1536b4910c08fe5096a5e89c89fad66b45a85a8bb9531958111d2a618b5ac163085535955dca716b1bcd5574950515b359c1a56153f059d954fc2ce9f896c5ad61ba30e0a22b5793342f20f773d8762d391cf5755322cb7))))
(br 117
(pk 6 10 0x22c4fcb556c19ae794712c0cd514ae9160bd3dc990bd2ba5aaa60b32540c51fca109c8bd0a68fe508965883755d02847f12c29a6e8a11ada71c94e5532641391fca111d03f89658b2a2ba2c4dd29cdb)
(br 102
(pk 6 9 0xa48a10bb896788a6a160ba0d522ca104b87f28417425c54ca315c09528c910d52ea5089678a2e5e8122bc93f08562c8b0a71164a8a68308a2a3e4a8a696d0b504aa9ab19672251737416a8b85155310b58d1f3a4b7)
(pk 7 9 0x142372458a3854c952dcf704991626a2da2eed5a9a54cbd02c56322ce942c2b44c8ab86ab2a539b609654c2544596e1322a66a82f26aa928b9de0751165b9d214945c0a75d4285a73545d36c22e27e4596e14d28e8b9b614e54c51d17045aa61474fcb73dc29a51d1736cd51cd1d)))))
(br 119
(br 97
(br 156
(pk 6 8 0x2ba18526abb8a9977515791770c3aeea6850aba1955bc284b78a6a8aae96d36dc9055cc536c55c3143343c4c5575a15dd21)
(br 189
(pk 5 8 0x1211d214555c55d4d2042ea62828c670c0b5a5e5cf1a51a56052156c336e78484a71ff335d755d47)
(br 211
(pk 7 12 0x15d0b10cd285455e416b61d4d14d5742c456cdb14d0b156d6b2de0e6926b5aeea2b3e149574605470508574d55dd490d09463025759553587484604126cf8a3adea2867c9306f36d5d1cc51cba85ad4d17729aadb0e16b535330d59e20930b11425d8ee6d849832af79ff5d456c2666682846914d2c4bb1dd9f61d6b16f51d4505e84986f314a3074a920a2aee499e25685dd4d28a0935dd6b14d36ca157447)
(pk 5 8 0x30abb819acfaeea2ab609ab3ebbaba26a0514e924d77033266a8aeba8ebc85dccd45d57))))
(br 117
(pk 5 8 0x5093215d09c942a9860468c69284bd0a6812d8525ca12c49915d15d15d69d1d012d57284b129cdb)
(pk 7 11 0xa48ae956b585e8a9b7215a28e628314a75141b6a2aba25b1616214945cbd17c1eeab890a921eea286a945575770509aa28e0ab574534aea42738db31473029a5749528cbd05b58f1752045f2c42b4588a302c84e5572c44b29cdb3341333dc538a28509ee196909566a809cb2a5398a909ce02589a92e5097a0ad272b68214a1534c5055cc512ca736cf5)))
(br 143
(br 97
(br 156
(pk 6 8 0xc3a9a17742c5dcca850902a6aba2c61874d57905baeeaebae1575b42aed0aba06eb0a4a842d636854d484514bb8bc8d9845da158d8553567)
(pk 7 12 0x589772860dd42c67cb386c5671576fd0b5c415b675352aebba8a2ae0a74d59f1950a767c2ce3a56345db318115d3029aaeea68aba8e0ca9d62dac08d0b0ea68146628628a13a45b8c38eb6854d57418532acf8e62ba5d40bb39d5b67c9316e51d4569c1d2ab84c5574d44d54315751cb501bc605776cd4d026acfb02a6829d4d5b557179050b662ee9a8a984d44d5792846549560567056a62748e616f2dccd514e1))
(br 139
(pk 6 9 0x5340c292ac08c5534e916327214ea3812a5baba14714d204b10b52dd6d3742baa68255632dce93344d42ae4985a89115729ccd5b4e1)
(br 174
(pk 6 8 0x534d50f714514d3dd1d2dc33429a74a3aa98a98a9b4e1a73a51d1213ace703c53529ab385a85a9562a62d4b73a40ad15662875d452dce94742ac12aa6854cb53a4b73350b)
(br 90
(pk 6 9 0x4849a8ab9a51536149aae20e632aab875a6aba87a93f2a651c55cbb8adb1ec381752c53f272ad885aae2ae5bd536556d)
(br 83
(pk 6 9 0x21612163ce761c3627b8c7a9a32653412ac7aea17b1b34e4c51ea909ce07896264d9f2ea33e070b0aeb8ebb42c3a9a85ac61620f55349a8789620b1534e142d57)
(pk 7 10 0xb70b726a3c4b11632cc3165e85eaa62a6558ab89aa8a58d0b0bd08513910a709627394207aa6aa281ea38567514e70a295754d8b2c65682ce788a68bd971096a29ea8585153114d2427a8535213ace703ac2f4f5134b31451353d4ad0eb0bd3d4a1056d9f514909390b70ab9ea515533ddcd1390c7b3e0b33d567514f15e499))))))
(br 159
(br 115
(pk 7 11 0xab8b573c1627585e8e10f51c2c58ae9d6a6b3619529c485331393a60951714844e4db058ba612662b3eca94e1d21714847a9e299ac61d209317c75962adb1e2f20db21459ce17042d459c850e12c595090aae175654b396a5e4730c516a2144845e855ca72c4f13ad47)
(br 109
(pk 7 10 0x19b0b10bd05992e6a9ea0c72f4272bc8dd2c4eb2646143851d08935410a3345349c89c885384a15e40cd214f729aae8961635e433415c37a3aae94629a2242ba359ee0932c4a19c21ee05b90a489c21123dcd51570be58c10ac29c216f51ceb2c44e43dd970e49c21c2cf89615751ceb66ca1654a7)
(pk 7 11 0x28473474669aa16275c0b1615bf0ae8deeb98b3dc57437ace1161cc2c4c70bd1a5045102e0ada06a98ed0abadf8748b68254cd534a763d9f3840d6db96716713129ccd14934a34a59d951cc08b3556707aaea0f7355676558b2dc55c2c43dc70aae1c22f60a12c57533416a3face558ba86eb4a1aab396e258614e907f14d050ad659c8b2c48e9c203c59529c950b1053b2a1eeb5b66459aa39855ce105e49356cb73ad47)))
(br 183
(br 47
(pk 7 11 0x45c1ba618f542c1312dcb50989352d4eb1670a299559d3506a8bab722727a94214232a7a9466d80e2509b60a159d3925c2ea5082ce70942bc859d393d4b730d530f1b3e45c2f236dad1535d4515672dc28630a13928595514db29d8f)
(br 63
(pk 6 10 0x56c8b8ae8f542c22eab82f4db0aba2e70b3e2ba75b361c21426d87a8e12d426413928415d374514a169dad264db3ad531450384a736d570a70e11b6ab8e63ad47)
(pk 7 10 0x54c2ea5ab2a1c2ae850d6d0dcb62b383d5b95d5630749751452cd53055c7566c1ba588628b129d8f0ab98a374aeaa66d9d627216edf855cc08748f5514750ca9795156766c4e41467a86e9064e8a28f509c86e9467aace4a859d3925c5e42d4f52dd531791575d45d41b9614955156751cc3)))
(pk 0 0 0x0)))))))
(br 110
(br 174
(br 112
(br 80
(br 102
(pk 5 6 0x29a09f30c9508b1961995150b1a51a96554d5ac4fc27eca92a19b4fc27cc3514db)
(br 99
(pk 7 10 0xe953446c4d4a69d21263dc7f14d3521d2534685391c49f15b09aa72d28ad861ad64d54d2bd7713510a5240beb5827cbbb922d8a98b58de2ce618e242d9951442c2bcd0aeeb18514a6b2a0c35148594d67c1cc4d4ab1832d615629a748964f8534e91452c65349530caf19d14d3a47140db675d1514a6b9238a4d5ad5fd81)
(pk 7 10 0x2d42acf70af0af0af4eca994610a28a8d8a336ccb007311674afe3783a475b0e1d64a93e5a8388c184cd837040f2a69d2306b78de5186742fe56c6b534302a68b5b0a3892a2c601bc8b704d4a9a35ace0da1990d492a9ca6a3896306f06a5351cc95534e92bcc3)))
(br 116
(pk 7 11 0x10b0362d092a5798616e10a4989f0388498712fc58c3895e45822da52de13516ed28b19265792a12a15e3c90b055d994d47127cc31352c62d6067cc36a5574d5a531cb504a93e10a32a0c2a698e13e03192ad295e61ad60a313e1e4b50bbb2a2d62eed4949534952dccd)
(br 179
(pk 7 10 0x18e15e618ad1a90c35acb50bf1a14ed63038a3cee0b32cfad64ed0b0df85f8b183e4299a0a90b59164a96e2d619a27e558b59165b90ada8b5830827e558fa4299ad482bcd51c516b6d42fc38a6d49530d9f62da11a116b05acc32bc6b6c405b97ed892a17e16e32c8b214a96154d)
(br 62
(pk 7 10 0x36ccd05192a1265a9865bc16e00d2d495642b2a6d99a9f84d41b69a996548694953359d09fa7618e0b67596e13e04f9265b81cd772acc73dc4d432a4296e26a659b60db2ac5b82acdb1ad2dc7f17727612a22830c955349f335af)
(pk 7 10 0x7b828c5343895e4a98626612a57842875912186116ce92a5b99a16a12a306a68ce8b1b32eb96e1330952bcc35ac0717058116b16ecca6a5f82a4c705498ebf8bf022d6b514af0669ee19a57a7617767c1aab597716b67d450669ee306146bb95e9db4a022d8767cc742c12a7b833e4993e071254af30c36c9f836c5ba7e42816e4a9865799a08b2d412c33e45a6a5784fc54cf703f22cb70539526d90a1161165784fc7907922cb524cbf62c6b)))))
(br 97
(br 177
(pk 6 10 0xcba3ed882fdaf0af28a8f8a2afe30a9caee34e05ab2a8fa76b88b78bf36c17ed782f64ab5e01bcaf2559547cd3a76185484cf86143349547d3b4e40a369d9f061d3945d1f535a1)
(br 87
(pk 7 11 0x9c92a3a53b28a33426ace84e47d2544e4bf09a9954eca29d24c8668a28a2afe4a83a91a09cab63e8a286b2fc2d6a2849a76749322289d84ec9f1b5062b3ed485b5837153924c16709f67c830cb9a53a5875156b15706fda94e53b08b03c4755c9694993a45ad67515351c430a18a30a46b42bb8615772ae2dab5a929083524ab2a0bf96ec1847d836844e427d834d4eb09ca6a302bb84f96718161d6b5154d)
(br 195
(br 79
(pk 7 11 0x19f6554542ca98b58a988599aa2916356292b6854ca11952ee3b6b5b3e19a0d4942cbad6b3a8a638468a690b204314690a29020a2a164099a50842c77066a16508284db29a744142cfa164b8aa03ea6a334a11451490d219a509564086691a08d67c08d67d0b25c556a418a348b70a1276749165d848416a2859722d530c084ab423899d4eceb)
(pk 6 7 0x272181534a29d228a5256f0534a329c2d69d96a1833424983a5a128a9aa728f845c2d65a916ab854c8b3acbf))
(pk 7 11 0x9f2dc3069c9495b427c5fc42c5bc4fb36ab92e26a534a306f2f603593ecdb5263a8a2a62ae3a434ea69672dc0ad06b2855727c54d1f095336b3a6aa28909533ac8b075afe5bc514d69163062289a85dda92da9c822c932ae13528427d6b135694e90cb93eb3a8a388a482fd9f0ebad6116cd99517717127d1f55d4542d99))))
(br 117
(br 109
(pk 7 11 0x654a2aa604ab2a34834942548bf0a32c627e3983aa7262865413eca8d2548498813144fc154514810831a5c30ca8c71a4724534484e715448469205a9284a701eecaa8a3484fcb727c1ee349520fe09d9ee5093e5d82849f07f27e29a1a45093e215950a69020b74fdd7514cd0a309f9023998a3e827da50b76bc7482149f0a6aa65b9421d25f854d1b27e19b4fd3931499)
(pk 5 7 0x2bc7d29a16a6286288fb061529a8264b53065b97e195284204c505359523e314a968521))
(pk 7 11 0x1670f72dc0bb32d670559320b72aca13dd6b0e9054a6a5f82fd392ece702ed6b02ada9284b73dc3a42dcbb39d3b0c70629960bf5dc2deb3ac62c6116a298e8596e13f27c58dad1c918742d4508d850b522de27c7d5149fb2a29a21619527d3b09d93e6289f8558a9045352ca850a9a4fa8a3e90227613b1f41f48965429c25c4f84fc9f2ac813147536ccd))))
(br 182
(br 143
(br 97
(pk 7 10 0x30227d8753430ac386154d67d451833665bc614e2b0e0176d4b66c2b0ea6a7208b9264584084ba16534b10a50a512e664813341876d4d090232a199205b32d430eb5a9a3669ca42ab89d89dae21875c42740bb0a531d854bd39535b308b68563)
(pk 7 13 0xb51530a92a65597e1572ecd50978b19ea16e2ac28a4848b0a690255b3e14d295633350b12f028a97912539ea6a8a98c093f5ac14a58ccd16324d0b12f2d609ca5ecf89fad6a68a2aa6559c2638a38a396a758484bb0bf38422cb184e54d484484bb04e8961ccbf3ace7))
(br 161
(br 169
(pk 4 5 0x25e0c718618e30ccd6656f)
(br 166
(pk 6 8 0x31ee4a661869080db335954bd630d5b5a2368bb021bf30cd58d51c51a11c5604833d425e2bcc31871d5604f51aae685ecc08893d42c64c8b196b295a570549)
(pk 7 11 0xcd15ecf830e9793f694617041a70664a5335d761c9fae218736c73b1e0a96841b62f661a5e1ab04299adabdab8a420429b624273b1e07d33464c19ad3b4263d6f04298f7b4c9b6a97b32caac606d99a19f2bcc313f185c106193f5c5ab01b67b952e49211a11ab51d99061a424fd7165557)))
(br 98
(br 224
(br 97
(pk 7 10 0x4e4b194627255c9736c4840811e49732d6f0ab9b61332ae4099a090926998204cd0db24d5767c9f1210d2052916668528ada9a908f214714d1e57b12629a4842f6a6b3e459625784584e84ccb70f2459ce0a396a4595e14561c2d445aae3062c6d6afe1462ae534751451390692754d22d9f24cbf045c975ecc389c94513915e2ed4d58d2f)
(pk 7 9 0x12f1b617e4bc1962647336d6b0b18b59394fcdb4ec39c17eb58e70d52d697a8a57819f534af32c14ab180e64fad6a28cb42c1cc4fcab96329c58c55d3945cdb3344fc22c49830245926a6b3e19f22cbf063d330fea6a4228a29a5393936ceb))
(br 197
(pk 6 9 0x2ee68455cb51570358c1b3e6195e22e2c639eab9865f8961a75341852dd4d04fa9a57986518485570979bf4854d65455d53)
(br 206
(br 169
(pk 3 4 0x2365bcab945)
(br 171
(pk 3 4 0x5c485b3e1b630d21)
(br 257
(pk 7 11 0x51439ca2861a8ebd8664994e465415e6194632a0af30ca3195057986518b2658fa2765141d69f88ba8ebd8fa9334e46b16f28a0c31bc4bccf95ebd8528cc921204302d6839d3f694a28d684846953f74571145664591f44fd9532c4cc484c34e477)
(pk 7 10 0x32a199242619462de12f4fc4bd475ec66499a72358b79451450e74fd7b040b3233e48460460571714a28fa654cb0c7b329c8ee28a1d667d7b0cc9329c8ca82bcc328c2bc7153914c7d16f28a0c33ac63d9f5ec4cd391ddeb))))
(pk 7 11 0x21636ccb0b1851a7e6da761ce2d639c28cb5a5ea295e022cb12bccb1210ccad6a28cb42c1cc18c5194e2c68b9b66689f85799567c0996b48b2fc18f4cc3f9875352105194e4e4db3ac2429986d8668cd9b64baae2ae2424e85ad2122c5dc6655704594aa2822d8503c8ee90a9acf95e14d61c1ce2d52155c09d116ab9ce14722caf6fc272ab8909851216554d67cbf0972721c966490aaeb782725357b2bc2ed870bb146655634bcc3))))
(br 197
(br 62
(pk 6 8 0x1c206db322c96e1b55c42d6a2aae2d6099b1e5b9d6a697604f96e758385990a314d09f54d6b514db3341c155c9f0c39761a1535634bc121534a32bcc3)
(pk 7 11 0xb52dc3ac25cdb33455c4cd4d2ec63c6140a530d8570433ee0b02a6836ccf8b78c2e089fb2aab94e31e1337046ac45dc161461ca3b02a685ad99052986668bb8bb9474cc51d95755571452aea997e1a76d41b630c36c6197e19f6d451dc5185c11776ac1ce9fb2aab84bd850b70c345dc119512f695a10615476fc37ee08e2b56cfb02a68a295754c6b))
(pk 7 12 0xb5a5ecc867d7b5c44fc9cb822766a84fca3b56186518b889f9476ac30ca380cf513f0dfb02cfa8a0f56a5950cc9864e451c132759b67b806d9eee0ad6a2830ca54e59f0c30db6552155c45c2fe7b9812aeb5aa618636c4fd2f05489f94ae0b2a2764fcd509fad627e0e72bd8f67d450a3b2a66431c2ecd50eb36c5dd993dc392b5971216cf92155c55cc0819a4bd6b6654554c7d)))))
(br 194
(br 162
(br 97
(br 179
(pk 7 10 0x78a5e25ecc8cf8a3b4ec0851c34ebd8d8b564eb2ab78d58ee82bdab4e57719516f69d471c15ad3305c4a68b894d6adb36c4362f697b2de0bda5e529e2caac62d60c72a69a85786fded7056b3c442cb58d8842c95654972ec6557b063b027086385db5616f31d534e587)
(pk 7 9 0x1956757f2de1392f61396ad4d6a458c272c38caac6d4bae7484e46d85dd3513547cf519b6a55b0b889caeeeb88f82725da3e2fb66b1b3e2d613e4e451d6f54c32a352788d5a72eb8352356d8a9a9c82854d0c3a9ad498e19574c362cf8a6a728f8c385fd7b655a92edb358d2f))
(br 153
(pk 6 9 0x1470cc8be3d45793eb382cecc8972940bf8f2b5b4a579ee1772c609f2c4f559d0b18f0bb063cbb4d4af67c2c463cbb0bd85ed9564d47046a72c784e5352ecaf59ce7)
(br 181
(pk 7 10 0xc70c725e0b70a131c851767b9aa12f142539b60c759c10a2ed993dc126c3a161764ec1ee3583dcbb2846111b18e2364fc73054c7331cf7264db2940bb32d670cb16e1c12fecc80b75fdc3725a52145d9ee57862d3f25e18e2846d9ee0a113f15e2163998eb38a9831ce92acf722ce1)
(pk 7 11 0x63849a160ee12e5f8c705098e46da70a998e9c8284c73dcdb2941ee31cd52bc13e3dcdb3ac31e5dc126858db0858e747c294c56d59f0d29ee18e1eeb8bae17635274d4d6cc74c2ed1f0af3158f4bc078962e0852a3e199294664385b147c4167c39c1b36a50b0509ee6d94a18f64ce14bd9558ca7))))
(br 166
(br 122
(pk 7 11 0x16ed88cfb0219f7546c4c096e362ec87630222e27297ac60c0ad65d84bd6319f0af4bd3930c951ac1632c5b106a8619760db67c176b1b2af5830cbb0edb12544fc16e4bd6327ed882bc31697b0e61a7235ace0b598e9f85d8c30a93844bcf7302b185d8b198704aac64c9869ca3e0e717b30d3327e11b36d810db18e0c233ee48348358e09323823094a3c8469c9302031d636852f7340c25186a4492bc99254c34e4a1)
(br 112
(pk 6 10 0x13f0c584bd0b47c6059558ca701164ab622eec08e618122c50867cb3b0e4e88f857967075b568fb620275a158cbb95e23e284c761c954e4c3)
(pk 7 11 0x33e4e432c5fcb3852b3e8b8d88d89e26944847886c4f16557b0af06961c14a1464a932d4a7297b4225e25e0184a16a52f23e52a7235661c167294f1167063bda18ad8b529ca5e30219f6543b8cfaf6398cf83564a8a56a52f4e5172bc0774e5770185a94e44e5b11b11b15ed954bcbb6cc2fc30ec794e062926cf86558f58d3313f0f758c30ec794e6d817728ed59876045dd331771a90e1b3ec0b569cab61396cd6330ceb)))
(pk 7 10 0x2c627658df90c99d6c08b189fb36604e113b0b595e2a6b7b020d2a7eb59c22f864ceb27613b7b56b061ded63d636a44fc196d2a7654c63c61c31e99b8ebfac6d78b1858dcd7e45fc1325fcc33ad810bf27e326b19c21d609d724e1099294413a549)))
(br 184
(br 162
(br 97
(br 177
(pk 6 8 0xd88d2b4eca8e69782ec78b2a19532c5dc65b6269d9f6cc6c46c45f8294790db74c6c4bb4bccd05f8c38c3b6a1062f6348578930c5954bca53c5d7)
(pk 7 12 0x18e19f6949f09783352f27d8754c17f6640ca92e5ac9f6642bc6aca504b94a6559969432a4fa1674b9216b30e216e993e32a2d6458b595e65b3eab86559919906327cbb0cb0a39b5254294e927d8104f8cfa66ca836c9f0bf4cdab0c091619a6acc726611a2acbb61d0b030e45962c086ac51b0ed483c45d98161db53d567))
(br 181
(pk 7 11 0x789761a572414c5f19f0cfb9225e2dda54fc1e45b9cd6647331c1625d8558734ab284c73d40d64f8588ca8c9b52b399616e2ecf72bc31c55ccd19f61d0b13f0398659529f8f7031d934fc2ed3b16da5027c8d8fa5db1e19f32606ab269f8e6638bb3d418727ea1a9213e13f27db507a85db0e4fc9f031d3f3d4a171461c8d93f6547d334db)
(pk 7 11 0x1b61b6cf90b11f08fbda19a34eeb8e19a763dd34bc31eea86db4a0db3343c51f6d59f58c1b613e85b3e19a0a52041cec782eca519a6dba69788585d9ce09304199adab4e25e7b9b6cfac61b61b642d9f0979b621621678af61aa7bac625ea983d4db06395e4f8f759c9961c42c0af63ce775c28e578b1a160bb27ce759d33)))
(pk 5 7 0xe49d2ca86d839c4fb0ecfb4a1860cf8ce4f9b60cb65419530d87605673d557))
(br 162
(br 179
(br 206
(pk 7 11 0xc383dc9a81ea6195ecfaee99821642819a4f98657b8202ae1961c30d771ea30e85b82cfad62a601c255876cab7fd876fdc15adc507089a074bf2df92a0db6fdc10459621b6116618ce5ad3516b0af17661861861a8edfbce1ce2a41861f4bb1525887087859f30c957f46ac4ed8709908b2c413ae48c381dde1274b12953542d95)
(br 218
(pk 6 9 0xc719613228e1952bca52541bf61c5792a17628e579629a9861322a62a6b59522a65ac23e4abba2e864cb595e37e54d874d4f5195063ad6116cab3213b1571869ab2a1c21956bc6559f27d6b61d0b)
(pk 7 12 0x2d609f30c37e5bd8754c67c7d43ce5fb16061896f38619b31dd9f6fd6b058867d6b664c30d8b7e2ae1862c8619d325c55cb5b923a60d19f186f382944d4c32edfd2742760c374d3508fb6616b7d59f775871b333e19f2edd3069d6b67ddd6650b655c1)))
(br 207
(pk 7 11 0x9d86189366cd98619b6ad80b14d57761c704d98e09b617730d35655571a309f085aae6d5996542363dc690e115b2c442c61b7e2363ddc927430c384af0d7b321b67b93eab8618bb8db21602bcad22ce130cbf0dfbba216406dfaae4fb0ee0832c9319d07327cab0ce9764ec3dc4f8e66d8cc8d389f61cc35fd6b)
(pk 6 8 0xbb8459c21c16557b17f2de6d93356c7045dd9907054d36c4d427485b3261b2aab83dc30caf70409f1eefab82d785786da361c5524f75fd6b)))
(br 166
(br 230
(pk 7 12 0xd9b2a17f32dad0bf099b2a2fdd30cb18335ae2812a2a5c52c42c5211f4c50f713e0c519b67d5729cdb0a11636b4272579322422ae4fb2a1212728f8254b12bc58c4a8d26288f890996095392ab93e52986758b18508bf4cc4cc18730c8dad6cf8998bbac6d6b4a15347c5f96309515214265a66529c223611f46cab9ee23e1ee0f731d1b5ac1625283367b93e6daaecf8c388fa36c188f9532660a136d636b4f5)
(br 224
(pk 7 12 0x46d6b11b60c5ad2156c4846d817ecf85ad332aee4952708b1829cdb484cd0b1a862c65ac51cb19869094aca8d9846d6b1b358ccd13305fa66e28d39b62c63562c6caa42619d662816b2c46db3eab8316cfaae75a6a26a2c6d688d867d1b5acab08f88d8f755d9f0caac6d6b6606108fb6626acf88f845db367dc365557724f5)
(pk 6 9 0xcf976a1867d574d438437ec194a0a56bc334a19120619d275932f8b4a18b2fe7542aee2a927a815766dc567c38acf8c1b5ea48448284c33ac06130ceb29521694384c1836c47d7f67d574d5a9)))
(pk 3 3 0x3061af25557)))))))
(br 120
(br 106
(br 97
(br 95
(pk 7 10 0x514534a2b72ba8295751754c53525c3b435a98860d315b4285450ed0c2916b5a9adc84e8558e793e4882749305589327c911cd7716735a2ceb8a6a998a38b195708b32c51c4c5355ec51c22ca2a6a0fafe16b08baae25eb1a9a14a5ad456e40e6cf81cc9358d770675575741423997b5153512caf)
(pk 7 12 0xc713b05dd791ab6153306b31d4501ad4513528aab85ad454cca167c9f1350f528a0b34d4771ac5ed472bc2926656d04faaeba8488a10235872bcb357409f5148b027d9f2bd57266258bd9570b893e99a8e0bb0459226582eeaea665093e76857818ea18d2538a29752e25094a66861d5d16b2ea7a85dcaf58d210f503b5b134215e0a131c76af6c2a9ab185d56b2c60bb5dc2c62bd85244c50a389f2bc27cb1858d712925296b31ca15152f))
(br 101
(br 102
(pk 7 9 0x4c4b696a10b5153304faae09f55d7509993e9f8a28a49995b4654a9aea1c84f84f85395eab93305795614e4cc9f4fc4b5ac18e5582ec638be14d46d7727ced0b115e2ea508a29754c45dc20caf5e427e5e9562660af5ac8327d47)
(pk 7 10 0x7246116a033ad60cebba664f85ac2d6cf926dc9350a39261b36e49a9ce399161629d842cbf09896a1675157951c5144c55709f1212342ac538969fad657831d750b34cc6cca2af20a9922bc82c648af2c2a420af090aea4faae29a9f84989fa8e04fa8e24d3f5ac8b08b11b2aca701e49f59c22d4d0cfa8abc822cc55b5332c4f5))
(br 99
(br 122
(pk 6 10 0x14501b587515710a6b2a2aea9aea14d1632852f2a607914d2852f2a652809f17c57b0ea293f5ac8b12f0a68ca88924d630b355d0b0711315fc6149fa9a0af1cc4faaeb594e16658d17)
(br 102
(pk 7 12 0x27e3d89f0b50af08505249f886398fa4f9425582acbf0ab2842fc4f8a11cc5d14d18751408b0e65088e23e22c9fb665584fc7b11f27e559662585356315e08fa1628a13ea4912539760a68e65389883984bd7b22d45284ab14527e5dc5b44854d0955150b16345cb329412a55858c7b2cced)
(pk 7 11 0x9797713e30e2ba85a6a32632e4fad616b0628dabca1616b2ac2c60f24c9424997e1566542ad5305fbae17e47da742d750a99772ac5ac1f41e5855e50b59c58c5786146157958c9305ad751cc614b8ac65d82f664c735e4a98a9b8a057b0ee9ad655a5e5285344b0aea169a85749fafe0a294d11cab14d28a85896b582164ca8a1955ad7509f95613f2acb309f9424997e14d58c5247445ada9614525795152f29531)))
(pk 7 12 0xb116b22caf0aea7e9d8908a494d46cf52ac1265f814727c45b2a5f85aa7e55829a5face4bc13522d4517555c28a5352f0932fd6374cbb15d1769d820d4505157959c514b14fc116bc84593e12a27c1665f96a9892628a16a1715157b575352bc2f6578a28515674ccab1332c62a61162bd6324c514b8a6a5989985884cac64cc931674d4bb3d4e7))))
(br 102
(br 118
(br 97
(pk 6 9 0x63825c25c51b72baa8e040886508a685eac653a5e14d55c5183289991628a1531e435ea392eabaea6593e0793ac1e497079147163062a9a1491a5456e4430b50ca13351c7b164a122cbf)
(pk 7 11 0x2f45d42f56328c22c29a258a696f0e0a9a978f6b1858d752cd1702d8d212f22ca327c574a68a99772cc2ee5385dd5d254171514a690a628f25585bc29acaa7e0b6851aeadc97a5fa8e17e12aab82ae2d5cf2fc1575b4b511b21446d772cd5327ceb04ba7e0b6aea5ea8e0a298eba91b19f0974ec102215452353f2ac4cc4cc5d8c717c19f5351b5dc55c46c5d4b354ceb27ccb))
(br 97
(br 119
(pk 7 10 0xf630e2b48b13332c046a8a5daae4cc9f157266258ab8a18d698ab684895b5d43a6c096d1811b46ad7151547022cad3b27a8a68569ea32a16248808aab8ce1875344327cc55b413e7a84fa9a1536b4a6a8aba9020baaae15750d215b42dac39331790bb93ec38588a4902baaaea682bc7488a53467c5ac569420bbb3eabae20184ad2845f52579514a5)
(pk 7 11 0x2eaa994d3d49f0598239423385e8534675dcbf2945145d4b8835ae7aeaa293e2422ea349451995dcbf51c0e6916b8828a4598eaeb0e15e1dd5149f5d411a5793312c15ea28515b95d5470ab8bb95eae8638352c393e5784b8ca863af6578b593eb8a8a1475ec5241955d1495149f5d4810bd0eb1764f86d57908151577294e9))
(pk 4 5 0x5742ba4a946236102578a39627790b)))
(br 101
(br 118
(pk 6 9 0xab0c30c30c3575312b430c3f86282dabaaa6758988b3a666193e51829c508ab95327c27e4f89d09f886509ce5e84cc1ec3896a4584b851ac609892e3a883274534a3858ca168c4c53522cbd30cbf)
(br 115
(pk 7 12 0x999029f830aa2a6613322c812b40b1a7e629d629215368d7513f1533156d3d521063d451634fc11628e39a7e538b50c79475b414726ab3b0aa2824d9f535333d416363c2ae39a8e9f855ca71574cc9f3ac15751c45a66619621532d422c9997a1350672aea3a66618458a2815317d4722ca12c45d427ec28bc8bc962baa8e4d4bd3acbf)
(pk 6 9 0x578778af57413e499350ef51d7509f1473152105e5752f44ccab8a2957285770bd4d4bf049957020c9d15c55d5351cef17726a2dea395e28a116509352fcb1)))
(br 99
(pk 6 8 0xb19310a694215a57a8a14213e3a8575c52d4930baaae15e1261264589f61d455ac0fa30a5ab2a13e07d574b54c41f5454d4c3)
(br 117
(pk 7 11 0x4fced34eae8515632baba89c8ada7e1392aeb6824d8f5359f157032a40b525aa7e14e2841269f916a68548a7186a2aea58814ec7ada54c4fcc78d3857b1ec3a9a29aaea421332ea458538a99162ae99855cad92228a2c48b30d4705390a0d22a40f69f8baa9ab19161331455d47107b284c33b4bf)
(br 97
(pk 7 10 0x116588a2a8e99855c499d25d85341daa283b54561c1daa2876a9ab1b725da5e05348b51c116768aba8ecaa665f8a2807b3bdcf5ed571a106b2b422c55db91471d2bb8f6408655450adb0a685390116caac6342d4a724985d55751d7f1390c2a72272bda8a684272ca8204731d41cc514b88575395dda958c930408e62da25ea28b68caa8ae78b15ed4712caf)
(pk 7 11 0x9f5153309991f16d03992a8fa7e4089f9da5982ee3993e18f1635dd450ed535d32ec0951daaea7e0654e947d5d12f3b4bb4ec514574a28ae97627631ea29664085385dd312d457455cae8e651c1f5fc5141cd63031e45a8ab19260aea7614ea2902598ae8a3a8a5589657816322cb12cc5d8578ad9332ac5d46144cd452c42ae27eca9a15b5212cc810b5266a382bd5b05a95eb1816657ac62595324cf5)))))))
(br 98
(br 90
(pk 7 12 0x2ce2aed28a9b0a07d4b1655332c609565405fb66c0b2a58aaeba832a459533d53918f121654d584fc9c90226630a9cb7e326b889f939051c8b30ca92fc1954e56327e97ab627e216498458758c33b4bf0ca962ba89f8c311690aae098afeabaa6b687495311f4ec32ab1a7e1832a6bc84ccaf42c4fc3ad5324dc50bf0731534c432a9fa764889c91f0a99165f9860d8b4a9f89f91f5d42c6508992fceb3b55d)
(br 80
(br 174
(br 210
(pk 6 8 0xcf8429b60de2663ada7196988535a707936c90a3a060c734fdfb0d6ac6428c19a913f23a1ad58c8536ced13f0c1a3ea68a68534511259568491)
(pk 7 12 0xaf075aead38bf11d484302a684997ee2823ea6875aa65fb4213f25c272bf9d66d8a297f0a6a620af1d634eb1a9ad4b2a19513f60da119c27618330ed0981535311830eb36c35491047c93535316540b1b2ad4ace0eb214db515ed04ec36c6958d950af1b6a29020535ad51435aa6b8ac0847c59c77715a1049a9a35ae089d86d893534175216a595475e1))
(br 166
(br 188
(pk 6 8 0x15e272758e0aee145704baaae28a63cabaa62ae3d42eaabb023021b7244c0b0a175654a98bdace54a8adc81759509fa5e5e87a8ca95760467d45705e1)
(pk 7 10 0x32ad081b6ca86d07a865922ab97a484970d3a3e2421a5951da5db5232a32a25ee69ea01752f3d53911d262d2b4227230e58d950eb175392489da1d62c64883c932d2b5227232a62d7b17f54c22e5f92f061b422dcaf58db961454c55c55da161c2fe4bda158c2a40d261855d472bcb1b821636e58565458c3ac24c654a9aeaabb8a1d633eab8bf92f58da106557555d477342c64a825ea29161855d56330c23eba8db1632fceb3b581))
(br 162
(br 188
(pk 6 8 0xb1876aae0af63cb11572c66d854d8515332a548378a9b0adc87746d2c57502ecdb0bb0bb36d9558d2f0369956641dd0f24885dcbb0caa8e57b02c28ea83c8ee3d4a96e567)
(br 186
(pk 6 9 0x1331531634cdcd1572a658c58cc79d67680bb30d672c624831e58892cc85d898b02262302186e69622492a262604665b92a595)
(pk 7 11 0x15e38227218649b525f83acb136c61d531392f6b1869ceeb32099b26a38d388fb26cab5218f4cc2c6578c365458ced6e5670a9b0e1ad54c99b9a0bdace2fea98b3aaed984bcb38e21850b38e6d68d20bf3ac5d2754765424c979dac08a3861da71b64c80a764d6336c55cc9a8eca8cf8768d4b2ab1b4a0bb69c4fc196ab92e0eb4fc196ab92e378ab9626d80c32a5d358d2f73571)))
(pk 5 7 0xdb4bc695571536141f52c5332c61952c5575d418632a979533d539))))
(br 60
(br 210
(pk 7 11 0xc30979029c95e498758165392bc25e578ae9664092e1b62049d0eb02fd6d16d2a47530c152b88bbab62eaabaf20b724417e3a89730d5d0998399d65b87585fa3e5989984287325ebd82fca692f1d5392bc4b6ac0ed30d330ab13b156398599229f861d210db58c36d5b3ac77058d4d0db514eb01bc7314d30c5753f36ccb0a3aae0759da8fa8a23a186b6a9a29aaeaf628a12155c48430c30c990cf9d676b82a6ada1da5355d4e57f)
(br 220
(pk 7 9 0xed1476ad330b3b621ad7058f58ca98c38c5ace2ce3566c5b71671c17cd3958d4d064d8514d1634bc30c578c2916b3952a2af22a63d42c67a95219358c55c1672a585535ab09704597e75aa6a2aea2ae2fc578c39330cb55c971752c6076aea45b325483b5452ae12f6154d4e56d)
(pk 7 10 0x1753ac2ae7a8eb25c0ed51593171058af2c9aae08b5141165faaea98e60ae9de9985d44ba8a1526fc12e17ec5a8aa9b6e23ec99d6d38b694527e0a69863069f92e3784fd6d0a69d63d5a34841d61cc14d3bcc317f3ac8b2a4b132c3b41ea2ae5dd457054d097a9a38a2c6a69eac286854d0db4ec1b6a6a8aae8e2867dbf5341c17d4575c51b44854d6a47d5995b539)))
(br 210
(br 40
(br 72
(pk 7 10 0x12f58c51427ed0aba1bf5345b8a69763b8748aba8e17e15e4bdbf16d2c639a3b5812dd4d12dab06b5815345d416e49869d3b0cb4fda1575311455e42762ba90b422ea2c627e659b6485995b595055d81514242abada07313f25cb312f24255dbf02ed6330c2644fced6149096ea684fcb75757f)
(pk 7 9 0x15e2ae1daa290a2ae2aeba8cc824dc90db1cd255635c54504baf616309732d9936c4cd215b436c2bc65a7e13e3a41c12bce934ecaa76ae9020598734fc9713b18736c2fc97ac65d855d8129a0db6656d27425e2dab1b4e1761cc12e61890855a5e39b46bdafe1660734fc971dc99))
(br 191
(pk 7 10 0x1da0c34bc991871d64fdeb03b457b0e97b7e05edad70430276865b62c2a8a382097b0261b0a9cab60cb36c2bc3a45f91628a242b6b2649aae06db4229a74b0a1c114d1454e5853a52f0c2a8a30e187685eb535ad08ba9abaac613f25c6fc4fcb78340e69f8eb2140854fcdb0c3098976489d2768c194d7155d)
(pk 7 9 0x2049f86d85d9d2b185753f0db58c730aea427581025d9d208158d2f30c2bc2725784b9b615e74902258bb8c32c61d6908779b60bb186b1a5e0c35b4988ba92f17756c5d5575e412e2446f02fca930c5345351d09f4c4916855d0d42bc25e5790213a0eb22cb704bd3930c5ed8b2bc9112dab)))
(pk 7 12 0x2663b5b50a91dae0ace1d6a98174a95e42bc36299a6231eb185faa6c2a8a051c8b0ba54a8a06d9526b5450a9715810909672a405ed4562d8759c4bc2dcaf58c916154d1810c09161522423a9227586d8a93d42c65347d133185535ab0a90a93ad5351575061a72272bd84e476976b1854c8b1632724897e2722725d89d95227245c6736d6d)))))
(br 106
(br 87
(br 70
(pk 6 9 0x9f93509a9160b31e56707918f2cd2f51459c17ee9b4a34abb8d29674d571045a8a2845145dace29a48429ae1873126598bd976b1b0a1422420bf3857768433aa29674d55d)
(pk 7 10 0x398b3a661210a14bc25458da563cb31bc284b71351c216614755c732d428433e5fa6aae89a8ae9561634bc9a96609a966ab8a2abace82cc0ab28495574e11572d53107d7f0ab9621352c4a10b725426abd97e22e4cc26aae97e22e22ca12ac16a39834270aba1354cd7b1a522e4e82ba70a6a24cb51e42664b95d05f92f6945dd5d1cc28aba9674d4a12cc4b))
(br 93
(pk 7 10 0x6d92f05146154d4bd6374c58c31eb18615635344d55774cbf02c6c79165f99630e11f5144bd6d58c47d5d4ec2ae0b729d4d14d6ac9105f9da13217ed58cad282dc890fa25e32c5f9225aa3a14d29c26655c650a29b159c8d27cf5)
(br 75
(pk 7 10 0x32c059b1ea2ace3bcf51211310a38e6d4aea11d2cc32d9f27c32cef55c16e2c4db19616a2da1b6aeb4a9d8448a116a142484cb18f06daba9d9660832dc29cab09309336ccb24455c32a598de0ae8f259a3e39a3a0a774c59cbd98f0c7a662ae509624ec5e4998e659836ca71214cccb3d53f)
(pk 7 11 0xbf694384b50e15740a39564f9c21672cc3bcf5274614a6832da323ee682fc910ed1e41da5faae0b736c4ec6652f2cd6369427c1425f9665aa7e3985144858564c664bc859cb316252426af0af21eabab2650808d58cb34bc15751c614a11ccbf6945b4ae855d9512f694aea620bf51c0b6a5e484851f45742fc3cae22ea5b5471cd3f47425e4d57912f17eb684bc5fada4284d4bf574e12d48b))))
(br 101
(br 112
(pk 7 11 0x3f8514aea6628a5742ba45b0a9f9521796141f56d13928a1455b53373427e7a89f815717c932a59f51451459d3f6148d18528a27e4e94258850810ca121421410ac291a037b5a42942458d29352f44cc1cd3f33e28a58c28a99a7e0a2aee2c6caa663f8b19470bcb2a63d3322d672a4bf)
(br 94
(pk 7 10 0x61828ec09421865aaea37259c09f92e408de599ea27e4d41527a9396143aca10989161fc2da99a7e5a9621ea1861669f92e6d85d53113516d51c2ea4d4a10bfaeaa38605474cc8b30c11a28e45986185694474302c296a2f8b215d6142ae116b89522ea2b96a988a38a99792bac0810ca91d44745744c57573414719498916245852d4a13acbf)
(pk 7 12 0x5d41476bd570fe2e29fa420eb0bcaaea995202053f14c850a9a8a1535e54d2a5b909face0c7ace99a8a030ca94cc5d9de19f5153f5e4b891a27e13f2aea3aea5b4b52c430c9882153f36c5f86184fd854c451c0a11eca98e67589885c55713113519581163574a130cbf2d4ed)))
(br 109
(br 94
(pk 7 9 0xab92e2ec2725d9861432244fd393ac29c25cc309513f29ceb6e42f27a8a684ec6f1391395e4f54fc9704d5a70f54e58715725e4e87a869c954bd632ec58c1ed3f04fd793d53915d0aea9aba89d0a69ea0a91bd7558da73aca1)
(pk 7 11 0x970ab92e1865d9421392ec2fc14d69c6f5d4254bb0eb0851d6b1824ceb08518628a75ac6d393a3a61d31cceb4fc09fb0651c733ac35e12a0e65097e759863c9527684b83b40fa42a3a30ca10c3a9a01cc951dd9558cb12ece9))
(br 97
(br 87
(br 70
(pk 5 8 0x1452ae29a16751d452a414d67c934e429a1675dc59d47514a9058a8a0b31e5a14e58506bc6f2555d)
(pk 7 10 0x4a82555703587522c40a7226aae96a06759f55d810b1897a8a4a95216210274a7219f2fc29a9a9d2ae9420a6b2ab18c0aae29a55c4bd452a427455d9d0b53a53902545094d3a53557458c3a55715b2ae25eb195217e1423c8abb3a1421ace94e41d29aaba0fafe14d58c16d6559f55c51458d4d1951674ccaba8ec0818b55c5e42854d0f59b4d55d0a115b18155d9f19f59c1d4588e915b4bd951a11a105eb3e59d3566d4d4e44b))
(pk 6 8 0x28e15324ca396a5f85b89a8b71e451ccf91626a33851c5753555cb54cc5740adb3e9c96347cb1133033aee08b2dd875742d44e47960c2a44a8ad95722d9f2fceb))
(pk 7 11 0x14d14563c49858d8f058c8d63c83018f22ce94e45358b58c932bc2d4514c18b513316a9f8e611a25e574b508d133254978b51cc8b18f15d2d42549a8e65796611f2dca382cea29472342eea28b3a6a30a6611a10a0b390a9f93351c56c063214a14cd3522caf2ac54c1ec5155b0b194e16d69533534a990a09f9422ee5a96e4d55d09c90626616aae898aae9ab3e2b62b69f93313f0732dd5d60ceb))))))))))
(br 195
(br 110
(br 174
(br 97
(br 225
(br 154
(pk 7 12 0x7382baae0c709e8d657ad62fea984a84355d8114d3ac36aab8674d488128455c9937c5ad0b0e716f2843aeb58116bfaaecd9d2dd86accdafe06faaee0ab62ae30270ad6cf8cd9811b50df0d4a9a37ce2aae6759b685675145c4336ab85dad6c08abb420e20c965c971d6d783256747c2e227ac0ad60b5a7ac08df8bb6a4c92bc35e0b88f2d49d29e8d086fd9b028dbf27c50b42d486fc9f6056737d3b)
(br 181
(br 189
(pk 5 7 0x7881e46853d16710b6a5e1515570745a1059cdf4f5a96fd3b0e8b3a0d4b7ed09d161549)
(pk 7 11 0x654a104598e27c7713d2bc4f4a48a496eb186f83a4df52457a8a32a15e1e20cd3245527cbb08d1671764f9be9d8c28cc8665490b3b420bb334b3b32ab93ea28525631d14ec2ae69859c6b2bc2e2684a14f54535430ac087886f9d309f2bd81022d0b27d575141166f845860c6b2bc234bb3a24fa76cab821c26042ce4faae0c0aceaba7a33a19a8f8654cd1674f4df4ec13d264d55256d))
(br 109
(pk 5 9 0xd629c9506ac70b025094628a4b96f139292157264972fc54c2ed3b0d5066d972162192e19242cbb55c9f)
(pk 7 13 0x5342bd3b28a3c82cea28f26a92a057a7627aca92a0df59d452b42542c6c183144f9be9dace15e1aa0d60d645a8a6fa7a29a654e928447c9e93b14d14d276ca83c9c2c2858d1f00d38aaca99a509be16733419a4bb2e4fa766281bee2827dab5356705daae42d3d5148114d0bb27c2c6a695e2c651425c5f8c095ea69ce2c62dac1a924ecb7060d4913d4ec4f427a4f95eb69aa3522c6c08654e90e927d3b314c9))))
(br 95
(br 74
(pk 6 10 0x29216e6689a94d0930e714ebd91a0d234c579aaa28ea98111f292126578eb1a40628f234845926698af0c087927249946a29322ae674c08738af59ce1)
(pk 7 10 0x1e44e4c08710ab9c22d6b68f24580da698699d22dc2d47524c4d43882d6b68f23a9165685b4c926a2922724989c92e6d88f8eb27c74c8591f0578859bf47d454d41d47396e27a34c9c96d149181272d08c08b55ad6324c8b2644d424c4d4eb0d558c06a3c85b99a1ce47c47c39cb71ac995148b03348b09325d5727c8d))
(br 212
(br 177
(pk 6 8 0x4ece993d37da714914913947d77050895234d3a76fd847da10caaeefd8a48639b636acf8a4a42e8ad613b2d65fcaf14909c9a72ed3b37c5245dd3947dd7)
(br 233
(pk 7 11 0x55c5ac22d570dfad657b022de758b78ad8668db0caace9ab7e0a693555c9f15ecda2e2ce04594d66cb893eaba160a49426f8d089ea92bd8bd85588d2ec604604a109915722ce90469423324099a6f82ec7718159c2f635a7a745af27d6b5140af55d3504a95ea683026393e11a0d5614cab7657a7a1355345352109aaae9e9d614d6d44f59533577)
(pk 6 8 0x66c9d9be2aebf8b78bb93b27c2aeb88d38ad9d29d9bee085dd571572760794ecc937d8b0b7b4e4ec29c146685a70a3139685211dc3a49f5dd1f)))
(br 69
(pk 7 12 0x69c8f86faae0d3a7a5d99f23e17b3343a46f13d4d4df4ec2bc27aab87053559d450b3859d350cf94d59da12e2aba8a8589e86fd812bc2ce4f55704f46b27c13d1bc6b176df95e1812841a44099a2ae1bc409d26fa8ab5ba6047cb391a9d89d86f69da10705a74f46bc6fa760df69c33ed7890ba6e8a9247d6b58c276b88b184d5816b4316c0a7abf8484a11ce146ad8518508e765c5737d53)
(br 173
(br 143
(pk 5 8 0x334771a11455247d0a2902518524a2906102518a494531c4713b1a5524b51450a12764985dd454d539)
(pk 7 10 0xc09630698515c133a3baeeb78cc8bbbae29ad082ac951812ce146ce8bd8a31acc709c8a3674292e08d289aa72ce98ecfb0609ab3a09331dc1376bb82eeceb3219933abba92077254bb6fc26a9c8648a2ad6a4adee995e2924d42ceb193516d484770b5ba60b53354906858358c525453025098e28a2922925ab3213b654a28a29955eda1204df))
(pk 7 9 0x1630d0acea28a282bce116b0b5b6ab3a8ad0aae26a36c306e4ae216737c272b195e13d5eca987896760c9f6853b07511f09ea8a6f88e14206b2841ac5592a579c21a70a112a37b2a4ec0af3853d4d4b513b13b13b19ceb033825493154a1055324bb27d81))))))
(br 112
(br 105
(pk 6 9 0x5713d2d416a18b42d995ac1fc6d85a85a9d24997eab823427e509aab58382b59563d20d5255d106358cb70b72fd775241bc354b709e9aa2ce2d4ab5ac1a42d69e82fd491acd545caf)
(br 99
(pk 7 10 0x5dc5ac6ec5b5142d41832ac69183051b06b393e578b58a6a1626a4f5530ab2bc27a60d6b19324c4f55327ca160416b6bc9f042d6b2eec99260bbb421d2c0a7aa9aae055ade518749451a46b46154d27c142418498284932ad9935549)
(pk 7 11 0x4992a13b22c07922d3d39cb503dc27e9d9d22762eea6ac6378c09c90a34fd9521413e7b8a993b28c1d64f8e72bd353242a65585dc4fd3b2dceb1a927e1a927c55d9525429d4536ccd1490e754c1cea9812673849aaecc8499c96045962c28c6056359c06d88aca95a0af2b5350b584592636cad1493248503c87127cb53a4bf)))
(br 117
(pk 7 11 0x4f8d394d292bb824caf0b71712a48d08d0e927a0cb946e1b06ca93527d3b1950519be9d86149eafe37d8154c1122d84f4f72a4628224d32fc14216e69c6f604b78bf54c32a9f863841b26ab8d785f9815fd5327cdb04995e33a628b1834eb192a508a99929e8a98bd98a908c093f0bb2242ec9f36c2da9f85ecd38c6b18c182d4c510d532fce7)
(br 102
(pk 6 9 0x5dd4527615e0e92bcd32165b813e4189ea2e63818cad09f20c31c4ec9f28c4fc27d3b2acdf3242c628aa996f1fc42d3f0cf94227638654c2da9f93b64c8313b28c7d27cdb)
(pk 7 10 0xb1ad636c13e524db0df1632ece73a45dc2fc354db34c1a15acd50db39d6367c0db2fd571ce181102ca821595264e90b70811763025bb2a1762c65b8aa0972dcd52853d0bb05d9aa7b8648354c91466da7e0bb39c4d4d50a105590a2ece905b48169c2a6d38de519926fa7627a0934f4b1816b6a46b45c16b0956856745cf134cd50bb2ce272b19ce08d3dc19526ad4b263266f93e0b5849b52f0838b0658cf73540c92ed8313958ce74ecaf)))))
(br 182
(br 164
(br 143
(pk 7 11 0x4bca53320ee5acd685ac24cb50bf324c3024cb5214e13543ac908b5a5e25e6a8cf84199a2d69084843120455c2d69085a99a3b8306ebac62d6909be3c98652b4a0bb12130d6b0518b895acbac6c2863cd505fa2e2ee6192f29545)
(pk 7 12 0x51419a9981b69fb82c18ab8bfa666a89986ec7730c1e4d55156b0ab83b9866d92f0236639c226661ad66a8618b58ab36c1eee88c98f496e25e618f26aa8a3e830c3ac6386f986d294a02accd186dfa8a17631c37c4b8b7b7a61b4a3665dc6958f199099986d2ad617730c1b66486f9862b819a45986b5b7e0d513330da560c4b70413e8b86f8694a5334c36ac1b634e61863d813d54d28d43))
(br 166
(br 192
(pk 6 10 0xdb61463dab0d2a7a58c34a9ead6c58186cd9837143ad8f12155c1cec7ac630a242bfad68f88d88da7a2241626698a1ce27aea95210b1866f84d8c79a76acc548543)
(pk 7 10 0xd6847ca518a3161168f865d6359e016142722c673b0a1ce0c34e5570eb2152102c461a7218f4e5636140d342d5704faae61a42b3831cf5163070a16e4827430ca51e4186528c21f17b4454e58504f9ce0eb27c558b58518519be52a166682ae4096b31410455c4e5a51e434ac2baa1854e469d951a4a530d2147da9))
(br 171
(br 184
(br 161
(pk 7 10 0x484df08f986355c906f986354e4b6a36619a1ee36dc969459c68dc96d40dd986355c96941b61be6194a355b5185c10c79f17b475c216deb1ee4830ca50e70e296a294c34847bb4ad5806490b334856d5ed0f71bb33442c6187bbf26fd216947d464c6d5212f61b67b9361211b6fa839c857a44857b20431e8581ce90b1ebb86a8c37d4b572595)
(pk 6 9 0x19a6194a186d5a8a13f36d3b0eb0c34ec4ec34c2763398666b7619a37aa2b3ee08858152588f767d4547c36c1a6cfa160b542cf50af052b6ab184b89910b1b63b9a61c337c5ac9f30d4506a46a4df70cc34ed67))
(br 204
(br 202
(pk 6 8 0x1b67a86999a85ad61932c6b3a7a2163666edbf1b32160db77cf086d9c2dfb2618b72431ef09bf18f6d5935dd43)
(pk 7 10 0xa19b6286cd84f86cd4337d0b1bf26626630d675ac0cd50d3d5dc36c36d9b06f97685858c42cdf8eea2ad6286286df84099abbb722865dc6eda506d9a630cbf93d51459c578a194567c4f5770cea8ab58b213d30c59cc78ebb4aa2b726a8df850ca57246fc2049cb92d98618cd2423b83350b09f0c30c32c4df51436685836dbd0c31bf75d67514775adf5))
(br 192
(pk 6 9 0x6199ae28579e94f437ecd8998e4a86f48b3842cd326619b1ce9c98a366a1b82e2b1e0bb2c49e8faa421457a430c6fcc9a8ae2830dbf1930c367d450619be0f534c6fc27d9f30d674f5f57056b)
(pk 7 11 0xba738db050cdb01a6629366db3617673b1e14a0c3295a55ddc10b3a8a186366bb86286f8785bf514d55adf506d86d8a29aa3e836d393158f0c35adc50cdbea18a18f42ccd27ad28714c30588c337c30dbf5ac176418698bb7158f51411f3d56b0e1655c920418e11625cd342c18a539b61b67a8724f50a54e4c3485a9))))
(br 173
(br 192
(pk 6 10 0x4e41210b728da50c30c312c36c14a6398651b8a9c93d60c26664dbf2160db4e5d10c2a7a30a9cb5a1935141a66d8c1857a6673a72e2b1e1850df10b59c67c37ee2ace70b82a286a4c30485bf6a5f54f56b)
(br 204
(pk 5 8 0x23e35acebd210b3d48f9455ac24c8589eb5a0f54fd951452366a89e873a72b186a8a298a0ab39d674cd8f)
(pk 7 13 0x63aee36c60c14ac1a3e1b69d9860e163c27ae29521866d9ce33e28a0c336d3939c1466da7627228a0c1986d2a72e2867d453542f69f9396b45144fd3b0bda7ed69021ea1620c3274f54e5216742ac4e4c30272d6b1eb1858d8f1dcf51211331cecf89c96b30caf040a7e58c27258cdf30d3b59c0c94ec306cfa1617e73a7e16316367d8f51419f63ce7183177183484a530d3947da9)))
(br 177
(pk 7 10 0x4bc4bc36a36aeba5eb8a760c2a3e36ab8a5e1a7204cca16c794a062b1ec28c7b32116132b385acf765d713543aa1c163dad5ec21636d8f5bc19ad99930d988fb2accad60e76b442c18a36b5ac086a89eb5a366cab32c789785a98a1ad47c0c630ccd4bd7b0df19932ab5837d3b25e7b9a77d437c37c31e9e9e26a83326fbae31e47dd11994bca56f5716d543)
(pk 7 12 0x14308f88fb7e6f9863320df50d3d04cc772c4978a1a165d82165da864cdb91b330a0af7541a66fb7ecc9aa1bf6046fdd5050cab6cc17642d3372cc9b82e2b1e0bd986e08fabc219f7d47d5b91f51f5615b50e287bbea20b1a97d5c54cdc10c3615bf6042ec604c30f4b3a6a86a9eaccad60d30972c4d508f9be0bb3546db1e52864c37d3b2945d0b59be35638a1861869d94adaa863560a3294b595ec9873a664f87a8d53dd71))))))
(br 184
(br 162
(br 179
(br 123
(pk 4 5 0x1763d4cc82c6d89813d4db)
(br 79
(pk 7 10 0x1be8583358154c99b1617619b42c70cbb37c37d534ec18e2ecd500c6c7a665d9ce5787a83d4816c4146408858f23325db8a0bb4ec55d9937c6a42ec8fb62f68ca9d50858ee285ed05d9be54d3b0cd0991429e9ea78819c5ac4a8aa3884a85d8ddb820970a522dd317d9517f0cd0a1715c10956d47d1a44d41e2b59351b499604c3)
(pk 7 13 0x21615630255d0b37cb111736c3546d94a1be14267cc706a95642cbb0a305da2e6f9627a855c1626f9e26a8176c7a2e6d8638a30a134cf506395634caf03a6d4825c5daae47d9913b23ed8bfe6f8040b569a962d882c652a5e8fade045dab4d4b10df9be15e05db86df9be45a76789861570c70692ecf135463c55d1736c1be588558b13c4f5175bd)))
(br 169
(pk 7 12 0xf105249f7457f0e737c08b2c4df3dc2766d8e713b1c44ed6318b0a302e942638aa3dcf54bc30a1b164c812dc604c30739865f8b1830d2f3d46b0e706f9869d82045498e13e588d38c093e619eaa186c54906f9869d86f9ce748264b71a104c8e584fbba2e9361b652b0219916b604664d5734f531c37c27d173341eab78df01aa7a8de638df1990df52437c37d956044769c18e7a8df27cc32853d)
(br 171
(pk 7 9 0xd2986bf8bf8bf93e7889d8bf94336cf70990ba18652836ca16a413e6d8409ce36633674c9f30da50eb0db1cec984eccd865d9b70c9f30d7f0d9b4a0db11f30db568c26acd8d99ce1b634c27cc36fd9750dbb014e9d8d5b364f9863463dc36dbd5259f)
(br 177
(br 123
(pk 5 6 0xd317631c63c284d50cd1434ec284f50c70f55bc994bcdb)
(br 189
(pk 5 6 0x3344bda50b70b742c2ec409ce5486d4631aa0c73d50b1771d72d64bd3b30cf1)
(pk 7 10 0x1b619a85836d2f11f42ded0979aa23e859e22160b13d4cd11f18f10b47dcd64d9904bcc9a76136c7b0a17e2dc316b5857a5e2921433c53b4f4c32344bc4bcdb0978f14ec1d2b5a926194a21605d9627a858a3ec9897829d2f36c4ed0b2a425e27a4ec7aa1658817ec5b3e6a9e22eb7a0df62c326c59ce0df37a5094363c27ad8830d3d6f439c6189e86f4c33c5c16a4186b58738c34f5af525a7)))
(pk 7 9 0x12f0c70cda7a50c9f0a5286979b630a0a167da53626a83348d0d537a238468bb04699a6f93e27a6942649a837ca1294cf866dc306a4df74ddd4f49f6043541d2509be14a2fc4f4749be0e928437ca56f4470a10a50df285a55ec4cc234748638bb4bc2853d74c9f3c4c3)))))
(br 158
(br 169
(pk 7 9 0x2ceeab2a7a824ceb16f3d58103421d2d897f654eb6042ee6385aafe0b530d6f0ab1ce14a5acc337cf548452459c59d9560430a6556b5bc37a32618632651aceea9ea0cd30c59ca30d196e7ba769784ed0b0649367385bd6b16f69cc337d63)
(pk 7 10 0x9d9811af16b37dbd06f5670990b51158130dd53d44ec42d8f0db31eb78d9885b1e1af6cd9760595037d3b6f44ec3558f3d40c7bb27ab32332346c7839d8f6bc216c79bedebfe2760a54eccd7b42ee618e731e18616a858e737d816d43d40e773c6f439c5acc374d816146c47d4685ad604e958d49))
(pk 7 12 0x1b69d899aa60f774c3dd1f052b7a1a16b5813a56307059f0c30c35ddbd0db17730d4302ecdb1d2618deace0df6f4ca85784d89727c59cbb0b39be1d21c96556727cc370415205d9be52986de86187b936c0b6aa1a76012ed798650c9f36c0bb50c9f14336cf70db10b2ec36c74cbb6d436cd31c916b60416b6049527cc359cf555d35)))
(br 192
(br 162
(br 179
(br 169
(pk 6 12 0x1971f517f72c0bf22ce10df3345fdcb655c10e114a2fee5b0a0b70c71a6559ea0e134d576d439c3dcdb10b2fc0a342ca537d8b027ccd37d3b0f509d1eab78bf011650b0a5293537c2fce1022ce1a66bf8df27cc3)
(br 181
(pk 6 10 0xa106bdd311c7d2660e134c71413a458950af1dddd06148b037dc111cbb74c38266a664f986df86f8384d362c18e13e5da8617e99b3e0f506f89eaae45ba64cc9f30d0b)
(pk 7 9 0x1be85a8618509e93a26a6fb7ee19861860c3385b30c30579a612a61a2edf820c5d0a18bacf8c342c50d3b6540b72ecaf022d1702bb667085b95e6982acaf1b315e15e5d9ce99b7e17e0f5224709562661bea18628bf15c156d99330559be1be5da862fb3e1b350d3b42d8f)))
(br 181
(br 158
(pk 7 12 0x37c2fc6f98554c30a5886d8af0af11661932749430b10db284da8d48b70bf18e858638d336c9b063952708baee8a18a1b4a0df54ca195206199f352e0bba68430ce9050ba6d2a9218e0df74c188e193e61837ce90dc837da7704c728553614a5036c70b8250ca9070b8236e6c4e90edb1e37215a30dc12855361595)
(pk 7 11 0xb70af2c4d336a29a4cc14933419a7095e31622ebbb96e08d7b2a698d615b33434cdb0db17e06688ae0935157654d3384ad14d04e8c20bf15e418df8b722ccd38417630a5fc8b3a4266418671990a55248b3349f30c14937da708b0e937c284349764f8bfb66070ab63b9b334c27c498578a4a2e42cd30498af3843349f30d3314950d9f))
(pk 6 9 0x1950c79b36d4cab3e186376cea9218613614e7083b986d1a7a13d2fc4f5a1069aae08dbbad1b761a61ce99b3ec7ab631e71432ac7a7a1cd1856558f54d6f)))
(br 166
(br 177
(pk 7 10 0x6540df3d53d11f255d517f342d686d9a552423e685d512165427a70b0a34a2fe23e74d856cc16ebf870862ca94f43858542da11adcb0ca9532fc8fa361af52432a9086fa92d08524df0c423ed284f55313d2fe35a5dd1f6cd854e461458869c930a11bc3a42fc57b5e5b82a6c28d2d0847d855ac95384c3)
(pk 6 9 0x176e994906391226670830a9c9861d25f96e1a63ac8b8fba66c7ab632a1a629227a9a9861a60cd27cc34cc30a61a367a8186f49954f4a485489ab52069c9530da5525330c297e060c9531cc347d1b3856b))
(br 158
(br 177
(br 199
(pk 6 9 0xeeb0a0c2b62adb2a0a50e16155310b0bf54d670738528cd42cdf50db51ad1212942161bea994a0b5385ad6142a607754ce9614384324852a436aa9943255952b436d1b)
(pk 7 11 0xfa9ad32a1d3655670e71572fdaf0d3a1606f42c739926f82fc1eedaacea9afe0c2aa6b386146149530c264ab97ed780c372c0c372c996d5670f71b10f76d567655535fc0ccb4e52a160d2a92d3986186324e737da11491490552dc045b5ed2a92d388e067524292655a7114b514342c2fe6858519516f614e91b50619beeeb16a986985d9862fc5246545247730d6f5dd6b))
(br 171
(br 181
(pk 6 8 0x31ce104f9b6418c5aa61ea0ea17e216498c2709a63862fc14a4d48b37c2ee0dedf95e0551dcdf2d434c458af38435e35e42c8b74c59c6d4cab8236a42c67cbb4d5c327cc3)
(pk 7 11 0xd098f0c3069b96c787a8e119730d534d430c30c1866f8bf6ccd0aa627614adc82ed0b2a616a4ec830b134ddd63db50d31861a626a618be1b342ca98859a616a2644a8a530cf5085b661b6a9876d5330d3b65426ac786183464f98634d9f0931a6c7b82346d785280bb30ca568da532a7481865d82ecc93dc9f50d77))
(pk 7 12 0x1ea0e930d1b19518f0935fd1b0c306186996a39d8505fcc36b434c36d8b06f93261b6a7aa7217e8dace35a0d306996e5a84e58530ce10c330a759422d659c4e4c316b46cf55bd530c318f6ec0c32d5395bc61490ad630a18637c8dad61866940c2986d49a55adf532ab7ba608b65438585063cb5615390c29d6909d231e4ecca839caf0a51536b45fd9530cf559d5b)))
(pk 6 10 0x54c67430d215dd5b08d921774266619532956b17f177177775bb17f0c33260db3ac7090aa98c797f6bc5dc46d8f47dad58c0c3675830bf05f8a99a6709eeb586186187259d774e1054ce13dd7755d35))))
(br 162
(br 179
(br 216
(br 122
(pk 7 10 0x30cc78204d307930d6b0c306f9a61be61ad610b34d8f4d40e24e8619325341aa42cd3070a165188206d13e2d6569863c84ccbb05dad6619623b873de905db1e0f2d0bda176236b58b59866a8618fe8c7874d9f366d0bda3b8998c342d350859a61397b4c353495)
(pk 7 11 0x34d1704b89a9be0b16e54d4e433e3b897946316df84e5ab6cc3664084a8348df42cd9a6acaa3e13e68413edf9a12a66f8ca9a158d3b30c30c64c64dd713b6cc03492afe9ed6fd356540f153517051ac612a0dea698697837cb19869db42074a66558998cfb66df92f63c31c5d9330e131e6985d8685c3674c35acaf))
(br 208
(pk 7 10 0x2ed6305350b58d1f0db4ec13934d173842de6986f98e0df34c39d332ecf505497e16e2729997628c3545b8384d545cd32bc5bc6dd9901dc54c3b8d60cf8d31aded5ec793d4f10690f212a13a53413a469ea3cbd212a12a3880711acaf06b1dca51e44503c8d66746d84680f5ed5349509505087ab7ef68ce87a8d612a704a11dc794d4994e4c3)
(br 224
(pk 7 11 0x1930c31b91bd6ccf554c31676c76e051db316eeb3ab58d5837cc306f9869d8638469867ab7218b30c1867a9b615e33ac586d98e0265bf1427a8f261a6acd84cce71c21765284ccbb3d58f4e44ec46d8f09d98f58c8318f2765184c85882e96b2ec710b70b7264a13d44bc4cce7099b1ecf95e0ce9e214a3a61427a8f29ca6a1b35ed9506fd9d3c56b30da9)
(pk 7 10 0x63c0a5185b55340f522c0c3285534d4186cd94a30b7a18f29463d35052b1e9e8b1852a2e11a22ccd986a6c0a0c3326cd8176528c2c788b84bdab30c276618db66c15e4b8e7b3ec7a720ebb3ab58b185d9ea0bb354af63cf16a41be61836db91931936e5b33d423414aeb830ddb7759d5ad99))))
(br 177
(br 143
(pk 7 10 0xf10bf10b29c61aee362070b26daa5e22e3621ee0c730d396a52f53429450aeed98458f709ca9a18639e534a175403b9869ca9ad487387397627261a7697b420a542c738f704997622e42ca50bf3859f0eb17e117294bb4bd8f)
(br 116
(pk 6 8 0x3a216ea99771394ec3c437c42d3d6e58f2940a139e011396a54d17b0e127437c6c4616e43dc3ddb163c1863ddb14ed95)
(br 98
(pk 5 8 0x9d8ea839c5f93612657b1e0c31ce9ca76cf8758af0a90a504ab4261a729d824ceb0a905d4e4bb39d2f)
(br 80
(pk 7 12 0x16e6a9ee18e17661a5e18f6a42d6619976e463c6a5957c42724c830ce773da14f44bc3aedcad625e25ea9b42097b32ca897b4273b1625e25e4d8af1993726186e56b030d2f6e5cd02c5dd2644bda90df05353930d2f6e6010cf84e54d4bdcd684f51771335ad491a9067da92c468445d2f534bb63dd30bb3265dc30d530d98e6b429784bc67ddd6cc0d531dcf685770cc962b59ea2fe102978b14ec0994f49796e15264cbb63dc1)
(pk 5 5 0xb74bc4bca9b421be15e97ad618616e1b130dd5654e7)))))
(br 173
(pk 7 11 0x9d9c2d88d49b12642925f89db5261830d6b0ad14a146ce875b321c2d88709990e16c5c70b59392f661b5274b760c342c2166985f857857942e99860af30c1565794299aeecf85ada90af16b655a117716b4ec2d64d8af0b754c5bd9363dc106f98652464c2d6c7ba6d489d96f6c45dc37d3b09cbba1936c59563dc13a53d)
(pk 7 11 0xc70a13ac8b86859d1a13d4c30d8a929e8bf8f71d3266c780a131d2f3d5530b798615e384f71530c717661a5e1333dc68454d9b4bc1869793d266d782a6978dc9a14f4c70df30dd32841a64d8e10bb06b08b4f4df133022ca53c44f4bb114132295e937c5f30ce95256b))))
(br 164
(pk 7 11 0xdb5ad3b05bc5bdd330d5b2d62a63d5335dc54c29a2a9ce0e8adeb594d30c27a579c21d62ee27a4856b30c6f4691211a91776f53d29416a549c2d7817ea98a98b583bb9a535d11776f4c3294664e13a45dc5dc694c35ac39dcf0f70a93854d47d63)
(br 122
(pk 7 12 0x17b23e1eeb589face12f0509b61b6d982dca97e6010d69320c76cc47d8f7b5a908fb1e1eea9818b254a318e61a5ed0ac60a51b36ac40a50b726184c85d8990c70ae264950a509a8a511a358521e24c94261b42b3a721d558c5ac3dc45ac68f86989c98609930c16e46976b182164c9a62c618b28d3930c9559db1)
(pk 6 8 0x1774e46841260c74bca56cda947c030dd34cda95dc74423e5edb165423e7bb52b19d623e08fb62b194e05091f29d63047d6329db12a463c8f859c6856347cc34e4e1))))))))
(br 115
(br 174
(br 209
(br 97
(pk 7 11 0x1535d460c3c2c0a9a02ec7736cdf4ecc505259f60c1a6478ef5dc33ebbac616d29c3bd7755c03b9d25d9be9daf626a17771c17637ce94ec306e2ada62a720479d634c9508f1be1be748ad97e9a9c22a62ae54c93069aee60c8f0bba921d29da3e00ce219363c9212a4409be15b66c15356c8b3ac1bcdf2fcb5)
(br 117
(pk 7 11 0x5a82d4c0b5e176c58ba94264869cc50c554d210b511f2f423e23c630770964984ecf58ba78869af627e2a6c196a6292a17a324085284c927c20c5e89d98a058c9b10c58cbb37c54d7f325a736c35a385812c62ee30256d5318c16d4fd8320cbf)
(br 112
(pk 5 7 0x60d3f02d49e9366482849b13522cbf37c54c325770b70df08b23cb53a4d3)
(pk 7 10 0xbb0bb3a41beb19b603a4c5684df058cc50e913536c36cc5604df54c4fc8326c0d5aee69aea0bba6a5a82ec9f16a629d213d37c4fc6a92626a6989f85a8d34f41266284d4b534ce97fc18a9f8629be34da726d310498629569f8b19be0c95dc5dc6056353418a7484f9b69d976047dd734d7727e1a65e455c69d6336c5ec6d56339ad0a9a1d22c66da764885f983181069aeeab8605a758d4d02ece937d3b0d3a9a60d3f26d1d))))
(br 154
(pk 7 12 0x2621aaa2b3602b916cd9450bf1be9888586a86acb54c470b3657aae1c2216c585a83a5795155b05144c53d66caf59cd3070a8a14d4c43846859d07095ed5a8a2621311bdab17f0df15d9755c15a17917933ab394270a8aadb3605ec6d2bcc915b06a4e2942d0ace6fa766182ae7593b36c5e45dc5dcbfbaeab8bba76748708a286995b66caf59d93098afe1955fc8b0ad1866985d4db17e7582fd3118130c0bf605ad5e46057537d53)
(br 187
(pk 7 10 0x2c62dcbf0c1a3e4841a92f676a9a5f98a1836bcb182928fac690823ea6ac65f99213b13b324e90618bf56d830a69920a2a9223a56dd569cbf58cbb027664aae74811e708bb14919d6857b0951392ec9356d830c90c306497ec1861ab647ac6578b18628c2a420e12d418147d63485491634f4c912111f32669d6313113930d53684d3)
(br 143
(pk 7 10 0x13f08eace1921751da325a730d5b11d13942c65431698861a72d0b96b1a9a2c6186192342618655391925dac674a7618a47418a4aa7616613f20c55a3a0b1b4a9c8a4874a765a9866f8a68d592a2b6524324a48a14fcbf3ad83)
(br 231
(br 169
(pk 6 9 0xc3276e189893b16c5fc5f916ab8989a62621166189097162c1b61d2a6baab1814d754c358c9db0613b1bc6d8649c205fac64ecc516336c19d4f53b3249b42cdf)
(br 177
(pk 7 11 0x1e762da701be85b1617661baa9e86059518518565437c2bc708932fdd7684302ca8b38b3b2a1b55eca4baed0a2e3ce302c5b4ea685351d0b381c26ab42a491a4f4af06aa9216635e2ccc34f4df60c062b423a5392bc654315a11a736c9e90b08f06d9662b85b49b70d8337d3b)
(pk 6 8 0x6191d18126216a534c360c6fc4f8bf0cd8de324af0cbb3617b1bc4749e992579a60c58d4afea6b3661aae3060b5324314bd8b389e9672d4bb37c5ec4f46056737d8330d3b)))
(br 77
(pk 7 10 0xd58685492f217f66cc355c684142749be1753a41426daf269ab635e35e9ea760d0b3e7486fb4e0d2b42342e38d3a92cf8a4afea6ac603ac5159d6b5eb5fc5d5a11ab18b1de6bda1163262d6af2a982c6cbb421a56ac535d55e4744a987d47557937d6327ee1854cc50bdb3ece8ce8b6baabcab613d3ac6f9531791315253f5d583)
(pk 6 10 0x515671d61d6698ca9a70d2885b8ecfb4206d9a76859f4ed6301b675bd6bf8749215e553163067cdbac6cb8b1aced085b4d2b562daeaaf233a23a315a10709922d5b50a699d6859570c5ec37c8e9b6153314eb56d83)))))))
(br 171
(br 186
(br 90
(pk 7 9 0x286d4832a90a868e8d49710ca98a12a204d363c50c2f4a49716a41816553d04798658ace649ea0a975415237ad198154d490d7a9232ad4a6a35233ecd8c0aa6023c810f127da9325774f4eb0254bf05eb922fe4fc935c5b317f1812f430c69b2a049b525d85d9a6bb8bf8d306a966102698e29866fb369a82e2ca98a08b24c0e20750bb1c5b326cbf2ccd563d31)
(br 189
(pk 7 10 0x2ee0eb75d8f2eccd8c78d584d9aa3d42bdc366c1aa5085d8df0812bcf10af2ee7a8628c929275b665985783253d040992ca8a6a2e4b8578d988e9eb75c976942920e2b5240a7a18b6cd9529cf108e9456ccdf34c5c4292b8b661161db2a4674b689eb527899773c4d4b3afecd8e983429eb56d78096789922b66982046b2ecef5dcc3)
(br 79
(pk 7 10 0xe5976a28355452bc1ab2ed1d0c93ada30649be31e126bb9760b89becd85b4df1d6c7b560df1766a87a9929e812e6a865c9b262629421d63d4c9655430649ea3163ac1d6649521ea3ada56ac1426286045f9d664b2a998116859be11637cf50bd036ca9284c93ad53)
(br 68
(pk 7 12 0xdf1aa1aa2f46503b49b2f45d8d506a9ea1aa989be508a48df3242f41ea0bd524eb36c2f4ca9a65081884f5356e42f4f523a64b021aa0d50f52f4611940f5184bd135354a10a49420ea1d63d4a168c3ad33325a51491a94c44746a5316941a93d46853153433ed49314d5ab04c58f37d3d06f96617e37ceb54dd3059afe0b134c2ecdf26c29ad497f4742eed497f1490d52c4166a49929e8d085e8c9605533d5ff)
(br 222
(pk 7 12 0xeb3142a4bd0b118a1311b93927598a548314eb0d53d43148eb726f8f20d54c4484f50eb1313141665f8c537c3145e976ed8d09497243145883157f2f5810d497976c0d537c9b4c448409b36d4d2f4f5037d9b6a4c09d6e6818a548bb76c8e8628bd0bf17aa49d6dc94202f58125c524bb3d417ac085485497e768df3acc9)
(pk 6 8 0x324df1e217a1ea649361354c47a85994376c32ea68d49314d5c96ac1667584c47ab1e6fa7a0bf3146f837cb33d43165f8df3ad53))))))
(br 182
(br 158
(pk 7 10 0x5fc6a43c26486aa62ccb2a24217e3725782ccaf34c30264986316d1b36a683c4d50cc9aa1a63554326c6a442db908150c2d46ab82708346539a62c659859ace1761956d50b50cf50e10df1e22c66ccbb3553163c3ac2ecc307791e63cd305d9aa1a9725f56cc6a434c6a4bb63c6a434c4c4bb63dc91b30d363dbf50d77)
(br 191
(pk 5 7 0x6a4c91952c6b38908dc89b186242d1b36a68618695bd186d986d93b68d71)
(br 202
(pk 6 10 0x3142623b4649d6998a69862e2262cc8cca725884cdc90e09022663ea5aae216a63c27c1667a91264b3258ace13e31450c37d3b1931bf13b7254327cc936c2d41bf2154314d2eed49922723aa5a9860c53c463cb53d521)
(br 213
(pk 7 9 0x13f63dc11c95c413930da32fc64c324704b88f2de81eac7b829c9b631e29a0b34cd8f6e567036a4da865a8a68bba722ee5a9862ee63cf54845345c5b30bb070af269b1e1b34cc6ccc32fc29a0d367d8f6e56719327618f68c53463da3324694eab72de87a8a69869c9b61432d45345dd391772d4c31711b663cf548435)
(pk 6 8 0x19f59cc91b61b6d1ae20759865f86286fda9325215dc162485331931776ed430b304e8971d6539b6478759630b34cc2c64cd9f0e159db915d8f)))))
(br 184
(pk 7 10 0xe950c2fcb50e906d9aa1d236da3525a50ca9e20f135422cd28599e26282ecc55dc9f5140f12bc0bb26d4337db50da9e2a280f528a78ace6a8748b395e3ac166b39ea64850d3b0cf9be7a8588c93acdb27c2861d261861b9a3adbd0749861d2698664b1355312d535)
(br 188
(pk 7 13 0x2ee1936e439eb1837dd36cc18654b72b384682bc6db760af2ed6750c59d530235994e437add99f7342bc704c50bd8da699e2e783a4df0508c527c2c45f9c2c0867c9b3c41aa6d8569d2a4854cc51532fca96e58f06a84686d284930c32fc1deee84fb1e3b4e95dd450df86da8a1b6515d567c54c1975155330d6704c5c531432e4e4db3d4bd0f55254d)
(br 187
(pk 6 8 0xcea6a1351a6cfa8a14d56d9512154c14e7585f84984991e5798606197e27ceb0655e950c0ad2cc8923caf32409350dbb1a30eca98254c316a31e3bd5b1b36fc8f34d3d)
(pk 7 11 0x1954854d05fb663bac78a698f69454c37db31b5262c79ea0c36bc366d797f65c2a6cbb9ecaa7a38a1c2ca8e0bea1da74c30d9f4d454c3149f3c438457831461b6aa98578e1655b90d0aa61dd6d58f0c9242186cf82a4c91da5ab2a0c3197342a9870b1eda86184a9c2cab720d3384045a62ca96a6186181ea648e16cd950c354c3f0e1175354f567))))))
(br 177
(br 182
(br 202
(pk 4 7 0x13b11f4e40812c476890992faa861216a54d)
(br 158
(pk 6 10 0x4bd430264df2d45241925ab020bf3c417e5ab025dbce65dcf073cdf525830f386aa5e3721a60db17cbb79d4373c3d43d45993137da763c2c46a860de1242648324f560469c4487a9852c430ca96e54d)
(pk 7 14 0x1d5292514524f10d39e2da8c99450b39bea189cab6c7817697b9e037cdb25edc8484c96a5b569c6cc4bc6cd1f754a294903c5ad5144bc6cd1f50db55c464c908d3a8a25e06dbce17636dcf64dad1cf59c3542cc64cbb59ded090bce386debaea186953112f0648aaeb82ec937ada95345345d85349c98a6d8e5aceadb1e3b8988649a70588c54e5b96d57f)))
(br 194
(br 166
(pk 7 10 0x6043b60c52a5ed6844858173430298b722ee3428599f037b423725d8d8aee61af607597ed28858c92a4c084e8c905092ad08255810b75dc4bda12a4c30a9192181284d2b1e6f9c20c796ed8826deb0f52ce78b420c56e43d4db10b0d293262b420f163c1627898a2ab6a1160e924d8f05e9ea6db3e1c231459cca85eb726d818a3783c4c52ed2f12f1e217a315b954da130d39)
(br 162
(pk 7 11 0x5d8c7b260c52a41aa33e704a1655996f42ec32a5d85d98f705936e41a52a437278b2a97af600a722d313acbf0c7b266990a0eb29c4bc4bcb718b12f19570c6f2bcc32a430c2fda10d30b391ad8b1e6f9c20bf06182bd8f2053d34c2a669815e9e9a6c7962788204af1863c42ec284dc9861863c4450dc9020a250b2a569d216e31ecf822d0b2b40bf684df30c63c0df54dad32a748c78654a115adca7a699c218f33e4d8408b10b12859531539)
(pk 7 11 0x30d1f18f2ee9e84bd9312f4e46c431e2dce125e1e219574c618c79a65ab620c34c57f6053d54c4f4bb84c4e927a31e31ed2b9e1ea5dc7acd2b1eda83a4c915327a4cb025a857874dd763c1be74aa6c98748749c213165d535fd49)))
(br 184
(pk 7 11 0xd1a5e0db35430cb55243542ec6f861861992c09ea1be37a0c337a649ea654f15ec1ea97874dd53626f86f86f9ea0fa9a6c08d68fab6ad1b62a48c08302da9e2d98c0a5e1aa2ec69b1e076976618cb9666fa865aa7a35e1a6098b26c5baa17e37c54a92e78dd9770d9b762eed28598d31d632e4d8c312f12f3ad1f7b4f15ed45)
(br 188
(pk 5 7 0xdb64c64c97854b42524326b38e98a94bdb909cbba1525f8e95dd45)
(pk 7 12 0xc18b51311d612a618a48cb8d309b1866faa6d9870b1e0d7986708e78d7aee1da9896ad286f82bc255b30950af2a5a1384c31490af30cc902d464b6a2ebba149324988a98d786d9bec1986d69ea0c36c409b11661b9ecb8b3afe3a63a631e5ab9e65d432b6caa7a1bd12f27aea9ea2fe4f5950e114913d09b1bc1bc8fb4270b4a121284d498a15e31415e979921760c52853936c2a412a70baad09ea6183142c5d53d4315a54c54d)))))
(br 173
(br 153
(pk 7 11 0xb3a8a0e90eb2fd455e42ce5fada1751d55e45ed955342a65b83ac34cbdb3ebcb1ea28bc869b1e33acaada5885d4cf9d6d185e4b39ea0c36fc18678ace18659c4e44e59b0bb69d9f5e4baa8a9a85589c9862342ac2bcc30e58c61e261b5a5f870834ce13a58f01d269986478bd8654c0a9a18a9c962050a8a4088d3a4af0930af384758324af30cbf67d77)
(br 159
(pk 6 7 0x5f89e8bf5b44ec6d89364c1934743a46da8abc84f5a35b4d311d27617e758ba96d47c0caa7a75aea13d3ad6d24d83)
(br 162
(br 169
(pk 5 6 0xbf84c835a50a72779a61865e426d75061ace0bf175754d4df)
(pk 7 13 0x5e57b16d4ec5d42a4df1020749366f9da8f85e4df2f60e697937ca13853517b17547c32ab382ea4d9becda6a1e21c25eceb0e92ed7774c5e48f8d399b13930c1865085d43364d870986509623b88d37d350b10749769a82049c95e2ce1623ba3e4c863cb104d4b10d39626daf24f44f57526c579be17524c6d8b38748c2ace9ca6a09c9c29e85e5390a13c5355dcc374cd30499762ce69847c6f8932725d8758ba8af37cd34d593))
(pk 6 9 0xd30db3d413d34d7760418f2d5852ee0c30c31becf9b67aaf218618a18a619760c51830b50c198ad2b46769866f83143bcc336c59d3d34d6d))))
(br 169
(br 186
(pk 7 11 0x1812d43542d4c32926f861826c628bf6ac18a3258160cdf3ac1a663d8119318f6054918f18b18a5489a86549f63c62b26604eb4cc30c3720bf30ca10b303794217e549867898a7582fd0b37c3146f837cb3177314d3117058a166f9360f13a6588c28c28c2ba6c098a758ba18a016278a16629366f8eb27d45)
(pk 7 11 0x4d41b67ab066193b4e43160a11d24b873d3922cc365c4ec384bf42d4503d461a720e162c23c4b9861c285a8a6f9a626a0459aa34d8f3161c261a8a99836cdf0619e2324eb0eb4cc354ca834cef10b37dcd09b1de0bf2f2249867885faee06d86d936629be3ac9f51571))
(br 179
(br 162
(br 220
(pk 7 12 0xa94f5b50c50df30d850df0d5186c2815e30cdf0df27256b82352ba82fc6995e1521be70986bca6acd8674d8b6e1c213513585dd362c4d4af64c18a4f82bc9f0c2a6a70942c08675355d595025cd54cc1313548b2725d8156589c26987086285d87097e2fa66cf86a89c9a618a0c54e4d30b118a55b821a61a6468a18a19564f97657b1e1ea06f45caf0df8dfb36bd9860f515e698d59850edb7e37ecdaf661b861aa34c2f26aa6a1be684c350d4d)
(pk 7 10 0xceb320cfb3a6aa6a13b15e5986f86295ea1862a660c50c5265854e40469869cb423426059538466c74cdbb2a0c36dda11c51c5664336a688599b6742bc618cfa16d0a6abc818a4f89a9c2ca898869b3e09657b1ec0bc25082fcd513327c6053b09d9662662765998a16618f47cad04b314d33d41cf3546b1b334c2cc63cd320435630a5d9aa0b11ac5fc469766fa6a57830aca899b42e7866d853429a8535cf1b14d53930cf1))
(pk 5 8 0x28630cdf4741429a80ed66db930cc1ada9c8324df1434741be47cd31b91b962cb33d53f))
(pk 7 10 0x18f3140bf069bde47b1efbb5604f97e988d2aeaca8c58c58eb0d398a325a968c62c2162fcb326625e69da35e57b1ab1ab0d28df6a4eb47c3ad7960d3f1c90c323ac0836cd5076952618bc9ab2f45e4778c0a42648a283d4793542a4bd0df3924cc909923abaa27e4f44fc66dc33241334c5b91455e58f6fc3ac9e8629be5243acd5a420a492e7243d46f85e90af0a7e1861be2151d484c96a543)))))))
(br 106
(br 97
(br 79
(br 171
(br 102
(pk 6 8 0x5d44cc5faee31c2365393312c19c15c358351e40795d59d14d194a129425c5d83c8538ce25ca13b42bc15e2ec772945344ed5d234c9)
(pk 7 13 0x6f0a294adc80fa57a8a3d5352cc26a7a8ae975514a11a919b70c2da2dadc9a95257503523e992498e186394e0cba6a4b8af2cc54cdf2855d13b1a92ea508e18ae2da5d48d9263c84d5a90284df6854517b5d44d4684e986855d6fd6b70c1ea50aa635a7a2da15d244b6a362662ce0a11d54554c972fc4f521))
(br 174
(pk 6 9 0x5fa62a982cd3102cd3d386b5a8a0bf4c5536742622ec9306a49326c3529e931284c70bd98e07d334bb5dd491350b30c92ec3244c53537d3d0c93353b)
(pk 7 12 0xbb5ac4d45ec5dad67a84d5714ec372b69210bb13d17657a8a1752da8db060c74842845d86684f46b284af515d316d24299a921351a1135514f559c30a51499b722622eeba96d5256b5340b59be9e9ea1ea2f21356ac0791f5ab07910c933d4a11bea289e8bc8335754f5772628d81225faee0d6b0a9897a17959cf54cd53)))
(br 90
(pk 7 11 0xcc7523c930cd13d4845b4b189a9220c7176278e2a48b1a763b8908cd2f424c1dcdf0712bc6145bd6d0df0df58d3b0d4b2a5d44ec65c455b55713c60cbb96f4842bccd2cc2941216154958c2f2a98ae832accaba9eaae052aea66a92988ab832acca623355d4eca10a106f24c14238a921262d6b685acaf04924d3122c16d2ea98aae0594c430a5d49aa62388c297907118516531245492f4bf)
(br 189
(br 2
(br 95
(pk 6 8 0xd634c0df5159d2840d64885ac9d22c262bf85ad852bace942a485adb908f2cc292b58a2a6a4595e035afe4885ad4922cbd)
(pk 7 12 0x4789d89a837966ab9be30628a6fc26a3ba2e3595e0af22c11a55cb311c2ec63b4e12208b15e9daba15e31d576fc2ae57458cd4aee578ab83bd775ac6493a057ad6779222786f8bb95e18e4d84d41bc9d37c1acaf2cc794f41495dcaf0ba9495acf548422c6484594a0a531c5acd33bc11a5083c94a07715d23c2762babb91e2391a6495e668a6876830a50859ca131caf5ad4513b58d2f))
(br 13
(pk 7 10 0x17e06528455cbf0f54849b14d0ef0792bccd31c13623ccd0274af56cab08f2fd7703f0bf5dc97957058c8b23c1369e9be9d9da14d06fa2eb1aae14d55c534a4ac657831d4d19a1712653d25e7a86e4af4ecc902bda1514514f505dc55da14c55d4f455c55c29245942295452fd35)
(br 24
(pk 7 11 0x27a2422421491bcb36a5750908da0df1bc9d0bf13b17555cdf06f93a5283bcd316306f1753d46b37c0ea3598e508f24d855c9d0639422f53516d32419a6385395e5291e0559ea4ec0de358a497e3493a0f548466837c2b9660de628f2528d0898a9216b4f43b4795145acadaea14958d7105ad45674a486fa76ae9424587a8655a15346e44f5e952428ad28de8a4a8ab1890aaeb8835257842c3591650a7a48414e6988f16b2bccd5748d)
(pk 7 10 0x978359ea4ec2ee13d6141ac7d514af5243b44d4514f559c5256b5341eaa282ce7aa9a8b83bc579eac18e9830a57a427783349095e26619ae991ecf89a828aceba65797ebbab6342050ba63d2d4aee2d6166bba8ace87043259d5dc0d6509775ad490cd02cc509169e9be1775acaf4ed5d0d096b2422fe85bae27a32a45c5b56b76c37c6549e95e9db7e0773aee98ef05e9362bcbf5dd57))))
(br 211
(br 35
(pk 6 10 0x6b4a18aea9a0a14f4126a2806b2848b5c53d54c2d6a2933534f501167ad75515530498698bb1dd772da648bb8a12661662a652854c8b285453b43bc306988d32fd6b5241be9e85acdf5753b)
(pk 7 12 0x13154c2ba5b4936ac4f45d55314d14d294136ad84589b54c6f754116508c91212947718506146f54c6155b685ab3d44c430a9896d27407d31c1263c87d22d450b196b22d3128422c5d858c9b3242fced05153d1bc4c46997e49b5e0a522c22c9e9362625b5ab37c1be598668bb29c1f454c8b1da508c2845a5e0cca51dd4915d0c937d3b))
(pk 6 9 0x2ea7a93b011650ae2242ba9ea4ed531211333d54d0bb8b59165f82cd6b59c30a04986b54d714f4a13d413559d714ed45)))))
(br 105
(br 139
(pk 6 8 0x15315726a0c71d4bf67c17ed58ab8ee2dea9aea0b39561672ba628de3b847d6718b11f1ab1e4c72fc4b2bc3bc12e55d6d5142c60964d97e09657ad60af2cc2bc778214291dc9b324cd)
(br 133
(pk 7 9 0x2ea37b42ae8534575532fcbd04f55d06389633e5d53515d15d366218dea2af6578a28b6a660be0a12f4bf04b2bd6b08f84f48d112ab94e6499a0a751458d670a294d4cc2bc6494e6681d41663b932bd85782555729d3f4f4f5)
(pk 7 11 0x16215d26458c9e8509369897e15e1de0b34f466a920bb0d6bd95ea286693d0cd52531090a926544845257123422c4481bcef15ecd8b8b7e9e9ea2ea4c4514f51310ef1be7ab7aa988f84aaea1669e82ba9e932578ae93d4c41de171265454f45c4a4a427a856d8f11f29ccd5dcab)))
(br 99
(br 122
(pk 7 11 0x28658d17034ea2aea33458a2e5985b4126cfad6a6826c26c57916a182bc6f2cc5d41625791629c93514136a184d8af2cd570bf8b8a5e6e49314d112136ab866b1a162ee54cb8854d7513ea481e5531160f229c931674d41754c52f09b3bc176338cf8448fa3cb8e09f1269e9432bd6b514ab)
(br 102
(pk 7 11 0x2bc6b2fca52cc4f822c2bc5e9360af26cc910c14326d1f14c2ae28a116b68a6b062594a59a160c9ad650caf17b0ed17b2947917b0792e209f1f4514795d4514af5aca115d15d5b4c9524574306b584d84f8e8af6b5a7eb694547cab)
(br 152
(pk 6 10 0x5d42ac2c6509265f85dd494bc2d62d6498284bd8935758313d50cab0b591606f574b30b524d0b2bc54ca48b590b5d442c27d574f427c0da60d6b2a60852cd7b2ac356ae88f9662a658c9342cbf17516b2a6a29634bc9b)
(pk 7 10 0x67cab0a9a5e2c62ad1f14c4bc35650aee12f17ecfac6498b39660ae8ce2ba1f4792ac2cca9876b3e30a54d2f29428658d9f09e926ae92a1172a60fa4aaea13e1be85a7aab850d1716316345cbf1714bd1f26c6ac22d9308fa862cd7b06b27caf))))
(br 111
(br 157
(pk 5 8 0x558ab966b682cda95742cc67d451630c50c7896294b359d6d2c458c4f8b5957135574574ab2cd3d)
(pk 7 12 0x10b26c27c5bd5304c8d6579661760b190ab396621625c67c5ac176e6ae2baaae0599631dd1747c9b045d7b50caf2c426c525530af42c15d2ea2182858f22c9b15e8b97e15e54c2bcab21608526ca9857a165fa6215704d962a2811d931ac5244d5576d498966136a988f8a6ac62860851bc55c514c18de4d96658a2e059ae2b5826cb32c454d212acf5))
(pk 5 7 0x999170a6a6654c06f26d5324d310f527e04897a988f525c63c4589f045c6b50d7b2bcab)))))
(br 100
(br 117
(br 97
(br 157
(pk 5 6 0x11e15eb882cd3d5b44bc6f4f50b36045fc37da75b5630cd18a09f2d46a5353a55d)
(pk 7 11 0x1532c6529d204794a669661be32a4f82945a91e0bb3a418c5d99a4faeeab8a9814a23aee4bc0c711ca53bc16a748534c503694a2d4e9605eb1d42eead827ce904796a9eaae14a2cd496a4930aba862aea68b18be2b65742ea0baba6adaf623aee10614a5497e0ab8adaee47a9a628ea5784b8dfa9a13e1246696619a06d6a42d5712da302a6866866aeea4ac60cf89258812c9f3355723cf5))
(pk 7 11 0x1751335dc1951acb355c27aab90a1753345f8ba8cd5dc08546cb31852fd812f427a2361989e99a599ea09097a0de2ba7798e3a86bc6141acb50c1b1e1983c8ca8aa4b9664f8ae8d33bd9324c2cc16a59ac6050c8f5dd3d5c432ab1816a59a7aabada0fa19a13e9e96a0bdb36346bbb5215e0af2cc6f14927cb53a40af5dce93155d4ec54c37a7a84ecb56046054d58d2f))
(br 102
(pk 7 13 0xa308509f15d2acb55dc2ac27c5590a08910a4d8214ab2ccb53b408f1663b96a09f15314a14a1572ecb7aeabba9215d2ed3b1dc16a2946b2bce930c0bba925285ad4d27cbb0a51773d417755ca508d3d4bb06fc2ecadaee478bf14937e41af62ba176ab93e57986778535170a718614305726d170a490261aee2ae2f6112ae95e2865e8eaba823c23d6d4cc4cd0b0a691a1ad1495b4ad204c33d4d3)
(br 122
(pk 5 7 0x18626626a2da99a1614d2042bd7b30d670479120409365585985995e859320af1de2357b30d3d)
(br 157
(pk 7 11 0x2865295eb896304f97608119d27d9526a3521811f49f2d4af57426c26a4f98618616a4dac60a19d24d8619954f57108586285a9624f4c355c2b634ec198642d635b421615a3149f28c0f22046f0a9b2a27ce919505ab028589f4f49b0604ca88626d3d1d232a26d3500f2378825184f82bc81654e9314c3574df)
(pk 6 8 0x29a09d4f4b513d16a0b54f5a924c654a6aae13d60430274b4a2ba35ec2b52a4859cad17b1212cea698a090bea5a8b3a9a52450ca6850c6fd4d605cf167059d7b535576e4af37d6d)))))
(br 105
(br 97
(br 156
(pk 6 9 0x514af03cb0a7a82bd5d0f5167574693145bc575772f42ce7a82cec2a9ab687a837d6718aa28b1859d575155d684810b697a28a5b45e45e59d2ae5745e4ae8abb66e7aee7792628a57535)
(br 189
(pk 7 11 0x5740ad1dcc555c5e867caf37e2ae055d5d6fcaf5350b0adb5628a2eaab9de33a2eaab8ce9572c6a28aba8657aee292074a8ab8aae29261459da153459c33437eb3b56a6829d6352428a6f8a6a2e13d23c77aeeab836d990217155c2bc2925197e5ea6a1493825e8a482dadf936ab856846a92459be1ea0bd13118ecd87e1454cc2ec9987ed3853aeea4829d7755cef08d06394e1ad9b10b1bc5145744f56d55dbf031d0b1bd772bd6b)
(br 211
(br 24
(pk 6 8 0x5e85256318554c2ba4785ea42d090228a11e2fc28654cef1532fd81314930bf0a11626f8514514589becf85083d4a122c53a421f8314e91490b1514bf24d6b)
(pk 7 10 0x5c42f2a2aea77aa615a2a6484bd14329a24214d56c535535d4f52045142b6bb8a28ba9d2a99de2a6163534bd2fc93684266f987a85f942a985e8779061456fc1eaa2a16458a483d4ad13628a266a4896e085e82c4ef20c2b65f916a9bfe1f85884595a0bd284c71d30a2962458a49532f4bf24d6b))
(pk 7 11 0x17a28a5d4ef54c1a456ca995a29a5e854c15aa9ae23a858ca9a9a5e92628a1ea65575205a10bba8a9a82f4ad2ee1622660a122c418d67784cc8b2fc1165f834a9210615a3a9ea1de16322cbf2f5ff0fc2c4292b19532f42c422cad05d5536742f54975c74c29250a8abb9de498a6849a8a50c67d6306395a0a11d4b10339421451d4ad2053d2bd6b))))
(br 133
(pk 7 11 0xa988b95e063c5f59d4502fa8a5d55311f15e629ea08f8be1ea3f8af204cd00d653826535284851351d4c70c502158528429a63c77314df02858f58c2da44aae5390205ada919c891a91931ad27ac7ac6c292a0be2ae2ae3f8af5ac29a14d45c775b4112e0855c6d5c5451175d481334b109aaa608b3149aa9a2bc26227e5faea668ba81fd5329a5188f85dd6d4cccd3d4bd)
(pk 7 9 0x5acab8abaa6ba8b58c2824db147d631711775e444aaecf8ce8b1b0a5345c459c59d9b2042aeb38def683529a86156f63d674e45b4205670b3aae378469264495e05ad491ab535775d43bc1422f85dd573bd8f03f8da18f3147d47d5715156d1715d4812c4cd)))
(br 111
(br 97
(br 157
(br 174
(pk 6 9 0x1dc8108d5ace90548b51ac6fc62da706b1525a9da9e87482f6cea7a17b272b398a37833ad39462b606b2ccb54f4ed73c0e29027498a05db4e3165aa7a76b4607968416b4f5312d535)
(pk 7 11 0x4d4b596a15215276ac613d0bb2a6b393ea28166b596a02d5a950ce909f59d57022d6375c85870ce909a8bb70d672a6df8b18694e92aedfaf635a2ce5ad3d16b21626a68cbb3a49f51571085ace062a161830fcb159dd70705a758c1456fc6f0a2b7edcace1632d53d3b406fda72a45a9da9e8ab8df983294b15ad6d))
(br 122
(pk 7 12 0x5242c545185162a68a4858963534a50b88b8af6a2a6a2922da535390a6b422924f4a6beab1b060baa8a5192102425491617522c6928c534988f262859c6f0ae2e25d42ea3c98ad09022722c630ab3a9a242ba94a4d55317508d4f42e29e8c0985534605531bf0409424d86f55c22c614d88c2b720a926c45b4e2385d5d11852e2dfaf6a296204693630a5b4ad5242345ec4584683a9a722c6f2c53d4856b)
(br 87
(pk 7 11 0x16d04f89e84fa9ac18dec0858cab852a2e628a4b061850c5515bf0b6aae1d2a293e035aae15210274a8a4f88608b12c242c08ea15a2fc27ca298a2181222598a13e244b514504f4a9514752b46b1bd6b6e45347149c945085aae216d9a9a5280a14f46f58c59c0deabaf6a2ad6588c085acb505d9bf4f46fdc355d311572d62e237a6c4352508d494ac2b3a604b151535)
(br 80
(br 192
(pk 7 12 0x106b5822d452c41451634f4752a4ed0b18da28a54cb191652842cc193d22eb182a427aae8ea28a528c19453b55319558c08b514b187eb5b4e238ae826ab5a7a2d65d55d4c4292c28ca8549da9eac65a842d6b2a655c3b442d6b514514ab89a957056ba6a2ad6358ab8a9845ad6a29d24849f)
(pk 7 9 0x29429aa98eb93d5ad8558c26a0d3ae29e869cb7b7aba9daa9854c294e91f45d42ea76a7a14a7487eb5a8a14d32ab184f45daea27aa9a622e21845480fab599727c431a110b1956fc5749aa72748bc82ead4bceb89392c45551557))
(pk 7 10 0x2160b8a8a15d6d56d5adbf14529a28a534a526a8b8b6a721315d4548c527c51428ad0a9a1d20a2ae223962528bda6a29a0c56cca50294e90d7af6588aaa2875d6758d0b2a63b89a85153504595a059952a2a7a76aa616b51408b5ad454d42d69a97614a2fca91a549)))))
(br 133
(pk 7 11 0xa28568a9a625f8a985c557153142b5830a5c56347c146cf942c798a10a35a50c5198a57826c59d8f5c451409b1b5ad63d6d4ecb10a3047c8b14658a8a2a618e2a5452fc27c5f8a695305dace15e74ac64582423b8b1898aa6378ba2c6276348b18a996375c7718c58c22ccf8b6a76276748d228a484a114c9b0b1a8a24257859d6d4eca3314a5)
(pk 6 9 0x35aa68a68c7176ab828d9f15314658cf50459360b18de2c62bc6363ca331422ca985d49b2ccbf514156a98758758a32149f054d3b28c4f98a14a1364c4ab2fced)))
(br 102
(br 118
(br 97
(pk 7 11 0x2fc692761754bc538bf2f411658d2f0692fca11530a75dc1bf22ca10a12f4bf13b16a4e52f14d0b3976a28a988b5745d42da4e4a5534bd05daea17632ea9a8aa4811a5db5e14237eb6b861af2ec3ac0ccbb74d7706b54d5727c670b1a9a17a2eaa4806394ab6a9a5e8aea92d5b061430b6b56a697a163294674b7aea14a2c650a8aa485f86389f67c2f2654c0b3e0a13acbf535575dc2ae2e2aeb4a28a1a726d5d58c58d2f4ec8f)
(pk 6 11 0x15c11f58c6911f15ca3058c690b197e2b9465e85dca327c166a491f1531452148f8f2558b782f4bf58c0852ee1455c4ba8b890a4b96608500fc9b1aca15145d5570bd08b2855d2fd5327ceb))
(br 97
(br 82
(br 116
(pk 6 7 0x858bb1dd4505d8ee1065f8ab93eba8488a4af2102b88bca9a1575c40ae2ed57525755dc25c062a4946098b9aba97a08b1ac7904791611612e408458ee2b84081f8ad1dcbb2849b)
(pk 7 9 0x1630970ce179420b30472846727c2f4535772fc0c51a41b4a111c1a428ace942638ab820469284b123c18e5dd491770bdaee242b5a92b685b54918148432abb85dcbb15e2d654c6727d575342f2368b895e0af45c23c5c5755dc5dc5785ac672ec9f55c23c5ada504faa60eb1e5775e549514ef))
(br 64
(pk 7 10 0x1532c67a84782feddaaebda8a0a69627a8dc8bb8bba72ab9deb685ed450a6a2e5dc5aaaeba827d531671634ec59d575144ec1a42ed3b27c5784fa8aae8ae85355d2f456ca98ee82eeadaf6d6a8a7a8515170ef5dc176bb9312e24faaebab4225e0c50639165688e57855cc517528431418e3595a5793e13615e4bcd390618e22c5dcaf11c4cc5d8339772bc9f3bd6b)
(pk 5 8 0x5ec2eaa497727c908ba97711a1422b48b3d41d4468a297501d5450fcc722ce909b029c835ecaf1164cc4b)))
(pk 5 10 0xba9021530af12ca316b2ec2d655c5340ad294a115ea28c65d9627790b)))
(pk 7 11 0x17111649b0208f17126a50af6aba8a0b890229a9aaae3a855c9c86556315eb5a8a568154a10612d69881535355d4c5352f4195149614a120c4585788b4c455c5244bd6b58c1d4116ae932989262ae0b58e2d481991c5572655d4c5352d4c3))))))))
(br 117
(br 115
(br 174
(pk 7 11 0x768910b32d4578126bf8d5aa6ab868d7f19560d3f05d0126bf8dea38c184d96a9f98a4aaea1572621669f96a0d32bc6581f4af0af1811f4b52ccc94f454c314c0862aeea3a421521fcbd8a9aae17b51c3245dd4760caf1330eab2ac183258326c1dacab469f8a9868ced4fc2d4998bfaa64d54722cbf)
(br 171
(pk 7 11 0xc596d1eca91712da998a6834c9c892b69620c35dc15e648d30cb4ed6d4f40812d425c091765cd2d4b36cc2f64080baea9665ab2a316d18658a9051ca93155308f0c5196e682a53d74c68474d810d9b02e6aa67685c4549863162fef5aa6ca8ca9313161af4d46bd3d23c27d5368c7502e240b66618c5aa627a6cc68474d8154c196d98c089b54dcd3b45fccb98b2e217f51c5fc9354d950bf98656c2fe6194e0b531427ccb24da328575)
(pk 7 12 0x4cc0bf30dc326645899897a8a1ea062a42c7a661624f5455b451c618c794737c07d32c5fcc30204a151cdf2c428e102768ba1420fe08b51cdf2c4cb315455d5530255753141746dc6182a40a151d5322d7537ccb2c433e6186193d18f17731ecc962b686192f014cc51964996233e5eaf29c832d7913d5d43066592614522cd34fc27e6986185e48367cbf4cd5b)))
(br 97
(br 171
(br 186
(pk 7 10 0x32c5ec6597e0bf4f419973d6f05a8a94f4bf7342f6a4856c76a92d583b5dd05ab529aa7aaeba60a14f4bf865aded185f8578bf654284549be1955fd7b0bf8de17e5e85f8bf9bee68334664438de6285fa62ca9960bf4f427a5f8284cb27c6fb9a2920cd2853d2b6aeba6a3819aca9421bedc873c973a468c39edcb16e985f8524df2840f65f99a5a828e4b99a0bf8de4986bd7f51ca132d53)
(pk 7 10 0x3b417e65a3634c5341394cda95b4332b691b1a666834d5d0c55b408f70415e62ada3daee5fb3e2f634c2bd450adaee1be75c2bc9f515710bb8bdb56d48a127616a8d8509a6ae9d21352362d4655475bc6546548d8b79a6d1aee079334ad810266b6619a7696a162a2ada054a8abd8ce96f17ebb8bb99946c2ee508285455ecd35753d))
(br 169
(pk 7 11 0x18557404598a3755d0bf515a75b40635e4d59be28ae78c5b5eba84e8574a16643025f8999470ae97532c6f051c4f0cb1bdeb27c9746d7f0871752f4142142a38de7a8515794e42ea5082f475076a7a302ba9423785e97e5a85182eaa38b250821d830870ba89eb2a27a98a36518ea2362920875fd4739eba942378d6866aea13d1d42ca621da17518d47284bf32d6f)
(br 173
(pk 7 10 0x1470519de28a6f9ea2ba9d80e92bdab0388bd3a575574b503157551c51cd585f851d21314af0cf8cfba6a386dcb79462fd775d55d0df070caf5fdab0af5bd4532c276bf8b784ed6d6645f8478d596f1bcaf16f049af2ce857824c77093314ef3d4d35dd39)
(pk 7 11 0x67c17e3b59f2660cd6b462cbf84099abaa8aa382fcd32761315fc74d7728a1da1929a89aa8ace83b5750284b53b5775256f046d815fc9a85257b0cd27c6bc1812854974ccb5d46045d45d40b4912d4a102fed5aea4598a2de2fd7726a7684c84098a34c17ebf8d313d09f3a4af6ad4551d5d))))
(br 118
(pk 7 11 0x5742b69f81965096a4d55d60c5741492845bd1b5758328c2de05e99a4f81ed9f55d6d027c45afe9faba5fa6618a27a27eae96614525cab89faba65a760c7272ada5e12f1fc6f85d45d58f3342ae3598e37c19a599964f86596f1be28a9780aa6484299a5986686697a6593e4b84ecb309d98a6f827d1b17f0bd27d750498aea625bcb54f4cb1bc5e4b68b691617a22c9aaea28a978e78c7063c8b335330cc8ce96d6ad7555c9f2fd53)
(pk 7 10 0x2d55b09f13d2ea1be17e17eb6a66d9aae13f2f249ab619613e9983a83aaee18b605357d41a6bbab6aea8e0b32e227ab6aae0aba7a9a85986f5dc9faba9d82de2fe27d955d455c5c56f13e8d96a0b6a92ba8b88c5aeaab9be26a53448416690b261a666ada99818ac0bd6334654b68aa19d32c1d4d1b028d83156d0cd3bcd357553))))
(br 122
(br 115
(br 171
(pk 7 9 0x32a07534d3d23d77167069ace9aae215e64c1fc17ad498f125210c31a6316caa7a0d4b560b37ad992c5675b41716cd1713d366102a3b2a0359be6a84c5470815ecc30ca9860ad204df34ca119509f0579926184f5b3654b159d75)
(pk 7 11 0x4cc9ea8e26645847d21043aea1860a490251d935d52137c4853354c5e4142619be1be9c8bc831467d792c4cb06faea69a7e18699ab618a28a598908a3a8a6181754503797a9c8439160478514811ad7b2bcc334c2f219f63d6d4e418a1fcd311f64c2765983597b30c1426195e0c35fca9aea58a8a6f81bea296608722c2cc2ccaf37cd34fd67))
(br 106
(br 182
(pk 7 10 0x14929a030db921d535bc079314ab14928e698a38a732c274166528f261aea0b337c34c0c329cd33bccd4cc46c5c59f13d196286b8b3223e524ce82bccb56d7555c0c532c910699321860991bcb365c1bd7056b2f23cace0995ad3d0d31126685785d4b337c5acc72c545)
(br 186
(br 162
(pk 6 9 0x54c911535242cc2c42929ea7e45ad60a992a8b8a99260832869ead66385096b0a4a7a539a60af17b155850932d6b89860cb94262825cb32c4df)
(pk 7 11 0x32c67cc717b15b67c8b17b1a616b67ca130c5ac28e6596b67d4905098652427a578d30d33bc12e6181a630d472acaf59d4d16f09f30d5346c14759cadaf237c29a438a6b2a28e33eb89494f56b4fc3526656b0638b35251704d9662e26193e061a8e54cdf1a90c34f4a9ad6e984f56b0b316b34d7711713d32eb5b2abd8b88378af30c26c30caf08734d6b32d57))
(pk 7 11 0x27eb3af61215ad4912f0d32f63421866fa2e1be1be698af02bded6857b5ad67514484ad827eb3af6a685acb31862644bc6ac685d53ca6746a431c54cb17041664cb42f6acec280917356b33549515790b3a6a0a9a36b7867ca4ad69fa7a27e0b5ade69aa616b335571ab1b16b418e5086384ecb337cb16f56751571)))
(br 105
(br 97
(pk 7 11 0x171604b785e4a119aa28538df09e93a11a4195e04099aa389ead6a68a2878d7726aa385e5475bc14226a47a8e6f8bb8374ab2422ea5b54551caf59c29adf83666748f0752bcc94f46542045dd952bc08f205753bccd01acaf5ac2bcbaa8e90aaebd8b38568935e41575ddb35b539)
(pk 6 8 0x56c19aad837acea29330cfa7e26408715eeba7eb58a6a665e8234af13f5e42cc1ac604892bd3d0cd0cd2cc1de4fd6b53427a0b34f56b42d5729c54c23cab10b14d15362dbd0ab5ed6d4ccc9))
(br 111
(pk 7 13 0x22d750a28de294a318e2f62625357501dca55b418e52af29c8a68358235472de57a8a3325c55714d08b2b409b0863325a94259c8155d7521c56cb787156d06394abcace2de998cf8af0815d54528c2a6b694d050d6d59c294a6aeaab8c28b697167c2de3782056d5ecaf040a9a2b453422dad0a3051ace379963eaeaa296229210222d7515b167116a98525575ad6d484c3)
(pk 7 10 0x518c90ab8f222c5bc14718ebdad6ab95e6189f8ab04e93f1f4cb13316755c1675b4810b68cb2049718eb7859d450b591625d330b395a16d2749755c9f090ad614506b5b4ab59c4d45c56718eb78a68b3a8e031956bd9168d89e827d3d17b1dd8105309f45c9713d09f5ac6f55caf30cdd)))))
(br 152
(br 115
(pk 7 10 0x2fcdf010ec7aa645a66b68a38c3010256996438102629a6cf9be06fa3eba81962bcd351d454fd670cf8cfa6ab384ec5d53559cdf0d34cc16a136598d098a1065d4cb09318a57b069faba19527a6984f46649f9da15e9aafe15e0af4f4d35dd5d069857a769e8575a119518f6fd9959d6d1491a96ac1be6189e9a6d1837c61865b569a8196d0a7a342ceb46ae86cc26a6f851cdf6ccc32d42d4618bf0810b34d48732d955d557)
(br 106
(br 174
(pk 7 12 0x4ecaf0baaae2769fb4615e2aed1834d5715ebb8535451532f44fca989e8af5dd9d13d15e54d571bda11772ea06f34c5bc3c2bd8935dcaf4f45140599869eaf60af3529eaeacb86a42bc69aee9e8ceaea49aae0d35dc2eeccb3e5d5495ac1666f85a86685384b9429e93e2ee0a130c21c1c41d44f30c9127ccb46c4fc67d4917b4ec8b3b437c4586182dece93b6c46b0c324caf0baaae16f6740ef24d9d55d3d05ea1655d6734d35)
(pk 7 11 0xa2a7a3720df47c5ac21ced32d4559c2cea682fc910b2054db91bb674cd5ad495157908d9495ac16f30d4511b0af37d8f0d328a8face010e5ec955ac6f9a6a3834da319551c74cca81a4af4f56b30d575d45d42ee558c30c31495ad755341a12fcc354c19f5248b1a129266a66049ad657826437d6b34c2ce52859d7b264af2cc186bd8699962fe133335535248b514112698bd051da5334baa921e559c2de334c346d9955d6d))
(br 97
(br 111
(pk 6 9 0x51c5acb78b7aba0bfb563a84f8548d213551c81284152a397eabaea03569ab62bda7615ea28b786656d2d635aaeb381d5750b595ea289d85fc6b0af51c0de5793eab98a17b5d4458c295e528574af2d4e9)
(pk 7 10 0x13a3564f557055cb7a7a5a828cc527d1b08b11b29415eb5aba2de12eab84097a0815dcaf5d422c33aab95e7784f8b697f22c0c0afea982ce6598aa695727d1b3b4cd18116f5142baa485adb355c15e4082bc812b5450ae97e9a86854d28e1476b5810ccaea5742059555cc55ecd3))
(pk 7 11 0x135574a31332fc47ca689997e529be16f0a4adebbaba23eb382eab5a9213559c2f65fa66a697a6984eca30871665f8314ad0a9a362762eea3ace5184fd851775142cc3f89f89e5aa7a1161beae89eaae4d8b784fd4759c5748db0627e55c9309fa8a177574b5177276b39661475bc5351b28c8708dada10e27e55aba027d5724454c2cd572056d09f9560b62045093eae98a11619f5e53f514cd32ced))))
(br 157
(br 174
(pk 7 13 0x30d7b18b6641393158b16760c06856d0ce9ba33a9ab52b3986bd8342b6acec1b5601bc1351bc6b3b4ce986bdace459be070d9d60d6710b0ef8e2c183586f8f2b86c18598d89451af674c36ad671a1326a3af60dd0de13d60419d4f5cf5edc330c56c748354cb4f59355caf0dd066b260cb335835c53f)
(pk 7 11 0x2f661839c6195e9eaae1670b317b30c17b30ce9664df05ecc33a4b3861b9a1670b33a4c9186ca95eab82166193f59c1be5786fa7eaba8ab881a96fc684af37d450c319515e1990d56acb3070d7b6fcc337d670659da1864e86cd992bd3d55d6d))
(br 162
(br 97
(br 87
(br 189
(pk 7 11 0x2ee37e2eabca8e0d79028b84084d49c9d2bfb2aab8a39850ba94737c6142dadfb42a6a2e135764c2b2a14a1e12eadca8ebcace1dd5dc4f45dd671bc19d0d56a5a159d350f2b021856ac17974d9f6054d0342508e29eaaea3aba1060d6142418712044d435e9e8d7b5213d6859d302ae8bf86693d29d4978428eb399d06ea7a14a614e9525bd15733a2ae06f47d745775253d5d56b)
(pk 6 10 0xe7a8e5240831d46fc5fc6f1ac2fe438e905fca118a748de21b86ab86f84d4575d35bd9d1770b78d0aee69abaaba7232a2d6e1851dab0810dd1bdc35bc2fc22c5198a0468863783a94622cb137ccb))
(br 105
(pk 6 12 0x8d0e72c41beb585bcb151ca10b585f8df51d5d0ca9620d0aba408bf04b9026f9422ce2b44f4b38de1352c4df1dd571350e90bf2856b5242b428e56825d572ce589be73af62ce15a0a14d45dc59d7b6855d55d39)
(br 186
(pk 7 10 0xa499606a8de5ed4931c3a474dab0e914d284bfaf61aa152bf8bf17f0ed6ac33e6a8aa1d20438fa509aa2193e0d193ed78ed85fb6668d7f5ec9755c21c4f85bd5325c5245c44d5a955c55c2e2ab92e58af60bf12e26a51c33ab3902519960a11d24b8bf89732d5710c2d6a48e713e1492841462c45751ccb051a8e0dca8eb39ce5257b22cdf)
(pk 7 9 0x13e39c5c427237859c4327dc30b3ababdaae142085ace3b46f32ca30a98de5ec37e5c46bd5d5ed5731c2b630a6e56739c5fd49074afe2e273a6609e8c29d2a4ad60bfa8e73acebd8b3804f99ad6afe4b839d5d05fababf95b67d336ac8b))))
(br 87
(br 115
(pk 6 9 0x2ea9aaae24c4f4574d98aea6a35af6599aa2ae50c59c59c9515d1e4574ca9025998a16745cae8ca8ab9624081bd5715d13c55c6b04a88113235ace598b3859d852c4314b34e4d3)
(br 106
(pk 7 11 0xa18b308bade0d6a18379666382c49902eeb7b3aae92a3c25745753506b15d18c5746f5ad0b15d2ce0ab97e2598e2ce0de334a70b39714d461459cdd0a15e5471670c5574311e47745cd30c71664f84584f88b5ac42cd3010e334a129d0b2cccb)
(pk 7 10 0x2fcdf0cd0810c0942bdad60de0d64e58b04099ab6aae10e06f6148d05d48951c2ac6a4272c29326ea6a3b812e6f8ee32a50902b39a602c56f28c14a5198a2fcdf11719a081302b5824c890a137d5b1350c512a4e45109aaea6048955cb134d0b)))
(br 77
(br 105
(pk 7 9 0x15323e1122f6baaae1be2ae292b797e15d2fc9311f08f57447c37c47c6f5bd5315d1beb59561532fc2ae588b896d2d65fb3e06f17ed582e8ee2ae5bd535d51735412a4f4b30408d632cad1530a9a2e4a854c569be0b337d8f3a4c5067c5d46f63d7911f45c2aea98a99570a721c12d9f63c55c6c55b4d4df2c4e7)
(br 159
(pk 6 9 0x32663863b3e4bc5c4a18ae8b5a862ae2f2508cf95d64c9335464ccb055cc53a42aea1aea6fa16059aea6f95b193574e7)
(pk 7 10 0x738ed0ed28ccb017ea9aba1668b9aa09f32ced31c0ed5256b0ed2a6b88bd93d0a4ad631eadb3eb6845c8598ed591617b17b31465aae09f18a2a6166628b8855d6d524a5334ed04993e2fe2aea9a2e14a76850d9f22c286858a9a5e28629255d5345c97354c704b98a08139ce91850d54d43f85ecc525cb115b0ad0d5285530a98ea0e713e59942ab839d5b11f15aa9b26218a98a9afe14616b45d4367c2945f854cb10bf524d51448b37d75)))
(pk 7 11 0x9f842d1f0a321c8b3142ccbf12f15742c524a30156cf9aa3caee6385ad4914622e1491171e4b30ed28d755dc4fc29c574c71166a8638a30204ab28d7715703f9669f90e7699615d0fe47c8113317117121c69c55d711fd6b13320427243a2e5888593308f92e55d170a70a4a2e14229235833e8baeeae90e5fad617e2ae2ba254a11624384785ed1747cab51cd534ccd))))
(br 102
(br 182
(br 105
(pk 7 11 0xa482bc8955c2bad097a1576ccc304e5172c44ccc9214204266ab94d08f9362a629a4e55720415657a8e8b96214e1de3b93903b8f211e4095e6198a1534cc2c4524a704cc871864d81a49129cbf029d57214af5ac59c2f463da967cad88f8cb2ad4711f1331e437a9990a08f8a65985245329c89324d5)
(br 119
(pk 5 7 0x5acb11f4cb35405295e5e9468b8458638b12bc22c164af2fcc3)
(br 97
(pk 7 10 0x79665471021025a88d8772920831952723d8d206b08314c451e4af2944ccab822c9b2f452428eba97ab783140b20b24098a6592e2ae60c3153367c9f0792fced0ab8af2d4266a48578525755ec2bc9f55ca504f8f217a4581f467d4732c0d251c592fd1b244d5)
(pk 7 10 0x166448790b32bd5705595351d1b3542a6ab84b887051b3e18351c8727d1b3b42924f8a30ae96606a966a49575d57715d13d55c45c2926aabad5847d0b15327c8b06aa9215b22408147cb33b4166294d51e5575d49b0294b3149574d52bcc7))))
(br 174
(pk 7 9 0x324af0d52ccc70769466588d89f0a399d314af11b0a388130caf32c0c327d750c91865798e558a3811276946638638f228e0435bc870449a15ec2f661a8ec195e5f89e8605c10ce9aa30d3d030d3d5d5495ac25423cab08f30d4705d117216448538af0a7224d5324d3)
(pk 7 9 0x1ab2cc61845cb31ab30caf0c322e698ad834d6b0c91daab830c324619a6abb2ac0865842cb308f30c42c654c334d575d53d030d330bf9d36556b0c323634d576045ac18622e68cd30c30b5af618645db334db5525575d54d)))
(br 179
(pk 7 12 0xa1831451cbf46c4e451dab34cbd0a38378a395eb782de76aba5345742de379daa3a3628e4e4df6ac5343b547272dc9960d98d63662598a4f428e1473148f67cd314d2ba05e5ab3326e4c53b53937ce70755993b468462d9f5aca1856cc50f0ad6baa9a4e557)
(br 69
(pk 6 9 0x54d7519f2945249e8cb93354d7f018a6eb3e6f86285d57918a558ed5ec18a4f85f9aa29218ac09ba8d8366498a49aabf83541df39cc55ec3b4b52fd9f4cd47)
(pk 7 10 0x2aea68d518e1ba2725898314317b535212bc2c4ab8136d9af6909a62de196a385e851cdf32d5b11b1214cc2d4ceabaa48b885a8d523c14abab3a0df2d46fd7b50d570a1922091524bf03895e2ae46cb11435d4b5069aee1a6ab9430baaae0d324446c46c69896498244ef1e4bf51cc5125a9)))))))))))))))))))))))))
(vacT 126)))
(vacT 131))))
end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst F
  exact useF (by decide) cube hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
