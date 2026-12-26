import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @wholien
-- The progression checker below is adapted from @GusEllerm's #357411.
-- The search tree is new. Each node splits on a cell of a 17-term progression
-- with few possible red cells. At the leaves we propagate both colours in parallel.

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2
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
theorem cube : ClosedP 4 [(129, false), (130, true), (131, true), (141, true), (181, false), (175, true)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(pb 3
(brp 141
(brp 181
(vacF 181)
(brp 175
(up (br 160
(br 108
(br 142
(br 117
(br 183
(pk 5 8 0xc18bf0bf3fc11e2f262c6f6946e8c78ff6b4c31ab2e231ec5862d9558c1ecadae6356177695ef50cb7)
(pk 7 10 0x2dc2dd3f3162f21c55e59504d86f275856fd6906d15311332c7f5d45c4ce8bc83ab3a5c5750bcb2a17f2059d16d33ac58caae2b4b9233a18aa68bb85b85baeed5aea032c9344d7f0ca91e845870ce8e95a5cf0a50cb3fc2ea58c7f16361cb75dca90b6b5635635660d9d2e20d996ecec02fd96305bab65e432a62c815b42dc40867070916cf85b85ba2637ecf844ccb1992dc7f2a427cbd67569215a5))
(br 112
(br 210
(pk 7 10 0x2c60cf58c851635bc366ce854847b66df86a8b690a3a81863cb6610a899162f22f27548f0cebaac1854b1eb18548c685999e898598549a60b31e4152ce91e63b66a59260b918326c5b417ea48a9674855a413ebf96d07f0b36758552d470d5aee33a13aa490a16d214a90c6b0e1495e4322d9b0e3f818e2c9262a4cf03f89331c5dc29aeb98e54b2eb182a42a459059634c30479522ccd35bcb7)
(pk 7 9 0xce8c2a7e1c55343165bada6145b4ceb92b482cccf074c8b1bc6b58d30c37e69a8e1aa17766cd30a90b20b889e4584cb5ac69865bade2da15219e89ad21660b92a4d314d0a123c6c45a54d2e42d2c28378c2942c696663b662da1660355b35a4b37558551d4b))
(br 116
(br 223
(pk 5 8 0x525891b35c40b3294cf5bc6744fc1664db3a615590b311652b1a19e1a60d31f49b74d69)
(br 80
(pk 7 11 0x2940a99feb794b6146d09f39230cb780a533de96754b5c41ab6cc67c2ecc363d710898c499d1f4cf1fc614166d5ae218e2c6152e38a1b56678ff0baea30a2f21775c5cd6ac14a59832267ae2b1b3a0e3aea2debc85d8cf0c730c4fa92fe819ebca922862cd6f1b32922962c6a494ab8b9a186322e3b0a0c352432267ae21c130a3f9715d40ff14a1711247d33cbb07f89f26cc752d9d85da5)
(pk 7 10 0x13e1712a59d0c307f17231d4b0295851b431eda99d5c4a95d43a6cb819eceba61864fab612630c2a44499e16630d6f5d430c2cc3fcc752c5c4644bd2e6027cc356c3f286c7976c68618ce91233e31633ad9af24f8b48b7b0a0a558c2f2b890aceb4a14a11a1862ed716758d8048b)))
(pk 6 8 0x6143165bad20da2857506795b44ca6863850996b1b9207f08b142549962c663a960c594a19e509161162ea2857158d6f))))
(br 182
(br 124
(br 97
(pk 6 9 0x2645a8b194a368b18fa1360d2b2ea6ad204da3e36aea548a686cde72f2535c90a913e16e5aad213633d632ec6c45642a4294bb63d750a196363d8715356d6f)
(pk 7 10 0x27e0bbb1659ade06996aa586d54d2a5690b70cb29469cb30b507456136cb352d8d14b0b717e04d8fa5b99639865d9d05f9b639ac60b19063e966059a964c814d1bc4c8fa2348f2a4d369418f1b57502345907318326cc532c16ab48c7826b3aba99e053b1ae78b2b6a6d97616533d4b03665a91a5d429426cb18fa6596e14a59458c7d0a909958c8d36c08d674a917533a07d674a926ccf69513))
(br 135
(br 117
(pk 6 10 0x3169f88987098362d690295b31fc658628b317a5385984797529cc30d9ae20c36acc1b164f9e2316316d6ade11a3142f2429616b41962dca944c33ad88ce8c1b82584935d418b33a4296eb18b19ad5bda5)
(br 112
(pk 7 10 0x1a69f96f0b909f972172c58498cb1b4a95a416e32ca50ceac62d40a533c6dae218e2e972a5b1a19e152294c711330c23e06f214bca26548c18a698358c1cd1f294cb06191a1616b4591691b4c50b4a3e3d229a5491a3d2161294e514d2a47d2e5a5)
(pk 6 10 0xa186947f1a56ccb31b363c16ec598f58c27c62cb88598bd564cf05eb1a5a456434489196348312da86ab92c7ae203e966e097104996606d2cc58db311cb523c73c5d5a70b30932a4cb29c0dad98c68d25d49f30cf1)))
(br 91
(br 267
(pk 7 10 0x1631fc6cd693160d59d6385692e2e4858cff2ec1c2598bb1ab306362b1b0e2e6adade14a2f2b18a19fe292292b484c8a50f42e4a485c9132a460d6f171362316a681665499eceac63e9c20a6b064d8ceac613c0bf6cd9b042a8e126d5aea58c7f0e3b6658d871ab2c60bc8de4c9616b56f3ada5)
(pk 7 12 0x27eb498b016a2e8be10a3ead25c5c9053963394bb1630e12cc5d8758c6ac6c38b9ab6b785d4c7ab214318e635633fc03d7256917731e0a944c472de2deb18fa708469ad08d44c314468314468e60c3b6669963215ad08d44cbf056d132c6e78ad849b56c386aca55bc473ada50a1aea0b36cd692e214336cad8539aab7847ce52edeb))
(br 69
(br 186
(pk 5 8 0x14324c30c6a82c6678fa44c31ac79865d9e207f1b4eb)
(pk 7 10 0x28e19ea5827cbd0ff6246d1630931fec3859a7e614b5051cb35bce51b319b16f50c66d1f058cff2d59d62436649816a5db3a47cff61c312e08ad8ad8ad96ace9aa08f30c0b56b5c958c186adb665db1eb483ad6f19752c12665833eceb664fcbb0bf1861865d8cf8bb2956f63c5bc5d867d8f33c2942ecbd1e95c59d58c0c369cf11d6186126758d99713845d05c5b57d430c7158f5a424c47c7f5646d2cd8d))
(pk 5 8 0x13f0b35bc1d65a8ce9b13841c2c482a4ff161385b11b4524729aab486a85bc6d3ad75)))))
(br 166
(br 112
(br 177
(pk 6 8 0x34a0cf73418eb9a72c48c585b8c5952ce9495a42dc34aceb1605bb4aa4ad21af316152ceb4ac8b062d233a9c86758319d6445a58b6956519d1ad64431c22cb352d8d)
(pk 7 11 0x679730daad20f9675a50c68df94333c2a44a9a65c831ad6b7e34cc70639261b639966a58c69650f933ab48da831ad6916348d69ab61d794e58b07259d1d56d419d2f23ebaa479520c1b0a6585999e15333c659fe0a98fecb98305c91e07b75437966679b6a5833ecbb1239a635790745d52a41f4634db3e59d4e577))
(br 232
(pk 7 10 0x644678c68634595a536c6440db69591255cd394b91850e519d75539078827dbf4e46962c6742dd8b0a9b3a62d8358ceb01b5d54e46ac755435d42ec31a509261760bb614eab66baae61791794e60162c63433d430c8aa61cb645435d42f2ea8c899d54d395dc6941e2b9b1a0a5b1a0fad2942b282ecc69d55cd7558cff)
(pk 7 10 0x17928658c2f262cc70689e2618ea09b4e450d752c64585d5a530a27262cdd2dcff06d59f4e4272bc98b2b6618c59632dceb06d5795a43aabca7213f2dc16931a4fb7e34b162f2112a18bc9422d22d2a1b161e20cbacaeaa8631a645535dcff0db0db0c5b12316c892ae684e98d3c44e42ec54d39134584bc9393c4ff0bab6a18d5dd790c29e26346d53962ceb7e4b9)))
(br 198
(br 110
(pk 6 10 0x5d44c116619d609914e458619427f818ec593a58ca58675630ff4e424c1864e58b274b1b0e07fb3ab1a96e894a36a36a1d2c7a2631e16e758528294c322c2746d5632dcff5bd95)
(br 78
(br 112
(pk 7 11 0x18b16e0c5b3a5b9aa33a60d630b092a42806f36cb31fc1f26d85c9a61b663cc323c654da81e4399866282c2ea869ab62689f8b50feda9ca30662d852dd6f0b30a104927cb902548f2e430a6d9666985989f32c284698c29261165282b8c59ab24cb331d4b0c5b6a0c31942941a58b315c1047b3a2c2d692a1661422ccb70c5966698cb8d598f23cc33e539)
(br 172
(pk 7 13 0xc30c716f30ca507f9e21b63fd4b70c4e4ba96f01fdb51ca878f927e0f929d1372c36c5bcc30b092a161694295436d4e51af036b6a32d613c5d506a9753c439422ce91fe19689a96c2b8e169754034a1e619e202cc53a1ed39e27597a0a152c32cba8f4ad278b0a0618f2b49393e59d0c1b6a30a116255b53c4734daa720c30bf44cf13541f29c9422c630ab496f6958f)
(br 202
(pk 6 8 0xb79d605bb2e7f8618953c4d50b7ac22720f936634af2d684e4697058b0b19ca1f20f91448d0b70e96b458cf9164c5161255a5)
(pk 7 10 0xf116f1a58b04aa86186272bb9421b62dc4e4c362cff0c28c2b66d282dc166b08e96956971d1304e4bab823681d63fadee684e5791892f472831c31c7f1b4656d43161d27fade18678b0a22630a2549c94236a2dec285bd852558b0e50e56d44a869961615a52e5f911303e59d355c92721d6b08f4b0a2ea2963c5130e50c318e458b73fc0c596e3cade1e961458c8b3c4eb2943c40a13fc52d133a5e91bf0e552c3a4f15e4255392e5d1))))
(br 70
(br 112
(pk 7 10 0x1631fe5a8658bf18f0db6b4c32842a66594a196116116658c59b619633d631cd0cb0a136dab5e4b904a92634cb552c2e46541b67cb16b086d5591592858f0348bb8a519418a52b6a36ad68dabca7209f32c34cb506793627c314c28b21632266788f88f34c952e458c0e662839b0a2c24e5fd6b41265a84986db06b18b490a8997e13924c23cb7836818569255390bc36cd686748f1cd6330da5)
(br 172
(pk 7 10 0x4f8ff1f21363fc34c61adee5850cadb422eeda85847916961452c30d6f72da506d4e1b069c861ade9b819e74b6a1d2c8ac6e38d789c860d615bdb51af30a139585df2542c67882c6d39aa584bb17f4e5b3185061ba6615a516917f39a9cb66adb1e1860c326cbd0142294db19eb1b4a7c87a4bd0c1a7e9c9d619608f14e689860a73443fc952ec4e418617649a724d824cc327cbd3c59d)
(br 202
(pk 6 10 0x1b163c585a5045986788f985849569470454ca1ade36ab487355b5e48b05397650cb73fc18ab09b50c505e98ab08b88896d45b0bc9e20c5a7e5ea72499d60e95c45cdb51b35e563)
(br 92
(pk 7 10 0x296c286784e48b30c95067a968985a8c306790a45ac608b30c18f33db558c12a1852542edeb2d426ccb22cff3c436a42858c7f14a0d362ccf94eb79390f12724f8b18749e216eb782721ccc52dc45029c9316e6283a4f161430c4e4b704294ae68196b09e2c283a2c91614e21424c8b0850c54e4b72f4eb)
(pk 7 11 0xc5827e9c9d6b285bc2dcff66452de96141e426e61b162720c367c4e5b31dc67d61062d6f5cc5b3fc52d130bcb12b189c87909c94e26e618b796ec585d8c3b160e199e61874942cf89c850b3e2de16ea1b162d9fe0678b6a5a260c33c417130cf13a563744a5)))))
(pk 7 11 0x294bb0bb3e40a1b1252a1e033c8b43ca5674f11892ca312225b507496f7e5912e452c2c66789f98e2724281264599e529d21264e4699e217658c58c1324da1e788698c79762ea675633e4c35642b26788b0bb0428da912ac826c594b352c6f33d0f02dccf1865d94b3e4116244c33c5131bf2c60fe29c930429661666d83149329c2865387886d4ce85a429664fa1e2c61223169f8488625b5295635bc1fc5c81fc4d13648862d3f24d392dceb))))
(br 110
(br 202
(pk 6 8 0x19e2dc65ad25d413f63dcd724392ba84d8a50629362ea5296e2ea74a265d85d58f0459861a61a631ed68fa294b73ac58c2c65f8529864586189d17558cb73fd6f)
(pk 7 11 0x5bc13a7f82ed37067976c7a263323a432c1cd73735635d42649c86c4b727217e2dcff3941feb785bd37665850a51390679265489c830c7d2849d3fc19e4986598f6cc1f4b8b9218333c2ddb30cf4dcbb2968982ec4eb5a3325c5cd030cbb7249cb3a0bf09b30c3f0a10619d61527fa723d824ca9174910c517173419e5d9390ff52d9d295635d5d1))
(br 206
(br 78
(pk 7 9 0x3fc5259505a9aa2b675832c8b3fc56d591130ac9661b6c59c2a5ad22262a47a439ab211356416a306bf89218e6a9c2a5b4a0cb3c452ca101cceb1c144c32c614ff1dca56941865eb2a30a0ff1dc2266dafe508c28c19693ac3825e5851fda556575)
(br 70
(pk 7 10 0x4e41863ad392d433c6186191227275b4a0ff1ad0e7b5ab19d69cb2a2720854e458c89839986d2942095764215690d352c255392d4e105a87fa92ca83fcf1034cb53854b664296654a70e91142ed8f0a585db1eac8122154d53c5957541d63fcf11c25aad237e3161fb1c367d5b26c30d1f56417aac834cb53854b69585)
(pk 6 9 0x21e31d7503c47d5d59503e5835d559052c7d2b2d282940de4d99e8785dcc33c434a548529592ecf95d5130d2aca09f2ee788d2a72ba8b4887aeaac82d4b48b8aea788c58d6ac65d539654eb)))
(br 214
(pk 7 11 0x74aca18b1d2b297216f1fcd78b796562c3c49c80fad29393a43c58573c6946945d45a9e237e63d3922c5a4b78c5a725bac2ca9d616a0fa17242852a96d28428f11d20cf3e54b5d51308fb1214b1d63fd8b3c4b488987fade2c2316b787f8b4a26e397204ab16b7812665a2612ac5a9670b4a2720ff4e444d4b74444c16e3e8728729b65c8fe5087f9130b19135fc44c44cb96142d2a386159b1d289ac21fed591f1fda55d49d)
(pk 7 8 0x19e89a96d282ed630e5163655391131d60b70eb6cd636544e42c69cb422fe255d92e5a55942c6d28136b2a1e2ca7ca2632a2b21594e50f1b46142b2368c890a87b4a758b28528879653a51303a5c91f46142e5912a4eb5c575))))))))
(br 120
(br 101
(br 92
(br 143
(pk 5 8 0x3f892438d30e610e1263f88b0870a90b3152378ae84695d6545856d22df954cff)
(br 185
(pk 6 7 0x5d58d7541267586254d1fc3b41d6baa9abc8fa0ed07f5fc19c5d47f6cc490cf0eb24c8b2cc27c2d49309f1d43ac3ac9319f05b27ced22cc5)
(pk 7 11 0xa92d424d0f03f98a0fe598618a90ed2da4f8f27582f25498618a1790c5574a930c1e4126b69521263f966d49fe1161d64f84692e0a943c3b43ad4d75421453421ea6bca14d11ac6b0aea8b2bc85482156d1530770931bdb31690b1926d7c021995bdeb2348b0126b1ada6785d82199e46a1e598cc8eb0a91d458c234ed1632d47591616333d0f3158f)))
(br 127
(br 212
(pk 7 9 0xce8ed0b518a04cb0a4593ac682a4690b50b51fc2d4a92cc2a4274312369523498a0d561c61c6acc32a658d7f197356b98faae83e82ec6d3541f41b422c7d1fcb118a23e1da3f88f93623e4c96a2e20cf57433cbb0c36947d17f17934408fae2d8b120695a48533c6d2a56d)
(br 69
(pk 7 10 0x2baa4863d6d16915d1b35a56d65d9d16316d2ba2da23a921496541fd596642d23fb665982e2688cb99b5b55347c5d414b5e54d67c19d152469a21525747d654634ce852ca7046b1a4c9a2acbaa2922d23122ba33d695b41a52a56956d9d04f0b791a4381dad6ade3b8d998705a5eb5b47f057454ad2b6b2ece833c58b2e2ba2a6b6adea49660b518d34465c6559b5b55347e01)
(pk 5 7 0x3f8faca9265a811a5aaee05d8faceb2a5485255d0b8952ea86749d56475)))
(br 117
(br 62
(pk 7 9 0x4f94d08107f6ac21c22c2f9da0bd25c25ca91bcc302ba548de10f60d6d18c9f70c1bc1a96bc4d24c4382f5612baca82c48717926417a2c459132318d29751e56d6b45a45d41fd9b17579d470ad16d2c42baa497a4986956d05ccceb32568bd5d45255d27d13)
(pk 7 11 0xac96d08996a175564102b6b5a5688e1622ee05721c76b1a2eec297a1470d9a8e3197aca85e8b509713e2082f45a90e1ab674411242a45cd9f02f54921de706f6cc8b1130ad27c29c4998687ada1da1da3f83863f8c633a898675135fcbd564b310f0ad44c2047692e0f22da1a43cb5a0a66fc2a57344c7f0a91591591e49730c2c43a8588ed22c33e79c24d7322c7f21cc5))
(br 137
(br 62
(pk 6 8 0x33e43d795d4674a4aba1a25a4306ceabaac85e56102a5795a470d596742d2342acb3a2e660d49575950b4b1e0ed1492d249b3acb865d8f16918f51dc116902790e1263fb2ecebd617519d60c9f15917563cd543d6d)
(pk 7 11 0xa930cd109d09904d93e469761495b4b535411ace868868b1aac8ce8ce9aab68b20c69596cc0d125c9f79c2346a94e07124c25c6f0975b59730c34c5a8ac85a8d30ac97a3fb52248278ed22c870bd03f97a76831a4b98608d43c9f344692cc0cead2ac87935417922d6d063c8d22d593b4c5))
(pk 7 12 0x3158d1a129231ac7b2a05e9832d425d0f2f2ce8c7a923e83458d0cf152f280d249ad26286a833d972d59d068b1a0695a4a485a952f2835a49ad26283558f06784765cb5676010bd0a91f40d15a5b306a9615a43443148b6358f1b42a42644d2d5a9054b3a30625c60c194970ce952678dec78c685a99e15212e6a8f249a1eb6819e18c8b2f41a95a56d0cf033cb322cd1634a48da08d3444e819e5bcb33446943d59)))))
(br 143
(pk 6 11 0x8791a5d8ae82cc672f49133c6cc0fe6883186aabad4ae61a20b30c5176aeb526a97e0c6b522e6d38b697317950cb524c31aa182e454aba286b491227816d5a450d8d2e415d32aea843b1e1af62d4379cb524c6733cff)
(br 164
(pk 7 11 0xb696908966c12e6a8b6868891354bf05d952296116b1b3e2d205d962d8822cb35a56d0254913555d224cf3fc224eb0adb2a2de5e8b1a9a2de1632d4694d143d6d1870244d13fdab306ae821e5e99e1d2159575d516d2b6459aa0b190f2f4cf09116a163183534915a4d57949b0b48b55b45b4d32c42f43454d0b55b45b56f584c3)
(br 94
(br 135
(pk 6 9 0x4593933c27c675591432642ec11a0996344725da70bb0ad5b49f3445d45a85d58969c0911c4ed04716ab18548ba93e2d56d63c684b4826ca958c26c2cc4d91616626c915659d33cc3)
(br 69
(pk 7 12 0xb18eb1750629267e58d1691f9634d50c688e2d20cec699e0d9b1a748de46834ec6adaa198617544c6145bc286ba926c6ab2ea8071122d3b1a1d3366c69a26181c758d8d5b5436a42c69c8eb5cc1a92da11a0fa34ab224813e478d206f2b44d9aa2b21591ed3933c9105499e5a9863ad9d)
(pk 7 13 0x574898eb05655d4e4699130b509c879d595746905d2a4911b36ac16ab682da3896a143564910479762d450d6f0d32c42deac8bf84758c971b58d63cc30a913f16f2fd8f1691c35fd393ac5742b2aea7231a4e4d3226272758b682d4152d0aba3e8b4859867936ae833c9b2a4916746b40992d5a55b41c4286ac9220d356469d6d1b58d63cc3125a9)))
(pk 6 9 0x3ac07f634ff33c45c679a60ed5d417167c8514308d2d58d58c8985e4d10c50d11fda90ae98a2ea3159f2fc0ed67caebaa0b56341aa5aabad499e7f86a4813ac93)))))
(br 114
(br 127
(br 185
(br 174
(pk 7 10 0x638eb0bf18e5985d887292332ac8344bb72423e31831c538f618e0fa67b92598cc8ccb1a35e62c664a4b2ad89264a847d992b27696e29a0ca9bad8874b1a4982a45a8bb01c5b12a4b333c0b72e4b331ced069cbb5dc0639c37f47b69da10c692aa685f81cc7d2dcdd725a9)
(br 183
(pk 6 8 0xcf8bb0d69d6b28704d6b3e2dc1d66e8679daeaaea06db120bf36cdd7d46543d6d0adae485d9dad88176cb8b0b3ed4816e5da3e1d62eca12d413c758d78e9b3e18c18de32ec38419e598bb724db1e58d)
(pk 7 10 0xcf65cccac617e1262cccf0678fe5b83f8b92841666786796e285c95d418e498c2942142142d8831da91e403fb52e98f2e4b1a16d0368b731c930c898e594a16c41423f82f8a114c0a136c33ed98a63fb9216e31c73c6246254d65c535af1fddb635630cbbb647c36c2d5db0528fe565c92840a124cc70c702d47d24cd11fcb75d4bb)))
(br 143
(pk 7 10 0x709b631a5b45e4b6aeacd818e5bb322dabcb660babb64b86345d5db25d8f0955bc2965a85a54b13c1525a98f19ccf05fd8d5d46a4498c6b36a58d48136d4b1acbaba638534b9059ade5085f82fc3fade3782985bcb91fd8d6a4db54c2de1423f818c508fe539720ad13c06bd4b2d58b24c6733d43)
(br 164
(pk 7 11 0x142286b28b185e5875a54d061cb331c50da90386c3863b66d382ddb3704b3286d88cf9a11a118567db30e2854b6659943054b669f8d9943704e15a56d17f0bfb2e638bf81523f9c2b6b563520e96c5971971a76a5871975fd6316f50d5d)
(br 178
(br 161
(pk 6 10 0x2d20a69423f8338408fe539726d816a498ce1392d2cd8fe07b1b6b78bb9a90daad224d951fd9700b562c6715d1794e47f79c6a43523fb2eb4bbe0b54e4ed6b4cf)
(pk 7 10 0x1d212628429ab4b52ed85b5791d20b731c2d2a690a1aa5d972d28508c59723ce176f981f493061c5924ce116eeb98e9c8d88b4836addb325a60114d075ade5a5396a58b17f0b4b5ada81b65cbf2c885885aaba1fda93a40e6a725c98e5b466415a36a720eed082ddbb5a5ad5e563))
(pk 6 8 0x5bcd28678ac9da33e6eaea067b3ebc9755343862ec8d049ab25b826ccf0cf244470d499e5a80d520c6148b2cd6f3858d)))))
(br 117
(br 109
(br 178
(pk 6 8 0x33205b34ca7126568ca85749358c584ca8c596132a9cb6617a17a0bd244b730a5c9dad68c18c69661a52e4695495b53f)
(pk 7 12 0x1953a4106c1a7e14232a306c5aba9c82de4796e1665f82fc60db34fc24d392f58f02e53f5741fc1da5b8bf2856f0cc9da32a3b55d0748a170431a0a110e6eabae4b169fb2217e16e14a5f8fe17e1dab78a68c6ade30a31ad7aba3f9420b90b31729faba499c23563740852dd593b4322c58bcb92a6824c6e9954fd5d4e5730ad03f91e284bf0214a905b96616e56b4ab685f858ca131d5d38549))
(br 91
(br 101
(pk 7 10 0x292d28b98ba95d5641cc24c4f0932c63fb5e5085cd6f14d32a9c8b18caa720d378d6f21c2ca1b3655ad1cc60c49ac62da30a4e8b28fa69b4a2e62ea63559183126b1942bc82b8b08b787f5cc58c5656d7944d0b7b5a15d29dc3614b3)
(pk 7 9 0x13956c56d490b7af21fd730a12cc0fe07f4fc931870a50c63fa865e9ba0dfae6272285b31fc5cc3b43e9731e40b6599af0331fd3f15d16318b60d6523c9331c122d48a19023160e62da15a478c640aca3661625b57904e48f6cd8b18b5cc93063cb316f5e48719504295a2d56d695490bf0fa50c1bc2b81f4b91fcb32f4d3))
(br 73
(pk 7 12 0x2845b43664789c82791e5c862d392c45eb5a172029c876fd7362d3f34c5745b565149149694316a6a7252850808ed99c21da2783e96d0ed4e47904e58b75c1da70b0647aca1c23b5736b4524b28c586bdd75cc2b2dfb06ae837eae98b5cd394fcc705b4b91fc1fce108d0fed78d29390b927270af209e15a0991fcbd21c630bab5e272bc85e5a55b47918d34a2f21420ed2847969454aea1613b435637b5a53539294cb)
(pk 6 10 0xbd2ea65862d650c5aba2da588ea698698bd012e69bb64e55b06991e10f2da698d38ded6adec781663f97e2de2b629a9c86ad5b5bd7932ca554c87))))
(br 112
(br 101
(br 177
(pk 6 9 0xc48b28b28aeb1ae6b522baa482ba248a965d9105749331c3e457573634b307f1732de15d5cd8d2cc0b9b2e63aba1cd5cd8d285af07a5695240c74e5b359579)
(pk 7 12 0x15b5bd8d1831a2ae81fcdb0ad1b31b416f634ad1fc8718f0e29651aaa5b4a049c02535b30d119b6b5c5153152c782a4d1525695e41368785c85bc872958d0a95a416931ae3b066cc730d990e3662de5b9a6eda3eb682c233ebc9b630e5ba9a23e2641fca95b410e59854c2857320c21cb336c5cc6ccb31a65bb2e13268854d8d10f2dc1b4879060da31cb329577))
(br 105
(br 143
(pk 6 9 0xc70b75bc296695695342e437e3995a18718e172d4a96498b796ec685c85bd8d2cc1fc36d6f2dd770d28d28c6936a59261526d82e4a92de87856d6f2dd6d)
(pk 7 10 0xbf21c635792862720bf05b8b56346392ac5aba4986345bdb1286d497904e5796cc08f2b59736d771b30bf21c4d84d83495a478664b4b1a272332c6b5a1cd26c7913918d2b4664b492a2d21396fdb361c8f24d8b5945bc61c15a0fa4cb922a4b30d55e42dc50d0f5741222dc3e5c12cca18715b55e5695b549))
(br 109
(br 95
(pk 6 9 0x50ae60ae942d689c94a4985a4ad0b2af2b182f25cca11fc4d0639264782b462ca124d3f1bc2b47c81fd6311f1ccb70934fc1f28f89329461)
(pk 7 10 0x9d5a42c62484e94212ab28b69a50871895dd6f47c7f11f2ba5a40b6ade39a3e8785bd1f059ba6b185091f0d7ac60950ee50abac6ae63f96e08f0860d20ce2c60922fa1e428a924cad0690ae8d22d85cc23ca93b4911730bb942438b2850b1a18d2846f58c7f2cccf04e4935345b84982849358c20c142b189fa7249ae618b52d1f2e4c7))
(br 103
(br 73
(pk 7 9 0x52457573065ddb0d1524a914333ea58a19735756d0cf89e16a0b2b7e568be33818ea5a3e0c769418e76b5ab2b0629a0d131d5d5cd8b18d1a51437240c760da553435ec1abaa482ba63b2e635731ad06b5cf4e58f06a4b54e4ed59563)
(pk 6 10 0x50b1e58847ced54c14c568c68b6a92cf8a496903d95aa595d43d4309c9da27231ab784e4ae952b987685b8ed58c2eecdb2eb29420cbabab180b72a437ad2b6858d7f575c95240568d2e4ada0873b54b47cb3))
(pk 7 11 0x47d830b1a922c63f81fd654e4b32dc5b4b9852cbc85a85e583694aea9216910f6354b47d6d26c13c13929ad989c9dac191e05358d6fd4b47c2725fae6c586b462d975745a4a68312f4b2eaea9235a14b24409ec59796b4790c8b0e5e43b58b23d6558c93)))))
(br 177
(br 101
(pk 6 10 0x5757315d0437344e40db1fc4365c5db2205747f735736bca1009ee99265b836c24c875cc7f2cc2dc5bd8d0b72da0bb31ced59579)
(pk 7 11 0x534ae8a695d1da05fb52c8b665d9262720814e4932dc17a3f8768749f365c65c8f1b332e5d8478479da4d9261870d8b42cbba618b18b60c2d2d2ba62c84d84d86e0d8b4aca91ecb9265baca15205996e87b224e40b73b44992231c21c624c89420b363431c29a4190a5d8ae81cd8d7d4a16a431ab78a68ed2ec3b4a6a72ea8feb985d8b796e30e74cb78bc850b222d2dd85f87687d285b32ec53474db10d8aee31c8118d1a9574e965c7f594db))
(pk 5 7 0x196ba85d4b4996b6834c2de87bb665b1a27205d8b731ced5d41c3684c757573)))))
(br 156
(br 117
(br 178
(br 214
(pk 7 10 0xb497f16f50c1ba384913320dd1b6b78619a531a18d704d297ac19da1a563443c7058d6adb362c5d462d6f1a960c5bc6ed8378c1862f57f18b5bc62d832456308d15a1e363c2dce6b661ab2cc568598ad674db2f40b270858cc1b1e5e879d8356c1f4234e11961c12d23e97ad996a169169765ab0f3b06ad834c2d45c9c24684095a18d70469458575764675692f5b321595)
(br 159
(pk 5 9 0x5695d02e6e091ac68b9aba2ba674b531417336cc51751735759d2f595)
(pk 7 10 0x18a2d22c25c8574d30569a60b325c569b65eb2a428b19bf0ad16ec18c585d4bd6ccd30569b616325c58c7f2f4dd2440b53b42b4a68314b93b4817042dc7082b47f5790b70b758cc532ced66419b534ce8ceb16e0837e16a2c9c24680b9314cb5dc1720b931ce124d8b3b5997647915d06398a6d811aceb321b6ae9c21c21a6408c5ac62f2332c58c5ac601b46f62cc760dd924c19d574e9079416e2c922ceb323161c12d59d574e12148f)))
(br 185
(br 159
(pk 6 8 0x33e0b779c352f3926cc8314314ed6354d183076b320df926d5b3a6e834c9319d36c2e43159d534382708b966d8d57457457411a2d58d03e98eae98a4982bace96e3e6166ba83159d574db2f595)
(pk 7 9 0x249b61026590e09e05eb2aea82046d90acc8fe5b80833848532c9f159024cc5564ed06dbaa5d54d0708a16658d1e40c7564ed0a119529cc19ab67419d755792eaa68ad8ed0ea9c218b2dced6746e8509a90c50ed0c52358b7046d054cc7584bd634a5))
(br 101
(br 206
(pk 7 9 0x5742c46e84f9c2cc837b5a02dc6f2f47d2d42c46e84384096e5e860caeb5237eca9523182f270b322ea408204b72f4164126448b72f4b51791a55d4a9294352bc8528bab826342fec185b8a56355931433ebc8294c508b2358d38479)
(pk 7 10 0xc88b1afe2a609f6b4d7b66bc8b18a9b1ab786a415252b2a49824c972dc1864b8368a127c6909f06292627da90bd2dced60c08b314412d9af21e30ad6cd796b58d56c05eb1ab09796545fc655796b458485d7918d6a42f2a698d5dc790c6ab616631ad7ac218d654204548c6b2b0b856d8d5dd79295ab))
(br 94
(pk 7 10 0x21e585831615bc2dc488c186925c5bcad9a635e386e686cd3f6a5596343061a94fd691693061421897956f6b460d3f5758b1750e6b1e316d9b5a2ea3622ead9ac235a3caaeb166db2ad586fcd4ad25dc2c26d81689f9a6448df850b0616e4fcd324559177062d7f70d8d09fb161b6bf9776ac0632dd630c714214287afec1aba356306b18f3844b1a60c60c915642c6f3887b0635a122294936ad955d59d)
(pk 4 6 0x2fce1060d7f385590dd5d43741d567d793854d)))))
(br 112
(br 105
(pk 6 9 0x62d5d04fc33cdb2dd8b6340c765c18eae8654950b2c6a7ec59260b7966ac99636612a15aec9b609533618ed996e0cf2e416e33c8f2b4db0ad0dd023cb775d5d31c1722dd8d0a68f26382dc8f15d5ccb52549362d65)
(br 99
(br 178
(pk 7 12 0x6d0b21da12a02559d6658309b12a619daec861861b0647830db3296cbaee1fe1b6618d29990a136c5ccc18705836b55d0a11c175c19561dad6cc31ad695d60c8f24d8b173024ce591e19e3aabbb2e76b3219d6c42fe5ddb16a55d17918762c674bc87659762c6f016ef39267685fc66462d5d1e4933fda76b563)
(pk 6 10 0xae8c684f8db126c1b3e32e5e56306d9b504f9da36dd55e43820bf142e08bcb32e292616633e14259b2ebbb1a32a316ce83ce60c934fd8d0284b32dc4fc75d6324d9757573))
(pk 7 11 0x19714aceb066585f8c68338635e7574935cc1ad61c930ce9fe2ee768634ff2846a41661667687f92af3b163163b422c5fc7f73d6324ccf0b195a13e5b82b48f03393e23ced02b48f2dd631dc6cc3b4478ce09523c2ba478ae85e46f6b43773d6324cc3594b5)))
(br 127
(pk 7 11 0x1632e40b758cb931c2dc1c5a90bb9720712cc5dd436a5eb2d40812b47f0368fe598598b908115316e58b3a6382c975009a498fe599725a9960b56341b63f8b503cb161c40b56a4ed0164790e2d6986d98568ae8e2b198eb29d20a52841c4316678244a165d63594dd)
(br 172
(pk 6 9 0x1da10f19e31ced244bd0c69d2074afe0c5396d497ac69b634d8f05eb1a07f575730aeae60628f2cc8315a1574c73b4b9)
(pk 7 11 0x91048b5a18aae98e33235abc85cd5d6a4b5594594bd1a9049aca639b617322c2e65d98e0da8fe598c52d4cb03b5651fc284db01f47f6842f47685e8499dad285759505ab5acb8bb8d6afe5e5a51fc2f41b11e5a9574c5594c73a40cf3b49103b49b1d13757563c3741b46a4bd3b417a6e8e95a565045b9e2f42cc529963a4b508b1d21d2548d48710bd16e0795fc7124c164ae81e5a93b41e4713a56531cc3)))))
(br 174
(br 90
(br 118
(pk 7 12 0x13e2c649b621862c6498f25c85e8b996544c2a4c488990a33a1c42a42548944c23e548498428712cc893fda92445cc21cff5b4624b933c0c55d45dcb6b125c9960851726783a43c858cff0c50f3b16352b19d23cb2e1b16a53f24cc7058c1e5a924c2841e5a930ce9594e1)
(br 112
(br 164
(pk 6 12 0x1736645ccbfb5618344cb18b68fab12070dab5b46fd6961c0b6fab06ce8fa1732263f8c4913255c502859d1642c65b59d125e92dc1a6bf873ccf60d47)
(pk 7 10 0x2a467450b323fc2646144cb3218e1a95b4ca98b6ac30a67599063b1674b1ae2858c3eab1bae6382fdcf0eba7e33a4e81b5a92ccc76ac2dc655a9634ff24c6a462c0e0926ceb163ead20ccadec58cd97f31689a8e3561666784d90a30a1aad48c59435a461462d690bf1631f5a93a4933fd65))
(pk 6 9 0x16e5e85b8ff0b32d25e830e60c54b3a306a397a8999632a44c3ad47093066db1654d50a9b2a8f84991f05ca3e4c83e830c7d15347c9b355a93fce9)))
(br 84
(br 117
(pk 7 10 0x316a382dd8332c6142cd7f05bb0665a9216f17e2da60cc73848f049b222dace8a39a60b79c26985349360d4907697219527c6bc655bf24d830930e96442da499c2d58d89af0705957259b0ca90624c1ccb760c18ec882fcdb1cc6a41843d24dab375734fc19d2f466ccb5dc1955cdbf3741b63842dccb674644c28d213f5cced60c79c332659ba0cb60d4951d13)
(br 112
(pk 7 13 0x12a5b8cb9471472dd490b317f0e90c3a26d496d66c61d955256909f16e0f49b6b1b2e1a216e1b6a5b2ea4a1e1a20d15dd731630d7ac66da921fe126332faac6142093285b114d1fe3a61d558c1d2499feebb62d4824ca109d191535a972431658d9d049baee2b32b9858cb71fe1fe34ab19b6a4b2e0db5dc7f9db0689863fd49036ca165c6881b63790631606b62c9d18b534930a496e534316d49991b4b33fd736acc7)
(pk 7 11 0x1a28fb2217120c24cd132c23a498b99fe0fa23e7f8b936c44c474d35a45245c91d07d0a98fa30d1f3fcc701f4db1975251343ce90644dd5cc33c6185b46e8c1b9ee1ae64884784f99e19733cc30cb98933d1f43c24c2ec8f986048b3a5b4b316d0bb05d99e6ac690bad49261865b430c186d38f21862a65cc93345a947cff31ced)))
(br 78
(br 117
(pk 7 11 0x23a748bf9771fc17450cb7314bd169050ab21a4c50d58c1ab2e182cd5944ce10b4861c879b674b2a19634a2fec49121b674b5221e1122485dd8b0891420aa24afee4831dc35a5592f59d044d5924467419536dbf07a32a3aed4b3a74b6214e54c2f47b18d5fc44d590bd1a122c0c736cbd18d18ea9b52126709d2e4ae60bf9964d89f98e1421664d85a5a932a32ace8674b760cc73845cc5fd6306d90e32d9537549)
(pk 7 9 0x32d590cb2e4ed11f2d218a6d9d217e2268781fd7316607f2cc5a5490b912210e3fae65b9c269858d4911f6442dccb15911f18532cb93b460cb9963024c9b5251d16323e0e22fe0e2b9a3ed49fe7483147f33a2ee1835659d1e45642b249824ce91acb306a58d1e43aea68509d2d8972b9830649afe1a93fc66d972cc6946242cdaf163674492dd49384c7))
(br 117
(pk 7 10 0x599c24c98a1da5c85c90a0e156429a5dced2e4a10850a137444c4c98a316614314174a694276972b286385f90a17f284dd5242fc5bc639422ca33aac843a1e17e07f03fbc631aca5996e698ce8624b31722e843c0fe2490f5fcb30630925091216633a1872cd955242fe5a59d6a56536cbd)
(pk 7 10 0x678249860b19a242ae6ac8284db02c6bba9a174db594b93b402cd1f3441c45e986ac88f8b197a29a14d6a563594b93b40ff2cc2dc85724ac86d9a9062cb760d695945641424997e0c31266a88e867ac65096e1632b250966a49c263824ca48d52dcd3)))))
(br 180
(br 84
(br 164
(pk 7 12 0x2dc6882dcd299633a9f80fe5b9964fcdd3ac3fced80bc9364998e4fa3a748ce874818e7493ae28bc8f69d22b631ebcb8aca87483adbf2b5a504918e2b633c714c70b88496a46ccb734c8f073187705136751d0704345df66d790bcb661a634b1e1951fc2263fb8a2f270443c02568bc8e090e113704b5068afe32e7258f6959d5b461c366cdaf230e37ec18c3b3a087042b3689b6abcb923527241ed36cc760da5534e1)
(br 143
(pk 7 11 0xdd3fc069b2eceb1606eced9b687aee1860d216ec79a6c5a9a0c7b86ed863c66db56746746947d1a5063b86e090aa68f21b52b4675a50da85f8da95ae0b3a5a8d28c7833aa1b161a6c7bce19d336c598352dc12148f5b4e1)
(pk 7 11 0x19d030dab24c2ecc7474e918b2da67436c7f13e16d63c2d4878ad8a3b3ad99a69f9d60eb09d36a70a9a0d296e708bb4745e43ac6946948538438a34a599c2688bb7056d16d0b314d43ce1060d6d1e451d133ac176629bac783fcdd0bd05bb86df85eb4a7584e8344ad6941120898de3f91ad284493a598bf89d0d32a6df86648513aa58cc86cd472f28994d1c15b5a51f4e1674cb)))
(br 90
(br 112
(pk 7 9 0x18617e498c1a3e0bfb3a24811ed99a6a38d996d2dd490c70b716d24cd30c70b76a431ece89218e22c67449475490ec9c173cc68ec8bb87ca26e08468f2ceaca428c298d0e395a1a631ec3adaa481a91756d30c5dc2da4585dd8d254c32dc7fa3eb785983167f8ce18b234f5aca5249301249b059b52b696524cc711f0615c55b49334d4b)
(pk 6 7 0x5d8d482f9764998630624c30cd344c0e26184685c9a96341865698eb29fe17a3524b8638bd08509fade5e97e698102398f2183224bd32ceb))
(pk 7 11 0x2c65e9721494749f3a42545c86346592623e5c826cb18c5b5649966a59c20e61127485991f1852fea4812a5c90a418598c6a3e15a2b6c2a92b78598c6811e63926c5a3e1854754952ce134c10a8985ca3e2266e85e8899b617a44844cc527ce92ec204204c50dd5241b61b63f89f06299626b8632a18a8eb5a5e816ed988b07920408e5b92e62863856860cb7214e1524147674890c533a6586359d214bd69434c6b4cb02cce1475495bceb)))
(br 84
(br 117
(pk 6 9 0xdd1130c70dd21dc90d5874b92638294c8b326e90a1724fc6e942b9827ec29911ab1fca1044c4923a50b922de14a6458f0d0b926ac7b624bd0d7b1214a2dc16e899426e822ca509730c284ff314cb)
(pk 7 10 0x2260fe5b4b90c50658fe17a284912ec47c654e4ae6196675993fcdd11323e30a23ec88b9a261422e689af231e47df92e40b997617a23e2f5b12ddc162431d795b4ed02d59d44c30c5a9fe0b53b4b91730cf1fc6acc74747046ac44cc2ae636c7f16a1723568e98ef58ce8375730cf2f5133e4e9))
(pk 7 10 0x5e56d02b5651fc52cc52e4040b5abcada11f24c21c61916142142898fe102226cc989314b932c2f444c6640c525ced2e416e4088b16d2147969433252817276b321632da76af23cade659d617a1131fe5db5a29431c31cad0f90f92b58d1653b4b901f4c32265d8898eb43c294f9654e9))))))))
(br 164
(br 174
(br 195
(br 177
(br 127
(pk 6 8 0x1ba0e53445d9aa4743945db5211f3b63b6e4b2e11f5fdcb6b465c1aa6db061522febc85d9972cccb0d51d76243742ece56843c5ad47dc3)
(br 208
(pk 7 9 0xcd024cc738443c6947596e72821e6d9c246b120cd19d1ddad5944842dc1123b976484db0db1791c735a1ca689c24998e6a80db70dd331c6a5d70669c2468d38d38e99eb675c36543841c374cc71dc19acb9a975c69c33a47c6f70d9514cc3)
(pk 7 11 0x1832f460ccd6ec31cca9c21f534a708285bb594e51831a9286cbbae32e1a730cbdafe18370c24218ecb98619d3358306699730cc1bae0932dc21e4998efdb76ca99219a0d69d2508639761c246b120eb34add8e8b5ab286487487085d83847724d7f284c730c3d431c18e509c23ad890695dd0c71c5bb595fb10f18528418e4b8d49ad1a974c625bb24d970618eb6958375cdb)))
(br 137
(pk 6 12 0x3847f86ab42c1b3a1e21a916e3fd9d66c5e434a5f5796ec1c25b80e12fceb0b29d65bba2eb8bd9feceb06f28cd8342cd9a619a34ce12dc60c24d690cb306bd9fe2da5a4386ceb366db9e2ae3fd4b)
(br 161
(pk 6 9 0x4d826cc3342b4813a6e986cb8063675bf324356ce8ce9ba618374c35f4eb0be9360e16a41d960d7d26cc30b70d5b52619d68e86a830cbb7a40dd6eded1bb0cd27ceb36d6d)
(br 193
(pk 7 10 0x3ac126639d2312382dd86243ac6531c376be9d247cc30c906eb861e230dd95ec324df9d6ceb2a32a3ee41661b761d6342a6af21fe0b73fc34270870b866198e1c330c2fdbf03346127c61872b42509d6ceb020759fece8c48356fab12bc87f9a51890f59d2dd6d)
(br 225
(pk 7 14 0x197655bf19510a6d86d8604cb6fc0db675fb0214db6a5e56ac9f3ac342d4811a5d8909aa6db5639e2fe5b45f98ecd9fe0db23a759a63b63d255c2dc8b15c11e6d8eb29c0cb605d30b70b71424b8e994ecb9ba35219d685955ec1a66e87f8648be8de5a8378ca97d23ce131c0fa7884783fc6717d34cf11d61ea4dbca2f235423c6505317a7598e1fe284dd29c474d081523baf21927498e2726e97606f3fd1f6acc3)
(pk 7 9 0x7a86ad1d0e11a94742f26a4f50c4afa8eb56499360549b6d5831c3d263b525986a5ab2f67fb2a2f229a11e4d8478c49bb65cc738469431d953a51d05bb3a1c2698d38cbb1219734270b3a638dd83c4710ee9e5625a9485ab604c3))))))
(br 206
(br 117
(br 110
(pk 7 12 0xc30a919ac184882f4872a5895b42dc6ac1864e82a45bb3632c8770cd32861c31b1595bf60d950285973841c2d585b8d0b5610ea3b86698618385c327edf8618cb07098663942c1b021830d4b9acbb12306045b764986048732d9765432e142619b61972a4ff5fd63)
(br 99
(pk 6 9 0x5643245b8384db34c78c1b670b5617a2b836c6917a53986e18312655bb03fb765eb2eb182ddc716d16365da506492679dbf09f16d4fcbf1a5050871ca91ece136c0b53846f06f1bf6561327c1c2508284e11a4c370d83)
(br 77
(pk 6 10 0xd32c61131ed7b08996e13e658b685b9ca0e50bd12a8996e2264fc9f184bf60c44cbf98337e1830c1af68999632e1fcd4992c48b18bf97b6a5657ec44cbf8334a760c2b24fd836fc5e4bf97b0b71bf6558359611)
(pk 7 11 0x58c5b5ab0c09b634c619635fc51cd78a3b860c370dab5ec25470cac9421c20ba64baa07b2dc2dcc92dedfb0613f60c3346ac1425b860cb72d5f5385ad07f064952348409a607089f9cadfb022b2bca262b22858366c2f4306cc9922f6654e15941922fe4f8bd95934c5bd830acb4a2b2bc850af689b361836ecca844d7b6a5657ec85))))
(br 112
(br 90
(pk 6 11 0x1853065ec2f6e0b523067d45e5690b78698c36adf51ab3367a465c6f34ebc86384dbcec196e18344c2266a9a6a3ada3067d424c284c7624618e198532563)
(br 84
(pk 7 11 0xdd0faac6d3814d7558958c110c4b52e08c1822d693fc18ee1831dc365d6323c0fa31cc30c1b4a7f82f6d2b12b19a21a618e60cff1ab306183745f51fe3061631f4cf1830cb52ce50c71a73e6b1863b063db42c484d84998e4f8e28668a11833422b829ad5b8a092d0b5263986c08c18c183daf6d080936254b65c302bc94b087b022ab360c379d837d460c66d7b0a3b86336bd85f85f922c1b9e18165d4b70513)
(br 89
(pk 7 9 0x7f16e1a2488698d10cd93a2da382229aab488981a23f837a26678f6bd9ca03fd9b73d810ff32e0baa3afe05324433c19e3d92245861936bd99a11770c1aad584886ac6b2759b3fc2f6c082bb8661870cb2afe0cd1226784e8d10a16049369c284488cd0bfbce0c4b7649bf60c96ede369d9758cc7)
(pk 7 10 0x24cd08c1ab20e1b06306bf8d499e27ac607d24c05d306f0b0258c4b274382c086d83bab2e183386d9ba1811f41dc5d31da90c718118e6d8d266826c618a3a26668499130c197b44c55c4d1bc6683956331ca12fc1aa4886e93a142142142398de1fe0fab28b48d13548509d1aa4d9ca08360c354b2af613e8799a07f9c726c5709f1fe498d30db0378aec1869da904eb4e45926b1828563169274c331cb7))))
(br 127
(br 114
(pk 7 9 0x1262f2a186d8bf44c19a6786557b0acb4a4e90a31cb31831ab0bd36c2c65e8b731dc30cf16e352d2af6c4869c5edb108b2dd95059922d4831c5ec23e45be6489663a25399ab28d085fb8622609b44cbf5ec7145ec352bda26d0ad23061a222cb731cd5)
(pk 7 10 0x19eb18274bd31c30c14e6192219626c5b85b92617a3a4274b730c09d24c274c32dc32ca958cc737465c5e59b05999a2721816ac335831a5d10618893445fc5fc89355c32441aa4d83f8a909b354cb059ac66786896f0244d525c9b30d7b06ada93546ad951ab6b433c654d50cb52d9b5a4f1))
(pk 7 13 0x3065b869860c6d9126a851d9b0a5b36699430c760d5971c2446d829826c790c75648b35563066ca1aae16333d0f564f118905498ec088b0174bb70d591ab1921c32de8795756443c648c1ab24d9e26185a860cbb36c1522b2509766786d9a63ca1aa658b7983564f1030250926658698d095716a499aa16a302d48c09c110f2f437e3e8175cf0a110f2f64d97a488ded085bcbf51c29c59ab26788781fccb70c5a4c194e32e0a12fd831bcdb39513))))
(br 74
(br 228
(br 112
(br 116
(pk 5 6 0xdb1ec30231ca930c31c31c9d0a109316431c5d2a4b3022c9331c18ebe98658cb5)
(br 161
(pk 5 6 0xb732e33216a1d65bb2ac18ac8548b56a46a5971976557d)
(pk 7 11 0x1bc24cb533c6385a8c28b18e2b02cb98e618bd85358166c06a98eca863b02d5ae6336c28be86a9c552c24c66c6a9fe1c5604be98663b2e14d6044e57b1a50d366d8508e9816ad7f794b3031c9319b55c58da52fc36c534429060db31cc309108526423a429525b89c96a3e8a68729aa18144c19731d4d1634e5a504e98e6a92659844d7b1131865a86d86949360c29a4e833c2b22cb02a69222a4c331c16acc9390c2b5209d21581714eb285af)))
(pk 7 10 0x32ed2b522f68f8ac8598d236c2845ecb335450c598548b31a417d0b35cda731c47c59af66a9fe72830aca8cbb021862f6c0afa7f8394cb872932c086fd832e665d9544c3322f6c285db2aee81164d98e5e8639528e9d218623a698618cda723865f45b9a6d785e85a9a609f2c68e82a4996041024e8a9049986264b5654c73a434c2d4c7394604748c09730b1a72d68f62863a4c3374eb))
(br 250
(br 192
(pk 7 11 0x69c18e708655ab2cc60c1d650b5674ae628e37e285ab059a8e06d8c370ca16ace91631ab30d1f5fc71438ae19c201fed89d26e91f7cc1ea6da96d3b2e1893741e26793e186061916e2b3635632ef5b1206ea42306e196ecaba611d186df819ed88b19210b99fe58c7f655f316352d9769c2fe7585b830cdb2b25098e1c51ab306c49427287494d1893fc475470c2a9a356535d1714a9385af)
(br 202
(pk 7 11 0x50cdf8f396e0d56c43543546e9865db5ec18748ccaca07598e2ecacb7e23e5bb060d8b5e5b82f447cb56c59758d8505d9fe1662b20eb36274bcec1b7e19758d0f5fc7441bad881d65bb5659b5e3321b171c34c2a4db765cf0eb1ca152ec9baa18ac844d972b28788b3a573)
(pk 6 8 0xbf8b483a5a76c5850ddb0611f594745a561435abf9836643ae6eda50eab4a3aac1afe1cd69c33248b5a3d5976256303956f62437e60d7f35ecc8484b9b062e61c20e531cd560d8569559)))
(br 239
(pk 7 12 0x186c08395130c730d892863960dfb2ad2b062c644c31cc30e1195296d39d20b19d261a3ec0b2e0c36acac83ad890e8861870a2613e24c186ecb5675ad25bb2ac180ff30dab0eb0c198e618aba26acb12bd871434dcf44c31c0eb1fd9b44dbf19b16e3763e631cff30dab1890d8baa76595089b8aa5b2e14d0e1142e2b361d65ece185ecbf7158904f824ceb1c531ce12dd9560d816bc34a15931dbf09318e12661ac638869827c4e45f2ecc370d7f)
(br 202
(br 116
(pk 6 10 0x6d93a1a630cb507f8c90c36ed9709f2fac19761cf04f8e1564c760c3ac18e49b2e878605970ddb86c1afa2b86184e83ac9d31cbd0d317d30cb51c42e63fc7a57d65c8b)
(pk 7 10 0x30ab198e06198ebe846824ceb27c31cc32dd8301fe0d52dce13757365c30c3ac2d4c35f43ac6a4f9926b9b562b21c5744d584e5e970d7d1811816b4375d11d14e42d218131cdd15dc50898eb0c926d691bad896ec18fa21175c12e6aad20db16e758618d59d65f5af60c165375970ff6ac3ad835cd43))
(br 203
(pk 7 10 0xa5a861a60c926ccf296186639d20f49d7595850c1aca16e22dad66563089831cff1132840b9bdae2baed5b5e386422eb94b50d7d6a40e109737460cc76bc714e978c1c2698618758a687584e986e29c2d78386e28ba0a9714e13a4c747581)
(pk 7 9 0x788e294d745af5642ca5cdc71860d7ba2b18a38df8708e553583565a561437658d830ff1816ac70d835cc34eee85d8d30c18ee61b86bf869d591fe8f826da9306a18b7863b4e2de2fedfba237e37ec0b5a23a0c35fdab16f5cd7d6bd99))))))
(br 63
(br 228
(br 142
(pk 6 8 0xa10b32141965b9a611216a16a6985a8bd8cdaf28990ae2866ca90c719b2a48507d1a61632dcc72754d38409331c9d0cf16331ca90c72f4e9)
(pk 7 11 0x34cbf1660bd34c2cc930dd17a2cc2fc7144986c4836fcc75ccdb3ac33c1b65487090e42870a96898598599ca7f8c086385993a2d4e10e15b42c67f8bf82fce15cca19d66e81a2598274d2966639fe3ac33c33c708302d4bcae290a302a5a26cd8f60bb33c604604214b98d0a266597a7587584386583e94275ae60cdaf26584e9d62d5133849f))
(br 250
(br 185
(pk 7 10 0xcc9791d91d2cabe60ff34432a68976ac86d86d9c232ab18665791c50c0af22d48566d1303a5952146c4e53fdcf0d69c202a4b31ed9b2ca7f827c851ca2a41ab3424fb5a5e9d6638604eb07f82fce13ad9b1a705b932caacaf982dc9906aceb604a16b4dd)
(br 177
(pk 7 11 0xc281766ea8660416a7088e8c09c2678604e13957969c18e708c48e13940cab625e4c70c70549c267b12fdb420e91661d61667296e5e8748d086e8cb6c5892a4ff0d09b12f2b2843cbd0384a131c7105d91a18e196379cae1b126db2e189070979625971bb0f56c56536d7f)
(pk 7 12 0x6047156d62436d4b1470e10c4b02759b6bf8728728b532c3942a4c73fc2f42f4cb04596e639d6cd8688b50b517c3842f4eb43c5b4c099b0b297a7596e6986782a4e16840e12a4384b533c0933958932c1c25b9a635e35e65cccb8a0d6b02a684987596e2d2564c0b8616d3843942d4b69c2f297ee2af2428748b50b49e2658d352d9b44c1fe356b7ada1a6344345595e543)))
(pk 7 12 0x5aada28e594f50c916e0428fa11ed496a2dce11d28e8d489306599216e5ea3a7583fdab11d5bc33c689595e54306856d296cd80e16a435275b8aa383d8698d8996a3b9e19e37e1e250996a5b36c086585a8d09ca67865865b5266daf5ed130e5063b5a35a8e9c218e0c0b2e639c219724ceb0cb9bb65424c3a51d33dfb3241a75e5895640bb0e52dd7969c6b4c0870dd9625973fd63)))
(br 52
(br 228
(br 205
(pk 7 11 0x1791f41bf2cdc52fe37e0a3966e1afeca851d4d0c314744c29a50b06d7818efa9661c274afec083341b63ac7f9ca5482845485093ae29c2c0af2f2829d1302cce134c2265e88996672a961421d26d9590479c23941c270dc532a6d838ab2758cb9a93fcc76146542a429a7094209d384e9604dd)
(pk 7 10 0x1633743856d0638dd3fc615630cd2f2b69aa1c247c334748c29630a95b4e131c5b432c36ce1116c08c08f1afa35ab1b526e9862c634c2cce10bd05d1a6748e28499667098e8eb2e30a2cc5ed13028ebfbca598374c350ceb1430e513a0fa9c8668c293a6a9667081226a93230a23a5d88e97e4e87057d1851c4bd3a595))
(br 202
(pk 6 10 0x65d9b30618630650c2a47165c50da916517f302cba1e0716c437450cf5764cd32460430d7b1c30cd6bd8356434c1a63adb118332ca908999e2266586c59b34cbd13f2260d5335832fd47)
(br 196
(pk 7 11 0x65c5b59b19b14b65cc1b0218e5fc31c7594328450da9060c9d6b41a6d59831c2f28d4b8ac08bc9970bb6b433da958cc905f9ca1d530cc70c317e18645b8a186d38b7b52ac850d971635e435e2f6d3af20c766c3ead8ac6cb9162f618e386b194365c7943d46eba650dab6a4ff)
(pk 6 9 0x72af21830e15e56d6b4284bfb523ca21e28e50b5a05fbca1d66ea8ea683881b5ab3fca3b6213a22619ec195212651cd3715810e93060d69fed88715b15b57916d0509baa68e1889a9660dc560597))))
(br 112
(pk 7 10 0x2fe15915c1d23e8b1a1e4998e18e4e8a68638ba29aac84493936ccd05e51327c58c6d89f05cd4d705a931c302378db35201dc1bc57604a170cc730ca911318331c65c50da930c0c318e3ea3a2d2615955f426c44ccf51cb506d82d46f30c296cb828ee193ebfbce338b9869ad233675a7e19b5a466d7b73c13a7f8b19260cb93a70cff0475a77ed631ec152d48bc9ab69c2f2e9833c9365d6305770cc331cb3)
(pk 7 10 0x63836d130132638e2599fe1b62f631d5907d0b55e5130c19760cd47ca194e2f631cb33fcd539419e1aa5981864d97a638c19767f82f6df87d6545ec2ec61932c0a260d318507fb0ae396331c810d30c28bd26c5f4a931c99474e906e8db2f4152604e919758cc7071434c992cc7497a8e811e29c0a965ce92f5c331c50cdd30ceb)))))))
(br 139
(br 127
(br 120
(pk 6 8 0x51c5346c92626c3653918317d52c11e468a5ac66c82da5f5692cc166362b191ae99aa5d806d1f57d354588122e99a219229cd9584c3)
(br 108
(pk 7 10 0xa92ec618a599914d2e2b485d86723daf0a9a9a14e2a4cd0cb02749332cc72dd790c350c2844e4b697e142058c732848d2fcdb0639060a9142a9b0205098ea994a659c21522725f82a4c730ce906896e32a3d42a6cba7216eb298e16e5c4165705a567429c60424cc71831ccb7284cb067028b4a0e64e4ad9422fc5391a0fa1cc5bc33a705812855b0d294a376694a15c4b730cdd)
(pk 7 11 0xd696505b8b332cd50419ba1a5674be9c20831666a8548348f26e85982cdad2a6be9c24e83882c642b0eca84984e9b632a2a6c097abe8a98498de09361c5baca2c659461c54d7d17d0e0aa6c0942cba9a6e854c60c6f5f4e14e4c708d04e48d30cdd03663b966659c20b3614b29390dd1c2c09222ca6042dcdd02d9662b618154cb322ce131ccd)))
(br 122
(br 99
(pk 7 10 0x1866d85f43255326cd50b6a966bc2daa5af2054a3a334c319f166a58b28595955e563694d90619b623a54c6181865bb2a356b6b820a914d254c36bc0b7654e290a18654d4d5e4d96042a64d8708d930c126306a99360b71715f49f30c1b33065d8254d9604c323daf0589aa38432a5b4e12a40b74749d1952da534a9365790498a6b2e30cd90a68aa26c7f0d99d365c6f2cd69)
(pk 7 10 0x33eb886c83349b27db30366a9aae6682dc730a59261cd9f365790539b216a439660ab99a04ead2be8ab992789aa1c2588668d905d9b2187664cd50cdd30c30c6b43557d274594c08234c308923d573341aad085b8599aab6836623d831cc19a4782d23a8fe5985a4caaf25bac6e782ca4799a0d56a429ccd5b54b364db))
(br 112
(br 192
(br 102
(pk 6 9 0xbc8dd6542e663a7214215251d1d036c730cb166a59b209d1924d83e9661ba0fa5098663b8218630663856c70dbf5fd855659d)
(br 108
(pk 6 9 0x2cc2cdc50b3584654366f4afece816ed99660bf1cccb0cb52c186214a119d13a58cb719d06747d13cc37142846bcc29320bf24c856ccc74740a96757911d2fc132295a52cd6d)
(pk 7 9 0xe28da748b787d06e8d98fa8e96e4287151d2fa0b31fddb0499360b126c1ccb36cc6f0599d267445274275391951a5714b6838ad2afa74838af9a3a10a38a5f47d7059d19d04f6b458422d951617a4254185857151d0e91c52cc306e2bb2be93a03d7547146d1690c336c9d4e4c7)))
(br 156
(pk 4 6 0x16a142050b0e4799a6c8cb86a4a1374c7)
(br 180
(pk 7 11 0x14b6b42d42d56567416e69859a962c20b352cc704e9666c852dab14b31c0d5274b33641a63e8bf96f2ccb50ddad0ad1b32a421c694c70b336452c31c7d2d59d65c5bc6c8d986186198732ed9865db358c3f31c8f47467410ace9a22f2382ce98e04291e549b21c56740b36ccd31bc244354710c323dc12d56d)
(pk 7 10 0x5097e23d1d08f5b411e61ade09331c19d5b4a532c698b352c234312ca9660c35fc624bf96630e5faf205fb06bfb3ab182fd6316f0fe1635bcb706d0d50b3675a56a56d08515232c5bc22d4b2cd1d19516359455c5f8a18cb96d705872b65686aca1858af28e9ad05bb0e17d973546cc32e1863bba2b18be85bca55b5c1058c8f5945bca38a19530cb4757d55c890c7030d575f5bf5659d33599))))
(br 142
(pk 7 10 0x30260c60d871cc29c598b88732359f03e94e0dd29c5f050ca712c29c61cb71870598dec0932d98e6698538674694a15bc2641cca161cb730cd90365630930499864f95219208127ca90649650325bf60c9f23d1526cc70d934ce9)
(pk 7 11 0x16f15b6043024f9d231cd9069aae0ceb06cf96f17d55d613c414363d39074d872dcd913905f9ba6c8234c18556742724797a5a9d20c9354589e2b1850cb8814ed2a866e9b21621765849f0bb171364b53c56d0ceb020a72e62f8538b367c27458c53a86619b20c958c5880b12045f5b4d33c4cd)))))
(br 188
(br 182
(br 102
(br 206
(pk 7 10 0xb1ae2081745990abbd21c267855de9395590b8b4a3a2197744e1664376e88ddb92b782c4b70d0b863565f9c219e1f2728e19b6878709b2c0b4e0b89591e48d0ff2c45c4745990eb0a71866c842b4e1d1664b572ca50b89591e45886645690218619e538ad1e4a57d41623fd81534f1)
(br 166
(pk 6 9 0x32ed88d381c232b82f2865dc91ec196728589e233667dc11a785414777cb108799f66dc16b40d39f71958f705f56cd81)
(br 216
(pk 7 11 0x1ca7f8705a50b8b9ae8861cb1594550c38f9ba272b4e3c42cc3fca706c90251c9b0789961471fe788da58832ca39e25a9aa306332d983fc7cac61fe12e6db0ed3821ccb09f1fe51d713c4ad0b50b31b6a5861cb718151c9b07fb822ca729621fe10251c9b0788da58851cf12d4d51ad2ca3fc3fc2c5473c423e5a82c4ff18151c6d69cad72c1ca588d50b1acab88e69970efbbac097169da1)
(pk 6 10 0x31c758295c9484162ee94b14309f186d38588594b1394bb61d99017152d9b17161df50efae2d085a870b0f0ab4a09f0b129dcb0e19c11635fdd17d430c7f858b6631c196408e12d453664d5))))
(br 124
(pk 6 10 0xad0a5b5a6a86ab82708a38a50705f5354b5052cd0b9a0f56b5c12641365ab3a113724a386d9326ab4a6c833cb10b103988d2ccdb09b32c9906c49921c2c4cf2d4099354d90a69622d56907949953581384e5)
(br 135
(br 90
(pk 6 8 0x2e23a21e2b8b620e2b4a484744675c53c4471441ea908b782059b695c51b438466dc50e166463c0c3365d16ccf10624d918734cf5485f5)
(pk 7 10 0x1a544c2e81ca67a26a587081e2e79c55a51321439411a5b8c481b581535870694852dc7f364990618d13c4264658688690b29964c9c27295a0c33443ac619b20cf39461816e6ca267ab4e09f3646959509f3ac6246ec2e2d290a0e524d4b66d13078a2634211f36571694c332c14d1b58119b33ad28a6844cd119554c85040b36675a55a41a25b84998932ce5384a9))
(br 190
(pk 7 12 0x1c519d6943d452c354e18d6b8a7846f1877041a2569527096a0e696a7aa420f09992b4cb0d511f2b5a50cf0d50c332c6788e1aa30c7597e5a9e22ca6242dea9b921a116a0c3bc24c8da342569aad286ed4b16561c2d4368898ff61cd50a994aceb3206cd8f704e105aa260b581ce13542a42d4b118f385535a4e5)
(br 91
(br 267
(pk 7 9 0x9918727c29439e4096a38a4ca3ad2813ec084d885694d9031d1d694d116316938ad296a7a86756311d60410e19b715a52a45bcd296ab49c2022cb16cd6916919b0b1b4ed99167f8b2858da76743543bb0e4d8355690b790e694eb2d4e5)
(pk 7 9 0x2def39870b7967078d98b49c247416f66c7f1b161cb50c09693843067f87096a72b3afb8c08688e296a1b2c09c21a569c6756965466c60ccd8429836cd6906c87f6cd8151ddf1210e12d45a4e88b49aa7283ad2106ad435a4b50485a758c3acb53956f0e545601))
(pk 6 10 0xbf1c50cf52c714a92d4e10a51b368419733cb15a42940fe4c96a36616954dc906aad2a5926898b78cb8a731c1535bc8732ceb1630e15a466c54c06a96658ad270b76b78594bb0e131d4b3fce5))))))
(br 142
(br 117
(br 102
(pk 7 9 0x4293e1025b856973454102ce8ad66427c638a18a18ca5b863889ab62582b6b995a675950c0b1e30e302ad93e18e0aa589fea99160851c421c9b06554721c302389fe588b981a8bdb2a898b88b12a410a2c4352ccb706915967426c1a4a92b461c675815349f29c15a368285811c4664550e131cc3)
(br 108
(br 231
(pk 6 8 0x1716542b64f97e09f2fc2fd150d299613e5fc2e5081132a47f32c0b321424c60c632a4cb1872fc9f6fc604166c0b56089a2abd8dfb02ca85a838a6759b215a55a4b7)
(pk 7 10 0x2e213e5f8cf860c81694a103f9961696540faca837b3a8a8b49436949f6fc22a2d2d28d2b0ed9838ad28feca96e0264b51be010bd8b4aaecab7e1696142d245b2aed8ce8611872dc5a4ac8598b718724db36fda505099208f2fc9f1872dd150c3b660c90bfb66d2c2e5082ccc902a58332c134bf27dbf06cc8b61cb78449b))
(pk 7 13 0x32a0ad654ce82dc7d32c8b056992385a50589d216e18e5699218e15a54811327c5b9526582dc8531c8b3849d0b102fc852b41f456952708ce8cab8a5bc19d6bda52dc1db31cad5f4c92d56917d0715bf215814841521a55645493e6381064f97e30c27c27c42b0218e6194205998e568c0860465704605952140f66398618727c23cad2d4b732515)))
(br 112
(br 180
(pk 6 8 0x5bb0204732c598a69526c82fa2b5a52a42a46c85498e4e98635a5bc30c1aa0e6ce8de598bf44c674568bebb66946756f23cb5)
(br 192
(pk 7 9 0xa91c52742145499e1b310a5b82dc651420bf0852dc7f714cb26413ae281322744f30cc90c198609d30db305498664b7e07d53427409e4e8b190a4c8225b98e18e23c05936413a5998e5b84f8cf51c8b050820cc9534c730ccd)
(pk 7 9 0x2ae1a744c355576ccb1858c931b30b73e4d305b854aae899964286586996a33e6ccbf2de08d33d6373c19f23db32f6067be65b85b8c33356331c5bc5bcb70b53b65bc6cda56fc2d42dcad05a9022c4d50639022de0cf6cd6369d9d33599)))
(br 116
(br 108
(pk 7 10 0x33a4287fad209b30c186d99522951519d0ff186639ab093136366564b899e33a152639868a818e3eb820b3354cf0bb09b31c2fcd52642346a86a98e61b4a1365c41265649b31c0a2ce8ac8a931cc3804a10bd9360cf10224c9b31c2ec27c5d92617609f19c93454695590c09422a4c730dbf)
(pk 6 9 0x214b106a8b131c9d05299e15926cc7067d8119d0c327d5733c24c24c4593611e124325811526198e508d98b48b495733c9b054c9f16524c9b024864b02508a930cc76fd15))
(br 122
(pk 7 11 0x5885642645a49d5f42c4b72ed210214be9521952dc0c75f4c92b4b55a41aab48c4861c99355a505ed5b0c38de0ad25cc76cda52dd2134c1fc0ce10a5d8be4f84d89331c2ec2ec5eca931cc302f89b32c26461d8130cf9073c9905db66a689d6042f661db30ddb666586ccd6b0e4d8604cd87051361c56cc389e658c3809e19637932c0a2669b9e14a0a9274c331da52dcd9)
(pk 7 9 0xce812440b3ad285a8ce8ca8d38c2b62d9af658da506cdb105a892ceb4a15967410ace8fe18f19661b0ec0c224d820c5f13603fac6d2866885604b70d284c89d604731a509d0732658144cd30b1b4a604674850b30b329ccd08d1a52849b33dcf)))))
(br 166
(br 192
(br 230
(pk 7 11 0x618d698ed98da05f8c754c31c549049624c8ca4286fc3b98e4e9c20b72742f6639868a84281ad43ce131c8aba21c203e5d10c756cc32844b27407d744429c2679b216e16e5881625baf63926594a0c7264ff09916234219e7c86796216a262a613a588639870a915a33e1623893a3f99d7443ea2e83f95a18e21e31c5d19432c32cad274990b70638be67c2cd136fcd1384e5)
(br 217
(br 206
(pk 7 12 0x152334eb1244542c4c1808b31df304599ecf9c2d39593345647cd530790499c2349620a51e444c5d02c59f69c3e559334a71df32e3e63a6cfb4e336ac91672ba20e560c07f09b31ce17cc1b67c8e9b56cfb4e1c21b6384f95649d0d5af60d69fe1ad3fccf1ec3acb10648cd3ac9f73cf1)
(br 194
(pk 6 9 0x1e20f12cc3840873845d43cc304f9e25399a3a66ec3c5970c90eb23e3a64d9b24e822ccdb760db73dd3335531af3a61d133c638638639d1714991a41f533ee8b9e6c4f90ff3a632e66dbb54ce5)
(br 122
(pk 6 8 0x67c364c707c9b23681863c95a09f3acb133418f54c65ce78da87b8a0cd65c3a2cf8ee02c4d0b2e4db86b4832c7f0638fe7159754dd5)
(pk 7 11 0x54ccf8cf865b2e758376e899e0c33840b732ceb31d97029c6d9ca63b3ee085a4e11ca2e63bef990a9d95659b0ef8708792c4e5745a10cd878a8e6ec33463b827586987593a18633e19e4126bd9f73d73334e16b42b635a70a1e1d6384384a9b760e118e344e51a5970eb0e50e543ce10d31ca2e6384eb1fd9b714ad))))
(br 61
(br 206
(pk 7 9 0x3fc3942c4cd44c32e758ff54c0cf67d831533fc142728638669362a5533ac334758f105d19e1b62c4cd3951329c2b2708a99fe1ca0e12a4850e52c513344364564cd03795275813a54bca7881521b6d3ba2668365a72a65a49d384c3)
(pk 7 10 0xc18638eb66c362cb8a986884c8429a2e7a26cd8cdbbe3f8113394226729c2e28e99c167de5054cc739454c679c21523943fce11a4ad05086933435ecd9ca32ea9b0ae48729831736ac74c35ae1b82382615d908799e30df767d5b))
(pk 7 11 0x744a999a1c213289953395c90639ca0ff39463c274c3384692b6e287c8619c21ca2261b6274c3385a703959f60d5967433663c60cd099b30eea854c31cc3755150db02a64db4ec38142639c23ad5b30ccd1943346c85b9530cb2b633a56d7b30ceb06151f18e1b21c5284c7144c33849d0f517b30c1cc24cb113e13e68b9e13e16633ccb075b3a0df95275ab661854844ca921430c75345e53c4c9))))
(pk 7 12 0x51c394cb0e565c0c366c729e218619a7581fca5395155ec36aed865dd50cbbaa789eab48d98e504fb668a8192669e20c930c334eb05994a72a2abd887ad219a5a413a19a78b661e2c18c1b120c7364669869c9fe2f661c6cc5ecc399a588da8042bee49b66da9521ad214f15a40bb046936619b21ad60c31cc30e10c197630cd9235b375436c11a3c86930ccd4e4f567c6cc3c41d6624a5075b6acd86ccd9685d55ed59))
(br 190
(br 172
(pk 6 8 0xd56cc394724cd31c30a6a9c952c5cd6f0ecb6633a3f66fdb30d99ca63b3e1c20d5715210355b333a72b3ea5872830d5b6246759f5bda5)
(br 202
(br 180
(pk 6 10 0x3caccb7604ebb2716011d9201715e56cc74c2b47dde56cdc91d9022c02ea81d6dd95ae4b2e2721e3805ab06ede363c2d43b256952ccb66cf80fa588eb7242c43922c5e96742725882a59d3249d844f1)
(pk 7 10 0x729621a779cc703f8438539431fde32c59f17f1ab14c60c528794a515a49b661963341b6618ecae6638ce9d9029ca51437648778c6ec78849baadf962cf9d61aa0eb0ad385c96645fc56830c4095a1d6186748899aa3eae21bf7543c59f1d95cdb369557))
(br 207
(pk 7 12 0x19d067a9619a0b1334709aacc9ca02d49352ddb5a419e9c8688286749391b4cf3c429c44cceb1272819e788ea86383694e589ca9cba233a3c69c8ce8658e2788ce81dca74e41c4d5394cd0b11aa31219d7442fc639aacc9ca1ca0cf50c8b4e43c6052dbb24ce5355db5a4e13fc30e6847715718961dd53320f10bb1e229db32742a45a80a930c9d16aecb663c4ad5a4f5)
(pk 5 9 0x1e52967280d532c7d3c40a726cd533455c1e21aa1c2729266583350f33d9752d99055c9d3d569))))
(br 206
(br 138
(pk 5 7 0x3c469ccd0db1a7394324699e234e66a260e96042a40c358d39335f50619920c3324ad3c4eb)
(br 194
(br 102
(pk 7 12 0x70ac60c32858132a0a1354302d094e72856dd116f1cacf9a50e11b21a11f27294e0ca93a1362fc2cc9d06798e50ba22b4e130d8169c354354e50b185094e728758e11a726c1743e4a73949d605590c918619e30c2cc32cb51fe2aeac9aa468618658a993e30cad067b6616354cc9157564d526cf1)
(pk 7 11 0x199364354f10d92d2d281596945944c19f65cb3054966284bb1a52fcff0a91421aa8994e728788d29c234a0813856944cb50e107934a7887096a08d38411a7f82e8613848b07929ce52b42260a9324f160455c78b2a19b2c6ac9b10690e154c7cb0214a0ad6055929c2947096a7281526481d4c9604f15a49d))
(pk 6 10 0x36216a52da51b13321bb6957b3344e44e4e50dd90f6641866c8b50e52b5a50b50e50cf2d4b74e4e119934a1ca3069cb62079ccf765991b30c76eda569ccd58c1fe2b5691696ad95)))
(br 214
(pk 7 12 0x169325130dfa267482dcc916a1a616a648c093931cad1810814e4cd3ac2427a819e9c96a7081d68aad21d61c2428c79b32d53965465465c332186ec9fed3ac666aca06c4c9604f10f495332a75a2a1c22420f2b49ea5a8d88619bf6041b6c0b2a402604605c51e51ead885687a9aa2263542cce122c3e4648c09c2618421c234a3856332a30e1b13e58f6046f0c099278ad24e8605a70cf963694d51633022c6788324b1852d976ccf154db133585)
(br 230
(pk 7 10 0x34204f84f96a40a72758758aca420c3384604b8b2aec8b1a2917b16333d5917155c3862b66cd135ecb7b4e6a8c08cb9a77d43e5870509ca1973ac31ce51c41f2728cfb4ec3ba25c5b16140c3af66ab4a1ca19e394d50f552db10355a544d950728e21d61972c465ca13fc8b2e217b4e417f364d56940e5745a134ad884d8e569d8758d65)
(pk 7 9 0x7299903e4ad829ceb1a581655d903fca1394788908c3aae0cca26bdb4e3c4c30690bb32a7f846a26539aa0f93541ea6ab3207a9b26ab620b9b66588b99135ed950d39fe1d629615a5885896e72b661876c428458b661b61b6364bb69cc358d65))))))))
(br 195
(br 97
(br 143
(br 112
(pk 7 11 0x19d29a378d68db5b41636946dada2866cc23c64ac666b322da31eb7ad235a1ad13cc704eafa2da535f52a42a473409e379360de0a91dc2cc1dca1155cd7b40e613637b4a18f1b434ad98aaf692aa68675ad1695349d36422c0bae091e08f09f245b336c366d389a0ceb4e4f88b056b824781226d88f6ad4d74c43c67443da75f42745347d3249b0db1a15fc27469cad6558533581)
(pk 6 8 0x19a1222d4694710a526c302d9ae26c81cc4d9b219d45411ac296a0b5455653a5630539b206048b69cd93a4ff))
(br 116
(br 138
(pk 6 10 0x4e42456518e31e19263b3a08b65409322cbb08b2fd633740bf85c49f6fda5045acab1926d98509921ba2865d8d963d1d)
(pk 7 10 0x744f116905d604bd0c09426e86c84e5952f5651970e167432e45826cbb594312c7b3a6ca3a0f174470837459604382c08e0a3a0bd8fae883e8584c96ad813c418ec0a72be8da2f60ff5f4c70bfb020fa226294c08da14ab0afa7883fcdd0c2b66066374639fe8e86e9130594936cd1d6fcd969414322cbd0a91e2be82ec5f4f11952fab491e898638116469263256558cb5))
(br 161
(pk 7 12 0x35a1ba2abd2b489082c4a95a57d1ad0bb1690f965c6642ed692c48f5f419a908df82a4bb76d69654f50caad20d6b2ed985db42a6ac62de1711712dcdd36417a6e852ac28a83557d0dd2fa584eb4851d0f10d9069de7694a51ad33ed98908669e2be816ab4afa1eac79761a54843126c9a73c470926d5829a6eb4a17d2ec6b46b57d79c0b53e5e91156b5b35a5831c706eb4add835a3b9e96ec0b12d5ad5a57d1831996ec735ab18379d8f5bd6d)
(br 206
(br 80
(pk 7 11 0x16575c898b2a2a08eb066e8f12721533fd850ff0eb3c413663a72beb520d2b0644d890df85d11d1dd83356beb3e29a1ad5bcd0b0a115176e58665ad09c99ad8aa61833847f91505a8c7385397b56558c33e1535bd850cd06f08f31c9d324e1064a2a0c193a638c19ba6c96e09d1d6455ab2fed082726381e4b7364dd06149d32ceb3fc19a02e8ee3563e99a7098e0e1334eb5f581)
(br 71
(pk 7 11 0x13a335611391a51f460d8f0d298f4755b0c0ba659431e5aadab09b216d5845b4324e88b196d5343a660cadb12b09366c8899a6788c18c19b21ab54cd33ac16d3656f1bf0ad7042544e9b2c08d286ec31d831bc9d05a8c71bd634e42c40ba3e8b10c931dc1011c7766489334e1)
(br 89
(pk 6 8 0x15c9b3641f458867d610ff3548d18f05709d16a499aa4d9e205d324588c7065b7e34ab196e75804ab563798ecb86c9630cd1b25fade1a536431c379521eb58d3924ce1)
(br 110
(pk 6 8 0x4e41922dda53642dc6956d3342d20878ae4d99a5b9c21c219660c475a52dceb06681a2c48ce35258c31d832dcd9694ff)
(br 35
(pk 6 9 0xc19d62b93e2d405727ca93441c24f8b70e1070ba65b996b082a4e131c27223a2cab61fe22617a7f9aa78813c63b2e13e1ab69cc70dec09133849b)
(pk 7 11 0x3acb718e0eb2dc1b2528325bf0eb3a6beb02b09961b23c42dceb0b15f43acff0d31a4a718318363c74c1fee9b3e176365833c40c95f5813849b04d9c22a62a61d63855b15c9f0604e174c8996e16a1c218924427cb51131632f6113c49b18e6a868827c7f9aa4d976f5844c60cd0b02584d90c70bd1b2538c08b0b4a162549967589c83644e8dec08d504d9b23020b5474b73e4604604d9535a5385cd))))))
(br 89
(br 242
(pk 7 13 0x5b40a9272beb6630ab1b421c245565078a9a2ca54d7d74c14d5a5b31e20db3ad156fc6045f43858171c3dac08c48c0bdabeb52078afab08bf9ea1367f85a9a55b5b30e10c09a516963d7d6a5d36ac930db066952758788549d65094e153614376c2b5a1536a57d1635b56f)
(pk 7 10 0x7a8d891e3962b85f5530b68ced992617d16d6cc334334e119c5b59f3acb1054ada02b936669aa2fa0576c4cd3ac1bb6057d15315c4e4a99267098e1fe1b2478534d8aa62b82d4f101dcf5534d914d384930e12c4079355850cd5f44e43561eacbb02be9c263805b8eed299a6c8235b517d44cf10cd19f604e1585d3))
(br 80
(br 224
(pk 6 7 0x352e98638335ed1d160cdd6043123aed2a3ab2836d130eb09b44cf11890c49d68ea421570ad765970ad0df9d6f68375216255b6057d)
(pk 7 11 0x5f4d5b4ac082fa788535a53849b171139594be98e0d55c44e436ca9b02a6818eeb8d958d6509098e1c266afa6eb2e362362c0839a6c9c20e6ab66c9bac48f686c86e86e9b2a986c8365cd0cd794e104899a16e6c9baf6b02a688989c863b02f684e4c7189485530c70d51216251d0669ba7fb56beb520dd19a5346858158c1e2b191a1e53c422a15a669ba18e3626e9b28e81b2454dd7643dad8b2eb1bae22a36236c6c4534db7258154d85))
(pk 7 10 0x7a85a8f1175890bd4e43647093905b4b2b667a82727c8e216d3d499365b10b6b5656c6249c9c2f29360b519a7096219a384624be8d28604c4afa2e81c5a527209cb66338be8c2dfb2acb8334595b16cc0cd195bb60d6d3d4c7)))))))
(br 83
(br 127
(br 89
(pk 7 10 0x18ccd47d856eccfb6617d6d45f58544c19a908669b61960976cc3022daa6669d60d55f431c355212ca3e8d584285b70d9f09905e0d5302d982db862c82d8e2c29cae6807132cbd03888536ccd3ac18ebe8c4824cb15f59f0234cd3546055317b70d85394a1)
(br 137
(pk 5 6 0xe55f5a91830b2b9a6d83e942e085f8594bd1832ec594bf3959d)
(br 169
(pk 6 8 0xcd1d62fe5942fa728c28dd32c18e728cb83947f6a45336dd32843ac5f5391395944780f132c7d6a4325953541262441b632d6f1fda905e93a196a6824cc7245812859d)
(pk 7 11 0xd50a53951f0dd0344892ca1428e9ba6c8588689aa7899606a9e22ca354e57041aa14d2dce53659d2ec16e668be9421621025bb3a7586d82354d0a59ca3c4d507d08eadae4b4ace832cf106ab9272a3e12e2fa638b28c0afae08cf8695ab14d395816741caa68d28e55f5a928493))))
(br 109
(pk 7 10 0x11f2420a6a182cc096449a67cb3e12667c599ea2ca0669b2e69660b733416c34ab6b822ca69c74c6f6742dc75d9d584d93e4196338910f92141835b59f037966c2b9e16523c3ee1851c42ec595a51f5d3734b3584e544c674be82fc66b2aa98e08668bf5b42fc454b70b7335955940b65b8a18d08b72cccd27ceb)
(br 91
(pk 7 12 0x2cdb30669662d2142c0b3a093364f544c3d43d40de7a966d98d282759d6843aeceac2302214f544cd30bd1a616222a6159b70c594594c4a2605b34c1b28a966e18658b69260d95b47360dc119b1816fce18c08ca80bf0b62299a4fb023982f4cd1653651360d9d05b48e9b239816c9f09f3658350ceb)
(pk 7 12 0x1e24742ccf50cd06045d5f55301431e49b1742c44d94a668e60b60fe3c4cb153334b33ac142142c186c8be94221e09e6a8a52cce544c366698788a92ccf50d586e8c70710b11525999634db30c4afa0c72da389670185f41cabe8e250b06e08356beaa62fa394684a960d9d3ac93))))
(br 90
(br 91
(pk 7 11 0x47489827c5b0e116d3ac9305d83d45f08db334c56c3d4bb1a52d275a260b29b289942e08758454b69d6398759a630639434e708d28d2a1e75926b1814265b4a16966ce11a50e658c45417a30b4a228df873cd9694b48498e68e88a9692c4eb44d9d0f504f86c866d58668be8e65b5833ad43)
(pk 7 11 0xf50d931215b0d91cc8f0e918f23c2fa478e6caaa61ea3343251531c33422ab48a527e0789b2335b35b5ab2cceb0b697d1fc2fd8307f19d2fa508378a52cce510f0d944cf50f51ab1390d509cb12c1a7e4d8b493958ce131c63c34a8fb662da2fcb4a3a0ad0edaa66cc4317d1215b45f59750dcd3d4d3027d0f3241423799603a45d2a56909b454c70b691e19623a54c8f734d33ac93))
(br 104
(br 161
(pk 4 7 0x5b5ab3d48e92639816d3e4d91c21f223ccd58cdb)
(br 143
(pk 5 7 0x13e394a6b661cab18b4858cc19cac08658639263021e218e729aa625d35f4ff)
(br 206
(pk 7 10 0x112708474933861b61c249b06cf81b2c188e8c62cccb0234e53849302dccd384db58c1a11fc7d0b306999a7096e07f2cc334e136d130e50b7126312b18364cb44da514b0639aa729760d90a91c26392619a6d8c19763586c8db1610d91cc0b1624e558cbb23c0b1604d299a17b69454d610bf214f119b12618e2386ac9367ce52ccff)
(pk 7 9 0x2fa898d99635fc6ad6d0a9ade0b69fed59e24548106cdab3fc1693d4bb36c6ac2341e3018fe898b6ac649b3e19a0cfac2c08498685690de6dac60e52a6c09fea68395690cd3d424c6da2618e161604b10e56243125852154cff5f5d3))))
(br 127
(pk 7 9 0x1892a6e9afa29a6e98e17d0db2cc2dea98c4860553475c1324eb4846045ec54d8153454d8507a8a160416ec1adae085e85f91a1262fc284d39768e9d208b176b1a3e6c8364b71950614a125cbd36c58c6a88f8c1ada354d92ec2ec5f474aa60bd26c2f46057d3a461417aa9afa509261535f45f4589536acb331ce5)
(br 109
(pk 7 11 0x728598d969410ad2832da53945953958c1a631dd30a15342cc16e3f9962a6639ca11f34ab68b08a10598e68fa9a6cb0214b1212cc731760855342cc34c8d08550d6d364f50bd16129a2da594bd48424ce51830b717e3784998e284594b686cd952da378a9b9e59b820a91152cc9f0394a158d653a42f45f55308ab064fa867585e8e916d0354932cc1423f97a379ca0b76146148ab5a16f3941f2c1b82b6b9e16f3941f4beba61815f4e958513)
(br 91
(pk 7 10 0x39431c6cce53846cc324214bd0c94559504e962729d60b18b2a267c9b22c67287098e0899a67a86386c8d3534e12cdd301b23993675826cd944c44c45444da51bc639a61d6181474594d944ca10d99135943ac312759cabe96d2cdc10f50ca9922da6c8b6b662fa5b5833ad43)
(pk 7 11 0xc93a47a82ccd903258126cc73842fa22aca8beb0222a19231d813a5532860c9050a2a6cb56599d60599b27080febe8b344ce504e4ad1622725f9c217a1763b6272d99362184856d50cf534c22ab285b5c10a9b022ca5b42858311d74d3f26c23ae991f58ce131c25c6582a6d58de6383987292e17a3948a98e15222a6391e11e0cb2c4b2b6617d605532cdc106c915594e93ac93))))))))
(br 202
(br 97
(br 173
(br 189
(pk 5 7 0x59418f45569064b3ec0ae21e2454d519d0f10c71e2d288996a5e88e8ce8c70a53748b364e9)
(br 180
(pk 7 10 0x4d84e98e3a6c78825b30e1192c08274235613c58567c18ee481537a5bb6ad811bf192cf8cfb1e3e86c8e147c5f4374be92e2fa324c70b518e34a3247c85aafaf3b061ba16abe85ab562ca1268989c9fe2722fa8e92ef3b1e0f9474d68384e9926c2822d9d3c44741fe469163e4bd67ce9)
(pk 6 10 0xe979ccf97f07899a1390a932c2e2ddb56ce8be9d27586cce183b6e09c2cbb7632e23e3a5df06499a1c26e86497d3a4591eac198e1d618e8e8324f11a60cd564e10698a54547d6743748e9a50c7454e967d81)))
(br 184
(br 192
(pk 7 9 0x11d3a431c1d24a9ba31e18f1f4a9474d905a47d5f4f119703e9d2be8c7863c7d2a4d91e2d2831c1a4b37642cc1c51d6c418e1c247867dd16ac691ab0e1b76d08face99a0b10b13a43c41d26395a05524c5b962ce8fa1d22ae3ad9d29515)
(br 180
(pk 7 10 0xdd63ded11d063b2ef695206acd4b3a3eafa788cb88e9aa32e38a0eb1f4e95f4a90f28fa78b4a0d8b1e748286cbafa32e8eb921971aa8e8d586ab521c36ec0eb78dab50d975f5a507aafa7896a33a33ab181263e8d691d2348b3a45ec33a5bb5608f2b4748448a9675973ad15)
(pk 7 9 0x6bdab63c28647c715b43664d83a49b19d32ca90b0b5e5b5ab3c43a47583a5970e9235e94545b4cb9af0c723e6a832d9d09b334d29e20a965c6bccbb4a23e35465cd39d2e4a2ab188e8e91e223a22616ed583adab7559d4557b)))
(br 74
(br 90
(pk 6 8 0x6945ec6ca4205e976c28749c967460d1d025cc93ac3acbd0970f52ec3a59776d7d5a45ec63c3a57f6b45ec31d636741d2478bd5f539)
(pk 7 12 0xe29ea3e9521215f44851d0c09b26e864818e8e9d2708be86d97a9c89c8604bb2725e8c09ba6cbda0c73640bd3ad215f5a515434c5ecc09d60eb1c2c0875966b486a8c09d61ea6e870a720eb35ec780a9385b36bc3854365c47c5d8599d6448388599d65ead2be83085d81c25496647ddb5a4384384b30d90ad37431ce147d816149d))
(br 52
(br 138
(pk 6 7 0x2ae31c244639161596fc31eb48344bd8924b91678860d431af286668302669a6d68c189c8604db334d30bd0a55eca9674eb)
(pk 7 12 0xdd0b49810b4a3ee4b5a1d61aa78b3a1af1a90a90bb3559776d692720b323eec86d8dd0385c565d576bd81067dab3ac3ac754bd817ed5bd2cfad2c09396743acc093907086a9e2898a18dd8bd86eb3ed5b3a75ad2e4afa4e83d4b08758614c1ac66db62908bd8ce8744ecb3a03894a58b92cfafa9c83846eb3a013a6db4ece9c28f80bb60dd567419f075beee1b06ce8fb87087098ecb8b31c347db37657d604cd))
(br 206
(pk 7 12 0x3fd630c961423c70d632fa1b35f59f1c3070c7d65db363c2c44887593a0e92c4a917b0e116a0dd3ac7093abe912e48b685a844cc9162beb2e78ad207d3c46141e22bad24e81f4166488a917a3d8920bd6843ac2a4e16145d335810b50bd9d6668bdb5613a1e27f82a4498fa1121542c4a92f4eb5f5390eb04e8b51d649815275b4224b7e33515)
(br 217
(pk 7 12 0x5f4265811814e41ea0ce67af607d65d810b4830a78b3ec0ac20b4b527098ee986688791a2fa0f1614e9ac62c267cbe874dab63d6924c38416a708ce67bca59848467d391975a57d070b3e1ea37ecfad2c1a861154742d4bd0b53e42261b55a47d2d57d3a4242d897f17f55c45401c49d31ce1584cd6051f)
(pk 7 9 0x1816c49c8cb87658154c19e24cc774c33458da117d2dad5bca5980f95b56960c6ac67d391830d4b8ad58cbbb6b4afaa187c88ab021c32d57d0dd1692d48ab0a748cd8385532feb68bf8bf9d363c3844558565d631b10b53a56908a9ba1ba4e8cd6051f)))))))
(br 83
(br 161
(pk 7 10 0xe55cd57036db30d36ad73034acfb066da7eb6864a3a2d20cd4fc2dc7a57d5a4e53fc0cc99a1ab335392957d054c5ead219a9cafacb816266afa65c0d927da505849f335ab0b565d5705eb4a67c2ca6eb2e0b73642dc4e42dd211942dcb5335ab4fd7302c4cd67c2f5690b70db13e1cc674833353f60ceb)
(br 143
(pk 6 7 0x1b6c085ecb30d9af6699e206db66366a9afeb6871c3357f54cbe8c287898154cc1ad21aa32c1656cdbb17d3c4b35ecff)
(br 89
(br 206
(pk 7 10 0x1155c43946cceb4e40eb73d9b054875a2acd90613970c3fc2c4eb6ac70cd9b3ebead219a07344cd90d31fe334f10910a9b0a7f82c59f10f19acda2672843865a1e28e36cd3023a2c89116d9b2dc3345c43e96e4e4a93ad811b30214b732c33419a6a9ca67a2602d846b3e31ccf394ff0cd13e1d7364b706b13e2dd9b3ad7b)
(br 242
(pk 6 8 0x27239a5a5856cc6057f08a8335996153f1152c2b480d2668fa19a2c2a3b0ac0b362fa1fe19e899ca30a7342dd1d3ac3ac7887fafeb888e8898eb4dc2943fc759136a47b4355c9615cd6cd7b)
(pk 7 11 0xb2816d79db30669ad5941d6b8b2ed288e8d8adacfae69f83f9470cb0669d663b2ec087347d0898f11d63e8429813d5711c93ae0cd7344551d17d0cd3acb10eb31c7d07596231cf56cd7b03f9a619f6048e8589ea4380d26a86ca3a18567d7d5a4336735cf0f909f1b63f83354766d616043d4658214cd01dc430ced99ca67af689814cb899a0b08e266867d615f4f10b70235b3614cd0604295391c4c70b108654db35f4e53fdd3)))
(br 206
(br 62
(pk 7 9 0x2f60bb39475a720f9475810bfa2a0eb6fcfab020cb4741928e83867fb76beb2eb4aa606daaeb68c0a3a05490a438b29b6169302dd8e18c0b364396e759a630633eab8c19a10cf0b715779ceb4557b078af6b482f4324f93642c4b4afa02f4cd3acb11bb3651560513)
(pk 7 9 0xa9afed88e4851ceb455690dfb660eb51c1fc3acd36ad9b07598e19a18e18e6cba68eb06c08758604b896e3acd306699e3c42dceb44d7b11d0b29b67588e8ff0abba275aa60cbb92b487447b13e4758166c6fc669470eb11d0db3e5b334d9f139075afa2dd8160c8f))
(pk 5 5 0xc0b361a54fc334d2adac1860d3f17d55c1267a93960597)))))
(br 90
(br 117
(br 91
(pk 6 11 0xb8b4a9f81ad60d6911d6946f1392542fab49155c4306d28398935a44e4951692c6b891ed78b8843c9358c2e20de6393f34c21d135a59d0b199a2c68785c5a509560c6ac192d289560c6b4fd43)
(br 79
(pk 7 9 0x22a2945a49ca7e1e2648bd87957b5c4cd08119d16d1c41062cd8f23c60c59a7e6c82a442ad21025682699915b4e4cd384bf15711e12a1c27485f4bd047afad284fccd13911ebeb7ec190608f3841af5a45f53960c9b24cc7)
(pk 7 9 0x6948985cccd2fa58c0be64ad20d36ac5a465b2eab817cc905997ecf88994355c34a66cb34fd4721c0de6484b8694ab9391bca532c1963e8be9d227e0a95f5690b4ae256c5a51d3848f34c272d489c9c2166294a91390e9054ad23d5a91248f31c93)))
(br 103
(pk 6 8 0x44c66834a52b122c42a463c3ead25d9ca02948d58cb33c42b45b4d90ab9a611f58cb33345b4286b697d76d6908e95a23a35eb490a0ad34c58cb3335a519d0930de31cb34e4e1)
(pk 7 11 0x3a47a84e4b4aa623e139705832dc047a3a54ad22fa9c92670851caba2607f2cce50a51693d47291f2dc17d5a59d04b87f5a4b30b4b3a0cb8deb19667286386c8fe1b2599ea499961ea1ea668bfb360adb1e1fd690cd0cd65d5754c44c5a45ec5843744d9b0b497b1fc4384757b1cc44c7288f9c21b889847da52727089c9ea37b665b8b485a51f6946946a423d7d5a51d076cbb6645b5a50c297d6bd691ad4e4f524cd3)))
(br 138
(pk 4 5 0xb12dc12667867966898f1)
(br 142
(pk 6 10 0x2fa60434c265b3694f505c563374374bb0f918e1326eb0202cc5b8fa7ab5e31c2b65b8604b72864c9bad29b20b70b750cdd1610b109158413e245a767581384cd)
(pk 7 10 0xf11211e22a83d52107d3c5a50b0834cb12b5810b48d22f65847d44c166a9811625dc92cc2b569354ff39416125cdb0f50e644c9f069a3e6757b0b31a747c754295d91ab56d610bd09f0eab663e88f8b6dd84f8638f60c76847d2cd9d604cd01aad9b32c78d98355bb63d6906a9cab187f9690e1ac62c6c183958f5a5c96745cca3867b561c21fe728ce9b1335c91611473060e6699ea1ca364365a73fda550d6d))))))
(br 216
(br 97
(br 184
(br 138
(pk 6 9 0xbdb1e3eb3a5b467411a6045481f59d59493474e90498c7b5631ecb8ceaae5edb32da3560d91f5c103259d5ecd3604eb)
(pk 7 11 0x8e86cd7f5b466c615bb33eb78d0af630a19a2da31c6165c5b51f0931431527f99eb1827cbd07498e18e1d26e94231e0c73a4a92f51d0d093e0c72cc8f952b68e08759660f231c6e9fe15a18e59875942c28794b31a16756d335811a90bd0bd6047ab0a0c28e82f581074b3a0248de5e86c8b33d474b4a8e95231e3d42cc5b8705ed0cb936d2875b3ac7a3a5aad21615bc11a5856f674604604cbb66185604ff5b4f1))
(br 74
(br 142
(pk 6 7 0x3a4648324eb2741927596ab48614f518130a594eb4841260b7264a13746bc614c094264864863831cb1594933a515)
(br 166
(pk 6 7 0x9c9811326c84e447c679b2b19f22d233ac085a54337450c60561364eb0c08c0b2eb48649390b4b3e0f96bd81365ed031cc95a44e450c324c7365ed1b4f5)
(pk 7 10 0x2dceb6042646051f1893027488a88a84f915745811891ea3a60e9155c5604dd7342d43648a97ace8b18192d29eab486487100e24e8e6b79b216f3ad15605ad6146744557b0b50cea726eb521d24840e931da51a55bcd919707596ad487a8694e95fdad1a50eb1d25ab3a18e18950c6d3753958d65)))
(br 52
(br 206
(pk 6 10 0x1ba11a78a9a0235d1354f103fd810ff4e4dd0d53a219615264b0278a9a4e85fc0568c6449ba7faca09d3ac284ff0cb85eaa6c29b6c08b685ed4d0b3325613c4cd0cd0688b4af678a265b515)
(pk 7 10 0x18331eb199ad485fdb36b43028f83c5810db23e668e21ea2d23c43c4cd58c67d816cd8517b1ab1973ac2848f9bac083c5810c09e216958c3e5811bd8f1812c230a302669e213931c669ba7fb9207588259f50d835a438247cdd60423ec083c4cd33d856cd4d1970a19e27f83c5816cc8a87c87896f0dd604ff3356d))
(br 206
(pk 6 9 0x13a23e6689c8325811126682853904891a669fe6e85084499a06f1ecbd0cd03d8de5e9622f616a22561324eb1390a9694244b50c78c9475153a42c419a589fe29a0a91f4cb324f1)
(br 217
(pk 7 11 0x17f1836040c90f550d835a463c3ac47cdd65c37418e47cdd72418e6eb06d4b02a686a56908d0dd6a56311d11f58d7f0dd19a1836a5630e944d7b59435665d6923e0f95a58319f3061ba8fb02b6858d830f11c41e2388b28e1af61d63c467ac6f29660a91bac082f650a2a8e9d21d23743a56347d85)
(pk 6 8 0x1e20f10c7375835a43526686391f375815341fe6686e8e90cd58d8108ea2a17a375812642d46d9f2c287c8598f124c3c40e25899a7f8a191536d6d))))))
(br 182
(pk 7 10 0xd09713121b33342a4669febf8cf8668f127c19a3a2296fb88ed982a472a261e2668fa6586c84f8ad33451cff5fc1fe4541ba6d99af487896a0db3347f91e06d99a1ca2266796ef48dd8a5bee16af2858dd10f90d9535e9694cb1f5836743567a8ff2e21b60b7364ff60d43)
(pk 7 12 0x668678fa728d78374cf60435e378549433742fe6c9eab88364334ff3759d4740669ca8991d5ec3fc7a83c5131eabdad23bec48c19d313e0669ea398342b1baa16289ad2226678fa07d32c3368985cda73fc7b044ce52c41f5616ccb30669af18312254ce53fd1f072a263fc1ca898694a91ca7f8de0e544c7fa7e1fe0fa3fcc93c59d6054d)))
(br 190
(pk 7 9 0x1ca604302e1aa618e5651f11d33e47c2cc166bda1e5b83d4a9159153604cd36c730bb0c09c254854852ac27888e8bd97f5642c2338830e123c65c3c59d54d81334c30b50cd2c433c0e127ccd1e219e728face8b78cf05389333ce52cd13)
(pk 7 10 0x3945c417f265817142968988a8d90d79b2ebae256d890bf8375895bc44c294dd604d901225bb02669c2cea3a16960c6241b2c4b4a22a113585a52cd7b0709ca32ea9824ce147c2ae4999f1cc39407f1d4e533d1306eb2e1b31596759b0dd23ecbaae2c21c2ceb3e35e159334e131cc36054d))))))))
(br 156
(br 122
(br 174
(br 172
(br 193
(pk 6 7 0xeab2a0bfbaa4d98218e18ef68bf93676823ced0d799a4db2237e0cd23c9f9d60850a1334eb17f31d750878eb18c418709d30e126cc370d9d)
(pk 7 11 0x2862e62ee3b2b9972fa85a4472e617b332619a6608ba8dfae604999b31d7308930de70bbae6cc9da030d8b74dcf1cd1731696245a58b1edc36745ec5fd8916766c11e2ec70b165ec2d2c58c5afe1b65db86618618c8b360b389b30de3008f2f4955a4c374d8b34c05dbaae1972036c78cf6986d4b7ec5ad2a1b1a0c6ba669873d8b06db16b1b12316bb86459b16962c62cbb30d6f))
(br 187
(pk 7 10 0x30e0eb60d9d0634dc2e660cc716633660c9f0549c2619da05daf21af2ed8d18d0745a9634bb6ad73031db12058336c19610663831cb726d833fc5e475831abfb5a658c19970e15e4c306a48f2e43766ac8f06a4a923e2119c352909026d86758332e3aa334708335af36d793fd53)
(br 177
(pk 7 9 0x1ba758bc86eb1217612e75aca6d86d87096a0dd5bceb30c2f660c770d08b2b52c58bd86db121d631cc3644b953432e658d48d38a66385a8c18cb9791b4c730c3740ced787f32c61c6259707f1ba385ad19709360daf31cff08f0d791e7580a169c935e46442a46f60cc736d53)
(br 197
(br 161
(pk 7 9 0x3846e85b9a616e12eb79b6e0834c594b95e5f70c69b63421b6df866da1197624b75a41a636cc50ed1fef1af2e18b78b7b5a1692d46ac5e5e934c59412e75ade6d8de1d63b47f93605a9c2618619a61721bc2ca699026db9e1b61bf5a41b66296f7445a4e6acaf283ce5caf25bdad635a9)
(pk 7 10 0x31ced7042e434d697dc0db3346856916531a2d22d2b292269ba617666c0639dadfb1ab2ae6d481eccd8cd0bb03359d1edab36cb30db34c19d3b5e305bad2e385d8cd0bc8ce7597b1a10c536c6ead2d5986e182ccff06fcd370c1c129d735bcc19b61b60eb2dc6db0633ab98f63561b624d830c70810bb19ac68c736d7327d3f))
(br 202
(pk 7 11 0x306c880cd6349f36c66c382c69b6438705651e366c070dd76fd9d1f413e768629b6cd98e75ae618e17f306186df98e04d98e4f81946930ccd1d91d9314cb3b46a421c03f9d676b525989a0c7754215ab23cdb54c04daca7699a0b7594d303acdb3b57304f8c309b594ed0b538430e2142e6f4b1a5b9a60c68eb5cc6bd6f3b4c39b6d4861860c9b3ac3525a9c219a186214b734c3ac1832f4eb1bcdb67543)
(pk 6 9 0xc499b06d9766186da8618d18d5fc634b7b2ed6865d7f1ad5e59b074d7906d8feb7b3629861c61d976b5d90e18fe2de3b8db21d53))))))
(br 166
(br 118
(br 84
(pk 7 10 0x17903e94a17b70465dd51b426c67c5cbaabc87159709b2142f2a98b97558131c16e31254c9331cdd0a993e06cc432e4a993e2dceb03cb6a0eed09866685d8754bc906c18bc8cf9d55cc302b9966d58f38cf9776ac3ac6ccb91771858327c6243acc530c175204eb1811e960cc754cdb)
(pk 7 11 0x1671fcb936c05cd8d2e47f36cbb054cc4b6a1e4362da95a0bb59c5b8479c25cb1a1891b46240f25cb52172dfb1aea98e4a8cb854c936fc24c4d8595e456460427c05a2c926c69c212613e1db6256736c9131427cac99a0bbace6282e6b3b3e658c885690a2ee32eb2aea6384f81362993e2181adab2cccd205c1))
(br 97
(br 195
(pk 7 11 0x35218b60459c4c9766c8698639c21426e8388bb18b07767c733658d06cb9a1b6604cd06d0e6bdac4813236976c88639775d5fd2a467c6a4790e119f0c8b56c59b2368638d916e073364a55ec59c3343358118d19acfaf225419a0a1364e10c08c0b662a656d8f3649b5e4b38da3bb5a047ba6c6866936306d981b2e5ba635ac585a58b7a4db05d94209b3648f33a17636ae1ace0d96055b63cf9)
(br 188
(pk 7 11 0xeb049b3e18a6d8e16cc38478856c8d3640f22ec36cd9234cd0e118b0469b21b270b663480ce6c93609367db315363c60cc756c6d6b41a43fc53831d75069335b37041febb81267087a5c84986ec931fe34ad20369267084686d0d201e8ea33e46beace86858108d1fe1b3744a567d5b364770ff1b37057b754a9)
(pk 7 12 0x58c18ec585ed8b29cff18d3020bd8dae083e5c13e618ec18e085cbaa1eb020da0f96a5d55a58b17706c8da4c81b64499a2f662cd93e5916cc0da87a70ad23026685a4a90ad63436ce099a7cb3a0d926c1f26c9ba07098e6c8da32e19f2cec1bea059b2e5cb020dd18e1b21b26eba61b218e3e936c5ad2ea8284dd16711a6c82ec509ba09b73c879b2d5831ce101cc8d1671dc8f364b963495)))
(br 188
(pk 7 9 0x36ccd0a50c7284d90a507936dc10f1856c0a428d5aea0b73140da1fcc736c2dcd37048117708112663849865902758bd96e01c99a1fdc136ca90cf8cfbc61b21b65cb0210f34c6b4d9814850709960e10bb36c850d9043db32cccb1b5ad6341c21d66d90a0e10b3364cb1b42dc498879a60cb0cb6055317b0bb67c8d364a975499)
(pk 7 10 0x5ecd4b660ef9b67cba617760c6055367416931ae19d336c165204b70f90816b4db34d8b08d15216e1a9364c519f59ccb04294233eb3859b1631a70c595d316558c634c1ace0b191a6cb225d9b60b73e4428c8aee302594604850db2f60dd2dcf96358b34c99))))
(br 178
(br 118
(br 102
(pk 6 9 0xb9655c107d0e096e4897a09f05cb8231a58c6d235ad0b90912f5e91a470430426c9119424456c5d91a5c8b995b66408798d19dc12241c45c9225eb4206727c1364f98e1fe18a2cc9f32c27c52c18b23d6f3acb336c81)
(br 109
(pk 6 8 0x368369220956a42646d0348b9866e99372458d0b38c6a7e2ce31a9fb322ea3122658d2e407f2dd430b38fe2dd3f2f4913ac27eb998b18b177316e0ace2ee2dd750eb0c55cc29d536a4c7)
(pk 7 11 0x71255ad026c6727c7906d1ad50c8f0b304ab525c81e49f1261a924c811c10931242cc61859bc2635a96b45dc2455b0390f203d18b0d49320424c3c8dad4b325a98e12e0c30632dcbd3ac304879760c32b4244bd31cdd16706d18a1676058d01e47f24c2ccb39fe5a85e8ca93e2ce0da2d5a9181081382628f24998ea983b6d4ace1831953ac6f5e46fc1bf1bdad5e41323685a902d4b3218a024cc76fda959cbd56ccb)))
(br 97
(pk 7 9 0x878d687fb6ab3b0218d1e732e668ce2d5951750c12d41c2ccb3a16a26c7f86b46936ccd5e43641bac4ac60bb16ae78ce8b55bd77031e70b3acc8698568c10e12d4776b57918d0f918f254634d908d08d0732548f384b507049722436c5dd9d5bc1b63497666b2aa1831ee9b0204a9b25d83649f31595070b3a34290831cd30ff69c0c734cad1bdad5e55b)
(br 90
(pk 7 9 0xb71265d9963843665b9a60bb90269863c813840e13fda70d30c738599674047b667590213e13e468479025b99abc816e2eccb36432c498204cd27c3644fc810dfb5a4fc9304099aa196e75843cc6b1e15a37e46887b1e0816a41f423db343cbd24c3aee78ce8bd9690c75e5b356c5bc21c7f1771a96349550cb734d95)
(pk 7 10 0x17616e374d916718b306c68a99b26d8c5862c62cdd74da50b39b61825e8c59ba2b65dcc5b9ac69a60dabc86d9c101666d99ad9b160334eb31c2f46687b4705836ccc56357306c8cd2cc2046d98a32eb9aa6ca82b419b35ae08d2669b62ea6741ad1a4db335535e4a7))))
(br 186
(br 118
(br 102
(pk 6 9 0x15318663952296d68e09791ad1977059509f15332c2eea99b6d5813631d9554c0cb27c9b6b60120460cc6862b321990792e5cd5dd5919919f6345e4c70bcb0650dad0274796342a4c730c19d36661ab61763ad435dda1)
(br 109
(pk 7 9 0xc51892a462450d771fc07f6b4796345dc52d892442a45c8548b90970795dcc50970a912e2497ad481fdab59c24430d372dceb0431632ee5d86184f89f90630d9b0655d55e440aa6f38b184096354c564c374c2a4bc811e548c5654bcb522f230cb760cc7)
(pk 6 11 0x5b8c317616e67430c6a430c2a493625db59cc70790bd18a13e3c85690a758b384d94a31207979c314c48daa98a9ace498b38315a95646246548154c9f16e63814aa9b8a0b3225892d4cb)))
(br 188
(pk 7 9 0x79cc086d9810b921e06936ccd6555314b0758a5655530c76b41b21b5ad19d1a652c8174436433e1b5ad635892d42a40ee24db333a19d04e936d69b235a342569a6ad98e33e1c127490b2a1952747046c8da13a1b613a6c8da34ba22b663d89634c3)
(br 195
(pk 7 11 0xf91ab07cb82c0aa62a6bf818d6249319d2dccb0d98a1aee5b9a65a835647b223226b47c8b3b125087041671dcbb36d8d1ba1d91ab6a58d65460c6859d5dd4307cb1a1816445eda93742a61f25bb9a628c08c682f4931ad1f4dd6a56706b5a97442f4549fe6859d56cc3)
(pk 7 11 0xce82948754c1024f8102d68e65b99a13a15227ccd364312102879262ee19b23cf92dcd30d317f54c322e9865d8d18d35ae3b8234854da915918d3e4a98a9b22e985989b39a634d6953705b307f8e8b06306d098e3aa1a626cf95646acb7aa6ce94e2ee286d6865d8f0db2b2d4b1a18a153704c70cbb525fd8d6cc65c6cdab0ff060dc167d435dc2a4c76741a65e8386eab42548bb8699f227cc556cc3))))
(br 188
(br 144
(pk 7 11 0x36466966314db0d685cb2a6d84686acdb3fc65436c516cc3149b7a46ac365950a15dd8954c50c06cba6469727147701491a1b3234b965437e182e095a1b254c9d06d99a07761cad9b24683c6e095a0db2ec36450b6646869821d8f54c9d1a5e903c6efaee2b6cf9b21820a17a456c7b19f63c27cadbc66c93ac49861a60fe654db18a16e56c0d26d8ca1fe789b21b61e26995a37e0da618d30bb1b22dcdb27499)
(br 204
(pk 6 9 0xb22cc54cb984d8b51b4ed1a604686d2ed9f36c99013e329721665298e0c78ed0879262cbb2352369860b21e4c72d4e1)
(br 214
(br 54
(pk 6 8 0x25c3848733ed986c8e131c32c19a768468ee6da960ed334093384c306199a6d8eea187d4771d17541fc63bc635237e2d5af15b6ad770d999631c1a731ce104c9b20ed31ce126c7760553)
(pk 7 9 0x1265c8f2364172429320ce15b30cd90e11a65996a16e06928436c6c91a6199a16a67c10a4d88d0d2668214a516a708668b30930c72d4176529b60bb2343499a5c83a768698f1831d5b3641a4db30c1766d9322960c76fd530c736c54c05b8048d1a4cd3b49d))
(pk 6 10 0x30cd90619b2bb86c84e8d24c8a19c21e51e44c819a3644daeea986c8bb1824c86ad770d5b0ea198634ba23ca1437959f1db4023c661de55dd89))))
(br 172
(pk 7 10 0x36631475431cc1bbe126342e3816e69ad2f1b66c5870d7b1811c762d7f07c98a1996cd8b6d434c668628c5bc60484931c4c5286c793ad49860f211e5c824c9f09d30de90b917616727c0eeb39866385c85c97616e1c24980ee388f26198eea9b6060986b385d8c12cc18e2ed7f0c70c730c9d36c0d2224773aa31ccd2f45dc2cec4b860478bb6fd771b515b5ec6d4625f15fdc330c6fd83664ed)
(pk 6 10 0x3666192a62c0a230ce10c548456cf90b504e986d097ad48c19b30d362c6b553049996126674e10c497a36a644b734cb51a90e1b3eb386a5ad0364bb2dc624e298b24dab1a11b62559d50c33abb8d498f6555330d87)))))))
(br 127
(br 178
(br 161
(br 117
(pk 7 11 0x6b25c27ecb8234ed19554d6f21ccd1b65981adb30e3b0627ed983616f18c1fdb376c2d2b186cb660d6b8ec5ade4596e17a15a2f4db13f0bb8b65e48d0b79162f428421cbd2c4b53343345b86ed3f2f433579364a70668a7244bc8bd053b2e31a2548f364c3)
(br 97
(pk 5 8 0x24c7358f2442b45747717a375690678a73b42cc6eb1a6685bc3398933c7496a17a0a724413d97374d9)
(pk 7 10 0x1622ba3b4c11b215d1a53b45a4e51b2cb8fe09122c31a489da2de1225f41dc8b1fc284e12d46543b5bb0c48fa384b519d05eabad48215b565569394b315d0ceb527682b579056af20fe3055d5a4e5050af26c8bc82e46548d3b458cc78f187b79ce119c6545f4352bc902624ed1fcb524c62c5c8d398206919a5e85098231659a2e0b90bd07f2e5690bd364e529cdb)))
(br 169
(br 192
(pk 7 11 0x15a0ad5e4a71971ba8b8d98304cf0cb18e58bb276810a6396235a2ce3a5b11690c318e50a2e6e82c429c951970c13a4bd31ced097167142c3876856af26785098e19e17933ca703498e769662f26d9ca388728e89d276406e9b2c79d21d276ab60c33a4352adbb6bf83a4284e52b43943acb13b57926c1422b4fa99a1422b54d0dd05096666a2e15a2cc2b4930c70c7764b13b4e1)
(br 202
(pk 7 10 0x66ccb86c59d3341f4cb8eb0db39408f3b5a92d40db2cc811c2668b48cd91e2b6cbbe62985741dcb317e7082f4db0b507f2cc709967586b4db03f84996ad48b799722ccf3941122f2589d62de7099a4381da5aaf231e1c21c23a4c71ad17a6cb0e0e12b476af24580c692a6390a0e960cb53b42443a41fceb2c4bd6a5d9)
(br 212
(br 236
(pk 6 10 0xc186e8304dd45caebba0ba98d5fc772c20a1374910e45f47f0b495d30445cd903649515d74469244710dd17d0c70cf2d58d3b4e1)
(pk 7 10 0x19e6088f19b069186768638e1334b30bcb2e0ed5e59b15d1e73b49b0850ae8f2638e5384b9024ce930c07730c5d1790e2409da09333c3cecb98e7096a2f21c20db744c12cc1cae886ade30cf1dce12d46d0608e132c66d5d0b90ea9cab4839466962758668cf093384b55e4870e90bd1f562491061bce5fd170e119b6b41c266b820e55346f5e4a1))
(pk 4 6 0x1d21976cd9d6c41b1335f5076b76cc8ec9bb65d79))))
(br 177
(pk 6 8 0xe998e2eced0db1bb2ed17024cbbbc6dd823cbb0cb1261d524ced60c665876cd7918130e0489b68b86242e5a9754ed6ec1b28b8ed6d54d)
(br 193
(br 97
(pk 6 8 0x6b473c6b5e76ccc70c70e91b232e1d2e3ba20e92ecb179d950b70e0b8ed6866b76c38574dd07686e9366386392af481ba4d98e3026a4950569bae88d21ba187254d96254d)
(br 73
(pk 7 9 0x2fd5d05dbee1c179d7952c0e5535790e9ace1ab59db10328b131d793b418e73d8b2f28bb0227e13f072b82c38588e0b4a76ab65bb2a32a2f2a58608b727ed585e8a71c15e431c18e1f8a61ca31d4d0d5ace9f9da19d71d1779da9)
(pk 7 10 0x29a3743645a9c205a9c25f8e38bc94e0a171c539025b9d60d9394bb03b49b0b729c770b70cd3b4364284b73848132c15a2ed1736c5348b95d0d599b1bb1d1704bb0b705abaa37b5ae7af21670b15e4ed17945d81063a7e19d71d17038458b76f38705e76ad796a434a176dd82982ec63b8e6eced79d5b65483)))
(pk 7 11 0x24414223491374cd1b218d31e5eced0bd11e1b22ece965430e1c4bd1ba18e2f2bd9dac0ab617b31cc380da639c214218e5c9ca1a75ecbb8e098e66af21d331eba8394cd61c17b6a4c705a94e2eccd3b53f1f330e0dabc86ed9d02d4bd6a4e90dd8c72d474af22f22f6342d2bae0933ce6398117912ebd83357b235bb3b55b30db3)))))
(br 108
(br 166
(pk 7 11 0xdd33a0b48fac58ceace34823d9f0a71a9132509ba4a8ce9530c8b0624ca998b15359c9915b1b54841c456c8b0d49322cec48c5b020e630238b5a4a9ba61b0e302312ce8c4863b2ec585f854996a98ce8bb8fa142356c5850981052ba24692a6e9868b8755ab054b56da8499b50cd0e52ec394a1674a70639b51b46a4384394c6b521ad38581674a154c3163e85d8a16741321a5b504c9e23e8da3aa5dca930d79)
(br 198
(br 97
(pk 6 10 0x1691d31424d97706d11e3a45bb520953a59519d035acf8cfb664591a49af21d231e65c8b0dd28433abc8749796548d54c19d59cbd0e96555906d4c15e40d9ad2cb96f22c3966c59d08f362348ce5e8b795925543)
(pk 7 11 0x25462ca715b0b3b122ce5848d24d870d4ac20bb23424cbd5651706d98222e584950ba9a57345849522e5ea8609514e30245bb20bd6a4498cb0a736c284745a96740931c2d497ec7b0e13a1c26383846d32d170a719d2841c2167275816d46d5e553))
(pk 7 9 0x29d43734bd0e956c334135d91771865db3a34203898ec0a961812859d0409e266af216e03397a6185e89d1c42ce6e85db3a548d21420a72f4db1763fa2e1b656c2f2c492619d2f43523e83eb3a748508e1b5a1365e9ba6182f5810bf0d4b3a5e8b39baec82e830cdd624a154d87)))
(br 101
(br 206
(br 169
(pk 7 10 0xf12f46084e9791b358cc703047f74d6f0bc95d745c50cd0cd18331c77534234568549c2152be8d581fdab1dd6708d0ed2c470878afa356605671645745e859c7f3c42ce3f9da1da18d2944e98e70966ec8c78584cab360e15e43ac78b2acb8fe32a604ad8cb8679e218d334e15e56f21c1d631a70af20668815e4eb117385c90eb17d0669d6385a922c385176bca1)
(pk 7 11 0x22e2feac81dc3b47f5ddb306d8608e15ec5b16a0b729c29ca93ac1c26386f16a04096a3b82f49b31ced0b519531d1720c32a176589da14e7585483847d03b93a13a548d2c48768e12c4c724d831af0bb3b45756f14204998e768aeb12bf86ece18f15f57958c0bd22cf10668bc8b22f4ed2d429c20c539522de2d4b73acc3))
(br 192
(pk 7 11 0x22ccd063b5a052db322d53534e10132328a9b6a528da76821c6348b33454c0d694aa9916669c22c86355b17d60c1d6d58638ee1ab3b2768d5b0ebe83fb1aa9ace2f218d54c8b9c222e6e88b9630c108b3acc35ec1ba8bb5e508d9866b2a5e439ed9863a9a09d0a9a9acb98e4c865c9d043aa666a2e708664a68588a6932e683058917d0bcb5ac6aa6da8da1c36341bb735915bc1cd3047f54cbd3b4b3)
(br 213
(br 169
(pk 7 12 0x3face1670c6b9ebc9616b40fed7b2e17d187635792946d1670eb07594abe836ca56357928406f2ce3f96606f1fc2fa21c7d7241fdaf0b790e07696abc843aba61c7f135970b50a73ac668498a68ae89d134b376459c29a0fe599d63857921c3740815e4eb53461c634708f15e57d2847907683e83e942102439d6bc82d56161ca56a416a2682d47f0f115b3357921d95)
(pk 6 8 0x22ecf8bbb662c22fabc85dd670cfb1233ebbaf2a6b061d62f20690ce5394208d1a46d33406eb52c3ace14d2a57956cc3))
(pk 7 11 0x1611670d69da33ed9af26188b86356705db3e5bcb33b5590c8afa14216f22c3b4cd3843a6126d9af23b4376bcade3a6c3afad482d45bc7710e5982d5e716f21c58436d8d39e070b1ae9adf06af2caaa60dd06698658de719c077635791636243346786e8eb294c367c5e430c8b0bb24c2ecb761d4d))))
(br 94
(br 206
(br 174
(pk 7 9 0x3166d8c5b0635e0c7335951970c1ba266afea986bc625975bc30c6784896e0eb5bccd62c36c22c7592aca85bd8b09b5d431ab7b12d4a8618e5d45a5892ee16766c1e370d8b30c1b6b4a86c68b1ade31a31c29ccd0e50a73acb760d59)
(br 190
(pk 6 11 0x18e342306bfac6177754c1ab21522c41ad29ccd189059aee3f99e768c1a2e0339da5a82a4a73acc350c181306e1bb230e19a755b11a40fe0c72c278c69605b10dd2c2c381e267bb2ca9620639ba8b98762553)
(pk 7 11 0x6a4a983758145c30c348469812c466da11810b51bac386ea2ee8ac20b221416630ccf2443a42ce609b68bab203eb520dd6a49b2c42c6bbab20c71fc19aa1b425645641ca3eb5215266b9a1ca2e8b745c1bae880ded5986e185dd5b60c5a412263ba2a9b0e0f12441da679522865b82a62d47f1e75bccf0c30c358cdb04d9da14e3e82ec7d3a4c76a430c0eb3423e952538b7833ebb8b150d972cccd65575)))
(br 213
(br 174
(pk 5 8 0x59cdb30632a6243523f99e12e1da47986a1830c1973c4871cd5d4cf6a419af282cc67b2e765a964553)
(br 190
(pk 6 8 0x1761a933c29c679621d219a348668b53b43749700eca529ceb30d43071d8158431a8bb520cbbceca90e11764430234861a2e61da928553)
(pk 7 10 0xdd32a1ba8b81a53acdd6040cd605c57342cee286eba254d870ed1e236c1622a99a0b53b4788db24d950550657740c32ec66b02e284a8a9b06cab62b08e08d4b1219e568a99433740a717630ccd2c5cd0374c30c359d530dd50d1706e86eba6ad8599670d4aceec8374c3322352b3942a9b0e0a9997735a902c4ed50ccd65575)))
(br 192
(pk 7 9 0xcd1d2ca863854cc13751703acdd63cd28695830cf30d593b432276822cc70cb98e8b830da52c63aced374162e996132e0a130d5b73575072a2e32a624bb9da0c3ac2c1a96306059ade18eecba60a92c4e96441c361d8318765d6754d7d)
(pk 7 10 0xd48b3850cc36a43c4684ed08d36c186488eb3749318312a1ba30c745536a5b15841cd624ed0bfb9a063255a930d590b11861b6375170568acb9a678dd3b4b3872d611910e561c395177f40972cceb01c4b12cced734cd5d40bb26cc308bb9619e588768973ae11e67833c1ba33b06cfbb21da25c60dd70479da67bce61a8632211e3b459d876a461c4c8679d92c59554d7d))))
(br 192
(br 73
(br 166
(pk 6 9 0xa90d09892a6548c5822d535e41b365d533b4e10a9ab62b650830d970c360d8b374c7029c65d533b4c70dd30ceb1790c3b06c4833c63af222e16933c65cc75e5e354ce5)
(pk 7 12 0x1176b4c702b62dcb96b4306bc8c1b3a8b98e728758539ca568394cf05b9622a60b90e2d68a9ace1ab6a059962728d0952ce98e7687584e8a9a2e1892a4ed31cdd0c30ed1b65d854cdd0db5e41866e9da6082c51706d5ad5e44a9c209d45cdd1671a50e136abcb5a0b730c953b4c763418731d8307687698261ab21c760c45d9716161c37461c8baceb4858cc3b0665dd954d7d))
(pk 7 11 0x6346683484883898e6ea9a0ad986382e398e48402b64e98ed69866e8254c31c2a6922c3827416631dad39477034ece98e3bb420ca4841c24e83f2748990cd3846d2b5ad63415253835a1d6c7aa6459c206f2742643ad835dc31e7089954ce5535790b10c739431ccd0c319731cdd0770c19caac863aa6be8704c71970c754ce553517))
(pk 7 10 0x3743a46e8d21ba16f1ba38962668334f11baa68be8395a90dd30d4d61c186669591895f410a728619baa6a2e067986a68d9819a67962162be8cc8384ad6b58d50c754c69890c699a61a9acf872867ce55343c4729622426758d6a579))))))
(br 117
(br 174
(br 178
(br 177
(pk 6 8 0x18b0c71950dda71bb0ddb3a17ac5b5ab78c597960c362305d70c306199a286d49da2de1fc17c449865bb8e0c11793b4c36ed97)
(pk 7 11 0xc18c1b3a3066d85d5833b41da1ba09e63926b9831a6ad9d2fd831790c31ad1ad0ed6ecc35bc8b1ab0b92d2428b48d5afa6b58d6a54362c10aa18a19b62a627e65cf286690aa19da17a2862e41724099a0b518eb9876dd954cc53b5c102e69f84096a498668910538ce34860dbf3763b2598bf97321c812f5b102dde52fc7a4448ba8f2b7e286dd9021734fdd16a5ab67595))
(br 185
(pk 7 11 0xcb19531c2b232a6d8d32dc0ce98eca9064fb7e31aa98ca827b3607f2cd77063b36498392be90e31cbbaa6cb8c18d5849b8ec6835649ba26442dcb3b1a01aca136c730db24c2e4c727dbf1830d8972d086d8c19266e845b1acd8cd86fdaf0c1b160fadf9261a91bf675e766cc76553f)
(br 101
(pk 5 8 0x2a60f190ea9b2ebb816a112539da618b70b194216313e76aa6306ac89a2c609f3b553027d8370d5918d9d)
(pk 7 11 0x18313459cc18c1a869fb1631616e1d765c9550c5f46d85f8b797d65c36d3f795916546a42d2f183b48730c2d2f2b52b78624235ad5bd630cb9831ad5bde51753064db2a16f1c574595050b0632e76ac6a98cb866d975d450d6f0dfa866ed830684dfad237eb79a632e1b6df83d8dd9b6b7a8609f24d8362d3f1830dfb0635eb18c5834c7f63412e2db06e18c60a1b1a316b4b7e5bc31c21463b4a0b714e6d85d49331c5b60d3f5659d))))
(br 118
(br 101
(br 169
(pk 6 8 0x605611a4605d90a52d4970c714d1610c51b49706f17926dcf60429acb862859597734595791b56324c7641665e99560407f2cdab0c1af21662ca6b579585811b49f)
(pk 7 10 0x38663826b7e4f859cc131a37ecf8df831d7979d9524c65cba821c639266282ee67d8327c22cc0926bcae606d6042f64b8314b90dac0b6607d6841f5810708f20e13359516433e608da4f86297a6181e4184a50a520429462b02e085ccb319158c58c25c3faf65b9caa68c697304998ec185284c88d0528b26184998ecc84997a6285cd6f2cd59))
(br 94
(br 178
(pk 6 9 0x6292618124cb718616618a18a764b36046756354c60c60d8b0db0910dd264b70f3b0610e30c2544896eb78c6d686186550f0fe5bb2ea1859d8305ccdb0b30cd224b767416eb998a19733429c2dc3336d436553f)
(br 190
(pk 6 8 0xc08729772e6b7829c4fb7ec18ac827ccd6ac5dc1524f98f335950bb9b672a8632258c734c8b021812c5d90c56fd53)
(br 186
(pk 7 10 0xa98d98cdae6ac8d28342629bad9b0218a1a7724e0b3a1592a6b985659b0c37059d11c35ae08ad0c331432e56c5315b21d9d5fc1ad6a46b5c13341b6e095a2a6628cb8cb96619758c6ac30d972cc530b119766c2c5ad21d9d6cd9500b3655ab36d53061b3a1ab2cc7659501fc53675ad54c64465cd68e56a5432c416f3146d153375890568960c5764b9565cd)
(pk 6 7 0x35a0db126d5a7e1af2cef48d2854d67375ad60435a488b7063d43194cd654734ce8c48a502e4c36958109709730d8f36d59))))
(br 73
(br 185
(br 99
(pk 7 10 0x708b189e18a1c2378a98fe2682142a65c9ca33654d99135810634cb9c20532e5a962c5e4a9860d8b0b90dfb36e0b3ea6b020ba9724fab23c84f97932a1376241c49f5645646fd9f0589caea84dd890a727dc153416ac69750a6bdac0aa6528172c6a9a0625a576d750db09f62c394ea84fb82f6a9ac08cc8cd8c4b4aba85a8cb966675656553f)
(pk 6 7 0x1520592a49f0b31fc152538c68634ad18d2e49f36cc10204910ccac26d8fe18d56c5986e8b5254b70a907054d604dd29cc5))
(br 192
(pk 7 10 0x7293f33627eb2862860a7ed585c90f0790b11c218d704c51b467054af2564634df8dd56d9f30cb18bc98d18d67c31c62cb90c56341b40da61b7e1cab2b82a68c88c685348f67dbf5641525c83154d29c1ba6096e0c5594e78b3823cb927da529a63a7ec183e98d0e55345d45344292a16631c29c69cc726ca907f18232e69cc7394530dd0e130c59c59858870936bc98e29a14e5883f8c7384c51b553)
(pk 5 8 0x1bf31c31cc3034adf98ec1a7e0cdbee1a92cd8d0629b6ba8a6a9b2a1a75e45e5970d38eab2ebc8da53563)))
(pk 6 8 0x604db02344f2dc4f8ac8bc85996ecc85899f394a73340fe29abb9062dc2f25393e6385b84c89f26e6d815ce51530b722c26e5b8fa5383945509f16e3e96666853870870b064f8b731d65))))
(br 188
(br 166
(br 192
(pk 7 9 0xc1b9e18e1d5704ad0e5674a50714a531c0da709521a632c5385c8a531ce524c73c14272865c67ca76cc73dc57549310c0b91f4d91b3059b663687059f22ca5137053b82364a530c2cc36659836650986ada6e5baf62a636c5d406cc6943c937446d704c5)
(pk 6 9 0x70cc1b1e18a1e578c755cf5945cd8d1730b76ac27cdd94ebdb660b726c364395a92046186cd7335ac6814a618ce86d9661d5294c3365b30e094a5f41fc1a90c5294a1704a736d7367d77))
(br 173
(pk 7 10 0x13e16e6c82dc6ad9d1cf0d3196b0b5ad9aca35635a09f32c27d7304fb3e6194ad9b1a062b1a0c327c498c6b1ef18c68548b29cabd89098a5b95a0d9aa64f811ed9b1a6186196e66b020d6af639a35a33eb9916c691a08b18e4f8b98d32dc27c21c4f94a2ca0e6b998d2dccb1d517321c1ca698595b3795ad31a4995a03597e32c810d927c2e66fd831a65b8d982de6590ea99160a532cc333595)
(br 169
(br 192
(pk 5 9 0xfe35a35a4858d6fc43c69dcf1ad242c692632a35a4858d63c6341d234b2a6d95a14a2c465c14ca726ccd)
(pk 7 11 0xd906c8da6b431410e3643146d744cd7140c359dab0a75ccdb6343ded580528def190ed5996be836ca106bd835f4cb1830ce926cbacab1863831dbf0b7ae6439963561b56b475424cc508b08b3649b4858d2341a6d98db0875cc6b41a65898d5cc9309708b08b2047f0394877558f1991e26357d32cad1970532940d6d98db5941165289f02c56f20422c5394a439960a736cd933595))
(pk 7 9 0x2dc36cb317733253b3a37e5dc37e6d83499acab1a1821ab65460b3a0cbb2aba8608b0b3acc99ab2814a5399a18a5b8c68be83957767ca736cc7830d970cd1b621833a7086d99acc98ab294216e14a32a90b1a16e152ce86185993e1e708f67cdb29c69334d9))))
(br 202
(br 97
(pk 7 12 0x7096ad68254b52b460c31d5b23c31a56b0219a0f156c8b1bf2a40ad19a2d48754cb301f4970cfab64584b9522798a65813e31e4a96a0c548450ccf8c796a22c956348d19d19d56c11a5385287d1a52119f2a4cd3643344b87489770c62cce94a18a2c6b78c8b06c082ea6350f2c2628cb8cbac632e2cdab6740cd21cb32d414c36422d8d1a4589d2a98538b785718c12e5394aa1827c4399610e22cc509f0a931ce956cbd)
(br 83
(br 161
(pk 6 8 0x2ea6686d8dd99ab2829465d3f0349522c59d33467cb79730b299a9f9b65e8668d8a7e29417737ecf99a6d8166b2a1e1fc2cd9d2dcd9)
(pk 7 11 0x5bcc194a2fa2eaceae60e0b36b982fab998a6758319d13731262b7ec08b0834c12a4f966c59b21b3585810df9b324c6fc6adf362d73065d811895cdc10930d933432ed98d9ae660cbd6757517b05d5c76cd610cd0d08669b6fa8705e709360db33147ccbab3ab9aca9f81f43ced9aca1961b65e84399af29661022945e811a8797d294930c097a334db3146ac6d86d8a60cd6ac5f4b9ade438204db06d97aec85956f21cb367553))
(br 73
(pk 6 9 0x1630d91a606f2f4c71ac37e63b0605ea1e6984b996438d68c59830c7ac2b9b1a18b1665e8698698d92345a45997ac6b66087b2e60d756753f0c1aca2f412a23cc50b9a1e31ce96342a6b485882c4876cd756755b)
(pk 7 8 0xb3204cd0204e163cd305997e21e2fc6744a9666997a0de0b31bc4d0b3294cb15b15a31c0ad2056533414a2c4cd2f454c254b33649f04fd5b6cc334314ceab6c1878c56b3a0d64a821d9d56cd31830bd0eaadeb18f60378734fc6b6cc34c9550cb7))))
(br 166
(pk 7 9 0x95375810638de0de12e5b99f25583036ccd0b718b36cc5604a718133a16e5985bace6586e99d0e7b16348478cf98336c953646742c46e8d68c691e6cb163567542b46eb826741b44dc950d58539bac58f2218910634950b94846cdc162cc560493)
(pk 6 9 0x31a1676ad7d0c8870ce3bb2ceb060bd24c31ec19b6b2ac60c6b82d98be81a57d2c59d06b495454254314bd1ad1ab59d8f634e96045bc6a4ce82e5a95dd6504f85718cbd0584cd23c2d4b736543))))))
(br 112
(br 192
(br 97
(br 166
(pk 7 12 0x1c16cc0936cdc131c09d31dc16742a419f24dc131c3766c83e4d931467c6b5c32a6ceb0ead86d9870cb9721c51bccf31c24416467cd69971b6d498e4983e8ce8d2060d8f13dcf0db31c951ad61cd962c36c348a106d81264eb9ad9942638498d90a13342741f40cf89d8547d6ccc724c2b4db1b5ad06c86cb4ece8674c727419ac181426393ae6b821da0cd6747b0cf1da67410cad6cdd52a579)
(br 173
(pk 6 8 0x9d6b431c31d9f0d909d31dc504e92a5bb3a1ba33231ee099a36437461c2f24daee24ced31d65024c9531c3a4334c56546942b5d10768da2b5ad5e58d)
(pk 7 11 0x9d6b43646384e8d936d9d00d97d58f6b41b26d84a926e8ac23660c724c274768ca2b5ad5e58d0d306e98e079254d36cc09331cdd0ad334db0588da19e0da4998e76aca09524c43ccd09331c21e3b6639da1ab76d8759d7d04e81c4d92558d049ad2be8c687c86c92ab099d65412a2e4c73b559)))
(br 118
(pk 7 10 0xbca9a4999e1661532ccdb01662b94a1661735f4635ad2c49f1b4cb3341652cc7f04995a0b18fe49966678294cf05bc572944e8da0692cc29a349723421bf5e54d2b47f32ce50db0db54c33cb30a51361521acc189b20c8505b9361062a64f85345357954ca5166368528db09b07f2ccb7394cb0f9858b3eb981d5530c5baa29a54d9758df90b28548d2b19b634a1623682a57926d0f24cc7)
(br 139
(pk 7 10 0x374375a116719a19a658352c59260936cce99666385c86d96669b1a1a618a1cab098e1261cab0996be831c2cc274d33e58d0d317731c31c32cf96cc2d2b7b3abeab216632c2c46382c4d318ec692619a17e2ccd30b99975dcc75f553)
(br 188
(pk 7 12 0x34c7f395650166d698e36b1a12617e04d8e6b66498db704c71b432ca98c1832cad8ca18e4eb9ae08e88cb831db319553754a90698369961421365b98e3281fcd306d0fe6595a72a9a0598508fa0b3754a936414a269caa686c863d5306c91e598b2668a98054d9d294cd0a9936a68b2679660cdb82a698b2c64998e049b9e335ad1b31b371415ad9b5ac6839487037e65db3754935cc19e24db354d4d32c8b)
(pk 6 8 0x16739416e8782ddad31cdd59467c24cc716110f155535f454c6ac1e924d9731c16e6c8f49ad24cd362c15324dd307cbd26b58b6a54d)))))
(br 172
(pk 7 10 0x2fa22e0a56342946d052b12729da18e22ecf9630cf2cc27460c3e58d45c5fd5d1e4093394c704998e8b94ace99612a05cb1218633a4e8a57a423c529f2c6a2e6c865863b1237e60d1718b5742eebe8b907c8b35f5170d3027c9362cc198e0c762dc3574790658cd17731d7d05989331c31c9f09f5f4ed29573)
(br 177
(br 178
(br 203
(pk 6 7 0xbb96919a3642d42ee479b2618bb96919a17730cd90ed0931daa596a678498d99773141dabcaa60d4aba61d8b534c7)
(pk 7 10 0x5e4b49ca16f2d4c31870ccb66376ae9260931bd8331c1866788b8bc953664c703323f98e2865e4cf5f4284cd2d5d91b331e2860ccaee63d437d59d0ce8ed19d6cd8306da96c3af218e2de535b50b516f73ca58678f38ca8de4998eddb1647861d79061ade0c736c2162c61cc198b0c198e61d4d0b78b78b78ce6796aa18de17f0639b6bc8fe362362bcba603b96a61ade3161b663ddf0c7b9e2f2ccb3a0ad26c0fe5a86a5e731c933b4cf69dad))
(pk 6 8 0x1b6352b7afa15d67431c31df55e4cb019e45b4ebc863c950c791eb4987534d90ce85dd790932d57d2ba67833a3f8cb98ec495d53573))
(br 197
(br 108
(pk 7 9 0xb099d06184a96a4782ccc391e66aca1b604998ed996609323c11e5c91a698678479861d17549550c12a5a9694fd8d01f269b6ad59650c706784998ed98d235a0b734dab61d7905a4f90f91a42ee31d691ab634167634595b324d872548f30d4d)
(br 178
(pk 7 10 0x2b4cd022cb7334334db50c2865b8a1b960a6af2d4b660ad26c1724c8b786b254b712c0991acb711e6d9a606db0e59836c6199a15d33c15c6798663a9a15d18636ccd16f0cf05dc7d6a49518f12a479865aa865086785685f92a22e5744a8618ce61d6934c12a4784f83b46d31e479863562c2635e70f39daa599e61cb51171b622c75472d5d17930ed6865d5d017276ae6aeb523c8ae8c523d4d31c93)
(pk 7 10 0x6ac8bafa061af6a6af20b716c17e358e61b61f20a92fc679b6439a614d043b36ae99e18e18e0e65dc6f5748b9b6508678698ae821d8d2d4cf19c5745e59f013ecdb8a768c1997574c75340c73b58d0c698ea682fc469a634260c32ed49cd66cc75753f24d73)))
(br 178
(br 203
(pk 6 9 0x30c33261b660cf50d7d0ceb365f436603d942d99665a99e408678668c732ced01fc8366c50c6cd5b30c1a6ad8598d99a63fb565bcb7)
(br 71
(pk 6 9 0xed33c0ad8ee15b1ddad2657934c0c76355b30c3ae16ed58668b71ccdb03b58705e5cf30ed9a9a3b986c180d936d8319ee78675bb5bd43)
(pk 7 10 0x19ac19962861662dd9b34c3062b95b30c2b6172c19da12a09b12a76ab66185884a86e962619a61b604dab65b98618326c26c659627699a33a15b26cb7030ca133d7d018eccab6619da5abb2056cb72657917f0db3643b4cf2cc0bd8f263ab66186348316e0b916e6d85e5cf0b753419abc8635cf56c7930db360c19ecc81da2799ee782546ed9d30c2d46ecb33b56f50dad)))
(br 185
(pk 7 9 0x18331c5750f0a69960fe6db3e1c132c5e41da67b3ebe8cf84aa9a1da16a38aadb32bcb1aec8199675791da6783f91714d3b4db063b1a1daa6863863af2ad9965283f867d7d0b50fe31d5d1b267843cb71b26982dc8319f0d31fc8732d97)
(pk 7 10 0x7d30c53420d831791175a55339426c438c68a50c356c9f3342de1fc870bcb665b9a622e0fe31c8b8d3054a1e61b660b709f3345b0c31b32ba54a1e0b715c2dd5b31d8306dad231c5a4aeb8205898e7686394ac6aa6ce8bc835ad3af2ce865436d1716a4e816ae8b666b5796341832dc698629b6bc8548c1b6636cc3534d9)))))))
(br 172
(br 97
(br 118
(pk 7 12 0xc69b618d1b4c10608e20608da4db320e916e5c92a638b08b0afa0f13142443c4c56a45fc678cd0e92865db9ac681dcbb01749b0a5314f133c0fa4d99a31a14e1bccf17531a07d3c4cf26d0f07492e63b3a0c524443c3a47131c26ccd0655e360d7d1b3056db37358f07487131c0c256982d2b1ac097a09f33456c11a334c5634305cd0c50b3305811b4cb)
(pk 7 12 0x4485bd9d2c253460c2edd72fec68b1b2a6c8608be89107d08b0a12ed0f07b10f26c176b782cb1a34922ae83e8ad13a17f5749134cbd05bcbd6558f0c6ac217732ace84784f97636664456cc533a49b1a5e9b27885d8ae98231c7d46999563c3322857d0b18bf8e26397a09b1a6568bd65581045b1a0cab3ad483049318e35231d95634bd364e9))
(br 102
(pk 7 10 0x3360b333c9f19b3945cc166659b633a6c9f20bb8b197ace99e0c196e639caae85ec5ec63aee7282f459ccb5ec60c1664f8d26c9f28b833e419b618e59850c9b0db66c57458c5d4c6966c082ccb709118316c63936ceaee5e8c6843867d7317d9b1671830539b609b734e090ecf89ebb8368b38a618e67d730bb2cc9f32ced)
(pk 7 10 0x31a0b999134272a9a01a6469b24a83f89309b31cbd3a58d45c5dc1a162dc31772ece90bb98e72aba0c7634136639ca03144d98e4ab064f8b0846a1e2c22ba5850f33c15d1e4c50c51d24f98eb986244f91636c26c3144d92658c20c294935ccc72f430658c5b0c517a13629a349cac08ba8b0af61261fc1e4c531d7332ced)))
(br 177
(br 97
(br 161
(pk 6 9 0x6846557515d0cf3b4b5048b5a1bacbad219533c654ce9212c445cdd03c4cf1ba1a933ca15bd7d63c1baba9b21b12ec334dd0cf3642d25d8b516916a4b85a4bb0d497a6c99e748bb8cd0cf1cf24cb53b565)
(pk 7 11 0x5a98ab285f58f30230218e18e1e4b56c5653a431c0c76cdb12bacb86c55d15d05eacad887496a4b8294bd13663b06ce82c4cb8ae8c0afa50ba617d63c5d5813a41c731d7d0dd17d5dd6f675910d91810c70c7575653a40b11c42a58131c6046d19676af207899618173cd904a9b231e78942e985ecc38cd68461c1f250b620ed334ae99ec1b3a1220db75416e5caca638f10669e250830e5b8cf3e4d962d4d))
(br 102
(pk 7 11 0x16522e17d05aae6bc8b9aba679e218e09b16e6385b8ce97301023894263aca67af24581362998e8b9ca0b731c1a17557705517b20416e638fab296605d9666d816ace81c4671164896605331c9b33cbd1652a61535e45f32ced)
(br 118
(pk 7 10 0x10e2965d8fe0b291a5d878846976488116a586284591a1fdcf594b533c624a981b6eab122a6c8a9a0a9625730628b98d0b2e2965d8fe4581ca5758b535a9594c708716e2ba3525748b33c33cd295d0d09166a56531cbd09b0d498a09322d795944686385885948b52c7f0468fe679761ca67c65cb521ccb)
(pk 7 10 0x29a574cf0d90bd06daca46867a86d6836d65574e90bd14d17a498d08b2845d975346bda124c7f0d7847b164996e0fe14d1a4931872dccb01fcc75942de5b85e94d165050d65255a95747f26416e39a5eaca5745945958b5351736ce5))))
(br 118
(pk 7 12 0x5999ea982a667936ce826c4faa6658ba9435942cc286d6807e388329364797a61816e638136d9b3233ad68b2bc8338c759c16e638628a715326c6d13c31c3c84d9064f996588b28b2af22f2c182f26584196e33d830cb09b19d2f465b6661ab61652f45d46346ed6f5949150da1)
(pk 7 11 0x6c42dc5299661815332cc35f51702cd1727c2d4b705396e6782757502863996aeb82d5876ccb730cd90c099e2e61b25959d50c2cd8700696c4a7674274594a7194d91832a6659866d845cd30b533c2f43aacf82bad4bca32ace97a67afa0da67431416a598d95e4cf294f1065863b3a242574c10db61ca70a717332cbd8c745ce5))))))))
(br 144
(br 174
(br 117
(br 161
(pk 7 11 0x6442ce2dcc94740c92cc7f0d499a4f89a32e0994746dbd2375730c50cd1ec8e8c198628e28ed482dc8f6ac316c484286d8de30da965c2cc19ad496e32a12e6186199a2e26d8c60c33346d91ef4912061b526693e0812dc2f2409b616e54c31a4ba3a05c8fe598b782b92e618c488123a5b86ecb86d84c8d49b65984b86e8ae6182e4db27c4d69cf5)
(br 166
(pk 7 11 0x2a6cb8142f299259d1d0cd0a989a648325690dd063b7e69cc9725c11770c912a1632846598af28499c3705850dd0639366486492a356c38648649ba0cb992314c7254c3926c5b0216961c668214b90ae322172b195361cc95941ba2ee54cc92545dc635531a917765c2646e8ac86297233985605c172573)
(pk 6 8 0x5bd633021a76057303349f04fbca4bb020a727c6d9ea19b1795ec7f04ab1618569d7b25c0de4b8379eae19a604b9968e82dc6592e4d8378e29815a4dd60d47)))
(br 120
(br 103
(pk 6 9 0x8f8ac8c59fe302a6bca36217ac4869d1f50d6d143065af2534ff1fc06158b24d8123e166a39fe4a8b18b1850ab2bc8604ff79428e7f92a0b5624625435b571)
(pk 7 9 0x14d05e5d318958d4b2ec11a3d56306714b61c2f2a98fe7f9960fa3a61ea4ba862b29b8e994d61cc304fab210e51cf50b30ac996a68b185e5a911f58ccb52cff1850bcab2ab85655753455c09b565d33d54330cd506aae22867a8234b90cd9aa7aa8e11a065936a58c8aa617a2965d9aa7a92615955c2daab8635593d54330cd3))
(br 122
(br 163
(pk 6 10 0x30435419ca72866d85ed1f0cd97f52c3741a452d1d7fc65c604cba9666c9776c87025b2e07f65c9326c36c1bc0d57654b6c48702f260afa182336a591e43aae23a11d305a90b91b124cd50a736c9762cd3)
(br 161
(pk 7 12 0x2b20508976a51f1691691749d1790b49597047109b23ed481a7634634d0b0ed48f23b92660832e4b84a93e4d976176182b49ba1c765c54c624b51872a64482eda7097176399aa49869d6d0d5b165a4bc8304a906acbb26c2ed8d255a95f41dc2e461062c5db52c692aac98601759725d1d18d0d51cdc7019562597254970771bac39865b9a633665c5d8654bb0d519ac58cb82ed1f74cc35c41726a8e691f0d562cd361cdb)
(pk 7 11 0x17d1b612627c69c31a4fb166185c8bb0d5334db5642fe356cb9a619631a352352c48c4ad2be9a61630b48fa4d98e05956978d8b34c2fe615a71832f262da518b07974c32d636a559354930344a731c19ac19767f8d8868b120bd31c7102e4d56a43a6548d362587054af23866ad7f0c5b521a962cbc9aa316d89022c61891758b74d7136d4b)))
(pk 0 0 0x0))))
(br 166
(br 195
(br 97
(br 120
(pk 6 9 0x31218a2c26882a423cc53acc9142c0822cb919158c6956d0930cd29c334b3adad58e98c28c53258132c0cd5b4c516962d571912da0c5604c8aa63662ae322f48d25c8d28c498a1673167f9776d46256d6acd9)
(br 117
(pk 7 10 0x324366c58d5b4ec08192c8a3a0a96a4b90cd6ac6256518b0c5b56d3b025085a4a71fe1852a46686cca703c8a929cff315e50cd18d6956732c5848e8a1b8e2e4584c491d6ac352a98d28c22c26ad8b6040b927c631a7604378539855dca911d161286e38c68635a91436451d54c13e46827c8d1cc1431cd9f23dab334d9)
(pk 6 10 0xc51570a7048b02398245811ddab33418a698e98e98cb23ed599a6d8c58e583cb1eb686046f143039ba6ad96e0de2ddb315b63d1d11d063c9d6a41362a5b5644cd1a906eb22585d360553364f9)))
(br 83
(pk 7 11 0x1e21365b80b36cd8502fb66cf9f26d86982cca1834c77614f936d770a99b234d1d0659662ca6d88784fd836046044baca4984986049354c59454d812cde506680d9205ab2ccdb0b2b4a18a6141656ecb134d8124db362c36cf486d88e96eeaa86758354db0669d62ca4684c8b91e26ab662c2196c096506d926e985949b0c736d1f60c314ec8ecba6196d48b28214a174d9154cff)
(br 76
(pk 7 11 0x1e21b61aae49ca0d32dd1d0b30d516d364930b39261fccb0b908f96623e1b2c0b22639ca7f813e5c8b0a3a6588eaca1536ac126dfb161721964e98ac0833e16262bca658315e56043ca65827c2155379581325c902558139454cc909d2ca284c516559ca1b1232217750d893920eab56c58b3b0611d08eb563996e0d5ac25b93ea1b4a0c29916cdd10b317eb69e21ab62d81364eb)
(pk 5 7 0xfe2dc668528b705bb025f8e991f2ccff39433414a14a6292633e2cccb3fcf1))))
(br 104
(pk 6 11 0x16ec0817634b1230211a1324a9766c9fe334e50ff1723220c51fdd936463c00fa549866c83f99634bbe7fb127882fc6a9262dc16eac99a062b020cf172c0b4a2c255c5ed736d5593c5bf)
(br 74
(pk 6 8 0x3026782dcbb0a1474dd1911b21921726caf60a924c264594d90b2b2ec298a13a1b2bd83fcd90479a6314932e58b604eb)
(br 52
(pk 7 9 0xc09a91e93243024983ac789721521436d4f133d6363c3343025b5893c4ff16d0c085cb0a75b521761926682ea60553324d93e5b30a90cd30a604c9034d811bc6acc93741f4172c285cac64e8364c9334f11ab1912842865cac6185705813adc9)
(pk 7 10 0xc0966097324cb0e7b0250cd93ac1965982a40e2c099659b9228601f58126493181324b3364f10cb0b696e04eb025b99a8f8b28669961521122ae4399a8f9b616d2a454c9d16d07d2dc99364f90659e210e18a499d6093196175302cb99275b521961768f8378ee08913e2a56d36cf916d11f2dac08224324b133423a508669125d9ba066ac618ab6aae15234d813c46445ec64464597604a104b8fa1c42c4a932ceb72453)))))
(br 172
(br 188
(br 165
(pk 7 9 0x19619eb18e694e34a0f96951f0c4b3e695575b43928f83955767c3947ab4abe85c86d8f919f62436c36cb974c67c66dc5172386bf996ea8d787cb661e24f85fc6cdaf0ff08d2e59b3c4cb47c06d98adf8d999a1f269ac233619b7a5b317734dc56058d)
(br 161
(pk 6 9 0x16d1775f424c23ec58b0b3e618294c30ad0bb19abe9b60c12ec176be9b67a93ed2833eea86555723ee4afa0bb30cea91f635630619ea31ec687559f072d9f1fda527d75)
(pk 7 11 0x1860b31b30c538ac0986c69e21732cce50c09d62aebe8715b363431a6c830d8d17d5ccdb74c730baae60619d68e8725d96358169c0c355ccd16123a634d90b0b020499c530d81634f127c078a3e52af60d36cd8139a22c6945d460da51750ab972d29a67a8b78bab1e13a2ea6c97f604eb4743e46096f5f547)))
(br 202
(br 97
(pk 6 9 0x6bc63427cbd604ab8669a76142e25bcf52aec582ae5da3e2ea58cd91d60b3ba6c6840ec6b168f82e4d503658d354957b41766a99a11f34c60cc697631a6c85f51f335a53d543)
(pk 7 10 0x1f20d99b67ab0619a18ebeae62fa355470639ea0f52c2c6811ac59ea6ab6630a5b4bd86a866aae0f918d355b33d58b34c126c5831c9378cc0b069f82ae669b61261126d8ab99a728eb50c5b45b4a39fe16e16eb099a2da0b32f53706aafaa39e238a1aa5bd8b2da2faa382dcbb0853340b76349534d430214cd36d373d4d1))
(pk 6 8 0xb39813120e4ac25fccd1ca2d21aa17ab4b4a182669eabe866818667b029b833d1f50c31219ab0b0272838ac0b1618234e6bd7f52c1b634e314c362d370b39696a5433d58d)))
(br 178
(br 165
(pk 7 9 0xd90d932c2b6c48beb66698364930d932cff3d40c4936499fe728728c68ad17a1c46c9ea1612a67f8698cd312142334d93d4a736c1b619e36c5533430219e0ee608d5b12b69fe1821cd354b08aa669ca1b217d355a50db0c10db32e6a8aa66836d6d0d90d936c24c364db34da52640ff5b4cb16d34cb53d579)
(br 159
(pk 7 10 0x59cd916931ce5013649976334d33d41d61d630249b661b61d64a8758bb19ad9ae607a8eb65d73021cf536c49b666998a0c4b2e5c5730ff043a1e1b2669ea03651d70581161334eb6ccb329c1b6d28e6b020b724d1d09714e16d1cc29ceb24c3acc896d036ceb0c2b327f94e6682dae09d60c53ac335850ff74ca7604b36cc3245b4a7075ada6d87287f9b638210a4c9d618e1c12dc16e4d98e758475c11895b4a76049360d87)
(pk 7 10 0x74c1b20334d96059731653b667a836662b2e1b662d950334db6cc334e55e5630758728eb25dad0e51d60d93ad1d604354d884bb026682ea6ca3a1d61cf3651d60469c73c72873c9769d813357903ad99334334b519518b3d41b33e49b4741ead98d3af66682ddb30993d412e21db33342c419b73da52651d6057934d47)))
(br 117
(pk 7 11 0x6cc32cc5316a380cd2f5ab7943565bd73066b56c8b169f8334b78214dd19ad597a27e27ec89b2a186c81e24f8bd6acb30933160cd0cd37ec5b5659b662de23a19a4fb5611e08d644a70bb8d998326d912dc6ac5b44699a4f9b2a1b0e0e5ade14ad58ba863c8f644d950cc3060ccb032db3614668658cd4758151c27c634d950d79)
(br 127
(pk 6 9 0x32abab5a02c46724ccb60c5e45e4bb05894e2da5f49332c2fabc861da90c5302c696d32d5352c0c49b2b9b2a9f86686db0617d5e40d974d8d30ea9a9616217b2c58116d05bdad162d4989655734fce5)
(pk 7 10 0x2ecbd0c10bb47cdb0c3b562ea5d86558f5bcd91572fa18f3445c4c7831e47926c89b2c39e21a50db6cc3e4694daaf2aba861830a73066db0e059b66f28b79ab62c0a73e4d361d3f06d9720d961cf106daae2de1b69fb2a15736c3643626c91e61b0e7ca86b699a0d350cc382ed4330d1d)))))))
(br 142
(br 166
(br 117
(br 174
(br 100
(pk 7 13 0x186c58c5b22b482a44e8ca3620dad49ea06ad8332ec48605c1147153285b15e434c65d536a4a91f4624ab86a58b6049502a5976a42a60d5aa6d4b2ebc9893d42a6c882dcd317754d796047f77c1976a5791633562a6df8644c294237e30639ad58e1aa650af263b022ee32ea9aaee48c88b38c0af250c142c88605c35e4616ac0e2b021c9605a92a418ec097ebcaa616e1862dc9d0619536a4a95a587)
(pk 6 11 0x61264b73fc34a2d8c32a4cb06ac4e9662a5790a95a40617042ca25589081061275796ac99065ad25496e0c08a970579032c9d2cc32ca95a54738418161c3fc695e43026a469564cd))
(br 188
(br 84
(pk 7 10 0x89b620de5cc285c10bf0c33646691a32e30e30ee4bd2a9aae1c5334e083b2c293a185275a90a515a704324e4b3a19272585335536042ae63ce0b92226d3aea352352ba863da976c31e6c870b3a8a8031481365b34559d7a43b2c7822ce107091634aae3d4336df81a4e12758170569)
(br 194
(pk 5 7 0xe489d3b206d275a90adb0213a6483025f93e13e538d2173352ba81a4a50509926181a4a529d8154ccd)
(pk 7 12 0x2cc930bd95a60413a50986648648538d26682945699a19a3242ae708c96c5152040d9b1e50a2a1b35cd75061845ab666b0237e0c73fc2ccb707f8c9284634d930ccd0b70e1037b665b8dfb024c86c86286d284c3454186668c68e4aea0c333581070a2a59c668da4f8365752044b6ac63cd38d3a2a33663dc904998a3240c5385b319d3251508b08b70432411662ae6ce99a1916ccd48cd1b58154c0b7274c91b218a454815a5ad)))
(br 195
(pk 7 10 0xb7624a90a919d54c152c1943624d907faa6054baa49b1616e62ad21432a462d810c5b022862865b8b3926c4a2a4c81b2d698b1830d904a8e6648548669fec1b3aa9b020d94541fece9436ad891151156fc0c905b8f262a2a4992a01bccb1f4e11971811b365da976ca95a4c3)
(pk 6 8 0xfa065b2e3ead2548648668d90cd6a46d0a716619632e18cb35a4a96cc093284e10990cd324b31970438cb65cc9126548a62f606f2a4930c5b560a9384356c09693249345495))))
(br 112
(br 174
(pk 7 11 0x19219755cc3861869315791470d49722a46a4186c59a92a4c917c668c584986e122316b4a7e03582558d24d8b74ca1b0e16605e4992159b44c1737159b5dc7f2dcd309518160c26c698c30cbb12b196e2d2334bd8c49851855e5571793120d58fa18b65dd55a5a93d42c6186c58920b71f45093a09316e2849d71581324c7)
(br 188
(br 138
(pk 6 10 0xa16cd8131c9917b36a64810ab495731c8105b824ca116ec098e0a13642d2d98e2849b66c098e4584e8274c72846042846d364c36b42e6898b699d5a424c638334674a114cc355ca90604c724cd1)
(pk 7 10 0x13a10a05330dc576c166678285c930c5b99a18e38a13a639520f90619420992dcc5635d1024cb36b42d2734c69867c86cc8b0c7ab661b0a4e9b20cb27c1666781a5b351c31c364cf2dc8b18d06c83294267b661b25b84e84f88f08331ca1324c333581))
(br 195
(pk 7 11 0x604c49263023025b9a62861524981f4a92dc16e31469ba662d8136416231263926196669a218e026cf531c7d2a40bf5a4930930b4b8ace98e8a8b19151523242a58f0a95a460c06d2759174c3063eb3a0548dedf83e59160c74c352c7aa6adb9e152356c598ec09b21960c191ee9865831479364b708f32581334c3)
(pk 7 10 0x63c7d0648fac095202a49b364152498cf2cd810b31361661ea09d1bc7d2a4c75a5b30c70c9166548b48b49528a8674573345307905b98e24ca9017247ad249815ca10c59164998e8a92a0c718118331d8924c1813e4cb334d1))))
(br 122
(br 108
(br 192
(pk 7 9 0x24ca901b5ad30ca10dd18e18e18e6186383e986ce952a98920f95e42f2d6aea0a15e4071264b7344142629f2c68126ad9860c32844c82f26394252b660da17918361cc3284ff54dd109b0d495218e3f863cc30c71f2634c556d170f90628c79f2d482ab22e982a4b71ab30d8b61ded)
(pk 7 10 0xad8b90b70d132c1a4c298ebc85e5b1061d6732432ef69f2d4ad218618775d6301dd1724c286c38498d9986bcb5613e344284c32e57505c9523e569056d750c8823cc365db35a51701dc6d024c776a47d5d460c0ce548f930d6961ded2ec0c7196c6a2e0ff61c56c50dab45c3fc32c32c61cbb3fcd102ec993fd17635890649520a931cb35a54b))
(pk 6 10 0x1672d21535a4c7012ac49725b9a618e30ec486387d0cb98e8bad20f9704c38c3b1218e0c7325815e418e6aca399204a96ed5b120d4992c3af2ae862cb70cb1c5605790bc992ae85397b30d6934ca9))
(br 110
(br 124
(pk 7 10 0x284c0a2e032c7d34d175a422e0d370445c8562c32c51ca93158133430c6788b85d9866481364686194214361c45c30d87285752ec3d23f82ecc3286176b1b0ed296e0d298a53834d172a56909903145b47d264d345c16e5084d84c96e089861a604cb56c39860cf0e630ca10698736ac996cc09945cd351dd1604d9)
(pk 7 10 0xb4820ccb0a124d810c933434a1523e98134418ea982dd91068b025f9260a731429c49862ac6d28548a99ed604a132c22c285851ab30268986c38c88c0aa61a20d1265812fc126152f6b02063942c0aa6658234d119a142142c28d1604c345cd9))
(br 97
(pk 7 10 0x13a0f23023e992169325b31830b72ec3dac0ab6c7b0e2d209d5a4b71810c513ab4b66306c78488c293a14e2a4614d593a3787a09f1b303d89ed596e30634a2a6c7b0e4d861c4f1792746f6055b73c61419eac8122ceb565b99a2d21796055b3158d)
(pk 7 10 0x68b3ec19062cc0e658c7f06361cb719f0cd0be02ddab29db31cd73053992a9a2e14e18163c1666ad8151c9909d1172142a41662693a0a7674851cc1691ab604736cc14ec08c3b4a62c850c3ad209d6cd815dc7d2dcd305992210a10a2a48b0549d16047d08d0b329ccd5e4cf))))))
(br 174
(br 117
(br 163
(pk 7 10 0x15716a196325592642ae5f8bd3a416664862d3f18b70c192d2baa1a6abab2608bf8bf8b734c385130cb60c2ae658b2b52bc8648ccaaeac86a4c119955c594695575e43d438513065acec183a8b734d6979485069af61961912f46453f60583070d7f30418b305a555c59478cd2aaebc8bf8e1af634a5f5835a5e517b28609732d837ec9b)
(br 159
(pk 7 11 0x50cc199a1731731edab0508de2ce63b066486385386059762cb99a616931659c50b0631669992498565430b49925982ce5e89360cc73fc59c316b49ea07ab826bd85049b2e02d91e0d6d3bc67ab1669878d970cdb1ac085e8cd595130c906acc1625651593d5430995ccb7)
(pk 7 13 0x5cc6185cc6057f32429ccd0ab99ac696f564165324bd0549861321526196e30e312548c10b78beb56c4b5e649ea1bb5947f83d4c95e43255905e4ac94e668cb8b732416612a2596e69bf6428b884d18318323c6a4d58b897a0beb52d58ff0572ddfb65d651530608d65b8d33d45e453aae4d85b8179860b35e4ac99a0609ea4a85b8b323c2dc564bd25cd363543)))
(br 116
(br 99
(pk 6 11 0x31a152ab82ec9f0599920de678a993e2c62a64f97a059b526784d93e18d58c549c249b021c2126302c2aa6ab824cf19831a758d8b0244c13146ec634c0b5219722cd4b624ab0ab2a960b33fd3f)
(pk 7 11 0x1266181fc9509bb1a312abb160fe2d2d49522a62549b15730c5cc0ab986c5b1aac8c08d38d8acab1a9632e2fac68c6ae6316316acaaea1916678648c69692f4604b2a960b286498b55c9b50cc31a72e618d71cc58c355c58c58c3fca90b2ac645b16a58648c6ae619263565093186aba86679763161b1255650c48bb2745ed5955c384a39730850c9255656a431ab2854aae2ae2aef2a8e2d2093305650cb98b24c384a955d4b5f4d3))
(br 112
(br 99
(pk 6 10 0x1831a926c302e4824d892d25a82c637b92065966c48ba2d23025a5ab6a4a95f46041424db860ba7a860459b86c282a5892ca09334c1ea2e8e2b9259b02d4992a58c58d30bf3061a962c3022d4bf60c9b24d3f)
(br 105
(pk 7 11 0x23c1732d45fb8ac5859831a7a83590acda2631a18d24d73047847926cb9eac596e19b62c668ab8b50bfaa659afa12a23c0fed497235e2ae0b491e7ab52c596a49a960c6926b88635890b89020992d49517d1ddb15940beb16d496a049b525a9862fa438fa96e7a85f4b6b1217d62d7955d4307f2ca1b162d570d5b8a356498bc8c2a963622dcb2a26cdad21a91b42dc2dca9157265c514b0549360da2cd4b265b160547)
(pk 6 9 0x4597e1715e5b100c328557615793540548fa51ca12cc1a952d8905c46750d730215c708762c8b1a2ab9262e25e45bc24d970459260c692645b2eab86246f038b6217d635896b45c4673d54330cb5)))
(br 105
(br 163
(pk 6 7 0x2d4324c15f42d2cd8ea0c907f5e5b10bfb56362cdad249832e44c3058b78c6f030972324604b492a31650cc1214b7)
(pk 7 10 0x65cb49922fe0bf98abebb60c70bd1363f98ae3835ed4b560c16a5650750c75f5d362c930c91e50cb9b12b2cda260a72e44c831c5d0b491e5ab2e31aacb165ba7e1920beb52245651656341825e4c92d4930ac84d8a95f5571791872111f57d2d4c30d492a16ac584a9861792d48507f0b504892e35260b124c81fcb95658d2dd43))
(pk 6 7 0xeeac86955955c1fea5ad2296488ac8ac90215930e628f21535a49131c69cc8862a9627e352498314a726cc7031d592841e46a5590bb55d4330cc1)))))
(br 172
(br 139
(pk 7 10 0xce9d72fe09f60c0c0b665990a69a8e14e5d461a860912cc65a960c0ac649819c8f18e61860c3e4ceb0242a8e176a18c18126ceb026383158332d4b3d42866185bca19866c86c8498bf8fec082ccc918118126c9f52cc70bda8e0b351d8134ce9)
(br 188
(pk 7 11 0xe0838838b1a31cc31570c75d41b333c2ecc369571067b4a022da52342c64d8b3214cf674f90c32fe185604bab82759b222a07f1b35cda50284cf6959d36430c62c9f1a51a23358d1a506694e75a2aab83d5c10d93e409b364f919f31ee093ebaa860f90539f2428e096f0852dece83f99d55da519d07483a49d705850d10f933d9d73d8136547)
(pk 6 11 0x11a1865298d17728619ea5852d7f635891b327e5dcc6b3a2fe0734fca5831d4b5fc644a18d52e58d14b30218e50c605470cb52da50624abb5e314c316f4fc695430cb52d8d364f5)))
(br 165
(pk 6 10 0x32c18a659827f85988ba2a16655c6cc2e557454c702cccb27ccd18d0c9664166cc92612633c192cc98d12669aae5a9c20b2926638c080c16a4bd60d5309b09d332c19262a6594b3185165304d345ce9)
(br 161
(pk 7 13 0xce8caaca1893ac1a963cbd3a40689125b9c22f27599ac686c56517a8a82d4cf18605a99e70813e5294e7590a043976748136bc99e03c81712147929c9f295793accd63412a5a8e90c78c49265a8594931767498619a30ceb4555705388533430c699d206493e14a5eb0e35abc813ed588a97ac38648cc99abcaa614e19a454850e92f5953ad75)
(pk 7 12 0x366498eb22618f6c40c96c5d366c3ac3e43a4bd33c1d2c082e270af206091ab89d28a926d99860659a2668d30ab9694541665a868996668ab8d11b145470c66cb55a41660ce92ab4a2a8b8669a2c09a67082cd810ab85980d8aca2ab3643962c0a2e699d20c519acc86e8c198ab48b48255990c95a5132d418ac08ab845b02c28bf85bd9d5a4b5199335793ad47))))))
(br 166
(br 117
(br 174
(br 80
(pk 6 8 0x935cc51d9138430c2543144d2e41346285c90a0c34dc54c4dcc331c9d724c90a1b0e1c2bb870824cc768444cb706198e2a61bc4e93664b02bc8c082c64db02d385cc7f68559)
(pk 7 10 0xa998e30c2542ce55c255652e4db0b71132fc16559cdb04aad25b9727082ee5c83089abc85c8385cd13462c9560458cac8c593760454cb305959125416e3d89a5c8de6490a0b480f4b93256517305caca4798e0b99165c8342b2972b4b1ac58b9ab21d52e41bf31dab4dc0b32e42ccc96446fc31d835e461c60cc762c9b60493))
(br 188
(br 97
(pk 6 9 0x1c23145dc0bf56cc5604a104691e1b617ec68ce6c8315530c51c21c2508bb9b2197364c7b3ed58648e10c514c18ac0ab618e2f633e3158156ca17046d065db155cbb86d85dd571e4364a567ca9)
(br 83
(pk 6 9 0x6686286cb4e498d99131361262d22f6b2827834c8d61dab364812dc11a11a11a52b3e5085dccf952083234234a11810bf6cc6d6b4d927c2dc18abe92607d2e434cb70468b361ccd364db)
(pk 7 12 0x19a2ae5f83027098a081384c724c1c23655b0604b918154ce131c9f0b90c524c6cc1fd43364b70509920a1705590d68d8aca508ac9b25b8708b905984998e64b7e2a60bd98e0ca5f9c217e284c97041b23664daa6ea8da1a614a6382b5652dc2b49d395811ab02a6529c24998e1ca5f4db55c99)))
(br 195
(pk 7 11 0x394b73645b4585d90cb92a2c275472bcae4b021673645b46b4c52ce49b1216e09f1b66c96612616e1817556962c05bacac59b20db62ccfb0259b661e533ac0aa63aaa194e3921b2c4846ad2143644b683766cad2c5bda1c23166049314211e16923d8d364161385810ce92633a6cb12ea827ca50795a4a9169049ada3d25a59d605ad67cc3)
(pk 6 8 0xc51b262455cb486c95718ca90a10db3641926c95703848f3656962c063b0670baa3063d26285389334d9f1911d565d3760495))))
(br 112
(br 174
(pk 7 11 0x5945b85497e12a2265481631ed8124cb7054868b1a22614b19d8b5a49318b2b2509666785c8b70a918d24d730c09720214bbaf23f9320bf5a4952dd6534c1c455c714c3af21c160cabad2c58509735642fcc18d30be1a6bb824c08370cc92844d0264933441dc499722b2386bc9423e82858b0c967460d91254c309309f0f60c9284c370ca982fc931591595e4a160c9b604c7)
(br 188
(br 97
(pk 7 11 0xc5142234d904c9b20d924c669661920cd3144eb025086686784798e5084987a0648c50c9064b3ee698e50b02adb823682dcc70c7264d10d90c598e365690d10678aa1a2638a611324c44c9b079226508378cd3446955ca9)
(pk 7 11 0x18ab38b73642dc324beaa60b39723f88f85caeea99b63665981edab0478bf6cd8b0e50a11656058318154c9b24cc706c41b2b6966a5ace1025b9a603f9667289b17b0d92ae1b2b4ada0328da5085c86d364284e5605b30499b231e5985982cca133424c599b2d9b160b362c33c6055326cc722c1a6d998b09f14ac086daae05b9a6c582dcd35dd1f08995216e0da549a63020b760461ca562cc724cd1))
(br 104
(pk 7 11 0x5b85b90a10a13e30daf31c0cf5f4c31570c6858b3ec09a61576c40cfab63e986c086acc192a6fd8b31c9300b92558d604d317d19e1262e6ab830ccf6058b31d1f6242cc07f1f4b134c37e458beb3e63806f33c22c9330cc755c0c192a639861a6bb81523eb3a0c331c24cd32558b019e4a98e61869aee1a60c192a6198ec5b7e18b31c5dc24d8b34d8747d69)
(br 97
(pk 7 10 0x16d5a460418e498b69b2b4b660d90db2e56915744ca905dd1f27423ebe8da05a5c355d8b1690ceb5ae18588990b72e48b604c70c4af615222c47ad22d236d7708b0c9284584458a123c58499604d92542742fc6d0ceb021c35a58b31c2fc508c4859ac24c85dd6916962c22d6123cd902843b89b604c7062c8f5a4674142ce8ba2e581365e909516d7245b4ce863a3e2c612ace9b2c4826d910a184a89d47d9118f5b46d5a5ad0792a587)
(pk 6 7 0x498d31d962c7256d0e51bf47c3a6d28598c097eec9b2b085b4cfb062eea981b4c0926698b386958158455d6d36d89)))))
(br 114
(pk 7 10 0x16d624ae85b85959150d1706c9aa07b604b70c894e6d836c7b12a392255732aeae81431fd9f36c3222ecdb5dd175642dc8b836d775640d345c691570a53448102ec3499e50845ca12b559054c8b47cabadabc99a126126b482fc594b30c09662cab39726d8b4832250ae6ac99eae8302598b90b926410a19a5c8a62ca5f47f29cdb05ec7f2cc548294933440a96745902945b674b329ccf5e513)
(pk 7 10 0x9f2ee6447f564cf2260ae9166282459f17963409f1a4915a4d10d11591b4d31591aa5085655d0d99761915b45b4c48d25499e2fa0de5480571bd891f4152be98a349a2ab8628c5b0e0dab68c396d2a40c523d871875b4d1364c3))))
(br 161
(pk 7 10 0x5cdc906a8cd36db30d9aae7586c8c197a6182da1d6d2aae2dabab822e6182ab869470aaeb681c267822d912ed57634e55e41b2bb8bb029cad05697631a31abb9125c9ca1576341b247b125dce136c58c5d86356363c3a42c2c791e1e2ec8a7176ab9868b86985a58b2ec1792d2c59766181826259133cf11951d6b987086357d1955cdaf0609b630d9b55d5d)
(pk 7 11 0x2c21264f8384db0e134d770c193e1a616d19b634b3364366c698e7083f84f99e13e74aba8f95706999a1d64f8ab9aa16655c47cabadacd8ab89f45c1d6c18d39911c35fc38ab4b9ecd8698699e28f836daf55d5d51c0bf44c5b85e99a7282e59b1a774427c316c19c2639575753f)))))))))
(vacT 175)))
(vacT 141))
(vacT 131))
(vacT 130)))
end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst F
  exact useF (by decide) cube hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
