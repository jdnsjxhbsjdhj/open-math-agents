import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @wholien
-- The progression checker below is adapted from @GusEllerm's #357411.
-- The search tree is new. Each node splits on a cell of a 17-term progression
-- with few possible red cells. At the leaves we propagate both colours in parallel.

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1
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
theorem cube : ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, true), (174, true)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(pb 3
(brp 141
(vacF 141)
(brp 144
(brp 174
(up (br 117
(br 163
(br 115
(br 105
(br 87
(pk 6 9 0x59cb284a85cace5e83e852d612f43142040a6df8b3534b91d4670b39725b84e8bd9e20551d44eb92044ac2ce97a2c218b2759d018c812cd4536499)
(pk 7 11 0x5e9360812542e4be93259837aa9b2e0c59c36b5e30ebb8679af64b8bd8584c56ac2c25c8a764c16e5e9e609b2c254d930a709b1d54b2ce6c87ccb934a1f354d970f30b95157b1cb0c5172705f104dbe265d5364c9702e8991755f429972060bc65c8b098a53b3e3f8a59671ab07d67ca5afa0972542cc53a9678818a53a96286099274bd1432e57d1fd5f))
(br 96
(br 98
(pk 7 9 0x990992e57914b6a415352c9304994e5c87f8cf94eb48aa35214e2f24ca9614e2f24caeee08bd8234b92bc54c60caf5fc5fcc58998598cb926d48920af2cc5e49914b24c753fc6f153286286f081bc8d057a8622bca0b326454c11616637892ce91acb86e8b28234496754b24d59)
(pk 7 10 0x1e664d7f042b2614559c8d1cc2cec297214226e578db08e8fe1723fd9f32c28a6bcaf0ddb262bd7f2dd9705dcb3083059b3e45b36c9867c1bc8d3fd8305fb163165c80b31bc4d5fd453cd7b0ff3ca316a58bf94b14b29d831751d55649b85f8a762cf357c36457829d8b57d43))
(br 186
(br 184
(pk 6 10 0x57ca103a98a5c8374810bd878b4a36cbd17b3147d1af1336941f4a985e9b27985eca99026e95210a0db2f4f517b06597a4098a35e18b5ec659e6286b08fa5cb521af50cc084dd9767559)
(pk 7 10 0xa9b52548af97e0a18be2a64597a1665c81bd2e47d0bf375a92a4d90a98fa17254ca11332a60f1285491535e4a932c302302e697a1af4dc54d5937405ba6ecbb2654c57d4336416e6c97b1774cca98afa86ef8fe1fe1535fc7f94e2a61527f99617b744d0865cbda6ea484cc89286ac9ba326316694a18d487fb425497a057afe9b96e6c85fd970bdba21fed095204e8a21d1694811f41bd65c81564d93159d))
(br 87
(pk 7 10 0x17a0ff26e5e89b96e16e08d0a12863392a3162eed48fa5ca9a1e624c374798b917f2dd9704d96628a36278862d7f694f35ec0c58f679af6161316c1b5ea1b566c852cf11973fcb087f89b81f4491ba6ca665942cd7b674c5)
(br 78
(pk 7 10 0x32c2cc3fccb31464c9b96e0628de59af650c2a43fccb0a9053a8a5b9b20de081564ff3145d17b17b143342c89b21fe33a4698aa68508a9859abe6d82f48518b18aa68af9430550dd2143145d205d914d07d15f36c692e5a9032e7fb3a4082e437469534b08628db0cb3cc1f6fd6919f0ff0de17b2fc8d0bf0379660de39b3a628ce12654c28a5b9e650c7f365ab)
(pk 6 9 0x6c8c50ff5ec62c2dc7fb2e326bd892ce85b8c55343cc6285f85c4cb97b674813741533fd9d2c22c26e8789613156915f16631457cb719326654cbf365ab))))))
(br 192
(br 175
(pk 6 9 0xcb81fca70705b10b9764d9594f306f09f79467d830b90e21fcf327460c60c79879b52d5aea17a5fc09362d4b47462c34ea5879b56b29723c4d3)
(br 189
(pk 7 11 0xe20b31246f0ef0b3afaac96e0598de4b93e29a1e6379921e61b24b9161e61b2d8819279b7ea68cdb3a5785786459b60c2fe5786e87f8a93245f49d2fcf36ac5f43165f99b0d92e49f06eafac185f46e8214b9324bf3ccf71453362bc336a2afe2d25f42642f4579725fd653ccd3)
(br 203
(br 186
(pk 5 6 0xc983253366c62cbf857a6e6e84dd7f1fe79866d3715b5f577)
(br 213
(pk 6 10 0x3bc32c669fe2fe3bc38abbb5e10e54d9b2741a766d7f34c5fc3142e5e33bc671651531e67fb6e1375dd9f0b2ace1924dd77099b362ee3d21377053366da95fcaf)
(pk 7 13 0xc586da964ccef1330cda96a9afe1a764c69d7f1a70c51657057f7b452c342a599633654c51565265b10a5afe1e262877b16a6be61de2a62ee54c2dd9b4cc26e54c5d1a1027d4b29dc51c5931fc2a4062b86d3aa60b74cd9b5fc0bd26cc53fc970ce9e63bdb719b2a61de2a66bc7f0ff25d9322c2ca296a992e1e219264c2b238a96a98fe18a18a2e4db3bcd31b11c3392a689b82f4693fd9d2bdbd)))
(br 119
(pk 7 10 0x6d84f99a34e648548b0ad219b37ec9983069b36bb972bc8192b092a16164c336b0b6e0a366d7756cc50c904f99a518254c91b631434c62ac25cb160a12743e8d31b616e26e1a6a59b66282fa3eaee33a1ee378bf9a60f166cc198b4cd4d01cd772745dcf717715e18a1f4b934c9909994218b2e464d371f485325c1)
(pk 7 9 0x5c869d531d54b25c37ea58bb9e216e2641a4b951464c10e4d84db26cd8df8df85cb52cd8dfb26a5aa63f88e86e8932cac595e2a62dc5946e9b60832f4f302f4692a42e4348ac8691c49d05e93a2e43dc62db78149918cbf)))))
(br 203
(br 27
(br 87
(pk 7 11 0x62c7d34c62d3332434c2e2c58dd1ec78c4cd9b01bc8950c1fd331ecc91832862cea296ed785eca68765145f45257b70c5941ecb2bc233a4cc4ccc90cea9679b7ac5b7e076356a282045b8998f6cd8a2a3ae18192cd8deaee99a6ebf8798998659e6146629b21e62cc4ccef07b0b3674c5324ff)
(br 75
(pk 6 10 0x64d6523a3263369980d23e846de8998a99663793a1f366c14528de35ec54d931451536742f449b8ea5834ef1af670c70d531bcd32be1e619a458594f35d4ff)
(br 219
(pk 6 8 0xc10db34c1066d9330db34de50db18b34d4b02f6ce966608c1aea17b0ded58bd85ecb31bcc179413754ca93ccff)
(br 63
(br 255
(pk 7 10 0xa984dc6909b91a53b262922ee54c7fb3a998a985e53764c8b0265e54742a6a28a184c8cd17f215e54741469b82cc6d3fd77275ab0f3053a6ec989b8ff09bafe7aa662a626e3fde528a26e0bd2ccff5dc50ca28bba6e12a166649fed4b566086d8d5abe3361935e57d1935144cc336bd8ecb56f1b4e26664d535fcd3)
(pk 6 8 0x4cc28a6d9a61774cc17b6aca49669b9fe1532cc54d9d1330a28bba66439a6cd8798c997b0cd9263cdab2cd375fc143475a91436555f))
(pk 3 3 0x34c6ad5f0a30b934cef)))))
(br 16
(br 213
(br 87
(pk 6 8 0x5fc18a9b86a57d34d771a90ff67c34d7f0be966bbbc62fe2ee1ba5b9a613605bb7a9baee99b360c9064a6e6e8fa3146bd431ec0c1324ff38635e1656bcd362cf3)
(pk 7 12 0x5c58b57c6bc50d5f27c34cef0c90d3314196598bd8b34dcff0798bb9669b85999d13366cd35fc143475a91436555f0a19530bd17f76454d691370f55f5a97951d1531a97954515317d0192d4bc699a6ebf812c6d05997a1466c9827faeeff8fe169326f28524870a6afa5ec5ec4dd933043cd751fcff6dc1e2598a70cb1660cb3cca73fc5a4286af8f64740f32cd375dc7f0c5a862ee78d3327d9f))
(br 186
(pk 7 10 0xf1365951795fc15232429cd93fc33ebb81366caeedea6ece85b8bd0ff19f5dd950b317909bb3a59b7abfa9218b1fec9aca17a23a5941bc5cae26c8324ff0ceafe7a828cc90f118abf9b2d485b85f57f0b33fcbd03fdc11f45dda90b319d3522fa4ddc11f5953254971c17b5dc35ec58bdaee6c9655c44cc364ff17260809b1a4bd167324ff05fcb74cd37674af)
(br 222
(br 87
(pk 6 8 0xc593737426e5b83497a6c8c199235216e2f5490d928ad88e21b201bc952e4d927c31433ad88fa64a9a1334dc594b91650a29592359d3fcc1)
(pk 7 11 0x3d43646f1161531fc33a3e8999164b9960f56b42eea4afa15278b3e33e0b31f49707a8d925c6f0a988118ae389b9335242669b8c98aca96a9b3a3f832c5b8659e64b8be83c4f377c4cda705659d52c1b653b26a98fe69813e6594e0a9a964cc7f1bcc15fc352628334c50a72f429ccb6744cd490d917b0f367ccb22c31468429cd919b32d9d17b06f6dd65304ff))
(pk 7 11 0x6585c9e62f65b92e1455ec999531fc67c67cf157c0b93d4db3bc14d2e4f30bd1e63165148d28caf0bda8664c3c462867dad2cabcafe1b616e1025c5a93d4a48a985157952c316292ca8fa798524892cabb932d885c58b28a5254d11d171764286b8b5213e13e09f274cb29c31670c9f1bc0b92bc275d55e470465ab24c9ea0a2af21e6bd8764b915954c5e54564c7f15e1fe0db5e5b16dd65305f3))))
(br 49
(br 186
(pk 5 7 0x17b3262be34c5fc6f0ff2fe2fecda664b862c7f93e70c70c66d7f5ecaf0c5b5e1de3fddb11d1bdb7)
(br 222
(pk 7 10 0x5b8c99960de11d0812cc70c70d5334c6f25c34c16e99a6e1cb52c1f59354c7f5fc1b6c989986db263f85b862d4d1f460c6f6dcef03e86f1fc0de5992e1330c5aa6db8de6088b3fc1c33fc9f16e0ff4cc7b1a904a9b2a48a2b623886282caa2af65fc5ec315c33fcd91c91bf07d3fd9d3254d06fd7b22c2e426cff0c19fe8e87f9592346f304af)
(pk 7 11 0x514a48a28a29dece84cce1af2386a29535fc2ca17aa992e28a326a98fe57c0c5aca4c97277877832c9f2e435e4f8ef0cb3d49d13717f5ec1669bb2626e5144dcff14526e2fea99ea2f25ec3fd93595ff1fc26446828d8b59428a4c8ce8cb1bcff6dcc104f9820996c4d314532c1fc375c95241fe79aca0995143253717b01f57b6a4c93fd9d2bde1)))
(br 87
(pk 7 12 0x9f18a2f43043fc9918300ded591abd9e60dfaf6c58f65e8c194327cd903bcb927ca28378f33fccb0798ef286d58b28d4b56b88cd93703eb523bc3063798a7fb3a0379667f9826484744c99211a2eab29262fa37e5958b3ccd3)
(br 105
(pk 6 8 0x33a648598ea1925e57d25c3c4a984386f2cc52ca2b3a15334e6d82e44399a5eaf23f867cb30b90de4b852c475ab5f4788feaf86283d4db2e4ef)
(pk 7 11 0x2e47d03f89f2e43ccbd32c67c0d23e8798de3f96603fd692f454c4d9723f879b3e19a15326c3346c9e63f9664586d86d88b0cb1bc62c1124d8a5b165c8ff67c9f0b91fe0f322c27c33a7f9923796607784fb564eafa35ea29530cdb3a64cff32c7f30409b2e49f17f0c53fc594b93241466281fc4b9fe5e85dc5ddab6a4b936c1595949702e5ab6a57d1e209f67c195594f31fcff32d75))))))
(br 214
(br 38
(br 161
(pk 6 10 0x64462d5f2d209706f2cd6f03156f3240c535e64ade62c9d2bd9d0ceb5e1922f51d52413e668a98f334c3145e89936cf5)
(br 175
(pk 5 7 0x5e41ea60bca52c5d41bcc160c67c6bd950b297ec59e607a92ec5817a46b16788645950bf09925d8b2e4d3)
(br 189
(pk 7 9 0xc5b926a45957906c97a07b324c56745bc2e4971a60d93fc5bc234971a67997a0ce946f193e4586c8d316f60c172c58b299d65433aca86fce1936c59921913b2c58bcaca0c11a428ac89b2ce91a798de14562c326bb8b7a8ace8ca8a28ce9666cb2233a0f53058b5e499)
(pk 7 8 0xc98cd9935dc292bb99560c1821b634cb93d58b1951b61b6608c58c1334292d798b32462cb88bb969584304ea9655e4c51791af1655e5771450bd1b25f8bc8f53bd8b0db1452041b2469e20c5b26b2836cd909964c8d2e57f34da5))))
(br 27
(br 175
(pk 6 8 0xbf860dab6442f6c88a48d366da91650a1b52ba8a1b56ca8b8829cdd72429a5c80992e5e352c9734c3cc365ab0b379c29d6f3058b)
(br 119
(pk 6 7 0x2c26282d99a5b8628c10a70519a6b29726d81425c9361820de4749d2dc1a467499050c8547419d1ec9d26c7d2bcc9)
(br 161
(pk 5 7 0x19234d8b11d316d787a85a59d0f562c811494741b67a9496bd6f)
(br 189
(pk 6 9 0x1a61ab64416552cd31ab70d8b3cc059972a296e33a13a19234caf62c1665ca8a79afe1693567981955a5ab1bc5fd9b2dd6f0458a72f433aa59961650af674c919d1772ccbd314ff)
(pk 7 11 0x3360a2b56dfb1609d6a41bd6a59b52c5f4a2b561456ac78dbf64c1bd62d4b1450f362dab0b71e6e195e19d62c352c5a9631628a1452bd8b645ab1bd7f13330608e98259828a6c95e40afe3221ee5e460daf2056f17931629616ed5859b2619228a0b71f4b93647895e23a6542f2beb1637afe69862c62c64d61764d9078afe585690c5bc659579315a5)))))
(br 206
(pk 7 9 0xc181eeb4b5eb798b1b70ff11a2f24c82f246b8637afe13218a6484c88d30416e409373dd6f5ec2deba869a8a1a60d9085325754dc17f34cd9514730a29821b20af1f4c95d4ff14b1775a40fa648f72ea4d864878d935ed37275c1)
(br 164
(pk 5 6 0x33664c32677aee1615dc64cb0afeca8c186e9bd16134d9b7240cd3bd7d1775e55b)
(pk 7 10 0x175195322bf8bb899afe1335fc5dcbf9a6e4b4a2eaaf86f5b11a6322c1af617f17557cd90b7953305691a515362d790c10c16a4362c88d78c8b82bfa8a09f3045e49909f54c0cd27cc104e9a64c972c5bc63521321a5264644de8de60afe18b09906f13259b226cb623165fc56c66d7f6a57571cf50b90214bd2e46f0e6b162dec88bf8b8b162fec8bb26c8c8ad20d29825d58b5e565)))))
(br 225
(br 49
(br 164
(pk 5 7 0x17d5fdbd15b5d42f65f8bd95edf834dc916f6745fce483257b6759566c2c2698bd86f6f51d)
(pk 7 11 0xb75fc5ec6545c5a519b5ed7f6f464454d95195585751592862fe16e2fd6f66c2dea1aa62a6145644bd97e0ff22c1b65f8a193e33850c9f17b3fc0de69afe4bb7a2c23fc5ecb7b36286a9aea6c8a186e8a28508dd5bd7b66c16e6c8c90599927f93e57b3a1822a6ce8474b709f2bc3bcbf8af34de10c5a862f609f6946f5fc27c5b9de33a1828e8304d927caf6f423a5b8db0b71b64d8f30c117b2de57cacb3654cdd5d4f5))
(br 213
(pk 7 10 0x1ec6d97e2be4f9b213e09f22cbf52417e4f8db0bf15f27cd90ca97e19a3065ecbd47549079af623abf81b64f9721b61b64f9b2c5bfe3385ec50c2ead498b57c872cc1e6bd8c5abe5fade05244f2cc3364597e352286c588b27d5f67c0d93cc8ea860d29a64384e87d09b1ba325431ec890d48d93cc2f426462c7897a6c88e9923daf617a0b326c1c54336416650c9b0833bcc927caf)
(pk 7 10 0xf328617b0d4b2acdb3a6481fecdaf60af27cf50c51b6037ae250c8d27c0b92bc9f3d5f330411d5f54915f2a65e8224b097e292779b631654cf334c54c8e82a63893e2a656cdb6a415e4f8ac97a09f1b6375a971cf503e9922fe6c8ac84dd955ed9b16f54d9d0dd0ff2b66487786559d5ed9b52575)))
(br 153
(pk 5 7 0x2927f8bf8579436fd8b0579af62c25462c4dd7f3d42bc7fb3ad2aee17a5fd53)
(pk 7 11 0x62c34a6758b6dc37ea2af628a33a64857cc9aca28a15364d5932c26eac992608bd80fea2acab38a98d78b0b4a5f87a9613bd9334de118317732a54c5fd3764c5fc9baf67b862d65153306658a9983077b3a64b7a0a9b3abf87a82e4f31d58b34c2a650d8b0ff0d916ed7b06db838ec193e306bb833aa28dfb1679acabd8de069b16af857cf3286df836459ccb3fc0d362ca997e5a49bb7e09f1a55958b14354daf64c8b)))))))
(br 169
(br 175
(br 165
(pk 7 12 0x594db16d14e3f8d48f518b595e10534931812f23f8c587a91e1696345fc1ccb2b16c0c0a63b7e1c582c6044c8e58a689982dd56340c5c16d3b02e48d48c5baa1327a8c5acaf084b8c08c48c162cdb7cd9734c0db69d8b038ec58ded6b060c4b02d48605890fe0de609b6cbac60d194e312cb8cdb02d48d498170429a65d8119734ed4b160dfb5ac59a9062885132e2b023826a5895e587)
(br 161
(pk 7 9 0x4f9e6375ab04e5976ac6a44e5ab654bd0cd02a4c37a4d33d430e0bd1adab34c3565e8dd654e7021cb31fc4f861c9f0598799864781f49b0fe4fb566c85989f5ccc902e2d7b2aba8c89a91a971c19739c9b19771d8b61cdb)
(br 156
(pk 7 10 0x5fc6b45948f386df975177177191655755bc2de12a12a45b5ec882f46090ebc85f5730ff5e57704ab2202f47f1feefb22d7b2a11e0c323c7942e4c124c30c53bce33b16d58b28392d6b565e8c186e9827382cd970bd5e46bc2cdb159417e32ca907f19a59b567f860ce716f6ac050b461bd916ac7f16518b6acc136d63)
(br 166
(pk 7 10 0x60434e61d816a4197605871c70e4992f1ac619a12a64b56c88605890d3b2e61da90bab02b998a1756040dd192b4864b92c080992e467725736adc10c19a76046a465da72546a43346c8ce3065f43646709f14e17e1fe628ce0715e9605a931e0b255ab06b4dfaca1bf765ab644634c08c09916ada961d8b)
(pk 7 11 0x71db104b9b6d38365651b134ec086046bd652ccff0c71a936269c69de717968c9336d970304932cc24cba8c129c0c539cb30644ff3646d94e5d42f462cc103058b165116c092659bfe3387f8644c91ce5f87f8d917517305e9fec88de649663f8c08604935cc0db6c5790c96256517317366c36c64b02302ba86499b6259131dab)))))
(br 203
(br 127
(br 98
(pk 6 8 0x39c2f46bd77175bd0205736f4b186241bc3ab02ce8c0865989275a961d4d0bbb3a30e25c30e549861871bcb319d19d604c48bade8c48ce85199ab18312c39b629cc159537)
(br 84
(pk 7 11 0x67429cbd18b534a28668c485e99a10eb7b560cab3a6c80c3624a3365370cd1b2a6b0e458ce9af059a9a0f3625376dc17a6d82f58b31cb781eca70871fd376ac37e6c8675c95341a96240facab3a6da6ec393a1952046c4a6ae21ce598c48cab3a312368d894d5c4cb58c39c312de8bca8a1ce4ab9a1ce5156d1a91a96244dd71674c1)
(pk 6 9 0xc909c8ca19259861c8b1f4bd0ce8d95dc03653727469675a90255376dc6dd9d564c10b199a2f2608b18378cd9b239cc14cd6d)))
(br 183
(pk 6 9 0x364db514192378f701bdc736d8750c186a19590f736cbb8618c90bcae26d89c98a1860c3654c91871956bcdb50c6f2843d465963099058ccd1826d952a285e8b1ab29c8325ab35e1a94e40c93dd957a57350c87)
(br 191
(br 55
(br 188
(pk 7 10 0xd31c358c2fa698e1ac6322db88618217215958c4e97a13a1967a9824d8609870609eabe817ac4ac617208e5e93a304db2a4564126e58be1392e475039cb370c4334dc90dea96396c38de9630e70305c3674cb52d5916330e70c6a54b36cc5)
(br 206
(pk 7 11 0x27214518edfab2021d5972db705cdbd6dcc11b739a2b2f582855970d634dc6a418af4812ed3862bd26cb520e1ac6248c18508608c521dc32758936c5b4d48352a69522c631c58c812cc27460458d4d2a4a17240cb087175a934c10ef4ac6629921a61bd26c37ef59a6e4864963182508e5825df31f372dc93862c6102325a932c39c1365099604e96639624c9b125a96f4c55654b1370c51923d2cab5213a3963de396c0a9a4d93762587)
(pk 7 10 0xdb8db8d3b86b1862440ac613778c2241ea39c7534dc310dc90d4afa2cac3809570de376436c78da9064952e1942b1b2a0605a96241f3535a934c284625a958d4b0adb1229ad4b0e6284e8c3811260afa7a9521bf1bf2e4db0c921cd306497a1372f5870ac8ca608e29891a90bd624126639924e8514dd1893d4c12a4a11590c0a96c48ac8db3041811d54b34c396c086fd814dd87315c1)))
(br 79
(pk 6 7 0x266296c3878d79059a667bada18247430e4db120c0ab63299208129c06361cc91f59d17d08e94e0c152cdb19d205c95e4a9)
(br 188
(pk 6 7 0x6a5b739d7d0a94dc39c58ca59b614b56452cdb6fc0fad48d385c9ce6c926e484c8cd839cdf996a5ab236cc5)
(br 206
(pk 6 8 0x4e84eb124c8b68274c56046dc4dc65b5210ef48fa648b198701f4d96a5450a131234e6c864ca76a54b36c136df8304d92840db6fd733261967cc284448f36f54b29d59)
(pk 7 9 0x10a21c26e7b9e66481a4d91726d8fa0cb3cc6d94e19b604264b19b203e99262581181266cd8a6b0ed498a30e304182296c49b604390a3e9925483cc2e4db29c6243dc699920508ea4e9b63e9660c3b024c834ce756419b6040fa4eb52439921bf3e62b2625bd52cdb315c1)))))
(pk 5 8 0x18eff9822e6a58064982c4afa99b5631651439c2f5ab1a936c0550fefdb565ccc950d87))))
(br 161
(pk 7 10 0x304a906247d3d460ce75f46a4644674b9b2ac1847b566486a569047986c1823cc317930673afa8786186c4c33342e64286446a5731751eece9023565cd6d3cc30e6c9866480c96a46f1b24b8c88649ee3d44e4b68bc9ea112b989ad68d798706f3d48f36d6f)
(br 182
(pk 7 12 0x6cb5a16336458c7a91e33ad69b6b785c96f1815e46343dc745a9675735fc1ce7f87a82c66c9feceade33a0ff675ad0d303f9927bb02bfa66009a2249b2f59d2e6d68e71a60c51bf26d9d037b064cc630c9037b0665833a37b921a96753319d5e44d6b41fcbc8c9b06738db8d1864b52998538930d4b3adb84c893605bf0205a939c32533029df36741726db02df8fe69868dad10f60d635fd4b)
(br 196
(br 155
(pk 7 11 0x3243026db1a1cebcafe18136c5dcc943c09d29cbd19208b2f430e2197e6c9fe0c38c397a1b65fab687860864a66bf82646ace72f423c11e62cac91a5f814e4a86058722c6b0e71f4bd3641f4037b222493a6c856c632f4c93fc9b02fd650e75e439ca15fc60461c7b95b32462c245651871d93dc0f77bd8756d8136d0f0d930235656c1711f4e75e5bd3fcc5)
(br 77
(pk 7 11 0x73873afa18b2f460a962f256d0f0c1b6e1fe39dab0c1b3aa58305ab04f8de3fd794cdaf0b2ba61b618a1a664b02ad832cc90933143145f9610c90c536417e6cab6d4bde7f8352bc8c0b067fa96c38b29871c307fb021ef6059d61d5b0ceac6c183fdad0629ce699634e41c32859d0ceac6eaa96010e448cb1bcbd5f464827c3fcbf364630d30d366d814cd7f)
(pk 7 10 0x1fec886ca663187384cd9d70c604f71821ee1927f8a596339cc5038618adb9cefd94e1812a53334d7f0ff0c95bc674364ff03fd4d675877641fec3b020a5b3a64861ccb0c39166c9fe19d61d810cc52c3fd87043a1e35e7f8498ff61c19299ade318a587fb0e10f2de6483e8bd3fc630ccc574c43c4cc2f50f5dc1b6598739820ca2ccbd5fc1ce7f85e8e72c2b4873874d9d52c3fd336bc6a42759d1fe52d870ac8ff18c1632cdc339d7f31467)))
(pk 7 11 0x36c1324da1ea28b98db1390db1f4a68c943d7711d0b2af22665eafa2ca4ccc907f13a2ca6486288e97a498ac86495217e8e9e631821ebc932296ac807d3cdbf0cd98aada9a2b60b326c7f4ccc906c9321b724d4d2960b9264a594d084db6043142b2e183154d6dc9b39d7f))))))
(br 175
(br 161
(br 120
(pk 6 8 0x2ea6488d15929c2f412e5e91a698be8d89756a41eac695919c346312c6ac62de0cd5f4676ad710a4823cd93259f61cc309502ec8d1f4d91752722725398a32e1fc58cb95f43863865dac61bf52cd3564e7)
(br 183
(pk 7 9 0x2e64699a3242f46c94e08f08f3cc6eafa10e0f3175491951ab1e6479b2649862ea2e619758ccab560fa1ba58d7308b30e6c91a4086a4fab2a0458f6428f304e9923eb568e96e1723045243048d09d182618337b41f468c2e460986b1b3e1635cc5cc8d204db)
(br 190
(pk 7 12 0x39ce4818664b521ce65cf51743743251d0c3b52525950e71971ced58cf83d4c5ad2cb879b562ebfe4f85cda91ab1ab39c6ad9712c70439d890cd5e46169c1825e86e8b198273b2235632e1977fc9d1393354906099a7a91e066b567981924f86687f135ab2f433436c9f0d330cf505487f58c5e41fdc761c5644e5790ac9791954b1a9254d339cb9)
(br 197
(pk 7 9 0x2b25e4d586085a58736ca70cfb4239236c25c8d5e5a70bd0255d9654810d92e6648b98b9ac614ec39b6c882f430e539b2468b9829d736b4db14b0db1eac3861cc96ac9f0f30db2f436cf50f303db1a6d9b261852da708536421e4c9a614b14b29cd31a907549769cbb58d5905358729cdb39cb9)
(pk 6 10 0x356b89730d5b221635b58d39c25c3040fe6dac60c9645ab5c4b98b98479a62ec186b18619764bc0e26836c1f4e758cca85b5ab1ab1ceb1b2261c8106d8fe07f3d48f0b19b6163364c32ed9f)))))
(br 164
(br 195
(pk 6 8 0xb29793fc1815fdab1ab3254d0b78649e22de09b70dab3fcbd17d2de0bf3fc6e8788e19425e8cee083fd7b5e589)
(br 177
(pk 7 11 0xfebf9956ac32ad58ca97ae4860d950c1b2aec8334ff19577c1cb2ccb72de1952ccff1fc65460cd0af61fe36464aca4ab623420ff1fc36495655396bc6c432ed8b923926843fc0bd264ff32cb29a16c43965e8fa9ad77d896ac137725ad0b6b5ad183565ecbd77d895fd79)
(pk 7 12 0x38b0630c1891fe338c492a6180cec48d2c1bbe0c096e5f47f0a11ba2ccc705eae62dc1a4610349fe0fa6c8349a1334710b707d364996c40ff1a46eb82a6b9219a2f43351d181029d391816c4ff334272be9ba1860c3334ff77c690a11961ba1bad0ae60b72a42dcdd027ca92dccd1951950cb5b5970ff1f326ec4b025e9e63f81867f8618b7375af2548b032ddf65c325ab0cd0cd35e296f0b2e0639863128ebbe1393344e4bd725ab5f4d3)))
(br 166
(br 195
(pk 7 13 0xb28b28d39c960469da92e43021652e5853341ab1bcd3b02594c907fb12196605a91c9352c298af28d5839dab030d8d6adc36a5671810dfb7658d910d585d644c08734b9023c2e9264a8cd23ac88a5b026cbb25a411a6c8d097212665c68c0db5fdc3634e76ac2e42e5a11a7315816a58b)
(br 74
(pk 7 11 0xe702dce71fc31493067c932e58b7cc352629910dfae606cb865ccff6a5671c30c50d0b526c8ce1921a778c9331c18a5c98105cb42ec81765cb429c8488c09921ce604d96440c52a45c9ce1c33fcd9031da1755736a60b62dab1a71a76acb2817765cf2b525c830a7396e1975cda93fcc50b29921722fce705f89d0c931dab0d49a165cc18cf8c719f18ef49265c98618611d32465cc18648936acc3605df62d63)
(br 63
(pk 7 9 0x5642e65c963066b8259dab3fc58cb38cf8d5b12e0b4e0bbb52b1869d9730a7f81f4c9062563325811a91fe62bca0e75cc37ecfb4e19a32417233ae6be8498cf9721776ad7d34dc17246ac798b197d6a40b334de37041922683244d6040c96ac79b02e0b2259ddf)
(pk 7 11 0x3223062fa699ce0625e358d9717d14b65cbab8232e065de530cb958d8b6042c69c858d7d6a434c668dd05fb163340d922d8b2e4ff19c3fcc88df8be942e081364e9920a937469cc924d8b0ff32cc76ac0d598634d813246046a40bbb2ed4ac6b99722fe34ecb839cb95ccff3145cc061bd2c0ae6638c0afa23a159604e734dc1026c69b026485f5971730b934c196669fe0dd19d7d6adc11a5c9))))
(br 165
(br 177
(pk 7 9 0x1ad5fc5dc5c4d09ce594b90364db65c5e4cb1c46c43fc8d078b2e5e57f6246b417f70dad6245943fccb6c41a962da102e58b724c90725d76242845c860b16d39b6cb8de1656c4c4811e599ce3c42ecff2345b40e7605c90be9fe595796c4b90625cd63444869c931af60ccb5fc99)
(br 105
(pk 7 11 0x36269cbc83c6d3b16b28182ddc060c5af2d4862cbc982bebc67381962ca479266385b5a71795f47f05e47f5f418172da703fb4ebf8beaf20ea2cab4b1649bc61721e219f5e417247b16f19261795f43058b0bc87389362d7d78ca73cdbf01325c92ed382fe5b4c569c5e57d68d97)
(pk 6 10 0x3f899049b1631c6a40c760c930cb18e79bc6be9ea3122f229c2cd8b3cd650f5073b863ccb9079aca7f83ccff1fdf30c4afa31634e62cb30b91a708f62c62d972cc6046d94e218605bf0beb7ec4c06798c08ff60d87)))
(pk 7 10 0xb7873b865cc58c16f6256362c2fe7a975704891852f230a5e5731795d4634316634bcb92738c69790970c0b1af39865d86183fdc95ccc0b2eb1b4e306182b38698c5ac602e972c597f3045ecc599719732ab18196cb98e352634b9305e33d40b1972c5b4232e1c965c2ee59b42b182e5af5d5a90b91a65d5c15cd39)))))
(br 166
(br 187
(br 127
(br 98
(pk 6 12 0xb488e8ceaf62d2b295e34e3561ff58da75cc58418658d5b6258716518719c5cc99861af6594af694d9183060c471241c8c195234a6cb122b2cb8999632e661c30abab4ad38b89695942cec19635ece7)
(pk 7 11 0x2c6695a72dc58cef0852d2b28be828cbdb0ece8b1966a48302f28ca1de2684f82fc6b5ec9d09b14b5ec2dc1deb997630607b6a57365c9f2ca3e95e64858d970b18fa7784e5635941a4b98674bf5ec5ccc39633bd4933431657857b3a15b356c3b121d9316c3af60bb1675ec670585a925428a4684cc9b1f59d0b959caf694d9))
(br 109
(pk 7 11 0x69ae62fa524b9b0e2e61a6d286985f5c15cc0c5705731bdab5fc594b98584d36945f5c11612fa3782e5612fac3a1e0ef5cc173694c55859f17f02ec8e99218aacb2eb98c59ce3122e677b0e2b65f465cad828da71fd7f1de69a9630e5cc584c506cac21babeb1219d37ab994565d63)
(br 91
(pk 7 9 0x2e613366cb9afe1871ab7059b17320439cb99871a92b2cdb0a5c8698dd050ab210266865d593659d514356334d915b524694694a4ab6e2ac2027559284bb04e8778fa0af1f5c12858103b92a09d2855b52434c2cc9d33439c31c6ac39c775fca13757d)
(pk 7 12 0xb482eca10e72a4dd0cb9020a90ef2846930ccd01e2578674f167cc51de2fa0cb9724a9b218a364af34cc300c32857b274dd0a5936132172468a28999724a9a66c823d9f17b62c12211a3bb3a7898a73ab2057942be98b08f03dda962c2a47b2bc7d057b3e30a17d67c6c5c1284b493a15e2fcf10d90d59b25f85c96143c584274f12bcc504e95e17d65d0f34c2ca478be85cc6057d284b956cef30cc9))))
(br 179
(br 127
(br 98
(pk 6 9 0x1a76756316160c126126578bb684638c1ac2b98c18cb82ec60d7f70d8958c18361dd96ac0cbb4eceac661d732642d2ce8d297e2d26a5730a90cec385a46957367460d87584c3)
(pk 7 12 0x1ce5cc5944e8b285d8799022ca5c9964f99a1832bc39cb29732e458c56cdf9865f9b22e62e6638c38ceac6c185cda716360c32c69c8e8b48aab983658d39dfd174334910bf03d24a9866c9ce0c361cd3ae60c19b2e8b3abd81f45fc4a8619bd2343e9b2ceb12548b285c89d0f3102549960bb09d0face996594564bd8bb5ccc905dae61976a4352c3b0a5c84686fcc35ecbf364b7))
(pk 7 11 0xce9631971ab5ccc383c4af2c68798621e50c176fdac61ba1635fcb772c3565f84e8d48b9ab2cba1e61865d0f0b9b2eb19261ba312ce85650f65c0d9474b76ac514cf8cf8ac99f2bdbf5cd9b0d5b161baac834a6c95ebf8be81ba61a86aca1ec19ce1c16a44758908f1cecf80b919d23c57b2e2e6bd95217e11e579a6c582bcdd17234a15ebda7204796e24caf365456fcf3))
(br 191
(br 177
(pk 6 10 0x12673b5619a3865cd9702743d9966485b99f365890cf8beb56c4843c24c6f2ccceb2e738604ceb0e2b62b68e8de0c098a1a92059d1bd9736da706f469c70dbd52d9d62583)
(br 173
(pk 6 9 0x60c6f36c604f31835d404d69cdb165302794ff3141a617e284cb90205f93269b3606b4812dcd93cd4506a47d27c196a5b121a75cdab06a4c524c09b2dc7d3cd873fd9d)
(pk 7 12 0x6cb2e13e675c13fc312c18314d38675c311d69ca165cdb0c19972a4f30ce9a90c1b86c498a738648ff0c539c1e6658d498a03eb3ac183e9e664b7a5785ecf30bd9ce6a4352ceb12c68674f365d8701726cb4ecb865cb901fd970bed39b2738538dfa8a0deb125edbf62cf334d4b)))
(br 195
(br 161
(pk 5 7 0x3348111e14537427c514b73646495e0b9b3e6db4e19132583)
(br 177
(pk 6 8 0x1a331a126302594db2f619d67c594c0ba6c4b4e0ff2dcb08b08624c0b4ec887fb2ee98d68e70779b63fd8967583)
(pk 7 11 0x30616174c5159d17b62cf31810b099d60c9f0c1ac204798ac5bae17362cb939c624352c5bae19762cb917d0a960ca73cd9f0b0b06778668668549925183cd7b62c15ee58d4926073926dfae619d19ab0b06629fe28a17d60c05b946cdafac4b021de3465b8312c0b062e63bda736c26c5b86184bbca186cb9b21b22a42c2df83a8cbb7ec0861b525c9267f98a183584365450a90bd9bf30c5eca90bf16eeb9b234a0f3625bf6acff6755b)))
(pk 6 10 0x5ca8aad85cc5cc5ccc32e56369c2b2286296f6ae61b61e206847f5ccc52e5ed58da739c604b18705430a591ec0afa03659d52ce73c583)))))
(br 172
(br 187
(br 155
(br 119
(pk 6 7 0x2c65b8db1630af3fc5cc594e4ac66d93215e15e15e2e65cb2eb18579810af3025db3e0e2b46ba8d7ac60af65d9b5bcc3)
(br 196
(pk 6 8 0x64cff0c94cc0bd39dd51332c6cea7219758c181705972f2c9b7a0305ff3fd330bc87fbbe4e8ea982c9865dbd2fe14965c99baeb196e1c9704326266b19ceea8cbb02266266de963674c5)
(pk 7 11 0xce86756f19d13966d332bc33adf96f3040e712a675334e419d26593073b7eb998216f6757531464ca486688791a07f64c878bace830d732de19d4e5332bc166674ff04785c8fe7fa662cab79820598ceadee0a66ba8674e98d4a720f643da77244cc6d85790f30dbd58c1756040493648d675bd181175173305c116337a5d59d1742c6305852e617f2045bc579862fe2bcba9cecea721c15bc0af3fdbd58d6531597)))
(br 165
(pk 7 11 0xf10af1330a7172cf91e69811e5147f34c515630698fe19d16d9766c5f469d6317d165264d3604db069afa3c460c3146c902ce8b184ccb198a066699e21a6beb3e13a3746ca1e35251462421ed3b2ec08cbb36bf9ce2926743141831ac9b133314bd624192c485258912433a64b7a578628c1b0a64c3cc36427c5dada9985e8c18de1ce53b7ace8314be976b998237a69c264ef58cff)
(br 162
(pk 5 8 0x1733dcb7364364738f334c6dc74d7b30c2ca608364811b63ccf75bc1eabc97b0ceb7a272675af65d63)
(pk 7 12 0x3c4c513318904cd8d62da5754f505f5c96946f4c58cfafacbae635e31631663ae60c577c2ca5c861b163fcc159c6a4cdadee085cc3bc4cdaf3fc1e639cd30b291a619332e4c103fcb930434a5c9734cd8b1731975957d61467c998cdafe0c334c99b160d923465cd326658cf10c10b74ccb19fe2d2b7b3a0d34cc28ccdbbe19d5b4c48ce97570432e19a77b5eb19fe312392e0afa2ea1836bd8919b19b67dc15bd49))))
(br 193
(br 161
(pk 4 5 0x30cdd0f75cc3c59d17307995e788d297b5f567)
(pk 7 12 0x58c58c18ec49652e660ace1360c718a15eb98d28c70ff30c3fd7b59567031dd519b595895bcc17041635fc2c6b39fe2c6b796e0b716332e78afe2c6b798ace813a618312d799b0f458c952dd6f52458c254ce9ce0af3041267f8738c1785bf0b9073b3a7f8d1873982f0869cbeae61ce0e726cff1e6ceb7a5387f86f59d06fd9d3fd8970c36469c675c331433adeada738db97303ccf16f59d65c6f5fd4b))
(br 127
(br 155
(pk 7 10 0x3cd653043146f5795fc69c2e459b2e33e6fc5d4305c165c0b924cc152cc50cd0af1266285da9677ae633e5fca4824d6506c92e19277830d9d32662b122ca18a7384985b9ce0ecaf209368cc52ddff1fc36c215e30629657349325d9769d63)
(pk 7 9 0x1892eccb83658917b62c304b198a29216d17b64dbf6f4b1af2a586c8e18e0bc26085b877b1632e35e65c669decea7219258c1976759b5d5495bc30c6342bc11ac2982b280d660b86182c9963674b70cd0c3304b98ce8ce93a33a6684691d304b751567))
(br 121
(pk 6 9 0x2e61a6515670f714b65d7f05794914933aba82e5751453dc8f0810dd2842febaa922ca0b922cb9aea9bb2e5bade0a28cb8f750c9f59c0ce91ea1acecf89b865cd352d7f03ce50ae6cb9455bda7)
(br 115
(pk 7 10 0x34c65dc35fc3045fcaf17f17f197374c55cd370dd1e215e2e6bd8b9b2ea2ace1732e40c358c9750c5ccb1a961e21af304b9033acb98687a860b722c5ecbf0d31ba87a8ab3858d4b1632fd371970cbac65c8698cbac6a281265bb2e9b8698b1825c6f37e69b1a2c634c6057304b8de182b98d31c358d9d65d4b5fda7)
(pk 7 11 0x9bb2eb18a18cb8a5b12b1b3a2860f76fc374c32ec50c0fe6091d52d975cc2ca0ef595890ef5cd3780c1deb197f1895bc1455bcf70348478dec48b7986b1bc619758c2fec696f7445bca1865d7f52c1975fd634dd896745bca5837acbac69b8b786999aa2aca4b858c23acb9a6a5821ecbac63125c4c50f70c4b3ab19de9bb020ef3dc1fcb28d352c028d73515973dd6f087b2e0dd0c7594a49395d56f30d9b))))))
(br 178
(br 162
(br 108
(br 189
(pk 7 9 0xc35dc3cd6f0e716f3cdbf1af20430c5cd9b0dface5bc5bc5bc2cd1d136dfbd2798b38ceb5e26e7646bd9d685772dc2720c6ce9160a717617ebcb3a09758d3923419717617630c496748d25429c4f8950b3b3a061b3ab3b4211608b2fc355e48d304ff)
(pk 7 11 0x1c11a15bc2726748b1827f8e08e08fa382ceb2a2e658c342b1aee1827fb5e1732ce292b7b561af67587026c50b3a4681775e4492641734ddab4e47d2bc023c7d264f36bcf702844db3a46982d285b8db1392bc3cc59ce7040ace5bb5e07d2645e4265a5204132bc85c8fa58cdb5fcd3))
(br 102
(pk 6 9 0x1165b865d6336c8506dae21fe36c6930436c1b62ddb100bad0b82bb8b18c39632dcff674895241af65c79ade0b79fe0c33fd773bc30c3cde15ecc10cb8214975ecff04485f4ef284c35dd630b71e61de5fcdb34d39)
(pk 7 11 0xf4bb269836c59cd36847345d4e45ec62d6f02644d5ec5dc3fd7b2359d069b4231a4286d8da3a22641e6b7b421b63361b64c9121de26e5ecff0d59d235c104989934c39c6d90a10a36836d7f32e5ec32ed889a2fe65c196d0af617b3cc1a4ff0bfb4a65c6947736c4d7342fe26e5b9321fecb85b869c693fd7b6748d5e4c1)))
(br 165
(pk 7 9 0x17d21e0b919269864afa0d36fc64b5e79817169d8943c192304304d8972be82c6ceaee9b9de6d8de834e3797260859d9d0a498b675871b11776b460ce70bd29cc15ec182c38b1811abc982bbb621873345a4c10578fa64b3a7781b76fd8b304b196715b2ce18328d631c160587624ff)
(br 164
(pk 7 11 0xcd1c15dc0c917ac3b122fa17b675875dc61c176d7aee12210a25cc93bd633fc0bf2459d1b61fe58c33a4c8e0942bb99218358c5ec1c16bdb112a675975dcb75bc0c93fd7b07fb2e5bc324950d18f3625871870e75ed952c60d1ade5786c8cd12a0cd1559d58c3821766485d99aceaf6bb96e1fe2ea2c6ceaee0d8b2ab190a1772846c57307d58ccd3bd37)
(pk 5 7 0x1bd5e4ff4dc0fae08e08b9b4234258cc719b3fda71971977043fc3fd7b3043fd634dd77))))
(br 164
(br 187
(pk 7 11 0x34c6245bcb68c3b12448d78d7ade7b9b630e30e0b72759b6ac17a7382fd8936c62428c6ad7f27428c58c6ad7f14caf2dd371971e57154502f45cca71fdb11af2b604d8925e8548bd163274b761d893fcd916114b684cd05090a6042fac4859ac23e8509630d31af58de3065c9578d8117d3961c168c5bc9bb62318448b7af6cd9320b7b42d88fa5b84d8c18cbac6478053254b758cb33fcc9)
(pk 6 10 0x7d70416f2b63e9862cd890af584ff1433341feb18b09ee1fe36c3fc955bc19235e6d8296658c91792f5bf3fd891891de0cd1d93259550d6161d83))
(br 161
(pk 6 9 0xcd1825840d9685ab5bc2a466afa3423bc1b2d581b2205633d4db5bc182798f51cebeb4e2fa2f22e62fa73ac2c3861cd90c90f536d895bd83)
(br 165
(br 127
(pk 6 8 0x2f42f4324956045cc1e653b162e6b3af60c118726d8b2ceb68182ad8812a47b4409b21b258c69cb6ae6bb8b68deb1618228da70932c6312deafe2c27642da705816258760cc5)
(pk 7 10 0x3044dc32c66b025489b861ca3604d96841973d466952be8b097d01b262a6ed0869afacf8c582849d0b334d7d5fce71730d962414ec38598c90b31632a4c50f51a618a0c56258161ca723d9f069c9d2cc6286693e19b7a456c624b1b2ed386493e3e8304c730e5f456c3257d69c1a6305732c6bb8625630eab1231dbd60c6f5fcdb))
(pk 5 7 0x5ec39cbdae21972e26042e2e6ae6bc99a0ff04f8db235cd3046847940d365de5715795dcd9))))))))))
(br 122
(br 163
(br 105
(br 106
(br 71
(br 87
(pk 5 9 0x5c8cd0ab021c49b3eb38f21262dcd91f45a424cd94cc2e416552db10d913a2f59d59c99)
(br 187
(pk 6 10 0x5b8cd8558fa33e694b4b7a156156cf8ef3dc1675f59f48c471691971742ac2dc5cb4a7b82e4ef48c352525dd04c8b93dda521c951a91976745f4cb85c56911dbd0ef48d4b16714e1935e4d2a3e0fa122558b93bd65)
(br 197
(pk 7 10 0xa595754c1e4cf5e4674308a5aa60d214e296599020952cc7933d5907308b30459454c67a96599b223e4cc1028f92e0592b20f2d492a0abb82ac8ab8d2b26bcaca2e21b178cabaf2a5b5e3822ae34ac9af20ba2f4d292ac884a822c552f420457c36dc11e4204204a704a92e378662e82284d897204cd734b9)
(pk 7 10 0x16752c7b817a2ac7d6a454c33a5eb26595950182e5aae54d9707d64d590b2af20d49495f4f75acafbb64d817a7b8fa05d2e4f317d2be0f21575f5976f459da752c12a6088f9792ce25cb906da96598e60e89590b58d245aea15f70d7904e9660d2264bd172beb9a0acba60692f5795f54b26d9f))))
(br 60
(pk 7 10 0x4c8660993bccb05fc6f2742ee7781dd1f0a58e677ab24c98a0592ac25c3a8156ac99e4598a05907526c18ac28ee378ba5c830499012e3a90e1b239e3164bb52a5afe3783787045ed59264379ce8f84a810ea5843936cf9166796614b66c1c12747d514136bf9570e72645ed331d413218a4e8d492a558ac8255a919f5658b674172bc8598bc8da4c821cb31f54559caf)
(br 181
(pk 7 10 0x598facf8658deaf86e862d5702987726d9f66c3656733c3142ee3581f43594e21d931491327b9562e22fa62d431853165dcc52e4ef0ab0288a29024e83e879ace4a9b212212214e668ea196b885e8cd204b90751673645f549264af)
(br 115
(br 92
(pk 6 10 0x4c8ea166164950398de488264408cd8eae48951840de4b89909503792a0b385362c4b204971840de1dd67244bd0d092611f25c23e4b8aa40824c398de23e3092a04ab52d08812445d)
(pk 7 10 0x12a50c9109509506f274b30b7292488cf9770d292aac9822c83c467c1f4379024e9662ee1772cc4d90212a2ac67cac8812cd6709b22cbd08b025c7308f8eebf93a539823482f59d3422ca326bf92606d26c674af65c182e081549d6157d0caaf617f2757d5242ca3e97706098a2fe5982f659a3ecf8e62a6196399360f35fcaf5e499))
(br 203
(br 27
(pk 7 10 0x9b069d4b25c54c675c755c8719f062da725cab8deaf84d8cf89b2f42e49316e8f82443a9360b89b66294e778488cf82e57d62c950204a75dc4db9e2aecd99e0bdb1616e13243b3616562c93254254334b95c42642659b0b3b3e62c93514af)
(pk 7 9 0x16e4e833c8306794e3383bca712ec58960cf20c5144089618b6740cd204b95c4f32bc1de23e4b8bd83e99a57bae18b18b0fcaf67c25c314a736c679360c112a5985e86784a8de598d214e12e33481061254b90672fa1dd5e56726487))
(pk 7 12 0xcd1d4334911772fe3165fd5f3641166687d0669724082bcab1164caf205e9225c81c16a57f3143145fcb915ec59b22a65fd690bf8cdb4ecf85c87d0cf9023a8cf916c5af24983358b0c999d0997057f060b4a7058b36411f69d9f0995dc334305e31a519eeab16bcb6218218219f274695a45fccf9320694779163a99a5cafa09906cb3ebcafe17f2cc690349e21221931b4995fcab19f56d49))))))
(br 96
(br 169
(pk 6 9 0xd4833a662faab82ccceb8e5dd971590a5aeebc84c8ce9561591e49b09e23a32c737047f23e14e2ac22c73ca718c2b223c5c9360b921cb566ccf)
(br 162
(pk 7 9 0x33e6888f0ab33c6843265fd7d0b71e6ceab211e16abf8ce84c96aa58d88e0b363826f57f1c137aa58d2bcaee1c1644678be8abb4a17f64d9d564156c58690b906d06d704ab047ace0a20dae0916678f20d889a5c836b8238234a2686d5fc995e56509d0b88da398378b8a962fa5c57f2e42cad085a8d0b3e4c83a8cf93a1b5c10cf0dfb16a58debc8d484c9a91b424c674675c12649d564e7)
(br 190
(br 71
(pk 6 9 0x66d773bc2f259c5ad975dd9f0cfb4616919f6a5a34745646c5a95dc951a90bc9dec99a70e70cd33dbd169352d58565851a50cf7741cce75e55752c0d2132bbaf21af64c2f5c156565)
(pk 7 10 0x112438598de1775fd1d1791571671fdc10abb3e62d5f0a73bce71a90990eabc86f14b0bcb2652c7f7041dc1ce398fe16526c2fe44b167b9de03d224cf2ac352d88c5839d575e4591660cf4743162c8b339c950e0ab21935dcd8af2b284b8cf9962a40bab16acb821bd785791641930a5993175c12ac7f14b1bcb35fcb9))
(pk 7 12 0x30a17f5945acba8a58d498abfa3a4382b2a5a3acf82f24ba963bc1a91b55933c0bd6b4971de33cd2826dd11655e47b47b5d50cdbdaceab2e0afe1796c4d5873a3e0976b433ed696b23a08f8ca538ab8de73b823521cebcabebf93a15723a0bc8cac99ceec8bc8afae2d886a4c89ce1e6356d4abe35a35a1ce0ea8ebcac88acaeae081bc8e932d2afe35223c5dd1d017926126259ce4a8116ec99e1b72cee0ab20431d43c9755e5652e58b))))
(br 76
(br 236
(pk 7 11 0x18a0ab3142acb93bc29c39cb31728f85c82ac6c96636811e55b1623ea998a19873854cab0a98571b545047aa66c9662fe2a46041957954cc51ad34209d604c2ab21ad52c2bccfb22bc854d8130a28a67c7758102a89d515cf5e5931912a609d3cd597acb91d42ac1ccb59ce18a23a5c9de3160bd5e4e714b2f617a18b2f4b95e56547c8b023c6109d4748717712236439c9d514b7)
(br 206
(pk 6 9 0x1a43142f439cc52755914b18a1810d9564bcb263f8bc826d8152c52d8b0bd0bd36d5747d531a1015cb315e3cab232e5a80e6598b57042bc19f0cc8f2cc2bc695772dc7d0b50b516e2b81d4b31a49d36545)
(pk 7 13 0x66d65514d0b8217f54c8eb2217f17f6455319118b0308ba2757d23ae0972e4813a5cb0a2fe2e40bd2757d17d69c614beafee4857835e16ecd8fac09b23267246d515c15646ac2acb30e71c15ac67d5f23d490f111d0d208b1345e87382bcbb89e3a8d097a2a839c4d2d439c5f5851cd6849d2e5c929219f3168e8bf826afabb8172ee89a17f6b4788da2cad0bbe1ad62c3babbafae485a8bf84596a368274b9685455e5b1)))
(br 186
(br 46
(pk 6 10 0x5dca994e19e458b719d1e22fea98e89710e6afa15f31456c6974454d715fcb96a42a6326c5aca2cad0af217930abd8cf8d4af6bf833ebfb862fe1937058b6bcbec161a954d7117717f66c62cc9864d7f7055367559)
(br 56
(pk 6 11 0xcf16e1e216aa985f4bd0ab0b517a2a62b6d5c32be90211f56da11535c4a96a40bbb82be97a2ee2eebe902a48c282f68f97a3157f1770a991662847d8b044b82bf97b0586a5535c559)
(br 16
(pk 7 11 0x5c8e8acec5867c7d0af5dc50cb90b9564a4afa07d29c2ac8708fb164b82e455b1611f26d5306794e156438970cd9302bcab5dd6705a9021531f4bd0bd0af23e3e9561122045e9725640af5dc7d0af2f5495f46708f9565c42bcb90b95642f54902a47d3142facf9792d454c55d8b0be9cecfb9a35623e0b526daf64d650cc66c8f8e8b3a3a2578b2af2b391e10e13a23e3dca90b95645fd495f4b7)
(pk 6 8 0xa985dcb5524595a1078b3e2faa4854cb51675fda92041ce548b90bc9662a411e54c025e8d22b26a4645c167433e4085e48f9724b8bb8ef2a55b))))
(pk 7 9 0x17a1025c58b1c116b2057d5dc2f42ac8147436c789b20bbb2a34a921b61661125e818a3cb8255ab21122d416e3a25ab826ca8a19b5e45c58b033559514102b886684097aac8aa1592745e4386e6ab24098acb82ccdb19e5a4314604bd565c154d9d)))))
(br 123
(br 119
(pk 7 12 0x2546086088f2dc678b285c916042a462596a17223cb5860821c8b24d930bcb5a2eec989319306f2de07d7bcb7b463c8e6c182845c9161423e826449037aee17b22caf73c274458fa3c8578264af1f48f48cd52ac0f2264629aa05f57f2ac0b533d7920d930af4cddb01cd832ac3063798ae399607310e3e8b709931416cb916f17218b66cd185c8835dcd12a4db)
(br 161
(pk 6 9 0x479aa2fa0cdb16459aa6780b91a23499e54c136c595327cd92cc67cc584b82a4612e413ec58beade2dbb62a65c448ca982dcd55bd9d64cdb)
(pk 7 10 0x285a30579aa998354f11360ab2a426412eceb264d9b69182646c9360d926c26447ade0fa78aee598c98bf8b5b26e3891873059982292bab5616b6bc5dc5dcd15fd935f45fd450459aa1662fe1aa68a46e38b5891b520d164d795dd6f2dc0d567c3165c86a8b9284d933c0f6578919aa06295e918b533cab05bd935e415e55a666584f84f99e00f678aee628a29364f848c9b33cd92cd7b)))
(br 153
(pk 7 13 0x1532641aa57a8604c8de74424c24c4f93a33a4cab26098a1021aa4e8564c50c52bc18a7fb3a17d05cb5ec595ea1982559ce0ab9aa398ab0ce8d95ec152558ce9b23d8e70608316ebb5abf8ce97d67c970752ac35ec582accd0b48da608e62de5a43057d5ed43033475304ef354af3cc54c5785d57d67c1e4578e7136bd8305af1ce0a713e2bcd9354c509f1aa1ce10e24c7309f2bddb0af18339dc73bccb)
(br 165
(br 96
(pk 7 11 0x3cc224659ce1161aa578a99960af18b1169199e1561655646592617f62cb339da531439c65862ce72cc15e79817d5a48b2ac4c9ce5485581aa9191667936bd81831cce72cc1cebe9960e703cce76a5ab5f45e4799fe3fabe05dccf1fcab0ab60c2ee5582bcab62c33c2bcab355230c99fe19d2ad770ff0ab1c106a942bc839cab942ac99ec59160cd284af3ccef)
(br 87
(pk 6 10 0x798cb06aae21b23559d3141aa5985099d0459726a8388459aa6c936062b86599ce17933ac19961b239cf35ec132688c29aa13213a6a9961e60f35c4b9334ef)
(pk 7 11 0x2a63627655f1d16a4d90af9b60d26a86d8d529c32c57cdb364049af24c99605655365d9d1561120b32a66d90a1232a66d8e25399a07f85ecff73c9932c5dc29c3149960451414ebf97754c2f27fabee79b66c8fe4e86b59f0ff5ec334ef05c4cf0ab3bcd519d0c59de6a99ade8be8658b499e6283cccf15b32cef6ac8b)))
(br 171
(pk 7 11 0xb78afa4610e2becf9e6658354c519d14e669b61aa1aa6c8cd827d9b14323cd530417217a2e25c8354b926ccd18b0d526c39c3bc2f49b35495039d8b3bd65304cf3cc3045e54510e153315c70c567ccb22c35465862d7b18b1ec48c77aca28a738be96b073afe2f2dfbae33a65c5c4cd19709b62c26c1e48b67cc150c0b91d4cd3bcd53ccaf)
(br 189
(pk 7 12 0x6ca6e0c11e4d506c49f33a669de0be9a2548334b733c2f2689de17539c730ac99a3c41823c8d08e793e689de918e38789aa0d533433e8f8d53c4cf0cd8f173c0e6e3b7e73a865585b84d862b46558bc9066583fc26c5b0b586370c8307910a9199e0a190a609ce5986e8558cf39c1d4538d28bd264d50d89695dc6c4ce8f62920752d65c9166a99a1aa13219f07925c9b355a507b1c35bc19d70c9b35523364f3)
(pk 6 8 0xb307d32c08b355231963ccb704389935410a18548cf1354ab0ce91e05c8ea669aa799de0304555f4335953cc0de1165599e11e2fa15435260b163c9e69182accf47543)))))))
(br 161
(br 175
(br 105
(br 74
(br 212
(pk 7 10 0x30461c7558b1875f4c30f30731f430e3e833d9f3cc61c678ded38c58c49cf67cc3a466a85b8a98b93042d62d65c8c38975f5d30beb3e61dbf30c304b39cf10f30edf8dec681e57d02eafaa58174d52962d2cfc0a0c325c70c7d58cc3b2e0c3a723c431261c7d355a107558b0f16257148c6242a4c103ccc367d670d0b1209d1a42cc793547d5f5ab)
(pk 6 9 0x5ccbb1872dc624f11a50e8b2ad586bcd51ba655a15f40b8ab2c68b983bab2525a11a319ec49aa54c34267d892b20f4982ac81dda1624715f5cd))
(br 165
(pk 7 10 0x3520b6982acb1a0c6ac6b89aa1a76342f2c38598c3b3ec4a46788df80ba224b9305590bcb7e11e61dab48c19f6a4d29820b92f2b89b637e0a924c33cb36ad231d46c45e4b49aa66b1630e07d6ad9f0cfb5618b625c15a40b4b16d5b8230e62461c59dab305a91743a6c386a59f6ac61c1a91ad5e4d561d9f84467d691dd7d)
(br 230
(pk 7 11 0xc130c5ac1858743c2f42646247d2d405d2f4776846ac2463bb1a25cc104db0e1823b86e8c23161ba1fdaf1890eec38fa4eafa1361366184b861d6b27425c61c9d175a704c98691834ed493a1684d99e2b21322dc62af2309aa1895b45e4b89ab0ecaf2c3b161791a45e5711c71d96ad876a553)
(pk 6 9 0x5e4918525955f42d2ca8272c5a1ee08ca9cb6c46906aaf2b88ec8ecb4a32a272f4b82c38a985a8d15f42d25d8d20d55e5711531862d4354b761e01))))
(br 93
(pk 7 11 0x355a977d7d0c69869183e92306aab2e78c48c31a71866a92a4e8b7824cf139c354678d78d7b2a618d2061aded4ae2ba86d86dade15963419eb7b124a873ccf16f06ad897d45d1a9175565af16f06ab52be92a61bbe1aa06a89e49b561aaca85088e92e05d26c6c4d58baafa1421b64badee98ce6186c4f12fa5aae2b182e4e71b213e1aa27ccf344095634b90d08bac58ba8c689b6a57d1a10acaeabeaae0b725d6f30cc1)
(br 135
(pk 6 9 0xb882d5891aab1861c910c5274344a90c499e5a9ce598ca9710b7b523421cd76da947c0f2694613146fcb78352b78fa4e84f92acab0e1bb684354334254b533da902ddb1184c50685d36c4149255a16ed9558cc3)
(pk 7 13 0x61cdb0cf3c436c58c3ccc133d7d0305a162c24668ade18630e669b60c3926c586a5c70875f4e706a86a99ac39b6a5812647cb930462c2e2ac9e218b1bad08224b96343446eba60c6af25c8609a162c1425c9e2cb9261715643557d47c71c375390770c13457d5bcc30b7b1208f1cd5c5a73541711ed95334db58c97))))
(br 181
(br 183
(br 153
(pk 4 6 0xbd95e79869575071cc16241bd636bcc3)
(br 62
(pk 6 11 0xd501b28f916ba8e49a958cc31891ad312e08c4b2a35eb19760d52ac0d9654d53cc1bc0b8b5eca9b25240ee55b12ba862cdd03988b374b70dec39865786c8254d50c484ab526aa465d82cd8736cf7)
(pk 7 10 0x18900e26ab92d68cfb12a485c56905587b99ecf8cf8d919f2ec33cf7794b1b12ce83ccaf0f71232bccf0b30bb2ac19e5d86795ec49a21e60bb624ab1b21e66a8c48af37e38e9199e4587351f0d3a3e5d88f86a8de1c76546bc1bd2333d892bcc36a415639a5d89195ed486bdd358c1491325d9aa7b81236a5956bc48d8b1af58c48c1896bd232ecf780c63)))
(br 143
(br 195
(pk 6 9 0x1a91715a41cc6a4b4857916618f76fc3dd890f30c539c0af3550f30c08b62d711696b43c46a57d624497a46241e2c48c5ad2ce82d2479861aa7b8af6a47d)
(pk 7 13 0x1162d26247d62c5f57b043c57986c5ac62fa0672ec39c37e355732bcc362d33133039d8b2ec684c343c1aa5d8db3dda716907bb3a6a4d50beb7a61855b120dd5f4071624cf3c41426c8309326a8578be9956241566786e85582f50f2c67899ec49160d922c352beac661892f485f47706aafa5a5a903dd895a478858c2ecf75641dd893559d1f407121cf3173057ae6c58355a95f4c34cd9f))
(br 195
(pk 7 11 0x10a26cdb0c69ee18b5a4c494965cd302ad8d30c23c1bcab5a415266d8d24c093634d33dcef1831ee23a334634d5197306d796e012ddb23cc1b5e73834c1b25b8f718d30d451dc3dcb917d17107bb3ad0b16b4b7e5785b86ab1a2d21bf1957a5d9634c30dd33628a1ce34abe94530d97524654654c6bd232a32a32a45bd2b482d2c69e254d890cbb1608b66d69169655a16750f)
(br 179
(pk 7 10 0xcf9452da0bda8a6a87894530d9d0bd8c18a28caa1eb9be6e0ab20be9860a96f45f4c12bdc10c6b3e38278b3ac4869d0f0be81737b4d52558d43cc307bb1a1e60d370cbeb1a31a5c91e1e634a1a6e1b1a67b3e1bd5f4342a290a32e32ebd9333cc17b6fc67ccf35467cc4b4a1aabe867da15cd8d2bda9)
(pk 7 11 0x1aa07b95e6a8136788d522de933c19526c7d316738374d50579aa13268c3b6be94526ce71f43b619ea293608b33d8b66cd30d0b3a0d22bcbb17d03c49b7a4cf0dd336d08336c5b3ac49160bd3c4b88ac8cf15962d9d5d41326a817a2bb3e1760dec593a5145ec6e9aa3e8bd86f49b76d9b34c1a6738788788c6678dd58cc3)))))
(br 169
(br 183
(pk 6 9 0x1ee0519ee3199e1956bc5d50f06e8fa51986071ca318ccf1890c49a2ca81b245b2a11e3ea1e1ba18d33dcf28cc348c30e668628b33dcdb)
(br 171
(pk 7 10 0xc48624d15f4c30c39b630d97064d596750f17118930c6257d06752326cc5af21a62f20890c127c624c5946cead2ac862456462d89705af5f59733c28c2ead7b16022d6962ccf34c6bc3125c5af65c6557330c1a6c49750b51a630c0c4b16bc9863eb56be827d7319533430c6545a59d18423c6182f5933164db7a698b984797362cf736d1f)
(pk 5 7 0x87836c87b16b985a46257d62c36c11e0de499a6c59eecb85ccc58698699eebc8c58c5af271d7d43d87)))
(br 145
(br 183
(br 196
(pk 7 10 0xbc8f1b96c68f30d10f362c06f69c1766ac06c68ee1b616d76c364474d171d8d0c3374a30c594205d98623a3cc62cdd22ca1124cf7340f771ca306788a62c33c375c70d930c6ac2ec4567c6fd8b7959d0354c106c85d8d2678d53dd8d1e6d492a1a236433c4386cace0a93446f09d374c30bb1e61e61bc99354af)
(pk 6 8 0x1b20f367d691d54745a468c1f5ab5e4344c686f0c14745a425c33cf32e4d56a57d06f33a19e1b6f78bcb5ac586d86d8cf0c32ecd947571))
(br 171
(pk 7 11 0x22ccf0cf2bc13ea497619f59cba86786795ebd834cbb0c99162bc31245b3e67af2ac83443145a99ec481ecbb0bb30c254ce99ecf8ce8efb121aa0af354d304d85792a6a99e189674c3685593c4312655c11bd0c4b0ed7a921aa0f37459509f09f3559f0354bb0d52bd495cdab18719e56461c142678182df9762bc09b22cc133cd552c33c33cd33cd9f5e57d)
(br 195
(pk 7 11 0x6d93e7b89362c7886986ad9f079b3ebcb4e1a21660d56fc69cdf9a65581dc9330d9f3c5890354ab3bc21e558b369d831ab1a767c27c34d1d85419f7557908e95ec183051d0af345bf0d332a08f6fd8b64c6a41de69af214b67d4969cd5011def34c6a4375d119f60d495d4354152df811e5a82a4a3345bf3bcd30344af068b52df9a76ad9f6257d)
(pk 7 12 0x17367d7b2f260c0479a6aca1e1a55e4b986781864a99e5d8674cdb1a52c8f6259f02bccf67c19e69819d5e4cf43cbd95eacb866a82bc15e67a9619e10e33c33af68cead23a23522699f0285d85799e7bb1acfb1218373c3640f24a99d354275691790a112ace99ec6ab2788ca959069b3e1bf5ec35419e68b3e7bb1ad48a58c6a1e0a133c3c66254b6f59f5e57d))))
(br 172
(br 193
(pk 6 10 0x4a87b2bdbf0a31bccf0ba95e7386a9750de1752bc28c57895274dd30c2bc7387b9755f41860f34cc9f2bc7bb161ee3c42bc6d85799e6a83053330d9f036e619466086d9eed3a3e21e2666086ed7d037a1e4cdef2bd67)
(br 205
(pk 7 11 0x6183e8d11865784d9a60f6b8ebd99e0c319e87812a8798619e5ecaf0386c699e878634cf67e0534c2bcf759c62c6bd7d0c31bf34ce701e48b33c15e67af633a5ec2bc6199e7880cd6bdcd5ed450cead214522c2e4db3dd8b6840c59466d8ba8baa666183058b17539caf6bc13669a1e15e2fa518698d0a8a0b9182b485d5db6bd7d1af19d5d42966084fb3ab4b16458d08d28e4b7e39abaafa0c10f4b9ecead25d58b30ccf65d57)
(pk 7 10 0x18612eb186a87d02cc4b1861bdd773cd30479a605d982f39ce0cf9a633e7b9b631618b4ccc11a673ae62961aa8785d869956c58156cf9a679af68f8c9819e69a1e618e78ce9a1049b2e69a1eb18608beb3e0bea6633d9f34cf359da7)))
(pk 7 10 0x15eb7869b162ae62d9b02e4db3bc18712e2ed6336d6f69c2ec1862eda75bc1a75bca31752ecdb60c33c2e6bc9b60cf6acbab060fa18b06a85ab12e0b2ee4b360776241aa2d43f9ded382a5890b90af3cd9f18d0688b9684f33bd9b61cd30355af0ab33c2740ee79932e6b1206acaf52c6bd8739c2a415e498a599e5bcb93cda93057d))))))
(br 164
(br 188
(br 172
(pk 6 9 0x2fec49b20d31e4684c48754be8f2e08ee0d96257f3541462ac349a20b2bb2248d29aa4097a0db724274d906d06d5142acbeafe68855da50ef15734c66c777046257f35499)
(br 175
(pk 7 11 0xd30be9a6bb86686997a18e0cd3bcbb6c42f4344a96256306c8cd0a91b2334c758c5dc2dc678db58d6f0918f36ac6042faa5aee698c496f04c9767fac6ef8fe0bea961397a40b7144d9624c7704342b1af61962ae48cb19aa0408bb96e6a9a619a0d329cdb06ad770d558c8f2dcc769c58c2c6639b6b78e68d6c02342c486b47d1d534c52d895dd7d1dd87)
(br 178
(pk 6 8 0x62458c491a62ee047b2e18e69b4eb19021020d2a7240a8a5f4b5077ac607934d7d05a8684d91f4b70beaee06d2d50f15b5fcd351499)
(br 145
(pk 7 10 0x2c62eab6b5a16e3c415e77963355870b69fe3825b5a75dc34ebf86317f05d93634d9f08f0d33bda72641866c8578c30579aa6993a1771866c8368c309f0d4d12a4f10618b196e6c82c65b9b24c85d86d0bb5fc2ec176bfab661cd92a4ff6240997a5a51c15dc152688d5868b0e2fe356c3aaecf8264d50754a96842a5bd345776257d)
(pk 6 10 0x30e33e58d930c3ac630e3420a33fcd79872dd6369c5b466c355e16841636b5876256f5dc2647842a5bd34415e2ed771891ad5dc9d3557d)))))
(br 89
(br 215
(br 175
(pk 5 6 0xd098e34c35419e6cb421a65bac627234c3fc6156f58c7f)
(br 105
(pk 6 8 0x312a5a4632e2bd6b61c17d48dab04c85b9b2b5acabf891858c5a99e2cabfb4e2d60cf5ada15145ac68499b122ca4cd755f577)
(pk 7 10 0x1e2156668ac8ac96b514d907f8992ec514af1652d6bf8bf873ad6c39aa1b224624678a962663dc1aa638f72ac1fe195354af60c36c31cd55f5875ad890db17d264364c4a460992bc1ce5790230e5a5970638f72ac2bc6db0ec4ad65483fd871ee34e1455dda10bba8a067b42a28ff76408b2046798e6ab2eb180d6d298e2722ee7b9b60f6a8a4c9bf16b0b58fa61b4a6c83122049d31cd55bcb7)))
(br 224
(br 68
(pk 6 7 0x19e073932be9a613a3fc1367b9b61322ac0d24c93a6997a0af93a4284e8d31870db34dd10d36853933430ee885b8c32740c3274513c40a2174992b205d0d317f2dc512656b514d9)
(br 44
(pk 6 7 0x2642657d39c2ac5fcbe9326983a2ca9a14e4cd09b04fa464e8af8a28af93a9cb422de1522de4eb0ec49b226632e2acd317b17d5fc0de3a9a63c81965b98e15f2dcd33642fe57cd3264d5)
(br 26
(pk 6 9 0x5e9b63641237443658961d5f09103dd45364992dc48c04391e738f25a86689197a4885a85b8cb96aa281e436aee6a932698698ca9b23343c4a28cd18c51434ccd36ca9)
(br 185
(pk 5 8 0x264d918c334db2a4264548af8a909d264d92dc43c36c5657701bd9727428a6c932b5afe57cd3)
(br 191
(pk 7 10 0xe60d55ac2446cb121c361d5f26c59436dab34c2aca90f10d90cd36ca911d0f75acb70b2ad66985e1a61561a67897a2726684e8d30f2264d505ec9d1445484e8d5264d914c0d309b1fe5e83c8d3354330ff2dc510cf9a609934cd50d92468789c8d53346d16b6f5cd)
(pk 7 11 0x14b2fae495f15f15eb78c383fd775ec364b7952296698a5abe0912dc698364631b65485e1aa1aa6ac725335dc52d5f15f15eb78a6f580f26aad607f96eb5ade3122de18ed08eeafb9a15207956466ca5aee5a47f0ff14b5dc34c4b5142a45644e57707fb12fa8fe1655bc34c4b514830b7ab217d61c5bc5bd6b5144b73597))))))
(br 242
(pk 7 10 0x16f3657b2be16f57d39018ef5abed5b121a634a6c85bd654e41e22de6cbeac4b0a0af9656c4991654e416369d6502ac635ac0d9275c32c65badec48ca95905a8aab28655870745a961dab57c6ac2de4cb624e5a50d5bea37e2c6b787f8cfa46d5b0ec488e32a56415565018ed4b0ed5abe05bc996c56b6945bc69c1fe5bb561b2b7bea18e5bc58d6561d897ad7f)
(br 203
(pk 6 9 0x52c7f86aafa1891aabeade1895f4b18bb8c3ac65b8879a6b28ba86ab120cf5bc4a96e0cf5dcd356433c33cff1875bd6b06a85a99eb186a9a605aac61fed5b123f8c48d0ad218970d9561d5f)
(pk 7 10 0x16f14b2fa2fa2eee8ade0ff5ad875ec5bd891a11c358c32a342b59aac3abe2961feb58a58745755f45f45acd5b0ec4aee3a22d6c48cd85d57d175565a5187624b75bc5a43545dd39654b780d97a4c7296c4b56afb5207ba3a5656f16b34c15eb78ba9febd870d6301fd9569dab57d73)))))
(br 71
(br 215
(br 175
(pk 7 9 0x186638d58cd2fa6997a18348c655b10be9a6c49763021e269869d950996143429b839da169d8158c0c73cdab0264ff605630b71e25f4d377c7f06386257d16e6182a4792edab06a98e32a0725b976b183543ab5230230a6a96e33e6257d34c95)
(br 119
(pk 7 11 0x1863c8578b72442ac9906ab420fe15ec381a6bb97630652caf2ad8901ab1201a9761b5891a4a90f71775941bc0d4a9654993445dc244d50699122d634b6234216e2c645845912b2a726685bcb1aca0c3adec48bbacabe8b18595634dd230991650cf5bc34c3c59561d895acb5)
(br 105
(pk 7 10 0xa286198eb58b1834e5e8ee5940af3547d65d6b61c2faac86ad7d48c12abe8e70c4afa0579aa63bded0878c78d9f5f4a2861d7d7ec16a6798ecbad6ab89c866d7d6ac156baa66362a58a29b730e52d651c12d617d255a117d6ad890950c0851a9667b4e33e0955ad335f4684ac8254d55ad4565d77)
(pk 7 11 0xc98c18ff183655871755bc18e798d89b61b218e798c39b6b581e6bbade1873cc2de6197664d6b060c6397711d2a4bb20c1b26384aaee61ac65bb2e19e19e1865e9aa24621e296efaee3f85a84885797a2d5772ac1ee6d855c43d6b30cd90c30639865e9aac38d587b87b95632670c70d9561d6b0950c3356bbade5b86d86c8ee1b20bd61cdb28c0c19460db61dab5dcd148c60c61c350d91dd6b2a589))))
(br 203
(pk 7 12 0xd309131c57c699761520c3274ef1a666811667879811c5d30cd526c5483c466cb2b2ab59a65e826ecaaee5f5c917d0cdab2b785f54b14b1b17d56519b1dd2f466ab2bb831cf30f11ab5f4d357c7f06aafa32ab28655d90db1a12fa61aae1a67d42d45bcd912c60ce1b2ac4abe1862fa69832abe9a604dc7d655d330cc706ab520995f5953cd6b61c19b30d6f0b7b42bb8668bb9aaac8684684c761c3557d5ad45)
(br 182
(pk 6 9 0x18902e96e1861767f8da4c85bd5f15f48c1e2c1ad65a816f5d4911126782a4c716f3dcdb0bb952356789a65e8cd)
(pk 7 11 0x19361c312c3abe0d35dc1e43363b8e20f71e46995ec383fc1226ac0ac3b12b586249baee02f54b6258757dab0be9de19b34d774cc224334ef061864d875dcb71870cf64c19ec9b3e1e619ec9aee77ad630e30e79abeb785ac5d5595bc5dc1eedb87b87b95ebb9563560d548d570c752d876240b2aeeb5a1e2ee4cd9f34c1a6bb8be8c1863b56c487983ccc736c68470dab34c9119f05bd39595771dd8757da3))))
(br 196
(br 195
(pk 6 10 0x16f031cd10d928cff09bbbad0aee0b57a4345e55f4146b79955943dc5f415e0f17949f1a668b56ab8c085a86a95e68a96918cb8919972deed83dd7d2de3b837a45b2e386c1b2a16e0af7956f5fd6b)
(br 239
(pk 7 10 0x1ee34c6d0dd16f17d65cb50f30f134cbd1fc60cb795613205d93e919521fe15e14b344ff3cc375231fc2de57c57d976a42faafb0225b5612355caf83cc69b2e60d6b6540bb3fd37027d7b48d5702bcf35656f0b7aae1831a2358918fe0913745bcd12acaf5dca3)
(pk 7 9 0x5dc3547fad60a95ac1b5777745ecbfaca1ee2dd830519a20a3344890c31466eade0578da2de6cab22bec0863891a1e091a6e5796ebb89986a9333dc2963dd835fcb787b82bd3334c5bcb721ebb9562ee156b58c30619b20c3364772bc1feb596f22c27d930f71775bcb7255f5)))
(br 186
(pk 5 8 0x32e654a90d32de558ab8abb0e302bb983195595d10cbb5216e1ba0798c26896e5e8fe1ba0d31b4bd2ad59)
(br 156
(pk 6 7 0x36537684c186385d9b234e69858d831232c634269aeeefabe14534c34cbd07f8359452dcef3342be4f84dca296a26e17768545264b736565)
(br 216
(pk 6 9 0x16b306745951450698b72546f4716548102fe5b9a2a2848dd16045dc2ac891ed7d5952643341e4d51450a29a6408791b23880aa6a87f9b26187f8208350f72141a6d58aa688bb965364b7265a1)
(pk 7 10 0x3fc4a859434cab3bc16e51b421e63fc34cab1f165d953445ec8e85d8b757cb2830da12545ac37e5943dd6b5eda1514d90a28f205da8a28932145704b4b5a16b5f5a91871c12be5157d039d87705a7067c9928a7b81e49d09b265870e0b5ab4ad6d08b28d08579a64c8b286a416e7bb4257af61c160c5ed371cf0993dd6f3bcab0cbafa1831dc33eb48e2d08d485f4d317f6a55f654957b4d5))))))))
(br 165
(br 172
(br 177
(br 196
(pk 7 9 0x3fd1f34665c1236ed9f0bfbaad1af22ca1236ed9f0cb97f54c7555f68c18362dd969dcd18304599e23e23e69aa6dd86d87f9d51a7734d96dc0d55fccf3c604cbb24e8d3869c6f285cd315c367406597abcbc62f2ea87f85e86a8e706f2757978cc106284db86bf8d397765c33ee58e58c570d79675a9)
(pk 6 9 0xce953076d9d5fda71a70d3b1a34ed49821db1a91bc28c1e25194267b4ece98a1dd5dc2fe675af60cef1af1710d79aa35eecafed38c6869ce70d39aa1a772d776357f6a55f))
(br 105
(br 231
(br 197
(pk 7 10 0x4daee0c11e44999e0bb9e6e99790cf1775e433d9764c76432e336f2b92c48cb86d8cf15e6cb3adf8bb97b0ab4cc182af8d3aa68f86d8598af67434ea9a3ecbb523a8cb84785a4a3060946b299ecd83044b0c161469c674675655a55347c8b08b0578c62ee5591e34a08b33cc108f1b605917454c8933d9d65ccd)
(pk 6 9 0x47c48d9d6fc1855cd1f1d32be0e765ccf5dda71a71a506db2eceaee19d65d7f0bdb3633a0ecb26d299d595775e545047def65c5e47bd975fc65c69ccf5dd53))
(br 258
(br 206
(pk 7 10 0x33e2a6df85a462dd3055835a46c595e0af74cc099edf8e0867b4ecfaee01748b39d8b1971970d3b02458abad2c5aa68f82ee392a9b7ecb869ca9b2ee086782ccdb2f22ee2eea9b2e3a9b22f234ecb9e60d3b6edf8c4af204e8d236e44b12c685dd7317754d976a57f)
(pk 7 10 0x37e1775159f0c5b3ef6866b4a37e7b4346dfb1a1ce11f6355317b1bf47d8b17b17b47c396e6af26ab52bf88f86c8b9116635ed0bfb1a33e2ee2be47d7f635a935432eb685dd971d962da5067af65dc7442bec591f6a57f18b23eb6b1a60b4e2da2ee1a9314e091f5fda71b70cb8bcb923a8305790c1635a95fd531791976fc67c34ea9a3e4585e5e30b2b821bf78da91d467c54d1f22cc162d89))
(br 240
(br 196
(pk 6 9 0xf69560e24e97a4482f57d0a9a3e459322be23ea98bf8af936ed85f579266bb83bc67b6e5941bc17a478ab2245f429cf3264331531af55c8b62cc1)
(pk 7 12 0x13a1c9634bd04593a07049d2ad8b315d90d298b3bc25c4cd7715f5f4021de36a58d57c8fb0ad3864cbeb0a0c72f419ec5a3a2f251457d8b39da555c47c5e4f30ab19754c21ce69ce1561b718d530a994e36e5c89d39c6f6a57f304074d9b6ed975f423e099765af5fc71c5ec5edd962c19ae6b0ad3b1a30a17d177515575e5a50bd97d0bdb1ac2b4e1820f2bd854d1f65d7f6a4d5))
(pk 7 10 0x2ee9985b4ceaee312bfb1a1bf19d65d7f0e72be35e65c19ac6abe4bb8e2fe0999825c8febbb4e18133abb8ab8ce8ce83eb4ab2aeebc8bc8d3b1a34e336d48e4b3acb8cb8cbb3a19b305797057f514302cb9770abb2e8f8605bf19d19b704c4af205f6258d04db8e34ebbb2ebfaa617f624724db8b2b5e5fd9b0d298547c4bb4e33a3a6bc857b2e32ecd9335dc0f3304cd57d8b))))
(br 96
(br 231
(pk 7 10 0x23e1ce1a267aa633a5e439d1f3fc1fe3fabe14611624cd519623e12a378349160a11bc65c8b354cf26c2ec1262464599e6a8c9899824c5d2cda906f1164e812c4595650864cff264e73141767f86589b9e67389b85947f5dc3063c8c19e67395618904dca13cd570508a73359d1a4cf17f022d8b1fe538284752bcf302e9831e4ab354ef)
(br 240
(pk 7 9 0x15e4d8538bf8b4b1215663837848d5722ccf26c156638595a508b48ccf314d50f3023ebf95632d535b469c30ad3b0634e47d330af34e45860dc734e1165958b2ccc539c156265770559aa246315a95fc1331fe659ce2f214e5c839ca75fcd578c64d65057b2e032db73cc9939c26c3cca70f31bccf55cef)
(pk 7 10 0x19ea981e62ed9d5dcff0ff57c7f0ce85cb4a2fec49aa32c0d52bc6f1532464599e4d85d824c48c8b33cd50bfb522cc1bc4593a03f94e2f6459565081dc9d0a170c69c8b264e73143fc32c62cf339c13755c8b33c15e316cb9e66a8cd850b5e0af5dda90b495ed28658bb0a70870d5264af3ce0709c2ae67829c1e6ab916678d208b33c4dcc539c0cf22d97355e902645598a7386dc36e3a95e798bf9892acd5114ef)))
(br 87
(pk 7 11 0x249aae4b0a2ee28a6ab4a132048d8d6fd7b3557f0bd04599e1566e84a8678e72acd52840ab26c389ba4482f45d8ef354996242465e8246ceaee7f86c8668448992f59d1230b3246bfaf611213a4dcdd0951421962ec993541767f81b46f12a679b2c49361b239c142788d962407d124b8b5207932d9d0ff3641e4694d49691f4459766a98a1a203caee2fe7f8e73449917f0ceb064cc790f365cd53bdcf)
(pk 6 10 0x36418a4c8cd7641fc6d8c51b218a2ecd56146fc5a405d8f26295672585355a90659b61767386681566a9e2334c53bd9d0c50ef0b30b332c693543fc0a25099d36c3cc31457c9709b1fcdb2ccd905e8d526c264c52ed89)))))
(br 145
(br 196
(br 106
(pk 7 11 0x2ec2ce62c936746f4047b3e69926ce850822c1166991e1165d93a60af2348598c50ce9792bc0a2628c19365993a13a166275d902bc9533c33a56d7f0af057b164a99e37b9e0678de598bb833ac18debf95eb18c60cf0579266992a5d9b217619f7357d0d32c6fa8b1858cbbb3aec8628af0539a65991e1665d93a2a66346acbb9dd6c45dcc5b4a1662fe5db0a2fe05db3ebcac62fec5b9a36862d7f1ab0bb56d8547499)
(br 85
(pk 7 11 0xd2b48dd0b518a678d38b4b7e316578608cf9161125a99e6986e83bc5d9a2474af0dd1790ff1de2c8c53440ea27469674c119f053b16152d4af256cd35fc1760fa0f160cef2bcd11b630233e1325f5bf59c2bc264182dfafab381b4991f57919f1815fd5b34d770ef077965344c10cf9a20bcb7ee08cfafebe95334d87)
(pk 7 11 0xc134c18211e549a6be80a91fccb364ff0479a605a91e69afa08e95e658369760af1a218a1a254ac61522bd8132c57c58ca304b98213659caf5fcbb364ff26433a628274bb5f42fe3f8c58538d7966d59a6a99b60892d41a48e9820afb161795fd633041821125a9a655c8f54c17f3bcc109b0932d4176af92a6c9fe07f10e10e3896a05d85d92a2d56315cd90bb0b3344693c4cf)))
(br 188
(br 184
(pk 5 7 0x35a356d88698d29b2ce857c6906319e08f5dc57d532a4d30cf364c1)
(pk 7 11 0xa98788d5060abe5b4704d954d7f0d5153674182b681a660adabb8274d51530d598d5fde33055f80469062c3cb4a6a85b5ab6c45b59d20457c30440aee2bea986957762d650bfaee02647f5dd7f30467c30411e5e9aa23b4a1aa09d19e608d21bf62c6fce0aee0af34c1e6698fe345b11df068aeee0afe4c9de15734c1ad734d361c3c26a8705772c61a6c5bc633eab9820d519f0d35dc99305b157d7d))
(br 180
(pk 6 9 0x16d1772ca668af9aa33a2ee5fdad18d17f0c5b5669b82be98216567459433cb51822ca6a8f235a2fe316316be9a6e08d5165674697a45fcad854cd30921b6316698156609de2491219e5ecf167571)
(pk 7 11 0x1852fa06795b34cc10db16d6adb15c42a6ce869ba21e254c3cc69af618770412ac684a965614c5bb2af9320d8b02bf86355f62c1febdb3ab89b20a9ba25f45f4745776c4690362539aabb861c61d7f17f23a37bd20cf1aa60ba2af9b22e26740d534c1a66d9dec58675d15b5770e7b16af80d529d8762c2ec6d829cd33557719d19d19b314ff316b886958b0284b9305c15f57f6ac1fece85ed675f459c5fda70ff6757756da9))))
(br 190
(br 196
(br 175
(pk 6 9 0x5d86e98e5a462c174abaee30262dab34c62cbcac634a0cb5e5e31a55940658d2d4af21856c56558c62c2cc18e7fb16e08b182eb5216a3cd775e5ab304182e68264b55dd87)
(pk 7 9 0x3041824c9aa0bfb822c8356c2b3e1e6bf9326981cebf9a61e616623c3fccb39cc10de8126f28ea60afe6895218e35447c6a84c97a69862c890316799de699325a86987f834855912698799573bd8b0ff58cc159431c33c264d53c419e6a9820bd06f5c962d9747c62c182bcb52bf9a618e1b60c762d9747c1ab5dd8b3fc68c6f4c6b5265d7f2a553))
(br 188
(pk 7 9 0x1631327786a57f0cf65d531632ee78c67d5757c0cf0ab265773bc5fc5fd9754c39c18e3c83496332de318b0f36955757e0106f5531743bebb84091f64da504cb4a55cef07860934c58d7f57cd50bb93269402acc17743e932bb9de3ba614594b88259326085dccf8bb8de5c467c993047757db1)
(pk 7 11 0x5c46f45dc34d8b17f6f4166bf8116cd8afb5634b16f4b822be6aad219739c33cd319757c1123d2d5abe1de0ef1ce34952e081bce7065d5339c266e095669966069862c933cdab57d675fc59c694af82ab4e5c9aa0d5966698d595231a6ad5f6c5a9)))
(br 127
(br 175
(br 196
(pk 6 10 0x58cc28b1af21c11b447c890f195230e8fafe1870d53049d029cc12746909d0fa16304999660bc636952bc81bcc1079982bb9870c106f2742ec1b4db0bb2240ded799654892d5b5218774d67)
(pk 7 10 0xb68615d96043542c6498549e660b521ad5a41ad305e908f982e8b52352352b186096714e79b5660c17b61cd504d91f6a4c11a9049b5660ae2bcafe1635b447462d717643ccb1862cf3024cc13cdd11d55c5ab6a42ca1dcc11020c577c990f318b58d715e5b1))
(br 178
(pk 6 7 0x51862dbf2a6302c3b1230e5cc518b48c5af2d281f4d9624c51630d29826742ad8961c0f362d9d06c4b95c5795dcef)
(br 169
(pk 6 8 0x1460a33059d1ad0c5b9223ed484d8ceae2bc982bf85186d8638cb0db099364a364cc504499e1ce352bf99607d0d9274c736c9b0d10d49835fccb0c52fe7384e8cb06f31cdb2a589)
(pk 7 10 0x2fe2da2dad5b160d964c316d5afe06d9461a564c5b58924dab61cc50b1b12079982c48c3adad3879af60f362458cc556c26428cd3ada0689527980ce51b16c9b12d5aee18b5b45b4c58c5afe2dac3b1218b5b4614615af316c49521321d9364b6ae218b5fcb685b58764d8931583))))
(br 175
(pk 7 10 0x2a58906b5797643821b2bcbaac4aa60c4b52d582a46cb12bc8312a98fe1261892f4cf31c6f0a90a90bd152a9b120d3b526c8668bc8ea5c9aa69ae20e762c5e45e462c35a5caf2b898ea981ad5e553364990d698b5e423ed3b526a8bf8cb8cb9775e55362587)
(br 169
(pk 7 10 0x15235a2c6f48fe5b59d03ca3e18a2748f19e1325dc6756d1812ee2eec493a05e5976b465d895fd631fcd90bc9022a447cb1ada0508285972a46f58c14ecb86f4c51bc1bd11d8b47c9d624c70e8aee17a29d890d514e62437ed3b022da37edeaf219d2f2d68de9772c6c4b2ebf837eceafe2da0756241f59365c19d6fcedb02bf9363b25e4172bc9aa2e232ed4b3a18e0bd1f5e30a91a9674756258b47cd3)
(pk 7 11 0x5c5a731265c5c4c482e5a72a583171069ae218a1f58931c0fed39832e21aa050b4e6293ac485c4285892a45dc5c46f4b1b12c198a638bb8c08adae2d39a637afe2ee1b217631d8958c624625a734ccf058cc73141692f2ceaee698624c719334d1f06a9722ee5d80b965d9b19d0995e57762cd33bd65)))))))
(br 162
(br 172
(br 119
(br 96
(pk 7 9 0xbcade1ce2c69b8bc8bc9e6b7b4e0756940b24e86d7041af34ac5b422f6be8e210e1a51ad9d09d5e4f35dc64c64d8d19d0ee9726758d73467c6a462da158daf0142cbb82ceae61a60ea18b764e08da10e0c32bc75335f36956b)
(pk 7 10 0x448bb8cbae634dc10af2c62499a13706db4626ec6b4e0d36757722433abb94208f142d3862da15dcb94e42bc6847d0bf8fad482acc716b2bc33da962c0f2d0b3a2d66845fda917907d5fc3423e95ee093a2f21ee186b1838aee1860b73dc635add928417f1e4d30539a6284cd2e4d5))
(br 105
(br 210
(pk 6 10 0x17207d62df30594cbb820997047d7cd770b294e2ee0b935460af2f08bc83dc67aeec5b9eab85c8369821862d66a9396a40da4c80da4c9aa5783682d6369322e4d5272b2b8231a0b365dc10c10d5254cf67567)
(br 224
(pk 7 11 0x1821a237e1860f35947d3646fccb8daf6b022f62d6c5b4233a302b28c997b0cfad6c5b423aa26459cc15e59b0c10d1069c6d47ded6041322257706893267dbf19b0c999f2cc67d1f175972caceae62f655c54cab97b7857d)
(pk 7 10 0x5fdcd1bf0abb9abcb4216b5fc336f188fae6b3b5206a8da4c84c8b1aa65adcd0b586055766dcd68433c5ed1f0e72f247d7f1a14e407d69d791a75f430447cb91542feb59531c4d56a4684335d90d4b9a3ca0fa605cd6bc376218bc9816bdf90e41822e86ab9237e386e5b9a1a9342e682bd577259b0b1aa6095304cf6bc5567597)))
(br 91
(pk 7 12 0x5cc17766d9d5bc1aa21428cdd5bcc105ad9b5ccf71730b5986b78518b59775ccf70e1b4e17f6757358c0ff5cc18645830cc173d6f1ee1775cd63364304735a11731795fc182b785bcc15fd7d6a42fe6085cda9342e68608aa16f3047bb82ce9aa2e80c169d6f1773dd731cf64c17330c3542ece778c684c6acad38c68e4b3abbac6d7b2e0c306bcb99feb7859cc3784bb3042e6b38b985e5a966d7f079aceb595e2e67b87f9af1656846bd8d58d7b)
(pk 3 5 0x35ebb99b55c6bd6b))))
(br 181
(br 212
(pk 7 9 0x6859d030c7d3fc3422853733d7b058dad67461cb78d082e9823b98610232eb88c38b384eb3abdb426a96e2f617b2bd9b0e0b7e1aa57b0e13a1aa3e9715fcd318d0334d55f4810cdb2eb8859857859c9534c11e4a986608428578ea09b069b1637bc62e9aad09722de0739de37acbc026082a661dcd1636c41ba7385c98660b2eb885ecdd0d318619b5ec186dfb0eceb820cd304b9684a9)
(pk 7 14 0x3b26982e839d636c4174d55c434c3bdd90ef35470419ad29970c317734c15e69aaee0b165b48f0d32da59b4233a33a17b3b2e0aca4c8355a5062dad765972dab88c587f85b96733d9d0c300776fcaf61cd319f5ed6715735ec5b8206fcc323c1a6f182bdc16756766d6d16d0c58fae08bd98b18b704d516d17b0ff0310a257b36e084a99eceb9204d32ec5867b3a1fe18765c8f0d786334d8b705d9684d9))
(br 169
(pk 7 11 0x31c6086a4c15f409b55d1f0b8b525e57f0c3af239e8fbae1774e4193265811575cd1f1792721bf61c990b909d4e40ea6c8b9265ad099066b1a9cba2bfb821876a47bcbb9bd1571a95fcc15e4156355a915709d3d235300afe0c10792e4690e68fa4c9aabcb82be9a6322030c99174d4ba2ce86a4d6ade3362f2c982e9ad674c73fd6d)
(br 188
(br 119
(pk 5 6 0x3041821a666b421a15dc6855723cb90668e0afabb858cdb5c4a1)
(pk 7 11 0x7f8c983ba66aeeb187b86f5af58c3dc6f4674deb4eb18922e82e4750f71a23262d5671f5a50ff02d49f3fd671bd58d7b2dc1029c81b64083d2d28ead0a723421c11e5bd0e08619c16847973434a34aec8ea669aa5c8798691a5079b822e9a11e4c11632b647c1860deb1b4e7383deabb820af1e42dc2ac7934416e579b23e82fabfb4a269e61b643c6843bad7b623be1ab6bdcb6946adc113c2dc47cdb2ed77264d3))
(pk 7 11 0x3a8b88fa2fe2aee085d04ab3a1e8d08d085caaee0b36698c08b39fe302cdaf6044b3a5b87f87baee3426757b0db1a1322679a62ebb204cb1ab98695af5fc34c66b3a35e2c65bcbdb1602ecb75ec7d01caf64a8c104882dc6d9a64487266b3ad083340cd5ed373fc3dc5dcc119ad09de0bb8deb385c8c399a6d9a60d30d339d6716f19766c4dccbaf6f186d85bc1fe61af66c8db4dda30c3b3a16a1f4991670b566de95ccb770539)))))
(br 156
(br 172
(br 206
(br 119
(pk 7 10 0xab16f0792ac31ca133c0a131ccf2540ab1bf2d261b166993a0c139c31c78865cf139ca10fa0cb9421822ee5da6e7385b8304e722c99274c50b7be62e62c6c584cc4cd8555c0cf66d8b5bc274b1aee4785bda7030d636a5772edcf03e98609f1865fc593043fc58c4917f0bbc0ae093a44858ccf09d3cca165ccd)
(br 105
(pk 6 10 0x21e19725466c8f5dd671af58c17717a17a4aace67866c2f4e765d7f3c42d261815e1ee55ace19a1162bd9b55dcf33c15665c2accf59d0f055acabfb163360a755d6916543c1736ddc11c363466d975fd53)
(br 98
(pk 6 9 0x1420c10c33645d2740d93dc990e713a60ba23c42644087d69406f22c2e8cd2042a61fdd928430403e94663aee5b81bc5d0fa0f4c336403049f274bb4dc0c4942ab963734f139d97)
(pk 7 11 0x11eab85dd531af4cc33c6e89b83c49f1f4d90bb1421866c86d97a4e8274dd3055773c26617691aae7b8e186795317f70d3758c3dc0af43d774dc3dc0c33648f0d90bb73d835bc5bc1b23756f70c69c5bdc34dd636240b1861ade5098e1ce0baaee87830d9b5bcb19429b9ba1af58c2eeb19fe2ee0c35dd0f17758d371732ee07d2645dc5dcc32859b5bcd965cb7))))
(br 194
(br 155
(pk 7 9 0x4585d8d21422ee58dc93641864e85fc7b5c1284dd3042ee879632dc2eeb19570b18bb33c36c9d2842ae58ccf30411e4e8618bbac609f22c7f0cf18660942669de19e2466c8e70e70f73bcbb9560e7684265c90174bb39c9d304c5)
(pk 7 10 0xbb304b1ace0d333c17f34d672ac18e58d673fdc305d8c139c698246bb9a60ee1ba7b8b298d0d2aef059a65587b8d30bfb821fed79732743dc594c508b1c15fcd32e4c159da709f19e3bc2e433d7706c93a21e23cb930cd3019ebb9a6b39560172e79b2578d35dc65cb9899aeeabb920f30d93fc3fc3365a4d33bcc30ef27c9d0284cf3bc30c2545947933cd305099a0cf254d30c4b93058b))
(br 212
(br 185
(pk 7 8 0x9b869aee15f1952ecc32a6b782a669b2a16f0d354c704e7655c90314f6b36ba982cb8b797706c9861866992a0cb93e7b87397758dc91970dd09530d8b0791770d31e4a37440e2cb85193e2ea4493a0d3095174b30e7314b9305a1)
(br 234
(pk 7 12 0x57c57c2842f49506992a2bcb90d2976e8b9e326d08628d34cd770c1061982af8c4833cc766c31251aee186186bb97677ade19b15f6858b0c997a1a6afb1a09517a314cf0bd0f6830c5d33cd9254c1625670d315f18a2bec594e02dcd9305895bd7f)
(br 241
(br 203
(pk 7 10 0x33e3dcb19360b1942669de0a9afeca85fcd35a5c909b9535fc3cc738ef1672bc54cf7057d892dd6377c7f09b97604e96e5098e2a62a6598afac66c85b95309d30c2a6c5b926992a1b21423ca7face2c612a2cc5fca131ded17b1420e21748917f2d23486186991217f08b134b314234bca4e8af8af9dd1a45dda10c517f34d692e4c1)
(pk 6 8 0x1e56244dcb3b421df18204a986bd9a6af87b83fcc5af6afafe3ae266d78d39ed39ce185ed5f13302e4c32ed7b70e0559d8d))
(pk 5 5 0xb71772ec2ee4a9861772bdc11531535bc5bc54c7d6bd7f))))
(br 224
(br 208
(pk 7 10 0x5dcf71772f6132364c505c90f55cd362c3145ddc90d3059aee5bdcf59c4dc699755cc7f03c899baabb81e45c9deb78314314ef4dc3bd6f5cc2bc628f718b34d672ac55c62830d6f13709939cb498ab985ed651655bc17b2bcb73fd6705e8b969434c34c930619a63cbaa16f7b42f45cb4a1b22de1a6559862ee3649f755cf0d915f09b05d314d908b19a7793e3aa2bc1362e8cd734c316f17317a3357b5960562cc1)
(br 196
(br 96
(pk 7 13 0xc366d6f09995ebb85946d0c70b291e369422de0229164487b553284047942289864e93613a629b204eb2e4d9ba1cd65cb29a6c58cf95f19f64c65d9b16f18a578b797b0bdbdacdacab38e68284b706d264264bbb2e6c82a6abb2e16e3756f70d7f)
(pk 7 9 0xa9b5e2dee4b2ef281861565dbda3685d81fc5116431c5d8d24e94213262859d830e75942a6d784d97616713765c65c9d2ece777c3747b84dce71a632843d9716f16f2dcdb15334c9d724bd017765c9d26c176b3873d53326cb8feef80fa2898e3dc4c87f84c9a6328478cd8cdaae6bc6bd7765c9d724d9))
(pk 7 10 0x5d46e86782ad752ec6997a0bdb361fe7391660860d731a70bd069ace60b16b2ba2034ce70d365c7f184b904c9b21762dc1b634c892f42d04f9123646999a1421ce3dc850a12f411423cd3334b9026cd916f2ac3861decdadee4b162f632ea996f16f17b0d354c9b0db4dde31530e719b54d9755d7f16f0892ac1b6b79a70bb13773d9f7257327595)))
(br 196
(pk 7 10 0x3420e7274c116f6bc19726cdd04d9b232e33e6bc0da47b36b79426783142463aacd94267adee48ab86e8cf5bc30c26cdd08f16f02ac6d3bc8b0b4cf284c162c16f58da732e0d369c2c6508274a1304c570c66cb2b160c11a61f4d90990c15bdc36bd7f)
(pk 7 11 0x1733057565c32eb98879575958b16f0f318a5c83bc87b4a0d357c43da518a5c825466867b2e7795f5bc59434c594cf43c37ee49653357b62da1030c79744176d3bc606683a234836986679827781e5a1123594c562d6f069b4e1d168c3dda731457cbdb5e2f657d8b5fd8d))))))
(br 169
(br 127
(pk 6 8 0x639911326c81774dcc34cc36c19722cc318e6c952c48bc8d48d4b16c38645af0275791fdad197189755a958d5f)
(br 145
(pk 7 10 0x5dc0b51e48b1eeb28bbaf233c6b4bb979061dad71c61c2ac33cbd43d8b5957f0d919e30e63431a356c3b8230e32ad5b52c58d5b2218b21e356c3b5abc9a6af82a5cf17918b13a609a616f64433d7f0d309b17f34ccf58dc306786c8cf43c9b187060af2e685985e47530456cb55fcd36b589)
(pk 7 10 0x6758b2ee1870b933d8b1cebf8d596f0cb58c18b73cc535a7b8285ad05e9520bb96373c6f3148f31c08f3149106bdcf1bc73afe69b121a61a6bb85089958c1a9764c508f644142b2af20e63b26a49314ec5823d7918b66cd361d5f)))
(br 171
(pk 7 10 0x62c334334c70ef5bd77079a6e5dc2decd83bc8f61d8b36c19a79833d8b34c30ee08b9aee12a30e19730cd343d8b1bc5cc2ca53b0e6dabe1a164427c6d8b79160c32fe9b83dc9b3c4bb6245cc1a6e18c4976d58578af87baca6da6e0d906199d614c5624186c8abeb7b2a1862b615b2f47d15b744d307b91e0c530c57cdb2ed6f5dd23)
(br 178
(pk 6 7 0x3bd87025d7961cff0919de3d6ce869ccf06c96e7fb129b86287f81b29baf6e8b3a1633bc1325c861dad7746843fd87695a75e577)
(pk 7 12 0x3a22c6bd812a6ad7b3642ac19e878609ded682f67f9b22ce6e89b93618636cc52ed9f0ff2de1febf85a89a0bf96e1b23e89b9ba0ff5fc6367434e3b85a936bcb5a19e3fc6989b936022ca133d37374bb58d890d2af21a559c1563fd7f1875ec37e5db4aceba218a18a5e5a51a905daf6ce92a0f75e46757b0cd3bc7b684356bc89bb3a1fe3746d83fc4f8fa0d33645f694bb62577)))))
(br 155
(br 172
(br 98
(br 206
(br 203
(pk 6 9 0x3dc990a9bca2c627c70cdb0e1c0a6abb24e85d8c11ee0e7264264408ba2a63642ece727428c7d22c0c35959b0cf34eb196ee68b28618ba2a61020db18650bb2d3ac6304cd)
(pk 7 10 0x39cb2ae65dc7641764e932ca815762cb1bb25bc5d33c1163341449d28424c99173173051b26d086dadf048f2e08408c10811325e8705751f5a50a11322ca2c6739160c71862e8274b18a23e9b21ce1ce22c590513643e87b96f1632dc3dc8b265cd02fe5d8d51649d63589))
(br 194
(pk 6 10 0xbb839c9d58d8906384f9ce9985d8db0db057a464ccd55acf72ac3dc998b19c10995fc39c1331dca11322e86a8e71e4b92ec33c3fcd928cc1)
(pk 7 10 0x1321fe54ca32fe1ce2de1b2bfb12e48b996f0368cd62da5099624ab07b902102baae206f6341148b0bf8ea9aac6828d6311616e6c83549b1258927439c5d89185d9ce4586345fd8958cb7264c10c995328c2a6c4afe1ee04c8513649d625c90c9ad6342b78ca86a9ee5d5731930369aa34ebab16d284c8508f71b5892ac5941321723ab161a5834e6c12d080a2738d91b42ee998e69aa18e6c93a039d5722dcd26589305c1)))
(br 119
(br 206
(pk 7 11 0x1560b2518619420c322c1ce2de58d891ac3d254cf0679823b225c5942cabb8b2ad6ec98e1ee5bc2c67b8c304f22ccf304a10791321862bca11f4264348cb834b8206398650bb2308bb8305b75ac655630b59636258d060a46b78ee4e9aa0c32241b61971a4c328416e08b174c365c892741865099558c08365dc10c31d102d2748b22413e33c8b17715e2d67984e87fdc11748b30ca1304cd)
(br 197
(pk 7 11 0x1726a85c8639aa5584e831af68da68830d0f6242e42acc70b59567b8918ab2bcd5724172071285d93557108b34219ad281764f91613ae69657041866a85d99a5084e85d99a4781a421c5d30c2645dc890618618da4491e6894615612a5182acf71570d2518de0490d623c254792ec38eb7835aae5198616b0a369d63091b7e0d2b82b2b36b784d83198609f1759b55c8b33cc1)
(br 80
(pk 7 10 0x998182669860c37645dcaf08c186668655d935422c33c6198e186bbb8e2f82e4c10c1625af65c5d4668668b18c31a7254b299e608b28b18e4ad699866dc965cd56145d46687b8ab3544cc266baafa2e634eb58b9acac28d386695e06188b66d5717717766d6f59597305c1)
(pk 7 11 0xf20c135499091ad659434eb5a665c8b7857aee0bb2645dc624f71a5c9133061ad659430c64ca378c433059704a8799630f770499344106579aa2de1db5bc31261aaecd8305755ac6856305cae204d30c5dca3305a905d85c99e3f8b78b5aae64cc17048f015e3c92a264d507b8cd354ba97234e19e7b8ab963594c1615af))))
(br 175
(pk 7 10 0x18b0e67980a16a4c170c5d47330c32e23cc32465d8c48c5b421425c57518b18b70433c186d782ecc333da504d94212e61827cc32edc165c6bcc5b4260aae18b2de34e1a23359565cc300e63962394217123cb730dd331c624654c30c2b2e17d0c12ddcd1e36a4396bc65d8b2ed63)
(br 91
(br 203
(pk 7 10 0x5ac2bc3cd655bc6a56306189d43c2bc275775bc30c408d51b21125eaea32a5dc049b92bf9bad3ac6ce85d59306bd7564d6b04e9e61e374c674305c1594c35bc1742ed9505784b9b6418c68668d565425c6397261b5eb191e13e04a9864e86195e8783546798214630c2ecdb22415e17a60b82b2ade18632ad78ce861861ba6d4aee1866bc43c30c305d970c43daf675a758ca1)
(pk 6 8 0x13e1655ac5d57343c64c5d5c106a98264d9d5bc2d687806cb42e1b4ee9ac635e0c366c30dcf1bb58d9d5bd89))
(br 206
(pk 6 10 0xb598608b254cf0d54cc21ea9899aee48c24602e92a284d530557595cf0cf2663369186c8284cf36e919335acf706dd6b6a433c33d2370d63)
(br 197
(pk 6 9 0x2f4f713a04d2640e2c292a6c8b18f717d2c64ab2e1ee17630cd94cc2840da4f8cf9862ca254cf10c11e508679162745dc5ddcf255af057b2e6e84cc27cc754c2c6458458de15e1b770565284cf354c1)
(pk 7 9 0xd906d1b23049901764c9b20db224bd7242244e8a99aa60b2e0da37e6a8182abb3668d6509d0e497a3686e8d91fc2fe36830cc73745fcd50f705d3deab99e60b2e5083de47b365dc33c685755ac266cd9771935ac26655cc154d970bb05da467b8608de1233dc7d5fdaf)))))))
(br 169
(br 196
(pk 7 12 0x2d428cc10c318236c990ab9821b66382e27259762c65c72d776742c63fca31164a822c87b1633ab1aca619b24d8738db0ff316316b2865cdb5fc1875dc1feb1aca6182fe2e9426db3a6c98a1fe43c0ff65cad9e23e87f822cff254d918b0ab18b24cdd0ab0f72b687ad66381af08b62c673fd3339c5fc65c32eb1abe1772c6cbafe638f736ca9)
(pk 6 10 0x1711630db3fc58cecae26c8b88b89820ecb3ab89b20db65417f36cc75c45f500873ae260836c1ba6d98e334811631eeb8b3ad49521b655d5f))
(br 196
(pk 7 12 0x1866c8c5abe1e61861ab2a4f34745ec79abebe81b262aca09f28c2745498e57cc305498e799b632e1e6112619de00db284bb68c7730dc70798d79bf30ce08cf6758108793330c21edeb3a1360578925d84d916448459e667b161e61c15d56f32e0af39d336556b09f0c533c336c28ceb0217517b73d6f654c3056cd90cf315850cf0a915eb7826cbb5959506fcd96758171c03e9366e8d52ec04f9366c84d9ba3b9861863dc13e6e8c52ecdb67d23)
(pk 7 10 0x799230c5246b8836c39cc12a42fa705a10355bd0b543cc323c654474992e2509de1810c343da108b302b898ab58798629b61b119d6057b48c19b6052318ab28594cf0db0af3165ecc32a436c6f4c598130cc55ac1916c5ab19f316608678d5b425c42464f8c599e16b284c3305d957cd9))))
(br 182
(pk 6 10 0xc71cecb8c48c71ce182b79fe3120699126a59709b5dd9d0dd5bc624186bb9ce7fad20ff5bc0d931cff5fd9b)
(br 196
(br 105
(pk 5 8 0x5e432e45ad20a92f41322a4bd55c6f4d55f46446bda903dcd5059b821ee6f57921d7706b46f7258b5f57f)
(pk 7 10 0x17f08b30c0ff19cc33043fc5ac690ff0b5b5e8fab26386197f0952fe7f831d7f66c30c2ea4fab211608330cc73fdaf36430cbf86197f3fc36430cc99fe18639c3c460b521b25d47b565af0ff0459827383fcd51ed693143dc23eba9e624c106618639e67f835e3798613e0d78ce418c88de2de459867f9b20c547c30cff11f0c33fcc139ca9))
(pk 7 12 0x2ea37eb48abafac58c881aa5986aa3ed48de83cc995dd795f57f1af2d206a4b1b5eceaf25a40639b25a59d275953fc66c5a4c103059d6bd795646447b8638e73fc17f5e45e58b35260afa548bc83dd9d5a41aa61afa1775f57f34d97))))))))))
(br 127
(br 120
(br 119
(br 115
(pk 6 10 0x1831f4af5cd4b0578578e6a598a09d4cca68c986f43d8ab1cc99892a59762ee29abd9330234af0eaa698a61845860d4b06758c5c55f2eccb)
(br 101
(pk 7 12 0xbb2a416a2a45d91a6884f99a18e19d274af354132c0852d5928ee682c629252dcf23559674066c1261d9d52ca4ada2c8b894528e39a2b2a28c38acb06a5ae608d14b2a4d114d17d1a4cd5245141a2c48adafe1aaafa96296b9815268b1231237a4eab2a4af216328a2b2a5b520bb565930af3540bb52c9f33418358d490d115b60d4b06255b67c60d6353431d6b61c1595ad450275af565495bd9d1f42e42bd470a3079354534cd52cc5)
(br 164
(pk 7 13 0x2f24597600ea47ac6218674915bc2464898e578648a90578c1b3aa593e5d80d263b0e0c331d750c48c48924882d2248d25495e558fa68863833aa58fa5e4af0c70144755dc4684799d0fa4e95e619aa17e15e4f82bc19d53577274c9133060d4b6755927cbb0a30ceab20fa05567489324af0c28b1ac21875f4d88fad78a68c70d7ac60a327411caf1f5776746930ccd)
(pk 7 10 0xa6ac60c516a2686ad3314d58c6d3445142c631d5953414e639aab983d8c314b18753453545045a9a2ee2d255a96ce8fa26e035b7e60c7d52c04588d6755951458c2d23eae6a69866a85347b06c54b5cc9f0c50b96042e42e58152ca319d16f4e433aaca8a2e62fc4e460465d9d5a587534c3334af))))
(br 98
(br 165
(br 93
(pk 6 11 0xd50d548da957c0bab38312deace6a93a19d06c926c48920d699d3657f0c193e669675343646fc1b2c4b56345a909f334060c7d12473675770d51a11f56748caf0d586359d5645659317f246b3b12356172b88cd57d63)
(pk 7 11 0x1b213e51827caf2ac47c5c41223799362563091956079234a32bccf02e93a14d5cc1d5832bce704995219a6a42d5810cd73c2e6b39ce4e8a983e93e3265cc312d4aa673b0e079354c703c93627c26ccf28c31251c6755923427c1e4d51f451c0fac4a46b38cd2bccb))
(br 166
(pk 7 10 0x26d7b0519b2ec8d084085189b2c23eae2578344578519b263b0e0b93643546cb0e15325c30e65cc328d6305c9b20a3365870ab04d9b2604a3af657b7e3a8e18ceb2e18361cb98584cb122ceaf63561771f59d15b58cbb0599aa1a24f86249358cc759c2bc0c358d9d5640fa6381f4c732c5d830e57857ac6d09590af274c3364cd)
(pk 6 10 0x19b65c3349d19d58c19a6185e8334c3364a303659d25c739894cc3346246057103345dc8f6f428c334b337a2eb2eceac6aca6e1ce28c1666aae20bf28c35434ab8946d5ade1aa13a2ace74cd47)))
(br 175
(br 165
(pk 7 12 0x1b233c12329c5c83648f2d48b0a7068b02498548b90910b88eebc94ed598e798c38c385e9524986a98726c054d896ad6d47c6056700fa54b12bcae216339c5e42dabcb562c68f8ba5ed8722c6146a4798c0aa6bc8c08344b91a92a4791791895b459d810c4af2b88eed581cec4b522f26a4246c4ada2e97b61c7f32c1aa4a84a81aad489d07f31645b464983f8116c4a92d78c487f5e5236ac2646a495068b12362624951895c4a958cbb)
(pk 7 11 0xa491f0d539c794344931855342f2d1a926186a8a4bbe11f06199e1fddf525ab14d5d4045966d5a92b78a48355491496a495019e8f92ac494d2a5632ec61c16732c59cd961d4d0f30b3254352254a958c1922f58918635a6886589516611f6a418347d6b6549b35587524c7))
(br 182
(pk 7 12 0xe72de4585996f58c1025a8b18d095e468d88d0b3a5487156f2c6a98659715e5450c4b0213202648b6758932c8d1891716ac1a246b3a0d1234c0ace67851833a10e8f99651afea986f460d890c18cd675770b90c48468919bd2f59d6fc9b19abf95eaca9614e5e4b182ee5d98367411646af2688348deb3a5d45e448c2fea5b7ace9751f42de0dea96ce89237a6695e46ab22660cd60c266cd858d8961d9767439c998658c761d1f5ad49)
(br 189
(br 77
(pk 7 11 0xa582bc8f9720b314b47c8b09514909a2482cd3722c23e4591a5797a6782b215ea29372cce70c1a968f847d4b2f40cf2bd4b08b5359d0d5a6624622cd58d48e8b3a1237455b5d4bb0ce97948c9b879879b2e32ac1ad657a926a85acc98fa2ea3c835eb5a6e45817ab593722c26e6193a99865873b0ea5847ccf18348c39d8726e1a948c306a4852597306ce8fa065587354f347d6b2bcd9)
(br 70
(br 104
(pk 6 7 0xb318629a5db563c8d191f0a6a46d58a38c3a46a58c494d189564166a3b569991609b9165d8534a491f2ec39cc325d63)
(br 101
(pk 7 10 0xaf6842c61021e6d095eceb520b339c0496247d1aa07d354cd2bd490bfa960a32c68fa9215e558684d91a12f21a12bdcd33545564524292c399a1490bb16b2bcd93359d1630578d26696637e1832bdab1a70bb15e4e54518358d9d59d4d1ab11f051a3e4ea960cd1ab3cd452bd47)
(br 89
(pk 7 10 0x534e70bd04904aa8e459ce998524690696742d63483cc6922ca72bc524ef8b08d5aee1892bd6b1bd0bb8bb8d2a499aa6b3a065563525590ce8bba9257ad6a29766a85e8918525236a447ccd58c0bd48c8b2ec47c6bc32ab5a92a289b831245866d976a5495ac272224cd5359d2bccf)
(pk 6 10 0x246318fa7981e4a315e6184580c35147b1f4af2ecd906c9160772bcc303345967418caf07d2d60d25252322cbb35414923ea59162965799e11f33c58c39c7b07b30c30c534535872bcf3364b9))))
(br 108
(pk 7 11 0xa68fa4f85d8d49461a930c9758c2e451d670a6b121af62549171312bc8618f309f32da90c31d427c514c31e628e312a6996b38fa57851ccb12a0d228e5f8b92f42ec32c296919764f8e716b068b5625d4d30c7d22c29c12e5c98607d5345354b32c9d)
(pk 6 10 0xe628a534bb0458ba28e28e6596a0b9244312328ce86a4597a6781ce2e8458b585daee156738fe18628e9b8bb86486b1ec116a4986b595e3e8c60624af5244cc65a8e35615ece8cead20bb67d495347d27cd1))))
(br 196
(br 77
(pk 7 11 0x13911f25429aa996b1f45fc2f595355870693565240e633a17e8fb7a3493a063b2ea985e9375ac2a65e8bb8b59162eead9864e9b29982f58709189a57831c318fa2a68f9961590bd12327c7d1165797615332c2b2bc82463e95ebb96908f8d212603eb3a4aa4657afe5d9aa1832bc6742bc933541a961c7d15347ccb39c11a2f4be8de1534dc8b33d4b)
(br 166
(pk 7 11 0x2c60cb52c306b3ac668859859a92488604d92742ee14b6758b16716758ccb3640fcb3ece9ce2c6a4845861ac62ce356356ceac62b66ac675d35dc6717d0cb59c2fe248d58d25785fca5b0e16752c8b091a965793ecfba23562ce4f860ce70cb15ecea9629217661d9d58dbd3447d)
(pk 7 11 0xd597958c30ecb830c7d0cb2f43516305d966cb832cbd0d57f0186d49122c6de9b20bb58c1768f9a322cd12342ac7982cd3758ccf5ac604b382c62eed59763e8b3b026c82ec7d01a456cc3b524f8fa6c8cf83eaee13e67d795242fe2ce6792ac09a2a58674d90bd1b2518678e71a21af6a460c6a5795fccb52c18618ed581a4c32fcd9059b2e58cd14cd53)))
(pk 7 10 0x16b0a4ade29a1496a5af1492a69bac6678ce82e9450c754c36b5233a51c61d4d684292ba8a48cab3a2e8a4a9a64828ea2af24c9a230e5c432a6859d6a411a30e3eb2a0ba64a920b88b8ac645a8a02659d30c9d0ce986b1a66a9947145061d85684b91810b96149d0ceb425247d534d9)))))))
(br 119
(br 102
(br 101
(pk 7 11 0x1761765791a1864e834828e4f8d2689521162ec234a30d11475c4a9159060a8e30c4d274591871397343444e4bb6ac6c4565450c3857b2ed4a9ab9813e349122a40d2549062722d6798d8a9646a9211a5c4186548d20af52cd51654e57905d93e16a05db52518d495e469120c75342bc14b27c69534d10f318eb5952ce8fa2ca13e54851a8e02354d2e49f52cc5)
(br 87
(br 97
(pk 7 10 0x2fc7b1691123582d57303ea8a1121b11d1675ab785496bd6308d032eceaf6b4a9a19211646a923060c191aa4b2ab1b0e0896742745ac891731f4564bbaf2a28b297904e8b0912358468d79063eb3aa4ade08d2c6bb82248d08d58cbb16b4cd37)
(pk 7 10 0x13330623c2143e8c614d14b1975359d274215331ec11e468c90853440e64680d6cea663d9125b83247d0448648631f54b5cc33ec1a664f8a681b9121ac266a698a0b50318ca3e97213709a3e9124f94609cb162964e5790d4a9ab98fa2d60d21aab5b5e33a33ac58cf86496abb86488d01a5ab3247f61d4b23cf3))
(br 164
(br 188
(pk 3 3 0x6746917d139684a9)
(br 71
(pk 5 7 0x29c674bb52c5ac51c9d4cc2dc11a4e97611a30ca30468972dc54860c8d18730ca367563)
(pk 7 11 0x4891616f26e519860392444d08b08b2a4324c38b592322c5929c13a5d85b89f0b761c8b0bda6e13a0632fca31a4c32242ee1e6c3b42112ac85390a17b0c361c8b2c6349a210a152a685dcbb0bb4e42c6bba9a0bb3249c8c3a9af29120920d24f829ae88d2548214b718607442d91a51ac613e1ec26e52dc11a49d2ec890bb0a396b70c918ac97752c9d0469462ca5adcd61ca76747d)))
(pk 6 9 0x16953413a648a68d516a05d9724e992d48324c3a9ab48fa186172798a282e5790a76754b30416e30ca358c0a35342eecea96b481e61f5c133a348bb98b6853921565))))
(br 96
(br 115
(pk 6 9 0x11e01ccc5234bb16b18699a6e1862ec36c2ec2ed775e5635144cd470dfada18a5e5dd16d70c314352df8fe17729cbb1590ceab2bc8e6b9860ccb0af9325dac64cd4b)
(pk 7 10 0x9f08906b48cab18611e314d50688688cea966295eb9823c8b0a294b134c70a30c192ea58c336c31c1b647a966a862d6913916323cb90798db685452145e464831495564186bc8c52342ac618c186295630c4d344af5942640fea58bb2344e86789d1642de51828c8d159264172468b56a428c5649964d4b314cb))
(br 99
(br 106
(pk 7 11 0x32c5fcaf0cbae6ce85ccce93abc826d6509932c1a2b294e0a748c3cc625872fe3e95ea582549995e1261232bcc362c61cc50c95941ac0f24d82158729c5a43cd7f2bc7d0cb8628f2b4865afe4eb3aa68b1835b0e1322742c6b5a8a32ac381e4cb0d6e695e08b2444e8245a906b22c3447500a24d8f24e824c4cd6b26c912dc2744888b29c7d6740f25781d47d17d29d1d07d2b205649b2dc7d1e49d5e549)
(pk 7 11 0x14b292296628156a5814b2acaf1f5492442bcbf82ac65afea68312312d7a3a1760ae65afe3ea924c8a584998a01fc992bd4d0b19321bf2acaf52c23ad59955247d01763e932a4848aea0c31491865d932b185bcab07d30caf09e0702bd2319d594266578558991a47d52c0af1af1e49906195e01aa46c4b3a488faa484c8c50d4b162ca2647d2154d6b4d1))
(br 104
(pk 7 10 0x5ccb2b4eb182cab5ac65782156b1655e4aca8a2d22bec18c318927c0691a91f59d2bd331592b62e635e1f42eeb9b52bfb3ab1a9a16959427c0995e56357ccb0be84cc9f6a57f0b9afa14d5cda95dcaf52c5dc23c33ab096eb18bc9162f65942c6b59655fc52c15e2ddaf58d7704f88d19458d9d23c8517313e5945acb2b3a3560b76bd83057986bd8d48d099d2641456bcb996e57ac6bb82c6afb622b2266d7b120af15958d776754b1f549)
(pk 6 10 0x57c9b8ce96b09916eb18998bf8a907d2e499b52156173266b48ce9d1564792dd4d0af0b91c31e5732660bbae64cc496a4266132b1ab2c9a96738d486a4b28faa58428c184e90a13aa58d4ac63ea9233cc9)))))
(br 115
(br 93
(br 165
(br 98
(pk 7 11 0xbf8bc831249ab2bfb0614d0e6d581fc1fc93564c10bf95e15e5b4931f5731a71bd5cc312c596d169675594cc57c33eb89775cc1fc2e53330434e31257d7f1f56305c86b09f08d19f27caf14d770d3b1615ebf86ad7f0acafe49ae6062d592bd774cc2fec48bf97157d631f4496a42e462c37e398c58a6b9aee1691735e5775940a629cc11890531a533a4c98258c49565930d38cf9ab5345e5655cc18d5358958d67)
(pk 7 10 0x2e41823185a96357c22ca717f0deab2bc84c833abe499366a86084587f6ac0faac85e56357c5dcac86096357c3057b2342bca92e408911d8305b47d2f25783063e95e49b564d9b20e657c2be4993605fd5f58c632f457c6dd6708d60c22c93304cb))
(br 153
(pk 7 10 0xfa2ea6bd1f19523e2dcd50bd1af0952c68f91a1631af5dc8d3549c858c5ac5ccb1b4e2c8de8de895175185930ceb7a19327dc12dd773153756433a6285b8c55d4172ba862835254972bab2eb58be81fdaf65d630b70579720af6748d364624b4827c4a97233a34ab9892d48265852dcc55dd4d)
(br 177
(pk 7 11 0x2dcaf86f41fc1ec472dcc503864a96e62b1207f18ad382cc8b16e315c30b918a1a727459baad7abe9b85842f6b583fabe8f99619d234d90d3816b22cb35ec2cabdb5ece91a6aa920458d24c834841895264a915f09505c5976a47d2a4b9045b3a2dcd50af92a1521a765cb9069d7365caf8923e8bf8ce8f2264b70d4b5632ed7ace62a9a13a16b32c6c95216b2641af22c31835259b5eb591a6a82d63991a6caf65b545)
(pk 7 11 0x1497edcf57c57c57c51436459cc5535fb1ec534ab0d915f2ce33a59cd915f0ce95eb398aa6857cd5525831cc524608a91490994dc26409caf5ac0deacecea9a2f20fa5ad590990f65ac795142d63e8e7916a491a6a82bc0faceacea698a598468b70a92e42dc5d457c8b19c9b0b382bcd92554d314c3))))
(br 108
(br 97
(pk 7 12 0x18b57c54cd78c6abec18315531c318b6355f65c57ca2860caf972a6a3e0a914e3e8c5060d8712a0c512af486a0bf10c8d5341ad4559c18a29d974dc29a62862b0629a14d61d8324d632bc5ec5ec670cbad657832e45aa6e782556b17532e09765d630b75cd4d0bc84ab224baa68f8b99a50b5053a9a628b189d2a59f09d05ed4d1eca919c11a4a8628b7564316d4862daf1975cdab534af5dd33)
(pk 5 8 0x18a1362f22c258d6d2e42e4c116515329c0ee6093e628b18c10b28931f408f58ca91ccc525d4b))
(br 165
(pk 7 11 0x56454815947c60c6b1cc674aca66bd8c484cc5f2feacada468b68970c4a3a13213ac9ab2ee829c474acaf6398a3a66e181fd1f15928ec98b88d38688f2acae608d0b91e5594cda931431418ab986293e688a380e6a391e1323b98a4b9b623e24c112a984685c56d214932a42242c65cd6716315f54d1f0a70ac91a5c98ad482beb192630e1a35e55f54c8b1fccb)
(pk 7 11 0x1472e611a18351cc52cc514c315f08f91a36c2f68f8a9b2e59a8a059b2e9b823449966a295eb1811abba6e32231423462b3aa3833a5b4a954c19d2357b51c1592554716e6a833ab58e612ea980f22b24695e3523a8de33a11a57aeea398a59831211f235912a55330d33))))
(br 108
(br 153
(pk 7 11 0x29a19b54d6d0a717719754dab0970d2ab611f1f5712e44dca75d4a9035e4baa6cb86bc675dc22c2a64b8a483b8be338cb96b22d894dc9b0d5b2e3260c5a9acb97209f1f4d15d4c70a58fa11f5ecb90a384f97b534b92a42f6d78bfa921ab0ead781d54966d7706747d5ed4726caf046b3a2bc675750b7a9202bd776754966c5dd37564177565a5534b7)
(br 165
(pk 7 11 0xd24687d61ccb0c718132c9d0c398132caf0a3187059d4730434eb2b0e4599628a11651d67147053b3a30629d876b47d2bc51c28e3e9812bc32c68b0e54af630e2ee59cac95e10a153345791670970d15dd53234c15b41fc6586151d30414e4b85e5a934e1815e5c931c6a4bf8cdace65b0e1712a461ca70c594e12a1791a4a723411d62cb912a2da2cea68d25499e35e5b46a414eb89df6c5791fc0ba31262c8b29c116538fe2a4c76ad5f)
(br 99
(pk 7 13 0x1491166ac29229ac5916c394e0af1f460829d6f5240bd524a757c7f1450af1456ac525755bc5143024a84f8fa316af85cda90196218fa378b38b657862c43275975345ac186b5868b5e3e8668a71a2bca92c39520c3a8a2749905793228a5349d1f41f407d16d67534b90d58fa22c2642145ac458fad2a8a0fa1e54d344b7)
(pk 7 12 0x5b819e5e8c389530c8d1871165485cc4758752434ac38b2ae6a296e538cb8565490b591a1f5451725b832d495b451c4d866c565c352429c564ceb86a285e49b05c91a3a82347925d471491833360cab06a497a30637b3ab58fa0bf9af04689b7042dadf8235a93546f61d6b5242fe26cd5060936355911830de9a117f33ac88de46b86a3a3e05330ea694702356b51460c61cc191a0a28de4699ea694732d675ecaf))))
(br 99
(br 91
(pk 6 8 0x16b1595940f23e996d282148eb0e0b4ad6c3916a681e57f17f1f4bc88e88e9756956f15f11d2bed58b59a55cc0fe4c86251d27c550e9abe5ac8b61d49)
(pk 7 11 0x9f0c12645385e54518752c0fa4ca926880b3254d552416a2ca1325e81f5a91a95b57929dab52c2fc5383c8b2a9a1a91c1654b3524d50a718b5345e5493458703e94e1792d4122192c3a92599a23fabe14b132334cb0c10832f4042b0ea497a538d617a17a5c8274cd32c7d03ca9612aa68a68a5827c79534855cc12610a3123e93ea683e853aa618254cc493ea59962960d60c4a46338c48cb4747d61d49344a9))
(pk 7 14 0x4d1bcb30b68792354b017e19d7041a95ade91bcb31d4af51ca582e56557c14ea382bd9d23e999366a8b28bd0a708d0feb299e17a2341325e85491a3f8348ce8afada49ace658296ceada3128fa66688a2859a8e1471a42cc4cc59675690bf166a4825d472965c865abe13a2e42e54b36c2ac60c6092e02ac69234684a905e48d2a46745857915f525871f47f32c2d6558a916f2d65b8ce91f30533344cd))))))
(br 142
(br 115
(br 105
(br 162
(br 106
(pk 7 11 0x29616a778bc84cafa1a93645ed49654534b92bc16a7794b04cafa05ab526cb2a2e61e43657b16a5c95e02e5a551da90b92b2e08d2af2bfc2a172166578a48910bc9265c9de1ab1a551daf06c9661ab6a4b90b93bd8b15717d51d795fdcd1f434206b0bb1f5a90a4b0ea1c2a1c8244b906bc916854977495)
(pk 7 10 0x5e4e8850c30e2b8fa5485c85c98d2545ecc691aaca9a14764410e3e85b9e62c617b18dc318b3cc6f5fc0550d4b70d7af6e195e4c8c98c5a9616e16b2cc1f4b71bd7f17f2d62dcaf14334e2745fd9105c88b235cd18105bae657834ad796ebf8bf85cb0e2fed3b523ea9a6c8a384e8bf972d485c85c8bfad6d482e5a92fa4eb9a32e684bf823c5c5d52a40de599432e5a9254c1))
(br 163
(br 197
(pk 7 10 0x32217d55d790d91aa2f4534b96a42646957f0bd0478fa5aaae1322e46782e47523d9f0d90c29326a831840b7a5c8bd1a5c917d0bdb4218a2e58556453426c499721722a5c96a495026470c371ac479de1a90ea5c8ac9d5354cf2ac59472585053aae25c52d5f0d923c730a58b291e19e2ca478eae08594735642aebf86a57f12c6f2e4c1)
(pk 7 13 0x8f01cd7f04a8fabd8b768caf1ef0950cf5fd931bf3be37e6a466cedbbe35af64d8ba8a18bb8af0af70c7d264264704b904b9722964c815e154b32645c8d2e485c89909961415e3e857932e09561691849535411ebb82bed7b3e39982be8be9770c564c169314bcafe0c11cc57832d6931432d7967d0b15750d61))
(br 161
(pk 7 11 0x2dcb5ac210219d7d6fc684be96b04c98a29a5c85e4b91a4336c6b8e2fa322c4baadf86a8126cd9721721725381ad9b2bcd55f5ab3bc0952bd7d161197316ac8d5879b7e159254cf057b5677afacdaae29a3524a8b6a9639a38e2d6b1b4e6a8bc8df8b896369d591875ad8b1ab18d0da1a9254c117433cd5862cb555daf5f55f)
(br 165
(pk 7 11 0x2cac2aee182be833d9317f057afeb9afa32658433c6143058958d7d794b3067ab21a178c33d930d5ae229ad08ea5c8172df8d3afe6dac2628df9971a70a717d69dab1e318912679b7ebf829ad3b1a095172beb561522fa5aaae0a718c64d5906a49518d7d5dccf1e309d1bf1bf5ec71c11653bc66fda7634605975642d2d485c8ca1656242e5857357d57d8b)
(br 166
(pk 7 11 0xc397f0b18fecb8b19c123c7346a47d17f13a6c9661a11a16a4753141595ed850acabe55dc104aabe37eb5b5e2e633ee08c385bac6d7b4e6a81bd7f0b72d635668b5e0991a96356b315610152629deb58b58c6ab2af8ac8565a70af8992cc684d5972399aa19761caf85cb0a6cbaa19f5641d95cd875adbf014e62ae6c381ccc516b61d5f6a58b)
(pk 6 8 0xd78cb932584274488e68578bfb9a3eb2e2ee0f2678be98707d19ee6867867b4e4ab2ed785fd5f17f0bb96eafb4e0fa07d204b515f2657d5e4d5))))))
(br 93
(br 165
(pk 6 10 0xbb845b7ac98bd8beace2fa18a1826db82bbae660c6f4b19830beaeedf95e1261524599e0c28314a73042e428409c8b3043049f2758b0d496931469d433555909d06794326cd55f55f)
(br 171
(pk 6 9 0x26e1755f2c215962c5854915918b05095e61ad69bb4637a17951577026da55149b926c98628d0b162c26f5490ac8ac90aafa6e1610beaf2bbb56a2ae61de0a297d65caf6fc2b2c597d57d43)
(br 177
(pk 7 11 0x5846c8b89670c894259cc59b25c8d79670e4ab2af9aa1cf69c5acea8634b5942c5813cb73543ce6aafaafa860d0b4e0cf32aafb926aa9207f17b67da70bc9971deb985257b1a765daf5dd45033d776bc778b5abe34257c6bd6b72416eb58cf067b4e2eecfb12312778d78bb8755cd635a757d5907d0cf33ebd8ef51537)
(pk 6 10 0x186629c92ce0af354b70afb4e5856b0d515957d4905786798637ac985659f15eb9acea285acaf50c0c36bc5f59f69c326d7ad616b16b2bcd905acb326cd552537))))
(br 87
(br 108
(pk 7 10 0x298b194b1f49b060af613e1471d4b92fea598a2b214314333d5726cf314928618a1e626cb555c51c534a391628e598a398abda1609335eab96b1470c55cc5ac305472e6bd8318cf0bfb2eb5ac659a6e056579061942a18ac861af628685bca4689a04d96e468ca1cd03cd7b5fdc1604172a185fc9b2cc136204b5166859aa061da55c4c0ae61a56bd7f1436a54d1f545)
(pk 7 10 0xd7b46b582923e84c85ad492d4ef354f306bd3765c18a6a94960c26ecb98330d63024c59952688d51612b22a4c552c2fa5ac3cc255675654501aae3b8659a8e18618371cab1bf1af37ed5ace156a3a860c6ad6cb8b5a8a2d6a1ac609350c1529b94330c1895f42e55950cf355c2e650d5928e16d18750cd118926e629261523541e422d37147584c52cc16aa1833c95354f352cc1))
(br 165
(pk 7 10 0x4c98ac48d4a8e0a96246aafa0fa3165e8b90a92fea28508286c598a6db0e2fe57c306bf9b6b189b850c9f143514db1fc15962cbd1630d59aaaf8cf2cc8b3643064995711e01d4c52cdc705994718b60dc71bd7f0ac839afac585f449972658be824cd5054942152be972e3966af8498469e623c156498549e66781ccb309d5f421cd557c8b0b18c617310e5c8af8e6498bf8e3b262feb99432ac2c2628a18c5344db043afa50cf31fcc1)
(pk 7 9 0x65d4910b0b965ca2982216216a29490a4b06bf8306d787358d69d5957cd90a49e61e62fe4d8e486854d61d8b05fd9b73c2fecdb0ea29b22b23428585f4c5abea18b094351cc10930d50ef514f30b598a6185ac2be9b97a7985e53717b514c336410b67d931a10b3a16aca8a33e0cf57d8b033ca1234c34dcc122d57)))))
(br 119
(br 164
(br 102
(pk 7 11 0x58421416b514c316150c28579765cd0c3977654be8489b17345ac2dd8756c2bdaf0bb0cf28cf281e6cb8d8c023495903cd971232fb008d22faacb82459421450af3cc0d561da1735730d88c96556150c650c914d14d0a71630c961cc3355d328432e564d55e585)
(br 106
(br 194
(pk 6 8 0x16b61c2bc22c9b3dc1543c8a71866386185b857986488ca9320e48aa4c82ac9b05593a379ee0aa15c2ac6f18730cc7285af0c305791e24632ebeb564c8ac81e5ab19e7b82647907933cc728579)
(br 62
(br 230
(pk 7 10 0xc18d69a15f41830b55f476d6b61cc704592228e14eb596a698658c190a10a4c9eee08a68a2afa0b7b0ec4b5e0a2b826245105bb128aaf2bf8ad8d0af20f2be8be8beaf22fa5082dc4caf20796857d23def0a6b4e342be85a8c190a306306a3b9e7b89197d29a0c190a648b7922d098ed682de8ab120590ab12331c8532434c6bcc7245a15ac77)
(pk 7 9 0xc70b50369564c9ee197324d31890b55f42d4d107994e0846947904c97931cd10d5ab013a69992e098914728af6b2a1a62dc2446a49d2bc5f46c5791a934a5083dd7d17d286d4851d7d16360daf0be932bc91ef786382ac639ee34234256d7d34cc90d8ba61eee0850879a86d48a284397b1a6d48f36bcaf5ac77))
(pk 6 7 0x91132122265c104c9a6a180ab215953dc5f461c1bdaf654c72842444c8cf0990c7245c118909134d43189285cd)))
(pk 7 11 0x1520852849d09d085085274ab1692a47d0c310a0c25344dc851f4bb0b533c13a2648f09d0a3bda3eafa1ab50d6134c0cab18312b7a86b08b58186d5a86b09a61612f2b696a17d34c6acf314728a1522c64c98e2c60a90924cb620d49cd5f4d3624690cab623bac48a28beb52f28618b71565341fc9931caf6bc2a4235a10bb0d5a466393215224606db9a8a9522486b5e51a17357d625791f4d1)))
(br 161
(pk 7 9 0x31a18d67cd3058ccd2bc36ca69a702e4c68d2d4ad669b0e1e657c1ab7357d5e56f0bb0d11ab2ed7d18b0b95f405cafa6199ed5b360d56243256f15918b5f57957c2c22c2cd95e1160b0b92be97934c1615f4d32558b51d57)
(br 162
(pk 7 10 0xb5b0ea68fa54b520beaae4a815eabb5e5cd4d564152152d08fa585791610b8972bc850959194284ac84282148b764b90a12b232b9a668316d09c105f4b5a2ab9b5218b68464ccb8c5b42e08705a50f71a6d4ae6ac858d7d0be869ae2d886d8d369d7317d17d51c142d297d05a8db0aaeeabaf23e855cd30c5b425cd59254d5)
(br 163
(br 171
(pk 6 9 0x33662c3dc334db28c15b22ccd0b08d57d4ad9eec98b08b0afa2f25845acb0b166a84785a866c8f5f57704d854866972354697258b33c3243542fa5499209d5f41a4cd17d1f4b97245dd5b36cd3)
(pk 7 11 0x584c534c2c2629ee26e0af2ac2c24384d83f90e558c58b48732f2322c5ac249b266982846d94634c10a196549b618b23c07d2ac8732cd3324f760434419ab795e2ee0b96c5a30b91b6918579927b8c98c98ab62c64c5642645a9925584c9752e57d34d65))
(br 166
(pk 7 11 0x16306598a698d08bfb120c9625850c4ab6e0aae099314334a10ab18a34c30ed48c5036d632eca12e57302e4d361c2840c3285912e5630c96256569c5acbb8c198d1870990c92bdaf604c5584704b195f06a5872c64a9a20af9a6c396331436c31cc915930a669420d32d2c380d3644b498ec3abe1421a12e5870c9625635941a6af83549306a59775c13a765dd6fcd32c6c3ae60c9624564336eab422bec48d08d0ab2c292a3425a58755d8b)
(pk 7 9 0x5e5771ee0499a2334a315f179284cf58c1795d4bb05acab354f75cc5cc316c4ade1a21a733c7f189255635943441aaac99a1463467b9b61ee0b95649b02a58909519aac9166199e17619a2ecc30c3030d9b6255b75c36c0ad9426a98e618deb585cc930be98e7997557d57))))))
(br 121
(br 108
(br 182
(pk 6 8 0x5dc39b563565c860aa618e18e16a539a62b231c6aca71cc6c4234c12e58b05795f2e4b7834cd16ac54c4d8ac8dfb425c8ac8acaa668aaea18df8c315f30e15ea18459a215f724b35bd49)
(br 194
(pk 7 10 0x1ab1a11ab6a5870afb52c5830e618c3b86216057936c3b86509aa2d635e61d775bd4905c9871896ac30253aeed381aa5c9a62be2be5382bed491a5c9820bb9524f8d4abec3b16a58638a58a4ad62de5dcb765c2dc55cc30c117f19e19ec5822ccf30d5726d890ba8c59593055757d37)
(br 62
(br 230
(pk 7 9 0x2d6142ac8292c3abe1a95ad7135462c62cb7a860ac95eb7a9208b0b33dc9b4dd890d8af26041a615e6aa962de56c5bc1365e9aac3a92c4a2a07216f50ca48e22924dc26e5193a13a26e7b8a596f09b4dd871258916f0b315e3b8b789b8ee5e857857a8a5c9aad0815ebf9422e42d6342a1b0e0d296ed7afea285c422da11736a4ab93e1bf34c59834d6531c6acab93ebf8458d598e1522e4d31a961d5f62d4d)
(br 242
(pk 6 9 0xbc9710ca891af2d89321ab5bc08f08f62cd331d4b01a2c3b5eb7a921860927b8248618bf9ee4d8da9bb121ab6a54d)
(br 254
(pk 7 11 0xba830ea19aad08c58c5a860afaaeba8c3aca9bb120f72caac8186d0b120d58fe63abeab8b78af9a62462bdab06256f67c27cafb16aba86515791871ee57c5ec7bade30e5bc535452bc42c52c9f0a1ade534af0e8aea286d0857d4b050d875c4af70c7914d0bb93e6db2e14528c24d5f0a69522eea593e68b56d48a289b9453dc5342ee9bb12c38655870d5514af0c71873564dc7f57c312152d0baa3525643125b95930da55bd49)
(pk 7 10 0xa91a663953061da10b3aaec49aa54d431570afaae618afb3e9b835eb5b7e16b684d55142d6a98af94b4dca282f47f0f71a62f8bd8d330c534b78b7a8a57ae62fe3dc2e2af87367c534514b730c50c515711a10c3b42a2a9a57b56d48ab8b78acaae618c485d55757d9f1a50b795eb98312b7b3eaba8651579))))
(br 230
(br 50
(pk 6 10 0x292064c8b1ee67aae9b8594cf51452c14267a86142b78ac8ac8b591a4ca8a578af88f0c4942a5847a8a0cf2de19e5395ea1b3e05ad571cca903dd570d350c9b2f43545c4a12e58b)
(pk 7 9 0x52434cb9187046942578c486795ea1ade2d655c356ababe9b8bc859af62b218259a162b230e578b5966a1a8a17a1861865993a1822865e850825d4b047b42a697246a2a18e2be186508286608e25993a2b23622e2a691a5c8a182e48d3046854d143565457558b))
(pk 7 12 0xb882f537624312ecb4a0a3136698534d30b92dea1a46d58ac99516f1372dee8b12a4818b356e2a9615e172aca86d08c58c5a8618e9bb120995140b75ccaf50d910b70c76240a931d5757c2e457c57ccf55c5bcaf50c715455e42dc6685b93632a1892856f28a57a9205ba6e4685789baae4e85249b91a1a82a4b905bade1455ec17226c696accf22c594a58bc8a5942bd8678b8a96a194e4286384796e26c30ea48478644b7235452bc9979465)))))
(br 104
(br 105
(pk 7 11 0x2f461c47817246b9a0e6ae6356132bcaae0995e565195c151428a28a5f454932bca925f82fa3fb562b25840b71fc7d26417d55d77525790b2957091b56a59262f411a34855c93514bf62d7f14b195524152498538152a6b1649a961860b726579524c71590ac926a68b98c5aaea197254d5f)
(pk 7 10 0x16117719f15b55c9710b28c670cb0cb55c32c30d5757c2f6a49575bc8b01cccb0870d093e5c8a1ab2b982bec5b12b2a961a1152a18e090b2ce2fa0b933da150d590d5033c95355431cd4dd8955cc118917748c17967c9f216ac8af90b1bf2463981529baf2ab83c8ac92212a13e57d572a58b24c1323e90b0932a4cb04c8fa1a431235a4caf2c38c3524c7))
(br 106
(br 164
(pk 7 9 0xfa1861cd50c33c9b22ccd16f0930c32cc7931c0fa2855716b3361772d56f42c55c5ad6f05bca1194cd50caf02fa3ead6578578b52842bc14257ad6bd9ee0bf56caf8bb8b5b2e0cb8ae2be359363eb5e2be17b33c16abeabe4da862ee1771f4b502d4bf64c07d7bc2bd7714457d855f4995e4d3)
(br 171
(br 181
(pk 5 6 0x5649b8638a295e3e862d5915f4dd850a10a68fa69830b1205f936c58a1565cd)
(pk 7 11 0x2e4aca8614556426c1795c5592842866f4cf2e48b334067b123162e5a17349515f296c29820acaf2a29a630a18b172d09855642d45c82bd432857918505cb42182c2ab216a2e450ca15e5ef1e45642fae49723125647d03e9360cd2bc3ea86bc81f5a10a18a15f5890de93619a19f5f4af0d3069142cf8faa1af20a1624b88a69711f42fec4828650b7abe92aacb9a2be18b304afa6e31219f2855915962d4d61597))
(pk 6 10 0x5fc5e5cd069a96cb8a586db2e5e82de5e545093049b7e5e5870bcafab7a86578f70af31615ebc82fd8b5342bd4b04aad657d4334d73)))
(pk 7 11 0x14916e0cf52c11e3eaee5483e823c7d0cf26ca91611875bc19e5ad3726d493dc66855ca5b0a286b6817f62585286ab9362ae0c4942a59525b4a1b166085c9451651a155c18c1ccac86316457cb29732e54b24c2e46245645cb2e2b267aaea182be3b98603295215950cb933c524658a1847a9a5cabe4599a16111e5c830c9918158549057c4d6ac54c48c4d55c2bc19eafb5615e65d572e5432f4d3))))
(br 108
(br 162
(pk 6 8 0x1775cc5cc6bd771af5ad6307d0bc94d1f57369427c58ccf0af2ee5cc0b36bd6b58cb75ec36c264650a6afe3e8bf82fed7ac65b83e85f07d5fcdb05c91a2d4cf734d3)
(br 155
(pk 7 10 0x33c2c6b58b1aa66d8ad8b185996b48c7d0db2d62f25ac4e8ad8adad6c2827cc71f52326d890284bf99351c17ac0a464d817f48c9b51cb35ec54c1bc1bcaf09f31c16b2645fcd507519327d892fc9b08b2cd230c4826c9f1d47d0625235bc6f36cc5)
(br 163
(pk 7 10 0x67c7940fa4c82fd6b11e6ab923361b662982c58172c5b22a98698730b597f67cb905c9aa0b511a1663a9721b60f24d86d89f2e4c53058b12308d1a9314c15bda5019e42b8e5c81724d9a609b2cc1365c99e91b160c12dc2bcb35bd7b)
(pk 7 11 0x7347d274b71a903cb563998a0de48c1233149962416ebf891b523e98e06d89f3159f2ee2fe6157b0419662fe69867ac6cb97239a2ce918e684f8db31571069a461736a4db61d8b0c50faa981a6c3b3e0992dd7f17f17f34cd50bf01f4d35dcb70d30d32d608f36c5bac6c3834d9f35ebb98e3986bc5996e1636242e6ad8bb82dca1625871f4db5bd49))))
(br 106
(br 98
(pk 6 8 0x2bc36c55b46acae61b654c2bc5642d650b124da46ab8d48d49922a615eb98b8aaef8a9a1615a43c823d2316b0bd23cd355d47)
(br 105
(pk 6 9 0x2fd730a98c38c492aeab16ab8b597f07d32c2fe342e6ab21531f57955d450cb0b92d639a61408b264b905cb9a4db8247aaea38cf8c906793611e3eb5e19f5f40cfaaebea4633ea3b9a0bf7357f5e549)
(pk 7 11 0x3eaae4f8b1855c9f48caf1570a12bc2ae919166785acc98bc86bd6b71d2355c48d4d0d7ad635e2fabca462d62b6c2942a4b1229a0f2a38658af0bf15eb382bd6b1775e41c1352cb8faaca8ab9858c5a84e8bd17f1232bc7916b32c7d6bc2d4564b1977205790b78fa2d45781f5c11471630e64e8356bd950625cd1f418958dcd5e4735c15fc246578b533ca1524b7)))
(pk 7 11 0x5084783285989191eb6a925e85082dcd4afea698a14948c9b8a68584bd52462c918a295308f14617a4d9a6bbaae0a9b2e54855d232a662a6e6781573158948ca28428509892f5495bc6f054b120ab5bc69a8e0852cc34cb0afe0a162465c2c6c3b125b859adab7a922c22a652432d4d2da292535892a42ae2aea6856d615248f34cc9091b121723a8b0a8e35232d4d3147d))))))
(br 162
(br 92
(br 119
(br 172
(br 230
(pk 7 12 0x7393a2fa1a2354930d50bb304e762c39c1826191a13e6687386089a1262ae6a8699ce09330c1a169d6558c274f317c1826789ac592a47865d7f2de16330c2ca61b4a2ae31d735ac355472841ced38618d08698ae738c08e0834dbf605470738f2d09a2a687b8d31ce1ee35269a8e0d2b16459a95ac1a15acaf0ab94e15762d4734cf33547d)
(pk 7 12 0x7d2867541ce5084e4a68b5b5ecb8d3ade29a35e6f465d15356151f5730174a15f45f5e50f30296f2b7e1776f4a3afa3487b8c21a6684cd5345f4a6851cbb8be8cd3ccaf17f2862eeb99ee12659451c4bafe69c2a6a8fae087386a54b0bbaaed291a03ccaf55c2ee578b282bd733aa3c9a6468699651630db34d97336151f579))
(br 184
(pk 7 9 0x6ac51cd593e3165b57706985d25432ed782ab163e9aa14332ed38a183eb020e6a9ac3831d87285735ac316c08519420af19334d7f0a6b02c58faa3b523162f60428d88fae6b42b1b4e06ab623eaee1935dc73ce6834db11f56551d79)
(br 208
(pk 7 11 0x4e4302a6b52272bc8688e72f205d27436c594d316530c8d23c4e4a68fae696d1810316e6ac673b4e1a608f05d134d355cc08a187b87d605a95ac39cbc84288d0f30d534c605a92548f06ab9a1ce302a6b521aabc8faa382dec584798b69dcd0d50590592341a66a8fae6af2b284217b51c50d6b0cd0e71f5810c0aee1aa605cd06086d8cd2143160af4ddef3547d735655e439)
(pk 6 8 0x50d7d1395943023b6bcb261a95f4bc9c162c0d33559314d0579e6296699aac58faa3850d8d3020955cc34c7b91e0b99aad88639815347d6a56b))))
(br 120
(pk 7 11 0xa69390605615ac645475ec039d396a5535f42c2d4ad6a185bc225475841a51f5cd06b54722dd953571039d915f41a6be8764c09a6a3af24c84c830208fb2646b9a69932a3823c62d390bdb160dfaaebda723eb9aa6b4211619e4a8bc8694997941b233c61b7e2ae5cd9b1731a758ce77348d07d08d0fae684a8cbafe34231abfb9a9c869460457b423ea9a6985cd671d907d34d7950d59)
(br 115
(br 108
(br 105
(br 172
(pk 7 10 0x2720684d125cc1234650dfa3e1672340d4166378ba608b9a9ad492a19570435ebf9796a432ae088fb5215e15e0f48104095ecfaf2de84994b09547c17b6a495031204af6841a15ecbb90232abfa7234234e8f8bf96e34e5fda95347d)
(br 208
(pk 6 9 0x382578594d55e435ec3859d7b51c30ea1a9a28e0ba51cd504682685d1bc3953591254b6864d57058da962d4d0d499362d6b064d8b1f42dd4d51dcd)
(pk 7 13 0x5fc19347d7f36c3056b1793221911bcc151c6a4c8a9a12a0fa5ac2543ea8ed49390faa8eb08644951791f434ab2a72f4902040b521472543911f35646bb23520b2ec85e4c985e45fc8fae6d48d4b9a468d4b4ade8fa6a80c451c391476a4950970310750e48f9a92548d30425c6d823d6b0a396647c6f25469447c0e4b773447c65da76a47d53571)))
(pk 7 10 0x13e182b69430c317f0564692742a447da161cb352c23c6195358c97159051c6f1349b07d2a450c2b2a1a961360de4683e94e06f234598408c5a9a3ea8ebd9e657867d710fe11a6082d4cf07d2a436cac8feb185b4db2b2bb83e8469821656bd635acbb))
(br 96
(br 38
(pk 7 10 0x1a906942bda93cd470c9b4a2c6d4ab2f282ccb18618b366d59057966b5b9a1b617f52cb5b52b682eda911f52c1a2cd85ecd15acaf50c5945f41a57f16577414717b5951f093274773cd7909713a30c0dea3b420a39871bc1dc1bcb35fc8d08f255716a4d3)
(pk 7 9 0x1cd0b5852c698deacb524a866de93522feb5ada0d31bc2dc2b28f9a64c867d592549d19b2e21473cd6519731aac8ac84caf62c654c296d3ab28fb9a16b0b33aa0391bca15c4296379d5565a925436c2feb88b38af5ada95b48d))
(br 106
(pk 7 12 0x234bb0d48ba3520bd99e16728639926d491a3c9a64a85ac65caf50c37aac8acaca2c65ad432ec1d5154d0b9a0aa3aad2ac20cbb7abe8af2ca0bf8b2b2e2ab7a316d28dfb42e6ab228e2ec7042b2de9c11a59f1712d5790bf9220e60e6bf8af122de8b896a2d629633eac86fd435c5bd18714752da124c11f24c65cde8cbb4e3cae22f22ced0ab2ea86585ed716f43cdc11a5a934c7d)
(pk 6 9 0x548b58b32bc18b18b67c578fa0268725792a17f2346045f5970bdb42468f2aca9a16b1965847d087895765590d0b9a1656847d18172491264d3))))
(br 121
(br 182
(pk 5 8 0x8504cb36e286a5ad1a260856d870af392ab80f758469b7e5797f5cd6b)
(br 161
(pk 7 11 0x2fac895955c5f4ac8ab8c8adea9a3e034caf5ccabb3619a3dc33c668f6a982de1ee67aa6ab8df855d8b54d1f79465030c5acaf61c3dc34c7b8b5b0e5796f7f5730b7aa6ab86a5870699aaac855d8b54d1f1f45648f8b78acaae2de2b21da3e688468234af3dc55c1e51f34cd50bd967684b595936495)
(br 189
(br 105
(pk 7 11 0xbc91a08d25c5789af286798b00be356279864599e6c85848d2bc95059d4762c17c51c20451dcd67ccb2fc5903654d51c0dedf9770be8b5b426a8e0a9aa395e3e8bb869da10c5b4eacaca12a0f26a8254c117f6b46ab221653557d51d1f)
(pk 7 9 0x23e7b85acbc8fa0b5b523eb9a4681c860847cc11653dc304796848d08f9ee5b9a204d27c3dc70d472cc1aaa3a3e28e2aeb59521bf7341826885bd8b6fd6508fb3e23e678a5860b8257a8e2aeb591a2ee23e0fa595773dc584af2dcd9))
(br 105
(br 224
(pk 6 10 0x2f246bca08d2640d155c9909959430427499734bf164264a98b2822c75344cd0e2af246a3e3286c829a354931b2c5afe1590bf99f355471dc534a92bc7d)
(pk 7 10 0x2e23342fea69791716a48d09919a11e1a13040af6fcd95351f235cd13419e6c8b291e0d0902c8a3e2ca067ad66c8a697d47cc3134152d085ad8b11f5c423cb88355a751d917a4684685654e42e247b524692a012e6a9b2c5afe1655341a9534685393648d037a8e0b58de6c8b587924c950b9b520720a3b52b38626c9026a95e0a3af2d08bf9a90ac9b25957914770e1518b2fe1716fda95345c56147c7d))
(pk 5 7 0x2ca23c8f92a0b28b2ad6638f73446a45dd711594e42ee0af5cd6b61d4d3647d)))))
(br 106
(pk 6 9 0x50c9b16e1020d96a47934c1b2698ba116116d08a3b2218d5ac11e379b2d491a4a85582ecdb50c5645945fcbbab2b582bd6b1b64096e0aa2d6316aba1e2a68f86c5795943649506daae0cbaf2bb95347d7f34c7d)
(pk 7 11 0xbb91f235651650a108f9a65b57956c99050c991342860725b94606928c4c9a63e82e669ab20ada3e69aca469a214354c28426c66d432cc23c2a62348b2541744082862f846b52b892a5a9a6678b285386a4d2a9a3eafe2a62c23ea86336136cf859afe182a9ada6d829cb68ba17f5649d04985ed63595d90d13041b65091f7345ed6d2341a15656b0d09a9534655612047d2dcd9))))))
(br 102
(br 119
(br 172
(br 206
(pk 7 9 0x2961a2799970cbb3e28e1e6bba960cf3cc2454901f56b30c0fa349b6cbbe66985bc6fd7342c43c146b9aded3852d7f1a32bd4717318634c524bf09d149244f35ddcf1a70488a169dcd1731af5ac35e5b8345cf2fd7723563)
(pk 7 12 0xcba165f5c10911952846a54d0cbae6216d4a7219535ecb82d62e6859aa32a9c9423422ee9c9121b62ca1125798669b82142bcc2a3e842c5cc799169c862da10a11af2358d30419e9c8594a105cc916949f09d173284c33044d06d0af18b245a1050afa685391f5cd))
(br 164
(pk 6 9 0xb796e458af0b7b422c66db4e1b60a10a734cdb7440469460fa699220c330eb182dd8736c89675a15dc214be86daca2e6584cec0228635ed88539aa17b23415ea18ecb2a0b71f45485b8c3225c161d9d6856b)
(pk 7 10 0x14305c5971a115b2d6f2b02a68fa1b668465452da151c3d2a686182dcc30f3234af6856b67460415e35ebbb9ece85088f5c455cb98176d394211e60aca1637343623eacabe855c5dd9d3040fa7995e08d3cc6d85499e69a8e34af20fa3425dd570d091217730cdb674684285cd061cf4b3a5e4510bbab6d096e163047b0e2855b30cdb59539)))
(br 121
(br 105
(pk 7 11 0x2acc107d1a2a384782fc9d32c13a6182fd8b2eebd82e63b868afe55b3e8f8186688689564881f4cb1c118223e30c713749d1a55905b8e21aaac82bcb299e17f7055b5ad4909b17e0b5204af4e40c31a42dccb2fc2fc30c9b292678535771a10c154dcd0abaa6136345775fd1f051c692164e8c32bca9)
(br 87
(pk 7 9 0xe216d1c48d1360ca8e230559033d6b2341875bd6b50d4935414719d2deb58fa549ba29a17b5347d0b2ade5b84f8b71430bd90685986ac8858a5af6a38a685ed4d1f411eb796e1915ec166c8a16a3b5629a29a3e85a89b2dc2160fa468b78b790b2dc4916d6b61cd9)
(pk 7 10 0x638812fc2fcb682fcc70fdbf08119f36c9f0d110b5bc5f56505fa16638a4a96bb8ab8bda9a27210254afa0cf2d433ca951c344618c72dc09b2045b93e0b530d6f0a6afa8fb0e4582ccd90599b2638186658dd2a55704f96655d431591392b26e8598b70b71664584f9866caf64e84f88f94616627218b55cbeab26e91623e16528e34af211f50d59344c1)))
(br 105
(pk 6 11 0x6790219533aaca920538cb23ee699d5642feb5a922c819b33d9752447c635cd0cf1732fe31ae886a06aa6b3aac8d218633a348558539aa8f861a720539aa67833667b2eb5a92488524a70d130c89)
(br 87
(pk 7 9 0x13e0f64499e28e0b35acc30b5b9a1495ad9d33c8d0cf292b6833a5989c942ac8635c10acb3a17d5bd4933d6b50c06132a3e8b99cd33a2f23aece86932c8d5644e46746945359b2855933c28e658b993e2c617b32240b860b520d9b33c2345e4534a1564c33650b)
(pk 7 9 0x216216be8638a19863656b06ca160c354c4e50b5f442d47085afa0c33656b61c8b026cbb19d2fd0b085ae62ee33a2fd0b56411e2fcd906555965d495acc315909b0bb1cd33a50ab21361436bd9d5acd905dd975ad4933d63)))))
(br 97
(br 120
(br 90
(pk 5 6 0x55c61d53179067a86a9afa1951611c444a9219e2165785bd631ed2bc8b3656b)
(br 106
(pk 7 12 0xac9321362d632e2f219565d636f5592845d1a10284af364a4ad60cb22c0cf65c8b28419722c5dc2de858de579420b322cd10742e658c7b16f16f42c1a16a58d5ac285772bc355648d67452443cb1ab215729217324c5dc4f95eceab2488a496b0b7a161162ee578de9531e59710f19d58c32e5dc8d0bd96f1bd952bd6b564a1031d9d5ac6c5791a50bd9d5685cd085ac62f22bcd3675592647d)
(pk 7 11 0x16f09c94d42caf5645346840e4af5aca91cd0af015ec3b3ae0b42b5825d0b085b3ab18579a6ac93215e027c9b684c6b9a0865bc15e45ac634d9d5640faa68930a695eb5824c0fa57ad62f94e5485c56b0858ce07d5ec5dc55cb7a163b95e2de0d7b3a678af58c8b564a123429aac8342b58be9a11c4a68de54817b2bcd356499022ccf5ec534930ceb421b2685a908b0adb52b0a92b58bd869cbd9662ee51ac634d59234d1)))
(br 119
(br 106
(pk 7 11 0x1423e86086d942b280b531da71f40c3b423447d31c5dcd367430e34c7d16a061cc70e47d0f25780d4911a45dc2c661c7d13a63815e3e92269b42b5a920f32ee32e8786542bd8b2441a562c1a5955aca131c14918b5956b0af65c9134c7d0634d2ad6c58342c5ad6ab8d2ae60b595e2d650b2ed492a2ee2d62ee579822ee3d2b985086bd6f1d75cc8b73c2eed78caae6b198e0af5acab865c65d731a41e4af5dcd367559)
(pk 7 11 0x23587039c956859d5ac0c39466d91a2ae176adacabc80b18d26d8196c3912d091ace84dd9d2553919d0a1196e6817755c49694d48d385cda75bc342b5aaee68b596f0cb06a04933ca122d9d23419d55c29ce734c1dc6742ee24942ab8249ce6792aac84686859d52434e51a9a11a11ad08156698bb234235a15256b0ab92a2c6342ab8ab8342ab8f26991aa685783989a33a156738cb234c1564d1))
(br 115
(br 108
(pk 7 11 0x60ad62ee26e5b86fc4eaceac86883789d2a46741f4509160c11cc952356b2bd7b11f04a8ae47cbb1870736bc5645bb2e17b152cb8bd8cf14d65daf5acaf58c1265f83049505093606f284a922ccf02b239af616b0e6bd9164684981bd7b5aca92bd5704ca3e2d64784e8578fa08f8e618750c67cc3ad6478be4a94e0548fa2b24a8e61ab1f4af02d65b9323e8b58b72348f344d3)
(pk 7 11 0xa189d43c2342d65b88d1e437a04595ebda9aac8635594e4a12ec7445ac990a69521a15acb2a1e57847c11f1e48d5654d036ab208faca5659510f54c7d0ceab223eb291a4c9a668814eac9a615358c67c33e469a269a3e15217b1592ac8d2ec6999e0cbab26e9ab0a933c156ac82840e65ecbb255593748d2bcc1))
(br 105
(pk 7 10 0x29c7d0bf15eb3853859c9533c1b2479672bc5e415eb3ab28fb3e14e2fc0a49aa3656b29caf14d2861a71326a94d5f51f61c0c397b6fcd95341824e4254579b2dfaca3222bc1e4608d15e4a4afa0b56fcb38539672bc6bd495ac0beb3e5395e0af2ca6a8174b29aa4a99e0beb86c58c5aa61aa34467d7d5dd1f56557)
(pk 7 10 0x2f22caac9aa1af5ac2cd772ce6c868842d652b214e344b7364292a185649542c564609ba10b5945b95919b10b61d6b364af5bc2d650cd503456504d5f5790cf08f9a2a185182bccf3550b564c10b2ace1872f6a69656fc19b42dc310b59d590a91bd1ac14e42c7d2bd6b3655706ac45ade6885aca916b3456d15701bc4595eb796617330e1651bdab5bcd942cc7)))))
(br 87
(br 121
(br 108
(br 110
(pk 5 7 0xe722c2dc2dc5356b234a908d16b50c950a1ac22725485ac5ac8b234c119427c0e71f56b2dc9d)
(br 62
(pk 6 9 0xb98d35ac810d331c14717c8d18e45811aa39161ee35ea396e4d830e37a1628e2b22f6b5a8608b0512d56f0d588b1e57b42cd52cc1bc5bd6b10b51c5ac216ac93e16b2345fc5ed6b3554767ccb)
(pk 7 12 0x2165993221621659a8e08b33c1021464c8ea18e19e349168585dd0b17b56469485a8e0e728ebd96617b564b5a864d92a2ca2ae37ebda8e1ee1eec3869a8e4781bdbf0bf98b55c18c67c97051b5a18d915ed4747c534304a4ad6a18bd8b5a8611e28e4096a16b23e6791653851d1f0d0ad608117b6b54747d9f32c8d0469390cb2646506a9ad51c28e3c966bd832265a3e0de1c118ece8ea59a1619b173655590b78676756b50c9d)))
(br 110
(pk 6 8 0x17b56434c32c5dc6a9a6ac93a15950c2b26a82f66a8deb39a64885bc47d7b286ac98228616b6a4c11391391a40fab381f5674e48d34ca9)
(pk 7 13 0x16f2cc9c99e1ce6081a64c859d5915410b0f2d084c885a8eb2af22de0b31d424437ee09322f6203704f0b0ed086ab5a9246b3a0c38de18768478ad61a55ac6d52462cc697d35219e6981bc638e24eab24a81ef1260f2be932b280eed093216a1843bc5f5c12747951d7916f1265f42feb78d083ddbf50d870d0b0eca8be96f16f5fc1bf50c6f61def17d0d6b3a382d08eabbad6a48a58a4af60bfad64e9962ee42c2d6ab829d7767cd331d591f4d5)))
(br 115
(br 105
(br 108
(pk 7 11 0x5a8069254d55aca71a21522541bc32ebf8cf5ac67c67dc351cb30788499470731655ad7f1f4993447507d0b588101bd6b1024a86a3e9aa15966c5cd6b19116a28e28e0e6408c633eb58fa1a93216a0632ca3e93268ace1322d4b7)
(pk 7 12 0x2924cb2a01ac992c23e812e18a384a824cbf8d21f4a9535a93440a48fa5993202d48d1e40bb16b28e3a91a59932ce851c51d612cc524be9363e81024d8fa04b860b565c342b59221bd1f41e2ac92a095564911a42cc34a12646ab24a85ad9d2d41662557f0950b32ec8d1f4796a4d5))
(pk 7 12 0x51cb68ac86c8cf13619d0f66a91aa381a16a479674a486b57f28ee3ad6bd86fd4742c0d152dbf0b59525985b877ab20d91badead65d82f6ac811a60ab2bcaae0bbab2ab9b285ae605a90233c684d90cbae6acaae05b9b2a68b39575659b1a119743c34437e59af6c3ad6a185659706a85b9b2cb8675af5ecbb14305dd956bc4dd7f65c2f69b8bd9976bccf0c68ceb2e9b86757b17b5941669bb2ed7976b5865cceae62f2050ad624d9f3658742d63))
(br 120
(br 70
(br 106
(pk 7 11 0xac81bd6b28e28e2e6b5ab2d48ac8acaee0cb1a6cba8ebc833ca381436a57b33d6b36465549050ccf2922d6b9b52ac92a2e23421a155dd756422c1bf365710d96850b5ac2cc69a8e19e15742d590d3166a385cd592920a133cd95ac957342ee2de5dccd8698cb5cd0b564196286684cf364a48a186354333c2445cd9542d595ad9d)
(pk 6 9 0x5ac524b308127244829c2d66596a037a168f86994329c950d499d19d5355910b0565a96756b58c66c5ed6b50ca133cd9))
(pk 7 14 0xd32ee2b20ceb5e694d35dc5842f6ac946859b20525431ec5ad0b33cb50b786a4d351c565771591a12deb59471ecd1032d0b5cc9f0bfab20d0b3aac9495ac0d932cd351c1a95aca39b2564a4812a6c902292be8d4a8e061c6f5ac34d47364a48ce865b52acb2a1a82857917932aac8c22f2292be85e4a197355cb7ab217934d471dd0b3547d))
(br 119
(pk 7 11 0x1790a68faac8525372dc5dcac8ac8a49591a4ab5ac4dc0fa3495629669a8e6880fabe824c7d1e50b05a9a6a385ccab05089218d18d08b67449184ab5ac0f269a8e17358c234c142d59055c7d5cc2c65647d5dc09114246b3a1a107bb2a8a9560c72eeac865563684b71f56b524d5)
(pk 7 12 0xa185bae62865cd492ed6b05b973286acb360b72e6ac8b997ebb808133628e3191a5084dd6b58cb6808b5648366d4333c2ca0e6d7ac611a50c5fccda8e1af0d10408facdade3d9731af0102378f6d7b2eb1aee5196e6c826eb5ac619d5ac65cc385daeeb9835ecbad6b196e0c6ab28797350cd5)))))
(br 108
(br 123
(pk 7 10 0x5b8abaca166346bf8478598b727cf3069aae67b360d373c3cd9d2fe16ea68d78db0c13cc16a3a9a6ab83043c6cb96ed7ac6bb8bf8675772fed18284cf05099e3c833dd73cd7b0dfb160932d59f2f61262d423c679663a86791669a8e1a62ee66c9b99e1632dc26ebd83ccb71bccf6bc31c16cb30b511a6986997e16667b3e16a2cc2ccdb19e05996e5b5630cf34cbf5fd6b)
(br 121
(pk 6 7 0x16b0de458458459965a86d86d89764c2a68f84a83791a679166088f84c88f91a274274a73040955fd6b02651f2540952351f22d472d4d3)
(pk 7 11 0x5f85f830e8f8fa63a162ae0fa31d5327c15928c9516b234cf0b316e17eab85fc54d1f0cf0cf54c8b2cd4b0342bd8d55ad9306789342dab17117b216bb8cb86857b32ed7ad6b19760cf5ac4e40ce2d62f68f8fa6a92a06f47c0fa3a91e4e81bc4d08f0730ce3a8fa4c96613209919730e37afeb580bcb3e47819cb31bc7d3541349951cb534ce7)))
(br 110
(pk 7 11 0x326d0ab218233c272ab84994e5f9a62ee65c66c33a50b021e60fa1971a58b34c2ed4355d5901f5af5dc286284850d30fa2857706796e1a50face943204509aab5a927b861cb1ad607d6845242fe3eab2cb9ab15750c1f5632ece7)
(br 106
(br 62
(br 164
(pk 7 11 0x79a3e2ee778bbb622f65dcb184c9b619776cbd8cdb0e0d3176469e10d3705776859d19b06db3abbafe17658cbe8cdaf6336bf8d08e08f36757756429c32e73b0e1761ce5a8559ee47831c7b856cb534dc105bb2e1e334cf76bc16e16539c3c96a2895903c261d6531c916859d3bd6b)
(pk 7 11 0x8f83dc9d28431c31d7105b8bb59417755cef027cbb694e75c4b50778d21a6d093a3c82f62feb29ce59854d9731c08758c4f9ce5d932bc8c987b8779a6bf822ce717717d04ea8e47865c5fd9f5f51f39cd32cc23e4e96e15623e858b18559a67b865d770699932ac64c6bd632dd6b3bcc708fa162d67b8698bbac627ce72ed59))
(br 74
(pk 7 10 0x16308b2ec51c0de598d2698778755a10bb50d571530d33cd1f08b06856b58cbb03488b2ccd339dcd0abb161635941e6608cd9a534d8b5dc35e3586a48d65d7f675590bb85d9a67381a68faee7b866cd31e60bbbb2cb9e2ac8234d797e1e234c35ebd9433dccf5ad49)
(br 14
(pk 6 8 0x32ebb9650609b61cea3932bc831c5a9421762d48d042cbf20410a5f9322856b5242fc6083048d2641ce698cb9ee1ee1a6469320a723e4e9822c86386388b3c42c6cb858d975acf728559)
(pk 7 12 0x264292488ba274551653422ca3480b352cd31ee37ab216aa483b8b32962ec2d43a9ee4c91a28e28ebb84caca11a1eea3b42039cbb235a105db821ee2edd917b0913bda15ad49091066dc12445d01ce40b7a698799822fe7b8bb8cdafee093a0a1845ac6739760bc996de9a60aa1024e9ee46ab22c860833cc13dc1e2599162921433dc634bc916ac93a1e218250cf7234a1))))
(pk 7 11 0x1165ac9909caca5ac47cad834c34d655e48d2645f44c85ac8d16d0b2af2469327b813a46aae045a8e46a3e156272abb3608d1e435aa3a3e659a6798234db177042ca3235591772721932355918ccf0674cf19736c8d0255a11b6bba7214614b58cdb1a60b5892679162fe4aab2b2855c5656b0cf08b64d47284cb3bcc1))))))))
(br 102
(br 119
(br 172
(br 96
(br 171
(pk 7 10 0x16f57c8f2d634a5e45e411630c8f62d850ce9e61935ad3704cdc166c1aa3824eb36ce82d6c2b3650b16ff8be19d30acd857cf351c684b2879879a66cda9633ab78af8ce816b804f37058566d3765c09f09f2859b1770b909f1771a48f2745dc51dd11c90650ba19b52c6970601285856f57d)
(pk 7 10 0x1471470c30618a594e2a88d284d516b16b16348c8b0b1aee2d6459869b95e14b27c52c9d011662a6e468469432e4af06d8c304fafa5ca722eea583cc2ec9f22c4cc266e0b3a61a6e50ae61721a10cbb16c6b9a6756f0a752c17d18c64c8b61405922cd5675470d28b5b1ae6865dc16743cd4b0b5b0a1a77358d08b675634dd65))
(br 206
(br 177
(pk 7 11 0x491aae6a9222432a618f4830da76a4d528430c2bc5f9920bba925cd6f0b718632acba6e44842cc90d50cf73cbf022d37286d7865da70349e23b219731da9355af654c3284550249221e236c195174f130ca131430c2dc52cb9843cc369ca135408b5cd0b19e1776a4c33c43a2bb832eb9b4e5dd395bc15ed48619772ec2ee1776f4a169d974dc8d)
(br 105
(pk 5 6 0xe7a92538a48a493369cf1051b3628e66d971470bb9863cd972bd8b)
(br 222
(pk 7 11 0x50d0f0c32666393a04ccc309f18665b2e2662ee2ea924e818eb5bbe306a595e7885d99505ba660bb98655c8f1a43cca165c0bb91e34879942cbb821862d632e17365c7d5dda92bc3cc16e30c2bcd54cd6b0cb99e1860c333cd55ad5722d37)
(pk 7 11 0x18648da91f45bc5bd2318627209b3552309cb5261830cc714b354f35dc4dc1e6479aaa3852cf127ca10c3061aee16e30d6f0b722c8f2242de55c8f14718b52d8118b0af23c28eabb022f86182ec458d25089b99263851c9195e26e4d8c18538bf48d7752466c4cc36c69524224cb0c905b8bb93e3e9123ccaf0d50c942c324f30a736c43c22c43d774dc2de9990f1574dc2730ca165c9d))))
(br 184
(pk 5 8 0x39a18ade88902e5a10a1172bc8fa05c95e468a19420cbb9ed09bd55dcd3543154d)
(br 63
(pk 6 9 0x69604a11b619e30a17736c4fae65c8266d7b0a7881972bc9f1f47047047d157163285857257d5345bcb18e0afe61419e19ecbb9230abbaae0f339e4f8db5cd39)
(br 52
(pk 7 10 0x17b0a3afaab8a48c089cb7ae693a1861c13523ea9a0c6adee68caaae9c8216635cd19466c108594f323c6556b1f4d52bc2f2654d48fa1372926ab9ab182faab8aba6ec282e5811c11c10c331c7d0b9163285855f54d09f1b632a15e0a15f4c312d97061b2a0678be98650b2ec2aae9c8194c294207d30c0c374d7d34d570bea9a19e57c62d4755c18619657942a4b2e05784ddbd285c1654c68578de879a665098b6156b355c9)
(pk 5 9 0x32e4f9729c81f4b93545358113932c224a68de8b7b829caae14335549))))))
(br 177
(br 164
(pk 7 12 0x5483d26394213a33a354a12c23921e250db12c300b2a6185785199e2b615f5ddab30d2301774dd9d1a24697614257c1aa6747d80428d6130cdb1a42ca5b8c317334e6a80bf675af5dc61d5f0cf5ad6f68409b48d9d16f29a0af26c6d8b70db2a59d1f46c4e8aca15e2b6bf85a9a636cd504eb02594af83e84eac230e43c63b3a1aa07d3559d6c59530cc9)
(pk 7 10 0x15f192b2830e5f5795dc6042ca60b62af9b615e1ab57c35657aeed4a46035ed4ade64b2a0c308597642abeb9a861b63026157d08596e1426198e1aa09196e14b1f4db5cda92e40509725f4142b99aad48fa30cc953448c57ccb0bb0bb42c6d85d99530d7305cb421876855b59539))
(br 187
(br 87
(br 121
(pk 6 7 0x5085bc8f5ad490674c92854d03a83a992478b789f284b50b5a9a192a58b8852cc9675470c90648fee48a68648fec3afa0bcb5ea381c8c90c923d495bc7d)
(pk 7 10 0x1a6a3af21a148d491471495bc5e5712dc5349c832ee9ad648c20da15240cbba6a4ad6083525a1774c310b14948c42ca48a13242d63254d0d589bb3a91a926197e17151c5854d06a8649866986a86ab16136648b08478bda1664a8e91b3a19252d730362b78b79926856b30c2d650ae62fa13e9b94713968523525a9))
(br 105
(pk 7 11 0x13914b272be89c9610272c2ba647830c7d5e57d0ceaca0db5f57915b53414e648b0ad239ebca8e16530c14eb29b69c8d2ab8355a117d1aa14e356b0b3a6482ca3557d6840a923d4d04396a6a9923b829a649862fc17d13a24678c026194611e186a69521a96accb8b59ab0e7b56b0832e6a4c927418c913559d17d5e4a71a549)
(br 96
(pk 4 5 0xbe868a8eab82ca61a725d8214db0bb29d4b)
(br 78
(pk 7 11 0xc9030ed4942a5ae6051a8ec983250b05da726dae6ab829a649421b6324685796145acc18a5a46cea920bb12310e6d8d229619d0beaf2a59b6ab86a82db3aa4b422961735a54d14729a2aeb4b3a0c73cc42aa6ae6d486a8539b633a306a6976a49923e836d3909191e1126148d17e05db824785a54d0bf0bf5a459674c952407b5245342aec2a7214d74cb582ed5f36c56d23526011a41aaa4853549184c9284c3)
(pk 6 9 0xa68a682faab86d8c343c8f4e419d28c8914216f225a15256504f9b6073224c30619422462d6619366399219217214d2e4a336d4b)))))
(pk 6 8 0x33a60c336ababe0f15acb78af8584b95ac57db15cc0cdb165c8698c13255f55d430788112e8b3ab0b0e0d2af8c383259d3c461d615ad49))))
(br 121
(br 187
(br 105
(br 104
(pk 6 10 0x11a5244780fa2662fab25247f1692920fe5b91a17d5341723eb4a47a3e16a09191a34851c690e25e97e16e2d21e2a491a16a694c38a49475948f47ca30b711e29254c5b051d1f62c5ad531a4a9)
(br 77
(pk 7 10 0x11e2f42be17d0e4bd66d490548eea68a983254919d604bd2d46745c4bc99d2a45846a85e8579aa28992057b5254a9a15e9c823c5790212356dd115f11f11ea68d55f423c578c9585491f417e2b2e88bfafaa485a89c97e23cbd023d7d37aa68ac83b9921925aaa68f84085a8aca724782054d0ab3557d2bd33)
(pk 7 9 0x5b8af18611f274a98489863b8524b712223e069274af2a47d069034b3a19d30ca324411a578a48ce9aa3089c88f1392bcb52041235ac691021022b647afa29a16abfaa65497e11e29ac095708129a8f847c812d42c25351f0b297a0b0b4aa38d4a9a8f91e0815e4316bca8e5844cd39022afa2f6b08be95217b58481534af1f4b9)))
(br 87
(pk 7 11 0x4e50b284204388b91425a807d684752e46743aa9219d0ea9984689d1f49b03e8998c5ad650ab20a13243057d2d2a3a166a88f84096b1f4b6814d1f48d62ca905ed4d584b70b52961865485a85bc832750b2cc52cb78c68b5ade29648cb591abd80c65ad4d66cb98a6b0e859422c251c2c2c08a696118b5ac7d55c999366c83e8548b5ada0ee47c6745845f4a95256b1616057b2ac3164f8192549421611dc62ca91f57b274dd)
(br 96
(pk 5 6 0x2cc4e42dca58a38a39523f9a25183f83fb3a13e2fd5716d47d33)
(pk 7 10 0x5986185494d36c524a59a2518a6850a9207f284c901ac9f0a90fe47abea598e0b6a9268885ade216b285aca117915f524d116f14d42c29ad5abe238535ab13942d6531c0c72a49f0b314d31d5f52c6709f047942638558b305baf61395bd0b28c13e6c8b72162de61c4e57917952c30ea594d6ad5f31c7d04798e2de0c7365372dc1565b8ce95918129a6497ebd8cd87f0bd2fd0b4cc9d))))
(br 182
(pk 7 11 0x186186cb96f03259747c55d7f34c2feb5810ec8a3e649820409362b25c99e186688ac88fad62de60a6619e064936d5abe13634557061abe54d1f34c0cf5bdad0dfaaeb888595719d3c55906fd876744ccc3a3eb595ea18bf99f3061ab69c5a46c8f19b16041b64faaec5abe0b930462ccb860c3c5975fd9d66d59069afe1571a6bf95f62d5352c0bf8af1a4f15ac2ded08d357c2bc3c56b0855659d1870c395e47d6b58549)
(br 105
(pk 7 11 0x1a4d50a399211e11e559a2ce8354bc9a119411e3549b1f48108fb9a0ab8aa6ab0a06970415eab8b2916c28ea15e53447c47c47c8f25c0c5b4a8f91e559aa3e97217218201fc396747d2f49b0e08ab826cbd65cd29e2ce85c982518ce828ece8fabf85c8c5885b3e688b4851d8b59c8f47cab24455c6742f4354af115af10b19d3559f0c5aa68f8ce8858d557c19d55d5347c8b032e57b3a42d4d0af4e41c3204691566a8fa0c10d28f8bd30c9d)
(br 96
(pk 7 12 0x11f0630637044527c2bcd505081972145926c5acbe8258614690e5972855733c01caae329421723a95e16e32e2ac693748b04588fa664d80cf22d5750c54d332842868f831639aae4cca115713e4e9ba6181942dd3727c316d08a1899956ce88f82ad1f6a42ad9d1a49111f2e4d1)
(br 87
(pk 7 11 0x16f18667a920850fabd827c9d1aa99a3e055d9d284a3a161951f46bc6759755d43065ca4bbebd9e230a2726e8a18ab2e26aafade8c594717917367c0cdaf62f661942679e22ae2ae336cb93ec5a861472743c45bd4716f0f12de2de2db36679428585c8dd2ddcf)
(br 78
(pk 7 10 0xb750c55d0b06da3e2fc1aa8fa664d8ab8a1a6628617d50d3347cc302fa8fa6655d430b30ceb86b5a16cf82cc8f2161aa17a3f9430c717e858be09c98e348639aa166a1827cb30bf4cd0b62c2f46d8bf0a9a3e2f65fa664d8638ab86055f42c18eaf8e21395bc534cbaaee48d2302558b7827d3350c13eab96f42d9d30dcf)
(pk 6 10 0xb730c0cb9aa61aae4d8ab8328b89724d837406a6a937065cd526daf2855730ccf0be98619d54d5747c2f62e4284c30e19aacb88f861aaebea861575cc70ca142d9f)))))))
(br 177
(br 103
(pk 7 11 0x42cc1a465ac28cbeab60a365c57d4b19d3522166ca86b88134a10d918e11a5796614d48d5b18116d3657114d10f50c6bd4905081d45d26c579436bd5910b05257b284bd057af659a46ce98610b28c28634c4d1435b4b3149139794e69420c0b2e37ad3ab229a0af6857b2da9185bdaf16f5244dd8129ab5b3a29aad808d2f450c69d972855967433aacb020579361aa534535ab137674a1234d95c48b)
(br 97
(pk 7 10 0x15f16b2fc57c5644e97e5e85f95e19515f2b691a921956755934428664850ca1153675590adb0a2be2be91b5611e30aaf8afb5e2f6ceb2aa49aa2926542fd53050abe21e2e261c5bd8b57c9717721657a462160ee2244e936648605cd0cab52734a6ae22865dd9d564d9)
(pk 6 10 0x15915f34c524af8c71591772b6a4826c15ebb9763ea7269a462862fa1421423e8af48d3942c1231f49b047a4642cd332417a6982923e86394961d5f48c0cb2bc33ab597e0bfae6ceab2a694342cd5)))
(br 172
(br 105
(br 206
(pk 7 12 0x13a29a6888f867834956a5899a72d482ad1f22c2725e97e23e11a244a70df91a0bb8d28f9563247d0af0bb88f47c2354d2acd10bf1662ac21623e5984395e6a88f9563e9020d083e8d11a54b11f19e23ed4a862e9392f5cb1772f2a489c8a68c942c5dc70caf30c32a53855d3902c9662e92214b47c8133d97)
(pk 6 9 0x678c68a694951c38abc98d5fc54c34e4687d3551f14d14b30a17f1f4d547c34a6aa92fa89c851d4923c51ccf1772a62a6a182ee478fa6aa3f059560692342fee68fa53571))
(br 87
(pk 7 9 0x50c50cab35417b2acd552423ea18674cf19d5b4a1a963025f450ca6833d430c35344977d7b6f448ca38345472ac52c6a860ddf4e49f0a309f2da9189193942cc716718e2ae32e9c93e19d534197234bb4e57730c10b28483038966272166918c646833a1661cb2e2de2191a61891848d395bc66c8f98117165c77d495ec8b33dcf)
(pk 7 9 0x27d3714d5ec1aa4389f10b04faa64d98e0c759cc34cc47c5b4c71970a4b3ebd99ea5827c5f4ab5ec13699a162721766a82acd526dcf06148599f5dd3309b43c08b674658b235261450d9d1a4302e68a18468c565d9d365cf30c9d)))
(br 182
(pk 7 10 0x192698b4861c57ad66c857cb59762e22ceb595e67847c6848f8ba64835664aa6b497934d431b10cf0a981363eaa6d48ba6999217f58411e6985fdab2ee57992356112d08abac20d35dd9d5a52352c2c2674af8584ce95ec1a4632e2c2c3832e69bbe30ece834cc9585ad5ad49)
(br 105
(br 100
(pk 6 10 0x534b08cb94d6742f48fbb2028e3e99d2248f5341dc539aaa482f48f85e8815249b56c0faa38ce8ba1021491f4a7355a9)
(pk 7 10 0x33a51c55d390518679120c32fc9d1a42ac2ac7d2054911f19d534a382faa3a3e08153491b3aa48c22d2246a48b594733c1a451d1f2ac4e45249cb3a0b0a8e28e0d291a921362b691a723f8fa5eafe0c533c1aa91a9224633a15b48d491a45c97aa586a86aa161495acc314b16151da9011a59b0aa48314ab2044e5a11c4af))
(pk 6 9 0x17e858b7a1e0b314d30d5f2161562962cc29ad5986af89ca163398e0afa92348c90478f6324d9274204675830a49662929198627212330cd931430c0ce8d2b4ad6a694742caf)))))))
(br 97
(br 172
(br 120
(br 206
(br 177
(pk 6 10 0x33c43c7d18ac482bcd50c533cef4dc216b78a98cb9392461b233e7398ac4a6ee18d38c7077a6ecaae61a72ee9b8ca9533065dc1832a6f4b2ade873d832a66581466798a0cb28c53431cd5284ef69d9718d50daf)
(br 105
(pk 6 9 0x5dc77869d4d03646108d2bd8d0d3b1a17a2bcd150d6767c5dc13a3caf218b336e7b422ee19213973caf684bc8ea0c533c5f83b8c72bc27450c1f5392f45f6fc18a4e848d4d1bf4e4af59d57)
(br 186
(pk 5 7 0x4dcef19b0cf26d430a1b4232a286cd81464db3687b2eab8cb866ccf3bc3a2bb90b52442c65cc54e56f)
(br 222
(pk 6 9 0x2fd7306a9deb58a1ace05d0ef1e4c503bc1d2843bc32c8d1e42165f8ef1a4d509f09f189104691426c93a2d659c59d79173067cbd26d6b65c2d65dc459de2f460c36577234af054c413641774dcd53bc365432750f)
(pk 7 8 0xbb0459de1de3ca6662813e51aae1837345bc7b4cc5dc65d4343cd9048cbb55c4dc1654343c3bc6587793e11e27cbb0ab12611e27d9722d333543bc166468b38dea18678b983148d33d395bc336336918df99b65d4d2862de59c2345dc7d2ed3955caf)))))
(br 184
(pk 6 9 0xd4942778fa0d922c55d79315371cd0f35cc0d3695cd55d4303523eb9acb85ed972aea1aea11a142a18314d355d4d)
(pk 7 11 0x2dea4b522fa5d42c6cbb121896bd950738ba868a86a4b2e08d5256f05bd49625e56a47d06793762428c2f6e399e2eaaba860d91430d1525636248d09b843c9b50cd9274175605971391975d5a91830bb046b5ea4ade0ef74cc58a6828d0f6f45d16b2de2a6abb5ecbb123eb9a15750c306c4a92b68d28d7a9254c524738a49a69984ccd30bb266a198105e4af139615cf5cd671390d50cf5d5495bcab)))
(br 115
(br 155
(pk 7 10 0xcf5dd97033ecb9bf26c2fc23c57e0165c0932fdbd6fcc522d570b18308cf8e65f8125770cfaee399392bcc54cc092cb8cf03994211633cef55c3bd3330433c346594a13bc3045cd3957c16ebb84e98d3bd330254c55dc6782848d19e34e0ee5c98a778678314ef19c171314ef67d5f58cbb)
(br 169
(pk 4 6 0x43c73c47c47daf11f34d0f50c6bcbb8628d347d33)
(br 190
(pk 6 9 0xdea19a216e6e84e8312b493a6e9760b92645dcab1a733e4a81124d847c612e447c9c9563e8558890b9264952f4d3034d8559c19e5786a58d57c0d357d970cf66d5750cc1)
(br 197
(pk 7 12 0x34c34c5ed751825c84ccc12ea0d343c43d5f5acbd899812e60abe5d86ca1e26619b6750f5ada727411f0af5ecc52ec2f6318b38bb9671e4c534c5ec4681a747c3bd7b2ac69d9d2ec0ef2ac9934cc519d3649d17b062aea39855d7515f58c9703bcc55c458c952ec314b88b8b9a18d1a76845d0afb3edf9671a708f6349986145d5cda9254d32e54d)
(pk 6 9 0x69857d8d3040d3704cf8fa2c61a65598a08d305854e457c2868fa660ba27431a25c952350f06a40ba3b9427782545d47cc52ec614615cd0c29b230a0c5615736a49534d4d)))))
(br 119
(br 96
(pk 7 10 0x4cccbafac285c865cd3274578ab96f15f2ec19d66d6f0d2abeab99e50b160d0abe342cd879afaaba8605d8d5285730a108d2ec5dc5acc733c18b255cd011ad2942678284469166ab3ab7aca13e1421422e850946678678d1942b583986a82849533c8b1a32ed5f55d37)
(br 106
(pk 7 14 0xbb97155c3cd6f13719726ebba1e2461731bf6753316f48c610930c49735ad331a119d5bd231570cbad65dd635947d09996324c55819e458b8aeab580bab2e6259d7b5bd065d7509d85184a117415f1cd5709303cb0a508b4899899b06316cfb823eae6a6858d9d1331561af675632844e858d9516308b2c6b58ee3ea9263815ecb8bb98ab98cb8d099d62d570cdaaea18674a71561977257d524d3)
(pk 7 11 0x2e250886047942bb93a05593aa48a197213355c2be4985a59d2bd4d62c65c197535c90aba9ab88fa0c2aaea692abe9a60af8b8942c58b9ade13a2eeba8285755c5372ec24c1161e49513a2bd8b34cc50a1afa4dc164b18af858d5f2e42beab833ac69b92612a0955dc6d02ac9baea5a5771f4af2ec2bc22c578b19320d25c82dc930912bc0baa6e3c926132534af81c271f4c7031d9f24c12aab8cb8ce9262ee57a9ac58625c91432557d34cd1)))
(br 105
(pk 7 10 0x17359c2922e4cf6bc62c9c8bca92af8c297b16b2f6a4865c65d1f50d5317b0b90bba3ecea9a04a9726782f49532eafa72c58cb8cb865c9514d2e5a547c3045e45dd1f19b65dbd6bd7d55c55caf8324af0c2aee8fafa19e57c55caf8e65ed8b17b19717955c8fafa19e1a28fb4ea1b3e0af5dc66cc5aae2ae2f4292bd95ed78bb857a86cf832ea9b7a28654da747d33)
(br 108
(br 186
(pk 6 8 0xbd17b08f0b927daf4cc08b3554314328450c42ca19377049d6744dc355430734b71f4b91330ce8fa5b89995750ca15c41e40b71ccdd28447c284c9274c1)
(pk 7 13 0x13a1a29bade1721af57d430679162be4da6eab82dd6f0d3a86d785ba6e998998afaae1365c8a1833d4322c27c45a666a85b885a721371af38637ade9998e1c309c96e9bade17b32a12ad097970c13942cc706f2be4b94259d5709b0de09f55d9b16f4dd3327403e8d56955709f50d8b19b5bcaf73c14367c8f8cb8b5b3e2a68f885c2e5096755c22ca1850cd526ecf86a8a99436bd1f4cdbd))
(pk 7 10 0x558285af3543555750c292858ab82beab8e62eaa4a166a98e23e19e4cc12a27d5757d37015eb5a3e99854c97067b9a45aaea1815eb99375bc67c2dd6f1432bc2d2a1a3e99826d37027c9b4dc15e53a866a88f8c91431424a93aab9ba0b74dc0976bd1f05e84b94e6a8b955d43344c1))))))
(br 182
(br 164
(pk 7 10 0x1a278a861876fd571bf5dc16a778d886893216f2c6d38d203bc8f7048fba2c398e1921a9136c4a86246c39e2af81953459d3bc33e6a4ceb0e0ef15eceb0605a9cec3a3eb08559830c498361d430cb91a1b130ecb97a06a5976547d32461cc183e66547d61d976259d3c56b)
(br 161
(br 120
(pk 7 9 0x10f54c5c409755c4761d5f15f68461c1b2b7aa60d321eab8c3823cd3624d957cc90c516f33a5e8c497155c31426457dab2f45e4b3aae698b78c698757c16122c7d18755d89345230b897b30edf98d17533ad08cf880d8d0af585870c18e0b1a1bf75d6161d9d6256b)
(pk 7 9 0x2ae047cc934cb957c34d531330dfb0e2beb99a6b583442356b584b78688b095f2e448c216b096f2acaf5cc10f5bd5f55cef10f0f60b961d8b03450f1952bd875845ac58c26d8b2ec362b1887b163dabe0cd96b34d0f54ce7))
(pk 5 6 0xdfaae07d1ba4d8ab8644d347c75324336ab839d9747d6b)))
(br 119
(br 166
(pk 7 11 0x5843c47d17d05dcf174d87344604b581b6b98fad385482ecc91a93549557ded073afa0d51a43158157ccf1611a718d57cc507898a6586385d9b650856d8715b48c24c3546906a8cb9a77a4932555f05d9b6bbae601a969c93314a943c11a3163e88798ae683aad088f6a49534c0eed78e4abe5d9ce18e2ec68539594b9)
(br 164
(br 106
(pk 6 9 0x6142346252367456c4dc91b3a312246ceb563e8c48b5b5e312312d58fa30e5dc0c7624a117b1976247d0a133d6b675a918735e12327419d871f45ac15eb581a731c571f5776bc19d8767595)
(pk 7 10 0x15f0678896740c0a6e67b3ac4ad612328c24651b9a08f58448cf167414678861caf1954dc15b28c57a4678aee0752bc5489183c85b95ed0932638fa6884dc7d16f1af0f11f5232bed5861cc28d5814c551971a56b6749d02a4d105d3c42ed376747d654c9))
(pk 5 8 0x2ee0db61c48c34e5d9b69baca0b0b2a39d6b069bd21766ac1721764a834cb9315e9634e757d43)))
(br 120
(br 206
(pk 7 10 0xd78b399ea6859d4d0314d943c9baa66486254918105eda96bd430de96f6241972f4696bd4933c312c186f50f0c96bd9765426e67835287a6ec4aa6b5821e6ca9a1b29c8878cf26c15e2ee26d4967cd30bb95e0af5345253733d7b0cf2ee52433d4d42d23)
(br 173
(pk 4 7 0x36435633cd96245dd4948c5245dcbf16733d4d)
(br 184
(pk 6 9 0x2de0cf65c57ccbb029b86ad6f067adeb585d4b90770de32e1972fa3eb564db52afa863021a10685972e5877340cf22c1977350f314b9764d905f9b232e879236254d)
(pk 7 11 0x123534605890b0b0250da9091b12a48534d914d143292b591a1810c099ea4ad62929197ae68d487358b286c485bd6117d2a6d4b562be2c2a6b021955aca183556b10f325af5247d1891436a45845ad4314315f6a5a11f439ac89d10e6a9ad09723060d0b16a6821ef3abea19267386841a13650f2e54d5cc65c116c88cb9a1192039d0f2e5a1315d9312a6b022460a1ad6cb98375c03e98e6bd6b65d9552587))))
(br 169
(pk 5 7 0x47c2fa8f861cd92fa87b123166ac645831370d314d067314d926de914d21e11f534d35f55f)
(br 166
(pk 6 9 0x1a7675ab0dd5f42ec1896acd3344624c516b365611810b8a3e5d857c951711715ac0956a5a7684c534c60465d8b05bb4e1a750c69d975ad7104b8ba2be47c4bb0e352b8821e3792a31660d871af18361d7169da1364b9)
(pk 7 9 0x18960c1a76757b1331a133c2ea6a46e95ecbad619eafa6e0ceb4e316cba1e21e33a5f4b0b0e8f8755a3036dcf2ec684976346a46a5a70d31766d96b0bb1711d5255a1054a1e1f56b2e58b0689a6304352ca93a12a5e42ec5c47b0c1255a92e57d57d43)))))))
(br 92
(br 172
(br 115
(br 96
(br 70
(br 153
(pk 6 9 0x4f9265d83bd370a14e5cd0d385daae4f84dda93bc34207f5eda90d0ae6cfb4e8fa960b323ed08c5b0a09727c2fc628778a65d8779a6d492a2f63140bb284c54dc2f60a64f9761436a4b3354af)
(pk 7 11 0x34a61414b634d347c63452cc59a6f2852ccb1b62f834a4e5dd59434e1a752dc11c563469845971371a334ee884dcb713761469c9baf2d0ac60a1966b18a18a3af657857854c971a736c15e26966d486d8be34e09f69ccb15e50a9630a25c286d396e0934e4a3ace698de08f956d48a188f8bf859b3ec9a964b8cb8cf8558d3a3e2fa960d962d4734cd1))
(br 78
(pk 6 9 0x698778ba1a747c3146992a4986996e1d52ec314cb27c1475fcd302e9a6438598c527ca70124c52cc6d899865c52da75fd8534c6f13709bb1a392704a39376157f1850be8e617c734c69857645552c99)
(br 46
(br 74
(pk 6 8 0xc511f5fd4b0b318a9bb1a18b1cc37ec5a6ed08a5877a66316ec89b82ed3728419e2ab160bb4dcc5725850d3059a961d550c2cc314d952cd31bc0de2ee5d98a1a62ecef4cda9)
(pk 7 9 0x1c111f1332ddcd068a8631611f6a47f52d6d05f5657042841769bb82e682cc930499a61de99b822ce488a5877a6650b0a6a81a65385d9664987788f83bc732aca70772ce10e65858ca5afe598de4b84f8a584fa6665827c932eca113718d5941dcb1b862c626654c54d6375611264c5))
(pk 6 9 0x33c6f132057d6d22433d7b62c6306f0db2647f06795e3bc5984c9764a82546f055b860ee12a2ac796a424c6d8de2286d84b8ee1635947f264c5))))
(br 105
(br 184
(pk 7 13 0x51cbf9cd0c50c50c5184950cb11f09318a3c8c59a71476f4d91bc62c097204d95eca7234392de852c311a71431025fc3d6f475414b6f4a9c2a468c51e420452c65d53234556a4296d0b9a3e9aa18b68458cc58fa0890d3b2e62c1666c87a3792a32e754d28c50d0baa2a865da711f08965d8b3647d6a54d)
(br 228
(pk 7 11 0x21e1c17b57d17718d5fc734794c6afed3855dcd5f5391cd18a5f54d0348de0ba4081e8690d0b82188fa0628952f45e47d6942fa5e832ab5a862faa38bea9a3eb823087347d17a3140e6328778fa05d1944cc7d17c50c9982f45d65c537049104b94e34e4884b8fa35251cbd0cf266ea8c28e6847b0abe8e698526469154d5)
(br 85
(br 250
(pk 5 6 0x1bf28e12a2fe2ec7d1e42cabf96d0c69aa3caa609c8be11f70d67234326ba94d1f4f1)
(pk 7 11 0x2662cea689514d1f418a5e88901ea9a4a85e5a517d272272b48a3a9ae08fa30862826646b1a9c84a8d48fa6a8f20d12340e6469322ea272d482fea6862e68fa13329a265e509b24c20412aa69a22ca2ee52dbf2663422866a8cfa9a8f8fa2f92208d3446fca385348d2ca14764cd08ba338a18d0a9ab58302d0a9a382a3b3e3e8f21471a55358b19f31abf80f2628bac28be85d0730f26286297a2964cc3bd471f5c11860b))
(pk 7 11 0x59c59c5f66c50cb39260fa03eb26bf90f21d530a698d5fcc283083d17d087b426c864d8b0d91e6a3b0a18d69c33c6847d62c19eb38af85acbb65c7d50c99b526a843da10beb162e68f9e631a2cd850c2b4217d34f0ab2e058d5f62da10b3635d56a54d82c95))))
(br 93
(br 177
(pk 6 9 0x6c86f48d3549503f8fa0910db0579aa498923e82e82e9325098ae4829a2698a1975349b8a123434e6c8d485ec8f8d0abed49aa468d488f9b20936a575197534c51f571)
(pk 7 11 0x4e4174c506a85354b315731391aa31662a661334dc1364dcd56f56b0c50deb3e1673154d70c31611ac2a9a0932ce62827d4d2866f48d354d960caf0c29aa1433541563c98a2e89d016b7357165c314e0b06a68d1a6e21e60c60cababea18fa1aa15e0fa07769ca147cc54cd75))
(br 108
(pk 7 10 0x4d8b705ba66ba8d7947050af64d8b72bc69cb184e88d1362c61831ccb1b4e4e4b743cdb09b09b18a4a84a84da1ede859dcf02686aa8ebd9360a68a594d3547d124c52bc43c2bc5b89998a21e4cdcd5c5750d49aa3421a765da95c4284a684d92aee840861415ecb8bba66d49aa4a83e8e6aea1a91f54d5c4c558cb3)
(pk 6 9 0x2720dea185985e8ab50cd114d0468cf65d4316729650cab35415633d750ab18332c18a51ccb55c14d5c4c5196b192e07d39a1323f9964e8254bd09f1434e48d04a8a68bdaea3e9566885d57114b2acc52bcf1)))))
(br 119
(br 178
(pk 7 10 0x608c58182679e6bbaae055a461a2326ba9467b87b58b064c7d2ad75045b2e03eb4ac59566a9a614231665cc50c55e434c5a5d90f306934d97614c151c15e154d10ab0f709f156688faba8559aa1560f72acd51a20a133c1dd264db3144d16b24634269d63234c14dc14267848c8b0bb36c36c2c6c2bba4791a0f718e15762cd333c0ea2c646899304db31539)
(br 171
(pk 7 12 0xc117f09b64c2543059362d470f30c592614b5f59734c1e65787998218232607d62c8f0d7b161e41a5970f57d34d4707ba6eb59aa0ddb2ebe8eab42316d284585346a8aa50862c8b3158509d1aa0cf22d390f2b7aa6b822ea2faa696d5c4354047936a39326d82348b33c34423d8534a1a565dc126e11625d8b27cc166c3cc0db34c5707d19e79af2534316615a14e43266d8132509827985e5930cd8d217f66dc95f4d351d77)
(br 185
(pk 7 10 0x3ea9a2343523cd4d272bb8534a10a5b8226eba8699775347d0bba9a1ee4c862da95c4c50469422c62fea58de609b629a50c3829b85584dcab66d7517d18b6a41566598b7354d1f4d1055822cab234c10ab0c5286499a614e5ac29da916b22c5ac4dd7516b0ab5dda914b0a714b65cd33cc7d2bcd5)
(pk 7 9 0xbb8c5afe1e20cdb4ee49ee2ee69a8e2c613e7b82bc7d345371af266136cd8c9aee31630a18e62b36163615774dd750c50ba8fa34662b4e15f67c57c57b421472adc11f115f15ed087b83dd472adc166d8b048cbb9a64e84e94213369c2ad8b1c9274c56154d))))
(br 120
(br 105
(pk 6 9 0x7458514d5c45d56d091a722ae534cf11f2ac5c455b36468578c29a551c154ab84aa8ee285ed1f30aba8b982ac8d615390ab5357711f32a23e302fab8a1a951d751974e553)
(pk 7 11 0x11f3cc51c32cf729a0c915324c4f84f98e29a658faba8fe23e2ec58ca69964684d812631c7f062b52b88fa1e616331cefb529c97a07d2342bc54d971fc1e65792a1961475c4c530aa682843dda93141742dabb8fa16d1f42e9960c51742f291857d9f32c7d31c7f5d49f364286468598b79164a95704585d604614ab91aa684887b8534a11436a5710af2acc55d4cf))
(br 121
(br 105
(br 106
(pk 7 10 0x790795f423d850a704da8e3c8c290211f4cc9517451c5f4d4830b4a4a97a2fa28e0aa1652ada523e0d0a6abe14e22acb95e0a68aab883c9568fb522fa1a134ed497d67c08fb42c5ae22a8a68d3af208f956a6b16d2b9a17d534655570af08f594ab7047d)
(pk 7 10 0xa1b3e2be33eb98615c132eabb1611e4e46a42543c9563042725e88f9562bafa2be15ecb8f70578faab85d4beaf63520fa7ba9a8fb16bb8ab85fcc58faba8c10c152c182c58d28d2b162fad7ace9caca1472f42ae5e99e2ae0c155daf0cf52d7f0cbafa0beaaec5a8616d32ebb8b49a762d3347d53))
(pk 7 10 0x55c534ba80be67aae60b163361c123e3e9aa57899833d5723e13e0fa6ab3e7b85c47d2bc5505184e9827b84ccc114d0bea3ea18b2b0a7b9aa14762c15ea38a9a3e19ec9aae29a51c354cda864dcf70a9a3e1af0d525d8b2bd333649b0f715e18212a1f5a5069d7b2dea393776d650b798e29a51cf708f9821827b9a22ca272b78b79334dcd95dcb7))
(br 106
(pk 7 12 0x65d1f34c6940d33264580f262b4a4795630a079694c291e344c159448cbd83046149b23cd355d470db26619318c2bc62d652ad2306c8c136d974dc0db34d1f0ab61461447dcd18d30abf82bc6951f2ac6a57162c8d1a508fb16d085f415eb5956b9b8232e3145cc47cab34da91f54d0e28af2345f42e8c170434a5e45ccabb8223e23eb9869aa70ab923e8b982851f0bb2bda931543)
(br 108
(pk 7 11 0x315530bb85bae6cb85ccc55349f05b48f1a95349b93613926e4d8bf98d29a69b923485dd9716353448d4319f51c29abb8a193ee489c99b54c32e4fa6e3f8bf9a11a55dca98286d790209a3a9cd5d4316628b1862b16e6a9ab882ccb705788f1d49f0b70cf134850b71c118a4f93a13e11e27c2ca9c9b63780b650d9b27cd1234c1)
(pk 6 9 0x14d28e65c352a6860a8e037ae650a6e3161753053765cc5067b165945dc6085dc8f265c10bfaca30a31662aae9c8ab977534d32da0cd9360c166d8b19b54d5709f06dd8b5cd5347d43)))))))
(br 115
(br 166
(br 228
(pk 6 9 0x9b1850308e64a8c28d26985d8b08684556a45f46934c7d0605a969c04d34c755c41a10616050f34c9931421ec8850c8f92a2c21a765da91f41976a47d2a41431cc753157107d1af07d50da7684d9)
(pk 7 10 0x59d8b04992a18b65c6f61da11911770f2912cb8deb883aac5b0218769cc5b4216e0db1343426992a2d6bd8dec8bd21831672fa69da161d390a19b2024dab57cb58d219e19769c1f55f21da134c744cb85ad8b34e11f57dd1685870d3a8631611234d530b98218c51bd0f69d975c5a9))
(br 169
(pk 6 8 0x6a591166cba3e9981aad48d49796c54b1830d5b2269a72be8305970d957c60c60d5f43c2f21361a97649357d4b34cdb)
(pk 7 11 0x778d90d68ecb62c58c08cbb52d387898b1d5352d3b421a162cc28c590a9aa30ad8b521a930478db15e57d57c3bc2ed1f06796621e0c536c36dcf2ec9905e5d53421aabe9763185e43d8d16841aa5d82ecd514b12a69a3ebe92e0c5b62e48d58d3b2e069afad581edaf65c89175272d0b5234e61c6b5f50d8b4e52da15e47d57d43)))
(br 119
(pk 6 9 0x57d232722e248c5355f5cc48c2fa91b621a95f54d0b713714d1dd5f452d37284db5cd7715f06daee1a6126a6abe48d733546845f45f5b15e43142eca10bb0d08aaeab16a6869d790c38c39770db69d5b315a14e565)
(br 120
(pk 7 9 0x1ec1962b669a96918132459962466c8be847c9915f23eb8926356919a6a9832a57c8f84c91f6ad5334cc9052da93143144897a1396acb582854d56c48ca6ae2468a586ca9abb85482dad5a46468b0834dab4e4584c925432ec08b0a965357154ccf)
(pk 7 10 0x2462ee087b2ea69435ac59d2333c0b2b9a102594bbb2ed3a9a50cb705fcbb8bfacad38c3aa6a696d2866d86d8d318b32236268447d917e42e6d39536a54d08796b32c1a64a89b33c59c698b293691af6057b0e47d6b50cd5)))))
(br 120
(br 206
(br 94
(br 161
(pk 7 9 0x1a22466a86c86352334c8d0d90d94e4e70c6a461aa7989c9ceb484584593614e1a83d8d5314124124d51831df0abb5e9cb123492a0d522c18a4589236470c59c5ac66d8d22daf1a48d03cd89306ef8ab84d88b23460cab9aa91860ce716322d39244cf)
(pk 7 13 0x8b33c6f4d91aa16f2cc66c4088d3641ce6c8b789b33c495b46983cc691aa19e30673892073b86248c18306e189262b120629ce24ada01bcb339c4918306cb06738f36243140628fa599ce248344e72656d73c9f0d31c31252352c33c7b89f1230b339c2464899e2465acd93153706f57f2ee6c8488b192a67860c60d9733c58ce73145dc6fd5719719758d6734d39))
(br 70
(br 108
(pk 6 12 0x1bc1a477624cb0a71766985fca499685829677c55ca5b86919964f8b18d302711618358c58c1021c83509504aafeb18923eb7a39832eab9632053917714b60c9f2ece704fa3e286538518b590b16750c8b284cf)
(br 106
(pk 7 11 0x6799634827ccb26423e3c852c296408c193e7389218a3c8fa0b334c52ccb264230cba9614b3149103b821966679420a18e65d824c9f286628176a598a488a11f429669865ccf50c2865d865ca1892628fa3c885850a462162de91b9e30a32e9b8cba960f765d431bc2465d8de8622d21af65dbd1247d1a5a903499e13204ab1aa18f2f68a58a18b99435ac59cb794348cf71370cfb1291ac62485bccf2162c631a50d670cf5bd2373c8b)
(pk 5 8 0x73822c22d3939c0de1345bc8b4e4cf1e43062ee18370d7f6f54b09cb521974dd9558c1dc28c8b33c49)))
(br 78
(pk 7 11 0x6c8a68739de3aaa19aa2161431dc26c30832d0b1cd65c271f44c8bf8c2b52349aa2a88585989f069a9659c27c324775fd4d0658598a23e9326c842c7783cc3b966378d206fd235247710424603a1a659c2d1bc6925419664834d4b1671975fd4d3cc2c64dc1a4776f5a91950310820f31048f1dcd91f4d56240309aa37a9a1ce9c8154d5284c5)
(br 62
(br 106
(pk 7 11 0xb3b1226e2ce176bbb120bbb12a5b0608b1a63bd4b1671cd37acba9a30bae3522d634291a6eca812342dc37d41bd09b70d79079b7ac1b123ea3863cdbd65d4b19718a9b87781c326d4b755891b71e610e27dc3026d4b70dbd65d4d5fc5dc2e64fb2e0e1b2ede848cc71bd3149153455c3dd9750d69)
(pk 7 11 0x27c490721162722feb186a57f04fb2eb4a96249027388599213e0e710b48c3924428c9934424c8589193e27252ce709f2fe13e26e52ce71257104927214d42c9f284073204e704905da72858204493149f2545b4698e1a1616d27c85bda2962164f94606fd4b75426c9bbea0ea936c1a9ac496d5fc62595264d9))
(pk 6 8 0x1bc7393214342c2c64d83ba169c99e10b33c4c9a215619b52c284f708b4e4cf12316353411667a72858858458911632053939cc5)))))
(br 184
(pk 7 13 0x738e8b4a5e8e391f19750cc514305ed476a40e751da91f4c50e709a3363062fe629ce3e97ae68348195cd0e6892629020923aa628a1865d431a1754e714314eb983c98ad4814351da91476f4a10f2049254d90d2e691a34a2fede8694cdb7a21660c2862f6408df8cb36449235a173417b39dbf26e0ee19747c52cbd9cebfa8e16965d436a47d35422c39c694694d51f4a11830e19b2cb9a12354d)
(br 239
(br 74
(pk 7 9 0x2ae1a3624302d1b16bf85bc246c4afe6ca722d6312bfa6e0e7124624d91462f647ccf50c17752c31a5ed4318b286a59aa73b521a23026c81c42499e19e0e71f50b3442348a8bdb7a6cb12286352858469957d4125d935549)
(br 85
(pk 6 9 0x2861e61a91e6c4afea5860d4b286e3817b5e57f52d810234cf50d1f0c91a217ab6829629ac48722f4d119516f01c849625cd234d51f549)
(br 52
(pk 7 11 0xde811ab5b7acb846b2a0bbb5e2961ceabb465bd897941635ad970d79e5625951f413a45589052cd90d139d890519b23545088d7f47d6a42f46042726c8d52358d1af0799b24e833d231de46b120b336422c8d08d0cf50c6bd8922a5e89a32e5fcc08bf848d9b5d5a90bd1a2352306d78abb162c60f36bc46b3ecbbae0c1a9ac5afec48fae6852cd909f2341bd6254b0deb06635432f56d)
(pk 6 8 0x50c1ce234c51750e750c598c098a5e99e0e71f439cbd0738fa1ce5ea8668852d7f18a14242ca30b5b5e0a15bd9b0bd52cf3179175312a4a461ce2d659ccf50cd9))))
(br 250
(br 62
(pk 7 9 0xc4a464f84f93a0cb27c26c5fc7931c9909f0e7264d10c4afe16f5fc50d6d264c90bb93214b2debf850c7917f7557916f34a6554935409426429291872489a2558355a1045a6e2d6a1b121a60d31c431c49364694d552495)
(pk 6 10 0x32c28ca10a19ce27214214224b126792a29622c11f0a491659b8e34850d8d022d4774422d49614790a18e7292458924a9aa14d6146244c823ebf891b0a3492a6a8798ab98926ec28312bf8de1d134c1bd89614953649d))
(pk 6 8 0x2726988584e47934c5349c9ce6284e99217a534d114b18551c5bd0b0bd1472dea481248d535a5046b1a5a451d2350cd5)))))
(br 115
(br 155
(pk 6 10 0x2e62d65dd330d506f0e62496604319eb18c536432ecf97f0c49b21975fc7d0dd18a17ac48f6b182dce098a16e46a662e635216e19d6f4b28fac482cd976bd630375bd6bd335acbb)
(br 190
(pk 7 12 0x7353913922423c9934c60834d4b0bd5dc1f42545eb7acf8a185e84a8bd19cd3182559a20952ec2dc2dca122a0b7224c12acdd09d1420ef1e49f14b5946542165daf6085976bd92a1e659c4cd772ac55c60d435d459c3bd4b0b3b06a1b7aef85080924d8f31f46949f0610698c24aaf64c82fc9d0a5b520b1b12cf9a91cdbd04e90230ac48c2850b7ae0af634b9207d734508a39732f2d2ae228612a5e87990b09550c6d304d5)
(br 197
(br 85
(pk 5 8 0x59c34d331675eca18df879b06173306d28999e61a64ccbdb52bba960799de1af50d331a52cabd98234d47)
(pk 7 11 0x1365e9b21ba14b624d97242ec534d906ca9a6286c85d90ae492a1a618a4f8314b4a960793145fcd9535e9674163675671576bc33ac1a9650c304a18bcb4a52d470bfa9618aa386a49514b19e60bc21570f352d9b13319d19d6954b60dcf0ef0ef4cdff27c6fc5c465c879a952d7715719f19f305a551d7b0d2b465ec55c28455c8b30451c234a121e17773dbf6754b594d5))
(pk 7 12 0x3062fe14b5fd896a428ed786bd495fd950c1be6d286354d28e0c6a9a51cd37cc42d6367c60c312c1afe0ceb06c4a961676fd430cfb06382bfa8ede8b58a1a92069185525e172428e50d57304525631431975fc66c66d7f51dc75ec06fc6fc50b2ebfa96598679570cf65d43266cd8b3831250afea5b061432346286754b17f5ecb351c9f))))
(br 119
(br 106
(br 62
(pk 7 11 0x558f30550d2bc279b920aa1563c94214942c292cb83890b1a5c91c12ac9d1732fe2865fda92540a5b52a6aee28eb2852cf30c4b9ae485358911a4aaae00796fdcf48d4b5a448c51c1e5a934c2d6559eea6b3ac581cc2dc558ee638f30d151d6f0f716b16b5cc19d62cb996b3dd232ad37)
(pk 7 11 0x304791851a418b52c2469bb1a1475f5c119706b625491942fc17e558b19823586091ec293228610b1e6be8a3862b2ec2aae37a2ae51c21eeba6ee6aca4a832ea38d215725418a3cb3ab48b584883cca11a418ae08f2ce8c219d48c31ca10690a10d2ce992538047afa62dc91c5852649d1490458f20a3956459820f75acbf62c1427b807922cf7184ab4dc8d))
(pk 7 13 0x1650a38d24e8990690bb9e629a265471f57d3241842ac9f0c90ca6280479a91a49518cab1b42dc16e5d8b78bea9655816e519326382dcbb028d6f2dcc781c2716f0a34dc4dc4dd0f0312675695ddcf1ed5f49ba96558c600e22fad2bba96296be85d5774dc9f1f4d1))
(br 121
(br 106
(br 161
(pk 7 9 0xb38a58abb3615617955cc167c797bc0e6aae60b5e0d7aae60bde2e6254734b9982cfb2e1476bc2e6ab865d475ed1f16719b55def08fad651c55ca3a461572663c93ecfb860f713e2f61365ccf728eca8bd99e8f86e8cd9ee13e5edc31af2f63dd9755d8b)
(pk 7 10 0x11f07d65c23ee1a92ab85a4b5aae2d2bba6619b65c66cb597752431670cc106e9823ca8ebd85984a8b798e3e84a8b88951f42fac2982a38bd81bd7f17128433c9570c17f1f55731d4d42c5cc0faabbaa14e47d4917f11e47c2aebfa922f6a38ea19e51d6709d08f0fa4a83e84787d2547513309539228e312a586954748d9d1d5a90918d2a8eceacec587044a8f2149265c91a934a325715f4d3))
(pk 7 10 0x1672fa091b3a53885afa4e8649670995f44cc33da914759c692f42cc142a68fa34c17a4d89f05e93638269b3a1a62165985e82f5af6a49b1a42f42f4d32549d01023e9425b85ed470b58fe19e4a867a72cd89cae685ade6c84a864b925bc3258b09b0c4992c086085dd333024d8d362c5ad6f2acdd))
(br 106
(pk 7 9 0xc116319b55c8f19d28608b67447a8ec5823c31a67ad6c4a6e29a5ac1832854933c3454732c2645b862862b3ac584d85cc532dd490608c548d370cf2d63be2ae60a46a197607d5d422c60d495bc08b234a68c11e4c518b18359c35eb7a9205d96f48c99ad69bb1228e1735bd495ecab)
(pk 7 9 0x3149f09b09b2cc6919709d53427cc531c3062e62996e17765d3905196e5ed475bc5ac274b5a4611a2464f98a9b833c4cc9f0c51234e49b31c18e4e93928e55827ca10bd09f284b70b70b727c2dc4fb924e813a3d96e55afa19e2ac1566796e0a12ac2e6298b59565ba92156a3ade1635ac2c6ce860b4291827c3c91611a28e48c9f284c54dcdd)))))))))))))))
(vacT 174))
(vacT 144)))
(vacT 131))
(vacT 130)))
end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst F
  exact useF (by decide) cube hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
