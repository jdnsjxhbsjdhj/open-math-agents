import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @wholien
-- The progression checker below is adapted from @GusEllerm's #357411.
-- The search tree is new. Each node splits on a cell of a 17-term progression
-- with few possible red cells. At the leaves we propagate both colours in parallel.

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1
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
theorem cube : ClosedP 4 [(129, false), (130, true), (131, true), (141, false), (144, true), (174, false), (202, false), (76, false), (200, false), (198, false), (194, false), (78, false), (80, false), (196, false)] (rootF 4) :=
(pb 1
(vacF 129)
(pb 2
(pb 3
(brp 141
(vacF 141)
(brp 144
(brp 174
(vacF 174)
(brp 202
(vacF 202)
(brp 76
(vacF 76)
(brp 200
(vacF 200)
(brp 198
(vacF 198)
(brp 194
(vacF 194)
(brp 78
(vacF 78)
(brp 80
(vacF 80)
(brp 196
(vacF 196)
(up (br 153
(br 166
(br 172
(br 190
(br 92
(br 143
(pk 5 6 0x2ee32e4b83dcb708a95e6a829d571150893357734cf301e57550c50c6949504b8fa254d534ce7)
(br 171
(pk 5 7 0x66cef10b5dc66c8f0619473bc38272a1610b58c9509c9a635e1e642ca73bc1f27783950b1a4596cd8b)
(br 199
(pk 7 10 0xba85c4d30699f20f334ce75d58b1315cc34c12a10e5585d58b3ccd30ffb4a3b6b691e0b7355312bd770cb0e70cd4c4b718b2e6262658729ce778b20b88fa0ce5d862d75078ae27256325ce7079aee1a27386885d9aa4f8798559ce1ce5d8798693357b2bd43)
(pk 6 8 0x73b2e1ca2f669b1622a372ba81a655aeae0b022960f1734590ff29c5d4d299750d73163050db57559f30221610b354af0950558fe689ca2da35210e2ea55b5e0612ad9f2bcd339d77))))
(br 86
(br 224
(pk 7 11 0xc786983ccd330c558ff28c11ede823cd330d5718f0dd07991e698eb0d13fd815d412e8f88fab610b25c690335430c334d1f2ac3ac728ba9de7f8320c31e418e779aa1a55d4dd06a95e1de7f9ca3381d6309920f31aa3e85dcd3169354184e56f4292cb98f0728c2d28758dd605751e49b)
(br 210
(pk 6 9 0x28677ae660419a40866cf31ca448728ab0e555dd11970ef8258152403c9ca0c1a8ed795656dd15257511f0b69127283c4bb052481334a31f5e1)
(pk 7 12 0x3440c334c7d3c43030a8f0b6ade9750604d10f1181346150cbba2dab7a3681a59d3943741d6b1814a3495e23e14333ee4ae662d63334bab6a39a078a92e48c21de1a62867799a0d10c334d492c632e0bbbe2a4b5ec09e2519696f47111f31e2ee1de3495e0e4aeeb49ca31e1436d463cab902cd84c57b11f5a5970ab0d23959f6f56d)))
(br 82
(pk 6 10 0x19a11f3cc789a228623e6e8348613340c2668c78d2ae633e63c7bada64bda3b842c691751ee0b695e36ab199a7780d261ac63dcf1344154669ba518688dd0de844b4a68b5231633e63d435b4e5)
(pk 7 10 0x1ee1862ea0791dc31e618c2559e6698dd0e5030ccf8fa579de11f0c32bcd30a396363ca48a3aae778e523ccd0638e76f469431e2aeda8da57ad20c27285d828cc373411f28cc30f308f2d2618fa699921de2ec47c25c7395623cd3063946b182925d9ca7f839c790d505dd8f2ace71b4050cab39d4b1a4525a5394af34495))))
(br 197
(br 206
(br 210
(pk 7 10 0x22455c15657b1e7b8618c53e422455c224af394cd0619ce0f333e579ee0f747d777cc2aee881e642ccd0cd9e974cf955d691a73361b966d5731eb989c8f713e1ee0ab3dddd2fc7f8cb840bba2247b83147cb2e9c95ebbb9e02acaf42ccd08f99a1f20699227c9aae082bccd18f19a7c9cab582bccda160e774d6b5a53f)
(pk 7 10 0x177055b82b98858dcaef02866cd31dd5cc69cc7ac60e7b1e1ce50d1f5cd9f7545cc3a2b9b82c0815a3c9aa1866880489ce5d95e6a839caf344850ab0a595e6a8a58ff344e50859de27e488f918f10b55c8504fcab3751f04f82ecef272e7902224af33569))
(br 184
(pk 6 10 0xda97516b60419ada8c7baa037261a86e7b6abd8cbb02b98cf8c086d54767cd352c3da0d539dd51f415a6a85799a19a70c35239d776e4c56d569)
(br 217
(pk 7 10 0x364cd6942eed2839eda99a216ea821415e85baadab4aabad22ae21615e47dc16bc47d150d94e40f351c2ac4fb36c784f8c79eeab85d8d93e42ee8fb52d2aea1b21a54fd6b0f95d437eb58ea84fa7eb486886995a2ea5a4dd2ac1de34c7d0349de47cad0eb314b970581)
(br 85
(br 272
(pk 7 11 0xc78cd1cf05c9ca0bb1a6738faea860ccd9ce3721b52bdd51cf05f2bce70f747d770e9b822d6cd97763da55a4126d28a1baa18a7c8455af1a50d33e58f5cc1a65c8699e63751f0891a60e52e4bb069b4e4991539d751af1bf5ec3e5a50215bf5ec1a67cb4a5c83cc3295a11f0fa6986988539cb970581)
(pk 7 10 0x63c5dda50b58bdb7e6a4e71a516d352dfb1e1d51d56e5b51dd0af34c39e57a86d4aeeb48ea8c78a1baa0e72ecf96d450da918f352143214f96957504fdbf5ec1ce62863da534e0e769dc534dc160434ab68d2af60cd3cd430c50b91d5694f10d516d3441a257a16729ce2ee07b95ebbaea19aa18cf866b4a39d6d47c27e5d439d7b3145ed0b605df))
(pk 6 8 0x50c0e52343ebca5d5a90f49b92e442c334334ad3bdc160455c2eed295e177694b905cba630635ebbbaa3aa0af30dcf5cc176e7830c65d7773da563da90f31fe0d33e4df8bd96377cb960495)))))
(br 127
(br 203
(pk 7 12 0x2f62f69f84fd83079a92bd8bd831cf35d4d50a3b0615b5d4d505baeabb906eb813ece8b6a929f95b70c5ec5ec5d5a75ac3145ed6d5dce70d18e75dd6908faea2ea2ea1a45ad9d3bd496bc39c6747057727cbd8df88f9770e76a42342d2bb8ce91a1296e5d8ce8e898a66b7a0674af39c146dc91f30d8f1a919a1761bd1eceb2dd7758c56d7505b9aa0b73546682dd9d344b339573)
(br 189
(pk 5 7 0x989af52439c5ccc56046fca481b2d2ada1bf2c6dcae6628b98e54c58f)
(pk 7 10 0xb993f19d5dc37e5dcbaae66287593f3bc2ee35273b7a5d41a7674baa7e2eeb996e1461aa6a45a4cd2bc6740a358d9d0a369daf4fcef0e707399d694ba87391f0d1675bd5dc33418a73870dbf2bd9d4fd6d60c15e7387393e19d5acad8758e52eab996e33a2ead796318156c0c32bccd0ce975164bb06688633a5d5a7315733bc1ca1ce0c539d834fda50c52ee23e19ace9ed5cd695b58f)))
(br 120
(br 192
(pk 5 7 0x324518314a72e5730d2aee09f6fd6967424429434cab33a09b5ec6bd6317734ccd28d49)
(br 206
(pk 6 9 0xe73959f039ce513ecf8738b18b18b5b4aa499a9fb060e73ac5a4c31690ab8b9861ae2d28f256baa1aa3ac2e6b48e19a661b7e0cb2ac2869f82b4d534cf3011e3baae69858ccb5a4c33358f)
(pk 7 11 0x5c84fcd90b91975a42f64f9b2b998a14b7256d0c51b92e41f466c7f1832ee55ae617b27e32e2fb7e09fb2e37ec7af6458c784fd8f65c63c3bd435cdb55c41ce36acd88563c2eecb89fb060e51eeef84c4ab78477cfc8bda86b8b1edf83644fc30c55b1ebda86157525313356d69433ecb973077ae62e666b060bda86b695b1631635ed7163da1)))
(br 106
(br 218
(pk 7 11 0xde98ab88cbb3a1b21776959d3342ea1a55c4950e717662b2e988b98d98bb8b994960da50c795e0696cd970cf95e63d73185757042ee1ee428a586e44fdc765d7b50c63c2dc5dcd347c0af63d7b50d736946943e43cd150d315a17b804cb8c1b523eb4aa185d8f75cd752e41a60cb976bb95e7380d0b8ed795e1a92bd7760c5dc39d430d4aee37a70d4317b6bcaf09533a29c31cc53bd975cd69)
(pk 7 11 0x42c28ed4a2a2b6d28a18a48d2b2eba862828657956738234af0c365c3346186295e5d5a532c15ed29eeb9b1e1632eaa48ba865b4a0de91a674af0c30bb19611a65d9f2bda531485ae6c18988668694d319a9891a1a63340f74c57b73458da9027ee3b2e1a63dd73735a52e416e7286992230c19677834c91394cd67465c39d730ef30c23ead8cf95b5ccb95d5a7))
(pk 7 9 0xb9850d8f58c39ab98364c56d57b04fd970c7af6b9b9a2ee4fc31ebdae6dab4a31e47c47d5b08f8ef16434ca75cd750d30d316b6f5c960466c2aed9a160c31e61e64f8f72bd77163066873d696fcaf5dc13ee191f0cd2c61a2baa929fb0619b6042e65b8b1a7ec197769cc7))))))
(br 182
(br 180
(br 64
(pk 7 12 0x6845b9ca08f96e569fe31e42c5ec659560c7aa62861a4b97a447c114af29208a525a50c58d21e923489674613cc4fc19d47cd354cdd0b99430af196ce8b77a4e509f03cd4961d430850d2c58176659621626382c4c73cc5fc5ec4fb1e0af27c1eca314b3cdbf3fd9d3bccd024dbf3fc54d490ff19d2bc3241fe5b827e3d96e3b99aa4b7a3161532143fc6fc61c8b17f4fd493359d27c54c0796f427db354d9d32ceb)
(br 77
(br 244
(pk 6 8 0x17f3741526399a1721e619d2dd0b334390cd144374690758ea2a40a26690a0ff3ac6d4d298631e65d53184c9)
(pk 7 11 0xb90639bad081e2619530c324cd3153374b10dd0559721526eb4231e67442da10c0b1ea9872872b42be962228324ab0c930c3c419661858a16669de3743fc54cb11811530a98cdaeee0a92de8a9996649d63e86e85b8668798eb6f465dc90176c78ee698698758f2d5b82be827ea4956177215c9079aae32c3ac9f7c5a50ef1d617d32c2b5bd7c58132461))
(br 51
(pk 7 10 0xc7afa73862863ce76843dc685ed0dd1ee1cede8521ce09f39c6f1f4b13ac60c30649b9e03e8dd2c4675a11bc0dd1e234b0e49b7e1b30e72adbf05c9ce3ad5308a8932c46eafa1a618a658d08738932c42e645996df81963e962be9e2c79861ca18f05db7e9fb4a33a348176bdb7e156bf8c599d63da1344ff)
(pk 7 11 0x1c90a9b1e4b89f0ab1fe738589ca3521de3c43bc78b6607898ac7956618d086498a0ab684beb167f9a217d1df63da91630e73fda30b91d6192334ff6841de8589f8859de668eb0649d67f8604932861eb661531e6668cb97f3ac2e6df88fb2e7f8fe1e61ce7f86cd3f1febf87f8619621e21866e8798c334cc963cab0c50cb0e72861156fd8b345a10d10a19a2d4878b42588342be9e237e7783c4c334c0c36947d0ef1431fc853acc9135ed))))
(br 164
(br 190
(pk 7 10 0x6ea860d330cdf8589cee0863dc1066b3a705e106e9861a60c27299ae4aee1a65ac3ac6686986e99a8f8648cd4c58f6040e76f46918f0ef7242ee698e547c39437e54ccb6ad9d3355705ac225436fccd02d623a8666b7a1bf7a419a55a86d28cd96b604394394b10d2bd233a33b02962df81030099a6a41bf5accd67577724394674f10d10d130da517f0569ca39266b3a4d8758dd075aee0a527c162d9977164f33348174587)
(br 127
(pk 7 12 0x6485599a08d34411a4099acebd21ce3a23359d5ec1a2558c30a939c1cec197f183225c35ac684394394cd67c32472a62b98d69b516b69415a11a689e21de186234f10559e2b584f8b584fb5a77902668d298116b6fc3920f3235bf334810cd6d5e906684f83cccd11caf60c3946686695ebbba2ce8728c94c43345acc31ce1a5294e547d87)
(br 169
(pk 5 6 0x1b12ea2ea4f86698f2ea0c371434c63cf118f3ac9b605bd)
(pk 7 12 0x6ccbb8bb827ccd4fd8313f0eb5dc4fcbb84fccd0cd4c4f3205870d926231e0b163cb5b0e618738b594330c14a72a622f8d986185edc18058f0e7100b1e5acc3034c812b53161c8b0bd9a617705f91223d870bf1ded9992034b826485ccc39de58b1e6182942f66993f3249b069af614313f19d5fdb3745a50bba6218f34d4361c813cc2fc2c49b058b3abb86b59f0bbb7ece95630c5ed9b02c5c963c61cc786c59d6fdbd061b0e2c4cb70d6b334f1))))
(br 212
(br 127
(pk 7 11 0x214d10619de47ccd0629de1d6b99920b1986c18c09a518a1ca8fafe37e0ba8f8c561cd918f07999a0408fa548e89a26cb3a15e30e7386c9ca8f8598428428e53443cc6c99ace86185d9ce14a334e547de92242960cea965799a7785c9ce085324eb018a4099a0c3bd2ef8bf987745a56742ee186c39e68f9b24f8738394668d2e0872a3e18f18a7783146d3acc906d08130e7581e66691a10262b3a1763940a57b5716943243cd7161d1f365bd)
(pk 7 11 0xd923e2ee6041de4497350c334334dd47c1de6886e9d618616b47d8101027995e4f85885dd87058b62579e61cb3a669522fe6045cc3927398763d430d299a39c334e547cb95f46741ce8fb1e1a61ce1ba39d1f63d810c788f866962e287058f3dd8166c0eb3257f52d53))
(br 228
(br 92
(br 208
(pk 6 9 0x1810b163c2fe7981123e94ad2863dc35cdbf042d6b5cccd0d90d939c0c91b23e8aa11f5cccd27cff15708f9e63ac50cf11342ae39d1f6057d)
(br 192
(pk 6 9 0x1b322c5fc1536cdbd65c3fd9f6fc0b8bdacb89fb3e7fae60cd070dbf63de531418f2d6efb7e9886adbf3a219a4f9fec386695b0b5b7e598cb8e747d7d)
(pk 7 12 0x1cea5aee34a2e63a2d2aeec184f8daaee2165dc27cff204078b7e739ca34b0e19a23ecf81431f4f11a450c2dd873642a664842c73b0e14361cb736419f364e77b4851432e613640abb8a185b9de1310b73bc811f50b61ccd6d433e1cecb850c39d1f815872146d4be855de5286c399ad88bb86cd0b2eec384fcb713f335830989d6061b7e8f9b20551f40fa629b2739fe19a0dfb0e4594a7888f8a1b1e1b563dab03bcd330c50ccd7c57d69571)))
(br 108
(pk 7 11 0x669531530b5ae2618798e703eb3a4f854827c3eae26280de62850d7161c8b294c36fc27c30c31e6293eb9864885809b23cc3294c50f3186a1ae2c399a788684a90cd16e19a2a4bf022cc361c729368f819af48c92941863688106394a66812e3a9522ece71bd3ad71314ff)
(pk 7 11 0x3cc704c355c30c50d7d1fe578c08c70604b1047dbf604c35f4604c794b54cf3077877afa6189899a789a605499abe9ba2a60f1694be9a163c4c4bb8c39e20bb95a4f84c49f214ff5cc3cc668e0afa13e08527caf3fc63d53604eb)))
(pk 7 10 0xcd0668d25c9530a98cd1a4c5861ca70529e63ba3e0973347398a7f88584fd9d60c5ec4fc14b2bcf314ccd62c5fc2964485cd8f56d1f06695236e468c0a96ce9fed087985ec5acb9b0252cb90605873cccd62ca9840866b161866286951f153214669e614e2e42dca51a5314e73fd71)))))
(br 192
(br 127
(br 119
(pk 6 8 0x2bc6127c23c58caf30c10a27cbb0bb062ad2c398668818abf95e2d6192b9a7e15e0f356d8727c6742b4b1847b0e5798666861ca91692ece7)
(pk 7 10 0x5b8e0ad24fc2dcc70ad97b2a42d6ce96e6c83484f9261664285985990abd8b498a33a0bf674a901b4a90eadf8cd314d93c4172478186e98ba0612b49f32433a348d933415e214c90b33342149108517727e3bb4a5b8498c594b04aae618612ab98bacb80f2528bb8e661b4a6c98a758674b30e6966cb812a5c95365c674b73642c6de82a97565c364364b4b7e3da3da65d716a46d314e7))
(br 152
(pk 7 12 0xb90c718b2e4af10b1e213662cb961d6b07c8528be96e85857986efac61f217f32424c5d5ac2bc705495f465c2ee2ee8fb2e6487057f5ad530c904a98663862d6b0c5ad6539727787343486685f46939a3eb725c856a922d61a55dd5703d2922b57d023c772b4cd324f134c0bf1a664afe192cb81972e58f30c5fccbaa6b19d607d03bdb90ef197704155cd3e47d34cb916b1b93c463c2e4f118f54d970a9b5217234e174d33e58b314e7)
(br 117
(pk 7 10 0x18b63cc319d6cc60c5dd7365c3cc31e39cc52e40c923d77316be8b98c5a7e0cd6f45fccb34c0a934cf30c539d9d17717f0be95acb96615a2fa58b3aa49e2b483258f0cd0cd5259d05fb661a630e334c563c2ee1265f59d34cf33c55b18f0c386f24d7f18f0ce926bf83245d58b064afaadb1e2eabfb8269815b30cc504aad218b2e456cc56e42b43dca9324d323c38a5986fc930df86524c6f3157f65d53)
(pk 7 11 0x42d5310b3c42fc639ba0c7374af15304d96b11f56cab0c90e0a3ead91e0c947c9caa679847851cb107d11e64a92789a633a1de19d5fd6b14a8583146750b31cb7062ddd3bc65d530cd2d619a2fab4b0e638366b4b0e5dc23c62d7d63c63c524a31ad1b3675693bcf130c2dc62c9f86851f31ecb9ce12a2fe216c58fa366629de054d8f5f4f1042863cc317b42c7d6e414a30ec5a16399de35e2fa18742da91871758b39dcd2e563))))
(br 180
(br 177
(br 212
(pk 7 11 0xaf34c1aac79de1ca0ef2edbd3fc1762148d07790ada873834ce750c952e410b68434c5b96272830cff06296e859de669a21960d530cdd0314b90c53fcbb0579a231e4e454c63d8b7543aecbaea5c9a6738a987f98a2ee62ca9866840866b72629393fd972867585fd9d29218733aa49fe1b739c34c62ccb91abf8658ceafa0d999a579fe15e73b0eb58a4b061fe0c335430cff0fc6f42e66199a0ff0d31bd5c4e781d8b2358f3bc7d)
(br 206
(pk 7 10 0x738b70d509331e789860d52dc3545ecb7394ff0e703c4b163d530d50693d67886a98a0fa3143c4d5154c303bc690ad0e72dc913541a41ca5d8599e2469a223e629fede8d983bcf12ee85855c3bcaf0589de65a160f12cc779fe6a83bd6b0f12fabb822cad15e5f58f11f0548875ac3c58f3bc5d0ef0f10578d22a4ef6e4ff30c5dc2d616b3e4cb70cd5177065b66bfafa2ee1aa4888102da9275863cc308908d205ad3bcff2dccd)
(pk 7 10 0xc783bc7d0779fe688c78ad061daf65deb3c5bd03c47f9dec783bcff11f54d97335ad0354d699a23ede9fed08cb850db368425432e618ff2b43e43446ab42488b88a4b4665c30c7390b6847d6f45c46f41cea1afa2a6c5b463660cb2157165c2fe0e77558b1f442d43684b902e48142c7f83bcff32461c5dc3bca93240ef2a5b93fcc3177216216d08bb8ef1aa1733acff65cb7335b5)))
(br 127
(br 197
(pk 6 8 0xf30cd3ac7382bc2ee3eb527382bceb17139dbd3145cc19ade866b3a33a0c56748d5cdbf08b037a3eae262976739de37e0dc99a77833a599aa7295e0a95f4342558314bb6d5bf39d7b)
(br 212
(pk 7 11 0xe71ca08d334ef192011e54b72a499a39c52c2bccd3bc9f08d19203491ace9de315bd3440796f4c504f89f96ea482e65bb8264860c60c7305d19acbae6629d60a58a33346ab3a31e60c176688bf830dbd5accd6743545d85d8c3335af52407b1865799a2ea19ac393e0c760c60d4b0d79a208d1e4c52ec09f28c31cc32bccd6f5733bc7d)
(pk 6 6 0xc50e51e6ce872a3e37a0b76f58306f4eb2bd975cc3944e4394cd6f41ce19a59afa1ca1a2de8395b93359d5ed49)))
(br 187
(br 102
(pk 7 14 0xce8a184682ed8b5ec639ba5785f51f040afa0d21dcf1224011257902ceb1610223c205976d430e0812bd976d4204ad5f4f308f3c5bd0f10ce9e657af669823e61ad62bc2d6578a99d614963cf134c7d11f02febe8fe3482ad7d2bc639ca08f5245f51f0235491a4f10b7023c23caf2ac6934ce56e4d1)
(pk 6 8 0x6498b0a99621ca0d31f4c96f418f3247d6a54918b07898a18a5c8628629724ab1e738136e099233a314b719d0408c91f5a90c90e72e47562c05b91e3e9920479923eb5218b63cb95f4af))
(pk 5 7 0x698b963c31c50cf32bc6fcc7869926024d3f34cb91744fc2558f314e7))))
(br 184
(br 152
(br 124
(pk 6 8 0x19655cb90a99575fc2ac55cb92bc2ae5c9de69818a499722a634a1a565d9f0d3b2e11ec59de5c9a673832d7f14b2bc32c2165c95e668a58468ab8cb2e4cd3bc18451da53dcd5)
(pk 7 11 0x1631f59d3bc3ac7799666842842a96173355a510b0cb34c32ceb0a319655cef3343bc1435cdd50c397f0f75cdd5154d50658ba0b73bcc56d43cc65cb99aad2b925c8cb9a51430378fa6ac0de15e66afeab8ab8a99528f9a67980fa66b1e2fe1121aabfb6aab9de05cb1e619533acc9))
(br 177
(pk 7 13 0x55c6740d530c73b16bd8354af0dd0a905db7ad497273a86c786a58f0d510b1b939ccb839d1f6a4b972463cf10ff0dc9b2788234e72a68ab16c383c4b90a917d01e926d485d86980f4932ed43724789720548bf324f1054a866d43c4552e4c363c1e2c7847db531ecbaee33a1860e75dc89028cc50e9b9e61aeed3b2e0e763d7b3fc2facf83424699a049943685872e4ef42d73)
(pk 6 9 0x7cb3a698af05b8f13642fe6caa60bf0a717e629973658b3ac39c1a539da908fb0e0f161d9762cb9059878936c3afe0c594a3c58718b1cecbaa623e06959d3657b6ac47d7556cff)))
(br 186
(br 152
(pk 5 7 0x292698c597d072b2ef69761ce0d51a95f5b32ec39cb997d4e5630cb81aa42b4ac59f2051db3694d552557)
(pk 7 11 0x14902fda962c7045fc9cb1669aa60d9a722fed4afa06ab523ac54db31a4ad9860a1a16d0865c7f17f32ed98d3ae62861a347db35f5a92e5630ef054da9324eb028dcd6bcad9b236a152245490738adafe778b58b1b6656d976a416eec87457d5242fe7785ad7316b6ccadb2ed4bb65d8a4872c61d491cda914911f1b37342ee7598ad4ab6d282a65486a4a962cd94e4ff))
(br 177
(br 212
(pk 6 8 0x3063985dd1f19d0f6a6265849847d772dcd35fdb30e70dbb3ebb81de6699633a98833a66866a6265b66bfa161c911f67d77073a3ed187583545c9de61837a394b9724e763d43)
(pk 7 10 0x1ba3e823c5299ada811e5499ace854cc90bfb7a5c8668294cd4e471050d8f2e47886a8c7992368c589cb3a66bba98839daf0204bb3359d3161922b42ecd519d33447c6d58f82419f334b96e42e42dccd4e5316c417f2e5d533a0ef3fc3345fce6b7a1310f41fe42c7d335dd2e479430c61ccea1666952dc833a62d0b55c0a53c4674e542d7f4e5a1))
(pk 7 12 0xad842d5716b15ed481ca19d124af5ad7b069dc91c967450da95ad870e491270557524cd5dc33a19733a72aee23e39c39c8fb522a62ee16e599caa4b0eb5811266af604499a19ad291f61da956cff01f257b3a089784335bd524172524f103e4af6748f8448f10c33bc07d2c4ef6f549335875ad31))))))))
(br 182
(br 172
(br 186
(br 210
(pk 7 9 0x34cc363cc983ae0af66dc75ed8f664186c799b32607d6d4ab83aeda8cdb8ebdb1ecc9723f22ae638d49fe1ca15e30d8f03b8ab42ccb5bd490eb0f337418abd8c9b160c51a63e9720bb314ff39c16f524374698e563cab0c5aae17273898a92d981ce628ad2bd9d42d3f)
(pk 7 10 0x1970c72dc0dd39d3f7b45dc31647d7731ea9a2a1ce3ae7f821d9d63d93131064d9963c55c454c9b1e5ca86b986d5490a1b6a3fc3146d57954d8f0e51bd31c63c6e8e50d99b23bc34ce52e543047dbd326c7aa68a8729535bd9b))
(br 206
(br 222
(br 169
(pk 6 10 0x3949b6d47ddbf0c987999ac7aae17a39c306cba3ea5847dbf32e1a20e7805c90d355c31475cd98b3b86cb8b385e8698612b5971a2df9e21a2392ab83c5b37d4cd63d69)
(br 127
(pk 5 8 0x2b405e9767282047939c182d48f30e52ecd15dd4b07395b63c2ac3449f0468f273b065a53f)
(pk 7 10 0xad694970609ce5db1e1760c1234af5dc27ec184b89fb0617ebb9360c542c2fd770bd13f3345d0669e619a8585faee5690221614b2bd77664c706191a13e0ab09f2047d2441a6558c3234cd09f09f3346197a16923c344c509b0d1244bd0c51c93a231eb497a2a8c98a496963c2eea59a64fccd1741a6334ab1860cd2ac618c213e31e1966695640866cab0cb30c792b4f1)))
(br 210
(br 86
(pk 6 9 0x1de85a7e1ba13f3bd0b0b59561ba859960cd3ac6e93e4082ee7a9a60cb4c4e50b78689fe469772dc32cc30dd0ff1561e2cf9a24f8f21e619a5b86981a6778fa1a627c813348f09f87d334ff0f50f53743fce52ac89)
(pk 7 10 0x7f82ad3f0ab32c1d69f93e40842d3f0eb27c910e5075a7e30d6f0ef1ca4fcff2245bc42c0ff60c8d39d3f02bce74fc2443341ce469fe40bd24f8cb3143fc46863873a7e488b78759ce658bb8dfa7e1773957d0ff8d373c34c3accd4fc2de558ff395d10be9a607fa7e7599a1fe0ff2ace7395e9224bd07382ec9f3fc8d0449ba196196559ca13e1ca18eaba169f99a18e1ce9f8cb0dd3dc0e71acab0cd14b39439d3f3fc892f485))
(br 102
(pk 7 13 0xf116f17767c2bc2056f8157d17d27e18619b3cc42c815bc1a65e8b7986a9829c30caf5bc14b2bcef1ca3e82e9a27f8a987fae60ff64c15ee78ad0d4b9ecbadecd82dedf9c98157d7a4890ff1824fc1fc9fb264f810216f54c898157d01fd6f54d4b32ded16f1a621613ec7a7e13f42ca989a18b27c11f54c46bd260832ee7aa64493631e2a62a6659a61120ab54ccb39413e85855c9f63d3f20569)
(br 114
(pk 7 11 0x42c7f85cc40b7e5bade1822d2578578ad067d4b34c8f0af14b26cff2f42d25bcaf1fe55815e469820469ba6087f95a558234ff0cf95e15ebe8ff39cbd7a48905dcc72dc4fc579567b855852cab18f54cad16f0b763c63c9b2f439c1125eaa6758304ab2bccb)
(pk 7 11 0x55c36a60a96316182bb8e587baeeb9b320a9bd26e862de930468ad21fe11acf83454b0d109b22439c6fd8f4fd692f439c6c88d14b1c102ad8b3749b5a5b50b7ad21696fcbba96cc9830282f432ea981cd5339cc132c0b73ac810510ab114890810f70738d64495e5e813e75839c54cf52ac89114c13741ee7584d86e8a213e13e3b882609b20fe1ce468af02345105d91a2c93e1692dc893fcd17b485)))))
(br 226
(br 171
(pk 7 10 0x286694d11a55c59319b0bbb920e71eee490ad2b1615365cc98b58b7b261ce0f77248562da55e4057b2e66b7a0cd0af224bd34c3bc668cb90b39413ecd868aee33e66d0b1793361bd6cd9754c7f15317933edeae25687785c9ce0e55bd533057d)
(pk 7 11 0x3dc39cff0e762d3f694334a593f0b7ad252c39d3f71c0c22de75b822debc86580692acc7394ad0cb2f464a62a4b261a54fc1cebd99f0e70f33341a55dd7b34cab47c52477834d9b0d299b34d7747c23ec188586888539da54fcf117714967c34c0892f4d35dd1f0bb99a0559cacfa921860bb34d7747cad5f543))
(br 96
(br 246
(pk 7 11 0x8a93f1732ce6a431e08b364488cd8b921433665b50728c7bbacc8a59676a41ea0ab37439cb9215996d4451c70d4acec793f29668b2619963c31ed0833e0f367da95ed8f5f416b47cf318f0c79a22688539c13e34d7b0e7214f5664ab02bd8f5f410a1151dc8d365990d30f509f5eccd03ab526d434d997a44517d18b4fc0af214215736643357d63cd12e543)
(br 266
(pk 7 9 0xe76d4b3863db52ce228b39a20cd63cde94b5e40c9af2bb84c4b939d4b0beaf22fa1775e59308fb2e2f2c9936da87288f936ccaa6ab85dd9f17752c5dd691772962ee1ca5dd7367cb919f0a363c3d4b491e0d11cede8112c7bc231ed49bd334b95f543)
(br 161
(pk 6 9 0xcfaae39222a3349f066aae1ce5eb7ac7817752d7b326da8b982bd9f326c7afa22a1347ab32558d488ab320ad1a4f5872b32da8728cd8146a447c5ed8f05d1e5b5063d9f5f5c95e431ebe83bd9f6f439599344b9)
(pk 7 10 0xcc81a4a999a262728c7b32da82a6dabc2072936dab1ebc818f39ce56d452dbd1bd052ce7394deb6acf9a23325cd6b1990ef04f9de5c82fa778be84fb6acf97273a961676f452cb7813e429eafab32326172c78b7a961ea18a6e8e526db554d57))))
(br 246
(pk 7 10 0x17b07bb7e5cd990c7a3e1a231e698a4a169fb4a065b321d659d8f54c3d53f0ab11e27e64854ce54c54964c19b34af48a99eec58728f72ce0f554d1f5f42161eaa9afa3f863cd311f3757155c42c2ecc30bb1867883c57b157077aae85afa3f8668d299219a1863dcc93c413ec789f8af334176619a65cae20dd0dd22cc309b11f0788f523d8f30cd32ad43)
(br 181
(pk 5 7 0x3821c1525bd664326d087057708abca382525bd63d9966c23e382c7b320bdb82cc90b4fda5)
(pk 7 12 0xb38bdb1e0f3186bd815e15672b3ef0847d7731ed28c781865db92cfb7abe8728648cf9a65c830c7a9a6394ab6645cc15edf86f41a661976dab3ebb8375990e4b32be834d710f117b34cab6958f19de30f108aae6136d2b321d63c431e69956bb830c23d8b34c4541a65799a5c88f861b1e789e6e78694dd19a1de1c16cc2fd9b04d99619643afaa9885a7ec781eebba86b98345bd05dd43664bcbea1d619f3347591e19aa18344e55e5b552593)))))))
(br 164
(br 169
(br 190
(pk 7 12 0x174b518f2ae5e83c4d16ac5fc3d55702a4409125e8da6983fcbd3941ca3adb50cb6645bc1d6bfb321d6c9c1a32e11f07299a31e75b92dab26326156ccafe43872597131664332bf9560699928f865d1f1312ad99855ed0e50b514b4c42fec98cbb92439571fc30c3dc72b7e1ca43956e295a06e96217a7f9ca0811e243844834c892c4e53343347286687f9ca0f86687585899a7290e0e49621a64099aab95a0c32d455ccd1759d)
(br 205
(pk 7 11 0xeb18f22c63cd30eb19322c870bfb6619a5bcab6c431e69b3a2f21d61d6c9b1e16ab7aea1995fc26277c7f17f2adb11571bd3fd75061aae1d6bf865d7f20464c6fc26c1a666902abb7a37a3acc9aeac78de9751751ca4d9feceba22ae16ab78c78c78c7b7a458805795d45d16f0eb5fc1e2618569a6d9831ede91634d9d1dc34c1a6bc9ea2ea5bcc32adc5)
(pk 7 11 0x1ce1a217a4d98e7fb3a1ca0eb1a6648ce9febb8cb9776ccad07fafe0eb17f34cc917f3327fb6204d98e334ff675ad0d3065b263065fd9d3945fcf505dcd35fceb0394c7674ff7141d6c788f864b261c164d8f5d434c344669fe0b50cd26c2d4758cd34c870429e23ddbf63d9d19d0e51ea1925bceb64c6b45bc1d6d19bb7259d07b8989caceb7e366d48728bc9ea0cb14ceb64d8f71569)))
(br 190
(pk 7 10 0xbf9a2de83c5d72fe698e506f5995fc6646657f19919f342669cb0288587f8b9b7e42c7f026dbf5fcab7b43fc3446e8e51a41c164d772fe55b8a5686e8b11a50e50e5224ff2f45dc186778f161c162789a6112112589ca6684c4b50239862ac5dc813345d0810812d431ce50690bbaf6d08728f15e4cd2b59d)
(br 127
(pk 6 9 0x36419d3cd87334d2819ac3b8234a10a6c83cc8f90266bd2448688c08f11791a256b621b2bab7a0e54c40bd90a72b6e332c0b3618611f6fc47ce527ed8b4ad08bf85d472af6ef87293f2fe224192558728e747ded695c5)
(pk 7 11 0x6942b5bd5fc81177042a2a675870f55fdad08a9623243742142ec6995a5891a1eabf86e8bb8639861ba7a95ad095613f1dec38e0833498b0e70427e55962d880c31562399ac3b3a46898821c10ee193669832cd32accd5fc2d463cbfb7a1caef9a5714f1))))
(br 169
(br 180
(pk 7 10 0xbb8156659cac7b5a35a192da98218f0d6b1e6099a0b5304e705e9026b4e571447c39d930cd63c1b36fcd36055718f2fa1e21e27293631e032d6363dc96b418f39cb51771a631e2d4e55e5c520439c31e7599a0c139ce57a43ac1e9124893941ce395770cd63c810cd1ca1d60695e4e52b5c511f05e886758224bd39d7d2c59d)
(pk 7 11 0x1a6c083accd64c2fe69840b62cc8d5869b020cb715b10799a66485fccb0bb97f5c4d8972cc86687587f8bbb3a73ae21d6294b781a632c69394326b39ce8f8639fee2af2a5806964cda9822de1cec9b8a0790d243b3af08bb86f4bd05e9d666902d880891b4d32b40d3224eb18f39cc16657d))
(pk 4 6 0x1ce0c79cec38cc834c205992e4e755d6b))))
(br 190
(br 172
(br 161
(br 143
(pk 7 11 0x2eed2817666833a518fe172cf9e2559a60ab2ec33e3dab1834c2eacf8f2d2aee5d867c23d8f58ccd3d4c30f105c83c8b96942e515354af06195a0b9354af33412e15e25d7b35417aba8559aa3c426c4799abb9a67986a82e4d52ec12e2acbd0bd30c2ec58c58c97354b934ce7)
(br 199
(br 71
(br 114
(pk 5 6 0x15e66c7581ac6959f2ac6bc6683485591257a8e698698eb0bd2bce7)
(br 92
(pk 7 12 0x272272568bc866b6a1d62ea2adc12b4290739820bb1c134cd50bb0e48fa254d305d8faba87595ade8ba1ce1d6cf93e0b1b5269a724180c334ce755c3acbbb3215e1e31ea5d9861d634c619ceb18cc82ac7d03d4d32ac344c12b5c10eb05d9aa2ee69956305b55d5af)
(pk 6 8 0xc305e9ce33a33eb38d79d358cc334c1af58cc31d63cccd17709f186334ef078a8e2c60ce8baabc06619a65185e5931770609ceabb7a1820eb694bb95acc87782a8892f43acc984d97656839cbd0bb2b4c15d5c1)))
(br 87
(pk 7 11 0x15a15a30873839cbb5ece50a301c439c615d4bd0f50a30d1304dd13644b821a21821129c9ce729560739aa6987999a2ec19a859c10cd3040b89a6d2b6a0e71f456b82ba91215a1de6880611563e9e68a8bb3540630ea6a9e66693e36a1e6154cd4e4b9)
(pk 6 9 0x6683e8792ec07a92e519566e85c85e8cf957304cd3cc1562e4c592e172374bb39c182669d6272186568334ad1ca6a83ccf51c10e56d41ced4879b6a9c8668724d325cd51f41e2da85cc931ead284b867704ad2e4ef)))
(br 119
(pk 6 8 0xeb0f50c139d8b17b0f322a335af2bc176c599b03358b34d470c31751e21aa7289c86a86f30c6d6e50b0618af67415a705690af1a61b567cc12e58b3cd57)
(br 207
(pk 7 10 0xbb3543b833430c553543d4eb2e41a642c1a2bb956728bb87b86a9e61ee13634cf36d5570d50d32b42ac7999a7a9725781e6a39a61aa2ea34a4482accd304d31636a4304754835e43dc51cd30c10f73557955cb919d0af69415e34a559a6a390b3948f)
(br 215
(br 87
(pk 7 11 0x37a272cc98339c3c6e188ab322f6c19e606997205d972d9b72374e702546105693e3dd9b5a417572d9733619ae097279aae19b6f430655dbd5a406aa2ab9bb6cc8c58e8b3a0eb5cd155d54706f4d502ec95356010d299a37a176cc9aa1a62ad3978c39c3cc7f0d56cc6944547558b7fcab5d43742ecd519a17a2b439c5591272b3a3e815a648798e53348f0950798e5254ad354324272698ab3cc1566a8d35d4b91840795d4729760d374ccd34577)
(pk 6 9 0x3ac1d67997a1d61a27381e6cb98639d573041ea618ab93912e7387a86e9ce5d86e9d6cc86189c9ce0f21566e86e9ce5d8bb9d6ba8f7))
(pk 6 10 0x382664ce9566eb061aa3dc8a86a99aa3839d7b1a50d50b94e4e7664056b32d28cd3d41ce1aaa5b32a4b8a17a1a6568cc8728cd695a9675770bbb3a3865cd9b02e4bb39c39d4765d57))))))
(br 133
(br 156
(pk 6 8 0x1a639c2fc674ef0d31827382ea3e83eb6ad782dcad08115666b3a72ae61632bc0b9334af1573c4d30ab926156294af3958b)
(pk 7 11 0xf10c139c39463d750bf0cb704ad2e458c6985f83049763c6756332ccd0d50e7304304d30ab9ca2ee316798b99caba834d811810c1302cf9961ca078aee479a6ab95a5c80ab395931360bf34c1fce567ccb3341a63058b0355bd334b884b865dbd334c15e45cc34cc0b16ba868860832c73394ad06a8ab394cd674af51c3240ad3c469aa66a8698568bb3bc2b4f130c3541ca52aea0e56743bc344344e5295751f435431cef089394ad2bd49))
(br 119
(br 62
(pk 7 10 0x1ca58ccd0f30d366c34439ce52945c45cc0aa68b9a2b6e0a6e5caea15e30c31ed4881597674550699ce4c4186c7869b4ac59729c829cd31ca13e0af3cc62cb9a8e3981a673aae057ae269a8e539726a807a789862925e43441a65399a5a5b51c417327c7f0c31eac581a2f68fea4900af20d51cae88448f96659d69455c3fcc706a9a608f224cd3cc1a609f55dd33cd4b0578e61aa6981a4d539547704ad)
(pk 7 10 0xc10394d15d43941ca73af20c355c7391e6094a3160aba960c355cd391ec59a24a82bc98b6a3d427c13ebc9310f523cd52044e458d9d0519e613e30cc107a8d62961748f674d12240f355c186ab91e6094a6683e5dd1490b7a9255de16941a2c983ccd555c63c3fd9319dc118b2920e57443e44489b8f2345996743fcad8a4b7abc83cd6f18f56c3cd4b0728c12bc354d351dc123cad))
(br 105
(br 143
(pk 6 10 0xd517a3165c831e55cc33cc73855cf10baaf65181571843c9e656833461225c15dd490551813345dc8aaea33630d5719b03c95a3aa334896742e430c62cb96057570419a7a862cf31bf30dc502f4f33359d65d53)
(br 199
(br 71
(pk 7 11 0x7a89c9723e8ce92a27219ace84a98218618233a66ad22e44e4ceaa70a8721e62ae6186e55754cb48e21572e42ae6698239a9c8e6aea1752f466b3a2a855c1125caea1caceb160724bd6757717759d3915b525a515b19d0324ab76d755dc316ab88a8c15d455c2acc0aea7a85d4ce91257a8e0304c325c66aae0f762d7554dc1)
(pk 6 10 0x17a17a0a32f4f316e668569770b25c85382f4b96043c4d130c394176bb99d2ac32e316d28cd3545cc1d16945ddc12258b5d435466b3aa38bb8b38b49a5674ab4e4af))
(br 207
(pk 6 10 0x1aa39c67465c8f5dc2965782ac6695e0bd2bc2bcab395775243446a862c2e26aaf2ab8c5aea578b385d4ce912156669ca3162f2ab9752e48f19d19d3945d4b9031649aae5c91ecb8525755ed47)
(pk 7 10 0x2f417abbaa60cd6754705caae0cc912cea8e0ab6745cc9885e8cd0e715672b3a9caee578674ab98632c336ab8cd87bb16a3822830b0212a68aee5e80de5e8b39e6ab8baa8e336302a39ea1c16f43559933a0ab704c0aea2ea19a44a8e08a07d2f4e70988c234a5d46959d1f4ab4e5772bdaf))))
(br 91
(br 210
(pk 7 11 0xcd839cab0d532619aceab6c78334f303757530ceb0d50ff1e4e55bc262b9819a409ca1d67bb3a19a2eecc95e1aa0d55cd9306a87595a98aea1d615e3ac9719aceb1e0a5394799771773ad6f51c6645cccc85e8de9aa72b2618e1ca0e52e44497ae0aea07c9cacc86e8e89ca1125eaeacea6e0bd39c0ad675771fe03e9ceb39967283c83cae60892ad6737539)
(pk 7 13 0x16718f1a959d390728bb2b4394d513164c2ee63cbb5d5490c9b7e2ee0f26a85e86695a39c6170418e6e94614a07f936568f27286681ce608eb25c2244795ec7a8e15b1772ea57b1e33215a6043543047297a2ee73b26e4868cad8518738688c1394bb5dc7f19d25c5d3fc3ac19d394baaee5e83ad750eb2bc895bd3706099a2ee7280e5334810e7167376150e4bb0c99ca1cab9873a621d60dd39caf59dbf4e597))
(pk 5 6 0xf562d4704f95a1ca6aa9231e65c3543fce55257503758f62d39))))))
(br 164
(br 181
(br 152
(pk 7 11 0x89024986c38ba86690e30e33a61ccd5fc3b661cc30bb956cf856afe7a8ce8156bb976569e21622ea619de69816ace9e216a2ea3aecf97a699ce0419deb782d4e72ec2d26987048f02dc8b7040b223cb17956961ccd1690b51e95a4286558f4ad302b0e15a2d5993c4d5)
(br 127
(pk 7 10 0xc73cc73861ccd1ce1bd2ec34e6a8a50b1335a9394b70e703448b3cccd0d50c39bd22d693c423e5d8d39160d22c49b3957b0d504598e2bc6a99a0b13c42bccd0cd15ac0833a5799a3b819a44b520de9e23e82bd9d334c0b0eb498619a60419d2c4895fc15a2942b4cd2c4e52ecef)
(pk 7 11 0x34c7283c615382de8854d30d305a9a62f6352c395e4d9e6394d5039279a86c385587f0a9c0a5fcf334c1120af2c444bca699cace8d08b1077962e28e0aea1a60d315a5ab8a354152ed865d435bd755dc1525e41a6a183883dcd323c0ba9525596244b5ef68ee0ab1ded78694d55e57f67cf5)))
(br 169
(pk 7 11 0x30c334eb2ae0c0b3ab495761c3d432cbf9d67b85d58f2621572b45d41c49b2240a921ceb17f3d4f704799a1815d4bf9ea5aaee23e4c46acbf8668f73557765c47c3343ac61b1e2eabf8aba3ebb9316ccd30d30568b5664699e239d0b)
(br 180
(pk 7 9 0xd11aa3e80f33bcaf674cd19303ad936bdc50ff675810ceaf6175324a18569a67585d4d11aa3022eac786f4f15fcd33d41ca4382acaf0b534cd50d59e60409aa799a6162224e5674cd5dc2fe6986d46d3540c93557f0d2b5eba85fcd30d317f2bc68c335935dcd582cab06995a0d35dcd50d28d29a6568694f7066936699aabf8c7825cd366c3ada55d5df0439a616a1a62d4b13540ef3547a4816accd67531)
(pk 5 7 0x6f4d30658d37041ce69b3e04d88f2f4392c799f50cd35dcf5))))
(br 156
(pk 6 9 0x4395735a2ae0ce97ab19d60bd58d311bd7f07f9ce0cd6746ac3359d6a40694c4c11673dcbd3ac3acbf9a6cb82f46382957932ce51ce2ae58c7980fe6397a18e32d63394cd00d2ce97e5e85e9e619663ce74c50b)
(br 169
(pk 6 9 0x11f06f5fc2f47386051f34d970e742c1ab32460b820812f59d1ce0cb6bc675c1047b6e1ee5c42d58b65d1f34c19d34cbd19d0b1ad617e5e9aa7880fe4397e63ce742d69)
(br 163
(br 180
(br 106
(pk 7 9 0xf75fc34abfb1e19a0f72c4c13d463ca58c785e99a32ea5bde578779fe16225415e588fa03e95ec7992d486085e9a63bc1a6609ea3fc1563058f0ef3243041cce71a4af76c12abd8f70579e65e82bcb13d419d2bc8105793e2d4b139d77)
(pk 7 9 0xc12b4af0608deaeacb97a0bf95a35a779d665832cc11b50816741125c982578de8c13accd015aa1b8a32e16abbb3a578674bd0ad1752ac332ed839cb55dd9d2bdaf02c4334af76d6b3bc1621e21752bd972f5ab0bd19ace8348cd9a52acf55fcd3))
(pk 6 10 0x34c182d586983accb3247d6a43ac304d3034cad2e4d566462c11e7c847a16cf832c65ca195e286c79e66a850c354d32bc42c356579a6cf9ce17516f50c2b5a52e4eb5c567))
(pk 4 6 0x18f33473877861d693d42eed79ceb594b))))))
(br 186
(br 110
(br 172
(br 230
(pk 7 12 0x214c10f90579a6619221a57440d3245d16a434cf962c23e6190b31c18262caf0bd0c730c0e242874479674af694d506049c9222dcc54dc2bc408429820c31d65b90b5bc2dc34cc32166383e8ad0c30eb39c30c3ace72dcc54dc770b71391e62723cd9b27c62cf90d33d405d8da7cb1e216b78c70c54dcc328c22ac588f98f09cb16d79a642d53)
(br 62
(pk 7 10 0x13706892e354d30bb39c50c1432ec25cd31b42ec2ed4364cbd3d44dc6a8b7851a6e28e6a831e618d550c4e4354e73160122c354354d31b50d5674c56a41371e4eeb6a1aa4dc18e5eb3a168a48738d53bece8738d550ded2dcaf)
(pk 7 9 0x143055922e08286b495e057912a199231e1c13e4d30cb96e8f87c87cb6a1226aa865ebda05dad25784083e4bb34c2dd1f0911aaa197a1020752bc664205b9134913159d0a98e616e608449a62a6304e705591f2dc1cc5d82ed69355432bc0bb2ac890c133664c2ec2ed93355433d4d1)))
(pk 6 7 0x1fceb062cf55fc156bf85fb16c79a62a60cb0ee95aceaa67586e4a90d50af2a44fc8b34c5bc169354af5ad433d549))
(br 94
(br 172
(br 230
(br 91
(pk 7 11 0x3fd7b15b4dcf31f4d90913ac28e5c9aa26e2d67f818a5d9fe18a5784dcaf0ab3fdc11841b27f8ee34a5cc2e2d28314eb4dd972e4e706095e06135421469972d29f20ce9b24d8166d29d6568758d922a31e9c85edb518f4e44dc56cff6946175c3445bc9b8ff364a31791156d423ead9796943acd98dc981366bc83153756dc52e59b)
(pk 7 13 0x54c9cb361aaa1837a3e9fe1a52e4d5030c2bcf3184d550c4e41865bc5d8c27a82e4c32a67586c85d86ab82cb857953454e73141bd184b90cb1243542ace72ec4fc5c82e58f32d15061b1654d3934c13f35471d156d433633edc8a9b4662b0213f31430d371460b598ad28bdba223e23ee28529eacd972cbbd617254c9c89c89c8f51f4d30d550dd522c3140852e4f71766a86a9b234cf9))
(br 206
(br 161
(pk 5 8 0x39c3441f2d29a64493918f0ab64c1865db7a0c310a6c83e8122628c2739764f825caf3dcd5)
(pk 7 10 0x9b09b184355690cb1220af4dc890579ce3eb823361a27f842a6e14e0c7705730d566c7d7b418e355691ca2ee1f2b9b825687293718e13763cb78b7bbe0e52b5772bc31c6c8bb95e7fb4a0354619ce309b206139c1ee6a85d9ce2485d8612a66c9021d62ee0eb4dd3939c9131455c2247c9ea0d9063a7e308fa0af5dc916041966a97635e2e654d8f4e4d3))
(br 62
(pk 7 12 0xbb9430bdbd61736d418f34db5525151974e42a632e7398aef85e4d50d50d939cc529c3dc15e8a9e61ee1571b363d153cdb550c8b05d9fe1aa0ff2ece731417673a86c9812e4f9721561724b9aa1fe15b2f26c93e7983fd7713f069b1e8a84d84d9b25d9aa7281772ecc50bb4dcaf0698fe2bc2bd39069a864b9721561b213f184c52ecff39cb7)
(pk 7 10 0xa98525a30d947ce7047d496d43fcad3cc5d8149286d29e6394ad0698cd96ea48c999b0a71af77d974c41025c8348c31c12e4ad50db506a8b91710409726ab6a7b8b983fcbb0c791f355b365ce7314610f90f91943145c86caa61767c85a32e1b363c63c63db339c63d5364c810b92b61e634869aa60bb354f92b579))))
(pk 7 10 0x3641fceb05f8316e691e7ab1e1795fdb334c858c08604f551c35a6e4f55ac17b3fd6b10b08ab7a32e7aad6b1c021bd181174ff2dc54c1d132ca92867ab26a4816f684f918b5a462d570e51936bc3fdbd0d30d33cc1fe5d9ced6a92b585e4e50cb8c9b8245b5e1a6d685bc1966aa92458699f2ab8bc86057969cb9ace37a2d41a4b8b6a0b50e55ed933fd6951d31))
(br 214
(pk 6 8 0x499d60ab316c79ea6983d56b0589ca0692bccc9aa0eb314ff51d311150ff0d31a53dcd54c42dc7a8d11310bb08a9e698ad26aad60eb1393d4d354d49)
(br 206
(br 172
(br 98
(pk 5 8 0x618326638b49763c9aa7a81aa8586a9fed182443fc79354c73bc30ceb)
(pk 7 10 0x31e619a61a235430d3975c3bca19395a431c6a8eb0ef3fc2dd393940349869c98232668bba1f25dc5dd390bb18f32d9302acd373430cd10f93942161f2488d219350c79355737041446984f8d79861d4ef0778d31e41243bc3827a8fa3cad20c72bc7a8698ef15e0c99e6778a39a67a8f2309aa0d31fe5585dcff0ff0f40e63e49111406f2bcc70b79f2659025b81e87447d2443b2229f21e4d5395a5))
(pk 5 8 0x1570d551c32c5bd990d552439412675862d8f3d4d307f9caa4aa6e885a4d30f935571))
(br 172
(pk 7 10 0x32d9305c9ee31c30427e8598e68863cd50d566c6bd8107acb9605a534cf30c70609e61812bcc73445c4ad9aa77818e6196e18654c6091631e2e434d535e4eb0184b91f42e4a5050d730a56bdd12f2348a486a8c20d28a87fa72fc85b90b1f20c21563e879031d7364dd518f0a1ae6c98d26ab822e66d442d49694e5)
(pk 6 8 0x316c79a6c08b480d2729feb58c090b54c35e1eae090b54dd15240a4b02798ab9aa2ae524e55ac3e43945e4d362c394ff05a9f2386695790799f2ab863d715a4d551d31))))))
(br 152
(pk 7 12 0x1e25e8cd073b2606a9e64099a078afe698789cacd88f8b1afe2d60bd19a40952cbaa6bc877834c354813c450ce51432de28664c5ecc7861ade459e25e8102244ef6e418677ade66a921620dc9ca66ade19a2b4334569620692f40d25e88ad69aaa3830c204cd18728e5e91f34d535a454c6a8eb0eaaa60d3225690a39530cbaa6758e75a4a92f429654cd3051cd354ceb03556951cef33571)
(pk 7 10 0x204cd03667290266824c4098a08163cd33ad691530d08fa2b5770e5069b66a98d9854b721a63956b5dccd1a90728578e55ad6f0dc879a7269aa66682c4122fa9de668f118f063c87334d354d635a454c2bc698ef33454ceb60549))))))
(br 104
(br 162
(br 172
(br 181
(br 161
(pk 7 10 0xa49cd02b4dd2ed7519f0bb43d730c5a1e29263d7b695990478db5dc0af2dc67aeeb182c65b9a60579766e9868781ba16ebb976579eece8e48dbb3a31e675751772f61cd5eccd1752f678b360c591ae682ed00b82c7867a92d2b421cd5ec3c57518f0cd0e50e52359d02bd675ddbd67d7310f1971a767cbd9a629221eceb7a08d674f769579)
(br 119
(br 215
(pk 6 8 0x22ce70cd18e37a1e27398619a18e3e996528458c10c158439d4d1931a62ed1d2ac1ee6386957765c34c12a5d96e8e8224c30c3294cd2bc34c61818411a6a8f23e9960bb91a5d8326bcb8ac080ff2edbd2359d1a4ad)
(br 210
(pk 7 10 0x186b295b030ca73d40d3594934746854d62c06d9a65c8b2a3af9819e235491652e4ad6f5790cf23a0d3186578cb2b44fc608f7055cbb8fab99761861865d9a64685783a85d8c1234ab0ab1f43344686995e0fa1a60fa5d91a5591e448668a691a0c227e1ea5d8d3234ab1659d)
(pk 7 9 0xba88e8c9b52c58292326cb95adeaf2030cc71f5971810ad2ed1d1992ca66b9a1752ecc9823424c692b42b4659932ad5b19f0bb64c254244ad31d971cd09167439acc8448ad6747d065db764c10f17764ddd6dd995958b17503359f735a90cb831dc164cad6f41f464cde91a0235bd2b47d3959d5e573)))
(br 105
(br 210
(pk 6 10 0x1ea1825599a0ad5e443c5ed3f5947304794e39c21e5dc8f0e65b87a93f0f51e2479561ea3342b6cc89f873aeeb28e6e0865cdd165585ed2342ca3e83d4cd3046040ea79aca56856d81534b9)
(br 215
(pk 7 11 0x11d2b45d464c584cd7742b5bd6643325b8cc956334c9b3a073b3a2e58119962c0f74fd8133ebf839c4a8b291ae696705d95aa4af63320ba9ea558cc8ccafe5b976e0b4205599a5c8675bd2340c31a48f0f1234ad5e415e6187a82347f3743d42bce5057374bb2dd97)
(pk 7 9 0x12a08f06d24cad7040af2b4cbb3a302157675a1534f10579ba0db4fc15657b7e3f83f8c98cb2ac2adc156c0ae5bb2e668cf8cfafe59455c7250f19d67d79024c691f42eecf95615ab286f4ad0ad5d57970443c5b85c98633a33acc99a33a30cf165d73)))
(br 91
(pk 7 11 0x10f2de2f2b1864ce6b822decd85d85dd9943c43d935cc9101ee5da1eb9831cff64c5d41baba8395c937abba9237a6dd7958daf03343f9667f859c6b2bc22c599ee2de32e1b31acc32bc3cc302a69667b83742bce520cbb6bd7b19b02359d5e56f06e98e43d930f515ebd833cf30bb5ec87b7a0679febb83f8e095ebd8674d50c139d0f6643cc1ce598f35ec19a79866972c0a7e0b92b4674c08f31975cd4d046ae63ccdd3dda5)
(pk 6 8 0x2ac6187f8f72cc0cd735a11651bd59c734cd0deacac9b3211d77458dcd0ab95adeaf2d787385d9561676642ce679766183d4ff0609ce9f8f72cda5)))))
(br 188
(br 86
(br 52
(pk 7 10 0x3fce50db0a5820d4b2bccf394296608f73cd430c10cd39447430c49aae799a639a19319e8eb6a0d563c3545cd1d64dbd02aca35cc6f4354e51f59d17f01d5bd11cc11c41a62885d8ff30435ece8cea963661fea5b2603fd936bda37a5bd23419a2e6334d347432621ed7aaede85cd6f15764c1936bd576f57d704ef)
(pk 7 12 0xc110a077982de91a0856941864986510a5283c5bd234311bd0578ea17d3dc32ce5295c90c70ef2bc2dcde9eed28c233a326675bd0f70a19ee3bcaf6942bc168675bd0579deecb4a704090778f16f467815e778579e2de83bcc133c5f4de972d28deb823a83bda50c30698ef30ca319e1a62bc1a6ec82bc9f1861862bccf7a5cf6959d06984f95e77a3a288bb83c4c3069d633bcff6742ec36c3fcf147c0d40c2789860ef2ecff32dbd23479))
(pk 7 12 0x50cc10879820e669b4a2c634cf1069b3e55c2c6d799e7780ab3054b0e51825d9de7f850cbb0d79767b85982896e429ea1820ef0778d2de9aa3eafa0d0bba704351b55846a8302b09de17b3ccd929408459d64cd35848d4742940af075b5063caf1a5dd1471b258dcd0d2b9a0d20d258c356748d046bb25cac20b714336d632141533cc850f31cd0ab88f6d4ef2940c313e77b3a468d216e1ea0f3067c5908b2ca1c956699eaee8ea234b9304cd))
(br 209
(br 161
(pk 6 9 0x47afacf95701e257afa67af61aa0ab16ed78abb36ce8374d55edc91772ea2ee78c23e0d3665495dd7b5f5970cd8c60578cd55cbdb36bb86757731e19d3c59b5d5a1)
(br 119
(br 71
(pk 6 8 0x18f2ee0c363cbbb020bb474c08b2b4a2c633a58d5b5f4930ff2ee1728e8a3834ab7acabb82ac61ade23a3355763d372bc3043357d06099a0891f57d62cf5)
(pk 7 11 0x33a34a28ebe9260cd2e45f411a5199a179ea0e0b02a68382d3adeba84742dc558cfb82bb95e33e474cb5fc2faba8126698af51d4d62c15eb98518bb85dd81177694792545dc51d732354d0618e50bf977254c72ac1ca458912bcd50d50bb30c0af184d532c6bc8e83091a2ca08d67d731775f5c11a4ad6747d))
(pk 7 11 0x32c1fcab3fc6645bda50cf51d8b06e8cd6651f09f89f96f31cf306eac29b8b28f70f75f464d771933820f733d9d5bc3dc4fc5f56f4dd9723c0af374a30bb58d1f2dc29c23e519b614b14b2ee51a3e55855d1f30c2f68f87f17b5dc5ecf3058c8f63c52d1f36c35eb18674f517e1af5dd1f55cc30cc5cc11e11e569b62fe34aad956bb82ee47ab61772242fa2ee3997279a3e61b3e2f619aab8326bf8bfa7e398cd5944fc1b2595c123d5b474d3)))
(br 119
(br 161
(pk 3 3 0x31e29267577)
(br 197
(pk 6 9 0x4dc3344fd812fa0519b6a3a960a715e332bba96e99a6073a7e332156a3a9669b66074d776754b073b32d7839dc15f5930d51b564c704c0a9a28e28ea688967434e5357d1772de0d31ee5f8c151d9d16573)
(pk 7 10 0x19317d56c14634caf063b2618e619aa2f6296b9a9a16f64c8f6bc17d56cd30adafa5bc52c7a8d35dd930bb8bbab6698bf8a5aeed98694585af47428ccd64c6b0b99562de6182bd7719f01163c92a57a96b9a9a0618bb144af09306123424dc11a4ad1f59d)))
(br 161
(pk 7 11 0xbb1a61cf30c34d9f63d9d19f35e6642aeccb4abb83166e8cd6657b0cf9ee352de834d9d1990d3675575dc34c3c4ad05d92a6aaf6be86958f1a514b525770d305d9823dc52c63cbb744d50579ce30cf1015dc15ccc983d4738db23c35e479b2a5aeece82ecf71776643826a8c9b3a0ad67577724186878698bb0e72bc6f4c355cc9b5e19b0b339caf04f9ea38aa4aee1763c4c35ed7d65c6f4e08c5b9a37a3926bd9d5dda1)
(br 105
(pk 7 13 0x14d15a2ca19f535772bc54c17d17cad0399222344799a8f807f1c47d5dcaf3c45f46685f454c6d3745f4cd304f50bd99317b2347323a5b8234cd0bb0a3334c103e8ad11acf857af6789860c58de12623c234bb47cad1ea6d85582348f2cc6a4234c11772f6a6972126578be87283e97233a46a9a7882dc9111d08eb665792a3940fa8e86949505708f24c181244ab08f24c391f54d2e40a68c11e4ab166ce86656134a0b35fd4b4748d1cce7)
(pk 7 10 0x1931a7734475c10dd0e74fd616943946691d68419a474b30b3b4a2ecc36642fad983957717356c9f8679eec084fc2ed1d67447831d7310f5dcb364c39e2cd6f2b62ce2cebe887aeed986387fade09b96660aeec984744759d64c21e668af73c43dbd0e1b667bae6d282ec59b660e52ecff18606195e73a3a0f72cccf5ecb7)))))))
(br 88
(br 188
(br 142
(pk 7 11 0x65aae31c11a6581cdb324c09364c8d2fcd30d50da98f5dc58ccf17c2a42a4d31763e8c385d8d35f4b18e0851d7728c2eccf17d571652fa1e6152b9854afa698b58b1aca0b55ac3bac9acab9856afa5d9260cd1c43342b46d124548548d317607fb564199a3480e266b9a11ace8b20c75ac0de3895215a5d8fa6580d3146b0aee1613354705a8f2ce86a14a1720b951ca33344d1472d65bc34ca916b2ec7d2bcef)
(br 190
(pk 7 11 0x728699de3a80353946933439452cea8fa0519de3e9520669de3e87f8ef6f4696c4710bb0b50b92ed4308f04798ea59de1ce07d3dcbb04b95e778da6a83c866a860d365ca19ca1ca0de87a3e8f20a511c668d27783e8b28f201a8cd34ce505ad5b32c17652c6d19ab28478a514717c594c355cef1a5c101e4c331c6985c8368368691bd1963cbc60cb1e4ab3be155b4ad)
(br 178
(pk 7 11 0x1e6214790729fe0ef0ff394690a58c334c797041e48d0729fece95a07f34c704ef0ef58423e7982359736611a5c8568b58b5b1e1c4831a4ef6c41631fe778da1deb0bba0396859d3341a63959330e1933fd4b1930deb3264db30e69e6d08b387f97752d9b0d330e1e61fe39c7152cab6c41fe728ef08b11c3664587f8d2f08c98f0af62d619e51b42cd9876756d)
(pk 7 11 0x34c2ecb51463c9bd04282bd6b16b0b5a92389ca36b36b685b4ef10a0933bc2daa985256d2cca539416d1a4e52e41863787fa920d33cc5acef32c792b408b32c779520584a52a6c388f9a67982ae69a8e1a6b59de2ae28e2cc698e2728d26685d8a195e1767f87980a3675af3bd6303cd4952d6d5dc1ce3dc34cab0f733a17f34d495ed9b069c395976c42e4ad7343945685d82eca92148d675af5ac2345483fc8d0cd2a59d51da1))))
(br 164
(br 181
(br 161
(pk 6 10 0x11d11ae29875bc0cf5eda15b41ba5d8e51ad352b7aea3921a666887834cbd95e7297615e2a5a100ab2bce567c76d870f70e515e36aead49c95bd7d)
(br 89
(pk 6 8 0x7383d4c71a61caba8c98a908734d7d65c5847282b5a123434c7b8c61ca1ca698de842b3a16f67561235e95ec33433217f6c587595610d30d095abe8334334e55945fc334e56fd876756d)
(pk 7 12 0x19a7a8234baac608d17558cef30d971a11e61ee698d08e6acabd869aa615a0bb595612347d0cd163066acac391a19a2ca468abafa3262fe332d7a7e2fe1cac097d68410e9f8bfafaad9a6d981a66688d3bc34ce703bab2ac65d82dccd34ce55ec1b166c37e11a44b621dd3959961d65072856b7acdb42b68668b19872341cad78234ef30d970bb0bb30c1567299a07bacac391ab691e1520f32156d06397d5b42b4d354c09f9a6798e75848d1f59d)))
(br 178
(br 204
(pk 7 10 0xa59de14b079a96ce9debb81e6bba96b686a9610b70c6598678de91a8faf617d12f18d7b0bd97d3cd9d0beada4785dc5f57534c1a6728668c6bda3ed187296d077afa6a88e96d584095125bd0d30d3394794e89de44b3ac384757319358c54c73873866a3e675b334c6f40920fa7f99aee80f352daf5dc11ade87748d22587674ef187058cff61d9d5b5b1)
(pk 7 9 0x11a11ad88738fa1b139c1e6618cea3ad99a611a11d6742ec8d74423ace8354ad1c40e547dbd0bb6748d6857b08a8490ad3959d5b423a2f6f6b3a19a0aa6ab4233a1ce3e8668e70cd23e27e52d9d6ccd308d0cd4741fe4686a8face9de30e03948961d616756d6c439))
(pk 7 10 0x79aae0d33cc50c6fc11257b0ece9deb0824cf30548fa2f6c3ab6be81de66b421fe0690ea668669c92b57d6746745b5d1028d9b2dc215a37141e6bd86a57b50c66cbd879a86b7866a3ec7ac29786e8ceafa1265d46acad8d791f65d7d34c31ed78c7ade1975cc2a5750a93920f31ee438c36a56f5f5430394ff0ff66c0e57456f0cd152dfaface80c355d8f6ac1ca3dd7d5bd435b553)))
(br 204
(br 68
(br 176
(pk 6 9 0x3745ecbb8adad6ce83359d0b99a6d9872866a8eb5b5a1e616b2ec658675150aa579de8e8b6824d6d0cb334d30669a631e19aceada7288e833442b5e19a2358708d0214cd61d6d23d9d0cd0cd2bc2ae5ad8724d8b3bd65)
(pk 7 10 0x3bccd00b4553743bccd5f43d41fe7799ab68674ef0c3ad616e30e1feb98798a3334ef5945ac2dc5dc595733bde36c56d2141de9783748eb5e5b81ba7a87233e27eb9926b5833ab28fa2a6b685b9ba2da17d4bc17677aca318a1aa6d182fa4983eb5e28615e24cef2acbb5adb712f2ee2fab2850d7d54c3946980931f4ef2e43bcf52ed6b64d75))
(pk 7 10 0x1cd3521151e45d9aa16558452c1de638684ef1e56b2156d1612340b32344fcb705b5b1684ef214cd09317506691ab09de8e85f4428214650a42dc3cccb0290d887a0a5bd0ef2ca0a45acb3829684cb5f4797041ca4985d87b96523c5ad430a50c71ee52da13cc855b4ad))
(br 212
(br 84
(br 186
(pk 5 7 0x3fc53425e518fa77847c2bcef11f05721ce71f41f4dd34c1ba9794d0dd5acbb)
(br 190
(pk 7 10 0xea7799a1121ea4a9ba1ce0d324c34ce70d3375810cd3d42ce6e8375811b4790d7b0e11f1f48e9a61de0ff1f4e71a42ced5874d672d6c380cd3bca34bd633d41ab6f47d0930d3375810a18fa7a8f2d88e230e58c50d7303eae60de0e6579a673854c5fcef61c2a6ee9630cd0d339dab6c59d14b0ad94654d876054d)
(pk 6 10 0x3755300d4f523a2de2a6ad8b591d15361d67374717141ce1d5a110ace854db309fb8227e61c659deb5a9a2ce1a615ebd8c38678e2e2ad619a7155304998619e57839caf0e715e37857926218684af0de24cab5356d)))
(pk 7 11 0x7790a07512a1961e4738fa69827e61d6b1f4ef5358100228e6698bb1470b59eed790a3eb82a6aea0e71811547d0bb0551763e9aa0d31de6687287799aee834c738ef0690ef604f71f5c15357d03dc8754c2fed5839d7f6854d0b59532142d6c098f5348f08d19f3022fab5906b3810e699ce16b2a6429ea1ce19a7a9062d65f40af5ad8718763c61dab5357350d6d))
(pk 5 8 0x1d50af0fa6ab822965ad6d16b04b9de6687296b1536c4be85acef0bea9647ada56b0216b5b561)))))
(br 208
(br 28
(br 188
(pk 7 11 0x17529412f2aca909712f069956b2861861869c4721cf52a4c11d43899a06056b5b408b12e249de474d52e430c4bc34d1d0d321d7f1462d6ba9523e816e79b9a38ab683956d1932da3942ca558798a732ccd6c54902ec1cab292e5985d8c32ac7935473405d97226ad65956d065956176b2869cab0bb2ccff07fb9e0e76bd6b2a59d3048d)
(br 164
(pk 7 11 0x7751d1a31af6cc67ad60af1cab5ada1de1de5b86e8618ea14b16b2bcef16b39c7d2a41ce8e82dce502bcbb784dd5ac955f412e0fa519de0af0e5296b68fa0b73bccd2442dc8e92ab284a82f6619b2b6807396e69b5e055b5e4699ab296d6c4710e5052ce55ecbb0bb0c306198e0931e4bb69cb75f4d5)
(br 204
(pk 6 10 0x1650b291ab698209511a8e84aafa16506f0553cd6b0e70e72cc292356d07347d5f4d505ad6d1f5752e44743357d18f2ca68c55cb28ab6c56d16d1ba2cad186e8da96d1f4bb17d1c15ad935d489)
(br 212
(pk 7 12 0x1e666ad62ce63d4d0e70728fa6a8b683cc7d3354d1eabe82691d0d5bda1e630ed5861d4d47df11f57516d01ce3e9deb596d535811672d62d6b68a581ab34d7f1f4e71babe83345ed9d5ac3743743cc59ce74759d07904496e2a867434cb1bda3a99a7aafa608c38bf96b5b40e718732cef5ac4fd6d6054d08e94a0aa6e8b194d30e16d6056b1f5752a412ace94d059d7f52c33ab5af6b68a388e8529ba15e2f6528a696d2a42e4bb1f56b5d4d9)
(pk 7 11 0x710a947412a12a54ad6a6853418651af64684a892b288e8549baba825439c2dd7f1f56b04757f0bfad635e1f54d5eca967408d5fdaf1820798971f4b905198b5341462d6c396e1863fcc16748d5ec08f3051d03cda50d796ee68fa15e4a833a5b8fa0b725cb92354d34d6516b0b18a5867594b591a6080fa59d7f073b4ec5a96a68b58146b296b234c107b9ba0469727b9e61ce3954b5357b5b5e9)))))
(br 40
(br 108
(pk 7 10 0xb5866ded0af0b728dbf2d6b685b49f3041e629a59af623a1ba6bd750c7867ad65357b5b5430dd18216d5ed4d0639160f32da6e9ee3045ac3dd6d535a52dca50cd051ac60f73cda56bc1a535e479860c13cd1d34c2fc618618a73fc59c33cb5b3a5baf60b70b73d43d5dd2143cd1d0f30bb3d43ccb582ca4faf67f982ceaf20f130c3343fcc127c30c0bb3fd4b27c290ff0ff0a312e146df96e2959b16b10a2d6294294ff3043dd4d6957b5b48d)
(br 164
(br 36
(pk 6 9 0xb706996ece8ce8ceafa6e869a3a0c33cc15e3e9431932fabc9de03bcaf6bd650799a68e8618579de2ca166e69cabe8e20c31a6778b2877b9abd82bd6b50c0f272833d4b3bd9d5b4ad)
(pk 7 11 0x16d2142ec1aa5d83dc69af25991a0fa1de7f8c32b416eb596505d86196e6aafa0d36740e765cb75948d03ccb75948e8d5afa1de47430c69aca4680d53dcaf5ac18e34cf3595a52b5af11d2ca0bb0c32dcd55f42dc5b416e6a9767f91a1a630c2dc7b95e18608d2cce53fcad5ec79))
(pk 6 11 0x5b42157502ca7f87faf66085d84f8b30bb69cc103cd65304c30699662ecf56748e91a0d30f116e7fa3e03798634cf10ff17f5ac28d473bcaf2b579)))
(br 16
(br 188
(br 142
(pk 6 9 0x2ee32ca934c234d903a95a1541630d32347d32c28c1f47103e99607d32daf0e2b1ebd95aa495277804388d6747d2a4d308d364e7)
(pk 7 9 0x1652dc25c579de249720e71a665c51b3a5482ec2156b2a436c5ad752e56d02d6bd9866c8658549725ec8516b16b3640b95ad7b2a4c105b8b205bad6b1839c7fad660952ce91a2fa10a1e63aada17d8241f41348d0652fb048620b28eabe82dc850f31d56d124b902bcc33fc58cef0659fe798ab84284299e0ff32c8d67439ab18699e6a4ad60af675472a4ad))
(br 178
(pk 6 10 0x4299a1a62dc2f66960916433a609124688e88d0d7ac60e51c15d47d34c6a856856b7a0b2b691a5c88e88556d2348966433a47434c1f4ef2da5689216d6c42359d22549)
(br 190
(pk 6 11 0x3620fa704d503a9753d43d41f4e767429a3e83c45354b1d4534788fa738ba94d47c7a972d486088f92a0aa0c45b4490497547d175225990b595212a6a82b439ca91f41f48967549)
(pk 7 11 0x4742dc549ba03e8896d51d6641ba19ecead61433646bc1a68f86eb5ec3952a6b521ea15ea49a319b63c2cea598f19d31e55a9a01f58b2e55707d10a11a60b3231ea4869822c22d0f30c69b7a1a665856d9f0cb43cab19d0e0acecc867855dbd675495ed9b5ad6d))))
(br 70
(pk 7 9 0xb396b1570b9316a58a18c5aae172a5af6a6815260ad60699cea598f535a90f515aa482e4890bb16d2e4793b20ff67429628c555b4ec98211d6bc3fc1ca7fa3e56a92b28193734e70c3362b68f2196134674a907883997630d9d0b2b7a1767f8c332c792b579)
(br 82
(pk 6 9 0x4746e952292b680fe2bccd2a5790ec8ef172d482ae6ca3abcaea08e8e2548d93040ca1895a14b0820823a83dcf329644ada2eaec80ea0dd244c7604a96a54d)
(br 58
(pk 7 10 0x352b69724742f2352a68c084faf21b627c5d4893657f2a45b4604ef16d5e424c13e24ada04f952248738b6b7e6bc916a54d2e47d0a90890f31ea548e219d5f41867795e33a5b4ec9b2a685acf504f834c352e4f55f4c13343022485f4ec877ada248618699e20ce9867895e3c830cf1057a5e33aa392654af21ee27e3bccd16515e5b479524ad)
(pk 7 11 0x2d612e698922a430d9d049a9ab283c8ba912ec82da248b694b0d316b6bcef5347d0449ea33439c7541deb596d6054d06f18e0c368c534c73bc534b5976ba8fa54b5203bc61ada3e92214b19d5b47d0e256a9216d1f416e388bf83f9ce2fece9751f4a903956d04f849ada2497218634cce85d95e548fa1ca0d315e8e8f12a4712b579)))))))
(br 52
(br 244
(br 188
(br 142
(pk 6 9 0x6c8ce9a608d34d6119d04594a6694319d1652e4334ad023d932b5bd34cf308d0af2941763eb3a35436a3a88d06a4af5aca55841a6b5818ec38c2b28b185acf334c5acc764c1a63ccdb16b294cd1a30a97057d2b4ef)
(br 190
(pk 6 9 0x1821ca56858cc133a33a3e86087d15718b15764cc716568cad704ef019a5487795a21ac61bd33a569a302955762d1f54c5bc292b7b46b5a860cd6741ea5486d87a956a59822ca0c13be152b56d)
(br 178
(pk 7 9 0x3260c13cc2ecf50c79e66182ad4b0b3872b1eb99767fb3a0c1056b6ae699a15a18615a2e655b6646b3a6984b8305b5060b6ae699a15a055d8f30ca306f5cd17c844de8fab991ace9de32637a6085ec3fd67304146558b5af6cd9876756d)
(pk 7 9 0x64d531935ac336d986bd530deaf616f3059b5acc31fece82aed98bdb36a38618dea860612ad6d54c1ee798728f70ff69c5edaf6745ec64c5257b6bdbd5acad0ef0f359c584aba8e0e6143295a70db74d530a50c0b9a0bdb4ece872b02cdbe61af5ede15accd))))
(br 164
(pk 7 9 0xa1ade04699ebd856dd761d6b1b10699e60ff235d15ec2341861225d91ab09deb28b585bc2b4c3b3ab59dec085282b59d16b0b5b3a619a6bd8b58e48ce8389aad4adea1afa1b13cc336b2ac22a62fa31ea9adea18c796b07991a5f42fac9aa6b78728235610e5656756d)
(br 212
(br 182
(pk 6 12 0x33ca985ac2fa5ac63c2d6d8b0ea6972b99dea18738a99bab3b7e2c22c6cf86eafa2fa1b22686c99ea9ade14d6045bc35ac3a9a1530c332ca95ad9d0c3a9a3026cd6b59d5b)
(pk 7 11 0x51cb5b8a14d30c093375c533a36613f7056b534a906186ac4fd6b1f5c1534b934c0c330eada9a04fc56d875ac7d534b93bd810cd0cd07d535c10f514b0af45456d4d1f4ef07a99a1de0f72bc2bca59de3e9aa1de47c52c39db16ad4d50c2b6c38ad8534c359dab02299a0e22b6a68fa182535c13bc1e25791f097ac659c58c58d1f6bdab0ef5bd430518cf6741ea668dd3057b2a57d))
(pk 6 10 0x16b0cd0cd5845b4e295ac082a66eada01551d39a2a6b69ba548e203e9726186b5bf5ec67c5958b5b54d05ed4d30c10a24cdd0d79865b45ad7b534a9674d9))))
(br 232
(pk 7 11 0x548529475841ba34e19e55982a98c3a9a1fe3346e83d4cd020ce759cdd3040cb34ce715b2c677a9abe853450d7d1f43d4dd069a9ac3aea0a6a86df8a6aea1bf54c33abf9875356d365a906e952072aface95a1de0c73cc7794a1ce3bd8f58434c34c374a95f4334334a95b465c3759d2fa31e6b4d887987bafa1fe67b3ab695a0ad2a47f878b0ebaaa612a15405d9ca7faf6468c3879856afa08d52ccf6756d59549)
(br 188
(br 190
(pk 7 9 0x7b84547d3bc2ac6d9825c85b47799a2da2ee778b68da6094a1a615350cb69ca286072d653059d5b4356326b9ab6173362d58a5b0eb2b827795a0b19b6668619820da16d4540cb30d156747d39c18e774475cb58c15a8e8e61774742ee8eb0e4f84bcc712f52ccb3bca9)
(br 178
(pk 7 11 0x60bba4741c427d7b0c177419a62cc995a8e9de19a19e56ada1b61db36dc107a982ee91d061bde29651c2b465d6b28ef78fa163214134c177432e64cad474ef0b394b66c296cd82eef9b3661d932ad6d6c436c2ced88dd8c3b96f095a10a2f628c1a6b582c6bdb9a7fc222885ac32cef30c37eb6827c351af1a76ede10a5879bb6458ad7357b3fcc12359d)
(pk 7 10 0xa96c42c26c5cd0a50a9aea54b6ab983348d6743bc584aba8e34e286e9aa615355d6b11f0bdab625e1dec3ac2c7bba05acf569ca91430ef17c5ec56cef2a4ad17b1461562decb8bd85bda76bd6b3048d6741490b799633cab54c2f6ed8c79a72f6c9ad6cdada28615329255df534c29450caf16b34ce7064dab1576bc15ece95761d770d35acef475c5)))
(br 164
(pk 7 10 0x2da2dac7b5a16b34c2ac1e6b2af60cd595872359d0c799d5b4152ce87b8389ca19750e192b57d72417b35ab0a5e2fa18f6756d54c18765d9d02a4dd6757d061cbdade4696d58450c3741f436afa54aeab5b522866bc50c6746bcd6b2eb595a28637a1435acad6b56d0db08d3bc0c38f36f4ad6756d595b1)
(br 212
(br 84
(pk 7 10 0x14a15347c6d37465c65c2a6e6b0ed981966985acd339c7d197375db5340cb56d6b16f54c3cc34ce71871cc50ca58c7b0e4f8c78b318f59c16761d5b2accb5356d167097aced588e8b1a5e778de96f0ba9e229a304ef31c4bc31d5310f39cdd5ac196d58a38b988f88f986b3b56e08b3897ade29a2dea9a3ea18a98738b7aa6d5ada25e53451c58d2f52cef6c57d)
(pk 7 10 0x14d30cd317b2d60d5986a1a9a468534a55d46d4e085d8d35343343bc668fa1de33407b8fa8f892a6bba1ea1aa1eea68fae0afa2a617f535ab061d7d6acc791e11a0fa5ac8359c18f5357318f2a6b78c998f18f0f361d4d6ad435b4b9))
(pk 2 2 0x5acb9))))))
(br 40
(br 232
(br 164
(br 195
(pk 6 10 0x1656756d2b44bc2eabe91f05bb6a1fe79834d1530d9d5957b12f030cb7a86baaa60ef30c4f8518c30ad34c34d7d1bc36430cef3fc2b42bcb52dd656bc16f67430c1ba5b8ef28d8f4bc6941de8e8618ff2359d59561)
(pk 7 11 0x6e96e16e16e4a82557d594d5023ad59162bd7d0579deb28a9857a86b68b28b295e0af5f47785796e0ef2bcff5ec792b40c350c5b5810ef0695ed374b72ed2f06958f6756558403d4bb594b735459561012e6191ab6824c731b615e619a61ca0af6bc3645a9e6b296ece8b297d0be9a611a0f256adace91e0d32b454d7d07285b91ace834cf30ff234ad5951f17718f2a6b681535bcad5b57d50da3))
(pk 6 13 0x33e669750c11bf54c61d4d1531e27657506687d0ff2359d019e0f30df93e14b3a7faca46982b697566416d534a5604d9))
(br 108
(pk 7 11 0xa3866ad62d6a68d30b58ff30423430ea1831c5b9e64590a66af21ee0b7b3a468798af335af033a6053f3cccd006b3fcc167579060b3acc91abd8a69a6b28c39c5181039a96df9c554c56c29414abd814abd91ad2af2e2ad6199199334850f319d0cf05da7eceb327f982b2837e50cd2b1ef19815356d)
(br 164
(pk 7 11 0xb7b3a33a6e8b6b5ab08bc839461ade5e5430e4b3a14333ae4b7e079715795b5530598c35ecbc83cda50619a6bc95a0850f72b4795b41a65782deb097b675433742b606186196eb7b5ed2b0233ab6b5a02ecb7254d50d5374286d28d2af21a55bcbc8f256afab5839c5ecc381cabd9767f91ace8765a50e70379de5683cc792359d5e565)
(pk 7 11 0x3c4af05acc139c7f85d85a8bb214f523434c1febd8d30d30bd98234d7339c13e7f9ea46aca0850af2b56b2a608d0c3304e75956d0579aa28634a34ad795e56afa0b72ca2d65799a35616e778b28f30a31e666ada42850c6751f6fc19a77a8e1876746ccadae6b58334f30cd3bd6558489))))
(pk 0 0 0x0))))))
(br 166
(br 127
(br 195
(br 99
(br 119
(pk 6 8 0xfe5fc2ac61ad212a16b3ccb49521e612a558930558fe24d691f59d06b0c32bc5fc5cc2c9722ca2a56924d8b049afe5a4c5)
(pk 7 11 0x2b4ab1490a9a923fabe1652cc3561aacb966dc96e2e62cc364365671671fd5f0d929204332c12e27c7d0af0acc365c5a56d2a427c49849ad2364c53c415a5a59d1651b21b2b38b28feaf832d6731613e09316c7909306c8de61824d670d916732c7d27c4365c59c4744fa7e0590218ab27c7d1a4675b4a90cead60d28fa2d8d2ad6b986e56516719d0d959c394753f2dcf3))
(br 159
(pk 7 10 0xaf33a3f8b482dc6b394e76fc23a578b485b9ca73b0611611697860cef39c2dc1a4c59de729262be334db0730736ac22c579e236cb30d507f27c0fe0fe4689f2cc0b292e46827d691fcb316e4299a03e8b608d6ac6b0cd181197335bf22cb7364f3)
(pk 7 10 0x891e216e0936e48d0932fe789ce15211a5c865c24d691b4669e26186286295210a669b60b3394186c59613c432c1e235a460449e2669861ca2ee1fcf12cd6b06b1ca169214695610309922445d45d5692a5b93c5670f10d52cc3c4c30619de16960cf11ca39860d7b18330d7758caf0af0f3173079acac59de1966483cc9799a0b93bd812a5b904f9960b68fe659e6395a90694c536c5b40fe59c8b3cccb3654b)))
(br 159
(br 209
(pk 6 9 0x1ca18151c5a48eb0630619d1cd7324cef03f860c732bc7d159314729ce12618a6a819a468a48ac92a07360c8d2dc8f39424c18ab9855862ae657a3a085324b4aca7797616507f08d674d92dc16d6ad8331cf3)
(br 223
(br 121
(pk 5 8 0x3021495ec7f0cb8bd90a3f99a5980d6b99b25b827c5b5ab5cc5a43d24989f5b46044f96e10a24cef60cc7)
(pk 7 10 0x27d810728b498ac09560c539c5a4778e531c35ece87790a15e0fbb4ab4877b52b9a965db06172316728674e518b3bdb90c59de348d285a4ef1ca398728b69cea5b0618e0e55b54b02347d5b45a4c50b739431418ec1846b52559deb997649816924c58449b66b997611a2dc2e62ed6d1733065bbd27285ec6744296e398c082e6b4b1660d6d0ab5ecf139cb3))
(pk 7 11 0x166292316b997615e2e679a3a039ae6539ce3160db8e673b02a382ecaf05bb3aa484186c9e68e8e760c3343cda516960c5b4675631e6c78b0b02b28172b08ce9752c212ac0872dc8c08b29721ca1726d836c46972172234b73ccd906951d5ec6756d0c70ad39581525a10850c5961605b9072b021833bc3cd7b6743943c48b2cd49073abe3027785cd970dabd2c1adad48d206160c25ea48c0aca79865cb71725d8302778f34bcf1325b1)))
(br 165
(br 209
(pk 6 9 0x58c0e71ccaf0bdad21695b59d32c234364c50d957cbb3c41652ec5fccb58c2ec39c33a6f47367d830ab51caf3bc39c15e479de1561b216560c8f17f47c8d2ece5)
(pk 7 10 0x1b21e2b68c0877b161673cd7b18b6ac8b1bd05d99a628d08b39775a56d1ce19d5fc1a92ed771690b6b3abf8e6b9865a467795e0d90a75ecbb04795e2e65d9de728b08639bf1d558c0b96fcef2bd81057cb9b02d0858d6d1632dac0bd26c859d7d19f16362d811a530228e7797b585b907996d05c85dac6c19de3487983e8cf2ecc96a5b1))
(br 177
(br 209
(pk 7 9 0x2fe2bc6adaf23e18a0c25486e4a908d2e497062c9331cef0549b2316498ad8628628da4992e18b5f46695e7898619a6d8d085b8b49263c4c50a49a957d1f11f56c15e234cd0a49695b4e50499b60f1684b291a2cabf8b98af5dcef674bb)
(br 181
(pk 6 9 0xcd3521deb288fb2e0cb5fc7319719e32e59aee15f1fc2bc14acb996778c18a48bbb3acb9e2638604b682ccd797ebfb422becb85941a45dd69125bd0ad33419abf9973c43bc468d5047c792b4564952dce5674bb)
(pk 7 9 0x12ac08448b925cc306d97217263810a44b3a1b623cb916d0cea92b291a5d9de2da2da0921a4ad03495a2359d5241a708915f69c69524cf04a872364b72ece5181033581684f49b23020a922d7b19d684cbb721812a42eacbb6608d5dd9d524f1)))
(br 87
(pk 7 10 0x30c394b30cd314a719d1bf0c50d678986d5819d1cd732ac1ca19f5a5b36fcb351c6942c26f5b9183034b6659897986d59e21660892ac453945b4dc8668b9585b159c0e5675670950f11652ce729569182ecef03599a0ab6945656724465c8b3c4c305d4f11a43c47f2cd6b)
(pk 6 10 0x3f813e54a92be827c3fb7eb3814eb086ca464687f08d19611a097234c3365bd22c25c245670c30d91648b5d410a10ac18c35d4ef1690ac96eb980b72156b48c0d23348d2cd490b7364e5))))))
(br 142
(br 115
(pk 6 10 0x16d5845b40c55fc5ec7b54b234795645b42c6bf9590976a5750dfab26a58b2e452cc08bfa2ab09a61595b44fc0d36a4a934a3eaea2da0d36a57562cd9)
(br 119
(br 99
(pk 7 10 0x17f0adb82c085d4cb17515f62d816a41575d411e66acadc9720b0b3a0af92a1f5a962c9309316123caf324246c58b19812bc58ccb05d48b19adaaaeac861da51a560461c19ec08d24785fc751521523062dac38cf2b48f0595a560c306b6b0e09360c695871a75dca31a75fc7d67549)
(pk 7 10 0x2e60595d732587073073192b9a7e6986981471cd752ca2ca2c455c27ea1ae62197649b165c8d49aa06748d52433a6695ebd825433a19aad91aa48d497269b0e0c38e633d9d05d9150a494666b3aad85d8675493358358d61))
(pk 7 10 0x3022e55707f0c0aa6ab9164fc165157352ba97249832dc135233a302c3a92a9866867d5b56450c60436848c69335875256134c59c74581054c7d32da90b3aae2ea62d652c219a1f5a92e462c2aca5996316316cb9b555d590604696bc5fcc08c085fda51f5570c32eec3b3aa498e2da0c391e69aea1a50d78b725d751f409f60413ed4aea3e95230e1752a58b019db55d5af294c715701f4c717f6dd756a45ac5dde308b2958154cd9)))
(br 102
(br 172
(br 181
(pk 6 8 0x1630658ab394b90ab1d355c2ad3f0ab2ae0b942d3f6958b05ec9fb8ac08bd93f695610694b6a1606ca169f9e65285dd8107f0a52bd7b0af4fcab0d32c60a71a56930cf1)
(br 223
(pk 7 11 0x4fc34ccb14b1b918f2f667c895842169f98e14b0b64f9725784f8c32962162ac5ecc30314c755c5cca5aee4f8bb8bba96de95e2960fa578469866985989f06995e55a7e7886582bc659de235230cb1e22ae63a1615e0af10a5caf65b8294af14b14b234cb2ace5)
(pk 7 12 0x55cbd88f8a4af6186ab9a6063ca31b2619e2b1878a7e0ab524659ca2f62f62ae3b2b49862fa529e20c8a3847d810d35fc17269aae18b5a53f21c2fe5ed470ab1a4af078aae58cc30d315e1e26d5570c097d56c6059758d77078836ad791f5fccb58c6d43658b0af3157b42db90ab15e2c642836db555c36c2bc18a3d8c09166394a2ee15ee795685869863b820ef31cbe8234693c56930d9f)))
(br 182
(br 164
(pk 7 11 0x2ac528b71876ac5fc18e3aafad089f84fcc76acf306b4d8b3e349e20b1b0e30ebe8ab96348c690d881f4a3605232c42ae9189193f6fe0717d1b148c18677bd20d31de91962cf858565078b62cb8b097d7a4306b09622fad0ad6ce8194ef0c78798c361c30d9f1a427e79962d5834a57af64fd8317b68543)
(br 180
(pk 7 12 0xda9a10b10b76fd3f21417d65c5f5b51a431e3486cccb6840cb0f12bc9f156d080ca5c90a1de5796215e15e789862962c2618e51973cc588d291b7e33865c15ec19562fa618d21de50c65821460caf39465c2bd833bd232c46d40c322427c27c8942d7d07988d65cc1a46348c08698a19de578578c71b33cc196cb9833bd232c5870be8d210ad083946d4f31a462c27c856846ac32c579de0ab31ce52c5236fd9f)
(pk 6 10 0x61d8b0c727ed0834cab16331c578728d08b150c21434c5b8ab1d41a116d433bcaf072a9614b3cd6732cb917f18752c5853f365a9)))
(br 177
(pk 7 10 0x24642c23e2bd0b0af48cd3181294372b08b2961524774b92dc286578674890d4b0ec18a18da99d23d4958442c28da9051b52c0861cb71861860a35dcb7675491230a915e6185882bdaf2a4214592dd6931c28c234cb18110b1a932c392dc10a4b86591a58972778c0823469302a4828c890289125785f5b5149051b72ce91a34ad23020ef6b549294f1)
(br 114
(pk 6 10 0xbe91e5696135216e2c22162d66385842e50b156579a6258578bdac25b962b485f5b9051afa15b17d51cd32ac690bb0ef16e6385b9530af2acd32c549)
(pk 7 10 0x42c42c3149f31c42c6a54b042a16639e6216112302524a530c5ec2dcbb1690b12e455cc38a385b972d1b725182fca316b16eb49867795e34a5ec11e568578fa0a38d23eac2c08be9532a4366c386195ed48478af0af2a423c2bcf115614747cf31a42dc28c438d215e77962b486181a48d162b085f587061d7d047afa1cb722d8cb8a3ac2349e637218619d234ab1a4f1524d3)))))
(br 97
(br 177
(br 120
(br 190
(pk 6 10 0xb087a3e8d21de0932b4d3324316316c7b5617236a528738af1f5a12a41a15b432c24cc91a15b4b9034b6a36adc825c5705739c67c9795ed09523e8658dc8da5d4ad5a456d59)
(pk 7 11 0x15a47a926742e45f863c6f2b4d308d1231f4314a525c68457d810cb006637966d98d2cb8c09591810c096d68dad4541ab6e5b31434bd7563c1976ccd0b7a1721a124d69455871610a1852a2a34ada15965c56450db90d6a86d992f63d758048b0685696f425eba9616c567))
(pk 7 11 0x24c15a1261a4a323c2c249972c0849975030e57b06d78e630665c2b59d1232ca60d8b18420c5781658b24ca931c0a323c286b09724982fa478d55a4af45431c62c56d7d55c11ec785c83e98eb98638c557c9302251523caf2ec5b40b72256923c3568a8548187314a523c9754c16ec08c0baa5d4b936457c2a51f08fb025c86ad152a62fa2bc8f67423c65d531a92da0e62558117d095605d52e58734ce7))
(br 172
(pk 7 10 0x2ad8b056cad70423e568918e69611cc7d694b9047cad31c17723d1f0ab2b6156b58fa5caea15f5f4da8d49975ac2bc23e399ce37a31cf16fd6917509f2ea6c82acbb0d2ace1b95d4690d0aea3065a47d2acf12bc04b8fad28e72e439c684af2ac2bc08d365a16cc12e6cab6789a6bd83bc604d319d3c5a10cbb4a181685d522c37ab3ad601d4c567429c5784685688d6959d34cf16fd57)
(br 171
(pk 5 8 0x2ce0ef4541bd744d0922df97d5243c4be8638699ce18f34c0fa298d3684f16fd69)
(pk 7 11 0x6a456c23c6a4c557d8115f0b3b3a1233c4af09339dbf5a42344483bd151690b4b7a469e234822ab0a92588d486048f0b0a8678b560d5a86d49721e26f46fc73bd2b4b3e1436a56b0a4abe34a62ca31155a4524364b903c4c95d43bd155a59f0d95acc761c68439c6945f47395615a3823e8d1b427895eb480f12bccf6744546948ab0e11560cbe95618f6ac2bdbf3c5435257b))))
(br 92
(br 172
(br 223
(br 114
(pk 6 8 0xdbb1617d255a55a414311e4ab4ab08559811435f45f434c42b4a50c55c156c5b024795ae08f68a19d11577c5bd0a5bda5a5a914b0b4ace7882ad6962da10750b094a6c817b1fd9f29442c5ecb71d4856956d)
(pk 7 12 0x16e0597b42bc8f0bd94b2c257a8616d181196d38fa309de0612ac1cc8d39c184468ad834c2eede95ebd8578e74fcab1f4f115707bb82d08d18858e77058113f00e60c2bb9563e830255aee1cc9534ce70d908d1aad99eed284687ba3e1e211a0fe559ce1662dcf75dc0e752d7d1a50f4b3ebeb6a2ae17f34ce717b3656d1cdbd0f42f618142c62c599ce9f9e22f63422f61e246b4ab69813dc85))
(br 181
(pk 7 9 0x18b2ed690c5aae336bd85ecf16f42ec3165db52b4b422da1c169cb70f739a5b5a90d50bbb4e0fac5b525d842c8b3c5751610b0a16458715612dd810bd9563022cec5b6627e15e23e15e73a7e5584fd0b6cd8309565c47c3dd8156da5)
(br 143
(pk 5 8 0x5dc5dccfb166985b818b6e434abeb3e558fa1632dc9534ce7)
(br 161
(pk 5 6 0x1610a5b522ead0ada6c860d4b1631771975edb92dc0fe698a58932bc58d755f4e7)
(pk 7 11 0x605d56848b10b1cebe8be9750578859967795a3422dcbeb9a1db5d42eabeb3eda8be83b6dcaeada86d5750af67dc15fc6d4745a558469469851d8142c0af51cd317b42db90559a60d934cf304b9a614734d7d39c531830dcb6aba8d49757342ae498af13f0699ce177184af69460d752ac233bd8b1f431ed285dda560456dc114b0af4fc3c458d0b18309f9567880824ab4a5b4e53bddf62c8f)))))
(br 212
(pk 7 12 0x1525b42145cc65daf1f57509f8d3afe2a6cbb66b58a98a197d2dadb8b6b021771976e569197605d516d16d604850354931966da2ac38c088585d5cc1926d8858db6845dcaf054afa60c69c235975cccb6bc1af1f58123c5cd433bc12ec08c0baa2da10b62c69214ba8bb8b68d78cb92ac0862c4ab02eab0e699ce0c087218757c14ac0a161a659b9a26861de50b11155f54311e4a8d59435b4e5)
(pk 7 11 0x1b502352f6c56d034b1630e62d6d60411a1b6bab4218b6847545b992c0bb23160a96f57d0b2b0e16561cdb6d4342548c58978cba46778f122c5b8d0831ed5bbac595b5f58101ebba18b10aa16d1b56c0ac2dc86e4d088d1435b5a316d0f70c93c40cb6bc7d1eeea8db8649e24285496d455b561d69)))
(br 223
(br 114
(pk 7 9 0x695611e21840dcafabda864a869442d9d3c49116106950b584953643426754b034aa4af60daa5956be8ce9a55848906aad229617618470cad35478b3a0a50a52adc10a53c5811d11ba08f1b495011ee0b0252852d6d6f4ad5f469)
(pk 7 12 0x1763c9aa0e71842ec674f12442c23c4613242ec33cf11610fa39c951e4296c182ec7902d2ce8f25d9226a8bd87b99eb08b38c1b3a33adc84899e33ab49e212b4a11e0d255808b4fd0b2acbb0604be956699ce3060c5354bb3dc6d0518a1a96342bd85a50b16939d3f3c404f8fe355a55ec675813dc85))
(pk 7 12 0xbaafe15614b60d4339452c42c2b4d33c41e28584d051cc91847d3bdd5055a8e18a2f6a199e0789dea3852d4333c690c52462e65ed47354302b183c4c55ed0b18f0a59de5ed471630f15ed0b39c8b07285db6a6a851d8117b695612dc2543683549515a728368f10a591211e0fe33cad1a4e528c5ec5dd635d57d0deb3a19b3dd8b05b8f12ac5845ba161676945d46dd636a4d560c59c354c08b3b4ac58728674e759cf16856b)))))))
(br 178
(br 159
(br 142
(br 115
(pk 6 9 0x11aa48ba82248d305590baab21935d42dc3056d2cc0b691a59982b3b325c8598b507f364664bf8a598a60a6e18a15931460c183235591ccab046ab225cb3304ff)
(br 119
(pk 7 11 0x15e15e648578c9906049684712c6a4b622b22b25b8ac9ea2b22b22b25b95ee0aea2c630658d490126335832ecff7048f0ad2b2628b9831c0c23e95ecc99234a1feba8334c998ebfab20cd2347982ac9131c1fe588920f371c2242c5156647f8578b59935fc24c0832dc39244271933565fde931c7d0cd2c661c8f5259d)
(pk 7 10 0xb70c507d2dcc70ac9b152c58c6756d18a6c9b61820b75fc36d992cc292cc95f31cd3059ab233424c2ea479726985c8598669568585c9a6e38ac8c18c9afe63863866cc75ad6702aebf8bfa9263b3a024cc12dcb918706b18724cb731d671cdb30ac85a9b216d31c59b563f85c8c11492cc8d058b3212e097684d956c6946c82359d3354917b0d95ac0cd1d4c115b5d4b9564b73fcf3)))
(br 182
(br 172
(pk 6 10 0x7b40d996673b7ecc8c99bd60c64c7f8d9b1e34e67431c0b714b235ed3fd9d70583346073b06e08c78c7983705a72c21a37a43cc3cdc163d995ada5)
(br 204
(pk 7 11 0xaf80892dcb16740835acb72bc2242c4b90a593e6c9e666831d9d00ba4499ad09827a83cc5105d91a58824cf31ce18a5eda30c51c12cedf97b52c31464db15cded011af4966738ce9de0c931c362af8c78584892359d15f59cb702248d7a4b33ccb51c10705bf6cc3bace9c119356cf361c705735acff)
(pk 6 10 0xff17f2de1ed64caf86fd93302a59fed08d8830e2eba22d62c5610356dfbda11ad8b063d22f6125d16947443342c5ab3cc60d6b61cff67549)))
(br 172
(br 102
(pk 7 11 0x15e5b84695611f6ccdb0779b660ca305b9ca5986d8ab0e55842ad7b34c0d3674b70eeb5e1a6ce8c099d05c8fa5796e728608a310b07d28caf3bc11f25c584604ceade11f2e49bafe4382e460c8f25cff2dc2f45fc5b8bf90e8f9372acf368c2c2dc8b0b4a1af5843d45a4ad7059911f0d2de8de8b081a6559e6c782e5d960da501a62acf32e4ad1a334ab0b02e683cda50b78469fe1222ac3fc8d665a560c5bd7f6756b)
(pk 7 11 0x3545b9de0693bc5d83bc69394ff0698699e68f8578e091e0d32dc2dc910d33cd1f5d408f2ceb5b8272972059af67f859cd5062a6ed1b6a0b7b36dc8b08b317565c6981ea9bafe62b023022fe10ac0b2e05c91af686ab7abdb423420f52dc8fbb21fe6482b64296e34cb9695cd2f43543548d034cab39c1a560cbf9de5695e1761e60e52b5750e50c10e52ec8d60da502ec8d694c50728608694b72ec8d60cef3fd9d))
(pk 7 11 0x2dcb3972ad834d75010a5b9e66c9fe5e84282c4e690aec83bcb9584cd02ecb7524069524bb3bc2bc3951f2e418ab482dcff5241936e4f50d908f1972ccb96043647a82cc8fbb206510a46b725cb42e697a0c0b667f85248f9ca18a7796e0ff0ad665495accd06a91a1de0c1a925b98e66863d5b0bb0234214cd2edaf1ce5b83063e96b2ecef524ff67563))))
(br 163
(br 142
(br 119
(pk 6 9 0xcd0930b9332669460558b734a51ade02c4a36756f03149f2b4ceaf66695e05dc7f2b4ab1b3033b66c58e6af2b0812662cb95e5750cd1ce0468da399151157a4ab5ec15e334192d98e6b08342d28e6334b955cd3)
(pk 7 11 0x14b2e454c52cff32c5d4db3641662965eaa6182122ba9720af0b725c36639b26bf9566985fcab01cda5304b30af08596a216216478b93059355c08b6643155930412f314b33654b0a496a15e3261795d42dcaf6cc62d5f1cd6105d47364c5fca595e5583726096a0ea17f6847d0d99791f49706cd615e5935d4b934ce7))
(br 172
(br 188
(pk 6 10 0x21456bb25cb4abd86081dedab266956152c5d43142bc10ad0972bd9ee1ea2c25b9a61de0692ac55d6134ccd73464c2e4584d3056879305576957d0e517d1fef48f48dcac21822bcd555c55c3fd935d59d)
(br 209
(pk 7 9 0x36acc9a55ec664c096152c18a7b87a9a616f3dc5796e1de156302b09a666b9a1de382608b79a50ad0ff705998041727b834da552d615f42fadb85fd6f14b3fdcf05695e1776ccee82dc55b66dc99acc87a57d0579aa7b866866b16ab8c58668668af39447cd35f54b0578394af7bd7305796ea48304ad62d6f6959d)
(pk 7 9 0x584a59a60d2ac2c081665caf6429ee0d5694214584b7b4a0e5354ad2bc3261ca77a967fb3a0bd95e728182dcb4a7b8ce85ecaf3945cc2e5933dc67439c2e41f4af2ace552cef0b08568e65c817ad2ac208952d9d2bcd35f42ac2e45598217b15e6981fc579a65b9ca19d1b6a58182468b75bc2bc6da96518d33bccd)))
(pk 7 10 0x2b4b90478fe2bcb70af2ac08d36417e858b7304a30abac233a2fc4797a17d5a41fc5caf6146aba3e699e605a59d304a30568b936c589a60b728c850d309f19d2c4a32bcef19d0d50479a6be8c217d5e54b0ab15e1822ac55c6756923cd333419a6c86a81e4c16941a6c9aeabcb160bd5d5813d43bc1ce59af60398af3bd730668559deb99b60ab3bcf30ef1261826d833c8b3cd8b0af1ca2a60cb22cf33358152cff)))
(br 164
(br 142
(br 206
(pk 7 10 0x5b96a2f66681563fd7b2354b05a8ba2b434aad8694791b2b796e16a6950b31c2f6bf8c7ac2698b08b715e11a6c8558c7ac2699ce22a1611848f17f31c08d585770ff2ee63ab630e1fe3e88a8bb9761767fad6bd85ddaf30e1762fe234cd3fd630ff34a2da1222e8af2d4694694bb23458c58ccf23c2bc694bb079afe12222dab31c7d5bcef)
(pk 7 11 0xc38daaeed083482eec39a67995a061d7779599584684348699630c92bded05a83fbda699e61a5184248690bb9a679834c6d4d9684716c461c366698699ceccac23e83c86ad9316f0669e6dfb32b083cd7b14b64c324334b16641e4ad1a1055a96798e2d89660ef0b13fd7b1371373bd631b5061cb19fe66b6215622a2b6f498e0b16f419a58b66bd825ccd11519a9b86698eb18920f235e1de559a65ecf32b579))
(br 172
(br 188
(pk 5 8 0x2da3542ac36a308d92dd750af214674674d52342bc394ff1931636f41c5751a4ad)
(br 181
(pk 7 9 0xaf17516f694bd1a51ea6683fc57b322f6684685a52f4584cd1f45bc19a4ddaf1bd2f6bfb662da34c5bccd2acb30bb0deb420af5eda52f466a3e1a62b45ddb903cb4acc86f57f0ccaee1993350f6e46f46dc54c7f91af683badb8ee99abbb32d7ac615e1996e5971e91c76e5a55bd9d)
(pk 7 10 0x365995dd9d0b099a0adb32bbb3a778728e39616bc0ab60ce56745f42bc225a5674ef0be8beb323d2306e8b4aceadab78bb8beade02b4cd394ab2cc39d1f5ec584694bab9a2eade8b78568bd86d0712b5b95d57d0e8ade42c58c2eab1b1e1feb7ba61fe2fe6985bcaf42db96745bc5d42eab7afa858b18665635dc1ca858cf5bd9d23c34c738f747da3)))
(br 182
(br 206
(br 127
(pk 7 9 0x458cd0beade61cc73cc0892c4cd1a72b4e50b79e60d090a569ca5b821419ccd08b3954b0224cd52cbb2340fa4286fd4b2ec5bc22d4b1a507d224bb39461cb19a116f05891aa5bea296162186578ce5ac2345bcc392e3e84f88d0b194b23452c61d6377c4723c89334ef)
(pk 7 10 0x97234578249a630e34a34a63ade798c396319b30e306dfade7785f599036c8f225870b716b0392dd8731c5bc0ba448db1fd4b08f32e69869834cad0dfad634c492ac342b596e7281a45b8b0962638a58a58b55bc162ccbbe09f2245a86d961235f718329658c1e65aade296186b78c3ac6fb88e0852c45f46920c8f3bccd))
(pk 7 10 0x5ec2d43346d1936b4156bd9931151fe16266b0ed883e8648da61c1b45898771d99584326349a11e10cd2c4394796641ca7f8a9a2a0cd54c19a778c38b1987774e53fc64c65d4b30ede9622c608d4bd7b0cd3320cd5dd4b2ada16c579))
(br 177
(br 102
(pk 7 10 0x664ad11a246638919a60851a6588468244c7674392dce50690db05888d7745bda161db10db0d206d90aec85bb62c391e0692b41fe5887f8d209b96e12e7f96224b62bc85dcc7ba218736dcf0c303a9620b51f4392dcc7058ad612ec3830caf08f097214b1224ff674ef)
(pk 7 10 0x1a64dc3541156747d06918ede95a7782159d07291a17511ad68154729de1ca1873bd6f2dd9d1f5d10349761ca15a5d96e0478d21770e561d4b0692ec7d2b4ef6f4ff0d50d561c6841a4326dcb66bab5e1fe16e2ecd55e4f5))
(br 102
(pk 7 10 0x1b128c18ea5abe0b304f8aa5a4c757d870ad0bfab62f68f9562be0fe47d7b584d33cc234638d305db3a1225841a4ad34cab0428d32c46d424424b3a1c96e7283480e40e4b1775b10775b152c5f56f07a8578ad34ddd61c8f0890ff23418e518be13e18e5189a1762bc1065198e3e80722a856d8701cb72a5bba3e91ece835e4196211a0e25885888d61c390ff30e0852c59d0638fa0c71f4712b4695e4ef)
(pk 6 9 0x19d04694b2eace8728c719d52c12a52ce511a5d8fae882347d1de1763621e6ce9dea5b7a1a60d35d4bb02dccb976bab7a1990bb6bd755f4f5))))))
(br 165
(br 122
(pk 7 14 0x669620cd2c5790bd19a17a34866962b48372b48dcaf2de8b4834cbd0698b497a3a2072cc91a479b65186d94e11a0d31a5690d3564ab3342ee469d90dc8f2bc846846b72b496a2eb3a0668952e439066b3a0d318ace8ceaeedc8be8ab99d62da35a41a666816af4ada3caf207b47b58b5b5991b434c34c893344744a87903cb3ab4817a739a6036956e0ada1561a65b48f23ed1912d2ab26082c57d0c10c5af2564bb2f4d5)
(br 119
(br 102
(pk 7 11 0x5c8ff1460ce9a35a40218ca568fa0af25c8f2e5230970b48af9164197611a659fe5885a48509191657812e568fa046af2c39fe6593e0b92be3982e423cc16e5770b915a0ad2e47d32c33ab485cb7205dcff675690304b1b629b9615e469214db)
(br 127
(pk 7 11 0xbb2f21bf2eedead22eeac8bc8c590a19218239469362e08798ccba2b984bc1a41a5875e4cb6f43241792b25d9ca34b3a5683488f0b48bbab2c58acaf23686a831cd564c0e0b7a5caf2d88395990bb9caacb3a3eafa1e662c6c416f2ac1cadfac245b160df9762883e962ce91210a15e56cbb32462c5f4dfb3a5dd590608685b11f4b915f2ee33c695e56d)
(pk 6 8 0xb08584955f46747d16f2b42da2e832cbea5e19e19ec986bd796c52322c2f2ab8ab91e1821557d0bcb7a39423cc11a55856d564b9)))
(br 121
(pk 7 14 0x665234742ce458b39967f827cff0c1059cdfb42609120289fe6848b0b90973fcc136599061c8b3fd790730b502d59d1f4d9664ac81b2cc9595bccd17730e0c396a3046486086596a44b325659d0234c15dcc3af27f8feb68362c091608b6c56d0b9059c8d362cc9795b4c11791795b42dabc8fe6382e4304d90d92c23fb328e823c36c975e4305690598b69b64b91a2d21666d8638cb3fc7f3355f09711e12618b48cd9474d3)
(pk 7 12 0x19a1595b419a37a5644bccd5ec0d95bc12644b7ecc8bbab25e56d2ecff2340af48ccd156698364c516134c56419eacada5c830eb693e0b6b0e54ca716d2be4b9b22be12611a2d5795b4cb08b2da0e631422cbc9595b4c12acff0c10ab22c5c8388558ff08d05599e38867916df982ac8c385398a12f314b30c134cd9474e7))))
(br 172
(pk 7 12 0x669cac086e4deb46b182f56102ead2b9ab5b2eb788e8cd15739c2f47a9ee6283485791e31415630855da523c34af22de0304b936d751811af5d56308f5bda30cb9a555d795f43cc6786057558c5d468d615bc58434ad1aea061b1ed1aae0da172baac65da3a15a39a18ab0ade1990c32b56b58c3cc2de6f4c12c66d85846902358f2ecc130d57334ef)
(pk 7 10 0x6686c8ad60433419abcac61ce324334289b2c0b6604499acc84baf2af85f599071064b32628b58324c56cc314315b965c3642beea97d2e5a17341dede8755a137a2bebe97218636ccd5e5630e70c31ce18662c62c7cdb35e4f357c68422d990609b27398a2c2382146cd85d5c1664b905d9861c12ed7d3242d4e086691a1754547d056a2a16b3cc58cdb334695e4ef47557))))))
(br 164
(br 182
(br 161
(br 120
(pk 7 11 0x69ce28e4afab783359d0e499ab0845414ad699ab09b157c5d43cccd055d6163cc354dab0ccac20698dab097d1f45f4ad3241122b55719d60c18656abe0d333418f6ad570cf19969d6f30d5374464ce485ecad392d287157b1a51ca9f8cd8bb9eebab5215615ace9c95e559)
(br 85
(pk 6 9 0x678e55aca9863d0f0df8cd6b59919938a30e19a58b3abeaf20cd08ea2a7795a19a6757d6840e252c2b4e5066a96c3afa19a1ca5d839caf0f323ac3a96b0b061ca2ee4fcf30db1753d4334c354c5dc3bcbb4756f)
(br 71
(br 176
(br 209
(pk 4 5 0x2960d33cccd0e730c39d1d)
(br 230
(pk 6 9 0xb186963dc91834bc1a45f4c31154758702c4490fe3262466b58f1a5c903959f60d2f0f30e730c4551d61deb058827cbb0a32c4798d266860cb50cc94a8aa3a0b10bb0d24685794a778e730ddf)
(pk 7 12 0x1a5234c304496a4551d0b122a05a962564ef0b13cc893342eed89060bb0acb4a468738fa618be915019c349de3ccb12b24499a16f2d48aa3a2383ccc30c19e666879a3af58bb96b0bbb623a21153bcc30b79de8eb0e18715f5bd770a30a348c738f72bc61c61d6f30dbf11c0af52cb7b065ac392c196b1d169587073a3a13f3cccd0e730dbf7ada9)))
(pk 7 9 0x1ee57cabaf218f55cc3064ad2bb85dcf30669e6b486d861b8aa980ce3499a3060db335c96c430dc557c6c457c61d773bc5dcf34756f1c91ca23a0dae48fe0e55bd2f0bd23a0b7039224224349627799a1860db52c2ee599e6668bace87282d5771e68e8bb8f32b20b73bcaf05659f162778d26685d8cd1623ccc32b57d))
(pk 6 9 0x61b0eaf96b00e56a5e961d5f5bc3cc1de91b0e392186186e8869a3ac3abed58b4872abe1ca15e8eade1e615e6191d61d830b111d34c0fe6999a19e1b67b8af9a6bb834d9305f473b92ababe10f30d6f1cd53))))
(br 188
(br 186
(pk 5 7 0xff5ac2a45bcc31fea98a987f83d5536d5c52c4031d9b5bcab6d419f5bdb580559)
(br 206
(br 35
(pk 7 12 0x564693343fc30c5f4ff0e51e2bd8f21ca64c37aac99a0ff3957d1a4ad0e4b5a5f439c428a981862d655bbe639de1fe2895af486f4b79560ab5dc5dc1ca3a95663b6a19a0e51f5e15f5a10428b599a7785f4cd394b112430e568b51a130e1a12b51530c2d6d0959334564564cd3fc5d)
(pk 7 12 0x588ea034ab26690a0ac8d26687f8ac813e2187f91e778a210a394b11e41de37aac99a0ff3957d1a4ad17d0851691f5a107f8fa0ff15616b43de911e778d20ff33c558519691f472b42568394ff23a08523c34eb59ca669622485a8342b4a1e0c73bd1530c7f8ac85f4ef1a4cd17483))
(br 216
(pk 6 9 0xc9b8a1de8a819a2acef6b42de5585bce53fc3fc657145ac19aa5aa61935adc56f4b106683347f2b4c70b599a7f83947f92f65c66cb5bbefe822d6b5ec6fc668d385d9995ed6b2ada1)
(pk 7 11 0xa59de23ac98d222ad081b4b10669e60dabe8d206691d2c4490c39de30e2debeb4e054ce55bd7d23ac98d2dab9222a394428b587f8e51b4b11150851ca588f2cc85e855d7d0c71a6798b79c93c4c30e5078b4a3956f3fc2bc162be9a68e85dc3c4639fe1e26187895e3c83dc2ae64ddf5dc47afa17d2942ecbe9fe728d25687883c4a50f12346843c4f7174f5215c5))))
(br 206
(br 71
(br 142
(pk 6 11 0xd28bb96a3063da468b796333c16364d831a511575d6b20c0cfb2660cad6943268589fb06eb8cf0ab860d874542c6da8c396360cb524c60c2b45dc7d28caf77c473bc5845f42d54b33ce7)
(br 102
(pk 7 10 0xd5836d9f60c6fc3bcb10b12d5772c61d13c5570beade1fe2fabba961770ff2ed4b3bc2345b860cff33e589ca9782c5bf0ff22c698589caa98584a591218f3fcbb8ce05391a3948967c395a356413f75c564e560c61cbe8be962565970e56856b)
(pk 7 10 0x2141ca5b9222f43c4518e52b40af08461073ac25885acef15339c9107447d3c40923e854c97224d32f42b2d282edbd1748d0d309181446131caf0d277816b1847d3245d4deab27895a6185a45ad8758c33e72854c2ed23306dfaee306246cfb0ea581de72b06014b2eda5235bf60d59061d833956b4fcff)))
(br 53
(br 181
(pk 5 8 0xc7af61fe2b2e1a7ed28bdafa1cac3b062f666c3943957b5f5a1)
(br 223
(br 110
(pk 4 6 0xb713f1ca16148c67334334739860c76951d)
(br 35
(pk 7 9 0x3bcf10559caac99a0f331d1d0a98f35bc2ac79a967f8788ac9221561de668d5a3a24bca27e246ab9770c1a7e1995f57747455cbb8c78a5aeed98b7877a96c195e18f336ab85f4a9b56b798605785da7ec1a962fa54c3cd9b02bd4b225835bcff7dc2ae919830c19461de55d2333418f6ccd5aae5bcc313f0f32ee2a6d58468cf60d4b3fc3a22b5a50e70c73ccb5475df)
(pk 6 9 0xcd6ad6917d55c564bbade1ee2faab8bb8c9ab2b7bbe0cd5a415328c7f55c2b2c9adee383dc7897a0e554ccd1240f32a6b79fe2a60b75bd5933485)))
(pk 7 8 0x52cff5fc3fc1fe6857b4756f11d08519a7f86856f09f31c1e6a59fecdaee23a3fc306e88bf96f6b5c30d5aae5fc30c6d8ff5bd9b54c3fcbb82c4cd60c5a860cff4bc69477877b063064697f05f4b53bc1e6be98e3fdab47587)))
(br 62
(br 127
(br 245
(pk 6 7 0x27e798e514b2d20692b4e505bd4b5f5531fc0bbb56a5843ac6a995216f79419a44ba20bb27c0d0744793c47295a09fb2ede829661c67744cd1748d)
(pk 7 11 0x14b5dcc1858c32d6f63c2345bb060729561756f5f5a313f5ac6945fcb1a466840f30bb48ccd52d770d4a96a98c1811ac1a969191d61c30e23acdade3069f8c386948d60c54c2ac46aee0bb235837dc2bca98a985da4630624ddf6a479afea5b7e15623454c46852d2f14b54c337b41ca97846ab2cf82b5a5475a317b05d91ac187257b0e561d975ac47))
(br 142
(pk 6 8 0x2d439d610490c92d43bd152ac0512d45d0b52b40724882882896a08b5ad152b42d4cd88ab0e2e85dcad1835ac833bcc7)
(br 97
(pk 6 10 0xaf39c5bd530d3ade1221572d6489261221572d648926ef8b59067798e057863b0ec1ad615231c77ade558ba97d1530555f4c906fd7d19763d5706f5bf19d537442ded2865d6b5d465dbd564f1)
(pk 7 11 0xb71ca1927881fcdd1e24287889198328c224e55841ce2de85b3ed18b08c19e2b5811a44ab203fade79aa60d22346984fd831871594fd6f3ccab0ad0392dc342b78ac93e07258827c5d2a427eb596e7982d63490608b5ac32e2ed6b20cb73bcc70892fa0ba0ba91ba216b6f5593c4cd))))
(br 181
(pk 5 8 0x4fcc38bf8f4846ab2d28714895f42358760c30c578678c3afe6385d9630c71cac39fecb8cd83952f5f5a1)
(br 223
(br 35
(pk 5 9 0x11a3362b24759318719b565835bc036d5921c8d0f31fccd0ab0c73cd1d52c21c2de879863fd53)
(pk 7 10 0x7baee3267dc16e6690a19a24ade2fe0c95dd690f10cd23a3f8728852356f13408d39d610c32ac5bc60d3f3fc0ff186b794b54cf103d05b99a428668549563062ecff17417a7f87899a248520e28cdab2161565e960d6f0638919e266863a3aa5887843d775a41593c47f23aa58cc8f7030dab5f56905f5a91b2ccaeeb7aa6298618e51834fc5dc332bbb660f31b6564cd1fea98fe17730c60c5bcbb3fc8d135eb))
(pk 6 10 0x52c58d231614740e89e29191d52d7717711d17f32e0f11b63fdd15bd9b21c5fcbba46a98618ff0a5afad282359f48d87))))))
(pk 7 11 0x5a5810f11a13957b6fcff16f12f18ed083c5ad1532be3366b56f22433419a589cad09fed8854dab0e530e5656f0a98c098757dab1595bdeb11d15f2dc5f4e88c98c9b62d986c55f61dab1870d5b0261d5f2b2b7b8e30e54cb788e9771b30ff61d5f6ad7f0e50bdb362dec984617b66c5bd9371c2f6cd88eb2617b66c47593224471b317b66deb15f19b2f6bbb6215f5f5876d561))))
(br 190
(br 142
(br 105
(pk 6 10 0xab8c9a864a85b8510ef2c4b50ab92a0fa2c4ef6742ac145a50731e432ca91a5061b4a3e8ad8a32ac186d291e7795a1ed0f23e9431de0aa286368e725424c0cb12639b561c8a180498e6c386a3cb3a778e72d561)
(br 99
(pk 7 11 0xdd0c3ac2056b4ab78b08d2b3ac396e0ce8fa0af9af694735e5570735bd0b0ad19d61ca93cc2d6d28d506ab3261c8f0d5ade5ac3aa7a5a561d9d0cfb3233ed585a8564792b424c30caf81c6acdebd2ab80458931cc792d4d51a5675875e4ef)
(pk 6 9 0x16104f912ceb0e0ff6ac8b0b332cf306933a08f674186518ce18628c8b55c5dc1d411e58912ce830e6ac8967418728d431c5612bcef0ad0dd37a1120c78a23c95acc99e1ea286674b08bb9575e4ef6acbb)))
(br 127
(br 165
(pk 6 8 0x19d072987354b08acaf2af818ed59e60cd2c430218eadb5656a46032cb1156ada46c38ac8569aa2d25659d5e4ef)
(pk 7 12 0x1ca1527783bd9d1660618ad2a4f132d97061b3a04499d5a47d03dadcaeab48325692b4a93c42c2112ce8fa2cce55ec3bc5aca90d557c4bc77861a3ed2815a05adb95a47d5d4a93c40ba99d30d691f4ef0b11de016cd51f4952dc2dc12a3e9aad29cabd976061b5eb58394ad5645e418645ad677820d6b1520835acef65c33ed58599ca03cb5accad6af8a98b596e2f23522dcd511f5855f056af20b5916568b5aea2b65ad9d1f4ef61cc7))
(br 122
(pk 7 11 0x34c0aa2d4f150c2dc57cb10b71691baa18bd69418e588aa6a8a9865d6f5ac2245dc224d323c54c5bc69ab22a6c381de0bb6a4a95a4b116916f5ddb95ac7d6bc51c2d2dc85d85a8bb33cb15ac0559a678b3e058b3eb5b2e05dad66787baa6b7aee17b65d5950d75)
(br 172
(pk 7 13 0x3c4bd17b58439c0ea3c85d8bd95734c6d2b5bd0a1af61a56756f0bb031c1e4a3694ad3c5bf664286bd819651a16b7aea0f1296a1842d6f5fc2b458452cb78ad6747d0bbaf6a19ca0b7b3a78852c8915a729460bb9ee0d49e2bbaf6a1866da50e542d6f5d455cd48788d52f41aad295a0da0610da0d51b479694ad6643c455c3695ade80511f50b6942f68592a0aba16d2912354569cadf8354bd03fb4a1ca3495abc95e0ef22434a72ac22b4cd)
(pk 7 10 0xbc9de348a590e11e2bc34c692a40893cc28d431a10d277b0e39412323cd30479de58834c55047bca15ef087244828c6991e5489208f15e1a65a4692a4ad6741ba1b415e1de47b6a3881ab61c34ddd6dda90d31b51c5c9224b114305186a224d314319d154ef1a561)))))
(br 186
(br 110
(pk 6 9 0x45a860ad5dc6a8e72dc176a185b869b3a50ce55ac50c2bc34c5b8d547c2a64b8bb50c50c5dad6ac9863a22c6372b5844ab25b816eb598e54cd316f016e67ad65d9aa28e5dd5350cf5)
(br 94
(pk 7 10 0x1770b735421e678d33c41e2558789a673869829430634b72b59e21b22ec0ab5ec8b21e78825d53028d9711cf134d5930c1e66c9fe05d9221fe5e4616e4185590a3ad61796e4a39591f42f22ccf154cd31470d354c5acb185db5ab7832eb5ac632e5646f0d1b5a1b96b5a95dcf150cf5)
(pk 7 11 0x1b904912256cf10e50ef4dc36a859e218e348354690b70ef1e418e3c59b0f142c7f6959d08f9a6156778ad9e216f1e40af1a647843cf11f46116f16e3cb4ace986ac828e5ac7d071564ef0deba228e5642c6e89596742c65491e28e336acaf277baa2b213f565a50b7ad6564564b58fa2c62d63e8c09595e4bb3bc744ac8589596f4e52dcff)))
(br 142
(br 206
(br 176
(pk 7 11 0x33211230e11e44a86668d598f34cf3023d1511a699ce1aa0b54542356b20c2d40af60d871cc8904898e12230e0d239912668d58d5b0e15ed7811657b562a82ac24c24ca31cc791120e96a3aa3065d825c732d40bb1a4893348d1ac16a4542decd98711ddf0750cd2440a32bc792d43348d7ac30e1b50b5772d45bc1a4cd235e523cef)
(br 188
(pk 7 9 0x2c67f8b19aa2f655c42c61ca931c0a9aaeda95234a2d4792b40fa5a9aa798468468668b511a16a2348f11c3516b19955c1aab586aaaeef830c6aaae478ab9992c6678be372564354588512d40e4372d295a16328c6d5b92a5151f4ef)
(pk 7 11 0x6d43fc638aa0720393ccb542c18ed09d12a40d22a4f30b199e1a51e458ccf17c2d6558b185aaee5acc71f4ef2b41fe7381d4b10b71866388f0b116316333c5f2b411528d7716b34a1150e491152638fa7789214b6d455ca5b3202e828da52b4c73bd6f0b18b79e6858354b7a160732dda51f42a658d7750da3010b3cc9531c5db7a1220ef6648d334334235a50cd08d695992b4694d55ad59)))
(pk 6 10 0x50c5ec5ccab7b42de489aa0cd36a798ac8ab2b42a4e280c916b7b47d31cef0bd3ccad6bd810b5b4271455c55c55db56e40923a8ac8618a23c8d08fa638d0834da11243c9e65682d6d085d8af1e4ad05b8f30e4b535579))
(pk 5 7 0x375af0d51e2b4847c47d9734d531612a61a60ad34cab0584d35acb705aac237258430cc75acef5dccd)))))
(br 172
(br 182
(br 159
(br 223
(pk 7 10 0xb58ff07f9ea10a73b8e2161a673aae3420933fc73b6a7145a4584dab32e387382bd0b0b33fd696758b16915b6942d27f8da8599fed298201ccff02e9ff0a91af687f8468ad67dbd0af0e70c728c14b39cff234c11b50f16a4e490ad2b3ac1828c1ee789a6ce8698224ab50c3dd6114306695615a789a6ce8cc9430a3286b0850c851ba36650d61675a96958f)
(pk 7 10 0x39c63c20cbdb4a57a1614307a912cc982382ba81722ac39c23d8f7a4c122462cc1af6d2a3a342306ba88595b6641fe42d8f08d03995a0d33d4c12e41e61e642aae8587985c8304b92248539da10304b33fc1f57057507fb82156c5bdac7878dc11bd10b724f1675836956b))
(br 165
(br 188
(pk 6 9 0xa98e72142e5a50a9873bd21a52e4366c9b6ae4839cb90a50c990a348b9726013055704699e1ea3fd530f10cd3049185e8af6f5770af10a0793042143cb6ad28569530669e617f3fc796d5bd11d9d)
(br 223
(br 206
(pk 7 10 0x5fcd3055b4a608698cc8ef27c0e50fe3e996558db3340d32accd01e4b3234850c70bd18a4781d4892acc13d413e1ba558f133c5fc67d830559deb7a4618a34c0f2224c12ace72bc29c2342342349f0e093e31ae60bd235232ec2bc3bc3d45788e9181ca6091218246ae65586dd73093364c1afe0bb11656848cb98d611a6294e11a11a11a3164588e9183948d5ccab5bcff)
(pk 7 12 0x1bd07fb26d28c59437b450d571a516f6645fc7f8d4972166cb8bf8c9b4a1a5475993d5c719f342172de8382bbb26d2ae60a56643d4c5286ab87385dd9917d60d4385436ac59430c9b321831c15fcb90bf9cee696650dc70d0afe34ec59435cded304286d48b7829dcd13ecfb3239c316b7ae655d61))
(pk 6 10 0x2a63060bdaae2aeb7b160e73d4c50c5aaea1c0260836abdb322f6d29431a562d6118b193306bf8e18be99e1fe1fe67aa63065f51d5bd9d)))
(pk 7 13 0x7b9eae29a30cf9eeba85f4c119b71c3c4beb1ebd863d7b0df87aaf6608d1aeacc85ccef0cd0de0bdbd6cc9675dcc117b1b615e738ab9ee42833266d8f5ed6b0dbb3657cc7864ccf1c562d5768cb918b0ad5dc5dc5dcf755c0cf1fd570ab2b57b17b2ea2ae2aece85dcf72f6ba99ed18878f7056b1ebdad678b4231e0a98d2c7aea2a619d724f105c9823d2de82e5a51a57142b59d7257d55d79)))
(br 190
(br 188
(br 165
(pk 6 10 0x1b90ad6740f2608ad0e7196b0856b3ad28b0baa1ce14a1aa3e9de19a1825c9a70282959f0ce8aa728568b094aeaac615e2e41765ca861de5fca18cf8cb9c117557305bd)
(pk 7 10 0x58c55c55c39dc958d5f0c985cac239d6319316357c1f46686d92ed9aae778ea85dd931a618219ace9cad2819d335cb65c19d72d970b902e5cb6d4c162da581438267ccb1a52bc33ad2c0a057b3abb8ea851b4a779eeb7a8e060b3aea8578584799aa0529723eaee7bb4a1821cadc83545847d0c1675cb696050c98d20f31722e9821df3cad980d2e495acbb8ade80e53057764c2b41e4c16741a706967ca58141823959f33aeab9207d2e5bd58d43))
(br 209
(br 161
(pk 6 9 0x67c146e2af615e6754b025d9f5ec2bc6655f52d830c9b8208faee7baea0cfb32afa961ce17635428c39c953c4af3820a30bb146d4bbe8faf6cb86759f0305a53d4f70cd3820f53042bc8fb82d28578355a547d995ed47)
(pk 7 11 0x72b3a0af42d7f5bc0b96956119d32eb482d2e09612e41965691d11d6759964c474c9af66980d52bd9d16123da505e9726983d45791e2fe64c6a857b3a3e9de7b86a96118b3040e75858b039c57b7e5bc8f072a8e28c7d674ef18b23e0f523cc10d28e7815610a98e747c2bca98395c111d694ab0af18b47ccf91ea3b3a69a9615f5842c639cef2be1ea51c1ee5eab6e091e1633265d4ef62d37))
(br 165
(pk 7 10 0x3542ee579ce1aa0fa558cb0ce956739de1720af674ab34c67435450d610af19ace9de0b965c17273bda0bd334334c16745eca98559ce4756134e050d4a8619750cc105ed431c404f8fa254af50c50cc16a5ed6f450c1765cb522860cd3d5a90cb1ea1ce76da5704c10d50d2a861433d4c16a40cadc8d29ea2fe23ead95ae0bda2a6704ad8156448fa0ab3d55b3bc3341ea2bda95dd4367599)
(br 161
(pk 7 10 0xccb2e7ab2621e47c5dc8fb8ad485dd9f21e0892f448c176b3b86579eece86a8cd1990579aade9e2197326f681cd470c11aacbb4a1ea18219a7a83d48b35597665c10cd1e21ea1ce334b93042ec1e25791615e1861e2578de4a9aad483dd1f5857b0669b61930e76956103d5930db3348f674d30e0b3619b3dd611990af3dd9d47c1991b4f10dd3342ec7280d5695b971c7b4e2b66ccb820f51ca5d8cd0729766a8728a99ee1c3695693c59d65d57)
(pk 7 12 0x1770f543c3d56f0ccaaeaf8569611c15bcef0675732f657815e73a16ab85685599a08f704695612e4d305840d51ccaf6757369434a5c9a60b0b02c5857b3a779ee0ce95eb7857aae0b08fa07d674af69433a578bd99d5ccef3dc12a39855c55d61254af0c12e43045847d334d381415e6a8578c16a42fe1967285c8af34cad01963c95a39982e08698ff15e1570b734c893359d66547)))))
(br 186
(br 188
(pk 7 11 0x6285c9a64586a81ee52972cd96e10a0693543bcff2b59d05bca517b1ea5c8de2c23d45685b8569a969436ab083c8616e5932e4d34741a457857885972788c9aa61e21ca3c4af674326b082bccf1727882ecc30f72bc5c9aa1a93c43483c50f0af3dd9d66c6a4c982b58f43d532f43165c8568184ab2e4d30ef2c25da3aa1821ed286a9de5c8690e715b31455c25cc1176af8738ad98ade97a16f69415731cf357c2aedc8ad15731cef47537)
(br 181
(pk 7 10 0x7790b11d21643d8308fc0e1a647c3fd9d66c8582f42f4ab336cea3aad8694778c59ea8e8af9ba30265c6bc6286bda965c6a4d3abe5e8c59bae686286a95373457cdd0ef15b4fc65d57475c14dc15e2ed8f087b3a7882ecab17b47599087b1e31ed289f8f76dcc5830d0f061a1e5e9e2c185785ec47cf72dc879762e40af1766a9eec5815e61b3a0c343c67437ab499b77da92f4f165d43)
(pk 7 11 0xc7b821fece8dd1ce16e16e7f85c8af34c3cca30f72f62b6de83dda5675b966c2f6578dd42c60c1b369dd56d42ec16ed3afece86c99d23c2ec69873a16c5a3a0638bb1fd5f1de0c12dc3bd1d15716e0bb055912778da8eb824787a87a98ec58304af0c30d92dc5dc1c430d5b365bd2f4c54dc3dc8e8798f71615ec7513f1616dcb70af19b3040cf735a93c413f2bee0a3accb2e2be336db99305c8fa19b24c30cad0af70d9d3c44759968543)))
(br 206
(br 159
(pk 6 9 0xc707339d830b30579de51ade06aa16bf8778c08859a57446958b28c42d7f5bda307b583234306d9afe0d3b02de84699acd82ac57b320af15617615a638c2c1b820e73048d6956b)
(pk 7 9 0x161754668478ad2c2cf81de57b4a0c51de57b9eb783bcaf10b35410b1ccc11decc83bc57ac21de2c26fd771615e48f34d571610b099951c584ccb7ebb86a9615e43556350c35430462d2369422c6c9ce33e5ccbf9a650c2bc305a5065d7334a609ce039da96646aaeea18304ab0c70c12ad770b9857aee5fcab39cd36fd4b))
(pk 7 12 0x4fc610ef1e4ad0a18e09ed5ccef1e60d35cc1a6a39965583094b0f52ecd50a58f55ec36adc83d4b95ed9703d4d4af6a1873873b069face2ee0f2628bd846ae6e086a4e0ae62de16f51d7762d9306a4e75ed430e098a2de2deabb16e2b461ea3163155718f50c2b4ab8294b93d53f5acc16642342ae0c2335b91433ccb92b431c2e4af35579)))))
(br 142
(pk 7 12 0xf3073d9d2aea385d8156b78cd28caf50cef2c40399ce0e6146578f31cea196adc8a18438a38d5a86579de5883cd5f0a53bc5bc11a779a6a3855ccd0cd14a11ace9de39d431a57915709719a2ea6acd350c5b54b17d1931795d5471751a95b4372be8ccadaab85a9752da57a86778ba8ba8d22ea126d581f41f4366dcb26bcaeaa380756e4b55f54b34ce72e42fa01ccb524c24c9564d470933562c62faab8af2ed433bcc9)
(br 182
(br 161
(pk 7 12 0x16b0abad274439cba88ab0e30e30e1876a4ce95697af6c18ab86090f17669d5f02ae2bc4d324f148dab06725e1a92f46cabeb79860428e6b48be854c9189f36d5707795ed681de57b1e07795f02ae6d48d889fb526c8cead23485acaf0ef04b8d32f4f322a5c86acbd0b990a5b834cbd0c39772bcef48d692c4cd)
(pk 7 11 0x5f460c1dee4afac586c831634abe6d82be58b3233a19d1a43ccb16fd6948c365d10ce8785e96fd695f4cd05799217af2848dad3062fa3cca985ea46d5b161a933c5f5872a60d960c5a57d4bd9d3fc1e67f87f90b0d9315d118118a1b2694ccb1630217ae8862cb339cff57c6043359d5ad3f))
(br 190
(pk 7 11 0xd288f8d295eb485780d347c34c7d2e5b96955751c47c31e57b0e0f31f40b12251f795c9047d8772447de15a40b92bc798e52c57950c3bc47c61c14a66a5e77a961721ce30d870f11a931e12ad7972172186112c7b52d1b560f122ad487799a1ce3dc6a4e485ab72f2972bc8c5873855794346bb86691f67d795ad4358c51c0f367dab0e72a6c381a41a5a95e471123052996bc8294cb334ef52cff)
(pk 6 8 0x31e352b583bd2f2a6047912589d102d4af3bc0696e56934d475dccd07445cb1ea19531471470b957d3f3fd75)))))))))
(br 97
(br 181
(br 135
(br 122
(br 162
(br 203
(pk 7 11 0x564549161ba3623c9752ec2a410ccd58c0ad1e40dd6bcad5d4bb0ac95a4581366999a25b820d36741a52ec8f1651591716c5b958c22435434c7757723cbb665e31630acac634c4319f058af2de86a811eacbb6ebb325db5e4685d88d02ee47ace6995a5c82b49b2ce15a0be22d67053912669a60bb26c2e207b59d7d2ec951592fa3748b50ccf)
(br 183
(pk 5 5 0x1870c7182187704cd3bc2eac78375755242e422ccf58d43)
(br 188
(pk 7 10 0x3bc790d26a81e42e4692ec724a934c1e46cd5319e2866946f4679e21767786995246b3a0b16746a82dc779aa08b2ec6bca934cad5f42866a8304bb060b32e09de0a72a4d33342a42c63495a2ea5c433c33c5c8ea15a46b42558334a93e56d)
(pk 7 11 0x112668548a48cd152b6858d9d02ec7962dcd5648d046ada1810604796656d28605dc792ec8f59cd32b4b907cb1659c0950b922415ab396d174792ec669a617233417d1e5672ed4333c0953e4d50f9182b68448bab0212a112568224b5234bb0b50cc8926c489334d30b104694e6682346099a1d73347c86085dccd6755955cbb3bd65))))
(pk 7 11 0x19a779f2136254669b2302a98665971992c6ce858c4699a7786e8ef5d5594dc6f42be66ad22de1a13c5635d40dfb36ccb1e3160dd664bb17b02f4cf22c9b3c575565431432fa0b1bda668a1adad88a1854ccc9a63c5790cd1620ef335870c72155a4bc8bc8cf685bd5f41a463c2ad770f269aca5681debb834cab63cbb069afa25e01754333cbd1a4f165c1e25e86995abc83646ea863bd6f5d549))
(br 115
(br 162
(pk 7 11 0x3e8e60d3174bb0372be8baa6952054b3a2e8b083c82a579714675651756d2d413616d534b92a424c0588fa24d973bcb504699e32ec38468cf08d65d632a4cb3c42a42a41065d97215236ada1521961792a4b95b48d3042dc1e45d046b4218b234bb1ccdd)
(br 166
(pk 7 10 0x2cad285b461c8f3651558458c5b56554c60418747c5b4b0b0639858c73254d903bc62b4eba97613119c23ee68aa39a5f5a5131020c7d5f59734c34223ec085f54311f262b687adeac65497215e1492c42da6c98a458685810c515e61ca4ada33a5b46742956d33cc186e57165d632a4f1)
(pk 7 10 0xb19e202ec9b3c4bd5640f158d315f461c3c467ac62f6ac8c18ef5856d50c5642b2a9ada1761965488f054a3e29d532f433ab09ba16d6740bb26c7d2fa11a1b23725488d2f59d1751751c56d5e42d254819eac936ba8baafa19d5644c4cf5b5973c549)))
(br 119
(br 101
(pk 6 8 0x9b3c4079234af03392654826cf13354d0a90c7af25a8b188b02d48b15c6bc458863eb2e0ab10c10c8b5bd45)
(br 87
(pk 7 10 0x165534534ab31414d1b429ab28c24799216150c2d5451691592354d05a4915942d479454d508911e29a112cc85b4b291ec38ac831cb094ea485da8aeb8c20d529c448b083888915aa482ec918895f4225615348f5a45341635dc8f65c1aabd819c6ab1e2194e1061127885346d23cbb234cd)
(pk 7 10 0xde95aac8334beb2ea68594d30cd05d2ca699762fa2eeceade2b206999af7aca2fa2f2de8699125cb2ea2817d65cd33240ce7888f2c60b094e479a666a921720892e4671760ab9725a822cad1312d4f135416d2e5590568b28c247a921aa30e0c5685812e461cc09655845a450c98972bea9a14d0fa5c85e4b93554534c93)))
(br 120
(pk 7 12 0x2b46585d8c50564792b5432bc638286baab25e80cd97aba93698805d1971bc8b5d4bd50c28ade84dac60bd11a1312f4a952435454a9abd857866809a489165e936a1b3a2ea0cb2e43025c5632a54d314352525970b0a8a18aa6ae22ae33455c65cbcaea5eab20b197ac78468cd51431455c66ab2a6b42b699e026ca18faacaea2c232e1755e42359d565495b426c11a5c8b695e11a11e4d823d71314a522c33cc082c626d43153315c95b4a9534d9)
(pk 6 9 0x418cb23e548089514a932cb70ad0bb1a64982ed4d47c8f015a5daeaac9371531831a52ecd553416e4982dccb3343341cc9334c3346786ab2e57a8a6e8628628a715926ccd0dd061d835856d50c16d2a553534d9)))))
(br 105
(br 162
(br 195
(br 92
(pk 6 9 0x8a8e09e21e2ab82aeadb86c08b295b1e21b23c51563c1267c8f12fc3c4594ad84986e54d65cad9521b365cad83eb52788862b615a22408b62d6535493454ef)
(br 169
(pk 4 6 0x56cf9594cd2861b23340a9365bf56cbf)
(pk 7 11 0xa48f13627141b9664930d2b7234aa4ab6b08b69975c42c26c87a810cef524cd0d91493bd155941b9674d9023cf922ac782c4089675d3525153bd651a505b58f6a411e66a9277ab63b8112669de5d404daea5a8d96042bc244ef3356505765c0ad224af07c9de5b4182adbb654822426c292ad91e77afa0f9664a4823c892bc04495aad91e77aca6685f456ace16a2b415a669deadb023b8cc85f86085881f4ef3554933565235c1)))
(br 171
(br 120
(pk 6 8 0x15e3985e4ad0498fa02e9263eb665c84d85e46d122bd889334ef069181674bc85e59d2da0fa15e56aeab3862cb90a9b3abc8675a107d525755f4a9)
(br 102
(pk 7 10 0x7d05399e489ba0a915a09b152136568ae3b99e216579e60568a7815c10a90a914ece8174ad23ccf05d91a57863ca718f2e6e18548548ad22c2b2d08acaca488c78d795b7248915c5dc15e2b5795645b46bcd2aee4491e3b9de023c49564c10ef2a429c29c770a715a6781dc871cc0d61a55dcad06d05d22c9b6bc8f224f5)
(br 93
(pk 7 9 0xb908b16d5dc346e0af2346cb8704ad1770b391adeb4ac79ea11e1ea374375a559c59c254f90dd0a90dd354f50e4772bc1746086081f5991120fab9972be82d48f07716a5c9f27784a84a9ba2b46748d0ba9ba1c82b57914d1ba4586e9f21bab38ba1ba09b3541aa6e8723585687792615a4485696a47b4a1520ad23c7921609b23c895f4cf)
(pk 7 10 0x5a8be97210e16a2b5c12bc1b354c5c9f25f82b67cb46172364bf03e50b67c2542d48710b235bf2bda519d1bf6841746e424cf91b90b93e55b2d57503e43e5675b5a12e215a1672b5c50cf674304390578e646af2d28bc83e82543e8de79b7e0710692b46f3d40fa6c8b50bf1cc08b1f54d2e4f9724a9))))
(br 207
(br 179
(pk 7 12 0x2b4ad85dcab02ec890de8f2bc9ea56b820bb6642ec952340795f4f517d6045f4c087a9764a9721811e24997e31e0e62b23b976152cb8df863c770548f12b5792ec12d97704af06eb521e263d6d0e70beb726057b114665b1037ebd9435f5a90cd036479912d2b1e15ac0adaf48c09c356c5f42b2d782d5e3332beb3a2fa2fa5a822de35edb965c0f25a86c97e0ba8bab69720430218ba478933d4ad5e4cf)
(br 199
(pk 7 10 0x62c0f96755b1491b9584b568c5b4525a150c0a1b8262da15b4b8b7a21633c5ecb6af215e1e2478cf70c16179caf093156352292b6b422b25b57933d4366c0eea18c59433bc5c4acb7a04995aacab619d39a779431cd22a5c83722c4d3999335cd11d6f5c15e573)
(pk 7 8 0x15c8765c56456c771732b6e0b3a32e197525c12bc65c65c56c7705ab0267b3a19968dc123c3326c85f56d6845343d4a494d23c1495f4cf2bd9750c2e6ce885867a92be81ea5691e33a19ebeb660a491ebeb32d382b4f10d8afa6645f48f08d2bc7d6f579)))
(br 177
(pk 7 9 0x3bd79047858b3210ecb99e17d3bc33cf131c2f25d8bc88f65c2864186b18e6795ed785d4b28b93bc524cf16508f2e423ccf65c09b65c8f161073a865899e1ce0ba136cb84d99e7a89ef3847821cbb23418c3c50b75c20c12a7c9771accf2bd8f)
(pk 7 10 0x1b2c783b8b69650f4ba61161e211c9b66d7963ccf0694d78ee63ccf18f0d90d509120c39c2b23591a5599ebbbfe338cd8cb9d70f133daf0bb1e20830d667b5e04499a2ed6506792ac0b7ed998f07ed9d2ced28cc93119977d9705d95611a176d78e65d5c10f10cd1e2ef8334dd2accf5dcaf)))))
(br 166
(br 177
(pk 7 10 0x3554915e061d156a58b2fa498254be85c4c3b7ac59727384c4b9061cb91cc3348d62c33ac387b57115219e45b1ea19e231e61c31e67aa60dc8dbad277bba30eb6b16b281527397231c15e15e7c9aa0ba8bb39da91b91767c972c582a46dc2a5af39ccf54c2c45c85c91a2b463c2ea2dace931525df7ac2bccd3c597)
(br 195
(pk 6 11 0x2ca2921aa39d8b05899d315614742fd530b2b162e2548b9877aca8a847850cc58e6ac2d28fa2e20d298ac09f2f48c09610dfac2f294372459ca1b52b684985f5973bc6042b43bcc5765754c4b9)
(br 171
(pk 7 11 0xceaf61750d2b3ab4b7a34a4486cda50d2adab38cd68435ed98ce99a066b3ab4b6e1676cc31ecead2d2834ab6972c0acac58ce837ae09921f215b3bcc923c1711de3eb4a0c59de3eb7a5cadabe8c5833dc119b5b5811bd2623359754c16d5c4450bea466386956d2a4564262e4834867c7d31d232f6b6b2e19d08f48d6d56cf1)
(pk 7 11 0xe762da163c70467491b16ac8beaee16d63cad857cb937a2faa4b2eba8c583bcb969c17148d8b062b662555f68448d5b60458433cf1011a2559f584c539c4c46742b22b2578df9b278adac789899d59da1033da36dc19d5b58f0334f92ac5caeeb0aca34e15e69cd506a9362866c84d8629167389882e8c539cef1df2bcf165d7b))))
(br 164
(br 195
(pk 7 10 0x1691a519d33433a66ad2be83bd150cd03e9311d323ccd3bca75941169883823ea62ba96d07d1e237219ab29aacc8a18478d503c5756bd317043c423d1d026c479ded7a62b4afa54d9717d05f4cd3551d18f17e0b523cef0b091e2c217d74c773bd1d6755b)
(br 171
(pk 6 10 0x1530244d567433a78ada668ad8adaee34a1e31f423d1d65daf15b10b33e056cc91f5c13bd1d1cb153724335a15b59d0deada32e5688e977354332d985899f4743341a4ad5b59d5e57d)
(br 189
(pk 7 10 0xcd5f45f4d50ceaea19abe8678be8babbe579e2cb8355311b73bc0955f419e668ef674d50ef17d19a67956d7aca0cd12433a50d9f2b4675610578f20cf3bd1506788e9dece83d4ab0ef2c6ceaca669aa2ea2c65b59d2f278b1e1315f55f)
(pk 7 10 0xdeaf265d7d1af1af65c355793d42f2be82d4d563d1d17d33a33a2fad091e1e2bcb020cc97d1f46755b5dd750788ad5e42f2604cf0584ccb5ee9ad21e21a71a5af5d415a12266b32b2aee0d89aab289517550c5842d4669aa08f17526c873c59d63d63))))
(pk 7 9 0x1e2d9b3a3026756555dbf17d0f119b0ad1793027a99ab2aae6782fa39d5f61c61c61d5f0efb3a57d790cf0ccb5e57d7565d630cb98b5d432e674c5aeab1863d6d056ada6e45d437ecdadac7b32bdab20b6b1ebd86c83642c4b95b49361c23abd867d7d58d7958543))))
(br 99
(br 177
(pk 7 10 0x5bc5a5490b951436ca90cb94961d6d0d8a92af9ea29a29a6785c89199eb68a485b42d2a4b5acb86cb42a6abe0a68a48fab485d4316cba9a9199e4d85e862d4d364b942cf114914d5a423c54861d6508f08f2bc59577535693343345c866ab21795f42c4cd02a4cd2c5375142b42c40712c48f2d42b40711a48f2c4833354903a9e2292ef8335655dd4d33cef)
(br 195
(br 69
(pk 6 9 0xad87a80ee258e25896aa481dece8ff5342dc1f45a83c95a2caf49dea49aa2926e80a52cc5ca8a8585c8a28a69723d46e94a5b83c52326cd9)
(br 57
(pk 5 7 0x36d7d1c123eb6a921722546d9520f523c374932dc47412a6c9720b924c2bcf35150b)
(pk 7 11 0x65d6d0d55f54911f246065d7d74c3c5235255f26c1262e84d9b654826ccd0799b25c8d9a8a8585d54914929ad4823c5aa9222a3b82d5495a57d0a49362920eb8eaa495e4799a778a988f8af5343724886d91e08f16abe85385392215e479deb495352454c382c18478b51835b55f11d2ea0b523d7d08f03b8ea5a99a77a922163bc3bcab91f17442c1dd5b48d4d10dc3)))
(br 171
(pk 7 9 0x14d5d448c8f8b28baa466785a8be9753c55f26c20c6d84a9e60498a713667aea7895214e15e4a82de3c95a45867847afa17d5d54d047847867a92beaeaa29e28586094d0b506f7a423aa4b8622a458a48a28bb2b4a699ebe852465c2c4cf20c8b0588fa24599334ef)
(pk 7 12 0xe6822c70415abab2eb29ea5b8d2829433c8b3d5750c0867b1645aca7795306b2161e23bcb50cda163bd6508f12208f5f55f1763e615974da51816b48b019e5695e79a1617d0c9181244cd02c44899a5aad20f267b5a77b322fa15a3746bc60437559695c12dc1ad6bc6f42c1151dc1ea4799e569debaa9207952419a77aca216398374d910b1deb2865d3710b116cdbe660817968daf2b46b43bd650679dee9b2e34666d0b5d545))))
(br 93
(br 177
(br 155
(pk 7 13 0x6bc28abe9836745942caacb06468468be9ce5c83b86691a30411e2fad78d6ab99e19e3bc2ae39d7903424492f3be2ae2bdaf1accf675451450e71fe0b291a669dece8d096504699abc99ea4af61de3341dece8ba83bccd5e4cf52422c16ede8cc84d8cf674cd5942dc2e4c55d5590ad0669de3fc5908d0cd19e7791e1a12e22b2c5823bae468779723ea8acb8d78d1af25255f)
(br 162
(pk 6 10 0x33d9d067aaebc897815eefa162867ab3eeb831e57af61aa3747708f03c4ad5e4cb95eeb86c97208d0f5286cf87a95ebb858aae67b5e172026d9750d4d33c4bcdd19903c47933c2549782e9de5cb420c12e5795f4e7)
(br 166
(pk 7 10 0x18f5a59d0dd47c14a788ff10b11f50cb90d92a41fe7783bc15e77b3a669e246b5e069c8b65cf148c0cfa92c1869d7565db31490f16043c45cada2dabeb92af88f85a4254b7314ff067936314f10950778fa338352548fa315752e4e7)
(pk 7 10 0x33233ebe8b4865d995d46857d11f17b6743d46eafa39b5e0b7b3231e342d1aea7a8ccab2af88f8b684dafa78862d6d057da119d7d2e4e70335af183454b6ac23542540b13bccd0e7594375236748d03c59d63c10b675756e4354174f10f50d52343bccd5941ba1063746922d756bc2b55f33c0ef3fd8f0679e21e273a2a0b70893bcff5941e24d8dd0ad2a5755a549))))
(br 171
(br 155
(pk 7 9 0xba82557d0669d33bd9d47419acc86cb020af1366c8e702bccd68cef47565060b4a0c13bd6505798a3bd7508f2cadf819d664ef594cd56419ebe8beaea06691a578235d333d7b008f304b133d7d0ceaca0b52c5491a3224cd3bd45)
(pk 7 12 0x2c4ba82bee19debe8be9753545f419a2b57d6642c5753c43542fa8a9e20ef1cec583bc5cadabeb7a1e262cbeaeaa685dc7c8cd3bc664665a30efaf21dece81deefa16cfafa3ae33c334ef0a92163bc594858ef33db36bc63c5e4c7b320ef2242bc67af65bc3c433d7b0b10f919a679debcb5e11e3bc26c8590e05aaf27790b33d7d70c42c1e23999767c334ef5cc8301162b2b3af66e91a12a2ee5483c88b26ccf0b29720f953426c6b33cef39d45))
(br 183
(br 162
(pk 6 9 0x19f5843c54332e0e61ad5857b70c3bcab0ef4dc1ba5947a95616e2f219e5dd9d3bd370ef08d1ba5786e9b2f098203bb82a48a19562861ba17d42da31ad1c15f54320daf0e99521ea33cef4dd75)
(pk 7 10 0xd53d41f4469bad287045dd9d6946283059d07058f2bccd3bd6519d1b2374474ef02f9ba5baea0e38b15d4f5057b5eb0a861e2192224ef03088d3342b26eb4a0cd674675775943346a87787a8d52d42b46a99ae087f864b02d2afacc81ba559ea1ba1ba5b86eafa0dd3d47770469442c690374893d42b4ef2ac0b13d4ef4dccf5d549))
(br 87
(br 162
(pk 6 9 0xccaca2c259c5857969463c4bd672f2e18234375593d41aa569e216e1babb8e6d78778469ba5584686092a0b722c12a65c8d564dd39c5f4b286a997077ba6b28705a106c912b2b3a3e8468ad5e537)
(pk 7 12 0x5d45d45b4c79562dabbb320d799ac1ac2a18b68738dd5f42fa565b91ba33ab0b4a08d3c44dcef334364b686aafa35e1b91f44dcdd65c5841aa8e9bac7b4a0b122c1ec890b109b8ee4491a66b322ca0dd4dda106919e374ad6f40d55f4a70789aa5685b86ab2e6eaeaa48b282243748d3359d0cd5dc33a5b5c30890ab0acb5e66b06b0b1e2ce68c6742c58f70c1cebbafade8b39710c517d374ab5d54d))
(br 96
(pk 6 10 0x36e2f26687783c8106dbaca7799e7a84683fc674dcd9046aca11abc833d9d33eb39cea2876d450254d53d411a5c9ce678668e73bd43)
(br 186
(br 51
(pk 6 7 0x1ba1562e4cf039ccf5dc4dcdd2243647781b4ef2c4216679ba4583c83e4a73644bcdd0a2a6e18a5c8628be8fa22cff39c9b)
(pk 7 11 0x3d40b90514ad33c7926cf5354106346529161f20fa5b9366c82dc911167387f86a8ee1de4483b82f46b0771ece72442863b85499e1ce7786e45ba920ee739220ee29a0c6a48f92b43fcb726c1b2a28778d50c539c910ef056a626786ca464d89e3cb6e0679ea5581796e4cf59d4516d18339d4d0b6a5e11612333dc565c39d795259f))
(br 204
(pk 7 11 0xac92f0584e72554907a99e16e73a8a15936439c39d2f52439d4522c5b47a839c5e4776bd4516d05b543565a90dd0d51157d5243d45b43c450c455f549167050d2f1ddaf5148b67c15616d39d6150c089055b4a4699e09b912669de7a83fd373641baac9cea2807f91a6c9367380b1234ab33c2944d9ce3b85683fc89334ef52467)
(pk 6 7 0x7f96e33c314e71451fe29a29214aa29ba678ce2da07399eb3a8a0cd3bc5e4e7078a46c7a9209199e6c8e75359f))))))))
(br 87
(br 171
(pk 7 11 0x1de386be8858669de6a80ad2357b152b68cd06795219a30e70d693bd7d3c439c2343bd150539de234cd3545a465ccd05b4d923429ccf2a4f153419e3b8b78668f129c3c41bc78a6267af60c3b7e14e5bd7b3640b3ae2a69b233cf12a41bc15a19a3e9aa798679e2858224106bd91a0a720c8f33408d3cccd066af6bb9aa77a8a0539b2b2878af20d939c7884487381bd9d3657b514a90cd34a5d4302254f919ab298a0cd63c474e73bd37)
(br 177
(br 103
(pk 6 8 0x1452a597165073952a2af63fc216334f914308d334f53540c7af64591a0e750ca698a28a50c23466a6e2f65bd61033a4191a668675435f5772ccf1)
(pk 7 11 0xcd09ba2a0b701d489674c14dccd3bc1ac8f8c53741e2a4860d490778224ef335495945142f66654959460d9d565af0bdaca0cd595591710acb2ec5a8a9b91a16565c35411565d3739c5b4f152422a35e2b4549e2468c382a4f165c930d516d0beb72bc9e285a8aeb85dcd50dd1970d67799a1de15aba9e21a93c41ce78aea30e19a8591f5f5430e70b09971871ac859de6686757d0ce91a30665cef334f153569))
(br 189
(br 166
(pk 7 10 0x1a508d514234d5054ace152739fe08d3542fc1771acbf3bcff06e8d61a16743656533c3fc1e646b5e0ef2359b5dc58406b2fcef3fc234d563de107f94e1fe1fe5848d0ce9fe44ad2c399a0679e6b698705b59d33d671bd19a59c5a58760c292be99d14566c1a4364aca8a738c7854a92ba98765cf1)
(br 164
(br 120
(pk 6 8 0xdc97915a2f20e691ad2ab26682441ea5659722cbd5d45e42c48b1a52eeacada2de1666782de42de92cc549123be68ca185682cccf7856f22d7d)
(pk 7 10 0x46a3ab781f4ff1842340e2d09fe5484a8a905491215245b821371374bd1d1e63747706a5a521637e23a675a15bc7d234730b7ac208e152b78374b4b0e28ab78d6106374cf22c1e616e6e8e60ef2fc33a3588e7f9121fe1ba558d4a6e1aa0b35953765c594674890ce97ef0ade1de354a706a9ea374cf234cd))
(br 162
(pk 7 10 0xd90449ea182bcb820d92a4224cd19d0a95f4c0bd20cd22c6e416678b3a46af26783c5b9078b721e2a199ecb82359d0bbb72046982dc8f9675e10cf23a0c13348b1cd23a0f114442cc16748d5e561017922c616e4f10c09b28e8c09ba0c0bdacd8388d78d214a2b48b1b90dd2c2c791ae68224f50dd31ef08cbb32d299aac8234d51595bc4745bc8d3642b4056b327f9de44829cd50d93cc564664893bc8d33565)
(pk 5 7 0x19a31e5d4d519b15a09110667aea788089674cd47461d6d58543))))
(br 164
(pk 7 11 0x10b19710b66df3022ac79756a421d7d0e08bbafa9b99a77ba601c8c92d4302c784c48911a5f99a778468469b285b860799593d4d90d537432c6c87a87f9e65bb2e19e16a78a161ba19e7881447d1625aa8606b244234349613c414a4486c5c161c165705b11a4cd3bc8b012ac38a750cf30a291a2867a9b206b22c5a41ef5158722d4337473)
(pk 7 9 0x608d90398d66eb4a2ca704c50f1063d6510ccd3bc19a35ef6a3aa183e4d930233a21650cd923432c6bd4333c31ef099719d1af32cef0f305d4d96748908d33a65a16ac86bd0b0479b21e68586681c1224cd695593bc8b59545)))))
(pk 7 11 0x5140b9514d53bc262515b939c5b433c1bd5e5153bc2ea3bd6f565370172bc91a67819667952d28be8d51bab78678549ce2da5f4ef455453041c433c7a93616214a6785f8e66e82a4b50ad8ee56867856b32a28528b296218751428a589ea5a91e15929a569aa7799a1826745bd750c51150d53349b5942f223a26ec0b3a5b5a11371aa29559524172c585c59711f17166d6d54d4d09521619e1ba8594a1bf45423c5299a4d81accf0f92fca9514d9))))))
(br 188
(br 162
(br 142
(pk 7 11 0x6981f45d83e9720b9174a934cb5063c832bc2b4758b2846b3a1a6569de06d034d7d134713bcf92c42945786e45d67415332c1d6388c6b895a5499a19e0455573563eafa1571f5713bc22a698454d316f2ae639de2160aca1633da53ccaf2b434c1f455c8a9a6779726a84682896a0f20fa1e48b0970fa12e459a60d293e31e478fa5a9aa0b9684fe87c8a507c96a16b6aba824829c510d454c2882e87d3e4b50468f954ca9674d9)
(br 190
(br 86
(br 120
(pk 6 8 0x4bcef056471124cd0deab20cb22c184af03bb0e2ae21697b56d282a67abd2e08f26a8b1857aae54c55c518b91970af1e471564d3)
(br 122
(pk 7 13 0x334698a98778d30cb8778d323ccd0abaca5d8cec7982348ac877ade3c85c85d8cd0bb19a08f334d3304690879a61deb78f2b6834c20c612e403bbc22aef49a6b281cccf9a6ac8f2d28cb8698db0cb8eab88dc869b8665c6954ca9)
(pk 7 12 0xc728611e2a426c478a9334d305d8d319e4185d8e1b5e4785dcbb139023d8f1a4bb5947715e19e65856c42d571e411e63ade6a8694490e09063486993902946720c692c45499a778498498778f26584e48f08f24cd30d301b4d31a549058c5720ccb334eb)))
(br 62
(pk 6 9 0x32c54c3e48f2c41e4b50d30788739f25496a2c59d0b91630d354cb10759521e21a675832e518ee8eeb29de5899a9c81a68a834d151344bcef1e421e778bb047aca25c24d7334c21e778bb0bb16511f3cd1534dcd2e4d5)
(pk 7 12 0x796740ea1de5c4792d455c1deab9b615754ce7294c105a83c9aa1431deb784d9766089a1b12d40bb39c69032d6f1a44d0658e65a982b68da3722ae2ae57865865936608578778778d260ada5287783b875828d653bd6d0eb08f3bcc12723a83fcef27236832ceb12f08311e6c5653bc3ad6d1c4b1069aa625e30e34d53045b0e31b2e0c15b4a52a4cd)))
(br 182
(pk 7 12 0xd5819e70cc1665575c42d4ce86843ac698ea5c95a2ee0d38f4b3accb66b3839c7991a1ce4984d9b6ab982b28d983c58f35658c6946c4f155d71060b1e10b32eebac61cb6c458d9d0e718163c0d2568c136d5726c0f2b88695153041e41e4b11f2d8856cdf8e73643c8b10cd0fa7cb3a5aacac386c4d3039d670739f2c7a1e1b21b232ccf0d92d56f0d38e6b62d5ae2a986686798207c99ab3b621a361c36436434ccf3356716754d9d5959b)
(br 102
(br 206
(pk 7 9 0x1de15e5b8a18cc97630e30eebacec78b78c394630e15a23e549b6698c38479b6a186d87f8db0db34d976e5530288fa34209b65c5ec4d9762891a11a6080e416328c8f234ef03bc391f411e778478b24696e58aca15b0871a4ad0cb96f09b1b6b19b208f3bcc123559)
(br 230
(br 172
(pk 6 9 0xcf584830ef134af1c42bcb08b08f50f52c2b19b246834c9b2b40d24184d8679de2688d04d8a209b144710830e20d384420c716e4692b4c1)
(pk 7 11 0x758ef1623489a0b111a34b720b111ab78c38758ef63c234529b2978146659de0d962c42d874bd631b30519de6daaeb884b84b9d60f355c61cabb7211f2a4db34c0a763d571871eab8a86a982162f658cb71f4272758b185ccaf09b2ed7b0c38a29c9ea469b202ec831a4ad30409baf658d9717308d5ed8f0b191ac39de0e208b3bc56875858d8709b9871dc8b3bd391f4b72c565))
(pk 7 9 0x21e3020d2dcb0e21eb386cac617b30e17b2edd76d4216c3acec7830ea18304f507a9526d9a6e2aa60d20419de578e21ea4684181de478d21a88d305590b136a0b72c41449c8b1234f505d86a9f26c85d9392341fe77816e659d60bb1dcef4e4b11f565)))
(br 206
(br 86
(pk 7 10 0x348b2828cf15647907305baca1821460e673cc114419ede9aaac8f2d28759a1069839826c772ecef3044906db7207f9de32e43cdb2ed650ef0c79de5dab23487582ecd563cb182c4f10699e2dcaa60d33ac6a81b65d93934cf55942ec34c1cc2bcbb3bcc1058c8b15e6a8579a678ab23c91a1e24022ae1a6175431bf65db954ca9)
(pk 7 11 0x35459c2fca9364144286c385fc06b3b1e33616f30458b2e01b24996af48b161d430ab9e20a93c4166789fe37a37e7fb5ecb82ccc115636e36e0a924cf161c304bbade2ea86dcaa60479a67a85f811e3ea724d9b22c434a0ff2cd675ec10f3bcbb1a436c56c87a72057ace399960e725c43d392cc35305650eb07301dc4915726ccf2ecef0730ff2ec1cccb16316f3acb30d559))
(pk 7 14 0xab830e3ba2a073174a947c33c20c478491d436d0f09b8ba08b2ec1b434a248ea0d3176c78d247aca3b8af0cf32cef0234bb5944e423c9334c3bc24ca932ceb0930eb58c1b6392126879a654aa60db03c91a21e349a65d8678608c38c3b1e698d29caca7a854c5ed8f1532b2cb91a2ce54c524c7ab2699e2011f56465d651251534c5d97210b55c5645957134c2bc0aedf88b34c34c579de8a8bb050db959cac8579962c654c58da13d4f11e4d5))))))
(br 164
(br 88
(pk 7 9 0x4e4302548d33ac4dc7f830e9896a2ae06d1f5396f57d39c0548fa5e87595aba9ea1a62865e856ada06d2b457c5a452aee9cafa788c18306778923a857ceb1536743ac3fc750da1a63495ab680920e25a91e778bb9631d69b85a423d630af176469de7faca1a61de34c49075861c8f3bc750d30699de3495ace86acc3abe03b91e778eb4c41a61521a8ea1de1a4ad0f10d33ac16a34c773bc7d5dd395f4cd)
(br 84
(pk 7 9 0x2da1535b5750cb9391570a9b2eb4b3a66afa18767c3346cd630db19a8eb3a1ea2f57511d0cb99ace88e8f501fe41b2e668d256afadc819633adab7e1bd4e57d1f44743bc0faafa72be99a0ce8ea8e8674492344742ad6d1bd5f4bd085a1)
(pk 7 15 0x15304c5c50e57d6e455c2b56d0bd06995656aeaac833aac85d5591591591457d34c1692c6dcaea3c2be8ba8abafaac80dcaaebe91645455cbb0c70d318ebeb3e15734d596951d354ad031d6d0c3adabe9ea0933bc7ab725a8f22ca16f2d430e5ab3ab685b438811d455bf1447d2f452b4233a2ca054c9b3c50f5d413e4d8ba8a2ce86a86f4496748d2f45b4a5564d9)))
(br 161
(br 172
(br 186
(pk 6 10 0x15754c7894a1b563caf863cf11f4b901aa3e5572ec559728e855d530ab86c8c525dcd58425c759721b26a4f104586992e2f62ece736421eeb8878afb5229887956788fa5e83c59703c9aa1aa7891f2ecad)
(pk 7 11 0x18b0deaa62a6694796740c113ed2b16b686085cb921722b42e4608568b90ad304bb6d5e10b91970b967d231b30568f260bc2d2815a5c85c8c11766ab3e1e61827c9c565dbd5f41a65c8ab9aa0d31825c8ab9e2b6af61a733a17219a1e26794a1822e4305bd0f10ad2e5dd2ed9f5f563))
(br 176
(pk 6 9 0xa9867d690e761d7d1b90d307c91eab826c4788ec3afabb8b8839c2945c9e21e26a83bc693352f5f5630cd0499de58815ece9de1a639c8a98a3c88a85e83a87907431e698e71f5752e51d)
(br 156
(pk 6 10 0xc10a99ea2c457da101ead6adeaf86b58f54cbd5d40cd15a60858ce72f43ac1874c4d31d65e9720bd3345886685e8d31f4530d361cf157c1d60d33c475962bb839d870eb5bd3154d7d)
(pk 7 10 0xa954c35458c5bc355a555d9d47414a548152d59ead286aac60f5664356eaac6b785485a85e982738669a50cd15a549ea30e30e0a93d56f54d9d5a57d08f1d63c457c16aafac661ce70738739d61d6b7abec7819e979cb5f45bd536740c157cef1710c10db45439cb557cb91233c41e2c79691ab1ab63c6c59957d5355d6d1830aba461152f45b4f16d43ac55d6d07c9728eb321626856f57d75))))
(br 156
(br 169
(pk 7 10 0x6c9fe6682b4f11a93057d0ad1310f52b466aca2c618249afa6980c59ea569a6d68758cd1870c3b5ac5824656abeb19a6b2832e5497a3162a4eb5f415a6986084699a03b9ea5685699a69aca0d33ac3355f5f5e91a41b43acd306a41d636b025eb5aaf84c43fcbd39c4dc63caf9a61372f46ac5e825d2f21ed9926629d6b287585e8389ce67869b2e2ae0cd34cf1032cb51f40fa5e8da738b19373ad5f5f4b1)
(br 171
(pk 6 9 0xc1754348664d31f419e85833cf105516a5c826cbb11e17a2c4f13355f58d7d0c705691e2c4ef0afa6e5f426e568cd05c95a1462be4799abe9deb183bd8b4c40cf2b5bd0d20cd36cc73d565)
(pk 7 9 0x5497a7586c9730b11ea6041ea342c081d658b02d4b5a5eabeba86685c9ea0f223c1e433ab099a69b0e18e4dc0d361dbd6645ec11675a6e0eb6b5612f40ee3fcb13358102e4ef61c4bc3ba5cb0ecc8c38bb9873bcff05b8669febd82e4ad0b13342c4933bd3758d65)))
(br 155
(br 172
(pk 7 11 0x468b186a95a3c865d5716f12355caf6945840cd15365dbd674056b0219e66916d99deab83ad81181062b4e0cd54d9d6f597011a6099adb85cb0277ac6b286943a6396c5b4ad982ecc13661976cdbd3bd5702ae6799aee8ababeb1afa16e0d2cb82ecc10f20db1f43ac932e4ef0690af0c565c2dda51e59d01c4c16d45cda90389d63c4c52f43bc2f43bd6f6a42b4b747575)
(pk 7 10 0x17d08a8f257c3341e4b52bebea3a2ae23a33d632bea983026c8cd0cd65d6316315a15a19ab183358715ac0b667581ddb11ce316362cb9d6af819a6c98a1810c52bdb317d57ce70b90cd57cef011e5a98a6c8459e604da2a5a86295e2be5d9ce16222a2ecb93bd1d55d65))
(pk 7 10 0x1e4eb07897a0f1604930beaee1815955733c2e455cf547cd30791521528a8e28c3815ad7ad254b3abe8335570459ce0cd6bd5747c35434c3e5b16046698ab2b2e0f11ceb183d475b0e1ea3ad6f714d8866839d631d93acd3b5a06d99a7cb62b2abe12f33a588e28c7b3ab486d8eb5bc69c2fa47cd39ce60836cf96c432eb48b7afaceac61e2066b161ce3c58f715690c799930419ac7981714197594f96c55f55d6d))))))
(br 195
(br 162
(br 169
(br 161
(pk 6 10 0x364375b30f1272c788789cb1e538ab92f13943c930759b663d6f039d0f3c43d56f5c40e729278939073a7213943c23cd324d67039da93c5716ac4bd9705d5d33ac19a758ee1b6354f55bd7d)
(pk 7 11 0x75863ace7f8ceade12e36c36275a3a25e1b21e2d79fea6ae21f239c1ce6bc6751d6a432c674c119d6bdb93ad7d02fa49b46b28b289caead5819d76dbf2d427256b56b38b283b69cacace81363e59d594d556c2346e8a49811572cabe8c085691e6db722ea3e4234db3640dd604f924c116d583658b29c1f2c0926d997e1121396ac93015ab3926b28595736fc1366d8d7afa07cacabe94e11e5cc2ea9c98159c936adc143cd3))
(br 178
(br 92
(pk 7 10 0x8a8799b20d53043cc5b46cd0b59c32e73ac66c92e10b08f63c5b8f5364a304d95a0fa29a5b8f5364c704bb1e5b43d46c88a8a6b4adc96e2621826d9de758b68cc8f9272ad8e083cdc174d67181126047a9a469b25f839c6f126126ad8244a72b6c08ad8988ad91e49a2a2b66fc5f4691629c9de1ad2dac797d1ce08d2b4c09ea29a5f4738604ad3d5b947cd3)
(br 108
(pk 7 12 0x2dc9718217118f18f664f95842920e70f2ccbd23327cb3a2e826c8b09b39c3026984496e7ca3a1fe03e9464586595e5b99a5a8c790b0ff26c1e411ec78d0b7269839d5726dab25434c1ce5f8e60f22da798398b189f14e669d67f869839cbf1cc1a66a8b2c5875826c8b1ea3425845ed9d2547906959d254e71f416e4b8b795e19a4f84e4e72fc1732bc5ab3a4aace2c61a33ada50f51b637216ac792a69834c9b19d5856d23c8d)
(br 124
(pk 7 11 0x2bc7934c489aa0fa1363c8d50d508eaea2b65b5616041ce1c8791b12253934cb513906996ab686d8d3474c1077829c1dd5b28cd323c2d40a334d9d224058b9a77a720ef5b5b107982e9393bc896744b5f40fa224f51aa0289125a9de5b8b1858cb75bc08f1dc910ef01dca356c8f224d336ccd)
(br 156
(pk 7 10 0x18f22415c047c22c7b3a4495a6984a811ec79de1360ee479b61962cce723411ec78c79de03aab6349b65698217e01e6b391ec78ee7a8db09106db1618f5bd310dc2b4244a706d8ce44858ca33fc6303b9620ea1ea2e8b18568224ad36d5b1dcd30ad8ee35a7a828cb107d0772c42bda12259d2348f3bccd)
(br 164
(pk 6 10 0x34c5bcb1025d8f34c34cf503e9de1a6382234ef6749135434c0d36743919d1a4ef07796335a0ef67408f674d32b5d11a440a0ba2347d674675b1684890699d6362092ce87fb2e0e214658c8d23cef2c4cd)
(pk 7 9 0x2c45682cc8d1b611f3ccd31a10f31dc1a67991af386d92e08f63c47cf304791a6da2a6083682da6091ad686747703bcb16743fc1f45d65ca31340ff234cb0978ef1cc7718c58c11a1dcb73ac1ea2e82da568ba3b82e87a9b6469a60568ee2e8b502c55b1dc174f5234ef23ccd))))))
(br 166
(br 92
(pk 7 10 0x23e378ab9153bc59c59cbab4207d2a45c48d09711a73856c8f16710b5f4690539de7383e9b317d4c49334db93c404a8de3e9ce04a9ced4856c8f08f24c0a96ac7d39da515b2622b63eb02699f22c202e9524ab020abb6abab421b30d9b7eb6b52584052b7e8fada15b73436685ac2dcb02348093254d339c13e53873d7359ceb0b6aaec08b38b981bc75152da82a5b50abb7ee6b723e85b4548fa04d26c6104bd6322dcd294f15c4d9)
(br 213
(pk 7 10 0x18f1fe27d671f456c5282bc499a656b9a15b3accd1810579a66e82b5670d35d4f14e43546041e4489aa698be87704497e6583888916e5799a7c822d710b72bc584b691a0cdadad486587f842b8834c9b0a7234e703eab6c09520539e23c8b0a5e3162da152baace1ba08f63ca750ceb10b2b608f3cc6eace638d08bd96d5c55729463c4999707cb4a605610e6bd2366d48b39a96e4754f49cd352548aba2a60571254d9)
(pk 7 9 0x56db934a0a536455d150d4aced0ae237623e31e47cd90d91d6adb52b682ae799b2684126365bf1ad0d4ada47b1e2720f9184cd3bc1b269a3ead855c65b9a23e15762db93342eeab855ccd4c53910f1810db55ccd3e455c4bd973422c23423ad2f50c1a155cf347cd9864a3)))
(br 151
(br 177
(pk 5 8 0xb0ae26c97323e31e5b447d7117b06a9a92ce3bafad0bae2da5c421647d7d6841b2a196d5bcb9)
(pk 7 11 0x21eb9823ea48dd1d1364a51ab39d4310b19d5b4356a4a86b788a8b7972286286b782dc8d16f294cd1150eba86daada6cae20c0a9234a6cb6a0a5364d59ba06cb4a6696f06eba2525ab67472ceb9492deb6aee1c3674b68585ab2da878b6878844adea19d60609b22e656b4a0d59d6cb85bc365ab3ad434746c4364b55b57106ab820ad2ea2ead0b8254866860b7212673839c669d63b8738d50d5254b96a443c286cb9d63025cb320e72dd395f567))
(br 142
(pk 7 11 0xce80e762db933ad0ac614934c1aaa49de0c79a6e99261961dc32da906694638231e499a67c85885886122415a778973540891627596e34cdd5259d56c0ad2a4694bab42dc81cecba86cc86e854b72286ccb3a1ce1f26e86e98e15275b52b38cb86e4d95bc34ec586c8c7adea1b6a2e60d96d41827c86fc731aa6c900836479664dcb6ad2a86ab8b7ac20cbadeba86e8858d58b950cc110b05c9b2b7aeada96159d71)
(pk 6 8 0x234db5bc196b796123eb187791f55c5bc6696d0bf0b68dd364c759c2da6c85b5431cd3decbb4aabb561e21e2d68ba8d50e6b7256afa0f334c6c83e557604584f15b4b9))))))
(br 166
(br 92
(br 138
(pk 7 9 0x62c8f91607d1bc5b98e6c81f4b29b218e3656d34c31c16558c2c4c524cd33bc1ad63cef1812d2b6818ae6b025b4d93c41920c96040fac08e662857c732ca5cd8b24c1f424c8d0978979de45854c9325cc532c18ac08528c515b235610afb02595a10931816fc57c584a562c69364eb)
(br 186
(pk 7 12 0x5496d59c4c4519e20d93c50f05496d11f2dae686e4b707f89cace21608654b5e4f8de3422a46bcb725c6e4f11f4d931c39c6c83523eb162bea1b6a18a03bc4d3147976415f1f5a14e53116911f11f69da95b4d306cb022d27886c8c5b9a0b6b5678ad2025cc5604c96a59f0628628ead88db8f15a41742e2d984b9923e856d8107fb0254897315a974c07fb56d98fa2ce06f6cc2a5a51e2b9b6a18a18ab9869cef56dcd6e4eb)
(br 210
(br 42
(pk 5 7 0x5c46858b08f83c8fa6c8b8864ac2759fe2ce0d33241a7314d33e5811431923143c48d26d6d)
(br 30
(pk 7 11 0x4a8738fabe8c70cb0ef24c3bd733ac17d4c46f1713bc2544c44991f07792647c436c43ac16e49b723e856c5b4933bc0771f4933ac6132418b33eb68fa1ce3724992a7c9a60528951856108ebd2d08b69611fe21e2c2699ce21e59ceb5c4d9)
(pk 7 10 0x1ce1b92a4f143c6386280c5134c91cda905499608d32cbf07f9b55c423422cc5585736e4eb0b6a4611e5b5b52fa1315c4b6842c732c25b57303998a2be2dc48ca31f58124c5f51f0dc91a06f26c498b39a10b38afb9a3c92621e6d91e6282a463c751f4f939cd3)))
(br 222
(br 42
(pk 6 9 0xfa779921a763c6c86c8cb9a67392a3922e267ca93ac54c1b23e8b29713acff02a4e73641e2b8878b0262832c739622fa2fa9c8be9f56a5d333e3eac6e68e697d1b13c406ca3ee4b026a41a63c5813143c48d26d6d)
(pk 7 10 0xb88b891a2e21712b4f2b025487f832e7ad632a5e519218134c758e70549815c4d9255a91390d4afa0eb7a439cf15a5dd05a4695f458c5991f10f50c32c1f4d93c5712a5b508f8fa2fa0a55c4d92a45a4f11811815c4648788365c90d9604a51843c5b126d6d))
(pk 7 10 0xd9594365711713c432437269ac208f9a66c92a2b5810b09b206492ab0b023c40956056104ab02d483aee8594d91e24683e5813421a63641f4c081d669ae26c92ad481963e9315f447c47d430448fa78ae2da952039d6372478857c95605b1074c7d6047240ff364951c91f581685cd04a8a18cb8e71f5712a40e72cc951b30d31b2e98fac0805d1f5432a4eb6a455)))))
(br 180
(br 48
(br 206
(pk 7 10 0x58c17d65cc960432463a3a1aa152648aa07d19b6d4c911d3541a42b4c93c5bd16d0913546284488e96d2b4c94541636e5b516d47c63c325770c962dd90a70690c92bc8fa8635626c1a626cc91f2e1ada4783e4912c20abada54afac0854d8b0d512f54db90b708911e6492366c32c7a448d575b57d65ccd)
(pk 7 11 0x1526696116d07599a0a92b4c907c99a3922a436c55d8b26cc95b57d6f40788fa648388cb95266afa192314beac2dc80f11525d4c91c95c47d0ad0569a664813e3e9d6548d2de8136788a491e648375e92243e4710dcb161fecb9520cb224628ab9730ff65ca95c4cd0f91a30cd2b5f1115044b3e14611e448f965ccd7a4525755b5b5))
(br 62
(br 120
(pk 7 12 0x4541aaeab4215e39cb107f86857565d731a139c354116cb8e72a40b3ac6d096205796368597324556741ad58d97525bd0af19734c2a4de862a2a75b0214629c1c43fcce91aa482a8524b160417723c8917411e69855324770cbac660413612ecbac62c2c0b6665834c2a9920a71a465cef3fcaf33433a6b4890d367c28c48cc79a61ad48c19d63c937259f2c46b431ede8c785395e66b920a934c9b3256d)
(pk 7 11 0x499a60911dc6599a0d534c584324ab334dd0ff01ccd35f402e98e4d9a65499204795e7f82bc8f04495e7fb6a06922426c29c8f0398af23c893257d3342b424caf0c9334d53bc0b0a2a578a9863d73584d3314e70b8843cdb6d41ce6d8dc9527f8ce8196d98f258ac26285b5bd12e18325c5d46593e5499208f2c40c9674ff2a4122d98c9062aa6b28ee1523fccb334eb))
(br 34
(pk 7 10 0x354375810d54741aace8aa08e9522c236ab68cea3a3c98a8a83e4468e208d67447c5783ac6322db52a436c1aa7c86996e3b811e7594e34922668c08569e21aa1525b4c55d415262a2a0da9f23888d0da8e215e628b690b0758c6da916234a90db0a99f21a65b8ee0eb29c69244cd8841b418a8aa3a0f16b43c48ab6ab68dc8dd1ad0b1454c560605)
(pk 7 10 0x9c85c46d3c45246e8684b1315810e48d5674605614741527c82467898a374b15b42b4152cea3a1aade86a8ce98a2a8244d502892236a35479315151b519d0b0ada448a20756d4174a93e42343fc890469fe488d26682a8a90d5078878992ce98a1aa1eb7a11d3143acc90ceada54a2a0d20d2b683ac636d432e348a9234684374470c55943e4354b71dc3749185488d3fc69244cd035e9))))
(br 169
(br 175
(pk 7 9 0x1c9089334b0862d3916133419a9ca62d88324e4a92d4afa08e9b24e5a95d40c93acc5098b060c979474d835843ad5b6a4352628192758de093324f14c5970eb1b2272b29970b09b21f23343651d34c3523651d3adab62d81)
(pk 7 11 0xb28364bf55c24d0f07f8b3996dc8498973242fc14a3c47f92e498234ff21e539b275853818b3c48b6ac4c411a629b25383c58124cbf34c4c45942957104991e648b8952978334970538669466c9d61d63066e5630dcacebe84b88e8604796e4eb0f102e92a36a3e9b2ea84b99ab89527fb2e2ee066a922ea6c91e23a2ea364738d6979d643d43))
(br 213
(br 120
(br 108
(pk 6 10 0x64862862ae2528b8852ac22e205ecc5694a5585770511611163c86295f2a5813ac1a5585670dc91a1491f41f57108b604a93ac2be4d98e7f819a478a50a5604c910f033a1ea1ae22861362a450ca509b334c95256d)
(pk 7 12 0x3fd673ac0a52bc8f18115f4c493014a6295e4781dd8124d9f0499a64d824ceb0c503e875314a1b3e578c084495e06055b19f5b4772b48f34dc909898a1260af24cc53ac2a431e50c7723cd36e4c9034d3157c34d670c51a6baa72192069334710588fa07724cc92a431c57d771754c4d5177064aeecf80cd6b5c950d8f0cd2622fd5f34d49))
(br 127
(pk 7 12 0x37ed28cd0e18d612adf9830cb91a79ace6c86c98e0ba0af59db9034adf92a62857c9504794a167694953147308d09331457cb8b6a0fa0bf31439c5face3985f8d62e26e46f744a936431405192a6c98a398358cb051afa364952a4c904595211665822ca916d0b693e29561234d9334eb)
(br 106
(pk 4 5 0xd94746f131136254c9098891334f9)
(pk 7 11 0x2162399a0f212ac082daafb862bec09e615f1b6629ce698d280d2529226684f8af9b325425e11a4f8ce529b209f24c146d292a649d602b56d3ccd303b8a48e6699d60c90ba4488f9b615f1a4eb33447c1e669abe1b2115364e707c98a09b3cccd34d6d0bf0698e6334c903ea2a16e36ccd15f024b4a6483258163c950cd08d14374c67294d93ad6123c1ac4a82cca512a6c86e8b381e56747404547510d9f23cd30578d624c4bc952a4c93acc7))))
(br 81
(br 257
(pk 7 11 0x789b237423e668779562fa1dea49e20da88f8af23c19b2bc613525299ac1ac2a18b687798e2ea78aae066b1ec08302f2b1ed2831e75b025b4f11770beaee7886a57d0d291eb0b1e3023025687898a2fa48c5dc5dcf11dc2da78996669dece85f4d30d32c231d6d47d5b)
(br 102
(br 48
(pk 6 10 0x3649b16d11f08fadaadac2d283e5611616e4286bb84dadaa4afa0abafa7c85956d0a1adad28136788a18c5294510f1246238bf6d4d95c41ba6383751f0b096d60da70ff306cbac605dd7d6951f56d81)
(pk 7 10 0xa484dada1cb27cdfaae0ff136b685845f5c92948e86a1f21e26c98ab18578604af23ec58c188fb6ab089888f88f8aa4dada2462fac581926c936b6aae08d3c45b436d6147d436c45f416d5f5493c47f8588690b132c5f53115e1563c46a43e5616e40b60436c2257d1562ae0baa49e23fc6308f8ff5940ef58d836bc2ae47c5d11f2c447cdb0af48c4723c7d))
(pk 7 9 0x1716e4584f93140c518431431c9b1e4a50a5254c906c8dd31c0973245c4d958cff0dd0d91dec083fcd92861d647d5b6956115448c34cdb0cb3ac08f3ccd31a90c098a4786585798a7f9d6648a48988b68dfb02629922fa123524ef34cf11b40ff3656d0f150c1de638bb8d93c55711f56d75)))
(pk 6 8 0x14e6c8669d67f86987f9b26a828660cf15243a266b52b687885b4f13657108f829cef5b4cd06698350caf08eab6698d297b14a0eb22ad48d21156c46fc50d6d6957136561))))))
(br 164
(br 178
(br 115
(pk 5 8 0x4e4d316215e3ac2721632a64d912479a65e8a9825cbd3fcd9)
(br 119
(pk 7 10 0xd50ff33426e704b1844ada66b5a2c62ead68224cd07f912cbb3a3625d42bc34cd503491215e648d53359d18c7d0669aa0d558dad04898e19a122539aacba622fa2c456c15e75ade6484c4b51226a8584751611a43a6ad8b08d248848c2fa3893912cb12d42ded089c9611a42c65783ccaf28cb123416a0ee569a60f31a41e6449c16c46a9612bcc93348f)
(pk 7 10 0x364335310d5066a626989a16d3649885d49b0d52cc35531135970d50b33646942fa63a62698f20973346a82c646b42474b69b235e1314e5530272d5b463babe6991e0cd26263823d6d0b6ade5785b98e6c80d56748f23ebb8c793154c5f46c56d08f1615b51f0569922dc69d7d4c55f34cf30d90b78b0b4a3e81f41dc8f2bc11e578f2569920b125c1122a99266857c57d3154c57cc708a99206958454cad3348f34ceb)))
(br 190
(br 169
(pk 6 10 0x19ab49d655d9d056d9d1ad11e604adaeae099734c07599af4ac2af8788e99d625e1d6b7a6206499ab096f47543)
(br 175
(pk 7 10 0xf118e34ccd05bccd50cef0f10e4b560d2669d61e2698da35608f3344969c2f416a3bb5a0ee6984c41a664b5a3bb4e169475573540c71a63eb523fc3026683bcb12d439c6945a9e20479de5899adda629c826c31dd36ac34a09191e66ba2475ab50c2ee698e747d61)
(pk 7 12 0xb523c23c699e221e19a3d433adf887b2e7888eb4a8619d05691ec7ada034dd165d750b4b2e5dcd53d5570ba9de1a63bc19a779feceab62da1ba32e6683c5313542d422c2dab79ab6b435478b2e66b3a064a6278aeaa1834a23e66adaa1ac2978ad9a70abad250c0cd55cef324d50c7077b2e19ad58cd96d5bd690549ab65c35408f1e4ad325a506a9de5a85884791266ab6ce8a195b0b69622da64b0219d22450c11277b3a58850cb11c4cd5851d)))
(br 182
(pk 7 9 0x19d2ea97831c77024b92d382c4cd1e22b5b157c3c41435bc47d770ceb02c1946978e48b7b321a626263b623361d6d58335a91ab1ab26c8f50c192698d29ce8fac2afba21b223c31c34c56b621d635669ac2af86e8b08b0b526485a8d88da694115675616fc16a50d616a5d160d1d)
(pk 7 9 0xc7ad2262605970d319a16f18f584eb5dd43098abe2bed88a9963034d9754d6908a86499ac183348ab06bd8a983bceb1cec1a86b0b3a8e8788ceab62863741436b5830eb5dd694bc35663c11e8795b5ddc11830eb5bd4354d75))))
(br 161
(br 176
(br 182
(pk 7 13 0x6e82d4f93646ac578669b60d5a1eaf9b21b223a538beb7e31eb7877814e24da51a963de736431e334ef48dab05a9b20b534cf347e0523c0db2e43343c4b5365c900ab029126486d8d20cd055224c91cd16ab89b22f61b21b2d5b8abab52066b56b886d82d4c915f7446ad71365a903ac26cc1164c902ab8a2f61e25aae26cb92d288a971664a501b33647d5c4b51c91a660c970b53c4e7)
(pk 6 9 0x5d433e0c96e46b6ad7d0b787583ad8f54d1567423ee487795e1a61a68f91e15e75afabb803c9aa42c8fa5edaafab182f669a2a1d62bd6f07c8af3348aafa22a1d619a7c857c0a478e76751d))
(pk 7 13 0x6a9ea0933555707c97a3d40d51bdd55bc1f27ab4abe81a664aa60cb9a67a83d4cd2de60857cf53543d47387708f02248f334f51cea9b8a12f0eb1eab7aa6ceafab48b886a82f4f16b4324b7a3a3060d376dab32e1aa39c3c4758d36ada95f55f5d41572bc7599a2be0f10f12f55f6acd302a478abed59ceb685bc34c27d8b54d750a9b3a008f2d47d39d5f34d3105cb1e55d635f539))
(br 169
(br 156
(pk 7 10 0x5f41b2ba8738c08ceac66caca628b29771312fc12323c35612a53b16b29ea879a62ce1b27f834ee89b52c2c08356e88b0b6224612225cdb335817341ea3658b15b3164db5ab2873862d310bd2fcd31750dd33439ca974c39cb516106992632e1bae286b5ab6c4bd62c9b5f55f)
(pk 6 9 0xcd0334eb585810362979d6c08674d9335975940d3475970ccabe3560c76ad8b06fcd7952cbb3ab4afa0c93627587c8d6ad218273835acbad275abe33a24c6046b4c0b4e1813e5b157cd359531))
(pk 7 12 0xbdafa8e863cd906751d36436c0b96951d05d334d93d4c50cd93e19a0a356d8163cef59435a3823e8e099d18459c734d357d751671a60ef6747041eacc961674d35dc1de9b99d58d65015f23dab58436aaf8126dab1685ac6be8c08c70d306756111cef23c16731c1d363cc54dd810d90cd2be6db167a89b8684beabec5863b3ab180bd0bd2e5a134d8b4c56555d39))))))
(br 209
(br 161
(br 190
(br 183
(pk 7 10 0xeb0eb1829891f0ab1d610f16adc887b52a29ea17512f1d6d583c4bb1b60ba91ecc85aad2609ea98abe35e1f23725c97a1a9332ba9ea0db2a41ea97b523e5450989a963d3958c1af43c6bc8b0156e899a4589799d155990eb1a919d6e5455d5530dd1d60d5254bb098a5e1d64a9161763ac3ac3ac8b4bd9957d49)
(br 177
(pk 7 13 0x5a458467d5915ec784b87795e0f125c57b1e8586a91547c43c7391f02a4cf39da72ee3321ce7c812a5c9763d48f92eafb421ef19943c75c3c43ae7899e87b3e97826ccd0a92c22c28a815a534a9734172a6a62584f16e428a1ceb0a5e1cea6b524e58f0f503c4e724c6a54d0cd3e50f57dab)
(br 189
(pk 5 8 0xa6832e41865c830ee6999e0950f1565972bd770e70bab06115475ab5852f)
(pk 7 13 0x27247b1e31e578ac8ebb062ea4bc970d9a9234a304f52ea17a9cabe05c8faac874c8f8578185dd3aed29761f2cbab2ba85351f034a47ab28fb6a23e3e5975a43d43567aa920c7b6aac87aad260abe69b3e175534514272272c5aeac7aa61ce32e1e978d995a439c24c272478f16a5750f51a9182b683548b0e71ea608d49c50dd9c581c4e5e36d45d4c5696ac6ac5256d05d3d59f57d0f))))
(br 186
(br 203
(pk 7 11 0x34a23a4e55f0e70ababeac84c55f5bcb9067ab21575651d18315966c4c467d5969456425ebd9168a857c55d5948c25c4daf617b53463d593e4bb6d4474a4ade6a8524ac8d322c2be758564d912f5244c463d5977c8b53458cac9d512f09cabe525ad159735a91630afb4298a1e5e9e215955d45)
(br 193
(pk 6 10 0x739de1a91bd6e435278a92ac95e4bc0af585af09c9a13055f5bc56467d692be1e23bc4e58b15f15f39da90b495f53463cafaa65bdeb1d429a5c863d596e4b73ac4e457cf50af9f22a6a6ada0789ce3055f4c50f)
(br 199
(pk 7 12 0xb6abe0acb4a6983acc157d9f0a9a1eab88a82e25e9eb3c42dd156bc564564b89e2afac62da1e2ab88a8d78afbd6372879e235ea2ac6d080b694533c8b3c45153943c2c2cfabe316ab8a685e867a9a788de85490f4bc45415e4590f3c54d6bc2e278abeb1b562c24e45c4b09496945b439ab8a623421ead6a72af8b0879d5343c585236e56f)
(pk 6 11 0x699f20f96e41f2dc80d36bdd3564bb2b4b7b3a2ae48cd0ada25e2922925baee29a1bd2bcceaee33619ebbaaed085c52f6ad7b19f21e42c3d466cd9b7a8f81b743cabb72a9887ae2d58d7891ac2123585775bd8b))))
(br 182
(br 189
(pk 6 8 0x1711712ec3d58b1591bf5c43642c291adebb8ac96f60da5069857a9a38a15e73ab2bbad20f15640a52bccf5dd9b)
(pk 7 11 0xce8ceb6acf86686995f2ec33da155c6856f19b0d59ce342a6ac61ce5dc2b28f8acb42cd8ac88fbd2356584b557d57123036c6955c3647a5575855f5bc1a6af8356abaa6ce9a119f1b51b57a5575642be738b1a3ea6ad2c58d2857c2c244ab2d285159b68462dab55c58407c97a2bd23585a50b09160ef1b23256117260abeb786085a8e4a9a5c8a48d0a9a78ac6c7857d9f15f43c35ab481b247de93055f5bd83))
(br 166
(pk 7 12 0x16167d770146cb8e6b7ae483352f0362da8dab7ad59e21a7514de85c9ab6d5c963daf5c563034a5c85647b3c4e70564cf5dc979b2b88698af0af12333cc1a5eb0af63062c62c647d5f62c47c36c8fb3e11f65d63069834db55659f0f158c564564f35ecaf5dd69)
(br 162
(pk 7 11 0x304694cd06a8fa1632dcad6f447c1a6abbb233e37ada86088f9b22c6c7b5e5db3a33615e34a668578694af2b5bd5dd7b1a52f619e2bc6bccd1570cf15e6eb4a2c62bcacb3abbac212f2ee2c65bcd58ac9ea21e5bd1f62c356ab8e48d09b1734362dab7ab1b1ed78bb8abb2e3565646accbaaec7b4a2f62ee0764cd564cf5ed5766d71)
(pk 6 7 0xcd3645dd530abb16b486fd7b17b064b06b7ac216318f55ccd19905e9f2b0ade12331eab835557565a55c51d))))))
(br 152
(br 164
(br 122
(pk 6 8 0x1aa2a6a2866828a4499ad086c4cd0f2d2aca0b159432eb1b5a1aa2a4564d32f5750af9d63540eb57d6f7142de458d369c1592dd6f5d57d)
(br 120
(pk 7 13 0x2ea5e86999a17a17a2f634c8d20d9d15f17503895e6699eb68ab95f16f2be0af3546983c8d30cc42c69b3a14843d570acaf6b7b9ae98ac90b1a6dc8fa16a16a12e5ea1633a5a43345aada46807133c8b1a464952658b485357d5ec43c3c81dccf34d5716d19d066aee63daf33c65d0f16d57d6326c2a433aac8ac8e215e649aa10b28abb95f34cad)
(pk 6 9 0x19e31c5ecaf0a715f0d5564112514ad3355734c58c57d0f39c2a42bebe8af86384a8ae5b8f22a60ae3c82ba3a5495a08b2a434c5498e5e86585489722c57cd3334eb)))
(br 169
(pk 7 11 0x5b416939c97b2e2d2afb5618a1e21b663832d6d0cb57ceb6ac33a2bebe85c8cb5b4f115f12e169302b69967591617d05ea3ab684787aa3aaf9d660ade1f21e21b663b562be1ceb69822be65c18a478ce96d304e722d570d6ae21ab6c57d066b022caafb2e23e3aed598f1ad5a46647cafab6ac605b47aa46c08d7b16ab8b480b524dab62ccbac60b6b56c5aaeaf8a68b91ea19a19aac8605653d55747cd3)
(br 166
(br 177
(pk 7 10 0x1812e4f917d0979a72e44bc4bdab3c58110f17647d8f5cc1ce978b6b1e0e79ce6788fa165edaf16d11f5f55f62c31e335710779721461de5c9e2c0819278817273b4ef68b89816e50f23eb98b68ac8788755a11a76c4b96cd7557d97)
(pk 7 12 0x1e273a1e0eb1a6b289c8c72f63522f6d98758685393c52f43d7557c2bc5d4f11456040d30db334f95140cd604d30cd564f15b4019e57b36bdae20b91f2acaea6a8c785d4354b943cef51434c335590d3604565753c5970679de3025d4f10ac9aa458514af3345d434adc834d9b0c55d581594f962d57))
(pk 7 11 0x2de1ab126698c08c7b7a1dece9b6c5aca2ea0bb334bab3a2bebe8de9a506997aba8b7afacb834ace848b6ab28c796f5f5b90674beb1e2faafac60334ef62d6555c9b5642ea778d08758ef5c41de1eabdb16be875ada979570bb1a61573ccad026c6909b2b41b6c587595a12a2b57d6e4c10dc9ea2fa3367ab2e3720c79ea5db3ab999a9c8c787786a976b785aada31e16e578449a61a636c5dc2c4674d8912be9af3bd63334f959545))))
(br 98
(br 166
(br 177
(br 197
(pk 5 7 0x1a9684b6b1e08592e6c85ecd95c431eb89f2d786856916d4bd5f)
(pk 7 11 0x4bc648779153544bc43cc93c45dc2a46c99a7f8ba9712b60a910f3c47fb4211543c6a8548bb15e7fb521fe8fae6cb8366b8ac20a93fc2e2de9e2073dbd6a4ff2c2b488a897aea5cae60f1324724d491f2e42e41fe335ed6a55f0e70c93fc1d65c996b4adac781bd65db3075b923fd8f18f585690745c9675af0364b765c39cbbac219743c55c6bd2f7b4735b93c436c65ce71a732e4986a5bd254ff5cd81))
(br 171
(pk 6 9 0x95594d33e40d922c5c45958134d1d1710dead2c0ada17143c25c549f273aa60cb9f2ac9aa0b48678af2b2bdada248548baad28785dcd91de1591dcd3334f1)
(pk 7 12 0x1d30733c5810adaeaaf8364baab64bc0e9972d489a31edc81e24597e16163cd30ff5cd8104ab1e09539d5f5a5ab05f8c09a61773c45f8ba9feb9ab62d215932d7557d9f3ac31ea98c0839d690a9b66c0ae6bb86981ce325bd63d530afb523c460d535d42e45cc97826cc90ab3e58f54d815b50f0b9064b561e23fd972bc0d32fcd90649e22ea7fa5ead8364ad97618b254eb12f22c2b26c834a4ab16b29a616556d7557d7b)))
(br 156
(br 178
(br 206
(pk 6 9 0xb086c9634dc584ab96356c23c0f943cd31e424ceb2c6a983e858d372340cd4dc6997626e23c334bb3ac6fc6943991a739220d2b1e6983a9d61576948d1e559)
(pk 7 10 0x1de0f275ab66d87a8ab34c0f563d571f218154d0f0adb4237a2f6d28cb98f5d5591bd34a1a631e31eecab2bab1612a31e1b32c4eb54c08b4dceb1f2ad855cd29a61ce3d48b1f2acb02e697a15611e3ac26e1bd5dd5b3bc916641629b8cc87cac2cd807248b82de8a9855b361592bc4bd634ddcd604cd))
(pk 6 10 0x58c1636e56954c1ea1f25eaee1eaaf8e68dd0d5b1e2c643db36e55309bb6a18f34cf10d30751e59d0f10c2674156b78cb8cb95322c7cab6e697a0af1f415b2f491734dd56575))
(pk 7 9 0x11d1572c65d55317521e2ea04b9fecbb02b186f43e5996742f4364cd60432ea9866abeb187386d99a15e31e2f6518478bace9b28eaaeb283557115b0bb55cb7819ed9b02b1b3a2c234a34aceade31e19a23a4ab02ab856d811bd35462d9d58d651710f11d6e68758bb19e11619e3cb4ace83ac5bd9d2443acb90ad8c20bb39c7d364bd0bb19d0a50e62ddcd3acdd5d559)))
(br 143
(br 164
(pk 5 8 0x175565a53642dc6a842daf364af1770aca8ac0aae7981baa9a1e30223c364ff58ce7)
(br 162
(pk 7 9 0x2e60e6c0ab221615b42c54d6d3640a342d592bd6f008b53515364a50604458cd62d5934d573cc36c2e45d55917558cad96e02b48331cb919f3741575cd533656d1631a555c5f45b5572e469467467466aeeb18bb8bb8bb99ac5aaeac8be9710ad0b52a4565576042a455d593355334cf5)
(pk 6 10 0x2fa0692e5750e70a9022d812a4f933d535b50f0cd06caa65482da45864869495564d32e419734d59354f355c3541766a9ba17637414aa984b86992a12e2dc5d425581174a92e4d939d63)))
(br 71
(br 197
(br 162
(pk 7 11 0x33209336c66cd926c372c790f2c60c78d7b42b285dccd564f51770b6aa6d5833d9b0cf0f52edaf0cf5b45dc33c8eab2d2aca7caae698be835e5189707c9462bcbf3656f42c1b602b4c14dd9d564177335592bd6f0c795e1af63c2fa9ba5e7aac63420c0a6e6bcf95946bc5d428c21ade9bab21ab21ed28a69bd6bd7755cef)
(pk 7 12 0x66419a608c7b3a77aae2fa060acaab8ab818219a57b4ab2ade34eb1b3a05697131c3d4bb47434eb1afaba9deac842d6f2ea2c62c6b78704ad5d59d15f5f46acc78cc8d5afaafaa6066863d9d39a7a9a631e31e36d9d0e69821d763c37ac7b82ce99a77acaaba720c79a62d2af9d635e73c342342dead2b6849878a165b52f16517d4bd5f58c1deb29751ab5b419a4d878834ab4aca7c9a60c79a6bb869828cd333d9b3bd9d55d4d))
(br 206
(br 182
(pk 6 8 0xc7ad20f15a5630d32a60d30d3246669e2c7aae058aeebe8c785b9817445bcc0b366c8c7875d995dc3342dd6f1536059b15b2debe9f2a28879630bd1ab3c5570f101dcad324eb5bd49)
(br 133
(pk 5 7 0xa28a2b1e29a63c63c8b14d17756d7d15b3bd6306cab60578d963d615143642b4f15256f)
(br 119
(pk 7 11 0x5bccd0335775955705656f63c594595990af16526ccd5dd4529a0cdaeedb8c7ac617763c2eea6b3619b63c6955c63c63d5724d5b0b1aca2caab8b18b1a5e2ee2ee5bcf91770692b4332bb97d335395954517717555c69cbb8334bb01dcad2ec182c79467aade16f63d5733c3240d4c10a30468895bcaf335c156537)
(pk 6 8 0xc92b55b08d07a982668b28c09b218173d595140af324334d93ad495bc63c5d43c57755c2ae67d7719f63d5b059577514a485359b0a2aae28acfaee28a1455dd5763d5b694d3))))
(br 224
(br 182
(pk 6 8 0x605b116f2ac5d43427a8eb5bd2f03056f2ae2ee302b7b62b28d898f0b2b62beaa6a2856d8f0adb3e7585d55f43c3c4a28b2863cf956d8155d4d)
(br 164
(pk 6 9 0x2fcad56c1d6568ba8baaca4bcf51652b2d2ade0b7b5ab28b7afa22c5944bd7d6655f07895a85855d8f18f2b657d7d18f19f56c63d576042b6568afa1e2b6cf833545181535575dcd3)
(pk 7 11 0xabaca066852b9a7a982ac8b2863d7d0d90c12fa7a85f5773bd655bc335575140a69d65b8a2a162fa5d49c849878aaea69a629a1815355726c5340a6b02c7866d4d5dd571dc181324eb18f55c933bc7d06997a0cd3ad650c79a60beb02699262ee605575341a631e2ee77aae3b8ba97d24d452b55b)))
(pk 6 8 0x16f2aeaf85d51d1635f41815951d55cef16f1b55dc55c605cd3bc55c16363cef2bd1d51443c30285ac6a6860d6f0a6aee1b23c56f42c19aa68b7afa4bc5dcc18cf96f5f49557d49))))
(br 62
(br 197
(br 162
(pk 7 10 0xb2a1e181594675593bc58c4dc30269aae7792600f96053963d6534c0bb2b434ccd5646749c858b021125daca779ea14e216ba885ac626e26e638bd885ac62c6b792e979b215734c55c5bd0b1bc2b2334ef02b5595bd0b18409355cd318f0d95bd0b28c1e4364a915724c22c6c94a13933a4a86a8cd3bd59234af)
(pk 7 10 0x302d982ecef6755717d0d516f2c6ce8b88648ad675753bd590334ef18f60565031eb29ea538d68b1afaafaa634a1a61de66b021a63757504dcef334bab3a15f3742beb19a6beab29c8b48d30254e75a439d7b0254e75a4342b282e49539d7b34d5f0af39e1a15a56d0d7a16978b28685691ab5f49517d06c98e85a5eafac60956ac1ce698789761aa1aacf94e5786680a734cb96042e4bb59416975495684ef55d4d))
(br 206
(br 155
(pk 7 12 0x145594604595451450489aaacb82b785780bb51565364ff05b9ba1453fc2a4b73652f0ff1831811452bd6f2dc2faa48ada5e548ee2e20d0a8a6c812a6ca8a758ab9ceb291a306594ab867cff21eba8176a2aca0e7595572bdd70a2ab628a0d52bc8d03fcbb36473936b2b82bd81ce58d6555c3549789c82ee3b8af3341fecca725dacaa28ba86482bcbb335c1564ef)
(br 164
(pk 7 12 0xb75ec85b5e0f15a58f18f2f60649e2a69520bb334d355c58c1632ed7b5dcff1ab0c75946ac37ec7adaa9854c0c95b54d2a4f155d0f1830be84b96e75ab69780b28f2e8b56be98118f0dd0dd2bd7d4741b279ab20ff1520eb5f4c186caee5b8f21773025bb320bb3fc5a4a911d2ca5b95ebd8564a71b63745d43246d95a2a6659522ca2d418e6e8d93368e96eb6831d750d92bc32425c5f4af32cf142d6f)
(br 162
(br 185
(pk 7 10 0x1650d2afadc85bcb75841ded58d595b5dd990dc90b1b92b2b7b1e1535bccc842d6f5657d70c3646e45bcf932dad0a6b721770334ef2d58f595390dcaeecc8e08ff063c9105787767c89334ef564bb1a70d354c4e454db517756db30a9a722b65bcf95f455c5d56f56581)
(pk 6 8 0x594ac85955734c2b2336c7ade858978cdade0979b2b79febd858d7d14d18174454d9b364594cd8b18b1adebe9f2b682b2beb862de09b3656d1775ecff067d8f34ce18bb869ab2c08698f531e5bd7d3bd5b))
(pk 7 10 0x2eea98c783350b5bc19a77b3eac8b29530d30b79b285ab2b082dd2f0bbb4215aac85656f06caee9796eba8b18698f22f63ac1fe669de5dacaad869869ab60b4af6d58d5ae656d630b6ad23665b43bc3c56d2eca9ac6c785b456ceb604356578d3ab6bd85f456d7b6ad634bc6fc3c57b1c356c54c2d28785782ed8f3bccd3c56d55d4d))))
(br 164
(pk 7 10 0x181306b7863c5155721e5d9a616560c2dc3064b9fe16e2ca2cac1a6e55caf2ec584306b096e2ca17d374b7664564306b2b6223a595612bd6f5ec2c6a68d5afa11d59458c565a553453434ad5ac2be92a4bd5f15f02b2c0a8a6cade17d32c5646ad7d0af34cad3c50b)
(pk 7 10 0x15958d8f59455dab17d2ea2b2c0ade2a6176b28b79570beadebaab2e0831eb89816c4594605b910b10b5bd595d5b50a2a1e19f57d7b18155c2be8586fd81057ac6c797660dcd042cd5b3ebe82bd6363cc1b6aa68474b2af611d5942deacaeaaf86c8b78b7af61592bd0b32c3551d17707cb6a332356c7b9ab8857ab26ea8a21e19f19f34d5f5ec42c3fc4bd0b6ad6353561))))
(br 166
(pk 6 9 0x4e4b48ea75abe1a1674afaae1690ef34219a5b58f5955702ed7b57c5a4b6aaed59161ab55d750c7b3a3aa1cebeb9a0c72f69798f097b42afb5631e1b2d780932e52f6855f59563)
(br 162
(pk 7 9 0xb6b022ca66d9d077ab205399ac0acae683bc9bac616534c176b29deab926026d5734ca9a1e18f5bd2f06682559d5bd5917d0cd224234b90931764daca779ea1615c40a76b48d59426e638216b199a4ba5e16f6fc254f916f10b2deb195768458c55d8124c234db2fcd9)
(pk 6 9 0x332302668b78b78cd664c0a3aab8be85d51d2fa060acaab9757341825583d4cd28d9d3bd5903056558c33411266b3a7a8d5829d0f63c5f55f54c0779760bb26cf53356555d39)))))))))
(br 162
(br 190
(br 124
(pk 7 11 0x59d6d55c18b19b50d9d55d1d00dd2ec935356702ec549ceb38c789c9cea9a1e2da16a1764ab721761764a9ba05da86355a963c216b38cf873bbaceaeeb180e6a185c8fa7385b45891e66819cb10b13742a4479b65d82ee69885a9acea72abb561de34c58859ce71aa5a8bb8d6ae659ccd16d18f03ebbabbb3ab1804a9aad9879b8269ace2ee0face834cf359d6d55d6502a44497e668674ef16742cd50ce9672dcdd0b90cd2a41e4c136d6f)
(br 156
(pk 7 10 0x734348738779a65883e96a2b42a4fe8ad1672a60bb5cdfd6a416262c7118b0a91152c5731f5cd03ac7d2c41a43cc759624483c42e6b29de5883cc770ef0779a63b962448722c61532ced5b0254b3a6682aec586ad9d59ca99a650cdd)
(br 92
(pk 7 11 0x14d5cc5cdc114d5b40568d22ae3eae6e68a9867c7d5356d34c62c5346858b5b5630ad05347d6adfd14d16f63c0faab81a6a685a9aa3ebbac5b9adc89796d34259c2ceb6aca2ce15ab6b6e03e9a65b553455990978b7aa659dab0f33548e847cd3535a9)
(pk 7 11 0xb886686ad6d342608720d312f374bb06eaa68a8374092b29dece82ec6d70434c58c34d671730c61733bd650a5e30ef34255c3bcd31dd6d334b11b731e23a0d7b5634ed0a86b18ab94354d8b0b3aea25e32d636740cf5bc39c2ccc70e71e26783accea5e534776ad6710f0f318e35e87b562dab7aa61ce0cf2ed6f0b7b3a07d3c47a97631e47ce76ad636a4a9))))
(br 199
(br 184
(pk 7 11 0x5342ca8e82cab3a1e58d4d05cd43535c93e4cc865839cbb2de316286b79f28e858cdab9234a7ca9ab0850d5714d0a6b92b98d58f16bd631630cbac6b98b18e762c58c58d8b23c5351f2e459462d6f03745ab2ea1aae7cb9a08fb3e286b7ac237a33e35ed5a9ab382865db6a0b9734054a1ed3bdaa6b2e0fab2e0cb6adcd725af58da9)
(br 178
(pk 7 10 0x1a65ccbb2c41a6454b12b468426e779620d31de58ae6668455bd23a5c81a4ad1370f1b3ad08758758b99dece96266a72162176674d50b78d21a55bda10d30b1b5e5bcb99de5899aa485d8604d32e45bc254ef1812e669a3a1121f42e658c5ccd3224db334f9)
(pk 6 8 0x1d16d56314334ab785ca9a19a1b35259d19d4e577066862d9b4e55716f16f584b38b096734dcf0859535bc375676ad81033adcac6162524dd4bc0b560478b563561bab7a86a98374f953575)))
(br 192
(pk 7 11 0xcd1575347580cd3bd0f2c4f91770f133ca9045aa60cd3fc31c3c9b92dd6716716754d0f06ea160cd3acb68b29de7f85c8a936c5c466d652dd6f6ac5345357137229a29adc9720b7b36a9a921622d40ea588b543cf95d42ee8786e8dc8d7b56b28b9aa6b38bb98b03750f66c54c32ea9b36e286e8f16cc9309c9522a65945954d2e4db55cd3)
(br 197
(pk 7 9 0x29a2ce0dcb9e6bd2f0e49ced3ac6b88d98ab9735b41bab68b98d99f2baa9a19b67c3c4cbac6b89260f90f95b5531753420cfb56ab9f2a686082a4c10bb2e5a71ea15366d1f161065ca910f23e69b56a98725a758d735c4db)
(br 187
(pk 7 11 0x2a67c9490739f20d2ace7cadab889b96d0b99de7f83354936c1ea9c837277b3a356b6a921481637cd9d525af034c7d02c47d0d31c4f5334b70bb182334db3e56506f5656bc1ba5b8b7b367caea22a04e45cc775af224cd58cef3fc16d5cd5304698221e37e3b95a02ecf5234ee91266aca6d8b28525af6ac9b80af335375950f03d5652245d823eb9acadb8675654e5632dd99)
(pk 5 7 0xa95cc2c6b7ae21671a758cb796e29a2dea49fed786e9650dd534f9))))))
(br 166
(br 177
(br 186
(pk 7 9 0x1f21a4b918e1a139cd91730ff0d533c0d27c972cb8b98d3873b56c5a5e5d8c59971d92da6a460c1f25cb2e34b66316196365af37214362c5b5836a52f6dc31425e62825e6289a3aa626e465c0b696211654b563e8d2a49e22da1973c46e4b96bc6e8b6831cdd1a447d712b4352b686b4935cc372b998b4bc6f57131581)
(br 102
(br 71
(pk 6 8 0xd22c5490a336416d32477069992578c096d524314649b278848cb1091a92518648b68c0a92af8ee0919625c5ed2bcef)
(pk 7 10 0x136648ff032cff1f20ff2a4d9725710324f121c3746492e1e21f24595a09731c23e458973fca90f909b3243e44e5230ad0fa649621b60833bcc708f91625cff2a4216041927885f9fe0b132c0fa7895e1fe2bc8d1af167292c18d796723ec78eef680af234f13fccf1830c198f43c3999209765c234eb3fd5318c1363e8368692b40d27f84e57d3c419c7f86c9493c56d2243c43482bcff0b6a9278912136374d9234bb))
(br 54
(pk 7 11 0x16d12f5f45f5390beaa60d59663bcc9064b52629fec08c08dcae2162be9e22fa2da2fac781527f8d55c597724091b566c8b3b1e0a93fcb6b2eb882a5b95f4f11610f962c6bc788dc8af9e2a98f965d818143721b6354f93142da272524524891f4f12c42a42ecef059cc534cf109309709317d32cf12a42a431493254eb325ed)
(br 222
(br 30
(pk 7 10 0x1de1733bc773247d0daae25f4950daae631ebe8be85699eb68b98daafa54bb60b95ccbea720ef65c254bb0cb824d973bc7d34c2e4049b2e699727785dd733727599216d2e40ff2a59d254d96043066059d087b025b5e504d9d95c47757d6d4f1)
(pk 6 10 0xa903e9526c8d507d0d5234354cf3bc3fc2c44e48d314e717d19d2da35e5247d3c45ccbea721733140f16bc9b0f13145b4b90364955dc10f54cf126cc90499723c42a412a5c9a63c4e72c47d60455))
(pk 7 10 0x181324372c58b0b025c8302146255732e4eb36431c6a8585813647103063e8b892a5c9b2468918d90eb181364ff02557372425498b025f4b92a45f414332ed7ae2172beb922e60d4b2eb98fa172be9520b95f53906caa62c42c2d7877b9a5c8648699ce0fa1a47c9b24a8af8c71532c4dd60455)))))
(br 186
(br 117
(pk 7 10 0x935ccad01a4ff2a42a4c91bad48a9a921e23fc0ae659920cdb5625ec1b525c8595731b959cb895a3b8538b98973246e4524b11712b4f109886932c3e972bd8548588bb25c37278825c7907912e3e97249833eaf9923021965c8c0962d49b94bc50c695675c4c5)
(pk 7 10 0x6acc924634ed98d0956b6859cff0dcace7884c55f07ca62b39a62da2dc364778628a48fa789920a92bc59cd91de172314e73fcbb5ec3c41e41d4f92e43c4ad0f10750659923e9720d23e4ad5b50f15f0d5078b1ea4a621495b40ad1a67c9720bb3e4d50ad18f32ea49e298b665c557))
(br 171
(br 105
(pk 7 10 0xbe9123b9b630262ca49920af96554d811535c51d17b15f0cd6845ccce836d9b2e61921e67cabecbaa606948c15a1d52e47d325a13c5814c419d6fdbd18b6941b362cb91ab0d9abecbaa67c865d5317b24678a920ceafab986757d22465d230668633c57b7256d)
(pk 6 8 0x1712ec2ed31087a92b68b28604c55c41dec0a621532fa7c83e4933656d17126231633abeadad59160b699a778324ef31c5f44757135432432531048d9f324336988bd8bdb6648d9d5256d3c4af))
(br 189
(br 105
(pk 6 8 0x78b56c59775843c4354be8988f16057306c86c972c0b1612a0d96ad8b07c8c9254c55855f02cad2ac21cebeaee0d5595310f95b567)
(pk 7 11 0x1923c41aa067364ff67cbb7b42da2ce78976302302738d516d3c50f6f42dc3c50f0d950c5945b4d959c27c5b827cd91ce7f87f83fdcf1aceb0d91aa16d6f45b5153c50f6ac8b00cd364c53fdab1a15b45958f0f106f0cd3ccff65c524788be833abbb5e156cd99a0cd3c5ab58543131075a627f8d285d81fe46976bb99ab080dd2eccd6746e5bd0335616e46d4988cd4e5ab5f43e56d59caf))
(pk 7 12 0xc596702e56d39c2cac7865c8b065ded6a463c8b0ce628b98628b091ec79a6d585ddab08b25eb6823e6ad735dc5858f34d0f54c0694548b0789520c96fc2c5a93144c462835836926588548d2459d62fa594162e08364730c54e58b45466869c24d7316523eb0b9e0629d68a8cd6ad0f0c518b16174c8f0b908f3243665cb421cb254254c51d323dab1cc23d2367cd357d81)))))
(br 164
(br 178
(br 189
(pk 6 12 0x15a1126696e089334ef1ce25e19ade84aac61992acb1a3a2c6025cc93ac793fc36477a6e1921623fc649de5d826ed09b273b3a3e8b18589ea0793fc334b19aacb85887f97a26e6c9ce598079324eb3fc0ef2bccd35531)
(pk 7 9 0x1c8ce962668bbaea15f19d2ed830ceb0633ad583a2c1b3abaa621b2192cd8e0b56b68cb83359b216332744336d5bc6cbb3a3321832bd9b5b5775bc5ccb68c78c79dece80b13bccd6746919d19d65c5bcb9b1e33ac18860c7ae6d982dec1a6ece8ee08eb324a8b782ee669deee85bc3bccd5dc11a66b062de1a57565d9d6bd63))
(pk 7 13 0x1a62f616a19a31e6e96219a386b7992c1a3a02f619a77a6eb1869aa6cea3ac082c6f3b2e2ae65c65cb7b5632e69b363423c4b0891865d2381469047cb10ef2d4793923660cd7059f0d37141ba8fba234b560cd68434ac6af8cc99b19d55cbdaee17b0d09d16756f6ac0d2e4ac6c1ada0f167435a78b2e19d3c41ef3c442c69675636ac0c1ba2d497a306b6a5e18116311f382c08d2d58b7a863322ae16a7156f66d6d54d75))
(br 161
(br 176
(br 182
(pk 7 11 0x39c60c22ab9b163e8bd8bdb362de2de608e8aeac1b520f33062e61a58b2240ee6997219a0eb1dc669123060ef2259d5cc8fb5264834ac59123062e608f224c962dd10bdb16b88e88e8ade192bdb526c88797b2c617112317d23ccd6ad5706b4c157c57d835bcf915f0b7abef4857dab15f5bdad15f15748c5eded5c599)
(pk 6 9 0x2a631eba8ba81ced7b56bdafa2a62fa5c89c8bd9575f4cd5dc172c786bd6f5c431eb985db5e35223e6683e97297afab1815f2fa5daaed585eade0d33bc17d2ed5724c1e47595e6483e9150750e71f5752e51d))
(pk 7 10 0xab8d21ad5cc2a6182afb16ab9922de58c0b957ca9b16ab9f2157156d082ecad3e5990c918f5f4bb85bcdb55c6acd48759775bc0ad1a4f91a11f2cc972352342cc9e2afaea0bb99a12a5e85a83497a2b42f42ee668d2d481a5c96d4f10ad075ac612ad497a5cabe16f5dc5bd3154d39))
(br 169
(pk 7 11 0x2be04bb2eb180973fd6365d8101b662b02b1abeb28cb8314eb32458c604d33e462c3ac3acc103cd9755c8f9a66499916315f065d8b1c55734cf95b5310eb1a61635bc19d65d6360c1d6af8d31ab59c34c2f466c57c6f63cc565d815942ceb18c58d5ace8783adab1634c4352b3b3210f2aed585e8375e76ad6362d5f5f539)
(pk 7 10 0xbd95f5bd1d07c99a366366c78d7b360e0b02478665711816ccc565c5d45f5b30c90f93641b2d99cebdb3a8e818a9183358157d9758d65066434dab67418f34c19a78a16ce82c5b557d635f419ac08b7a625842de98ace2f62de9889188f5dd9d59539))))))))))
(br 90
(br 181
(br 162
(br 102
(br 119
(br 105
(pk 6 8 0x1522e43553f0af09b32c1362bd7f2c43d4578b109b043ab62e2362bca8e3e996469e61ea67c17223c771d41c41c4892c4cf)
(pk 7 10 0x2e411267b3a5d82dd3116f43ccb18f01dc811ea5b976a185bc5bd3f2dc2047f8204b11fe4580ee40912b199e0579f22259917d0b78b2bdad791ab19962ae19e15e50cbcb5eb1a164186cd4730e33c2aec98588588cf55c8b08f0b922d8731c2dc2e4c705898e7aa7e2ee6fc32d6f08b08311e1f4813e42341f48105b23c8907507d234b92bcf3))
(br 120
(pk 6 9 0x39a5791a5f42bd430bd8e22245c87a8b3216b199e0af33c224a50cf2f21792345e50b6e419e2941f48d7345856d5c48b16d046af26a8a5204d9)
(br 121
(pk 7 10 0x13f0f907d2e4af0af26c0cf5f433cb92bd4313f15e27e286184af2e50b0cf07f09b2dd3f058587187040912bbaf62d84781c48d5c4598234613e408a468469aa08908a468e240906579b20bfab640823c890a391a5c8468ad07d11e354569724095e0479523882a4b70af0cf23c33d53204ad3d42a44d82dca922416211240a8e57811a589f217f204204f95e47f32cd3)
(pk 6 10 0x578d50bf2c611a57a1615e5b8b185995e6782bccb0bb33c5941c45cb8217215ecdb461720b96e41759b2346e41c423c4495acd902bb84082891216443c2a47c91e19e0ae224ad205772dc0812a4710812b4ab34cf5))))
(br 142
(br 108
(pk 7 11 0xe681a6abbca3da6b4e69e6b88d4aea3e80fa0faeb9ce352ba83e81a646aee166429ce0ba19623435085774f304296e1a62c6429ce1af1cc54c7d0930af2cc10a4694e1a9e6f4af2408e08498225a53825baca1ee0857a434c7d2a417e2bc350d3054af66582fc7315e1abd246af203eb822e8429e909b16f1cd5b2dd813e59d)
(br 106
(pk 7 11 0x1cd5c415e6f49b0ad162f4b3a0be8fa01e6538dabe8fa1c81a8ad0f705e5a524c5e4a75fc397a481032c356745e45bd7d1f40931a61ab3a2f65e42ed7d1f4f70454356740eebe8fa77962a484281a95f4b08faf89a61961155f47d3bc352215a55c4b9)
(pk 6 10 0xc10bc85ed792059d2ec11e2a4584ab09307d1265882bd57181196ad8d98e0b02695651cc0fa19d56c93174a93cc5c45f59d07d1572fe0ba54b3abc85d5772c2a386949f8e627e2e4bb594e73e4d3)))
(br 86
(br 184
(pk 6 9 0x6584bcb93d42e416d59c59d932e45e45e4f32a433d533d4d3026ccb0d2a2a57b7a1e669455c50cf716f3bdb92e4d5)
(br 64
(pk 7 10 0x3dc18e2dd0f17910f16eb2b4a01f4ef11ebc91a2fe10f5e48d2dca934c3fc5b419d6c56d5948902ed6534cb93940e6be87784595ebc82bd792345f4988326d1bd200f4d33cc5cc659dede816733cbb3dc32c104af3cc8d6e5792e4d5)
(pk 7 11 0x16f7857d0cf0399e66a8e55941ea67b020234cf3d4d30579e619b7057d355791651e61ca6799922416e658185bd3540f523dbd6941ee6a8bd9a576c34c679820bb3541767a8ee07332ce56f48d03d4d32ac3d43d5db0e56f4cf0ff0779fe6583a95e6a8523325d43c40fa698f33543543d47723579033dc1605ad07a8bb34c6f44c5c13557d2e411a5b8cf2a5b9)))
(br 182
(br 46
(pk 7 11 0x738bc9ea3c83fc0dfaca79b0e4594e10a294b33641792fa679520ef1a6c98214cf5246a4429727a83d59d0d303c5bf6a587714d92041a6c08adb520529b21a65cb0221e17269952cd81e49b08133c24c40856c7926cd3182be8b081a632d7366426c48b82ceaca7c8166799b20c3b8ad4b2e18f6a455dc55e571)
(br 54
(pk 7 10 0x2923e4049936bcbce1635e59743c214bb0891611827c9ca1e2332073926abaf2b887a9f21ea1968787a9ee0812ccaf66c162728c15f4cf08909b09b2ec26c224731c4b11820a95d4305713d456c302ad8c0af2e282bd655843d4c13e4d3)
(br 62
(pk 6 10 0x2041fe2e5a92922e2bc8f919d1722ca7c9ca658b088785c9764081936b58b05ddbf43c64d3f1cd653e4d300e64596e4d975062d9959430226d653e462d71584d9)
(pk 7 10 0xf16a4a4815e136ab9b2d2af20f51152c5496c459ccc8b1af2093332d28cb845b8a2a4362bc9727899e2f21ea1ce22c9b1445e43b89f9792041793dda55c5c5364850d90d90d93e55b1491b2b2ac21ca1f26c82c59959413f665655cc3e434c3e5572ca7384d9710ee15e7c9b2d2814a659ce0b339c2f267b4a5c826c2e4d2ae2459b24284d87796234a2e6448df87736571454c1))))
(br 190
(br 62
(br 106
(pk 7 14 0x3cc6756f06f454af0dcb7a25e1fe738e52ec1ee778ab8f71bd1526c0e55bc2c423c513c411eb78f2578dc82ec511e40196d9b8203cdb332dc10e4f71b4f107ba5e5d9624da922de0af34c9b03cc8f5bc813e439c2bc39cbb42c1264784784095e0de1792049339da502e61dc9339d0f2ec1968785cc9320415e409e68a9a61962ca558594d31ed1311430af5e44d8542ac49824c39775cd6e5153bcb9)
(pk 6 9 0x67415ebaa921b942cb9045952152262408cb9f2ce85d85db2e2a4292cb9e2ba8ce82dc528e22e42e4815d4e532c2a43720878e6499f23c8a9674674d485cb7215364c205490ef2a4f55d4d3))
(pk 6 10 0xe71cc0bb0e4b105fc9b2ec793541152bc2ec9b35401c4591992861c936589aaa486a86a834c73304553e5cd0588e21f2608304af33c95))
(br 178
(pk 7 10 0x72982193394d2855da509b055b667a9766981167fb4e0cf6e42ccff0e50bb3726a8d326ddb5ed790678ba05d9ce4d8ecb720bb1e64d83949b6e47907b95e409aaa487983e9361762bc1f49b66426c7a826d7b04db5e37eabb4a0ff29c1fe3e936c9916bc80bd96e3eb462140de6a83d5a310a1aaf2f49021761a67a8d509530417b1dc350429bd26c5917b03d17b1742bc7a86af4902bc9616e4d9)
(br 188
(br 220
(pk 7 10 0x1e2cb97b0733040f92ed7b2a6b1826c5d1827281ee3c9ea0bb10f29c79152438858ec9e25799e10b17b1f298b261ea1731e5312ec549a616e1a50b35bcaf08585234a5bc41204f90b995e1764d8c98f09d96942cd976c4793541527a832c770c25783084781ee97c126a83fcf16f45926c14e3e83e8d33d437a1a95e4086983cd6f2bc05f9966a8851649b3e4d9)
(pk 7 11 0x2ae738d369434d9b0f569c79026da534c34a53835936459b215e1ee34cf50f71a61667f85ecd50f22de1af3ccf1364af7a48103327a99e4284d82147732cc12c466464cd310b05d8b2144214c10c12c5db26c0cb6950b2bcf9))
(pk 6 8 0x18b0c5827e579f2dcb4a698364f901b2dc9f2d29a60d31964d9dead8dc82ccf90f96e46e43cc7c966bd87987299e365432bd6f))))))))
(br 164
(br 142
(br 100
(pk 6 8 0x5990a3e819632e49ad2408478538fa699aa10a2bc10a9f97616d23c31c1995947d2acad34c16f14e3e834ccd2decead21563357d354ef)
(br 88
(pk 6 9 0x579122159d0cb081165584bd1de6982ec2ec2cbca3e829c5e45bd7d1f439069a2a32c591150cb1261769196e13f1f4d33dc0f215e488be8578b794eb48fa1c84d8b492622a33477164ef674d5)
(br 64
(br 244
(pk 6 9 0x568e70a985ed9d5843934c0d43ccad05a5a51f416f29d790f754c24434a20ca71f569674393542141f4d507d0b1a6e7384ddb33cd9d15319d6c5651635b4d9)
(pk 7 11 0x2c20399260b4b329794e07394e398b2be9aa2c23541a66a80de698e61aa57af635ab19662ca0d56a4355995f5310ad19a1cd6644bc1f41a639893165b3694d55e4cb016e458af674cd1653641e65f4b08e20a93d4ad34c0ad3d4d30ceaca6c8fa02ed6315e5bb3a19a15a549a62c2738d932e01))
(pk 0 0 0x0))))
(br 152
(pk 7 10 0x6a8409e25e8788788b10589eae697aba80b155ce554c1795d59b0af324f15b43bc324f16e4394334ef17906999a3259d35439458c65d8734d5303557b02adc764c42c235b958cef6756f5940dcb7a568d4aea4084082163e95e0baa163e98e648205990712bc3257533cf10c3b3a19233d7504099a0cf2c4d317517b0ab50caf1a6649aa7786a8bb8d4a1eba865cd361c19634c710bb354b139d7d)
(br 122
(pk 7 11 0x32c152a98cf6e431c69b5a408638cbb7a0cb39cb10b16b42a66981e2659ce081152a99a61cb725e831d750cf2b434c9b856b322ea0d3204ad6b5775941817b5530d884bc37a87956bab5a0d355c18e64d9b5d5c55e4810e29e2594335430e28cd215792c56d0cb869a865e81e4d30459121ee678d285b9522ee34acc912699025682ec878fa16e0f250cef33c1651c17c5771f46e46e4ad0a919767c7d204d35d57d)
(br 119
(pk 7 11 0xb10d36e4064b323e95a30e30e69b5a1e617b3ccaf0d39aa69b3ab2879855cbd9e657815a408b09924780ae1f4f332407101cbca3ead24d9626a9a6be82a5b919e06a8fa2b5990bb19ebc85a4d508116246b3ab2ac60a52142c415a408b1675990cb15a789611631792042c430ece902cc858889585650448cf0b29a66495a11250d615f56d)
(pk 6 10 0x1021521a64db72035459b3abd95e2c269aca0b126c102ce85846a97a4d811e54902569a6be8136b2ac20ad20415a40854c816759734d6d05a46795ea18b081c42cd6333dad5b4f1)))))
(br 152
(br 169
(pk 6 10 0x63c72ada65803259d3550b5f458d6d3c42e4e531c6042f415abc9265b42b46c56d605650b2b0e19d302b299e7a8ab85957d16561d7f39cd3)
(br 163
(pk 7 12 0xd53bc1260c9354d33bc1aa409ce8ead21e20669062ad433bc0d53c450cef5a57b01cee2abecf97b0af0cb64c26c6e4af833a6a8facbb3e738b89eab49a6be823e7896f2ae578778e511d39d3f05cb1633a286cfafa0ef0e7354b11992fabbb263262fa5dcab07cafa5cb0269aea1732bc39c77a7e3726747a86e59321c6040d9b7abc9816bd5762c19d5a4ef0ef5ed7d34d65)
(pk 6 9 0x16516f1835b55f07aade1aa5bd1d1731736656d033cba97634cf52e6be8b48b8aea07a9debe8c7aeab78cf8d8b3233edc8b48588665775a57d6757958d43)))
(br 178
(br 163
(pk 7 10 0x1de2c21a55bcbdb3a798ce8b085fb3a5e8ab823cf32bcef34c5f43dc34d575e40d364d7562c3e41f256b621b31f2c587cb821537345caf2bab027a877866d6719a0d52fcf35ec314334ef4fcff17919367415355ccb1530c52ccf73643fc9b8c5aae1b21b32ccb9b329f9ce17e26c11ecd9f231664c1c15d4f9604f50be82eb3258481040972584f939c0933e41dc62c933248f17d169324ab01f4c92b4ba9612e4ef34d1d)
(pk 7 10 0x2cc73819a679e61b23e5810bd819a6791277976b18458799b218a73a3aab869831db34742ce304b90f31bf3666ecb961d6d1b32c69b819d63d7319306c9e67fb0ecc87786caea1ca365ed0d906ca3ae0a6e0ad334b6b32c0ab61b20b93bccd0c3b3207c9b27980f36fd99674ef3356d5853f))
(pk 7 12 0x6985dc32cb1224ef034ce750c09b3cd7b17b0c095e64d4734c23ea1b0e0f923ea1ac6668a39febe83952f0bb39c3cc0bb95e67a3e23ec3b7e31e25e43d8760ccd0f31b22e68f82ecd905e8d96748f99aada7eb68049ad264832d93177324f700ab26d693bd9304d95622a6a9eed9b3aa382bcc39a618f034cc97b59d2bcef0699632ece750d1d)))))
(br 188
(br 184
(br 162
(br 182
(br 216
(pk 6 8 0x2a4428ab873d576940ff64d6552c2e4f133c2a47a87107907511a5c9826981ea2e5b30b91ea6590a0cb1a67c88d304e7)
(pk 7 11 0x548549ea3ea2a47d45499a77855de90d96f4d48f49bd5f463cbea2a2ee1febf8bf8bfb526f593073a3e97a9635617d78d4b0e72faabb4a1576945954b0ab08f01bd4b24cb92346a455da52960d2b9ad991a659ce3522cad284da2a1cd5f54b34e0130447cc387a5871cd3be65c1cef4b0ed2aae30e34ac981ced2b261ce8fa969787a859c39dbd64d4b54dc5))
(br 142
(pk 6 8 0x38ac2da8b0873836aae0ab936d5afa0b19b2fab9a6a8fa040b4a2ae549de07d55c3bc0f355da52bc79354ad)
(br 190
(pk 7 10 0xf20f4b4a6082963c871735b10e70d4bca858608a58e29aa3ca871489a1430e21aaf289a0286e6a96de8d88d9857873b665caaed29aa3e83cc30436677b7aaba160cb3bc2967787a5bd694d51e43bc7895256b7206995256834cad1f4f5)
(pk 7 10 0xfa1e634c0ba678f318b067976d99de408479970ab9decc85587a88f20435469c8f234d351cb90294cb3bc114f52a40e2f48cc826a16e287c9a90cca8e27c4d354294294f3352b09b21aa2966985943541d4409a6c9a8ed2823493165204bb0a983e85b882469ea5482e8659de19e0d411a1abd22ae7788a9ee09b454764f3594d51e5bd))))
(br 178
(pk 7 12 0x5ec91879b6622ab188a8c986a81aa408ff64ce76f53154c37ac99310d299a0d9b26a9a62aba8e2461b166439d875b42ec674d2834a798698ef5cd996b54733430419e11e6986991a5c95a7a8304e706b5a53bc0354816b5d937a7799a079304305b15b4b90e68c533436664d9919959c305b15b4d93fd4b)
(pk 7 11 0x2a6d4abe0658e757d4b61c1dea58c3a86b1afa0738d51e59d1c90d30ef39c6a8334ef3e59d50d1d0d5073aa61aa58c355534759d0e71a65bc1ea778de873b0ec986785e9aab7ac62bea38548699aa3262be64d6339d530f90699823543547d0658d32a4bd39c6cc48c738f557cef52d7d157046982332ab866b3aa583c86997a214ce8735991a58246f46654b14b694b9304e75b531)))
(br 220
(br 162
(br 142
(br 124
(pk 6 9 0x2bc5483e83e952c080d4b919d0851721a99a0ea1f432c51c9315658867467557174a934cef067b3a2ee07d1755734c2346d45d19611a2c23e9a65c9ce19619623c5905b8d31f4a90738b71eece90a0351842a59d5d4d9)
(pk 7 10 0x658659520cf2e433a1a9627781f43687239a0fa7046f08a8fabe812669824d7d3bc7d0e4b90498af1157347d0b71670af0deab83e872beb4a06d1f42bcad1c47935416e16e15252aeada854c468b219e16326ce71dc046aee3989b39ca9674d9))
(br 190
(br 86
(pk 6 9 0xd50779aa3a87045d16e16e7283bd4b03949b21cbb026e093943cda56f4d51e4548de8bb9a61a63bd650d50d31aa658f21533d432ccd2a481)
(pk 7 13 0xd28f230408a936a98f20af1dea5858bba60839cd51b328614752cef1e4717342043882059d05c8ea0ef65c71134d533439c2dc791dd1972c634c34ccd2a59d0cbb56286c38d58779721ce3883bcb9775630c997230ee087c8791a56ac5c8c98f91931a73267390b1e46d7f458c6dcdeb160feb56739dd64c6dd08b2ee681e5a51caceaca10f39c1f21ca5c92e0e565cc742c3340931ced9972878c98790408720e50e4932e51f34d533547d))
(br 102
(pk 7 10 0x28e2c22ae1a6b0a8e0f95843e4d55947d0a38b3b8a429ea0d92dc4bc698c3aaee286c83bc811627cac2da8b98b0863d811b355c3027cac269a8e0fa15a7a85843e4d3604f317316312f0e4b71611027c827cbb0469a6a397277aca0f142c147604f334d537340e43c436628d653bc810b194723408f3d4d307991e33cef204f90b72c62c61aa578c215335415ed296e0658fa7c91a409b215334c3cc4bc34d773bc3bc47cd31748f2a59d)
(br 206
(br 70
(br 169
(pk 5 7 0x4d9cec983d4cf15716747ce752c33c6c81ea67a9669b2e065aae4da1619e2de34cf50d326d43)
(br 178
(pk 6 9 0x81028ce564c1ee6ab4a0cb3043fce50f73557b1b30738f347da5043c8b6ccbb1670f49ea3054752cd31e437a1a83549b07654b176bd9fe2c82bc32cff5ec1761e839d7b1742bc23cf50d5e9204d9)
(pk 7 10 0x1f2578798f20f76cc7f8b3bae6c865caf0f515e5b99e15e3260af3560359d8f1570f22ae73832e439ca15e1de7f9822a434a5783dc8723cf933c64c2ceed97752c1bf6f5672a4d30af18213623c3d457ace136abb7a15e1eade9020812bc1a64796126cf936547)))
(pk 4 5 0xf55dc102b29a60f3594d5054c813d4a9))
(pk 7 11 0xee2eaa608b34d4723411a6582ac8d3d454c594b70af1163fcf33540d3594b709b3541a628e54ccb26c1768f9fe469ca3c82dcd32a451c08f52cd30979762ca778f33548d054c2ced8a8ea59a639432c32cb915e6a8594d3165355a51e42ee54cd32a481)))))
(br 178
(br 164
(pk 5 7 0x47423a23a38b6a5f458c33531354b10679a61a72dd630be9de1aa73a622ea11a2acad3d481)
(br 163
(pk 7 11 0x39481675310dbaeebe8db8da8c59ce8eaea05cbba47575077a3ab0b0223a5a41a65cb0209888eb164991e16147423a3c8b96cd8164cf70f50679a68e84744757562cb90e73022eac59febd8798799a60c58ceb6669aa69887787c9ce0cd3e41e4e71b247818b24cd30d89a6cb9de0d99de699ce5ca3aab83ccef0bd056972779a62ee17d3058b3d462c39cc5060b3a0cd22c334f32e4ef3fd4b)
(pk 7 12 0x60462d7d0cf08d0931ce4097217d1c4790d53e5b334c17a23ebe9a6858be819e5d9de17a0a34bc6741c4af5dcef5f4cd0a9b3a19d47cd30698678f25690215a1a6a9a4605dcf92b4810d2b3a3bad89a6be9ea0f34bc39c9b3020f539cc518b0cd67433464cceafabb814666b5e06a8cb205ad2fa1e628ccd61c754ef8d8b5a11e3623547d5f5772e4ef3fd4b)))
(br 164
(pk 6 9 0x4c458c51c34d5b15358cbd5d438265cd31e215e778f50f10d50d50d539c788e2b4a62be82bc2bc58ce72cc0de2fa498fa4d9aa10a5481e4d50675693557d2c51d)
(pk 7 10 0x23a23a3cb3a0d326c2c66ab3a182d2873873a9638873854ca19aa3e852ca99aa409720e73041a660a8e1ce388f2be8a180409f2d29a61deb1afa6683352f0a59dea39fe1721cc2e419a1e59d73c0f2b49756ccef03c9a611505d9267c9a60e22e4d53bc2eab98628f20f20c53bc5c8f964cd339d4347561))))
(br 88
(br 142
(pk 7 10 0x32c2ac6598a2ae2ea332a490a7a81466285d8af0d4f905945528c1fe5199611e578e233a3e485334093605450bd5242a40810d545147176b09f228e204cd3bcd304d8fa0710d42d27b82decead2778fa47834c7ba8e0669de3ba922c83cd491692142ec9b1e4d5)
(br 190
(br 102
(pk 6 8 0x3e5472bc9b1450cb164d53cc26ca2842c4d9aa2c885a72788134f90f306d5141a60fa6589a2c9aa0fa1cd1644d1c409b0e4cb0af23c23c388514cb3fc26c1b47101b54532c7d0e44d4e4ef)
(pk 7 12 0x1ea2da1392a5311c42725296d0a48b2982b683550b1a614a34c20c7c8790d514a2c9de6580e5390c134c39a1c8378a39de2ec793549b135451390a58f26081e4c134c734d54c46d0a5ac20814c40e40e4ff3c53909ca62698cc8b2855c5d8da4db8205a46f52c5d9ce3dc674665cd02ee116cc2ec34c5d8daf2b82a283bd313fc590cb00de389cea5897855dc139cbb26c26c798ef3fc793547d))
(br 178
(pk 7 11 0x11e739de1361dc7903c9fe72a8a0f209b514e54c47a86d5450cc9fea581827f9ce0c139c72a8a3e43d5496c41fe3954b10aceada2722a63d4f92f40af26c2341f257936699e62c651428e2dca30bb91e7990a1e66a8b0832c4d354590c518b204134853e415e19628d6328a5b811ea59460a29463e9967f83fc34d7766c2edb30b714b3fccb165393bccd)
(br 214
(pk 4 4 0xafb523d43624287799d3356d)
(br 182
(pk 7 10 0x15f3bd6f04d9ca1fe0c13fce74bc246daaee0e70f2daabea58498bd11f18f13657d5704dbb61fe5ea9673aa61b5394214f552419a5254b032c8713669832cff5bc3d432ca53dc34c4d83e59b1e2658788734a71b332ccf09b34c8d0d33354b54d45)
(pk 6 9 0x27204d735311ea0af16e6781de7983fcef28ccf19304d982a59a6a38216d9aae1fe28e3fc8733c07289a9c93669aa604d51c1a6658f554c1dec79812ce1aa34d5377426c3bd31147028caf51c853e59d33545))))))
(br 124
(br 162
(br 190
(pk 6 11 0x32ccd026d5315c32cb734c039c7d34d1d0cb334a91e91ea1ea2ca32cef3356d20415723c3902bc3934c6dc09351cd31b13cdef3bccbaca0699de694cb8fa1652bc1f44782bc8f694cd67481354134c1)
(br 142
(pk 7 9 0xb282eb020352e45841a828c65902ce99a0fa20419ec7aee1a524d4734cef077aca0852e4cf0c0ac21772a46056151c1263e823d9334a40aca699ce14e2a63e81f5570bb32c8d07d032d5763c26cbd9ee2c67144689b1459d214102ee84086a05b8e666c2040d7759d5d4d9)
(br 178
(pk 6 10 0x1021b2c38c10d506991e10e42835e77aae0d51d4d37754703550b51c2c63e96e6c8047bded28d9b62e686783e93eee9de0af34c34c51cef28c0b32150b2ede9204cd)
(pk 7 10 0xaf0af59c1a67a870d5b26c5ecab8b395769423d6f2bd47032cd91a67a869936a982bcd929610219d25cc10d90a934c5d026c8d04bc9332ca53054b54d6d05d9b216614a7995e1e60bb674365dd5858f0d508b33c2a4d305999e0a333c3d4d323c8114aa9877885977085b6645aae21617219d0d2aee799deb09465783d48d1521ea15e3d48f204d351ccd))))
(br 178
(pk 7 10 0x6a81f4d56f42141a63e885185b119d0ad7640e76cd571ab1ceb1b624081ce62ac60ef0ef3cd1d55d37056b622ee2e65d85784f9de19e40afa668608204cf2b4f552c52c3cc4dd4b2bc1b1354750a3204d307d0d3316409ea2ae19a698e70a9aae478668ad0e50d5335b32e5310cf024d571d4d30ba9a6cb82e87539c28c24c1ea498cd23cd319339c810cb98134c0e76757b4dcd947547)
(pk 6 9 0x2861a6055d472bc8f204cd01766282ec9328e698a38c79630c9aee69a8673b3a40a3a2ae2faa984095a1a67140f769c8e957715475d531)))
(br 64
(br 244
(br 178
(br 60
(pk 6 11 0x1a60d36f54b3d40d364d530599ce0b31cabd9fe1b209c867a96d98ba699eaa287f8a59eab691a0d30af2354502353933cf51451451dc354b9394ad010a7bb3a6c81a62cd9d364584c539d1d)
(br 108
(pk 6 10 0x668669aa34a1ea19ab1b5a9c87a87385d8f72151d0699ce03539cd52bc3d426ea4885a8a5b86682ed2f0bb2dc2cce725c4dcc9926d9ac611e39c28a5396d18a218b18de1761ce2ed6d0bb3154b3fd9d)
(pk 7 13 0x67407391a3359d514d5054cd31ce0bd0bd6b4d362cf507a9ce0e73d4d32fa08f3bccd51402ed457e433c5bbbace852d636b4cd1313940be97acea62738668d69a60ef52c5e9ce7a8529c834cef1bd1bd4c4d50a395a1ea58d39163354584316b44c4a28a29393d452c5854719a0f72ac4e448d6334ccf0b186f34cd53bc63c28a698ad354e523c34c13e669de31e354e52ec51434a989aa5b45851d39cb9)))
(br 190
(pk 6 12 0x14b21ce7069a8a56833515039d4315347c25eb1a96b487895a98b3a07a8ba0699eade95aa28f2069b7a7a97223a1a67a88e8ce945354395241de6681a61e666a86a9a8a33a2be738af8ce99e334f14c539)
(br 142
(pk 7 8 0x6a8b79692daa487985cac2a282b49b8d9b8aa48738b7a92b6abe1e621619669831ea4a2a7b9aa0f758c08f34c7f9e6a29b2a984c4b4864ddb1936cdc552439c33455ce70d93dd490e71aab0b3a19d15739cd9039d9d365bd51547)
(pk 7 13 0x66952a981cebdb3a187675670af0ab9b2738b7852cf50af355bd1e41a65483d434a7aace55dbd1e4ad0b9335470679a615734ce71fe15228619607ab6669b5e2a5bd1e4ad0a53355351417a739490c3a8a5258f0e71725255f14b0cd05c8ba73855cad3d4d30ad395535b41de1632b4f55b5ad))))
(br 256
(br 178
(br 164
(pk 6 9 0x91ac623a69857af62164c405199e69aee58ccd3bc5f40d4d90d54c42c6514d9474e71ad1630e4734272b1b5a4682acad5b4f5)
(br 180
(pk 5 8 0x296ee99a4743161476fc66c55b6ebbbbad2852ccd0e712f52d636b44c458c3351d1dd10b54d311659d)
(br 20
(pk 7 13 0x6c4e72da1cd3545d5b50778cd354734b690ad8a6218a2a66959d033c6d2b417751cd34741a68e873adafab6a0e50e55147a8da17517442a62e68f20a5b2ee69ad17d0478bb5dc05191e1a65daeeee864d4b0ff16eb1b9ad887fb5a669de28a4c4e513135a28a4c57d39d39)
(pk 6 9 0x58c5f5391630cd2628588f85c9ceb6aa632e6643165dda369434ac5af61753d4335770cd0f298b26a38334ef1dd06995ad29ea0679a666839cb31de06cb32ee9a67aaee0b93bd630e50569a67a8c98fab4a6c4b95b54b))))
(br 190
(pk 6 10 0x474793542a432c2b4a93bccd6744c48e8bb856ada2942722b4a908f15a38856ada7799aa483e96d02ec6990e54a625e832ca48a99490a94c4d32b4f5)
(br 214
(pk 6 8 0x6d57307bb661ce3cb3a8e82e40ab0e4569a67aaa69c815a77ada2c60cd21434cad5b4f50bb8a9b66b48a9ac611534d6d47549)
(br 226
(br 182
(pk 6 10 0x2beab855d5f52c2e457d4b0a9172a99ce19d54ce514b0549ea1a6738e503eae4867b567a9a63954b54d450e70e70559a6569b13d549)
(pk 7 10 0x77aae0d354cf51310a99ce7a855d470f554d457341641cea9a6215e5840cb36452cd33d5530458b266854854ace56a8ace8699612a60d959c365535142beba83657751557079aa6a48b08b496f16134c146578364af23cf766c34c7f87bb66a983d46691e39c174a90c38b0b36698d51e455c55cb38a19150d545365776751d))
(pk 5 7 0x2e454c5c8ba9532a5311612ae36a1c915775cd9675770f354d45)))))
(br 178
(br 164
(pk 5 7 0xb76b539028d39334ef09c9ea1393d4d339c19aa29aa2ea35459)
(pk 7 12 0xcd35a19acc852c658f523423c5d4e7474b68de8deb3228a3c2176ee95ad8afa02a85d23ccf0d50a323c27cbb3bccd2e439c34cf50ff02599e7a8314e74741cae6adac986a87aabe1cab6afa3c82967785dcd33d4395310e7296b68b18a595a4e57d0a591e15a4e4cf02b49c9464f8658a39a66a9de66972056a964e4326a3856a964e4ab3d45b451d1d39c4c4b69ca3cc1218a37a474790cd4e569))
(br 190
(pk 5 9 0x1b105d8d36c4e74c4a92f40a9514ad3d41f45140fa8e9aa1c83d4ad0c73662aea29aa07d5153978549)
(br 214
(pk 5 8 0x1ce2d216e7b9aa10a30e0facf9aa2c834ca49ea054d494e4f52f436ab9a3aba8559751751656d)
(pk 7 11 0xcba8e2c2c9aea515730f50d2b7eaf83cc2f59334c3bccd5dd5703d55f17b16964d836cc28e98839d31054cd32a4f52f41a6af9532ae8eaea1575dc3d5530ab869aa67a855cf50851e205d34cf554dcd33454c30e77aee8ea8a15f52c1ce5488554c21439c428f20872f477810e1a8e217a0e66590a73952d8832ee68569a60e7214a91a90d32a45bcd98549fed5b36a9a8a1a6356af8af0cf1a6bb839d1d16f34a57cf5785495b5c5))))))
(br 108
(pk 7 12 0xb685f8698e705bb0266a8e136136a185299a1a6073a964d8ff66d6d54d4504d88f0ff13645814e4595e1fe2ae4e415e6aa164d8fa7385d88f0bb5ccf55145e81cecc9fe08d3d416e42c9b1fe73a8ab683fd450b70b1a8a46a720b74e45b44d8b30dcf333565)
(pk 7 11 0x2a61451630a4cf5f42caa287a97a0be9de0ff594e75147a85260a721a61532cab69ce0699e6b281a673aca4d8598ad05d8fa4dafa6a8598a396d0a29aabe9de0bb51408b52cc15b4e73fc28ea28978ad5f434ea28296ce8a2b8a2eada7381756d08d08d1815b55301dc2e91a08d33cad6756551411e2b4cf5f4d33d479)))))))
(br 195
(br 162
(br 178
(br 164
(br 91
(pk 7 10 0x15a69aeed1858c559a60d1b82bb9e61ce1ce5bcab0d928c5dcd30d316f27e668289b2798fad784982bc813644fc34c8f39426cbbb2616d126c7ac607791258813f5ec9b144d93cd9d03cba21aa2341467799a5887a828ccd3bc354e720531)
(pk 7 11 0x4742c447d615b434c15a699ea25e7785856d39c810ce9ce2c611f4fcf326c39c6682bd9d3643ccb1936b6858ce70f333435ed6879963674d53bc1e657856d9d4e41aa5786959d4e49307a95615e4e4e7204d363c1a6ba8978738b126ce50272589e67799a04795e7983cccd34c1e6288664dc8da1ee0e21b91b4390f31e452ce734c7d2c49b3557d))
(br 68
(pk 7 12 0x4e427211e11e9c9fe79962051214216d784fca32160ff4fcf3675990cb946085946cb88f2bd392dc0af4bcab3941ca2ee7a9562dc08fada765712b42fa398ad0b9234c13cc39424c3d4b71ad16e40ba20af3940ef675ad3ccb14e41dd6c53909f9e6b6801463ebba1c8e08e0872ce9ea9c96e669f26981615c4474f93cc9319916d5c466459c51ae27985c51d0f3334f92dcd9)
(br 244
(br 108
(pk 6 9 0xd323c3fc4d9ce288254c11d9205b903b96e136858eb98f5ed990599e61e685858ccb13909f8a2ce9e65b99a1820d30f32dcf903506591a2e902cea3a0f31fe608798799ea0f36fcff1756d)
(br 124
(pk 6 11 0x4085b99d19d584d302ea162dc1fc26d0f39c27e2e46cc62d8129673ac233234a2c41467995e9cafa698d68694d31def79aa3e83161a80f2c08a59ceb08fa69a3a09f09f8a71f4b73bc1aa2c57d04d8b11f4b73cccd)
(pk 7 9 0x11d039cc13cd6d064cc12c2b6b1e0cd0b08ba699561a6738d520447459c3bccd2047344c4815f5b90c103c96e72826ce70511827981027a8725b9a61ea16e0b71e59d394ad0dc81e4d33bace9cabe87985b85889a0f32c45bb020ff1c15bcf323cef33539)))
(br 20
(br 156
(pk 5 9 0xd302449309b3641ea69902e886e4d93fd9d02acd30ef2058f0799de7f99a09b2ac262779263357d)
(pk 7 11 0x262e68930e721634c58434d1d24d8f0b3a3a19a408304097916778fa6aa62be8698cd0bab9a0499de204d54c57d3e411a7f9b2dc82b57d0b08f8ada608b6b1eb88698b3b621a61a6d8ada23a19ab6ac2408d885b4e75841f459d6d24c34c19ace826d935b48f16d16d0d519ace9de2da156669a63eb1e2da0fa1366a83bc813359d5f4f904d9fe2da674674b69fe46828834d9d4740fa3e59d5b49336599))
(pk 7 9 0xd511d19a01f515355c15f5b91d90cb11d07f86a46982026c8d42d9d355993643023358f03547d1811e5c10354b91f434c26cd51e5995f4f90be8fe36439d0b02047d67415e4f87f8659e65899a7781e6c799a1b97357d34d39)))))
(br 169
(pk 7 11 0x2947384756f16763d0b1670ad24cd30e0b5a0ab745490d505490269b721aa1a61ee0f924cd36a4d9475750f30f7354286316c086c9aad483e4d5734cd0d5175071069b665bd756d4d9475711570f710f39d4307c97e18f32ce50c7aae73a1606bd4916279826ce081ad8b7350f39c60450d0f31e49b561bf67419679b82ad833a7c8de39d9734d7d)
(br 151
(br 176
(pk 7 11 0x3cc1e6579aa2928e83a2b79b2b6831cce9e218e23e1feb795e798ef334286b783e87c8ef6d4286788a19e63bdcd0d28ef28c47dd7674cd0cd0e6b7233aa49aa8e8f483347c85189b3659d7456d63c3321f2dca3a19a3326c839d9911f365b55b571)
(pk 6 10 0xcb87c99739c32ce50cc852b6a715713642862deb695e07cb026e5b328618e79afa1b56942ac79a861b2b685f50b0d95b58b1731ab65c3656d3fd7159c67442c1f2b69ce0a523a609b2b881cabe8354f15c50b5bd63))
(br 142
(pk 7 12 0xf31b2da85687fb3aadb020ce95e286112ce9e6668a49aa1e61f2738cea9269ac233a0a955c224b72b409303bd813e4a4b3aad9e669842cef032c7d6a4f30559de07911ead9e6a49aa29234cba865ace58ce75f42b41f4e71aa1673e5810ab9de06aa1677850cb09a634a6a9e609f093254c139cb90b09e6161172799a6039982296b09a6739f2dc8ba8d29631e6e68d28710b38b39ce458738ee0e83cd675d5b536571)
(pk 6 8 0xbe818f5bcef35464ce72e439ab9839cd90d947d6d55c6a43656d0f10d336619362c6d4d4b66e2ada16363c3c46a4e76cd7d2e567)))))
(br 178
(br 164
(br 152
(pk 6 10 0xc909b5f44e45f4b71751755f4813d4156d382049f88f2dccd0c908106596e66869992ce848d770d365d7d354ef16d0893a2ce822446b3a589ca21e1535f4d317d354e7)
(br 142
(pk 6 9 0x73ac219748c1924db4ad880ad764d8936cb9a500a26495aec81a677992d8b824781e4810d323c2c45e8289b27980d33248f334ef0d939d9d)
(pk 7 11 0x58464809b2cc8f584d909b06a9a6268be96d0c934c8f5dc09a1e61359d091b5a35a5f434cad7042dc7984d8518d30913cc7d7059d23d771b101125196e408324589e663877dd117d7041835dcf305f5773cdf711c8f6756d3bc15a272d6b321ce040a72668d36b5771b10d31b15b577091b2e0be9a60b1704cd3bd776bc8f04f9b20ab48c2b47397d69cd32ccf5)))
(br 165
(br 127
(pk 7 9 0x9b394658458ccabe33a4fc6c4235615b424c5b48d32cd93cc13922ccb39c0daada096429626682ac22c9f5c42ac334a32046b44797d0b094632ccd6e4b904d8fa02591e5799a64865832c4f94615e27c35611e5195e32cb13cccd4e4ef)
(br 122
(pk 7 9 0x1562727381728e98a02e972799b218b17256856847d6d69db11ad4e4d324c3e417273833adf9261e60b695a44956239a6ccafa0b923415e799b20cea72558674ab3bc2ce49849adaaf81f29cb16053b16559de1f205eb02c5a72afb9a02f5811976b53962daf34d23)
(pk 7 11 0x6991f11a5f41cecc87c8609ced8ada08b3bc0c92b462d613e417423c2bcb948c21423cf58e664b320b695ebe89c823d9d0675bf23d6d6640af3bc8f6bd235dcf333432c13e5c8b8a460f92bebe8c08df91e316afa46699e61f21f2558214314c16641a679ac25c8d88315995848115f15f34d7d39d1d)))
(br 159
(pk 7 11 0x9b8afb6663c2de7c82e4d90304e71b124cb934d991991576743bc3d25b81cd99324f3584cd5b4063b664d8d8adaafa620d339c31cc79e626ead8738b39e6115664734c734d5f4741de6683cc6c8629ceccada16939409b364b70d531cf356c1366c8c70e516d39cb357cff)
(pk 7 11 0xc799a7987f81a677b8205b9dee0b021fed6808d664d33d434c1a67791e66b3abb808f2dcef09b96e7a8ff67563091aee0d348d81048c9f1372c25eb02e689b8b0863ac64c52367409f3bccd5f5574e42fc2ac34d23091b82d68366e09a6e6835a37843cab0afb9a47a4669b1617a7f862c9307ab3a6c85c9ca2fa1fece9ceb1a721f2126af84991535415ade99d394314658afaae19d0b93557d34ce74c553))))
(br 152
(br 190
(pk 7 11 0x978c78e742c63d6f05c9ce0ba9f27a89c9ce69abe1aa1ee978558a1a5eb78192788669a66a813e11e5899a778699ce9cabea486ecc70af9262acd3060ada0b134c1bccb57cef0b905cb061831741755f24ccb049ada698a1860d2f0c12e4102cf9a6b685c8cb08f16211e4084e5a93822e49334d5f734e752c23c57c9315619731c65d4908a9a67b9aa15f32c29235665abea58cb89c9b157cd339d53)
(pk 7 11 0x52a9627cb939cc1024d573bc1a6ab834d4b724e735571034c1a6a1b8aa982debba921eaa9a3ab4b3a2ae67455cce80f93953f0d550d5f734bd0738d357c2be69a868eaea05c8f957ce703059957c39c7c8b78d8abecca9605b8789cece8ba1ca56a92e88306c0abe2ae2ae6756950c39c324afb0215a7ca96e2855cc10f907f8a59972e599304e75c56d))
(br 164
(br 142
(br 206
(pk 7 10 0x11e6496d0498bea465b85595334cd50b115215a408c097a3d25b4d90584b4af64d8bd8bbad20930af23c810ad1e57d34cd53cc48c11e518b48a1ac216123d8f0b15f4f302bcf318128d771690b795e44afa5b99a18323cd585bc5bdad5dd690790409e60813ccd314434c588f4855204154795a57d354ef0d31b22962eeb497d354e7)
(pk 6 10 0x324d303e81a63e9de649aabe8665b15b40ef5a425c0e764d6926c54c65d6923cd517b5857d6bc1b22c269ada0b095e2c2519de1aa2c21de6a8f265cd35f543))
(pk 7 11 0x18f34c2cc26c50c8f0891020dac085a481246479a679848ca30ce8af28cb70810c960435423c8134c579e677afa33a03f9669785dcb32056117d32e040a3eb0abe6983a2599e6788698b79e66c42dc79834cc92b434c5bc810891a90d3112da91eb0afaa1828c28c6588ec1827c58afa047962519f560d23674ef5b4156a98a98382bb95b54cd32f419a588baba215a34d435b42dc54c810af902778a9848d5334d755f4f5))
(br 156
(pk 6 10 0x698ef01f4e5040b3a2a614a19d6a5d126c7d364bd15b2a615f18b18b204adaa66997a7aaea0a997a08f2f5ab0a595e3022dd633bccd01965899a5bcef0e519639d5f05e8e757d533fd7d)
(br 142
(pk 6 9 0x1de6a811e5c9a607c97134c3e4c55b434c34cf95f4e752c08f0812bcb934c16e1727999a081454479a6778172579560931cc63c52d7d2e4d339d43)
(pk 7 11 0x39c39d43039d711b50e77257d4bc364778e750d6d0afa7e065992a5afa047cb932ce719d19d6fc39d710e757cd9073abe9fada7f877850c8f1a60638638fa4d9927886754b0af50cef5f448c6ad710d323e3655f0d912355def1990599e66c94a0779f2be877a5e16634cccabec085c423cd33cc55c23c0d64496e1724f95e77a861e61b2b886981ab2ccd950cf357d3f5b4cd)))))))
(br 162
(br 142
(br 119
(pk 6 8 0x15a0adb72be9711f410256823d9d58432ca90569aa0bb1a64799e5c99a0b90933dc8f0b086a2ca15b51d810469162bd61674cd16516507986aceaea023ccf63c23d476bd6134cf9)
(pk 7 10 0x4781f57f31e19d5954719e07d29cb734c16ec09960cf058c931f4b0a2a6981a6ceaee31e5bd7d52434c34c8f1471a62ea0f9675652dc7d364f71430cb1612040ea409722fa32ca9334584152c09962ae2b6549267c8b097d1a55c41572b6f89a6408102ceaee2de0d323d5b5f549354326a98b7b520ce9f2bb885aa6c087f857822db550d575c40fa674b702aec79a6c589b97317b5259d22d65364f3))
(br 102
(br 119
(br 178
(pk 7 10 0x5b8815ec2ee5b976ce8fa19e0d333c5bb9627e7991e0cf20421610b4c57d3543cc51cd326267b725c834c8f0d59e600e4cc912ce8fa7f9622f61feb780ee5da16b18478478479e642c892bcb74e40cca7e699aa05790241a160fa1d451c47962798b182045d34c3cc3ccd323ccf09f9e6041a169f8b6ac698858c8b06108914442c812bc0f36659d4fc7d2dcf9)
(pk 6 7 0x32ed88989961f2b9865d7d18b31e4fd610b8a161965c45f50b6ad634bc1f2c085886999e1e6b8aae0d307fbc61af5bcf32bc8f58547))
(br 120
(pk 6 8 0x54c57afa16354c42c0ba22d435c4b933c32c2eccf0355635c4811610e8adaa98b0a8e14358417b5852f6ac584734d558d7122cd9)
(br 121
(pk 7 10 0xc716510b3e428e458b09025c95e28e1472bc85aca9f85b83f8cf55c08f26d654fc1432aeb88b0a8e0ff2340a24696e0b75bc8f5948b05cac24095e6c811f5fd6d15b17f1fd7d54c5f42927a96e19e1122bd7d0658fa5b9f2b285953f16108f5c456c23d710578fab09025c8b88ce855db11b5812a40cb1fc0b6b086d2bc7d0f523cf951cd3)
(pk 7 11 0x15e1632bcb704794e6780bb5959d32c023d711c48b0b18e2409466783885c823d7151c8d00e2a99465681c456aa64790229623e43d7718108f17d6050f08131ec9aa6172a395619d604059262408e21029c815cad17766433a40a7244848866c894e4f9594b734cf5))))
(br 182
(br 108
(pk 7 11 0x2a66587982a57132ca50658fe08154cd30b789323c29c18b5c5c523d4b33c11ecd96e7a852866ccf50c5484fcf3204b91990f958447cce852d9d6645fc286b7b8ad4aa604db1e16ecc8e8ac247aca33250c0af35667a961721dcc147d712340d33cca1ac20f958454c4fc584f9594930cb1a53a20409feb9b3227e74561594b76747d)
(br 105
(pk 7 9 0x798a597d39415a8f99d3d40f547c812e452c2ecb71612c47aa920f31cc694694a5b16b08b085f4bb6745d3e5651572e62fe1153dcb95f431e2fa37856926c0833cad52ce50c78ceafac085585590215a499522fe3025fc5f40de448812e4cf47d4b3d553)
(pk 7 10 0x1fe11e7a8a90a59310a5b6aa1ae25c8594870a58ba5c8ab94b2867a9f202945c5811632e51f6a474452845852cb7916cd8ce8f75f487525533c458432ebeb3215e262659f22fa2fa31c5f9622c2e8a9211f156a4852d1f1f210e2ea52a926784c4ab1313e4cb54c08f9fe679120ceb826782fa5699ee882bccf2c5490cf18b304f9594e5)))
(br 190
(br 62
(br 106
(pk 6 9 0x39a5c4d30932e6594ef1716a43cc126a98de9ca08f54c459e669897865d31594ef6e434c658216dc999594af0cb0d32964d8f22160973dcef16508f64c126a3a96699727c829c3dc792bc56c4bc3dc510f72c56526d49)
(pk 7 10 0x7f85c92f3bc2de14ab18a62b654c4e56324d0b029d0b0c0aca779561f21f24d96e3724e4a532c2a41e6b2a721534e40896755b139089674176bd94b705652ac4e4b73946742045d5491f2b283020896fd996742a5752ad533d4d3))
(pk 7 11 0x16534cc10bb050c9b2c5493543e414b304f934c0f2286589360bb26cf9355cd1b109330447c5799e4a8408b28b29a6704890e54e41e434c354728f2e083d4d30d51ca3cba20af1ea0794c4cb744815240f55247900988ee2e8f2698989aae09722a633ca96e4ad))
(br 86
(pk 7 11 0x6b463c0cf2a48154db915b28e27207a99e3cba228b0239a06ab1e1cacea924e41aa0930f272b3aa483d4d34e5d114434a28e33d4b17707d2dd3934c19934cb91de6a80d367539234e5205650234f534c3d4a90788ea0a5aca558cf0b28ae2cad29aadf815c7d16347c23d47262c99721b134c695c96b571)
(pk 7 11 0x6b43fc50d8f5bc0d2aee699b21a55dc3bd6f1367ca8e07288f2c4c102bc813dc19e2e8b7879354e55240f25b87785ecc795615e5b9ca3265dc326c79e6102224b73d4d34e426c1a6288699ee0791470d329c5122cf30ff08b5ec26c5ed393320bb3fc3cc9b744510ff1964096e3e88585bdaf02dd991e5a50d31fe2ddb95dc8f36565))))))
(br 178
(br 152
(br 164
(pk 6 9 0x408d33241020bb2047d1a664afa34a0b7694baafa2fa5d4813d45b422454c54c797459d034c8911ace9627285d50f06757f58d5317d354e7)
(pk 7 11 0x196b79ca918e701deb4b4a1f20d33e51d2dad8abe9f87b867440afa698698ae1de39c39c304ef0f42b42b5b1774304729165c8d8811ecd94619672ade19a2b4b904fc816741a6cbae26a9f22fe3fc5bd1d07b96f5fd7d16f1c13ca63d7f6756951c604c9864c8b674704f919d4e41568a9aa17a67460467ada728af96d19d2daab84e5570c08ba7c83e4bd51c47c5fd635f4d339d53))
(br 142
(br 98
(pk 7 9 0x19e4581e4c12e4156156399827c867834d970c90f96c41d434cc95858151c2e42dcf905b94657864c5ca8e69a7e77862c28ea59fece8a58174d351c174608ea5c8302a3857cd318151d4b5841569f862c9351c18b24d4752cc13e4e71470d339c3e42edbd16f0bb3fc2dca30409fe49b32ce8b7873a9605d39c51cb708b23599304d9)
(br 71
(pk 7 10 0x14658c146146c59eea3828d47064b029f99a0b0b021815857718162d4717718f4fcf30ce9f217d57ca3b1617d2b5493d4d30b19162c63163020e6c5aaea382bec5a8ea59a67382ee97b622963062aebbb322da2da978baab6c0b822ea2960c91267cb3260b162de34c39d0b1a50e752d6d674d9)
(pk 7 11 0x1720679eaa59a62ea0953bd6160452c60417267a96699ce1492ec1cea3855a7e36234e9fafe18155ca5ac206495656873ac2a48779610e752d8b055a8e1de5d87c94b2927383e57b079afe63a7ece9a613616e0f61fe5b9364285b8dca7e372e0aea0b76641765243fc5cc8105baf6458f9664a71741492dca704fcb74dc52c22d993fc9b2159d3647d)))
(br 122
(br 108
(pk 5 7 0x1a627e18aecaf6cc8458b74e411e6789f8a48e23029c96e6687c857ca598ad8823d4b6756d)
(br 105
(pk 7 10 0x5b823e499e61f27397206c51f2b5810c13027c8c99815a54711f08f15656833d1f08f95a459722fa3162acad18b6756905e8c5ada609f2a585b866aee0705776bc33c558f2568b1aea47a9219d54c2fea99ce2dc314adb0233a00ee87956adb3accaee2ae0c7956538bf95f24d5362d39)
(pk 7 9 0x7c815a5c9eea385f44494611628cc516d0be946c596323d4b04dcb713f204f90e219911e1374fcf92dcad0af0b99771631994dcc556cb74e4cd03f9263cc296499761634e40c152cf95b4c50a9ac62a6ce89c8304f95b4c532ce7)))
(br 127
(pk 7 12 0x5a49f89fabe0afa8eb78b681f4bd2dd3f36452c116b69961633641616656d31417226cd505c91a2be02e91a9fada3e9b216d4fcc552cbb39c0d92ec7d14b06c86c97a5d8fa4d86053f2dc52c6643653917d2e4bb57c1b226d995b4e5058ccd674674b68c18176ad99ac091e1721766698a9f86686698a0a362c17251b02b7866a7ea3833464ada17d5b43242da588bb3358123c674334b919262857819e45ade5581644b023c4b334af28d8b52cef)
(pk 7 11 0x29669a3e27eee86488b7344e4daafa2be19330223ed89f21ca2fa60862b62cca96b6851cb708f33c2f6a48b082f64d9aa5ea8e11e11e17f1fc1fc8f26cbd34c5bc15acc8b9ac211e6ca7eb69e6069992918c599e19633cf90c90f35840ee173674892dc2f6ce992cca7e15751c16f6c4302deae218ab085a5ab16f23d9d51caf5dc0bb2dd3f0cb19e27e5b8960fe13f56cb70cf0bb2dcc56cc35e3153f42d633bccd)))))
(br 152
(br 182
(br 114
(pk 5 8 0xb7996a99f217539258a9203fb4a0f2a990217a674b15a403c9967c87f99d66553292305d1)
(br 115
(pk 7 12 0xa58a591e10f2aca702bc60a965582e8b1810a298badaa865d97210238a5480ea3b9562ea409722ea7c98a1633c46cc1825c8ff2be2c62ad7d0c160c73085169046972b898249a961b157c305b51ab55c172608e28f90c1356be8fe30215f47db515f6ac8b52d5332c5c4174174b89265c8a48d58cc9b157d4b5f43e416922cc124c3e42a452d491c42beb48b93057d54cd3)
(pk 6 9 0x1432a6458ceafab48468cb524810ba8ba19a429922be034cb9049976af99eaba861a61a6ab829477060afab785fc305836ad5f1834bccb52cef)))
(br 186
(pk 6 11 0xf534d974745dc5bcb4ae20bd33c63ce7171033dd76652f6ac2ec1b528dcb33d6f5f43541ce6a877ade8e83c46acd33d46ac3544e4d343ce75f55f50c1a6bea9223a03e59950d1d57c0d9b32d29aa1995dd6f5c557)
(br 190
(br 180
(pk 7 10 0xcb33a2a8a3821c2acaf3254970407351c790a20714712242f4a954d713d43dc204cb0af0bb32cc90c0aa60f523c711aa679e20bbabe7a832cce866b8a918b7b3612332cd552c32c2e2668559a67a8c10cb35434ce186986683556f70caf50d9d51cef0afa861761760aa5c9aa17f57ccb52c3d49c8b9023c9b2a411e224873041f44d9aa238a18c98afb56a987c440afe19f5fd9351daf34ce7)
(pk 7 10 0xf50f69b56ac18f42cef5bd6328e25e038bdad483e4d51ab0f550da56655f52c1f2cc9811aa2c619957d4b39d530af9de2be10b58d5319707347f6655f34ce74e4296bf8674870f73556f0e08d290256867865d2f35215acc9027886983559952ce757d49))
(pk 7 10 0x5bc6aaae0b90d3354e752d71051cd3192568cc9ea2be0f23d46aa8e7786987f90a0ff5c4c11aa73ad216f1aa2dedc8bb8739a6a9ad21ce16951cef5c40a59cecc8ab9533e5710205472dc1f44545934c51cf517110b0d534d4739c0a35bc7f820459355473bd694759d))))
(br 176
(br 142
(br 115
(pk 6 8 0x14764d570f90ce91a65a960ce97d52d690b6b3aa4a2a2be1aaa486a8af98aa5869c791aa07f2e4cf50cbb02f58b57c57d7d02ed6363c2faa5abea18cea9229650c31ed986055752426c399813e59d51cd3)
(pk 7 11 0x17605db3aa4af60c757c14e33c5c95ea1817b6bd7715763d9d11550cd33cc0cf3e59d0ab8325817745bc3e464b021561775a4c09a63c98a0579ee64834d7755c26dcf23d9d51c356648b196f63c1a6af8668d33cc2ec3345d90a14723c9333d5750cef))
(pk 7 12 0xa18c594318b54d6d14318134c4e42ee5b912778bd8a3b561a56b41f2ceb0228e779a62863bd635f414328ccf057ba23566993f31615f6ac0cf204d92e5433cc3241232358b18a5242bc22457d7122d4333cf1097b3a15ec593f17731e08533d5750cef5b4cd15f1a91f451c1127781ca9cba23eb3a07385d8e757dab52c3bd4762d7d06c99a3bc57ce70648739b297b3a2d224657d6f15f246d5b1618b57d3f5b4ff))
(br 164
(br 142
(pk 7 13 0x6a8b7bd2b4855864d693557d08116f17728e09b366a39772dc4fcd35a4d50e88a9ada6c8b79aa7980409a6a3ad26a9cece864d690e734a1a6afafa1995a4192568d55f40b11c4324ad6d4365835b5c10c92da17d34cd5069ab65bc2faad8b6adeed8b68b4b262dab7aee7980d35dd69354e76748f0d3057bd22a6699e639c52c204ad16f3cc57ce75f543)
(pk 7 11 0x54d6934c50c23ea98c0af669afa09b54c17d204102abaa6569a6b682f679a861960e20e25399eb69e21a61a6d6855869aeabe833eafafa0cf1a65e8ba897aeebe814b7152f3a22885dc7f1ce58adae091e15334c3c46997a16f0f15d45699e34c1ee22cf10799026c8d37156d02bcbd071112ba8ad33c52c548a9aea153204ad34d7d50cf5))
(pk 6 9 0x17707cb020b73d4d36b454caf8316d6b523e857c39a4795b54cd33d4bd5d454c10b16e7799ab1897872b160e757d533fd7d)))))))))
(br 83
(br 181
(br 152
(br 105
(br 163
(br 190
(pk 7 9 0x1fc2b5c103f8fa1ce19a11eceb6eb49de0cb3cc0b667b6e37e578af865dbf2bdc70d51b73bc15ecbb7ebbaf630232eba86a54507c99a196bdb722bec0a9a1773c43c43c5753554907a86a9e23e87a86a9e25686586a9ce11e7a83547d15a789161563d4cd5a59f)
(pk 6 10 0x19d326ab8cb95e5fc51436e39aea59417528a39b0262db34fc1e219f2e6c0b322aecbaeaaf8cb9930cc9936b46651d5d44fc3bcde87a8af5ec3342340fa32ccd2c459664d50d9aae33d5367569))
(br 178
(pk 7 10 0xc385fd876042160d9b5a5cb02c3b16a682b593066b0e6a85dd7b056836b5a6e56964c077354ef3357d5246cc3cd870d9b026785f8cba2a34ec0afea9838277b0e17b5f5972e632e21eb997d5e42dc5d8569622f645433a9fb266a81ea2dd8735461c8919330e3bcb1335490b90b95b414d1f4b9604244174b92ec30e4886c4892dc0716e54d2c4cd3e545)
(br 203
(pk 7 12 0x87aea18739d5f18710f5cd4505f5715fd5317b0f31e219f62caf5cc33eba8674a961ce7062da118702a4b919a449f2d8ada30eb8834aeaaba9a10f64c0ad5f56917f040ada789457245fc394baa8a3c4912241eabe957066ada30ea6b9229a1873c56d0d50cf3c575245230cf2160c90cd33c67d9d5dcf107887a99a678589de0569e2be8cd2bcd55ed49)
(br 188
(pk 6 8 0x57c2daabaa61522da3341de669aa588234e50bf956788a90f51a4ad52417d67c3863c26f5b367d7f52437e43d7355d45)
(pk 7 12 0x62db10c9604cca7e564352c3aa61995d417273ada1bf2ae0ba73839d8b34ec0adaaf82aeb6abeac85d57319d19d5d55950c61d450b116d3345f47a8674b6aee7295a02bcb13357d3554917b1491a95d5810ed8b9b3ec0869db95ed7f0a2b0219ac5aae3921496cd7d0649e2515811ca1b36046e58b0cd1bd0d3926d9b025d5732e587535a1)))))
(br 135
(pk 7 11 0x5341975f5494bc5d4850af0a51e2a49de18a17519a0be6648d3c416e258a19367299e1aa314354e50b6a2a609ce29a2fa534d50a50fa2b2534d5394ef2ac4fc6a82e94d17529aa185b8628e6021aea3e8628e6a19aa7397617339c3e56508d0afab26a84d9ce17b60c2da2accd3e4e553409b22cbd0a91e27385685156d2941e231d6d5cce5524cb)
(br 99
(pk 7 11 0x15f15748c30ea48c50c9a16798be848aea09332c29aaba464d8c51451495d45a587039aea9fa16789aa1533145d55f05d56d64cf336c0e6e48abab22ae6c434ed0b022ae66855b26a4816658a92c3861c3020b16fd491cd3f5b418324d875355f3941493547d19a06ab265584586ab26498c39933cd6505c99a17733432e428cd61d4948cef)
(br 93
(pk 7 11 0x3c48314910b1750af2eaa69453fcf1354372a485fd4d57ce50395652ea1de19acc8325c15d57d5240d5525c106aa92baa8ab781724482eeb683995ecf8c586659f68d5f39d73246ab8525750a4b466756518f0e70d09992aec58c5b0644adaaf88f82ead1a3a0ba98ad0ada2bec58b2a8a73836d4917557cff5cd3f)
(pk 7 12 0x1e66a86a8a2996738678ef33457c4d9ca1ca39c2f42e6c0993394db0f1073a3a2b233abd9e26a8cd22c0e20da608428599fe8e9ce39a7e0e550c658a1820ccd0f10f1354e742d3f0789960e75b4354ef3cd5705e96f35448c658bb81926a906859de66820d0b0ba97a2ea408910b491a2ea5e8d20ad204c93545f44682925eafa0d55f5c320c5246754d18f25ebaa46679e206aa5e089674cf2cce55ecaf)))))
(br 162
(br 89
(br 190
(pk 7 12 0x2da42c19a7a8cbb0e698a18d33dc1aa316e08fa0f50892e4668ba06a9727285fcd33347d16d604f91730cf0c105d334896740ba1b4c15b59917f10b06a97269b26bcaca0588da72866b3a0698fa58aea0690da78833cd32c4d55243342bcb68bf8354af67d730bb05d06a95e3e9a673972057b3e69861db90e719a0d31f4af6a5973e54d)
(br 185
(pk 7 9 0x2ee7395e1ca1ca97b260a51cab690b0f9039b7e738335651972caceafe69b0e1a55943659d15e1655b458449870c732dcd94bcf705b5492343dc1a6a696d584b90c097f0e70d56cd6134d470c119a1c70e761dd3066b0ee08695876ccd31491b76656d5953f)
(br 155
(pk 4 6 0xba8b70579aa05b9ce6ca3a1ca0e5234cf3357b)
(br 195
(pk 7 10 0xb28b29491dd584cd1ea0698d55948d0699625841b669aca66b3a0d55845846043d5656b45941653e4e55859d33434ab28bf86c92a2fec0b521815fc7fb3aa68738af32e0cd2fe7c87f872b3a1fe36ed9b82ccacab6bd61aa1aab08cb80b95847d3e41cad8a92b2ada034d8b3523e97217208b16e5c8fa6c8594d31971b36fc34d0b2bcf95344fc16c5598e29213f2ac4316205fc7d3e565584d3335cd)
(pk 7 9 0xf30d92de7c95e2de16f5ecaf27e41810ab68cd36c31cd52ac11a7f82e4d50a50b91f4d92bc2921765c9aa9f9ce3262ee65caf0c08c0b8e38672d8b5840e72bc7d1796057767c34e7c86c9615ec1ce578a3979585c35fc524474c10f53345941655348d0d51f4e70cd3d4b94fcd3)))))
(br 161
(br 185
(pk 6 9 0x4fd8f16d13f0d4adadeb1e5f59f03cd4d6a41a6eb8dc82c5a95b4b958587199057b86c787786db3e4bcf70234e735462ccf9a687af230e0579ce69a1e1a621e4bcbb3dd97)
(br 164
(pk 7 10 0xd317537443c69838a71da15b4890e69c56841bf375b95846fc5858f5657b0cfa5e6643dc3346e59d1f5975e5a51970d919a372b7ac25b58707796233c1440af5bccf2942bc2b4d32c4e510f0a934c43cb7839ca5112729766e81b4f115a15e1a62bcf12c4d50890b10d256819e3bcd32c4d53357d)
(pk 7 10 0x16d534cf1870e19e2699e60d33cc29a7899e0d36a58722430ebe830434af2b083dcbcb4aacb3a1765bc1f41b63eb3e15e684177534cf5ed8f34c0b616f2e4f736c0b963c2da5c8fab08cfb2e684d361cd918b1a732e27e69ccbb721a762d8f43c43c2e5a161c0d96754d2f231e4bc2bc5358f34d975ece7)))
(br 71
(br 105
(br 197
(pk 7 10 0x608f23e4548ab8c9aca5cafa19e33e15a1f4f718f594b969461cb682e4f91b2d2868c87b4a61d650ad0ab8c7aca5c85c9b20a68fa2b4b92bda582429066472ada3420db33565705870305c13e4595795f4650ab1ce0604b967d470c70e5b2e705b955d7d0604b28fa5c8605655b4302b2b820db06f1a5b918ecbb0e2c22ca66855d6533c3345348d15a1ee0f9684354d955c3e47bb0229a63d651f4b9695cd)
(pk 7 11 0x2b57d2ca0a96e41aabeb920c399ab2975245971491491a4182bb9f20a6bd6c78bbafad0ada08e92a16533491354089334334695dc3ccaf2b40893348d21605799a46b4ab0821c326beaeecb866852433cf93357759439c594bb987234af5b59d057b2e0c633e0a93348715e1aa15256b823e8594cd33c33eab8dc85dcc99deb28fa0752b5812e5a51971572bc54c394394cf0e506090677b32c9aee0d52e470c7d0b93959f5f579))
(pk 6 10 0x3dc878af03bcf73e58b0e621e18e6d87f85b8e61de3943648d07fada10e3fd975e5652ec1de8786c8858fa63926c980fe6dada2ae85aa606c96e7b89b80666cb7e3bd8731cf3))
(br 62
(br 188
(br 190
(pk 7 10 0x5899d020c699de66864d65292728b980d2699621de6daae066b425c869595b10395a11e454b3a56831c31cf70669de698658cf96f3dc1a666b321c834ccd1a4b107baae1a619a1167781cccd34d576e43bcc9834cef55d652e4d5)
(br 185
(pk 7 10 0xc9867db35c428ecbb721d364c2cae0ab26e5750578c2326b282ecc98c2349aa15205d91a6a8788e51e45495ace85c8162cc8e564d651a50b910f3e4e505cb3e1562187796231eb09a6e68878e507c9620e6549a6ce99a3825dc33e738cb1deab89786a9de0b93bcd33dd1d)
(pk 7 11 0x55cc982e4d565c6cc1ca69b2ece83bce5054b3a1aa2ac64cb7734d333415a6a843ccd0ab31c4bc39c732ca5db32077b3e558cea1e18e18eccb26498638779060ab9aa1f26595e057ade379eee18354af39cf30ab1f22a45941cd594cd354b907895230219ab2972569a6d287386c86c9ca39cbb1263cd37)))
(br 206
(br 102
(pk 7 11 0x7041b25d9162f67053f1ca0bb3bc3fc1b29f9766d83e45bb3208d2bd8732c1de43c63d3f5948313f03e4e55956d05b9ca858e6b98b78db0588a90a95cd6d21663aa602e6c08ee9f8b2a1e5b82b4db1772dc571e20779b621e5b9221de589aa0f92c43d4912acd3)
(br 88
(pk 6 9 0x21e78879843d572a4dd32c1227b8af030eb29e67798e6a8bf82aa2a1c90cb15ebe8658736054d2a4454d514d0a98af5f5493c4d3)
(pk 7 11 0x5d8ba698be9590378789a6524c70af03d34ca497640815e5d9a66c83788510f24c34cbb0c9aca68464cb9b925b8459930d32ec176565a12dc3742ca699761763dc694d32dc39524594f9244d50f510f08796e699960399067397631c65cd08dc9a15d417f684b7604d92a411a578d095608d594d085105cd6570434c6591aac86d8cb224e508d354ad)))
(br 105
(pk 7 12 0x29a5c87358113f5cdb30d8961724ccada1ee4fce081f2d8b025f40f93557d70421656adaab856439c6a4b12e5810b90b939cab535a10668ab9720bbba65c9ce7790f65c1990cd735573bc2242fa152deb3eab95e35a1ad605bf0ad07c972b0b4a9fa8e30219a1e66fd872bc36c234cd0b98f9735930433821aa7c86ab32c39de09119a558e743d65)
(pk 6 9 0x1530cd0cd594334f91a1165584d90a99b60c72bcf32a4334364c726d6d0cd1b6042ae67b8db0489aa639260ab31cf33bc19a578bb17331d0b))))
(br 53
(br 188
(pk 7 10 0x3342ae69b824dc5dc5ddbd0c10d50a92b4c70d906cafeb69ee7986cd571935dc11d525c35fc0f256b0269b4a21e1bf3bed98789a562d570a52de3160d3174cf55cf306fcbf2dece81ea5899accaa62ae1827a860aca21e34c1a4ad2c43042b4f506d0e754c66962cc85b4a501749b55c930d514a739cac9afa12f3dc55c668af19363c03d487734cd63d0f34c25e6395742d73)
(br 197
(pk 7 11 0x33d573cda108d066b4a7caca18e0d531cf33bc2bc63a161b207bb1ed2ab209f9ee33db30cf74d570d3a7e3beaba8e32618f74d0f1931a506ab4a48aae7c8c99b2b283641eec7ab22da1767285499eabb421521ce5fc7351dc30a91b20bb3e4f5193066b4aab85dd931c1048b82ff90f55cf90af3656518cd3)
(pk 7 9 0xf303986c9ee79b4a1775857b5bc27e2fa27eb99a6d485cd3f15e2fa27eb08ab839a7eb99a67ca8e10e26ed981ca6393610f27e728e649833cc114926e216c398e3dcf30a4b0e2fe0ba7c8334b105d8f256a92be9a6d083045d23a0d310a588cc9226687f88e9820af34c34c8d254d90c9b720d33263fd7769418f34d0f17764d735640bb26cad1b2176244569aa1a60b20d316c91394cd52565)))
(br 188
(pk 6 9 0x2c28e866afa1ca0f73651d0bd8cc8dc9a646ac2304cd73426c6846aa3a17f304234e50a90a9162469a666b3a19a214ce8669821ca55cce86685285d19aab82c4cd594c15f56d)
(br 230
(pk 7 12 0x187685b34fc394a69de1876850b17d29a0d33646365c61c55d0f0931ce9f80b924c739a69fa16398d086e8b8a3a698b88e096d0e7535a1175bd0234d324c3bc43da139c176a69b2d385d86c9722fa1b2799361aa36cef08a9261bac09a67b834ccd0234bf34cd919d0cd6941a68e8cd6842c42e4668d2c09f20c147434ccd56565)
(pk 7 11 0x6042a575034c548548ba234dd47411aac8d93359d0b90b919afc85cb9232e162b28234f70b1595736656d08e92a29a3025f4dd7043546c8ac98e30434a5f86a8c14743648d26c364cd674704305995b427e858a68dd7042342a43546c98e3051d1591b266b3a1a170423430565112ccadb0288a0f312a1aa3359d3bc2ec594c742c664725710b90cd364f95b461))))))))
(br 172
(br 166
(br 208
(pk 7 11 0x18a5d43342eab9870485694b95b46059d02ea6e90a335c118f08eb1ed28c5aae31eba83fda55ed6d18b3020f131569674290deb82604704d4aea31619d63cba9aa2ea62ce1a3a7b8c79490e0b4ab6af631e0cd674f11a519ac5aae18f0e75d56d0739c11c160cc5adad28bf83359d62d694fc7d0314e708e9eec798b6943c4c5aae2fe2ae1433c44fcff6956d5ec5fc5fc9f9fe1ee4fd8b605cd)
(br 203
(pk 5 8 0x21e3163166f5a918b6759f0b8b4ebd86dc2e67bb4ac5aae18b22acf9b717169575)
(pk 7 10 0x2d201ce5db4aa1a7ec78af90b60455c39dbd1690dd604f71431616042ac73b169f8b48b996d055a8628634d3f585a509f8f762c3c549062d9f714d2ac2c0a2adf8c78c7a1e2ea1567bb3e302302b48b683fce769c33a1727c9cec5b4a9f8af847d6d5d46942e2c7aea0af31e62b027b85a4cd33a1c147c7059d18f18f6758b0e0ada19a7059d525a54fdc31610a18a183fcab7058f5b5a55ed83)))
(br 155
(pk 7 11 0x19ac083b6bfadecb863c316ccabeab819a182ce98ac1a7e0f72341b2c59a90f75e4b95bda50bb9a55bc6040e60d5079394ff2ed9d60d3f05d93f36c3029f8c0aaede86d8ce86c982b78c086ab069f891aaed298ab283941fec187f9823959d4fc87887b2e08b3741ba3c99e2e25c8b785d8d959419d48c610f72e4d50a467455c33ae0ade3e8ff65cc516f1ba27e73865dc11575e51d57d75)
(br 159
(br 210
(br 182
(pk 7 10 0x18f1ce5c81ce8f873b26bd852543073a868fb1edf85c85ebda17aba87f8523162f67fb9a3160c59766da860c7524d30851c76cd751f5a10d332619d64c6645859d34d8f5943342166e8859ca63818a7f97631c62c2f59d394810e517111f2acdb05599a6083058f5d4b907f99a2f6858e73c583)
(pk 7 9 0xceb322161aa2f4e70b75bd4902ace69ba21e3742bce56758362d75073a3e1931a6c78244d560d9d18f0c7b9a6699d58565055b062cc6043bd8367469c1aaa4873b3acca861ea1aa314354d31827387386d8dd2ec2f4cd22434c12634d812acf762d1d))
(pk 6 9 0xe75d45fc2c2c98bf9a6ceaca31e18f18f5d5a1034d8b34ed0b32b6abe1a903523e9cedb88e9eec5aea2de5941ef0296f2eac594367569))
(br 161
(pk 6 11 0x6a46ab1e19f1a70ab6fd771c705d9f25dcab05dd992e4c10785c70f59e16a5776fd6163da55b57b0af11f3dc87831ebc95a2f2b686e88b0d543caf3946f4664698c7ae2bd848d773dc2bc65cc59ce54d0f1f575)
(pk 7 11 0xc08bd846ade598214bd15a0ee6aaf238655c332ab87b87b8799def6aded2b3a10f0c1993674ef6946846f40e5244cd6643fd796e42f2569b36957b59419ae4869af21c76cc47dc5079a3eb0b4a2ee2f21796959d3c4664ceaa6abada0bc95a1e25e95610f2dabcb661e25bc65cb7b522ca8795e1df2ec5956f3fd75)))))
(br 142
(br 166
(br 123
(pk 7 11 0xb486c9695ccc50455a15a59d0e19a60ee6d92316505fcb32dc2ccdb364b90629b25d4d569c19d61d7f0cb9a603a9a64790ec7aa618f7b4675650366b4b3a6aa2ab087c85481de5c9b67c90a0cb9b6b686d9de1523542b4c9064b021728a8fa1652e43c637992479a649861cc0b7e30e7c8c09a518765da93658b)
(br 159
(pk 6 9 0x578579ce0b934c731810439de0d5524850b697273b4a0e73666985ca86c3b4e28e0b4b42ab85cccd224ef02ec793142ecd502e9a62e25d97273b161c367410a5dae616e136628d939cff)
(br 195
(pk 7 11 0x7787385c9e66c88a8cd0cd3fc675612bc2467782d2335233bc2166a9e6ce8594ef0d93cd8b31c22aa981841f455454d503bcb14556119d06057f6843e56569c65d5319d19d1728aac26285c8b6b4e584a9a861c56045b59d1811ce3985cda9246cb8b49816843cc342d99a55fc3027c9693bd6562cd3)
(pk 7 10 0xc782fe39b162e6b0b022fe342c5839d8b6f4314bf863d9d584cb5a42daba87798f2fe0f30cd5fd230b339cff0cd2d2b095e33a17f675b30d92922ca5cb4e3025956134d7b18f05f8bb9a6c7aa617e0f35a4ef1b35d4604335a11a11cc6740d2e08675c163d69594d362d57))))
(br 164
(br 206
(pk 7 11 0x3546c95e1b21b25490b31c1aad486a86ab0ebf9a679834cad030e489e62d29198e34cd509f8af70c61c6aa8648c58406948cb1354d3334ef0d90bb2f43641a62ed69244d539c2044dc2de5a4811bca90ad0ad1a51f4db3241f41964090a6c8488b090216f3245f5a16044541bf2c515584684851f4dd0bf9e60b148cef1692fa6989f84296948c2f2d291534cb7354f7)
(br 161
(pk 5 7 0xd52de1ba34cb0869b0e1a69fada0d50cd3bcb797633e0d565d8734d7d)
(br 188
(pk 6 10 0x1e6bd95e081364f72f417ab68b685bcaf0d93dcbd205b11c416f16e7b9b6063b425284083e97a7b9b24282a4bd19a5683e82dcf715a408334b15f4d5)
(pk 7 10 0x67c325810c3aeeb280ef34cc919a568589aabe84fd830b10c91b5b10ab10a0da6995ab686a87d0d090a5a58116f1372c2bdaca2c21a62bcb79aa2c22de6abdabe81b27b8b12fa3889f85b5993648517d355c11b12d21a66a85b5a5015ebd9a66aafacf82ee5b9b206d5f4d516d58599794b3))))
(pk 6 9 0x33a69b4a123315371810f736d530ef1ce2de5cd3f0659b21b27395e0ab3bcbf8d29530d2aeebe8be9deab8cca7e69a8e1ee0be996ce85a57d604b7a8e0e71a618f48c3cd872f257af60f32bd6f50d61)))
(br 127
(br 159
(pk 7 10 0xb2ac216e6a457d6d0e1a9a0b72ece18c0a6ea4b3a1ce06aa922bce50b498a7397639b0607798e728e70e50b2ac2c98c736c316a681cc6398b53583199199675652ed7304699a2ca7a8224bd0cd23459461d4906aa92af98e7285956d16d16f1611aa66abe5d9b61522be2dcd50c115e2ecc539cb3)
(br 99
(pk 6 9 0x1dc17e6a9e67783f8d504a9aa72abe1de2da2a61e677b9a3e8558e547c2be72966c38a98599ca14a0f33bcd522c2e65fc3bc62ad2d09650c52465959776c2467788f88fa92af95370d4d)
(pk 7 10 0x1663bc3bd490e71e611f61c33c6c87d48c17a1f4d51b27986a83eafa19e7282152326e66966a481e6658cd1f432cc50679ca17211a78854afae6966a6af617569457cb30b70b75e435408d6a4d52f278a460d539c334e52cd7b06aa461bd2347286a8c539cb3534bb)))
(br 122
(br 164
(pk 7 11 0x1872de1a61625dd970b72f5750ad1db2c4152c9835436c6aaea3e9de06a9751f4ef34d775f461c3c59f0d8b0eb28abb42b685881a6d6b3e0a967cbd5d46f4cf82accd3557d17517d1e2568ba8ca0bd162ba86d95ae68bb8ab96215f6cd816ec33433cc7302ef8346e28be8d2e48d08638f1715810cf956ba91eb6af205899a6a869afa0ccaf205d365c52156d0639620dab68bd5d4b3)
(pk 5 7 0x6d8d9b0e3169b8ab98154c5bc19a3e9a61a534cb781a6d2aaebcb1615e4fc6c82e4ad0b95f4d360547))
(br 182
(br 166
(pk 7 11 0xabaee067b3aa4ac218748cc70306c3a86b982bcc50362d4b0eb9a86e49721812ae6784fc851730d350c30ed8a46579623643640d32c5232bcc9063b0e4fc6f597524f105edb111f0b323ed8b02588c382c51f605a917d077b9270434c450579a62ae15663872d8962a49ca27e302a985b82bd8b3bc5941736053f47cdb2e455c47da90e519f30ee487298760d815f433c4fce517b055a1ec3b06072d736758719d69565584f9)
(pk 7 9 0x34c21e8f8578ef60d7b0db30e1ca10b0c3b4e6da3edf835af49f21b61bf674ef665655853f0698b12b434c604830d303520df718750d6112331c072638890c70df98e558558af34cb139465c60c34cad3248141a64495a5882ad871830d32b4c90d30d3156c393f2c5ad3c549))
(br 166
(pk 6 9 0x42c2fd7b1731760af50d7b39452465d7d3021612bc5841aace9975f5495ec2e6be98b1a55955734c18e34dbf0af2e631634a0e574d9d584d359587)
(pk 7 11 0x1120d30b1395693542c451c245496e561047d7b069af6c3a8651c0fa2259d15a1232bc674bc8ce848cb13547d34cef08906383886a872224224af34e052c4e55257d0598bd8cc85c86a8ee9727790b5e55734d4705ed232bc1f40fabd86db0e6a9a60b12b434cd08890c71610913541649b34cb1674e552565)))))))))
(br 188
(br 182
(br 164
(br 86
(pk 6 8 0x10a19a34cb11750ef3342ec5d4db1531a67890215f1fc66b425486782fa4d9621533d43acb134cf10ff28a2942a619e4194aac817cff14a13669852d6533cb139479)
(br 186
(pk 5 7 0x97836c589ea0759025e8c9962b4aa610b69455c64d532f559)
(br 206
(pk 6 9 0x19a0a9073a96409fe334bd0d91521ca3343347d2c4564335531561231fc6c8a931c364196b79533ac810cd0d9564f12f485)
(pk 7 11 0x6c851454c678da589ca0cb204204d90db1b2de839c549d61e26782bc813646d0b1394bd14508d3945488e8234f133c33ce52c41593c454ceb43c3ac3acd922c2bc57ceb057ab278b4a098b02588d9394bd214334204bd0978cd2a403d2040cd52cff6ccd915f057d4b3fdb32a4bd68415f2a62a4cb3ac32ccd0b2abe7296219a1652a6759020578b79d64097a0eb31c25eb79b254b4215f59433c48d811b419aa58758cd0cd31d5f684b1215b1))))
(br 162
(br 169
(pk 7 10 0x43ce68df86990f77d9355c6f418273a5ecb8356c9aae2ae1ce7d5936f5770d8b26326d58795771c53ae6cd9355d710c5aae073a5ed9b2eb280b299a58b62388528738e51b42a4728549d6669820e5102b287a5bd1027a837a7a90254819660b3a1cab285883acb16f4f51e433c15234cf536c692b57d)
(pk 7 11 0xf2b665cb26de8d215a0e777c30599215a50c1060bd25c8304d8b2634b0e1b219339d71066b3abea9619a172568c58304f964da10b906d97610b675e975db30d8873b1e1720d2569b64d85c864cdb2b48161c19e69479b661822e42b43cc679822e8588c13e5935f43345c836ca3162ce80ee7f9ca0d0aee1e636ca364c3263cd776c4b90570cd0f21e6699ea3495a1fe1c479823c69039db355c23d7734ccf0bb26cc152d65))
(br 165
(br 172
(br 206
(pk 6 9 0xa98394bd2142ca1e2386fcb7a3c95a0a995a608428629026c860870ccf06d9d62fe64cff6f4ad1e410a5e871439478b7a3c95a14c1217d55c5bccbaa61821fe1cac981a5bd3343957d2ec33ebe8e796f54d975dc83)
(br 226
(pk 6 9 0x19a6a45fd93019af09bd68c39da15fd1f10f37a34a5ed8b05eb7a39448c2fea9bce0e56f46d439d0f195bf26c366de854dbd5c45dc2a6e18699ce3298267b263662fadf95365d57)
(pk 7 11 0x1e4d291f0d2b2eb285dd93067ce75fd1f1775940bac996f1b332e067b66f0b6aa98396de9a57857d55c10a34867ce747c1ce2145cb6aab8759770bd39c64c8fb520738529361c90a1ce2ee2ae73b3e2ee5942155764c690f50d21ca3683d4ef0abb3e738ba3cb6af082b4790790ab0391d4cd2e5a5804c1)))
(br 178
(br 216
(pk 6 10 0x1821b6304eb0569627a8234ff07f97ab887f8c5204d90335996842ec204d30d30f40ef3fcb13348a879b42568569825c823c60afa00f4ad6f57d3d45f430e6db7a18230e20c28cc13bccd3fc69)
(pk 7 11 0x33436c7f9ab05cb321ea2ee684b96959764c19af482aeda97d64da10dab4217af4b4a0392e43c83f219af4972428fc9e91e4296643ac2e8d29ea0ad3cc19a42866b4ab89721a601304394a9861c1a4bd3fdb52fa1d61ce4587f8bbae26c8c397776d990699620e52c465c75867b4a628f20ff18a409b22a62fa2e21bd1e5991bd77cff5dc3343ad5365c298242f6ab85e9990bd3fc1b27f99a1760e52b4608f2beaee19a25ea983345d5f59720d9d))
(br 206
(pk 5 7 0xbd0bd48ccf19a0739525e8ba10a19a4f842a46608cb96f1b64bc2f4788e554c83)
(br 216
(pk 6 9 0x7785e9ce6083148d0f12b42a6073afa548e2de97a0f21d62a64297b009021a61812b4c50f103d1a31dd5f078a46429720ff57c5dc6ad5f6cc2152f2a5a1)
(pk 7 11 0xe523e35a19919abf8738de97abe9621de3ac0a96f4bd39d7117d017a738d2f08eb8d598768c2f59f085695716d417a738af83bd235fdab6b6013042142e8628da6f40f13fd7f39a6586d8659bd39c394429721bd39c692f40cb68c1ce60b860e4b6ac9aa6bf860a5e8f8bb839462ce768cd08c5b4aaf839593073b66deaa6ab861d2f1e9042972d6abe32670c326da89190afc82e4cd7a553605c5)))))
(br 161
(pk 7 10 0xc3834cbeb5ad3834e73a1e13e7597a2ea2de2deba97ac785dd9d06da46b7aa603dd6f36d232e218b34c19ac593e0cc9f26d8679e291abe0f736c39cc9ad208b63c19a42b32afaa6ab81cec5b4e63c21657d1f31eba838a5d5b36945ec21667a4678867aa61932f41b35dd932b463c15ac7b7a33ed28e499f0bd696013040f2305a56757d55d59)
(pk 7 8 0x34d930f770caf86d865c32ceb7155f07b9b619675afab78ac81b4f936c31e664c10c5b56605c5065dbf20432eb29f2d8abeab839c0e71a6152c4c10c5873866b1ed1aae3be17a16266b6ac9b8a0bd20433448c852c418254bd20e52042b4334a97a41a6738b78f7394b120c63c5bd8115739c1ce408738d21022c4597dcbf67569)))))
(br 190
(br 86
(br 84
(pk 7 11 0xd3067b661b633d430679434c433c6d8b89a6a2b863c8858c383ac7b9b6b7a864786d861c32d93515710db1235dd6f65c52c08aea9c5694805490cd04988178ceb4e55f0f523a4e427c3bccf06999a6da8aab88e8805b90d27a8d98a30cbb720ff5ddc10ef756013342dc292349fe17a136205533ad391bd1bd0d33c4814c569)
(br 210
(pk 7 12 0x1022caa28a38668e556451c3353102bcd555d591c44c4729027c85148eae21ee2ae72ab20ac9ca34228a1ca22d656c4cd114354b4852c2dd453556506aa8ab8834cf70bd14b00ab2308fa07a9a6608b899a15e2ee51cd3085a8ab8855dc52caac8c23a82967a9a608f34c61c2ca479a6a59390deab2a1b6a18e1ee6a852d592ca698fa2ca402ac9ca409720409a6b29470815141ea6787a8ab34cc10d33c406a32d5914910b564a539479)
(br 224
(pk 7 11 0x18b55c2ae6c57752c3341a66686f4f51e5775242fea98525e137abb83e5bd03dd436cc09f08f33cef1a4c1072bc2e2b26ab8754ef0bba96f0adeac83b8668fa16519a6c47d0c439414a729bd5646116f05163c356a9959714de8594e5034cf154cacb8aa4819eac9ca1d409b394cf196588523c86d86d9d642c2ec36ceb0791827a9a618219735666a3a16f784182c9b7aac82eccd06c54b68c8f594ef1a545)
(pk 7 12 0xc25c8fa073304690b910215934c6901d65e87d204b90f70679ea698d230b7a1a65947f81a4c15646d03e9721532e4ff0b9564e50a39313e40823a84bd65184b90f505d9aa34c63834ceb305bd069982368608594f534ccd1a4011a128a14532c668fa032d53514eb0a194a0fa7799a348608e51591595bc23eacaae669f20ee3bc32ceb0d33c4162a98cb9fe0cb2941dcb1514e51e471))))
(br 62
(br 106
(br 92
(pk 7 12 0x2962caa28ac9ad0f419f28a5da161716e4246d2a961536f452c47d536e53134c2bc1433dc8334c0810acb7a3987a699ce0559a60630f4f750cbb834047d6555ce542c564989a6e68c21a62bc2bcbd0a296534c342b295ecb825ce50810b60b267c9334c3cc8584b9de145594d32bc8f15410b36c296ac88f8b204b872a2b722b20e40e5cd594d339436c36cd33bccd)
(pk 7 11 0x262694810af19a7c81ee3690234898826c6506593615647b32668334638c38d37a40e76ccd332c34cf754c19734d4b0d33356551428a06f14534dcd4c4550a29a63687799a23a0e71b5310cb1de66ad22c8a58918e734c3bccd1a4b1))
(pk 7 12 0x47962a28348669312f5650d30ab91e77830e989525eb3a2863fcac832c699d61d66696219a0da1d6668d25e885815950cf70f235a72b4a6d861ceb055d59694e533419ad89a50d2aeeb488e9590cd8043cc9195ea18b28595155654b34cb958414957ca50389fe5e8a282ecff15319757ceb2f4729960bfb7a2fea2962156153754a296228a28a409ca5c9a63420b717a2a8692e42dc34ca99d65482dc479de3acb133539))
(br 94
(br 84
(pk 6 10 0xcea96182c39bd061c54c335436adb5039cb157cc17141759d5a437a9899d5243dc2a60caafa62738675970cd0653055f3ad39)
(pk 7 10 0xff19a19a50c8587206aa621c8ca1d61393ada906a8da0eb1544e4c1195310651d6668e21f20d21a50d432972b09390cd04dca1aaeac9f2286196738d26094a2ca1ca9c89ca860f701947f2e4e536d770d50f706ab7a578d22861caa58728ab95e6a972ac83c4579aa0e28a86a82e4d54558706aa862721d6388758aa32b7a9882dda53d481))
(br 102
(pk 7 11 0x16115e047aae778d20ac9cae08ca0458c614505d52cd30a28d2a9669906479aa11e0ab23d4b304f50691e20cf0e46509c9e22727282c867459394d30b70b90b94e44b3bc750650871cd514d31de388148550f51560eb1de34982e083ac690eb1947123cb1020c2e48734cdb0d31490f557cb7069b3a6d8674db18d9711f0bb8cea922bc353bc4e4eb0d309f1a4f523ca91610af8e2a48182389433ac304b09de348524eb194a5)
(pk 6 9 0x2c25c8d2850cd31d41ea3dc690f75bcb135447433c6094a1522721c43fcc1294410a90988989ee39c691ca5886a05650b6e4e7034d532c4e501a67ba620e74c4592c4d51946d)))))
(br 142
(br 162
(pk 7 10 0x5dc670bb07d214f736c174d3046855ce750c2ca7b96e428698a39161962343e9f2065b3a46aa65483e906aea529b211e1a6778a983688f1a4f702bc2ec2dcf72142ae699b2e68fa5c8de82ec1eeac95e15e349723095a6a8ab8ab8abb3abd82f646946678a182a45d34cdb0abaca2bc2eeaba8615751c6d9a621659450c28c699b6abb0e1f22e41b6bbaae172ac8ce8b2b99de2a62a66c8b295361c5bca387f84fa86a99161532c4d33accd)
(br 178
(pk 7 10 0x674334334d355c3146c4919a6c38314791f21f2d8b020cd0ad0eb33581066b02afaa61bf48c7c85d4bd3cc19a7c9b61e673aae9b833599066866b2eceaa61b20d92dcbd0eb335870d884c5b157cff0cd0bd365375ed491532ea2a6362585812ead981ce9b9b20cd6f4364668599fed99d60388f27385682b5a55d4b934d7b1992a60af63c1f456b4a162c09a60d336c0ad34cb93bccd55d47)
(br 186
(pk 7 10 0x2141ee348dc83dc7d214b935451c51c2ec75a86d48dc87b90a5c8f92f432c1b3184b934c1f4ce83e85b89b194a50f52e4d90b90d93acbd8778698d93e55750c6a43acb74dd590694b9157355590d30d33555f0b905cb4a6a815222cff2f4eb51d31)
(br 210
(pk 7 10 0x33a10a6aaae19d2042b5b951c19aab8b78ab96f674af17b0ce9aaab9a633a5bc1ee9195f55d370ab034ce770cc5aaea1ab21d62f65bd591a103fceb32c2b27b9b6408d8857cac902429b210a2ec57c3dd59364569aadf8ac8a933549)
(pk 7 9 0xff1a6152668b7834cd551d5716f06a86699e6990b5a553075a861b354c36450d156fc66aae2a639c3dc5b9b610a668428669626aad2a486683549b976335bd1975bc2b58156428615315350c79315150cb0a39de348f933561)))))
(br 206
(br 162
(br 86
(pk 7 12 0x204205a10ac98215e468d214b0c11cab9ab259433c0ab54cd33c41571dc0eefcaeede826cd3262b2834db9262a98d0850c699771dc65ab2ea9ca46833d590564f334d6503cd77564f16947906791e372668cb8a1bd22043d424ceb0eb0d336ccd0d33c5b954ca9)
(pk 7 11 0x2bc0ff65ccb54c54c3ac116a99e273808b54cf10d4cf0f134cb104d8b73ac0cf20d473bc0f92ec3ac2c8630ff2ec8b0cb06333caf3648d03eaca54c1de1a855851c6334c7d0e428616528cef23c8d2c423c28c3fc6db0e1a60ff3acc16e5532a4cd))
(br 178
(pk 7 11 0xd2dab7e1872dd3714707907d32677a967f8a3811a79b6665c15ada9996943323c8609de182182699e60796d415a40b32d2b26a59ea1613141a6348cc90a6086a96113729614b20cef23cb133455c326bd85a43fd975ecab9aaa38678eb05faae17eb4b660cd34cc3a16a9a622a6069366daaee65c39ebb82bd7760c33d976942961936cd3154c19abf866b2e9b8354b0b26d2aae0d91f4204c5051cf920432655da51931d64dcc51e4ad5d559)
(pk 7 11 0x98a9601a454b525e83648f334315813ac5c417a408cbae254a62a985252f131131034af62a4ff5a43fd6151c3fd530eb03550c0693545bcff3647d1431432dee68e714354c815643d45258106aaae9886a8c109b1d650c791430b7943394813e5592b575)))
(br 102
(br 178
(br 214
(pk 7 10 0x632c5875dc4e41a418ac09312725c9d608d058b02629d67faa61de36418ac382f58357c4bc1d6afaa625e12f2357b1873bca362c1de4e4665b160c3bc17262b62b9aee7fa960d2ac2c08d38d29310699aa10a5c8d97658b1a326ec0af606cb62cc8578ef062b32b0b163465858152d47)
(br 230
(br 192
(pk 6 9 0x7587590a6c8a591f0f90eb0d336c692c23429c8fa08b6ac1566d8b761c7647c9ca429720314eb54c1dec38d0abea59fe1722142e43487290a1c5b11b31cf64d6151cb1)
(br 93
(pk 5 7 0x3d43fcaf1310d90a33fd4b0d30c79a66da8a0d355ca5ab25c87282dc65214c1)
(br 71
(pk 6 9 0x51c64d5714769c57d53054d9755d5914b18f32ea983acd30ff3de77b26a28ab94b1390db1b251846972cb8d295357c0db52c16d4712f60ca33bc3042342ac63cdb1f4b934d8b)
(pk 7 13 0x588c58ad1c40a26c8b92344c455c0d355d534c4d528a272354564850eb0ff28a5191a6c816e3290a6081fe37a34a721ea6a91a0eb0b74c4652141de36d4b0ff15f36cfa862b7a9b8a286d8579a66a8a9821547515b16e47d2e4296698699ca1fe07d2b43fd392e42b2a59aac583282ccf52345685c83fd7b0d33e415332c8b15e21654cd3804d514b4e43bc3bcb90713e5b11f54518d97))))
(br 222
(pk 7 12 0x14b51cd33bc52cbb0bda8e011ea39167a87a91a5ca9628e0d552c391475a43323e5472c4c1055d471c408b5642508323e2097256bb2047b6a389570cb8d21de5ca961532e42aea99f298858852c104e08ea5c8a381feda9dea58d256b02d88cb9570ef52c2a652cb96040b962c36d8755c1067fa96d08568a59d60a33fcef2c539)
(br 93
(pk 4 5 0xf90ff2bc26eab8428988faa29720d2214c1)
(br 71
(pk 7 11 0x2c42e41a6a39f2d28c994b181332af8568711473e5a56d468cea8b0b0228e3645cb4adc81a6c9b722be34db518a16256852cb30db1d61d646aa6054d872ae5c8fa0ef1a4ad34e270a4302c18589de34c326354ef0b934db90778d31a42e4290b9694ad0b903d14b34c690f9104f520c43caf8234d931537)
(br 192
(pk 7 9 0x6387c85bb6a429b22722723e89887d0db23e3495a1b623e57cb315a0db3e47d214b909c89c8fa5c8b10b10692621de1de698fa5c95a31831c2dc853640ef1a4ff2c40b14e44c4ad1d436c3e5472c24e47d03ad5f2cc394ad0f91f4852e40b)
(pk 7 12 0xff0d311a5c9de6282ae34cb91d42e48d3d40825c95a09895a6a81aa468fa314d90d53042b44dc15e0af514d33e4d52723e825eb9b729886281d4d33e40699aaa28fa34b625c87c9391733fc19e36d5707c8fa1ca578599ea699720f951454c5ec7ca8b0a852d771534c4ad08d034d735148314b14b6cc2c5451f43e5313d4d518d97)))))))
(br 230
(pk 7 10 0xb13c47783c57b1de1dea1863c326c7976b9a161b336d575c41de394a30cb95eb982c4710b12b432ca586d91e6a9a631e1cf63db90858c9b4acc86cd573b215e479a6b8ac2a38a1865c27c6db0ed9aae0ad18275861d5742c69c31e65aae69b7214a1e2ab88587c87fae6cb9960cb0c12a5973d57154c29242cb30cf50c2167786a99e1fe42ccb73c06a8b2788e22b467c6a87c836cef3547d0692b4b934c54c2b4ef0b70692b4f530559)
(pk 6 9 0x4f8d5193585472b206d9a60699e2e2a8eab80e42dc85305593d413ebb82bd771843bc2e6bd8ef63c1733bc691f2a3ac219e1627297354c3c42f6c58e517b584350852e41d60d21a94a2e4c1565b5)))
(br 94
(br 178
(br 214
(pk 7 10 0x1722721a42726c89b18a5cb162962a61a41a4b100e4e51f426c5b90a5cb66c089c84e45b9026c8691472721874e54b14b0b70d42dc7d394b9072962c09fe06c54b15f4e4811b4f5075863b0eaf85b86a897302bda8e0d2394314eb54d31)
(br 230
(pk 7 10 0x9c8690c70579cea59722721a42723e89c98a2ea136429ce5c9d61bd172a586da727a85c80e2729627f83484e426c691f4d90c50b71471bf54c7f1f4b93ad810a3aea2ae32ea58b097513755c39d4b6ccc506f5750c53ad470918f355d4b5ed5915f05d87583b98ec3abea48ab85686d97275a8e1971a47281a472b0ec989c86c58757ceb03e5b157d5754d31)
(pk 7 10 0x159364811390610ff364d51f43e43d4355312041b2ba8918f93547d0f942c3ac0fe75854ceb43c810d52b21fe2eaac9026c86a8b13e4c51b41a40d218e5c8c26d87c82bcb9184d50989f207a1472dc7d2e4e52b40bb64c5c95a1ee11507bb2e4595e5c8a38bdab26c9aa06936436c55cd92e43fc8583d46d314814e48d)))
(br 214
(pk 6 8 0x18308b0629e275a8e06ccc528675a8eb08d485cb021e29885d923187272e1a86af843d4309cabec08af9ea0605396a55f3fd53)
(pk 7 12 0x4c41e23e9d6a383e53155c21e18a58a726e55317b051ce75ec7d0364d551c1f41f5b52a6a187c98a36850db3063d9350d530b90bb354f92b55915f18f0c5605530812927a857c5bd47584a49fe1a918135258abe98850c50d531473fd616e426c075a8ebd9e626e51d8339c7c95307ba8619743c3c42ecde8d21d65cc32738a19f21d650d536cc05d9ceafa6e1aa1760bb354cb90a328ad50cc1565cd)))
(br 214
(pk 7 11 0x355314bc0ff1e2758664b75ed3151c0eb664332d999f0f10d2181694b93ad474c55f069939605530691472e41a42be9c94b28e5cb160a59473147907d1625cb020e51e430469147024ce54e54b077a96bb9720710f272b027f85c8698d208134c14b605bf69429287aea3c8698c508788b52c791993046d3d43542eac582e4eb07c886c5af6a3863ccba72172c086a8e50cb1720e522a69b7e468c561d534c565)
(br 178
(br 60
(pk 7 12 0x28a0a384b87e8f8ee33cb908b0b918e03d6cca290267818a2e8430629029cb66246a581fd9351cab3d430451c7f8b73142345b9a67584d8d291e06926c468d291ec98a98eb0810a9aeac99ea629b63266845155904d8b711aa28a288d684172699628f87597b0b9a8a85875869d7f23e5c89c867a96a29a63b8468dca3e3ac54c2dc5cd7b5153132ce5)
(pk 7 10 0x7a832647a8a729020d30c7176c982ec811b4d50514a333c3ac0ab23cf56d43ac87871514d3304691371ea0e554d313e418151cd30378cf3bc0baa581a4b8876a39a6478a585b9ee2ec2e2479591a52b2a58c99534c4d335403b87a7046934cc105bb720ba8b70c5c117424c2dc2ea699563e89880ab1854734c930f481394b9))
(br 162
(br 172
(pk 7 9 0x2bc610679de196759820a9956698704a50cf136468bb8bba9263c77196728c98c988f8ba38857850c4129447c5d75464c6930479064d7755c2eec9864d7719342d9f5cc0311168f9e246839ea1885aae1bf52c3055764db9694b9)
(pk 7 12 0x1aa060972c99de1771aa7a833c589a6608d08588570cb1a646b722e4e551c65c3d42c43cca58db1aa34aaec3832ceb031c6594a7281a62f87e0a4729623c8a1847c47cb93c4a59a60a599e1b364ccb395572341e6126759821a678952dc855cc99ea11f3c479047cd33c50b034cf15cd435c553))
(pk 6 8 0x13151c0693553155c6e5530e1a862ac1a6308d20e52e4172559e20f230451cb96d50b0ab84dd8f22da31b31965259354c3540d2e1a8619350d533e559))))))))))
(br 48
(br 152
(br 106
(pk 7 10 0x1535959d244b884690237a674a1817ec5840b26be846b3aa98d2173372a69750594b73343354d5c43344aafa2fa314810a68335a567565244f90af14314d3dcf316519a15a534a99ee558594534f924447c739230489ce5b854d6517547452c39d535f42ca7c8725a55c41715cda56e54d24c7d1650399ce2a6e68ad5f48e8be81f5a55946957117d165695b95348134cb9)
(br 105
(pk 6 10 0x2ea5f418a7892323459454cf1073936628a988fa9a5c847cb28ad2e466afa2ca9195610b0f12acad0a985d5345d49c85b4690e71d517d694f33e54d1f43947995a5c9261435f42cab6943068d6557d4d2e4b7)
(pk 7 9 0x1d6078a86e6aea3628e87885c9d6a68b2877956638b885b426c8127c628f2054d7d5fd5f07587f952b998a7381ccb70af95326cbd0c0a9a0f957c3e440a5eb694a729960a51562dccb0af05254d09f52d2326c5244d822c8529a5c9467783f82e543047b1ea98ba0730736fc1cd6560cb73accd)))
(br 98
(br 166
(br 142
(pk 7 10 0xf9674196a99150dca2a6a83723ca2ab0ad22d239a34e1723fd6d6942a68a82945b3345fc11652b4a1ba66b92da9b239a32e28640a286f79e95cda56d5b95c41923e48ab9a0ff3647c83e58b5b41f2b6b3ae887c91558581)
(pk 7 9 0x29462c8f5c41f2479816741d4b88d90c09f2b4ac20ea364b485b81b24da7e34cdb3e56d0bb9b22ca1b2bbac20b96042c2468bb8bbac25b9b26d85c96908aac25b8b88db62c34ab08364a554d8139ceb0eb075ae673873bd606cb4a7596e09f2a42bcb90cb08d3acd9334ff))
(pk 7 12 0x39cbd54c1d60cd3e464a3ace89faea2e21de9791d0b91b223e364f906d9b27591d50c2161d6a1abe042cb9725a510b6640eb2e5c92f44bc455b13326cae29fadab083666db160db48d370cba3a32e66875827ccd0ff28cdb6042f434c1b36f58136d8b4e5531b10db06dada69aae0eb19ae683647c99ab6ac29f82c26d99a0ab3343d0669de458de82b4db34d390c09fe674b687392322c1b64699a6c8c952d65))
(br 143
(pk 7 10 0xdb5241726da9a6985f46db1619634c31cdb6cc32c1b67ca9acf827cf1028d4d36cf926d6d036c69972a59ea1ca594af94d16518357c394658df8c0aca6dadaa59fe0f155c394365710beb4665819ac7b3a1d12e26cadab0a5e17358435543152073b4a5c84f83cdbf5c56d3654d0cd0cd52415a8581ca409b6b680fa1b6569ca3350b6e4b959545)
(br 161
(br 162
(pk 6 9 0x29a6cac229a55c534e502bd4d584569aa01aa3eb4ab0a9a0f34bd6d364b909f9462e22dceb13f08f1122e29f9461610b95c4d9153524eb36ccd)
(pk 7 10 0x2c214634d7d0db14934d4d0ab0890339b27c9b61e22bc42c29a5c9b6cf9deb682e4e729217109f744d903345eac24fa92b68b08335490bd62d7d54c1b2b084f823d772dccd05cd775c41ce19a4fb5637236ac1aeeb083cd7103cae2e8852aeeb6972a69d606c972b6863cd38afbd2b78759230c919aceafaa486a8eb05ca2a698da8ab9495f43bc2348f674cd5851d))
(br 197
(br 44
(pk 7 12 0xa511d14a63833aa69715a47c99a1b62945346aa3a0db2accd2e42947f88e8a51526382d2deada1a61a66aa3a063ac2534db0f73541aa8e9a63e9721a65f434cf932493054a7e1ba7586a86aa3a06a8fae6a9a5c9ce0cd11d324f90bf06a864b3ab2b32165665715ec1d657ccd019a97acad283ada557d4d097897a7ee48775656656d584d9)
(br 53
(pk 7 10 0xd5123334690699aa13e668796ad4d0db18e1b66686d8c709f3354d063b5613e66ad2548b89530d30a517e16d5c4cd6ad4d0bd0bd17418c34ce75ed650ff16d2945f8595b327e27e5b4ff2f42462949b0eb17e4699ab09b20d92a4374a510b31c18e6d8605650bf534d93fc37436cbd3d5390569361de478698ef4741b24d8ef3fcc9)
(br 62
(br 162
(pk 5 7 0x734ef079ae26c8534d92161463acef36c08d28cdb3340ab4bc799de14d5849ca161b209f6e4db2a4c7)
(pk 7 11 0x1811816e434c334890cd35411266866992ceb32a586c9653020739a6dc857cdb1cecca2a392f38b6b261a61ab332b6ae29fac20d95941cd5d4d93fd3906e88e9aab49390ff0a522cd90d90d30549ee34cf9474c91710c73bc6945c5b12d239a585b94741ce6984586d902102549b2759722e62f62e6b6b6a604156698699b67c85499d10b1a6b0b721a624618e5590a1a612334c632bd693354d))
(br 155
(pk 1 1 0x153)
(pk 7 10 0x594bb852d657043345a54d0474d35940b2a3a499a6da95aaf8b28aba9a1b6318918d58648d952cf357c11d57c48c5855f5954b034aafacaf48bbad2a69a6b681526ca3a0f234c5495a15e0ad34c528d9474c909f19f5b42a66dabe064aca16552d4d48cef0db1566999a328be8a6ae22ca0d9534a95b416d52d7115703348b08b0a4b952d653bc05cafa139595236fc67da752ca99a61721a69f85caca4e4165695610d90ad2e4474c96054d57dcd)))))
(br 206
(br 71
(pk 7 11 0x48c594eb0a9aca8e9a605b9ca568c916f0dcaeeb48a2aca669de17734c0c93ccaf3bd61027cad31c5d436cad3243ac1b669b3e66ada17734c474648cd11d19232666bca7781d6b0aca25e0cd192ccacaa583ccd908159545019a649b2a58bbaaea6adaf58b78a986c87799aa2aca28a12a77ac2e68a98bb83ada35143ad612dd37)
(br 53
(pk 7 12 0xd28c72a6758594eb06c879b7e0d936d653ac81091a9a25ea5863c7aaca1b63c5834fc9b5b45ccbe8ab8c7ae6a6833549095365652a6a283cc42d530f32fa2cac1885aa6f78648a9864ac2e68b08c916e6e8698cd2ac60ca998ee39362161de918e72bc2dc13ebe8699b6638638d906caca5e90275a3a16e1566686c82acad1b66383754d15a6485b8f57647906c9aa1d62bc5846a9b25e9ce0b71e46c86c8be9d61b2668d215a334c960577)
(br 142
(pk 6 8 0x73996408a696e292302a69b2063922a68d93541f2b081b610a6eadadf8758ab079a2a4096ea497a0a9534534698ef1541dea48c09b5535a513f5d4c9)
(pk 7 11 0x1233c54d0f112f6054b12f3061a6c7a7e4d83241b6859a6a6b3e0a69f2beaee054afac0839d490cca7e102a4adab283cd6d0c7a92365a50f13bd4d3ac296b29ea0469124086909f1b61b9364812a42b4302a995210b2b454afa6389f842d535f428c2decbaa66d99a2ee0cd1b2b0a9a1b235428c5cd3f335652dd45))))
(pk 6 8 0x51467d5f17d33e064aca56a3a698362b2a3a2eabe8af975066a8ab28baafae68ba8a2afa1d6b2a6ecb8a49991c50f96c4cd33e1836c46c54b02dcc96c5494756d)))))))
(br 62
(br 50
(br 152
(br 182
(pk 6 11 0xa49d628652c0f13243c52334d496b439435abb847ca4b4e48d5f0c9594d310ad881a6d6a92ba86686ddb10d6abec09a610a1573bc34ce76d410b02b621a369d817241e2356c099218e16e75827cc93c4cd5254d)
(br 230
(br 185
(pk 5 7 0xe72a6a682966982dcd339d4d5c41a6a6aea3260d51a6a4aea06aaf634d4968565)
(pk 7 13 0x3353957c535712ea0d9abebe86cd575d418e19a75abe2a61aa5f55f34d6552457c3acafafa1aa1b355c54d81535710e715f34c2a6a49d614d14d354ef0dfaa675857ca99367c8668489aaa485b8e709b34d3922c534ab86e57d54cf3594594c08ab8b7acaa4aeacb854ceaabe0d34e57d0d50e7535712ea2a63542154d14d32435430269a9a7c854c3cd5f34d395958b))
(br 218
(pk 7 10 0xa4aea1533542ac55cef4e4cd031c850d31493bccd0b70b73bd3959450c3acb2a92bab5a2ea8e8b497509caa6bf80c91b5495d43625a55306987799a58a926ab821495d429266a7254afa0cd20565db9051b165d5f90e707599aa4864aea0ab9a639dc95c4a90cd069aea05b9165c8eb335653154d)
(pk 6 11 0xabaea0eb1b42a62ae77a72354cd0a99aa2927595ab2b7a060dc32b450c34d3957d751753161a69c85b87c9aa1394fcef1453accd595ad0a4aea0f51b1595530cd524d51490c919a6a82dccd3acad5f5c1))))
(br 197
(br 176
(pk 7 10 0x54dab6cdcd5947e4755b35341d62a6528a29bae6aea5f41b2b685cafa1e95b452d7d0a19721435f457c64d717956d7251f1751775b56f1b30a1baa6054d2ea1432e434d395f41435f457de57256d6adb10bdaca37e37eb89655b599)
(br 182
(pk 5 7 0x1991995c4b2a8a0a28698db335e960437ec083357d1577a5b55a54d)
(br 230
(pk 7 9 0x1fe5f436206d90ad8ae20d59a69caeaa9a8a0db02a4b9514d36045d452c475815c42eaa2aaedc855cd34e54d064da152c55ca2834d81534f9145157066972a59aa0b95157506a9163241a6c09f2a6b7206298e6c88585c9e63d4d34e565)
(pk 7 10 0x3e57d17d12f5d553514332a58d517d2d2ba86c8778d933419a6982f67f97a6cb5a9caca1ea5f41b95d4b8aa6a28a29991f22a61a16e435a66b32a59aa28aba8514d30d309f3bccd4e5650a59392e4ba8df8bdbca5d56909cabe5d4b8836cff0af3ad692a422a15e66ad25d411666975594c5535b5))))
(br 161
(pk 7 11 0x2c22c2be8a496153431eb88a48b0b1ebe99a0d97442c25e8d316f0bd585e95241dea4a9a0f1324665b10d38758699b6b091ebe8d88d6ad215636d4953452448cf10cca7eb093666ada192454192b7b621aabe8b896d5340b9454d305ea9275ac28e816f3dcf916d364b917d0b95843e54d0bab1ea99a615621627c5b4ab5f45b8524b8aa6534db33545)
(br 143
(pk 7 10 0x36d4934c28c1cabe99629a2acd3028c28d4d4fcf936d6d14b3d46b43cc6d2be5345f4073ae20d939db1585c91a31b160d495b54b3fc5dcb0866aca0ba9a6b29615ec53415256b9a29ab0a1614b2caa48b88d9b7e595995b545)
(br 98
(pk 7 11 0x9c86c439db53cab880ba69abe1b36d4366dabcab8a7eb68604db09199a9c8382d9848b9a9c823cdb3ac8eaa60d99b6474b6aae0f90d9bcaccadab0a7e35a1d6382b996d6f42c24e4b91b266a96b287f91d18105cb92daac20db3340f15c5c90db0ba5c8d6ad2c0ada23a2a6c088e833577595b5036b020b9725b5585d317130223ada85c8b2b620eb6fd815842c266826da36056d7954d)
(pk 6 10 0x47557075b1ea981b666a8a5dd6517d57c514b285f5810d1aca1fea9a8a2becfa92cb8a28cf864a3aa48335490cd2c452ca28246bb95f6b43347facaa495ad886b5495d56d))))))
(br 110
(br 162
(pk 7 10 0xcd6745d47c8698f92e230232c63afa8eaae2f62162bd730e750c294286a48b71f28eaee3aa19a365cd036ccd3e42dcd950d71584334334a18c79b36a42c4669f2d5852819652b6ab8836ccd1e96742dc66a867c8c78a58c7ae6df83cca50af2a51f6a56d0d90af21633463b162da2ee5fd81675575346ac5f5972161261a636ccd0879a642cc762c63c2accd50d53)
(br 142
(pk 7 9 0xb68b78d2afa10ab6836d771a60eb65d535a59d06fcb8b325f58b064a9622a22ab6a92ce82bcd305ea9275a86b086a82d213ec598e548658b898e1a6325611691926a8aaea86d47f431ca96a58b5d41b218136ab6b3a2ae3658b31c324d56954d)
(pk 7 11 0x14d0a318e16e122559a6c08918b70b732c4fc6587c9a6558c75b42ea286ceaa61b31bf52d8b06cba217a17aa485e8b73656d04f9b20b7314e71cd430c781cd436cd7515f0bd50d7d54d610c518b6cc16254afa0b11a55247909f3656118b0d969481057d5336c2a654854b164f98ea69d60dc869ba2a99495d4f5)))
(br 155
(pk 6 11 0x17117154c5dc3fc3645cccd04fda33346cb3ad2a8a1d62ca6697d17d06c89f99aa2aca27e72b3ab096e1a55843dc23a7b9b21f231c2a68e9ee17727e7c99a6d866852c36d53174d93ad653140334b3594ff3ad7b)
(br 185
(br 142
(pk 7 11 0xd53cc1921b416e559223182ca5ca8a0d56743bd8b0c554d4d36cf7042ac20549fe54cbd32c54ca68b687fa9a5498a7586285b97242cbb829a684c519239b021aa06a922739723254b0b117227e4587398a8a8b8839d8b534a28535b532ea9952698b885d4b954ca482054b2ea08b52ca2b3ab28698734515b55c434c5c5cd6e434da92e4514b68355a53259d0c91a95b5430daae260435452cff694c5534d9)
(br 220
(br 166
(br 152
(pk 5 7 0x3e4739a654dcd0d30d339c3fc39ac0b2ea9ae20c969473842d9d54d65)
(br 127
(pk 6 9 0x17532e01b273a96d298a1a562d7b5841d6548ea8ceb7a788d68af057b3a9f99ab48648d906c96e4283246cb7ea580db3659d2341c4ef33565)
(pk 7 10 0x6d5690ef59434ab0b022a62a67346cd6174c1dee98d2b3a50d77093022cb9364f32a60933bc9f9b6c59d63025c45c5b533a10f734da862dcd6044bd7154c3643643ea7a4b923ed2b6a19a9caca19a16e0f331e5792a2862dca5364366c08da83526d54339d4b5c413f74d431bf6a40e734d1f06db661b234d8f50db5694b958545)))
(pk 7 10 0x98aa60db335610d9aa618f33561054aa61b307faa6cb961734cd5c54514909fac2978a48859431cd6cd450a19d63fcbd54d750d316f1a12c25c8de9ea37a1d6739fea581396fd9d0d59de18b33a779fed6a96bb8366d89aa1fede8d3b5a06499ad6885b3aa9a621b20e54e434a98898b5a5c95a1de1f20d52c2ee972364db13933a1a63ad312dccd51565))
(br 64
(br 166
(pk 7 9 0x2da14a3c5b51f24e41526982e2a59726a87c8549e62c20c6799720cb2345b94a6cb5211f15e7983c4af0f71e2319aa9887782dca9364063b3ab48d96fcf13fc1e669834c1cda92e41b69fad2628628df8b71fecb87894b4fc079a2a468ce2dca5364eb)
(pk 7 13 0x27e51418a6ca9618a13f3d4d94e56516912f169149745535d40d3097b32a5b6ac58a9a62262332a58cca8ace8665454fc5141a6a4b4a28ab78c999d292a5b5ab295a1491614bc272c5aa6ba8988395314e43644e4c552d652f41b160c18f1bc63ce55bca5ac20d8b06a5b5a978d887585c9ce192368a585b9ce6cac2b88ce86fd9d3fc0d32e4f91b2a2823e3ac7fb26cca960eb6c5495956d))
(br 207
(br 166
(br 180
(pk 5 6 0x5593e648598b088934cdb02c2d99726d9d61d618a24cf10758fe0854fc73334ff)
(br 182
(pk 7 10 0x97875b6a296c18759ce18a528695610ff6a4524d4a2a2c2c18788335a9515d72343aca28324f30c919a6d98e192524f11c9075d716a54b3fdab1b506a5b54bdad0b89a96d479c6d5e90529b233485725a71973922e22c2e4a3ed9afe0db3343161ce2351f5c433451436ccd604f97a436c7f85d0ff47c6954317134e98b921b63fc2e8215ad0d363c7a4c7b4a2961e6a2ae28f8215ad18363d436a4b9)
(pk 5 8 0x3d2a2b665cb021456d5710c78316b89726d9d619a216286d3834d4363da95140cd364c53fd61)))
(pk 5 6 0x36ac18d8ae21315d5691451456742967983ccd939d715852f))
(br 233
(br 12
(pk 7 11 0x2ae54c54cb8a8a14552c34c2dce51e41a6a2a7eb28ba96914b28a296514791454fd656742ae1fea9aea21652c21549594bd07f854cdb1feb8a8a1b13bae08a2939292e68758ff2965159d1451fe31869a7eb299a09f9b60d99a64984fcf936cb90d30d92947351454c19279b2e16e42c799a60b918a78847da134ce74c42a63647306856924cf10b8ac21a16d56906d57136431ea9916d4972758d486499d314b28d485d5a9315533fd4d)
(br 25
(br 166
(pk 6 9 0x739b21ee6d97213f36ccd5143343dd970c09e273a620db0ab314e706dac29f9fe1521620a324c739721ce31eb0877aeeb498a1fe16ec0846a7e668c097114b292b2850c690d29fe1d56a58f5c561364eb)
(pk 7 9 0x2c23822c29faca3062924e5530eb09ca96c5aca2a60ff54c4fd615c46844c4685b36c45853f594cd73413954c55c4e5532b5750ccb2e2966a863d9914b685391152721ca568cd6c44e42927595abaacade8b08c189caa6ba8b4b4213154c65cbba9610b32c3fc3fd3f335455959d))
(pk 7 11 0x2c23824fd650ab09cb1613962c8d27eb28a983fd5313f585711a1046b66d88d0a7eb299ae6855c63d535d42a69186d8a49fe9facade8b08a998f5d45a5a10a292362c36c664ff4fd656743522940b90beb8b521a67c9b6a28698699e69886686c9e61770d30eab289f2e4db3ac1aa152628ea1614fccd3fd4d)))
(br 184
(pk 6 8 0x4fc6c4b0a9617218b36c7f8a98ff6b4cd51452c3fcb2b62165334334f90a52864fcd95856d050dcd6945fdb50669b67c8c5ad20ef334584af0d336414a6c8918a28ab36ccd50c3fd1f6a54d)
(pk 7 11 0xa98a4ada1722ac65c7f8c61b252a9a16948c2a6b4b5ab285a43656d0ab0d9295815343169c8c5ad22d2d6acaf4819a9caca1fe0f1525bd0ff1e266ada1521aa7883c55329ad4898a72baba23483fd6d05959d3fccd0ef354699622461e62949195e29a09f99a55adad986d8d35dcf9)))))))
(br 230
(br 176
(br 142
(pk 5 8 0x6745c88a8f20d305b9221ee58b3a6a8c91541ce36cbd0e735485)
(br 162
(pk 6 8 0xb6ade19aa185c8799b21b21b67c99ab8816e699aa0f92e56d16d0b70d91573e4db6045246c8f94fccd5942bc6a437269af61b334cd4a965c833abd8b8a86dc86adb30e72daa58528b750da93654d)
(br 127
(pk 6 9 0xbe84fd7b5345345257d57c5d4535a516527ebd8a689cafaafb161535249f872839466a9229239d4b57d7d0af89fae2d2a9ad48d28d596f16f47d490cd0d93143cc9194a0b918a499cea58c98d29937946ad8b4fd6d)
(pk 7 10 0x696cc6c8a19f21ca4bd9f14315f0d952d810d307c88fb4ab29b69f9363021a6be8c0aca09f1ceb69654fc1e639cd31a90a9b028a98aa686fd8b0c5ada9f863c6cd715b5431b327eb28b2869543302c786a51505c5a927dbf181595b3534d915317d57c594102bf8e557c3943654d50d6d524eb))))
(br 178
(br 164
(pk 7 11 0x54d150a58d1adee8b4ace8a9854cd368c0d3354b10a9869ba6cb99a5986689f9aa1ce52cd347c3641b68a99a0f33fc5f49b05b9a613679ba219a8a8c98b7b8265c4fd7b684d56754503cb825342041fe58b821020c96949b47db15b41aa7f8354b70c764c1de6a99ac186d5cf0d198e27ed9b4e1a60bd6d4204d51ddb157c3fc5b99316d077b3a5b53f60d6f0d354d31)
(br 156
(pk 6 8 0x31c0b728cef3342c45c8c705890231c9b10b2bcd30d907970434c6c9c10e515334cba8499b2cea8abf828c8b05598e7282f4f30f518a639b22a62be3cd5706c9e6126a9a8a0ad24c10f335532acf534d8b)
(br 220
(pk 7 11 0x75856842d450d354cd529a4583fd533cc55ca9834c6a8e2e38ab9536ccf9034d533ccc90c0a9abf8604988799811757041e629ac097285a8aab898834c8b5341aa879f213134c368cd325530cd1a60f30cd515a13540ef34c8b53428ad099d0d30930d33cc8b534d952d8b)
(pk 6 8 0xa583cd7b5142f6d082f6ce873b16d0a8a6a8ea8e9b4a0a59a61d552ca362da10b90e9972a2b02a68d69b30f33245356d09899a34a62cd50b91b11a5455c45b4172a2a9ac08b78ab97f33aa281d334cb9515817a4f9))))
(br 182
(br 166
(pk 7 12 0x73a3e55da50b906cd1f1dd456045c428af4b027c83246d34a0f13643fc1e67f9b24086d46d4a51726c90a34e1fe1b21b2408dadab7a1922e4428ab943365a55c470cbeb02e4852db31a560cc08a58a59fe8f81365ba8aa1b5219631e162be9a60f11fe1748102dc8eba22888a8a182dc511ddd1204a536436ad887f91d6ac47d7f32549)
(pk 6 10 0x14b0324cd57c16266848cde866b92a1b6abea922fa1d63955f28a19a0cd0dad6831c777455f5240b16b55f2e24287393f2ae1f2a2857dad524716c457d75))
(br 184
(pk 6 9 0x50c6a80aaa99aabe817ad5a86ba8858c58be8cd6a442c18e3ac9f65cb90354d30cb335b13e5535141aa798e711f5fc34c7583fcdb2a4a587f854a8a788c583ad7f65d8154d4d)
(pk 7 11 0x18b0d93ac19f7a58b0eab1698972a6abe0334eb525430eb1de2fe338368e5069962669aa069baa988eb5343943bccd0d319a98a72afafa01d1355b34c54d55c0a92f5430ff0c099298a9a1fe1a618e2fa69b2e98a72af81d67fb521a619634c0a6b66d5b165cb52a28658c59a61a67a8ff4e419263dab0d550d4954d75)))))
(br 245
(br 176
(br 142
(pk 4 7 0x16d29a29a192a5b3a02bcb93cc739a63ad43)
(br 162
(pk 7 9 0x6db323e56518f0d51b20d90db3e53f33565674334294d903ccd947cd585c86ca3e50db55c40b7162ce9f217213f2e5b50b947c13666b3accacab6819aa19f23661ce1713656d52c0b9365b30e70799b2d98eb5c5436a54d)
(br 127
(pk 6 11 0x23ed4afa16567479ada1395f41720d95c4c524d6d39d4b068d650b2b6659ada9f847c18a75863a3e5c8334c517b08123eb6b62366d28bb864adace9b2e488f99d5a40d298a6c9d61a5364e76a54d)
(pk 7 10 0xd350c50d9f0db7bc6746757d0d353581017450cdb6a5b305596629a6582e29fa166981a6a1869a7e7c9b6cf83254b0c71a69f936b6834d7d0ccbca15f366ccacab686cd6d01e52cdb36656d5953f19d0af5f40db4fcb914b39c5c4d95b54302159f34a73873b5215332d6918106d34a40863db51435b5711b731e102d28e982056d50d716a4d9534eb))))
(br 182
(br 166
(br 180
(pk 4 5 0x7f9b60a1b6675b7e17d36d57)
(br 212
(pk 6 10 0xc917d0cd3fd8352c0f74bc7f8f336452ce747c19abe8668d99b2a2a861ce196306ce8c1a3ea58668365b3515436943643fd4b0c1a968f8a5875afa12f2054550d71)
(pk 7 9 0xb91b32caa2816552cff6c460c47cff1bb2f65954569447c63836d4b28c23a595a5066b6214a1a673b4aa5972daae20cf9a6738595a50a1b4aa2ae234a2aebe867d57515813e41e2366abc0a2aed28ab9d113163c32452c6d2aebeb021d61d623e6c873a7e7f88f9435f40aa5c839cd91b330259bca50cf15c5c9)))
(pk 7 10 0x214ba9661d62ea73a861ce1e6afaae15f6c46486297d066afaceb32a58332d99660e76655704085c90ad888f88f9121e619a2e45890ad88758ff16f68c324f36759952d650ce9ca364ab86c4f901b63cd1f2b5b1026c89334234d96759959545))
(br 191
(pk 7 10 0x1450b4b566054d0c0a9a62857d4d47c2eab88baaca2ea272b2b5a2961656c457d9954d7d0b90a9ae2e48594c09369ca9a2be0f55f55318117d0d55d55f535a94c45d44755f0a28c0aa64d8272a989ca8a4db5a145604d0a3ab2852c595534c57d70455c37ee1a9a2eaa98a985ed453641623426ca8a9c9695959d)
(br 161
(pk 6 9 0x1755145a45c51d0ccae2a2b6a2ea1d62ea1d6b89ced589c97514d5c58f0baa3aaba62073a8ab8843d455d44e41d61aa73a62baabe23eb4823aa9aea23a39d712d2a6b522725bc54d750579ad3345f5315a59d)
(pk 7 10 0x1751572a6b28ba8af953595ad14b0b4999355532eabe854c9b0eb0c526ce70d8aa6b282a6c0b66aba9a2fa1aa7388e97d0b8aa6a6b022ea15339d4d3142eaaf8c993954cf56a43fc6a9530b4aca2a666b7a2a6be85959317d0cd5953915f5d5ad03557557c366b8aae2e23429cacaa6b6a2ea17d54d690a295338efc9a10ff17b6853903fc8b54d695959d)))))
(br 159
(pk 7 12 0x524d50b6b067585b4699e21654c4286a6ada7787880ee1a6498e62ca4c49b0f4ef7a4c90a685a4f119a77a160933c431c594cd3bd2f175316afb420f524c6745945c4f15b50b14d0b6a860f168c9357ceb63c4747c834d6d33434c5f10b069b4ea687aabec58a68c71653d431c69a3a16563d4526c2a4584cd1616fc29aa19834742dac1aca759b60a699ad18b28b4b3e0e4b3a0c7675bb6fc3a267d9d3356d60cff)
(br 192
(br 105
(pk 7 9 0x3c4b0ada262376b68e9ac22c21f21f2d6adac5a9a14d48c3cc479920af42c918e0b1e23aaf926ab87982bdbf11d161534475bf57c930cea9a1bf2be49b562c20f557d8b5952352c48c5947058f2ac704a684c4cea9a4d83e4c51628e9260afa9a9891d32553)
(pk 6 9 0x18e9193616e518628b0abe16e669d60b92f42f57d0eb17a658858639562dccd3942960eb5944e5b554c52c705535fcc5075ac219ad68a4a3a2c2a6abe16e3822dceb05b8de324f35b4d9))
(br 71
(br 247
(pk 7 9 0x8e9e6a4866862cd31d6b283fdd30eb60c05b73d3168d4957c3266d834c9896d6ad2355c246c5866b1e474534b085f5ab1150d34e56562d5f54c47431ecf8abb3a1771d6a4b462aec5a621b21ee16d534ef48c34cf32bd43)
(br 214
(pk 7 10 0xb297534c23aaf85954523a6995ae08a28ba9fd4c45148ea92a18a98bb8bbade7783dd6f0a9a62b4a86ce847ca99a62a6a184e48fafa29a1a640acaafb1607987b9b6bba921fe1a6668989c16c452423e6999aa6abe19a11f34d5f0d319f3354d50c23e19298b923620f32b5650b29caceb321c967457db10d319a0ff3c5b1022cef3343343bcdb2159d7054952d6d)
(br 225
(pk 6 8 0x23ab6a92246ab9531231d62461167995e29a2a62a66c8e60ef48c22cf32bc1b279898aa675ba22da6843ad6f47543)
(br 182
(pk 7 10 0xa494b14d1ab1ab6fd4b80c19a1e240a923562ca19addb32a5a4615e2ae1616656562c3fc594eb674394246bb96534d3117d079aeed5b3e0b95945a5492968eb462462ee332e8848dab17d675bf62c1236addd199745bb1bf0f4b923163ba7a5bb6fd7d67c2e43ad6f47543)
(pk 7 9 0x14d091aaefe8bab822fa5142cade8b2a3ae08be95f11d705b55242ca54c63d7734c5942eeb2a967786ecdb2de28aba898ad2a1b3a356356fe8bb87f91f57db51770c7a8a346bba86ceac21770a9ad212343d65704d3034d654746d4362fea62be8685fd2c22725a5b55355f14d1577f46ac0713357d7c5611757042d2a98d083e5b976c19a8f9bf775770579aa152648cd5f59d50d8b)))))
(br 214
(br 27
(pk 7 10 0x57c324594cd34c28a4754950c54c2ee668335655bcef16f1315a54367428ada88e9457045bc42d5367454c1e6d5818ebeb56e384e4c71b52a669b66afa62bf8356a9aea18e14d52cd314529adaae218a1b2798db0a289cabea987991f0f557d4b34d6562c0f3595491b317f0d34c5b109198e1e269a9aaf832419a6da3ea6834cc90f13354950c23e1a6325317242ac0b934c72aca56b320cd50c1b65e8369920c93bccd6c43341a4856754952d6d)
(pk 7 10 0x32c2e42e4f70c50b917cc736c2345887c98a15f29a8f8dcaca5c9a61451712daa69726c8a69490ef26c1e2698db0ef26d6d0b6a920f35b4af06db160cd3bc534b29b6b6a967f87887b8a98a4ad278826cef334d516d2ca7285958b0cd1e2a48b6a9609cabeb2aa669a620f75bc34d4b47463))
(br 60
(pk 7 10 0x4756d5240d8ada5cac20af34c2da5c9b2a6a862461b6d982c4f105895e5cb1eab832d7d0d3674674bea6218a18a6c8df9a68eaa614d2c4534c50cb3945243e4c50f72e4db14318b29228a525b547454c54d691535959d13902eb6a5c8589e2a681e2498db53448c9b0f91728eada698286b68695712da161455b9534b9365ef)
(pk 6 8 0x3352f5243c43bd435356d0b68be915675490a99a61752e4d91b30379e657a2aa6a3a3060ef1ee6aafa53431ea692355c1cace97d54d31))))))))))))
(br 216
(br 176
(br 142
(pk 6 9 0x53415e2dac09621e4204254793259d0a686a60c28d6d16f62c8f06e8db55c3254b0b28b93354d314304246519de1726d8758a6a961d6b78f20b934c2ee27c6999a6d8eb23c2e43adb70214c12e54b39d43)
(br 102
(br 192
(pk 6 11 0x15e0af23cc90559160ef5b48f1a41665c8779f21562da5e8d2428328628a6ada7c834d1f0f92142907791e47c69012cd322c4287591e1ba3ad530f939422c2ac8f05b9d6429720d88f87126cb1)
(pk 7 11 0x11f0b93154b53452434d4d5dc0ea5c832912a2811aa1a462be534a193614d36d4570c29254c1d6af8a49653bd4b3fc34aa683bc15ee9a86f7b3a4dc50cbe8cabb81a6b2aee1de7f85948936d450db07fb5662d230c5a46e18bb86fcdb50c2cc36d437bd9f5b48f))
(br 127
(pk 7 9 0x5f9b20d9254c9042836c855b4b314b0c757d1f2e43646a4c918a0ef23c325815f41b2608609ca3156d1b41aaa286c8d2972a68364b90d93156d23416ea4857c62b02b28302afa96be873816644abe5953f09711f183674214b7595495b4bd)
(pk 7 10 0x394b129a1a63548d0d30c150cdd0c10dd2ca1ba9c8d61825351f26c2ca698b99430c09ca8f86aa963ca47d650d516d073a96d596534c8d534b90dd060acab687285b4e55340f22a9433742ca36cb316d50cbd52418a39a5eaea17e10262a9a3721a62f4696042ca356c585ba86b88a59430e52ca9f8454b71b628652ce7314815b4d902dcd91b6428428d90c559409f50cd91153154d23418a738b28b68595b357cb34fc0d92256d50cbd2e4eb))))
(br 178
(br 98
(pk 7 13 0x13116d664334b69b22a65b4534af15316d64c2a63199ad99f21b619a4c5530d98e62a666a9a0cd534262a994d08d364334b97343659d6e454c5bd3f11d19a11a6ca96cc8ce85582e4cd0bd735813d40daa685c99a98a721481c42aa3a1312b48e83ca9623a534556f45b4604b6a960d93fd4d6944e41627c8a58c0a72534b91d43642dcf905b4453e43e4b16d471335e90154b915e7b81f2a6aea474d311d364c9)
(br 152
(pk 7 11 0xd30d295ab981e669aa664819a69aa60e627e699775cd390cd0e55b4778a99a6a4834a56ae609b29a29a699e623a534ef32419a19a328e221619a69ae69c85b8569aa18e2deb697a3341a6798ef325491dc2e6a6869812e6ab4a0d32e4cd534c9048cb93341ca5c9a69c82dcd31ee15a334c90e53fd495ec39c136369ee04a992369a60bd15a4d86997272848c7506a95a3887285b89f3bc89334f9)
(br 143
(pk 6 10 0x14501ea0796f4b919acc9a6a2ae608f3341ca4d8cd515490668d99fea486687f9820d32c4ad6641ca7f86d8d33d4810335450e53fd4906998210a668a593f2b59926d6d)
(pk 7 10 0x31ee08d28d298ee3852d7326ebb8588cd0ef15334d495146fcb9ada0db4746687f8335735dd390d50e52b43251d0e53fc66a92558a5860d4971c60d6d14914b4dd775ec2463cd6d01b466a8ab6aee19a3dc6983354b3fcab23c0cd54d7f05eccd4dc52c6754d5cd7703b91a2e63669b99a42c2e45f46d0b915646836d53334d35145141623685890acc82c4855241b2428468bd674815b4b3))))
(br 182
(br 166
(br 164
(pk 5 8 0x33432423ccd6d42b46482b49f1627585581a458b660c94c4a19369199a788728205c90cb3ad5f19d4fcff)
(br 212
(pk 6 8 0x1731b50d96ac334b931c204468468cd2e4ff17327ece85c82965c90a1b4ff0dfb0266a3e0e75cc3357d02e5a734c23ccd51543)
(pk 7 12 0x3497218a334474ff09791d214668c591a5cae219a18167c32436ccd62cb90b915e08d2e466a62a285c8d29521573bccd0791452a419a1c8668d20d31b65486d99a3a972c0bd27c8d581a57d6745f4364649fe8f85cb8a34ef286cc6697210240a11d204d96ac334b9066972f298a14b3651f0669e219a0813646690a5ca86b8825e729021ca334f90d38f134cc94c5c9)))
(pk 7 11 0x1a6408e4b567387283fdab39c69c7a5836053f034d4357d5705dcad34c35abb9920b92059952c3e48f8d99a308fb7eb8865ccd0cd2e59952d45066ba21027452f0e8b4a3a2d4a3a0ff23c2627bd237443066683646393e8e83fdab48dad5dc60c21e2de2467f87f9e266b5a2eee8b560d97a4334788428cd1e258878842962262bf902d682fe54834d311b48106d19a34ba2e4847c3bc72a626388f8e8a620cd0bd192335316b4653c47757d49))
(br 184
(pk 6 9 0x5c83041b6669f2e6a861733341a67c843db35cc374e762c33435265ce764cb7a86a988e91f10b12f0c73fc734daba66280d93fdab6cc0cd314ff65d8b14511d7254354d4d)
(br 186
(pk 7 9 0x7a8758789cea18bb86a9f2ab862c2a45c9f21b54746eb52a9a8a06cdab3ac17a75a86a9a920c539c3c54318b23a23a1b365cf90c91771aa56a9298aae2e623aa1862c8ea2a07f98ab98d9b16c0b560ff6a4a28c911d455b554d4d)
(pk 7 12 0x2621de5bd9d47423c1311b66986cdbf42d732dea9a8a2a6262366c58735b351431443c22c25e4988662b5631631418e629fecb90b54d7301fe70ddf0f9192a9a62cb8d683a972352335530b93e58b57d4d06ea8a272c5866ade13119ad483e5a962c0d597ac59fe0ad34c2f4cd4c53957d7d))))))
(br 230
(br 176
(br 142
(pk 6 9 0x21635639d7b15723c2ae1815355f14b5b48f1991815342ca604f95145962c36c19ac0aa652ca698a0489a66a84297a0af09f3acb1334334c90739821b634ccd3e543)
(br 162
(pk 7 9 0xb78b7a3e1361ba608cd50c11a6c816e6ca866e8a19ab33415e335ab08d0b3334b942d7102dcd335411ad2ada2166cc47db51496942922927fa7ece99ab286a48d1430b32bc1b6429727c82dc850c7254286d494a14a50cdd19d063c9f4542da50c85069455ab6a48d3654d)
(br 127
(pk 7 10 0x2dd2f15f4fc57d5304e59d52c0c96955f18a1924e4d284fcef6e4cd6056508f8eb57c4e5530e5048db31395958b3bc272d591f57d4b5f46643048f0bd19a6286d84b9ce8f8b28afba217a0c51b473902b89b225e59464de515f62d3f01cac1a9634ab2863abe8fa92b682e45b90a0b73645c9ca0b690ad48524214d9205a52343526a8c90c90bf22cd91b54d)
(br 117
(pk 7 11 0x34c0e7155c95b4334a68b28b2a7e34aa68ccbcab698a3025f43cd651994fc1cac08d491aa6b161bf62c19962d6d4fc1ce3564fadaa183984aa2a16e1a9454f30164b7294234b927dbf1a70691816a5c51431432158f39d4d027ec0b66dcaca6c86c8afafa2a6ce8d982dce50b1535435b549)
(pk 6 9 0x25e0afa924fd1f0db50db331614360c286d4abe292149295430a4a9650d2f5f59f0d915f4fc1f23653f31457c0a52c58152c0f9694db4fd1f0db50c9b)))))
(br 178
(br 164
(pk 7 11 0x5ec0f256b4a05917b175d16f454c8f01aa5b91a4a86a8792b454c12269b460a99a62fb3a4783548d19a5985f4d50ff33439c39d4b34d1f5141e434636a3e23ea6ada0bd0cd4e434c244cd3542f42accd0bd0b111a669aa389ea17a3243ac36648cef4e4cd066baa15364d7d05eb82ba9aa32869833ae09226a87999209b32432c368698b70b7175d1394792b531)
(br 156
(br 152
(pk 6 10 0x2dca31ce15a7289f82b57557c1456cd5717d57c6cd5326c42caf34c33a6e5452a6b98918569ca1ca1e6ab80932c58157d5334d8b)
(pk 7 12 0xa98a98a9b8262afe1e61e6d9897869916156069096479b666a962be087aea568878db334d354d8b02dd7f2cc1ca30238aa609b06691e6dabe1b60b128ccd3bd4b62cff04697233433436466b722fa335811a45cc64cbdb4219a0db1a4ad7043345ecd90db0858db2b4d31e46cc704beb723266fc1e6a5b66d0b5a1620e534cad06daa666b02c58d60f30cd36c3cca99a6c591e1721b42e48d08508d39434c6e48d3d4cd2cd45))
(br 124
(pk 6 10 0x916745342c466a8a0f228a36885036a6264b4a764262515932dedcae215f23a9f81a6c591e1222ae8599aa2b422a619aa289f872aa6568989455d457c18a98aa61622e54553581)
(br 108
(pk 6 9 0x6696d0a6b4a34ab698a3265bca686cdd91d96b54b62c29a8e89b94d6f413e0d646af6a28ea88e992ec83354b0c55345ecce8c591e33a34aa698a8e8334b31b30cd2cd7b515e968427eba84287f9452542e4c553581)
(pk 7 11 0x36664d1f5cd450eca8a52c2154d62c0ef0d33cd4b29ac5815a0ca6aa9622aa6b16de817452c34e569e7008334d529a10b755e92358b515a10ad0698a2a3e56aea18a2b54d6041e6ab824cd3216a98738a994d3ac10a668534ef3543ac394452b4629160ff54cf365c685734c43344fc0951551d535a10668474db1e4ad03ca3a2e54d6044dc9881a679a62a986d843d311b54d6e4c9)))))
(br 182
(br 166
(pk 7 11 0x1453745148d695e90d90d93c411d7d4b921436418a6c90205d364856d469c1b21b2408dadab7a0da1ba1ba528314ff1b4d90dd059294154b9215a57240daa28514dd1bd174394a29f2f487dd831bf31e788afb862aebeb92c0878856b6a22a15a375756b41ba0a531cad6fc50c6c8dd205a50810d90b115a78b5a0e56f57d72457c8f8648f12fa98b02a482e25c8234333fcd90f315214a0f36fc8d2e41caa59fe8f83654550da9)
(pk 6 8 0x5d463da70e750c66431d7155c0e7474c1332a588f8609990609b21ba39dbf5c52f51416f1dc1a666b92af877834c6d069335231b5392afafa5d549))
(br 184
(pk 7 10 0x286332ab86ad431810f53345bc50d8b0f53aacbb26a9afa16f50c65d575d439c18f6acc13cc1461b666a86858879972160b365ca18305736a45fc98866a863b9521ce1cec59970f70cd71437575604b79f2a9a8a1f236642d45079a8a0429aa798e765d310de98a62c3c43c4e750c62cbfa1628a10a4c5c9062afe0c53acff6059754d4d)
(br 186
(pk 6 10 0xd98799814c54d55c6043fd3903acbd6a4139714beb0214d315a965d3157c62c356c5b52162a48af9b32de12f6cd8b2927a8af9fe1ba63c4e4c790b18f13925e63cc150c43c4bd8b0d4982a1b66d596f51553)
(pk 7 14 0x4741e698885a8ad98131765b309cb7e2624e5b334c6750b5141d66280d31d649bb262b560fcb7edc84a966192988d30eb1fe62b2e2fe85a9aa996f065d831312fe8e8bf8d4b2ea98758f91391f2328ea87c95a5cb16a6abe0674eb525430c5b026a40e52f58b0ad19a98a722623bc5fc670369a639413639425cf52c4cd3542a4988d4b02a68335314e54957d7d))))))
(br 34
(br 244
(br 152
(br 182
(pk 5 6 0x2d2d69a51ad0850ad2259930460c332a5afa0cd514b7acace82e4750cd5254d)
(pk 7 11 0x685d536a2d22a64e464c3143cd7f3ac112204b9394ad1492f5656b428aa9832442c69a3aa9ad22462dea485f869a16a989c8698892b41f25b99aa2acace82b4739a6372172d699d54c172d0833549172d685cb4aaf86283accd2e5710f90729a65c87c98a0eb24448c5b97266acaa68a1815f50d152f5ad0d55341f2548b28a6abed28b78dcacaa295a0f53bc7581dcef1f21f27a85e8b72a41f2e095a3882bc29aaf93677860cb73ac753357d))
(br 98
(pk 7 9 0x14354d1d0c0b5232457cb8a7e1723323e4cd50d6d5842e40eb52d614740ff39d4b6945846046753954c36c3ac6d88b2e436cd952ccd5943fcb68dd05c8f23521d67f8b92a51d02e2409b28e8aa2da06c9b65c91a33a2e436ab88b4b3a548b89b28ea2a1f216e15e479720da8ca4f95223e488694f91221e26c8d28b2ada23a594752e48d3354d)
(br 143
(pk 7 10 0x6d834cb10f90752e4db3940b936cd33d453432c36d7317d29a1ce3956d24d4b3fc1ceb683357d18f5852f0dd0daac2072b7eb6b525c8d95343042345b4ad3946b4b08215931612056d1ad0468cd5856d6cc35a5694d1ad29ab98a6ac2dc97215a3354959545)
(br 161
(pk 7 11 0x335ab5f413e1b27387397336cb953429239d610b95343ac27e62cdb2ac62c75875bd647855836d4d4fc0d26d8758db60c8f67c2462e4db0b93ac9b3356d0648cd5f4172b6a9a1aa1ba2967398218275836cef0db1d64799ab0a3a0cd674a686681b65c8172daae666b52a6ada33219a2bd6f5f41b2da8d49a505499a365b5534be96d5c545)
(br 71
(pk 7 11 0x16515f2d21a6b285a4d55f5491491693056d0b29a6104235611990648cf99aa4b821a612f67d490cd3e4e50a4adeb4ada14b60c2bcf3069aae1a69f8a68a6b0608d5959952d6d7ac2c25ba6ece8b88a98a5b7eb28535651651656d4ad57c55c605bf2de28a1fb0f3326dfa96ccacab68af84e57d11d0af3354d066aca19aa6abeda8b284e5656b45157d704534ab846acab68ca4dd8b)
(pk 7 11 0x2f6b0839d610bdaca3825ed490e7585c74742e6535610b119a16230418ccd4e412a6997b3656551442c356a2a9a5bc705690c919a42d616045345843bc6ea9664819adaa9ab482deb2b260eb5bc33583375495b43bc5a4192ceaca2d2beb820daa3ab282d2da98ea6b662d2b680f2cea9a077982a59922de29ab48608ff1ea1a666aca9c9560f72ac75823a609ce1ce28a375e742cd3077aca1a6a6a46bd80f2cea9a03bc693359d4e4334c95858b))))))
(br 258
(br 161
(br 142
(pk 6 8 0x1b96943542b55f5d46656d17d0cd5c45f4b8aa6a283759d1aa192192ceadaa48685b52da2dab8a9a14b39c3bccd0e70c13ccaf1493ad61)
(pk 7 10 0x6d8be829232afa479a61f214d2acd30a6b4e11e26d2336d6d05256d1495f56117d05f5616fc36d6f5dd53073afa19a2c25c9b633a19adaaee3660cd2c5495b54d3ac1d6af8b88b4b5ab68668b6b322ea6ab3a19a1d13356d07597a0da73bd619a1ced381525eb6aba8cabea6219a19a2e233a19ab6b1eb0a5e2e22ea65c335490ccb3aabafaa98b89a10b8b6a7c84c4b919d585b953545))
(br 152
(br 142
(pk 7 11 0x14d15330216e669d616d3045b4a698a7386957133232433549062a2ab49aa17d2b45f4d50628a49aa3998119a292afa9a2ca0b49aad9abe9f8b88a485257d1955f1495b54b0799aa24c69ca6abe29a5f45f5711815957f54cd3)
(pk 7 9 0x16954cc10e54e4525750b8b6a175525ad5b41e6bb9531aa1622f42c4d3234684b2851549332b699a29a1535955716935442c594f310b54cbf1530b73cc53434d533ac2da34c893945a4d55ccad67414d2bc072a48ca588ba8a49392daa58d48a49aa4e465d9d54cbd06d1b9196608559e21ee3c4d51533021262dcd33acad05babe052cb12bcef48c3ad533357d))
(br 143
(pk 7 10 0x6d90b0b2a9657cf50af85c4a6902332b2adaa59fe0c75144fc3148598e29616d2caa598273956199514a587f8a58c6a69b6b98a687b86e9a95bc292b6878a16aba8a798b294d1990db5256d022d9952cf516d05cb72a68d6869d6d14b225990cd52565514d3)
(br 98
(pk 6 8 0x3359d14b2a68e85c57317152d6d07ab3a9c86758108eae2675b92723725c4ce96d2a45b45b446a2a0da2dcff1ad0af6751d5a54d)
(br 71
(br 197
(pk 6 11 0xa9887aca2a62eeabb6a1535d4b4854d0f5959d14d0c0952139595c12b55f0919a636c535690cd052d65674d36656d15f14d14b14b48c55ca99a62d254ca965c5355f6d45942ca9cb5ae08535691572c2ccada32937)
(pk 7 9 0x2ca0a2aca0f52b5756b4744b4866aca8ea921e62cad38594d33040c95dd495d56d054cad34c34c412c21657043cd990a59e619a91b5619a6ac2cacc9022d20c9595c1475a35b433415e799de2960db55ca59a62ee192cc9e6b6bd61450cd584b74dd9d))
(br 53
(br 197
(pk 7 10 0x352199595c10eeaca06eafaa9b522fa19aa6b6ad98b4ada1e654c216a9830434cf519aceaca9c84754d5a4ab07b9563ac52d230e70d928a6a87a95669af619a42c3243ad7d06ca967f9e61a957d530ef0c14743bccd48d61)
(pk 7 10 0x1155b54d70c06e9d6a4ade17d26c4757755c1d6be8779fea59e629a1a6ab8abaf61a64e42da699baa5a4623a6acbf86691d42d530e710b34c5345142dc535a52058f3ac53439475af62ca534595dd5b4ff02fc8d34c47466a163325a56d5dd73))
(pk 6 8 0x11d1453745eccc895584604234ff1a105891a4da8a19210a608a91228e8488469b2161534b290a66b3a19a29ab480893fd9d091b7eb0a9610f595456656d)))))))
(br 152
(br 50
(pk 7 11 0x1756d4794296b8b6aa68cc8ba94d6d56d05486a98b0758f965d7f1495d4ad7043825b5a71971976e429660833549355c15fde51390b2b7232eeaaa6372a6b6abe85a4c11aa2caec85c8669923542cadc982d38a48335495a419ab2bb22962e2a99aa3c22dacc9693057f02b4d5525751810d50b133549535ad)
(br 185
(pk 6 10 0xba82ca2ca5c597123604ad6954d1690d3524604b48d286499ab295ad68595c10a4ba2d28b48594594eb2b47454d525ad5b40f95156530228a246d2b721775b5991570648816b4454324cd6e5535a59d)
(br 95
(pk 6 9 0x53458922d98a69492dd5f2160a6b4a3565696d5243541aa699f2ab9e636616f5f59914d2fa2fa535b50605b959462b5ac5834d0b67553)
(pk 7 10 0x1756b42d21aaa4b5abf8b48d52ea0d2b72daa9a6283554d11a0733bc7599a332182b49122f67ab3a19a182cc8b48ceb32da8325ad1492cafa8ba969805c10cd2ea182ccba2b68535a517d16f0eb6ac3b2b429ad28b4b5a6284e54d0e1b322d22b5c15f41d95c5992d2d6afe3aa2e2296beb4a0a9ae2cc8a9ad2d6b2e3821436b5690b16656d16517d6045f42faa5adacc8ab815a729021153ccc954d69675eb))))
(br 98
(pk 7 11 0x2ea066a2ace8649d122a1f266a3a27e0cd36c758cc969375435b5610919b619a9c8665b706c992c093954c3046c8eb306060b32b69a69f87a86b58b2da0db6e4293354b594302a98b90a9a2a152588d296d24ce70d90732e4b70b717518369da936c6a41522be6cb52d29fe1526046b42059d5a40716e571054adad4b4a8e8b28b70b29721b22dceb0b70d327e6d9f28e8b482c5613e56d04f8ab5c4ff3354d)
(br 143
(pk 6 9 0x1430ab34d7d0d33243e4db14b3d45340e55956d0f10e6c18594db5cd4b3fc5f4286be863d9d066a92b6ac2978b082c2da9722a5b906eadad4a9a1a65f45f41ea698a59ca44b321a63354959545)
(br 161
(br 110
(pk 6 9 0x8105b9d62925599a0e70cd6758f0f90d96954d18f29ab685b8669536d46656d5c465c534e50dcb3a32eccaa6bea8a0970ab5b549066a9ab883c8c90af0c139c115851d)
(br 185
(pk 6 8 0x5d439c1726db16a69d614d36c54c534334a6b3ab0b1ea28a68da94d5c41823344ab6a19219a54dc314b39d9d5851d0eb0c10db3251d0db0ef48c5359f3356d)
(pk 7 9 0x2faa285a5ab62c5154906d99a16f63c3357d5145242dedc8578669d6e1ac28eb3a1c15a419ace96f664774694665bb0e51dd0af7be03675d10c908d33442869aea3b6664ad705495b428ad283654d6a44e4b495a0d95345bcba83654d585450ccafa534192d49995851d6741823ac37e478eb33561057b52665455b5eb)))
(br 71
(br 197
(pk 6 9 0x1232bc594535b50594db6d44752334cad0cd0b291acc8a6ad2b68a9a6e1695f45f41695f5c16e45b599794325ad0669f229a29a2fa5359754ca90c714b48c31cf33bc27e19aa6ad20cd1654755f54cd36d465)
(pk 7 12 0x5d4b2856815ab29a61d635a4886688e9227ab2e32a921e62ca332a4b4e1a6608a4aeab6869869869ba62f82bcef58460460c6edd10cd1ca2fa745bb064a3ad1b82a48468595a33959914929ab4ada17768c296c18579e6778e089f94d0c908d60d4b6a427eb28324f352d9914d5a56d7ac54c346a28335ab584b74dd9d))
(br 53
(br 206
(pk 7 13 0x3bc152beb82169292348811493256d019a85aa62ee182a2aca9c8b2869a3a3fc394cd52453443c3350b54d692ac3568e89ca8a2d2b6869869cbbb560eb525831690579624743ac81525bb5b4dd1454dc1a6578409d6b98ee2de1fe9187f8eb5cc1d63b8335392d2e38b497e7788e82c58127e66a161cb6ac396d5a460cd525830a6ad2c58535695cd6d5841d69f84bd7d1dc5943fda70ab63d730b2a1629a2e6b2956698778d348d7b)
(pk 7 11 0xb28b4afae088e84756552ca68b297d7045a56d6d419ac08b4b52ee82d2a6834d0b54db52de0c94741caa59fe335652ac0cd2ac75b663fc1ce2adb30ab1cebe9a606999aa6a46bd8b28918be8953bdab16d6643aa6eb5204db566e96d69561))
(pk 6 8 0x5f4cc8d686aafae083654d2542faa29ba165694b48b0b32b68a58b0a8a13952c5a5575f421ed590b16965d530cd063a160f32fd7b6ac3025a4c765d4d0608dfada7f8bea8a16d30464a3a2a61b6919ad0d918ccd5959d)))))))))
(br 244
(br 6
(br 182
(br 166
(br 142
(pk 5 6 0x1713522e4d90c70f931418a409922e5a50b91922d26042e4d931515)
(br 64
(pk 6 8 0xb914a1a50d2a3ed49727286a48a98a2e87288a98a2e20a59fe296a2b7ed49b24683645486c8a914327dbf3acdd)
(br 77
(pk 6 10 0x36436460ca967431c234b90eb11a7f8594db0a91727c99a628ab8d6b861b20798ee36c8d34db3051a961ca66b068f80d25cb6a1f2c0864a92988558695712e40cd585833740db67d1f0b0b92c794919543)
(br 207
(pk 7 11 0x5c8ff15733452c67469cb08294b9515a95cc34c79a860ab3343ac5c9261b22e4a51928ab7e19a0f329418e529ba9786c8d339c172528758ba14a1b64799a8a85c86d8489f266a16da8648d199a1e642cc7066a16262be8798b8ae6c59721660fe1664283f99ab99fecb81d6d4a961b22e4e50db0294e51d6df9661d6244294851cccd0324a55f41920ea214cd604b969583)
(pk 5 7 0x19aa48f92440d4a8a6691a0821456a48d0ff1a4a536413e638668d93fca9)))))
(br 176
(pk 6 10 0x7390a1712ca60a8a0b8b8ad4862b3a468a48a1971514dd0cea920daa86d99f20a4a86da885b8a0cb39477a5e13f2e57167c6046485948fa7e50cf926ccd1490c150c1a6a19494551d)
(pk 7 10 0x69452db547d711ad33221634a56ae29881b2b896551436ab8a861ad5a4cca624d85a5314741ceb4862a8618b57d5711d52c050ca56d4d95c5457142920dd5252f60c2b4474a2aae23a1522ea96be8694ad0f31a64c44748f13f2fdc10608f9514304204c952d995959d)))
(br 178
(br 142
(pk 6 8 0x2f66c8a68bd89f99aa4848d7b3659d0195d965c3bc524d31376f59d0c71d60c9534ef0648daa9aaf9a6c591e069aa6ce86985b99a7c8c90c90cd5342fd9d525310c09bd06d9f266aa60cd3654b19d0f9694244cd534c5)
(br 152
(pk 7 10 0x6741a6608be9aaa98214bd0cd24419a19abe9aa1cace96217a2fa6a8d2a483142dc7799a488629020c52345f47297a16e3942dcef334390c11a5390d50de94d354910ad0ad674a69ca15a0698ca5b9620b71942c4514b73bc91334f90ad0569e66a84a8cd3bcc9)
(pk 7 11 0x19a19a6c89c89c9221d611a27248a9a0d91ac628778c60eb57c28cef23d4b334ff13706286995a9c834c23cdb4e4cd54c36c3645e81a65587f91ace99a9ca967a8de83d4ad09103492212223dad194cd4e4192a686299a66561604126698d50d31aa3648d06aa3e67436c7286d8a99a647a725686d8d90750db1a41629c8ef18c36c6ca7ece91f04288d6741a6488d691a7a96606daa66986d8d33bc8f33545)))
(br 190
(pk 7 10 0x65ca1a620a950c725972aea683ad435bc5fc52c34c66a86e294905ea961a61de66a629c8394a99fe1a10956943d0b714a66a62a6abe1ce0cd35462dc50ad19aceaa60cd0cd54d314e417203291e5499ac58548324693359d5341314e5bd0a194d6f4550b13941c423c6908f0291d43896266a92b48a194b15f0b92a6a1b560a5b16afb0219d33423ea5af614d18352ce7073b16a9abe7f83e47147561)
(br 166
(br 176
(pk 5 6 0x628669920b9755a9085a3e1bad486e86492a0b9334c57158116912223a3e4c50cd3259d)
(pk 7 11 0x3c4a289886f5ab3141929883fd9d0c94c4a9093352674c565c1316ccd342d530668f11c50d087af28ca1d570c192315c554d97012669b4a62b16988758d6aa63c54957c42c34265c3cc73b6a5c8c94c40cd314b919235610b515810a198ade81d6599b23246ebaad4865d150bf95215233531725b554d7109f1b354c1ce1ba79b7e366a9b160de87a1736e447c3acb367ccd6d431c316b9a7e54d9d3fc1922e654c54d153159d47569))
(pk 6 8 0xb082a466ad298aa60b95c407395ea1ac2069a62b48a1ac2a9b3a8e86e91d0cb13f3359d19d19d6ac8596f54c23a364286d59b554dbd5c545)))))
(br 182
(br 142
(pk 6 7 0x2f4c10364b92354d02f5653043654d15462c9883cd5f5bc33a14d3cc8f365652144c45f4665656742e4a48608b950d6108d1922d22e4c553515)
(br 64
(pk 6 9 0xa288fa9210a2e2a2b8a10a1492faa5a5e0f20648baa582b4d3515995959d0ce85ca9672839c5ea86594eb0dd17104682e9b6ccaca5ca8ab08628c90798214a927ceb3743fc1d442c851ad2b4b93954d)
(br 77
(br 161
(pk 6 7 0xc10eb3343946983e4db334ab1570d6b16a68b486d4db584724a69574c4652e45f4365710d919aa6852d710d49b62e54d6d545)
(pk 7 10 0x5a54d6d411a6caca29a2caa28664b0aca1fec1a7e2ca6fc1d631cdd60d4b6741993054b19d0eb3fc5a422adf8cd6058b534c51610d31fea68a68595450cfb66a6b02ab83059919d6042c4e51830b0b66699cea5814567463c665b3584db02e9a673aca36660d4d4fd1f0bd181334334850cd04499a1a6648bace855d4b05b99a2ca758e54fcc104297205d2e47cb020c73354953531))
(br 207
(pk 7 12 0xa283bccd0b8a7e19aa1ac21eb31c525b50cd58439c6486c9feb8873839cc12ac374f35f54b4bc286c79570c097236a50d69714a48055dbf36c8f335435855f0690690692e4930cd3243343ac931920cd2ac2e4931926cc52cff47dbf0558d94bc1a6a59ce0c539d150b90db3350b6d43343cc8598e1814c42e2b9b165c82cd3f03f96624d733fd97171075b52a585c9ca1ca2cc7586d9de668089334e55f45cc3657103aafa69d812e5a560d4d)
(pk 7 9 0x3bc6981a647b1e7985e89308f9ba79a5e0e50d9514af0af9b62ca5a4ef3358b0ef0f50348f936ccd2ac48c7a866a6263b661b209f31c34aa4ba2af86688f1452c2a48d9594eb0a4896112758534525655cce514d13e19a0852f423ccd5256536c173675451835243144f8695a92354d364ff)))))
(br 166
(br 152
(pk 5 7 0x648669521a96f4c50cd57c13edaafa0856d462ae206a90a335b50c909111266b3a0f90eb2e4cd31565)
(br 142
(pk 6 8 0x2e2d49ba2e2da8648b495219a2c22f6b49ba48b3a2d258436aaf8da8cac591e2e21bd5c5a906caca102b4b3a628668c91615c543)
(pk 7 11 0x315d31612a6ce8a18428d919aa986e85c9b27986c857c93171365530da9721b266aca6d85f8235153143141b642b6a5c9cec58b08ad0354b92145ccb099a47c32419ab49521a9214324cd57d8b6d4152b49a931454c52d6514b0cd5ed6116108d0af67c19ac5b7ab48a99d12c2c0ae6ce9fe0ff674027c5d2a485364375a95c41b25c82e5a13341b66686cb42ceaca1b61716d4b958545)))
(br 86
(pk 7 9 0x11d14354d4513907a89c99aa998a1a55151f5942a65f5451570d0b16a28698c54e56570418154d451535a423c0cd3155362c35ab986991e1a69ca8ab2b3a066a3abe85b9652862d228ab2b3a1a55f45a4b2b3a2091e2be0d35954547d49)
(br 102
(br 178
(pk 7 12 0x3542453906b4d54c5491ad0f9272e098a1613ac4c43e40892c58b666010a59664c4d50b74e5970b0a8a272dea7e1ca0d352c54d31354244074854e5ad6d41fedf885aa62a69884e4448ea1de36c8d5141dea593109c8eaa28c61a61a6a58a998a29298b2e0cb8ba4484e54b3148f0d316f4c434c63cdb0ef3fd454fd9d)
(pk 6 9 0x1d6a98262a9ad214354d614746d44fd9d07fb3a5bd535140ef1563ac8f1945a4648b08b09396d47a9723a8a28674ef1ba9c9522d208f5a59d1453041b557c4754323d612257d))
(pk 7 11 0x9c89c982afafa1392e4c08f51494c5652f467457d7d0ceaa606390acea92b4a3a04c5530bd5859d4742dece88eae2a28de8c52c22721cad6a624740d96fd4b04e5bd52cff153022dbd6654b3d41a63654b1491b242a3a1492f454ca49aa98834cb15159d5948d))))))
(br 102
(br 178
(pk 7 10 0x22cd362dc1072b828f86b53919706ab5a98a927a829a2c5d15241a6ab961664584514b0a9223e23eb0b324dada2726f45240692b42245d5243e539515c101a6e08ba44863c5d32411a13f2cc479122a962cc86c82c90a0911d41b6a28d9234f51730c934c0ba1d48b23cad6e59d)
(br 182
(pk 7 9 0x11f3fc6cca18b08cca960b16ad4948d7d10b1fe06d91ea193e3322aea187fa9291abe392065db327c69065db348cb15254d0729663bc52c36cd310b1b6a1abe055a922865886ac8f08f604c97254d67c262e4898a5e1b6698758de9b6a186d8a483c5495359748c9b)
(pk 7 11 0x3bd7767436c3fc0b98ea69a721a6569b6a9a8a15f11f7444c553524192515736754d02866d91ece83ad435bc3520a9605b54e40e56d4650a1a9a6e836c27ceb50cad5255f5f45f43646485159950cdd02c5495f45351f14d14b1d6bea86da8235b917d2c411a3487c96257817489054cbbb8a2a96210a1f246b72cc83bcbb91d224c967561)))
(br 142
(br 152
(pk 5 6 0x6d0a698a738558a68a68aa628b68dca9a469a61222e25a4851b5534324524f51b4d5)
(br 98
(pk 4 6 0x695b902bca9081455696747243fcbfb025a56d)
(br 161
(pk 5 8 0x17122a1d66655302debb97d6756d5245b4392b6ae2a687582e51534c3742156d30561)
(pk 7 11 0x60553046926169534dd6740775616fd9952ca6ada29a0936d4b68af8b2b8217a4691617ed49b21821524099216d535690c90d93d4234535a5161161534beaf629a3256d37415442834d49354609221aa3d40af1e47505f9a62f64fceb154dd2c59d1ac1d6a98b295a060b32b2ada2be2cae08535536d42a455c36c324d3595c12b45a434d571bf5956d62c11a6985d0820855946648d0c15a56d6748f))))
(br 127
(pk 7 11 0xe51813140a9604b498a0d92e45c45c54b304855b45241226ab6a0c94c4c5026d4b304628c95b42a57d1b43642c5651610b0b72272b4b3aa685c8c51b2b691a16d2cc13157d7d2caa98d4872a72116b68ce8cea72b2a962ea042a72afb5a06c90a5f4b2b3ab6a925e86a8759b6192152b498a1652bea494d0e50c736d4b47cad)
(br 117
(pk 7 10 0x2625242f5435f45844c5a306c8e73cd4314b0b0a92798d9a864f8cc8a5ae20a94fc8169d6d16d2be0ad2e4455995145846c85b4d919d5f59952c1b64dcbd15aa4aca1495d4595bd0db0cc96936d8b1652359d14317a2622926e952152292a195abeaa61522c210ab68b695a5c8ce8568ba8e7314b9062b6a584d96e46d467478b7a1536758119d1771f1302d9962b6ad21532866e8a19622a650cad5254d)
(br 122
(pk 6 7 0x19d17334d532e215367457c316d9aa6d6aea1315241a65683654b0bd4e48d6756505c8568c152d991710c0b32b2a8a5256d)
(br 152
(pk 6 8 0x1710ca0a95c4c098a5f40724988108134c72ada0a5b72b899d0a69a6b691a18e22a52caf0ba97d524f11652da7283f832c54c8b3c454ce526c314af39cbd)
(pk 7 12 0x332b68da96d1611b9342a686ad7554cdd0c10b1234292588548ba272469bace8d61ce2a6498c150c304354608da2da4681aab2a9256a3e0d50d5234b306a91a1aa568674365616e49ca9a7985489c91a19947cad42c3540731bc534332b6afa3296214b5b493374354ad0bf1611666591a9795e2da1716a4a691a2da2ca5b5c10b896d664534e0b72a18a69c11570699625b5656651f2b4b9)))))))))))))))
(br 181
(br 62
(br 166
(br 102
(br 119
(br 87
(pk 7 10 0x2242e56d02d972a296e2162c42c4890830833cc2e4d321ca90b90c19069f851c8703fb0e1aa0d9e66981924196e5d91e0b292307cc90c91a65dc2dd0f1440d614cb71a616e316b48c7afe918858565450fc17b5257d5dcf31942dc0b758d9d5a48326c06326c7116508734cb9032eceab22167c8863085d8a29365b858cdcae229219d58d693c459454834c65adad4833ab9ada7ca8a5885149888652431ea2ae207f3fc3e43e50b5156d3cc8d)
(pk 7 10 0x22cc703bac65d86d8a185b8409b6b19761b6292799a61961f232cb70d31872c66589f96e1f85d83c4b15254322cad0c70bb9a63fc63a920c72dc3cc3ccd322ccb2a43c434c6aafa16d0d35257d1590d3595451dc3245d8a296e428568b10589aabe819758d492c4f102dc5d91a5fd63056ca39622a4f334d4532c9b))
(br 121
(br 159
(pk 7 9 0xbfa16ce85fc216d2b06ceb8634ab083650b30621633a1f2d2aca11a33ab291f6fd615b415e6fd6d15f35434a61d49594ff069aca1b21b2b286e8589c16041b2b08b6b82bd8fedf8ce9873021af6cc2bd870d96056542c2f62e6595a55fc2e4bf8694b905c9a6bfb5e5cd8151d45)
(br 105
(pk 7 9 0xc08589e21560ee2dc1dcab5ec16e2ac7705595a98892bf8fe0af87726d4923c61c584cb8325bf08d08d61cb71dc7f0870f91611714c459430eb99022197246a160896742ac65b0233a3161521723190ed78ceb3eab8a286759f5f57b51caf)
(pk 6 10 0x7f18eab82cc292af91e1b24598ec385dcd50ff0aca8626c5c48d35428e4d842c5b0bb8fe558ee15626c584dd07f0b0a8a0816956d36483235e15ec65ca191f08d08d2e50b06488d5ccd90ab08d514dd61caf)))
(pk 7 11 0x28e85858563145083183235612bcb710f08f96eb188f8ab2bcdd0ab15b1561565796e6988f9732a604d8aa5bac615616d47ca191e0fe2e61a760d1f1ccb74fc1561564daca699b67c8234d902ed6302ac690ff3648d06c91a8595e6a99609b0f61667f848857936859aa63808f2b4c90d195b67cab1471a5490a49451563f99610e32411a3188708d14951cab204af34cf1)))
(br 127
(pk 7 11 0x5496e0c90a511a6588e8bb81fccb1752e51d5eca93ccaf17d02e48d3cc2440d6b493628e469aa1671aa599cebd82ccd502ce5798a599ce9f9e20d569435429422cb93658709515e77826ca5026cc52bc3144d8cb2b4d53c4c70918919aa578ef16705148d354b339c18a1696f4d2b16b98c7aca08d2ce6a8ef0d50628d52345b4b726c2346a82dcc51cda339d834fc11a6a8a49de08d1526c85ec8b16e6a8245691695d4254b7314e758cbb)
(br 142
(br 123
(br 109
(pk 7 11 0x568b935462834cbf8e62a6549b214969c33a6ca8a1aa152658549b2408bf8c0b1e70c1636754565c5cc70da717f515a1564b70a90b09923158129230261c34cc963c5a428ad0b022c25159f19d34ac3afe1260b924cd33bc3640b934c930c73658b0d9172a2a7ed4877859434c42972c594569436448b021b25a454d812a4f9)
(pk 7 11 0x16569422a0a932cab31431c62d77324ef05587058154c605611590f9605451fc1491ccc70d351d3f0bb90a031cb71e559514af3742e40b72e56d29428a5285dcb72e42fec58b2a8a39b4a048c7331c2dd45295810b696e17f2dcc70b30f331d8b17f54ca93641de558b09a10bf98eac96e07798e588628ef2ad15054d490ef5ccab02bd696746955945416e6982dd732bcbb5dc04595e8a862d3f34db31831a95d433abf98b5a5a51ccd5))
(br 105
(pk 7 10 0xa9857a8ad49521492b45c8524ad0cb2e65ca2a6a85948aa8a11e2a615eb891a30207361da933a5b9526c85fcb3093069571234a92e45dc4fc5cb161a9455613142dc24cab97213615ecb976454d539c2ac2a48a9721764542b2559cec58658bab521766a58b3240795a45a5492b45a4b11a9049b52b99726a9de28a28ec58324950650dd1ccb16045141a5515713645159d07042dd3f5fd8151c5c40b7675456055b2a4f9)
(pk 7 10 0xf31966a835426cb71631667382e54536d3f0f306a4b9054972599ce16e286498b9a1679a8a579b2196057a16658659523161a155ca51872dc55ca92e4d90559920932c5152ee7798e2c63240d9514585695ec564b686857355d7515f02bcd951457cd52dd6309112a10a5c86e8b49aa0d91b642972c58172a19a55642865c8a19366c8dd5153f39cbb)))
(br 152
(br 120
(pk 6 10 0x1521b92e45d5593142bcba8baa92043dbd5fd632eaac9aa04997b6e57d17f0c9045a8adc972c0830ece861cc9292d8ada292ba832433ea2972dcafacb8bf8192df972c080b339d7d2e5b90bdb7a5d559684d3)
(pk 7 11 0xe716318a14565cdb2a43542ca649de638346a28734d6b0ec59e628a0cf8e6e68e4b7a2aa8e0552c4308879ce1562a6588589727c98a0b93cc1e6bf9d35942f65ca8e0550dfb16b28578cfafaa39e63999216d6c4c08d483e58b51cc50f315365c3025ed7d51cc92a4d30db1a91775f4c90b917d2ea2eaac8698254d355cb19752e4d539cbb))
(br 162
(br 92
(br 108
(pk 7 12 0x548738f334c1e6a38be1ee15e62cf322c0b891a57837834d712357f6bcb717102357f34c18f55cd318e0f75fc2bd7b3cc50dc96f4cdb42b68b687b97119f1eeacb4a032d0b14ae6b0230e31628e57b3e63da56e561085851c7324caf04a91e11e63830285b4257b0e336302858d988a95e44a7e0549a62c64fcbb1742c61a6c3b42399ce0af3542a6a18b72141a5813dda9)
(br 106
(pk 7 10 0xab1265b83cc2dc6f0ef2acf702cac396e0b71bc3bcab214f769416150cf717d02acf75cda93bd152bc5c47256117155c68448b7213f6e5651652b219f5cda9024db90932bc6e4f769561454d3143024c3d6e4594ab34c59c4fc1ccaf50c16657a160950ee4984a877244d339cbb)
(pk 7 11 0x16d05996ec09ee6d89f9871d3594594910694b725415ec592612a08f62c931cc11ec595b2ca48b023925f4b8865ce6ae2dc8bf8b68eac095269824cb19762da2dab88498b88459612eec09563484888b1812fa378932c41ce34246b9aac85d57d0be95e62cadb0234ab086058b09322c126c5824caf1cd7d735b934cf1)))
(br 82
(pk 7 11 0x2ed750c71972edcd0c71632eda90c71771750e6ac6d09ce5d807390b1cc791dcbb18e42ab26e87b8d287bb0232e32ef6aeb0a89f87bb4a6e818ec3850c7b3dda55842865d85d9430bb0cda910b073ae2d289f8199736bca18ee2e662c6591a4587994706595eb980e6c0b420af39da55fc37e342c3a7e0bb39d8f50cb77346840bb63da150c0eed083ccaf6a5675b4d9)
(br 77
(pk 7 9 0x69846ab20af0a19767385785d9ced482acd33e4a937431c0ce352d291a5d8468693820af1763cb3a56863db90ad8eeba85fcf117f1cc286579eece922059491214b70b315e699f26a80af39c69afe5981cca184e15e4997617f18e32cdb2a4d9)
(pk 6 10 0x34ca903f8bb0e765c235472a4dd1a51a52ea091704176d4afe091705b96759709111a17b6bd7f02ed8f50cbf8374bb1b76748d1e5a119d12221e1cc48b4a7c9aa2e239c1ce398858f932cb70399260bb34cb3254d9))))
(br 172
(br 92
(pk 7 11 0xcd82166394a16673b9a1736940f75cd835d45d4ad85cda5685cd03dd735d4b18b4afed48c788795b6945cda114308b18f50cb3b42b69e2e185ecb1b9a060ce763da519731ebdada604382568cbb362b6bb8176c1878bbeb69cebab4e27e33e58c8a84541cddf6fd8173423e23ecbb52ba8e68b3860c931a67b8c0a7e5587c93f167685b36958b11516d16d16d63dc92c6d48ad8f70f75ec35439c2edc947d3f69561)
(pk 7 12 0x3dd156fc0b9b4a5d94363da107b9561768597b1671494fc878bd93f235a560c6047b8b68c7ad2d08ce8c717b59c87b0617f68c32ee6b722fe2feb6b421922fe0639226a8c95a5bd675df3c42d29f833a73b4ac18078ad29f98a738df9a6e9834cc9224604b1a462861976959d0c5077ad26a9567bb1609f9e66c8c597b17f605bf19d60d61))
(pk 7 10 0xa55f4594d0b021e25f58b0d0b020de9ced782ece747d7d11518f69c0bb3551f5f54311f0f71bd5c4604d7b0e1ce2ecb8b2ef2869d810e765d7562da9023ec0b7a738306deb027c8859ad37a33ebe834673a3ec08d3847d815f5a172457c63dcd2a62faa183645d9ce8fb52b686a85d9ce11f42c3551560d61)))))))
(br 162
(br 86
(br 106
(br 92
(br 178
(pk 6 10 0x131064d736f5790db0e6b62bcb4a042ccd3cc12279824cdb1ca5d823c77852669a6d081b62ee729a65db7ae08cc8d28c59ee1e60493ccd30492f27ba2a08f34cbb6f48d)
(pk 7 9 0x498b11a10b9886acb8219609316caf08a926699e634a16f685c13dc5c4ac85f5b10af08f11a2ee72976deaf2348778f30f33dc5d47283947334c1a67b9760bb3dcaf5cc1de42cf310b2ec1267b8478479ca5d823c5708f5f4cd34d570699761a616e8791607a2ec8d32db9))
(br 164
(br 60
(pk 7 11 0x3dcbf86385b9161a64db820b712f22c9b2345fc1ee42c877041dc23d93234430ab3260ee458166378b62f6578ce97d06db42bfb4a0de17615e7b96ee09361a616e5d83cd650b706996e3bb42ce91a35831cef0e52dc342be9ea0beb4216eac8ee8e8ae1363d41eeb28b783b8f50bb1b5756b46645942ec6d5d57d704b1)
(pk 6 10 0x6743b8bb684ac8d08ceab2d285784d8399266985d84895e1e163cbe9a6f68798f533a0f32bc33e4d9a6bcafe1591593c59d234810728235cd5e5a11a5564710668e22341a62ec6d2c469))
(br 172
(br 60
(pk 7 11 0x1a51a10f12ca22acc91a2f6d282bd150c99365d85d85d89b32c1ee5b85b97657b7259579034b260d363cb9834cf7594bb705bd0659ca19732cf10af07c5af26c2ddb965ca197619710f594bb70413f34d650ff32c0de3585b97657b4a1a650c35834d972865d9c16859d)
(pk 7 12 0x37a2ca19a34c7ab4a3321a63ccc5b4a4883c2b2b4a08d595a11c5cd078b7a1f10b9ab61962bc69432c2ecaf6be115e5e96f408b0ff2ec9b0932be116848d0579761260ee2bcbb6841e2deb4a48b3a02bd150219ca5db7abc8024843395bd2ec8d67469))
(pk 7 12 0x930931c413632610ce52ec10b26cbb0ff0bb185b96748d02ecf71b4b105d8af01dc8d34c1e9ea1a56841ea5d962b284d8af1976941fe658698878ff2ecf5035029184af193063326cbb6246b72de8578feb823c2d2854db91651bd6e45957f6947a46f469706155f46e42f62882bc358b985788f34cbb8241935cc50cbdbb65d8d2dc86985b8d31ac16e6983fd7b4dcbb6848d67479))))
(br 114
(br 109
(pk 7 10 0xd21268783350f65ca1824cd308f1fe5d91a0e660423cbb04d9a62ec7719605257734da11930cd0d30cd5cd77675592240d323db92b25c823cbb0c742c19a2ec8f34c6970460459421e102bbaca44b322ca17207f976b286990f55c695f57910085f4bb594690d30bb1e5a15256d)
(pk 7 10 0x5250b0792cc0bb3bc63b26372565ed05252f3bc2bd0b5d4cb0a48ef31c2e45d85c99a096a4823c1cc6f2e49334c2da3f8349a621c2345950f3bccb2ac196ce81a61fda13354904d8145e90d30510352ec735247731c234675493620fe14a1a6d7976d08308bb33aac9963c819663ada5641162b95917920565030b9a1a60e6639e9705b92e4b7))
(br 102
(pk 7 12 0x81196558348488dc97d2a415c892dcf508b03b8ae0ee3f9562162b6056489144775941729f8af42da50bb9122ca2a4f507f11257b7e5b9e61760d3524890d32e408b1650c2579e6d782ed4950c22c10b1d4f32bc5b0af1152a4832dcef0690a491e698c3841ac62ca9f8382cf95323cd33d458c58cb79062c607b2153f2ec2e426c122bb9763b82a49b1d4d33bcdb)
(pk 6 9 0x3f8af32c2e4930459720ef2e4932c41ee56c9b0b10589de5c92611a1de5f49b32c23c5fc469de7a956788db))))
(br 206
(br 88
(br 106
(pk 7 11 0x23ccd1a11a15f46846857d1547906688590aa98bc9ad1651de66834ccd54c2ea5d87b90a1a63bccd0d354ddd0e41de638789a617b17b774b2a2a05f4d326c735fc3dc638cb9a6a9b9a2a8b78698699deb28188698af17b1cc1de638779a62c8aa0978ff0d31ce097345bc1dc2ecdd5d5ed1e411edd9993357d70549)
(pk 6 8 0x3c4a915334c15e5481ce1c9525d83d4699521a9ba1360d30aaee869b726e85e4d305787c9967999a1760f219a7cb726e91ab0832c4fc8333485))
(br 84
(br 102
(pk 6 8 0x5e48d0c3ac615e3bcd35fc286578858db58c3d411ea99b60449f27a8204f910ebf96e69afa09f8d35fd810d35e443c6ccd36e411e2d8ab1160779b665ac60ef32cd35f45d)
(pk 7 10 0x638d302dcf97a40b730e69afed0b0204bd7b7b5a10af18e10b1ed5ec772edb95d416e878bf97607c8c3afe579561f243c3e57f2dcd31631a618e2feb18879a64d8ba1c11537342ec81043bdad0b5225e26c4bcaf6e5755f45e416e7c86982e9020cb17f174d33e5797a442cbcb721762ea2ea08f2bd817b4b717b17b604b6afe0d789265834caf5b48d684d9))
(br 102
(br 72
(pk 6 9 0x21610b58c7c87c90a09f9f2b29ea0f356c1dcbb524b705244fcf534cb7046a7e1491fc3e49f91e699b65989f823cd306da7e429f20bb0d2ab26989218e286166374394fc85524ab)
(pk 7 12 0x156ac85d8ac8564f51cc32cbb2dc34c5d9560f33bc05bd0b3556116f16342d593e4cb03323bcb7125591591593c4d52ecaf20408b4fcb70859871875cccb06910203142cd53ccaf36408f34cdb1761165b8408698510811f21761ba398564f534c49234b72bc89))
(pk 7 12 0x2043fc8d0ac965234af1660af1d7375b901a65987385ed3f26cbb68479017b6bc496849b365650490b315e408dc8f215e694f95f417f1e5a105b85b9763c82dc79694dd0578d31e42bc1e4789a6598594af0dd3d4136d090f0790e60f2365652bce70793fcbb235591c11ea3bc1d43c4792bc1ee578738932fe03b89f91673aca469360f72bc1ce3b81022495e46936ac97602c64d9eed0ab21ee12f5947b89f8f7564bb234b7244d5))))
(br 106
(br 102
(br 72
(pk 5 8 0x14926c2b6a4ac23320ef34cb90d31725587789fb4a1632dcf904795613f2c62b96e2ed4926d65)
(pk 7 10 0x6987785b8f334d6506d96e0c382bcf36956523cd32ac23c0af50c7791e1ea07a91625b821561e6698558779a6be83ccd35943926d4908f1de5c9620b934c56d6105c840a92cc84d83265cb7298af2b28d483e2d0a92b283e5b9035e40a92d0aca0a219615e6c9f2b0bcad68398439a60e65b8728d92ec27e1661acd31c408f34cf32e4ab042d6310c7983bcf31311611473ccf932c610ff1ca1022c27f8125a132cf12ecaf7348d))
(br 190
(br 92
(pk 7 9 0x2ae32d6f0ada1e08f1e5a508f061cef59433e7790f5cc93454d3023c831ce858558e715723cd32ec32c50cf70729a62ee2ee73a165d8a18499433dc2ca1a6498aa77a2a1ce12632cb70750bb2543cc1f22a8be499a619f24c17967c932ec179685653950b1ccaf)
(pk 7 12 0x34cb7085ade578684e505bc6eb72166143694b70e517f69439684790b315e40bdaa481366584d9ee5d85945949b5fc31c26cd354c5942fe659433d455057ade38864dbd01963264d9ce5dbca3c2665fd1b42caf09991571e21eac9b7ae6b823c8698a187048f1c1154c75bc09b1ddc119912f5d4792ec1546a431c2ec22c6915e4db822881767b85fcef34c9b1b4f1524b1))
(pk 7 10 0x17114334a085922b7aeaa482dcc701cc931e4af0734d28878bd8bdb425791a738f25d81ee5d95e48ab219917f6855902ed992ea6955924402ec9b55cb98f2e68193214bfb42bca9258824c5bd0b2bc1262b2d2a2a69824caf03995e5d89f8abb4a0810e657976699ce0b9af2699de2b22bc2c6c79732dc2ea23cbb05e4935cd1534cf72e51d)))
(br 176
(br 182
(pk 5 6 0x18b364ad8bf87c8b9332c388799334a25e19a4d863cd32e59962d65)
(pk 7 11 0x34c05793f2351510b564f305797b6640b94fd811796c42bcbdb330aaca0f9172b99490b886c8b30d48d09f8d336c13f51d9929279b4af2b5a1721a6245a50594915645949b1591b41b61b6b2b4a2c415e6c8cc8bdb7edc91a7cc2a069af65659b0b913f5ec2e5a559515734cd0c0a8e1622ed0b0a3b02302858468e38e6302b7af6d781b246b32a18234af09f96e05bc732dc8d2bc3727c9566687b82de5b95e658c715b2eca5694dd))
(br 186
(br 110
(pk 7 10 0xd3176a481029f873ae27982bcd90d90872bdaf32c5bc42c930c5a163998e1cd6641b2dcb822e659c7710b1490d96852f02896e5781ccd90e68f207336431c797045d1fce52eca50770c754c5bc26ccb0af2b669834d67685c1031d970d32c5c11432b6dca921475ec5bd536a4a9)
(pk 6 10 0x18f0a564ded7041c165cd09717b5a9031c65b82065a16b7b72a485d8f10af34cb11cd1a10858a999636ca5735b90a91b319728e579a63722b6349cad4972be85c95b0789ca2ce55cb96856d))
(pk 7 11 0x3585598e16e26ccb043ca90af0579527c9a66e9621e615e1de1deb296e2ad490578ef0ab0ae69b9a0cb9a6dcaf215e15e65ada7c877834c11a65af21a61a1735af594ef5242bc5f4b699619611a579de07f26c2f24695e699f258820ccb0c7065ac65b9ba10e11ea98b734ca93342e45b4a91b6196342d2815c1dcbb1972c665b9ab88d0ada6e85d812cb726c55820caf0832ecb133485))))))
(br 178
(br 163
(br 105
(pk 7 10 0x77af613617d1fcaf0ad15eceaae1793343e4a9b020ab64c35e57aaec59ea0669dec5812a798588b915677afabd834e6a96234e55b260d56cc326a490e9fa6233a62c17539d992febb8cc85a4c91752e4ef64c3245e5b11935845e5756041cea48d94551d)
(pk 6 10 0x3944c4cd06da6209b474d917b077b3ab7836d312c2c099a9f85858109884c46cd8b6bcd53cd57077831645b4ad79e6b787f83647339c2fa669e6bd95e18a2ee6a85b9b21772e42b4c5049972778b78d298a5ecd9474f7))
(br 164
(br 102
(br 119
(br 86
(pk 7 11 0xb783fd875b41a6c396f5dc70458db16bc2d21fed8902bc8704c91c10c39fe30ebeada2de1feb6bf21f85f4d336c3cc58cbb12317b3ccaf064de15f4d35dd9d0c3ada1a65bd7707f2c616f705776bc6c458af219360c33279ade18e1067fada1623546656d58c15e918f315958c5a46a9a6bbb3a2784886909b0ae698ac88b5e471)
(pk 6 8 0x1230918ae6a97d159179053675634dcb70bc9020c71764790a08f31c2c65dc9b34cd52c42c426e4d992046902588e2079b326485d8891259d00d64daee5888d354af))
(pk 7 10 0x2fe08b61cb70b72de11a11a6aaf65781aaacaf609b61c584b9826cdfac2c39b6b6a7e17f1fc2fe988adaeec38ada7e698698699361a61a65e8ad36c31c1aa699b607f34c639562c22c28789f88331cb70b085598e15315cb09a6ce9660451aaac95a489ca27e0b720461dc115b0812aded34c3646986995ad882ac7984091a5782f657aee1cd61d6309b1ad2c5691870bb5ed312dc15cad85dc8f244d3354f5))
(br 122
(pk 6 8 0x1622f40bb36c54c5d9a65eaea18e1225d8638bb34cad0ba9a52440ff26c9105dc795d408f64cd31b4ad6b40b12ed775f4d5)
(br 142
(pk 6 10 0x6d45434c1363083097634a0b09361cb3a489ee6d8454d30d32c25d9ce03095a698428d33bcc90428429530bb22a26e3dc856749b2f4d9)
(br 152
(pk 7 9 0x54d1534c2a6454d30ff2ece70d30bb10a779921931de6384fc2b458b3a8a9a62fa5d9aa0d30ff26c44bda15322a362173685ed5b4790f0844bd2ce8b6b620bb3fcb7b422495a3421152f41b9455a705ecab15d6f2dd9d354e5)
(pk 7 9 0x684d50365995856d0639ca1ca6a95a0e769431ebdac2079b3a5bade5e80b76953f3542da5bcaf3645b415a59ac616d1ccd3839872916c3b4a0d2966728489deb798e0d95b42dd630be9aa2cd7b0d92f60ad1b25bab20db2b56d394324ef2ecff)))))
(br 159
(br 176
(pk 6 9 0x1876641ad7a4f90db11f0d330edf9e6cc99ab684559b04559b734cd17b2dacc834d8f0b96040f363cc0b9a6683cc23ec7b8ef0adad286959967559)
(br 172
(br 206
(pk 7 12 0x3320f34dc1e6668799feb6b1e38258c6682c66696f4dd99085b72c987f83966a8c913774cb71cc26e57826ee98e67fb823ae1de75cc7077a6e2bc346469fee083fcd519226ee9b725d8b787386691accb26d2b060f35bcb489b9696f57f)
(pk 6 10 0x31dc11810ab0d7b66c0b3269869dc11cd0d32345bdc16857f0694e50db1e615622477335c156c734e081cac1b827f81a6c7b82ccada0798d2b065fc1e65cab656b820335a75ed7f34ae69aa34a60460460d1d70575))
(pk 6 8 0x73a3a1bb6ccce8798b961d6d0f32c69b82ec216ce8bfb66d08e0b028e831e669736641920db3e4ab1731b6364ff6659d5b55b)))
(br 155
(br 172
(pk 7 9 0x72b32177664cd58c382ce81cadcb3acc8e69611990af166e08428b315e72b3ad2ade2ae3822e5750ccac66685d5cd1756756f06d99ad98ba82ed8f246ab862cab33a09548cd90ab36d6f694c50c91bd16f694cd11d0e5172de82e4bb1aa1232bc60563335cd2b455c3956302edbd0ccb06f6ac66685d8af0af704705990e09ea0d548caf6956f674ef)
(pk 5 8 0x31c2ccd90879b66681e6ceb321f27058105ece72ec8782ecdb3bd6302f69195e6c8778638bd26cdb47557))
(pk 5 6 0x3943d46d8b99ca6388a8cb866b3a3f8c085f5c11c1675b961cd3)))))
(br 164
(br 186
(br 172
(pk 7 10 0x1566583c98e36465cc906c96e176a18bb8489aa1127295e6e865c85b4a2b637254cf115b1535e4e56f43c4354e50d5664355c101aa3c9ca5b9fe1e23542dce52bd9d2b426c1365da6e0cb394f109139a1ed6a40bb26c917059d354454694611a537235256dbd3959b13719d0d4b2ede878bba72864d972dee0aee10f2b6698ff54cbd)
(br 220
(pk 7 11 0x394b72f45ec17a7296e33ebeb7a0b7bb6e082f5835ec2ec5ecf10c92a4306bd97aceb520bb05d8f26a9621a60bb1e42b63cafa0d364c6d354ad02b6b49aa4886986a8ad8adb26699227882ec6d8bc95b34c9b1842ec1aa5da861473c4d31a40b79533dd4336c17767d472b6699525e854ca92f633e60c2ec2ecf75bd43374f5)
(br 190
(br 152
(pk 7 9 0x1a60c96045bc34da92a5ed1dc0e72a47897a1761ce6985d8778d3154d52c434c34c5bc30ec196f674ef1dcc97046a45d8e098731c17b3bc6f4d499d67cd351c34c6a86bcd30d3324f10b1054bc22f669992778648d32b42f42b5bd0d52c4f565d69)
(pk 7 9 0xf88c3b8218326c7286cd7b2ec3c41e264936116b798ed48153734a96a42de16f76d975ddc10374c729419f34c6e95254da92042a432ed99760cb2a40ab2bca92ecdd05d969664155a902ec9b1e45bc3c4af16f2ed77704d52c4f5))
(pk 6 9 0x6c865d6d6a41ce5d826c77364b70c09a628e78819263b023325d8ee1aa1a6324f10649a656ad2988374bb07897a6986956f14354c810352b497605db82176b48f2569aa0bb50cdd2c4f5))))
(br 190
(br 210
(pk 6 9 0x558f205daf63d4953fc8e87286a96f3fc6e44bdbd0d7b42c09ea04d9ee56c3246d3551d2b465c32472a5e0a96e42dcc90bb36cff034c791aa64a3ace867c31d873fd61)
(br 258
(br 102
(pk 7 10 0x5d843d875b48926c2a6639521e21de15e1b6699a126c890699de548921ba0e4aee5b42bcadb52c3912b0834830e5ec9b5dc810c38ef0d306d6649b5dc26c26d870698aa7b4ef4c4b13543bc72854ade1970e5685231772da77b0e1922622aed0ada1de54864864ada788409c91c90c9162cbb3244b3a2f61e2988325991e21c9674bdb2e1433bc3952f6856d7b4ad)
(pk 5 8 0x1871b4d306d3c4ce830e698b4976369aa1ca06a8d272857ce55bcc70738e55ecbb3fc1613242ecd51b51d))
(pk 6 9 0x3941de0e55dc9b2240d336cef2a4cd0e50a39a6394cd5843328e8e509b1ea11e1366845904daee3822de1c9eab4826c136579debb8e09a10bb0bb26c50cab0e4f5664b1334d5)))
(br 182
(br 176
(pk 5 7 0x34a668bdab217617b50d5909f99a0d2966bdab28fb7e1876a458c675877d583)
(br 206
(pk 6 10 0x3942feb1b0617b3fda110f00ef204cd684ff5ec1ca65d5355d9b199058b328a8cc85881dc9b6fc3fc78b2f028bf8bf88d6fc09b3c43fd995fd97058b82c199ad6b0e30e324364649fe1e21c30668ff725a760d3f565a5)
(br 216
(pk 7 11 0x5d9025e86e962199214c90d90c965de906697a19a5882a68e9261ba334ab02c4cd3bc664a99261a90a0da10a6d8a9878ac632ec399a027ec1956e1992d295ad68cd93f1631a54742c41de668e52b59931c48c3340f35e48f99acd847d7f179235a52bc17f7255f58c60d3f3fda1)
(pk 6 8 0x2f20f17243fda10e50feccabe37a19a1ca7fc0abd83343c5976b5871a50db32463cb9865c7f1a711f11d4fdbf2ada556419a9f866b4a2163bc1e4e511d36cc709f9b6394ff685ed))))
(br 142
(br 210
(pk 7 10 0x18e16e7b95618131cd309fb062de5586487a9660f724460c664bb0733dd2f056859324ab6bd693541521db39a54afed7816eb7b5e6486d8d92febcb620ff1a96656909ba2a2deb48b78b7b0264bd209baf2ab86c87986a9de16e7bbdab785d8af0bd16f325811a71370d539c3bda72ec354f760d3f5659d)
(pk 7 10 0x2b22a4374364ee9c15643bd810d55a5f50ac9ee2d21de7b9922de2d2778bb0bcb427b9aa0585775ecf737458c112ac8c926c302d09526cc0a428308d90693540db1a6b097a2f65e424569354390579aa26e5841b67bad25e82bc2d21c9a66e8bd9532d26a9622a8b79811c90f75bd696842862f6c7ac232e1a6738584af37434c34caf1bf0d370cef3556977515))
(pk 6 8 0xef0ef36cd52a62c661c5a56f0f332e1de2f4bdad209b5ed616e577054af20790698bd97a6a8720ad6643557b775696e531)))))
(br 152
(br 186
(br 163
(pk 6 9 0x738739663953f03bcb93541775a4d53c41ded08cb394af067450d9f5f47707895a11d4fcab8beb025cb3235a3946b435ac09625caf21aa33ebe8be8ef2c433acc8cb87782a4ef74d9d5f5775a4d3)
(pk 7 9 0x39c6985cdad2de05d972b69a96855f10b0ceb52c1816e73b42b6ab21221b6b78d68b7af21ea314b9b52e985d8d348c5f46b5690db63c2debe9991ca039cf16b5975a59d58c3941aa57869ae68a86858f0c511d2e43828e9aacc98b2ec3242f4d50b999d66c675a934cf156543))
(br 182
(pk 6 10 0x1996fc1e25686d831644b92d8972d095918b2ae2aecc81b65cb321bf216ddb4ec087398303960562c18ed3b02d0b62af86d8cc9875cc58c62d736c42fab1b3aa188f8d317f32e0e1b3abfafab1836d1f55d53)
(pk 7 11 0x1431ce6a8ac95331c851470d354c2f45c415e3543559f34d990a19deb7a8e1b650c69aa6b4a2a30e2be5e47b56f58c0b1334f5067db93545dd9d58d6906a9de077ad266af615f67cbd87a864e151ea6a83bccd0d502a9aa77a2acead269a8e0f142c65cd354d7d)))
(br 172
(br 155
(pk 7 12 0xb190a27e27e5d87c9793dc4fc55cf735415a6286d8d50c5374374c74fc0e0a466a98a7bb3ad285dc6da1e07f97669cd519d56d3f08e8af74c2ee63a46b78ad839d83674bc8b786c9ce19d2f4d57045dcb931433ab1887b2631e0af7059d5bc2bc0d548c617042ccb9315970d52f20e55dc31415e3cb4a6ab3a19215e31cd5474ef0bb08b0cbb4e5d9ce34e31d9b1ba166157704d498e16f6a44fdc12ed1d57d75)
(br 159
(br 186
(pk 6 10 0x19d3521bd674738ce8e723accb061de42c47469ce721ec1b1618f073b82ceb4a10a38ed9816e5c9ceafb42b686951f3821eace817a5cb9a07998e1366995a3fd9d66c0c747cad42c0224bd7b4e0b4a5a59d4755b)
(pk 7 10 0xc58c598e2b6698ad98b0ab2b6e09aa05d9aa1aa6385da864281ded38354e70dd69cbb0ab1de7bb060c19812acbb0e1b06604c71a734d5b6959d1a10adb1ecc82e2d0aae11f36c8507891d34c31e8e9b65e82bc34d5b63c0f72e58f06297673a3eb08df81fe3e48e97ac7ab61ce3dc3e48eb4e19a1cee0b1623a39cff60d9d6956d))
(pk 7 12 0xf50cc95e6a99d07895e47c47c66da90e7073a3e23ebbb7ed2ac2b68cc8c5af219d6a597047ce71a61771e639ddf2bcf118f11d0c7b82bb9760d547c5dd8f2bd995ec5e41a68a85e8e682bcb739cc52ecd50bb1a60bb15e7397a78ac61a93546646a4d567c5b433ece98b65d773dc3c43649b1530c795e6a95a11f5b4b90bb0c797673b061a61a66a862cbd39d9743d75)))
(pk 7 11 0xa3aeedc830ea191e1e651c2f6a1a3e14734c3e4e514361cbd26c1aa39c2f48f8cf972bca86b18a39febe8c385d9ce1e61a623ebdb7e10f61d833340d9335bf17317366469da51a90d311f69da564d5b07a5731a5724cd0bb072ae6c98c799aadb5a9fada1ee0579aa7b84559d1150c95f58134d470b197617b454d350d1d)))))))
(br 48
(br 172
(br 206
(br 86
(pk 7 10 0x9b0b73d42dc16f31cb72bce5027ed29a631cf50658de07342cc72bcd50f105798e18e286579de2ea234f73542fc6946f19734c2165798e729221931e66683d466aa6699121363d4728176a1834cc73ccf506f0a19453dcb70ef3ccaf35479)
(br 87
(pk 6 9 0x23412a8e84c4a292a469aa1aa4fc6045a448b4a8e82ae50c9b6948d3143023c49b0314d5694b6a7e16f1ac33c5bd23315370395610c5354bb03dd9b5d4f150cbd06291a1961362683bc78a9a6290219e14d2058f224cd)
(pk 7 10 0xd324417a6a90e11d3141120b24699a678364c5065d6331c224604ef4fccd2dc4fc19a1a698aaea985b826272a926798e13f1ac364c54dc3721372044dd9739ca9aea7897a4d82349117a1220f21ce3998a8e8b68c5334ab)))
(br 210
(br 166
(pk 6 10 0x4fc2864d843d7338e0f727e5595e27e8fb1e073ac262839d7347d816fc18f43c3148fb3ec0ab61451715d59f0a2b16ab8d39455ed97)
(br 182
(pk 5 8 0x1653cd1f1972ae216baaf218b67c0de99e8fb7e34ebcaf6a18b28b295a18b0f31653d4492b45956734d3f)
(br 142
(pk 6 9 0x27e6a98a14a15b23c355450d350cb92b45ec1aa56a8a0d5314354ad4dd7908d0a299936485056cc5a7e6995a0ad66417a56b7a6ab9a2862f22f23d4d971549)
(pk 7 11 0x42c525653942e4e085782ec7ba8a5cb721452bc64c64d3f1cd653544dc2f24695a0b7a4662847d7b52458435469b1e6053f73459450cd50595234dca198a3160b71ac2ca66d233153703d50f5e421ebcacaa485e59b50dcd5d4bd15702b4ab5ed490ef0f534c2b4d99e69f855dcd0b79437353f514cd))))
(br 204
(pk 7 9 0x50db93826a89f981292b2814a6c87c8ad9deb0865cf90ef454d5734382568698ab292585dd594cd0e717365c7143d456993705750dfac21a615abab82b2a3a2864fc3cca1831cab19b14965cf334c5ece57b411f6fd4318f4fd6115b5d56d)
(pk 7 12 0x31e1caa4863c50ccfb16e697a5345141c926ecba8a31e1435ed9b14367d757345ec5ec15e2e4ad514d50f95d41373356313755cb686a8a48cb1630af172dc9aa56a8a1453e57565c0e52b5af2da1652b4baa921ce475370d905b996172172b29aa56a8ac9b7abc8b3866ccd5843bd370a49ca13731415f66c6b137315cd2f426ee0a3aba8e686ca3aa2838ab098a27ec58b18cfa168f8c786291f67d5b53581))))
(br 184
(br 162
(pk 7 10 0xcc82bda51a55b4d909fb1606c99ac9ac20858ef664cd4c54718b1431960d9375a55856f14d18b23c17b21e5d99ea18b98d8aceb683543bccd6653165c2da6c834a5c95a6a832d570d7b261e24dd971435f5b958c1e41026686948e90a6a97211a2948e96d365991b11aa07b8f311c2edd72bc3dcb90bb3d4ad6f579)
(br 166
(pk 7 10 0x65c1a52e5973e41b2d287c953794a1b9201f2c3adad88d8b3acbac60cb3bca986c9ce7f8d289fb3a5a42aec0ab6316143725cd1a76946947c969675974741b93346e4ef2e42a40de92a5cb026985c8d52ec2fa578bd95751ccd3e531)
(pk 7 11 0x23ea1ac6be8a185bd436751d03fdbf173042d991f2d2b26ada7eb68c08668b92b4778af82bea3b022a67a8a99cee285c85ca861c4d55f418b34dbd069a8e475995d41027a8a99ce0bd26c568f50a918e7799a0ad5a4d567531)))
(br 220
(br 162
(br 133
(pk 7 9 0x568a49ba0af3e4d506696e0ad2e41fca531c2b41ba5d83754931ca511da705e4cd08f364af13f1767382b52f14911c30ed286e8ad7a46f31c7305b833c66a62579e6056b3abcac6bd857834aa689891a579aa1aa39433c6a89a5c80d7b26b1af21b2ce9366681e65c9aa0d531ce52b565)
(br 121
(pk 6 10 0x19d0c7334d909b0e637eb39ba15a33415e6c82b4f75e40d92bce70e75954759c2f26aa62bd85c86a98e15e23432c9f8bc8bc996579f20ad24430e2d972b299a77837426c8d2dc0f72b4af35466c5bcf733d43)
(br 85
(pk 5 7 0x2e5731ce37439d7b04a9aa1aa5689f85cae6a69de14d2bc1ba528af33d43)
(pk 7 13 0x4fc26c39cff20d930870ad594b39795cc1b2bc837a665935f426c394ad5e4b765c26c26ccf06a81316bc9b33ddb674cb87881364699eceaf2b1af615a0b9534cf02f2b2a6eb1815e7c96e4199a7783e40af2dd0f354f709b09b15ebd85d4dd05c9aa1f26e9ee8799ea18be84d86f4ff0b72bcd515256815e7c96e0a90b73e5af58ccd08d0a50a914ab199a2c861c31d932dc56c39d792a56704bc56af2b1819d58ccd5e4ef4c4cb))))
(br 152
(pk 7 9 0xab244cd04d9e239c32c692f5690bd8739a6a3861cd354c674668ad5257d03cccd16f2ae72855d8b17b5f4d351c216394c706055733cd354c0e7204bd05bcef204cd5256507c99a0b93c42bc2e5870b93c4cd5f431439433e1cab29a6187594ef62cb96054d)
(pk 7 9 0x5e86e8a197acd865afa28e2a617a0bd5d4f951d815945e45eca4afa0a3af60ad334ef605650b385c9e6b29531654fcbda9a7f89f8a1afa1531533d57552417a5d95327e0e51ea5e8674e51a73bccd52565073ac250c334c5aca0f15a59753563)))
(br 124
(br 166
(pk 7 11 0x18a0bab1ea286797562cbe97619d5f43bc2259d1875956d3343540ab62d9d475691451656c45a42f658ccf16e1a6558c39632bdb133431e2f6eca8ad2ac20d92542dc559220b71566683354551c47423d4556ca906f4954c42ae3a82626992a1e9de04899a5b84c4d32ace52e581)
(br 178
(pk 6 10 0x988474668e69f86a82dcb9335452ac19a10a5c99e0d947403b9e658cef4fccd2dc19e6993f16116160537067a8e43d532f49b09b8d2ac29f88e88e8e619a7aa8e0d94740ef5bc8f0b7224cd514af)
(pk 7 11 0xd90b73359d0468ef335795143746696d0c50af0cb15e4699aceac227e56c08d3359d47435434d1d03955754d6d4c4374b68c595318b51c54c1ba54b3aadb020c09ca14a6cada0bb1966ca3a33a26c14aabb3266af21796943742bcd902248f2bccd3cc26c5da86b0a8ae282c6bca860b934d470af9a651ca9a620b90a5334e50a9143664dd069599254d55157d)))
(br 64
(br 244
(br 204
(pk 7 9 0x16e2b4cd0ce99a2b57d0e507295a5cada057a2a2251d2dab08ce83545c95a31e55c6747a9b266af20d52e4365794741aa5686682b59d374890668ad354b95f54511d06ca8a1125b99a2da5c86286ca3a10a1726a99a578668c52ac0d32e4ef0b697211e559ca1ea2e4d52b565)
(br 216
(pk 6 7 0x15355c5351f0a6adab08d90dd0449de668a284c4bd0cf3359d59419a23e7faf60d919adf8a191f75d875b549)
(br 206
(pk 7 10 0x28a61cbe86e8224ef3356152437aa489b97d58c7a88a875d370ad525bd4743368e8b982b5656bdbd4c419a54818e7a8af07995e469aa394ad5157914d10b2ca778c385e8224cd3bd650cf9490f350cbd0a49e266afa988b08659ce16139cc50ad0579612dcef334314398ad3540732dda5152314dd47569)
(pk 6 9 0x3754303c4ad4c5690ef1ca2ae5b4a2b8a147594a28235450b9594ad3557903751f5b4475690a2b8a2923161ea4754934c7295a0ab9720af0cb3d5d71572e4ad514d55e5a5))))
(br 256
(br 204
(pk 7 9 0xd95e45b43359d5240cd3bd9d58447419a8eac219d58455c3bca4a3a15aceaf2a2b8a17219a0cd1e22ed6d2b5495f452444877a8a0cdada2dab1b62765bb1530a39457758b1ed0ff14966ddd5b5bf02accd67419a314ef16d394ad6f565)
(pk 7 10 0x23ea694542c16561d4d06eb92a28a2b3a6c8cf83345157d0a699a47d6d7259d0bd97a3342867a856a8aba8cd9870cd23c5ed430dd47d6d6c5491a514d1653bc13f39cc50629562c86287799a375c94759d5a451ca285b56568c2aee28a2acabd8a4872ac63d42ea2ea8abae15234d5305e9ce19aa4ad28e8568778e5335456742dae282b4e50e510a66a8a14958c2e4394cd515656c579))
(br 190
(pk 6 7 0x1312b5bd1610375c52b54972447c10b354b91650e5514ad5e5b104c4a29aa5c8989492941723553106ea921aaa2b4a29255c50c64d456c56d2b599)
(pk 7 10 0xba85d4a2af2d88525611733625856d04fd736cc172bcb86bab32292d28bc8524dd33219a36269557292bca8a292149514dd02b4d54c51d5d423ea485851f6c4292d28ab8aba8ad8af2b6b8a0c995aba81ca335971af0a498ed9b2656bb228a5a45241a666bb2bcb4a14534a33451c69545366c98bd8a2adacdaf2d88a287784fcd33d5b31790e71793bdb34746c5bb0ef2920b95e5b10ad355bd66565))))
(br 52
(br 244
(pk 7 11 0x2f56514d2d20f52e42e44aad218e334b4a9adeafa08f9ba0cd5b4b902e92a30eb683956d04a9a61cab6b4639b7aa6809b294d9172a281de66972b08698b69491b2d38668d32b64c43351f67d4d7158114d1615f43948fada0cf534d905eadaa4b6209ba3a0a4ad278a625e8bc8bd09117a8e8788dd334ab0dd26228a224cd09108d4c43542166aa625e84499ab497908d095604d92bc0933743357951433433461d453654d2a59d)
(pk 6 10 0xa28156668a96744741ba54a8a1365342a5755f5c10cd0f11561e25e83754d2a56d07a97abab62a4867da302f4f55d5c108e97a1e22a45599acead20b917a17a16d594b9215b104d97a17a334a967579))
(pk 7 10 0xa6b4a15ace8254514dd29435414aa49ea14a18e6e82ecf50f32fa579aaa295a3c8568788bd28ace87a81ee569baa282f5650ad28ae4adad285e825ec5b4a1e2ce99ab486e8728b69ba568374674b29de5b8b096d294cd664890514b72142ca4297a14d2342da4697a5785b4604dd51410b5b442c4d6054d294d9)))))))
(br 188
(br 162
(br 102
(br 105
(pk 6 9 0x1490873bc2dc67826ddb63c31e3d4cf0b399ed9af658de70cf03ccab23c1723049b33cf50f332d9f0f315a11a33c3cc2e4cf5649b04d99e19e5ccef2c557)
(br 177
(pk 7 11 0xce9570cb10b55dd716f2ae5f855cef16519655db31cd1576757b0abb920cf64c55d7b0b71b969cabb2ee6855c4bd7b0cf033d9f77db965c8d6743bc78842ccf55ddd20daf05943948d33d970b28f15ec59425ece9a75ec2dc594cf774ef2ed37)
(br 171
(pk 6 9 0x798678f33bc3cc2bd0b08d02c91a1e64293619e529b221619e4185882c4cf2046948d3ccef66442c42c830cb54ce5)
(pk 7 11 0x18120cd79e6046b4a7999603d99626e1493c48533cb316716f15ad785881a4830ab2e41a4594b933de121463cce859d650ad675a5304f35ec32c32ce50cf1af6cd9906797e19e2fdaf0af1fe9b96625e2ad4310b2861433bcc10cb056962a482bc8d674be9cab79761960b90a53648506ca165cc81664336798a48cb1cd704e55bcc7))))
(br 142
(pk 6 10 0x3d2a4837aaed29531e434c214699de1a65bcf72c434c34cef03c89a1de429ee5c9aa09b214134d505b9ee35426c216579aae69e61752142359d2a41762cdc5294d9)
(br 86
(br 106
(pk 7 12 0x1151bc2bc9b0af19326c3d4578658af26cf1674810469020d31c57d5241de468e52e4078b2e21e3fcbb23464da532c2ec8a83cd57694af0c715e1fe64ce505b9a66948a9eeb28699a50ff2ec70406a12481234f13d41cab78f11571e25bc32c7a9bd64dc10f50ea1ee2ec7a5c11dc7a46c5a12e5a55f417628865d930cbb2633ed2bb209b65da10d31762881367b9960bb3d46590e0f35ecaf3c48d67479)
(pk 6 9 0x810a50399623b8f22a616f21c6041e4bb594b732c16260854c7905d956609ea16559c5c45958b63c604ab877acad287a9650549ea4085b8f32341e432cf12c5bd0658f22ca3a8728a92057d2e4d3))
(br 182
(pk 7 9 0x7c84299d1572ca364b9079ace1e62f643da159439c5f8b955cc12341e2588c1068575294196738294c764c18e678529ce8a9822e86c859d9d3c42e465a1e0ce9e2678ce9b27b817258ace332c79a646b3615717660839ca51757d)
(pk 7 11 0xff0bb0ef55c2cd7b059859a16bd877996b795e2ae1ccc980d917b55ddb33ce52ec9b0850af0f126c4d06a0c98f11349b34c0136ed8f2739767a82cc490491641a9e2659621a61a639c3fcd92fc25eb1819e7886a5780be365b9214f532ca903dc6643dccf2ec1ee4d9e22de19e19e8584d9ee5dbca269622957d)))))
(br 164
(br 86
(pk 7 11 0x17556417a4d854cf13d467422a5d4f14c469469515474234f53548111d098aea6a864c33a18edeb26b2a62729620f104d902a982051d56cd32a4246528594bb17d5bcff0a532c1e23cc9b08d3d4d30395756945f4f5055d591e91e96cd696951d35479)
(br 94
(br 77
(br 56
(pk 6 9 0x668baab24745d42eaa191e1521e25f4390cf0cf2a47f4c41654c457d1d2045645d5313c43c45ed433344d7343947f9a11c932e1ca3c448d5f77e1506f5531fe548f17142a6788ff5d56d)
(pk 7 11 0xbb1e234d750b117519a409aa15923a408334811741a433c349520851a67982e84939c10a175312b2789020e8789b108d0f120437a408ba1e242b3a38a54d755b4410469b205d4393546d2c42627888a87a833a67bb2acaea248678cd1742347b8ba9e215f4c457d1d45415e798f5334d52044d0ba9b21fe3c42e81e2e6aea2fa669aa23a19a7989896d3c48520417b215c52fa0d36e5752a465))
(pk 7 13 0x5886986999e408a99520789ce578788cd34c3342dcd52acbf0f11ea29439c788738f158c39cff2a4cb0baada2da2f62eadcb6615ece85d9ce0bda5e579aa34c11a5d8799aa34c690b799e1e27f8789ea249020cd58c35434cab21c7f96214a16f204af364b3))
(pk 7 10 0x2eab68f22da34aba9b223a2da08519646a3ad095216f4c424658c2acd33956d064ce517b3c56d2342fa6aa3a5882b2bd9635941fe58d650a915720478ada0d22ca342b690217b2beb696242b621e22ac548788788b19de408234558725890ace82b2bd96359434c34c34d693bc394136268268b209a2627a902ccafa069b3ac9963594b1354cd)))
(br 161
(pk 6 9 0x11f67d7d0779aa2c669a3a0cd16f2c6579de10f26c58c4d95e2da5d58f0b199a1e2ba9ea67867d4719f5cc0cd5a57d1675d4f534d31047c47cf15b57b0f30cd9e267843d9b11f62d971c357c0f16f50f0f15ed8f5d559)
(br 163
(pk 7 9 0x19334c6ccf7474152334d3032ccd37acf96f5f41c33c57b0f355c26c162c09720f92e47897a19964c5ca3a69aea988cc8a9a625d442c6fce68deb5ed9b0230217e1de69a3a7b869db3069a3a7b88e9372bd7b0668569a6c5834c0cf334d36cd534c439c69834cb93bd1d55d65)
(pk 7 10 0x39469ccbac6216b78d3034cad11526d9706bccf34c34d975942fcc0adaab88e833563039d7b1de5d87383cc314e726cd947557594334a986756f077b7a1c5354f755da50cd1233161af62da36940ad394cd58c1ca56961605651652a632e1a51e59d3542ded1863daf65c3c4c50e757cbd0ce85d95a6a8d94757556537)))))
(br 216
(br 164
(br 88
(br 143
(pk 5 7 0xb08bdaca1e21432bd7b0ab1e6c3ada13639c2dc26c0711ccad31cb3394ff)
(br 161
(pk 5 6 0x34c5bcdd4745bc5bd87514684c3ada1ba5bc0492f4cf3d575)
(br 89
(pk 6 8 0x678679ca3543551d0e7056aea5b4f1026cbd1a43023c87131ce53fc33a29ac096d3c43fc3fcc715f34c16e638d31cc469ca6686685eaea19a17abaaf65b4f5)
(pk 7 10 0x1ba5b5a1063cbb3956526c1375ec224ef59433c30e449dea28cd9875b4cd05edaf035eb29cabda465d82b4c73ccff09f9a619a778699ba8e8216ba97a53465ca6877aca668b190f11d42c28ac3856aeacb855d9b015666a4672b0eb6b3a1875142b42f4f50d55157507aa8ec096d7048f))))
(br 208
(pk 7 12 0x34a0669125e86a8bd19a1caf61311311451e4bb3546684d9b209ba3abd83d4668795ecb30778795ed317b48d1310cd0bd19a98af667826c1363c95a335450cd0d31e531394394091b3ecb9febdada1662542b4790cd0852f43fca285e8cd0e4cf2a581)
(br 220
(pk 5 7 0x58c67466a8a1312f40af234ef3345344c433aa29aa568f2b282a4bd0cf3d40e55bcad51575)
(pk 7 10 0xcd08d15610a26230e136cb90a7897a30e30e29a8ab7e30e1febdb2e54ada026ccf4c45bc8902de7899e98866ccf3fca92f5751452ca11266819ab09125ebd20e72f419e7799a19a0cd2ad870cd0cd3fc262cb9e207f97a2ca66b3667af6b687f86e8b28a387faf6cd83c4f507893639a54a62d797a67aea23a17a224224ef33415aa286689897a1cc1ce5e8cd2359d5940ef334364668cf3fd7b06c8ab99adf99761d6d7a481))))
(br 124
(br 162
(br 102
(pk 6 8 0x10b584f305b8cf22463c2dd3142d630d7936156b797608f2bc15e798cb2a55707a98f79c675630cb67c1963f90b61c1e633ca955cd3)
(pk 7 10 0xbb0bb0cf2cc9b046ade1733dda52bc1664d8374850dd5bcaf1c468424c2bccf62c3d5432a450c34c2ec6e9ce32c9b0dd2bc32c33c124dd2ecf52c42ca2de2de5d95ebe8b68659364680cb39c7334d1d3041ca5d850cbb0b286053124c9534c2ca254d31572ece50f434ab88262cb9a6b691a1665842a495474b9))
(br 152
(pk 7 8 0x1766a8d31970e55bd4316f0bd0b9604d351c172698b9a86056b8aabaa6b68326b9a8e1ca3020ab1c4cd34d535941a6628698428499a6729721ce1573025c9a65482eacbb165f4bb1570b697232cd318106793619e8fada728b286595216e0b95b4f32bcef3354d)
(pk 6 9 0x16d054cd32dea3a3a19a55c4dcb0a7e1731ce15e3bccb13f13669a3aa3aca0a931424c2da8fb02728bd85985856534d8717d0bf0a933d5355c5f430eb8b2e595633340cd61d6116151c62c126c59a654d974754d)))
(br 108
(pk 7 10 0x4fc4fd7117b27edfada19a16326c39cc555c1ce5d83151d4dc3cd614fc3343dc4fd734754759410a5b4f102a55704199e234af3cc15e5b4cf58ccd0c597234e5b8548ba8c588d5b4b93cc73a3a0b72e44688f936066ae2ce8738cd1a12356d2a423431c234af3cc953fd4d)
(br 92
(br 220
(pk 7 10 0x60432eb1a9a19762c0859971a57123462c33d97057b5e8589a59a8a15a3661e233e72ae6a68408ad0cd5357d0c11573340f256826d7b33cd3061caf334ef0ad197734e5595310cd2fa27e5ed4d14d58c0678d32cd8151c34ac3aca1a523c0f134c4d2cccd51561)
(br 212
(pk 6 9 0x14328ebe861c3951f50d6d197181042966e68cbada026b9acb8b894759cf5334286b083ccb35cd1d51412a5cc47a8a0f7354f306691e2c6187475730cd604c53bc0cd2c51f061d1f5b5973954d)
(br 204
(pk 6 10 0x11d072878bba56b4223e2e6cb8ab9436856d2c223a5b43d5a10f31ea16d3d56333433c668479a61574c4ef0b9ada72859d6d0b3adacb9eac983bccbae68aa8a28a1d34756108ab0e1c12cc1156cd8759d455b565)
(pk 7 10 0x8a94317354c316b882e669ae22da4299a2c634c2aeb68c79575c41d58123c5b5312b545171034a62c088f99719723ec381a51f11f0b11d5a16056d5345f450c5cd8b5b418b5b5732045f4316b9ada588475455bc64c1a64a86996614d2fa2a962c0a8e0bd0cd2c4e547d61))))
(pk 7 10 0x3d56d07f8326b2a8a72ada5881ea0c13d5930af454b1514dd0b71fe16e34cf52b420415e778812dc5b451d65067aae15a6e82b87799669a8a5899a1631635f4cd0dd19a14332e6eb7a15362c85869a86398a99960ea33cbab3aa282faa397a0cbada468468798469ea6999a18b5bc16d2bd870af1750f55c44765d67375451530579de668515973754d6a4a9)))))
(br 230
(br 92
(br 152
(pk 7 12 0x13f2ae39867aca2ae07cb02d7987595c134c5355f0c0a461c13345bc7055751c6054d594ef10b19f27e6989f9e22ea29a5d4b28a6a1e699cab985bd9b29a067aaea2879867aaea6af61872aea6a460d515adc876d7b0569caa294d6856565c57c1822b4934fc19aab99e14d68429abd8bab32ac9e211a33418266a8a0bb55cb18ba8b291a69a9a7782b5653422a62f61621968fb02a6b9234254d993956d)
(br 98
(pk 6 8 0xc59aa1a6b686aaea1aa5d5370ef11a354baaca1a55942f4454d90ab3356d58434c5d91516d2346e45b5a13c45ecc087bb4a35256d751a5235590d50bd9613bd154754d)
(br 143
(pk 5 8 0x2ae05ecf31eeb0ada9f842c469e602dc61d0b1ccc715332d633954d)
(br 89
(br 182
(pk 5 7 0xf5159181584d90c10d92141826991aa2872842c6f115474d90588cb39442c62d1d364850d32354d)
(pk 7 10 0x27e5b8d3019e4d97a19e469a6c586a88a842aca5e83d4d5474951592ca27e57c56425e638559a6a2b5eb98be87c8bd19f0ff6fd4d60419abe8acb4a1f222a5e872a9ac0b8e11511533461d4d6044fcafae6e9820545156115604bd1475f40d35157b33e1a559587535af58448c5358111a0cf5340f71a45946764c23c3dccf67d470ab4fcd362c4d))
(br 71
(pk 7 9 0xbd28a2c631eacaca2ca2be6945f54d1652f44d5845145d5590e556c34c63cc3aca0d234e5948515aa2856a9ab6b822462461e66c81b242a9a67ada0f3364a9033cc73cc3342bc61cf7535233bc1232044d1652b40d26699e0c399ab28b2a8e5581573356551cbd34d8b)
(pk 6 8 0x3545c4cf214354d91230f72c6678d53bc2cab08ab85d9aa17e2c6679b2a691a1613dc31cd90c393f45404d514d52c4d34742040d2679821560ef0abaca679ea4d9aa1230ef5949b214cd))))))
(br 172
(br 103
(br 189
(pk 6 8 0x3cd8f684b0862878a62cba9a0911753c4bd0b7aca668b2842caf3cd1f0a694a3542da788f53345b41fecbaca5e966a485588f8e1b1e4d82bd8f16d1a15359f6fc2da5591f0d30f143c9b11f14565caf66d43)
(pk 7 10 0xa2b52528c553431447c42cbb294dd02cc78b369b8d28ab96f66d492f432e5b557197085a86a2ac6079a6ed2834cedaae1993b6d7ac6cbaea15f52423cf310b54d6f63c2cab1879877ade17abaa6e19b5d5430d0ac61eeaba9a0e72943cc8f0dd0f7534334ab166698b199f1eea1a8ac585e85bd9b56c314214cd5940d32f5755242ec7b869965335450a28f22be10b1a4a53643dcc553581))
(br 169
(pk 5 7 0x7fb3a5d455c674abb2eccb1610b2fc2aeb699622a0ad55ccd34d8f063a160704ad5158f34d81)
(br 70
(br 189
(pk 7 11 0x1431975b43c416ec7a8a0ad0335977b419ad7bc26aa92b2847ccd1bd18f23ef69e2b6b4229a05e9ce59a7e5b419a2bc69966a48d091f50c5842bc342cf956a1b1e0a2966a494365da51430559a630447d615b452467c68458d8f2dd4351599)
(pk 7 10 0x19f50c694a18ed85589b694694a1b3e69a7e04d97669aae19d7b45159758c57d6f15f2de13f5b4ce865d9d5159f1372de27eb687b9970f7455456642e69b81567ba46b78b296f03549b166699cea28cc860b825bd3f6958b))
(br 59
(br 192
(pk 6 8 0xcd0a694a14d294793641448f82b4cd16f23e6e922026966428528f26cb4a19a2925e856966388cd87f96f524b986688e834c913e4dd0bd175294d956dc1)
(br 199
(pk 7 10 0x2862b623ee484fcc514d28a69943694bb0f305734c6599a2ca1aacc86fd990e72f6d2ac2286a2a2a18216e294d92de1220ca6088514532c0872b45d4913554d2ec0d6798569a628a658ff335c10cd09b0d32b5c10f306a93669b4a0f73cc2b42c25e9366991e10b2ec43ca68334f34fcb747c0af3653f0af19a77835467d9b684d350ded)
(pk 6 8 0x18216e2ccd90a51562b4245493343042dd45454514a4ade0ab524ba819a2b549684aba8a23e2944fcff0e711f304ab5b599)))
(pk 6 9 0x1371b2c083fd1f1651af29ad0b165bc0629baa694a0c7374ad604730638c1374304d50a509f87ba864d96e0e2599b24284fcad07f3041563f847cab3741a4ef0ad354910a5364cd)))))
(br 164
(br 88
(br 114
(pk 7 10 0x1a43dad0aca2c2b682b41ccdd26c2dccd03499a47834c668bb5f40dd6e5750cf19a1ba57afab7a863722dad49990d0b26674604b78492b41c43499af4966a2855857c23e39ada2be5b4cd2ccc70b28678294cf23415a668fe59af62ea2dad08de9750254af5eda1595632ecff056a8a53448c6054d5d4034ccd64ded0698f256b4211a10a15aba9aa11a0f256a8aceaca1c56fc3fca2b422e61e5995b531)
(br 103
(pk 7 10 0x286a29650a2aae246b1ada0ff28ace86694d09897a1de66b3ab28cc87fb4237a6659b5b57b0cd0dd51421419a8fac2b694d60416526d4519f2f666811e6aa8a7b82863683699a6ab326f57d0a28da1ea1221227889a5e85bcf537575)
(br 169
(pk 4 6 0xf131ca19aa0cb3dc669ba31e43cd3)
(br 70
(pk 5 6 0x8ebda1ba143375456643d4698674ef335650b0976334334789a633228ad091f3756d)
(br 59
(pk 7 11 0xdd17d2f43546e8568dd515150f31de3743bcd333439c7a815a77b3a6682b54523e6e869834ccd61c66461c61d995157d18f2b60f750d6f5d4d57045b45d412234cbd08533469dc15959d0c70ad1311b4bb1523321643d4713357d0514dd0713357d0dd0850ef1c4cd684374214cd7a437431cd32f5810d30a2aea6a8e091f3743bc164dd0ef34ccd63ded)
(pk 5 7 0x3744742b54507a90a6387a856a8a789aa1e20731551d0d54c4d30ad1c93320d361d65354cd))))))
(br 208
(br 190
(pk 5 9 0x7a9aa0dd514394a50b7a8a050d6f355451dc11e19659a8a7295a3c8ce86694d33ca9)
(br 192
(pk 6 9 0x1a623e6e8568a93342144a88e97a6c86e8152a2adae2833545674a699e29a29a1c83fc3892a29a144a536429a5281a631c7f8a25b842c51294ad1e4e5)
(br 182
(pk 6 9 0x18e1633fc3644fca9033e469baa1864e0166cad5158f072872a621ca2b51f3fc2b41b297a860a97159b5157b)
(pk 7 12 0x6956f63c1ee334ef1bd0d295a0559aa4899aa2b82063b2e15a6aa622de0795bcad05987266a8a72b0e17a1b23348d0ff0d3b7ace9661660e52cc066866922f6b3a469767f8474bb4dd63035e5d9366a833c9b3340b71e4e52b437ec38335db65c0ad3947305d8f21932def48813546691ace966a2834c790d32f41de15a48a8a66808d7b4cd3d43347282dd4526c394ad244d54c57b))))
(br 220
(pk 7 11 0xff04099a0b72866eb3aa284887299a1021026aa6209fb264c4454ad3540f334c91335450cd064c8d35411a4899aa2b0eb28568789655ec2de6e81c826826c5d0ad99e26872788348650d354ca92f4f50a1ade1ca11ead86e8579aab78810a99ba5495aa2aea0a932c32ccf0deaf62de2f6deb0e246cf9fe06997a15a6a8da03d57b33c8133531061c690bb1e46d0dd294354176665db704ad0cd0cb374a95157d)
(br 64
(br 103
(pk 6 9 0x352e2ada0f5375750ba952be8f0866b3a12358cce97d7243342f68fada0f75bc6f57b5f4374374a90988f11341a4988f51c4bd5d5a98042bcb28c9957091b926a5635b42f4668535a55b4335655ec14a6f4cd5f5e9)
(pk 7 9 0x3fc3fd97332b6816e4d8cb3642ec579aa17633a8e97a19d1456b4f31433bccd5842cac386e8b6b32ba86687895a1756a45bda32a57d0be87999a21e2da2da7ab1e5e9a619a15247da9376011651930b1b5a66ada19a2b57d7a553))
(br 52
(pk 7 10 0x8f9766e8be8be98e2da5f4cd033442b5ab6835a9890aba84aafa5e9e21971c41bad4aea19a0ff705750cd1bd078a62ba97a67861cba8b7b46d48de86eaeae0aa6be95217a3343345eb0214d2957d16114d6a46b43754d60419ab08d511519a1152f4950e59d24423e6e82cd1d0dd0dd234b297d514d51e5e9)
(pk 6 10 0xad6042b57d0ad165302ec8254d5115098b3a695652f43924428a6e83d45945f4dd5149535430e69461d7d5145956d02cc3598e2ece507f9ca5bb02568f216526c5345356d294d9))))))
(br 124
(br 162
(br 87
(pk 5 6 0x10b39432d315cc162268710b299a479e61ee16542d6f0529ca19a6786a842d9d5848d5ecb3)
(br 77
(pk 6 10 0x853cc2346b3342ca799b25b90f04685990a6c833cb70529b259b027b8334cf18719639cb10739620ba6795269850ccf25e10f50c43c5945950f11e069195c133cd363c2dc56c8d4fcbb)
(br 57
(pk 6 8 0x2867b8364f74bc0772ecdd4fc5b42dc5599a5f832cf70dd4fc3742ae5d9968782dcd30f72cc35466a625fb661662fc33442ca53946842fd6123456c2cd430b10ab4fc479a63bb3e17e5943dd430599ce23c474bf34d8b)
(pk 7 10 0x5f9ba0cf2ec5d064cc39a6a9b4e5482a67a91e126334bf2ac1b27b85f87a8cd33cd32cc2cc528cd07b8669a6588669561b20cd33cd32cd8b12c162798799734c4585430be98155c3d44a95210f33c65cbb50c33429434ccd32d316cc19a6782eca5254176498499a6334bf62c5f))))
(pk 7 10 0x56c8d4fd61034cb7a8ec585e8ad604f509bb4a27e085365371dc2b58106e90a15e15e778a39a666ac21811a6a9842ac2a6a3a16d57c5d4b9a860bd1ad395751810b797b33ccd16f3956551c5f46aa9a1ca0730c0ae254aae61cd354d31))
(br 108
(br 162
(pk 7 11 0x2a43942ec8d26c0f35942dc469824d82dc67b025480d2b291a2a4374af2541e64d86786795269b163580a6ae25b9520af3cca50a515e4a9ba0d361c3cc67af616e7b936a1814a26a9a14a1aa286528ee8e8294f33348f0b094a19e0cf1a4af06792a27e176728cf134a553433a14ac08ee8e8042c83584cf134a5334b3)
(pk 6 10 0x6643fd7117150d6d0c50dfa3a0c52f58126c02897a428951dc26e5849b1a13148d4fc19a7a85bcc53b28e84a826c5990a5eb02a3aca1aa19e23461c18e4d89a528bd8c08f326c953fd4d))
(pk 7 10 0xa1af67042ae668359ba6785997302b4f534c5cc54cf5375431931937b4678cbaa6c5ae232656c2ae54dd362d8151419e51ca9afa1ce28e67aea16d2341ce8e88d3041ea174713343d43cd9d375451530c3aa6514dd535a9))))))
(br 34
(br 244
(br 178
(br 108
(pk 5 6 0x5145b95ece842caf05e8cd6749b1ac0d2a3a334af674c5)
(br 114
(pk 7 9 0x199514b087c8b95342b2468a496216f26eac9312f45242c64d8cb3e41a42c4730f93044d3359d04dd59069b2e98b3a10a0b69021a624c912dc7314510b6745156d304350490f920444833422587674515c123c58c292dfada8f82e4c70a2ada6585254534d31854ad)
(pk 7 10 0xb90b92ec3d4f708d3041725784c4b933c0bb26c1c44095e7c85b53118a5c96e16923c2c6c99f20e22e48d2c4cd1312922ae61c55d4762c19e2b28a98219e66a8a0b90ad16d2e5451cc16d6645b559305150ab038962262304b926c23cad334f3015a5d982a286787995a08f2f455ccf26ccd3d4d3032cbb044afa6997a0a68d3475a53141a60d6cca8a23a3fc0952359d11d3e54564c23a28ab68c52ac13f564c52bda506956d56515304e7)))
(br 182
(br 223
(pk 7 11 0xc5286778e5030eb9a86778a19ca8a8d28c78bd9eaf68c39a16746046053f0dd172c3a9a548ce86e8a29ca5689f8395154c43942bc7a9baa29821ea1ea608b08a188fa62569ca5cb3219a1536753119d15719b19b64d9d6854514523e1ba39427e66a3ee0866843d8127e5db52a69f229a1fe23ea1af608faf628615ece8ff63da54fd590989ca1ca0ff394bd33c22a28a67c6857b2ed4323e6e84d89116216272847cab0dd2c46933549)
(pk 7 11 0x18e584332c79a60e50d33e5811a961d4d06e84d9f266447b3a1bab3a8a2e2664564d685351f6a5c765c39ca18326c7ace1eabe87cd9b6743043d4394c16ed990abb1650c38eab8705575f59d3e5450a2b3e11f2e58153467470d81056b3e5582edc11c358cff1930b155c2c57d1432b545525a1))
(br 190
(br 162
(pk 7 11 0x334568668ad4c430419ab1b3a5482b4b911534a1ca0af694dd6fd9d6645343d4354dd7041522e8375a505799e5492a0d09524099ace9f219a1ba1ea669521eaf684a83da7a99a5c9aa1a53742c4608cd3e467cb1807ab7ec39a6edaa654b3a1e167cb1842d810c0972d2b0ea6b522863341ba3c81c5a10d316f50cdd2c4d50892b549)
(pk 6 10 0x2e4cd05c97b34d47054b52a9834d9703359f34d47066b3e2bc778669eaa1ad228651d610604b96a439c398b1b527f80756e4b90ce9de5499a98a9a11d694604e507a8712c40f519d605692c46933549))
(br 206
(br 162
(pk 6 8 0x6e8335432b62f62f619ac3a86b7a9223a136334a191a7c8c9885857b4a34ac5adeac82dc3d4ab3345680e4cd1ba3e4b10879a61af174cf2a581)
(br 166
(pk 6 13 0x22a3343cec38c596167c354728a902b4d524462c2c237ef388e31632e7f95ec38b0af64099aed87786ec315bf61d1d4556911d2b223a05d9a6abab2c5b4a15231454cd9073a3a23a6e8a99b22483149158581)
(pk 7 10 0x48a920b1524ef169048ad26a84888115266a6237e66c069b2e79aa619a0af3546951d690cd2a61e61e66a8dd5bc0f2b48668d2c0a92066a9251c3e4c516f50dc70b4b262d2b788594361dbf58426ec98695930d2a6ec0a7e2862ae67ccd09baaed28a4877a6ec9b2e1bf6956f5651d)))
(pk 7 11 0x2b61492b58108f81e266b0eb1862a3ab483149104289a19a6297217256b02a68a193f09fab6e08a1a923ba31e2ce8eae21720b9292f695ac0a8a1732b2c798b1875c45246283e5c162c23a2ad8b34230ead87388f0adb8262bf23985c94543d81535a5)))))
(br 258
(br 85
(br 189
(pk 7 9 0xb3872acaa68334cf5242bc23e579823540a4a3e6e95e669e60cf06799a39d67073a7e1cea38e6d98a693129229a1ea6054559c68d4767cd316d1455bc31eb79de23e04757d51c5a56f6ecaf71c19eb684c4f31a6a383d4d30679ea1a67797616d5f5a568423ab083bd495f56f67d43)
(br 195
(pk 7 11 0xa69490f33fc534d298a3521452926e9e61e68f8534a49cab28e08c7246adada1ca0b94741eab49e218a8a9aa7781693756f2bc05798a8a857ade6a9dea187b85c8be0b94fc730cd0cea9a11d535bf24c5242e5453dda116d19a15a1729f8e6b285146386393f1cd9f56cd3)
(br 183
(pk 5 6 0x18a1ea514ad67462c15e779e6d285d53128a246c589888e84499974d495f543)
(br 159
(pk 6 9 0x34c3467395b69c0c55b4d33dc34d65024cb934c336cf8a1b4ad386e83751d5cc11c2e4bd34cf762c39c1dc2b6399ee6e807cbda669623b88ead22da073594ad0c5534b934d81)
(pk 7 10 0xaf5648e8c78674d5474524f55d434c34cf10479a62da8ab32a2819ea18ceb6656d750b122a31eb48534cf054adaa986286754559cd3605db43c342a181ea67a8656d2314d17d302a28a4866a9a5158f0a694563d5b07aaea6054734c3546991f06a9233142ea629724754d0d31eaa383bc16d3d56716756cd32ec1ea6996d3c5453dd9f)))))
(br 77
(br 138
(pk 7 9 0x514f705b8cf3bc3428e94539d631610d552430e77a8a058b3aabaa66583169fa8e2625145ed5f0395315ed4733c17a6a8a982f4b1355310d5514e734c65c1acef0d9a62bd8a383554561cf713118b69419a19a304cf2c4354af675570b116e2f6eb8a291a0d35b4b94fcf3)
(br 192
(br 223
(pk 6 9 0x8785b4e555c3744dc879ca2f61a5525872dc3946e962137594a68a696219d5246754d684cf48c1ac8f8ab8dd3344741ba5b8e67b9e61522c428e988ad8679eea2b3a0a2aae1452a50f33c62cb1534d3)
(pk 7 10 0x7f8abb16a38ceab61756a416ead82e5af595616e419a5886844a8b6acaed99e1ad2c4b68ad8b48cf79c187525a12c59d1ac34c51d53314594364f315754d1f71c51415a39b5a3667c8e9b720c56cc61cb70cfab218ad997aad83e4ad1870f515a69b1614d3e56d595c1))
(br 210
(pk 7 10 0x1ca6a42c2a68b294d4fcf90bd902a484689b97a29a6a89197608d62c730d327e2e2a69721e662c62d3f0d51655857b335590c717b3944fcf33fc2aeac85a4675593554d0d533aa486a8674d529a9182ecd539cd30a491e19d565653cc0af5ecf350d1d)
(br 102
(br 246
(pk 6 9 0x31623e29291b1e0a4acadc8705650d55645f54955c594c5a7ecc8798524bd5f4342a68a697d55d2367c07f34d2312308f95e6596e13148c5145156d7044dcbe97a678a381495959d5142faa39aa9891f3cd7b)
(br 237
(pk 7 10 0x18f58c5b415eb0b520f32f54961c5f42fa6a8815245b450c205495f5a95ec67c5f465834db9292b2b0e1a613f3cc51c679a698833da150d7b5141ea6756d06cb5ab08bd99d5642dab08678a396e728b287305859d204f92c4564b285cada428594b0b7208d674e09f2608520cf2041aa1a63d481164b152599)
(pk 6 10 0x5f418f585a90f316e2054961c2cab086a4a497abeaf61025f44fd6d1592fa07a8589ca5cbba33ae0ada3ba1632b2ceb722da26eceb82b28520b72441aa2da3d481164b152599)))
(br 93
(br 237
(pk 7 9 0x145685c3033cf750c70d6362c5b46b45b5995157d0ef2461ce8f86a87a99e32c62d4d6e5751992da1aaa6839c50ccf62cbda8a1a618a73863d9d2b618a15748dc10f531d973557524415a728ff07397a7a819ed7af635ecb872aca21e1aa739a60cf3d543514b1)
(pk 7 10 0x2863bc314e70ff2c45ecad8292abaf61eec58a68b1a8a28a4a851446ac650caf63da170c16d68d5b0e1ada28ad48525a95f414550cf762da10bea922fa3fd4d08f1752faa1a8acbb3e2b258c372b1a7e15a2443d4b1524246df8c78c61ea588e550d99))
(pk 5 7 0x3fc850a2b4228ad4ada032da90cf5ecd35157d0e70bd3645342b57d0cf51461d5334d75))))))
(br 84
(pk 7 10 0x1a6342b68d4afa0cd3bc32c69a8e30ea9b3a19630e604ba9a616d0cd5f59d0989b92f57533c5d434c7f8dd6741ce5e80d2ce97a9891d5f56952417b34da11b90dd0dd6e4c15f416e56aea1a615aba82f669b42c086986e85799a67afacea8a29214718754d810d31feb4b3a2ea0c59f28ead219a2a61baa29f2c0b820ff5243fc3fd1d5a5a117d17217b675456e54d)
(br 86
(pk 7 9 0x6a9315a48106ebe27644c4176cc9eaee9622ea28ace86e8244b1395a10a28a2ada6e82dcf534d9902051d3743d4d35a489165069a3ab49b912f29a514b11670cd302a2ada19a3c4204514d3395312e42bc334e511d04296266a9a19a1535b4e54c4f9)
(br 87
(br 121
(pk 7 12 0x1652da28a0d4a2aa2b0e159534a3af60d95942e5474fcb70399122384fc3dd875142f6acb2e51c0cf525455bc23a6a8608589126e88ea182e4f103bd9d55c3553f4542e4cd4c414d234d91ba8f82de5899a0c7972a18ef3548f)
(pk 7 14 0x6a8e611e72853458d433c46299e1b21471ccc539c3941e25bd2335431450c48cc52e4cd3bc2fc62827e629972ca738628e196e7bae618b14d292e1997774b684dd9774c5b428a20c35b5ece84dcc565d7b0b91490ef214cd1b2b2ac62b22c207faf65f59d6854d06a91ea4a4619a14537408ea2843d97564d53dc1eabd8524f705d4f7514f543c1e2b6a4667a865d833a98a8a2d255c70d630cd5ec2dd87534cb))
(pk 7 11 0x8a9a623a5d86a86a97a0d514534d59304182be9724381de679767f8d68428e518adc84285d9ea1767f97a05ba7e1653bc3bc812ec8333431431472b021ca1caa2842b021151e2a698a29a29a69ada5c85b4f117508d514bb3d4930454d30469767f8235453d59d1151babe92a1ea1ea182b28106678c55d4bd6b46045a4c5534182d08705ad342a4868460b66d4819adfac219a60b32b68454bd0b299e2ec8d0f93359d244b1))))))
(br 220
(br 190
(pk 6 9 0xb28c094919d292ba9ea2ea0b11e599060b4ace8255a51c30951ba679521ea5cb5215a1aa162ce9baa4a8a0a49aab798119d4540e27c81de3a8ca2b4b9034cd52c54933531)
(br 166
(pk 7 11 0x1e2cf8a4aca072961365a51a565c62c0ab2346a8e22d215646902d299a0c7b022ae5ed971a717b302b0b7ed2972ac8152568794f90f95958b604316c084a84084a9b26eb4ab08c382a567375a902f6669620b2254d958434a40ab2cea8a1727841dd62cb960531)
(pk 7 11 0x286dfac26e8b08214b90ef58581594ba856815ac3ac632e60531594604328a49313d43029895aa2b5a131394d289883956961cd296109f96f14976d632b2cc99a2d22d27782ac5ead298a2a15a152152569eaba86c8694f907990a0b12157b524cd15a1b213615e6c98234a34a4d9ba1b22f6059235a53e4cd584ba80f2d29ba305595159d)))
(br 224
(br 172
(pk 7 11 0x5b5990c5ad228acc85cd8f5d59d03056d6640ab224dd67417263873a3eba817a2349b3040dd214892b4517b42dacc8ab93f16562d9d33411a2ac16e4495aceade16d28615aa28568dd11f1672dab2b3655af614555c55d970559e6b789f8ab69d8b0dd16d1ba558374892b42f4374c10dd2bc0e528a57912568a216d06a95e6e90a0f32ca9f99a38b1ed285e8b90b92b581)
(br 124
(pk 7 10 0xba8f6844b3a6054518f27e67c5b57518b5a434ea2869c2c47334d8b0e519f31e7bab61a75143dabab1615731ea2ab6e98f297d153147515f318b28a9fb7ec0a9a17d3168e831455d8b474b68608b98cd674675a551599062a3a15a29a62b161a55356d60565)
(pk 6 9 0x2a4214f12f5490a1afa19a3754d1431e2ba8ba85bdc30cd0bd152babb6beb3ab487b4af05b59f302a2a9a1475d4674669815140d32b4895959905e9120f50b78f26eafa6a87a8ff2b4594604355754c54d524b1)))
(br 212
(br 223
(pk 7 12 0xa90665ed5c51d062b0227e09b33543181033561775875356d1dd17b7845ecccbdabe8525dd19917d5bc3e4a4b02f6b3b0a8187674ff53421e4fd811151e1235875b5f50bd89fa9aed9e10469e67f861d4d4745bc1a66ea7e27e2c2a1af6acb4a31e6046b47857d664e18ce9a50b96053f0c7a86b78172a68dd69434a302f9bbaceb0e30267c2a442c951ac3cc2da3b9ea1a67391e33e5bc2dc69b0ea1b4e3022fa5b42faf69593d5435ed45)
(pk 7 11 0x59d3f0a4ac62fac3b2e0359e617269a7ea383cd3f19f13f6cd5b19d0a1a92be83fcb11432bdad0d3afa19d34aac850da75f5ed17b0d795ea1b5ae9adedd8b497b2b62f62f6e9ade19726c7a85f56f255430234ff3cc524a19ca3d46ea3e28617b30e8eac216161cb1a9a62b8e28a15ebd8515d31ad5ed3f1450665f143d8108fb5ac3ab633a2ea47c5ed9d7b42e2ce8a1872a92beb4e0515615ec30e7a82add3675432bdad5bdc3))
(br 214
(pk 7 11 0x51417514d314af67d711752da316b08b684287295a15a15aa9b7eb285c849586010334b94c462d615c419a395310391451e21ba8aada44962cc85f415a2a6b2bb2988b082e4594cd58c6751d1972a698bb3009023860b933465ca3a2a98ae2b480d561ccd0f108e9ba5a4492b44fcb18b696961c5a54d08d13119ab495b009020cd0354f5334390d9aca468cb8b0b7eb6b320cd1ea1c8858989a6a98ad83bc4d1ea1c96d33d812c549)
(br 210
(pk 7 11 0xad2fa23ab4a922da5f5610a2a9a09fb165ed1d5a4595998043b22da0cd6757d664334364364af19a2e54d58545067565664b4a3a7c85a51d145332b68a28b6b32b0ae219d36412a394d9173048cb8b7b1e15a2e42e54d60411d67465d6d6ece1b32f28224a6af65d450c50cc5bba2f6a6ac2175316eb8d18a18d1a7e5357b6fd6d78414d67c34d3f6ccc785691d066a6e4fd9d5945ec31450d7b71d9776559)
(pk 7 12 0xdd9ed59470cc384c46690219aacb1e1ba7e4acb0208a9babe8b28bd96f47466833418a8e8cd6ed656645940c119a315656ec315b3475693e5e115719930226ebdb5e1375ec5d4b4b029f85ed6517b1dd605a709b8baa8ec0b66e382f6c0a9a0664d369d315c419f19f3ddb36055b70c10b70d6933227e27ecc8a2b3ec58a28ccad2c3829afab6628a14d31c2a5457e50b605bf7659d))))))))
(br 244
(br 6
(br 162
(br 92
(pk 7 11 0x10b0f30f72dc859aa0c095e7990b0af5b4d90b695a29a5849534c34c6c87b95e1e215abe8304f50d3336c7adad086cade0585875ccef0b095eb785b4d90372bebdab39ead0846a184a834d473d42b434ca186994362c5692a06a9b27995e7b81e57d1a61a6c0869aae3991e2fa29ac083358158430e5f434d812c2a692a02bcd55f4cd3d429a7986054d6856d2cc6f4534ef0ad173535810ef066b72a68ad5f43bc535a15b531)
(br 108
(pk 6 9 0x79aca35832cf30f350caf02da9f9652dc9b05d8ceaca3588a8b7a865791a60857819e5993617b2ec8a95ea685ecaf3749510b05c4c090ae29ba18159c32cc114315b61d4d5b4a5)
(br 124
(pk 6 9 0x1432ecdd0490d3176b691d16104d91ace87aa866e9620de91a69453491254d50bb0af09b56434ad0ada468176b09a68e9821433742456d0b7ac2978b684d96d077ade46b3ab182da352e28e2588a55f4cd)
(br 164
(pk 7 10 0x2440b734c6a9220b7374262469aa4095a15a1875b43426aafaa196209135416d2348106786796e4d8b3244cd1610cb5b48e8be99d334b10e412abe81ba58b0206e9626aafae286e8b6b522dad6ac20b32bc16f0d4cd1ba58b3a348568569e20d326c5787995a15e15a698c78c799e5da866e83dd650b79ba25468461dc12b57d35479)
(pk 6 8 0x1221ca1e2374912b46a40d362c7302e92a1ba50c8d2ed9d3047146f5a90ab16f316156c9982ce8d2039c8d67439d1d30463c6954d0ad474d50af28616e33ab3ab633a2bd6f37479)))))
(br 166
(br 102
(pk 7 11 0x15614aa48578bea622d226cef17d1432dc559ca5c8658989de548548196349e20468d2a49220ef1d4a90d59d0468b995e11a187234af2e42ac32ca91312e4d33cc5ec585491970ab244f903ab0230e559727284c4af05848d524a503a88111a988cb8b72bcb90f92a4ef5b419e364f10a90b72bcef314102528ab0b715623a579e60c0aaea98ab3e4dd)
(br 142
(pk 6 12 0x2ac1594556139cc5061d9d2a418130e7f8a50f72e56d33a42854cf3454d908a9a52e430e3998a6a82045490a0a531c244d5694dd)
(pk 7 10 0xe5061d6d6a5970c098a39457c42ce55b5a10c58d298b3028ab7e0d2aaec5b2e2c60d534ec798b69447c5850b604b95640c52a4314f10b90f5bd0f11653548506046929412a16d214cb604b93953105d85d92a6a861c2356d2a4788548bd9362da4690a6c8a48f10a48a48b92ed3105c9aa59af60d55245c81a4950e72943988d2ed63394ff)))
(br 178
(br 164
(pk 6 9 0x61ca98a98b69a53943c95a35ab0807aad2d7b0ed6959054d876b410266afa989aa11a2625881a64083fc912ece7091394bd08112a6c8568d90569627287b4b115a234ef3359d)
(pk 7 12 0x182354d30b786995ac9ab2066b3a699f219a55c60426c47466b32ce9b22de0f319d5bda562c18ab0b02aca6e1a63546c8355a51675ec2b5815642dacc83fd6d6945b45b5995ec34c66b020f33546986a87999a34d870cd1a6c09f2199214d91dc354738b68b6b32bd8628629366c91a0d356d694fc2fa6a85f4d305bcbd394bea62ce834d1d1e434cc082dece9ca1536cc3959d335310629ce2a6584d3474f918109baf62dec582351d6659d36547))
(br 182
(pk 7 10 0x17d58c159395bf069ab26659755c56419ab0847c55b3223eb0af6df8b1b42a18af8798f934c3e4e70c7b321f239c332bd8738ff63dbf19d0d363d5b695591590d32e5614fc23e6e8d09ca0d316e6e8f21ca3645f43657b65dc50dd03ca3a394ad0d09fe54cbe99ace8668ce8dd0dd335bf58549)
(br 190
(pk 7 9 0x19d19e12a33a67a8e54c34c50cef2e41a6cb867cd351c1e26987799a0d351cf550d6908ea860cd67c7ba8eb08204ad0f523a58819a589aa14ab087287f99adc8d20ce97a474810ff0d53d48e86a99a588721a501ecd5694ad3d434a50cdd0ad3551d1e549)
(pk 7 10 0x292067a92589de1735c43941493c49b2f41025499ab4a6214335431ea1863cc14fd99137172e08e0834c668ad0569026a966b4a920cd15334c2a6698d2b483cccd2a61bab78e08588e634af6834d690b11cc496054909bb263260d94dd814fc58c5249baaecb8568d91970af18ad29bab7ab20609ba4285e8524bd0ef0af374b15a5150dd051d692c4ef1430d351cf9335616751d))))))
(br 182
(br 166
(br 102
(pk 6 9 0x598b98d4b0e5787f8af9736042bec097d58c0f33fda52fabd82348595e0d942c8561cb70d308d2bc1f29fa3e558524714af5ec3cc1f2de95224657aae0b29f2728392989722a4ef58ccf)
(pk 7 9 0x514ad37461ce502dc750c59e6469726c818eac9ba05b87b91a4d9b25c90a0e51f2568314d30558d231ce51b25cb020bdab2628578c38515a1234d9165156729728a833c54ce731454c34d45374514c087391d6843fc2ccd0a8a1a52dc3cc8d2e571364a9))
(br 164
(pk 7 9 0x729fe4282a8c09ca181394852c428a6e87f97d0234e53fc852f41de448ab0dd187342a290a66b3a0e52f46686699d07297a3351f6fc61cd6acab08798b1051162334e50cd051394595c115f1ea5994334c6843351f374ad)
(br 162
(pk 7 11 0x674cc87797234a67426ce736415ac0833ca917330e187234dd2c43648f6743326e8d959d5b1611b21820f930461d6162c22ac38ebb4a3260699cac9b0e19e75da56fc23456b7aceb32b281ea316469a6cc8468f906c965705ed3040d363c215572ca3167a819e44ace2f6b28cf86e8449a6deb1ef69823265ec64c334334a915eab9f218e0af59d7b07995eab9b2ceb3619e2ae2fccd19d19959cdd5f5a1)
(pk 7 11 0x34c5f56306097219966c9b55c564156cc88fac20d30d33356161dbf342a18ac8d0b163fc374668ac98e2be7f87f81ba2ca77962448b29f266ac23b8b28092df9baac86c9fe1ba1f266ac246857c8d17e05e8f52cad2ab22ca608a1ac2698d92e53f))))
(br 206
(br 142
(br 180
(pk 7 10 0x16f3cc1022245d06909a5887e1fe4682f58f27e3d414d62cc50b1334ef34c1668585e93f34c24467c9f9a615e629ee0d210a4086988a95e3c9de03048565d313d4d5051d6134c0e6489aa08aa9ac598a0bd90aa39827382c5490d33265bd470c74fc34c3354d314dd)
(br 169
(pk 5 7 0x7b83d4c71eeac842cbf0c75bcdd0931712a4d915710b61c5642c56563cd3)
(br 70
(pk 6 10 0x18a30e19a4dc3354530ee0a9229ab88f682bdc71872dedf9c53e56116f0d94dc1ba67d455cc4dc2e6694bb19a5bcaf0429ba56b1e06fd7364ded1572e6cc82fcf916f375a562d59)
(pk 7 12 0x52428a36432ebd8694f361d49335650d90a29a6365476041b227e6691206a8ea3982ac69334915645bc0f56fc4dd576cd810b29b2bd8cf81cdb3605730a90d550d7d034ca1b7e0cd1ba48b02ac82bc895c5a50a1a7e37eab8695575f4664a482868ab7eb096561c332b2af6eb86c9371870cd525452b226e1a6a38588588697154560434a0ef3cccd61d7d70477))))
(br 162
(pk 7 13 0x3342bc8d365a10b11873720e52ccd52b40ff08d3ccef61c07f9de9fb7205696244b82bd99aa4834cad0f90b1224cd66433410b2f62dea19626e8c386eb7266a920c117610b5bcaf057ade6691a7cac21de67c67c67cad15e34a19b2bd0b5bd8f0c7b4a2aec98d2adec5ab205885d2a4dd1491520ef214b13340d31e4ab16256b021622b42c4cd02a83a99a588162e08f256a920ba0af1624499a7c86585599a19aa98678668cf685632a57d)
(br 166
(pk 7 10 0x21e18b5a5633c597079a7e1a6ab891856a160b0ad277846891394b70d323e1a6a186a8c58d55a48d33d63334166cb8c08b08f3149214cd5ec1aac398e1b23542c2798c39613bccd4fcff0a90394788ea488be9522fa2dc8933531)
(pk 7 12 0x91524354b09de1225c40d326cb7a920d361d435a41122a4204489aab499a9883e4cd0ef1235ec1e43bcb1072b02334af61d490f128e52428e54c89081112a499a98afa15728e7a81ea05891267953335994dc23430eb48dc88d3bccd525630382d2adec798b56426c5884284d9ca608214454b7ad2a38698be9ce395492f4244408429590728589de478815a4891c13e4cd4c565))))
(br 176
(pk 5 7 0xb2866afa2c60cd5f54319962dad06681ee588aabea3a17b28eb3943514dd)
(br 164
(pk 6 9 0x2bd973341aab2b4217abe8be8bd026266b5ab280ab334b161d7d354f50588895f48f9ba18169416234c19a40b4ab483fd8f564890be96232c4747a9a61452ec8f9ba1456b4475690f723a1c1685455f4d51e4ad)
(br 212
(pk 6 9 0x35450d71564067ac6be8bea8e668a39590449562bc6e4c089f87ab7eb8869571304a959cdd514216a298717d694145174a960461cd2819aa99522e5813154d)
(pk 7 11 0x35433419a5cb0e058ccd1d4b96054d0cc8bead2608ac8669f26a9ea34217161d4d0d0aca1455ec3545a4cd50d7d3d5fd13f054ace0dd564d681e559714ad5141eed389fa8e0a29f2a3b16072a3e5688e98aada9a08e8a9b02b98d28d2b42c5a9ab48475a10b49816f426e8eb4a14d3bccd3146047c8c58c58d3475690c5b362de1aaa2b4aac95ab288e94502e8a19f2a29ba29a4740752c4b9514ad5f5c1)))))))
(br 182
(br 164
(pk 7 11 0xcf17d19a4497a2c655c2ae58cbe8cdaf6668bd9c92f4cf20455c5957b15711f5ecba97aac850d7d15761c33c15acc9ba1ba66854ce51873fc2ac2f6799ba66a3edf858cc3b5a2f62fac3b3a2c661c61ce29661e23351f6a419a56879d7d6759965c61c3944fc558d333599594b10c0866afa5e823e669fe5158f0ff0cd51419aa28ff5edc1066d7b3fc30219abdb3aa285e8579573357d33da1)
(br 166
(pk 7 9 0x2a42c2d28668f71c156c70565605f90a911d18ab888f847d812c43027886959734c1d4d95c41b28e84c4ef2043c430266ae619abe962d0972e48ab8678f11573362ea789722ae336bd99ad084687058b2bc31e9f8b0af6668468ab97b714215c118f724b969559)
(br 162
(pk 7 10 0x1810ad5c450d7d03ccc12340ea7a99a08d2041a62a9621972c4d0ace6e86985586095e669721ee15ebd859c8d5c4d96a42c42c5c90b28e19de19e699626686e8cd4545c4d9040ac20b2b7eb091a0b139445459c811432c4d32b4b96642f60cd6757d6a4162b286eafa2b6336d09523420812c4e0b3219e19e7ab5266bb615b2a41d4b1604f9)
(pk 7 9 0xbe847d7355c334ac8335610ccac2bdb7e19d58c1752e57b565a150c1f26683642accd665651a55643742c4cd15931c57cff0ff1810551653e4b1335611dc3e437e6eab21b27f87f85781b2eeb7ecc99ab091a1762fc5943523ab022ca584585815cc56c382ccacac39a62c261cd92e53f))))
(br 206
(br 142
(br 180
(pk 7 10 0x3044fcc51151492ac1cea6b1611563d532c2698ac86090a048ab2d2842cb10f5304855bc2445bc34dbf1a4215492ec2bc61c51d2f0f75bc730c51660c71a62a9622ca2a6a830e0b13558f0f35bd490f72dea381025b98e9f8d60d524462d4d314dd)
(pk 7 12 0x42ab21b20b99a658a8ec080892bd5715b4fd5902b4d33cc2dcef594cd02c4757741f2a29492a45c416f2dc85565a50d2ab60bd9872c5612b2e4850d872e21f2a385882c4ad6f565665d70750d521436489085a8a216ac8c7824d4518e9f8d66e83e45d2b5c11dc584cc8a6830466b8ab09f226e1ba314204cd2bc6943fcbb0e72cc4fc3756f2ad8b5648d0c71ee2163355916f10b2fcdd0c71632cc1cca936455c42d871150cd5958f34d53))
(br 102
(br 178
(pk 7 10 0x52462cb99876f419b0559e62c58751549089565c1077aae15762da51a502c91a6c834ddb0cf1a6728ef1457e5495ec6940b2469b21e61e6698ef1457e54961db916f2ae1a617ec387987a9a69f840a2aa28234f8b761a761dbd06cbba235b958c5cc2258b56599)
(pk 6 8 0x2b5451490f95154d0605492c6a684485884499eee8578579b246a8ab086a9a70cdb16448578ab19734ec591a19f34ac5842c916054d564089664d29f20ea372a695226216244850d5361c2241a43a8552c4e55257d))
(br 122
(pk 5 7 0x1ad5a41125eab215a0bab726aade2b21a62b446a7e5daca0a91542a4ad15923545)
(br 127
(pk 6 8 0x2de728525630e55bc0bd58ccf163364a965c26c2344d9b20469aa145234c12cce714d0ad0d92347309b15a11aa297672af606a9ca2ca6091a2b4ef)
(pk 7 11 0xdd0c08f1534c506e84098a0f166d435d4bd0d50548aa6e8204d52b45ec2b2de97b18c584acade4686a8ac85957b76c8d0bb1b21e65781a658a2a05d33cbb05d2a46b3741022c5492b49b5142c428a5d82bcd505edb9594e55bc8d06087890a2083c4d31961a83c4354af122598728489e21022251526c4d2f531)))))
(br 176
(pk 5 6 0x1c52fa23e1633357d04d8b950d8b6b4162af8a294759c6946b56f0d2a9251c9b50cdd)
(br 164
(pk 7 10 0x8e9aa2b2474bd0dcafa6682c465d691693c575058931594cd0bd1693551d3d42fa6685f54d1451993d5750d328a0af176488a28bb2c4d526d433741e447569054943515b91990f506a966a2b7223ab49022d20f519aeeb3223a0dd5d4f512447c08ea2a169aa28a728e230206a32d45704792c4ad)
(br 212
(pk 6 7 0x7a88e9a6a18e08cc9975a5475d41c4332a19aa23e1ea2865ca3abaab20a960424c61c9fb661122bc5d4b105d1b95f4175752a56737545)
(pk 7 10 0xf9604535750c0aca1653e5ad0cbad28e9ea16929aba868565169169475753d5fd062cb95a4354b7aca0d553417a354bb475750489aa5d44744c5751530a3956c5878ab6c0a9a62854c6858b5a41c46a8c58c5b02a6850cbd0a197a1226295ebaab201f2698ba54b022de3325d8175b92a575514dd02151d5a42c47cb0213f3bc534e51991a68eaca181152dc8de8b1665452b5c1)))))))))))))
(br 182
(br 162
(br 178
(br 96
(pk 7 8 0x10b2962c43343fd4b3941a7234ff39c6947c842d930d91b339da507f9ca39d4b81c670eb16e2c42aec79760eb54c5b87f962cb9360579ce8a87f8adb1e59d9301c42ac69334b15f40e764c79ace3266fc0f3234b96cd5769447c0af194cb1b12e567026dbf54c2bc5c86b6cd5752ccf)
(pk 7 13 0x394040b6ac99ca3c85b8589ca0b764c9b1870ab0e52ed9305f8eb684684d30a4812e410a34852cef0d2039cd326cc086782cecd99e3fcb3334e51c4b10a58b39d6d09721ca07f9620e6a3ec9902728f21573bc26cf30abafaa997256b62187204296778d91740b7204792b430e2b4cd18f19359c3e46fc9b0df936c7b0e0eb25e40869856976335bf5f5db18732e19e3d4204cd76d4b2c59d))
(br 169
(br 190
(pk 6 7 0x669620728d258b62162ce83d49f1961027281e4c796219363cab34cad16f19d55c17e7393e0cf39c2b4f56f42cea5867ade1ca3aca30690ad3d5c132cc1)
(pk 7 12 0x64c0cb2ae37afa99ec9ace13e32c19673a5ecb86ccd58715d747d930d9b26abae236236a197735b16ac62c364f705bc773fccb0f70b3a966582e49314b172528658789eed990e3621ee1662eb02c586ac2c56f52cff33c0eb63ccb26c3263c42a4569fe31e7c99621e34cc58eb69c817159b))
(pk 6 10 0x3bed585cb3e23e61d630698e764c2e439c9b61c09b714d90e19822b43cc33cef2e5b3695570b305ecaf66c5c5873cc19e608599b2738b88c790275839c8f8e4b3abeac6067d6339d1f032ccd3d42b5490c139d7d52d2f)))
(br 164
(br 86
(pk 6 10 0x156ac84283fd7d1e4b10a98f20cb8c64083e81fd97204a92f454c2a63fab278829479394cb0af851afa7599a0a59ea2a6758be9e2408af95323a588a99521e22dc3d4ab1e4d3)
(br 186
(pk 6 8 0x34cbd0c78d3b365e90216f66c3ad932c44025e8b16b55303e8f22ae16f16f6959b1fcd915306d58f54c14a674cb5bd9b2f559)
(br 206
(pk 7 9 0x262b29ca58852d65078a96ac82ca759021ce2346f481565a50f10d93fc3647d394bd07885647d0f1204ff2f42a4598f105654b2ec549de668ba0e52c456454c54ca93ac26c2ded29d66c8588f1394bd0c7aa61622a63bc815943955933485)
(pk 7 9 0x1fe6796225e0692a4d30bd9bd204d90789d61e2678136789026c8da0d20ff6ccb1394bd05ea5e1591627899e2b24bcd90a50c72c475821cb11d6a987883497aac9ca4281d64099a07599a4097a14b2f477c17a72b2e15214b3fcbd1dd5f6840eb54dbd0af9d66685bc3fc776842de7faa619ab29ca588548a9854db33348116305e8cd1dd5f68418eb283c4cb075966668da2c60813355f684b1215b1))))
(br 161
(pk 7 11 0xb78cd31e0cd3ac54c5f4246afb427899e2fa54c1e221d2357cd30e525e2fab183ad6f54d9d0334b93ac5ec3956f33d8f2f41de19e12648cd32e55f062dc534d5355c57c336336d3a3e63d7b15f17b2bec7aea1a53cc34c4fabe1a619d2f46099e32609f334c12e57d12318b070ccf26d9334d5355d59)
(br 165
(br 172
(pk 6 11 0x17d1b354d9717d09b54d93054ce76d467c6cc54dbf64c31c5cb42f0834d2318e0391d446972d2c0260877db317d1b354d970b92be54cbdb16e2aae32e2fa326a9aae12366c3fd535bd9d)
(br 178
(br 216
(pk 6 8 0x19e7780cf23cc13bc0b9214ef204cd02c440b7a1822e5236647842b5bd033c69304cd5f4f505699a61c304e71672f60f359da1364ff)
(pk 7 11 0x3fcb90ef34c48c61cff395930cd0388d25885f47fb26d085c87f9710d09fec9b6a0797a57d6947bc19afab663def187f87f9362463fca364c0ded98c99fee783fc3fccb17267b76cc89187f99a1fe1fedd9ce2ce2ceda8dd87fb7e0eeb7ecb946cc8918dd98762c39c5c9fed2b262462a666aaf009821de1debe85d83c8ab66433c0c139db36f5531a55f4f50659ce0e732c8d0ef1ad11d873fd9d))
(pk 7 10 0x15a1a65eb626740bd33ce74bc33a55cef0cf39d7102f5b1055b628f9e211f065adece865aaee29ca06797d26c4fb2e1963fc2ae4399eb39cea98304e70665b33041bf39473b460e560553715570cf8733cc2f43e455da534d230850cd0a93c41b361dc5314810335ab5f4f91a31814bc77cab8335df6adb3684cb6c55f)))
(br 206
(pk 6 9 0xab858832c812b41364097a5f9ca0679eecb83fce50cb3ad6f66c0bd3ad6f5f42f4394c1032ceb3342f4569ca408468214e70eb334a97a42141d6429821d66681cc8118f6b4e52c569)
(br 216
(pk 6 9 0x55cc139c2e455c7f8b296f2ae919827285955f066952be866dc55bc38a1ced9abeab8be8e516f0b2a467285e9ceb1865d5f55e012042042be7382b5b3157714e51c4f9)
(pk 7 9 0x1ca5a41d6b79571631632aedeb2e055d5f5c4856645a473875863d233949b64c32eb181cac7aae1ce2ae4db2631e2c663d5f725b5804c106ac8164c19770cf70c7b862d217242bf20cd2a40c256972f4b26c083fce50c08cb2f4eb5bc2be37a609ce19348c13613667a46218605b33e4e555dc5)))))))
(br 190
(br 102
(br 119
(br 82
(pk 4 6 0x23c6956420c4d0690d59f20aa3489ab08ad)
(br 88
(pk 7 11 0x28e33c2725c92e19e4190229277432d5f3fc5949c8b28af9962b4716b44e455c9b19f083514cb06589f35415e4187f855d65515af4e47d0a59e62967aa62cb8c396f0b1ade286524d51c4525c10799aa06aa928e851d4b038a8eaba8a2c8b78a59ea98b2e05792e5b81317155f32c8170c6301a64da721c81f4ad704bb0afbc60f54bc55d5f0bb50c52c2bd6f3cc970a2b566f458d570ff1527a858cff16f3ccaf20c8f)
(pk 7 11 0x1a5564550ab8658b64f852d3119e9c84b84b9a613e679aa2682d82d88f1a42fc4d0af14734c05927c5b304f51d416e13e408aa13e0f61e64092e6a8fa5c8388a38b1a961021c5593e416e3a85f8478cb0b70a323d6516c812e4ad15f0a48b66783ccb706914916ccf23ca9)))
(br 117
(pk 7 12 0x30425e5e90225e26c32cc115f04d8f354c09b6ad5f4bcbd20434c1349b01fcd36bccb2c4394e4304528b10a48cb2c4712860a320432cb134c690699961e61e64094327c34c34a1a52b5476e42b48132c28edc82d847902569ea5b8658a384fa863e80fecb90237e102a9a869c97a5c82d84f9ea0afade9c97a28a2beb799612e1fc3ccb705c97a13e7a8a4854d87514cb18d970a1963514a982be4f95a0b154cafa72a491e06919f19539294a9)
(br 114
(pk 7 11 0x1495bcb357c2de55d0b0b1058aae3481024d8fa734294abbca5eabe15742c272c38d88712b55f59563067cd30cb55d9701a4b16743547d0b115a38aa61aa182ce8e095ab2a8a38217205d9965c9aa3e84095a182ce82b4b93c559)
(br 120
(pk 6 10 0x1313cc810a1ad2514b10a1a922c814309b6ad631353914a1611642f415f58c4d26d392c44e4b933c0fe9c826cd506ac4d54d392042be2be3ea725889c88fa8a2c8188390ab1ea4e4752e4d3)
(br 121
(pk 7 10 0x3fcb315a28e0b1164cf26c2e433c2e4c152c172a384084f88326ccf55d430514cf55c514134b297257a1612e47c6789891f09c9366789a29252c2e43e85c96115a40b4a292162162658a59f2988e2d685e89c9021343049c8ad62c55c2c4cf3543048f89c8a933cb965c2b45c873055972139204bd165081564399eac5851cf50b92042a42a45d0b913954c812f49b23cd3)
(pk 5 7 0x5c87d0a498e4082b2b790616259b2e1722054308f9560a5956478cf8b747d470690d99721748133cd3))))))
(br 106
(br 86
(br 60
(pk 7 10 0xaf6f55923a1a61ac52c372ac9e2e1839469a921e657a860cb185975143263aab7ab20f52b2c987a8322ae3c41a62eccb0698bb55cf564c9b07fade1934bda16e5457042e42d2a49ea2ae5a42d255db96cd1d079aae1fe729e10af1ca156f08da3720f35c5576f5591e12e21590d332cf11473dc6d0f2b7225e55c7ab8ade83a8b7885aae2de258abb5ed5806f55dd55c45bc5b8b289206f42d57144771d502ed0b55d712e5a1515a5)
(pk 6 11 0x14513111d1e94c5a502ede13d2d2953514811310e51c4b10e502bc6118f54c6f5973c4715643d4988728e27c87794b10228a34aac8f70479a679817123cf534c7508585796e07351cd369481184b9))
(br 94
(pk 7 11 0x554c40d2988da1cd1540ab8f726ccf50c08f52cd31152de7b8e52e55904da963c436ab4a2a09b34c19e69972dea6214b32eb28ac8aca92d29ea4081caa19361493c4525ab3fc0a497634c391e23687c8aa988292d28b1154f50479a62867b8a58cb1fe564e52e47d)
(br 88
(br 54
(pk 7 10 0x13102d2778d2073aa6eeb7a9891d0d41b33dd1d16f1490e752c3dd537353107f9660f11dc9b1870ab976cc8cf99339234bba0cb3dc788aa13609b64d0b06793650cf706594926cf10f1078a5ed584d99e77b9aa289a0bb47452c50cbb4c40d31432ec694c5bd0699ce0930ee7799614752c5d8a19493c49b5147d)
(pk 7 12 0xb78ee1c44d5141962de7781a62de77b4226b3aa28aa0a9a8aa487a869b7a2ce2aea1865855c9b47465d656ac3fc34c9b54c14b3bcc71a61a6a98e22ae2aef487899379414755c55d996842870a87882ed5764c9b6f5cd705451e404daa6a2a920593bc499a62c63d452dbd03ba960731eeb78a18699dea5826d9d1473d4f168438250cf50d30c71a6a5826d530ef3d4f1735bd514791547d))
(pk 7 11 0x7ab4a06134c7507a9a61ea268f222a1652acd31650f209327d4318712607310e6582f8ef24c9734cf3015ea1aaeac869d8f0f355c3cdb151434c51543051cef10da30d33cd313dc56454d451610594af42d456c4e51f4b9))))
(br 105
(br 94
(pk 7 10 0x9c8b0807d23c5557d3939437a56ab232e272a194715f286b19593ac1f4525bd051cad205a53d452c7882b4711a133a1a159c6855f4e4a919d075abe9c8d08d89391c44d155d50a90f50a92b5c51476c459c5943cc73936c3a72de83882a99d4e4674342afa723e81c507d735392046f57154ca945531)
(pk 7 10 0x5247125ceb1b40afa727596234a5a424c23acf956a189185dab2a5814524ccb2c4594559ca9c9723e86082290b0751dcb911d14728a408204b9394b706085645d04b102d28f27a847cb28921ea2b22ca7ab4a0732cad2a8a3a823a7ab4a40972558524eb2624743ac3ad4503d394136a2b823c872807a0d4595e91e545704b92c4ad))
(br 103
(pk 6 10 0x5c86a4a29622720d272873828a3489a77982528da08f06c49b2a5bd0608a9952afa2a988f50b193929433aa49392040d8b7a40a62549e21360d22c4ff394bd)
(br 101
(pk 7 11 0x147058a8ab38c9987061def64d7154c0c2568ac8acb2e5e96e2c65bc1ab515634bc145294cbb26a39de1e26ac2627882f5315bd531ad2c60b12b41b154c712f5310b11472725e8aaea85cd471591592f5496955f016328a1ca72788fa3042a67f87f96e1fe4c43042b2788e23687fb4aaf97a73848c0fa0811f4552e55f4e42b425c2956f51c0ad294ef52d590b915a0a539cef514e5)
(pk 6 9 0x9c8a585c957145525392941d6069294ff26c52c1f4d2a725c97a2ae055d0b4e5630ef3fdbd02ecb742ca9a8a14a17a67611564ad))))))
(br 142
(br 162
(br 108
(pk 7 9 0x2fc2fdcd05f82bd971c4657142fc1645f86ace8b8855cac936e29068638d398b5bcb30b9a1618e2ec9b1457529428e0ff3cc1f4f954d9d02e89796e1477348519439c7d1c419ed99635c4a90b70d33542dd6f147147355a5039ab899eec87047d5d454c73455da55647341a155c81157565a55c4d53ccb9)
(br 106
(pk 7 9 0x33a2a6695490f31a60c27b83cca3aae52455dab694790a989a23c54cc71a60d351c2de09a34b9ab89de05d8d2e4877ade7b96231e2ce2deac8acaae668679a614714769434a4095a17e23dcd33415931eab9e60cd5cd4734cef01c851d5769455c454597344d034ca389a3c95a17351c5ccb70ef34c7d3dcb9)
(pk 7 13 0x17634c33c2a667b1e0e22142cc214a51a42b5490ad10a1a632c692c4196328204cb2b4a93ac17234a4090a14a1c4102b081f2b0b1e08f2049b1c45cc34242c815945cd4721615734172b08710479612c45c86ada85b8a380e4f9047a8e1a90a588a9674102ab83096e2ae56455c0d351da55948f2e4ad3bccd)))
(br 178
(br 163
(pk 7 10 0xce834ceb76c19d6f4d91a61fe7581666c9d634c366ce98a73b4a37a1bd31466a6ec086286caa636662da502e4d33bccd55c3665f8a999936417b2ea5c9b27b81b23357b3fc5a5533ac2d239824d53604d283d55333c26c758deb66c786282c4cd5842accb8cd2e4ef34d93)
(pk 7 10 0x1ea19a2be698c53ac146d38334c50cd0cd314eb54c1765c86cccf18f3cccd02bc79314e70739360ba97a4d8b957c1a548c73b3a629b2aba6e1b232632e39c18f64d5334c811631a16c40bdb4a3e9362a61b35ed372159d364bd0bd9b21532044dcb715a758bd8ff0ad2dc36a388ad2c4ef33549))
(br 186
(br 152
(pk 5 7 0x2e457cd30f31760ac9233cd5f34cd50b90b496216e3bcb9354758b48568b135455cb934d47)
(pk 7 10 0x1a61a61a63c828ece8f277834c693dc3bab99571b96d4b9354352af8698eb50c3dc34ceb51cbd031e2397a698ab8bb0a9b3a699aa063d5326cbd033d573ccb93640ef23cd50a990a7581e49b054c97204bd0dc9c1184b934c54c32c4d8ca15326c26cb9bfa14354d9d2f43d4b9365470cf15319d0ef1e4ad0f72e4d516f19d65c3024d8e08d1b8a3f95b57cd94dd59))
(br 210
(br 164
(pk 6 9 0xd55ec5bc2de4087f9d6668d083bcd316f15a7b9026aad215b355570355870d567c1b26686cb8af4902af8658d319a1a63348d0d30b7b3a669462f63c8408428d51eae2810a236112f59d36559)
(pk 7 11 0x48cd9aae07599a1aace9026e5470ff17318b7145ccd50d305cb72e28b99aad3af60d50d52ac1e59d3dd6f0d30679b2b782e43d3555706c9ee2e618aceade0c73cc09b354f748cafaae9b81a6569720f35cc19e699ea6a83cc05c99e799361e80b933cf370d713555750d59))
(br 102
(pk 7 9 0x428a484dd575c430e19eab9363fd5305696f205593cc1964086c858b3228e292bd82cd6f50c8121419640828cbd1432c469584eb0b7015ea39f2b098a2b45240f9585435c455c11a7cac219611a4181a4d534d6951cb109baae292478ad2a4ef)
(pk 7 12 0xa98cf1531ce5e854c2ae779ee1ea5d9626a8a183e8a9952a49b21aa51c2f464cd554c09b91ac7864c8168408154cd32b4bd5242ec6e59306a9372ec1372ec81048c739364097a0f256b26ab856b02acb7a2e205e8c53ad8f0c502a493169204bd3adb354d15))))))
(br 206
(br 178
(br 162
(br 86
(pk 6 10 0x19a408216d0a7214b0ecb5ec9ab26a826ce52c476434dbd3041a67783ac8d305a51241626086597b3942dc3dc25d7b234d510f16e08f47cf334c79)
(pk 7 11 0x14b1766584d82cc491394c439c39c6cc4926c19e9ca626989a72832c13e399d60e732c0be659de7f83acff03fccf394bb26c1a4598ea1660791e652cb32bc1632eccf1e60d2779366a89a0af3fc1b21596945d8927397e17b17b2bce70ff1a6759661a9821561960fa778b70d31d659b2e1962164d84f83484da723e9de5d82dd970ff2ecd910b02593e7788d3042dc1de268779aa2141de354d31f43902c90209b1fe778f52ec8d2c4cd))
(br 172
(pk 6 10 0x2a63669b80569cad999aa9b2e19a062b7266aa6b185cca5b6a098b6658daf079b2ea5aa6c989b80ff4dd9b68d4b6946947f86090a2926941af63d4764c810d2839ea9a8ec98a99f24083acc5157694792b575)
(pk 7 10 0x14919354c52418752cef64cff1872ae35ea98cb8355976cd4b3d4292d3817acb99e35e85819e779536bd2f6cc69ca496e36630e0ad69d495ec30ed385885db66a58d98d9962a49de7f99a0c3b4ea48bd9a71933fd4714715715733db318f0c139d0b54d31)))
(br 162
(br 172
(pk 7 10 0x34c32ce50cb3ac2cc4d813e67936a182c6348d61aa4d8739967789a16769467839c659de7f84284f8e67586a2c613e758684ecb9e58c6fcb19760cf2ec73c9f033d6f69cb319331e3fca9996cb91a668698d50e50f134c0bb6f5e90ff0f154c3fc7646bdbd2bce5844d52341d63948d3041a62ce6ab4a16e16e698de8ff3548d1e4ad)
(br 169
(pk 7 11 0x35442c850e4b11970814e42e95206f29608732cb159c52d5716f0872fc33c9b42c0cf1aa3c966a18548ff13632609721cb12de59b2e46843cd30d319a5495a19e0852050b032c392c4174a965c32c6995a31e18f3c5930cd067aae4da160d32b46ccb350c2ae678b10b10f51fe1fe3e95265858854996568b18ff0c1153088a587fac65bddf2cd97235b9)
(pk 7 12 0xb99766685f8878a19d6ebace19e0d9b42ab8608d258833d67067875305cf2a43643047904dbb6738e50498f756cab9f21822ae2deb09f21820f533cb3039982658f25881e47ed675ec56c1a6edace2f672b3617e19a4d8ab0b3bb6cd83e4cd18272b1edc878d4b07f86ccc13864db9ec9870d6f326b38b7879877ccb6cd4b55da123466c4bd671aa1aa136589a60ab8cb68455cd5234e50c9957684a92b547)))
(pk 7 12 0x16314b4c40932f4c09d6033cbd19a5498f65c15733db331ea1a62a98a487f87fac22de5a53151c6047f8f507aac6dcaa61373043dc4da860a39ce66c7f9b23e8a1864c72a8e50d8f0af28e73863d9319718ab7b361af51c7a863d9350d53205590ff342153525811ea16f2d2a3a620921aa216518cd9ca0f551c1dd70d93805530e53e48107f8cb3944f8395a5354355531e5592b575)))
(br 102
(br 178
(br 214
(pk 7 9 0x30e0d9764764deb4ea38978355bd51c1f419e79abe1720b6519de7fa961620589d6a987985685894677a967f89b8bd96152d476042bec389c84e4d8b66c3aa634e0af89769cb962d474c4216af878d4b4bc2969795f30e2161b133d5365db31871a71d6a496e07aa72d78c3af616617a75abe14969cef3fd63)
(br 230
(br 192
(pk 6 8 0x1391ab5840eb5847d0d59363290a6c85682ace52b20613e46c4392dc852e42e45141c4690852e5b119b069b66c9ac217b51c21434c7d514b702b4ef1b42cc164134693bc713fcb1)
(br 93
(pk 6 9 0x296af8a2b665642f63bd633fc57c57cd312f296b9869c5bb6211f1dea2a1626e57cff58d970a4945026ccf5155734d8f14502c6d3b6697855cb1a8a859021635245cc25ed7ac6a296e0d9ac6a294b3fd93)
(br 203
(br 38
(pk 7 10 0x54cbd9154221feea83b6bdb4e2f63aaa58815574e58b0b10b19de38a8ad08059765492041fe3058b0216a298b6859306a902698525cb4a0852e410a5c8588d2a28bd827ceb54c2be2bea9b66b186788585899e69851c8f0d50832c47d3bd45205b1)
(br 71
(pk 6 8 0xeb54c2a6abab20cf34ca9a8a28e1ca13e75aa62a614b3bcb90ca7982722b99e69b160ff0c16855f0ff54d63)
(pk 7 12 0x25ebd875867b66a9854d5756469451d9317b296d0851ccdb4a0b951dbd02052f51cab897a9704bb21722a6408abb429cb160d315c06a972bda8e5b81726991f26c5999ea28ac84bd7b35464c10a5cbb2a3833da11fe9c869852db151c1a6a381949b33d8b03e96217b63c5b83e9aa2c6429720f52e4ad15c58cff51473cc9860baa31e0cf34db36f41962c6699ca3adb154c63)))
(br 71
(pk 7 12 0x2a61873cd8b0c5b42b1abe187316a5833d8b58cef0abb4a156156408d269862d932c60fc872da9b177430ecd8c9840b0ea4b4a1e614b3cd8b052da162d6357dd91570b761c2e430ea59e658c3ccc794764c31658cc98c5993193784396d464cb1b62ee861cf3704ef187316316b1abe1a12aec583fcc5ba6c387f95715751d93695ef)
(pk 7 11 0x19e2b2a5864d633fc52d6117b085ac655c1722b5cf51d9308508d3fc5ec235e9205875141a657dd50ac82ae38b4a366c9a8eea98f02acd347c5140d3164b918aa599e0652e5475ee090d9b262ae0ff52c5ed4764dbd06c8a21f238851db35eda57a58b)))))
(br 222
(pk 7 11 0x316a59e6778a5976046a8e798a381d4b952db50779fe14b23d473d40f30e458c51cab8723a9723161ea58ad260835462c631c4366a39022e2104316989025c95aec85ecb92921b361d5312f1530d52edb316e29230ea59feb18a38d90a38209c11d4b92b5816c403e972a59fe14b3fc1cb422c60eead856c2ec6cd8752cef3fcb10ff2ae0cf04f9ea62b2ea98ab875855cf56cd534c41de7f8ab98732ed0865cff2a612f3bcbb6cd6320539)
(br 192
(pk 5 6 0x1610b1b6a429b227210a08551cf96c4b9066cc38faa28568711450e25b89c8f314b20cef3fcb1)
(br 93
(pk 6 9 0x1576cc6d4acae6136698d385c8a28abb6ac9857cb73a6ccb66b19de0ff3326c48d07fa7228a6a9721621563eb6a2c642c2725c9fe569ca0d355c5ecb194b3fcf5)
(br 203
(pk 7 10 0xf50a98ea5c87f869cff58c6ec1fea98eaa8ac9b666a82dc5c8c13d462d6976434edd8a28798a2b76edb7e2e630426e5154717b69d590568f505ca8eac8ff6e58b765a509c8fa1f256834ea2b826fc32628a9c9022c60864089ad9962cc8bd8abaa613733c33d5f0812dc15a3d5493fd630c11390699727788d1f40a599e469021620698ea7c9726a82c469304f5515b1)
(pk 7 12 0x2c2a3ab23262962e47fb32b18ac8ff15706ccda88eebaf61fecca8ec5885842b6a0d92345c9eaa28dc8a3b6230e382cc87cbca3e855c7cb1658cad01c9a61e63321c9de7a834a52d4762c57d6303bd4b62c69cafac67f834ec9b4aacbb20b7514ac8040b26b396ea2834d4762c55c55c0ab204ad51d93565a507f8aba8ec596357c34c16eb18a599b28c26cd308c2dc698b118a2c6564ad0a4ef7bc8f)))))))
(br 230
(br 172
(pk 7 11 0xf331e19b31ebda862861de0ad3bd0b0d510b2b4f355c3bc5cc354f355ccb17302b58b684f32c219b33d435edcf0329020ef1f4d50d513622ab085581eacdaf667a964684095a6982b43d4388778a99ea469aacbac610a2ae2b4529e62f616eb79d614a0b2cb85cd7b1735bd8f3bcc1)
(br 169
(pk 6 9 0x23c0d365d931970ff3d5ab1875cda91472ae06aceb1f59732db10b899619708732d8f02fccb0ab2b5b151cd309f0569a6a38a542db90cb075b0ea1829467aae85856842d5709caaec79020f52b6c986cccb55d4734dc5)
(pk 7 10 0x216b79e630ea185bcf32e6dc82957b0c78b33654314318f5ec2f65db16b983185cda750c66478af6b185bcd918f366b982dcef58c6cc19ed986edb33bc8155d0b5c41b92b5e302c4b92b4d319903d4d3355e50589b90a9684b92b5930d99a66643cc65c33db334c5ec69a163b62f617e7cb1651b4232e1a65cdb35c55719b16f63c0b99de34dcf63db90c5865b626980eb64c8d73c5cda56657158547)))
(pk 7 13 0xd4c08f0976daaf61d6b383d5670cb5842ce584d369c17230275ace332ab82a5672ae7ab4210b0395931a5b930434c42ca96c41a685aae0d22e5616d433c2b69b972034c6939425edc9d6b3885aaeda83540fe69b4eb39573d5c551c34c2c4196728a19d614a0b1604d30b10cb294e555db50eb15750c3541522ac8117c0814e4cf65cd33d5c554c64c71413e429827a858d610852e402e5af6cd9358cc16d559)))
(br 94
(br 178
(br 222
(br 156
(pk 6 9 0x15734c3041543acb189215b36458c7f8923e972d080b96cd533ac0fa1a4b934cb101ea7387fb2ea9885885b0ed3b260e769c61c25ed9b260553ac6ccd32c5534c41d66c8ab8c79870f50f543db354cd362c81)
(br 186
(pk 6 8 0x2a61732c6cbab29b85c87b84d9eac98c78694d362c62d7b05cb4a3041d634cb93d59325d470bd90261c0e71533ac814550f1a70679ce42d5364d49)
(pk 7 10 0x26e8a873873a8ec980bb26cf564c30e0aac59ea62856860a5e0bb64cff0ff5657b52c0c71a6c9aa60f71a525d9351c176469821621573947589b982ac86a9f2061204b92b5d905c9ea1fea5869ca9b2632ea5ac617235e17b6e5a764c1d6b18ff5241876cd9303ac81216348758e52e5b90d33e5534c5b1)))
(br 214
(pk 7 10 0x2347286298728e758a384e5a552cf50c58e54e43954b04e4811b4f558c1d6b0858cff03e9b275a6e0584eb57c1c43fc584eb57d392c5530e51ea0728e2af9fea583947aa96a3b02075b561a64558757c1aac3ac651c31e65d3915f6041b16cd150d99a69cb0e0e52e415f4e4e548d6354d31)
(br 152
(pk 6 8 0xaf9ca272354da8698eb06d39c815241726c57b05c9a605cb6a0d246b6672b26a386987c9ce0c72150b3020ff1976cc60b26172c0b7232e0ca10a0fa72972dc8cb865ceb1b33959320434cf96c553)
(pk 7 11 0x364728ec87659351ceb0372bda8eba82e5471b352da53d40ff65d531b1394272ba9eab189183eb66684034abe729627f858d37062865db331e9c962a98d899351ceb0b93d581062da152c4dc8aaea172336b0865d475d5810aba6e31611f25c3545c90abda8e32e62c28ed799b5854b69559))))
(br 214
(pk 6 10 0xa483ad8108a869867a7278a62a1abe19f56c0a1b72cf850d8b6a43945c82e5a9715813ad6107885c9d6afa62a3862da90b160460549143063cb91eb009020c0b663666058f3ac604605a93fcb14e553)
(br 230
(br 172
(pk 7 10 0xa18c10d7a8ed98d98d9aaecb84d8679476cc60b1e2c60de9b22f678b66a386bd470a4b4e1e2d9b2f0c9ce17234c6c8d99a550cf91470d369c3c40ad3d44d87aa8ed99a650d8f54c28ed98a485ed8f50d150c15bc14373c4557b5cc32c33ea19e2eab520e73c428e5c98adc8879f9372c08cf88fa8e2de0cf1ce3ac7107a99e39c8143d496959b)
(pk 6 8 0xc398f58457c585531532c2a3b0208154ca49ea28e18154d392927f850d5f4c4286a9854c314b9604a18ff51c58c58cf5525b9))
(pk 6 9 0xc9834dc318b55c1d32e5732aed0a62a381816ccb14e4dcaa62ae28621eabb1e15765c58d37058d3769c3263c5476ce1939c2e467c6aa8e7c850c55c50d0f6cd8f03ac9b51d9354d59))))
(br 214
(pk 7 10 0x302af87a8c0962a98a38a387a9a678854c810b11e4d55243661e2bda8e3321812e42d26582e6d29965c9d6a3abe988a582ecb93544e434ca3972758a38638d352cf506a9ca3ac1cac3872aa608d3bd4b2e44e42040791b4d56f54b3d56314703c9ea6987c87f851c792e4b139581058da735434c7f83e434cb96958b51c362d99810589a60d32c4e54e5534c565)
(br 178
(br 106
(pk 7 9 0xc79ca02bc7d234e52ec1ee3954565c3d44c5870a9a62389f21e656424c34cbb102728ac86987b96e1085645c54b34c750cb9a62ec0b73dd3169481184b90c71a61723fce51932ae0af09b1c51512f695453dc18e34c58a960f334d453d479)
(pk 6 10 0x24865c492e42dc790c52041e42f6a3b02153315392c42c43fc1e4b1145204b70ac84094551cb732ce50a29e610f54c5b8f33ac20428e204ab1e4f503bc491ea558b70f50f52dc8111f0499e66091a11f1e4b12e4d3))
(br 162
(br 106
(pk 7 10 0x196c984085648d1245641e6acb721d40f3564a3b4a408c25c85d8638bb26c0c73bcff12f1621a6239366584685da961470a455d59184af0aca1631ea9831c5d9fe0f159d2f2a665859c55d0b5c455c5cab257b7201a91a2c4d0a8e0356e5533d479)
(pk 6 10 0xc78c7b72d98bdac6979530ab99342ca38a1aa67283cccb80fe559ea47c7951c0fa318658dc89b47c792c42b27285f898a3e78a1607f64cc788f8409ea558658dcb2e21e09b51d1f1e4b154cd3))
(pk 6 10 0x6980b964cb159cab81a6c097255da14c5470d9b72a9818e789ca15721ec78d798f64d531533e40bb24c2e4ab63c172c78c79a54ddb935559))))))))))))))))))))))))))
(vacT 144)))
(vacT 131))
(vacT 130)))
end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst F
  exact useF (by decide) cube hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
