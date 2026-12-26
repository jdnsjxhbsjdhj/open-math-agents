import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Kernel-checked branching certificate. The lane-parallel unit propagation checker on `Nat` bitmasks and its
soundness proof are adapted from the merged `Green14.W_3_15` certificates by Michael Siebert, to 279 cells and
17 blue terms. The reflection step (`foldM`) reverses every lane, so the equal pairs around cell 139 fold. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3

variable {e : Nat}

/-- Colourings (true = red) whose cells in `[e, 278 - e]` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 279 ∧ ∀ x, e ≤ x → x < 279 - e → c x = c (278 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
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
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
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
        exfalso; apply hn; left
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
        exfalso; apply hn; left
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
      exfalso; apply hn; left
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
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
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
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 17)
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
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 512 ∧ k ≤ 256 ∧ ∀ y, y < 512 → p.testBit y = true →
    y + k < 560 ∧ y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 512)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp560 : p < 2 ^ 560 := lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hsmall : ∀ y, Bit p y → y < 512 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 512 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 560 * j + x - k = 560 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp560 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2.2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) by omega] at ht
        have hpx := (tile_bit g hp560 (by omega) (by omega)).mp ht
        have := (hq _ (hsmall _ hpx) hpx).1
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp560 hj (by omega)).mp ht
    rw [(hq x hx hpx).2.1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat256 : Nat := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
lemma pat256_ok : SwpOk pat256 256 := by decide +kernel
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000ffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x33333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x55555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 512 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
  (swp (tiles g pat2) 2
  (swp (tiles g pat4) 4
  (swp (tiles g pat8) 8
  (swp (tiles g pat16) 16
  (swp (tiles g pat32) 32
  (swp (tiles g pat64) 64
  (swp (tiles g pat128) 128
  (swp (tiles g pat256) 256
  m)))))))))
lemma xor_all : ∀ x, x < 512 → (((((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128) ^^^ 256) = 511 - x := by
  decide +kernel
lemma xor512 {x k : Nat} (hx : x < 512) (hk : k < 512) : x ^^^ k < 512 :=
  Nat.xor_lt_two_pow (n := 9) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 512) (h : AtBit j (rev g m) x) :
    AtBit j m (511 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor512 hx (by decide : 1 < 512)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor512 b0 (by decide : 2 < 512)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor512 b1 (by decide : 4 < 512)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor512 b2 (by decide : 8 < 512)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor512 b3 (by decide : 16 < 512)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor512 b4 (by decide : 32 < 512)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor512 b5 (by decide : 64 < 512)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor512 b6 (by decide : 128 < 512)
  have h8 := swp_at pat256_ok hj b7 h7
  have b8 := xor512 b7 (by decide : 256 < 512)
  rwa [xor_all x hx] at h8
/-- The cells in `[e, 278 - e]`. -/
def maskE (e : Nat) : Nat :=
  Nat.land (Nat.shiftLeft (low (279 - 2 * e)) e) (low 279)
lemma maskE_lt : maskE e < 2 ^ 560 :=
  lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : e ≤ x ∧ x < 279 - e := by
  obtain ⟨h1, _⟩ := bit_and.mp h
  obtain ⟨h2, h3⟩ := bit_up.mp h1
  have h4 := bit_low.mp h3
  omega
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 233) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 233) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 511 - (x + 233) = 278 - x by omega] at h1
    have hc := hf (278 - x) (by omega) h1
    obtain ⟨h2, h3⟩ := maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF)
    rw [hs x h2 h3]
    exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 139 s.2)) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 139 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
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
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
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
    (h1 : ClosedState e 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 279 s :=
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
/-- An avoiding colouring whose pairs inside the pair `(139 - q, 139 + q)` are equal. -/
lemma not_goal {c : Nat → Bool} {q : Nat}
    (hs : ∀ i : Nat, i < q → c (139 - i) = c (139 + i))
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal (140 - q) 279 c := by
  rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
  · refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
    cases b <;> simp at ht <;> omega
  · apply hns
    refine ⟨rfl, fun x hx1 hx2 => ?_⟩
    by_cases hx : x ≤ 139
    · have h := hs (139 - x) (by omega)
      rwa [show 139 - (139 - x) = x by omega, show 139 + (139 - x) = 278 - x by omega] at h
    · have h := hs (x - 139) (by omega)
      rw [show 139 - (x - 139) = 278 - x by omega, show 139 + (x - 139) = x by omega] at h
      exact h.symm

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
    (hn : ¬ Goal e 279 c) (hc : ClosedState e 279 (mask true l, mask false l)) : False :=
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

private def trail (e : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance e g (tiles g (low 279)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail e tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 560 g')))
        (splitLanes g' (tiles g' (low 279)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal e 279 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 279 g j c s → Bit a (560 * j) →
      trail e rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance e g (tiles g (low 279)) fuel s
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

private def rejectFast (e g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail e [3, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast e g h code s = true) : ClosedState e 279 s := by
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

private def cellTable : Nat := 0x1000478004ec000d8f5bd47b1e980068c0031a00088799e53cef21e878e00165000a33c2f01e277e000a9000373baee4002c0edbb50004f800204001d6001c7001028007c1d474e0021d000023a2e8400458e7b9c749cd8007f1cc72ceab95000f4392e41d671e00078719c53aee21d870cecb84779c18005ec00174dfb7d00043800669bc6ee000cc6e9b937adc40018a000b46d9b580055c000f6001986c9b1366d81b46bcdbb5c701ad8001740039a001f3001058008ac0044cd3b4d00110800029a468cd2b446a1a1352d01aa67e001d06799d356ce400124cdb35000bc332cc400146000aa6599532eca40026600060649918002999063e000ef0003a31ac64003920002d000ec312c4400378c3b0c62985316c240037e001a460981306c018e5fcc9afd0004180070c0022600201000fb2f2bc400060bbaec5e9752f6ba17c5ce000f9000312e2b84000aa0017e5b96d2deb61725ae00145000582d2b416a59e001750009f8002b16458cb2ac5000ca80061400066001f50001d2baae15e56e0004a569598000f40005e0020d0000480000c00450a9aa4551518008495053caaa9c5594d2aea64003c200217000f7292a414a51ca5a8c561452bea216050cb0a84599412faa01ac4fe000d10007427a9e400166001884e9392769c4002b6000b84d9358002340012c99a644d13126e9840035a001964b92d8005a12c4ae00181000aa2529412a49e000a5000338001912448e0005a489218005f12047c92a3d000248007291c46e0019c469198003011845c8ea2c4991525e8a400366001d7000e92228811243e000984390d8006ac000e485a15000c72128410c41e001710006e20a824001e600025000068000540044a0021e3f8fd1fe7e1003ec809f50000e1f27c4000807b9ed000ed1ea7a40039c799e5000c81e2781023bc819dc418ed80022c000d2001e5000211d27440003e00215000131ca720e638e001fa388e1800160e037c739bc3a8dd1d66e40018e000a0368d91b66c40010a0019e358d58002fc00280699a4350d11ae680ec33c8999c4f8cd8004440035c6599500073192644001906398d000a1800588c430e001a7000da8000040002e0021b0010417a5e40021e000102e8b91765c0be2dc5f96d000fc16a5a4003a85996500085162580c02bc6095d0007615a560c22ac62955000c3800268a829e001b1000b314a524002ec51944298a180030c0025e000f42789d13e4e0a026c5493500067800774000a04b92d000f312a4a40038849924260918003289023e0014e2388d80035c000fa00134228891164440029a0007e2188510e4208c20e0016d000118000a0801fe0004c1f87d8000d07c1ee001ba1e879800700781de0013c1d8751023a40016e000770002b800110701bc388dd000710da360721ac398d420869132344002de001a8198658003f86418e000910002f8001486017e001a10001c8000640041e0001a168590b62c05c15e001de158550ba2a05e14c308a4188518002bc001a42789d000c58005204c12c268941404980057c003260004f0001f8007f84410c22885000db082200460fc2387d0009b8002703c0ee000da0e83907a1c0480de0015d000388007b40006e000130000380003c004301785c0c02d8008882c0ac18855001080521403209c1984d000f18007a82408c128440d02106a104003040f83d0004a8004e4000d6001b9001038008081805e0002b0001002a0a01604c0c825000230220801a03c0d81c0700d03a0640020a000bc028098005cc002d40380c020050160203600c3380433001

private theorem pk (g h code : Nat) {e : Nat} {s : Nat × Nat}
    (hok : rejectFast e g h (unpack cellTable (h + 1) code).1 s = true := by decide +kernel) :
    ClosedState e 279 s :=
  rejectFast_sound hok

private lemma four {c : ℕ → Bool} {a b : ℕ} (h1 : c 128 = true) (h2 : c 150 = true)
    (h3 : c a = true) (h4 : c b = false) :
    prescribed c [(128, true), (150, true), (a, true), (b, false)] := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> assumption

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closedAll :
    ClosedState (140 - 8) 279 (0x50000908000000000000000000000000000000, 0x208021241008000000000000000000000000000) ∧
    ClosedState (140 - 8) 279 (0x50008900000000000000000000000000000000, 0x8001249008000000000000000000000000000) ∧
    ClosedState (140 - 8) 279 (0x50000900200000000000000000000000000000, 0x8009249008000000000000000000000000000) ∧
    ClosedState (140 - 8) 279 (0x50000900800200000000000000000000000000, 0x8009249208000000000000000000000000000) ∧
    ClosedState (140 - 8) 279 (0x50000904000200000000000000000000000000, 0x8009249a08000000000000000000000000000) ∧
    ClosedState (140 - 8) 279 (0x8050000902000200000000000000000000000000, 0x800924da08000000000000000000000000000) ∧
    ClosedState (140 - 8) 279 (0x50000912000200000000000000000000000000, 0x800800924da08000000000000000000000000000) :=
⟨(br 157
(br 109
(br 110
(br 154
(pk 8 23 0x3b72b4cee8755a9c47dc07f0f94b1bcb33161391da65fb7092f50c2bdb84e92871b09fea45378ad47886be319106f549da7be13b0f8de93631b7c4d73ea42cb1a9886bdf8f212708c2342d710bebe25728b99aaa58deefb184f87d3e767d9d43ba2dad7d95c92df4e398d561fca4e6b96f428dfc61cde9a868ee6af91eab884f7c46ab789ec637d39fe39b551ec3e15dc4c7fa8bd30f9386d429f5c5f513f16a71ccf48e0211b54aec3ea713b79d4b1c506c8b87cdf7194a02757d5e20db683e5b8b3e1f53fddf9a587c6f3b4fb5eab789b57e06fd4b7d5f58da6f23f2cae37d386ff7c36d2a77521bef67)
(br 161
(pk 8 25 0x1972c062f105bd6eb9da4be11d0daa5bfd4e32f0bddf8f0d27df5a72dd1f7eeb4fe99412b4c4ae098042e770372a1c77ed1f803ad2b558d6a747e23bb4ee0995d94c32b1ea61f8755d8c15f6a34be763f422a96c98d4f97aa4f51efa9f787d577e15d0c2b7e8bf96568fd1e8b2290d1b4fde38d1e6abf2f5595d52da3bc031ad747b8b489ad338ff1589c8def80da5af6aa111ff652e069fc52d87cc3fa56f8611dacfa9fe61f7303e23e1c769fefaacfab481186fafd9593e8f35c93a3d400745d6e6d4394b573480dfabb809ae1734afc4f4e3bdddda022b0697ff6d5229bf0f8af6e779afbe0a40c0b80afc6e998635296a223fdcf74f84ff537cad5bae25c5c6b7d50beaa65fdb8b15e446baf019ccfaa3c8e1e94bdb767)
(br 91
(pk 8 28 0x186c53fe77e263735d7eb18f303e13f166d24994ad3ada6a3acc044259a967d7c5af3ce0eccc4a569aa8efa9bfde5e28959aefa8c4fee72df0f8d4d67d55a3543698fc1ddbe7277b7cb79f0eddfc58ee0bb2d1c51edcd6be77f881baf0bd6f87e08876a61f5fb2fbcbffa9de4ad7987e7f2fdb4c3f947e3d656bf7db5987edcf3abc9856eb4ce7281aeb49bc40c52d6e32f4cac6aa3df8d41a0617f16652ff7b0f894ef6d8d2dd716bc04d63f476022fb1650d3ac7743bb44a171ad07bf15ba63a8bd47652169b680787fe603587c0596081ad60336b2c87494465022b1240e08071f1249c47e0a348e2b5cc4b4e37b0c0f9d5f646f7c048f81bc4d6e2daf05)
(pk 9 35 0xd649fb05ceb1d88da68f839cdf71868df96e273716ab03e8735df5178d38f931b5267bba987c0fbd0d4bc15862aadf966261f399886d08ee2b778fc4ef3b549207edc1248c5fb4c79be46b5a897997f56d30d7e753d21413dc09bcad069cdf6470d51fef5de3dd09078bd227029d43d4bc1fe36c46d4939b8df5296b7371085e4e3fd6339ab8d5ff926df2bb2417da8aca9a38d5668f78baa7c666fbfe5711836da7d7246fa3446ed7895c4e842b05ceb553788e5c70d4465c69aa06f115a3e4e4df2b89dedb84e3b7695de2a356d21388d6a8e5a6251e95a444737a1d1ea23e6ea57513bb735c342b02ecb5558c4e735116e1aae64bfd80cff06f9f32c0edda4d53fc8390a15f881beb3c6c655ecfaf056ea420537be67a367caf5908ecd77cf54657788f33dbbec0643b5688ef99c4b9a5aadac6be89e84e1a372f02b1d86939df1ad9c0d7dc1c0d9111ce62bebd3e15fee3aea80c2f0850d7a3ae18d59369fa90f17df2ac932fa7))))
(br 100
(br 119
(pk 9 24 0x1e7cb0196cbe6bbc49cb4d56de2de10fde26a4e46f5b7ff0f83fc0cbe8f8aa4e4cbb4c7e2b7883e215fb585f03158fc6b6a1a4fbed7e03a232ee25b7f40d7347e6899309df493f7e4fe9908cccb032e75693e0d658115f80d79b16f37e3c612cde76e908d8fd1e2a27f031f93f1e751180744566fb5e3ee577899735b8b06996069fe22f09be37e8bfb347343df1e31ed23f356ebfe5b7cc6eb93a2ab0d7e78cfb2c8e1deac2a2479a2b0aff73564b8319af5f7fd8669f895533659e29b87c9f152f07de7d87c5e375e79f54c5c9f2144b2671deb850e8b519a4f857358436f1627e959715c472a85f517f5966997155857fc36c3c0715cb62f216038a9372c9f337cc6e92549dc69412183d3fdfae7650a43e7ed95f377c1a774724941da7bcef3552eca6bbbefb559d6d2be32f785275aacfbd2d990f4c249bd071597e6928f3bed7e8e77a8e515fc1dac10e0959134caace64c6055fc4ad32f99834e585e7f038d)
(br 154
(pk 8 32 0xcb35a6973d34fea2364597c7ddde4e474a926f8afd2cea35c8f3449870473493c5997863732cd53e614349c491505493aa09fedab87c2be939bc560732c475c5a9bd2681c3fc47037bc43494793f961506f0ccbc3efd0dc472b9bc1bcbff8730d65b095de213febcb8cfecdaa6f9dad556a24fc38876070ffcb9a6527ef8362fb4d48ddf31ab13ddaaf161f49d1c7785f8f1f808afbe239dd9265f66575e647c3bc4b8e1f06d038dcfb270564e5f6a6f8e23dc47fa87e15096df26cfa8e658d70c862b39a8927ec9a63e21ce38fd4d7abdb82cc83b78ad98f5a8f768f4b9c407e672ddff1bd480f91ccc700e0972732772dc58e78611f5ec3e35cadd57896e694beed1eaf1716d561b0fd596e23b4a0ec3ed54fe3fc7ae5bf0ff1ba1)
(br 161
(pk 8 21 0x378d9bc4fa6c2495b93f1e69979f50d8bc548d34c9c1e39cd15a4702eab5f1acae73618ac4a877fc2bfaa4c4e438188dcbb7ef8ed8f35b50d36f248967b86ddaabd2b393f91a3ee032b88fa682ffa2e13f68ded45387c85567743a64bcedcc592faa3cc36f08ed661b2a6aac473783d849a5e026b7e5ce0a40cbe86554ca43f6ab716118d8465567cdfef996de0aa341522ffece4b64937adce955caab0b2cd49f0d2fe366732cae6a32efe348e603b25ddf2fcd32c57bf6495a8724a7cde239f50d17eb645bbeca497d5960d99c7eed3eb1e61f9317e6b9897dc9c0e40ab3f789fd87dc6364bae747b0f2dff35adc6b46b0fb0d6e1a3bf6e1b432dd1ed4aec265aad084e15698bf1ac3927f093f1e65ab9088dcbbfef26aaad79ade77d8ad87c1a47ffedf71)
(br 84
(pk 8 30 0x1f606b2e2f3abecee23e9917a247e19a23f482a1cf72e78398adc5c7bda6735fceec07437d4ed8213e0a75519b964fb4ce7ff30a8a1c2a2b41d6eff847437d5867e45ca2b8bffdea5d96376abe60166e50a831b0daa4c1783597de838fda54e26a662f9acee65d44d68e05dde26f79f5cb19b524e90c5fa39df261aaf9d76e2fb2927609a5a65f2b26b5c680d7d807c370d8556493eed532ea2cb00bec1aab358954732ea2c2238fdf30374c5c5e6a2973133fc563dd7cdefeadd1f34855a65bf71972f24a88566545c38bfaa359a15baccbfabfad24e0be7c839fdc33526c3f11a72c5fca8265929966711b0cad2491f0ea74d6f103)
(pk 8 27 0xd538b572cd1e053589c44cb38836eca4d63f478689c371b1596e1f93b49cfec3bf0cbe9f13e5d5435f2c465b716ae41568a8031b1aab96c520d8ae2b566983fd87c2a8f9972729f79cdc4e5996c0ba41f1ccabca8f11a27cb0b88b872b4cba3e923f7265a634d2063dc94547e5c4acc40a84018377e87c4230ff057dbc4851e06bddaf61f47dbc0972cff5551eef7168f9be1fe4e6b789979a248dc5bbf4d199bf0807c14464e5f6de2142a2760399761dc5c5bc44b61057f727e3cfdd167320a6e1f212d9268856a2cb0db0cd580effa4cbc47)))))
(br 102
(br 130
(pk 9 26 0xd499fecffa123efc2b5ae515a7e6ebb5de359fe907e853eda219105bdf769618a1f6a75a7d923145805ef1d95abeb1917edff06d9f355bca93f11ad151c9d4364937ae59623908dc05ff358f904d49fef4886aca759d82b3fe24f9be93ff8ef78f17347e34a0b8ddaf648fdf3b9ef9e2ca651afc423c7914fc8fbf65ab43f91078f10537a44be4ff4b1abed22472cec3017fe8a458293330fda4bf11fedff36d389f23f4e508ed5ad21b8b77c8e11ec6ce8fdff47df65b3ab54de374fa676b08e9f7d94b1b96719ab58636f888076dbf17edb4e1ba4cfdf759656b0c5469238dcaebf0631d51353b0e08d727671aa4d861b72c7b0f8d7bcef35c502e7e36e922fd994ad61df86adf73b9132d38214ec0bdfafd1c8f17f26cce91393b5597cc5de8b377e6211b17e0876eb37724b1999f68fc071acdac912d8677871895d3595a91e078ce97014be56b4d1c6add2b4beef296a1522c3e8fbf1f7633f23e1be69c37fc3625afc8e65b9fb15beb32cafb39b3fef4e4fa2bf137164241c3e9abff1108059f718115b2488d866d7fd961b79c5797)
(br 65
(br 167
(pk 8 20 0xa25f95bba119bf970f5d224eaf87796ca2b4d2c79b3e4b0f9945b3bf13c7bfbc866b4d7f48f23b9764bb5ad12cad12bc524e5c6dcb331ac18ccba396ce95338d2f893932ea22521f7450f90ee5da47666158a08f0e9a8d1ea8f89dfd2f9d7be2fd357cee2fe5bfa8712b285cca913f7d9cd9d267677af9de0a1dab4c5e23a52fcd2a6fcac1dcecbfdeca46f2e41dd329adcb83ca3d0a6238b07cd0d)
(br 174
(pk 6 20 0xc9ef1bbbe6f4d2ce19aa7974526a963b9fa8e5480a57a4c46ce57041dfbefe62335688b7f456173ef29aa0aa3d04ad7c568da56ef54149afd476908e33252fb2b59cbe1f)
(pk 9 27 0x1a67e8ddda694868a47f2e826b4be5676facdd8d0ef67559df913bd0ed9dac3bf77251e6ed4bb5237e23f74574e0af748fbf4897c66efd215959faab489ad4ec22057731228dd2bef43234850563ccc6bfcce699991494d3922ce69b677fd7e3b154888e8a33ca4f93e4eb933a2a8f37db441d35f08e8a07f970140f35fbeae34d7e87dd7addf568e94d6ca0bae50ebf71b2cc2814ea6b5f1d457d9e44aad383646fe84786e91971f11a676cf7e82369f94b1e264688547a2ea5a72191c1bf151f1f6515b0f94b249392fb6703eefcfcd1cb84cd2bfa0ee1d7ee2d5d562523cc360e23761f22c1697cc77052188c7e6b2b4c54f4708eb91e26bf4403188763d69bd51f22cbffdcd36b3bc39c66a515b7229644d3471fa3c098dbf7547658ac23c88478f61115e6831a9797047dd0adbb1534dd2730c55e26381d03b4a3c0224713e142715035af2847c91bd14297632385418e673f7082ad8a2147e8f64a674d23b5c99c6b5cc527c5522b60d647568ac270d10aaa924a3b3ae40dfdcdd8f6bc99e3e754d2fcbf569d4569a6f524b6747f9708ee5f278b02b529a8a432b4d6cb3b8ad7c238d6f5af96d23dffb)))
(br 75
(pk 8 29 0xea052b8b393e0bcb80bdf3bcaf5235aa94e77ee4e5fed87ca7bfb01d52ca8e715d7eda2cc86a737b0fbbd86a314a7e315d3852c3ecc6ef3f4862b90a44c23b7d3ee5c13f039676ce9f69bf1f944ef5104d537ed204632bc382bf0789669e5381c8eefa47ecfb5f30a718c1ed9da8d322fbc6abea71f953a4eb4c9a7db7f15dda4a0af8cbe0378da8fda4aed7b4c23e4b597e7db794b56856bb5a4d7bd42a3b77c15cb0530c47aaee98677a82b8cbe77ab682ec3ea9f128ee5dc58beb335b0f996b3b13ec2737bbeaabc414c3a92968ae361f3307dbb9388cacea6eb7ae447235bb7e251bd1abe41c93fee33f17e8f2638bbf35a89de56fc4c2714894b2472dc6c3e2b69d3efecd)
(pk 8 25 0x16708c6272cffb9555b5134d09fb9ff3b74a13f1665afe4489ee8b3f88ae2a13b97750e33bdd65a9c0d15ae44a8b7f586da3b41ef10dbbb1f5c91c64cf8c5b54e2b5138ec6751bf2c4eb30dbdeaa88ea39be478a9d5e32630b1f58cad14e56c7f975c9d4aefe8da4e0e77890967272a3341b4ecac1a9bdf1ded5e2044c5a5dea0d6de2c2a6f296e072cea9054df826977a0a296627132967333bd471b68dce02e59070f80b4e691a6082a8b677e9466628af15700d1522d44663cdfd5711b0ac30226f88fc61d98a9ceb5fda4ae36f8b8d528a98c410d36b8d4e237fc56c34e4a2cb1663b62e321cfa958be1b07be6efb))))
(br 60
(pk 7 22 0xbe916a72e063bb696fba77c089d6dc5ae223e066a2140f155df4f8af0c6e945aef3adc0c4e2a8856f19644d7573be6faa806e62dade6934cb8d9554d3a885d516e824ee5d226f854d739fd42732d4852b886c7f9ad228d77c8e1af145)
(br 104
(br 66
(br 55
(pk 6 23 0x2cf661aefaaaa5c81c03910356da715c67b89cb9c06a397d4e79e457f6e8f1df0d5c86d7eea0a7bc1bd796fe2fa88b6310ad337aa7de227238d98dadd73b8d1e27422da48271b5fe1f)
(br 40
(pk 6 24 0x1b1577831837c58ff296b1a3d87cb337916aad7b673dccb37cf996ae0dba51bdae5391df508eb8b5e696c92b9bedceaf1)
(br 50
(pk 7 20 0x325d857d4e9fc5c6e6fc4cf7e27239bb87c56afc04c425d3fa1cd72a8bfdf3088e46af81e5b1380e5035a40656a9daf6cebfd334e39699ae12ecaef96d1abea72b405b3b4d2e16c351f6ce2ac8a0e139581baaa106d87c47349)
(br 79
(pk 6 18 0x7fc1bcb397450d2e6e265e141b528df1e7e56b25ba8f7fcf393aab6ee2c922962715788b727ef9e75730ebc79c9f0f852e291df5)
(br 35
(pk 7 26 0x820f40e8f7ee4e8a2858a2adb9d4fdd6c8d52c73c27fc8516dee6b91bdf0d1bfea618f813f7d9480c35ad2cc27aa903bea5b35ec62970348a1c55539245745af78afc1b5ba11091cc3b38b771ae2d32ce6ea11b3a9956e0dbab24aa3af2e6e87fb39444a59d288eb73e946cea0c621e5ce60f2fdae11c4effbdcb748adbbe2f829bf1fa9da4d4033353881a4ee5daf8a1fff5cb)
(pk 9 31 0xd25f77b676980361f1b6ce5b83852f0d8cc3eb00e9c562a8b3985af8a99d22776ce8f9ee47398a5ad884d7a290a3e47614b6a701f7a9164c43713abea79d5ee456f1718e787c616f54bc587c2af3beb6e3086ddadef17d571c9bf06d25df138a1cb79e79109e35f51cee4ffab9e77508606a74fed30116f2806c4ae7cc376e59c534f7c8d2b09c1b2b7ee0347bbe0256b0a3e0f1a7ced70d2dc6ea2f9c9cb7f274b652c4722b746722c972c6a5caae5c0df9d1158d1ed7b0fe930a49148360a7b836ae38c7e7b92dfbe6b8238dba84e56fd4035fb66aa88eb7422de11ff1b47ae5dee5d52573aece09c6f272c42ffa34b355447695c9e75b52e11edc660d04f960d9132fbe5c5d465a111c1a5be5cb7fa847f110bea270aad257398696dbf81c214e5c6c1b493a82a1b09fbe13b78d4069fc92e5f47d4f144972a869630da962961b2386684b70d8294e2bd9de23297c475b99e11072f92434e951f6140ad9c4721b881ab9013bebe8dc906d92e6f21c3e2e4555f5381e7377cc311555e2d9c5744c3ebc07))))))
(br 82
(pk 9 28 0x275c51f4cf6ec282ab67b852736b5f515b725722cd2df0f9372915cef96e2ace77c557d481d16aa77dd45bc8bbe7539a6a7caeb97fdbee922135f6ed28722b9a9730a556ce9f2b877b9022e347d455569cd0aaea45b8a4cb8b0f93846afc53ffde2a8be2780e4e3f09e7c922ab1b35a7be22a8a23725cffcea9352e5713a07193a4e14a972964919bbd9385499675c90839d477fca5d96dcc2f2e0d538b893f7cff1b0ff16e9f2b9679149fdc0da2dc8fdc68f45c4b5bb4d4e9f603a6a34dd272387f886e44597da4073403fdc473beee5cece25a9f09e732a487306e46dd1ed3df37a94b611236e8b34a3f0a77d85d295cbf01ae284913aa29df495bcd0b3a4bbffb88e3be331ea23b5e5769b88b8971ca93648354ec3e36b977b8d6e3361ce15fb94b7fdcb9cd8491427f973f5078bf4d1aa8e3346dbbea495f2d9557564bb48bff329f82df5669dc8d8a45a381e872b8d90dc41b6f53bc8e54e4b9164d1efdd4ed7)
(br 84
(pk 7 21 0x1546b6f91cefa2c9778b270b4c1b5bb9cd46b54be272486b45bfe3635939cd471adbe8f2daf8e785722fcf9ff3996c7aa7d25948d3fc1b13925e77cc0f469ae35c39552a8d7cb710d04e87610135b49169f0d11d725b8384593958e7225c53f9dc7f88534b41c0c37d6ff7)
(br 55
(pk 7 18 0x11caae5c08923e77d4ead513834b647e28fde444e42c2a5ee20dae405f53a8a9841a8ab315d34ea0abceaac53ceb645598c3728aa723bea294db98a0d1b79daa937fdfbbea754fa9cc2b6598ed1b53a348e496ced7)
(br 48
(pk 7 21 0x1088b35b71c28d03535aaca6b0a93f72752e2841b8d5f26e1f2aa8d15a6a3f35bc527454e37b095aed69df9fbc891a9a7fdb8f779cab3466a39bd5fbbea8d47dff4981b4981134bbf37a90b08ce29178cb9b70ab22f12da7c8e06a494767)
(pk 9 34 0x36e6b711c7306d14d6b715a5fb7a634d1cbb2505bc6784e5e34a993238ac1f7a2be3f7a2b3857e5d14345f5f9156ed5c237c68ad3e37ab84775b88362b720ff11dbcdea0442ab627027d206f75bd951f1aff70d53839c0de5c0693b0f9d534a5adcae552dee5248f8a5c5063719672b9936ec3efdcb9730a811289589cd2c1bd52496d71426107f8db9bf73aa7cb89396c2cc35cb8aa56b4f9d16970470630aa7dba2a9f5d9ee4eac3ed508f341ce11d34ff138928449212b0356e444293703d4b25cf136ce215fbdcaaa733dceaa76ab0f8aafa9669aa5c922482245ca4dea45574f81a4e30909ee88b0afa9d5949cdfb966aa926e47f95c4e292e41b450d696136286b1b414de5d84ee8db912da6a749811648ff1391f8b15511c5391d632b8acb38353e9a552ddc854925ca69a46cbf0dadf676115a7c073f95515628b91b47dfbae223a34b6842aa6931b0acc457393124b792e15c6c0da1155b3a7d556f0c67fc47270defdee48d459fb868377152e35afc4b9108f2606938b91b3589d552d88e84dd13a97698348724e62ba3339e761f1))))))
(br 94
(br 130
(pk 9 23 0x779df057fc52814aa07a0ea3aa452e082ab5b72a7c4b1b5e6e377fe2e400ea906cf345daf6497246d56a54811ad6f4728eed83429db56bd475ce2fc118c678b7d927582ab5ed06f7450a0078f07c4d799e39d2b9cc7ed2f71393a48852f172e5cf4b1a8dbddde6574bb73796f143f68ed7b488cee8f789bd22d5051a81e6fddbf08cb73bf4d8c69b95bd11ded75cb0a52adcaa74b8f34a8ee8e636510d8474ba19df5c8b9a3af1cdbc9cf2e37853da155daee58dda1b5680ab7371656fbc46bb9b392d9bf56687b81556914fe57016c6c36a0de928edf1efc654c7947b70edcbc5ce63f0da765b3dd87c42b54e6b1b4b0d07c4c4cc5686e0a35fdf7b8adbf24748efffca5f8852ee6aa6f15f0f972492e5b7546a9112919cb8d9a5db1e37c49719bec2e90db5e8f34f8cd0ee65c89bd5aa9dd14a77b703)
(br 80
(pk 8 25 0x3189572b74137dfd3bbc46bb2e453fbbe173495269c3e9fdda01c69dcab916a32e7325000f6e8b0734c4d01dfd7183b9753af13fc6b4898a8e77fc5a6c95baaa737180d1e776eb6a3df5e5d1a6b41d47778d4c901ee80a8e2976996a3a40c6ee37d87cdf2fb8695ab767f1bdba4a20f3fc5374dfaa5cb6a46fc350148bc47d5befe7747b56fddf56891bf39bfa23894170572cef82a297f6e9fcdb98c4fe12f22d301555e20973d43577de2a5c7f9d826d33b9f76637f4ac0d9725bbf9a580e0e8f2269fceedd64b95acc62b7f56349025f75a49c8f15a02f1559856f6a54a3f4a8e24985a149b632e7f71348e49bcce60db4bc46eed91431a66dce54b4bc4b390d7e1551dffef09cd0bf51553bef8d7051799fa8efaa5f75f935bedc4e55)
(pk 9 27 0x8a3e82be06ca88ae2a269052e203d5369c7ff11c5697f971ef325bf78aa2a5aa239b455a39470528f6e51dbd3251ffee5ddebf9aeaac91aa5f03251bfda621868380b454b05c98c82917735f5248eadc827b93bf782bc65cb542aff9b555cb0a96bb0e2aaedcbf2a85bcb2b4da3cca3d5483ffcb76f9874eb5455ef9070f9ff61b2daf5bb0f89dc6c29dfd5014aa45239eeded415504c40aa2d21568ee5cec2ad8deb619f8515fdbbfee5d6ddf15442ac7e25158dff6a9b4e5c290a80a0bbe6b15b4b9cbd48ab55367225ce1f24b8cef9d6dde256619eeae00c1b91ddf6af1769677b95c5558c4eef33b87c01bdd111530a751575449a2ffa29b43abb5444e35edf6d6a568fc2a573b40c15bf9ff158c0ea95fd863f35cad331ded634efc14539db8696da6f9d29ccae6fbb2e50b555f8dad55b9be553555a3695d67519a1d8aa7793b0a52c2a575b8ae6dcb77c57a038afa611dcc46bb4766f0a97c7eee59caee5ffe779da1721457a211cdaed77bbe5771b4cef5273ee2b9b524ed39e491f51d79ff0309d6e8dc3e3bebed291159cc55311f9a8dfdaa334ffbf7d5047bf72eaddd1b)))
(br 107
(pk 6 21 0x2dbce922ab2d116bdbd3e06817194b368ea6e2d9fe6f9ae6534eee148bc436037bed3658aa6d5ba34d75ca7d85e335f5)
(pk 9 26 0x6dc365259bc44ff9edc6a57151ba47a26b9beb929c6b73cb8c3cb1da882fdf3f7230ef327525efc1ce7715f0cf932e6fdf855555ba7f36a0fad1ea4937516a5c6f6b15b9456b4807756e6d65b29d8c372e3f36a6dc9256ec935d5986251456edffdcd2c6e3f24bf7cab77cb9f98df045f898dcda470efd56fe77f494b72e736b4c36f2ddb7c70883cbbbe9fd6eed7780c6be253591bcbb28ee8244d7f036a35e98c73afb2b0d1cc33cebe026d698dc8a07ff1be9c7e1e7b19dc785fa964a7f769addf77b4c7e1dc7b11663cefd1bffc46c99f30d728d0a522ef94ef18fc0447d16a9fdd0bfded347c7f96fdf011919a769229fe30a5866b8913167571b5a3743dc93ef765818936330b988a933437b73a58b3faa6addff6e9cbe1b0a59dbc39b784722fdcbec3a5d5a1a11c35b8c060ba35a4e3c2903ba8eb8628ee375469a822dd513bf353e39bbe716da364d57055f3ffc4164bb436b895cdaffb77ce374d4f8cedc69492306ef3e19bce2c1136fd4a21186dbca3ad17da59cc11fd70c1b239e740e77dbe39db836da573f4aefbac508cf3a8e1a9d94da569acc33737a675b0d1bcff27))))))))
(br 119
(br 113
(br 102
(pk 8 25 0x216e7233688e2594445bbe239dccc17f0f99cf8571a2888f73cd7a61df9448b478fc18cdafdc717363e2b2fbe63305cee4380e7163b61cd92211d12fd0a43c3b9a90cd4f86cae152b50ee94d3238cc2383d84418d477fc57fdcdac3cb0ad97f630fbd7ef1f3edd2b82a12e3c9ce509722273af1be6d633ecb9573ab657cb9cdf9ac07348cd091f9619bc4dda5da84bbf186f4156ac0748ac6bfb038671a7d86d974727c57c795a9151d971f364dff304761fdbc4ff08428318d2a38fc66ffa3c8647fb5128cdbf7a7)
(br 104
(pk 7 23 0x196b92965b08e2a75619bcc4c6f0dc553b0fb642f9bc8b7f729b77c149f8548b4ed28f1bd36efad916973a91af4155be68ff0fcf5af6cc0f64a9da4ee8f4dcbc22f8bfb2c37eec3e11e6fc43aad85565b0f64de9bb3f89ddba56b24d2cb6cb45296ffa8e9fd1e6b11cffb78ff2bb673c4a5ec8df3509e791)
(pk 9 32 0x17164b8318aa6b9d72ddeffb783ffbebe6b6bc98dd2de2ab29c461ef86f967ba6c559a416a154beaeffb5e6f87fbd3bf56849a7a3326f7f165c5fb97d4732ef155b8b59845e580c56ab78b4cd63607f9b59c8cd0bfaffb7bf771665daf52c77cff359974d86de2ab296feb8b07caabbe2a2b86dfdc31b628463737dc5a673ba7c56d79ee659fe22cfe88c5645a35ff03e6e06cdc3f88d1edd2ccdeca72c61a2e7da65540cfecd9719af43fd5c425765c7c28e6e7501bd15c3e26b57fdba8f438d69ad22d5473ab8b698a4c4c7e3df123a9c376353e11dae35cd9972101bd77d4efea6ad8efcd26e5966331554e5570cdea52d366fbce07c2a1bd9cb881b4d3fcd5a607916f121aaad7aad8652d0e16f0cd5ba2597cfdf2f0f987c59ac2a01f7cab2da17f45b23bd36b67a23a883b2e6a89394f8fc2af9bfe2b4462b2fa35553bbbe035fb09d6153ddff4f9b88e66b7b0d0a2bfa33b92aadd2e25515a22c221baf9b418c0fbce1b11bfec345d9)))
(br 117
(br 136
(pk 0 0 0x0)
(br 116
(pk 6 20 0x2ce6bee75fa2b01d42cd2aa92c3538ccbd72731bdee5fecbfe71855f339a9c9cc18c93d1fb0889594bf350665dff61f9c838185646e19b80f57)
(br 130
(pk 7 21 0x459dc9abe78b13741ae4ea5b2fb38a0f94f1f38ee1a4d2520a6b526aa53f8ec9a8d1db5538b722463b9a96f2c352fcd4222cc947866d595dde718d11bc8dc6f708f6589516b1a354f350623094f308da935444a5f42f9c44599856f1a97a4586e30d85f142f772dee82d313dc36c9f106be6236580fdd53ffc21eebc4d54719ab8467703)
(pk 9 25 0x7612c566987f5f1fa9723912f8b2f1bc8573711477456b96c9de44119962b1be7e8a8fa393b2f6114fe3ce5ef15f5c455b191f05c1f5385f2a74d566b1f8775f0b8cb958574e69c397a0e2a81b2251f14580dfb11b4d447f81f731b82f9687648fc4a1b3511997ba6b1ab75f77e5490b75146e2303eca562165c65df8626be5feed69ee65a369703e1bdfcd981f7da673dca5615dc4b8621d5642c120bcebfb49668a3737cf8f74fafd0ff132ce73632a0e6a4febf9665cdd87166838f1be6735bc40c24b7a28de88be5fb1351ad165979bee96ca58517e58ff1cef347c465e7b2aa94a39c390e4a11df9ac65979ae8b8b13ed947cd6bf4524eb4e736f132f346a01918d5dd4461c5751de0cd26a6b54fd8a3a46e8b344fb4af36f3aa3f1e3ddba822a419bd3e5e1af449118cb5556632d7e73777b8dfff18fee41978c48c8d4e46f17a8a9d555566bba65cd7aa75b))))
(br 85
(pk 6 31 0x4353aad45925cdfcd39b0c8ef63fcf41f9beb61a3b8a8addffa8489bc8e75fa83457551efc406570378c1f91db3835dff38f72cb3b0b6436493121)
(br 97
(br 104
(pk 8 26 0x2495d254b1248e5b1ae28fd938bf1371b2c2a4aa9135afd451a47b90adb94c6659dcad295deb8b25c566bd90d2d37722b6f937e235985cb5c4917891fbe08eee1088a2cb23913dd28cc8cb23a2c98ce94560d2f2fc1a9b399fe58c6b955df158550d39bebc58452fef41d96569ae755c43f9cc73b91fe49155e2faaf9220d39b2491491fe77ee2bf1542f5c72e0c28e5acc556b5de8d13930388ebf297d347cb61ffb22cdbcd688e8d22cb65f5fb59dfe2ca5855f17a069ccb9a2492db657e77de88e2a87fe5d5415b6315b364715b060d658ad4bd3856832dae45e7558c4769a3596845f195537f5c4eecb2fafc5fb1a978f1fb1a83410860fd24c84bb19dda8beca551de0e77c0c731dd7c5f45f89445578bbe77c6e48ee37eed393e17a9ca59bc8e5f117e25b1d2b9ae29b56e1)
(br 92
(pk 4 6 0x29fea11b7bfa7a8a49)
(br 102
(br 162
(pk 6 17 0x8e8dfcae6d47aacdd3bc96f6294acee0fe7ab29067bd9cd6c72cb698eed7dfa3947925848f8fe07c46df2aada7898b47e47da7872ca47)
(pk 9 27 0x2b6444a55e56115b7e5f17c7e096e74996d423cbee0d0bee94addf172be0f9551241a873b9aa0eec69df22f088faf88445788fa6159185736263510add2b25d36f423e268b2b1edf9bd4259d88ec2698fed9d1cf1614517c59ad3b11d7fe22f8ac3fd6bc4d5d7bc2b239a2422587f17c35b39e2d9c85d2d93df47c41918730bd699e26a22f091c301f741a4c6773111b29df3d4daaa9a591c779115b3a427e0acecbf1a11c56b52f88cc92b3bdc81a3f6175096c27a9b4445611c8efcf152eb197397da9e256618d0af4c2176723508217bea29f6ca2bf1377ab31909a588e7e513d8f88f91cd4777fc5b580f229eae5942be2d0e456a8e4a2773fef28c89dead3f4be2f61fe63cbbf9a7b3314cbbcc4c45839611282edf1eae44bbf159a6d9cbff7968c3c5d2e11da97e1de1f134c8b34ce3bf53a0d617891cd9de22b5f9553b217195d4bf4bd680f9942347c85459361a77ec87f5ca972fe92ea0574728b6ff16bf6ca7215a719bd42b65328378822471182ebf1597fe2d554449cd13bcad14baae110ad36c26abf12b2596da1d9ba56bbdf5878d6ea15b7fef99684b9c26a37fc57cca6ec720d147c4ac7e5f2b6445cf447a56227925fdfcf15f0addc7aad7b8f))
(pk 7 25 0x1fd2b23439cc7e1192c69b79548fece1fcbf8335eefd1fa855a70556f7163f23ea52237d1fa9ade26a9fc8e5f15f9c1554e4737acca7155226a0378b67699ad712f88505c560f97eea65c3fd079647ecb0b8c920d))))
(br 77
(pk 5 17 0x6ab91ff5273f3fd4ea52d3e1b2db79be32dd589f50318868ea43063157)
(br 102
(pk 8 21 0x450b61ca2fa96723cf5636b23f7245cb28b151daa9ccb15d064c70fd9c6ebd2faaa8afacfb78c507f67d8c9fb8fa9c6714dd9b65b674788782c9599728f62dea38ee7e35b56bcf708f457c2cb0aa3d1141bea84659f786e4d31e6ea1367d79ebeaa223dc9dcf65b21119ea3db3b6436c2d7b50ab8ba932d4e223210d854a70decedf1e7163fac7a291eb36f0c634371615f10961df75e8577b15c6b9538eeea0af75085f48b4c4abf15a890b7c7c8f1d5ad92a15df0d98b8b71ae42ad48feced794ff522b7d39)
(pk 9 39 0x8ee5abdc0d1aa6dbd6c5bf103e37f1bce455f3dd47415486d1f77a0e07b4b5a5cb5987363dd0896771177764dda711091cf9dfbc477a73f75b6f71635f7cca7f88374a874178bbcb99b614c35b0a8ff716e66f94ebf648fcd51ef12fbbee2d712b9ba4737c7ff9c8baf27c7bb98b32c67b9075f91c2ad3b251a8f87f6f1d56d3e5fe0ee4214546fe30ad47fce7341d1052df1bd08667fbc4b9ef847d7fd4730da3e42a150f538acfaafcd2c2f12a9a59662b53a7c77c31ee84614cd3eb6de5cebc652aa9701b4cd69f2e507c29135d556bde22b519b2e27778b0b7c5b5710c1ecff65ca48b61ad950747ee4c9d96cea5cdf4dbc5af3f75b23e0c8aae22dca1034ff0de124ace54854bbe03c075fa9769bbfed4ff56c90924dedd2b8547fe591e6a20987b24fe9a3ede5b5fa340d1b27ea49f9b0739716b27e0c0d8a6cd38987442a6cf17f6ab1cc1f21e2ccde5f1fe1add32e7dd14ff7cc3117b2d3f13655c47fd4861545312b81899fed08364706f5e37a7d2479fea3fcd737daf43c6077fd5659cae1b6ce5bd0ef726ca17180d4e5b7b)))))))
(br 124
(br 113
(br 110
(pk 7 22 0x77c5b2cad444387df296b76b46d08c3b557be85ad2969e3aba51b499f0dbc573bf550dbc5671a916276c94edfaf30c5656adcdf2246adcd677b789d226bba3a97e91cb29dd2b64aa4ce9f2384f6d13886dc296bc170db7586df38b212fff7033be4248b7955c32abe29f0ff272726cb7caaa89556e21dd11ee21af964ffb)
(pk 9 28 0x11cb6433e6d556a722ddc06272b89456c3554a393c4a2b13d899be8725c4f1ab489898fcf737add09718d1b4deef3506cdf77692feaa4de5966429725b789e3a680e3bd3f645cfa4ae172ffaf06fb6ae37211cf93de207c74a9f239661d88ee96a26bdf239f397f576bc47cfbdcefc7c9f7894b05d7158c8b48b5eb95398996607cfc4f2713c6ddd5b13c6db334661563672e11fb2da6bf6d34bbe2a2b774ee6261dcd815f7f666a050adc47322efadc040c361580d22de0fee4d31cba580a422f15293dd9cbbe07cde9f9a4886d6ecb3793ea86b35b2b73e42aa71ea3a91d8661e59bc665510708e9ebf6bcee8f37b5534cb6b954066b698af04844d1b659e2dfa47a86b36d26ba97539e27a8ab9415156442aa44ac6ca1c1341da66b5c95dfa774d2aaa5ee23d7249a279de7cde423791c9fb76948a3777ec3c4deda8f8aaa2571badf23a7cf1439ad79e39227ec82e912ccb38cd7161adc2a9b7b))
(br 121
(br 110
(pk 8 30 0x5e9e1b7fd3e023df647ed3366a5aad851ae7f82b6a15a7fd43af16b383fcae44024a0afebbab70ffd513c912b21cee2b4fb6594bccb9672bb542b756b13c6ad74701856c36ab64f673a70a5addb4cbefdc46ffb13ddf2ccf95143b2d4e0ba0aac470acbc92c93ac4abfa8e59daab8bece706379d465d922b61a8ed79ee6a3dc476f1beb7fab6bec23857df2071f9672482e5e32e73d5f10bc38f2cac2faaa22231d507f532f257f1bfbbdf02e83a38cb7513add0625d527e9e3c6d1eed5def13bdbe2be8e8f64df8f3bb5071e3f02eeaa3a0e15f78577eab3b8ef3bfcc1df7b2fb563515fb52ff5a365a826bf58d32576bd961b41d568f4313f24cbdd20d6e5c5d754bfa71aff655)
(pk 8 39 0x7f4f35aee215afd95553efdc1747cbd4eb934b32edd5f93f344741c1ff55df3dce64909e23ae2b941d56ddef5f9ee73c3047078cd471fa3d3f82e6cbeaaa9cd71ef41cb361ae54e912489406d377cd7441ff0b2c4fb726b542a7baddf55c80ce659d8544929164ae2efb2e0c367791996717b2ea570bdbade548cbf5f15f95e5ce4a886cde996eaad4e2b24b2cea551ec9c8f4d0aea372c3779677fdaadd55139bed365bce11d865eb885561afda6ea5c8188fdda730cfcf38a827955dc4e52916ddfa8663661f884faa6593cdf063aa0dd616ffba2cac0aabf8f6ee551159349cde3f41c3603789ae442a93456d3cbc9fb))
(br 193
(pk 7 26 0x4fb0ad6a9857deb89672cd72b7359d4e6aa857344fa3906b73f1d5df8f1d608ea3aa8e3f76bfe9f24f7c66ad01876996d7615bcae154dc754e487d95e630db508665e37acd4ccb0534ef59ca56ac914d3ed7a6a358535ae486b7dd2d93ff69b)
(br 116
(pk 8 33 0x8f512af9d1ac30aae627212d9a8b191dfbb8c8d473bc6d35d1f03e5e5696c4edf7fc4f11e7c8393cfc6d3308777e6133dca348ef11590c0fa8a9dc66fbdcb917acc238238e6db95c0cba1d562d718852f5f9ee2a8ff9ab76d8320d671a8ac03ba8fa8ef12b4b384fde59a0add1ea609be24721fa94f64b753dc40be7cb3b2429020ad856d8e50484b371b656e569bca6b89b80378b68bd6e42926e908dcdf1f8aad95cadf542a9b)
(br 107
(pk 8 35 0x2853dc6cfbe6aca0271c1dce69d6aac7ea939bc47bb7a103e1b34b1850a4885724e6177e3e681bd6aac238fdd11fbbe711ef76ea0a9856fdc92cb32ee66c39cd98597ba3fd6cfb00ee979062b0d89df543bbfc586d27cac667700776fc9285b265d44656f6e9a5a8997ef9718726ad8866c9a4e3dc93f6159f8665ed66e8de5bd22f6cb8ba71ac216b49f6d6fa9497f062b7d40fcd138cc42f73997ea65cf9d4e2f370a9d6173227737cd2981e0bbc47b9cd363c48fdb8d4e9ff38d7237163fc2a9b7d55615f7c4ed9368dcaa4da68aa53b71dc54a1109b9a5dcafd84efa985f1e5b34d3815f7dee2a54b68b9421b9a51d1afadb96e5575)
(pk 8 26 0x27b51aebdee52dbaffbbd3e13fb5e7a96ea3edee30234f7b8fd92d28403a72cddeda3767d3915a8d77b4b98df0f0aadd46931b8b1fe6b272659efe777bfe9f1b1bd962734f1a7dff59ca71416f8cb46dfeaa35edf4121a353eddb7095961fa3c576f06249948a5cfa8ece50f37ce6273ddb506aaab86d658a5ace9135a3f7465b789cdb523f19a0cdf2f0a9cbef9ee834fe252cc7f9ad715ba9de26d371cc6eb765952553df64cb17fd83fc9e56ee811703a0cdf1f85ed94fb81ea4e32b6dcd294b648d4cc75371fbb0dbdeff5))))))
(br 154
(br 121
(br 110
(pk 8 24 0x11eaa90ef4bf47c3623a9f2deb3267cdf27d3ca39a9e93c14d97327d4f145295652d4e65c3f0e40e5f83156efa79eac7aa1272ca58df4e4361f3993f8e7de273119676151f3d41d4eab3b8bf4fef11cae6d6ca28fdc76e185efefba93eed10a99c4737bf73d658dfef90fc9fa88a4f6a36fd4471ab790c99e8e2fa3d930636a0d7e07c36c3ee265fd39146fc1af311ec60e676dabf295475e6d5aa9477d5abafa1477de27324cf85fcb6ebc5af272e2ce6a37e3f12396d4573eef5a9d63fb)
(pk 9 29 0xcb77dc5a29249e39b0bbcbf350641e1f619d5f56c922756ea88fd1ec919b54f45f8b3f7ceac901cb5ca8ea7831d57e9f5790787c7dcef726adfa8896d32fa9c4f4917d6dcefc18fc52cad4e37f0f9de3654f173477d063ef95bad3539e829bf2ba8e187506f0fa8e3f5cd48524fafc1369e52a5f55f7160af5fcb1ff7c5fd54f09b94be57bbc2954a8e9f278f7ef91e631b5e4f8a82903964d8e23eea74918b20f086dbafaa45bc3f5333e753dc36ed7795d066f452e3df3bf348b4893786735f9c4d63f1fb30b0d52839d5de6f4195cbfb943ac69beb01b9a9b4895e7a6f78bd64f8d55e8f716f17ad3d4ff665fd446efc7c76512fd96ca46637abc7e2ffb5948b9a9f0d6e68e65258a3bbeb4ddd30d829a71ab2bcfe25c9bffff66d6c8ed064706b5deea1fa2a3afdf22b01097331e50631fe59d853bf8994d7eab96182e9137a0d1f7b1f5ef9f77164996d72960baade22a5858515a9ca58d6dd23f63f672facd1fec303e7d46aea9e4d1b3eccc519b87ca29279d92b1aaad7ab8d49ab19244b6980a9de22b45df5ed03e1b3ab2dbcdad909bfb4f77d96916caacebaa23e3))
(br 130
(pk 9 39 0x13d3e09f3e6a52b0a9bbf9d2d4b4255c7108ee76eb8e6becf7488dc3bb29e80a1d466bee7f0aaddff51c66d9269348c6ef789fdd0115e9ff1479ab01c6e0442a4fb489657ea87f3dd9607a788dafb313ef3294d6c38aee944722deb5e2fa6b693eb36c8c4e447a7743a6c477cd444efdd9645a442bdf6189fd5b7288f53e28848f6aea218f834eb5367595f552ccc9d7ac25daf514392744b22d1e02624377a295c9f22d86026a25ec93727c46a32fce6a83a8ed29b27e5ef9df3bcfe6c91cf1116cbde259ad991aeb352ed9a6997bed7a7f14fd8289f06a9364d98f779a68e37452ccffbdd52626d4f85f39e96ebb6689eea4fdba0dbc0ca60fad5f13b552941a6d3e6f03ddaa3a1c7eb747dc8be0abf5073b8fdbacb01351b20a1b19967479476f005d3b32950ed935f3bb4b978be6d913bd66f7b8b7545f8f806e7f553edc9f48f184f14cb06210fd6aa16a62ea21a909f2477570bef5062748b2ac637169d4eeed0167d8571cdc3e6a89f3f404d76aa8e8f95d7cad3a9ddebed22ef88e1a6913c14eeaba7)
(br 97
(br 116
(pk 8 33 0x4feaa67615d2c9fb89671fe237e9442b01d42bbd4dfe2913544f17aeaf8852ef1b8d99bf55a9dfb2913898916fb189e8684cb885cc1bb5c2e10dae26d97c5854ce9e45ac691c3e211ff1f09f85439389e6f07d06a9289de3fd0fd442774395eb8bbcfacf8860c42e2607c4eb1967616dc9f264b8e56e9aba4d4ee554ff1597caae15070feb721e674f47ce260bb01d06f44cf44c2dbacc08fb5aa83378dc9e84cb89cb358c0f88fc627d38236fb9)
(br 117
(pk 7 22 0xf11711b6b9bda5aef164925d948b9b1de440460d855bfd89c28dc8d7b7789bc4e4939fda29396a3fca73ec35d40f8dc5107c6f6b8b7a2e9635c297f833a83687fd8566f962fa4b8b7a32c6b6e0d2493e2934adea4e7f66e9feab0341f20dba4935b902a287afb438da449d0ca9312b8d75b95d4537baf39f6ea373ec144fb200b556ea15bb8d063d2b4f)
(pk 9 29 0x6a478607ef94b3ae5899f4847a2375593ea2fd4f1961bd28b0ec37767a70a359b17dd28df23a44d26e8442238476bb8b55a946639f873f137794bfb539c7716fa7dfcad3a517127b7d8b3dda4efcd8d4dc6fb48b644231ae6e908bc44ba0380e4626ab479af4fb9fea27e72246e5df8323c56916ebeaf135a8347b8b29683a45f51bdffb42d7d46ece4569fa5cacedd6f8a44ddc896d31ba0cbef13bf1e170ddaf3394195b32365c89fa427b4b76fd4ca66dc630286c6ede2e2a5afd063f77dc68f12e44072ce65fedc91fa97d4ed79bdc5bc7ecb91449f716bc1724227bb0a9b3bae413efa13746d4e5c6de7c52c77123c736732460cbe419b997c43684834da78ca5a509cc4306b97e8f965693899a5b2cff2e44f6bd126cb8aadae07cf91fdf1bc9c1b5cc3a9d6e923be830d9076ff607a9c2905c495bb7937f5118ff0d6b40f16afcee83a7f55ecccb9ee1fc4627398607cb22cc9c5a832b5d7f41e974f06af90f2789ea59d2d12fe98df649418efdcf6ef7541b9df429fdba8f2cd635122cb191d2252cf8ad6aa738b0da9fed0c9f37d852953f89c0fa9c51143a9ccbf38ff1b93c47b2a9)))
(br 91
(pk 6 29 0x3dc0a15017c4054387c051b28db9cc7b8f8d4e77e59bea03ea6377a514911bce239f52df0fec936ea57247ec7bdf3bdb459e5b8d06b9)
(br 122
(pk 6 25 0x1ad1c3e62dc5bd0ab0c6a46b924b2c7e430d8ec6fd541a3e2cc6fc36a85572f581ce4ecb716ef927ecdf355b4ef187c9d4e6f48ae7edd45361f371bd5c13a9f18ea47)
(br 110
(pk 8 25 0x2735cb3a8b8c76e2c7fbbcd99f2bb747d4f61feefcfbd77955cb23f8caede61f051baf5e771bbe056fa8501f3c41427ef9ae6f1d6853bfc657556dc03fe71fe7baddb4011aecb3bf556f2e25f78ec9ec47398deae2bc1bea24bbeeaf4db0f2dc0a5c46aa5d7cf787d06733a9b5df2bb8cdcc3eab3fea3a3e056b88e07c92732e30657719b50c07dc59aef1c3e07cf7d9558dcdf2b9a971bf30fd1cf6239cdf510aa14ef9b2de4e696d125d75e3a86e7673769395171623bc53c42c3e77edc9e6ecf96fc7aab1945c6fba7)
(br 82
(pk 8 31 0x6e4f29675618ffbe45aaad68de975f989eea7f03da45637516522cc4c6cee0b84203ebe8713a7d596ee942fdb995df1b1b9d5a828b492d9418f4a2b554297d8d54f351b76831768deeec9240574a02ba87e6e6c97d1eb71ba2cb3418068e1f0ea36ae30ffdb9852ff7b2d26a6cdc4e94e6ab512cc6f52fabd7ee7d91d2230f98b30f8db65f57a6d3a8b44efdd227347daa837188ede3b)
(pk 8 38 0xd8365c597c47e875ce2fd13dcf807fe1fccb8b8f8cda7836d4b3b5e7b9e75124eae74fe6e45933b751f0aa6d6e4fafdf364bbfec30229b1b9dda6ca1552b6e9de7c4315355ba10539823fc5ba1fd7e0ab7350146c8fa214a8eca53f54b749c3e2e29fdf2ae0df51ee4613d6eefa8542a9311ba3e8779d06ea37f195c51c30ca77f1d50fe9b6182bea2d7a62d7887bd0da7d00ede79ea4f74f7ee45b8ce637a4817f0f908ad42a7a6d8645aa4e73383657afd52fdd36459cf2db8c36b414c55237ebc92e31ab7161aab6e2d3ddeb870add5067132b8f7be91fb0caab0537a3e49777c853dfb88d06458ed22731eba9ecaee3389939661f652e8fbf133d9d5555fa789ca5f0f0fa6dff03e59beaf46e7db7814e2609fed24ae2371bbed541886ad47647b6d58d4e6c91c6fb9))))))))
(br 159
(br 136
(pk 0 0 0x0)
(br 130
(pk 9 28 0x412b8f4425e03057ad063737bc401420371a3e59bcef122d15065b6d5baa46d930145ed2f1fb0bc87018fe28ec6f2386d6e7ad26d1b988d2277897eaa0449f03e7d1eb7aa8dc557ec7be28b2dc113ecf5be2e13811f7558d155ef9dafcaa81828057d88efd5b94b02b1777c768d1380d16736bcdab635ff6416f1dadcb657e32660c9f7d9fe0f42afb1f9b6aa3df10fcdc155278b15b83180d06842dfd9e952f1558a8ecfb4227d3db4063c5081109b87ba16fd5ca167a4de3b5f95c6e65f154a4c054580ada4cc55b987fbddf311fc1c01ca57bceb73ac879be3cc4b6c3fff127aa370ecbc7eab884ff3556c7985f32c2a3ee3511faabef355e8154387da97e466978a4573b0f66238bcd29671d908dddf1ef7ae4b9d319899665b0dd719b0dd4b2e628f5bc1492835686dd50d)
(br 100
(pk 9 28 0x1d5040ba0e1fd201c50349f5278a2db91ec3e023fef1d58a6c20afa3d1ad6aff2c01803a5d56be2bd12972c5595f2efc56fd9b3f132e6ca7a46b66d6c77c3e554ee61adc5155cb32fed151e3f35bc5164d91c2fe9279bcbc75c382914de59bc506c36aa3c9b61f78a0c92a937e97b08e60e03df7880dab2628afcef97b2ca6174795afb35bc5aa2fabda9aa4f6188e5b2b8dda57e7b0df9645a7a4073594cefe9a0ebe5995c82d4ee87478fcb6f134bd93e4711eab05d04c67dde59cd66a6f13a34bc15060a9ddde8f248bd6e62bf43e1f1ec574588ea949cd803cb35635261511dd4c32aac3e1fcae5b398fc476aa0cb7753dc9fc0cd7d48a86ccb3c57cebdf30f80bdf6f1ed7f3684c3e61f83805a4d6fd0e938a29b0fa343432c0d07ef909965b43cf8351ad277dbc618ae1f187c350730f2e6cc38a35efc0523fde5)
(pk 8 27 0x1a6d55f11fbe078ff47d3c530b8dae6357bf073be0677c5fe217b2cfc8fc3538d5037e5b9bcead4466a8fd6a80c5ebf4587c27cfbd85e06e7f28fcf75bb0f9d4543528c78fd3d4eb711d0737cd86a999055283e5bbc8352e53527c8e7fc5ede77aa5d45f3cc33237bcbe6f4195e6b27a0ea74178bb8ef877895ea2839ad1637a0d3e654f7fcbe37fcc83d51a9380ca607ec5f8bf29ec1702ea58d7de1b41a7c65c2f4f658d676bf411b6dceabe01a70ecfe2847eccee9e0b9f744fb83994ef7e7529427788ed7e830e3a9ee82bcd7e834511e6c466541dec8206eb))))
(br 104
(br 189
(br 121
(pk 8 22 0xd686b87cbf8a52d15449f865e56659ea7311c671d9af9e7e2c5f6588e499a2f88e7a5724b0fae2d618b27b13cb2b10a8f41618fce6259a8be2b51011f9ade2e2d86688fdf0839753f51ae344554a64d5c65efaae27ab70295c27750bf0fa34547ebc5f52b9f23f294c3359683afc8b698a4fab39a70fd4389b4f776acb4fe4922d1ea75fdc89e7513bc45e2d4da69e8c33e16c1a6a2c379991c7eaf82f1699c55f88b450a8154b1ebbe4ddcfd45f9ea2397caaa68aceb61f7edc4f19923c130280916c73bb445e153bc5322b08f7eee0ef55bf9d4eb19a0b3a6b4c9165f8dca1dc4b6f14b026f8fc2b69afc3617bbc5115df2cff8297e6abd4c337ab935e8ee15a34bec4cc22915de9361e46b7f7c627f5dd)
(pk 8 31 0x1eb782a69cd4e6f051fa3c04ae5ca11988f7179dc6b730ff894524378280b37873e37c059a7313fc443f0fa126a1ef1c2f9b5374cb53cd8d21e8d2e45bf3a22c3e8d9f7fd6e4939b8c4e2a2fcb645a1c92a751279ac0a238b3afd370ee8cc6bf1987dbd6ef1d91dc666ad911dff2370f924bc9b8300af19b7508e65c27ebc4153f5e8bed5ffef8d73790fdf32c15e2a605e4fcd2b828f48e833a8b5a645f894d72cb53996565fd205e6b9be68cdff41b4e1f26db85475ef8686e93e1b655cdc51a2f9a3d469fabf39ecbf77cd8787ddf617fc2a75a9268d97e8bed70823cd6f1eada3506d217f09980af5b4cea9ab18856c5be2e30f7c536dd5269e591a1a2f8a285dd3bf97f5))
(br 174
(pk 7 30 0x16e77e4c5f77d3d451f0bf85eebf055a5ad64b96dff6bcd53c5aa95f9167ba0d37aaf4ea612fcd24e4487a4f0c9bb22e3a70f877c564d24e6056e915b8b296826a1fdda9e43489d5ff3ddaf61829922fe515e1f58c572f6c9a5866987edcc5080a9a47329a59708ac75a7ac63597cbe2875c9b67ea3be56bf691eff52153)
(pk 9 28 0xbe0348b15f522f12932740aa5ddbdf03e1e3d7eff97f2a6507410cb87ea4c4efa99df057184597deb7809cf7be57a9cb2795236e2cbed69be4c0b74dc59c668a9cad6908de665e566a9165f5fcfe769165f148563afb5f531017cda4ea5f0a4de9a9fe28be83afdff03234549686bd483573e9268b6342d3f05a57da1fb4c7e1f26f7c0ac528f3790bf47e62d7effb38b651a0a8a238afbbbecabf9f5314fea2f32c470949786d7eff8523f46c9ee91e27cbd357ebfa7f3663f74eb1fb4d3837dc5aa61f9a09ee9162f1ec571908479315387d267521fdd0708ff519b59047bbaa7695b89bdf26ee9d7aa2f4d866d3844d23f0f7c7a148fba9c7a044b5bbfe5ea37a0896ed50ad47fba6e989fcc7aeb1fad296e6170a18c2de66197ba332ccca75ef93ea65b13dbde90b654f4b84f26ecee9a90be61ae119e52f14b06d3cde532fcbc2fa7d20a1df7ad92d84476687cfb6754ea0a7327d0bfe3abdcd9c844926ca9677eddc62741bea2a2680c05da3efba61a7375aadc14a19b2ea8369016971d5d66cfd45f146afa96f361eeea9854fac53770cea6b748bceb0d569e7096efb75f51fa0e0517eabe6330aa29d65391)))
(br 179
(pk 9 30 0x30e97577c564f185c630de9dd5c47efea657fd9a0ae74fe148f71fc8a3c4b2fc3d7093d1fba59c3dc1e5ea732fb75853ba3ccb9714fef8cb3d9dfb95fa7fd29b2af74d3222593187ee73e1dc7df66ed124f51b14b0a5e9e34f89eee3ffa89b297a584365eadefecd0ef05d7aa4d32a79bbaa5e15999b282f420ebfd24f3be4f6a77d670d85201edd537bfaf9bfed9199aaf45e433ac2a6e6eb11badeffb8b4186c6e3fcc4a5ae2d95306bcd87f2f317cc2bfa85493de7794e28de9aefdb9854f97cf737c4b135dc259d80cde8f76a897f08fb934f737cf55b87ecb52dfd2e26fb67e637d55ff8bf47a6cb6755bf79ab4df30197c6ef4ca435ce45e3c065f5bbacef8551eb721b4a77cefae737979982a6f7f53504467a77d31ea9367a0090f4f7f455711557bdf5c80cde3d88eb9179be6cf9354b3a8bf7a695e23b2e596c3b8bfa6e1fc88154da96f7d26c8d33e6a22ea5bbfb23bb78de4e53a7e9b9ac334b64bc2f15309f7367fe32d3cd2de5b353ddeadf74cb7f628df5305)
(pk 9 33 0x329d4be5b4189277cf332dfc6bad3a97db334751adfc6cbf1d9b8bf046b7ac31abaaefbea3d59ce53ddfd47c462b12b25061dafa38cd1ee08ccf5b29e2ce2a697590d144dd2410e36a1bd5bf9bcaed9354dcbe698a699ac97ba388f4f3c3e1ea2e1f624d039ef0f64f2486dc6efcd3d7f5fbbfed97d4eac32f9bc667585515aa5e6a97f169adad178bfe52f85ebd4170225879bb5a947bcbfb2bbe2b779f96d1f3ddfd13d95da0bafcf77311ceace4effacd13d0c83623364b682b9aa2778be251bc5615af2b88e2b2dbeaf5ff32baa65dfb7171a757e259aef69ec2a0e36c3caed79ee9111ccba8a3e351fcb382e61cb2b796c01a7f7cefaf9364fd9135aa776491a09bdb20a94b94b63dfbe18bca6a6b47bbcbc7e517ee4b0ef5a11e631ab957cd3220ff863abbe3f845f4db55442a435b9d5d62f8edb29b37cacef8afe987c61aa93d322bd2d688e232b93faa2f5bbbe21af89e77eabff1bcbe25a098bb51ed46bae22b61bfa23cd8d5937e32e1f031552f9ac4a8e33e37c0d6e3f7fddf5f9ac50bd6de829df06a0b87ddf5fb656e037a1eede2b57dd1c479b693d6353))))))))
(br 161
(br 117
(br 130
(br 122
(pk 7 28 0xa28f9a8a777a3d01e47cbb65ff36aec19ca4d875c96349397cb2ddac35e6adb8c6b3f1cbcd5905f3e4343b8c7effa78240c8d1b4bc084fd26b4d88d966fd52dd345f2f2723499d25d93a7e8e24ea8a8ed4694d7335c5a9b65b4d0ed52c8fc270272e12d572911db8c9255)
(pk 9 28 0x9d2552cb5404d682f59474dde76848c9a77e09759a595a6232db55df1e2f8a4b7c9009f9abb232d485406826b26e91fb557ed426f281a39db1a6a96c4636e196c56193f76d92490388d6e528958547c6ccaa2da2d33970288f2c776b6fcd51189359cbad934bfc3134b6a31e930e2f9a4aa8f169530e6b5f96d3c6c88f97515fa3436d427c543c8f3f5f8bf1a5b32e99acbf12846a93a3885768d658aa122d02f439a070d852bfb650e8aef2d89f3e2dac80cae2dcd06f8c7a9ba66adb9ac9c8d10ebfdfa3e09bbceb35a651a624ce98051a3347478fc274690f9f1f84aa7493e872ec49676580ac6274df692657029a50fd2d0f9a479a44bb9a44fed1951b470a1f6b11b2caeed0277778491b35a6d6a124d0ebb603b1cb4f58250b53bdda1df4f48f32ff254734d38cba71e69968899e8ec5a320d733a65b55487ad34c2d19872682ff4b64a6e6bb5862d099945422ef0e3e4d16b538cff972f109cc76b965b653ef589daa233ad058ebf05fcb969acb6870be8e0391))
(br 121
(pk 9 30 0x18551d04df672433511bfe27c311af4d61227a336b01cb34d4fa29eca3a7caeff955fb096f0197a9e23ff7342712ab0a95c468a7b1b28e5986f54a3c898609f0d3e9bc6278d9cc1b91513c4cde6b28ef4da7b11a2cd93eef2baedaa65d1cda8a7b1eeac24469251cda577dac8c72d2f807e9a1cefcb1a91367560b67e9c2b6b23e768c8905b1a2a2fbb9a7923590e250d1caf91609afef5be67cb3a7599761a88b5924305c0f43a9e2e35a64fcfb14b1b2a06c4b06cf54dbe7f6252593bb251506fc8b865de2703c9ab3849b4ee631e01393e1c64244a99653597df6a721bf5af4d9257e774acf813ed35463b3d453d8de46d4a319665a7ccee303f766527254d7e4cd87b834e27b7ce3ab2ce615b49b37e289e11d1b5136874aafd7fbb3547af3d50062ac84fc9779a88dbe8e5e354369fb2219eb21caad46bfb6cda61904952c362765bbcdafd022c96722ab78b2288ef3e272f166acabd69d6cebe613d658966918afb20bfef9b3abf89df617e4bbdbe8e3ac6a24b24a47c2f37893539c684fa3ea9473bc48aa8af4491ad1d953)
(br 109
(br 110
(pk 8 22 0x1657e3588cbc7f996d70a37f460f903adc58e2b5eceadc929f7ad0f7cc6b9af4b782f47da629b5e74faa5a6b70dc685ff622b7dcebf2569dda2195afe7d95ce3ffa0728ed5965e2a837a614aa3b2c325e6f07cbe3fc6fb748938ff88dbc322aadc1b6f9aed37a3151986047eb76910a87bb51ad57d87f939eb98d46b1a350fedf0c6b63697164ca94d5ab2f3a926447224694b0f2dd1beb34e6723ea22315b2a673b2449c8dce26b42108115bce1b7ad52bf9d6ed03d95a457d347be63f4692832318703)
(br 122
(pk 8 29 0x119346bb9a1ca59a5b0c0fad9be17f686c734d7acd64e7addc11c7c49179ac9c1e0bc373464272d9a8116d761fe76b21bc9c0cd2551577a9747dc5bfe77c6a457274a6b93ef389c06edaf398ded50f27f0a69b591b6e0672a3cd40c734ff2e0db7c0ba186b4906edd22739a79d2a6f6972e915bfb1765d97f9cdad551a45566f03e99012c96ed46beba382072fef69a7cb6d2e5c8da39cbd54596b80c558a01e888fd0f39f9cda4934b4d1247f9b40e72a9ae3607d72ab456aa8c9b226f72f964682aa888e6bfe364fe1a3cb787836717f64e5d812dcb6b2a33396196d9673009189dbc6a87031ae07c2583c86a276afea97fd0e7701ab191aa697bd)
(br 102
(pk 8 27 0x7c8ddfae71f97e34dfef23405e77ea09893f1e0de90ebbb3793333d1cc37fe8cd35db684e61ad976d2a3fd8470f38c091a85dc32a1fd80a0b4d1747b48efb409c8f8ce35b07cfb76b3a694326734ff72317ffe8f3cec4d2366d5708c04eff3a09864e3f695fb53f72ba1e2bf9c4e2b8d985e31ae84645746afc8fa10b94237962315cedaf7fd3e11dd96dc7cb9c7145fc429d8bf5ba38aeb93f76d11b0c9c430f16f9715c64273f0ae4ff6639f2877797398e04db47bb5934a34576f8ec62d28d3974365a5402330f48856255f519aa7d16698ed7a89243613b7d3e46be59651cd69bd)
(pk 9 29 0x5bb98099734c0cb79aa24906d9654e9478080c6d703b495ca58096daad4d335918e623696311ab971185d951edf15da4468297dcc40414b534c7b56fc0baa44dd32ef0f9701ac956cb8e4c8ae23e5cc315dd8d72c2369646e39a72b55bc51b9912fc5b8aa330c9cdad5468d723378d757266468e20b485c23514dbf01478d76b6380c59ca2dc6cac1b51b5406f4a3c891b5286846b92b5635d6406325d96e72f854cb0c05a4a26a6d4d295aa8795daeb896e4e84aa7fc554d69a8c3934c0eb746afe07bbdcb85542a220c636270d3c0e7898d996ecae275c592e7306e3e0da96e3425b1955558df25b1589c33a88a15d8dd4b25c7b3e555854fd0a5db7ae1bfe3986d1f69ac9851ae15b5a948f1658cae5b51c59f2da58b7c37fd3e7898b28d3596d477fd3ed7a2036d7789b79861b4d87042d7bdeb7fc32a3a1c4e034fa48ae71692735caaa5b51ce07b715b7fec7ff8e9c275cadd4772effa89f776259b4aea72e78c9a92256a8fbc35b5599737f9c1b16f0c1f))))
(br 97
(br 154
(pk 8 28 0x5d884145a575148b8d6e39f1631037c7a4ed69b92f32d01ca19c7cb98548db8be36a764ba8726fa3eb1a67b8a45e7029ce7c9b12e89c6b739817645142b7e2cd2b75db65557a1dac5a58e8545bce33d03f6510d814845ab771ae522573fc4e32e89cc866a022d4502add22b97195c1f0e94cbe5d18ed5bb27977794be913a7cf9a15dac679e9c9b02a221575181f55a48e5c2d91b713a8d9496602f3a2aacae7ab20e63bcba64e4df0a4862ec6e8b29379ab8d4e5951a786a3f37b290153b4a7a6cae0ba441b693bac6f989db26f80b24ae91055c964b37b)
(br 156
(pk 4 7 0x10ec72fa20d035162b45)
(br 119
(pk 8 23 0xa20f88c326fa3e8d6bd94b8c02b7e58fd76571cc46ca54546cbd91676e02a132ee43f0c90a48d72cd642331d0a8aece2f4eff97a4a2f489a0bb5de3d2b3574a3d8e474b231d997355116aee3e4f9c6d2df10885a2b1932c42195fe3979e98fdef34e494f04d40f8b5db46519bebb2ba726bd3ed282e2c5a7e2cc43bd492b9a581f71ae596198a15da6fd455d939237a5b2499d219215f3b592a32fb4ca978ded3029656c10f1f230fe6a2532e37d5c7e8a952fe6cbfc07651580f4203d1f0c90dd8a3d3c6515f2f7b)
(pk 9 25 0x46842ad0d1015465581509185e3f8c832f43d0bded0fa3f383da7ae464d77308da49c2f197a305d56b93989c2f42860de9e6b88c4f462adc4ce32ae21c5e3239c6b8c0faddde23139ae1a08cbd941a052b89c6c7ab674b3a586d3f97d4657118ff13ef40fa7f51ae594a789ee632a202a109f3f710be2dd85c6ec8990c058d11a783764e9611a14a89ce6b8adc9ed92ba48f47a7f8377277bb51ed2b74906cd753ae4b3b88a30dc390922f0d21a520d8bcaedf364a73d8d0b47a9fafd4b98f0e0e7ef35b4b4d0ea75fb0a575b8d7b23fc17f798b51f164b1322f43a9d7e36ca8f52935dfc1b09cbdbe2fc56bed75ccce10a88be5e36b761c8b4f5715ccf80fd82f0d05cd62b1691afd234fd79a9c0505a95242b94ce4fa49662f9b38c1902ed508d4349e43672ab2ae8d64e32d972159b35c57e34046b8bf4fda885e76733ef6417fdb480a3c4e2d37aacaed9398349e7b0f06edc2f8968703ce62b1f8da1899fb4202ebe82a71680b513fd2d1735c84e3d3765ccd8362b419545cb))))
(br 151
(pk 8 30 0x30dc322b57dbce155ff2e5b27c14436e65c7f89cc2adf2daa76ec956a900fb5f6aadd8aadfa55cb97f1536d33ed52ab5de59afbc7da135b2e881a0f873637f034cbd316f97453793e85f335d18efe5d2477fda98a90db4b121a38be67dbbe1e6a045af4daad153ca2cb3793df32076bd8ed50daecefaa978c3fb0255979b994d9492651ee2af3779538517eed3c5dafed35744edb73b79735bf606bedf239ca9ad03cacca5f030ac1aa95ba1ea32ccde5a322cce655a7b5e09f3f3397881c9e52ce6ef518a4cfd8dfb714bbb1ae59aee9492ade619de2218bbf2f47)
(pk 9 27 0x1fe730ed15696c8b41a215176d544652da605e739e198752b70088c631b8c602fba12494d5565b7869fde5658146c016f53aa934d590f1b21b653c0146d3c6ba4a8ea35b966d9d534b9702ebf639af28b391cfda61ec90d0e0634933e398a1e88bcf471f31e01ed00e74872d7e9596318c4ce074cd3ef0656772e5e4a815593963aa532ce9defcbe4a93b29274eb16bb443138067d36878ed5f7eb1ca37e35593b53cbf1b2a82d5ff582d0128f0573d5592eca2503977bb41a4583c0259d3eb9d9d2caed46ef7aceb768b5521b6b2aae5d3e5142c75d8bcac1be8f04bed93addbf32fddba672e07818ca2b3a527806886cbed3086e6c67c030f0d7aa97cb2f5d1cca5f030b6dc5fe5c646f39bb415bb1279743c4ebf3b5a8078c8189fc3a30083e014ca9755e99769b2f27cd69b249ae1b51d3f4c531c148c9a6d92a5adde6c9ad0c2b1506e57ec7eb99b2064f96743f488a47ece192580e5901a8f2e65ab22e1af5652df68babef3e6b367bc0915ded4019f32fecb61596797355b92566348131d3c4a6b2db2d36272f3f))))))
(br 122
(br 109
(br 104
(br 92
(pk 6 19 0x3eaa3a6abcad37a92432f0c5eafc2fdd2a8f9cd3e2de6b0d1f4fa5492cb6b96ef41245fad39b52715b22b930d2206358d)
(pk 9 29 0xdd49ebbeed6e50a81ca59a5a894c92e30c99f789bfe02e36f7e47b1a3dcb7d41b34b2993840e4ed797877c9df54894b61b74f8bc921b430cb1b77c4ec28fa0b422431f80ccb5f142a89c99d2ca028f610528f878f50c33f32ddaf6109cf47b3ed281c32fab7c37bbeb7703b2dc6af4fa2bf2ed77a344fe734a550e1547809ac7fb2c4ed3032b434b283c0634b987a8806be2b5be9fcd25551c031f573579ee45822bdbd4fa90a02de1536f32870a5f9615e70bd40fef2dcaa172b4038f17805bdf52715aef905bc270abbeef87a348ffc96e6f6b80de9df77ac785a8736f5d855f97d47a060acf9ae24dba34fca18ff6587b6e5b86c9cdfdf1c5b1eed7148bf734b06dbe67718367aa580976fa90d717fcd5f934b35cf4e6cb4fe137f542be1e34ddb2a9c8669ef9f9f5825f7de9efaf3bffa53bd03b0a0070e1ca63fdcc627b6e4517a9c046f57b526415bb49591ee5f1ef4596456bda97f8d652c28458d2b57da46c47b5caa77dbe9f236ed4e1ef84617f2df38c2ed79872c6a363bf973f6e30aaaaf9eb78d7912ec9fefb98c7ef8ff48b0b3385f37fbe5e32d7ce71f3bcb7ef93971659bc4e6b5ba4cd))
(br 110
(pk 8 32 0x7d56e6a4e1785ed50f7cd3fa9ca59256e35598a6f519f5438fcc4fbe148957f6503c1745d52ab5e623bea911be550db0c79c9d9505634c9785e7ed4e63be9abc6527a396eef6588e732077fd473589cdec46f9cf49f551d46d5379be7eb498a8cf9df6986befc381f37a99728f2cd38f8de4a38cd7df6b587146a35ef27718c71b2965af61a7cbd4638c8d3e07dbd9623fd4efb98123c475b82f878aad596d7155271bffed53eb46250e6873e39db8ded7036e6477a0cbbd4efa94b5bb4c7335297147a6a471cdbf1a3d4547a548624e58d7876535ae63e70fa62703)
(br 102
(pk 8 25 0x1319ea9cde1929621bffde47a29bdf903efabe62308f5e6be7c81c43f3a8c7eb6811e9bbdb4ad77d2a19270d3232fb9737958652bda064ae344a939ac6f8c8fa1e8f6503df208c0bfeed0abd6d379cdf0dbbfaa698fc46e2d92f1e87a44061d322b4a89cc7d2ab468ef6d4330abe3d139d288e8c47daf14878f7a59286d23b8c492337892e96b2a312a2d3946233699703e2769b4b5cd04b1dc7cbe28e28cb80e47063ef51eb784623f7deb2d91f37a2bd6ef8b1dfd6d35f9413be8f8c6211d56068e60391f28fe7e34d77c36c293b5)
(br 100
(pk 8 31 0xde77cb2028f27211b7b4b577b4daa6be7d765b54bf2caaaa3cb3b5e04489bce8b946fd5da9c7bea2e2d80e5192b6ff974b35edf10f481eaab57dbaf31f809fa82d2f3b9777a55a9df37e1e35d4b07fe15463ddbe5bfe4a3af1aeb6b2614a36a6baaa519f2db5ee96de2dcdf2cb4d12df2947ce1548d3e8fba5aec6e683611d6f34fff7cfcdcecb26ad9ff6f7306b5555b2bced357bb4e643e8c87fadc5bfebb32e7caa4b78631c4b1ad486d5a47beae5dbc6f1915abe52e6bca30e1f4c0c5550c555bc6fdbb51accb5403ca1b3be6f519a4e2e335df1f8072a2ff782aff96c06e64fe5677da806efa6f2e51bbc08e6d3478d)
(pk 9 29 0x77d2a496fb2ce5f0ae976ea337957af06d59436548b2cff34f29056aca657c462b4fc2b66c793654a7011da551eeffcf18d33979acac2d755a44df61bd63b24ae5cc11e683e38c0d1ce077d4c3d26b1fa3cb76f914df696188ec2aecde363796ddf69730a8de0273ff8068eb9270c2736bada8c239adf76acf9f51bc0c3c5f0c80b0df569bbe5b8d38cde77e69350388786a39a6d2a7778a3e58f26b59ded2862be1c46f79f8fcf7caad9375473d7f9cc235d478c4e155977a8c42bd69939822fd28ada15713bf964d07c12d5e0207ddad2df55471b09bd6e108b81d7110aa155a696ed3103fff6fbbe62cd1c5503c1de45f93b45315381e2a8ac046fb8b0c07dcc25cb30c8e2de92325457f7bb4431e6556bdf535c59cc41e7789d054b9bed7be695157be4aac8b27e7d74b97f3835bbfce79f0c7eaf0ab81df5698784e2337e346116f7168f88c6c731181f2b5f90d9be0237e6eab5186489a947f273139228718fe63e3507c1d9ddafac432e4bed58e95c35b03c237e4d703d6f9611a3dd2c056edebb6aab43635e99a794435bb0a40e871903)))))
(br 105
(pk 8 26 0xc8ad6f145af78068d7605e7f0fe5ce5c86063780fe42d2ed94c526fbd6301e11f62abd652e5f5e779f903c63b1feefb0bdffbe5ce5f5ed50d984e794a2855e35b9a4056c34f2ee30dfd87f6a9de04462aab437f2e321ef7b2e652efa3e3f0cb8c05562345490aa4732912797a30f3d18061ef4c436e5c920cb7b8f3905c5abf2d5ef81249aeb721fcb8fd1edf1f93574f7d4e994f08bc5a3e1ee37e2652d4e456f17c6c9e231be472f9a00977a456bd00ca90feb51c510ae36aac74706ade03347bb970d9cba6486a72786e698bd21eb97d2ad5b8078cd22a157fe3edcbcdef21f7677cd2d576b72d94b316a855ff51d8746af13c5eda0e7cb96a8ca32bfbc2f096ded48ac59767e0650c087eb300ebc71f2f34a36d1768f5ba8deae4da7cb8cabf5)
(br 159
(pk 3 6 0x8af59cc9ef45e9b)
(br 89
(pk 6 18 0x1adc66d2b4550ca7c05f73456ea9c6302d9659e8aade889aa066a9eb8b54bcefb40e37b68fdc0ee3faa346b8a21e657eb2976a7f7e50542b2e698b65321bef)
(br 81
(pk 6 21 0xed77aac86d97e504b59207c362327cd11cb6a33d14cef39757897f6b914f2db22389c9e62dabf51afc6257977d634536d)
(pk 9 36 0x8a61a8db30d80d1ea702d8af9989af974d9f2c3845d2caf23ea47f9a4adb91af38984767ed924f8558a04bfebc7ae66392c9251918fb9f2f28f2c471ead89daa4f1be88df3e825ad995ec2b5e16bdc0fa3c4659ba5afe2a9be9fc23a31bee20845226b58c554fea33a52fb09975c5247a7fb54f3a7c4ac2a3e07c46d943dcc3622fde586b37cf72486f2cd0f44f4a253a535cf76bd1f7a47cdf2311cea36321ecb94e337cb9cca3cb397519ccf4ac97249a5bce1fd6332ec28f81f37c477105bcb8ec56b1316e0703e8d1fa7d461b67265d1f37c46d33fc55ef8f409462abbe4e1eb4a6585af11c3c8e2b436a94f0ff5b9a1ad1e23248d33f539795ab8cd17e288e07931831b0d3f9de556c864046f4f23f462729f187361d5155b4e9623de8d48c35caaa628d362fd2ef6c89c473994e558a51a794585cb4d1cc232f2582d732cec2b5ed9279df446415e0f45f38654ea36cdde4f6bd360853d33e7d93f5457e4b78af62cd50bf97e308f1a3f1aa045bcfd21bf257b393abf98b77b0a8f8a7f69b02fbb25c66f81046a6303a3e40e197da7ca38a7311cb6a7171b8b0a933a790db2b931688b55ee17b2d92273166f95eb911cb6dbf5))))))
(br 162
(br 124
(br 102
(br 109
(pk 8 24 0x86a35fc575fc5759fdd0ed698ff33ef54fdf5e6d2e6694ced1b6984f7e2180b396bcda9aa207c422011168e1c9ab7625b0997793a5294c9a0f9e4e9398ffbf1613b096d0ebf4daaa1bf28d690a5eb687dda56aedaad7a8cef9ad688621c6b4a96fa899275b14b6bd37ce0e728f0b2a268a5270a436f5b5e2cc50739063585697cdad3e655a8a3810b8f924caea50ebbf1f2ae458afed8e2bdc8b957c391240ff18cc756d695ad304e2d37728a4839cef5b930fdad9e724cf9f65736b0af3e591f79e8c35d4b7634b2731d0e528b3872bf35698b6bb43809bef4a22c1f2e4945665a9f93a03e2b9aa944e8f9affb15b1cd6aac56c73681f7898c2b6ed03cdeae2cd7d8c9c8fb88551e1cb27453265560143a89f286aebb6bcbf21fd8d7c39591e2b770b80f96c4eb9d872c355c3)
(pk 9 34 0x39779c4f8a5a9c563a38bf774b7fd85618a681c40f844529e987881d346c2981045bc8af3b7c9baf26dd854b643c5b1a9a8e7779d7f27ae45ac37b28fd97f65c7b2522c7cd6c2947d7a397fc8a362bf2e5b5dac829d167586ffb5ee3694368d3169f012db0ace3579dcbafe8e4c5a8c4293cee0ba6aefea4c8c38a59c0535856f2796c53490afcc79cb3355e7fc8a357e6686d47675f37b3589e6fc2987f52d89f7614b02b27a5468b5b49f9b1bc9cc74f95c2a8a214ee52cdf0d81f27a8a8dff36936e576277de593ecbd509c3bd1c4b6bdad4f8861900d1cd5fb89d4de77d6293f0f14b24a54b2c712d856d28bce9f6151e4f7d668f4a74afdd0f4da8a3dadcb00d1997aa7e44afdc6beb76511fb3e1b36905da81d1a7ffe64574afddf50da51597686c8b8a7dcf89d4c47e6c368fc2807fd92c4fcb1b6691fbb6f0bfbbe89974fa7a1e2ca7d1aed6f20a7c81d0f3b9654c5102ca771eb63103c7df3228d8364ad51afd48be751b0a27dd93f8635497b93))
(pk 9 30 0x28c87498a3c72cbb9969a4280b4b8d4524fdd8ded71bee651f5e49a293240e8adfa486165a5fc946290164ce37b8ee5a9f38f5ebb9a7e4b71a2c9ef86b734b5decbb1b4f72e0b94624bbd5061890296c6cb8eb445b1c552b4d5944ba5ce972c5a65812ccb26ffb1e76189c4a8aecda13ea8b5468a07c04f6695911b970ca54d692fa80220d18979f2cae7b9039ad6e8d35c2559a645a9313859d5c9c89c9e7b4aa9d23e4f13a4cf74ff1b79867327afea740a43d7bea2784fa76289da4779f1bff20b9be55d54ae61e598b30c484a86731bedc6fd51a89feada118d571cb7167b22d2ab702b489cdf2baaa731b1c612459cc9ea3145a024951fd84e36bdc46b72b546118909feafb4559530e62b4f4ab54fdd16facd98efc964bf2eff20114896599ada5da62bedcfceaa7d1a2cfd4d2d62d5b0149cc32d8d97f2603726d52d84fdadcb8f2e65c467d939a6b207c92fa9f965e3cd03786cb71b542d89731181e6b4d1381f64b8ff7ee9b6f26a4d869e34acb6e1))
(br 116
(pk 9 34 0x1be99caf2ccd018d45f3e5cd91926812bcbc9ae637a78e6efa34a9e756966c226f80cd08e46593975c44a5a51ec95c02b60c7142db76a963056bc9a4e0de9e279af70b405711676f2bd0f08c14b32db54f75b89e7c2fc30d9c6a67ce646930a07c9fa572edd9bf2deef13ef33f30e51965bece2138a44aacacc02cb9f9d95b8eff5009be3e7d4b77d68cb40b5bf4bebcb80ad79a534f82e1b619542f0e6053de71685eaf38e2966990d89d865937dd8045a2b2c81912d7ff92a9f9a5c4f992bc17559f56f0d85a6a9551aa6279397e2b1695e9587c99f33557657a7f296068e146479a1f52a9ee1548c8ed96a9f5275d9aa9e8d6f2682926b34f8e61751ca31f93b93cab35af00d1ca2f75dac82acd1b3eb8651eacb60c8cba4b9f2bf2bc7a896b03a8c3fa54bdb44f8149)
(br 110
(pk 9 31 0x3786515aa6f88e27398de557d8444868dc311c1e2a97ff969805c37e49238e8e2b689cfcb0d64045045224cc98e71b255aed7947aa6583ec335a1c9cadd3e8b04322aa407403a9d445637fcc38f96e471fe65a48b3ab9aa8f9a86aee87fd48cb2de699472b5f57ee52cbffca3c8b69e338c3180fd115c6423b0cae74a6b8b3b7d1ad30aa891847c58de27aa813c7cade34695e548d2cb5e11dbc6f87a2b4ac627656a5e52e4aa88ee4705c8d52c28f1a5fe75a6d31442e197a671fe2ca48d7f265d54a389c81caeb1a7dbc6f45d7addf539fd8932c5eaa969aa9e1bf2c6a6d8a87a34fb9f16865f501300c1655fc21b1303dde8e9915947d3229681457f6947168ca3c23c68837e8e55607bb5ad37b511b1f0c89da6da619be23b5e0119fa9788ad31391c921fd1efa8b43213b69eeb213b9847573bccb2f09e8ea2495c4da734f288e69faa379b5f92076abea559332c2ad8df66b12add4673d9)
(br 102
(br 109
(br 210
(pk 6 18 0x17ecb3f213809a927532f5dfca865ad6915896cad3c209aacd32b13a1d551296d2a25afcc365c2b69afc46259f2df75563ed6a69ea69b0b5a777d96d344b74a46aad2a8b)
(br 166
(pk 7 17 0x3bdf96a358fae4a2ae28febef56b4a3dad237c4e04a39a4f8365b8d52c2714b6f2cab4da352b4ee6b95f0c9900b58a50b2a53bb59f263e18ebf58d6ad14bad3cf726bc7c03e4e847c3935b97f622fd95cd5da9f5da696f97)
(br 224
(pk 8 19 0xb3e1f195d5e048e01bb4393e7abd784ce2571b19c423eb418ddfce49715f8b1b446f78f52b48cdf349a2361a3e02497b19de4d56bd657a1d1ca8e09692eed19458495fd26d7a8f1b8b06308eda575dac8592967ff8e3e44daf65a8e47e8d2647d1a23779270c8f9b436d7b2c1ce0c6574524ac7fb947d64976a11c9fd370397edabb24a89c6d44669c6916b651c2148e6b72c9b766f50dae971fb03839c6f5c3698649c1244eb29324e292ca1cdf8d2dae870d642b8cf943a4c136524ba2c9a57aff086b595b1af9619667495a6a09b5a775f93e5b24916cb497c3fb)
(pk 8 22 0x3b5cba8e15c686d8623e8faf22b5fa407bf76be33d7552b8460f839c771b08c645fbbbd6296c372f1f11f9a22c65557ad448de2626c7f2c6b00e92b56c23a2887a261cb4b7fd86b29f79d1ad535e36cbfb64e9fb8470247df734cb8bf77b1846ae9361a8c0235fdb5aa3789b2cbf35d59441f2141b066c6308ec3cb03e3ec8ea3619b40f214c30cac63fdccb9f7064030e8f492340536ec4e69359ebab4ca3935e0f1578519778ad8726865dc63d103d1f6937dfeefc1925996c720e92b5aa6fbfee274dd31870e432789bb5271fdea34b4d472390cc2bf079b4e95fb88b5fbbbea47259698101f13b0986e464d38f947ee0f143e5b2484ff6b1b2a344b24ea6859025fd1c36ed0ffacbbc09f22b496cb579174a3492d791cef0a57f6bcb656a6a8fcb887c3f5b5))))
(pk 9 34 0x1de03ddf85be9b7fc360c6957cdb2bb3795a37e191332e8c8dce9375fcb86fd2af0c934093ffb854cb616d0f4a997eea35cebb87968cb9a77fa9f5d52ec4dc6fd854477ee4e0095b97471f571f2ea389d7602b213b0c860551c9e12d47bb350a92b3ed96a9be51df97fd843643e6a8947d53537b672ccb51c8e51ccbd5fdc02da36fd44913a6ac9e76ad1c9895519be4ab511d9c966f98b286a2d7a3c329f6cc99dff52b5a41be4763f793da42589d64ad15a1b03ef981ed3138653e4f65847236f4d95e2358e270da7d7988fdfc58b20668d4a2b2f5afd1a996951d1cdb1f033f937b3937c59cfb65cba8ceb035cd8b7edc5a23ded50f4696cae02dedf39aa09c5cd936f3c9f7b4cef021b27836b216408c9f64f3487fd48f92b3749dea337c36bb3bab40d871dffd91cdece536bb03ed30cc9843933eea37ad3e87a651ad34736c5))
(br 66
(pk 7 31 0x5bbce277e5cb839dded996715f53503daf128f43caf6147f96d4e2599ee577d56fc67e55a6fa6c5a03963ce937d53e9b0158ce6d27bc57ad845ab73c4d4511b91ad8a9e35a302ec249692b5e72cc3776096bdbdb25ca4d1436a35b84911d9378291bc58244e0524ac62d59)
(pk 9 29 0xb99369173552c892b5463ea474d86b14e5f0aa326d5ce5e3e49c6937af397fa96e687f4f89caa93f26e6bb09ee2de4d26ff2271fe6b2e452faa8f2a11d2a2c98fcb9be652c29b933082a8d3f35557d45ce135f5f445127ee26f96e68142e047fcc9b4814af5184e592ac70aa694a9cd1a8fcd1fe2711cd6244d6b6fc56b935b08664d1124d64736f5d96c052c9bf971b0b50f5da54e6272bd1afa9bfb217397356e7e6ed46d90093987ea3a539a5449556fd506fdc972236e58e15667f203844f3423fd5b3c58592bc3256b4a949cd3e8d0a4174dcd13807548fb2c4b6524874aa344b2ba1eb9f292b88558d268794b4691a86ffbea244e5cdd937972696b5e5cea931a42249d184f6e11b066ecc2fe292449c6b4a7e6e5aaad511d76d7a22e5cb6360b9c070d8916b66d7a6ff2d5592cdb24d61555ff097cb9cbfd5af456cb55bfce24f5424c6f8c0423f5d56f0aae38eef11cb2d94f))))))
(br 167
(br 154
(br 107
(pk 8 28 0x14e85ff495bb32fe042935a5b351e0a70a8ea3147a4d236596cbd9a47ecb3db1300b162b7b4291696493aca48990e69b4c58df463f1bfbe626b9d1ea3b8d5eb705207262c5ab9ddab751cf769993ec5299a8414c3b39f5533befa8b3f96ca8e4c026bff24f79dda57b656e1b77de8c29c63fdaeefa8cdefaa106edde76ce0aadd46875332e3df9498c4d6e57bea9afb3f2e492ca876ce7ab77d7089)
(br 63
(pk 7 24 0x146055fddaf995afabce1b5489da4b9348d8905739b5ea146d46ef897a87947b300a8df543fbc8afa9f9b42ce36b924836aee308db4f743c9ed99ea8df5423f70fe1ef38ed55399be2393d5f6e718ff97017645a59)
(br 97
(pk 9 33 0xa2b7edc2abd948bedf1be3625f71bafbbf28a7e9dba4c22de5bb0b2937b5a1b39f18909ffb5c624c429548a5fe5368799397d9887120452edc49136716b4df027daab0a5525be15b211b780b669bb182f897e68bb5b2028bde14a4de24ad37c3d121752eaf7e5b31e610154b49bdad0d8c0e95b9014fc91cd202ef72e579250e468b4611fce478c2cb3bb187614b330f1947491f79973b33b4afb75182fd1072ed7e56fde76cd824dea30528d7207ec02fcbec0720a7eb4a9704be67f9f8d2bcc0b853910388e42efa1db324a6df6b92732d0e5a3293bfde6ffb26cf522af123c6fcf9db22336c9926ed169b4462769fa8420f9b1fddc9396bc48478fa1e025cb68847f34b7e94e2e4c03993ef9448c97ddf9e308f4b9e823bd16f4509dc97dcad95245cd165c4991e6ca24e301d09feb21eab5def9bced7b656eca585719b5f54f0de1b55abdb351b498ac0e07c3f82708b404daefbea9301cac88c0a274aece2137adca584712d7f46097273b61d72694f08e6fa5c1597cb3603cce77ca8960ba44e26776559056bbe8ac89123a3301ff22cbf4e5d474b84bed08e4f6317ea34d88ed79bed94f7a2970a5f96bd72e34f1b7b)
(pk 8 28 0x8f7d5def51147dc66d4530b462bcec5ad9d364f58c7a0152d368fb5e2d7d5a47f93cd693c53a339ece9fdbca251fd7644fb9610b18943ddf30b72d9cb5193cf45afa9edb313a6d08c22dee0724beab1a2a1db34d8b584a5a8c7ed9dc67be5c06d0f29bce7ac3249536377c4e5825eed98b5365cf2ef9b8b1393c93faa8cdff6115af6f5328bd367ec87a328db3b693c9c8297e3f11bce9b32c9cf4df2b9bcb36bc9c95a7a9fc89af303932f5ebfa3d4757b666f7e5738afed37fe609e5c4aa139a1ed7bbe2772e07cdf4d88caf72096d27a8c65b18afa8b4f76e59))))
(br 159
(br 107
(pk 6 19 0x937ade086c84520262c8995a3dd0c1304f3c5d36b72dde9172b4beb71b24cded9bfeb70dde620d4e151abd739646d4f)
(pk 9 30 0x14cb642a757e4f05c15c6f3b97179656e7b17c5942d9ca69112bd66b53a8e45b1448e14b4396a303e5c91df9b451e5ece4901ca9d8c65b177bf28e44a172f32ac172fe58a93913fc1294bf961495afca8cdf03e53bf53a6d4ca444a4935b2fcc6b30c5459167cba2b9368114c8a76d9e97209acdf2b4368afc971ca7e5df03846d0b2d62565454c9dd040b2cde37e8c7efe4a36241a92898f789262072f9c79785922b0cbe8af30abf4a0b839d6e2bf2cf4a2da9617a132ccbbf35a985941519097a721ad4c1f02e27358cb637e362bdb6544801f1a5bcf2cd6fcaad96fc0407c5eae2b801c575b518908e2f6f8b7cb7db97703ebc5bc22bc130f312cd649e17bd8bfa202ef43cd72fdbec2b9cb24f054dbd35aa320b793c5fcb03bf46bfc826cb05cbe4197de89dcc5e75ce62c83de2702e620e46b3788d967b5fc1731219453fe677c78141245e337d197828cbe0812967aafb966039ef3cfff22acafe87a3c543fd8537cefb581791dbee49e7b13d974615579961789456d9303650a5e62a7311aaa87db8095d466f8df29a8daf2bd12722dd8c1bb910ac8c3bf3598e132db526249e8af7))
(br 124
(br 166
(pk 6 19 0x79d6d370e9302965eb1586bef57e4b5b38a5ea821257a1e0393f21c0a34ad5f90ef9559793684bfd5)
(br 179
(pk 7 26 0x1335be8543cb21bbf54b0cc492b8b2c50f9898fb9dcd614bb573abc876f97f148aa53b318b1621be6a3d20a573968c547bc5f94dff5cb7b2c2a3d5f54f1f8b6a2239cd367b88ddacb4d445f37d4a9d516c15b3139093c5b8424d581)
(br 209
(pk 8 22 0x4984a13f0a8ca64d7197b580c65bbcde7b080e62c440771b66039524637e04b5ca489545beed6cabf355bca1f1eeacd5a75f52fcda59c995f8b3f915ecb0e53659bdad2f554887a4493c623f46eccd2359f95e2be3db346aad5287e3d787ee912f12d467bac9350b2cd77e09a3c93a036579d2fb9b47a89644cc55e35dce35bea49a98ef599acb4f23c5afca4552b9ddf867d587da0b6ff48af16caf30d653449df7b8af262db69264e26eaa1e84594fc2d2985de2dc394d8e716925cf6436b51e3b016948a89f7)
(pk 9 23 0x2988efb12ce662c067b1f9023783947c9af71ee29262afb3ec8e7ccdaa77e6170cd505144bd8615119ccb93b55b2890bc0a4dbfa30bd739eb771ea214bf693161ebc2f124165911ee011fea98b4230e3d2398ccafc8fd73a34d60225cac47a4755267dc1a5ac9cc46a3aa7c89d5545499ec242154d87718d6b5a87c5676529f225894c4831e033f1334b10a0394e69114bc355952ca5298a3d9c5577e24cbdf935aace6ee1654ee2299f7870a6de23d4d320a02a780bb3171d59a4cafd462bfb011b4276fc28ded511d053571368ff0bcd68d9899e79bf6230c0f46272c37cbc840a233d93565462d23e1b74b2c8ff3dd34d6c227b7d546dfcb85e25b31bd63ee49704cf9559dd9625024ecd2cb28e4eed988e7b01ca42034932c8d6176af3158523f12a3da52bd44a25a169d8d2817e435f08acf6fc895ad0161a89da76a74fb9ad5b234b6c2a9403b5a828f7e5dca265e54913eacd68edda3d4bd4053f011a54176cbee1789ea6ab28f2e6d218d15857716bef))))
(br 179
(br 109
(pk 8 25 0x53ad6537d98b28fb99586fcaa5053f98e584b5665bbbd61d938a293a12d0dad35ae534b659033bc0c3b17e546d504c4a4762ccfe3f58991321877523d8214aac6f020a57a9f94785552d50a5e73ee2853e60e7ea287cf95189497a9130a556628bbb8599fd9c46c3f72cc9d4d17b5a1490e2df847df50722f5fdf33b9a523185f477fa40a47b528f04ca77eef851694bddf1f78732a49ad9738c236596f488ec2bfea149bdf37c87978af10bf53d34947eab2231c510cd6259f9da7ffea8a83f30ee7e97dcc4c52fc80f946e43676978ff7cd880a259befcbd67a54b143df5ef27f038432dbca6718cbcc591372e430a4533f22a72030e7cefcfca16995)
(pk 8 28 0xe32befc2aa27b4a8094b38dbe1b2c97997a4927b8f6a30feb976b0c926f96dff6cb8d361b4228e8a78b2239385ea3119ee422765ae2492d98b2cc51342d52dc61b425c5250e2f10acea804dfdf146f6d5b72689b7d4b3cb9aa85bc04364ffb09fdf911c377ea744b5cea9a2f990d1eed3585437d1a788565df6abed6ef43d1e76f69a37dfd4a5b654c38ee27723efc3734e3ef8de7dd2a4d870bdf642476194cbf3b9ea1cc72cd9e5c141f7378d22af299e9f87ff8cd2020a9157807be01d93d31169462e1268fa8eda116f45316512d26c447f0e4d05017084a050fef))
(br 107
(pk 0 0 0x0)
(br 116
(pk 6 16 0xef26a1f7e5f48b5f447e2b9580fe32f3dc6fc35b846e3214a8fc2a3bdbafe7b9eb5ff51bdde925b)
(br 87
(pk 5 21 0x2bcde23a8c0a83cbf7a1ef99fa1b27b8c06696ca68d7d4da93)
(br 189
(pk 9 25 0x28cd7fc142a594680a0e4619a451392ab18bcb2b89f923cd32d84548d4ded3b54f8cb925689154df56f931dd8413b1178ec92faaf8943b6b0bde9f72a65b085794fc1dafa8c466b7e4df2ca3db4042b3597c76b737c2b0948cd605cec47424b4fe6b0a476239befc8089708bd2a2956e031429684fe69631fb28bccb270135a9d533b457d10f54dca4d02159dcee1deb4143c49d329ea7e909e97ccb85f212f1288e70a8bbbe07a3888bbbebe4b43884ed3f8972c07cbea52fa8af855c9b408beee1732e088c07b5c689234e32f7e436592075b989ea226f01514f0be05fec35e8bb5df427680aaf1dbd78412d8cbc4a6c5a8d27ad8f39f979996c2af0da65f97ad044a8ced7a3d9b137c68a7a79ddadff53b454654381ea3969b4a9088e6b1196d86343f0adf50fc57af31335461b0724d7a15590c514bcb40b7ef2c5e7d4df70395c5ea14f5086ccb17b0cf4486f2d8a09153b4ca13971b112684c3c2bced2a7a621fa2cd43c1797)
(pk 7 22 0x7167a3ef2cf4d2c8e1d958df861b0476197ac9cc398f70c7b1f11dbc2a7b98b6bfea4db2edc3d28e69788c3662cf75bc5451b2c9bd1efcbbe2589406cad79ad4eaac8d1be59239ea6855df2f0ae447665b987617120ad2247892f4535add248a1bc8db734b4788f2c17123d0551a6c1cc4a7f2311c0aa37dcd1e9cc470a9ee7726e59a5b5ee0737fea0bc47618937aca1)))))))))
(br 107
(br 182
(br 109
(pk 8 26 0x5377ca328d0b996cf4d2bf2fd5a53358184e7b8e298c8a65637909785677cefaf8ad1ef6e2fdc92737e43fe44492b56c9fd042b762eea4bc56dc9222f52dc7963d5bfd4f3ae4cb1bbf235bc1b67134b294b6faae28442dffb0f7e32960402cb8a55e62510856dbcf80a0b2928e372db3972328f37cd7340ddc94a873bb674fbea5b16edc6d2f3a580b7a7f2dc366d216b109fed332e4fdc40ddcbf26d32e9ab739a7c7fdd81f2dc5f2139bfe36f4021b358ed0e93a3e1)
(pk 8 27 0x134b3614fefb65a8d948bc2f4894de726a78ad4d590d852a335a3c5ab7066361e019324f65f90fc35b3932fed8669ec3deceb67da789e33a56ebb26c69da5e537fc3da1c989a1b2a89f27f924c33b201a31a4d6a9488150b2c36a3652b75d8545e537fdb22bcfd5bc600887be2f10eceb7e3fa9f643c369f27a1c14b3b5e7314b935bd1c38f6686695e2d549af49135d86bd2c3b3b292197255a7cf9b3ffd96930b5b3978afd924e8e51e343f3dd853e8d5ba1c9a9f4f30d1d96d3014bdb2939913e8cd24f53086695ff56d3be01469f525ece478b4646b9a0147e5234bf9659a4bb8f29a7f1efc6b74c94b2c86c0a579559c8f64f09619fa94b3ea5a5cfb3add1efc80ab4faffc87ec8329a2934808bd4ebfe8da30029f1b476f))
(pk 9 29 0x949a98e6a3cb16d4b638bccbb9085dc0ac72cb4da5997511f51295e8763a353e77cbc0f96c4ebb126f28db32cd766f24b644e07cf62f2d8dffad54a3c9824a5bd1cd3fb5e5b3d13ac8102fd246531bfce0203e64765949a34362bd7aafe01874fea969bf37e1f977f0a0dc69a59452481c12b6d312a7c8d6b8b2e643fea8452de9ee68b215ef72edc00f1df8efa5da56b5800ab57c7e69d312a8cd29ad4e936fd0a34ef9a45536afe14aa58e3f7e48601699f5ba1df59a322f2d94c9af4022f35a364c1f334047abd6535f97c2943add7f04c899d6d92aabc0e25969add5242569bda40a19a3871e96c8ed47639557f329e7e453ade8f7e556a95ce5f6fbf9be820797625b2c9eaf17fd46d3f00e72157fdb21490cd38d316699a7773210a973e017a14b51ecf263693f34644d026f69590d3f5b9dff3d1fa7c2921a2ead2d))
(br 102
(br 187
(pk 9 28 0x9f518c9dd326b4fb2ba422fd4545dff0a95e1e4d07265f69173a1ac7cf6afc465788e595e6cb9a861195d79a5546bf924472d85515ec7e4f32d85579bb47e8fe126a12e7ea63ae596bce7c438def3bf2e135efbf67011fbcbe59259e9d2a9495d729f61159399a17e69aceea3249e95c7e7bd4679c5008f46af879667776af3412ba7c9c9666c7824bb7ced2a64ae2be7cabfce918f1f26c51e60c81fa63458daf34cf88f34a3571eecb0c5651a17b1d2a8c469b2fbea9561e5b78a2cb6f3d531b38644aa32dbd9dc2a8d7d5df296d37db2d3c014f9cbbd571ed3cdf14fec1dabe589c7b42d91fbea4fb670dce0fabf2d92be3bdb4ca5a0ae7696bcee56aaacb8882543b493314d69f2161e5cad7d4ee4f015cf0f3976f7ddd8460ccd3d2b0b64a59f2da1ac16607ee7dfa8f672ef2edec2a7da7cb30aaff1a77a1894047ea27ec8a59f68d6f9a36f9c77bf48677368544ad97d4f699878d9c2a03defb4159011411194b6c9ade7a393)
(br 97
(pk 8 24 0x18ee96c715ece8d1becb8df56832f5ec23b4b06709de8d369ea6efc4f3d9f9464e2e5ed7c4fd308fdf07e0b1e2b72c0223decefd97e4649fd3933585f37e4d96bf11d14af3780b4a6cad48a8db3f61a5832cb8d68fc2cb238c723b2dd29e7479382393ae4ece966d911154b1b1ac59f0a255f12317d8fd8ebf6921218093da658ded647b11fea1a1f47f7a6424437252dbeb93a43412260fecb0671d3e436bde9de57a3d227df9d7c0ce11597d220f8af0144a67b45f6f08ea3fa8cbbd9f643c23f1b7d647b38fbe6f97)
(br 104
(pk 8 20 0x15e11625a7af0d9e7bb24d3c079af67d798b0cbb5b36995b1437c4f791408bb45c2b3093b3bf209a3b970c95a6bc0927deb23ce5f89d791a436cc0b4e28f2ed5ff351853d786ddea34522a789c02b372ede34c328f5c80708960bc991e5772f96bf27cd8c232d351db3a10b286bf468ac32e30b24744c23a9889b597c1eb7e846b27432e4d659c2a2fe1e96249e3bc0fbf35a340a6cf7611dbda61993234ed930202a4d660544ae40abb2c9bc56e5e45038de8dd9)
(pk 9 33 0x9ca65cc56388f6d0c5c50db1e24326b531b709af5f95ab6424f94c178d366bd15e86c4981d931c7a251ed949827cf4651c6d4cf184dd9a4120147b6f1a64b30daed472b6fe01731a8d76fa86f972e4f479feac26d4d908152683c61b296de76a4c77a32fb5ea5d5699d3049331abf51dc65ff9d3625b2c84dac262c13a4af43152cc19d7b8b04e253e6d2ddc9bc5f6b0997743898f3bc8f13a61b44b0dc64ff9cdf37d18c2ac60ba196dc5a8ca59be599dfd78dab390a6f670079134340ed79337f79c8f15b67872cc52dbd47cb8492960203fb50cf4b3699b629cba9c47ac37786de712a376a296776d9573673ba6caeb1815cb9e932139853b11cc35b43265be7a87afc8f2bb68901ead0241ca123f4d64d9c325798ae51e0795aa5c7abe6bfb1d868e42b7aed1f9970f5bcd9e4d476396075902f613fa6f44e191bfe6d7b8cda4fa98ee37bd8fcbec377e29a776d909cfe4f9d1ddf3beb28d27c14bf02a8f762cbd1eec9b3472601635da8abfb8cdad7a11eab4d21bc0c68fcad6bd15b3e10a727f54f))))
(br 116
(pk 7 21 0x9c96dbc6fc07a321014d89e564d8cac611c273a4868c23e0396c23cfac66fb69974c8156c60e49fde4d89fdaef58c14ed1b0aa4fd1a6de96359034d1beb722cb5dc591c0fb5ebb1f947a40f5f90c2943c7e6baa48e9957955de65c9c96c567bcb8044f6f3d2dbea0ba6df92cc36998d)
(br 90
(pk 5 16 0x4777d34fecf768d0645221ab4d35228456c9b7aef052a764e634f4954c71b7e5f5)
(br 94
(pk 7 22 0x1a4e5c3facab51e3f0a55652f4c6fb4fe45b9b34c14d3031cbe13f2b2736395e3f24a47ecfca18deb70295a8f5fcd2af3ecffe62fa3da4866d3be0a2bed014df558fcd2732f9247ed2d233e3efbcb49b72e82e0771b4c7fb237967ea43cf9e9248d82596c76117c14dafac689b9fc05ef296ab7d4b204126da3)
(pk 9 29 0x7e72d111ff79bc5b2f87f847cb3984e79746a48b6def48769665f19ac65c3b29b9123d2d0256ef594a44b308f637187f2db65be3978f15997554d659b8b35d56efbbd9c9df9fd9c32fbe52de9bcbe7334b21e21f18aadce97e263fc8e5cf19cbdbafce63d7e57c49df8d2cc47955bfec5fd93bcde5a16deb2f8467277c8ef5b38e7c0e7b87f5cb8e8ca15465b43ce649652696e35cbce7e4f3f7c5a09616cee2daf0fe552e6aa096f911d9518261e6ce93f62dd5892b37a50aede04a319613df9f7787f489bd5c66966588ede5b14bb96c9bed9c14b77d96fdf6c9cdc5ae4ca5249c38e64ef77e34af235bd23f602d993013df7a01598b67bb78471fc7bf90f77bcbaddb2b91ea48adc59cdc69107c050cbbe05fcb8d1550ec7158ffbd22d995e56b4814aacfb67ecde1fcb62fb5aec6c22d23f65cb8cde9f015b973266b2da45c589c0fb648e3b9b04708eef51b4d4bb656eef95522e305daf2f9be57fd8fc4e2b16fc7964d8103ff50df3ef085558d467bcb9a77e4704e72270ff490fe1ee12f8b47e74ab630891da58ac23b2e77c9b67017d564736d))))))))))
(br 121
(br 155
(pk 9 35 0x1577d4609194c8299acb3eca52b22b2ab85f502b0cdeab2944e1553c2a93d8432ef9d9f6172984a8e35a3b94ad6548c8ad64175ce8f35f340afb35edea32f0a3f9afce3fa88c76370176709298a763379545f9605f7e4f514c8aced3fa6b2ccb2ab6811ff1b3ac8daa5374797ba5b29316579ee1db7814df5b95c2bfa9ea8c170ec6459997d8072c5503946bb4cc65954cb7cfec76822c85c4efa849b402a70713c2a23f8b53ac12cf6271d94c466b788104b5ef1419360979f200acae73da0c2a59bfb2d6e5737ae70aa66833f5710a838a64874535475644d9d0f6835f88da6153f46757f320bac33d98cb299d645b4c084b8bcf97cc871e8d0aa7e51eec47d1a8e2a9674d8ffbee889c368f26e0cbca3890bc5482a3bac59d9855099946aed85970e4cf69c69aa35da8eaf0ce31cc73867e2d713b353993d9657419bd6312c554db6936bb55be627414d17a65e27586746d4e1f048dea6191bc6e9a992f5da7d065cfd916ed3da083fe068e303b29359790c21b5fc9f7854ca0e2a86d46833995d3565a675b1)
(br 151
(pk 9 34 0x10e77ca134ac134e45e551cfbd797fb2ab0af55ad439dc5f0329dac15916ce08d5779ac2b12d9c1128b5d6024572e1f28eaf3bf2a0ee82528f3ce2233db0dad31355f7b66bf82ed3159f80ce52f5fcbe16ecdf50a3f7ca5bbe0a8d1f71ba9bcaf32ece12c3e7605a7b9584ae5963ee7c90c7f057e65911280cc55752147bb29a7a55df6cb5ad9c245a9a577d5dada147956e9b37cff60c6ed5b8fd952bf7c5a0a5ad52296de3ba6e08dc557efea022da1bec8779bc3eabef02a22d5354ec5ca8cde575111d043b97b2db7bc765f28bef0f8f75448f48cfa9bccbbd946530bc4bec7b827dcd9dea75136cd28f0f88c75d5190ff8bdda37368b5b3f7fbcf67dcdb64193b02b0f88d89b3b54eab9c89b64f6fb0f65f369a0b95afda81537d87cf6872b86db3ded5158674faed8e6ce5aca653f2569cefbf2ff4c6a4a69b1255d7321d9aa9b439dcf662d52992bc2f2b53afcdb945bf9)
(br 163
(br 181
(br 167
(pk 7 20 0x1f677df65cfc7349b6331627091d9f51649df6a61b914b295193f36074c9739597986fcbd9f90ed651761f22f4e43091398b35bf49b279ed86b19635352c12fb2acbe0859fb2d3f2063292a82fab04fbd35aa99b9dbe71ba8f78627029dff6ef9acbf9da08da36a789f342959229054b1217b56a767)
(pk 9 34 0x322d2f3989c474185e46ffbf25290d7f04ceacb6c9dd07164adf516668146d26e1f7b2ef8c832e76ce6b3b989a3d52faa2efc90ca62557dcec14c5f46ad968b9dc069b6cf47d530fcc8537ebf219c46434cb09244745caa0bf0f890592b3b8b58e25be619f670d283fbc596b5fc6e149b3894a88eab51e9cc3ea38aad501bd156835485251eedb387d4e034d4c8b5b3bea19e08b24d7fe0df56abe62aa8e43fb0ec3b0ce839697ab674d659acfbef4c8490fbe6abec55313001ddf30ae34330f90e139e84907b397877e2051659c9bf178f0ed880e8e1bf1e6adc9b59683f505ef18fd9106d9eff342d3db0f987e645220d0db330fa9633825df6cf56618391710fc7bc52e0bbbc1e2aa669cc338b5d97bc44f7b208961f168ec215df34f11d954ac77cbcd57a1488e37453abc4a6ef13e68df05354aa592ec5f87c834d61ffb09c279dbbddea5e3553c479b01b098767a39b3b54485bff04afeeffa8ce5))
(pk 9 36 0x35587d526f8dc24a7faa0e594cb642919833f9066555669b58d6d55cbe62393db29a9b178579573b5077a7fb04b2b51a8bcece6167ee680ce3538cd4475594f2ecb7671f6d509c9f87d6309399aa06d9f288cee8aab4ad1c3b4d0ee2315a5668dd84d9d4dbe7503e52d064d878d7ce24bd16bbe235d9f7f504073687aa7bfe3b1be5b4c6a27f25d843967f32ad4521ea45afe594d4a8fccab56b46e3b6394fa6539542e658aa6ba901c594b26b5c9b69c6c4ad3b2a0b5af9aec8b16b4eacd9c94cb470ef9464c727f8853d9c20fcff2ca375178b54d5dec89ef10ad53f67db5119f6f5a984e24763da385b870f822fed0e079588cd64cdd814244a19d04ee0572d144b7fc7abc43263f7db215a989bdf4523972da6ce25cfb6b1b936ecd9ca7f5064146d3feb282371394fbd69e220e6fec244b87c8b9ff271d824668e655da0a9c3f89f47ab0b2560ae1f77db3bc556a7951ad87262371d98982e990c8b595e235a0e4b2f13a8dcac7a1925186248da97f78a2d917aec8b6392b4ea9179a2fc42f354d2d0b92ad16545c922716a0c5e6e8f412ef0ff78db477b))
(br 181
(br 167
(pk 9 25 0x30f80714761502846b2a33eec6f988eefb5efb417e4c51c82683aacaf11cf711a8c6fbd7e8eceb96b91d5b4cb3702b14b9db5de599c77f0116f02960753ba994233b4dc44bf0a9ac12ca8f279d97ff659d87cde750158736b9cef578bf7f44a8a6db54a2bcf30fd11abcf5144a4f03c176526ceca27ab1beefcf98c8473ccbe27592f1f6b2091b48bffe2aa4de1e66b5c486a97da54c5ad51bbe8ab2fd02ae74100f979b9d447b3823f78375cea9ef7f61c2f4f65afd070bc7797afe9ca605fb3fa2fa985c2cece76456cf464d93c5e3b13964da3131ddcb0fe509ff6123b36729dbd4c466591cc3f429542f090bd65e9f67db280bde9b2f88cbc7661f2a9b547631e8bfbeee08c2a57877965903e5ee3519cc59277d82a597a1c63bef9ba3c81cdaca5fd3ab0fbed3cef964b335caafc94629a7a97aa2e49e39b788fb3a3e0bf2f5952864be19e894754a28f3b288ec2f190b84708f4f077f43b05d98d079b1bdaa557b)
(br 182
(pk 9 25 0x1ff2f595da0c6e17afb2c8f5314d4b1fe4513973cf9bceaa35c413eafd84f969e50ae651947851e4911c552991f9652c7f9cec630a0fec754f619cc479b26cd7638199617a7b088e2aa2bc536f437c79f785f30bc657111c8353398aa6729e03d9c77d47962ab1c3380d06c33f9aa07df8efde38cd7b553c3b47a0c33a2e12f23c9efbd9d3fbbc0ba185e9222daabe11efc17eab6711cde1252c6f962781dc91536c70f4a5f3ec37eeb88c25fb3ac60927658bb3b5f779b3dfa7f13dcc06da19727a9d190869e6d3d5d82fe23694b37cde834ff1e78c1c557b14af17d9960f3a8b24e78e98def18217dca7f117078a5564db4a27818e714f17ad0f89e338a6c722a79642427fb13c0c3bc245de8c85940ef1369ae2ab0a2550a61035f0555f17fecf77f87c4f1789e53bf1663cf70a69e752c84b685e4fd9d630647f6710def6e63da4827534585f845317fd8459781efb138326d77a7f03f67c72fca68a65c7f86455238192f9b23ceec23723f3885e476aaad058f9603a7)
(pk 8 30 0x2f5169b54e623be6d9d4e2c84617ace1f615d80d46a745c6a8beaf6711c65960281d97bf4ea3cd4eb089cb2d9c47198a43a9d3168f538cf0fa670ce8fb089ec3b388e1dc5c657e6bef0ecf11d9d546d52c89ce62ae9f6729f08178b88e3271b580d968b0763287839572a098f683bc5857c252ad65e83b1904b67593d29d57157e4911d96ee14ca14bd0f87c3bb921ec695659e9ac06d9d7e626f121daa0322f1b6751acc108b2f3d9ea5453bc61f0fcd852cb25f11fc5f301826ef538af8f4aa09dd0c8a59fb064f5f6774577f7c55)))
(pk 9 27 0x1d7e28f7ccc3e0ee284bc536236aa3cd65e61f7afb0dc331d9784a5aafb3135306fd1375cf87c27238d6de32ebf6151bec4ac803cdddc467a3cdaaab47916572da811d64fd6a9f39b6a4f3580cead3a70ed7c19a2c37d5351aa6b6188e249c9e47dd88b9b21efc591b9d976c445d38df1ac53989d3e7af60d4be2a6ddf3ed16de4d818be45afde262c067a6adda9dd47e866d419e9c8b4d8f71e6993fc4d33dafcd58e1fca32be6bfbbea93e6db1e10efebe0675f651998b4d06ac7ea3d7991ec4c1704c0f5ce190d8bfdffcd072fe0b397e5eb472d32be9cbf2509ebe8fd699555410b387c654effaadf921c38335f6b06596d0fbe6a79515617b59ffc280e54b3abf409a9d51ffd56250cafe7c82e079793d9619e9c3b8717caa3f4eac4ffe1f25609f30c91904551282687312952b1e6ce54ffc33a1f2819d1e5f1555227330cdbdeb1b55e2bdd5850be8c2fef88bfe5941747fd8d62a41c872bcaa0e45f1b95e7632f2b130d87debb8b27e594bccb4647e1f2c6be11debdb5ef)))))
(br 103
(pk 0 0 0x0)
(br 155
(br 79
(pk 0 0 0x0)
(br 193
(pk 6 22 0x2ad4baa4ded4dad9c9a9e4dad94be523519c6bb21bd1c9ad796c24b36ce7b5d852abf980076cea629719b5001da4d2978563b9549e3f54b67ec8b69bb40668da8ce34eb36759)
(br 117
(br 181
(pk 8 28 0x6bd2a3a1c4896098b82743e61bf04cac99898e20ed644b97f75867de59c79854872a8a312d27e8aa25a2e1541b6433fcc121a0f359829b05e420d594d8aaf4ef3f0c3322f1993d4859a38282ae920fecfbd90937834a9c29670ca8c33bbe69ded31a0aa6e3d093f09d1a337789e0534a52855aa916e31989ef65917834a612324df1d20946b6afc2f2fefd1e645b1c4ed3069ed329fcbe6b5f866556596ca6763d0768bacafcda59c6bb88943c0a3d7bd1c12593d25ab065466cd53a42ce6b093356ff8495ca655052d61545912a98f0599a3f2a867ec7a3ddff13471799545e0b8f748a87b34de337db49ac5f3651c6859c2b65ff0a93d460b8bd85477da6fbca32d84b6b5)
(pk 8 22 0xb6cb26bd14deeca47ed7a8fa47991687674665ffd9321f9450e76b226e5bba85266fc99ce8f75798679bb48745890bd459657bb5e2bf4386727a6b66ec34bbb2da63cdf60d04ccdc576690696c5e6a4fa391619d0ebf6c8224d788348b1d8dd479b026697d7e2722d6ebb51cde4d7ad941b3a5b178dc7f843c4d5b29502abd4659b19ea8f4bed324cada1d6ed31e6458df698f2266b2fcd15e994897d0ef1bf1635fbed7f1244cbe197899889e740d359b0df6b3fe5c1bf35069905c2fe5d8e49d23f13a1d4729bd8d43539bc5eb5ebfd23b15))
(pk 7 27 0xbdde6d2694f653636b7cf457fb04ebc37152347bbbfbf47357395e25aa43bbf8cdad1eaaa81e8397d3fbed2a7e8ac2bf78913daf49ec09f98dd4b9ec77c7f8a54b8481ebf9b3c60baac0fa8cde4f9a1b8a9541217a8fbe1bb6d1da9b3acbb4eb))))
(br 117
(br 185
(br 135
(pk 6 16 0x135f6029527d22ca85948b3d592d8bc4be6759a4ec59a7199e376d3008cd1c5f33ac9e3b2be8eef)
(br 163
(pk 8 22 0x67691ea6e5168a72b5551719a542b6be5ce609a5f1e5a128ad23228ed232ca9e6503165476945c098271d341c2f190a7294735a2aa66c760477891db0a330a47be5c0bc06241339a2fb9a465850a4f63b19b97a9024b2c286783a54d62cf79ed95842b35f2e2716a4273068bcf6c363848cbbd2a14907d22f4a82eef3db1d94654e13e984e9e271358334720e1c7609c5b93bd119edde326b35211dc572f561a8a9cb2b328cbd196ec6e3b139b25977cd269ac52a4eeb6c21a0b4ef07158d72a3d082b42f634d95de95e5cd5861b0ab48dc2d1902564329bfb19979f635d29e0943a54d68a370ddde8e1db4aa40d13055147a7f945ae00dae847a0f93c4f891680cb38630c651e6b7ac9e3b01d1c1504b52f531960ea3a1d2a8f3b8b5840f91)
(pk 9 28 0x2c80f84eb37645a3164151111b54ca01d501976bf97e91a817970b2be3ee737ac8b5fbc40615538c342d53e2372e6e35651ec39e59f32df93e0f9e27f9ac9fc2a3e456b80b445fbb0213bc564a29e35f59c5fd832eb1f6275549e4783d8f9419272ccf763a0e9fda6d0888caa8291773025196fc444daf5602e6b97eae3889fca7727fee64775fcbfeb5f84eb3a46a6945bc52aa3361ee2365be77fcb8d76934d2e6b2fb2c3237868ded40de8bf6ad335a556353bc5f3156997a2fd24cbac6f3b4dadcc55e3d55f78b27da294ae5ec62f8188babe3c45e980699d235f58b68a03019f0dd889f5f29f89cbd388abb2bcfbbde273355b90b972cbecf406322d8bc11aca99d6f9806be2cdc4f499d210f4869172c59b7271862f374cea7198ed962948cfd08e8a2275b4df377b4aedab7e0dd662d84ff6138114cec84911fb7103d22cda9ac9f872aa37bf1ee6662b7116b22cc326abf212cc53485e050ef12265945bb00f97ca25fd)))
(br 135
(pk 5 15 0x3152eb342aeaa65094cb6258526cf9660901865e26ffb1997fa3995b45eef)
(br 151
(pk 9 31 0x51947a4378dca6756bd53a4d466198f728dc9f47cd27525aa955cb29c52aa5e69e3053b405a32bd52d78dc4ea2732720d6d147069246683846846f4636ea805a3bfaa4e6a2b380fe32ff8f322c130dd7cee274ca89ac4a8a5b5fa1cab6a8382834ec7a354ea2363a12cc6d0d30af6534f8c869451e905119cc9ef4ead5719b68e3ab797f02b8c058a152d9d8db52f77f40d3522a6e3b39a1119beffb292cdf34f89c1a215338c96a3378905e4f2a40a8465d6ef14628f46123dea5da07a9d172e934e3e3329fbcd2339deee3f1585e737fc5a27c24f97a880db2f42fc281171a1c61e1179cd8553a1d45c6b93722a48e6d73788cc36d019cbeaa52a0ec29ae036fb8adf30227511b8cde6d42053d8f53c6dd505ef4ab42873789c48c91f2e7081c672a653fb4c6de33ad070dfbc198a623d17fcc2f3d5985e9e03358b4df85fd294a3e2456bf765fbfa6906bd9b00b94be8fafceb15bb406a73527b8c0d00c1519ca8fd4802e929dc44b6f1fbbcb38bfecab4522914147a1a59c3d1dd58ac5aa743916c7231eb78c87b76752f2d91421d20a598bd7f7b7d8e73655a8d522f3722834b3b28bc4cd)
(br 195
(pk 0 0 0x0)
(br 163
(pk 9 28 0x1369ca978959b53e2a669e80b86f14557dcdad5370ab49540a7c55f704cee45aad07369d589f6219574c35a9694512f987ad4054fa1a2e5309ef13254de7a4763743b43e2d0a5de69f1bb2642953c1c83a9bec0a75279e827bcf6d51083d35a9562b6f98b69aede2b2639d870678bbc670acd376fb3c5642b050ac67049dbbd5f32f51c0780b562f10fc50734ecd21c91ce57bbc62a38a4d9ce8b463a1f2692ca3c5c01f47d2e334d64b9c14297d8e645f89a69c2a92d077e973bbc672ec0342fb2bd3433b67f322e12d53db515e436740f6713d8aa2d0a5170ced0fbbc3bf1357f6bee15483a3c7e528e12a9650ced96132cdb4d064dbc6ec3d611d2ef1e6839f0250b68eca66a2a44819525a69994b6692976559fa374f0a39bdd89e0a1bd49a966c2986df1df17c4bbd90dd25e802cd42465dc1956a92cf54bb58c6e5e13a7c062a08daae36a835d8bc0da3ac9b47aab5117a6a7c6d2310955f627123696483818b54c55a102aa48b1185a5545cbb13bd0b4bc2103e33c44e119)
(br 136
(pk 0 0 0x0)
(br 113
(pk 7 26 0xbe03698e219c8a9b0cf944a1aacbd27b8bff89b867caa20ceb9c5ecb41d7c05f4964949b8f9970bd0dd85e37e17b2816680e84df54ec13e7d8eef3b800e6f3147127c95f3219e356501cef48677e82fc2aabed1e9587539aa2f1866ea2f4defb3f5ad14c9ab4a1cd72d9953df35e659b2c27b9d848bcdae5c64dba8bcae6d22eb23d370bcbe9578a9efc59179d86e06df)
(pk 9 28 0xc8ec48bc4ec55f70dc677d9949efb418676aa100776f455dda1c871c57e5797c2703e63320945ef2ee6c14928dba1f22b53a8067986af1625504a723ede90a3de2350358c8b7e3d90c3c25d7989de32138bd76037da94872a8da2f5d9d803218afb5fa80ed5ca000f1477a427076d4ce4be8bccc715d84e32879b43ccf4da42062bcd67706a9ee70ec94775d97d17bf2658829ca242ff0da8ec329b018061ad24f235917fe2ef53864b66ad2354b6bb5932e8442f65d938f45ee3a2219b0bc8ca62adfc591d57714df32a9cb3a48a79986ac235ddf847c6bf95e05c1189599bc0da778e39df6f71a41a6d4fe09b2c4e42ab3ba2dd8fd620befe3278e87cbb3b228ce3cdde6a8dc76b9caa22ef57e7c592ee9d41b0c5d8ec86290f1384c33662c0b81afe22ebeca1657e64069b32e8a7b88cc59a5371c64e6b63c7cbfa1995857fbf439146700d7f4e2cca8242f06ac9eca64f7da2e87817032ede81717b68c84a8ade6140ce32f763f3))))))))
(br 151
(br 182
(pk 9 28 0x5f173e163b42275afe1494d14f63be9e27bd43bec1717b1e69dbff173a7916873ac5e9b61d53b8c9db3f98e4cc1d728aa73130a4da244d19639149e77b965b0c4a6d2e4494ea421518cbbe7acb3d94df68a252dbfa0c894fe993329ca70929b1cf6e74fe992b639bea9d47ac5b08b0d4e8a537d848cbb4b9d898e3834676f0390456b33f4af18b5fd4e532d8f4bdaf51b1cefa4195f31c56ab03d3fa9cc4cb3317cd14fd51becbe29354426ee074c95e5f33435f84fc75c9b4fd2bd4e83849f93454a16596cdbaa152a5dd550669c13ff067ecaf4fe7e8ada8326ab54d93cd5271f88eed539167b32d46b6750928fec2553a9ece30cbca31259a1c7aa643dc9b46a8c9aba4f75c7084e429fe6c6d77cf6770bc4ad8f765ae2134e698a2993cb66d16cdf671b4bed2df0bd4f7e5ce7f47)
(pk 8 26 0x178cd5934093bf3464b66b4fe158965b3baac326fece7b3be5e76b9cf5abb4134e4dfb17f413ba3867d5539b486c36ce37a9973df7d9dd3f9ad8e6aa6487a635a9066fe5b34d7c6ac27ac7549284da73d191ad4bed965f15b1cd6992f08e42a963a65965cecb15c1c11e9efe53e9891ec849e5b0ce0c97bbea5d56a93d2ff685ba9033671e97eae8fa412bb198526263b5497c068aeb))
(br 195
(pk 0 0 0x0)
(br 163
(pk 8 27 0xca4e3d23b365bec23aa9535d58d356174d984aa8a148ac7fa3dde0dfbe6fcf956e3d24dec89fe3348314172d9d5b3bec24a6ffa8ec31b5a53e7fdebecef9b51c176bc24bc6c9ba093da5ff29a8e7f9c66f9353dfd3d96c4e7baa78b556615b56a39edf62777cb32988ec3184da9e5e14bbdaf45591ab73a6d845528e9ef995ec37fc82c4c2f5978b65df1f9454814e5269b90ab37352a8514ea59b0cefbd3beb25b2992a54bb934ffd9c3b6b14c8a4d372dec8a6322dd17fcf4b3de35bbcb303e82d6b0c8bb394c48ef8c9ff7a121dea82ed79acbc6cf16b94d3a9645e5c891ae9727fdb50aa09eb3b3a292b351769a8ae2d789447ab055d9c0657b5e9f694d2cfd8dcab5313efbc3351b8aa172ededfd0bc2f37417d89a7)
(pk 9 32 0x4f9bea90ea60253d0ec74feef9675fcb3d59f2bbff94089d4def44f270d761433e558d33a1c76a2044d2c3fae446e33d9a46e9f7120df81bbdca3b8785ce6f95b40947bc4859795712ce277d80d0f67532d3846d6acd827bc1bae77a7b43954a520c9ebc52ad3aab201fca1567f67035d0e9c277d96f545b3bfe377ba29a459b7b54952f412da6c2f6ae10b66ed517ac8240c2ffb32cdeef5ce23b0be66d5c576597dc5328a412cafb610c80c19b885c8af74e2ae8726b5fa8cad7cc4297c6b8db725747c46d9d4b852ab501df650e56c4a2ae261427a17a29ee030a4d6bf2fe729513fc5be007962f00f09bdd2cae61ae4be1394cadf17284f629ecdc3b9b02e774a8a6ad3d9ec10f4de1e288977dc6878aafd02a2f134e096d1ff1544a1eb9cb69b3d4a9ed94bed467e8575413de9bb5425f6a337cd52d94cb3279dbdc7a5b457185e7a17119dd714a88e2a9ecda5353a8df6b20dd3d04a53680462adbe61b954f6fb0ab4629d44a68888dff77c429ba80eb89ed652a1b9b4f7abb3b5)))))))))),
(br 187
(pk 8 30 0x5f019aa47ecc3e2a777b2b645e5307483a7c596f9cd366556503d322bd3e7e030aa317a62f65369658f1e1fa9d6727c9b8e432e80c08ba591918c3c7b851e9a704cc6b1671e29025cfc1179b59e592ce313f6a2cd3fde4fed832638cbb69b7f36a6467e207c19270a4f1ef18b537a7c557d0a33ebfb4c4e4fd0acebfec5b675012cb55852ce331af9a131e2bafa437b87e690ccfbbdec63aca0d363c6dfede7065b4dbca759dfa53e3b155769a6f87c7d569dffab67)
(br 117
(br 173
(pk 9 33 0x425131ce16edd09470baa58b1dc657b3fec2a516d7ee7df796e4f271affc32b218acf9c63117d3bc1f299ed062f658fbaf411af26e0ddf9e179e9bb54323a1f41327be7458ee30c874f6f728e910a4f62f41357681e8e244dde9b478cda6a95f95e7be5188b3fb215fd172995e199f3c532ca047d0ce920b1d798fc6e6218ade795385687c9512e0af9c6ada778d6a5ac27e0b501b4c7ef100d06c72995dfb3209968ff30fccf834e20808f8e791fd255f7b4c337f2a4dabf89e1d3236bfe6ad564e2e075101dfa55fc270b1ee922f311b531bec83c61422da9cbbc6306f3a18c4863f39a9d042a13b500ccf839bc43e2b88bd5615cab184b7d0ca7edc06ada9915a903778fbe235da6f7267ec6b9b9a5be1bc5c61cc9e64899867067890d1ec74a865df7f15307a710eacca6a23559ee3eb9b11aa99070e0180763444cff1779e2fa67e943a0ffe28e8bdfb48fcb67d93978068769806868f694caafe6199ac1329aa9d0eb745d5262331f90de2ab2948ade77d179ed2a5b3d208bca64e19c1bbac89)
(br 177
(pk 7 28 0x167efc6dcea07c3a7e2ccaafdaa099ed0621270129b2c5e3ed666827ac8bd34f69941013f657a3e874543b58f88bc3acb139ee6c41988ccf6a3e2bf558bd05764f2f8279e1ec663cf1012b0197dfba72eda4f6ff8fdee3d8bda9560fd6f86a5c66f98ed0e1d7dbe821597d18dfa0cf7e22b9780d1c0e8fca356fafddda0cf8a3c566a028881f6ca0cf62fef)
(br 115
(pk 0 0 0x0)
(br 185
(br 109
(pk 9 26 0x4dd31a99e69cfb54b9c574afea5178d644d3656b33e3c0bb4a64d2d7219d6028ff1055a6a75b1a79ebf1a9dbc5f3b729d94cc6b0e27d8eb73acf60998b34af5be62a678cf544e57d1c5b8cd76b9de39f85075e287a7d1efb2e3360c366d52af15fc1caf5d98b317cc86759cd1769a3c53d26f8bc3fa3b0a335916556a38acd59487de78bae1c04e1d89f262deb45c4384fe601387024a412f38d3952af27e0eef0ae459ebf29f3a42087e3d2283bbd7e6209e5254ce817882d228bbbeaccb1e95f6539f21678ce276277accec3b48deaf4cea807f3bb320eb24d7acde270590bed9e2598b34a992c99c5eb1541edda8192f948ad59663dd3e08ad82a6b9e67ebc4fe1bd2545b7ae9683b4c0f7782659076eceed730c3a6a03f655a7c8fb75330d098e8f27da8d72c89f90e8378aecb242cf7cceb5397daa63813cc2cdee44d0cca3d9553b4c9f5f2122e2948907e231f59237e6f257e602d86f72cabe8e55)
(pk 7 30 0xa3ebcbe2b4aafceb3dcd5e226b531d2ab1d90d0e269ec3b4c567776b3c84bebf55bc59d91299f2078ec7dcaf54a0e0b559dc566942abf37b3ad4027063a7ce68134e9c626612f1c3ff597675afe3363e921b54aa1f8d47e14b4d8b1dc63300d1f29a4a39fac936cf2c90ffbef))
(pk 8 32 0x1364dd33269dfd2a4f8fdf33163ccfd7684b9d752213320ea91dafe336997eac568f1ec6486870a96cc4a6573c1cea694862f6a09ef1aef15f93c32c72b9ecb67541a882643438bfce1384ff613bd3ab54de1fa3f1c5b166539ad721c74859e54d5b8d2a0b73f1eb9def7f05982df3a5e6e7274a9ce5d2cab6fb0a27d7e25c7a55459d4fec755bef5e0337f8f69479b54862d9f9ff378d67cbf32c31b93eab1256c9f1d6790b0c6ec449947ec7f1056fbf126e5936ad364f1b82c843f0c8ac74f4df06551a8d4320c955b2576bd0f52d37cc2f598dde2ef1a9f826757da64d28a8f42f0ecf7478e997553d9671aa1679e8877e17acc6a06990bc9c49bc3b573ab684e0e9662778867651b93c84f4ea9b6215179bcdb47)))))
(br 173
(br 87
(pk 1 0 0xa3)
(br 102
(pk 7 30 0x5572b4a3d2a2b1fa7c32fb16447118977d9e0bacc9ca8c87536a8086ca59d432453beeaa22305c36a365b546e53f38472494b3d211b82e1567b547e751186ddf4faced4af1a93a6c353671d478ad471f9d536272bea5b40b87664d9d94ea9b13db905f6de4fd39ec9e5d)
(pk 9 30 0x3d8425d63896ab4a80c9efaa371ad966fa8176244deb0f6c68e737cd557180987461fd392a3ac75b38e0ecb12acb6a097966b65313d818d56c6baa94ee66cc081e165f7c73c3bada9c1d83b8ce653fcd7f210b122d9e251dec857f03d14050712de0590a8fddaf69f5b2e93d36efd390808755a166cb2da6594850449893f494621147eb32fbeca79df40f3d41d9e2d85997e62db6893c5745b6f6a832b57efaf798456bc449b5d47351d316e7d4fbbe837d5b43a427abfbbcea5d190087dad15930e9c75b7138cdc6b61b4f96e593aa9d110d93c4f1405a5049c9676bd06cf7d5466ffb3498a9823f7deb7039319ec99e0efb3be1677c38545b3bbdcf3b69afbf4aece093dc51019dffb59213abce2cb57d658d73c7b812a475e269d9c36350eb6748a9de2334d93d9e5d8277c7d12f10f9c5c3f61d65b67519d6dc35596953b3c3ad9de21b370f71d3d90a1c17f51523cf524c677a3a3cbec732e44af2ce598951add062b019e8273c42f60921f17d47da727e519601fcb144e953676a25465786cf044b4d321bd21ef4d39df7a455b8e9160c9e3ee78d2faea77fea5d53d5)))
(pk 0 0 0x0)))),
(br 154
(br 153
(br 130
(br 167
(pk 8 25 0x11f363d2d4d4f816ea67be814750a8ea16373d8b53eed3b23c66634795321dd9f7fa4d322ddb209dc2e1690e74199f31c96c59519a53b24aa4fa7a7515e1d99e79bef324c83af96a1f1f28074972a73195282a5194ed88e64b195cb8582e497770b6ee3be56b8fa752e4e677cf3d7ee3db8b0d3205556afc4fda96113299bb5073e9d4167fe394c9ec1bdd3b68c7d76e15eb1f97fe740b0cbc546f586d882a7885ac6ed1b8750733ea41a99249d8af76aacfd7fc16993eb5c8209ed82e7a84214b551df0de8cc6ee99d9c5cc4961a8858eef63f5330eb94df8a9d0c834134fe83bb59627d699d1dc2edda7)
(pk 9 28 0x1f90eb29926a8dcc4e51a10fe4f3e5142a377b5d98e69c7bd134148bdd1bfb49b520dca3dab41dbe8c6c1741c4b54aacbb72e27eca0de9d29ae2782a082d7a3f89e3a558b5947645e99949e7aab423dfee3ca0c0ab3135ecf8c88e49be275bb4dedd312cd569fca2d3740aed0727e8c2c28c4f598f7698808968aa9ca7cb4d0443eab1e683b3a59e78b2bb675cbbb41320e8d3eee3d8165b7f80a17687c41ab2c765202acc14c1b3c23def2b7bb53e1fbd05caf7ad07a3878cd95de761903bfe6f8f3b8b43f834b6109fddb748f8735d8516e8865074fbe85a01795fb1ebf82644d465dbac99e5d9d2ff62ab1963e08fd1ee5aa9974c7ebb8eeaa831810fc179e83ba8edd9418769c8a375e9685ab2579eecf58d36f10d945972612f8d5251ca3e2fa5151c788bbfc7add9f0dc77bfc1471a7d0c9f2d37a8e680a9bcb9cb9f52675aaacf54b3a02a775db))
(br 116
(br 110
(pk 7 23 0x367751bc533a9c1bca7b8169ecf2950651c394642884e68703e4a9a521a20d90a7a0e6839bcd1acc4f0f3554251a718c551cdc366e734d70b914d72cc2a8b808b506877acda598f81619a1273b45ff9486996adb410126f8f1879a90dafea38cdaa836783dec6cbc6160bbd7260d81b07e8c16f47fe28dca3652275299a4dd951d26836f)
(pk 9 33 0x846f13c2de40f8d7cd0578d1d0a9e59b5e7b85207c7f94a3f5fef4cb884f4372140b86554791b81f32ec3a302c3c457b1f10f28e6ae5e46bbd2685a3ec358ccbe7104337c4f17a15453c6c6b97fd1fd9986424e4de3040e1da1615e4c079ab18554edb7fe8c6c0ce8d09cc6edb011faff453d5b1e47a9a86a40cea53fb5bb21b8fd85652db010d829b31f7fcae0a669673630e8d3537cb84da1790b68d1416d3f653386cde1ef7f90a59b9751c2a8a374d7a02b899e372a758c4f763b68d0f1ccee4c16de5b674a027a37a34dc1933a69e3263f539aebb5902b2dcd21eaa6bb0e0b6c430207cf928d7c870b1e6e47393267591e3465a95674b5ff21bd69b1fec71fbb4c5ba52a9d611014fe1941d2a2b2fb5a3e41f05855cbbd58cdba7a20dc82f13187d1aec7e022d1396c6b3465f10a416d136a3e27aabd3973ca4c16b9297bb9b26bc54e3b13ac714c0772f7f86e63e180a096d7f89d14b3e33c49b7a846ce53572e2d1390937875226b2b388b70a5b6fcf16d462b01639dd00e09993a0785cf105bf1654336215469371ac66fd5))
(br 95
(br 192
(pk 6 28 0x43ca3f1e6d6a0e9922c76e33b813a54a80547590b32abe4a938bf7fa8d9e531ddd4bfdf49aa38fc26355af0e21d2ad72db4a3d43e3a9deb)
(br 48
(pk 8 23 0x23d7de24f3ecac6e8a2fa1058742dc5d95ea9c148ca8e1f8ac2b7a1717de25a45c9be2d29265feb3db0f236a39d85afa0dea8592fa8b389973b9f50b54caa52d826315fe8a9322ff63635511499e57faf8acfa078e885f6594f13c84b67332e078dd14f20c8ee19e2788e9e42c1d8702e15b546f2c9a47a7f03c84b6ca1966303e25a01e7d473eb643f82de2f50c9f0b4759493c7dcb6731baed9647bd34ae5d471d9e4fade18b8d1eed9abf93dfb82cfa6f19a8e5f53)
(pk 9 27 0x11e0b0771c3c8d8fade63d1d6cc7d68841676658382902f59885a795febe2486f8fcb215db3c04963781e9fddcc772eeda70b7867e478c85fb92940fa97951eb6f010a4ac7ac767d6fb9f2a716c3b4c7fb1c0f89629bb91e6195bd0ad4a5c8cbec84bfd7c2e08f5b436d8ac66fa16d65e5269a7ad681ef589ecc6f59f29503d4d9fe247947b921c3d8761e5679dc2c6ab6c39c6cd5d694b9589b0e0ce1fc5eb3b9a53116f2dfe15ae42e7ac3b4e15ca8ca8f2b078b91b1936d347e8f07ef30679f97f8151cf9ca07a0897e29fdda0997207a2cedce26a9d82c3ff1ca822d1d5e24b3c40aec12f38b110da58f41c339d347209a0ec73a1947499eaffca47af94be6312f6c618cf6c5fed4fe078ff5a3c76c9e639cecbeee2fca80b3d14988f57c3a0f9945b5f3ca553fbc5bc431d57da6950b83ac3a72090e5aa77693c76623ff587d868738def4849e7d8fbc772d31ee59e40d87187726fca38987fe21d0b328877f93c1f2b9b)))
(br 88
(br 70
(pk 6 35 0xf261d4f1ae2a3852594d7ee8a874ceb91650be9249eaabce1fdff368b2b61670d45a502659f582e21623edd82ca3bab2c0a0dea89ef40b4d3ab78923dc3fb)
(pk 9 28 0x1520baff55809a52fe1605e8e59c9f6209b2cea595da8c1a1446de8846b56623d5183f8603ea3024fe587a591dd2f33a01c42920ef439c32cd769f6a8bf2a694937232bd8ab6218ce40bb17fdb6435b34aa9716b882dacdcf5153b1dad03dc5a674d2cd72355f03e0b92432a96593c56050591ea6f20b2facb4d27cfa0f9cdfb99e7fbec8500e4d5c9f53ee3211fb4eac3fd86b9795b31c03569e53ca4a35c9d4160a6168752c73d55e038b6c76a82d341a04cb6fafb216f124a3a9fac358a0bb64e3435fe2b6e97d79aeddb52c74aa1c303b8cdb7599aff7ccc5a2ecafed523d6405d8e67ba4fdd8d887099688a86c759be81321886d5af16aec76bfc437a63accdc7fcb37d69443198118f1e7e04c874702d7d6eaf8be054e168c802f54a51b4a0640de619c3b4c7f560d4264343befacd9166d66816532da69eb78f38dcb35fe45dbd8eca5474a95ef58b4438f2acb6ca576be13e28d8de59aa66bd1eac90b11a68f3351dc6bb4d23cb60a5482f8ea30b90bc78868ea717c648f491aa78ad0e0b5937bca07))
(br 74
(pk 9 32 0x5f013af3191e02ab3caa7741bd50751602acc8f7e91fcb9568699036a9dd0cdbc260163d068ea7331b7654a5ca3414d53b78b5cbed855e16f32556cfbd3439cb9f8ec2e2d934061cbe2d3c8be330f334765b5676d48df4e54b0a7e22ede798f3cc3e4be7917ee63c7b0e4ccaaac663ff128ec2aadb33f476758b52ae5d04f2331fe749a8211ef96ac769b3b33969505c0f4fe19638b546ce579aada7ba3b6a508fb6a3f7e91ef165c990692c14dabf6ff06bb35f8abb26bc40f41da63f6e896c7518b73c8f1a92b1e36a917fc5e46ec78a6d556838652a3f19a8ea378b1e4ccf78a943ef2f31958561955c383c90eafc41a2d32edd301c6d14b6bb23df2788a4f10b8fd4719b1da60fe6a323c8b41b862b5901d5f698adbc6ecb32740f43b8b5db6515e25b21678ff2781f3ccd86a55933b37fd2abb9abfc6b3682759563e5aa0b3a57a2f68865abedf705d3f81e8733e0e559fa994ae3867b53f6aa9972e99c173ad768f2ad6c0f63b7dfc4e5d04fd0c9f88782560ae3f4c2b69998d68ef4473ae74998f9d22a783456760350eb18d0704db33e53788ac2bbfcb221c7a659d3ac763351c0b1)
(pk 7 26 0x7b8bee7e8cdb28a6f4d02964ea950fe3c53eec4f0b34b22c6a815c659b18ceafb31011f68e4f9f4ccd5431fa4d15039aa27a4d03e58ea05420132c3a3299bdb18c45e2fb817a390dd281da3a2a69be023b2ff90c6f7d9fa9a755fd470cdf53c7a0571aed157f1b8b72f0a51cead9e789ef23de5c438fb8f1b4ad2eb1874becb2487f5c82eab5484c8701314116a547f9d))))))
(br 157
(br 116
(br 110
(pk 9 29 0x8a374f89fc2add1f27d08dc1fd55510b13b79369caaf1658c853e275737ca3c62ba7c6e273b9e4846f2b8967137dc681c7ff2a9dc67941a7e1c5544e3ba137d3e165541f71683817c657159c4c2e13e0fd4b99552b8dd0fb22115c9d16670aed50e07ce6ca45ab88e35fb2884b668f799f6466d27195d6fff4996e2bb56c8cd26ffb7a0c835980b2b8174485946a256e216fa904acc6fa3a1e2d8a3f70b6c82680752ed5419be9c87bd6b87967953358577852a3a0d666b86f9a8a853c4516b5e7a1fddaef6cbe4a3c03a14fb01dc5892e175532750e09214b8900eee3b61ca2a1d1ce502dbd40b50571439bd41cef905d5592e64ea39a228862e6aced76cd872b8b25cae9f3d5556e45cae6515fac687a29719f2aaf734b0633d10a6f50fe870442c60233504f5ae863e05a3ea39e1ada2b8a1e8a0c67a0f36ed74731f42877fdc587f99c5bd5418d7ef5a390fe5fd105886293725d26214dea874ff109f342d3537d06d2ef4f86f714207c9fb1963570b3cd0b1ac52e24e652b0fde4210b5f33466cf4988537a9942fc4ca210ff615c734aed510b79bd44e8b5518d1caae4b9ab33b3c4f9303eee4d32938991)
(br 130
(br 113
(pk 8 30 0x12d55cad7b3894a69630a9ed79e8fe8722cb3a8f88f5bd4f10c622cfa68d7a23fc18db2de12c1de53e4f443ad64b6d80e4fc887f3668f8b0b7117ddeffb540425cee458f7cb3393e3ee9b4385c7a0f95cd515047f8a1e6fd564a7db8f544043fadd33acc48a793943915e8f6144ec07272152fd554e916b73c6880a67c310c7c27eadd935c4c37cdb193533a28def47b6e35c544e7ba3e576caed86b64da7)
(pk 9 32 0x1aaf3bd603d55263dc6bf2ede65c7cd10ca1ffc53e1c6fbb1edb95c3dd08ef8c6f28b643fa7aeccbadea44fbcf55519a1ddaf223d1269ecbe2c2809e3c6153dd92e328ed456fe27742575da687fb88d9aac7c7a4f5171a6d356ee609f22e2d77aa4e43c6b9e9ee789ee875443222fb2aedc64ea928ade695e670d77ae2621831bde36309ebe4fe5b92dc9efdcd2d1f399970aaecae245afc671ccef5a8558c76274d94523728384f7a272bb79ab0627cd5b0ff1167d3d66138b69f9e10a4f96d3383ff2e8f907a2de878de044f6a2d93c25d073988543d33a3e65dae0f91e27f2976b671309758c6e3b8ed0f889f52272cd34de5767858775f789739e5d9bccb9be59a295d6f345cf7a0a1c4b3ba9703fd632e42170d7aaa1c51a5d6d763f73bb95c4cb8b6ef429726f21435cf07c575baee4435d074d58c1ceed39d129679c0fbbcf87dd9eb7217a27d76db6977bb405356ce26b89973bb28ff2158c2c4843c2d9faa93fb264e89e7dd44249fbb13edcca25c2d3bb740595ad5bc390f99caa9390f5b7a5706fbdcb06a1478bbb8cae272da390b389ae56304d36f5e180b6189a7))
(br 121
(pk 6 31 0x3c429479a93f471fb67544ff8d11ecce518787f32e5db9a9cf767a78d7a913e289f863b41a6966c282e6f1e8947caee3)
(br 94
(pk 9 35 0xd69b8a3b5ab89badd33aee85399a59949cf384b815aedd4136667278d77dc1ec971f2e94be2792d76b741d44561bbb9e21ce4daff29c4de813ed525eaa777cb650747212e1fcaee313f1651cd5da3b15b8b34b37ce62778d8c4f01ed6cfa1e5785f8bb28b5a44b6b51cf8b8c5f6a78d12b8ad63138e6774b8497017a0547205c4b04c4b89dc6571d8ac3bb1c03873716f4e26b189c3fb274a20df0dcb9a88ad6a4c9dbf34b37d7109ed9aa86edea20ba0e7135b90f99d76f44e2aad79b3ee13a8c880f33b04c92e7ca44afa5d7ed70289d3ed94dad8312da979f5b99747c9c84bd16e6ce6c070fe65bb00acf82bd0fedee350a3b2b89c57b1a44ff0caf7c523060af055faf3768b57673389855e8f66758cb67b8ec6bb7a47544db28ad077ab1b8daaa2570b07e6e21b668fb537c4ebb4ce7b9b6d94f3ceae13eaa163293c16d7159a55d945fa82c9484580ed33612ed54b8cb6b741b979a1dfce30cddc6ed327c46baddfae227245e21678abc273fdb27330d3c62c39b41a7de45fa3e5750b865b39b01dc63b13ac6914dcf)
(pk 9 38 0x78d8d174ce3fd94b0c73548524330f8db2e5c0bf10fe09a26f56b6fd0e6bbf747caf16a1e9f02c820baa96e6de75c89e4ed530cf3b25e8e8f053dd116145677f120d4aecdb1bf6997567d799cc6bdb9e27343d0761afd36b68a6be670aaf8be4be2b0bfaab6df22b2ff161fd07a2274f135552db0a9e27ddb544f694cfbcc0f9fec07144a3dad547272735b8ddaf5d887cb6274ce8acf598551f30c48a937e5c2d8cb0e4c628e7ea3c66a1141d89eec294be715baecb75b9f13a789f79b01dcb9c4d33a3fb23ba7c2c2aaffa8e8b3ec2a7a894a67de64f90a61668f7275bb01c4f4d47c4e7378ad8a2b61ce1beb42799c16de13dadaaaa5badb139b25bbf294e5e9d22d0735aee1528db8ef0e0b22cce8f9c4c245686f42ed3e6c8857cf555cb87f5ca8a1cd778bf747ce6332bd42a1e9b71a2a453ef3bc8f60c17)))))
(br 130
(br 176
(br 213
(pk 8 26 0x91deecc4428146e66ef03e75a8edb0ce3c4b1ab17a2bd391b635d28f779891625a2bd4729baa843aabb0906a29bf2c7735508268f472dd5dbbcc43325a2a793e8f15ec5de9b8788577c672e62d52bd26bb357742c936ea2a3e62e5d7612e3cf2ac8bf78e8ee7ebbd9e83826e3211a8922db65bc7227dfb1e7892d7734056dbbcc537d6696a8100a69dcc51e516ab502896dd3b083a7b55ea44b60b39aa5de3d0d47d76692182daf45c09ab3635cf4d719382954916432ccfd26f2e62bb2d0966e8eb13dedb219a9b734bb2d7d)
(pk 9 24 0x8f1aabd0433ab0127cebde4f85c05dfb34ab311278e39c8f3dc9027bd47f58d5477d0263aa894778ddf78cc2befe2a11826dc1cf1622d1422047577085f2cbd6cd8a3874ea8f4f65bd63b555630fe271e2f5ba026a57555b29a3b3b89cea8415d4d40586f13e56365a67416b4754278e713987f17a8587545f335d735233c4bc40598de70633c6acd706989a671effc4e4f3ea8e3d5582a0d0c373e87d8b9d61b675069f7532ea953af0486aed04ef415daa5b2832790e499556660523c6a0d4122fde22e3dab3e47c3c8f75b3ac915f4713c9de886757fc899ded5b68f6a96db93e017a4f00d5875220b775f4a977e497f05026a5deee10bb999b706693ea8e1641c0476ca44d73896dd0d8b4efaa3bd723a576d82c764d07ceb3dcc41ff28971e4d5d9dd56837503e688cc6c4e72f961ba7bd07382adb4936c0a842dc35ca45c60b2dcdf7576d98a3d9ec3120a9ddb60b7533df40547ea8d505a3b50eee9435e7d0f27d3d637ad723b4db7a84b7d48a671d2affaa5c8fe249e8748533a0c17752ac84147b8635c7dd25c05f551ea93b95e573c8dcfa1d6527b0cea69637aa8e799ec4ffcd0bf15b))
(br 174
(pk 9 25 0x3b8af06f473376a0db347eaa68eb2d04b8116c5b98c079e8cd1ca1d890ea380829f4d504a118e784f399ea0b22d1e870fef51f04811aa7ae61fd0e5283c5a47bbc5afa1fd852bd6ef506e32796d11472a140b2d10bea6caf8609fc345a3de8290beeef9459c8f42022cee793c1fc14ecbb21c164975b94aab1e7865b278741dc7ea89f9e72e9254bbba8f925b5a19d83aa4175478ef52b1877d59b357d627a6cef266abe8eac4d5123bcd122b64f49ffc75e5c755735473b918c89dc750b3d16945f73c45dfa774394a54f4b0974bb663ab17fc8bea87bea9e676049777778968f5143cfadd34b6caf5fba44ea0a16849e936ad98dde8f316182cee3ad41fce6a2b96195616422bdcbbf412d6bb9b70639ab9cb8fd9a5a4d931a547809d83fde8eddf761dfad366797f6785b0c3a2d47c3fbe99ebb4f268f5166f05c9)
(pk 9 28 0x5e97371604f68173f8f304c9eee3d3f77993564dd1c12a2d439b522c9a258450e0227472db4de71328b3090b7d0736a3577a94feea195d5449f12167a55541a07a9d3e455875e9f4ae3d73719d51609e18dd0bfdc01ab02cea4fdba713e75096783c7dca561131343874b67788b25a976fb94a3361131ce2650b338b505c1364c7994ee5db791e9e0b559360b6baa2c63ca3e48babdaf5da9d0e7ff0c799890dde2582e653f47e71648cf7fc2d72d53e76c53bb810d70bddb883a0a1a8176b93dc5e943b08806a413086a76c45e713e46bbbd4e0f51d1e14a974971e8d50cd9f781eed549bc0ba72844edce2359b3bdd5855ba1d1fad26e7a39779d63f478cd0ec32e5087dde8f70882c0b5297f1488e46e1e619cc2676a6a8e8e500ea747a7fd26b8eacf76814cf827690ea8fad2a9ceb5d91756213d03940f6b5eb3d4a743ea15fdbaff93c0f107dbcf10d8a1eef3caecae7e9d6ee051d6dbd510cb466d90a54747c8805ba8ab6baabbca74b351219b3c1abbc226943747817ac7b95d739f52675aee8e3cc8676b132829cb9685eb960eef166eec93b)))
(br 109
(br 115
(pk 8 27 0x2a74db6f18f5f8af94b7f9b3c3a9aa7674de155ceab41dde71996fd225f4fb3af5bbcd7219529f48ed8d2aecdff32a6bee2da6dcfa4d2db773496e86c304cd29faab444296dae7c90acf2771daaddeca7e3ac7e5f6d8adf32bc1976dba393e127ce42ae3f378deee5fedc21d4ed8df45cf6ab5192be54ed9bc899be77c19e59d3ad4ea39e6674bf693b9fa62cd2a2eed6a67adcb6ae356f8afff2476cce508d3a91d27cdba5dd60edce478a46bde77de616f3c3ae963cd92b9ceb6d9089c2669077088ec136997d7e14ba5bbc54576979dd)
(br 178
(br 110
(pk 7 22 0x2686dcd636580fc89bf3cb759c18dfbbc46ed533ce6f50633c5707edc9c9aa509ceccf5ba17d9ff4d6aa4dba42f3a898559cf267bdc7bc8450605e7c4fecf25c8ac967db9b378b898e78722ce9c2ce317e68bcc1fb77eeed1dbc5f60888a7961ca0c86b70b3f5965b83e7d8d996130857a2102d67731cc17aa5702c6b150476912fb74b70447b1e576205b2dbaded7)
(pk 9 24 0x6b86fecde2fadb54132bbf724ba44f3dc9a58ed1455a4decc670384dcb9a724a142a365cebca39a552cbb8a69bcc4cfe73cf729178bc9e8c969579bb4621b6a8a2dbc593a5af3d1e68e04caea252d15af316978672ed33452b75b35bb3915e852d8ef476bc1b6ebc8ae73e5cf42750a792dbdc2de99a8a8684a1479f97cb0d7e5e7cde273cf6e34ab68a1634fd9e5ae35cff61adb5e21417489bc3609a895daabb1175482f128f86b71afbab6e2cd3f6663912f37d9672710d853c8ed15cb858769137b0c4ed782df6c5080ba52e077a9f37107b46addbf80989e31e44cf38a414e5255938d5ea45de417cc63227e8f3a39a66992b71b6f97251d56f12ef2509e2f4bee33782c57062ce7a09a670d831b5a91444e62b2baec1f1e43dd3505146c7c9edb8133d43e41fbcda8e7cb94a5b17cd4dc827b471eaeca53bbb4057996d471b9fe1c4ee7c4098dd4296c7307cc44ebb6bcf51e1bd1c92f86559e586bb78859566df8a9d35bace8d6a51e64bc6dd72d29e3226e83778b4a5fa916de3228a9a529b31b5cb54dfa407dc7079e55bbc5f37538d6a412ea72df6934b773b951d07eb))
(br 97
(pk 9 24 0xd9becd73b96d7222ed8fb39dc4cb7a575c96e7c7625a1b28cb7bcb8dd9f6f8ee7365138f322cb6099e276b9833970ec3cee3079221a7eac275b96d761fbb67c2c317ad0552fd00bc50c0e556c9227de47b79b6b9c5682cb2272e4348aacdedb4101315f0d2d4bb44b210b69f736781114c2cbfc8e5366be2ffaced771a7b6774317c4a47eada22cf3bbc609b7922ff78f544ac9124416e35b0db2777495533ffe57cad202ef47bc49239b5d4c3aa214dae03f67a5e69fed06d45a404f4acfff9cfb0696ea61d870eee625a4b8e639e78ac3ab93d44903c7f873537dbd510e90b3cb72b2ddff24b3d44df72e570e83e271ae7349714c560f5db5107deb7de14cfb90cfcb3983ef3bec4b439089e46e26cd9257379244b139e8c6dda57c493feb77a915c95dcba2ad87fae485cba1c490d0356cec24a8a3dbac39532ceb91390b2cdd37f972d85b5)
(br 88
(pk 8 23 0xcf03d557fdaa8e494fa2db86b6e85761adbab8c357f38a55bea8aef3d1418567729986a372e2dc6ab65a44af0e10ee8fba0d0749c69151618598631186361cef2757130f8b7ee91045beff6379890f1edd23f6d5647d3b663ff6ebe6cf49ad2fd1d23f30927dc09bef9e3b7ee599cd4572d5374ce493ce1abb454fb293ff0652ff661b790796575b328be4976ae3194ce265b1fe07c05564365986ff855d2c86035505bd)
(pk 9 30 0x71ad9aeab41a29bd72bb1a8ee1dcded4dda6ed5d9be73488ad09733e6bdcb98bfe7b90d3ee38f10c1835e2b285835339bc7fa99d8655372e835d96cec39cf86a486ebe02c969b55da3f1596658d92de8f5d8348aa679e7cec0f92307960096d73b24beef69bb48616b7049cb2985b29b186f0b7710b9ae40f836aa2d924d42a0b0572c863eee2d9488b86d55e95506a89ae186b96d0b8d22e2c0fb25c490d61ae207885bd72ae1073f170de833b0b5e657214a235650973e53392429a1779f24581f56c39338dc8860cab6f543a7c21d0bc0e761bbd267214e622a9adc434506b8ae598c42936361f8883c3718df5565ae4162db2d244953124dde2e2fec9105f6d84b8ad850b9f229ba995d762bb782fa9bc4ae07a2a89db6d77557d8ee35fb03de7b961fac3a378b6a159d285f9a8858e3370ddcd2408a0caeb903f3cfb2edeaf3310db839f6eadd76c96935788f54e2e8a5c973cba0d0976531b8fbaf321458fefd630a855c3acf1b)))))
(br 95
(br 207
(pk 8 22 0x9a9b7244dad0976352e158ea1c41a743459858872c9e49fb36c165f5316c3f7729927967e94a8721f29d05887c2e72e2b2de68b7e2f47acf2dbec9cf13e82ee5d7e4f71ae4b6d2c37923c2b62758fcf121d4ca552e91272ff875e72defe273ff376c7bf320f198b0ac75c1ef3ef3c63cb8d99e29b3cee19dca2221f2df89de5620dc42e2db2de8f797c900b279111fd4d3e2ddc4d05eae7c5cba1cfd012d96f47ab)
(pk 9 26 0x1de77e98b4098148896ab117ca5b2f5f172e18bac799fabb3e8cbdf267ad531604c096e3d4e5d813fb3a9eaacfd29405aa62c4b0adfc2b19aac1335645a51dac5cbafe6945aa7770b57e5eae5d7f12da6ab3ba9e0e17e1bbfc793fe278a01da518fcd9d009c5e3c5a6604cfc8fe372fb62dc2bce204bc5dc68e47476f11293e9e4fd8f4982e770167556478ec045aab7899afb485ffee3c5fa5ddf923d4d67b54c587dccd76ef3ac5a9fc04d2aade2911db247ed25f3ac1104665f2f33cd89e3b6d5499a55fdcba9da6e71b6ab934136d8b48fabef17195c3b4736c576352ec9f13b608173f8fd4712c0d5f695f9e2f90342e15c881e5b83e4d3c9393c0b769e44e9b7238f25a416a3d58b92b0acc9b9f13edf2079a754f1db163ed2fd2e7d86e78d2e9ca3a6ad856823f10475274772eebeb))
(br 107
(pk 5 14 0x37644bebf16b6c1d6f47893331b0742e29ec89edc84fd01)
(br 88
(pk 9 27 0x3524b25db378c361ae7bf7652fa4f58d4ce675366e4b6155d8eef2c924a11dd9f8630dde7c9b5d9f5bc662e31e2d1fb6d470aea69f6ab1ae5965b19a2b133dda6f31a215681d6e0b96cde841453058c6dd362b5caaabb02a9da7d65b8eb347d530d26c089e28cd5582d4cab7d4d96e1c6a5fc1b2df0da8fbde5b1266c5b149bd76a38cc27f623de4b3808ac9a9167b51afd87579bb1ad316b564899815a5a530cdfad6cfd831a3e8a65d7135a9e531d41f1fe079f75517eac4f13edf8c66b61cd9cf17c1b44339b14c2c0597c0dd99eb602e8cd7a0689e493555d4aaacb67b8c76732e49ed33499d5cb742a38520b8aaa6fdc88f6282cf258c7bc54d06b2c2be2c7f96e08831a4228f881e8922555236e84207e307c9a923668667008cd1b1039cc9ff65b9f68e7da1de96e439ea6081d3d0f560b29a676c93e36573c85251696d9ac8a3efb0514bfd8679eb62790892f47f81f058ccf2b99b43)
(br 89
(pk 6 19 0x667ebd2bbc515eb1dac6a157ecb416ca8e791d5f604f5e9f03abf81f12cb3b75959eed8f790fe0a4cfb15be9e28fa3db9cbb65de8ba0bb522cf9ac969)
(br 119
(pk 5 16 0xb579eeb6c3f7ebfe49788dd5fcf127649b04431441d7c34cb2b1255d0e79)
(br 81
(br 113
(pk 6 16 0x16ca3c3d14219b0b1deaf45d477a45c2817631d54734a761e8dd474122c76c4a73e7d945e7d67b050aaa8e2ffaf315a28dd8ac6bf1085816761ddb6c4768f554d298b2d82d5e86c9)
(br 193
(pk 8 26 0x5113c1179c9ea288834a50d8dd53ed430350ec35c9ae4f2b2e73f13d09bc42173ecf2899ea60df75738f76da11415fd6305a233e32d563d6f536844d28de294a555bab1a8b3c35a89f0b792675706fcfafeaf1be2b06b01d4b838af32b93dc0ecf5fda86d05d45317da8e81a35abfed2fa3cca12fe2615bd4c6aae3cba875b31f2225ce2cfb63d6aed1b8112dbb8347b9e6557455126c75eba38de2ae893e9299d960b53145aada8e9b1ae78f7ce1b3c95d636cffcf59eb9f2d99848bbcd22cea3bb79e7d93ff4726ccc9b9e16fc5e8f523949e4f97c6639bd421ffa5dee182d9a59c25b5adfba37c6bde489bc6ba19f1993d86362bc756ea0925b66966866eb3d27959349ff38ad9e4ddd169d4eb5e64def34a1da9fb)
(pk 8 23 0x3b8ee8443af679bc92a63379c775707f1d5c89e51d0a683bb2678ad242b0ba1c42a501f5322c9b3eea35c5349280e3a39a15cd10aceaa39f5863328b7ae434b61b2197dbacf9a35c749fd7855fbbb4e63ee1835ddd1e3eea2cf0399161ec8b6ff998cf0d19c1c331aed64c6516a3ce6bf6844849b1f1bb5703bce82d7b78ea3ea1298cf8b0cd3c3657d3f8f541d959e2ba919a4d247d41a3fd8b642458ed05dacb451986ccf9abf3c82eabc9)))
(pk 9 25 0xbe29925112796cbf051ffcf43a0e1b1594a6585bd3b5e2d2b50a41a5f7fd9f345aef76a285226dfa9d12d15223bdd2283fcd056bcddd36748aeb3c4fc872bb659e915c95bf43e57d563f01788ac2b531adce7a3e6fe3a4505dfa8bafd79b3a1d4578b3da80b4c9f8f3b5d6294fd5f239d96bf5ccd15c2c7aeb22c05a64d2fc79607cfbf81b7ac305b649f376bc8b3ad14145f839e27e02a1df665bd6795a193e6784b14efc37ba7bb56987cb5ed3c4fc3f099d68f41c3a6632b42298a7ba0b438adda6f1fbc92235218a59f57838889dce078f6a414b799e84bcf742bed2fe148ac14bcd1610ded7dc6e8ac8b9a6f9bf290873f176c4f82c8511db1f28e743a7f41d4e8fd2209aadeb1d9e5df4710e56298a4bfed8359e051f9a7471163a5f8aca6ab06c893ebf041bde90aadff2cf3e1d678fb5f15bb504530b6dfad144b33))))))))))
(br 161
(br 156
(br 167
(pk 9 27 0x48859e4f3cae7259dd3c7742a304e84480b3e093d9f7268dfec3f9b1ec24850266e781327f04d0b3c762a1deae51dc777b2d085318f04dbba1aac0f581d4e8fbae716aa7485cb73326a6e4c04a13553f2b4be89a6bb640f8545a138582b6ed53ea4cb712fb51e51ec2ea65e6095ba7c7fa4c663b4304d52cf03eb9dde0b53b44624396b66078fd8f69348ee250c657716e79967dc3d1329ed52871693e08a9828e39d1899886cb26097d2b0498a3c25da4f95596c74ca9ad21d04acb549bf68f198a7269b169f4345312c2ad57dac67d0e8355612a2c2826ef438ed6feb00a059ecd28fbb662aaefaa2743d2bfa3919a6c1acf2c852a3aa4fa8704dde3b23cb708a113bd89e48647225fad95563c8d8f24e3cdb9267dc627d868fb8c566682cfad8a2e773160b8fb894ecc9bb9c6cd11337d33a43c6e27627d1212ce5ddc1a330b24b6cf09e46cc9eacabca218930dce7dd2027171ddecaeab312d5f)
(br 118
(pk 7 24 0x3b96df619bea6866d93f3f54735748c7c23f82618f0fc14d2f212e0d355a6ac513747b4aac2dc73f49ec2f3b1187483e6ad18992f9f74a1e09a3c48b9c71b95d9d04cc419ed969e4fd4155c39858eab35d854da1d6f3f8ec02b15b9e5a4ac31b716848ec9e2b53)
(br 188
(pk 8 25 0x3ed4729b2aa4844e6c968876e2fca6c4537b02bc9aa3606ccd27de5fbac3d9697d9e6f02b55f6ce964948592dc2099cbdce675944984f2fa3f0cd0ecb4c9890cf64243cd01709379718964fa170fc34cafb51c481b9fa1dcebf2f332e03ee72ddb066f282f58a36a96a1ae777b669371998dd60d02849594c16b92ba8daa4e2f313a1a68904cf84bfb14a0ba9d4fed689e645bc37ac794f04be429e5cf26a8c0ba9817477ac240fb3ce327015aa595b22f862fd35b795aa9e3cdcbd82596e726cd88784a695c2a45a1932b38443095fda1f4713d2b0d9d199cba8c25e47b997ad36b9d87e6139f22a1f10adb3eac42d52d21e099a37518b5557d8684fd98969b16a6bee9)
(pk 8 31 0x11e7d5589962ab2ac4bd63ee274d9f74add9d3f41351ceb198bfbcdf6333e96935798ffbc9bb6169d862f2a59b7fc0e4deb73ea7c2972ecebd64f6cbbc4e09b1cd27e18b134705c66512fc98f92d6d98eeb0cc734437c968bf33ad8b81b52d6c6212f09ecdb9332a98673e1524b04b1d23b6cc31d2a66df2e14a4c138eef5587bbccf2bb4f9bc4b2d10becd0b4fa75aaf544c84ed95ceb55f19b35fb2824664b3ac138e638965a092793fddfc3ee936194712a227e389e5a8a05bcbd647be88f7bc23b55c38d37f01f7db5546ce59d499f4d224eb45718cd7c761a3c84e19bdc38359efb498f22479e5c82eb692b))))
(br 93
(br 113
(pk 7 19 0x3a691ee64d556a9d33e619a53cdacbbf5ba6c51d3d464ef4627b3504c76a755addae0e859454c5357208dfec27d3c4eb77afb6bdaa57298d8c63c226a3d28f7cc0fe9ef66bcdcd3847bef3ec9d85038ec853345f8104d84f94dc9)
(br 47
(pk 9 29 0x7aca921516844057ea52272ced5af79da42950a82c5dea09cd7cd9d5ce313300888214b5eff81cb120753aa59671b9a79735c373e27c0c3c8fa086c8883972e0da14aa8b63a53069ae4f7e94361ba728bbce662794d045f0d77852f9b2405b334d26ca1daf6493e693f32ce8cc6e698780e126afd92372496de7619b42affdb8b79f277a28a986d73b258ec3261a53decda5758d3e43c75fba221fee9586b910a4914344e098f6a63dc9d1849b53d9859a1d6c826b953d15bac63b31d0985c2a3cf2890fcf069dca642c29a6afa1879e152ce954ce3fd6c1ad7a2ae2fdce6f386c9f01aaacfcd39bd0dc2c6a619f4561b3c5b571d2aa4e26c395d4c5fd14204a57ffa5cedb8a1514fa34b9d41016b851a82d92a3a949bd4f5e76bda442a1e07ce6b97fcb61b8e8b73e7d14d85ff5ca7d5c29bd55435ae2402376128fb61bb9806086f46d9a3c36ce83a13a5b2b7d5)
(br 91
(pk 8 30 0x4900fcfbbd9e72f36ad35174c8fb8b50e190a8368afde93d722a4a66173d3fbbd9c5ea1e8758ce5e6727ae5ec6907f2c3d9f352b875635cb3d080fb08642c33d78d4f6c91bb97b714c0b29b5c6ebf5b85276e143cc6573bbcef028764890491f4fb66a64fe172f4701b466c1209cf47cda4f0cbe99e7b39ae5af6161586e5cbcca53d9cd9202c30ea1c49084c190a4fbaa32d17a20b2aa3e5ed349e29b5c1af4d23a69b9c72ec4dcd3948f7af0366c9a1314eddaa01312f32d09753a1f08f4c3cbe48ff94c6ec5864ccf13c26fa36c37025e7a53ed728f0ec930f2e3edb817ff00e14c2e789d6807d4c66e5c4f7b1eee58746103bd3ea693449cd1f518f76e4e5f8b52a0b6ca1e3d1d43b661b4983afa0dd1a6adc25a4bfe5c3357c7)
(pk 9 32 0x3484a693ee5c2a6cdcc1f4d8d2bf9ab62dab85bd2fa09870becf366f60fa6c92d4c24f83e9e3e84cc24e42248d707d4cd3f65584335ec7634de624130e9b3c2318718ec8d49cc2276da1c766a7752985ce8bfd28b8ec4e6628bd9bd689f138e1eca7345a7d13b1df6123216cc54a59e277ee9e0d612b82633da90892aaf6ca44fd50a93fb22db664dcde5c5b5db3d46e5c4273122dec87aa55be127dcba69f7666133cdd265751999fe0689ea706eb7ecfb4d51499f50ea71cd6cae1be7a6c2c21cad2857ed709753aacda4fddb0ab9d9234b0be607a153c7984b5de9b294ada1c315297a9a9e27d1873c2377cc5aa5c0f36825886863da3b16b5ea5c1363b085408f5876451cfc986af4f6a33b95d0f63a4d0e8bbbc763d2d6c99825f476896527dd53654612427319a6f3c3b5ed56276751ea7638c7ec139f13df5aac943a4f662fdecaaafd95e8cd9c57380f869cc9bb333fed466cd0a6f9778992d47))))
(br 75
(br 219
(pk 8 22 0x4d33cb2877976bec5b3f1e75e65c981f1341f51530f6b60ad50f665b0bb6687ed43f276bd119f6203867ff0ab65cba4de86c9fad9e584bce7d116bdf43bc66fb9e59c1a13bd4f814872aa7a9e42f667dc8f3cb927aa31fb9b0e6a67a249a1cc82f6f28f2790db3616a029b62724db9f2890edbc733c82d44917c263facfc7e9af68f484d5564906b2d72ca5fb81f6dbb4f5e13332d864c337dc29e53ef277bf69b6cc50b5e331e4fc0ad52d825ea4c933d4f1eb566c29bd84a7cf4b671fd8f6ed6cc86d462a27955826fb64b4ca60a7fe4c9fd7cd288f4483e18a9b5434ed27866d53e4d1fbd27e6d4e49ea8b61b84fad7)
(br 228
(br 171
(pk 8 30 0x45cd98d7bd874c8fbac66bf2f1ca2769b0fedc934d4314de4cb5713e92246981eb18c43e5f7b8427e39876e10c39d7caeb8939cb8f53d86795b13ff726935e96dfba3eb19b2d29f76938f64c24ae9b7b14fad36e1cb6e64caf39a7d24925c8b0931398ee1cbe278c9c4d630ce9da4cf5712c734ded0f69e5343eb456499e424793f1f769823ea6bb7081313f0ea74fd30fb6e7372ed2129a74a53fb06f164faecca877affb9771924ae49fd98434b253349e890f69e7621dede409beb5c5bd0a3f02aed465b26ab9470f33c1b361fbe83e02476be06cd62331f73ea9c7b0902e56ab5)
(pk 9 30 0xa73ef2a659d3ac13439a4fd9269ab34c11d8c4ac4d5f04c9b94ce9d89b962e7d53a7f2af5a17e9d7aca54c9fa8209b5a7b2590e7ed41269274d93e4f8a0ac98fb89efa0905da87d31cba6093eab825aa763e48bb6d7f69b1410973f4bfc982627cf6e968ac5aadcfaf9cded0956ba59d4c98b04c4b5fc0e30e32f498512be4fe57cdaf349b9f68b63081e2cd9db2643bc8bd5e835173e4f6cf2da1da11278be0e45fbfbed460bb5ec526057cd9209946f3343e43403e078f58be50c8af6c5f27fd27dc2a5dabec4eccad69fa182da7fca7d4cf6beced8713d5c3d5b6589f3cedb71da571c299ed172a6fefb03c17d29909704cc39d21edb31453334aff4e316119222db410f5a7933ec7ccf8293654db759f62a498ccd28b98b7c81e82867dc03933927d9f807286561ea82c7698ae1dcb9e4f580fd20984f568bac63b43c3118d582bb66956f2611534d39f4ab3f6bb3))
(br 210
(pk 8 29 0x249f6cdb26a055bcd44526791da2aeee5ae3ffb2e5b412ae0e6d712b7888261e5bcfa8c6baa1fcf447eddf455d14902b738e53aed2ba69fe84fb04cb712cb3cebc5ccd69c385d890fe577d9f6fa850f8604bb54a5427a4e10db9e4a2f500e499b0141f108872cfb2aa255734cc6f5c67d9ea4a7c7a527366639eaa7f9556583e0e64eea1f71b4e1f64faa62f33d47db31ff5504fd6095100f2f9dc4b1db5c1ff0cdea8f900e25d3673aaae47307c4e877b0f77e8f4fe25aada5eb3eb4e9c9afb6db393e9d6a36a8140f8ab9a5541f4039f5ebd67b5b01e21bba2e6ad2099fc76311dc7873771d92d56a704af8c4cc33932d9b6fad30d3b486056dbbcef330975209900e763f03c3bb93147934f2323bf6e1c77a71178e3dd32be1)
(pk 9 33 0x25e94cb6669ad5f67504660f510f29ad0987112c6cdad1db1a746ce560a9c18c03a18c629f5aabe2fa9cca0e7bda87eee09d8b4fb4eb1b46276f58e5ce6a33b81c8ed88ccf28244ddad369cf18e39458ea34f116b63175854ed2dafd5daa697d31c86099f9a413da1a35198fd05ad699dcfabfef7c86bb0a5bbbbd6bc1432835eb090825dfda6c722fb33118eb4bfa7cd27f69d597f5bd2c91884c527c547bcb8edb2279920af230e93ef1df4139d0dd84f2051daad151733348ec7a9a5974c8bc78c76c09d39a6a669fdf69f33169afcac197d8ed044b639374cfc403c5c5771a7d8e05794104dda3dc2f9bec337d72e75a6848867eee6224b20993db28e5851f723195d7e61a7768aeb6f58ec152be742973a8bee09a03a6cede9669219b935428a512771d94d9d1f73ccf8afb9657f5bd01f6650b1127d349c917de2837d27933048a6ae1d84df474b7b0dca2fb9af41329adcf20a3f6b520263c72eefb645b5aaba943ccb36d08994ec7962682a71895a389f483eb0333122e01c6e62cf29fdeb1d896aba941478650c131ad7afbc718f53a69587))))
(br 66
(br 219
(pk 9 29 0x5abf21519e4428741a49093ebecae7de5843e890b0c505449cb83effb8db239ac8268c95790fd3c3501bf478cc7e2d6c92584855c357a420a5cfd86d89b1858ee13fdbead84e3f09f2c133cb5e930e93cfa3dc22dbda948a5b2b8ae05e5dff7d8766caa80b2c61058a491b30572e2d2ce7342f3b8cf23dd1a4c249bfb3e816ae3d0d6c93c4f3e1279bf34b37db625260d7afce62ca23a3187a223dd7864cf07c7b9c93c0949df93d647a35120487b2c1a7324a80e4c64f0eb6688f18f35235e85b259649e51ecb04c144fd1dda6bd46fcf26b1465bd0753dcb909a9896d9e593c9f8f424d9d78f44f5939c571bfe43cd68c42209513d069ec8506e5f09359f05e12fdb633617d13c8596cf2fd6c1306fc5e13c9b6874468c04a3614fb2e0e93cae099e58628f2fa5a05926f66cbd9bc28cbbf7db971f9d6ffa7d84667910ad9086fd8985963787985240f985e93cd91d1f4347a0d1eadbecb417f09680ac6b96bcaea24f8971a4cf2f6219b3087592e4f389a9d5609b8d633cb64aecb2d82df60ad7)
(br 210
(pk 9 26 0x5df9d842d3b93ed56e12bf13bed8e5102f40593ac8f66c2ada688aefc572734f0becab3f057458416573b826272d4da11b35bbd30a8b535cb6a743a6c272b1eac82dc6570504e129b03ecb6af27d826fe4deb0287fed8ef94576825dccbaa4a2167a2b539e950e45be82d96925d8e8e4134fef59c4d7eb90584b943e19539650e9b15bd80a554fb7ef3aa51743c5a9f4dbeda58f9048267713b52b825ec6a164c9a811725a3f4c9881e76814fe19c20c5a16a25c12025f3e9ed5a9e9d1ec240fbbc12047aeeed138147b9f24bd6937da1e8c7a3d7d2ed2ad92bbce3753a9fcbe7703e7d2d10890970598e098b4c6acaa82bd6a718b55c385b469b1d5be9b17e95872d930f2e2b7da3de81e16d58be0fb8cc376b930e59248aaab081f79ccbaa49c90c7e7371938f5156ca935cdab73e4ab5b43d1448d54280ac9866d26350ebe94424f9a30d)
(pk 9 26 0x2edcb9253e5916834842fdabe6cb12ed2135e5af96396e8a9e67ab85af59f85aeb2df66098123f41696503ecb4f89dabc8f91f39f2615c5af91d0bd55cb7d98f93f139d6fa2289e30fa25cba642c0bf0f16bd5fd8b4c136506ed27e8269f6cb5bf139f4bf698cc5ad26b8256c16ae1149e0d62d9499f45ad432d341591678c218262d416a7e870e25f875eb4397ed5636c8c49cbf0b35cb6e32bb2d6e43bc8260a1f71650eb40f8b5c6d517316c70defed7984b713b16facb0d7c2c70cc3bb5f30699e3a04d674f9a4666ace93f45af72e829b074fc86733165fd9cba7c85ec6a16a0b6486528fcd71cded855b94a71d9d086d98bc50dcfbcf8379f18c5bf3094a4ddb28886ef6c75fb2c851ee6c054506b3c9c965b23f2dadd1f5d939a43f27fb13e9efa0feaa93ed97367aedff16714b6888f77e9b6bd8efbe5de842ae696267ac8dc5bb545d32efd6956ef7d33d25b60d3ad8e8e5a6639f827fb870fddc83da055ecf8c4fa3fc202e7cbd4744d48f4249309bf1380815153e87a3)))
(br 57
(br 210
(pk 8 23 0x2e4bb02cf854ae9304e1ea25bcd37cb79b2e64c4b029477bf61bf19f6923d271e95f60b719aea61e94c9e948865fedf542d1fa134d7d1c64e2985bc94564db47b489d47675147e930aae5c67d6a869c6f6126b2e30b3dbe6079aa0a8789ca3bee6abd28b7552aa9f22a482de96e0b5dae4f6790289dc7345bbd5d89c340b02e59343a8fa7c7efb843d7e954a41a8b9621d245a151da6d727b26ac8fcaecbc27ddb8b2f3cb802e5b0a0d7a8705ae52663eabec13453c964a6517ba3)
(pk 9 36 0xb20ee15ab442a492950e6b81f5b985778c67d4733c9de9854f8dd343a162c809d63f5bb5594262c9da7951f1daa2c84d6f764fc50ff0f4a9e52e88299e9f16d3cf28b464d2dc15a59ef380a7e51372bb5e3b3c8268b961f2a37ad53e868054551b15330aed06874279bc6059a6edff350a57f1b9970fe5dc7c4f85af2ce1d4dbd2493416b662c2ac29763d0558cc58de88359eb91ebe85b31069b4c585577447e373ba2ac805d3c6694f82c2acf45719ea989e2cefa7304c279a6b8e616511dfb0fcc5e7231b247d62c63e14dc2a8a05675776e1fa6b5ebf439cd159d02d4cc5b295c9659ee302bd89b77f314c539a71aca2afe3dcf8cf59bb2894c74537d79a930976497a9f1459f5216fb1eb0868920f8f72ce2edc67abbb4b3b8d6e9b4fbd98414617b149b461ba8de797))
(br 48
(br 192
(pk 8 27 0x5bb52c8fb854aabfe165712a5c351292098c4b43a9310a87837b79a4d0a5e5c4bf77fc122a75955571896f9ca2129a0b0ec449a38cae84579a275e090d0741f1344d59570edd625b31240e2e6b8b388769ad91983596b1d126c387ea2330eb4edd88e70f1a6f319968424537dd2ddad2ffb5ebfcd620b718fea6192ea765a9dba789a59068749ed94562bb16bd025893749976504da60225b645a8a42bf6593caf3e1d825d7aa52e17edc26d2fa1d8c5a54ed51f769d105)
(br 130
(pk 7 19 0x49e437653b47896942214379b02e7c3b9aa105108ed0eaaa9c32920d0d56c763a04ae5af42d906a7d5567537961dd653c1b98ac9991e32999a9da6ba62e314f8696f1f36cdc9f99397f98b6841d3ee45f3a6d7a117d39f12cd4fc36a1de8f7970f589ec21c918db23cc66b62ceeb34cfc4f572d07f0e89ab6160d7d)
(pk 9 29 0x14c536dacb97058d5faed02fec0b9f0f435f32ce6d6bd92f38b284823a769b854ae2fbe85b7f18bc8169e669eb3ac979fbc7e7d530c5bcf18f3761d98a2e0a016fb4334aecb79d140bcbdb87b17057bfb7793326a7c3ba42ede7636e06b8d4cfa0fbb50bfee31f74145cf57639abbec92a729be6870cb4ceb1e63c7edb32dadd20d3cf3e356947908e8866a353f3cfa5f314de5721f95d6c0d7a2be59a4747ad3da06cfcd11ed5a453a5c3afa244d531b69abfca9b47c2a3f1f77a2b9dcdf76532bb9e8b579d54ca776b62e6505d0e43b955ca5f04cf9794fb6cd2f4fb8ca66dfc3efda8472ed95b9f3344286f3eed79d76ce8b5fb85442f40f995cdc4c9f02e6d05852fc7f76bce2d6972e8faecf903e73b197e194fe7cd113ef4765387135e5a4aab53d03ebb438f5cd3e246c9378d4d3f4e27adae44dcd09597b)))
(pk 8 19 0x638763f2fa7e156effbce62c2ae343daaf8b57994ac2a55a4b6c71d27c5a0f86ce2213693ad3e3b4711fbe9c63f33c166cd4da8bcedda6d25a20707c3a1fbe8274f2d82cd43863cd4f0219e9e7d2fe6d10eb2d7726212795d960d4f94c3a87498044f8f46498fc2d7dd502671ea93d0f721ff0f12d52c5c5a227d692bb247e2c89c3a5ba9b2d7ab8c0ebe91187dc98514b7e5fadb2cb71d0b075d633edc9b720f4389)))))))
(br 155
(br 173
(br 167
(pk 8 26 0x78eb416594a8cc0f81489ae704cced1ddc5a789dc0f678b7bd1e09025f82de27725278b4a3b915041ba14fad28f77afe25bc2762604c4333bda37d1d2aef128f028cc045213a0e93a9008b69704afe694bf6f7ade2775492c773e9e817087b84f949848157f049e641c59097743166222aab9cf33d65368f05cf9ff8af5f80e715f01642cf43ae7c4bf9465ab9439dca1157dd9d19b4b799f3617fc53c4259c304bbc6caabc5de8e51e3e654137278c382e1fc51be46075324bc11eeed21674b2824d4393cfc06e70fd348f020a3c5466afe3313b8c9abe0352008cc5abfcf2102a1c26048179abe77a3c138269a94de114535e93564af103d194c5315937b)
(pk 9 28 0x2e2ffe2f6a33c51c4acb584d9a9639a71e76d1c2416fb66a2826ce8cd843614848157ea9e5c208b52a1a8f03d0c11ff61a874b814e5ea5ff3dafc4b27809dcf9f98d3218ccfd35066b81dc363986a63c33838b32591f04045aed30c0bf6ca96e30e1d481534ffaccf68fef005fd7f31f74322f040e546bfa3895e333ed8e4337c2553267d8ab971b1dcff8170e8e1982dd681e56198f6868b29483e37d896120241e9b1c8fc2298ab971f53747f18700a8e4d2d0b44ed93d4d9f5351619ffd9eb9c807bf8ac3305397a96f16c2b2d63e93970fd07e259a1a1dff1c67f1737cd001db31cbcd397127d41ddf73a38bb43fce9135f9e25a45fe68f01014c5e0e4c8347bbccc72f2a433c4cc051712efe4184b5ad9affa4771f71da7470f7974d19a28089c78dcc1973b226be45aa645e1c950154869869e3baffa419bb80b4de3475999))
(br 181
(pk 8 26 0xc3157472560e2e2f8ac7e274d8a5592db204e25dea76ad351e9b4715ff484b870c32ff1ceae59b669a24149f9478ad90ab50a3d5e3828d5a6a4a6936a950ca3e4215419e8acf704cd2ffa5764533d7c0f4786456d2bb5fe976c8cd5219b4a1d7f8e139361c15bcbf47b1c49d5abd350e439f917951593d37e2090fe67e63d0ff65067db52d14747b7b6647d480f4d54a976197c56771356c26d451d4abcdb32df8953f314c6b52f1718cd1f5d84a0e1c4c892a53736e40ef79d557e7b90fe22d34aa6bb79d065b029640fae536c30bbd946bb1be695c84b60b1ea6b64b60a3b67a1d324d8f30da5ecab1fa933daf8961917f9bde12e3c9b52d4ab5d8153547e20b6f49d06458b9f87e8326b52d4de1)
(pk 9 40 0xf5bc4f19a9b2bc3bca9168382d4b81e9fd8e25cc8b3ceb66b181c6dcf5c5cb62993af39534c7245fe60b3bd5ec702852e2655099d7cd1ce5934962557efec3563dfee10f8fe3d4da789f26091d16f2a1a3bd7f4c773b548f229d58c8f43a270fe4f6103d525a1eb777c9f98eef1fa8e0ea01d4b82d27e3f65fd17099343a7a930fe4f67443276104c9a258ea90267621b1c64f1d3ed1ed8e7aa381ec2bb2ee4e1c4593272e3ee8bbe5de64eb4fc49bf326f697f272fe76577d8747945d7603fb4aefb3d0e8a683930af7b4f167653205c9e9bf372f0e4c8f337488b7ccaf0270e1b1e3e5da0589bf254ed87778d2b3cec21fc5ec1706bbc961f7a748f5f8ec7ba5e650724ddc7682d4b82e0545c92e8a9541d0e25a39ce8371e9a864c9deac3e4a5d25d60741c779d03e9a9555817d63b6fccc1f70b96c1a8731352eab4a9387be25a3f066bfbe4d2aac1d4a9e2f7b34d8b677271ec1e3bf7e90b4af3b82c6e9b13a6a8d1ca9d4fe838ef09e27ac1e0b03e25a3df62752e9fd071daaea48f4fe2d1e6bcdeb06b2cf9558c8f276df84dac1)))
(br 163
(br 173
(br 156
(br 182
(pk 7 28 0x2195f35dc0f788b50e8235fedb23713449ef158e9b2ddd4b9cea4e0c6035ee82d9418cc4a442ac9a5b28f19adca6fa3a937edcbfcc7d43936ddcbd5413cd2da098bec66b74f1ee3dc48876e3bacbbd3ece8b4f9be89f2114119a12aa0a09d513caa82b54b2c367b3a2d72e332693a6d0ef64dc98faeb)
(pk 9 27 0x20c5987096a91372e271d645fd9721139ac4054f6a93726226af3e8249c0b5927d064f31c2048691c6dd4cc3cb80bd81d1ca110c841e1f70274398c2e5b6118c38877dc03f960b2c9f5635304bd61ad56aee28f8e8372eef4d9f46612e820dcf13eee332c9168fb3d365372e4293517b3bd364335c7ad8e86694af6111eac51cb54667581ecf22db354a0e91f4273afecf6536a96504b4579ee830407480ec73b678ef582e533adf2287d1cb5a694a5199889f1acd7c955f58a1f0163a4f67e63189933723c4d64fb8f95566c078cdf462a6ee63a2c25c4f7782e5b1994b0e2ce2bee74f937974713ac66625be2152c4127d1f552af4347172ea38c5a518e743f59ebc71aa1c1a62318e27cf78af0159ef3cd7b3be09f65aeed9c1c31d0ee722d44176117ad0ed92696abeece9d68e2330495ed905c8b15e293a96466c49bf310e4c9f056cc472d4ee9943addc6ce9350e0d679ec3b173ac6721328455f75e6c22864c828868b7cc666c9f64fbdcb8319a579d6f98cd0c8b6cf498ecf22ca53e60845cb4c4f909b5532e5c0a127b39782438f95))
(br 174
(pk 9 23 0x1858e9b4798fb32e7ce9d661a915e05de166dca987d936400e7794c12c24f14f6664840af63bd52cf61c7097d18fcb9dcfad33ac053eef0725ce1d5b9de377a6af19f47a25473be1c5486c4a6d1fa64fb1cef84422a1e6874aaca19bee7715ef6259f4cc1b8e226a5665727579d6e8f57dd1c46b66f786d47674eb19c19063e7bca56cc25bed8f0ec205e8ec284b84c99a625a1dde24ebb8eeb64c99a38b1268c7ef52e5bd957dc0f4f9d6695b30b229e5d84c4001dde79c786e3d65c3cdf257abeec2d53e854ef594322a2f1c4665a0667de7c4357855b22cf2e83311df7398e04c763345798bac4d9f122cbe9364f282590815ec2594ad6faca6676dd85aa3bdf234b5254ad8fbbb8fb02aa5de125b6a92e89deceb12a77dc12078f9a905c666212e5b472a2c28743265844b4abeb6643b66ef612d1dc7df2b5)
(br 75
(pk 9 30 0x1890a4fec2483c607c14e7e1c9f4323e6d723a4c8870f347c83cefa71dc0d43d253a2663ecc62d4457b3ecfb5a5922c17213bd8bb8ac0f7ac774fa881ef59f43a6677bd64b615c60dddcc5eb454d9f44e59214cb3c77e303f09de1322e6b05a413a1e9887fb3d3a965c642b703ec2b6644d9f8e21826cf63a674227798fa45409b0b1cb6fba7343ebcdb34390c27ce421c88553899ee63bf184f1719ed5f43a5bf78d608ac9ba6c70a6f41b3e2110bb8a84e3db89cd86cf5390fd89a91e952669322e24a943104c63d529e10c4f190f3421cd7b1534ed462d2574b8417a734713eea5c6533121093acf8b3be6f3964c60c830039260e4d944c5b271aef6532db1c1b527512c4e59087be0c4305652bcf5b138c00e44d267dc71410f7074e4d94fad7de78868e20e482df6cca3859a04c18a857a1c0fa93d68e24b27253a2e1c47aa55798a9774a8f7df0417038cc90f5f7656a223b2fa29)
(br 66
(pk 8 26 0xc9d7702e9cb9fb614779b0ee170d1165a0ec79f6bcc130970685b4e3be793ca11d68a754bb8131f665499f4ea520e418e90ca864c7035167c887ca9036f3d6816a527e994e7d294840f0cb4c9ec7ce232c1d3ae11380a0e03c4d4a6547418d9a94ad110d3e1c2d555114126517c734d4a194a93e970fb834e5d5275874193c5a560927bdb288399c5de1777abd6ee3d454bbeb4a7098b5b30f60ec2f6caa5d2ad4e5c83107e7417dbbcf965b3444c3632c7449f1258c3d4f9f5153b1dec6be12cc92f5cb834e95443ae30d77a85b33978a0b30ba93e24772daa9eb1eabc5a56cf1e9ab8de77d9063a3702cd8af45095b30aaa41a7ddc9ccf09fec24ea837d148494d9376ff67b0993)
(pk 8 19 0xda1f2ee0d659e93ca711074fa18cfb9b16da6730ca6c0aa7c204e9a6b9735aee336ca9d3755268b624779f4db971dd0bd90e560250d73965dc4b456c852ef72ed369364b61a336213cc90d60703c0a8b965b22ef584990b63807bbc39ad00b970e2cbec34fb8730d3d05a8feb1068b32f9715a65aa592d1eb832e708eac4ef45e69329b8e45d341624836a968e80f61257bda83d3d8529b5ca3e4e2a7502a3dd2d44294dda534d3326a823b8dd72f68f9f09d644456e4f3da1e7f5e678ef84f49b5947b4f2f52b3)))))
(br 185
(pk 8 28 0xb2d90b3a1b20465dece917856e61831d805ec8f6114807e51b328ed0751d4fbee09418edde2d0a474cb8e72680a654e152264f0a54719875071db4b4a650a7ecab7711372e3351da588793d93d72fba9013f4d281762d283168cc291efbc1bca561d9060d8745cb67c896a3a9d57eb21c27b30296425f36aa0df68f3e5bee44c3677b2c3a9d4772e3315fa414e790e838e90eeeb73ca671c0742f0e02b9db351d4eef2eeacf6ce82663bbca8f954b0ca93388141c5a497c22bf3d1c956d5192694c16cf3d5e619472f654b4a03d7982d56ee4713d95854d39f2b9c66e5d3625e96c8528e433eb034f6f58ccd29d95667277de53aae5402c4a909b506a83c2912ef16a0cef5b89c76b9e2ee5c66a398aada7282e950e9dd8552c791)
(br 194
(pk 6 30 0x775e60221716a4c769f4d03c56d9b0c4c95d2e0998b55a90e55bb824ac137ccd298bf4097ee98d5572a24eaf28a9c26299d2126d44d388becb678e0cc1812264351c3691)
(br 213
(pk 7 25 0xc26a75b1c5eac73be6c2327b032fda902656358038d28eb3e2949810320bbf4d57a8d6a4d29ec08adeb2bc5a59b121e3c8993526863281696116896759f2b7f13c68e910d8eaf29919b97)
(br 181
(pk 9 30 0xf676936177f882df9c21c20abb26b16172d58770070ef1ce55eb457826ac63840f0b829758ce7c476b29a931e6f99a58b925cf6054da00ec73a1c555565789ca11658fba1a8e751e6f990e9b61af3510eb2ca60a620f6113bb5a0bcc8f6165aaec0f16e1a702587c4f19a0503eef1f710c9f4c02f33572a2691603deb0f8a4d8e777be78e0efc58e722c5a877ce3c0b05243cad324ba551e3169a8b419d677639ed764b184570a8744816846d7e8166eb92beef661ab165887dd8b7703c7ba5ea42cbbb29883b527eaecf6d363a0d470987ec513c9f7da388b5661504c0dc304ac8b9d66bb2cb0d8d48f60a439ed038bb457b2941703e6ae304f6440e3d9b5d90b649cf1639e0c10e2f8aec1c8ef3bcd9ef4934a60b925960294d890685860d6abec7b7a1d71b5cac652c774b9f1b98494a2e8f0dc6d152da2475fdf9df329985a1f051aea9a54300a0636d34a86d7a2b57392a5634f8528a7516b1d76718c9df31504b0a6a975131590526adf0d5dc1689ddf0c5302b5c56d51fb77b2108918ddb54ee2714b84d2977dfa43d42a2126ca9b4ae594c3c2f618a1852c739a58319)
(pk 6 15 0x8783653ee3b12c1303656c3a63ec787b5309792263e8c9e3174a8a2c23bf132f1bce2b04c87890fe02fc5f5a862f2e39f747))))))
(br 173
(br 156
(pk 8 31 0x27630e991b9d6e3593109743875557fd448b3d9d60993d8e72f322c8d60a3ee5c899d66e6387101b05cbc1d5e2671f0a6c13de4caf882aff980ebbb14711f7c5af1b97d37143bb12fbe66622c1d99d210b4be8d76394776534a1a64f6e5d04c586fe09bf06e667dc3a0d9d7ac1377a0e28dec6cd0eaf128a3183777cc3c4fba8cea879fca7dbe81d877de39f677bf933494b4141df66aca7705)
(br 174
(pk 8 27 0xdc4816d69e94c9eaf4193ec44fb19920f197c0ea671df4627d7721c87aa97d04b3141d4c9ee6c22e1ccc6243e4f8113f04736134a493d6789f8e13263704b1df47b3edce3eac8eec7290e830af875e6d9b3baf52e694be8a75b2a0a6da6025367926c5d57e651b97e2484c4b6af03c176cdda8e5362cf3e332dcb315dd7393f7f18cca88c6091e3a67708865133454caf90efa756a3d645cef058bce373dcb9cfb9657e7505)
(br 181
(pk 8 21 0x18b2d8e87418f7868bb1ce12ecb4ca98c4359e837a2072db54ea594f0f67dae3110e7fec67d19b30cf7422198ec4749f37abcca4305c05fce7b8d7939f3b69d3210c53631f71703e4e79c4e6f9319b49cbb526531ba64b28e702e2182eee12e45b1d4f00e35e1c48f4a1d069eec74cafec29d445827ba0d8e75fc4e75c34df1882f3964a33ab5eb313ac64317418d6fe3e0a51779df35fdc645d65af67a4cc39b09c22667c45e8b104cee13e84dea2994d9668fb0bd05a2b1d4ef659cea32c37d28a9b7a0b29b8c84132705)
(pk 9 25 0x4a4e1d070f39f770973e51c8fb986166ef0f170b9cbb1c3aaf2650efa2670fe671699d210e7cfa57b5c06a1d653e8e2bf9d6ef76815a78c9363a78d212ed99d46e09a2894989a397ce6405ef5f1dac49303589ed459f86e5c57be989b0b515e2bc52ef239d869c63a670cd6970afa715ebeed279a98ec60807ceb1f494c5d051c728f9ac8be7d0ba4d04af3308703c0b862cb104cd5a5d0c4382ca4f30cc805c5d0dad1b9f2af6972fa61f44383b4ddeed4ce67f2f86d502953b2adc0a99d1f6b70ddc932cbe6d2a63105d0a08fb8f7e6722bd88539f399ebb44fc3266729c989a6482d4579d49fce63e22f9cfcc8e72aa8212758a2bd063776be612837e0d62b1e5c8a757db566cedd2350171dd20a34c1611aa1d8eca5b04da6423dc4b104fcc6e4e279abe83b7f6f))))
(br 185
(br 167
(pk 8 21 0x513c487a3558f7964d965b9b8b1a7c376a8ef8b2a0e3b2c6f6244f8272695333283e2455e8f3da1ab6781f059a87c7dc92edf719a0e9fc0f653bbd1ab2233558c72e13b41395849c95a718fac83a4c9ecfbf2fc519d53609a973b4aa65eb2dbcede7acc7c495c341d0ea7076057b29e50eeade49b3149b2afcaf1d87603e1bd6f1ce0d13bba9d0743a9722f952a3b9fad567a1d2b56243bc5d94264996637e190bd8763341c1302f17081)
(pk 9 32 0xbd956079564e14bbf0985f201f9a3909cddda198b3864c33b77d8f1c3063784c59a7f3da9d41c0f4cbecabf14715b826ed499f28e4489f45b4bb5e4f12d9f2b7c711712279108f8b9eb71ad89419bef858eb709fe6bf826f116f543e64e8947cae1e609994316d3cb745e4c990d2afbcc721a6429150fa00eee7b04938263bb482614887ddea349fd917bfabcc27ac4b1c133162727bc629331cbb4f1d3084ee5367b2c534f579275157f029eb9504cd3ed7cc4e3ae904826ed6b875e42cbcb2df30e9ea4c796f48834ccab09f378dd5f745a2d5a654e84f84135b13e8609a4cf681c098e793793c66fb4ab4c04a37b1e7bc1376e146ce7cedd32af49b3fb34df233489b3f104e386693b73c475034e8d9e7385473945900af385dad502e04ed93068863afb3a9e932cb06769e817d2fb4893cdaf984a5eac13778f31e778e87cc7bbc0f3acfd0ee9a7f41cab0b83b3269477d5faced9524f1c6f77489d8d99f7e29b3d930289df302de61c22e2efb6fb8124e046e839f2f9817da298cc9e69532cfd343a3904c76c463be486079a53d1d82e029131bf1140a451204eb3e4459ecf98b9f613769e4d38e9ba7))
(pk 9 34 0x1261d4ecdebf00d39d67a571d71e7795df333ca42992f3051e385ee956904f1ee3737d7d1f41debec2937a3c7609b1d7ea74aa1ca6420a4e1d8e8a6f22f979ae743df64227020dde82874f2f176b505f6396c149cf17b24b5e29c98347b4263dd8749b099e4fbb72227b83619f30b1c5f6ff582a6afa027de6f3aa8daafb4ab4d760521694cb1c27f4c9a90a182a1d26f5a556ec7445cbbd0eb5e53c19f5e2ee79cf4924e514dab71ba0d1e6f5f43c1c64cd28f32add649d3a55e2f58dad44e7d6932dce99444ae7b89012f1573d41b1c8b739c6c753829e342b5e5cf2613ca817cc02c5d32f98dc2443bf63add7d1119e4ef10963bdc938f33c174de91157e1d9ee4ed7a4c0be6913310a4c4e49d3e59d1e68f45da6fe3abcbd67d593288bbd264f612fbb5db37eb3cf6754cc5c6e49b7ae76a0ee2eed04e9726f0845f2bd4fa882917379ecab1da61481484a7cec13af27deaffe23b8e9178f020e27cbd6c426c6f7b5f0d78b05766064d112b9ee09272ff6e7add67d0eb933e89de2662ff6b1c79d318f271e049e4fa91138cd1eb78bb66573dd9716665a493a62af))))))))
(br 119
(br 153
(br 127
(br 102
(br 159
(pk 6 25 0x652fbc49207c16a758ea76796cd6c27a7a56148da329ec66ea3c14b19ac8c6f28f2e1e37b528f8ca2d3789ad0f571873659df326d88bf7fb4cf5468d8a215159)
(pk 9 26 0x6115b0cf3d595c98c4b648d5ac8fc728e09da3143b3d85ad922278edd0ffeb031b2d8e3cc850132ba7152456b6a9f47b2c858f1f0ed177ac7aaf212195d155699768675fe15e2bc261ebc4fd6cfc330d088667fac2c6bc732cecac834e0db3d96c73e5568f90cee1fccbb54f1a0d6ed63cf8edc6ff95a630ed4f4607f3f331e4a9c568b374c2b67a65eb4695cb6c976b1d7c3346827a6626f8fd367b6112b3e54ea8d4e15e3906544b0af243f86f97f4cd75c94a21f7164237c2d845467b085c34aa6d1c63d566b4434ced3f1e6aed416bcd33da11066b3b7ad366b928d5393f2b7f06730c2a4fb2c7e6321a54c3c90674caf996fe2fa3e08de5b3db530b3d8ecad7a547e7b5717c42d45676211a9dd18c47ea320a8dedff9a0671b5e68328e0c5f127cd690e431be1eaf4d10cee3c334ff88163b4d1fcf16523d0ceece2c9cc6663c711330e3dda7988f8743d1f0f37a47b2edd6bd3425d848c64c68af930d598e2265615a8d5705e32a18f0f1e21f1e62595d2a5287f1650c8fc9c2243b0b5033e3af946f9a2e7b46b08a3e1fc4ba719))
(pk 9 34 0xac15f1ad5051e191de55153a1c06c74a97de74d109182fcda6b643fbfe2336a1c663f248adec326b65a7c41d8b5aacee1e77f931bfe231b7ce1fccccb768e5eb12cab5f4d5fd2a19ee80c32c751cbb3f8d3b4071e06decca338f35a8e469fb1f08be20f56d457c7d17a1971a430971f77acac32c72da680d9299769acc33f51d051e872a4f964b2e155e98838ac8d6a5f478bf45470c856cb966870473ea3cb32b2e6cdd615d87f35c926b653daaaf58fc328d9af59e1643d3e8a826abfcbe351526cdebb7b15e8f431867d88be06018f4855e621fe8c493b5c9162ffc2c7648ec2c7b519be23c43f32eff2b76a542b5f2d937241b61a8c785fcb0c81bd04e0c67b12fb657623059e9a521963d79dda62b1e66b6543a9c25c3f8736a2ad727361b759ed5a6ca84dd357a03538763384c97ef8e30ccb845665d35088d8e13590d6166e91ec38ef48d5f1f994bed443e210b599753bfef5903b0a436381f4fb2db343f9c1bc4ba547dcb64342cb0dcd91bc6d902d85e207c4344b61bb9196c2d5ba822357d92b188d4e2ba28f1fe193e9b46ebc6b84c4db686c460b5905))
(br 130
(pk 9 32 0x1dc9f45a3967f88cc293d9fb58fcaf2bb2d14662bf2a6544f6d49922c145ff3f8be09e28205bf9e38e0ffc41eed0425785bb44bcb1e23e7f4c652f3da38079f80f8fdd19407badfe7b63b4dba761fd38238f22d171d834a17abc67313f22c763347a0f89ec6420978fd5db2bb37a0c6a3283a9da67b399ef63085d40c43dab2d180b1a82c5ebb04c8ba35fef9aa4866b6247e113b41ec701b75a644d4e9fe682f3f3dc9035a2999dcbc0f069ee0ce8f7acb0e6ee8407d3bfecf33c0d36ff3db1da66d51ed883bd3f48b7fd766f4188c22f6cc5daf5995a97b3c05c55da3ef61edadfc6bdacf739a8cf68e35cb1fb3462d0f37a6a1d44c47ef5affba097b6323586c32ea6d9ec320f1dc0c438ce759134c90c136757f41d066bc736caf36f7432f398bb74c653dbd6bf9d535ad3c688f3bb53591e2595cd47794216d2f01a9c7ba38d77576d78cc36db59)
(br 97
(pk 9 35 0x18463cfd151c87f3e48c642956ea344b21bb4bc65929935559da41cb23b6a17e3a0d328fcaceaff7aced31308c783c83b58339885e5647e38648b02f2f89320bc6bb9e358eceaf364b7c86d947965daf1db0b1857e277652cee6303cd5bedb47d92d921bb48fc22098db6fc1d5e3155c102e17a7f2b53b7592db0195ebfd2a8f52ed905964d6898639785e2b0b41d4f98c9ffa5b742fcf416490dda23c517a52b6d95cbc2f750be6cb6fb23f9e42c944c3f5939b674c46b50ce82d3479edf67564d488d7ad36480d4e6b4a864927b7d80f0d456f3b4c4bfd9467414a8c63c3231c650546ac63e21bc64359245288bd89db1add64865a9563786a0e99f98d483dfe3562c9416ee7483acaf8ab01741c872fb433c695e8f4124bede27b3ce2b46b4d958e5e653b646b6c8d6a1a3f69d9259a3)
(br 151
(pk 9 30 0x17db3dd4daa4a55e65b67afe31d335a0e333dd067595ebff296d17450d8bcc4bfdac5665d526b4cc687cad5265c4b8afbcc7b2fbe6ee51d0cf97ac4b15ecabccd66d5fd4603d35586573bb58e338cf2da7ca512c667741d8f572a31c25cea9f12d075f1598cc80595e517aacf94a9f907058acbe3ee7c8bcf62260f05c1a62cb10b3c16a74be838bc1b940dbf86fb2c1dd477196a33d24833b86f2d42906b6418f72d8da3912c9233bcc1c54406e224e4d41c50811614df718c98cb351329b9e2bfe52c65c1b294b37c927cc4396d056867c1996f0c839f0d20c2c63accbc45bcc32bf89488c06078353ecb40e0501c4f71b355cf4651995ee997fc7b5b059ae2f703b5ecf296af1eeca42a2f3d92489835960b5fd73d49960dc1c07cbf9e65a4b1c1b2b1799df993ec237fae7103aff3dd4b6fdb)
(pk 8 29 0x2099e178be6b1741cb2c4b3cd9b2410cdaa3db6bb7b578be2f9eb6aca3ee1915b25dadb8a51a149b6d10a593ab7c9b0d15f960669fd32ed64cdc5e0d8e2882b832ff5a388fb9cd17413db2a3cb6d93ab2c05b65f351c0f41cf943fac6ac5ba8305f460b2da678e547cd99d3ae39f851c7053067e5f6e9bd1436d9353ce8343769171f765ed2fbce833f4eb0ce76c1611355fde26d28a197a0e215b2cb2663daf0be577f87eaf6237908a82aed0d067db9f05ff9fb207cdaff86d42b1d76cb51a7c62deaf116afd6876bc430d7b8be65cf3e5556e8cc67b1f0fc4cbb2d2a8f76864ceb4d944b4fed97fc389f430d03)))))
(br 157
(br 104
(pk 8 23 0x516786cd2b65e25f2f35d22d92bbc668574f8ddb209cd3f2a5af0c69fc81dfb93e576bc6e1fc1b2951c2a730db7c8df9842de661bae27a0b39acc372148bdc21cda0d1aa5c136ca0e079e8ddaf398f71b4fefdf2c74a7a65858ff7eeb8854f7488dd3fb64360a41a88170c6faa5b267b0d0e054d33c569ad7a494434ef831ccc30d5999fe2d97a7fdc5979adb90bc3617d17eec3cb1085f96d93785b115c490d90715f9c8da27baaa8449d98af725f85816498312668bfa0f66489bb981bbf1bb5d4e870a55c4066d8cdde8262b1e15ff1b2b9bae322cb3272a734b1bbfefddae8705a0d372c373d5b1eb0e7c1ef3ede5c9b896cb2e6349235e68f5be48ad9226f33e0a360c342fc6d082d5515dfbcfb3cb65e25fd)
(br 109
(br 97
(pk 8 23 0x39bf9a56da8552ee96099dc768782694fd418ad1f9264cfe68445eb9dba3cc166f416bd17f382983931869afa3c4792f3a2a7db32b8adbac229fd52ef4336f3a55aa4fd41992df1a366366ee74b9fd931eb93b7f411bf759d0ad0c6fc442fd3e877f12cde2f2845844b3aaf6c37dfd1e5737d3188bc1c06911295cdebfa4bcd889fcbd5c6335a2e44ddedb31510c6fe870443d245d7c98c7be4b668f6a3f)
(br 160
(pk 8 21 0x20c7b761b32c6682ff9ad62de28f962a9135bc4ae8a86a3a3d111dfce7baaaf13d1cca5c6ea39cf0d15ec82d2a3a36edb60d9a5919e76e8aa11ae35b5a8397fe2a39dc47a10add96641e470d6c6f20c195d14cb5b3588c1f5387a8f3323d8a8e822da18e65b2ba9c631f066daec551434dd16e0a286de7e31fb9fe23eec460ab523f750bc6e48f5d9a9fa911da34d9e90dccc226b66b358241c2904359bae7333f497df4aed4ef1113a397f489ac78363762f732886631e6bddcf)
(br 174
(pk 8 18 0xf74134c9479df8bc920f3c3514712ba2a0cb73e3b1e76d86ef74fe1896156fc21b2e55d0679c36572f15cc935c3199ccbf48a3c66df3f5950866d2761d8cd1e4377b2e7dfc6d7997edf22cfd15b2ae2331fb3e5fc1b3d0476c44fd48eb548cc769f31bf90c7ae21b41924f4c3a94f9298656649e619c11fa8f761fb4895922b21678bc77739a5763be7c7ebf6221653b8adb71e4f8ec798bda99fc698c7e8e6337acd6a456cf1be6a239ced893fb6617f60887738d725475f)
(pk 9 22 0x3728e17c79bad25fa1979a9cc63d73a8eee217b85e1aae17ed86e21a8eae3de3437d998e78f759c5b599842d0608fbf17a7d5d92ee17a0e16a20df39e8f647884c4eb6941ced947eab51d1abcc2b8727c218dbfed8c9dd34cacf7616d8dbca2b5547fb66cf079b7073136e8f7eeee636c43d21995989d6150ee8eee5e6899df923f826d93e07bddfc1677096779fc5704d29c0ed3ba690715e68266622b8ccbe83a22db2a589537f031afd3ef72fcf5394306c1b7bb4ecca90cdb6d997cf65b1782eff1a19c789f4fe8288f0381cafe0b3120a725737d1ed3de0899d9ed960d1cdd0a95c851a4e45e7ba6334b29554b6c28548989fc543644c607071375e66fa3d4759c41efe44c0f15a7f2fa2a3c41e08a5df920972c9237978de16b1bd64fe8d5f9395c9cc165f61886730dd164a11ba6e1b64a0bb8173e0df3b5))))
(br 113
(br 102
(pk 8 27 0x157713e8f48bf71dafdeb0c615e9b6974b9f6127fbde7648dfcb4235efe0a466c2aed44217ccc2abf6ab60b196af4708d3f7623e7e3e1f9ada4bfa65debdff1e5d42b5f8862a5f30a7235d76bf5c95e88f7fe69ba93fe72ec8c83b60b1e7e96de11e4f88168f6495fbcd4eeab5f5c9084226b02c8dc5931a9deb3fed26a6bf253edf076df0780b7be26be445e6293f433b24868f2ff4b2e59611c8c7c44d962b43cfcfd2bfed998b4a3d7f3d16797773417e8e59e5af3aa8ef595cb650b7603f0a3e772eccf0885b9f444a5bcee2c519fbb1dbfe59c3daaa9c542c3ccb9391bf36cb30ab93e868f9d5af1b)
(pk 8 31 0x1bec2853e9b8e47f8968f219ae8d36dee3df65fd47c236f459a598544255b091ba82366895fba8dca15b02f0d0e5fb08181f02b6f2e2473555457f5fb85586209e725691b86f1aff909716f86ec921459bbcd61a8e330b2681b5f961b23dfd6b48b32e5f8c3458ff314fb5aa38ceaa8f06fcfe1ed9863755b5b717f708d6e11527d7c259b2285996331b2d1f86aaee877ee07a7f05cc37e231ea83b280f2504b9657862aa857f11f1641dad07cc39b18785de14a97314d9d456f137af883c68593e2537cf703e1b30f097e8b50ab8d7fcffe4be591f84ffd55e2ce4f75d986291f3e17f0a6332e03edf74b9a43db625ba5b5a82623f2cc2a5f4d05a6d97af1bd1ae2cd6d7bc57e06f4fe8ff32c6e07c2d5c2fa8f1ad97f5fbb0d444a13))
(br 102
(br 97
(br 220
(pk 6 13 0x32516883c79e8dd915bc255724b2ccf515f0560f3db53242d844303c2b49d1f94adb7a77)
(pk 9 22 0x1e2119f9925a8d70390c119e29242966574501e69bfbc4966a5fc9491e6ac58c6348e51abf6ddc8f1b953b0afcb93b440d5fabeb423538855102fa669b2e0d28bd61289583fc583f44f2c69b7d1595e23f3d4318d76efe72d23efe7993f87237f24865134e6f2c52c1f136df4c611bc4c25e110e2945e2cad7a287f32d97248cbe123f2576f4538e486dcfb2de86fa23d43f91b2a9f4d136d9bd92bb1ea7532c8cafa66a696f5b082324ed8fcdebbf134f29a74e4284935fbd9212f4c8f2b931b2867119fa10ad4e3f63cf51adb5486717f77b7e08df52c861e9dde3a6ab15bd63f77e92ff93d2c2c8f0951118c7f79ad9e512b38b7755bd646b523e9215a8f88f17bb66987f5728dc80b92c56789ea12efca3eb10f859a66b57f34b3d456f1421ddad0d442219cee1a83de426b42cefcb33da60b21bfb0884ac3f7a5f8c72be034d2a3e9f456a4315f1ebf418f16f8376c215e28b94f1bb3c4ac25bc5af0febb5f9135a25203e5d95c467e56a729e3ebf8df3d57e36d4e5383c8de737a855d95ceeca71b2e07ca783259454298b6cde21f128671ea2b5f1e3454e9f8a2cd3388547d7f0fe74afd2aed0665de9451fcf7b))
(pk 8 25 0x1948247cf94b4444927e0855afaabfe411b27d318369c8cc842577aa0b293e2b41e96a147abe159975fb5c7b1552258efbf8b726ec82ea1d2d478312ceaa2b1ae592ff85646df50a4e5526ff3915955fc51f235e70f6df05840b57679d42b4259da9525fe0f180f15d0a3e16a34366a7aca628848c6f214efa23bddb4f748fb0cb95d91f87ca53fee7a2ce1661a3885128ad7ea2d3cb0521b2190afe2141425f3ddd9668743cef9f67a2f8afd1a41928bfddae73abe659a290cc982c225fd269e59069ca959cd23afc68e779867fba22afa7cf3abf1882ae338517b71dd9d49c966f988dbacb8f1eb0d9882e0907c5de6fa35a4bef39050952efdd1bcc56705515d4f3f1b579))
(br 83
(pk 0 0 0x0)
(br 100
(br 97
(pk 8 26 0x35478a5db6f35c0f0c73cb4de29725a4fef7aba59f21bb55c709875fe20fe49ca618320d94cd80c372505a3f8a57f5b62503d2537b2248925b0e03cac3fd9f7e125aecb84983906e6d9612e24a64ba945c57d3f44df073bfb96311456612ffc6e823f329dbcb18f8996236f0fe65a49863cffd5594f61647925b2436bcdf5fa0e3e129b6c4a2de3f218ad1e99d9e0343b8b6bde2d941e9992e2883ebe730d)
(br 160
(pk 7 15 0x6db16dc7b49964a6a69a3c0f6b096fc251517c5208b62bb37d1cd407ee9ae346aa3ec82930d973fa8ed799747a9712a0a12348d6b6cb74d48d31a5d1f9e218b38f7b1ad5fa132e83f1)
(br 167
(pk 8 26 0x295e6de42496e8aa8e8f6525fe72e969b7b4510884dd15ded21beec68218d8a7038aa185389b856372c69231ce8f9c421bf9c2c77c693979d96e07445367bb7c4533dbc2b679be5f7b8f7631af12cef3a08d9c0e7b9be8882de710d106e29673e1077b8dc42a143a7c561fc4667a48776bafec88af632b2d560fdd05928423bbde35d42520f94d65f3784b45043408dafe73ce237b9396786c7b836f3cf93943dd4a3852bfa0eef4fa88f365a22f386c0b2367acc821b27259c502cca6e287d0e598d6a512d157f5fee846cf5fdba1b86caf6211bac6e1)
(pk 9 32 0x17f6c078aded1f694fe46976bf471f8a92d8f2a51a54eda8ecfbf1ee3f34adb5fd1e8251d1ed7aa58e98bf5288ceb2db4bbd949355155825b84c2413dd852cee63039a521c3cd23661838ac35acc37c3cf445af189285a160dd7ef7429b21e9b538c5186151b96cb3d55368397c563dd0cf85fd48ad9ef74476465d21b2cc16838b3829b678acbeea510564b550942d5f93977a842dfcc4a99f5c70c1785365fe79af7632ddb0c182febf76695142b625b1187f5f9973ab3a8f5ce84925dc19662f541042dd9ee419f14894b4afc7b8b724d236a38c63f08d64de1a0f3dbe651095a896621ab6bdb27134ce4e4f934ac912946aa41a190f65ca37e02e921bd55338c7644f92d482c2d1cdbc3665c16d9ca231fd37b64b436d2c951eec8f12dfe1f3f8979aa51e9fd0f1fa097e5a05cd97da6337f5b269b0ad979b1dd2fc7bbce6b5db24c3bf36ca564d482c88aec7ed7b6d4b9d67ba0c22f0b123c9728668798a8ebf77c1f16e933c7ccb8ad96d34d80f0d87))))
(pk 8 25 0x7935128ac1682842341c6b8ef8669661dc43fa102235c319e28b1dd77551eef388d771fc2698d75ca19a61789e78cf9838ac4a69645b6514437682cb37a877731b2e411086691a9dc6aaa4878cfb2f0c3843843679167043f51d1e1bbb10928d7f75b0b785e28f12aec0ccb07c23fcee652ed3653354722d15c659c189b8547698951a5d819a86801f0e74ced94147917c57c738f847c591f911bd0afd9442cb07886060b5de128f72c3cf)))))))
(br 161
(br 104
(br 136
(pk 0 0 0x0)
(br 70
(pk 6 18 0xf5ae6f4ab4ae40a3f6bcdf71835ca87ed75c9630bef47ce96b3b0e4bc213f54896730987e7a8fb2cdf1783c2f16c8cd0d8cd47)
(br 109
(pk 9 23 0x7f9ae2f96c2fcb331eb4177e7785d320b69bb4ccc68836374937b28db8c929a0b2da8dc9d1710c73382ddfa17a217162f2b0dc152f10958fe446f3d87124f1335ae5c58adc6412f4c96c6f87c971af513df38dd3e98c1786c8d35c9203b7429a8771a7cb67adf21e216b0be1cefca5fcfe4cafdc67ca8b4a1dbe5b0be7c069a7b8e2badc2f6d9aed2e2c2a3f30a6badcd6c926350ae2efdaf06636c73151cd2da55c6a8d359f2c7f5a1196840d3e0b7196f0c10fb7637e319a888549a7e4d43c4b10a2b0586e1cca064d57591bca95b2692dc60da54b65e61e58d7e2c346546994d77e3ccc4ded2493bc6b8d0aa85696a5fe98d8bfc324b5e6f515e3ea14428b7bfb186ff7cd4a82d643c4dbc92911f9be78d6cb58c8fbc4c1be37038964d43d1a6bb5e9fe2cf3a634fe61b7cf38596c6f37a7)
(pk 7 19 0x1bd095d9e0bf1fa23f370fcb31102f81ca3cb029be3980a1be7d547342d7c6cce379696c46e1e5b64d93f0973406f81e8b8b5980acb7fd35ae87081e3586519a99c5a6b7fd3e6b9bc4b6c86bd0dcdbcb1fb25cdfb728c2db7910ff8c572572d3eaa81fd09e94925088855542d8726f511bdf63226087fce59c89e99bc6fa8ae486bfb8c3fb0ad364b5ee9640e572fa80f6ea32f))))
(br 160
(pk 9 32 0x7e734795da4631a25370a86e5a1bacd365932dbdb28a8730c35b607c5fed33b9e3f1a435ac25c7bd5ba44259a57e7eae745df346b797e6b478a48f0ba44993f33c86994fec73d6436ebb30a292fd7657ca23d0a4425d55638363e3fe0dcf694110b5cde9fc8cb735c14c7b4a974ff96662508fe5afd222342478681f528470e24cf03187e6b9e0f35a45e49123ede592350a1c8734c247bb5c625a1c0fb1c8f0d24e98feb23e44424562ed4330f2c49b71a3d1b3cad866c71e968fda51e0b90befda2110e19ad11f86f4340f98e04fb51ec2cbcf8f9948f7ce71d33285a8721656da3c79bd191850a1cb2910d8286b42adb6ccb71a6f716a74336ccde1a6db483cd36b43a3c65dfe3bd5c8f2b29167d1865c248df9974687f3988d15daa5c0f8131ef691f9147e79844322d9bb54bb5c425aa323de432669a67ac80fcd8d7877b)
(br 167
(br 159
(pk 6 17 0xedded9afe9155a3c97dcdf7ed9a0de6f5bcea5c0e43cdfa2a0c5cbf8f6241431ae64375f2ff3a09ed)
(br 204
(pk 8 31 0x2084a1d17468b492ed6a3425fbb08afea32b9ea79639d3544c23ad24b956733b125cb409c120cfe0dc7dfbbc4205ca26a89782f2a70dc6b9a28d6530cdd477e3e67f1d861aaa8425efc7fa084d584ad2d717b07cd17b0939884ff5c533a1c960bf0c76d6084bc8cb03a2bb5355cc305772dc6ee339b2855b2a5d0e11bd95d644d468fb9fbc3aaa43bd6595895563b92cef571b5a48247b451f650d1537e8a6f45cdf50ab76cca9777ac5ab9c7eef2fe090f8f06f7e56d23c98cd825ac169d97bb45955856de2f9b9e28e686e2492a15962d0be7ca38a2bcd8f292e17c68141ab8d381ff29f287618bc424b4dbd62d3bee2ab3491935dc2f0d91)
(br 189
(pk 9 25 0x730d4fe7b2956330dcd179d0eaa9daae3d511fc466146a6cd62d3c86d3435aac87c663d417439dc4acaf56c1484a682e1be375f04cf9cf1e82f2aaa985dde74386b370d097222576fac6112d138237804f3d7d274a541367963c82733da313449ecf20720b6543894ac2d8911a8b3d468251c22516e580e4166525768281e6565a3d6762d3cae75f06d8b2e78b94a79f28fc9a6f79d79894a51fc68f2d605c143cbc2f8b4f7b5739642a3f17c24dd041394c365ab164245e5f0b02613220ed89ed739a5173af96cf9473eb5e6259ad9567aad223f04d0688172533c6fafb662f35c379a9fc798fc5a258d14556244a2f5cea3029e9e45ad6c58153f86d95b312cee337695d14c45ef38166b120a61e098f0bec542849e6685a4a169dac634622f04cfc6b838508a53db0aac1646d12543449dcf1582535851ad9a098b199efd605a7)
(pk 9 30 0x22b78b625e733cdd3eca3141338afb28b43493ae302435ae510b6c8e74609790362412b62d295e74f8dc16ae1baa4bf8d0dc2cee82ca188d947b446e96de61e78a55e6e97171691a6bcf9459e288dbb594a9cf43c4ba58ac86f6d9338d18173654ad825e43b54a65044b4cef597c48d93188cdf3179d150f4f8b5360b57421dafd1a9f06a0db88789414f8b41b220f50f4543627ad18c766f036bcc8c77e3b5ceed3cc6287a463e2d29d53171bd73c6979527e18bb4eebcc81e3522a71d931b2a7c7eb7d983d1b9f37c07cdd14137182db217aba8d6e0a0bc57f3b3d4284b5fa143c4b66058f048c41b0a53f90c48d72b9bdfa1e052de6c121a3f16ac81714ecfe35f2a39295eb036376386b9d846a4cb1a09884ed3204e5ed3b4ae5a1ef2bb97e9f1f8b4ed8d2f2fd44c608be2d048dc781305c76d9b2d2e1fb672217aa5222d2da1d1e3f0292c052cd394425c8bb4f5b22d41651fe7e1))))
(br 97
(br 164
(pk 8 21 0x30b6632b0bd599eccc62af4b1d1fb31195c5fb734ed8fc7c82d15a4f661b71676cb42f32ded8b978be3ce9ca41eecfb4232d6f3b4c26ccbfda8fb6cbcf62305e713b585844f6a747a233795a94a365996162da72ac4355a554f9659090edc58bcf2c2d5547deb21294f699c2d615970b7085b2a5e61c222cdb8d3954e79169ee7f7702c171e0b2d233d58c3f98f98caaeda3e5eb89ccc951b79de246632f7b0bea423ab08cabcb9523d6f3f984f78461cd2cc6d91bb08a7f15b6d714a9ccbecb0d)
(br 204
(pk 9 32 0x6921e98eda4c4d569145ddec71297e86d92d0962dca3c8c4b51318eccca2d1bb64292268fdb33a6d96e48b7bf48eb45991e8889497b4a2e17b497a89496682e968bafedbd9b3a23cb4526de497fab6f9b647b7d926f16945e91fca5cdc5ac6f36c2de2cc7d25f4e2fed2df6b45aa91bec4d2dea78d19fa62535aa46d97bce3753a7ad7b4aa51a6b77093f1ac63a5b6179283f9cd088f97d3a37b46f8d2debb2badc3fa44851ecb03f7f5ce110bc859ebf1db0898bb4ac3d6f65ae4b33f83f64b4bb5beab5490d1ed918b782811b8e2232a466f6cc7c21183e7a5ecb2df290bdaec22248df2f5950a16b4dbcb74571aacde7a6bd10b8e4bd16b189587fcfe1a03e6397b295c0aab23e8f76b5a2d653b62b5fae4cb3fcb8a110c89cd4e597f68ca21fc7dc25cf955556cab93ac22b90f4465eab6f8ff7f4e61be5e8888c7e2bbbbb4f44b3651a328e11be569fcb72b9b6de7728e115bb546376cb3d0bd87947b66f984814c499de9dd1a3f6576b09d2b2da65e310d0fd2464979ed223761db34d4ebf6153aca6bb5945965617a888d84926b15dca7f87)
(br 184
(pk 8 27 0x212ac1b965b37d9745636bce6caca55571955516b94b37c4284684ae659ba6c445e95d2d922b32e570fed7a3c7b44142c0b649e8376437d09cc5a0d6c9ef161e8f27682d13c4c2d9483e01f71665d36f41b3388f1fb5edc0b8842c4699c1a5704bd593673cc92fe0a4c4bf6b8171eb73cc35fbd5ac6bc7cde3ce496b2b8c2ddb0b7485a63b1675928d2dc560b67532ab3f07eab455f8587f47f2c571faf50fdadc65f816c62e76e9193dfb623d1346b6f66349fb25da0adf2ac576faaa1f856793cd568d65692d719d936d28f094688b67bc97744ed2523f147957168f36e638599ed209adc1c505ad3ba8afc56c72ce710b7257cbc11646cb1db29e50f58ca78f847c59090f5728af9b38a5e3d0b0956c6e59a3)
(br 94
(pk 6 23 0x1da5a127935a345f6f30ed88c56953b97a08dfc96c8ed2fa30bea46e18b5d64c90b566442d0bd8a856da8d22131e16523ad3f124596cdce78cbda3f05)
(pk 9 31 0xdbc9229f8b486ed2fe44cde5f5ea1dc797992f522c86c7c6ba32554a2f9286fcf6b47e9fde712d9028592f11bd8dce6256344a122941a0f8be5ebf439ade82fcfb916e9b4a834af1f6d9ccb3948cf1bb2afc4a6fbd35b8d46571fae4f659652055b01f249e712253d8150596ac468b4244aa776fac0fe1093a5e055c8dd56cf01f7b9626f0b290b1ecdb76a9d0f851ef2462df2c85f97aad52874ab6cc228fb131ded9eb73a87d670a492d5bb798aa488ac85a1a991da38aac63f6fad7998b02bfa128b90d9d14e96a55716597aafe9fd42a38b1d79afcb26f98bc9d0f88d471bf6d965daa51bdda99538150e2b6d9676682d90b4aea140a8216b7bfb9485a2b53b2dfd316128764a08bebf21f1bdfa52894c786e2cc79fac950aca5e46fa55e7053922c9ba2e825ead93fa224e84ab7cbc3f82c224302679c93262a349bed1654afed128f9c6e9fc1785828ff613b4bea1504aedb2ca3c8bbc8fc483f6db7c76ca59769dd92ec22bfa7f1e57c7aaadfd37aaa12f6068ad56cb617ad70d67edb3b8ad957e3b4714fe02b1617c5d7f21835461ec93a0e4c944d171bb090cd74fe5b2d91)))))
(br 98
(pk 8 32 0x1a62fc7de8f6aa3dc210fe926cb5c6550fa8c7f839c5e4543d7e10e4ab59f5bb552ce26b06a9d1eca244b196fc39cd33b0bcb4658b366981f7cd368f3155b28b51a0e709837967b049ac850bc7635df9c61aa716c7c8d4559836732cc468ad91baacf63fdb34d965e4732cd19b323eb37aee093da2366733391228de5c99afe8e52ad262258ec21c92446245a3f3c8e07375751b4d0847c84e6d2c37e2d5182f5750af2ee61d98ee799b166f4760f)
(br 188
(br 122
(pk 6 17 0xf51ae6c2e6155cadc6de72e6aacb16d7649489ba3c73590bcf66c913b1e96b64d2dea3)
(pk 9 30 0x19509253e8722da6c2ae558bd1a4607d4e0b129b084bd4e210b791da84ff085768d5cbb5866f69096db66b70dcf8dc640b2bac848e511925da84de3b468b50ea74fc7dfd6c8612f1bcdd72ae718586e283747d0b0d717fcde8d4506f861937d153f8b5b343a9deda69b5cb6416fed54f49b6524eadc201d6ea3b4aab7eabbb79cc3b32fd5d225b958d7b93242c235fac8f66d099723e92fe9861dcc2f3d7f68cd69cdc63c95c2cbbd9bfab72effe9b15cdc4236d9235e8f486aa45b90ae85b65fab0bc5a9f3d6f1ed1e5884792f07b2ddcc4a7d09bdb2d6a2a444b638bc6589370bc8cf37e46a48f7d617a44b49122c6f36e31ec5f4609a708d65fd1adbf5db4909eb573297bfac70be9d3f80fe990fb63bdeb13359178c7ab203e2391c20f176d9452ca7f217937a8dfd3d0527c65db1f890e97a62d3ca44be8f967086d7e375710d1c7ba72aa161a7855c46db3db64360b15de40aa3c51973b5146ea7579b30d22d310b5ab29f378968d4399705b998524733fd4629d4295555363f7acde59a1ccb8ff7a06e256e9f399be07d469b0b21cb5b))
(pk 8 42 0x1b34694628488d2a43e98558530d6cd3eb7a57ed34b035972ecadcd42ac646cdadc76b91cd24619bd1a2b24b996750ab1a6d723b5bd55c6bf7f50f6bc7e79046245a5fb4cbf87a3d223b0cb499c57f086c2df6b2e2da2cd9d2efe2561c89a3cbe2b5fa191689175e5e0fdc34b6f4b316cc4ff603afdcd7630dec534b11af4b35f839d9728f16068554e2563a08ad94d6bfaaa44d71fadd729b71924ddb216d5c24bd55432234db8d22bfc2f647c5eb20c9642c619f07f4fab8242c2f696f999704d107f2fc6aac6ec74276bfb465e662123b58d3e4f97b8c1b8a9b049ec3b66159f8cb95e8ced098f1eed8177e468691a575b1ea3476094265cb6a150f2368d369f5fb8eab9616de5fd29659478dc37ed05)))))))
(br 185
(br 159
(pk 9 25 0xf177e9719a8f44cb2b1d96d79be25842932ed275625f32c88186aa36b15da3d4f9789fad211cfe75b17cc294897d96fc1bb3da91edb03068bd0f78b5eab0133206f15f9eaf86e5f5d8c82487a27923de8d5e4febcc8b65029ec5e901d1ca29ddf300c6d449d432c592e4c65f769168cec488d4be8ad36b4fe19779429897e3cf5e921efddaa7788902a8ec63d3d8dc5e9178cd8eec907dcee7b3b53864d9e576a64c43b8f33d1ea3950ee89bb40a3cd3209a2ef5a9d8b3d69543b2eadab497e5f8af36ab63f6bd6be18b52ad7da5329b65f105f6fcf04b579c3faecd7555b29fccb98e5987f7a3cd14ae9b3a8154606f261788be216b7c54e8f7687b17616a65733dc5f3562df31dd8ea5d44f7617cd4fa46f03793c495769fad2c7797adf6776261dbbfbfa6526e1c53ed819dd56953f)
(br 175
(pk 7 27 0x4a96e8d7f017092a24779b1d6f23b698d71919633b36758e55a6c5e04b54d9654ebdaeca3cf63c892a1a3d0cd482fab63b09e57f458ee9106af8f76cd9d37aa4b621979a9682d1aecf3fec7e1dc793fa3e6724ae6203)
(br 99
(pk 4 6 0x12be25abf26b0ed83b2d6a8f)
(br 163
(pk 9 29 0xfe87b2b0edadab255601ed729372a09316173329981207b59101aee2b190ee3cfbd33a5908b2d5f63747ca97b48ab96e1ec26d54b9cccf41ddd960d1af092b8e57311e8c98e8390cd1f71b9efb6c9312bcf432732b8ec1e77958ccdbd320eef316134b944a8a432d3655ce330b815a9f5a09a9755a3e75896c73bb2857a6c2621919979cc6a17870252d697cd39c78c70eecf63f781e5f35fdfb3281e25a3c66c70361e45be656d818563cb2ab9b243f6c93ef6c43cb79f122bf08f79423872972b316a1a5096a7acf348be66235eb50ec722cfd1a958c5cc32d347aef660cdad4e8f5b81e1803d88266af585c3247832ee2b35148d5ac6669d38d6a4c2558cbd8195709669eb40ff1eab438c889b54ab2668d708ccbc4d2f0bc760785e32993d8f36c262697d5556d96191ee63c8a80f6a3be101ba9f6d9a560e03d528f912d)
(pk 8 21 0x33c19c24ac1bed6e9136c26219a6199a5e33debdc3de6ac968151e0f3ce90ccd4bbb507127135487221af5956cccec5c226d429db17ec744d5e086fda8367f698def18f1be15edfdb4fe47cc99d3cd1741a2ba590d77348f190659d6daf89254af163c20bb999d1ed7c0509788bd7f2fc7cd134bc0f19cda0e3dde37e21e55857e9941c0f69a7f04d525a4d591345ff19516e790e2d4d6b04b8b9b32d76a640aef1adde898f30250cfe4ac7b579)))))
(br 151
(br 97
(br 201
(pk 4 7 0xd355594b11852ca4c991)
(br 219
(pk 8 28 0x7df1a9c477d79edaa0c83a96ce9078e0b22d72fb0647a82cf6fb870b395bfdce295173da0ec225f6b532c5942fbf2e7d320cac9b0ef2522d2f3a814c5be44d073f0bc3890cb92acbe43d2c34b2f22c16733b97da74e27b15e489b877dafe43071350793e3f18919df062b6b22b2c16fb2d9ddff15b2909ac7b9aceeca42496a0e34628c16b315814dc060bddecf09169ccf60b518b61a46ff843073e20ef7c251b297ccf7218141c4e7146f221e6a3652f9ae73174b6f)
(pk 8 29 0x1e619df33e6036e741ceed59748bd58afe200fa6648b8d9f4b252c29ee627e5192bdf9d0ada4b46a2cead07677bd3e77c88ad95a64a4f433a2b0a753dc5a033a5a8cf74fb3a051580cef6a5fdfcf963b28b74de60ceb705e6bae25b0fedf093d2ff4b16f03946519ac5ba54b194ecc389d2c7bd1b78e97de48968a5159ee7e9f05d1317f2f01bd2da68e5150f361a9782df64346123fef6f47ecee486fa32f571adcd6b92490becb6ffb3cd70291cc89b97385ad312a8c323702c6e497a34b0d67d580c6ad602b0b3df65f83c0b6106e92e79b0154b1bc8807c8aaf291dd323df980f34b3d9084a52440f140ad7e4b09563219cbcd2ab0cb1024f59d47237457ad2a4a9470f851ee5a62652c56d3c90ddad3ea5d949d4f3433a580c325ea7ccfc14bb9cbc6769674c57f83)))
(br 136
(pk 0 0 0x0)
(br 49
(pk 6 34 0xdbef2d9e0de1894d7718dc0e59837450eff82ab66783e04446c9736d49d2f49be5bf1846f62f5ce2416a34fa0c1314ea0ccbc140781952c4c347)
(br 130
(pk 7 17 0x1cc69436a91b712dde77312bd077f698e6bf83c7703cbcef5b86429488bee7244ab77378ddff22c0f053bdac03e44cfbf819171d470f6195fd0736b545d0ee306ed5a6b31dc14166fa9)
(pk 9 42 0xdd853fe37cdc159e37d25f327dcd8e2b30a1a31d784bd2633db8c6ffb0aa8abecdc7a09c37ee1fc6c7a0f81b43d2ccbc671e5254dc8f4e6ff9256c1b895c8ff0ce093681e1974b652910fe8456a2f63d17236848d3654b1cd6a237d0b11edce3245fe18659236c28943312ff856a5bc7a35433e03c6a9569894329111a7c6c347d89f9862d58e6f7dba84b119ddf74674b1ad18280d3702b2cde0600cdec4cb46022ea31f9a4556fb02b8e8ef7014bc22f862a46d460519bbcd2b36af57986e05638ad1720752c63f30d7539218983433b67a552bcddc056f8c5318bd4e2cb71c54181b0e4a92a5f03c4a1935afdb36a45bfe501cd728ac2ddfc348b9bfe667922234aaac089a8c0eca119ba1059242586bb8861b8716321fb06924df35cbfe4b8cbccf0cee40f07c38eff22578182bfbb9d47b714e38520ed3a912ccbb3903c8b3692544e6c715bfeca42a35a32a586d2ee5fc3464b53ccd651dcef522a3addee54fcc1ada456c77bb4c4b7cc3d6b96a517518b5bcab756bc06bb37cb1ceb724ebdd73bbd4748dfdbe5bf18eeb31a828f40c0d871acd8bc1ed9ecba96a2d5c9d546e317a1e2a0d39)))))
(br 155
(pk 8 28 0xdcd990ca53377dfc850bdc0ff32cc3cedceb079852a39d65b7bbbd175563896e6d8737cb7578c3611e0737fd88659a1459d21f755f68917efb066c29137edcda370073db6eaf3bd668bdfd0648aac98cbe1e6d4da21148dd0eb25fe912164162cdb8941b675f6334dce8a5f828fc3f2ccd86b7f7d9be59caf76ae717b4a2be65a3d45a91462f2485a84d6b91ea5281e3d7e27cb1c5e5f4aae7438973a5582e8a2d1594b07ed2c815f308e447ccfbd93d365640737f2d365ff67259c710b6fdd2c29129ef05e12fcc7b7a078571c979bee44b4b9f08973af80f3d5789494b02a18e97de8e22d4bee0039bc0a5794b3e6f720eefb9c43c735e9094242b07e98578a45a16ec9666af145d9d694c8263efc23d2cfc35bf88c6eb7615dad9226f98be1a87452bea4bfc7cd)
(br 75
(pk 0 0 0x0)
(br 167
(pk 8 27 0x9a129e9674bb75c6680dbe052df57b0cdad93aaa46e7e0318099fbb9beca9957afc579ad625ea259bc6e9f6cd5279a3cbeef4d123336667b12d18848ccf754c510f68f5f4b31d2094304d6cd5f704c18d52c3590a80f3c2f8a7e1267a49087be7b11885c637ea37b0bd864a152eeca8ad99f87e79ae70ce317a19779166cea25b48c67c662c9697d469b84518bc273afb4aba58673ab6556b9dde5f36a3c5a9f691e2af5ce8a59d4a6c711527e37451795e3312b4afc157f)
(br 113
(pk 6 17 0x32e8ebd3536ef2644744b2856e016af9a5e2c8dcb68722d962f22784e36d0be8e7e2cc784a06ed28fa5ff)
(br 195
(pk 6 18 0xf4358819ec857ea74c914f304d5ae7156cac7c4125e78cd8639532871784aff3ae3196f7edfd)
(br 209
(pk 3 3 0x1b8c5e91)
(br 163
(pk 9 29 0x1ebc49ca2e5796db2426c8f5d522ab272f70dc06b67a6bae4163d59d63a3c928712cea83c232e033bb0a11e8e642efc588d64d7d48c22757badeaa3ab49a5ef140d45e31e8c629786ea901fd8c311ac9b5156e2be3d96a722624d26184bc456873da0c460b59658bc135515ff60955acc12376217b7c599b456cd8c78abd1739becdf5ce52c6e3159b4cfbfa419dc4fc1cc9173bc292452a25ec9b36cebcb3594fa2968073debd483252039164bc0625244cb38f1b3de14e742d69aadde338b9d65b30ce21e0e3fc435cb4d9b74181f129ec2d7a6e05d56148d088cfe23183abc77af5d277ba582f2520d2bd072260beb4839130ce579175677894b291b9ee5796e89bb9de44e3c07aad882f15f782ef5a3df30520f8718e9817192440de255834cb2cb8b0f5b710bba2a6d9d21e5477192f01956876505684f57f59d45f11af066dcb25ea20d7f5712850b2d9ef94832f132a153a2a0e17e79ee5b7b29c4dc4903514bcb2377a2568b1c1a17f8a0e0a4dd964731807abd72626ef34ad99ec16473a439001c8359226d7a2e375ce4fb291486ccbee78a0a47b8b565adf12307517db4b7dd1e69d981e032961923cabd93a969b2af05289c7154cd)
(pk 7 19 0x10639908bca17c5c0ecac5c6b70bfe618a1a64bed985cb757b2c48c50e436cc0d3d57e18c5bc63e21dc99cf32e235faca3d08676740c3d612483485b2c50652da4ea4e4f717b8e285ff8857e11ea2bd0bbe65a448f72186a9cbf7d9de1c42cf069263ea315e5e69cb45b187ba66dfd)))))))))))))
(br 159
(br 156
(br 161
(br 175
(pk 8 28 0x95f4b69fdc0e6b4ca784acb90cf6cf0288c5ee30f3953245a9d05d9e5b2739b2d3e12823cbd60d4c9cd3e1282be8aab0a756ca5129b6cd79a3904aeaaa19f18b62d90e385e21b03a8c4f5905f966efc2fcb3e9b353118cbd44916f247dcc66342079ad562f3acf64f6cf3c2e89fb04cc8fb65890d770cf99478a507894be9fdeb1d8c71df312d691f0d472a24f3ad7f8b8f38462cc4316b4328d59460b2d9e55e3974c7358d7567655fcca523b359b85ef21165e3b2e82ecb3e9f20b413bcd917fb1d)
(br 178
(pk 8 28 0x651207a1cd6cc625eb1d90ce35d02bbb1d3f93cc5b66bf81267f3413ac7d04c38174399b11f579cf86fba097b1c276589fb368ec4665994bc463f72faabd6c71283c4dfd9fe14a244aa621f2c4af59aca6bfb3a27a8c175db11dd114dccf60965e7c989365a7a1c0a19a7cfd1bb66bfbe675f1886854477561b8ee876593d89d65d6757f05ab8252a3fb3d40c62ac62ae3b2af8cba6b031c3a0893ac7393777cd4628570b0c466f90ed7425d562969d1d6c94309ec41eeef58174447cf66fad0c5de3c1b8c22c4177f452729e99c2a47c44bb2fb85ff313c263625751894bcedf73f4a2ba0b2f3241e518f0dfe67d87790dcc46f0280f577cdaa127d39c3e1)
(pk 9 26 0xd3c8763d4ea6c05b5931ba29f43b4f058ed88873d4e8d7ec8f8681709916df71adfd328f03f286d90d8e5ce8291894a794c8372d58f2ba0dd89ed45843a8e67f1e4fafbc73ec3bf3049e5b645c75ad2e928177e69ece89ba75948b1be7989da7ceec20d1a9384e221f0fb976df6d624cd6598b815f624ed15b8764a7d9f710f89df313d75858e2ba7d440a591f710f89c16f2ab3283cbcd3fb6653589d84fd2ce741263fd81e88b5e0989413859d37b544e0b7d87004de57f1e50cd4b2125728e7574938b989d887b62ecc9b61beb2f9f631935d9ab6e18b521c7a7f4c9eccb0de7c5b7d0354ccbcf120fbe5ab047c9c3fda641706aee6c43f5825747d05d08ee434fe45bd61ea2417779d8ae889dc07c3aadeb79511d66fc721e3b478eb08128ba7c9f620dca9b3ad858e1d6b60809add117db6653b4bb57cc5dd68250ca5e642cf7bc8865bfaeac7d367ebdf7329bcf5bc9f6fe7ad7fc71f7178224ebd6c7775f33)))
(br 157
(br 182
(pk 8 33 0x3439989c0f3ad4ea7f779fabb478ee8b9f9aafe030ce0983f61044bbceb5fcde5727e5df8839eb9cdc41f3e28d4ec3f750299d0ce04fbdf47d84d1b3e3ba0efb0b003cfdb7d8fd0e45e6d3f825aafe05622289c48173ea667825f5369303d7f3ad98dfba1df7e25d9bc6f123b2ba0d7e03e6e0cf6e349b9f0dd880f8a5e2993e9e05178077ef60900df30ce333dbce3f00efca6baab03ceb77a0a7f09dac82be8f36e0e20e7b50d4ee262e359b049ea33c4fdafe20efa3b43d3e9b03ceb5fc0a822ff11dd3d08208189cf658349e2f45ceeab02a7f469d6bfe91ed6e4f80b7743827361bc52f27d4d1a1bb48979)
(pk 9 31 0x428af112675f5844cf530487429611e333ead0ed9824cc5d5799e338fb36d54fafe8241d2558285c7319c980a9ea2fb33a05b62ee1702ea555925d98dbee245e459f38c67512bc7a93d7f4dbed0e83df8fa8395e0b8674723304d56870efcc45c8b43a7debf104c33beda5d63e81321dfd1e6793e8382dddf35119866cbfb33d094c8b8902f799e7d573ef7dc77ab3ec67ad3ec21f458ea7f07dd7ecebbc503a0b07defe77719797f420ed11fe5be1ca2e7b2eee2050929f7b6fd64fe29bac135fd0733d5e21330b819f3d768f7d97feb22c5d774fe04e08183f6ac0a3a17885e4f6ee516149d01887f6125d9988657dc5f843b0748cf75b3a8e4efe2be4790b4883f341dad217acae238bd77f04c86ce814257145dad04868cfbd7c77fae2a7f2957e22d1c86741480ed684bbd69fc0c22fbc0adf70ce9fd7eab0972947e0998bd683a0bba1de2d63b0af0bbec132966940f4fe3322612ce94adb3123982871d83396efa5790bce330756eb9c6fde82057733c12bf560487588197f67825dc0a1da099b5b5))
(br 173
(br 130
(pk 7 16 0x67d59ac2f75b1c4dc38482e732facafc19c873341cc48aa514a8b3205da973cf99e2eb6a4c8b7df14f350ce8ccff9a650e2302b2dc69f46dfca3468147e313db5ef26749ff6a89fd58acf3e9159e249b69a26aa7e8c6789578abd20a3a4c98afcd53e8ce9f351ad4a82876903)
(br 121
(pk 9 24 0x21d067c87bf8a5d7ac75458f8171113f15a944d6c63cf379d2ce23fdeda4dbecf7f302eef1784a6d1147df64e3bd4df40b8cc82bbe27d8a95e2e95e15ebb3675be645b1cbf13a3e65d3c3a2eb1cebf115e1a1bbee786eab18aea227d2bcda21badf38d1dd06c2be6f594a0b0221d299d5b2c7559ec4613e7a8bc4f18a7e02e831b88705e39e066791fb94dbd68a5cf89ece26122fd9ff652a8978e7633ec345d7d33ca50333d46fb129ae870b956737d8354c330be6c241a37c07632ddf5aac80dcde8e705a0d3e53fb337889bf9bc4d58ecc66b94d3ec49bbf23ea51f79e673aa9f27e2b31bc44ac74f1361a65c33bf63bb9f6772ce27554cba29e2161245c388b2f3777fd9ebf9a89ccb89f47961b56e9b4f2df3dec078153771637939d7ecfbaa8ef46138978866d4bc8d4d89c3f94c1661d5507663294ea3be78fbe26d4513d9e06d93d9fe5)
(br 118
(pk 7 17 0xd9a1690bb1e0cd203d51b885f62956a517cee8b2bc4694c2e45886c621445f5073c437acc7d2eb19ec73a885c49dc74179c0ab7357ae3e1f98aac949912835051f2ad1622fedac6c927435f335679eb450789462d612e5d27cd9324582e2dbb9cd712955617c7c16fb870fa4f2984b14dafe03f1)
(pk 9 26 0x47c7e093a4ef7056dc7bb5ebbf6f387f33db4de0cf3e0cfb5b066ee1a210b1c63777533c7e21fdf5467e193e3919eb21381a0ceab765c591b728cfc4c2227dfd4a6cb3cc22b28b2fd9e7ba98a67bade7cf106b3cb6756a9649e40e4347c2cebbc66a251391637295a4f77cd0f149d072e8fbbbd4a5178c49f3c83aea7d962f6a71faccfa241e3913e6d62a21ac71f485607037d68b9f8d4fb0e3babdf60fcfacf778d3ed562f295c6578e683a1c5ee320f1aab1dd5e823341bcebb7e0439d3d887eb38d5e87355d772fd0ff62a1b9322bf30b8fdb11ceaf4801ec5156e177715f7e5f298c7e682174cfce5149cd7501ca50fc5b174fc2e83acf94cb0e6784704a6d2bf6b031973cd61675d839971c57c151438bfc467c5deb09c7ef991622fa8e5e2231dde2af20e90354c80735cd65301e1a653f32f8a0995e2f5ae8188a4f446af1452f1f22505d8e17bc504fb6bb13da88bb0703efc733503ca57ad0706a8d585e417cd07e320e068378bec5b7335c16a30eb224eb))))
(br 177
(br 155
(pk 8 23 0x772fafde44a83414ce95141c1a69cb6b59ea3351dc5cc1cee7651f58b3b7bbca244767c6519dda99d690723527165e4798902c5e832bc575351b3d969e4534b1cb66b120543cc2c77914f3cbe19c74590f33689555f4992fcdaaf4db2dad04e7876fa276110befe8f0753c12f6095922d1814bf762bcd4f1cec3876a30969f99a45789fb3c58e875d9b504ee7ebe67ce3c3b759ecf25dc593)
(br 158
(pk 6 15 0x84f9179a5338ece97c33b2f8944cbe28e5960bbd70e41c59bfeb43ff9841effc4fa19d32274697e283f4fef0bca63497cdb555619c7ec69a5f4be3a13a2874fab1b5)
(br 167
(pk 8 27 0x4efad57194a2f65a8cc40642275917a8543ba2ae2bfce31bcc79979eccdea142cabe8c19a97bd42319dc518bf48782a879579cbeab450185cf3beb545295f043f588cc57ca9f50fef12018af3b04be94af38e866097d0193f28a2b20b0efd8b742318b36198b22cd16262c6d6c9654633578b3de28c2eef35dce378a8df0459ca7d9312bde09d89ee528bc0ac2b27d6508564a62f127b79)
(pk 9 28 0x598e5e2794984887ce3fb4115c0e219d5621f8a83afe6fbbd6f93320ef980d27449bdcaeeb37dcbdde189f243453cb3a2ff106afe53658771e331f8826f98bdaa8465c9d1859fc4bb7d65be624f63fff64e0ce79bf1f515bee8e20d3acf917b2df35f0ed8e12bf457cceb3db2c1a5fc2e82993155e93ee34cc6cf7d2cac0ef16757f27a9dc72970b99f267ee1a7dc39c73613d9e07d4eadca57d7ee0d4ca6c388aef6296fd9606a9926049ff9eaaa28a37ea16594c19fc49b7b3553df25f94c84bb49bf50ecb4c9ed9714de40f2806fb1660e4f3aca755e12e06703316ab41fd641f1d6867afc16098d3b315d887d0ed52785db4a7ed0faac3b09b3a876a8675fdf45e0912db9d4d94c9eef3f6cd9619d26bfa8cebe3ca077a4c4627ecb2b93c3bc70685f9dca870c61a510dfb1a574790932c4631c415593adaa4398b2c0cd5d2bffb05e4f2bb2de73da8cffac89f4e8bf42a7950ef231f3abf9e5323cbad36a74c4f6bff12bdeb33e390ea0e82ee20ebf468fd1cbe6d56b40684da8786751a8bed043a0a23))))
(br 209
(pk 6 23 0x1927cccc9b8e44db535b1675ad4be2cc6458f37cceb639dd5e479291cbebd6030cc86be17de5f3bf17f1e956d009c105c86c22703da8950701b1d7ef5bc4ee4c5f8d0ced24299)
(pk 9 36 0xf1d29ff28263cc9913fafb1c0de3173581e8399cb13e7ad34f79a5dc4219afc522e7e679dde26b8f12698e52a2fdf8d73b17e8a62538b8c40d9d1db2de706b5a77bba551f261f97df403107ec35e2cebd63a656d0eef5b3a57473de3b7cc7e993169ab3c8da82034c9885fe30e19c1d250dc038e53bb099a3c63e2ef1f6c419e5311dc5d2aef3b97a8f328e3c4ff1933c56705e70ddb4f19918be915e4beceb517c311aced579ebcc0b99aedf62fa1be635ef0eed50887f789e766245aec74a3d96bc379f34cc8fe091eda55bac6ab3ae74386712abc198eeef3ac7706b543f9f94bfb119ed7e8f3e6063bbfe836c81e9fc06f99d63f35afd8a5445f2f89b46a2f8a019ddad0ea397ad2a6257bc6ec47e53b23c83de5f311f9e4eb5fd11a8d63a4b264299699b0c72813e2095158c52f2ab69b438061a51a11786203cf1de10cf55a9957ac118b3f6746a9fbaccaf204c1c720907cb56209ffcccfd241bf06b93ca6abe15ed26944e778b94a8f472873bdaa54767b8d58a6cbd47e75cc8d47e4a7d59074d4141644f26cf2bd1e0ce4cedf33c6641aef09d8e77d269ab28f0956be49a2dfc10cece814f27dc9))))))
(br 174
(br 175
(pk 9 32 0x7d1571c81e0b23187fc2331dafe75a6cb67c9275da839ada6ceb3c17639560bc0a79d662cc64930a113cec93a5300c1d4e8c2b67a03c700f3a01e78e6ea1cc85140b3af25fc2716633ac7e627524ea0ea74f97dcd9f7281ff093d9d57afc15e21fab19c15fa0e9b674fa3bc90fcea83090bc83ba9640a3d5849457c902e452564b54defb29a0c7a8148662a753e3fa0b3b3204fc276a32bc7f0eec0ef5aac93a536632acf9663d6a0e41d4a27d3a757f4d692a5418a792e3875eb507bf229d73c42613b6b54ebd6ab3eafd44af119fb9d297639cb7970b0c8657ae7295eb24e82e628389ece813e556cc612baa8907d6876a6957f664cac7fb063dfbac3221f2569aac43959e37e0e252247b87f826755634dfa12a94f6639e45ed9abcd3991e579918c17252618e258c751cbaccc7eb3e84b7f26408c29e3267487cbfc130cd81276663c70183e4ae97e1ed7fbf2fcaf472bcd46bfe7505ad6a874faab7f57410d5ebb4e87b8f7bf27b54faba88b5f8e5999243e7541c55ae9ed073ab1d4697dd1c5739675fcb32c8fc6e6270632e76643b694c53e41c65dc033ea0e5d8149b2f67a287ddea0e01e6355e129bec5d125fe09d6ff)
(br 182
(br 115
(pk 8 24 0x42ac89eba0933cc2adf1d553c84a0ed35d20dfa3bf9cc7d504dd9aa2eed9fa11761c1519f856d97f1fae4567baf261882d745feb916bb9b11621137f8bed50952e79698fd6e62858eba572e6ff0581fd76ec058257ee53645bb5fd6cbff5cb90fe8f96d6e7bb43eebb6cbb594f174270c6387fbb65c0b931aa173f8405b31c1c19f3ccf71327fae1fc9efb5331cc4dbceafe937697cd5d30ce3b25)
(br 160
(pk 7 24 0xcf1e98b8c3f96d00e67fdc19ecf21edeb5c36a7a7f1c2402fc5e38ed4e9ac93a83a109ff7724f0974169b66ed05c47205ecebac989fa839f235c48fc33b1d0a4cb32e49f9e67e7421db419f3ce1)
(br 196
(pk 8 17 0x27d3604eb479a9744f00e79d4737b79c879b175642f53934f81311b96486ebb3a330ce8a7e3ba0e27a9b4b0d69f3227a7d9f7f99e179eafdddeab03a1d8e243d4258eed454194b51918c9b9f1f942a9826ff43ccba109f26c77bbf903a135e5e8702793b5aa19ccb9f2e643c9eb63c9aa9e62ba6a8586e428a0b49dfe05825c5ed5428a3f85dbff3a5fe79fae7eb5126ba0246351aec48d5335ced30cebcc7aa65467918c5090acfe1)
(pk 9 28 0xc27b5907f5b9a93cf65e01d53ab3a01db1ec9ef52622d8a1c2ffb0939bc2053d94c7a9379d213d13cf516836aeda9d22f0e7721116f27e99d6b14637f14a5f8388245b13e46ebfe38ce9e58cc9063c338ceb13ab66fb45c2710fba9a389ecfc990fd628b6aa0b6c3f8f2f867eb91416531f9edf67a24d343b3a6966abfa0e19c542e6ec37410abd2f97a0e058497f54ae7504a98ffe18ff0505416e3457922dc4b6fb398794f421297e6c1ee19785f8e69663ea8854b22c1ceb060589ef46f93143e80721916279ea99c936963d85cd7e389e196265c4f0a8dcbc6225a717033e0224f356a9d4f59d7d9776f9e1e731faf3ef56e8222f3f849b617b30c1985078c73597d9844b3c9f938797411705c27341d9e7b0ccd484d287f3df5487759b16f9e2f7a354f59f1749924ead31ea87b89370f045cf93f9dc24934a773ab3cbad31530c18c4eebb69a097e293ff624f089011066ed7eae743c6ed34131022023d4bf17454f13d4eff))))
(br 196
(br 153
(pk 7 20 0x164bb5fd44f645affc2279ac98372f9f35aac845dc34404338f55d91612f9e5161831aea9d449e78e8f645c22f1b85e32429f368d602f5bc88a5ed587354323a0cc1d199d0670a45d54ce380b49e79d48b69a7d76d57d33cf20ce3a0ddc49a392f35c3a3d493a014f41cfa835f)
(br 89
(pk 7 17 0x8a1316fe0a573797c09921fcbeeb15e097028100e4b1cef3217a645d7ad7cef9e21e4fb402b6c78331709f26cf3f0145e5d625fcc72f02cf84aea2786e5e773e4de1fcea032cbfa792f9ef463ad1ebf93eff)
(pk 9 27 0xcb54ea59272f39422612991ce529edfd0951b24b2797fdb58e745da1f1fa6d0502ac21d649e4bc6e051e5ecd9eab1ce8bdfcc93aa7d1605a28254c66d0fa2e053c909ee0e3dd7fcf04ab28321b1cc4ea9f67cc825ab67984f286a5d3e120289716e0ebe0be876cf3a1982e872522337cc98e8e717e4c12996a4c812658825cb6ab43bfa4f41afe0253528671393a4f190be531229dfbd65b0973a93dfd048ebb8cee7a1d070970cc250afcea67b66b70716a67e39645362930cbe86ba105a3916d245ba2118129885f24f7f5ec42cf55af333ddd1cb1c231d310ce197f405064f2f0287d6aaf8bd06ab5e6231892c808aae7419d4c866a6756733bb341cbe59c91b464d355a4d07758db463e908710a65949b5625182946eb147b5796573bfa87649ee64d9a84404cebb94abf1be220719379c0a7551986fe675897fc716465e47b49849fae9159d13cb3097930bfb7c9b51f98bce754f8d414cf037f8be6142610217a9483c38bed6ed17e3c83df8fc2f8119c215d029fa750ceed35b50fddc936201458757949928da5f9f9b)))
(br 210
(br 105
(pk 8 26 0x1863fdb7845f9b1f8145bc975f9b586162db3c0a4c0ba300626672282c3fbd88c7c9856d6e9b12bd33fec5b36cdb5bc711816ee8e5a603354659250e6087f2fa11f20f0df9b6784b7e078061e5e614b63e709d5ebeb8430736d88b64a9b4182cbf69979464c43d7144bd07042f7b09942b62b97e13fa41d7e2507f6d71f2615b178971dd9262194797c8b03d1c88b3341c126bb649cd99e7e4df5c5b021ba6e64a21209b74dafdf4b70320e25472db03c322cd7c190103c2fedc97e953536c1e12eb4062bf4c434970bfae3321ebb8220cbc661c4a8953)
(br 98
(pk 8 18 0x3e97546d32cd5e19c058e0b0081932029376e751719af99d21f00cb32fdfe698674ca2ec74a8cc06f91f4b304bae4f95d2bddc3ce98878119cce48f9096b43ef8ed51dfb46e5ff14338cc07813caeefc76aff198675198dfa64bfd7e085edb5197f6eea0904c136dadbf08c33b5a7703976b6d887fa99ad473847c84dfe41d7c5b5c94d85e4aa8bfb6bf0ce7c9dc0f75df4411eac57fa65da578671e4eef928c1df65f472cc61d0b1151f613c978fb9c4c8ab63edccdb5)
(pk 9 29 0x31db4f22eeaa14f8dc057fbae7b4102a6d0e7a63bfa3fa65efe4d98c325e3fa844a6a12e7a7c8cbadc1c7b2fcbc6f464ce2f1d2fc1fcbd4c42be2aaa63fa7732f3e663f594d265d75d92372f20e1e235c9cd360314d925d356b4460bbf22d070957e7d35769dcc5071b8f76d7fa09afeb94d0877427539818d24be874ab8c13eb2640d7645bfe234d82d46b60bd0a1ca63b8602dbe4fc1f59cccb8dde9bdc699cd75c8f605b8b7ad6b521ed2c0b9b094181d2dfad1f39e19eed930df4462e9048e588fccecaaecd6df897d67c808ba2f65c9935ebaff424caec8b2fc14466f6aa6d725185a0c42240b7b28e1d4b27d0f2d88d467902dc5bd0902ffcf596cfa3f9ad0bc614beabc59bc2bdba485e98c9c9557b8c41417cf9f492b385e3f84647cbe9d189f507d7086fc5ed70c47a5f7e9941c8b2fa7c2d4e8887625fae916d31faff04af9464c08c1e6bbd2497ef62ddc9554580b33b61281049ec0d363f5f4012eb6aff49ea8b3b5a2522c3283067163a63b0c99db6635fe83012ee6c50f93e8b7f4bcb9331ad8bc8b0b00a2fbd2ee4e097e04da033ebc8db9f18a7daa6c067debe1)))
(br 203
(br 105
(pk 8 26 0x2557e231368b2976cc73f21e0e7b0972fc5f335e6bb22d1c52a7964814c5b3a3fab093abeee30c18f15e3f190fc79a6d2a599d425d9d990a50ca0e9b22d47b62961ce6423f1cc8c12e9b9902906295d76773cb1264abbf25048c725579889bf7ace6a5d327ac9325270f1e66cbf839765764c52fddcd6c10c827eb45ec2473ed998a5d5e2bccd7c4f1e66d634915eab43d073b82587e3925d1c526533f7f4752fcaae8c7792f94cf6a32158db643a6e4c83850663d7)
(pk 9 32 0x19d0c73a768ba2bc46fb5c81e25db6f7e5fc5dc630c586c6b62dc7c5b7a8e43bb6214f269c3c63afafe0884bec2bf76cd895472bb071277e5f2e98b4aa38a186b4a50971283aeafe3d517417697e6e430e81c505e536eba394aa3cc58cf245fd5b581194cf46ebb75d92951e6af045b319a096e9e7530cdcc866c72109097675dacc683b4d1e02d76fcc5dcbf675eb3119ca237d5e8b9f87b64dfbe58e576c9eea31bec466d53aae927365f98cf88c6798d2dd99ed53702bb57390e6ddfbfad9c11edaacf7acfd7681433458f35cebb24e6dfd674af1718863b73f3255bb8fd64c3cc58d6c122dda99663313ab8cda9f2ff3aa37936c835662cee12ed997464c219ccb3a255ceed35b664353a83b3198e12ba19c25d56be11743dfc10ca1e0ccf8be33a6507676543f494058b9f85f4d9afd66fa0d9d31d88fc33b6fae412fb3aa755655df97f071295ce7ebb4ef7fc5))
(pk 8 21 0xc30fbfbf628b8dd3631179764c1761cbfae24d74ab829e55afd0f8462798f6a416b22c62cf607a3d56ebe4957a64d8258b0aee64192fe0812ac49722c165e53252c67e410319ec44ac2fa5191fcfbf2ff096ea63141370dcdfa300a4a0c48df0bded1f11baf268e4127e2d8193cc314cf01a8c9e2f129163f4cbd1dcbf628375cf7ecb196ca25f36618499f85f5fddb))))))
(br 102
(br 161
(br 151
(br 175
(pk 6 18 0x61252f5d8c63b4c99717dd56374f188629f8487c62d997532c2616f0ad2903689db9d13ddc249f5d9bfecab65bf1850a94f1bfa4c9744a404c2d6ab034644a47e9c4fc71d)
(br 65
(pk 8 25 0x4fe147da6bfdd97cbabf9d8f7b486d509022e8558b00928b9ccc3afb76d38338e7729492612795f371dabe436aadcf96750ea78b8fb3baf81ea769b5843dac795024ec3221f4f916c76751ca9df62fb59db2a3303c388d990dda37af8143a55407255acbbde2e97c6b2fb79dda6ef5b90cf310fdab9dd60f2043a01eb8cbfa5b5b8dcc5b6625699dd4074d8389ad881d8cf28f363a1dc60486ceafe559369ed303d890eeb35974ef7e6510ddf73b2713e95a662ab3bd73e1db)
(pk 9 29 0x21b66a75fd7ad9d4723d458049c66535fceb3e53287009d8956e77358d60464c190072f03b3aa251869f28e532fb3ac0d95074cd7c6149a7f2e9845c5411124daad969cde7d99ebf2fc7dbee0575ddaab698ebf69d8cfed0663e1da3f7993c253323ae325ea3302dcebf933b60476814be04de75a6443de7b63e5a6a7278efaf845554e0b316a74323bca23efedfa392cc322a6da78f20a21b6fae47f4c80775a64beed7700a6465dbef2fbb5ac1904c7cf4f2059517f95a6db3b9ad89b974170c8cc093c3abfbd6ce894f91e6d99e4130e07a9c5fc6594f91e699d9d772e7990053b0299ab00807ae5b12b4d567ca9d338e675ac6be64993b36a2afe1d7d8556e58c78e3cd5612775d06794f9674037f00a7df84245b5afcbf2a718dc3a5d45d1577de11fbf3f531864c4d56ed17d4eafdadd63ae669971be6a2473b3c042aff8671593893efa522cce5d77adc249f770ebec8b46abdb029cad3097558ed327c81ed9adc3a7735898cabbfdf8d6b76986680edb62df)))
(br 127
(br 153
(pk 8 23 0x5fd468abb0bbc2c702372fb2c9ea73521dac11ae8ce8c9cc743d674a87dd560b89c76c24f00d392a93a31c6729964f5f1acc46699f58bfa73e3cf464cddc78463593aef3c35dd94a6ba1c0ac2984eca6ffb3d64080f05e7879ff592baec6e1dc5d3e2eada389ae1d815e64aa94f5b319274d758da64fe38c8cb5d415d8dc168bc3988b39663c82d44f01a7a21dbd6a73bb2b2d9e7b510591f51215f9b)
(br 118
(pk 7 18 0xed4efad867da6770833ebf8e4f2ae1c4f616a2f9285f3b6b1ad384319624135a9cbf2a0aaed4e0ba1da6335193cf533a2ae9463769e78a26b031e15f058098cd9a6029d8ce3ce962ecde9)
(br 167
(pk 8 28 0xc51f4db15290a5eb05a9d56ef1d98b255acbe6e8f18cc80894a2226e880f55afeef614c5453e6e0b0aaba28fd310713ba3c67465d1751718a8efc04663193343e760aa2f144f9bb3c57b196e24165bd12fd3953820ce7d45eb2edce37c84be7e8776074523f4b99635bf57e7aa9d7382c9ca31d80536c5931b3abf82aba8f19a88262259c88a6d88bfa32bcce4ac7ca2bfe708513197ee31541ce44a4b78889c538a5d59)
(br 181
(pk 9 28 0x20815a6992ea5412e323343c1ea74a553b3965ae74a974c58ba76174ec64860cb4cbfbb8287ab973ace2af241519317dc14192ee990f8cc938c163e4569a7c8b933df8a97c8b8c8134347c6f445d91b09920a10e949b8d6be1ba630dd671c4dfd263219c736fd1c62a0880b3e2bc110c0f7a17cde2a12ed84a6372e7410cbfe2a246f99d3f55d068c0289d7e4c68bccecf4528cd9eb0a3ed99e64aafc8a11ccec2ae419b0902259d9d622110ae8653ea3639374415370569d2a1b9084290887c543ba26ce0a3f7e514d865897e9f6589db3022a2798323b45c089adb3b9cb3f9c122345056ed643bd3a3d59ec703c6257416742c82be6573f407c16790a2bd1807c107cf99acbeef559faa321f2af24bb7ed320b4d574e9e32a9d9e0b1297c9e4e10f8cb4d8e09498a79da884e9)
(pk 8 23 0x27c37d29e190af76ba2dc5410d5cebd26952915371f4a1603d16a70ef4c3243c9ed3316ba317850de7ddc3b9bb5e77bf8b8ecdc15878bfa6ca5d26748694ddbec31dd4c3227b16ae937ce093e87c78f38a88c87ab9a4dc3ad5e0a3e8c654f0dcbb61079672ee3e32d3d089f4605bf2ed3ed28fb58c6303910d8c8b52e0b698651ec477a072ce9367a8df35d97ec4b2d981622198ceb7c3be74665fc92ff49fa375747c5b2bc5c42956997466d30482c4ffc78917f1ee3aac8514a6fea9c63a59e9e88d1)))))
(br 121
(br 104
(pk 8 29 0x4ce02c9f09cdefd450f1575db71718c621ffdf3104dcc5a237993ebbd786f4605a9c0f0c9ad1135768aa562e87931975ff5180b6dbe76e744cf8e09a5546ce84390fe3cdb3501c831175cd2dff298221be1c905bca3333cec4277f53c37cf10eeb03731a5207a3c9ec305a19d699d7798cba6f14a4dd8b7f66c696ffa0ac86e9b5d9c5cce4ce9e1366e4f9ef384eb2cb124153737d85096bde729964c34f6b89b87b93fb471f)
(br 74
(pk 8 25 0x30ad50ebfac60b65aecda99cd7768099e1bd8cb20b369db541d27c51fd4f352faad2a01f88f9c4659ceb1bcf8199f1509f3ef3965a659f6c4f439e71d5fdda15016da721ac387489b6cbe4a8694ea2cb38bf9e2f85d4f3631e29b46dcb1193d0f0ee8c3b373b69c8747809f20d539fa6b3e0143eb8be45c0a3d867b4aaacba6a08c0974d4d3cf3b08e1e0b23e9f5522917ae1d5ca8c0fbce235d93c250f1bf18de33ab05c76f9852fe8dd897cd6c747bbcba37997027ac13d9b8c6a2adb26dd62f8eefe0143e48d54eab27b8d96fe83c23d3bf)
(pk 8 26 0x122a9d218ed94eb2fa3fb4538287bce2e99408cc9e01416f2081f88997b48fca9ec6f8f2558dd86671c137bb5a8631f1b57c059402a67a5ddf808e1c8cbb6bbd30561e4fa3ef6cf1d714dc3127e0dfa3e3cc82de5fc45da1be7e3c4f7589fb60f30814501f550ea9747145c1a4f3db0bd67c90e0dd990fb601a74acfa1e4fc797459c9c644917de775e7d0f03c159547afceddb2632e82bf3381ccf541ddffcb219a919edfd24bd61d32e8a4fbfa9e32c8f3c0972c8c7f0dc239f8f86fcf0a8361e4f8cd77e72fd96f46b327fed55dbce374f8659633555fd27a32c8cace8264343dae3167466463471779e82d4e8bbd70efe895113acd623ed6d376af83aba5dc7881dfd2700df9865f817f41e0a9bcc302ed4a9b4bf6235c6bf59d82da8278fed89)))
(br 109
(br 181
(pk 8 27 0x452631be2a3cc356758b28951771a0b2c35ff7331fda67611290abdf82c4c603d0485f77e0b12b0b79a622dacd52a0b4391ffb2198864664e3132c4a872b9bd4d858e762bcf8541621f7eece84bb2d9ef990cfba2e0d33b32099aca3a73eda921cae816b39f72ae94151adbc4ebefe97e2bfd84fa6ab0597c31bf24a2b0a11a9d83b576d108548e2c68c9f31a25544e570e97df6deb61390dfd6397cbf42fb698643aabdb)
(br 175
(pk 6 13 0xdf5733e105434daa716f1c538b3e5d27ddab18cc443e83eb32cfba767b1c76f993807cf928b652c3c03eacd65d1da8a9c4ad3bf)
(pk 9 31 0x1f210c2cbe376a999d2addc69947bbc33cad58e5b86137581efcbf07c39d281f2f96c85fd22d5c2bbb9a8f322c1675ae77ae9c5b53ae4cc8492e3593543de7022ca5f554de9f1649cbf99fecca53b53adebed21c8fb52518ef9059672ca9c4e12eca5f1921d7ecf3ac0fbfa4582d8e0d0de9c33191d8b784be2ff69f732abd31aa1e11c78e91ed602757875fe38ec43e6a5f7f416416f5d013bf1da9755b1cbe759dc7a86e8487139bfedaa459eb2ac86f9052ee09b1358763aed950c6c61979c8e72f364a8d0efdf8d1cbb48b3e21fac679b533bfa7a6659270eb4d876c6fbd68a3b022bff98540eb4c0f61218f3573576989db94336f1bc5d57c9265ac2a4f80f3169b0964cf6c29999af13acfd82e5655c57ed335e6fb37bfa253b5ac623a4ce48be6b0e9af1615a520bfa6bf2531714edf82d56458f52fd874dfd1ae54610e9293b0a8bfdb358bc38332fd8ac82bda8721e544631e6d635bcc6b3243dce35e48de6990f4bab916e722de6316fd0ea8d74c9db8e21a6ba1d570957d56431e63bae7db4a8bad4de10eff2743f9d)))
(pk 9 26 0xc70e946fc7b2a615fb529b4cdb19085061ed35182d86bb3d1e8d746cc63d19653286832a50f58f833a607464861fd72098951f359ac3cf83ee6b3f4e6397d1f0caac13952e843193597c7a8358e17d8bd32c9389f0b8d61c1a43e02e35cac742190675e5d06597438331de9b1ffea729708271e63d67cd6d3539a8ec1e0530eca3b55876556ac3d7295daf4221a221cd5941ecb4a9ac132b8ec16a52ef8c07d3956bb7e04210ee6c095c5d1d29a8ccbab1d2ad8b5fc04f662019513c1e035ac940d193b74cabc71176169aad3f28c71d05d56ca459042cf69519a1e27a710b5556a343f8cbf8bed31d55a1eaf3e2653c1d4db4d9434bacb27cecaac3d9eee27d3d8ecb1db3d4e9374e6e00766528df3755129ae3765bd63b18ab9f71153ceb413163975a6951d8f50a82df31ba895d4f7fa443dfc8c644d4e5f37d466964d9bfd827192e957a49f3baad4a22693a43e998ff6535189f42fb2265313add46c5805367dcab6163a3913b5feb37c43f31338187861cf81517d918c8994c4ed7bd6d351b12c90f7ecf0ee2d8dfd)))))
(br 105
(br 109
(pk 8 21 0x94578c8be0632fa0df8648208b4c0f770ed7e16648647f2612b12367a2ec9652f895e751368fc07afd5c85fd07f1f2111a8ae56c09e8ae5b1180f2fae4f4177e0cd8c845cabd10af7f110957219bb06b5c5b4587842a8a0988a5b18c61e1dec642fbdf9d91f95058eeca8402513b196a02bc5a8537dc669606365d72ae2b9b818c9223f867a524839ddd72b632eda6188d635cdd98610aae0b4ae790938b9b74ce6bc8e7313272f39a9660a81c3718dcb1afc4e59bced2d1132afcbe1935dfd2d9a8dd5c57a25f963b97ee5b17e8a23ff09d4eca6b49208fc4e3cc9cbce6a62d7a22030ffb)
(pk 9 26 0xeba78089d7d4e15f76bf84e66878146e322ea0f799413d3a65af1e629f0f5cd60cafa5408329e88f18327ad7d4eee13c793637222f5a8ea4f2bcd6bf478163b6a836226c3736bd1189d853cefa413997aea3768b9adbee6ba54e37709debd625278ec25879f805d7db7d9d70ff551f15f9e6ff688a287607bd8a5ab30ddc373d97d1112b29dd9ebf4ddc97e3f8668fb5e4e512fdf7633eee492a150f3bb5c87ba9b4373ca22151f9186ffd88c4e8a167dc18c39b13a783ba2e31fb551150a770593c46d79d5066d61138c8be7b1ba548b1185416f64dfd0afc23b7ac4ea275e1e0457e01bf914273fd50fe2231cdcc749279764ebf2fdd7a25cbaadde40ba55957ed44f719af2775d066d43c8c3b1d4d5a5a1e74ac36927bbbedfd42228dd0e7758eedd74d97d9225355157))
(br 91
(br 153
(pk 8 21 0x75c9988437b94c59a93e3ad3aa5222e01c7edf11153793549f046df99eb87882f29f3b288e93f6313f9544b9c9ebedb28a9c766c6b2e91bb6438435aff9f3d6be49bfe763e947e8fc69ec6267aee63e523f4e3d73252e183008bf366b698644f61354392357cd323c8758e935f24f2419c7e6d75842f729066cc7b1843876cdc24eb4d26a758e95a233127478cd62f813153b29071a3f6130ede784f61499abd65f354ed2b3e61cf4db249c19064ec02be018d20dfe116872940e1045e102793acbe629963826754fa0b3cd69bca1ef2819ca0728b826991b8158d363b3f194ba791faff438dd36993ac1335e1a7bb)
(br 121
(pk 8 24 0x32bfcf0681ec363a9d7e7ac64775d176ecca7fc65f8763384ca064ed2a04d6bf872fe8cf443a9afd3744181e0a8f6ccb1a6bea723fb603e75eacfa89eb7a0cebc7eae8fd3c192fafcba4a32bba897e4deda54bed30cbbc8bdce4c60451aec3295aab13713cab09e4e329b020cae93651d576f241da8bb643937dc6ce911648cc55813590e0c5c198e277a318df7f9748f849dbfa2011927974eac4079eddfb62eb6d05de6dd39ad632dd3c5f5f93958c257fb7877c61d8cfac1b9273c0fb2d3effb093e327a1fceb462992b0424f5364ed42ce7d6e8f939445af3a87f833bd05f33ac3fa855fe02b180fcd8ecbabb1e4d2c3b5ff7202be3f174952a2ee7c640d58f24bb372ecbb9f0b2881fcf3d1d)
(br 177
(pk 8 26 0x20ced0619bb3d04c25443a0427535bbd6015f32cdafc138ec653609a661c216fed875df7823d7f43d42b96d8ea8ce3531978c4bb83acaae41b4adc3a4a0ec33857e252fb6d04aef5a1dfd3fa79657709075e8eea60ed18043ad2dba3c0e5d9dfa4bebf37b6d0fc923e874f20b24fd6a4db082b7e61d37f41de48e9a5be2553a54614232015317d934479876d84a5f8d10a8c19c0ed539)
(br 94
(pk 6 17 0x17e8bc8fc0bb112b25f3650cdba54fd6ab480865f29051af99d74b24d6bf1a4657c1d5fbac1970233dabfeec096dd958aff016aa3)
(pk 9 34 0x3bc7619cf2c70fd8ac6750651f9f1ecd82612999027595679b24d6bf06654bebb41b4a3e435fe098bb7ee52725318b6b1cea9935813ac798637612eab5fe09a64eb0cef5a3ec735894eadf53afd2a4fb52797c034767d1f3693c6ec73d9d76cb9d1f1e63bcfe145d9d4a63b0235cb02fba7dc0e31372721da30327fc6c95984a1d8c8f347d115fb26887ed347d9ebf53b28ecd64f4c95dc6952fb26dc1fa9b1faf433afcc57fb66045063cc9b1dbb04d324e52a5f37816d86fed8dedcbb308e94dc624029e0ee4fcc4f81f6bd863a0ee4b2c3fe30fe7517e0c2fc1aba6c9bca3d9a6191d03d94bfc930a0cd39b5f8ec08f4bfda65a30657f4e653fbb07427edb70f6aacf419d4aee37f45f1d1b9396153ca73fbc60998b2bd66b87f0655c194f531fd64a78dc252a6cf8c2a3ab7adcca7f1f0bef22fe96493904c9ebf0976bfaa75192aa744955fa7c3a4f6981ea7518246ec21d27a9c89a2eb77ad6319872aa4f96cdf78344dda71a987f6144f8fb293f0e2993c3a046ad543f8ee249c45a7265a30b3139e7f5ec44e89d76c0782c899395119805ec51bf55ca893a1903dc63361513b0efd6059ed1c433b2f780fdfe28de43a98dac1)))))
(br 98
(br 88
(pk 7 16 0x5fe32bf5f2e109312eb4c460261db6b24fec136e47c0f58d4c28ffeb993369d5aad795d6e6f9e53c8f80b4dd703d86fb4ab6dab36012ecf2b737312e8068c57233265477bf987ae9b5b1ac2526a736657951e7aecabfd967ad72c365dba6cf5e105b5)
(br 109
(pk 7 19 0xa6cb16c0bb7316dd8cd3c26583c378f88517d45852a298dd976bc1638e0c7cbb07b4cc5ac32f6336c376a23612fb59d2b2c52c3cc96521f028d06ebec34ab5311faff0155b4b1c0f69b55af1b91b6d1a3a24ec68dfb)
(pk 9 29 0x26c6e32eff13cd58edf5f538a2a79b5d1463fd723c1e62bf3d68f9ea3add70d7ae6e4da786f4e4783cc9bf331968fac6d4beeb8132ca33af36be6202518f3d78e2ee6cc5562365837f5ca9ebc72143aed79757ceca766ca37f98a3c6b036316349afb1cc47649d5789b1bd147daf10f85281a323eee4da7a3efcef3dd38bf6aa307bc9264d90f3716d5c04aad2ebea731d302c9ea775d0f29d960b793135ca648d4be6eb737c3762c74197e6acbca4ffb0dd2ab77793ceb136fb63887da67cafc7a8cc86ab5f6bc5f373d7d74a8a396bf3aaed744f7993318d05f9b2dbb59540737dd974c74802aa93dbee07dd7bb2995da4fb373f09e3b6ecdd7c49dd91693a6a52bae07a3c079d82c7f8432e081f7ac46eb9b5ff0f7371f6a9f7067506e7bb1d18871a5fbe953397f849b3f931974f6971ed86a7623fc5b5e5b41bff765752eb72182d457c0f01478fdd39b28ae40f88c6a7dafb08f53cb5c3c3cb0aaeedda0b2da8a0cd2c9f1a623f26cbfb63c95d766202d2db46ac63cca39d3a8ff1c358f81fa30ed63cb2ac0576623f63a3654c7a71d)))
(br 77
(pk 9 29 0x7ee7e5797f5d4440b18b5c3f8d47c1903cc78d05ef5234f54f0951432885c3d63e26596ab378eef541849160b2f8f565835be95021c73f4fb0389e27e537d1f5d8fc6fd7b24249b2765a5667065565d4d9b7a680705d44170ef447f29950c24c54e095dbf0c7193f47c79afe6f579390269f58fdc5532336bdff50ab72cd3eede327c0407e56a3538ddcfd649be6cfbd446eafbbb451b562f99d91a2f8ca228fa8ca54d9ec168710f4fae3afb675d750eef316a7476eb0193b778147c164e4eb35d6ed2e32e86e17c15a6a30ce6b53b1cd98cbbcaab7994fc799f327b12676c082e342e8ec8b3594a0cd1b6c13ca0cc3ccaeb47bd60c93f5ccaa70ed1a8f2eb8cb67b470e1de4955122eb28b746d41a7d78d11916ed2bf6c2576ef1dcfe1012bf03b34186ee33f0767e9e3cc2e9fa0d887e3bc2867eb09dda87a6cf5e7418dcc542c7cefa200b15386719b2cbb1bece7c62d406408d7cacb12866d67d853d47cba61d1272de510edde2237cca656a3d5f323c09ecf9af974edfb9e8ffae092ec0e48eb8f5779d6133ea26a57bd603b72629c27aa8dc4a2259815457f5ba65d7059ed5dfd)
(br 70
(br 175
(pk 8 20 0xeedb05fce41c2841acb13dfd9f7d904fbbfc74759e7621df98d64a65a74c84fda3b9953c07e10ebd6629512876256b257adf35fa351703d2ad3311ff780f7cbb42561a717feeec5de13bb4ce36142417a21a2001fb47bb62ef0b4c741d51a70744204941d2aaf69729fed2a0a1ea781ec2751b89dfd3d6515f538e8bedb6510f93c1d7743df3768ddfdd317fed661081e25719ad32f39230e547deb129e9ed4ba0bfa95515d)
(pk 9 32 0x2fe7c19bc8f9c20bafc4f1bddafc920bb8cb907c4e0bf59179f145e4a1f3d9edfe653a6995f187d6d35704f46bc925b67ca65f33d5f05dfd316982d081321a3408437f09da6174c8063443e57412eddd7eba3b9f9863d2a10afafcaf4aa64a57ac0f6998a35268fed2fc170e3bd383b86aee4cdf059ad964f4c9270ea75fa546e27217f7ec7e8de956da88466f263c9daff0e926795f27c6e86271bde85f79423f708bf3249bd8f58b50f6fcbe01d3139a95c849475614fb5387f27e5a3e3e943586879a6f46e0c610ff310fafb6bb3a505bb43f62e831e53f19c6be7aaa95d1600a0c9ae56e831b95dc64986361a3f7e6989f5fbb5f9a82f098493eb9dcae6a762fe61814587f43b8c9efdc3fc207cc3c5afcd4f41e1c4dbe7a623f059dccba10f6fdec76c796cc56e372e97cae6a01ef6622753a791f0e12757efc2953c0f10b58fcd2cb6a5d96c2765f8dc2cbf47b09973b91603f8d4e2e9f86379ca0babe2fc1794381e254a9adff43c791d3d41b6da6fbc9))
(br 173
(pk 7 24 0x7b5068f8dc8d7ad35fed23f1f787553ae53b5d7888b712a31ba3e995fc467b3d295d602ebfca88a653e2376afe7b02aacf7bc32a21ee575d096fc60100e577a1c6e427a27debd88cee6aebc17acaf7f46502ffe1)
(pk 9 27 0x15e015d186ec86bef5f79573e06476093e1a0f757df4e1af565f5700b5805d4023b3a834f95fc1e55bac9fc76747781250be0664412eaaa7b0ba554e81e993a80f0d35b3abfddc1be3a0cbb69b7df09ea1ed7887c1aa3c910724f4257fdf9320504aea9d7ffd802993c828358eceafcf93acee77b4abff69a65de93bd96c2067c28737939d4a613e1976cba7081d764fa49f0541833b0a053a80abb4cbfed2f2ae17f0de84f0f3097c76433d9d58ea74cf5c08f463813da1c933b43c657fa0dda997721d4eed3bb4b58f9826990ce04ee0d34b09d94cd2f4ea87adcae7b41ae84e613b3fe0f47c6e1dbb9eda87e027166b271e727bfc27cb20e92143d07f66a9e5f32ea1d06931b81e03c5f09fdb31b4876ee76befbc80705b0d38374247debddf97c76c747dde17eef09d4b65d0276a1065dca60c9744a0c9ffb1764ceb08b02339de5d768edaca701ff77e09993097dd721bfc03a4c75da3ebfda57e31faf841af42dd3bdc6e5))))))))
(br 93
(br 157
(br 182
(pk 8 25 0x1b9e9f6758d7aa5c92cf53a93415f20a2c762e8673d77bb56e572d916fa5fb3c2c619f4f46e639f0646bec9ccf05a0e9c8d278df2c42018d1ab19f0ea86288077a7704c8b1e42c14ed02e91e833c10d24cf4e65dd553e5d82e119e0b4fb4e1bfe07d725b0e6f7093927eaa275395c9e02c53ce928333e4c76f605483c56717d89cee84c27a916610b309b9ecb6835b9a6ec7d0d24ae261cf7ff54cf01749f4cf09916d534bda0d054c821533c9fc0d56d9af806bace99ebb833e88b87175dc03623bf681582d442cf7cdde5d01bb46b798d61cc5b771034bfcf61a71b7da16604f627827d469fa5d2bc52fcfb1e1cd0566bf677489)
(pk 9 28 0x19f7e0b3168380806299dc8fe78064c2e6acded9d402f456eed1eace867bf3b9ed4edfc12bf9d817ebbce1eb5052ddb7712284d397ebfae80adb3acf914c42eed06a1d6e9b139adf5af36db553a9741ccff98179fd563d55cf99e8b2ec101680709cf6153a45a7ceed6679dc851775f4c033dcf6bf0969a37480517bc3169239c2a12d30a44ea5f6d3fa1d4e62d4e9dddff6bb2348d1d87616126dbe9d413aa090d8a00c10696c9e090e27a7d5ff0906ec75f39f3578eb062795520e2413eb3ec99d48f8f3de098ec93a7b13d75968f2b8ccef1241813add8a5bdc41d13a84db9f301eb8033bdf6eca59eeebadd8521f28b6cdcf5b5424eabf82208dc49d4f45d7d2afae779759d1980c6a1048ec3ba5c13208190bafa79e235ac49c1cd99ef42929da5d3ffd9b300abfb5b66db45c28230bd6a9d59eb600cae9fbb1245097b93e35bbda677bb67476756dc694bfde95f))
(br 113
(br 127
(pk 7 19 0x5461ca35658a953bd75e89ea52724f8e8d72b0b5018af54e7713bfe4e5b25b27c84742e0e93f480cae1ea7d85b3944e4e43a4f47da514af9661690198b4fa3eda31c8d969b7fc4e762ce254575)
(pk 9 25 0x36bfe230ebae6badde82e535c8990760d15f8c5a9061c4f04455bdb7538f4967c8fd8c0627a7c254dadc8cb659c16760982ccea538ef7474f9369baba88a3e05f7d2870dd8a3ad90ce99313272bb7da960ef5db71a12a882507d454c53821d8196d360b18b7ab72dc1118b6d27e3e09e594ed25d6eadcd5b683de0d5c0f1432c4abd25775c620408adc8d251f3d3df0f1360724558974bfe8fb81d929b28b0e2939a7ce47c993d63e923ed4fde948157b156e098bf82f65c49d4e9b469b9da1d375de8d79c0ec5d2f45d155fc09c42f74a084bb24d71dc52da1d32bb6e8117c0c3dc5a713c0fe4fd285855dbce272da8f548d4164f5c8a00c57a0337144096e6caf84aa8023873eff89e6da52b727c83557fd6f144f2ea0a96f5e74db64ea6a370f6dd13ddd7f2ebd1e8da9e9b5f80db20476b93513a10dba505ff5b957966f5138dd0ebf81f2da8f54d2ed61addff2daeddebfa1d390067fec1612a354c32cde350f415ca6c76872d8f49d76d505beca7d72be5))
(br 181
(br 256
(br 25
(pk 8 21 0xfe9463a0ec7c1aa2ca03f8423f98278a6baa457ad5957980c98dde5779c4a59cf71269fb0b9a4ba05d4cf6f9b29d87b2988505875de1727a0cdafb9328d4579a6c76d505becd7d714e17bb04ac9356dbae29e2c11aba824f2826d7f6653647de8131416c3aa698ee87285cd376fb2789c4a7453ef0e82d064582417a77e1228bbde24433675d4eefa227c7c418a6d3b27dfd3c99d13a4d501875164dddbef388f6533d20e128c48d66519daf931d66df6bbcf0167a5302dee298e12e59d8d474532cc82ead5d21ae0bae93651da6cae0bcf34ddbee97)
(br 14
(pk 9 27 0x17e09917048a764162eb9b7f300fdd6797e6409c038f2c71905b8b867ce729ba3b20c1dd7426916cedba0d63baef9d129eec934567a0c4e4f22e5639d44f5b1e7aebb37474f63e53a654612cfc234d382c929b51213d2d99c86916456ae50eeec27235fd4f63a6cf476bfdd025a81e831de7e71338fd873c31cc2c4629c50684285bc373a205e9984aecf4d96c1ab94901e8f8d2d097dd780715cff22bce834105906e5769c915a62367b097c16423a450333fec6a4ab4e282724d3d2fb3273cb98f97c4ac58cf7d84bdcb2b0cce54cca165c86a6d0605e1a747a22bdbfb46d353a8f9d4a602c74f4a62413a9b54f7ae614b6fea6d5c0dbb07c7b1756ca6c2d33beb9e8953e83b5a5b1fe574d9a59aa0ccaa61d06a8a9d724f859d5765f9dbedae1718894f4534c9a9e4ba0b9e8a61b446aaf64aeca3e7418ae4acfeb92497c3b05c56795e7915c87cf48add737cc4e45031230d13d9b095d4b19aa1372f3a17d8a4cf163cf031db29096c160c63c3d70349cf423453d4d90bfae601a34da9b0367c166142755d8edae64865ba9fcd476755d82d9e455f22d1908ebee97)
(br 3
(pk 8 22 0x4b8d3dd35d388e2e4ecf7d9e909e4d6973fa172ea6cda1af75de0b9e90c50957f4f3439d69ac235d5fcc74914fb9ad45d9e45dd20b53390b8fb868ec1fe1cf96673940ca554a21f639ebec8507039f3ca7ef29c2e35e6329cfb9adcb1ad9667d0e708327645ca922e39c8471f65a289c939e8f4699953a34320b918e9fdfb32cec0b94fa432ef1dbed966715c1a9b139e9abed1774d9b993e27cb1446cf5da889491a293ca3c136498a64d4a77b41a783c39897ee09a2bb4f89423a3069ba4e8375cae7b22a79aa2b8912bfa9b3a8be3a6a88d0b137ddc8ae2327de9cc73d515f0b3c1db513bfaca2576fb0b)
(br 228
(pk 7 21 0xd7120714caf41af396d061db68f7ae36ab876ea29925963da1329fe6ba30647462c7097eec259be63cd9da2459b1960a89757fd57d808b2a09663b4a8d6d4c4e6519b166aefb3aa373d7632b14129dd576311951674bb64ae99df985d3fc0cf3fde91ec1d531da9d63bae9b33913bd04e11eeeca72dab91b9e75caf46fbdd)
(br 210
(pk 9 27 0x85d73a83536832d8ae4611bd9177a531cc2c0b75cf41a52b4ca7bee085b91ec5c1603d4c1afa5007b9893d2bcf65312b522833b9eb4ce443729b4194cae2505a722bcd4244a5f41a34740647d729f6ab5e536b51a09f382fec7f5cc1a570e9d5f641cf08a273783ad22875fd11a9a6cc983901c8397da6533b0763a035fb74be09cafe89ca2e611cce2e44c7ccbf66782c534219ca57f4b98f9966708d6ccbf6a5917c91a81646fb65f38353683a746791a2a3ec306a894ad32e509e94e3aeb8063fd86bb75c3b439c26502e2915aa64babfaec461072c5d144a1d29943e22e521f22eb43b6112e11e5885f744b601f1afe96cf69fd368311887c4ac34f00e35a1301f94cffb3bb1d1e5d01b0b2476252fa499e1d7f584ce5e9bbaa450e89f5b3fc4e0310a253645cd54ebf6381ed3a206dd83e3d1ab859657515c9d50834b6655364a0c83a42bc534c8cc2168071670782a7fa3e303a0e4ae93c95e41b885f59bce7b97e7346a7f75274e89057ec83760944b97c16776991aa676d7)
(pk 9 28 0x160741c57ef10a787483bd3bfa87cef0b007b3bf229ea2ed8c0070756d1e450d09e252dc03e386613e740f22da52a57a3953a3b5d96c007ed35996bf01b43fad20eef656eb3c3ad302e2e6b63bae07e63375170932a9b0c8409c03b5a2e9db3c8a0f175ad7625c8382d98d96cf1ea5b069f71e97416c2a3e535108d6c27129508cb68b8e83406bbf98c7ca5f64895ff515d846243a0b7933fec09bf2788494c9d26c2c120f8241e33e2e526c35a8a53b8a1f234657ec71dd074c8d129169535b1e0e05fdd38eba9a3536417ad7a0c2bb509f743b25654533d1487cbe6e8c891a98bae67394ffc980fdd328cd190483ba578dd92f398fd777865099e9929f7457a0a01cc59eb318352ad462fbc3bebd129eecca4f4a8658ebf694c846cf09403a6d44326d77acc85e708dee3ccf39ab1f74ca4ff98db7665eb85367894da0c4eeb93cd73ad3c7c9309f75465775c24ebe78473784d3f6c4c37267741ad0f94b3089764a3d7e190a676d4f2455d08fce2ff55073512b1de7a741aec698747307b1d2a27dd0199ec2c75f9daec3b5d087caf7f55c48dddb069e4c5325d0c9ab24fe93a0ca749536bb20bd29f08d5ba7929864ba76a5095d5f629))))))
(br 95
(pk 0 0 0x0)
(br 25
(br 210
(br 130
(pk 5 15 0x1460c55d426ae5917270682da43a5722b489288480e4cd37617dd2e79466c7bd7)
(br 64
(pk 5 11 0x67bfa791aef4aa95de73d67892ba9bfa7f50806247b5533cff078463a67fd8f772bb)
(br 89
(pk 1 0 0x3b)
(pk 9 23 0x124704ae0d679b44a457a8d31175ec82ea450af15a5decf5996779cbaa63d21e0834a657234768c057391671609b4765d1cc831763d180fe667b2fd88229d18aa336914ec3a0322bd7d833e7a6e4c3d528eca76f363a1d36fb36f5c05a7c0b1d536a8538a1d67b4974f65713890676cd0847e77dbfa9b901c49859968d0589dfd5320ba8a74605bd8a6da2e94de77f50a6c4f9d54b97d948536c78af483f64dbed8e7bcf4738467ad529419f3c23b91ebd8467ad50b2ac0f1ea94744123f3885fd3d6587431a3865d75ddecf531e4a67ac71933fecd59b8070163712752bb28349f08f2d1a2753519edfd1157505d7421dbfada6945fce011a2f47b360afd8f6139ec5825270595cf27b7f411a98e8a6da11a2a13d0f633e78f66df6fa51ae0e8341f24c959e45d7885ec763d6b5a5e736a6dab4407dad3d67bfa24a743b1c1a11e589d36ca457a3a5cfa5c6bfd8c38a997cdfd22d3a3c76ef0ef3da5e722b1cdacf47f5c1e093dbcefbb932d0f4f98b5e8d3cb1c53270691475f6fea6e4071a72cd9a136835fd4d8746d45097afb67a39c2377915ebce11e910bd91475360cf9e3b057ee01c531759e8219d0bfa9ba7667))))
(br 228
(pk 7 14 0xa32725554cae298e917d528b5c3b0b034f59eea11600ef72373e0e5f11b24329563f5de732aea10d721059d8d79e28a7e2b3dfdaa9269c95de73dc4bec9f32b1129ed9d617dbe7a419bb)
(pk 9 23 0x8214c9a65e722fa4ba2e84ba52611c69048b264fe904c6beeaa639164d179c453a83147aba14bed4a2bcf334dd86cd4b8a3779d76457f53279d214bed88f7ae18b8a8bb6cf73494e0aecda3dc987454ef3d9b08bc1ab18cce5299302e6df64fe50a412eca6d4c9ee3eeb94a49c4cb639eca522a78ea3a0d116948599c49f1f338ea8f73682629164dd7537da6e4071ec4a42974b67207c5119b5a526a2757dacc23f3915a5b3479394dbbe388a38af71e6455d1e6ec9beb9a5798f645c14d8f375d76c952a39c21418a22f1464ca65a745dd28bc01c5d41698fbeca748bd3afd0ea534a2fe7349160bdc5d3cc52dd8f7ae29a8d4576232be4c05e59b8073bd2645ca0d3553c4336691d3542cc48af5d75de1264da32c13281c522ae8ba291745dab6c853448bd734dd8a6ebaecda2a671fb22cdfcca729faed25d3549afc39ecf29866d779e0a38b569935423fd3e2531decd5a26afccc27bcf1d42c752526b4eb265d0947b12a00e4e4eb260993e4e8d531a549b1d84e67b34a12fc2c83f34c9eecf1269bb3b)))
(br 14
(br 130
(pk 7 18 0x27aaa59afe14b8af48a1a8fbae6a9b9e4235b355363a5151e78677651a2e0613c995c6e9184f14bfa89cdae296dd6196caf6d27946b3166f2bb1ec98a78ac347b77ae2ae2e795c16f635c4601a2e62b63fc927a5726332f9cf7376ed26398589)
(br 64
(pk 7 20 0xa32b897f5d70ea9946b6516193d08f22d89cf04babc828af576457533fec8a4f7e917f3a6cda1b93dfd4d88bd38e83ab67afb679eebb79f4884fea2a9aaa3d1d2daed8efb67914469f0ebed762407cc36bae5ed4b0244b95cda9b24aed449e253491b1c155b6c874f2fbc9)
(br 42
(pk 9 26 0x24c848225fd15dd70e80d1a413b5322babecdd457a59d441a7bdd018951a793a89cc5b29ebeee26ef784991c01d76756d20e78da25578241a9f7f4531d3281142457b905ebec7b76128ba77e7d203e82dd08dd73a9d8f395e733d5e518ed4748467a4f6be7d762fee4f59e5cb0eaa61d2eb19ac4f12e84cbf6a5824538a879ec937a09797de49ba3df4932c59d48a9916753e931657f18c047bdf66eb4bd0ecbf9e49b697f94a308c4befce4541049d94f24938879232d8741a9f5fcbe9313995d47f600e936d6799e421d79cf6d57f411778244f8a0d67e904627244f0195c851afe8754df720381193e28f3c5d17744a088468a671401cf331e7f2ef18cf3f783da9b54eafb3d82275e62546bbee279db4118943cf221753d13315ee2ef9cddbb7de904e79463da99ebef251ce1ec51194c433e52ae4d53fc6072d91710c55c847e7a35d8437ec72fa1e883ac7538c9e7fb80709e9313e2a99cd550cbce11846eaca85762979e5b0a643171d0238ad2cace449b5fd27ea9e7fb17f17269d)
(br 20
(pk 8 21 0x803a145c8a25ba7b339d524f2457f39869f59c46309cf08cff20a7f0a1153d179f0761d4e13868ff6784657679e89c4827254c29919eae4b642cf14e46753d6ab3d3e8cdd53dd9fd5361bd96d0e1d14c2c4fbf538a61a51e4bce7f754a524582ce44a6c139e1dddc80e3d894d269a741113f2905a6d1af39fdd522bd67947920a96d159e2483768e714c3afe89ef45369663894db3cc37f4f4c3cf05a122f7700e08d4c23a355594c753bdb25aa4512451516f3d363dde94613e762c99fb)
(br 229
(pk 8 21 0xfe8952607c6ebf77914496c3b1d6194e869ecd5a22c61d7795cbaeba3628354d3646a4c273ccaf42709c76a6ca7a4164a122832c9233899041f6380c8af68d6552ccf4520d13d2727ba3499eba7d7f139b94a7bca52da45fce67a8cd85c822cc49447be579d8915748bf3d224df3508997ae2f9e67579d7f2eb49b42167c12ebe6ef47bceed696203f1d79a34a524a41c9a333d71fb)
(br 240
(pk 6 17 0x2d862753c534b672ca11d293d0580f875307749b4a3365b02ca2c35dc5c0b3728cc86e82d72ea1074f5360b5da34a315d4cbe273c41cffb0b98a3afe9e9ed76fb4f)
(br 251
(pk 7 21 0x8a53937f50f3dd8e7928cdd8a5b65125e79304f3f79934e915d4bfcf36847362ede7128dd532fd85336a6c3f93f8c6793aa7c25bb14decf704e491baacf7de9325e8a61d3a85d8a797f58b296a9a5fd7afb33dbaca4945120884f51058852fb3cec0f9e87bc518e793c07e3896fc52e240c4e79c2634dd9f22e7a8ac76a94a6343b412b84b89b899ff69b37)
(br 262
(pk 7 19 0x14b0ea4d6646ce406458d13bbd9469422575294cd8a3a4fdd51d7d53da7cdca293cf357ce2794c854e9b4b63dbfa46273a99f1af3b568c53c929dbb14515081f4396d4e3267f5197c8b9c8eafc15077746be1bbd944e575322868b79e24cffb)
(br 273
(pk 8 20 0x35442f3893a9c4c8c6fef9d14baeb9ee9312907251aa61df796759f9d8846f231993cffa520a6333a9c9bb7f6522ace7b90075dd26d04e79e7fb08d9e6d3ce2aaf294cd9e77a28e2846f5fd1ecc50874932522ed842eb8e0a8032349c5d3ed79a5eece4f482d71241fb044a31cc499ef29f5c96c83aafe915e99ff30efbcfe84e9255249329b55af278271cf5463a3753f2a6c418a5ce384b931ba585416c34d8939eca8482cffb37)
(pk 9 25 0x29c55d84a8c11057f533b5b4ce5ecea7620c527a8becdad2c673041f20cd90446455308ca79e035863b51023040473ccfc712d81c0635529bcc3b29b685c3b64befbccf45c4e9f0c83b8be4ae2529ef4d8955e457a8d16cb18463a8d1148c4926124f7bafeeb974ec0faedf627e57f47bbae5d67afebb425299b3ae9b7aa59a864be4fd2ec713c122981d440709d9e0c81e3349b667657a84483fa533d328a7bd3a4c6ef1471424f7217da4223dc546a98d2ad288b976c09829c8cf6582271291588ec8af7214cbbfe652959c3b53bd75fd366e36f9c8bb5467bd52e5b12bdb1c1346bfa4152939a9d0e5b294f61905a4c0b9f13834f5fd121182d26a52fe9449c7ee9efecf9e94ea2a9cf59e423a5298d200f4613f5d4df7ba20b1c754e5298d65139edfd264f6f49f32b14c9eedd2eb3a24b8fde9))))))))))
(br 3
(br 130
(pk 7 18 0x2e4e66d8af4d51d672878460b3722bcbae39e79460610ea9eecf3568a78471f15e1abb08e4c401d75ba45d5167f398e79eb986a26e9322e79731f039c0d760b7b2b8803a2a13d15e3a0b39a1c06fe89)
(br 64
(pk 6 14 0x5151fea7b10a914954d9e0afd9c4c8a3591aedad67bece271a45ca4fe88cff5c86b232b9cd7635a17d9eae5e712bfa24236553b3cda733d457b)
(br 196
(pk 7 18 0x375944a75cbb175498d7f498249c23751d67d763757f75d0847aacb466d02766c2b1f3c6aca250597dec759b0161fe89b59e273d80c1312b29fbe593e922aa16ca2701b2c4a986e236e8d75423a310bd83a4f5319)
(br 240
(pk 8 21 0x1ec1dd4988482a6469b36a2b2c574d8589f13a995ed45303377ae2fc1ece5cca71fe05b2c8d0e253d90f9458e1225018c9ba1934bd21778ebecab22896ccf619d1a9bcf09de72aa460b3dbeee47f4e6a399daaa524525648daf63dbd1e9cf3d36bb7da799e4fa9d1915e8482c5a6ccb1a3d6a84b3f4887ce41c9039d144a09b9359c4e8c8b939943a57416a986a6cf7f4a745dec1ebb3cff6fa5)
(br 251
(pk 8 21 0x3673e8a8b916fdf643baef3169b12a347afef9c270dde82ddeafb216598b0df2905fa41c915325b4fe9e9fd826ef7a91729ec8224a5c0c4a11b74063afb0446ec1129316c9528843a6d4dbfa11bd7dfcc05c11388a0f04536c712915ec0b63a540625a5ced41ca8d0a6c58e63918951b7104f15174de486e128765317e722b2453dd53a451d7d9928403c8cff29d64f78a80a8913c177bce2546d5915b42e3da35b34de780f09474a555becd6fee9229ace95fd614239f36a6c131acf12bec9f097f7499e12458735b4bfa9b07495f60889376fa5)
(br 262
(pk 7 16 0x11b544224426e3f4748a1612babec11d3a453744c16526704412b3846da27e4bed4c74ac746e799f366e93647e70dc8b93de52915ddece9cc493f33becf66d67a6cf2fee9064254cf704ddce5e7209fe296da6579d0b3dde07495b37f7482724ddbb057ed36fa5)
(br 20
(pk 7 18 0x4a23aaa4c8a9e6203f5c01d3a7134d9e8e91424ffa9b3921e9e7bc6327f0a267a76348dfb6e8969366f59e7b0ce6d7f45325267c2973948d316234f7da962bd048536c2897248b84f9c43c153a458d697f4d669359384f2367e4847722795c94e264f933c68670195ec93898954c236ef9e8c2741bb)
(br 273
(pk 7 21 0xdc53a2a6537ba8039e5fd7ce09b49357933a6f2499538212fea344aef4db29098b5e66d1b55e43d05379227caf537f697033a2f05e7316ca6dab0bbec120957993b3468673da6f3c6b1298b3da8824803bccceab7db66ca7afee9)
(pk 9 22 0x1ef65463d4f8257658f6841189f38dc457b1091b2c7a1b4a4dd1d01ff4a7757fa7507547a62e6c1d658587ec50e82d76f3ba99c41ae8c112a357e43ba45ca52e7f91add3d93d44843afe83c82418bd58da1d0b5303a2367304da9b04c4a8d778dd0ba7453276588ac5b393dd760b422af74233ca355662cdaefce4ff1503484934f2bde77f44f1d0742d3611bdf98275104a36677a0b1b8954e9ec8d04c5fce17ff899f89eec110a8d3690bbc4a05d3aa601f170ce12253160b3fc0b9b22904dd37947f44894ae1d0689cf772177d8a73ddfb280c231f7de52d8c99c749e73a74c586746a6f3c9941094dd8d77d3a097f5ecc70b31f3c82f4ea4145e7c83b36d917bf9ff52922bd4c9d4aec48a8d6e88d0073db1d4e0e928c5e5fda3167f7a44f3d2bdf642cf3167137f4dd533bcdcdd04c1c914c133d43c06579a567905ec87c715e246e6d7f44a173b4f66d12e511532c41d7b9ec25dd6995efee9468dd53026677a1fcc37b12ae4821611b4b2e517117dd803a78f72884dc35905ecfb246ed2b90595d76d53a95e03b8914f4a71afb0d77e030cf9ea588b91f9f271)))))))))
(br 130
(pk 8 21 0x1cd1af39799ba1559fa579e78206f150bdc1d5b22f46bb13834f38586f7f1b555d246c282c9eca36ffc7fa64234206eea3e672b62ce736b847d70e956439e49ddbd0baf62ea76561b1c9cee91609663fc068f95dd75d915e48b9e0118ad2c7679172b6cbec930cdd7f3cf046dbb43e8cd6b3c76c747b0daf36914f68b764c16f601fcf4521339f39ee33eaaba119fe399042ace81164b5ed39ca2a67658ffdd1cd2442161b96611a2bffba7b98a4d965f85835ae264ecb682d0f8550ea705b4bbd9d1d5d9ba1977989319fac9692bc06f3ab89)
(br 64
(pk 9 23 0xb92b9bbcf1743a9cb6cb14a3a4f24cb19b883148723139176b2ea9f759403f4ec37b1ba8a6e229b85cfd2ef786e4a22fba8b1aa629fd95e498d6a712a219cb67bcf08e6cda2989ef59e45cb34e9c4f90fbbde7123dbb167f7a4fb4faecaf04d1af3b3dd44545d07295deaa75314f2b499cad8468aea3ae3aec53cf3ce67eeb29ae7aaaaec48ef3da5d2dff6ca7c256d4d8d4f689a5ee6542f38f308faebb288a625b346b1da5e7369ecb61d4db3c8bbd0ceeb1327c9e657acb14c544ac729decb88e9444684dd5b21ecb9ef393eea3557a6d762908caa97447148acb6baec7bd267b996c737a65eb9171d0470e7b679ea6f76972e3f6513d34b53b2d36d25b150fb3d461d63aecf388caac52bda5fd12389ba99e6bfd91495721752c7b3bdeafd76099ba932e89da5762536fbc9)
(br 196
(pk 8 19 0x8ba4caf6bb5f947ba27e9a143846b6348262afcbe84b7070248c2c11bab6812a32301b1cd2d957f2fb5e7bcf2346791dfa6433b1d0efe825ac061d07846fe884943ac22ebafe672becbaa228911904f7a32318063abfbae933a5af9172704ad8b616093d96c16bfe78d2e7cdc8a259b17500705957174690b4bfa17f444a46d32b81e99c37cb4797c4e031245a328bfa3f91e8389c339dd33925a4be250193ded4c2889533a9cc4212ef79cbaca51ce5a58ae4534914e34b9a302ca53704bea819e8bd8a60b4ce3a55572d54f19)
(br 240
(br 20
(pk 7 17 0x32b3942f98fd42a5b39dd1166727c2608ca6caf24f3dde3d22a784796cf6aa6f4823429bf3824d4a555a1d85c909f17bb22884f6198b933c69ad7271313d1865a7634245341cb200f9e0965b5e9b278225fe4915173da6e7c8bdd99c938d753a4a43e075ea8cf641dd6a91a0b93d94f6272bd4d3609cf32b75923d5b66b5f94a6ad0917bb079e7fb)
(pk 9 23 0x3ce17628c93fa3d4b917a763a00e1943c122b68b3f7884401f743305366d20b1622afd0de621ef26c87cf4a499d7f921748b953faad094cca19528d72483968721f11a7b0eb2c86289e4246ef06533ace6eb68f66ca77ce43e483c0a689087774f70cc120d1bbcba59cd7bf4c598f76419b36fcc1bc5087c8ba948befba45d141e080e451b9292ce459b29def0ffbcc8241dd228e9166dde457e8226d20893a31533a6cb922e180d1e0f28cff22b6917f3a960849e0e4917639cc066d12bceef46867648c85cbb2eabdf6166dd5da4e2ed78262827258e2fe8a9d763a512ca0f31c27ecdd4511ae6c69b46e786b42a310c54d89e3a212513e7d7641cb2acbf449504e564894be17289574e3203f1df7a4234508dec24ea0b84796456e89f42aed0846d2c29646696cacb59df31154b017bb3eca6d22818944ef98a22509dd3d208589c8b94b3f18d1aa613c8600e27e575d963a8e9154c0b818fd3699227c18b79846b382211f9c826e4cfde579323d4f53933bd874ea4f891ee5e90fba00e2fa4d462968c5c232ade9cd943383cf6bb46e78f7ef271))
(br 251
(br 20
(pk 7 22 0x67251c5271fe84ae532781f3aa0e7bbf20e1406bb09fbb3e6484f46d53a9ebe60379ee29b325b48bde251ef1a6ea34c4ba427b8ff3ffe71edd885d413aba4d2f3fdb3c99d26ebb250499c24841304421375c9c253fc2332d075fa991432750d4d93d8ecf04f05ebfac43769d12ebbdb0a1188bc18abcd9f466edd827ec11)
(br 9
(pk 7 20 0x2cd0404448468af4d2ebe38f7a31b915b4eb3ecf229ac0fb48194e92bce3dc494cf6a71bb6cbecb0437a747ee3894da6ef9d777e41c98333e927f74830f7fcd2c120f8c54a7352934819ba935df78a794a7576da3d2f9e5a5fd213ab553c3d83d72e3e71b938dd99e349ffb)
(pk 9 25 0x4545c4a080ebb511293f48722cddd9afe3f5941f04da1b93cda9b3d299acea2527ef78a5c8d14a757e8409c1cddc7196280fdd4d9d5b6c4a749441dda20885f83f77248ba2b6d764ce5dc1424583914951a11f9ca75e76d22cd9bb9243e3760887824e1d62b16098780d1a6ef9d923204c132d2e25262d76c952a2e52917a3828f675de080e3c929316657e8cb0447da254697ea7689338bf58f741306c1c3911737455112a36e2519b368418aefed79cf237209884895d74dd29044bceefe61bcf8dd948a4efec120950f90420388a2494a344a457b0468482161bbdb89c637e9166cea4ce7545ef36af310070cb1d4b885ee08329b62cda41a253b959d3fbda769288bd3b798222089c91fd8bae228e15d766304db37f67ca7495e720939dbde45bcc378d0116d64a985df61ec1e236ccbe45ab638240d1a3d6b4de782d8999d05fd23424743da336093581aec25457922e12ae14f8c68a42376723f5319ecea4cbde7cf3fde9)))
(br 262
(pk 9 25 0xb611a1126ea7884b67b31645cb4609f15ec1a6b96c3a45208df7448b6b382211a676d0249f2410a8c564890b22ba9143a0f8ce46e1d9f1380d1afec59fdd7cc15bf066c6428d1380c483a6bc56e83b33c9915ee5720a6304a732112fca162908c40b52cf775daf9f0199cc6e1c93382222d3ab389555c120dfa0ed301b6d1a250869dca6562ef322b684eddc953009828ddd8bb3ad79ee793ab24dbe7117246fde6acdbeccb3e6efb193c064219c6162bd90725368dcf0c4a71a4fa9d32dd779759d125e6d9a114d06899f0f1d4243fa8ea8eb36fb3d9e5fdd20189ef6756522fe729d79f5435e8bba4fe512a3406a5a9894be641208464153932cdd78a3cb697ec5852e2e55dbce414984fcc7ea2acfc633ce2971406eb9d59413aa45d154cdd4e4dd4112bce751d045de27bfa253ca1ef9b5406458d376fe7522bdd7609f3e90249ca79252958caea2879e5ff05a35de6e6cc0312d2bb210ce8dcf7de4e27f43a531d412c55377cf8f622a7ba89d9508479e9b34f9c737f754ddbb649462715cdd237fd4c7fbce29a120bcebb272650369044d3de2990874aed3926cf3c484ff6fa5)
(br 20
(pk 9 28 0x533ce25798ff2ce4106e49325fe49e4fd7f4ea853664b6993decf08d5e299ba11c112417a6d22f94dd1193ca67ba4d3e7fb3fb48ba2e147a1189375ec9e53ada46995bacb2e9ee24d559d8522a13fada45256495ea67504e7a97264e24b69b64afcf4af18c12fbfa0b0254e9484aea4527ea824260c90bfaeb874232527e38856702774ff1ef9e21d788ba1456a80d9eebbd8759fc282218b99c5391c10e93ced2508cbce2b3c6b032bd4b09c87bd9e895de57f18c23f388b4eb6caf53b3e348393466aa0dd99ff60a8a6b30fe5df79d49e11b6ba58255c53ff9175e08c4a7e98c01dff2bb5ef2097b859b754c82f4f75fcea2ceee7c27a0732d6c84d6570ebfa29e6725a37de932413892d9ba3ac29d4f2fe8ff6a90bcf05367a64b16f987b8b464ceda41ca579579e79fec53b0073167b9172425191fe6ec5c23452ea64eacf62bf9154eab45d9f46fbd26982ca70f5a7449a58b0f52529def34906ac824ebf08e9c9f9c412becf04dfd0274864dacfc7615af1044975af09704dfd42fb31f2955119240682eb93d3ef6089271)
(br 273
(pk 9 28 0x6f058e098948559e25469fa99c8393ba336b04dde7069e4bcd88d44b89cccaacba57b66257f44907e6753cec59466cda1ba0e537409dd821d15fde6d3bd8b32fcc59dc4d364633cbfa841be5fb04ea62165a676489c4a245379c74f3be65d3161dd57f437457a752f364f79933635fb3686e83942e45c53ab5e6375293d211858241338c59f339e961185b1daa254da34f775de62cbf5d20fcc4d91f9c99db48395f657f18c3d1ee8c8a260bbcaf4d9b4839e62cfee149fd78af2520e522fe701b04173d2998b2bdde6da2098c8f759e59cf7654267fd9babf41129b4cf62d36fb55e482222e99d089f13044a4562c83f32346499bf904322527d8b46d10493cf4b3afeef4fbd85d8a8ba659589e7401ceacf2f8c5e4be6db176fecb4631fbd2339578a602213ba791bb3ccff9bfb04c582499ddc929def2ad150072634cb6cea4cdfc829c84a6e8922eb36dd38afcf2feb3e9237286b71f3933b686962af352e0990515930071e93894c59b4af79c6b45f499f1eca8da333fef271)
(br 9
(pk 9 29 0x59c150a879b424f76bcf2d54682cea62c356ea96a2a749875ff05be6d5098a09ef1b425a58a5ace289ee288d7627ea91448a5ace0f88b0411a2a4f754b369670a503c837e2513ee80e9d1b7bc3d8b1aa63d8f48c4a1d059d4c5bbdaa8d08c48da59c95358940607b4c86298b77a354ef304717f3926af2094c4a7b0eaec84f2ab3531792416abfe255143d1a99373749f16714f77ce0b244a45d14aaa993a1e3d29df853350457f05909d577de03375670da46d2c418a0336a7d4e8852fe891732c3b14b3f18d7664f783e8d1d71ebaf14b38266d1677b3ab5f3e2504e68831c536df8f63499c0d92a584cfba47e72bc03370b8123ddd14e9093cfbd1b5e7512cf84f6ec17f44a6d270f6288c0c1aeeb13ddaf34a25024d3dd9f6bcd29ec9e7dc9fb1be66e9380d4c8b1a43a9c0f69a0e03279fa62c4a41129b47b94c5b56da36f304f78a7925784304dde7b888d4ce8262cf22718a0722bd9bb4ec7267257f5b39fc123bc4b108de80db6993aafe55dd9b4f27a917579074f4827eccaa704cf245d5e032dbed761b8d714ae879eebb128d2fc67cf)
(br 175
(pk 8 18 0x20bb9ad329fd57baef3a9e76ee3846f73749445ead4e9898ccf2996255a00eba67fd9560cc13fb4e6dbdc57e491764dd97c4a12bc84b3209ca401d75f6271209295fc9f27c9c126db12199c29896d97c0319331a1a520932d6c3a42fed19fd41dec03c7109299d33b3eefa25729fec82ddbb0b900712a2e3162410f896b95c8d315fc745da218c5094a6465fdb41d7526318ace41732b9ee7c0ec167774cbbb33fee97)
(br 98
(pk 6 15 0x3d11a9609410327aedf6011834403d78ee6b55b754e6e11abc11894527846f235ee9ba0355b2c9d3a414ce03c720b77251a9b)
(br 104
(pk 1 0 0x8d)
(br 210
(pk 8 17 0x11736bfaeb87542f54e43a6c34efcb7fc4523dd374f42c235b3758e4262cea5780c758d1d126ec232293b2bfebb2b9b4cb5b0ed18c5a8a3d4a4da5b059a5a9dec53a828d139b508124796fe83537aa454105894134e89cdda2579556e92a12256bd1a3a4504fae372be7c8a53b2aa72f95e53aa78d17fae4abd83a4b710489d44af4fbae1d339450cb6c6e57c691494da2a13b25e7ef53)
(pk 9 20 0x24de84a7e0b69d6296777a9d3750448f5ffc92bc23f3cce20bd779ec29646246e91f9caf049bd2927c57dd04bce5741d08fec1a2456ebddc4233ff142c7aa3363dbb19caff75fd36a34baeb9eebb5fcc5ea80f27f04c0f8bb4d7e03d670c89594c5944990a58ec13769d9f377246e0346c522c1c825fa0919fe77e145d092ceeba0e7bb2d0a98ed3dbbc255322e246ec1316952e896f31ec6c510629b95e6ee4bce34f74a75de9fd9d2e81cf0e62d93151734d050722b5b4e95ebfb742787b8832313bf2bc8b1ad3019bb4e09bcd1edb7f41e453748ee600f461147313bace4b655d1aecea654304454221c4e2505b1c52a5c33ba5ba744282a5cf475de6acd9b42291a0e254dbd3a93e8d2bdd70191b4a54c41dd5287b864e5b0130774746582ce44a9b4685e7115343ed51df17374344a6c3a1185bfa2fa3cba0562e8b04c589414dfa8c238d75c0657a985feec17bf3)))))))))))))))))))
(br 80
(pk 9 32 0x324930e80ccd9d27e79d42ea4d9d27e7d188f12b18ecd76393cae7b13d2975d366ce08f3316751e52afeffa4c169b6a1d27b4d858e273dbaef99ebc8644a14b6a8b83b8676aabbf45da61912b1c3a0353a642e356b201f3a41f98c4f7d71b792335d2aa27d1bc9d451c17ec500b947266b8259d8e638cbae993a894bf7eb4e2cf9b6eba9c331abb0c4dc358a0d058957f479e8764d367e9d44f5794706bb20d75e71e7246711275325e57f2291712d477ab22b1336fe64f2be0812d50f649e4ea8dcf06b044b3a750c8958498d7f51966623779d769f0260c557ef1f2db1a5192eafe5ff1c3ac157065eccefccdb2e81806dba5cdb9946895359b6ac9e34aba9b4cb11eeabed03b7f25d23d658a629a9659cb347b6d96c79f24a1e3779c7b049fd24553b64879f8f9451b852d882f42c0d7322e79d7469cc9f465f13bb1aa3ef6234dd4684d2aefe85dd35fe121efea375477bf46ed313282af926b0efb5a5b65dcf8d64cc933b0f4faac75f323e355fa1d9eae730eb13ce732700fe9359757e373dc689dd)
(br 89
(pk 6 23 0x1758e792eb657caeed51e7967369ee9f17df467afc6a9c7d2ba4d3e772bdda33905a63b27db556bf43f7a3c6583a45d3553cf5f6a5d8e8d1904a8cdb9204f7b2bb494192ba0b1)
(br 47
(br 77
(pk 6 19 0x46b4a4de9a9f44eed3d4f23ee613e15bbce0b2cec9dd2891fdd1da4daf419e4a79e214e4535bab80c41bcefeb1a320d93d724dd775348d40440c9efa872bb5efe9164c8bd75d)
(br 91
(pk 8 26 0xf6829f01c9bfa01e11a945eca68f9dc0639b0d33cf9f4a877a61b914cfea7b0985e572847f54cee031ea16b8848d5312ac64935c9f07d923b5c8e99210fa3bacf2ce99cee7361592037a1a313ca7fae691b7a4b3652c2a7ea9fd57055d74f350e8546f9e59bf76ca2227ae4b343b987f10a486b68839d56f9657a2ebae7ba22d71e86a7c61cf58d1f33dcc1333e34f4b32487f07c4a272b89f3dcba5f03e9eca47d09e80c3dd3dd72733d5c92a6fa29cd44a9f67a9b09ec83aa370b0a73e7303e1d6793c847d8d24c95d4427b074068f81f532b834c353bb5b6ca7b211d83a576a0b39a34066edc96f873c0b1ad153b6d850e0349966b96a8753e0d7fdae299389)
(br 212
(pk 8 24 0xbae67a8ba1c6e6a19dda367a46f052629d39a434571d152e245d10551b323cdd73bd7e412e819453c411b85da97ea614b1bbd63b0c3c4103ca675eb8324cbaef0ec6907b4ce8dd1a79eb85701c1d39e2cc4f2fe4d1a836976b1ceed324f289ea6411dcf6179dd762695bbae5b98975d7cf59c75d1abebf41d921922c4a21db33ddcea216deab094a61931af788e7ca6197cae25f4633e768b687a359e3abf2121e9e3d9313dec20e7dfb521dfd0eab83a76d13d6194a5dc926a8f83aae0e9dcd57993f3d3e937d19efa9f49f5f74ed0eafd0e096afe8c2164c6c22ba67f5ccf44c7d214f04ae31f02704dd7cd727403355d6975c54cf754f82acf278b3bcbaf46696782d4caa93dfd6147db27bbfeebb243f9ae4928a99f4ea9f933b)
(pk 9 24 0x2e898c996cd7499624595ddba483e720db8f31741583f31aaceeba4cf63c90806241243f63cf6997ae655ce1458efd6c095dc27dbd174745d75c25f24fb090d3ec937329d39f64f0855f299ad26b71740fd8c123aebb5cf1958cf882b621d55c48fafb0945cc160d499edafa2937ada42a3eecf0976c834f56ebf5303af4738775e7c8fd389eca2cf0e0edc81da34b8b6164fc99aa9c887ae6a8afee7ae8ccf215718b57f479df4854ec75f9dd26a3445af06bfe9f5c442a67a0e8df3cb896cff9cdafcf5b8555c4ee853823ecfb7a75930ea648439adcb33712095304b2e1cf1563ce583da0aace0ee0e4905aa577f485ff6bcc30fd26db3e34fa34bbe0f9c0cf2c7de70cb252a8e50e40efdd9d3c8eccf6aed3141eb9067c36e1e8a647b85fd21059443ad46a5309adcf60e9e7074dc85326b6ad221dcfb5056e0eebc7a99e7c48b3778be5382d782c6e9f27d8b4ab8423acafea0ea89e5b67105d7e05d3b29ed0ed58d08b1d612fb6cd4f6c96751ca0a4fafbb17))))
(br 91
(br 109
(pk 7 18 0x768c9a6724817ff1398606425556753612aa4965a1e8dcf3983441616da889c06e0733d524cc466fd281f272ca5928d329046dc4935509ba166ee780df47d64b499eb3ae88f8648fa4b2d72735577415b757)
(br 99
(pk 7 17 0x18585499eefe90a3ec358ceb9e592da47c9362d0422f6f0b247bd246a9bd658c51a3a279383ad23d6ea780cffe11ea2d63272776592434c26aebdc803c2ac61543c85a43a8d3c9af3c2575)
(pk 9 30 0x69ba3eb51f76d4ce629d155538f9fad36209b1c766ee13173e4e45bb4c9f8f8758918d8ec229acd0f317173755cdd1fac47d6ab7cf3b7e618e78d6d36d97d4c33b5fd70ecdc075d76bdb1f654fd1d76db4e8af94494a37e7321db432ca77019ba0ed1ed13c691ab775c8df9855ff1bea81a13f754c766ee143cc58ddc0ecf03bbab39ee67ae9dbaaef01e9067614dafc1a7cb2c4a87355b89cebbd76e4876d17a6ac297c064e5fd0f588e95c136ac10aad16535ccad2377ccbaeba7bd7f5ec82ebba88d61925d76bf3cf6296d73753cd2c6e1fc154687f1b9a9fbaa3edb8bb92fe83a6d3b80cd54f77e93b5aa7eadc6e3dcf64bdcae2ab1f0c2d563e9efe8746bbd530f6536231992727b974aeb92ff54bec982296827d75426114e358eef7fd3e6d679ecc4ebbd0c5abf4d5771f55c6ec91ec1354efa47a3a166783af72ce510ffd77fd962736a7dde59adc16f2614607359b5f4bf9e4e4aae38263d4f7f54eb76bc4e2543b2c3f834bfff9b6f66b9dc3aca36c7b938953daf5b86722d9e27bb8a5b6dec7d5d1b8f792513582354e405939efae2ddab6d11439dc4e2559ca25d6dadcfa504c9cbaed78970a311d8ea99940c537593)))
(pk 8 25 0x11f53ac23b6c95d0f6bc6ef39089f5bf78edf54688849ee24ddcf67a217d092bae9de757911ce4e5172ba54f63b36a2cef99201cbbf301a535e6837cc664de16398e5823eea87b8aa8bedb635fce7787f3727a7cae25317f4799b263355325f4d811518062a77674f75982f8e8a9df7155a64377bf996736bb7489f7a53237ed321d6a9f547ae35e6a79a22bc5f208aa4edcf2832b893e96f1ad27dcd8fac41ef5513949b1e26e64f3eb65552bc7c9b30edd8533b8c68f9f508ed42da511a97e0d191bd733aed353e939237eca3ca82d79095c67cf))))))))
(br 192
(br 57
(br 74
(pk 8 30 0x3bd73dc4605639dbb7d60262078df7b8b4a9d0e8cb31845ee25bd21a01838330e1df074e9a9cdd6a3569bfc4a412fa541a8769815a5076b2640add75d671a79f7e49838b69fd4f9ecc76ccf6e9a8f37e82d36d946d53dcf227417f58fa482246a83de356ddfe6ec3c44d344403b645cf33ac0ace9ee7cb48357e573ea4d64026b2e2326d1295cfa5936e1dd73f0097c31020115778edc6bbbf33d5c6a1c5042ced9ee153695cfad600acd38b20f1b4644646829173f01f1d008b88e8ca9d7fa441e795cfa3d4f208e8154f7f805026b6dbfabf36e99df0e5f97cf941c0f69b4be66d3e817b4cfebe1)
(br 109
(pk 8 22 0x3c5f8265314038fd1bb64149dfe39e59046207b3c3ceff6d32d3dad362cf36bbcb22dcf8ecdbbf2083c69c5877f4e36b0fc94d9e4a54be1892a09ae8d61191cc16cfbb3dc6d719ee6253a738a3b1fb3e4c09b6628220f04867b98b0813d6be011900ca86e87f788a041e7d14a930b67f9963204da992f9addef59db50d3348cc55b8ff7dcd35b1d72659c08aff7cdde7d468c7193b0ff69e799f0f065460f1d)
(br 99
(pk 9 21 0x62d5b6bcc389b7f31ba1c73a77b6e9cdb8709c7fca8ef795f0ec0810c0b422543edb3ad897c27955e6f58c9b6ce8d2894b27e81839848bb6bfd3324dd0e3a4572558c1898db6f99dbd78d16504550399f840fa22313cc8bb6e96d5167ce5fde7649d6ed25674a15407679aa6ccb29e77c511e17189f1106875972629915aa2a889675fe7ccb20e17f74805b71a2374994ae7b278c97d114add984f627c09d64cdb8d4457f674eb350d4658f5e2e376fc795f37464bfdb4728a32f75fd0ce1d76bae8a820f41d2ad305b1d9f77bfe23679dd76f9b750f5fe90dd9f1d119ee377ccdb735d8ec33a2e8386f26ebb4ddb1af90f69e8223138ec3cf3e87a794b2ce6f854b62711c68d2f5e771805b469827b9f1ef5c271dbae462e29ebb37dde7f95f09110eb24ae2353a089f7412c500b0a22f72c4f5909c46b18588d2dc513b8c46571e858f43b9613deb6bdc1d5305)
(pk 9 30 0x4e463af556d4440fafc2a6bb5416f57224bda4e2b8de71fc536bae7b895af36ded9d469e48ad21d6bc4a04eb9e641f388c65db935fc8a138ceebbd3c4541f0ad9da6fdb87ada3b0113875c663e9119972da4cdc75c3314045fef3d895957f00c9c195cd57d65835bb6c571934a97d32b7412dc4ace9edff4cafefe9f42c822aebb7482c975fdd76ebbc7f8dc0f021b50607541d7f749b6eb8ce30e0cf6cb7a058ec92b3a9861bd2da9e2b49f4be935feff30c77899cb63e9129c0fbac9731cff7a03cdad3ca6ebc9e269e37431b7c451d230323ab386a19369aef5d70b8ecbfd0446759e5e7778ec1734b53ac659ccbbd9972a618a9878d72616936ad95ca60a4131f48aecf45ceabfbae1d12b141ced35a0e8bafeebe52ced34392a41e9439d97f1d9d60e28765df91a83de22b4c6f04d784873f355148a13a35fb9aed7a087f39dc53ec750a65c6d4f4aafde91bba279d89fd3c0f02864468ab217e2e3f493af06416e93f2c8b964da65d42b2c7f81f5c9249ee353a45f5434457b9e45c8d1912ba813ae3a813d3adda625281e823f698caf4fa75779d7a6ffbb))))
(br 48
(br 109
(pk 9 27 0x6a0486fefd4ba315dad3010ca55a4d60ddd62310cb4d072f51dae85b214c81e6b69bb589ee10c6288ddea72e97da4af0ec1209047766410169e30c75a9927d7c7345b497443f988dba35695fc039df1ad32fc093f040babf6cf7075a594b2ceafd1a3b759a4fcbf41cbad202c35c5854ecb22ac80e23b30812bd0ad834eb1fab9110597e3d21888ba62dd3b03c2e6a874f73ad3219a745d3f36f4c3f838d69c2feef683b0441dde3a5d0773ba44310c75043435420d5d94f7e578fda68369572fcaebb22cbe3f690cb4df324a0e0d46a09772863ba53597c82fca1f7ca0e590577c997bfa750a9c1a52829be5fdbf53834041e41c1f10c26444319df04ca7e3fc8d19770094c058c96d8a0e5fab9b61ace8551b0e5ba0989067caf4c95d764998be60429c9aed7eb73b1261d8a791e69f357fcae5791509f7bcf9f9c0b24a0a7c85765743c1a77177f38dca2fd0e0d11a7c5492bb7a2da1eb7351ff537796efcbf3b34f5e7d33ba46af46b0e510d1faec5b57598b8d526d22376c8ad4ef94455d5f235a47675bbe88a21653a702e1cd2a71d1176f4eff)
(br 94
(pk 9 24 0x31129a49f053d75c287d7592456b8725c564ee5c8f56b6da79a74d2a53ad20a7b0164a54d47e5d2292aff7110fae2e3a608ea1329971598394ea09dc866a5d1fb6da61912f7a81bc683286829e12e5929a88fbb4c62fa254aee87b174167433b7465ceb80c1cc5907d28075fe354e86d4f4575de7752347f6e0984f7a4a46c19dca659ca2f8fa5d298ca09ac86cad34aa973d9d9d70ed1355fdba65f556e050142d047d62771ce540bc317c4a13331b2c7d254175650948d5fed265d06ebe5a0bd094ee17dad159086f5fd298edec2e3c8079db52f8263cbba01c2562cd6a184a590221c5c43db693e77f9a7b51a83285d518b0efba0ba186f7f5fe3bae9675d9647b469e46e8075d88ce76e837a3112a35d6fc8a1e828bed54ca1ec941a09762a967137cc1d1750757491a41d22a3562907495c2cd215ef356c62e9631dfefcd2af3497cd4f2b77798baebfd32079d87efa2d88b7eb195e0e27d3ac7faa71dfcda0c82baeb2fee1)
(pk 9 24 0x6aa284a873f5dae41d5b1fd0b0eb2e227941a2ca14d0745fd591646345061a12ba83f7d7a2f86404017b95175177b6ca3ba3d3fcb38fd013d0b0fdd4a21d158d0b21fc1d16eb2d725b653a84c6aae5d746c502dcc823a3765831aaaef69c26e82c777a1e42cf6fcb25fd8d850f230fb142d046e23696e8f55ca1faafe9e43a0d652c944b2b675e316450a9e1da98f510fa55078a5b41b4a1e8d1f9e5fd3d7b00bd169d541358ec43e079169c83f7b4cee753d65bfcc21d2282c3a158d61bce512316ec67a51cb02f8ca6593aa1e0a3ad3da66a2527f1903cf6bf8dcc2835c567657f4fe8631ff7b93d522dfe620fe2b49f5fd2b9e592e6fb0c3a6216612882c74540bef0076d112b9eebb674af691fa65de62797f4fa0575db445d545caf779670a98b3a6ebe868ed8d328cb8d051b95e7d430af43ef329f8d5c5dba2ebfc6eb10ce023f75dde6adb3e8be4b148a9227900f1474250de375e39b2e0c4453daf068750752fa483821b57e9eaa8ff5c42a0bbd9957e826b32b52f8fc83defe8be27057fe932dff0bd9f)))
(br 66
(br 130
(pk 9 27 0x46d182b6d7f975defea34e67b43d05a627cad6a0c12ea369f5c0942d4657b0b0f60b02feb5a6aa53aeeb00a0425eb2bd041375d1624aff3539a7d0657ef33a463d0d438a8f452a0758da6db53b1d3245a0c16126b1d2fda6555074ad8eb9a8fd42579d6a223418caf41a0b5111b982665120102a4fbc55c6873bc75673ae4682a8865a6252fb24af5f9aa4cbf796b4db125ff6a1c46572fc09b7a5b415697d1080d8783b1a5540b296d85519cd7e6a059191a8b49baef4458760c1fb1a5d11916f532db5fe0d0ea0dd749ffc3d0c9ccd3df1a3cc13bb0174cb4fb517066eddeb71076e1dad399aaff1af5d06939f2bb8c0257416988d3e0d43c3a1965890d3552abda87067ae516af5960b419ccaee3272640c6bafb14013728bd0e604fa160d07100ab80feb94622071191e891c71732f5d087e5f690693c18c3314db75df222f7edb412ea9d06887c84be6b12b2865a97e45c39429ebae0522d3207b497c320d3dac7ff59)
(br 163
(pk 8 21 0x164577c94ee6230ced2d34f8f20a0e265bfc77693ca6433c1c74fdb1384b8cb62365994354e5313cfa579f329ad074b4e288b8cd1176545d6da2ebcd0653416913c9c8b892bc275935bfa93023ca295ed691449f23ae2e0193235acfa4a02b4adc339dc32458212b4a1e372ba7de70c89234123376931d03d50b585d295dcd7954e3ed14ae787a0432e351417acaf4a8f564997d2987527d7)
(br 53
(pk 9 35 0x3563be83a5f6ccf78d2e895e741b6d050e1cc3576234141997692b9dc927967acbfa6793b2c8b84e62d4467caff39a0d9e8d3cb49248b328ba4caf79c46d786aff67405e8e782c8a9e797fc925ddb9d5b28221e4ba0c74597765b2bd1ebd89e1d53144a67bbabfd0507da3ea1e6a67416becb15ea675418b24e6b65eb8438d33df4d2daf79cf722a99e453a745357418cf8a27038b694fae2194c2c7de33aef62fdd9b6ea3c9bb1abf649aae80ee79ebbc039f322b18b8f93aec4436ab269c137504b28a125f2eefee903bf341652fd8b4b4db77fa1289de6abf5d93dff1a53dd76d5bbd3aac62779cebbfe07d05e76c9d4d728f2b27b7194c146a7775d176dbbd7621f6a0bce7ba0cebb8cd728c98a4eb92bc3d1dd234d141925659e468f62a158ca649bd95c75d09ee57658f71a1d3b4950e8af213dff2cebb0abd79c1d7b84ad4f65909fbc9cb8dd71194c15fda303b14ceb75dabfd25936c87c520ed54e0e91aff36e34ddbf480e06c039baeed62988475f23d83c1d3d8b2ae4a17ed565a43aed46b74fa07f18161d2bc3885e8f416e6fe89)
(br 185
(pk 8 24 0x7f425fbae21d43abcf969108fe2cb517effb193cea7a2302a298e5933e4c04fee96998f140abfc19627587b29b3c709d28e4d4be19d8535a54d3a658c6c56e872ec252653719eeca5ddbc53482a1281d6e950097e2b0a5be38261dfd3ee69ef18881f4b5e3d7bf58c463b3578058a1334bacf8999f093a98b4d461964b29659f063d6ba535e68e48b53a079eceec75386594bed3690112ac4a3a5af00bd80a2a35c98c42651e3cfee9bf14f7272f9adce6577191735498b714f4499e2c815781a9235859d46b69975e4f61673d6e317b63b2cea9e2c9971a894ab8d06d7a7cf73aa1108073eff09ef4f612e3210f51fd9e0e275d206a2e572484aed96232daff870b279e7cea234f2daec5942e3052ff0119dfd27)
(br 74
(pk 0 0 0x0)
(br 207
(pk 9 33 0xb2a0e87207672cb6c838b5e52caf45ce6496908c741a3d53076295dfd228555ecca494cbfbbd2720ad92b9d75322a340517d7a10156c5745cf3aefa2789564b8bfa0d3ca29ccae7d2c96d9e4e3d9baf2fe96f8d263d8f6b2151397f5cdc6571f2f714c7436a2b8f49649c88caec905a30aea5ca502245a7d1a156dee9bbda8386415878c5e8bfdd357369808af173761c0f3b7e66e8e9b72649eccf77f4481d7a35dd3c808f727b7628f5ed9e0749506a6697d28d6f1713dfd5928f8c4686527b675b66994ab4da41df983ad30c8db55622dbdcd645c0bfa241d31c38bfa83b4cf72bcfa8bab8f4a7d71d4da5929892f78513cf5deb188c7a27c5368567cb27b75c9c95c1d533cb8c14eb825962b8de7329dc1402e97b22f9e02db8db62eb264388040bde79cb2ebfcc4cafd8be47d313cc8a5f350713e5fa5f9f26844147b8eb93aeb25fe79a1167afca60bb25a6298f1ceea17d280a13f4cf94dd7678ff615c6373ea0de75ba4c67b112bf94a5a40bf3015a7beff)
(pk 7 25 0x251ad9be68e4f21ddd05a1c051731d640ff5b12839751c8cd1a0e232ef2311d03f9e930b2c53cf71f7ae09233b526d219d328383889cba02698b887ae237b0489cfa870e868bfdd7cd0e8b8089daf3c885643a0d3dd26ebc51ba2522e05277eeba997e8d6ea1ea3053d6137f8dd5375c1abb02aff9f)))))))
(br 113
(pk 8 21 0xa676f2e32d81f119d411859d4afa40bc914ec6879a4a77e21271eeda09f1a9f018a5b4143c0fa89d5fa02f4f9c450050f4a79a8d50ef3aee22c936cc761576878a0b88e0997ae64f4b22b2e53234749fb71973e7f96702c55e9948d1d719b755df174b1d0e7588c8a769e79efe6aad93913c741dc5b934e49672e454f3ec947aee32be110f2d8f37ea14cbb288d3cb3aec87b087f299a59973b58c2a43c2ad51e68bfe7f881f48f3c65759)
(br 157
(pk 7 18 0x1f45f5d6980ff5caf0b93c8bde3f175d675cfd5e63f53b4d76339d73b3aed48362bf8ff1db4b557ceb77b6cee2365a1ca51fe07a0ed353c11850bce7d3d197616595d4e164fa79aa82ce93cfa9c8f54a27ba9075322e981657353fc3aae9df4e5)
(br 212
(pk 9 24 0x164997b9d6a70ce824161db11b3d94f65b1feaaa129834420f1bba5947d5d4f2954e22b16ecf843baa74a53fa0f126dc99a608e3432a53b072ed3e82953f770664341777f47eae0fd64a644ae97ddedb1755e4f51374cfa2d500baf99b2af34726947a98ed9b6a6fa30aebd1ee52ec61e5fe7ccb041dbdcbcd8bbc63ba3336b29d54b95ea74f9b315417900fe79eb54ea596e9b62a0ce9c99e0999c5fa12776eb98af7b71c9b50242c128314f5aa13df4f30664db21517c4a9303ee57f18e84c71927ee8f427eac54a9aafe15a2256e5ba3b295eb41c46d3299a616a7cf2dd763d6bf9e623dbfb4d04dd6dea857dd315ff0899d9f18a999e13267f9ba41db43d1a2984ae9dd2a935fc5d6a3aabcdbcf07c74d334f6cea62ca3f2edba3b3a8c9ec939f3d6a633d749eceb74339dd95a832bfd7)
(pk 9 26 0xf77995fa194f32e110ee86b5fb38a129895f4c376610c89048671385c4ceaa94ca27848c868829ef617709cdd73a9e958e7b34b06ad875b909289386fdc8e839d7e19743944f7b32a960e1459761427565bfb80e2e84bae0eddadd04efa2dd7fc7607a9ca65554b9e3eb3a6d8941c933d7eef13b283b06bb3d90712138c8a6ea6aa7827741f0759e023be8ecaff4c6fb2d553995cd2c12c28442a60c90a78ca273c02dd6dd11f485aa770a8fbb6d4dd01c90b0eeceee9baba46813dd04eafee909f94cb885844fa29faa80fe79443526b72dbd32a9c1aff9ec468789cc37ebb092dac8c49377c10b8ee8bfe07e289f0f28bc9d44562dbd99552c8924db4db9f165078d9d188a715963cc467b02c4b55c7bad4db15376eceb02532829fdd316bd843ce2aeceb2bcbaaed23f374d24f53a554e9d6839744aa6bb0ce6eaf8f3f1c98d6d53f8fad3278854daa753d41898dba3eaf9a94d7483938a4f9a5e7dd231897efe6ea4c75791fc11d2646ac594dd8d25467108640f9f879196747aa9d9c8745ddd3697cca7e7f8c4d58567486a741c7ec96397dc62f8cecb262eb43e82436753e19dbba641dbeb871)))))))
(br 66
(br 210
(br 96
(pk 9 26 0x17e5d00d54ae6a528f91d67a6d3e21b92ec3afa41e4cc7fb16464b61b68c6e8a592e25936bec3a5b678904dfe57074944e2bbd83a0a32c98dac4f713a6dc65924b3c87fb3ef747a23438c833146de9dfe5182be94530ec69cde93945deb2bd3edd097ce27092c9e7b9165f4fb9b175729969c1caadfefea14311a423aca53bda2fb53e87d8dfb0759e419b5172c98a64690b5ddadb67893f61d7f449925f10eedd8ca7dfb09458710815777f84689efd08be3a650ed39f72609d0dfe295a955cf7ae01c126de58cc444229b99654ecfa213a6d9e17c0df821fbf472cf6a0169c1deb3fb8e3e5dca30e0965b1fec0cebe3a39bd6277f5374e10e543a9c23cb198209d080506240a7d1cdd43fa7c8dfb2983344cb4e02ab82494fb09748e91a2de5cf3f0a5a2ca214be51aecb2846af48b14b0e0ae4e8d4d81d33d6d37d0ee1)
(br 72
(pk 9 35 0xd4062c895d87f128d775d763aaa353e9ee3696effac89639ff6cb7d7f89b2ebeab826aa0544c7c863f022b6599ee82eb8673cb5eb78a75c26345709412cbaf0609930ae244e7ba351433d1e78834456e5bc72d79a9e4f741421abc93916469e6ed26ea36df67d0e2f87d8a93519e56ebfd3eff9b4b7aab53aed703c04ae6966f512a0d0f4477652fa7d4434dd3dd06bfdb2b8916ffa6cdabb10ba95dc5f9c1201a119048250e59148dcf4f8950e0d34b2b8bf36cb518e8dd672fa6cf3de7498be3a0e2d1fdd2073b8fc253e84ea19cae832cda5f49332a65f73c1df396d0e47c130d7c8fa51f39c8766c836c9bb26a3cbfb00c3a6a0ed11f7ae0ec14daff41b2ce6577fc8b3706f9662a2276965f2831accaff42eb95c4e21194fa8dff22ccbb2c3b84074f7444da6f57eaede713d19e5ff22d96773a95df60a0e9648cf58ee0f1fe835fe214f91657cf592a0e194f814469b7b)
(br 60
(br 116
(pk 6 19 0xddb2f5af6ea1eb7028ddfd096d0df49d7bb5c4065fad88c8f97eb70ce77a750a8d4ceaa86f8528bd1eade7976329b)
(br 216
(pk 8 20 0x4e58746e7d0282fbbc5099f7fce6c71f37ec2090d14f75769b0f9dd3ae1901bb01936bbbfc0a6eb51f3143a1f70c86732ce07197c98f1418debaabd37514a6d206facfa09a0ec74a8f4747c828f448968812835312b75eb1b4347ec2bb4dd381a1fcee9569419d40d036595dc64926c31ad862b72b45a665c134e5716f8cd3730493a0c95531edb94475365d86905d4c2d19365b554a6a3093d0e863cf)
(pk 8 23 0x83b2c4acac70280ac3a6678e796a646bb585fd2077ac485f3e60f7f14d85ae4d8e996ca1a0e95d24657ad4caf58340c951972b1f528fedfb1ccf83bd6aa865dccbedd638684a3a1fcf5cd899d4c8503524838aac4532dd5312e58a74e9a65fc24a94d954a27114d33e7a7cda375544295dba24d75bbfac2055d8744a462fb4d9e4e4f8f29353091eee8271a15eb5da1e5701827127028c853cb28c4aec92098af5a0d3665cf32bc4c03678687a929a63a1280b971c0551894d5159e4e22ccaf283538f51906d215ce9d08b02e53af8ebf0971874fa490195c4785fd0789b04f9e5f8f89c5857ecb00d4a5f9dc7e9b22d874d6c2f907957ac1d8dcf20710a2502b0834358abb1280a0ec734c75d75b98e5f0c94c42a0f33955957a09c40f230760cb66bd1)))
(br 204
(br 48
(pk 7 26 0x414182677376fc84f6990ce4ce4a9d1eda8f4fca5c0cdb53c1c87c22c92907438c8a63d45b75f2bfc50fa01dff4995d6e9f418070baebb7b10828a6b229a491a1a3d7520cf7ec7a338133db0cd8950f94d31d)
(br 36
(pk 7 26 0xc39ec2b70ce84927d23585e833bbe51edf3a53eed0cebfd4492573b8494d165ffdb243e4a5bf3bb31a9704cfa274d8677ada8860e41e646a4a214cb3deb2bd7f3169895a404f38e61871e97fe98e8d50585d70e808fca522c133b8674ca0e92e6db08198e839ec64331dc0c8b4d81321f0e541c3a2567b4c34cf24ba6d0769895eb06b08769dfd)
(pk 9 27 0x6db74a66eb0e9875a44e8390b3cdd24ba0f4e3d4590e193e5e413c390f7f9299107675de75c70fe235e90e5826531870ae612d222f6669bf6790e4e43c18135298e33e51176c94123ba071ea276144acad436eff29859ea53e5071e71c338796173a75c4732712bdbfa217749aff086fe35da06d3b33a0dd726762f59971c3a3d8729d0980c2199c64cb070ce43e4862d7e04c4cce19c7a933b17ad4b8dc3a83b51e4fb75cccb9da9bbda65994695e5fb141c3380d92651945374c5e98897e572524ddeca15696eed8bff4c84f93d8034f7efea3c7cd2e69839eb1936f1c69458097ef619f2c1048f9fb5fe7de79092604d20a67b120ab9a63a43818248c6deb9eb1931d1ab77acaf4c8498a0874468abfeec4a7e2132bae12bb778341c4e6193e57f9d78a65d312bd32baf06e309d5cd31d019f53787c9d)))
(br 216
(br 48
(pk 8 20 0xff842130ceaabed7cd4ee2ff7b2441d304f74d2077ef75b23739b89812cb809c542cb2bc0afb5b1a7b62129af9d5927add04a94218d9f2dc15b44ce355fada115db28fa0fec530553d10840536bec9438748b41a9d04c8a06a734eff08795301b09cc57bd22cee32352f9761a377775dff012bbedc6a156c757a6d81a1d84322ddf807060529ac804a6623f10dfa1c324a2ff8cf44fb575d77175fe034181536593b94a838a76fc06eb815f2a77b)
(br 157
(pk 6 15 0x17db706aa8143a0c65b17e83afbd8a3bb6d4eeb22a945f7b17d84f64512cb4261091ea95a96ed32d9e815175fa3c7e627bef1eaec1a279b)
(br 36
(pk 8 24 0x17f555364bb1da6bf76f4133695c34c78721cda248b0636b899074e1fc7ba48790f315c4ae19c757e7551a0fec7a5363acbfa2523f3606becd2d4e370ce25419d47d8ab74d9649caaa677b2fc21f7c9d29a61a9f132347483bee546dbe5eb529061257a648b3bae27b41d1b4e095db2e7d938be6ec6cde78f4d35f86629f27bc2695130cce9b2c9d5b2575b894f61fd4e270500da67db3d7e3e5a6f45f7b17ee25be387faa8670fbcc8f725cbf09895362ec1dfd3ba1)
(pk 9 35 0x10c504884be7fdac51a655f25798e35f590f57295d73b8efa79c9da02a747defc2734cc3144b1d760675418bebf1bbd8cb80714f72bc7e45d14ea830637d3e434c27a0ab6009dca938c13a81506bb6eadb4d869c6728433fd8faa61d1842485f6b796374a67374acb01aec030d53b1cc292e2d84cddfb0ec386793acb0bfe696f99be1088933cdd76d9514199f0f75c597b9a6f2051fbeceab69f469f433a4c3bc63d237090ea64277693d8c8d54ea31f28d8714f4b5e3dcb057ed2609b88b7c645050ce751b9ba65d15f475793ae053d6d5c6573ee107b85f613ba45b5e5301ac9a65f41cee458e8f97b013953e450f964fd41ceed30186576533ca140e11f1fbed132ee076caec7dd7bce37555114fa8ceacb014994c0a35e8f01dd679164fddbfe618894cc396fb01bd00bd8ba615f7680df6771b86634d31d32c8d5363909c4cce2871d5c59e7b308547e056598a855b79289bb46e33baecae032cbecb6cf0d374f6c34f8523e57a9d513d97e841ac73a97e192f94d4eb229c387495fd))))
(br 48
(pk 9 30 0x40397f953e21554ee45831bfebb6d0288c2504996da953512d2e69ef47d7e8732cce3eafd4de924251ed2e1a648e8843a83a1c92ea74a80ca50c924a771013962bf67d97985f71e5a6729cc7d94b9516fea550f4b8beee21bf1cfbc4a36a482a3b1a41845bdca6abf3688cfbef195e9dd8b4ccbb2571b8d34ba112cd94baec1a1d04fd9241db88ef3625713065a608bdb8d3be520b4d887f36fbc4abf7596e5b9f7edaf53a827da1849a8dc921fce623128f54cae775f90ee8bfcad922dff5d80da6932953e9b3abbce309fb069f40a232484c0d779677834ceeb9a9f50ea722da609dd4da7ca53abfeaa835711190e838be4225bb5f925e824647a0a69908ec52971ea65ba870900e41d2afacadd087efc0a0afdb4c5f035b32b75157652ef97fc928722cae090d36d85f60d52e257fc06955b108347ae997f0621052972329ac8a66c8b36ff6a5c6b073afa61910cf91a0b4441dea01ca6eb907033ae0a9b2caeceebf517b)
(pk 9 30 0x1e8fbe53e5926a1d06a1cbe17eaa032c8267130f73c0504b2f3b49168349e529a1c45e1c37edfd0a1f25118bf2a3bd7fb1ccf19c344abf3143fac43e19d0e374cb3a8d5fe3f098e6ee23453c925ccba6c13eb01834731d7f584f62565a71454ccf3d91621446f5a1e9c4a9b01aaa0d7f43aa50c7fb01ca6a0312925d0efe88d852af5c727ac61ca7b3ba1190740eafb6da48b650774ca57a4e47cb2a123f1c83bc60eab93ef669bfac74aa3934dfd425294c08f6320331f023d1d0750a48f6c731de8183243e0e88634cfc734f754ff60c9099dc74a8be1afe93985fd87034f90181a3283a3953a4b95501a9c243aa28fbec4973dafa55ba876a1950a6df4a41c43eef52948b7f52a4e8737aa894c43f613a4b84c0d5382603555a64604a7dde9ecbfc2fa17ae32be53ef3c32e257a1a1f74587a1a92e952561ce39b3edc4c7ba729c8c09a986334cbb69becea7c8261ad29f472030ca9c2f896104c8b47292e62538f39504a359e8e40645a554e6355234cfd30ca9c1a537d98997ca877f5ce97)))))))
(br 161
(br 113
(pk 7 22 0x1090e02caf499ed3280b5538f372b19dd3651ff91a3a2ee22a21628a6c84b7849c826159d22f0a9d0eb1a1e9b350ea3f9602cd4ee1d43b2215702cb3f1996e30ea9d0ea64feed63d54867735d1a87a1d1f4d9668a3bcce47dd89c8deb802373147afd0f7aeaa9e413513bb72decf91a46bdfb)
(br 212
(pk 8 23 0x43f0bd4506a9d2ed670988fbaf4457ecb308595c61ca0d59c281f1b7853c9f54e876349fd950efb5f93cfb7dd98bcc8d5fe3b678535cf1f66662865da89cc46436582d4ea09e4ae3727965ae22b663486f388c8b03e82a749e372b9779f36fe88dd37ac9e6afb7195d6c3e96f3db33ee6cd50e9f7f5851426698cd9d678fb4e8bb7e0ebc8faae6a84d31eb134c751a5725234f2eba9d5395dec7a2fcbfcf659a925dd6c1a1d07494cbda0ecf8cb6baffecc20d7d874af0efe89)
(br 223
(pk 9 29 0x9f13b1bb30c5339431e8a5bf3593d4e9193e1a3d35cf1d742130265fa65958be804cac71c316fa5fb121a0b2cd92733cf597364d918bfa30f7fcd622501cb2151accbb49413a22f59e774f93f8e098964c75c0988872b1a2d964c742a731d4ebfcf4f8b21953b2a359e1bb609fafc6453ea3cd4869f572ec9f63ae425f8b0648dc65753bd8eda242cb222f46b8217ef6cb46a151371db1159c42cb8f9078c8799c8dcf2cbfaa630bc5bb4c44f2678074d964133d6589e1cc77689e9cc7826a4fa18921d4d9cd3edb3166a43513d65c9fdafe7f652f916c743c57990ce34529950d320d7717ec74322c131527ff997e6b1100e7433f5a392374cfa1d7f49925265d639874f27d623534c13db87027da316831e01412f838a66ec7af3a289cc59cbfe0d3aca5aec3a5771cf8ae424cdd97db68d6565aaa9f2dfd89)
(pk 8 23 0x176997fcba6ae314cd4dc37a212db2c8d64e2cab93c0b3d3bada6cbfcf2884a0be68d4f9d742090275c04f3769d77a295d71e6c79510904f36a1e6eba65da8d6983c1399afc42eea72f97e4a67e398fa7b62135813873b5dd8e0361c1e1d75da6c48721a9cae5d4158cb229a1138c8251a36df4fd4db118e9a0afc62775923424c4099d6a092c9384e46ed80afcd5e8f67ccf3d13964c7ae214f91aa6330078afb6796416992eb1da64f3e9982474f5f6bcc76abe75f36cd268d2ff6cceb135fcca619941eb871))))
(br 182
(br 109
(pk 8 26 0x2aae6e37fc0f2113c51bf766dc1033135cf60794a7a2743d72ffc448ad605c3ae24522aebfeed5c5dde73dc01e7ebca748d23576298ae202278322ed47bfd8d4943ddf55c279f116ed27f5f2e9279d6390c5d77116cb9a8be5d6db3cbfcdca6833b810080cbb8d4f9f44f14bfcbad6352b929150664418b9c8a8e62e818dcc59c0eae7d3dceb3138de45dce47d0165d0f085972759)
(pk 9 30 0x7d926403afc695cbb5fefa5fa197fa4d3cfbb89646e623d40dc71dc9e2ba0cee62999bce4771eddad91e5965c1ea7cd906b2161177fa40721a39116f932e7b9e8082ce94833d58e19c19d898eb62f575cc5328b808baa56998b218d67e3ebab6c6f1b9e3e43e4fc9beb80b2d170a8f4dc32db8dc2bebaedb010fe753dcfbcb4179cd290d8eff976b2571f4dcbfc1f0de0cb396f8c3dcb13c5f41e5cdcf8fa9b2517e1fb583483af9249f5ca09ae49830cdd8b30b21b2c75252c93e280998939762e9fc6883e7b4c0f358f964bb25094647d492ef8de41ea6b31639dc0f916f4d44ed9451e42cae7571828165da653f9ad1e07b1c8b09c64bb73357a0302df708cf7a5b059a9761bac95d06270ca798415c6497b1559f4993cf6253ee0c8afae367a98fa4da9679451ad8e807308066602be9fd040f53a02c78fe6403175f59707ec752d85048e734d973515264cbe87c889ea988deb975040600d7e0ed347201e3825de81f9e33df584c7807389977a1f29d54ed7c8796bc0a3caefb018389a80bd7228167d044e01be9f202e17e91a52ef4ebbc9a8fd1e0782d86ff31dd75fb3d36bb718f415ecdb175f40596eb87dc70b53a273dbba1))
(pk 9 33 0x1ba6506066b614338cc59deb8cba9b00c7412fabf90a676c1202072730ea65157f0ce88a34fa04e8a6dee41ed20cf906a9ca7d709d47241d3dd916c377ab94f174fc6293279ee13f62f9062ed99f21b9f6ff5f8bf1ea7311fdd8cf2293ed9dabf95d0f7e9513d0f5fbb5d75f1ec24c51ef21395e624fb888bd75dafebf3f54ea9d2aed8d07424af84cf469f91413313db6c866dd60e96aa5b7a8e4c47ebf439ad4e573fe160a36dea6576eb95d7fa9d7e6d899f175b68d1934cd6db234c73d7efb5fd0eea46bb87eae929a8ba4ce7d80ceabfbaf3201a2663ae8996b2eb1f3ca283b1c8cf601df803d3ef5db33cf27b2e8fcfd4cafe095c61311fcc81e8f4fe5d5f9ec0aec3ccdb99219ec8b3e8aeeb2500441c49f6642dbd733c6c29e47b5d029a6f91e404f7360125f9906fc79ebaf8795f1f7af2a49bb8f5f6422719350d68924ee5753a9fc03826b7da5592514f0b6097276ad3310df6cf47e933ca0c3ead98d11ea9bcf176ec439ee8a06bb6bd36831f98b4cfa1a068c88a9e4aa559))))
(br 96
(pk 8 26 0x909c8503a42cd9ab1c924daf995a6a7cf04d54d2ccfcb12986fc41d30da42a4d8e5767b0e5649a8954ef5b768c0951b98ae9f444f5a82507e31d8fcb6bb3d692aa9773636e9cd4749b5f29c94d3c72ecb2db5fe7cbfa7b804499ed5467a678ee11f43ad2c0a8936875c6cf3b89dba052be59fe0490e4683cb614cb9f07f27c66590a1da4996ae09c49067e9deb3eaec650e048b63a0e758674c90d11315fe3b678f767a6eaab92d9725b9f30c699efa6997d0e3ead9f2c70c8d69c7ddded3d19f4605cb34c034e79d201679fd127c3aa7165277efe83afa05fb)
(br 72
(pk 8 21 0xe6aa924127fa6d71054748b2a233d81483924751c9ed7d36138147b28ff1187693b841d7500cb6870e90f94406fc617b24894d4063fc1e2c90a4515de42736806ec6fdb81e1656dcc52eaa248ae319cc39231a89dd7a22f9cd2a3a9b1d7657aeed363fc57a2c9353afc60786749bee780e9431ecc49be5739a3ea23fd85cfcb03baf0f98393208931cee637515f86e835de5817ec7b6aa8b4a1cf96e9d473fb02964f22319)
(br 60
(pk 8 21 0x229ea8bd1ed6c4784062de58f4353714929b3d62039dcf13355ccfb9e6796c4f1f27fae311cc328a955fbe9ea8b8b1181bab76573ae09032df2ceba9c1992db6ea88e9361253516a89dba6d2140195f3c3abbd3074a60a24ba98e7b0dc257f9f5d74994c1aca832be79fd2719ee67bbb0cb2c0a75e32982b8ccb99744d42526377f4cb1d4195c730febf7f4f77fcbb7b14657ab6094769c5b0d0e6b8a9bfac203231ea288dc5a54e6933ca9c33bfa65dba4e3faa75341aec6e5b617b09341d3b2c1a215d2b294caeaa895376106aaacb29e1411895b16c745b27cfa3)
(pk 9 23 0x1d2b2ccf375d849f7067a8b997692ed640a14c9c53c2b2d039eb9912aff7f4dd28c4eb7733d8f79e12e39365571f2984a55951e3b3c3afb4c80c32a735639d7fb8d7e45a6f2ca3659dbfa0f1cd44f26aeb9eeaaa7d8546373493623dd1d36906a657719ece35d8488caea21d5bb0aaa9973d945e965379e6794ea629e54da8c9f8b1cdff1ecf8147e7b5fe7d5b09cb61d3d1ef9c8647a6e2cfdb2c65e7c795735eea2cc18b269fbb881a6a7b3d2b9d5b48d1d96ce6cb5d84e799629c19d48fe7a55fd398743f9ecf628935d9abbc49e9d6ff0ee29d3b2c03cf0674add85cc793a338e53bd83276fe8941e5c4e69b3de50648d24621977a1d1241fd8b74ebf049f78c7a3d49c23d0e82a1b761256d36131e82914e6c2576aa0dc609afc76fe83c0d615916494032487425558d26dec153e87f24a0d4c83375f41dbb11a6d3e8da23d1eff6ead7))))))))))
(br 164
(br 161
(br 81
(br 151
(pk 8 25 0x279990df60d4723cceb3167ca2ebf896ef6b40b8c4f29de3bab3be22053bcf51e6a5c0bcfe1f25eef55b292cc79b24179a13df7dadebe0ebca9c1781e527155aa5aa75afe9a5a159da7d621545c0aab12dde75b1e1c653321afe62cf28703d52064a994cc4f62ab5fdde62ddc9abf9857fed3ca9d566189d33bc841737b4d52a7439daeed5d98c43a7e04d5b0874c4da66245c67de759be77be80d739bee0551058bdc66264f14cfb35f3269dd7f21a280c164f314f9f6fa6e0bc4dce4dc221bad564d218e9f7b30e117879a337cc330d610eeccef559899695655e3a1db)
(pk 9 33 0x6bcb50c373edaf71a8b0965142d43b3863d1b3663c537188f16a1fdcd268fd0f0eae702b8c6e5ebf9865f4541068905a0bedb2d581fe0ba3db3355f70918c5c13867d8488ca6d5656cc0a2f372e9b5c686a9231f686ee3f9b240be6b12a5877165216ac91e3600ba1b1ed2ca3d1336b24b3b8ffe7dbe98776616f85612091f9bb5c36a712726f82d635c9654e77652bb6590b29755517b8e295c319f1889214785a063a28cf91faabb092b9be59c24f82da917e10595cb34b829cf84c51f8bc2e036a68f5cf3e6b82e032c9b4ae2cdd9be5d04e17d092248580eca499c747f93d72c9058b8896b98e5f13975f45c8d9b9da1b2f0bcb4b3f613825e9f69e530eb64163ed584e1b2f0bcec7b842f2dff998c58dd7f14b82e2d4788d8a225741648fe686f0f3be2b297cc089b56610cfc5e17aac741fa1e15d849f454bb0fe1859a843b1251073b0bcea7570844578797817438fc25d8f56a5c14e8bfe8b340abb9f2eff71719ab31742f2d298ccbe3752e7d478e9c687a7f0cab214fb0817bb2ad654bbf70fe5761875cc53037909e2f5fe8b66ca8f1ec96037fc160564bce2339823139cb545357369670febb167fb6f))
(br 59
(br 151
(br 170
(pk 7 19 0xc73b5debda45bf42fc73b6f3473940ba39053283c0e2798eb8112e077b69ca99fc1d03c766277d99daa7d301e62f25496b6c62ca020ea4ce6179686c6e16d126e9f69341e0ec53c9f425aa31db4fe7b87)
(pk 9 30 0xd98a9df00ec4bd340ba9deb8feac17069e479bf72f3ee02f57a1f2e776fcc1290bb083c2fd307f55e3bf42f0689726b7bec69bf5568aa74f6c34e0bcf32d054fb37dc4776a20d369cd14a37b7e852dfa1fdf661f9c6e7b456ccfc39da240ad510eab4f8b72c2fa753a5e6581f253cbbc20d12c07b271c7926de606bd63f5ddcab53b1cabef21b64433f5b4c4eb894d189afd6f14a7967105dce0a486626d050fc7a868f4f63d07af31690fb42f6161b4cda793dbbc7b529cc923d41b0e75f549bf61fbdeed4f89ca652ccf29ad952e6f6711ea87295154eb0846519c786c75fc0796dda89843ada1275c99fa5bb48652cf98ec3fb83bf603f54bc05df63f94a8a6d4ced50f31273a745813e86d5221887349a24f0e4ddc654f5c061c4923d4f0bdaa5a01e1450583f0a5dea94396707dce1d24c1b2f0e82cf6f331c7a80c4802c708e693ead85080f5582d7242c7771f752fbb600d58f53d761eac395961b82849de4fc73e98ff621db3286ac0e55ea8ef7ccfe6cf24d98748c6258f330e9a3936604d999937edde12434ffda2d5f))
(br 127
(pk 8 22 0x519b85ea855cb8cae0b58c764f87f3448774665c3c06612d24885f4421b090580d64219f55a8d720b53bf77b27e9730c0aa715a973ea8c74189f758cac619f7025d21cebd8d9442968045b170bbd7219895fd62ed10b3cf889cce0a21e3008df9f1216d18159fdd90c59cb416121bd1cd308766f145d1998874c9d9af85a49cf91179c4e47f7fd92059a4ce3a0b8f03ff5d35643751c3cbc05dda88dd1572e352e7d24a8cb31e5b05140f53b257f5155a54056377876a521b8cef47d181605303992be05b2492c36bd44f5eb1fcb25eb3)
(br 199
(pk 8 25 0x21ec7075964f3b17d88dabb7d0bc7f0481a73824f70825870c4c6debb6bde87e12f6768a402b387a61875390fb446a5d56cb8a4904c795d7210556c7b4017a8675cdc1289886822df581d37f6ace2ce8a762f8495c762dc2718cfc52c79786e7a129ceb9fb1866f61ed45399ee4c1da1a89ed1e933999624ae0efd8587b3390d714447a24f69ce41c2263313f267930d7374175d264f2b84f038de7fde84b0bf47aeb93c2c7a37fbe9617bb4eda1573a0ea8f43712360107dcbc74aed55c9be4f4786c4ffb1d9ec06f5a9c14d50910f45eb5efb3e23f089f214f5cac68fa9caef612e30cff7a4c7b0b71a89aa0a0dac9468c1dfb4e7d9)
(pk 9 35 0x58c64d074dc464d4344da8a27bd81f6aa73b0984547d8b5dfb2152ccde3df682d4281f47a8a688a1597dfaf5a2e61d922682c57998b30cfd6c82d111ed66429acb0d9b38594fcd947ebc558347b14a1b2cde0a9bb5e47ec8bf84c354c5cc28996cfbd30a73834167b16ac81598bbc7e5743028fd8f0d9bd349ab3805be0109c51ebcdb6d980518fb4368b4867cb6dec536cfd1da2e1086c556d08b5e9cef598b16af86f95e6979812277f9f7197818811f855b21b2fa3d4b85eefc731fd6a77e85e89a859f0dfb3af4e71ec142dc2d52c8deec452f1ef651e6f0d96750a44c6f461f809bd766cfd8bc2a44c6e8be48c45da0979edb6370745e16018b3ea31b73e365c5bc43a03805beca4edce4219f8a8fd44df3216489002c54bf6b0b64e65701a6bbc25d173e4becaf5a9dfad798b5e73e6bfec37cf8d93e89846f382cf625a9755af32ba2a7f2d1ba8daa59648fc7b7b2622bd7d))))
(br 48
(br 213
(pk 8 27 0x174bbddad32ac0908867f3e6f34a1ff9a9fd3761b26a9965aa4dfb0bb27cce37119b4bd712c94ca21dfb1e5ed893e18957a4f2ca03f6e7c9f7b2f1fe15a10bda57dbd228ecf21534ac91fc984302d27b3ca4ca6597d9a50be6c3c5e662430c5b49e1d4ce7906a9cbc773ed2694cd3ebfe947c3a7584bbbd0e0be1cccf433623721cfc87b1be64fc3c044fe5438fb80a181acba23297bb5de760f73f1effa9c7e0780a8b49b5e4b24d5dc21e94decb287031de37029bcc4bdda2b69aa436d5069ea553f85ebed2f98ded506a4c6e1b6906e65da60a0d9a035b69a6ae598bee861b1181b167ccb8c6322c2af6ac17c3c7ca64986f3484f7ec6982e879f213cbe4fb2ac752679a78d4e7)
(br 235
(pk 9 28 0x2f71a29ec9a7a2797dde90977785a669ce4dc230cdb18f6420601e7216c99f43d778eccda449a4d2062a1b8fd171e7deed75c0a149563f8b43a45c20d022ede8b4acffcd26aefec3f6dd4915da9e294b6c7e6eca754db55be84fab36e1d76caed1b02eab9517a9d6b9dc602f6e93ec9e0fe5f4f1a05c2d4d4787624bd4b963fdc7ba14fa030af0d1a0d9745f848705ead4e1790e97919665c686d442f46b553cb2033ebeeec497b2ecf2030d94f8c870d53a73b090d6613f0a0a54a97b15b2a3c17313c996012b279880cca232d14b61873e4ab0d7a02d10ce4cae5fd84f6e35c9241642939a06cf5afb885b53f63da4c1731248744ffb059e69700a47a7b0988f6b380a232b30ebcf900e1de9e47a8f1d49a895c8d0bc330bea7388f7a494d219a59975383b526185a29f544ae7b1bb0890f922e5b4db65a16afedb188ea3cfd413d8eccc7e925f08563ee8983302db47c991e373f1d7ed5fdde75ccc2a61db1f27e6dd49d615a26009bb2a184302fd8d26a0a2aad4eebb0bc8f90ef085a862582d39cc39413564d0e9b886ca8d0105c7dd35e9c6f7a4b93bd89041737499ecae79952f9f)
(br 202
(pk 9 38 0x3ce718c75052b768bb0e51eb99f659a58150f04e2313ae3f9aafb814169b6d1e6950f232f03b7693478175e4fab876bf5529512dde7716b2b6d1ec51f79dbce617877261d2b9bdaf226828b9b92a1a05ec86c1799b64db47c2a07b2d94c4d33bf78d27fd85e938a6dea8f393f76374ce82d56bcae5e1502b6492f63141249ed96f389f055738ac0f658d00ca979cc069b768f0db6515e4795912b1a0a8ea982f15b2b6e7c2a24ec80de935ff5d1149aed1ba0b28965e178688202f754d6fdcf80d0c6ceda7cbad37d012f2b85fde8bbec1a7b299e8f6550f01aecdeff86d34c4430e25902df54e6dbac76c90cdb7da3be374d3f9131db3e3bbea69be3b8f08662afb9a53e53ff6bf47ec105f4bae4a6079ec7794335d14e6e8f0186cf416468fe693f95e44826738db079869e8f8f567127f29161d698edad1aa9e2d69a3f4b975c60952e259dd94ba5e3d9f5722d2ed12c80e1)
(pk 9 38 0x1be9b33a7bd6522f2ce3fcf25df1bce11795113163fdc6da1b0f5238d0371af68f85f44cb55d2e278f58b934f40a862790c7a9d8cb1b264d65d3996235af0fecbcac309703e57457790d94a9d1f1da79e54493429a754ef878c39ab1f7097698d31a5597ddb6d0f1d1dc07e5c23ce2b7695d0535a51ed52131bb1e50ec66905909e804f6432f1f70974a9894e569fda6059e87f158f5a60ba124b2ced22f0900ec27a8f4fbe5269e52676178e83d5fab0381e759dd7f4176b6d2a458fb91a1b0b8ae165c5ecdb49d10be97015b63d9f7779d6821ba700b4bb75477573e2e21fe7d2a009a6ad963585e9bd35c61a068138bd84b9164905c1acb52f944b69b6c0c4abc93443d23341ab0f5cad50bd774e3b7c8761ec7735a55d2acba3f7ca56a6614d59309771afa00f4ce704bbbc17d5a73b0874167b9f02c9f1fcd7ee037926bb4674e059ebe984ec648176aac3621e954a220d1e63f6dc689))))
(br 37
(br 224
(br 109
(pk 7 20 0x2a74aacc433ed348cf6c7e6d8ad0c5744e7c33698971b7a625819e4d32a10e2799c367a0d4e75382e7cb31e7684ba1d04c4c303248ff2812ffb8aef2ba43277945d155c0f9ecf427420b6d8f3343393135e4fcde4f9e5fa218e9f42a4d8def)
(pk 9 24 0xba37d1534bcf9309ef29a6739449e7dab15cf4a78613a69f42d14364f769133e9bd520d98b8dd234c6fcc03549abda7e8ff2a1ce964f6af5ced539343aeb80b55a634ac27bb4bc089666245050f4364f1fc029ab321f378f6e20b3effc2524f3dec82fd2ed75d0eabbf88a04aed93da0a69f7bc593aeef2f24cfbda1b7acf625cab953fe17cd1e589f63c3d636c352ef2a9279ebff80cde7d6caedd90e0b2787a996170153ccb230169d02ef90189feb2491713a3daf7ac9f0e05dede8f5eb422361c740585cd6aacf90589cb37a1d79061c6d586d1ef43426c6a98769c21bd26c7e114c920d0eaec4e3302de697348c5b0b8c763f65bb50c3a82d921039198f46f547b39c555d74d7a7c95dc618b44c757669bf9db8415950cde43dc5198776d1e6b51ed242c29a3b077f75fc437906a73a566723476378136c74f28f411b9ed39d87bc43a3514f94459c668847466eb934f30ade49b944e14fb40ace5e7d9f))
(br 202
(pk 9 32 0x6118e5e8a02f20d39ac60317f8f9a17822b885f964f0028a5fdaef6bdd2d2a790da7f8d3fe3a1e4bc669fdecde3d93f645afd09dbc3a15549130d8adb66dc5d1ef59862703d9486d0c437b3c8fdc5a974e7469248a3d0b8f6de99dc581552032ba971266936351e4f1882c754c3d8fc2b91e8ed8d3c90c08cc9e1b188ce08672a7c83f8cf6c7eb1331f08bcde63c5303cae62d1abb37c0738dd81c79824781e62ed657e8fdbf9f2413399cbe7c0b298efbb0294cae2ec50abb49f37410eafe5e00c6d122ec80407bca97548fdf343d45b27b27a09991b27c613eedf48a87967226a9718fd80e598751e7d0db64de9306e37541793bd63b2bac6033e8349e59ac97671659e69cc16275c5af278dc377a5902c362a9ce7fdd2cfd3bfb5b28885f949763a956193dab1a3d44c17a8967348d1d27b24fd4fe82d38b8b3b90b4cc19ed80b6646959764c27e3a54ba2b7dfb23c20c7cce4cefb3f5c8dc16267336f3b48714337d9f10c667d7cd729fd4b9e637ae82b2f71a976185eaefdce60361793b4bac91fca8862a8d11e5eb961b4cdf312ebbd376c3346a0d589)
(pk 8 22 0x1796479051e4b230999e7ae699a5e3f85ffb85e760fe06c73d916c6610ee5ef225c7a59b89562f4f37dd87a4e9bde69532edffd50c7490fec0fe37422a37a4e349a7ebb462d84ed7d877d646cceca0332dfc76e127d276e3a2e3f3c8fd3acf23f5fd05176bda46699d9409a40a533e63cc2797b0a7da7b401c7eef198ef19b0b5bda3701bd0eb2922bc9a6899571ae96fb47b10bca76ad3405017941430cbdaf4a750c59bd9961d8d47a9c37bd3dcd1f91f948f416427b1982faa30f4e10177af3714e79f)))
(br 202
(br 26
(br 151
(pk 8 26 0x4fe790e8d6a9b2903c05a35ca977ee3c88c530285ae514bc1feecbd34459182ceebfa29cc7ad585e1a5592c2f4d02bd8126aa4cb0b37936283729964c05c234fb46c0fea3234507f05a2dd815842f4fc724f542f0bd7334532697d187f06fe647c340de36a9ab8416055ce1ddb1bc9a6e735c576d32885b0c9ff67dbe87629bbcbd4baa54ec76a86c07b6ddcef8790fd34fe4fe51231ee57625a7f559edda0595)
(pk 9 33 0x456180c1b2297890bcb585af21f26370bc37767d05ebb2799c5ffe0bffe1617acc19a1a73d59ed8ea315b2a7f69a1e1b7e98b45d7f3ad05eb454ab6c9bde77a269ce087dfa2b06f6ceeca9fd460039134103d1762c2059b9338c79a621d7eae499e8c2fd51ebd8dc17aa5ee19470f0a802fd8a3dc25a1d71f2647be9961fa04bdfba221b28f6c512f618914bcd2d02f2605c1c835943a310793cfa0b50e3cc7d310f088689a2fda3d13e68750414452f5c85e3a7b0285e9e3ddc46e5de13e84605228eaecf6030bc25d2d4c2f496165478072cfa63b6cfa026f54f7a0770cfa2f0fd670b339f13ea62989029577635aa6638ecce30c2c8f59bdae40b119a5bd62b618ec25daf08f2dc6c397ee0c607fbb0548d14f63d0b0f3d3657ae7c1fc467b34ac7878f448241b8acfa6966e4bc3dbb4f9ec3b85e416d3a1e9dbb6319fd560b32d3a669543c1233023f4b47ec13b50406971b8049a530db0896a9653e87588221895a260d8288267eb9f0b7242ade03c3f335d82dff1b86e29cd4fe0b4316318de3935648fa7825449ef47afa24ffe9aba4fce7fb))
(br 102
(pk 8 22 0x51926122312e47c748a92573797334ab7a65eb40d1efee3f83f9e6ecfdd1f1e6126615b4d6661499e8cdc69e3791f4f026e427169a3eabfdc33bb65a551eca598571c12e4f1f966f619825e342c8d13c75969558c058fef21344c59e69cec244d1a0fded75cf39af5a2e5591a8b94f4c5a764335a3b63a09f9da43235d63fa5c0211d5b4c0ad7aec02f476774591a758b5da498099a3da7b652e3b63be48adb0fe7936f08dcc3aa1541b9014a2152332e0d47cd43e5724d1ae37b43d043f79951348c37b926bd8472647bc8934e6b47f35ba656638f256d33dca3c8cbcd0e8cd630936a28dcf42e7c9f0ce4d343a372a41b2b5ce44db34987634ba4d2eca83fa6a1866b24ffb)
(pk 8 25 0x74de933e9fa37a98f6f4b23da68d8f4a7338f63e19a35abc61bc669e19b6d339ebdb2c6f32c9b4c3ad52983634ba8fa31f7ec55969f4769a0ec6a3c6f0b1bdec33a9c71bc2e0e9354d76fdc0b6244c6eab19b54b27a23f1afa7dac6337ebc4f7b4911af6052c91b34173ef2c93721f7ef01c7a6fc206e35da8f1fa4d8ec2e302ae4fa5900eabed660cc1bbb8f603a342a8a6f355f6334694da6e361db1bc2c2d7ec5c820b02d566261fd33a22d903deb5e051eea89e3beda3c17249768ca3b9354b3e301e1bc2658745bf6c07430b30b6586c497a5d60387572f29ce35a5d559bc05954cf6c229e58a63a7d90f84b9716d85802160d4cf9489)))
(pk 9 27 0x2697f0f6de015ef29248741acb7fcdfa35391695058ddff29978ed5feef09666bf70b3840f485e42f23d933b2ae2a73db1d851668fc4280d660fe2a06a9fecd6bec169ce53ddd8c4542798c2f2427b12e1b8090dff6da5586fb37aaceb311fbb7bc639da680e4cd2210309700f08fde8cf300d842f791f745cf58604c27e2c6f3de21f472649fd99984173bc4d05086e2f67cafe77288e8548ba303a465f563dd394ea645298688527aa53b4cbedb5caa4f4f98f94eed31699594e4d027905da65f3d34979f2a96dcce0119bf71a37b1c9e4332cbc16558ce4c6e4200a8c55e4f4c44ce4f2f01a4f29da797b04b8ee4f4d1f9edd701e5538dca7dbc2016a71a17bd269ee39ab261db49a63588772f2110a9bd9d70a436a70a8740798ced8b90f30de8681da20d638aba33d8d0a9daa714a4d1701e87c8d12e2a749dac504c75f01a2ef932c2f7b941d759a4d3a7c205c46149f85e1fc0fb2d1ac2a5c56055165430088c66f314ca0d0f4b762b6a9ec7b4f234343fbd2ad0c923d23087d59ef29158dd84f50846a2c719835268f6f13c0a6a8e9e69c65bd0b29d27f7714e79f))))))
(br 105
(br 137
(pk 6 17 0x244e8a0b34bd215bb64d47984fb30a81435f4bacf35d89c16331aecce67585506c20304a10ff63016275e3d717ae61db)
(br 153
(pk 8 27 0xffb2f147f1ba8979ae2147f92406c7793d9f41a17a78f3b261830a517a0e3700f2984b58f767729b544661151e49c798342069e82f09d097c8b0594c46871fde5269bb31e419a1478967d6a91669505925f6db1d063f90cf74993efe213fe79219163f9a5b0d4e179e916432ba0d44d76da3f08fa1a533dc7c1784e2f42879ee37638fe7b4149a683733639dce6a20d3d90d1f849edbe308cd6e1313eb52ecfaea36481d85934791305d80e3704e9e8b86150fe754d066f68a47b2cd2fb6d043db157994b5a84f004ceaf6489a3ceb79866d0faf33ad92452d479fa27c9ecc331b04e85e50746671356189f26d95d9e8544e83fb)
(br 163
(pk 9 27 0x2f7902a5a87bd1e49d144f7d2956e9a7dc197678b665de3b8de4ee3c4d7bbaa404fa03bcdb3c29454ad531cacd68f2046bbe987c68338c0c8327c21d5e58406f1b7425d8a5179e38e45a55dd35f6d9972062bf598e10dd89e5a3b1182c0bbcae034d251c6211b17aa5dc469a03294ae3b8ef853ac460403448b014ad0c7e89e21c212faa2eb111bbc7994a458acee66931b266ef3adb310cad4446d2c2528948b3ed13db02f8c2f7a3b4158d14aefbbb01a4cfaa96d81c9132193c667deca6c39b201e97b20ea2d515b0c2b8717894f68a3349a98626de134f7bc4760d9aa3bab54aeb284e046b575fa01414478ca971e1a13bc94822913d84bc7b0e7b6a49a6b48fd7ae326a99a868867de87cef5088f2eb00e4c7969598388d769db41157de898047359b4bf4ef01687c89a8aecaf3acc504e617accf33bdb752419984602e4699d4d116517834c3fb016fda23dc21382d4a1382d3545eda89)
(pk 7 21 0x1073e612eba2e8af4934b41a4109570b7ecab215d95d06374f10b66a479930248ceeb7129fa7b438f349b53c5a57f231b66f599a3c48bc3ce6b1d064636cdb2454f3d0acee33fb0edd669a149ad98bcb427bb04af741a10a884c71579023c805af7cc863354b4a0a8db28a849e0a0910f88ccb37d))))
(br 91
(br 109
(pk 9 34 0x22e9a7eb2921add0e5bbeb4eda948dc5d8345cfd175a5113b9c2a7590776ca0d9fa63043b5b9d683fdcf5e19068b638862e85e9720a6bbde27e8ac0b8c0ebabba91df067b598d4353b5321d8fdec25e0abc396a76c2c35ced33bc6e8355b4c8b6cc2e8b9faca15159d6bb12e3177aa40f6cceb45cb363b4c36f115b6e4cfc8377fcc5d329b75da9c4c95d80db6271799306e31b06e4cd289a8ccc252432f543df34d10d745e6f54a08f36d9d654a6ac0ed54110f85e4edb1740cdfa42eb7d18cc09b33ad1741b7c5599f68ba35933ea690ffe083c3a9ae453213bdbb0c5e2b639b5aa1de68680a0f6c54d5dd9b6eb538a7da5de58d02c5e7b2a54dde8d312e74337cae31022cd318469ab4a9c1bb6ca02a66f97d3fcd00b6802162f0ddd9a68dda939f06a6585a941a294bf4b6675ce7)
(br 99
(br 137
(pk 3 3 0x1ebbccfb40302b5)
(br 151
(pk 9 31 0xf98048e49a33e9218875f72bef1c76644c83808a45a3313f24fd76d580b4e9fc5ce0a76029e6116d21d3b8376dff37bb4fd64f78dcd20d2d3a7712c29698757e94c2ef9ecc598a540fde3cc6e6d6da0e04be2b63a7f0ce0cef916b11be171dd591337b6633219eea70e833f68668b3bc0a8f91353ad990d4e8387476ed6a4d2d63807a67730bf405c94fe4d953b4c586371695935e61c05d5521a80e0d29dce493a9a854abdb3f402de9fd4e37fe602e49b7862d1b737bc62f71be141dcd5a663df346e19c63a58e42331b00bf0380adf3d3b8173cced2d1b4dd8675020e20162950d89f06c4b9d6aca6c7db06731168cdaf5c35531dadf02615b462a58c4dcea1a552dfa0cfa437ef0de515f721d8813b6acf9538c729da057b805a804dc5a77e48c46c3103a494138e95fb9e80d42b8cebb9e15ca89242f0d30dee37dd44605125ec3a04161bbb)
(pk 9 25 0x20bdcda5985f76f1059094c0a1d1740ad916cd13c1627b7aec4f7af984e925c85c9aa624958bc85ecd94dc28879e818b80cf34de422d03da000fa4f15d34d2e0ba2e8600ece38a629bd8dec63d9ac98f52682433305ec721f84666d7fdb2ab2d4fa2e0b5e43885bb63db6e4cc4d28463a86cbcf64e06cbc0cd3d74d2a7f169132cc0f13fc45e2e95809b38ef611e5985d4424f1d10859d819c0a533a9d6df30a69666d2f9745bda0cede930bd850fef2ff8ea43bdec85dd98d8da825f3bb503fc3cdf29850f02f182425f3aa7c56f5b1c02ba03357ccd90ce0977b4a9dd8e5f4115975f3ed005e998c5798388d8f5bd3708cba6953f9aae2b9178a66b440376330bdb31b9aa1c7f369070a3113e584685e42fc90bc7b876c2f0671ba7f11bdc985fae55887bd3d80ad3343a01b1b4d74032676926d29d8fd4321f1725)))
(br 79
(br 137
(pk 6 21 0x3d3b6e32bb2c9e8741a970db77d25e2b78945b604ef14b642a2117e50ac14233b00f5daa0b)
(br 153
(pk 8 22 0xbb067ca7885e75433100e991b9489c185b11028f3086bb45c083890692e1d8ce88f6879d48eb7d328d8799ddeb226311fb2958ec5a16a1b0c132c2dd522cd38d5f029ab1ec3ed844dd6888ec3f148f321bb5521b1890d4ba55e275c132a318064c8ddb092e3b84fa6620e516907b5bc2f528ad72776a81f0e51730c4a60596ac872330c9c3bd5a11887e02b888d3fcd6ae58f27acaa97886c4b92af9104081c918cc5a185e5321db20d38025f265dbe87e6dbdc2171b7852644c4e5f46918c1c45aed02d176141ca3bbe91adbffb5)
(pk 9 30 0xdf02f5a9db654fea7d2f7056a2cb3ac76533b82e14816cae437f6cd0028765768ec3a75dcf56df4a828dafd418a97a4d531b329279bca6caa77686d525e3d7fc436d4453fa0c36b33498966d9ed82039dc4a4862d471378efa452d483679cd348713acfd41bb4d9b6a7f21ef2a40213bd350163506253ac5219c8990686419be0e436c21be2907161136b0c4e8e2427b86d84eb5491318b5168eb5981783b63166fa0b0e51520259de2c5895b7a4530d8c23343aa5214b65856cd8aa4aec221b68a67a43ccecb5cb28284a0575349290d3a1f6cd8c19a50a0f79f9de626cc686d1c4f726de605413cbb476cb6e20b8caef70a98d411b5cf6eff9b43d82c753aac36b932a7bc4ae0a46ecc041ded3c9985a166d2ca0b7880d045a8ba69fa6703e10efd7a8d19bb5a4f23b0fe68b5172bb8c65e0444c6c1b751668d23235ecca709e21b5cb2c14f953dd82f5d08b65b68369219f8d9812f9ab480a86c5807c40e5da14ea86ac41a6b9b416d53a852fa93)))
(br 89
(pk 9 29 0xa17aef4366b986683b067b28a15ca9d6306925963b0ba627a9a3b19ca5a853ae9a9353a851b1d72706e698b2c045a38b758ed863af1c14acc9abef998f94c7089a1bc3def237035e94f5d963f9ec75d9735eb7ee44c66f99d66badde94c7a201e07779c60fe36331da9485242c27e0d61c18ca72479a4d520457994b37cd285234bdaf98d2c5c52d5c830fec4c91b3bcdcd7bf7fe30e584e7ef106e68ac1aca50a898b54eedd232d263f129d81f793a27618c4340d99c0dd2a7b19780a0cd740a25c15a91b9666563f5cc279ea833bae1b0ea69e909e5d41fc187bd732ed23392596ff9e5340a1d8e9ec0c65ebce70b447debaef9e1019e74cea07d92377cdcdc62d2ac770d44c24661e5a0d4e9ab9248671591ce529b5f32f9fa07bbcebbcf683f8744e7aa2181ee452bc8a9d72d20c94ebe5205356c4ea3ccbc1d60f169a6ade8f311a9ea47aa2c311a0ea7210b269ebd94e09faea7c305106e319c65ca0fafda37f292f2e4dc99ea4a2f623398741605870275f54371a41906b77a8d7d)
(pk 9 23 0xca355d78d3ae5a7eb248de362c796dbada44e730f5d8b47c16790294c82fd3b38d8f6307dd75a47e87a73b28b4f402e38d5c958d339c7e060c2c6b16c741f5c4ab7649ebe86d71814ebb0a09d876ba55d8ceb05d8b690167ade86c5eb762c0ad406db7b30833829e918836115b1cc44a76d91f77682f8feac09f275b1c571a3ac62f76c8d034e71a9d4561abae3fc29fa1b419673ac6e50ea3721a0f5c7ed9ac6db2d0ddaa62c712b65f4010fe1e61fec7d73f4ee75da995ee754179149d62beb85b94beb708c463ebb2ae9d715e498aa4d48785c3fd234aca0baa4f7316935218107fc22e8b45faadb4e71ecc584140e828f33ac53046ed4ae15ef5c5cf9476232f815a9fa02e486c37db4181d05d571984565eb78d18ebad2078091ad46be55c8f673bae065bb29b7d76abe99876028baa5b67d356129876a14362f3eb13a9962f6631f73d6555a2ea9316dbb9fa821dbd9f38d4e7ef)))))
(br 77
(br 175
(br 137
(pk 5 16 0x15a1788541a495d95c364f05b8d0f58d445e3b)
(pk 9 28 0x2ef3aea40f1686c053aa1bb53fb5435da8d77e9d665d0f976a7f99f21ad4bbc77561b3bd1306ec42a4e4101d0f6bc3675b54f757ddf371a18eb6d8910db6efbfa94ca5dbb494a921e980c54a1dfca93b3a5b13b88756754fe31ef0da84421cf9d2cdb53cfb0b5cd40f4fe4ff69b6ea8336f5436efbcced12c3bab6106f57b67c8c5a1887e653dfc9fef16ecc5498b0557dd7f0d95776ef19c01a93e5c62fe05a9d40f4fea7194bda9768ac7f9d41a3b47d4ea2afb862f51f1da9eec097fc2f9b8dae3a967de6cc497635623386f8c6097cefa09355482454fd3dc5eb3e759e41a04aee51fa095dab04a26778d95612b1db01bbd022f3ecf9dfc677ae907449fd53ced98bc1acb4189431e71209254e405b5c2f12573ce0bd53c9f5c675655980f7782cf4ea2f6da7cfae33dc1c84a44d0f1b9d416d5025ef6a0b7895d0d94bad786cf20a6d8afeff9805ab6a9130d9f4ab2e9fa44cf90d89bb14a3ea0eba9522c762f5d9995201ef0d8ce7e17974bb7a7d1131f7bdb33ac0f4fe296ac485d157795c14878d8b412d6a1e481d5a9f2122def7ce34f7539da0a1b4feab7886f7bae9e68c613e5744a2f0686bae8900e5519967c3b19d4e2d8f))
(br 196
(pk 9 28 0x4ae82e2f1b8cc12f70a55d1976595c0f4189d738bb561512371f3b27b8670be7cc22125dbb3f05e042affadc361fb5052ecf164bb415e4012fc21f9aa338cdff6c8ef53793b5a9f4ea9f9327c0224d5eb21976c56e1b613d94daa7d3aacc0932c0bae9f5b2f16a2d5d85e9e02998264cfc3f098f3ab0bff5217b7977460961116816a7524f3a8841405a32a764bfaa6f337d926ca7fb47b82cdc2cdaa4a4e05425b35205bb419b22e50973523cd0e1d052a454ea7596630a5f7683c254f79de352bdf343ae44ec91fb76caaba951a0dbc76ddbc81200e831d05c4e6a5e7b00a99767e49d4a906567cb4d945a21bc8b337028388672bcfac45fb70dc687ee668fae4bc9f30b46932ea8e124cf149e11d63d070bf2c1da25dbf8935c978685e211d51a88591a351d0538c167e23f26752702c0385468fb2c6e7313974f7bb10bd893c70ab023a0e96c69857b9567e21375c85e1627219ef54ab519bc174f89c36f3d74e7)
(br 189
(pk 9 32 0x4f9bf9c12d93f5a6ca1b93379d2d27064f8f556d3788ad4526a51b39f14af489a345e7dc388bd6388b4f2932bb14ce1fcdf2346cd90143d1c4ae072833c91349dcef99f926ea03654a7e2d19810ffe727259c369fcfd3ad49bd73be6bf98abcca339b76e3546a0c667591bb646db8f65aed2defe9fcabd320dfa6de38f6bef11591aedca79422116a559443e283445566f2f9167e966ffbe90f0a93c7dcdf169e84f06d93aa89f5743d0dc4a419cfe3424a14cc7a8d6c84c1827469faa4fd19b66ac08f7c48986cfa17ae9bddb761385a3ae36ec130f0dc74ae468d44f9c12a6b734df4f22eb7e483535d0d85c61beda1e6f91329b0ab70ce335d9fbfed931de4166f3ceea1b76ac65d0527c04c2f244cde7e974d63c8d0fd21a01dc62d4ce6a236102570d9286e1b4fe878170a7978a3c24bb4641ce7)
(pk 9 32 0xa63335ef47dc4e751466f1f866c79f3aafeaf3154833017b59662c02e58ad0d9cb1ce06aaa5e3ae3bd0178c6f1ff682e078ce1fc056b98b47157dc4286e33a9dac5aa51dfc43c7c221b545e6ae1250c50cbb7ea3e19e1016fee36cbb425758f49ea42f5194e1e34ed04fab403bd63d3ad989de275128c746b393c9976cbd3f28f8cfb854bdd858d129bea34195d73b6669f69889023c8af3f6c8d7831e4673d90d5f7316f9aa51c44a131e1282733ebc9804f53f80b1a09c57fa9356e48d5f49848181675c7697b43ef44a694a719d7f028f1898ccfca92b02d89e441b64a665d467c917d73a98e458094cf73e6f0f93f8f3dcc4c2f225f114c04d58f31129e8fe4cb4eb87b33548b47e7710c9e6f023aef51c489bb552a543c68439f2702c864a46f193e3da1c7b1b43d73b2c86d9a3e8daaf15480c4e217516884fcbe2fc229c98d9c28f5ae2d2f95d96bcdb31f8dc339d4ee3d9789c8d0b011e3d793309fe256254896a0143f2f02a31ee3d525f0ceba63db8f1c77d4e7))))
(br 63
(br 182
(br 137
(pk 5 17 0x87480bfed78950ea341896cdf375c0ad53a82ceb)
(br 153
(pk 8 21 0x35cbc6a45c5e04bea621d98d415ff6b81e9fde25f51afe036cd04ba271685ef7765da8dbc65c1c4303cac037b19749438169f2f068865de5afbd1860ffb21df41ecf82c4f631bec06f98ec9f2d3d835065d3ee39465480fd80f2d0af1c7adf1acfe51a949fd53dc984e7301508f6aae33a8bc5dba8145f3e3d17e58f6ee4f8bf1c09c12f96d7a1e932f02529ee1fd3e6b9cd16350d3ee1)
(pk 9 37 0x1eae50e491bb64abf39d6f99ccfa83298ebfb378c2a2c4e7541c84163d62e03117a661051d88bc7bf838be63d8f522c1c4d28160a3b20f8e5de87d5e77c3956be12c18d75fd06fd2feeb3e8a42aa7b7604fac73dc6722e8980a57a198e5635f48b9dbcb53fadc36778c2c741bb2edea0c2ff12ededaa41127b81218ea17812aced74fa179764e83469f4066b260104e18ef964587f3aa990e13a0a97cb32c271cfbf63c849b3c724e90de25631c7be2750241ef3eb090e7cfc016f014d73f44a528673d2f3d9f67a067b833d596622df63df382c92424fa94067b9eca75500969dce66a1b5baffda5d8144a0371bec0281c28ed0e1e81c27798543dd8ada41c4d29cdbc016f3be2e44dda6a888ec862f553231805d65dbda7f12b70ce2d0d9f6a4773f504baed690d)))
(pk 8 27 0x17610daa4ae8394daa13baa0c1fc7faf1b9e8f5ab0f7d8d4f965aac0a2f7cc4a5761fddf4641d863ee8bbd6fb41966b9d0f0949c48ba0654cf8273dc2658fcbcf929a886be17eb542267ef66143109e477559f8850df67a171e2610bb519c3b0cea30983c120ed51844d4a0ceefb01be7b61ec879256074fc2f6a6cd0c07bd12868f621c25aa71ed5615a3ec27b4ce837694cf39395284bf9d952f5a1f1ee86b93b53ea7481c861becc24a3f986be1aeea6ac08345b1a559727c8ad4ecb516b89cb30dc2d3ebb6d9d6050687f10bace73247efb7d))
(pk 9 27 0x4f55874a337daf42352520d3ad746f8f7ccf935a86bb2cd062d15d061f755a0c76c24d097b26bd50a87ae8f50c5a37ef09af67bd1a0d635c8f42c921d3e4c3963d98785760b139661d128383608f7a9157763f825f4577ac87f61b8ca4167c4fe175419f45dd520c0ea27046c213b9ee7c3ab180daf71a0c1a7ddb174ea4a558351e0b89e68d706b2b5518cab618cc76d5f11ae25549e584c33ca6b0966ea27bd8274219cf60a47abee0dd7b5408c36ba7cc3830d96635c343a9a13858d7c44836129f77b6c56773e45dcb844bcde26cd743d72fd9f89e37cf9a8a53290726f6844d70d50d8b5da0e19c0ed1d3829d62ec7a0b3e2529ad5a9366ea017529354657abeef67541ceb480e4738b9e6a184b56ac560d37a3e2ddb134eb563602a973adb77f27c1ec2ed3db41cfd9a579dd769fcdb519dd7f4fe0d3e467ef3090cb3a3e051da94f52bc569fddaafb9de16698cde05401f66ed4fe2ba332906b1601bf9845f2518ce35fb5d8a9ab0cf941ea95ae367d16b10fb8f4a77b47bde043a0d4fe7ca9cbb753e9b624362d258d309e884f60b6b8dcaa84959274cb83a9c750d27c0a9e166ca5daf1719ee57419ae0b5286e88ebbb7dce7))))))
(br 174
(br 109
(br 137
(pk 7 29 0x2fcba3cd5e6b37d79a39454ab66bf817ed2c7de8715e4b22e593b3fe6667b665f7b9167c57e522f42b517f17694a974be8aed19c12fdd66638327cd63c4ce9622ff48bec40c03023525)
(br 155
(br 175
(pk 8 29 0x1ad1aff8277b5c7e6b2635fceb15ef779c8bac8eb99129bf712c896ce9fa45ae7488cd32ef2cde763a2894563f263d98b1dfcec67dff7658d18cb9f31904ae3f4449ca6498c429ae8ab9ddef3aecb3ae22535e19debf8133df42986d0f1039dd8c0d92cd30efc251efb33ae8c83d58ae5e17aad729b9e2fe2b66493acbfaa9073b5fd72578745ed70b3c533e8d6c3dd4d7f129f2fa30e22a32b8a67e5f929d65fe99f53565743ac3b0d9f9e8bcbf7b99cd1294ab8b7eb2674c57cf2e43f4257678e8af2b16c4afaba6ccebbf9adb421f2feff8f)
(br 105
(pk 7 23 0x99ef12d7f57dd8e8b8a6a533e0b4cb7ab128178fbf12b7e1b36cd54db35ce8f933167e812cf65b67b550ac76995dde759faabbf5d0bfb0382d42b1ceb69ae9d80b41aeb6d867e218db4aa98d8fc83824c67ea9c5d2d1ea39a1176e0cba3f4a813fe2b3667eef26c110c45175dbc83ca15d7d)
(pk 9 29 0x7e76875fbb5a95c566fb6d74b67a8f1b9eea35d80a0cfd21f26758cc2e97d868e217268bb7e57619b6fabcd7fb50fe4cbfdbc76aeb7c2eb57e9898ba9ac59b6bd443d988476ed830879d0867ed4dfde2eb6ddeb775963333ff76a3018a4d3bceee71ff0bc5c3b5465d6cdaa98bcb675aecbfb197e097f4786b6ceff1585243832bc08a443336706419dcc9327e295fa5ffbc2dadf3a62caf55808fc554af4369896023f55a9484df5d156259dd070e82cdeba5b35899cedfc1d5ffde2ce0da970eaebdc4d0d82e7ab75d37abc57a2ecc9abfbea8d173be3c5feff3301e1e6ce9751ebf5fe3f9ab1a4d466b559f76da802ef6b2edce02e4732a6b3b94ad56345d1e2585ebad30124eff2f9d6ab839e1a99d0bf5dbfc3aeffed3b3168b8cd0f4ca56fe3f1750fef1330f732655e5feb30dcc0e49838c44da3597408f4bfbfcb3479ceec2bae8fe691ebf193a43955ff046aed17ddeba8bb1c6f814aa087fcdab2ff7dcf79)))
(br 166
(pk 6 24 0x21989f2c321e2ad45e11f7896ab16e1c59e29e4c37d95cf2cf593ad06ba459f359deee34a0d766ae75d87726c701)
(br 163
(pk 9 33 0x2dddebb2b86c562cb2933de4355d8a153cf065b928575dbb33cadf45de9459f0bba514082ab76728ba2bd669bb8bbde67bca0c569f8782acf694f9e40c0171b118df5741b593bf293395ead5d2cb1bced4fd6aadcb1a9594eb05daf3e90f8763ae8dc55760fba47dd767a2f74b5d25152fa29425d2872318d7bd748b5db1cebf582be93eb1d757675ba59dccc0b6bad5f5d2d94a1e75aecb3428bb068f0cc4ad20618f9cb39f3bd949f036d810cc5dcf812b095e5b45e659d1594f6bb838479e769a45016c3675ab3c0eedcfd2c9aec377b539839cef1dc898794061e3d795d1e4ac3b8345c83a1469c39f1aa7ddeca8741976ff20ecf3b8d689eeb9c569f7d21c0c11c52df3c8a16359599d4906e1c0b5908c9204cf792ff459f9a20df4ca45f346d9f20c54eb001cb78b88b35645903db5320c76235d80683cf7d84a161d978168a0ba8529635cddaafb3d653f57fb50d5de7683b2999b3db93)
(br 98
(pk 8 29 0xa606cdfb89f2abbf90c799dcc4ed116a731adc5be8cb7f9124516698247ac798cffdf87721a28f32ff52888178224adbbd95a974fabb0b38ceda15528f015da0ae72e916d25e3531637c3a459ddef726cd73065fd045dcb8632cd1d91602bb5fae71ad4b0cba6277838a517a8777e8bf6ae71af78771e7ad9a0cba03262a6440c3ba44bf7c9ad63472d4fa0341aac007db0fab35bbd682bf23d0dd62454d1c8081e79693ac76935c95817272d51f62249c7b3a1ebf594faef5bd48fbb6b9c47bbaad946ac5a7bee025d3ad0406be3271511586e79b50975ce5d6980bbd7628a4ec88bf0635d22f9eacc6a74ef458d60e01bbc2e7700f29bef04c4c9c76ceb3d33)
(pk 8 33 0xed1d8097f5d07bf380cb3154fbec166f5dbb4864c60593e7a4a6b12dda287d22d32d885a625bb5df6341df955ca033e8a8d7eefe20e5fdfc8c6ca4a0348ae81bc33451253acd54c15357730d98cb8e52b15734563a2fd74bf48f31da5ea75e52194c79afe08566ce7ccc6a79399ec998934ba827d0d874493786682c4d2d428e6fa7580c6bdfb0c19b13ac2d4d0634a0edaa4bd8f77641977a505096c4fe63690713be4c694c5a86c2b839402aebbfd26f001c98cb35ba7c9c9a8f34992c50536632d88db30a5dad4ed934d48726636b4cc1bce49f75a0c0199ae8660078abfed8424f97b7dc3a0b2989499a2e9a21be93eeb0d577148b5275974c4ecf57cc2ef8f))))))
(br 104
(br 137
(pk 2 1 0x2d35)
(br 102
(pk 8 28 0x2d632c8374d1d9bef5d8672ced785ba4eb1ea5347226e69fa8cac77969bea351150df2fcd9f23e2b075ef9b3f2deff37aed3f260de4fae1f8d2043a5615badd75fd0936911a5fef94831de567e41cfa3c3f0b4abaea3353796f9253a6963aa2d243860d66fbd92eb86ebe3d53e9e4a9a80392919a637e2c6ffcd696193d338cd3e19c3b8e2b8188ce07dbc987e926dca96f0f6917d5e6c93eb97f8dafc329616dc05d2d33a94b8cf4bde77ffd550da3e0cea55dbae6f6924cd11f58dd66d9b7922b01ef11f9b7f82c037e3ac3fef5f9df7fcd88fb5031e484ba855ba6ce2d66bf0742c2e21fc59d60e7059669241d26e4da7856011ac9e4a3db63507992365d5fe4dd205fae0b0d66ac93dbd45ff27973dfd)
(pk 9 28 0xbf9d66799e1d21bfccc333eec87e2933eec0bbf546c70ce5ff3e3e95551aa9168384b8d76324b0e6cb7b92d937941d875fdfe7fd3e04463db1d64d2a43f1c33f78d47ce3f5c1f7ae8465efcf2fafd228295768a92a1ee14667dd6f921f87d01c93ac7d3f19b2a1cfffeefe94396cbd0ce4f1c7c815be778144b6ab2350fb9867e034a8b433a0e3e91654c1d793b6875fe5b24c0e99dffde2d81084cd747ca2f1e07f7207afd3219d225b439f20305fd625bf419c1d12fd7025c56a2fe808fd0734a6ba7ec6872dd2e0fd0e526a999e7d12cb69e61afd9e5b5282ff31aee4a0bb4a66496a8d9748648563a3f5d416d80d2ab9e6c1d659304b93527724de52ff825fe379e67c79273e1e8b5957507490eb1a98933f12d64bfcc9ef488cc1738e550e4c92c25acb5406cb7f13d9e93199644b2d877ae43d1a197f8f6dc0b40e5993d225ffb32957e650adfd1bb0cfa9a6f9df1eed16b5b7fafe6c174a88b0c0e52e7a09d7ae6519c5ff9e4b692cb183)))
(br 99
(br 137
(pk 4 10 0x8fa2b53f5b28318cf9ee5d06745028f)
(br 171
(pk 6 17 0x19e2fbc90f5d35941eced0fc3454a4d7b35ac987289ed2a85ebafc2ddb6ad269431780495de9f)
(br 95
(pk 6 20 0x17e2d955c93c879ecac2590766e3afebbda4f4ca5675ce9433bbd7e2f2d874dad2ba0b40d2ace9d49ebf6977a11ecf9272225)
(br 155
(pk 8 22 0x9113cf61e2ecdc2256a2ef78cc4d1d96d74746e519526958bcef1b811f2c2b1aac5e6b7796db4421d5caacc4d73a2e8881567d2ebb6c1d875bddb32d37ae9ff3aefc9ad9366fc14d4778780b3499deae8b47cd3a0671589576aa1dd59b32fd201bb0b44b438f3769a467828b97e6616a6af36394a759a5eb90e0be69ef458eef02ca846298acb363ae5765b619d6332f21b18436c9e9245642d994a758cdef6e282ceebe16ac7216d8af3c6a53013ac761519b3c9ba564cf228ecbccf59398eb9d9cda8d42c599a21e5e170ecbad9a080e113d84948a3a2cbd93)
(pk 8 25 0x33d885615bd6d87b940dff2564ded3e3c80e68c5b6a50d319c2ef38dcee7c95e212d01b8a9f311bcaaf9c5e535aadff3f4da5e1580dc54f958389fa6d6795e372d8ce5f0973e5562d0b654ec0ce794fe503c0b84d915a4cfd28afac99e5295d26f388c9e7e95eca6d21ef4367ea0e5b119dcda595c85d262b27833e502db33b1ea4d5e2993e6866d2bd8dc59213c8675fcda7eb3d94ee07250a161b918f3634f8a2b20b8de68b26844ed94ac9f3362104bf3c62da0b1d18b660ecf314a533e4c8a6e3ca4c671e8ec3c2d85caf3f4a535a4c6f4283b87b4a076f2b2258745f631fb3e05c5594af677590e908bc0b34623fc661996917dc17ca1d987148f0b5)))))
(br 94
(br 137
(pk 6 25 0x754faed2a629947a08af4809d6ed198d54db6eb9ec8ac25e0ce4a35693700ea8d5645361d90cda60c374191)
(br 153
(br 182
(pk 8 34 0xa6d4c51576bfcf27b8de6db60b24eaaceece514a6e302a0d0f4f2c9d47b2f1ea17d7fa7cf8d9454f694bfcc53e170165e66315e16373275154b9ade9cc627aa0ca6879584517a7bd3a90f7b4196f1c2b5fe5f3b1079b1ec7657343697b1c2a756db55a598605969d5aa17bd29afe3b0eeff65cc709fc584b9cc866ba9da5d726b031ac2dc7548cd1e0b352cbe83d3a8b4ee0b8ce7d3f5480f02c74d2395fe6d7e8edb64c8ec5a065fe8fbf89e3b0a4ea4347c6e64e9acb6aa8150705d7f6711ead4bfc0a8af7841ea7fb0d34fac76bdaad301a0cd6b9cf)
(pk 8 23 0xf3b984b5eb219dc7a81e3eed4a6038a7593d8e1ab44d47dc067767b1e2af8350be112e1ee15dac67d2fa559e8f29a6e499203dab3d7682bfa94511e4c47e5ecf8a17cdb16c66bcfb95e9a532b0564f67a0ec336214af16ceb179b42abfb8e1eb180d35ec624a969b4af611fd58952297da8be792b2f0bf1d073d8660a3cdfcfa17ee73c1f8671dd512669d8ea178f4f2023b2b416da54fa3dad8f20bdc80c19d3eea1597eff36c7f5655a9c55fd359f061996379418172d01b6534954d35856c6e41e4acda5ebf9d8b983838f49e839f71ab4a278eeac55b1cf33df4ab192f3b341e387da21e6d93ae38f306035b1c6cf6a16c1c796c8ff31a098b5fceb5de159))
(br 157
(br 98
(pk 7 26 0x11efb065de119af976762edee52e4ac7ab6ca63d82235c4ab733dcd28babb0195ce6e37b0f7937e3dc59deda8fac32241b08f77a861bf84f747c46b8a89ee68f6791ed6d769b0195dc64ce3a24e148a68ed63555736e16717cd4d37f7be12e75faa18b575)
(br 91
(pk 8 23 0xbb9f5f976be6966a34b6e59db616e5c23cd3a17eee893cbcf709ebfaa80aec169d41d926f88c16ca2cf847b7605fd63b02c140636deb25767902df8f2d2dec7b05ef6f572c355436232b014db2f413ac7ad5dab19db7e233d80c7613ef70b9d6372b8745def1daecb588f254937a4a99f316d90cf2037a5f03fbdec9289fb72eafc06652dcac5d0edd9ed04612fbbad97892470627cfd013660998b452cfd5d6bc9f2f0b454db831f8badbed0b4be4a5dbb74ea8d5256d90cd4dbc2fa1bc0b84bb253e8f36bc2d12ae9883af282418320afba89c815adcfb84ba1a6750e51f41c9ebf419dd6365622513c8c0bd51dc9e5f6d8ac5a99d940e276037b53)
(br 175
(pk 9 24 0xbaae7569bb4de37059873e4f9680a8f4f95d221b7ad850675bb0045adf3986cbb3504432fc95847b7ca9d6541d059271b5e753dde4365fb0bb8f5da839dd22feb29cd0586ec5d5da0c1dfc1592b0be87f70dfd043616928fd9c9bf540ba0e0aa14f920eead534a768f77f7b953c6a75a8b4ba0dbaca91ddd8bb062ee0ec27d3d8b4ed3a978b6c2f47acb8f68953aa4a6fb986aabb7f522a74d2a0eee016897fbf2ff075caacea17b240522b63dc19ddfd6ac11ec663c30de77b9c369f35dfcbb2d2a608cc73e0a3aabe132ea7729720efde4301cc66ccb4bced83412b152982564bd1ed4c7dc920b58c560adc993565dc1933aaaea41c4fa78ad33925ec2a1f751ee0f28ea02cd570aaa7bd8af5427f0eec651280a857ad56b94d93f0c14751b3ca0a7b8ea4a5c8d796ec4b3bdfcbb1ef9574059a4d832aa055dab8a56582c9c371)
(pk 9 27 0x6a91cd48ecee022bb64b44f9695ceae3bbc22b6bc6afe9e45602add766a35792d971aaa1e037af64f9ecbc2160d9c8fd5d1fa416c96bac7e9f99705e5699cbe8396daa1393cbb53cd46e2bcac760b1745f3416c725f0fe034d0b93faa917f5ec16b0d8b4b1fd2b65c62839f4ead52395f294d2c176182c9433029dd76b8adcfa5c5ec335786f3506751ee3e17bc803aa629ae6354cd747ec37f464beab0c5e1784059587b6f85c5e177673718c5bd0f27cfe85cd17216827701cbdc1c9aae1b2edf4313d0b7500b47d612cf90d9f57212e3ee751d9dc05f5b2a0e9e219edf9769a798307657631d416bb1f8cc4a051ad8db21b3db24fb84bb0c2bdba5a456eb905ae741bc97a68fcc25afe9f4dc2f8b50c668b91cfad7fa66180a159785b38bd612cec2dc27d39bfbdbdf3653))))
(br 163
(br 173
(pk 8 20 0x364ab418fb3e9a8602eba053b95ea93330c666fa3c0aa92e838bbd5850956e4f41ecac817014b262f39d534524f83946314c83e1988bd3e7b6a1745d7d1ba7cc4cbd4cdb31f352b9d1e1516752b68c29644a834c8d567149b45d332d26d0d367cda152c887062d6cd1c4ba0a5a99c4ccfafe90617b5319147e5268bc0aa919c1591c5a8bb32b9d637d119ec5e3b90c56993a87dc2d58feb118c67115f579c5c6d371a968ba19bee79527164b8285a2b1f73c23539a2a5f52acea3912d062d4f9b4546ac283278fb92e6c9688f37e0cc552259a50ada2304a6e2a314d2b59ef)
(pk 9 22 0xcc6862bc57b691c818ef288c634c520345c3390f31cc935171d9ee4333182d5857bdccb4c339d62bc14bc43a2c28367a293263e638b9760601b1c33319e621d480a01b14d1e6d2a9838bb4cbbc338b2439b73945ee3cceb41c4b549693263d4877566caca681724aa8c4b3954c2a74b66ecc9d1ada6838ec466d59778c35b7b85b5619c231dd82cf66d1d98e5ed361456a9ee75ca4ca2b480c33bbc760a018da3ac47796aae690755a9928caeef5b5a3cca56998e5e32e1c2b36ec3118596f9e033e563698d756a486957ac46d50112da67d018a8b1e197e6302e17d58c60e9b29418cb63ba21cde80dec7adec67c1f282ee3530d2be998c0da67b83195c6d47ada995f4bd46a7675999203dd994fa775158c77b23d6d4faa7576c73db3da6b1f78fb062bcf5fd6175e43c03d78a8901f2a9b685e3af1cc78331d22fa179eb7a92e3e859ec0b0531d64cf9a2c0ef683a9883a99de48f23e7bc46a934a6d4505e1762c83a196998d94f5c722bec6ef698f38e530f2b28321b54ea6a694c7992998fdefa656630314c53594dcd1e402eb2d255d))
(pk 8 25 0x2ae098e99ef549f212b8d652216b51140e11a937df342557883debb0eb0a4552b905d34b39e4722985cac1284ab20579616784b9d985778cdc6866794c339a814f921907bd178f3e8593eb502e6655811ea6a1805ee57ed8357c8f9bf5c9644f5f97b3e08fba0ea9639323b5f9f63cbfe12319b42524a2b66355e92075d9eec7698751c967055ea0d0f5c537497c7ada05ba50f059f4bd05cf762c3a3d05251af1c51a84af2b202e7b25530be4a0b63a44ee9a597d22a3941c5d96bb8ee0a878177d0b564839a17a94ac5784af2677486712d56bf69810f5bc9ecdf02b667ba392bc7b02d264e94cad7e8385f847991639a5b4fa763e8060da6496632daacf5873cefdb5d)))))
(br 137
(pk 2 2 0xc3d769)
(br 155
(pk 9 30 0x758cf778673fc74798555a1cf72781164947b349a0a075ea0c5a9a3d7d2ca3f499f6e2ff8f040b30cbe7941bd19dfe0bba4fabfd0e832c92ac65b67a94517a3716c4bcf2c9c4c9b72b1bd8ba830e85d260bfc7cf50a9a593dbd05c52fd26eb97e0504a55fe5fe782cd334aeb94dac60b99497f8a5d77d016470831df73cb51e735fe8335c1623581c3f9b40a5f5b8942f82bd84a0526761defa5feb3cf498756e9a2b478f37ee1fcf943894f6920ceff4a8957e578fc8a37998532667e52575488b2687199f214a643aa919d1e616d228dd87ae15a4d743f3ae8f839a6126b08b6f3478ffbc0a5daa963a457e3692a3cf9558ce9a5d071067ef294eb7e85d0119dff2299a3de9643b6ffef559f2991d97fc9bae5d2ff49b4ccb87f2b1d6053786ed49bae5d4d6bcee7ca644b03c33b4c763a4ce399e0b5b87f6bcc38fe126e6728bd0bf36822b3d6762e8ad064d3628ed2b26812d22c881dcf4d499e8f6673f09feb703bbd7ee3592972cc78152ea0cf4b31436bf93c294792bc802eff02b0e6d8eb9cf926d7474d79daad7e3c968bfdfe16bbc4226e0ef4b3d6bf16a546ef4954880abb045eb3450b7f8f23d640257b6e92f)
(br 153
(pk 8 23 0xfc9f1d9d633aff3ea68cf2d1e45af68f3e81d2dae7759f4fd5589e5ac406be22b13d9eac83b623f52934b23b69427c67f58fb8eccc6ccba563b2da3f1cbf82e332957fc16114bbc96d7fb0b1c27bd3320d245e472773e5a63d42715fcbea9451db54ea62eb22aff6aa6ae82d67dfe5fe2a9afd0cd7fbe862f085b1c2902f64b4060b5eb1d1405c2f63dcf05eeb456d118c8b0cec4c77b9742f05ebfc0a9ef40b3d1b4bce67b01e10bf1f31932921b4bcf50b4d39b9a1d70be82d7b3b1e906fad5248bc769ad28162bc2d792f0b668fd3334a7d6a89c4fc316bfc7645b4c92752cb5e5a7584e25f66350a694c79a7d8f31c3c9d65eb939924fb3e7b1da695e5)
(br 166
(pk 0 0 0x0)
(br 157
(br 158
(pk 7 21 0xdf7797b4d56626905018e8ec92834532cf8dfc21fa54f9b0a9f269c245937068a45c7406f40bb0a0e3f013d88f9f159ee02f479988d201efbf82cd29d6fd4534ae8ecb41faf556a91d9d46e5a795f3bc8a2d652f3ac984f7a8afa3f4a1fc1a3e5ee961b5c47b84923d1d22c991ebe759a34a2e97d3eed7e93e0a3cf5402decd937aa051fa3aa249d9)
(pk 9 27 0x33cc37b0d68ffd6a5d05a68f34b366b60c0449c1969167ca522bbceccc7a449c1cd2f02fd3361a52f836c9e59ef48a4510ad93ea0ceb869a2d118f3cf71db13bc37a282e5e7ab8a0e178f46c4f8dfbc069141e6c9e7bc2056d31b9be5fdeb882d0701a0b16a99ba58ae05d901cc78ba19b14d1d70a08eb7a199ebd9f73c8bb66d53adaf67adc5413c7f5b9ded622f42bad04bdaafec1af867bd6c9676abd8f49e6bbd0fe045de59dc5ae53eca52245bd8ddaafe8c974f933ecd91f1c4de87f35d720b6ac1a299e926cba93e4fbc8eb831d7429366e3acec5a1ba7c4f6b9e90ad2349e98cda7e6845e1dd62d1bb4a68f5a5c75c52f1c6695265e41b2ed901a7d0715016df618cc0a05f689a8b47c7a86e765e166177124deccf1bf3ef47b02af4b68b1d8ea047e6799bfa5a366fd6cbfa02b54ccf72eaf8363dc3178167a4e64c5b170e5))
(pk 8 24 0x674da4394781ca388dd3e5e57b1cfa3ee34ba1f028f5cd9d79e2def0d7dec41d8397e83ee2d8a179d8a4feac96e3db7cc4ccd0fb66efd2033c9b64fa57817bc3ca7c0a645249e398e365ea45c3dc8727e8b42176610a3f94a8a051d8d2e3b54099e4f1dbfa19cb6d5067b763a45b39926dd77389f77978154220a53476ef69168cd8985ee3124d859f8e029a2f69bfa679e4ed7429409167d69b54af029a58fca010ba9e7a49295441724d1787619b558b5aa3f43382f619b55810b71f29ded2761e4f67bb640b369b339869330bd55924768313cb6e213c5ef506b24d9e85d6fb0c5a5e2ebda7e28a261e92f0b527de0ff33917b70675b2453cd2b1a0d57711ea94fa61829265dd5349dfad3b1d0fdca7580bde3b177485a0076c9f4b23d796d25))))))))))
(br 109
(br 184
(br 102
(br 151
(pk 8 26 0x36825d2653f638f31da8cbebf9976d9204e3cf328379ff61fb6e68cffb93036432038afd808cc07c5cfd5ceca3b159ac3adb7debe22ec5e9559747984211f1f7b3cf29919808ed8eab38c36bb5d00959f8ab6397452ceb3d6e6d0ffbd926f91351b4a631de769f5fb78c799c0f94d453ec396535cde3b67a1e639f8dfa5fd05cd26bfa0b7eec76945c98cbe6d37dc675f6ee9de32efd34a60bfb3c974daa147e2502f29de9ccf30d9ea6ca037fe6b58d869f27659370a47cdc276d38c2c8453d53b56cffacc53b75dc5)
(br 127
(pk 7 25 0xcf2b7accacf3f4f95e8bafc3b6b97faf87adfd1e1fcd23f0e1d974ec4e1b99c159f358761bc90ec4f7f3115dbe4f822f58779e0ed74150b7715ddf17538ee2be4b3efc0a815f07fc6b39118f31c6bcf4397d6ece9ae59ccf2ce7efe82e68bd4efa7741089c0a69fa2e57afd92ed251dc3f9a372d93937d76c359)
(br 105
(pk 6 20 0x58df6c91599b81cffd0a8795e2712a68fc299af5a0bbf1d80eebbdb63f3fe03fb9f6b32bcfb878fdd98a52b3bc94119395e6e92738ac43c97ad940476825789d344a3f87)
(pk 9 34 0x3ccac5fe37cfdb2fb559d499b5e717fc80e5d1dfb4dd5fe28ab9d6779e4cf0e377ec87b66d450ec7443579988615ee9faf381264bb842ce6d1ba70aa73ffc027ff97c777fa1a1e7c9faefcf2fc77bace5329ce6ed390b3a831723c27dd2ff6eb3a0e5b644d177d95e9b944a3f0fc3f8a3349bed1ebbed659da1a7a0bbbcd754b1cdf3168f23caab69bd04cd1f6118dfc3f1d267a038571499fecc3658d833768dfec3a89985dd565e7b7ba7fd14163f9a3eca2aeca8333a2b6644d265785535daab6d896fc3b654d7d95ebfa4d7e8f76a0a19957fa64ee437da68957cc34e4cf39e7ce34d2f82b99d14a782c3929fd6417c952fd5584a2bca6e8bfdad9e10a52b431ba7edac79f087e1e5d37673815ca76c4fb6a7397d04b3b3e3d92421faa4c98243fe61fae84adabfb1c034e1fc78efda5594b174e7ef0955e034ba2581e0baaf741bc901035ac5d4322dde41db1679e5f63894274fa68fe9c5295935b6f38cf6615f767395f9d3d6771d81ec230ddd863d8e6b21bbcbed997fed8ee566ed5bb4dd251de73dfe9))))
(br 66
(br 201
(pk 9 30 0x7d8accd7e5b212fb2989659e993acba431ad1af3e6b1fb8b6743a6ddd672598cbba065fafbbc566decf49ba990595eef49964c54edb55b2a1ceb252ad323cda1f09e9d0425c1704d0e5d3f45604693f21059bb9ef20c0fba0b04cde59cb2425b2cc86cf3757fa4063cdd057ed9c9d659afcfabfa3c6e5b216790cf7ecb6ab087c348606b982d9cb5e39e79eea2e32997f14fb1b0062a6e2d8941ab89bd14040e573ab87fde0dc0c86533d3e9ee3f43a44799c397e10d040f4a1de43b7f9baee1fb0406255f8740532772f8ccc47b84dd8f37577b4d2198199743a0e2b3bbd6098fd4334b763d841599bd79d1f686eb3f704c74378dbc813023bccda406034e252bc33ed34cfffc5fa091103d2259ce17e0ae937ee834eff66eaea0e4310c7e375099e4e6b2d9173f059bfecafdb1b6214e4fda4ac4207837bb8721b7ce373ebfe2317ae78db7101e1aa3c632b495b6c09e43cc8b27f484e262c133b81e3f04b826bf2d98b36e1c8bdd17fad06aeb1cd60615f6801cbfb2982c7e657de780e9c3d210343bb4078682c3fef258d)
(br 219
(pk 8 23 0x7c974fe354e5d958efbb2ccdb5d09e9e287446c5ed0bb940dfd1d605e515928561d1380db6d615bc86d8aa8c68958456837e22c6afbe69cec94787ae340d4e0d9f87f922b311ac7f043a468036b3f830746b3f8f1ad26020337d9d53aefff9e03403651ac9cfca6c2fea88960c3f792fc4aaece4df1f7fe9ceb25d82cde571396d9e4201a08d62701815fde514fc36033bdf24c8716740e33e05bf4e367fdaec77ed9acef5f8b97eeb06c998a377d0ba79d19be349f3dc24faff45cde7d9bd84fa27332ce596782c85fd2dc782b3f67aacd679c90d73fda1993f0f1d14cc396bb2221a6f7d9f64ea2cf0e8a6fb01768755d3fffdd)
(br 210
(pk 9 25 0x4186774aebfe87c90a80f3bb49590794419fb99e4879f1dd8aac1195aad1f45d053f87f1e33612e95e046b59d1980ae8adb32ccaf4fafed31a34eda1e3a13f699ed28381e8d0311eeec74fe0981eab7698b656cd84c505df7e23cacbabf32f4a883585ad0ebfb4e46806595d5f14a459dc569f9ce08b275f95a34b676e90af248d5d01bfa343e0602be1d10d7e2f84f6ccf52e0998a7f10db8fd949960d269f8fbfc1995afd7f3b80cbd489974ef45df2773ae407018dd739f69f175dcfd46378fd1315c693fda38b8d5f1db1f05e90f4de2351cf9672cb3c84171e1dfbdda8fc91c5fd9eaad9e1d05b0ffcff8f9156d3c9de09810663bf7c699f9d55a095c5d017e907b58402f23bbb4df927dc783303013ca7c16c3ff0ee14779dcd6dfa977fe8720332c1f04c25cfb0b5b11b94e303dc5fd8f576964c51e3ef2d14466d7ea1e65cf8baed02ffb08a6ae4f8e8baf24f9081b5dfddd)
(pk 8 25 0x334697f9db7f34ba4bfe2e0ded8e79d1074e48cfbfe3c41691bdd15f08358e66ed013b5e5060fddd6f82209597c54ddd20d92a0e12ce733c9cedd158dd3905bbb66eb2b6c7ab3d7395e83a7f3581e758ac6fed8d00f099e8f3ad0ccf6e90b080e48ba6ea0e57d27e2645794198266b1b675173163f7695d84b60b014115806f3bb0f4b8aecf6964b68bfe971bf4a9d3e9ce69dd058df847e431d17ab4bbd0e1fed9133ac9f330fe227789497aab85dbfd8b0770867460e8d887bfd0ccb4e9ce22bbc0e49bbda7790e3443bf8af7f56452fd5c8333c0c83434e73cb4afd92367759))))
(br 48
(br 162
(pk 6 13 0x4451f414ce19c5068e6363f2d9eaa6ce2e6571b6aa6ee101e57d8163a34b9a3c1739cdd4e7e2dfd)
(br 130
(pk 6 22 0xda3f273ae2870338c3429652ca69524a6f32f29e4666d3b80c1dfdd1f38d5c0b07ccb6fa904cb26f9946dde695f8a83b3e0ddd13437baf43fab)
(br 160
(pk 7 19 0x536e8a7941cfba06b78f729ba0f836da0638a0dc7dc7963d99ccb03efcca99d08ec0263b4fe5d3b2bd0625e973767c27122dadcb05cddaaafe1c399fa0c85640d1d01f21838e607dfb90ad80d536b)
(pk 9 26 0xdb0155b69dd4e764a3507129e4ae59d13ecfd7e1b652c99202237df98bf7dd3b8fcab838ca5c9da3bb529ce6e93635328341d7c8a4ddd1f87407bba3f6c9a6d8da7f07254241de816ed0e809b4ae3f5c4defb2102e8a43b99bc8b1ce0e2b83e5986e883efbabe649a6fd957f8fe3c1fa141ce6dd8f97ef42199c5fee9073f47d8cf437aa95792e7fdbc8f59a739180b236e975712f9e92a9934a94dd25d315c46e759bcfd2dbf7058dea5aac0573c6a08bf671a97eeab2ee90a67b1a75b2919b498bc911a77bf49854eb1b96c3a3d4a9792fa1cc4ec7a1d7dcfee9950e428257313f7b462bf97e0e2e82e05f4839c8d7d8633ee4cfbfdd3e0b3f11a7e575486ddada3fe6d76aff7906e7cb321a0c05e7f4a73879dd4e78706f24dd6f2be3c2ee91166c68edba5702dfbaadb77e4d5f25cb20dba6489749c64fc7a193e661b7255e08dff512fcd5da0cb62571aad925d7690c06348d3b875c67e47b756ebb2db8ca2b2516f14cfc5b6bfb0d))))
(br 54
(br 75
(pk 8 22 0xb243f3f0a461dc7cb8e58762948d082a3a659094bf66d8adbae67ee4e5f6de79662fb0b35c63312e3e72075d8ed262195a0aac07907a5d8456ab61486fbcaa730ab29cfb310b69b68d539931e17724eb47ee86dd69f8cca5c4ea7716ca0b8177a6783e066787bcd8d33d0d04573323457b4aa90b99ba3f35bb6821fbcd59ff1d07f9e15fb375367edc15b1d0b8b53ae2211d01b2c1a32ee2f495fd)
(pk 9 31 0x94eb375a76d8592bf0ac12904aeff4c974b654dfe9558574ece8cd9344c47ab2808ac40efe82eaa7721019ccb60108e7f2ca96905cc405db1732e3e4d45cc5ff2bbeddad38e29d38d33e3a2af48681d15834ed715bbfec2bfa67ba00dfe62033a5639742932fb4cb889a56e832e9e4c68a3e6ec12a73a6e999bb92be6cdba5fc69f71f418cf6c1a585f7dd14d7f1f34e49e4063c9afe9a4970b78043b4697f875ba2fc6a6bec260448d7904e3a4563e75ab882c5d69ce88ddd5feb77d82cb715ef3259d01ab011a76fcf08605b413814d2995da4fdc669096056445b5a3b4fe097484b940607bbc799dcc6a5040b415f6d9a513144b6a771a0fa4eb6d9890c79d2e149c67e0ab68f36ea300dc6bf2f8ad7f93e1d8ab7adc0315e7bbc73a709cfcf3addc6da01c9c68c3a56477dfe7fdc79efeadd042951a9cb31e00d667397fbfea3416da0d327c8b6a5f49644b92691f87e3aed5f9db4f56b3))
(pk 9 26 0x15e908a40ee302f85cb3989d4cb6b70a80c2076f32e6b7b7f87dc37c4b875a5cd8e2ff8d41b1cbfe3c8f0369cb23c0d1ebe4581ed6bbd05dac77c955136ffcb208197fa3ca256e6e2664aff71adec66b11ac93cb7b8d6cc999cf10f083739c5f1757f9e84ba7d3fbf70300ee265cb89591607a3dfdca0e656bf614e70ee712739ea8f3596d8efed3992678746db4cad2c92dbfac7ab14c276f20e796d1a7ac7398be13db94d710e8f67c5b2972ce73437bd2dbf71998b312fd5d1e0dc10a8373f851a53e6b65a9dbdc594ab88df6e15e6bcb8f0bfbba4782b62cdedb47b2622696e8e7dae36521d376acbfe9d39d928f8245dbb1a69250ad52c731006ff71bca0d39d1a08c39c46d568b79b5561d03ade8f3acc4f26fb8d7e65f7446d54d23a4a761ea36ccf793d47dfe6d59b2a1845c393d294cdf555fa29c79e423ca459b2e3ef48e9169cfbcb34dd6da73aaf0944a3ba433cb2a0e2b368254dca72d851e842c13b8c3a13db9c5b69d2807279e5b1b44ecbbf7398360ea27444689c935571ce73021d3e93f85342c0302dcd35e8346d42fb065b98d83ea67e67992534e737d66332159)))))
(br 189
(br 161
(br 151
(br 93
(pk 9 25 0x4249c33991c66b3d8e5fd3936ff1fabb338d271258bd444639dfece5671b5ce4d672cf7d1d2fce3a187f6cbce93fffc7ff0ef30379daaa852eee7c29263b8bd87e7a31346e297e8765a9cbe8ba439020d9080b0c955fb2d856188574bf02c73f667186362f672025311e785ebff1d06c4714ce44b457dc9289f4be7a5281e6b8cd967eb0c1bfb08c7404c3f3dc41786744f4e636a33f4becb010bc85467e97c059714b67b1f56e90e54e21497a9ecb6a301cf6a538c9d1f39ea75d1ae533f2c6b87026058e43e49964dcf3e9a5b0d8e239fed7c9907f690f5da233e1f7ceb747cffdd8741db9c5fff6a758efd28afd8e079d8fd0279c368703cd56e8bb1fb4fb932722cebb4fea3059ecb68a07c46cb79c3a932726b85150a7555b86cb679feca73eefc76cb79c54fbcf4fe7337)
(br 102
(pk 8 25 0x1b642213730b6e7fcf30de7c376f97f76138dfce6dbac8e2a6bfc98c2ee2ec72e8abf4ca7e97f2525d1e604b75e6c74aafe0b459a23ff6dbb9c63a559fb792653e46b45895ad1172a373f0be07b296c85e7db4533210581f24ea2e5f53ac717c554e6d86b3f8ca63cc63e4cd06fc698cc9f383f2faffe34d0b83742b72f31f83c0a8de74c9b90ffce87989b3fec2fd0b29168e50e1567eda948ec057fb7c15131dfe5f75bb8153f03ecf4d36a29bea328f6d798befd1d144558e334381e9aa74af682906d1c443853f7fc1b6d32b132319954a655ea02bfcdf0a537f38ccfd2631e6a376b5)
(pk 9 30 0x3ac0b8eea146f1eec6e272a72c0f8b8a9bff5acfbf06c968e7ec0b821c45def3731f77e0b9e60a91cb9b3a88b2a6306eac5b05a8e1c4a053f6d69a33feca21a8763894774d02e3d579829c917c87cc30b4205379e58a70e2a7ee88b79e54b58a5d691c467577e3d678963921c0f143e3d5ad5587dbf7c91621fac7d75957925fe3894ab5f4039571c826b9efe0d2e68460f3d908daac97b605c0b5351aad9e9b4e21c6cee7b6784bb388991bbf1dd7c770d2f53ca9cd6ab95194d637da4a99ebe21d5a1e775fe871d62a3b30dad8e7538e898dda47c9fe949be99c54769a0404b1b993ed961c63a1c6ddc6b46ccd7387487abdb3f405daba0c2e7b81c87f38ec6cb60b1ad7cee1da1d526e54be9e7b74d8b80a8d94bb4ba4c6ab6a649f4bb1f5d65eac9fb0f3252447b43a9a5d81238ca94ecad47da52c4c3eaad35a9760de7a1cfab9d9dca2ad7434ab3b1f47495c7197ed0e078df6c7d5594ac71dbd6c967485dc51ab63a1c0f6b1579e87a90d4a6c7548d8a6fa1d1d9ac949a6d4a8114383596e305d3e0e22306c94ae764b130ca870d3e25b1d339898a5f3813f)))
(br 127
(pk 8 27 0x2670097d339eae820ddfa44679b90e9f7586c8c67e964fa82016217eaecf5b9b829759e96504e6a143735d222b5f77330ce22272875ce7e80964e68394578b8e616231b5992ba0164a2e9a0e42a01411397aff1daa49c8ff05ddce3ca4fa990ac436b9a7300b5cf90af28070c6bab30c88ee155d10e7d378b904c76b15859f8b262829904d52059f81e654580b917328afe1c45bac98d871e02e45952a3715c0856fe479d601f9eae63810aafef5d39849afd0598535643fcf10e1a1e9f0fd3e8bbea094423c23ee79467cdc1511a7d46879e89dff06f3e2215b0ab9961c0391b0ab2964b8c66717dae9133d5d63532680739e37962dd17cf03d0e5305aacd6034e1883923e4ef595d0f22f4e13a101ccd0597b5)
(br 167
(br 96
(pk 6 16 0x9aed28542512761885346662c33fcde565f558bd86cf53a1d36c615a890a6936298facffbd2ddff1ba9d859efa4d1e74632d89bfecbfc7eb176915bc047e639cdc8f7d9f)
(br 118
(pk 6 15 0xfd7452662b8217644fb9177e876d70efb42b62c226bafa19909f5471e10f570f37d3335af862d962f518dd857cbd40fb11fa6f76cd1f51eed4515e08dc2b7f86e99d3fb8b6181)
(pk 9 33 0x7d0a4869f15d7c0d82cf659ad84ce26527f3d42ed6974d747205d3ebe65148c4947b658715cde4b189788c663eb118dafb46b988fa625ebda5d68447de54ca216b3f0d7ca7d1fb16068c57d9c5222f6121678fabd4cb04274365c5c04b07e53597faf90eae8e26b9b97aa5544548e413afa1ced6b17d1338be81a82cb67d48543ee7eab28c897a94494bfe3c275db1887270221dac492b3155834fa333ba546b9ad7c576b4d74a8944636b0cd4a15ed1ae443705c8662a935ced6b3ea3d5625079d8cade951f57c4a4d65d1bcf30a533341b3f19c5cc4d4625994378b93836de12d7a87dcac1b3cc37934a84e053f9e77e8a3cac4376f9799fa8b97ad8c138d852ee3792928cd01b3f1291e68893a2b39614df3e440f2633317fd46b231ed22ecafa1895c788e27e0b918d7f3e526b74fe6f97a98b3f466ba678abcf1582f451c42a4451c47dd9584498dda1482e2f639c042b84d623962ed138f53d47105c2a6bfb4e75f10d469aca51ea9379462fa111ae80703c03ad0ad4a2f8a89651ab2ad7a9747e0aca8bb225fe3f21a8dda1b3e9aed6760e4cf329eace28e26b84e042bf5854d649712c3d5f52a9b4e2f53e925d2a5935855270f)))
(br 94
(pk 0 0 0x0)
(br 118
(pk 7 16 0xc90ecaefb3d70f4ab6c9155b3c765743d15f4cc8b9ba6b25ced047fe35cd179ac8ab68f65b08ed7c4a02a708c5311d10ddbc73a74046f3fcac5f28927504eb012994a87852ab439523c2e7c336da6b24ba828f3f)
(pk 9 26 0x7acc413639057d3206e4c7d97b12e8085fe75fe08cad2a1bdbaff3cf9d0546d3204b8da548bed85c02fd264176715f5fcf99d06ef31496401f0f9d1d9799e7924a9eb775fc05940f5fd5932a29b52653581e0d21f257f3f64495828631656f88bdff1e1bfd9b533aecb67365b3cde16f8c6f428a6ae0d8eb5979c167cd39e9fd294967edf80dc877982ec93f596a505dfb3a04579fcbf2ac09d80345f7da0bd55c92ee9fd9e0d51013d379cc163ceca5ddb201e9ccfa25bdc404c37a7ebb46ff6fe938777ad168b9ae7eb5a3b7f61e1394cf5568a5b05b3d11768edf47a13fd82d765b3ecfa5b43c65e473c761aeb19e95941715b3c177ec915e22493d1dc92e3445fd53a4e878aefd38cec577df6809785b7d736f811ed83dc605b5c77911da1e7dd136c9614c274e15e387e99d22a321c13edda7b53aecb72a7f4f416a3719dd0f5f1f7977e13a8c16e363afcd76faac6f8a3b9d6da22a8cdaa6ae2b82cdecb4ce03f8f09865c4df7f8136dda2bd13d0d9bcbb5fb2fd836edb72fe082c1b616dbb546c395b9be291f372f9f33))))))
(br 137
(pk 6 22 0xa3444b272f53d00fa539e9520c3c25fad1e9f452eafdf3675060a7d0f86c8683176a3b63a3c6aab95255dd7e61176959af4811b58a662ba2f428b24a0dbac2b47b1)
(br 151
(br 98
(br 157
(pk 3 3 0x6f37b59a5d)
(br 89
(pk 3 2 0x854f32953f)
(br 181
(pk 2 2 0x134dac9)
(br 175
(pk 5 19 0x5b0d903edeccdb7d41cbd4dbc926ace6db59571731ea5407768bad498d4e5995e15)
(pk 9 35 0x95f5cc9b506f99a51799b36a7ccf53dca9f26cf1d066b10c8ed9899160424b41be72bb77f2f306cfc4b431ae2e7584ba91527a6fdbca4abb802fb7332a45aa4d6ab650fe2e6262ebb9d79d3f410cf563a0cd6ca353f9a5e72a7a7c8bcbd44b6aab0eb2b1cbeb9c1b7736dbe8367574eb0fe2e0462953ac7953ba0d173ad96fe1fd49fb1c86a7e6e5fcee1d17b3a99a71be5f3baad8ea7652f530dea0cbab9d9d5b9cc6dfdecc831d4ce7ec981b3ded8df3acc4d9d5ba67933b8d4fd8e2ee50fd26694fd63d49f71117ad39f773be66607edab753b29135fcee5eaba7d639fab9df32f8dc1c517548f33ad5e0fab72661e889eda8beaf34a775d31345cbd573917bfaa5f3639d83bde62ee1126654d6d68433506b74ad58cc4b1bea4fb0e3b65fcdd267e9d77e1671b7fc2ab730b26044bd4dabfb668b9d6bfed1dc55c885d4e916f581d9125957f30ef226bb312753283896db17b666264d3d57ed648e38daaf35a66350f5674b6d6cd619dcf66f9512a6bb66f2bd7e239cccfd313674dabe6ddceed3af2448ed8fce6358eb1d7e5f37d4eed2fe7b2176a9cd766b9df354a6a72328f51ad7e06c524395656166934fd27b63b3ebb54eb3)))))
(br 97
(pk 7 18 0x6a7b51db36e557f8d7481edb9503cc4cd2b24fd76a2f739b73e1f76ea42522b50f49641e54cb7735ed9a57cd37f9b78e6d86b2dc42f2997cfd76b4affbf0ee35afe1c6a4a7ce576d7f9e66902bb0a6a55cea916df4c4cfc516f45d5607ae754affa7)
(pk 9 43 0x352fd7f8fd356157f918d74549cadcbe0e29906b0e14c537d91774c9ed068e5a4a92588bb9ca925150e8cf6c91c914a6b3becca77582b2a3e80ae745d853543a1e078bad67e3ccbb1448790f1b9912910df54e695aa0dff695d9faca7b2ec0ae8aadbf1879f68911d9bc2934a5f015dafdb376a9da4fd5d0fad46eed648bd5553a0ba1cf6bf069fa7981e95770cc2a252a76941aec7e6ddceed88aff36d393e6db598e66db512afc4a53fae753809fad353146a3b9f95e6dc19757e5f4c894fd3daec772be9c99ed93108167a5e6ab6495e52a9d555a50a9dabfeca7eabd9262d79a64d287f9d554921d5ca1e2527aab6117ac79a3935b660d3f50ebf2fb4a9ddc1facea77b10eb77d1bafc4a44d799cda6a49c9661af067fc163a37719fb261383bb51b2fb2847c6f3942abda46afd5d03c35db616a4bc9554974489f76d953283498eddcaf693f4a14f3f98af1ef3a333f5a4df39c44c4dda197cea75e6ed2fbe62a4e4b3810ceeca975b686bb31aafc6abf0964a0da263774b4fa4d06da7fceff6156c9bcd0eb913db9669f79d272bb66cced7f809b7a41dbb1b5d614a0b3d8ab1c8b4c9dd2a5d1e74f7f)))
(br 155
(br 105
(pk 8 22 0x106feae0e6a3cd28986318a40e4d76cd26bf65fa80ebd4fd1a57aab931857428f934a826633197d5673316215dc929fc98cae6267990e6a5eacea0c85a4083bc1ae808fbbd6c36d9f89aa14867ebf7ade43d36ccdab3a15db7a51c4764c8accc499a735bbb9a6fea146b0e17aac08eef2652574d1de0c83026d8227a7e06cbfec57419cc16c3518a4e0cd16bf7da6bff0f0a510d0b29db5124a1cae0d3130a4b33cbe899fb3b87eba02eb)
(br 98
(pk 7 23 0x173dfe36daefe792fe81cb6433adb32ff5ddb95e5bd2571a9f8db95d9b1d326ce3c99bb5bb0a5786ef26d8757f769d6bb37a6486d6a33d6bebf5ff04db20dd999a5768895e75b67ff0e9733b60cf6d0c799fa57bb4f2bb5fff33e635dfcd409f6579b5046f889f51e4162da46f1d01c9e60241bfc1602e3ddb76350eecc575feeb17a8d6570eb1c057644e89e4f4fdf3113db5d)
(pk 9 33 0x21e8a83916b58e7ebf76aeb3a15ed5135cef9bec04fd379392cc5990e0aff077296452b042f55137c882e02378fc9cf491ab03b92e6bab8bc1face6b142f3efad7440ef3eda1ebf0bf889f44a43673b32f53137d8095ff3209f57662687afcdf1790caf7fd22b8bbe727259be7ff20b4aadf36d9983b8287afcface95e737dafef98af21f144ae337cf6c72f8acae6f5fceb47afdf6ed6757fbe6bb6e768538fa882c5e4affd0d3fa8cde025190cbaf980e93f43e90fcf6cdfa4169fcdb820721491331307fa7395fd0e6aed105be8c52abd76b76151e47811beff1ad0a0774ab8bd515fb711ad15562581cafe6a871dafda1147bb51c4c5b3a695d3f57f8095e148bc8c63ce9488bb68750a456a42df9a159ad7e5f4a9a9392cc8b43bb51c46cf4dfdf30aeff1e6825b5b8bceb79)))
(br 163
(br 167
(br 63
(pk 7 20 0x5704b23cf4a4d0facb66a3eb0596e08a45a51779cf3af51dc12a4093905ae2f32adae0a8931967444daaf06b81590d9a54c81b614451f3d9673c275995d3306388f6597a49a0e516c6ba10eb3c1aab7d84e170a491574509e89338658cfb27216512979eae8a782992632ce024e41c5a594f4b26d8790404f3e99f)
(pk 9 26 0x6d25d109f4bd636772cca89a77ce5ad40743c8a399e4d76112a1e367ba73e9e7bfc14c983e9646c0fa73da525389b53515390a7820724e5ea7d3136a4cac29f393c97ac13120ac9b46cd0e5eac295e6d34af38bc1cae825450725954bec5693411ee9cfa08a1f63229f42c7d0de52c6878e882373e0200cf8da36889a5272994d452cb2a4c168618cfa29141d5556e2f6d1b06e64d2f617adc8498d859aca4d179836bcedc866d691b96cfb9c8bc9c939e06c9c520db0a0d58d676c58c6ba71b310ed556d0e9f4864e4b35b8ad9552673b66733404cf2c8bcf65b4d5b9a56730453e7a29b4043adb501d4c6d9f33920bca1e1d50a8b8549e93881b9950a579e49ac2be94f0f4f936223eacc8a9c836b76d06d7f8a5d995ea94161462b31b5e4169f3e8222ccba05add8521b8f9c1b36adc6d9f7a459304e9a0d15b3c18c6cb6023146bb99662a69c1e4d7a3cc3cda444ec8a16457d590292cb5d5f29))
(pk 8 23 0x1c617886ecc36d02f23c8eb57a7c3667129484d2a0c8b7705645564cbe9899af288e3962883773300a7c7463bb8cc79d6b8d7106361a2a7c3a5d820135c5c8a87ad592e896626ce1d1e5167c126f9c6e9f228e9f5264fb6c18ba59399987d731520856abb60ccf28741d8e3b2bcfa6b2ebba695d13245563d7572a6b2ae2e0d18a1989a9d7617813c95d7f9774883e9153a76d7fb29b70e935b92995345ea9012bd3e2070576cfba4594c69320ccb175499e6615e932c8a640ae55b5b8081acb8727153a513fb))
(pk 9 27 0x175f3f59663b096a53eb9d3425508e90a48b048982b6982d51702ddb9401255f009ab120bac32b5011579189da8bc1431039a81b1b90cde56f9a223db08264383146b9517332ed363c259765f4d48728b90c9ad691d28f3bafcc4ebbf8d412dfc6abf8a8fb8df349ab382a5d6b2462e1f745d1eeeab5f815254d47bec156a4635cebe096ec389da53489dcbeab7b2fe8615c1d24184c6b42989d7e719dd0faad5259d7f45c8985fc3a2a4a83a51f4e0ea22624203937cde44d561b1b8965f7cc3a66bf3cc35bb5a8edd2d2647a7245a0e478ec389dc6676c1209e63edd97425c185437027583739dd8f3010e9a8d668bd47704a9758c5f4ac2b5de91a8dcfa330deec42f25b3130a91f6e23df5e97f433acd9e9675057c79056fd5d9eb252bfa4392268b853da7ca08f33ad071b97c2b41d37e47afdeba7cf))))))
(br 105
(br 71
(pk 6 27 0x1a4af635137d9d0a486d9b28d61e95128854c9f5c6fb4d50a7b9d65d6d82ee1df8ec4b1746cabd2c70ce447d21ca8164b92273b503273b3cae9167466a14f73acbadbc201b1)
(br 137
(pk 6 29 0x5c46f52b96bd148b2f52630a479a9cd2ae06ce817911acaaec6a5630e6e2fd2a4a9d37eb9d8e9943d062cd88cc4aa14eb)
(br 175
(pk 6 20 0xa765559dcc4cc5be6694fd3ad7f015d97c565308bb59f98a9cc4d79a7f519038d6989fb29ac8c63b4154ae8877f6a539af3a212e95ca6a765255cebf)
(pk 9 33 0x52ef58fa91db638ab032a7e986ba6dfcceb24c94563526aebc9b77397229d724aa675a13815da0cfd09763aeb284e164d6b9dc06171ab130156512c1657453e8179ad487c19959e8a531193aea2e0343c8905941e5395976d63d642773d82caf069acf21dae7d49b6e444b01a689d44922b5386614b67ad35a7a829ce82a05a8baa6c24185eafb4d654385253015dca5886b226d6ae894fac919b2a68ad059d7e984910d598067715809ac1e01808a722a715bca94770522bdeb5d65254f535b1733dacc2f5e75a82552c18c31e69b1774b3c8133b0f561dd748302eb008ac01e161bd66b7d9e4c4fb1b2657473c2806f4cf0b451ac04f0c0d56254542619586e1a7ac156b00c6cee2b11303c4f4e0b00e2926f22be978206e94be816579a7ad4da86776d4a82a7158dccceba90ac020680a4ca6d6d4ee52f2a07895958e831723bb5d95a9e40f6380c4a87913b3f0d59d43b5a973982e9a41be792c70678d8f3181c169933f5aa93f4fcf6a36a35773ad7f63be6bf2fae8d58b283f674e69fcc60cd4ac33ce4c9654fe7582e5f5f8ad2aae54818a54ac10ade50cdf))))
(br 98
(br 156
(pk 9 27 0xbfcc9d680dd4a4d73b1caf2e86b1b331b9372c68332bea4d6064d55835948b99c688fe68e41717654ca2bc9cfcd351c9669503234dd73a4d0c7ccbb1a7d8a40f49b280dbe4d8315655c6ae706fccbb92c3b63b8772eb0896c0f1985db363a8a576cae6b32819f841bb9fb3a7ea2e6b19a5406761851dd34f926aefce3446db8dfed84d609499afeffdb0366b6154bec6fb68984ddb5d01a2e079adbe6f419976619e74fd2b8eefe9ce3ecccee8e52a25b2486c2adcb657afd39df315c136c7ec4548cb52668e5076d2a3b0431a362b9daa4045326551db2b9bebfabca5942c13eb096d7405ea40c2bd06dc5d5b25934babe3f13db05a4cfd12d1136a09f50f2bb1239548961b9980472c106d884ba37f8bff29dc1e06aff5103cac7702e4b2f9fa2fecca503c57922e8cc9987b25c1ac2a2776b33a3345e73b5)
(br 57
(pk 8 27 0x1d2c2aad4b8f3008a4deb74d00c1bd4a09fa89becea0d8fb6bb1a5876ccb05ac35ed8eefc826b2b2f8d7241fb3a03572a015f8f33b97d76c9758d2b70172782530a6a52687889eccd9e534cc9f402830675d3854c6ccb2a558e9345cf207a9d05f67efccab2a5a9f4eb2af254ed2079aefe64b4a9d077382962355522a40cd52a3cdf39a7cd94eb7fd94a97b703c03931aee707f579201aff064d6283b686132069502a7356df687c80d1c8ef287ee5bf90c5280f487633b374b5827cabfd58dbed1295ce8321c98d352edf99b6ee54ecced3e42e36d56d4f35d9947eb533b52d2be2afe655e9c92fdd66269653f0fd8d00b53e7da75b495905345605c6d3dfe16e2ed9ce7)
(br 167
(pk 9 31 0x6dc1198f56757f2f9ac1fbe5745eb526d83ce226d4cadc5632cf5de613219b5ad614fca2c4aea71f2f32a12decd6bb8ac2e15d4ae8f6066cefc25a2e889eebe05db6837f9b6bf5fd040fc920aff44748be069d95356d636548108ba94171b19809ee1dece73856419501a9cf69cebf35f68359f6e6e215b4afee635ae408e60f804a9d206a73663b5fc065469bfc5d8ddb324d6a90715fe5fdfca6133ec4d8bd4a8d112269976b2447c4df71abfa22ba935f36d3407eff0d95c0f5cbd98b7888adc6ca92ffce2432e85d5f8d653562fad89354afb58d7338920f0377fb3197e738d6101b92354a39ce723e0ddc9248fa10ff273c9d5b5b94e06f63580fa91763539cef2804ee2b7697c93219dc56032dee6ff414a8d6d49f8ab3f44ccaed43d7e820f8cb56a65f83c8d7ae9c3f6221f2a5ca1ed698809fa834594b65f5d0677fb58b65d2fe49eb5fce72a4bd481d7f9bc7e9ce8b83704c748d24aaeae42e03e9d7e6b230899ad94be435fd745d2d95c8481d852fd481ebfdf70cbf651b874376f5b8fcc47bd8d0453277d86efac29ce3b0b)
(pk 9 32 0x18d90f6c3d91ce77a955aec6dd4aaf2808bfa4d76b7bfd7caf1dd74162fbc8eefc548c29bd7726fc6f02d25600cf92bc8985275ae72e9fa6d34ad6aec26458eceec72ff2b54b49985d1b513f014fcc071a6266dd2e44cf905d6e07b1ceb1faadda79812c6bbf05f6eff1fe74ba7d5cb1da1f0989b568314bedda573ac7e258eda479aecde1f72b1764c1a793b95ece80ca8cbdb4e7db4bb404d6a915957933233b927595e93549740a6acba0d2d8170edfe6b32cac2b3b1efdaa93ae34bf8b857f6caa736c5d8d653f2ff7e986fb41811ee35df8ff481bbf4cbb417651f8ed8ea74a91abe060d97de47b9adb34aa64f20b5ba4cbade0887e1faea9703c069563aa4bed21fbcb10115f9ad4e693f4f27e0333a565fe79ed0ff0a1fdb82b3f1d9e65fe3f6933825fce7))))
(br 91
(br 88
(pk 7 17 0x17fd196da80d171f85223548929c81b4961b99bc160daed949669134b41a67652dae6695c0f9c601f511b9ab728b7aac07cdefdc04b3c938d372911b1f03059ccae9153065d254c7e917b)
(br 94
(pk 8 32 0x6a79b6c253f2372931ae77cdb345d9d21aff1aa57b4ae032fe64f607aacdace8fcd64e46b82d44a2b08c748de31aab8760635cab9c1e617ed32fcedc3b5f9b5b32b97d174a80db63719aff022ff4a96c4ac776896173f5176757e570180b2a0b7c02086730ebb46d7637248d7587d1589577482a1b6643f5d8dbb2343f08c7921b5672fb0b5489a8cb6d985486a90bb537cf5ed886faba57272bf5ce8235bfcb7030ef1bf32372aee44b70fd5d6503d8e6b6cc29218ac6e03412baecfcdf620540b49be36c027ec9695d3101ace4e4bb8257834e7)
(pk 9 26 0x2341a6e59f592ea77198a340b9a9cebb1882f6e87b5c0b07d2264e823a2913b5b3f4b940d598178f81746e2cb799c076d705a8d6e8ae299c91ca0e82d9406734ce8d0bafcb3658aee40c620cfd39d1ac91d28d58b3ca0b47c0c62aa34911a39beafd6c0d83244170321eaea30ee1934fac2de1b1b704c4d6bf0fc09da41419fae956cb6f02e5d44df311695618acbe25412cf48ffcd5f97404ebc923e996ae50074d18bb39c08d2a3cdbc7eba0d97544cb6e95db01f519136c7f8637811376d6675c6935444680caa1da91f254893436b89be7732ef9925632b3595206ca47f8ceb99ce306e69bc3f128ac469549273b241e35c6b91f165191519d94e16a63991a921b48a540629d39d292a0348cceb96108c06b602c921b53d210fb1043f40741966c2621537ddae2d565b821d86d72032cd225b3f7b)))
(br 155
(pk 6 36 0x2ea9755be6b9c2bbba8bfe87316a35fda8ac3fd9b1c0f359e4fd6757e5f693b02f86bb558ba4ab9cd9fcceb49b68cd2a825c76d7f852ed)
(br 175
(br 178
(pk 6 22 0x17f90e716b7f9b4d6fb2372c767597c575237a262ed582aa6954c82ac2991594a44f6c1b6f745daaffa9412945695434d310aeed426b15ce7313)
(br 56
(pk 8 24 0x4b9dcb7f07119d256f7cdaa69456772f81d3dcbe37058ce8dcda957dd73ed8d74b99d435ddfe79558db4d9f9913f52ab82951f225b1c89989a9735aad94fcc44fcace72e8d6012fe0dcddb2fe5758d3ed51522eb3034db52909397f8ae0d490579afec4c5fca5db44c9aab549dc4e40e2b0fdad7f5d094a5ed0d74339c055ac7eb57297c57522f5ed3557539c2c5fe35ed97f9297ea456bccba44d05bc024caeb151b5)
(pk 8 25 0x2ff0343c898a80b9ceed12aaccb7f9f4a8bfae7ed087c0c688d1559cbff3a3b6ffdb4d311f87bdfecac2ed2f8ad440764e2e0739874010e8ae7401876ff15aacbe55b3a1b0eed9fbb7bb7ce650576c9c9763df9eff0095c697f9bcaf55a64767d9face622bce7db39becfd6a82c3a75b3a995d97fd39e75fe7e5dace5ff049fd7cc539c560192b8d669b525d07d3dd0a7c4e54b59f8dc165995d5f7234085b16c07cf522a7ce2b21ce70af9ceceb55671dc0662c04be6bbfdda4c630cfd21c95d048c61b2ce0dce75d00e283e752b09069720d7dcf699039687d79931bb4a96a9b5ff3ba65a1f76a27b62a3dc021efb62a7e6260d82af701a7f03cd66263b9976aff25519b68246f9dbc3ce4633d95e4c6fd3dca9cc602db538abb4c4d3244cbb7f175958a6b5)))
(pk 9 43 0x3d816d90df601ccae72369cfd2bb664984ba7c84d404fccb29afee336d0d768b85d8d93069132bb66c3ff14cf66f2d8438db74f834db992369cbe79d5d7752117a96a43d5057caa9c0f35b318af772466579b51227617638ac0586599e8dc5f2df08918ca6272fb2afc0f358ac167b4caf34455f7245ee599d8dda96fb64c90e38c68df9301b5d549f9e6a35d83b2bdadfc579be7a3714f6d77ff02e2472b1c061d2ccee7a0b9f8ad26fd195760c35bf48a66ac3f795ceda0ffb51f9b4fa8363a9db301db22e8d539a507141b667d49dfe9ab9f2e74185eeff49a7f6cd4644cd9a9975aa0d769921c104738aadd060affc4b5fce3d512aff012eaecfd53e54df98ba1fb6afceeab2fa5456eb12aa95d656db124c1d8da0cf67eae996fe4595d32d68170ee966dd19899134fe3cccbb306efc003caa9d8e655f5d8adf331019d677015ce660a53d97adfeff95db34d1995e44da80a9c3f57aaff016daebfac700afa67b454bdce7))))))))
(br 104
(br 189
(br 137
(pk 4 7 0x17f75ab6db22542ef4d31eca91)
(br 151
(br 161
(br 102
(pk 7 21 0x32b4d2a6b8e8e49ecb6784b6b8a03cd2717f2466b9f6c6fa7c4ecf4d82c548fa6d318df4dfee1407ca2d4db1bb2fd76eb0d2c1a4f618d8dd9e153f0136c2aa32ecfc740d8dc378789d7e079af1f05840e4b0dd6f1f793a0ddc9d64b8b44ea305cd30d4c8fa79340bf70dfcede0be36878b385876687f9596155db0c9e85fd)
(br 98
(pk 7 20 0x124e6cb3d1ba684227e2cff51989986d6db935bd363786ce2cff0e70a117c92a926b2581b27e309d3cc32dd96364fb9194dcbb35be9fac9325e6d486fe1ae5524f17f8dbeb2dc6a34d889863649d963693ca4430b)
(pk 9 29 0xda1f6f2ae4d4be6542177d055ad799faed3fa492cf340d513706da6021da70593c4261bfab3b66ff854e2c6bcdb710e170d17c744d5f490dd6c16f91bec33d0581dc3e2e7c5ba17f43aa72db2c167f66e521b8c4d73f40fe2d725ba11eb587f781c6e7c9e0bb8845d09ea7ce69aa28e4043afe81bc0fb2517039bbf73fa0d272db290593de261aefecd9b21d7e3bb6c3afecc8b48b04c4263a2d960782dfdca438267e619ae1ea7ed6653d65835a97efed3d497e05d8e953549a1d4e6c89d6e1a3635cbe950e839f2cd64f0592c75879d48fa0dcd12c05277e3130d53976ff2687e935387e1a5f5c4eb50a888d854164f61bfbc63bbd6fe9ae9b17c9e358c57fbed54b39864e3749bfb7e9a7a52498e7e3593dc6fe8969a3f287cbf8706c345f638e89354e1e58c35f4580814e55d53887c32e8b492a765cadd8e2de996e36db8b1b313359c592ca6fed187a2edf9eb4f3baf35ca9d0e3d8e46dfd2ec747a0ac03dce5fe12c0ba19a53ed29c4b614f99310a3efe9e89f4a4a95fed2c42a97c854dc511d2886d4735864fc96f)))
(br 157
(pk 6 28 0x1fe6f18f9c5ad3364976cd9e6787157dc4db3daadee70a8677cc4d6b7f1116aa53ce799529a0433e6b526bd316b367924e526d35d8177e5d3ac8b)
(br 98
(pk 9 28 0x48ae9f8dcdea969afc658f89399068b573989dc9c90874fc365d444cb1b179f82607162b9deb0bcb51c85fa62597f5247dbc925ce1ff06732489227e32185d0e2372a4abd9bb6ed3647e970a362750a4c60b4449e1d26bd24c55860db7b507c9fe6f18979899dd4283195ec31b1f2e36195e3a6ddfc3fea526b9cfd0a93f290ddb649aed180439db1b22306d33586754994b7cdd22e935a8de9c181c1fe916962f5caa5a66bdb3f44987cdc91a98b282d8ed2d35fb25173adb26b3f4a0ff9a42b7d949841db8e998361ceb905885ad738d7a4c335e4ed9269a2e66ec92493153f36d074a41e943a366242b9d93b6a32630a925862d49e14ca93a71fa5834aa6a94bfe073a4a9c52b56144e3706d0cdace4d53811945e7e621b3e5528b9bc3f65d3b4dd80dc88fdda13c5c2775ace6209f6cc4d69b399319266afea96141b499b9b3112783f5dbb7d)
(pk 9 32 0x2e8de35996a53782d07017f4854e2d445323e54eed12d7f0ce7ebfe022f7f5772a8b662a627585d3fc7698df92bf2f8f331c3ee5196ee0d3f247fe6f1531e687e07afe5d2141978ffcdc91e7b621cfd4596fe8743f6b458b60d1bd119a371393cc9421501a4f334d2e875f41d2d7fcf9979dfae72f9ac9e425ea7011961c7cdf4eb940f04d8527b8cfb26423eb154a7c04668899b95eee2119c77c9266886972d3a65316b51c826578b48b64c1cdb259173d29535a62d1df2b58bb4e64813f36c06bbafe6a0e5dd27e9222f1f53d112485f968e483a10e8b443327aa26d8759544de3137e93c840bbe9eaf89339bb974de4970e8f35141d1c8969916b5b0e48897a45f37811269e6f0e9265e7e80bceaaa6b59552e86da50f03c04f275ce9dacd9924d02a7eed0cebf9f5fdca62ba5fbb07722cb9315f97ed9113f0370c0d7a5bbeb48b50f9b53908ba04c6261abf63a0e5289d713e94cf43a43b60376ddc5d878f5991beecd61bdc662736530e94effa68fcbc931526cc4dac5d42d45ccd3d21063c995))))
(br 155
(pk 9 24 0x10f0ad46051a65522b882cfdb24119cdf34fd09604cbcfd54969a43a19caf769fa6a4d8acbd085a6630c05411fb8b7cd870f5e637215f82cbc4f7f8ba1760c67dfeae5787f859a4d055197fec97f8a906b2823a3f418151c57e2d5112caf0a935749aae02dfed9e91b3d2591f99e4e84cf33430d51e5e6f02aff0a852c354906cf61a16c8cda4082dcf26e90ce69827e9f22cccbb50e3301c720c7e54814bae2cd68729834374f272a4b46f026bb0c678a6ff7a1b334b219c4d1b9b2ff833f1be7a8fb66c705c847e5d41b655275aecb4c7330adb8e3830cc33c88966db510ea58e6d9382ddb3e74859c3a22ea444f9e09e6d76cfbfc1e752b37d21e8e262c6e13dfea521b978f6086c2d6ccd1350f3a5fe04138b57f95c4b433ea17dcf905b4c332b37c0e4045e6cbd3fdd)
(br 157
(br 200
(pk 8 27 0x3f0b419cbe5e43034b910ebb2257068385e7ece44ec228f488e98a1cee8f85604438388455fd1feb4020f10743809590ddea4f213ea2e8e5ac33895eb42a9141d52198ce078fe889a567d02a8bfb3e53a4b01fa615a3cbe7d0a483275490bfa83e59b6c85f5e602751de4c661d12c0b36d43b99a0deb16a2e4dca37329f89ed488aec25c1be8eb45c8625dff3c772ec10b443022faea08fc5d774fe258567a96f1e7ac56d635c5c82ed12da9fd4f3b728567ee9ee91e439dcfa1d2b1d60f412e925dfda7)
(pk 9 28 0x13e3f3b5aafd872a71bcac4d8d9d6ed68445af3bfe37c9b0adac4b1b03525c77f39d68bbb708937046ab75c924eb376e9e94cf6ec7c1b3f538e841c36878e837222d1bb485f353e563f8326afd0bfa15be8669f419abfa4ed91a8d4b456ce4ba6b3acfd23c47de735f3913fb42b3a12df37d00738a45067d9f0af4c6524fc7b5a271baf3674eb0dcd8b6a46bb217f31a45fd7cc05ad4fb4cd6ed5fc5ca9489f9da2909c35159ac744b698fc85966dfd3308f8bec8963f41d12df5a8d46d7988e72f0afb41386a45a687159987f9feeb11a8ad176b4727712cdf698d485511eac2b3d86f3a1cd23f5147cb706a73d2a0eb1b642b731d1aa1f772e9d7ba7d217f454678adbabe02bf2e8ccd6d30dc9afeec9667d131ffc9a0a8b9ffd989ca49384d9fed517ce43eb5e3245d6489f455da659e80b2919c026eec974fcd318eebb67c5d1fe926b4dc619ceddd26da9962a1b9fbce6526676a993cff9a8d8d49c33420e97d7ecfd227c9bfa5e3d6198be4cc46e3acd699239e5616ffccf2733d86842b7d3d8343))
(br 163
(br 102
(pk 8 25 0x1be6e04d6a763838867a6532e93c6a3615abc0bca6520b43d651e0183374560bb2d94d2a7da6c319a6d1ec7822d9a16b52ce6fb4caa99a3c9f8ba6710a264f650d83183bba53618576c6b6586cac042a3bc5dfa50acdd3408c1b8c89b0a4d8ac089ad85ca5b9d5a996aa0add8561bdd930166b4d6098348b2b126d77ae54db913d61dc320e59b638ce4d80546f3727b65d015db8cc32bb19be8b80b2ba5b8c6e4947d36919b0620c19638be5b74d5852bc9a8f8d93c1d57cf19e3503348615fee4115299b7864d42592ea1fa4bb6d8d4dc93678da3dba425719a7c9dfd)
(br 95
(pk 7 21 0x4886dddeb1ad8e1558d0fad173366b26e45a459ac810daf399363a64132cd879c9f4b72d21ede799cb5c8241ce46c8299044db9f8bb0d26b1a9d979e1d6b5a5050e2d7ad3ef91966811e30b44db3e693c161d916989cb5b4b0c2a1b21e1f11036d3b6044864b24c4bbb1adcf07dd0dad9126c75045abb695d01034253954e9365808750e2d2b)
(pk 9 24 0x6bb667c5cd6d3478ccae2b10c31cefbb38e0e9acacd5c7ba21811f4862a1aeec99b7049919c12d52bb02a68a96b9bcfae72bcb2cf30c6231c335a57747d44c370571b3c7dca25ec86615ce444e086eb330cdf19cdb15c99722b1ad496b05b2b51ab3caf31364a76b0f16a681c82d7462cf26cd965eb0755e27be81fe9eface5526604e3c4976b2554076731733c543eb59771d049b930cf236e2676c57a41529daa6c4b33cd6a415ce24f31335a29651879e1512c8bed81552024a852d7643e9aeda0aed44a6cb1ac9867916db8d967a19dfd3581e87a1c9205653b20259a6d261b95c2a0543c3fe6b64371b6a865dcf9761fec3049db8bbeb2971a6bfbb25736e444907221e9f2b90b2d77177f526072e3150101cb53fa9a6a0a21acf7402cca9caebb2e8093657a491194ff6d92c0b8281ea921cacaebb4f809ad1feb31b6d53f864f8a4d31e6b69b127)))
(br 102
(pk 8 28 0x26ccecd1b16adc0beecf26acffc3337a22051b48442abcc045a05f767ffc9cf3fee7fc74337585a08b81c1b6f900eb381d33015f89caecf4d33dbe59d466e62d04ed0564c1592af3a1f6afd79a8e69263337c6c47e4ee71bd3c933ae081a33530aac999adc5a758112ba8cdf0a9b8864f3e1be4c6f4440abf2cde682578f13735943637420c4aedf9a4fa104dfb9e78f8540b7cf3474593321832e554b260b2f934b49aae74b42a33723e179e716334d6152ef686b8b87608be36d5fd)
(br 97
(pk 8 24 0xd6a440f5ca55b66b69afc2748b81cb4ba13e742b8dadc5ab9d906d4ebf9f058d47130d768d4acaea771975ae35c91d944c0eaf337d9d4fb4d8e521fefea9dfa148d706b96b1430b5f443ca4870537ca92558b503abccb4b2825d6741b22e3a20d8952d2f56cd04b20b43c706c02d66532489c3a7d06b661731e468b8e4cffa7cae040dc97b2ed03694a8c379f1ab646d6e8235931dbb39d6f)
(pk 9 27 0x5da149bcbafd48aa42d370de04910dde72cecb26d8e4e3651f039dc0457e3769451cf266ca458b24c91c73e954a45adf54998df6e37dda631e2dc1acf539aceec30dc7c7dc5f7c852a971837518f826b718b16050b7d68f0a9ac16a78b8c50b54440ee18267ca397f44b38b285c7314d9176f9171962ec425b7d32a74a97409be63e1b6b47f9b3725d74b18b8b6b82ca97172206ffc62d7a8961721d8efa5b706cd729d2a6cd891304e369fff9afc5881de2625224221709b81e22664889c54332ea9dfa181cb3b8c65b7f4360636f17e2d1c50f12c917c8378e667e91349c784fda2dbb452186132d1113e456c44e6602e665f54b292e8acf9c71ae9515364a905ccddafd09d67442754b5a548967c93c36ca0682e6e15d8d9e0b0ae8a558b57d0ccd608533da2529198372706e8d9e59ff84e51a305cfc98050814a3523db77f51143))))))))
(br 161
(br 137
(pk 2 1 0x2be9)
(br 151
(pk 8 31 0x5c544c75a36c329a6c1650e5cd9ea34f8dc1fd4a1718140d278fc962fa9cbc05c73da02e7c09d702ec4bad2a71da36d2a72e8ff1bbfed9b8b6d4617829371104d7ecf22ce796fdc04d08bd1f5fb785ea5d860b27bf75b8266fc718e5e7337a7ca64f212704e9e6b85ebf1746c9e16b10bc9c6281f5a0cd1cbed3bb4e96047d0b7efc5899316fd3adda63b1018bb94ca166b58e9b1b916099d6626b9f8c4bb7e65db931ae62a9019bd96425b062c6d7425dfe9a54e191667cc834bf16b1d681739e50fdd6f6bd1527e6cc6bc3a8c4b19ae761a3898edbaebcd9c4173acc59b6bfdfe1f96b2808bb4fb8ea748574e15f683f89d365e6cd0ea776c983c0b1531ca78264594d7ecf00a10ff0c9ade29496fdcf5adfd)
(pk 9 27 0xbfc76543826316b98ec9d3996f36bfc06548fc62c70565abfdad3f87f521f99bf46b1fa7e130fedcf5d38177edb0b55f70fd798b416a9769f4ccc63e7c027d150d67acbc176cc7ea918939751efd04cd2c103e4b466295fbf4365ea19dcedb0269bb320f5d926cd52826275c7819c7800eb9c89855eb019f4125bfe5d37f5e6198e5e273274c3b891f4b82d361535d6eeb866c46352694df7f59758b06e9a25a644f8731e9c5fca04c14eb579856fc04d6479fcf8c60b6cd2bd7172527c81ee35ce5b4d90b0c176580b2a9d1e5d07f65afc2dfba9719bfa05c0fc703a4a404d716ec6310fcf8f5bfb4b9ad04169e2eaa73a63f6e90f4c46e5296c2593b0a0571aff35dda429afe8d806b59f8ff19874c58f70a3eb5cde8235e6bfa291ac94adc62c1af362ec4d6c941189f8cdfd0b5b6ed2e9bcc5371ea459d865fb7858d6a1e87263f1625212ece87a97d8e135f8fd18f6efa7304d04de374d35dfd0798e1617d9)))
(br 105
(pk 6 21 0xf42dc18fedcf7211b9f4cf6cdbd220d8effedd120f28babe41acc83024796d0e4f27349067f048f269f97906cac42763987065b1798fffeb8cf6b03cbe0665a74e7)
(br 175
(pk 7 21 0x95aff1a33410ac5e8652e0621b5dfe03e642d6631f73e59d4c80a0e4d482b3ad32775182ebf816345e5fed035762b3b9f282996505cfc15dff069fc1590c366f5fc065f35b266d063d8e10c16cee4bfa6f6380d1aba4697f024f2ea3e8f1f8bd86c74135875fda7107c353ce7)
(pk 9 30 0x5e164275e391eafe916563f05d074ce4f02cfa9afeae8357e27c7856de9fc36099ad35b1e18a4c4b0e89f061a61979063f7d36f1cc79a42d6358d657d72ff0fcb4baeb93c2c2f820d6b326972e9f4c44b1ea42db0135d8f659f241eff0bc2c3f0ce7c8b73aeb009ac171a5fede71675d66db04c2e479f3bfefc0b236ff1f82627213d4dcb9e05aa57fd0e40af0c338b4fa9a8b7f49e0d5f861dfe9a3f168a4f90bf38824bdfe291b8fd3cc9a5c62c9198b45f523141b99bc176597f9179463d5594e6830db8b5165f5f3c39dfe3f2127afdfd06a6c6809e50b40be541a973f38bc90ac357e38bcf581d7ed690d063d429bfccf6f36e35fd3fc3d41a9fdeb64aa50ec70ad959226f3dfd638a4d6eb3285d1b710780783d58b8d10fae422d2b4fe3f0fd742b06c782fcb9a5fe7a9fd7e5d1fb17f5ae9ce38b15862b7e2d7e6f418bd36ff23f28571b9e47b5d4395f09b965332a346e5e570b7ac0beb407bac75b5925ccb3d44d8dbf47874ca137f58e9cf4e2dd960f6503)))))
(br 137
(pk 4 9 0xf0cfd76eeb2a3c4a1b095eea7)
(br 151
(pk 9 26 0x8679f6b66c27ca1d8ea721678ec5abf4986c6b57db683806ee17c1f29eccb652839dfd06ceda5740f0c35f4d43a0e529bd741bdb30c1fd730c2cd608c0b6cf436561db081e6b695fc86bf2f9897534bc37afb557e578c2ded9834c74fe07b66e30182e90ce79438b4c4c3a70d8d7b63b49928c34edb129499cd9e0b9dd97bc41d7526dbc90a5db6964917564d09bb332ea6a5dc5ba5312972506b0a272d89fc6d998dae98a696603f9432e369e52e4a447b462db078c4b5e836764d3d6b07662421726bd0b366012e72d12cee3722cc5da0fed9aff5c0f0d983e6ed9349c98c75c4ec58a804ebaeb297fa5dfb97da4eceb8c5bd5b3ae625d6b3ae6d03cf9425e1f29a2d6490ae8f5376c2f45809aceb8aae73f511768f748bb9436dfb1ab19d11566fd9a2f01baeb9c0a66aacba43da458f8cc63860a0cb052cee94237a08d4d712529d8f632e22f92a139cd6189a5e4d0536b570a4d272e27a0980c8b7eec36b06334bc9f2617adb3dbdfddd)
(br 153
(pk 7 27 0x7def34f9a531359bf745e6f27b964dff34712bcda031e3123c3d72a697c765ec72b1e7651702b27066389e1d8e0b9b51526caffbb4bc2f6b6c97c6e6f64966d9a7c33a0cb45286731f5a8f7ac0fa1dba079ac0c1b4ddb23cbb84f5b282d2dbb4d69a5fbb4e185335dab)
(pk 9 32 0x8f17812e8bbeb3b916bf8175d53be7b335905d62b5fb0a877f4beef498b6c43b17f62f25f439d65d0a8c5bc63da34ba5fd2d1865fcbda43af275b8cae9f01a1ddaff814de7e86e3c0ee1ec84d2f2d010de2f159174748f27f9a70cd2164fb10769af95f97c1603015b1666f0d8bc0602df71583e1e9642a9fd865b851385e6202ed0ecac17afc1bbefa416c36b30f671c0bd5c6e9fdf3453acb42d7a5ea019df6616c79a4af342f051a50202ec82a57930598f41796cc3675a7f06aad957e030115b17f58b1e42f104bdbeebf4d03c0677399165f4798bc9bdfd6a986b25a03ffed9010985bd2f9a4c8a5f9221efc5aab2ac3b099a516efc74ba48fa4dd65f95f0a2b96814bc061d9e9ccde4e04c5da5e09dec701768741aab01b17f4cf7447e9433740dd3ddba43a365917f2f69fa2527683c6cdbc5f9d5f9641341c564582e69894b9d85287062c0fa318df3774799881e5965059d6d99695e4ff794b9750ec93105816c936acef9345ca5d0c0233929a40b84693bc97246619a7db326ca62c234cd21814780d0433ed8ab9383))))))))))),
(br 153
(br 127
(br 93
(pk 8 22 0x8d8e23a0e45bfeef9e896fcb4d9e7c885e2a5018ad4e8702c13672f3bf73124ffec77ac363266d1f639aa72512729b18febd697c16f44da1b1847c663ece23a69780a258bd05de627a3d211953e117d2a9b3995e694eefc9a94702e517d054724bc5b38961fcdafdcc90d6388e7765622f01ad9de8f2bd0485f355896fc97d4e12f284b0db510ece2fb0e722380cfa7bb585e2364bbe23834064aad9ee82cf83)
(br 189
(pk 9 26 0x1deac265ddf2da1cf963a8510a118ae0d4e02e19848e15d130b99ba23f18ffb766a6c34fc88e5e610c811514ab4de20c65f15a3e0d7fd46d93163a0e4c42f14151d4e952db74d45fb3985f59e2df7423d91ae9bff26b4ac21b2dae2fdd861594e18d92c2d3023062fa3e23c73f26b0aa8b4de2435b88d7f36b0c8e7d51aec5f73045f73f93117948615f897cd29dea3f25813a71f99b2ab88565f6539c19264dc1998df2fa571c73044c37d1bd4fba79e3fe5fb3c3c2b2f51c470cb2e9a4396e924439510e6d5f7355e635694c77aff71ae13e8da2f699a597dcdd35611599856a39a56790a960720b317a3991755bfe6d65c319509977fd37df1adf922d240ae31abe46b9f344ca3f9f377c32050a976bef1108ae8916e339dc8871d0e63d38cfa214eb5b3ce6cad7090c32312b10e3859567ca1cab6b05b1d0f53b0c8c8795745e86b2b50a6ac7d9cb71ae1510d3c4868f8ac6b59d6398bd65687bc4cc42c3c90af67538d7349a61bd951f2432bcf57c190ef1e8e7e78c6ed38b293e5c6836742a211b3f4ce57dbe77c6fcd6a5f11)
(pk 9 33 0x3562d456f99d67ca1da62fe50cabdb3a4c06da18b6f7c1a95aed2aa73addf6ce0364b68fcf7fdc6ad28db473f286dd0c4bed33ad7f34a3cc8b5d9f2870cb75955f1e1fedc0aa85ff6d0587f022dd238d40db532ee8fdf9519ee839d6d95d98911420357956338462f44236fee620471c8f6ce7b0f309f95b62c4d19698ac7ed9d56c33b96d7f51ceb199348daf0daecbc3f01c1b3d040df625c66a8ae715e6621542a12e4556524b5e7c96e6c3f80db43352c43df2df0d0e16c15622ab12db4f9829eed40970bca6eaec8e05d16980f08847e5f02735eb45c0880c478337594d67d3164906be1a02684c5bb8e3f2854747b74d76730bd6781fc7afea3b7daf1997a08c3350576675a6c20fe2af42f6a02736dcb77b8c2d5e21b47d361522cf486d3618bf3cbbd789a5ecf830111aadbc4bed33d0fefa6523df92fbc595079e1fd0ed33c5e88dcccf2d8579d61c70926bbd3e78e77e88d64c1322c2f9b5ba0cf771fee17ecf0f99)))
(br 121
(br 122
(pk 9 29 0x4440e70fe0c7bb50da8c4d32f85ebfe1fdb3f7c833d751d739268f76cd741d12071aa69ea0daf571a932f9e1672836f3bcea3bbfe6bc2a3b2444f96d33c8fa241b3bb6e33687f3523173f66b9637ba3e571bf0677c8c9bb300f2902eef87f47f0c8362fdccfef1bf461b6c9b6dccf3be7a83879878cd736ff267ba86ce076f2de547bba6d7ee43e8bfe36e48648e0cdf99b1d88eab37b666b7eeca0aa3e43f6d4a49a81c63187f4291fb193728567dcf5fefdefc99b0ae54b9a57adad0c800edd5e6ce9ac47558c635787faf0cdbe77c9b6d4d119348e3f657a0fe6e386b175f1acf59e23a686756c72fe487735b1cea763099a8504d5f1e3f4eb1fa1ec70a4d28646f9ad9b249bba4dcc8daaf26ebd1ec445deb64cdb1d1e3b2fb749b6a23dfc2fcdb29ad1e653f6dd1cef818c57b2fdd8eb76bf672f)
(br 73
(pk 4 9 0x6790af6d56e7335ccbb2b67d9)
(br 162
(pk 6 23 0x364df37bbfb68385e326b5a998aaa380c2b3f01657a617e50bffe95367766cb76c90c06ef95f3c471ac2fdb0be5406d315995f93f6ccdf347e66e389b2a2b651986d722f7b)
(br 96
(pk 7 26 0x7ef6e37dd970f897dba1941cefc72ef1fb515cd3d3a985bc7a363dc30ac8cae38c5e30f187f249e8ff2cd30b788d72750576b35b586a2470aa3b11b750edb58da63364b676bcfaa3864bec341eacef8328b989af71cb7cf)
(pk 9 33 0x1ec36b5e65ddf6a6c95917288fdaed7b6deb71619d912ceae37eeefb52dd973fedf9b29dd9c7b428df630ee0c753be766fc2c72f20fed46571a638b2f157646b6303cf4d96f9b6391fffa892a46832bbbf9e030f1b928e524932f1e7995e99ed7a0d6379db3a8befbe77c8cd71ec6b95316ebf240e8f8fc3fb1c1318bf21e6993f677bda65e571e83256b93d87fff6ce5758c46da67584bccbdbc65254f7e21922dff63979845515fe57169c38db2fc99a61378f572efcd79c3fa8b0ad999f8e6bb0c367543addf6fa163cf418fe69f2d9cf67a57379ae8730d13a9b4362361b98e30fcbc777e47e6f9bdde358f8bdec2f8e42f259b78e6dbd64cd0a85fa6fdcfc8bde777d7f6da3c4b03d4e82683b0ae4d744ea33137bdb633368a52ca672fa7e7bca5cfdc5bdbbe6d97b53aec85eb19f46f2a9ccf545fb9d7ec6dcd832383d65e25c39971eaa75872e32b9d54640e6fa656e3b6a838aacf0fc2aac635a6ba2ceb29f9440b97bd51b59a16f9ed5cc41e6c19371cff9ec83cd6d8670b67ab)))))
(br 115
(br 122
(pk 8 23 0x35fb9ab735c926ed144586f3947fe1547f207222fcaaddf1a82e1fe1ef3bfe047641fd88cf9a730a4cf497fde70fea26baac81d11d98130222a91dfb8ce7beb7751aab9c776011639885235c30f1ad1eea7590fc933931a387752ff202e75997e50396e26db903c3d474790f149f30ce9d4777f5e61031d56ec5f9296ad0a3822f7296fdd1f05cc418db22a86dff5d9aefcd1014ab5869505db26afccc9fad832e9ab677e8b8b56bce30394b1d479a6e3bfed944576577a665b439e86ca5852ab1da691fefa551c944fcae43eecc2471efee75719b79e39a6b3cf497de015a2f73095436757ee28bdc66e64e4f4aeb651bb159373d116f)
(pk 9 32 0x2221ef6bd84c31e097f11e2553d558fe47c2bcab85bc25aff8aad3fa88652adb0da1ecf249ebce65ddf33e6df66b5b9cc0ad52c3744551cf6e1eb706dbc733d77ccbb39a716c8737747cd6045ae157ec6fe0395d6d1103195a5188989442e5b959b79eef9bd08c4cf2da3943bbe25eda721af64a23e76fc45bb979c1df78aaa5d0ecf889b794fb192be13293930edba985f315ac30f16d25ba2b30c44f4c487d1365ecafaf1ccde16e31e27e5af47f19beaf77a54fcb29bfb6dd016556f3c5f9ce86f9fd5a11cf6569f932c4c22aa63188f55f2dcac3d8aa6fb09dfe36ca22579915fbc496f3676c98f3e6b51ebbc1fd087e13c701b99672ff88eab5b90df987b6424c3c8791e68f71105bc30f12cae494d679df114ab1d3f8b69a9563b0e5f977f7fec97dcf6889379e575dbce40faf309ef8c7b2d9d2e69867f7eede11c7e4d9b0b15a6aef8fd720b4ab3d764975a7))
(br 173
(pk 0 0 0x0)
(br 163
(pk 9 25 0x569acb39be337e595ab75a65b50ac7479ee6515b8e12e10a2b2f1de2b6b070ad1ed3e334c8e3bf973c6d3bcbcf941a20853291e658e871b5eda6a20e2626551167e5a9ac5ed333d0769f7b1eac249beefaad5a11cfb9f9d79dccc7a645dacda0b8139511794574e178aa0525535a5e512b5136cb51b487cca1d56a2c97b02f1fc6698b26a6dba17f793295788acd63695d34bc9a35b6b7c77ece122395a8d9d690aed1ec769ace1b66bdc1b72abdde9ab631d84be857a6c85e85d4a703055eb512b517272fc9a8ff88db298d9e23887b6708978ad6f8dbc68f412acaa17abc2f199a4ce11e90f29d5ac751c2172cc8daf761d780cd7ba8c26cfae1e4da72ef2ce6fa8bfe43dee03c30d132ad2b7c4066b69a3c3385ba4cffc99888ac4647dd95d344cab5081bde55e38c2d5b4162afbdb378b4c1715a6484bc1eead77adbecea6ccbc5695a75b8ad29cbdef67)
(pk 8 24 0x1554542887be65eafcaf36a7ccde035690c6a3fb26646fb1645d4a50f6521a0d8ea159d64f78927cb1c3fa3912c328b14bb50c997bf0814b7c98cbc991563c43dde479f9ef20e8e5be8933738bda9160363a856bd5e195f25c508ac4611ebda9ebbdff17916da116a22580e652ac7652f8aa56bf24a97cad36a3d428adbc87978646a9545c239dafe4ad1591619ef0d36b577ae2149fa83a090df96bc6dce9dead50a7c8d57c6a5e65cd61545e561964b1c2c6fd3))))))
(br 161
(br 167
(br 109
(br 122
(pk 8 26 0x179789665f8d1f6b51e2db9a9c71ad8aad7a22b88b647449a898a7b7b90cdc68f490fc526bd6fdf1cc1ef38069a6fb8c7e473670abdc3651019eef4fca6b3c428527b9ebbe6f86d4ff661147a9dbcfc88e57a6492150db7dddf03d9e7a6f9b86e0a8cbb3b999cfee3b5b77c5bb71ae471cd80f35bee3983c5eb9e19a6be9f69a43d8ee21b9bc36f6a46156e154d5b2dd37ecb191cfb1b1bde70dbebbecf0ce9cf50fef15e621eeb737d13b856554f47)
(br 127
(pk 7 28 0x374c63cc2918d4bbcb1fe4239fb81c4688bea2dbdcefc38ace63e96caf0277f9ea72fc65df59e9c9859a538dc1e61147fce5b88e493beac465b0a8fc56ca8ad344b28f221f2b6991fb5e935cbbff2efa1d4e2d8dfea3ea68fc2afa85d1339445347efac3c7e48fc6779df9485256a8e156bc6658c6cb7a726c7846e3fa978ad033ebb3836bf4d01bd)
(pk 9 26 0x9505d6c676eef158c43f15c2e35c43ffc887be339b743c6e15398852307efcad85598c6e928886b150550c0f1982b477163fd72f70cc87ea2ac46f700cdde88544dff38a5dad53ab6258ff16ee522fabbe7aae6f24415ef1de7fb780687f7c9b721256ddf45c2ab977a180e4c425e77f21f95c0e4de7b9f5de037e70c570ab28fda4d60310e6b5f2fb87a4e70cdcefbf3f517f630bcf264ce5f46fb8de7577e401a6a1a45949130ff2dd8c0f0fff3853f2a3aa7083fcaabcd6fc59a4ad6551c16ce46f722db58d69a373d30e1d0fef0ff5cfd59e472a53237c77d5c55549266a1ec3463719df2daf516dbc162b8a90beafca4e3c43209f92aa8e44c25d4b48aec4c0f08e9b7fce815a99929c4cd1eef49d386c1b2b90ddf37df516d7eef9af2ba8eef57bce233ea84ef8d9f56f0ccec87663fdec65b88c379c9f52383b87539086f8fa64df216befc2bdffadde47f6721423adcdf5fbecf4b78ff0391f77df7260cfeaf39088ec28526fa3c8c6478d836b74997cdf691f95a3347fd96e6070cfbe1e2dc0f2b4af92e4305b396b476238df8f2fcd2f)))
(br 85
(br 122
(pk 7 22 0xf4c344ef90aa30abd5ba6d721b37a459ff6515ba7228ff2067e70c43e326b65f506edc7a3fb98d94d518aaef9cfed869337bf771b0a49c67a6f7eefa918e63d4947a472dc061bf5afc8969c836fcbebc63dfb4d10d9ca6f7d6cdf)
(br 127
(pk 8 33 0x5fa2150de7a2207a7f3ba6c5548924d6bf15a1d954e37f0dfbb5e6781b8cd75c82a8fdae62c2b66ef86c6bfe5eb35a8d9e2b1afde5f88515a45be841991cb64944442bd623778ad4ec377d9e165bfd4fccc8d78fe05b5ec307f3ccf74dadd7142ef8d78f9cc9247f3cb1c3c0a870b4e26f443447a0b04bb5dc6035b35e1537d0e21479bea4939b8c06efa3e2adc8b91b3d168968256b5e7bbeae3333f34f8407857d1d0936a494ab05687bc2a8ae4442a6b8c8be844421708ec302bf7a93988c8fa49524a35d2e67f7df90c498c2a5b028fd472fbb8f81cfcfd54e1314708ae74cbbc4609a6a8f67)
(pk 9 32 0x27f3589466055388541fec8feefb8d7f2b88cfd9e1fcdee302b39538855fb9be5711a8d262543f78a9d92137ae70aa55221b246dd47f6fab6718765e84dc287d958cbd4ae0541328ad04fc553797f3269579afed9c0f558a4ef0b3bc8e68452647cca5fc2255fc43eb94a96b677ee6c955f53bcefc27e61d793427f913fb2ec838aacbd489a9c42937c36151fa8cc26b3dd46d9c4772559970ae4df51bf75b88fbcd987697d442167e48ead08e37f3e9c33f65f96ce0b212e665468758c476212e95e6157eaa74310d46fcecc08e694865512cf5b3359ec30636ce497b288ef5c91c063b063516bc7d5f1294845df3589784ef7a366677e3ee721f2c3a9210a9e8ff71988fcaa6727b9e6139b3df9fa8d2f48f6207c254aad32579556ed7bec06fc852624286169a50cc3f901b5e56cd2a5f56cd44facf77d6e1b7b8c337df931c22a9efb3ad884b747)))
(br 93
(pk 8 24 0x28bd12c9239e7adadcfeb19ae5724a226b7d77ae43d5b1541c8e71f097fb8c7ec25d2128a89a9b12931d16947c0e59e4726858cf9b4e11f9b9e130bf459ea7135ae5f50a82dfba9e4c57058e7f53a3e686c2afa95457932a7f72883d9e4c6471cf0cf4922b4aa0353a1e3d5de8e436472b89635d2585119cc4a47ce6b6153dd96cef647c2d0ce4c16a2465b249340f684544ad6754719ec8476c82d472b42a33fb696ce1b2b978b19eeb99a7aca3fd0f7ee1517a1)
(br 94
(pk 6 18 0x1b240e163f47e6bf716f35be7aa30d8557c13358543e688ccbddf652b4a3841b1fde50f88f788ed79ee5b0bc7ec2d928ada8f607)
(pk 9 31 0x9ac4299926308725bbbc14992d51937642d330a9327ed2fa8073deb97acad15669cd0e4beece4f7b311a6de76cefa86e882b7be8869368c577ad79df7d43e41c8fc56d9deb19a8e56afcd6d34436d7979eeb0399e9b4b90f1588843c9a7343f3c37116c8c5e6896d3910fa2153dcc4c4afaa5f70395195ca5c98b705ef337bc2a4da30db5ed9cef6cc99de0abccefd99eeceb495e9cb73eab1b6777cbcfa1526ab9cd9ea302858c4934300dfa99fb28795c61c073cae20d9a7dd1c47bc318795e8e4c80b1eb60f33433fabec7e1b3d43cfb11d997e8f239341a1b0ad4abc3f337bd6e576cece926864d7b8f73f0f3350f0da3ea37dab45b2508dec43c878164ad3cd2fbf729e3fdf02ccc0bd9c2a1fdbb5bde1b24b3a2396caed7979b33de90efe79aff5128aad9c33c2d7a2e1486c92fb26a8e9029f55726dc8237eff52f15a512f792691c238bc54fa8f266d21b5188e162b90d364c7d55286150a4d6bfa6a65a41c8fa8a9f9f53c9038349beb28e17eefb2c71f3be5bd9c0f11c0a5701cbea7e178564d0fef24e8eafe3)))))
(br 160
(pk 8 29 0x3f234adb6911a6bd129cc2a99c4a446bb2dfe4db4db72de3c33e32891cc37e5aecf15b9d23e6434f64c9f5335da3967e105a4308667329331dee1a2323f3c1b8e41923dc932844982e8f1fb669acf0d578d7feebf127e58fdf4fe34ccfb03fe47e43fa1b5a6b10fb3a1a5787c898f2e6dc04f3d8e1704b1316e269728acc99e30cc6bfe4c4c3207a7f52e599727fe116d97be12c36c7d9de4cf10e25b237655195ed9a65eb4fe6619fd81eef81b35b3909ee443eb1eb94cb0b08b3cf70d096f)
(br 104
(br 122
(br 223
(pk 7 14 0x90369a2437d17fdef7c7a6f67ae4df371ff9a92269ba8e81cefa4a54be3d52d8e153992d47d786e51258df9ad7ad99e77c964725b6e5c96ca96f35c6fc330c376e438b4559116e8e0dcff265bcd771625bdd691f1f8b6cf2484bfdd8625266f0d9be5e0ad737d30d844b4a9115f308ac7c1ffaf7a4d612a8fb226fd9)
(pk 9 25 0xb1b7e6c0f63a3e916ce7d0ff7b83186dff7ee248fdfb849b86f726fb92ab348a6f3c4d13e723e40f8621e862d7ee7ca3e9a25bd3082d56f7cde67dbb98c68c674c47e24fdc7ed2954dbdd8e7332c89662d379878495db2dfbc3661373d51ad8f4cf7d612470c59b9ec8a2e637cde9247cbdfba442a16dc85a665c9b9df399f9c7861b26849ee3f30f09b7b39cc6e9b0d8bd6c433be24663f0a9df148d7b3937f2931bb7de54b777e8cd78b745fb8dc25e8d761189e19bcc30f4891f2f3dd9870ad4898cd168c5b3cc87eaf0d9a535224ddb169667e5039b3f1a54363f5b1b6b37a3d18b9acf371889b6ec59787bcd6f7782f9a0d9b9a5bca74c90c0f639dee7df1695e3ea6bbe54a22f26b5e6f86d4e921539ad936f4966db3aef3bc4944dd72c30fe9130825fffbedefdcff9790a0a936de8efe51cd9a225a8d9e43ce784f71af3486d21ff1935bcc3264da4986d79251f67892a40dcc8b7bcc2b312d0e9b6787fab49212e52faf3736736587521b4d4a8969bb70acd72243b670523f56b8c92d9b5e16db896a5f1c33b343f855af1e76e5be7903b662147ed26f2f06d6e6744b65262ccdcdf4fad))
(pk 9 23 0x1558e77ce6fea4456c79af3c2a85afd0e77c2ae104fe45aa33f36e71f0391f910ab52471fdef9632387f47cf492d79ae91e2e6891cf0f5efae57efdd36056ce0b439586f2b0d4412d78af501c0bd9edccf1b06f483623b78fc6f2d2b966d908523c960ba1c16190ff1d7ec256b490cbe35903ae41623ac62563e9b207b777cae3be22df6bc58daddf2073d291fb716ff9c2ae4db4cc7b5e4db7d861e0c9f925a196e5737b25afbccb45f1334bc513bcde3d4bce3efcd0ae152f0ae9a81ddf37abd6d2b60b34be890ae275e4d7b85a1b199f4dc4323e5ac315440e6766894c9ee1fe6a8903adc553ea3ec3e2c5b33048d90f3df64128fb78664de2c36126f8423b5e6f8ccf7092da48b18937d462a9667b9bc9537e68dc4d97b1c86b92dcaa336bcb73dfd3084921a54b496d23d455618ccce8d3355cde25367b86d4637d9c5f90397bf22b85e4777dfd501e6b5e7b9f93751e4e9c1a5bc2d238a03fe6dcd949638c76bebc2a8d6244b919a15522b61502f4f2b0c36a2269f96e87b655212d0c2ac35fb09696c666f692c615445ff3782c486cbc35dfd05b1d72a38cc9a7f943fb4afcb65cc8bf709510d9ba1))
(br 173
(pk 9 33 0xcc0d4330cbd22149132f9995e244b7f4f4b33149a00ed27d648fcd9d4e0d0798969cea4cfbf90ce4cc6e23b4a650c0d933eecc06acc0dd7e2fb81a5fcbd9d53a4c00e0d795eb6fef1a640a7a867d2cd92623fa901a933ddcd898add916909a46772c990ec4435f254bed3c910c8b92c7bf947244cb4d9b4988877f990b437ef6965ab3bc2dbf90cfcbbb663d57eab2b4fce9059f69cbf871f7dff3a25fd1b34eb72b46f2d0a5a65b85d46875fa44c4aa12934d3b7dd1704bbf8aa43e1497a9136c9dcd39352558bccf4bcb45534d481b2269d98f68f5a54b48bd2644d32ce98e5a8bafe91578718b6ffde56b1c00721c1a2b03cd644c99cb170cb7dcf70d9ef2fd6b48948aa773f9a398fc6986800e06cc8d31f9296cc43ea912dde5ea072fc913219df2807eb522fc9dc8890f9c58960bf7afe5a2bc2f0d1915ed31290c322b35bf2ef12dad3ba8988bd4a650bdad2d51a19a2fe79d3a80e226660aaaf5fc862f19966ad0dc7823edca596aadd2c4a4bd4b335a8cb67bb8c6e568c477cfc5fc595e11e1d40706f17315685b9d1ee8c626996b55e519d44e9cef4ceccb74886cd0db49de66244ad8f736bdbe3134a19f5b2626bf04d8e42933d8bd4f47)
(br 188
(br 97
(pk 8 23 0x189695b4e352912129c5ecbd5a59d1e7294c85a6b6f3492904b569131edeadf646f2195d265e0aa862434aad2f966916c9be93226d9a67a5862ad265bd3f826912662e57675a6d98a43ccce4a8c226912d31649ccbfa792f8555694f9d15a2b73a24d3461584ff254a64df3f26ed3069f85a44d8e933167921f323cc134e0993322e31fc78d286456c204dfa9cbe6f4fe0d22f2a058dd8ab45fd3048df625f3ea00e9353a663c8f7b7f42f11ce31ba4f3cf62bc440be1129dab06849f8799528d5a5795d957984bfa628618bca7fc9ef)
(pk 9 28 0x15645af879869547b671bbf26f11d7224615bc3cb606b790f1220707247af55ce799fa6e6c73da9c5e01b3369d3a3db3a8e5798a4da55c65125e79bf0127b11aff3dccb197a9db39bc1bbee050c330c93b3b9bbe3167f80dd9c762d1fdb85523b4c1363afcf6b69b045a1e52f0be22376b823ad815362f0b0578fbbe86565b037f2ca1b21eded35f95cf62382c30dfbf2b74e4a8ad4e2befe23f877e6f9635f2f1219e250c00e0aaef95feabb11dfd37cd887895fb6777c16e606a9cd66267b0355aa364bdca726434dc990dc782b9947bea5695e7e4c8fd66264c4d9dcba40fc497ae432e5ed9d8fdf034dd710348c9b9fc35d6d2456092aa9c7d4bc2de702a9b8591c096521b5b7ee098addf6cee62fbdc090b9351bcf180d37b9add8e2b1188ea34457efea4d9e2f53ec8f223bbe5b4db0da62cd9d0d35aac3fcf2c335925df120b179bd8e7b7a092c79e87886cb84c2163e4aaa36cb0d7e2d37a1))
(br 76
(pk 7 27 0xa5a3d24d7498ac55d69ad916fb8d7230c81e376c8692b0e04ad91dc5947be35f086e45a3e2a864beab69985a2ceb8b289fe2fa8eb5af07fa8b0a796b7bc55126b6fde8faf7d1f516cb0a04446570fe2b5f8650e38cb63747d850221fd7f7fca6bdb82ae5b9519ded6ece51653bfa66587a8cde840c8ff23aad461bdc995eadc46d6b3dec2a84a885cd)
(br 48
(pk 9 27 0x2f0bc496cb33d47d366f6c9f5267b8dc1b8aa8657887522f158934ffa62aa56642f0c835bc6f9f852c45c3cde71df97894f611edc889ef088948f4f6c58dfc23c8c8b77269834ac7b9fc6f897f7bc0bf8d0552a15f9315c5b27791de4ae7a7d41a8f969f91f95e633205b79eefe8a15be24c205bc834aa6516bdc79ff718b4b70b0bdbcf4f62964cbdcf95587f5116b663fcdee35b1ee0d230bd631e68dc884425b791f95b0d9fc95692f95abf5b9ff797d45a867e595df4c9221a491eeaf7d45ad9b1625731886ffbc214ca255c21791fbfa7a6e1ecd2a5b24f55655308691f26a2950ddbe1ee997bfa178dc2f0d3f1f947816af1fb3b946fbcbbc5e0d1247bf8162386fc7c56f2215b3b0ba5a1ebfa4c7abce459724721ef7bc2da90917dbcbc514d966a1522f21fcf747db3a0aa41bc60597cdf5b0b5ec2d025b3ac6fa96e888e7b8aa1fde5086ff7a3c8693154be5b6957052d93d05b5e7b37d6cd)
(br 162
(pk 8 26 0xfa3f25a7fdbe5e222f29271e74fbded2a14472b96c2d64bb65df24b78f6f70bddf4c868fa5cf33f7dc9921e5bad08f46fe87b26cf69963e9694174aaadb288b5e1e692d9c1acf5b9e4ab34fa9980b674f2ab52e2504cad47145c50b92ec4d8e4333de6fe5f91d33f908f3fcd26306308f861786932661af33574ab4ad91ea3b7c4877978abf91ec175c5b39f586d7a6c16fe86efd9ed985e561918b8f3dcdf19b5aa384c9816bda22235bb5e9b514abbe37f3cb62b1261e68dfd2d9cdf70d014cd4737)
(br 97
(br 216
(pk 8 24 0x67b668bc8d788ef435a6252badc8f97d7237b13a87dbe2b76611fea0fe0fe927ae9614b6693889de0396f312227ed9aad4bb4dada63f0f23b0e58488b2e191bc458afbec60690a11dea970b40f49ec90e2dd38f1eab8926fa92f124b76f90d0fd9c2f2f834550364db3a8d71691bf183f0d51adda6b61789092991b3ef3f695195e3e3fdc65b0492def6f33eada79481a2bd32bf8be439fbea472de0d6cfde572f1564416b796d4bbd848f78aa2b67bce7bbeae962390cc58ed31284a3ef25b9de924cc3cde5e48ad8ff420492d0cdb9788e12f396dbeed79e95cde370b)
(br 202
(pk 8 25 0x47e102deafc4301ec2492ba9715dbe7a3d0b8f58c11de6fc8f059acfc3dbfab092f1e57f3605888bebd43ec947cb479fc91fa7de5fc463fe33bdacd7b8e4cbfab0931e5795ade77c497847434fec25b3dd1126c73e4f26fac65b8b7f25e193dca85a9104c4a37095cadcdf19c97f790cd303deaa58453f9580b3788cc63c569555a8954238a59118f879b3b7849de888495a17b78b5e944dc8f4924d2a252b44b85edf3bcd66f966fc87f7f3d5b674ca3f911a7de1295218dd56322a88f5b5c67f05e4b0b7eabcc7aa390961111cdf1b8653f8aa7bdb86ed35c4ac347a0b3beb70da3)
(pk 9 25 0x47bf0b22c088d692b70850b886b63e975f945a6587b67109163090a1687a3e5999fdf6cef216d168f9afef8681e058857a21eb60b294f69738ddf3d4ca9755826c7678350bee6b5184e9816b93c95ddf2da97699283fcd784dc570de568fd6ec732e0bb5f9556cfea1f43c5a8f8dc0f11bd89bef972841657359be882597257f19e84b3f3bd890b8b33c499ea591f6f1bcb4ae42adcbe5e35842a454b8933c7fde7c91fa677d728fa2156ac679fecc6b12d3f86f215df17b3f2b5ea355abcc2be0b42ca2119795c24852dadefc77918dfef8ef23a55ea8c45adadcbe1a3d3db09b8120bfcbbed22f048aa7b941a04d5e549685e2d3fb52de06887a41348ae4428fcf62f4794bd98242d1970b1bdf8470d3be25ca8a98bb3a4a42585cbf0b48f1e32c7e1328b57c06d1a3efbe2643e32fe47e6e43bca867f72556ceb4c995fb59f9b7086ab5b9b969b35f04bdcfc9adbcca7e04e54af0afca7d5e4b332c8aa499fc899794631e4af04c87c79694fc826863f0fd6f2d267660aadf4ec786e0da3df7)))
(pk 5 16 0x129916b5e952f55925451f4d9bdb27ba4cfa37))))))))))
(br 173
(br 160
(pk 8 29 0x24f491990139ead6bd9cf5c61b0ebf32ec2d322b6ff8b646c322d072b56ceacf5fa8fda8ca25fd91ef069b012df694d9e9cd7f0d118dfc22ffa8df64715a127e3eb673d119b8d682771fa977e69cd9c4728fec6e237fe4c1a7deaa20b8ff5b0d26748bf0661c44912349bfe37049ea0c7e7bb488c6e931eaf15f9a56123a6dae119b3bba6cf46e23bfe6adb470c252e8eb65f4a94f1e9b309b9ae73499e8d767be0488e8e4469b16ded1c4b78a1cfc90c172fbc44b43b6bdbea48b4ddf2d14ecf33c4ddbfd8fdf96ce8f88e1a6cfdf3d3676d245ec6ce79e96d0e8e11f4c66025ee359f9eddf1ba4cc68ea314bc728b7b30f477122341a3b66fcb4bea84a748cd)
(br 155
(br 94
(pk 6 26 0xfc978d70fe566a9c4e6c32f8c73cd6bfb733933696ce7a7e7ea6725e3dc8520e9c947edabc43dddf7e5eb7d49c896d544467337a68d63c36512f1ab6bfe242f8326e38942f2b)
(br 122
(pk 8 23 0xff3c4977d6e21f6bf8b2ce6d512da80e67bbf2a1fd0e04dbd6e12a22f930265a4890f99efa879ad231a91b84a3cb7ef04be9df8e7e42fef2d2b1221fcdcf1547dc5a7d63b4d0f7f26b3cd63f155fb98e5aa3bee3ea557cb71bb0d35b21fd449225ecff617bbe870936a65443fa2cf910c63a3efe2f45e54551f8ac8c3fc73cf69894e945ed681e6b6cea30ff562d8a5a8e1c4a0880fe8747f781e5f110465e11c362312a26bc54f9445564d8751895e8fb9333d9d51c4b7e51e2387efad9df5411247d322588e75f3d2f26b647badd133cf306312b5)
(pk 8 27 0x4889449fe5567b9f46ef1b71f83f03cbed312c8e712af35f98aac1721bc4da879ace9bcfa37ef2d967519691f30b34c48f7374b1af642a1b1aef6f19a2339afe2d3119eb97d4db78dd0735b0a150d91d461ef9c8110a8960b97d7ed788ce313f51af7b9319d1fb2948b0f3c6638e6be93524c4c2f7cd9370a86c003ebc2da33f3f521de2bf93b702acd7b08e25449288bf70db5e09730b06e7f9ad461f8a86d116bdb24e5e9b5b391f246a51efc97c134733a4b77957a4b737a4ccc55f79691fc32ad7ff52a61cd27acfdf526c9855f995257f738b0abd04ece368d9785b8941c7dda45a733e812f633583ff0a24b7d79254423cd94b34d958e546e1b3dcffb1ad78df92b5)))
(br 159
(pk 9 33 0xb6750d10c5fd38ffed1e821a7f6b67de788ec76b51e6b1fabc4b653616d22c2be61fcfbcaa2d32fb1caaef9b27ebf3edd4473d82cdefa1af0c6ef8aa122dba561419bcd7cda8cd9cf0d11dff5fb17f44da0cc4cea1a5b978afef88616a33788e53ffcfb263eb68ded7b64eaa30fe5b7fc9223afde863e53f420948b3c42a6cea1aee657d2dd7c7dd3049181bdf379b3c1895441384323b91c5684bd5180d833791ce3cc4728acdff933673d37a4ddf6d3d82c857ee61b5bfe23d6b62f3e8e6c486d343a8d4ef9d58faca426bb4caf31369ccdc6c884aa7bb8dfb9be751284a9df4217d7ad9d84460b012552f9e9f20bbc556af513d90a9c6ebfcf2fd6ea735bf2ef55a1c0a6f87dce477e72497b678d77bbecce50fe3121dd5e63322bcda5f11c927d7799ec36113688e83925dd4e99438375a1566c123fca5815f67b8dc2af458dee46093105be67bd9d46b606fdbbbb2bc4d67d515fe7b088c23bda9c17265f97d2235e74f69918cd97b50ad0d091787a52d110d09719bcb3515fbfe0b11c2ad3b674190824365ea31bfdaac3d0d17b6e9)
(br 171
(pk 8 30 0x1f5398bd222d034bf96895de89887cb3894b7ddc612996ce82a5c4b9495c731c1e3dcac2d31dde9c0792c0b9a62d2f87034aa71644c00e0bcb4645b97afe87a089496c91830bf8d4ea5c44d667b0912817622a932007d68898aaaf29ea6699e6205f1c9305692248665595df9a5988e5e17e10bd6c7bba8a74acc95e24ef9360c34832697ecfd849fdd38b642552cc6833d894c4e67d869981328b4c0f2f6b4ef1fc43efdcb309752c32578c0d7d1343644ea75932af19b689b8e622551616780ff3444fbc44c2e63fee43f0afe5a097870f3332692921e442d4d598007d93a879b5a7588ff6125e4de3f1)
(br 174
(pk 8 26 0x16edcbd56a2508a263d6d5adad1f71ab1343bfe2b22cf67ae00e718cf60038551722f64f94c9d6bcc4ad36395a33ccba268326eca4c1c4d62582e2b61b0a8854fa82d44e682e830857adb3aa4eb216105db33bc5c2d7a37c55c65e0f50be1dec2d62549f712b67616a1eda9881c80e72855f49a6a35c2891b25e316a67de04ac72b6e70ab6586a91e613de30a6f7895a84b0963b66c3262a929)
(br 201
(pk 8 25 0x3eb84fa3df671d5b4af55812c9b4f7cd0d0345eb9d724e42a06b9a6c93a89adc99214f7674472dddc98dad7795a2f5d3347bfcc18cd7a727526ffc06c99b85e2a45c2b0e05431f1874b23b3e6b8caa45c5efb268967b7ad135293ad9d199d4fa7bbfbb2226d904ebf0c33a89dfdaf5291b9f4f731ce4a5ad3acea156ca1c66db4e1241a131e52240d2f9a11cf7364d998f6fa3dece3d8c934d75c9548767c899d1f496ee3ebec5e6d33fd61559eaf331ece5bbd9cc7b19c25cb67779ee7d6bd9e77e9621664b5592b5)
(pk 9 26 0xe31b60c24ad217fcf6b73ea5e36d3865b221ddf64b90ec81ca23b25ead6a44b3296374c6628243d6e7cf0a5ea072d9b29674c64d42907ea0d9c44bd4e5bff718822943c7b372b6fe22e56ecb6611efeffa22e30520e40dd6f4b33ada037a5e90bcbfd5b1cad317cd116b45a6cb130a5df1b5ad2526cc5d04a76b6dc568712445aef9b9852569db2c71692d1305233341b3b2e38fbf9f946bab69894cec882e2b12c32a3352a3bf949134446de36184a5667d1bd3b5a0a4b4e6df0bc1a2a48852422d05cb6c2a20ad9f0f4396c472de8b0b8c24bc1fd4e2a2496146e4cba5a892668b48986926120d418a86ce2166b8cea5e123705cfa62ceb16d390f49834f4fae31b84ba5eb4138643888cd312d7f4fa7bb3f617834d90b72a139e0c63ee7d6ce03485230999ec4516b8bdb3bd9f245d0e620992293a2f268dcfa1a3dece090bbb99e55bdd38472de11290f94838c9ad472079ccdacabf988f6f31be7a8cc4642152564df52adf47bd9c241761128d7eb25b5)))))))
(br 160
(pk 6 21 0x5f35419bde27e8f4a81e6b90c368351699165f0d6c865b388c06d1db2cad9a3de8d5ed35322d)
(br 189
(pk 9 29 0x1a819ff88fe635b72182c6e1a891acdbc825b5b27fcd3121a3c82dccfa7d934a758dab65e2f58f30931cf02c65fb9d4dad9ccf35cfe30a87f79dff3fe6bec9b4e30b26bd70e65750ad9710eee2b3ab4c16fb6ce9ba70496a45b6743b5b4d1f799f62382f0c6a2b6265f1268c88299ca4d2b3ae38b7cf05892f3eccb3432622300e66b53ebea67ba9ccaefdc6e1a7e0db34466a753f0fff741c6b866957ecf21ee6437d8dcaef40bd35a94ed584ba743b673d33c242cfc179fa8c6f72570bdbc6bb26d08d470d06b373cda69486bf78b1e0e355f11e88d4bf835945a0e2d3638d6b59922c25c7bce3d6d6c9f87ed6b3ac712c8b479bcaf1db4de304ae193f5357e5fc2168561ffde54aa9c24092b0d0fdccded911c1613728472f5caad4e0d2ccfc3f910a973b295249bf3cd9c56320c9195d7e5f83051cf9a4d1be327e456d4bc6fb6524ae4d35a72e423d39b9e28fc27e126f06e6f6ae6bf2f9978dec789797c33a76b456430960b95e2f15b2bce75479ad441ad4fd25)
(pk 8 28 0x1e45f2488e694466f7cddd7e875385e336ce0fedd84c547f9788f4b7e51cf31ddd4796f21b51bcaf5fe51ddf92b1685ac58d6959b3ae5a9bf324d8b766788c5a9dc56d98b5331e1bdeb28ad4ecfd928e2f7b0ac14b59a9a6b6a0b548bc0f1992bf62192d8e357767417b5bf6984717f881ae6549699d193f2c597cf234b471fb6637c78bf2f05becf20d6cc7e8f1a9afe379d06239db673d89c914ff957)))))),
(br 104
(br 159
(br 115
(pk 9 29 0x132303924eebb057bd52aa2cf03171788989a64d6ef9b2c7bd2a31193dcba568d7f261d7b48c56e671156bd110f31b5d933de017d6c56a493bf9e2774c35730cfc8bc667c99e76c985445e75c55e3f5296724e4dea5b3997f66a46071ef0f7182ae1c53295294ced9ef9dfd515ff913d9c95ad99f13364d42e618a5db85f499ddbb86c78a6cc3c1ff5e3fc8765256a796ec3df0d70c4986d92b56eefb5affc58c5b64ef985af4f6abde80e15a99073b1e29164d8fe3fdaf6a925b2362dadd1456d2e0b8c0e0aaad21f1f8b15bf91f842a6c6cbe3dc4bd0e7dfcfdb11135ed2addb750befdedcea8e4d9a2317ac73f32aef85682f6e551f81b6dbdc73e377bf227cdaecfcfee3df5e26729ae83b8dad6747e192be3e655d95a55c3d708b248967a6c6ebe76e5f15413096726ad567ed887903db86c15b8476d8b3d8ee3692baec2622a752a06ede4c8a7e357591)
(br 124
(pk 9 33 0x35e5b8439ae8c4443e2a9dce2c3196cd373db8a1b6262f1818d3c229feda44b627dbbdc735bba8732d9ee0c7b6de5b93e0c45888d944c3735b8224ab119c50c9668e4d4ee7b9afb70fe4ab99865561540725454ba157285d8ba661a7ee87b9bc7e2432823331024d709769a087f355bd7b0a7527abc549bca34a53fc52290fa8537c171770a6efe44f2f501caf53a22ed9f9d40855d5254d585a68f0c95e6bedcb36a9cffe30c55143c8982ee335ede825d19a7c4d4ea54af3a96d062f0d9b76e2dce7b7233620c498573379adff049be1e7fc08867a90f1f1bcbcd7db8e73fa6c9e921ce0dff4d85d4c90d72ffb545548d106365299cd3fc53a93f49168c8aae16c88c3c535b1d466f95e5e66b21417c503b20d96fae2ccba419242ade0d7fed7bdd3c15044db35478aa7777974860215091bd2775851746c22e0c365e10e0cbb6e950ded4f93adaf1af747e63aeb4c5dc900e528ed9b618c7ba0ddc5db71dd6ee60da89cd17146193dddd450afcc45223f2cc81dff6bcf775d2a3fc21f296c74943c3657b8f544f45a393)
(br 160
(pk 8 23 0x630ad4c87ef4eb14de0386d53b94d9e496c8ff1d29856d14ad1273c3f6db2a3931e9ccbf364bb4c916b1470af9fba9984ff67aeae81e7a6f2ba8864877735aeda682cf1fec7621cd22ba5290a2b5325f4167aedf953ca8d6044807e1314f26fae20dbcce52436679176e65c73d3e714db1de2bac326a0106d0f73aa5b9ee1b313d3b9f3d7abc61444eed78fd0e1bdb3a8b72ea1f6e0cf4dec7010b9112453e8895b77fc61c58712091ae8b54363d585d73a91622e0d4b261b6bcc3fdce1295a64507b1cc20780a9d22d2a62c721b5e9)
(pk 9 28 0x288df84c5c55b88bce4db2f719d481c131ff1d7df2f399117a4445e8f1296633167594a9577c81daf43dc76e51d53bd9ce10bf3cdd7fdbe4c6bdbc9ebb4c95bd73bea249a7a54aebb2142b5ea44eba45b5db3c132b8903cefa68e47a9acbccc5ee4c9543bd7d07312ab5103aecb6c2b5546d935a095c16f0aea0a6dee6604dbca887db8ffa7c989ef76ab0aa32bfee3dd765dc3cceb54cab4932ecd4c492ef86e1ea32b93ccf9b3ab65be3bf84f747ceabb2495a4337d85412ba8db2049b0bcb7932b9d6fcaf82c6bfba24ae75a0ed37e70dc59bb8e9115abb1924e546a9362095d924affb9771fd78efcd8c53fae176719bd6e1efc8dfdf1264c81d6e0ae795dfb896146f9b0668530f5cead97310fdd77caeef5de91861b5d93db27bc3c56a4c9e7bf7cefebbf2a93a82408274bd15a7e0b6ce4545e251f055a79e330775b6ea65715139925224e449bd11d7b0a752dc37df137df2dbd26d3c6bde9f82584f7023dd521f4617a9cd7a5b3b6af))))
(br 167
(br 137
(pk 6 12 0x2e0207257b3cdf6757f5182f4dd28f75df956804cc4446d9e2bc54ae43bb8ae0466248a771bb3d2a917e5b6572d)
(br 153
(pk 8 21 0x16ed69df3f2c54ba3c17258fb866f3bf391f73a5fdee12f5e148dbb72df0ccc7ba546e9bc63b8c8fc5dd9c3114a83cc864d6ca2794a4ba5df934a6ef786fb3932290f4fdd4c2b79de35afb745f6268fa08fcb4358acdf32dd479a533569869941ce6dd0c9dc5d35a4b8963bb14d19d56b5a8f05ce69a62db650cdc45696e125fccdca74fd1c94a4abb8cc372b653586ffb9bd1e6cf8722f8c93525c3f4d3d493d795ac3612f)
(br 164
(pk 6 22 0x737af6ddd713f3f4a115e6d29512d9477fc97c0f53a7f479aadb1b2e6ee2f4a97d1e9fd94debad9adcad)
(br 161
(br 102
(pk 7 16 0x1636ce5f269444b2f82ef5f7c503cd9f0cd9ccc5bad81ecf77d34ccb6b915b29dc0f5bbbf152224428565c911a32acf77cd6a4b29debe6ec26ce3ff269a87f7afe9135a0f0968a2a1ba698c64cb7c953f22e18bf866c370de4d17f7)
(pk 9 29 0x47203961548b5dcb0384bb1a93133f2172eb8c2951afe7b8f5bc9b15254b49fe1e66321911312a9bca2f71fea39abe3df54ef3bf0d38e63f7ef5fca15ebe6f18c7a8c053f94aa7a5c258a95fef16a1d04072ee5d69f580c15910fc9b7d4d43cde8a994a9869d6e2d51b58b61ff8572bfa6a44d661372454e924f51ece5387ab5a45941e45cef439f88b9bfe4fccd263313fef70fddf2797c5a334d74b20771ebcfcb7c8b9171af5ee348b673ea69f9be625d51abc7ea6cf5636cea33667ec504cda0386e7b854c5230f57dc3eabe3c0389f92504df541b19a9d951e4f18e977bf716ba5a0b786f62d22d1f9f7291a53b86fde5d7e4be8f37ec93f896ca0303daaa5daf5381096a5c3f696b439f90780425dcd43e6b5249bdf65227f77911df6425a7fc21249691ca7fd0f3d12c2ad9439a87d44132ae604cfe436127b65de771680b4a5f73e946c0e4d9baf82d9a7db788ab438e1e8ab94d127164284283d363d33538b48bb38f575aaa32b))
(pk 8 30 0x3bcefa748b390fdacc51efc8b40695656cadc6bb5e624f7e51e955b92cb75f51877eb522953f67511690259d54a440e534fd4bfadf3672d90a95e9b5b80d7403a21deeeca7e6b0933ede4c3b892566a6d84beca579787ed68d69b4398a4406ca25aea55af155445ea521e48a9d9feb77aa1ca795674df5ba7f3bb2a3cde5f01ae890bcdc556bd87fe6d80caf4ca6c03c2d9518cc5a29f6d9255024ce7ff241570c9bf48383c6b1550e9fc4b0fdcc7aae2620302f9377c253d103f8a04924f518dcdfff3ff94c99124c517fc5a826277359fbf2d93dd7314e6750da8cb66f1bcaece413bdb3a6c5a3f6bc550ae49585e2aea8738a9aefafead)))))
(br 175
(pk 9 26 0x32464d69115be6a74a8567bbe6372bcc4cfb529a3bf7c9b061bbbe8a2b166b6173bc5699d13520b98b29de64df3f37933224c9698e2bfc82babb636ea4ea9931279dd22ca69a9d5afcb1c0c0c9f8170aea4c4c6ece4af37b5546fced810cd521fd764f179326ce9ebb2ec08c4dae29f4fdc4a8ca91af6fa710e1e28c52f22a96548905689ceb58b62ffdc6fbb264d9c0a789e6f7ee2f3702f47ff0dcf4c59f584a9db4c88625462a7ac0f6382a96ab4eea319c89b380849ad46916f88a24154fede990fea35d9466e16b13674f28c0984c46407b1cb7226ce1bb7d323f0ca69ad467d15585423f9dd19e7e9124a7f417cc2a579dd4e03654a934a98a95219a604a2a9d9cfa05d44dc6b10ff712652b644d334c4aeeea949930855dd131e312b49ebb20fbcd65f65478aca2242dd304ccbf22f22cef912476c4e84d126dc519979c5c055a7305c130701e736b579b4cbe6bef22937766df91b935bad35482ef49a61a84464572d47ce7)
(br 183
(br 153
(pk 8 24 0x1f41fcdf34f46fc23bcbcdc3752c2fd5065371c370dcfd5a47d6e37e31af2b01a544e8ad09d5d25495d9c7d4d4597d8624b98b66b9f71cd79f5e8c584b4a3b6318c7aa64ad1bae46db5d80ebb7d0b654f63e716e6c2756bd876e716d9c4e9b623f6e75372796de70feef84eb0cbf6431e3efa3597a4cf5af87f3663a6e54c37335ee312caa63bd35e376a975326f2fab4542f23f2617cd03c2f195c5860ce116f1c19b719c4675e0ad73c58647a8c57daf6195438cde4ff72b48889dce42d2b67393626caae2c0f0c8fcef52cd199d42aebc9e6b26ff72b45689d15a06c783)
(br 137
(pk 3 3 0x3766b641bdb)
(br 133
(pk 7 24 0x1b77204c9149d21db93c09a47bd3f9225a01b5b318ad7589626ffdb27710ead0316c7812b769c393d9e569065a4312fd647b109b23b3b4c7356ae9de5e6dcd511afbe3e5162251128301ae55a7537aec3ad5ae621d293e911376c8ad6247a0e259763e29b08a3ed92f1757e54913beffb3e55762d3177f00c08e66cafe1)
(br 161
(pk 9 26 0x18c39dcc4c3f93ceb5188a179bcdef2cdaa5d1dcc235c7f917c336dd84be459f281d4e612f0fd898faefded7ec824c4cc41317df70dcba1b926693cb36a8b4877f024d92f6119f7b55af2071b08637538cc872d313ef62c376a8bd7f3133ba9d14a5a4d9d2ccbbb31de4291f852116398aec88c55fdb3849d65d9924cce893d3c4c9a2d8a82de18eced519d1334259fa6cd5370fd6e8f539dcfa75a8ca59776628c88a2e6a9c6fde3ea0721cdf949dec5ab477cd37a65aa3f199cc6fc66bdb21bc54d3e86e7e1f89488187e27c9984dc7ae459d121bbeb8c2f0c8aa7a7d1fb3b2a453edb83f990927e39b377ab454c2a4cce8951b8cad2dcad9a33db0866fa2d95d9cc7bdf4d8112666198d84a4fc5a638665412ec4190206f0954e30bc0a8d6f9d1df1b154482dfee253412e3ccdc990447e59a2636cdcbe9b3eb8c053cc717534497d3f989de4435f9d45c4b8d763302209fdc3f93cb36cb55b3189b8fd5adf)
(pk 7 22 0x127b63f22d9d35895c90fdac3243025f36cb4c944c02ee01755fe4c133101455ba69167a12c25fef0d7279477974d6459fc10337795ece771559644092b0135d3992db19989d4ee4c90c667702caffb64df0c87fde7ac23a96c7824139267edb5e8f444ea6fb0be9b3abc4f479ac0cad)))))
(br 95
(pk 9 35 0x5e88ed9162b0cb4c0e4a53f35f7afe1de8b5fcfcbe62ad1b67fb3002f05aa7e13db8f1dfef7e804426011ebb661e04ef5e6bfb8d1e0039ee6fae84b97f5997fce83f16a1e492a8f37d4e0bafe7b86cb3675130fe4669df31c240e75378599038b4fc3a9f8c8320f18c66f9ee0967e55648ef9f8bf4c3fd784f3fd9c889de58cffbeffadcaf354726087927e96654e224bbfaa02d7833d7339168ffbc5d40ea393719986bd4e203df1996771b5491735ba890f4d1b3bd13db1742bf78643726eabb8a0928644c66bcdb3379ae5b6cfb6ff8bb262e8c808efa295d94a2929a3ba98930e313c35d32c5c566ce0435fbe737ee8ac326aea89df23b67e24122ea2825cd72d9d2bb607825b683264f17644de5f2260604ae922b945ef6cb67278ff35b5e48bdc190248819df953bfb3254bc77a195db2ffadc17155b301cd15bd73789d26ce7)
(br 87
(br 115
(pk 7 19 0x1adcf6ca55b84e9deb38896cdd40e52c6213b0f04eae8619fed84ed4977df6bcdb5b9895a52c87e10224f09deb9d730f7db6b72ccdc5698fdecf4a9131b8fc13910ccffc3f24dd0661e2b2b4dda9488fd92fd)
(pk 9 33 0xdf0f75f09680ff113137a94ddf155af3985547352c907f618f07f1b14adfba6b097de8e5af41c558fa3c0f52e6f77cdb02157389cca535f5cdb2a63ea73584c1fe2ddd4a8645564bd10db66ec7acd462b64669798fdc90b76cf522ba45dbe0070ab5b6732d9d6b7649368dee6143ccc15aef2f03cd725465926b15ae437b8b5e1beb836ba75e3c5537c6f7b9ccb354b0d23b38a7568cc18d7675a44af1cf767382dfbf086d229524416f1fa25a0fe053259c44dec929cd5196e6673dd16ec7674e78a309259e99cbade9a4ce1966b747a440c30aebae7b86e1377ccc44517c27537c1339b6e3c19021b8a4db0cb5406333dcb38ddd7a24d2f11729436bcc376954e713a36dac4ce1c722979d544e635a3f6753a0aec0670e38f7d9cc34e6b0de88bfae910bccd625b746f112da1f6c55168e6eac2bba907a2977d22336dc3fbcc2026ea19675d9d77377903ae8cf879ac2f05574b5c4af1f7ffbca553985ebb3c81cfd77ce66db5c441fde82fc29bcd3f))
(pk 9 28 0x1c6bfb6741c553f61515ba8c065f0902e7e629b445845fad539355a772bd9406ce269456e3808b52a5f0cae8299f8273ac350a1fcd7bae2a4c5a09493dc1b7a2db985732a3678134e26299155af6a9661fc2d934df7c2b4b32bdaa623f43c092532a971a78c6dc1904f78ab923bead678554a51f4446073103c32b76ce7aef0db5488cd7ee126fba16cad12d38f15aef17adcf724cb64466b670b70809b9356eef9cf8c9371e183637619ebf75ba22fbd706415e9fc6406ad04c6073ac4b0135989745aef5fd074cd4a55d705c4e87d5d01312ad04bd498bade021b97c04b456b58be3f2a8ad838a937d3ece6cf22367dd9534d4e9fdad0d80adceb5195a5d154ac432bc372d0905a8604c4c5beee75463ecfe323e8efee8266f3d7cc044c790f24c7ea25da710d6c3d752ac32fa7f5b81e6b7cc32251e538b4a7a1fbe8ba133101ef0f69c4251ef99ac0724c7615b95a2f1bc3f1ae4e9c4dc6bcdd26f4878dcb3be6c39154c432027bde8f03326c2ba1bbe8bbc7d7184fa93479777487cc9bbc60288ea8d2b2456813dc24ba912faa4f5151f9c877e3f08efaec655aef2e8be6e7d04cd6549bc0c5d126cf229916f1f2b13a67ff)))))))
(br 124
(br 110
(br 102
(pk 7 24 0xb76577c7ab8c8fa9e8dbb647e148cdd76bd7f378e3ef5ffbe121de2a0d346ea31f32e0983f9583fab41adaefa85436d98a6f75c6e65da9146aee6ba3ca82755c8fa69347f71a9d631ea922bb8dd7368ddb249c3019dd1fb0adb35bbd5df15a8ea7e2cdea6b85692e3d4e953cab07f2b652b9ae441fff7)
(br 84
(pk 8 23 0xe6ca3fd168f6203975dc5a4971d91f92d25721c9e56a75c52239b6da4ba8f51e5409773f365c4c6dc3d12f321e28429ea4551e5473dd0d68f12df29c7712958f9ff568261e45d93dc6e7520dbd4641a78adc28128edd51b25a47ef59a6ba6b67148a9c948a9312bbd1f39a7f0e94de25944af99dc42bbd574456b4aed9b66e22cad3a3c7f8badda324f64a74f3ab528c8b618d5bce7d7)
(br 158
(pk 8 34 0x313501826ef9a10ad6846db652d409d215e4df198fc068f925941ce7f9eac977e26a231198ec43e49d1ead60c62d2b9f20b81e92034ca7f61c9bd4130f5d347c57eb17139b5e2c2332e04b89247f0cbc8b5a0351118ac32d3b0385390a2b6552f521b4188fbd45be503e1c32e92d6e0387aa8d14deef5510188599c6ffdc376e335471f9d506d202a753fa3cd500e5fcd50e0f05c3223d3fbbd32dd73ca1cf2c8856de34d3f9ead6a8b5b5c6e819a8dc2bd93eb7f539a60457a338ee211c7ca384c3765c6ba235cfe19c3)
(br 90
(pk 8 25 0x1ba2b64bf2db75f2922e726d3f799dc6399fe1ff34ab01b4d4e7eed7446cedfd4eb96f2213007eb0ca1e8721ea663876b8dcd68ed224285b9da9c6ff98f8ab2acf524b807223b73484544041953a3f5b061ce8e13add1eab30fafee46de34cd68e7dea91a2ad3683f9cd8925c733d51fc315ab747d266f07be14de87988b5346efca3cd6faa1dbaad3d656eb4567d6dd926bb60c89d718e707af)
(br 64
(pk 7 21 0x834520d960de701eafc5995aea74902683fa96f460e70e66b4b96e76ffb5ecc62bb8a54e260adaeb7fdc837509236d79b8f5a49ae3f88c4999c1b897d4e26fdd0f35c43e14eaff9ae2b11c5c301e191dd1)
(br 80
(pk 8 26 0x14445f5f744b6e55aa512a8ca5973d66944541a891564b989cd6f143aedeb8a1e1fe54850269774a2289c36bbd63738e8c12a2459bd4ee9fc0f558aaa764ba48d676091ae99c7ec969779aac6ce49c96715c6a747baea3fdc121d979825e5ce688bd574b0a8dd864da3036e63bb73fc6ba68d76c27442b8c6e1da4ebc2b5b6a5d46371dcaa7f1368d6e8f49975338ccc38a2145d95381e8e1df18d5071bb7b58ae4413a5d2ccde4924f255c7924aa436c3378dd152659a44d456ebf64379866f129a4db7dd2ea8c6ed92b8d727ea1fe793ae63b1cf0cb7917d4c38a13)
(pk 9 35 0x1a8cea447f066ab8a9d85730fcd7654483312b49beb3ddac911fc048309d64b65bab30d687b8a451e4973e4a553916190f5245cf287f3b81994f5c24728c99aebc1d97084598c174fe26bf36eebb0a6d1576d4a4666d49a8e6f985489fec86dc6152689352cdcc05cef0677e56e8acb3459852b47f0e693af1a5fd43f757ee1dcfdd2a557e4172dcd4d2c65223be98acb7032881255ad6994409d298dc443352ea69dc04df4398e535ef4a497302e499fcd7142494bb2a1a699747bae6d73b1b5c32e87ca2aa7f479abae0fe0e69ac2616f3403833bd97b882e9fc65c08d6d5d737a8aaa70caac8b3b8261ce28dc56e733706dd5b2901de63b3bbbcb3389826a30655a8e3cec839d872908db856b98fe5be14a535855fa90624d790a2dd06e65bfd7d61ce69b8e7637ee7f883ca9115556a70c9df01c1a96699327488b0baf732c7c60262ef00cd68881eddff2dc7f6726b8ac3927265c429b451db3abeac97ff6437ebe1865eddd7693b808266aa3ac65c62b2507460fc484e944dcead9518c9878329483fa9ac5d64dba8e15f5d5c0175ee2358d6c51e9fcad6553864ee5735ec63b3a5419bd4136bc556f0d565db3713b9d2b0e67)))))))
(br 102
(br 92
(pk 7 25 0xd62d6153f5c4aee893771c6fab5944a358f1ddb747698f29e27b16909d0df373ca6c0801569e4244af5da9b82debedb2b4da42744fc912a3d471088d5746d3f19db70abbcd5a60ab6aedae6e83198798cc5a44b1a999b78e2565308d3884224e5763b7fcad28e898074c5b14ff8caa2874f3b86ed44b4d9a676459772a8a6ddd6cfd424b527fee57)
(br 64
(pk 9 30 0x3d1c8770789f72df76db4a97ef561d7a3d528e5a4f931e9cc30b9d7b930c1fad32e61a2c75f1e1c4cfad9a7d4ed946bf7c1312cc72b0428c93c25d4ea1d98ca54cb6d861dbb87ac671c6dd39f9a87d98ca506e767728ab4eabbeb8320ccddf7d698e0f26c7f9419258264d87734ac4dd6842e54384bea334d831b0d98d7f35d17c58dd159f2a5c640f419bb7f30c26db0910a6bb8c4bc9033142595d7a380586dd4cb8cba2b24d86eaa735db6d4278853e5c6d952e6d35c4f079270cefe522c4b3d48ab7403a971586d4eef855f53ab657637073ae5c69b0ef8b2506deb4b30aeea4c7e0264ec86eefebd1618d76ccd839c6fbaf7275cac37771bfdf1ff9aca5b4b7452e4df8cffbaec38f3af473ae444089b4fdd4fab260ceba8beb772a3753c18c7e1953f77fe36e8ca8d5d4933aa55a58e82db3165d2b466561d61e0cc9d696eda51bb910cb77c68371691031a4d3cd7f7)
(br 84
(pk 8 25 0x22887c53d2a7c4cdabb79d854f3ff33b25ce31209d574d228afaf43d4e35efef5b25c10e4de88d74928e5771b24d5ba456fb2a9c8b845dc587935aebf8f5368fe6e934fdc76306edf6da3c7a963023f51cf3d70d712e38c79ac951c9ad7871b94fd72c6eb9ea4ce429777f0904b5108847c3afe9375c76833b8859ab915a8e10bc6574593545af6a993060e4eaeceb1ea751aa69e4ddc6ce5970ca75cacedba493cf165709d6d927c66bcd8d547611ef50a1b5394f475b94b4799775db2357543d072675f6c9345d78dd37bf85a6fbc9b4933fe88f189117bceef3a0c56d79be3f9a2e74d5b916db5d87fdd5695e5451c8b36b48dcad5ff6cba24e8a8e516affaecdae332fba3ca690a1589d1e4d51ebb51c48257f49916c73f36dd609d5791)
(pk 9 31 0xa737a8e0af7b58a6cf5cef52ce2db4ebc783b40381ed7a3db70ea7351ea01353caa5af09d47bbc4b539bf5aca2b75cda74ae31b6453cebb2e27dfcd91ba3b0c9aa3d934542b5e6f719d2a45953cb3ac6fdd36bf9162b36fd46f8da8efaba5a3cf22565875fc2a990db0ae358ccbb648b3a56bc56d548a55ff7ef6e5127b64452ced9efb77e9437d8451f44b7eb84eab4a2512d43dd2c2928f16fa945be4593044e957f2dc6fc5e31582746cdb344886dd7444add9369d2b295bb8cb3ba82755c3c91316b0ad5dd0abf2d29b48bfe490db64cbb5e6d09dbb10f14367ee9271cdadcdb833ea9bbb0c0ee3371d49437125709d077badb090df0cfdf8f240df4f696ac53a86f1cae214da65d36bfd1cd7a0c7e4d9de295c8fbb374ace3376971656a2c373ea2bc564894368f1bc384c88c391bb5b2a6c322b3bbf71de6e359dc331456762ee49d436576a24dba3b15b6daa6cea6d0dafe775b8089ba0d772a031a4dc5a1e82bb207618f3af0dadd366d3a854dcaefdc2747fd7b9))))
(br 90
(br 130
(pk 8 30 0x7aed87f8e55b9a0e638ca0806d451e663cfd36ddcd3ff8d7eda68fc1c44407226374dbbd56319758e777a0b389be9ddf04d0731f6cbaef0fe62193f2ea1b811d4b4d7d147a6ab439fcda93292e36ddfc777eb892fa40cbbeb4db0195b22186d51f3d492e1943a0e030fe776b44b69b4a94d97e6ecca432760fd5a39e935a097456c38ad8f4d639cee51c0cfd0c9a8edff29577943341b65071fa3363bb9ff37698e7760ae96d96ddf4cbf26b13a1dc77a926719651da1e7e6872e61ddc892b736aef1c01fcc7c6d3728fb653a192954b8e71f5ce181fe871388393a7899df1c77df2e4a7ffb59ff01e6e291dc7763a6f5a3be51db25cc71b896fdc7602a3b5ad819259ae88dbc71ad721fd0e37a7407221b70e40277ef987ad1d9bd53661d2eca25bf7d3dd)
(br 95
(pk 8 28 0x324eed6b6614925c899a54577b5e0a73a23731deb5623f161d7f12cd344c5b8ea5c119fc89220393b66d8fcacc71914702bfe932432764cbd607a0ec703073dba38b4c47a8f348a64a53588d762b247243f3b692b7f2790b5f92b5a6d0faedff559dc04e2c65a47627453a8f26a36395ad27971c783b9fd5fd43f3de7ec948a9d1ee30ef73ce809bed7b8c55a9dcf5a598ee875fc338e15a2664fe51fb7345687377119ef476f)
(br 81
(pk 8 27 0x2ff8e2d368dc69e3ed9cf74773b31c96d68327774bb8e73876c8ddc76b4768f69a19223be39ccc799d045aa731e3c0cdd6db666cdd2b35a731d8c8dd2b5f52747245521336f243132b0ad0712c5a7174e7784d926b1dfe456d1c3b398cf5c317ba995d932ef22fb65d1984ea455a41a3b2413ab036577a086552c72188d3592bfa3cc7777e5762b6e9adff98fd70ace67f82bd93b0323df6e1d1f9c90e7a86bec92c47819dff734cea75c4ebcb1)
(br 155
(pk 4 6 0x67bbb625b4cdd3b3c877d7)
(br 74
(pk 9 30 0xa97e71cc75ca7f4db0c648fc3a94833ad15b4724b8870fe9b1912c468f80bbeba6380e90ad25b1e3c1137e4da930cb8e9dc5eea7f31faf345fcf745c7fdc558c84bc73f0a3ab51f8e3f6b1baad3291975d1e7c9ccec07f2b5deb8e5b39866f9314d8fcc725bf7dd09dd30324b581cddef53135d36872958e74fe2b74cfca4b84b3b18fbadf76b4331cad1ba25e3a4df96fb94a49747b49cd36034f323121ccdf975d323f4d9355a2d4fe0c9d947d3377f715b7f26e982398c4642760e3750f8f2275c046603c966ee9bbd487097debad0634d98a08c66447c870e834731c8c69a7fdc1949729e0eef93404fc7170e1975daddf728e876b5acbfbf74db5b23b66d37a3e6fa971fe3be6374da1c3273174ad69822b644054e996dbf28f698faaa4c4cf2a75eb21ee852fcb4b1ce9348be456c1c2b4644e83fa954714ee3a0fd7030643b56b75b6ef5218e74ee320e06d42b68e3f47d0533a6dad3989641c0dff3f576528ecd46b2613)
(pk 8 26 0xf716cdf47444ea3ab7d262d1d6fe1fb689663c7bf233db71aedff2eca93cab4569986e86878d3d34723ed23b7e5767948b4d884b8f36f8cd35dcc8ad019fee9222743291fab43fefd39ae149bc56e7263bb85a2a1f84ea69dc5ac7033c8fb4729db7043d63c56b124b8efae34ffed9199ff36ee9762a479fbea01e936cae6da38c95a5b6ca4df54d79ddf1988c56bb8b4dafc8968fdb15bd71d9fa52bfe375d84c7d26cfcde62528ed26d3651684eb4b7414bbaa522563ffba3f31018ecdd3748877042a233ab5))))))
(br 66
(pk 9 31 0xab9afe8f77a6409a71ae6f9bdf91ac481a3c87a23d4a3812e4aa3988b6bc21b5df4d9eea347115ddaf2cc0544ea990c683f187314ca8ef8e34c06ef6fb60aad2ef7e5df61446125d2a735d8a4e4045bece4de8f0fc08f7a31b896a69932d3db15b8e4a69bb7fc6ae31dd2a1572a08b9802eed445e90abf9121bf565d52a3c2ccd59c4baee022d568d4e792e1872d5fb842249696da9d12569ce88d698edbf22d69612ea3df2613081d32571f0a1e374d9ee99439bea148b3ac75fe5af0de05367da3a3db622f1da45ad37ee6256addac6ad35b9132b4367c9cc9416b1dac8635c39f27315a337e48f4973f32ac77705c52993ba6398d79dd68f3c634e8acc39eb47f25452c3b503dd005744cb5db0dbfeb7c91aeae47806662b7f2bfbbc5aab7fc55697189d3f243ab4db335d984fc43cfd89b25a9511bfe28f0f37ee8084e96ef26db535ec304dd35e31f4e66ac2db29cd6b5bf763a7f5692ab947cd72ad12b8d6236de48d402ad6d984546a86357e764ae6fd7)
(br 166
(pk 8 23 0x5c9ccaa1f74b3be08890fec077fcea2b9d6dcef84c09f5c5caddae568263bfdcc935baf598db09efae547123b0aa7f36e0e6b71a9da9346cefffcefefb992db31dae1fcd7ae1af57ad3af763e5cc8381d10edb6bb3f753a3b5ceeb7839c1f726dd8ed25d352b47736eacd63e71c06fddaf718dee7ba35eadfa87379a3886023b4d7fc7137ad349b4b852373f2d545df019af2eb7b1f7448733a531e6d595a092efe436573ac73eb9f9fe34b1add741dae3fc09ed8d7e3638137326839cad04d8ef91f2fa51d9df18f5f7dcab35d14dd37890da3fad1aed686c0c6ef7ce66bb5aee3af34cb9d5c68f26eda280c6ecdc9b713fc563b5ab701bc9d3dcee73379970d9d2baf73339df3bead9b156c97e76c366f2b80dff83)
(br 46
(pk 8 28 0x1f843095ba3f7504f2db51c0dde7509d28eeb807baef41c4ad3538aaca9b6f37c6b01fe4c7c07338a3d4e75b980ddd844ebb7975446f6b1ac946b54c844cb80e77a8f56175d25c83a8e131dead70a4f737b09a589477496de3dc86fdd399d713ad23f3afde5c9fe75368db24138a8e6b1ea256e8d7c737d92eb810fce3818296b64e8ee6ef5cec1235c4eab8275d70e71cc2af5e9715a117b6671eb80844f6c5acbb9896016962e7ae49a22b74c3ff1d923cb595c13ba4ba013bab3ae3bed9d76b5112bfe1deeb5)
(br 48
(pk 8 29 0xe940dd753a82a97e5a5b6d33e58500eb952ee32b9dd47558928f1692c2a772677a5d6adc36eb8eff952e6adf702e25c12c0e9d0973f8d60e32f725c954c249ab731ad108a8a8e0c6233baaf01cab374966b71d9c40369b1d3fb8caeabef5012af01c037a53a5793ac3977dd72945500dac38928f167a6ab63a7f3d4d31ea25019fe006acf9338bb957aa1f730182b84d4a5c9421177f2832fdedf7d688d6e152b94ac2277651feab155d769632b7de1c87c9712dac00c96ab69a7c4d0eb95b9d2b388f503fcf5a5d85d743b2e29765f25ceee63b9f2b712ce2699cd2d44aa34dad737a522e03df13)
(pk 9 33 0xa73fc50e47a8fead72a39355a030fec935f5957dead7adcff192e7fb4b2ade94d3250f55c9bf2a1d8456ae476553dc4b730767fb582ab25eacd2d21112d84d6a2c799c2a8d842275c6526a2a9a5722c489cb786512e66b75d376c599cdad64b9bc0c731b26821fbafcbe6e756b9359744baf4e009bdcc944ce771d8d6ad4741cb903155cd92e1ff09b66d843969a395d34d6231db24b38315652d72c9c5f36c84eb9a1e55e38f9ba56b07f5cc844d6e4b9c63639c1c51ad33b5b44ab2af6edc9a033276c692374830d8e2784769fc55733aed6d937d2111295ee5466cca1bc62cee09d59fe0ed5677f5a294ee95633d28df07ad7e2632f33adcb9511d954368704ecd9ee2593659e1732ddac1ff1c211be2604b1292ca4839b0e71dc6f521c422575f13c7c07135dd7c4c8b1ea58f7dc3f9ab8caeb947cd2d363fc43e3bb2fdf))))))))
(br 109
(br 110
(br 84
(pk 7 29 0x1dd142759cb0e4aea276333c9bec9747c42963a161c4a09d87804ff17942dba9c576b3dcd71b95ea390651d5dbc1bc8ee2cae4e4bec35c5b6f5b8c3615c33eb154d78b631bcdce3a70f787b7c4ab739b52c657a3)
(br 66
(pk 7 29 0x1dc4745a3b0a3f719ee6d7d5ff22ab88cd323a4473b76e906428473fd4e6b030db6e81c511e541ad5a838647e06ca7b8852b82eef6a47ee23580f214091f399b8eef5b2e43cbc6ec7c6e832b8fba2e9cec932f460066ea14cbb2a1e6bc7cb191f52ed703d4ed6a1eab35a452a4739ae2fdd5e456f)
(br 205
(pk 7 26 0x41c76013fed50751cf7fdc92b886dbd1f716a307f9278b03d711ea9155922d769cd26ca9185edf0bdf94884edbb29ada61915522956bbf74ce3743c6a7fc0dbcb76faad449a924d2f1afc637d1cfcd19c636b891c4d3f09d1bab94608e1fea2d704e9566a546b6ec39063231f99adf718472f0a8dd4765c83813a4fff943a9c7fe40e4e709dc2cd3eaa58afaf5386b918dadcdf51c2a3773)
(br 64
(pk 8 22 0x1719a7fcd2f0221d85cbe1fe36957ee6a2cdccd6ab839c6f43908e24c5a9039c057adb8a495dbef0f63118470f0acc2935065764b95934642387a4bf708c2a5e5991e4715c954e53865070328511ca87749a3f165b832a74974b2cc429eefa854ae730be1f442f1974999c4afe44e8275de4dff92a05633ff0f0d82755d477d41ff360c6e8228883186e89ff6982e3d44a5f6bce6577ee95512cd0f1cc6df58f0fcd5baa3b2bf715c7f068a99c0c8a2ad7)
(pk 9 39 0x9ad77d45ba1c8f5b819aa1ed747b67a68774b34f297786cd5c5b6c6bc1906a588b9fc9ca9daf1aab9a5894db8ab79a01847599b50405926a3f377295ba1ff5732dc6a466b7d459b2404d436470a9d84639bcec29ee02252fba59bed7a29ac2ab7369dea060ac195dae1b43d1cd13f701e0384671954ae23a5466a15f59124439c23a2923873338274f76f2ac23772fb5a6a6f50a95d45e735bea6ff58233fd15880ecc671322feefa9e94d2cde079736937d0734ae6b0d8e606d75391c41ccb919d82a9fe83450d9be89073bbf743c2afa8ed3fa9d0e031586bcd2335f1608c066d37b5ff13013238556bcce1d29ce6bf72b97d07eb2899d83c885780e0e7b184657559970d9b8019df8c9c9aec3937a9ab5e3737dad3fccbadc038a18c0ff47b5d068a4db7732286319799c9a1cec071aede6f51bac6e2ee2511fe718362a99d834fea71295d6ee6c075107385541e44df24567343fd14aebe418630cb9ce6dc42e8ba7eab03cb7dd735128954048ab33b069b19188e078ff0c9beb79b0f0cbcda148a55c1952ae3337a8aa27419019b922de927fc3fccb9b40f41c05566f5497eeb751d2a2395e8c1b8635153a8eb74a88e572f)))))
(br 102
(pk 9 31 0xbe790952fa1ff3ba3f1b41135939c264c6db9a1d8a877fc8ec21ca73b7c4d0e75726865b6b33fe3b36dad4ece810fd5e167a61547e90095ff7488b7a26f11c4659826c224c643c6fcd379ba2a6ed4b668f316db4bb8f3429b6045f9cead0cf3b3755e7ec9369bc6e82b72b9ae2bb77f2db693d15d6e6dc3c473684721e47d0fc972324ffe685f9a5761c5163dd513d6db48af7876775ba28dd44da5700bf2ab4a93935db7429efd41bef63e3672ee1fc3cf26b9be5d4e76483bee7778c0b499804772d96f14de2387bcea2239b4ae7b4738d2b0f272d262b18acee2581feb7168afdcd70c91ce4d315f26311cdd6f96f866e9be149accca7a38c5064c6e51d229a956511d6070ced8445f9479ad4072c6faaacc5f94ca55aefdccb91cb63f3bfc615ff9637d6dcef8d8d70dbd098c8ede06fbeb79a06328c98ad560791323ffb931b0c9af48cd69b817378851bbeaca9bb6af1dfe310a6f15b844568d6df11d8c37ef177e69a47cdf1b925cd60f1be898df4c65f3b06e3b4c8554eb76196cdea7afdd9e07f7aa8e33576a23ff91989d)
(br 98
(br 160
(pk 7 26 0x66d66dbba3feb1da9d8e35cab28962edfd223d7472cd2746bc2d6d1c42a0df56ccad21947cafc9d659a3928fa44b4ac1c56946c26bdb48a3e9529588f41e51c1ce0447f974eb317ac131d9b7529512cde71acd7f9314e7e52a976181e950203d1f8f20e4335b01c4b20f632951e2b41eca2748f876d63507ee87b868fb01c476e89673d3)
(br 97
(pk 8 29 0x3790600b68ff6b34ad8b37b8faf26bda8da47ef8dfff85bff9eeae539ac6c1b40e11f0a9cfff6495a3ddbd1e52cb37186cd5b64e5af0ff58dc59be1e913bef1334b3bf1f5f13139e1e1b4c6463591ed446d377b0a77c1ff0657272f984b81eff86cf5acbec2dfdad11ee247ff13197154d4ad272079bd4f51f0dbfe40e6f1676bc81c8caec287396310a40e7d2b5a5b12f01c1b7e46a79ef832fafefad9df35b182ffe4f2b19ea9da6e2d855c5ff65c39cdf791b7083ef74a2a95ad33eba588e57369e5cc8788e5f1beefefb5ec2ff96c1ce7fcaa35b72fe576bc36b7734923e36c3c8fb7cdd7bb8c04ef6a2de1495489bd1e56924e6b76159cebc3fd1f7161b4881ec2cc6239cc3fdb7fe09d4e715b24f298e67)
(br 100
(pk 6 28 0x77cd56cdf4786dff3a57e26c2916e2df55fc05a6156dcefbe966c97735388d6aecb364bb98dc46b74e4429df3fcd65750a0e709d)
(pk 9 24 0x2c6f99751f61bf27d06c4ea3c4b10a23b08fb4e2b3ea556e2ac3ca3c9a73be6dd478ad1e960e2749ce496e9db983f4952849838aa8f09ddf7197d320c3747479e5a5ff263698d6930f6fb8edf309d518f4b6e4e7d9f7c044b358d52fc9bd85f309d3fc734e7154bf89d079f91d963a386fde58f667ff24abca44ce82ceb6d94ba5ecdcccee1457d1b4a0cc31fff5039c2a822a37d580eca4373fc8528510e4b1acc087751c1ce9cec9df703d5c57a8e0213a7d30dba13a58d0f2ab4ddf12dcca3abb7cfc876db499f927f3612fb743bce8096e151b9df1b47c477d442bfe5be15cc1bce70f31f580d1c33359077d7e52ad98dd1ed202258edbe07f0fdd778fbb6d26f9a7663efe55277addf948a3d5223c9736fe631a3963025507fff3dcb1d1bea7fdbc36151b946472c60adb9bc6e2386d2424fbf476512d7fc738dd879d9ff7da92aadb8b478f78f8ddf911c81df511896ef9dfb710fd98d9b32145d77e15cc0d99787b09fe51cd6fcb665d11ccb8dc4b6fabc24e0e028f54a9caf51d39f7dd5c53b6e1e0f147478cc8f4e53202437d5b3778fe1e07241f99ba4281e374e756b5))))
(br 92
(br 160
(pk 9 20 0x4ad1639444e98504db839ab5bf2274eb4794a834101695fd6641cdb5f04d2ac7513d66f7e5ad94a5a3907ca4c32cc5128acc4b1dbf714907a92bb59f8ad1fa8edd3795df94d1de988ac2ad30c6eca5be573f712e9a68daf42b76e0e41dcc99c41dccff698ed80e4912ca561d6837d27f73d69842254e1a9c4f74cec9737b8c31d0e4f5aa459a851badd7613aa265dd3ddc657b930d4a1ffa6ca63e63ae4f5c1ceed312c46dd0b883b5b4ca2097c37e260beb483b514454176b487cc225a0e59bf2fdd2ae38f8a71a96713137e4660bee86b44a34728e1b2a0ea586b6b51fa241f0da612e09a56dc6e84ed105ca347143e73b93bd5075161cb4cd60b9fe12a25d5a13a6f2482e5d2568e09a0ea56b82b54a7714a958f9e95dea45b1c7addd8e1728c13d63109aa4176391699f9d1c76ca05d5299db37e5360e13a3b97476c765dd9108f1aa1dadc657c3518a44b6710966b1d826d3fc9dde4e8ca95a3b1c8b1bb6ce7227fee42b68e9501416935838d309d23cfd473a56bae4ae2b9ff5247)
(br 97
(pk 9 31 0x3396e8d4b1bc8223bdde4597229d2c115195d06476fb9df192023de6adbdd09db741b49070aacb9baf72b91f6e41b996ffa537cb75f1ae4b945e946fc7d4b1ba04457efef9bd4f5ff6b6b8023df797e506ff8df0236e4e7a3d30cb9bee36b5d3fcaf7c95568b7952a8d64a77ddc65ffe4a9d9478ed339918eedd1de569c296239e958e839d2f188d6ea29fcde6bfc4c951aed2873b9b29718fcd5b6837e4f4aa2ce521111cb304e955466f931b5e32f42ac6b7368d4deae8f8461ce1bd5ad95c070aac91df74d204db6a67298c7755b7c955d18b2e8bae792e352eaf86d5288c7ab587e3d4ef9535eb473250f5c76b82383519b4de572575fdf3fc0ff8fb0e4d6abb711b0bd65758d4ea2511ddd29ee45232b8ae7ff7c5fd31e4d69fe83489af6f2b9eee635caf33b4b0088ab22ca4be7334b53bc9d0ab339e947f9f4a48ba51567fbbb01c6b6f247f4a398e7ff6039bea7a1c90f6fba8721fb74aef3b8d4393a523f7c9ce1fe52cfd921ad2fba12f1c4a48997a2d722a8989d28aa023b12d4ec4071fe463bead15479ffbf218c7fa56915a467fe87273244d6d6ba536da884423a4499c56d8dac6b076950e709ad1ae4439c2cffe094d1910844be74a736f549)
(br 133
(pk 5 16 0x247f22b5cd39cc4ba7595ddc66d2ca2fc792545a625)
(br 196
(pk 6 15 0x1f9b78ec648b4dcd3fa8cbe9577a3e1e6f8d5fbd590d52fc887f1f7d80e7e5f4e3b9dd19747df948a2a8c46efa8ce72b8089bcb34a939376444a01c97e4df7ce85)
(br 83
(pk 5 14 0x439a8fdadde736550a8f2f9e895a6af4aa9d39c55)
(pk 9 25 0x568e51d4acaef272af30c7af6e8e7eafe7ccca87ffec67cd16618ef4702e155fcdafcb4df3295955f33c6353feaf12a85017e5a7c0e43c87edb4c8c719fb4c1af1ae988c0e2fc18793945c3f02ad36f49b643dab81d7f8f2672539d762ac6ba8d97e323e1ce4e4e338e2f7c581dac8945bd4de1df8c4b0470f12c19bb9ac4b51da92755e35f4c6b994e3ef9770c0887f5e39948f6317c8f87fee7bba2568e3dcccb75ea8f8ad839bb948619bb9bb52d225b6651fbd922b4fc5dff9b71e11dbc6efcbe87cee5f45bc8992f1f50e50e71a48773fd8732a1fe4a6b69cf9a1f7236f3a9ff81c6f74aa5e1ea96dbf243e450e255392477f2755a25fad338fa3bb2ed70fcfa538c47ed25fdb7721f7f12dc0ec91f4eefccce3c4e1d9539e0e6d81329ad7dd307ce188e99e3ed3108848f1b6c46ff88ed44b698ded7a23bd6443bbc4f4d954f63731b66dc8bbe9fddcbe25be662d9805d5347770110d5aa15b317cd4dabfbbed3014a8f314a5ab78f9623c9634350a827edbdd163378ff74b1c8b0d42e14dba337556ef86bbb526f5cece5b3e075789fdddde6aa341bbfa477fc9a71e022fa6d815dd47abd7f017d5f93eb81d42b66df3d79255))))))
(br 85
(pk 3 4 0x3770d3937cb3)
(pk 9 28 0x134045b6d5d2d11efb0a3e8d79bdea148e1ea1cefab5e0d96ed7f7d3f9df87b1df52308c08475b9b50f4cec93537cf751e8c32f349cffc4cf9cb5e235b93951cb71b74b1ee64bccee9652c4adf7fc18c0298e889bdf11d663edd8b8cd6f28e2979a5def821cd157145a9beec75bba5cd2f8c979ae63a5772e26b87831fac5b95ac7614f72ccd5ff39cd43c1b1df34d7befa8099346214b323836d7d0abb7a524c47e3d66dd0323cd56efa95dde7d6bc1ce6f08ee7fb8546fb6c3ebbbf71f63dcc2a10e477ad4505af0ad1ca947feedd28b5032723994735d940dff672c076f1f7be01d19bb42e18238c95df561b493494fa819f5db30c54fad113a1eb5dc3c59be895cde7007fee471a6bb763d4ce4b3db519a6255724e54a3dd030275dd9704e9f4d6f3aadad154cbb3aef43d8688fbdf3be64ba3eb73dc7e65ffe2b273b247e2aab9de23bc8f2d2db79c0603fa52221ce154e6088b36fcd2888e11d9710afa907033bf866f1a56577dcc4a9be8ab8ee06c8f11db00c55a8519679a8f99777ffedb0d9ff2a8ccff9aec28d5977919739a724d878b3a398564a3e81c7b86d465bb2efdd47ce42a01fd464aea73ab822fffdeceb0afdcb36db0d461b3dc66fa80d470ad0a01a3c562748cff))))))
(br 154
(br 130
(pk 8 26 0x53e7477f7d73ba575586bdf125cef815b03e91f1ce02ef9deb8d4efeef16719cd3404af5277c92eee7ea72954b9f28e50703c3fab2ba2cfaeb4dbd243e4c7a3c9f7af1e01fdc6a773b07ff5db6dd12c1ce8704d3f916497eeb97160ce18ee89c63d9ae2f4cdd0abe63b31198b5a576b79106bb54d8556c920271dcaec6b1f472513fca29a6feb46bbbaf8ad77cee2b8cbaed55d89d0eff5d6d45c6dd7ace63cafb480b4cae93a38ae2ccde4739adddecbaada621f0633bceccb471d7c29f95cdb353af36c658dcc4d65e3c8f214d2c73b92df7dad0eff5cb6db6e925cdeaee925b8d4dd23a8e3f10aab1ebdf3fc8fd226faeb9bb2e5473509d5fcf1e8d4dd45a6fdcbee31dac6495c86f9ea748a3df54569a3)
(br 99
(pk 7 28 0x5b9e846378f9e97dff515cff90d9661bf6fdf58d2275d6c3f3bac5b456f19f9db9a5bc986af4084636dbab887a43110e79636ed6cd37cdd9310a75719662dc88c55c620572c3698f247ea7d7f70df7b470f96d9abf293652c362215fbbeae3c92c79e83)
(br 95
(pk 7 29 0x1de14b47ad865cb44723d2b44e308726267e7788d8b01fae11c3f775baadad294ff559898520b97d4eb6fcb5a40ece252811f9ebaa87c5b0e703fd6faeef89708eb321e466892b9459b19b4817fa95c9a21fe5f538c8e2d31456d833453fa44ae274eb84ebbf260fc9113bc6d275de5279e3ea276ec6dbbf34072547)
(br 179
(pk 9 31 0x1e26a3f9016937487c429ddb26ebaed916da885d7a8fdf28ea895a3110bfd735af4ff1232a3f8a2f477e8edb98512d3aefaa15eac66ba6cef8675c879dfeb994cd3e9977a8a1fffe3eba8e63bfbb2a3b48918cbdc9b69a8f3545fa85ba9734d476ff9f5f53ae23878df10a6e10ae651889d63e75c6b35246afa94e7e915c854af47adc3feba8fc626ebdb63351d1f06edd775bbbd7c4ca953bbdf96c9ce6a3ceb90bdf1cf5a24dc96ff5cf268dc6ef7bd47b8c0532023b6d926b794e9a8f4dfd4ea2dfaf4738ff4a6dba53ae9a7735d947f111189a6bbb159e4728944be4911b3cc404d6b9f5cb7fa8f4dc47bb134f726ffd145ad97d4fa77ceed93738f5e1fec39b652b688aedad790d77747bae5f77b2944466a915b5a47813ae4736dd769d14fe517aab0c89d1f50e13a51ebfee08723bc505111dcc4ef1a082747f6db4a9cca4af3f27faa774dd3f08eb72f808dcdfeb8dba904dde5113aeb8531f9a249ae363766c883fdd77e476791b966e7b209def9df7504735bc7b9d517f753)
(pk 9 29 0x10f4debaa4da3b04727de11ad8ef56a333e4b5a64ddb0971e7d3ae234995dc688c7c9a5677a6cd93764ea8afa825ed9ad8f13a1cd1f538afaf7620c9e48f94d5b8f7e45bd2c3158f342a8e696a199f86bd7c075ce77c4dfcb2ffe4c49f7d5cd37709af547efb2935d8604ea0efeef79d46ea14aef477147a6aa39464f6c7a374501bb5c93524479aa096748aa456fcaec93efefa55739f23351db6494db5b9e4d6d8cd36572edaf4d7ab90124b3e3e28c789d0db0ccd35c2afed2dd3c86b446da4d9da2ff9e542eeb4934ffbcbfebcd36f19a8e13a755362444db0f34774664d4464cea297153613ac451d6ddc00ca93fc7b48961916b6e883227594d73bbd24cfac909de33be460af3436912484dba377d4d37b9e5bdd91c45a27515c35e8f5c056d3609d7d7d7f7)))))
(br 159
(br 99
(pk 6 26 0x9ec70c97d2ad332e498a91019dfd64e4429b4f70110f095e37fae751153c4f05df97a3d31eb823e1b4a3bf789e4aef81702759310f55a7e9123276313ceb0657)
(br 91
(pk 8 30 0x1f34f6a45b1cb63528b08a78bcc79941c3918ce65b22c8988f6d8945b6ca8890daa44cd5f9e98c65441b3aad119f8f5d47de310f6af2d2444569aed8f63ee36b4ea953c8113c9b663015b9670d913398bcbfb6232d9e68535e4abd3a9a6b6239cd0609bb9eb3ed8c3a97944eea72f9a98a0bbd1f222516fdd1bffe77d1f3a8111a79671ccea6f35f0a77c5fc6b1c9806ec01103cc3d6b54cc644de88c4f9352e2b7f21b05d23b63d5f29d77a95ad24582e5b53814ab1e89d40c2964d06a657)
(br 121
(pk 8 33 0x316e855ff4a9be6d842b6cbe5ed53dfae4e477df44dfffbdaf6c88d3c7d16e9fb74286cb56886cd76dff22ceee60e70f9b3de0c6cbeadf3c8340e3553c0c2feeb4d1ed911cd77c831adc1c552495cbbf444f0332ec2a0c3be8854923efba8311d72a147e5e8f916cf7fc463ebbb68fdc2f9b1f4e68262d85ea54d7a2459dd9ec2a8501b7984fa279be6cf74a91fcf1f80f8c4f052d49160b99737b8c462ff7d2b44ee4a97b2cdb3d42b1d0604e317fae02d3399e93dd46bc4296ee6a3df47c81d366ba1d0603b18de1fdaadd77a3eefa0dc62f12a8553)
(pk 9 23 0xb713f0a3e8889bebd13bf9e6f3a936569ba061e01653525308194c7ad3ca24d9fb57ae0fd2b0f5d693d6de751453f6c69a2d7bae775bbdc3aea92fb4d068ab40ceb9ab2ad475c25ef9f8a3d734b4d0e1497552fc8fcde9e752b5e4ebb501abc6ecd80c01edb29d44aef36d5e7e22db6ee7ada9d78bb13ae2f0c787f5cf76122da6fc90f3f579a9440cefed85df5cded969aa5e47eba04aef43aef22b4fda6256380d9c807b67787aa4736d3391b6ebbdd5ad33bb7869e2e8952abdb8743d1721df9bb36e3e5fc5d33ef35dd0191f6bddc77e31b75677f3897cef38c0c7ff9308a4b7d71baf23f2cd23aa2bd56d535295a406eb9df39007b659b4cbe79695d8d37bb4895af34a57b55debb3cf7dbaad08e6e87be73844701156d136854f23cea9dc33bb5292e622de9e1eedb77cc36d2ce8b2bce239990305fa332d44ffdc44774ad75c8b35fbcebdd9dc52cdd6d5debdb213e01cc5b396bcee6bbbede45d2a12f7aa44f6d32e19b52ecca68974f9f5db2c4db36819d76d96c066d445af6ef42796cf2d50adba55c603691fa22d7ba88ff5db610a869b3686b2b4dfd73697cebeee1019d44fef30b51ec473c889bd9c96d9e75577d))))
(br 98
(pk 2 1 0xdd4e7)
(br 99
(br 155
(pk 6 21 0x1f58feebae6a4355bbe22d3408bba4661b61bf73f287ba2b45cae6aebbd04c1ba7a3db3352bbbc944912a98d34f71826fdc4ad99a95dd73b58cb77d4860995c4a8ab683)
(pk 9 30 0x49ee9f9568ad229e2324cc27e64d2a912da20cbbadca65b00c547a0c01d25b2e9b50e2b7bc56af9dc4f2b3763d22934aa0e21ef465e4ebce702511f7481cdab7716ef82f1f0d9bd44f2b488894b733a56897be99cda4f790cbd162b775c8b2f9dfbe6d8949e7ffe4314f128fe51064ff0953f1cf713ccbbbd145bff2df677456e52f4fc9e47b8175dff08db5075b15a6dc26c91eebbcce713c4f9cf222998465d4cf70141c32eb86da55aefa4cd055fad1e2b870165269cd1a7f93b2bd3c516961feeb6278c9b417489dd6ff51f9569474df5445fb82683612cd221e66ce75cb0d27630a647d3c6ea3ba75ec61eef29251239f519ed861a6bc86d5b14eb8cb0a4d07c6310667394d5c279562de68f497668f12ce37b9369daa333bd7aac6691511cec4fa96eeab437fc8e357ae8f30713f0a4db63d04b56cd0db3afdcd28eef26ac9b8cf73aac6db30ce72df5da84a7165ace88e0a55eca278cbd61771c33b3249ad72eb832173ea258f2183206767f975d88266a75db6fa8433cb5504cc131da2ef9b3a5d479a95ff96901569f936d5ab62b60e1b9e7094644ea8303))
(br 84
(br 100
(pk 8 20 0x1baab5490c5d03ba2f438953d6e791bac74f6712de545eee374ba9edb933f257ce7732b59c47a88ec32f9f436bfa29975b84af22742b68bcedf70d8ac5fd51dd94b68f37f30a8f2b5be6ecfe3c84baa773fcc7479b4470dc38da79516adbcd3fe2b41693740977244e723c95aa8a9fd85cc5fb23ba738fd921ff7115a54e955c4e757a68ae2f3bffe7ec94fed425bd6a712ddb5343732e59f5e6163b662b43bbc87b63795d33b515a23b898adca4b7014ab675425aedaa56d109b4597603b1cded561a6daf35de4791bce728bfe5732e1f72392abe5fd7)
(pk 9 26 0xc3ff12e6dc6a164d0f175f576d5159f9568ea7b90d9cdb92621bf2b73c4f0a1cb773371d5de938f1f36fa2b54af4980a6f6cd511d14da739a0fe3eab456cd37a225724c09ff8ad56a3e8adaf39808ed8f926dbf339c3768bbcba6a23cd649bafa9cfa46911dd73eb0aad015d8ad1eb74e76da69ff3313a5cb2539c7e29faeef3f544bebf87eebeab4cd3fec9459330b5ea145656a6ccd7706451be8363a852ea3c3fb4ced1f693aef275d970de548bc66b8d5de0207f71a8b0bd64f3e69c9d7d569cd91774dac9285373b3f275ccd428b51e4f57915ae718df1e4c93612395c93719f9ef15d066be5447eb85739c9cfa423ba5648d99347c937e4864f5bb6e89b471c98b5bed3ba014787f0b48ead08e6f95efe3bb59a3ae02b7931e51543909747274a8fa0cae6b357cbc13a5d6710defe6f8addb3e8f56397db2fca3cd539ccb9e5924a511fadc015697d2adf71fb4a9d6e778a31c91e77456f5c5706f271f2f0ec13a047e4a49b553))
(pk 9 25 0xfe6c81dd372f1cf29559666ebe9bc36eeb1dae9e2f9f403f5b93eaf2251d71840f79744a9e034a9e6897275e3f630fcc3f505a6e7d2e9b63e7ed4a0d39c8313a0f90198eea78fca3842752ba41f58fa79f573dd7cd39c6f13a4d8a8276e404dd3f694aa0d633cc78fa2144b55adcd71ce6d39cdeb90089d4a806fac787d0cfeaab4f5c84ea0e1c6b70a55dea8312cdea7377137844b43c5eab36ae4e67e3653faeb1b8cf2471e59704e8fda4d573055be5ff7dc79eb89e4721e13a6e2789539e87234d5d10275ae2d34ee8940c11f758e2b0b6a47e2b7ae95870dc99e8b5552042bc4f13a27beab4ee49d47c069b389a5593a129844b5664ea8a3d9704e80cc3eb873892e5f11d1e0e71b5aea15f36a979455c63d5e988750a7d4f1e673939c4eb1c4d979aed505767ae1fab86e13a5f6eb4a89cd36cb85e1731da40c3f776a75af43f0fde80d73148f86f844a834e709d4549))))))))),
(br 127
(br 110
(pk 7 24 0x10dba2fd13505449df777f49ca2460951b77fcdf1ccb76fbbe13f5f3cd7163cf35dd705d0f86049388d861537c8e6ebbfb213c53c4e609eae89aec43575f3d4e7193963c34535cbcef9c64e51ef1ba78d9b1954024304d04e32f6aa22ffb3ca7770fe62c29a6d715412df1af880efc364ebdd3dc7e62232453c9de2a14940be4f15b26f9afdf75)
(pk 9 28 0x613089d04f4368f8dd15b2a33089dd3bbfec2c73bee980e243635f104a2d521de8d9486c9c776f18e624e3f2e3dda2f1378eca32a9afd722206d94528b98e6464f28b8edc37dc4e3e28c4a6ce6d937a293d4407df28ffc8e3d77c6e4e4e613e89386f46b743cc29be315754130cbb6b0bfe372786b5b9ba3d2ac7a36bc0d7bed66e6d4a9cc850dfc57e518182bec6599bae5c0ed7b393e4dadf1cdff5c9b5af5f88d5204399b9de77b553db8d49d9258c08855cd12dcce608c0e5bb120c4482428388f33686e73ef3c40917dd5488c4e24f13582d9572d79ccda45c4a726f7f409cde78ef989a9252a52afce95fd27e7a288e9b3d7888c322aba8737889250a5b186cdd2fdaa09c7af121b8a8468fe1487f9db277afe29df1fc215457e87ea9e74f17eef9248b23a2b643f9bcbf237a09289ba720ecdc77311209e35b855b2df0482dfd11967615441bfdf47cdd6f0f50abf3be9eb937e786f0581ce32912fbc515b2a7416793e89dcdf9b1859b751af4f6e88c9cb3c47272f))
(br 107
(br 173
(pk 9 21 0x19e27873fa741d14cefe9aeb9734d8e69239954a25e17bdb1cab35f08e6f48bd18a27eda4e13bbe9137019fbd180f51e509e1e12bd3befa2cd4613f7ce691129ee671f9a28304d22cacf3dcd8a67d059eb5c77de94f65efe944af53954a3754f1cc9ecf614fc8cbf7f291eb5cc7f10aaf66389cbccfa30df5c1557ea63d9117a54cea73e8a6da13e14a7250c0fb287b9ae42a91a8cea39859d72f3c46b97cdb1f672e245a2651fcc20645d9d630babf10a57b6752cf7b913d244f1f966915c8cc133ec3cc28afeb98899eecf13d5efe9669139b6775ddf453d9b2dddf0175caf6793dfd249782f63afd236e8390f4f2cd44f777c3fcf7f47b812726c7e2a9e92545ff1b33c274fa333c17a7a8cf778a9713d0d8e75f3cf43794ff8bda98e553290f2f2e66cca3fbfa73c20d8bdf935b4d8f44dc0345716279f8498893b4dd7016ce452f83fb)
(pk 9 29 0x33fc9b9d7176a664363b5aab6980ca52be3cd42888bac535af1578f65462d7a8d69dfd066bd506f715e8bee8becaeb0bc6608eb1e652fe9f4ea2a6d0558ba0ed36398b22f56bcdf33ad1486dd65255a5eb86b827e15e25617b8551175c5e4f3c7f235c9e331fecaa37dbd45197be4f3f5d308f5ab5a35bf0c97d565d1d91767718551e3ccf77f4eb7cc7f520c2d15f19c57d8ff6d9dfd35c5c4a77439969cd98f4a9b23713ead73aa5057f3a859eb46fc6fca422d42507c4c6bb3ae8239ccff3ba55b2842bf23b6a8f78a0b1dba83ef8a54d8c84f376ca0d045eef9d4da3abf3154a57a88b89e6e66a534628ddfab48725ead9df603687cf1223057f71e53ba54da7e7742fa728c6409c39babb428d6a94c5bc59e5f5182eb922fe506ef864467e5149cc3b2445b499c557a873f28ff9a0b74f33ece683653be4e2578bdc1784d0476871555610f8eab52f94f71559e83df1768aa5071b3aeb29283ee324304d173b80f5a6b32d39f8769b10c9df341d173f4271e97813a2a3154f6be77e3c3b45cfc2f41f88bff92569c5f1d9ed071e6a257a9c0c873f43f8c8ba4331c6767eb81))
(br 104
(br 102
(br 95
(pk 4 10 0x58ccc7ef9a89167ff6775c062bbe49)
(br 167
(pk 8 24 0x7502f3baedb412e87f6193f5e4977d6e03cb7bf8a77f09148a0688dd314793d6f113aa1edf7cc8f986073c8a1be8b3cdf788a58ab72ebbf2aca4d8de4465ce57eefa2af9868b85ff83be6f3915fd7656e98e631d5f35d43947678e43bece5cb0ec6dd2882c8538b878cc7af2eaddff492c7df1249c4877c319194ffd3a2adec63bf7925c6750177eef925e771adc4a67026c7864f0a5bfc21b8c4bf376755eb73d2b0ceb0f22938bf37138cf3d1e47)
(pk 9 25 0x1bc8fd797de2694cf0dbffb61933ceeeb00537b67cefccf5f0c9accf8fce5f93bc5f9df39db331ff37809d54a4df617391aeffacc32c4ef0448fdf99939435b8099cb5b1f6ccff10c83bacd0cfc672d9d0d73864d6c4d0ffe6220d91faf45199a528440286f135bf44335f9f0461456391ec733458fcefd71a1f45ddc05e2bf6ce1900387735c45038b308e9b48ae6fcdeb9cbe908bae0119479af74193b84e9e438d97cd9ffe43c8b5ce19d727a945fbf2fda1fdd26f3d89e55102e19ca2ccc078175f2886af02e1c6de52bff23ba1f1cd7ee8137e7ccccaf04c03bbde3bb3cbfd798b6ec110e774531302ca32fe80aa190e05523cdf9bf75df340e05c837fa6379d424df7f56f1e1dcd6d7edb3dd7413f06cb3092bddf6be569c022b70d8549c36f7443f156f7e87be68e40cec715c68f925dfff8df9efe99e7e5c9bcce408bfe15c33d2bbe0b6bcc96d89cdd83156e3b89f3cbff17f4484ac55fa6d94ee1b2bc6b8fe4fdd28926e412fdc7e02754a9ac9cc2a293edf675d)))
(pk 0 0 0x0))
(br 99
(pk 6 17 0x45f3dae10dc9c81ce6b7638948da9b93cba8a0ba44020635f133f6ded0601751d767d906f9e3fbb24e27ece03365cd11091ddd44704f7b11f66286fecc844d9ef86e9dc60b)
(br 102
(br 124
(pk 8 21 0xfcc2a55dc53e38ec6e915ba8a78ea36d929ffe13e2a54f3bb8fd1ef63b93e6c5ca7bbe8f975af6c8ee956489585ba48a786db24e53bdb694d74f62ad7654dd3722ffcdb2eebc17409fa75bf30eea4acd8a5f74ecc4131b54e7722f4c11666d3db4a9d5ad1e453f1ef27ae1edde0c5d3d9b48b3ff3665d86875ff88f627e721b63e53bdb08f68fa79b99c8b96d2fd857b36fbe75e4226e450b6f99ca28a89e65d1f0fe3db7ec91f3d8c8ef7b1ec0ae89ffb89ed93dae42aefa2cd83f9b49c5d5fb0dd5a8efd2918b6b1c16b72e5170c8be7378da4eb189)
(pk 9 25 0x33c2753b68d79ba788e751184e3b11d1fc2a0c4e765e22788dd71affe75f0a23b506b275be5358a1b50f298a792e337cc9d856311d9ed941bfe235d30a9cb379cea83368889bc7ccf445a5a672787f50a23bf732eb72eb7dfd14d06756d88caf356b8ebb6846477a75d4e2234eeb361e8d79b6787febafc9b26f8de28b81046042bde9b2ff87f9beb9170e1eb7a3d7b48ae5751f1b7649b3b3673c469e36d5e954dafcdcb1a3e38d6f6353c567917af7ea705bbe62b76d82e2367bbcf11db3cdea8f98a38bbf0e48fabcccbfd90a8dd3d9dfcf2e40a3ec665c2adf3c6393693c2951f2317d7ef6efb3ccf4f13e390cfc4f14ac5008ccd8378fc3c157fc325f78bd60bb5e5fbd88deb5a217e8885a8f19beef2888dbccb8e2f3c861535d42afc1623ebf48a5586196a4637db4dc6f1b16e4e4923f0df19bf0f0477ef4cf719c6da1752a65c86628fcf5382cda196a7a788df7c232c71116318a54930ebf222373b6a5d7f44ad33f76f32ea143753aff8c6b919c5bd5b8fffe4733ca52da238377e332716ec73b08f7e11c9e289))
(br 100
(pk 1 0 0x61)
(br 162
(pk 9 33 0x13dd76f41a2f3b0e4363f43d6edb2a4aaf6ffa1dfd4d9ac7b833a8f64709f3c273d7ef95223bbe7b05d963fb22894c53273e958764efba29b3d84ab7ba7133ddf43adee44a2294c3f95e7bb0d37b251cf01bfe1b2894dff5c88e6e5187a22756f86cea66e2aa89453cfd09fb3c3c53239bcea888a7ba8fae59ee612e305853019f437b67cb3975c27dd003f975d4f8c7309fae6e3d8c894ef966fca3ed413ece2a9f26fa3e77d914f0c09bd6c70c894d4ee2ab0cf739b7831bfe65d3602d8e4edd1251f6f09618e66eefb4c32ca7d02c6c376f99735f3651d902e0c18c06ffe13a9c638d03865b6579ccfa87a2ff80d0f3dcd6fea6ccb8abc26f41bf27e42c19ee865854ebe635e5c72dcde737b3beab3fd9c0b254f1cc1602773e954e2154e66f28bef19be751ed3c7bd932eff84e248e04f2a336a6f019df773eb4c137ea91acfc6f3e954398d44db9dc05d747d9c8aa61a73b6fe84f36139274d69bddcf6d)
(pk 7 29 0x11fcf36ead33899e8b68dca37287a79bd632cecf08f85289ae12ecb1f7b38bef9dda99e7b233ab1c4a831396ce008ddaa074543cde833a916512332bb80c7e4e119de1c559b66eb79b46f459e776509e02c337de69505d076789d7ef62076b06ba96db3680d9f44df65ef89eca4a517130deddaa0d4f65c6120b)))))))),
(br 102
(br 167
(pk 9 30 0x536dfe724fc9afe629476661978819c95d192fcc5368ddec2e9fd3aef1de9ca7ca1b86e245784b69fbf2622d3b925369bff3f22d58c16c4c51fce523dc520a9f5a095ffd6208944cbfdce7fdf682fc8a4e35d14ebf4335ede07aacc4d737ccccc66631de1c08ecf91694c6b0986b6f4dd3a43b0c94a71293d347990cdf578bd4ccfcb14124728daba3fef02b173d988ff0bba77c6f4d614867797628cd4e2e97ba3f14e3f6d2728a7fd41eaf7b264a1c4a19413795e625d2fe59df36ccc91378848efdecabfa91b29934b3f1da22149f3a97e5bee74b840c6ea53984fc4faa339ef198ddf528893bff2d5139d4151bfea1f99b54c5b44f03fbe7787f6bc27fed954bc592564d016c89cdf1baa7f58f21c12cf93bd3988b556fc852ef23ea71fc7b99e548fa1d7f04f0c16453b0ecefd3b2e1d9ed3d1e77fc48b85aa2ce751763e56125b4eac2afeab6bc198edacdc95db47832bffe44f2586d0b0fec37ff08568b35be138eb14496f27bc7f71b4fccc8ad853f0ccba47c969ac24ae18ec9e3b8c88795430ccac57c78567de1f126dde7fc7d7)
(br 153
(pk 8 29 0x6df793cd6d353ec9de04c6da71862d5ed8eda61bc67c46d6b1ecac36959176d74ffebcbada25b4cd6771b4b56377ca6d7b0a278325ac2a1cc7fe8989e15cdfd8a6a727330d819d9150efb27e6d9de5a75864c51704d850ceac76d3639fa2b3161b1f974d7ba26ccdaf1bb75ff6f85baa0dccde2193acdf35974520de67b66b2e8fefe6dace6a8cf8c22ffcdab9138527586c2747b6f37c16ef836a604c274326b5b9694e6e66156a8163b63ace7509cd7a961507fb1b542b7a5228cc09454f4a487ff856ea5b9f9bad61df8f1866db34a22ddc04363b613104da621b0cf6564abac7ef11869c67bca763a1de23dca8fc403f169552e56ef94ed6181dd4b3b5767f20c8ce3c4f2561d3514055f70390da3c291598b14be3c9)
(pk 9 27 0xc34f6bd630fea6fdc4b4d809bfff0b97b4f35e3f8154fef6535eee1b53ffe1bfc9442719a282d72c35127f1ac6ff9efea3ead7a949be1b6d451633bf8bfca98054b9a3fe44db42b85117eaff9bc6ea2244f012186dde2d758534de38f0dc2baa1986ff9059f91565212758ff9b82de7ef6187f2e81b3306b88d38b5abf979cff8fe7e4ba029bb904e50c0eeb0ccc6329c2ad535b293cebe33ff858a0de9d24c3270563fec7b3eaa29e5bc50122a49146c48fd7be1e95d2c9e7d7299a490d9375eda26db96f45142c00807762f1ea8da2b1229b320b9df1e8b9deb39631b24e52692b5e8a4d4a9be8f2ce15001d4b2f512894b66a29947a220e4c5852493bc87146645f5e9bdb1f57e5b42a0a6293622a29b030603fcd9ac17f921b0cefdcb0ad786dd4ffb745a0288b0c652e9e942bc6c2a0db7147a54f3afd8696da1fd864f5b94a4fb75156a939ff3fff6fa893f09d01be72b9c75db89c04d6d799aa5343307262825d2d0d98b7d40234a7b317f57cf8c7b1484e251e653079202d774f4d2ce7e0fc669e59d2abf548ef4e1fd440e50efc80ed8753f7fd2a251489e334387f78bbe2b5d0cf0ad5d9)))
(br 130
(pk 8 34 0x17f030755a69243f896ba0c954ebd3a7c80ca7994fe758269163a3c4af15fbd87e15db41364d535e7ca369b20469d1e1e953fce74a0c62bcd7e5dc194d4586621cbbf932ebcdb31284b0ac34d9242a337bdd00b503939ee134467bab1a3e03789aeca8ab73bb0c9ed9063fa818c257b831ab65d437f77ec33ac36db1da6031f86429ebb8d3d44ae833aca7fc894274a3bbff1a9f9026b614f6ffb6c73513deeafe3fccba3cdb2736e0c360a61e41b695e24cd3a914ddb2a309dd51b4778aa098cc7614a47744e8a3f47a8da91674a82cab97e4ea837fdb3df)
(br 104
(pk 5 16 0xd6697ed7d7a6737b0aa34937c2a4d837ac1612c761a6c66b9)
(br 96
(pk 5 16 0xe36a39f7d3986607444d71ef8dd74dadc46c96d3151a0df5)
(br 90
(pk 8 28 0xdb1de52a7f6cdc65da71d8fd7e4db6a9b190efc5eda66b0183ae1deddf1d958376ac4b909a3c5d7e71c31f2955d3b0c76f147bfee3b75fd94bbe1f79a822d3adad489f2ab78864f984eeea76a3d9dceb63bc505249a6aba53ba9067bb92ac8fbc6aa754bae47fe5a65bf89e25675d88d5960a2203323c4cb56d51eb77eea777c7b2966386653be6c881b5ac1d375acea3d1111ae9e2d6e3ed8c76de33f0a59b4ae2343c6da94da274d925948ac99ddcd6d31b5374efaec936e46aeae3ef316b315d347bc377ce968c274a229cdf2bc5733303b666b8fdb51171989df144613d1a6c23fabffba3aee37b1195cea0de67ba3f04cd74db69b6ebdb86ada6fdfc7bb93141ebc6a02db1ba0dffc9)
(pk 8 31 0x4e3f018ac0af5c1bcffeb8d4d6b749d9419b20625a7075d25ec246f4edf75c92f67777d1135a44ba9543bf734b0637fdaf09d1115bbeffd13a5571bf8c559fb5cff84f446e4600e9e3c7565d7e13a77c6b433d9244a3737dffdd0e6dab364815725cff510aa011547f8ad22f60e735a228fd8cb7e2cd7b899574e35de94cad2ca7251ff1fed667175d76564b754e92174d724a89fc19b224c7c7eca4e26cac2a293cd1d79a91652fc84ab39be1fb5c3fe30fedc661bd524556504d4e278a13f7c43750cde25d13a685307aa0954e7bd9c3))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal hs ha) closedAll.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3.result
