import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Kernel-checked branching certificate. The lane-parallel unit propagation checker on `Nat` bitmasks and its
soundness proof are adapted from the merged `Green14.W_3_15` certificates by Michael Siebert, to 279 cells and
17 blue terms. The reflection step (`foldM`) reverses every lane, so the equal pairs around cell 139 fold. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3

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

private def cellTable : Nat := 0x10008580025400260ebbad000af3aaea1d874e00195000db8000c1d073e0007a739cd8006a4000c0e5b94731c93a2e44002cce3b8d000768002740031ce1b84711c138ae01d26fe000f50005d80069c00344ddb746f1b937adc4002d6001566d9b536eda40030200081000358000a1b06be001f1000f335ad640001a001c66a9a9356d41ae69e00048699a5362d21b268e00175000c88000b40007a000206799d33ece1a066cd0b34689998004dc0034a000e26599532eca19864cd9b246f99180060c0012e00089000f431ac618e62cc7b1500061312c44001a6000a3000c630ac218660cc3b05000ad800291805fe000cd000c22fabe17e5ecc0af50003e800381785de000c45d975800774000b8b9ae5000422e2b840011e00209000ed2dab64003f60003e5a9698000bc0044e0021a5996580084c00414b1ac4591618005e40004cafabd000118000695c56caeab4581592ceac16855e001ca559552d6aa400390a9aa45b951800244000a2000a85394d29ea615052cb7a945d1498005dc00158a3a8d000ec8007014450e0018650941800504003249fa7c5013d28a9e1484ecbca746413980054c001e09ba6d000c58006ec003ae001ce4c9312669840009897a5d001008001c12c4ac96a544d1298003c92849c9aa4d000b98005f92448e0009f000572429012247e0013f0006d23a8e11e46c92a350005a8003591845e001630006722a8a11644e00079000392228840012487a1d0005821a86400132001ff000f9212844003d6000364190520e824004060001e40901206804004307f9fd000f7800178fc3ec7e9f50011280011c004407b9ec3e0f51f27a400070799e4428f1800730f03bc859dd000f28007d0ec3ae001bc3a8e9800530e839c769cc448e523272400372001ae388e18006d0e037e000ab0005f1ba6e0de36e0017d0011680019c000946b9ac360d5800748d434e001ec348d1800678d033e001a0338cd1b2660da32e000cb000cb800298c831c6498d000b78003d8c430c62984328c18002dc001645f97d000a117a5e400332000630001d80083c0040c5b96c2e0b5800050b42cc5c9650000c162584000b05795d000e215a560ba2ae0017a2a8a98003ec001cc5394c2a0a5176520c028c719444e0a1800394002884f93d000b88001140010600229000278000109825c4c92c268951364a4000de0021424891126484003fa000410000e11a4608e22c47914270898004a88821c4e90d0009980021c0031041905000f0800168801fe001c21f87d8006a87c1ec408f421079800570781de001ad00045800668741ce0006c1c8710ea384002d8378dc1d86d10a36400296000bd000860d23406a19e00135000830ca3206618e0021d000218000c86017e001f61785d800094000002d8b4170590c22c4004182b8ad001080aa2a400364298a5000348001f85013c2889d0006009a264002c825895000890922406211c3588d0009d8003a84410e001b1000df8000d0400fc2087d000a807a1e40025c1d874108398003bc002c2000650004d06a1a0360cc1b8650002a800750300be0008c0b82d8003782c0ac188540e02980043c0029e00009000298007882408c1284500102042104000ee001df0000803a0e4000ac0d8340781903e0c4000ea001f80581502e0a40028c098240981104e084001fe000d00380d800674003a2000a0028090160440018c0380c0300501e0202800c2280428001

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
    ClosedState (140 - 9) 279 (0x40000500000000100000000000000000000000, 0x1000101000105010010010101010000000000000000000000000) ∧
    ClosedState (140 - 9) 279 (0x40000500000000000000000000000000000000, 0x1000105010010010101010100000000000000000000000) :=
⟨(br 212
(br 176
(br 96
(br 114
(pk 7 30 0x68a4cf2b7e2d9ea1397d0f7b0c28bb9ee24349a5ce98b59261ac74600cee988c3437a5ff3006efba0dc7837789d3590cf2cf67ad7775cd1e1bab59b08c96adeeaf272147eee472e3f2397a6c71d2a8306e35f96b8fc73699cae6e67ade30db69cb0dbed3e0fc478f858808a9ca616380b16b8abc8a4d33229c687a5)
(br 125
(pk 5 16 0x2103fe4d6f2185715ff56c666d84f5e5d5451e722119156e03)
(br 104
(pk 8 21 0x2bb7e1514fcda728dca29debd86b8afef60b24402158b3e779fca857d9dd73b72dc36ff8828aadc72b150513bbe5c4dff31143689cd62a52c151dd62dc75f72a296470dc3689dd615e292057f8c33d7d9fe6d45669491cae5a1b7b1a12689268c64b5664a0b47babc868a81e4e9b699ff99e1bc75bb358c9cbffc2c9746f27a8f5b8d38e9511a3dfc467f88ab4bb144ffcf4ddb31860b879fc64fffabec74fe8dde6b7914b759ea3d6e792a377edff1ec89b4dff925ae26ffe4e46b747892547f9b5b91e20b79a0a896e9)
(pk 8 28 0x2358afe4a3237e2bfa3c67ec7d8a74ff574564b9683e794a79b1d4399dae4db58a580b7e577dc924a1bdd7231f585ae74c72feee39c2010d8c7bc554475dcc60ab417c8b66c636bb709735a3f74363bfd8c85d55d0d68f2524ee8eff6329b6df3fe961bbc82d1375e9fc091ec2b40ab735ec23d6a88a494d8fc73338c80bfb1259f0e7f809fc2cfe759a7f25b9ec2f2b7bec9b3fb90f754c998b602b775251d5b29361299ea3c6fddcabac21ddf11feac999378ef2b7b9eef59a3d8465d9668ae963fcbcfa896e903b8bed66d7dd310bacd319f61253947babcb4b51152d03))))
(br 120
(br 174
(pk 4 9 0x54c551058f01b484c569b55)
(br 137
(pk 6 26 0xd62db377e69735ba72db8ef2d3c28dc903c12c7a3724388d0ab63987e4383ba8e88fec4672291c992898c5b14ce474847375b76b98e1d8395)
(br 118
(pk 1 0 0x19)
(br 131
(pk 9 29 0x1076ece4d64da028f62c62dea5d218797a2b62c9b537478f4e90ce6aebe66793e5e3552aeb8c5bf8adf5afba41ce3465318b1fcdba8f95f55689d4d7a3665b8ebee13640fbf8764df7756b957454f3af3c372a8fc1f7f63bc95487e7b27b325d94556ccd7c71e58398e1f1bc83ad933896b37d4a07b9d555b48383e02e3479073fa1eaaa07deee9fc61d4cb666c7a0dd0e6885477e14caafb07c2718c7e4ee54dcb5cd379aa2990e21069fb0b7554fbf9479ea6dae7430d5b2161eac5c2716efac5bfbc984e96eee01a99b0ca286d241e6cc913762c954f0dd0f1ca1ae9d09cbec9071dcb9c3e0e1f0f76b8cba7752506ff7250885259aa216cbbbd14c65fdf754ca75cc3d3ab64d6dd8caa70751aa55b320eab84c33616d41eaa8d225b8aa6cbb21bc1f79396756643bf9ca8efc766dc9b72f2fe77e31e9bbd5e49239885acedba83ef2e443bf3ccd8769151ad9073d21a3d363997d5b19755139699dde74872f2b7aa6df8f885fc765cc71956c87fb3dc9b3ca116d838ac3bae79fa51aa3bee9071dc7613a8b69f90f4dc1df5e430debb23e64b17ed918f74474f3bc6e79c71b5ff87)
(pk 7 32 0xae4c6c3dd9ab647336e790ff9fc09fdb60e7fcdadcfeee9b81efb8fea8e626c4687fe1b9335f3f9c92cffdb3f83e1cff9b76cbedff6436ff54cdb49896fb80e631cc9986e9b81e721bc87ab6bbe8430155ffea697f66967410f27ff4de4d60309b0a3cf54507)))))
(br 192
(br 74
(pk 6 15 0x1d4651e6974536b355211ee5cfeb4887f73a997796876ab1cb79f43e72b35533b0f92a510533f981ee2a38a6b6116e28127ea60bc60a7406134d925a554ce1657)
(br 154
(pk 7 20 0x90cdb4c9b7fa95270da299dd1f43dfcf333f92a7a793f478f4eadcfff73f86dfb510c7fa2b3afe4ffd836ceb79fdf643a1213fcb3fa39ffbdd67a2b8879e893347dd603869e6633947bc96bed373ae7)
(pk 9 33 0x4faf8ac5d67f169509be5adeeb0d6b59df9f91acb433fdf2d8bae6c69c42859f61d0ab5f9badae473f99972d588ac79fc72f2b77f19697e64a5585064736186dc382c280dd7d462166b8aa7ba86def3d0d3f2de77163dd9ae481e7cb495aa1e1a6c37796806627f5beef31a3dd4645457649cd5bf4b4dbf31581e5b84c285a9c52c697fc287f89a5bbca9e71274bcd4bc4e79c03a59ebca8b1668d9227499f3cf587f0b26d755bbcb4d1ea24cc373d0184c8314fbc41a540ff5b4b1ee5b09d080bd2cd65f53bf32dab377a9133a7c368f8123b8c06836151479330dc4dd0884098df996d149410d6f538a9b7fcd1271007fb14275bda65b0572211375b9c1d7fbed0bbc05ff9b479ea8bad4e4d9ee2b37c896d5bd1f7cb5704b9dc4c6ac23e3f609dee62c6dd8fb558de0873e20ff1e2dbb4998d5bb61bc8efbd361522166bbd318f1903d06eaf24a720d6b6ad5110e7efcc732116dcd2b76f1d173795280bee75e135c3236e16d5ab7d8e540fc2f096f8bca3c5fa205a89ad287ee4627f5b1c993ed8b1c8752203968e90cbe3081fca3c02e483a2e72895143d2582cfbc106e3c8e3207a0ce548babcabfd)))
(br 72
(br 131
(pk 8 36 0x97f61da8656e0f91cdb0bc90cdbe3adfbac533caaad38c0a3dcbeef619bf94b7c073369d14d82422dfb990cb45cd361bedd3dd1876a87fb68f2d5a3dae4388daf44264d9ccf4797a9549eb66bbab5853e5894e60e42aba39719ca39eb6b8e8b67189b1df71cc532bb610a7c887971e58d4555562afc87c8733f401b57716f6a771d6daab7f4b98d5b671cb2b0aa85fedcb5e536c2ad90fde0ad199c0f8985605a59cb559256f0ea156c6188423b701b577556b8c9072ab3b1dc8952d0f94be9)
(pk 9 35 0x35a5c37fc160e5dbffef3f96c19ff6f3d7901a0ea28f2d0598c7e7a3aab2db702fec838d1ccd643a89075169c70a71f5ee674bab601fe26f2f3e7f2d884b4ac02ee18c0d2ed2366967701dbf11098dbf5b09fce35aa3eea5a2dbad6f5be9832d56783c64ffcfe47d2ca74dd2e4d8cda877ffc6f20375a0ea28f6141968eb904684178b34e58495e464dbe1a5b5bf5a89826f4b463f4bb6d11cfab61b0eaac83eb8521d9f16f8df1e224c03d52fe2a200f8cd907972f747257a631e6265840f41bcba9cfd1add63941d6b117dc60f01311498db8d7f631e111d6f0697213b9229673de2f86cb19d0fcb73b86ca72394b37ec6a087fa58cfd07ff4ab9375091798b6b798e0702f34b7970e53a079c89fc3bf1902c09a58a4149592fc66393e5ad2d07736a00adef5b45))
(br 60
(br 216
(pk 9 32 0x5851de46d30dd38816b940c141e1845254bc40f25460d572f73590cfc0b0223b78ab1d0de255e1012503d06f3c67247757617da88ca0de40f5bf485b88589e0530bc4db41bc81e59e743a04947eb7be687a6fea913fbaff638695c06c28347a0fbaedf250dc072325272c7e1b28ab8ae338c425eff4dbd3c43bff0a69e20a7885e3315705837960a78c7c51c4b63e8a6ae21d88022907c70536974b7f9c03d4fb92c83c3dde167798670f4f3cc0b2d92b2451156b9c02fbbf0766d7b9e8fd1e4719314a968ce777909281e8379756fc56265ca5ca8435e733a0e7d6b2a627d1409e6718c618fd07159680b146ba7cd66dd29dce2aa47acf38b3e48aec50d6b4a55b699f314c7406d29b2f7c5cff5d455c662a703c774744f47c09e212da0ea4463ee8a81e2b44f0279ce26eb36fb7f3dc927f0e7ffba2aa259e0fbbc510d36d23a73c19f77ee4ad94e03907d3107d39ee2b36f884a9f47455e8ddd31b02bfeef181cff9efba5cbc3bac160e6e9546a227b8ac545662ab956a9159e38c7ee48a41f1522490b97)
(br 228
(pk 8 25 0x756e8d67dc2e31544d37cc6b9b5114d67a7cdd5ae9ba6c846c025679d226d0ff17ec7a88fda6e3191adba559aaa9b1d7f15a316b382828df79a7e7019ba74e6721e54b037ec4f2492a59ba4b15bf8071baa69b94d36f1a5f4d2712c36856fbbc7da26e85a6df6eb738abaa1af77f6550fad16b6f11ce6b8a0f005e171b9c52b8ac0f0d82b18086b4bca6d54ce3aff062af17f06fbcc5ce06f123b7e4979191515d1053583de73fc180cb61910bef962510b418995b0a7d32f2ef7da6d9aaa673ba0dfdc846cd74e97613b139325ba6efd11cf70ab5dd38ea0de8566c1568b5678580184ef94160ac568c51f9ce5d74197)
(br 264
(pk 9 28 0x28a1956acff6f752f986aac72cfb7c3f6bcd82fda1cc193310388cff66378aab37d1ee4939111acecf5b2f30a261b13910d9cbba7851ab2ede779397d87988dc60a9e1b86fb3d9207bff28d57d2499225efc1437bfb10b18357347f4236406571860b1fc6b0b029b896f30f6272118ac7e8df8dfac9343f04fec6a9fcf98961bb046cacf6234e58fd77b7ed712a4e7e1a722b359e373258e87866e57f4790f0b7d8533f115aa2110e25b4380554a2efc434e69e6be6847ef49a09d609e1df106f15d7ba054260955500cc71d6b936fd027941b95a4345b77e2632655495a7f0ac8dfdf7885436ff549bf79e5fdc829ff1bd9c1c8aeb0a4044bfa1b66a6de492d21aaa3a677f8334d0528e284ee0a0a3716fe263c60a37fd31f39f58b5f74c5fca659e61166e0ac526038666dd5e48d0c4dc58318a1d071f3fb12d830d0b4a6d9add05fbd64198d1aa63aa82a6e16b4fafee4c44dce510040f84e395f4ffc6134204f3feea0c01fe3638c55a59e0bc41b620272cb506cd3392456e520c7fe3dd51333dc8872d23f582a0c83fecd1cad2eb622a560a42fec5d77397)
(br 104
(pk 8 25 0xe7fef38e71454e1c4d13c36030e75384c8e033cc37c4099bb8a9cb7c367bbe6709df662dd436bee64a6c3ca2954a95568c3c1311b8d39d8689e05157d8a664eead74f28d91863b0f873b6f3058793ddc61b8a98c4f70e72c8ea72138d05fd06857d1f7771949fd88af79ba6905fab94a86d541643ffefc31fd59edd11e96981e6206098d0d3d9eddb998b9fac15dd0ac3df672c3447fc66dfcd7338dfc2e5cc4548e1b82ce749)
(pk 9 36 0x2d0722a52798a662d8b9fea9eaa3042d9cfcfac5ad8643e89ff7e316341545267999cc5b7e371ce674a213d5d7292a8a5d2d1b239c261609e2d551cf884c09e2db3dd66c3ef2cf2d971ae73ad0dd4f70edf86929bf62d2ee6cbe1bdf721aadae43ba918cb1de483e9ade29a5dd614360312b9ceaeeb3cb48e57050b02c37c7e96792b04ffbf0de9c358aff066fc2ab7bc76c6d1596fc4b40f6ba0dfeac27057e6606dfcfeee62d1e9b84efb3fb10b3cf531892f870d9aa6206b3cccf19fad0e695562160e626236468f0e95750ab4ffbf0583312ad531867335a4b955222d14c6aa6c77723b8555d71e851bc25a518b0fc5878ccc68151c1fd1f710aae7f078142dd555a68e8a683bce6716d361307bff62eb73ee9f414ddc56bee1b9f58969f58cbb4da1c0972e728f238566cae77dd374ee1662e72984739dc62c18e7a2e9c2138bf434fa37b8c7406940a258afd4bbce89e134db492588ea8fe625cd706d264bf30184d89c6eea209e7d0978d50b45df82b11544f24f5cf7)))))
(br 216
(br 74
(pk 7 26 0x9f15dea2035a86cb702d2137182fd1933accf9a6df4945661d2f204f6e8c9dc25d2dc941ef44f3396e9233c9ef48841edd8e3233d3dc4a849277159f749c626b5296128cf2db32dee510d5d59e54ef0af940bbaeb0b428a586fed9e4974e67361a6dde42dbe1c86c501cf9acd36678f85bbbdc6dbe2a8b4d79da4921fcaa0a0ed2cce9f1f4519e1657)
(br 12
(pk 8 39 0x1b7c62fea70da1b53c43a67cbdeb341a2e9289694eea8a7c159234fd6799ffcf6787f28678e5dea28e3160e7fbaf7494c95179ecf59a0e9f45d02bfeea1e428ba7222baa7b9b44b3cc965c326cf471a52944fdd2390867fc885d042ef79da7dde1c77d9fd3869d60778c523027b1377f8576e69b594e1323873fda6c748dd9f15c4f11db7e5e7b862cf94aed2979d3e843fd5a5d41d885967c4f63859710f0e1b4102ec7cce1c8a752cb3d077de253cce538dab4ef2a1f857f109519e0e47c2cb3d924ba5825ffeee90199d4141cf426eb15a4447f10afe67570b710afe32e3157c89b7d09e0b0d94b)
(br 82
(pk 6 17 0x7c4e721bb6879098dbc04475607a0ce5e5d56a2d5190c65e5d47ee351186e9c85d62861ff)
(br 94
(pk 7 21 0xa5e604d7e759ae561699dc92429715b4851baa7fe217f0dd45b7d293763e670d09419ef315e7238684cf9a6ca714edd7912cb4eed2c6b838a7799525ce7f819ea71bcf73ca7b80f15364dff2cf9ba3e1bbe5)
(pk 9 30 0x79fd69c504c60e4affc381494b716554e06d25ad11fe44c462cf30ae9bbc3a50a5e2b3186a0fd3104f3163b9c3d83b4e7d3a6efff384639f8774ee48960279a119b9415d4add2d239a764884283dffe0853bfa9de4f5d3f0e84e4d39e67720eb4ea0487986f9123accc9ef085e7e1cb67c34c59cfa03489f6522d4908f1153386ee9db7cc5e71524bf9ba944bf483f5acc8e79a915197317586495f6eaf22a8b4b41c41c55a00f8a9cdd7ccc7d22dd0ff08455ca130186b482f1bceb33e6539f78967ff44f24b6f988e7ff36216eba741d737d2d2df4b3b959ee152d4d80bbaeb195159cb90acf3650f338726cacc0f693b80d13c921ff798b33f24c9797f317386e6259e28a861b1154de3a27fd0b7e94b7ca1898bece7742eba99227bbed68af26df19e4f762cf94378f8738d32e87eeff47c19feb7b79331cab3cf43709be8dd2d977d1d5ce33cf37791c5fb71fa889719e85a58a3e8cf779ce0cf33a6e36fbea9f74fb446777d9e0cf438efa63ba38c7fa67779e67ba58b3fea5d9223dbf10b)))))
(br 102
(pk 9 31 0x37457da6c97788dd174d27b92cf473064f7eb0aa110ff09641e6992fae9c84c9f4b4859b6614146ea327a7f1ae9d448e1b1b2b9a15996d44f29cf3d227de1dd67ae4933397169b3249ee344783057f878099f754131f3ba711d9887acb954ea4544938e3c48d489299243c58382c7c7a927d0b213824f89d122e1cb6b74e6d2dadd14556875ee92737496374b7879f15d513a71ee218393dd6d522391fb9a38cb4f377b099c363dc5cb1f0d6174eb3499e667b355b512124e36484e8e42789e02addd5174e30c949111cadf5732bb29cd38214acd5ca5bcdaddf39cdbd620c2c275b492dbe418b953ef91716e4992954f1b28fb358ed77da1e4a682e1f9b49f43849d4e492da0ab484f0751b519e0a72f3ad536fb669247eb33913d217f2cfc4dd020962bf908e5259a21f3967e309cb3d376994e472bb211b2b9f5be5)
(br 82
(pk 6 13 0x2a884bfe34dce0dbafeb7402b7da4faeeef36f11fc2b10dd4eeb42c42ceedfad4ce8fb75d5e5061bdc913)
(br 68
(pk 8 35 0x1ba29e759f88afd47ca7159fc56e544f249090f6e8afb193cd821b8efd2d5ab8c5b59bacb32a1a9b690184dfc7db305896474db8cdbe7aa38ba706b0ba2bf80c26149f131d2fb03710ab416d40b15bd30c28e2e7cd1a596fd168afee49204bfa2bac85070186b48a2d6bdd37159dd075b9f7aca8722f1ba73e898650729f35fc5b50775e24938d8bff2475952db3e6d02db9cd3058efd5ee49c5aef207a0d6a727d6690e2b638c9dcabfd50e79b4e315a55566037595718f84a2b75fcfb89a598eebf8e62b0b39b53664c4e6f70b6178cfac5d735d9f19e1cee80ede7d5ae8916fc2a58963f427b928f9687fd6cd24908abe5)
(br 228
(br 112
(pk 6 21 0x29c8705896b98a7699730b19e21ddc425616ef738e7f10871b7a6ee498f5bc8cba9c969f46df3ef877959e0b53a7da598c63a446df8f80b53ad18ce8a6eff)
(br 264
(pk 8 25 0x59e0d75bea1e6b3ddd3cda98ad5de7b540bf406152dde62c4be48533ead44f12c3798b10e1554a7aaf13586f3ddd5adb2057f5389656c2fd35de44213ca687b7e8777ae54718ec464d905f9c47f66cb4c162ae31fab6fe3225b7eb379f4d1c8278f3fd361bbb347d2ad182cd9087e2ebb3d8b66b4813cd744c524fb0659ece361c7c315a14f417eee9f6cf69a5cab5aa2982c1a88abf5a70d499e20fe95da1eb943599e7d55472d613ceb147ee27d022b311b3746f2cf1303d07e7182195535bcb4ff5fcfa291f1303c5603e49d69247d678a6c16699c16933cea5f7c2721)
(br 104
(pk 7 26 0x3742eca5de576dfba749bee79b04370d504fa1a7ddd12d4f0fdea1388ca7df9921bba762d9a7faab30f353957bd09e1bb059ae9d66a0a1e94e2eb319f09b63b5f871fe21b790d7240f34b5b9541f9c0fd4f8a6c55e464c5beb7eb50d1319e0562dc3b4b4724acf)
(pk 9 27 0x79df749a9124b1c8feb9921bfccdd5530b09c84fe484fbf4dd059ae1c673118b3c7f870d1af89f3394a0c65d429cfd1e919523954c6c21a39b9294b4c56b723fa436475cbde62137799c926c82bfeff7423fbb09c348e4979c6ca6ed4550ab54e310fcabc8c91ca766b7eb50b41a20a631f15b15fd577ebdc87a9c7e7d3263e73259a493391cabde16157898fdc27498c992721cd1232a62d6aea77f97f3923f1414fa55577e7d633610ffac5a9c4a496576f382efcccdd39e66382b32498b386e64bbc2c0b75a7e3ee9e1386f07d364ccf4073cb751b2a45f72486edfbea4d8277b1653e6e966e988a6aa9b4ba0dd9e63f51ed77da1c937ae9c372cfcd0d37114c29c5f79e813670a4777bbee8fc2a58583162fe86b4ba75996d9f45066eda8b3f10a7a1ba5d325de1bafb5a2bc5c912c37bf9d65a54c51c2c272aa482da82c184a97f710ab5249929b74e8f94f4431f3ee91dd669c925386bbdd38962cfc68ad5061bb17f336df))))
(br 174
(pk 6 18 0x16d6366cd719f94ce151d4fb5ea815ac3772f0e59a10d36f82d048ff4e2daa73ec7b9c3851b526315abcefbf33724859aa994f07)
(pk 9 39 0x24cc58cccd48c1d6cbd86a284f34f09fe662114460fdaeebe77b0c37a17918bc755d1d86213db9c94b3cd22cd504b68ad9faad118b326fc52cb6b041f5bb4e79ee6b32bb612bf48f854da4cf4a44cfce436a230b6c272a79de58f2f4b44f3cf48acd1feb129b559929b7c52c35446cb35540f34edf96dbdc136237f09d532a62d371e66725b5072df3caf2a98a583e07f9d66322d74e569d48bec62cc6eb72cd71bc6978819dfea52ea57689e1cb6ab951fe49240ae909e61bbede74d98fed0474f4b50b0774e361d5669b7c92296eb539fcdfd1621b09ad44b756718c1dd65050f0d34eaa83b159a5287bc35b08ae4924ced22b4daabf9e7c45abec272d9fc0cf8b5143962fe86da486b347d363aaaff0679c4a43c37316799ebc98d50583fa55cd12dee55ef28e159957af4b2499d1f34b20c26cd53acc17eda84b12b354e67b948798fd8398cf90f34dfa7a63de2b0d813bdddeee15eb2912da69d29324fca62d9aaaab53d667a4ab64375ca4977bcb338df8ac67c63e74a4b7d1f5ee2b34eb949264b7f44624be749e4755ae53f2ad509e9486ecd53d66dfaf7420b0709c216dacc86cd24bbd4f3382cbbd787))))))))))))
(br 160
(br 137
(pk 8 34 0xc4e70dd56ed9285c362326f645e5db3e4a6769653af70dc8755a7bb1adeedb7605b4c5b33a5ce988d874e70dde5c6ed0d8b9d76f8421d3f8a101609d67b1765d74464eb2a77d27bb229d2fba79ab61b9285cae670daddac04e153ad7195116c29719086f7e511916dc6d432c3062d76928ce1bab43d6eeae6d4b90af735b5c6de221a26c31544e042aad86c560dc9464e7e7cd062e5b689ac65c82e1fbed199c6b5771bb6bdc5b1cd456a42d739013b6d6e322af61f887320f)
(pk 9 32 0x3ec1f1aa98449b45b238ac871fbee8dda7986cd7c73b489c09d3e0b4676e3b9b4764cbe4d74736fd8d76537b1db605b5c0b5ac7e33be3f7d86d27ba28b5c2c370dd32dd44086982708eba27dd926dd4bb04be6ec9e89dee232724a173d815baa7e32c2674de79aa64bd5c64df90fc3e5bad1a75fbb761827ef22df6f846d49e0fb8d3e2d7230b93b3d403bca6d83e9f4a36c076b3e92a4f6e80f533aada76ccbeebe1f8f28dc941f1cfdd3f44c20bd50ddf72dede4a55a2563906e7e4a615a02ee93186dc1abf566230be8aee619e133d80e1b9278efbaaedc4be4291edc9a53e93d26fa5b456334493797dd8e4380e1b96d55a8eecb70dfa8ddea395a9fb7a32dcab26f022e5eca27b521cccdd57334dea4c171a63ad34babf4ce153dd49f6fdead9d4f4b74873a5bb8c60cf73843bedc3eaac25606f647646e96933391bd9d584d2cfdd930cab26f5a7b5aec7b30c1f16e10e3df9f9686d173ca1fadcd39ceeada1bfe3538683e30d6f04cac3733ab6770bfcb07eab1ad2df9e549e172d16de30af09e99c842609c3d80959b6a9852b7a6e438b68b6afe980e67210dcf4967ce95))
(br 184
(br 131
(pk 8 35 0x2310d56c729ba433f43dd27a9e1d5a32ad993719ac26728c2aebd4603af8098fbb1736ece519a74faacb6bdb9e25a5698938fcb3251d2cedd37bb6467233d43aea7766808b6ac49d26fa4dae78fc2e6d97c3790eb7b4f08753ec2676272765dc9b566ddb052785cdb76cbeaa4eef12d56438086ffb93e281b5ecb7c535a9b6b721ff8fff5f70edb21d5a7f24e7ddc9dc653f541974a54f8e6021377be8512ad18623e311d5acd84fae449c3790eab1e16f4b3efad2726b190f714c4b69a4c34b56eab0afe43d4c3f25299eef558cbf8963dc62d774feb874723f119d214a7a5b3ae61ea1cadaa26e14aacb6f1fdc4687199b)
(br 151
(pk 8 34 0x3e8718a03c0bb243aac2cca35d90cf6fb77a179d661aaa46d235156d701c5b426b219331f8d5cf0a1bfc06c202cd62bec466a6baac7ffddc357d89803fdd96980d85db3d5b29b90e55869a86b1e13ea2155af7755539df66949af99b472a3c567a0361098d4447a0270b72646433dfa14b4845d406138362097fbba3dc9fe9eede97dc6a25b7e2d8a614ae68339cdb0da4cc872180e937db09dbea6976cc396d02771aa9ceab39fa130d519e82daec43f6b8a02c50780fb43481ebeecff0d5cc295bcca6dbebbc941625ad93fa1dd4ff37266433906c1becf4d60309b0bb6d79b)
(br 161
(pk 9 39 0x12e6a773396d5bceadcca429f7d3da4dbb6b9282c8e079addf413f43ad74cec9cf6b50dbebee834f90b6d3efde2dbb7cee9bc3fdda6e0de834fbbe9bdf624eefc71cb59076f1aea62df328688b4c29a6c8705f1b5c7b26eebc73337e607baade7715c9ff478ee1aea4594d6b9edbb49a7cb682d3607b1d0603ed1da6afb4790a4dae4a0b4da5cd6ef133f9ffeea99fc44947ea7ade7f2b2d4980dc68f21bb47426b77383a6b567a377aeec96d4de07cad86566dd334d583e3b6f58c73dbc93ef4f9f9690c74ddeb81d7314d4582996db86a59b9eac447681cdbee1fff126f456b709bb7d6f16d412aecd37bce6724dce8f14c9fd72d0b0f46bbd6e6721a7d26ddfd8ef6d83e9b5bd37ad943c8749aa6e33ead769f42cfbb5d3386b4c7ad3fb817ae2d8b70305889dffe6f8b08d655f68860b0f706df326d31fb221bed281756ea3b9ad68b47e1ff641f03886ed6db8f08e77d958d684754afb39dde0b5f1de659f7d41bd01f3f5bbef10578eb8d6b515bbdf77d56df6e45)
(br 182
(pk 0 0 0x0)
(br 155
(pk 7 33 0x526727ccd6281e47125534f70a527bbf1099c7063a4380229c90ee7a9ec71aecf2bb58af8d6937597d884c872b188943e422bee4726605af8d761321cb6f6d5621769f826726161362ab0384a2f50ee2bbc0f09bee1b62ab9b87edb3ee86d2188df1a5dbb23bbcee1303d06723a9bebb0aaa6c06fb08ad4f635)
(pk 9 46 0x14cf327f9949b45b266b65d939df70de07d5adc873ecebbd6f3db4d15909dc86720ddd581feed81eb6437b4d66299dc1f21cdb393fa4c1cbe34fbb2739073630d6e1bcddfdcd6b7ff14d6c86d250229df7250dab6437b4dc926ee4d9d5f09ff9624e398139aeac67739cb239330de69e318653beffc365355b3b86d0225d846ae5c1f36c1bedc073ff78eadeb64e75c1a4fa7f9addb76f893b9e9bb5fed8e165a0309b08d434ff39ce4d26a4207d3cb406c29b6bf69e8fe2232a4dd921c22c9cbe5bd26aec5b80e74be9364f564a5258249b3836a724fce2fe99d976c23c63286da7cf0475c773d5bb587493d75a71898d769f680e9b765530de7749e1121df66d97d37b9c6509b2736ce72fa6f43c87719db278e3297ca67db5dd91597dfce724a7c87ef0b6ef10effc6bd413fdbc4d6935cc56e32fb76171d3b6ed1ad68b6bba4d8adf0a0c842c7a7e39c738103c84f5afd45))))))
(br 64
(pk 6 20 0x794df19f8d2bbb5fd1ec4e31b4632517186c7ec56ef3a42634d5fe83f7d1bd3b35f985ab50bb4f66473d)
(br 232
(br 173
(pk 0 0 0x0)
(br 163
(pk 3 3 0x19b33769)
(br 154
(pk 7 28 0x541af11584e9f0598bcd530dc2f1398e99ffac1921bcd7627fa08f1ab47b12d0321bb61a0fa3c5744c4746c76c371ef611979754185cb32aa79891ff03c13944fbfef6b6be58938fce7)
(br 101
(pk 8 31 0x16039cb1cae387461b8ccc3b8ac599e1b859fe9ec52632c74dc3dcc39dcccdbb2576de40f53df616ffe7758270e9f7fa8e90c47bbe8ad48827193963bc85df69f696ec9eecc27caf2e9a70dc8e34e64b4d04e67779e6878fa2d226292ec85828b869ffd3d66ca253fc68ecb1a2fbb512f521944a80bc4b363957931c7eec817da46c2eaf228179314453bf60af6b56d7cb)
(br 52
(br 86
(pk 6 15 0xbc5182ddbfc772a7d7f173fefc751b6a1b5b432bfada2a1b25764a63b2b691855aa3c960c2b4f211277cb)
(br 186
(pk 6 17 0x8581628275a8a864b68d696ecb34ef0d9da2e2b15b47ed2c93e6d4273d8a9f299568938a7f9632a1)
(pk 9 31 0xca4b8c64a09c64c3b4b7640ab417b5d58eca0678ac5a6cae4f87225fffa739ffbde4b5bf63b0a3d441d079cedf88cbff4d62d72d2c50be3dc75fe54ba61cb7102ad4ba62cae79b7fd90b0f316d41f8c35a8f791968950505039c8ca5405a58e63fda6c65fcffdb053a577b5b4109ad109824e6a9730cc63f255bc0f7f16d9b790d7ed82d2d2693c35191f936aad261921ed1d4276169675fe2db2792a30fd69f4a926fbc4c447fc57b2013ada06cd5e409d4899d6e6b25017780c4b2165186d2d8b1a033c562b12139518b1a64895875b487993827ca15e1c02f15b5df33a7d9a8f92b28ef0b3970edfab9446c85278dc6293dbb0dab4be1b9e6162b39791fb7efe3284ee6d7d5ab4b3d98f6446945a5451651ab69f2887adaa2e6d397cb127765a59ed5c6662b83661ffb276a89c81e9724cca3d6a1b2f9e64335b9b493fb16f9751433667b1507b17b2b52dc3ade5acd82b4ef23a4b85813a5d00407cdcbc8adf5bcd629cb4b34b7b02ff833ca833ed4b3fcdb248f7d5a96b7ba98c17cbf833c29528cdf3689756b2a55b449c5b5365a343717)))
(br 196
(br 166
(pk 9 28 0x1f49ae9930eeffeed63a9e1ba88c189d0fc463d95a072fd6965a9f3bd48a315c4e7399c5b2e5395c507d1467b4e39632029771a5768a7dab2d43d4f4dc4e4fc982c27104ae949248ee4bf8b8be7d158a9124ade17476718f98853120ff9bf174b227a912543cae5773eed1f74b63443a3fba9d317f58e539e64a9325820957a5baa5da74ba8ba316476fcceef4bb13a52494fa91ec8cccc961c697fc1dfe43fd616386ea2c749fcabfa6b01b086ec776c87e3360a0bf45c3a63f6ad53d940956efc2b3f3e465c2915840613249cefb4db4b18f03604fe8c56c701b084d1e77510af44758eb312c89e1e9b156778c4cfbf1314f91ba759a1e7ea5bcbaa4f6ecbe1753c369294e6539d684bcfc7a8b1611bb69c36c7e9e66fc9603edc04e77782f4f43cce57140de2ef15b9289d2e63e703d24c777aa6fb558e92bcadc168bea6c06d213a44b349a1e9b63bb6a79297de5c91b827)
(pk 8 27 0x62cd262ca81b8a395a8c6c5bc81da4f990c62fec69461a3aecff01ba35f49adeb647486f2ea9f2a06e2a7cfe66c39d4abff3694fe64f6b666fd44697fc03c495bf3fd9a347d48bac0da2471d6fc86ef692a9f24b2988cbfd5cfe1434c46e66661c9b2a0562dd68f5164accae09c6519e1c5f1d1503b870109bb7c2b26e33999ed6c8d3f648e655a96033337de890d8e519b59bfbb50f170282721c12ed4abb25aab90dc39942eeda78158af217639ae8ade05637dc780da42623513f599457c93a784b4408fb1f8bd4353618eca2bea35f94f854d8e662e04e01932a3ee4f10ca8d06136901869e54fbaa6d8acd4f7df6ad))
(pk 0 0 0x0)))))))
(br 192
(br 131
(pk 9 32 0x1952acc8636d7c5ff27530da4874f89487ae1de840ffd59813a7c37b48f7193e8950f97a7517def6484e766cd696e4deb42a4d56fe25bb2fba7c8782328138278969e7e612a6f71acc7ba7cee0f8f7cb29d7b2a79d03a3dca7608ca153cb66c329f8679e5d75149e1bd360398b29a4585d8537aac7b8c83e24e79a4c377dd4f29e5a97340203fd94a5add882ef66acce582c2a78ae3d8e18ddb3b8d7e6174fa6c37b87668d260b91ee0fbeebe8f07bd13a993f33a0dffca209ec73fd3ea805443f3eb5ad16ae69e196daf294d3d255e12abdbbc3fb728f1944a61d69cf944b772ee5116baea8fdfcee326b4f95a3d6d050fc6936b76c27ca30d5612f9d735ecd5421c94846967e537beeb71affb1dbb6fcf2b0f566834c7ed9e4bf661bcd3c26155b73ad10a35bbb5d681fa9ba60da9f5b23ad7f2933874a34ecab948f813ceaaee3d9cefc0fb7f6ef469f214e63f4b)
(br 151
(pk 8 33 0x18fec568307cc7d73953c05c62ad4872514530afb6c705a79f3718b6ab2b8fa2e103c066b6ec157c848709d176ba8441c81e7e284cf2baa4c05e9c60b3e0fbece72dac2935a95c8b6385d56d77508a1acda43deb8576c1556ea2eb535ecdd941a9e7243bb7f842d2ffa0dd4ee4396d0271fbc9ebed4469fc1a966d5588d21afb1eeb7b1750cf34eed21a4ddb361a6d66c153c8b76556c70bb8735)
(br 155
(pk 7 35 0x17daa69dc075abe9fb348736c0fc9841ab2894d3b882ab716943bf71ce05b93dad59afa1bdf9aad264b8e3976bee93dd90926d64329e1eef44abe1ce37e42bea28d62d457207aadae7a9b218e86de60c0613692bb0acdf663b5ddea79ebe90cbeab21c422aa35)
(br 134
(pk 0 0 0x0)
(br 137
(pk 8 32 0x1ceb70b7553c73fdad5a614cee363ba6605204efcd6f44bdd9ce760ba958e4b663eb82b01656abab7c5307e8b4b56cefc669a776965addb04533980b5b9ce73460c1b50c7db94398e9749edd85dc6439b6935b25341f419dcf6434ff6906f4841b72b70271bf1b615a6514d065595ab61712b6c862ded857ae2539df71c1b079aef9d11cf6816615aed6ed82795de83a7bee41bd212ad0e41bb947a810c7738bb1895857c9f2d6b19c0b5aa99090c73d16ecdb2f8befb7aefc42a6b495da6321f0f9)
(pk 9 43 0x2a96e2d70559bcfcf28534fcc7794e86d1681c9b8de6b31f48db7a1d0f8b73582fafb9f43b665bae63fe788c4795691c99b7e42ab669be4f6ec2c7d0b930f715f18ad11073e225bb2dfadefad769b76473d15b349980e133f4b969ac2dc437a1e79b767acd3d9acdb2dafa2b32b4d108a4cbfdb0b90cc40a4e9f76cd679582fb66d749e0fe225b7e6db348537b7616170dd5988b6891df70b8fddb6ed27360999d7699dde3dd9a00d96891ca68dbb79ac35f6c6ca2c3e276e08f2acc9986d21d361335a8c9e6309d536ec7699c0165779acff1d71e51867ae2d2798754dbb187d77d14d4f21ff32dc366b1580c1f4d94ea98fdbb18b3bed121ea804f44416bbebb2dd99c566b319daa267319ac4176593be5a3eddb5ddc04874fb3475ce0ca36b7e2ef26e064398f684dbbd2da6160c7b4d60f7d777b4cc46c060f7bdcc5872da1663363ee25bea29b724ceeb24e1b5539b8ace732ad215ab7e110b97fed84340f3941babc9287dc9956fbc43a222af761bc5303cdb66bed273637737062df5dacc6a9c85ad4ab4da50446ba883115f76ff))))))
(br 173
(pk 0 0 0x0)
(br 154
(pk 7 24 0xc82c09ffb4c86ed8e80d84eb2a1ac6f44e433ba7d689bff563fa3fb47a89567dcb37dc13a9e164329f37a3ca7eeca7e3927a9fdb127add3013af8ee5aab012fa8acc68ae21ed1aa6f27f0b610dc751ea205e244fc6d30368956dad92f9ca0c876eca6babcbed35d34e5386d6982d6b0eb6893be58fce73d)
(br 163
(pk 3 5 0x26eb4642eb34bb)
(br 162
(pk 4 8 0x686c3dc7e4707ce5a6e3)
(br 101
(pk 8 26 0x27f6d43ddafb80caec759b155270dbcaad1f69a2fe1905a2543f06ff4600e2a19fcea722fdb343e9186eac076df7daf226214f333b4d147cc386ea7ba9dc95e73b449f44c96698701d2617119c75dc4bb49e8792a4c97f4fe2f8a2e09c6df3e8a8f92c1a7c01e27d957fc5fc567f4fb1e78856ecc39180ea7a5dd5db49f698a48291accbe4784e014f92a9e0bd9176500364bb329752b8ca2eb71b2e491f4b0b13e635a81e2b5b8a0a362dc5eafa0ae5e431e16b01b484c754aa2ef6398e36a4ca92635da2334b0bc4358a611b391cc749981eed01b484c56021af6b56d21)
(br 196
(br 166
(br 84
(pk 8 24 0x3dfec747ba4d9a8b4d86e5f076ad6956c598ea3f43a9b0de5f3396957378799389886523931d2fa6c7e99acc2e4aa7b0e622f33c4e86f250b97cb5f6e73b63c5176d537dcdb719183eab779e75356fc51e93d1c65bb6103dd5e402511ce04adf74991e93ed7da6e0d87ee763a8e13ecc860ad0f7c2398364b5eff4c27d5f1d14c5607db8e714efa3788a559565f3ee207cf8576ff)
(pk 9 30 0x1874bb0a41a38c3a4df64b49eb3049abb696d3a9164a51b21b825cbb24494a9c25c3c25f508eac7b96fd05233e165d1b25bf4b7d93a13ca714b34f2e4917cabc5db17cb4512df221a4eb77696fdfb0f717d8724a3f05e731673cc14b7c7bc2376f10fbfb8acd0f33a0da689c81ec2f2dd937fc69cfa0fca4ce28632959cbaf3c788c9717bc0db4f07d6c86e476edf7316c38fa29f717f5f1f4ce2a53cfb209f89e5c72852d2dc91d47e14c4eed7dc5cedc299eea4467e8b7bce7227674995c523828eff17006f08adbe1482810546030dc87694d94ff4648eea6736187d0ddbadebdcce079ca3cc28f9f23ce62d836fad62a6c0632194dc0acc721ac59fe379ce317ccff0968f1384f7e54c3dd3722c5ac953cf30ba13c3724b4b79dff341d4fe31f185cbf8a29ca93df77647312c1452438148bdb599b60abe7232477182ff03e5f2306c57fc497e9fcac16dc3eff4f86ddb4bade1bd6e475635e2c20fa3d474823fdab0f730e4a43bcbec5335b0b1ddb47a891b19b0afbd4f18451dfbc651e6b754fa6d4f6925170fa2d10d9c987159ac8c7e43accdb49a6da54f255a510365))
(pk 9 33 0x3f773599d2eb7718ac0613610dd568c359edd9694badc57d48caa9e299e6d506ed0da8b10931a7f0faad186e02a7a8ad435b4bea5cc68ca23f9b757f792a23433cc78138be3f1aca813aac378cbaa3c56f2281518adfda5363694770a43bb41c8a04ee1c368339df47347b48084c067cd2d106f9b3db112ff3a17c50db763a8f41ad92660a048e6543cb7a186d7dde44a37b1dfc288aeca0c8607a6e13019cb4a6c8efe1b32a52895ea19a785bd1eb66ed17fe37c428e83ec154c08388dedf4fa0c1b45bb06b6cc96fcbeedb1d6632a89dc8e83598d7602c74fb7e9b12e4c86ab790bba90e8f7682d3cf615a6dd4cfdb340b82e94868f5b26360b760de8ca2467e1ff5094fc0e29e4c635f1267e87b8c1f2fbe606dfb75c7309535f71f911e07f9757db58a1a9b185731195f566936851187e36cd9d413aa67d55bbda436f914d93639507e464da9bdbb49aac8b0d36c2fd49c6bb53d8e83690980d37754dacdf7da01d8f8ad))
(pk 7 33 0x97159243f2b51797dd2c46192518cb6e7f6b0980c468548ad5e73d982b5f9dca0ac06364d69721a89ed6a1b187df79c8b2d6661993cea5801cb6e5754bb6ed1e019acf63f1d2d0dd143d27986a70ac6ee1dd925dd3cef8bb35c647)))))))))))))
(br 220
(br 160
(br 66
(pk 9 33 0x21959ae648c5015b9b6d6eaa2288bf6634981b14638bf6e359e32738463f261ed1f62c184406134db4aa8738add0df6901a0c8cc67b3afaef3d2fbb25f8680fda81ee7d1a6c8fb6ebf49e25586c1669874b87187ef38d09a4ac391a4a2b77cf72894feb549313335ec4e2dd6a377442fa586b53b3c3b74af522e62b212bdac1ee26c25abcff567b05c3961aabbe27e6d5ca2a847d975fa1353d823b6e6b06b87dab08a63996ba675dd1ca7a2f16db6aad1f75ade5b86e766ad6f2fba8bfed79f585dfa469fdf27d69a6eea9b5532376dcac6f83a0172db56f7517937f9fac104df2a9eaab9b0a7b99bdff2cfa30c5609c1d2d6ab4813be95c05e4d3c26c8ae843a1d69f52b2a4f5d48c2b69696aac632f2e32bc75c9d66d566b07f28ad09baa9e2d1f108afbe7b88dd42aacbe0dac39e61ee53cbc5fa2f2c1e1c31d5e346eab3afdc070ed4d2625b874584635bb30ee2c84f30dc3669ecd2c34a0d757d5fbd95182282d3d2603098caa5a5365f2fddeec86aabeada0c8a06c55112d279e6e336cbf1dc2b3c61c75c97d36df84c06d2ef7d0b)
(br 137
(pk 8 29 0x54a7d0f6996d339c72e4639a89448c6c04e6b44e7a0b2a49169e2636e2a38c086f08d3da9574ca1e72c5b64fc6465b57b9b6d30a56efb15f099c0390ec604e0dd15a85e55ec19157b158ae36ef9ce0f62e87a18bd8eb95221bdada7a4a03cda1ecae3631a336d45d603d916f1b62b730bda7bb5d7b8a8df2880805add90df615abee0c3962bfb00e1b49556dd7d9edf7768d8ab92f719510798486ed0277da8bee0e4b6cfb5c8eb7b27548b60771958e6770adb945ce7de9a5139549b6d34875bcf7ccf2f739c0957bb34d096e7b1b18413924297190813ce4d3aa45b1cc8eb700e4f2e079d)
(br 131
(br 149
(pk 7 21 0x12669ab09b0b121c074d97dc67af2af750adeabc6a5913a17658f5263f537486a65b2370f2c4f565bcdc69cf2c0872caeb60ddd7eef2f610f527ae463b91cb3a50afe32310f27525348e49ef409c1b6acabfb8f7c823a50143cc39e75eaa577dc2e631860f8dc017678d735b4ab336ae57cbc221ebf469d4f29e5646b7b7642c4e45f179f)
(pk 9 33 0xd2053e3099e572aa4e71b9604edb40484eba75e396b5d2b2de3e5ba6d0aeb619b6fbb3972d7917b0d6ba43b1d5e69a53acad3ed239453ea4daa9e105be1dd5569211b5533d513aa9a439e54de9b638de289cb96642664396d54dbb0dc5baf2a49469535b0b69b2a92b0271e5d201cd2d3a96d95e9b5f807c2c693037adcb72bead25e0daa22f0f801ea4bf2f80a88b6931cc87635e9f17ab62b19fb9d56e227efb983e5b958ca4df7027636f17c6931d4c634237b1c073900e93d3e474a1b827f733f93a9cb0986ddc6fb83e939b857fad29f2fdba2a6dc94db4983e63c2e351ab3c8857c036eee2bc5487fec4e3ab8d48c4ec26b0dd37397b173b72dd2a9e9bb6d778df1f5c91d56db5de49622f75ee9f5963da271bd1f7cb1cb04e132b8c95e21336f56c43e53e69a4988772c3757a7cd60549c537b31ade44e2679a6f614dd5b76437d1f75b139773ee02772d9cb998dd426575bc84292df238e557b135b8d3e567d3e8dd4426439e52df48bc72a7d89c8cda133bb5a3e7d04e696756c9b990a6af95daa3))
(pk 8 31 0x9702cce972a75df663e096ab6843c7de05a8a329fdf0eafca91b1388e8effbc2cef472ae0807bb7d11b59446eef96d39c5b57e02cebd067fb6b85abd535aaabbe5f2191be53e8d068778f746f836c2d8f2786e436eddf2da1aaab52106feeb9b4bfda6e89ef52a205afd1f1beb500e8c5e1115953aeeb3190aae981b5481d6f3757eedf2384582ef9bb465bc6944bc510b54eb879bec2c34a2fb05aab5ea45f7b82fc6e17da0d05becbfcb1e9ae87b771cf321816be466d9cedd8f5bb1ceb6e091c463413e2079ca0d85e4642e4a7b))))
(br 152
(br 131
(pk 7 39 0x5cce97cf34deb359e1b4e4e37a03ade6da52dd943790c733065cce25d3011cd11ccfd7874ac47a51f3e87cc7ad896ac2e15978d35139cb173c2e0fa6e8f80dabb8d28798cd6b77d23bd60a6c0fb9dd2bc5623a3f711c78e5f51f55ade9f479e80f51d4ee02d36e0d2f07d1f4790f845ffe13)
(br 134
(pk 8 30 0x1447407c6b7948a39e56ea6cf6674a23b4b132b83e7186d265f6399dd5a5e11066b4a8734bd30e88bac30fdf7db5c2232cd9df29dcba906f4f66722ebddafe32bad5e667a30ce951ea2ea7b01bf91e688325d88fc58aebeeef8d7661dcda5e64a576babfa1eeb1271721e1730cecba743eccfe617f17d79267c9e769cde4497ffb63bac0f7dd475990eecbbed2f048f513d6eb48ddcf)
(pk 9 49 0x127678a5961b36a7b9f375d8e66a4e149cb9729dbf6691b271d3b8a6d2c2c576b6b9ec1f0830bbb289d9a4375318a6722d91858d8349cdd7cdae586538c314e5c8d93b4b6fc2f4937b58f69335bbeeb23baaac0e20c2c946f07cd239afbec21ad95eeb3266039ec2cbe7444340f39d6eb5fe2affbbeea770d758eaf332df34e472b09331b5d56fb2fa273db275bdbf3b858ada591ff86adce75ab6c09b499e91f3ab319ac0f2f9a48f9f2e5dcf3dcf9ac09185830e2216d2f5dd6b7beeb7fe1a7f97c2c37759ddf739c05b62b21802b7fff6b50d3975d33ff963abc06c28f09a8a6df45e24c29e91f4c754c37b4cd270183fbbda360207d8efa74932fcde4b8cacf5e16b5219ce1a0dcd8440bff88e37d6ec87007a5733ba1ea3da21e5c1be0e2fbbbeb339c3486fb252357bd)))
(br 176
(br 68
(br 112
(pk 5 24 0x18429795dae467a1914d8e8a6036969fd1dd6fc54f719a65b099cfcb10db9ff4b23acf)
(br 60
(pk 9 22 0x9757078a87bdff598f7858bac9773ba57827a0ffb14b9b7d0f4190a89c98b4e57d25226569a25a8a0dd6c4af54eb216fcae079c89826f30efbac4e52e7adfbca0c0fc1087103017886f1838d78ec8a6182bcc152bacaf7642d22b3118d1a7550278a76595ca829e6c15583fa059c72e622baa23e91f5551cd7a6967296fdd66934e84a459487a5013c6f3cedf922a243de8d392cf3648141e7b522575575995820362727986d3c57e2a283099ece54f59a91197fcaee9df557344bcda6e0b6fda6aa426b47b4bacd39954409e3dbe8a03098b803d8cd3f654880ccbba25b4d2995d5409e0b066141f65370980d89c9eee999e5769813d9b5b79cc454ca036979c972baa94c0ffadf8d6d22f7c4878bf59a6ed541989940cfae415fc260f109e94fd6df3eefddcf6878afe836916c0694bce137d4dc69f9232e2e9d54f38d7944e8465d1f91)
(br 120
(pk 8 28 0x1a5c8bffb353657192369d59a7248e544e84ff6e7faf26615ffe38fe56ab391d97791ccd6034784d84f545f43eadd8df72df5dfcfb2e7dd317ced7874ac2bad9f6c89a6bcbb8efa4fbb74bcea3aaf6b81faa75fe7532799b1a789ca7c7972cba115e34eef2e9d4f3243dd9a31e08978b6921c9b993cce51f46216bd12a7f3fa1df8e67c2f16f85185dd495a69242956c5b1cdaee302cc98cfb1ed3512bca8856e0f1d53c24e1fb13e92b70a4e5b8e5ce45)
(br 96
(pk 8 29 0xd2cf61bbabc61acd48a7cea3475367daa7db9ade39a278148bb8a8c37eb1c2495cae37f5b8ac7f0abbd57d90ead936563b9d7d18c2e982ae5a27f9f7201eae23585a6d1e63b696fab6d325750de72f2322b3cab36110eec9d653a103ff4c68fb4cab8c2bfe633e21a3a4358ae31d6682b150bfc19a53ec49ffe34dfd93e95bc8fb69fcacb97349f49375ad6e7d24b95116da465c9738e0ce45c1db70d0771bdc5b178c8bdd278bec9465f54f76f8b67958e1a8cf2ca75bd851e837579391503)
(br 72
(pk 8 25 0x1589cbfb482f58b7f92152cfa3517509e1be71646f38fcb8854b15552d46a3d5b31b4e94a3e627e5a441b2faa466e3ecdfabb7c69c85374a584a8d3ae793a13c2b13d1f02bced3da8d75b01ec57b9580fb7922108ac67cb7ffe71901b10995db486fb926df16a52f7ef2aa94a9147d3fc605b579dfc5301bac854e4dd734fbd27c7d8b6aeb970ac156f5b50f01aa84dfc9be27a1232e01a9c5ba1e30b1f4562fe2a1a15b5325c617659f456b7a1e1369554bb10a5ff47)
(br 48
(pk 9 26 0x2bc86dc16835bde405ff6ed93a0e5cb69ad1ea2c2eb7160309be8422bb79aceba6fe773edb8ee5e119dde61ee51e578cd13e97c756d2a74f3e10bef642e2519b57d82eb68a0581736151efb510dc4f26235d3a7de80da148a47fdcf48d36d3d915625992b3e2df6973dc40bfe691a09bea9c6382b32571a9e8787b86850bbfa3fa596de48e481fa2c147d1eea47f71f975c8e6bc3c2aa72cf1a29e553664b342e878278437da6fb3fcfa1674e159aa790dfc8d3edd90f427f1adf80d2895e61b2e2d8c996d9aeaa8fee4ea74e8dfcb6aaa3cd344b79b1c978af372a8305a7c05fd2da3a289bbec0da51e0b44f69669c2aae8f93fd6b784c43adb885104fe9d1eeb0f74f8d934ef39e63a0ccd8d7249b5b48e2dac93f8b9ff74c78b26fe82bfb10b057ff32e3bae6f2e31599259f0f4fa9ee9cc6a81ecd6fde927)
(pk 9 36 0x15fce48da5b8c5442a7629b3113668aefec7482bfb1154a4d672576969b14b64988a818148a05ff3d6272469b66b4b9f05df82317f651ea23994e35a1158c8965b4728bfc6282d3c17ed365ae9d0184c322d21a393ce31652feb0adda68ad2ed76925ccda534dc5e1c99a2772a53c724317cb8aadffc4202d1816286bcff54f1551c4bdca5b6d396258c37957603acc2bcaeea489cb018c35761a84956baa787b9922124ecd0a58bb7e3b0c5769289e3bada2db3e5bd1cdde48b794be6d11ecf29d2fd64dd6e49e322a1e0a0f058301ea7099474b35bf62f4137d512495db927f1532589e80f3a5ca8e696b2d44caed9a05d9e29fecb88eeeeb4fc5d6df0aeeb155bc938bca9ec22b4fadcd607a0ce56bab529cf329725fea894bb2878f3342781f6a29853dcca54e7221ee4ba496ae3dd0bf7e4a55cee1379dd60334cf9d9e6d23aa9a76971f)))))))
(br 96
(br 196
(pk 9 31 0x1a582864a8f3c7fa63f4e7d258f9986f279879fdd52a3cfa163aa66133cf28563aac574cedf99999287886ab258bc37899a5dd24414523fc3aaf14919f0798a7201fe48bcc1acc5869fcd1ecce831562d23b4458626fc857dc14bc164c0664fa50621fd8869491171060bcf90fa6782eae529c8e4dfd1be19623b9cff1f7ea9baf2bfedcda69f93a8bc5d06a23455e2608afe7f4a3ea1fed66250bd60df3bb4b6493f1e0be40bf45c7d15fe0c034f82e2774b86f041f7db0a1ef22585ceb149d5874acdc60ac67ce6d1a53948abb4b82c1a53f4fe8e27c37bb1f31490ba1ac5df9d4742bede53e7710ffdc8df8b46823cc174b02e837bcd139dd0f59b4b8c17f4c51cc59c33bf057f24bac8e670d83059f0ea547f3c57db988194749ba872bcad2e25ffcff787b54cdb31b4d59333fa1887fb7dc6d979fd18d2876b3f9d0cd7bcbbd6e8f0efe4a8068947ad840617fd0a80ee7a6c019d235b9ac352745de01dee73edf8d5)
(br 52
(pk 8 23 0x5657855b91f258b8e74b05c6c49069a92dbe2e149199def096eee0badf482c19a5a6875fda4fe15c9598c146c6451559bfb10106da55cd25669258051c57c27f72ee7f626b9b3f80a37a6d79ccb8d3525f2cd6538dbffc77c6ae80de9ff07ba2dddd5e72158105e8b4bef15f89898bbee8cacde4c90b8a818145d8cf8f67208773fdac631cdb95613fe20d96ee79ee8a4c8ca3a45ec28f1979396b86f150316f8bff798bfcfd51ec5761bfe17b4e4cd447285059f1ffe5cb8a7b70f96ee2a5ca7396a98ad5566478d92bfb59fe0c2b9ec35bb319ad8ef97fc281007fad754f733c72a380c2bff7d82946a2aa2d8a355fd1da593e938a1)
(br 184
(br 228
(pk 8 23 0x5529d0f26d894e9766a0c9f15242be6e2f4b93f2e8081effece9134e03627221f3e69c2aaa0e3e77a7d5599e63d60aa7586fa2ba1310a62d3efc7b11868921b5e878a6231aae6d94e9747b7e5760bbf7b22be13c1639692ccf4a4c5a73fc180ba49ecb38f6033944f6fd0f2bac3310d3392c62161c8a1cbc8ea892178ac509d493c548f5fcb0efa47f8c8ce1baf0cbf8d06f7e0bf4237d57c433d6227e2fe729faa26d8aba13fc18ab8b4e7f2bfd8df)
(pk 8 25 0x1a391c45efb755f52c072fa5dfe577b8b0b8c32aaacfb92c14edfc4a6bec536a6fe2fb135d95e158aa60bdbf6ce09fd368e314267b086a5c5c0a2e4cc6d05df7750a87136653e0b7a4885528f49555ae460b5582a1648b66acf96353f663caab1e5fb861bd311a57bed37530d3e2151f36f94e36fab94c1aa9b7e37d0619c2ecfacc9ffe24a506b042e1ed2454a5bf7795d09530910b0da46794618aef8b0d3d37e640a172905ea1953acc8f4afe52fb20a15d15ee56f94eb3fa6b3d87becc46ad755ce30ba0b2915d8d55b8ae9feb7f31032a85091c495fc07f2c141a2bbf978adce4c67dfc95799bb815fd4e9f4a5f220ba633fdbf7875a1f139764c7edd4eb32539291dfd3fa47cb160c7214d2ef0aaeb734f1f087c46b1ed52a474a53e39150692ccf))
(br 28
(br 244
(pk 8 26 0x5c2297abfe82e68ad44beb70502191018cb499c0bb3951f7279182ccdd29fc4af0aea0f9ef20b9b0e4537eafc7a70e77e63a524245d5cf498f2fddc59e82c02f6fad29f41bc9d11b11a19b3161a514e69dfff1dc729ffe4934e075dda6e6d5b86e35d00bb489ebfca7e57d3165723f3d82df8df33306dee57dbf13eefec90ee2fff6619171cf5f2394d5129e601253cffe7f1a2bb59fd1c2e1b5bbebac06df85eeaf214bec8eb7418928d821beeb6fdde2869dde28a9245b0d80d09e4aff1388cc1fb2ae69cf0fbfa3caef134d9a1)
(pk 9 25 0x13e7b14492ac495fdae84344b7799cf51740b82bcb757f571ff48067cb71b01b1427505797d62c320c510e28bb1ae8369f3964e72c5b14d372bd5ede7f0ac51c027f24b1719f95de9f4fe5423dcd35be451762712bf80d4e77a0c06eb69108d15d324e48eb71be15d6962834943ccda84f2c366acd4f12c35ec37786fa528403170baccf04a92aec64b4eb30befc833d43dde1a1b44e177669108e53ff216969f33b7e69a44d3bad451e697f2a49610187f23aded33d5cd27125de8712d4513b33c499f5ee6710efd1748d7691c47af754c111cc5a73f29ebec89d579e0aa7227576ccf227eb21f48a52df81bf0f29dbfec9bf3cd2960e6828b9c646cd32052343c1694b9e3a9b018cb33d48b4b8d55895d3131f915bda6eb390b8bc9bfb550deeaf2428375db6d1a19b325fa6df))
(pk 9 28 0x514fbcabd823d879b93f85c9e25bacc4abff8231ef0de7236734ff3f5494358a9b7925759ca272bea8b98818281589226db9e3998b999c9ecd44e4bf5cf34f88abfba77164a7dc2785cc6270c92bf919dc5ea267e37505fc9f599855e98ff9469f9b4aec6927bf9881bbce56e7f0a3798d10befc160cfa15fc94feaec06ef668fea7aa17059f161b3302eb25893e0d02aedfa105da4c62e9cb7e57694a0c17494f692d33ce78c77e37c4885cfa14ccdc5bbd09e3995da72df3e1fca8fa5253bf837e44c92524908150c4e6ffa7ec9de720dfb66669fc556e8492c27aeb309095fbcff3e032bd3f882b90133c258ac42eb273ede416974ee74cda84f245574e7f5b340ba145d66571b24a87fd15b0ac4cdaaba4a9fca89cae48a5287c5d1c8fee5ad6e49610ae87116f72367f9f0af8fdaaccf288e9d4fbf93eb0d7b1c74a8b714742c7336fb1ec3672239b1cf7a0cd33e013bfc55d524fe785765459aef53c57427648757837c0c36fbbf37eaec36d5c6e20a60e29211993ba8d9927)))))
(br 166
(pk 9 44 0xddbce6df253a6f96ec86d0df420daa747c7bbdcd25b779b6394d789c73ab072e91cc6c0f0e6e432e7b588465a487093b9f29399717ebc6b03cc68786d9ad77db740749929d212224e6303cd6eca1c37abf4cf39ed2618af12a1f762d9acf32987b321bc376ffe09f4bcd8ac8700f1aa9aeadd9fe2992e9339433fd783e6dadefb376beeb0609ffe369ec26794d07d5eedf14c87259b3a1cff46127fc9742d23a79cd9ada64677b7792667ac701a3d458426fa0d8b6ad9cb54c9474ee322b2a61b4650fe3612da8301e2906d5ea981edd97c0755b920e8847bd8da8a311dbca21907811063b7d1bbb9e43c2231b4364da7ab781e976990abc8f02399c8cfd3a808e90db8bddac57ae28ee07da6d2536ac5b71cc739806055b6bae6fb7f34dac561d1b0ac061b6734c51dd7bb1da6cd7dd13ec748c43bd1311aad46dd6f037edfbc551b0184d9a29ade3e719f7365f1)
(br 82
(pk 8 29 0x3e801fef1179d7642b0985cf55eeee78fb546c8f16da8f9e5266630d0df779ea885df6c7d304cc66da486bdd26b7aacee2f3d55d7318f07716b816103d06ea539c9ede4462daaf2317b8cafd721ccedd62b515fe465a1dc9364317acc99ad5aedd3e7d5ad263b9d0e812b643a6237517abd412da728fade67fb9f40748eeabc204d09e7eb74cf8e34dde89e7bc35ced78bcaca836bca8b13ac7873fd9e51d015143cbc3a075abee6331d8518f2d3cafe3152bde9f6567db918ff7ba3deb8a498d204e3721bd7ba0e6c439097a7dd429ce3988dac9bb785fa626fd4a9c78ff)
(br 236
(br 52
(pk 8 25 0x1455f31b5d665b5e79e9759a3a6769554d92eb56b80e8794e97557f9925a9cf42974c966a5d4177aa9510fd85713d137b726f89a764e648c353c564a13191546dd189cfcb59b342eb709b4788acce7237c04d3a5c5bef773cf4c9cacffd5f67f17613758e17614bb19c9fe6cc8eff965463bfd2c15fd3633af732bcccd3b271509a5c06d4fe1bea71ca3f64b77cb4b857a4267f020a947fc66c16d4fef9735d0ec8b8df4bbcb74b68c3599ea9ef9172512ad73ccb0cc6a979e40a85e4b572c2b333b48ad549bb72a0a5e3a66bbfec462b15fe05f219fe0cffaa9be2c4dff3a953f97bed37510257bd7b)
(pk 9 33 0x1ebf85dfe5299eaa5b8b32d2799225a5272252cd3913d99eeb889cd94a0ba73fa7238948524ff2e8f865fc421524ab23e2f24949b25e9c99897c99c177e23ef007697139138b9960bbedec1725ad4959279666099ee44619e611c4e2a25d2dfecc58689e5c1535fa229f305d733b4acccb62727f815cda9fdc73633ad4af3cdfbd11e28bc6588a852e6c1f05f20b27b491b34f359fd1ee19c79da9a723c4ea451fa782ee2c379999f952e992cd3398d9bb27aa7aad09e65bfa5c8e69d1fe6d1c7cf21d4492974c97785dd38fa52d09ea7cfaf32279747e1e3f8a5a3c754588a999a6ba46d73cc7b94e25b345e59b24f41f53d0f736d50eff5fc13c4243c962777ba734efe9499d2e8f8562e9d904f19d61aab6198896aab31544dd7b489643a3ea2558f3de6554702f3f7e670af7887bdcba3ff79ef344bbaa6d54a3f66938bc979b45cd2d92b680981a5c04ce7b07bb9161c3c94f383c09ecb05e910db48cfbf1b2539a704a87827fc8fd55f96288b82bff93cc95d62c359be5f5316c343ce7cd9f54e97417cd39f35d233d53cc931aa8fb9c05d3617b23dd41266722666aaddb1c4b6b9e919f2d28c366a9e6c3dd))
(br 194
(pk 9 34 0x7f1a5b243ad7f8065d731cc0fe338ebcabb71a7fcdcd2af1b2a6379fdce1c75ffdbb4dd530deab6098dc9fcbc19fe7f02af39833fa5ce734e2b0dcfcd8abffae3f86aa621e7a5c5b5bc979f3903ccabd6e1b6ed07d4193f52fb76c7fe65ac3dadc5672ddd5d300dfff065e739cba9d7944eeb7d01b084d1ea24bbc84ae45b8dbd4fb537ddbbaf0095a4cf356758ce9bf8fa4b5e74a9e92ddfd8e0f9a7e5a5c624af9d61e84ad909e56f5ec71d69d726c9b4c2af1bda4be2b26d0b1d66fefbdb23cb18ec78d3324287a6f0dae349b5d6ca6e75c2fe8f63a1c7fdd3af49a74b478eb3926fb99da68f1586faa638e6b6fe5e0990bb9f707d546bd577bb2132519218add48792af82686bcf9aae895097831ccd6d3ffec1b494735bb04d6c2ea19af2bca8ac3676775f76b82ba2e2c36c1318bfecc27563f23c97eec5)
(br 12
(pk 8 24 0x578510ff7d98bf99753ee991809f1f2aacf2ac3cf3f9623a9143d2e8dfb724ced29b43cdbe01fe66e234f1f4ba36fb24c44c158bcfd3ec43fcd395eff8bc84fe5879b4edfbad1f696e494ed77faa5b967bbf147ca7f5a7cc74b31137d34be78df2a9bb88d087a9a7da5bcbedd68309b0a3d45f5a63a5115aee4939f528c5aefbf19f4ca9ee499da646ea63f2c15ecf38dc13346dfe782b1fa7faa7f238f3c66c39fa71b4baa65b34b0dd68c1be259fc093375ee8e78d2f1faf343c25a3eaecfbbf23be6675b398cba6490fdd77869275b44aaf5527f13dbd1e91b0a884d6e7cdae1ad29b349ded2c866dae3afb5bbcffc930c81aaccf)
(pk 9 31 0x4a43ff559ace74fcda0c280c99a3d4f2da02c2fbc67a2bdf56ed2cb6beed70d24e89cbe8f76fa4d6f3b90f8bacc45f168a5579ebc9335580ddbea28f41b08e851ceebc4f33e58d2da39879f2dd90bf4fe2515893603bc99c171dd67cdd3bee21a7879f4cf87e69e649cdd1a4fada37c2dffde55493ad4cec715a6e4cfe149bc74b05636e26dc89457b0c7e4578dfc4e79b5198bf929de1afb99c618f705f271bd9fed4379fd9abe257a6bfd75f3cddea0a53c349b4cd13e251e7aadd7ec35aaffa0c8cab73d9a01fffa98dcb1cff6f6fc9b4273d4f3bb0bee73bb7d5754dd9bb5d1ef2a2fb2667aeb7d1cb5c56264af6b4d90b3229fcac72314ed54f21fd96095d9245b6e9eadec4561deabfb1c6494d7234d9caa97c4aa7dd29eab6a89c1a9756d048e0bee03b9e3dc43e41be5b43ddbaecf1bd8476eeb84b5cd3f96d66886dd5b3934fde3bc37d8eab79dfedcaf736790f1250aab4957c9bbc6c2cd62b3ce7e596e7ba4443d63d9cb4aab5d1ef2ce119eb5cb6a3dd6bc37b089bb7197642b76c77ddae46a0a5d3d4787bb752bcab621c5b6dfac32f2ea87e95))))))))
(br 184
(br 166
(pk 8 33 0x67422a9896ecb8d269f0bcbef5cf47b5dda462dd3e750f73dae9359d58f44b79f4c5ba35bc561b14d8e9f3be088d536bc4648e4207a0d2e72dd85cbe9f1272554c9b47312d6f3d8b6b734f64d72f267561bc87045c823de21db6693aaf1ca4f30e24e718b83224b73c949b40f7d8a66d90eaf17fbe6c9f3d8da349c4b17a0dc6b74d98721d5e6d90e4c54e4d669701d5b16c9998749e173badc5321cdb179c95736af9b8723790e64fb77e23957a376ff61005262f7d8e6fa09c1b5f01383c63496981b9f2b10ccb1052e443d724f6b3ec192e0db5c6b2f7b1d01778770b10ad8eab6b8c95fdae45f83e31dcafc2c6dc1af1faec6ba99ebbce5a616c6dda30e85c62b628c5)
(br 96
(pk 9 25 0x3057c044432d64bfc19ffae2b5512c2eea579ab09e95e0c9af58f07222830d9ed823afbfe340669e2757d8a2fbfada76a0ce4943603359ebed8b5d851e179b1d95f3ad796e3a6b7d1a72258f27f5c8fe307ceb8e321ed78cb5d260fb1cc6378515b1a3d9593faffcd255af770adae32fe6490d8b8cef565400fd20e6ffb149a3d8417350d58bd1ea3c5248a876c7bec525c0237fc4214e9e99dec7726ffa0d2e356162eb2b3f9fddc85da16dc478aed153b99c17fa0dc96e8f3d8e933017d4b8add4e495846455772a3541bb7487b4ddae723bc98bffd56b310c7954db10ab161144af67c065e7bea764bcff36b655eddbecfe75564335c94a86c06c2b73d3bc5710dc6bff49aa6b653eaf4dadc0677e224f10df5649add560308a398c7b098588a3b927ae570416ffc182f68ff8e10ffc691e1a9bdaefb75de27a6229898d5f58a67876bc9f4a564f3767a57be8bda4aba9c88e95a61b05e35dbe9301c2f43ff41bb4722b0e41beb49aa3)
(br 86
(pk 8 29 0x3fffea435ba5c73015585c4b1fc475df6e31d3f9dce5d74cfe5e7f9b3d0184d851eb6421aa17c6ffe4aab478e3ec86f463bbd4d951d7fa6c74f40406136147ad9e67864945124d47717d09fcac733f990184d85938d3d5f4a9ea3c879a88cbe288c462a3c879a9fe6c32145c149647950be08a315fe7a34a68705e17ff55b760f9190f7a3a54ae157735c4cb7c2fb08a3cfa6a07dd5845e8f7f088d5c8e3fe9b96d478c845d5f602dfae6c2eb2b9dfbcfe352b23c6c46e735cfe8da60f018545f7a32ead7218b5e17b996badce5f66a46044bd5e4633fce71f709c8c8a1a957fce81d9bfe5b57bbb7c49dcf6baa98b3f99233d75027392b8d83)
(br 66
(pk 8 24 0x43852bb6fda6ef186ab60bb22a62984a8acf5bb01d782b2a84178a6415b62fcd8afb715851946211dfb08872efaf12d8e2f7521251d0a75d3d702faf17b476445dafb157531d185fe3d4798e8c25a4f326b759a8282aa75e6d96d60874eb7a4a6d9190e5e42305de15267cd36735e6dbee030d8e809fadbb19ea608cd50882fd85679e1ea09285d71cf6b0e2321192f77ba8e7d926ce4444b5b2af3075c46ec896b645fa4ff373d2bce80c26c211807a8d7b79b7d3919af07cebc255234219ab6385fbea5ff10a52bc947b6ca6dc67fc129842f65e549eeafed1fcbcfe65375b435b969ab8d)
(br 46
(pk 8 25 0x1285c37bec225babdb6dd8c867482ee723fa832af39c96861aaf85e341aeb9ceef0d70aac65895628d7d3319f7eeb70a93768d7a9a6769a8a88e083dd78e54d76704845e15ab1d3d56d8e62224381eed41bec966cd7c5d90da0d85d4f99ed569b159d5563254d2e58e2114c7aec0fc13124e353d254662559793e3183e3b5eef18a3ab11a50bca61d8f2a8376bec721b9182e9454731cf6bbc8f32e78ab685f71e21173cc75d8e3204e973d9cba9870b9ae1ec7bad79198cdb48d8e3a7abe3d0f93f5643bbcabec9f73d282bd5f6321d7a60a36bbb453ce6b4f)
(pk 9 23 0x9bbe8546537a4dbb73c0f6fc97f85fffc6c42857b91914558e9b77c79564a7d8a0db54978f7dc65daffd42f9ac09c911c95304545e56035042a122d6cda998e98ed2ba97582e71ec6cce0273fbda0d3e73bab3495d6742593c8b7f9461b1dd61b987e1cc1ef2ac1b8837fb756fddea9b350f24e0d07a3039e3e67049b859705b526e574c7ce628d884ce548bac09cdbeb59eee797faec6b8a0f252d863a3eee54a5d69eeb3fbc43233bf157137fec59c0bd48536117db4aa936ea07a5c2ff3ca3a2e19351fd1a0cd763e2578a6ece8178761cfe157c158b3cef443de179a9d93f888b83a5e23ff3612c2e873f8d4f69b4a178557e32bd1e469ee573a992beaa6c7b6b35dc91e46d2ee7557a1ceb7a2169ef2a0a75e20279736f8ffafcf0eb398856ec87e58c42b1cae978af7f0a93d876ba3c64eb55569b19d19576455ff621442ccf1efbcec9c9ed2f3dc1464139fd1ed277091aa9b232b826b8bc00e9889ad6f579cba9ae57f9ffed1e427d8a63cd8e4ebfc2993b214ce2d53ffc280827215ca764a84fff0a09e913e5f5cb8b9cf0b9a9b34f))))))
(br 192
(br 166
(pk 8 26 0x10b771e6531a0d56862b010a4ce3a2bc5e1e3b8e92b5d2606d9fedc382f939ec0f21a221fd03745066b6edf4339d71632dda4d066b7d17c228937daae8ada0ce01ef15daf345e73581e6341aac061308bedf6dd36d26d927846add768630c6b89d0f29aa99331d5b80e439b66ee6d37bec7ce4ddaaf390bfd54af037bed376b8139dda5b877681ade8b490e8f12c7db4a3cf6abbc4b6bd3c7b366bfd3bdb669c70e80d45fd0f0890e9f3e6aad707bd9d580df55f5873fb6c734790f2649d4f1)
(br 162
(pk 7 23 0xb92be3c57dc061349acd8e11797da6df4e76955047108fc39a8a78d935627d8a9306b07367264c55c3466ab74406eef5e320dfe57c56d7ea63bcde659d54d479f4b75be2b56cefae18d7f1cd79308e6559fd0d3ba8a7d295)
(pk 9 32 0x26f7dc67c4fbf57dbfaac6a02eed54c17ab71866cdf475d761c88b6d7ca6bee5b7faabc9ff5c09d44af0da439f33afdddbe1ecee5fafaadd9bb5346bb3ad3da556a985d2651d715e67c81bd5355f57f6d8e984aeaa4390aadc63a57f99b087aa6dbb0b8ebef64b65bb598cab6e334fc84ce4ceedf49a6c755677699bc6106daf71bc86eefaa759b3cfdcee936ec7556b68be1f2a6ec553784526ed36d4fc4c53606973d9ceb735b0baecc75e0784da56ca0dd95a908a4e721705daec7f81b7f88babc87688cfd8d0d4563c478a5f08b7d8be61d7b8b8a04e7cc071963b3485a6895fae1a6518caf099eda53e1e46d91ccfb2fbaf8536c731e6127cadc6af47adce8866442ee00e1ee93695f0ad747aad669bca6bef44a84417c09521823ae833926d49b7607aac0771b4cdb0dbec28eff0c3af99a54cd7daacc6eac701c53aa1a7897fe2fbff555a8941d73fbb21bf0e7f3a07b08863df736289d40da4c9aa5)))
(br 154
(pk 8 35 0x3ffd5aa6d6e1b12ddf768938138f3ff7b0de831a8fa1e03696ed8544bc1a01a986f3ca0dd36d79f7ad37b0a8230fded29b8c7f706eec1b45fa94f771d01c869f1bb3b8d0dd841b5e603854b22d66fba8a3e87953a097a4ca85ff63ccd67f1b4fe641b6cc0721a4c1a75bb790dddaa980d856ea28d1e233e9795e2381c09c5b5bb8722d53149d0f17ace88a8567d1e57cde203bfdda9b0da1b813bb7c6978345f8a891d584f85ddf56934dc9b54f0dab70deed49e47fc26e07450f1b68dc9cf8b6464386f60a66027b73ca49a2d53599ffbda6fa76fb6cabe1d6c927a41bdac5eb7e2127fd7c062f515beeca9893becd275990e1b54f12c3741bb47545c875261b4061bbb48d450d1ec2f216b6845679ced73d)
(br 167
(pk 8 35 0x2eb5578ac9df707c5b82b15c9ed9ce82b14075bfd82be6f3b7602c55f03d066b0184c64391143914b0d1f39c5d6a933d814dacc343ba3d263da359b775e1bc4656ad83e0132159aef219500cfb0bc4c4033a0da7ce703c8714db24d0c27c2df62a3c2603598b98cd8287c148656fbabc2cf9183e1bbb46a5af74f766829ef081e47419ceb37dc260332abd374f26c682992dca8270282a50277576a4c6c1f7ddf6c255f7a0c0f3580cf613194da4f59efda56d0282c058abe12c94b0e9eaf391a58bcdad2b6a6cca1bacd896a5486ecf0e1f78b8da68f36ce506a798e693e728314cd0f82817ddbb283c382f0b93c04e5f433ee6d54b24c5e2e06c5460bc1385d9b66b5578cb4adaea4b8e0be5ae113d)
(br 190
(pk 7 32 0x39a9a4c9986d12722dd90b7d9cec75786a0c757d8e961adc563486ab460309b0bc812b3322dd9fa24e2998707c36a4c68e874bcc93b88e7ca8873a8d07ed4373efb43bc1386cc3cba586ed36d54b6edcdaecbecd364b4b2afe90c555f880b55ff1ddfb356d16d631e23c1673adb4f08bbed73d)
(br 112
(pk 6 18 0x25625795d186799298ce5d4325f6279ff1a0bc398b79fa8f3ec2bc82f543d1f34e2e64a9ecd)
(br 163
(pk 4 9 0x9a1cbd2abc6485da46eb)
(br 173
(pk 4 7 0x1791917c3b04ccc7b4f11b9)
(br 194
(pk 8 24 0x377d6bcbe34ee03909539f77d0f21c0b430a9ff5b5cccabfe16879f2bbee6d790de4589390e03db22f9e664a1e24edb17e9e2aff80e9b750f712c84870dec757c984dff3d84cdb3944e436397dd69332baadaaf3a75fb2ad5327e0c52a71e7500e1bf761b40b9316df2ab4da0df6c710c070f775b1d56ea64848777cdb0d00ef2ef90e6db1dbb55b8b0d1d05d79e4af2aab4d86d8e34eea170bec3472c715fe26d7642c5b5d428c86df64fb282cebfd36c76487b97a515eb6a3c49c071d7d8543d4f60fdc3706bed8474068fed)
(br 206
(pk 7 32 0xd3621782ff9ffaabd0f26d7dd7c4b1cc0613612bca9fc3e1b9378fd06f7f57f9087c73449afefc1b24fe8a0a8605938f3f847f4bdde398ad9aed0184d85e5f70dc640591fdc51e17ec499fc64377998b1a25a7c2a5bbddf7d854790d9adf9c8b0eb6acf217654f3d)
(pk 9 30 0x9bfe1a634f369a0fb87027158f3cd63ff5f099cdefb76bee4377dbb02e4c2fafc472c7311a25ba990cda8af9b1f7aaf951d7eb0bff905fab4fffdf9d94f8a62498b1e1d7dbb5f777c0f3921a0dbf5792e8695679afff30e2a6be2aa9630c0bf2b515479932781d1556d2b52fbf827578fe15e661cef9aaa598bfabcc99ba7ada058bc99b8b77cdb05f249e6fc553dd5c5b90865f5b5df059eeecbcbec7cd95c5bac79e4ca5b66c1516058745ab25f1c2f1a1375e0390e1537bb28feaf2d2ddaacea75279b6772a94e3218c96efa978359e0f9c916570bf4de85042ccc888e16378c3e99eaf3f85ef88f27fd058c3552c377ccd99130e5049527b2fd9fe6c2fbcc3e09d3cc4e82da89ee47fa542561c6186e6d8c380fdf11e9ec75583ec58c3a4d5c65670ab79837b0e5fcac73193310ba6927daec8974cf0b0e87c64ab8c343d6a2b2e8edfadfad93391d16694dad47d49eeb09ade6b0da1bc9b47beaddd7bc953ead43efb2af1013b39fcd6b73c953ecd78b28d3be1bb1ccea7a1e6492ea2cb76515736f0e24cfebe48e69fc1f7d90c759a0b4dddaab5bc26b753d6a7b0786fcc5f609c2d3dde60ac3b873dbb2efabdd7deb6836f485c5a3))))))))))))))
(br 196
(br 166
(br 137
(br 149
(pk 7 23 0xe436bddb6cf85a57c62982b8fadb4d23d8cbe398be8f73a6e013959c97d7bbab7e65020118cfc1f5482e02fbaf9939cce7e8365b0be2d9dd3e3fc21fb932f789fc2b798405cee31cddabdc5b39d303f638db4d3e785a65f5ee2d9c852677b00804ac734f83c5f17f27b7308fc1bdfa7d7b994ce7207adf761378d81399b765a9f16df63f2f)
(br 109
(pk 8 22 0x31ea60debe6ef6c5f173046e35d8ef5277ac3009dce2456ef29731d199e0e69a77dfe11f3e33b673cf8ae0f3b4e635959c809c08a796a51bab6a62df4cc25c98f9fdc1bc6e2d49e385b27d6ff685629dece6764533f1eb63756fb8c5bf3e5707c9293ef1db6f738ca04c9dc63980a4dde3ced2185c1f5b8fdbb257d97cee3981e2da94f80fd3e9cea92c324adcce04e1bd9a398b7fb4b507c492cafa1b892e669779c5316dc67dc4f3c793e56b7252c56ee71959c2dbea32dd283db0eae1ba2716d6e97254fd3c29d2486a963be97df6adb918731c825a46b73e62d8e4ac8f9f2f8cb8adf03682783d1)
(pk 8 29 0x8318ea999cca8f04ecd07caedd29dc62d8978f0dc728cb9ea9635bc03bf419580fef1cca2fbd315819755ad76caedd2fb4b4fbb5a6ab6d32496fa0eb98e6fb8fc5e513246e4610171f7db92eb77b168b67c5b3dcc29254f34f34a44b5bab639bb65b8b961b7e31b933a0c0f6b16f04e5f0cf39620afce576799b7d293cf5b1908204ff66ee0e5f3b810b988df0dd2b02630df0098f9ed355b013e2a928a3d524b0041398d292fdbcfb1739e4809fbcc5da920279f33bb2e715316a0ea44b76c2e14bb46fd1d11cf6f26d1cc5f1040a5f0886570cf76404be170e637ccb4c29b920ddb05dce5e078ea1bd6f76bb62ec9da6467382704f7d2ee526e03bbbb5b6b052f84b958c04e4b7c5332edc611773c4b5bd82659ceed91aa53e7686eca2f4bab6d3393f11adc7f8fd)))
(br 133
(pk 7 23 0x77aac738e8d2f4af8bd3617eada6a6c5e67c4ab7dd3303c1d7b39d6f73fbca99734b9438bfbb0e8b8be35be933399809c49c5c743a366d8b63f34e5eaca9e78cb898f78be1b7b26e1276b733e2f8a9f7cf90e8c26e72870e73e1700e9e923873bbe2e369639df9a7b2bf12e2edf80e1dd336fba27557d056ca89d7d6f76cdb0acbeac0f17dace73998c91c18dddd9b617ed)
(br 194
(pk 0 0 0x0)
(br 74
(pk 0 0 0x0)
(br 178
(pk 0 0 0x0)
(br 157
(pk 0 0 0x0)
(br 125
(pk 0 0 0x0)
(br 117
(pk 0 0 0x0)
(br 113
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 127
(pk 0 0 0x0)
(br 197
(pk 0 0 0x0)
(br 151
(pk 0 0 0x0)
(br 135
(br 149
(pk 8 29 0x6382701a1ecdab696db7640222db6ddbdd6f3b66c0776fa9e63f6c2653e6f156ee5e76d4c04ebe76bb693d3e9bd0e036e83eaa49cd2776fa1ecd764e66b65f70dd3643aa6b32fa9e999dac38be533ec9bfb406aa1b7f73e13699f321d5359f3ce3839f6c75a10e068c036def3e0398eb6acfadb27f9e0d96c5366ade83d48e7d48d37dd559b5201d9169a3ed4aafed6e4b09609c93cbcc393f4f282be17b8d4f794cd38fe899f753c08246a54f97633953178df70e0354a1eecb9e9b837e7ecc25a6d4f77f299d09ccacd7984b7d8d4b4f84d69370bedfbc1b27d9402773e9bed372d69ab7cfa9eee35ccfb36675ee6577aa96e88ab36ca68a6afbe8273ca1b7dcc3b9ec701d4f76c5e2f80ca3f5f74dddb69667769b6b36921c4383e7ee7a9f37821cfd61a9ec755e69a58985fbabf)
(pk 8 30 0x1a51add076988e886f0128aacdb5a03f57ba239b478bcbe559fadec773cfadb5371b9f6dacaf3806ce01dac9be9a105dd7998056fd13ecb84da45e1ff644cf7452706f51ab153b6a7dbaab17a3c6d28b9cddef2894c25a886f17a4f01d569ee39bbcdb149ca326b4b7631baef49ab6025aa977b793736d53071dd451fd97e36cedc9a9e1fbee1bdf66d90f56b9809c1f032e78e55cd927a675db1d68ebbef39ede49bb673d693321c26879e60328d4da56f3ef870de7d9fb041f1b2a60270de95f9561b698086f0a52791bef74c70a6e78fed))
(pk 0 0 0x0)))))))))))))))
(br 160
(br 137
(pk 8 25 0x7d8163896bed563253baade0256b7153c70bb58b7082eecb9cebdf95c9ee5a00d11704e5a9ce730631c1387cc1395a1edf9691ad56e6335848b954ee8e7013e38e71744eeaa96fcb46f9db5155baa2754ad40e159683c3180e31cbe17b009cf7ba8781ea980ebdce4c6559951232d4584101009dce1b9e661cb7d7b8f32b69a6381cee0df676fc378402733ae2716c1b5c8e6dc7cc1e0dbd9d1939d3d9c8095)
(br 131
(pk 9 29 0xd311cb0cb6270b9e530f51fbee44f5e193d6a88cbc44e57c92278147c499de3b734e7fbcb7c402ee736802d36fde32ad9dc3772396b4d819f3fba136374997ed6157749dcbf01d6bbc757b8c7747de5725728fdba396b15dbb122da76a2a6d436b4ba8e872cdba65beda8f96e8c5b55bad6f15b11be4f93eee09c0ddafc837c394f2a6f0990e399cb44e03bb7c63ca72edca9a22f56c57f36f52bcc7a91d29a0f8e61ba6fb995e31e999152e5bb54c633a5f76f09bb2f87f6e5fb7466ac22f9b64c6157befd433569f56d260df8c1f098e609cd3391f86fb592796e353791d56879e684ea931d878730afcb94e95d5b192a6de8c6b1ac6b1a46c23b53f3f4692e6741be1b718760eeb4c578fcbe75736951394fbcd9d4a92baa2318b1bfd076dc085ff52f2a65bd505d69ab7de619b937e30e67f72bb272318ce57269cf856d339847f41bd56b0686fe457af857a6b8da6f26b770be1afbf57d07d843ab755b342b0fbe9a6811b8c9dee4c9718f3773ef44ea46d68b308ac8c1bee9847748e50125dd78e67d57e99a73e570ebb94406a83b55c88f8d36f23682b3a4f73f0af0a7c8ea98c9dd3734b76adc60ed4afa6c05445e6b7d937b)
(pk 7 28 0x9f10a9e2ef5b8c7bce97c368ddb5781cef2f18a9e071789144e2dbad2e02b7a20d5ae3cdaeca270274f80a5dde6b76c8f1c63524598c8ddb51d2c207aad06ea62638fdaf206f1cd8a7a4d536ecfd441f4dbb689c0f41bcbabed56df91afc64e42e7b)))
(br 174
(br 137
(pk 8 29 0x22098769aa7918877d8310e072adadbb21a4c72be770e6746bb0e7d4d4f0bb875b224e5f62e549e890dbb1aed267e39ed608dd919874a659f349bb4eec25e237d653080e1bd27b183f1707d1eb64db6e89386d3e6c132f503e2b2a00473f692a7bb12f8f6da399dd266d80eb9b08e96a562b5e2bc5d82a0b764dadd49bb45f8efb80de03ece05ca4c61c5cf9bbc17db4a9e3d11798df7116d6c5d7ecfb007a9f5a91ac5fc21b769368bcb74798e36ca2a70dee7d3bd114c9b96cfa730cb6fde32b9607f9)
(pk 9 33 0x1f7362b21b4f131a984788998d7b1c0bf4f12aa329afba7c051e9b00ebdf67b099ce75843686c0f41ba92bc9c85cca2d7098e6f767335a86f47dba9b817784da4e925b6a5c136b954e6edcd6b36390d5b515cc562509bbc4b7dcad87f3e6b36cc7f58e973095aaae6dd54d823cf852e355e0debfd4c2399b197cd6ab6956dc69bc1f63a8a6ea4af770bd2f1e153843225bf5ee3514d86f0d6fcc24a5cdf537a3eb55ee1a0c8e1726bb7187a085ee5966b7b7b6d56c74267719434acc2a94ff7b4a3308fdd58e9bdbb47b482fcb85c346f0bfd4f9d4a6f6ec5ec726da989b72533a898e66e21fee7df8cfb562d88d285235dcc7301beb6c6131cd5e4afbb6d55aa9cbb78e8a9daaa584869b9add6b9b8c27a62a72eaa39b8df76fc09ce5aafbc6b77f204ebc7e02aa0fc0cda8c99508c9be6f1ed))
(br 176
(br 167
(pk 9 50 0x11adf174e3980b1c7e0984cf76f9333cd26fb8a65faf122648bd1399ccaab2df1b39d7b988cecabdd13818b61f6a81d1f55ac89e5237dd7bafe51dcfdd3827a68075b759f70de7384d8e794098db9ece83ec28f69251915ba9c85d6a1c6be4a1b4e6665725be974d82f5b2dee69bcf29d4c9ec86359b6dba32dfee3eeb77297218115a6e5abba3cafef34f4aad54a81e837918e01c0d73218a6399ad56bdc8d2f8bbce7758cb6ead8081b15f6d59156da6aace7c495539b79479889b09ec0f418ace5a465a6175afd984e48c6503b1478e372293bec08f307f1c56419948d5c173a1cc192c72732bca8fb15587de2803aac5cb6e433caab5a9235e930c8a397705c20b3e2f9580c141e19ef1ceecfbf717d41b302af8fcbf95f775598e6036ecd61347a6c6c338e55e92dfcbecfbd5053a7cccfbf)
(br 161
(pk 8 30 0x3f8515639330ac4e7f727f8f8b7efc6fb3406137d11e28ac0693196380efed29b1d3bf155cf82bf9fc2cf8efd396c9863ba527c6eb343d9a690df7e96157f55b24f27d8a974db7477acfafe341cc78a0b8e2b6a7f03f8d53e9f47f88d61795da58d63fcff3e63567deb5a85438c36ae319391697138a61be24ee4f662de5d6615b9334da4c260c89939639f3f47260fddd049dcab8f2c74bfd186db4692f6f3e98d94ee3d9d19a74397756f4bbacacddff25f13fb1ef0dd79ba31f08ad23aab067d0379ee073363e1b7d9bb7b8e66c43b25f330d7f4aedde471d0dabc566727d8b6937525295caf99b6f9fc2c19f4dbfc9317590e39dd0583317f9b3fb17ccdb7d4ee7)
(pk 9 35 0x14d23d86bfee58ed21b1ccdb7d8e9336ecbc0f5bbe80d84549f01bbf147d5054a1d0afe5f191bc55c49426d319af23e43b9c1595eb057f832a86bab8bea5c0f74eb30d54c37a0dbf12c375a8cbac95a7cf1f817758eefa5417ec146c74bd26feaff22f8fd532666dad92fb76bdf714d2ea09e61edb47945bb72bd6f84f98e5a1c32b9928b6f397f4febbc32ee9588701ad86300fe7696bedd0d1ccc5c5318f273e76a4b90e022b6eadf482a07f81a2ffee780d1ec21369ad5f5dcfff67f1b10e74ff3e0b97c556e3587df62b17ce8a7dcfbe57301b7464e4865f54d26770dbec152eec0573fd83ea3ef105c0f324348ee36e8523929ff3c86bf2e5c6c2ab693dadca8ab3901e2e3a2fd5fef2c27197c49cf61738c6d550d094075f799e70e46d016bc103f565b9d49b765447ff91c758badce3ef11baf0f679630ded6c26ece8e69b9f5535bedc7b133e6d243bf9fd9d3fbf0c6ed86d194783ee55361558e9ec04296ed3769b50abd2adb4b5bd3e1228eaffef2eb6139067f8b9fc1eaa1b80cd67384d6eb57d839b)))
(br 184
(br 161
(pk 8 29 0x2f1b45fd7fd6aaa1b719fddcaeaf5b2fb9fcc8e80c26c2ab0dc3599252a5b82714d77dbb36d6ca6c1f21d5e3f7df113657950a09cc47cc57583eea721fe38a91c3fdd8378d05ab317f4d97cfbc3d556e1baf65037ff06f15ef04fe930daa990ee1c3721ba8e84d6e72c2ab0b060bdaa7865ff2f957885129524f1d543d8938d36c06d21347ad97dd261bd8556a9b1cff885152f2afb5d72787527ff535b84c868f5b2ed0da9329cffbb00c56faaf4f9cf88efc46e7f7b3fa51fc6afb083f7cc0760b7675db91ca514fb907fea8f284da40f4d9cb0bb5db1d6efa8956e5bcc835dc5e55870ef5e1ce9febf)
(pk 9 34 0x34d35a4d6f4bab6bdc64505651ce743205374184c06d2aa2b01e3c65c43a0d5f49ff18245a4cdb2665f07ce66830de795f756c5ed05c2c73ffd817ff3a01ccbeeb64d693610dddb47becedc66c3bf5e32aad23a9bd7ba82fb933099e5345603c7a6cf28191436b49dcbd56ad8417b626d1ae7b769336caa8fc78cc73f814dcff26d9b1ccbc72f6ddbb67ffb690184d843747a38173eebe1a5e3aedb76e7bed285ebf2dc1de7cbe5b9cb54dece5df549f3f2f7d0ff0a6f6edf77f4b97e3ba521c2aac64a8fe24caceb4a5ce7194de24e03098ef89c81ec2830df764297e5e4ae7e99fc75e10995ef64a2082f650de7c9f720fdf7504f9928d632bdac1bbb2bdbb5f9a64aa09956c86f7d4b9acafb76ec72d0e6355af95f1ec7035eff953fbba4c2ac726e2e14fb6b70aebc04ee2fc9b76016da3c515fdb2547c18c6fedd9dd06299976f5))
(br 178
(pk 9 36 0x37a30a46bb6fc042372149acbc9bebfd56ed8feca75bb3ff3ce72bd7e7fd30184d85e51ea2a7ad41c8fe6f7e2f219dc73a4b797478ac17ab7f79349ad191e462b3bb1820f5794d9c8caebbf3ad305e722e6b23e6de48dcf31ac31ad0e57b48e8996e3d88c89e6eddbb49d7ab60249bae13aa1b4b1cc39afd319289f8c6871786748a639773de176d4170e879e61359beed2329bcbf498fceb445e0f852298d76438b602432b18d3773e3cd35614fc85f1fb917fa8bc56b73bbcaadac7276d45118ebcbf6972336a31675e370b74ba3af0f8f69be6c46863b2cdb6f0cd5271cc0fb29d4e349e14869ccd6f3d9acbf6ec2e9321d78130eda26d1d5984bc9f01cc6ab3f3a919d25d0e1d5cc8632e3d30e97dc6dd887ed91f917fffd2a17918271455e5f03c56693ab6e7b915b33da85c09dc09c075eefb82ba27e01834f705f08368c1b15b58b5396be6b2180a3ca96e14813b767b6da439b6934f77dd7301c547e7761fa073815aec7fcf7229385c0384f6b78bd27f654df62ac6611cb57951593683efbea0b8cda9775daadc87ff56f21a4c076eddb31990c62fe45)
(br 74
(pk 0 0 0x0)
(br 182
(pk 9 33 0x19915bc8bfb558e9f74518750e5f2a8d8879b1db06e8852b7ae69755fdb8c8754d3dc04e8c5626d446d2e6b1597807efaf289dc51767ed366b4b936ad5675e6307f1fea5d56ed8e6a9a9ebdc04db099ceb731a4d66b571a8f694557a60ad1a9efbb8d5ec72f9f97f8b08c81e833979750b985569359b1c65e47335b4d54570b813ae6adaadbc970eb1b4bf66ad9ac8700e1fa55bf52d37adfa8727e1f1197c744c3a46f279eaa9a4f7607fa7d7b68f35e0dda784048d265e2b0035fd48fbc7d0a76a130da9bdf72b8e70ab626f57c95605d9ea00a4faf2faa69307dbb6db36793a09bca37b0c9f7c8be87235be911adcd602131f8cbb95b76c5edb57303eee3d95919d7ee9bc1b9955b4acd2744a82f9b0adaff521d569bbb2e317bbe7207fd3bb4b4c9b17a31d68fecea5311c18870de9bb1c47f6a9abcdb73d4f0119155587c9b1b15ff41b4674d348c64a6b76ab1d0d9b6637d1cc2ff56b3e91e21907887d23efd55e378f62f5cc7314d5b698ac873bbbca9f62f833aaae6ea9d57e194df6ff)
(pk 8 31 0x18918e9923a4789ec0f41bb52ec22f39cc6f39c850272abee431d099ec8ca957fb0e51c72beacc4c55e6b31fb07c5745852e7b03d0613390270afe2a4b0bd895675e60dbf8bc54fc55186d556bcaf53fb13218ffc49a1eb7b28bf11412f2b5419fe8e79aae4f3f80daa0ad9aafb97bf84cabec28b82f3ac63c55ff54c543a55c5d959a0dda325e17eae68be7e3ad7dffa9e61f82751d23edcf2fa7f176aad2e739ec0f396109a0c7526ea04e17192aff9c6fbbaaac65a52e547f36ef)))))))))
(br 176
(br 133
(pk 9 29 0x67556eb9e1a01f57b6b50bddc36c9c858e0fb3474429ffb1a4640faa42d6155b9ada40f05eb8a98d5583e15cf016bb34db3186c758efb73305cfd5e348badcd639656e8bdf621c6abc542f502c1f3240757b7428ebed8e3785e72ab0a2ac7003d748f9a1ce66795530d668a86f0a6dabddb638bcc8ef6432cf8845fde69c70dc45ef8eec14c6992df9e54fb1c857bade3acd1cbb86f1957887693953726f2635e2ea15182f1ae79b673b761378581ab8305c37c3dd0e3f336e9179ec563981ee7bb203dce01b71e6728f754b721ce7c41a4b1ce378e7af3779a63abc79b1d1b9313939d6eafd2ce67b10b16ce92df11d5eecd338bce7375ece4db1ec2eac97235bc655e7b34b020bf79ce7207cf83ddba668bc961bed2dd9551cd6a426dabc010b9f6ec8cd2656f03ce7839b)
(br 137
(pk 8 30 0x17ba3c56159563bee359e709245316c561621e36231b91dde9f4c3e6b602e3fa711e177dc5bf530b6ec7290ed361499ce36059eba7ab0aeb98f6a2d2f311506e3c7743b1c7bae15b50a9cb05ae0b4974e2f793f0ef8b1c555b610d8bc08730673b8c5b3da9e2b0def23f0dd17d931f90a4f6ecddc7733ce58b7dd29aac6bb7b8da661fba88bc6bc4c769706a78ac55ae7d72613746e723f17a9e36628774e8c3bfd319f14dd6af21c9214ad4845e7d3f516edd39e990c96fc70caa744736205b1c8d8b59446589b60433bab51c9787fd7ec1596b18a8bd26fbb5d45f66ede9d)
(br 125
(pk 0 0 0x0)
(br 131
(br 157
(pk 8 22 0x19b5475a4ca1ca3fc71cd6d4109e986d7dc731e8475b0b98cf4074dabdc8a0acfade99713605e13e97665da5f79f4fbd664b7ae6977729f5961d7b3352e1756cca3b67d658e6039186199af7266cdc5ea0872d965769a49336a6e2fb785ae74c697f45fd6d625d6f5a329b5aabc9272cae2d56ee55559e65b4b0dc73298ce5ab5bb867abc375bd6aeeb3c732b8b63db4bb9b8cb956789837cdcf3b1f4cc7631558dac7a655607c8d8ed77dcb7899dc5e9bd046b6596f2d36c374d85d375cdc6af59e65f7a1)
(pk 9 30 0x1546eeac3c7702974b7633ea17dd1f47a827dc707c55b65f4ce970dd669b1e8facb1b9debdae43bee5aea74dd75495581de4d44fa376baa6f69747d6f7aeb328e562672d46336bc7e9b4be1dd80e175138cee4dc7f5cb4afdd505668f178e8cbea57acf1c7cd443e5be12dd19f5545ff71e9246685ebd27a82a3372e3d51232adca9b505d5d6f33096f368f3ed13ea3248dcd2ea67d2bedc39bd2dfa92e873b8cdb4541b9b9145c99b5baed8e5a483eeb0c67291fd710bea6cc6289e9bf95cf1ae538c3ee5d790f7718dd5269b50537b5ee6319ec85f566774a4b7d1f46ab6b0eae59f8e99c537dd2e421fbd4dcb45e0fbb6c28f4d919deb62aa14f7479d2133b1d2786d54df701dcf599ad823f5aaad7b4daeab0b887a90ea2560bcb71c1f5b2c24398c77a29bd232c7add197f566db465a3699ae76bd45d6772dcad5b2d6913125558e158e437cce420f746d2dd6b9447732daf558bd845ab990f5b7504a2cb56fbc3cae5a6ea232a6e7ce7b47d66db556ef0b8ac0bf524b09a77349bee674b8cf5b15f596f5aeb9a5f5f73eabecf4b035f7dd4db8dde7b3762e84a9b5ea8a63e60f8fdf7a2579cbb99))
(pk 9 34 0xcb26d541b34d15e36cbf6134f85a1ed673aa67daa9250f14dd64265470b7efbcaa342abe86bb7d2e935b8da7d942673bbd667d9faa8c30dcee3c89ccddbe43a5d26b77dc6dc6165aa9a1f4471db27db4bea5dc6eca7c1f1b76d26bdd6f21cb7764daa979a4aab67ec5f566bbd06514fdb4ab632852137de9a0a58d7300e6cb70297dc34c76e06b44256377de773db79de3f5581f1a7bae3767cea96f0fbeeb98366d0e2df3e85cf8fad67cca2062d8ad734bd7a30633f2b744999e8c7562b2d02c275ed74671e38086f4c7773b1d2780ee9d5436e3266072fd01e7b7edd32d78ee29ade1b6b8fe1ebdcfab4d33721e2632b4a6e6776f86ddb7d8fe7c2c79a1e5e17eec2d80ecd5ee2f39c268c46344f85cb9c6d2ab018471b5bdceb70d2dd1cd8ce1f83754f52c261a059c60303b5d5b1faad72c3c2d86d6f98e03dee06c2d73758b6974f75eeab01eda3e8fd56fb85a30e3c70b73c366c9b6384f7614ee787efb0db739fb69dd7b81b280706da58fc3dccbe34d99d7375919ce979f1ce5f44572acc7a2162f6994485bb49a323ec974e73f3419e9716cdb49a8c3d4f0430fabba01c6bd3b88cb085dd40f3979)))))
(br 154
(pk 9 42 0x77c5b4dd3e1bd37fc9b40f6ed2683190dddab746af0cf539d560bc8ffd8edd8e6739cba9d01b08fcb51e179416736dd754cd7ddbf9afde598d194f6d39fd1ceae43c899dd63c30f0ff396ff417b2b58f69f479966ceafe3ac632a3c64c6ddacd5e3f4d86fdb2a113a85e75e9fc8d4e133fe5b9d0b0ede3a7cbc36666655793335a6c342ffe0d14d7a8c30e8cfc2fa7808440b08a6cccc61ad31ddfbb0bc3f1b563d558fc5eef86d99560b35c78ae205ccad2dde16f86ee5a6ef5caad8d2df6d06a10cd4cedacede54f74a2ee5b3fca3a47feaa28770e8f1871f85dc3b4f929f3e753a9307bae56ea9e7757967a5b1d687e75af2d54df73ca16694d638ad4f5bbfa7d2617c12a37e00f6d5bb39a5f78cad66591caffa57f16719af05bafe16ab6ece1d826b6ed57a676b4dfdde5a7a34f3478ae2622df57c1c409fb56f26603b271cc874f804ed34071af31d2c7d93f4d7b8065660e9315be4cedcdb7585566b0b089698fdb7607babca3cf34dc6506630b9cb9f9e35)
(br 184
(br 166
(pk 9 34 0x13e17f2964efb8464c5eef3d8eadeb74d9375e55f645320d3780e1bcdb5b9ce29896ef1d2667757f3ff9564cdac37007f8e64bc181e45baec8e29c9837852ea02078da4f0dd6f07d5efa3a2f5fb5fb40ed5ff7dbb5cf690ddd5375ba6fb64676b9107fcc80c267ac7612d4782bd7e74069f43dcf3d639b69b5bced9bbeadcb4d7378447ad34db1d578f2adfbce7fb0bcf2aa6fa13695058e6b5b844b74c3ebded3b74c3a039f77b35cf764ca4396abccea0d59f7fc0d80cce9fed55bfc98d6ab18f0f33852edf6a8293c5bdfae3d55a4daeaf764d7e790f6656c5375c8736ddb14c5e5a1117f5e9eeb9ade2b35bec1b1377c78eeab0ef6a3c43d8ee7debc8253c6e32c96fa630b81be31596e4f1ec2eaab7d8a9fd969c8bf1c2f47b58e7931cf06613364d185f6e3beb8adf1839beadf64ebdd3ddce7d6b3ea30a5a6495b9f75ddf88e77681e02645)
(br 96
(br 161
(pk 9 39 0x3f80e9b01adcf6c22a93d88d558ea4d2e86bff1af915e666df399abd1e9355a3ec61eaa5803ff151d62c69a346678a0c7554b4bb2931586253fc2aacffd601b16348dc4160cb7ef2ba43d927f62fb75d3d3e765fd88bdf6ce1790e3a97417ff8780ccccc95ba4d56a78a8562841a0a7fd9988e7fefc11056bff0ae26495766efe2c142ffeab199e215d934589f7e575bebb642666c2efb10aab3145b8b0892477873f851f9f687e209c17b41a156927bedf53e7b0da0d8e72e1c28dd9a7f3f8a4ee5359ab654f7dbee1b47dfedd9aed267f1bdae035bbb4a761151dcddf7e23bf16ec6e5a7790b5ceff164f7dda5d15238ac382f14907db54ca9961be86fc39a56893d6396fd6e2b6293771d239a8ecff7ddda8347b0aadbb70e3a192a5b9aa4c2f50d4358334ff35a6c558406bf)
(pk 8 32 0x3629b603916efb76e7b1c7375808adde72b733b087b8f0a55f43234ea175ceabf05ed01b4bec1bc46bbdbeae6e321cee6b1ccdb4f9c86d4f0a3ad28377d536eddb49e32edfe7f4b95eefc5a4e51e5fb08fc3f24950e8b95eb473d41b0633363ac84aabd8bf97fa60cf523fecebf50f7f393535e0c37adffbebbce55b349da685e35db4dad921dd97695c5629a7c973a1701b083710bcd4b51eaf1511))
(br 186
(pk 8 28 0x3f8db1455bb05ea179925ffaa63f769961b94e576425ab74a7be26fdf89fc139ad84f67dbd79c5a541bc5467f1eca9c8f28a337cea7d7310a312f8f7f6ec8f2a57b19b05ea54da5366419af2bcbdfdf6d30bd88a88eb92c1fcd8501b4c261d6bf526cc86da4db39ddafb089ae9bfe2e31dc736773180c2672c2dd969e9a788aa3c282991881c09d2e7b396391c755e63beff988a0795e551861f762f2bcabf803fe0ce5da175e4f313b4eb47fcf447367f1c95299af06bf)
(br 98
(pk 0 0 0x0)
(br 86
(pk 8 27 0x832f57ff7658425e0ffad921cdb57a4d852edd5db9b7dab6427b7d6eff8ebfcfe53d20d2d85e227d8ff1c1b833f9cf1adc0613057fdbb5bba9ce0309bace4eb0aad1bb5e72fc373d4787e2bd1eb95fd5d62b690fdf31ca1c87e98f7fc3df53a191fbb8ee3f8f0eee57e547cca99fa4d84558edd857abb5aefb23149724be9b6721ae61e3a5d9e85d85d61eb55986efb35)
(pk 9 25 0x69a3c464e5c97f06e1d2bacf1afa6a1186fc95cae2d6673f0e7f06fe28fbe9ecf5c38f66aea069a99313e9a9c7c396b1cc46a9f2f4dcdc0dc5cf3dc9b0d74c5c2f7d85e8cb475c58fd5ec63c3f8d405dfff2e7b8e6eb2b85c6992e2c3770e9269872235da9b09b0a32b9e86e5a8f61c01e2fb06e6a1d1ab16dda3c4657e20f88d8e9a5a62651eb56fc5aed3575cf71188f17503ce55c323193caffe1519298f0bcfb47de2363e7119f7888b34f4fee786ecd3deb2d119c9e9a9fc6a238f3d5f864285e6bd4c3056af9ee0f9b68f3132026565e141baecd0bc17eddacd73d163f0eb165a619fc61cbb06cd8c5c5986ae84c5ae1b3976ba84789d7d925c9037ea7a3da3149b76ff0751be9af0e0aed70db9e933fc4b4e5f639578a3ef13ec59b80715cf3d66a524586e3a13696101bedafc39af8c787fd471e3363146225f8cb0ea715))))))
(br 192
(br 134
(pk 5 19 0x24f5056ae93b4cf716c755bb6673d98770e2585d9aefacd5c8b)
(br 166
(br 152
(pk 5 8 0xdbecde77109bcee209d3efb0b8213e993171f9a5958ff)
(pk 9 30 0x1061bca6b05f74badf5c67f98749eaf6380c171109b0a6c1f6fcb51ea27d60837d1dc5d7b0e6779d5b3aa9b4b1d4f12dfd5676eb9a6476395daacb0ccef3d99d49e4d822521b24827fb739f594679b877b0e37f7e716f39e8c3a38279f6d7304fd361d6bab6587a462fb4df8df38dce49fa660ff24e967dbbc6355a7c733bade6b0de9677b0e04e4926fd35a63ba71f8fad673b8d561121dda3f23f6c09dfd26a9a6d46822af48ab3aaf1367a97440cb426b78ad2e1d9f35bf802703773f959f56f08db8b7f4b9ee50e9f64f6b8fd56cd608967a932dfec6bfecb25c474db9df4538fc44fa8256e34187e0f358c391f171b316394172ef56c09c734181e2b35ad2e57781fbf0ace45254dc6047204e84ff4079c9ad73158139729d1dfedb8b7b94027159fadc7b8078ca08dfc8858636395adf813a48931754df484e7ed704f1f6de83358098db69bf670fdc8dfb3b141fd81f92dca0dde7b0973e410b5279078c9236d175bd61e960733a05f70dd564cdf676c731e7ed71ca523b44c36e5bb582f26013266e26966b31c75440708c83e1ccfcc6c7eb9c30cfb87d27bb6e3008c3d11f98c6bc569f67c61d9a1bc1f5157bea7ceb2c5))
(pk 8 25 0x16a8a7c2e0f8560b5ca73f05af0c34716d98745710aff0ea9ab55e3f07c5aeec7195d6cccb0a93517d9b6ffe414a353ef8c42eb409dfc2b5e9e53cafd302754c2a3f59bc94e9363a9e1f697539df6f402e280ed20fd17d9f98d7babfbcf69e4f22b35df54dda77e8b1056bde98f4f505f6d31e0e94f5ba62a22153d3ff50e46d166bbe0bf664317f5ad78d197a6a7afc306e52b66b5baadae5368265a89536cc17a1163bec1a64bf70efe4739ddf9b)))
(pk 9 42 0x15e5782c019ce4586f5155d7b7727b5d1ec135ce70fbbe11c5e46babceff7d8d57e61179f7154cca2ad77f55bc91bacde9f3d83ec2dd98b74e586672836a97675bf01f93e1e1d57e685f82354d88d27f7df78e157fc2d72a8a6c0fff859b6cd019c84cf6faea356ec618551d315793fd7becfee717b5ddf17005e2fbbb7c379ca7d06d2dfad46abf93cc3b342b7615f8b342e8a3d5646ead77d90bac4b77c2ef23f0f71b829ac7d753c93d0f36d6caa61b992c129b563f5ca05a3b371231abbefb088abcabde855fde43de4c32d056846b74b06a037279a86a65c21aeb9ec75de079a62673e4357aa21acda139ce471f97abd88440bd3d366dabdd7f80764df76b98645aacccd8265352d1581f27a6dda17ff51578fc2284e7398735b0b1461d4d951a0c393623280732abb05db6b85dc6767922b2f1941388ffa3cc391cdb08d989b2f7dacf15813acc074986e1ed9e618a7a091617199b2844d3ae0e63705c391cf664c435a61ba6ddf3246a1723a7c84c38fcdbe7b66b4b59a9e5acb)))))))),
(br 188
(br 84
(br 166
(br 137
(br 114
(pk 8 23 0x18e4cced06e8b6d3b94c9be6e4dce621deefb80dcdf01d2fda0d8531ca56865cb3706da4e0af9e0386d752d55d64edb58e4cd730d9d0e5471e1d733c32cad2a7d5b0af75aef210e3cf9b5ce6d37a1e90e898d37b71ebc96d122edf3d8fc3696b0526be26676de96f3ae796ba8c649907b429d12deeaaf14820f69f937bdc2b18ed95b852e1dba86336a4c37b749983e3f0cf0a7da73c22df16fdba6e4ac7733c72a7ce5ade1cef75aeb7ed2c1b4730dbb92f938f41e2990996d32f14b2db2ed2d6783e658e60db28ef7b96fb6d25dcb5ca3ba3c49ae5647a312cc74de8fe7972efc5f7aaf3eec70dd4f1)
(br 149
(pk 8 27 0xfe3ced8e9f3d22d942bc7718fcc68392d4d84e4d1c29bd1f07d0d379f71b1dda032e5f23cbc54d3e3f3b7194e5f3b90b08f5946c15c5e8605f70d97db6b8d3ec9c1f1f83c427a0797c5e37c3f7680a0e1b544209379ecbb2a6e5f638bccbb22210a72e92d30ec562165398e307b086f994b615d956d3ee078e6d333856376f0c3ad17b7e0fb755e2db8c7e493d06d9f32c840fef13e670dae6c9d57484be2f2bfbc43c677e383e1bed3591248b639d1b710b4d6e497b)
(pk 9 28 0x4833c76398b60cf2b76b4c61cf2af52c562459219910c8c37aa60fa8bd086aeb79651e172d339cb0eccbc6d32f10c56135e13313de8497c20af44ac5e1fe13d35dc664194337099f0a9e17963b1a6f03d44f6dc192bd645eb73391b1c9b47e1c624e57907d3321a169b0af9ae0fe2512198ce78b6b5ccb76b6d7dc5eb5ba5eeee1790d5ca2e67a0fc60f328762b590efbca9afb1cce07c86794c8dd33a6c5843b16ac8bbd3792e3b124fa23263ae5115b10f8b50abc2d5b443c60faa6a7af891c7de77329c69be3b74c6d2d89962bb70200b3b745361cce9beed85c7a378b3da76a27c98975fef05cfc7b574495a1cddfba3d53b1c5f02245be025e039587c25e02bdcc67a7625cb7c653b61d0cd37b03ddd61cb58ed2c3f83890496c394ec3ccd0c5e84420f025e90d079f3095da5ade134a3da24bdca60dfdf8252413c62539a3c394ec51ed17b29e8728ec9557507430e6f6510788f1284a28f9f17d1ec617ee8da5e4429ab55eb7a24331b4c973f5cc5aca14db695c9b537a3d37d9386f10c5cc6c79f04ee8e647a128adde854c0d107919584104ad6eaa939baca8ba631cf11b)))
(pk 9 46 0x64e463f11f5db3222580c7ab332dc6d35f8e6edaa6cd0fc5c3db7e782f731aef7ee0bd117fbab79baee31ecc1f54c7efbbb60315adee7ad1e96cf30a6a2931f84426cd0dedb5e7266975ccb66f5513e29bb6e316edc369dccb511797c7eb3c2664f2e39f78f98be3c5fd782fe5f482f545b2c8aaeed7ef5992e7efb926cb5791eef5a34afd4406aa263284d66d33e629b4996fbabc06b71ebbaa89317a24796c2d9dd6fd3e8b65f96bee0a75d5e0309bcfbbda0d8cbef2a8a4bf16c263be957865d73ddd34aaa39ba7b3e2b2f810082fcf3f6e96b5ddb1780e23d7bee46365a437c92d2d37ef59e9707d6f1cc136df1cb7136998e360dfd28ae577b9e5b158beb30df24a6ed30986c562f7d2cde603afcd2519f8f90756dda54e8bceb785202b9b6d25da67c0600d7fbcfb545f7e6ee01ee98e71cf978944bf746f4ee267213db7657750ca47d246693ad376add6f1940a7d88c8bdf7f8ec69fe0f7961))
(br 186
(br 137
(pk 8 26 0x69e560a194d4992e7e7b0dee1beeea579d4fc2af61f83c07810da011b0afdd262f3aef7684a3c56c66cd6965b5851e9f219b61b23ef717bb4c6b419a30a9d110c686f70c248ca6bbe56ef7dd56637a9f2da64ad9a20d1b0bab67729a630defb9b643a3dc349bb48cb483f503805f9a82cd56d7b918f7aaf8775caf019bcac2b659a133d37d121cac998fcaf1fa1b5c5e5f3da50ec2404567b6b99)
(pk 9 33 0x51af21b8c1f34aa664220303c74f6f5ae69e780f13025e996eb1781f842e1d6b90c330980c777b6975b4cc2cecd3d5f8bf1ddb91ec2a2035b9dcfc5355e5be3d06fbadfb4b47ac2ed60968bddf1fb4d6e3b3197e62cf31d1a6aaa9f2bbbd2eea83918be00b4f5b72bc5e796ada4f3ae35bceb3e4fcde0cebe743e2df5b24faf669e5b4dd69bd0874ec0ad3e43d60e2e1e9d654789f01af74ea085c3377d9a8f49b76ab4de3b32d10e898044df02066648121dc3882af69bda3ec2756f4f9941f1784d1ea27e558fd84999959a9bd1e46a2e185cbf17abfee1fcb80d19aad1eefb36bcbf1d2dad28669bb64df456830d7e9b4994427e469f3bafbee5a241d7a9f2d755059a13ae0567a1a0bc1e886d10a1aa63a76e1ade5345b95d6f3aa28f3f612f8a6abc7e8fbeeed8b6eece1811eafa7c7a749fb52be3fa812cbae517513aa1969fea3a0f90cc6e356caf42d723066f5a7bc75693b4fa6f0bbb69315ef57c43ab09944fdae64a86c1103d069f2d5523778aff))
(br 196
(br 168
(pk 9 33 0x79d2116f22eaef39a67c37953fe21946c7e1bcf32f8a8a237f0653fa21bdba2a2b2341d3703c64505f20c6362c79e705ffd7df12945ad0be2abddb1fa3eb33cc6117a8322f17b5e45cc5a2051b5aed660f80ec31e0ab422d0d6ba8f2d6ebcb276985d948d6e07eb4507cbe431b2ed81ec60b069f0991da4148d3e5f77cf3238bc6426af0afe477a4abecb93e2d21ad769ba0c6c1f41c0464f6570980dbad2ce23b53b68f7faa2b99404ce1d81ed376f497c2588aca27efe6a1942eefa6e66cf9938dcfb6f54c9f4dae49e7eb00c7aa95019ff15a95d2e670ac83bc8d93375a6ec464a0810cca45451da535d76c41f149c866d9f37f698acfde4d66f8bed32b8ed3e0a99408a017b4bb4bc9a5181e008a9f1bef0c25e879e61bacc066a51ed90e1ae3ad76b307de56bb2191d442eed9255e033503cfd261ad5bbe2b0971b486b5797591dc66d92456934dd735bcd63caf49835d21bbb7da59dcbc8e03095bc564301832f84dde7b7d752bc8eb30da03b76fbbb6ab0bbe952bf12bc6c0fa30aff0afc26a17698ede566ab21bbcf65f75159186c35d2cebf)
(br 160
(pk 8 33 0xc48dd556f2eb77cae7b719ddd43a776e658ef8472b1053d6619b877a46edb94c410eb18c9edede5b9cc47011932d5b75ad4efa689e9495c55fd64e26a6e176e937b52f9d69bdb98749e596bd45e6786de3dd11197b12d4096e7b3b2b0c3f7a95c75c6b7a6ec473013ada8ca6f499dc760fdcc3b751347c75b4b17d0a56f2b9f3091a6f4a51f2b8e6774fade0224fbe49f7d49bbf54a8065c0f12906d89948cee96460d6e9f973da278eaa967998c543a2acb758a048a7b67)
(br 161
(pk 7 23 0x7ffa140625c4263b3fb1d27d5b80c26930bd66917b10b2e67348a80e1232f3de31c51b0664cd370de8787b9921b8e85e55ec752af2670dda9fd7e2fe3d9a0ac57f05e2b115ad4fcbf09769776fd5d797da4aee84a2a1a3e77d215f5856a1b418a4e4a538281c1bcac063a0a7e47acf10a91f8ee91fd476feb47dc403d5abcbeeaf2ef95d8eff54fe0f)
(br 167
(pk 8 35 0x2e05c5050f90e8f49accf6561cfb40fe3829782810af0fa4d66ef92adc05de3594658315e2f768a02878e6c715af8cad43710635e40f1d1f9a87b355f86a32061a86be5db57babbd2e0786df5a62631c6aca5fe211eed63c191dd6ed9ae921b3426fa527d0df5daef0ad1603869f7c9e4bc5048fc0f3dbbd6a13692682b6c011735f70e8bf1c127b77b0beeeb09bca7d6ad202d35beb301b1069aad0435a292ec256ef868bc72a3cf9a54fbbd9afbacc86c71f8d9025beeb2bb4c377684d6e03195ab497e761d8511ddb01d56795f7104875f4f85c8632d25f9515f8af705bbb1964d66433b4de12fa543b8f612b81e67191ad5)
(br 151
(pk 5 19 0x1581e6a129f3dad4c602c73bbb537ddb6ebbd558984a85)
(br 152
(pk 6 24 0x951e6a1a9ec0c240f07c86791376cb73d9d0d71c35ed15750dcbc0d52abc8b0ddd4bc558e3f5f77be8afb707dc6971db7643559dc269bd26d3bab30db17f)
(pk 9 35 0x6a94193e98f3566cb8661acdf23eade75045ca06e3c265cf654fce9bad558e808a1a958f9ee82abb10bd2e3b12d6edd0a7b2afe7faa1e44ad26e2bff788f555a35096215fc565777f1c17b60ca28f654075a84c25bb79621980d863c6afac777d7bbde77dc860b8e5f2662fcdf6ec0f69ad405060309b4acd885e6a03bfaaad36c763aedaaddf2babc3fdded06a194d4f99865c8e19979e65f7798df4360785efa545a2403866c714328a1b4870cc061322c07151d722abe4376e928ac682b8ac5dd0ad682dee43b7657c785e760a0721829d49beec7598199f708b6b703dbaaf1d9ecca2f4f8e54bbbc53f7682f907e2852ed81e3b4987b4b1eb705fa7964769a6e1b90ddac6b50d80c26d2aa195ba017bd317bad6ab790cd357fd3bd735afba6e578f7ba3ee36a9de741fbd814dedc55b7579d8b71a1d3fdd9f65c17f4c5e24f6fb8ec8697f28f15cf290d8749f46bb7dcca9b8ec5eddaad2e023bdb1173e31abc52a1515aa6148b64a673b86c0f3db4856bfff5)))))))
(br 206
(br 137
(pk 8 31 0x7e625daff549ee6d1228786d629373ca99796cd5856361e47b486e198b0bb340344bbfacae65ea1790ee1b8c1f3b953d97d5ed72661b76d3790d8bb4fceb2662f4deef70cbe8cc2637190add53092b62f2a038f2eba6e436203fb4365a0cd18ed3fcd29bba478f985cfd9a2bdf1e8eb74b7ee75bcb5753e7b266adf577c149cbf75c971bb67e267aeedf0de69af8ae86d37bb476ee84a34dd88091693c1fc700f890f73ca39866a99f4c7d6e314cf8f26d21e19a192639cdd69b616b09e554d1fd7d4aee9df9bbeaf3d1e9cccbfc843dea132638122b32c769a0d6e3b10de50cc2f9f421b610fdae038807eb10d9cf4ab21809eda67a75d4123d97b8cf556eb2b07)
(br 135
(pk 6 16 0x5683bd973d7784df4551b4968bc0cd19f85408f57e3511c78b347b755518885e111b)
(br 131
(br 157
(pk 8 34 0x72f4b1d9a6d7d207d0c64b7ca6bf314dd4aba5790cbe84291a21eb17ecd37b86b7acf0bef5aeb7a820fa5c5eb648c6b9cbd37dc8d5b5bc1f21dcfe877938af1f0beac1cf4b4f0b342e0e603bee63fb54427e066f59a1707c29336aac7e2f4dcaeeb59b0adeaa3bef3485b422634b4f0ad0c32ed70cda59cb5cd6f3daaf4c796f34b7769aab38b951f59e19ad619f03b7b19b4f5dc348c5b55a7d377585d6f43070f5ec9996f8a6fb918f6843229bc23d3c30cc7e17d3383aac3bbdba978b7afacf270cee59dfac7bcd47cb4eb25fee118568b93ec2473cab370d5e572661bc78b65cb3a98ccda3fc28fabd1e56f5d3eb995bcd63bee4cceb772d18c8472f4ce51e8cabfec3aa699dd8eab3249985c1f233d59e474fa5c8fd73da0e2f9b89)
(br 161
(pk 6 17 0x3746dab7b21a5cbeb370cebfa70c84ca3e8f0f947cbf57cbf49ea0b4866f4ab931e8f61beeeb8fcebc3e2f2d)
(br 165
(pk 8 33 0xfa0af4b0dd36e85d56b78bfe9ccf1d9a97338d3aa1766b74b9f5d42615a430117c63b3a8247399d531d096b6d39643ef0ad6efa7e1ee9c1cfa3f00e1ad8638daf5b8567e2f282f421b9b08f739990c83d6d372bbd9d643131e533e920ed33ee10e5e9813999f6b61330e9083afe98fdec8634eaaae6ea685739984c9b4867e4df1c2f5cfeeb95437fdc25f4f74f5a57e4b993867deaabcab668f95f8507375ec6eb86131a7e3d90d5804bd9a615a17399bb67610c03ab9e58a62da6e851f59eeb5b87fa6b9aa87a77de55b35bcc7158663db65f7218bcf65bf4b7e106b0e90ec4d2e743b4ddd68fb9e5ac2d732986abbd66af1916c252f3e7d8f)
(pk 8 37 0x1cf5f349d2ecbf0cebd3706fed8bec93e629b86c2773db3226376fab68f4b8bc1f21bd02b31bb75e3b18d6e3991da5a6e423b4934dcb18cd2ea99485d38669bade72f8c06ddae2098ce5b4d67bce1483e7e65e697d603d747b6b97ddcfa386ede3eb808bc77663b75eb7c0bdf2a6f73daf5e03729c32fcb9f6822ae97ea8e516d2e2f3d96ff7bd1f85784435b2fd3e1f9ef74ebee0f4ae69d575c6eb429bce90e62c331056f550b99c376e857853e9b97efb8be0e13696683cd095da621d25f47c3a5f7b0eb38be0e5f90ca699526cd59bbd2efad7ab14d63890ead19))))
(pk 8 40 0xcf9ea24f32f5dbeef8cc873ae3b8c1f3ad7b098594562f1aed9d63cd721112fcf66a12e6a196bb1c5b77b0f5159e844697f660d4af790bcc949d260f86f21bad6eed55bbc35efe61b7d0af7180ddb5583eea65089abd0f4d7cb098ddeb35f0eeb316d85de970dbe90df9baf908bbe26e185c00cd44331edcbf0cc34a6b09dbd7684d1eeab3693a1a8351d0d3b3914dff2f3b9e128f77ad5059aaa571fb750723))))
(br 236
(br 96
(br 184
(pk 7 27 0xc5de3f0a518b61117989d2fc0447da324da8f61599ecb5d5063b2bbbe971667e7a592bf34872196916ef9d75ceb567549efabf4de327799d88bcfa868ca8545f1d2f2c86cef47fca98bdda3d19964558e56c29a7fd464070bd65dec5da2e22c335f9a57eb919deb45)
(br 88
(pk 6 17 0x778a806768f00dec1588b7c8900f5cae2dfa31aaaddf58a33fa2cc444125e0fc5973cf7cc5297e35)
(br 76
(pk 8 25 0x10f5ffcd6465de0f81b57cd1f8662ad5f5a414eacd543b33a3eb322c43a584fb3e327b2a98fe45a4d29a490bebc4899f7950867fdf2fc222fdde15dffe2fd295eaa4aebb01d4136c5e4615df88ef8a42ad82f93c9d829d3dadddeb363aa9f9dbd54f90c85cf1782ebe9165f504333bfcbbe32492a0315e290c6c2223c41dc52bd252612c891f99cbf76b17f692d35)
(br 52
(pk 8 28 0x1167f79472cebcae57f78fcfe1f316e790c2ce23718bfa2dcf1fafc49c1734179d258c5e8970f11fbe1edb9cf2cd1c4bab353efa1dc5fcfec4c86cfe8ea8fccb22fbf3157a398eddbeef63d1147e61506f45f176747a8d9a03af1b6aa7ed20fe887c47661122cbf34ff157f9ed5bcc0e97a38bffe941f8d89beaa5d5697655a5f56a3a1157bf30ee2ef929e588577cbc5cea055789418f3fcd543b2aef22c1f17f4acd649474bf01845fd9c24f24ba9873160223b3a0896cd639df54db7f2a1783e292ad)
(br 152
(pk 0 0 0x0)
(br 28
(pk 9 28 0x3f84cde65111796ba1e867e507cc9311bacc8c5efad769d78ee55564759b1c240611256232f59a25ef825fcaf14ffe47a54097b6e3d5b857f7b1ecf8f52eab80d7cce578ee1575e8ebbb0b274773d6acd194f951cfc6ac1bdf8255cceff5423bbe1b7a1138bcd5a8bfcf25006f42293cae421bad5e5fd3e7b639d599fc3ee6d33a2c02121455fd8fde3ccefc5fccfa40db4acd8e117a3d692ac464c5285e1f33cb8c5d769bd84bef2ead719aa4595cf62ab31703b836908bd7936cce6a3ca11e621a562f2722e93b34c92d8ba01979feccdfa33f85ef9df0f3bc913fb10a39eb4a9fece2786782b108cb95c1da5351240a8424799521e6a21f7cc5d7b486a643327822061af90d5d771c434a23cd4548eef1d3916b8de2bc645621203257f94225e77dc5896d386b5566f4f2fe15ec6601714ce4cdf95bf6692a3d6bbcf359891716b5016977dfcae21aa032ae2353f)
(pk 8 26 0x8c551eeaa2d231aa12beab2a2a8932622ab743419e5ec8ba76622bde779a742231b0bff71cfe2ba43648f6a622ff98548fb67908bf97ce80be43743598ead4ce1707cbc32c4fcfe73ca9e4524ad09608457a057afef951f2c37997d6a1b2ff54ff66cd057fef829052e863545e3a3b1f4ebd01fe669f7e62b7289d908f7be19ea44c7bcefbd96f661b5abfa38863ace3b6ac64be3b6bbabc8a8bd787b8a50a8f455a85c7eae20d6ed308b13322763af556f2672166ad4b4d46382d7bd1ebd8be84afcd07dde2f995992893df73ce78b8d56a8b)))))))
(br 76
(pk 9 31 0xfc0912749e02b755b35889645cdeea7d2f2aed3180da7fde45a318c0e15e9cc4c51d986a2a2279c6aef73d885d711ff051575a3c8c0773dfdb61ae2af90c8eef05fa7b59b1c5f3ce698672909af12c37a88bc24a884bd95ddc5fc23d813c9dab6578377701432bfaca3de3d994f95018140e3611620d783435ef21d9d62c2fccd5e9fccd5a9a9685c7b108901612bd9dfc768f8c5db9fe7dd3badf4a87b42e18242eae2aeb2d14a68674ff92d62afb30a9ede829f9a4f3cf1962fe1f8a7b4159252844b8c53510f75edccb0b84cb7ef1cc1f1fbac12f3b3807c2129fb6e5756d84730b99cead404033e10815bca2b96dcec2d3b770ecc85711ea30d807f8d6a98bf866efbbc7b3a3532d7e17e62c64309a0c76eaf2176b99ddc5fff0f4ed6a673500dfc256621c76d319f17e09357f2d96e6224f52976d063b1ccce3a022a5)
(br 66
(br 184
(pk 8 21 0x143e7692fcb762fff40f47c25854b28b11f7c50bed554fe2a2211788ed5e62c74f38a1b89fc42f165fbd1d9f8aa0bb48c15eaaad5a407e70884c74375708f2be70970d730981e9f2ffacc4b94544f34e9f6ecc665b5cb9fd7597fbf1fda646ed38b3f08f9cf5ec23690ed52a1303d1f04e21f8a62febf052a957bde012bdeb7e1313e1b7b8856288b65804f42bd8159be7571ef5ad4115fcba24bf8fdda5faab5cffd617f7cfe22b50afd2547)
(pk 8 26 0x2b04928ad2e18d4be0f8562212a7de91bf90dc3669646bae3a8f7551d715abc2612cd07c6a3d11199966215681256af2355928667e2c8a5bd8c51fd5a83510c52b5a996ef7d2d8e79af90b42bfa2866eb699fc28e80eefbafbcf67785593f8d5de5f09fe61a85af003dca280c6a4769bbcf65b63311a8565b1226331ef5caa098bfa3119de2597545342475c79d08ed292397da4f6f48b558d38eb21d55ad85fab41164856aabcd28b35413f15466b40512af423b0a426b5318e6b704e97d5ccaf2bb943dacff25275ef6595085ebbc75fc66f9c7eef143dbd3505424563f7f69b86658660fad5f5a7ce35779799ae1f16ae7d34ff8a8d4f6bf))
(pk 9 30 0x6d8d43b8aaf94d06fafcf0ad04a0978c79f84350acabd2823d2a4599c5ff2235eabf8bfbe21ef66b9dad4268f41bcb081e03091ab1013facaace647a2b318c8d42e3b5aa890b5cffe5df3ba50675d57bff30f447bd5132eba8433e4ab412b7d61b613cece5f8b5353b7d09715ee437f2f0d5eddf778cc349ab08350d45dbbc52fe443748be584ddb768cd8989898bd07c668fa3d840f19418eddaeaf25be352f75d2c874acb8b7fa023b0278766a2caa8f5ecce7e50a9d58bfbccce1ee45f3fce2447bc585dd3887885f5e6dda3c751f317f1947cce87b5c4baa19fe64a45c32fec48b49e6747c33f910ecbb8ba3ebdb304d8bf99cc516947b7dc22510ca5acd8cb8faf5840f191d80a890ad495da13794b8480c363f08f7cabde3d62febfaf04714deed90dbb7784d6a0f8fd5e8f0180b0bb4b25eaa3207a0dd5e4ce3b006abc8e9a5e9544d562cebb097cf2241d2bfa5bda877de5f95109f4affb947f5964e3aaaef844251f47b0a5cf4ffde79c7a479dba8aebd8efeaaeb5bc2b327fff47b77f5d84af479ec491ece7d5f9df130ef5f2e1def4de2f995ab495dd))))
(br 181
(pk 9 43 0x1e99d6614965aeb742971b20bccf16c73104cb66b0821798b3ec7006dfbc157c2e6379768c91845a6aa1d210e86bbe3332d6eb36686c99d6e5f32c07742e6306adea96edd0cddf669e5a4f0bb8de4b2aad317f78778e1dc2325414167ccb63bc91845a6b7830eafc9457feb50560d7a283a428c28fd56a2f2591798ca97e31dee9a0dbf253bffcb9d517e2ff4d3c4571ec7b09a8dda3c222f514be200ebe63216ec8c48b9b449d1e1b42ec2212f76faad880951da0c596ea3de5ae0f9db2f9ccde86f0b8a0a64948376c83a2112fc1ab28f626a2402423a2a0635cb7b8ce5a30a42e8f1f8e6d3fa656da2485c7332e138f4b3396f6af232bb88442f4ec1a26210ba18572e41cee5be655ab1cbed7020f4d92fca70a4cbf56f0bbbeb56eaabb6534c27e5beba3e8f7933a5c04ee133a614b80f7824d409354aed191948c7710ce6b06fe0af084d55df0d14b6ea0efaef7f078a3898afc540d1c430ccaec701698ec0f70d063a4da9b86e176e88f14bc17b4c61301b5cbf1dab20da297c4030705f2111952ba828e678a6349809db4c2494228380d8ed72fde98d523778dcbb)
(br 96
(br 266
(br 184
(pk 7 25 0x3fbbd5436468f0195713d2fcc448ed84ae34acfabb6ab6ba4d84f65fa7ceabe3a8f7d7f622f2a55825083e28ebfc2a228fbb5551ec21a156b14a59914de87ae6073e6172fc222f190106cea7ddf2d41b5c76ea7b47bfa5)
(br 88
(pk 6 15 0x1f45f158b356677ad7f3f9d5a875285c6a6255df225fd375aa4c6544abb6e9f28cde54c5196d5)
(br 76
(pk 8 26 0x48abe9bb348666e1069daacb56ab3556ba0c75a7c8d5891e79d775219e57d260dab282b477a229a036e75796baacf63a03662dd25406055121d56ef76dc68f432fb0829644884aba8b3a566b501b10497cd4c9f42ff0837ae796aade44a9133ad474f69f7d5b86c06fec52859357f622afa1b111b6c5fc5436bf17cb556cd6980d44649be3834eb5da4225f8b3fddac4c5298bfd559a3)
(br 52
(br 220
(pk 7 20 0xebe4549b1c2255c46835e48b51ef9cdaff6677e3d1f35f34b33a1564a1e557f7985e77e5dd464280a4d44062b0daac2217e2f44fe2437f4a75622e3eef432772be95b8eb17f2a67679d7499b6ed353f853fbcaac34a9a58857f2f3f851b78984bd7c1df93559)
(br 178
(pk 6 22 0x7bd4fa9aaad6a23cd4acb40d35a25f83b3504b4c7978326a03ad45e9bee797e1a221af95bc353ab75048c5b89c447f49bc6d3e677f)
(pk 9 29 0x156b9e5fdcda2fb0f66434df12773d0f2a8d559167f03ed71eafaddfca8b22f7c7f432fb49d4b22cf33d348880d8e5e550aab17867a5d63893891736992879163c8ab33250f22e3cf3088b954ffae7425dbd59e9350f37f74eed8bd2e1a147b834d4359be0f98773c8bea029d99694184beadc17c86d8e03611d0cfdc22c41a6a45ace892e350aff7d22c06e798b5ba58babb5065f0ac29759add3e2f890dbe88ff92e91d6a971da7cf2bf85f27f151106bfad10bcadc22fe556901266a20ab297645f7c4cce664882f69df25f7865fd9c5a7a0a42bd29f2ab57d08b17f0cb16bbfd593c1ccd0950896bee67598aceffe74d2b5150cf4ef277dd3a1068d8f94938678b338f4961512fe99201d37bfad3f9d3fd9cdf31164124253537a6eebe51e54288b77e88f50c15fd681f2d0a8895c2eb966ffc59e49b8a0fa6f7f67166ffe4e896c3875aac253566b780a3d562f2331964a857dde66b8280e4de594ddd7655afe404061d85322d3a11622f410c8ec33e45a28445adb24f11ae68593562febf)))
(pk 7 24 0x5069dca4c2f406b5691d5511e22ad67f85c23c5fc2e944a46fe15e67f1102bd294aa6574b8e92faef2f56afeb736cce6a1a844efff662cbfbd893c42da50cff164b7aa553b15918f45ff44264effe54c45f5dd42e431d2cad93f283eb366bf8f94ca6fbc8b0fbe08d136cceed0cbb8ae84d413ff3)))))
(br 171
(pk 8 24 0x3e586826ccd56ca7d6e1afe67750401cd528e866dd27f131ef07f8fd0eed3d2eda6e5a2b5abe9f7756e543a36fe3d1e87e74aa0ceffeb30d3be7a4a1d876af72b4d6efec4d5081169356bb1c0433778496c9534c09f410d5962ccfbe9dc11c4b3dd076d26b061b2affa6d06a769f77beb747e0931d0957691825842e19996b94b2dd3ba7ccb10dbfdbcc5f4362a155ad763bf33bd64f4049f4b99418a03)
(br 161
(pk 7 24 0xd2126e2877db3d03eb279ab6395266932180e0366964b57c5bf4ee887a93e56599eeb8b6ddda0998d1436abaed8ca7c063b691d4de7e1dda86e5f8455495fc0f8b69f77ae64390d1e4cd455611551fa3e14571)
(pk 9 33 0x89aa0c95e46ab7f26688ade3f21c8608f686a34113a5cabf7534bb8b61a893391e56a276dd77a7c094cdda837780ec29b9e8c22568aaafe0ad2ebbc4144785123d4265add5b16ceeaa76a2dd2562fe834fbbc08c448271cd27614f083b3511045076446112213b4dd0604aaf2112fc5639a0c75db0ba82a2dd5f050880ef27f3b051a968a72e0acb056202d36f3785f1405665fb5c7422fed23befd31a4d2f96c234d42bc9c35cd32cd22b3d419962db1c2e29b0a8e9b756f77944510ac97d556a77cfbfb13483502111a5f0ffb61af6996ef55bc965ba17f0866216e87c5556224c8f2e3153e5f6ea3d062b6905434dd66025f9eb17f55256bba8446c21968a7bf40606d52ce89fe6f1597e9706990adfd7c9f51d70fce87f845935c6e93ffd27c3a8555f4be1be42d977f47c7e2b010a9355b34ae5f75d9b60b44ea65df2fdaedd4300bc82cdeab2881c48be0df22a8969d76e966b64f2896ed9e6245bad7ea2fa9a1dc99e67caa2cf9323be641fa2f43b895))))
(pk 8 28 0x47884c97e4bb6d6e6a1afcb064d4521adbc35dea0e1a5fa89d97c4d36ddd6a1a83ced8acbf6e8697df2f08dbed16e6a75d6672de261b01bebbc8c46128ad197de8333f0888fbc4b8e9bd6aa2172fc378bf87cb7ba615dbb0fd4dc67b7bfbbead9dceb3b36403afcfac2396d48641f13a8e83ea2d721813e848fe5cfa93511f8996e4d3ff787aee8f59eebb015bb276e8ac76c3a4535077f478b9aeb7adc0d3f3b20ed7ab0ffbc4d2acee24ab443b5fbfcde4bbeadc563add2df0a32b642aaef5a89a5f34a5cacc95))))))))
(br 76
(br 134
(br 152
(pk 8 29 0x3a03a7a3e4955807b50969eab77ddaca93112d6cd8ec12da08bb6bcaf835bc57b2f905bf28f3296a76ed04e88956b0625d201f9c83c2698f978d779670eb9472b8d3728f9dd44cacb34c11edeb09476d78f6397d263f5994f11612bbada6d6396daec96d06c228e5af93b9ada5da57517b7f0483b55adac76997a88b68690de68bcfd6f65ed0bc442f9b8923baf0b6aa61bacfb5aef2db3b7d5f6a0ae77e4ced604e9eb3c8776a06470035b4bc4c59b2a1ecd76f80dd6135bc04248f06feb20cbdf2c8664a3a01eac679339f2d71f9ec054f091a59876222cd79242921b48fc33609ec75fd9a2fea34dc80dd6090d95c336980c26c24775f1bd)
(br 162
(pk 8 23 0x53429f2ad8bd8f844b06593ba88362641965454f3babd5323837845b1d09c79e7ad8808361341952ee0247ac8e74d8fd086a9e30cd4f63a1e591d818832cf19ec5176ce4a4ee1a56224198ca4aeb393aa7b11a719ac732bbb6efaa66347dd6329d877a602ab7962132380cc81a3d849da5512f86df42f7130f8f088863a26194e97da69307c22fa832190f6b36dd75c8780e6560aadf7be0cc3297c9c6292bbb6ab752f8e80adeef91c86fa6b798312708d4c35a3cafc612029630daa23377df2cc86425b6a481b12ca1)
(br 176
(pk 2 1 0x67d359)
(br 174
(pk 5 16 0x37e484a73b2c8d3cf668fbacce126dbf844954f)
(br 186
(pk 5 23 0x344b4a2eade7747ccb5a84c76d3019edc93fb94791c84c6ed1cf9c2ed7)
(pk 9 28 0x22fcade677d51577f1d2f81dbb612fac7515b55dfcbcefe998fda7951af16ad613361b4c067b32c84c81ba8d7b351e87f6445a3d8cfcfa945f94c28f1d7569996a277c0e8f8667bf38ca00d655e39852ed3b17f4c7e7b7f1d32df5c84212516bbdc19934f6fae369852af559662531679ada7715d35876844d06d9dd6599db458893b3f5942f35bac735169b08524daab57f242f7ece3cbb2a6a2ab1d61696985265f9cc224d667ea5f17ad4ea06135586cf6fa328ec3dadaa242fa1ee7222daca5e5f55f90938cb44bee19f374e19f7ca27b76ba7213bba9d7f57024fed6658c36d455e5b594ef9798dc33f146bc76e43b90f9359dae42553591a07657468afe1d16e48ae5e6d88bf3eb9df09b10163be9ec84cb758b677cbcfcaab09190cd161764e1d16671109101c74fcc976941646fc89a3ac5dad23f0fc949147c3b935b4a77f650edf944a846532f38b6928c9b63f1d7f319dc5b5d48b613b1460ebc45eb944847624976b2c426343b0301a865da4f16d59fa108a597728b57d574709395e45d32e4f51d2f8bc735ca0a56d197be7b2912da12effdc1))))))
(br 135
(pk 9 26 0x2e50d1505acf0e8abd0eafcb2116b84937db41d651b08ddc65c77dde70886ea8eed61de18065abbad0bcd60b376ab17a3d942f1a17f5829111a6351834d65f89d2690da3cbf4309a2a796db436a91782d7b84d5fa3eeb7cb0947006f446ee267f1782d5e2a65919e96c6514df81672cff5465a22f2d0ac1c5a2208d9db80bd28396b58136334d651d6582670746ebaed2fc3566af32c5465ade19fc745eb357bac2283af9fce60070b3a2a131cd6683844cb1944bd2b6153b679da1d462a5a3fd497d56af5115aa31d9973112e6ca018448c75ea12a9a7b42ab6fe3a411a60e11555782dfdf2d1fbcef1acf4744aa903b7011289479de2235978b6bdd5e55fe143d6519451b08daed45454f7bf86c46f42acf0b9f118070d9d089525a2f1951a4c3ec76922c0fac8bcbe5a16231a6396a528b7604593f31f9e5480d788ff9457b92addcf2d01d52fe47560dc7bb88f6783d0b3aaf69219686aadfca23d46af1e85953cf70c7a34a205dd678f63cbdd4e5b2bc7edb424f4a81f0dbfad5a6cd0deab2f90d44149d2dd707e8c46f404affed6058fd6e358d8bf5ee190dae2fd)
(br 137
(br 149
(pk 7 30 0x43aad6d01dcffa6586f49ab6eb4fbbc9be99f7abbf8405e17ad717a3ce4729412c78d869ddae9b9ef18b6b70fda684251b399f484b537779ecca1a6355d64e9316d37b5c73015b83efbb8ceeaf12a7ccaf4a8b72b07084fc574781253b)
(br 160
(pk 5 26 0x17b95c1665a88e6b76986d0a1b1cc63f135061be8f8827267155bcef892daeb61)
(br 114
(pk 9 28 0xb7a2ecaa6bdce584ae1edb978beca1941aaecd5eed3a2adada931286a1865a2d31b06d6f5512daab3e6b749b5cb7dd62986f0b994256f69b6d21968bca81b4b1efb8650ccf9f55481fd734c24c642495bbbeb945cb75a395d92186cc27cd6ca3cee3294d8ed729c86b7210a654bdc6e89c9f834f7b44a151ddaf1d574ae1bcb7cf4b484e590ccac21b461f8b5f373c1b29bee9b9e8043e1fb9e039ea3d2649a9abd067201b7218c78f76d536babdacb72f39f73119ddc94dc363d8bb35af72482e9176b6352794b9e3d2082f14dbc77b985e046b630a6026cadf08585f12b701c29a1929c2439b632d286dbd6330a3ceed33648f79bce615b8cc32e1699dd0f2daefbce25baed37c24db2bbe62f96e3984ae3431dbf52dc5cc2291698e7295d529bd53478a663f690c36467e231ac1692ebb0db4c535bb1c2e3f0a4bc615aa9698a60b266a98bd3721ae64a775b90a3e8f9)
(br 109
(pk 8 29 0x1da0b21adde442f58e47cf8b209f22fb9584aba345bd0f9dc910f78c66505bd805c797d5e727b4fbee26f3cb0ddf1f09acd208590cc6b37dc53719ac76c22f3b816f6219f725de5b44110ab816c71cab7addf702cbca3840b023b670d70c572ca883e438bd8413de7b21b861a5fed02de8653caa9127a4305cbcee3db79f2fbcf6e1a7c6523decae1217d15b9dd0f91c9947967df9acf435c32d013e5951e573b3d8df0e6880bc98c5e1a946d07abecaab2359ee1beeb30cd8e2ba172daef3d8692a9fdf0e642614370c1f230cdc3a9e4a05bbe5386985690817de7b4f8849a612f06904d35770cc253a1dea59dfabaa93f)
(pk 9 23 0xee3bad152b2646bef866cf2be0c291205b2cdb13435c3254dc54bfde7b0668cf33e9bb5c0b7da3fc2160a7a87f1e4a012a016b30d7bbe8319009d9e95d8c27ccbc2677792676d736c958c7e2aefb86fb8cabcae83430b209a3e47e0f8b62d6dbbe47978ae6b248b6e34de655e3b448cabceeb995c2ee30e30c8ab90eb707bbce5ee4a1b1cdb0d59b5bbef610c65df63b5ade7c13a61dbbeaf0223752c9e9cb5cd3e54093f195c7e544efbbcc9df3587c862f1964d0c85824e365495cc65396af37fc65777decb72dc2ddf9f15f4c3f19549960b2d8ea7e5457156fcce72ccb69bb8ef9905a88ae52c4d32dd4db02be191ef195c0b674de0f918691e8617ccb5cb789fb8eca27310c9ab99dd8e3b81834205e94cb2d55d5bae657219ac0a7c76ef3db9)))))
(br 131
(br 114
(br 105
(pk 8 23 0xd629052252d63a17b9b2c45d1ae4ad7ac13825ccd91afce2df8ed3572e4e02bdddb03e2526176b80688074804c6e6e6b5473ce9496c5b23cef57cb2ea32d9a79d280b4d24f493ae3966bce1916c70d83807ef7317a1197b69e724c6ad5cf2132cf649aad4409e7590beeb253a49e8ceb658d767cc998968877b693387aef78caf069ea5db05f70f71cb7dd662febea5b2ea2f4617499542f520e67afd7a3630bd073f2d2e5b506ac88f5784eac175ae56b83e4da9bdbb69b8cddb5ff)
(br 133
(pk 5 15 0x17cfd6ab9806b62dbad6f01faa6f36c1f49b76d3)
(br 117
(pk 8 23 0xb98fd9395e1fabad47968e54c1cb98a483f1a3d55ec32e614a88a46a5a6f6923b090feebc89a6d74f2f9c70f070ef517b5d1e76de87f8ed241f0904ea65e4e1f86f6b0239639785f70ff8c2657dbc863a5a1ff50ee4ed28f5ab1973038cda037c1dcb3f218e8bcdb751a96c73ab1b4e99c7b681f91fee04cb7583ee341c5e76f086829bcbb79e883a7d66046f2d76d4073e5b598eb60c7a6f3d4aae83e8f5ccb9d6d85f7f207d6f5a9e596a8a3)
(br 149
(pk 8 34 0xff4c3f2f810bf6cca1a309b69371bdaf16f02c9cdb0d29bd4290fc72d7d261a1fa6d31d9494296daeac9c5b5a80e57dbd8cb46183aa9eb1d5e42379a7847e4732d262d8521ab9566af4fb043dc0833ce549e1bee799483a52d34d07eb76487560f8c75bcf6b501fafdc57bd131275fae0d7ed93686e5356c9e521aa4cb7325eba4eda4d5603ad537b6d0983eaf611fc78bc76ee6b5765d6ddacccb14dc66b8990cb47b2f15d951e7a5ccf4cb0a4b56a5b2e7f73183eabac3e455d2da3)
(pk 9 37 0x5785b15d1b2716c8e575964ca57349d7296f80e17af5114cb50769a19112d22bc4b185b638131f5d57537b8ee60901ad9a6290de46ba01630d75867ad45e5a475521a527b59e9f3f0d62cbdb9a7d679cb75b8d1eb32d5a8bc3e0bd58f44a35d6ccb34e8441238a6652b68635ae6267965cee66b522176b225be1be65bd55d2488c8266d14c8edd865cd94b55619e733decb6099f9c94cc473945e0c898fac0d35aadc316c7e7b63148f6cf2de1314cb5ae03aace59e59ed7b9331fbac7299b78c7a3d8626e69f16f96c2df185f0d2cbdad8ca7e2f05b5f396f61ccde59cb56c345f67952291e5eb97b8fed742dd5e99733ac57a91646e99d7aeab10a3179c39fd221024afdb31bac267cd6baabb7b8c298f1521aad98f4ed7c8c62f3963f758524cc07ee56c29893280eeb5ae882b33db4859af85d6be4571a79d7513cd53cb5e7cb74c16d72f4c52699ef1a4d1ec9f6d1e55b7a02ea4317b1d0771b4e1)))))
(br 104
(br 120
(pk 9 37 0x1521b883aa55eee4a1eeb77a936b9ae66d1e678e5bbc978eff70b6adb1c322931345fa66b9f9a664d7ab0f5294d669330dd8e57ea5b811ebaad74e50fff9fe7cc1754df141497a60a9a16d1a4ddb11ba8ee76642bd8c37f2f3af89be37f3668f43dc374d759aa094d755717fbe79fb8ae7e698bfbc2fab6bbfa18be469b95dc61bbbe579da0eab6b8fe896e4afe2f4f91ddf41c5c471e2f85fe556794f3ae8f55d77acf7514e942e41edf49070cebc861ba52d34bef269c4d249e78b7e6e9c3dea59a5354110f3df3cdf17f9e53ad4773de4869a6a08d4b248a6020391ad95ba6e5e07c7a2faf2b9d973ef20ff71c386ed383bbc86b73f1e541c26298ee7f5b05fe48c7f563bebcefc756c35f71feb8f2337e64974eef94d3280aadf743c7ecd1dc783f4dda6bb62f3b2b8f28bccaec86ecdc7ea1ce7ce8235fcd14c377dc8ef26517a0e2e7e55eb773c76fe654df41c5743ee9d2e896e485ddf0d3d59)
(br 96
(pk 8 29 0xa2abaadae6592bb7a8f2665a17124e54dcc65502398322fe865f64e26e0353a47a9baa593ae5231d0d55d396e331bf96c2d95c9a3b6f51ec9d265731809cb0c88a6ee6da02b98edfc678776a549edb8ada9c4864b2c9cf2dd4be5a3f24ab64a2f23eded7232e7e5fd37c733184adc33d9c15f4d56c92769329c796571796f33cc64a7c8f51b5dfd6f0eedcbec9c4d5ab5955e4f2aa5cb3e576f4f35254fdc1dbd7dd56d7553257e4e4dcf5e58bca93f7fef)
(br 60
(pk 9 33 0x6d49bd512e6b4396af7dee7d5569b9c6c62f2b6ee69596bbf97cf227ce24de8d4b2d09505cf733e522988396453ad5ae98c0bfb4d796b97cd49c53231d3074dbcaba0d4b20fc64a5aad9647b8e5f0922dae633bbff9c0af77961dc08d066922174594a6abfb4d2f812574e1a3be9504f5c93cbb942e15ef4ab45a69642e1a5f17aae8a6b3ca21f6bbf8481472e6d24d0c59d8433b2d70de50f14d07251d0dc6bb2fb4d48a91d513bf9d82d714d2979e786a82b3da6af7671e77fa901ceee32cbcb5cbeb7a0e1a46d60ed29699962cf193779672d57472abd9389be7193dbdac658959e262e61a2475c6431ad6f7ad277490ee2656c491c65fdc65b0f5e4933a3944d1dcb612262fdb465aa8b683acf55a88fc99ba8bc0dc5e274c64f2d6fe3a431d9ef78c73b39e74bed3537cb25aab39e7ed70b665826b3aff9f)
(pk 8 25 0x1729f70d12be432d358be945703fe748fdb69e44c65fc5cdc5af8eb2cef4915da5dcd36a09c9a3ca2ea041cb4dcb44f91971a3c743b23bc629814dc578132c5369798f01da68c7b69d9adfc0d47aab49da82d34be2d9ad5270c4dbc4a449b69dd9e1785771afaad490dbb7f1d6904d9fde51e37798d6f638b6a9bd1345efe1912d1cc7e1279c0b4db87601e1b4c9809aa5a0bbe5c6b5218eadda43dec887d465e4433f70cd6edaad82aa015ab79d9c62529a0fbd6bb8634b709ef1ec9f3d4e172bb2fb8fc4afa4c04ee1721a3846631334dbc94aa9d8d76e490d03e8e47893385ddf591e73b076f4e867b5c64d675fe7f2d85ccec19f))))
(br 105
(pk 9 29 0x1cafacf4983eed81f0ed29d57d8526043f7b63845f5838615f549ec097947be12750ee0ea973cf7a4615f26d4de93093db480eddb8c1f41c681bd7bc5f3b2a24da5f63bbd6d58b43fea83b4ac8edf5637f28bfeb835de7b2d1daa6658ee5b6ae357a334a0e9bdbb49b8663719642bf0afa0e2fbd92a6f49b76e18155bf8ec26126b77b057e1fc1d6f09b48b66dbb6f2893aa572bbe0fabd7326fbbe5f07c6e54c9953cf2d46873d56aca57d58f28fcbc3b1952ad0ffbcb3cb553c639d73a1d808fcd6721db1ebd26772d9335d56f95245d59771f775738fcf2d4ebf983ae144ed2929ca292c72fbfb0b2f7c513b77f922da6bd12cf9c6773ceaebecaa4b337c8f9d9a2494df387eb2cbf96d77c724d4735ddf0d3adcd371d2cb8c4cd2241dddacdc35484d260154b8dc349ae6d6cb11fb559eeaa919f8707309a6889aa91fb5dfd0716c735bcc6e3efaa172f7b08a69db5c24b7cee13aa4741c9567bd)
(br 107
(pk 9 39 0x1e43f72cea2d024933daa5344ea6439528cab22f26fc1cb5e1952f4adad92541cb2a22f7183ef2af1a196ab8dc347de597e760ffcaf85215294b2d52fc73179e57dd46f0c868bcf55bd715b2b6f4044169d59b80e1fd58be8c3de67bbbf8a9b577c4b2b8c9297e8396f9648d82f39e9e596a358c396ca796fe5b075aafe04ef270ee1aab253cb236ec5eca3b81125a86409edbc5173c36a9e8ca0ec117aac8e4c1d84dc686fca6b64a55cb7c25c364eea75637f10f073f96c41aaeb49adfde0c98c735bc4d56c35c83cbaa7606e61c39da6e39eb01cbf4556fed356f6bb862f2cfb220bc84a4d732b97e7a46c19f1d4489f5f02a23243719e47b5e6518c07a9287f445ee4f337087f27a5f17eb91f03aaceefe463b658a21de8ba86fb570de6a929731a5f9475c793bbd876ad749ae6be3ba0eb264e8dde17fab18cb7967a263cfd59a577b)
(br 101
(br 162
(pk 7 28 0x1cbc214869b62ec3adb8df98e5dd26a212d6465af0cb12c609eb41c65323919499d825b2aa4c6c10d0354121bcc92197df22f380bace582586413862604b51651d098ec4131684f7595dd576552c175d0d79cc72e8652f9f2f0526a6956cd52af3ba824a3dc77570cab30d31d577937fcd4100a541c7264edbb84c9a473dacf)
(br 117
(pk 9 30 0xaee5bca6eed8494d2a74b1d5b129df5167da8ce72d5e0e21fac7b47dbb5990d1d5e614599617f7c3f610cca6b055b63f3c2b64b177abbeca9f20fde0f9f0c7477d5c603b4a6e754a7741c6985072cf4ac8b532c92c7a971a7cae54bb8bca6abcbe70c6965bb2180eb8d72cfad49ccca983bbc7e41ebc3476645f10e7e0bb86675959ea087f379075a978b6a0e9bceee32c8d5992b76435f982651e56a370b8dbb549e4379e0cd28e5eb834bca9ef1956472ddcf33eb40276c5e6daa4b6a6e775ad276c0777ca6a18bf076b8cd139e0212d65665f1663e2b8ca67c21d8176dc3ea76cb245d8fb044d29dd661365ccf5be19ea4bddd55dbb12d829be430dd66f285866776cf9f53af0da4734dcee63549d0263eea03ae61e49cf2cf7c2ff52c8c96d57acf6bb869bddf4dd467c1221acf0719c5f47fa8fc1d8141ebcb4d7f2ad94e14b92268a7b523f678e2ce1f3d9d6796fb097cc943cb4928396d56ddf7244d59f3803d4953ae9496bb2e791fa2e489a654ff7d5)
(pk 7 26 0x17f0ab6ab2b9525e2f813ceb804687fc325187ccf93f5e659d6046d9bbfa8066e4df49ddc354953378255ee1acddf2bacb769319d529f6949ebd517cc90dfcaaf24a743bd501472a808bc3296d4f203070efe5371300569d81abe177977a7d6af60bfc30b8141dfdde132575d1d90d6a3abf1a56a5579c0acf9f2faa4267b3bd1)))
(pk 8 25 0x2d2b632bd515bd64459d28f2df3bd541c95c918778b555cfdc72ae69298f99ca39d3429bd1558caba4695b0a6522f65f239e191c773ee5ba4af72c1f5bc9431bba0eb227e5862f558c68fd21ba6e838bc8eeeb7ab65f35c9bf527760d98c6ca1caeb0df23ee556b0ccb0df229a7955d5a8c5bbb6703b8fdf7aae537a88bd561b2572a4f9f79ea52d345e5564e571be4b9528b9b1d7b2996e191c9a0ceb7a6f01f49ebb3e48d377529a4a72cb55bb3cad994b69297eab17a89e8cecb1f91cf87e338c631f5ad0dcaae4a6882573d32fc8c767a7d564741c5e32f557e13c9ddec554f9857cc6772ae970d67a0e029aae598da59c8e2f8bfd567a7cf5aef6e5375581))))))
(pk 8 40 0x322106b925725cf1977dec7355dab9bad6f57b4cbf05a7c591597554c3643994080e76eac8cd2925b52eb0d0369fafc43d7002e4caf807be64e0b6db5a0c3d8d55b9e3f5caf3bbeddabfe8ab6b059197821d2653d81638646bacef8a4b46b1b69a9bbb40736c0d6b32b767b07cb53736dc9cffa70cb62f06c7bfa8cd33a222f8e3fa5f91c22b54f99d53d2e79b6eb55abc11a7aa4656f17c9836653e6fbabd56ed0d2fc8eeb5bc5e32fa9dd6784446ea32ad926656997e3a5f0b558e55ee72ed31ade658bdefbc386b5722cd514e84b40b76b3dc6b98522d8eb5cbf36d3776a4da683693bbbce66ec3299c09ac842c1bef558696d75639dc6b2f57aa556dff8ed667aa28f01b084c251f)))))
(br 52
(br 96
(br 134
(br 121
(pk 9 33 0x2d768301c1f3ca4a72d37ad4b1586c92c26d9c9e93697e0bde85e9b5d4c6299ac3fb52cdb8f17f4f1eb0a183674c70a508875e5a0ca93ee92b5ddaa78e60f991d1a7534979169721219ac65265a1aafa98b4433b82219a7086d5357d4bf9fedc127763d5ecd7f5923c9464afefb1cc66b4df16cee72435b8768dbee4a87bb65342bac86e263cdb6ec645b3b98d6e6b219c9fa9e5afea90d1d5b4611498d6ed7755ae84464ad87316dd55755f48a9cd15c8359170dcbdd7e41a9df2d824582ec699bae0d6dbbe112d52b5824cbf498d375bb6d2c8d85920cbddb218d8f40e0f94dc2b5d1fb5c2232ea922a5ac651e3f0898dfd9656cefb09cfb4b6495f9a6f91659753d1f8cb6d08a38d6e455b5bb87320edebc5a97b34b2c27279672ca77cb25089dcf46cabc8e533f8c9298c1aa70c882e7eab3b86dda8f5bbe591d08368f136c7d6ba3f768a62596f874b61a5392835accb3b8c71a45cb845f2c856f9)
(pk 9 36 0x6fc9a4b7c2795f30b6ca2aeed8d6b279c71acb6438ed96e4c2db86ad66af0a63a7e41b2dae28b92b0c277fcc07f225bb7c3643a4ccb0e9f9f9448abfad4a5d95e048449bcd1fa54ee92fdafec430b9754354c53214ba4ddad701623f8f348c32e4a9b9cbc2832baccabb56977cb3eea77d16d9b9cb5ae984f4ae45a3b5c6c06dcb83b64b7c76da16a5c1aac6df2d6ec7256b0646d7cb74ed5bd78081b8334a57d2bad91f8e677fb55e031e7694cb5425594e2995daeb655b01c72a6e3f692b18e3995de46c04e985961dc5fcbc14ddc639bb6d7f21c7328f68532f1e958ee7a2f02495ccc857ace1248ae9eae6a26b2d1d623242fe2217844837fafa78771cb973b785da0ddd34b5991597e723f3187ed31e1fad3aabd537e68f77ddb6b9cbd1a63dd5da5e39579b6038bd522b5cd64a276b91105b63c5e395d769bd06a3854f5aeb040729e220a5294e7a42d70d548e608e91b0fedc1b889))
(br 135
(pk 8 27 0x74f5521169a7dd725e7d7b8f57b8740c5376bea13199380703463d209527aaa478f8f6de0dff1e9527c16564f9cc1d3d76bb86d5b219cb08dcc28bb818ad3e1b7f14c84731042204b7bf8a96c7a021046c10408afd5ee1be8fadeb98a4fa6b8dc7802cfcafe806bc5127f40545528fb5805eef6aa9471df714d6e9715a3c1b2f549dabe6b2ad594452503eaa8c0dbd236e8ad081b17eaa4f69add5bbb8a6066ec444944b2d341dedc2c08bcaa8df2c541eb1d51255af0eb2c221dfe5b95a5caa0fadefbabc222b7f423b6a90c72bfae64135f7806b9bb64314ceefe2a75ce868044b76ab06cbd6a01110be3c0181c5eb22bdc22db5ae421208cb8b6ab35a3d1e9)
(br 137
(br 151
(pk 6 19 0x16c2b14af964e5b4d338be855d1f32cc6245797419245e3f218b2339642ba1b5af70c8be580852b7848ac7eb98a684ec597214df7349c5ef27a0f98d6f9f)
(br 157
(pk 7 23 0x1faf76da038ec99a6e6b2a65e2fbd54a3c3f46610b3b5642d429bc39aca6efa6b171856a3e575783e2ded1486b5f2d76a6e6db38176b77cdb3081f2babdacc2347e14fd76a1984c3f4cf3e0255d3e84a64dc12171249a423946c3b6b36ddf2d984a75106f8d90ccb1ccd62f4dedc3b44adef)
(pk 9 27 0x728926d8a6212f836b443bab22dadbe2feb89a1a6ec3ea0d87c498ea25a8c863a1cc5b29ccb2b9e507df76eadc296b8a646e45947b5dd4533921b18732f0e950291247845126f1b8e5f17df30b95b424317a3c1a0f953928869cc46c7f4b22422ab7ef0e56acc8c73f5db21bbe1ba6f6b854be7c8f090ac6c862159779c9aec64752b3612b9ea6f7dc1f19fb403524912631664c1dc7b5b5c675f10a30c6ed5a7e212f008adc842d68661b7047a13b795da299dd666da02b7b74cb1357bb271056629959d15c764ae4cd84f4aceb4d4dc5b419c85b975b8bcbe8f9376332c267c3e6120b8ac763cfc8df74dc49e085d95dbaade3987f7ba538447067a478fd0cc2be15f0baa5253b6d32d5b4b978471ee48f178110d85afe82edd00afb08ef785854f2c05db4dcee0fa7c2d9dc1b590a5375cd6e219d87706159f32e8876d63e629b91bae4263c66d13a753cb4b9cadcd6db4cb3bb086d2790d8dae3746d56d707c742e430ded07cc4bf354b870dd2eb8b77d2e03a0f749f423b375c9ba36f405e3d0809adba5f5b8a77263617787e242c2b0f994d1aefb3486885e863f06f576c7bba6b28c78f75dda52216058bfdaf)))
(br 131
(br 114
(pk 8 24 0x69a69a8c2955063ad8e661ed846c63cbed80f733b7378930e9082e412f9bee0e5125ae90492ab5ee72c2916eae872deab9576d7c8290934d4a561d9d355e3f1ccacc2e554e8836f754a4cb5ee2d965a41714968b27e79672d82f23d12ab3e3495ce94e3f0fc26de8446f25737618c8ad5db1fb49c867a4cb7e12f513585a4363f6c63590d1670a4cad97973d72b637872dc8b66591cd6dd76d5ec3d4561242ab020097eccb537b5dbb49ff)
(br 119
(pk 9 33 0x5f6b96da0a4d5259104a724e3bf35aaac5e46570f721955694d69aa229a3a23a89ea52a9df593d7263ada43770371e5d8f5566f154b553db2c9563cb7eaab231790d8e76390827999ecb8268e517af71cc5b8f15dbd7cb6ed2629c095d1f099f1096e593b2b80acc24edbbaac862f234b8af7401c3ab72f266e790e535f7218523da94a66cde3b2d2bb766ec3694d219695ce63ced814988c877cb2baf726d349dccf01cbea90dae7acc3221a2f219db73451f2c87c26868ab248bcad1caeccecd39007eaed97cbf172c3282b44916a3b754aa809651f7cb2be111f724716c9459b914cd38e62409178f0b76a66a1b7631e112eee59b973ede09db475d5598cdb97591dcecaba598914da68e6b5d3cb0a474b53b64e72967732aeae63b2df3ece34ea9427e6219cae61489a352d6d2177965df573763455d4259891da7de8b4e4c77a632da319cac87a85cccfbcde31f52ded39536bab54f8eccf57c884b79ca1ecba192fbb59b99e534b7b0f525d9c779f1cc291dcf6e659eb96a46e4299de89d47721a32b3ad5155856bd556c9d1f4f97c2931b5ce4099)
(br 117
(pk 8 28 0x93a8b35edd8a67eb74dc5a967fdb55da354adad1db5b9fb597e2fa559116aab187fb6ad477ddb324b355f73192a7cdb2fcec549f96ee9d47ccfe3cea0956cceb656441f36c96e61be9f5ae38b5b36ea3db692537b4d549698c41773a92aa55e3b5a9dd3e8f69b8409597561638ed6ea25a5e2bddc77c72dd8cf9877aba69baaa8f69b840276f42bc0d14304b09e54f95c0757a6f6b9e99cd35ae5f04ad3d4f837ca656fa9a6cde6bb39dc31bcb3d63babe6b5aa43179b7e424fb326d23e7d529bdbb6bb275ac259513d9717ceb54c8d65ab058c8e32296c74f95dba674610a93f95a476ec775988f09e5a512d3c294df77b75aee797e31f53395cf4e580aaeaa9d)
(br 94
(pk 7 30 0x7726f549686abea81558c86f97e4a0f8bc8de5adba9bb5c9b9d2f87685fc2923ec623e06dc97b98ae8e0831e9bc65447642e9c52c20ad5ba4c174cb23b7552490d35958753947ec71f52e7c4d0117af75916da1768fa3cb492a9196e8691de45f9731aae1)
(br 102
(pk 6 18 0x1733d578e52ba8968b6208ad1f3b610ae3d29d709eac89968fbc8f4b5dc2f756b9fa88b6599f15d3e643d3bcfa4d7cd61eb189)
(br 111
(pk 6 20 0x3a90a3d6f2697337573429bceef432cc2729dd8c76463c2ef95cf9b5c9b5a69ca7731f52cae6ed8a64380e8f54b5de8366f18d0d510b0a32a7efe5562f01)
(pk 9 35 0x751dd373a434df42dd868c97e5a59550e59bb5e4a9665df555b961a12fde9b6c7cb7ef3b598af549dd1f3252647ac8b27e2b97886d7494ec57ab2d3a884f573b85d91ce67bd2d399ff2c1f4dd0a279294cbf0275c9c410a45b1cc3224d6c7e394b45b0a486ef159968f8e8825759dbc4a52bd14c7a414de6759aadf71ee38e6ef6ec04cb3cb2ba4ceaa894fcb2328f97f3e169ea6e5b44900abab643752da9f33d5178435fb6892947715a6f47d5b6dadd9916ced9385220d115e76a91fa3e5fa3d6f3cb1cc5b55809de9bacc7e8f80aad52935bc733cb16ce90c293b996c60f3ea2a95c36a4f4d0d559a6a1255ef44bf2b6b277cdcc6659dc2902086ea77555b07d5e5559134bf558be3eb364eb7b59dffc61cfe847e32cd2c9feab75528fae61a21b751d72e63daa59513bc85f717a8ad7486ab253cb56c65fcd6045b1ebbaf97313e57a38c8b61da19258284b9b199620852f59384a764ccc63958f1e2de633b5865bd7d3727f342b2693eb5668f8b726a6fde216b465051e670bb344d2d1dde59563eb364e398b65f1de7ccb5cfc8209d2d2357adc65e55b5533e1)))))))
(pk 8 36 0x33d48ddf6ecdd96b5b90ace6ac843414b5a6fb490ea99cb765aedaaecfe88cd3521b4a54f579b75435b90b0e4088ff0a9d247fc16398442aeffb36ed4f3f85abc36329baded35af5c2305629aa91e933fc7353c161b08abee60fff8be5eedb5c290d23b706456ef3e2a433d48ff9645fde2a7f97d5753e3982c22ef53d5e11ff2f190d8a72611ff3fe9751cce83f05ff53d9a177d17afc2f69ed0d7fed65faac56ed5baa5d4e4660de476a203094bb0a3cf51f)))))
(br 104
(br 166
(pk 7 25 0x32c29e5df2c5b4197c33c37dcf1afe85b1d85dbe8576714d662d964e64dcae3cb98ae88adb392f45ba5381e5f7d023cfd1fade2d8a4ce590113437cf40716c2dc1a181eb78ad66dd1ca148fdcf321fa0d18d657cfdb80267bc3f03e26af8f2c78be537dcfbda07de8091e568395b1195e383f5faf0a6762d59118ef747a0f8526448a47)
(br 176
(pk 8 27 0x1e9f3e6d764e357f0bdada4263996e14d25a71349e810198f78470b2eb711e20ad6398acef02620611e22679e7cdc29ff8bc69ff56bdd55de4cd1e8391a89ebca0c9b81e28d4061a89b1323f141f5aed3e14ba9299d5e1b2d1d164d5fd542b7a465ef6e3581c3503165553792c7a8b4835f9626763775c159fb1daeb70fd964602296aa989a837a4ce24136e8176598d076ea5d370a62b153789282b412ce77a18e8336fd2124f4f995c7487e6abf897012d3db986f965c941c75cf5529c263f69b7348e595d255ef3bb819e04cb2b8936e0efcb5ee6c33e5d9e015cc92e9cf54f12d82ae248df2cf2bb395e327755d79c1f2519e5056cb9a5640257aa5bf3cecaf59e5715f48ae729736b16c3773c6b3273b193b89a6f8ce4926da95)
(br 186
(pk 7 24 0x32ddf0d3505e6b6ae1c2eed4b875af88d7c5198f785052301c22af5525190bb64e9bb9e6591d9c1f8a121741d55cf5703b3e11cbbbb2cceb9acf2b86f91c267955e74269bad567896dcaefbade9319558fd443f06bdaa251ea186a33e5c1caa2e1fad3b0cb0213268ae57bd41d54495)
(br 206
(pk 9 27 0x3fb1193db9e9e4a82b6edb42e76dd41d1cb715b9846c46fa4c4876c40883acf122f62b72df5ee029baccf506285588573d7b808b6b33d124d9e49736b11c1e7cb59ebdcd866df76588096b7507599ef78933e0abdd5c2ec570862b75a4262ecf42283be5828cf1d238d38f4b3fca380774b53e541764757e32e0a23aa9077a11c4130969d6e7f3b2b85defc07f077515f2e0e5a03a0c8b03d1b271d80844742e1316e32e3cfce79de8ad54dbe4ba3b7e57659563cadd142f8ac5e9ff27317f111eab98a386df57057fd1dcf1a7faa550ad5cd3aac5efb8fc055b2d3aff0efbd4755765259add4f95fa01621074749814b96924a87e838a498c90d9a93cfe22af31aa470aabfe5a0e8c3f2f844068309b4aa8eb5dfc5537f90507857b2119d4523b5c224880bb554fe0f7795c37d07dd0441f0a2a0ad3e4c712773ea9669153215cba0ecaa1988be555ed7aaf54e0d35)
(br 216
(br 151
(pk 6 20 0x7653bf8456f7923478762a0dde059701154ddd48ccb9f14ef403dfc556ab27a1123dd14eff5415fcb61be030598bbab2459291b4aa892a89b1)
(pk 9 24 0xa2f23bd5009d0992bf807101f4ab784d5e572c8b354ab44f2258c78c51bfd992e753a592d0d4de5f2ad1154260f9d96544f3dd86313e48c3bd200f9d567c46f3f56efe1dbfb595fde23c54e7f0785659250b844a70115c484d6e0b6f1ba573c9345633ca3824ab8a3a0213692508b19725d8da8504557a27f2822b15b8497b4e36c46231b4f81eea830d4a26925e55e3b2b851ba76975bb48b7a30af492eee69027514c480faafd79633e924a7099cb3ed7db897af2dee5aaa899259790df3b4725fa70ac77de32e7c29eaa82ae542f22ecde847c5fc553e70e288e12af427b92d359380d7b96ce7bb964e79fdb7d5ca09b215b3c32c5b64e17bdf7e5aeaf705433cf2c72acddc0ff2122b81e771cad347588d83aeeddc9c2247b270deda72c792a4333dcc7d2a8eb59703f14482efc8e36cb63ea3a364eb55be05feb118cba384dd5cf091dde4acdc04e2792a298d95a86b195d0607857fa9c519779552522c26b723ebe7cfcae041f0b8a6775cda5cf5125d695eb23d4610e5c4c3d97f23180d525edca96fbf849d8bb))
(pk 9 33 0x1ebc86b443562647adb74e632e1a9d86b37c173162686d5e8f3e53be37c872198bd07e6a7611790fdffe5a53fd0447076e864692eb7be5af71ca8f622cbb68f2b014275a95c2e3f56c07c4f921a6e32fe77128ebc94d2197c65ae795455602eba4ab2ca895dae171f8cbfc980449fcda1f1f877a95cb2d2838052f6e17513b2a0044e2fe1e6c62f512df622b1071bb7be8c7e4b7cf808a09158c7b6be9ad2e9f5ba5d2a0119e311406c9db696ca28f62aa6b6fd06b707fbaf962957f82a5de74641c2b55fc8dbbdecb311dda8f42683b34b2259e5a5dc5bbd5cfe755bc743b546407796b84a56349fffd16c69b9db8f457bd3b2c8c8fc4cd3070052e1be762d84c649477d2d7a231bf9dcafb71909af9bb20fe449531c5714731282f5fecc17ff165dd3777d799a13c53690df3765c4d25ce5249cb470acee264bd04f2c4b8bda6c7ade47fddb45789da95c97b7359e44a7ca9fc5dacdde0095c48da703fdd5395da42ed66117941c95548c648b34e630bbf83f87))))))
(br 88
(br 134
(pk 5 15 0xfc0f5b8451e14b05c96d16f2e116b3d01a9e079dbfbe589a5bfd)
(br 192
(pk 8 27 0x139632edfaa91d6a555b882570bb47ca735d156dc8258c862b1db1796b8e95028ae8ba9907457f5562167f338895eaa72cae2b0884be58996efe0f019e8c3aa817fc14aa54f22cccf0bb10593b0a523089dfad05cd339fc5caa03fffcb0eeb79ccdce829d8763e19c5970d6be3a54a915b59f0b7092d0b3ca72c04d6c1387c22829ca1112c2e2dc521e251c9d0f05799d91a47557f1fd8e3f796ba9c128ec4f4afd)
(br 60
(pk 7 24 0x915fc6bc4c44caa6bb78298eabdec209673b85397478c3bd729baac563b0a54b41db38fc861655c49ffe0303c08158b2ec5fc4f8b97e1a7a1377acf41c4d5529caa6e7462319bbd11cbd5e172fd0f218fddcae1ab78162817fcfeaa0947538170420859495c740f0b872a395dcb93e1584ade8ea2d34afd)
(br 216
(br 36
(pk 8 24 0xe8a2b2e0318588acb8b4245b155f22e7c294a48e7f078e61d2b168ab39de0bceb16e816282ad7681f2e1f88a3efeb70227ff9342684bbdd74feb74d0e80efc64bd00717f1535a0c49f1f77aa4b85098d1c8e94e11ff15dd47d54fe34065a23e2a9b51442fbd0b14748e8d748b0242c2b875784710f2c572fe0953af8e90dba9756c411ccd6c701479a6b90afe3f794f953115aa0915310b1705c8f0f0942dc3916b4c4c4ac0b15e422aa05ff9bfd)
(pk 9 24 0x25c2f1010b8689a5a84797029f549eb92132a310b239c808e51363e0e8091858a1529d5c2fda8eaa4b437f88e0fc2f1499e35934e47a28f48eae238aff31058bfd31153e9ccd6e4b4d53c6552f3b7e8fad42f5439bf8c657159c631d611931023b14e540f00b9008ba3e1a39402ae14159dffbcef3f88f8d505670597056492e53aa59a549729cec22cc65d1c5d4ea712296ed14e533b9ac16fe1481e0b6e43ea40be4a0cef2095db7e26ee8141d8a042d8bf86aaad18874a94f2e516b01a7c4d6fc3b5a7782eac99e7555394b97dda6344223cccb48cf2d06b3d1f1ca3dab618c4f38a256e9500f1426b7c0214478bb4e40f4a96c72e0b061d1a4f98ce4b4ce47b513e3247539c8485724aec2e67ad92ef41733ab8a7df856a8bb))
(br 228
(pk 9 26 0x11d5c5062b36c291f8c9dfba2f7243476778afe6eda8a8562feb7598131b05a6aa96799577e5762d1731b547c54bf5b409c4c65d5eebae4a911f88c9bdb852798afe4b9518baa22dfc682bfefcf36bf463137c75d7bbab74149dca9c8ec0f1dffaf2283318fad51c3dc69e008ace0d55599e88f888ec903f9a799890548a3e6daa73777e23fe2f190551ed40b173fb396b4f3fad268395856e2808454f552323bf96f8a0c736a131551cf2da6a4f0bb7567a3e7ad753d6a1317bc8ed5b4f950162b38540c1454297f33f79d374c45cc5aa807bc3b2927eb61ddf9deaab4ceb5136a41fad3d196fc8e2a1af1aae495c34ef15fc6be2af1ac51cff2b804d6b0c19e0b1711cafd0c228cb1b14a48edf8e53d31aa1725cabf8fcaf520a2b0e577a7f127d2e55fce8df91c6794e5aa9b53c83a162b387efe23b162a19e5864b8b9542ccf4f3f9163be2f3847125445ad2c32ab74b56b524d6df)
(pk 8 20 0x47d540297c497011414e9a11e20631aaa9c7781398283cc404ac036e008ace3385268b42bf8521a6705ca856a93e4d3a1cc1c74766723a7dfc0623e270e6b26da988fc8cf3abb6ea73180e97094990daef222f4d4f950ee08f34a457f0e857f8529cbf1a3872a4754c4be79abc3721869884c981628abdfa05cb65c970155ef4a4152ef325eb62586e0b9d00b3ad44da9))))))
(br 60
(br 114
(pk 8 30 0x31955744f1aa521e7972a1e6b611c15cc2e4aaa9b89134bf41d3e0319e504bcfe2a5a83a536f01f3f1492117922cbf17a8bb448e90c158b3710e0c16e6130188f126ffcc65cffa554a70b06b16defe2a0549154a96e49ad6f4f80cbaa80ca7c9c551044bf9370a8c6c2c8a3511414fc72af3344f69626fffaa89619e798681e57694bce0cfc9ddc078ae144827272df282aa54e1dd270ba4dc2c4b3cc6a57653acf4a5a70bc0525729d93925575b696fab751f8bc05fcaf9c075e70f54ffe4220bd18900d10dbb41615eee7425ae2f2fc772b56d67844971b7f15c50611e2bdda4976556f2b98890afa9cbca0cc65cc46c037303e0e253547)
(pk 9 27 0x18808ecb2dd15bc7486081fa90ef091d67f96e872ab865ee9011f92a9e3755c7b66cd47c4153c5bf4d9e1d3b01751de51f53cf4925911d87c23bf5d722509b98747656105828f94e5714f67cf8dd7acd0a7d4d3bbd448de476136da4915a7ebc02d654c46c24891646318c49e61aa216c1e771b7f27333ca903fce5759eb9bbd245972e488259f4f1b2a454761a1b253256bac9cb40f7242a41021503ce404167459702544869f07605c98c1b307252d31bc9258e591b1414df8da32e6653709b75a5524725d5c8e3bf201323f5792fbaec937db4038419ee5bae92ae615c0959bad625ea568c6147677a78e5e55e5a839d0745bb3caed33e54012b358aa0c77f839139395c0d924b91352dda4ca31f6fd678ae04797853eb98ec748c64175406ce35))
(br 80
(br 114
(pk 8 23 0x1b15e25aeabdcc79e06c67890df2bae6b7b04148e63f18df34dc2b720cfb99ade57b8c6d86575bdae318742ee5cad944ace656e5276dcc2c7514ae6040b2827fcf14ed5911ff973239cb09799808b75e72c12735ee573ce122ec72e8983a6982596b04bd90a13136bdfda696a8958f38cf7983ade4b85da912df24b6d39657092bd1987c85e467cde4b7d736b0fe89448e0e2c9e5697edd3e6c23a49c590dd88e5134860f95dba9bd2624ec26146a28395ada5cd1eaaa2fe83af75bcd6036a1cd6f9f03eddb3af971f8bde4322930e7adbcdd15da9bbefa89e5973c9c5f3997eb69e83afe56b22ad9cb09b4af764e796aba39a3aa8570716d1237c3d51752ca7d8341e795)
(br 113
(pk 5 20 0xbb0d8e8a0ae43ab7c166eb597091ca149198dbf0bb4aa89afe7f47)
(pk 9 28 0x184ae293486b5023a1be176eaab39a73184da48e16b732d63e3b6775472e584b5b08255cc1d2ef1e51fd28eb3cef06f89ad91f63009584a04e837d64a86b723581fe004245790d9b7829d05c17508828bb1782ed1916176b97ecebdcd3a6e4726e03fc5b098d8ec8afe2a7a6334e8fb48b6ab3e4fe22deaf2cf3b898da8be6584266b7579419c8edba5934825f91d9e74a4d6abc4a74048ec113691e47a9804d95bcae178c6c3e473731f9db08b6636ed733a6efce02ea3ce91259baa6d19e0cf05c2776bc4a9be9fd91e568e5e53e33c9382fee85c7fd9127326e92eb9c39a472b46790caf44377495e77b2f42b62fa4c3bbea269c69cfceabe231da3f75ae2fd7ac98557411fb294b51f513099499ee91cab986bcd6a7848df2a06f891b137c424f347cf582b5e7816166b21b60b9dd0483767843dd1d2bc6d4f726e8eb24b6bc9732bd91cb58767c61c37cda4f83ae467919ac0ac2cfd8c6bea0586d64419d8166b6e868cf2cd6408c613e568160dd04734a4341f06cef3c12571be282da28d8a80b6e8a11251f85c72967ad6da1b02d23aa7ad58ac397)))
(br 102
(pk 8 24 0x690da38e60de4e4926f7be2eaf2831de176efb884da686c05e2af6c341a7cead464b7ce4765933916571a68e437d56b5d4dc4a7d6afa3aae2518fc8ad6e09fa69c37c49ef2c8cf44128e26f1df92ce934d0af4990ecf8b69e2e736805a59ab99a6da8055cd36b6579d8ca7c172fac84a2ed3ec177b75688f47b269c49d165431dcd6e15613a392b18d6f9f16eddb1891dedd632b833d9ca736f8d80b77b38df06785d86fd1415f2714d382d6c14482b166ea78682a9c72adc14e623c5578bc05e7fa46d2b998d6a4707809a94710ec6399822266d126fb75dfa98ae866945952f4b497694137314eb2b50d35)
(pk 9 35 0x3f146aaafe2ad34d36f41c2916cecbfac849de76c302c6f9fd182cfb2090a518bfb20cf24e07d64b7c9b1af2dcfcaf8f24e895b6d56c73552a9bbc9c8d40f0affa0c3562fe47da05629b762fe040dc5d95bd82fe3615c1d1fe9a44d092baa8e50121bf8567f023b0931a3c75c96f3e0bc9a3606f37c023a437e602e6f9870babc669fd91272b8683782093b14b734934244caa156406176ce0360215ff11c05071cdc9608ecc656dd3e31833c37c51209b6e13a40641c1216b9aaadc5cdfedc72a3b0457b372158559067a4c4d9d7ba6edff78fe470c7e4747672319ca89474b92022f1d848a6398b6b7db85d954f8fe4d1b674dc0607a13cf4a7a90298dde43028905a7ac88bb1d05725be114781b151b7555524711cc75f396c2632d21bcab654b71329ebf2df4b38c80ddf34e9b94e07c7c41c29e92a0312ed7354829723508db965da1d3996f6f017f3b14f2b1f049d1cc5fcbfe86affe4023b9f0d5fc1e1a8473553ced6f0147df5d962fe362bcb4c683db8571792bdc96f525903dfd1873fc14a3e23b4d26b2714ca85da7c0659670e7f8d5899b5)))))))
(br 244
(br 176
(br 122
(pk 8 22 0x6fd09c0b92b3c0a8b9e8165832af2c816703e2f8cba0994a88f134e846763071965a14866e1c4d3db7e678f86c652d62079c91ff3a876611b159ae1837fc14b67283b1490ca4d29d67b7eadbc91852497f5723b9d712a2838d9239dd64484733724ad76326d8ac3be21346213b0d81eff544921090ac72aa65942b972d16c7c37620b23865cf310bfe2cf4e8e9108657a0b927f23f73c3759b34d2b2d720e213f10fc96f8c8070acfa90766a334ad16e2078848cb45eb)
(br 102
(pk 9 31 0x2bd45e47e2169809add38aba855750cf3a5c93d9c87709ad83c30eebfa832fcf0d5e438965715d3cf0e03a828c65b913289396459b31190a57e60ef50cb42171df2e480493967a32cba7033f23a15d4323f8b34b911645f342b6b22f661d234aaf84e1785e881f25013e63f0b9c315ab64a3bd4f25e25a2b37e6be19c5ea0936f163e6e444b0c8bb4bf312759ee8ee8f95e74fe4950996fcdba592bbd05e7a92d37932d456ba461f9b23cd959bf46984e69ca733acf71994d6b4a9442c491b11b8ccf071db28a0e15e3e4aae9adc90b082a0449c70632dec0f393f4e4a9c2b1f3ea330594b4b3c6ca2c105a3dd48cc12f1ecc907365e731ade194790e5349b5d77417e1c32705c885ebe1f8650c8ca6817417981b56c5466941da17a0bfe6427e783649cc10fc2d6f1e97ba9ba8dcffa21ad4910c5f05dea5a0c565bd387331770df997d645)
(br 162
(pk 9 29 0x494aa095d070ccf2b9e14bf212cc51ea8e78a86051b248b05e5a65700d573ccb2a6ef9caed552917922b3c6cb8703da5372bf4c8dc612466dd32ce44370391c4924e75efc2a77930ac6c679891850b05087478bc51d97d0dd38a2294d158ea0c29578d808cb4aa9f5ba54722948e030740da6658522d86ca6806971374d5944a06eaed96357b02a1b75938edc613192faab49d665951aba729f922a9898d584e64bee9beca621f1a893b86f9159eb212495c32a471f494a80e8c83e902b17d2fbb7d6c996535bae49234118a5650e1a52a24ed3cf076d253bc89bc1bd79222d9966b17f5b865486e9ca6bee4de65c39942a94527798122ddeb0dc36524ca5567852af7cc03bea4ca70184da424492af7d79725ba5765495bf23b10839d7f95736b91b7525ec66311e6ee748c640f418ed5e36cabc8d5aee7d5157121381f83b5c26fa546407d5e55076fc8eaac467823e8a3203099ec8e46aab3c2cb2851f)
(br 82
(pk 9 36 0x7966a82e9c4b396f8cab6eb4ba722155cbc8ca82ceab17e08e79e1cac325827ce33d986c8dc8c263b0ed548c26f3958d2e7994eece631d8bc8ce8cab335058245051b0d51cd2e78541ff0047909cd721bacdfd9d827f948e58c128e7fb3c735b0994e3575b2c32ff194a836284c03d6a269cc6599a94e83b586a0607828329f8a24ee1bf359e53a482f90664b2cf56c4b1271b2f2160305e0e091166f8939a6591c6ae7aaacfe89be28231514d91a7025f690c8f16839f9541197f2489ae9c4b32529499e3506bb64554d064316ce47613012f8ca82d2fe1653b9e65aaf244dffe1618bbce427125bec22f0ddf99509a2909fadf22e18ca6ab3c84e260303d647d127b65c6ad8c9f94be0bb2cfa2bcb87324ca34e4d7e60a160bc974e74f9a33f3c328bbf4df19ff8ce15fd64fe8e19f34d4fa1436fe35b37b)
(br 160
(pk 5 16 0xc5b3cdf248dd9be2a6ba0af94e4449d5431619a10a7ca64aabcd9a8fb12385ccb)
(br 184
(pk 5 20 0x25b12ac1eaab39131648863cf3d53fbead5991d1f9be149be161f97bf31270b86e65)
(br 32
(pk 8 39 0x251aab61b05aab7e4750437668da3c37a0d5740ac46ce42c0defc3755d316f283e16ca587ebeaf70ec229836d203627404d265d6f26fd4ee9cc2dfd53a74a557f5a41a38292ccecbcf84e649e6198b3c933d25fc6ace539d4b594df85cdf03c1b367bcff404c88bade6685beef2d75cd292574e2594e477f657582fd74cd59e78cadff16b3ca58d4e44ce64a5d4279e6c159bce6df0cdf7f339f1f)
(pk 9 35 0x2d557f69019e7e78d59ce7fe6538fece46e2d44a723efc7b6599b5495bf6266b2c62f8b23925f33149c077b75725446ac10d9af54a76fc8f37e13873ccb26a53e5e9caa49c489c3798496fdd677317c9e1c4a2e24cf33925c93b91c6cf3d548d8224e17fcc1faa9562d233126cf0dc0d9cdfcd65660b4279d55fc2e538d4cb722f39e69d4896acca70cc9554cb7f24bcea251c68279d546aa082d8acfc20ac24be6d9f99602e9c4d59ee1a6fbf35980e321babc94162a72172d1465964063e652823058922aa0d98d560ba8539174a5c3b9205d822909f11abeec292e18a5a6f9ecaa0de2354a4f6c224b2f379e14d655a6998a11a8bc36940a0a8426036955716cd35b184e1666d22b3d6679826319a8922848aab875996952c9cf9c4939137e4414b0a2aeb1d69795529c941672621475841f7ddaeaa5ba94e0adf95716929cae9c8814a5f166294c613cd3b2f3d678938d4f360acff31ecca3347e278d3d4fcecf02f24b495bf328cd415785acafcc946ac12c321658cbaa0af3a302f3d889129d4159e162f0a5a3fd))))))))
(br 166
(pk 9 30 0x69faf47a8c03dab9e28f8ca0c769f31121ba349d1b7a97578a5ae68f6be2796ca26d2435bc1f1ecde20abc56329375418ec06125b0e79fabc245e5ad7c4c482497523698ec37de1ee36619714bb582dc65fcec2e49cbc9ecae426719dba5bcc94e197ab64b7c1b7715d2477e786702b453b7fde0dc7cb22c61580ade4a74268259e7c318d94eb3de747cb5ec79a259018381d8392b9ecef398c82339289408d62567e3129e456c82eee06ddd64a26460ee8dd1b1759ec9d37c4106e535b3d87de16d1e4a795265beea676323cb4520b82ec3acf15b139193f27cf4e3728397da6158161779ece982ef4a4f333ba8528e5c5a3b3717cee255b060be5c49517a2d80a7c517bbf2325d9c513b831f8ca247b37c3f0b8333d84ba7a2c1e7823a089ef0f6e3496fdde12650829235986e3bcdf0b88ecf2cf3f10d082920aa612d2b9e25218094bfa287b1259c416fd3eb3d3323b92575bd37df40435afb96ea4c2ff)
(br 206
(br 96
(pk 8 25 0x8f16b81a475eea113a55754311e74491177bbefb979d2776f9f87a5eea93790977b48447e62061f00ecc3f0ac907f8efc2e555a697b18d529b85e47656cfd3783eab17a4c8c423b7a547bbf04ad3d9dc1a19acdbf10de8aab5b1d41a7c36ab499ec920322d37cd67777d2e145cef824a9571af84e1e8a5a112bb2385cf2c63ac5962362b33de69666a1eaa9086611976152df777ce447a8b31624e2bde6421112722d1ef2f946580ecc2e43cd4f6cdfcc0d23144657f52a65831629f829e448b693a23ed3aebaa80c220dc4187aaba5cabbe460391611047133d04ea7729ad2677680d4177d54222b6635dd)
(br 36
(pk 8 23 0x2bcdd45ba8afc60e1178b6d5450713d4276ef0e097cc64ce7b1b2359a86ac5863c4f466622e069ab90cf9033dd30b183887fa728f067e4838b9f5d492b4dd2f8fcf4c8b59c502dee0ae473f475a48e0397ba0f88ac47352f47b87e413f72e7de47598c93f555e722b35b7484045a4fd538633ba8f93fcf21ea1fbac8fdd5797885e96c91c41178fcb4f5d38b3fae82b3556690fd169d6abe92fe47a8b24e7519558bcea7eef66b9ef2f61ea10d47c414fbbc6beb8395)
(br 86
(pk 6 20 0xaafa42e7988d47875e8b6c21759e673dbc95ce5ba77b92355c1c76d212b34b8cbe8687e212ff21979d7093d5118ebcc7b9e17907068a5b5d5fe50aabd2a6935)
(pk 9 41 0x623d6370c7a3b01006b7ba8fb34b47b55072a0112717d6fc02413165dee09627b378043bf52e46623b692bbd0da0cac4bbdf23aa5d1f41d73552d2a21e18826595fbc0f065087fba4b80c1c1f95fa2f8d9073a5af228573d11cb8bc645386a08a0f0c29bf5a557ba24e3b2e75425475145c0a841561a9c97108a29d9e19b455a3ebdf211eecf844027b540608e212456307282aec6284f56602aa5bde21395b5bd37a3cef2ed2c9c5e46e35bda709c48ac061583cd6b4122eab409e75d5e3229679ba777c150bf3188c9150b0c1c4ba15077419b77e8fb41575983ce4894b19acf1277a0a5a0a348c745603249da3fc432263bad3c31eb1aa0cde411b3ce1c1dbb3fd618c022cba0e571d4fba77192fa436aa41063168ba7c362ad74979018cac37780882aa83c7da709995690d8086e430cc56d732445d5b0b347d143311f56122c561f8a6a180916878c86e2f3b88b8f4fa0e5775df77b9e2bd0bd05dfbc82c7c156996177b1bbd4160e32eb057adfb4bcb355422e4426a67))))
(br 96
(br 236
(br 184
(pk 6 21 0xa08a7eaf099e7948ed2fa0bcb92ff98664a459177be30e574c257aa5a4b888328b2c85f886e75146c82ca5e832f4d432fe3567)
(br 220
(pk 8 26 0x21ec5eefd9a64916efbcbbcf9436f17f1e956bd54b9963beaa12960280ee2dfc8b2975ea9992d2ef97836024333b3528297c2965371790888b4a63a4296ef2b13c3dabf4557ad27273c44c92522d9aef7d1e6f95d74b0c84ce97793a1e68794b7f952e99c4b3245ed255ef95d2eef7d21e846643c5ccd0f954fbfd1ec289e2f22c597a4a970a0f85ecc2bbbffbe84252c5949a4535659afe67217d09253517cf5fc298ddf2c36fc74337d7b)
(pk 9 33 0x18d51795e74af2a3b7a29abc5e3a726b1129c8ff255b32963f0c8bb082eb91716b343d291ed53fa39619549a9747bbf7f9477ca5897cf1f85d3227b2d07c66673e5668fe1555d62d026bb94f9ad9626b7e4221e85e8efa4d3f7829fd96ae10de96a52fe7cae9cceb34a0cb141561ba4ecd6644f34deaf19692108457a11198971973f8dc4ba545861c9569df9a173910123bbeaa798974a8b190dcaf412c8c200e76750b8ae89665afcf15ca87e8e8259be66187941199ff343284946355cf0895d89689fdf3cc3b7f753cb793190b5c2b2723ef1286da4bcc5865ca0b9ec4c9390d916973a0cc16bd66576dfbbe03250891608e264bd0e837c219bbe19755ae1143c1f59866ef992055b4797c9262f4365be458bc9475f4e6742cd34d1d2aeb8f7be01094186cbb0c1b8fc2245827be0fb35661b1d7cce78675e7f3b17d1874b24dae9c1f2af7c3bfcf32b30d8ebe60cc075e2df47fd4b157bceaf44b3248b66f6f945fe1e197f620731c26309e2f3bef7314bbf4b8cf1a565fc2866ef8e90bd8ef142bfe09152336cfcef020ce2e9fea9280cff9a45ad84e12bd35)))
(br 266
(br 88
(pk 7 23 0x1e8afd7e6e9cc91272fa1eb37f11cc8f5bac38679e31971917338021775fc742eae12923fd0173cfc2e1744a469e8fcfac381fefa1eb33397fc88f3461d683f159a79bf377c64f7bc5f28b6cfe65ae628dbab32d77c2f54dd3d35)
(pk 9 25 0x3ab5cc39df8f51179e8961e7b0c929a842658bfacc1b87937cd406975926f317f5943c5e0fbc9de2f6692a6fd99ecc49a59b24155d2e3afa357ca17d08875c8d54f4685c1407c57ac5fc5ff224e3d8780be77e5f3d3cc6cfe030d8d0f4557eccc592190d8b819fe04c663a48c84fc1a74f21a6a7f1ea1e543afe070ea1e8d84726ab30d33a51eb10a9ca6f3251e467e293bc95d66d710a7cf3622eef9dffc6b5412ccedfa898c2b261b593aefabc929e619e3aef36c2aac85de4363aae9be9becc6a77a3cd029e82f50924b2c59a1a732f09c691267dbf054de9324b352e7b1789051b058f0125550d01aa9709c6ab4123df1fd89cf7c49cd3802ae2aca5d14159749dc5867bb47e34fec42a307945c4b4baae6da3ce4557a937cd45045b31d271a62ce442efff989bf17528646a723b717d51e1b214faac1b14a682f7c151d98342909665d018542ff2506a351e9f19e2101757d749c33c063b0d4894e89e5784f879f555921aad26f8c52a5d12c17452c48a30d051ac3c159ae91a486f9a1f5615726235aa6985b30a86ae5a4f61b4facbddd))
(br 88
(pk 7 17 0x3eaf1ee2fe4b95fa69af812342a8e044a2ecd17d8d507e2ad1e9a955fd061289e3b359df354ba7c06175702fe350a8f1d418ec8c33c0611252d3ccc6ce2d2a956cc1f1789614b9e98819acaec03b117ef)
(br 184
(pk 8 24 0x129147464926769555702e3f89e0bd52a1162fe62064a2b85244155dfc2eefaa9f94769f01baecc95fe5122258ff28a93339c8ba8456684f9482a8e9be5744f3f8cd8492035b2aa58912512f8b227ad2cd9277d37c489293f0f0ba523b0c67c5d3be0a34ea565c1a9be6a0a0d61ee454d3be925fe521fdf39171662c90a97ea95e16cc01c6b5e3700e1b0b06159f31418867622151292337c47a4463b0ec538cd4c847881bd)
(br 40
(pk 7 28 0x7502843cc562ffdf35c3479e20115fef354c63c1959a19be4a758577aaacc35a4e43684283e5f4df4bae2c34b21bdb269d488849a0bbf089295d91c06648238bd1de4a05679a310af32ad98b814b38f42590d973be418edeaccd432406ccb3115b2aa01cd2494e4a030da5d68df8a350d6a8a69f8e7f85d6c8efb33e79a0357)
(pk 9 29 0x3a7497a3f7794e8792a5d31dfbf825bf5ee49498bc86ef9c8baa8e93f295eb646493aaed8fc941aea52c39bf9be0aae25973e92a0ddf59988aa52c38a4eb65fddeff280c6425a46815c8bbe32fe3f12c943e622b9a7f76c95bf7d1bc2e1bf13de490cf669f65c064ab4c5fc28aaa96f21bcaa744b2937e4d498950c5eeafa00e743790c68943e0a1a035a622ba41b37c155c163df29e6935e1b43c8c2eb8b79051909018d1b267552daee9386f1f844c6aa52b31ea3bfb3487a50771df807bc2e841aab29a7f0bd44224f1aa9be32d344a21f1fecd4436ea17717e489e5e11ff8896694eb293bd928f06cb9c88286d558bd21e142bfd5c5f3afbe1b6952247a3a7ca7324fe77c5df9df948f34a5fc791148e7c82abaccc6a9ff8b03e19aa543b2ae215e7bc57cd1265d67f31a414acbd35))))))
(pk 9 30 0x1cf0cdf9ba70dd9a879fc2abc3777cfe2266f4e87f0cf31c37de1bce5c337e61b386177497e78cb9f2bb1d1b22d949618e77e8ba4ba49c3eb1e79784e9470e5e3e573f8cb512a03925da46f29bc2bbd09fc7ca54fe03c36ea823b03c8ea90f2b8cbef62eb3872f0710f15de20b9e1bbbef61de860e1b92eefeb1379fa3eb484eae2ddd55593bc2b155051c3839525018458a13763e217b392bbd109a9fd8849dd84e4ae7b3feebbcdd623559023fd54abc4f4a58ab4212a23521ef585298bffd0cffdde7a1247e226bed0455c46662fecb0f4d4ec3b2e1d838ae6e95d6413071679e3745ef6e1877eaa965e91e695559386eb12d379e64b070ebd723e56e9e5665cd7ef10da4f6faab6bd12a1cff627e63fb3c27f39fc6be424c46b441acb3fab86a7f558ea3c25aed31ab9dd317a6e86bbeb226fa17f3b144f71ef1180ed7791d9c99caf07310ed7cb9c31d07dba12294839f966aa24595f06a3c85896feb8e5a4beab6b84d1349a4e43e0395d847486215f46230eda6af55b5dfd0848eb12b08ee6935512bd41d847e3181394b88e8bffd17cd3730ec08eb0aacf7bcacbb47)))))
(br 212
(br 160
(pk 8 34 0x66b8dbbf122cbf79304d7a946172cf1dc4d6a2fbb767a45b75539776c0741babc91a6e030dc2c4be26da0c06879181edd558f98cf8c8ece4f6671c83ef2ea1aab3927247dd3a91aae9ddc979dc621475f38d4e19851d31dcbb0cc2e87beee197ea8439a1992a1e8bae1b924962259d066269ebd9e73dbbe3e377adac421770c7b70cf47e8e339d47dd639119bae885c3ab8233cf88e6720952cb7e57033ba3aab0cf05bf30e2312216269ba726a508f62e4f891eb0d3159140ebdc42b239243312d26a2023af5893bcf9d564669b935953af92ef988d311223a9d2e1323e74b904c57e4585c4b988a56f5cd527724e62d7470b9adbb6176c8d0672eaf242160cdedbf2bfd)
(br 184
(br 166
(pk 8 29 0x1373d15da72e322c4890e8c05a613018bdc1236eaae148ad8e9359169883f46474513ef54e1722c9595a4fad2cd0884d6f63849656780f107715f9d526158ff02909c5aeea3b419f31d098a6365bb396fdfd24fe7f5fb39f568af54fa8401fedda525380d1ec44161549ef9d1f18271f6808a0aa764e6b3160aca4a7a0dbe84464048b2520829d0a48472925e76933cb8bf47)
(br 176
(pk 7 20 0xd588501ce47e0b8212dc59f760893b8687f51f9563a57dd84e475a4c30f06782c47e15196bb62142456bb63be99dc347a1f83ae1ea99e199f31f301c9656f05aec70fc501b48d5e519c852e65718c51a5cd311b1e87e2ab9d47e293b5c33b331cdf9942f5fe1f457ade99ea9842ad)
(br 216
(pk 8 31 0x4bb90199098480e175aec369f06cfcf64594e477599df5a46ac4740212d94f6121a176391df5f75599d66d23b2a155a19fe430aa7eab04c2b98ec56dc9d3cf54e1a169191a88ffc355715c5ea1958e6a7b60bfb14b8a8882bfe32dd968fc7406435bd668f0984aacf46c87bf53f8b0841151f0597134239c97c3ee2d0f0d134fbbca31e14f8567582d2b32a3d92823fdda94b147856ecc41a948ef4639f9e8c99da4b7098beacdffac32149adfb282aba3)
(pk 8 37 0x1b552eab6b8fc2e7dfe8f2b8d40611e118a33a120499b987e4d4a4729ba52c44890c247766491635da4caec25f92fd11bd82b17f190b8ec77b43f8f12e95d77c2bfe55982e9adf48b7a3a8ec2bd02622a220a75a35a751b31047f98a1e3b2fcdb4a5567b08848c9f2a512b248b0464dda49eb96a3c0e190d7f1f9ab280ded32968947cf61b537aac0624c5c26b4f84da519fb17581e02351d0b80e5f9f4223b1eea3b31aa673a99239a68e919d75c3f1a5f80eab093bbacca932d47a7cae086588ec54072375b4837fa9133a7c02ae5a355901a6594463d23a512722d56cd0b8fcb419f5552c9512e8f1e55121efa93332e08227b887aca462a1))))
(br 64
(br 220
(pk 8 24 0xdcd3fd8e8f8966164be50b23853e50b14df71d5521a8bbee4a116516722879e92895fda486534428d1e60f525c451f7dd0f77d544afe4607b49336ed4177d54a77790f24f69e0d70485ecc52e5f9e929eeac2fb0e4245ba71a055734ed74b869c8a1e5faac9484f4577bfa25c843467feefa78064caae44371dacd8eab2fc8b3d2cbcf586943de289ab3a5c7582b3250cd35d53df6a43fa39569e0a167254f03c0684f77cc51e88e4146eefa6ec4864947ca775cf8aa86acef39796155a7d461e0d29ece94f2fec72515c2fe82837bda73bee440f92cbbe502d26bf549ecbb)
(br 208
(br 162
(pk 5 16 0x183d68fa5c244cacc224a3a4b8582aba7c1155a7848b0edf8edfc51c8b)
(pk 9 43 0x14f05649875998b7164aa2799de2eaa5769485382e2c068f03d6694a8b342e72279a5d98712c2626a91611042c99e6905acf4f69eb04f1267d4a49ff7e0b1f3bfbe02e827bd872ea62e8ceef90cf9820a4ace0f8976822eb3005673f08ada7bdbbe9f31cd2498b6fcf37166c8840679928f967c4b24b7e2da9716efa3e74cd7f5f8a2ce1602c0b3f5a3e5612fd8c428d66fb9d71c0b2547d440f0ee7d66c7419d31d2693262232e3fafc64ad51019c8b7e84f77c165d3e4a269a712dc59246781110f5b0494174f12cf3716a70502e1642148691d3cd3bcb484c876bbaa3c22cd6380c33ca762fedf9240bc12fd52360e8a1a1119019259aaa53ab8c69e8f7505bc9c95cbf2499d82a93bffa38ae0a4179210cf29cf305c17591ce45df2fc37eba729e1447fec711e08a7f52a53c8e645be4a7a5478b52ef24a5f9e73e1934f6697e492563bc884c8f22ebb6907e887e33a57f63aa925bf2ba7d1ef2e2ce8b7e853454ddc602b659a3249695523b119ff9fd0858ebf279bab9233859569e7f1b3fefcd31f25317f47393f4974954f2d47ce95ea446f6489828b))
(br 232
(br 216
(pk 8 27 0xf4c56a734ee9c468e7bf47abf1f2888bfd27246cc59f524d8657317f0b2a564621406477ffaa78b9f5fd4f2cb241217423a8ba8d3d53cb5ec64fe31655823b1936189aa785ea96bb62498f841790595564ae9495dcfb7e0a1aed1f8c9642e8309924561d2a4754b4aa8642b47fcfe2203670c7934f050b768568c4ac6d76a93d05c2ac8b2463680bc40b156822d2e198c564329cc8b60df45fa486cb84d79510b9a7152ce3bef4a53efac1249d6a7317a154705869d382c505dfa1)
(pk 9 31 0x1890babad5556722648eb54761b3949b5cae977a3868ece558f2fce4ad1ea53f8a888c3b125c29c8efac4d2df1051f01854fda44177c8df286d1f7dd2fde0ace570b855892712b15f98f6807f9a407a13215623af4c5fea9c92330f1f4f29e12158d11fc29929734e4ae18679689a5fa30351cf942eab2d06d515d512ae4fd392622a221b91b4a3dbf10484aa33c49cf4ae5fba724becf894d3fc42014a54060facd8e21320dfaed29f1ee9cf492f63bc2828d393d0d9fa5547c12e64d2ffc9644b8a129454d155b668d98c30e29d098bf069bb924927f17f16bbc5ff4849d1c15ffe98d50645427a1612568b6a8e7fb17d2b8519f08aee3e1cff628e0599dd3b932e2510cfe9e05b7e578f0f3674bac8799665caedbf74eaa473fb3c5d1099e881662852e037dc17c8c92bda9))
(br 202
(pk 5 15 0x461b2395ca788a7df4c53f5435c10d7c92ef1c2e5f88e94f659)
(br 256
(pk 8 27 0x1c5f97f3bcca8843c5d99461e8ba9751f52a78910889661c1f957c6a388ef42a5bd90064d2b9a73d7f29cc5927e94f34e89e8bafae498b2bcf99a1aea87bb2322444b30ea7969ebe6662e5c2b909e670d8b47b935272287987511a94e24422ecbe9d9472d4f9ef4e173f8d5d6bf10953bf213cb8a7af90b3953f4879884b4c3798d199c868e7d0081e1b2498c9a3a84e53be66321350a5cc58d668db3fa35f81369fc942729d69d45d29dea90ac246aab5480d1c67468f51724f4d38fec4542af51d83f45715539de2207a7cff4f1ebfb10944f4f9a74a4cedf9ff9249764a9ef60909fc9822e86a8158a7e0fc5c7098097c1518c9259a09c4d3d269fe697f4711ea8c7c4208ae8c5393ffe8322a1118be2bd0b)
(pk 8 29 0x4827beed3156706d1d4f4b97ebe458bf3647adb17c974731a31ea48bf3e7d0279d1a753fac04f3de6b7e0968e7a842e9467029672124b7e956863d90d97779ea13855f4f48ebf2ba9cfe762521323cdf485db75896e4aadae1acdaae2cab822fd2ed99d9047aa69d82b321f65182ba8c682ad3e67f45b5d09c46bf00e2559bef55115d027bb6e48fd56d73d4272fd3e69cb4a8abaa5a76cde9c458b5d74f7d47dde0d58b3f28099de5d3b1c247632931fb5c2a585d1c45cbacd8284ecd19e1f2b385f671a8560b09e6c586cfa92cd3f8d55c7212f25714dd67bde558f87b55de8e21fc9339c5f7d98426774e5784eb397a93a74bbbc8e6759))))))
(br 216
(pk 0 0 0x0)
(br 208
(br 28
(pk 9 36 0x39fe696285488bf1719c57ae9290d208c46c64628e865c4902e5ce8ce4d0bf0bfa2383fd273fa2c14d668aba722cee41977251742ed226aa953e77d0d12c8568412a4a91cbf0be094f5523aa45a16a738b252fe259085ba70d067b9153cc59e7cf1fdcbbc8e53882e7b05f77e2278aae21f2705d38829746c82e89a676fd175f98967221764779da4ae61c37b35df3eef329c25434f4b916e788b1a2aa177a5c7e1173ca72553cc3916b42fd60a922a782d52f394e2095cc5cf10c515fadfbd16aa6cc9777bac1df5b14ba1051272214710a8884e96acd9a20e9314b8558e94a40443de73d743cf5acc64167bde1b1d24d494e0d11c2dfca7638fc37b35cf0977c0b972dfa622aefa9eeb77968b85350cb4929777bbeab0d01834fc5a227dc70bacf0454fd2480c22a7b35a4142d5dbf65)
(br 40
(pk 8 35 0xbfeba324ef03669c894ef3a5c1f6381e15ea628d1e9f797cb410525916e9c4882b6f82cbb2518d04285ad2383a293475d9712f4f47d7ef33a766f3d6662f4145a4a57177b124ca574bbacf48f523fd4a8bb51e2df2323fa4bd9fcb51f9a11125282c03fd60bef6577c798d5991612c35de64bcea97a11e23d6ef92822ce1bc74f67a62c174f3054f0cf157f959a61cc5b8b197dcf67982c5c177f47169ef3d0877810ae284ad925fc1bc476a4fe0f613ae7d66e7a3e57aa11ff01008584c2583bf)
(pk 9 30 0x30710984a7c05d545297dcbf3bde9286aa474360b1c97ca1a176f38067dcf1df3e16492abfd489f14869b84c25575a55492a9522eb269fd1d9cfe151f7b0682aeb095a758b8b734a7ef23924491b2500acc16473262e9deb36c3057a3d7b77d94fe976029f4a4751f104cae79e80d842612c13ff5ddf89485c2c17ef02ce90c43545bd8a13f2813d46a44d1df52e4548861c2e7c978fb7e3fd485dc94fb3bac342ae4be668f2559bce17778858722c4b4fbe92e416fcf3993d61ae7ba75a23ec93fa491c221722dec6bf3de877f2b3857bd68c9e6a90b82cc93163be83c977c9467aa21f38867cbf3d1544db6baac86c1391758691ba81ea9089e60af6ef817f731cd3162d424a332e55fccebe7884f6fe8f4ff9107ca16650114920363844659aaaa957)))
(br 220
(br 182
(pk 6 24 0xfa211bb2a9e79ba4e25db0ec594ee9cdbe4594b0851c22974c394b59cbb44f3eab924d3b9e2145bae94ea7ba4ef94fb823e5f910a237217ca7ab3aa195f2d04b27b)
(pk 9 30 0x79c670b6bb92eb3a9d40babe774eef7254f249f2844eb53c79fd29e2785f9e05b2479cf917e773d26a901a3d44d6c213091d0a26a7d13dc977ca4177e7f5730e7f23afcaa49397f9442beedf0de4374e25a2ea5d724ae8794e4705396129cae16b23cd2ecb294cb8ff541645d99deaaf253b7ee9c8b2fc652e9929760b4bbd0579e0b16592879264af943126f3c8e05df02efdd39a733b34c5253eeb427f0aae632eb302e5d2cd874bb051c8b12690fe7aad529721bd192777582bf8af3cae749df295366257998bfbee2a8790c8587558f65dbbe97fa6262869e34858b9885dfc557eca3cd497ecd0bacf0401c5752a7916177f63a897e59195099d666a0ce2b117ccedd92a0ff989342ce4467e7a1eab219cf77cd38ca2e61cffa5412bacd0f29dde8fa5d9b7cae98e09bf7b7582e67a78dfa5d311b758177f412fd94aeab7dd1f36fb04f6f4feefaa1fd89cbce126df75d4a42d7cfff73cf5aac86aab219351edfd54352c8ebceef6b9184d6980b1cd63255fd66ce33a50d7e660ba904f))
(pk 9 26 0x62a7bbefbacc9462922a7eaa62fe3cd28b4a93f54ebda08c7f58c82bd617725e715d127551924b398e7f1ac1553fb3a393e0bb92ce15423a4be43ccc925391cf2150bd876758ac709bce4906f13da3e73445562433977a3a7ce1f5bd315f964496262163e628e7a059759019c98cf859de23473cb38505924b2f39ec9aa7a6eea0f8522590d5b3d70c35de291992cd34e116979cf64755571fd9d1f70dd67b608be1b75968bbf3bccec426722d7571aa99fac8e63e731393a75810859e88563c0f8abcbd3bf09fd893332513d1ec283724f42cef3256475f7b48ec7cff17467570511e27b2f5262ef3c857f4dcf63d94e349406b453d5d9ca7c05a51eb30bb0892a2e9249a0d4777cef9df177e16a6e830dfa70b7ad6492975174363b5224928452eaa582f2a7a5c36f41a2a0a24761ba9e796fc923aa3520dfb9174c8231e778b450b253bd922ff7c391158bd4202eb2a99183e4377c50d088caa4c966867fb05a54f5765)))))))
(br 228
(br 160
(pk 9 32 0x1c628ec1418ec0f54bc9df5d4f2a4ad1f31ea8a3898fd6922ddf2fd826da9ee4abc47de078ecea7ce4ae7b338b9fd1d008fcee1255176e4a2d39088ef61c9ec758b8d85c3d33bbd2aaca4c5e25da3d584cd657d307d370176c3700b388799ce95a3ee9cf36084979f584d42fb8e5dd9a21109da09c5d58e44d483a698d76f86f105d6ad83ee5c319d7e2b622f3d559ac869e396e9a716d6f09a27aa5c924bac6ed4b865ff9c49aa458f689acec01aa42c155aa7bcdd11fe8bce5823b4653dde7a5917bea8cf82fed8ed81ea76d655649233a9e51311d5c77125b23af628db3f4c12085f3e55b86390f94da7e9109244133849826b570d30ecdf2541fe22bf1796da2dd4cf360b351f2379ddee9dc92c9ecae670b15c176ce65b7e1d0b358487be1d3ea7b054e5bc2404351f104ae72c11b1c6f6a45025c3d530dee9dc59920f9c343f872cacf53cce282b0e0a34bf050b609164766b4be89bce98715b5c25de115101d3e53d08bc29f51869af197)
(br 184
(br 176
(pk 7 23 0xaae0bc5970162b175a315d2f563b2afbb087e3b499c2678a84dd69bd88bd56ddf164b07e2abdae15eafb83eab6ed412440a8c672a375500908af2e12fadf5290a0a16d2aadf88457123bd05233d21e165d55d6724658a848fc32aa5d6956eb9ab32a130186d8b8d5333bfabc65fe53e6fb80e9363aad1e42aa2f17)
(br 166
(pk 6 21 0x35d5349b295d7ee4a7d667a725979d1f3d86bc45b01724ae7b3965a5cc71c5cb85caedf98c4b590dcd3658368c97fa2aa927fc8e67)
(br 152
(pk 4 9 0x1cc7abd948cab5c3617e2237a97)
(br 42
(pk 6 23 0x517ba964b5f5a426aa57249fb1c5602c22a32a0828d27c9a69b39d53fd60a74fb544b8bb8f0b844f1a2ecd91e89f648b089d66722ff9a7057b)
(pk 9 27 0xe9d46597a6f697d8f235055b6392ed6497d706b871d3f2bf11db2375b8d855eaaab7e61ba3a3c8b0b9a73d99088e7f8372370c523c4b99632df978a02fa33b5fa9d4295d02bab399130e4da7fb354dbb77c3229667462c6e971a3f2590b086c019ae27b095d691b2df99cfe8ecd54ddb0aeabb870912a7f3a108a72fec55e9715e2d19d766277ffbe86e3f751a0da9bb6173f9d119533b3459973bf1f4119c356843fab76948ae8aff98d21e85db70e8f0ffb4c9068dcb41fab8bb366ba1eff86eed2d77c4dfff5d88bc97c29347acd5e8b0d2ea5b2ed856636a9ae2ac44594972b8bc9732477f338a8a08a0b2e2c9525ebc74b51aaba82813393df5192a69cfe841454b7e913c679fcaa6ec87a950dea9baec7274fa28abc58ce111c746e2d522ab17ba92c5744f879537b05976501e7b001a1464cdf70bb64eb9ba4ea996a4bad558594655731cb7e95d1ad4e343acbca687eb30b8acd29cd3cb92e645755422ea138f3100e295e15bb611d56c8c43d54129ac769358c952bcac3af61d69ca77bd9)))))
(br 88
(pk 9 33 0x28230e0b3079e7d3eca4c61f2a786f38cabc518e2b082d06a9a529f0184c22fa7bc6168a3787e0494e6bbc8b2392e38f1d6b4c15ac06ef3d17847112e2c3cef216705573c941ea7dc5de878b8174f153cf0bfc166ca630154dde2d045eaf0fca9e91cfca4261c06b646422a798b11ff1a31f102603898dbd1e3f0b2bdf30b98cf84464ce2b698b6c2e48695daeeaf2722b7d493a22d97204d344cc6e4a3c939f00b92ecfd3bde9de84d75101772e65655066273fcfe0faa3d57856b9c6161afff98c42d7e005ddc34dd267ad75bc7a578813c53701599e516de72bd48bc3ee3553e26b5c7e458b6ef4221d361724ce7b1debaa5f70bbcea79dccacd2333b4c76549fbf35048b4baac5eef4f97e550659a3c3faae4a2af3dbea7c42f4512e2ee1be9eaaaad3eeff231cfcbf3f2b867a4662ddefcde5548e13027f555d4565506032ad3c8582343f07844c7f9d0c68cf4511ad70de2f01325c3718bdf)
(br 64
(br 220
(pk 7 22 0x19c7fa9efd245bbe7b4f81b23d485dd39169769fa5f84462145d5e6214d345d3d4c8c2c648a6b2778c9161157bbe1b420b82f8b92d394daf6ba4df473fd1f44f60b92eb4f9e9a777d8d52bc2b1c25485717d25e312aff76f86d1cf61350a5cbf22c682e7f28abd53da7c142c64bda79fd4e3d152b7cf5555b2a0b29cc714148792113bff9d)
(pk 9 26 0x2b34cd17623119a930ea21bc8c2bfa521519c2dfd69885c27f57a9e5bc3ef165fc2ab85e9498a381714260354bfb3b7e420aaeeb2447f0b59a1e20bac85c32dfa0a63a5e98bfafc1fa887d5e6743c64c3bfbb234c4c748ec5ef2329f53c2f7c0ac50b5b277b1663d7966f5d64269cc51c0bb4f0a4e340bcd310305a92fc1bdf069d4fe1e767c8441bfce8847ac435f48c73fc7663851c2e0dc131a910c4f18bd7f29d13c92d39ff928f8e46566c71d34eadbf84d881fde3aff1faad5b03dc93d0184403c69e7f0b37ec19f31efd525c547916eb725de472117bbe2e136680c222a07e1197778be2238d1de361ae19199ff9e8464b8d8a067a12a1a1104710508a6e04c4762114fc794f8927cef921f83cc40cf24d10a2c0b2e2a9b8a6c2dfbac8bfa0bfd68c82ef2c293478bc8d3e975f4bf05752b21bc8e7a79e19d973303f4f29ac41670ce18d19d7e837dffa435d9ea47ea29748e6bab86bb7ca6a9e3dec88f1167f9fc2cc19f31efd510aa456ea9f27d69e9e7e8cf54d38f87eae3d7d472a7344fd6e9e5553c8f10582b0b05d14223dff3b41))
(br 220
(pk 8 27 0x15344f7f392b2a79fcce597964e1124e880c8d1e07b1aab3a355c5a1e258bd5b6fc36c10f7fde5062eae0ba89e0bcba53d4954cfd60baa44b724f374fd74cd0b8e99d7e5785d162aab97ee48ef7c57916ae5f9ad8f9c1559c4f26eae293abcce34f40b556943ddf3cc35da60a2c4d3db3513dc906874aaa8443bfc06ae0aa70fe8f667b3cd13c174976ecaa63a3594aa467b560d0a95d9691317fdfa5205d8d1956182d2979fae8f3d51e4705bf8bfd18a31573ddf6b8f6bc22eaf2459885ba74a42e5565315f965c9311a7b29da71e45e94ab6155c371f)
(pk 9 39 0x285ad76fe9762b32a0cc112fd6285c551179183eb3795aec77da9b80d378cb9af384c22458178bfad0165c6c26cd0ec2f59d7cf06ccb894e63e70172e794cafef33fb385b13ccf371946e735219c7e655a2d1154dfc6408562373d6b3506724584c221f84717fdf84ba1f267236159bff25df2fc1583c0634f4c43ad086d5a7ecd33aa416fe7986e5f9e8cbbef3d3c2f315a0568397778bbbe2f5d3f9da2ab91c3f4f837fc9a1248b153ac6ad29f86391cf1223b94f9265ac1ef6b869579cf4fe1b09c442c44c47e1d50f303fdffc0f0b9169f3d47a3ee184c84ce97609522f3290e93016ec8ea2d77569a7c1ad3aa7953477a788cac8f01756b9cab657158691dc329aa7fdcaaf29e5d5c36b9dc8ce53772434f6cc46edf6f9e6aca9ffbe7f0b3b48c119705a7c975aeb194bf10345eb5570816a983d2217f058970b14f5ec63522f4b82d069f0278b7ee189a174182d1cdfb2b097e63de63d66234e476e499de4652147a4cbf5591a5cf45e0f88fd6c5752fba9e30f93f27ddca8eb555c0f3d84345df142205bbff9d))))))
(br 36
(br 160
(br 168
(pk 5 17 0x2122d088f10dd1c26728bab3c92e4a7c16ef86a3e2085)
(br 166
(pk 5 20 0x313f75d31ef0dc931d5f9e9ec9179d3e1bcfabe6498eeb7e8f90c84dd1d216fc371441)
(pk 9 28 0x2413a4be13251788fe236934fa9e62469f3afa6b92ef406ef5ef5207baa0c7632c2f2728794e0f5e7e807a8af8753c8c76bdd3716c26128f93e5fef11684e1c86a4eec12a621ea1f18ebbea787482394127e46211b504514fc44be204e2bfaf0248f19bde4c4bc763272ea878023a159ce9ef61105c63ae9e490bb718822b9f797d1f457c38668786e72d3716d3e70e9ef48d88f44caa70d7c480169d78fd0f17aad3747c1be7f87691d918cba7afc3ccf7e86697555de342bb53909e8685c73dedd6b1e742eb772a0a9d6e8846cd38685c53860ac4ef2a8baf36b9c90ceb622e0b85970c74abc5d24146c171ee355baa0950cdba62c99aac5ea990c8d3709725c35529c26b2fe9a5552e4b1419712d563e06e5d1f6fc26fa7992fd64612d2aa9377b24497d2f9f94574a725d96dd4271346c9c8a5d6fde7316a7ba712cf34a0365e93514de32022ee198b2c31356797da555d39e6dfbe8cbef87865fd6287a3e37317d319777bcbaa1e728f52488a7bbb04047672dd0bb09cb11dbb67a7cd62b0cccb1975214718bbf3240d8b2ecd7b)))
(br 184
(br 152
(pk 7 15 0x4715fd4943b8f6201fe4888b7aef893fff7a81692ac10dcf4bdda71048f53b71121ebbfc39d46ecd749cd445cbb292edd271a92d94076698b0a966da6ba31f16ff0f072548febbe87b7e8fa5cfa8e4b8aef59ea9c62cce753f3d3e9abad8bff0c3e6471d32dd6d3fec9)
(br 162
(pk 9 25 0x35a495551cd6eba84a9c3e215fb5e3570e976df96f8ca27baea1386cd677720ea38728e54d692053915fd193b904208faaefae7d1f085f51c6a8fbad3ecb0a7ec908c97d413b32ece1f86490d59843d915a65c3501fd6970d42769c21773b2107ee980c2ec92eb3eb582ee7c568f886f74986b0f2698874298ccb019acf385421b5510e23cb15fa32decc77fd9238cc0acbc3cf635697d55196421d956272d20998fd39136a833539d709d2632ded2e87a3e4725803fd43c6e24b7e8f99647427136820ac9a90525dda9b8c80d5b59a4c37a990d55a426473d9165919788586b236fcdb7543c50571e10559192508aa91c8b34c8b57aae96182e9ec7354d3fa97052d1d3e84d632540643c8f48df8bdf0171ae9293edfdef888672fae320f4a4dd4d435b1eb214d752915d15f2e9e5bb7c4be2c1ba49a51cd39a65cec85b30aec3c25b1669623576fa1e8b00ef70ebd8d65)
(br 166
(pk 5 23 0xc4a99f349ad92671ec25f19264c58be8d8f2e4a4df662badf896285c97cd2c98a2c37)
(br 102
(pk 8 26 0x28e58d1be8adaeea6b3ea6f66b4c8b6b91d782810571bb5a61ac283233a13197599da48e751584dc612fa55d3db1875dc2a6f1a6840412c645d761f6473378cbfa84e27de7e4bef0cfa3455dea2e1228e217b1dd952aa70809331f9f30a967e54274bb0b88b1982f9ae1a5d59b07b6230fdf759f5d70edaceb23211965e77af1d910d7b0927a88d68e7e95faec59d61da123320156c3ff3a7cee930ca659f97a6f2d07485f4f6024747f65287fae21321d45c3c6bf5e92a11)
(br 182
(pk 8 30 0x758488aeb195ee7222b01a9133a52b226b615991e8232952d3f994b5da20c3c0f227a12bdffce0dda7976754588b44f7b29dc918d045e03ba9665433e1314598b0da03936acc6605a08d5ec146b0f283542a670405313c5594c5a13908661133bce07916e19eca72595e39047eff613ee0968c948f69d6844b3ad66a08ae8bb75d30f2472a734e31b04aec2ec75da7313c5a6734e41227802677539e4924263a0303c5db048ecb3fd510883f333f824066b158449265935c9212d33b05ec42c159a1e25a91392f63fb2d4eed34e209fd1df466307e8927d15fea45851c2ed55f333e8cc122b01b059cd91fd1cce495900674e42bf4847bd26b3a8a812cea913ce2faec74e2faeec468ba022f750d74c49639124aac8745310b85946bd9)
(pk 8 37 0x61084558e8cbe32df94f54b5ee948d516ed75553923d846a25a3f65d744366635297684e10e38210a2dd7509f34eccf91e3343c0bc91c143fbe08d086ae45b3ba279ad853e5a8b75aa541e18fe35f3b10992584e52ed41591d516c22684509dc3965c929cb59a87baebbee3159ad5289e9f7b3873b27f0ea52ffbb51e8b75d61fa3174123f04feeb69fce5920a3e70ecb2bc64f639feed11d5478044965d7552ce212ca3e658c983c9142f2c98b5acc49144b1a8448e3b0d296165))))))
(br 88
(br 134
(pk 5 17 0x17af71d9f5ea279ac0f4994e3dea459ecd3735cf05284b5dab3)
(br 149
(pk 8 29 0xa3f4263b0376d538a7723ce7cc918f3e9e25176693f54f60b826217be0d6719cf75218feb3476029f65239d476461769a8a52df9f0a632495bc2657d1dc05c8e47257aceb0a4ac57a1133e8d057b76a0c0f08cb8971404848b41bf84d885988182a73a614b860a69a57e9f45508b662263b98c73da84e1375ab6432e0ae19d8283ce31db1c0f55757908a4c061323b24f6f402036211f12b47c5b0acb806c625dc924a4c8e8fa6eeb3b613d16d66aa03b3c2e130d057211f0fc327cd36a80f4c098586bb406f607bbe4f857f01807100c4c2a037b00cca3415cd07bcfa3dc53e6481efebf)
(pk 9 35 0x14f4fad74eed3947aa548a3e0b2c32fca7104c7cf238cb2e9920316f0d9a0d7456b3cb9b08eee5061414058ad1ccf99414ec0f9712e02b468bf3fcfe9a109ca8c8697e0b0201141592fe49ef0386e4fc2b964ff1a6e0b0643478ac263b6b82e3bb41216321102037f6731ef84bad5043b4303d66eb1f8a0a8d4f00f4184568d14117bc94064585c261e6cf3b00cf95b64e24cdef0d4795238542ff3bc24be4b8bbe8416c51e5acab17a548ed158e7cdd3b5d2eba9290d5e1705a35d7dc22c6a7a7d9a5391c03fddf3d7b15265eb4b8d73ee191da690848ad8877c4bec22f70d73390ded3da0c0f2a41a21bd43cc975198c7e4c38e54a51eb16326cc2abe5041f43c86933d8352934a7252c1e1c15b13591acc965c042c2519f0c5310660cc2c72d95850f59928ab45399497633fff4c463da8f21bb988998f0dd676a11599d3ec21ad77516de4e4ef5156c410a46585cf75a7db68b6e32115875ef0254f934d7794e9347c5b62d77a131cb19de56eb2a50e99dcaa0cfbfc9f07d5)))
(br 208
(br 64
(pk 9 32 0x92af2144b24a8e31ff2025be675cc2abc0a25686b08ac413cb484573c1259725ce92f064bb1557a6962260a0f31030ad5406120d97721eb17f724911b2df99d371b05ce4c786fe8e06cbb0bcf52e488a720848f185735d12627848f25bffa3084b922b8b74e79b34a762fed2aafa9bb7e470b02c84a099294f4a75512dc5a6edfcf81b72a269a8e97681e0309759eb7e05fd3fb251f4f896c15f8ab1a5a8b0aed9dfcfb880f391442c10598c2961099c95d8ee27a7c7a5afa413fa2c2e62fbbf47c631e569290beb49e950e8582407a10afd1466e9332e1e8a9f1b2429b94edf91c8b18c578bf8d9a4fa1a0d3b8a7ccef269fedf9fd928faffb26279a3edf85c75c598b12c8b43d7ba7ce4c9609822f7c2692a910b8852eb416cd0ebfafc17e9fd4eefb7e473d7b)
(br 28
(br 96
(pk 7 23 0x34a1bd7f1977cfa952e8332ec926e6b23691b2c9d24160c107ec4f25f342469a496e9a0bc5425a4b46c824ee5b2ff4d3aa96974c5a9e3462f5f6a8c9c362ec9a02421f7b2b31aa7aa40d423963b8a55441fa26bd3a4f2eb34c90b96f59a6975aed222f74be28e0ace317bbf)
(pk 9 32 0x304acf43dfa18b45ad2a2688f7b82edca5d01491e5c2bd7f44d34e152d42344711c541ffa1b0aa5338956b917d3d1925152bb33a524701213997312d97413df11d924892e470b25d7e7d25faf34673b24743e5da4b5c960aa96eb1705a2bebec82ceba3625473d2a97a6954b2697321fa31975fbbfc38c51cf513dc943c95d759a23a185c925a0a5acd069e622d2bae8065cfaf4975be269cf585c16628fd91d6b4974a9b82c8e84e1ea382d0b344d21f0f35d0948e84165cbf30749d63433293de79d6214a89e7a0b018e86d897eef9c9fc5e9e690352ed34adaea7809cf5bebb4eb8f7929e477a3a1b2fc6749e19f42b1a911c95df79c34361ac59711fe8090a9ea93d7b1e7fa2fce426e62da279f56f897adcf3b85c02f6a79a700be8b4227ad38e1fd3c7b1706c25ad75a505c2e5c7dc51c338a7b1d69a4775916ef97ed2c966834f667fe29e773d7d973aea3314769a4be91c8567797fe18c9041a7f3a8edfca952eec2097f7253f87d61b0598bfa38f483542d3d9f7fb8777c16a7b046482aae79e8b6493ea38b45b8a0c0f1d8ccba9c3ebd70c775fe26773ce5e7759dfffbf))
(br 40
(pk 8 33 0x4925deb23ece7228f23316e9d54b3244d25d1fcf0184d3e0b828ae0cb88e5d3fe692eb91a092f35d4bb05ea50f282c974e25acd698f1653d2856c5dd3b3491019cb2702b3c7d374f90bce6489a1673c854e3ce84cf54fe8b307be03c7f0ac4274159a5df59c8d25dd6bf1c9cfc566a947f7e25c2c249435e73f855a2680b4d0da7ca737e854f7b0697e622edf99d1c2a41f8ab65c16eb77c8faa4589a4b8d35837274902ea134ea448e7586ba63bf325941d9513e843611c4e51f3da5cc97a0ac4244d505df22dcf34e9f012d2fc3408f59c9eb13ad080c769e19cec7ca90ba3ea799c6d548fc3)
(br 4
(pk 8 32 0x6b8b1b29759a64aab5c0d0a87042eef96f955e9242ec4d392ffac5bc3318823a1b3d9d753e726302ef11b724155a3959a649d74ea7c0a917185a28b41b2f195797ecdc175b869224bd05d8e90aa19727c319505a37ce795f955ef585c2098dc6a44aec04232e94f64eba87e89fc1df8d3a5cfbfd1c5eeb5c331b4aa91c563e69a4f80c2e7b391da78297e369b98d1f06c4d4916f9c761896916fc170484ff54fe8b3fa3b3814495a9ae8e51fcbb4d0138fe91ba7669162ff17f3fe93b24d161f24163e0afe2693e41e782f9cecbd3ed52aa16fc2c3cbc40787a9283097245e0b44f522ebf415ec8cb0cb5d381229ac8c7284dd3b11b18d8e997013fb38d6163e3defcc5e74ba1a9)
(pk 9 30 0x53d9ca0bafcecd0bab670d7e0d10cb7ac2e4ae19ed29fa3cece360bffece167fdf879cfa37ae9e73a41733d2eb352ed82a782c3684f4a548925bf4fa9c1d5fbfa38078aff5279c7ff3b046d505055a7f42e0aceaf23058ce09f6a4a469e24afdbf29c79d26a9fa8e7d5494fc38ba1cf02126b29fad528792454fdf3869ec1713c2b0d2fcd6df80b9eaa35cf91a9fdf0c6aac89b7dd74b0d4f12226f59f7a83e3a649d64109b7e87a4d7b94e2db9e7b7a17ece163e02c159c99144f53c4b43dd3f3c340602974677f59a3c2e24e202e34278bc8b1015ee2b3d733cb6e35aeab748a6f54ecb341606d6d8b8d09f54054f1d869b9322ccf00c35d317f4ba03317a8e649177be148f647298d244b23b99e6b05835d0bfd39470afea5d32506cd0bb9e6319c8e836da2b5ee36b5d3bf9452026b125688f549d09ee6786441ae85d3eb4eeba73c89e34293d5863d948a3d6059296354954f552d0f3ee0bd05974c905fbecd1a74c891cce411fc1a55241669cb0d3e948828796b9ecd4598836aa648592a1e672d7fdf8f5bf7b65)))))
(br 80
(pk 7 24 0x3d09849cb924592b8cf61ad3057b3f4b355256700858f46ddf317f77a7ddf60afcec8ba52b616e9dc329d4f05d8b608c9921a8798e6916ef9ee5c778b93eb4a73d29f882ec5aabe9c32694f7b09a29160b02ff8e54f3af179059c892e29def4c919ea817f4268d11cb516cd0505bbff89f7a7b4b99ecd0405b38e4ceb355eb59b3dcf70e65)
(br 64
(br 120
(pk 7 22 0x250febf69e9a427b411fd1c688f5e05f6a91059719d6834488b2169c1aa5d4753ff0ac21b018081e1272d3744f2df0bb5c56e497ff5df029f92e16320223a110a9d5e5fe0814bf22d13d3729dc977dfe827afb3e5077e7f59)
(br 232
(pk 9 27 0x85de3b01b13ade86cc582260d5561121fd1c9a0bfa0d4a258ceeb60d3c62f5821b092499e5d3067d1f056482ad02e98b01745234fb499c75bb0b7912c95f65c0927c5c1311b7d05423cc446725828dd5479ff02d28b92e67088945c1bde3186fc9af5408b3aabee472d419284c255b0d9253e4d0d95391f4bbd06fde19527f26b04167f67e48125a729bb7e9f7d7589afe48aab05539a03eb41bc37f3d4594fef81a7f67a79da8c673b01c5e53a0c2423cb85817f5829f5f93e7f721215884c060786d1f29dd513cd2396d35730096c26eb00afc8b01b3953d434678f94e2fdd786559fef31df9d6f4fe141633d4bcaab7e9f3d09b1424f9de292bf80d8925697308e431a291342ee482ce55215842a047a0baadf85f8d22c1f0baa82dbf121b2dfa56c7a2e62c5d4fa48925bd60ac580be98afc5e458f92e32b68e63d3893d74058ab7c0b85d2381efa9f6da948fabb0169f159ceb1a0b0605b49920c167a53beba70d56d09821d8f238ed668b97ec8f49f0fcad885ef59)
(pk 9 33 0x2a909c1d170b43c97754a2fe8f92b39f58bd79a5d21ec9244977d6e4955d38d084f2e9f71653b9248868a965a19cc94bac2e498b7586cbba798a1e4b18be9b7eabacc5a5d7166485617240774e878dc1e98b976f30dcb4a7725d3bea7d4f325bf47c4b77f0c4b85848b3afc63c3b33bcf3254b896e486eb32ffa4e073fd4584910181e9b94eeb629ae90aa65d8675547896f2e2ea78670cbf1304deb1205efc84f3efb9a02817de364f3245a5b68bdc943dd3cbb5570c8e1afaeb5997f8219de6e1a2794ee9dc943c0b7a1acd4fac849752ce53e0786c2969b8b72495c651072f1ae6c71dba8cf792a5d70cc9751917e76030277cfa0c84b32ecb4144b04fe354717ed3d60afe72eb25e2c35136701667977bf47ccd050bab60ac5b0405de160bf595db86628e62f32a57c752d080b1592e9d0f31d32e217a1dbfa7d1f1a81e02e344f7258baea89710c55821b81e7a462387afd1d9ae488e84b5d7f415d397e193dea214adc6ad80df331b272226a27a5d1d4b973d47cef9f7db30aa12ce2317927ea13d1aea39e58d5f333bc06857b96b054f29d2e37b210cb9ebad3efee4b7eef2d15d1ed99a74272ca2c172fd83df)))
(br 104
(pk 8 18 0x1dbf8247ac508c9155c431f5bd3ac123b29d8e5c3f92205dc097fdf8582471317a0786a38f4ab899c4c2df3a9e5bee1a27ba73d7240213088ae20ace632e7909b14181efe67eb11c6f3c7f473d6fded8bd9745df8bb77cdf98bdaa02eb17a561774e69c396fe76033bbbfde627280baf2e5b3854768e0af706f73744f097599cc51c948b77d09e69c2e5a5e3fe91a632e9f65)
(pk 9 31 0x1d74f403c5d96916e1814f9d7b88c2b1a9e9f16bce7207a7faead74d65ee0ac7ae98e9d32a73452292541733821256ab61b539e78fcb89adf99a75a9f82bdcdf8a44d2fcf5520b7aea5daa23aa78bcd3844bf77c317d7cf171267c368ff78f377d5b4bacd5916bd8d388b45394fbbd6ba7b29cd616726a8fedff79ebce1ae1a382c1baeac88ac55a5691f3205d46f910882f7835d4ddfdc9252fc0b0ddedbf29fe70d22c5a7fa7aa7344b8a79bad530dc659ad21172434f72e92e14ff4fe19fea952cd593fa3b38245a28eb49fdc80c553e69ceb7f77c6c9a74fb4c72d9ceb036dbde01aa8d18bfd531128e34f7b5988c62a9e8d74d3a7c6cab2e90601b1568526b4956d2e83e0a489e782e2dd3acc17cd19250d12ce454f77c8b97074ac7672f59423ff153ffbcbf3d85d82c25d75828f9e84d2ec9))))))))
(br 20
(br 96
(br 184
(pk 9 39 0x1fc2fe9aae916c7eafb866bddb4fbaeb5c098c929b9dd6f478ac94b5fc765588ad87ea0b1d84f2cf6831da7d292c9ad5fa90cc9478a62ffa4148a98a7f0ac468e4afd3fe976c16a4ce0369a31ed88eda672153e747f6b1d60b4d3e0341848ed5e9354b0b14791e28d9ae093aff1a8f43c02b264a4d52c6a98857d31d8a30ec782e980cfca7f45baf682ba3105a63a2b979acc6022bae80cb5a4948b45d1ac9283579c97c53a3aa7fd558f161f458ba45dc48ba0487d99c88c369f6c32c305cc9c6d511b1c1029fab8b2f7df002d7fc558888b26a2a711a4acb22f5792a527b35aa4258cdf4a86c6b0dbeab6d3548a69353b6354586bd2aa350d46c1baf1343b1a8572550d659290aae2ae20662b788b2a11fa197b314bd97a12429ec334fb24b0d661b8961ac24531d0b8b6322b09e82ca5c60b22451d3cb4981695715c820bd747a8b05d29cc5aa91cb4ce163a4f0f1a9fc6ea080734229ae98e08574227a949c8fe6578aa2cc42cc93bec166a1e0b2084115dc2b33f8926a03671fecc4b091a088b353deb096aebf)
(br 88
(pk 9 32 0x19fef69ba60ba75d774198959de770ac9c492484f2c321b4cc38ed64474953741925d758cef458b0d7eef859112035861d17570482ad1d1a27f1157a51757934eb6464afe8f34f09dec664bbe1ac9c295da2797e037201874c67289ea959101ab694f79e94e577b0bf17c6812bbbe7a496b27d8aa4f492f61af22aba77418acd612d34586f6768b2e62143b8ac52415e590dfcc9c2972393941484dbc62aed618165c2e7b62563b819441449ddac6b18e5d4e310b2e4bb59e6174fe506ba9fad8293b9aed75370a2eeb78afe033b5c93f3729e520b0675d152527715b0856b0c5298e58a398d50fc53ff6215c6a9556130a38f5dc0854f41a3bbd14b35660d79b041ae85dac88eaa93e530b917d6621f955f816882f9238442e5f92aa9571ef96ba72c03f84525a1913192a5cb94e02e300ff38cf5ec164bd4abb1ac292982bb165c22fe1787aa86bebf6198afcfce278d22cc5ba766bbe19125555997e7747b082d527a3b0c1aeb042e9fca1491d2e2ec0ba0a47282aec685dec377c06c5d74bf84f6c303452cfc9675e0a1611fc9508aa9ec2bfe391757fa2fce45fd3d52473d35)
(br 118
(pk 7 21 0xa55b05256331873d648b60330e332df16d6f2575d2b6a72c8e5d309b37249df059e97f9382797c5519bbd2eb33d97e59cd14cfeeb0a754942e3cd24bf05d4bfe63ac92335a1e928a53736197e0b71a5cae5aad9cb64ff43272699c2e593d8279df9a5f2d2fd2efa41)
(br 28
(pk 9 30 0x1a4649159cb0a796b782ee6e89e24b598bf8a462ee530962e613bb6dd2011ee26b0eb9090eef4577e96bb290bb0e6731097b3f566c9124498ba594a73414295384d5bcc4fff51c2db9663373582ece360ef2ecf942ff7be66f7801c42eead7771dca662e583656796c29499de4e48f613a959529c470ad4ffea82892ff54952e9872bde9d88c16a97b0f8c63f42e1372777acd29338a66480afc1dbb54f22d8ea2269ac6c5672dc63a94bebf99c7afe45bbe67299a8fa29052f56629cb82e01008d00bfa3989041a92e2cc4ed5250e40d4892c38256844f2be9380c8e0b24bbc4626d499da624e147e916bd89435293153d911fd6a2c5ad60b835c9afbe1de334cb82eaa1a23dbd4f105c624ad2644f67f53893df4dd52360a72ef75d7640634c3755df88410d85d00d0cd6973dbd198148a0b0b9c845292399c33778ec659ad2aa3b8644c2e4fad224ce399487604493ba3c75db778eebc127e39325472b7c722cc0fdfe159707bf59a5947992ef51fcd5294b5952aafe360af60357)
(pk 9 28 0xac538d9552673cab26931747232229b2e9a705d5c5a722699c36d297709d750f61cc32915ecca08af82b34ba61cf353cb0cb417494a9c082b2405b9e1bd2ed0fd31046baaf074a9e831d8268d1b15d926b0543765e834a7059e82ba3416ae0d72c5e8ecc6e78344acc64e34d3a1ed705b9ff4f342782ed5161b586c95da68f64e4d0aeff5417406c9cd6fb291fd5d8593b38aeaa79b245042ab8b87a62cfca67717174c42954a92d04b20ae8de791745752edc5bee2f26450f172a954a8b6592574e67364fb2e82b24c3a4fe6017f7f33398c36c9c4119385ff349324b25a8b154ac60a13ca7250d76fb9e87c5d34e94fd15d3e81a9fdf3d9f41722ee2929b9a729d669495cc933afc592b657106ab082bfa52b4f6016bef3fb105fe928ec2495f4916330afbc492cafc49123fabca4fefb667f7bcd07524497ad2670ba9e6b1ae8a5269c8b09350c524f2c32202e9d0f339322594bbf98d2f4fa030945dc4e6a9f58706729598c122d24b26a69bfa0ddec212098f324fb8b80c36ae7b47)))))
(br 114
(br 160
(pk 6 17 0x31f10d9777cbf5598bd316b41bcb09c8ae95c506a4f58424a91d76d3eb3ccb0d55882af021ee9959a7e48ca81e7b)
(br 88
(pk 8 21 0x949cfe49ff8c172a462bbd0c5dc0616eb2b98cd607ca4f65a0ba79ad744103cc6e3460ac5fdd60ba492b9b988b45718905b78fe3a179e89e079e673dca9c6a1ab17f3b2d73d2a148aeee01128e04e23b21fe0858ae308ee5880853d2a0aaf2e6e94eaa7bdf386a20a602a7059715ddc2b94e97177443594aa8ac02fea294946a9dd1cb5d4a577d9213db0cf21448275c0a451d6645542235c11a24c2c6abf)
(br 184
(pk 8 24 0x3fa91b22a6ee36687e555c158776bf300b8f52174dda5c6afc596aa809478aae2f304ad0455505d504942a2ed6792435667b2bb4a46ae2cc97a622314aa54f42e4138dd6172b8898bf8a8962baea354a42e0e4a5f64565759ec2ed47b5dd4f44d4f85c828bed17aa9eb8cffd61b27a544d3dbf330e3d2bf6417457113fb1150ba2cc1576b3ca71aa52d38d3fc542582e18ffd40a4cf6111ce1768e5e8571ea91aa388b1221a14413db86aa7bdf063bb8bc222bc10980d9aaad2ae024582e95da521771858ae46eb62bf)
(pk 9 28 0x8ef4e7d524a1e12e34a42ee2fb27ca125ea2cd605cb9d94a4a54e798f554ee8785dc653e08d47162ec54a771d48f55269c95d5ae9773ede71623bce2a12cd0bf641789e3d5763d08e0accc39f28af2ecf31af5983df3acee12d749ba80445bb9e86d1c92538932e9498711de6e78d3b279afc73c57abfcac74bae2d1eb33248d540d43df2bbe4944f72535d35b8b9762f1d7cf157a55c122c2afe3d14a2798c2badbaea912a85ffc1a2ab8f3a3a91c9c146a920934e1101c55162388b494a0a2e2f8af3fb21d91aae45bbec173d4e0a6214579bf3c2ceb311a9194e0becafc13ff300468ae1a56dfca9fc1e01c214c292b471c8af584d392bcdc472b95683520a4aef224f2af5992808821a2988a9cb4fbb5e5d3a0c2b043661da70514c2c2a392b34e8bc86c94b416eb0af09a7e306c172a458a7b7a7c155ce5bae98a4aa4b7b4f2e55ef81aa72b9885afecf))))
(br 176
(pk 9 27 0x1c8a66d168129d2eb3454b3f49a4378967a38b4c74f59a42ab8b3c56962587f9cb813c52c0a1f9c81e7b032e62d966900ab6fef22e09cd613aebb8ecd206078acb3cc74ac82ef66b02dfd678ad8e7901a9cb2eb14b695a2d3246fbc3761b953c7ec263a506393b3f30b0f316499bdb057b3e47926943d6873d96581f2e741725ce96bce53815967b7f0b2c8d931eb2b8751c36d27cbcf057a66bac1ff58cc975767998b3d9a4d931473bd2e15d62e2ff9c027b4b85d34621454c59ac155cb0e0eeb1ffbc24e42a29f9a48ccd6c75970afe3afbce9fa8ebce41de6259f94fe178b3f18d9e8e6912cc9fc2ebb192f1e3cdd3bbde723f90aa51aeeb2e3659a79962581eec80cf374e773596186c6cabdd63205d4a592f98b7ae792ecd24ade1815d9e5a63f9867d6839343f7936dfd8d51a8ae1223370dc5b351fdd)
(br 134
(pk 5 16 0xe7b965ba744f59b048b2d6ebceeb0d3d77c5669ca7)
(br 166
(pk 8 31 0xc6f62872281569ec082b597e45a5d670562d6d3e0cb9f023215b9fecd23aa93e6bc402062cf0cc51cf158717891d0502b5d8b3c52b6704e1012296b386652c060b0741a5d3259aaa9b927fcf4a716d89ec6c34ffb382bfe586649686cd61253a3e839d4b7bd2130e8c4c38cb768f75173f2cf46ef418ecf66b167e263bc8b8eceea22f41e9312b310cd063b5a62cb34af99cb2432b9c8e36714cc25b62126b10d68491b63b8cd4b1906c1be377d6cb3d5b0ad69ac08dbeee27ceb2c1259e366b2d5f0e8576cb1944e60c5973fb11ec50e7fb765767dd)
(br 186
(pk 8 29 0x1c36596849dd1f7cccbed226856d68115a0432f7bcef7259ff99964bd600bcccb0941cb58711cb4f5ecf3d5069e969e79f62c310225bb26341725fda5f981fdecd22ed50a2e0d35f02c42413a4f7debf3bd070b9e9d7a6cd2fc06aaae0a01120ebbd3ea27e1d7572d7dc6eb2bcbf4465370a05260de343b5634eaeb8be5efb8be1f1ca19d483e1d21fc79296919500ff196fe2dd21a5fa4cf69a4ad6036705e28fddeab73d1e4a5aea4611556b97eb5da0c02b7ff5914dcf5df29c5b62257b1b056251359531af054cb7597d1febaee1d2961d0ae5f98bf037c3160e0a170e95571d6471997e5a670bb4a150b9905da6ed03dd51ec2830fd7e2f1d95ce464b3ca96e997)
(br 216
(pk 8 25 0x12eba75042ec41bfc64fe662c2aeb019ed2d9e0ac74e198b9711694fe145c158717ef7678a595da70bb0a5e683940fef7f5bdc614d9e1b2502794120a13de725e3ed27b35b4eb44b85b3cf4ce176cd7e78211c085eb47b4e296239d16a480748b79e23bda1e0d92eb45db351f169ac5a3602a4567b86ef673863af40a5632af15396699f041b34eeb5f95ceb314735bae9695c546582670bb1a3302e9b7ce4c9253d9eab6cd75bbcaee1845b93db34e88e2e35f5d658b33db92ddabd56d35bcd7fcb46426125947b040212e32c84cee32462b2d692a69d8853ddd0af7f1d0d2d696704996a09cb6ed5b479a4afa9534e1b01909e0f47cf58d50e43bba5769238f47e5f6ed9e23b0e0112597e6a2cd252cf8f04d52d3592e5bd654fe0f47c8f80e2a7)
(pk 9 29 0x1259bc83fa467fe77e23903c1349103c1760e747294674ba30f07316e9d66ef8dc245ecbb4773dd74b0c11e5ccf0750414d3090481628e6588e06ef92d9e3d5049a04e217751981e6b75de18a095b83b9e77477b1070b824a5933b24b3c970ec45e7ac7452c067b5a0963cb4844f65dc93d8e3158924f6cba08e82c1d0f17d8f167982f4e70d8cba47c13161ddf257e6a70ae6853d3673b8ec928f2344f1efce6586717aadae9bcb2044badfd8b92ef852d019acd381e5f9eee8120902ce72d5b34d7700e92c8ecd256eb2d34ee79ebf80d8d50ac043bd62dd2fcddf6eb9ef39c9c9aa396597e6eab99e7c0ac704b460bcabd9632772b97e7a4a07bf3696330e26b345bf5446fec12522c34bf73c06ce2bc1cb27b17602e5a296722b29c22d72fdf991e5f045ace2698766aab75fc2398f042ef11b))))))))
(br 260
(br 88
(br 134
(pk 6 18 0x517a2dbca19c9c3bd8f6c5b75d38fcae672a5e7cd0d5988e8b15ee4d6bf037c9d4e8fda69f7b5aea22f418cb1650cff)
(br 149
(pk 9 29 0xf4846570f3efbafaac28ed2ea787a56fa976682ebee14c953d66eaab52a7e13b97e131ea3aade55207cec13462d93716cee14a5db87232fd2e4753cac0234ce15292e7b25c2cf86e432b89a1afa66d232fddaaa8f793f0fd521555e4345679e3d8213d71c37add10cb9ec2b044352210b7b8f51cc932be8697e132f0f6294efcddf252353c8ef2cd5509a7e88f493aa1a47ef08828ec042c3d493197eeaf2110109aa918078c1e837f0eff4261f95c46512f534d3efb98d67baeb2fc614a8c977a793d1ea7dc95bdd697e87e5f54a9eebaaaba14ad87fd506ed233255745b7184cbc970ab3c4d0fd958eabac2a78b6cd556bbac7a882c5114f5f73ca4753d565f09b086ba8bc8d06d35541529587eee0a0f08b931310b54853e33798e99c90c8c0717ade3b0d3386eea7b1503)
(br 154
(pk 7 29 0x98c65849f6b89aca61b790dd61bd552fbb8df475ef0cbd34ea4d350c533bc6a6f75a3df41345c84c69f54232958e5ddfca8448c16031d613dafa2b39e294fbceb7bf8445bc4699951f7c318949ae69f797f019093fcf4184d851ece3c8900f515ee74d2679a93184bba7d97a2b11ff05df24ff06798f80d5c0f)
(br 114
(pk 8 23 0xd62829fa88298fc9860c14484dc64706f236b8ac47767c8c75254cde54fdce37956d94af1566753f05a25405258f36d06ed4323a880b8c242616030887e1105e26e8523fe2a65c167992e97355f44728de424c25eef8ca34b7958e4fdae7703d060b76ba8f4652f6bba9183c89f90c2c9451e4248b3d0184d8704555cc444ebfc3e128a751a2b83dae2bc5edf76816d77681e43359f9c82810880c262b05d238d7fc1710088fd4263189159ac65eb4fa8913cae7a4106ca4474211d2f0e31d49515eebb5d7f393ff6f8fc5e120b08a8a3d82ede35f0f408ac24977d49768c73cf70d06ed3b81ebf)
(pk 8 28 0x12e553e94ca0beafeef97efb8bc6415921105e37692e477a1a31a3e170e650fdafa9a7c6d73a993b8505d9d956283058446bfe152b0980c0975e2f7f558fdc370ea0b5dc586ecd23951e8d77d82f62fc283f74c47e3d729f09a0c066b03c2c78c736883f43f34f4c9ef05f8bb3ad948e322beafe1101b059c316970ed5e2ee828918bcd3359c373cddf0ea2ee9e99f04160c124d02ee83dde37450b23807fa9e233d77e2458282bd0582f7ade153679d9eb8ca89a4722c22fec50c03d7ddefcc331da7d4f629777c8b089fc2dc3e7812bd4b15f2988183fdd2fb118be79f2989348b60844162629cf3b74767643ba922e5cf94128ee783e55d432a1ea1d3d060782d2a1)))))
(br 184
(br 102
(pk 8 25 0x638a1fb905197a03866068a8c15f472b4b285e744bae0a7abacce470ec92ca929fac176cec295292a61e1a34e8f473b26c8c5ac841b33a96594d734baa30a59d952d39935c04e4b33f0fd1e76493acf83e07ee6e3c10ce3319505f9a3cb247b3c691db1f4c742919c9f67c6beb249dd5ca8b27203b872d1784da4334782bd1d756691fb47de1d7f8ea984d85f33193f2a5d391063f645e2cfca62c413641334359a4d534f8a21fe6c96ecbf057a0ac5f39c6332d0922a505d0559692399d9a1611)
(br 96
(pk 9 28 0xab0088ca3ffcc884b0e14dd575569bcd6693aaf71bebf9dc9215bf9dcbcf6545fa986b3287826a3ff09591a3be8c2388d6c31e7d10b1dd765a02ea3317455db1d146aa907e32394dfd86795f74fabc76b99efa9dcebae8f7d24918508cfc6cea14e844244d55c490ec84e5db4fbe9aca844146e64bbe54e2350371226a1aef9522b10eca9885429310bd991dc724254225b26a044d455c59255ed60d7b4f86a3601c1135c72ccaec3de8122cf6c535dd56cd482a1053a35d8c235bca290c24db4de133dbb08a30519a981b1474e660b5b05d2bb08c58ba5a6321c769552b60f847101fc4c71c8425bb392d59b062791dfccecd0b0c682370d08a7d0672ea671f8ed6657f7c259a98e698847f9fdb6462a1a88ffc3d7e1df15495cbf1503)
(pk 9 27 0x3a9ac8f12fe7f01118949bb6397f3a8f01a38489a8022a354744f75d5220663454c970e26a4b7e1aab9417161a24b59a5788eaf8203358adec7579d9ea41554b3f24670bb8f812def584b47a3ec13db10bd91d9f3048fdf0d4557e3fb3858eca51a89450d524387d5f757b87572a5f8aeb3257a1ee225142cc4155c35e3df8245e57952305a384115cd05359e72a0bfe0a15230a8a0a26d9552d66985283f570adf9ad732d4defbb0abdc62f25f3d48540c21b5d26ae0bbf699b6af053f71aa9280c26d2ab3976dfcbf622f770f71282546a0224614adf175e73ba27f646a765eacdc32d751acd06aa705ae1aab98891ef86abfebfa2d0890f6ffac5d91f871b28782a48ec33194e63d77b2b34f817b2b34f935eb34258562ff2acc8e333a8538b4ac66ba3d0dc26c3ca70cdec6efb21169c3d2353f7c29dd647ef84455d704718afe1611d250f12c4d54b11e8ac1e19c3a3d8b86b36b96a1e268505bf334eb235b3a1)))
(br 64
(br 176
(pk 8 24 0x3909cd18ea968d749699dbf05d1d1aaaf59e54e69cc51cd313c3577f255b0d907fc94f2eb51386ae32244952e99ace69d665a59239932e158d42bf929b20672e976fcc15898b0dfb202834dcdb2c8e89697555bf2395c2c0662cb83cc46a060ad30162d04499701857a0aac5e46a2af7570c4b316879692237f6cf2497024a4775aafd00cfcf58c5efc62c085689d64d2c806a8285f78967f677d23a1)
(br 166
(pk 7 19 0x3ead4b4bb2e2bf86edf828b98bf5fd5c0d91d92fef635f17f5f8946625f17fcd12e2b17f9f310afeef3a31c50cc959a4be29f54c4b7f6fd6814adfd9c5a97593f825f456322a131aa08ffcb4261203de5fb1d85452e8b)
(br 186
(pk 7 21 0xac675bfde0177ff04cb8cef64b8ea5cde1a51db8da4f687bfa9c4bd6e3e052d2afc370cd0f60b4a380ce5d2f7cfeae25af1a7a7764eb7fa0a8896af77c6811c40cef324b92cf8259a53a3e244d456c94cfd6628e3642a10ce19a523fcc75570d46b12d0d40c2207ab689ee490d5)
(pk 9 34 0x5a8ff21f8a1b992aa031908d04190d47212d4bcbb31e18c7867e544f3917252e4596a8259752c2bfd5058e596fd1f11fadc94f90a5cb48bb302ad3916921bf3599e6e2cae2bd522c0632e199d0f19bfb342a94972576aac5745ed747bca8b92fcd9a72264aaa1ea08d922cae24429ecb3df1a6957e5e449775dcdd5fdf72510c45442bb2ee18d08c55446bcce1b1634e82fe8b0dcff0f754725f923205973165fa821bb4e0cf04fb3e0aea1f2e62d69414bb6498efc0cca0f5bfad4f86e8797edf99247ef0dd80f41608d43ecc53c7c116d391c93de97436975903e88afce74d6f21e5617fa6128cfb1e4960a38f7bf44f755107d3ee49651f7784bf4a797fcc2ace33964b5823b1947c48916b335192a0bf80cc5bad3e32df8d55c75882b4af9a62fe53bbc63f52a8fb7e7f7deb72464d3a7ea988953e6766b046c950a77bf89a036692af7154fb7e6715ad5543d9))))
(br 208
(br 82
(pk 8 24 0x1b6122b7dd26ed99ea9521bc3515795e280fd13f55867d71f864aae428d5597ea9050d7646557e55fd7b6771d9acf69f4b86f3d0ae1bea4d56af027903e69be5c30694d44cdaf5587ba4c9dc66fd558c94b2a034332ebbabbcf94f69f4b95e2b867d53a9e506b6974eb9a032a689d1f5e8d8ebd212153e2968c220a161e7158e0323af088ca52d2aa672691dbf)
(br 28
(pk 8 27 0x189f42735a45e8fc5dc1fe3de09af0e91b4ae62b1307f8b58f220984a50898e38cb0babca0c0f391d9ecce75aa5250a5d9527afbd92df7dd6625c72a7344967125f5a6ab0d33e91f952b54f3e88b5aca16bef5810cbf54e10d4f0c97233d53c567233bb9f4e90414ff52fb0c32a13ac499c773b35cac05d4ef5be5b3f6a952ab6bb35def2466b0d3970c4132543282c57897e62cdfaab4181ec23b0771a97517f1ef246727b7799c6c4a5aeafbacdc306c827d771de4cb67c895538e0aa18ceb409f4b5de16249914ecaa9cf4aa9769cf0b3876fcceb472468b10d5677979d34afffaab4c36e329d6fc5d60d4bc493a52e98f0c21c452628662b45ef8898f7e8757e10e2f2de5845b316b3979cf6671503)
(br 4
(br 216
(pk 8 33 0x7de92fd3cd13eabfb10942795d9dc2968863a5a3b83c8b013ced7820bb9f12c5b096c10a2da5d2bb4f9ef2509569e7d26805a4a1ef12afc7b0f3e8d124ff55d54f42789ae496b3956cd29067bc8b254ba5a1a7a5fbd8a0fd3bd0c5b4ba12aa4a5a269cd48281216513f6109834426c952a7488b32113d49632e34f78961b1d554ba5f8fd13d667b0d3ae5d29e18497f53c5d9edc33cf52ef0597e948979a05dafca78d6091605ef0b34e0d035a75b2e7a75df382c3ceb5589e34d8cb5376975848ab8d9a08ff555bc56b9fd2081dc7e9f7fa395223e34898a7f7e0b1f)
(pk 8 41 0x22930162df33552d69e7ce106a813c9749a11bcaae0f7aa62d45bbe1fb9159d053e4a9494fcd4d74f3307f370df297e879e8fe01ad3bf34a44fcf55f4f2fca7d51def56694a5d22cbf9f2124f4e50496e2c5a74fde4aa09ea8bf35560d49444a2b92162647873fefc08a4b860b77cbf43cf5c3fd05dbbd55bf77cf59b1f1c3c4bf6086a9e723b0d0f33a917f471d765ddf5577842f44324ea8b6160faacbf25316316b524c7ac4d02cc15a4b125de4b48a1e0bb1a210459a4a0b97a79f5833e55798b5f6525105887fa382c7cef23f0dbfe7884420d5a289714824bc4f4f809c3d226913c34f3fa54e69165f864f354b86faa7a7ff9fd1cf5bf7b))
(pk 9 34 0x1effe684b9e25522b5821a7f51aa1314f15fc7f1bf429fe8bb20dd74342e948f794faa3cd554f62d33eef816f414abffce0b82413e8bfffbf1e75573c64547282d49b0c8b72682765e602b377ce7cf8ef9e6f3d069e0ad2526365aee7a7d4f7a095fa2793e49e19d77bcaae7d222d4f80a9faf1158694ebdc24c6a92508aadd6e36ec341bcb4de75cd6f7781e7202269ec6ca52974cefe8e7d3d70c29ad13dc90d29dde5a9f0554b8626a5dbb2fe4654e977cbf29d4f0d166b5e7bc5f9e6c153c345d8f2b48254d53147eb311b128c5cf53d5e3b2191a3b8607bd419f2a9179c2a27b921a5396bbd3e75a70eefe3ffa0364e7cad37166305bd77b2b33d2c307ca4704f669c6807de7d9f34c1588a8d391d9ed3e06bad67de7a484dd216fd1209a7877fa042d15fc6c143bfc665d3fa39de5391c2c3dc5ff7e310b39fd3acd3f9a3ae80f7b9ece3046f7c63260b31ef193cb4796ba944ab5c7a76f21f86b9227b13d5155e102519cb5fbe766ccebfeab28ce338b1f))))
(br 220
(br 16
(pk 9 26 0x2a424bfe6948945ddfd1e49aace2a77ebe89e66c7c676bb1dfc221adf97e54ac97cf55c7216539a7317f93558bdae5f43cd49d644924278a69c4d247120a627b9e53efc84fef9869e1a3112096b827a951d8e7fd50534e2f41b1571123d72135af4cc40de23b5506d2d359a52673cb16cd657394ba2a06ca197f92a3e77c94f4a7765824909df857b57578ae56ead30177cf9415dd66766a95e5e153da50af3c175cc4441dc42bc8ae568279f340aae164bb2b85ee4d615affc35273d8a1317845a5c64a0de2cd7fdf8aa24f4c42bf81d6f498a8f7ab5c1456a47addaa455c3b7e5fb35df3cd19d90c88f4ab5f041bf6f588e1457fe84f5cc5e4adf9254e3105bbb8d7359844c6b6c283756b9c95c3b9d1417c9ec7910351cc6aff2ab0734aa23adb5cf5a6540b155fb288d5ed263543dc42cd6c21147a0dd45e72f25395c540fe8bf41d7b1d45e80acc22ed1afac0f79cdb69b9ea947c3da90317ece2ba3c49da3b7b668cbf87bd31585ece89ee4bcefeeba954f35)
(pk 9 28 0x1de3afe61d207acde708eb23fafc9232eb3f29e8f4577dcf3ff780c690bc41b0ad225977e2bbfbd9299b3e6df0d4b8431454146854e8565d565f8f5285e8e0b66124aeb897ab3410c50bb5aeb4c2612b2294896cd0123b8ed90b08894221b02f34ef88f58e908c44977d4470bfe310b548a81fd02ff4a9f9bfc542b3b1156645c5a5d2e99225917c386e89efb92f6662c459d4c7bdc93cf0551c0ff391a5334ce49a91d7375c490b310a47df8cfc94bb02f0447314b4f003f0e62df28aa4c930fbcd53cf3f2a5d325e5f59a669d39e8b608bc89e970b37e474a52e99279b048bfba9eb3652bc22976949dc142c2ba0b5f43df70cabefed2e7d49fc6cc735c91b221b4e73cea7d2e6702fce3e549053491d16df766bdb0465a7f785659a27b2b35f583df422ad1cc4e844f2c5b0a59ac2eaf29482de29f2ca8baa524256365e71d9cb5c39a2f2a96b924d2f5d4b7df4779f77b34a98bbc2cc4caea8303c36e2ddf149cf98ede5ae729f195df7e75a9cea7246ed41b4b5ca76fc240f322a565ae77d182c36c7f82ba20afdfe77a48eef41203296fc3603573f837b2c153ca3523cf9ec273e3d56460b08b3d5))
(pk 0 0 0x0))))))
(br 216
(br 88
(pk 9 30 0xeb9522a24959e9b8ec2e830181e7b55134f467570b7f1754181e3b249eccef2725702bb3d4bf65d4f699dc243fdd33887ce213b0a6faf625e79baae33d52a9fcafe8e04f9c67570c51fe98743dea27bac13c73d0cd4471aa9e97c1013d69cf9f13e958a127ea8c5b91e7c5bf3f395db92974c90baf70975b35ba36c61ea55064944f31ba718f5d7999c8cc3916cd9717b93fd5450ab643232389aab2928ab8e785ce65dda4331bf89519524d1e68b552c175755fa8f92e05dd0217117f5d392e955b55b339e6a5527cd6971993fba9740f397d2b9a6aa149a1d61c9f4ba63ba03be8b630ee4c78cae7d4975b0516357a4a4165c8da63533bceb45d8028604e2fe54954fa524354a9ad9885c100c7674a9a78332f1a6d5015bde3b713bce9ecd63589b76d3751d9ca0c8492670ac577f4f42b3a1faf9e664b745793ea2c0bc5844061322d550cae7d1cf3c2ff0b)
(br 184
(pk 7 19 0x15c352ed989555fd1cb417239a8974d7920d7b1fdcb09ddb0c1b13c577f75195569c162bcfa3e31659e748d26782edd4d9248cb4cb8925711fd6fcb556a46b05bb40f47c56d36fcc63231f53e8aa3141248e565d5513c16eb6fd088d8e3b7182859f52e548b09b4aa803a1c51f34e0ece78b4bab78aeb7eea07a7fac4a1a26b76a44aefa8e7b1abd)
(br 208
(pk 8 30 0xeb1686bbf8694accf5821b1d39143c2ec15ec1779a4aa90b3d6cba1eaa5a2797e269c89e9e6576ef21b3524e1a5d8c5aeb64894ad479ec64d4928baa967b14702ef6e489645b34b5e74f8648216009f836294ffe031931924c9168bb0ea53496817fea40ab7acff5451abe73f8557acc0649609f9554b2543cf339112c74699a8b34a3b3874cf1f0cf542abb7e059defe1d148b4782f3c29bdb250f3f285d7347ba81e176459692b873914baf3a1aa84d241652a7892345a59e348d57ac1aaad2365e82bc4f3ff4739e2bdfa109294eb2ae37f74eb3669c889697582d2878682ab82eea966b4570b4a41a0bb7af3aa8227a043bfcab635cce9ede2b4b9d3d220b82cd208bfb3c7af395c35fd1caa039e55792acd9a8785c7e324bc86974b41752dffd)
(br 220
(pk 9 31 0x16e9c376082e97c04748b2579c359a0555b35a55f521a3a5f254a7e9522a0b33916847fe2c0b42c10d08d515c55471b662b924fa17c92a4d4fa35157a11c0aae176afa973cbf1d2f82e92fd11cd41aa495d66ce548d7ce3395e5205df8d4920ba5f1d2579f9223928d3f8c8d5bf3daa09e71694868d4f7ae8f74d2aabbb7dc9fae797e4a15110a5a4a9101fd7415fb82dfbaa89921766932289e4235eb055986d13d0f0d3d2ba532e0f7e9ab10aebaeb02d086807aa699769c7a9705aacf82968e7a7b4f95e9e0059f27669322a7a5269d13d5b0d6fcf4dfbdf786a7b8f8be3eefea4efaaad816842bfcefc70be1665e4ef7b0885f0ba78173e0597929933cbf0842e5cfe951f3ebd758290b4e05a2ca78d3a73ec3cce253521f52a782c73fcffde1ca9aff54fea7aaf59881988a9ea5dd5454f7799c6989fd16851ecf)
(pk 7 21 0x18747d0f4a52e89662c92df90aa9a8aae63b0186cfd5485c85de3d81ec21b718ed52d2f32e8e23bbc9a34e4a292e7a1afe3b01aa5bf47c4172555c8bfc12a55ceb9f3bdfc4b2504bbd732500afc852e03476fd829f6717e670d0aaba3e2085ddf4f2a409e2a975f495839a25d281a8ffd4476573d1ab059a8b)))))
(br 176
(pk 9 30 0xafec919b101697165fef53c4b7d1def33a82d2f3c24a88d52508cb57778285887482eff9e7daa975fcfac93fa386ace1f55d9ac944f7248518cb6235027bfbbc4216dfa5d23324cfe7128d5569e0afe331e543cbff31bf64a5d12df5c5ad0dc3e562860e192cd1b262dbfef3cd2679a72386e9744bb3c87ee80aafdd33a52f2350ba9e9744b325d39fdae7b0179c6b9aae69c8e23a50cd0700683b2d88c6ee01a19322552b05079ac6c9ff48bd5b7534e32d7c8e16877072376fb0b8723b394d1962af0ae7b1df286c376ffbf86339a4b4cb5563de69d13e3e70dde628e4ac10dcabcf3914ba0b197f9957a73ce4bc39f4cb3960929ad4f0dd0f74e974c917632e138ef1f5159e2bc19a4d41bee9f60e63bf217a036fa5e5714e36306ff338d0996e7808e533b49c310fe1fa8cbcbbda484f69756643c661f2f0ef3386b54f00908bcb7a75129e4b3a7fcca82c3f1278665e2033496eba72bb4a54f60a5d71625f0d0732cae7b7a694797)
(br 166
(pk 8 25 0x92429b8c953c5bdec77ca39450ff0465a302451bb344b9fe2628b0aef7fc3d8e65d9666ab85c373be7dd3b044b1968436df98b25d1f9e108a9722c330059789cffec3c39cf39e33fa7f5f992282aba5d057e55986e3959af3b8c8efac443fc2bff459ff8b47c1dfe49e783a2cbfe635cd7fcbf1d5147b0b7e1bbce9f47dc3a5cf9497c748f944ff7e35419d7ffd88862ee85fe246436ec84e2c533c1c69c4422bd)
(br 186
(pk 9 27 0x841b26a1e2bac39967e54b98b327f32512f3c4b09c30fd68f9d4b32f341ab43365d2f0e73d0f47c358262c371871089a35c3a3ff9907cd6320e7e7decd73c5c1a09becf61c6a898b0ba2788279b9e8f7caf3a3ee1cb749fd5c6a3ffe6c112d3e6590d50c4cb26aab04c5f3c6af49701c8d0f15725d742e3e54acd2d5573ccb056739fe72aab8c39d4b2d20e9bc655ef95cf2b86fbc37861d3b3b12583aa96eb3d2b961b04373d9e6e78d57e0d1d975679b2799a70d92692a7cc5801b3bb6079b270cd38cb04f333cb813c4d4ff4e0dfcc5a3bc39d6c93879a338f3971719b45fc2ed2320262fe5f88bf33183b87ef2898cbf3c170d2fdc979d54b56c5d82ab967834f373c56979c363a94a7cee84092a32d2578f9de839098ad65817c4844d2b9ca3e673d9dffd1c01b395cc944f47ea84fe3c32120fde7b7a33)
(pk 8 33 0x75a5c2bf30dce452ea1edf8826590cce471a8677ca1799c951f0b8aefe3f08852fdf288f2fbbc3867fcc687f7ca943744f7246cb7508165d0f7e73e377f33244b2fccb7b17e0af0ff9b867bf2624770d192edd61cfb45de6e9f9e0bd047fcd5e8b1abc8fcf33244bb3c7de1dc92bbbdbf0dda4f46ae1987e9ce1916b4ef1de240f197e6af2fa89198b1b3c3a27b92dd34e51fa5aeb213746a7cf6a988e4e1c08adc60f86aa9dc1bc4851c42c38f959c373242ec2c1c3fb1396174e26a398d17d724416bb7e8f95d13d2e352fc977a3653fc38696f3d9a3c8b4c9143ccfd5e74f3da8f778448c75163e63548e7db3c1511927b8387694fca60afc0d11f5f9e4ccf37f9526ab5117accc5929f941f30edd22cc97acd43cc78633))))))))))))))
(br 84
(br 196
(br 134
(br 168
(pk 8 34 0x69abf6121966edb4b21cfb6db1d95065a09676e336cfc95a4496b271e56169975fb1c56038bda591c2e0f9ddc706099b9f7930496c4a042bbb4ee26de4307f86ac297d71e25d6a2ced8eebc975f1dd07445997f4e9857fb17b8c5b55b4d6e8c491185eb77d92aac86933b5caed85f842fa2794875cd3757cbf90c2ed9948ebf219697d07da2da89169769ae62b55928251bcb3bf827130957881906617691cca259dc7e97234df0de025f51b7636a31fb5733964359b8c568325578ede457b3a36979c4cf279c2fe0f)
(br 174
(pk 7 31 0x2302f1e2b676b95fd3dd734dd5e5f03d87c835191e52c46572e05e5cc7a71ec754d26092f21bee479f82edb61985c945b2a7e556461cdbf47cf3a6dcce23d320c8d7c0447d04adfc759470ea0fd928e91b17920c0f15e9a2611334b0339e1a31f9345a624f7de40f79d72a644971d9959601288971b09a5e994fd609a3c56670911d17b)
(br 182
(pk 9 33 0x5a95d8e1bc641979651da0c8b2dfcab6c73cc368fcbc532bae6e3973cabd2906db0af2e19ae6e339876c6615f2dceb109cd80fd30afa6a98c8fc0c57bb4f2b322799b6c9d6e298e6c4bf251f978eaac26f2ce25edc0f61192b84cce125601768ce26f67702fa9a6f56d8ea45f749adcb236f1363f19573992ec624b983cdb57b8bd939cb56c52c735bf592ecb308eca65b832dbcd9cb5cdb6b4b2bc1da8657c57696ce19d33b8651f397c2320397caec73b99fc8bf1cc0f133cbd8e95e57338ca6c24ee06c44bade76a789a6775a6e13019dcbed33d8cb12bfb25cf2e369acc7e438a61df906f9cc6bb26cccb84d67da53bcec725faced9b9e73221df6cbc04c6b7b6d249b6db83bed0b8cb32253b1c275b5cda59e40c5601079dcf7a4fb12457194cb38a639bac378086d5cc06d21312ab1f87777d953dc3685c331fb4d17f68278d6a0cbb60cb63bf932d88e81e06a4e2d80ae5251060d3dce589328bb5b8a6398fd562b71bcb169973dd10acfb3ecae5f89b39c76e2fcecb5ed0b63b1fb2877035ae215ccb1d23afed06b32f04c5103418b6ce3b318c997c9565f7dbb607b1c3306a22f632e26edda584bda3)
(pk 9 30 0x1361232d33b1597c745392c5aec1c7857a4364d3a3907562e60ffdadcbeed85fcd83c2fef8f985f2f9bc241d59f67e19cb80f1d9f7125b10629d2c5fbb93683e784183c74bc64058b4b0cd1e3fb52dc4c12ce5a83b5f9d01628f2d66c64ee2fc4936c60625c049b4be1248cbf3718ce5ed2c5b793bc19362b079960362131d3be71afccee78ad3dd736219a5ccb6b4406521e0d2cd8fddafec72f0bc0cb732a32bfadcf1900f4c46ee238f098659c2f33918b6775bc8e0780dd6d31973ddfd2309dcdf029339fb4d7373c06ddbee2b0cd8e2d92f9b515225f4dd7eed0198d6ee4b9eb9b4c275e7703caf4632eb79c493665fba78eea7bce1d894df5caef916e7aac36d3b7dbc84afde722c65febdda2fe8996f6578eda607936090263cbfbe7725e892e799dda664bfbcafc39476b983cff2b2c831be269469117ece94c3a59a7ac26033bef645a6f8b8b54a32121ee2d9e70bb4ca97758263d829be1722c5f6657))))
(br 135
(br 166
(br 137
(pk 8 23 0x49bed8eab5b2771f8bc13442fe31bb56e780e3f0f98c5305e0e460dbeebe19817b398c6cbc885f457dbab229ee89e29852e39f05e3671d1d30529f09b722792ee938cf048e5fdd04179489665b9ef3ad0ed63e98bbb6b72f72f944bc7307ddc29b1c5e9f2bb04961076d0fcc7ab2b23fa0d4b1b158525954c730cc738b8e7d37184b0f88b0398c5f027dd5bcc0200b965f4deaba9363fdb6d16d7317ab63fef)
(br 155
(pk 5 15 0x1bc2e36d342614ade9b0da59ed2d77926f98a6462f)
(br 169
(pk 8 28 0x41c521bcbe93c5e0de8391dcf4ccc9c245fcd32b9e13018d8352c6d664b3726eb4091c737b0d9a23e4e1359c77209963cb2e2389841fa76e6c133dc73dcd7b8eecaefa22e744edf3f4d27c26893bb74e70a45ee792fa55c20973ef632892636e1dcf0de0dad6086d00e9ba4f1d27b4b77b4b985dda839cb2b98e12365a9bdbc0914ede27d27a54b07d66ed099e5808a673db91fbc0976f3d361b8a4aefa9717a0e5a4b80c4114ce66bc891ddb31b99e2b7d2df092b853376d8a20632b74e7105a4564dddc734bdccb7fb96fb6d5ee1cf6e0423b76df4d00c4cf14d5f06f2fab00eab17957cf76c942f7397c738e5a4f64e952da5ade5f59aaf7818eeb4b99cfb72df253cae1c41a200ddcf2cc639fd00d5c6717b1c6c6589837a7cacc7839d16ff14d1d77a3)
(pk 8 28 0x3ad24dc259d44abd319cfc5e09ed93769b2d6f2f91c5b34d7e2b7f16e2f3a9f23511cc07173179d66623ff0bd871b0c6d1584b9c5763cb8ed4721caeb5d1cc79980da4c61bcb4ce1797cc6d2aa534379f32dd34fbf8ac25371b7d26e63dcc36b8d55f4b773ade1d39a5c07092add768c3a360d9787ebe0eafa9aff938d356aa0fbbcee5cc0ca6bf9fd7ddb05cdb6e83e739551bb669fe61e3e6ebfadd457eb79f71ca2d2a9867c9c0d8ecd39c872a694ee8af54b5fc6e4c1d2ad6d17f76cdbe78d3288d94d288da592d16c7eb5d8ebb1724d6a6dbac395673b6c03ef375cf1fa89696f56239b2efdaab7dc94be30f44f2aa8b6b9b8dbba6ed98ccab22132d00edcedef26f18cfe7cb77713eca73f4c6c8e9b9d0e7ab2b06f39ff81))))
(br 131
(pk 2 1 0x7e9f)
(br 161
(pk 7 25 0x771aaf2190ee1a0eb32d319e5965f31da0a44829771afcc0ed31bb1fab00c667f2d8ca32d541dba597ddccef5be3c8386b9c1b3600ce7095b8cbf63573252d4dd1775cd5e19a6f2d1d4dad5f5a64ccc6796db48710f56e316d532c8fd1e7d8bd5376c534df4f92b4c8721b74f29337d2cb9cac31c1df544b27ddd77bec5)
(br 159
(pk 4 6 0x8fa235da83a3e5add)
(br 152
(pk 5 15 0x288bb043715995cf59956941b7d59af5ba3c1b2f7f0d)
(br 178
(pk 6 20 0x699d72a7dc94f779d1384d2e59003338e6148a6aba3f6247e5a73af7318acdb1797b8ac1f57b4d6efa038fc5)
(br 155
(pk 5 23 0xdd14dc35996abfb56f44e7cc8b01c63acb9d6a02012b31a5c8e1355fb1785)
(pk 9 36 0x55014bb8ee4f75a94b9fde03fda0eeda4dc7da2b20e3625fc745b1f8ab09fb7f690d97956f2c97d30571785c4a5c5679647edda6fe3fc773d66ef76dce7d8db7ece597d5373c5b21aac363f5a59a203998ee71b70c4155a5c17774dd3dc5312052970cf5042ecd86ab6daef654736da42632a886edd7b836c7f65eeb41b3a6e958b74cf2dc63f0ca36167546dbb5bf275eed251b72dcad2edd1f978d01bd1fb12b5d98759136dba9bc52722d3773c7e19b48a6adb290d6f1d7f699969f2d28cb9460eb716cd3738ac0817fb12245b8c730d54d27866af21c124f8bad76b769376cfb0da7e8aac12bdd7c2bd30aed40d9fdb9f629ab6b573d56b715b747ed3fa3ed56245643ab6e307c86b76ea7d94652f1f6c7121980e0f90df756c5e3f6ef78a164fb398b21deb3f6cadd4df1ccb1da73838662483a5c86e7acd567d644596e9ceb79dc05070d8184c13c606d3ff6dd70c8619aaa0e1320824db55e999d6a3a16448345c5b21916e30cd44e734d073a13048ebb46d3edd15c5af04ad0fb55b99eebb0defb97cb44e3a7d375a8eb8dfcce137780ef76925d55b6ac8b8c333ee0e13691d33801fd89ef6312e25565773))))))))
(br 137
(br 131
(pk 5 23 0x57b76b707d68e8b536a6e64b1c9990dc67749beedd04c1c5e097b2f80564a29fef23)
(br 127
(br 149
(pk 7 26 0x5b216c95b2edfd69a6706f4dd4e739fb6817c602d68170c072666387c05d176ca9e3bab775602e88567eddd3c2b3b5ce0faf70dbbfba6d90e75933b46abc7698f5605c6db473d14f71bb73aad4f3330b07cb79f8e7798e74380e198a6bdc0a4534df3395b8e7c5b3dc1cea1b515f00baad4365f3397bfd2198c7643a5)
(br 179
(pk 7 25 0x79770d848585ca99921c0ba7af3332d442f931a4ff9b9eeaaf7db741bd063f77c8763b9eaf17bca667d8d11bcf589fea2f218b71df986d5ea2b22c9183616f302c1bfec0b170dbb665a8a50bdf5a64bcf7b528a9ee7813df05ac90e5a2f087a236250be890ee7b86c39b6591ea79e5c7799631ceebb74181)
(br 161
(pk 7 31 0x27bc1927df0926663d3cd270f7fb768a9fdd137452199ba07093ddc726d26603bad2e9e6fbfd70cb4c7218de511a26d65817b6ba97bd5926943ed53c70b0f8870712b1c35da4cc8619b6c4307ddf0dee1964342936ddea283b6d9bc1a9bfc815f5bb7a9393363b74c79bc1f3ef53f31df4bc63e3)
(pk 9 25 0x25e7c25a586cdded5589b565d605a19f664b7f239c248771b4d37218162b2c90c1f77d56056e65bac679f02e7b8e715965560fbb53ddd61980e9ff39ee0e0141e9e3aaac090f760825e930a686f2e185dcf77c875785ff6f3bafe8b36a2c9416ef576bec188705a53ed5ff636bee7d8b866ab6e92a6f21d533ecbc73e9a7b00dbb8c5a0707cc61b193ebce0bb392882fb75b04f9ba927b1848365316a1dc69bfc9f60118c73ed21de4073330dad5586d814f776f80e43f5129973b06c66b73ede676bdc1c68564a0b3b7c5c0e629be95b4fac17f632d6c4380e170f81f9bd645c63edf30b5f30b168b9f6cab70ccb2ed023ed6e38b5bf5a8872b843b0e24fb395138ae761be2b672e6e704883b69ed93be8d9f63969f7df6f87ff56e73bc8effb0232012cf6d5eab19d0e06dcf07137f1e4dc6860d882b77576de721d8e5e36d15ef7eb71876575a81179955e32c77690cb283c1d1))))
(br 151
(pk 8 27 0x54c0e5f76a6e63a1fe9368d498a207893aac6978fb44be670b133ef7185612fb21d062db8e7ca2763ee8f3c4a2f85813b64afbaa6dda0c3301d8eeb03ddab5179f6369e02c4bb5ecf3c33b6a28676c5fba1c3024326d04bb66fa7b80e0b57a4f3daf82f8157078963b15ac8c72b2cb6c5aec481e1b55353c1f49b9e4a65048590e794ce9f4190cf619bc8fd44571e23d56043354d266dabc347ef22cfdb181707)
(br 155
(pk 9 31 0x10e767c034402db6095dbaeda4d5615aca6f13eb5daede3b766716c7312e05daa2017cc4807e5d6f090b76d26ab2ca7c07078b3f701ebe096507595b1ad3281624ae436e97c9981e7e01e94f30bb1c6759b528944497cca674f92573498ffbc39d2e79f50b4e70219169aefbbdc3768b6a678e6e32b8fc7486ddaf1de1df1ade9bd3eb50788239b276edd667579947e5e0cb756e90c430b2b0fd9dd7694bbd6a30e763f23b99d6af676b1c24dd39892caa7928b6021cc2f5ac725af0a62c8916c946f8c3a318e037b994662d7690c3e6c5816fcce29a6ba9bc398df04bb8e7e3124b671cf892ddf6c4b26fa2133ad9de03c2ecce571d84816fca73ccd261be339cc920139fda258a6df99c3686f9cbb78a72db0e04904ce45d3b650f337b0b0762e3984918087f8eafef8730e85b188639836d114d6c9e61fd4c25db5abbe21a8a56e87ff708745ccdc306f43a4d56af01eb24656361cec65721b74b29bca6bee756501cebc7512383)
(br 99
(pk 8 25 0x17fed4f7ddbb0daef90e1a4ae355bb43321adc7420817e702e5619968d3cca761c1af98f985b8c499619fed73eb15e56862db71f312ad0780f1ce1674bdcfb4df4f5cddb21d5336d567330d57f78ccca7fdaf95621d2da80b125aca02c6d299e6d90eea795da19e3856b344fb32c18a6fd82ddf75abdd6a62d078fb4a8716a18ce43abce85eaefbaac250b0dafbaa67cfb655b6ca38e5941b05bb5ee633b1d57ddbba0bc25f376aac74cb30eeb70cdb1e56fc86e1ba90e3a6db1d56fb967ec3a3b2bdab05bb4196b74c707)
(pk 9 33 0x2181042e5de7f694a5d0d0f9fdf585dbf1cda6104e876dc0cc531910827e575787f8e63f9c432668db6fd2ac43b96af2a6db6d41f0798e973b17be392a6f54cf2d93add138d88626fb294c360fadc87639f68db6b4d6ace2a64bf706034729fb9e19e6dfd9f50e2506ea6be0bacbc88d460e2faa6795f71d936bc868635f0daedf2c869cae8bee3b26ff253b96510f953af2665103cbe533ea311619a1ca25f038fba2f23f3e8cd37e3835f5de23e197c0f2cabf58530a61535f1fa4f26cfb048c33c1f55bee8388f1fedf4f2866dd858be5949edd80efa0bdd572c98cc3b0526e7994322bdd6442e6d86653431af9e501cdbf25ee530be7ee5a0c65d4c2caffdd56349df556461631cfe9e0b97e6f2a65f7e61bdf74dfba2c8afbe8e6ab49a9eddaf06c1fb4fb76a9e1b3ed65ba2cb29d69b4fa1643f6c492e20d6442e510b2bf689778cb6a89c43eb033433a21cdf8c5f25c3285fb448d8e9b689d06b51ccb62f))))))
(br 178
(pk 5 25 0x53016969b8eadd6f4de977c36b65063b7d57afc06121347b09ce1aa22f)
(br 131
(br 114
(pk 8 35 0x2271d05213339677765f7dd07eadd50425db4d94cf07edcc9126beb22d208e5b9973b78e6650ee9844e3bd53773498dcb3a23cc4141eac66d11a275cedda7c60eacedcbd5b076dc374d9955b6e96429512f9f9a6dda4d5689c37322d2cf90f3b9ff089e0e748e3985e2ed2cc129837be439953e698904f3cb7a2ada6dc63269f90bce53aac8372be274d95c26d265191caf28c5bbc8db308cac6774d3fef6792e68dfe5ceb44e5bfa8af1ff5aacdd4759936956b4c6aa55b36db8afb76daab07cbcfb91adf3632c148afa8a6ada6cbeb9882631231a4f1f85c69b7eb5907556c6728b4e632652be5c59f384752b43)
(pk 9 36 0x1d9190f483bdd0077526579defb272f7b3779e5f1cd7319b74d663e6398d07ccbe74f2df747d5c72bd9601ab0ecc98cbf23bad2e0dd2592d5a51958043b1ea27e15ff34cefe463479ddec373c2bea936e9188c775e6959327a2fe75aab41dc365a53f565ab983e2d9d27c04edd6564747de4c70715e560cf65a6eeb1ccf2d1f2d7925d647e261d48c7666d1ce7c35d6d32b41c26d2c8efe632fd1f32de6de34f4f7877361d5155b860facdde193badcf59b74ec3b5bbb0d6384ea82b65c13757e1d0fd5fde5fb75c315a0e1bfa82e5653b2fc274564eabe34d75f579c7ced41f41f08abbd58c652386e0dc76e197dd587bcb2a29b8bd180596076ad5ee3839dcab06d7af81f3a9d3f1dca65a97a82ef73c55c1d6641fa98dc6e7afcea57d5650ee77be2fd100acbd9f754c2fd1dba3f55b7ec1013b328e66314c7b32a34dcc355d65b365a9cb2d43e30d36c3a4af4dcb9de65ffb70691c797cd825bb283d8dc046af9556b767dcffa8cab22d8f0acef2e2cfaaab4b6daad8acee8f61eb00d58060e2fd1173ef5f9379b1d65cca4ccaead8ac72837f93258e7b1786e8c6559973eb3da6e02b76ee94f89))
(pk 8 36 0x13182c296991dd4b439d64098753d666430e05370b64fa4976502cbf6daa936368306d182b71a370ce32f8accb9ff41cdcee799cdb32a5e7c39ce7cba6d8fa47369a4df58bf4f11cfa0d6f2dfb17ed32371be9683c052bf4f96a6c2c8decdd8b62b73cbf7df6c0dd81ab5bdce07b8cbf0b553a38e6ebc0bb70e9181e73a6cbc3a1cbf63246b7abd545fdffc76c2030984a0e8f510d))))))
(br 212
(br 152
(pk 9 43 0xce3b0cc2e3d8a6e7a8bb426d21711d9c67127e1ec46cc0ee9eb7b94860fb1cbe933d266da4f0dc2eb3333d56ead31d41b29678f74b9a86a65f206697352cb8693da5d6ed41bbc3759bd03f3530c575c385da5db86ef85d67f673b4b6e9282cd297063b9d2eef01dd6edf0dba69b933558e9da36431a92b5cf60790e831175a79a7ec298dd39e4fb475de2a72e53be5fdb275b8ac9777239a594be0786eb785ff60be81b12603dd21cdb098fd560d8ce2ed71fe903fde4702f5b9700e9606f75e9bb8fda32d12f86df69ba5f43a886cc38e7b2249159a63701c036512cab01bd0ce07de63bbe6e743aed053ba3f250dda6c11b2768b92744bff471aa603c9baeddb0da6db4b37449a75c222b252fc7807f85ad536ebc4d70cf2643b1c71cf9baec873b81f034de5346bb54cc5cf266da4fed0b6098f0cc77626d0189679a1fa6b5d94d76ff6adecd07d8e43b05bb54d2797fee36d2989d31498987d31d27cc03438588787adca6807eec101da59337584ce7176bb86dd3f1285c1f6923d16121bb607a0d56fb7508a6de5df3dad476470717c5f7d3f54df730406dc86e307d2786eb377d1ea21f8ed44f66d4f3b883db9d20edd93692c91bf95)
(br 160
(br 137
(br 166
(pk 7 25 0x2b255ee9b8a61bd3794d11cfcc7fb2354df7c5d4f556dd9bb84fb0665954c9527837bb30ee3c3db04b739916b746eb9dd4f43354cce5a9f49fae847de1193b3b60f510edd5b9c531d80e4da639f933753d211cdf716c0f5b9d)
(pk 9 35 0x2195953c20be22102191767a15c198774430781b0daea679767aa2c4dd0257121df583584b2dd54c7ec70d88e8c6678fd842216e95a388ec623f59653dcaea70dd8baed99dc607b5c651c124342597b07e63b5d06c5f6adc0f7e63b611583633561744e558133bac331cec28621fd9ae870355373887ae43e23ef0f510bdc1374376a0c65c1f21f05d635ba93dbb76cdb3b6c45d6a63eb98a9c0f1353dd6843c407696591bb885cf301f1d93bbe62ed1a0adce6473b19aeada14de973335aec8b77c5617011164759dd21da58904f6c1f87fdb73e11ae73eec19820f30f90e73f4b9658a306c0f010ae362f4469636ce63d6510ae3243dd3f7b037baf41bd4756b9f86d21c1b6890c2312f609831671fb188b86aa64589a61d3776c75b18a61b0a70a0d488829487ea7309d8259cf607a7bad30c2aee0b4b3b8a6ed75af70cf0b5c2ed6a42b73381e3d9d9d0c6256a672a231fa89b632d74de7a94317d88f08fd68a62098b01cb22333398de44ae76c6c0f310b98eea13b5bafb3b821dab0acc96a54f3513d49e59259f))
(br 131
(pk 9 35 0x2a633e0a4cc1462a8d0eed74bb71337dd41eaab75e0b35df3cdc36ecf285c3bc60fade0d75d2933be64b3306a3423d9859c4b107eeb23c1131d51fe9d69b9331df238d843b931a172ba27ba3c9e0cef31a13558553b15ae6f2d2dc685ed6a317f51f70dbb498dc69174d97c03d6888b793a8f2357e5d8ae9998be7526e1bbe93cedd16ede9f5548d64753861a670276f20f97c8d8467128f965884df526b55a1bb0264b0a27316199b7568fae61bb179239f0f2ce17194d84d6f7d3abd719683e7705d9eced26790ecf4999fa11a93c268dd5903aa643b8601fb642e33b83e5aefa4f18fd5db0da2e93195f036f536c1f0cd378cbbe93d267ae31deec594997c1f3a9584d104cf8772e676b4f36109ace7d9f23a898b47c1bd4eadd66866c170ded18e5b8d1f16cdcf3a3e173d8107d8443a4071095ade5f098ebd2fe8b67d8a4f3cbe866e1bbe93c769f7a74c3)
(pk 8 42 0xcc17d7037f6932f852053f51c046df18db9bb4cb4ce0be39e50de299331590e35d9871fa6d21f6a59ce9bdf77cb66a6cbea9808672e4a160ddba5b826994d1a31f07864b92ff676fae6ee8cfb430dbc17d9f34dc8e93da586e590d8669b2d0b9eeec254d90e46670b2f90c7ee1a4cb42edd85634e8f4b60ebb231bb8d0f0b186038a4ea9a6f29a93da6c79316c33252121c7555367a21d7dbb2c8690e8e2c23207baa0d56f23b)))
(br 168
(br 166
(pk 9 30 0x6ef7665138a611fe1b54d27ade4aedb8c5f1ffa85ffe055307d6fd2111f81f56f22d8ed6eed2363bbcf42406c28f2a60f70ce4a4b1ffd85c378944e932d9193249b4f4ee3ccc7e69384cd2693ddbe64891f92fda275f5b8be0f0a604fdafb762daddc73e0de49efb80ee79f32155f6d2617135bb44ef23631adc0f9b837da7dc93f08b6dda6e2b46750976becfb3f49e93236bad06c3ca36ad3b805871598cca2d0132bee9b42b9f17cb40f1fbf31d8ad8e841b9309b5cfcf0b58759114cd27dd041ed8f9e381fda0568d27893be7de857378f14db098b679e89c148fbe7a38e75716c1bdfea8bf27ca443a4e5d1ceb65e606f4bc7156e769bf8522db1d28caab6b836fcd57cf2354c5b25830d0e7dbff3c73a666be3aa60f96bb152c6597437ba0de1b7f6b9fca62e167db892faa8b63f2df4f796e14dfb0a5af56022d86d9c6e85cd2714cae5ffb14ef2b6fb775ccfb1fb5c6c9cfefb70968e76c6c01ab673bf1c5b3ec7853ecfb3f096fbdd5573f680412471b11edc64f6e3797c87257f232ae98ed5b84c9437f602ce2d9ef9c5b80fbd261b718b69bd1eb71)
(br 226
(pk 9 32 0x17cd476e1bbee7a6f779e9183546e1b9eef8fc2fe545db39da5b740db74fdd5938698c513f54d26b41b465b82e256be417133cfb1da31f7cdb6e9f9e918923bf30de6e997a8365b06f8c9ef6a07af87aa22b759b663121a8349918e6fcde508e785cf2a6f54fa86f77c8eb54b8ac08a0a2f7fed2ea082ee9dbdee31ccfce703c1f21b4c7683755a9686c06fad21379d70bed7215a99d6e133c06130de5bf60946232b638b6e30db4d44e7c417f86afe76b6c4422c8dfc365a2d8fd8ea388bb0f717f1ad504b2fade3c8bb4293b9ed27b8617fe2daa6f2c27a6d86a881b5cf0969986f16dda738901d26c9cdb418acce9f218ec7195d7c37b8626a5c5f477907ebe4cd3777c075df693158e5b38afde43052f5cecdb21f3e841581079f76a76bd98ec27b4f90d6a078adaf4453f8bb2362643b31ded85f76ba4cd77a0f86851ef91ef49c3460af23b0fd6beb486a6ec5941eeea355512f993a8be67f95)
(br 236
(br 76
(pk 7 24 0xc463b4c7f8b6c175eee7928db63231281c328dda9f6ae75d9ebb56ea2b5022b9da2e64e797d6a5bae2f90ddb0f70d9f68cc59f67e03b76e9d0f36dcf422844c6a8b850dd27b8d6ab7994f603be9a5dd061b7d96918b6ed92aaadd8ff37e1f886a84bc82682e7ba7b95c327f9221d3392e7fd2a92cb951c43138533f37ce63fe679de95)
(pk 9 22 0xdb631ec2975bf6ecbef2a25779c6aef374e1a50af34aef3bbd55445b411ae382eb81b45052b31b5cf61b84dfc6a077d310afe63bb7e5de21b1d5c175cc743896acc4449f00f415a0a3577b86db16b17f76eea331d4166ab63b3cc377e60f82dca7d75fe93c0ff9232a05258f21c6a1dd138f5cfb5f08451a9c78b6c350f86a22084ec922b75b4c7b877f9bbc36e33bb86a0ad5f4e7aa559ecf51ea273843c6022bec22aac4c81f7f795517ddd728acdd3b1951692a8e31cd62148d0f3221d1317f113f81cc528d4461b8c87b92829664979e7abe9ffccfe07b8b9a4a52a7cc496ef05799e8378798a1c7f0ad733cfb94251dd04fc77bfbca4f238fc7772ba773fb67f5056837254ba8bc844fb14573575d4fbb63f3a967a5adb31ca8320bf6f25a62c070fca83e4a1105c4dbb945c15fe7a8f47cae12c2a8710f2937817d8045dda46c449e590c433caf677cf9f67974ccd975aadc1b46cb45dd65))
(br 246
(br 86
(pk 7 16 0x17c6dda2e2925ae037dbf91e356bf93ec356225c60bbadb1b6fec43e1a8880fe2efb8c1a2203828d64f6e82ff4651311a896bd57b70d1eef79510d3d3fd9e00af90c500fd9fdae1f08aab13219214dd54697be4f27789d8bf95)
(pk 9 31 0xdfb0197df5a41486650f07c22fe75dc4164f3c950ec68abc86ca9cd3bea52572499287d053e42e2de8a59fc961579916e78e7b39e60f916ef84467c455c5e6dca17c56282fd8ec7d8bae1bc8b7d6907c220bfc6b856efed279ea8e279017f2bf98798ac4ef953f04b1a7f3bf171a89ffc9de1a6722c37bcbecc9df7de13f889fc3e77e1e7f723f9879e6aac379e09e49efcc7e6d9a86a0114cd93c17bc55cf22d687d97c501cdb3dadcb5f5a4061b28f94783e3f088d49b9504713129772b7e2e1e98d2e9321a6e2b4cf29b6b55b83e3b4f86cd7fb4191be80da4ce1111647887741845db01eaff828768dfcaee8dd98cf997c72a27288da9b8a76b6df99164dff74180c2602fad2048a9bcc885f5a4365351ef3ae0f81714db5b8ec175c86831fb76ed82b5dbb3dadc363b73de80da426ed4780ff60d0ce121c14fc8b6bbeb484c16883e5febb08aa9bb31b9e5f0bfc13885ffe7f9f691f9fedc24f40fbffd62574b))
(pk 8 33 0xc497fe2f8c8a62163c168829f78b6c0f7c4fb14f63455ff0bf223edd760389a52c6c14ecef9f1afe64feb97c4b77c8763baed45d4c8297ddb73c35d50c3c8c1bb417cadc06d2fa5a192f9cb5b80da5f5f6120706451db080da5f5f71e09478d83e11252ac2bb7fd88d435d9ffbe4a0d50f1c679f1f377d6a4f18a577a6f44f1a9e652c4307d8e974c91692f5c15fc060722c0f7146b9a0ac41f1afe6ea8cc225c46a9f6ddca137f29fb942ed35b8ace5b8c7bf4b9afbfb12a25044d3f65f76beec74632ea1b4196bbef2038ece67ff27c7b0176dc603a6f2d12b70d8a0480a7d6e1b14224a2e4dc6404f58adcae9611e2fb30951da0cb53e3bb5ff81337cdebab9e936385c4d23fb71bb53721b141968aad4f61b5b864ec5dd)))))
(br 184
(br 137
(br 166
(pk 7 18 0x11eb45a693fd8f69f6b8c4a045a03d446842d4756498b899fd85b2fb7d03d2646e7ea49d4d1ebe93a9bee9bd5b2577b270bb8c05d4bf6e21014f93f1e267f6ed12de9da266fb9f3b97da6398b60790adce9f7ae0287908901d26d352efa5ef373d0de218f14f73af96c94c65186c229a4fb5939923c5a8ddb6bb8cbe4dff632f79f64a071)
(pk 9 33 0x3303ba1fd976d34a7419ce9f70e8cfa1a2a7da09c721cf983466a7a3256398c8746e1c4d1ca39928efe3d4c567cc6c13bb06676433f07d039b6a9999f69cccc71489a0f953395378ac87463b30c3fed83d29a77039f32555d21cc78f3f22d56be17dc59f9f34cc3f47a4fa9f6d4e1c573727ce88c537b435698e1a0494bbd8e8fc42e49b1718e96933218e68303d534de023b7df5ca99537553ce73daf8271c17794947e49e433334de6d90e172fc9984e6d71f323c47a37f6063c7a998fae4da2b3e619b9e5a01daea9b8c57dbe7e1871dc62b3f57619166938cf31d1e728edfed07c9b51e30c72b6dbb3b46bf30bbb63a9b91f3788daebe2a67f563b2664dfa80e0829cfc8b06f1a020fdf37dc8b71e99b601cae9beadc3837a51f57f09538307e43be7f654d647bd4f03509d9f62b437a217d07b042ec75a9ece76b991e95))
(br 135
(pk 9 32 0x395cce1760a3fedae498fbed54ddbe798d3714d6c853b31dfbc3cad271cce756fbdc6b64f2d1fb738ddc73f6bf86e7c5f76e98effb14825fcdb4a5679daeece7f36cbeed86d0e049df3ff6fe1986da6ed71aa693d66112f9290f378e77e614aac874de4b3f86ddbf45f2d9de2b1873cbf61b089f6be2d8e62b84cedfbcef149db530efe62b43d94026c8774c25fd7a1dc36d676f3ea9ade6484f7ad1f73b7edde263c2ced6beec2e78275fdbb4870455d36b5329dcc1ab1dd68e7b3c5b5525dd82c561ddd6d349b76ed8b63f21cf9d5bed6b6655c78169b052cd3914db76177f4531865bcf8ca849fe1dd677bacd9252940b3b84bb5dbeddaded3211550f0e2d8293f34efbe724fee31994dd895b2e1fdbd26e60d5956cace8c39ddafb3eeac872d0b1d2554d36fe43551f8b6e1b7611c7095f62d3b80f8230d6633f6a3010d8d15)
(pk 8 43 0x9f5b937c9eb91c2ddf02cca0c8756c7e2980e25c6c67b4325639daedb21bacedfab7853999b02dda83e3022b495aefb7197d264375bbe3f639d0ca6cbfde02d739715adc86029b65016d773b1dc37590c94b47efb36fb64b8444b88eb80eeb03cdb5bdda290cbd9a5a6ed03ccab78ebebbaa9deed2dea09bcbc9ae64ba5a62b1f97c22773d85232b7baa3016740b025bfe3b0184c251ec21a7a6b8ed90cfcedf763aada5f4242f86f2b16808f7e9f9b62ff6c2fdbdcc2b1faaeae5420acfcead43f2d6daa0b480eab0bbb6c73b3497c76871aee5e682477ee2133d4d717dea325e7c0cd1aad55dc7b1e55a99ae772363b4c04be43933bff95)))
(br 154
(pk 7 29 0x1aa6f51db5356b872f83b7aee29b3679cd4f93f8e2d7ca6c43d63c9bdd46f01f1a3bbda21da7cc9d5c3fe61f94d0ee6cf55363b76b94befbd3dfc04abae65be7945b54d8293ddb0ba7d378093fde1f8ebd3eff30b2f86a3c5710513f26fd3c4c6ac367718629845a78891f78dcc1243c79889b09f347cc6dd85a6e3207bca0dd4b54f738d79ed723)
(br 192
(br 112
(pk 9 47 0x34801eb890b98d138a6a990ff63f18bb5ae0336d8e29866931f8907e3c85f47dcaeaddae6dad912ed0cd535ee298fc87c40630cf98db2524f5cb7033177217d64e1f9498f18ed49adf1213e60fa3da68a6ed318a8cde9ba3ce8fbc6ac07e52d71d21318489b0b76167990cbe32e1a3e07a0de5d54f2d0d1337d1d252fb8601a78c9deb461cc6c12f90e83fb10ea78d10e0b0fea61febb8c30f44db4a7ccc9d6fb7605b19c37d8f23c6df71f3c710f0630fdb8dc347992fa6d00f8f510dafbb866da0c34be33da02d69286f91c585c94a53cc910d7791df6f73ede50cfb3ed82a9a3c965be3f3cc872136dc32197dda4b88a3b78aac74c4098d1f3cdc3616ec8607a0dd5265f6b8c3791f8696a9e33361100aac5582fae2d8a61bc2f7669c990d8e4a69eed817f64a51dd4bee1853cddbfc08ff1a7fd6a883a3df17e63ec8e1bde5d53731b765a17a598c78138e09478d9a0ee2fb266425adda887dc32197cf3250db3)
(br 76
(pk 9 29 0x10628fcc62eabb4406d2795c61b29a3bae7cc077ddda61090184da5063ad7f2574db1067a6ca82bb5453679cabd8db1170c795da29f8661b7d75d8e8ec0b47edaeef7501b484d37a6c2277e2fe07fd5373787edb23fe4aad16835f4becd3bb5dc363a4ca9ef04159bc7477660fc505fb7fa783dd1158a502a52a65405f61101b18f0c8fb8843e2add069370ed7608b6e3fa09ef3d8ec04069b34d36a2121f87c157d6e5be2fbb9530487661f8d89f0db4d8203d701c158fec74ae11051d59827ef13135c8e2a57a13f6e79c09fdb3b3315c091f116c85bb18f7ff7913e6662484362be85cd6e39bb7f63a1bc4770255fd2116c33897d15e5bb3bff926fe0a93c5f39481b51147e87a6df5bb0dd82d26db1c27d93e60bbc8eb6487699fe20a844b0f319b7a3fb3307f29145c63278ede3f6ea323bf1d709988ed179616ed0f3290d986ba8ba86ef2ed2b89399fd8f52d6450f60bce3a1136c92b701a6c26d31f08458f0b)
(br 208
(pk 9 27 0x145c3774e152d532188634f566f2722f3bac220e85e29b02ceffc1fbd2a02c5797f3f889c8835ae0fbc91fa254163cff6612dc3a502d678ad26c16643f3ac69a808286368a3c175c75a53656d443464f232eefbad4a817169e51b30883a7f8bfb1c768a64e3f6965090c3c76ba6c013f0de5b909dbaba4ec72a1ff9c0683089838acc9253ffad106b656635e41ee1accff3eac7478cb44224901c7915598b0191cdb28a6e9e151feb87ea6be8f652fe2db3193cf8702e285db1047fa506c91c2e283b238a44ff4f5d404373f4db4874d3da2384d13ea3c50884cd2360332e2dfbce69fe0f4e83f8a3d36dd8ec0f6986c85fc29f2de7135295bde164b91d6a6bf2253c35826db5cae666b3091dd4f068efc950ddda9b0885717f085282d160baa6d9a64c128d3cd40a7ec455e417aacc74c528769e21357a62ed12a6f02936ec0f61794784b2e6fb291914091915083621970bfceff38594b)
(br 220
(pk 8 26 0x31cfbeb88fe4c70f98ea73cc4a2e3d3eca40f3206895aadd3efb81efae1d1ec72b1433fcff666662ace8edf38d900d9da61b25238498725e88b63339b06e3d8efa17c47a1d948a163507762c2d6679b873f81f3f85fb77a3c670d3a333fb845871ea53cc967feb06bad7ce441aef11d23b8734e5386f9c12c5b51ebd82bfb8b251725cd413c3e6287bbfb36521715d09b4a7df4a70579929653f9da512bd8d51f1f7aec42ed4f6663e8a61808f0e658e57791df9c353e63b6b98a54da4c324712de762934dfd2b8cb4f3d845e81943e3a45928d0dbee03b1d3ea7d1311147a6dd46a5708fff874225047fa9e1b661296677131a211098cb081e3b757963a9edd9ae513a282c794508b7c7343b3647c5c6277f85dca793d512f95)
(pk 9 34 0xa03291b788c27ef25465ea0afec4261b4ae938646e7b1aa3e314b6662055f17c06ead2fb149d266584d395c22096dbc536f39ae931d8c9514e6a61bae86af6159f0cd9bd0f45150ec666c0572de84588aafbeb095cce7b1a9e46b6662c8b0ba7f0447c69d8c15d48705fb2669bc0602cab330dd394e288a56187ae8f4d844f255fc956a897c472ae9c36fa9b1d4b925c91eeb99ce48cf7da17163df38cb295a9ed1f1e9a885a70692cfb43cc5a3e0dd2b53d86c7536353b05051533a5cd3a4cf24a914986d94c5867a6c6aeac28fbce25e09f62e9f2517d5cb4911533ca3a9376aae984ec5055a438fa2c782db8933c5078666285d1f0ebefb66d82eb86e7a4380cf95d66110184d36d21940c9732e9053f51e478a33326ef42ea219f3e338aea5c5bb33e89847111d2e17f8581662794be4341b5c776e60b5c575bf4798b7dc5ff21d8587ff693008b91e9451aeb7e2832fb0bca8848ce91ed98cbf2c60bd2a35cd)))))
(pk 9 32 0x1dbad06841d43413da9147c9ee0c6a72b986ef8d38cda6e342f39729b27b75ad4ce0a5ba8cdd7f2211990c3fb14dc6ea418acc6775bda6f3a5f2c3b237b0ddb45a693320cfab04db2f98eea9b51fb1f6647ef45132ccf620cf0987e583f19b4fe4410b61a0d86e529c9287d04480723249b76eca2b9e99c260780dc952201d5ad4a710dca10861abb927b33ad5488cdb0c43d6f3972fcb10ba9609e1d4bb94c777c7e3b56cf6eb5a8e9a70ebb98fda33a78d1f6559f9db8cfba78762223a22ada7d300fe432f95381129ff6ea5f1d6569add6f7599dc6130181ef384efa894ea789adb5a02286e5cd026fa23ad3755597c26033bbcbee5dad4a5852f04a0fcb1a3730b8ca799698ecef9d4664f75b2ef2572d54f679851e428e7d8fb655ffcc77c13a588eadde468456783443e54895c643f9b59e767b19e9e33f5b35f991c5c1965cb44d0980dbfb940f1d8ea3466fcd67a917979cf6a7bad6a47b3)))))))
(br 204
(br 186
(pk 9 33 0xedfe2fad77daeeb5781e2242b79ec8677778add434cdff8b61b9331fade1cffe6c8486ed03d19fcbc7f46fb4f90bb68379cc3b042e64760347aa91c2612c27a839d42ff57b074fced2693c5e26ef6ef658839dbb8f71e2fda90c77db95e768ceaef95e760fa4f47804f7bae7919e958afb741ede17e7e2608d33b71197b094cf4797c269bad1073aaf6da8fbbc5b10a4f8f9f27c5f9db1c3b3f9718ebf7ddcf49e0a537071cb4d9fa3cee5a9f123dbbeb773ea8be65fc097d41336461fbb8cbfee9873abd0cc2fae2f88cbc05de7a129f1d4790d669773dafa4a9f64a93c74424a8c1d23dd7a76cf7179ba546415e12bf1c54f44dbd48609fb49e322f2583927918bd824b1e3edebcc468f2d0d8ad27bb63aaf25156b897ec4bd4c39e7c38799e9f87e555e931917bbd8e8f6bb4cf70ee78cc43639ccdbb6986f015b8a8bc0f0939d06616d836c9efccbe9377b5dda328f17144dd797c642612d20faa968f4645769ceb3c06c72186eef8bc8d27bec2234638a0bf6ea462f778be1b834f82dbb5c22fe9b69003baf9e1abeed2d0cc2e0b8476eda4cfb3257478bc22aad29b2312c10f7fd6ebf0184f4b)
(br 86
(br 137
(pk 8 22 0xe1d887a19f3c8c870c3dd3f0d06f5b2efcbb1eaa6dd97c5eed6bd78070cc8de62fb0bec36298e9ae8cb28f06e22f770d023f219f661908967b35f8706fd479ba333765e64199872310e07067cf17a3d28f4b254fcdd4361988bef8bc5fe1c54f7519d4f34a753a238fc723c30df5ba15fd990c303a4cfbc23a19ed31c61a30c32f1593c8f2f83e2f76d8437c86485f6f22cf506c6afbb61b5264afa3a1b57b0b87ef8f28ffb5f98664797873997deb8797ee7b8a8b8248f1701c63ed31d711e135c5664bb68f2f80ec5d6ed5abe991bbae5e23198ab3302434fcf5f98bc07478a8f51f5ef23217c124f1867d983db31988b2275d6a4b9d03c3af62e1d19f39f6f4267824aef98c3d99459e84b268bd3df7459250ffed187bdd2b07)
(pk 9 39 0xbf25d809f66dbb4bf7a37333592f7dd8b6f3a2760a5d6efb1ca72ddb21c569bceeaab3739071675cc62d9dd678eed01266556d8b8d717038bf089e8d16e24bfefc47d9f659af6080e7967a3fc51f3db4f3c598f312fe6c5f89b081eea83311798d1eea113af206bbcf52e3fc51eed01d06c2f2aa19b1d36c11d2fd18cbbe3b49edd00d165e95acd184656c63f336941d3212bf8fea3e8f622397551ccce0275b51f7aed1fd73e89b6d1e8eb072cacedd1f478fd371cd3602427b4bb5db69874c495e7b3be34852e021333b74e9f4575b0863a8ddc463ab790eebde07c2fa4773d7780a5cf6d332552fc5366da585d27a271c6760e57a373d1e0d7a20bbc3a472e21591099693b1e829d98378d187ed8fc8757b8d64d3fa47e0eb5f254c5f6ed8e81eea834bb0ccc2e43809ec062d84c64bc0f754180e9759791da4f6ea5))
(br 76
(br 162
(pk 7 20 0x39e31d71d21ebe2918d7432f8c9531b31ae4b577586e9766206f1fa3cc53e951e7167c0a710aaa0239f5acbeb1d77507d55f6579d4186c8c762f22c37c110b19b03fe7e210c9655d6efbeb7e45a5d86e4acb0c75dd5e585b65731a0d664a3a2f5791b9cc46873e2bf)
(pk 9 31 0x5b84c24d2120537306a9ddfc64e712bec43f2282e25ff3c25c6cc5e461b95d2ecfe23c45f6ba4f62462927927b39520ea9c5857ff26b8abf9ed7e0a0c8af3afaa845e5cf01d370bd54a91e862f90c2ff15e5be2bcbff686db9f11ff1155fb3325d7162b9f62b3be8377384be498b19e1e15aa0a1741568e74a2fa3d891e2f3c1682668bfcfdf832e70dbb4b406fad2131cf1ec276f6c63f2113485fe1e5a0be9539eff5467b317108cb143dfc93c531644e941bd0518638a6dbec2247279332d792bb9e8f76d4155599ae147e4a11555a8b788af9c6be2fe7b5ff0eb21b1405e5e755697d5a99d2edbf4bae93b8b49ebdc741d15697d822d1dc745d27827822f8134dec3acb5a852a2d9b05f5c171054a2cb11b8b7673dafe0e186464a8f41c2976cccc10ac8ac61b82a3c94158c03d7beccccc60e2f738661cdfd7e793aaa128a03abc5e111d41ddb552fdfc5d829b79859165df1507c7e2b332de6c26d203184573936758eb325557d0893611c4c4122bcfd817c9cf9b5508bd887a918d137cf16f6aaba8c9373d85d1f82eb219921bacc47fdaaacc37718ff1791791a5d8c3ef))
(br 178
(pk 4 11 0x3ecb229873e6d711eebc908669b7f)
(br 206
(br 66
(pk 8 27 0x20e308abb567bea3c8d68a1a699d47e742f0ffa80e28838bae0a865063c17e8368d20e218a8c42028399085f4346456bf68f642090184dda8f1921f5237d73c353dd96ebdd1cf17c82856462ba90c369f84cf22c14bc45ad05ddd0593ddedd8322f1405a6ef0d81e0309b4a3dd75c343bcf794f77382876dd4523c7dd6ecc3cf05ef19796ba3dda9ee03fd8441f9d87e74735b8a5acf9b27daee7d5057a316af0941c8c655457faf289cf46e0dd9abf)
(br 36
(pk 8 30 0x32f13b410eba3e8f3e69b8b78a321eba4cb4db17bed1e1303dda3a2263de62c6ea62e39b0bf1d06c297dd791f78bd13dd5e5fbef14da6ec22f793197838cacf31659e5ba5cebf7751e7a425ba33767c9f838c825dc5bc1f4bc9510726641f0ee9bb6ebedf749be97ce987b61feb90793c5e11a0fbb88a87e63fdf3cdd8f0060e8f326ebb468c7e4f4506b9f8a13ec62e14197e0ef22f09b4a6cb72a1132d545be21b7e29dd3dcc6136931db67dd5768aa6f1282ce8f2fddefab317)
(pk 8 30 0x2f57a3c56fa9b86e297dd17e22035996b9e099b03c73f1310ddd03da4c72f09a6c74bffb7507deb84df5268f47cc69bc774bf4632c2b3c765717e1a625841fb65413b85e12d35b8fd412b86d53eeb9d4256e9bcb8eebf2b67b21b484cd8c96cb1cc9623ab717b496a3dd1ec043aaed3621347c24bf8395791267efb37f070107eed7dbae3baecd3ede11cc5f01d718f84689be12b49e61458366eb1bef13b663e25e2d2a758f20ed77d991d75d2efa755ae9dd76328f3abe5e7837c8a1f61bc4eea0bb689c0f19768e8ed7b95f1c645e4306d421b3f6ed0d98edb333c3ae9173ac345d16fefcae6dbdb14bf839ae7388baa6de44215e5ae3254048b07b3cc6abe8e7e7a3d662e57837c75ce83bd)))
(pk 9 31 0x39c20e25f47e1109b4b0b9df9acf9c73ca41776e1cc30e72d7d996295c23cf478298fc85a3261c532df9b37bc39e038a21cf828d91b8730cf99ced2c77a779d6fc334d86e0bed75058730cb483ca4f612e7ce78cd6790c374ba21ef32c9f778eda52ec370cd678ca0ef5bf2a5f88c54db17854bb0cd67997fcfee1ea98e01c4585384140845cf159e8867cc7ed9ae0f109d8b603691df3828cf78669b2fcb5092bd0b4a7ce2dae7e1ffd2532787333b544664a877d19860e94ba8a458bcbe1101b484c334d97ee71dbcd22d365f5abbe12d575cb4f53e5963884eab617ba8a1e8ad76909baa6dda8f2fc77ec47816badc2b1531aa628f519cee2c267b2f9f84787758630be2f168f05c23a5a87bbc22975a536572fe4f27ca9ec26aa1ba5db7eefbada679b219233d8bf2a146cffdd20e17ff3d32c0af1c86b22938a9f307df474293b2cccc54da3c8b3fafd67866aaf30d))))))
(br 160
(br 66
(pk 8 30 0x6315bac2288a1bf6f203b4aa829d0ddf4334d97cefbc850cc74ea5142750a6191957e4fab2377d774696e1bda842b25e7d5f668f32ac3bd35a46b74eabe2f1ed5c65e12bdd44c144d3cfa2f01164ed1f0900ab84e4f11c2956ddbad5e7536f2e31ece65f59e8fae6c2b78ea8409a7a4425e0ed0dbe0804c1f38e6a219a4f3cc3669f3e54592375088bc7d8b4426faaad2308a7437134be9b739534da7c4dbdb05bb578ecebcbad6f0ee90a0b27bd161892ba7c04531add6a7b554997c229b04d13d1d6986c06d2137d13433790df5c63053a94178aa23a6dbce5f7d0b)
(br 137
(pk 8 25 0x1bce705d29019485cc5a7b9b6ea0b6fd3e57dd3cd099c23a10bb09c417c20bf11b2f76175b4c5b2c9295d880b270903ce741d10681b0da2e04f5566da0c65bb097ddda6375256ed3c1207f1460dbd83600d119a7da8c404cb7599d6a86120b419ef4b06d04a9f45f76b8b273e2b504bd90e2ffb1567b3ea211f0aa64a9ee30dbb6bb9d6a2d8041e01b72129e0b18c5d6f3cd8205dbad5a62d8e61a1b69ace7b3a0ebd95)
(pk 9 39 0x904754c5c371e4d6e6d8ea4f9701c8c2388ff63a6da6f498b964471a4a4dbcc79dcc05ce6ecb606f4c5e17a6d1c8e894446a08d25d2c177d84c5d2786f26da20324fea6f21c8ff6aa69b6924f4ccfb02798e95e8cdb0ccb2014a2d916c16e8583b45534bb696aa1133307cbed3090ea1d26dd965f726ff673b0435ee23283611daade5df53c0dead2786d54d266db340ae5cda701ea36f8d0e084c618f74466726364eb176696cb0ed9c57f5122b3afd304619a7c2c56a341d9186ec357df304bc0d17e27719d40e9b9d5a76399279b758b040526752f30d1f505f777c5c305ec77568fae7e40de5f0dc7693cc377c5603a4c5ea2f41dc6bce965f756eac82e69adcbef232fb8ae9998bf27bbe07d6468741a2fba2f9782e0dea0fbeeefd1374ab1b8bcb2f3bbe8fa304842341b6ef693c0dab5f1786cb0dca8f9ebbe17c13a868ac5eddb5470e875d468ef455e377d48dba0dab3b11f7cabc21d5130edd0bb249996e5e6e9874dbc3d9d1dadef3cf96e17bd869335157bbebe75578983456b99dc48cb1ecebda795)))
(br 206
(pk 9 34 0x8b0dca6bee9bf146024da55acc5b38f7fd88e6c465b1f6039b6398b61763e3bb2bd6caf80bc53602f14d9368090d3eabb78bd54efae37788898844c42c26ef7de99ec55e31e17b1d360b2355bec6c0f752a82d3797d41266c73d81e13219b603b5c63f66343d375555b9d36ea1117f68c8ed854f4b876753acb7c3791b1218a63aa6892775e1dd6cafc20f9d682b32b67dc1f5ca5601ced2eb3232f15f3efa471e4bbae69ae658e47918ec34c6235f6984a5ddc0ce6df55349b12fa5d4163bee02d70cf5ab2a1523d415eec72f3ef101cbea9b5dda320861ee3084261eea4e1bd5ddeddb0891a083285ec5b28b25812f6c2c405c5a5ebca99f72f1f10d3724fb6cf0b08616c22b6398d5349b764cc07559b654d7dd48fa79f51a6ec484e73339f1417a36bbadda8f0dd36aa111d57c1eebcbbe23985a5b2bd)
(br 134
(pk 9 37 0x75e91aa6e1d1395feda4db1922c59d2d5e6793c7a97cd79c6678cccb7584c060788e3af612d4fe78f70f39fdf5a9088e22cf4cb279b6eff93fca1d066433204eec875e10da70780de833b3c666db736927922659ec666ceb572465b948421d8e244c919c4e1eb33a094442a2d2128e97134f667e79cf30b87479dcede6cd0b5e7a5d1ccb0f1ebeefe47fd80eb75aa8f7c651ecbbf99d4144eb956789a244bc617dcf679896fb69a2651d0ca336980c0f088cb9e437b4f066677f5132a9ed212e2cf74b1b68f594a39e7b3248b75bd3cc5e6db34cb53c53a88bda424e7a104b398b3d994a7966e54ab3da59195d29ed718e323af4a3df10cc3bfbbe176078ca1e8f97178910f448a6d4466f31dfa34f4aa097d9a4595e5d8c34f1d91687bbe4979145e8edae9bc8b43c3dc8e93cf317cb80c3af63db2c32658bd13c52d27acfeb2333ad484db30c0957928ede42689c062bf0add9d648f9849667a7863aefbbfbb4748c1265175d594266dbc80d6a331641e6594f7b165450854b1452f7c7bcf1b9c58c993c488ae84be78b838b42c38c379d658e4cc2cdcaf359e65ad5d611684274b1945d97cf61777d4f3a8cdcfb3)
(br 168
(br 166
(pk 8 32 0xae7a795d58777b1c3225c7eea7c4ce4f376bde413da534566aadd5e48cbe93c619a4e79abdda860ac573fed6e0add2f088f34f72be4f1cc0f73d1f847deb84bdd6108bb55e79919d80c26fad2aa43acc3734927b7437abd0f5986e61f5ff83e15fde378f4effb7dd724f3ef9e4b11d4cb32d877ed7dc79cf719e64743d26d30d8b8988b72f83747f6e356c8649fae6326631e11638cb084dd5a7de3b03cf69f216ede52edb)
(br 96
(br 184
(pk 7 21 0x334a89614d7ddaa837ef3aa2c94161e12f17f31ab096287b8af0e87a5d2177b8b23a30be5c2a1514f554955645b3305f7df3c86ddb08ab1c50892823886e3443dda2b16d988543c378f0973e55237fb3)
(br 52
(pk 8 26 0x4473fedee263ae63da314639b5cc6b7af1916d85d52ef26354071d954977d5536c7642e78e54dfc80a3c4b756b953cc868335cab57fc15fd98e038588aa1e8f14050245b5c1f7dc3759b760355436919066a869564e11624b447f79a89b61f379bee2a2b14f88c473cd6e2a28f315fe0bdbdf18715673f8dcc65d2522c289197d90c8c5b179daf6b54196b84737d01b48ac3722c32546de24a111a623cc5cd0f455aa7c12361b8bdf47301b4a3c6451afc49422aa458accc8ff09a23ff23193d62564f5f)
(br 76
(pk 7 18 0x8ba1b1416dc220f80cf3693d8ce55f5884228a12fb8bad22a0faabe8f3fe26a6e2bc2c5d16df4571e795e638d5501cf68fa52fe37129349d1f5062ebf9e645d219ecb51b4f8bdf311dca80652aafb3be5f14177e1b82ff43d5cd3663e919512c3623fb418ecaf7d8a434fbd)
(pk 9 28 0x773cc30c6a3d890c97fe8320de4503451597375d8e642c9c36d71795e47de171049ec198a501dfcc63d67f66ecc7c4462a1e1bbcacc96882b8850aff39e03c3c158a1e9743dda4f980fbc8cafcd0883b891585de2a73fee649af0f61c0c81c505fb05c715aa844ccdf5a44614a8542247ffbe7f4a4595ec7191ee2192a0f72177dd506463725088d059f1aed254022868ac3615fe0b2e1983050d8f71551195089289059f3bcee0727af8c4db3cc238f786b3494037a038cb0acda7f6eaf29777c12aa79776bb4c5602b7752a233b3ec6cc50c2bfcff06097547b8de464515e28480d938441f6ecab8b482f943c375992d13a824571234bbf897fe7d8c8bdf11b17f4382b1a209833b40c363d04f7bf836ef1457fd2a620637c1a1f28ac4ce97187de3f952bc5ef8c7bc9a620dc6c3c970dc93d5f341a6483e03557f622f26447b1ba1e8b1ed2a15f04f))))
(br 86
(br 236
(pk 7 13 0x310f95790646ffc7a763cc505631e0aaad762db3ed160a7f0ad33c8b5a8bd7d4528f30a8f77bc916a2aad78781f62ff661cffc225995513d478be2c9e097fcf4d714afb3dd)
(pk 9 31 0x3228095a2c2415e82979873cc8c06134782a579050384566d20f85ffc7aa225987c4c91170f03ff4459512e8d0543dbf3caa2c45516fa12e2a35f29ed575e9c8893ca9278bdf0561c45a5716649e6108a0fbec22fe3ea5ad48744e075f0be280efb052fff7d3247cb888b2bf33064512c86b3057a4a03bf845f333251fba77d8d51af88e7fe0afec50cbf950a9d856acf717caf628b0593c578dcccc37acc5f57a2ca9a5ffc90f4a289e928cb8b45a19fc9631364c3a2777b4cf7163e58312c37f99814f9554b391333324224ab37f93da679fc96879873179bea13f853d3fb1b37d30e7990ff66354aafe739ebbcaa3dfb15c49a3ec5150c9feaf0a43b3221eebe1a1961da67b8b3cd55f7be15aa957fc7d775f39cfff6434184bbd1ea24a2f8a43df78846e711ff4a9ec6f3de5d80abe1a654414ad661b9e60307c7b8845e5a5ba15abcbe54c76b84264aa0de5fc9a31c17ed88d310fb482ee9ba5f2a1b82b1153d90c077f0ae392790cba3fbb9eed6bc5f11ff10c5127bcfe36b5ef815096789e4be54b3dd7fe2d162bd1ba98fe5881e837dfd317faa11e2d723ffc3d15fd8b3dcc3))
(br 200
(pk 8 22 0xe72bc538718f1108a7a0af78e27c539c1f66627c57f038ce54140a650b483e16ce1d7ca82b9ce1d28454e34bf2c5fd5c69e9603b50504c0e25a2d70a4a731269ff4829d8da5cc479ff3f953874bf477f0e70ece8f1962ff54aa578a560e7d7c4460e625890eb8a186566bb9cee8fad473d2d56c22f4bbbde5a63b15ab89a03bf81ff604b8725141708c8860731b3406112b84cf60fb4aabe8acf7)
(pk 9 29 0x1e7fddf0ca36b89654ef15c48b43c422ffd4fbbe3b196e98706e5b0c9ea355861f79ffc96cb6c30f0864fe8dceb52b745bf0f34f76389657316e1dcf30dbf3d1522c25e68a0c315fe1ea717dfd28dd163cb539c2603159ed2e3335f2b94d7da9ddf4984c0679a1051b05a2671df15190e1bacc47898fd18918b67b5ab0a5dd760790bbea283178ec5d87da4dd2f94eef95c43a44d2af20c8a2b7d790980d6f69135661b83ec50cc4446817cf62b1d1398b539e9161e9e6faa2575390f9e0faa89ae1de70dcc30bf8e3ee388b3261812846837d27df219972a0eccaaab66c929e6cc438b7ed381544f66185f14328f1ba3e7da0bce6728f3dc5e395e0a25bc8455e8fef94d4de1bdc3b3331e5d317a0b0f31d298d9b341860abf7b8ec6dc7abc8c2915ebe8f3d1d9186eb377c35f58c4d5169333798322bf81cc43e19999c763566e1cfbe4a95ec4d7ff574b)))))
(br 256
(pk 0 0 0x0)
(br 192
(br 166
(pk 8 30 0x771efb1cb0c3fb4dcf6ef6b85b430f67674fb32ce05d9e7caf09fa10e3c25afbb23c244333ccf23c3bddf19da129b9eb4df53e0bd1c9c51da2987218ed15ca15cfb39edc6dd6edf4c63243a3f08a217140556dd7dbe8ecc76e7183c229b0184d55a4db79cef21c563a3bc87d7d22d8539998764efb14ddaaf2ae6ff9ae3eebe39dfba63d5acd5e9bd26698f24fe2ceffe49d4c2a8a1e05d74babcceef1276e1177ace8bfaa657bfb6d872cea8ff2644f7318fa555ffec5b478506df7740df0bbde00cfb2c5f1)
(br 186
(pk 7 30 0x1d5ae289dd575e3216fd519ea0dd2dd09bb7093bb4c1f55af4ccdb319dc6f01d5b3ca7985d2790eef84c99ad536a2d29f07d2632ab5f0ecebf95127eba502ffd57ec7ad78f3fa6d022ebffb44da2506fdd128adf7698c4b1e2a4cc1af45)
(br 236
(pk 7 23 0x2511753dbbffacd3780e1361478ea8abc1b9369461a8e2538ec31a3d7ba56bbc93376b114a23e8a03afba8af14e95d0f05d705fb053b39da4229b63b17a535bbae2b1db0ab6c75983e673e679aa693d37aacdb1dd3e42133385c7ab3ead293d5b36c1f55afbf8c87744a8f2fe5346527accad5)
(pk 9 27 0x17c0a24656e4cddad7fb0db1c06d28f1d1ba2bd01d36b3551557de4a84417f82ece4a769ea88ae200e29ffca89fc2bbcc5eb88673a2c1336575984b2ae2d5457578ef121455e4f75c16d42b54c66c2adb2acde34197d8afe632fbe98b59b13f88b74163cffe419a25400e61d8d27869f3797db5c54de0b45deb52dd69b3e953d844e762f47add15aa8e579e82fd80cbe8f6e87a281cdb694d8449407362b149cf9916cd3ed2be90cf51e0d8895e0775daa6b7693bdb78837c9dffc08a8e2038edfeaaccd76ebee5bcd8ec868f1aed377f14df23daa9bcdb62ab2acaccc06fd91625a6c7c4a74fa4c15e2742694a3e7b5b81e83af35ff867ab08ede42f8f2212fecb7cf99f7d465c4afdd768d18fddee637dc4376f901d8eef8a0f2214775e42933b8e94d2dc2d12bfc98c1f47ddf63bf9502e110949f88ce550603a52ea07bcbfa3f5414595aebe28ed27acc862ec356c1544c94d01a4da536c7550cbeac729af219a7cafa25125a4f54c5f930a1debca6b1f5ca84457d1fb0ae2f4c3))))
(br 166
(pk 8 21 0x15637af8a647fc23fcfebe61cdb022b043f7ff327f2f3ff69565b1d8480c2657639e8743e172f9e509b724cb7ab46d736c93df78e1313e12fb71bd2b1ae466d8a7dece2f8d90f5ae8660fbb4ef5b32786de70a5ae999de5b698ee796c9fee231778f6113f530109624ccada382e3785f278ccf875b88f6b8ed4c0f64eb717f693786f34e796e67efc8f31a187cf117b275059aa792c25a31f75321a1e2a7f51baec0f0675e3a719d867b53ef4ab49a3c128dae09c477bc21c9e12d1927eba2c5)
(br 186
(pk 7 25 0xfeabfeef30eb64e757888ab77ff1dfb04496031d9ff5cf613093baa9ffa9fd195d1ec27a3d108cbdbfaa9411311f5e7a766be92bc48ee1bcbe93c5ea0a311abd0e54467a8f1517b5c2e3212fb45)
(br 96
(pk 9 26 0x18ab8bd05d277f948b06ca4f6244fb1d86a1391317a06bec8cc993dda571417179b646ead79f1e80c85379b69b6bb8b55ef057f878c30f61c62f4db1d9ed29333dfc2e9f214a7f3bf13ec525cd2a9ddf62af11723753350ce448f649873ff162ba6663da1461e1e43de9282e1589ecf4c529dbf636e515c7d8b85fe0c0f64f17ec55fd54ae4a37ec9d36ed0963a7dae6dc9e8fbbc0428ae2ea4b04927ffb308c0a717bbf23acd2efe2ad19511897ae7d9162833066295e543211439b66295544766347a161ecccea17639ec75de12ed3386f9080da53eaafe3edee29b0884b192a7f15750a190b0f314d851575088d5f0039936c444b578bcc7ecfeee837685d730cfe22df62f3be3c23892989fccd2a61418bbed16eba471571ef3fb14188dca59aa6c7616b86e99988ab458c9ef4655d504889de5375d15e0cc79f7ca62c261117223146c38fe8b62cccc7b42ba33fa2f8b3fcb8cb21c761297266c257d5cd88c517c2e142219bb7a87d8a4b0cc6214965e0bda61c61ba845bbb343dd7cc444774a2fc1abc6ff13121c8eea3b41bb55e4b1bacd3ef787)
(pk 8 25 0x188efda07b5c4b1d5785d06ea61928cb0aace74b804f60ccb8bb30e4ccccff8ed278253e29bae30d9aaa666c26347861f51d17d79bb3b56d4e4a68236446ee176388c766422c975629ff9514efb17a3dd4330f0cc2e28ebfd5e196b97d55fca8222f233ba1eaaea1a7b06578901bec2aea28327d86fd1d49bace73dbd01b484c5ed74d95e543b66112aff8f6a893145ef39ceaa114dbfc3d9986dabcbe2f15163c35ff9926cbc2584f51e5b8e8edfd55e72a21add8e426d9ce61c619162f7db5c548f17178747)))))))))))))
(br 196
(br 68
(br 134
(br 120
(pk 7 23 0x57561b2efefa791369719bfb73b48e6e695f3ed2807b4cb8a65e6b26c974664ab7184de56e9b79d1c68d975d135488824947d377d12da591cd6dd3b8b846262b39a26915abc8b358c8eecc01fcaac73fc3413a20315f4b3c9cc764bdb9ac74697fd9752257f23afc0d7716d1e0d5f9ace44872bf7fa7804c67a3659a7fad)
(br 114
(pk 9 28 0x1735fa6f85c352ec71586501e948f36dd32c4b7336da5e104d5eb2613f09594dedb42eb764e07a4d456f4dc8714d5665bb89bc2e40617b1f487e2f769d1c8eadc0613724ee5941d4b10bff98435d975bae925da3ab94732ddda14bbe43868a6eb1d57a0cbda5865c1ade7739696b7f5cc2603f226efb4183688bc4b4d16dd6d2d56b78eb48ad52f20362726b7f5704837c91caec130e9be4aa9b3027e4a69b62da4cbeaf615bca352792f621a7cd1b9acc24ed35fd85f5634cd83c4dfd2978315bfb74c8132ea203052ee1b92ecb638a74dc2506b9ade2f7970e25ab9c8358857fc65e43e1fdb85ed391c3ac5e6acc4261bb1d45e5c3896729343ebc6598cb937f1ca9a6f9f30ddc92d92ee4c7668071aaf5217aa5d95591ccaf2721bb86e6d25e1e64d981a2612bf2de57018add6ab3fcbbb5455ee48486e795facd647dabc5b34d11780ccb1aab629b5cdfd063a7279882a9b87361bce4712d53a5a3)
(br 102
(br 119
(pk 9 34 0x19076eb5103d6e2d9c38c8b2723bee5f2532f963bb6c4bc871fd53d619eb1afe761dc18cb4d419e687a9ce6ef82f54de45062e768e59de4e548cf34e54b7619cdca91faf8769477d5c17419dadf16ca9758bb2ac172bf90cdf77f3963b76255be176edbceed47328b7f6bf9cf19db466c76ea434be2b5590e9362b73281e7229bfbceefbb4797f5910df79d84e66cff6d1db46b626c2eeb49a6e5fed21c957e772887fda24611d8d761997e0798ceeedf93cc1b1ce4258bf90fb23b5d9252186b6d3961bd8e0be10cce7caadfcdb15a6eb44d968b6795bb21c25d6ad90ddb07cae5eed39638fd463c0d36c8e8f76d8e4aa90de17c1f96da7715a6f8497f66194074a9beb9545db6daab36d6e2b14d5b30bb9078e1d9f97c719de0ea4b4871b61755ade631aec72a6e476ecb5db2fa8f681e721f897f59095f7608acbe1b429219e53e6b76391676afcbc0f36dfc3553ba1f9f36386619dd947c952b4863cbbb91dc76b21fcd98e4d8d77c3797ffc77d37fc9b325619b7a3)
(pk 9 31 0xb737525f9647e17a53b835b0aae6c077dd26c719049f90f5217afc2fb326f8cb57195ce58822b5bc29092fc698ef247466101c563f2fd640ce6cb2475e773769b614990e320d47da7657b09da64942fba41bb57dfd89e456ce50ecb7e132475b8dbe266d66dd3cac825186616c1ca767759b748f06bf11ff079f60a469b845370d8d645c65f2ce0cc35e7dabd28916de476d664c2f41a3049921907560a47f36b7b18f04617614b961917d90e9330f1bb65f892c8963c83659dc7ef26b56c1235dac56b442bc4f691aad6f32d526b797f62b40ed5e29bb7f6b51651bca88e71e478ef8cbea91061be5736fb86623c399fbc9df6ab61b5fdbfb2c329ccb51558ad6f21a6ee3418cbf2b556ca352795f2a66ca254f96daab5bdbaddbb6bdc695b20bd86078ca7338d1c3f20e6edca2ed7daf72395d370cd5b38c4b6c05dfda6e3dc6399de11368f831f937f6d626caffb9))
(br 42
(pk 0 0 0x0)
(br 96
(pk 9 31 0x16f723a45b754f1929e9bb134aca317e5e2ffed525ca07348d17ec3449b4df0dbdc77eb076695953d457e466130c1dee7693601ce62b2314da5db1d3b6ea9eb32f165e5a5164dd48c2921ba9e6346ba269e5a88a6727701cb0c69dfebb71dfb70ada5e474cb54a9eb79b0dbf72391ab4a91dbf5e461dabc6b48bffee45f978cb175a9ca28f7f2d9864c5cb065f85b12aa464bc5fc7a6e12b4a9f06e39b0f2c69b0facec1a5fbb8b553cbe45b75db8375dbb17f1dede7f7226ff95a7d8bc668b5837ff67986efb9b65f8f510cc2ee322f0a6c834a4672949a49582fb6fc3dcccf75d75b4b70eecb75244d18775444d22dd646488dd8a54ea7acc6dfa905372776ecc6616d9f6732fb48bcd6b76e8c9a5188f11a3766fa3814bb6a9fb255b8eda59dcd6b32357ac91edddf8fc532caf763bb4eddd60937c9476dbc20f87fc6930af14ae536c533b6dac764e5e6fc5b39814e16b2f8947f446e92a4f0b341f10f360a6bc5b831dc776e2cbec7e9b4643c8f4a4d37583d61f8b875bcd6526b74a50f134be47660535e46579f89adb4ee5f59ade9e419dab2461ce16da7e8e26f0b6d15b273badcbe72341df6e95f89)
(pk 8 25 0xa7078c8f2e3b797e631ca3f2caad8adce307b585f95a3cb24afb793badc37dc83f6b2dc1be34966c8714cc606ff9573930bb813f25736c53318e6ab29cb2830317e0dfa96e964ac2b41a30b2d6af23638bc4be556778f07e2ee4c833b829b7b78eb149248cee6461bdfb435cd83cec072f21d8e932fbb5ba8f1861b916c43b131fa895c1bef39e661d189106fd3dc619e32a94df47))))))
(br 135
(br 114
(pk 8 28 0x639f9183e106c8b6d3587ebe7942de73ce94b31a282a18165e3b9d01bf8575e698535eeee0d79623af2be4c54cb44ffbb196472b894c4e5384bf89385826dda5828e7471be3cb63093869dcb56e73a6fa535223b51291407e5272c6b288b0e45191dce32c50d0bed489d94a2946782477796575bf6828adda7769052f6daff2ff618c2fd97c7e2f0cc542ec7e18472b8ad19acfeca2f1e5836859966e2a2be9d50a99477ed7f5934ca9ad80b23969d6900fecb2e18160581a37725cb53b6e4b8068c258c4a0b39ccb1ccc601d1abdf65adbb6d14bdc59d324d1c73328ef6f54542f5796ffc9c2382eddda5716c766cbf)
(pk 9 38 0x1601b2a6e796aa08eab270a75bab27939db6ffb0cf238fd95c3599ce554fa0ea797e4770d67a59b6491de6e796b23de39df736779df3ffc23d56961bead8521721b7473cd80efe9b94fc6bdc0d548a556495910a6591cacb72d8cb3b898e72dcca5bc2c0b5fabdfce8dd65aa1d1316c298f8564138d6e39eb6145b47d54ca7316f2b570aca88fdbb5815d4a4c4132cae74d613d34b848abde39624aeb301647f6437f718e8fc411cc9507548b65715cf82452fc12b79725dde125fae6d65be3cd30a6b59119966cef131372e1a465f96786c6166a9237dcee558905fb47cb826deb9a3efec6dd868bd45362a63e98d62677819dfa6b4b1347437cb2b45bbbae6f38b5f6148a2995c5b0d5bc73036dcb715ac01fd95cee174b1ac4c47ddd2fa649afc8e2b6a35bbc2dfdeab08c2c5ec79306624fb14826a6dc876da02c1ffb21b6d71bf90ed635c4e1dc0d5b6e8fcbe1adb5c7da9b6516c6b0947c5bd3048bd7e47d5c0dfe3f30e71f69076eddd5b23fde7fc7178b45b6ffb3e45ff344df191a7d619de77ffe188ed405c9afe5c0b3fd48760e23fda27178168cb7ac34d96f71ab98e2671cbb9c55ddb1cbf558bfb7c7e9))
(br 137
(br 149
(pk 7 33 0xcaf998732beefb07d5ea96dbf47cdcab6173ae38412b996161053f072b6eabe2b995edbf0f7d6de393b057076308239d36fd5b319dcbe0be316c4de83959cd6e2d41d3e542bde7515dd8166356dce059cfda2f1c8a8b6b7b745edf82dde7b8f0c39f3a21705adeb721cbe2f3dbbce769adfb760f)
(br 114
(br 166
(pk 7 25 0x3265dd9696633288237eb715b2464d67386edd3164a87ace6f95cc387ec6ed97bd6c5e4fcdd6f6981e6b0918cae5c72ae64b8a44fd4ab8b5d97395b093b9c535eea95cc6f9d9df8e7d2c3b98e5cd6f62e4625d49e15d5f19949ed665730e468b31cd6c2bdcccc41308e61fb29bbdb4d633290ee6b65df9bf57091171785ef64b)
(pk 9 29 0x370c67e4982e7e89c871bd43f54d3749ad05c17ea07aade706beeefaa607becfd529744e01dcebe75ed806f59ff539d138523955c2661b90ef254d7c1f7dc6aa55683c708239dacc661ddb2b126b4e60dc198d1334a54e4c2933e6a6783eefa7dbf03d06af1cd0f05dbafc8e5733c731a739cccc3a0d9397edc5c49650a461cfc93ed8f69454e5565e17d685b525e03bb607a182e32b0b4cae39487598fd525e0381e6431b1c695c0f76fb418732bdcbdc49f78e03bbe01c5c1717617d5993eda3454fec725e03f49c298ee9712dfae672be14c1f391cc576e158f6c397d296c86d49bb7cf986f5b8a63999595308aee739833b220acca9afa0c174a1fb91ccdcb361c5f63bcf687e545eb4d30a6640f15987105f687440692cc39dd3e1bc1f5b287a6f8c6946ba963a0dbb36c1abe4dfdf85d27d42f159777cfb5a33bbda931586f752d54c875cd6e835bda6ab2f331f78e97c2133c97a990e612b0fc574cb3e241ff0dcb1f34307c0d655baf769af9db66090965694edf07cbe094aa990e43799baebb386564390cb6c883f5f7d98b12beca4ee1c4ba91538eb301c86095aa992f90530ac86fb9379c243b5984bc3f7db916addd4aa3))
(br 113
(pk 5 16 0xc9c4107f2eaef619944ee32d5f75796ed6f17c5f5956c922dade1995b72d664e730aedd07)
(pk 9 28 0x394137bc34c71cb2305b2ee984595f0bf0e25a590d3744e77f5ae63ad8519285d075eeeae18533e831d87ee432bc89394f99137d96a47b77ab817c3b686b6504b2ede0d39872c289c9a6b3b95dce2dee72b064865949eeade195495cb877127b718658f32ce544e739c8733f29305f691eed5bb6da6838f224e4db464b89777aa62598732d645e465a3ed3cf58b2e5071239ce6ea7e71cdcea4ff671a0ed31ce0c975bdd69b9d67d6edf958979f093941df6df8969bf5207c49c8744e4dad336d5672ce5d43354c8d377d8e62b0da341bcbe9b90e1488735db1cdb44e796b31c2c56834f964974f8698f075590f52549de77cf9ed57433ea4e738acea4e2902c6f36d1e13ace5de55684b54b7e89de76edb685d5ebddda6b9f76f0926b2e305e3c8305d6bce20a9e122942b8f57a0e3ba2549cc187f3b767ead90edd5cdf7288dea957a0efb359f65ee416e125759f1cc78e7ce39df8d6729248f595f26f89688e57c59e347bca0e6455fd85d90edb4c66b0bb862f6eb276eddaf277754997d8468bdf09298c03b1ce5186965da83bc8e76e32a5cd6fb96a3d075b8aca96e251fadcacaf6b41c731519791d96d6fb5))))
(br 131
(br 114
(br 127
(pk 8 32 0x17c56fbaa537cf98826d8a69f21dbb336f53af6d26430c615e4ed2d9ab325fa8835e4314d262bedd2643299eefa6facd6a7d18dd46936931aa4635a9f21c868a938b746af2f638efa3590b24dad5ba65a517db85da1e0f90e29afc57f52303818c6eeb754ac7549d60fb1c520dd2c4732cbedcb4b266d4b95c5310472893acc689d665a2f2c95f36edb1c86209b6a92fd586ead6dd5e5f44eb3252d4f90ebddbf4bf521964ae208a6633f11b28e65bcc869a29b196feaad9db4654b2c265c12b2d2ce58521cb7375f908d5efbdccb5799aad6f2bea437b1db699b47e7415f55aae6a9318e66521bc8ed5)
(pk 9 32 0x35adcaf2a4b754a27697dd1e4e9bcc9f1c332a43e549f8c90cacb7ddaa864f2dc8e55ca91536fd46464472cab2ca8abe98227c9edc9bfa7d4b2abb68af2b551cd364590e652bb4ce85bd7a896a3931cd6c233bdf01bd6cff85957f221d7e9f1d6d6759d6d3449a73a88ebd1ceb66db72aeaccbe471045301c276a6ee6c66d32159ca15a18131caebb64e29adf5e4772db404f564e0f96eb289d3693098292b104ae396bc64e5b19c3514da4d525921a6fade335457f554848b2dd0d478e45bbe199e55aaccdb4df5ca9bda4874f96b765fa56dac74d95caf63d4aabee133a3983aaf22d8e5943cbf77dbb469b5155196da636515e3219aaa7ceb67d6932195345df2fcb4136ebdc72e985be8ddb3b239890481c53387a591c5ba644eb2fb99477c8f32dfaffb98c65bdcd261b8a62091c5b21c7290d138e6f3837d31595f2e4bab8b79be975910d7e1e7a91fd79d2bd6ec9cae3a5e69cfbbe2dc6b4ff82bb721aad17b))
(br 119
(pk 9 30 0x6164e4b6af275f78e4637dddb1a3a5fb768fa4d93a3d44aa1f55d4dae6caab152ca432d26d70d9ab546233b1dd54ee3494eab5a6b4b4d966e641c6f3965a95913efc5320eb9a38cb443b63bcb12896d7081ad354d26b3b999536c2593272d49965529544d3797d6196a993a341fbe4997c5e1bcf29658edd55baafc83964332fd66df8add545366978eaaf623c7c11e1eb3a8d70ceb930ddf754c47567943314c83b92fce5bbe329d9d4eacd44598ff7db817c7965d59544b5d6e1bceaac716d1f0aded36f21341c8206d51dbcbbd5c69a39dc59f90cddecd7dd44bf2fa6c73bacab72e677838eeae24eb11b28e6f2c2e1ad51f11dbcc8b9446bf7579d1396b7ee1a50ae8b1d1f1cc5b288ef4c65365741e7cea54cbe2586676d2aac772d1a2d593cbe49bb708eb3f22c35916c7d375bbaa3158ee760ef1efb89619ad17d1bb65755e6993d3c8f5f929764b29be6dbb65f0d54dc32fc29cdee88e4c7dd6829ab70cb52938d4b3cd996aae54cecf28ee24563ba1dbb52a236fbd80fb090e8cb22caa4a63aea7a9938cf0b3eb55866adb86edb4c6f1911dcb2eb2947cf6a26469a54db279f97)
(br 149
(pk 7 28 0x10754a6e208bddf3b925e72b9527b08732b9ea931797e135cf4d362d753ba6e7269ad36bc8c2924b6d4dc562d9e564eea19b4b47dee0e6fe6c7b63127c1c777320f54ef2f1ec4c63a916a5052b99535ed3327133b8e65f31aac5e5f96dadb8cb7791a3d732bb64e9b254dd7bade89c5b098bf3db2d6c9b85e8d7bb9265a3e2ffabce89ddf4df53d644ae7b1dcfceb83a6dbf9f)
(br 154
(pk 8 30 0x17987bedd071df27ac9b632a9e9bcb435274465df8e6a48fd6c72c9ddc733fb7ee1bce6598d5256248ef1a69b44862f1df9395b0536b36fd947304d1bba15bb9a5c1d4f5495bf3a2747dec72269be2095c57badbbc8822b3b9bf8fb27b504c37391a8790de6d4c65cceeb507179e596ba596acb2cb923271a65bd81ba69a7135e7ef19567bf3c9edd4b4bea2df96627035956a632def8befe412a64c6fe8947be3e7976dd66f8767769a2f6969b965dec9d5c1ddaa886e933197cb5fc5e2d6a5665f77cb50717bc86ee4b231bcbeb6b0ad4f759b6dfa3e9be24d7d6cf8653b8f)
(br 103
(pk 5 24 0x614dd8d26a944f6e776990d5b35bfbb65f8bd451e5717e7ccb239ecca3b)
(br 155
(pk 6 20 0xf2728bd37558e6b4ee5f95c8e659ec95364d8da2363f3e12c95e5ce5ae66ea5f045b2918ddc4d3d8c7bf0965d1c9b39b91ec7626118ecef2f3eef)
(br 159
(pk 8 30 0x719c8d7bf23a50d79dc355d53ced85ed37196a4412b861af732e4bf918c4c31d4c7cb735ad0ec53b7814e1eb019976963f47d8ce599b44a29105bf37ed6e45bd7b0a0e29ca43ba225396bf3be971323da8a9396d66ee12b8822991cb5373ac76e4afec9961be6525def2711a8bee2d84d6f41cb5bb25d8ce5853c247ad81488d44ec06fd4d7adeeb06de32d77d4a68e7765ad6651ce114ed437e95528fdb9947290c412bbd9db1d992d7cab77307ee4866d97e9bcb755d4de72c6472ae7ba9559cc32e126d4de79996dd0df47cf27b2d7e6250cd53ead351f53d44250ccf314d2947da6b7ea9b2d4a6f3efbb70cae1968f2ee47b4b9ccc36e66d16cdc37126e929bb5a14f084cf88c0edc76f6a574dd6f6fd5323ecad6fb8c8d73e5be10edec732d93)
(pk 8 32 0xca615ccbed3f2c770dba3f257f1ccf3c62088c4b5930bbad58d37825b66fd37a917869f7eec735bc37cb289dc6771055b4dee1aa60eb544631e71f0b397633866d9665c255b633bb1f092a0ea2b4c24a3272ddbdd8ca0a4af6363b8d44ee39a0f6b6e24bcb01ba76a97eb0cab5537b0c34e5b591f573a95eeab465072cee86318ddf36d95e47356c41515a759680ed6b795c8659b98be5cdad52b78a63995d5b3cb2c9dc277e3ae1470ef84eba6cb0cb73ef729325c771caddf73bdcc8eb30d49a5ed4b212796260b0cee795cc73124a3f5a2cd6f50dd3744eab1dee4535a8e639556b7965d513f586511dcebd6f1fdbbfb1a4c645e77c1c6313104ae4732cbf5135e4e3b0f346a22f12d1f30afd0716c773e7b))))))))
(br 94
(pk 0 0 0x0)
(br 123
(pk 0 0 0x0)
(br 111
(pk 0 0 0x0)
(br 155
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 127
(pk 0 0 0x0)
(br 115
(pk 0 0 0x0)
(br 121
(pk 0 0 0x0)
(br 133
(br 151
(pk 7 20 0x15fd318a68f9360f41807cdbac53719665da605ddc944a35a625facee0f2193683a9d247d4f63cf88d3e739952e6354abd1f6b26f95c36a823a5dce97b153a42ec10a4d61a3f36c7bdfd5873acaa86bef68be2fd591858eeec9ed26175788c1e549ddadda9f55f50ddea0b49a7cc60f97ce769a3ef76cfa9f358a6833daace7266c72f)
(pk 9 34 0x5b543f1aeb14d1b590dd5da4bcdaa573fb1525f6654db9732da3e93152dfcdbd89747078d64769a6fa5c5316cb2a976bba0d3e5bc47f69359169b7e6fded3fde35a6c7352774bf18adcdeec17aa68fb8d5ea796aa42f596bc70587dfd6b49ae67b0a6ac3ecbf4c5b5ba5cf2c8e9b738bee377b4d6ec60c7a91f8680eb376d4f7696595c9cc13377dd602fe81e3df7b7e20bbaa536563da311b9c872f41a7c736ed8e74bf1268314d8e5f2cf877642b7b2bae6c9d18e6ab0ae34a9e38e6ab1ce568364eb9b4b31fbe66d2fbb33626f26b9b27559ceee77d5134d60ef2edfbf31956a35516d731ecb4effd9ceb33bbbce34cd565f95b1c73696a99c61f9597eef55aa6eaf3b1d732bb5b938ceaeeaa5a9f2fc730784b9334727a649aa42eed9adc3b27195df2fc2ee4aeddaac7eb24da1bb45382e5f1a4e5fdd2d17df314e5c5f9f956fbcdbb63d97dbb4d9ce29bb28c0f35858dd721a5fb86dd936b1c5b396576969ba4c0f69a3ea9aa90d56ed20e6d3fd62b99387eeee5ec36698f3739c6b4da0fdc95937d354c86ed4d8b4e58e774190ddb2e7deafe98eab2fcee9))
(pk 0 0 0x0))))))))))))))
(br 134
(br 114
(pk 9 31 0xa246f2b313413b7bb45e39d309613cf7fce6b0cc2e65bacca03f3e67dfde8b76c7a0acc5e17659a957b34a22e5efe45993ddf570e556aeaf194491d45e5729e72099646eb9b22c9b319adfd370d95317826e56da268fcf236637dbf8e81283c24a6b7f1d55bc8a55eeb653c827ecc6ff6f1570612021b7dbaea914270bb136a4178cf9d31fdac26d169f24792d80d1835b29b7294275221991626924b0c2ec37d375ee46d3720bb23772f223a8cd86cc8a0d730971ade651794cf3a6196b3ccd8532c8e93935aaea61f91b87db0b0d372330c65c30dda7522c3639dc047ea909698b979135bad8ca0a4f726a9623fe34ddcd6fff64d848bd45c970c05e42e2900f7ca2e30a46b12091b31865df578bc371867e3c81c274ceb62ef8b612b9464c61cbc68c5d9a643bfae54d84a88c995df20ab8d867f6b6593664eb7a4dc35ee9b31aa679b8cd609027de9944fcae9a65e507be2b9d26ea49433f38d)
(br 120
(pk 7 22 0xde980abd6f4988d7c5e9b8824717f1e4ae33591638d8e635bcee3985c6968091d1e5f9e529ac4c6b9b144756f0b97e37b5a5fc64729b2fa8b4d7bb6d16c92d2c7599163257235489)
(br 88
(pk 6 17 0x14e8f8b69bbceeb3b7f6b62131e7fb014a42ec8e14995c803728c475235d1195161ac6b4ccafec5374278679c92a1ece32ad)
(br 86
(pk 5 23 0x1bec2af4d95d66835f8cbfb483752ab1db6d0255d529b25722db1122b940413eb135e7)
(br 96
(br 111
(pk 9 31 0xc7610dc2ea276872ad93970b8c5326dc8c5b385e93067db18e4fdb68fb832f9c8e76f14708db4c1979519064cc876392527a4c5ea94de916f8bdf77198da55e46794eced34d11347e5beee5128c1b7614fee61c73ec6c834614f4abee5137f65f718fc76633bb4dac8376a896c9b6d8d0ed8569c7897287f863c76ab9acf36085d53661c396445e3d5da5455ec50679aa45746b21176890649ff736511b589f68cc37289a51179cb63b27396b77c6a3cef4f26df6dd8fcb45e26965bf6294fb20c8366bb61babf6a3d264da515c9a579677e1709a1a17b31db5921d06930b3da7e14e6caf47978b22ed3c218ebc534fcee57a30df197cc220e6c6f581b23594dd1075d538b67f645df35a8937064ad33b86cbeb3a79dace1f8a6618f2e7363ba1c83e33b45cbe0db4f23723b8ed8e1bd2bf)
(pk 8 32 0x1690e57c2ef9297fe5da30d59f706535bb692ac52438d63836ccf2c53ad669168ba00acc790c0d36c5b46ba4371a8226852dfa2ef93cb1f9690f5276a784df33f4992f77715ede41d10355dc871f91ab32ca3d729689a776fd282c978370a3cfbed85d6625a7886533cb3b3931ade933ba8baccebf3c906b2725ba6c5fdac8c55f7c615a7683122773969bb6122b23a7d891a912d7acc1dacbb6a26715f4a2c05f5375da8b2739fb5799cc6edb4ceee3ed16cd6a92520c172f1f92b1dc6a3e5fd885b0b6b4f3458e5be4affa43597dbc6801e88da787e1a20cc916a58bb0437deeeff94797a1ea7937a2514ab79dc9347d7944e9dacefe57b95f95233d11dbfa31b))
(br 54
(pk 0 0 0x0)
(br 78
(pk 6 20 0xe57ece318f352ce35afdda55d3ede1574fb7bcb2a793fcbf768c321cf305cbd5ea7879acaa4ec65881c2822e1bb39271254e099e6a64c1dafee517fd61ff7de72d)
(br 94
(pk 8 24 0x3b63cb91b3b8ff097c3526ab47d78b601d26745e47810db8f6b0ee9e0da905ff9d38315c4972a9e3625ef443b9b026e57baa4c6a78374cbf4db1467d8366cc6b7964beab47aaeb8c3353cbf5141f5a35eeab22ddf57acd26591f7a62a59da659462bc9f92fc5e309d0a4591bf6f2de632d826592fd06762fd869e09c7877acf2d62c81623380cd81873dbe933cf18e40e1d9b3b99d6f0d7c61b5bc37e0c3315ff7a6c5281a35d49cb835791806eeab1dbb47316d37016998d899)
(pk 9 27 0x7184b4d0dd537dd56af28fd944bd4885dd4a4f79186cd0b9c9ff289b8986e23c6eaf791cd446f927810baad8a2c0b9a6e44d8efec2322bcda898c73137e477bdc0d88c55d06aba41e1116649b79985c9cb0e575b4daf31a9e194d86d525a2e231992893c918c8e585444b19b936ed0235f18722613c6b2bc668a5d74e7d8dd5246c110624cdad301cd3bc88821045dbb7c135b34d8c4661123609848198425daab70fac1b01c27048ed7dd048de47509d5dfdc3252f04e2418ebfaada6507b40b160061b17612c5da1eee1b16c1932d06433f6517717936d74149e932d26e4de88ce9fc91a0dc1be39463494c69b4dd8b8c0d6ed0d8dfa0a4f1aadaaeb8ce5b4cc65a4a722404616c339a782613d1e591224d96a8a13c0f49da0de131893b9faf224385c3536037dda4860dbb51ae66b3b74d56511785ddbe4ab06ff674ed7240875e556ed3097965bfaf7f0265e12957e0eb0bfa0c4df644f249b91f854f06d2937026312f19a6c27472d6febf0484f497b8bfe355aa45ead80862c6e122cb25a6b031f6c6325af2a2461b548bda4729ae2e8ef88cf)))))))))
(br 135
(br 114
(pk 8 25 0x11f4c89cf3b4c2900da6a3806341af3dee69b36abab62df65b76186791399729089ca729657701b4ddb2329d7ba7c1f56c537185996ed4d882e7196796579b8e7fe2395d13b76186cca9b1058c9be8391acd5229bb96fbbe65a384cf6ede7197361ad2636999395b71a6462f770da6d6e148ada8b51b39cf2c86ab02c36ddfd822ae36995dac7cc941b04a398dda365fda612c8212dfd279ad5c3afcccb8216efa0e092a55c687cd943351af79c5771b9c2b8d9cefe472d9b150228b865f4daf74f995db73cb4475f52db58e020115cee65d4807af02cbcf331f7663152f76538e6c73f0ce807b4475b35bf96c5b9f9cb178667cc7732859f75e31a528f9c5)
(br 94
(pk 5 18 0x2acca03a31a2f59945a62619b1c77ed1dce806363be4e5996cc9d7e029f478515)
(br 86
(pk 6 13 0x6b4dfc41dce2cafc55a78609a2658adc7fbc8f2fddabddced3231531f0c9a690d96c9b0301)
(pk 9 32 0x3cb09161a3e6b08daf4bbc0b89c33dc9558274d56c033a239b5b9c344ec62b8a5fb38d6a72dc2dcf52db6a3d36cb0a5723639f0291b4db756c9a2b8ab6712d25f80c09a65b0efa4575fa913960ba495ca18da4ee9492c174e5c7c6c87ef302f9e01d7851572af485b767dd795f4f0ab0cd3827d8fbb72691b8c7e4347d5e93ef0e86c2ab663234d9f7a6a78da494bb8efa688d5d379c7bb548aabcb77f6b04929b76ee3e2bd3cfe4a6dd64b7b2249a3e74863aef7d6c12b70221cb712ce23d316c17e91b4d91f5cc0486658a6e355a6e4677db829776ec5b56cb2d31da22305c7d516e6771ab6db51f44e8f010d859c6fea2021b16d37c2a8203a99f2565016cd2d3b87746d631db97ece5389a26077d202d68f57a8b4d9397eb992b28779deeeca19e4929cc68f1de9e6baa2a09aeeb7b1dcf3efa65f0a1b0df0b17d7e83928979c659f27d96a0837c3196b4671309bc9209da135645a6a8ae6361341756f3997ee1e68cec9019aceee48a6257ba3ed332c2696c86135b815bb578fd1ea2839b67cd3e4d47c95a435df23ebf34d0c5ff2433022f0055f8c69d4abce875db366989c699d693395b252c82ede058946e7))))
(br 137
(br 114
(pk 9 28 0x21824a60bb1a0cf29480ee730b59bb1982e31b9ebcc23f2f30adc5e6502513201d8ea27b44efb79599e7e7072b2893b8bd6a328a6770be10a432056f44b7dc3548f297fab76097556d735bd6eed5eed38317b9795d8472abc6556d62fb18be3f46309b6ad8ffa9d64df7235155fd805f674681f7576dc31d54bec86c7e7832fc85223650cd8e77c232d1699d665126fcd614f0f51d77e4db1d3998351a4fed065b1cf983fe5ac4136c756e3f7691a89782ec20568b9d4c36aa4b7db6ab6468780e19bee3f289972329db29ade9b98792b9a2705d0d9cab6634a441699440944bc656b049924adc1744ee70ae9ce3fe78e71fadc8ce7d11d2fa4f17acd13b2c2c32c4866392f5176c74291ce391ab717ade12830bb866b6ec08a96585a5288b54a7e6b54d26fb9195)
(br 149
(pk 7 24 0x473306e390e54ebd26fb2f9074fbe60165d4dbb1aeca73b8665f4986c16b4770df7e16fd6a3b02cbcc239dee082161be29b7e03996ef4f96f99e8867d375549ddbb57924345ee31cc761dc7b28d3a20b750a5bb41c5ef63d96c39d2aa4c60b1db1c399e3694c6c7e376b766d8fcf9b4d077ddc8e4cf6e5b95)
(br 109
(pk 9 32 0xb5d8348f89dcb7e5706b64ee6271b413f60dac604ac317969ad6fbdc7db9025ccc633c136e2df44e4323dac04e319c5cf6493594568589389d4552fbaf0beb2466b7df7c5a62c867b76cd8658626bbe799175af9e1ee3d6e9f73cf319c4abee502089a2edaa4172f1a230f3af26d07dc6f2b34df04d4af96a27cd6519a432d1be2098d6e29ddf63a8becf65a638d16c8689c1276ca1a6b2a6f9ec4bbe631cc7689c86735b3be5b3e06b1d48732f14c6692537da6cfc67e2f712729f06fc7f0cd3059dc530df59116cf62f13441725e70ce33efd95075744e5176d5283b1cd67ccecdf97b9daae8e62d80b4c535ba18ca396f6c61df0f085b7b49b272b9cb3b9e596f86626b4d44e3988244ec71e29fb4728c630391f6f1655f8e24a3fc8c76e1db8da6bdc5b6509a53adec2ed2b8e56408c77b3e63996f9c98fec8f6b0591635917a57680eb732b1d5efb9f28c1ed4b706d8fef15c398e51fb76e52603b1d85ccf15f2777ab601e35484d5f0b806e646770e637c12576715b8f89ced97dbb7682f1eef2b7c646058e6240b77ad64ea9b781b31e5f552771ac8c4ec60bc26abfd9697c8c92b22ef8731be0398dad6ee7)
(br 120
(pk 6 26 0x3cb185dd545290a5e76fd5b41cb7cc7bdedda68824df320b4795e54763286b5964448b7c273de1949ab577ae6b78e6395138bd4467ec12ee57)
(br 169
(pk 8 20 0x15354a7cdb0dbea83308d024ca9fea75b577d4f5f1b6b5de192f99cb51be45c308da93318d5983e9f7785bdfe5f32a6176fd3e6527ccb52ef498bcb42c0b12704c199c5fedf36cf99686b90c35243d4dbf1dad4b2fb9cc1c3902090b328ec1cfd49f08bc97aa4de4e799779d67fb618c271d060b21c5e17b9465a9374c94e733ade89d5b76d378e6438e5219c8253e4399178ecfc30be605ccf64eb22015f00d6c8dbf4196a9473eda09298edde9330cfd1)
(pk 8 26 0xcb35267739e8872d73eb78a64fb19e66573768ca24ee25738c31ace7af591cfd4699575193f1ad1bc8ccc2dde610e5cefb817699cdb2e5329f86873f532b8c735bd787e19f070ada907059783fea35c7cf81b42c173fa215ef0521bd52b741c168f39152dfee8c3f24cd64397c5b3ac4e13b42c72d6a438f0df77c5ea3e568173b93fd6670954ddb592d753a9f91e4b0d0cf687e8ceb0916d6e538e765b1cce3ccc37cdb77c87e431d4c1cebef11f6a57863927d8ed6b7882269dd84242a3adac542e7709a91cc058c16670e5645eea46f20b6504ab857bd07df863c2ed8668ae67707caea7b7e8f57815ee4caca4d6f76d57556a79dd84af6ad6ea1a2b8923059cf06068bfcbee6d965562cc792a7c293941c7eef513b))))))
(br 131
(br 114
(br 99
(pk 8 26 0x57b8cbe1bcdb4d4163a6f70c86a99f8697389cc58c5a27a920ef2a7c1a49ca973318b44f825cc9bec6f60fd37ad41d6f0da41d532643172a537c6bbc770c3f0d54f3c3f653a2d4df4dd55989f3a7de6f3d83e795566b4a0c8874ccdcb52234e5354c86575bc1a5a79486ed87f527df09c3b354c37725cea8375f05baf4a5cf1caf1fb296ba69f0fd8e27a83f505f72563adfa979d507617dc241fad84dd4937feee472b1c5334c6d18d29ccc37219f7b7936beed8d76ecaad269f77cc8a93f190bee6bd074baab77c8eb21657c862091c942e6ec5fd6755aedff1cb21e7dcdd94fa83f72fb6e439edf5d849db4deb30f837ba8a435b976e376cda9bc24a9337334de521866aceb5b49d1)
(pk 8 28 0x7fa7c6326507df7558ae29691b352dfa526591c8c414fab673ce790f720d44e26b7e9bf93d4a526577d72882f38e5abb4de5acb7930d32cbeeab796f283a6c8cb537d13996a56e936306b79752b712fe09ad606f58b6fb91cbeaef390c7288ee4b4397d71396ef25afbf1993a6d522db873166b4defb8c90da5e51913c98aba323728826ecdddca934dee18cbcaa59609aae1a5ad2eb63bee298e533691ede6534ffdcc31d7996f2394862f55b6d191f9ad3eadb8cf2412e5652bbfbd9d6659c623dcdcf31836de13af31eaae516f517973f29f79c83ab88257e4e657dce8871cb39426ddb4a7c65d6b94ae89c5b233949994d6b78f7c76a1d5b0d728d0b6dd185f562fc4e592270b7c95bea489f496ff38a6e310472a9a4df776cf2da95c655b79218ee1))
(br 105
(pk 9 26 0xdfb4c9b64e5b6ab98e4736981dd9c6010ee3f6a1d8fd96b79dd537f5cdac134efce0d6fc1b57043adacd87605a6398a67732c5eb9a50ddb5b4cedd41f1f9dc37dc376e0e1d9ad26bf37ec9d73698e6744dd4a0eb36328952c3d474b3c13197eab41d48b1ca2efa47276feeb786e6b3ad4c750755bfa4d7ca29b166d76ac2838cb1f32d1876eac26116d7b1d195ea91a49f19735f9072f59b9e59a4c5ea9657f20e7e2d3097d55170fbc2d7273b32d29233cb2d7084d1be067e9b9b86dfa3e8e4d97cb475521a6d85c49ce66aad376c73318eb76dfb6d392f8fed6bcee796d226328cbd62f692555b861ba6e7723a0e24aa77c977e57a6d8ce661298e6d5462fee9355bfafb04ea02bf08e34e955072f2abaa8b2875c7de77c7734ef0918e0f1f14553368ceda8bae91dd548c83bca553b37e5f8689398dbb6da5f9b1ccf73c671829776537fd4eaab86d5ec2da232bbf5439ecb547ee357aad7dfd071951817758a63b02bf70de759)
(br 86
(pk 6 22 0xed845e00cd8b8bde5e720fa6e45b05dd74af70f7324863af609ef1cc7d13827ac7bdf8bf5923)
(br 149
(pk 5 12 0xf233a90d1b753691043f1b483afd7355abc9f4a93)
(br 107
(pk 8 28 0x16a2d46a89cf4af276b79530c817196a0ebe2f8997e4606bc9e60e3996a7eb4cb56cae32e33bbfe4e12b9bbc3be3e47fad4ae6b7bf8c8fddb23eb7a306810dc94412d64cae2ff0cbf32d8c65bd96a79632d954b961f8d2fdccfaf1ef8c7bf2573b008dcf3530ff7629a0326329a68131baaa6ddf587eb7c0de4392d497e5f510175ad834395cb76a9a30ecc8f65172e0e71cdc32f912396f37323e6519b796a5a9d89cd85a76289db275cd53724d96d796a8dfc64af3e077d6fe19720507790991bcee1ac87b1ae3136f236aa643a6fa0f521b8822f2a7acb4a97976ed52673c5a8f8aecb52011acd64e47c4c8ff911fa96fdec3723fdeb99d85a76121bbb64997a0e5f770ae7779e8bbee7a6fa4c65a95928cfbfd5)
(pk 9 31 0x5e69bd6a8fc651ef60df2e35bd1397e4a092fa3c92df8f7d46983522cafa4c59af34cf68f54a274dee669816eea97ee32517cc8fc9b8fe8863af0bfc87d9404e15ccd31a5f349dca6e4ae3515a19555c3125ae4bceef208cbab7f06957bcbf104ae7b3b17ce7b04bf77e9a3de764edf9a694aed23977bcee1a3dbf2bd9882693b9f1855b34ee6a20272f4a6e34d8431fdce5a6fe595c944e4aa2b46414b4882fba3d5b6fe7c7222eb1890bb195795d8cba6b7e20a6ee4a2718c0d500a7eac9f3b00f184c5f2db793e72dbf1fab6ab319cdffacf25918caa7b76c34be3297f979c495e647e76e88c604bf5584caa76feee3b61b80b9757597e2095c13a60e18dbb75723f76c947b5f5586e5fa4d0c393ad8dd40765124e453016979dc31a0db1e208b57cbf00d154c5f8f62ee1a51967c3706e7341d569bcd9e7190da51eda7c410dd264a83abd566320ee6654f9095c9d46a8909d698cee1341d56935f06afed43d87e4ee4aeae4a6eb4cb2c86f9ed6f2bb1cabab9952ee8f3da6ce5e94fa0ee1a3))))))
(pk 9 48 0x1565ae31dd527d44f5669b9dd5c375b9ebfa4728ddf0fba564b5cfc717e9eaf07e16730fcfea5b4df4d2714c8ee7376e186f6957b5acaa6a921c070095c3dd53cf41a9e4abe9b80b5faa016516c32dac8e70dce6554d4f54abc2976b934cc6c71f995f64c5586d03db37ece6d926e1a305fa99052754754ddb5586c475283698e6ed0b8d008e79182d0fa5a69f36d06177591ce74dc4a1a1773cb7ebb406e96b4ddd6b7d59da7349abfecdf8650b2b9b6e786b1d26a79ced3d2e1afcfadf9955b54c1a027968faac0a4b5195ba976ca9dfb8602e42e0d549905b58d7c62d8fabe4672ee83499795605fd3a7d3eab8cb86176fc53118c992fb6fd1cc6b78160474cb17a7cbf7b1c665a959177c5ee1996af319b69b8ab77dcf0264d28c7396c5feb009eede10e161aaf17ab6b786c8fe85a04ea0e6c32aaaf76b7195b2f5cd3eaf1949bb5a686d37238b6b7bacbf3b8e6631d69f7873aa99dde5939973719ec16ab4f98ddf6985fda4d9fa4dc32cbeddebe7717d7efaeb6ffc76c2030909a8a3d9ab5))))))
(br 76
(br 212
(br 152
(pk 8 35 0x1a62eab73cdb6bba9648ce7f9291c10ff2d13b866dbac8ff85910bfe6dbbeb78ee9b3d1f3d99415f4a3b52d60c76a28f6101accf50709a6c259a269363a26fb71d698497c8dbb66b8749a547876fbf5335e8cefb90dc60fbf90e466b4fbbe93d530dd27c33f92ac8d67aeb665409a030bcd33817c6e19da690b17c08902cdb4704f59c31def608368647ed45537888396a023b691d1dd9c8e949b1241fa8979e9f12acbf8950ca80cfe3611c77fb92c2ef59b9e2683ecd09849fedc2f7e05ff8c30f749e6d89ab573d9ae192bbe777581bbb7c5f0b0baac86b773ffb91cd06f23a47514da3d84061359a0e7a123bfb)
(br 160
(br 137
(pk 7 22 0xb23b6d11246a9219ecdb15f1358d6645b8368bb9c336fcf78447339d86477370fc8d67bb6e30cdbf1db1eb1aed4326b6213ae2a2530ad7dc5ace1608344d607cab906b86cd00545ce3f1731d1aa40285f706e27595c5973eb836760bb5da6a26b7b5a87ee7ec2d0b8b7af08a6771f8b642b73d8e4a8ece81384f5da03ba92b86b739cc6d71983)
(br 131
(br 114
(pk 8 26 0x1561726d75da6f6da534e8633f5bc0f1ab69bdd76db557db00f51ce92386f0980e2f2255f9f8d267a56fa9ec14dcf4cb7aac3e3ace99985cb21a475ca18dcdccf6935aba90e1369fb8e4edd53206a275ca9bde73a47c2463af59db729bc1f4988bbd6428c47f7724c372b6d11b0b969b512f22b95f7753f1bfe3ab0ebd0fed6dc46c202db44832e5acd334cd7c65956cf61a69f589a3963db596b76333ac48d63d63aba133f3b4e3cfa76785c4aab475ab0f9)
(br 104
(pk 9 37 0x991b99cb77b7724a756da6ea32b3cb3fcbe5aab767502e338d93bcedb3afdcb9efddf72537b2749e2986e7735952ce0487dbc64073ae390ef244f5654b77443aa7128b8ccd64a91a54a30c6b772c9a3b736aa633bade5ad3131684b16f1986ef86e7945a34796ad449b4a172c91da44d933b087498c86f29a039ad825391d6f795176c7e7cbaa36cf98d3b2c83e5f7a013b96c130b4e918b67aeaf3138938eb6e3f2f9ebbe93de477865cc5df2d5bef0ee223066266dfdcfc8fd54055624074fea4a6ae601ea76e19ac247316d370edbb497c56cfddfa62a4fddc775b87d5306f8e32753b97c87638fc30da706fc369b4f92a64c3337dd37a6e398b7557363bcd9e4706e0356077e66ca6a6e02776983e1b97c8fc62aed48e514c5b1ddcb191db8dd48eb3d183775a25906fdf15d91ca76fc76ab4a145a7db3b177b)
(pk 8 28 0x75e1ef1d09beef2398c9dc44fd75509ee4b8c577bf38c679ded611e1591dc8218434635a535bb55bee461351250bba8967f96790cf70cf4751f1cd89cd6c09c2046b16f3764e14ab6ce1316dcc67c201f9664e530ef1882462dade77319d875b756c1f61792354d564a934db3b86f968e69a0ed52499d57c1a8f0db877f7eb197956caaee3902f96591074833d13b8d5b7cb499acf4754e05eddf712707c8c7526cd24c3467ab64d0b7b9673251f0dd9a17027bee64a618ba1d19e1def91ff396526ad9e7026177a3802c2e78670d6f77b58827ba630a89cb1cdbf49964eed3177b1bf7b39076476e7bd279d0ef239434657295272d6f47dc6327779008b97c26d61adc98e8d53017dc8756c65e4261f0ecd6b3da42e35b3393b5)))
(pk 8 31 0x42fa021b92869ebee6385a6c863a211c369b9d36634dcce75de0b2f84d4804f5260973bb844d376bbe1a54fd3b969ac6c1d17b9d0d24eedfa94997cb2066750c268952eb7d59e8f98d360b012a5e8b6ef3bbbe09590d5eeaa8e1fb1c340b31969099c1aef87de7a9b7dc7e1b6e2d0586f68ae3f93218efd8d1adb3cd3790ee18b619bee93238b7dc369d4a4f0dc77fa03e84ae6bf79dc226db9c0f9523528b3d8fb20d590ed111c2d18b546d717961418c9c85cf63b)))
(br 168
(br 135
(pk 7 21 0x3d3eddc2a8969ce0b8e59f5b061fd97cb487515aeea435a30116d4429dc2773719c6146da6fe3f3eea844739f56f562bbe8e6635591adfec73af9f624fb738090eedfaf968f826cf5ee73da692dbd1c739e96cfaaad65a04fd873b6dafda46b767025bbe697d9454dce28588c236a5b95)
(br 137
(br 169
(pk 7 24 0x6ce629bac33a60d9da0c298e6e4d63193423ed73f6a190dbac7626a0d6a79409d95b8ea9a4f2df1fa4c93d26a982fcf349d7c7370d3dd7b98c171a26803db5a33bb8f7be639d8ca8ceb6a76cbe3b9f05decb5d82d0753841b00b9cf6575e444d4f89f09059949ab6b5186c76b1da1)
(pk 9 34 0x11e4782f2667288499cf6958463086c749c7f7ccea9bb6a93f231b63436b105279d7bb0f704b761ef6c9f33e9c32bae3e8221d58c7da89cc772e79dd9a1fd9175156176c1b4ca2d9dd263f610b167f5a527c8494b5105968b5c2593461b23b05b3984d6345910b33b5c55840ad0253f3bc78ec8c056beedb01785c64cd379871dae1bdc33936c9454435a9c92c7cdc35cf808f7c6649f8305391e367a6c89ad344eb99ad1f5b8e30dbf354ab689cd972ed759941b9f751b41730cee108da1b7e6191bd67b7e7dfb41b67c619e66cd036244b8ee7baa4c5545da519f194bdc09975d9115dec39264b77380a173d41396770d253918706253e6e18651b46c86e79dc345b3da4d68e51e4229a653333e67749b5dd461b5da8041630c0723753bbad6e7b2d3586f09c632eac75bcde5b8a9da7a4cdd6535ae03b76241b6666727ed4e5d4fc61093f15d08ab7e6b5cdf98082e65b6419ac542472e596a3412f4634a75b9c12ae71a6f5a810fce735e104b8e7ce3d4584cccd60237df5f))
(br 131
(pk 9 27 0xe403e76956b5ca2d7fac70fc8daf1e4de4a03b1c845c3b2354d58fa7db9a7c49f5d63f328db7ad64f9cc8e6718ddc47899d9c7a633c7c72defc91e2336da689dafe4ce9bc94ab77638ede5096e63bea1d62597ea4f55b9e9bc2977c2e43a3d3e9336dd58eb4731db4ceeb72fe1089d0a56b827c91f8e7b33b09ddd477f73eff03e109ad7da61a9baa487fe214601722988d3f44fe7303e2601c28f9dcce3b323b8f224b7a13b76ea254bb9f347c778f1ddcb21c3e7d099f03f262e6b5da35f1deac9fd73b604771db6d0a5ae3998ce4cb4cb7c2eba444f1f1d66d85c37f2169f2c4d486e177ddd95cc64b975dc8ec1344eb6b00c4ece377fcfe76d284edbcbd0b75cbe75a27a6b0eed977cb989765fedc4116e3b42e1a3884d67a1736d44beeab7131f331b99e8fb5c411dc791ed30138edc36734e585d63275fffa31aa4765bff392e7d43ba277cbfae8fbdd5)
(pk 9 44 0x10a7cb43286b790e0e1f9e35d58154956ca7d70ede64924cc07009ad52ed2d5911cdc86dd4ab2ac085af8d2bfdb1cf5f7690c2eefa7ce74dfec5f1a938a6491ca475a86d02f9e4a642926666d01cca9b9df4c2debe333e19f4a742fb9ceea64687712cc90e3f06f577c02dd9a4eebb73c619243643a6e865a55e1bef5c0b7c5d5216e1ba96bbe4773b8cabb7bb630c070d3286e4c3f2d8ab6b8176fb86dd85c35dab7937f6fb86dd9c3f6ad48ee314ccad264ed70e1e77f4c99af968b60386c327386ade5aed0fdadc8c376d26eafbc7758ea9314db698cbe3c891ddbeddbad5753e5cd95bf29d7be935ad45ffb7193f522fad1cfa61b5bd1ff47c0ca164eadaf75bc72836045311e39645cff3f9f9a7b47335bd9fedcfe2de937d993f8580aad53f4e436eab783156ef96a8ff8b69347cf602ffbb7c9990d553786d7ddf62d9940717127ffb6ea10b9c2eebed5ba0c45e4767a0309b0a8a3c24db))))
(br 202
(pk 0 0 0x0)
(br 192
(br 74
(pk 8 28 0x651fad1d6b8ce04f23f32f57243f8f768cb8dde2180e4225d719734411d7a2b4866c14daae92f8ebc96b867b608548da7ec1197decd853ea9a4c3a5bae3ad48ea7da5f7a719be63dde54cd8b5d71cb35344c8937378cc5a12756b0cc1d83eb74bbd3e5ab917edc4d3d836d10ddf723d5109d57d9a19851d5487f261feb9551de8e31d7dd56843dc4139239947cc75e8763ab5d98da4e5f70a63beff557d914dd6766cc47a17735c2d12a57351ea3ed135995ae9b2136c19fd275a1d199d90b3e94a814fcb5e5da3a0309b0b1d9a6baa7668f0ce2cde0a64c731d4b04074d9256ed2abf611308289393582b0a4c22123f66ac88d9b64901b6735852a917ec1045fa0305830b717ea381761fca4571882878b84d36d2aa1657)
(br 135
(pk 8 33 0x975c3a6bf5dd131c7fda1fa1bb61f5e9f8a55ab129966c4ab4e3fe8f16f45de9bbf828d609469e6d9ce79437acdda7ae1aa9691cef34cf349cdb31bbcd630c53573d1cfae2bb5c68f2b28bdeae91b65273b5166b8a24a955219e58ffb0738e6b78d92a6e7a6d98fedaee369aacfa7b6e2d850eeae7415ac93fe35d1c0c1ceedfb7faa553ba4551b104d614ee39bae8a7f615d19e365a689098b684f698e999929fa7d492a7056f9a7dbb66ced18d13fd8e9ad9c7db4b9fbc1cfbdc58a6b760b8c0bbf5d7433cf54e559e856986c242b86f49e8873f24aa54536e37179ac133b296e739967ca955bec956e1214fb0a0417e94e5be268b68f5a161efd8683754a7ad1115)
(br 137
(pk 9 27 0x11e01d7c4b8e7190dc33386b976c4b5631e13e8bef4867e2f8b8cbf7498943f7bae59136c869b80ad1eaa45f54a52a31d371dd13b90e0385d6e9f32b86fa7cdbb318a90bee741f9e825dc07ea3c3f5a092a3a3b31f0f51f484486c86c222c0173f5a66db6d149d1f21008b8fd3eebb2f834ce2f8ba0c844895aedb56fb1ca9e1a26b1263552b33d54fafd8340da17a83ed14d63928e6fb9b6b743cfa12b7769f99dd42d134463893581c63c233f6d263586c956a039d708d00ea27b5231d7fec3dfafb7656ac75499f2aec3fb28f6ddab229b9cbbc124107c7cc5cc7cd43c03ae268e7faa938b76dae7e1527e36d754d37083f5ccc1683e1712e33f2a6758c39c6cf9937658f23d3755d76da6e6780a8a111e7fbb30c1825c785dacfb128baa635d9e5931c59afec73908b852ef3286b429f6743c945b71990b)
(br 131
(br 162
(pk 8 29 0x4db92d4b5cac2769370d3e56f5c12b7cfc1ffdb33b6be24cfedc5b286946b0f81fb6437a6c5b0a593b868f9cbada676ecba9edde20b048776d66d70d2fbe9d013521ab36994d135c34dd53ad8342486951f104872af576c1a378775c3b3e04a50d3593686f5f1ac37adf27c633374fef5f9033f2ed80e1bd44befae36147c411550bef5394f990f3d50cdc6b7886056eed887450bac4d6b9a759a9161104e424e9d951f77)
(pk 9 32 0x54b8b6ec872a6880fd495309b375da6f609b6170d55ba7084e8cd9a6ef5d6966794860f8ed28fba5b77f0f2e4c7a907dc33c9f884d676b736d691c3bfb86eff55260d6b92bb243b04ce3b4b8c7e72e191c2eebb0160b767b7e6c2cd0dd26795f72536c075bbf868caf8376c9d6f931b1d09bb72470104e0c7bbcaa1fae556cc656cec685d44534527fb8771e2dab0dddb6b97c1bcf7fc5f6935a6f3386f1d2d217e7521f875aeb73419ba4ec2dda3e7b66acdc332598e688175f7d692184bcae18c8669447f6d6e2d127b6b97dd912d9e3f5042768f2fdb2860fbaed6bb49e1749a3d56790d3f0ccb4537597d2a8bb65570c49556ab7dde21d2d72b6aa3b2b633512572153e4f6d603f41f83e5f5580e19ade948716c410a4537786f1cda57303fe5d672741dbca0fb8dbbb71f52fdc2b627ce116a6f47b0bee933da9a03ba94a5f60b76edb5d550999b26c5baeaa42a2ad8080e513b617dd8efe93387327b9f))
(pk 7 29 0x2dc376baa6c73a12d4be9ba95baa885da1b70c2eaa9bae7de54dbc025b09435ded7d6473abd8557b49b86b5a96b8478c54cd844e8d27e8323bb555c6d3770e70da0b4dbb53736c92844123ad56f32a0dde64ea325a0b720b8ca6f16d8ed30d24c7537b1d36fb0d94b8603aa9c97feff1d80c26c28f513d09)))))
(br 120
(pk 8 34 0x8fbce7f870ff8d55acd5421ff366326f1c4dffb9d24ddb8ede474730980d84d68f3d7d09511ac751ef202aa9b2ad10fc75530dac639ad41b5dfc9e78f3c8dd2632d303f6eed91ef233c6d7517dd561971aaea316afb86e39b4b8df7cb5dbb69adc7eb994edfa6c76e581da4bcbb626abb7d1dc961defc9bd73c90da6ed8cd28a6790d56d36970c74bfd5fc46ecaaea4c7eaa43e3a116ca14d8cbab4addffbc5ba6c36d59a576c1779adbf72194c70fa6d37f26fdcadcf354ee24a81b66d69fcbef3bbc747639a3c64260361359dd4425f487ed3e8f9f99f4bf8e54fec369f7aa6e511988dc8a9475c2aa2942f9f9910f8f516101dae72b42a745)
(br 96
(br 114
(pk 8 26 0x1b28ba122286e4a0fc6693c3fc125c5a566878fc5ebec3170829ca0305d70572c3bd6758862f91062da98748c22ad0511ad55bcba9f301fecf3574146cadcd8d7c64938d177104b14a3103e2a0c2e86c0bb3662958205db544954886f3f05b7b4c1b3af4c42c4e0ff082f969bee836bbab1c364663f9b48e98a57da1eb3268b98ab371a11a06e27aeab37912d4889a0a56a9f191ca268a69dc582d5c02f08256fad75296b8ea2ebadf766ab632fb14924a5ad3bf)
(pk 9 33 0x2b82393c4867d38e5fc2efc161e491dfbf7f63360a3192bfb77bf3b053a7f671d3b7e2b8c2924a6c958bf99c6cdf8c9fec748685423fe15363a517f1bb95d6c9c1cb5ffd2613ec519793ba8896c9c296989cfe155c777fdfda817edfe0c1588ca3c16197a57639bbcb59b337496a46fee4b5620582679f12915fd8a1e494f75b868fb15c9fcecd21b2489117428df910e9ebecd7d740c8abb48a98c769f5766c305ef6099f4c0616c242b480b16cc163cce79b706d1b05a20a0409edcd829d36c14161e6b36dc6494d8ab48e99c064c1a175df606e6df7fc06b477ff55d497f197dc1f1cc72c08d76c73cad5ee3ad300934337364e5f03e07d25bfd23cb539bf775a953f859ffed667f9f0da0c24218c8d17f8ce3ef00db8be366b82c373e2a3767e0b198e8a0334becfb432f9b61b28a9c038ebd0e9d4f295cd9380cd9de9bb7894498f1f8a1))
(br 72
(pk 9 33 0x19f4ad5de6dadec72155a4c399b49b5cee0f97dc355235bdde67f8e88f8c719c9330a48e6b699bb7791da0cf5451e03617584df4339d87e1daab5e88caad377f795bcf2b7ad6b1c8ed8c6743ae6359cd84532dddc51b7d23babb1cb4f79a45bb8cd3b76e1d5747b54e59dae542789a298e6776b8c9cec8ed5a44d733aab60f96bee9baa999133e71a966fe569ab94ed56b72f9aceed7134094e3d4916cb70e9ffd1290f1c9b752319ef7f0a6b3dc69b9dcf2db6a3d5639bf98d732d16ddfe50952de05e123b8c293e81c5b75ad4862d30fdf261b723dc9d528ee73ade723990b8cfc1b213b0a66b7d9f1ceebef0bfdbefb05a4cc9066bd71c9ac68ee54527c846d8a432d4982d5817361f817f75c43fca27a5f7589a14ee934a39d563c9b0aabc32a8168ff6719bbb7928277b992e1a3e2d9fd0e21facb7bb8aa074f9dd7bfd01687931dc852744fe70c3eb46ef86ce8c7a46571)
(br 60
(br 104
(pk 8 28 0xfa1202059901c7edf8a0bae0a35e73d053168829d8fb5bc5ef0096d540a246c14e80da4269b3af1dbc4c75d74aec9253bd1e7e3395a68be37135730cb8dac530ee6e71b39d97197d446461aa94e6a4ed70d6988f3b75513f2d14d8e04295b0164e3272ddc7712f9cd7728efa409d52dbbcb9aded35175559cb338fc042892a1ce3cb670a4756dc6df865ac0a0c55548c36effe2df18d568dae8f18de8f5b647ca9671cda4c03b1dbb4a250fdef0c571)
(pk 9 30 0xf3363316b05d31440bf8ebac26093bf17f5ace02f1030537e2d12c4266b31dfc09ff498f7b386c7ca34c743f0c630e7fb1674279a7b3cd27f67470b44837fd45c919f1aa6b9c98b5bf30cd5b269e843ff627fdf98819ad44fb129745b2cf9ae19a718b33c9a53ab89bc423f1776fc334db194eea0b5eeb99c805a63a541be41a6b0e514d0fad9cb082c5311b051acab4d54376f185dc86d37d8ee8e728f0980c14c83790c066b14a6c74140b4b8d55821d230a1b24c965bf8b86ae0e9186cb71f3fd050521fdb8cbe0ad605a277610972131d80de536d21b66aa8ebfc18f94948b72912f4dc5b8d826b2d74d933ab84d933ca22edde539a731f39442e98f5d248d6ea46f272131d6095dbbda5366763d6316494c2b8b060a6bb112328321f86319afc3395ee0b770371213e520e8ac4d9699f66ca724983c37798f9c73d74aec0defea21b186b32b8ea0ecf6724e0a0b5a0aec55a948a6034db484c5778b871f189ae1b4dc65a745f298d36e1babc9ca0c3785d96e681246e375e216f9d7d91a6eeb5702ef731b5ce5e437a0d0f2daae7))
(br 36
(br 216
(pk 9 31 0x1dfac1229ad0f75df86f24165270d5d969e6c106bea1e1b969e6c175b304db563d3894ad47ba84a6d3e576e2cf343cc305b94fbe73cefb98b7f60a52df8495da7ea80ba5a495aa13ceb8d751e18736725ac650f0513f5292bb2dfce6c371ba70b7c59f1ce7bcdbee5f316798e6d301924574ccd4f71697582e9c268d06d04f2aa74619c3576bddd5e98858f82c624625a57b84d84768379397f068a6c3755ca8fa3953517f62130da7c24f4aec060b47d4e2829f63554d8b74f78eb397da6e43751ccc7c229682b580c140b484c14e8c815deb5c38f9f30dd36aa05a6cf2c0bfb88c5a69b8528339aafa5aa77f73827be2a77f31dba3cb4618fbc44c140988b617b7c4b0f00ec44ba96e5b808fde4ee39a529c24b7e32a1e8a796d2eac1250dc8709bf858c58e94284694b7e4869518388abc98baa5a21e2986090bfa07c260ee2b3d6a2686c16b75393e28491ef70db15d5f763668475325de5bd65570f167)
(br 204
(pk 8 34 0x1cf061ba1e6c9068e57604b9c9606c51bcfca091ee4a792c2552784e4d0e73f7da1c3ad8df61b01694c8b163173d545d60b7e030f1d8df6ea038a3a7cd54175c187af88afd0251ce40715d55522878ab618ebaa157126a1f6c9998fb892d828345d1a009df12bb1d41f9c35c4e3d38fb156a6ff92f3a9c1a0d42747615501a6cc7cee31eb58e67d73ba79ee02da9cfc90d2bb3ecf76fdd3bcefe39d322b411bef1dc386d4f3d60a1e61f79f61cf8d57539793d427158f824ffb15ce9b24a2ebceaa3edcf88a8ca7ba13bead47e4a7a62f3471e2427145b6a328798bfd505738b515fd4ef398c7e7c2df1c501df67cde70d0dc94f5fc0a8cd77b896e13d39f44c04ffd47910deba86db23d2590e5a543b62ff36845a79f17f0d2167)
(br 240
(pk 8 28 0x69c39f78accc68262ee62d0f049410dfd6fb15d4b7e941e9c09efcd1a55dc7c70f5567b7efe9b62ce15b9411e2e3fadf967b3af759a3eea3cf5ad55e48eb15fd1f83282e9d4e0f58a9fd6c1cd6956d66df86c05f4ebe4a2ea1eaa8fae579e7c41ff1bfeb2d752a5ca9f1484ecd9ee1aee54f7554d936d4c4299c37a0ca777a7c3adb0b557f62fb6ed56f23163dc2a7b89aa70dc52cc455e9691c2976638f1157941bf9df920a2684c065a34c5fc57654289a87d04c90d788b618f8c3d4b6e55732b63566833b8353dc5fa3fb14ac143cb4c9551eb167fb5239dd67d381228585f15fcee5a306ae2b9acfbc79f1150a26957bd6a0bcd33a1)
(pk 9 39 0x109d291cbeb70eebab3d6bae2c291cda4c912d1f698483fa09dda5fc250f0bbf60f24e4d5059ee4c8a6c1465a69ee8e1bffa5bd6c49a62065762cd6f782c59e47d6beee1c376fd92feaa030591fc4359c1bcc5e686c0bc93bd8aaf582e7c36f1005ad9afab70eadcd6ce12ef2a3ee28e634141a7fce213d989a14060b16e29746b3653e12ec7c261b869680ed792058fb25bfb94e486b4a6d549bfec426fa46120b4f72bb79c17bd4e08ff5a605d55ef8a7c75e367a0c3798cc9392d2cf2d1ccd6e494e7d011deb70e2bfa7bb9c36d0980d543e04d5c4553663c6d3faef6699253a3e398ebd3876215d679868d96fc17e98cd8354e0d473924d2cc4def31f39e82bfbe66e9d360fb1d66fb33b8755738c6abfad4b32dfb1cfe5d3bcedf9ecf731df4f5e77799c2e4f3ecb474063b0dda555fc639ed574ed70a69c7bde77b6caa335ca1cdce4733e211e3363e8a637fe483fc4eeb95dedfad48e1232671da0dd435c9797d89875fd8b18a3268059a19fa12adbf99caa1))))
(br 204
(pk 9 32 0xffe4799f147d80e724c8b1c86eca3305d7e437315bde84f0557087ca3c2674571b334c8ef7930e3e027f1509014fcd91c422353c3ccd7fea6395c63f7defe21ea2d2514eb7234f5a6f09d5c932629f8ff4e1fb104950a74a65ea2e9de9fd756c9a0396a6c645b3bba80c7613724750655d2ac2f284f66b8c6b539c95fce151a23d506909e8b63a0309b8da58447884b5b2aea4181cc5f31ec3c6a9c95c439bf4253dee4e2f2fe4adf9095d9c236b9686b8971b9f34c7c2b50f711ce5adf01147d8bd382f53933a3e7cde74d8cd425a21f8ca8fb4603a6f10c33270a8a03627e8f809f305729b1d7a5aff35d88a9e9ca6d84433eb5321a4188dae283a2b1739e8c7c5fd082b5d8fd31ce7019cb491d09ead82b1d8fd71a6ca706dacf70d7f5aef2ea9b099cb1cb3b397161254c59d28d719151e7cd8e0308c52f9cb5fc825d3b043701fedd47435a4ce8fa6dfd5c23c58e3a21cf3b395317a3ee28e5395c47fea8fe5)
(pk 7 24 0x1c5011d694fa0c2685de649f3394daab1153ed9c14e4b39ebbfacc454c843e7dde2b10b7f38b3250f09b4b9272033bb8c361a6723acd09e94df8dcfbb1d56323f7dbabca0c47fce3092aeb13416df9ca3ea7))))))))))))
(br 152
(pk 8 37 0x114de20ef8f692612432496413da031b35b098d6f5eb531d283390bbabc811134997d735bfb59c131efba6c8719dcb5c9203753b7c9967777c373c8d02708b2b5d347b7eb9b05af5e76c1986ccd40fc1b3ca1a2f4ddaedda4fb5d59da69e06a26ebb6ba4e4f47c3565735bddf57b0add06b3609ace746047ac8da9e2d918e66a774d80dbf338ea6ad6d217b543c26b7091d3b034d5ec11e798f79da4617419c967f88726dad73608e5641f63b4beeef7f2a011d57bbde8595f1d4dbfcf8d3fdde13238bc7612b33d3dfd872ebd73325537dd6cab67771b1d822a7d57d88d6c5db54c5edd84b7e7a7e932308b5df707)
(br 160
(br 137
(pk 7 28 0x7d94f63235af2ea43abda6ab6e9390c5a75da59c20da2cc2f9849fb61d9eee71d9df23928bcb2f6358ce2e845a17b9cc7ae2d7d8eab602e42cbd990db6b7d9190adcc67b1fda804378889d695)
(br 131
(pk 9 31 0x23ef09849b65f49e24d0b0a3e2dc4e5b84e25040ad105f48e5716ece2cf0289de40275265b9d9dd99e19e6b3ca1171085cee3b725260293c5e8b1d7bd9676c8dd5276a2b99c6e1d2dd37b8d5b231cc251c04d6fa35f24174257da8b28b4f7749de770e25bd8e4f6ea0fabc760b9d2e68c248b4a34c3f5f179ac5c84db4f7127749c372c91f7cef3bd7de8ee792f9a7d56f4216ff3deb4ef9b6269728f8ee042e5784d50d7540469ae66d960d86250bd1ebbcec4cd7db68bccb1f9dd0b8dbf76404373d29c37d1f0ee6c2eaa725cd9d8db877f956ddb65bee772b9e5f73d9c92a4d2ea3ef3af8ec8d8808afa4b56eccf38b64e42b71d9c5bdda812de97c94b7c80adc21572abdf3954ccf5ae990f17fa3395b692ab1f78d90b954480b7e0cde89ab53ced3fbf2204adcb9f55aa10cc12b4294dd88e65a899d5967761012d5c8e66c135a9d8cbaa1dad7483bef011cda8b8abdf1f19e1dde852cf7ccf704cce7b3e8cf04cf6faf913d61109d8095dc4e3d8785c7accf1ee7b8cfa68ba3d2dcf58427f45315f4cce0cf1dadeb77901d8c7accf2de7bb1f3867f3b91e83e131cceec2aa0ba576727b3385d968f9da9)
(pk 7 30 0x2a43e8d965cefb2a5f6b7cb5dfaeed719db4f09ef01844b23f219e55048b79db6b4c36c60dc4e698bddee36b3b4954f79d52d33969bb8d138666baf34ef718e7a03a92d257698c99cd8b67d84bb85f7a74d75bccebdce77d9e693c37257d3ca5953ca97701d6a2da3024963a5bdfc585e4e4ae17)))
(br 168
(br 176
(br 154
(pk 6 22 0x2bf9ee476b7cd0de2448711ecde7ad1cff3f8d8b709e9e704e9fd2d5ed069f23bad89ce35)
(br 178
(pk 7 17 0x7f1ab115d3a7fde71ab1e4834e7956c318c35e4b33cfeb51acf70f8d5f68f621b45d12273f48e41abc5084d5896e5f2a0272f421fe3510e2141329de80332c6bc53b4952dd8ba86f21cee350d9cfd310a8f138e49523857b19e7cc7ac758ac437059eee7)
(br 220
(pk 8 27 0xd9e786a0a3529be55d6a7170f2bc4b24e66b244880f951a7973829858b63f606a3fe7f0a365939dcbe490f73eda5f5c9eb45d47de7155ab7e647398636198e2b1396fcc59d6af9145d0589cfeccf7981f62579a8ca3e316e77a0a7fe648c26f28f61669e87d1a1f15d7ca9fe3efb1ee28331eb31474f81bfed423fff223d352681353b34f639c25938f6ffa7f8a8b636593a0d9b59a131e6be5b934c918687b7efa4962845763e70df317f8f82a3bee7aeb3f8ae2dacf7)
(pk 9 31 0x1f8a5f79c5e87a6f7dc1f38bc7338d58b5dfd5e1b9f6c55e998a86b14ae67049acf6772a87be86e837f1af906e0ddfd5c2bce5a8c15fd0f7d9ee0d8158d848c1f339b6836b9cf909beb492406c5fdce0b6fa293b4c3743c7336d847e6ac4296e5447728f8fa6a8f0aeb5739e860f75f4f9cef4fb3d751dbc80e725773caf233cfe5ae729756e21c70dd1b4ca71fbb6c239b9e77016b9cbd1d9a59cb663e259511f8f59d65beb812854e038a9cb7e7a1be28738a8f610db483e9eef26783053939c048c17ed09dc3a7ba3efac56821a101c36b7155e5ac27cce40613697d1e7ce2599cb4aa3eeb89c099ae8ce7e8e3c78301697509626a01f0a79a3e6679cf9f9ef617d6e28b6d30cc18ec73610182b9092d0aec5eb16f1652df80b4be9f333cf865e4ce533cf995c4da0739b5cd0d))))
(br 236
(br 134
(pk 6 16 0x62027b5e3b7a726b69d72f88b123d2f3c9162eeb38b3a7af0b8bfe89118ff234117d1efa940b97dae5eafe4857a15a8962f36c8e5f2bc9fe7)
(pk 9 39 0x8cb4fcaa09f56aab89db15c590f2bc283e0309b4bcd8bad6a87f3de437a7ce4c75c163cc37d178f5fc6e6b9d8c8f6a8374633c055f47d2e83eebb5530d417f71646d70dcc5fc297d13abc5752eb8b1b203bcedf85f093b62bcd41e7cd7479d4d0f62c89ce7fd2a00ff6113ca0faa65f36d5e9f23908ab9e30d167f2f7c65d87b88477a295e54be3dcc4c56a58a10c5631e63f4c5e98a14a1c8ac5c90918625739e8a9ee7b8f30a49c143cbc5882dd97f29acfc5f4a0a68a0b8e03693dbe909e55f327deb84a2f6cf225e78cb5c2950524e1127cf683150a2f6bff059eeaa2e6276c51500715ce24e45e6828c9edf4bf94998a84a2c7d9815bb6976c5c37055345555f418649dd3a3d413e61b97f1c1f0885f15c5ba76edcf47aa86ff62cc59ee4603141d7186ed918a85fe22ebcf59aae0bffad5bf12dae6d91cce8f6122747d84d2f67f0273d688fe867d73dd51190b35fd1654faf5d673bce2f773bf9dbaee2cfb6bbd2315c4e2c2f990cfd8e568e74a33dd38e71eee7873af96c79f649c63f23ed097c2e5a7b259ee10cfbd15164f))
(br 216
(br 68
(pk 6 23 0x2bb5ff0c8bf4a0c76c2f391cf4245f2a033fdb96edb057ee2751722c5a2a3d54cd5a9a9279f98d1a9db0d7986a2eef9f7f9f710a842fff1b789c85d1e318ae7)
(pk 9 25 0x57ff1dbfb14167c6717553f91b1fa49e57692a8b950fa1341ed9eb8b1342fbc8ba8ed6447357929aff773511d78088fac5ec2e333345d093f992d3e586a170af29ac8767069e950f4d58b3ff7ca7311ac51589c62e3e2f80bf80c368fa3d542ab8f4c454578fc716f90a4a7f0a3402145c2b8ac6cc177f0bdf23cf5fc2b16621424f5e657869aa16679fc6a62c7617c5c52379c4bb51168f36cbe1b9330ede5559a7ddf9559a82ef98b1ef5927e1048a672d05738738a79350c95722301622115dbe0a24b46a1a95fe8074734953ec4694f30890ece341936c5178c31b67e2fda99c5f4ab52c3705ed84417f9d4a9ffeaa8b8be36c19abaea43397e6be29dfff3e3dcfe727fd331cbc76130923aa66dbb68f05f8f899c01c35698fdbeb70efa837c48368631a114791a6a29c357201fffd085a46950c7c22f19148e6744e6490cf3697d74e7ac4546a1b84daa4b0cc8ff75d99c732512de6ed9caa6d2aa8f129a9b647ad1562d3e1cec61a3202130572d2186effd82d98449414bc672afa190bfc4795128bdb129aaa8b8cf))
(br 226
(pk 9 29 0x76f11d9b633c539259aeed8de89c9a122f0678dcce6b988db14c5fc2f6e6bac598bf8544e8c14c5b5c5e461bb1a9873c58f6b9186ee2ccec6139fc2ab8f4a8280e21d73943cd762f4155c541b8372aaa84ef3a1fa473d0bead6678c42d799916d8bd7c10cfb486c54175293cc8e464b3d8f3faaaf911b25a73ad7be0a3dc4577fd1e57bfbbe3f0de76ea953cc8f7f15039fcd93bebe3dc739e453d8aa5267974c4c714938d72596a7942291c37096f4165d9ee5a986bcd48b5983d57af8a29380c26faed8171c5e4788f7ee5787da51e635422f2038edb9c2b9ffc879eb0a3de72399d5c15d9c8c87579afca271efd2fbf9510f752cae22d08494eeb135f4c708bd3593c5f16ece6323ccfc5babf97ca91f8506738339f97dd7c5ba9ccddb5a80a0dae2ffd8a093ab8af1e3b3517)
(pk 9 25 0x3ecc8a19c6df71e0dda8ec17b60a040b1e4383e1308a7b98cbfd76096d80a843639afad5a63b498fc260308bcd782a305216999d6a3b5983e43794784c061bd7697d06b496ff4760d7207c0a827d3ca1573c9ec5c76d5cfcb7013197e2731c42bef41aeba17672a338cd535d5e2b8941350d5db0d4343566acf5c35faedabdc90d55d3e7b5b84f92fbbee79ce320d42045c5e1b4fa4cf6b75f16c72731ccdce03852357576fbb6aa1acc88ff36c2fc432177d93efb7e6cd59896aeb712715dce0831eb4671ca54986bec5e362d7db921273cf704bf3668ec365aed86bb5087390ccd78fbb517dda84e73ed0c763f33adcb58eb8dbea3da3c25dbf229f4871fabd1f3ba7cd284d3ae0d5a251786b3843a66e7d6480453aed5e533d9a2bccb976f8bd7c1715ddfd7aac4ab33)))))
(br 176
(br 154
(pk 8 34 0x349b61bd5ed71d1fa3c26c27a126b7d048ce091a5e579d9fe2716c12431349826dc091d9ac6cd8ce89d96a9b769336c8632038a6579b178ecb465d6d6fde3ca6e1be6c64db63bee3a437f49b4c071dcef9e5b95b12e78f22ddb35de6bdb293194de905eced754d8efb96ae6031e26dacf9a3c5369808bd82575b9ddec72f4639aecb1d0cde8bd5b5a968cfd35d5357a4df77f3bb48aff50e55f626ff9fede8f7961578e90c999e84d6e12fa8c2f8339f3e719de256e1b698b6fa9ee5bde8ae20ee8f15ee3b4185cae72f2d75a8bd368e1d230ebdeb05efb09c5ce35)
(br 178
(pk 9 27 0x1d31dcae6473d98dbbad18521caf0afed2720f80c367723bafa96bb156386d5beecc70bae47cfbec6b8a3d8eabed2e4251e771d1ad0936863969f2fa754cca9e7ecea4d99feeb63cf4f72bc328c66ecabc8ca67805aceeb726deda50b5c1712749cfa4cd18fc3e57a1c3b2f26cd43b0d4c866e3238308e6ffbec8eeb0ebec5119df13e8f67d634272217d0d8fc794bdaed27b3398b353cd6e358afe7164614491c7d17afc8d012428dd921f12df5ee9bb4cee3a830b8bd8e2314c60a0abe7cdbb0d052f3382a33ec18a62d908e86c06d213194df505050cc5316dc633f4f980e3999c06830990b4a6dae3be4e5ce0ad71f53626126a1f856be20d7c9d849df83be7b1c75db71b764337ff4e9d2487fcb3ea1c34330ef8b2b6a70ef5e63266576b3c33718486be89a12a06e3f76c48c75795dfa9b0ee215141afa12eac4d7b20d5f44dd4070cd1eb70d4488628de0a471ab90295786df4745ebdcbe197735bab5de50bace4334791adc43160cc421fd0d8b3e6ba0c864d9d73bd)
(br 226
(pk 9 34 0x24cbfab509a3ccccf612d3010a7d3a1df3c7bef2a1b11853dbbccee4175c8f53406fb69055a2fb246a57e2219e808e8553cc905fb9c7269ee0a33d488f79e47eb99da46a5ac71c2668cbce70b829c5e69e9ce5b2c2e492ada4cee3b0194d168cc36d23a0fb76fb8d5afd46721309e9ab48b7cbf6e6695c334bb3d24ab6036175ad5ad3e211df78f71cc90db139e6ce3752f83b9b0a723ae2df5d4aed1f3d85d824d90ab6d31d67076f524b70ed0f78ceae66c796c978f5dc7b8e5414aed70d8a6e31cd6448404cec13584da4061b492c73d4db9cfa8c6b8bf61d352d9066f4e78b89f8697b69b9eaf17f780836e4d6c5d4553e17f8489240184ca9a0c9135754d866c23b7a1139abb619b5cd648c3d6e1d4e2fa4e24e9b17b0909aabb39684b92f3bbdcf2bdf7778ae24379f2d08279209779c95c3a5e3b3dad4cd4623b9e38e5d93dad5dc12d35bd6ac2fa72922d9fae4a1e39a6dde63893947de954f8867d170bf1cbe5a2876455a399369e573cae879b61b90c2f8bd47e7a23c5612f2480d061369396ba6c75ce0bfdbff9)
(br 220
(br 157
(pk 9 31 0x46282bd018ecbe137560a0cf99cb5d36d2671d1f50849acfaf4bec105feecd2b885dc296f6546dbee6a0cc2ee77f05e2beff60a039f317b9e431d63a6dae7d212a21c11abf9279af6cbaa6d37b766db1c73c1abdcf2186c99defec93342bf8d7ee1edd91ae69eb9233e0866e786b8e2c31a33f7bad3e19f35098ee70d66ccd15037f577df49c21e285c5be546bf41be73eb2c7305f9eb73edd7de8fa0c173a8d64e01c55bb34f34d925fc6a84420d8a8f89a3afeeb19b33cef051a1245e84d6fb96c8904ce74be9506f582bd0507d8e8f5789a7a036b84ce5a5363ae7059f41bf9c59a927108a0aeeddb6d5eeadb048ed314c5b3e61217fa61fb0e7638a7a269ecf9af80c263a0d06f517875dcbe12cd3d2a8f8122f5a0cfa5359a6592406f3cf9c8366cfbeb8274bfcf7)
(pk 8 29 0xdb70942db4b7d6a677d04abf13ca2be6dce4db1c2235f3e97f1c5b8d7a63a4c5dda61b1e9aa0cc730b1672038662a87a7d6a285bbd0abea33dbeebcd7e7bacce9f39cafc42a29c9d1ca6cbc147a55a4db4984cf2667cd4f6bb1d36c133b117c7834eec77169ee73bee2f0a2e4d9b6a790c330b9e69bca6a4da4741f0186df720cd416f76bf535cafea0cc198d46ef3ebd0a0a5efb1ab132231a8e86af4afd773c5e1acda3caf421d3d1aef4f9ce47becbe2ab9a5a6fbb5c5eea72b708536c7027b39326b11fd8510ca88d9d8ff))
(br 214
(pk 8 28 0x9bcf65cdb0b4c77cdf539e24f5139ecf2b7603d78050dcf49b5d087b4275a41fbd12597f41246b5571de8fee77925696e931e9d7d7dda5ae5b8e2bdca6ec2b57dc8c771e3584d6c421d7ab57711a6f14196cabcd4af7385f7afa3a0274ee5d6b57dc5747bae6bb9c365a46c71403e8f14d88dae2fd9f47b429376dcf1d8e602d36bad91f8ef2fa143dea3e1588edb4a4d88fd6ad7c73531fb4d82b9cc8b58d7bb9e293a1e5f03f8e430ffec64f451d80c26d29ee7cce5ae9b2499c744dcdc762d90c6912e44d56ca70d7cfb51d0e61ff4fb1387689d08d642faf6ec889ebc24ce921084a4bbde9505735e4c4cd66df16491d4db48ecd47521e1ab3ad5db4797dd44cc6eb7dab8669b095bb9e739cc1f9)
(pk 8 28 0x64f22e28a69f82db20b06d33ca184c0623c5320baee3fa493cb0da8c6171b0fdc80ac726a7beed72490e0309ad05eddbbc999c80b0848fcc6af29a6da0dae2e39f316a3053a67694d9f707c04641bc7602d70ab73934f1c25ea3e17ad9173cbd876872bc1fa1a11e44cefb86e8f84f52ded28cf23236deadedb5a663010ba3cce72b70947ddc17bc996b7add09acaffb6a108d3d5bd0f011fa3c871e5841f7a87fd47c43b3b485dae7972ea74422f5a91ad076643287919f3349c4b7655b07d6785c7e0492712d5b096a77642f6c8d47cae316427b69325bf4921c3db2ed4af5b36791f9690d1f3d884f22147621d231d6e9803d7db95c728f99ef2a04d786a3cf711bb01c63dbf1ad507364dadc6506d71a23eac42ff))))))
(br 154
(pk 6 21 0xc437ede506d31d866723bc386acdf4f464f6209964349ad4a95dfc6d6090e09198c370e9f7dc1a75fdf63273a4d4fea62f3e79cf0abca5df577d3e73acc5c5e46d7)
(br 226
(pk 8 30 0x318a2a47268d97db176aa6fb8ec41249e64726c9e19a6c36e1c175825731c3bf21415e6117d924fbc508e4db54d5e4304abf4c1fa3c50ff12bf1dc635cfca92c2691fe44332bc578704874a90f040493652cb12704a488eae7264ffa7df59ce797f35c52bc2c795365b131eb19cd6150862d0b484ce44105d0f747ccec4c7ac2b13abb2b6fb899e39dd3e42f917f63827f311467863b39524e0ae703357add36fa4cc7efe54e700bec5175bcf305e723b8b49efb053b43ce753cce6da5d0bd991827a4e0a4bd3dc37)
(br 230
(pk 9 39 0x3154d0f22d266d86613611f892d21a3c2e574d8c9ca0dd5e47619fe2a7f64343c3450f4fd5ec7338c916172bcf4f707a7e15d437f3d3783e45becc954cf30b8f7188451e836ed532199d0f750b4fcd01f90f9e63f68437c412b9aff5bb7aeb47d26ef3dad4e7ef809c46457eb868a0b1e5722f9e73df60af3ae577e61a45b6c0d7fa7bca823f1bc53f9f532bcb4aa7b95d18f3c65c684e2443dddf6933a1ee9de47a229b7515498179e73b1cce9bd6ae9c3790eaf154d9f95c8b4f70cc2e8e3f87e038b646d7b5caf3df74de73e9efb324e7e235c685bcf19adcf37dd37bedffc9d45051536df71eefb33084e762ef3da7f5dfc5a7e62c1336459cfea9ee3dfb0a95e3c2e0856f3dfced3783e32937e7820d7f190a2a4747837cb8763bee9bcdb39f82cd4f793cc519dbed72f0ddd9)
(br 192
(pk 9 27 0x2fff7da6dd763aaf79cce9bc8e7384a3d4f29f89d4678f7d8a133eaf23f4defa151ed24de861fa7fbe4d9d62f3952bcb7423a2660272b74d8eaa6d7170cf9b82099f10f9cead759f78048260b93f45fb536dfd4f76bec01eafb1476fd8508e2b4aefeccc5b5bc8701cee0309bbde55e9b36c7476b36123849ae2b12bc3a2c31eed4079b2bbc936ce535a44a3f61fa2f8fe27161cdc3b43036fdfe033af69ea6473de25eb5e6526b98cdde1243a6f5a9672c489b6535c6fe533c1f42cccea9b412eec4a8c4669b1d5998a6b066f3b95089b6b414edc7ec76fd996172ba0ce4767b5aba8d311fe4275169e34493be488d7c4c1579524f150982af20842b714567c14f32543051d5790eb65e4221eefcd664ac46825ae770d77c334faba3e04e215ae2a62d967deb0ed0de34f73bd)
(pk 9 30 0x22713dd250f9693bff43b3b76f2d941a79e7d3077e5dc2133c9227af627c8810910eaf097277dec6b6716f0773684bdd439408eb139187ab1d31a65eeaf610e9f6bfb483bea3609b4dfd06d21b0cd88c809dce78c137524bb2af45deb0265ece4dbad847e246b3909a787eaf77c8449c87178cbca31e6197f0d9d5fdac17f9d36660f8afdf2bc5fdac709233ae139fa00e3b5b24a630da7b0ee6cbe9314d7d2ff2e9c04cea785fa46bea099d7f6204d998d93624f2e48347ae1a76ff27b522eb7d2f84a9e4618bf2eac2771cc29105d66704683370f5e0729cfc5749ee52c332e9925f08d3c3dc1a3731fa77d43dbf28292477e6cd77d279c63f1db067b8d8d3dc371a1de1c03eb9c929e9e70eea7e0fccfd08789f0e1b7d431f2c261ee2d7b8b68e8529f59b8261012088dca3e0dd5cecf5bd04236f94ba19b05c598c3aee75eb92a1e111f91d4fb3))))))))))
(br 176
(br 112
(pk 8 40 0xb7e34baf73cb17af332df64e72e0efb9dcbe4759ed2ed87e2b462382b3a47c6174a76469a698e84bf5e57890e9dfe88d64affbc51e329bba81e832b9366932d362b22c9da6ff13647fd93a3c37266477d09849eb19fd2ee585e4dd0dc75dd03c63995f15a13ef5c0710a1b10bfe6dcea63479297c2fc721e862b57842258bfd95e2fdd3c81c21d1bef5fe8431068664c61b94e079ac5685d75b68cb1279833d1c0942af0704a0ee40de0e7423e2703d2fe58425bad71d23397d8c62f83ad140acbc8f15ee62d28f4d90e9f69bc607bca0dae632d29d37392bd5)
(br 102
(br 160
(pk 6 18 0x16e242c56b746476430870671e262d684428c8e28138a4814cbd31d25f1a4c68f9ef1cf2a0c0f1d9e853a0ae4fb2df20a0a64762b4a5f6136974f6a11f19b)
(br 86
(pk 7 21 0xe3350f4c346c472c7142e69b1e24cd4cb027ab6c66c3523c5253562dd0a121ffd47b2e1e3d231e8d49160b5cd3f906bc6c157017cdba6ff35220bcddf618a952d88d16e2d9e0bf6236232cd7a71f45ec465d38a33033cd5c62b3d81e12fb4784df986ad382710ccae7298887a6df76bba992562f2e9d4895cd43359fa41ee3559)
(br 184
(pk 9 25 0xfa29691b4999b3536e2d8218292c9213de8bcaec424b0de3b0c65d3c872d2a8f8c716a349fe04f9c1aea7c3f42943f0a5a60eb92c78169ec1186a71e89665929a85e0fc57ad29b608122d786442f48d84e4530de0a4c136453af013c9621a796c8d4b648af7a24b52f2a5a639c85fe578f28a3a1c9d864233059f49b5d4f639c58245460a5e4fd225a23fea70517aa6331e614988f1cd4961e0c33553ca7a11d4f853337165a05dfe214aa45a71188d27ecfe1cff9b611a6856cadce4ee1bc2475ae608cbeee2fa96cd7968bdfca9ffed1e231434e3ff396a44aeaf79cc7c2717f4c3f69f090bc508c58f5396793ffd84ea2a13cd3a57588cd792065e896135aad90da3a394f99fb1d3675215792cccc7910f23c590f4da5199bb4396cd4c9b6b1acf46d2d93658e772a3180f43fcfeecad3fbe85691d057a5e54dd4d41bc65fc6bae00f0f0333257ff090cf0a4b08599a6d2eda67a6fa50640719851eff833ddc6c893a4f00e2f21ebf1643c2ffeb4874626ffc462fd95eb643ddd97e7826bf58d)
(br 88
(br 36
(pk 7 21 0xc2322b8c8619421374e7d2a57e275fe5aab64284f2d4babe63821727c9b956213361da6d84b426af319f7d10f903dfd067477049f4ab144f42ec9f429d0ea9c17ad2e97d8262a44c37a1dc6884770f353fb10b518bf61dd28fcb475844a29eb042f1e317f1547928ed6b0fcd04837e9ffb29b319f3fad75a0c0f49)
(pk 9 23 0x613c8ac5fc87c78e524adaf8298671ad0543d8bfcf8e430d8d18d86c44c2f0ac448283c0d336de665be4a9f0bfd109ff44ab0cfa92ada0d0f2d758fff6eba62dba70498e6fe59c5ba7353a8f22a321d2a586bfa553e2332093943963dc615d711ad7d96b364f9c96ff1ec0f7d2335538424a1342784a1879f945672fccc2740f04f056326c07c3cd43dc18687e5929fa13f89cabcf321bf36df4944ef4424dcaecb74fe20aea19487f2e877cb4d7d5a827b04f37d892ebfc27dee22affd38c2576430f35cd1ac766364e29dcb090f143c8adbe1740f80f158426394e4531e73e21db5067443b510fcb1e455a1704e2757cb34c641e83fe1e5b6f9e9c81eb3c24b45b45d522f3a49e42f2a171ca7a12320ba49629bfd0b7fc4e7b1982918669b0bc69f4a9f65bfcfe74ff4f3fe082a51cbc9))
(br 64
(br 226
(pk 6 17 0x1fbcdbc86e32d3adbaf2272d71e56a335deba71443f15bb0ba81e3b419cbcb8b1be1b7c13e520a0ab476fad2b21fa49e6c1)
(pk 9 26 0x84b276fe14f588776efa6daffa62b6f3bec9276c656d889b09f4acc23983d7ba3e71b915b0fcec3b15939f9cdd9ac5fc2d83cc44d0b08b7fd1d9583afb47b3536d276c66df1b0c298e97f3f992f9fd29a76ec22b36ff19c837c5b0ac448c607dfc2a1099c9e8aff564590b0609e1d9f6e4160c21831083cc22aeae4aff3fe67f394af1325d8566fd3fe9108f70ced4796695622f1ccd99ac74db06dc85f46df4d9245b1231ff47bec93590f75a38c5236944f249658f58b71417126ffcf936317f4a0d12fa84f098ed0a5d1e73e5b22e4dfc10ae89b9f71694870a7ce0a378631215db55ae8e604c3e7ccd423b04f4e43f935e43c962104f1ad4be43834251e9744be9df6fa13391d8ad84154b5e21c112cf8e7d90485064735b9cb0a51596f896bd82e32a3b059f27ff8f735dfd3e25b058ad07a47c617754d8cbfad40f2d1a7fa1342b2255a6576176dab54d92bfb1615b9cb484d8cb50644eebc42fee583b16ebcacd20bc6fa9b1231b17f9f1984b6e3996bca6c728eb4ba7237f8334cf3e20efce54f3da9e7e31f58f9c699256d881e3b127f83490696e2f58cf))
(br 208
(br 66
(pk 6 16 0x846c27fe5a85d64e23e49ff4c264cc1d7b10cd96fad456d269c9ca9e7c23fa33fe3ad18613a3ef49b2d1243fe884fc63a21adbf95c5b84fe0f3fc1909fe909c4a7ce5a9175f9)
(br 40
(pk 8 22 0x3a0f4ed08a6fbb09c853fa556a0a2e128fb4b17f21e15b6b14bad747dfc241a2e64156e192bfe9505ea19d77f057f0d3f0bc487bae2f61d2b50f9c59eb0bac87358ac0f3906fd269258aee0c3224fef34626625ad07e282fd3b69adee33bb8b3eca45339690943ce2d61a3eb56123eb4a885cb41bff90873b56d37613914cb5a463adf8ce7fa7cff06eb34a7f1099b)
(pk 9 28 0x15e6336e495b5acd193cb1d28f8b7f84b096b5192913968a643a0d3e8fa536a3fb117669188d6ad495e732524791a2a3cc55a7fa2d096904fd87875f5e821948d9c9d174d381e84fe2d1f617cb497d30b277f0a2c346f325dd753c495a24ba8b93e31ff908aa13c5b4945d3afe5bce1269d866c14c5243cd0b6f84b4d31d28fbd192eb5762594f1f949611ff0af345d1e6d386cad1a7f9612d5d8f30cf16d17509e69cc6f96ebe2fa7522573618ff36464ddb96992c49b6224264d924b5c93e3af47984ed474f48ad51f2495cf393be5b0928d9333d065ba443052ffa237f624a32ea07f3e323b1914d9e5b6d0944f1b24af492248d9c9d0c3c15fc420f611ca1f81f3b77057f03c6ca91616b09b134b93a701ed21f7a6224d33c940ff9cae2ba1fa63d66391ad1a50ad5f584e314b5d6a45ffc8d04f)))
(pk 9 35 0x9b2cdab8b66829d19b429947db68483508ee42920a2106dab6d7166b608495699cb4f82bb96f494dc5b2bfd0252e912bee25a251c8879b62461ff9e9c488967b609a819f1e165e9a96a7dc59b201e35234a17f9888c5fb01714917d8172d14f5f55eb2cd716c14db103e6dbee6a4929cc334da54f151daf747cfb5b16dc689e57f4e3b85d2527f597d47da9f62469e6cbe3a06ff63489d92bb33d0f1a42fb58781e93df6ec8ee34d2242a93fe82bd06b4e79578e82e929e713c0db57d591be629234e16ed41389dfce0a174d82da9a71eb0d38afae30aab924c9f48e82fda6c941bfd8a1fcced8cb99e46832f8bd27bee430ca1d09e94fe836b4a7a74df79ccccc92668f0923ca95c1a1366a3afb90dd51e462f094bd3a0c54dbefbc29742eeb12c6c8fb6df0d74e2a7cb583c9)))))))
(br 162
(br 78
(pk 0 0 0x0)
(br 154
(pk 4 9 0x21d3ee4532a87bca0c76078d5bf)
(br 118
(pk 5 18 0x94845b74e87b8ce45129facb053a7cdae2f639f4c9c789c6921dd29b)
(br 104
(pk 9 32 0x2dd96d3719debc04f14a68c865f30afc924c1ccdf20a76fb907e9c150c1d827e3b5c3b3a09230dad71e44666c0f07e29863504e20a5fd3966311bb9ba256ee30d41e3b0d7c9f5c63453b1838246a3dc4c1acac53e954d9f33180f851a9495d9e6637f9536e9d0f120a17414eb7ec41292e488fe58cc3b75efacb6eab60dfb3d7b8b63a298f2d8d371d8d43371852717881eeb0544b96774a3ac51ac196462630704f03dd506773caf2325cca8ec5629d5c571ee72f4a271bbc90ccf3393f4175d388c19a0e2b4f58572fb4a139e657626b744c24a70ac567c3c62ee3a0914796b9b5d8279ab687b1dd3dbc2a945cc48fceedd8644e76ad84edc1916efd0278b427198ae0f024563d743a15c4b7dd6b71d85b3f7e621263d65749024fcd4268559364029355b35ee6f2c71255885b02466c705dd6582d6c19eb937776685b30feaf7066c6c9da663c6376157bacfdd1d3b79c718a0c8a0f62131dbaf586b658d456d31d1ba24553a0cc4468f4df5ba8abc8ca522b134a7d21ac51943d360662654bed2c5f46a9494f138cf)
(pk 8 19 0x1e70ae868cab628b6631cc165d1a8ee351b21a19bb230f9284f60814d186a14495b4d06a6b8a241a2b1a84ede430d42f57715bb7830488ba6129aca960d914e61ab1d28e1c82ebaaebb830c6a8cfd6ed31eed25610c51982b19b49cb233e6f27384394c5f332638e2d7450cee60c9ab1dd051595d8d9fd606c279ba2a62cc909250c6c44824ac279d4c319e04b124a3bae3f31413e5d14c5b90c5470c9a86b82cb668cb18672dd35a3c30b2c49559e027fe632c66d362921ab1069559)))))
(br 182
(br 86
(pk 5 19 0x18c501f1df6a9967ea6f21c743a0f391784c064971b4a6d54db71)
(br 120
(pk 7 21 0xcb0a6e5f6c26b093ed5e28fa27c8d4ee69cea77dd19fd16c55bc296731195b485d54dbe65bf8d55c2bc2c5d44e32ce6ada9c658cd6f3b9a72696e2b097f7d8ec6ccd968753689c873ca13b9a73cabda62bec6be72d91abf9cb0a6cb57b8b62984aa996920637d2a1596d3539dc9b35a48d90df4a0afa7759)
(pk 9 28 0x9c4e04cc9c7fc28265415ff4c136e85436a359dc134203ebc7336d32da9105425b95bc6557509da714c5b26dfdf6352105b3d138df725f2d5c579bcdc292cb084cc60f7350cc15579d94d639cb0b5bedfc2855dc2b549b8569a0f377921d94d48db81519e0cf42439e713067d55ee79e6e361a6f6f268ee6b89dc6e4a912b8a6cb0d6e55456d317964958e3ac219351cff0acdc282b6a14732b8a713a9c1536aa4dff09a6e595a108a09991af58b535030334261357f1c8ed8efe29b0928e950b5c84f4c393503f22110db8d475ff4b107e0f950b964a69682f901bec653635121bb1bc5196b57656ed2c71f8bc1f2a3cdf98543855640be45568b5d4e2c94a97f29f364e79c12c8d509a75443c6428ccd2b0425851bf575b1c175dd92ddd032cb5bc09af79cd65be32799b09249b55b2a10ebed40f0ab94dda65abb989f98f59e503e25c2286a14369655c1dfcc2f931aa8cc20be58fdfd)))
(br 212
(pk 8 29 0x22735cd7f152d213a5128a0bafa49551eed302789a15126cf0a89d085f12a7c86138ac46a1ab1f3813facf2f60e35bcf6d309f2e9daefbb92494fbed55823ddfe13855706be5e78f86ac429ecae04f470f7e76386f12d067739611a8c4ae897b230cd270de43a0d291f89672c235465afe3b885ac4d47bab0b35174e77efb08d5c53e90f2696925bfb516d504cf9f635eb3179e3e29e2a3ee80af63a77e30544e0fdf9244d127ce83693cee580d679e67c144bad084c10e3856bc4e4719db483e5b8a4cc174d372eb59e89e94926d45b83f13bec76d3091d696fdc91871747354aadfe12ab18f9855c8f07)
(pk 9 25 0x4db58adb84cb589ec1ccd395108a212b6975d98e0e5903f7eaa721a9ed06fb6215d53e63099ec5e5a64ade84d3b13922c1c0f2caa9cf9c14cb2cfd7c89f61393e170a3e20e282efc06d21342743df46536f39a443dc8eda60e4a2daafa35aa83e4cc633b217d1ee6388ddca581b2d6e5a426c214bfaeca3e25fe654df8aff0aa0eaacb0b8cb35b5113dd74339f02a169296fa9b5547cb20ec505423afa134db4b1364c613f581ad7d18bdaf6ae31a8ebf87957fabed370ad077b3fcf90f4241ccb7d8a0a35a31590b083c0abed2350cd33196e3611a87457d755bf92595386a2f8e8afa0bd61ad52ca386a0b39a6add53acf7e619aaa0e364d3b07cdbd196f394b29b55691d44e838bc1941dac530901dc8266e5abb884ec9287ba721e08bd371199669e7b27d12d72273b39557b10beb2ca85cb521fe1a9ac3543d61aa3a7c3efab8f928787e8ce332d0f7591e0e153a590ef4e28330f10fdd462fa4a9e6496bf9b1c5e238f0ef18f73629d960a5a10cdc63b395bcd6949dd09d67b7eb5f27daa597f374d41866a8eeb4f87e72a7a7d1e231990d5e327df97e617cfc5cf2212fe33a9d2cf59149157))))))
(br 186
(br 134
(pk 6 21 0xf7a76461fbd478b6111983bb75f8766b7229cd7370c3eb8904e6877666bcbb10978857c29dea547c4123825ec2445fb9dd)
(br 152
(pk 6 17 0x17347a4e6da4d3fc2fff41fbc9b47196267ad7019a71312f311241decd315ffb9c2f318391baa0ce40f08bf9d)
(br 182
(pk 0 0 0x0)
(br 194
(pk 5 21 0x2e643ef71abda69b1dc46513a0c76079ed6a632e0ff1179ce32ea2aa95c2b8bdb39)
(br 102
(pk 8 27 0x62fe144ccfddf6ba6f82bfabc3354c97a987093fe73a4ec9579c57484864a4730e4cd890720e7e9317b5d669be41d28a778519a33ab5dfc2a3cc8fe6be91584c277589fcebce2ba4a47359c8aa3c440eabd0b4ee9069537cdd49ff67d95d074a5b6c6db0e12d619cec16bbd0cf6c3ba304f53a8aaf75b04ebfd1e7f1131839e7b515d74e6ea6fba90b05bb70e89c86c61e5a61d7c4bdd4df2170e7f245939fc1e4df3a6ec9e4ccdd5a23c77d8f6fe23c73fb2ceb97612ff314dc9c3377c85f6d703f92eda3c9425bd15d1df728ee9ce70930ec66cf3)
(pk 8 29 0x3dc70cc5665abc4e2628ddb3d95c3a752bc8e9f3584bd5f0be4c7a399ae6c296b50f47ca9a665b955312373863a373a5d3cc8eed8e8a07e7429695088bdf65f55ef815090f5762d8ae49ebe5ade137c89b7ce5678824b5222f934e4ca43cf89074a6cc6a84d3ec52193ce49d1ef056e094df77b8da63d8a7aaa8e04a6e3b7cb36f9cf9cbe6360a2e8ea5d725489eddf7795c8f3bff8492ec9e7aa723b2c69c4d38ee498dde39bbe72571d3dbfc7c16f428c4cc245edb9c96b769dda676cfe25bff3fb91ed53bfbe7f5395c8fd7ba0d6af2fb94a41f17bb62da3d4efe1189154dbbdd4df74e2a3e4f935d623898b4767d8a1bec383bb9c4e4df93cc7c4f3b5))))))
(br 86
(br 112
(pk 7 34 0xd3e8dcfcccc94869b9ca0d1a3dc3abd07dd3b4e887fd0efd8697c72f518e273ece60d2f71bc8a0309844f588497cae5be9b98d7301fd13486935bda685d5b4784d1f29d2eeaf20780e72dd41855918bd5f859158991674859c6a9079b)
(br 134
(pk 8 31 0x95dc7e07a27088e6d709179065657d2af1dc57cbc3edcfacb049ef18fb0f5fba70cb0e0c37a5fbb55e92b317eb27b3907bdb21f8e3ae2cd3bb4a592495cbf1e85f9ecbc3c5338ebc0f0fce8ae87f292906b2b724eebb4ec6eb76c10fdea277774ee30ccc7096dda0c3319879eba730f2e6edb9e68c5bb492f825917e923ab3dd3778c478ceeb5d3676a4513f58e369178e670e3dc37dd974e59390cbd8913871de2d289645a6f924ae5f9b6c1186eb23f21bab3fb5ee34bb44e3f2532c7ac38dc6eacda8cb17)
(pk 9 28 0x12e26d54370dc4d7594780cbc5fd781eea72f28377c94c4ead43dc518c8ed279edba0b9bb3f99cd7afaccfa1f3a94cadcb8fb2e647ee33b8ac6ae6eb5e728c1f77c47aedb4af32398674c231af4c23f2bc78971233362311acc4d6c33a4971ed2bbee8ee7634cb9efc9e4ddaf6bd51f9ba87fbbf4b2b33bab6bf0f52797e4d9f8ada6ebbaf2aa7466466c8c2597e1be97689d57a90ed223774792bcda8f61796bd748ec751f49eaa5f9ec1c4dadc2fd2e1c2774b7590afae97e2cefd57bca8796ea2595db69cb4b89be03a576b6d21ddbc200e199f9cbb5eb871cc07c495418bc3f54d6c90d0f70e2f19656bc87bb43f094b92c7317a0cbf1ff4ea74b25af196e1a7ae393c07be9977bc87a8cfac24a133d53579e90e32170495a0ce504b917b11cc09599734cefd9f612b76e8a5b8c960e29f617f8a6d6f4781e72837576bc80cbcc58cc6bc7462b27703d1e1377d06c2f25f1d39638669b2fd18c8ed279de72d1e436107cbe19a9114b718e8aaaddeb)))
(br 66
(br 160
(pk 7 29 0xb21b68c492f846453d4bb374e9e60a95d92f832d23f178b63bb509b9293d267a4dcf9ece1c8774372c9e7571ecb53e2472412a0aaf5b8a123f25a5d999a0dbf3d844061349b277d97d5536d264eb495e4775ce1fbc7bc147cbf)
(br 200
(pk 6 26 0x32f23ddd30c958452308bf3158a97611793332576a3d6ff619fa15bed6b4829d4d95dbf66aa86b0412eeb358eabc3a7c3465f99ebc9547cbf3e997d9)
(br 168
(pk 8 28 0x7d3b32ffdbb613d0246a2715e5ca9e5b67e65bae8f16a4b318a03b14417da3e7b75eebb61a4b692575d15feaaf9c2d496297e13937f7e3b7b21864b6b9badb096ccc127a8c84d47f088ec25ade52ec27535976108bfbe879162d81e6b09b09b7e5cc37582fe6035222b75d4bb2d6fda7bc2f8c62986f3032282b5886f3972d69a4d6e079eabc531cd730884d848b5f15b340620986083737dff47c30f4aab9c14157d870b515fc6a3dcf6ef2108ff8e71415e8d42a355f17c552ea5dd0d5fc84e2f4e1cebf2ec2b544a1b80da58455f41f0fcd4f2999a5d91687ba702777343511797daa9e71e61f870f7fc6abf)
(br 154
(pk 6 17 0x11ff7579d3e111f95daeafea2f4df10476fe10705c3953fc9b0a3c6a8f835fe89d821bbcf59def4e7)
(br 112
(pk 7 23 0x17dc380c26e319024546110c847f97fba9b47c5f9d4bb2bfb22f30e7985fff779ad1f4180d851e137184ab61be08fb6097a6d6e6b0184d855b7184851a4a7a26ffc6426b786ee317849e92e9)
(br 184
(br 236
(pk 7 21 0x26f937fa83f1b87e5e28852eb8b2bda80c9715d4aeb02d7b34a6bce12ddf5beadb7ec73cf37c06e2fe825c9d21b8a436ec76edb5c730184d6ed2c1478efd987b456f92c19b1188e6df6d30aedfe7f0bf1c544409c72bf09ac5e01d28d6ae1b9a9de14ae970edbb76c5428ebec915cd3e8fbd)
(pk 9 31 0x4b47fdae267d4376102518a3b4fc2909b0b34063b19691d08b5e3c7517ce153258af45726fbd3515eed351d77b8b5bb4dc916a6a52cd3febf055a7f3fa31333aeb953a8dc19fe11eb2bc488e3dda3932e1912c25f3d92e34734df769ae087bfe23078547b48c187869a86af4bc4dffe2ba6b612b99663ff2665f76dae1303c665c8b79cfe34851e5735b0864a86eb65db8210e0f59fed424bf3d9b077f1c501dae97446be4dfea030884d36ed478eb76c130c9b35ff2fcfe356e24ffe91d8cfd92834955e5f1fa6caf2a57db827be9f7d7791e8443a647ad3a83c4b9a91e2b4a258225eef759ada632d0968fd1bb4612b11ba9569add36ef213a750cb4b8d6f17a31cc252f8d7d2126656b726f363a23d34f887bc55dbfc7f47f60d448b365c5639ade1dd7b4c5756e420be3508bc1f478a5a6faa67255361a9d348d51e7e50dd9adf8aebad287672973f77c2b89e4a7ddafb7bd9))
(pk 8 43 0xfe1084b086e5cc6d3dac8f571a6e13159a8d47f64129d9e9a842830ddd6ed2fcd78c28a9d946d3097f5b896cb4df22c247340d35e481d92f1056ad74bc63f0a5d612466ad25f3a965722c4b61c2461e0acd41a70fc6e9c2607cb85f0614548cf5c969bfaddda1225bacae9ffbec103323d2a0e5d96c2033933375d14d6aed9d848821be0f7cd36c648cbf15b4c5b09addd67b12c376fdda5777e13bec15fe13f9837ea3e9f778c32d)))))))
(br 90
(pk 6 18 0x2dcbfc4b45a743749e245f42f23dd1f611c46aa907d374e11e2ab6632b3c59fa45e07ba8c87efb578bd9ae477fae9c1b54ab6617fe59bd)
(br 206
(pk 9 32 0x43e5c6a03778d1fe5c29fe6b9bb4ee3524a274bb0ddbf77a7caed3823c5fe3e7f32622469c6b647d8d488d91a7fc1cf1ffeb3c6f84d851ec9c8f31632d2543f125786449a9c5b4fcb0d46bd5aeef39ce4c84c747e5a1a8df2a62ffe9b79d3ed326cb49f93692a33c2f5bfee5cfefb1ab2c633fd6cbf4f9dd371cca4439357f9706e9a0ded0d52ebf4f9d51e546798e1a8cf2d151f8686eebaed105f6c44833c1a97fec5f2c209aa48d32397f3847fc3422830184cffda5fb0a3c258b9fe8354614adc26a9b8c5e57888ebce494d8fc553e39bfbecedbf0bf5e9b779dcfb855f7439cfec537da6f395feee8e7e344edf98cf8d91d8ad50738cf3be5dbfc4aec23b39792fc560e11ad9193f8abb92f1e639a9d91a7ffb1dfcfba7f5fbb425bf0dd55077b1731bb1571cb8971d2fbb7c61c9f27fbe584c24fe1d7fa6e6e8c5e3ff5772b9acff6e394262d99b54c5e3deb9195093f83da70f76cb1c6e39fb4af178ec27ec7b24c1f749b8a9f625a60adcce776a6c5b779e5997ba39c6eb3c46af284971a9678a0ef462623ef197b77503d063aed9c883077920f37d139f6bf193d95df476b317)
(br 160
(pk 5 12 0x18b4c8c7672ed91d9e74e65d29135bf5abb6298afc3af657)
(br 220
(pk 6 25 0x219c9e97c55b82dbcf60bd5e4331ed180c26111a03be88f9793da555360a46dfe28f8e97e17)
(br 152
(pk 5 22 0xec6ad359daa4f186ef9a6be4977bea6e7ffb6fd1f2b86e592bd8b9c352f31129f)
(br 112
(pk 6 26 0x42fb14572e1739089ac063a8a7426fa2f694da9106e21a7765cb7ff89a3189da6ddef05059762241bcf8b297614784a4846b269c63e05fafeae17966a98bd)
(br 200
(pk 5 12 0x315aa114f4416fd1f2d0c3ef3ffd12dbb55)
(br 82
(pk 7 30 0xa7e277e111964ed31b2f3fd0d06cbbe5a3fba7b24b4a6dfc62c4b01925f2dc9324f61b937fbefa6ad33c0d14334df08bcb4a6dff8b74e0d1a97c8b0dd54b1867b7963a3dcda649eb4cf6fdd3bed9835463f7dbabcbb5fd66edba722dc5f0eaaef08c64869b9ad1e3e8a377d8bc229b69dd74e2c9861370e237d84426f2c74797dd277d699ee1ecd13a130e17)
(br 4
(pk 7 23 0x7559bcb1cd6ef9df113d21d1f5bdd3acf1df35250d0ae2c15696ed30bfc174d23d5ee1c4b7d8fd6e137161af18e4513bab597256e9a86d18645968aeacf7164dfe1c1b89e6170377450d63e6ebd8f71686964f330e17193def077ff2e929b0973e89dbf)
(pk 9 25 0x3f937c56213dd7969a04f16e12def77bd0a9179d1757b9ea3e0a3b8cddf1a258fc84b5f6ef2cb8b0346a4e6bc639ff098326b841a97c78674c3223c215bd2ca3c53be4a5f12acb8b77b4f8700ffe93ba308a056308ac8bc268f053ad2fac46ae1c145c92798f7970ec427f2f714cd41a284c350b84932e26ee937f7e0d4769bbf90eebe9f4505dfb4cad36088b9bb730194b1f496e34d8aebbd1f756fc1b509286e5aab3e89c7f3b451aaa0a619760ff7c17ca5279a3e25b7e2dffb13e8a5b9353e130cb92a87d36753b47dbf01e72c26a12dda3f09b0b1118adf8d78f74396901a34dbcba73cc2efa3b19a27b5059132612b5bb4dc5ee8e6137dcbbbd8acf3e8af231971c72fba149b904e3b78412964be9b6d1cd73018c2c42cbbbe38258f3ec519dd7969722cf1d46a526dbec26ef7161ac78e437c5dd053985e5cf31ee4bcf821146bba8baf386bda6c928f89))))))))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal hs ha) closedAll.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3.result
