import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Kernel-checked branching certificate. The lane-parallel unit propagation checker on `Nat` bitmasks and its
soundness proof are adapted from the merged `Green14.W_3_15` certificates by Michael Siebert, to 279 cells and
17 blue terms. The reflection step (`foldM`) reverses every lane, so the equal pairs around cell 139 fold. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3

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

private def cellTable : Nat := 0x40010200082789e18003fc000f4efbbc781dd8002540012cedbb4771d98002d400346000f0759d53aeea40033ce9ba5000b83a2e84001ee000350003380018c003b4e5b94731c939ae41ce71e000be719c539ee21d870e000c7000d8800634003c8dfb7c701bd8005d9bc6ece0b75000c580012400368dbb6c6e1b58005d1b46ccdcb65000a68001ac00350d7b5d0007535ad61b06ae000af0003f352d44002d0d3b4c6a9a5362d21c268e000c100056800641a067cd0b3d0006180010c0044a001ee66999336cc4003a0cbb2d000f68007099464ccab2500087322c8400170c7b1c6718d33ac6400332000fa629898002918861e000cb0009b30ac218660cc5b05000a180061c003720002f00011800824003f4bdaf45f17980007c00004bbaed000132eaba1785ccbeae45f9718000840002a001f85b96d2deb61705ae000545a9692feb4400116000cc599652ceb218058e000bd000208001296057cb0abd000792baae40010e00071000278000dc003be00000559552aeaa400394a9aa4561512b2a815a53cada9d000818002e94c52ca6a9458949302a41a251e000990004928aa240013ca1a8500099800339404fca0a7d000648002c13c4ee00155000dd800119384de001b24d935800369344cc9ca644e93127a984002ca000844b92d80034c002b895a544b12980026c003e2001e6499258000c92448e0004c489218003992047e000644791d24e8e40030200196469198002a91845c8da2c4a11525e8a4001420003b000fb8000691043c88a1d0001421a864003e885a15001088007f10841e001dc41905212824001f881a0444901800569003fe0015f000a01fa7e4000b2001d3000128000fc000187b9ec3e0f51f27a0fa3ce0009c3c8f1800620f03bc7d9dc3f8ed8007140005a001c83a8e98006b8e839c759cd000681ca7240018a0017e388e18005c8e037c719bd00085800690dc36e0005f00018800070d835c6c9ad0002e1aa6a0da34e0019d0003c1a26840024c6799c348cd1ba660ec32c89994518c980029c002786398d000b1800358c430c629850009f8006140043a002290010917a5e40002e0000e2e8b91765c40044e002222d8b516e5a0be2ce000102c8b1800020b02be002002b8ad8006d8ac2ae001bc2a8a9800754000b45394c2a0a517e520c028c609450003a8001b0a027e0016a2789d8002889c26e001610006f800434000a04b92d000f48000f09424e001d82489112a4809823c4c91c2688d1424640028e0014e228898005bc00122000882188510e424002ac41904220818005e4000260000a1f87d8008807c1ee00219001070f23c07a1de00207001020ea3a0761ce00005001018007f8701bc388dc1c86d800834003c60002a1a8690d63406c19e001be198658007306418e0019a188610fe304002a42f8bd000a58005b05c16c2e8b4200591162c40035a000ee158558005e85414e0007d0003b0a2284002f82789d0009709a2605212e00145000298007840039c2388d000e308a2204810e001aa10841800680400fc2487d000c98006083c0ec1e8750009d80063c00382000440d83506e1a0380cc1c864128318002cc0011e0008c0b82d05e1640032a000720a82980015c003ae00019000f98000182408e0022c088218007a82007c1283d0010a03a0e02606c13835000d30320c02805e000a8058150560a4002ce00106048118001bc000d00781d000308000e00c02e000e20280901a0440016c0380c040050260203000c2b80432001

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
    ClosedState (140 - 7) 279 (0x50001104002000000000000000000000000000, 0x1404042000414000000000000000000000000000) ∧
    ClosedState (140 - 7) 279 (0x50001104000000000000000000000000000000, 0x1404040000416000000000000000000000000000) ∧
    ClosedState (140 - 7) 279 (0x50001101000000000000000000000000000000, 0x1404040004414000000000000000000000000000) ∧
    ClosedState (140 - 7) 279 (0x50001100000004000000000000000000000000, 0x1404040005414000000000000000000000000000) ∧
    ClosedState (140 - 7) 279 (0x50001100000040000000000000000000000000, 0x1404040005414004000000000000000000000000) ∧
    ClosedState (140 - 7) 279 (0x400000050001100080000400000000000000000000000, 0x1404040005414044000000000000000000000000) :=
⟨(br 131
(br 151
(br 100
(br 117
(pk 7 31 0x2d5df0dda67b75de628a24da459e45f92c5d4b898ee523dded38c7baade0572bd17a14e55bdcad45e6985ec5af5cacf3c45c38c355e5dd0cda59350ff461fc938bccd0d79f22d64c6a3f01a45b07d4bdadee5178e40dcb6c5b6f30d74af5457ca08bd7ecc4961acdd0e45cd0ffbc3fba99e7e70e7ab4d245e532c8d1ef7d)
(pk 9 32 0x33c17d9d513db5eead195cb6e559ba12c2ade2fdeb89a08296f393acf9efdba752f07f9e0b0fb353a238283eb4bf61c22d44384649875a4cc156e6837a4423c47bb3702e71c705bf4d5aadbe6823f3b0b6f33353c89db2335303fce39a74da72fd11d31a0a1d26a8cd0feb4ba912d73e2f4eb0e6ac2e22319bbcd7edbdfa8f1b90e7619fce4798bbdba2f3c6273c98e5334e498565f4c2ce13afb2bda2228a25ca45b167b42ab78d95cbc69d157ab98d2e7b1ec8ecb3c7c109c433fd7ef3028dd9b08e61f969d5bc0f7c6ced386e892338ffc667ebf34eae32b09b8d4cc590e6873e5ba5dcf815645ea98a736499c27c09f2c9e778ca629b322d9fcf26b4653fd136eaf55bd097c8bcb2fa113ef5c1fdfa3b2b8cb7ae53ebc65331ccd25d76ab46166059ad3b9466e4fabbef31796469dea98e414733ad49d39b70b4de8fe09f1fb4e4efe968f56ecb17b547334a79410ff8329ae8470b973c399c88db47271bc30e3f56bccfa536397a65b32fc27b706faa3da457e7a2ff5ccfb504f9a9cd575c5e6aa65ef9e7ef))
(br 104
(pk 8 23 0x5e90e179266deba9ec3fcf9b738ae891fee56d2e35a9691c7ad1b335fa76a8af7a4d04845b46757866ff4e8b6690c7ff50b4ff0dd248be75dbf9daa6d5e99935cbe45e59d303fbd3fe6b52e8ffc3af6694b613c82df3e11da1965855c13efd1eb8252c897ad4c733cf2688f43b96de3e67afdd7750b21d7a5b54ba2ebb95a63ba743e1fbc8d7a307ee2d68768da1af4285f5a891e979646b5eae9b5cae243979e417d43ba6afdd76a21e4f9e4f33829f3844b765a31124c770efe33c6be68d6460955cf024cf27965a32fe9)
(br 102
(pk 9 24 0xb6ff7123cef3f7ebae2d850e5ad7c67ffd7eebb417ead17f4604fdae8b0649b719b9aa194117937fe43478c13ee2d791b69af5fae4f28961cf1ed7fdffc111eef44b09e5a30560c5e6b7ea0c6e3411bd3e7b4160ff9a2f877266e08fdd744b087f86f36e96c7fc1f9ffda6961f82c973413e2c82c288b1333dabae504b6c2b4619c828b7382c3fe117954fff2ee99061b8b4b504c7efd5d75d7eff9abef79119cb6ff01611cb57047e93859651f98249b82f9682ec906505847f478b6cf65b93a86fd3fe3fccc6ec26a9209f7ead06e6a3d76585facf074478240bd72181605af9a6b6ea6d728b6fa666ac2a9028734cdcaf6a127d305fe5f721f84fbf484f5f6f3e9643534037e7fd6a9f01a012db4133cf68ca0baefdabc179a433adc2ef3329f9ed19e4cf75fabf3058bf3)
(br 98
(pk 8 33 0xc742ce9e6dac5b945e5f2f4d45e7972e995daabaea17ee889742adc5fbd350dc5f278d7e62e85c5977943f13fa8bd9913f21cde6e45a4be84888f9a70e03727afbe445cae969ce50f24f30e6fd926ef17360c3e6d178f909f597d2cbfd277837bba6666aaf5f22d926d35a9e10be0a0b4a9c262f355adc60494c5f6ce71557c94c7fa7d578af62cd6395beb57ae375b792644f7916132cb0871b5698bea635ce351194d9c27cc74dbf165550d2f412236d91797ba76a85aeff69265921afd871255c9e7e3b127b8c3705cd)
(br 88
(pk 9 25 0x21da63966ade1321e48cf388d0e22679d556a80d7e94c5784dff69c5e592cb9ee50f58b7535b5e09b163bb945e5343b7a297523bd4f54da9208e79dea65aeacf0f84bd7fc460370682385a6f1bf57ebd21a5360d3973f4872cc46d84bda7118da55bcdf4909b5ec591d36b95d3d70cfbc239e0b3bcfd9f29b5044b21360d75d1d21a141166e8964c3caebafcefd354b54dacf8d49e0562ee887c20161b060bd274b3cc226e5358eca95acf90cf68139677b3ee51a93dc4b5a63b549b5d2731caae020a13112f491ad8447b365a98a66a02ffd83e91149ce8ef6687050dc5f95fbf399f3e925a2b8fc16d36b1433396eccd6bf5d2785bb327a5d4b308156b39130b4c3705886e717bc7d22dcfc459fea08de9de71c7a7db8adcc71993d0e92e97e8ec4b1f5f)
(pk 9 26 0x7289ef33ab57388f5ea965a0102dd7e8459c63f871de829b4b293bcd3a4f098be538cd7a2f84c665a6f568cdb2b09e5a66d20dda1c683414f3a930fe27b44d31199b3afc14bec3de5eeae2c5ead3fc296d774b204f8cfa899dd748ffef2eb697b2473e33bc4c6601efd53bd9d068bd5a3352e2527fda77978f691eb15fbfe4e16e7716aab9119d8d88d8b0b1e44e93d980bf493e793d80bf4ff22c16b427af7a82d27afc5ef366e47b01c23b6ad48cf344ee9b502df4d34199c29a6a94e9a27d744b4da5358a25af711fe4775d2ea34f3e78bfab9f0bdcf79f794dfad05d4ead67fd36e9dfda525273cff63cdb9f63e1c8508610f3eef2d1133d3e9d3917bfcce47858ce14befd2d233fc26adec59ca247fce1f1f243bf1f27b42f38eeade1f226710f0629a0cd32d56f92e54e97aceaded3b5e89173ba3fded5d434b3343fd7d5ccee93e896cf8edfa76b54932aa17fb1ff7ed25554e94cfadcc2213e38cd7919ab74ce53b94cfc25b40a01cfd4570860a93c24e9844cd6fd96b1622e5f387))))))
(br 157
(br 88
(br 126
(pk 7 24 0x3edd77c5293b3b3ebd014b9ff5a49afcbf075570985a330cb2021324cda0b7eb5ee9557a81e5974c5a44d39d0a77452fd2307fa32751a6cadd7ca582cff7659cfff9afc0e17e34515f82c1f120781a4ee98538d74acaaab30ab09d876670f722757e1e22d463abd397d)
(br 76
(pk 6 21 0x2eca069ad835b7acddd715ec1ab784f0357acfb943ae8a45fc26e7f221b5cc68c76072d9b9d3e5c7409f644641aaf10c4b15e3ba75ed59012ce02746a65949314efc59b91e92fd0d)
(pk 9 34 0xea75c27837c9cab780f81efd9613bb226aa73597e50cc6e50f3f67420d7fd579b98e412260124d099d3fe2a275dac5cc5f75c4307b1cd8e89436621aff97a26c3037f694e6109ac9841e4e898a71dcb45cdd13384ca9a77a55ed4ecaca99ff07af450c7756f3077efa371ad3e910e881c3c6aa77eff95cb407220aaf9f584065cbf3935344b6af17e7d22abc4f438fc8e02304f5dc85a2ad66aade13222a7ae2330d5bd77d9cc7a67d91672de99afc35bf318e4faeafd877b4543cbf5314c1e13397445389b6b136d6af23809f697f9645ce8d44b7b5d57ae5118a88ac81f740d02be47eb8a42a25f013b20dfa20f017647ec3365964715eade3b9a6f9355c730674d2c4238c3239b9a4ce88a89c048fc4b297cac62f923ab84e499732a1a7454e29c0f5915d86cb3ae26027c09cef9058a4937e9cb6d5533e98d62a06943234b454d4e42713d0eba1ac279b15e61b6c37ce59ff9d17eb2c9335554539862e657bf26d9817f3baf096b330798629cb2cbc192391e6a699aa27388f5730c7736af457662e629cc2b24ee5a9887ffafc9b6b7ddbc166770661896aa8a88470a899b3854e4340937330653aeca2e6f688f4848fd77b4be2641aaa5aec9a58a1b7198cc1b587e44afa3)))
(br 196
(pk 8 24 0xaacd9da52c3712cb2ff94d526d1a372d4359a45bcc464de9b08a77a5e94cb2e3ac6c3e51b9b3695f4eade2b9526be9f4b26c1b83e541be8c092d3349aa59362af30fc8e8d8f7fb2a4546ab4b4eadefd98569e96e3a4df4488d19a346c8e8abfe7d2bf9813cdbfee8a74888d8dce3ae5276af56f848bd9b69dff3e8a84eb281b87cff01304693737fdfb4ecd4240955e91de6e8df934e6045fb78f4736594a58af5fba2219f53bd72aa0aae1f9449c9861c9d59219ed3b69f1b8fca7c12aa72fc4e09eaf3da7348eeb878521beb5b789ed39b29bfeade6752cc3d42d9b5a4760f183572a07f0a6fa24d219353639aaf48efda5caeff5f)
(br 160
(pk 8 24 0x13b7403d4e9aff6d964596ac9a34f6be2bcd4a99d2e824ba97356dd198335cf9f4e26fe117fa26be1c4e97f46bf3b8be39de8c334752b24e9ab4f4e3e746f31690cb2eb8b2be4bde9c99cdd126be811a6d391d5fce0dcff49c8344bae7ecfde6aaafc15cfd64399641f27b3afb4c13ebf67cdbb654049a3592ff4831d03f8c55a320f6d3a6e6bd3b57ecf99e1d1aaabe427968d71a60d87548af65adc2194e0225b46371a37936ce667874bb3e93a35f2aa8240a9c6e869a3590f3e53a03916ce375550eeb81fe8f93fdbfe93)
(br 115
(pk 7 25 0x5a5d9a666a2d9b5fed9b7d11af95d275df5c5a8910ae70fedd552e812de4e0b36c7cbf71070e607017e93c1f498bd5f14bf5d4ccd5552c8ed4980e432697d68cdf410c9e070f338e59d8322d33c951b8ccfa9b3575c0df3e15d1cc438d)
(br 92
(pk 7 25 0xe4f4676964e6edb4971a12ea71dc83c1b957a6ab3701a11eae78ff62e8a9f4777111bffda2e633591cdc86d191b9a3fdb61e0fadcaafefe45f36d5524c048dcd4684ee507ede1eded705ff3cb4646e688da7d44e567e926886160f8e4b66b0d3e167f7e66b)
(pk 9 24 0x573f05b718ba27b4416cfbf4f18862ff64ae0e67d5bd84d3bbf730d7e3ff9e30fdb017c8f1edbb248e3e0b02cfc3fff9c55c5ba346b18b4432d4e16dbc047320cc17ed26013a3086d6bf2bf989312eaeb45b097fdca04be4880968c47a487269cfda1f9b64357da0ab78d6227903f0ab7844ab6526d841f3af91a5d542198d37ca6139bda397288a4fa2614d5936c9bc4932ffcc661614eb43f02307462d2259138d35887d5c0eabcf2d35743afce40fb634d5c966829317fda4d3b8edf317ceb9c98db2f3d18d979926679bf234fa379a1d5bc467261db5a31906aaf7b4933330cfd39a347779f444d34d9b5ebe8730ce5a711987abcdf2b21ce178c7326f4c88f34dcdf2fd2cce8c2c1e8c91c0fb69a1e152c734571691db3fdd707ba80d6ded3bcf949a6d9126ffde6273f62597d5bdca9d3fc096debf78dfa9b7ffa6dc4ddb1839a09cb5ca35b28ee5fc49b6e6e0fdee124d6e636fc6bd46926070f3cd825bc38e41fa8ba438da6b2f97d))))))
(br 161
(br 104
(br 115
(pk 7 17 0x11ab6227e34fc47a34f2d04538fe3f78d68b6441ba361d2a42c499c8fd757ad5e22de7974b4a39116dbbb26a2d8dc5a43dbff8862a7247ae8bc52ead367b547e3924f897ef60b53cd046b2188b4e5ad3c728f33ee8d6868ffad5b3d81)
(br 105
(pk 6 22 0xbf35393cbaa2563f27f2fedc5a3b282701365d048b3ec2183b6ced0cab774b3cb4897bc448ec1048e42c6b11d440ffb8d555ae243417a3)
(br 61
(pk 8 22 0xdf3f0fee9fe5884ff29b4145e2963633eeac5b8ce2af50c4667c1d17ab65715f4c46f917af8873d49c4f1181d3fc37127ba0e617dc64cb15d044ff3db8cae93b461b92c8724f9f0dd7b29f6439f6c6cb48f1181d88e31b2eebd7ae3c12e9bee4d3b70aaddb62786e7dbc8da8933ee8d26199fd2278a8a5d74d9c82b50041cd948609cb1c22f2fb3e48e71cdbe8e3370e3b949c044f7b309d122abc270788609)
(pk 9 26 0x2c61220ed187e38e23cb47e9b3d0a7278fb0a7cde8176c3f2a05475d210f941191c1585a91a2470f3f054d9c9aba4d923c053f5f811ae139416f5ac4477443dc45e2e69b153910c8d5a438586be89bef935475d357ad827014d87e8917348e55f5bcb2be536c1c2429221fc9c3fc4eade23e305e79c48f5f9b723aaa93b46070dc1635a4c7f90d473881c1e5b0f2d691da31f736bdb39bd49431ce780e6a04a382daf1267a6a72270ae0a7e03e797c43c2f66139182f657364056089c458168cbf682371acd04882aff6e687f11d7e6366cadb6166a7150517ad87e48eb41e8d7b16c127cd3e02ed80e823fdb203aaa499da938dccf16cbd021bb6dac5704923a4c7fdf9b6e54ff445b2d0dda3258047ed1a54e2f40c8ee29aa7cda110484b5573f82038b6048649cb61616a35859f43add5e35b3c0e0b10d4fd447d827cfa4e4d7fb54e47d926f25f96c930733fc10fc9e6dadb7))))
(br 100
(br 123
(pk 8 26 0x3dbbcfd9e8d90fc3d6cbf139e5627cdc0e8f553c41388b8b93896cd39f9e49e0ab0bcd580a3847cfbab12fad04e5fe86f3368af34de5aac20ffb798abaeabda0bfed53b4bf3f51c22be682ff2db8207fb4142701cfee23cc9f17cf4b6dc2928e272d35b9323c15565bbb47b871b9de27b8bccb4696791eeb847b7c5bcc746d2230f1be719e45fd516953ae53c372d291beda38da9e4191fd4d39ec57a23585530b7513650a4fcffe9c3faa22d9b2d8a8e397923da6ea2d9eb5)
(br 167
(pk 7 21 0x33efc527f1ec7fc2c1a7695f82da79a2a1ce2df5ff01e6daa0a1cdfc6573ebe7ae62c15354fb3c07d05aa3d369155829221bbfe0f03ad3c4f3ee60e6caa58f68f698e7a8eb8395cf9d18882de40f050595daf30cc3d753)
(pk 9 31 0xe082fbded3584e29d88a6b1072965d278f41fee9749e5fbae9bef20cb4b1ffad9e36f82c5b355bc73893e94b078e37c8160dfbcf9053eddd317e6c29e5f44679e54974f709a888b2def09f027ef616d008e8b16b32a32ee9c732c7e5260d37cc1a5fba09f306e136d1cd39b75e011d7d0e1b9b5a787fde4793cd384f69c397cdac20e0be1e4f3eb410dc871395fabd809f77b5e6d1974e6f8aba96db84f01c02ca41c9ef66f88aadd5848f6aaebc8b6075b998a429e4f16b2c4e075a316e82b71c633f4e32c3857b7077b0ca8f0a51237ec7a84f26839be89331191ebaf22256cf6b75dd787f5bde913aa449e574b4b7753839991ea5b92a46614abaf4dacf7fee9c8b68f7516ddfa619f7829da41a371ef41308297ab15f3e9b43f892ee9c465dd33823d79ac48f11b4d4ff7ba911caf6dc3f3feb596d04377787f6e4f1a31faf8f6e4efba47838ccb675dec14da5a37e24e52de3d9c65d5c60fff2bd5f0ccfe079a3305e08a0d510ffc6ca3a247b861c615bb4dbe668934d7c0e87ab06e2784f75383888fd75e4612ac1ced117047f6e3d2ae8e47a1f54279c15a2dbdaac4796b3c43079e56e419da7b1b82d1bf5383a9651)))
(br 46
(br 80
(pk 8 22 0x2d1f99460d1ba9982425ed3613855c3b54b6373d926aa8fc5b13898bfcf3046978ee81265aadff09c2c7a09c8d76b558b16c37157494cfa0f8486ab6d0dc162d7eb413dd16d8217824bfe4c5b0bef3a21b83adaea8e72e8afc55765353cb094f729f5d22e602c59daabeb8ef1b812ae3b5ff0a61ed56bf06594a78d207f2837ba2dbe8edc58279b009e8131b94eac531fda79f660a6f9316fa491c12073b2138fe91c7aab03a9f1a555359dbd7f9)
(br 105
(pk 7 23 0x4d1797ff28751a2d7edda5ba0be4d2d9e683aa3ef2c16479aa98e5b8c04fb5575111e7dbf629f161958b6a2261397efd82c51749cc38fc5e8dc1cbf35ef06ed331d5f81cfb3c8fcfe04a47305d7)
(br 75
(pk 7 31 0x5f013599e265367ba99916d3b5ee88a4fa60f0687bae59314e5e75fa4ef2c9c257efcc184dd1678bc54be1ee0d12d2382b953650c5f13bfeb67fd555a6bc4f4385bb20556c4f96d0483726fd9da79)
(pk 9 29 0x5322c2da8b162d658238a589bb58404fb3511d2e584a967da1d9f683ff02d50c4b5716bd8b4fe05d547fd4b1fec5ad67c162d533e44d84bed5bf04c0594b6367c76fc1c0b138dcc148e3daabd5509c2c4646a1d8d827cf14b4341bf0404ae9397f741183a4e5fd54ffad69e7dbfcd3353d9d42cfb48e398372d6f8a75d2976235c2b66114b8481c4b059e3a57498ba0e52da09d2d5794f03a796170412234b46b14b479f6aa8590d35129602ff12c8dc2359260e3fcfe24dec79e084e371ccc148fc98d329ae9ff23d4b1fc5b9e3cbf6aaa8e87118390e1622c4e258dc0be08c189d7e532da45389f55ec293af81613811da49ab98291e1d03c0ebf61704be475c9b4148efda9f658d27695cf3d705a270148e29d856c0752dc149c93682e4ced3d10e09ffe705267cdd4682c0e4381eaa21d6fb209c1243bb4aabffd73da0dc4e2788c7abe2d926eca982760bfc03238b712c257ef1f2479ed11daa29c38fed059f3ecf6f781c273e52637554870b11d74971b0682adbb23fd5c091ebf683))))
(br 98
(pk 7 19 0x1da37322584dcc5eae6c1a610fee50e2f5d74fc8e6dc6bd75a74a1a7ca987eb63539049c9b718d60291d55f696dd70f16c1f96fdaecb71945fb369b2be4d896124fafa4fed4390d0392638ef317330439b64364ffae4385bd8353fba5fbf6b825f20ca60b3d96c5ea8637137d779b165b43ae90e27af471d96fdaf82c833957)
(br 82
(pk 7 23 0x1e6e27b7fd628d5d152d12e64c266b7fae360d3e8bdfb352dbcd7e7b2ff3cd2c6e3fc8f8748dd049355411f9ef6a9f24cd637729e50eeba6cfa0b223fe37c25fadd627e2d0dc5e9a0b48e499dacb557bc84888e6dc0ebf29a6c1683)
(br 102
(pk 9 31 0x38ad9415581d223aad1e0760dcf682e4c54be608326eb9ff2a9fdba0be9fd6eb8e41a697344b551282b133d6fb8d8300d2f373117f21eb417b0cf3d6cbf0b0fcecd53824725a9b84866e71f6afc3fb9e8913da1fa3cff16d6b2c7f0cb56d05ac04ec5823056896eb8bda0b3d6f4f94fb2d8b5fa6a4c5f0f02c0e5b02f3c5ea7da088a0c7b2d8283c0e6962daf87f3db16e5744dcc263ff3c8d8d6ac1fed0bd410cf7b22037718293f82cb7f24999f7e2faf4b60b5894120d17864cffafc54932f83268682229fda5b05359e585128319d3e3711e5b77bc6aa73652b988f30ad898b54f6e31560d75c6b7d11e8685b47a6fe49303b412defccf220c9a9f012c11821ec5f987e5b1cdb8be8e9e6511ff5b5a4248eb3fde6a7fc8f682045b0b03fafadb2dac9a9333d7e4794f20ccf47416c588eaf97e5e60a6a9f01a3db7e1e5fa4fe42e613eb9ffe4eaf)
(br 93
(pk 8 28 0x6799e24cfce6e23d3b99fe0b20fe5e661871f5b4cf78e8d64e7ce0d3cd624182cff711e89687396c86a1fd70932997cda609f4ffbf02678dccf10d08fcc15ac49810d43de6c11cc6b6794e2dfe74c4b20f71809f182bc0b2321fcefde31c8997caabb997ad912caa8125f52c0f6794e41f64b56c03da653d83098a55693e619a65ff2f31a50e99ba53405ad8d4fc4b3fd56427cd8b4d29ed050eb06ba73cbf7e2df8c832860cd09bf678d5bd149b282c8efca359f3dad87bbf77bcc0955403d835bbff968225a1d33d9f3da35ca0a505a0c24a1a6fa223a2db5b3d4f87d5b258b506e229c23eca1d0103a52c5bc2d0556f32204fe793)
(br 80
(pk 7 21 0x3a5b8ce923d7a6b395d749135be96c594f2ea24e5d309331afffed56f1da5ebf1ac6bf9fde78261e17a992610fde291aa4efc0fba891238791deb8837b22590ee4ffc4720c71c35ff83e343f5a5f8dc2f6b5b00f3f7ecf6737ec1)
(br 99
(pk 7 20 0x7b67926535545e33d2741a7b3fee90f1ef3c7d6b7e7e43f64b188e8d0f488ff5a1bad9ed24e1d07ff683a21efeac7b73c93cb17fff53c43bfd276124c7b23c8a348691b768b629369b2533056eabd27397268961025d95fa0cbf0b)
(pk 9 30 0x46b5969a9ed7e5eb32357b27c65c69eda9352a2fa0d3ec7ed37fec18af3d8a701a0f67dd2f4c75a19c9e57550cfb4790d6a871d7b5bc6fb54f8326a39a8feb1716e32d5435f9f6ff16afc5a31b8d3c8bda18e73c7ed6dd306cf098bf0a964348d419edcfb550e93bb461b73ecf65360d4d8bd120dd967b5f33f7e7fd6e47f143ad8f6f97459e6a7241b557e16610517b54d5965f395b84c7235e5a35aac2cf5fadfda35c382c356b43a67dfb546b1a1fe1c87cf84d6ffb1fb23ac6c1ee4d4fa120b0992cfdb2d12d346ac4fb3505b937cb71a1a23acfa863dad623dd5a6891ee66a7b741fdb546b848c6da099f9f5a0b1aefc6836e0ad335449f247b4317a9623e13b8cfdc39620b61d45da358bf96c2dc6836ac0d784c6cd58b4484c834bf876a35629859ecb63c9ecd46a2bd54b5dd31d6aa96371ed5f3f022fc7ffe6a18d6d4835fb3d97f9f0fe7b21a76f26d51bd5473d70fdfb4fd820c2376b52d9f099ed0eadd7e54bfd2706e0437367871d7b7fadc41a26e08d4e6acf1950ff551afa4e4c55a09e3ae9034cfbf04ce56e6e6e9744f8ebe8f28d43858dc7348fed1f7f63f30488b45f227a11ec9091da297c9ba7e4b606e41fb5fb3568202447eeb982ff82c7a931a77e09))))))))))
(br 163
(br 129
(pk 8 23 0x220bfcfe4cf46397f8fb7e219fcdad1b9446bd007cda3056df84f60797827fb3da44ab5f2dd067ed98dc13c9355405fb2fe8c44ff9b17c262f32c29f4b2a63b444fc113f573cc8f3946e84a471fe7a3b17c09e7f21a593f46110569be837bf3944506b6390e322236a89e119b7e837ab06e2214ab3bdb26c6d636db055df08d096db95f8587e5b9168ccfab9262b92dfa559dc8b17a054788cfdd167c76fd01115b2ac05c9564304f5b02e9be51a3b0ff56ff0865b0b63)
(br 121
(pk 6 15 0x1b2be512cf5e999f4d44cb6632b8b75524d5255dfb412fc4e05c9daa2d9572346318534602be22b6cfba335d53)
(br 117
(pk 8 31 0xcef58b2c87b5e57425ca0a0f8f7a2b676af9060fffd56aa92604b930164723d56d1addaf39711fc7fd7cc7556aa92635b95d23630e672c58c7d120dfb713b5ff6d15c169f364b7d04bbe631adefc6b698a45f2344aac0ab8c7b791ad06478e2171633babddb34633e55544b3c6ed2b9b069268495cb21317886cf5f8dbc5e6371d2cf2d8082a6da3723f46b50bc15569384dfab7011cad81e132ca4caba9213a095cf2aaa347efa18ecd86a465f753b2c3c7e3d1e51e118fb9566e6f8bec32e362cf68d5df9)
(pk 8 25 0x7cb75a5763445952ebc95312f35bd3b73b5ff1944b798d1b96dc8a2443353991a83175f6a583e637f975c9748c0f91ab08c2c763d9831cee9aadce76c1788af9b9815d384235518d26bf5d798dc72395b3598c16225d4789c47953758b6109cf43934d6ce652c77079b7be84e0799ba27285b3717c8c07be81a39167a4ca01a3990c1cd8357d4c05ab2f6791a265df9088d144ad82b6f54dd3647a1123194a59cce91b8ec84b3c2639889e6f686ebf67bb6ac8d2fc6e432ac445e075d1678f7310cd12b9f87e22c679b8888ff6cab00df8e66318f413467649d540744e1ddfb1cd9e2da4ab0a45b8d88c719445b29649d542f5303d1a26a771b62c44d53f296268f04cf93b1173841ba342704f46db3eb94130a5733c8aaa508ee4cc133d36fe97e8e6d6f59f))))
(br 129
(pk 8 26 0x11e5b68cd1aba7706aa9a67e8b6f811d7d55236d39133b29a633d1bcca7c6052356f0b6d7d2d51edd16d01a0a56ede34d7cca36f19f8dbebb2ba2e54eca2bc468491b0f3063369ede332e6e882e1346c37a3f7d3f2038891f9e1f8aa917b0fc1dfa1f36ea887f5a68d820b348d24e4f24cb5340fe134d996ba2377e88f075e9b54c24de68c98a7117b46e573059ee08fda319e6bc3fa785127f9b408eb62d13811e7a63f057d)
(br 121
(pk 8 26 0x462a7cc1f831c7f1889a7194b9b307de6515e81e06952c1edee502fb4d0d5df22d6d87c05a32fd4e6ba454a9bcc1ee52b9ec04513fda8cb0a11e8de63db9749e63e0312118a8a4be5a48b72ba5aa28af40695d8384802e535b453549a3798fca64d7265224cfc63329346da68cd5ed2bba55bc9a29395497dd3e30cac336918db534581f0908b19a30a034f8e5b61f3518c09c5e4140aa7a080ab673717d16f37c83cda328cde406b6f01e88d4117b721494c0e78aa878176d348f7d)
(br 102
(pk 5 14 0xbe89f978c52e8b6cffb6dacca35ad8f9bd4185b664335ec18503fcc0222d37473c297b)
(br 117
(pk 7 18 0x1497da6c5b9523829c5b7c7a6323c2d29d19b6f263acdc4f32bb16fa3369be4d4650d651db298ab3d34d19ac68f47ff78d65f37cda328d6a6e2d368c037cc9b9e3734d8ef4db68c6bd329e9a9380804a63e14fca2439db328ff29e8203d6caecf1867f38825f3e6609183ed3350a5e4e41b9abfc297d346144d79f9713d94b14f43a52da77a118107)
(pk 9 25 0x393a352ef0882ad1290797fde79b5fed0a79429ec8f56c532dbcdca974d572a4b638ee907b195235ef078397e9765bcca67fcfff65e6b67658c4783ad053b6f211b7db6f3a20e8d0f95c52d0661688b76c6b7f9fbf314c0d0b7939a37074b2d8bfed15f09f9cba476853da66e6e3f32a74e195e569b5a6048092d878be22370fe8c3f81e5f1482ad9b5470389dc18f54cc1a3c5f29ba2f2722d9c9691f0e6577fc8b395fb16791488f98b4e99d1110577a68dc8cd19b79aa253ac5b97e4ae15d7d8b4e88dd16185a07b451a735b3479630af9117dc8a6068441ec5b2f3cd1b6845f4cf637c9823b54f460f5549315ecb7fd7e2bb1ab79b6e4ff1c748873cf3e9b668bf615b7281efa5f94466ee4cbe229a570f98c089d1168c46734d1730a118d6657787daa3583a34039e4d220a3717c7e811b9269387c5b347a1cf6c5adf17d1e7441cbf3f3180f9e06fff2a76c5380d3179e6322a583985d3bd)))))))))
(br 129
(br 151
(br 161
(pk 8 27 0x12fa6514d25d96b50eb4f3a5a5ce39b7521fd5e53de64b89c3fc78679175e5cbecbd0d273e3cf3ef6698b6d35df25cf6c8ae6cc68d90b1ec973d969b495628ae8dd1fd8f1baf463f3fa8c788b1a4b4320de61392fb61b8e3c209863d78fc8d9afe8b1e0ddd1252be5b4ec28936af6e8b267e4b9e4997e572d36b433fd7a38cef8ebbfca61b82ea877db23ffa88f33f9e2702f98370b022f8bd84b6dd115cfd77c22973c458ff7b5a79f6b165e7dfb24d8f029f8c77a7b69de6424efdd07f02fa0efb945167ced20dfb6daef8ff3db218d94f3c2c1c6c69ae956f20dfb118d3480bc7bcc77c0a5bb66ca3dcd50d6a723c178123bd44369e69c7e031a7f93c0fee8a2c2db5f2be8caa8d9279f51a5a5f1169ec238c8e976370fc95965a1bd8b4697ef)
(pk 9 26 0x8dd08cfd55469ec956e1fd31a1e7dc87e14931fefd1b9b21306e3f3431f0212fe87f2e6ce8c7f8ffd0c4eef02c7eade5a76b4eef7e84e7734cf67da8a4faf5aa726cbbc45b3ff43b0a6d4974baddf03ec6fd92641bcc373a76c012db5afded3b4937988853cf11db12f746eb7d319e044e4be8c2d2e36d78ca6bc8c8d88efb6e96495d1751c62f458765f75de64986e7688b4c4c21977f42876020fdd36535f4b22c29e99f9356ffa16cfdfa224a1bd89a195e1f89846eee8c1677085d4a1ac2613aef91b05233692ad5887cb153493641f7d3f4974735d4aab46bd495887dfb3e84e76f334863c21ded986d1877d406811c8e8d26784c379a145fe37f2cda33e3b97d3364bb6786e6d2523ad3b10170dd453f8130c7a601d53ef3c372f96aed24adec5b94bebd01ba013b3ee102d2b46ea04ef4959e3f63d76ef3b7f5968aae18c7edb0dc766fa4b2ff574be61bd35e94ba143f6c82cff36b4ea4d33a6f59e4f))
(br 159
(br 111
(pk 6 17 0x25c5b0e31b82e71d84e01d1827e7d38cd06e56797cda8914ed395c058fcf4712be52efa67d3c5b4be126fe8b66d1f75)
(pk 9 31 0x7f8f52ed1ba8a58f104141ed552e61916015f68c4b30614038d4e07b684373cce7ef31e9697545cf9551b923fec4f5b17ab6c2eba48a5d537510099f1058f1eaec46891dd3aea5a4526d054568d6c6533828f404f72e798dcfe4dfd33cf63e1265b975510f6a59e4bc249a1e13bcdd15301eadbf6220537384ed18ca5305105fa1f60804019a0a5b20c0f9caefd87ba33ec7d916ff9b5a7bd8977f8f5fb03a25b82d18a26d20ce3027023be072d888ff571afa44f15faf077e5f6c16c27cfe7148e329e0f014e8efe783be072cc5f99b6417ebaa500f637c8cae8b3e3be239d8b4d7ecf3051ef3e3709df4252db461398dff1486f2e6721b5151cd65769c5175660fe69fe8487dfa2092efad44c12364ae364593429eccde67622cfeebe2d52e92fb9415ff3824668a4fa48eeb11440380a50dcb69289cf9e6fa33e2186e28a4f811dff31bce237047f810f6c5b458b7cfaff88e8e67e11499e28f66a3b6cdfac78df08cf515af7fc510dc52a3b0bf58f2dcb8ff679b4eccf3d8ec052452973f06ea6b43fc7f9d14836d998a93698dd120d9d2e2784e8acd7a9adb111f8473cdbc794cce04f47b2d8f81f055b7d01e0a7a53eac7))
(pk 9 29 0x12e57456bf4c6913ccd9ed18ed560a31fb63284c15fa7b0dd24cf3d251dcd1571a663d890ce3754576799b544f2505558edb4d1f793408a64a8ad78bc1447a73e8951a611fedb55e15f81daf364b67ed387f62aa24a8dcf81dfcfac9b4f3ec415d81c16db13a5f43cf0dda32351667bb402f369c7e7a01d579f6ab4e3196e341b8fce5ed3daaeaa6b20da182c1bf9843768edd18c61bb548305916d3a344edb0f0fec2ef890896c1602d1b1e1ba37f63647a8a4a92b133e7e895a2340f2daa8cb929ad7e077fc37346edd32b969cb308b3651fb3d76666346ad93f398e25195243b8afd914058f1df2f337798617a2dc6c71816ef84323a7b9b19be9b27f9cb3e6d118f4c2073eab05b4f1120c0eaec933b5a189e6c9ede61ff7829c17bfc9e9382d8f5584fd3e3471b08feb153ebf364f913c458f33ef1b8ef84ffd91ba318c03e67a03dde7f13837dbce679128ad0c469b63cf4b14a678d33b6d4daa3b0fe4bfa224768d5b7d07a7f0ff9c1627638cf79ad83dd207be82a6dc99fe5f05907a8c2145a6ae1bc6b54dae911828d29a69b313ce4f62f77a5d9e3b1f)))
(br 151
(br 123
(br 161
(pk 9 29 0x2f62dccdf1afc25f1ad9f3fb0edf1ab9a19a84f88d7fe99ed7ffe9612aaaff7058cdbc4e31bc84ae4fe4d69ab7ede7853c8b4abe2a8db85152c19107ff8daa379abf35427cf256fdb023b95d20a8326b4d4cdb1eb94832968a0a139c86e6b77c0a63116bed512c2769f5c72c5a7b2a4ba94cd47f2da12b37744fabbe5f0538cda04ec5a5dfe0e71e505a8a4eeb95daf6dde3feaa88e018d04e937ec15f3cc177bfdd720dc17eded3ee6679fdc414cf478e35dbfeefdb226905a7a57554a65b63d9638f8f98265f745d4131a5d1757fb3cda0dfcc2c46e3fa4e6d03ae09edad34ae94f21ab16f97228ba97c5b4acfdb12b2f4cc79e852cf34a3702ef2795bcd0caedbd5179e5d2bbeeb97ebe7d1c66d33f4cef8d35f7443ce993d34fc23734be028dcdad54a08ad62daa7d1f97c8ded9afe234c8a4710d5524d34f4c59df2ec4eef06e054ab62d86fd2251beea7d7ba5aae4d3316949e5d955a96bd271a5c4b5aa5fb93e9b5d3961cc09f9a6de51f237551307a65b8a12c5bf1aaa18b7f8de6b6c94849fcaaad18b4a6934d55a908b6daae5adf9e3fc0ddfe358514b5f7ec068e695544daf31c63fe8dd)
(pk 9 32 0x55629dcd250c5b51fc578a6d1d94c71cd2eff996d6e45e2d57288e748a5eea07191699c5e426ef1186e2b36ec3be908dd34a3fdb6e495af11b35f2f15f2258912ad555de4513e7b496471658cade11234492c9c0dc8f2c4ae3a3ca9e3911819a699df35ee55b6a8bc573c924a2b525df0d577b64a632d9ae90c5a57902cb34d6cda4f34d3515d4545eef6a9b44f129cdd25fa987e77c76cb36fae13555e64996cf42a2308ca7c5111a4957c0949335286e44989986679137c55266bae1a57cdaef54bcc7e7115368bd77d96891fdd89c13ab67323c373fc1bbc93a71b95abf5969711884b52c8bd8372b18884e5df1745af2f85059334aa58b0ad784e0340a264b97a516f60c719643bedb09daf56f744a63bb5649c4e246796acd1972eda09e63ac188653c7f7494dd5aad3351d9ccc638d96d79e81ccf52896e08ef94b0238e3892a4fdf41afc6fd86e13850f2ff0dc11c5306a59724fe8273d13cda31dd8f249c7911a512e8613913db4c5d916bcfc977e96c904e3706e4fdb778464aadec5b9471b54e512279b4094b9aa92ddd))
(br 121
(br 100
(pk 8 23 0x1538f31f34724f2d4eb468ad3976459e6c93a3d67a2aa19f873ef0d10a2baf8b4eb8f722db18731ed4302e475f8e4becf221ee8c5f1108f1e7d1fa49647c2329a2a4b3cdf399d3b23d053591e358f98d7e4309e5a941f5f929695fbd998f33c94a68a6191d4e8f66887fa5ea682b4e6c89e16b3d191e1172d0c139d9deae1ee3cc7847bc7c7d2dc82f5168cf1eef2a2f4e69a53453e986d1828eff5a9747d6363d0a284af8274a456b9c1995227b42928ec5393a0a21929eb472e0fcff5e54e56954b8911794de60ae9678552977a87a3f686d1a4e70f5a8d612750b1afe8736c8ec3f7d79)
(br 104
(pk 7 21 0x3891346aeceabc8dffe8d966c98d9ed2758b4efd119e59dc9c4fab41fcf00a225705b0746cf1eb532c5779218d18b5c8fd996266140afa49f3ad8565c5b114682c3de2271fe68cd5aab059e4349315ff5ff5f87e6bd7ee25415a37e8f4fa3b1f1e5fb2e21cd1fba31110cd189d2fc1)
(pk 9 29 0x68d9a75deb6ecb931dfa349cf4d1a4dff0b64fb10ec8c49cd126f21fe3bfd8a97cf1d24cb6ef5ac78cefc7ffe866b68302f39da20c45b3779ab1eae02fa9696da754afd62c78b3de9d3da7a68f3ba5fa443f8ec3f9e4e87da1b2d9ebd05ba9751a6e67b14ee09e4b598ec7ac7f13895c161f7ecb80a39b3b302dd77bdae967bf562133f033dd239e7e5ad04d975c359f82c445e9aa7d9eccbac108f3f53e792d05d896295a1976fcbba32ea6a2416d1964b6830bb9e7e119a1335b4305b464a05a1a219a40a1f9120da375a911e5a334d20c86bfe8eaf58fe22d9d87f6a2c4edc5357e7963c931172272743b746399e422cd83391dc437edff75c2a48ce2b543cb32a05ea252f679a3ce11fd0ecfc2db3e52ff8867ff455f8ffb32ad3855e4c116c86713d778fc67744e6757f304eef1a41cd9d6d963d7ecb5e6574d46bf5fe2349e3e79f04c7f2613c2c0a7e1fbc9daf97d)))
(br 117
(br 161
(pk 8 28 0x2121ff6ebe69af4fdb6522d4b56f1aca75f827dc9d527de4ea79b262fd48bea9679b5a69a6f98e8fe949a5934abd699ae9e58bd88b0bd7ab77ed8fea939fe498e3af6d3e344592af5d4f62fe9d8b729ab4fe46cb75de2f4d493179cbf3d4f3d3d7ed367913e8d69b82bf3da3c720b05c58f77408a5bf65710d0eb3cdf4536b16e517853ad799e4f6ef66372348b35a2f5c38e7e779df1167a12f997c371c85e8cefbb14c7e22945995c1b90cdf3c82fa3c9552d974e6a7b169e99a9ca5a2c5f2ddb2b16459a9ece31fc3dbb0f58f3c8dad413e4acf1c7d42196afcaef349cdf589e48b69cf63bf75dfb6358fc8d05ea358fca26d8fd161b38f3be69d75fe3f9ca3fb149394be2d5b837cb7267a3a927ff89822d0b3ff1a17ec596b6056a3f52c6096c7e7a2f4fc7b2763)
(br 167
(pk 8 25 0x213a324dd45477ca59ecbd4d24d1a0a667faed55ef7fc3b02639926e51536d8a37bda35b2c5f69266d39642a77a32b82dff75cf652cd1a55a1cc4a682fb5ea27c54f6ef75cf4aed0e2445368abaedbbf1e0b693d69cd62a1e969fa35dfa33d8efbfeebb1ed90731dfefbf3465734713e74b3c690995cb2e533bb5fbfeeba48f89326c8e68d5c6963d52e510cfacf75c958cd39692bbc6e679a39aeb94c5dddf3fc2871f297ab48b2efb326c96bcef72ea4a8f0fdaf31b5fbae1b8a21f8f815d72d1d82f4ed44667a7f977243d4a0fb912f5790febd39057fc77cb2e51f87c6ca39478edf731e8fd52897589f3ffd73696a481)
(pk 9 33 0x1531954eca3691c6d794d5bc5167aeb4cfa5a466edb0dd6ebb36d2cd7963c9a3f1df67aa5ca04a5bbdd4021798df5a3bd15294bebd0a6d18249877fdafded12f98e3013d0a6ba7d3466916a9715d8564f1b1c8292ad9ed0b6c629605d3c651da28d7ca7b1b986570591ba3029e8ff2c1baedd71df1f9a363791a305bd3c8f8be5b236c7bcc94a5bae72bf31db87e17a371fb58bc3e5a630a63dcb3cf3791ef101625b827f9969d3c87c28dc7eec8f43f050d7da3a3347e60dd3aae658e3bf32fae0f7a8fcd97bfd88eaa4e4957a7d8ec16b71a27e5a717f8a60b64c512960a23bee5d930c14b634789d47d238fda30b221a96b72cfdb3c50d7e4344331b69e7a11ed60fdd92adc3f252d5ffec0b7291c793d7b0e72f1fb632ca2469f8289fbc9ec7b1f5be983fde1d852f2c167f96adc7fcbeb71fa75d9474d12bf1db0a982fd886e08963e7fd267edc53a2fabbda2bad17dda0492e8caadf99668f78e276ed9f58f5557ecf3d39b3)))
(br 153
(pk 8 30 0x6ab59ecb17926b70dc2d0adb6697346dbe233cfc7cdbf933da3ce4ecd75c4552d6ec62d57065fd84cb28a9735a4f8abf41552e21ff487a2de59716950953eea713a14d2612f79baee549c9d8975268a93acdc562cf9e1c730e49cbd2592e998f5d4556907f3aba722362d9cb2b95d749f682eaafb61f95dd2e260bf6bab5d119ee334f6bf1dc9ae2cec293fed3dbe615f3cb44c7ff3cbdd4e5e9588dc3a59f9ac4a660aba4d573b5b8f6cc115d686ec6441ae9929fb679ef33be1f9b6cc3f3be1ba6a99ca66c20de69c4fc6b0924c3f0a9768cffa5d85625d6dcd3042644c627)
(br 165
(pk 8 26 0x592c9e84674c743e570ee2e7d4b737d86be2ca2cd48d9139e6d94f75c7762d3ad198b5f721f94db27152c225f09d1abf24cc6aa9c6746e1df2d2365eccff69dfad325177c956999748cd10dc3d970ff89fae56e1f34666e63acf1c9b8ad52c669d5bede5d3f73c5acc71a358c68cfdc47f13983392a0f5686e9d319d82295c47e689acd76e6866be5311b4df2130f65cd4aecfce35e9)
(pk 9 36 0x3f47e3ae0dd6598da5af23a84879bf282f6679f2baea78cceeade132dff4a8fb8b388fc28974cbe23cd795557a94dd254952ce486657461549719a54ce8546724b20ae96f9d7399c458fdc228c6e7bab2d8b06efa597282e9c138fcec22f8853b31df08dbed815343bea6c2cf231b6cc273fc9535c477c9276e40ae7e6faa4fdc58b5f9e886be4acc76aaa34933195bdfe0fd8b9a6b6989dd10fd4dd236c8d8b744c6fad38cd8bea3aa6a5c73334ae477c54969152ce502e8fccd1fe88d8f934a5aaa5726b1ba5e6042d661388852d294d274695c47343e3724e46c05522362d544c743fc23827c6d27a5ac99f61fb7c115a7b9ca9194cebeeac59f5a756f3974a699f4304f8da447842fcd75dca5a4e5a67a58da451548955254a583be4613969145d13315c21cfa648376d8fbce2aea3bcfba5491254d3e733e106e16fd12810f856488db63b08dcb5))))))
(br 157
(pk 9 32 0x31c5552e975d1266152994b59341119712f34cdaa63a530d6f1df0966b18cc8dd12e8dc39b5268acd84de32e57e50fc731318e27790f2c7150f7536968049cc399172a6c5d2f9cc8edac54b36cab3b51305f25d7b6589a2b9cce59f6dda557bf6e512d967b2db709a954f886ae04ba7ef38e77e30cb9aa25d97e91eba63a7252c94573b44363150f338380b399d9fa3bab1af7f8fca587f9eaa2ba4c1f9cdca9b1da77cc22ceda1fe541602f314b0ae0722cb5af619a417e9e4d455e774aab394b03a1a0396db9553b3b46e1e7cc1652d6ece3f8d01d1a3b5d3be4b8941f34cb3b11138571ede4935faec6e2acb105fab7038af9c6948eaa968ae44731df13cf844f9563da965711811b8fd14161cc37070e5a964c336bae9d118e6b72f8fd12b5fb9f5d7116598ef8d58cc7009d87d1a4f0b42bb539a346a2354dd03fcc6bfa078a904d0c77d25d105fae93f25d1bca5d15224683b032e2092f3b364be5895fa2a4f3ae6fb2cfd521fc6bb2259062af358aaadb09c3cc18efb90dc7fa506ed60dc8d0f55f3604752aeb45a07b52781e5f9709fd22ffef3e7c3ee27d335b)
(br 121
(pk 8 25 0x83b63f31b144267a68c539cba0eb8231bda29a3070ef1269dca5c66891047c16ab5df7ea6c0a7796cae5a224182f4672348d7d4cc73b6ba3f47f09f787f3c1f630892d4823decfab2a534b6732e8a512eb9da9743e59179aca69abbeea9b6709a2b5556fd2a1fda30983ca67b28e3eaa866d5681ed90a94cfcdb5d67928ed5ac60fa4cba7a11ea67e71ab6c71a4f88b3999a23474eba0e6dcbbc8d63cdd554e5fa67768a225bdabf24c5d73d47fd6fbcce7a571108899ef1e08dd1784c0a7aea0b5497e1ed19772d56078fd34f9babf68615d44a64a5f83bc956c627)
(br 119
(br 102
(pk 5 12 0x184cca6591687a6846e8bce4947feade63f588139e1fa1adb)
(br 104
(pk 6 18 0x2bd48fcdb665bacbe4570f2d199df973b5d44f5d1b7f273736d29657f9e32aac5af9024459ebf6860f21aa58cf5a76aac4f2bb6c3e43346c1)
(pk 9 28 0x1c70aa73ad67d96b17e9ffc7aaa077c8b473ba3486a67e6e2fd93c093a6fd3a0f1a77e8a3cefc0f84b38e56b3ab5ab9e30ae977fe41e713c739a212371cd2619ecc9413ffadc6785d91cd687367e8691c6916dd1eac439b058f03812fd9133ae94c1e7eded3a7e3e53a499ed697ec7c05115673a5aa8a4fcd2d3986e0f4d982b71b23fa3257fd7ecf570baa5a4fb4dd13da545e4d505a8871c12571e87c8aa1be4868f691282b75a2188f2d20d49d55ffb3ec7cb872d61badcae6c8f4f66ad1bb2aa27486a7ea582999d1533641e4eabb4658a50d2c8db98f4344d95cb15d8f6598fd31eb46b77b15d8f1f1ac6e08f3695d1c73f67a591f9163f8cb8860dc1d7e2dd986f567cafd349e0ddff76827834ad2cd74ed0a6c929ec4317378db78a2c5ab78ed052f3c73aec95c15d2ceb4ca7bfe11f68d22e659275b33427b4cb2e511bb28487f5a59fe4e57fcf36c8fe1c6945e2a114eb326db93bfb08c9c894ea9e59119ab090948abe78542a696dec59640acc946beba64d71c437c8bfa22139d354ce7b607c1538e4ad51e8fd848cb9df)))
(pk 8 26 0x29626f3c52f6e5c7a3282c4611f177adc26c7cd1be5e39d3984a9a1b1ef31bba913db2c0f67a8e34aef9ec5728bae27b88e5b2934a5dd744a63af74654563c8b4bb695254b5d3974abae703751c956ecb2363d050efe777b1e5706f841e4e9f82c67c8ea38a84774da5b3583c6ab72de3d9c37db97d3055a64aeb9f5615f0ae82cd45b9acd26a51193bfaeaf3277a4a60a61e2279a79c0a9d352511fd108eb79fa5271279c8451bbbb67307ed411b569e783d961aad61ab7177c48c6ba23cef86e27))))))),
(br 129
(br 133
(pk 6 18 0x1e780dc5fb843e6b44b4e37afdaa635dd15742f679df13c17957354cb65a223798dca45946cf4d81)
(br 121
(br 104
(br 176
(pk 9 29 0xa311862157acf4ba74dcc16597c9bc52219b0f6fccf5d9d95af3926cdb765d3df1de24be288d259368a346c37b92eb9bafdab24f901c5d25752ef7c07b613e299844989cb941eade458840de3557e5de7904e1609df68d5d36b6c7f9da35a3f9865967a28fd7ea3b39c82aad2e0702eb4847e977ea8e8af209db4e3ff778a47933a146859aaba3f628bb5112a2ef54828de93b65d3b329b60b9e51ad5cebb2c8ecbc03676bcda44dd7d092695a72d782c2dba059ece2917807bacefabb1680db437ed8e62a53bcef13b46db1f8a23b9c7df1cad6587c0f93ee8e6499e2e711fb4f14059f685b727126db971261f3ee340b7d09e794a45493e9cb3c94ec72027dca5d55cf592c59ee568cc33ec2e03053efe99228ec511bd7a4a974d97a84ccfa21113392e23d02c5cf91949893f18659f96256d927a31f9aaff92a4d585204bb6d05b7)
(br 166
(pk 7 35 0x5e31ea6b03809e5b63f658f576aabf4ae1e07c24a7ab7964a390f286267bb118deda5fde844623795dc5981e07d8ab7b9552232cb2c05fab63c8f8f33a395a6a8f3d4a4eb14ea761bdd5565b8d355283e138a514cc5e3e43d9ccca315514dbcbc966c4a5782825f64d4f14f07ac8f33a2216d932ac7cd22e09d165c09cb53adf4514955e5ba397399)
(br 186
(pk 8 30 0x84cfff7473999d4fc06a74c36582c53ad814881e2e2fad33ca9c7575c28a7257104b10dfe322712fbeb711059543e8a7576bb20173de8143c539e5963cb316cfc3e8a09c8825a35f9ff08604a4e0c99dad641a1f2d4568d7eeced8bece5953a72c19b5156e1129eef6630746e511ab88a37b36bd644a67eae2668a19d50f85d561940c05f50f15cb76e44ddf7d044c35f4e9c80d15e2360dca02747f2670522b3bb037d1c6b7fc868bef9479391569960432be855139829538ed0248b46087ef9ef97320d3b41931f9ac0253eb48a287da3573fe57b79b26c4da13a856729e0968cb275db46845f2d190d79e9)
(br 162
(pk 7 19 0x306df1176f751be157e624a3baeca334d96f8cef01ce0fd3e1ddd75e8925f1f42ade294e88d7e4a5bf92f4c8eb23ac956e48d8a2bd0f194daebab7928d61479928a46e76bc7a32fa0c7a8d26d0f92ab7a28d5315d8caca740d)
(br 188
(pk 6 17 0x1d12f4de7260f3b4661b338e82af8439b19ac89d9bf9276af53e03409e6c13be738a72c828a43cbd32b7)
(br 206
(pk 8 38 0x6f9b4e6e6ca3baa48b0149d6cb2d7946230de66146503aaab820755afdb6050b7ea8e055a1f16cccf2fa5494817153a1fc37ba9d6ed9d14c413a1a2bf6433310582b3812f1ba9d76ebffc5a559b0559b4e9647d4d98aabf2062cd0a352ed53fdb6ab1d9363efd010a3333e5cb3aaa8576481f212d9b5d9bc7eadaaccb337e98f52ecbabe5b2911aaee23b2d2d9b44f118ceec511b4da4b3b5efa4da2ceb5976ea5b169e8a4677453c37cd994590a330df363f239247dea0f1edb827169f4e25a2a88b6cae971dbf4fa32aadae6d23afd3aba290319)
(pk 9 25 0x4a2527485adf21aea66ce4da25030b6cfaaf815f4652ecfa17ea73e73851cd8eda88fe28a7446bb368da06bbd717d9cc85a959d4f0295cdb663f0f9a7c675eb7af45b3c63e999167dadb3b6c8e8debd1087f670089e2fd53bf209c3f36d642654e1b8cfbe30f8de316b5704e3b8c7a21fcf95b0f84bd8a34f35217d6f3946ab0fb585b4a66bd12d3651b82ef0382c3ec119fe4c435cda75b46f21878df1959453a9ac75aafcbe8af22384e1f7a2431566c2a9dcc409fa8173b8d2e890d827fc77378139bc7f395d81fcd87a36488cdab49b3048de210c082d7c5b7e19f52902e1bc2e663f1dd7a3581559b4c4467d9b1f0f4cda310e717d6523a2bcc375c3eb61f59ac828e6c2fd4fa3ce72cc55b83d0f2f4319b5f07c92d8a26188c7c52758a53d526d03d64578f2596bdf43387be81c8e17f386feb742de6c7d1674671659af8cab701a76915b4770fa7c9659d6c27ea66328deba3e95e9d5bba21e3ec7fcfe9368c1fdb5bcdd5e1b2e73210cdaecda27a7552bf2d96574075bf6f)))))))
(br 117
(pk 9 29 0xea973dbfe660a7bd73a69d5f57a69ec494ce2e5d8f9f6fffbe5a29494525cd459cfbefb4f705ff3ec5bea05296785d16e9755c1f32050bfe82c65dd015ea28ca6d24aeebc41f0bc6897ba013d4d8066a34651524ecba0e1d7f68088d9e175b16dd4163253cae874ed2fe71df79d4842f6e1dd6eea04bae5f1f6d12e83fccae0b3f7ef916aa188105e8d3ee27cdf452bad9d4a484ba09cd998a5766d7497684155505adcb63e7516e37bc7ccd0fa6dfa764692b3992e90cbe8c28d2e6676e4211bc231bca6ebbc5e05ea75025dcdbe57e75c5dd2cf05d2a4847a8c5bc7aea5f39d414ec61b1e75c7c76eae288eff94d7e291fc53a8298fcb254da696a4a5c3ee468e6a12e92c9357d9688e9d0fa288546458a5caeb97ace14574a67171d99db)
(br 111
(pk 8 26 0x12b3c5cf645828770b4ef74522f2b9287999779a5f107fb1117136e99a2964dac6c41a6f54577172ad82e07b3ea3fdec5a174607d1e9a645b19e956f04df4d1e71f4862ef6e550cc17a8d9cee919a50151cda3fa6d34ff0f9f4f23232f79a33ab33b07c775638bc816eaf4e3d41ed521a23f381f090862205ffcdfe4ce3de779902844a6c595cfa8c9f5090781f75f25536f2e977171909ad0ab57b38dfab21a0bf782c310f198febab6be0b87f47b55de0bc24da663cbabbc661d168155ae83f3c012a99bcd527261e01ba5a335f713ccee33ffde63bb0483d0c0a7627)
(br 82
(pk 0 0 0x0)
(br 159
(pk 8 29 0x18f3df69e279adbdfb02a2cc363c7f3c8b6650cdbf9cf59e050f4b6c798d89c3d033de586d531f0f4777ed8f1fbdf021e40645cd2dba94c77f90473af46f01916022e03fe7cf1397ca6e925755e80f13850b8277ed23bafbe3f93934061989c296d9ef93b0ca6466523f67ccd2560c4ab666eb9e82bcdff7d2a43d36bec95965b0c408c8a5f2e0923f5134f4525b9387bb61efb74619534959ecbbb99cf23cb385cfb14ba9b2b546f369299af9128b7987a445b9e1dddcb675df4a714bb079080aaaade9d1fbac93ae66cf5f8ee9d48eaabf6227d0c4aa0e33ad8b62720d3a2da117cd23b1f87c65c1149f5ff97)
(br 151
(pk 5 21 0x4514ab7aed96fd77914515931dc8c2e7d38e733e5dfb555e6e90ecfa95d493154163f)
(br 119
(pk 9 31 0x1dbb715de722a9ecc17fc3f3110c7705aee2926a2a8e3d79add96288a4721ff9aee21b2d98168ad797c7afdb2c455bc8f1763dfa51e6cc7aee8e865670322cbb464d9235851deac6642bb1f07c1c3b5a498cf027db28dee46d83bdfd4653d9cadf389cc51ca8ccfd55db360d38c24abf9548f645ea14e118fd9517ab938ea9d6ecd0e1336199bfae7c8bcbea6671fdde5a4be22d39468a6af19a5a0b57d35095fbe5de7f3fe5de29d1665d9101779ff9e674df5c37ebc5c39e324ef3933cd997d4526f85cb40c44e785a61d3a20ef5008b8555f2ed1e51867d48ccfd53ae0d19a2668d5172ec0ed1b328c16ef89bbb8482fde199fdc6c0e80bbd2703e70cb9ae4526b1547717df8294d67d51bc4667ab2f9ff7b05c0b82591cf5f900ee4f60600aee6cce4814233372ef2deba1177b6348f79c7a9768cdb0711fc149018e7a82e04b4d0d34c5282f79b30e6126725d724a984df5f38a5a76396a88d12595ca51b894c06920a2ef3476cc19a3b92597d43b899997cd7a4b95c4a3848ec12cc4aa5ff5de317c860a9b2c9363b3d8f643149069a59678cf219557665f50868684c84b07930f138d69abf07866d6553cd3153e2f7d)
(br 158
(pk 7 23 0x33173abf6ff8bc15349b175bf54242e9b6bc52fd7791e6dbd2dd994736994cea67be3e84f33b3ac52549017f7e6c07fbe131fc479dfaeaeb818fceb805525f89dd20a9b7996ccecf2ccb074bf0184f4f2c98e8ea89f7d527d9649aa67b7482a6d6e3b939b4755b8482f0784ef6983129bc98cc5cab8a674a7a2197)
(br 101
(pk 5 20 0x339544ee23f554935dd7a9d1168c76bb14ba48367999465b45)
(br 105
(pk 8 27 0x5cebe5bcffe012a99eeebf0c66a13d80694d5531388f14f1ecdfaef1e9aa2ef63efab7bbd8f22e91ec5ba1ff9f2063d1aa0b10d09f37e9a4a664dc79ec1fef8ce74f7d6244bc337fc1e5eed0a3e3cded442eb729bf40febe0b113b71e5eea9b5de02fdea3544e8901778cab729bf74374912940789d7e07b65fb390972894dd51485da79b26d5e99b82cb26d7a0736a8e32adcd5174db11e89c29ef253da773c42cf1f1f8bb89df22a9167d8fd553dbf5fb4e8ee93bdf298ca0774a6929e6ccec221fd187f05caa76a74cdfa3f927ec0bfeed87c3dc78882d55495dda3673974c5)
(pk 8 29 0x1362f5f330befc044471bf5550519f2d52df1dcd509e6c6db11b4ec66edea49f5e9a04f34b63f998de3b5319e7ba4666bccfdf2da5fa029d33cd96467d59e75d552233c4f0932d1b03cee6bc7f1330c5c3db35eac58f49dc47659368a30f051ddaae95fb3ca66536c0fea6dbb14d966d5a7bece66e2c79163b8a1d99883138cd6aec0623a333c7c9b08b367554c746637f5c656bcebdd906bf19a9977e68aae78919c459f4a746dcd8f83e9a5b3a87d9e9e3319afa129d099fc1bf3a26f4bd3566a747728da78bf36a3ba40e8de1f11fc9c4fdfbf273a568cb49c89bfce328ec7f69e3b9465a067c87d3a9b336de7a1)))))))))))
(br 103
(br 151
(pk 9 33 0x42576309d8f7beb204731fa722c72a31bc3bf5bcb499f2f9dabb9adefc968d3a178b6317edb61bbdf5df0f484c4b96cef82de6a63927b163c8165e949712735aee9e1fd897713977465a2d237976668943e9df0194f68cae76aee6b63defae92a758b17e989e532fd48e92ddce112cd05a4fe924c1e1d51365cc18af744267d18929df6d08c6d1b5ce1ea3e9ac5e8753ad197d77346c69b7a0e709ede6aa8fcfec795cb66de9e1f6a92af4b489e34f0ac4ae13d8e5c179e00861727f0fafb2aa4b5faf293e780da31cafbaed526c91e468cef91f482cda27af794394fd462cb6cb4db0b5dc277934646fd369f7141f82cb5fa1396d7760da3b14e8ded512dd5ebcdca4239c223750a7ea491e8a6d8d02101548d27fb4e27ffa75d756f68dd2ef795d4ba497c166d83fb090946cd4ed3ffc46030549c377782c4ed1cd2d95cc2da04785e7ab1ed531af5eff1)
(br 131
(pk 9 29 0x1f71b84133beaab6dca2db34d96872218ab361b96da736bf4cd1a5a7c815eaee277be60cdb9b0089c26fdbdfd18de795548dd2531c8507a8ebd49368f2cc13ddcae298dcff98f31fe692bbe7c7690cf66095c8384814272b99c683176e8c92b61dad6fd9658b60d1895cdabd554149b84ba5a3333be7c9e813013d0da03859fab71b19e8c6677c13c902766f2bd3a536664663c13bcb904edb0b1ef83c4ffa146dac59c855f05e6de39131782ced36e67ef86f563b4f51a3be572dbef51a784c369d52ade4584ce4b5efaf5a34dce813b3026db1a4f7ff35b069dafd83ffff1efd425c8f51aa39b5272baaa1df5bcf1c86b9b03bdf7ec91183c5e17850aeef2cb94460ae9c18bcd6cf3379009eadda302c156c3b9e8c8b2d8a75b83d6b188d1b8d3720f1396aaa637bf34346328deaac97295db697cb0ab78bdaa77c2bcef4d94fffb94bf7a1307828c2a639059df4ba4b46e52ada39bd35dcd3231854c0f3409dcbf6a93ebf55795ced55aaaef2d2cab7b162f0dd770569daa2379124caaa9cb1e5af7c51699b46f1df68cb6cc5f26b6999e83dd3339d33e4d9df6303)
(br 111
(pk 7 23 0x14229b7084e3720cfafdaefd4b2892da5758345523a5a5191bc324ae613f6056c610ac63b48d9c63682c4f6aa2a2cea49748ed013182fe9fb7492b4ea5177e13de8c49e2ab22c6f10c550f6560d7ec5ecf3d8a29a6c92a3c09fabfcc211ebe0bd59ecc04c6e0b20b1e335b144ff44f8ed059f2fabd13ccfabbc7d2d8104f20bd8c2414798da3d330e7c3f97)
(pk 9 35 0x26b7ab0fbf6aae101d847cdabb9a7748b765caa3b1efd946279876c7fe49cb1eba373df3d68c5e5589c7d5d2ee2779175add95df3ecf1e58e6ba4b636b884dfa0b1e89fd4086d67dd4d8ca7292572db467917ba5775a0080c7a7968c09318c60990cf61b90d026aa41cd7496c9391828be745d4913d56d3c4120c237d09fa39a5d0acf96c5eea9430dd67cda9d3c8f6682e66dc29d2d0528cf62f26a5db5dc4bd12f5644dc24a7b219efab8bbe99b4af9e227cd6179df535dca367ad98414e45ef7d8c9a01b6928f5f4f9d183ce7e1e93ff372e1e8fa5e9beb81e44e5718bf79e9d554c63be3d68ca65a6d7be9bc2927d04789e2094e5cfb44dd9b141e8f63be874ae631040c7e594eaeecf974d9828974a2baaac2f7933cde535b8c4034a0cb7477548c4b2891bc5e139f6692ea349665dd56ed))))
(br 100
(br 131
(br 117
(pk 9 37 0x37e70f195af36af5a707e769c6f16f5eaa8bda572cbc60a2d3d75df194da9d6bce509683a65181ffa87c652f78c16eb8b9f63105edceacf7631ebf5b95d76973687cbf8d9d5999da66d72a1251a74ce2e9b9eba16cc65969d5232a25e35df28c8b7288c143c2de719511cf7473ecceda75662da980b593cfd74e80ab6be69b3de964e699f765d8f98f67334d3ec6cadb75be0f8fe1702576f68c56f362dcfc048f07dac5b0b92011bc159e22f39f6f92dad1f3d577dd76bd3a51b6f7eda3189ca685f9e35c92d873d59926f4330af1b6f11b3ee96e66b4eb7e521b57a169d7af5c5a79e6e9685ce668d3059e96728f2d69ee2c78dee536e717fae22c297a45ea2269beeccf2f9b5a617519749b9ca6ebd9335e0a2f1952564c8eb16972ca24e552bb28cdae56ca055e8b7ac996a12ecbcc8b68ce4a372a4ae9e34d7cbaef339d32939417a99)
(br 107
(pk 7 24 0x69b3e2eb3e98275b32c889c3e5b23628b412d2cf4491ecb02c7846acb5be37eec1ef4df3774f33805bedb48cf4cb4de1ed9db4af0fe7b019f88c032eb7021b6bf62f5f5df1959e47af4ab63c46d5548de8967d8738daa6317a6ab63c4599830a65ddf5)
(br 101
(pk 4 12 0x179e6536032d2d9eccdefadca66d)
(br 105
(pk 8 22 0x33ecee52f8289d4767da3464c174c3f076bc37b68dbd451c5da1c4728e6a85f3f367cb3994d3778fcfbbd16900b5bb65a3778bb8bf5c8ca0a076bd9de41b84df7efccf9f33b6e99a228b5e75727567cbf72d787f2333e14b267e68a2f267de805c12dde53607e789cbc686da071bd12e23f5eb5ed5c226c047ce328275dfead78c4cf9fd334f099667c2de51e2a46d0fcebd4eb5e2683efd9ebd615b8a4dad7bae2882aee9d2f531b452ef1a78668de13b16adebd1e754039c0c6d17bda3e4bebb8de89f69ee0a8eb736f57e808889f1e1db6eef7be67309cdfae99d5b472cb5be3c61eaa6d501b3)
(pk 9 36 0x47a483062733f24061714cd99afdc8755f89d6f8301af1b4ccde6bb9f334063e70b4e1f3ae9a680d6e373e4fceab71705878ae0e37275490f53e2fddde3139240c07ba079fbf453b785dcbfd56e270181f74165799307cb951dfa9a2fcd9980d25772c87846667fa3c4f57bc844f2bf24cd07f1eba21b8bb424793366d0393662bf55f5bc37e491ef65b18cc9256bdf1a70b946236aa241e2f0439bea071f6cde4166d1beec070273f91e074db510501d8f5dcc4ae09d85357ed332906e080e9951cc7bec7e17ebde433a78fb666d3082b55a7705af5fa8eeb98d34678b2cbf0b7be5b2dce003358b63dc4375ddcae897c65794d95de60dcc96829f79d76b7369996cf6cbef7ecd3670e739fc537ee09a2478cae2c79e6e3d57700f13a69beade027f3178cae5be9efd8fccfbec07d7a8ef203af6753ec31b7665b8f96c3084e7b4d28d545af72f21f56f6a969901ef29a5a5b3db3859e607f572622075473d9a6648fcb3bdb49bfa05c745caef9648e94f7eb17d5aa19d7bc82c6f3336dd832bcddcf07ccf337a53)))))
(br 151
(pk 9 37 0x5c519d7ce670a7db4325d164471708bcedaeb9c62c19d4bd8b1bcda67d1af4b29d3fed4668cfc9b46171fd1e33964b6317b57dff1b9379445f992ea60879c29ca47df87f3673c5269dda5f604d34ba8e5a7b7f817c7db93c465dc27646593f39867f88b4d77ced728288d3ac2d3fbc63c9eae67031ac073e6bd2ed0d27dd5968a4a174d68ce416615f9ac2ed0c1462d1915d9da68c5f172ef2bbd76cef369e33a5ea0bbac52782e975717f9c2eef418d6970bae88d9f3d8efb088a3c0b13d7e6888d9f3d94dd515e6fd95e4e61b77917451e8ca385f4f4b9b429e526e799eba534be9bae4f119348bbdd2c20070e789e77de63e07e3ed1628cdecf390fe4a8e22f3bbe692f7ae97527bae3fb5446c3c49d5d7be21b882a695ff5770e4467b14aed57baed3aeb5ecbe26f9690baa5a64a8a72ae9bea962cb22f42403d9250ff9c71bb8bc948b5e9388e8ca4ad0d743ed3bf4a7b5f873c728a4ad39227)
(br 161
(br 165
(pk 4 11 0x5dc7a312d98ccd7596c7e9a5c4f)
(br 123
(pk 8 26 0x5dedaf03a3f61699046dbaa38f7df772af88de3be1ed9f56f91bce4a37be4a138fc09a6ff0f673729b0b6aa46f23647b5e3be1b8fd774f63c0e302ef705561710406519693fb4f1cfed475d1fb4daf7935e7d9b2379fe1bb1ee2139ec1c51c375dcda4afd9e513e51b1e5b5d7149c0cb92e36f7ab8621f81d0b91e7f5d778863cdfa4e6cb4f717536bdf3b4652d95d8c7b02ef6a3aea529a5c6f63d689449ded68fc0eb8ba9e8c6613d8e93fe992a686e69b19a6a61e6b2b9d79b0fc1dfb2d6ac9)
(pk 9 32 0x2fd9e77bd904165a2247b558f7494c7a631ec4144b3caee251b54d6071df0973de37461d68cd6d3c45f2d50197eacaeef1fb4de40a8d1cf43d41b1e1cbc93c679fc23efcbfeb9eda36793c77de3712982829dedc5efd597e066d2fc897c67df9e813df2f95c09051101b558f1df5b0411712c491667a8c6f1f98f2782c77d6867b9023d344aed3daac7a8ec655100f57ecbe09e0f335dd0eb4c1632b7cbeeb8bb546fb18f63f9e8f2023d13f8d9a78f1e5fbb8e01efc2fa787e060507f7b4a535a1e888b48283b265e02b3c9e113dba0def2719293b5e6d05b1e5b65bdf0191e63c050f3887fab345471459b5e71bc7886bb793681fa60b03cf204a382ef6020bef0fe1a251b4cfe7522f27b424a65bcfbb8bbb901a4e0705bbcb6bb7cafcef806e97e479e86f9ea4b1e02b44e18d56063f22ca369e4189e5a69dd0127b2e1e8f2031e9fbf7c83052adef89c41665b2eeda6333d74083f80946273b4c63be036a95c4136b908279d3c026d365a7b43712b84e0e1e8efad0430f337bee8ab798cae072d9251c067920da78896cbe1)))
(br 147
(pk 6 24 0x29e99ef897bb7e048a7e48210427227cb5bf601bba8e0b713d8d3537cd59a62e634d92e17378a6f334d3519da573375)
(pk 9 33 0x3b203cde7c7efd1a552296be4b95a3024922c7937de0b89eb57b3427129e841e2d50526d9f16d2dd86f25e93b4976d09eae29a5eee24b3e63369ac0918b2dfb68c92b415127b13c10cc262f967c08127db46fd319da3e3c9b59f138ca0f44e95779a2974dd1de94bf11e2ec787fef07d6d365a1c97968de794d0fb949e61530de4a93e7dc40af402da5deecc2cfbf4172e77996044b9f4db8b9417ba67db5aa37a5dec2780db8e4e5309a7f79fdaf03a7b23de4dabb7132e6cff9df2d138dacb49d7abb34e5cf43f8f4f3fbcf0721bf4cb49b2be512394a12e7c05093cb1e16cb03e79edc9a8ed197d3607c9174b82af47ae936b894eac9734edc79172deacc7bed3667ad3df27a4c56784ee50797d360a3129a686ebf2d87c82f7dc40ed563d56fd89e6316cf4a34525cbb3b4a34e8f5e5fb75cbe2798edcb4daba92ccb73a2c1a03da757096582c2ef2337b7e97e7e146f26f199df1e4c4b6c7809d7e7f7951cb638dfa5a463cff5620af4c2daba3f49c79cb025dff65f93cbd3d109e505c09653674b19d3fb1e95c8f5)))))
(br 151
(pk 8 25 0x2696295a63f69e4218f494c223be0b2fc9e4d61116a8b80a4e3f18446c58ef988aa4182c4f9e13cf2e9618c27f33d0898934d0a1f73426d30161251df17ba483d19849534a68ad188bdb2e07c9ec5ab7ba4262bad4bbe891d9ec6d3c6342b609da724d9f37356f9a2aba88cfa2f7495d27de4b6750bc43ec5fcc9769b2dca924a8a9a0b7719613cda77dd27d637120d7779f783c737fe5b2bb18dc49fec0a714d531fc9af20b3472ecb729a38a4b9542addcae4d1705fa8ae942d917d32f3c317537d52678b87c14fad189e34d368fdf)
(br 131
(br 153
(pk 7 23 0x74ba937346f55e31969ebdaf33aabbdf3a898bc09914471c75ffec1f0f59ad9346e4d8baee14a6f3c3def3fe3f3dcb807f5798bd34079fdaf69f3c3e5a074bbda3499bc89ca6148c4eab6bf7beef279aa3be0a1f3ecae5b0ddef94dd276bae9d68dde6697cb)
(br 101
(pk 0 0 0x0)
(br 155
(pk 8 33 0x49317a4eab11af4cded2c8cfaafde618927578a2c58621e24d65777eaf5343e37889e622b17eb2c06ac795ae4020e938c622162c5e4ca0a5e7bc3cba26fb558b75cb43e636bdcb313bf607c623bcdbaafd9f573a87de7ef86e5b0de4f2ac2f78d2709d8d35efbf64189fa334c660df4d620f247ebd5969da55f78a2328ef95cb627be85f13afcb61f3d9befd9267d4d49ccced28c7ed3ab796bdf5e89f2409eb7d4445a579b09c5ab20784f3448fa67953e9b4d7d559a31b9ffcf8d)
(pk 9 23 0x1684cb2e961298ae749120d3678fe57e4de7cf607d33f4ae333ee341ff1afde4ffb9269a422044d632d94cb2162dbe8b269f04da66bd05aee5a27074b0f46538d1f62dbeafcf6aa20df3e88e531a40fa6027ef7c572d88b957778c26532f9f4ef8115b18fabfd8bc93fffdf0dc5b0517aac271a67eaf2d8f28dcacf2fa37e4f7c2c5b610f5da1e6996e495cab51c465b7bf77012f93d8a53649889d23b4ca66075567b8dd198f30998c7df6785fd261df9ef8e9f7efd9f7eb4622e47d51d9eabc934db4f63cd1a0d25e43cf49064995c44ef98f798aae0bf59693883798c7ffdfa02d333fcdcbc82c2ff7d4f9ff7be5182c83bb85502d8b467b1892677d1a18aacf6e0af58f46912d89c0b2fd9e49b68ed295e84eabc0b5fb46e222498933bee43bf2422bf1eb31cab96d8c7d053927f5))))
(br 153
(pk 5 15 0xf5621ee9b46bb88cc62e9d1e8299b8b08bd25fb7905d5dd44f)
(br 101
(pk 0 0 0x0)
(br 117
(pk 6 22 0x16969e53748d9629d7667b15452cf34c2e66a31a379ea7d05318519e7af111ad94bebd179f47dd934db9534e414b481dc6c4b1ef3bdb57efd11bdf)
(pk 9 34 0x2efb7be40ee53d87d36fd0590622074feb15e92a12259061f2d25182c6205eee2ad5ee48487977e2307bcb6274ee79da3f2bb46fd86e616bc543134dc90bd29d42c5bd3c794db4f71cf88f16506cc0f0a68c5fd21e3e914737245e0a3e09d1c0cbd70a989d1bd7d36658772fea0bfa73e06e5e5519a9c504cffcd8b61f5bc7699846471a54fbe82ed1964ed24b33e91b276292aee34cd34c1ee5253a70e7837ef19fe61882d1405af479e7c47fcc416d7a122ff5cfa29dbc47cd199466938c90faa4eb8789e3466613a23fac5a684a28bd5acdcb4af494a32b96d3677def87e58b2d8f4e88b9534465187d7a4acf985e73c5396caed1b8b182606e1392c69985e3be34a741e18e0d23bbcc17eced4d2b8b2378ae058c1b98d41077c4e5713790558d79c95881fd71bffa2e114fccc5e4557177e8efba4c7a30a0bcb47770931a8f18613178ca8ae9252977ac4b481c46fd39333ca8c1568f6cf2d86f590b645273dbcd9e76f512cd234d203812378bdf3d0ed1f079e63167da76bd7a1f4d56f07f17be5a46c53925234f556236d))))))))))
(br 119
(br 121
(br 104
(br 131
(pk 8 26 0x3affa1ea92e314c48a7eaddba267ac99e5a89339a6a978cf4e22427bb2a378ff89fa83ebe3a89c8c7f2aef3db540e1995bb2ca8e4ee7a6a12378be4638d62ea922e2ec7c895ab759b88d57aef97dd74ea69d5525f11a6baf470a0ccdfbb01178f90de90180227748a55bdaa0a1880a5c1736bbe91d353a75decab01b6c16e4a59d737ba8064b51a9982d2406519c88dd92c45c3f7e5fb54064981cd6d1a49ecae227789cef554ff2ba49be0b51c7e07380e3ffbdff7551c3e0252ee813911bdfa1137ee876d41633cd4bae8185c0fcd7ec902f4ea9757499)
(br 147
(pk 7 20 0x77c9c6235074d876311bdda2d8a4a25ba05b6d5cd60d67727d187e445a939edb63b1fd4833279734657174d355481cfa16cb1fae8a96afb22cb893ff80fb62bf50d746db33a1844f649ff552450b2860abf4c92a6c760f26df649342adf9ad96976daed5e5d3d80e6f55ea93fd2e2f7551dff0c74627)
(br 151
(pk 8 32 0xd3d5d9dd9589f62aa4a4e52c8a1f67db906916238b3a31e81f8ad18599e4307f2cf6683fa4554dd346d6728aed1be669173c5e7d168516a519bec66df15c2dd22bf7b38932a9ee34f19a33946ab8fe4afdf26bcc4a5ac5fa3d1941669ede686f2f35a4eef15f3c95522ca4eb7ea77a4bedd2ce49c2911a38a1f1fa4b2cf6ea76055de458de4a6a45473bd26ae2182d6e6b9707a8a979a2f1d87b75526b13488f9772dd7749f4ba14944d23fa6a25443db3463463f1f5db433d81d31589fea39f693aa44988db8b4facb67dd1ea5c1fbefbc5521a27)
(pk 9 26 0xb26a92445133d6844afded38bc948919e79525c6a522fa907c3c3483fa893d5888fc5415a37795c55fd0feef69c7e0e3394dd0fc7abf779f62a8fbbaea304892adc4e08c0f1197c71edf523789402aa965688cbcb7778b76fa38d7f264ddd8f86f1c66dd488d6f14b12c5f40d0bcf431009551c440905964ae928ba317c1ea971b7c8be6714fa0138c7dd503d2916747dba378fa06c8e2c4bc7ad5333548f7e24810242b366083fa32cb6eaf02c7d3d7781c523fe299dee6bf047467da24b7b2c0562071193b761bee9f47effad0de5e17eec4716bbc86250ee2a4cd93a3b1bd7666ba3f3415bf335d1871536939c189f654ddb820e4d1f7fdd404945fba1891347578bd6e271284e4d9785f7617ea86fa5ce14d1c23449949b1f0bd642f660fcd01ee88ec51645e299dcf17))))
(br 100
(br 131
(pk 9 33 0x2ddc916a96582bae9d7288c2e28b5e1bcbfb7669b087a8829bf3105e23851a38e51d2dcad58553672061f4ff7eaee5911bceadaae85ed3c0f76418df67a6aeb4e9b153e866cb0a3d5c8cf543fbfc37950fe65c78ec047e33d3ccef3070575ecb171c738196219e75d3f9fee0b4f1f9f42fde5b87f33c78fc0eafc8f0ffded3cbf072dd12ea2a6b10d77f3bb0fe18e3cff51da80e17a3dd9015bb88a9fe019a91b3338f1b6a2288ecf3bb8ca5bb7c05545c9189c5bbe5c80e2eade76809fb77ca6dd8a8c6cdeef058f80f3ea6a745f2fab20d743ea6710fadd342afa9d1c917e94e4845771feb12c9acfae4a61de7977ab5e7d83f96fdbcda795cefb73556f7e82cc9772e5597eec808382f96337d05daf1faed1d1f5a8527d4d7ebdabb83f362f145d958b39ae3ccb0fd1cfd33d3c672e754d5d320caecd4d8a9f41f254b)
(br 147
(pk 8 22 0x1deef737ed7a5c161fd28c99cf471ce441fdce3c761ce4876d47d4d678a154d752522b511ab0ec95d4b4a4a288934fc23c68e1a9d854fce473c44466a47cba87b2cce14b22f2f80f2f9fca20745389aa517e623d1458f2fc3e699c885f50c6367d3f3cdff2189c4a490f6ab2c547a5ff9b460b03da889f45c721c991ccabdc44e0f7781e0ebf9a49ade039482714b538bbd9632a2be827e881fd6e99c63cfe0b7255bb4a5a5cce0e56f4aef04e44e3af0edbe0bd7c76a93f0df241da3c5fe26faac3b7688c59b3bc1677a5194bb1e450757)
(br 101
(pk 6 26 0x1fa96cccaa48b0c9483f99ce2317a6c1966baa92a441e3b68c436aa8e11ab711bc0416111f2283b1e7d)
(br 158
(pk 5 14 0x573bc5c16076abaa2b2daa5977b31556f11d582e276703c0e9b92296e4d58f)
(br 151
(pk 8 24 0x62cca8fed1addc41f3b69c94ba3bef05b5e6b49d2452233539268437bc6f491db2dcb4ea96bc0f737334d17649baf26f2b3c5e542f1a336287b59ddc29a8b58545c1702dd5ba2a4a4e7ff98fb77b5138cc71b7345c9a9ada7b5e925705b4e718b9c21227ffb9349d3a76bcdaf1e8e6fd9acae1a2270b9fe76a74be9afdbf4aed3c7d7e0b218720aea8a2a5933e24d4e58489df2d1aa56e4aeba741f9176bf4af76113edfb1e8bf393ef7648b326fe9c98fb4f0fe490d6866b658ec73c54b)
(pk 9 26 0xd12245144bfb261523563352c0414b473cae7790460d1fc5558a3b328bbc520a17879deaf7610d6ebb957fa378825747466e43d1579ed1a6c147b76020f6a1105720841688a48ddb43078de0b658fca6398f8cf5fa697c52848aed0c3c7e2e297aa2966f3928c1c7267b528c86a7451078fcae3dc7b88bf5f07946e9298de720a9ac7b943e3dba55bbc0e762ed755744175d837449bca590a43c0fb266aa9b88ec6f12964c3c8c078bf5749157c1f2893494465e2ee299ed133da97c6f1db888e6c768d534fe28b4e2f73f24514b290378a26894d5888094b12e78a5dd2b8b8b26f372828fc5128c5ed17501716bc164122b922e3c0f6b9c1fd58a272072bae83ccc8a419233da247467b7765363d2aba111f01352fd0d32c1c224a71bef2247c8681c7ab7bb2ee2a073b0f9e4c5e1e229b0624b9e9b0517adc7b76079bc31d0f1ee861bcff3b0ffbc66a7e6229fd7ee435894d024d66363d0a30932c0e2f456bf5107adf1ee227))))))
(br 46
(pk 8 24 0x152d55aede67fc17f951c833da48b6ecbe49809cdca63e030aa1a8780c2407cf21336e50353bae3e848f01aec54652521a2affc5f07ca9297305d9d76c190d1a5627b9a01039c8a80d7632928b997cf6930930711ef6833fef323ca18bc0717a825d804aa17931ec0b8f8a80cc57750c8a7fcff5c75d906727f22d636034c40b1a24d9f74e5053529f5cf3a7cbba399007018cbdaec9af93025ff7b0fcb83e7ffcd0923d369720c1f5f0183c5503bec1f01ef1a99a6928a188f6862a969a2ec94130493682f37b3fe3e3fecd35d707b3df63fc0b821da0c7f77)
(br 82
(pk 6 25 0x1c40bbf6766c55d6a87c596a68bfca3a6b3039836483e1e22a6b937283c52ff144cc64bcf64515f31ff9c76310efbc321faa90aec1697)
(br 91
(pk 5 15 0x15596ffaaa9d5d79bbc0e0bc7aeee0b4e297987c2e09c1d96ef05a5d24a5a1)
(br 102
(br 84
(pk 8 24 0x19e0e85f5629589af50de6525c99e2e67f048d3f0e3a5d9e65984c464a728a03bc45e05494d8657c96dc310bd3e44e7750125f14a6d3512170a73cd5243bfb5095268df47dd1ed7725353054fa2a6dc13ffc575d40d471ff1fd34cc71dc8fc069b98f54733ee97782382f628a9f892eec1956ec3890e7988e6edd7052f85c945568c43773ffed17a8e18de797c15376e7fee8cfb7a7cba06b466175df79744d72c5b4e64b29b1be2e1fc9548e7a9a8aa5a5dcbc4d339e0bd594f9899e9b76fb)
(br 73
(pk 8 23 0xbe35e2e549939b8be1d1be240fb8916d3997219395db1fd4661779b8e772ea131db88bc146f1182eccd387ccbcc975df297752c745a72ef68c0e3205f321a2a8e78ddf33e127fde607358aa3f1797da371f903d7724fffb4ffcd34ba2c591d11dcf2fb4f1cc91df2e464d7d079ff172ed0d07d8f71d043d0bb50b7fecf1eaaf77b4639e2c119f52af2add0ffdd5dcd59de6537b525a7661307f5ccf9b24e6bc2631b1fc944a9f358bc523b937d4bf4da25c11fb4f9cf6ef4bf10397ed5a33ceee2efffeb9681e5503)
(br 97
(pk 7 22 0x33eef779e5a692820f3ea6c86869f6893ffc1a1ca4ffea8bc60496446cff5f33b559ed388c1e072dbbe851494cf3ff34fa39ced7a5d25271687d1e4d2f92a8ed3b3c519b3c56ecffaefda7fd41322d18bdad040921a6081c837983d9e4a2e014a9ff9b69c1ebf23dde4ae4fa2fafde64aef660f8b82f14d5152ad087eef8e64816ecf30b81f8f24d4ffcf5)
(br 44
(pk 9 28 0x1762a8c9147c2ea3e799e9575d73ae14fa0d2f6be1fa4e931ae5ccf21a47574bf34f3abffe071ff3d8be0771e55f7e54c7afcc747a0f70577cf77671350f8ec2e3292498fd77cf68f1ed29d59fff49cbe6fa1490de06553a4c764a0fbd99e26a7cc7b58ce5f3eb4e8a4a0bff8499e4990aeb08e74b59337c76bb49f327fc5f424b4ac98a4413fa4e3b3daec1fcb0ab5712e449f65b9067d5e88e075f3710576cb3f893291db9ff826b2e09ed56352afc99e8a849c5f5360f350ab8f3fe337614ecc947a3ff1415364a133ff835f3ff7e175a0abc1070d4fa9b6b60da080d0781fae7c9127238e26171a58b330526fae073aeb21c77d2c3fcc0ab8fcf0983d4f81d41313cfbc3587828bcbe7b4dd18928a29c3e62d3d47344ff3647f49de624e6bb29539413cce3ac4193389a5bda49df8634f8aa0777b46c1)
(br 55
(pk 7 31 0x106eebb354b87cd3d6b4e2d4a5deacce064344daf82a2b065947537fe034095f9c73d8b53ed0cffa0cdf07aac47dd8b528fc5531126f3ea20ce3ffba2fd1c0190ad3fe8a3e938fff12a9066f83c868fcecbbf7b4607)
(br 103
(pk 7 19 0x26dddde0fb34d8b5774d6ab3c3fc7feea5bff2d20f282cf1f85ea46a66653ff27d44ff6a8de6a4acf0fe6bab4f49cff81dd1deba17711faad37ff49c4dff819e6e250412463ccffff90e826b377282594f3048aa890aa5f14f33d8b25fbb8120f15649ff4342a9a80ddef33d9c64812418faea7fcaa04bcd5641b93fff24350b4607)
(pk 9 34 0x678c99faa1775cfa5324cc1a6dd10a2ce0d04db7b066f178e2f695344d11e785794fa2f75efc6b0517b06cc18f5ca6594db7338aee849540b75dfff1af53aa1a1cf15da5c3e25bbcb57e04cd5dd36d73ff977474069b98aaf1ba2a7c5e8483cffbcce3626ffeeda8e3c425ce73fec13ceef83933ff744739d094d83f8a5dde2dbb9ffa863d8b8aa07cf0657f9e7b78c5ebbe9753eef68c0e67ddd4100334a6d37fe944dcf01a2aba20f53e3bb4607424ff9a6e863d7874424d31ebf195db4ecb2d3db90b48fe3125975cea1e170fed4ea94c4f30d4e21ab0433667cd01aa7dd71a4c4b2531cb51c8241eba3e971a964aaef68c0ff27fd2ebbb883cb5d5a377d1c1a89264a663498b5a68aae89658378c2a979d1bbffc42df00c7e93a2a5da33fd775581c3e5a0a53257549f330d7988d2d38a2688abff49c5e7f909411c74bb46bb9937d968f3ffa08622e3dd1c9b74097783d7c38aaeee41ffcabc7aa18fe5aa3ae8fc71cc177b47ed)))))))
(pk 8 27 0xee172fa6a6cab6672c794c95aae91f357d40e199127262fc13b548de76bac507fbc0f333d0c58f03b9314a0c7ec0d17dace0e56beee8ea7693ae90603713dbda7dc90a4293faa40903b5514aba3bbc835dbb17c5f5d77a4929da2409704c9563d8f54720da7397d80d9d2514ff0f817ab37ae83fd471dc4881e75c14be894926c547d9a8e537480c17194aceea0b4af9e71251b3baeccfd81c50659a8ef949cd59d24ff01a2dd8d0be227b3f80c4dad3d9dbe5765e4597)))))))
(br 115
(br 104
(pk 8 28 0x1ff33ab05f5747753e9ec9464446efd6aa298249a4e3b0f8455610b3d377674738ec8b7e768de237562f5a45e0893f19fa1891ea1133db1692696dc5b960590c429afd254e94672ce7d1bd14760f6ab2e4845db395b9f60b322d0f8b4f677c45d93ffa1928aa50409bb21b2e134e8b3cebb78d13e3f9ecaba38930b67965d91dc3e93a1c78b4971bb55270fb1ecb05bb3de11673ec372d21b745a49bbd7e76b1e1f1d98231032499d081)
(br 100
(br 113
(pk 6 23 0x177154bb4c3755a4b3bb078edfa338a91ba9b12e447c71bfcf69e5dd560f494d6592b4e315fbf4a32ec8d1cfa1f80c1cec9485ebbef0bd84bbe74969e9b3ed881ecf1701)
(br 153
(pk 9 26 0x33dc99936726b14bf34d58b2e24483089d27f688521ee17d87f1f1ece2e4e2cf1e1fdfe1fd47253331b321fbae8a6a669b0fc91d3526a05ec6f88fc43354d3db34dc9c84f14d9350b4f7221689098a394d4949cd247909cf085a25390949d36b131f85a7bafed127cf3be1b809ab2ac2e9399df9d733c88f4ff5899f7e1142435f2fd33e3ca2717ed430cc88ca5b70cc898fab16377cf109e2643277ccf3f14d9e84b11eb08b97e8ad4b79b9d10653e4eaa88299211adb22d371c95d158a6c8aacf63fe7f47147fd8ddd927409392575dd919218647f1f85612e89ec37cf275849d6645d554baee8928aa6c14f6194277c938fcb83e35b16923f76552a3dddc52e1e113af1236fd1eb4e4225e68e60a4ad33332711f044c92a3c4d32e892a8edf0dcd3ccf1e4dbf07dd2c411d676e1b99156710da78fcd13563c3e7df787e35d4afc17939279b0e7d907e4b389a849bb7bf64a17129cce88dcb2fd18e107)
(pk 9 34 0x344c948339d063b49f393db2c04222f194bb16ade2f6a2ba440d9e0f0524eaa6c77c923284f7c4ce43248fafd428ba780341ba44344745071746f67cba3d753b25a891ecf658f415366a21bab55a783c76fd3d8440a27c0f2725ea45dd14fc4245fb3fd62218a27b1d8f5facb69cd48f0de8e191f524ce6552290dd3a89f971d81c8596cc51d08ab3dfa8a921ac0e5d7769f560e622067681d44769ecb49c0e42fb0e65dead471702907921bcf66a0f14aaf3b47e2ae246d476bcab030a6489a86e8845f39772c33abbb99e28e445a89ecfbb11e80ffa326a8100c9efc4234525ca3d58a746f33bf0d1422e47547714b846291f6e01ee803b340ccc5239a8eabced7eba4a651a741e0a3be7b014d9f557c476176167add285d3243240e3980f2e7d8f82173c5625f4eaeb3d770ba4ecb010fa8f8f03f99dbb55d910da19a8de0f51d758f1fe749c040ecbef)))
(br 107
(pk 0 0 0x0)
(br 103
(pk 4 11 0xed5dc65fa1f67add2703aacb41ba1)
(br 95
(pk 7 25 0x2ee25c6ec2d57e9edc985d96bf05a2808de49ffdfb25edc7fd47662a294d67896f924dd772684177ff865e485dffdd16365a032e209aa6ddde37c9dadc631b10412171bcba06cf7264403361fcc5c4c1)
(br 93
(pk 5 20 0x1ee693f7e84d6a7c1624692ca4d597f1574832d4b9260302fbcc101)
(pk 9 34 0x2dccf1df10eee0b49d9667224167b4cf847e61886a933858fb3b99c0d68b5c997c733ff77590891507adbb51ce38cc17d466f190e987e5e32ff43ce617546cb25e37112069596938373365806941feec07d467473aa36154d25dacf116218e171b0bb932f92a6dc5525de71bc6e0dedcbbeb143997f9d097107ba9fb75032cb43d3cbb9f638e0349d960befab086a391b19c473ecb2cb0b80df57439b38d27d925d82a03252f85d36518dd9cc312ccbbd498f1c73106e2fcf3d82cce39b1f6e3302c6fd4bb87837ba0e76e46e48d255bec2fb1208bb0f6b9712237b7305273446d22a6a32aaa6190d37da701886ba3f6582cc935c5260237d209a9e178c691deeda684fb1431f94637b892812cf672f8a606ba0851bc2ade51b384d8b30af8bc669422d4239e643319594951de36167255d8a1648ddd976645f348bff60948b0bbcca127d882ce92a96aaac84c6fa4a66a8a2da3bbcf6cef1a6da7ac49d3f0fea1bf629954fd9992cfff2624ba56788847eb13d90c2aa51f79e0fbb0cfc8f6c567495f38929f66a593da557799eee7d078fc0c42bb4549ae8dc21ffa1b2e495f9debafd8c416d563c6e9381)))))))
(br 103
(br 131
(pk 7 26 0x276d87dedbeba91ee9154baeed186daff51d6dcd95cb55d73e95cf60b3eda737d2ecc07630af13daefc94d038ca6337c7d9711be59f69c510ac4a74922e07a982b545e06118218798ccd772bb4dd20e6f95bcef8bcb7019562dd4031574be40426378a2d37562dcb3da76aaa70925fb3da5c167d4dbf406bbb4663756a018cab4d33532ef)
(br 151
(pk 8 32 0x4534676ab9a23fd1b16b118c9dfda5094c4f4436822aaaf152e2a96fff659ec597291b69c6bea3ecfe022ac5a2ac40b4aaa8dc2a0b74b3c55658867b7fcfa0aeab77f8635901490dc7c9e5b9a88613e5fae494516a5548fee80affba5147eaa969feeba494c9fe60f476e8e29182fe0c41aaa4a0a6bd19fe17279f4e645030535d74ac51456493c9414461182e5c7aec805ff9f0b7462db75552e33530bdf427e7886fdbccef82be8c33c198dff72b16768dc7ab17cdcb1cb19f99ec9e2309eff01953147d67911ca6cd3443453ccfe0a6982bfd2e03118587dfbb64bdddc45a198d15b17fe7fdac047fdd7262cbe829a89c68ce6023bfde16cbe1)
(pk 9 28 0x19f3090eadd22365829063c60e288d2d50537d5bc1e59129770fe6fdb298920e1bdfe34b54513525039a2b2e5dedc8a410a92b31fe03a5319f63102388184de657039df77b3c452a58e795d6e93bbccc4113c77cc62e55e8ca301ee92f8bca34ea682a28b4eada7ea27bcfb3c14ab15698091924822af08e305a50fda985985f8bcae2038c294172574a122a7d7664e7c1492d47a1ff291789decf6c93a305c7ce630b95d2070fc955414cc692364a208ef80e0451779349e7d0b8ab3ca3ba1241ecb11b4c6f0510cd557ff30c49a99b2c8317c2ee5453505db68c58ffe1207777e8be7e939577aeadc62077c946a86e4d9e270ef84e768278a6303946b7678e627ad05648292ac4260b453ea6d856e1722a49166a231eb95d92fbf5a3f93949e02ba5198c27e7f5)))
(br 100
(br 131
(br 117
(pk 9 26 0xcf97cded3ce3294c874c741e2af3ee4b8c2f89150fb2dce33b48304fa24179fa926c7c77fa99da8bf0be073e54db935138b1ae9e75df4471df2917f9c77c55121fef0d5a64183da72928c65150f9f829e5f74b68263b34b4aaf5b85ebf29b460a6f8d6e564c086cb35a8e51ef68e73d52eaf33226d9f0795f4d124d8528ccee4651a9bc6aa6e8964c7950ff5c0f3b4957c8fd77d3537765dce996821b9ac152e149f9f632aec7dbae0f55b54d8a8645c0bea395daad1e67e596e62533d86894adc7ca3e3d9829268674d64c0e729aec54d4ef661df47866f36999078aa27cff1f63c9763cca33e462bd6e99c5ed30f727d64c2e574e9d2cd4b27d82d139f194d36667530faec1cef2fc2fd307be48766e771424a6518f655d1194b2316cfa8e4f3cd97e2e6a744c594dd7d0de6772e544946e231db934c911c8c32b79d19f03e711a8e88ebf37dc5c6ca319f4de994672d15f0fe9b05b89f50631d535d9340f74cff501d367d744b251ba9a8d674a6ebae9499c1ee53ea23bc6a3b46f329aec6f11add36ccb15b9526b883c75dcb36ba591183cd94a652173aefab71f199f672ce9b753567c1f2347c9)
(br 101
(pk 5 24 0x2bc90cdd82ae34c9ae3be45ecf03b8b1ecb05808865320cfafdbdad1b4d77)
(br 151
(pk 6 29 0x5d3911a25de7fdd89dd769cefd3c77c3fb59af479f60b549691942e5f019f47e5d28d12594e8a6499f4ca65db356f35)
(pk 9 36 0xf77e0a9b18a6b55fab11fd76eb8867fbcd23b46ec9acaefda27387b3473ef35dbf452577ee4ae83977c13febbd5e768d0527dd792cf11ac4a96e92fb18d27d1e398fd073be0c6ecfb247921fcca37bb26b5897e7d8c41d7047e479eccebf139103e5f2ed770b81c4e9db7c7854b70a648396f76cc9233bba38111386ef33ef3a27bc166758845761feddf621a8e4799f3ec1d1777fde3f68c5fdb99fd7b4da377ac47e21ddd8f7e80ff3efd47119abf5ca0f68cd652a7c14069b6a267d6e5e162dc16d1a27385d760e5db391e3337bbcb7c788d366a3f1a838a80f087f0dc5223332eeee0799f9afcff44fb82d44c797762a3db85271da63f03bf44f56752fd6f767d80d75272c666fb3e6a45b5e2a59054eb2d4728f7603530ceebd93151fb1e7f91d03d8f226c40e9aade2a5969b92272cced406fdab0ba485ef6bafa03a5b84e7b3eda09a23f6bd8f4903cbfef09f3ea3e7109ce294d84e9a0a9d6a18c1f54077d04e2e5fd5e2af73d575960b1cca6045febc6f2498fb70ffe64989f24f05fa3f24a6b3bae5f079acc4e9675b265bea269ebb0e6ecfed3bd9264fa2417dce73eb0d589c727bcb1266e8e4d07299f65b8105f1))))
(br 151
(br 117
(br 169
(pk 7 26 0x48e5f1a5c12f4248e8fa14e33488e0b3a69da99b5a5d5bc4d29659461779b5fcb896556f3bcfe2bd3aeb8e64477d33bb4ef1aca4bebb2e375cfb093c6fda75a69ad78c45e1405ebd091cc427c615fb4ba3f16016bcef8f47b428fbdc69731e8cfdb5e2a0a594ed31b69eec8e3189ec2a2f4de2d195c8f1eab7a0cb11fc73b7)
(br 171
(pk 6 22 0x4bf17b79b46ba723f8f4d4c684829feeb9c5f4ebaeaef9caede63d46c2fcd3e9159afda31f1ecef81bb3a90a40adc2eef)
(pk 9 29 0x7ddeeb851b21bce59d463d949475f1ebccf6cf3951baed10fc16fb1c4fcc451aec7c6fae9ed9e733d94535a417b77798317e2387d3a59799a8a716282eb87be31497839aff28bad63197be86c9da2fb598ea8843310a451ad8342ce27344a7527cf6ba2887d6e10fbcc6171b8be926a533187cdf675d96914415d73e8bd747a72b79766053f8cf6b319c5da9d34b06e5388bc527f718cf29c095f8fef905ffcce4348e3d02f461fac87be2621f4fb33e28748daed3a635f8fec324e3f715724a282da3051fc510b8f8d1ceae95c1fbf1e93a379ca24ccfa93c48b0e9120bce833e4be359fa2451353949f3db38863585a471fce27b6bd23906cb973f6b293a3d6e33a4ee237fc95d11ccd3abb0df74b20b8b77cd0a65dbb05679ab7686f699e0bb9938e5f552f374d886acd097ca4baed3cc6b114514597b43fd1cb9a3f9bb2c0b7f9c8170bf33d9de3e3d9e98bb71633aef5b9ac7acf761a3de1bddd30d3af92eef5f9ecf4b3ae971f80d7695fe7f4d1272b260572b4e6b396a9399fcf05e73ec26a5cd262f3c16ea777a252739055933a59ae723a9d2933dbba81)))
(pk 8 36 0x524a09d7633c4f9cfe927b2b98c1fc5153d9282384225494fb08a2c16ec22063d3443fd1a8e21bdab70afecec8124e016b344634a31be8284738a710c837b5fb51d6f9f0efffc375de5c675889fbc11333d77bb467eed9db7b2cf63f9515e594a7a1251be55797c725361828552baed3b165de5015add762d64c6f25233f7062f5487b9e15b775268130b3d74079c72cfc51770e8065f45390dcab31399f769775bdd212965d25345bb08e739827252ee6777de26c97d1fb4d29ddcbf118c635bc50b))
(br 102
(pk 7 27 0x17d35759f765e6d0c66a6559bc5e4917050fed4e4465d01a54575012b773edf3721a4900c3dca348ca3788c159f5d24b3450dfd4fa9be23fe14120dfa9f11166e2fca88be1e2e60910cbbf689b76eb8de5f34ddcbb8abb9c2af392a8e7b58bb221dce7ff8bb2f3128bdd162c8865e5bb12c24a6ba03771bd50df2e4f3c0f07)
(br 104
(pk 6 23 0x9e1fb71ae8e3dfc928d79fbb089bc577d14e51d9fec89abb5c6b8ecb63cfb74ba4a06032e6786e037eadffe1ac3e37cb95dde91dfa4318b467699efc16ea17)
(br 91
(pk 6 21 0x4d1f8a99cde6b22d12727d2ca774cf1afe69e7361fcb9e774cfd409f2a1593adc9ed51df11)
(br 147
(pk 7 22 0x4900b71cffb2feb78cc7b2a97450535447bbd59777225479364ec7817de3ec55e6fd3da6be54709b5777cf87d8f0f5dc544172dfa24e42f94c93563d96f94d9f43e8bd4bb8bd35f23f519d477d5c2a973d24dd25c1ce273)
(pk 9 37 0x2f9abaacdd3ac5be4957e237e86e79a74be4f33abb543c07e7e909e542aab256ab08e7fb1f7ca03ce6a613e28ab4a5e13df4153655b1e1f0780e73117ecd07fbb89e5de281c7e32b1e7b0fe794628c0ff24df22d122a1ecf116a9c99fa1a8e8a27d5b1e532bbbdfb62079286e14f4c7e1b93dff156a87c456f2e1d9bb928ef9866b457987c544a4f7e8894e497777db99e0feab128c821358392ce4f74b3d7eea3f5dc45defdba13cf5c43f2983d7556610714c7d8f7105e4a412accc1e2f2a5777b1f7703dc47e57cf99f25d27b758b1e07cf12f9f71292fd9ffb1122fd43ab944dddd769e8a0a5ce7b4d8f1f81c7bfd912cd7738959cab97455d49dd4ffc9a394714703e799e74475899fa79774a92fb0a33dcb9cb247b1f1476eef0bb4eba768caeabf4493c22c29d2cac5d107b3c657eb8929e9d5e6fd5dcf6a9112515747664195c3e072af8934fb3ad1cd36ae266b716f9f4a0712c52788a97093a6a6684c939dd8e95f453581c372cbfe9d4d92e072545354db947f765d75fa8e7fbcc9e1f7e8a99d77b7113782787b4d831f96515a76aba4a63e9e8de5f156739a230572a6cd4412ae5dc4a30b)))))))
(br 131
(br 153
(pk 7 25 0xf363c445e5acb4dab679973a51b4e328a99a48cbae5777926071a4cf03d9ee5178285335cba5a719333ec541ec7e682ba8bf09d4ead515293285ee9eb877c3f57b181ebf2cb54d5b117a482a6b4e7fd68c999d45519156758b4e229381ccd4f8bd2f849b35fd7822717e0a532d67ab69c2eef194ccbf0f33cc81c552e92574ebaf77)
(br 157
(pk 7 21 0x3180f8c1e530ee62c254cfb9013ec630f308e0e31bb53b347681c6e78fa44d630118d7c77c9e67c4f97126631651af313d5e1ce0da37995c3778c77c47a82708f54eafc052eade7689e072b91a691319f74bc6349f6ffc6aa4467fafc0e9d75ce454e61db1bfb0ef99b0847a446173a5f61dfade15132365d7e76906498083c0e574e81ea777)
(pk 9 38 0x2e0f26cd1b0827e5186affef32ae6c835f8370f2ffa4ab5c6e361109d8fa937d7309a7afa6de6e95df75cbcae18e6d6b309f3409c5ec22a85a27d3c8362d7e0f28d097c8c6377eb3e072bb5405ce79e7de335304efa05d57d5c893dbdaaf9145a70feb49d42faf37c520f779f2b50975c3fa36162e71e1737da77692d778a5d76bc8d994ab3ad5e7fe6bbc1ebe03b2719e99859f5f8896baee0b4c081c4efd95cfb1c863845fe1cf3a599f271aa6f6f9985aae5e67d272dab2fc2c173080e05c9982c0250c18e13f948ce8e33dcbaec23bed1d5e0bf6f3fd56e0888e47656ab4dd4c782467de9381dd713b18335a273bf8bf6570a42c13e8c5a71cab49df63ec1eef92739426504f6751df5f613da5246c155f424b4f6e0906d338ef30789dd7189277db4602077ec1657bb80a0f79a8e7df51fc0e632b8090603858dc33d6ba5aad57bdad0de693906347bd8b2ac2f6795effa81c04fa4f0a3af99fe6cc837ecaeea7f8b40ef19f59f753be038dc67270375f69bab4f20cfa1668c9f1b9c13da79dc585e6499a7d25305118b4a4e573b4b5a756f3ed84cd8b13e6bf6bb86ed1991a7a6eae741f97)))
(br 151
(br 104
(pk 7 27 0x62c24a7b2ef3ae3b8259417236c2ce9d0525d7862553ec4f19eaefd75d3a0aed55e2f0ecab59f77894cc7768c7f15cbdd27d60d24ccf5955e77cbb1289e77d2493348cf3bfe302dfeea24eef570233d697c9375228bba5a67d0561491f1147c693ed967b0dc05844b1fe44538120b970b62aec95241f66d0da3024cf4352e27)
(pk 9 26 0x2499a28558415a64a6621377bb19ad1c6ee3ed9978b469c567cde0abbabc4e79bb426b9bb659985d1a09cb2ea84b3c50e5a66716ef9dac39e17733e2ffc044e61378e60278ac27f5a1158d89d76c234809169e768f8cc5db05c45ee91a46f2203a322ce8fa66ce16012cba8ee289ec6975cfb49157f611ebb153e90d6133139682e5cce938ab099bae5f70486a34169d3b7bc18db32a82e33cec227118a8cf9ed3d28ce4827f321a29bb44bd2459d17f46bb3e9df0f68dc66ff98c6ac45534697fd93aff106160c41baf9f71a61b16a867f837499468f0a730523aa1bfebb682f928d9e76bce4e46824f33be67849cbbdd75f93c7fd84178ddfb5f0acbb2c55338599f68c17c4920bbb9d7ccceff336169bbc553ad1bee623e4ddd238963fb2d50c45e677c9ac2b26f9b9f6ea2a2fb349530bf9dcacff5e3446bb3eafd5c9d3d))
(pk 9 40 0x623737de32c85d53257ca6e93b45e519f5ca0a9a499b3f63e0df353b4f3fd96971fc48e175718bab1bcc0fab7799c630243c4e2ac1e5a9afde7156582dca9b1cd2e463d06e17aee1e51aaf76949f1fd2e7d9640489c04823ab91c91b1488c7ac28d4acb0581cb39e1bc25cf173e9463d31a686f971ce71cdd314bb84cc62b9df12e78f4d24d94d84b22f28d563f9c88cb5777480b3c77c46c914b4ca374b9537147a979d15cab318dca317b3d8b2ad693dc4bbaad841ee21a64462f9cf13809eee84e79daf96a8abae9d0b9a45e096ef9e2a1725f0bae67ceaaffe67c8e1cddc1536f9155d76179a74930dec412ffd7e3489c370bd9ad34c2761ce4be8ccf67fd8cf0787da37ca2b4d36e49457a82aea971bb09ff22e27308a5ddeae5f92f3a4f1e92e9d025f20f305567f9f61ccbe7936975faa88d23d68d28ccca07d5e48ae8699e62b17563bb)))))))
(br 159
(br 133
(pk 8 28 0x11cc2081e124d8f0a73a8e072d25cca5335f9ef7c972a3b25e8e678394793936fd8b2363799e2b9f09fecb0a9049a0730915f8f92a9608293af59cb40e1fc252de30a08334da531df255f9dc17c454b2b80c521f9763dbe17ecebe9acf03bae3bb166f80c3ed3c2cb588e336b1e4583bc29a575188314615a223be9a6bc77def95e610ac7934ee07308f95cc2bd250f8eeb64bb7c3bb145630073b3c73451d93da326b3def8281d760f63cb59c3e27)
(br 121
(br 131
(br 86
(pk 4 13 0x190aced0c0525273537c770b81c3e7b)
(br 117
(pk 7 20 0xa3e73d94c949c8b31d77877e2bf676316d25a344fa4777bcca63e2d05479b78b1c76f2c679aba9eca409a3396735f932c235b0eed65c039dc631fd0469ebd7785344bece7fdef98e6b3cc98b2fcc98d9e3447cf45a0572b1ac5e64473d6768ddedf0cf169a977d)
(pk 9 28 0x33320f1fdf2bf0889f6c55353bcee3321866fb7b0cbc47dc9cef49d4cdb97224086617a823fb77906dbd474d04f7eda1ef4679912d80be47c096db9cb79e1ce7bae6af2a752e92ea5f3353eabcb8cce6a6697679699f88d5cdc0ed609c040e2de37f3c7371f16d71a9fc18ce1f6b24f6f0c30501b69988db3cd57a0e67b0667f2b9bb8866e6e3e67cb9485b6d75778fd2e929d1a59e5fe90fcfb54862d96681535c1751f80e2196b89f6d61ab5813826d4d751a81138e4047c0fcd5726d3eabc02034d728b9ba95f6f3b8d607716d87772ff8622974ab7971a6e71b5dedf339f8db6a063dcb99491e5ccc62db68c6529ed0dc4e324618f8273d9a2ff5d52d38be32ea87a93a4a5c06b8b55537a4dabc665272b3f44dbd836b24e37dce78c185ea67e932c61107c45ed1dd9b896c1e917bece0fc3ad0cf796023df6371d3c320b27044cc9069010f9120cf6764af24d4769ee23f97339a85d27714d0f8283a963179c55d20f0f8281ce45262fa26d4b84e577d)))
(br 147
(pk 9 31 0x1fb01ec6329b58dfb3f614ee3f87b3d9725e8effbe5770f488db1a588381f7edb6acb2f91a0ad3b16f329ebb991f86fa552c970390473c43593b88825a3baa53a54a988cb494625076dec1b94da52148c6657fc46e23f2f87a8d337a67011a538e9ddb47f6594b7cb066f878b97e9d31f9c962ba8ea36b50f469b7b1b88de7cf44715f8ec3dacbffd98bd54b8c61439ffc3dc1bae5fc57d17c8dce31b511b9406af46d07f9906311046afac1b6c7e2fc51afa94c7a2702772110b5b29ed8daabf5dc46da571ffde071f94c139044347fb62b8c662535ddfb7fc413b0a627f90f6c72e306e5589be3f3da5cee48ff986a67b2b9414eaaa8318c312989caf1a29929b43d138631a251f9f6db2bb1c5162763d0395d2e718a18c69eda33f9ef8777b1fca6f95f82ee2978adba3863ce9729b6c3b919bc4b94cf7f8c501778de633fc6952ce2453d778be45cb87adb233bcc64307a8b3b0f7da3d8f44e6a98d154622d8f289a7a36675708d4c973789763928d3243af94546a5cda1b47a620bbd8fc0aa5b195c7bf189609c7a7f31e3d6a27f87f349da0a44b1a5c6fdb12ee4cbecd)
(br 151
(pk 9 30 0x11d3f3442a757e0529ee45110f6ce2c65716c17df0c6a5bda575f9c9dcf7fcc0a618e6f6bdf1cf44dccae0353bca712dbb8be055a632bbcc398b7fbe76318148cb84e8fb195d2e319de8c05631118f46f608edb4639e2dbcf63b72e2c0ae2d18f44e0a7b1a5cdf68c28ede6c78d6f63d38c53457e4f16c68e8defb1651b95aa1e90ce5b7aee3b3daa584e632bf789d778f57c8dbcd2e2f8c44f7be975dc76d5798568c3f7b09d7ea607db7a79dedf22d7ee23ecaf3df45ff88ac64623cfc18f1bb87a0ad1bbc971f33223ff64da31c64588df249afcf657f6845a31e8623d6d851d89e682db4614f622c1a3d1d9da43a314d2bb19a31c68a32bb23d2da5ca05c184f61af8bef4b17d4daa2fe2c2bcdef6de2d95c1f2273346ef31ceb38d748c69abd1e8a8a4744e605874c6cc735bc0a3d230f7a4cb977d146458f4a5e79de77c691affb188c7e3659718c8aee687ef8ff4b916d3a29ad77798c596db63c4e7bedb09fde7bf272fdda972258cdb09c8b467be45f1346579e80475dd8fdb393fcd95549336e5dde4d67bae451a4bb1b2c7ff8a9ea5e7)
(pk 8 27 0x14f1f7537d8c2a87d98df5b7791b49d094e8af6d753d1deb6410895dff13ce61cefc6fb95dc23b667e719e7a4d671bd2e07116d2502f7997121fe3cbf20b8237f6dd41fff9acefbb94c4e29b3c7367390f5ec95abf233c8e6b0560d8f79bf6bb8e6cb18f46139499e333fc41e560c6abfd3c7a0fcd16f3baa9634637c691a63ab67457c63016589c0e672091bf2278042731b7c13bbcb67a5fa9622c02c63e0385fcecc654ea69aa246f36bd863188f63fa365b163ed6dff5fbcd9d8677837c689fa3658caf7d524d7b399343ba758e28c66d9e8fe52c0e6d2355c5a730fbcc6d023595488270d2daf904e654e9be2794b1e99e28ec223e6d9cf3c5c318de32be6686ff7c94894596c52e8983c5be8228b03f35cc971))))
(br 115
(br 131
(pk 8 31 0x1342a39edcd5f87dca4bbc63f1dd869398def827c1e3bea992190a173e977d2496a4be7952c39c6139986e907a360518cac48730566d31a18fdaa5b54b0e729b94152efd338dcbe67bd1dc3e050474e8d4ccb8df23bc949cd322bb8af071a7359c773e8860203df9f67bcb3397da6894b9e9760bd51a052c7a18e6d7b4c5b9ccfabded16c09ed6c9132718caf17d9e18b1f107cb52e8319b3a6b8d1cce1f4bfc8047cf1dcbf7e31a5dc63262d9e81bad98f2db1846d860abd76568f44d0b76df02a696b2c7356f390c734630ac3198dc5adf186d115e7465cbd537497b9e1dfd332dc4a6e963c736780c9cce7a6999af71664d378c2966cf658f473015ff519b4d7abf62c61cd49d1afa4f)
(br 147
(pk 9 37 0x1866534a6ea3ec5a5ec5db0cf8a53186e6d92b558b38cecad8866d878954cd7b3e144ddb10cb60f05e53dcbb1e49024d01071f7de7d75dce7c8f03b063f30c4a9b8b12d6f00f7896ef8e6a54719ea946551269a6f4bd33e50c9944a6f18c3cf72e19252daa46507b6dc4c796e36269bdf48d857c48a46d81bf0cf6e28f7c327ee237cba298d9da3f91b44808a56e73df6db4e63336a2f9ff01699bf34fb751cc14fa6a3e00e3324d5994c14fa84bbcecef1722b6c7d8fdd489e84dce041a434b31dd2fde39c7aaa7316fc6c1b3e6b11b011a5efad0b77e66cf9f7776bc5fe701ac1a6aee1b98b7d2362d89304881c6267c293df667d7c9a81c86af40a295e97cb6052f9f6c7b76c62bd28c772dc93fe0201db711f1b72f1422db3d1f4b7d4db1f6977539c9c9a7641)
(br 163
(pk 6 25 0x63a5f5f3eb0c8f7be3b778099251ca123b72e2dfa3d27a28e6a95df10445a60f5dd9ec2bb)
(pk 9 30 0xe20c42a74fb65b1e5374ab7a36c5b945b020123d46fd878c297dca9bff7ed2e3e31df83e76016bc6e3d0d694c37498fd32999f3cbe456f9ca53252fb3ced5a3aed6fa5f9df17fa7e2c34fdb4f11d80a5c7befbbf6ce2128c372ffc2be57e3b94cd7cd4e97d9ed66de2c28d8caf394ecdb3beef24c68579e8d7cd62d8f0d958f4bedbdfce3d0470efb7cd27b4833415dbbf6a8c93738a58b30a9ba41e69e78b64e4bc69e32d54b2cc6f63b00f79abc419d78829461a5da8bea30c3ced33db2dde3b1bc541efd0f9a81c9e33cd7d33cceb45797dff33ddd2765bf43e3b31a345c49db38e71bd8477729a94cfb14e21ca537c13e252794dd23f2efa72efd65a4e6df78aa35523b0a052328ecdf4d09e958d96aefbf4d932076860193aa41e3787cd5847322905f61af37cd1952462290dec5879af4a4be98449b9ffe0569e133b08a5fb29b4d9e0f2a0a739c9938b4c3724e1355f88271f19ece61059d1b0bdde7c36def96c3763c545316c28aa318dd7e5fff85208e15023bec598f8d234d9ef320a88db9328d1bd15d25f07af4a3678e6d31f1e8d91eb7ccf95efd2781cfa6a3f0baee016bc823b89))))
(br 155
(pk 6 20 0x1f389e02779be4f3ded92b099fcfa66d8f99c4e3d9109e7a66d184bb6cf8e6bd36909f40c42c66dc510dda346f)
(br 93
(pk 7 32 0x19f24b3af552105b4ae6ca4e04370fbbda309cc6cf215dbf60f4d29ba4a3365e667cf3eccf7ca6b55e9a785db24b3011f2c02fa3ba2bf4923e21b1023294d455887c7666379b5960bb6b4932ed192b8882bb278af5dc7a8d)
(br 103
(pk 7 22 0x335ebf64abb8e6a9425c4466a1f332df13ea28a249e54b98cd509799ecda320675d189b259fc21cb368cfabbbf4d5851a20a8c4abd548fc2728c46c2ef104a87ef3fef89e456309cf497cf)
(br 102
(pk 4 9 0x83524fb2fb0603658c5f23d)
(br 117
(pk 9 28 0x34c63cbf039d961f15344ccf63da2a3e8129afdf278c63349b9ed64d8a4bb8e7ffe4dade3582ce814f4be1ecde9734402e51f67c7b3d56f04717f9cef8d7b2f1ed18086f30d472d453b52725f3e41aadf9d7e2f9df3df3d6f92387a2b9cda2cfef0f42928daf22ce4db8f011a3de9d2fa2af4cf2fa23bae9dbf36511933d77b31ec7cf9e269e4afb8b18672e57bebf67ce3ab3701a3d68c731fdde02e97cb3fa990dfcf9472492466a3df673ff8f53cd95ed798cc3d9e2eccf78a9aaf4d0d9cef8f6cef36d0b7ded1bccd6f7ca71181feff394629d3aef7fcbf3be10c28cf4dce1f5e829194c3d6a05c1078a9a999be2369dacc349f3b4831ea5d8f3fc7b688d68f195a31df63a02ffd9d5bdd77458b2f83c522acfe243af9236bd11983e3d430f4d35d136baab78538b7d0c7e70532cf88d0e86e32ac4da5b5fbbda19f6d1b4def96b1934ccd368c7dc64a1)
(pk 7 27 0x4b9ec975db3cce019968c6334d47f613d9e841d31485b14b4e3f3fdca533eb0b4ca32081346313b4bebf44b4c7f42046ecfa21bf4ed5f95cf63dcfb18da3e107bc14a56787c672c20de841ea1059820cb98e280bdb08fc06231946f2da28a4dabb350792e2aa6e949d96fdaa4cca31cc6486492eeb8f)))))))))
(br 169
(br 133
(pk 7 20 0xcc6d18a33d3913d7628e29b286139a5ce78977cf3b09e281f44b295de32dab79965ebb06d2260fcf2f5d12f912a378440f9c9767456f853f88779ed18ee7f9c65cdf3184e62e2884b3f11dd14c6f196556f4e9bebecbd50a88b55124614b55a98ab39be1403661ef3ca31d8ee6627882419b4463784e8acf3667998ef98c415f8aa2b3aee3bd3)
(br 147
(br 121
(pk 9 26 0x78d8d777be1d8508ed42e76c63d09bf6d78feb68a16c37b193631f8cec7f6d87a462fc517756bca697052f0ee629b7be91dff7b56a5c3b452f05aee49bf63b2c7b641b5f349a522968d16d8f388a228b83ab155417a93505c2a76b468ced9e492668cffbfe358d5c1efcd3b1558da31e8bdaf448fe8d3203c6f05cca729731f789c29663ceb126abbf53aecbcc133d54df93669eeaef577fdfb7b4831882ea58b79c15773b47b77a5f4668cfe7bf56f30bc4edb1e910be762dce9df121621ef3157befdaf0bf381f1a2954a29043b29e6ca1391d548de572986d9c61d84ea97fc8ecd81e2904550bc7bd43bbbe0418b34b6a968cc7243d07ebc1d9dc5e143bba95da35de3452320ec7a53319b6682c04b61382cb9edaa078f6313fc4e7232d18db2e014952c3f94bf7c8d570fe29db3bc674f007568e051794b23a31b94dc4866fc9a29079073f1)
(pk 9 29 0x355a1e7cb12ae08e66fb4cd464ab088cc1e9b1a65dd51524178ab3b2c8fef67d14372086b9efcd6fd955b69abbe92b10d31af90bd4da1cb83c523ba74493335c12699fcf569b25c0a240b20ba8546f8bc45b4b8c53a34bf6d7aac372378839b62de27aa58e40403c477ccd526d151bdfb1cc64fe184db9b9f3b5a309f8b2d77151cc2de7d371a3110dd17eba9985cd42365f15ef38cd1ced8547331d8a1cdf6469a46bd4160bb30f7dcf7b0814b9040efe11304e8a9d95a39adb7ec3b8171b4b88ccd5324499aeac58bdd7119ab082990f41cec2d9d9d13305154ffd589208faa4d9d2c43d36d336d315124bb7c9b333b3895e468b92e9ad46bd54b1e81d8c7beef1de73015b3beee2967c0e41369139c9d4db5ed31bc2f14bbdf82c446420cbb46ae61197e888f404631ede22aa5f38ec2e679244999119f533e7d4b01d56970b36cfe577b))
(br 123
(pk 9 39 0x6db562ca369d1213178c451cbbe73558ed8b9775b36c1c6d911884ebb85823bb98edc7297d302fb6ce7a3180b97bb670f016975abb99edc0eb157052c5cc758c9e110f59d7779b5ec38b35aa4ae20aec57b7398abbb8e6b769c56a80f6a4d52c54bec213f4c2709f6e0b2d84f9d03f546b7e7b4484d771ce48d7e7b39764f368daa36aa2427953d9767318d5c9b8a6f07f171e8e63781d2eeb84cb652c773e8297defa4feccf050e71213559c936dd37c415d84a58bb381c732d91449a8f52e0f318df1a078aa5710408f3174b9274cec2783cd6a97497cc6bba6c146f71150146f525c7a5ddbbbdd48afc932eeee89f0dc976b29fc44691c8f18b4c9a05e6002c74be5b49b5ff118cde5f8e73b452d6c22d4f63f92e17f9c8f49dd72ddb798ca4bbeaaa0b2c7bc5788657b26b5698f49e04f52c265a527cebbac4546536b4c557ea74d59ebba91467118b3c7fdb3fda6ef7e8465c5a27db9d75b09ed53a0223630973934aa527cfaa77b8ab85b9e9c9b5d729f9d7e7b25d8d76f33e97cef84e1b4a5e78d2dc2784f63194da139ef3a353afd05bcc5c7793cec5ba347b36289b9e499)
(br 121
(br 151
(pk 8 36 0x1debd7fdfabf188aa2b54d69253de69384667c48f0f73b43db21aaa9267b469ff138cc2e3d1ffde928a399cbf4169d296553390c171e9fcce7d3559aefdf0548b39eccc3def970b576ef67a3346e272bd5d8aa2f518bcf099cba5627b296ff85426728ad1f1a907ab4972a8ad19ed1a479d87a317ed6e47aaa5affaa4ef335f85c16cfb6718d38a4c0b2d9afcc2b9697237468a3b3d93c717e9ab3d6e7d8d6718bdf1a3b6723b11ab9a32f8884ee8aa4bb7575d98cdd4bc662e359cab8e5fa6ab6902b542777a34ae059afa05358485ed52d8c4a5b6d239acef8d2b84f6ca9213e4f9c2211c510d9cb69425d7745d5aaa9034237393cfaea314ef48e0912373aa5d1cf63)
(pk 8 30 0x666d998abef18e7b463d6a2785513fa8556d1aab87a545701c2084f07ce9b16c8a1234f9ccca7bc5b6a754e9b41f1a77ad1de45163b3bcef459dcef08bcce6fdb39deae316de8c3fe53cbcbe555dcd69acb6d8c5a31fc7627168bd9edb1ceac5b368aa2c0add76077ea8ebd33f79c7445df852f5f5637cb9956773bd1a5e678b79cf4022f22011bf238c7463b09513a28b678b9888d253c0d1a9be4d9dc0ebd29e09c0ed19c62e63d04e5f345b1b73c5e52c76b696308a685f9e5f8a2b8075b68cd1c687a7367bfeab11ef3df9a346762713170bc3dc5a34f65b6bc9b368484c272698b2df41cc274d098abf41edb1718d6c227f0ee4f18efc9afa1dcedaa08c5e2c971))
(pk 8 31 0x16cef23527c4a323c8d9385c1bd8a965aaa8edf319988620b57234ec8d6a0be8c12a205e61cdb2fbe46e820b9df1e866ea45c68f4e4b56352676b19a5decbecdde7eedd09698cd165b1af5e5195c165af33d98b0bdac0b46b16822d3bf16296cdf45f0e6fa7a68e5d3a2efc259c5c0a7d49cdf3699b3b51df31677b63e8f405e23ed9c4f4d78b16cefb41bf450c5edb4eaa8ab47c4ae69c55df6e62efd147a296d3bbd7f0e8ee6802b08f9da65c692a5a6a474b8a5a3cb1576b371e8c0b9dc536d527a710b0edec0ad34b9b231b4bf1369ecaed18f6343b3be4ba6a2db8371dfef63)))))
(br 76
(pk 0 0 0x0)
(br 104
(br 179
(pk 9 36 0x6f177d9db1df9749c1556e88c4fc97673963d696c2dce6a5528c5512769b4ae0716f1751eb3cd3d639f51c7a37af4e5d5efa24cfaa4db69f626de3daa7bf135631ee44e00e474d827563e4f9c91c7c07e236daa296df563135bdf4d71038efa26ec4497f6e138b48f86376e2c7d59fc543d677b19d36dd9ed336c7c7f3206fcf6e23195544c133a365187daf33f496e053693b881d12b45a07218b4be9b10cd61f572dc3f6de722def886b64d88acdc8b35b472411932e2fc7f51eac0cf5333d8fcfbd3cd3e472d1ff38cc1d2ee4e592acc5a675559afe3361ce72a35f7655b3bd3a8c8aa6da61fe7dbcced7cd08aae5c32111f37ca323c6b93a475bb4e484bd1eac86332dcf52c08dd86f56025df568da67b1ec1cdb9239325b052bb54214bceab1719f3e6a067126b391d705623297c436a87ca352c54ccae3d67c50312a7da8ed305706060767cb6f7c1eb74d42ea17190517b3cec0d44ecdf2b9df5a53c7b9e972f82a6b5e49bdf68c3dcebb09c0ed301f0c01ca5a6965d5087c7e91c5222ab4245ba3924be7198d)
(br 133
(pk 4 9 0xf19c84e1f331ea280da6cf)
(br 184
(br 131
(br 103
(pk 5 16 0x198a9beb75eb4601b1ca5b5af5c56ef1adb4c0472f25d6e61b55a63e5be7c65d246f505)
(br 121
(pk 8 21 0x1bfa392ef60d5231d27b540e44d59248c0de0402b60711be57f25aa290330c6f8deb74d01019781f937a0ef3623dbee4146a978f99a2a2f335e89cabcd77e218a7c8e74512b8ee555e91df3b786dd5c188fe367791e157b490a49ebd3371b224a5f8c11c479c0fdbe27c917e27b75e82d8809e68fe5702817be4eb714f69c9e1fed9efb6549ce6faa4b25a644de7e91563e6d54ac5f2720b014fca4f1d3e676a8fcccbc311bc272d90cd5519b7992f43f1f0536ba454e21e60f41186a35493c6b1fb6d238c4648f5)
(br 101
(pk 4 10 0x19f4d4680c9264432b8084e2f05)
(br 91
(pk 4 9 0x2b8860b1ca96271fb06a24a5bc621d5a4e7)
(br 162
(pk 5 14 0xbd1336ab3df53d4b33e62591528cdf1dd3ae524717f505)
(pk 9 37 0x3df2ff1e67ea6ca2ab11df9f4c3e6f8ee9d28dca7e72bd1a79c5465449c8548c5c6f2a5b5a08280b5bb1f9e693c17dbea8624439c789cbf09ebfce77c0ffdf1888dded5db55889d10b49cdf1dc3e13964f433db8ef9bd68ea4f218d18cfe3dab9cb7d5a65a751f6b0ef8d32def5a7338575ca33f39369a677c9e23320d06dc9ebdce0a17953587c6ca07edfad5a682f2c88aa7a946ef2909e14f534445365187c13deeddde6fae30c9be2a6896e44527b1719edf5417e73daadd43e0a77cab4d3b82ae3c4465de7b2da9f13b33fe2219f7dd92dd6cfff5744b74d2dab865ac2790c27ac94fc9cff89cce77fc68d054526d23ca32788bbc7f469d6accf91a4e3b87cb464cf7a139678934b749c27ce0e670300cc8f9edc3fe271f7c5b271be8f0cb5bf4b767c1c46c7c7b03e99a6430c8ee073be4f09c44068d9226ba93c27bd871fc8cc544d339c53fc631d47b9249109e3fe4f5b8d0a754679a7e8ab938ede87254852d3af4b6c985446b72b15b8ef93c53cab545b8d11ce3947b4349cb25e2f59cce649fa63abdf278aa4e9abd0a6de1732f41e5a41ae88a1e74da74512f4d33f8c7716ee32c8c6ad4b))))))
(br 147
(pk 8 23 0x3de70db013358baa4e7ab0d2645aa32ae28b6768d1a5aad32ecb34de2a32f1a743f0f0500497e76869385f563ba4b333e8a7622ffcf62af1b4c1ed0c7692023f3ffafd3e5cb14d808fa962d4567de310cae6d55bf45e0a32df36c8c338d17009e9149728c60cd611c4fe94b4bc51dc0f3d9b5e8ae1888d3ad7c51c6979a0ee2b5e6d712f276fc23f1914a42f05e1e08e55f14037b9e734f2f1eb2d56ef9b118edaa179dcdabd0bc3cdf1a45b290beffa875179b547360790d78c6503c7ee3f229ce011545c2adf2f48c079785cdaf181e43ef0466232a5cd6673f548621ee8886693383c2e7a71d0ce3144e77a34b44b7ea5dd71e9468aa91d8aa74c99cbd32158e1ecce2f4555cd82b1c1dd158e5502dea35a63d3307)
(br 151
(pk 8 27 0xb21985e2b9424926fa2c67af7107315ac8b0470a8a47fea8d1c85279a3453d22cb8888c2d671445ef82c63343f33457471e3be219f667d5c8adabdcc52fab546bbd33e6f31ef667d6e8a7d82c432d9b41525aabd09d7b9cb8b127f782ab3453ecc6e34466db3ed5119ee70105ea78ee5945bc6e7ca2221be43d46f44459b48e51d08a282fa37c965be33d538e82372458d297658fc6f9a19c5d78c6ce6f46373a10c287209c8a344621b4ed5ebe30cda32a8b242b09111fbd960b3a27f0bdcac1a68d2d946253c52eb8a5c514fdb2f44b45449e821c6ab853aa5eb8c9c9a141eb8a9ed7a120a2369fc614bbd75e4e76388a4db71ce3c14f6498d2799c2c3ebd7e99c5c46ef1e8a80e9827e98d22a462d38f4da4fbd01e9)
(pk 8 27 0x1eb71a6619c8e332f338780f78ed15a935e17b33f02f2ba330d68b29b14752448d9d1d4bd3623654219afc69d3686ddbe47ab0de55b32c73a35278a0aa3661aa53a551ce9b0126db6688ab5ef914bd1a3f3b67cd180af514cc7a3b468380eef1d99e682f52d462c6adbe141d1b5e849dc8b1a179b45535363ecf93c52dc89baa0474569dd438ded12230fa349b152968d0dc45911edb4b6db0581d6e2276fce2e68cec2be7d344f7114bce51b9921f77e5c8b0bbbc0e6181fd2892c9b4ae1c64f7e87ce5ca3b11a749746aac54a2c9f365bf5451e9462fd305))))
(br 121
(br 131
(pk 8 23 0x1aa0114c8fde37b560c5e00f7e70a6685ea78048964bbea4d8f976ef01cf2fc4d91fd5c4f6d659279d461e7ab0af16eecb7ce1f070d4a5aaf5b13c760223558a80d36a46b13c547f3367952596783ad1a96c230df5b4b818a8862781e6dd43bb1d67920072409a81cce521ffbdaa1ff6b342c78c4b033394b686a063b8502951ec548f2f00a273ccc075bbbc57863ff23eeccf0c5aacba80435b10b330c7df5b962b40b218ad58369891e37b3e6dc445a31c705331502faafc047c4e3af8c6fc93a979e36d3c65cc5bddebd152c8b723afc06b3c2fce3c6df6bd205355511bc4678ccf345e52d771246cef593bc13f9e2c910473d7e2f729ada36701ed82767e866af51b293c9aa799fd274d48cf36499)
(pk 9 26 0x7c0fa6cb39ecc18ad36f09c33a34d8a9b47c52e5c23275581cea0aabef6a297c4549673d37832ec1e53c0f13e704e52d837d33dca14879465d8560c462ae27dfd19829f5de761906f32cf9e6d8a3eb38d66e48157d5afd1f4b26acf15ef3441e278ed569b296351afea5c3e9b6a8a42755b3c5038b6a4da1bd544b483c5a76cb4b9f55bd36ce239335274529e5768664da0f1196534660752728c16cf6866d0789d3677aec7ce9455a1167950caddec0a9a9b0796a2e8c3213e5bf47611d481ccf565e020df9b0f1abeb06349cdc65224692a9525e69ce263d4ceea6f0473634952a62854c924533a1788de319465de91c4317354a757a6a14ecbfe3dbfe5bc44667f9459a3aa291886bf4ea6c6f15f3b2cd5da0796af42d325be2bf4ea29bed0cead54b24a5c37c5005691e9769c6446d4a9eacb16a6dde6ca6d3d8dfc434838654b3b03))
(br 131
(pk 9 28 0x658f3be164f7103a4e054d325bea877fbc4989f387c3be9b2dd180e54b5ad99dd6f41f1acc8ab551e192229fa616c3f366b678ee9abf186b22929e09f6eb4273d84f322e0326da335b382dd80b320736af5faef5db50b42c0aa16df0dc0e278a83e4422b266ef2eff471db67fd7f8f02f4edc0b21852d6ac6ab12d2df1e63c4e7b2d8c810c4bf2f6767968c86408d15be92dc67edd545a30efb7c9e4796c165b8f80ed6e22c9ddf232e92dc08880c279213d246b6780a4e2f74aaa499df97031a9923d9ab39345f1251b4333699526421de8b464ef877d1e30cd11f064f6b15be74d33b50a4f1ac77d520b7117c9c92442d332e4902330a73d585b7ca6a6c1e16ffeebb635e7871db853579c9b7e3b87f1e55ea8e96e23f9f357b43490fa4e19edad3c677c359244cf9e679aa6ac8b4339d9e2d3be71c3be430efbdf63d1e1138accb8c1948beaeed4b077d6adc0e0f4d3b)
(pk 9 32 0xa866693ddee94d8ae7658bd3ad325ead762b84e1e070632788323be4f3fd56bb6d19ccbd8ced4cf3444276a92e54e3778f2fc4f2d8bc77d569b079b40e13b54573c5b2dbd25d7613da84e0763daa2f25cabbd7bfa0b26d9c1e9a0705368bca3713573c092464b64663c7d54b4d3a1dfcf2cadda0a9677bd98f0b4d661c5ad25965ea688f6674e59654b344df1193c1619b74db46ef01110381f7613aadaa3e1df25c54be8d73c53e693c4664d16a82c0e9b7eb8809d89a33052d3c53946d33ed4b1f676b704fcd0c5a654cb67a933eda4f2c9b4cdae2896ab3aa6c46f25ff4d1c91199fa4c8a5be81c52eacce9b7660e6e28cf14f451ddd77445e5b2cadd096bcfa67ea42f3be649e020733c3d76499b33d58b80a6db31ff5202332a6d7784ed51df7496446641e9b09e2e8abb05f536c4d389592492a8af1dc5e49326f856285cd4ceccbdd3269499dda890eff552c0e5703))))))
(br 151
(pk 8 47 0x1b61ccc5bdf638e63faef7a3296a23e765b46469dcced10efca2233ad25a84b94144e55e9386e5a3d1f02627b1d122e67eb8c70bb7c279dab78bf68b9338109f2e331cb1c27e70999c09a22232a960be9c675a42e84ba3aa6731ca46652da30a5f529c6968884ed514a120272972a1692b9f84c542ef696404e5aa6184e22d18c73d1d96cd07a1dc9d99d2cdf14bda22d52c84e130169c2e0aa30eccc0c4dbd0bf0dcfc9e88ed5745ef84da349cb7380d7709c442e518ed09965fe7115dda3019df0f4dbc5a3476976a8884e036d338e621030165b4e726d2316921e90a35df69c650527999be722d2bd5933953117e9b5aa8d019b2964542e3b09c47a605a46fc5e7d3116a84eea231e8ae7cdbc2be74ce9f4d576cf)
(br 117
(pk 6 24 0x28d8e62f4cda5763cc7e7c523be1333f561fc4a373a10519f17118a4379b1dc1eb1dfbd4dba3863e752c1ba9b4668cec3ee9)
(br 153
(pk 5 14 0x38cb96d139f38ed8f4cc0ed51fb465709c41)
(pk 9 35 0x1b46fe98fb8d49c5be9e7cf62a85aa21723689c939b5695d47448da41cebd082531f87c8d84c6f5dd347a2911b39c85c7bd3031d1396aa4e842e9b748aaf4083d3ed08ec1c0752c3d5bf511adbc419d58cca866463484ae7648221023352c2d662328cdb358e399cb2c0ee57105698216c9edaa53d472f7516e35ed2b8078a9f0f416ea7d96c0477c4e5e904a30dcabd32dce31c52a603aaced8466651cc1534268928c690e30154b51e72d207209d5f66dab8ded33d83287d98eeac397520a4e6fa8e13b081082673614bcea6672d31a670b0c3b756847a1626f69e32a960f234a88d560a3b9befd0430f9b03cf432d1cea765a15172ad0b1c3d6751c52025a46908b86ef7d56db1df61330fb68195642b128c77cb613a35cae2cb1d88252c7305616994c2d227012b61b635b2f91f2876cabc216f718e68d24cf477caea3a9f0dc3f5a1bc5585b6cb7be72bf1dfe246f563c4129651e7b718e8de90db1df6d390396dc4ae47ac4527b63c2708213ac509614da694f1e8ca2e3796e7cfaf82eea59b4055620e76169b3ee95f971aa8d1dc263b5dc734d5bb4da7212965a44672cf8bba57b3a14eac06137509cae93a352e20b5)))))))))),
(br 102
(br 153
(br 94
(pk 3 6 0x1333bf2cabecf05)
(br 160
(pk 6 20 0x3065716f0276f3a28e9657ca99826ae21812db4b95cd773fec71a48ea9ed731870666638b7886b375dc698488ee0d7c80d78c6b0acf)
(br 44
(pk 7 29 0x2fc86cf7b6999bc929681c939b31c6f1a575defddb62cbb831dc9b0a3d55842058c023d0f926f35f92bbd77460cf9b62c556b55b3af4dad1f110c640e638de0b33fbefe4d8be9be889be8ae91b5e88d9cd46962c947fcf0db8659)
(br 218
(pk 6 20 0x10e6d5bb4697155ee09fb4c72fc6a6de560c367feef8aaf4bf099e70826779b1bcf71a4288742be477049658b)
(br 210
(pk 7 21 0x19c840086dc4410f82af85cb477744c7216b7505ef406b3cd42fe84d5a6d57b78f3f6f3372292e36a8ee7373e73af4fe2fcb8beb635b1dde2a58ed34b8ae84f26abd6333edc14fff2cd84b7cbb253cb2afcae632e55e8de6d6ab1604ae8a7e6da620aacce1b23abe5913)
(pk 9 32 0x3061540998feec27b36843a1b133652b7e5b5bbbcf7631b51d1e4c7660a31ccd2ef93b8e88eef2635e9b7e10516ec6f301a6e6dbe52da19b17fee379ad9f70cf22a348cbe529a3048d7758b15c25f770cc4f1817067371bc2ebfadc4b70cf1a55ef44c2432e78def9c20aac1b3195cce3ace475b4c19caf5c31a46f75215fce8b1da68acee52b99d1474b2bc7b797fed18c57f71d1661b059b9afda33deaf2ffda18d0b59ee6b06efe10ba2ef6ca877eaac7f3cafe042867bdfbc6a7ddfb632c1b57737183571dc8377bdad1bff6e06c06fa2655bb465ffc697672df118ecfa59b0c70c77b5fddebf21affbda5b5ba19b1a574174ad35efc90eac9fbb861729e3bb3e9717378ca98e8728c89ce5731e7461f77b060c1577918b55842adaab3dba35ea10823686d9ee9a33dcc35336d55d6992af7e44db5ae8b9bb2312fe85de747febd62c28a7b06f7379a3254744c793dedd7f78cc6db32be7b82886b209254e57a368bae8550a3798529cb2e0abc812c4cafee1f4514ab59675f31ddc1f226d732b980bbcae29d834c6477fe7fe127377994123b0eadc5bcd673721a24fa2f93cc86283ee31815fdede52d9d1c182694b8db736ba72ddc06847e32cba9c690258bcf))))))
(br 171
(br 133
(pk 5 14 0x78f77ac060a0d92984bc3b8a15e585791b4601ce75b18477f)
(br 127
(pk 8 24 0x1edd390187684659cd1cb975ed856eab78e55c52ac4386487b8a21b71a85c8b1190f8e1a7fe26eac632404551778a1729ab92708fc92761dbec03747582f52d5670980bdcebd18ed82f75df6720c76ab3ed2e033634c92c94c145e4bdb92e47c497154f6f1c7e577b99da8d55cc642ebf3ae48d2c2ba534275e71558aa535fbc7758deb72d1788cac974de7bc8eb71459d6971547afdf38be0a5e7d33b1c75b5ba5de8974ec92659e1b)
(br 109
(pk 6 23 0xf3705366f1bcb3bf8abaf1b3fac578e5a99f1319919b495a60bdac57ba2d7b06595f9b574937d32bd0e5d6f7318fc94be572d99638fa3d09b4cc7ea169791dcdaad9dc41441)
(br 121
(pk 8 24 0x6774daef68c5ecf3e9dee88ac3bd18b8be6b0a41f3e8af45e7d1bd6e1f2d4db3cd5a37215f56bcd1cb9742724173897a5092d1f16d65aee6a973dbab5e0a72cebf028a17cf4c99c54a51bd7c840c2fc91a45f425915da9830a661ad0dd028fadc7b5d494b87c07dd77196039cbc5f8a3ecf6d56bc466601b68f7ca895dc665e307463115e2e0bb2cd4c8697b8dee8a515206abd7ebb9a8f43ef70b8cae965f4664b9e7bb3dd60a0c74684ad8c5ee69b15e6a7d1715aeeffbab3ece1f1bd9e726aa1ab)
(pk 9 36 0x31b3e63fdcf6bf4b8ec821f1770ecf6b775967dc3b8917df6eb877ff19cc76ec1ba26a9b29977e237abb933a9cdf819c4099769872dbb2dc7dc7644b6eadff75c692c9f59f4b8af68ca725e415cb598edc9af4da7b0331b46bf1a7bcef5b2dd24eb3b359eeae2f8bf8e5be78acef63c063b0eef2eb6136cc633d185de30b7bbbc6130b8ace57fa2d319e58c63181b47364d9775751d6221b2f3e105ace28f06beb1946f33035b8862b7b9d857035a106fe48f203231e429d47206d31e4d6f32d2caef257afa0b9e73c2dfab6d965968cda31678c62eeb5fb37169af586ac7fe4cb833d8f75b2cbc069718d5bb2bf2bb3f1c7955b52c5d58d777b550c093e8fde64997d9788f3af6d8ae1355fff05b744b4c75edc43926b26efd84792bda302988f3b7f1caa2db104555fbae6b69886ef55bffd6a3b2f399d248f18b46cb7555ada1136c25a171fbddc648133aacf2ef3d08475a17b31bbcf253250b9f613208af68de380b3a5ee8306e58ad18eb67c6c93b729a259f01228b9ac7ef24bbeb6cd57ebaef1e99)))))
(br 99
(br 104
(pk 7 23 0x1830036097dfaeebacf2f66cd7380c6f755d192c81217d069731412560cc7e890d0c19553653dff2f5f78f3866c7175d3565b94b2538b299d8ed2c018b7a6c097fcbcb2e52ca6abac326faca7cc1bf574bbb2e197fa3)
(pk 9 29 0x5d00c60f1639e46f0377f70efc1eb1d099c1e90856874db0c661bbf108e504bdd60bb65978c015f9b5ae6f1964ae6ebbe4565e9b5fdc32a8555b0b7372ebfcdb9306db8db641a5c6ea72c84c6972bc72b9b065a77320df2a7c579e26dd929ea9c9b1b7cdb3c26c1bc7ffb6c833b9b9334b0f82cb54f90c30c16b77fc1babca08c72a886f18b74226e1808415bbc887c72fdc34b85d54e2bde3dd3c77fc4170c04f2e8baf3c7905bc706e9ff68c718e797501964faf1b060ac1a53c690abd718f7e2b06cffcb94e75990efc72fe9f00d6b87e65fc2b17e04efefe5920c14f42bf3abdd753e55fe300ddbdc5c9b06c770f4633cbc13ff99eb63f15416074b98ee2bae1bcc50c2f3d8ac2f437f7717f9cd45f89cd8e52febf365930d09770be411d87cb2cb136d29f0bae9f1d5eca2de594ee6f35dcd58b2cf8ccfc1a2131c1253ef3325dd4c13eb99e672110ddc6f195f5fdc3011837fdca5959623b72579a6d7e43aefb6f23ca980929bcdff3b2f0c73b75cb6f34de8c3cafe3b06cb2b4f65aee2aaf90ccfeb2ffc757))
(br 81
(br 189
(pk 9 38 0x5d859c02ab68da72aef4c724c636e3dede485e57f1cc7a8cc785a25fa6b632ac92c71f5f9a9ec5907658051e5b713c7bf924eccfb684bf85e299e5c12fdcc708d57c476349fe9769cc6dfa633d9f4cc0414364920834b33eda19fe6a8969ecb369f5d46a41716da5ca68afd0f8ed7f0305e069423330f9ff6db08d19d8965755105b6fabc73c72b2d893b70298876cded5f81c0a92413c75dc5c317d0efac6d982ecbcda37b8bc6f3b3331965777eadc52f1c460a06cb423acde78c7532505e28416d3ad84ca5d9c67e12f8d24a2b3d82a6c4132df4cc370ee183104b1317328c626684b079efd744bf6e07299f5d6972ddd64be13261bf9a30a2de2ba8187fedd5dd910dfaf6811da315fdcfa8922cfb03a5d7f01cd81f4232635dd8f0bb58689df10f68c599f7aa6ca67b7e9f7566a7584dabbad7ff73afc73ec5560cc1e78aeeabf82a6cf30477c978aed2d770aa3357ff887476e01cb97f019a512e2e4d0f9c746dc5eeb71b1bd9e8700e5d12e2ab4a45bf06b9e2b0522da71d98fa9bf9986c65c3927d1b93357178ebf35836bf810ec87424179)
(br 225
(pk 9 42 0x388637b0528d287c56bd65b1e1fced8e3494d9e0bbeb099bc717c159e4626ad1827d9e6b51c52bd70408f563296caebf1e8082d8f2d27b23d12e3d406c28417071a99994b86dc203bf80baf80e858ec24a134b8ed7f9218e06412fcf2ea5b3530d7ad1a6cae0b1ea2e7338824bb634ef2612b8d2cf1e4cb4e3b15dfd96209986dc303e2e396eef3359becc2b5be8c8d9165a48f7eb898fd5af03936165b011edff5bc965a1136d7a11329879d782d96679e098bd24165b6591714cf4aeb3dc764dadd772c8294ffeeaeb2503248f39e8a033268ca903053305b3cb2183a302177b79300dd5b468cade330c94c621ba21a33b63facdb2c04f2057d0bbaca67a15c76530525791901b2c6b0269fedf1c3d9fc537e212bafc3b6581db0ccbb864965915e48211e7b9c757ee770d961b87)
(br 207
(pk 8 30 0x1142e9b617b8cd7d8f55964d512cf2dc3ff6ecd7c436796e67eb84d464b2894ba124a2bd88b494488da775b3cf697350b95876b6670297158091651b4e7d5ef58ecae423fba97cf675c9194ddfc2b6d1e6fc42163d6d81e99790d92e17456780836944114605d988cf6924a570a40da728d7d8b2c9b4ab212b63c0f8bc502e56d463eb1d82f9e5302fa3327d17c561426bfb1dc332ce4cf7a37e88c04d61f0596f2443842a9a33351d088c94ec2bf6863b184d776585f3b148de5962e488c174aae0131df877e380602cb255b8afac26d08185d777d3aa982e1da1db32f3c178a33450b9052e0db860b998d259449468a5379193aceb0db463b8aa973ce787)
(br 234
(pk 8 30 0x1141b8a42d1b4e573ed3645a24a67d3d8099d367b01448b9d6143f5a4d476f2631d5365775d48dee08fe5b059ecd5b6976633ccf663b8a173eb1e9721613217bad7e970995886481b21e20cf8ac62e071963c1476bf836c733b3d288482e195e294d2e3496415af7530cb36ee545338b99df6147ab4ecc9778e948af61f3525d14c85f6392e4cb60b0144897f1d14af7f5f97fe2db1e882e182e4ac70307d9e75679e9f4410ec3e0366eb611a71dc9249581c16296bd960a2f1991806fa158bb6c3df6b3d0936178a01cb818f5661dad221070dfaf1ff9b8a7d05298c6560b811f40dc9bac57d1a24952ef218ef631c7c4178ee183679bf19ef28a61ea1732756d8021bc7e787)
(pk 9 29 0x1884290a58e06bebd228f82de39f4679e4a6a066385cd4fa6b5f9168965a287c047a4a658c0e976dafe213b25d9e4a1b0364100f861822aaaf18baedca93b5f85e0360d4faeebf35b4e51baaacfa2bd845f174dc50ce781b970116f14ffcb9fa1b0c83b4f7f1043aedc0d9e9b4af226c954f87deeab299f4cd9d2ec206f1c7adb33dfcce1b70c0379e231cf1cc77266b0331b597de31488c79eaf1cb22f759d4065cd967598a118e94a69717dd664ebcf17cda9778e5326df4b2cf758cbe5861e83618eddf9e395d7f8b04bc212cec7a0da6c4c7579193e99c570c26fa95c36518de79cf0e30d7e752f04d4cfacf22a1c1b4970c0dfe81b97f1c5bbc77906dc98f6ac619e4fa6206e123e8367967b863cd5f44135b90836ab9b07b7fbdf68027d7aab9b331962c6b2f608c58e01f5adcd52ecef6afee194cb7a3)))))
(br 189
(br 45
(br 119
(pk 8 23 0x3993e929a998050e679d8f0377f3df885cbfd59b641184059663f7b702e11c3e79b0cb3e87971d625a9f24cd72e315fa488221b6c263b0300bff10cbd7e2addda317c3155907a37b577678bc2590c649b336b19e733dca59057b5772f92631ff9ff79f5c871d8bcd52e6b027549677e92631db22525b7d68767dec9349ccd56cf0b9a8c9d7f59d8f0c41da336c8297e4c9b2cb196e7b179a926ab7ea5efe745861d7fdb1185cfa6a66eb6584dee3260a4ec7977073ad59b6637e35a49aaad7f79b2cf3664980c938f3a92cabf6add2fe3a1)
(pk 9 36 0x62baf4fb039c28f3e7c16fd038437b63d7724aee2f4a2b18f1446f098ff70fb4cc7e79997a63b3e67cf15ee8a4b09acc8695482d8f0169b0882f77d632d806763dedccf87c73fe2098e5b10c85ed68c572e2167ccdeef1fa8b7017ebab1f9da6e29297299ec9441ab3c749082067b678ced92406ce1278882d18dfab65af66d77188c7ce756684ce94559639d9684073c20ad876a6109daadfab103b3e106dd1bac5e209d96c94c767fb8ab42924acbb709b42db6592602575fb5ebb94def24411f38a480ceb17af4cc0e02cb7ea9f24ded5dd6e85ee2b255f9d79df400cefa94d9d9692eb2bf8e67c6b2273b550aeed788d8437e79f5ee2b699992bc7105fa1f630c7d18831442032e1a495af2cb94aee88deea0fa9aee8acf4b98ef697d96cebf6d998726c064a31e4b3dd46426c23b6a5dcab42ea18f11d96e417267d2ef8442565dd2877a319d5c930267fb4b63dc9657f1c4310d899c0cd6bf1719d7ea7dd97e87d6e072c82b4c068a1775355e8c8bc57e3dfdc315dee9b21c4ad55bbcd379ec2bd29e6a929ecac78652f0900fb99fd73b4cbfab053e833fa763659fe26720b861b))
(br 36
(br 104
(pk 6 20 0x9bff979acaa0359666baf1b3d8376416010d96feefd0d6cf63ddcd1e3c5fbac53964cb88285c0643e38dbc3)
(br 159
(pk 6 30 0x4cb486d86e19054f5e6ec58638a8fc8efddf4b3395e78f8344367c8e84bcf306b58d28495cdd9298ee7d0560c0699fe35dceb7cb94a60a5f0bf45a3)
(pk 9 31 0xcf98e971bc55326a1e756c78c4555dd979cd7dcccab42170199f4ae188201bbfd58828a660367cebb705f6e552dc84ec1735f1b3ceb16fe3b93cecb5f99f0da485cd66a57956cf7e848379854596ff8aa3b1a4b2533adad9ebb80d60cd42e3bbc7835e40dc2475bdf398e32924a3ba1257301a1369babb2172f5d9cf78cc360ca7f25be8c2dd0aade44384dabd4510e7c94c72fc1bf71566cbfb87d10364bd5b3d361f5dc4133008bb8667422fe2ab82bbd597e0bedc979bf596b7254567cfb3d9e3cb8363b017902e857fa3e22110b1d9e971376ebf65829f52e7daee518bc417935332506dc35e958eac70d65fea6dade6cfa9284f1fdc43d61fb56be17d19d492d182d96cf424a7d7b5830ba6cac2f15b861f7e94c1453896d182ebf77063d585d0df81074d098e060166de3c552db1d2584fb010b816ebe4c43e3d580dfaf728f38c7970086cd0dee3e9d8aa8497d7ebba5c6f68c2e64ce109fd62cb2567bcc557b979f467b09f653252f193b0cb3c50ee481584cd9f46158aa21808555f68eee6720d627dbcc262b7fde3678ef36977987)))
(br 96
(pk 7 28 0x2f7c8feb767a2a6d8e1fc0c945f5f75b2dd968cd4faf979b0afcf6648415e45f31c7c3220fe8c61043e92842c6b3c6b703021290e5c8a5601ab2d8be32767b4795735afd2eabf1c63f382d36678a4d8bb4cd4cf9ebecaea7368ac7968cecc7bf99c6524c77118ef63b31b2c41011586dc3)
(br 66
(pk 8 24 0x2e818de5b05bf5e3afe12ae86f397fc2019040306f6c97ab00df5cf33e6f8721c7c7d9fc5568cbe57364ff588e39ed966ac75d0086c41613b00d98f69779008bb863f7ac06d52ba4b4ca31543e378d30de11d99d8e6a75b0f281b5f036cc7963c06fe0b0b9938818de31025a35de498e6d6982cf1c3be2eb0fb2cc2bb95c0978f2416fd0538be806c78707f05bf7ad59a8ae0b75e70ecc83b68e1de6fd5b15d8f5ddfab53926d3190b9ab39edb604c263aac054fae3b41156fcdbceb559aaff39b476d37e9ec1663dfc0b18fc525d4651968cb6fd0f80bc7ba3d8c4058cab31cba1)
(pk 9 32 0x15c7ff382621c4d092bae6dfaf1821ffedec3298d20b8c736c24bd110eae29c122175b3f26394b799caf325962c6730ec7c72296dd118cc9aae90d0765f1e5c0bb1836f1dc9810af4d909d7560b10571c05fbed0af374f984ffcde0dd926fe4579e105b7a4e4db19e43b2a9f06c160e59b02c6aef6936975b34b16fb2f1c14860bafe53bb8de5736bd7737dd17cb4c691316f1731fcc70e366676d251e494842eec9dc2bc0d05ccaf2b33a9e0c857e72170c964bd6717ff06530b98d2bbbe8ae1379cd80b95bae5f25b6cc6ff96cf6cd8aa215729bac67f1df22bcf61803b769b86bf8c9285d563b299a5bac831437262b15e7d09b6cb669e13bbbc7021d863bbab8aec70aa579b4b8cbac46c32c9b79dbd0e59ff812035e38742bdcdc2595857d930cfff538d25192aeee8e794cbbbc77d306ea701afa5928af7262de15f9eb8e504ff78ca62a9f5b8c869d7e896450c4315bb241d3e538ce555dc6931887c72980852f0aa573894c6405ca176daadc34a9c097fcbdb8ded34ccd86f978e3117c4dd77e1834faee970ed6dc9afcc7a3)))))
(br 216
(pk 9 30 0x65b806c7369c60352e37b4cbd9f1a46d423c809d8f264d7dfc677931f8ee18ebcf24e186cc198d9f0f88c2acd9284c10caa7a0db1cf210ced54e68eee4de999f0a9f0de64068d25e71972fe4c392e63aee0e0af3a2c6f1c630e14ff8e632f0cd87ff77745f231ab2560d09cf3ada8f9b998d2378ec0c0e793099e799c642e791da11990f8ebfb86255fdc30de9c66256106c693367a1253f3a999c6332972ff579ed7dd70fdb9ad967da24161e4c86cce7a67ab036da19cf0ca57126d9f9f49105c319ccc3936d199bdc31c195724b201f58be659e31e729836bfb866ac7224d57f06dc319fdde463e8c765181b32172bc3c98e31d2809db05afcb6bfb86532f35bbc53a2eb62c873234aee31d096432631557e750d8c7173c7f75fc66ce84208c836bfa298e5fc3a6e1d2f7d)
(pk 9 30 0x958e2517699ab16d392e56494218ead9b1e8a31f3d8445f3bfb6cab3b1ef9c3668cbe64ce0db3c85ed612db6c76bfa5cf46301aac8278fc303632970bbae0a5f15a6cbfc928cd59f250c9d9985e257ea5dd7ce3f1e87c76064967c824ba17933fadf2ff9acbee95174401b533722cbfe70f85dd4132b3e529d6cd258e61490d8aec183ed606c4c76bbe7cbf8ec1b8a193c7977931e5dc95edfa8a3b06c8200fbbf4f70d9ac64f29767aefed0820d9ab3817ac2c62ca7bc66da73fadd16bc5692578013d63b06c7bf43e5765a482c64bfad9ac76bb9e7465df87740be781bba3f8d2bf30c2bcdb2bf58ee6965958329804debf5df38d61417b733caad192f367d33d2ecdc31d82e5fb43154f4169b2e8f83ecfab82e7f15cf714154f59f8f1d599d87675dd7d19fd6339b0d99e020d8ef54635dcbe7b4d8182e658e0be9b66634b97817c6bbe31c0416563160ceb9ef918faf18e75e6da79c17b3d8fd661758de460f73819d476d32c87606bbbe8b2ebe3876642b0af6e483d75b1c6525af105773cbc7ba077eac5a120ae56d6a80d9ebabb8c85cffe76bde389a187)))))))
(br 98
(br 103
(br 96
(br 88
(pk 7 32 0xc70b8cafbb487c93b33fc33d6033574ab8ad566b7c8f5841335c6bd5120355c68ae6bb69deb4169713cbbc10cac8e3809df7f70c84369e87cc71ed3a23779add60342330e24a131)
(br 84
(pk 8 26 0x182175a3f14320d02420d438f971d69ec7e7db719a583a1c3eb131a450d24d918ee1a1dd55dd917fc63f2585fe60f9d655acc2b44c694e9abc6f3553ae3b71b4f0b9641574d6b8c1083b37f21d960b1c94b4fb05a5d1e15e4aef48c3d212d8e8735ba991d65ac139490b8aebef915e2c05faad355def12a28ca35857f2afbcf2e1d1c5a422fb33518f362d0a21793a9ae644798ea38a856ac7cf934ba456d3dda4d941e5)
(pk 8 25 0x22e1764875f35d0e97b860cf641245773355d3c753262e3768e1cc9c2425c9c7d9b2939da41a5c7470857dec3235c71d321c785c3631aef23cd5e0b7ad832bba58dda75a530c3a8e5c619f90ca11862e62438f82ee95d3509e67bc2e384f99c30a1dabee919439e3a9933516f75ce8a7b0be4acba7977ba4692758c59ec826149b15e75718eaebdbc5cddeea743a5c6a38285de33d8a1b7184cb25e05c586426c588677e40bf6f573caebbcf62deb8e2bdd4e34b16597ca8e0a0926c8ac3d4b231186cc61ae324e0dd22de61ba61791ed65228bbbcfd12c55f2f1ba5d66445baa3ba5f2286333a18850e99933105359654e85d15362e6f1987e5dea09d5def1be5d93ac3965759ecbd7cec8bff2562d1e4560a3e6adc60534a8e2de59178d7bd7ecae975b1633e6c1)))
(br 186
(pk 8 25 0x6378e9765b948b7985966ab665b6aa10cd7cc715ec10ee66ae2a028d1e49ebf865ae03ea199d04450db65b5f1733dbc6abc6b90f8e31fb22e21236e3042afd443ac9915d41041e1282f331abb733cca18326435b6dc6bf96dd97c8b9aa9fa4223b82eb1451fc12033618e2e33429b70c66aa1dc0694a8ba409cd82e66746921d0d09ec6d66100de45b01c390906ef38656d528c97ac78eccb64357f13cd74692a5dc34e8099b610a70c432e5b7648ae1b5baa34c71953)
(br 216
(pk 9 28 0x3c745c2793b401b6b53acabab598c01affd6ef8d3c73b97ff92c9d7d22ce0c663e16ca8ee1f31c082d80b5fc76d80b5aeba9412cbb25305bbcb6f927b0613e356e5d63906873e7a4c865d4d508b62e18cf2874b90fccd84a97abd1aec824019b8c5d74eb6a796b01005ac7c953a0cccf9c246e0c092cbc70c736e9614e965d6c19a85d0866fb610178e4263baba4835ba1cc8356b63909e3a13cd74533329932cb065733ae1d754d9063af0fc8d6eb78c54ae6874092ca985eaac12fe31daee1ba4f25d871acd743a2bdf2597480a1d833a94cd4ccc679c275a53071435da9fc6b623ec2cc36e31c68fd6b639914dd23332848a2e6231c6d88d5b8a4acbeb35757491bf24275bc9e3f8c8bc998547757ca29aba58daca087e090ef4f9c9a0c953e0c048b8172143a5fe571ca097e6cf1df2f1bbdd225b06dc6504be04bb2a60eb8d31e745bceb422e6474c318e26034ae6f9750b97f9b15157f2be31c036a42ea230be2dac83277a463c1b04333b7acbb1af91afa42e7c84dca5f3976c833945cb68732752990e642e842bca7b97166354e17d82eb57)
(br 226
(pk 8 26 0x6a215d1fea634575aeb9314e04964212226771ad4d1a438d684a6ba8ac58d631fada8778d159378302a6d7184565da2e3db07c3261dc9227e3877f9196d6868014bd6646be641936dc60a04b16591594c6487b20cafe729b7501156a0a049643e2b2fa1d83215b10ba8b4aa29e38243b916ea1db6ef2cb1c86811baef156a42b62dfc8f264564631d14551aabc644b8b77ae8964358315860b71b58cbc7ec8c71976bcc833c75b1f25609173c757)
(br 246
(pk 8 26 0x1d65f78e274aebe25eb3b88b83e3633454183b81a188b918265635ae319a982914846b662c91b7c1335fc8cd3a6aeb30774c642877499164bec584c13192d0b92e0602dabd55b86ef0b78608f872e6ae91eaaca97464aeb72d019ac68874bf248d975495ca6c588d7a0a9d21ccbbc06eb3543844c776b98d2ebaf4a790d62d96188a8545c95d5d2be663581a183854c277c7608a762c86b952e35adbac8c29dd7b660d8cc2ebf31af933a557f646b419832b183310a2fec12d0bbb2311921a2b6a30ad826a9ceb4eb94f26d7265f159b)
(br 16
(pk 8 19 0x36cbe27b069b74bac37315eb25fc701ae95b6b16cd7e62d959e3a8275a1a2dbac120ef42158b9d6656c434fbb226536da6dd24dba706ed0a69b252f8ad1adc604fcf2630e0d8ceca0c3bbb22bc5602196b35330574a6c27e0c3bf586b138d1744cc62b60ccd8e2e3f5b5ccc6035d231cdee31ad06c1185c32a04e1c2af2b28cc6b4bebd2982cb6e9928442931a60cbe2b75b305b3baf8b8876380d8a19b092afa1dd26aeb319931)
(pk 9 31 0x1ac351301a771587c1360c2e463067701857ca6c5d1dcbee2f913128b98cba06a1c14c1b30c506c70d606b4cdabd2c8124dc390d6d95de3bbc56972dbaca60a6a849d2e93b1ac1aace5b4a780bbcc61af86ab1e85ca82392d42af9419e50e1f04d0e6260812b737353e592dbaef1d8b07c4cc1afa36495d3a0a0316facf99b7793b7a35a99e3cb9aa1c246ae9aaaa27a6ce4b4542e033cb8687013174ac18ac13abdd6ba87352cb1cc1b32bc522ba965fa0b0f9ec7a22ba9701a536109e4a8af21abc986bd7785c8c6b1a0315d8e49420b9ade65755495de229d78e536675871ad3bd2644e8c44c6b4ba2808abb3e3b9331bcd8b2ca4745babc315f60c595c745b759590609b07f24e8c8b9832de0a30908ca125c60a266301a60dbe418acebf90b95e7c8298361ed817a40366c21257a9f2fd5e229b7c971824ae193)))))))
(br 111
(br 127
(pk 6 20 0x12e6bf7823786498e072d9efbc627da4b5ecb053b5ae1493ee99dbe35d86746597cdbde15bbaad6e6fb4dd524f69d21031ae92cb758aa74d45f279933ad1d7bc07360add1745)
(pk 9 36 0x1476c2e1f5d20c7f2982a6cd5472d8093dde3dc5dc54713ccc9bcec5b5455742266ef15321f5dcb225116d715ee9adf21301996f694545153e499065a618bc3e2bb191d15cee31bbeee09dd2e99e0c9d6b027c7e45c9b55e6b31aefca2d864b6ae222a8b9c6888ed861fb9ad77313aac9de632b928a737c269beb5f0ca981991ccfadaa08adba9b7dd75ca1f455dcb2536a5d1a8de69eebbdd48d9687d092c9ed3a67a4354aba158e2f93a1fcaebed38fced7169a25d4a6ccbbb88bbbc574e93c2f97bf5eeef277ac1d4714fe917c086495a9166c01f399ba2dab07c29aef2353bded5d011f8264f65a54e92ab039687df2e2315b98c5c1452792b3aa4bacf6baab35674b906e25b49c7709e15b6cc17ca74a64192792e90c59caebf6e8951c3fa4e9b8a5cd4f6f2ef4208349d52ea2f67154da4a137c516649479272dd7dba27c2ba3b4c9264337e2498a17a5066eef6459573a6a19072dccfa5e4e32e213f2745dee15ba5b8110b196dde6be1))
(br 107
(br 104
(pk 7 23 0xc7aafa75ca231525051ddd67bddba5742e2f8cfddd264bb10dbe11eda9d68b8494f6ba62aabf40ec78547c090c58218fb86662be72ba456af1dcdb2f1823174f6493dbc08fac5b8a7eb0539b90d025f3ca2f4d9832397c68d5e3b88eb553e11f7ce60c86b1ecb039ae4a2a32597b8feb70231c5e43405efe3)
(pk 9 32 0x1842f3d80edd7e5d1f3551c773050a281cf2325bdfd565b951161c165d43aed15471ff6c86cb99c60f6d765a21b7abc556cba43a1130bc2679299a85c5514ace94503aec546f1165e1d28859cbfdd9d4bc5464db7925025596fdc05dd9ed2fde2eefe2ffdcbe5360cf774b76d1777f0b2eb04ba5602664a876b86899ca2eb873ca2879bf329724c9e2dba9ab1e53d2778de6aa93dd65bde91d830bcaca085f470bdec061688c5fd40338ec787c659649bcd2708f07dc32bb4217ded4779dfd6e3de4ef6a4779a75f6023da33ef6588f58a97dd22b3697f5b0f92ba946750a337b3dc5cd4f75040d9f75b01b7c08ef745f590c86723f7eb353da4e2d8b9411dc14c475dd17826567b54155e5d91c4a8697db8dfaaa926c19646202f7a7c11bbb608c2653fa9c142eb1e6b6f7ce17cd8cc7dcec533f4914cc85d3760b937eee91f1eeb6ea3b9066736c574dd0a25fa10bed82ff7030bc59f7c18cc14da28ee915690d7b4d9189d79c94b2eae901c8f0ec7))
(br 105
(br 133
(pk 3 5 0x1632ef7c2c792f7f)
(br 121
(pk 7 20 0x63dd562290ba4a2bf406bd1558968befb5550a8e5974baf783e3440622e0aeef348e2f28ec12deff7229dfd4acef7b1622ece4f0bf42dc67b15758c45f03609658cb14396f6c422b490ba2b500cd48f5da48ea565f174518b6d281f42cf7f)
(pk 9 36 0xceb59b8818eb4d85efcc63c7bf0e5b2f267532f2fc897e626d6117ae43e9d08afb0b55d62b2eca397ab391304c6aa8a7617b4bca7e38123148e2d78fb7bad836ab302e4fd319bc731bc6d50988ac9d7b6336718b6db834e751cda594ea246655a6bf030a616d46315331bdaa02b91440e29c2973560d126d5f82cd77667e284f1c1fabc163f9ad2ebf115b3da4bbdee05caa6ca66ab17b82dd60304f2472aeb1cb6ceb3b82fdb55426608896df8d7369fd66e65f35f1d0bc8b7dc16a158b431fdaaea70517bcf13df2d77cebd0d6f4acf626cad9db414a167299febb87c62033db2daf359a85d6c2df7cb9f324423923aef019f7a78ded79e3cb85d6e2abd549ec569d03e12485dd5769d6136816db78f9e2dfc034a17fd5d67d9b6ed15a6c3eaaba54fa177ac4f692f701c381708efeeb7bb540ecb63c7ea3a257a939b73afdfaef714e9eccf84e32e2b43aecb7921fc7cd4d64ad7)))
(br 104
(br 133
(pk 1 0 0x67)
(br 94
(pk 7 24 0x2aa792baf4953a6a1736ad457103b936de6b89ebf0f8c84feb3042af3c9f66e66bdbe716850e55542326bb3f5108b9783b46b277c7c993c62fd2501aecf2689ed276d620abbae381cb7504c135d7c5fbc81)
(br 95
(pk 8 23 0x10bdc3deed0884c8c7927ba6d7c06ba1dc5c9b6a18e49c8e608bded5c01cddbb6f1dd8349d08d26aba592f8f7ee2bf18c7f918ee9179239978cf65da4bc927b612684c7aa718ec18c97c1676bdcb2dbabc7b36cdb9bf96b21c5bfcb6cb28574d4d72472f183ee2b15123abbc8d7e4cdc6f71f8ff7e042bb1da6e2790380c1602aaadd36920a22f1915ac50c63b5c2b99212f0eed7ac91c6b1fc0ea3b1e0b2b8836472c8ac5e505c9ed8aec1247b7123db8aeaa31d260a4f)
(br 121
(pk 8 20 0x91d275dfbf3adcebf19ec54b26617009ee7bf702ae3a5ed97f270b7ddc5628659177fd5fbbcf6f7b8e5f908437406d40b3266617312909568c93a9b30d7dd2595c674bdd37f2764ebaa8d2034b22dbbd5e3af8998c89ed6334de0c1899b5be465de59282bb8655c2e9b024ee2ee51fa42cabeaaf511abb894f358ab2c0e0b5bac5fb9c07acf7f19b7f22bcd8ac5759052f2ee2faddd6ce595da1c566a27fec5)
(pk 8 32 0x1848e66f2bd51cbecb7e8fd685c4f24cc9ece919720b2cab37153b4c22b9eccb97a5d791d54e0486d31b8e55488c15f1582923cd85e2e67c192692842f5d85e642e86832eb0515c8e9b490bbaa75472493cf63f6b9d69d0ba8e5915828bfc6617ea485cf6e26d63c06871d991cdbdda2b05169897d834249ed85a17b7589ed747e7682c86bb26bbc6e3578071fd96592f85dd456bd35d364a6d491e41f923ab8ee38fa43bdea4bf70ba97c2e6435e47a3b6c91d0db70beaf10f10c955d78cd0efc08e4f21d22bd56df09910952ee8ecb7e8be162aa22c7f4e778c090855cbc91c1cd33c851fb89aae96e2e18818436e560c5b607596bd7e98d85d2406d305b7024947eba6bb8a282d9c061eee34fe562c2035d9288aee7b0118afdadeeef)))))
(br 96
(pk 2 2 0x1c6feef)
(br 206
(pk 7 22 0x62ba18bca5f6ced7641669c9dc35bd5e5924c18be57dd20a2f371cdb585f75c520bc536f9b108515edb8618bc6c70b6e9db15998f314650d873b2263cabbcd5505d0efd17afe4bbc92fda4b2333323bbcc1)
(pk 9 32 0x5d087495e3d3e45ba415f25f63d2ecb764b7b6f317f740b0fc57afced32f1e1cbbc477451521fabf5c33c7bf86db64a576ead3003d62aed3b6e2b49ae4a0a3b92f14326225bf5e66096bcb59b6f991f38bf5e96dd485776c0d3ac7c5601cbf0b29ac4b649a4e3121f1e9702c620a5301abbe396eda48d69566e75de38a73b6e212b1e78b30bc46ce4f33a91c5cb702dfc4c24c7b50df87f5aeb1e62ed92aaaf3084bf792f3e47c54dbbfbac09239db6e6d958f2263b9825b9b2fe91fbcdb0e51955494d718983b796fac774db5965d20a2b168998eef6a6d97f1d90b49ceb3f12c55e4fb1885cc84dc3554f1edcc7053f3a55f5fc46295d2cac478e316e7d663de432d5238ad360a4d81a3597db1dc26aa81305e6330badbf419d7cd53a17154dede26efcbfd35e86598dcfac54bd2e0bb63b982f37ea4eb70992eb621c037e2bdac7774bcc26aa98e2b7ea4f7509e39daba53e19bad64dc385e095bac41bdac56c72d8f837f8e7d96ced16dad7692f19b774956e13554ba77188f314c1e205fd69b15d57beaf))))))))
(br 94
(br 178
(br 161
(br 109
(br 158
(pk 7 20 0x7b8c9b9b5d4769a1cba5a32a5866484fa93550e04f76a3dcc9b9aebc8a8673e3594b7b93d6e231cbc8ee13f5ec79da6d7e9935c8734f6bf79efaa6a29fd0f3e2bae6317748b6ab0bbc55e697bf82fbff1)
(br 246
(pk 7 31 0xaebae238c5789974947189aca877b4a59a0f29ae7961f7175165cc191367c655fcbfdd5eb55353974eed7310e266b8af29c7935ec4cb6b143bf04cf6d5e6b7c80f71d55316b4f78af19ee5e66d7375c547757316f3d2e67f2613caaabb18d04c96f053da8e802b114bcb3e4a2de0a474befd4bb88ea7bfe799b8655b3ccd7ad74380a95c456e8543b9beebb0d8e9f)
(br 14
(pk 6 16 0x394cf55172d92bc22caf278d7c4c63f8579af2e67a51ac04e52f7c8865ff68ae6a7894ee0a1cb9e5782897a08b28ae6d79a95e19bf8d625a3ae27ed4f1dc145b5f131e4d771bf)
(br 104
(pk 6 14 0x29757afd272f5ad8f35d258596640414b3cdf8d77287305865049587dc4a2f35cdcc8f3313dc4ed29c2f1825489e2a5e6b573b4a7d414baaf3b8e1b585)
(br 125
(pk 6 11 0x2ee7d9e890473ee40a97bff0d5692875eb2ccc15699e3b709ae787f74962dc7afcc7fb8a7b33219397eb3d7a8767c0975ed70dfa35972d0167c87cf33ef)
(pk 9 31 0xba52d6e23194b64747ef73f5aa0524f26b3b9b9367ccfd3ec27bdc74bb3dc4a91e49e87715a00df99fba6609e67bcfda9630e4b0bcd2eb13c84f0b54f11ac5decf9adeefdbf616c828479ee35443f4cb3f964a6c82bcd6205977100bf5e58f32d4b33e27b1eaa8cfdd296c7e59dcd71d620a97711e7cd4f0511b4b3f96f3714bac58f3c91d55a48c35ab2847867b281e40f7eef5b94b58b65fa9767af50e330093f2cc8290faa15f84fd91dbb6a721d4777929fed515e4758f6112dd67c2fcf4924bc9fad95899fe6f771ed22a11afd4ff0c1461caeb1698e3bccd9147ba76b4f1c758b2cb4d93cafde60b9f0ce1355754b0cb319c93f62d99304ae23495fbccf24f1e7dc27e3c544bc32584b528abd6ab1e2aef29638d85960abad4a958af4b6c2e2fd4b97eae19cf2acdf7eb3e479ee4f22c9772f18af08f3f410a854fd159f7eac44f38e616a51d9e76982fd3fdc45bc44772ca570533ee38e49e5fe5ad23a5492ebe474d42ffdea708df38cc26f9913cb262a63abd1c71c61194f05c2d5724b1ee2b9679bb7f))))))
(br 82
(pk 5 25 0x16e30f97dedc7763cd765a8e7d82c6baca0c9a1c4301632f03b8b3dfb779ac4426f3)
(br 104
(pk 7 19 0x16f6df9e53d7ef956f2f97f57eb9be97cae604b3da0d3e35f2616f5f92cc12f2feaa35bb44317e5e6b2e65c755efa59cdd7b2aaa286f956f30ce3ab372f94f6de8e8059512ca770ee1427a1d1418a97c31b6dc259b4c98272a827df7)
(br 166
(pk 6 15 0x97ab35ba4f977284f0d594caf56f62c25aca2979615f834e5f90f35940997aa57a726bbe4b657d5b2e24ab872ad286de5eea7779ad3efd7cab7b2d8bdb)
(br 100
(pk 8 27 0x3ae1c76f6b282d069f29f2fde5cac796978860098bcb2a2049fe41aef35039aeffdcb288885efed0037e2192a293cfb1970cdbc2ca59fe22c796b64a7fc67eca19dccbf3e9afe8a59e5ca595ee28631b8e1cba19c5a2ef7e88808e3b1eb8ef26abb62029e53bf484f8eb4ffdbdadcd1566e23189f4b5c99ac43bf72bc79617f13cb584dce9f67df65c0f263eeebb93179aefc379b233ed7b95faa3bcbbd84b5094f22ca309e64279ad5622f196b501ec69f38fc8c589ef2ea729ef1be8dcf2c7902df50e29df2cb143973dee395e3c74fbb4eb85)
(pk 8 30 0x27865ee4797c6b388889f4f9651ff02bf9b9be9eeb653e37b8fec3355044d6dcfda05cb52cc3265cfd2d6b9970e6653f127d86f6d3bcb786309e4bf92bed3e4bfb9f66d65db94fbb4841daf703998cdd5bce40625e323d4b6997c4b3734963d2ef313cd7778f2fb10b4f7121bf2d89622b7052a65c6f9bfdce5f938bb4771b9be96eb137369ec79f67d217925c53e2fc285e35482f5c7e5fac4dcc771bcd737b97a5d142c23cdcc14fac7add0b514b93c61420a020b2ffdfbd962c9bcafdc5ff65af962bf778868a972db2c4b3b72a37f17fe39f0e6258f56f555de7fc38a5a5ab0ba4bbfaaafd80a423f16fbfb1e2bc166d2dbf687659280d5b86e20528665db9fbe4c27dc712eb670ee3b594ff7be51d))))))
(br 131
(pk 7 25 0x1847d0349d84660e12d5cd4d676c79e6b574160f84bd3870267650daf1840c57c57e5f8a7bebc666d7b94b288cafb724162fa2b3b876bd5bc54d4277a29853f6db1af882886132ffe64f02a1cc2cdaf039ee672e5f95857e35bb18667657158a978573b4b8a9aaef79e6873bd4c26bfb96ac390f8a5af588b7997eb16cb2ca52c93b35ebcdc4da2aabcf)
(br 151
(br 158
(pk 7 21 0x4a6b8dcc95e6769acdacf89e1dae44f6b85fe6b12c9f65a87d73613590c7d825ee764bdfc38ef5af448cfc92968901d9bdcdabd43afe279ee67af19ae9ab5c3606d740d9d89fb618bef2d7cfece4b16b75394f1a73914187c2199683ad71af475eede358a7f183b29c9e1d818a635ceeea7227efcc6d93f5f3a7e8d6d70bf5e13daf9d2822e6313b443276af610a76e6f763)
(pk 9 27 0x1483974ff7793c06ccbf1f7e8fb5fc7729cb986dc27dea1c794a09e78f227c51e42dbfe55940fc92eb3e1d96bf98c8c1f1159b2cb284bba8953ea3bcb3ddebff999e71d6d8becf5947778c2687251194f5e337ecbeebacddb784d7e2329e023b9430f3cab11caa5c529bf6c2cf80854e117b916bf31969368a61d7a33031e4e330a5006cecdde30984f25ba43a8c61cf298deade6fa2af5af1dd9f231e4268be73a14f3f61098ee0267873b784f0a8eadf3a310ed5dc26de52755bc62259180c1be751314677ecb5fdae3c9ae769b4620310e8d964066d3b3195e33f17cc4f1aeb5471fb3d7f11437ee54c916b316a9613c472ef2311e40b4c9d2904ef4ade5931e61b2792d4fafca3f5c27ede1db3e7709e6df8b59318a9e38c3bbd4a5fec427871a5ef34cef7901492d5df449296533f5fb61ca286072d283b7b5ef2317b8d7022ab15eb3d8c2252bc9af849735cd3b3e2a63acf0db6c29d8c892e61d988f28b61368d12966306c27bfcb64bbd7a57964caded7618a5a281b5))
(pk 8 24 0xe18c427841f019c6fefd0581cbfe189e09c3925e4d7178f26a46043ec57539f6fcbe0d812f69415fca8fa44c3099652ff3ad3251f4295c2b026da5180ee94b7eb51f5c329e5e7996d0e63cf00d0e67f0cbada150a4a35c1b456a00ca8559c904dc32f1b5f497ee098e56ad780c37afefac235ce294b2997cbc3ae57e113a7c3583649ba54fafd9298ccb77b6fb814cf95e8e8cd75465d27836bee187045dbc6d276f731bbd5bc77051592e16bc8ad5573a13c7375ae1189e010d9b4a32530cd7cf17f08ad2960af7c253cc6cb118efc397))))
(br 186
(br 104
(pk 9 32 0x76bf195dc037dcb28af33be4f213c2f9dcd10169e73d8fb2ed55554b36b3e6b8ea64b5c47df73b618a589e85ca1d71bcd2a5b4d9f35c1b7b8518642397ef72cabbbfeaab880cae1d853a9d4f04f14b8735df25cd9fea9584ce29684a837909ec76661f06c2bb2bf15ed66901a329d53e01be95c42385c0baf14fe514f2ac3b6212b12efa5f015af6c0e2977e2336af5551d99f0d8d64f0ec2ed704fab01a5d3a84bf0fd7ecb193eb7c0e21279b72e2b9d92ebf0336c5e1c66565399c6b15eee6b8edd94eb0af8d6286ecafc54497aa8be545ff72d15c505d4f97729edc6b15f9e0a853c5165ceea3c96514e02219af777fd7dcaa082a2e13c14ebe61bc9934d0b943c8a73581d2e52d0ebeabc61fb8a98557a1c06a113dcb9c29ca7b5ec29d031652fc544a18ce6d06c2df7322b754bbfebe6b01a2bdcad32e667339a4d74e8530977ce0d90f8f02956868a4a037ba5c4f35cf7564b)
(br 109
(pk 8 29 0x17b9c8f2d871ddaf1a52e52c32767573ccf2790e3e79ce8f33b7e95dd59e9dd333b55a714cf9cf2b88fd5e9f5a62d46c2999573ab69170e7ea55fbdc43e7e707e23daf7696a9bf9e7d77877ef0e29c08ea99714bab4571c21c9ef2ee23f13dd4e34a25af62dd75f9651dca7b2f3dfc1293daad3309af7f67d2f9c13ec9a1c94df36bafb97bc4762ba987c694eaf99da6d55887efa0ce71fd62d3b554b710fa5d98ac30dfccdde6e79c28a793c6d265af3ac57e91613148648ccfa762c05121c99c2c7aacc7b5ccfcf88d89eeac58a2cfe9865bed535494ce5cd35334c28ade4795fc2629e693cc2b9476c2531592a2b3ccf9f2a0ef0b3a24d71199e2b4defc3)
(br 105
(br 58
(pk 7 18 0xcf8577f16e1dc30fc4c0363cb5099ed7bb8d74a6199e173fd4719e2f144f2535de41befe8722b301f999e43a113cb417e5593257266be59e6044ee197386a610b3ee4ebaca4a9729e032c98d2373cfaf97ebbfb89e67dae5eb094f5f9877f3c677ce72cfe732de42e297b63b977d79edc99867bb3e531bcf68a3fb935547961d8852f3df8865cf7f310dfc424f05d2ed77d)
(pk 9 30 0x2c50b9555963cad3da5c52c0c01e74a4bad8b73c429765b5454877901e7ccf75e287c7be14530e7dfcd721c7d4276f900e742ff9f84178633698044a02aa8addf3d7f35d9c579b4135fdf385c98b853d0bddc9af8bf85cd77970c9e13c460df9db6f219d0a96d31c6e2ccd7944f6716d7299cfb8415b08eeb114e233edfd8f14be3142fe715cf99603533880d28842b1f7ab910edab79b514070e61e187c6d6bdfbccb13ccb6608fa1cfb63ca590f96689edfb21db55bc0740d472df3e79a5308b766cff32f75e7f94b65a24dab4792d8abf1cadc3ecc71d5bdaa47b4342e0a25a6c780c434500617668969af4a90ef64a456d344c2439f1fddc875af15bf914f21c95a2f993c62c56d7a84751d9f16ae343b2d7aadebf2f9be2e53c3e7d118280dae01cb807c30262f6ff9f84730e393fbae5933f00af27da1dcb317f7d3b8797266cb1485dd4a897f75fc7749d857cbfe7c3ba1d28f24fce4b))
(br 103
(br 80
(pk 5 11 0xb90e647921cf316ae67898f19997229ae57be4dfcf3e8ef8466060b8105)
(br 42
(pk 7 20 0x35c9732cf84cbed6e180d28fb15d427fe914d66bb87842788df0f94e18ca9bbc08feb97125d1eef871592e148703b3ebfb6f0521d1e2ae19145c56efb119f3332ef1523c063ec513d7f0525f867e8b90fc435cce5fec1125a1)
(pk 9 28 0x439fb7ba1ccf7533847bbcd887c5652d9f5fc94e37d08838ea2265ae1f65d0ed735fc69ff844d756f1713c67cbf0c1967968ac5f2cf70db84c8aa4e4a0713c796bb86cb5725984970ae8de1cf0245ccc309ba8a1b2c2e033cf29d42aaa0243843999d2bbdce497cf1b7aa2e16583202e58f65b5c7dcf8bf7f1865f8633278f2c22e4bb8614cf29b2c4f0b9f4a846f3d9667cad61c60979e5f0516a9babbf0963fa2b33422c472cb91665fc22fa530110ed66403571589779cf3973e4b839b24567f0f08fac30072e2a230a395fcb179ea0380c5c01791ae5dc36b8396d9b4ce1332d296aa97d1455d43202d36aba828abc857959f5fc5a2e0b93c563e3431bcbe2372bd36a5dca7f8accdfaef434f914cf4bc38cf8617e230af828aca61b74f99d7330f0c2ffb9b4562e159ee3eccbe81a12cfab4c2fd3de5d08cca6dccea8bca0caf84f1757108225792e26ea77d2c6f01b85ae617cf1adc302a1e3d9)))
(pk 9 36 0xcb4a7b15364a6765caa7d2e45bccc8b99f42f8f6974e94ca70f9f45cc7d714e80b9446c33b2211fdf6de6f219b72fe260a155fc965fdae0b95b8608bcf77f0da65f5ba1cf2278296e052f97f79970384f1ad6f0c72ef872ee3781f3f9c4bf0c4f439e41674bd33d2b86d34e96c56b75fd9f3ce58c333a9df8f761973de1d3a66e1c5338cc7ed35931c6bd71b22cce665ddebf7294d3a060cb31f0cfef0e9d7e87cd6378a866072e12e97393daf12e7d157f15be81f9aeee3bc3877bf0f82cf60acfb5e93a2afe6c89e25f510e03ef49cf28a7d151de79cf5e80c54566c9f5af3f89efd0f99efc2b0712c5c02f0c06792ca45af73a29f44f67986ea1f1585c676b875bf10e081ddea790e8b7d2cb28af01b9c2599fbc8bcf0d214e1b592ebf7d25caa9474bf7e769e9d58bc832cfcffa07f7e27b4d2e218c82b3ecfce04cf154bb39fb01a9d0ba9e77bee107e27cb8ff6e5544f3eadc0fc4a752c8dead21cfc47824176f8b54cf6b17eb4cc12d87dee7d0515bab8afd270581daaadeaa9d42e796705fcee5cbef143099d42bcc9e4b951187b4cbef27a5c459fdb11b0aaa939981da09f4a71f5b43e93c659ec217bfadc4b01a12fdd957)))))
(br 171
(pk 0 0 0x0)
(br 226
(pk 7 29 0x109cf438c971ba9f3caeba63149463b7135c13f4cd7216a14b2af163b1715d2aa75434d71b891b70c2a77ce79f30923027a5d79afb780be2f3db7b6bae53c67d2af8ee21cd45c232fa515b860369836978a22b683697131a77644bb5909e6b06d14f6b692be843af70c266b859d67)
(br 131
(pk 8 30 0x119b5ac40ee2725ec3b2ccf171af4d7e6a33924e959f4db0a130d677dc0a4b2ec67dd8297e7467d4fa6d01bceac3e80e1cec72ea92ae1f65c573b2ba5f2d662b5f8af1c66a765f76c057b77efbc415e64f2eeecac43277de27456875d525d909bdcbe6199756f32783f76359705611ddfc296cc2e67d597c5bc578acfa03754910ec33b05b735bc80b3ec2bd2d7143a392bc4b1dbaeea0b038eeadeb72c9d42debb9eae2b19b3e5cd36a612fbaab7964770fadeac62032cdc2a4b185594b1dd7de62f969be3bdeb3e5b75c5fade5ff7b544617ca3a6c30a2a6034264744317abf7f5dc5f6d3509f9eb772b082e7)
(br 191
(pk 7 27 0x618e4bef744965d70188d8b58b3f6c766bb35e9f42e650ebb92b08ad2e0b804f35e88cc9b468ac8654cb47bb5d7ae36e14ccbccb73e2f8cc3afee19daee716152c4be2c06fa2977e679c3c26b9b7da0995ce866e27853a802ae5f332e336efe747775d5bdca2bcda7d1896e06e1964144315b1813cbf386c65b1dd9af8af3eaf4d5d756f3961d861329aee0a975be7)
(br 182
(pk 3 4 0x53aab8766e61bb39)
(br 160
(pk 8 24 0x1a0ac92e369ae2377aed15759ed53214b6a8de65272c89ea9439b5c36633e33a1aebd495fb5adece38999ac06fcb28ec8ea5cda8486674430c8facddaf11af887333d80aed9e29dad7e19b440eef51daf5a7d35c53a8eef3cbf57f0e3b14f01c791d1c9bcd4970332b770f08d59f771c39d019e5d4a796543a7d3556f2cb384eac386a5e78c9ae2793ad4a79b646a7c4b3ebb2bf6710fda19f85c39d5dbbccff689e34809841b5fb53c965d55bd9d7a57956bf2b)
(br 218
(pk 7 30 0x351a446c1a7371942a271d6d80d1bd52fa6375394f75d5bc7709b941aec21b5c76deb8db6cfa1c8f319cb5aacf28ae522f0cb37f92125619d73386da2d9718ecc6bb13d5bcd4562f9efe3abf1a5d71dca7b16030de0e5aed42eab236ea75dc172b22c06596d7d9d1b66dc580d548ee1372f5)
(br 188
(pk 8 28 0x1497e65a76b67cdbb788c8ee7110fbe4b65942e2ff3852c06b75585c7687a92fd9c32e4a5ed036466d6ab32dfb99f023ba5c3200c388ab78da556e457b73d94b67d7f4570cda37cde474a7b163c8cf87d536b4d74abbf8f7cf5fda67667810c70e4f170b6da065fc4f2960dbe52e678135c66ec337e455485c448eb544c9e58b4aef237971daef6852f2d6c87239ebf2a8b0cdbeacd5e180cdace74f75fe7757eadc4b1d80d3a2343990cad9be016d2a6b78a43e923ba2886bb9652ec37a386b67372b00bae3b31119bc742637ae8adaa39c2231e7da35d6f3d7a6d0c8d7779f33efe8a035fceb5)
(br 86
(pk 6 19 0x184c36ebf8bd5962dbf6c8485f898b6b8c357de632bab79ed359a417612379e78eebf05c03296d7995f1e576bfb09647779a2afc06d417197d)
(br 158
(pk 7 27 0x4acfb557a6d5ba1d142e278deab018e2da6581391add0cb35fc36db18b3e033380eaefcfdf6a5c6f0e4c8def275d561846cdad7588de8955b8a285d7f019d984daf94388d7a8abfaad1203a91c9e4b78af16282b26de6b034126b3ef0e9c7443)
(br 167
(pk 7 26 0x5949754e99aebd2cbda3788c265c6646b8baac63029d5797798cf63237b5d9fbb33e3273754836597b426df054feda76a86d74da3785c76b8d8bf302e5e9902d35c7213ed09fe623c98655d699b4cc56726f9779fb10d7323b0b9b43eef15aebcc456c6be19d0979c4a9cb78545766309f673d7e53c77)
(pk 9 33 0x6bb2edae32c2b9a265c32d84f0d9ef96ccef3f14fea71b237c9dfab7ecfe72ac4c6775bf6d2ff88081fc0d98cc80efc0dad9a39cdf711487ef4594ccee2adde23ce6badc766d170213626378e96f25e78ad2e5934c848b8e3236e2c22d6de06e1888dad7b8aac060db8694296cc668b844fba195d020c5994abdc2ab0cc50bdd8a92d227986d55eaed96da261918ec241b2d2a914ee2ab67d152e8d9bebf89746f878418ee137ca731ac8849944b3e8ae1a50cb0ce1896a7d5cc21279ba24ae7a78b228cea92e6930b687264b687251459f36834b95ac22e5d0b96928c9186433842e021538898cde79869666d5d1bcb2c265079b846b45c0dafebb13c96e8d6656a876d52e31bcdf325713032c26bbe5e4dacfaeedec5984e426cfb551596c5aae1d7f1bfc31a6c985a2f5bc3222bf92fc365b1634b4ef73c6661bf75ca78b7b86573a071bc8c6d743aedc463cecc320cbc9693c06e19ae01bdef4e197a65767b3058cce795fc06bb75d314fff806df08db6fc8497e3a997a64f2d4380f39b4d61539096fb4e67bd2dfbbf766e3b83bb2c36259acf2261d8eebf171b7d6f62f3cea42571a4ac8ad2fd9))))))))))))))
(br 82
(br 104
(br 170
(br 121
(pk 8 28 0x1833dc95b810a9bcbbf75ea74cc95d20db5467e4b567bbd1a0de05250fd439872f10e5e2e195d64aff88dfa7396013aee45e6aeb06c2feac3108056f9f4eb2cd730c2f09008a8362f46c1713c6f67dd6b733defaa6a8d06ccfc9ce00bbb0220a102a8b022ecf17f385ecfe50086d0e524967d9c16ea1f46c506fe27b05fbca0b6f6822edbe10fa8138845ce0c6fe584405a7b06cfba8fefd2e635b0c7eb73b8773bf6f1786f75b55d14e8fd0e6a8d77fb8e961d92dfaef4a229bdab830d3c09ae8a4371087eef622fbdb822051a67f8bbe4703)
(pk 9 34 0xcebd4533152fa24161f63dde15d0c4135d3a37b09aafc434933894cf72dbdd8b7eb926e3ef249bd3a04ce67874961db00739799e2a678e36999b8e8de5f17886bf170795b6e2f150321c1b278194dcdc745be4bbd76ce2796bac8f249fca90b51dd9eb9e3b239d72e36b07c865f19e5bcb7758b7ba2ef686d31a7239ec8f63ddedf2aa1689714e971cc9a8e5fdbc39cf7163c16415fa4e0da518de891191b59b91d5e9cb8b8eba22de5f92bb77ba4d5275f882cfc24c990fb78fe22d052753ee52f90681086ceade9d74971aec05d7c19d93a904eaa3a4e2a858097a1008bc3eb73b8410ab3b08adf76e5b751d8f0f8092bad2416bf1bd0e2f7936987bc2e148bd0fb8b4db92bd4ea285c20910d64113dec174aef659fa06f71ddc404d78d00a48a8b73dfac821045c3e0b350333e1c4f06bb94ed358a730cbe3b92f575db651aabb79d606f233f24e2378f606ebe149ccc16751bcf6e575c056841f730f5adc618ae78f2d467e48ba13b))
(br 162
(pk 9 32 0x846a99112f9b4b8dae60dae2a9951c8b3adacefecaf4b7662cb25778713b845fc422d3b84828d3a926dca8e3724d746a773e2d2782af272f7714a17a4bdc6628e3b7442161dcb8c549d2f13d9f0d837a17b998b99b48b35b3c17761915bf2359f05b8969b44f678bc330fb61dce5763586d5bd9ed442019d75b3d8317a497d8e779ae357967c765c62acf495b8bd0f960106cbec7946278a5123b9a928a9e51aa93ac04d4959e5bb3ea3a296b1e89059ac4f939278d04bcf0d88571896a4efec8bbdbbc84b873570664c78073e7929e5c68d3577b5c13c84cab79aecf8de6ac1998a9e58f54df8bd639043ad0a1c1b1488b2d1ac749d8f01549ad9e67b5c19bbae3ba17cca2ab79e59f225a971dd86d3314a28820d8bf762d6b8adbafc9512198775e10a7bad2732d3ab7b54cc2f5f9a46f35156de5fbaee8fd87c22cb7667c825c7b62f82ae2a3a357b773305b6f06dd6034eebf6d971c9ce0bf7efbb6cc8a462eca1cccd79d9f19fadca85d5d156f60c299d2c8bfeb448d2035094e965a9ca7736fcf6189932133e5e2ae7755d3c7249232b2eb2ece8f7cf7e438364f22b33069d5fdd875995561d244f7b9d99c9d0db5d3)
(br 166
(pk 9 30 0x870a8ab7964e406b4e1d424dbc20b0f8edf4b3512c36e1d768baad322e991d5d6a993d8c5c51a20808b76bdd4e8b0fd60cb9424592af446edc5c719160da25d4ed792a291d2c8e7aaf575af8434f8c615d9081bbd2ed8e3b753ae85daaeb9d10da93bc308d8f2aa2df43915c8434757ecaa6a70a888b5f0e8850e895dd737ee70861d70de34249469155ea75652de54879bbf448c5dcf2258ec1b7587db7f45986962dcd24b096665cc34ddcf6c25dc545d634b3a9dd135c4f55496cb682795dc5cd6e6b7370dbd4faf1aece43b4cd775b0c3a3257391f94feca5b8a86691948ee89d1d73e51bc94f6173bb81a4ed6f78cd73595f4b1c85d1446d78a9980da64d55ce6645aca591ae87c216f84b2891bc049647bb985ac50506843a7c8b3bb7978ea739b92732d7322a978c2a2d7ab7965b7b0af46f36d2f6410e5de1f461d450e1f44b232c8e3145dbc72ddea767c2379b4dbf4ce1fd2c445cd0928c690c87d9ab7bc78313a426a59c412deecba9c048e93ab2e88de6d11999650a8b06eb61889eb0bd9977e9f0a890f7728cd406b0965835d71d)
(br 190
(pk 6 17 0x75bbbaaeebeb7011180d2f72886352de192ac18569fc1bacd769b88deb72e3765e32df9648eb458bee58e35cd4f75de36df23aedc3)
(br 226
(pk 6 18 0x19d4fbddaa746c4842fd330c45d66d3501a35aee75e770cee277ac8c2dbbf133f64e8c2583)
(br 133
(pk 3 2 0xc7e13b00e7)
(br 66
(pk 7 26 0x7b85c06a921354c9baee5179327b797a74a71d94671d275af5dee63afd942a7184bc1b4e95ccbedb4f5853d9bb4b247f73df2893a7c222e17a0d2de21865742a73db95769223c180d0a612bb9ee622e34743baee5c60345e21f45d90767a8de44733ce7196bad7df4b5d8cc739c0446eb5d98e84f5c0681db3eb9dc5dc194866bfcafd5553a6ac3)
(br 194
(pk 6 17 0xf6f6389edb3c836024532459eedbbb3deebac228a2a708e97199afc44a0fbb063bc2466c31da28f0c8e59ba10c73cb09901b5e279ae223bb5)
(br 178
(pk 9 30 0x24735cdbee29cc317a9a9c6ac701908921b595c4b53804363290e7e29c44c1bd4f77cdad7b2c94e5fa892a4cc522afd0d8ba1b36ff1d13c62c1aadf7e3c92c7bb4b61891c0f5c69e5cf1e4c9f1ce188bc2c1688dfb6f218c524d5a09dbb648e29e30a9e1513901c8e61ede2f59bb885f9fe962e913b36f12c851d3aedbc629238d755bdd129e29c77b4b71010bc69643a905843638b2b8e8c73112a4d9bc8e32a231ea408e1f6d89e14e848631bf089d8434740879d5bca7b5d146251bf5a6ef1513c843f5d873081923923bc8fcbe278b9df8bf06c0db4bce1fb5d14e58fee5bc0a5af5f56f69daa518ab06b888dca92d2c9410b954a1cd75df33ebd5bdaa518ec4f31ce52a71d59b8c15943ce7474dbd2b4b2df6e179e4cb4d0eaded794627b3e5bc7efd05bbc46e20375c85b666067ae87247696b3705f7fd4e5044b23a43064c2de62c1a3f7eab7986e39c34b2ffa59eee3a3df948e9d821eaaf777c8e434c9b2a27737fc55304a08964210cedc4c3dbcf7b7037b8e9f0360e5c7494be2353cc9cb147675c33ce208a89ee26397d4f1dab78a7a52f5730594b98c7223114e259e4032135cec8677)
(pk 9 32 0x6772bb4959b9691651929b454df0f8ec1b390bbaadd13e64df1f8965c6756195cdd96766cfa2827dd5bb54da022de52eb966f77716bcf71bf83c201b4c64df5f94f7505406875e92ba85c8663f45776dbffb781d836cf06770a7cc76625f44773b57669671d373764ae653c5bd151d56f0f2cd777e8e377b54766d60c7946889bed55ddfb2719b5ccf157ad333a8c6b8197a043ce7c267208b703712a51c6f1de3f74b49cc9ed8e54b06d31529ec23bcf863f5dd137dded50f8d9bd711e4a9b40613ce32f482673691672bd15018b7e9b4319af4546708cc71b6f5e6102518ed0894c7715e9865058369a287cf2610336806cc033b0cdb99f3f4c8a50c3801ea2cbde2ac71fb08c753cc363dc431e9fec8b288ed8e2ae76e31dd96d9091616a1dd04e5aa34b6fcec2d32354f1a6791512a026d9fbbeee18651ba245b5eecd5129fee2e5e5f9d4513328da63c9cafcc7335b92f4517dce89a5aca195ff64f7bb82ffa3b91d0cf95249db5e03d17b85436b745c199d83292fecde12744bf60de461b916f840cc28eab797f9c5bddceed31efd1225bffd15b7f28c21fdae2272d7b8a489630613d11dda6efc74e3aec95cc0d98e28b3eeb9c80add778356f456723))))))))))
(br 100
(br 109
(pk 8 23 0x1f34ca66a4a6c88c58e5b4f5bb9753229f22d3bf86391ec8bfbfbab4e6c1c727097f7f92693fa6cb779fea39b2bf1fcb4c7765d4ce1ccbfd18fc46abad3659edfa412fed38d18ee2339f275a7aed8378cbb61ba219e91997a2984cfa853bb13c5ed78aa4b06eaeba7cbbba6133eeec433679ad23994e864b7bb2c19d6c3744665fcae21924e1bf8450975d3a3b7592b3e6c8dcfbc91acf5f9acbbf73de49989e638f2412d711764f4dac5a1a488263e590935ba36439cb150f2db2d2ccb91c33d93f6f2365ef4f953fa11cf1b2cfc2bb7f1ca2f56f254259621a358f6966acf74bb204e839c2bc3)
(br 113
(pk 8 28 0x19e1d8a818071ad35f94f7ea55b87cb45185d8e3b12adc8e98fd44ada21cfaee335348ee902e473c420e216bde31c86740bcec5f67ef5b81aeefd214ee5817b1e6e2894c76587cd35fbb14f312ec1742cb30dec77b33523cf62acecf74401fdefd1acfeb19f5251d8b62e1f10dd99e71eb1892b09eda64eddca68d75cf8f715d374720310e7cc37498e5908cdc916c9e0199a742e1133edbc53240eef421fd47f714148e4f0bd9c4f8ae91adca10fadd2ed2299fcf9e2dfdceb9f3de4dd806f71f212171bb675d724f7f77790ef863b40920cf7bf49358a38a6d1d876b46d1f3d89416929d5fe7c2926d76a865a23cfaf585d13b9a741dd436963108ad8716b48f9f18824cfddc9b7699d36fd745ee3121a5b62cdb7e189a5a6ced4ef5a187)
(pk 9 31 0x65ba1109e4a6cf1780c55d53a7f8cb8676f6a4e7b764332fe2439e7bd624da298e5a3b1724a1c3b17ba65e75f8be5dadcf1d3fcc6d9cd95a79062314bb276bc90e69e1fcce65c375fb7bc2e8a5b0396df9ec2dcc9f62f74b94e968711ba90629795919d15d2d9ebb0bf10bff6b89da2c4cacbcd48330ba9e45b6423c43bf48e5337d62a3a15d2d2dc90f23a5843a785cb78abae093adda4ebdbbd96e2cc937e17fd67b48e893b5156e8d79425d73698e5b9b1f3b217add1a7fb2dc36c88dd4b65a2de327278765d9feeb5d391c6a907d7e5b21e533d3643091087c8d7a4f079eb29b3dd23f46b1e5b27e732d8e65d880c1fcf96b505ee9ec96add9ddebb43b863f6d78fcf77e9b4e9b416cf31d1ab72d968ec9e45e2677fb3e945b24fb49cf6315e9aba85c06baec9d788673ce9f75fd1a2a7643c577a4725675db86bf5be12fc62fdbb291cedfd1e4ed4e99d8f77)))
(br 119
(pk 9 29 0xcee91788cd76980d79b9523b3dde090833b9f18db327506aa84153b72d10d470de66322367908feba0743aecd7778f8ed234aaedde88ee5189e3a91c0eaaa8e5a219062e6a025bb2d8376536b100f4f23675fa3f63c8d0b779ec043ea39699610c5c4f13a66dd0e208cd8427de33517d08866c33de21e917c9d049ecccd4d2e64cf378e84ffd04fcf5bdfc2183e2ee36893d8de4a3227ba59eba2fdfcd485e6542dca90b8da8e178489653d8b72bac09e7a2cebb4ec6182513bb5fe6cd7a6ccfc266e59d054caef59e79c328d11a6cbf93cbfb64ff2535c23c54cb310420e75f150f949b675f79b064c9bb2ed0253a61f4825e10839dd4bc37ee19f309250b2e34a81d3aef24a5274c9dabb74ac4d7095873e419dabb779ce75543209e767c0eb50f6ea391a166bff02d2f5f0fa12c1bcd23aab6eef0bcc91d56f05ebfe3058410254cc98ed5903b16e5236747751c4335eb81d654d175bf9edd13325026c1c4aeb06b8d929139eec75e13504fafe01ce648b3a1514a8e1745aa9d60c5266eb4d90d3df48bf8a94fce5e1fc3f7549327b01618068e1b01a1fdc2e5194dc41642efbf)
(br 96
(br 74
(pk 8 35 0x32eef5b06adec7969ae2086cf63797f19effd7de5dc5ba235e74325e06eec62d301750abbc71cd81ae5b7fce7b6bdd47f3fc692fe6404410d8de9d28d7cceccba940efd0b80c843f9d66b7f4d968d29d3317c5cba0d94877b5679bbb1d9ba8449fbc0cbaea5a4b146f1b277e73216ee98866fdaf8c523bafa21f882025fd75de37b5ccceb7691c6243d26581b212215bf97897f402f6c7037c305d39756b86c8a6ca3179ec5d0de73fc9405762a17083c34475dc62fd0190e126c465fee83f86c0929ec9b6397fbb0b77f1928cf6be1966fd35dc3210b8c49e1046462170190a23bf5c387)
(br 84
(pk 8 25 0x36d54717813ec7750db3c54c37f0581c5203aec3968d7bb01b6bc68f88b09aecd7ec8e4931b9c875dcd85c3b0326d0b861ae1bb733a34c758a1c84d970cfb38676ec96c05edef03e657602170190b86b758b0a1dfe4381b6143b5d9d36d319f0e6a33ba4ddda476721fbd8f01283d45b2f44721ca43b170c7ef8d05ca91ace1f0eca8182a7637c76b684613ff3f86b72084d9c62abb5d23acf131a58bceeca4be966701979a82cdd6e122736a3aecb4469f8a86c3bef17f5cf2c349417470691a1a92d76d77780dd17538d249c3a2a66c1c73796069a7877365aa38364df7aec939d0b290dec0420836ff2344191c84a769f0829b87165e1a5)
(pk 9 33 0x2e6586c0306f081b877289b413b9a472826133dd613ccaefbccf4daed15772de1dc397f439296dd62e32c74ca0bad75da6b8086e740db09ae8d00db9137ea3484077f71d3cc0df7a1c411d98e5b2185c684cee0d01a4430f9ec4b4ebb436fe3a65ad98eea209093b7496123101e90ec413bc0c1b452f11a2b9cb574044120dcb13c9bbb2ee1cceff750da7584cc873b0b9080c0adfdd7399b085c06423b28221bb411a7e2088c37960266c2c7908ee4e1dfe87603a7c2e360b3824f9d36bb0b876b72da798ec1ec889f199df641b69eb610477fa30443a7c696047697304ff6543507bc623b4661b43bd876438bb6796c26b86c2e4269c69740c3bbf8f869617020119c8f63c363b21154531c52170fb4b20962b75fc0c628d7e9ede3a0f863818a467bd7f3dadc62093bc8d5057f189def7775f)))
(br 129
(pk 7 27 0x38ec1339752d2503a29d39d8373ced33915fb88776e1d8189ecb7ecef638761db1d740ecc04ec56355cf66a775c696d6fd0d81cd73203089057777adbf65a50523b3ecb13c7c16f1e7d5cbf43e5958319248385bc09d54c269d5b9240d775b65afd76bace27a170c2e9b)
(br 95
(pk 6 22 0x6bb1d775bba02cf3310c6ab2847062aafcbe0146e15dd6d23991af362ecd723de5dcf8b63b1709fa61ddfc8406b7)
(br 74
(pk 5 21 0x40222be5dd2ba203098445d96c217a98043631c073641758c98691d7f13fbcb5fb)
(br 88
(pk 9 27 0x1999b770c06bf908c706dd958bf48b35754935c0642bfa257634f670c922f35d553333f9ee9298aa524d8855a99e25e1e11c30ba5036039b60d62da1133dd384ed658966653228bdd1c35dcf01bd82099b95adfa6c896b703946cb3533d745d7f06cd78d0cb6386cd6fd5d0199213b00eee31c9d208b982f1490479ce86d0e9c8ec8f715ddfac2b70c22e662f62d7a412991e8d7ebb2ba3b3b5ae46992e8da2e84bb90bb2ba0de9b879e3f4cf5f7865c31ffb17e9da1b2d469ae70c8201b6a7796e2426b60d2783b3de4455639f1d5fdc33b989605c1174a5cb3b98ab0909b2aa577c3ac1ac46a2df7403c270cd70242767faee74f989e4308d31c0ce22a176b039db0610c367e995d9de84aab5c9b3593cc26bbf81b535ddc33ff6fd702605f8a6c82940c17e50bf09cb4c25638160c0e65b5ce39f58836333276fd5dd76106dcb7ce7106efe19b384c6fbb96560cb7d319910bcec04bbdecabb06c31cbd75d20daecc31bda58c79d0ee6cbbe7c6476fef796ecec1aec44032181dd923c04769b3fcbbc5fa25afe314965a10364f5f)
(pk 6 23 0x128073a2e9405d552034682e873e532085eb57fb751c651524ced71e64129ba5d4cd4745019ae32926af645778efcf8ca2e721353db2d8e1076e32bf8399f5fee9dfc3)))))))))
(br 162
(br 115
(pk 9 30 0x1e6eccf2ede5147735ce677d04be8665ee46d2b4c3e20b066a9d10dd1ba31c64be2fe519cc91b54ae97ef4cf9bc6a54cfb06790a3e97e48be5dcea282af45fce769ed7e20bfe24997782946bd6767dd36ea46f17a355633ccb1e102b3fc4612f9ff1105ba4bc52dcc73976f4cf458e5220a5b18964163bbfed5271e624f65d7d3defc7eea0710944f297c16ec15793ec92ee76fe2caeb4d85c53a1f1bf9ecc19869d3dbcf038fc699e4179fde3bb2ce2c738812367d2ec291667b0d58dbf0e7cf19ca72c24057a37946dbdfb2de781253c620a7b7fec1a711a57ccfdd0cb3ef1839cb7e07f504c4dbf18bd8c5f989df3976db7b87092465c643e0b6edc65ccefa33ad69c7d7b4bee4df4e98441bb67db8ed6755fb909591bd3a0aade3badc446251aeb1e6aa9c2cf69b3d1c18db41bbff8f8739d1202e211f751c3e9d2f11b3978d8310c6922daf56f37cfa518bd9ed332f2105ff6791b6982de87dcec2c1afdb3dca5f1453aaa8e6de1cbb10404b663b2dd58f17a1cfaf6179eef37e191e524045a19b751cc59f08b3a618b310f873d7e619d3085178d7c6c66755c6a1)
(br 127
(pk 6 22 0x7bfb56e19cf5d1f5afdee289052ef8c639cbacf35639ece4e2cf6dbc8f231bf017dcad9f6acdacb191946231fdf3aea1237a8bdcf760ef9c17140b3a55b3c9)
(br 121
(pk 8 34 0x729c8ee2f744b2f711104f6022a82aa4be37b88c7d4d733c157a22bf2fbddfb10ded7453ae26b9ecb7745b662ac799f72e796509052e3751dc7ebd157163c442b6e8720cb4c5e317afdd110c8766977b5fb2da12e8f8dbe1c6f157eb1e1f1902a17d2e8d75f3eb3e8a7d9b4cc55c4153a031a2567d1574ce48fa3ef52d92888a4b44ae5744775df2cafc173e6a3190dda7442be7b450f8a9ae928dab)
(pk 9 35 0x31855b1b398e120dfb42f6b6c522a8bc3ebf448fc071bc43744b25314a24f60b33c3818a13191b1fafd121f10ca7864bc96c3b86d4376875e8a5123f4b8d3de1b631778ee6fce944220ce867c839ee863cf141b794b70929a669456da24c24a8490c3aeba2594e94f3c923ce767a24da4a0b5f8a45eba8afd90eb6cc5b308f386ace5873da4a16ab8882418097d4710e98ce2828c6dafd96c63ef6d831b914fd33c97caadd8296dfb10bd99e55c21f798fe8adb77b88de34e7edc5b895f92aef519d9f7e9ec410fb6c0452519b46f7177dba2495152ebf4eae98df49d29ee56a10852b5e47f3da5d9e6d3ec16b8e3cbe886bf25352dae87fdc31c925d9bf463208c6be7b1fb3dee5bf118c887c37f7886bf35457ed125b25015d2a0546bd7f399ba9f4524a1f796ddbb3d7a6d10dfb012d8dbde6a8a894e98d763417c3a5dae3097908873a285d5127b5d8cb85259f4536af4ed15e55f88eba2232ca1f67c55438bc7eef4baf82fcff18867472c3a757699322c37bdcb4fd9eb26133afa48ee7b4efb4c24330a75f44ecb96515a985e3ba7bb5dfb2d99))))
(br 42
(br 104
(pk 6 23 0x5f2f1adb6ab7780d55c2842f6382e69024523b8dcf944b4e8cf441a76d7621853a3c33e9da504b2b7)
(br 54
(pk 6 17 0x16fb60db17449b7db0f568d5d1c11051a2e1a5f59fb75d65a8fed21d4bef0d7bb7f3bf8636c2e4abbf69aebfbc8ef72a1d62c2bb35fda6415c44b)
(br 105
(pk 8 23 0x139e7d468960a505de2b7ecbe75d3a379088dca0a66bb2bbdaee19adb6e55e6e2dece2fdf59d2821f5db6a6f19debe43ca9c14b98b79e25978d784338252a767afe9d2f12dca233578c158421beadde462591d61cd729add7f4eb86030ae4aec7d4397d2e9452c84aaf55d80dc35bb332a3cacf0b6094eb6c435d8adfb0a6d8b6857f2543b3dc35be138a1dde420237ba9e45f920abfadc079fe88d579a3dca6b8d70ad2ecf7e99e7e15e865ba15b02e579f65f78cfa11fdcaebaa5b62acf7907d4795aee2887cf9108f35c7e2a95a1d79b90cbb116b1aee5359e444439f78c695f012b7b11f4ef086be4450f38d11fcef3f49cbb3e9146afe77f6921caf12c535e9fed)
(pk 9 31 0x7445e714e8c3c367c06497943b160a9d5df44d76c9721aaa4b99e18fe479ecfaa3a27cff5da4e8765b4f193c93b2e0a6bde24cbafc9763886aaa125da7ac813c266d3ce1f796560f3c42d3c548f155df6e31c048abed1170ec4379decdb617264f3c85fa72aa82b8f643e92a4aeda638d9f2e02b10b9a809ef2c6dc4360fc61debcdc776653549c8dccdfed216b98b9aaabf7153ecfce17844ea52cc7ef19dba4958d73329661b7cf33e29ed35d84a6e2660321938eff6b50cedd747ee263be87d67adcbd3ab60efed155d710f3861cfef675bf0c87aa8b8dac03493eb3846ec22c70890cb6ef70d5543cb99f2d8505c06e88d1c21c8b909ae5301979d7ce77beaaa01f0c173e90db82812081dcbca886fd8fc7792b2c7e039d157d092d96fd7006956ea5841ba4bc93befe212b35c7d35b1c01affde792100edd167452f8c68104a98e292dbda5972b3ca68d05db310a5f4464093570d7f36838252231675d43a964b))))
(br 186
(br 58
(pk 9 27 0xb281b3e8f153e8cf8b8c72adaed3799588d2ebf94cbf8ee53cfb84cc70f099818571a1b70a102f859f5f30f282618e2ed7ea31ccf78c3de638c7ab30a172a291ad71af7f3bcef52f86b48741dc8f7971b166e6ea76de33dc34a425c7ff3bd5cc697d2d7e7ba9e78fae91c37348efa5f7e11692bdca3dcdcfbdf4cf75d4f39a6463569ff7d4eb36588c2d6122894eb2c0c41e78863e8594c264abf33d1c69a14e8fc179f33ed0d7e3ffd9ec5581968822b09b3e2895b6432e36e5cb7ceef75d963f323e88b56a396bbd2ed312eb2b7329e7165cf2df953a671955e12299d89ca56a5864085a2ed70eec20a73d9cbe53198a55f788cfdb5cfa35cfefef268611f745679ef6e03368c8fc678fd71c71d6e9d197ba8e678599f967b72ac54b159b47d43de51dff5b9f67b36ad33998fae572176de6f96bcdaf5fb1c63cb96dc30d7301ae8e7f282bdbf8b1654f6deeb99f04afc2b67a98457f6c421a7a96e4973cbe0b35cda296ebe733cc9571446675314b3f70cab971387)
(br 190
(pk 0 0 0x0)
(br 113
(pk 8 27 0x97e881a1d9dee31d7ef71a54b5547e2a824430879cb98961336df5563cb5b4d98f214c62b16c384cda296693f82f9f299b67163a5c73ee6de7ea4db339a552531dc13cfd1cab3ca1dec03330b3dc87ff8aad310c57e336c5409ff9d24e2970eff88472825309a1d10cc714321cac63824179e78db6639b6cf88631efcb5ef9cdbcf33f09b6567fc4cd303779b6f63e811ad471c6e2337d448088ca6bd2fbcc2629784dacfe8873b67121f6fa26d1ad8de339b94131c4b10d1a07087ee10c4dde2e84f731d1a972d02edaaa25bbc8742cf5b08b5c2267de45131ce881a5cf68a5bb730b3d9da7c3)
(pk 9 30 0x14b219f6b77ec5c31c39e6946404169735cc75fdc30461dfb215e98ee19e3a1352c4abf98c69744d731e1d2feb2863e521804a19ff1a5d12bcf19e2e6b8fdef56bfa8e4b4b84b32e26301b866e60b03e4b7163b6c12ef0c72e6bfa75ca1736e6e1df82598e6d15afc5c94d71b642c20b35dacc8c72146c1ae1c4b0f8c82d1a6dd5adf9494d710ca78efd40667f0d987fedcc65054735d2e3221aff9ef7710580b86ef18f6d7e461e73dee02e2ef6d84b63f182a910b99c4aaffb06db610d22a914c9d58778d3733584ca7bc69d5f18e35c380d9f013b6ef5fcd710c290e33de4ebf4708b991bfb77a988b9f1add10314b8721c09d4676eec82de66d7101a5d1a7b1977a15fcbfb5c31ffca0a75dec77d06db7098af43afe3f70dc4a5e78d20b0115cd128712a3513e331b860244d735f1557eef16ec6bf8fdc37118d4b05bcc05de2aafc2a8f2435f2e6f70c65f04b0b731acea76dec68d6129bbcbe21ed8d6638d62a8965cc21fec024fa5f4b973113cbbd76529ec26f5fc056fd7ce1584a15e562e5182fca3242ce5cca69d3e8ab6bcf2750e14f3b702ed8714e818cb8695de2b975b))))
(br 194
(pk 9 33 0xdb5558f67d7f2148e2d8bb2c04dbffe504322962e2a7468b8d7f2533058c94b0996bc872ffde5a9067152d718dec27dafee19eca6ab09896504097bae39291045c4f2bd1199aacb7b78bcf1a8525d15f57ed6455f5b8addefd82e42070f84dee5f5fd6e115f8aad05ff14d7c064aa5bbc530a3b84acfdb7780d7a3badd7f6d31653257d00ff63e94cac1736c82660370deeb717eacab2edfa9a5c59bb30ae52af3d8e2f7fe4a5057f1fb86877b8ffd5df92c72b36792991be798de8964614217c41b71dd7eb151f3e6b9a84a56c710a99af35df4cfcb9a65ba531cc976661630aacdacc26f185dca975e8be957e8935032eddef71fcf63374035d5d8c9c908874c1331c82a3b2d6cef16f9edb7297cb62ee0ae9465abb34ccdb52e330e00ead9e3f32ce6e8ffe7dd9757cef8d18ed72dc5bbaa3a4e6bbbe5c8d79190236f0c5dd5956fb7f3dd767901bfe38cd78bafc79327b19dd46a5c09c3f799e50cd466e18ac7932ff85d745b135ff28ba84657ce591ccf4a5f9a8ad14890e66426a2dccdda2882ab67d1a3cdfcefe1e152fda050976c646f1fcda7d8d252c4604e78d6cc2e36c5e2888ee7fdf416e1adca0964172b63)
(pk 9 27 0x75e5dd7fe8d252ea1c4412373db6b9bdc770d2c6146583436a3454f76315583c2729dccfb1c223e13108a98e0611ddb532ef86bf8cd84773196c4206cf9b426218d2eefe4ae1b2ee8432e657c19c38b07db614bbb1bdca0311883928735f0814a4c6a385528873e29626c582a6f9c9288d96be65e4bae184c61e58716c8c832e3196dec5aed8325cf03bb1bdc52f0a1cb61336af8c9ae09aac3bb180d8e38af84dd77bb16945fbf8b8c58cc257f35cc743bae035b794c34b1be90e14b63f118edabb1c6e87795bae1f6bdcbe84187427782b17421f1510e7d76255fab3bdae05cadee296314b2f81952559cb35310fb667c72a59f495550190452c8406ad76296a60735f086de13abe87c0eef42616db17ee031c482f6158aa8c2b235da4b352f096b5e938fe72cfb2c0e2b119655f10a1c08be942b0b35de4778bf56a59c529df857aea2d90452f6f01a7730d6f19f639eecfe11494c42068ee23131e4639b576df1a5c6cc63b9779f19b5f94092f22e56ad84da437f18cfa6431aaaf7753aff8420b6aaca7c3bf))))))))),
(br 117
(br 100
(br 109
(br 131
(br 167
(pk 8 27 0x1646b3f61453e326f9432079a39865e5c8f47e35f59c1eb344691953416bf85bd7b985322cc24bdd307e65e4e4eb63aac39919ca689a7b7a4ad964cb49fc32bd6d1e4a5373a1f88cd39279368e6f9675ea993a5b392f43c969fb31c66d611da72c58e655614c1da8a6cb63fb82cb2d58e7150fe238f5d62426e0f34ea675f26d5ec699653119e4e4bd6d3af3a242d6fd89127a2934f1b74b372b)
(br 178
(pk 8 26 0x29fd0c6fb78a203464f3751ac58fd6e593a9665f95158d63259548a90eaa4559cd14d370a6a972991c9695eb7c52d38ac53359511c9073ba034eba9ad80e495e994d1526e7271c0e665fb69cd64dd98aa1c562911bcd7ee5396c8d6d32dcd85a48c6571b14577cb22962c8e8e39b2ebb4ea96bc56bd4dfc8418c9b9ae86e3f1d23c364e6fdab8d606817f3723539cb5614be6e540374c4799bae290fd0ed3c71c4853a2c6b074ba462dd5a346bd31576e72c98df92791c6e55b8adf22bcb2b5e9b1ad379c20d50c56d6a61e047f8e3f1d7047ee5364f30704f8f4295a23e3457388da72d22b2f)
(pk 8 25 0x1ebd78d250ee519423bd6ee0d646535aade30a648143d3af1c5f752f6e96f11ccb31991b1b0f2d36632328cc3d7ae511a24bc60d8d95bf6191b6ecd2f45e14669fc6362fe9da66ccd97a5b4dfc9e390efcb9523a8eab03adcae9bce19c917c17a950c6cca6d55b38935eb4ee095d740e23d8e79d89d47ceab53a5932d34d9832b153adb835e769e66499e1cf35fb2d621f04fa6cc31c71554a4adb9298cc2dd1b52cd4c0522cb2cc8c0a33a723a16ddc59775e05e511d2a490cdd9a011ee9481b851494cd62bc1fd429167a959345bf69fc78edcdce6c5ac58ab4ed31c70dc1e46d3a9a0a5e2eb96bdd75df14aa48b2dbcded2cb4ff2d1)))
(br 126
(pk 8 33 0x78e1ebb3b49d5f05b94da5abd178f3149de932259ab72d83d2bb4ebd55ed56fd6176f25a0f769353362e25b8f2e268969144dab732353d1f1ab93e4f2e53b4ae41bb25b17ba4be1f169e82cec1faa5a81e7ad396a4f8bcbe720baf028fed39b527c54bf1a1948c5f3c77914b4e2f7cbae4a234d5302f9f83cd4a6f26d5eadc165a7258e9dc51a645f9aeb88e486c9273d3253392fa4a3535c446c707a66e8f253a384a65854f57a0f1f92b322c6be56e0b2c76672b71f17ac3ba640bd711a4f507ef22ede5a8d576a86ba7a9b9dc3)
(pk 9 27 0x74b34dd366a26f3a3b17af514eb0e4aba3f34524e5c35db888c6c9165b62d748f1fb4d1a474c6cd1158e5aa743ed3dfcbfbc847f59e97f33dd70c0e795d8ec3e7f071c929aa50e6d7280e3d8a34788f2b71f248f2078aa943f5868a50a71babd128a83c9d6d2e8543af4e5cbaf74aa1ba97423a8a557c2a7a1c62fbb186793aeec4707c57a9ed4245be30a0e32f117e34a0ac54d6a263a0f2530c0e0a6cb16e47253e7a048bfd54c3d3ad4d76740acb2f7322c7e4753ae36536b318933d0f45668bf6beb3a87c77da4b40fe3b31e4939eb2c24c0a577974fec163ca9bc65b07bfb3fb2cfc49bb5edfc7ecfc7ca9d443d01cf37ecfcaef69ad7f3a1fd7f22ca7f27695dc4d8895c80b52e92983c3f926d0f6f40e0f4fd2ad152e57a549d053059d2dd4be40b7a927e2a1fa50fc68142bc3fab50fd764d589adc5e4d45cb2c8b225d6737f34e0eba873ae3739909ba6c699c51bfd1c355aea0b0ce9c3e0fb92eee8e494a85a76151f6b0ac903fa7cd711b2eb7f3acd88ccb71588f738e41c5619a6dd6bc4689704760b039c8c87cd9870f445dfe8ec7)))
(br 129
(br 151
(pk 8 27 0x146940396f1d832cb958f0f8f22892745968080f96c78515933f806f4dad7aec78f165c02140179ba22c2fc4028a3e78e0a6f9a5e81ec64592f5183249a6c35e80bac02db35d6e8fc5ea91bc2e28d83711958b549648b0530c937ecda0b72840b72478da1685272a4fdda4d17be03b4d7a8a68a4e51944ff383c52e1ff2c17216c892a97be970737824cd179fc1dc4c6cb38c3780e842879d344a2dd8f2bb2169fa706351b161ec19e414c329efdaf7a98f4589317f1ec706f44b4e72f1b3c7459d2ca7f503db5da414fda5699efcd1e3a10f37cb20ca73c775792fdb27178fe3268162353dfa13c9b20bd61c72e5b0215d4123dd637388d5058322ccb011bdfb3ff498b4522e9cd95ed49de6a90792e051a726d5ea48deeae95d29)
(br 165
(pk 6 18 0x30d366beb8fde303e68a2d8f17223f58c70bbad77c7e7f14b2dc4e5a6792de5cda059e73bc7)
(br 101
(pk 1 0 0x5d)
(br 193
(pk 7 31 0xe56e593ecdabf2368922c920508fcbaa307bac491bd0a25a77907ef4eb4d70c51b3765b6f0b45ffee6cdabd07a1ea60d96b6d79d48c332daa4d941602379b43e9b4d42144dade4999e596e1f8cba67a66596978e43a15fb5932f063ee96d9a6dfb5e8bd0b869a8d639343edbd525d6d145a65bbb1e5291a79e9)
(pk 9 32 0x212169ca3f1c087efcce71adce96b8e41aecc7751dbc69d2f8ad11c4219c097e998ced464d6eea9d31d11cbee963c563b0c57ae1dd78fe42fd3ccecc753c8ced787a24a3425e5f1592b4f24d8f1da4aef5ce1b38ca591fadc7f0dfd49525686887da672f7c37b5ece2b2f90604213f8ca45b4ee1b5e664a1f5a5ebd1dba525d7361bc11eb277e519162b3788ccc513ae99e3bade8ceb26bd9a940228b2f5e1f07d8e5e5d311718ed36d0a25b9f3363ece931a3aa14e8ed34833caeda6e90a2f4432386e593353b3ea23f4cea045bd61fc16a9c5675a50fe0b1a18c3e5e43e30847198fd47f71b0536bc6eb88e0ff48857e7daec5fea5af199a74622b256b1da4857756c1705d249550da79079dd6b71f87a3a8fb91d6f1e3388e447ba1edebcd9675e4c0a563ee6cebd0de39b2843c7726dea9d4daf4957692ba05342f2d5b82c7f7e00e735a68de6d5d23a92636ebe08847a3a8ad3684164a663dbf5d704ff63f4c3d2dfd8e5e45b3b0cc66856dfb3fcd969e9a4759cf249a6e344d0bb1da69b24b4f24a3d3649b742216d0c7ba7a3b24bc86cf5c68c6eec5e3edf)))))
(br 119
(br 151
(br 161
(pk 8 22 0x1268afb8a4ebf17f9575f22868ad32ffa472a6e4c72fc8782972c592b4c6f3c75f82f4e2f59b9861a4946d2b71447a3f69dbe60c025237a347e0a4a5f62f0680451d78696bce5acd00428b91bcbe93ea3cd1f82ba99ac994f1ea35c6242f330529b9378f50c69e7e0a569021bd1ea945715ba349a76944b5071693deb0fe35ba85add751a0aed07f0b35b18d124ce564cd5e3bb4aedd46a44ba5ac983cbe175d0b2eb4c1604a4f9dab15d99f995c41a3d6e753b4e93e3445c1c9a3f1b2f585f882e3f28a1)
(br 173
(pk 8 24 0xe56e9351cfb24eae071e88e8585c6c9d8fb5baeec980eb703cfd0842ae22b0ff64981e5c17450582d4af97eed085f71222ce529a9743b0f98d8fd528ac322a983c29dd97b564d49755ef6bb2479adc9ca6b7e03b828a4782d470fc49e34be39740e8d548ae6d43e8af9bbcde31cd6fd6058d526c622df6537dd4e4515171d4df6bd7ec982908e58dd65e7587e07fdba9d23828bc1ebaea4a171ccb8f6297427885c6bf79f8e91c07418a9925272bf6a395ee9e714a3d885bdfb0a76954f11da9b342e8a6961f364a78d29762c17f605b146b941e91d7f71c78dadfbf682de0bfb01dac6b9af1f5916dcf30dde39daf6b8bf63798669dd4553014a2ed21f22c846f5932f9d)
(br 155
(pk 6 20 0xc5afceb4e421f71b3fc5fc1965ca1a26cb356e7fbce2856a19c43c72df1283d77c5bc5790d9317ca237812a2974f71b5df04fafe2ae56a252f0835c74baf1af5)
(pk 9 36 0x1a7d3f5a4a531b2114583059a5a4c33ecf908b4b3a1fc5894bc29eeb4a7af6a4ef32c83c1fcbac51aeb0214bfc8ae41ea480cd79a98526f0fd24a93516240d33b1795d2eaa901442544f71653dd4e5a742564daf03cd3f215e143b769d77e949ab21f30ca6e53e7a4107e307b59d62568ede0a7f1ced0f9ccf1c8e2d2bbe4a45a5daf9a5df287fe903efe532a4a46f12b99d12b4e49ee38a8a7b6f0af2aefdd8f4e51b1205a7e52e2c6969dc6c3168b3969c1694af03ec9857c58d2d3ddf5fc54a6e930c6f0549cb20d3a661916023d02ff675e9dd2bf8de533f614d3b90f41524e73a0d64a8a55d9dcd77c7b126dfca3593aaef9395df30ca70934e3fda415bb391ec510b19a6849160ae09cb4e8d1d82da8ba8a8f5fed46867d8942d1a071b20668064e5dbfc3e29ba22928fb149282952eee976970722b0cbb2f34c94a203986e41fa5059dcd54af81592158ab111d01bb07ee895c81c2b2e35a3c1f7764a10a4df342b27095140fcea24fc4a046f115aca9752493f151e49257202574e46283249ee693cd54a2dd2ebc4494a8d29a4e2ae975b7))))
(pk 9 35 0x4623b7608cde6b63a1e3ea92c97fa9b2a25a70a2651cea23440f6e0fe99d5f2562dc7c4654dbea19d4286b01753acdc57a747f07bc6bb29e367c926ddbe0fdd01d761ac8fa8a8b8aef305a9a107f03ae8ab4c7e846976ebb1aea1e7137e4429a527307c933aa4fb454729fec4d0578df9b9d244dcf66e0a4d9b422b78ca63994ba7ad624a0d1bfdf8d1758290675936514495d8f393f9d7a88d0efc1c5fb44de67530fca8ad0835f594f38073f51d64d11ca33ed0b1e939066360a173442a514e86f9b2efa4289c8af507edc5604bb3986f0a3d535fb6774b31d8514a5e0fb33dfc6528da79a2310dd7517fced3c932e320cb29d39dbc9b7667e93378ca473250b94da894bf8dea398f387dd476eb8a0832b3446288082bac8b1bc3d15ce662b5d3521971256e3ece3fc6937))
(br 104
(br 151
(pk 8 36 0x115e335e37acdd0a2e778d2744769fad239be849b4cfa6171523a2105ccccfd64d2f8ae4579af2fa1245971986a92128dca45d3591cce82ece942fa8631fefdd83b21670f971cd543922af7dcfacb649c6849175eb5e2f37c52d3d769511dca592130dd672c6c91c6b2fea17c296bce8a6d01a88e2a594e9cf48365166a4e4aa97246f5b51a8951a5b69cc32ca23f8ce42862123d4b9250fa3562d60af720ab374692bdfea3596a35efd4321ab8e728c4be9d5b0d67ecb29c6b123acabe3edc8e6c7b248e167c87d26570c417f26bee56739a7c8d03424d3ad68d2d4479a1fdfadc3c4e91d30ca7f58abf4f2e31e9411546cd2743c047e91ac29a7a6a47058f53a6f90c64dd6e8d34254366e96718dc68ff06395d7be49aa19a7b5234a72ed1c722e39b75c72507)
(pk 8 29 0xeb13e0b37c8daec466c92792f7d3a31d3f8f5126a88e35ab30dc4156e22c6a56705eebace452e19d5373aaf4169a9d150ae4b4cbbe9a47ac5a60a177cb446cb7d1213a5251b4cb69b9263af90c35a6c82964164995fa82e5ea972038ac14b631daea180b26ce417aaf81fdf0b7f58b5efbb238cae315f9a2b137c7ed346e73e536926f99a258f2c7df67bb0acb6eb4476a16c62eb290a47d36ea1))
(br 159
(br 111
(pk 0 0 0x0)
(br 163
(pk 5 17 0xae2cc37e0cb28f415af5f11b16f7c541ee91580839b0633bf6196c46f7d8b42f9)
(pk 9 28 0x874dbc6795835092e329966fd64abd1563c7b9ccc2ebe0f0c850641c08d4fbf6b2cdfae0a6ac745fb5c9c53dbe30d6cd31bc0b6f8cce852ed36f2f811cee61491e2c61958df11b4f3f6327eecdd08f80ece6b0340383d04703a4e312e35f3276a758b23a8c982b068ae68b62b7595ca6fd9285d37c61ad9691daf4ea6b4c0ac5c4875d668b4e9d149aa5dca849d945d8f1d8f41a8a50b39a253dbd8301af1a5d34cf272334c53638f82e6a9a56198c9fc8ebad05b4cd946f36bccd59c52925315b8605dfd2e3b63e29c301cfb424dbfae38ec2e3d3b4fd8076d20a6452d34b96a8e69e9dac7a2ee6a5e23837e769da2014a44b4e76196decc42d432542fa785182385e284a3e5d7341519311dcb6b451267a458d6539901e047b7e6a02d8b69a129a2885b59c1ee52ca2a522d70c7dbe3acc861a25a722cc94f1a48e867e51939a17011d08df293afcc8a3e453134f76bda2b0e86ded665143e172fe05b4e85271e9a85c3f3406ce885326ee6015a9fb36b3a6f5b1685142e4dc552e46248a5a67da11087ff64dc8d92b8657e39c30ec7a64d42e1acf9f1da7a7ae3906768a71c9f8e9ab8c1684b6127c7424673)))
(pk 8 32 0x92b77cb860b86f8fba82e5ef19d7e58333721bcd95f25124b45d63aecdda82f6e49337ca47118aa12d35342148bd34cca692c73c717cb8c793929060f493baa68bcfb0ecc74af37c5dc124c1afeee3828d6a5d6a3be5e64d17765ed2bb2cb4ed2fda8e93ed67e1a371f38056a2a6d39fd9e65e5acef688b6b9705b8f8e126f3f1ca7a474d31cf1d6ba5da14f7e0d3cbc59f21eb2677314fe39b4d7d48a88bea22d35a6be0b97badd20a63a699e86bf262d71934297c8348e2a2f7583539e39b4bda6cba65c0a0d69f6b1ac3cee6ed2366a46a7e07e595206964faf8f9c0816dc3fb13260c737cad839bb39122ea3a5c56234a046b7f126ffc562c79370c47c8307469c4932b9da47b861735a482c56940e4196bdf395baed62c798ebf0fcd11afe8d334db39ac5))))))
(br 109
(br 94
(br 126
(pk 8 32 0x156a1afad7a68b54524fcc0557977fbcbbe51d9ca275a2d4479b926d6aa12b56096dc44eb51f3bdc85a5995178d95f0599095e6e8a966354a2f5dea0a964f2023d69daf0997dc45e5a654c53231d66405fa230d4ca9c913b5219154494e4b945eea6d5e982ab393a8f97ad329f9aea161a350aa3d6f2b7190a75f05a103a28be7aef34e3d4a2ad35d5d85e4a8a93aa525de725f69a985ae4be4ad35d453fd823f56ade707cf29d1a76a4abd21199fb897c4b9cc8429d3c999905073a918cc76ce21075588cff3cc90ccc953ad4c1fba1e24a12ec7d5735c3)
(br 131
(br 160
(pk 7 20 0x2aafd9b5984c473aea2a16c0eb587de6e213ba5d0abd03f384629671507af556a99a1d6c3056bbd94eb2f1ad74b750c6b7dcd56d30ddaffd96c5ebbd6ec98236a6ebd9550c3e135f38a8e5724ccb9a09f9982c6c3f07937753abcaf479ce75978c3bb64cd32b)
(pk 9 27 0x1199b4e7eb4663e4dccfe63ad694479adbd21db41f82d11dc169e247f5b9b57a47bcc799f996c8cfed3471bae29118bf1228865e57b29b5749a16873914fb369c7e48042fe7e66a380fe79cc14d3193755ada86758e6eaf556b717e9a124d1271aee8cf5b2c265708eff39d6ccb4e356f31446b88e4dc6e35999653ab71fcce05669d325e978e74c06f75ac5e53ee2a91faacebe9e7eb02c09dd1f007af4c478dce5e6392f870f16c3830f34b66989af40ef3bac6c758f9343f747f699d69b8bcac0533bc9f87c4669cd0fcfe33f333b9194736e4dca872d605bd7987e262b4905b6b289822b62d6ecc6646097a672bb0e2d8caa40ff1982dbc725797b74b2f95b8bd2f1fd6ef92c9875784cda870ffcc3f2a17e2cee15983fb2ad0e3f1ad0f9ccd1dea07fd6c3171954575af197ac6c9c66d2491b8226dbcd3af66925ac33a68497f1c70a191b9caac759f8cb2cda5b39ce4e9cae8ac6b9219661e3cae9b7adaac655796ad4e2b3184c0924c0ef30b1869bb5))
(br 104
(pk 5 17 0xf91676a7d247f0abc88b0abd26d6f272ead449a532cb4c16cb82e22dce6416231e937)
(br 173
(pk 7 35 0x7f9e4d92d2a949b4344737c55de47b82ba72072a5fe369658e76d20ef3a474ae72e0b2c6d312255e9db8fece21e7ed823cf691e5683e01277fb457796adadc5f2db718ed74941ebf31bea0b17a763d1b990f61d5607ad90a7cbfd9da23350faa1a49e55555e0f78c5576e524d4715f9937)
(br 134
(pk 0 0 0x0)
(br 36
(pk 8 27 0x1763cb5016c8ab4c7693e3d6598db8995b8bdc3424870d19a6bfb3911982e1a50066b3b16fd1798da28d7f6e1aeba9fc2d27eb45a495150ebf8a9cae8ed964b1a8a8d918ebc87d27d64c036f45aef60937e6e1ff1320fc3f585b9d6c6c97f79ab008589a464da9beb775322ada011ac027ee279e73045b0b26b447a644667e18043f0e169fa6a1d3a1f2f04d7727c3ce195937)
(br 16
(pk 8 28 0x7a6599365c33c9e77feb1ac5398202bf9cfdad82f7537369f3b4cda3496c8b0a5fc64f302e56580d2ca4c3e9d0f44987fa7013204bbcc11d805df75d907eff344abf9fb3f6d936f259e694c58dc25adb94fdc982cff7c9158275adb4ee53931b0dd8b1307e5386e8af33f9fb24c372da6ad765ed1b23b2531b6a275bc86e53729c8042cc1756b325fdd4959d74b4d6da06e656a72d4746926ed4563382fecf36a54c9cc101779340571853ac8d61f5b17d262b2a1371b8d79c6a0469306a187e791d93751c3e3d77926ed)
(pk 8 31 0xf733d00e7a6455d41e70d0e3f020ee46f27eeff9c561f4e90e3f364564a8a1992e2236770d0e191f3f65bf5de60ae9fe59b92b2dc527778d13d3970c46022b765b23bfd8561e191b8725db44098dcc983f50c68dfced386791c47cf24a6476d6190b55cd06e320a768ec1e0c987d3ae55b00afe1dbf6027d81c0b0ecfcd1078bd1f6b3d2d249ab29fb8a0fb4eef539d04cd60293d64d759f60a72f6b949da98900e700bf63ee48d9e09828c9bb48fe4579dd8047c161bbc991e7ae0fc4dc583dd5de72bd891ac28ed96640b6d03a5355a52ff74564dda83c80b51fe7efcc7ed9710513f019a646a9a543374fde59d68e191fa8f24d456c0fda92993b0d774e56ffae1a1c9bad))))))))
(br 82
(br 135
(pk 5 11 0x10c4713358d03bf6b770dd6756c8d49d3cc6a98a7d24695)
(br 134
(pk 2 1 0x4deb7f)
(br 161
(pk 8 22 0x3a85afe4477912cb76c8735ab26cb03a69649a477ed7cfc3ff3350861c0e6a25bcee80e871e6fdbcbbdd5964997cfcb60beb82143e0d6c824f249bf67eba72070790e0903a212598291ceb85bdc6cf986f0e889321fdfde604865caea1c8b8a2d14e5b48ef75d0dd0ebce3417f5bddc30bc937bbaae9c9963229145a7ebb20d3fdeef22a8d93659feb169a4e6d5f22dd17e1caa239a69aaea4fde0dd350e91e35da58ae9126312c937132e1a5)
(br 167
(pk 8 23 0x7924fe8a9742379ddeb4d9d4249d9b1c70fd69c9ca5b5d4df5c9b5d6386c9f86e6396bddda75de8e7a93a7bf5f4a113ac7150a9fdd974bb63c5249ca68fe531f80a34735d1f24b1975fe3cb16126667e393fd97a14634e63b56f587da169d4dee75f287f343f0207dd9fbe91b2c734f1f05ce8b350c1cdef3ae934514f274b0dca4484fbf63dfaefe91cbb9a7595bf0fc8d7969ecb2175748a70a23ec664798fd9fbdfad62274fc278b2fc091d0ffd26305995d7eba8289969e297e98ebb3446534da5)
(pk 9 30 0x2286390dfd8356ed30dc43d91f891ede34541f5b9221e9117764ad7b863c8b4c88d3b94da71c72caa46569adcdf364645e29422883ec7112866c3650b183e3cc92a13abf19b993a5a6d27548a575e446ff08f2c43fa5df4a7ef0c1f7b8c8a29d77bf562cb250dc177734219b191562c0fba8a1b928f3765a11bfdede20fca687aa1d7cc758aaad38962979ae83f7ebbee93cc535b98d98e0f778efaf5c235b8fd1a398bd35525974ceb8865d73ceebc888ebee975d77da16dbcd8a9795d750f9a70faf51a293c912bd19bbaed3ad2230caf8b7d43f870e38cb95129d11e983f7437423b719234ea64580929a257ae2b15f97facba523b778bd36e90a47fd425fb9d7d72ec47223b1c2c3c9088c2cbbe3e8769d36e9724d07a6ce4beeb8a4da2f2d31ca6baa38edd5c4469475659f90d4dbdc8d29f9b4c46bae21ba8ed38a61663c53bca603de51416ba53337603e6314e657cb5eeeb8eb194b67e844648fe62299289e6e4c75d2a16264fdb6931b65adc52533969e65f50cb1d36e911bae19bae2d3a8e49d37fb3)))))
(br 58
(br 131
(pk 9 27 0x2e8d35f5fad8f9bba94858beb8c5e1cc3feb6e178ee495f34e6d69cecd82fb73696c7e895e8eed3ab0372356b307bad3baf24b4ed3f91e4543f8d6bd56bd69898ef5583c7d94b8c5e9b7566479d66509adc7e4daee99d5122b1956f7f15230b7368d43aefa7493124de9aef48d1393f97fee939ad55658096dfbd65d05ad425d46882615ad42523f9a238e658b5816d960816ea373f75104c733f97aebd22aaef46968ee6bf31cc3c2b02fdc962d1455223c4d12fdab123c90596cfda8352869b1c72d5b8122a59f18d1bf1783febb7924153f66328fe1baf9b7847fcaffa8aa4919c9816be73418be3f5fd0e9e4655d48efd812756ab7554565c62f0bd064ef58502c7e2f49755484c6b23a34971b4e251a2eaf5af22ce7ac773cc165b20c7a2fc5b4f751ae6c261fe1c873f768f2759f8777c96da756f9b97187e07b5d430b4fcda72f9b9e5061de3408c6fd6d93ae1d7c090550fd66096da6ba6a1b9cdf87e419cdbe713a27569a27e6d6a357263addd5c40abe0e3850b18eeb30dc57ae92fc92f416e8f36b059af5eae8cdda769a473936bdc375fce3974dd61cc80ad45a462b28fd68d02f48578add37)
(pk 9 30 0x670abaceaf28d69c95c36c8accf86b887ad366ba4dc45bf5e9b5a64a33ea0482b9376907b88bf7633e36bae96bc058fdb2e2aa96c048379af3778f38ce12641b3153692e2e943b4eba6d769469ee9b9cbbd9b0d9d0beeb1e8a5fa1945bf9e49b8915b0d4eb649bb4fe4450f373f05995d18ed13bc04170e0be55998f1a0a30e3ffd33851599d7736a399f863aafbf6728b7f22a36741fe7395d4e8acd145e243e1a4df2c367adfc73faa3b4eb7ce3f3c8a8ca13252fe6d9263687011e8bfdd1e9e7acfdaa1b1673a62b1b5a231d98e667c35c326e46137cb1e8adca75bc8be2a639162b8a2322dd8ede95916d765aeb253f4e68d1d66dbfc9234f7ef394733f06ffb48e0487eb648eef0b393723b40a97a9d77e72639afc3cc89deb1e4fc32144663a2aacef0b22e70fff433244c0aeb96d25de0f75bf4a99d763f3dde51b361ca6587fc9b4c964333ab14d82baec35fa04639de2daecfd5783cd172ba47332457f8cdb4c582f53af38664715274b40e96c4bf712cd9e97f1e42cff36dd0a9591a669bb5))
(br 28
(pk 9 25 0x211cc68df90625bb26731a47559f64939bbd1aec9963b41b4349d6eff1060e34b3b7dc0420d7456425439bd6848ed2385fcd493502398d5d7fa1317afe65992fda5a37e5ee35bb4c63e1e7ad981ecd7492b511a6c7b9aed0e169fa155e2fea64a875bfe884ac42323e7e9f8c8a9b983ff94779315aaf20d7ef9b8846eba8d054f45623699e4d5fe49351f7bf587a5b2714c4da111b5ee90ff396f5ac4371367ed13936a4d352b05027592e1a77909e35a74a6efebb439567b99c9b44286bf77908e3838083f6e4a67e199f0ddc7fb08c0e9aafe9275a17baea347dbc87cff04af5d274b15c93cae8cf580ea9fec55ffb9931e4bc7372a8e78eaa18a861e5a48fadd47ebb19e1d29fb322eff5fb333553f11ca7d4c5e0a78ea0c7ef93258d630654e0aabc37f71d60532ce87274e675f5c6cf2643cc99c983a20d7f4f8eff6a860f7b8243b250d06abc264aeb8ce09873c7475a0ea1b93190dfc6c342d41bb4008d9322ffd94d622b53e5aa863983fe5e361aabced35bde470ed42ea4abb1978d238a1906812c64342c364bf11ad03812721f21a84373f7f27efdd37)
(br 88
(br 190
(pk 7 20 0x750a196abd14d7b3a2b0fca9e51cb0d3a2b26e19bd13746d98ed1dabe2f7583c578b19855d4c8aceab4c726f1ab4b30f22c04463b2d3931af4c3150a8c94d7d8b3dcae481f760b5dabd9d0c8575865a986fd9c5cf495534f7f9272458a4cca6bd749b4731eb57511aedc38a35178dc75de67f828ec7a1f75bdd9bf62b6bd15fabb87)
(br 178
(pk 8 30 0x1aa1017ba34b4ed0c82d08ec72995a1f31cbd02fd55b53f67a29118cd1a135e9a80dd9d10957c8ba5d32cd7c69ce83daf5e8a8283bb34eaf98604867f6a63182b884cda09f1dbf404c74555253724e9be5f69cd86639bf774be93d2065a76589be5e336b50d5133a720a5335aeb4dd241aad08ab5e1fbf83f23dc4375f997b8abf4469b1e96632f916e3262924ac9222eec3914bd86845af97a29468e34204be57e07e847a8d87d3799c8c645f3ba213d2c8c69bcd54eba8464051a258dca9469510b5ce468667a8d1db8808a994a119b537)
(br 214
(pk 8 26 0x2738c7046cf7e85d76a72c393aa68a2fc843e1f7a0ee63ad61e4dc7e079375ee353b4dcb7e2f18776ce54f5c94bfc50de6cba765a5e9d70f8d0873962c72d0f9370a187d0631eeccea6ba5d020de2975b8d15a71a26d694258b5daea283d9fdc425e3b08d36943bdeaf88707d7c1f3592849491cf4762f3aa6ec65fca93ac56390b4dee10cd92b4da2ef0993b1a3f43b1621e57684ad36b26eeb97cb29a5b0672113b7b59c91d259b21a4efb906179d5087d1a87764b538bfcdfb255d9a69bee3e901ebeba3f0fa28ec953ae19cc04dab1daf319599f0d)
(pk 8 29 0xaed211ccdae8a62f4daed524dd56b7717ecfb58b3079244dfaa1d3a6e6bb5d2354c84bb0a4eb16e5468ec560a6d6a22ce99212730aefc15e2a0a3fe77718ac6a50d3641974e65fc91794cf19f9b8fabb21e097488debe70461fa86fd9dabe01e64128729ba536ce2349158a99f86bb2b88edfd0cdf97c05284662c847a4dc54693722afbb4f38708c3d6835a9277431cd7e5d4215c932c7a940adcd9c2b4dc4e9cfae092aabf468fc83a866b3f5d95f137bb2956b40654e156d6fd3ecffdc6ce49e1dd907e347c9baa9c71dd90251a61a1d50d9c14b4d2db98d6428d26eea47968a1bb383451f9fa93a291e7d9282d963f76b95d22b3aa2b397906866d6ea4acb3ec9bb820b5591e258fc46cdbb4b4853ae517a2ba45757a4afd8ca8626ebe3709bf8f0d))))
(br 76
(br 134
(pk 3 4 0x2ed9d6e7cc3937)
(br 34
(pk 8 27 0x7a6446d3179b5367456794471cd7454840933d333abb4d98eeaba2b0b3befc1f872ff9d1a454d3aea88ac86bb2871d6d90b0aead7ee1937f71ab86723beb8e5d76e0701cc74da49a9b2eb9a70eea2f21cba0b4d8afac93055b856d9751fca68463a1cec92d38288c527e3517b936598eeb953e5d666b75d9645e4ea98abaa1cc8bb9d39864f76a49c6ad2114f527adde29da7b4e9b119747ba6792eb90c80eef1cd74466d491dceb51af5159d6ac6a0b499e76e2a03c6a507a686756ca11b22599109cc2d0e4dc23e1a356ed11250855757a8abb9a66ce4dc6472944a53f1)
(br 22
(pk 9 29 0x665f15e039ce9ddb7b53355b868d43f5b061a9e6f2b743897d6eac1bc78b1f2bf3fdcadcbe9d5d8edc32752cd8bcf1aac284b5fdc7065b479f597d09d6abc58cc9621673a5a896e45e350a759c8f368a1179d78b43e3538be1cf4c64545e660a71c761eac52f6926d699a4bdfac145ec5a298bbf8f3e4fc6677fb864dc38836e38b4962d3ad750bdcbee231dfe7910e9808bc739d3f4e4f202eb4ea4bbc39ddb8671ce1a51d804a8ff492fd77e6023b4392b87c12316e84a6ce321197b16491929896ab70cbe7f8aa350eb8e2feb0966bf18d135499d70ad921ceb42ab1ff74d57f33990cbd4eb3734e99f499f860a8b086fe875db4c55747a4a3b46927323fdc743dd0c32eb9255496033475f261b8a8edc35b8bf1a9b9552fafc64df5d97edcc7f4517d4c3543b4fad157f5dce9d6f21d2c968d48e28671dd4537587f83b526e98d628fe873ae6caa9dfcb865fdb8f8593eb81a47467eb2fa291675e2c95762f0d6ac7602bb259a5fee97f0ff275d98216b24d7fc670c962ede485af17d9a1c76ba75f5c7cf1bdd37052e65593759)
(br 190
(pk 5 13 0x7945350cb31e88c7f2e3f5bcd0e4dc1968dd91473eae9)
(br 178
(pk 9 36 0xbf33005d3ebe294dad23fba41471c9d6a2fe72494e1b96a125179fb1401cfc843e670b5f79829a991068cc835d2294d9aad243a514e333b79aacb5824e9cd5512c3a5fc97a7cb50982dea6991194c8d4e07547714d9f232e324075370e11257a0d16f57338ff1d9d21f3833f2292d4f9c9a0e92b899bc66d31c2687474ba67321f0af794db4cd4491943b2cf2b480e8dc874a3b08d8e1341ad60bd7377cb532792f999cc253fdf93487ce5fc9924085acedf99a6865cdc6ac31ccbfce5da39c751a8348e8bd0eb73277ae009554357bee6b112cff16d5934cd366a3e2d8a1c9ce991b86cbd2c3e5a7884750f5d47468646628a126e74d88cd54746c96965fbae5325457c8bc265610df8caaf2a21cf862f850c651d393eba28ec372570c56544dc48cdcc7223b30994c32a7853c84fca9c9dd698c36a26e4f5c9b259c9eb98288ce4dfe352b1dc5ebfec97a39674e94f6bcda45ba4772fe24ccf967ba84896c9d72a3b2517a2977861ddc339a3429cd1fc549b554397f9d95146992e9581a1970d623d77aaff70d5b25ae4d37)
(pk 7 20 0x87212987e1f4335d29b2ffaaec9b5d638d4437a64bd8d75cbd39ad243afe639d8658b29aaf383d5f9a3349334b7490a1d6e2f85a6c6e1faac465f299066b0584d36688ffec8ac9343add6914ff1ce77574a6cbe2b0faea1d767f26c689a8f5251b343fce2b3933c388d2937))))))
(br 178
(pk 9 29 0x7eb94be4bb7adcb280d71058bc06fc35dd21354680bdcb24758b492f8ec8f29cd02c5ef19648ea756e31f8b16cc5bc0b55b16039c2d25753dfb8278eb16475a58be83445ce03b57b8b791d78ccca7e6799cce592baea76de634d559ada92ba4a63dfceaad3d6e2f02d562faff168dce2b33c50f57a232ea11f1a7322b1eaebfcce556ec3937f9162cb5a41e3b2d469b23d7781c0b41a04896dc669639bf49bdc719cb42ba392a34767dbbc71a238fe3d150af88179617a6feebf0a9cc05fbd93e49b8d6d315395ea131d1255e73dfccf770e2928843f0f3626e319fe02fd07e1cb5ac53a1d16d582c425e5d69655a57983ef3131ad0695446b4a1931cecb4aa5d243a5e3592b399c3bb426ed62f43a1daa71098ccc4609b50cad2f61ce29b82c6a048a4be6e18d795136fea746ce9c9afb16ec9dc08cbe1ebb2af732fdbe2bdacd955e7a5915da67aa94fcd1d8169455f7e6b6e616b7d7b9b5ccb28af010595cc50cdbde96e28756e8e8a86764b54e34f5f0143a2de2bcd446731b788ecd5f748f4d50e9daaa8bd6902c127c83d8b1dfcc7eafc020e38ed6f9b9a596f551ccb4877681235f39d3cd1e83)
(br 190
(pk 7 19 0x712d24dd20b7658b2f88c560cfbb317cb50605616abf742fd0ac093af78d2ec33499970d239cc0341440d9d15ec5857ca3b84df229a0c5fe6058d7ccd13cd06556a18b5e5fa7bb18097cecf387)
(pk 9 26 0x2f0398684b064945e28d1cce3afd3548e9932e32755ccaacd8093a935c77658b09571fb947039ee3e16f1ca2979718c9b9a34a66be60b996f8498b7282b17f8d097289a64d356eabdda05dc71aa6a0c0731b25347894ff262fe5615a11fc651ae4d2726fd91b8eaf193505b2a28703df80ec605a74e609748b18a0762d1a39bdced78f384dcc92adc04775f0ff5a31b58b7881c3b1f2ece6ec83baa8c90f6e4aec832c6b47ffb9fa0fb8c631e8ef2c689551f2f9557fc3a0f9a233272dd261ca1c8733551597d960423d1405de3b0f9e50ebbf72ed264a32ce39aadfae4d7e165f832c7210b0cbfd1a1ff34e624c9738d6aa8302bce6c1b38a1a9f55e1e8a392f0d793c59d2d2c76870735db5215d5fb073af723be603fb5158a43ceae535083f0e215f8268db8a8f2463c52500e8a295eb1eecf31fd96b7753449a937132215d8c94cbc91def1a10cd3980e7fa35154743e70484989a6e3fc879a9b00db9e4841f192feff0ca154b168703865697f7190f1a03dff9cbfa1fb220d13106932512a6908ca2384c2c9b97fe677f9)))))))))
(br 133
(pk 4 5 0x2ea287ac62307ebbdf9c73)
(br 127
(pk 9 29 0x64161fe2bf79ae2a0264b635cce65def351cb71a2d918096aeb74ce32ed548527e6f8b6560523f555e7decb35359beb756190ce72ec963da77eb4cba2abd4969d8f293cfbc1718ccbad96b5549e60e3f5d85dd48407c73bc347bca47e6b5b98eb12dbf001ce65898a81c84bfea6f8ad7d365bef6bcce32bd5da8dca0a5a2dbc717118573a5e7177bcc7c0ff8e2ddd3b0cb387c7ed3bab063fa4728c5eb14d98ef7468ac5037ad1695970386408d791c7ffb4d95ab758a6aec0ea3b4eeafd8a25daf99821dfb854b48b4ebaaee6c849acf71c16310f8fc05809aef349f71725cb464869e3fb4330954ae38a181d125f159da0b1f8c46e1d8cf7afc2a1ac5acfdfbb1653cbfeb3afa62597ed417893f67e352d4d8b9c8b4e8b45e0597c04feda6896a214e9e3f0ffd73f66263cb6df397f768442b71f22958c75527d8ac5af78a3b2a4597163ee9705a8f26ac24dfb62da7757e81c05de17058fc3e42be84afcc118a0de47ebaeea35a71bdaf2ebc87cd47e4bd49468a4dc15b697c5d6e05c77ee4deac8dea4697aef0d)
(br 121
(br 129
(pk 9 25 0x1d404c48f63c831bc652ebfd622f38febdf6bd7e230f3736936235e83c1462ff677ea1dd649be0877022da6cbc8b767518d6c0739d4df1784c7f08e6dfb33fe8d902bb4ea69bcf4c796af40415fab13aada3524ec338d7994837f179990ed7e33de190b03d11811d8c8a526e82d76f35b8e396caee94d9647c7507e29c73043dfd7b46304dfa3fc1166a182d6e063127afb1658d916e83eae67253216c625f20d74aecb22b35e9442caccee2de71169431a477b4d94e877f35ab71787e6c8a1c77a6418bf53a7f98ceea860fb0668c6eacb705345e9d5bb1b8d150dc9afc3dbab1cb0ac46d7af47c17ad5eb65de048a1966cb7378fb6609ab916ce454a4559750b26882e290d3049512ea02f1959550a320e6989ac9dfdaa4959dd7e44ace648a41fb5de8e8b934665c15e62b709bf65d009e8f846b64d320f858143fd20faddd73631958569b26cee0d4e4ddb9060b759f6f6bf6e90163d7632bbf24d8afd4bcba524df9937de058c5fa070177bf6f320d8fce79cba1)
(br 104
(pk 8 28 0x46a282e0b98dc5179be1dfbe35a3516e9236eaf9522fc68deea54e0858dad489ab0767737d3ae0adcae9a0b5d8bd28291b9c0e2df78cc5b9ac778a2c978bf340e2ee94d9a8f83b7baf9a96d8303aeb3c93bca5d675ba82964c6def91b49d25f2bbea90f73172eceb5e334693628af459c14a46e7235a82c1f07237bcc81626fe4fd11335a9a24982dc62988df5b16fc62f2b1d5ac578765977aa40ee0ac4ae29da83f6e88ecee43656f8a4935fa497e29712e371b282eb2bdd90b9be89f312b0b7d771a4e188297dd677178b6645bf19d42e2fb7052565b434358b78302a6cee6e92ffb92768988a7a1a9aabc6881d195046bf1bac5ec338209039635237d342b291dd578bc656405dd039be1495bec2c8faba1)
(pk 8 31 0xb7c4cd6eea89119a81c3ebb2eda2ce6f9d52975994d3bc4ff548555c0eb163c16f32c8a2f7cd40b689919929497e56ab7ea5ce411dd1535365270bb38c8a4e4d6972c95d5207422f1d8519b45334bacd7a5dea458ccaa6cd42fda2fd5554779a695d363e2e353b3f429e16ba571b5a245e2d76022905ced2e9a94463169d68b9316baf3423a9a2eb391b5ae2d55798ad58bd2533704a09f66d178b8cda2a3808eca628a5c52eb392b03f1a0fde09a2f756fc5fa6d3ec55d446f315aac327a6ac7964e476bb8a0bae90c9)))
(br 103
(br 135
(pk 4 6 0x74c69d70d4b94c45f8e23)
(br 129
(pk 7 35 0x2b3796a245175804eebbe38e7d976f5a78da83698caef1f965a7549ca6d1a49190c9fbc71be28f2947d979eeae6619ea2d3d3f4cc95e69b17a3429d5de3d5b174ccb875bdcd169e8b35d6ea5cb65954a6c5e4633e91e70d)
(br 170
(pk 3 3 0xc62e1f4d)
(br 99
(pk 7 27 0x3c71471663392f98e94f36bdf7999997582a530c015f5312fb8be5432667d8a2eb61ae505391ccdad32f0ffa40fd299318af512dd0d932eb0551ca6e93fc0a17bb1a37cac9b5623)
(br 151
(pk 9 32 0x379b4aed384cc17283c5ec586e0dc3eead763c667e28e957cb65df35baa45946d9a2e590c36b19c574a6ac5d6359622e6bb2c16f7df62d8d1ace38eb07b35b3dd4f8e47d1a46b5d5cb12d257baa51a158c1dcbaf1c73835b92b32825774b1c248a1968da50bfe3bf7d5e61f06a7171c77494d77e466631279aeb4a66379b23d4bb1e7f9e777c72fbdf20c69e497ca7aa45eaa27ffed62fb093e3bf62eaa253d77e431b5c490bf8eaa2cb589f82de61f04ee906ae16f17f28f3f1c288b34d25b0e629c71682cb6f7c151ab25374ce97aa902fe38ccfcf1faaa43f0a18f4a518c35381254b0dd61fab8b63471cb28ad42e35497de6aa8ba8eed20a971e935ae61b943e04fd9521707a68d3c54472f906458de2b77d2757358282eeb7d87e75b56b809532a7a41714f4515a9ea04ead8aaf35d4151b1d577d9d1c574555eeb7469b3457554952ea5f1728cc5b54a1a288e51e6a5020a8cea55cff19a51fb4d689fe2e72258a345e3db8942fe61f0fc2c174d7281274ed23cc637a4fa8e2502d651c5406ec979)
(pk 7 21 0x1d68a352aa6bc37dd8b158f1e2cbdd9a2a4970d6629e15e67eaa64e06fc36eb68731fad8f2b2447269cc5c79ea269ccbc0b894575386829b4b6bd11810db86b4e1737c5e2b29ba57a8aea931a63def88d6e79751782d472db18dafd3c80aacb6f1c7e5374adc5e29e73751f))))))
(br 111
(pk 8 27 0x210ba5c1eeb1d7a6cc95fb7496c5f4df5871521cc9154f0be91c5492d13121a537cbda2f2507fccd3258bec10dc21f301299e7373a0bfede409c38c8517f382d4a3b431570c789262a975f1273a1ba0c4387cc946d3152151cfc7943fee689b1662c38cd0ee915327068e5c73f19adb390e2aa3a50657fa84dbad5f0f09286210b8cde4a643cd90fd45494b4141f76a8ecfd719f50996405e36bd3ab172b4e1cc10a8b82e5e971fa8e4aeb7121ff6335b10853f734ac4541bfd86937)
(pk 8 30 0x974381fc39e45b1a20abe720b4d816c1164c7a85791e4bac2cc99a1480bd4fca8620e268fbaacdc0690d0575bc62f2b0f2bec79b4e73b1a12507958b658c49b44d3c9f0c6cca8552b16938f2ce85c439b11f1e7a83ecebf10f512c83555e6f6bf67e5430231a6bad77d24d745873218cae41bcc923e5307fa93565092bf6399ae03fa368ac331a22d2b1a25a456e4f4b5dbc85668af856c649cfc68ada135fab0d25490f2738b5618da635e68b190ee45656bd69bcc461f28daf62c377be689e4bfaa681c9b2508f31494322b2a1e40e87384995e1ccd35a71faf52464945c79d8b21e28f20e672a6d5a369a22615e0c79fd8cd9c7f07b5e9b098caeabd25159b4a31fbf5ae022e4da5d37))))))))
(br 119
(br 109
(br 58
(br 131
(pk 9 27 0x558a93552138ab1f3dfcfdc54709a25d624d67522139691515d59758e755bc68befd22d74045c67e0e80efb87e832ee9cb73534466e5920cb48aa27825fc2c3f76eeb6655b5127c88d635d688e13aee734467e65588a4f826c73466c673a344c7d38d68360844ebce9d2dd7cc7e95a337b84e728d55825a882a7ef6468f95ff5964eb0a675f0ffd2b733afcd4273dcd3a2b2dd1ac6cd1ab0169c5b74ce1667419d51abbb67b1b8165bd5baa5cd10122c66b49647faa0df358ff39abd66366a0dfa7cd4d63cdc372fe73af8da6c14c1890bf9c4f562fc68d4e5ecb72b04e6b63a75b2073d6371947e679cb5a645a6c357acc10251b561ff8f122f9be7223bbe137e624d16a2d455adc23963b4e2af547e8d31ca8e4ac670919ad29d38e06e7dc687eb4846dc5a4c138e721fdd49c460dd063937c2e49522d2371610569dd4e40b63bcdd2617997da6dbce2d1399)
(br 135
(pk 3 2 0x1cdd4a11f5)
(br 151
(br 159
(pk 8 25 0x1d64b6675e70b37ce46661b9fd95239bedb5f19a479d0fc4b728280b3fb85bee2589c9d8d19a298eb4da734ecdc2363672e11c9dc24bbf6c59e96a771f7231e9fec5b4e41b4d8562bf390fc2c12d445a4a809f23f096b8e5b4fc8e0aeb5be270078b8da502c7a3708dca91d6204b880ae38a1971fe5da4376a2d2c47bf47bb616ebe3668262e3b31a426cec2d73917cabab4c3f1ee7f352927ed212c7fd64eed9f3713a34064f83dbb491a455d5a64adbe9)
(br 153
(pk 8 30 0xfd9a2494fd856aaf22571df28ae37ee3dc8e9dc98d6c1126fb2aff238cca8c313bb2364664b12ceafba89d3f45699af484dbecb3a5f1533304fbbf2fece4ac26984c7f250a055f04fba8ccafec3355e5f179f896e4c0a7358983e3adcf7022dfd3a80bf66b12c6e1f8b57eb13965e7455d5fab70dc0427418d75fc5abfd4f1388e66adc37db3dc6ca2b163bb89a241a41ad4eed2bec34445b859dd4c3d22fe7eeaf18abf5a84eae1f8ae39afb0bc70e61375250a3957fdc6bf49ee258dced3c4e2276da3a111c7dc4512f1cfdfaa96d88c73756738c54f28b213171fb85f3)
(pk 8 33 0x22d6568593f896dc53ed6e394a891cd46d23f8a8a7986a74c1e578ece297f0b0ff16639867fad09c44c5f7eb1e366b75f3dc15a93f920d257882b37f49a892f0ae98c351314be5a2a6382d9827c2730c678b3aea513eed2b73fc7f5a9cf524fb7e8bc516991822e758b2fb6e2a530d0a7b8124e117f38138fc9ab49a462256e1a39b4c5e1a4ac52ef88d64d7cf7ced3cfb6105d38cc57a8f72a0ae2c3d23f5a9d7ee92d33ddda39894a93af7a915f0d17adc1d64b8949f72bb49161a9d1797c375bb301277087717a77a454b34d15098bdfa021bb4e63addaf12fb851af511efd3375ce3f4566a4baadf8c6823fdf4eea3fcab9)))
(br 153
(pk 9 28 0x1ee7b9a2897b25e757f5ae238c090086ad5a90a709cab2897b0f752ce653098e8951c047f609d3c49d924d6a98e578a4538dd5ae7c984d415d2d37eced58547a28b3a6dd273737c737c2d50ac48c146d25a6e2cc3f8fc23c2ea922a04b4c16e88693a5415a73a591d54335fbb4cfc9d22a86f1ced23b0eb8dbf6d3ab87e9da7c1fb0cd69dd0880b896b041823fcd55ec357ed76769ba8abc704803ee8975055ecfc1d04b1cdae7188eae89c6a5bc10d7deac4c35fb4896119f2d5362aa7d56e244a99d3b4a0e1227708a916d3ba8f5c158bf43f02ab3df89c70f79a3dcbbab5c275d70404831b825854e8d53a5a73719457dd239ac0a5ee57c8b4d66fcc2bd54ab660204be451e290688aedf31eefcd7ee1fe2387e276c8455638fb6332d03f1179cecbb6d565e3308ce9a7eee3634fdeae6ae383de16ba8e3ded2890f19cea457be5362d9d6a7995d8e2a5da58b7482e133e2fd7504c22daee36d38af39056dcd31dfb74139ae04a9055d2a945771b7)
(pk 9 35 0x6a87d86fd604837f76a2d3424b499dbf35d71ee4715af748ac15aa15b31bfda4a9258df6a7237c4ca3a56a27ed931a8cf0bf4d16a2d5395932885f399d645d25717fe50a23d13336a39ce5a59470cab6345c73994f0dcd6f749c4b3ad6bb48511346b8c9f6b8df128d78a67344b9da6290e6461b94fd3dd179c4d7ab0f5fad91eebae2528496911adca846a519bb9426d561394569bf66ce8549aa4b9fa539894adae1b9efa884efd12c697fc2e9393c715a62915458083f96d1c9a2967bfb5149cae6c8a213a2454e5aa7b46aac05fac70d4656a8aadc8b45bf99f53399d368a6637c7f9f8d2cebf9f6f1c1735faa91d7aa5f399a8aaa1fa2c9b8416d5d41cf57899fa5ae55b91aa5491f58957cc16a29d097eee515afe1b896aaea72e909ee8bad76775638d4094f8d260955bc9)))))
(br 94
(br 126
(br 131
(pk 6 14 0x1e6b4ce0e5f1af6c3cb49c9aba4f982aadd75e75d2cb4cb48eff61300e5b9d4c7983db8535a072249fea36476542a152d27e3b5bc9)
(pk 9 28 0x2345bcd0929e9263ac5addca288a82968bce5859ba9841c679c3fe2b3929cb51748d6ece1369c5eb53a986535e61f97b9b509735297b9a6b648984b3819689fa249bb6192f554689aa27d9c547f69c46474e429e72eccba2f0d4fd9a8fc11340a1125a51911a126cafcfc25aabc104864a7c65691f155f36083f66336a8a574d755a79db8c3052e92b0cd305e6ce2f6d9ca98abcfc56aeec2991555579da474d612d6bf4056e6081c67e6ab38e1f93b34ae0770416498689ffed565d8ff1155661e83fa5096a4a27e5ad3bf584fd72534538b0afcff29926aa9284ce5a77e99ba051474b849a4b74613f5d336a612ca9aaf0fc094703a35322f44b55a75f9b2028afd07ed57708aec1a907e4a688514eef99178dd974fdafa2adcc105bcce3d651c66a4bbed21fb647ecff540ebf43f03242d67d49a74b55efd9b211bb3548c6ac10fc17cc3f3481d49ce49f2dab6b8bf4eae3bab39dae26099358d7ba1e12896497d8a9da7e72a3dda513eb112bfc1176edaaf0cac4a73046bb586408affa5dea5d5ae2ab3b))
(br 105
(pk 7 24 0x6cd1d1fd6b7110372deb6636512c1ce597ecb5e79c7e2a07424b4e101bc9fcebe1be073923f3918cfd5d6234d153544878ad09370a974b6879f882b9cd922c463498da6985a9645e5f159a272a69d1d9ae4a8a92bb)
(pk 9 30 0xc2db355d0fcafed84749f553bcc3fa7d9e5cd6a3bf4c15bdd92f7f3b43f3b0fba8fb3e6e94c23f688bcd577c68c530f690f8e4c28f9d3f6331fb46a56e1fe70ed1868911b09ae4b677cdcecda9c0ad4fc1fe13f8b22f2a6b750fffab73f47c93e37bb321ae4419dd32b73551c8a9a4dbbce2b0ca5cbf09fb6c86433322b1492b3dd3517a9e0ecccfca867a86aa934e7e2f751d2d987e76350f32b21930e725182d432df096560f0fb7cdee92a26a4c25e25cfc3f3376356c96a71b9c977a70cf5d0cbb2dd6a724cc9a22b631ae0453f9c536a5dfd8a397b31df997465d42d68d40df4cd66a3b6a2bf82e5f54223ccccb48acce79b98eb7d3a1fb5ac99260f71ba5d922f49f6db556e1f7542712aa7e6c94fab8e4fece5d93e2f0d6dbbace84fd011ffecd3ae926fdbcd555ba741d34e5ba1675a3387ea9740f337f0c8fd553349618a670b5d2cc1365c53a6867f2b87ffb3446c810fcf46168c9f33760fdc57665aa571c4fd0866fedbea707046a78a7e1121ee264df0fe5c56edd4cec21f929a249a5e698202f3750fca83ee865c5d4777f152e2d7b4fd69d14a24b25f07827d8b17adce5d4c14235cacba17578cd37)))
(br 82
(br 135
(pk 5 11 0x12ae89645a5da761333a7dce9a3a6c2a45f5)
(br 131
(pk 8 22 0x198e967e2f4d7dcda72a4ebba5d0fb0453ea5d2fc741f3f91af6b480f13e03ec766d3356169cc87e49639c71f6372e86eeae9e23ab34d1c729aaa3272d3ba6dc03ac446cfd9ad0c9a3a19fa4b31b48bf52133adab6c3f74541be996467d20df08bdd48c3f554e4b40e418ca1f058bdd2c2748d634e3b4f3633d50b8ee92609f169ee35b669fa638e15938cdc0e6dea9c8a3ad0b01c6e04fd7f3ce153b)
(br 151
(br 176
(pk 8 24 0xc10785e3647f14f7bb93e455df12d2721508b6c98e8a92c55db062f22e76f9c566ef1986eb2c97d4c6183da869252cb4ca6ce6a28b0924ab062f62c7f6572d3cfb0beedb6d2c2ce9c5e0f3655b87e9432e987f8b1b49a1ebd272ef087e62ca32469eecdf22dc45e63a2b1d2edcb5114c0851fd9d069714d493673f0a89d24372507db9845ae63a30d2a516d9270aad62d27c66e38cc743e6394dc59d6f1a0b039cb307e5f158a9384e02fd6168636914461b53bbb69b39992b5e232d28af18fb3f69c045423256334e53d7ce56d8a2fd6f80e8a13b918e02f71f1c889a7bf62cf76f81c27eb168adfca865d917b84e8d1537c764b24b5e2d246d308cece5865a9cb41e36921d2ab146b0cbdd)
(pk 9 33 0x1d60bdfd944622d296adc37317d64f88b0ac9b372cdfb483fd7a4878922328d9305ed2c38d7d7f4919a98c61e337217a470ddee25953de4e29e7fad0383e139c4460e3f4683725909768461f7ba49d3090dc891abb631765e964f8d7335d03e4929768ebacc617e2c53d69767e498d74bc24903f847f7471cc68ad0c272d3b0936183d7e8923a72c1b94510ab18bd6edf3dc399be5aeb3c7749654ac8df2f39227a438f957f29853665df48f9a6e92e362c7f4b8e7da5fa5b849f19fb369e345b1407033a0892fc69f855166184f246fc50e6a6c5ba9c81d6ed909d91c13e93bac26512d0f0dd4fc6bf6455372645257291118b255d4044b848ae49309c1cdb23f0721df71c877eb63247bb19b0c2a15597b8ecc63483dd7d21686ed4473391a4ce29d655841e4abbbf6a1d2d7087fa65934a38ca646878d3c9f5d82c1cf73575b4b713a5d622e4d7b312b7cd3c530ddce3522c7723a6f94f62ce4c7469195a6922880aec268d04cab383dd70d))
(br 104
(pk 7 29 0x2d7b3f6a594551c4ace45ad227f4c4734d3b1c7377d8a84df73f156868c998e650b4feebacf7924930bdc6927a84b6087ddd7f92749d4474a487feed71531dd69f3dcedfa5d8fac56e1f8118e16db)
(br 153
(pk 9 31 0x34f1fdfa7ebf20d3a5cd26957514eba53e3dbdd68d3bf449e19a36922a2dd5ae09c5e1e4b0fdd5061d2daf987e2fbdb3a4b3a951c7191d4ea498eb11fd557986e0f027cbc770931266bfb98e329cdc8ebf5eed4e7fb2936238090624ff7360ee2f25b4fd2351ee7e4b44701749187e0a08a45ee9543554fda72888ced7656293a8eebee0209c7303f986efd81ffb86f0eb8da23a8e3a5e9c05d56906d91691b2b641fb612db6fd1ed8eeace2a6db304d5567588a81c65757e84efdbdea405742a83ed21f8937ec3f24fde6b881c9ab44b9fb65e6fd75011a9ae66c70ffa423b606e7351279b97c896b3af18ca4938cc3a75d3312413e7ef1bdd7471896e9602f3753981e552869c3b343f178aad4edb365e72e2f89c0e0f0119e75317c4b79b8bf511d7e076720c27111560936dc4dba9d298d97b010e67e11b3039ee1e11b71f)
(pk 8 26 0x8325b06f75df7487335668a70984d5166123237f43ecfdcaf722c4712726057f31dd5aed3670fca9cade4968ebc23f2d4e0efd785e326b0cc15f877da423d3846a651d2b5c3539f4935251a4a1cc25a52d69da613288a4c2473a24fa5dae4ba9b4c5275a51afa884e196351635c6b92c52d32558afcd5da7f4c3d4ce54046bb4e60927cabab1ee8f60ff3dfc1663a8e72ea93916355d648ac57e80b4da76c863c96169cba5139b9b28fe39917ab4dd253013dadc5e2a3e07))))))
(br 100
(pk 9 29 0x3f0fd99146afd62336398c569b064fcfdbb48fe1cdf672d51a255c4882a73b71ff1a156383375148f4dba56e0a3f98eed2d53d14c2ce3d5691adc45e11bb396aa2a8e3ece66a6355e53d6f768d4dfc8aba80c9fadfc69b222351e498e19fd2efcc2216948a0d46a97e48846b2a3dd89b7724d671ed28d0cb8c24c72d4fe60b970f473ce1cce3a1866e87f34bb66338d31d6e0e08d99549fe72eca692a4b381d1a7331d4701eddfad92e9acd94924de32c8aa5c6e177f43eb131c4672bb0b27f0e67efd5b838372a643985873e219970f0e3871c1e0e11b10dd2e6ca6d9efe0e6a3ba45e2aed27ebecf9b9f8163f03a39ac65c8915ec8bc5e61b9d6f90dd47365adaa7638b331eac399f275ae9d6d483610f24c4991e3f37decf1950d7082738fb5a4b207926bf159adaa2a7bea078e3bc69b848533a5e77cb4323d8b5ba74565a47edbe2ab71fea9eda724cd11b9c699c12596c96ee20b159a9ecb73505b4de647ba9c1d3a59722ebcc1cd937d57aa4932c8abab1c66ba4479dbb89fb07058546e29a3c7b72ba7ec5bfacfddf8a68d6b1a91921cc728f3adc536e8be72bb9c231b8736f991da123537)
(br 76
(br 178
(pk 8 32 0x63a32468d62c5169dd492ca25af4e83375284a659c47525d07298ba974e9b148ac5e08f3f26e9cc74cb4d6e1ee74db08a628d3996387a5d089955e6b3f61365e67b0dc52b7046e82d364ab5ee07159ee5a4781e29374ebf0cb1c3f48f551780f9d98337433ee6cb901c01a3fba93c9bdc50c090f8e638e8d36509743e6b80ec31446c262f4492ad2b7e210b323a638f7f3216fbf43f296544ff39251bf75c4321f93e5fe72a08ea162cdcc0e23712fe74515888bcb4bdeac35710587d1297016b8e398694ff753e6ca4ed31594d157e63a6c374d07f25be2172aa8bc540faa013743539a6a25470dcd93dbf5aeaa87de65d7f808ab8845243ef3156387ec356986ad36422f3b3dd37)
(br 214
(pk 9 32 0x1dae8e25aa3b5ce512d30f8ec927245dfcd97e80cd468e6558fe84426bf326e268d9bb2d609a9aa847e4510b16d7387f3b35cc79a0b1f8ec3fb3dfc9a61e2c9b54e2694515d2d24045a8452ead30dc0f743f916e88649588f971690c6884d7398f771593bb1cd9cbb22c71baed3a29cb4c522303b56e9b28d15a52ea6ec3654e0883653cdf1784babeaa90b0d5488da79d2748b8a35612de365186919cca9de628809a87e8552d3b0dd46f9868a4a7b356169d523b8d2c5ac9e711bb8caf046bb39213503cd0f8fc9344a2bcd52d3badfcc92514abcebbb70c2648bcd568d2569dd484d49b8323734e91019a8d159372ad0ca9c39d5118af2526eead3baeec9a4736753229ee8abfcd1cccedf29bab0d4d9c537364765e11e1f926e376348cdc524bea8fec23a1d1d9ca8f340f9f8ecbcead3b083a5d8d935c7a713f9abf25fb20b79fb9ee560df39220b9ae2b26f329e53ce5db3d5823ba9d62c71dd536c2d369daa3f671da12ec42b498e0e14453931a11a6e398242f2dd56231c63f8bc52c5aa449dd9ee48e44372d6a7bf1b46b93114cf19ad38d7547bdd8e3011cd1a23d330f526959371aa4a159)
(br 190
(pk 8 35 0x452d2f191146756e29119c747f3955a36680b1629af8e51708be731ae718899ac28d01145c98e33317f172453eb832d58e176cd7cd7548a1b871afe988abb69a4cd62dc9b55d71c77f2ec2f996633f186e6a2bca8cc5d916aebb545f2b521a42ad5611c6e36459bebe5e15264c329e9a6c97d847191d1fd2ee272eb8098ec5dd81d1a33d51be55a65a4370a2aa2acd7f491c6a9ea0dcac9b927cdf2987eca09f345565a6e632829539119a98e0714e75a76a8ca10d70ac5531782998f643ee3f96887a9b28ca30c7e719d5482b0993b)
(pk 8 28 0x111dc868d2537162ca7ae86415126ac5b39c9375d9a42452b1ae05322f4daac733b365869743faaa2536e375266188cf7d387e6ddb6f02d48474c05cd54828fefe7209f526ca974e4765602c8a12eeac9725f8909b21f05bcd4c2ae2c594f2f109aebb60dec977869773829420e37e34ba351fd75d455b798776c58a22f6721398365228960d71d15eba4adb480d17e6ca7b9329baec589b423b49452988d758358b4d38ac98d7ba42be4d034ee2ad740e7726ad199cdee028d2160e74c5f9934be9d24cab66bf817dde63b3fc9b7495718432453e4e64cbb4ebcc66d7298ecbc35eef0ddc62980857aa6fe3))))
(br 178
(pk 9 25 0x8d7483c737e844223bf7331adfa3b8a3edfa3e64fdd50f7eee22a1fbf9a70b3dc322d03b8412d682efe923fdcba402cb68e7db5ce6712d638a9471f1fe931a49f0ecf4166ad4547153fe4e4406e8a3ad25fd68b5af7e5fcf7023f99a4b88e663838e2441dfb82cd907dfcc7560fe4a8a3b7bb8999915b540e8967bb3d5d542d71677edd3b26a9b6167710702dd9928d1d8a8d60fab4214308bb4d2c762de395da073095bc673730c737c583e444b1509fb98b21c59c740691d6da5d24ad51087bb4430e8a712cd2ccc54c305099cca7e60d7faaa99b3b184ce2b45be65f81eff79b16d59d05984260b79d595541a07f646b55b5c5541cb483455d9bf81ebe3513417740e5a6536ce79c693598ab638cb551ad70af4913b97f55857e65fdacf34a6caaf147630f2afbf3dc47b2271998c5537)
(br 190
(pk 8 30 0xcc6a7ae915b4d470fbd8aac40e799947f331187bbb1579d59fe0bf724db976a649e235fa9e683764538d3087f0f3307ace282c0f05cd115aa6e9c3f838b4a2c6bf4665f44ba4a82bef24339a7b8f82f8990f7eef324c3ff262b020be6628281735a7750cb5c05aa5feacec669b85674917c97d3a6f8f337e3427159aaaf08cdc95646390705318b4cd199b2930cbee32d3bb20b6aa1)
(br 72
(pk 9 29 0x2eb1db8d17dded6e499efc47b435fa7b8afcd62197f8ed31ad371810121f3fc466fe4f1d0c37405360ff9bf3c61afb88fcb8e73718447d085bca85dcd6774a6c7b0ff9158a8c7689c6fcce5a86ac9b97e14fccfd1f3fc02ab219a2b4dfc8d738387bceb88257584d61343a22c23a3df71dae8a3357e0769dd5fa027cc63a1f93e4d623050ed0910f9bb3d937dc6b45d98fb8c08092adcc9930c8678ba4560f4db3fcaaf3644524f9ffe45bc56bbee08d5a13dc5bca926318126e3d2cc71fc5cc6131d920a3f9938dda286528ffce0e210a99a0f03987f3b8c54260a2b5ae4e906b917b9ed241f3b039ef566743f278ecd78c6414e6013e3a86749681d06371865acb4ae69b6dec1a1d55e35c4fc6491fe5a1f32eae972975a80e05365dcff23a9c1d090603f99371fa42ea55e543bbb2b8b0ee343abf1d39c94d53a8a3b49f972b6f09d58abc84059fe50692677)
(br 214
(pk 9 26 0x23ee68777fa678bb2ea3de75fb5cf77697f819e945c202ea3ed31ef763fcd9b20f48b5158ed2adec9d026cb6f15a8e1f0f1ec9bc5d924d1536cefd589eeb47b0f3fcd9bf86739225a6acf63238e0f76493420f41c2c35d7f2235e4ed3927a808c9d8425fc851a478e7b8c6416211f1c724fa8ece3d299abab5ca7cd7d0c6bc9c886fc92b07c8e1af7607064d13b7718a3cd159aa6c6923eefd1b8f38ca11eef68a76c910685864ed8c49c8bf49307861dc645fe7118dfe88d276a9c86b752239a8e23b1a5a91c5f28e11ce76b809ee16185ae3fa34564416fd016a1117f0b298fed37ebb249b383e54e86e85ae2442723d5783e0e5d2b2fc084634ba5d6a730e39742d088f3b419751a9b81e2167558fe7278b6ab9494c70fa2975aebb3983ff26c5c8e61bf00d3b8abd0cd9a58ec350ff7f301e84288eee97fc26b8e74c0f08fbe703f76af3aa533c5339e61f7667358d0d5eec3e66442bac2ab468c9fe91f6f20ca3ac416639ee7a42073fcbbbf29f13a36693702c3d08dd46a481c16bf9a42ab399e63522b26ea3b9c738ac07111dd0a34f6a609)
(pk 9 36 0xa1589c160ff75c73dd09ee5bd7ece79a0c427321d3b94c22d349b9c74841ecfef360572b187f20da85d2890ac99a82934eedc74fb5ccdccae6092d24d8b5539121d159284c86b6ff70790e86fae91d5dae316f69cb2cd317527b95b6f10ecd9931b8d0928c9262354b168d3b9370b78afccb8edc6fd0f019d3dc56034776e3a8629c0595f640f108442b2de9df704b6f1de1226827930ed129582b16ea45060afcc83757e9684c0473543764d1abcabca7ca7df64dd8b14e49aa9c8bb251c1607f64767ffbbf404b654e014304d1e69cbf46484545629dd91cc8a990ee701ff703b1d62f326e42138ee5aaa7016720e6c2fec339ba12bb186b8c8b069b4e8a762c77726be4d7b90b38a8b8c29c741e07af94c64227b1f55e35ea45a8d1cd52bf9ae330911a65fe02154dc276b26968cd47077dc6d7226e33df65363b33a116db81c2a9b94735adc7c58b58126cbf57887f422161fed66b9373b56efd0f8d69d4d39fe3a2de0b0f15b1f8c17c1ed60b631fc538e6696f30736e35c64e8ff5f26e2a72fe3a4a2bd831cc71d8b425d4e53ea66b8ac5313f18a65bc898506971d26212f81e9a5beee2b71fdc98a7058e61329a6c5649cc99b8efe47))))))))))
(br 127
(br 105
(br 131
(pk 7 21 0x672f076df9d6035ae0e731b16b50b03eecbb9d2ec7c172b1a89c0b1be6fc3b123294f26a9a9cde4485ce3443e13cdcd1ddd709bc72ca74be1887ea8189684f3739a40bd614f1b2ec47a46ae771b2a2b6980b7ec0b295adb1db57205d8e536dba45ef1cb4bac56a91bda60307306eaf1dd6f705c297)
(pk 9 32 0x158a7dc7689308edb285c97136dbc71ec53dc8c3b721d968ffacf73287baeef1c623b75b7cd964ea8e5174c73c45a28b55bcd778761d9a50e8edcae37ee78c76d45bc139942b2bce3d63511fc20fdfc90ed6b4f178e2f6eb61450322cd9265cd3b73dc8ca83f8fc764518a48b88dde72e27dadde3a8f35ae4ba98285424bdcd6986eb169e977584feef32996adc162f6d8783fd209c1ec1674173f9d2c5463340907ba7deec2a1737831778de3e35c062b1be3da3c0e6366a0bdda5dab15de4d8782ebb2a0b91bace40bb5e5406f911b8da8e09e5c0f24188b85ba7dc220bad34fa39154dd2456a3fc611ca8b8f8bc6535ce4ec920bb4f14a75d748ee36a38f4a6e98aeb5fb542a4672357deec177b489a782e52f35dc8b3edaa534d8ec0cbf2f769762a15b6c71c952d5af5b94cf65a4652d05178c7bb35c166bc5c230bc505cdee2c3d4f3309821113aee59492ed5545cfdcf76390d1da6231faed3cfb5b85bc7f611e0b3fd6a23b4f07b8812fda8e927e3b76c5be39c473ee6b9aa49ef627ba489c14bdb1ce3d71dc37e1bf2ee74bad361198fba69eed46cb90fce30f68e3de11edfbeb8b53ad611e88c7fa95bb6de3aee2e7))
(br 100
(pk 5 23 0xc2231bc62fd3d9ac162f07a177e82c8c55f87c85af01191fb39260f14add7607)
(br 94
(pk 6 30 0x1907637993f9af3611891e2bfd83d5797762769e8aafc04d6bb9c8a416b72b90b8b1e1f2d49)
(br 107
(pk 8 26 0xc574f6bb17b3be6eef1f915743335a76abbcfdb1c0ef9b8b463b0d6b76ea2fe77b758c456c237d8537545dad7edd268c5141c5bdfee18e3f1699fdd1dae064c711baea9b158bda76bbec2c863151237b08b73977aad79effa4186ea38f645ae2377ac5da0b6ee681035facd568ada6b16bdfb7515d45ed5038085883038c45e3f3d8789abbfb046d53536c7228dd523f1756b5ea9ce3f6c13518fe8d7d55899fbc6b859de1e33b5df645138081cfe4515ae9519c0b8a2a74b31def740b3f9ec041f2eb7017554bee97b906fd8a6fbab558e1b9e644a317808fcc2d73b)
(br 99
(pk 5 16 0xc29aae1b9fea38ec4e6bbda02fdbdc5416ce97)
(pk 9 33 0x31f3fc5e3f3a85cb12683cc414f9608d74c6b2fdd58fe653bb0f70737d1e157df9897eecd9ba08e6c7334a6173d81807bb7f872eb97d8e5401c07bf6395c4b35982eb9880fc994cff1fad51c177c4fe176c7171907418fcb5f631e72c7f68e2e5d7ce7b9d85db3a0cfe0700c0e49aec8c265abb8f367365aa0a0f75a4f9684d57b4cf6e5857724dd754369e2b423bb7176e49301d7fae977cc763f222118ac40554eabce2d620df615188e41e46ea078f9a85df206c59654728c93755d9ac657454be133575aee845302c717e01e2b1039a98b825f5ddfa2257f705caea39a27fb3bda22bb9f8e2310cb44e385aa31daa27c5f7107ddbab383e7ff73fdec717dbf484a349f09bac7e227601cc4a6d33de6fce492404b576371380363fec299763ec781c1f1dab90d18f15d066b1d883e4c4e5d75bb441a9ba41f63dd6072b48e0bd542b499eec7bd98807fac705d34c8315ac7b0ddc3fe7027304931bc458e09c7d9cf691d76ff006763100cff7987d7649b1c5b9c7fce8c86e91edc312d5bfb4183c98f735d5bfb1fc500626917ed6b1eaeabc0e8833da3d3a0f74a47799caaa347dc9303cb89b142c23d8ed7))))))
(br 121
(br 102
(br 52
(br 73
(pk 7 18 0x3596ae8c605ed63c31e204ae8faa1812f6b1e02e21498d5eec9266546ee22130d3d077e226c9ec05d4ef130ff761feee47b4318bfc031955e1f764d631759d88331bbc77269bd8b78cd41eea7b4dbac26ae028acd48682554e1598a6dd657f3)
(pk 9 30 0x5ed1dac5e67dcd747bb1f555e49906543b10ff31b58b9e20c3f71a4775f715d672982850e69aa138f38aafbf383e65d22c04a67c90a48b98b79862bdc6c17a885a9562a2e566224d6fe35dc3b7b4896258f992514cced8f49dd908a4c83097ee09fb412753dc05365058c0909bcc7f3836e79f8ded298ec5f23b8c7ff58a86b52751d56b17992618df9aaeee4c7f110244a9fe557aeee25a6b16988633618a82dc6027605dd46bf29b45332577906ecb896809d9adb8c93f1807da7980f5893a177aaf4903812f18fe22bbb1c499d2527cc40392cc87c842e697ee6cac4eb3faec6ca4e5358810a1a4cbbe4ce0dfbb22231bad8b72668adc440e6cbb2b11fd544dcc935fb30be17452529b160ad6286ce1314e9ae4c5602505d911f18ce18c5497657fc10baedfe49c127b88f9aee543017c8febb813c5ed1dbd85d44fb160293e3b01cd757f9283d36eb188688d3ca023b46a4e073daf6258637f9cb0d12227cd11f49c4b0103b1e8d1b498813ee1fe3fc9ac43149bbc18e69fe0f58e0efc2ee1f1896d3836debf07afbbd8b2b9a124a499aa6d06f357))
(br 80
(pk 6 18 0xecfb21164960919159ec7a0f4fefb63c71eaf133936b0ad995cc40f38fd456590b9a8ecf60193024acc78269625835382fbbc675cbd7711)
(br 70
(br 74
(pk 7 29 0x1a293e7c83ad3c7f3a8faadd6af43ae80c65a190b4f0afeca4eb5b8ceb50c022bda7a1a157948ffd55632c5b0fdc6a1333299a4a87833de6b8207589f60b1e0cde2ea0381419efd61d43e92e3eec790ac4d9025da6af6e34d60dd6e098cfb8910d7b2bb93)
(pk 9 31 0xe43ab493f65ed55ee2ce0f1088c3eb8e2b3aa2f1e22c28c9364d95a4e0a365413fdda43ee2f1d0af05c1bee3a81f9b455d496df8f7b4b3eeab299285fe4335f057dd9b3b4ed3cff558ed6e33d495161d3dc5dc4777cb822bc12b10035790af652bfba4c1711626c58d27040da807e098f05404ddb1ee2ae831a45663eaf2a192d7cd4575a0394315e01d060a5349027158d53825ad63ee3cd157a4ca081d1c7558ec86ac40e5a02d60e380fbaa19c15045aae2bc06b066b848e0ad1ebb487bd9469b27f9068088dea026ca1a93adcb70157171d695c7c0958b1810b58966a505c12bb71ad3658c0e851976534f8966b05498e71e20f5155e13e4c16c4b1fee5d8709821b13eeb75c703abe707e5c4aa7e4cc78135ac7ac21d75a6c5636922c3ebeb8e6a4571075f2158114324b1fb84b9383e02071960d23d097caec02be66b13fcb5c476f6aaf6b26f26f62b8d9070101d589b283013b79c4eca0950cd9abc26fb1a87c05c13ecf7d7))
(pk 8 37 0x2fa2b39294df22b4194f8124a8903ae08ece2d15f1f5f83cbbef710187fa3a4e0fc6a5d5d62832e95be40f347fbda2612ded5a0caaf8f07dec0fabfb85f7babee32fc76345066aef3ed8f7c8a18add7714342242eac7adeac7d9067b7dd413b9ae382297079281d2d7790d705c5fe5040e47afdd6d458f559ef931c5f6b721aa71fe41941078ec50c3e5f3eeee46a299b4f1fd62bbbbd6ee4ca0b182241846dcf73798d2f35d73d8fe9b6de29c949a4344d263fc53bf023ecf757bb26b))))
(br 111
(br 151
(pk 9 36 0x305efdc5175a74ff20ded1788addb6fdbcda70fae96ba47aef7e8b5b78a5fa3491506ce2f1899c3c07ba1f77bcd5c9aeb2d2d2f37c8fe1f22d3a6f01d25f653268936704fac98eee98a3f83f94cee90aa91ca2d295939d1bc3e53de631548af05b4abcea1d448f5de71d0fb4e379de77eb7498eaefb399df69284be4a60ad41a5cd0f8e657359329ee51947ad3ce827d8b07ba50931d1a4be0aef178e35df4394ceb37ac86365724d25746f759edfb1177cde22d08cd2f951af5083712d2126207fcbbd28af9c8a8db9434ae387ddfee1dd649a6f0139d296bd522bcc31898ebe577dca37b50d66bec9254d7f51727454afa49aa68ba242d8aa95b97dc129bdd9d2577cc6e8e45ea714a0391fb67522cb57729f987775915169a533ede60a0f3445eea2898ea48f846fadd0fb22317645efd9edee7a02995d6688bd6ee21f452f9515d77fbc15e27dbbcd13da1235ea4b5c99dadb0c7ccdb6336fdb57b3)
(pk 8 33 0x2bdd4974bcc13e5a896ababf4ded7809d66dfb24edadc14a63e7b00b4ed4eb529381c6519a52e948a9c43e6a0f9831bdaadb9b1cd99c7e4336fa6c96685f9b0f8af4eb95f276b6f1cd8b2c9d43c6bcd19a56bceb276a948cc663e541f14dd3e4ac28fb8b8520712b50335e62d9a68ca939ec176bbaca6e92f249a952cdd4f62f6a92bde8ece6a20b86b9a58dbcd3654331b57e09371218d95f830ea90be2e6f08bcc541763663ea2b8c2388f6ba249607556b71ea1c8bf6e2f64d2ca749d0331e9e3aafa75f253448ac547c39d1c268bab8de2b44b5065175483f3a3798cd54779c90d40c1a582f623e8e87f71c12bcd7984c5e54951e87daa6637f58ae7bd1da7e7152064ad3d0fb6128a4a36d81877ea92379ab3dd3396f4c5))
(br 105
(pk 9 33 0xd90b9ecbdd4fb54b165f1585cb7667cb7302ccd82212e67b33988cfa4a66d8bfac14a12a754b7e1b65ece74ced47db5c2f6bcc177bf62aaa818a3baa1018fe74b55e939ec0ebb9ae31254e9bfc110ac8b4a12156631bb1c177df967dc02a69cbe5f6d4669b3535a8fd4166b85488ecc5c2a06eb198a95928728456c5aa53a53759280c662e5e1db5562d4735da18ac6a066f92f0403ae454df019bc9a662f5d8522ee93dfbad17e620582e1dd0aed694df601a8231e52df0a59803dc691fc644f58035bc13cc1279ed8ed2f0066894fb8425e1795262160a7db3fb542fbb35d2f4716ac87822cd47195d62f2543a69d45cd73b493a8a4112accd1159aff90a9181cef727bea8de38e1bcbbead73a9aa2e7615704d7999f231abc2953c2ea3f5420397bac9b871f051cece3811ced02486b4f597b45e60bf47a38d36350691d955a3cde09d65e1dcd87671afc2e0637aa41d8ee2e03ea4dc3aec1718aaa591ccdf6aa5cd53a727b1519456e91add94dd69acc03ce00e2e2acd7763d252e728701edc5)
(br 107
(pk 8 29 0xc63bba5decfaa74f69a16c51cc6f7bba8b6c45a933d916fcf30b549eedf04b670ed502fbc5c54fb9eeecd79e6171d9d56c56754a5c16067c87877ba3505ad70bbbcee9b2305a5c2d5d68badd46f37d0eef1166cefb07317150ee1d7e17ddbf41fb67bfdbac5577d52232551d11d27c831bd62b7331affa2fad1da24fb0b59be426eb7483c76bb28c6f152558a2a5d27677bdd175f622f72ca285c0f05ebe603dd6e9740dd2161fe769d3ec7db31bdd22a0f059c73a999645b12b1166ed756efd3ec1607a299aea0c2d4ace37adccd76fdbcdfabb553dd2641a620e662ee9107aed6efd1ff6c2e819a85bdfbcc8166b81)
(br 58
(pk 0 0 0x0)
(br 87
(pk 0 0 0x0)
(br 101
(pk 5 16 0x36ff6b13ec850e3990d12cf6e0aaaa39caff1dc04f7f3)
(br 103
(pk 9 25 0x147178ae993aeeea264c0eb94f7147d71df249cbceb0e2b97ff624e2abb9938e43a8ffa0f8108b0de6455d64a6cb22f0b96d2c58f8fe2584b6b8d90bc9c6c94e6db4f740ffef825d6b05c1d24e2ad3bf5471bd52bac174893b5c176b122cb311fd493371492ea7d82aa5277ec381fea2ad3cd67d9062f2cbafcc88d3cf67db8daef8288ccc7d092472650bb82074db01d9a178a38c52aaa89660864afee51dfe044f727751ce2929f641e9e4d871dc0c3235e4fde3fc5542aff8a87573aeaf3430747f9fc42d63e583525a9e4e15c32572de8703c5c0eb19da6b726abcb8c574182e41958c7f21fdf601d8a0bb182f2700e1d62d3c878269e2300d7c5f4a397dba48abacc0332458707f7dddc0a0bb1a1d2caefd49aae133b988ff5550e5e220ed074e536e534b1589bdd4726cd662bb8bc71fcc228f896ec92712da1a8ed3df732826218b588f261157fd80ad)
(br 100
(pk 6 21 0x114868eeb5d3fc7293222a647bf589ac62ec83c3124cec9135838934dd0c1f05d5e1108b35f83dfaabcbc51c8ddcfd6e39392395249ba594f24792ec8c4fb686b149c86aeefd5701)
(br 52
(pk 8 23 0x620710813fd777ea8eef168594769fee02efcd7555ee6bcd74501aec6bdbbbc0398bb2328580e0b871aeaf2ef59a181605d45576f1a12af0580e0442fbf95a525b88a75ba55cf7ee01f79de8342c87aa87dc9c1c3fb599057939da0ae09f61644b719922b80ba8091ee09069dab539fff7331345fa2b8c64b5151c5af626989a27685afc3dab9102c6b81abc43aee86fb3f41c57ef1f)
(pk 9 25 0x64b42522cd49bb27bf5afdd248eed015dcbf10e646cc591c0527247e4e64c2c5ffba4bbd552c8b6ec33d234527ded6e2fedc4b7270e48ee9634b5f91011f2ec068a32b760d2728e93e938fed5211558aa465250182880c8dbcd2eff45bd224b44ce1cf702110f8cf7aeeb8caab9330c1ee575b6f74b069b5435f819311726a392693965d2eb76a1dd93b80b36944ba5ca05d1dc9aaa53fde554ff76465256967dac4d0ea474bfd3a5ecf75564e0fdb816041f05864cf7bb978e967640c03ef5db5555450d6ec7cef4a51dec8aa78ea16eb93845f61be482e01a3edc05ae05842ed1960c55c115867a182d6e30d5e680b76d48ed9396e06075a22ab8ae6883eb75a6afd34f3df06475c71f63ee47075538af474980ea39553fddc5dced05b9301a4354f80f9b05c1ad1dfa83e2121aaaad6b1555ad3d475f82d77024502e1c557623c0c5a0247ab88fec9069ac69e52d13d865141cb8fc1365d91181d54aedaa9aba2b4383a2ba527c71cae6fbaa8f5502c8738e34782286a380a49c1499ed763c75d6e9571f06f19875dcf6575d87bb8ed10170e036f8b68e5dc6c85c507da581d195410aed11c62ad3c0eaa52751dd921a891c701bff731)))))))))))
(br 97
(br 131
(br 129
(pk 8 33 0x775dc3d8f5491b6995c05aad388daf39c21bbaef1dd626c19bad392b2bb36bda6926ff98881c7e9888cf66fa6c2eeb2fa4e570c44c9335d72d117b45e27046d7b4f63c0eeb305272d31330d2262f2bdf9d4170f37eac11f533558a6aa1f26f8add723ad09d35258c2906324ae22ab138183155926fd9063bea161d6fdaf039ed2724ded318899bc627099f65749f48e48eb5777ec5f761f6dbfaaec06924991d63cbbc69edd7b678c7683c0fe09cafc055511927b0e380aee5a2778e572470b7ec139d98feb558f8f963559820ad337ded46bac3b1f5df48e41604e0ae948ed3cbee7a85d25fb4d3297)
(br 101
(pk 3 5 0x15da3b6f1d552d19)
(br 153
(pk 7 22 0x3f60f86227c3d4545129a6839be115eb5675ccbaf2af6c1bec621a279b29e750ac58138bfe51b6dbc75dc8ef5050f34f31cd31613994abe92ac4ce90559726a9cce8bb89dd737cfb752ee91f1e9d08ed94dd293ec5c936d561380964aee9073a86227324917c4e46c511c70dcb5fb179c8ca39316608d5ba53a0701c279b493319f3)
(pk 9 34 0x3498cc5b60770f65729b72bf62de3bc61104b94771690f054d85ec36679968b7fc9a794f57e963b6332d7d87de76f8bf49da7e7d51be297e8df5f19417f55a2fc9cea56eb69b095ab354c2554c3ec675a398bded75a74afe6cc377edb6d38d1b60a59f5195a6532c9bf56166991a2ae347717f5666f8476cabc799cde34fcefb99694ca4ce16519d48daa16d5ba8b80d1cc24d5dc4e22830e4558b09c562f44f8a7abadaa3e468ea72e365c6618d2eb8bcdf4eb55d6ceafa45a7209caa8ee0b8db0ba5d6d337daa533b0de3180f5aa978cca03a6372db19f598f1bcae16331970969ce5349c56591d81872b4c80417db55bf6f1de62b0594cb24195d1a0e27457bad35362b8d150aae37563c46721995bae5c65f4d7b44e0be544e61a758b3cd691d86e2251ce630b1e833cd2609f4f1cced69b97ef06e95546130e9bac770b8a635e31a5be09d8c2ef1b833b42675057cdd65f8d4db04fd9a79c8e7ea82019d8ed5731849952b9128e4980c2728d27cf6231d889cb7de3bf63a9dd540f189267b759cbf7b65dfa47cf3a900c2cb163c377ed556d926237e5f84e0e4d7481e27322da40c9))))
(br 103
(pk 7 30 0x3f6f37513a44655f0dd5502ff6b175c62cdd25369928ac2637d4600ee9d6ac5e38c552328ab4e69d6492708642fe67fa6e28644486b8253f27139c19700725f6096c16b87301ea80a65d29b0e228882c8f397492dddda5625a1721a1bbf687ab)
(br 89
(pk 7 31 0x8d3054703b7717827f6ad4e32060fbb47df69236e3893abd7e24cc492041fbb236c48d434751595fd8038a7326e0b35c18c6b6f1901aecaea97509ba45e6bbf60b8707c224dd47bb8e66bac48688d9d7e31c78837ecfdf59a2c349bc8e137311b8bb9126e6b82e5de3aaadb)
(br 82
(pk 8 34 0xf8eb141e9b30986470300ba9251907e717555690d2c90692a23aed272f169fd257e05d89fe4dc2dbbb3afd24ab5404eb543870047f2d608c950cc4cec324cee60c9a6dd65045e27229a20309c7cc2ce32aa5364abb728a88f1f05916320c0266986e524d77970384bf30c93721a310f8986efd8e601c8a646cc95dd060ffec41cb80f5f8775d8682e371fe5aa9224de347f91a665369d84c8bc418783f0e2d4980736aab558f0c8383ee44620d28641ed569b09cc4985bf404f3973cfa4455a02c7b5c9b866ee74c35a89ed8f4c9a1d84e96170791506611c7312bb648c2654c451f9b0cf4867a98c8d1cd264dc9a0e03d079d762369ebfdb)
(pk 9 28 0x1f63ecc8ab54562d0ffbb906134d90d79ddbac5e272ee55ad0318c03139a4f1dae75305d6b10dc8349da607493f52bce1c322aab4eb822f78e7a223b184ebf4eaee09c7c930cb5d8686ef3758bc09567300c933ce75d4378d24763c49a1c940586ba86e2f8d558e7b633bec469779b24d717968b22c9bcd11a62bc74d92afc13a6e707ce672061ce8e30a8e17bb8e77655e98b45629f1a4adb1a3c6c4639b0b0d390bf500dd46f3d2ed8c7323e2bc75563427110f91ebe2885ce0ad22d48bc148d0f67253dae4228d2a058c5b6b1254963298270587db60a4a0346f500d1b84036ba27cc376641745758730a295648e2dbba68d27207e120c0daa8b9ccf761d58ded5a2abb325df6c4d49aaccebf6122f30892d8f7695dc3e7307c64689ce4a1ca38c86e613392a49976969e62e776d5786369ddb4197755ae3b046d9f725d6ab1f0bc833cd262253749a439a6a1a07cc9892584a387128c85f5692171830ee912fa801ddc7741b4f2d51c5cdb8dd64346225a699635dacc0186e8776912cff1c73ed8f8d97)))))
(br 103
(br 129
(pk 8 36 0x3f1fcc9948b71b37e3a1eca51b944a8aa8842d1232bb4e58d5b0d3ffa9aee41693846a75acdd605aaae9758c8ac62abc04138cfbbc7558fe48c3d4643eab7bfecc3aa6a8ce987dcdbc761a6628b82d52d0511b7c7a0c4c1fbbad527f82c7eab6abac9033a5d6e8f73898986fec162209c3e8649ec0b3297598fd56bb85b48e7084f87fe366f9b98a760d3d8eeeb28da6b207992ef8eef2d3948e68051232945b2e0e398e986e2896a8acbe47ba46f754dc98a7511b546d24aeb37c7a2b334da5c5742037497849e94569993b415d5b7b0d1599a6c41a14473a47c3374620f01db)
(br 131
(pk 6 23 0xf83b918aaefaa40db6399bef31bc55d293971b8dd58bc8351cd94a60b6d95cf6eb1685c0cdf6633320bf7b4ed5)
(br 91
(pk 2 1 0x4eef)
(br 100
(pk 7 31 0x3511ac416049f6190ac9fd9adca0a534ea6c56c181d28c7317ba46b8ad50ecc9324b75532ef325c54c292612bd36e082cd492640cd6497da0c478d4ae9e19170d665da7ea2d1c88837faac3e31)
(pk 9 39 0xfc9516a4cd36eaae38e7515da2fd92a8e41a69bea969ce4570b23159ac3f1821ce4e0b4d75bc77ea8e20cfc8c68ddc8934bcebc4e21fb369c9ad456c2b21954ae8bb5cb432061f84b745488cd48da27e8ed31974c5168c906b4d3666e9d0c3fb13645a3327117de485aff25722de4cf71b823f72dec872819fa4b4dd23293aaafdaee72c350661e21f92b896910c92b89fe16f357971af1224b5c657287cff0983d16fd051e9f8dee93562c56d32575319c982f3617116819d22507bd63294c947f35b3555d21bdc9aba9fb4be16bb8ac57703af3019691388bb4e2f18bec11894378467e0fba11ad26f9cdae72313fdee1cc7d622882da708fa8d7171796f049a07dc4e635e5d27188ff7513e9b38b34491528bcb21705ea8fb13897bca39148a7f5ddaa110318c969e1396ac4513ec5e1cc5de673560d109c59f79232630378e575d02cddeae48c95c88ab93125192e46ef1782a6dd25a6a7b8b27bc4d58c9cab4a325c8c6f334dc505b4a48cacdee07d40ca0693a6def245c573995)))))
(br 95
(pk 6 27 0xcdd44b5115bf638e2f2bebd36379080c0e1d69afb8d28ceb323fb540433d27f88d86c9299a87f7246c53d80e16eabb1cc554771)
(br 105
(pk 8 35 0x662354b5ee45179ac4548b31889b207ba455af144c65e03351ef519c4f8e3a681dfa3c74276858fefd2e00622d548eea7ce16ea1749c62fd91ee9a39d6ec877b0d6ec47dfa53f603926984b47978a7b4637705f47752103bf5777ec7e8ad343c686a945514f6eb1bdd4160f0b9375dce62d278e7685aec346ffaba41a73b57110952ee5cbb39a2851e69c85cc62b76ce974f)
(pk 8 28 0x32172f15a602ce4a0f9b993f3ec9bcb91e4bc9c3362317e80baa0c97c7865ab4f3b49a07107a6d45d25375a29fe7b12efd21c89746e1ee1dfa7fb8e7fe145490b9b2abc735d153b50643cc98f48a479fee90705c0f52649d229d724d0ce91b9924b3873fc0fa7925a68a76a27c7ed46881e2380ebaf32bac441b3fe9ed7722cd4151174994c9a2381c5289f5890ef72e43c54a0c40f24099d0e84bb8cf58d126e93501a9b6728c8865ed528a69e329433e3bcc375d07a1c7344f9f8c465753b6ec111ad238aaafecaeced1892635e0d34ae6511d777e8d604d11eb1ec6007382323990b9aae926dc69a74e862e675c90718bc77eaec7a1ec518eaf2b8abf77e3a41e4a478e6075a65933c9c39d49d32403f378e0b6a9edbb9701217eb1e7688c44c74771))))))))
(br 121
(br 109
(br 131
(br 159
(pk 8 27 0xe4da3374904dd672df08a98a57a03f9b6cdb2aea75df2eb2b26b6f9460bf622533afda14533ac2f48392f73eb2369cd15eb82ef1e9b6447d3b8208e7b58b30f7a436fad8669c2ba4eb0b6a2a36de6fdb360d090502bd958870b01dcac98ae689a72f591fc856e960c5534af1342cf3eb43899a71acc6d3453b7964de2058adf293f55ace0ac27d6f7c5a250e93b95c997f239698e896138afdae2631aa16e263aaaa1d9c4b72bdc272f98d6c6b20d0733a82148add4a65b79a0c071f24cb2678e122deeb9262e6873cd09f9728ee038adca1f3195e7b89c678300e2bf324dc69f20c1219c39a27cb38384eabd83298ab6f3cc276b74baee30cfee16146a87758c60e2ad3c56ebb6554b2bdabf1fdb8c49edcd0f)
(pk 9 33 0x1c90e130b77f48eaa9a2bd3f6aa857b45b893db47337ed596dfb6bcd622162b34471998b75124c836dd88b6663fd5a715c608f96d5533924d8ae87344c6cbe5bb1939566647f783ad5b918ef57e575b7c8ac07dcf50b7d5bf3697779fc4d8adde224997e1c3e68a4e591491e0a5af65fc3e5a2b3320c1556db2c8fe0e1fc55b5eb7d4766d7ec5ebd1595cb243853389bbc0e6697d50525937d12973db4eb61f16cdf3683c8d94f2e379aa452d947226922b2a55956f9178abbd6cf6d39f39cafd2393289336bbee553ebd748edde5a662a1f0a454cc517488d7c560a89eb34eea0acea66da1d562a222b2d21f1d9694e69c107603fdfe4141830e8a5aae44eadd238fa95da7491c950adec65125c8394dd6197bda90e330396b6ca9ebd39377ae0846eb22c4c8336e6ba4a693ce80b7a665eb53584e79e7548e4cf6d246da59815e60588c532470999b94b26b0f11f3554af3ad47585e902f3839b61305b94c6bbe3282965125f114e98d87d092d23b2d87166e87749690fb548fa99))
(br 151
(br 161
(pk 6 17 0x2fa1d22cb6bfa35c17b97f1fc17f2634515caafbbfc8de24681e0fb65db5cef6677aecf477913ac4e7b24ed708e239ad14e50e071451ad3dd)
(pk 9 26 0x1987d62f969c2711ef6bfbf5520f35ef695dee7b07baafea958ad023b1426c305ad151cc1e459e81382dd54d126b87d8b69dcad5bbe1ffd4288a0a5369e7b759ae6f9b2cc26f97ec682c9eb4e29c4716748a2b24d3838cd3b7607714f40e0b3fdaa2a8d79baa53f61dd20fbdc45a292aa88a91d5935dad1c672574b8a21e812f68ff93e46c1f2890e951bebe5775b307f8866ff05bd81fdc6ccf5ed7584c67124a3b49659d4df6584d12928b16c9c5a465723c51396b81c0f35e340391dfda7ba05ba8b24ef98f98b6c974cad3974a846e52e8725226ecb114c7d2f77c76fd74f793a1102cb4df447589eddad0c7f44dd87cae54b912e9cf7059d5fe2369c8321a57316223e53169fc0b69caf11fbc5db464e19b9138d1778b489d97f6b093968e67ae916b33b9ce95c3e47c50eff36866b493a5b516dbf63e0e1687af5de3287daf4945338d01c575f8fb6c1cefdc9bf66b47a4e5a63663549da2d226fa2389474bd3c68930f88dd876577fb8225cff3b8a74a4e17fa319e374912bafcccab5))
(br 127
(pk 9 32 0x1551dfed3da7a445b7e2d05bdff61c651395887f971b514e5ec0e35d3aae35cecbbdb04fc4230fbabbe4ecd8232984eab7145c901c468a53fd364535dbcd5689452a14f4ba5457a6a947bd96b26779dbe51a23392d08d5104ec744d3d7daa4ef4d6ae9cd39481c571f3ee0f131440f2a415ae2890607f98fee96ddd1aee4111329c5a53763ae1e8908f5857c2414a6b2643a1cb522689bb2a411d566b46ce8d73b3936a2ca92b3dc1dac9dd1582c513d2cb55369a6d2b87d2ee9398a1e9c71c9ca4638e8a0f15950b5d66b62cc7577daa8b3ac772a6d1184ed1f4e2b0f2ead9a8b9925d8f454f72b11b640a728d05bbff5a934d75e34e69e6f8d8da4ba465dbf41eb13d8e3159443acaf473445735aa8d77a2cd90fdfccd119eaacbb1f3be5c35dc4e52e3d7ecd2efef718ef6bb7188d0d26ca9d61411a28ae695daa0bb634f26ef9aab65dacb5ebe16c3c46d7aa47f34e69dee29368edcb5178f46929ae82f50ff2ef69ef6daac4b5df24e5a6844eb3da6d37bd7a11a39aba89764f97634d65d8aab5df14b5cd92e816d7722f9c717ff41ffdcd7a844baf3ef58b2c57a39ac274549f46b6d5638efd158902f8e7)
(br 89
(pk 3 2 0x77d59c9)
(br 111
(pk 8 34 0xefd55d3bca72494468bed64dcadbc8f55828ca5a54b35e8b2dad4be296baef9a89987375fbc4b6d87df2e514a2c3b68e22fbdd63f9be5f158a4b2a677e0c5e1de45fb1efdc0e1f1af960f2ba4dd37cd955b6e68773613bde59148bcbed737c0537d2b11f3745397c5266ab039be039daf2acd77c97b62cef76bc7f16c7d74d4a7d414eea696deed736564df731aeccdf6aac59daf8a67fd15)
(br 129
(pk 8 32 0x12da72d6de2897c257beb178e3975e6760f2c9d58db309b821f077145834d661f17be4b2eb893de6cf41ef5e908cb844bbef9c11cd2cbacda2f5584d36e939236cf14ce4b7603cf6b33d7591b3937d7aa7c71c7b3b2cea817cdae507ba58b236137f9b79de7747f0ee467bea9553b04eaa926d5111df5c7b673317b54b2e08cae90a1f3d5df4da5f512b8cb1ebcd092d3743e38e5a72e95da5c769b0215ec5b2fd198f7bcbb25af)
(br 91
(pk 5 12 0xcf773aa4c7e60a0987dd2d8d6576bb5bb12b39529bac563b)
(br 83
(pk 4 10 0x4db382d56222a5f548f4b4d7)
(br 178
(pk 7 32 0x26ce9de367b7dcc777c82cf79a7a28ab9bae7b29e0f22c948ea1d6dec58b78516fa6937e4e4239fbc3bbae1f62c65490e34a2d2df749cbe74e6ad48ef2a48b514e72231a32763620cef68a6ea20f9523b3d93e749bebd23adbd9ce552ccf71cc228f49f3eda896c3f11c09a4b7dd2a22de2336be4ac7b04c7322a395c3e7314d67cdc0547b4323af9b8fe769e9def4b493595d6dd36536ab)
(br 161
(pk 5 20 0x6abbcfb22d47799aaf67b5e66ca3f97c8b5cd50f16e29ac5b13ac6e8e381cd9157549)
(br 163
(pk 5 17 0x2e9e8bc569d94b2d77cad804e0d4cff0992b5ecb6aac403fdfbdd2531a5523b1eb5)
(pk 9 33 0x1cc79b558b3d0d74a498572ba577c520985aad1214f131f16d67dc3994eeb826e4ae2ad4a62d20656a1f1372a25d25f36895994c52160fb7cee629c7182bc3dca5a45137c525336b07e669d68a7b63dc3dfb824f7abc3e53de6344b67b9151c3fb8c3dee35a3b426b6af48afc462b2259b552e49c46bd4bee4d3b4160a3b8e64343ce5e9f68945ac1448ac0911298c176d3e1cfe6e62c9befa19e95c510c34d15b44be4d574493506853f4935282b9acc6d336f815d7c59349a5634457aa5737c6fb39d1aa1315e8348c53c2bf37ec7c4df69e7eee574bf65045cdf2286575c70faaa5f2991ef6b8ccadd023dde27ee2a6fb52f99cd909558f71b495c3ee514b5e236a1eb7d56115dde9edd44bbb7aa44b34a9e90f64fa6dae2f4d20d16da257114bb5149f51cff3ecd6d74db6de6ab5a9c4b3187d9672bbed788ca20fd88276c8a9fc013435f375f8fe76b5cc6b4449a6af688daa2f748cbee38e22d2964274d8be54f4aeb136629762b2449cd3cb67d83c6ddc65f49f71f2a96be66b49f26825c9c12e092793ecb31b3974a4911a2efa385b3d43a2336529e7f829addf2a73dd347cef57ba6c96536ab3b))))))))))))
(br 104
(br 100
(br 151
(pk 8 19 0x128b82d7a928a46cc30d528de6b28c0c8dce1f212f4e314fb05adc843ed56621bb0cd0ba51a6a0e08846fc626b02adf5baaee0399b38efdf60ee9746b0a618cf74140fd615c182e5e05ea7edb88ba4b350ceb673ad083ec6dd5d238fefbe213b871773fa1caeba6b4985a0fa3c896ffa3f5b20e7d8861c07ce216b3f72d2708ccc93b5364850e761acec162f24dc129ffd343bba4767f7c3b0ec0e93f133ecb9)
(pk 9 31 0x5eaedd6cb70cb6d560d1a7c88b86049661c5678ee9ad66eced5357f451dbb2d25270d6b40ac43e51cecf9c1ad923b07d921c7f01c68ce9f0b6661ece22bf173764b2e903492179adf166ee46891c8a34547d27570b1abefc8d04807b2716b21c7d47177575a2b05d34e5d6b23df04cdba4bceb3570c15833924799328215d691f50c834d445a8d5d7134b6b5433b991eb63b9fbe938b5a220dbb9882f420e7c9fa622ab8e68add260cfefa110dd02662dfd10e9e5724c6ded5d96a8bc9360c179a7ef0571c1c6a2d42b67e9106ba1fed58ed7e9368e82f74560a9aeb34e66d59da7a8ee98d0b45cebba2b60dd45e2ad51083884896dc3468f948b51a4d0bfebac768c5d7620326ed5705e471ef8bf65a782e1d95b55f975260b03aad6e1162ee18d1870382f1a3e49f28e2ee187617030581f891a87ce3867bf0ebb356600d4f75112ddd3564ee905e74e1d4be49a66560b97957889d97529ec5))
(br 52
(br 178
(pk 9 32 0xba46b37c8a4d64a09f38fb2d6abe404be4aef6b8056c572f16d08b69211f0095e1acee14f709c566c16ee9dc579d49190fb5f18fb35ab004b7e32b8cb9555455f8bca71899c2a9b678c98dfe510b32eede49e91be42d45b143d32764b692da6ab80d23265e17c01c99ab4828bf9dc6c50cba523ec4e2ee7022f82f499c650ee98a07ea86406d3946d5f93515eef9ee2bdd48e8f17cbc0fa7813e7055583c761f5df33354db54b6f9212ec3ba46b141399174ef25ca5d9d00c850e5755a740d26a2ba4bbdee4ce5e465d3519455545e5f03888ecae53a360572e7191488aaa0f254a9c4ad5dfee4a9e474e8eea7d7e48f578276b23405ae3c7745df1f64ba522a04ecd1d2ecea1c42e40a95f29b5a351dc138ee0a1ddae9d14cd7ca6caf33a1cf743d235ad84611b54f4166b81c3b5d8d8a1dc9b0f2f96ddcc68684271999454d70d366a3e0f50e165a51ba51a2bc718ed7a4a0f3b98a865ae5e1510819a83dc3ab0bd7e5b2b8094f120155e0709edc42ba71d39b92bc65f2b10ba41e21e530c4b3a3c6554c40c51168f68d8ad94849a04148aae6015b2347c46cce4aa40344f74e52a30dc8ac0f2f6d)
(br 70
(br 74
(pk 4 12 0x1da030e9ed79bbf476fc8b99b981cc34dcd)
(br 165
(pk 8 29 0x31492b7ccd1a6b95bf4dcdaf16f0fb547b3334549a5f170a9b5ac9aae60ddcc2bfa8776e31b0af72465d3e7dda8df69f9c3d89c2b1725589da01f12b96276297ea470f477276a876d413f59b0be5ccaeea70ac46693730efe6481770e6b060333755d84e9b2f857563862b9b2a3fdcadc7be20b16d88a43bfd190385576342de96a43895e6fadd521cbb4eccd76695cbe5b4aec651bdd61d1369ab7355a13ae9553d26fa8ceacbb1a4d7b2bb94ee15ee2b70581d566e6fd5543dcecf62b9a5f2df7719876bb9be9)
(br 217
(pk 8 27 0x845417033abde1daa286a93367073275ad43bc916dc70ef47588841c939a828ee07ba0ba1c52f92bbde3446adab1f2ea23c5c7c545a0aab1503bc1227388f03117aa1595da83efb008ee47dd1ee3e0238dc16a8ab3ae9eac432be6344dad60dac4f240e9fed3d4715158ec466bba413dd54add9c2e6a9380c1f3d0e568296a73769e922770dd25f5b955f958811ac696ef9cb2eca2e62bcc30560ca7c2d1a573bb7c490ba27c0e6a3e0fdd46ac47aa3aa52720d91caaddc3b7ca68770e43a4f8f81c7a7c9ac699)
(pk 9 23 0x1c8ef3472d472b5e9439d2be1485db7cd8f79bf9186350c877637352395e4dbd14be4badf67331cb3f48df155f2ed9ced7285c7715148f47684f3547351d95def36f4b0f66ab4520af38ef058d8773691c9b5f69e4d850c9c72ba53895548e6d63613db8c6d7431bc1b9306773a40dea554290a669b5365c6b41e4a17493e706562f372bdf22a9b0ba6c1563a1886a149c4e7b25674d8acbcdf07c42583be4c1991aa6d831587ff46b1ad6050f9a2328345f0f8adf293b0638d360a3276028ac1ec1b6f2bcf99b7680f17670ad860b55119372031da34463209e485d9cd40c8de71d3495f742f89d293630ee9580b1751dc4d51bd7dc439d568ee6d1ae9571ee57749abf5864d2bc1e6b01a3525391c692704c84ece5f05ba7e4aaf53b062b4f85f7c9beb574ae61ba4d900be5ed62197515be4df58d4adc033d490085dd40b68ae8a9d3240e3e05a0d46c8ea334346843a1ba5d45524aa9ad4636c38a30f3a57d6851994dc18ac8d41a0377))))
(br 214
(pk 8 28 0xd717356728daacb1ea6ac5fa2f01aaa321e3dc2efb4d1f3dc1cab227bd1c4af77b3836e1a8f810940f643dfb8247b85d9d356e0bfe878bc71d96222b76877f67dc2c16c6b5cfd0ef1baab13bcc8fb07a6daa2f28f820b8f8fb76865ceb7058e412017be25eaac13f04eb47554653a9a40b7d8fb390747dc903a4e558e66d9cd7719ec2b554d5d92d81421c997128c7fc39083e2e7b112fba48d77b5c1fdae6c3fc0ad955048f65bec9365e0fc473b)
(pk 9 25 0xec16ef51cb623d560f1fc0ebdddd239771156eac320eef1fe277d9869b0e6ee3d9cfbbbc88ea447c5da385e3f551777d82c6b9d8f409eefde7b1628f51a4f853838d7778ecf6abf72ef23947aa9551f268ff9209c7c945e2548fd45fce6a5b2217cb6f73ec4599a83fae6171afce80d15e84a57515e1f67352a4c80d6b981d4fbddb691a43c1ad2ceede306466aaa2d1130cf6ec97cb61f33e0c1404ee1836b2db6f23ab7252ca3baaf282be2bcd4094d13ee30ee29779ae423b1ac7c16b724736f6b39b986359dc3e225c63594ba9cbeb69a2f0bfde6fc609c16229b7e01854038ae43e02fd4bc8eb069a30c3e30d98cdcc507d088a2e0609f39a19ee2e02ced73dcbbceef1fe2eec80647217b00c34e74abe673389d761733c3a343e4743cef229d8f71a02870f9c90896ee74029a157789c02b68a779904ecc2a760109e34e54209d347c61813b31dc1f9a4757dd4b70edd2eaec645487a42d7f908cbf56222258ff8d008591a3e13b532dd9253d8ee5b4509d62bf04b5a68889ec775d84e5b5fac5ff3660c3ebb8039d2149dfaa9728083fdc5ad1438b6357e5dd6c1f07fdc4e150bc5749ee13bf5347701cd977b192ae2b))))
(br 88
(br 82
(pk 5 20 0x8d1f2235c1d3dac596bf08d49f1d7653262e8fbfc91ca70a7434045e41aa869384e31)
(br 70
(pk 7 22 0x93c68f4856e1f07d1a93e93a8e037e90b56ac8691e993543234938baee32037beab49f365fae242a3b587687ba9b406aa72473b509efb32378a64c8691ea864682e43c4cdacdbc7ce38ec3d7e8ec49ab7d876f7fa83b6b8d3f6a1ca9ce2ab1390f2577729b5aa2a5188c7716f3b9af82ba5d66a434563b54309d640a158b84e6a8d00d3b764835775881)
(pk 9 26 0x3b493dd6bb060317b3c69fe54d5a490681735ab0487f46ba515d91780ce7e4ab420ffbe76788a3c9c84890e43773afbc6f9772a32f7c2f2343ba41466d4874248e44e564ef468889df64a0ec0c17676debd452fdd65ebe2c50c399cc867a432d524f1e0c560bb89274251b54d4e476c1fc91b7705dd60a37a4b895777391d8d5090fef857de0eed46617a4271122e0c5eb2714a71c0d133f7dfa226e67635ab12d1a15b5c3ed61d9c7bc84fdab4684f7707f6bbf07ee88dbb8247221fc62a6a228524f1d4bb2353459885ac66563bdabf51b773a4b29b0515a49ac64de07e0c6881a43c502dd3bf8c8e3b4bfabce959159acbfa8ebf7c3e490545c13b54915ba80d6d60cd3d465dce3df3b93b5ebb2487c2eec8a483486a146b580694ee1b2c35f11db5c6ae960d64dbc54d7371c8f7e48f773a9781)))
(br 36
(pk 0 0 0x0)
(br 70
(br 96
(br 151
(pk 7 22 0x2961b7fb3a7dd7bef910b92ea36bb2ec93b25437e2aec551d17d645f0f18709438c3170cd87d49b77086cd7c9c95e5c71bff2d47d80ed4548759aedd50e9a14ea11f5a50cfd685d471d6a454a57e9)
(pk 9 29 0x136f95d2ed9b866a17b8e7a07576479c1ab24c3d4340afb0195d9638dc443412216b0f7b22eca30b81fd6869acee6dc604e31a211add92a48868f6e9d66afb1f79c43527f2c3546c5c38d5c51a4c21a57ee30f7a8c691a70c0b5888eb49323c8340949f1f6f80e35abf91380b2d43a35be57039a32398d83e6a0f8b92a68aa34868ed9cfe7c80e87c464d69cb865c6cef955a1c0e9d4e30b8fe8d4344ec30050d10d5581d0baa1be47f0ffdccb8ed2d239f73873e523b44479ec065a3f83df9d4d42ebb03d54392d2ca1175a8d555eb028797ed72e9581339533f110d587c0af04ff2d4be06d59a67662f8b9d61c034d1597c1e876a8a99ba8045d9d290e7dceecbb7b54a4e6b8c317259b05cc2385c544e6bc69485d2fb7c7d9c4d8ffcf488f0a6ea4badc35da1d272eb864a93d1c0e158ec0c170ff107c7dc9fab2d4f9c09df605df6555aef65d9539aa4b0aa4c71df2cee0965c33863e4dc38b7a8bf7643a51aa6c0efbe0ba1c8cf4bb9265dc9347a1d76343b5b2165df4c5))
(br 56
(pk 8 25 0x50a262556939b48d9ac5c47364687fa83fd2eb050dbe6d08288c55d2e4066ae74905c0d350d46b25d4af759580693830662e3efd126ae338d1e8ce1ce32767351c40dcc515ccc0467c5286b4385c1693e88e68b8ac41f2174b5aa3853efaa43d0baa41f619d2e290e060f83914fb938d43e0a9ab10224c58d75ba213dba5562d8d2b80ddc8721155d49c06687fab1765471e81ebe2248f068d126f7c11c7b5d43b7c5c76e60cbdf901bd4ea2bd2849c680dd95da1d5c8d21bb99)
(br 28
(pk 7 33 0x3be901bf56e2b03812ab43a0640e6cb1a9d0eec9a2ab78ebdf024d2eaaaa711add1a7694fb43018ecaee1b2ee87a2e1da10f58669f14ba161dfeb827bef60182dd930d0e056b541956a3264b4716d887f210708daa5245ab1c9b4f335b1a393038966965f3691f2c4c87ed3f552bdb9dc03779a5dd1ae93b5274c9aa9d068d2ee3afc27)
(br 26
(pk 8 27 0x1987be259695e2a3ece360eeadc9256159250fc86564028d15572ef5b8735d40ce29be562a13afd0b88d26188defac5fa3b8f476a3a1a1bcdb756f34523257173f562e5468879adf36bac04542b15d7755b8a738ce35321f451be2bc0c873b08cca15f242bcd4acd0af15c8c528a1fba0ee1d6600c3e21e4d13e49aae6999597ece2a2916dbaac5667d6eae419bbac555672a866653d76ce153cd3adbe1a5b99d65bc6d01a1eebadc9a56ea574a77301e06dc71d40de90764b078ac0556426977721d1876e7cfbe10e9928d143e3b89f2307b9950f8ec066e68d6f8e3149da1c68d37cb217c1a5d46959add671d749dcd71d775f)
(br 74
(pk 0 0 0x0)
(br 86
(pk 5 14 0x2239da64cd13b452580dd949d69fa3b43db8d2f890681201d5bdf01)
(br 169
(pk 6 29 0x3f998edc158aecbe3d89ca9f7c19312d36ab7ea345641a49f2636958adcdcccc1eaa8a4ed1fdf2e0cd00c0d029926dc1758699b14aee9)
(br 66
(pk 8 24 0x2bc06e2e4c0688c1e72604474d5c827ce434034e586f90b807362ef5b8e85cc92ce8d16f0f3443ea38aa2b4f5545230f9706194d851680c657415568d136e44e618c3037a8cc3e6a170511b82197595f66e04277c19a2aa8044eb51abd759551f26c5c67eb0340a64c1c58706f2bdf253ce4953b7c9b75368b798671d1a517067c948ca0a6aeb2b10b388d15461f67119987f7e91724ede4d742e320b9cdca9c541f0b9ec640e03763b7df3064d8f8ed74649b8af7ccdb989bf909d47704ca4df59718c32de4df4805a271d5f)
(pk 8 29 0xaa7f7c43b74652556fd148be5472d4b1cb30c0e57469a2157ec508d2574651664c8d7e871cf496765a5ad20d3df00fdf35d0d84712cd2d6965961c79930f6a1bb22d688fb7be648348f3ee7272bb820207d3c1cf26ec9edc4d18a072b0f40b8a8d7149886908ca35c13d80d1c3921f91f2295edc03a040691e8d44fa4f9b20f6a249bb2042a8f03b718326d449344f9a26ca4f954e24eebed56328d4340be52a9d06ac41ebecd951d62421f3f9747a8d589c9087c123edcace6c81c6d207562421f2585a048f49f953865aa1268f686840c98fa356271c24da183bc138ab9776e27092b4348f83b2a3ac6a712ced3d81c19f9dc7c9a64c834876a18a19d2caf55)))))))))
(pk 9 31 0x3b7bdfa1949a49ed550ff1a032392383a2f46a49cb8265d2ead3d36ce6a048fe688a4930cf79091a3bec9ec2f027ed57dc87019dc7faaa5de3405fa058efddde193086475b9edc1bf0b5274f9ee7bc68eebba9f48eceb716a1258bf0b7ba35c989c0ec7656c68b82fd5a7b5efd2eb521c8d9c16ff1fe8de4c87aa8555ffef271fe457e21a275bc50d13d8bbdc45c911a27d5521fac92e4873b0f7148b13e64d0fbc171ca105d16548730f4f10bdfa51a0b82f76aa8efd49ad46f813f580ba4d654e17269a9bdd6e9d69abb3d813a37a7935a9c987955b774a6f06b863e0b2bfdeeaa9493aeea2b863200cecb7dd4d56b2c25ddc0912394ecef77b17d7724def3b1a354dbaaaa3589f5da68f86add4d8f88aa52527d3c5b6e3df4f554bbd1cecce6aea048d22ddebf4ad7))))))
(br 107
(br 129
(pk 9 25 0x1ee01d138ccee119fcf793bb4802e0fbbf7961dd65f2116cca7bb4c5ea9a9d08e6b6c94a31bc6fb68479c3ffbe3efb4c506d5a979a4b799342877eacb3add426a93db156c5b4d0f1f63fe696d96237beea272aa07534b40dd3dcf732cbe2c9fca7bae2367d49b3b0de671535d69d2f0b66d26f5b3236f9118de023e2e82b6f46b553acc9556ce2fe90dadb554aabfc71badd19a6b6c28debf04d2392b6c3c67d21f17a6cb28b764522dd3650b6e99576d52eceaa45b361bec367667b91915299c8ded93465591da71cbb02658df67d430d99464a9b099747c8bee6f32d3437cf7138bd63964757a7ba3602b4b718b61392c3e22494bf9774b2938de1e2aa3e66cef932d29eeb288c77d78b813b68cc13827a88cdc61ff181f6dba4dc9c17b3f68cd646deb0ee5d6d9a2ac7fa45a7f0ceef2c0f84edbaf19b5eb74d9b6f413ae9946daada7916cd96bd4e83f75a72e99405af19f5ad9d577e40618bcdb609eac3fb2d6c13ddce6dcba1)
(br 159
(br 99
(pk 7 18 0x344fb02cc8fe05dfc9344bdcbf8167d9935c885a45eef37b044cd1c6bc681faa2b1077f0b9299941051175c7f7585a5cf62704fef80b7d8f80e9e77f5d8b9845b2be43bfb49456661f354c84e177bad91a1968f5)
(br 79
(pk 8 23 0x63deeaa8b9579dd9d76cb0c4aac50c5b2cb6bbb2fb1a9f64531659277e0db1464c4960d4e097ed220b62fbbb4b2dfe1af168e1a2a78f862229880d7629cf749bb225bedc989c1dfdbef8ed0b062368ffbf98c784ef3556af211afee1f5b169b26f908b7feca2bfd81fff691ced22fbb50b8fb6a82aec8a227705b2defcd1b63413a2c4dbb327cb54be4982ba46dbb15468621e2df5c44179c37e28d4cdcd941e2ad522c14aefe0f8776a1392ff293b381)
(pk 8 24 0x169fde618f5ca6fb216588afb1f024378d7aef7215db2d9fe47db043b9ab545cd961f16fece6a38a664d545157980c1f422999c79f2930c485d3ef9ef80cdaebb385daabb1a28596f360dd22a2b0fedaaa3458f5b114b4312a0e3505b493f7058ee0d4e4d41a8ef7c4e0ee2323e68b5a9167b89c50daa4232ce16f5f9aaa0c5fb0bf7cf75b268cb388dd6c58acc58ca9f977f10a1d748efd47d8ec5fcecfb35c253b173b47db0474b0b3aca64182fcc7dbdc17ed8a282d957637deecb1431dcfb7ed6c37d7f5b421dccdd239be5efd4422997d376c76becf6fb8cfa9b633423b88df5afe137cd4817273a9f68af33b749936c7c3b155fc16f6b2d2e7fbdf2d89c88272dbe5ee210745ab48b6fe16ddb55a8be6ed0c562e478fdad2d23656c93d3c6a3e9381)))
(pk 8 28 0x23bf22ee9659ae760a3056934c952ed09c3e445ad41dbf6456d9c86b4307891d6c937ecfe25f681e2b6aa357f5da28c9bc382e194f247194d6a1f3f816650ff3a70cd455769d5fcde049b5fbefbf0ed9decb2158a7992ca9a5370ded22c2b2305e6dd69d257491b9d7615bab509a8c999704d70ba55faf3717326fcd8348e5b12f59c32b0f964277ec8a28ed98b46475f68db7eaaad9413bf82f7c22ed79865ec6a78c5ca0be5c32b1be32e18f93628cfdebb749eff51b56c5bbf452e601894c8afac6a0cb5ef74aecb4b68b3a190cf7896f7d121f4ebe5d6e0b87470df6bdfc2f3863efb1d45c5b6ab23db822705c54ec07dc05e72c56c3e7b24efb2c99ca9373a0333bdf0fa9bdaf3354231)))
(br 105
(pk 9 28 0x3d818aa8b9dbf525766d2c8a4bed3dd409304b675bb8b94dd29716f399c2e0ba523077037994f75965d22b37d773a674dbf8650edb5d435fa8b99afeced7bc0adaba85cc1386cc4a1e7b4cdb98092e625eb00c2e235f1af7fef63efc2f26d7f5b3ec5253de65f8b82eb215b7ded3542748b79ca6662a3b352570d25c8bf17138cf6c6233b6da7ba512fd0f3558f6604f8f7edb6752c81e32d981647eb8f5e85d6c06504c78bc06fb31ffa3389f4316fbcbfe09ed09dd6e9555fbb1420f4b0183fae3dc322daf75b4f36af534942e5209fdcf700c5dec6de736af4e456e97558b4323d3a67241da5949c5dca2a1b7e4b5e0a6d19e75b4d3dbac0f9b686e98d08f19e3d62fd3edd6851a32bf6e1a6a49da5e1c062cd370e38ef92d118fe2259176a8da557619adf53910dfc766a3e05c3e7f9da34f6721db5c8f58afdd6e56a9d75e2ac7a5d7f67353a8ed359c5)
(br 129
(pk 8 29 0x43abd6ab6f17a6d6e92cc94e327f4e75ce6f91ee93396c09a7378eacc0527178fee91c6ff1ff3465451b29293e6467b64971fd36f5e337eb5e9b011f19dda36f688ee0ffed961deee48eed5726decdb63620c4d8faeeb789c47f098e3c18b34d3cb7ee33ba31b7137dfa0ffb9a25615c7f4a79cd96457db26f887c319a6db1b24959c17b1e36d84e947f289f2eb8a49456ce595c48b2fb6fa896e85e674acc3c5c14f9d74cd36e9eb0cc2fe641ba465711fdfa1fef)
(br 159
(pk 9 23 0x5c4dfb79bdd342dd3ced14e2ae90eecc88ccc8cd6ded0eb6f1afd21703a4e2a4180e71daf71fef322e081275990f677677bcd012bc33c238ff5a41aaf2d89c116b8f79ca37ecf68b9a9e6b67995c4e0241ddc1719db0cccba534ebf9988117b18b6defd65f1b6571cc8b6f7bcd3b9b38b439916d8c6ee0b813ef1bcd6244a6eb8cafe033b26bacbecc7b0763e29247c0f7ed75b4ecb33709d6813ad14a8ce36150e99ac43e0b87958b403f73335ccb019da91c731bc521f078b864d7bf8636172b24d9c31bba0c7f9ae4402b60185cff0f856d70c4d7667bdddd2fb0ee68324dcaa86229ace29dd27b57e235c7edfe79ad97c56da049e79c2f8aca35ee9e271fc6b84e3fca598d7571aff27641c2db69fe53c0e35ff63e0f99ef08bc4d135ccac59618d99bbba5a74915f5)
(pk 8 28 0xea6a750896ef907b5ee366fa3a567bb45e63cfbd6cfdbf4fb7524dee5b3112d962897ad45c2b533aabba45b51f39d665b61151dd409f6f0d22bad09d545c476b7369107831e2b60a789b41e8303cdf1a5d4e62e194517badfbb61dcfd71326b9ccfd2017509dd6f72ba8e5b5eb381fbeee32b754946bd098edaf65a4e6d12c7f4500bd8cfac566b94fcc6a66bd0a71d53dc1e3fd9f89b57a37ba5d653d09052a09dc4710ed6bfc3b13bbdfa02cb17298276a1bebbbf5deae64b638c53f81c5bf04b4c4ef891af506fa9db034a758fd4a2db5f88a2db673afcc22a312ea80f4a5195344194a6d7b751aed6482da4b6be5188db682a8fde5331b3518bad12cb6bdd28a6ba48f80b95b5c294945359acf7f)))))))
(br 111
(br 127
(br 134
(pk 6 20 0x7eccb5a91766ad1b75ebbe3b1f8ba5d46e695246c36848df14efe21728cbeb7698ad562f1575)
(br 97
(pk 6 34 0x30d5906ea7b6ae71dd69edfb6986eeb9696a99536848f3fd2e69cd1be718be64ea7f69dc4ce6933b2cfc090873a474d190f03db4561b5dd3a678a3d28c0617)
(br 155
(pk 6 24 0x4975156994637b5e5945e5b559169d36b8daf451658ee8a0cdcbce28a079588dd6b9a8a464df)
(br 109
(br 161
(pk 8 23 0x1f232caee2c2b26159a7129c08e93f526d5f0ee15e6f9b57a0feb17cae4181254c3d40f3f2af4d088e86e8ad3778e30ae8709111569a471c2db973e57a0f11236d50dcae7fba5a8135f116b9d6cb3bdae2fb64eb153f1370cbba9afb9de3aed41e8ad3728cdcbfaa7cdf2c52d7aa47ee15a35fa45f63a2585beb8895cda1bb6cbe845f75ca8becb30c8eb5e2ca44d457b062d356db07ca464c22d7199aeb9d7d2d30ae5f74b0f45dd1be5778cdb1bb4f2eb5c57451f94c5e6bcb0aebe0acb1dcb9843f37549adb7aac55e6aebaa7cd6dbd27cc75aa2af4b0dc71ba48f37facba09109bff265f10fcf90aafa1d69a2dd6137c5fab719a1538e14e3f6c8d7f789)
(pk 9 29 0x8a92210c25b35ae0f3b5b7745eebbd26948bd92549a6bc93ecb6704abacda2fc2328fcff65926a46bebc43ca2ee18a611521e28d87fcd1f986cb364d73206ce1136bb2db7924ad58857ba61d77acb2f4b9dd0a4ea4b8884ad560b77cbd36aef9fe6b8bc3b40e5a228d9945658ffa4e36c2972ebadca594f4b75c8f17b4ed76ab4daf365966f9b5d28b051305d2c18a40e8fd0b8d80b7abe2ca8b1a44375522a056d75c8e8c9ed14d7ea0fc329b5fed3b4c76b5cbb125d2235fdcdbc0e57548eda76d9743e6de984acbd8a1a75a584da077ebbc8b9d228da139d42445d3743f236bd61d7975f2e95dfa865e95ad16f5c8a5222c7e292a798a93a5246c0e236c75fa2dc2b261fbf6f720cdac22b77c46f6c28e9c9168541f758456bd1a2c6cda0ad342450aaa4ec14ff35cc21e07ce9b48b6dee95ed5809d59fe6b8a4daa969e119ead43681fd6fdb94becb716a2ea7995559a8acf62fbad8671b6b926548bfa735cd64986efd8d7e235ef4d3f04f32a35ab1311931f8af448adfb5e83c8744cf739b247f9b))
(pk 9 30 0x2fab96c8369e89ce30abf5156581c017ff10ded49a7f1f8ec853a9a2aef3d916131447a97213ff094622a90565b4c43d40e2f37d47352b09385125f2bbaf11fc4e328a74bbce907909b3e668b8aa53a51d14f6e2eabb9825b69d6915063a5df2e0f2d8fe9dbd05be9220490a683d3aebb62b18838cf61e119774b4e486de25b74a74cfb7b78fc3d9d5b568dbc46dbbe74de86ab429d2642b0f089d6e4defd25de283c09ce1a583dd65f9f8e9fbdbe681e767ec5f5b29e3b024237345131b05368db9caee97515faf08accec2f7ded730834b239cd56d7baf5c5347b0f3395fbca993e593316b9de76079ae5884a5b6ed197dee2db71b2f8ce65351594b5e426f4c6cc262d38eda63f193695ba16dedfbab1aea9752151c2722dc6cdf1dc5ee93545679b)))))
(br 135
(pk 9 31 0xabea1dd47062d762c1441ddfa9684e574aeb61a6a77bacc6c4cbe2f3df2dd704d4ceba362b4ad38daccc61be8da1152cc54a1ea133fd36d517b0cea8b0f876344a6d0cd59d58da42ef55917344bc4eb22d36134d052a1b1ded711095be5f0aecf0b065910f5986db491604711b2bc54366a3781bdb0ff4831d1c46c3606c29eed4b47a95c46f1fbf4062a7d8113a2ca94d130c560aab150d5d6a629ad8b25bea32a6c945ecc663e4d54b4eea2a6646cd936b83ee25e91a3c436031f8de522c4e95ad39563291661f5078af09a68093ad435751315ee94a217ecac5b148f8a86c6b868c46fd7809a55b2d09c65779b4543ed78a5868b8f7356bcc62b016599811d2aee311bc2e6b88da10706b95785d4ee139d8add65a5af149b4fb35bd0df1586c55771fa27dde135580d3637af4d65c2ba6a5b7)
(br 147
(pk 5 21 0xc263db1d885b4771ccdf38952dc5c5e71138856cd5a632ea8a02ef2567)
(br 131
(br 99
(pk 7 27 0x5ab26f32f4d40e5edd1e6ed51ae98157c37ce758f9d65638e112b6ee597a38da7689a66666e3360d9d345ad49319adba498acc75aabd2d23cdcbe7eec8e386e6c9be5216cfeefa6c75ee8172cbe38e6887c5654eb305aa1bb4cd9873ac3e79deb686c0df3bd8dee217)
(br 109
(br 157
(br 88
(pk 8 19 0x48e9d658aae9cc26fd24ed4c6cf65df5eb4f757ea3cd6ed0a61dfb055ee575894f08dabb3a6b3dd9bf63b5d4ae9beb8f8f976e7111adfac6382c22c95e7335bac4240de51ad8c539d03c7c6b9b7e9a76bb634d7a41b367ec7366c5bdc53e95d750a7d29b69d8b72bdcd647bae0ce9fd19977c63a52bdc2cb5d699504c13c22cdb99b064dfb453d0c270f734195273729a6d61e69cd39cda8333b8a74e8775e73f)
(pk 9 30 0xabc7b22b4f7a89f1d1ddd5d9282fd8f6b49e3a13ab9ac86926049fba7cd0db2f704c3cc643853ed2baf4b5d2398295362dca8707a6c93c3e616e13db160f728a7f23492666e1e6c22def6f97daf4b2e0e997a2bad3445a868b7e45788d91f3ae20f15a0c1315b4d0ebd7481e38da68715e16081e699584dd2399f2608a84d23b8bb45b0e83f2bfd9a77edc7ae9a2a61d3f6557c6a3724763eb15c2d5707bcc573dc388dc48e631f5c931eff66a7e1b9839c29b330e99fb137c8df5d19b83e69862b9bf3629f48f86c9e784e6499b58b0787dd62ffc81f0ee50457b844c2bbcc45d2cdca139d3cc839b0fc46688302b8583e6eb7c84dc273f68c11f43857c611ce49d3e53e5a3984e49f5c48fe6225628e89f5a6cfec37b707d35a77e87315d7f4c9a542be9f08a77a61c596fd44ea9b5187ca15224d439e116f5372bab4d642bed35e7b549ab4e897543baec5b95ed3cc3caf135865639b85446de6c60f0852be1bbdb9c169be2941af8090dcd6a7ddaeb8acc6f3ebdb))
(br 161
(pk 8 26 0xb5fb2db4cdaf3439b2cb6bc2862f8b70b55eeed024dbd60b287f5ad996d6573ad6ba9b57c6c824930bfd70efd86debf317f931be5bf2dcc7b3a5d6f3c26d09f3f65b16f9b4e6d3a817aef37eeacee0f372afb9b4eea7b04fbcc3283f09b4e362aeaf18eed3bccae34a1fae3daed7edc9c3a8e8d52ff58a77ecdae4dd4db7b1b8092c56b50775f1f9fbeb91b439b5a6f3024887e37d8547eb28ef62d6ac617d96b54f9e63feb024da1b5c15b03ad33da8ee4d0e9b7ed2f879a6c1ba1fb6c099dc76f598c8378daf19b926d44c2f665edad36c6e75fcc090f3eb4d09ad6a8e3f901569ed54471aae1c2dbac14c6db19bbe4c1039ed6dd89)
(br 171
(pk 6 23 0x197ac7f7b75d4e3b5b9be5379b5e5d2b6e32b97706758a4d5c5a6da23b5623a3bac97aeb9a352bc7b2f156bf3633c22e9fb4e9b17add5659e9)
(br 167
(pk 6 22 0xcc523a708e65375eac8d9877439b359371b37c6f94965aac2ab3ac4c148d95777c169fddeb8df07af4265c656651f67182544a53a3bb8d83f4e075a66d)
(pk 9 23 0x1566163645a6dfa5ad0cc27e31bcb6991e7dcda2611da30da76e4787ef6be55964f62f1beebaef8a74c3cc26517dc6d845e1407d5968fd84932bbcce608e10bd5fa43f1ecca3de99f6591cdcf376bdc6e2430cf185f696509116c103da2562d25a2d1fbda9b30a75417b37ec93712b84cb415f23f07fc26111178bd95657cbbe84fcd590617c5e2924caef93f9f87f05630cd7d650cba65106f89d5b4c6529bdcb2be4aef46619b0c16f6acfe339b07fab5a2ba4d8b0a3aa55d482f54d5bd2c525ea9f6d19b0649b555229368161d36f1be4ae4599443d5f5c43c27ccf90f0bd651ac1d029da0f22c66e6d03a833b80a0f5a45724de671dfb65ac9bdc6faac28debc6536607af5e37cb545377cab078a794023e10785166475cb12508e13e14cd807bf6516f958b2da3e1f21e97758881dfb7af195c0f0a6bfcdfb60d5228fd6e9078d2ef59675af674578c6fa829f354429d381d5a07b0828b9ba4772bbe54f8cd821fbdbacd3748fc38f7bd236a92bbac8741e56531307b4fd9ad0981d6ab4c3f39bac3f34330f6d3da75baedba46e61053078dd)))))
(pk 9 32 0x7f497ed6e6f88ba4aeba144cb1fe4b1e2f7e9b43e6caf93ec6f05a556c207596cfa862618a29ad39214b680fea6d6bc3e1765a3c5a7e5a22f9843c2661288ee1597cbc212ed5bab6649ea4260797cb3a616bb5a26109c90db0f332fbb45613debf7d434d7c07c3a6196c259bf649be5c6c77dbc138266df8d3a1e1f3cc3e56fd8c32f171f666c3af34e69d43bb378ded5e8893649d647098c6ff62f6de13b4e6c194636b7d4d314437714d2361e49bf622db6e1a22d61f509b4cb79b5718631098fd9ad7717ad6de6d0787fd34d248bbe53645eda4ecb09dec558be15fb1dad15b0b724dabb910f9ec50fa42ff48be51bcc5628ccb245dcd724da69b163784daa289b782f70f0d1c33a09896f9e50d3c27f15a0cf3f1bf4d338c61e9c6b2d09987f7361584e9b20cbce975145a6677a05f337c184cc42877617ecc6ce2da2f7ca6eac612b9a761366da65b92f77ec5e2b16c4ca86c336d1e3dedee922d56d505eb870c65bb60e69a98633b5b85cdf179518da82f8716c87c25f44720df62de5be4eb89798a54730dd23a6a01d8cb446ad271dc2771ce0a648de939be3b8bdd2e2b709d36ab3597)))
(br 93
(pk 0 0 0x0)
(br 129
(br 99
(pk 6 23 0x75cd9cf966c929b47f613474dd23b7e8d33f97036b632c777a4a5b3698d77324bce8de33e23d28c10677d4f6d71efd5d646d3a3b5ecd8a43e17)
(br 109
(pk 9 29 0xbd16319cdcac6e5b962bb19b2b0b431be940a1f9b4db836945b5cbc2b12ef59986ef54e87f343fd7833bd29e7b5dea6fa753586badaf8a6130cdb25aa3ab5c089b85d27b61a9b2daa4affa12a6916b15e9da2f75a2a6db7aacff26bf4051f8437f0f561ad3130da28b7d836a24ab70fe6ba4b4f6a969d96d907ec372c65b369db275f0453f0b8d8d947475ab80b18d95a7eda79b5245784d52f9013bb510e3fd0776315dd7cb6daf7a8f7d375cd16866d67b2bbdc09cb69e2fcd00812d3b1b0ddce2d174f6d3659b25b44745b54bbfb9d3a16cd28964526d23d372e5d1743c0ff724ab82e122db788f6d74b0d24b3178f85d2fb5c4476d55bcd37d525711b495b82f4af5a6ea2d2b91622fac0f68622df15dfb2f6ef482f0f3a5d60495da7dd75cb18cae693f51f9c4d5f61114575f7015343cae67f7c346cbe44a07e7fd1d9b515ee7be1b2e69829d374478d792ba0f7b8df3f9b61668d7027496f287f86ce8579d0143eebdd868f99)
(br 103
(pk 8 26 0x16251d08e5ea2c6f0ee37adf8f51e3eab29d5282753c69faf1b34ed94e861f515c54d75b31b4c93648086bddfd26ea8e9bb2e3685a5e131ae661e2c56c5ee362bdb7a893eda64e90243a0f2b0c9af3a1ae65b219eb4d065ae9423bd4ce285b0f2ef8ca65d7368ad64d621595d624a261399bacb648257533158bc517ecfe23fadd2d7447055b84e5a2dd59167fb7c45132b9160aba23bd7f459254d4509cbe111786847934c5b7245e570968b3dbdc274bb566cba2dca79becc6f9c774a29b246ec536614abd30c901d3)
(br 96
(pk 0 0 0x0)
(br 100
(pk 9 25 0x75190f14b0d6bd3a148fe7fe145011e832e755d28b66dd45b195dced1ead260d366569e1f45158b97ac28a19288ac33d6c347ad3cde1967490cb0d56637a1828639334bb9839384f617379174ca31a335c1015baac4522a5173f6481d75ba674939d2647c1415bf648ca0aed2e93fcfe673d064dfd4571e91ed374b3bae580466a717291bda89f6c24d9af07e48bba54124a3c2949ea0f8500bfccb328b6d3eac4dbec28c965bafe864cb46dd4cb51ba414fe753d0f3f339edaa4ee9ba98daa5a78082a68f5b40a22de5e98d2d0c7a592f3fc56d3dd684969860ae936863d6f4cf661927fb2c7b5a3dc532cf786e70fecb35bf64ad456e6367b0ff395cb299777508e60c5e2e1ea2cd3eac5b6dea20e69847d981bcc9f93708d99d2d9b4ceae51aa4cc560de662b55372e382656a289f1fc7a17548087c5669a6a27cb8dc6df22b448dfaf28cceda1929330cc519c3d152985fa2928e4832816ef847abd3db2c61329b26dd3254933b3e93f467add)
(pk 7 24 0x3cda5ae9c229558d2f1bac91fd52bb8bc28ca7e117751f53f6b4eb56cc09a6c7fd789d7aac34698fcd19a50a236a4e1326197146450f869573c725aa267eeac9b618529bd324812c937c47dcd64dc57aa928c95967e3f958cb3f32846d5eee2efceb883e69771fcb2f50a438e49e3d338df507a12cc5c7b6138ddd2e02d787d3a3d54946134da685))))))
(br 109
(br 151
(pk 9 29 0x23e3a930a9e09f0889f58d49de937d8b6d2c876a96130e49848b89057be4c69511ca6d3b08ecc7405a9527f749b2916539d19b878b5856914f2f30ba564cd9428b7ceb6896b4e14531ff8808e3692d2bed506b52ecb7d7b995325aadb4b887cc208e2f69ecc14dd6cc1e047769710fa362bc26cb69cdb75fa37cbed7ae96845a52d67d4921b6a5faeb87942a52e175bbe69c4aaee53696b178695207f298e36ae352eaec9fa1234a2457bbe93e1ff284c66eba2f2a57dd2d53692bf62915c5844784d283f8a02c2d5458293a46c651d96930ca645b55be616d3f6cc23ca266021fd68cdce213ee51dbfa25ba53570b3a73322c37304d10531d36b5586efb4f9a1284f9a1b54d5348f36ab893f730f16fe88b34f270ba89b8687efd22d2baa24b5be22dd5981df4f97744dc362e7)
(br 186
(pk 0 0 0x0)
(br 169
(pk 8 24 0x3549bf2d5544b8c6a565f71b6bdfa0997a77845114cd29ed3b55962b5482885139fcdcd3b0becd5688265211ab2ac768f6a29e9bfb246ad389511496d253cc6d5424be9b15873baccc204a745666ef2ba985f6a9cc0f4d2fb5e33729e26bd44703d4c9a56fd458079fbbe687eef1131b53da56fd0a3ace61ccaf0998dfbb780ad507b6f2fb8ddde90874be718d7ae632d897746aeb4dd0dee0a479b2fd0137c52667be1ce04c9d39bb4aa8c91a552cb69c8b31b6f61a77315c528476d75)
(pk 8 22 0xe6ab46c8344cb5aa9a2d7687e732b839d5f103d4103cebd52914f45bbe09dee1009a42b75a6f4e0e68db4f524ef4869e74a7e14d6604e753452305691d04facbde364d2b748ae510ffe807b0bf534caa92747ebe3589bd30ebcbd0ae90e7a7451de8744c1e3291b0ad7caee975935998c4519a4bedcac2736aaf4c6ed22ba92891383076cd099f94c8b77af4c2382cfad24a6d2cc64eb4e653a59372c5ebdb35a7057496ff568a39ad48a3e146c5bde1f6d08b1cc7f35a736ba5da4c6cbe3742ca7ef5deaef9b4d467d722628196f43745236bbfcbd261a91df77dd360a02112fbf5caeb96ccc6a15f2bd74b0d4de9c66d3b7c26c4f78fc04df35d50262bdd7743c0f2930a9e730bdc144e66d7b6e98c692eb30adab3f5))))
(pk 8 25 0xa69b75dc6dd67d80bf528832594f60cda68ba4259a2c784c369e2bb2c36e1bbe4a92ea51d862b4f0af86f44ac2eb30abad91587e4664a62e9ba13628fb0a2367de1305471f7d233f1be6e96cdf078e3a6cb203521eea5868549cd545f20f49bb8456ef2d844b63b916a95c71a4fb057cba5de9471c04b2ead45e1fa835c731d4d8add77057a95d44dc3749b31be4735d5b1d75b15b50b7877180f368bd29fe9aebe32efac8e3864844b7a78737d839fc95e28269a5b3117185b5d63f1bdaa5f17b4e8a9a6f9868123c0a9b77dfa927edd602fd2ef84be9a35d3873bad5053b5016d0b8f6630f0e6b67eb4e5f610b91e0f282ae2f0516fa48e7152915648aba256f9ab5584b4f50e6a60970a74bec6ba9396577cd1497144772a2f49912b0dab))))))))
(br 93
(pk 8 29 0xd3af4d35e8e5abcd139ccf526db3309cba59b7aa353cef527ce5d646b76a8299b8e114d7cd3ce22646d6725832e4261610ddb11ea73ac5e9cf9bf4da46f9ba49f6d4c8e44dc4d3b7054d1797dab3a3a59a9eda66360744b3e4b325d65f0508b3e90099f6e52cf99b48c52d4cdaa2fef523aa4cdaaa6f719af82ce9223517ad5d2ccdd4e6d1131b03a328e314b8b55c82c246a2f4db2374b7782cca69d23297dd60a9a8905ac999b93db3ba9d68d396bcdfbced32d22fce99bbc2354f59f85769b953a727dbf60b7a3e07aaaf3ab428abb25)
(br 102
(pk 0 0 0x0)
(br 125
(br 126
(br 105
(pk 2 1 0x36c9)
(br 176
(pk 8 35 0x30919360a8ebd30de3998d11fbe47a4a2bcc7552f1c2bfb288e2d60fb5718af16f71b1dc2bf06897e4d0ced24f27fc716ba59193893c7533d16f05c4ae6592a23f87ea3e11288feb61368fee091984893dfd22089e89672d53572aaf48edc604be4a7b5e434934e9f2ef0537d82c2fd717b127da2d529ed3b0b069b6aa5561d196447e66d528dd167166b0fc466d2cb08a2d5258a0a374da3e2b88bc769ed7f0d24223c9d4735bf5de5729e92abcef93e6149d57a49f9d65370c7f3daaf23c166b7eaaaf99771ba51c23dee20b2b9b5252e3d2cb4f7a77a1a7c8fb22cb4915c8dc3447058fcb3ee7602b7)
(br 151
(pk 8 29 0x2ea7576465fbae53c749b54e5f6bccfc86822bf6ecc93ef1dda333f975767dfbbb49745dbb6611c56bc93f6eeb071cff88eb5bb30517ce9aa511f19b969cf6ae982b7e9177a4f7eaf654b57f59671369caaa2f497e9ef0d0883b8f9bb2cffad766dba75b302db27a47a4adc49abe703f0a54fb8fe927b89a25a7bb6a257368d39f87befd672ea536a1a2cd272523c3c667b8c16613728bd558a924ef491e4ebd94c53fa8ccd21ed661dcccd1233d893c27acbba3ef4e67725d5b2ef8ee25707ad0e5eb2cb162f5df04b0d6ab2dfa533969dd20f6135252eda9dc6dc4ecc21fa54929ba9681)
(pk 9 30 0x66f73d7b5f24bacb947b5ad4525f67448bcb6531fcaee2e1a4bf46a761ae59a9f8d794d5c2e367230f6f0794c3e9d344cecd7a08c9585a2dbde63a0ee610a0f6a055331d72b4e5a5f49f130ced43f4a131877a9d61ef288516b07d2eed20b36b896b2c5fcf471a27b3fcfb2d5d92b2cd7d4ce1d9ffea2399672b3b51a5af4e97c1f356663a45a4f99f083e4abb396bcdabd659446d3b0ee4e619261c18ef6d6ab5e3f5317d7bd4bdfd08e97192ce95cc6b0930dca5a537ca4fbf4beea2644c2288dbd55565a8efd24cf65ace4b14614bba41494a6d4165f116d3b0a259b89a7cb36bb4bf6a41f84644d4911b4ee54de87fb7f586e6da5ad790d536a865f91abdaec1e2f9aaa91f9abdfac1e116d33ce2a7acf1ad2da53b2a74d4869e3b694e29966a17e75a7749b5d6cba95eb8d83c3fd5454a11b08f823678312e4982aa8b0a289571b8dbb49b5a8bbcb486bdc84b05555fbe4a6d4bee5131efa9edd01))))
(br 105
(pk 6 19 0x44ce7ed5474470fdaa7fea35e134f228a3fce9d33ddfbdfccd0e3b0239cff5b88efe8aa94e924ed476d2a788bfbab55b52765afcfb778fc5ebb7ec7f1f03fc726efd)
(br 151
(br 135
(pk 0 0 0x0)
(br 129
(pk 7 28 0x19c4a9a260adbd6a748e61c5afd2f74d3b0c926917847547f2e87aa4225ac39ce7f475e7572ec3fe7f7024f7c343b66b0d3656e3f7b044066b0d3b05a49a5d23feb433b5123f91b3931d7bcd3db3c50612375eeb7399a6d2d95c9abe0a1fe1aeb3ddb2020f1f00b0f5)
(br 91
(pk 4 10 0x613f6acee90feb511de39262d5771bb)
(br 81
(pk 8 28 0x6c8f6971fccd3d2d3a05e562c3f2691f59edc249dd179743c61bbd211bf6b53d01e9b76920a513097d358b4929ac9751e37dac72e12db2ca9bbfd18bfd30cd1721b8d998dd69a6a7a49be43faca4f9b26b397b30f51ab0d61673674e67753504f97571aa5a724c7ff1c11f590d1784dfa49965d253338a7b16925930c53fdc8d3a7b9a247eb61a6b3917b827b7a597426592f94e1eca27f3f57672d44f4bbf8baa68970425bd8bcb29d24dda596bf9b48df2da4a69ad47fa3c7be1a9d5fc513d84cd67247b64cfa75b875e7764f5a733fe9e966a4e97ceba95559c69c34fc5fea33f1ceabadb141119ba4fa29a2cb9a0f2ff763f96cf6c34da66ebc4358a74dd03d15756a77139351c234cd57)
(pk 9 24 0x2ec49ca234f767ec2458f50e976e412dd88d23b39fb8a36359dcd3f637c5db0c967e8744a5e3373187dc4ae3f91e6b0f4ec1f72ccfdeb03ffaf1cd1768f1b3ea548f5f29735bab50f422c4734fc94fd5f729373b4e6b199e88e75a75fc71aa59dc5fa4a6b449cdd87e7f3687fd609b53b45feb145dcebacd4be0ae51c7f766e2fe911e26b7c9a2fe1a467faa46f89846119f84fae28df0a758797f45e21fa2b55c5248f61a94bbea922d86a1211b0c265922af986eab94141e513910e91e11b23edf373330d27c1444be7a2f69ce7384661a7ed42ff74e48f0ff5aaa6d2536414765935e9073f2cb2ba298777a8bb344d3f756a8a66c24a2d9284c5b397da090f4bf69fba8171693e8a7a0b99e87c93fd987a407f57b4fd89a24be2fc507cfe614a74a1bf269c0f3d26dfcc62f7487ae933c25f1fc0feab24d0faa5149ab2455f1ae107fa494cd276757bbf7)))))
(br 161
(br 66
(pk 6 24 0x168b70b4f6a2d53922eb3a5bc705afd5565fe83dd249bdcf76dba93f7f365a77503f89ddbb3199a4e87)
(br 91
(pk 5 14 0x11b6baa3497cda53251c66f9ec3dc33dcd4f5d6a9)
(br 173
(pk 6 22 0xfcf1d7a4b6f9b5ca5f3187fde2f3d0f6ece412eebae2d6378e572e9e6e2f9b4af54238b74317c39a8c5704f9b9c605c277ea9b292b7769)
(br 163
(pk 5 13 0x1ff09ca239be897ec0f8778e3907dfcb2a4baefd)
(br 195
(pk 6 22 0x1c35dc4be4ba656121d0f368a5243d5f357f45e61e93f66ae92b83c5ec2729536bd351871281e4ad4bbaa9b5ec471b6297512d0d145e9b5eb083ea46d93eb7)
(pk 9 24 0x268510f75d4744dd9f734b964d6a72c9aeda8d496cdc9ac26fa2c89111a9f918b53bfc16da08c8f69ef4392392c256ca28c9f0f55783d0eb09130ee97989693386449e889efd50fc3dd28747b871abde72be3b994425a2c6b552aaafee1a5ba43769e97052f9b4f7fb36570d76fda39fb1ee1beab86fd6a2f1cc1111fd473da1defcb3ae4b912f83dd2bb88e11554bf14c7745b11452308b55e9a89f90e3f459146e3a5cb866ef609baf09e6e6e80bdec28704fa2fb94c111b2c382ddebd62cf564de395db5c34914975d6e94d97ce414d94fb7e88cda2904fa491e8a872885f8af76867db823fd1e05b651a9f9edc321db45272f1e23ad0d65c6a7e5a7a58a2458bc4baa8abb6107d4845ad6a83f68365caef73b57fabde269352ffa6a5722eebdcd0d349bee7bba4af850ef785a7dfb976edde474ba6978de3be6e76a32629d6e7a44ba6a2fd433da15e39be2f07afdd292534d9f26f9e962feb3aeef9ee5235eb9f8874238596727a5b542344b2cf4b24dbf745208d7d355272c1a5d75b559653ded23a49aa469f9149b3eebb8b7f))))))
(br 75
(pk 7 29 0xd51ecfb3fc146514af448fdef6fb9acb5a8bad7f0fb529a1c22f64bde3dc56a2434f76131d3f9fb0b51d24f6a3693e7dcdee767b88aec966b0ac45d77f0124bf782b932fa4dc4effd343617e8449325f7576598c288fdd1ca3fdd454924cba3b3d6a2b77107896872d7e9afc7117c33c73d819a5b75)
(br 101
(pk 8 32 0x351e9fee375470f56b08b6a4d64ebd857227677a53bdca6c61bb15b6f6e91adc527d906a8ec183cae7b54a75c30b5ac47358ece515be2f6eb06133928833ba253d6d19944e477da41eb554a4fa4a2b0eaa4e61870129ebb22c345aaeb8addd29bbf43bd2dda29a1bbc8b84ef613f8298e8fd2361eb028a294613d7b0a376759ec95c97f21a2b77a2ee9778927079cbf4bb27cecd502e1adc71d014dc08fececda28b5e45c3cd0f43d5ad9)
(pk 9 40 0x779371c13167ad4461ed4a2399a28add6e1a4f9273e5c35a25afe3bff796e2345f649f2756f0425ef6abd814eb46c275277896740e9f65aeb5fc7dfdccc6e27f3bcef557f6763dabf917ed551588dc9712e39de119645a882d068b8c26eb88e05193ec16a23d1f223cc9809169eb3afbc2baa96f0fe2883e23c2ae09bdac27228c5ba49351eb64464fbd371ed71b8928a292d7afefa5aaaa11c26e55e83ce49de91b2aa45131673852668e4f6eb6f8df88e309ec52d4ebf9f63b7174f1b1d93d6365823c23f74d922c2bfa8bfc59b26af537aa778c35a0b0f5f61e8f9858e9ecc3522dbf87b7a618a288a48b365d5a84611eabf236a9364834ea761f4dceac2b2da70c9b81f706d127fe4eaf60f7482dd21af6e170c5fb5187d5d2e29b8da0577eea3bf5ac1ee69648e937ad83145c10f64f81e264d8a5b5d9b272c3407dd2417375b6addaf5e91d548a4cd2576478ee720f4492e12b8773675612c95c46724a0aeb4deaba5faef8709b9a2bd22dfd86b86ebf77497bc7)))))))
(br 153
(pk 0 0 0x0)
(br 165
(pk 5 15 0x116c2d384da69d0fbb4af5523f92969b2cefd)
(br 169
(pk 4 7 0xff3f78ecd955b5e23)
(br 159
(pk 9 34 0x75328fc15a7011cee9770466e19764c17a194788e0a46dd493295eb32f5d65c6467b390983d6897a9c2088467e2979ba5d41eb4f6c241b241f91b4e295e83f8827c23c7ed6c74064fd984c3f92f90f7acd2c5c6df7b87e15defb1b77a08f4324ddeb1194df23d7acc28f53d9cad2f4a47d8783f93c5692f754bd69c262949305da405523d77ac48d88dc124d7a419d7b6cc57a129d5f9827275f4b0be4f61dd4cb8ceb9275b96687e26b4bd0f6ab508c78f0e8295c46769f87e53955052b9be6beb847f5f48f6b8d7e32fac23bd49d857c1ed36ae704644f3bd1af6d27d8452e2ceda4e8fccb4e91b09b6d7a0f9a1f6bf860d5f65a14d68bed7b953a64aa2513974c54da72296605f138952b426e5c2118cd3569a9d67198eb4ef430dd552b42844d67bfc8fa117a5ead422d9a7984fbf7de6135748cba82bad27541e67e6b5eb1d0ffda60a4eef2d421ef1c76d1)
(pk 8 34 0x1639dc99dac39ab0f4b75b90ca6716f9b8651e1b2be0af1d7ef351f4c3f7a1e96e7a4ab355a41f6d2f6aa0ffb8d7a724c726a1fef2a54c0f77bac35e75f24d09194bea99c5e0f7111b82d32d9a9d655d4ad2b9edee1f33f7a4e6d24f0812dde46a3ac4bd5309a6adcf6b488704c87ce93b956eff349cea71bac52459ded5a77aeb81f6af5725eb6a6b4433b7da6d50f9a96ece7b99a2348a6acf62dd39a6d5233bcc9f9d432b0d58d62232a6ef05b5534ec6da3d63240dbe65949c26d444be1f54b0b5416f52535573a84cf525a47704f98ea12a7c6fd8b9596d799893c62414fd553688d7a69d59a9c9c31f8bc14fb3fdc48f74a49d8ce6bc20f499c3ef0d943aa70e2397a1fa13fc8872cfa80fce7a02078f8c95)))))))))))),
(br 119
(br 170
(br 121
(br 131
(br 189
(pk 9 36 0x3feb15512b98fe22a3fcbc144591318ff41f5758de38c6569cb7ab3e7dc20faeabbcf66f888fff753fcae1fcbcb76fb4e0c78c398f7b2deacf3efce77ba8dfc7b53bc08625588faa39d7f0708feab12bbad544df07ff937deed3809a7b7ce2bb60ee62573dbad545a73ae7b319cfe07779a916520f650ff56f75f95db602e2d515c62f914e3c931f0525a2de9d948f63cd433755bdbf25bd511dfa9d4575105013369c65424f6ebcb4b80eab38950d97f3fde63fe411bd2e035b80e812bb7c0253813ec6cf3114de098f1d8f88f2881c704ff79986035ac5122427c87f19ff9a1c7ee01d5e45b1e0c6d1b7b988ec3f7f17f8f3fc8f1df5f9027d090f9501c3724328c662b7751ab54a41367f99d13fca711b752f144891de122f9d4befe07edcaa2629d94085e071ff6cce331f213aa93968a7149fe38c5132f4edf36cd5b70132c899202626a67d38655a0fb4e28bfc1febf20c58f35ad65877f334b704e091abbb2f37424cdd5765078bdd13a3d7350bc4cc178c5d9669586beb56eb186c1bc6e88bdee2bdb7d)
(br 167
(pk 5 13 0x31ef73280c9c29071bcfacb01cbf0ca4712f6b2fe4070d9fe63d77252e2b)
(pk 9 30 0x394a33e8eeea7236075582b4ed51445e087831794957db8527df74d3a2328bf6f08b6f8ee0667144ce4611c91dc4c2a20e488d7f378cc651bd347711a5fbd766a88322db7989ecb4dbcde716d9526e0d00f0446030624311c91afc63dfa37f3c65ebb15011d8b80754657163c266bf38bb236cd69ab270aad2178399c574e970bdaaa301cb4de37c0c4625c776bd471bc2a2edf7040e8730c13eb88e485fedd3e230998dff4bf7ab8df6a86cbb35f9614598cca82725b7837d57cebb8a4946a9014380d83402770a86c67de7d2d69fac00e650f69f39462ec1c13e2375ea828dde59aa1b2d21daf35faa37f54b8ac87018de2b22d7f672fe46d7837244d07eff900badb6bf3da5ca375cf198651dc1f7b69c6ca145f296f80a575e51a683295ce0543e599c4cd796839373c0737827d4060caf72a131be6f6bca330db7bae2b921ee48ad9e29756aaac36231be510656ac241426e897ce8a4b4e2880b7c46290a73c17119bc1b0f1276d9514b55d46f1ef2cdb07118a20d9785fdd70f92427549246cff21fc52f911ddb1442603de01f586f03e48bc52ab6d8a2eb7d89)))
(br 147
(pk 9 28 0x7f9aceb0f7dbeb24d8f4781d17afe11f14df1db39b6fae5ff3ddb790c25becf70e4bcfa8d3fd8f35886e2c1a6347ab8760701dc4dfdbd8f3f0b7dbbf7510d50cc757a5c7738d8471ad688a262f365158a7d11a1de6eb9c906d7ab827ff235ece2737f1f4ee39893cd127d269f568bc45bdb2d255641888ff1e7d9d74511ed93272e6de611e68bc96dc71ffbdfe420969c8bdaa7da5dbe3af15fd6e39419f6eb79b93318866f9147aab1fadcdf3ec937cedd5e75928ff9d947609f0523a329aa496537c7e01a09cd44b06329510cb4a5c1da915fbcd7a497e464ab122c8ab5de24cd7211f53fe2b09be8ce8dcb8e447e62b9f69777b069efd56ed458cde18d5d6e3183906bfb6dd42bacafa18fdc8b755f3ddd10395bfef933a8ee54496e2e637c82ba979ff17a4b5ef31dcb2a120a9717c6253f10c6da7559fed6eb1a5ed8eebf0397fee976bde679979ee3f726ae7c8eebf6b8f0f)
(br 153
(pk 9 25 0x177ea48b6bdd108b5f2a19624718dbd7f386518c3e1e38dcadcce6e0fa95f2a297fdde3ba5c0e2b910fa68bea31c687130be518df32a26a5ab141aa622ed3bc6288aa5cb482ba2be51a1260cd797a6878e3b7355c84489b5e38ca9cc935e131ebbd2e3f1dd0922c412a6691d394905fa25182a503d9d5228bbc3b8173fb7c55de549e88b328650c6251b0c6f65e745e32bebd7c7bb7d2832c4f280f2a141fcbc6daffbba36e726a8ae9c116be1f1895365518e573754b5e5183d77c6592cc63c4a13d7d4b5414e43b928bc4369e59408e209b2878261b17e4f51aa94570f396a2d3642f729723a46cd583188d3b9459ab728d09331a98d29abd11a9560d12ba8a8cad5350fcf2fe3f9a8d54960d7ed64adbc7aea5faf84fdc2865e9adc6f69ed220b6fcbc3f9a87bc609cc99abed182bf79fb97e6ba7c44139b9e0ff35b7b0c5fc3dca51b4e5ff54832a4e4057f1e9168a25d509f0fe1722c7a07d580b4e08e28c95af69ce4772fbb2f34d474923f6afcdc22079fe9f08322f3dd4d4a43f4d729c9c6621f9fff3008fb3f1e98b6c50c9ac34346a3f8075eef1f9861720dff0f65e72f1aa88f5de5bf51adff3c0f33efcb2bda3f25675498620f4743f9)
(br 155
(pk 8 25 0x6f2246f144661bf0e3e45ad6d97a68dfe516522c265237f54e28d8665e1e078bca8c66fe70b7331b4b2d5645bcd68a9791b9d94bb2a3a5fbde49a97fd11897ecf2dcc5867d998bc3ecf72b54310f14e5b953db19ee2b9c2b078981325b9321aec843cb7fd57be453bdab28fb0239111e595f28306f1f016707c3c959fb675c57e65586637e0de35fd9e3e43812558a2c1bc943d15a8f61784d7f679163fc75e0eed7953ebe4951aea1fcbc38ccacf3ac38de75c0f939ccb5a438a46515d399f545a6dfee3b1aa3c46ca983c1a107c6d5670abc7341fbf86f2f67c57f8cc94b707ef)
(pk 8 23 0x778290f098ca8a8936903c9b7f18f8703919bd2493a481e467d452a458a3a90de942a767b8c494e5c453b823f9fe38c462880ea266054efa2331882cb46808abbd6e0a7d877cadc43879181e410c41d08d98ae7ddb08f3aacabcbc78515947cc38decb45144bc07e3c7fa82088ca9167f9681c7a1b149559337c2baa072d2518098c3e20aa596458e46fea4a665baf093549522c761d811488c7181faa3d17cde5a07779f8c7f51940ed799c08e6fe5f9e86f751faef9281cc7de11e58820d996cc3e458ae798f3ab3758de4a6f91eef468ec650e36728daa209169a47c503b5e1f06c7e2ba71687c0ecf77b5)))))
(br 127
(br 166
(pk 8 23 0xdb5f76508e2e458541eef14b4e93a1010a2d577bac6f4d698381ed4bf2fe238b52624f6ec1350363710837c120ca7f6cbf021c7de28471058354b3827d09588ba6836238a011183bfee2621bac41b55bccf77263fbbc047c5bd4e2da11c173fef6b7208628b00bdda82e5a189acae358741c137cf988317c9c38e2f4eca6a38c8d9fcf9ea716f7edf55a10d5aa0ff916f5512b9ed4238a40fc1a8a6fbdc13b26d945f8da4c323a46fe452459f21e016a7b06d161260dcdeedc99e5c20a6e1)
(br 187
(pk 5 20 0x9aea2f72e2b120c2e79ebccfb6389e6e4f79c37ab1dbbcfb013e8ff970f9166a07)
(br 131
(pk 9 32 0xf9499b9bc6ce1312d629a3b7580fc3a84b38fdd7ffa9f57112ae417b43f0386c3ff73fe43185f23b14c4bae3aca8cdcff49cc3549760e478ecdf92b70af7e137b916ec9763eeb8aeb7753f11d82e5a6aebb0bada6c7a4810501f4e20c0f50dc8ce0ad3926e512eb80cff1d87f4331036bbab2dc11b0fffb901b4ed5675bbdbf27d1dc52c2fd3e506459881ed50167759f84103ac4f73f939ff495fa8e465fd4307c0ec3c77f9311fccf6e0a2b8997fd63e58466e3fbd95dded55b994575fb4e3b20f135436157f97f56c100643a49b920e49fadf3081daf057288cb8c5e3fdbe7f7cb4ed50ff560d80606c0f20c93fdf2020769daa71ab74b6a21481c417569ded6eef2126dee518a6fc9be7faace8dbaa1dded8f707dee48fda76abaa4e02ef2d3da179ef6d4735eae290549cf9927bb7c5735bfc77125ed090537ce6e83bb0ab08ee6fbbcb4ffeb2ec712b24e4777c9764671a3b04573b2fc57db49cb554ef7b72486c71f75dd5af8eb95972dc261d94bfd0cf960a4e09a3da6eb31e1eef2fc89f92bdda5c297583df32473ee019ce172f980e03118820a94ed9be393b4b836132b)
(pk 8 20 0x623d9c6a38821ff9d5c49c5057f75dcd1867e7f9f6c403073ec8a3706f2e0a70f0c55c37926733a4aac3c3612fd7ce310b9161f7ba2affccce8336f1cd3e49a683c564776c9261a5f44b3dd976ceae670dd69768b3e9aa5c08aee297355af493935ce0ef9d25d432be9a955587e1b0fcff20c82671fc508355dc4d66cac48b188ffcc7d03ed8e52bba39c49c258322c1498916eb2bcd208a88ca86d35d42e0303adc9b565f962aeb57cbfc20f0ae1a492b0bf9c265e97f7a908279d5adc1b23c5eef2d3b))))
(br 109
(br 135
(pk 2 2 0x9aea63)
(br 165
(pk 6 21 0x17e49c8a59c895acf9127f365195f204fdda952945e7bea841658bda76af146bacd3e7bab5e3b)
(pk 9 30 0x90989a9079b271ff951ef38467f6a9f86e1fb18dbc4654c35163d51dca052f6a9c9947b4bfc9c5063ded8f72b6e2ba5c7b9523a2f218d7f23bf983f1fcd951cf7ee1fe755ad18c2604131ef122969b57380a5da9e694f68eef92a44c04b43f6191d04c3e6dd88f157f8aefa0ca3a3ee7d8f48ee73de498cd6eda185076d5cc23bfc83179299f51da3430557a4e46cf79c0e6bc1d1f5abac5133e6a8f0bcfc0f6fa245645b0b4ce8b5e5f758ad845246cdf6991e3f448ecea09f6bc41236292d271c7fbe9a2cb3522ca8f704cfcabfecfa699f5b8a44679898eca7c743f0ae7d162df6f07b8c69ee6a3f7161468afb7d67ebcc9371abc5710ded4180e84d6e2355e1051e5604de6239ff9920cdf3a35a65b953a2fa75b523c6522f547bba8a22369d64da19cbff9cd5848b0fc1d685ff45e6b77b9ff5b9cce44eb7d2ddc5ff617e9a8afda45d5a1047a10dcb4f9848e76f63c7abbf9c8b16ee74c373dbfa9d44ceba88e6ecc6a2e59f329768d8e7ac134d4a2eca5a6ea549cc488c28ba9866e6ce3d2e33f9a7cfbada8bb35892a03db63fce2a45907af61cf)))
(br 97
(br 82
(pk 8 26 0x12e5da1f3d4f80976bf3fa3487cb24ccb4791a03eec973d24d2c20d3e8a15031dce5c31a5eed145e08e47bfc221143ee504c3493fff53e67b1a1a215da124d8230506929ff3f8a72ec966bf4cfd33924cab2dff1d1eb0e7520928df219ba18840c7bd519249699a1968ee7dea8c991b49f5df2524dfb9dc4452561bb10818e73d88d0c971a7fc69f7693e434950e17682c65f9102eb9b78a5340650706988bfbb334390d105620765a48bd2e504971f7dbbc49f422fc050b4dd1492533e5eed1a848451e77377a0ccfb1e0743a4fb2c9346a124aeba64c1e47b413da435a7b82fb9ac4ff659f53493683eec34ee7b64dc1304d0d72909ff9ff41b6d8352ef18a704cbcc31ddd7f3)
(br 186
(pk 7 25 0x1d56266cfd733734180d68225968e76d080d49f20d3365a29c6352e258ae79e3ed68db42d2d71c88a198cfa5b6f2faa8a5cd2de3ff83ccf29ccff302d61b3fda3ecabb29ecd0ea8df8b7977e312cc69726ef3f76dbab3a29298cfb337fc1e2af32dbf09b3c5bc4b1fedcca08a778c149ba1a4d3b)
(br 103
(pk 3 4 0x87dc87497d73cfb)
(br 96
(pk 8 28 0x6331e5161aebabc08e7b38f04619b7fb7f43141a3ddd94527b42a63544479a3091b7feb1ea09c5d5a58512de08cc4961504fadbf682023910c5821764b15429acf704b15a4a8d18cbf42d7a6c381d2eeb21e2e8605163c237fdf9f3c14258698f6f682cb21a608e3051481c931146c71225d934470e7fdf9b60e53ec1318136f23d271591b189681cf69acb682633047d258765ab26e7597e4bf3025dd80dfeab079376798de62dfe3)
(pk 9 28 0x1c41bc1e55e6206fde68d0c302cfed08fadd103fc62587252d788ba9cc360dd637e6ac44f6546dafd31955637aefa34391fc3d27194c305387b5e84f45d69ab1212c1e98460f0e5da51049b173c3fffd34511941ed34249554f9eeb589468d282f68872d16b4d85c4bf767f3db626080d24c43addb5e8d03a1883aa2492d752a5d99fd556c37399fe31765dcd4933c7cc25409415c745675880f6f6f14ff12f90d1047d92c50c3affdc6ec5b0e0ff980efc0362aa22b26c6bc62643a359c06cc3dbb6bb618af728a91d1865396820dcd5169cfac2d337c548d96b0698bac29d8dff3e43c29fbf419dc424021f305a0b1e0749cb48d98df98dde22e8bc783249dfff130c42889aa9dd12d3188a4ef18a7ea1ffabefc63e602392c37b081da6ce04fa2439bdcad7a12288e328da737cea439bc296f81f092d2ec7c5cd0eac46938278413d372208ae78bf67aec1eef78dd1c1b33fe199fefdf20bc38d3ce7fc1f24a0813f5822582ece8daecaa226f18130f3ff9e49f3a4f8966663ead1a14eb45f98b6e1c13f68a9f477ea0c5d77e7d14378dd155399897d710e6f0ccc7a882035d98364936a891d0c69f78ca0b1ede841073c1f9af311b42435835513194197)))))
(br 101
(pk 0 0 0x0)
(br 169
(pk 7 22 0x1df0e43879c8de459f4d59f4521e490f3477b67b9f88d0f019f62273567bf126e717bdd8b289887f74d45104c62213cf1345f338785c5e0aeb976d4fa049a7657db0ec7eef7d937072d)
(br 91
(pk 8 25 0xa5d75e2acb75976c2eb4969dde0ed31d924de0a6ecbb0704703d8249f69372483fa49f477b660bad9c1cbbea5df7804f8bcd5f2eb7076c51420ad3236ea7d9bce4f1e5dfb4db1f26e2ae42612577d12efe41735ba9462372c37e51a1fb2e73d81f24b29fc21d0cd163dd2f6c3db96f71db3b58374982ac47244cbd79f6433040cdcfe14bd8ec46e5765f8477e7f7e94638d25c8898cecafb5e3bbae8d67f93132e4e3afd5de295da8472ca459f43e176ca24b0edf585fe75da4a12eb7049396f72ca231ded8384e1c07572d)
(br 73
(pk 4 11 0x6724ff36cbd9cefd30988ce5c40ebb)
(br 103
(pk 8 29 0x124aa255275ab43be4460651b4c6891ef344737cdccff92f711853edc388b4c542287571250914584779b9744ff51c79b91b0511aa4827b95c5e0a208ab324e5b4ed51984b7fc4611209fa438390c26f72b8ff705eecb1bcac91440c7200dac6f09f117b4ed5170c4727f9987e1d6807de3339150bbaead09a8594ae2f69c0c0ef903a51c5045f2842f9e79b88895c6554b3c2e6a2aef65aac479f)
(pk 9 27 0x431470e086411577a17107c0524956ab4ecff137c0a7888324fa6a01e71451257726685ac0cbc5adfa0a29127e311bb15daf51c15765019785d94c41532aba107cd228ce1dc7510881e6c9870ee7877c3a11ecab3b1e3f49d52b1335de9818b1e7f427d350b80d3451d0e76863f4519c9ab04472ef5fc5a19a8ca7fa3447e3c3e49a8e842af5e7f508e594d5621f1ee9e21d42f60349d17afc843a1117623f9266d3492bb901b5e2acf0521d2739261b927f4fa6a3f1e87c46497b33699fd15de6f2ec422ac7c92bb3a1cd04cb45a4eab2fda8b58067372a17fa851fe9321f437b0fad0fa9ad24f6be3a498c4ae7f153d462cf2124a2c310517878aa6904e2abc1ffb3c1145a753e3f0fa8e6ad33dbfac79ecec95da5b0d10c931edaf6ff706dec7b2dca14508dc73847522890ea30840ca87df715d0b0bae66144aa2a8e4192d382b3fac11e7b33e1eaa25c65388c52a90a6ec3f9efdc9b63259ed0c5e0aef07))))))))))
(br 178
(br 135
(pk 5 15 0x26612a9ab14b9e53050f65cf78d0100b9319161b6bc6f)
(br 147
(br 127
(pk 8 27 0x5946f391dd2e71b0b8d9fe594b781d2ead19564c72a91bf5ef3175e3b8cd53c44b1d85e6b26d7bae57869678eab1c69d96fc8ab4b37e234b3b7fe6bae37f292432e169d082b85c6cb2896b2638de62f6bca423d8da5d524239e20748c39ba6f8aadd52f3320fa8c8bd91c8518eb778e5bedb547b2f2d28a115f8c5e39e3d59afdcf723cb5e3aacfbf308324c7ab8b1725bc4639bf740aab970827e37cf1d6bfc63add14b47e7bd5915e96d501d972acde1051e717d95ce1bc9b145e32b5e2087c8b28c46925d2be1389da98294247562326388a1d1d964262f4481c6f4511ae92e5d31e2ad2dce369df4e2c22f2b0f1caa35ffc33b6049ae63bfc9a58979c8b28da72ca5f72886f729a24561e31c0e97ef)
(br 121
(pk 8 26 0xeef46d8f659edc125457b895a8fc7db58fb5489a9d834f6137b917640f0c45be2575579ce0a6d1c2b5915312535d0af1825cd3b16443f30abcf129777b1e7b49424db70566315624b2baebbc6b77d0848afbc4e262cb0535047d5e2ae0ac527bf9a5fdb88886710abda5f12826aabbf35b1e3d7dcc1fee31f34d649422b351110c1d2fc42d60a0e11ef17ed62f1582f9ed825fb8df34b394b96876696cb4bfbbbc439a079c96b95836e964bfdb3959c55ded4637d11fe6eb8637d6b57)
(pk 9 34 0x8284f7399a2ac7876df588de28846a33de27c66e7bd4846a90752726c3a8e3e878a3f13df8d9ad27ce6721edc97786772382d6229a58a2c76a3982d446bff84e49b71788f5de89f322a4e4411149c20b1f968792d3828bca41f9db38dbcfa6a288ed0bc736ec4fe1df78822583854c519466e1331886ffc91ee1993b651ac5aad38acfb0ef617fb65486ac8721ffeb4e2b126e7779645e6bdd754b4e2f2d87194522b1aca9744c07219aaac417d9e67b9ac831a178eb9951c76cb150cdd4535f240f87db2d4a3e9651125438112def37bc9327b92cc643f8e23c1c7dccfb240e20e7163ee337e43f78d2e342ab55d2e1ff2e19968ca5c3eab46dde0aae44b61592c4ee6846cccaeef9a2b425f8c4476c58df82f28ff55eab6df8c71ce8d216df98ae6592c5571167c736fbf78c141451fb60258cbff917c57be455710f2feaf43857b6cacce574a5fb94441457e624e55327562cadf7b701fdc8a47e8527549a8828d558ae716aac5eef3905299d83c153b7d89)))
(br 151
(br 121
(br 100
(pk 8 31 0x765466c969f69ac1e4a2af65f111704a184b9e7da8603b4e4a5eaa73b9846e38eda09de8348a234705e23c535a58fa6b7d9964333d41042e457881d1a3bf72fc86db883443111f01c2807557df8fc7a22c23988fa71330defa46d7845a9c738457c7d356e6aa77dcc511e9dcc15869ed6790e0ea2b08e6f8ed1a3d1577aa9fb22186188dfb4b953847a1d963b51ccc0e25efe23d450f9419930fc93e43c40eed27fa4eb13ec8ad623eaf32e1cd9468579f4a8e7bd54e3efee611288f443049349ac5b973cd60a6a3eddf9c45dbcfccbd79be4d2ac34ef3d0d77e1e538c36fccdc45e23ec41e23611ccfef188d2c866aeb9acfa773571c80fde7c929a5bdc3de310978a8b784b7eccd3ab85eb28288b0df3)
(pk 9 27 0x3cc1a90c3ed6f612df6b116df8f5d907cfbe20f9780fb05d725afe2a8f52ee22f22423ec43a38d612fcc5517a290a1dc4ec3f1129c6c8fb69cfcf342350d9e63e09df8a70fd62c63cc36cb3b07389f63ec7d627bad110377e14fe630412977f88eb6f7b90a4ac80f6e45382ff199797fba3a5f1253886c67e67073cbf6a0fd1f9cce5a23f826a8460954097b8a7352567986e8241a6fb3b2e69dccc66725b939539e6dcc4d8ab26b07e44ff6de4225b394f75ce255096c6676af307b0d2de0fbeab8fb2684d71dd944bcf0d5faaf03a14eb20724f91a7e6b3652ea39f63d25971cff3ec0fc12fd0e8425965f25e4dd44e2d3908aa8e3d4bdfc2581d8d0d35e23de6fb2c97dd7096f3abc7fede5f81e4b635b8d7bccb42591e0be5cae3ee0881cb787c148603bddac5935424539495df43a4dba7f9add73eb3dfc7f8c684ee67b92c7ff9b9310cd6eb97d5cc4574d087a88c17fa8eb70aa5fde38fc9ad6e571a95439651a9777829827db2ce562c715ffc91d2c8c6684c14d5d9225d10f0d0552f0509adfafed))
(br 109
(br 65
(pk 8 27 0x1ee7b844fd627d9ecbab7dcfa6aed26c9f6cfc92fee3b2dfbed30d6b210d51e2a258b48f8e359d8237e464c17b26b553ed84b3043c6b29c4d221304854f760ab9342a07212b88bf76cc1e4cce6749f1d757e9a4691339788f619ee722f258ac62b9081d11549b983ffe78e0530df75a057b02429f6cfb7e95c860987f4476e3f72110cc102476304962e629c6b635bbf6af0c32bd64cf1d8e95cf1cb780d30a9e8d151b24ac1afd1e8abb3144530effe472c622395de5cf084e739b245b5e8d4969c55846a76696576599e282b0df3)
(pk 9 29 0x6da3a45154776f882bc73e938dcdece32e8d11d073c7fd11d02236b40699dd5df548cdda6536bc9b14d5247604afc89348eb04ff92c17f8ec6421f9b62590cd67d5710db85d5a8a7f9c4225d335b4ee46d9d9698c72d3a17041d1ac8a8e9ed7e37198873b8db4e0a4a6bf3249a9cb9f5b91ab40e5333979c912db7d5d19bb4e1e67c1fe2c63ba78a2f54a34a9c2d3389518dcbd9210b52b516dd26b90799f09a71edb9549156916c9934cdcd41ed3cf9e4bae8034cd686e0e064d7c2f6e6ca885fb6027e95dac93e024b9f33e3f5d179997c3cf31f9e96e51d9166dc569cd4cf847a610114512d79163b69cd6c98e59e782918479688c0e1e92de67e2fe6edaa5d9210d52e112878f38b868229575f4ecb895d6f1a2526c5017224f83a2e71be2a1f87e545f0e9e666e3e87b4ccee40f4a630f41c4495396dafe29170d662d6d8a8d6fa6ad385f7))
(pk 9 29 0x3f03cd0ac9da64d027db2de6d7b3e038fc6f62f09149253764465728c07446fae43be56586fd7c39b64b52135c9db7d1a392ca5a5a68a6f9f40f747f92ad7783c2a8a87c34a92e83dfc2b2e4395de6d7bbcb4bbfc5083fb08ec8b0fbcdc8e56154969bc7a0e4d72916a92de9390f9643b975e43c531e788f22cbb51c92851af67c7078895fe892d21bc38064fb624edd481bfafb66dc9c0fd79c6a4cdc4903cc2e41f6c5510e3ffaf07db01dfe5a7c721e4e0e90fa63f03dbeba16914b8aefbda6fedf780f147a8d2d185fed79ccbe70ab5ecb69b5151c6f2517909be7b779c8f52e2345469687d999d9f4546862028d22ad305e3d5e2118b191a44abe5c8a3e330be2f9957908df0e714501efcbe2fe761a67020a87255fc47998aa35e607683b7ee162df69daf9a1f7c9370bae0f79a99ca589fb16fd9cdb0fa35a7154be1177f394687112bbcf0699846e1d4f17f9c57b0bcc5e2a941125f8ccf7fcfb7)))
(br 131
(br 157
(pk 8 25 0xba18afdfdd49c526303b35c99c9662d9c1c1d97ae15f09470e5516d9bc63f646b2b269dcdbd652eb32ee9975a8baaa336a46fc68b2acadb23a8d4b8b2b4b06de371b744cd7c1304e6f2ba9cb2eb9579dc595348606fb2395423cd2bc3178edb333955dacc2b7104cdee766d855e2e563952fc6bff8b30ebdc6bf1c2af749da6519f93452329be3f351bccca3753b175278cac478ac1c77469a647c385626fa0a90e6df7e5787c2ded2c0e8d119c8e37d77d6b098d68d55ebfadc962ca6ddffb84b590f)
(pk 9 29 0x350aef1cf75a1b165f36602ef4d1c651f8846b277f09b4cb70d3c099fb76ee55447e5885267db8fc65ff86ee2fd79a4f9e3b88243f0a258d9573d839af4780eccaa202b4617231f5e665aa39043fd8e2a023f0dc1eaa25affc9c8d2ffaec2895d35e574c055f9fefd705e386ee3b7561576e288a5127b104377131cae02236d8064ee40deacf65a7fb1ed30cb6ef1c525415b7a97e8e2c7bcc13aa005cb1ee927efbf8a93ddb67fbf5d9dbdc11a8eca14ec693950547546fdd0385782bfa22aff7238bff412dcdf7bb8b5fe615e6a1efd5f94e66bf91b7fdaf34b7440f2d020735fc44239b76e7fd5c7fe8236f635bb8b047b012d71764fff72de1e3df897e6eb97cd6ffbdacf8b55c7205b67b5ba35a7a18dcc2bee7231bfdd70a15ebf318097ef37b1b8e4893f7c98caeba47a4e39071c878244783c5408e2dd7ac999b432fc3751c517cb0bae7fa4eb169ecf83db6d56fb4c60b530db81c15f7e5958b1ddd707f996ffb561bce713dc04721b778bc0dffc092b9acc10a2ba6e646c8741ccf6c267b8dc0bfae1b77dff395615c1e608afb79dee721b154bfdbb2d2fe38adf463c0463b4c1cae2587fe099a4ea3e72d5baacb30e3b))
(br 81
(pk 7 27 0x825fcbc2086f3cb4b8965150fc3cbffe97f3d7794608eff74ab378c40f9cf6b7448823d77946bafd0dcc60dbcde3e76587cd71e1bd120706ca30238f75e0a23797f315d31e769dded7b0d3e87cff723da2a69fe2f2e9565b0d6bcae06f881cf3559ab5e0777964fb2b8fcff970bc8252439da340487450f45436c73325)
(br 109
(pk 7 22 0xba55d171b39053cc3fbac70548ff7ce05679712e8f7f8d586ede1b977fe1be2b3a26395f724a3a072990ec531f578d6433eed8bc72d39a78a45b4cd4ff6de2b9e09bef24a8acf76a8a5367bfe7dabbf85f105ff2b9cbf5a722efe7d61abf0f28e9457028d33)
(pk 9 31 0x134d52e9758e546f5baadaf3de24106273da7b74d144a3105fa45b8bb26387c6be6c969c46e46aafae9c8c72bc3c5dce5512ad387c08c7db9275d638c76abae0eaac2977bcdbc1c56458acd038236388352c5a25a7396bc3ef3558dee886eb7078aca305c34304476ad52d38082fb88c3e379467d94d6ecf037ab0be282ae8c48a78ee4375d7155e3d24fbceef3fdaf03e10c36694d14bfce8915b1c2649ff8bda70dc45f403c9558a9f7451c6f975c7a37b3dfaba7de777e9dfcd45284de20aae356ef798979c03955e6c79cdd10514117fab8c715cf2e8dccebbef7f01f25147c947f2e5bc6998a6390fe638824bb692573f51f9c3925dba967c4b6e31d98ada7199273e11c8099c3f4c7d078999c2714298131cec3ef3b9414cd85a6a94d26eddd2a8b3ed323daa5e391cb6c058e4a5712da607dd61335be783ff39298d960a2369da68aab0f985f56266b77247f8e0dec7038aab1ef0039c8f5bb82668ac72cbbc3714946c2d37fde3cbc38c34c7171d52939fe7ddfc2b9731ca8df2463aa37788c97778de5d63a251489ab03e733e9b3c958f3346b5)))))))
(br 186
(br 58
(br 135
(pk 2 2 0x279e1b)
(br 105
(pk 9 35 0x45f72298e0acd1bdd1698861715fb854fb977fefe1166671b8aabb888d2e51947701214c740a08e2951c8b30ede8930afafe39db11f5699bee2f91042d35e292a66e405ea7705caaa387f63b4c3fc4e70cdc8a2237bbfe97478e4565f13424525cf6458aae88838472cda6d53a95cf16e72d342f1c7ecb4b9ec4786f3e670ccab085116954de33422965db8fc1bd6b1dc42db7f1c376d819ff3fe7fefd5cc5b967bdfcb25fd2e7fd8e0af62fd8e3faffd732e8efd3fe7b4bafefb711988569f4cb03f1cbff267fd7fd047bad0d98f2fcdee25deddfa03dbabc6befee2cf5333806ea552ee24783672282074176d287da4eb1755ba3dfa2a8b7427d3eeaf2dfc746a5cfdf71cbd99c8b880e1c42678ab0db9eccc3d4a6df266b0dc5badf1cbf92f14b9e39ae642034b2b0a697c8a5fdc172f899c59e0dfddff0d9842e036becc9536fc4a9a6185452ed32cbf27153bb)
(br 65
(pk 8 22 0x329584aef77210db8e7a8e465294c739f765db3dded5212bb4f6be1c4acfb1e6b1e8fd0e1ca5e225dbc6f46c50ad9f96671975c41211a294a68d30c533e6f78e2b970649a84aecb698ad57b94543be81a6685d29f4bb02ceea39422137952dcc376454a5b8b914de4bbd8865fabbc73ecd63f658821987214787d2a0ce76fb545267dc9362aa4410d87d324be75abbf5f72cdb92e642777358e5edfbb799dff6fa8e5bbec97f1c972cd4bbc84c7c391482d78fd963ddc4aab968189a0dbae38d64d14df7c82b4f3b085c0da16d92f5236e6dd99f3c5620dfc2b33a51190b541b4b8aa727bfc94c773e6688428b4e59d0e1585028dea625bb2b8b73c886f0554f5c720a9943a0df17b9967a6d82461a69062adf85684aefac7)
(pk 9 27 0x35e2682ddb94569b824a6630d9305323d4693408de589da48882b8ee3eecf2c55cbf6749f4237c8f753feb1e11aef85686eee4bb8514f6e395fffc106eed6a38736e20becbb1762bdbddcd67d9280b1ef1dc80d1a3dcb2fea390c1f4178bddc964cfacc679e26914210d932b3bc5c7ac722b2c37908c94da64ad3c53250567106d631c65f67f2af11f732d7f9e72abb90290d470fec266b793c3976939f59d7f6151c47a4f623d7eb543fe3d1a421b0c747a6bf4058f18efa3925871c9f508412169d96d343f791a1b26dd94cbbafca79caccc31073cbb8a7299f445345798f6b3deaf05c2511765dcfad5348dfc47205a796ed3617123d8f05765ff51c56b1425dc4628863430f395cd6bbe7e7cbb4575c56b11e80bdc14a2f1658f4066f8a221affb6f1cccb52e22c8b9ccf764bf5c5f145766f8a5a7256ab319a682a34fba6cfb3c09dd829167d67f085508ac365ffbc6f154157d11e1c655122e5305571178a153b927bf8df15ce2fe57540420e3c710bb36780be57f15f78565c1de2a5ce2fb26aba4e1765916a40c2a840a4b76c73f))))
(br 166
(br 100
(pk 8 34 0x196158d25362cdf5e6edbc1e71ce075debb29d50c2a22e6875ff0ac392b05c1e5bca75eca4a2abb453c76615d88e58ef70042b4253ca75b94d62f77461d1c55795ddcc25cc0da497c737ca7bcdc15a9e2a22aff1c5bc6b2e65362c2a2ae63c729deee4ca374562af7e211c2b618d6833a9c5ce3a5797194d8b6defa59f4b53ddef70c257b6f21a2a7abcbf2b553887718d6373b98069f1f6578c83571cf1d682e4de615130c06886fffc8551573158fb28ef95d17c8de7b252991)
(br 188
(pk 8 26 0x358e436bffc8ede3ffc86ba2359733c7571efdc286a54461f1cb79e395c544423bcc187fed61b438858ebf8b78544ae7f054e57a7c5f973bb8e8dfdb857ce3691d98482292ffaf33edf392fc54842a22beecc718f0e5fdddd1130c99e1c84891705d0f843ec643ae4d4f8aeae68906c64767b7caeeecbc72209959e39423bc71eca196fc6c8b29fff08384f1c6e2d2b0cad62b91211ac8321b4faee538507b243)
(br 86
(pk 7 32 0x2361f6e97ca8854e090f96aa8ffdd16823b0dc23caf75119691bb70e5157fc27657ff9371f9af592fe830a9d5792c28604cdeea7cc61af1192e73452e2a45b57fef71f9065199b1c31d596f155d9108e12c86f3358ac538880d)
(br 46
(pk 4 10 0x16f31c65764b7fdf2024a7798de13)
(br 174
(pk 5 15 0x2fc8d83672ef4b80a9f764d63b12a6ebf94c6911)
(pk 9 26 0x4ac25bdaf31d025ee45884720de62a88c26026ae2ab55280afe3b617bbcc3b875fd9d9fc25c634b55a62a42ef26fe38b7916ae63c722ca326ebb11a34869062a98e4b29cef6112b1d761707fa8b7874267bf8428f7798ec76fc4bf212ab99371051576518a73ff0e3b18c5d7f6b30cbbe7533aeefe4b37c0f46cb234984a9b799c9634c4984087384ec349f6534ec2378ec9b85ddee202945bc872fe2e11a6e3ec7cd7e599684c312dd9161b83f5b8796e959f7267b0df3839bfebcdf2360d8d23e961e6bc379c17286f74b9162360db5e8a4a1f04c3cdf54a24b245e130fcc1d8a9cabe399d4604f390a1dae673728cdf1a486bbc9baec32c70d785122e143f1adc5fba9d77dd909916bb0bbc7ff87906fc8415f86387bcd0846d96581e79b1f1e1f2fc5cf37c8d253efe31d4671ec9f2766585fcfd9f1337cfb30c648c23e4c8b0f8d73258d2974229fc70482865041b28ffe78e858caf10faf37dd4edbca312a1c8b21c23486f4b9be7376de3f448d24a7f9b2cfe70ede6551ad8e9f12976424dde6a90d812b714ef18ecb2ec9acecaffc73c710ec3e393729c3ef721a419ac552c98e5732de2cb0d98f1c5c84c743aedf2636b9bbca337c5391))))))
(br 94
(br 100
(pk 7 24 0x1c999923c7a6fbbdaafd63c573814cc1bbb1da297fee22f32b8cf95c0b76ef1fd14375c711798a0df8de642ef7b100733777f0e5de640c9a32c0f17b95cbf2b1d916668aea1f5c7872feac2a660723621c0eef711c7611c077e2af3108e439588829fc726796154d02c39cddf2ab33bb0df67cfed51505658ada88a21b01ccca08ac445165bea1)
(pk 9 25 0x2fd560ee289865c834f3e081d0daaccfd6ecfa2b8b9fecfa1cf74dc761f1fe33b90529ba9f5762a5d9443fcf87ecc363b1ff0e0d67e8ace3d67dc10dbce5cb71f3275168a812f7112aeddc46f2dc1ddef3ce7b438ccec663e9719efc0e660b762fc57d4faec9645d08bb3dc7fa3db96ee6e6761976ccbbab00df43ff3aec56cb4ba12ec7cb2d7b3b4e2369b0d85aa1f6599673766b33d1d9f19ea7fc61ea295dbcd09f634d8664e6ecf0e28f6e321f3581cb5ff3eb396e0ea1c2bd628fc33fb99752b8550856ccfa1c694a60f04dd4bb0a7d298ac958f4d1db3fc6c29dda6b3897ccffa386c210513f1ea2b3e64690d8aa0f1bc06870fc485d8acfa8534954f8c95de6677ddb9ac7e89173dd37258e4f32ffddf373edfa558795dc4ffce3f190f9564d5a97765e71432f3073dcac8afb7f065b59f87e64365333f7e721f15ba8ec2e2aa1c9b81))
(br 42
(br 82
(pk 8 29 0x3d761b2d105e6611c1c8f77835afcfd0e2a9ca273a2bcc05d46de5cd294f92c2abeb1cbf98ebb23de62099bb4b2c3ff937fddeb15f957885a557fc4b7981222760557f99a2896b53a1c0e3f85dfe9728c46e5023b099a1c96ed1a7d23dc16834f886b1812ffbbcb6dc17358e419dce0d7cff4228a4fb3ef3682bb358c78b4f9294fc694f6c6d98e9746b8afb2a2434ee62a9154de32dd8d651ded445503b2c4134b3ecdb87bf107c48c9bc74d6258fcee6eb9951d0562f31d964fa5a63bb80954321937)
(br 40
(pk 7 27 0xe2f37b3cd561b26e7f8fb874abe683268d0110d2e2b778abc1263aede6d623e24a8d43a5f810afae7735eca0a21ae3ed97ffa746dc4b36cec6ddf98e2beecaec82b10d9cb794c774d2ca0a7d5ba1d31f8cbf1b8aa59)
(pk 9 43 0xc73fe5b87fdb3e3ab10f39b8ef5781d1a9731973874551d96a54ef19ac56fd010aa430dc07f1575159b30e957c5bf798860929ed8ed2a701251433c745bcee6f197312dae6d043720c552c98eee087422dec19375db38c96afe0263b59a6a9cdb5054f89ac1afdca2a86e53d6e9539f44625964acc60682361e6dcd5d9466fb5e8a0a95386e1725154b9bc615e4b31814861588606b1635a98ef79b858cd79acdd94307b603496fde331b730d221bfe44047ed8398ca0b412e62ff6ffea3865f6b11ea352e55f6eef06c765afd15404171ba9f39be0c44d2c4b29e1a56429edb2df7657646bf181c6fce47642876594f0663d5e73731b5d9718ad76511682c594fdb78d62eca9f3186e418aa25966ee1433b9655f0148663016da5d7f26e5057777b8adc44dcd7fd70e3b6ef468f52ed041b30c565afd011d96512dd72e615fe30dc550a8964fa23b8c5baf8288aacdb3787ec6085af38be1b195d8c71778d0e8897e095b8965410dad7e3ba51b62e562112dd7051ddca2bbf8662e760dcbb8739daf3300dbaec957f6de63b965069db0a61bc62efb6091e65be1d01fd703444c639614680cac5b8794f11258862a937ea33ed6fbd1)))
(br 82
(br 135
(pk 1 0 0x25)
(br 80
(pk 3 5 0x17f5944ca661b93)
(br 180
(pk 7 24 0x1ff17dd71f154836d99dd42ad8aa56ee55dcdbd04d06fc2ae996502a75ff73fe94875ff259c99dcc25fe11cf67d35b4f2eff73155066761751dc4626a0906beb0b4f71064d0e8b780d60c77729691e9aa7c4335b936d9062aafdfe63)
(pk 9 25 0x8c51fec70cdaf728e66adc06c70df842e69434a9ad0384a666395970e40d12e5750b8c808ed063d9ff0e38bfc379548811c71ba9f6fd7b882cf85c63a11732a0733ce216824344b01c7642b423418a2211c3603f15990a1dd5ca45cec308aff6cb707ccaf87b2c685ca908c88d77c2a228ac4e5cac733a2c496f8472990cbe86ce508b0bffa80d8a3ee41bfe2ab3eb7039cb8a50d2a601cfefe22dbb9562cf0e359c1bf10c94bf2211fb9b95d7588c7289f4ee7b68f0ffb706db642668759c672a8a662e62d3f144ce6512c2d330f51d6dd84cea4c25b9544808d2a969b3a8261150d9c131d282aa7844cec39a5fddf6d7c679a2fa144dfca776439f57f0388cb52e53e5f9175c46c7010450ea0edc975319c2e8321a5a4a5f9f9f422d2d96979a7e9d98ccfff3ff77157bc6736fc27d1a5524a3f11ffaa18b79330b93a7c4321a338a79522c4612f0aed5cfdc54b58a887b9511ced7b930f88d650deffaedc5af3590d2fa99af2fe821187deebbd3057342a7aef916611f8a9f726d043e3488e1d3dc2e8731d76e2bb94f6bc090f9ad0eb93682068c34f94f9568223704b2bbceee513))))
(br 40
(pk 9 31 0x3385f3f99dc6fc0fb6131c9d94c0ad303a1d7c46875d775798283d84c62ae712cff9d990d685aa2312d372c3d717543a6365896cc3b2b1c6feb4877d152ec2e7d12cefce2e69a2a941ac0e65a64a5ae576ea135fc5628bfdb0240ec783f9a228bddfa21edbcd098c37154a67dd5a34f79705ff7078acccf7048a8fb3450c0226012adf9f31527cdc6b51a9778edcffb6c21f5cb5dec798c0adb36df5d6a4bf34f21b38eeefa397efb0a8843e518c08e4dac0eafcaa5fdb93556034d2dcaf76dbcc560f15ec18847f9388874fb1c15115e7d5bac97e38b5edbcc630a15c211bdc8b15dfc7bb8996ab1c1fe7024cb5f8f5fbb69712cbf637982dd9ee762fc3c771d82a997e32fa389f4ca3584c697cf8cc35f17e886392308ec9968ef9ccfe612cad08ec90c6e5926e1b)
(br 97
(pk 8 26 0xfb4fb45348f543011c1bb8069f330d26f3eda7b93d83c09f469088cd38f91a1f2ab353b4f0c9570986e0a8ece34be6e31b3fad2adca422aa8f7e12d0618ddddfe078abc4e22fb0e681542c95508cb3aa720c769a048e45167d2e2a87f8c75d62505c101712a87f7181771e8bbcb48372b736d9b8fe447fe4dc0f55381e961e144419075068d24dc96171dd831590f45c4b2e520da09b980d7ca9ff31345043cb5a09cdc37b0fe403ca25315672d33bf5f16b180d38d3ef315aee0a3b2cd5ef7)
(br 100
(pk 8 30 0x19ccf8ad7ecd859cbf9a7d3eca6e455af95067df411caf8e8502f997317ee40d0d3763ccd3de1a7fe211c06d0911c8a30e8569412bb2baea7cc18ac06bfe9a2e61e88c068d25de9985ed0e63803488a28ac2abdff359edc84528ac348de0369aec71aa5ee59564c51728add5877e2fe6a9fc83eca550ec208fc1e701ae51c850cffee4df4510ca46338734e2ed62ffc8c73099b96bc5201918294cac0bb1d7767dff438ac06f782e7d4a7c965bbe885cc513e87b146fc04ddceacd3454467d256b31fd91ac6e17378eae3b4179bfe3cda0aaf2fb5f5c7c8d77e0ad05ff7eb8906ecf54d15252f9f5e7c9b71817c6cf88470f1c9838a9c98faec0ff93afe62f8dceceb99e6cfee9a0348659)
(br 91
(pk 5 13 0x7fc3e7fba8c8ac846b1cfcdf97ecfaec37110d8ec31c86bf0b94169c39372ca9f)
(br 64
(pk 9 36 0xece8bd87f2f2e7449fec23da14b8fbc7a54eef71198f9f5a62167bf9370a173170ed4d14c30f762c2ecb899d87069a7faf85f35ddfc60786c34ee303d5cc29fd759028c7bb85c6514a61daf9372b9b737c80d97c3cc30526e7b1b85dc762bcd24dcfb3736b18706a0a69f4c3050482ac2e93968aa258e9b7763d9f1918e3217f30f4ba354718e328d0d87d333b2ca6b5ece0da1874053db1c858c3385c96bf879640dc3d835355ef9616544c65f0c7173b4d3ea2815b9a54e7e08d86d8606d9c5586f89061b81bf363c9b87dace2190487eaf01dbb872e55484c6f34b0b4d16fe06dc68e31cb1671977906f30fb8afe9a7f7ddf9e63b2699e722018c3328a3363c9535c6d1ae08ce53454692cfc751525bcdf67f8884b211f33a2ba928ab2c45e62e553d1c12df72a777b1d2ee2f919df757aee55)
(pk 8 23 0x5639018061e824de327a5b942e7b1cc49d40a9bee9463839d82f765db184b7675f31f937704834b81c367507853c5d9ac863f5bf820fb8a7a266819c946e51199a1d8e225358e641baee23475d8f3661b0f64564261dbdd0f84034d77f8a14310a6aec8b7f31f064a13f900cbb9998e4dcb20341ef7eabb3185e9f12e44f31b82ac4bcc5f3f20c9722f953ebbbbd8e7995637ea154de5ddfe11778fdd7bfe7064ecbbbcd8e11bb29f4a5d86c1e6301caafb18e5f1153)))))))))))
(br 202
(br 86
(br 46
(pk 5 22 0xc71d9681d2ebfb6f098963f5f0304fd8daf87c761fd3fee7f94c9b80bda77320c5579b3dd7)
(br 58
(pk 8 28 0x642e9749053941bcac153af9c87772c24b2544276f3cdb518875e15c69b614650f626d913dc14b2ef3daad124acf5fcb75aea37ae8961cea265190e20afe92bb4235c683fdb99109fa5f084284ed9295c44c1154830ba34f697098c82e6de1252996429cf778ad1a8755a5cd60aff0ab32d1ff124ade12ead559b8af2ca15133c8df8ee5fe2c5ffb89a5cd61273ebe874ba524992fe7e2dd26fc7e9317d4cfe3a14bf9ff573deac9414cc45ec57474db5fdb7bee72dc5fc3ed95d2e22044a09825c258373d977e2a8ee2b21267c453bae33dc8ee2a9119a9964ff8563937)
(br 52
(pk 9 28 0x998ca3137c39ed512dd1dd8b3c6be533e828fb2b2c8171f31d0931828aca68712c94fa3f589d73964ab05f5ebab118c1cfa5fe11d928ac45f60fa0c2ba4fb41778ab6e3b15876fb2cbfc7c77ccffff4380d76ceb755ae9290ef512c3ff7f6e1e7fd658b2982bdc573958fd4d78b94c0e3e4aa943bc6b118dd589660c2ebb25dbcb7ce5bb1af8763f2b0d11f221566caefb1cb1b7ff8adc1351a7c445399c963f2b956c6475f62b8fdff23c9312c538ecd6b1674193779b31ff0768e00c5b9c8a7ae744ae878ac2b4223df4ab0fe105672aff578c523b9be26215185f437633532de34874c8beab3e8ac766b46a5176be2dd7f39f456c27fd64760d23baf8a2737196b9a13ca2fc0d5632ba28b3e2aa27d776254633f79c915c5fdb98f31c657457cf8edfe678792ef0501d6729aea1d760a63839370272b3d8b6a9f414cf2a2bdb80e95f088f3b18ea3b3e1532492bdb99d68ffc21faaeec57ea55c396e3ebe58958c75596e3e6b0a7419d59e87494fa76f718e5615e49990b1b905c7ecf05610243aacc64abb670138e5b95c20a1d9f5d8f97614538fcb702ab7bf126ef3117b)
(br 34
(pk 9 35 0x60ca7b71946f55b6f78c931a40ffbb194e55c692a0fb31bcce50ffe1bee85399bc6d63d8533e88e336b779d8169f0ca8b5edfb8fc3fd5c9616e29c5720e83b6b8e2aedc87fe7fcc864fd415f3fea629f98b2fa2642cb1c13f9521c846f289be1fd9873b6578fc3fdd0bf85e37d2dc6cd16b141f71acb78a51a531d81f65ffc0e72d7ae999371fb6ca6ae5ff29250ece2bc7e6b28264c1adbde31fa2574a649a3464cdeed04be3bb8e396fca736c0d0cb38ab5e075df312c143c2a8499dc869cf8af62cfa6d8515ccbcd2884898cc96ecab87199a49bbcde32c82676c1a504d629def9e10806f6519376b1ee679e7c7b4a68926b730dc72b1dce0937798a77baee5c42cf2b9f41e29c158c938f79c539acb171bab2c84a68e72ca13b66da987cff8502be8577fd7c14b25321d6d87c770f14e25b3c06a9f31b8b31f8132557f307c7ef3712c82ae3fb8d656c7389c8abbf63c4b5d17d7ee563ca0ed8fcae5c7f72ae5f381e07908fdb63b1a574e57c772c9f40f3e8ec4b7b87d57d6481cbfef14e1272adb3978d2e3baf90ec2406b3c0fa099c14540a3587a4b3daa518eee59387b2ad55931df5e07bb184fa519a2d65667299ac17cefe2991)
(br 28
(pk 8 37 0x2fd74650386566e035d492d26fb558b0781d0e7fedc3bab53ef71fb6d98545d7098898c1f657ba64caf7e3eb590b8d9b7a0b5e323bb3e236231c28af2e2a8f6b7258a73fe8d558c6cf7bf2bb3c53ed9ff2581d2e4bdfcbb439933cab4241bbc54954f9d8d628607014b8aa259f8898f08ef0742e379996e20a3ceb0e639b27f343575d2144fb1f7e3f2d038b8effdfb4b51ca7df631dacdbd05ee07f577ed046e3ba5c639545c7588fd8f2d7bb4131c0edf97fff69c377b1f6b744bdc83258c99e7d96ba8a4772dcf7846f19299f4db0a25b5e2f87a5efe0f77e43b6d0408538e7bc88615f6823b9f406fd8f389537)
(br 121
(pk 8 25 0x495f898ed759eaa7659adfe25aac7e41a9f7b9d7f310653b6c44773fe5d67ed81c2faefa4ed81e54d6ab15c4d54e7f01f7e3b94c963ff410d9573f0a955ee0a43a2be62520c8e70d6db09878d79e57057fe5553e2f94e6725bdde622845fbfed14b9ecc6c3e0fd3e43f1166ee241bff3217ec6ffe57710b8a7d04573f7b9ff559540a4b7985bc88eecc6ddfb06bdd0e94c4b358ab41057d1066b2b3395d567d33158a753e223f63)
(br 104
(pk 3 5 0xaecfff828a711)
(br 127
(pk 7 22 0x127ea16e0bb6f3729701aea3c7e4b8beab050172fdc23927ef2ad699e5faa725c34c9cb58f5d1f904150fd7829ff9b77e326d99d5daa6f9fc0a5f848bea77616f222b0dfe2e53de1391dd52292c984acbf29c57970a4c9f67feac4b3e950fa589ffce36be212beabb119207)
(br 91
(pk 6 30 0xbb15ea8490906cf3516c856fcfbff553b6d4f9b6538a1928592a0f14ebb2adb82925acffbec7667928a712af8ec553fd626df7c38e524ac2ab1cb3395c1c41b2e3f2ec8937)
(br 79
(pk 8 23 0x5b99c8743c525328c9372ed84e49659e550e1feaecb0b93755a1de6537bb3c5385964b1e843ca36795daf468a94d270ff97b7d47735fbdc96613b30be87754e17fa85308512bed8cb3ca79d44c419dccefa0a33883b6175dbdc26cf193f9b754e974a33d85c42193766105eb9f453b6322a82a0632155594da705bb1f0a19f9ff25937213e6cc20a1d1ab7252990e0615ebfcf3e937055c72b11)
(pk 9 31 0xd39e06fcf19ce34984a98361efc50c4413eb94edd74577d2de8e6b2c82a242be78c8a9d829b72b14c2167dff44952c95c2b7d118de8ddb1928c772dc4d8b728ae2b72b16b26074b2f314dac762a8ee97667fea9c2de46483b94ccde362c69424339cb20b6f76359c9ff1d87aa9d122b056c595e53cb2ed85644c5be98b2a8ee0a974a14e1acb99ffcb71c8472c3b9e67571cb71e27cdbd287f1b8aefd54e77324de66b51ca7682173ff88470ad4cfa1585db0a19d8c8960ae21ebbc61e51a4e2a25929656bca7b94fad05aabcdc14a7ff1311ea5f8bf3f94d09686ba3b683b625bfeca78e9ca306db878d16b33cecff47968897e568d26e3f154ae9779bec0ef3fe751cfb65f5db29c551b6cfff7e676b4246dc93297e6476ba018ca9966e144b02f8c2cdc0e1bdfb41154673bfef1999bec23b82946bb4a18556ce6193d44bffa9f4a9c50d091f8eee5051310645ee20d35c6886a9d2e1d8cf3887aa4e535d2deec64b72ff08ec7ecb2fd99b7563bc91096b59b85c64262a87d96dde31fa9f14e577d81ffff7bdbab92c4b54e22972a5c72b5f)))))))))))
(br 82
(br 158
(pk 5 21 0x22b706c869fe2d60b5cdb6ea7025c9b0d75cf71315483c5afe2deaef08b0d2a53)
(br 166
(pk 8 22 0x6da5988c6f5ff942343e129b6f7d2c861d69daac5af3720d14c46078b8a5cb6cc738d8cddf5fccefcbf013e596dee59a10b78757f39b8bb3e5188b5460de379ef37338997f74208ef5d67e1d10486fc7604c66fe1f09370e6e536de53d77c8b66babcdca99f07a1c72b363b557579bb1e0cbf25861874a798e437efa580d53e59d732535ed51916e02338b4bb5e1306d0946354478b4498c1bce6af299f3e5fd4afe4494f6a946bfaef84c65252a306e5ce67d511b54c38edb6591525c2215fcc730d8b33ea8add00a6f09)
(pk 9 33 0xc18bbee7bf530de520c557fcc629c62667296f0869be971a51a60fb8558ec1a218ed7f7ff065304d0ea578cc1ede31b58795239b8860daddb6b3729ba955353b4eba8777aedaa237d2c1ee503ec77154b330404215d9522c24357f0ae706dd4378ffb60fb6c3c6b5308999546b0c9872cec238cb22358b94a63795054e53aec1e435ff117fadc218c71f13697831dde3109bf152ccdf4b836b729b6c664be71d83e1945d8eb707f6c1336f3694b998b7a12a2edb6bf90c551b4b0add0e0775ef21d0a9c46babfb6f5e0a8b886e41318b6d9f5b85521878d6c783a7c2192c0edfeffaddb63120c4625ede34bc69466ce333f2520de359586924329764acdc0e3bc261b4e5dea976df05d8e0baca876bce4ce0b98e0f659254aa3aa72eaba12fc6230de696dbc7c696b2806da59fecdd9855b796578ce54fa50d2c5074146bf52e21b827fe0cbf43494c10f98c4b2fcc878ce8683cc1c37dd7c6de19d3e750bfbe0cf74a5946b18e32bffb8cd09832ae70d2fdc4b5fdb6c376eb8628377b0d5f728ef8b)))
(br 66
(br 135
(pk 4 9 0x3dd1adb010384d2e458fca3)
(br 121
(pk 9 26 0x1249788568f15319be2abfe0ee7b2a5f89bcdee07307f2eb97f8b34b29842a6dbfe426215f2fcaad3ae8064100b1b5e2cdd7cae0c63e512dd70f2fc060f4a3fee4a66309b16eb9294f4244b038a8875dc998896bf6bc941b33c95ed2ee36023cd8d8fc04976c3c557ba12579f739681fa519ceea3ae0cac0375b371f44c437607f5cfff98539583118df11b8d95b3ccf875d8262b070a6e82a1e07ce3d81f1294d52ac3fa8197062b15e07edb959e50c5bd625b9632daf0f19452327ba509b16e57b5a58be2b25855f45c1583c5da714aec078ac5fab95d705ee8c97ca303cbecf15b6ca31bca856e52e3e83c2856a63e5880faf1bc62696c5b94df1501f6f0f87fcc5af58b3af8939717c36ea5ffb9627269e3ec665ede0c5f754971b0bb6c520df10a3e6036f660cc4426f798aaeb8f03c9576c59c8a88676375f1bfedbc96bb78c6414f1dd13538f7ee1f2ef957dc4420f14e11c28a52124ae20f074b4e4e539bb5ec79cb5ccababccb78bedbc1edb4bdaf378d4cffbe86e6bef1f5c318781a62ce5a71bc55d44bcf04d4ec7aa7ccdbb16bc0ee20d95b3)
(pk 9 31 0x3ea175db78ee490f62d0972bfe335f7c8559f3ff0efdc21eca8b94d7576ced3b8dae80c430eb149ccfa882758d0ca54f70a86524bfc86a17bb38d249e0c3fa7d760439f8a4fd6fde35f0de142a870275df420aac7b1d87c0f0cb278849c9105d452d947bf71cdc09eff222cde84a32b2354f6c1dc90864e11494d760e4915b160f65aaca32fcfa2b875da5098690108cd7aff399a13b62a05e1d286702526642eb7625e7879a1ea17151080d981d74056804b57e67bb155f630f505153aa5249a4ca5c5f75d76026719627c5aa66190a05195f00e99674a19419e79f06f2e25eef1e2103ff33e798a41d76c594ccd967985682ab20d1a972ef1e093fca86cfee217e8be437e25f93dc82536087e325c7419fe1514962df2cf75fda3e4662a6cbd9be1bb1f9cbb92536a2717b82882c7a4dd25db2fdf403a48aa12b0d8ce54670a30e0d7c77329875133dd1c6c8626753783f2e3a86cc81f8b678db7ff3a5ca79163b8ded7946925f24bdfc81b05678aaa67c8de7fc937b1702b0fb46dfcb4e531903bdcc4175fbec2a678b81183c2424a958560afa7e9ddfc0f250dc3ff733158f76088684439e7d63)))
(br 166
(pk 9 33 0x5de5b383f94b38967b7eaefb5e51a18722c8f0fb1e109fc96ed27ca62dc94fe46ba2ae4bb05d776e4dfdcbb0ff0ee22a45a240ed88e58f298a9371a59d682e07f17730e2a64e21cb3e38db62e5307f56dceabb1559f5d55119328ac5512cb938c5b95b7d5aa4a38ca62a4dc642b76ccf71d48976b469257e9a7e5b6eddda54749f4486e21fab4322cfb25b13dd58525df5d82f0e4c9ed8a19413ed75121e4a6ac2484bdb2cc61f29e00ddb3f28ffe713212cc0be12b55838db33e0e8e6ec55dfd574fb2d25208cd84bb30e7ff9764b622908f16cf909d51764bff0f01d44999ff0f14968aa1158b5370d9ee39c2d3ae8c85c54bb89038aefe079a76bc310a898dcabfb944e74259633ea87f1653c8b394c5b966334a72b55466725130e441ce2bdaf29e5a43f2aefafeba078b8961325230ead5720d94684e77b4948b29f8343d998b959af1cb32ac7)
(pk 8 28 0x17d6ec35c9b733e90d5fc1e63bcc34b6e4e4a7b69e0759692e514bf428953e8fe8c9f544809a58cc549456292d2136dec8767636b37343130af0550c2b7d141c350d2ed245f2a292df16b3724898570eba5da530984dbe12be292543e72cdf9513ed1cb6c69096724ad79986313ea3b1671bbb7cf517f94f60b8134b0fa172bf6b0d63912f687c31ea1721a02c2ba873e81cc8f667191519f298fed24ae95bcc9b86c2b72836f914946d50983193846586dffdca662c564a62df4e5868af1ddca320340d87b05ff)))))
(br 210
(br 182
(pk 0 0 0x0)
(br 82
(br 135
(pk 1 0 0x75)
(br 166
(pk 8 23 0x29e2367338bb4e0f1efc2e78f9dc946c596f22832e4e3a153b4e5c653e24b3839a2c9cc3ba8177567c19bc479de2faa06c295a2593472b5d5522928d095df2deef43b18bf3656bd52c5b54ce6f9a31c5c41299ae6a78a443b83234250f7421ce39ef45c1a60cc5c3affa619f06c69bf9a264d16ebfe0c8312c3e20efd9669a80d06e1d6d9466df8ef37269c38b31231a9ec58d7068c1e0d1a4a613d5bb)
(br 80
(pk 0 0 0x0)
(br 99
(pk 6 21 0x316674f74cabe591bc2631ffe216f885f4410d76dc83fba8962c5ca6d3397c70118e760ff7f6ecb4bcd75)
(br 100
(pk 7 34 0x51c51dd5f54b5462d7adc6511b3a2b2da7bb7ebc7127e4ce4440ecb49f5b9ec83bf9a35b52ca891bcc34d631efcd5e3bc68f14bae30d9af1e2cb761ba6ea34b5326c68bf1118e839a8d75dd4ee7833e84781dca037578e6a7d62c1bbf6828724cd63169a9ff730d59)
(pk 9 27 0x18688bc6636ded05c9bae5309beb8b5e233fdff1dc5520d76e53063dda586b3f8fbc70fefc3b25b8863fb9894c5507d06b76667133fc594a7e1abe3eb51a5896b10ec1c6c76f8637f33f0e91089f9efb79830706cb2996190db1862072df061fff8e4df7d0e41f099ca5d7c6237896d7dd298413fec75b97f0d85bd161712e29758ce2fa0c6fe973ff3ad0457cce7f21011c6535d225bd8bf45fc8f138ddf038696c7038269f658b4c74badffe0f83e04d3ecb7eb9562d73bd94c185bcffc984bbfd7d6504c0327622defd5f4b9bf9ca638c63dd258e51438d9aeb5e6ac62f9b2fd0386eec06d74e5624c9e73f8b42e479066387d8372b8860eeb1c5b9cfe1930fefdf707ebed338c3f7e82eb624b75303604e27120c1c1b6bd2417dbc5ae4c7a9f6f85569603c9f037626981c098f8911e7e5b9be5bee69e5d074535ff87efe17dfb6e1f355d63c4106da68963bf02ac9394569ef7bfb2d7b281d2e0db93188fac6ffb581b17fff53ee4c44fce4551d9776e5bf043e1578a5c8a92bfbe8fdcf13e3851ae8de65124945bf8eccc7fcfc3606da9156422fb86cd))))))
(br 166
(pk 9 31 0x330ce1376b708fe5d4efa591631c5c84b9b8cd466aebc84a3c8d8266f298cc848cb5cc6f8977b060ca131bf1774c68754f6a85e12e366322c79b827c4637dcdc89c1aea33aa244a8c84e58c1baa13bf99d7f3691a78bea7213f4b306dbf5e62cde46ca6e418faa32c2464416bccc6f19c4b51cad085684cb8c1b5d16f4245272532b1754f4240d15e3480163eaf11b339bc0db569d5134f161d0639d57ae62b67cbfaa88b98fba7b8f7339938b1c79bb98746a44b10fb1866dc6faa89587b1970577d758bce1b478bfa3c6e11d9b974d7332a333a1daf28c8b331eb88fcff44ae88221dca298f15131b1cd4721b0368a63d5ad1aa2aeb3ed35df098ad52449b2b4c46e299d16eb2cd7a2cced42ee4173799c8fe4676c8e4d58b336a98b894f19402a36bc638e5c4ccd57fdb6823e5ca0cbf954ce17b70aabf983aa5bc1732deb472372c59d8cbf85456e2a86eab4398fc72c74c69dfd745567c8b54b4e2886e6ca32b54a7b17831c86eec224b7add0e3d19596c18cf5461d710dc57b61f2d3ffbe6937)
(br 176
(br 94
(pk 7 20 0x2df70d2e4db6fb415b8b7435649448c8badefe666fb82ab6b98363bb3ee4e280690dd832699f86d8c2d0db04bfaacab0d94c6e144330da110dbffc4249559beb738e9f6288c8f6fe532a8075ded9761b025bf79ef9c6404a3588ad085cfa535d033b6846b03c4671933450b9f4a6c5b95d9aee38eea861b982630fe552d87)
(br 214
(pk 8 22 0x169ba891bcf66a51be962b33f148a06171046de769aec6f307f437dc9ef14576e212a9156e0da99b637d8bbb1dc551585cd62387f588fc722b5d1f819234d0937ab16e51191bc0568d45d427f011ea25b781d1568471aef387e0623dc45d52392b35eb46a1510b8371451974f54c72a24a6348f4fe023f69e93f7b1c1c6c71caed7d12011c6fab019fe3938ce2643cdeefaa574be391704eef39760e5de98e43dbaa62b0f600d8e62fd18ec17231eec1703a6f811bedbcf62b7f8f7563fc37240a8fb98e7bb58a1ffdb7231e4fdf7f)
(pk 8 24 0x6b9db8c8ca737098bfffc5f2d0fbf6af17d06b7168c93731d1959838dc9ed5f28cba5bdb8cb4c76bd081936087dbeca87225d021734537cac6757326eb3728e9f1372a98cd20acc7db03463d62bfb949f33afeb46766df198279eec2b3f38a1ce6e976127ce93efd15406b2c44c99b93511efa155698c2bcac2eca69ce6a6360c56df4239baabd1223cfed7a27ccd3d946528cbe3f1c8888f871cafa121d2f83a692af19b5eb43febfd5e532fc3ae5c101169133d3e63dc9b7caa5b81c058c326a43a29afdd17eef974a2728998eec5a6f9582ad5e06b1c9b988bfd591244dfd74565f35408c7c7872c7459882372090c404098711e3e23dfe4510d1c61d96d3cbf57b82173075cb0d1cb4b3511db16b6db8cff55b2c364dfdc4519670394f6dff6b)))
(pk 8 28 0x424626918360d0b33118ed6230afc75fcb2b0d06d7c6beb8871633d781bd834256dbc46fa216bd146ff68562fa151863b33eb17aa3e811acee35e2e33eac3794071d34b1fdca31732b6a35e92e561ac19468a217d2b0dd8b35bfe231305724ccfba6003af98fbaecd67bb5e3791b3ec0ea24f60303aed2455f1ddeeb80d666a646e610b0d2aeec42e5decd7c77084e406d3a2b88de18ffcf7170fd680862c731e036dfb57c463bede03426bf9eed73828d8edb06daa5f26e0272562359b9ef0943aec776dec5b3fc82fb5b358bae1bc08d74f9656a9f426035af1a4773553)))))
(pk 0 0 0x0))))))
(br 121
(br 111
(br 170
(pk 9 26 0x1284598ff70fcfd4d7a8c0f38c76753782cebc47f3825232875ce1e3374d1947638c56a92d92bd0a556cceaf767a68fe38db7af5af4955c50fc38aafe3688b490233cecf109ce1e32cac4c4d83413ea6d658bc258c4268a2a71fca088b29c45ad3398c064e1445ed456d275cb489d7db0ccbd27ef1e37f9b612945ee6c60089959532c9a6b12c25fb82d8db6f6ac5e61fab3cc7bcb388fb2a95f5e662f1af250f455e8d6565f1bc2f3f99a3c1feaf6c13f70bc661e0e80262db799feb46184dd7675e896ab1c6f726e799911ffdf0e368092b5155adc470d1732ceb0e1b1af459fe29368261b63c8daf5151261b3b510e2f378ec2638c21cab9ccc3dd6a91043ebd15350a154e3eef353eb77fd528a0b02c967fc565a223bdc05ac0fab223aad6c16c67295d786ffbb8913ddc5ff6d82c4b2f1d66f078c7eeb28e25537c317b958dfed01e567f0b2a53b0a715f78c61d94437b889def32f35ea303da84adf7f862555c37bdb8f03)
(br 178
(pk 8 24 0x1e9a0635595de0daf49a45836ab6bca345bf8c85e13007af1c6d5e615e20d8d4081f56cf8ad24a34a75ceb83695af5e8524af87b0e438f8542bcde26f7b2d15ef7409657b6dee09318c6b28782b3428cfc3afe0315448fc872dedf08f351bd758c0df7e7e718c4d14d40524c6ab2b0f8c81f0e5d0d8f41531b5e70de5e43a521dbe17f78c7ee31ede31c3a43cd7d116ee1a3dcdbf399064e3225a67679866d236896f99c2c6f61a61b146569da79466a922b55b3)
(br 167
(pk 2 2 0x639acf)
(br 180
(pk 9 33 0x569c6f0f916034579b7ebdaccc0b77678f431d6be502e0d066d61725b3719dc6ecdcaf1544353e052583615e06977fc625dbfae05191bdcb83177fe318740987ccc07777bacbd116c2ed78c8ca672bc36bab3edb43a57ce5a3d104019dc5bc57594a08ba509738a916597294666cf5feef894365e7519e88debd153886d7fce67920315d2803286c667209461f21cf4116973ebcce0d96f0c61792c04930ab594649ea7444d7f2e6770ee3d92c3bb6f6302f2e6d650c574743a3d61c57066bcb78b8bb830985cc433636bc1b5dc50c5e51bc74f8cd657d090af19416920d8eef19468497c2fb3f3e0fe40b33f998c410ff7894ff954a3096b28b2e8a2d834bbabbe47a019042bddd9ef778c7a874b2dd18a13ed21d74412cac5a4c48579bee2f931b1488256167aaf4aefa12caf347bf470d)
(br 157
(pk 6 20 0x66558f71b6bdca5943e6f96f44632b8bbe4e256f68af0ad77c06bd331dc1b6728df4b225534d26dd)
(pk 9 37 0x6709af8cf34cecde651e1a09beb3e67bf808048f870056e78eb8ce75d3545f0beae63a23772abd0bf77b8e69615118e8a4dad7e0c7fe2cd7ea22bcb28b974135f5a19caddbf8175f59198b6e850d2e12571e882f92ca17f6996020bb7cac675f5d09b3c56a60fe1a0f3cb136b0ac2c1b3367190af16bd01adbca6597de885f21f3c5d7fab0348ef88face6f298c7522f8572ae967a22fc50560bc7da5fe6888f40ccef35dd8694603588821729f7def15c6f336dbdd7ad536e759322951442a77015586516d78821f5f19b8aedf2d33fd5f2530466fb4dbcf28dca7b4aca92a62914dedb368b7a8beccdbc2b5ac32a89b5ee331537d2e70541693ab8afbce209a53b19dde95aa6d111572e78b8f68df35aa6d59367c76a967b94571211e3782c7eea71ef1daa4ef665a33728d2853bc3ecf49c65961d8a23b947b78cdcceef4a0bebc66dae53a8f5a719416d79461f7b8cddc4288f2b19ad1be0b9f1edcf3423f392baa98b4aac940e9463b7bbcdc43e22c8c58712869871daa438c2ecc0498c5637c0b6f05ca94e0be7d1487ab2ae1d3bc0cab25be8ef5f4386c7b778377f2f))))))
(br 113
(br 133
(pk 0 0 0x0)
(br 147
(br 159
(pk 9 32 0x994646cd2bf91d1efc82614c6055310a637e475edffb4e3d9af3875b657f7cf7eee29305d42bd2bae5b02af9b6437b8e51ee26d397db67fb3e3b721b2be4573ec8ed9f725197c7f125f99b87adf04fbde331cd751496c158621e8831fc5c9be37ec5e311ebf3e78f6466e3ffbc7a2f859a016e5c6cd45284f94531d236e88ee518a47f8f5ee71cf5c7be158c9a3fdcbae2925455ebcd68be2d69cff351f9be3dbf050f58fdfac2b9b288b6c693182b08f35df830c63078b6cae34bfe395f3d2c9739ab06d61c8fbf7ce3b6135dc0bff1d82c7a3ff7eb4efbd60e6a982bc4d12ef352d8a495d16a22e017d734148af3eb94677949aaf4aef7cae684862c6715eadbabe8eb3511a6ad7791569659d72e4a92562fe739c565187a2e08dca11cb51feeb573dfef60c39f7cc734e5970af18c90f)
(pk 9 31 0xeb1797c7f9d42f08cd0e39b754ae5f7c561c64a8bd60f60d24ec47fb425fb8459c2e7d03eee6af73fd5cbd152d798a73fc467d14a5ded420fd2ee0f7b642b05dc6c3d466b0a305c3d7dd607b555e928acb059adef7ed7b3e24fb66096c8bd4a32cb823f9f60b079e84a5ebd72964b6285ee4693b588d942b3e7bfde3f038eb453b7d28c17420b878a473d4213bdca2c4e73ab3b430b076e5d6571fbdf923ebaa48f59ca3d781e51fbf12240a3122528ab061895935a9ac3ce09afb82c3e4df89ce23158a8fc28cfd5454737c56cebb96c89074badde31a648a431392daee60bbd2ed508d485fec62ffe4693ebac2a5e0a1767efe02d3e866fd4c5c6c5fc5c81c73145122e7c6503d4d2e1df5959826a5b3fc16ce572efefe3c71152b82ebe179a9bedbd13366307afc152914d41f9f26a98aefa3925d783b2997c2e0a0f05a5daf154b7a58a8c8452235fd8fa9))
(br 161
(br 169
(pk 4 12 0x6d7b44f78dfcfbdc0fbab106daf397535)
(br 134
(pk 1 0 0x4d)
(br 159
(br 214
(pk 7 19 0x3dfbf88c5163ce41a7df747acc37288e398915cd7c03cdbb4244f78c3427c6eb862d4a33df2933f15a73bdd6bf4473975c52f1823bf78c279e34946d39aa6879b6e22978dde7b3ec0ed3a25145d83)
(pk 9 24 0x3a3de3d15fdf6781d12f76d82ccfb9bdd99ed65dc17cf8f56c52eb0fc523171b2d2bb87a170b05f8a2a5ceb720b950ffdfbf8aa0ef6630b710ee6f9fb08e37fac575b2fe65f12a058ccfdee63abc7585b2c7e130f0271931ff04572afeb03d43778f65f9895c44fa5bf7c5b3ad5da58abcfc44ae05ef7048f0d80706c16464cff35c6cfa0f5539efd5e292da9f3adad774182aebf595d76f7ceb67a6f8cebef5dcbfff88ed8df44f8a75f8fce45576ef04ffebb853ad81b05f8c8311608eb0f62c52cf97e7d132ba9f2fd825fe79d7ca23e6849a4d268eeeb8cd7db2a12ecf4421584767c5f2a1dc3c893e8f7df779350e94684bcc558b0560c1ecf1334865f0461bac2d09d67e449e9d7ef9d63f331ebdf2eeafc4fb036b65fc0b3a25fff96dd6bf95c7e071142f64bf7a2e3c05816ed2ee37f63cb60f07fd10b952efbcbf4d67b0657360d424eb5fb59065d838f77704dcdc877dc9a45de609ff75ada113455355ebacffa0d4f88bccd65b4267cdf155e66b74509bbf7caf))
(pk 7 26 0xf63f705777bebd1ee25082c0f3f1a4e6fe38d96e081da708b5058d45445ec3623cd7dc89cf17fcf8ffa92edf450df63051ac494c26e88a2ea5f15705eebfdd87ecc226f4d50baf7834dfda73d9e84262434bdba88cd57f427be551f8e7dcf317fdf18bddc47ebfbac3c7bf239383dea302ace259f62d157a0f5fdee518b875fbb886d966f9a94689154cdef908c59f8f))))
(br 84
(br 203
(pk 8 25 0x67816bd119f8aae21f1d821dfd62e2e37266bae69c8abcc4b3fc143fee29ba492b08e299f4ae88cfcfcd977d4ba594944b36bb1712eaee2f7754935630a85cbc29dda5fbc922b5de1a252e8ab3c96ecba56ea1f29a4bad99c4df390a8e3bb5e8f712f96dbfe5b09b3dd57f2fe4786c2b3b24e3dde186b12d3066998288775085d7b4d11937bfffbea3ba8f7dedf6db0bd4c5f609b77f77)
(pk 9 30 0x7b4b2311c9fbebf9a58a7130bafc06842260357b2b0d356d96413f1814af154ce9f16f12c04db41b9b16f6dafe59027dc0477791d2cab8ae10abcdaa514c6c34a6aa733c19d160c692c90c330a591742a1490b9822bbb8ae9bcf05dca23052f0aebf18cdbf368bf169f7fdd97b5e63d14e258a5d77511e5a5635148ac77bdbae881b9b10f126a99644cccbb9e06cbcc6c3586355fcd15e88c0e9696f7e9217c135b81d35bf6199f9b154249037764f96e29c1b5d79aeebfbd8518c66269efeb79a8a15e2653f7caa3d45ffdf7b850ae871e30c7cba760f67f29bcc1bba5a075c476ebde18dd508365e4d67c5415523b0f94d9eef28cac3fae9abaa4f81d2d5ebddc47188c14547ff7a50bd4336c199f76f7d7729afeba2fe8977c340b3c7749454562375451db3727b9349a27745672518e54d9ed7bbc9536662feb))
(pk 9 30 0x75e8a175828161535bfaecebdb7b8ac9a0289b3c432fbe471b4e30cef7f389fc61af8a829f4af34d66784df27dc18ad08cc7c76759e8173e63743e427241684166c314a2f3a26aeb0d976285c79b3deebd158bac4a672d78f725d5364a3fcedd6666a2f2ed363f3d9f4cc761b0378f3a80db6d9e6d9a293ebc6e51cbe7acbf572d9cbd71d626bee8dd178e66c1dcdbe4651783ca08a4dacf5dbaa2c0f1eeedefb8d8b85fc93138b5bdaeb3fef37572a4dd3510db6563aeeb34217facda727bf76172c02dd8a4465196cc325330fdd5f9f51525d5378682da12d5b8adc4c4896c89618bfdee0b33148aa4f854be890a5da51b59f255e99bc62fcf704fa1aa1ea15e61bac9a16cf06c43767d3df0c7ac1b3ecb6cb0a4b7403775d509fa285d8c7beb779ddb062fef)))))
(br 107
(br 133
(pk 0 0 0x0)
(br 170
(br 147
(pk 7 23 0xb8fcad9c5e1ea97bebd1d83f35670f1fdd425a29afb97a44e3ef9c111753b38a6eda503f1e2258d092724faa9397d0b6bdc8e8e33eda769ecb1581f7a171b6a46f9d8dab4174a3683d8fea3ecbc380f6d2f871c5675e8eca894450e675f2d21ff88856d2e31bec6dea49ce3ef)
(pk 9 31 0xfb8733e6f111fa25ee660d86f21db43fe3de317a4e1367df209e59eed50d96c16d7f521e68a875316de6e70e1b7a9bc5eef78c1b194f62a5b2d3dbb30e2a0d8082dc4837796db6c18df189ed9f77b947721bdf0865ebe6718cc4ea2b8717baf7e1581edacefa17b6f3a89fb48737e68be2bd621fab4ebf8ac654b836a9f9427bef9bd3a999d7df7131b0d15aa456282586779bb19b98e6fe328c87eadb2dbbc263f04fe42f7bdf8f725a686d7f5f02e1b761fc7655817b9468ad7845f5bb4d5e80df5893da12e294bf3325009ec3e6d3342a93cc4d7aa868a2522755abb306ddf22c557fcf02ad58c56c935fbcdb60b60c899a4d3f306ce5b17fb9aa2f1bc88899a2660c26fa449edc12adf65b21f3b55862ca618da2646d13520de63cfc4876754b6c6309f551afe127ce848572c262de1e0aebcdbee4df7cab3782c09869d99c7bd584de70e2aef2691cf22999b5960b43b8816047655e7bbdb63e2e1762695b78ee61bae8972bac6f779b57f11b3a2b5))
(br 178
(br 147
(pk 8 28 0x21cda318639cd4fb12ef3dcdf05bbdefdd174be4a63f21d9094cd4fabb83444fbf8c0afb98bdf02439ef741e2aef369eff8cbfdbcba29c1eef5fdb12bdd6cce6a064deed79b6966954e840e9f21e45dbc5487e0954fde30db427ed12f5cb2229b4092f83d7a352325f777959345a9cc58dc6c942a2bde529e3bac4767d965e3017262a82c28d41d6d84683798d5748974fcba697834ec90fc8d7ae31aef781444fbb1be4b202db75dde3b4d7262abce64c870afb8281d05bbc122143ae94e43fb42a5643)
(pk 8 26 0x938aa13319ba282cfb0781f7f1f90e1b37c63bf08e7946f7ce7d01159280a84be0f0108731f7ded25c8b058fd12458f04bbf96b1efb11d05db1c51253c84aadb01a5397f0d8da3dfbe5fc2cb43e2a0d812fef6a1fde680123453343fbdf90ebae310115b0d7be260473dfcda4a8a77e7ca33199e1c5613078ae7dd043352e32889f62a10c361310e7dd14423cf856da335317e585a1959fce0a158999f2c3f74f94597484277a66d7a2bae4ad43b24454590a29c0907e2aa2488bcb2c7fbed7cd089efe75f079ef81a5eb3fb7afc239e029113129ca43eb814278685f43a635fdd6bd7a8af96a81d097869f41e6acfee6465b1e5b3ec7e0b799ec457fce2a2b3525ab))
(br 70
(pk 8 23 0xf908dfd13ecb31aadb7349af6938461c71b2de149bca1737d12ede594258f75c15899f5aac5b399eba8745630d6baedf728ee67d7ca7d7f55bdeeccea619b0c57c46d29ede4a3281bf8fe8a2d0318666edbba660b9ef819984e1cbf9911f9c6761a2ede34f1f84c71a1d3367ba25bdeec134a30eae693262de1e2a00fdc84f76a32c19f59d0ecf1877630ee8ee4aeb8a83d8efc425f26a22f719bb0d0ebae597297c561ab0d0e66ab5a2ee7dd99d9e7d75cb2c62a0a0f256e619baa1d9c3162a287f77d17cb78a546cdc6915e1184c0d5d8eee53ddca3bb38794c319a0ddf7195d81f0e53c1847e70987c567b3197aa797f5199fe535e54ccbf92a2c673defdf82f4443)
(br 186
(pk 9 26 0xddeea6d07baecf00df4cc66cfe75fc00cd22112b175d91c7954063b3045be66795aac5b1753e028a65fb9063a9d9350fbe15baff20100fbefc3fd86ebede7b4143c171f198a79e4b76764a6eb8ad7e1f5d85f6e1c1ed3f23d953e0f55ef35f9ef88c39d73fb4100954fb1d9efa0c868556085515bcc1ecf5b16c9605010d94e0881bdf3da266df5c87618032b420bf78f6b6326628d77daa7da24b62228d28f664573afe7b5d7158a92982bf9d732f31730a7b437c40967b2aaedde3f65b8bb2941667cf53e155570e3ddf97e0403f27bebf29c870bac8cf22bf048551fc09717b90d192dbecbb67214386d8c6719750192c4a1f8cfa92954dcc1e4356512b7c7be08eea745866f8bbe43bacb6c7bfcdf81556deedbcabd3dd93c686a6b1661aca12ccd7e9bef9effc9be50c25670b854e435d4b7d3e1dd7e0965bdc7e35732695844568731bdf097ee6e6ab2d82425a9e05fa29a2a854a18b990d07bdf0616f29e07e4b21ab6ecafc43114d15acac181b012d9656094e11135f)
(pk 9 30 0x7bb6d562e660b536837dd2e8998cd5876de7b0db7baec186a9b717746901a2bd8331e7bf61a2a6decc7bb6f6e6bb2bae60b06fa4a3b94cf75f079644378c0f6531dfc81d438a84c8aa9fb277355ec342a712c5514e633e87d38ed9821f8841b3ed0fed0f864a7b65882488fe6d87f4781804fb36a24bec343e553db5655b19b67b56aacc6876dec34bfeec3bf30d319aa1cfa13593bc7e8733caf14e319592b0d3e9564b682cb1864429d26132cbc63b5538618137e5323a8741e5f60cfa593b9886d05e3db7b9739a00bce0bd5bbc45b3cf2af63019763242f331b06026086dd72ac1e51ae80d0191611132b33a9826fac3403f3fb415f6aad0efa7b412144f62e5595586fb826bf7e1fc87d119e3e5b6021b6ee78b42d862b34c60dbae43d59ee26c34942e6fa012fe0c1f7e5926f8c434345d4490d2258c033f9ed32531da9f0996668122e60f154dcde6e8851ed135b))))))
(br 109
(br 131
(br 159
(pk 8 25 0x32c26096ec9977f34d62be71699b8e69f118f6d58634122c633e78aebf094b8ebcb2bc6de58ee5b62c56977d334796d8311678af7057eea077133955e8cb4799ed82b9cfc5675d8b15be8465fa22d1edd6b1e8bb204a1d1d6d6b684bae2b7fc338353e9a137b44428df1adfeb1098af0ea5d96bf20c66e040b0ab2f39a23f010fd68c6cf5b3fee2265ffba5eaf0635fbddaf384ccb675eb6c5eb5f153e6590ded33f58d79e18f396ded72fb8d6bf87099c408165fa21e35b3cd5ee11f7eeb8965711efa728388ff703cae72d1115f981e7d2f8ac71ccded4d012d052fe9fef)
(pk 9 29 0x17f2276cf5b5f8cf57169d12074522336f3f335e81dd69a1ce58d622bfab2acfc638932cf65433739e202dc8399f55d3f9c1d8cf52feff0cde82cf6eb4d69c0eb4e52d17b967e677bf116b0c2ad672020aaaf7f926d79b446895fa6b6c0ee7c3f0792232796ab20c0e7524e07cebd333955896bef736d26752d0399af47e2a2fc91cbda258c3c921575715e9982d9f9dee039785b9b1dbdcceac3fdc6d0ef44b48ecb5a7eb26dd4899e2267cc1ceaba8fe7456cd53371cede6ce735598cf4e9a75c922525ec9b3b09abd1d96d5ee46ae59beea5abf7281d1e074460885b19a792645ef503a145f96f2c0b4da27cccdd651fdc762f4c8ee3b3d8a2eb4d448299839699724ce043e1c0213756aaacff856dbcc6511b3c7f332b1ff7119153fc6d246dd6e4aebd493040e750cf2c55c103a5a4240ef15e9d70e9d6adcf99d4ad4f85734f6fb808fc2aea3f49db7d0169391e7f99b9758aac4b4fa38e2b347bc3287019702c4979e5813075ee0e233180fb62f56eac618b66cf61619ef722acf60b72049b970575b5))
(pk 9 31 0x493333e87ba14467e3c459787e45f5e595cf65d0ae3cba7ef7973dbde1126929ef2c4c0b869147e972bb3faf32bf114cf865f999e3cff9d95dd61dea2e58691a5d6223dfe0b1f9eccf10ac08caac47e466bab0d5da6efe3ad349353ef9b9681ccd2e5792a3bdc3b619edde2bddafe5d0a33f977ed4f34399663fa21eb1194719992af5145381c452eeb3db4fe6ba64570bd36f6896e0afd9641a68797d9e239f1b23de7b82ea3f9afb115daafdb60b3351dfe6bc07b945c7b3d11c736263c1ccdc15d3d82d7bc46cfb89a66891181d140eaf48f32ef7561a67d29ecff31fc4fc35ef2a199fc933e2a0a92ceb6abfbaea39e23f1d6cfb1fc5df71c0f9a1958833c514a7a3d352e36c7e1eb129e9abe79b50aa5fdc7bbf5df282d917aba49889ec6cf9f14ba4faefbae8a93ac403ad97f896bb16d2fde539c6243fdb60b1fb5afdf6ff9c5ddd25d755c7bbf2efbcbb6a6087e44cff57b9b23b71022eda99d9f7f0133ab1fe174c888a8d4969b5d99eac9b9235a95b0fefc0f1555aed12b16867b02e39f21f820b3363))
(br 105
(br 134
(pk 4 7 0x6ff331b2c8a3e61997362e97)
(br 129
(br 90
(pk 7 25 0xfbb10cf62035dc2ceb6edb08e5a110cb884447c5d62032175677052e696bba4e25b93116592ecb189f7ed2ee8f3550d53e6b2a996b667dec034bbae3c66397aa13b05eccea2df5d094263f38847c7d8b9365bf905d0d0ec84860bbd8d77e21109d91f3)
(br 180
(pk 9 25 0x379ed6e0b2de7c11e7d965eeb53ef74b999ac747548b2d8de177cfd50ba6b2c51cee09f4b7662b759657a840bddc1733a16877e5b3da5deec78106bcebf9b154c6020496cce43d6bbaf46b4a21255ea686d60dce1545d2e927fcd83a3dfb81884ec2131246cb22e531f31e67cf86b4796e0b35d8b825ea6f2c5df54e331e235eaee3796e24b76685ee79999df500c0717674b96dee0b5dd8f0fe11cffac50b39ed358f332faecb7735b71964554b87d9e2d9d47dadb3d7ecfddd579ff977260bba9543e93d1188b7d65ffb87b67c7d2406ceea0b07fdd2e3b9b33e1f75d7a3b3333fd415ec12fc7d4fa105e1221c799ef75dc265925d51cad6cf2bf30314242d7ebd3335bdc3e84b62de7c55632586fffd12f71199b54b1422b2ffadc9997365f8aca69acf4d82d4770cda37a480a5f1fed)
(pk 8 30 0xcf6faf4b65f052efbe8512f158ec36e2dca5b5513e8bc6df36c5b955449bcbea591bebe31854d1599ef4bbe76e4c79aaea8f1948b3ae5b332fad092a2a4b3b96591b053d2d0e8cdd77c46eb4d145b78ca458a495af54a28de923bcf99ef62c5961314af497aa4a28ccd7b2ccec57a38e3798f3faa896c0f9da7c48cb10dddbe378cdd25140edb33fcccccfc48b9aa432e18b3e423e03)))
(br 103
(pk 2 2 0x3df2f33)
(br 87
(pk 0 0 0x0)
(br 127
(pk 0 0 0x0)
(br 80
(pk 2 1 0x1bd9f)
(br 86
(pk 6 11 0x7be56b133f9d96d3ce58def8ab1b05f3e7d39155eccc7217670de37edcb7bb05c09ac07625bf050884556a1f)
(pk 9 30 0x1a86b178ee9a32b866fb680fa19b6beeccfe58de235e9aa1feaeb33f146b75c183eeba783e147bfc9b4f704c751524d9659ff7b75b34b9aa5ba11fe70de44add83705d61e3dcbbdf5ea296b4f7511908199f137df31039342ccf995d69380c92977b67269f886dec4155ee7212d5dac583019be2df54b88c3ef7c1425d085dd46f6b17886691211b10aaf6233565c2ab7329c43ef3604ceb79a3bb930fb950965ee4df1ba2230533b3ecf2f3a8eb6e5f99e69ac3e62755b425dfbcd89b029af52df3a12db2c3c9ba90f7c176289f2c9b2b701c7dc1354ba12db3085c1bf23c3e972dbdf359a96597aa2df58b444a9f41573f24e5658abd99f15c3723516dee3f034482d4f82f6200f385576cf1703a721f83807d60b7be3fc8c07057bbac462af7ce743021b207a87f8de07a799f3df565cb1cb334a10821fb8bcd9ac17213545034b2722fd0adfa83fd61ac5cbf4229c60f8c16b14b8110a1a0d37fff3956c239f17eccbf1772a6e78016bea8ae180cb78303ed501ea6b67dd6cb4b88d34f67d2d92a28425b67a2cc3172f2b63))))))))
(br 95
(br 133
(pk 0 0 0x0)
(br 91
(pk 7 19 0x43310b75c43304552e0bc924cd350df74cbb71f99fa7ab85bddcd9f4546d172f1ec6f491ed0862520bbe976d575a7a5dac57eb26b066b2491639bb03a2a6ae3362b3ee7c72a8e07576cf5e8acd925f5747b6a32e1d6288ebaeb8bdf837dd85)
(pk 9 27 0x12649f2e9cb34d8ac334d81d9ee40a64608ea15acaecf15f28fc0b9f42397d33da8b4fa9b8a195d45873a854c9ab3e49ba3acdb3cd464af33d362acf9b524d457d63f458be210f7b965ca7b051bd3574ee666d3c7f767266b5d8863f3eca0fbe621726c8710e43ad9b26d8b08e2deb2591e5d8168f6c8bb9bc9b8b4f311794ffbe6961aa6cbb6790b8aea2cc5e30c6682ef7d9e64e2d2c6f9799f3f30d5deb05c7ec35eda7ab84b154f7310a062bfe558ab8288610deccfea7bfc5a78243957588ac4b051f8ae621905ae8879b231c703a15e49f82e568f3417b01684f6bae23f75ea26820a7f3af4f6097e059b7be7fb8b3cbf60b4f1fe8e449a158cf574d9f515249b6865749453e9ab5857a6fdf249aaec641486e42e1bdd12135ba627bfe355e7be5fff2fc26eecd4e8bdf5888dc7abae8a35c3989b2ef0c73e4ddd8e367d7e6cba2231c703a1cc175988ca68bde305a3d86b90b9ef9826b0485bd446bd05a2b3e87744454f8acd45e2a8c85cd2cb290fe42efa9abdccd27cae2ae41574bbd61a813e55c81d1cdd038e2ae447e8761a648717cb2ec4bddb950999ff71324dbaf62c34fa0aabd963573cd949ea17b7)))
(br 131
(br 174
(pk 7 18 0x1574c5d73960c7f330561bc62ffa978037eea8b1c90cea4b00e66174b887d1393529c45c924b8a682d8372829a818dcc18fccd78cf94588850409b453ee2f1865ae3d4369982fa8bc2cd96403eb)
(br 129
(pk 8 27 0x4d9373cd9670e3074d13168660ac5ff0514e6b0c5697eeb9bc5efbeb604e8a4d772c80e977275724f53df2de085b0ba6b3dbe93b55fe1ae6daa5f0bb3cb29aeb7be2f5dc4db3b3cb2eb31572d8da92ff33ee87239ea595dc5ecf5a49f5b7587f126cb829313057e030bc28055dc126991a374b633cd7bf58e48fcf2ecb80eba32175fbdd770bf3dc12c95c45d496160c56cb598ff01968c8aab1052daf4cc538042f5bf7fbc4d98bac0692ea660aefb7)
(br 159
(pk 8 19 0x3335c5d71578c32f7a5c5f3c7342c0c57cd55cee71117f80c31148ee3fcfe2aebbc7d65fb3dd64b1ff679694617357ba129b7e1e18935b42b381f06696ec90d0b792dd431e0aeef180c31eb249f88f97338ff6abbaf525d40806fdac6d18b8821f59a8d7ff1937534b4b95ca08eb9a538887b18b94285c0fbe137df05ffa9f55e295ebacb678d776b4b9358201f70037ee538f3dd44b9567f4401dfe0caf)
(br 189
(pk 9 28 0x71cfcdadc47ad67afd34b7290e3bb2c4fe6630c2938a488c1d336acd8f79d6e5bb1b2c838026f96cd751fdd77296cb2e3d91acd49b9ef70a6ec7bdfdb9649bea579d59f2a6a936d465346a13e04fa12bbdd807c64da3c5bd59a9c2c5f93776bd24cae59182b44662cfadd6229daa939ff5a6faf4931c711b3e572c9883a222ae096f2426ffe0e2abb81a5dd49634e60e6cc428da2315e46c14b6190b354ca2bde8652a51b4e5a67926659eb0c8880cbc2a8035dcd941b175828bc7b058aa5b5e98dbac5f9d77354a33578c5ebb3daee2aa25a1817524b4b151aa93362315e320abba4f9a582f89366a679aeb33f64cecc3f9526eefbc01b597f7c013d81aee4ddb927bb2c9779e2924f9fc332e672a14a5cf6d4d519355d8ffd4cc47a4fb8223671fdd40bc42c02b404b71aee219b5e3744bfeb332c9379e2a38fdeff)
(pk 8 18 0x17177af07e73d816ec5181817bc0bdddbcd889ce653a9c41d0f5eb6847d60b9aa063de75e88dd4a85bebf399338ff6d119462596a68fb9f12cad4ed459f2aeabd5d8cc919cca926bedcfe77af5aaa95512d37c075165188d25d59862f7dd675bd9b5773e76f7b2d54aec52d53dfef6865ee614bbb711cd9ef9edd651aa44692ccb20e26e497aaf2e1ef9cc384b82030a669d10a197aceb232d750b)))))
(br 123
(pk 9 25 0x970fb0796c555dcba28fb073bda8af7513ef85531096c497ba6a042c738ac9406046f451a83e9c5d81cf0d60e31111733bbc14563f7b0fdb201f9dca3796405aad0c567e97b70ac038acf250b9361ed51fac4030b82982cf3df7b2f1aee9af2a17ea27bf7715cc19a01bdfabc7ffdf1891e3f82862cf722a649bdfc417819efa2bea492f7671cb2c44bb7ceb5181aec55247d9efab81fd1455c730cd60a46dd66457d51cb5ce023969368b9242e5672aecb29aeb1585c5f9e0e80e6a8144afc936a2cf5dc44d933deccbb7351ba2dc3c5c57ef0c6e3f04d5aabb864f7c3c0c946f1a4b2032e01290aa54eb5f98604a8e499430a4f7c065c9329c118fd5dc14d80a8ebb98244223f5dc53964fe154057e4bfbe23960a817d0b8eb0f6bc2e39b123c55efa6c0788fa2abb354da4b2cb21710cc4715d03aead3dc11a47ed6f7c93b047f16f2c037671310a0bcc3549c73d091572bac6246cb26472eb017040c1432fa6a8bb4f4d8aedc92e21a4e3195d22d1456597b1361eba49b3c60df85dd7deff)
(br 99
(pk 8 24 0x3f1548fbf44faec3c61bc2e7f36a24d73869036191629159aaa702eaf1fed45765978dffbb82e759ec939958e77288b2b15dc86cab8fe2a8f3ff2e394be78afc4bc2b8aa6a3f7581efc3fb13ff2ee287020bad9d6431b4160be78431f82c7f039cea87f623c62ecc17bb4b82add80c6f15b59b26c283fd89a82da89f6d3d775fd896c469b35150b9a5a9f01b4f3fda1a3d13e7fc088c9a6ffee90d3719629b5b2a9b8f88431ca431fb88bc285eb7d925c8821f3954e406e52f1f5e31739aeb5d57f7dc3)
(br 173
(pk 0 0 0x0)
(br 85
(pk 6 15 0x6c92cae067f9c72c7b9767aec574bb51a85c8f05ea5d8317ffbeebb515c70381225dd05d9e01745d69b75963f12d6f7e2d95c7ebb0252e25add9e7bfc6c4ce6aba647f)
(br 153
(pk 5 12 0x196ffcbf7cd574da378c3253103caf170f6ff728de5e5db13df9705)
(br 91
(pk 9 30 0x339ec6a96e5f44e72a6ab144793911d530e49def98852b42b43e78de17a4eda1fa485feecf1bca0ea23fee9af0701ccbd79aaeb0c5dd6973df0a72e187feac91bd967d159285dec7ffbeeca9f21a6c8afa1952a335654e24e7fa886f232c4173f343d52a8673f2f8936f67311622a1f8c5d6e1be75e17c492969c9edada882f75d79eda8a48d57fbe94fc4970a5fed41ffca2f3353fcadc3da8ac4d7821fed669fa8fb8ff671fbfe15395ca31885ee818ff3549c0e5a074a31272a894381d745c6bd4ff9f94100eb503b863fcd7b51717ca9c3188e70fdf124036d7be876862e071fb8673a88f7c5ec453e6b171590d357cb86dc6eb60c63d7bf1fe9a6a223d2ee25714bfc6b27178d3e4e9c0c7faeb548b28daff72e83b3dc31fb1d12857e275cebedeff1ff2e30dec3f7be7d2f0f77e6a72dd765eee3578ffb103679344befb3f512feddc3348d48f0572cc343aaf23c5d74b298e8bc37d750e2ed3ce5ef9d6d79ca495dabfc188b8392596ba7e16def81b3dc19770c765)
(pk 7 19 0x60c665c92bee4dd925ec5c128c0e3f15c23f372ee7e7d8620e2b9f8f3837e78925c7eb722cac37b2cff170863fabceb2b85c7f74b43fd5c4a2bdca5a2a67eb1472e2b6b3a22b2b8b911cff051f67e2f9b05d75ca0a1507e73ae2bdda88ff2f4d04f10bd15a19f4b494bbbb2378b8965b10cae7fafcff896bf10cfba7b2d74d7df))))))))))))))
(br 113
(br 133
(pk 7 22 0x1d13b6795670ac36157797ebe8ffd938fc6d3b69e13de6935d1f183bf70f3bd862bbac52ef1dc14d6d0cdf7225c292b2d8ff7ee99f5e2e9d92f354623d8f1f308364661ab0bcbbcd7583dc9bccd6d33182b5e15eecb8185ef7d121f69b3b30ed9d8f3d18b2fb6f14f9a597acccc30a9798c11e94aaef998eec1916a9611ca355e074df31986ba065ff3bdf8a9b)
(br 127
(br 134
(pk 4 12 0x36edbdaa7dee46e8ad56bb5faeeea9b)
(br 105
(pk 5 9 0xd32455d472da01856d23d360b3d94dd666e1a5d61ecf)
(br 159
(br 96
(pk 8 27 0x479133bafdab5777e8a0837c144fb1e7ddf9827b4120367e5476a7c2675b385c14be6092c30462444244dd77ea7d837ea5d77798ebbf351a77b9e1a098bad13e2b7f361d571b66a6df5dfa27d7763cc14b9b23b0582cc9861bcc8f8c0b1edeb0d8295e15d1ed63adc9b22a9820abb8a8cea7f6c760b055b578561e71b7cdd85bd6b617eb534d1368aed9827d84c6b5b058be1e35dd8d62e112af1)
(br 86
(pk 6 16 0x1d409afdca89fff8ecaf60d9e3395155ea3d8b0179c06bed04772d9f44dd7a217dedff3ed7a8a97678ec897e56d33045753)
(br 131
(pk 9 24 0x5e8994f3683c2ee52dbae594bd5f3e8ac0583c8f49c60b9447ce6d75cbe2b3fda749eb0d7d6134d53ec1a4aedd5f22bf19cf59e9692bb69cda3bb06e52f9b6f69ad5791e29cdb15dcb4e6d729acc4223f7cbdbacfb34eb5bcf1772a975dff149fe232db4ee5759b5a99e66e759f59fd17515b0c254423a7118fa2e92973fc56542b1c9b7ac281b81ce51e0fd315db602db6ffb0cd0574583722d3385b7ccfe3015ac3cbd938aeb62221819d1050ec91f99abf3eaf49239cebdeb04ca7269d7b6258aaf34b8867d7457b0e82687483154454f988faeb5708adfbe3d8cf137c83dd133f8d8ee7ffae07bee726e2dca110a17ef65a6b7fc1ef93ecd6175157282bae5b5e988065660838c5a4785e72d9d703613fc0d96c8f2369c54bf6d33ef457d633df20aea0f158960da5c2deda7caf)
(pk 9 30 0xb5a78a5d120de6131f8feb1017ff9885b6dd72825b78cc6cbe0de7016df2bbf5845466e9396cf6696f18af3ebac132ba5c3710de36dba34fbcceb2582e75aaa725c2b766e6315f8af69cfa5375816fff7c885ead6db896c1bcf5782deb6d83d6275cd5dbdfce538972b9371e63a2ad3afc7f3ffac1ee6b6caee8886b562eb5f812536a27ffbec18570445505bfeb42e5753f37394c1409618ad1e23cff9ae66ca7373515e625307bac433ffd9063b7ed0c39a79f5b09ecff221139509310795cca64b31ebb1706e56798163f63c0e7fba2f3bf1599c6e21bb2f92b9898ae5fedbadd9158969703bda53adcf07bbfceeb06cae06c62bfe4dd4cffaa865b49cebb3d7eeb3fd34a76a21ff53d1f2e2b02e27dac7f9a73fc15b422163af3d5e05845b4c31fe27ce0cb813eb8a2d931a15c36bb7bfa649cdf394d1ffef8235e8cdd1583d7936e3b4e17744fa0a0f14b0ba8acff75b1ed44a65b46a4ad03))))
(pk 8 30 0xe7da130505bac888443d6249597dd6cfb1e53453ae6b3c88510f2f428fc44770dcb67b04f8cdd52bef3390d93f89f15c3ff6bad9e2f9d67e8f5a798ae0e854fc09938db4796d276b0fcb6f725860ad1f96dc4c6dd7e090639210b3dc7f8f30bde5d9fce713969d36137a62b9d9fee38ce4c3cf76b760e39dc8462abbdb08d9efff55df75c2324cfd38ad68b76241b3e0769884fccf152e5380715d6c97f86c0f98905c942212aa929b93ae78d27d67d1a0a620ac68e328c0ec69723f15649462f758aadd081bdf))))
(br 131
(br 109
(br 42
(pk 8 22 0xef0dde6bf351266cae2f7044c3b5899425adaaf3583fffbae3901c7ec6ddef62303a1f9fcffc472fd061ee27825896910ca3f705475e84f430376fa1d1e2b8b6c3051fc7ed4119b7a22221a240f03c4f3ee8e54df458f3962a7d11da19cb836e5a88e211dfa577b4372d9826318cbc6098d11cca71b8710c875060b9da73fc57d62fc14371ff7a6d0936c57ff982418286e75cbd1e179115c5eff2e950b27ec617bacac23d74c24f9a787ceeaf63975c574cb767dde5643f04b447bbec46b0a493b0e56ded5f95d6e22ef7d2dda67e0dd7acfbbda99e67bf75de31160c562bbe96ceb219982ddcb)
(br 161
(pk 8 16 0x69c4dd30ce5de17892f7d147816df0fea0adcf33d96f2c744fc2196fcc1bfb5ee2db04cbb716d064b1f5a9de2fad9ece5e669be83fb0e6986dc83570ab4c633961d75cb4be291ad07745b0e07eb72c46ef891c91f847289350f73cb44777911d1e3963f9eb3da23d5d9e2b9fcf37b5bb4cd45f61a1cba161782dc9e683220b23578abd9e60e845412f8f67e2dd0cf34788c89e080e0b6ca43c4f8c107b50abbf4e6c890ff843d14409d32261cd65a746e8e5a97e6783cbe2f4dbf4151e22f6e4eeb3e87151fd85a6aa73881dff7041647bdc12078febeb73d9af599655e7efd3feb40ad4d3ab9ec04915bdb)
(pk 9 29 0x61ea744ba2abf35b08e029532f575adc0eccba263319bed5e0ca13610f657cadfa9feabc66e9b69ef45fade0813bd75b5ed3a3c478ca9b149c61108fba262682dd1fcb6dbd36b70a99512e099b3f2c8b03b6825ad3b17f7a688a56e2a0e89b05cb6bc9b6d1dafd9eeb4d610e72d987826e5878a8fc7f19bdd2b88f618bd3607476b789f0cee82adc7ebd15b08e5f4ebf1b6f0790ecf8fd857a5e159b03ba623c7666328ac14d675729b07addd64604c447e0b740a7215995a7bd1c91b085627db781c1ed34db51369b1ddea8ef1a1db67b05bcd6826fa09ac826577fcb7d1698db7b2de0c4d9b2bc89acbf7b8a9afad579a61fe3f9b5fa6953516ce5739f1cbd8fd9a2b74abcb6d44b61c47b3cb08f53eaee0aa9ded3581c1d199a6665fbdc4d372c3c5778c75859166195d35c5ef962b91048f602deee2bd2336eb20de604bfe116315e53f7e0f55e6b6087b1af5e59a8913ae27cc101f36b669fa24d91b0fc8132acfdbc90d95ecbd1332fac9accebf197e579d713e0a5bef)))
(br 103
(pk 9 32 0x34c562ba6c56bfde3112cd633eb0aded5223058eb396b30d7a593688a684e4aac93d447b4c7789368b9913f2e5097e369b6c091a483418b5abb91ef8986efd5e8d2e52daaf5dca762cb21378426225f2cb9416d372c5af55796fa9a622461dc23d5985634e7c8aaf1982e5ac26e55ebde6cb60634d988cbdde63c72162bc375ebf44b0257726cadef9b4b6f72c8cfa916131787872561e7ff72221cfb89bbc779b34d658b00cbc92eb7a0c5a7d5366b0bded09f7c00cfe65661acadcdc66925ae8b16eab6fa7fc28c57b947771b14336cd8a73dc4e4924ad126dff2159788fac3fe329ca44da2d1375cd91f24cc3eb099b954b160fd317cd0ea6569dc13fde3155a8fbe0b3d9ac623df2f77987a69a17cd9d4265609af9b28cfac8f0a75778cd85d4f6fd345c9b627c7ffdf3df368ac462272a38e5a24de3cc7b37e98f0beaeb23eae1c4db95e8a239893da69be45a4e756637f4da72d26d6591e2aebcf3df75b5)
(br 97
(pk 7 23 0x1b43f8d119b281fbcdacb6bd7a2aa9d37982c46f7b7cb17205e3f38cb17f4fbc71ca363c26e08c6f7572c8ffd3d77de62e162179c57a8f607e9989ff69be854ffdd83f297c896fd0bba8c5760bcecb09e791a31e2393a2bd1712cdf118abacccac1581c165263057a6518b88d62063dd7731ee4a9a61e2b819d4692cb6cac57bb30defc9)
(pk 9 39 0x519fb1ab13a29b6b7441457bc659369861b8c5a7a6bf47a2238e572af9b03cccbf4d2f88e74d9ac6b31f7c1747c387f5a1cdfa9599c1ccb67e22f9a79b1becc7e5baf0f7d368496b92d27fb4f0ed791e229a3f4681ccfdff22af34f2c8f4d114db432d1eb5f0f9ef63ab3a34dcd35c11f736f91e848788e1cceda7be8d9a7af2d1e99858ef677b2a77be91a7bc20f4cebef911345ecb47e077eb891e2ac20b55dd80cc2d45b678d7fbe3167977112db3ccfd16d10ecd3eab8d361ba20e30dd1293dfeaf669ba2bf752b8580c35af8c444437bb94579633fafb44dcff3740575d7e45b8db0c39a6cecf34d9e6b88cfbc9a14b5ef74ce5456ab01af7acc18fe1d13fb30866b011f82eac246c062251a366ccfb9516397bee562dcdd7a7beb6d3873a3ee19669d159134aebe6a328a59c6b1ccd2bcdbddc4b2c30d3cd9b58b2db9535ed5d8726d358669abb89642c4d9ac0f9af6c251aeebd2d90680c8f2bcfa37dfaf7616728d1a3972ddeb0a29a895dd1a1be2d89877275e997488a95c91d5a6e0a346b479d41d33c953e46ea25b30f59772db882fda5705c899c5ecf1185dd67b5a44ddc382e062a6b47))))
(br 153
(pk 7 28 0x4aea7f90d63da18aab1ef71d3877b6133d2a49a9860a9b6592ec60daf83dc175744157e897128cf6db3f1b7774398c44552bfbe3da4f6933c86716b3a99fdfba1f8476ec44ba56d858941b5bcf9b6b4db1f36cf513e31037eeab)
(br 101
(pk 5 16 0x577fd8c0c1b358aaf767a1c0f49baef186d556f7c3e7b)
(br 109
(pk 5 15 0x12fdd366879cae727b15f1ee09060b4933f79ad9f87)
(br 129
(pk 9 27 0x31f9eab69a6bbcec0526cceacb6618456b1fd5966bf399fada62b8ecdbcf0fa684fbc675b141de16769c919fb61f05a3e34cf3af3b4cb6259e93657cf869e366c9b519ffce4d95e723fd68b8091d6b738183dc0d6aef05142e7f82d473d87cceea7a4da6b69ad56cfb4efc0bf7cea610d756329691b965b09b0986e3f5110fb5e75f7c167de8a283e2ec7857ce5b658afba6bc0c7c774c4b36ee4691a1f172ef9f33e692c9a746c178915877367d298a22958968bb8b4d0fbe34bbe7d3477b6699a4369ab09828ae8daf5af234f455589b7ee94cf14d36d0b598074ecc757ac23c9d13e6b699b777237381f621daafdc1de8689f0b452ac6de7e86cee48d1457ecfcb2af1e0e5a651bae652f9b2b4f7c9770f1ed1a94a6cfb88ef6c0ab6b1ef33ed31dbdeafea67031479d37b6660b9ffde4582a6b89b4c17c84ca63bbac5163c3e3d053e71ddd61bbf43ea3aada18fe0b0982b8c68aab101a3c3dbf5f3d552571ecf4166b67fdf2f)
(pk 9 32 0x3c3115db6c21318951eff7e710d27c293f869f7b34dbac6918ac4ae4433ef098d2a9188fe93e47ac5d7c4b43dfab4ca959c624d60fa3fedca77718968a21335a24d457a6dd6d349d14a9d875667db5f7717f3a2888a5a6a95b030339a07b7747783cbacc67d4e25dea69bade89607b59587752630302e05fbcbde335818a2c1a25d65335098d251a6bdd528ae26500f3b5f1a269dafdef8bcb16369858bb77cf36d1a11388af341791f72a2bf58466cb72685e2e6dab954d8765eeb22ea4562a0474d5adbdaf8d0885efc04765f7829354ce21e0ae2adcd23c71acc16276cc6be376cbc27d4222ef6fde7247b5e89045c18d7d9ac7dad3bd9f71a381f38ccef1307b5e34bdf35afc0ed4359d9e3cef7ee97763030351179d91331a59cd60f55e5b5bc6aee06d33908dd61a635fbdf0b2ea8c0f34eef9e94db46aeb2da6da2569a124591a53986a903a284c162b18aac9b22635d2d975adec2207dc8771a35eeb9a6b5dce5b66de7145ef8712bb1dbbbdcb2b39fed32a7be690ad99c6fd9f4a7b99fac62e2c605a8c2246eddd032eb6c9))))))))
(br 133
(pk 0 0 0x0)
(br 111
(br 135
(pk 6 16 0x154bdd65a529db5e2961a4d798a6cdc6fae5b5e4233d290bab53186c17bbf2edc9b5bbacc48b19888181b2af89c42db604710b11bd32c454fb06c1abbec34c645ab81b97)
(br 127
(br 134
(pk 0 0 0x0)
(br 165
(pk 5 21 0x1bbdde6ba2a6f99db22d60d5c552ebe8c42ba65d61977f46aba56b74d946bb85c7a03)
(pk 9 29 0x6a1eee9d65714a4f9b57ad35f0afde16f70ff2faaf77dde27fcbc23e62bab98beb79ccf47a6e5ca7c226192d8303729f5712def9c266d2bb89096cf6c7bddb79daf116db84bce2ff850bdf4875a985a7243dc3f5bce0ac23fafbce6c117b83cdf5df4de723c112fe7c2286130579844127fc44ce8f08c91f99ff496057e7aee73e8294e616deb0165b14e25bf4376de76b0d9247d227447b2996c29c266ab59ec5bdc3603024e4dee8f37c1e03e6fbc473974af848d3227ba9f19f03fda5e61eb3067e11ba04a5c22d5e61b1ae6c6b939c5dce07f20be3097ca753e84db89f2eb50d81b0b1fe02436dbd366f96b6df4bb773bdff2a9e65f939c212f23d71098808fa3da1b1549338ab896b12d18b4ceff31085927bbe70bdb82f0e25be63f2fbdfac5f1c7d138858cfeb39357fd01d2fce17fa32471779be4741ec2bf361b01018c5771ec485f45860f3af85e15096f9e5338cd3cc5f1b8e3678fc1fd6670de6cfa676a7bbae349863f44ba326ac3d8d61e61a5d7a5a22bb247abb8549b177e81f7444152e53d0e8f59e51917d101b9266e6fbbc5eb72b)))
(br 129
(br 109
(pk 8 30 0x1fa1ecf1d92eae67b0cbba6ab4d83695ee796a11dee5e5abbd51216ec51607ab963a7b8232dee5eff1b74ed51f709eec62c6adaadbcaeef69add294c47c52af3dd66ca5d35986d67245a29b35d1be1ecf0ae166c96cfa1b9ac960a7560cd660c1f9ef68b574d9595de69654e1a55efa2d0bd13a257a68446309616aeef05eb0955cef7b71b3e82a6cd8ff017982c45d7dcf7abce4d830f951eb2699355e0b5b827c2658e103e6c290747fadea05f581f74933437cd97a2f18f370982deeba9a0ddb413e46d52d7af40f0485efab72cbac2bbc3a91f96ef5b51c75a3dec932eab837a867fd682657fd0b51fc980b7b7792736f73a247913fe479262229cdf630ae16f37bb073a1)
(br 103
(pk 7 20 0x1fa3af4d08be9b11e5ee4c6b2d55aa50eb4d9968ac6f7c8782d25084b132ee4da15df0dc888b8527f7a9a77492533ec8b678bccc6b01e148b664182c6201756d684a311ea05bbc458f9b8a27dfaae36f78c3c4e37408651799)
(pk 9 28 0x177155ee49bcd0944f95dd6977102669ab8ba6d57bdceb1534694b8ae84ba2cc85242f418264257f6927ace8b94fa34ba99cb0ae32a7c3de623f4cc44799eaef37bb890aad8623d96046f85dd5ed1fccfcb717b90aeef355910bc6253853b2c75cb42a7cccaeb49b2bf780272cdbd42adddeeef1bc16519b27b78a6965af29bad2e1f0a71b5dcda22cf2c808ac5799f5629e33879680aac56f6e5b3cbccbeb05ecd9dd6ab9b093cb3d05dd604a4b4c375dccc5f346b0a3383fa2cf612ca22d31ebf42e87534af741729b5eeb36b08c8f33ceee696c355ce8f8df22bb0d562bdd79c14eb369a3d4588b5d2d4d05011f089fa9b35947029ff2faaf5a629de796d3c6f3fdd73a5b82bb96dfacecfb5102513e0b479775716fbc759b6d32c048d7d14d2d1e86e8f10cb2f97e8a46b311af3d326225733f7bd80977db8d3f4dfa6d7ffac0f34fad36c2b71fcae7ead1114c903eea100a35e70fe8926ecbda32cf78c57a6b4d57bacc317b6f11f7db)))
(pk 9 28 0x1fd6222f0da55df1288cd054572934a9f47a11e9648966c0dc4896ac6f9bc4d86cac4a65cd9fe0ab722cbe761107e112aa476ab1722a5c0c45490ddd0fcff2487b18c66b1795cb66638d9d8bd7a66572d955d0bcbecf698aa6c22d6da67b5d5b9a61ecd34d5d616959ac13ba667115cdc9037307abf54f9b5c44799fb45afa9a2a5f01b95ae9065f4d87eb6fdeae27d6b19db82cb25ef59a850883a713e7ac66e0b7b889866b7b58def71d837267e7b7f5d911d41a8e1fbd9ee0a65b585a9f0fc5a16ae0867e538259ad6c9b848a751eac0b7122be6f8935ea4bb27fb8b433520c57a8e2257c22ad6d0967be4b429dc45fff2bbddfae4c169bf3053f58f785749379a9f3085ffff5bf54f926f37b509259ffe4ca3911b8f32af6b2dee6f9260fb7ce1b0373ad6d75ee2275cd2b8d935cdadc66df79b3c1baac15a6575bbdc470975f479e16a3cc6ed37bae88adcac7b16f583a61726ff88ae86e2b9217dad0975c567b53eb77e8786c3aebb9c4556a7dfa1b2badc2f6c57177b76d94faeeae76437eb3ffe615edcd11bcff2d1ebcc2cb79b2d4e05e9fc4c79c563bef3accb3dc9716124915b8bd9e0355cba1))))
(br 86
(pk 0 0 0x0)
(br 105
(pk 7 36 0x2c3f8dbec4cb16f2ccbeb135397c0e6d6bd370e09f548ff4c6b0fe0eb83aa22392a68784d3b7ce1ce705888fca43f0799dc918b247959a712304447efd65971b54207dd8bbcf4ae2bf937453072402b13b0d8559721fdf)
(br 109
(br 131
(br 129
(pk 8 19 0x5255e55f366b2bb92fee82f0f0adb3688d846b1cbaa8e3d7d6dec29b08a6e4937348b11bf4eb61ba8f779de7b116d92610e6c7fab9b77e19a7c7790db67f0c9fe5fbd81225982636596eaf16c37130fe6987f99e603f5bad888f55e3fff5e3b5e74d07e75b8a4da7d6bd8524830479fac7fcd92e635716f8275959af0798db2d12e0afc83ba67ef0232c835d31b95fe5969c5632f3b932df2d0cca24da296bceb5d149b5841e63679a7e8fe294d9b5d5a63b05add84d6efdbcf)
(pk 9 31 0x47cd9d775a70789bcb5f9acae3f6d9875235ae9484b2b88f637b5471e9ed1b9b65707113e6307343ef3bcf421fe8c757b4fad7e1902d8bc751dc124d77dd71ff7e58b50bccdda7da4572201d3fde6e4ef39073f811fedfa6cc6ef75611fe7a7b93e1edcbbcdf2a3f6fcb622ef304635703847f5f9dd1e6c1b97e9d63778e39779fd7e93f963f6fcb6cb10c145b9b79837228308bfe259b60a371b39603acbef1feef36bfe63625b8207659069b622dbc74d09bfe6312eaf5f3cc8f282636f1cfd1b98d13ecb6b15384937ea6d7b994f49c0ed55d2b9ac44ff39344980eabafcdbef76965b09af3f0cb7de67bce6a93767a4f97db6dc397b0cb74447acb2a708ed380e83f543dc9f5d2ddc8d79624e6c78ea0eaf2ed88fc47e1e23911ee4b65f6175c47395c7f5f8f65205d0dfe46ce50f6bcd154b2c076dcf1eaf51c234992e01dce61b19f9fa0dc1ee0b6f631178e1141b2f3cfff103db5de4dc0806245480bfc449b6e6181d11a248f2b))
(br 151
(pk 9 27 0x11fd50e6d03a281d391a4a711f342fe08c79e14f4f8ff17cfcdb13e225fa0cbaf325838c3ded79975c9fcfd11ec630fcd5ddebb157bebda6c97d53b79c7615e1879c4c559675cd6a26b8e599e23c693676c7ef35df2bbae5f2af3a211f5a3eee71764a3fcf52179be37fada614bb75b53f5c4a872d4ec9bb585576b71f83c9457aefbaee8839ba49a4e531a4dae28f3ac3d76ef79e73ada89435f5e77d1288ef5850d907f10473e79799c7f686f33ec38e88bcd7383de381335b3f3aef82f593729c2bbac55afba0f5f9718c5e7fcc33edf8d667cf2d8ae587ee8a250e0a7d493699d28aa2cd47f8cf0f3f0fcffec81ec1112e8ddfa224fc37f6f5962cb682973e92f4f8c67d53f524b917eab8ec58e86abdda4d103cfd9667bb368af103c179f96d7f9e498fe221bbf7827580fbf1544e5bf4764de24d0a4d65aba0c9b81)
(pk 8 25 0x6b6320d9667abd0e6d05b3c659fbf6ec377138a6e11e8699eece524da2a29bada8c69b817de7dba32dc4ff430fc45de1f9373d1e75850bc167fa2c9acff69f58f6a9a99f366d152c48dd97774d60759e727d17616d5aa4d9575a64cbb8701d5b2efbd5c7f8ff57bf8ceaef1c56abc576b2ecfc3f0a23e60b6541ef339bf8ad9ec79b40495147fc49bcb8bfab9250e12d9d5ee817623d7510d4dc4d4df8b6c973f93e19c1eba722a6b762dbfe5c6adabf19ebac26ce74d8bc6587e99b4524a9abbe8abb4498e1ccfaf1ffc4873d21fab6cfe153b)))
(pk 6 26 0x12ee27d80c621550ee3e3ac59e89751d9e3bdf11986db0184d35b7b3dd6f6aebbd2e861d14fb6d2af344377588bbc3f7e673219d782c2ea118afc54fb67b4d9d85c76eec940ecb))))))))),
(br 66
(br 109
(br 157
(pk 8 21 0x1740b69c54ff59307b56731ebad77b99e1c72fe91ed3ac99beba633fc71afef761a4f0f8d73ff9f899639b32eaac0efd8099d14e6f2078c7ee7e83b89a90f14792a153cbb46a73186cb1cd52e543dd2692fee446bb367cd92bdc6cfa9aba8a6f8ab4ed349c8f014e87cd49e3fc87ce3988ad1998d969d0fa5ef4c89b8439b33e8e48f2d0fe1daf14b0e73945b9f2cbad4c25ace546656677107187ee3fc6b74fa41a1f3371b31bca1)
(br 135
(pk 4 12 0x948d986ba793922c4405ee61e18a213)
(br 133
(pk 6 28 0x19b81dee688da58bbad53652ed0d6287159c935c6d2a2a75a71a196ddc24789ebbebd6bc976f9aa8b08bb166611f)
(br 151
(pk 9 30 0x1a1b89c5a26a93b1e2dcf99cfae5352780ebae2840ad79bf0e671fa841cd5aa03b37b88de84f168b73d14cc546603c4f3af1af874509f199b48791169d270163d68ab7ce374cb35c6685c6a4396c9c56a61309154b880b2c7361a35cf2fa6bd9827c076a3327a52a49e09f679fe950e61b9427e984ff71103837c78ce29084b1375aa69ef709e26fd03889c44fcf962538262bdcb9ee4d704c7e076bd8b5a53e259ccd7a3ac27935ce6709ecda639b55fae2970f84cd40ec3446f5cdc457943915ae2565e714d9d085516a447de8e51c64f0fb1ef70e3ba4ab11109513654563f39ae7966345758fc2117ba5dc5147337c7e2abdd533a4f9c5af9f14f5eb508f29e037e5b1d2c9ecfa1c45270746c53cd95aa45a5cd7057e997c5a73c88f421f4e9a2073fc237a938a9ab0d3e8ffc37f)
(br 158
(pk 7 20 0xbd353310a24d4bf953321c9e22e4ed01a7909b16d507dd38fb87ec65fcbfa363690163cd5fa6319be1cec3472bf916676653159a8a5a717b55c5ae7b90cb90e2189d782b74d7cf8670e27a509ef78a9d)
(pk 9 28 0xab1e4ab541fd58a92d088a2966e0ec7885af19bb559e3f871cc2fa11cdfcd49e008e850fc6d8f34c9e1fc484c4204d442637917e3ba12ffa66a9aa54414e7915426a729cb1e0370884b9888e65be7b2937dc62efed7af48b4471cc4f0537f2a7675442d6a88d5aabf9cbda35021e23694c23aee52de8403ae67ecee391ccd452c2ed7b92852fe0b373508e8a79236875e93428e33433988b1e6a439f887dc479e5fe438113c1e4a5784f61cf8d5af9c1cdc81462f8da9e3bb088f46c39d498cd5aaf70e78f0386b99473cf83f39ee948ba60e6ed7b8ac3e442f89ee56abdc1f9e1c7f84d3ac7b95966f96969ee272cf8e6970f811ab6f6ae235cf0af3994f9dca62b69b09be85ee37d8c1b854e87cb483d9f4b8d62929480cbfa85ab9da622f7099ee14ce7301f89ca3e9721dae9dbd0d77fc32b949f038d733707e7659a2e28a1fa52987de429eb50ef6a4ec238cd74eaa4d444ff9cccef2c781cbff7108f8f2ce479288cb99cd7211ce6873e2cc00adce6638c7363c444f67c94add))))))
(br 101
(br 127
(pk 7 23 0x559f3e83c0e2d9f6e82af44f61a4dc6779030bdc8adc34e85e2aa6b0d8a676a453cae9ca687d3b9e09e5e0b6b9c4b63cb0c513d9f0f8ad7ac340b7d096c213df5d71dc15c6d3a45af586a3d8e893740367f38bc8d9a8c76289e64722b16cd24b878414fa2784fc375e5d2d2edea1)
(pk 9 32 0x5d198a92e135738af055e9373199c18eb4c71bc7241e132f5ace93aa6389918eb5d15f40f2a4ef285bcac07be9794f9f5c41f9c38cea56131b8653cc317cd29f22ce9b989e2b3183caf22e1bff1544dfb269937211542a3626e3883ce3345ea91c6759b387c4b1bd960a2793770ffe8db432115406af59faf28e0fd1f9f33f744ae2fa5d5a12ebdb98fa84ba3e2512bf65b9cfa9d1112bc84f12e76a424dcc865c326fda442222a2f3e958439dfdb5e2b2b9baeea72754f72a4ea7c57b8ac5f226fa6192f3d89628b47cfa17b1a8e43847652884f33463ce0f1599af93aea71c6e2d794d35ca2ace6e65f53e630bb62521588293735c2c42e19ae25984c88b0d58806d1713d974d552d51fd7af6ae39aefd908c98da1b0d13c4b3f16b86427936ce6c2a96a88a364dd271b6ce38daf35ff6a926e3f9dcd2771115c761adc60e30f0c844f26e7d38e01d588447822a8b6aa5b05bfc278559a7d37c541e6a25921540f4a061cdfe2b61ac25d7926e1f89ed71a23ee18bb9cd4fb7a4ed484a1f61a1e378bd324f07ce667c2c379146c5a9c9e7b05bf584d91ccffe21ae7d9eaca95ea1025d29f11713e82bdab120d3d886773dbf7))
(br 103
(pk 8 29 0x11b7993b7fb3b5e322e3d7a16bc89ee5ba15e0610c4caa2a67eda8112bd68866b9e4c3099ae7ac59f846524d728cf238b1d275e5cacd7a0cb367d622aa53f7e336da88dcd30e3ce600d0e64261f7f8e532b143b3de3d31c786db332a32f6c266d96fec8334d32e53569dd3fe546f67ca619db0a3fd8f38e1cc94b49de2b60d7e2fd0f9feab39937e0857984c3cf35dc1098a1979b6158a9ac9426dfb8ee0fd94e6f731d0194c6bc53c854ed31c6b1178ab0aacc3c326e431206472cc262b698bd37fe8d977dd145415f1db5589efa4d353e9fe2f698aa1f0d)
(br 105
(pk 8 24 0xf70789e2597e73b45617b323da89c3019dac667ad37c9b805c3c78074ce23ee713cbe2a8ac47b64153af712ff6492f8a94c4b0533673986607b187fd791eb169a8e0731e179da19472a39bd1a6be4f37c279591b4267c9b80da861c1a019861f6cd4279c8d89e5b26eff30b3ce39c86fe38c3909371ccc7960a818c7fecd0c142f87149a80e25473b4859ff2d8a19b9dc7b56817ee7d6867fdfc3f8ca2d8a04705039a8a92e1ce4d7ee48032a3ec946cc27333d3779)
(br 196
(pk 0 0 0x0)
(br 85
(pk 0 0 0x0)
(br 96
(pk 6 22 0xf26891ea86c3db3b5ed15571c44954d17b48f03a2f04fdc901d416a22189605fd0c3fde19ae3198afe5b11)
(br 133
(pk 4 8 0x33e116a538c535e8ac65d8715a8e2dcf)
(br 100
(pk 9 26 0x1a231704d96827be247a8e14fba2bf2ccb5a5f8d16593bff34e4a0f5ff8839da717f9ff21c92fca8873c074e9cc7d1b9773e038e65aa967c5e712df8f0ac9c5b6269e3e630519cfa6738ce5bd346ea74578fc95c5af45cb3e9099eb5fb63c3e631f7b22d699f4fcbe01efd8f3fcfad323c3ecb67cd0a1b3f9466bb3a3109669f58f3fdca42578e66bc29918f32ba5d42df1fb4a6fb3e9d6982986e55e8e38de927f9ed8f33450fb524958379cb179da60a9a8a458bca30fb5f7f26e4f1101907cbce038649ef680f138ba586e65e3cd4516716314c94a4df33c5057a188e397399cbcece3cdf14d1c791478fc2769cf888c21bdf8c3189910a2d146fe588ad007097ef2cb119d19fca9a7fde45cc45148616df934573abd451f38b09169d1487ce45cc4462217901b30587)
(pk 8 28 0x92422a23cd700c84cc1a9c897d13daad3873fe017fe1d85271e01b8e7f38d76a4dc8716908a739fe6a2b2500e99e49b80c039669ed71567ee8dce28b4059f3ccebaca883c5e79352526e03686474ed11df7c4215126e033c8a72868a01cf8a8aacf21853c5f124f224a707e76864dd271561225f447b2d86e9a9af676b88e83cb99ff33c3929fecb030c3ff8f962cbd31af892179224c4c23fe847d63ab135f39be033cb2cd4ff69b1fb78b42bcc64bf42ff3c38a7254e986e26a43e7c549374080257e79904f225c9f4066192cb09f9f0273b54437a4dcff80b3dd009599f3cd433873b44f4a7fe282f87355e92a4b5ed721dfe216589fa60135ccf96279fe79018acf68acf219c7))))))))))
(br 58
(br 101
(br 158
(pk 7 20 0x30b6c7a210d9e57f4d2517a647a4f2f6e80607c95d13d7ad7c58de7b0dcb6a7da096b5406223f2fe5e6d93c61b9b9ff131afee5fc3c035fef7399c2b035d09e04fd938075613efe01fbe421bf1)
(br 182
(pk 7 20 0xe5c326e27b3ef180dae653386734eaf421a514f63aeb952d79bec5b4ccc953aebaf57cc284e19531671d3dc557f98eb4d9f1908734a326ce80ddea10e6035bba35fae61ccaa771ae2781b51ee9372113)
(br 194
(pk 7 23 0x32030eebabfb4c85c35580c2afc94d9f01b9dea9c844e686a9a94524dbaef1dec98cae363f93704faf58b54b861b12e7ca31463384339ac74c23227836f77f845c35315226d529a13dcac86268a9c5a2a912ffee77313d6eaa908a70c98220335daae9eecc56086ce294e9f04deeb636e2b3e4d5589ed3bf909370abc3cf)
(br 218
(pk 8 30 0x4970c459162c06bd2ec5729650c8de15380ca32fe5555489fb8f77cf2259651c7704656bdd72506c51a2c7902db7fdef8eea79ee44874a71e5c339e70bb7f26e03f73973cb23794645d78c5a5323fc73078080ca32cb17b78553b84febb52a89d2c8db0ac9bdf0184b237ff29e67f188b2f28c77392c898a7b94df75c8b6bcbae47328dc6c5d0b6a79cb2a42add0dce2bbd91aae9bc0b70f3c71d6e65fc06e19e854bae4c85e77341111dc3797aaf60d258e197fbcd24a6a10ab0baeffaaf2983ca7908a72b)
(br 230
(pk 8 23 0x136ec567c2a9a7b6f865e48b6a2d78ee425def108ada883db6b4f734e68cb38ee0f0d8f23ccd213328c5610f6c1b3507ddf2694e5b3862aa239cd726f0c539475190dd6bc6a8b332de798b01a4b8670dae149c667878444bce67d533f8855abc507dd28e1a530ca6324229dca8a5e490891e1915217926e2b9e7c365185657346c4c06c552f7fc17e723a0d8326e5117ee13f6c55e8a5eccba29e686e23d90aa7724a167c0dadaf88854ed79a99aad9c8b69f9eb77fcf2192a82a72f2d84d034b6e368acf91637adcd722770db53dc9bfe5b1df5cca726a3a764c5e790b0c2f0f0bc4b132f943)
(pk 8 27 0x1dcfcabfbcbd14fd3aa84f8a5b16d9fca0ddfe5fcff13d96e4cb6ff9a8a75a2d70c048f49c9b816cbef2db6c362d3c80b0a6a12cdc490ce753cd5fabac32dfb88b4d2f9c96c564d136a2ff9b985fee2a9358e99ef77fc55e364dc88aac313c95aabac5b937280d0799c5fde7b2e1fb9efb61b9856c259dcce4a7912b53361aa92508507b39e06ccf89f1484cfc5b55b60deac79f7d040b67cf753d0684a02ab036f357b6c9a1931641bf702603d96dbdf3cfc258cfd9352ecd619744cb6060bccf89e2f682a7b93ecbfe3b83c55654556f7cb641a50c018c9556db65f3d90a9c54551c393ec28aff97985de2a9a987dc66f27652a2c258cb899f1b3b227a1a7c09ffce60be68ee6ad45b63e5be3b934fc2679097eeb70d85fd704dc934777b9a992ee7c552d91573))))))
(br 107
(pk 8 25 0xc28af7cd47884c148ad58f49cd3875b9375d13ce1b5cb732331923db6b735dc313f3ea3c5a2478fe938e19526e0fec8fa14e1a823ebfcbf9d351adfda7a8eb1554c7f69364236e1bf70a37d01afc559ec24dcdb32e1832504459fdc366709e649b80d56c3416bfb87550235c6b8505bdf13c043255554b213f6c2af10ce1abd5b96e06ab26e7315643be8d703354cbf5a7b8604ed1b8b7f755929ee1b13c9ba1d6cbaa96bc57b4f005b6aa96c2786f3b4f8721dbe9d0cee995b93709eba54ceab6a332b09e37e1c5e5d7d09e566ab52e991bd7f33db8fb5639dea1)
(br 109
(br 126
(pk 7 18 0x726bacf15cc449afd49ffb5c1e3cb3617b84dba14b8ed9678aa2a4f102b55c9a4af6512c1ec5a1015debd1532cf83cd167a2a4d8b0d0d79a579fad5d3f4960f22cd71171738676d9f256788935864b0d3f5ad3e7fc44c7a2669167fac4d96a9bfc3)
(br 131
(pk 8 23 0x9e8719af4e465c3997116e2f054d32d35f11ec745584c2724789e0b7f0ffd4d5bce730af5a937555520a72d33c8ce32b62396923c4cbd87341665e94e2d5b1523f7e83f3a1eaf0b79f3c836e8cc9b9587fcd116ba19c229ed562d33c899375cc1ba0d086b667245f21c9e6a9d39159375d492ac659fe74ead3b4f20bb67e8b6c6da78fd6eb155b0c9c6a3745479b126ea398d94123d56d33349c792c47901d44b48996c9b8f35650527336991e41b7e6a25a1fdcf72f9c8cae83d0e93bf4df35d5)
(pk 9 27 0x65e78d4cc872a5af74c3c7390e5eb101bb5cbb7f5ae22f58b56282ff756e7279a09ae8737d12d39a22b6bd27f3e4a2fec39d9724329a2bd15bdcf213337e8fe54cf355e8e59b080f720fae49ebfb3c7e54add29aad613417fc7f744acb6146daa2d13e1c1bf7e71aece358af9b9fec5bc9626a2dce66d0d741327b09e6488f389d93644b059fac56ef23cb1b1aeb66bee645899d30f7612fadeff9eac669b934d712dff2e8dc4dd160dca837cb4e8a18a705e181bb3c1937693b4538bdeeb47f837f95545e0b49cfa3fa7cb62867fc372583f0eb9f9e72d47e4dda45ef75a3f50ec229dda5ff53e6bbdd686ff732198db430371fbdd6c9f0fe335d549377fd7fcb05813219fe7c745ebf9e4b64b03766faed292f7687d9221c4cfb868de5af73aee772b4e72c59166fe7a9f09ed93472c7effb55c343af41ee553faf268561a6a91b7d159c32a9d11bc25557ad4cf353eb86d7137791fffa5d67c7e4dce381effaeb09c5ae79924393738a3638e556747dba13cf3243f2fdaeff651aed5270c9376c821fb3a0bbefdfe5885f71f4881)))
(br 105
(pk 7 23 0xabdcccc26184cd9bf053e8c23731f24179c92d470f0886cf80c1454d59cfa7f26b3cc3ee66d3e1cce4b0bf2c0b96a396a238ee295be70ad9bdc162a3f49d3a27996d509eece0a5337d6e2586e2b21d0af9c343bdc941bb3ef38666ce42ef39b0d11624bf722d8a7dbf8cdc55aa0477791206663f9ee8b0e7fe700d28890346c71b8ab210d86497fb63993779)
(br 92
(pk 6 18 0x6735c2dcfc32bf1dc7ac4ccb786d51596d9f45682679e2a9b60a7693c5fe770d2462fd41a21f3b0969a99b0daa9af5550ec2791135cc82dc429c4342b7)
(pk 9 42 0x21c035fc9bb09aaeb860de5ec2e1b3e5a3ecd726f7c53b5c146787d30bf2aa0d2d726ff023c89ed55d0561353358990538b45b0ebfb549b80c6357829f5152421fbe9a79cb0bdb2f9b997a1ac5c33fced53fb60ffe5e74eb0c399dae265d70ca8b74109ebad5158a9c9999c2a8e17b3c569d1551f1e6a92a7cfac28427a2ae929f417c3a6e74963c675a2b6aa28a767ccc9bb416198f14e7f26fbe0324bc8b7863cb8602cfb11f42f10b4c514b29f1d65452770c4f2fdae1f4d456ba9a66dbbf05ed7b170d252713d149a7de2d7957e984f4210fb627b4d14cdc123d13f7e6a5a658643908e9d1f4d70a345ec2ad539fecf0e45af456662acf250eca8a2f0a9cc6d2701965364d4fa9d69a27c144f70dde6b9ec2771c4eb5cb12aa8e8a93a4b86426c89ea087fa08fbefaaa0b12fdc4d5a1933a151d86a74cef20a9394d741e2b45870860b7a7b96a53dec48bc324e7ff48a5a7eb2cc9fbc332c28557d05b0d3500b5c26259102bf6ccbf49ba280ce3c321495544b39867965fde45533e789e3f8e38e76e5b))))))
(br 90
(br 97
(pk 5 14 0x10c39ae649b8760621711cd2f24beceab6592f7f5f90e7aef)
(br 159
(pk 8 32 0x2dbdff59665d54b455236666a1f44ee36863110c9ddb555ee29cfa13c2a8135cf4db36cf47d0255e971fa7c896dbe54767c3e2bcfa3465f2cb7fb3fe1cf6ddcc324387ad3ff6039c3e926b9cb877e6d844f7b2010b07bfb2d43bdc71dc1496770d2e4b1fbdb058962a87c3d3b70d96ed004d128fc32d8fff6398cbdc032fde19225ae76a489e72e1a5d8c727b60300d8dde3d21c0b878f1c3ce6ba5c7b7f09e61e1951b79cf7876101c08d96aafd96bbe3d49c7e07bf8a8e69203d32f4278f4fd9a2bc08f9daaabdee1f0598c31698e3b4e6f94632b0969f43e666d809e9a6520b8726c92a59daae4937f24cb8434b9cabd3914a496810fbdc4c3f39a1)
(br 129
(pk 8 21 0x25456d89e5183c6f30e9b945ef75e9084f35dc41ef7217d0c81924859b862509b6c29c6adde253d3fee23d8c5688b3e8a65a4ac45a4b416849b8f0563155ffd5864f651935695e15782a4ad6315eaa8aaab169189698fc25b051dde316d86acfa874f26811cf47c74bfe4ca08fdff354647b4f9c6c48e9da704aa1e8fdf4ff92cd7fd871d3da6b115ed0e24f60b5596cee63d7efb9a180e47a29eb2dfa26343cbef1d9344c828fefd35d623d3e888aa5acf97e32bd1e9aefd345967d67c430fc3d8c3dab3f7dc0e7)
(br 169
(pk 8 31 0x12f47713380cc60a66236d4c806df148d7c2237562f28fdebf7effdee4bb9b9370242bc30c91bbd134c8eced6109e66d0d52c269e08ee1e7110edfb2864d6f86ca69a8a4079cbf2f23a223b0795e330789e76b0c97b94f9cc6a3d319da9acfb8b0ce8430bb63519ea24f37d2717b6cf4dbe2ef69ce444060f5884ff77e98daa3b29ed326eab611567c2fe1c48cfb899029ff6d83855353b4265bc593c5512fa387847a594ed17b54c2e19ccfa6bf4cd3a901c5)
(pk 9 30 0x3868d9cdaad7c513c04d74d3eaf46f28db6967ccfb8725a6bf8293722a48186725849b144f29991854fbc1fc96a26e1153542387b63513f6323c7a15f5538b6c1c63ab2aafdf78c670c870937f79300b87ee33e2bcde44779f954e2aa90bf6220761e082790d6c719a5b55e21bdc86ff9c2a972ac552fc3339967c49613f1afaaab0e253e273b6d2d3033380e2b86617b8fd99ee323bbae2bc28b73a55b56377e9e38b867378c3e7d4d34d8c5e4dc052f8e6fdcb81afc2ad34513ca6ef322983cfa045ad4c2d54214e7d3f42be5c63db395597b6d2023b0be42a77791d7290c5fb370bcbe4429ec7e318828d701b3e017242a38af77afe61db9a12db673cfff0e739ae36cbda66a06670b1ae97e23bf38384df0a986724a73a3381b6d9f78dfb111cc16d33503aff14638933b4c14cc9e6109f9c06070ecc715969d0ff0c0f35cc39c032166119d44bbc4f7d19c85257ef6f732ac9b98fe189ba2d48c6a32281934e1c57e87cd70528d8e9da595a649422f229910956c6fa55b522deb7c495ff0b393b5267893e83cd54267449a26baa53a8a0f72bd16c9e0313)))))
(br 74
(br 131
(br 129
(pk 7 18 0x699b785625d31f84651bf3cc3c42dc2c7b6f3e83d4c02cf28d834ac29b3ccc49ef7a4966b704cf556e46f7b91ebd51daafd01da7864c432b469510f0c986b28b7f76c3791baa9553b8b71e30eda26ac8913308ce24f4ffad9c1236fa6980993d25caf4cac4abc263a07dd2f7543ff70de7)
(pk 9 27 0x6a37426724594c0706d120efd00a3dda5c4e96abee9a09ff07dd148deb40d8fcba0fee1f95ce01c9e698d05ce70d9a7ee1f666d89e62c7974bd4e8bd36a58cd301cba5d27ab7968a4546e61b98d8b7ba9e3b86c27ede74e94607e2aaa49f9daf298313f03c9f658de6fa766af863cf11c0386c7e6b560380e1b2d0169c0db96bcdf26f84ab1a1d59edfacba933f65b62dba559c6b12ef10deab589bed7e163c0702d3a23bc8664f26e5605a1b1dc555f2ac543352fdd04ab23ce5a0bc8084786f0b1f9c563dbf81f81c52bf8da5af62c3fd35f611bd8f1e465d763d1b6580ee511f3db833c42dff8380ecda88ce0e8343eaab4149c16135b80734d7cf39ca62b1500dd37cbb3ad39d96a6603e158a4e1507865caea75b6b130c56b4390769adf5e71cb0db1f241e477038084c08f56c2b76a253179560d9501d3f1ce5af40ddd14c3f3a4e6f937d5))
(br 151
(br 109
(pk 8 26 0x1353a993611c8daa57ab77644b1e9a99bfedb8afdaeaf59f62cd123d84e20e7046e5ec95a4dd271170e711fe3dde2d03893e0e3f23da88abca4e4dc68d5eef11ec6c47adb1eaafb81303bf48f7fc3731b6d7ab47929c9ba4eef1affb3f7a18a190c5a2d0765b51345ee1bb549b9aed3d0ebd3f8f2666ac24dc557ad563d0efda4e68a747f227cb48f2826beeefb11fa7f1f9e59e3cfbe98392534a8b3eba6ab73b4c6647fec1b9fccbc58d5a22d872d837d3c1fc4f955cb347881c3e099e93c0df511ab411ff3e43b3f358477ed7af706e8f0ff16778ff543f1e9aed5d3c67dab7ccfb8dfa5541c03b9157e8fe1b9aef213d0e38cd901de525d722cbe0f4e8f29d6a5dc26b99d3524d48dbbd8b1fc6e2d4ef3ee1f3dd744f1e9ef9c27f16821bbe8981)
(pk 9 29 0x1964f024dc559f30ce58f54b4c3e3fbb4bfe036dbbcef0263f27997de5b3fd28fefd613c9cb54efcf996c66d9ae079c038f49e6bb446bdfcce354a631fef474b44f96d3a4a3f49cc61f7e9af1467db35c04060714e1377ad1b693f4549d3aba5b63c3e3d69803e5b412786e1f63deffb611fc0644b5c077909fdecc7bfe809be3f3fd7a1b96ccd96aa87d8f18d6afe1392007df6d9f344f7aa9be9381ed70dc0fc796c9acbfd8f2d3cd75d03bf413cb26b7d68c32a85a72ccee5efde008feef36563d13e74b68692f7ce7f93cef1f8700e04cf8721d8caa21e8aa3a499858059f7ecb6bd45332d0ffc10fbfebf87fef6dd885a6a2d3cfc5ad11fdeed50fcb5278701996d0c50dfaed2c2311fb2a2a869d3e839eecb7691fbced87cb62a84fd04071355562c7f1017ad63c1ecbffa74a6133e8aa072da36fdb437167bdcf73db7))
(br 161
(pk 9 25 0x391e248381ed80e1b36cf44f35dc307b075241f3e13d578f31e6888fdbabcab2a7e8a90eab56f1589236479577f63c1b3fcdbe19a7aac9e56f06c4f390feaf6bfb8557eedc3fadd5635c36c643b6d9f151afc306c6b899a5443736c0c4b24bad444c3b4f03b8bc9a88d4362fa2cf26bdfc8731836c7b863edff081bb70d57b7f6131928fe0f332fe0756b413c23f2f43e19ae0303955c163cb511d4ffec2abfcfd95e1139f0e38c1b13c5b741fa8aaa704fdeeb75fccb35dffd3cf706e06e182c0ed901dee3f236660b07aebc96cb770da7d8f780de7c3fa3c6ca0efd6ab88e09e93c1b98c5537afe65b3e3fac577bcd074f21d843fcfc935495fa5a31dde180eef7933d12439bd7f70dfa350713c7ad70bc6f69e897ec52e27ed7c7aab09b3e4a6a77dd03095ae7640c61f0c4f1e9e43c90c7f0e1f90ef3552adde2191e2827e5521cd770fa9cab1eac5b8d5798fb81)
(pk 8 26 0xb091786537e92b1e3b98e4ac49315962a892fe1b13ccc28fdf861f35f9f5b8db49f703779148bc35b87c1b3d33efd7787c7a7f8aa8a667930aedfdacd0153e137d961e9887cc79986cbac31434e8a707af78679448d76a7ecd537137b71370391ed30ff78d54df6c559bf84d46a9b89ec5afe379aebd0981cf04f0261874528d3a01dd35df4e18ab459ff9ac7addde870f9ae63c261b3e79699ca9b8799a06c349a66fa132f))))
(br 50
(br 109
(br 76
(pk 8 24 0x1f373f8cfe823459d9f6b8acbb8665a6e55c9c26e6bb3b3e92a3cb9dba18659f26ed961a2dec8b49bb0bdcf2b53a23b431fbb284f7b108b864dcf5167acc0eb4c522dce68ad4e89f70d9f0561af75b8fdd927867d059f96ece3cc78ed223e2ead3c8ceb50f969770da187cb53b878f2ad069773eff8f5d91b863ccb3e42a3add272cf27f8ac42cf8a89f5668b8663cfc79f74be9e34f3ce5aac7e22b163c32d770c223ecf9cc67abd3ab8e59613869b8f49698aa2e6ebd39b0d3396be9c3278b5a96a7cf93a68734b57acf1fc5e1f3e9a9108851aee18b61cd5a1b0d1ed1c4d3f30ad6751c3eb163c4fb7fd1f4ec88ad67a64c834cf3c888e695ee215a5564dccfc349f07)
(br 64
(pk 8 26 0x2d3867305fe84ccc5af2f1d3187d96e1b95121f35099103aaa726bf8eb95b784e7471d1cea1963a193733e543993da7dc704f38eae9ae79588ac43e59fd6954f8f0f81e64c169ccb788ac4c61f65f6904f6a2ba93a481d6c9f2e81d70d7f26e32cfbc6130fc9d2371d3272e4d7d2d9d74e8b550e694f1745444db790687327a64c861cc64bcfd49c7dcb4bac5565b0dc0717ae38a9f4b63c81c5edbc7f7cdcb647cc993a2653e566830e21ad42152f4c8d6e86e1322ccefa1ce741cf2c37686ecbf5a793c3e4398d62cb1ccf21f1f7f45b71c4df545684b6ed)
(pk 8 28 0x1fe3f0cc2a5bb37903995eafecfa1c7ee587f863f4cb357f91e53edf3e9f86e6135de43e2b14f74ae6e574371571b01a1f2d49c53af49ace1f23da1aca2b21f09af2bcc23216f9adf32da72db8d9ff6e5d1fdae79ca9b911eeff27893963f427bb6447b1a8e137970cb1e2b4914e4dd8c7691ebf93763c88f7795fc432d26e29d57d89ee47cd31e4dd6c159e5aac68467430ecf99cb6c78ac9e1ff0c239626e30cc92fc35fd271e74c7a29ce1afe4dd0e4d4a79222d937cb24e873c319fe9e0716253e6f9aad3eafe922f23fa3f4bd34d13399bb489e2b3cb4d9f47a5c4464b6218dfb20fe448c8d76633e19cc50571d96595e315f9e5e8984a43bc33ca1cb51e1afc99fc0e431c34969ae8f4435eb1e07399c9751e5b270d04b788607b8fee7bad9ca9b9f4890a8e639d)))
(br 127
(pk 7 25 0xcb65cd4ed5bb2cceb6cfa4ec781c97676b8fd7ac34564dc15f2e8bc30defa155ee4f1979cb4d71f9cb8627b5163cedba1be7a221bb2c64c45d11e4f9769a4f87c55588bd6ec79da3fff8ab39ce2b420ce15d35cb4976a1f13d868c4ed63c7e427d5eb3c9)
(br 199
(pk 8 28 0xed053e7ff80d2769828aa316603318b6e442b4953a33cf3523d2713d9f21e2937ab32cc6f643bfffa05ec685740632cfbf49b858ff991f0a7ffeb45e4a0a2a8e382daee1893f960e169917bf6531ccfab20730389f9d9e5b31d5a4e5afd7643e324309bad221c1ec965156247aada18aac67068e5590ca3fe83123d68aafd320721f1e51df5fb112dfb81b9ccd719fbb0b0d018cb6bb5299f4f242761c701cd713dc305b2cd445e1f6161a0a3baf444e6155090c27c38ab2a9096c6e0864f4c99084ff73c93721d398fec7fec38e5788713d560b3db2c835471fc8642398ab50c2138fa088473310e3bb4ce538339c8f558de2a939ee199d0322e133a126fc13d)
(pk 9 32 0x30839980e5c26dd19e7bde5d692e3e65c50afce0380ec2fd8aac527c539a0ad76474b70f5cc16475271fc320370ccb9d2225cfffc4f25cfa8acf9fb39a1c6bbc86e478380c772fb3e8abd17a1c567969e7e70ca8671e5a35e50ab86855c31943b1f84ec974dcfdd5ef746c29c33d3e1785f4f990dc14eb76f46c5071e2e671d34fb8e4741476d8ffc5554355e2df73ddec61b0e7bf4436305bff51c7767cecffc50f9abdd9c46f5ed301aabc39fecf750471cc263cf099f4c43ccb99d261d0867ee8ace7a309da1b88b1fc36bd3a5a4dcf2cb09a6a4b0d05351cc773973e7d2167ab0ceed2f5b35ee531a4e2b438cf084f5325d0937b70b72101a1d4fdc73b108cb3b94457a939d2cb79f4b71d97aac9b8d7213caad9f23a2b1126f2e5be09145499cb98c7ac7b4c71bcb94a30535e3d6aab6a80654ab1795b0d611bc6a01a1d9a2be887739f21c9e35bd14d08cd37269af39f0c423251a74d596279c80e63c2ab2d28e61cb9a730f5e3edeb8643f289704c544ab169d2b0c9e5ae228c8ee7951f09cd86c959))))
(br 62
(br 166
(pk 8 22 0x2f09e87555c10dcd7089e9936f3e3b0ed68ba722264865c21ad8fdb865bd7321306c38a7a2452d388b8661a4e2bc2774e456334dc361956f15e6fbbd9f4484cb669ae62bbf85267c1a44995e6e1356f33978af26b93394f4d3571d1581057a9e2fc30eba0d99b86bbe56f0f37ef4506f3b6f12b5179af796115af456fc1adf15e5319f5cdc3391586e1e1781a5dea70a494b6922d841b6ab6d2c58ac9b9423e7cd734e1caa8acbcef2de182a715dc72249ba1da08550bc8565aef611ba9ebf96f)
(br 131
(pk 8 25 0x29f835b6636df834b60db09fb5aabdaa870c353daabf854eb37fa5ab7bc6db49b7b9b94c13d125b5497965a733b5ee472579fbba319bc54fdb51f5b7b4e2d2bcc693c9eb9fb13cacb281a69af828aa9e4b4b5454b6634396e714d46ba7eda829fb1d94fffd2e039ebe85f7f1ff2f2dd8eb984f16ac4f6a96365bf4327a21d8cbcce5236c11d7c54076a19667eb7cfa493b4bcd14f113fb0ecac0d133511695b165b6a8fa31ad0587036f2db1dbb404c64fb9d2e2a665e2b355d0f)
(br 151
(pk 9 23 0x6dc381a769a8f4d736bbbc35d241c3c076601ab443edb3e8ace133cafe3d35cfbc4fdf16593f1d02aa9640d55ebfbfe6f84cb62cf790e3732c3ccb6c9f4b4ed278f2711f7f6cc69e4f32ff6dbda1b165f3ce71cdc4c46f0a2828544f35d157ad4fd7109aec909377f60f49f78cfd2f13da79b2d447f76975c44f05bf8f247b51b10d8d0514a9877dcd57ad1d87762d445a8f01b5b55698b41b768ce5edbc4f455dcfb183fcec26a5a3525672d80e4f0f112ecd03f88b2cc2f3b2e83c0479a66c20a6a23b610c7ef3968aaf5aad7bc66a66590342fff828af11667375cc53cffbe89eba5dfd86e11db00da98e9f088c773e5abd0986ce227dfd165c663e86c3567db330effe330dbbcfbfb010ec4d7f36c7aef1f43663ba0a80c9bb35d268109aff2e45005fb2d23692941bf7ae96f385efa3ea6b1952cc976a4f0ed523d282330d91eef015fec422c4ca692e366ad7375d8687b73)
(pk 8 22 0xc3252e5b2d078cf8de79972daf5150e53e0f037d0d79a5b63364492a0d89e6bb508dcb90e95c335cf235c0d7a3e9594c973d33faf2fe1b07b2ed472c27d66068a63eb32f04ca79793c36cf83cb4266dc9cb24af8a7b65037a1b08b59f020a65a5dfa3d60d56f6a811c2734db5d1fd27d7f23d552d3f4b48f6c8af079e4a39ed3e7792e1b2d99714039fca883d3f6a4390e1b7112cb844f466872d92fa07f0e03cf81b3528d69e58c7693f113ca1c7a70fbec73996ef3558b431f4f471cd955eff9a7b184c0ddfdb6ed))))
(br 134
(pk 5 15 0x353235ee84f32925fff8f4f6ca8b2dfb0dce606f24a84f7d10f55630e61e2f)
(br 158
(pk 9 27 0x21256bd7a6e6192f05ee09ae43b1ad0bf3eb70bfbc7aab0dc44216df9c1333364424f35dfa7f99169d8f403ab218635a11589955ed3c7a7f768c5346df3a0450cee606e0447930bf4101b5d0dbff71c8f3b4c8cc6ebd1c8f2b562d55d422370e3d21fbd568a3fe8732064e9654624a1f1832d7151597864779a67c3d6b9462f4d1dbbd1406ab43c490e46c5db8eef74b2e8188f611cc381d0806d5e7e98436cb7ff9303643f78a90e8600db266f10eb98b4955637c9ce3bee92e37908dc073d0201b0346e39cb67dfa43cd2765ccfae61542d7b89ae50ff607771d6b398cfd28ecf62071f863abc37e2710233892743226d71125f7bff18f413b999f93188782ffd30d3a591539053c84d2701aacc6dde311da443f9a7fe246867e31589081249088669da1325c8806cbc26bdffe73390c49ff55815a21cca8e93a5c8703248360e2d42ab00e290e437a178edc4620309af5ae04cffb30d9ffab1bd64f385bc5fb1206d0e073d33f7fee9f16b2c2f1ae199d1300e67ae61ef2f74fff18b9306f349d226827b7f)
(br 182
(pk 9 30 0x530eecbba2bc03bd22d749bdc70197c2a76bd5bc3731d15ec58c77a9db6904f054ed76aea769b8db6d22bd4f14f5330ada4e63e973a5d70c94eed31eb5e6194f9a269e865ae1ccd5548736fb6ca929fc4b63d56f7538af9d62c06ef8c1adedd61711a912644f7108735852e95af131a97453cc8affd98e94d4627598dcd4cbb340d99b555b5e728467d86e9506a22e3b71cf8e861ffd34a7b6c458ba7cb8eb6cfe700ddd9d5e6eeb9c6e38a8f59d57bb98be5eaea2443bfb59406532effc9b5bcfdf8c39e2c57ce98b518bf57974a857e7654427c98e19dcfd93a4d33c52e554e66a016c8a643627eff48906cf297364732c94d8b75390c6a24f038865c0687008a9dfa7fc866b884a7af5a3c7fb1515eea75548d3e5bd730e6278363f67378ccbffaff74a31c9bf7979c3bb391137458d46a673ab66a9fb3f5fdff0ef0e5b5c71da11c9d881b23c7ad3ce6227f9dcea9c3b1ccee6b721abdb60ee734e8643f67132c8ee70eaaea71873c387ffb1a9101c3a1089d6f27442117eb51933c380e1da7ccfae61cc278b05cc37d73b990c1b8b20d9cdb622d9224e579bb6dff01b6d25f29e2bd4dda5e8c2ed4dce01badb310a59f63)
(br 104
(pk 6 20 0x339d2e99d3e84d16a80c959f1090c21e99558a56fd78d5ba8ab2cd10951098806d5e2862f67)
(br 194
(br 76
(pk 8 29 0x268038ae1cb9ae790dcd956ea929e531ea362690d657acf2f843ba891772c9e877799393493985bc360d71ae4f665b4a1da61377991e8ded50d721dd70fb48974a5c7e39f34e67c362784f3b1e87b7aef559ff1cc0c560b62b3ed767dd6a1aa4b89cc06dae2523de57a92b75d1dbbcc9126ba8c21c3aadc33b8218fddebd32037263baac977167b86533c8b7be6ae8d4f408f297355b8f4337a1ea4b355a13bcd3cd738203b134547b8e0dea9d6c290cc397436d310f745acc7315c91aed443c935dff449aa521fbcfd1cd9eb12544e7d564b8f32628023f69cfe1e1)
(br 92
(pk 7 17 0x199e4735e88ad49ec5b55de7fd5635ce60206353b8641b5b0cdfcbd4219c245870e7c3e189e7b111d8084faabbda60d9c3cf658cd0934e31aed42227afe6bbf4f6e8b44201f100d99cd0e2d0d8d727873ab0b6e6ed4457ae1c9)
(pk 9 27 0xb4fd7f1fd4fb8adc848f3fddeab1e47328f2e2782da3e13bec4d7de826469f036893fc0e9227a8f962db2c1d25ca3dc73f436074b67233bd0ce5bbc5a06d7137f7864d3349c6c9f83b3f4367378d6f4f80d96ab1594c8788cb97fe3acb3e97e315eadeebba9dae678ea69cc8f4c99facb5b49f1155943ff8b1239e3d0e67ecbe823bce663a594a09dc229cc971a72e0d91eb1037fa7334d6525eaceb8238acb79744c2deb129f7ffc773db3f933b98322fe92d4bd426decf2d6eefb8e10dca1c97c24780d56797125c9721afe895b89e8724a121f3e6877066489bb3210377497cb19de9af6acfb8eab1aa280da6d79cdd35571201ee39e911f719cc1cc65a71d90a24a66606ceecfb8e3d55a1cee6dc6ef2865fcb14dc0641a5191e870e6219c4edde64b1d325dc508857f3da7eaa58bfe193f4d7726e2cf1dc369aef1e843234fb4f02094cc66c75a67325cb669372c922dc284c2044961a904fb54568a53d788ffda79dcc7acfdb)))
(pk 9 30 0x4cc5565948f3fcb5de0d8dc5e77336557a5c43ffca66a92939860358b03a16827b658cf53c068b25bc048b33c2129eabd373f8956710d9c6feff8b6c4e27621d6bcbbc3b67c1b453b46e11f9e5e9f8743f3b83f4bd480c5bc0e023ba2b52e3bd971c4a875dcfcbaa828f3cf6cb298aa29a8dea79658b3b45fb60270ed3e69c073c88ffcbad8ce671b96901859aa806cba28a4df9a01a05b6fd1160d39b94ca5461d753b163bde6e6716f28e55571c5f4f996098dc36712df0eaa9c3bdbc6aed39b8841b3b971d6d148773d8bfd8aa81a2de7edda61b17c984d2953db98ff8872f1de9f55394c2fcf2cc3a21db2d8e65d310f01b3389476b26d4b3fb165e3a16fcf33b933978c4450e1ae3dfdafe02ef9a192109f6a74906daf4b9a9b231db0f221dc86c456eef4bb3f9c878a17a5225a85beeffe9f6596f5cc612f7ecac705c9b0888b7fb5fdb68ad06e3f5caf))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal hs ha) closedAll.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3.result
