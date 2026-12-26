import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Kernel-checked branching certificate. The lane-parallel unit propagation checker on `Nat` bitmasks and its
soundness proof are adapted from the merged `Green14.W_3_15` certificates by Michael Siebert, to 279 cells and
17 blue terms. The reflection step (`foldM`) reverses every lane, so the equal pairs around cell 139 fold. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2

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

private def cellTable : Nat := 0x1000468004e1f47ce0015a7c9f1800624001fa00057000f6800771ec7acf6bd50002a3d2f41ee79e0008a799e53def21f078e0017b000d5800439e077e000ac779dd3c2ee40018e00089000238007a9d875e00034759d58003e1d474cecba5000473a2e81da73cedb9c789cd80034c002d0e5b95000628006fc0035ce3b8d0003f38ae21c870ce4b850003c800649c06fe001506f9bd8004bc00090ddb750009b372dc400318dbb6d0005a36ada1bc6cce0b64731b180058c0027a001326b9ad35ed6400146000aa6a9a9356d440010a00148699a5800454000e8d1b4500095342d01a467e000cf0005d33ace19e66cd3b35000a78003699865e0016d0006f32aca19664e000630010d8008319063e000170000a31ac618e62e0022d00015312c418a61e00200619858007d18460e002150000e302c0400074bfafd000f72fabe1825ecc8af5000a02f2bc4001c8bbaed000818001ac0039cb9ae5000882e2b81745bcbaadd000b78005716c5acb6ad464969332b41b059e00183000b02cab24001da001a3000dc80017c003c8afabc5815d2c2ae16256cb1ab50006c8005d15855e000f5000342aaaa400260a9aa5000662a2a815653caca9d0005b8005514c52e000f70001f80006400016002230010928aa214650e0021c5094128ea040040c9fa7c5213d8007f40042e000084e9398000b9384de002104d9352769a13c4ce001cc4c9318001740037497a5c4c12d292964002ac95a545292980057c002ee000a44992524e9212848ca6a45000b98002612047e001a50004323a8e40031c8da34479198000e40006c8ba2d0003322a8a40009c89a25000e0222884002fc87a1d0005821a8640033200146429092168411841e001a9000e58007610440e001c84090120a804003287f9fd000a6800194003e2001fe3e8f9800090f83de0004d000211ea7a0f63ce001d03c8f11f67840038a0007a3b8ed1de760fc3ac7e9d5000c38002c8e839e000a100041800824003f4719c5000f11c2704003bc6f9bd0003b1ba6e0e436c729b50004a1b26c0e635c749ac418d52426a16634e000af0005f1a268400136000f30009d19a660ce32c6799500065800628c831e001a7000da18a6240030861984318c1192604002ce0004b0010c80003c000005d975001141725c40044a000122d8b516e5a0bc2ce001f22c8b18000cc0003e000042b8ad800808ac2ac579542c0a917a544003a45394d000e114a524000dc51945000be142500be27e0009f000d880075c0008200029000131324c4000444b92c268951364a4003b449925000ea1224809c23c4e91d000a511a4609e22c5f915000cf80024c001004390c22085800374001d041904210818003ac001c43f8fd0003e80044c0037a001e7000290f23c07a1dc3d8ec1f075800398741cc3e8e420071800304000da001b61b86d8004106c1ac378d5000c08003586819c348cd000a18005a86418c328c41c0611123040033600061000228001685c16c2e8b4178598002985815e000d01585580067400340298a50004e0a2284001902789c1504d8005e40017025895000c88005104811e00164118450922204c10e001ad000d90822040012c1f87d000398003c03c0ee000ee0e83907a1c40032e000900d8358002a0340cc1b8650005e8005c0300be000c30001680082c0004015855001020521402c09e0003d0001804a1202608e001e8088218001c02007e0013e0781d800164003f2001f70000d800034004540b82d0011002a0a01804c0c825000f00220801a03e001c70002801a0600e02c0d815000850120401c01c1680c0b8050620204200c2f80434801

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
    ClosedState (140 - 8) 279 (0x440000900200000000000000000000000000000, 0x2018001484500000000000000000000000000000) ∧
    ClosedState (140 - 8) 279 (0x440000900000000000000000000000000000000, 0x2018001084300000000000000000000000000000) ∧
    ClosedState (140 - 8) 279 (0x40000900000000000000000000000000000000, 0x418001080000000000000000000000000000000) :=
⟨(br 155
(pk 9 42 0x502dc9cf4a6e2dcb2a8eabf295573c633e950c961a33598be5fe8c2eaf97f49a5a941509e3d46155d19a3e9378c1b7565e17297f21f8f28e2dde9f2cd74f1e97a8e790399d310a7c7a8efa45fe5e6273657b0535d4a692eb2f9617c64d71af47696320852247f0cb8f399b2a568b9f1ec302541ccebc8252f295ede668855a9e3c272f0c9e7e365e4e0b429e3dfd91cf22ee5eb51f9660394a7ff5643b71e0bf5964120db81c4e5305779e43f73ca2abc56701c8aba1778d4afcadc863f9907bbcc66b954a3ebe6782b9facb116516d8c7b696789cd7ed483ea51db8e772f52c57ab53fea7be33facaf173c473de397d2bdd60ace1441d9ce2733c84e3d26b72461263a38c67d5f99c51af21070174664c9325f4978757eec9b27b4999e3d4b2c13a63a98d6a78874cf19499efc784c950c927ce6cafc85162ce48fefa4bc3225d92c7c600c2d28150ce7056b8a8357f196427b0a9162c3f672b586c92ccd2342f06bebf2317e8cc148a7bf1e4503b9e42c37e8cdf90578f2cccf3ef5b9ce58e2e8ba14af576115d3d)
(br 68
(br 162
(pk 2 1 0x1fc47)
(br 120
(pk 5 20 0x3ef5731a2d2d266b9546aea6724acfcd5fc7a7cf1e730481099fef18ae52e519)
(br 92
(pk 7 29 0x8457c0f685f534ab1155f675cac715f375bbe3869f412eae1bed3f96f572e32cbb24ea9e2bc6c93d902133fc9e71cd5dccfadd7c72ae4272e52bfe3d9f8daafe105f67e316cde364aff9c86730fcf2ef413e9081cff38e4f099020b72b08afd663)
(br 94
(pk 8 39 0x6b74815f2a9f8ae8a2b2ab17c067d2e35f83c1c5f03b2ab2d8ae7f6cc8f53990ddb22ae4b23323078fc0c8513452e307902967f15928a58af63d9ae3b1f47d37205918970c552046ef20bad67bf1eef5a7115c8bb8c0b7517d862b8206aa9d43c83556b2ab65e421a962b3f9b29d9ed876a3577e7b71ca53dafc156fcc6140e6c9edac831d8ae3a91dd3a74553df8c2c806ab4add567a6fe9b013e8203a02605c86b595383c0642d015a9cb944ac8dccf1e4532051a28fb9914aef18ac4a01c69096d0215c8171e7c7b0682c815b17d952ab3753aa2239fe6ba4c5a57c2eabe5345bd591de3de31d46484ff15cc731a94fa1a7b15)
(br 126
(pk 0 0 0x0)
(br 104
(pk 8 31 0x2be2b82381a23d2bbc4fcd6c8d4d2794c06ebb98a711d04ba3c0a9a4f5f2e7945d7298553a0688e717e059180c572be3c08e35349ee7af92899b1d41e1575e3b5abfe551cf15c7b08cf4cfea70541ee38aba0202e5dd407823d96e3b3592cac594088e03c4760411dcc4107b4042f5d4e2632194dfa23854e63a8b44c4b053fb0c47398ea71fc7a9aeb93cda96af84532f7133caad010d11fc78ae2c9c78208e8ae7f8e03c4760478f189c486fd07a3b11c4ce6eb95f669c0a9a4ffb102bc09eb6eca809c4a67d07d7c88e08e35e3c2f1ddcf4a71c59e7823b02737f4c11e9cafa9a4f779b80fabe8457dae9e9915f09bfe828b78f0d3fbcdf6a7319cc9d5a9753e550198eff)
(br 96
(pk 7 27 0xa3bc7c165ef325e79198b5559a2b86f9d12a7dd665443bf29d0564833eeb9927d04ab905e3d540c6dbf4b0d8ec3715c0f894b4597581dd76496cfa2b0d4129af67c3c47071e07538acd6238be66ca6337e2b8b50811c11e7c7709bc7b9efe7a0b223d2823cf838c47631acfee705098ecaac11e9d2accdb2ac8dd7047ff82381a9a429e9b25364b998e7b35c0357cff)
(br 121
(pk 7 23 0xcf26b9dafa7d14e735f8b4a74d6fab89fd5ec9a33466d0103b4956eebea9fbc7a7c8640bd9aba296859d5c9f88af1fabb1e6a8eeb2759d0d357170a9e44aef75dba4316a7c5fca9aba8bc610f570b4be156ea7de3646597593d9a1f8ea16ff8ae7d96c1f204963447)
(br 114
(pk 3 2 0x35f5703d5f)
(br 113
(pk 7 29 0xa3411afdf6634166ed7f4d14f4d6e6d71c43fc089a9cbe5cf7b039c6a3a9cd6d596dbe4f79afccc1c6e3becf6fe4ec7b38fc625bec2f8f32198ec3f2f97911cff499ae0f27683ab83a94af66b2149992b53b38bbd6e137ea9a71e6375c3f3c83cd75f9fea6020c6af952b6eae7715902e7)
(br 90
(pk 9 34 0x16666238238de254817b2ae08e3d8ae7193dd61fa7c0e41635d73a9c7998c47d01536fca6732cb69ac477599e08f86f30395f53484b671cfe2b1dc810b343278a54f6d3f8ac77204afbdbad52304a238ddab95f3890818b22188fbaba08e5f73838c476310cafd381a2394b1416632138ef33f8ee1373a9caf9683514446238f65671db2cb083539095f674ab8a8062ae8610607e2cad7daea82135395f2b86d11e28238aef62b1dc8109847ad16f2a23823e47047556a91fe05ab047158ae27e637fd80bac0c11d65ce1aa73113c0e4086ac9a5c6d011e3dd62391463b4d6f30471a4086b11e3b1ddcf4aa6871ac9ae3823bc79ec0ed4d27e2288e0466e53536fc27f25411c2d955390b572af3e15ff1e27ebf1880cea644f8404b253bf510ae047dafd6acb67f204840e6332bf047330dc6a9c11e2c7644709038696da02a6b9f147b19150dda512af91590c5f799fcc6655c711cb4770471309ea38695c810478a3b84c867d12acb9caff8c32d73fcd5d3e82134e3de32787e101398b4572bf26ef)
(br 105
(pk 2 1 0x4b0d)
(br 115
(pk 7 24 0xcd823965ec4a2f2d6459106a0d75215b8e3a1825443b169f9f45921c128ead3573d8b4ea1660819ab9dcc85933ba16d4d1d406b51690c4ab2426b9fe514982dabb25e3d8c0bfb2a1aae02c472df573706e2dd5cafa98377d03e5f18d64eb25080957675ba3f)
(pk 9 30 0xfd7bb578d92168d01c55d4ab89fcf867acb5a9f9f4324aff8f7d701d056affaf973c66571ed4c81099444712ac372f88e55db2823be9d64a08f3e53047517fdd74e9fe6b95f6ae0be49e64475e8cf430470a7d12bacf21f95f2047773bd84c5f16858f188e533fcd771e13e239ed4dbf1c6e785cff35f23047dd011ef96cb6a08e4fdba9f4766bbfea69fe2d3a819bb4be2b0d1f7238bbbaa70835e991cfe62c041f51c833e52b582fd28c426eb78da028edcf35c50c6ba2d01cae038d13ae3b406fc03846ce9c74088e03823a2c138ea3915fcd6b505535ce408ee57decc9ae25594987b35966e79afa796d2c267f35de33fd17059d53526591ed2c256a52cf94a063df8c852613be44fcb29660586df04c4722ad90886f70408f86d66b9020baf91697c8595a3a811ac9ae9e08ed5dfc29c47c3310470471cc2a7b3a4096d4eeb8be8a423a84cd74995fa38239adab8d3207bb518997fc862f8b25ace944473fcafb57047eb49a9b950a384708318ac8eaa717db4d75d56e1316871cd7f1746992195a534fee94a17e29fd471d462b5654d6f19ae4f5f9ecd5cb79c75c476ae4a6aec606eae53f3bc64084cd73593cf67738e1ff8f))))))))))))))
(br 136
(br 162
(pk 5 20 0xe5b4e3a2c260a2b092790874f60373db2af975dd68eca60f)
(br 96
(pk 8 27 0x1383ee74cf3816fb35b45f07655bab278f5d4dd974a12899656e9fda4bf30ea9c13eb6f9fd54c207be4272ce19ba9f6d23c24fe1e4f9f6ab04ca94f3e12d0138173186da8314fa3eaebccc638cb6f1eec875f67f15a9cb41a0d3770de3cc6df1584cceaad39fe3b17426cd4956f8497f9d15b66ec904ae4f909071adcc1b1d91e7f3b23fcb4589c15e65a4b476e040ac69e2ffecf1e40850d33ce0496aa2dd38a5a78ecf1e9e038bdd64765a78f5c6207bcef53f99fcdcc9b2c921)
(br 196
(pk 8 24 0x348cf3ee3b67fdb5f7b8a479f69e3ee1b7d4722f9905e65933853ecacfb408e3bec69f6b55ad8b34762678f17c16833e03d64e3e10f38ed2f35396ccf1d99343a51f5a8b8f2afe99c784d809816aebe58cda4177bd4c6711375b56654685e0ba0f8f13aa815da330578f15969a21576bede6188195aba85e2618e19de340351c15ab83c5a7b4f99d864e09fe8b66b0e89da5e3094fa041afbd5806fa453da76a7610815d2a88f4f2b5045a149db4b0a4a947d6a1d17cd6a69025b5393c271d915a73a0516a9c24b64fa3b57f1e6e649f51)
(br 100
(br 113
(pk 9 32 0x27340e71d7a174fbbe295aa6b452633dcf9378cfe71c6b48e38dd4cd2c3d71c425437568e7b912647dd14c164e6d3938e11824558277e59b5a7e26dfc9b7ec8763369632ada1a127f0ac8e1d0ddc7d4da669f2d40597e68b262ef30ab4dffb1471bd39c71881c9c4cd20f89da027025c68ec2e4361039f63415ac02361a5da344bada7235e331d38341c1a718b43a09b592fcc4b1331b8ef8827f60d7f18dd459807da6f040376ba66aeba330773d2548ad5c4e534e955a766b06a4dabbf2337df99b434a6274ecc65aec94a6b0513a762d7669adf47645f19b474fe061ba8e03396121db8260500e35a65e55e338e1d01f441bf61bfa9a5fd04662c9883fab04c6c72a4e071283e63396f947d25d018480513e55afa234f9740ed5e946b5f933cba71b7c5a8ef694e3a6d8238b62075b82dfca53302a9de6e3ad86d96e3addbe6b52b5609c1eb1a4cf96c2076f95ab7417dbd827da17ce38d188cc3489edf33f9ed3c1b6f9a512955b2f219c0c50e9d69e98494e2e27e7b4956eb572d8a75904f487437124b0d0eb637c85c7d36b32af621ab4285f349adcbf9ab86cf82e3026ed5e09053c724f9df8f)
(br 99
(pk 8 28 0x79c72e30380c66dc60f9b42e8b23807e336b8e89545866eb48762f143756bbc8a0acbdb5ab647199f5160ffd8d7dec719558748f25e93ec480747295a3ea684d29e4c2d435d4d27bf194b9796fc7915a4b68136b5808e2bf2a733671c71f6b23b56535d5dfd61668e0317c34e3a799a5612f8aa0c9efc90dde1c71ac36d39dd4c3f65d4c5fa7d2b99a376719c6edacd15c9c0a73c1703299e3cdcd6073199e2c1)
(br 85
(pk 8 30 0x2592c34ce316ae5a134698a3dfdadd753fed0162a5b8e33dac9e3fbec356e3133aced24f2db56daba21b68befa2d0b98c8f79b0e2bd5a416f1addab0e96c1ad582d6e53a725be9ece38c4f5056727c9863040bfaeb24ff23a46dadf6cd2cd633db53cdaf55bbbe94314831ac6a8e7101da69c938a7afe83523898a71a4e7594bb4b668f99c4ea394a15142426a043ef0d4d058a2d04e90e9d74e6be2d679869daea49afc8759d6cda54e5d33f691e5b294177c5f1174bedfc6b3edec9dbf84a78d67f1a4540b5705c78e5e934bd8f786eb7e41407cb4f02a2d396c135021d931741efb2d93c15b4fea389f8f)
(pk 9 22 0x1863e838b8de634876e394ad1f0aefb5b78f23ceb24c698d7a71e72679c7a700ec339a5e5edf01cbe8a81335e3c8145318521d84ca7eb7c5de08df6636b0689a32ab61af323d4be321d9c7539589d4466b6cd1dbe25b6ae7f15bc7a9de323cc7b49337d8d162b23da4160af1e51dad1d9fd3c22bae587947c1b4e7f147c35c73755bb2d2303e3b19b6306947cac2fb99e3258698e949d476ec874fe06d5c405b48f5355232eb5728fbcc1983ae34766894e9cfe53f8cfb2b0e349ad80e7f01edca6bd3e91e0add6af488bb7ad648fd21ad7df906fdaddbe6912670a78b2c24fa677dec406a392c34281fda821d3f96fc781f0d086365848ade3d160a9e5a336592dfc660f92faccf258a89ece7ac59f7be223da0e4b2b0acfe3629efa6775d6b1d9b4cf1681df178d1db7ceb450152849fd6c7ff1e696b20a8ea516b6978e2575cfe140760bc221828db4a2b33ce38565bbc2eb73f7ec07eb3ee09becea5fc702c01a1894fea399e39c4b21efd778877e3c5c82e3cf1f6eeb7330d4e59849a7ed04833b0538e2b3ad4c0e67c99f6ceb38e70c57b))))
(br 188
(pk 9 33 0x12a08de28c4867d51c2540b5775c0e1714745c33eff93e5f06f17bcb23ad029eee89dccdd2b9044aeb81db44edd6c5ab131680e2d5d84baf18adf03bf02e68950b4f6157db7d0eff5ba6c44ce39defd6550235771e7d2984db117cea04dcc81359c7b026ae7bc05d1f595abfe3c083d7cb92a8d954c73e3cfa5aa053e076ae2b96e5a1b898f7ff75cb2cd8aab53c79e3fece389fa4cad79addab8cd167975ca20b368ecbddabce086e7d8935a39968b25e197e28e23107b621b96bf704ab9cd2c16931336a3c553d82d3eb639409f6570f4ce29375898267acb33db8df62e3377e90c599f75a0c5722d7fcf4cba9323dbe678287e0f52bad7a432ab63e3c555a89f83d7a79619edd69f21b58e5020b51cabbaea60b22637dab735a2ce6a382d267b0ba7c57272de7a1ec6f148109945260b758ab564521b62b50bbae4bcd62b89c816702e3da57055ab91644c812aeeb17df79e6d15429fc1e96674f)
(pk 8 31 0x13c062b77adcfef1e2f8dc1f21a944a4084c345d591662f8dcca2c04a6e782603e17b44814584d2c4a09f8f4f85ed40eef0a99cb3149e6ea7cb671c864f73c68218a9d98ce396633ce39d4a24ff3c1456246270d09da96c9e1e1f5ed14af262d0369e94e049d159c72e31ede3c574462fa3b0d38db3053191ea69b2032d81d64d64084d9935fd31e041ebe580b9ee4b56aeff98175c7528b9e5929b3655))))))
(br 138
(br 121
(pk 8 22 0x1bfce7ff1ef6a390c34739f498b46e325fd2c7721053cf779e0def1fe1fb38f6513ffcf0975f3c7aca4d3f14d599cfa74dcf051dc84ff5ba5d2a7f9c6e59af55e74c52d7818167f0d5e8be1f3c7a0a184acd94aba78f0d76580ac9a59af4ba0f3990e9cfa0d2f79edc7367167fe05ac9a6918b4de3a8c565bf3816501be4c9dea70df9d6e2b66bc794f3e7b0587f1dd9aeb53f38acf2070535ddeb73e8a9d41d35ba8807e3d74a79566040332e78a3dbb986ecd96ef64b7db0c566bbc7b34cfaf833a07144af1ebe74c64159799ef349b7c20dceb7a5b52285bab739f56ef1ec61667f3cd78acba0a3d9dcfa2bf9c688b6add41799aea3d7d2ac0355ce652db9cf9a0da716e3fff90cc6b1)
(br 171
(pk 4 9 0x1632031ed8e845f2c974b6e7)
(br 115
(pk 7 30 0x276ba92aefa34ab6eb35b1458eaa733d4a93255a8ce562e4c61d480b0c97b45eab76d3da4df9674f133dde7978d4ea545ef85fb536b1cf1f2c24df020e091eeb3a633bcfaf129b9e3ffe78f638c8645aa76eaae0ef5eb11edbe6ba9c1fffce54cda7f192982f78a6588b58c1fa776e35ad257cf6c3a3e71edfe7398c855f4719d3b90d263a962956c8e63a9cc6b7339f54707)
(br 120
(pk 0 0 0x0)
(br 164
(pk 4 6 0x31cf7144e4999390d)
(br 109
(pk 9 29 0x961886e21b36da6e531a6cb5f72476ff348681c296d1a43b76f9f5cc3fe1d94fd917de291fae8ff8679034de4c97474113837a70a2918f98d2ff632bd7578f3fd47799083658e746693253499e505d61f89cc73e57bd882fe631fe767b49b0dea6384a9c8667a59695f528f1e3918e5b8afde6ba6fd28a7b45d077d85b9a78f9318de417c580ecf6c3319fe19218396d041782e5ae59d51817f8faf3342ff678f7f5214f8f61a94c639cd5aab4fb22cce9c7c7b90fd04f256b2f3352f28def4fc1e72437a56547fb975d48a4be63270a51785ca5cc64064b0b30da6bc5174c631061499319394e7c1d6edce8d39d418b61b2f47601cb4ff964b93187f6a31165aa3cb273481d3a2922ebd6ee794decb74fda8152d16d20b65839b89f49cb24dfcb6a31c96b19e3d04568561bec05bfe585e3b1c66d4f5253a65a8fc71e1fb918e96c6ef2a476e6961d1cf5075d0fc5)
(pk 8 25 0x1dd064c4103372ae16dff699396293c09cd7c8ea4fb91c7b3692a12dca235358715a55e2464ebb26b59d006b65a3b9cfbf4a498e99d1c45a038bb49f7d92cb59d2ed385d5b1dc20cd27235b4abbc6aa055974e353e92a521d198b5b474e94a512864983574cd38d7c80c50116b7d4a52c129e2db6fc3905b4049dd3460b7fcab874753f81f9ab50d56af51bae2f9cda0234a65b1fc0d1627e45bedd65d4b3a73eda2d52a1)))))))
(br 121
(pk 0 0 0x0)
(br 91
(pk 0 0 0x0)
(br 151
(pk 0 0 0x0)
(br 135
(br 109
(br 149
(pk 8 25 0x96a6a76c2f53199a73a457a4af48f0ebd51db0b8e2938e6478df92dfe93308e6f6ba458f6e3d3878ed649754e7d345874da1f72b4af56af55fa4ca37b421cd259d122dd754a933cd48385a93779487cf6d5b0d759212bf6e33ad36e757533a924bcbfd15b99066c4a5b4ce8384b244ebf61927ccb779fa8a5a5e73b4f36218f16a30fa4c8b821fe1f090396e58667639ac9264e72a2c4e924ede69e5619e7fa593a562caf92d13baea553a4ca216997298ef5616b8baa34761d23da2ce99b265b7a99ea5fb)
(br 129
(pk 8 31 0x285b2c0ea5648c7e6d8a5b1f49e34a058b7e4cf61b7c0ecb60982d0668f9d69e6ff4ece3b9342adf6c97aa90b53b33de6df5ed38e39645aa533d11b09454eceb7df6ba7c46e731f6bba4e3b5f3c426537e43a8112cdc26242731d24252f49c2e1cc3e39a92c8fb524e3024a135e17f3453d714a886e52a617549cc6794e50cace90c8d9d5fe973c7338d482c55f66ff8a54de3091355c9855a7c98157a8d8e13ebd2424d75caaf538ba9e32b36a2f45e73690b8a6dd057517cbd876fbc3ce6b37c6ed71750a495bbed160ce74068b51bef9d9ad98a749c741139667d7b)
(br 85
(pk 4 9 0x1b28ab72b6613a4d9d9d93c704aaf4f65d)
(br 164
(pk 4 11 0x74cbe5a536128baebd7298e61a0db1)
(br 185
(pk 9 25 0x133989c4f03f396d466b1740e5b7d95dfe9732ccb2f9b169a32db955e506a31705e20cd3f6eb89e058bdfe61afda43f7e4e414d6974a0edc9417d46ff3353cac737d371b3ae57fd26d2fc82a837d85cfa82789380be72e8af0a90ac5944d085d3ec1d48acd6a33c5020a7ae17f9c2fa474dfe61a3364db92c31fe56199319ec70ad08ff4084ea94983807639648762b535b18e752272efa815b97d9c657839feceb2546f896db57efc89dead20a40bd8676fcbf2b527f854040e3a9fa92d1fe7559ec3a2cfa9ae9c9639d8e31f23538a666f2a69e502c7c8afb732578395ea0dccaf0bc0cb77239ebc9caf1700e2f3953a18e53df47e08e645dbf7816fa0ce6adc2ea33e9ccbea56b4a3635e7d66a585d04060b349655e2465372d3f2bd4e7b2798e31f49b5575257a5b9da4b67b9313b31b0dcda4e592843a49abed4efe549)
(pk 7 22 0x1f42e5797e39b9d2dab5d597285f1756484e9b94a65105f3c4fa539dd6c12eb9d1d6ebe417b36220c5facb9f7a3eb1cc3418e5a0cbf2149cec9e278e56506261565d578ad750eda5b15284c2a4f1c5de716d475e5689d26a0e0b09ea4a24e830b9743f31db17d39ce3b66df038bacf7b192e39f40e7b4b726be25b2e89ef40740a9))))))
(pk 8 30 0xb734afd4f3addf95b39f010a6957eb7a313be7039e247b8e16551c54953c54a8437124f0e9ac52857b1769c96922dc0337320c1629a54c0b2673fc4cecece767b71974f122cb7e70c12a9fa8a7162bd75523a3e1526a678bd5f921bbc268100c5d721784198e1f902cd67463dd442f616dfed0879f91c09f270dcfe31576100cdd2d91c92b76b805e752c54b35debbe24d6db486b77aa2c927b59849125a50849a73a697b3ad6151bbc060720aeed498bac98a6ddf14df9ae5739c15eea3901b9f0452d1f377356ac2436fed455b9914e2d52b3adafccb33a93618b22ef90257f3add6aff))
(pk 0 0 0x0))))))))),
(br 167
(br 113
(br 153
(pk 0 0 0x0)
(br 159
(pk 0 0 0x0)
(br 171
(pk 0 0 0x0)
(br 105
(pk 0 0 0x0)
(br 90
(pk 0 0 0x0)
(br 126
(pk 0 0 0x0)
(br 114
(pk 0 0 0x0)
(br 120
(pk 0 0 0x0)
(br 198
(pk 0 0 0x0)
(br 84
(pk 0 0 0x0)
(br 136
(br 162
(pk 5 15 0x13a8ec7db4b66c9c73db254d60d7cb562fb9e45e5)
(br 104
(pk 5 16 0x2c5df0cc76fd365e325c533e34fb0d71c9fa69e3d1748359e22cbdbbcd7cb0a7a7f)
(br 129
(pk 8 26 0x72fab3b5f614f8addf06e15f6fd29949b8c169cfe6989f3afb7e9b3ea134f8f3e33aae0bc32cecdc2359f615877c7f8ec69e6118c22477a92ffb1a7b364d33f93ccf47663ba9bfa412f1a4f046dd3216a7d741f0fd6a27729ac4a173db4cb09d53b2bf68a4fb646234c5e7df99ca3f05fba679837f3ef7cbfa0e5ccebcd2de206628325ad2bb9d34c15be7896c3e454c9330ad279c5cf4532ba4d6be77c711f87c86ebf5992c9cdf0e3bf9972b0db8e22b6dc4aba8289c1f0fd7a23efdd594d657744cd211fa699b75cb219e3cac8bd6e5694e340da6893d9ad321343f0b233ea12fd4b85d483f73c0a647184d35a23eca9b2797c7e5064b2b7a6a7847c79b502cc9658541af45d8a19fe94cff8f)
(pk 9 33 0x4b3942b565b199383235e41aa605fb60c5f365d6825d3381905af7ec47c332dfa3407df1ccc9847cea08f8d4399dd6cd847cc7aae1e46eac66d832ca998e7ce789a16fc78c79667da58153e4e9d99c9f173235b96d47524d4cc949f3c68d5cb29b24e396c3a8ecd65949fd7cc6678dcd95da68946c7c7ad7487975c073f844fb94e287059812cc66be4cfbf05938dd6833eeb9ec2ee55f2679909b8f834b2336935a963cfa8371a4e4fb8837f4269a708359ef1ec042e255207fa57e4f7db084f0e26038a756835c73367b319ad7a9924e587e7119b4bad06284b9e4baf8f6e9905f41bfe4bda9b7f65ccf8f1680cb29343bf5eacaee3149d4b56ac7e4f91f2ca714ec9f72bc7b393e2e598546e3434c2d6a4e131999ed23e46316c07f6f19cb84a79317e64dd2c9f7b27de34f1ade2191312e7c9fa45325df01c32971a256e94b943f3185c1b85a5955f2598dccf13db8f8ee7b085c3fd2b73389434e39b2c927bf8fb4175a9c9ed9f2b09656e1778d26d27f33e7a05f3))))
(pk 0 0 0x0))))))))))))
(br 136
(br 138
(pk 0 0 0x0)
(br 104
(pk 7 25 0x23e3271ee57d91f1596c168738e718263c81090513cfad4d95f2f36e99c8a443236b8efd4765a05d39240ebe5caa6848ba3773d16f1e717fc06fd2ccce47c276b27ed468f1e63f0c8112ad447c14cf2ccb65379af96e99f49922a7f)
(br 129
(br 162
(pk 6 21 0x1cc9ebc2a63094af2778f522f8a59c9e1399c81450d38c1b1da7a7f4380edb266c27c938e78dec62e7b1f)
(br 159
(pk 7 24 0x1ca17b3ad42e695143ae94c17c983c37b717fcb3d0cfe8cc235e7eb5a57adcea43e1023eaafce9c7438643cd69e2337d9cdfa176152dd2eab72702f0acbcf1079b2134253d359fcd3439ad19eac15310cfb8d3d25)
(pk 9 31 0x5f2907d926c8553d37dea73194f5af9e7952cf54f56f2efd0780f153c99b63e5ea5e03c535b060ad78d623ea23d4a48f89c52979ad5e8b673d4322a966b41eba2ca5c15af13437df16774524599dbec19cd2e66dcbf579ad534756e88fb2a7305bf52e0f9e8d3cd6e03dcf1c70e6b11f3899cba34975317775ca821b93bc60d326eadda8870cf326ed7cd64e1bde96e2a0564f7c499bee9fc4c1f24b4b847dac0fba62fb065d451b8d69647019bb3d5b92f5e6953198ce2732833e0dc25785e5fefa5dfa0b2cdcf35a510784d2d04e69eb1f69d585967617b3ed5e1356e8ac27f3100c2e6f8d3bea45497823cf7cd6b24a6ffeca28d34321624c8fda83297654266cbe2636f8aa2de65aad9aca61e126a4e61ebd3102aba229311f3a8af11c366a5de36ca1f259a4cb6c7ce6fb054c99ca6f607ad774b518bf55e2d1786ea73d8cdb81e374f90f96cae79e451a7747c64b653b58d77b6a2d23e0d76a69965b16a9d2e7923ed9ec5d77e80c315222825372abe7c325786ebacec7c75d5864fb97098ea0fa4d6b8432af2796dbe3185055ec1796f36e9cd8462fb59f1e2eaa4b50c8ac54fb089dab25)))
(pk 9 33 0x19c398c791c1d7964a6711927a9f5bbacba59388be5333df6110d0ba34c85f234ca2da5e23f868356e658f306ddba874fee7634cf434c7ef8c79751a7129a9a9f3d944b31edfda7096e7a99f1ece4f71f27ae7ab01ffec6e710bc4a9fd58362d6ec27b32ce9abf1e492882b38367b418c7bec62376e84ce6978233b0941988cc518f019c73d8288a4c2f05bac2edf3caea9f63ebde78062564a5dcf39a2f289e97d05f64feacfe175e9e4fb3132b2e2cffe17f741a0647c3c79a46d89cce3c44a625283eb91f2752adca9655c2fe46bd0d615780d6f14e2e7a911497f41beace26794d6ee50d0f7980bf3a03db8e2579596febf605f3a2bf3672eb2c165798f73d91a585d3e4997374dc9f323370f19c64bd63dac9c6b1676e2a0ab414b0928891b48dce79bea26b6c59c790fcc68b35aeb0583e1c662723e1d22ed38e4f2d80e7ce6fd31e7b4eccf5bbcdca153fa7addb5))))
(br 138
(br 121
(br 107
(pk 8 20 0x39412090b04ac468259b068482fc4fc8f60751bcedebc1a3baeb6a1502a770d5b28e9f61327296e08773f25db7cbc04ac46cb8e5a703a8eb5091b8986e073481ebc2d32611a1b8520ad8ad4e0f96e69890ded4af01e8cb6130e417e5c9af61108321c4c1f5bbbd2ac2029f6e9571b8486ac7561a47e55def7c96b66f8ab19d58ccdf5d09fdd40fdd3574e09de52d8ca7cb584ee4b1a19ee30ef91cdf130979f8f)
(pk 8 28 0x16dfccf49f8f3f20ea3091953bb94b42da394e261dd87bcbd58827e6c196b14f1fba2c67cdd97048505ded2c501f1e59add4e72996e84a1c5657d1c4fc15e6c19e3e28be9f22eac15130785816b7311622c45fec3d3fb3ecb508e1132ddb851b50f0b62bcf2bcfbb57b0556f91c2ddaf28f23aad547050784185dfa2237321dc3f097982b34f6578aa8eb31ef0c7b2b1bebbab2de5c74cc1abd26cd61a57eaa7e246f18c82cc6ff9bf2e4ba3ca2c315c52bd14a3977e85c07599edca3b95f6ae788f5b66b0c5615588fb3b989abdd0773ddaa9d2d830fc25ab334f72e6fa5dab2c9682a6463e3c0f8d35bd2a5b719523fc9fcd6be385c16f1e6acfe5d2dac67e09f9023d20fa7dff23c08fbde3cb6778ca4c0b976ebfe241f32df649988d))
(br 173
(pk 7 22 0x623b9eda55e57837fd3bad96ea220b49bb7c676a3c431ef9dc661f16ef1bd2dc63e095e2ec1530ee4e676f5df4705184dbf7abcff49e4899254772dd8cfc8396233408666323caf2d2c4c7190dd67e3c825b0ee6f4e1b97458d78c4c75e84cc79022b3a651cc8588f1a6bcb6635b9dcc719138a7de588c57a2e0596580ee8abed830d29)
(br 119
(pk 5 14 0x8731e6389dde49a92c5fa13204e47b2d8b6e4ee1dfc78e7ac3bed)
(br 153
(pk 7 30 0xb8176bfb54e05bd8bab66e55c4e2af6a2dd1c17321b9aea7530a66edf2c5ff17d8c37169b2932cca60fdec655e58bc78ae08f62dc38f7e3c7bce8b6571d8070bed7e4c08be8721c2cf1f045953159af84d8efa76ba855be21fa95860715adf71a1c3c705be3e3b6d36e7472cd5b16e2cf1e265396272ed2ea1d8cdf3d85e8e4a54fc536128bc426631efc7ee8a9cc357a52fb)
(pk 9 36 0x3952663abc9ce5fa0bca7de6d78cc647a2d86d21e41b514e1c1759b719e6567ddb9951b154e512089b7cc7cbb5605f56cd1984d0e594f9489de64a27cf6a3199e52acb301add1653078cabc1f294398f099c8565c2df92e84a31e57859452e578983ed2250f92d4df25b7150962bcc340be6e9f2cd5342cb30a8b40b793f6d41b9d25ebc2e7b5e974c7bbd8e0a938c963c13f579b560f8209fd9ab9f03d4d1ca39cd9a137e9c8c8b5044e5d294fbbcf7ba356df175eb3a725931e5d79854979f53b74a7c781683d61053e0365e8732f7995941a5eac34822da998fdf142b2e63c8a0b16408244caf82799733d0e3dacdb5e69378cc647a9583039ae1245033931d6a63c8109e10146fe905be5987edace82c26635399b29b775b35f91de8239da9c7a55a8d4f2ecd1122e0ce9b94e48ac775cb245af22de84cb32285badab20584dc077dee88a7b3025b5aabcb20b17390999b4fb348175bbc946e8d519edf906ef7be28f59bed5bd4cf0be3cbab1)))))
(br 121
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 173
(pk 0 0 0x0)
(br 103
(pk 0 0 0x0)
(br 151
(pk 0 0 0x0)
(br 155
(pk 0 0 0x0)
(br 109
(br 119
(pk 0 0 0x0)
(br 129
(br 161
(pk 0 0 0x0)
(br 135
(br 124
(pk 8 24 0x27cba66f995b049fe5138881f17f9342f05dca41c1aeab33eb54cbe5d302c51f2f9905d3e4a0588313ebb7a4fa1f6231968b3ff6e98e0b96c442cf3b4189faea0f85ebd4f8594f8896f23932582f7c59fd97a4e5d5a7e72ad82df68ec9eab8e531cb6be5f665577a3e275e85e030f910108af61c5975cc9a54abf0bb952ad3e590196f0613bc6a738fff5267417a96e90272ffc060729af4b2df278e56a4ca26e2d90fcaf8ea33980c6ee7bae60d4c5245ff166d4c7bb)
(pk 9 39 0xc845767b728e52f87ed89ed66dd4b21d5b04af5d1ed4459c25da48419419bbbc2e57e685e639765dc3b2da833a467e9902eba9c1f2982964179572cdd4066470459155ad8142328a9c44f6ebf3c747eef94cd729cffe5b96906bccd2f99a163cfed1649bfc1367a3b3ef3a09d0671dff3d8283e4e50640e133a4f1ce39ec14c828fb8e45d7612ea596d4e072eedd5e0b19371c75d7bc2e50631c6411851cca6825961b7dd157336af09f7185f634984057504671c0aa672e55d72bc0dff1cf751d8dc0fe118e16591fa90c8e5afcab8473a07439e7a7e7b578a524e77637190eab0b6e8bf3e668a58e51046178254e62fb746eef192b42fbe14c58b5be87639c76cdff111b9440ec3af8ea505b2a0317c24a65de12b4cddd5d4f9177bc533e5930245c15189c655e13bd3744eeeaa5e6a33cd252d7a6bb7c942ec178c48c9ec049d498b29fe79fe6b88b3a49190830bdbe25b5))
(pk 0 0 0x0)))
(pk 0 0 0x0)))
(br 101
(pk 8 38 0x16a7167689d4e6b9c93de25567a65d73aeb37c1c643f4f9959793ff65135906d4f6518dd5ec2a3a7c3f1383f820caf10b1e291d267309cc8f1b502572f7d85f6ebd18ffa771021fa7c4e73611911f75b7c955f05078a8d979acf6cebed9a28db9dc17524132be3b7c142f5eabe2bfd62bffa054ee4a9f2c54c57f5600bed153d3204a2cfcc77da7c3f5a8955f6ad7a771933c17bc57c4df94b5d966f3)
(br 123
(pk 5 18 0x7f043247e2a4c7507cf6497ea2ccf5bb7df6eb0babeb5)
(br 135
(br 114
(pk 5 21 0xa995b8df1ce6e7a4cf105bf47713bd43289b362bec1447d3edabb)
(pk 9 32 0x129859ad7ebcee578195e141727096831ca4b6ec8e08cda3f0efbe2a094ee22cd23e2efabf22bca494ee2f8ea1f84b68289cdd9fb35d623ee50b3ca16a61292415876107db6d453b1f35dd60f15175499415290df95f1c44e6c2bb38e12630dff2cfc37276687e0ab533dc84be60b676cd961336fd822521172d7c4e61a0c171567a6a315647241a2853af8a6328fcf61415cbc9da1d16dbf908facacfc26194bfda27bb165f307f2c08c4eb5fb08a6e32b903c8fe6847c0a6515b0d91ca6c2b5799e2960f67ebb115ba2c960823e7757b7c2e0acfff47d99a160b7df97ebd41e2fabd859f82c20d9d1c9ddb4824f3e017151493ed4ec97bf2409e9a4d84f2a7669dd2dd60ee6e6522cf88b06d4415a9dd3b498b59d33ca4264123ffa1f7160f9b7c9f6685c282f750efea4125321b81187e43dab0ccf35f0ff239eceb412af31dcfbb72ed760925fa458bb7c0b2520e68b72d868e050ba2c255d9dc816fb34170ca04552d3f7a05d148b17769b8c2873bef9c70a40d7511195f92521c2e57bd84a981f91caf39490fccf02ef143855b2f7aa8df933e0881bd1502bb4ca5ad45226fd79a8efbef))
(pk 0 0 0x0))))))))))))))
(br 155
(br 138
(pk 0 0 0x0)
(br 129
(pk 0 0 0x0)
(br 114
(pk 0 0 0x0)
(br 120
(pk 0 0 0x0)
(br 126
(pk 0 0 0x0)
(br 136
(br 123
(pk 7 21 0x49563205fccacf5e313d672b63ea5498aa47c32623fbae176f88878619e966fee615bd93d3c65552e94f9e22b2eb7e5811f19678288bf8e3be2652abd24492bcaccefd29902d232f2078e662e7b1f298cbf65c226983dd9359fd92c7d1dbc623e737ea5cba3433bf86bf4e64907e1813ef4b99cb6d27b05b62f54b4127)
(br 111
(pk 7 22 0x156d5eb75284a1c5aecb0ccf10f9be2c97d86e928b2040f8150cce33fe4cf0a9a6ec81524bf42058702d79de560aebfcc24d242bcc4cf3058b22da26992f764e7ea34861f7aa525e9a69b9e8ecbf425505b0ca5870b9cd9277fe8d6c52dac674bb44d345a95866796df164bb2fb35bd814ce6b82086820a577999eb71335e9)
(br 99
(pk 8 24 0x2a83cf2177ead5de42f1889457a525b49afd1667116f5313c99ceb4b99d55863961cf4c353048d8a3d50bf2fad7eaf4667b4b5a8c4acd257b3b9e72c2c7c23e16bd25da8c9490c5ef8f3c9e232ef2b4e5541708f8d731acf2494539888c902c31590ff516146960dd6cbd8663398ddf9155ac47d3d875b96c569777862ef112d94ccebb043121a5b493def2b9a62924ce6985eaacd1bbac732eef156dcb6051a73619022b07a2de3d2c57df)
(pk 9 43 0x42e4d6eca4c315286accf6935f90dd76470fc752888b0655c84d90f167523167918756d144332a47940f822ce5dd6729c465d61f8cd2e822bbfe236e35e023d82e4867ec1acd89731834dd0e5efdbcc5760c3c922b4b3c8291f325a5ca5f0c6b21fdca057a1fc56426b722b989573c8e48f847fae976721d85e0a11ffd75a5d2d547f35814e55708262d7318434cdbac65545f125cb94f2b77e902178aca222734107a9826ab0f2491f39a4d4a790b828886be81fc3502698515459cd6e8edf63309a5a5d8469676172697d2dc576f82c13d5f6c19929d7837c37a51205fea130e7f8a29850ebc633df9f4535515c6b3f9c8d159a414c68b5f8745709a59f4364c8fb94b6427bb5036bc7d7b43a2845fcc639c76670286e103e558ff923996c1871df815ac3ebfa5e93088bad7e72391b8081b2624391fdad17498c35e375b3630be926357e67b506aff942b3feeb9650e8b4922b72bf8ae8a0a32a60d021e34a5592fc899c8f8441eb73d))))
(pk 0 0 0x0)))))))
(br 126
(pk 9 51 0x1ac2be6714e3bf2df0534643bdabe2bf8f8afcb9b22bf2c57fbd7ecd6134c7b8b6f917ccba122271d6c45abefa110fd9ac2eb38e69b7de66b05dd15fa38ac810987ac50f549c59149c459a67be259a931c8224ca32b99e4be0a7d4bc645e9bb7b02b0fcf1161c157a9dd758f9cc095eceed314cb35f9722892789714ad5f12e1557dbad7015c9e085c5f72bf4162531d2d6aaf80dde376e9afe6056a3092199ebd7998eaf855a7d2c4b76ce85dbaef4bbe807757d16664ecd0addb5f2e85dd68a0b17dbaef12962b54bd1c8109b7c15240ee2acd333df1e084a8d97b3a8b7e5a5492f28b5f2e90411296470fde28b1d4624bcee2bf8617149383ffcbe3a8cb3dd2c40b95ed4fa25497e83c57c1bb9e548cae66cc6e51dbf42a1f429e49d68754a9a15666d259a12e783daf93c14eccf35d7e7f93c2eddbb38e6b204269f0a6291c67764778d6efca8d97a9ad255c621f84cc712bf524815fb1f3fcb138e5983fbc0f6afc120a1674c7398dd24ff5fb94d72053e176ef98adbe0a96eb614ba2ed176af996ade3df6553f8699c01)
(br 162
(br 120
(pk 0 0 0x0)
(br 136
(pk 8 28 0x1c88829def61d27cbfea1648ccfa38e3a2196121c662be54a4f19dec7f5bf1914368e1988c76e79171f7294db48aaa36a9ac35b94bcae9bd232953a076556f19f4ce5b0e8adff364065247c77a7634316719815022fb9e29532a9f4b61d34e4c23e150e82b5ee5799a6936df1e0aa14af670684645cb3d93f69c73c99a561777a0875264e57903ab06b560a4ee94aa4f57a8e9313)
(br 124
(pk 0 0 0x0)
(br 121
(pk 0 0 0x0)
(br 113
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 173
(pk 0 0 0x0)
(br 181
(pk 0 0 0x0)
(br 189
(pk 0 0 0x0)
(br 135
(br 123
(pk 3 6 0x5eb395d15e3394b)
(br 163
(pk 3 3 0x104a59c67bb)
(br 175
(pk 5 14 0x13f05debd4b99ea463b3867bb221e776cee66b85dbadab5)
(br 171
(pk 7 26 0x1ee0dd82c1e713cbf4ae97506ba9f43e5b10ae675060b7e98e651af6e1177b76156da72cf0938b72b696de32b90dfbe618e972bf79164596fa7e6b5afbc6604fa71d4e2d2982dfa45d76d2d9c7348bb50fc2e4bee894675d)
(br 159
(pk 6 30 0x16632152aeaea1f2c8e08c2accf33a2edd21af4ce2ab536597917f2a319b1f39a4dd61269bcd47)
(br 103
(pk 7 28 0x52c113b745f397293c2ea34fbaddea4c7e9c4114f283f49c7058d267ed7b2bd3c8848da82f577945afa2cccfae613b39e3b508b1dfabd2ba76148834776cbca2b52ba9c254a4f6be6397716fd12f9a4cd720a8f0d47)
(br 129
(pk 5 15 0x8eccc170edd77894ba63bc66bb354e4f4509)
(br 178
(pk 4 13 0xcc2a69a2de6ce98ebd12bd4bab5d287)
(br 109
(pk 7 22 0x17eee0abdcab531cefa3147a50a9a0bda7e5de24d8256a404bab721bc6f62ed054adc16b5e78f8bf2a35ba0a905b75d1f6c4bacd73033d4bf2d2f17aed519cd6f86cbc789767b2e97add316214f4ec09d77f96c59a7d365e4f7c5497716b553f98ef8ec27ce8b4854e63bd0cf7e5b30ebd90bbc5ab5694edae93)
(br 110
(pk 4 6 0x64d1908a9759d39ed28c9e57)
(br 211
(pk 7 24 0x5d8ae45bd5d772a835b80d468707195d9a72f1112ea019bf781741ba3e0e33bb74235b8572eb1c579dc5c37bb7e76a8d4a4c24ddd0fcf2876b84f8bc31cba69cc98a35ad7cba641b4c594957a2af3)
(pk 9 36 0xf61a5ed1da9a67944aec04b6e7dd86b4e477dacbcf13ed79763bc5b1f054f657ad976f62f8f7b8c3f506baed5ba1d3b36b3dfa571ca8ed17043bbf5ed741b49cccae1d6bdbb267ba3e69a55bc6a55ea1c55757efe415531ecd3ca2e476faa4bb6339803d484334c548b1f399f5c9e3bb4eccf506ba85d1dbf7699415251a24aaf930bd12c585db4eed7104d33c4ae4770ed346094526ba4e2c6519bdf58d79f348e461c46f192f35f2bb49ad0bb1f6e34999866bacd75bd9e314044aea366ed455e90a1c558e439ae41362329cbc478b1d4d31b34fab70851665395268454c2731dc734aae35e3b18ec6af3b8c6a29d82abaa363e73dafd12ee80a84f055ecd05575e241a682bba0bdba7dfbb54645bd9f42ad3b12a1d3c10dec4ad7c2ad979753b19af5fa789f4d3279dc7283dbaca85d91ca25d298778ec535e0bfc6b70aec70a2f1d88abf4d763e734ef68e4c704aa9acbd3b3c89cc6af49be3b1f35ce6fd6782b17bca3459b4ee4f7798e218be608a94d31399e72a153431cae8ecb6a68b749cb6e9da7c108a89ccbdec7ce6fdda9365e18fb50ef1a4ff2250562917ac32b5cfaf3a7))))))))))))
(pk 0 0 0x0)))))))))))
(br 120
(pk 9 44 0x8a3f0b76a0b1ba29865daefd02de45bad629c7733094dfe39e68970b613fc84e65ae4cfa5d6d1453f6e3476fc0bd56370ab0b81076f923a9deb31dc14c0bac856b5e166fc6e8a47b7c777781c6ba9817e3613fb9fb4c238e2bef5281f0b66b9ea46b9f4dfa86296d7749f35d5e6225d0f3e6334ccf7fd91cb2598b7faaa15807dfe169738f0961b74776d36595210383b85b5cc93de3db816e38b335ed473e791dd7b91b5ae19e970b337fe717e995536ca22b92ae16476d2b1cc39b24792ac854d5282b24d9439dc4552fe4531056f7de1dd17c6455ff281cda8ae629af328060bedab3ea58684c81a760c449ebfed5bede6554ba5ad4b621f69f404cdc14b34b8cc0e698ab0d04a75d7ea7c4e08d7bea12052b6acb66ae28ab2dba02cbf8f798099ae9fa52afab04edca53b9f5ff66888772b21cf4940a53ed1581cd32da5a044f40a9e9a65b1f84d4b6d046956f190ad51612734e66c6ef1e531a04e9d4a8c9ebfb0eae00227cd7008594cf671eb739bf53d3f9254ae22e5003140e5ff7b744b0400c9a5c4e14c02311c63ba5c4efd65ed123dca84ca1c700d79667d6adf6ffa584c810da72aeeb80d76c2649e6b)
(br 107
(br 182
(br 113
(pk 9 42 0x13e0fd2c2c1f28f90d8f88c76ba8c92c1f942ece9ca72cb6759293110a42079b865485678f59b652121cb8bf0afcbc7b1c0fcd02c0bf1e4271e605d731df904b3b91fe9eb37ab816598ddab4ece44f7572745af30523fc7bf42eb2ef2988f8558469ad148adf11cfe71c0af1e7fcce8d34bb3aba8d771d8e2752ff1edf03f6b445637778c972d8965ff11f059c7728ce470bc77facab1a198adc42b8263e0e31d9c715980434aff57668d34c23d1c4e195ef14f7c474113bc78239c7b7391599c3444b26383c4c3975715a7d9dab35732595b84c1e33072375731fc78489ce394d8447d3d4085f8b3fcbf5d6cd3d81e7a8215334ac5ada2db1903ab9abb935737292109b565331d84ee09780467b447c15265d63e520c8395af903fde0d56801fd06cbbcc7fd7acd54fc47cb6c7c0e3217805e6594e29f6d69856fe15bd81f8200407e921bf4169e95a426b4bd6b34b2b3a69cfb45e65df1e0062a587eb738e132050e176ac4e65)
(br 99
(pk 8 34 0x1ab84737c156f1e375e8c7fd21faf7fe8cb09e99ebe3d4d4ab2ca74ec81f0a5b5345b263597bcc4311f31b2f2b0accc2431c1e35ac2b14c68498cb6f1eff165f47331c6567069b456cef1f6a6f868ac5cf603ec73e83c1c0211f2bf2c8a4e11f08f470caa538e6b091b9ec0e171139216475ba8e874b5a84722abed5c1ec2f1f04811e3c0231cddca712756a873d81cfa956c8e5b5b8c9dc32babbc6a51af1e55ce66b38e3288f9cb0abc15142380240cf4d5c07eaf3d2be11f5618e1a010c601f1e33001639b8ac00f78ca00226b687ecbd08e392307f8058ef1e5b3ead591c646503888ac357400ee85c00c10025ad7d6e7b4f491d474b438ee40b56277f)
(br 85
(pk 8 39 0x801b534b4c32f8f689fea698ce3b5f191dea370ce233799a5ac2423e0e0def1fc5bb4ef5d02dc8e342e771c43bbe9acc5275c9f5c02c73da7a95696133eadcce1543b564511c4e27be3c7729b687eeb3385c2a05b1c605c96ea45a7abd905fe9713eae0076396cff5d6adba327b0794eae934b798cd5ec22719447cfe8a9ea04058a87359a6fca5b3a7b0945adcfa9713abc47d5f)
(pk 9 35 0x55caef0d2dc7d1304d1a0f837bc83ab9e8359c1aff13d7b6b87707cb75940eae099be35ab79f8f043093fc3414d79e944a622cd3d8a76babbc6daeb2045a150f27ae4fe8aaf0ce1f78f11c720104706807083f4685c027178d2600277bf53400bfc00b8e870fcc7fbcce7f5ba8e0ac02f1f152c265a51c340b67d5ca391357eb9cc0efab9feaf390782cfe3378ce6c2817b63881451dc03ac82b3af351d2eb6322b5aabe2728e16d5f44aa4ab71b3a8b78f4ba7a4333c5275b457d02dd15fff82b57cce2778f056f849adff9309bbca6727f3c788e63868b4638048f86ca0f578ca0b0a7a67399652d6687e71c8f5b84c2ac3205ab13a1c3e57cca6f8392f0eb71b74f16882bf4559a9751cd30ab7aa2cce2b299fc2385615b1c027d1de012beff002242cc47d473fddeaf8ac2ac23b74fa67961585f68aff8f0ceaf8ca23e810ee4e6938ea53398e270a898c20115abc91c9784cfa0b4020f88f82c2648e007c78f500b887100bf57eef6540f2616bf5d71f202c0277002fd4bcf4cfac70fd6edd3390222974b2ea1d47138d01634812cbfe5b3d8aca683aba9))))
(br 165
(pk 8 40 0x1698e162cfe37216fa76d1389b4196edafbfe0f72908ef16458d702c5674fe78fbb9f22c1d3b38e6d3bb1c9f45ac8148b9fd1f51fb16baaf4862a10c5b449f8aad0efda936be521d43b6ffa8755feaa877a98b178ff86452b0a76a7da80ad4aada4d6a29c736e8926a4d3b2ab0cc256f1e7f0bf8c16e1a9a736faeca53b05729b42ca2937e8747735a2af8f2d915f92d8caa335ad12ae936a47cd01c1ec2af5a98efd059c728bc79ad15a4cfecd6989d31c770bcb2cd6f8adb491c0eef33aaad6329958f16478177ce394a9e51058a7e0f1af2659a3b67546054267794b61217b6b44a40d573edf05b94d735aa37ea4f346bf78aad327cade361a5e176a591c91c860f99c2fb4d65178cfe9335a375ab945a157fcd37d0280ed72e0179a1c73abb565d1768e27)
(br 173
(pk 8 32 0x593d3bc8fb3a821f298cbc66b5ba72b54088fa09499cddca51d04b66715356974d2788e03c472d28a4cc702a63ef99cd33bc5ec300815009f5cacd4b34dba676bec35b85d0ea3ac88bfa11f0f8c6faf36ea085d9ab74b34dafa8e876ae7c677b1fa7d00aea9db71b23a0b5f79b76ec0e67db8dba870bef9656938e0ad7c23c5a0b56baa2854e29e903e3c8ac271ce49eaa085056b3e3300ca7de1977c0200566e56eb342eb708e0059c00bda1cbada973ea7a556ac812b1470c3a41c47fd4471920fbe11f6c8bbaf9445603b8e2203a0484d76ccff31cb29316898ee27)
(br 187
(pk 8 34 0xa447c473bdabd5c28c54a37b291903af56a639dcbaf33fcaf37d8e42ef0ab7a82a7a5c4e6b3eb56af8a44c65047da08f3e3578a57c57c8ff8f1abd5d91d7aba9e2b53584cfafd6befca763288fadc2aef08f88e1f057ce3fa9deb64eb2504d366a29dc57f57092781c26da37f572befa6af6a6b4b6ad3e277988fa5c65339b9ab95f2b06f85375d5921bd1be2f30dfac57e0974c718fe3d6ecd098ac9e8adadd0ba7cef7616b1c639dc6ed72965eef19a0b485eb56cc52969b67db30efa9b5f4f1f26672d8dad70da9d9f499deec9f778cd74d30dca5ec3c7b5db3290baf877422ecc6d72cc2ac5ae56499cd331cacf5120ee63b5d925d0929339f5a4849e2a31cc71416b5cf6ff3c7b5f3d94849a64f19a2bd7cc3b8ac1c3db937f447f0c9f2eb62377e9a6d601)
(br 171
(pk 2 1 0x14c81)
(br 163
(pk 7 27 0x7f5725e0f54fc9d3a69da9ad22d6b98ed5dd9873c414ef531940aced590ed71396c8629abac80fe324d0e11cb2d2c61d017570eb7e59a652f99ab9dd464f1abd5c7708e27da0644e1d5f88f853985e0f11799df159d11c0febe5131dba674f4b2936b1dfaba59fe71cb64221dadd695193cd5d4874d32a8aad6f35d)
(br 151
(pk 8 41 0x5511c55d5dfa5b415a855769e9ab9dc8401fabafd54d5e2847a518ee4b3194d5d098ce64f91f5ab7425769ea0408e333ed608e9e7f9afbe6398c91cb29a3e227885c1e37169c5b8c638ab2d8789dd92dc67bce9b235f5f27d9d202fca766d31c17cda235ccc3bae9b447dacdffd27f940bea42127f9a65545008d5e298ca6a5cbacbcd68b4d5d6cc7298888f9cc239c98cced94a212f1a76df96421d1b9a6dd27815acff35c77d59c707700d195f)
(br 161
(br 130
(pk 0 0 0x0)
(br 179
(pk 6 26 0x4bd5c73ab35787204e051d909cc47d9cb3019ab9929847417e89d766ae7211cad7eadd2e0f5da0a7c4e71d0eaa3b8cdde157e401)
(br 74
(pk 6 15 0x49a9354c47caf935aabe11caa01c47a3a7a43854f88e971d56594b28b959ce394b840fef6ac01)
(br 175
(pk 7 26 0x289ab9f09357a03ab9abf5a1c82128f357408d687bbc4ebb0a88f847a52cde335623e32af833eaf3e675a9cb94441e7b75a5db19e9021f8dde308f4a5994bbc47c4ebbf53eb42388f82ca41f046d5d6a63a8e5d13964cea63570b117281d118d7c3f0bd296c6e15c2ff9abb1c6747aecd5c3ce3bbc4e5355)
(pk 9 36 0x1ad6ac1e3baecd91693e0ef338e5b41779ab8569476789ee25491d9a92afc978e6c9cc6e4211cb6bbc319ad5dcaf64795491cb2071ed9a55d5cf460cc185d5de6bb2108f2ac9e89357fd357cbc4e57c0f6c743b7e94aa47bfece2711f669b2425b3c42576cbc11e7a813f36e28e0711caf8a82389f23e8272bb059442a63b5655672c89cafb5a8c0110eafa4c65be11c87ef67423ee63aace3bcc64abea3b7c86f338f2e660a8af89357d76275b675841f2c955de11d3d27babd2b56f18020476ae59871bb3acc2be6e3718abd464de389caa78b2f7e5ec57c5596c6396de671c4ebb612a8904df8afa10af8a9bc738e6ba8cba05eb212d8de1c57dace203d5eafbcc2e595ab7caa2be21bb2cad4e6df2a841b084765f0e0acbb95ab8af93847ef60b56670054cd5adc0b3e332ab7d0e35611d85863278a4c853d79d2b593d2aade8c010444701f57672e8bb330dc2dc92048f5a96d7e9335852aaf5ab3385484baa65963)))))
(pk 9 44 0xd7359edeaafb24aa1c9261fddb955edd03ad464fa63a76af8a59dde556ae11c29747b97090532c1f2cd1d9a12bf0ab779a6f50aa1d7611caa9f4a00b5633194001726b3b76be423d2a765d75a084b9484661531df45a6b4aa0c7198cb4a9f0f8e6fa1f93f049fbb0c7008a81f6702890e9847a5695fb664bcd694839efd465eceef966ba878e48319be92f3db74ceeb410abbdca42126b423955eb4ad61de01df03948b466124f698008f3009ec0e5d6eef84909a73ece854661fe6832a79af86d7d6e977eb574389df96ad4697b4d5e7a4b7f86ae52cbdab5d5b815647b57c1f3650e47814b687320df160de30eb2f3f31dafce62711f3e9a6d59b277a531807a531b08efe6420fc18ef6ce630f6cef32d9c0b27491e144e23e03214f8ee0f34d6e535daa8ca02a639f4b339a3b2123d2c1194c4e23eef195ba9f27423d285da0cfabaa833aa851ddf92989de3195d8caf67fbc43dd1ccc253d047069ef8ab6481d8e33d9ff0e590a974a6da932be551ddac1dd5fa3409c7)))))))))
(br 114
(pk 0 0 0x0)
(br 118
(pk 0 0 0x0)
(br 121
(br 100
(pk 3 3 0x1ab0a8ac57)
(br 123
(pk 6 38 0x965f9be81d26b45ab74953c484240ea338e4f5f9ffdea515c39dfba0d9306cfbd4075d059552e6b9edfa72f1e131dd14576aeb5)
(br 98
(pk 7 24 0x89117c9825f7bd04660dc364afcd886b3b63de676ebed159a12c935e93bf7c6738e218d5abf6dca522cfa4d0219b40a7c9e27c88d5b8b89e793582628cec8e35beb725e0d1c590ae34f19edc76485c71e290e813596e9f37e77e91f67ce43c3e8b237bc38d9c812b1cd3e670303481ef61f288e00b5773cff)
(pk 9 36 0xe61c7bd7d7df7b629565993c876b0aa282c9e5859a9721a9a0fbf476c3e51ac7dcf019abbecd5d6d9a96434ba1cd60f8474573cfa0301e77db88e933366b9fee795c65822e9e2967b27a0af59a311dda2c31584c8173c6505bc7a5d0fba43b5751c233e7938ed2e7b388a22a9e7d0e71e34140e7f359ecc09676201a5d9a430bc1654ce44228143b01f9569f25959b01007b166d4d0afa42fb4f3d7c8060be511c013fcd728b909f7d11dabb06ddfd069cb5778f5501ab7734760dbf6023307cd6a74b204fe4bc506e0fc99ed14e7bc2bad96fa4ce60ce59b3bc811711c016ae6aeff35cd2d5cd6eb3941278ac57e7826b20eef1e8a1dd6ccdc1019f4ce1ae79aed2ce9478727b07ca5511b5053c3b0dfa976e90c6902d2126460d2043dfc0f53df94e448a3a9025969416e97c163482f1434161ed405c59329c098a43e51696cc6330ba341da505fa1d34e7c7f7981f6e0a61828721f3e43038d39e9d33b580e27c95643e51b4e6b2daf5e6d27f965f9cb3e0f2b12e34b68a063581d3c52a5a4fbd6aec9fcb533a79baef370903c3e4369019df14ae06b8aa88e0091f))))
(br 97
(br 182
(br 113
(pk 8 35 0x5f9088a0ff97980fbe3339092ca457f8016b18fc78c672594d6975e3cff6fed37e952e48ebf0ab8773cd696d12ae4d6d5064bdf1cb281c8465d21fe016bbec32850ca07339c9ed4d5e975a400ef849ae0a5954afb3fb6ebe6989e7c0043180424a5f1dc7854e4d7873881dcf5f20aa696571c442e36a1e29c73f88e679cf130640e23a1c8f3362271d3e23e7b3fcd739078ad1756963bb57)
(br 119
(pk 6 24 0xfb09a7de6a388eaf359fe8b15e48fecd38e7b17cd73fd5eb6dd78f4b0f1ff6134388eaf192d8ae2811e1c9d0a9ad6e85cbbb41ee506e97b778f00856ce3b8ca3feac7f1df57)
(br 115
(pk 7 26 0x56127fb49ae7f0999e08eba3fa3c71b25be08f6e8b4394c770ba260a7f9ecb6598776b9fcced3aba5b6824f66bb6a59fdbfe3c11e283d846500e455265728657b0cb921944e078745987bc328fc6bfa8d713ad465afb0cee05dd1ed9c972295dc9a698b5eaff1ae8733ed1c745b7093584d5f)
(pk 9 34 0x2fce3b4804d7b579a4ca632948b429a4c0272df2eabca4e3b09082b3bedab9ed470ce7dbd90f0c2ad2e07005ded24796cfb57d4a171683c47dd9694ed97938ce1c7bf33edfec94984b6975be8b191d0e672714814c87e5138bf5de3aadd0ec97296516af81447de61f9c4a6b700516fd2cf741e6e304727b52d411fbd74b5974f958cac272570b7a388fbec47047c47e50475114855341e422d6ae5aabe08fbe5d6139130648042396679294b84199bb7078880e47615feedd5f0509c2388967b487005c8b3e53ecb4a6071730094c64a5750b8289e7c5733dbe59bec23b3823967de47d5e2bef62be35cdd8fb6253197ebbd2edf15d16da009e4ba725265618a028ca5d7984cd67fb94d32dabe2b4515f0f6e8dc4e156f508fed29b0abd2eef3e9ece5abcb0ef009c76e9c9f4577da5b3800629ae1d7c8871391fef6bedf78cb299e717eb9547158ae7fdab0abc2e427b099de23b577f78f3573088e57d175627d5f15dba3a87e4357b5751dde5d3f84de3ca584e5ca77))))
(pk 9 37 0x64b56cf5d4bbfb680ed883d6fbe71137e93a2ac39bfba42670ba95262d3da7c458601bd80fa4934c3156dc65d3c4316b5ecf9c4848f6f84806aa2a93f6eda5bcb92e6ecbe1cb30aa66a6031b733c97dbf90e030a0ccc59e778cbe3b38e4abe3c3f988988c5097c388b08dcd34bbbc267f61f28b309abdea69828a8f6137296cfa0a6990f9b572fde61329b75ab11f33a7c8f2d81ca5262d3fbbe8e78f4b9a6e54fbede64783deada78fd58c4fe9e19e7c7798db94c148f6d1133c265b27b56e38daf8ecd0983dca534b96714842a5b5ab576ac14ac27ad5861c840e2b3bde229fb21c264f159e2fb1b9c5fc0c7bc4cd32173df7f921c2814262a2d910ac259c15c3013b5a3ef847c5c0cedcc56a158a199f0dd4c15e56d2b878cccf1026bad7d8982908f3871f4f58709a197b3636a6be5a1e674f3c6098789071e1d86cbdb3da23e42a549b5a2c8f1da89e47c1f4b847f243c037fca6a416b8ed68a75e42e3c09b0c864212a5dbb291da1cb252d3f4ecd379be3854ce632d85c152dcb84cac173f30e13e503e38fb5a4864f0704cc92da6856da8714a12db25d938ed20fa3c18995acf95ccf2f5e6d65527))
(br 149
(br 111
(pk 9 27 0x56818ab34ad0db2b0d3b0b40af6cf02f79b4a6c92d98fcc2bb5014cd2b63593d73a15c38ce59fc8b67d696eaf5dedb2c6d218bcb26e538174d34872d9ecfadd51d925377878f5218799fec2bca7d5ba430b91ea6b0c56974f7ebf36e1e2b74f5ea8e439f1bb4e164573a1b83c93a6a953ecbc432cfd49f13ad3ec94e53a99da839676497c397e932167618dda715c3b0b34ffa43e49f9677682cd9c8f6899e699b2c907b3487ea2bf31a34cf321cdddea3cb3d59c67fc9b4ccf313ccff54386e9fa0c5ba392e9a33f791e143d74bb26e538742ea391f2c754f9cca4b70b07d4c676d0d34d1c544ea18535277cb99d0ea6a7c97b7af0ea370e3d7c9907ed0adab8e1e6560f86a5e2dfd76815e55ba5cf686538640d7a90149b8ed20e3718dd92a6f790fe6525783ca78764bf49ed954da381f7a51c29f7faabc2adf133df6c9d232fa779db8d21eaf6c49d1219e4f52e9073b264c389a7a9eb0ee553abcf152bcf682264daa7747aa95ba194e125b3649ef32b13)
(pk 8 33 0x6403cc89a5fbc061fabdcf38b0c03150bad447c1354d125a8553c9643856d4296a0aa788bf592131bbf8e381d86124f4b6138889655e0a47fd8b7be1c7975eb75d6ef9f05e289f9721cb6f89fc9e7d7dbd5be276e4b047ca43dc908b32251ef0cf64337acd03d47538dd9a1f251430ff95764e65cef2f867f4321619030cbe887ba170b3ef07a764b699f6bc3386b5155ba7ccbe1df6c234211a3db973ce60b3eb082ad586cd0195826375302bde01d4701d4a282ececec5423e9d158a70c522635f6535ba1d3fcada60c9e23e7e4aca669af7285615988a80c8b856a1f456e46862c2e3beda2dac367))
(br 161
(br 138
(pk 0 0 0x0)
(br 179
(pk 4 9 0xf556fe90c44a273078dd1631)
(br 129
(pk 9 32 0x870c8ff202a37b0edf1fc29ac8f847c0c856ace05c28b21c4c662ae68efd3fa43023e0ece7b117ea2dcbd637d54811719aab2c8b9f2dcf203b3cb80efc8cc26960a33facec6754a1dcaff9fcd6034bc311ee3849bbe5aa8150ece8edfa43614f8167633e190a5c0771cf111458d27dcc9308fb499ed62d02f9972a7d548658365c0a32134aadec5513348925d4479c30e2d6e69db7fc793e9602c3bbdacfe1eaf2f40ebf78dfa8b2a9bece01e6b598d3221d9edcc39703d081e038291f05af9c93d9be320fd20d1d4e2511933b96d41a0d0f478a4d2427b7c72b5e166268240ef1a128a3b01cdcc645b5b34677ed34870301d2f19a5c267b7912c86b77ee97c7098681e24d6df01f5e6e07f2a9cc7c6e3214af568cd8894b9509ca72bcaa8c979293c59cd881ffa59cb92d8fc78334e073d8dc2ed2c919b8e2a3c46430cc84c67af855a1d172e557e9661f98ce381cfec2ef31)
(br 89
(pk 5 14 0x2f5b17e8d15a5c67314f95426eb1b8b28107ee66486e10483e585f53ef)
(br 85
(pk 7 23 0xe462e39470a4aa5584b62bd4b21daa847f7dd69737c9647ca23423e522a18b7ca75e1668123d0ebf17c1f4b94c3c03e582af91af6647c9634f61f36a439fa60bc63ea734bad464ab6e21cc52ed8af56a962614795de730583ce52c67f1eb7298c67c15189cc4465cf6880de3dcbfa33e18e462f1)
(pk 9 33 0x166b2a5a41a1e51157da4d7a188c91552722b1107d78cc7906a6588708476203c899cc6e8fb0beccefa8cdbed899098e39e42a1fb965dd63a826e69fef5a9d67d834c73e77f2bcdbe2b27c49ad028b098b42a5d158cbb27882a945f16625866b165fd9c34270e0a9990ef352c2fcb8d2a54ee51982a9426d889faf9194b66a5dd62fb939866875d52e137abedd69f0f0a2cecabfe710fc26cd39a5a5c4be487b0dd6620b23e024e54a5cc0a957a7119288882b45bececd4b61ad5ecbde78a7c7825fc7879c9e4ce52ebbfe5919fe39e3cc41647d5e63e84977319d2e7252d271c879e33accf6089ed2e33598ab08cfca61b7170c9c818ebb500d4a98320731b4bae5af41ff8f199f60f984c52e960a4b8d25ed7bcb71df2c3f2c8556e05f1e341190ef1f7a77f5cb35f2f20a84d4d68a593ecd1a78b8e4b4f98da5f1054809e2eb06f8f178264fcb0ab887e983fbd3c61d9c668d7e4f1655f17d99c63f1e72598c46667af9728baa82a1a3222730580ca6cd7293f2ef1e0d17fd))))))
(br 171
(pk 6 21 0x4f8569c672d27dad3ad09e76c2fb29f456ada615d19d266b871cb4c6b6df3356fe1ff56e38d204f631)
(br 165
(br 204
(pk 8 29 0x534b93d7844545abe54d039540be90117aa8dccec2fd0406bd91c2adf0bb574f81437270f86715ef1ea97839ea4784888b5be0b6aeb74f9abab50cc8224e3f09dabda8166a3aa9399168cfab211b88864540e05430b87fcf2d5dee62192f32a075510fbc8b1bb38665c27b502ef910c7e21b991fa77e5ab5b9bc745a231139be20ebf339b21348f3ca3b2129abdbe870927ad5e6fb5d38e0f)
(br 113
(pk 8 29 0x1fa4e152f4f9b28ec6e4214edc8d7c87ec22d51df6eff51cf8d2546993d7413f32ab534f271d202bd0c9531dbc6bf193642ccbaae95b15e8280a55df8b592a51d37ea4045e72df0a476ba5faab3574fa76df5ba3b364baf1e3e35f74d1193a6c8cb0838be6fdc716c9012fd6c26f533b0bf52f764d9212c9ae3865bc73a6076691b247529d346cae527038294cd95af3e9c71c130705ae3b681d4edf7a997f29a07539fdbe5eb2a271ea4ed5bbc4c0b791e7c7df96a3f297f4f566cdaa677b96b0a735854beca2c839c84e0a8761e39ac5e2fc9ce6dccaec4960a9724d0394de80fbe02faa785c35aaefb4bcf9e3c054bce42e1fad40f4adf9016ac33cfa8eba0389fcc09c4c2a87a74b79a7d2e4f75fbc72d5bf91f)
(pk 9 44 0x6cf25de3712330232676aca647c0ae988afd1dbb2f19b247a94b34ba9a4379a59649f0772abcb6429d9e43ec1c8fabde3364868ec869cf52d0cb8e6ae2dda27c6d32b243212ae3cebcfbff2f79e4fb6b259190c0d9ca3cb28e267317b5f2e4fa997a8723efd0d70e1651d3e1e4f84ed49f5a9e69f6b0b9b85959ad486b26bfe27e166b35e0b19e1dbf7749c6b1c787c206ea709302d9bccb613df9669ddaa9a4323e224fed78c5a9671c85ab613a85912f29cb55f4a6cb24cdbf475210f907cd66d0f019382db13bed4ba13cfb5772778712ca3d2dea37439ea262fe9c85ea07673d40c370f28ed319dc729d0c6717324e394c652c846e97ef1cf3c2cb3cf9397eba5119d3d85483967c90923dba3716b5671dab90bf83399051d459291972bf09c1f5e2bc8b4d91c325495593acaafd748ff79ad067073cf2b239a697019c778c421e33a96ba643705b52fc66be8e0781ca288d7e4f3bdc768b25b110391cdf205a6cf2bcaf7f6471d45c215d6474f91913abf74b733b17b4af138c99c1e864760513964851dc3a9abf6b15)))
(br 179
(pk 5 20 0x5985f55f93df62613555bec32891e8719e78a04862d3d83de69f)
(br 159
(pk 8 30 0x676b778adaa9ad69dafc3a790394cd3ab3d42ace134038ab4c1bdaf9ae8d6265b38e4782b3a3575e0aa1cc88f94dca0a1e3d5e938e039119782aebc664591516794d247d9c96c2e61abef6467d6157b07a4e3bc6b2ba28090b1f6aee7b94443c29f788f9d40fd9df6c30ebf5ca28d1ce390dabf8f56707ef83c0aebed75079f5f5a675fa110f59847942ce923e6ae23baf35060b0fbde0bb108f8b82b6ae46b21c6b074b5d09aa68757ece9c723c153a12338ba4baf2d81d0fde3e8790b09c73908f9108f8bb9e07abf9466654b6dd561773c24e4c8960afb17cfa137594fbf75ab82bbe6afe6bf27548d6c934c3af32754d23c9d269f)
(pk 9 40 0x65bee503b3ad45b064bde33ef44c6ec9f7927db4d26af5a93c4c2a7333d3e1d0bb0ca778f96670fcbaf323c2fd4728efbce93a13ead7cbaaf3eb7455dfa70f90abcca22d4385d3e673d5ec8f0a720f0d967ca2be4e2b7b5339ad534b2a533cfa134ba390dd653f1ed5b7c871e3c79875a99e535f3a455bf071fabdbae7d11f0a35a0ec37e991456edf29b0ccfca21221bd78272e15ecefd2194c2669a5a7cfa97f1e3f12f0e1e4b17447c9e96327b0a1356edf038a8934c6972887425be96a5697304ce6627219dfb555e9385d4f9f5f97da94559697078c56e0733dbf47390a89f7434fa9e55e27a39ec440e72533e8638696dd3885c1bbd87b7fcca38177d92f3289cc44fbded643b8e778c96ad474b34f49656be0aaa2a847c3be9acf0934c66968b7e5f17d96c91dafe973cc4a252ba026075bbf52e778fdd6c3a4e554a20ff51844db2778a8616ac060ba6bf41ec7dcf51ca2af135a9cca77c03d1f945d675c711210ba1c0ace4793dab8b4f6c37f))))))))))))))))),
(br 151
(br 159
(br 122
(pk 0 0 0x0)
(br 121
(pk 0 0 0x0)
(br 138
(br 87
(pk 6 23 0x7f15181c7d922f83e4342cd3fc7a8718ef62ad1815371379815f92c4e4c6a318c7ab5099fcc7f70786a2a7dba521b)
(br 102
(pk 8 40 0x2fc141fb891a94f7421b7eaa53c982160ccf528bc42ec87b080c3a79c46e52db69fc775533b7c285fa11ee1836d0fba4d4a6cbcdf6aac2712cd863787290a7f3e7d0ee0a0f46b684d15caf72db6cce4a6455cab74b76fb0d3e3f0350c776680d84268adad2f79d83df894ac65f9acc479638c7eb17f4e174956cd4ab5581db6b0d080c437728adcfe6b2d97c0b0b94ff556465929e7c24fb285ca2f96cffd273c7e255995eed8f742f621cec55f88858cc262eb31c2c372da23655cf6680c5f47656b7dab7279bdcc6523743895be9f3dbac63462a8ef6a53)
(pk 9 48 0x6e2a1c895eedb5a98c1f1e9ff84f77b00f455befb798be315aaf4dd0d39b6fe0f4f868335af87c8dc161f2dab323b8d61d71de23378ea6b1f5935a5b61ebf6b6cc142cb7a738f1d5ee24603427d30bb944fcd7d4ab71dc3a030bb953b0525fbaf02db1d44fef4cd97e2a7f8f5e303d7e02c154d2c9a0b2edfb48ea1d018799b5d5cadb1ebc627e5b1a2582ccbf9ec3f014770bca887e232a2f6c4776ead5755baf4b6c6aa0fcdb362c729f5684ad4fb3816591098e0fbddb63d2c426b55e9fc1ed58c5d61ab32559fef883e715aa7dab31cd23d31aee0f51017512c9623d196ad3ebda329c03efc7538adcc98138f75cff937b8918be22636549367091d19b6d681eb27d3957867941787c554ead4c73cd44b379162a331dcc1ac7a72a315399fc16a7193c8683d3ed5a998464c75a962be4a60f1de280f52a284cc73db6ca6588c4ff31df863f718d1a9)))
(br 182
(pk 0 0 0x0)
(br 176
(pk 0 0 0x0)
(br 158
(pk 0 0 0x0)
(br 164
(pk 0 0 0x0)
(br 113
(pk 0 0 0x0)
(br 120
(pk 0 0 0x0)
(br 153
(pk 0 0 0x0)
(br 136
(br 161
(pk 9 37 0xf12899f0c9af187e253386c48279e0db928837919ff031d57ec2693509a88cf1a74c63913a43a414179d7d21706c3c97d66471f955a9a63939f31fc3d5438c6df18b6adc8f96a33ca43b56ec2ea2f3e4fb3b623121fb9fcbb6a9f925e78bd48586d5677fd9505abc9f731e4c9aa621cf54dc4a6aabd923179895cf4e97a252269fd08fb55ea594cf52adc455e3112878e687e53921b58542254148f729457a2a876f705ff4a6eb57b630ec2a68c5ea1b02e37aa7abc6cebcd5e1b7ead5202c36132bba386afd6aa8eb267463966b6f8d635b4864e964fed68241cb7c7493e4fd35093ed6b444b216b4ed119a3e1357672f1b2fd504d4e90ff6f523d2635b4b66433cb0df17e4660f9b2f71299c8f275f687a5108d21fcdbe358d7a5fc23eb51b055d19c87356182aeab7211e4b22a3127dcc87729307c1efd02c95aa43db0db06cec14dbd2246e2a2528f763f91f1a86abb05c8fcfa925842c7b6df19c4abc635dcf8d497869d86adb0a1cb3ed294ba4eb0daf82f3eeb3391e6b07aedb7aa0bf280b91f07d2889812cc6652db21b54db3ca11b04a8e4bdd978c8f528953b7e486316ab7c1436d90eb423faf91ec69db7d760a87f749)
(pk 9 31 0x3dc51e5e965e69bcc666ae8bc651d3a31b64d23d2d91e0aa965abde34ec665b79dd82e676aed8d4f3c328ef20f5b237f28de5b799091e9dfba48f32767235abf233640fd267323f99a6173caed1c6a6e3568ef33641f68b2f0f56adabb4eefc14aba934764bf269b0c8f33cce5b4eca3aefcc496f10e95fc9807ba576e511f5abdcf75ab1b58d5b6bbf6295277c1cb768e9226249af8ddca5b5fb49d6bee58525a95a5f6f323c616b6f147674ed24260a927946a0abf6f8961c6efd9a3ebb053eb626b4852d3b3a678b6da2af1133cd30e1ebf83ad1cce39d52953afb3f8670d7aaf5a8ff0e9d8fe14d1bf1256c7f351ff4bdcdadf133c8d9e634b38f41f674dd7f054ed2649d59f68728e9279b5891b6cefb398757636da212fd934389226256906d09fc42ce33efb94977e24fb8d769e7ab520c77ed24784908d6f13aee6fb0782f2c130e69a76df053918fbcf8c35faeebdbed5292daf53b0549a58d))
(pk 0 0 0x0))))))))))))
(br 164
(br 135
(pk 0 0 0x0)
(br 162
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 117
(pk 0 0 0x0)
(br 102
(pk 0 0 0x0)
(br 129
(pk 0 0 0x0)
(br 123
(pk 0 0 0x0)
(br 183
(pk 0 0 0x0)
(br 195
(pk 0 0 0x0)
(br 126
(pk 0 0 0x0)
(br 155
(pk 0 0 0x0)
(br 120
(pk 7 35 0xd2013291e775b801bf7e5afed38ebd31d2e317a90832a5c020076c837a638dc2a8c9e96005fd14008ca4bc1f29bfe4f4b18ad5b6baaf45f111ddba004ca2c6801eb359f44bcda7c2a554f5857617)
(br 113
(pk 6 36 0x9317a430f00b6267a72db5f9db23cfbf292af19e9a25491cfa67f33c9d8eab00203cc700af5766b0a75afc8017f119f0836e33399fea2ec02d30d300b8e595a21fbcc69e26f0bd6e636d85c77)
(br 176
(pk 6 31 0x6f80444978041d1abf003afadd7734db4777985300874774eb1f114507700ad80e9452807c64a79cbb6e7d6a3f403cda7a151a96507bd4c7)
(br 85
(pk 7 31 0x34d67f364d693c64ee005c91f0025a1f9c7079285e22eb49a5c622761a1787eb71dc1a3b98c257290160c5f38e5a37d194b840223e007956a7d6e8650f799caea7f31bae23e528ba8dcd92bedbac23ba2a5df5a17bae7c30804956ae5275b13975c854e6f8b801678011a0940247cfa9718a8ce3c59e58e9e82a08d42a67)
(pk 9 35 0xc87710586ecc2930469d0ee079cbd341728ca5aea4224cee320fc21688fde944eb8474a61d9823eebbd3674f120c9bc6d9886c6fe9944fec2650711f27d37e81e1196c06ebddfa94a23ec2ce4b2ee95e66f289cb06e57f893eb83d4642ce8b57ed9bd584ce7107c5230f96be71cf4d75639be23f4f3e071bbdf3921289c70e2badda991611b7411bbc26715591f07c8bbd9f18f4e8ad7dca2e18e2fb607d9e0979b214ab9c73991663aaf4a8b23e0529fa5e7897ff9294b492ab29c778d3a0b441e901441ad91e7118e31d4e862748fbc65dde8c78b9608308fb1f7c45e16b0650a848bce93b13b6380da80bc64830eb4fa9d6ebe5d5fcbaedcfa8323b2149a9cd3674d6a0cee13e438b4b6fa254cf7eb6da214d6513c5e338e4f88fd3b94d3173d4e2a73969671a1ddfa3891634bbdf4525a2fccf36fe740a11b68a635a0b4a8acd78cfec722dbfaf80ac7115dde3799bc0fc131fa839fbebda5bb6718ea271c7328b3ad26366af504ce334e078ee6701947967c32af76cb267ec423ebb5f9c751a0da928047506e80182ffbacf2d29f16dc7db3917dca31339cca6bb0aacbc6a3215383e4f529680033b34d16f3279fc1469e4533b9f5d60048f969cd46156eb1f9b))))))))))))))))
(br 129
(br 135
(pk 0 0 0x0)
(br 136
(br 161
(br 118
(pk 8 29 0x3d87a63398c70e79a97482b1a1c63594a61b579cd9d4767249a1aa5c33cd9e2d55435d30f6f321c8ffc4979754d529d3677dd2d3b2ff697fbe478970f0a957523989a1b287fc4b5e31d318c74d3b9757bfee55224dd21013990effb94a57cb913bd32ce528af938f60266c979b2268f3cf127c4e988f8bf11f2a9e4ad030a955b49cdcac67c5ac39cfda96bcf2fce6253c674b88edadec9723e3df8cb231a91e794631b1ac1f3e7fdc912bd4195a1b0442ae4752a99d3e1252c90d846bc0ec9df1944f8e4616ffc528ed9184ba64fe027ff1f08878c62685bcf13a6b2f67ca0d9d4d78cd92abfe522d23e78d938349)
(br 119
(pk 7 20 0xcb4a9c3af3908f7264bcec37220ba88442e119be15490b3ceaab725c2f840ba7432d6d99243e4ad3c964e23d399e4dc4fdf92119a2c79c8e66ca2af3887c95a5d9f089456e3f03d8c49d3b4884aad619120907a94580f7aacdec75c9916a52427e290f248b9b29af9173c659b02ceb379f720189f0b04879adc93a431c9ad3f8472cdafc138f9240f630fd3bd5)
(br 117
(pk 8 30 0xd94ddc8b4f6037fc86bd0789274269658638d1da232a9accdc2c7dd6079ec377216851cecdf109acbcb288d862c93a9e1e893734e5b965864ebaeaac2538aba425acc9861265fd1370fc165d65eb71ca1a7e7663ec2c673c72659c0df9e25b34b16bdc9e2eab616193e6406631b0e73e4329af5832aa3b3383c122a9219e50c848f023a9447b155f22d0c8d93c84439303f94aac054e67bf)
(br 115
(pk 8 30 0x47ed5e417c7da444a455c86bcb757ab4e557ef95ed222177315f1db3a0a9664731b8f7be57e90bc2f2e1485212bdc4c6d24ea3c52324257bc9451181340e4c97b504eca22630588f8a3ca2134bdb5884e6592bed4c6e5331faf688c47c145f5aa9a1373b94c6d68795e0a47addd6552be5d243df15b99e6cb7d0e9db0c66c91242b6b9d1184d8f98c49b95cc480a92eb7b190243f481a241284717b1ee236931b0109a918d6ec8dff4b211bb9465a511ad59b5396e63ec32e9243d4d6b166e71cc4beb54e6b506f737cc87c975d64fc371169af3c64b93359c4a55e5a87847caa9207e9350117c53f2c84d5aeb0b14bac753889fb3b9)
(pk 8 26 0x39d9785cb57938966556c6a54f6cdd6c9694b14a1728ced64fe11acc8cea4d9da485ca9c73d0b0a589f945ce16430482cd6ffbac8f2ff940a47d6ac7d2e09329f190b31f42b77a8854f4d10aaecbc26eb8b447e94467b0c826aca7dfa514b987cad65205127b98323eeb23d4a2f94d263710a794848a46d8de47fc7fb52674c493a6363e2748fb089ed65fc4a94e269273e1ad0d1685f897c9af24f3d23f78f4f869664a9dea12534ffb9a4f512f60535bb79c7993a36bd302fd64713f17ca6be4ad75b1f4fa498f9ec8465a4a6d396ee7965acda93125bda8a453cffd10b4df20935b49656d24bf49f96fca14896cc06360d9244fca58ce7a5e7dcaaabcf727c9f876b0f09e1d5ad6f3e06cfe74b33ddc41f27f08d69d392998173)))))
(br 167
(br 119
(pk 8 24 0x37ca267d788b2ada6b15fbe030f90bcb82a52dac1fb87e111966b01507ba0b149bd24379308b4949bdbe32ba37de892372f8f503551355db9ea933d86ed2de82af399c41edf11c20b8066e7941295795a712eaf5bb3e38892c7c3cf29f2b4db418af73152a893833016b27f9e57b793f7a174548dd86e3d9938965047b171e80f6903ccc9807b281fa02c7cc8ce314b36c0453955341669a757866f9007b45f3ad655a79e0558e319ed3cb238b55e6c84bc692691b874929f6d6b2bc24926b45948b8377b099d3398f2b323b6b654887bdf1eb9)
(br 118
(pk 8 27 0x13adf675ec758365e0eb647b0f3de5cbc703b09a1f63a5c66f6d7b274b40f997075cd24495f8f77baf60de615691c5eb78995e57b79ce9058ba7da3baf6b2fc7b226b59217a4d2e4bb79256cbd74c78dcd7e65f2e245a879bca2f54bacc222a8b4d96f1ac49cda58c30239d7b4bd83c2698cd6592a9d31e82f05ecd38bfe7dab597eeaea1277e5c979d8ba2d5fb49ba24d61d1246c45ca4bb7acc9f0937da941941e93dffe6eed60d3b34b02975534a4c5659264b490496964e9871f8cd9649558feccb70960d7e226f6e806719f1d3b5585d12f889a9f237ae336aae076b5446e516423fca23d714a7c2c11f556b1bc25ec6f19f2a5d78c0ece26b0a82c2524c184968d7a49f4465fb59d32480624e6d35e1767c92551699dd3b34f)
(br 115
(pk 7 18 0x53cb4fff13dbd55b313f39a0844795529080992dd810bfbe29f7cbad7cc08496cf6e4373a61ed23927924f6df499c41ed2332c5d16949bcaa5141248dc1fbd29c23e73370caab0107c55e539b506e4ec6910b83da4656b2e1481892751d3d23e39d6f05f7c52be041727e697232398f6a4921f9bc3cbf33af60a4bb78e6ad3a6674e35391af)
(pk 9 33 0x2e568dbcc3f3883e03e36f2177a8c7831e77ec1d7a5c4bbd86ede447b1bdb8de23e129705d8cbe1f027b5317e6e59c227e7407c7a506c6ce86b0bcde20d9ab37490ddab0cc49ed9d5b8cb0a90cecc2de5046bd85ca6ba73ae71b56724e59cc1f21e53fe8f21e53d4e2f6ac372227a9298eb9b997296a3591c233bdef46f13b7a1e089bd7864481ff669275cc0f979f0174ee433dbcf65259391bc3d4b03fee1f86de97fb334980de9654ec66c39f2f4d605d34e3d8de27fe05e28897db0cbb263372826df951743d04b1ffb79db87bcb53b7b2a720b6cd811bf68604d74e6f3db5a38f7c40659586ffa76d9874d90579b6b2a137d9ad78d3e2d17e9f6b6dd27929c18c08b6092d8be4cff876fc5c6de0d5958335b66337c7d4591cbda4836d2dd08fb3ad416d98d6f73da5b6990dc486b1e8d6ba12de05e365cbd0cc970bf8f3e36a9494f5507a7b24c1))))
(br 170
(pk 9 34 0x2bc4b8f2c7c2d76714172da96ae3cbf0364624674dff1bcbbe50502c8fed1cb7e9d275ee60416d2037fc86eb4b85d4a1523ec189f9c50462d573054e75e9e0f613903f557a9ebbad51cabb219caaa0b0851bebc341e260786a1d5e727309ab2180b7a7bd8eb4731ee5c6ff163e591667d9a09879d36e90917ab6113cc442e4889e0dbf09a94bf0c7ef483d2c4f439edea720f61c302d347c6fda5ea6f11f07a5a9d84e574c9ee59b498c1485918ea08fcfb986564737b0cd784c45f913a7b2eb3b083de6726634bd9aa65ca5c6d892ed57e6f2bc459c1ac3d59ab3711f4b9d31ec5ffbfc56e6b5b4e56139197fc28694b2d543923e67176d41ed54ba11e848cf618e94b68976ba2ae199e13091ba62edbbccaf874f8e82e116458d5e3d0ab79b2597af46e1a5d75dff0196466378abb1a4ab246ece3196637079cd2c6293437ddee82c8422af0ad5b54aa0781fd6e4434d49)
(br 179
(pk 9 29 0x354a56abb148a80f5bbee6ab2d878f0e5529fdc5d292592d4b665911fbb3ee4d950e9beeec492614118223e55c174e0ea253a13a149fd9aa9e3eb95ef7d2051f53e677da5c6fbf72b75a4264f9c7af76298201ea9ba62c69e113e20b764e824cb4bd9be3a86eebfdf8faacea764321758931baeff8c4b20ad786f2e226aee9abca72a93669f578552e13bb4f18fecdba9731aec8f87585cc1179184c996b9ddf7d955eee4b55df98d30e3718b3a1e1e8b7126443731f5989ee1efd0dcf62a03b7325b4428a59dc93cdf2a8d816bc9daea4ea1c259247bacc65253079ccf64f05056bccf0423ea2418ec52b5f1e99e18fb8a549b1d94a9d33bccba3de4629512972f3ade647c3a1453ac66f850f71dfa4613bbe03b43b19988e696ba6fea0216c114890744c113138a084c3bd66fb3de63501961423e1d63933e28b1999e677b8298c47d3eec03bbe39dd23d7cbaf268edd60f73d506c7b49a5364bfe3063a1b7994d939780c0edd908d78be556f49)
(br 80
(pk 0 0 0x0)
(br 188
(pk 5 12 0x12f7b8f29e6f6130b18deb629af3d83c3af34b)
(br 202
(pk 4 8 0x22429361390f447dd94b)
(br 176
(pk 9 27 0x643c1a79394bdab06aa95e5783b433562cdf2187188957be2b559645a8b438cc29128707ef8af1a0ec46ec5784afe407657e1828cfc8315e12357e6f115aac66429345fd8abe637d0c48d6ab7c4854ec35b24e4cb672f19bc0c4eaca2257fc516f36f85c624255caac67d97b8d55f8b49eaf6acd36ca6cbbe25eaa319d909f7160763330c8466dff713410969bf8655d3eb54b2786d2e35ab3395427a188a4cb216ad85eec664ec66d5b7cab0e8b13fdc23e6eb41224efde330ebcaac20762808d2d9ef76f319829bd749629bb215388974ced59549e3d13cc7d5f7607994595fe65d8f4bb330caab6ca37c3cbbbf22d0e9ff10cda93b3743c0f1e96c663f30f09cc461d0fa97191a9720f578aacfa447990cadf558ea4f578d871fba4f0b76ec94186d545539370aae79e6eb9e227179a5d0e376f1570539388dc48c85cf67046ed2e166be580c1e2a155e65937506715eb7dd69718eac1665b973dd63127954ce1bd51c8fa314765527b56a41485d901e3e921f6ece29f6e99ce61b6a93d8612fb2edf615850e32b56ac4f4ec652612ca826d44fbb397596c3a0f13cc484540be6057b93a7175925e66718b0b55e257d3c1)
(pk 7 23 0x26909ca47dab6a8d5ab9e82323308fa7ecc6a8d932ae39192160266d8fbdd0e5d73c48277ed9ee335ac7c53f2cc2632fb617b957115f8b55e1472934e8e50473c2c457e792eaf64c66b627b780b5957b953e399db572c0af74b5aa4cde2d99eb9bef71d0c56a550e95ece3d)))))))))
(pk 0 0 0x0)))
(br 124
(br 135
(pk 0 0 0x0)
(br 136
(br 123
(pk 7 28 0x37875854ad20b6cc84676b1bd64fe35e747a05bc83e8716a7cf363c921319cd63467db0d66bf61bc2e4a5117dd723c16594f9e4ce179ce641d523ca124849529f05a78ffb596c93b62482fceeb9889fd6aa6e9e6dc251ab6dcc6d89ef263c36df113999c2a18dd6b0f)
(br 108
(pk 8 23 0x19ac7dbe1b14e67243033b53e8b90dae7c1e137992715becab237ea7dee850e69bc69d91e92da63cdf7b9eed631e35cea7691e886de5aad9fc12511b664331b487e9e7f12aa465b4f8b98f6d654dea72d124e484aba9cfed2ca96d9cf77e96c1e7f0d590cf2d586f75b9c998ea1fb232aee5217c5adb10d2c8be8af2ff95a1a29cb635c8ccd3eef8836760df31c89b68379c8a64fe1eb2a7c70f5b496173a8e7fe1ac8c65ac9388c2c96170e50ffd240f70d2d3e3a87e56b624f17cb2496355)
(pk 9 30 0x8a0e8e2b50e8dc15e6da00d3e1d8cc78682e7179a943a63cdeda92ce24ee835c82c675b1e4e434920b2db690d09f4e73fb690d2c3a1339c7a5b6e9290e25350d894f7a19a7aab4bd4294e6b198779c45b5d6d9a9444e22f86d6a5b6e8b475b46717248aad20b7d9e42e494f4ec840eaad38c78df717a64c44912ecfcfbe06aa895c86b4f6d6131e25189cdb9f66e1ad550c6b73108e219da8d4646ea68c5e443a5ea27ef9bfce21c29eba5864c8724cec79108b8c426b718ddeafb73a772db40fd2469418d69255bb06dc8e52ee614b39ac6b174e82e05d55ce16252c84ae49d6f87f4e0b9f7be0b191b9573ca1c59f09f973921018b8cadc43bdc66429ec923cd3446b779da84cb62d629cb59f4c79fdcada6f0a86e3d0f3060d6b0ebb2d23721b6a1cc799ed124b7c6aeb302ff8885cda3d09894fe15fd)))
(br 123
(pk 0 0 0x0)
(br 162
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 157
(pk 0 0 0x0)
(br 155
(pk 0 0 0x0)
(br 133
(br 113
(pk 6 29 0x9f32b091e96d267e54d37c5261d0a21725b38ed111451adb1c710fabf9656be6f798cdb4c65d)
(br 122
(pk 7 34 0xdd7ba9ac949afc8f5296cff32b3b5aaeec190cd63cd8e770533da4ddc31aeecb21bb919128592569212907adf7cbbcb4519c6e346eddbe9150e7f9adbe43b67b9fd2d1435b7ca0d8ee213fce3b06f769358d310ee1f)
(br 107
(pk 9 31 0xfe636f217282853b4fa6fd09a76210a0f9eefea54f2ec6e2e16cb05dc8feff3586e35143b94a63a907d267f86a28dcd6e20285d3d4a7d37332a37b923c2f4e0b4de3752605119fe9371cfddb691bc074c6776d9c465da42334b0174b7652e97a8cefe4ec6a78ebb18b5d936415f919975b8d2dea42e43bad8175f79a285fed077cc91c979653e9ad694598e8a7fa54b19b59be9d9db2f7a8b4365132a59f488c2ca51d19a286542da5d3f8510c32dd5b58f965b8d2c2e8ae40b6b5dde671319bcb74e06ddbfcf525ee3976a51ddb6f553b719b2bf212d4ce85b6c657a675db8e1c71354e596be8b72a970822e3f994aa7217f0165bdba46dfe8ba854abf0b8eed685d4f5f82a9c7471c161d5d94cfe5a14429944f960e8d0ca17725d9c75dc657f8faf3dff79f)
(pk 9 31 0xe38e3b3fc4d6889fd4a1d1c7058794a71eec71c4c5df8e0a6d3bb7c7f1f8452f04ce3e0c11bbb399e1c7dd171c769bcd8e32b3f2c6738b06c232a5b7c847779e9348d1892dc8c93e3cad4c75d8ce2966d1079170fd85beb72199563cf96ae69c1969facd31e3b42d7d33c8b4f93ef21ace6ddd1b73a772ee2cabd052d4f2774f6bef52d9a667ae8e576ff798344c13d75d1f31ccebba2b620abd9f5dbf916d61af6d765d89b698e75ed413bf0d36d099553bfc3f388ef0e0ef9d5dce98773398edb3a6fb079a6f32d5fa9d860a870ee5383277da656f5b66d72397f0fe7c59599d6a5ff2eece075813ca3b52b94a0efcb330e1cc7bb2558ba195ff2abbafcb49f174f27c672edfce5e6baff008e7c3232e549fda9e5dcee75c7e4f8b9a6f34bc1fec21012d998de9354a4e8abae33aefcddda29b913c28c65bbb9b33ed64f9ad4e5df2aa55fbe269a1de67fcb0df71b27c5de7cd3799fe7d0fd7e176eccdd6591b09869c72164760c6b7219ed88710ccd8667be39ca76df211dcc71b09b061b16d217498374ffa27c1e9e699fcfaf3169ad770b99e1a43379fe717e87ea5369dcdc1f))))
(pk 0 0 0x0)))))))))
(br 135
(pk 0 0 0x0)
(br 138
(br 109
(br 117
(br 166
(pk 8 27 0x2095775bc66b0d6905ce6767d0b8ccaf1d41704a632fe5ba190659ad3d0cc5378e60fc9e0b7255d7e53515d13d4f04b4b24dfbe1a4eb3a6b1e93b7fce647afdd7190f424393991ed15fd35ab63d2d488a0f50b1f863f85cdf0ffb85f3df3a49a6f69450b70f68b614c13e9a3fbe218b1cabc66478f586696f4b02c6917dcd639da33b64ec1782f7618dcab90dff311c9fc2eb1f04a66d8a2e8d7b948d85f048be166f0b7686e629ebdcab94b6c3aa98c7f5c3affd8c41df3190a7b3e2787bd7a15aacfa13609bc620b8d9156e3f299445339a96d0d7b)
(pk 9 27 0x5dc5b98f720d7f2da2d4a825ab6eee6f1ff688624dcdba098e9e2ea9e1b9d35872f51a5f8f57718b3c4f5dc357e71e0bee9e9a5054e71e635aa940b72e60b86e18729e604b6db31cb47f9f06bda124d778a399f1c3d2fa98c48417d494dd773721d1cd38e4948bd67d3ddfe1c9b96cfa1ea2d9d07ac782e85ee1d1a391ee75ae69e5b5fa7b8602c6e932a8a538231b239085fd28255d3d14c7a1bb4ed14a094d7b15d6692d057f18f1fe08c7e56d48b53817735d56e7d3fb3a42c74f5ec63c1b3b2918f4f0e69feec331cf69ea2cb1cb58a4e4176cdb36c7e52569cffe459f1200f90c4b963db17646f1dd904bb2c7e91c5b6fffc44fda5b06e66db6a5df8a31e7502c287f2fa90d8e4269c27bfb4bb2d582b6d1591c2ea72dc1049cd4adb6c80b1b7e17c37770e9bf99e4ebd4738b619753d1fd87ee8a0a12bf2d9bfb66dddcbfda528d9687345d2c34f5779f175ff0da0b599))
(br 157
(pk 8 29 0x2e06f086c5d7512af56eecbae85418dc0aad73c755a80f8b9b6b71b12bae64a2aae52ee7951ef8d9051a84e3d4d5fb236c59d2745abaa765d129457c95a1d2aadd8e1bed05463cc705762da2d668bb0c2f5e83ee60c70a2e634ed7c95ab73f8ca8d05483aa30bb4688d05d961abc5f75d094817c21d2d05ed4cf6f8c9cca6e463c0d63da5077ca45ab705574df536d5183e3f043468a6699c35067d31eb539b7cfe7f94ccf1b9981f410d229ac1f3969148d752199b5b8756abd4128bcb8829aaa4f35a479bd0e1945bf3d)
(pk 8 28 0x10984b563edc36334b6185e09b7a50e7b3953c713218a9308502b1cbbb5fb82ea66914557563dce5a4f64f4b9ac6e336e878b0f663b68dce26c8d94e2853ead8609e67d3d07429d55c8abb6c28b4fb56caa129037550b655ff23d3ed5a2abdca517c43b3b5aa7a21638e51678a2ef8a4e54c7501ff71bb353ebd7c4f12838b6eb7db14f4ba64c2246814353e1d1c8c96e3f4fa13fd772b504d5bdc456a9714111709a1c511a4232725219d5a7f09eea622eac862ca79e9281705d8e1a153dabd6bee0be1116d19215e9c46e876ad3d4fb98c61af36d4ec66359b6aa61a92ca569f4a253578cb68446355720baab5e8aa2aedcec7b1536c38f6e21bee453919a76da63e9a7b8690a764a0de920cf9cd3da3)))
(br 121
(pk 7 35 0x53858cdbe874b52835fc5a1deee6f3d8a745a94fe7d60ccd89f994f2097ca73ab2a1fb746253a0ed9e46a8d58a5de6840d00f0b1d59516abf553de622bb8c50b981baa267c1b8514266ad193ec2e55ab49bdf6f33fd1426a363184773fc9e9daa87fee2dc341ba76ccf1ddee60e0b9e72ffcdfbd399b1152cc1e59288df9c3d)
(br 119
(pk 5 15 0x1545d6edadf1b9c5e6e729c6b569f0ddab4fb7ce624a516d5)
(br 99
(pk 7 32 0x44613e760dfb13e08d3a34234e09acfafc9e24796c3a1263f5f5fa8316b0e2c4f5227ed04189edaa52cd7146b27b4b0e9443770d7dfc0b6b691baad7e1603a68f02eb3362e8d8ff4a1014235b993a213316a2949dc398b547b5f9415d54efad0b5fcd6bb9a66c86f3eabcd2e65b602020eaf55d5b6d31a875dd09fca4f28263c6bf3454b997c75198d55842917588258edd)
(br 114
(pk 7 24 0xd56b4b0e9ba24c785aff356ee5389a2c351431f2ee57ea2e18d63d755fad45d5e21a893ace974fd589f4d5250e66e771fcb1dd1e9fa17790da775298d4ef3056acfe8a5ad5e703731e3d156ea9daa094ee1eb56dd458583d390fd4eb72ccf2251dc263a8bd6611b01635543fb9d86bf35b942ef73d8942d7709b0962873329)
(br 123
(pk 6 18 0x3516e753ea8254a1cc8b41aaa2cc5798552c995b9bca2f382632c48b22ea85c9585d61b)
(br 88
(pk 7 34 0xbe822d495058175ebd38bf4d5f75389586613bb6203191503213f2d379af55d6c21772a7128b76d1698c062a6eb50f830217a72d31ebf5aac8d6867b4381634df8a6aeeb344beba907aa2090f10f941e914b9621b)
(br 104
(br 153
(pk 5 21 0xd0b0f39ad45a0dccfe8523828b6463ab6dee850e591ad627e8986d15ce6f29)
(br 161
(pk 6 33 0x4c46a5df2ea3b7c493e72c88bf44aeca5cca1d86a6bdc49eae9295ccdf2d0da08a3df7bb0d0eeca94e682764b5ce1b4f649b2c26fac5d6db5a9acde63)
(pk 9 46 0x6d1a5fcdea535b2a59946dd86431172aeafd098cce76fa8c7aa70d9be4a0bb9d1db25ea5b099fdca6f0d0add365043fb9c434f6e99e257ebd4266445ca1b2d7988b2d09367dd850e28f7d62b5088c5f286ba246ceb69a63d5569dee2d13fd54b9909f80cea8b355a52e16fd61a9a71ea51233362d7bb2aa373c06aa3a96e5f1b8ccbdc9ea32524dc4deaf6f9743f1e83b2c8ed2c31ebf02cabe27f302f70f1a44fa7305f578f5f6f302a1816fa33e2ce6f703dd5a5116558f29caa2e2aac42a993889f90f74553376a02ce2a73996e5f798285c0627e64376b5a88894b137c10b11b850e130da10f8eaa15783d4a122539a9cb20957ef86774d5b5288af733794444b6e53fc4b0436132c475d62ab183ddb3dc7f7d992a3f702f7c7d1d4c9bd4e28d6273da28ccac812abad7a59be59431c47517cd9148cdc12df0a28fdc6484c7998c79fdfe0f4594f1dd5064b68554df1ff6e104212fe1997d2c7503b2475a90f7c147b93bd5426f03b53923b3a3f9b964ba2cc9a5ad5ca3d18f7f956083aeb1d50b411d5851d8ddac263dcff46374b9e445caa7050df6bf79c05d1963ba058715)))
(pk 7 27 0x359dd545f1b81beb879dde36903b55169cd2c2546e71e91e640a22a7723c252d46710fce63d5790c1e1beb3d86f6a679f46b09ad52c25464a075e7153d84ca2127f0da8f7c558705e5c19558a528b)))))))))
(br 136
(br 119
(br 117
(pk 8 26 0x690cd55d77f499979832ca27666948f0cb3cf1e3e4b5512eb611c82526645bb31ca120b087e3aa74f76b8a7bee99e9a125b01a4cf69d874852c75289f5ba676021f99bbf1cb1f6307ede0f7160915ac3a6a16629576c07eda486e8a0b358c9654e7b1eef655dbe358ee90d46416c2df53d34d242a793064e5b5ac3328bf8be496db62aa3f816f6499d833ee2d31b6c3f1aecc0feb8f4211cbd8b455155cb5b23274ab9f60619eb99cc61acc8b5953387e2f9a85bb61aa4c52d874de13860c9ed3b24c57b9ac45c3690f4037b33c929d99866aa0cc99ac25be67924ba553eed276d2fe359ff74930189fe021f9a4ea426730c6b0f634f)
(br 90
(pk 6 26 0x6b1ad3edf0925fdf6c92127b52bec163267cb10d78478aaca4bfc4eb333dcd63d6128c537dfc5cdfdd25cdd046edd48ee08cf562bc7b3b0c63dda11bb)
(pk 9 32 0x1ce3d278b9b62ecf3db17125ec260ba7ef984030596527b09e45cdc37ba9b6aa23d9e3973df27f0f47f35b38f63db5954ce0bd3bcc24b327d747199e4fbedb8c71b5f3da1d96682a52edb812a3d3f9980b9b9c96565e133f92687bbe5066667bfe675f222b71f8646bd71ad3e12a0c6e7b3f945b8ce987e5987a555d9656e2f05c399fe7710d5166b41f89be863d93e766c5d738fac50eb7d84f6e8f87cb71975afadcad6935afcaea558a4f5ea769624a1389f619d279d2e61553915492bd421691557486664433e199d9cf6c555d9ecb66b24b099c6db8bca181242db1ca496c5cd2cebd04bfaedf6e735b1e3ae64742610e9318f7dc42d2734fee985d7104cbccf2ced98aacf2d8cec633a920cb8168f0b43d1f8e77b9d82e973520b0974172ddfd9f7c9731b7c486f8b8f65a7c1d1ec6be74b691e84ee8d7b620efb98d67f3192f5e9e07b04f2734ed3e841f8992587ab0254aeb90c934852f7d86454f33c2add0e9bd76457b07554ce0aa63c276616dd6f99cdfb65b25849ecd35da49abf309c9824c5823521816e61266ca296c24f0fca55efc9ace21a59d5fee7f110f59a97218c9f4e7b6bb75c1eeeed)))
(br 109
(br 184
(pk 7 20 0x73cde821d2d9ac921a72725f13f53a0b231d4869f3196cd67ddb36ce454a7e51af08360d8d4fb0875be0d5b155d7176541aab80dca6182a4168d43949fc935e3d563488c794a7d0e9307b84bd1a4336ca5541a36120d7b36f541b07b5e93ab)
(br 179
(pk 7 23 0x92711b55daae78499d6f22927cd277672824f851906749b9cebb37b62227ba1daa92d7d7cb2a67b448682f3351aa9e12fe5d5aa1287193f9cbcdac1c7558c5f6ca93112943a7c71e705db0dcc64929417390488a8879f3df0ccf799fdff1b93db6aa5d8373eca9c888d65c550d94f1709aa6f68afd4e7b738f6d63d)
(pk 9 31 0xa66cd7bfa4d4fce795294fa5b32deacdf1eb8975166b53b798296d86f631fb83625ca7bb9c8f096cd24496ac97a4c14135ed4e9772b9e129e60c3d8a13dfc036ac7a0a5da482ed59fdf1d8f53a29be22c05cf31e5929b7356a66ad57124be0bb91e9f2b0d067d1fc6f2cad9a94cf6742474c83d24b586cdd9fc24e4146468690e97e24b6454949dd82b0d046cde7939728cb09adef0e739ab6f689ad0e4972aa8aa283f76cf9c9271125eedd5798fdf6ac344ba1c3ac2a70ddf73cde5d60c64f26b73e75267d9f1fc24376c358eb5be0ed39ecd61233d9060f767ce6b40e8f677ab43a7c924f219863514e5ca6e0267cf61d60f7c6ef365437e7fdc6ee2793793e8a82794ed97b5f5d4259d1b95435e667f399d0935bccc9f7379bf2e7bd7b4524717f27c97127b2a9be4c3d351bfcea72d9bcd6e501d9fe7359cb0a1fdd264f33c35e67f0f6d45b2ae2a5386a32725b6497473a5766f14fa5fc3a0f4038af645c20d524c6a73f96e0ef83d6bd5)))
(br 123
(pk 2 1 0xd55)
(br 104
(pk 9 42 0x5293b30b6934cc7bcd04e6cd0b82835fc2fb1827448b84b66196974f9f4e3b627edf2c80ca0c6c8a4aaf738885306ecb51337c7a30bf43f4b476a0c2e035505ffe490f5cf72a94e2af3988b582a02b176cd6e796ce6350417604be7ac06a538abc443dba9b6bb4307801f3ce60b116cabe5ca2538ad54eaf3583d085cdc22dbdd258d6aa3a124a7931ad229c7a61a7113ff1b0dcf4594e265c6e60a1b037260f78caac9354e424eb2516c319e902ed8a7932d2a8d26efe248a4901bec703be9f52a3bf70e7b98dcaacd9124ea3b617b965a4c83455ffb4c7f1e849931e3cbcd964955a2c1ea55d82be2ecb404b8d866f8cc141e8b364b8d251dc50cbf81b274e38c36d2f77b06ad8c353e96b126db25efc9743d7a86b7c86154233e9cd33c53b5d5ee4e8e6fe8ec65f645d26b2acb1ac923baa154546edf68a5abc1e1eaec45551b001c99be5a27e74c4816640ec269ad8a49c460996e53193a1d07964aa39b4a161bdcba52a9c71bc68ed160f7b8996c8affbc68b4ec14778ebc080ae6f4d24a738ed873e2892c9743d61bdc0649611b064e609be62a3b692743a5b7b8e249ffbd892d7aa5d9129d14067b09689acdf825dbfc3ed)
(pk 8 39 0x9dd52ad28174e03dbe051b75cd6bf3142f4b1b8944a9492bf539ad3ad2aa0a76fcaea4bfb611cde9975ee6f180da914c9a46cfbf74f2fdee8b76371ddb08ca9cdfd732387ea86e13fdd579c34fc2fd2c33796c3a036153b23aebaa0f0daed97b9df924895c55f3e679161c8b6e0bc37eaa783d0e495799ed6248eb4f73fb948cee8eb850794a1cd6263d82adaa950e5b7f4c4a71e0382019b98f07b0b7434c3e3336c7dca7c71adcb846e0d970786efc63ec36a4fc2ab5b75bede45522283dcb6a7b358dd843f52b74e78da5cde872931fd60d8946e97499f57a1798f66b12ad4ba52e71e86a6f35bf9ee00fa15ec5825687e73199f1af55e67f21b7d5e494b9f43d07b74376c17693219b2974927a9cabbae0b579acf20f6dcfc52215)))))
(br 133
(br 122
(br 114
(pk 8 23 0x6fb96d7baee6b4b975f9fedd31a5c167f9fbbe69bcd8696532183ee473b4876ba30dcff2536ec46fa10aca85f9ac6a55b94ba8ada96137596ee6a61e518bc4258b2a3312a761f8745af3539fc26c949a29fe6b0d7125cb128b6d754990d145d33a9338ddb175974ff66bf94e62d7ca3c35dedccf09bcc14661b52e90164abede1cff5d4b10dbd6532ea9e1c1658b89a6f3162623faea69a5d653687c713314ddfdc7f3fd17f4372571c71cddda935dcd677)
(br 107
(pk 2 1 0xdf2371)
(br 119
(pk 8 32 0x64771b0d451b7dc7dfbb58fbf778a59fda5e323cf7429d83b4a51037eea54b78f7c3bddc66a745976ff457b2ec776690888cababad2e7922c13982f2336834b7daf6f519b3a8a9d8a4eee387f37c68d84d14e60be50e4db71f694616a51fdc7db397288a950944b779374f2d30fa7b7a43a1b2dcca28bfc66293debc68c8fe2f3afcccf20b69dc26bba2a5ac47f38e32cd116e9e5d643413199ec34b5d975e6bbb69ac1abb38ef726218ca1361a5a4c35751699d4ebb9cdd60b456dac96e7b0d5ddd632710bc3e0845fea6e4bb943f5d964770f)
(pk 9 45 0x754bbf55e33db28c3ea0e1c26291a0dae6e3dbbacfddf6760b5f33d8638ef12e9bffa21ba8e3d78caf54ec11a2f6ca31d019e4fd373f5055e0b16b1f7aa761df18fd1f8d1e5fa71d49b4364cfd38e64426643f9a584c4597466e7c3c55881ab17f8db1776c3b5f4b53965529ac267fbd7747ed199fb8e0f84d14baa7359feaf10993e98cc97da53eb8a43ffe99b57a5e96d4ed261345539acfa63351374a6b20ca0b6da30cbd68a532c83e6b5a9fe1a448625e8c26590d38efa5b9c70f0ca1bca194dba31b5d8963ada3dcea6d52556f53183f468abba9cbf39e1af68a635dcb5920daee6b7f90fa4590b3987507dc72fcc8da111c6594b62d2ab3fbcce3fbd1bd4ff3584d152c3516c8cc659db2f676168683ebba28377e4c39fb9ad766307ccc413ce1a7606fb834234469378dea21cba584de68a6b45ed9468f0876e0d94fba9cd68b29a9444f22f3183e61bdc35e67f6fa9cd23f5dcf39fa1671fc197f58e683e9bddc76945a9769e54e4328df41efd0d82b9434d677))))
(br 107
(br 108
(pk 6 26 0xe3b8be3bcccf3d33e9b62971939a0b5f7aa76936fb3486b5358f563b6b35be32833e6f9dda514b27b)
(br 114
(pk 9 28 0xa529526731ce59fe4e92dc40b6995ad11085459d8151e52e54d6f1a2c7fbb24d288de16d28124fdded392110bf86a78fe12ff06b4c4f1cc9f26308d7f9b207fc66f5de9c53b633ebb83e675d3694eda4e9c44afc849f3fccac269b194fe629c5342ffb08cad8feafd776d339fb7626168de8f7c0f02fab8e0aaf7e2f5f18c42df4531b69c7a745b3c4994ea444b4ba4ebc6bb30b7aee71d9d2ee71c5c1b3ef32fdad46773fbfb924192fdf3d33e98fee24eb24d6b44ba69875770b827763ff9b5f4ec9f0a556d45359c7331bc1e17058e2ff1cc9e0f75c36729638bf9ad8faee2d14c17bba8dbcbb38ee539b060f33b75ff3e378527c69d73bbac38e7f67220e93e1ffd0ff3e134bbadfa5ddf17671dfe73216f9bcce3bbfe972cc45d6a0f4fc2eea7710b9983db8c85ea1feeea35f93ce397542fd60c1f3e0254ad299759f27d26baee57139da3f6833b816a30b9ad2752c260a9f2eef8bfda0f2cce63bbf5f1c148774107d65db3a92ec0fa94d6173fa997e3a3285376ceb690b9976149f632ec3c2d4f9dca0fad2fb1f7)
(pk 8 37 0x19de61d3f84c71227f8ca2956ed260a7e9ac8e2a4f7d8bd4df1a3e9fe83c846eb509e111d5f94a5a4c7f8b73c2758c7b92f446930ee74234a9e27ef812eef652cb65fb431d2aa7ed98744f7f9d9bedba466a78536f989e2fd8f6b59f1295ddc71ac820a97b4e38b8ceadb8f77f55920d80a2364b719ef7e51bd985ace6529946f63690923c6b8bda45cb49a760a9340dbf93c97b5d564e864d04aa768b73d7ef37f946a519fa8eb889fcff2cd2bf5b8deecd5d49d37fccdf17359c77ab907f4f5f9ef7c14e3bd47b32b5a0ff4ace6b458d1771741f1d670ab3ad4ec34aababd415e7af80bdfa7c84076bdcbff8e2afba31c16e32d9b2fc8b4e38d784da1463f36c57a1aa33bdd8150a2cf8cecf0121d2749ed2c27f9f23ce3b44cf34c6eff82cb2511b4e35f9fe5)))
(br 113
(pk 7 27 0x13c179cbc829ad617ea28a6e45a994f79cf97ecf319fd088574795110899bcff1ea34ff27bf4741ad67d6999fb0e2eed0c49ebb974d6828f13785597769269774505f536bf9fe133599f04db9f824ddb0e1f8cdb335a598dd7c8c9099ee3861993f98cb61333e086b0b3f31ca4ffe5)
(br 110
(pk 8 29 0x6fb9c3b6cb2c1b1f5d67c2f042f1dcfa59945baa32980d84122d962e3964a696df20898c8ee00e0a7a9c337735836f669191d00f83b4643a127b28a5b74d77fee2fd4f04f6d29345b01190780ccf1dc7b7271cfadd0b348c94d83079e4b361bb01713ce3c38e3ac8868ce3f3f0dc134a8836429751f3c2f3db386f9a7b8d1128d8e5f20d9eca6c26784d0a29ac353b6688a4d76a7bd)
(br 102
(br 108
(pk 6 25 0xfd328be188c68f696ca37f0919a5fb9bc72d310f98e44c317f86946d6222c47b359df09842984162862659a41972196ece0f)
(br 103
(pk 6 26 0x10cc8b583069967cfe6b31aee7fbfec2a30bc9f58886793fcfec2a352a0cc4412c4c6ddfa5dc29061c2e37b1c6e67)
(br 182
(pk 7 34 0xd65f8ea0b03c481f26867a846ce817ee64b3011cf94e10405b21dc1e5a2182d8c79a0c5279b70a4efff0fcc47d36c56e7d2b59aa0dff2cc3f823fdc9487c999e333d77d8fa835ba2cdef37bbacba0dca9fce5b443c2dd31988c71313df50514ca4ffe8162e0efbb0e3fc75590fddd0d45329b8725aa66106bcb38e7a985)
(br 187
(pk 8 28 0xbb4f8f36e7fabcdad6f309af46e0a437a99e8730acc1e13f69ddd637d62fefd27c3fcfdd977b49fbb99ec30993ece6e850a4453ceec70164f9f7d1b4cec18de7cff3e84dd659b623bbf6090f1452638653ba0a109fbb7f358d0863b83c14651b99eebda4282647f1fc6449abbbd9854bd47b7f8b46358fb97aeb59441cea4cba2d0f3de592f0de66c628b1131626b1a35b3c5da7b0cfe7f86a2b922b7de73b31)
(pk 9 25 0xc077769c8ca58b9e96117f0d9f7ebacfa33c38b17f8b105ece6d4b27baeebbbafcbb3b9f4341ea436a79b2e55f84c773fdbe32becb1bb162e4fafd330509f3e2f9a6c7c161761984b314dbade2f82f68ce442ff5849d65222e43472ff08b94ff364245f7582eee1fe7c777fce256a1d84d8617506666e8563897b7cce8e68c729e6b0588ed1c99bf41fbe869fe797582aeeb21cd183ade395f9ddcf19d49fc0bbb89e6627e8cca7f8682bd83bb1d8577050d3d9f41e795fa116f766437bffb57ebd5792f60cf2114fb0bfe330ba5b9ec8c26ce6fec4b118367bb8c8ceff218239f04e20eb23167f69e96699eb463d94584d30e92f4b7da83df20f98669f0cccbcd5ea334c5adf4b790770c9f20b75d67b34dac17770dfba31f596036eeb4f8ced13cff6f9e546c2323ccf99d2dd6a4fb0fd08858416df5f93e3a698d7e6af168d8a7ed02cea36cfe18783f3cac4634f93f766b1996f86f31cd576e4f195ca7fda0b7224d07962796a02260d6f776826cbcdf91998d77098cea7a93c97e5dfd98dbb3eeb065adb5ff3cb94b8dbe5384651ed622d2ee843d8eafc868cee3f8d31)))))
(br 109
(pk 8 37 0x347e1f6b7d7bc7148c6dbb0eabdd751a1da4868aa45deabd2e815761f752afc87327bbfce21f18c4181f3a8855aa307ad347d8673cfdd6cd03eeb4f2095456e8885190edb71dd7b424ff2ef7c73a708333a665d9c7bb8c7e5693cfb8e6851465480fb48cb3a710769ce65304457761a2b75cb7a4590d466b2c8bdba4c63bfa9ad984afcc61f529834f2ec2d84eb8837643a7d25e38e1752f985da0ed71c853c7307776930660dff3f1c73267ef205d4bad29577ba30bf98371dfe5d9fea23caeef41796616b37dc4094f35b48b4c671dd73fd9195ac26fb8b755e7da7459f28ca31d7b1fd835db49ec68cf31)
(br 177
(br 170
(pk 3 2 0x25dcf9fbb)
(br 118
(pk 8 25 0x162f6e4debf0bb06a0e8c63a8f74f2368b17b1c74612315f9e6090e38ed24d25e7b506c1b484fac57ced60c2f4385c3172e909fb9dd09366328c4457e127107b070438ee88be9e46eb95f85d83fd4f2082ec760d5ec2fd5f93e627979849a67b2d99a581ea6ff74b29bc71bae678a45d833ebfe72d9ed18888b659b662269e927f3f7eb8e0ba7d93ccd8e7d7e94d0e5b3dbfa836e9a6d2790b83c6b17f72f48d46f3113c9c7079c42f05fe1a0badd1629e5b9f16fbe8ec666325fd9099c760c4f37bf28b1c63bb0c72b89cf74e396d9faf9da826785d493ef6793e88ddc72df090e84c357732bd)
(br 182
(pk 6 20 0xf3119ee2a59d438ccfa170d23ca6066e3f3c2e7163871cc53d04675fe5d48ca31e5b3f18e34a57d9f20bd8c8a6f5fa59)
(br 101
(pk 7 28 0x65189e583289572dabc165941ef8f8552373c6518e167fa95d7459a659423770e985770bc9e770cba405cfb9050e3eda94ff5dc143af61c7da1e4f8bb94db823253523931c641653fd14de87f28b6ac4c797)
(br 95
(pk 5 18 0x19fb638dd54187ebd7fdd707868745f0685b957764760d5e97)
(br 100
(pk 6 19 0x4faea7918abc26b171dfa172d8e4caffabc260f729e59fbd5655d2e082310b3fbd162715b84f086377)
(pk 9 34 0x616d92f28bcdb10913c64994445f05b969619f163fa0a0f578f636eebb42f82d84ebaca1fec5eab613eb520f68f1ed730c72458e91eab58f98b17b3d5631233e59078b14fb91fcc7fd33dc70ba2ca58cf8cd0e163b5a3e6df371cb6df0e8ca0ed19ddca13dd6e57ea2cf6a52d8cafe0f34c9f1d61b4bfc275923b8b4de38c154a7fb1d4cf2393d8b853db9f838ec23f588feff17c447f0f36e7ee51fd3cebdb2cc2f053c9d68e7f65cfda0c4f044cae4f25192f615fb4abc6cc659f611cb8e5967e2f984e6bc2e1cb8e7727e2f69b42ea545bf4fe3bf99facfc4bcca84da71d6c23dc71213e654f092d998af723a28dcbc824751b96549e71cf65b6dbfb0617388ca537fac60a58fd3085b631a9a24979c72cc772ae5b58b3af3825338a1cf2266d8c4c710cb8d18e0535c75d10a7b7d2c3f639c41e82a46229f64e98c71c61d3183d046505b66a53d8b14f047b46198d927b524f02dbaa971db375a31f3f1118eff3ccf82eb06b1099ed0b7c6619350ed91d419e4e9fe85eee1046279422c6dd950fdca5105c2032085bf55e2fb3f0e3a08eeb1099cf6c329985273057ea167eba411734c1e53bd)))))))
(pk 3 3 0xca32390b61))))))))
(pk 0 0 0x0)))))))))
(br 124
(br 155
(br 136
(br 105
(br 90
(pk 9 27 0x1ac55d6134b0fc5a298933dea8bb70b77c85b8cbd312ca877f0547f21cc7ae0aefe48d70440ec460f62fa091ae2ed8c6ebeac7d6aca64410b18b5fc2675d14494e76528893a40f9812fa14d894d24295e4d7ab17bab7f4145b6235e4908537f24af566446b5358b57ff11027f1115c506675a04454c853b1883e4535bede7d4306fec6a69c983d88819d863af8565ebd30a6c67df4423f9584889ff6b324ddafafc3fb79e8438935e48cffb2dc26eb7a965df2124fb9831558903b09a67bb24304e235f222ca93a319595c1d5f41b87d7a42eb28da841a832d5c875c9145e453d5bb21d4927364d2928f84c9b218d99504899381469a152a1cfe4e84bc1ffb23c5a4207c2a42f321faafcf3873e974152193b0625119923934d7afd21a1cba8aa542d138124d5fa7c65ee0ad634d14864bdea5d60cfed5ad77c436fad62cdc62607e5c276f8ad0ef760d2e570f19725ef88b4ba07d2ad2e4097b14d34397f11bdc260ab268ab061ba4cec6b4d8d)
(br 110
(pk 8 30 0x28ab66da5e53efd38a2309a680b65b33cc6a8aa8083f7a6eb1f547c55cea2ae0a837c8d2a607683b286cba5cca2d634ecb831a5ae7c946398f2a619b1b208fcd91d45373c8c4866d69f239a8f8a383631ccaba1144e7950c1a8cf5a96a56975978e1d27e1bd956953459f57c938a6d94fa1b8449a1da09f4d91e057539b2aa627ec2be5c83504f2eb0aefbb635a7dbe6f3653d5d414b7c2f533bac37d7)
(pk 9 33 0xf274c6e9f219abf42a1dee51f413640adec1991a96d8660ad6054e99d0e9e466b72a4ad2bc60764e9a469f26ca55bedc80fbfa5a55955b566918adee6c8141da3c14e59ae95e323f660dec61456f1a4ab5674db335f5c052a997ede1c90cefc0a9b07edb23ca4e592378ebe46664091e9d94b95c224bc893e35349da6c0a4e2c99cae39b5593b465b9c82b064354fc9e8d3237d2dd5526529da17643960b5af96fb6ce53b15caa3a2984e941e46f4cd928f944e29f2eb154556b292118a4cdfd714e09b2b9c2612b9f46a2967d2323655857ebe428a7a4cab999527548dd9348eaae144c959b58d6e6204d58e9096f5a66ca5fadf2886ab37a4d95d29db629562d534f22724d27fe122281d821798b91893232b05624ae6f0ae274480ed24c8cd464e47cf1d3e44fcd2abd18124f2c198937a5f5879cea5a2df6274bfb81a1516d567bf643d5eece56c96ad2c6edf1d04f2e5982b7d15d6792489853d2fe0df48923b3d0106a2bd339e5247d22876e56125d4dfa278260219e293a1d6024307dbed014763c0af978d46c242c0bfe13f3ab91b)))
(br 123
(pk 8 31 0x1ce338327d6f21271ab0988273160471ff863be3d0917a3d6c46d3e0becfb635ecc0ab3d3290924a8ccdbf53f7a14df1a17a58e25982cfedb0c97ca21f84e0b82427936ef5fa4b53144fea40a2435493f57a34bd9f5519a7f550f4e60f07b7e1a2aefe88adca9893a6b0329672aeeb91e33debf4526e0b6ccfa53611ac3d3e339af6c671ac7e4e09d20db67f5e91ecf141819a8ffa26d89a58691089047a69bd399e42f7fedc0d4b0a274327c372225edcb911879e5f1c1bc260d812f6093eaa0dffc96fa1b3d)
(br 111
(pk 8 27 0x3ec1ea10b5a90dad8fa1c5ad21247df8e29237c9893e6e793b5306e5a8c4ed4d541e9a9af99d4682fa08b3956dc358f4dc632fef5023e20f618ac3f2cae794c6a32ff888cd432cabaadfd46e3d4fb445e339f4f7590d44c241f4659c89ce1e931bcd626720621846410b14db90734d7cdd2cfb55204c405d17d83d1b91efb960b07856257a870c45696810df2c4cfb51b0c3d20456236e7db3c314384e09052fdcae01f15ef4c0bd48f0bcd37383d161e8b4563526c556bbf79bfea3248d)
(br 108
(pk 8 30 0x17e96d9829e5be131b2595c972b519571fc54b7433ec8615417382fe8167cdf3f99e2220c3b34cf618bd128120958d87aa38a09bd4817d1be26d9877e24143a2bf53e1fb7c1ea1b9c15ac21dfdc9c4f2aa21a7aeb1d72715ff27a7dc33fb9cd92aa48cd25c7ee5f6554fafc150e699029d87afd37eddce0cb9c1f3983c2856f4fa0522092b8d2f4c9d2a6a76a31586b344fc6d3ec305738c448ea824324d2471224fecaca8547f7d06ce7fe32e532ab26b67)
(br 90
(pk 7 34 0x393f94502e7378afd68b16829767a527d3c868cd30c68cc1b0a63fafa58dc20d91c5f60ca4f314de7d9f22df8361b2e41ba9052e4084cfebafd9077dfa75db87a2986bad6f7a41bb0e7c51b430ae4449ff8c5ca3215)
(br 175
(pk 6 19 0x379f5d15cd6e67a731883615bee75d9542a4f40a3659a2d76e733de64f7ddbe2b80cd66a15bef94e722bd3f8563d)
(pk 9 27 0x454b9bc930e8b0f422563708b4c5b959243e07dcb34a3eb3ad0c15ce38dd886348107f12f773ef886f749a48e44090db9bfee973def43576668528c89d6935374c5034e27912e7bf0817f6f37c090fd8126c3d4bb362924ac74c0a7224e7bd37dbc436a55db327e0f40dc376044bcaed9a978a6f3f8682b62e7eb90e2b1d6704922b583fa675a7e973f8ac57379e5f645bd1c5f4c67b519a2c26350f417448a2f20be8fe4919c7bf58adf68772031c608e50c826a97058a6f1c6f449b773cf475867bd6b3ad27dd46cd1985e311b814eb3c8941359c8b4f7bb2c8a335c261733dc38d0e82336319dad4684bd2834bb0aeac31f95a5d6c5ea735daae04d2a1c85248775849b9045b99af61df1cab97813778d7561819c3896719fae1a98903f67d99ca6591684aedd70d95c52f52e222b51b342f1b8cc623a7d2f44597bb10910bcbd3ee69cb2f5b9cc68e6533e888dc621a160da186a0905b94e4ad05e36977b8230cdc4ce1aae8e4de283feb07e37311cbecf44567213784adc1b7a877ba5d85831922da82c2f219cce462eb8b9f3ddbe133f8dc491a33c50bcfa24a04163515dfbff)))))))
(pk 0 0 0x0))
(br 162
(br 149
(pk 0 0 0x0)
(br 153
(pk 0 0 0x0)
(br 182
(pk 0 0 0x0)
(br 160
(pk 0 0 0x0)
(br 188
(pk 0 0 0x0)
(br 164
(pk 0 0 0x0)
(br 152
(pk 0 0 0x0)
(br 158
(pk 0 0 0x0)
(br 136
(br 161
(br 168
(pk 7 20 0x5d84ebbd49ce06424fdda09c59cc7cebb029b92f7abbd0e6473d6d3bd0cbb2515a874fbbd9187e9eb8941894037914ddbbe5c6c631e5ce251bdb104e2253c8d8034fb3a96daddb58fb6539b2bd9017b2152ab6aef1d6edb39b2a4eaeffe2ab21290abb2167b80c6e310ab942e9f7787851bb6b)
(br 170
(pk 5 19 0x6ede5e85de156317a98c811987a82ec94dce0aff8d40677cb)
(br 166
(pk 6 21 0x6765c8dbc92f110d1a819d95305d55b1f398e53e406b219fb2510963eef398694e1c53cad28a7d77fdcec193adb29)
(br 184
(pk 7 20 0xec34db2ec25c8fcd558c504979d9f9e78e06aab6701ded1b6ffb386fb7442ced5581d9e5866cb442698c4aff9e776314133e54b55897edf894aa6b66db7284d5de398dcf1c242ea3e8709d9743c369779b6b0d7a343d4136ddb44f215b3be3e3191c8b1741727903)
(br 202
(pk 7 24 0x20b8894764bd8696f5371e8a2d0e055cb4ebe243798140b4733ed27cc44b0579a2c622ac40bd4cf6be8725fb4da6ab8c0d8ab36cbec92d4725e334f8d5a29dbcca3ed5db7c91905a3b33680ada96e7459746a9f129d2ab619f92b931b4e3a27f1e90e7f1ab2f535af9b2f57906f48cb41bdb02ac4eed13e3)
(pk 9 31 0x52acc6a4fc7eb3d7c5c9cc9d5bb68e674c06f19a86af24faa9866212f285a73b69705a039e829654729b953e317baddb43c964b174bdd99794ada16092db68217728d41a145405934f99e9d99d79ddbe2ecb0c5a312ee5cf22b417b9fd9c054ee599e314b99c4ec3bb25d7c49dbfbdc5649f9997ef92ffe52c1ef0b54af72e8bb2cfe3ff649d33da2206eca5c3fc8bb87051c6f88b5d97b8adb230e59a3271d94705091c4b6bd4565a229f274813cd9e4ff5dff05891965afb0dbfce0b829542a7133cd96199cf57f4118adca61a4b936fb2f24f452e8ec0ac3f37c59d738ad5587034af196fe6c343bdc5652a7e5824a7e2944ed1c09c66892327b11be265ee72d2ecfedf15bdd97a0b9e3b1c79405a51c0bf8adeef37fd1dbc7de1d32d7783b0282f6c78c4b65d93313b2d6cc0ec71aec0916fa836fe076ec99b4477fa80c2af1add021deff4ace52e19b24ec6b9ca39a3ea1ae561f98c3a5f88adef4d04bb23165e8ed863d695b23fae3675ce877a46076529e77609dae77651da7417971636cb28efe3d))))))
(br 167
(pk 7 29 0x7428126ad5469bc156d14929e5fa9f2e8dc1b2f470d4b64d0e4b7f25fbaea826b1553d9a270a9e4ba83477ba1cfe73358de9ea35d46e3572b6d3e2d226afacf73101f122e6337db26719d0212b2a67bdd86f31a975e3439ac3a8b16bac249e973d)
(br 173
(pk 8 30 0xe431f5b7d7a5529a39f426fd050b87a15302ffbc66c94889839739a38159cbd1a55bb728e98a3d289954f14f5462d0f4c7118c4079951752c6b91654c374a2aba9194ac6076ff8973d0dbac2a1333954e7b2c18949eb5881730e94f784a5d34dcaf54f024621e52130d33eac4bbb2ed9dca5518e1813ef446188f5b5ca51339644a55279cf6c2c954a43d0abb351e2db1896cefe56d4f49e6707bab2ee8e173df0d0f04db2b)
(pk 9 32 0xa3b56ff9b20d3423d3133b0dd6df176a38f5ab75b4586de9f7796d0e799a29f72b6d0f2cd589b0c5b9e94c5bdf1a99d026f8868ec32d885b2595ff098d12c7a7255338d41e819b25b4fbbd766be3429ba09c3f566ac629ebaff10a8940f96bb1109f94f8aa976cedf43a7ddea3a789667c983e9bb75ab13cb3582add13089cb06a335cf82bbe045eaa316bcf2f03b7c7358d9709c968e034546e7a625a3f8c0b7521edc12cb3d1932944c6bb2979d92f0cc3054204eb2db258189576b74fc9b942a3351a5c47a17eaa9be2d78d2e877e54612726b21671e6a50dc2896584d0268b1a08c4a436cec7db166b75e6fd5d52ec3128f396e4e6b708f8cc8c3d04aa61909b8e949ca52107eac82273501e6725f574a42d7da2353135f68f292c62592743af35bb7d076c7a2ee5827be0798826aa0f60b0dbc4204eee5b7fac410a506367307b953f6815667a763d1684af5d649a872ed3c6fec8dea38744cd3053654d77a586fb8d59a21d079acd361b95ab5bed356ce2dd0a3cd5b6435171ea5a7d3d1ad75de35b7c68d7e6132b))))
(pk 0 0 0x0))))))))))
(br 135
(br 129
(br 160
(pk 8 23 0x39ca6996705beb75c97080c6b89744129a94e59679653bed9d6c25a255dd72882dfac27d2fa5c35bb16ecfba00e599c2efd721a879babd43816093625270534be7f8958df10d4742f89649ff9d2eb7099f432571dd3c9f27c9628138213cbbf4b79f7d9056fd64fcb22990b9f44bcd8070165f380e9b520f8a769bbf66472f9e4257d2183c5392a58bea37d84d6f84c3fae6d2ec7)
(br 163
(pk 8 27 0xe6c5ea293829d6bd6fa5b9d4ece367e449cc6745bdd6ee4bb322cde4598784e8642fd614bb745999ce6e5c55e099d09c6d7a8b217bb9b38a5d156c5b2238ae584e6ce6d2e8b7bb791686ec01a5adaed154e732128bfe232633f5c273f82b7d2ce52edd0187a904e36e70d8beec8b52add7223734764f2152ffb9ece0b3cbf41ec273f290deee6d2ec75a888d4193d4eff93ace32191d5ab9425fac2eb35)
(pk 9 27 0x1af97fee08d3b7d87ef36d822b9fc2e52850b7752e39b1b037772f144f9aa789e4fe74b30bdf68bb507587639d6bf205152e4a26d9c673c7f63b85effb748bbd7b9fc6767c4e179c25458a49354608cd7f15a9067cce96cd59a0db383e2d9b82e673593eb74e31d47b4f7fb0952f2620d3bfc6b8d53c0a2b926bdc11af5f103b7cfe8b43a9cd6930bb6976e49f7f90e4a6393f9b1eee6e29ca2cc701966da4f1299cdb0574820f06c147cbe6f35fb582cec20ddd84194e7cb3018ce49aa728a282bec2ec19baea0be2c2711235a8a73ef1a94c66d4f457fdd707b90ba24cf364d691e6b8233fc268e3538a767633596df6160daec642f7a46f893a05d38230fce2227a462e49ad83d84b42d017836b3fcd81637dd86dff75df622e6c1ea46b093dc2c3a04b3df25b02c2543f2b504e42ec20f38ee805f8bcc0edc9adf2e9f149a0b7d945462fb3b6b1c1f8458e5d8d83c3a12b5389a8a4672d09358a56cbd0dcf9446ae6cc7616e9c4979e5914964a51fba2c9f12932587ca4812ea1)))
(br 149
(br 160
(pk 7 25 0x6edb136a48f6e99c338cb0486e6e9d76638d65adc770df14b5fa4099e13bf9cdbad381674e7f583e58cb74c72cc6e72f564adcfad5aec6a276d871b705ae2ea08902ae4a732db6e9afbebad2e9d8b4ce7370e5bbfa282b2cc77eb56354f)
(pk 9 43 0x961a833cb148dff0bdead131bae4f2c96d7509c5dab31c4d8d8b73b02fdadcd1279de8f3a4b42df3d629bd49fe3fdfc81259585b7d9372cff4e6bbf5ee054db3b443f3883c3ac9692111499657a91e33b3d6efb34dba97296f8b7eefd3792e6af315b689c1730c1596d169389cc3f299948236b713803278ad59d60abd351817582b0da62c33a6c74f7fd610a48236ceb242f7fda24efd758a65f9ba33d5868b3193af19a66735da4e2b76d15863736da4e87e434b2d7ed9946b21d0583dbf7605324debf05874d3820f7e85dd68b2135dab6f9c865dd6d3b863799363552b45b5f6dd112765b66bf7ea28544eff06cdefd13a2bdc56f32cadcfad5bed92da7fd39ba6705a9cd715bf52e29b7639e6e6deefe4b057bbe2fd64b56e6d3cb4a72593cb448ce1a60d3a2deeb53dd4e535ab5c9b1fedd20bad6731c6b2cfada12414f20a93dd6a124f427f6ac7713c380cc14f6db4a6c6e8a3fc9fcd96c196293d6b4e4267917dc772056ed5bf4fa275d))
(br 109
(pk 7 23 0x929d264a132830ea9d92cf039e26b9682c12a2971d3e4f27d27750951f3838e96a42d1b2893c12af8ebde72151bd53e1f17ad370a76f96aea5eb5467fbcc6fcff613cb453a927f9a5bec12af8e6be16df1baf62c2773ae8fba73fce416838ca936e3799283624a79fb7078d196c2a3a8bef3b733dce52cb87)
(br 153
(pk 9 30 0x13617ca4eda1061fbf4303cdaf76c9f720ffe39cb754f0bdff4386c153cc5688ea6e80f9f03f74e516c8ca2e54f7e87ed59bb7c7bb5cf29352b563745eb31c4f193c42acc089db4a2597fca66399e87617b854d42e93a4c64c76db56dd1a83e873a68afe1ba04a4dd3c46af47f2cd6be7f14a790475c11b0ddee4e41527e526b3a1564fda98ed13f8d5ab3306c1b5293c73d3dd0dc9e5b0386dba33294398edb4d8d335de6d26b6ac3674cf16749064dc12051626f3425529025b41e6c28330a168fc0b3e0df58b611b3a170ceea7bdaadcc71a894e6cdcfed5c52942575a6c4eb5196da0bdcb2676284eb645e6c1f148d53c568c1b90e6ce7c37ad264d2caf8e1068b66b5f19bcc81eb06c9b410ae6ca58a45fe68d265d6ffd816c5aba0a10625298af198ed58d5ff6eb243a78d8c1dd60860fd631c4495ff6ac4edd414d917a421e8a2dae22aeb78c7da7f2f44a7f668e4dc9fdb191fcb4c71ab56dd75a7b8e1e217855b0dc9abb16df8dc376e8a8d68a2ed7d7a7fe7)
(br 97
(br 122
(pk 8 26 0x4f85b9a9707c94f3e37964fe47218230fc37bd3efd42a5942d4b2dfed7e660de7696d249a4b0733c3f53e74518dbed4ef5fc8c30f938bb24311168d89406375e836a7260fd7a2639dbd4edc65959a1fbe2b72dae82daee1df6cd7e6586f3e6f1581db8cbd7daebd56e1fbfc9e25efb3ed74a5cea7d0e937b8acc6a7420cc9dcf7585b33598bbb8c86cd4ec42018cd4642635b6953bac0fb6079b80664bdf88a65c4a7dcfb8e7649ee56e343b128b3ce3f75a9c36150af73c5f905f877b99bed2e050fcdc5619cb2193ba316734975265)
(pk 9 29 0x61135b39b7199284144ec9cb285486cd159940f53177edab09c6cd643b66dfb8ea68f926b71be21560329b560cf6d9a1fae94edefc94cb36dc9ef2e3f2264ea1cd735dd85b964b1bb50328fc0614962e08d7a78bf29735c2a38e329992d0865dc6594bd4335be3928a74eccf17de60af54b134b8885c644a877dad5ab0dd283f438cd2e5392adc3613ce81f127c4b6db0b884645f094b991850dd383deab513b2497f6539f2f44ac966bed3e05f8e0329a5c36726b5da59b97a4950935fbf5297e7527b2484032d14c9f5b522932fb83e376adf61be742f4606c333282bd46e2706c4c5db71281797aba730b580e4c6d9ab5d7dcb4465d8536c4cdb0b3593e6e321bfc4a42418523eadb16bef733e592976a64fda93b0dc7f0e499381569f117ab0d7ec99db2f67448f2dafb3426bd7e4d66bfb8e8c1b83e3f19396befcbe26786df6f8e52cd32853171506d65e7))
(pk 7 27 0x71d48fcdd0f2db15a9283fc919b94e71ab269cf2730786ee59a3a8cb6c1f051f37be38946c0fcd96790fce608ca484e3aeadb9f2986e4eb74b837253ae5d460fa7c739283d7e364f9c706c0c567187237e303cb3a727f3a06c28557415b7e6c06fae5eace6c1ee52cca4b2964b38e2a1b09191a83edb1d54665))))))
(br 136
(br 149
(br 183
(pk 8 27 0x2775ecc935760dbf1777da20d9669beccbf6890495bb232f092706eda08ae9c4bb073b06a6dd96d214f5056c18ee305584cce82eb23f254ec28ed9d4f4134082d2dd9702139f72f0c130a158cea8ec9136d5bd25394e8b7dad8cc160a82f507fb814090f9c8c8c511bd5b5ee521e0b02c121e718278fae5fa4d15751c174e07e194741bb06f48bb09fcb99c5671123ab9462f8bb2c30336d6629b67d338d4963638df104e4bd5b44256272ca9d8c6db450bf807d2e36a382c577b49153a310ae7a6927228909d6bb412ce13a58d069f5762f8298df61b33b6603591cd0515a49d31d38c7d74f12384b6d4ea3b7c741227189642eeb33b090a7ac31ba58adde2d68a9cfe4b636f)
(br 92
(br 129
(pk 8 31 0x2c80dea4ef30fca21b5bb7c668b3249bbb0e98cf20bdc92fbc961eeb41690524c6793c275b0a86b6897a99d3d42c25bf4e2607fbb0633a4da3d4d7a9ad36adaddd6820a630e8b5084e05e3417b977874b60bda66369618ab3516530dc6d6e3edd5e60df73c8cc2eeb41055d034544e137ebec9b04de88bdcebf5b0623c2975020f18d129d8cc55d6796198c15a4361735af529add4e4f8a09b6902fe1380d4e3d)
(pk 9 26 0x338206ec4a4cba7236ffb08b42a1e457de7f38a084c342abb5b02a6418dc54fa1b09acfbc861fa0b6adc43bb388783fbc35b45af73f957476f1955b2a2da127b0d76443cc6a745c5f06d761e8e81b051f9cd76bf1885464cec3413519d6ed887e204dc64e414ba3538bfe7d0309fde15fd03cb7ca0b034261e4dbdc3a408d29e409374d4462b6cc29aeb58c9d1c78ed1b24162c89b3c0ad8634f648757e1a5010bf0f4f12091b1ca82f3a8781ec627a129aec3a06a743acab9afc4f5f8181ebd0b01e9dff8408789e26ff9882696b221b2a3526d92da1d018f64c06896d1aafc9b932590926256dff0f547b28d38669837bc62bf19d0251eca09133ddad2df68174406d3642bb38f2e93e9a0309058753b79cb09d96f720936fb140449de9eda6dff98c3d0f3665b095dbfe4e874e3c2ab124d87a3f3a6cc25920a27899ad2043a2be50125b1b2c96d35b8cde32115b25a5b414c6310e9681e42b7417a90c1f0523c3d6555237d81f31a784d4618d093dee0b03108e912704c8206c98483d1d7bb95ea2ca78593a4ec25333a28b45fa7))
(br 85
(pk 9 25 0x4e3196d02da3be4ab7adc8bbe6fa3cef0f228f4d933d754e186c6bab779b6b7c26a234f1a52d749e6791e3feba1ea7103153a25da86ce43a6193bbe8d75eaffa2318f66c926cc98a6d0f538815ba394e1b6fa7a310a80d6e8a72c926c843a5b0b12e8ca3a3a2b683d6e6790225fa6d3682f8aae96e5a8c85e6a729d573bed415eb9154eef671fa4eef0decc79a3dbeb7078582196baf57fc449b5fbf49e59a8c5da79e8d0f56d7d9ebe668b4a6c4dc809a37a5d7fd15032d4e03cbb2de6b735ada4b53a3dea4d8252d4e84d9327ec692d4ed3175149b4134dfaa70a0906c3db309edcdbfa790ba0bbd3b693182a784eb498dbea3a79f45f05a5c626764b694ce46aa7451e8764c1b43c4b06c21b211a0b3be7a7941051b34fbb29e299c13d7379021de53254e4f7f)
(pk 8 34 0x9c353db62f9cb25477b8ac5fcb0553d33a79bde319a2dd964b6bcdee2b052d13f48a38915a58c4cf7ab0dee0dbd4156ac2f37ba5f7be2ecb6cabc50c5ff1ea9c815190bae0afbd923152936ba1bd75a5e2f375b6b7d7e0ba0edbc9b675b6ef1c1e297bdc80efddcf1c13b55aca9d26bb21094b3f8361393ab29642c2649652e134f5b61e6474ebb1ab57656c1b006f18671afa793bad77afccf7bb78aaf249b1696d74a327bbc6ac8cabe55cf1ca397ca34e87c53ddeba4d8789fb675c5d4f8a2ebae563793e4d654e7f09630369c2c13c51c2cdbb672d34e671a8b4da9d02d1ae98dd7017918dacaeccf1c246465aa382cbeb576487661d))))
(br 157
(br 108
(pk 8 30 0x33adbff3fe356acd6ea089d53f1d5cf3890dca326ccb51ac3bf7bbc6d3b4d9279ee66172a7edb3b2f4742705ceb6e53a6c8f0cb9d164cd989c86e52e8742e69a29fdee714213e46163cac9b32f8658d541a270f01c9180ad288c48ccf5fa3b535e313f23cd926f7cc3460d9693114527a9c3a9d2dc2f2c9e99026318e1c916e0f9559352adcf33db1389ca5f0bfba3a82c4e22430fce69707aae275f46eaaece1b)
(br 113
(pk 9 26 0xa45f6101f7d6a41195183aa32761a940c310bbf82eeb9c5440b81a7a2a9c1d55cd5a74d59be51ebecc288e858df1713c2e51616f03806e272bb5ab58dd6f6df72f5d729df1c6796cc4e17b62a6aec5f05ffc2ef5278c5ee51fd36a9ca7ca0cfab09c5ed63438f1d44e970c9c4840e1bea29b95dad5adca17292ca4cdd515376504f0b2747836ecc342f4eca8596ac2d63581baef56f9ab35839fd768ae5b700c6fe4b4a9629bc8f5f8bd6f96a7191b7a9ce43514fe47b2547ff00d2e4cb52fc0c4d258fe0e277bafd4effa8c34e5097e93696890d9526c0ebb2145539cb023fedf11817874a34ee752b4a2859951fccb9576275aa5c4fcb8c0ec7fb776463134dec8c8f44669a9c353c0353a4d921a479657e8a4f4e984ebf28d696a140c4fcbdc182c07b72dc9cec9a7760b8bd2e6485ee4bb3933fa9ca13eae599a17219c464736a038ad747)
(br 197
(pk 9 32 0x2ec0d95ac9f4348f6fa5bcd3c9b6d392790c9d05caa38ad6ed5886e4269b2df64a2afcce0e1361f118367a3512867665f9367f4985dab25f5c740f4474a26d148f09c3d085f9907f3bfe7d23cfe96de29d3827a8e73d36ecafc9f66158e9cb9cfe8a4360dba429e8942d6a6b17bce7e5e6365aefd860a74c6f35cb30dbe6fda4796a0707e896a275eecc6d96d2d133b7df635eac36934202b3afd2dd723d3603b452c8f1a6adfc1d19c644bab51d6a27a30c6de4783dbe421a0703fd586d13fa5adc43f36cd3c6d2727af5ce47b7cfe1b26c2cdd0d6f30b274b274fe633781c6a676f8769c8953ae255b9ac1e2f14dc799913f456469e90d04fa0cb793d15e69e90c6ef5529081b6508f3c67ffc67c193a0eecc672f82f158584fbac26cae42edbc9da2d6278d5ed216934d2de6478beebb09b84e75356567f0bc37408defa139c93d49ab390f87e8a9e8794437df31)
(pk 8 30 0xc53696d0172888381e9e19cc5fc4f8a13614fe0634c3a2687f031a8c51696f313f648b88cebeccd9ed47675d1e348bc310fc918fc60edfa9c4f72baef56faec1e2792858dc3a37fd84cd961b45472cb241c1ddf0defcd323dd91d76f7f4da24d9d3098af4803b129b8ce5f633a61ab559719a631e469e279119bc3fcc26829f9cf4dd203c58898cdbf6278536d2bb269837a26dc93c48f6fafd3d4e80a6f20456352e37e5e3365e669b19b47486d176592a526c0c12f0ac6078a0e80e57b30ce96bf6f93de68ac692af88c7470386b25d9429f227e06b68af663a9c91e590eb9c2c4f148d15964a29ea8f4f266b))))
(br 159
(br 183
(pk 9 37 0xc90a0786edf12598cdcabb6dbec62b7037038798fbc56280db45933ab58a72ebaec4a373c5f6c378c09fbfcec56c42aeb49966fcb0ccf124ffdf39176835ad23dbe6d5d37c0de60964b62ef35a5d5abae516f9b69b275e6a52d91ec6eca8c0bb262e96713e36160501dbe8a9649a5152b182c6688dfc05636f27cb50d67378c62df599dee9f3785437bc9f271ff56d673b935a1519bbc73bd61c5189f58368be29673a5b1827dc2762be2d9ae303fcc6485f675aae2b56b73ebf41cb55928e6940fca80f04e48276cd6b0e2b0696f1bcdef6a1be262b44c6f360cb2f8addcaf70334c8af19ad34de6df357640f7f18f491e2173b7825d7a304bc6ecad9be9011299e07ccc25e696112999d8c97a4ffaf794dfd58c6db697318dbc9fc33dc841c676af9c77b56caaf7ec165b69338d4ea29b9ce5b6ff88d180dae7a4ec4c2104d12678a3bc48d79837dce775ad9f6265bd1946137ded13642440fd113b2cda8f22bf9de4f62bdda23304d0f84df607cb6b3cd7e35bc5ce96df47)
(br 99
(pk 8 33 0x19ceb6bf72741485269d80afb5b07bae6309764d69b34d9a0283809f7110f05b597fcf3d3dcc4df2b27b4637dac35ab3c85cdf789a734d26b75a7a869e2635d89cf27e9a5e4f7c635f649ecec8f27bf6fc8b6157b2c1a5a86b59a6cd4ec16ba06e2fd77a8690afdbf9d68aea24ad668cc48cd6975d92740b91a7c95715bdc0702e3f33af2333deecbd930dde225738928d7409bb2efd946b2ce3eed5b1616b07e732e94cd6162d46ac7c12a0fdace7d6721a0a08c35ef1af35f6f59606d7a4d56d3f0f92c8c8235d4e4a62ef74462b26cd6974d622071887812f26b611b87eef399c82edc3664993f127e9b9c48cd6bb203c466334b5965ca1d93aef339df831cc94c3463105f3237360c4bae2466b526a0d86222561359ec50bb13153b189752c077dfbed)
(br 197
(pk 8 25 0x715b9da48f52afc3426a23274fb738069b274ef0a3398b7dd95ab0ad85b439a0af59b68c251580da57ea56d93b14ef03b683ed16fbac62218a1e051fc3f740726dbeec84d23d7e42dadd96357f6de210b358fe73fda8c1e961081d9d2c1f14d62d9a9f7766f929f467310c47f67518956fab3bf946727039ac91db310c55f83536671af7b7cdebb5a8bee76d01a8d2c5433dfc0e4db6b9cb6272757edd078501ff60a8d4522b6d19f6065185369f4d72c8a17efdb56e605b305b50e5ac6b6ce5938179e8e0a8d5b583d1658c44a0a7f0b3716cd17f13)
(pk 9 32 0x1b1fcb75f83b39a637cf2422628abbebfec23f988b3951fc54e645bb2ef6834c9dee4bb7fd845f6cbba3f8a3144485d9318ccfa96788286c3c15fd036ceeb9cdff5ebad2c26699c85794b73696c69397627534a20634890d139a63c76eac160788f67173ad179c0a692dd082a1629fdf61305658cfba3382547bcff9f93e8def43f0bb4436dd6ac261e26c264e3744f3d1c05074b09bfb39c29a352318bade327b2de6b55b325e6e9bb2057381862240cb4d1de63533faaea67bec12d2935fae712bac63b463691880df7fa84b01fb2cf57fdfea1701b6daadc299e6f22f82fab38ce64ef35058511a8df3b6651ef4d9bc46224ef6d7db7c541b258a1a2315d84d3a09ad8380c845f13b3966337d9c9cc269645353e855b46225654a3ed948f7eb75760d5db687b56248a67048d5348a12cb5f8283becd316c0e9b3685e2609e725a281803a69ad2cbec9b2d83c442647db92c4da388425475fb74265b3231a556ec84dd9813471ca105e28acb216a64c1296de6b))))
(br 161
(br 129
(br 170
(pk 6 17 0x3385e52d5ca2ce67121bbc3cb3cf97637225e9905b083cbf6f909a275b166b4c905092152c38141c68e619d19085e0bc583dce075990e07134b)
(br 178
(pk 9 28 0xd98251bdf877e478bf33e4fd34cbc152f21c72cf161f1d9e7c4fc970f30215e739dc45d45a7a9f3f82aea05373cf9d9a79cb8151359e4fd34534f7dcf77386f3d0a838e748ef71ba1c9f521f82f72e533c9f1359f241b2aa1c4d2cce871b7f4c978cde6e8fb34a655729c486b713f4b8aa651602c36514bcf4e6559f1e41b03b07bb4ec873938955811c928a41b3709aea713990caa9625ef09726b7371e554972f82c55322521e7ed7d443b371bee40e598e46d0e5d79ce24275f959c78ebe0b023134b053f974b09879ea330a7f09457689717adc0f534dcb29e3df4ec934ecaaa772a7d7adf14c5c38ce09a2a432aa7c430f1cd343e2d6596b0fde39649655564b6741cbb01c54aaa333e6843fab952a9cfef328b7c3c73c4934aadeea6a2d9b3d27a6753a9a49aba92f7ba2d3ecd0a4bbdcb339174cf3d4b27d5415716078af38d)
(pk 8 32 0x13e9d8cd7a27e9d7fd3d778c864be556bf21071f021b5d8a7e420e1317dee8b3f9b24bd274c44656e0ec0aa744d764061e72eb9556a252999d464f0a4280aceaa37798f8a7bdde919719b2f1a4d930e4d8f233a7a112e9e45b3f38670b7e2a9360e45a1f682acb45b992360eef195a936030f0b40e2680e0a0301c6fd427852dd0bd54664c38940f9eafd4a2d9f1553ea55309e0fcbe3a83faee77e4e24e936f321dbf46535f8b5eedac952bd7480f2d8d4e1caec9f4f25d3443be39f510acc1bd227db83626792587ea7b303766f77ac950f284e4fed23373937f10b)))
(br 105
(pk 8 25 0x1d72ae355aacaac4aec86a9eaf44aecadcdca3e09048130e14dc53eb0bda9d7052af950143e87590a26a0fb94ce31f5d6ab2ab28f8b44a22595383836d95c8aa9f0d56444e591cf92d53f0482975d5d6961e4b4a4bb9242073c88887ec1a9f0e2ca8f86e0ecaac5564ecb7645473ea4bcf53e09211bda8b53987111b27cd27f96a61e0a9fda4c651f7a86ce4438789338d56a2551b6655538c7d727e0557b0e9e9c94ffe21298b21e12a1c6c9d53e115429cb8e37de914dc83e18f083ce67c8761453178df0a151a29baece52cb0a33e6a028d692ca1064307cb35b99cdc10e1b709b629563a8dc871512a7a0a3533a583b58333384c9d7654e9f35a5c6f6e07ffc560784c0fdf2cb6217fb2dc1f16354b31)
(br 108
(pk 8 33 0x4f43624a2d9586e7192df2aff88993849fb693d12df3f93de6e54ed16870a8d39c5ca7c34957649339855caeb4288cdf6b29c9189e8dfb6927d3d1b1cb0d3eebb73c8584f42e7dff2cc2a5bf593e4a7306cb8d6f24fde88e46395e98da592f70833c82e32356e1d4c5eacab236d0f0d61686059870e07c9713f9f09bcc2b6ee704ed2a836b32f43e08d64f67cc62527dcc36972e8ac1eb755c0d9cb2a3166a5cba430b8ea322505ca27e1d6837fd9c1a4f461cf46bd4567918895048609f97edc1b4e0db187d3e4192f9cc753cb9486833e4fa4c750a8cb382aaa06aaa0bb238d86f712b9445ff2198f68368473cbfb32d14f04b3459933d5f81d2cc62d4ab2743655d466759)
(br 90
(pk 7 28 0x2d40b04f3c274e7f58ea2f6aff888d96b7527ef5a5c9459563ec19e53b19bb2c33ffa84fd6ad62d46fec7fe7a3a9444420cf2bd5986e5ec39e984d9a9715c1218860eae7d934561f947c846ce622c7d83bb1bed61a512cc9d6549b4160d7ab51ba98971b5203e4eafc9b0ea9e514baedee432917388193fb417b7728c4b23215)
(br 84
(pk 6 30 0x2dc5ac6ff8dc9d2ae5307ea59d0f3ee73c99e55d46437bb2aff8bef19361f8ea592916a4cce2b75cd45d3106abf6b17c5c2a15735292c94db4377617c37ca210b1ac2e2d0a8d)
(br 99
(br 170
(pk 7 19 0xd5cd6ec18cc139058c5ca1aaa8c3054c7329ddaea5d957059b8fbdf3ed0afcd26af57ba2fe275d0c4266851a298d4f242733d187654f49e1a42e7b94e486c18385141b57c4f2074f921646e567)
(br 182
(pk 6 22 0xf11305d609964b528b25928166e291b85e5c2a859b2dab9218173d20a7bca61a7ae755c5ae469d02cc45105739a9ce7915a1d3e46a171929b94e555d9c554f5642fb958cb7c207)
(pk 9 33 0xe36303b6d72e4a956a74c17d8d3ca3961a2b45becdf931370e6cf5d6ab063df2e8f8103b0d0aeb4b8c4669607556f18cec90d7db698fdd9cce54607423caeefc49bed3c5da34581d856ecd1d94c6a716d5f8cd16c9870df6b7aebf2e95886592f0c0fa4211b7bc10e7a32ab6d15bc66c90f5c27b1bd45f73869d34b9318d36075e383621b7134a33395433e726d7edabb14a110e46730384d55c6303ad5e336592bf4188c5a4e8973c52d9a4b17b52dcdcb52502d4c866c4173d1c8be644155523c8a22f05eaa3252435e042e71e6a1457a5f3c894e3d7810b81c2ff5ca4659ce79ca09085ca467ebadd78138f1921ed7acb517c05c10fd2fe394c14a48237bd15a0e148fc5e1bb9c3f9e8bc7793234219cbe532e82f568d416ab90c1f929919cf1c42c5a280a95f73d292185dc8d8a5353139e2ea89c82b358306d9d6ebaaf464aa18eca0daae2b437d7411c86c2c4a4fc55c790b168979419bf2317ab6e74906e778c3e4b5871cca53a4593ba4df1b969d73e4cd960d5513f218aeec489efb6d6f94d1697d9)))
(pk 8 25 0x6619a5d92d2a303964ba49f3efa5bdc5cebecdea01a5c3f446d9894ad75bfe717aa914e4655c1601f3be067564b4948dc6307458b2e42fb7672dcd4b7699700d3669515aacc9ec806137605c1f032516fd76fc46007beebbfe2f3d2ec6e6b42e1c1704941a904c390fd72aecebb21e7a095d059e76aff95821cdc37e76725eec8673ae8c892ee230395592e7135048cee57ca2361da96468791721dce96972906e1f2e7649e40ca45c0d6461f1bb490c4a536e2487c328f82435a52667b0d4639c5d86d2075d89584f30e71f3e47381c6aae9d)))))))
(br 165
(br 170
(pk 9 26 0x19528926a95ee59a2fbed5b6c30fbdee501a967a350ddcb9d76da5a93d72e76ac6adb6686a444e43a7a1621e8f773e77b0cfbb53657e0a476844eca81e9c354bb35177a6e34b899475389c657a177b947ef15055e7dbe4e99ef321ad5476477653190189eb375d956ad4e7239ef6db38fa42db26c73d98d4644e675d9b34f61a8c266cffcdd2194c560f9f4539f39613ef942edf27e2dab32b3d37f6c7d9bb7da2da67738261d118456d7a4fc5d1cdfa313d0f13aea2b33b0f784d740b36cbfe7ff9b2a50e3210869cb6f7739b212a317b93940c05e74f026164e4ffb2cc4fc2f336e799d91b347563eb537d446a0360ca6970ba7eec9f51cdf674badc2627bd0293c4fbb139cfc46137ef14edb5d54adf3898735ab131b854ce9e9ff09a97ecc2ef21aa7e84f20fae273ffce4f0755)
(br 178
(br 185
(pk 5 17 0x9ca5ca4e1b4390ca272eda781dbe17e5c067f395d9b7ce0f)
(pk 9 30 0x52b0f691e7023a72619e5daac9a2d81197c993a702a451cf93f24fe39a0293070b955bedee9ea9a1b6e4b35ba8ef70b90c9d15415ee4345b0cbe2f398162f376d93a731d42e9f7dbddfa0fa2c9dca3528e498bdcaba2a974153d55c2ab942a0a172185a9a73380590dcb2ca69c14260733aeef429d4ed4e6c1a2c0e520fef29c1b147a71783e4d4d03aed7a5a09dcaa54ec274ebd2a916157607618b5b229a25edb9d44abdc2ac8635a73bd749d169177a1b0fcbd9dbae0303aec1e77bfe49a02099812745a6684db6aa971ad39cb76fb0b99ca387b7d3d03bbcda16fc1a8bdde5d33b7a33ed2e375c36035f83d760a430e4b2584d542a1f94e4b550a9cc5e03b0275dcaa69cc9d17c061b4b81df66e6d8733b762d24df696ba13df93b3404bb470a98143954cf23d71813275561381d76fb0be4fcaa2d43b390e734fa5c6e6717ef4430f0b9873d77a79ea9317fb512ac317bedf1d4d0ab7b814675d37ae18b50e8b7d9f6bf5d07a789e559e8a6a78380f8bd6c9325bd30ab3365fd062783de84bd86594e982dfaab175b22ee492f060cbdcc0cb3519c0b2fc5f2d7a0a49c5993f69e85c156329d1b45e5a6d05d2f4f2f935a7e7))
(br 74
(pk 5 17 0x37c461c168ec23506e7a422764fa20dcb27a2e92a2dfc546bb28ee76483b4dbfe4f)
(br 173
(pk 6 23 0x192df3643f4eddf4e22bd2aeeb83cc9075dad8bb427373dab06351ca1d86f1d1b2a2f95594ee70764f)
(br 166
(pk 5 23 0x1b368089fbae133a6ad323277d91ebbc75aac07c961bc687476f311392152aa46b5)
(br 168
(pk 7 24 0x10e4cba1345a5c0e0aa74b252872a9b3bbda6183c15474b7d94e8427135a602f6f985509ed7da5cba9795589dca9f64296872ea4a97195584d2ae9739a7a8b5f81c9d0f8862e2af5c5a36e7a15052aefb51caaeba9c2d74f9cceef)
(br 186
(pk 9 33 0x25b7d3aef7d983ef3a61378f442745cb6cd7e2b7b975f10678e1e4e356d99cabb42ae443af7bdcce554f55a078fc4b0fe76fb6503f084e55d640b9228fb0207de9ee60fbcceacc6e875f86e14d1fb3bd5586078a6b32c07df157089678a747e7dbbd741fcf4374f49f96df0af3e4613952396163bc1c5552b25f15fe462b77dce8705f3c70a3e1ec9327bc7c0b660bb55a6ce7f35a84e29b84555102f553eb74bc70999bdb2754a2cf28d4645244c235199f227e0e52b943985169eaf91d4ce53139814bb74446f2649a2db6bf0ba7c64a36a054aadb72cb28f9a5344c53ba51d650ba7a5342f1f82aba4f77c9786196e910b33a25e0b853d4f80f16370b29b1a91f2d6a07dc8bb0fde08f962b25ebf7e0de5aa926de3978e88d1da5ce586672ea1cd99d8dbbf2cadd6fad417f60bd16bd4b02feca4bf3543f3d389b4b4213fdefb6191e226cbc6123a683c246e9b9cba420ed76875abcdbfd7)
(pk 8 33 0x3f24bd1da92af8a2c26fb6d85d3d2ab78d926c92d36b55e8f8123c6d1b68ea41f3ffcaaa49e475ab5672b9fb624dcae8ab3e459767a1729526db73d0c2197456c374c7e3960417b98522f5353b7fd360529b9e1764721b7ef69d7623b34957c5ce16446a7bf3452d920a1315bdd7e47a7fbc09b9364ecdff2cadf49529d1e0db02bd3467678fecd929fdc5513110b366566036abf65576f893ae71b2bf0713429d2c4bc4cc95d5fb0664ddecc2e166777a4a82be2e72761cf20d2c4de8911ffd3d499e2f19d35aad7e5a0919084e9b15aef66a9f8a0238cd9d342626db2ef4957c40ef1b9c4d9b2556477af84c56bb7aa9a7e41d255f10a7fdee729f25f72649b4426fb15a4abbcd97c5ce07134a747a231683b24c8414ce977c5b40e2d77b9c9df33bd6bd7))))))))
(br 129
(pk 8 25 0x1ced6a9d843e2fbf5eafb3a4668f9b4d6156bf75bd47565ed3f933c4e4bdb8daf9f9f72085799ba5e93a9ca70af309ffe53b96f84f2e09eb34bf93ceb3ae8316c88a7ff36a792a9166fb49a9cfeb535f79f60f6160dbe0a5e83b34bf8fe65d6537bc778e9f2e7aea2feac53850db5f60c8653a6db4a2df759fd640ab74b9b68c43ed27af49b35bbfecdbee1f9fc54ef1ff9669166b6d5bfe1deff52efac514b49b244d3279e033f2ddb70ff6f7a739a6d5b5f60713aedca322f8a67554fc5bf71fc0cd6934382b78d6dad584a79ab5b964863252720aa7278b32dca73ce51d80ca6d5f5991f3a676ec1539fb3ac08ede5c59efdf55)
(pk 8 35 0xceb0bedf1446d01071c6720ad1764cf78cd937a94071d35848ef29987f5ee271a9449e156e77ac9b7f636c66df5b27bfe4e8dbfd779c474d63793bc4fd023ef6c5cf43a08c89ca77a187bc15ce12a3dc9e9cef6b5eb562548304e82c1975ce75ed05bc57b6a05ad46fdad5b362f03ee714464e9accf7da1cdbd5f98530593b6cb36adb44efbc8364a236808d5ce3238d1dbc674ca6679bdf1057eb6a08d58fdce82723a1576ad6f6c1ae77fe0389a175a4be5ad3be970aa7e3ab62eb9df8301cc94e15cf1a9d753411236b25a942c0b12fe6dbf4e2ffa946b2d9367ff6bccd5fc73793bac6bef3ff64647b11bc0edf43ead4aeb964e25f3dcdf767badcbf0b73cbd5327f28144ef76d09ff54a717281aa862121e129cad5041ed11b)))))))
(br 167
(pk 0 0 0x0)
(br 166
(pk 0 0 0x0)
(br 157
(pk 0 0 0x0)
(br 159
(pk 0 0 0x0)
(br 133
(br 102
(br 99
(br 152
(pk 9 23 0x5d9267f904c087cdba78a619bfc77611ff2dac766ddc78d6b613eefae2f9f60590db8be2d618c0a784a59ffb65daf485a28b6d17c34cbe1d9c1a967fcec5da78eea4878a191be9926d666a8fba6c2eb4517dd70f01a849ec2a684a9c5f2db3a32ba6eba2851767fb58f2673fd6cf77d168495a1a0e1dcdc16a79ac8477458cd140ecebae4a2ee2cad1dcf73333ad652f33cf341a436ea76a741764b6db03c38165f091744fbb09416d9c78bec32db44a4854f2c315bb2af521868315b07055d97624bb5228f92c501c344a52bb67d7c675572d8770b2161094535829ee4ea282b68495a934460ecd0ee6e7d0d2e8c8dfe253a1d44635df97ea3ec91ac9f97eab97e776cc6b0b1ac6a29923037e969e73c0e128427e302d7261e3604740b7bbfcb45163e6b29b8fbb02f83a0fb87e56a4cb2b2f68a2db51484353b25ecf77)
(br 182
(pk 8 27 0x3beb4611a2982dd6c2158e03fe8858c560d4f5ba1dba7d410fd2c859d6025d12b2a1d09c36fbdcd62b0829f154b0e7d6eda9497a7d17c3cfad0fd0416c252cb06a103f7da2f73f8658ca4076b3117ec76f258ade473c2f0442f21a4b8718d5a530bca44add67086093cda3a2d988683f638ce16d11d65db538f2dbf58465be148af23ca0fb8c705ca99525bb86f6045f18b901c3182fb19cbe1759ca6cd7921867636b159f4e44a371ad858e391aff)
(br 171
(pk 5 15 0x22db869150e2de608cf2257e8b43f38b34776d)
(pk 9 26 0x34432f0f5f96c919a9afad0712c6bf99a147fdf25b78667f4f1e291c96e5d965e4bcc34b7f97a3a0d7d25a2b5bf5ba4b4b5d2eef56f86db295a96efafacbdb6675a8be52b725bf8d174c45d2f5ad2f1f46b1a1e65608baf21fdfaf549839acb2b5f6493a2d21529bfb22f4f4cf27fb45b625960f2ea405fac90ea18ba6637dfe3f83bb22d2d8d74a9325e42b5068e8fe1ed7d7e6f29870ff6ed7cb2eb3c9090dd92937b90cd7e145b07aee21bb129c92f36d3c42620bf93442240f524ed8e6b0c4cc638d2d4e6dc930a4ecce335b82bcc510dbe1f2312eed8b22c8b8be617686639cad5b6bd79c59aceec3126b7640e3fdad274b8d2d7e3fe2c5f00e7f31bfd6c3edad164eb0cc77a87435ff923fcc6073fb0e94059998ed98ca127026f0ebd5868b2753c4b7d87516ff4bc7d975d934658ff5c6d62f8d6b6d7c96e98662463a525e52bf61c39d9a6829f6fd439dcbf320c3e5ea7f19ed169080555cad331f508840b6313a3a2f816ff2dad4ad0b87e8233ad4643ad635efcb03f7d2998e2f6eccb75d683fa25b5988fbb47f9a285b4671625aebc6a9fb4434fec945a9a2f8903b2c34845f76462da5b773680efff3f7))))
(br 92
(pk 8 25 0xdd128c4effa17439ee37050b878f74dbe87e0fe592de44d95d3cb61dfbce44f672ec1e0a93439c893bf9b19c9f4e01e9b5dd0c11a9dde6d3b8292ad264a188efd72fc71ef639c85aefe51c8973a2f89b0dc94e41ee6c5f77be976cd12936ce345dcb1dce41e6353b9b0949a950e27ed6f03cc70ee4a31f3177310bd0e67778283dfce6c2f83e9cac6fdd9be625dc3886251a19467625bb39763f10dfa25a710f9b3f53b218794e675f85e0f736567b868ac3f43b8872b7317931cc232792dafc9b0fcc72999fbcdd094dbee84d694a9e1a6f458fd25f8e72e6c0bc94adef36f98acc73b8982dbb3798d84cd6731c6e2cc622b07b623772791282f0a5d75c5)
(br 161
(pk 7 16 0x7aa9c35164d83457765391656a50531b0c994418968bc1bb6cead5d619d6eb338db85d9d61214ec6b71825d146940c58d67160985fac17039745e0b0e068ad772c94171283ccf2e90dd6cd37)
(br 85
(pk 8 26 0x776b27a585c662bb7d4e4d9fe7f0d1667729b7d4e127f93d2d0c3246f3625b7cfe1ada0e17bb9ac5e3e9ec4430f01d8139b030ef6a5a9bbcd8af0ecb5821bf2eeef22b4cfbc73635d633278eee42dcd08772fe1a12f327b0d41af4776687ffa36a1dacfe7fa2c2e7915cda8b4f336586dd8770d19beaf3276d31dff43ba88ff0b9997726cfe5d35856eff799ef5964a0adfddf379e42f5ba1c7fc17d)
(pk 9 26 0x36a78b63461dddf8bf4f070513cae2b3f9acf703905f65b81fddac0bc1c376cd339b188990ecac9d95c96fe189eb069c437d9f7bcbb6385718995fe26c367b2d016b3b94e63bbde65333b9edaeb97586d1055d8acfede5ab6c71bb7c70b3f71dcc4ef328948bf336bbc4afd45bcc9b073782cc5f7ffead4e59a179bc4afe12ddc13431a63fdfdeec613e08cacd0a2193638c11ddde633782e11f7ec6f3f8232790c62bb7ab6c4325961c43ba0a2d2cd3538998896f49641dfc31bc1790dea1368ad7bd7672f36d3f8e3b11885fb766b39b49e6f34d86fb31aefee62195fd2c071a195059c147e95dc8576d2b36631a7068b8fd3b8ca03e54ff539c9292ce5054e2cda6fd61ef2ee67395b894b36dbcc969d8ee260a37838a6650ca1afe0d2b31f367364d93c6f7f15cc615dff765a0adc84c67075d96fb45fa7a6d3b0b94edab726c4da7a1db4457de2af6a0c6ddb78653936343177bfe412b6499d53f279d30fdee699bc5adafe0a26cde77875921)))))
(br 114
(br 122
(pk 9 36 0xad1490e37b7179161115c3e1e6b59bdcfe6b90e26068dc750fff86f9786ed3085d90fc3cff35cd67f7b841dd437dd36e0c1cc4c86bf526b887833fc5e358ea37f558550171c154ddc10f6c3bd30de1df78439bdb97c5dcee0dc3cd75dfbed4b70b0ea1cd4f7aea035ddc41481e7371c3f59a2c6edf057b80cd67f9f116ddcd7ef61f59de1cc350efbc6ef317cff5ab9eb705a2c38b8eb8736ee92f21c5c87f614b9b481d6a438d0d70f6e85e2f85dbec337965312ce3ad40656f78bebd5bb2af76eb0c0e171be2607159acbf1aa705e2af443033ad2db8dee437abfcebb5058be38a982f8629dd3af2b0ece19e1c5f058ba175207feb42e87c6f2c670fcfe0b113581cff17d753abdc1eb55e9a6661586e77cd05dd5715d4be29f207655ff1fc572937177bf0196f787e438576e9b8ac265217b357535c3c5f06f0e1653fd2ee7780dfa9607c6b34dcce53253f4599cfad7fb61ba772d43877370fdd6dbe5)
(br 107
(br 160
(pk 4 8 0x17522ee683efd27cb52602dfeaa37)
(br 153
(pk 5 19 0x3f46b4da26b9fb84db0ec4f5d1a7918d34bcf4c522f13f0c56291313d8de6d89ad3ecd)
(pk 9 26 0x4fe6bac1f0aae529fd01f32a59fee5306fd07f09cfb59f015ae8ac8e52c62ab956ac18650b2911d266ec4dfeb2cccf9501a2da7ca889fec97b99cac0a6effa1affa55b6a588966c19160663caf78652eea5071ca0ba73fd160f8d7b99ef92992d849fcd3969c56e2194ad279c56a5d4573c44e7ddd4e6e1586c985c8a218d19da538f7994bbe19fb8293cd2fd051a8a2109bcd4d33629582ec6a40e3bcbf1a2e8515fa9239162b4bccd5694e196effa7efb94abf534ba5362dd92295bde59be1ad6630a50931cb19e18a02f707dfe6b81f0baeac92585d7a34a67a6f33bc6ffa05d3f37ccc7a6d60d9d80e03ddd4eff02b0d4e0fb194e0b83b39861783f141a96978a5df7bbf593a73a35a15d968a9a431bbcce2c3f53ccc38abb8d6149e9dcb0d66bcb1794ef5ef2471af979119b26b65e6d6ba9c1c8a665fae94eff1aca6798bfb8d75dc6e9da941b860724765ef319fe80ad745634ecfb98160de5afc96e2dda56c4860360c44a4c235c98b93e9784c71330dc11b75e69f09fe9facf0a68bfd6986d8b9f5d37d8c9f3f442c32eee6b84cd36df72ee52cfa284c3e3f9ae552bbb)))
(pk 6 19 0x7ebf5ccdbd7798be42e39c42615cfeda8b299fbeb0e5dc7e34f7c699dc69958770833321d9cef0bcb19cd343f290ec692ce394cfe0f6952b685d0e1abf15bcc779f)))
(br 108
(br 113
(pk 5 10 0x5b323a340b0d670ce472cc4ffd04f79ac0b820d0f)
(br 99
(pk 8 26 0x2c869452687669e99757a24d67034979e05fea28be376dd832f59cff2f6a46c2012ab61207bd28f9ee4a7fbf5f47d07e3581077e7bf5918e64a22c7c621cc2d7b6ec19fe6044189e325bec8cee7e54e3c6552c245a1f8597b6eeb31816cd654a25b2b59d84673215b0f3e4fd7d2fa6cf70d6491e12e60a5905e0ef325bfd754116b0c563325499fcfa5d668ee873288b1a7d5b9c7b5)
(pk 9 33 0x1fe7c4fe07358b7a414c09ef2c7ff19afc5f363fcb5ff3dcef962b098eeb516f64240b4f379cddf8ff32815cd80cabb669b7fdf116fd48f798ae673dd8cef411d71d2d118be2b72bb27f905d97f01e2d7e3f9c76f20c522835366f3120863d6161cad60868ca314f3ac161ababcd868a72031dc2b1afde1f8651a77850ca268ec6796689c77106fe92c65f31ae329c73b8e3e48446b995ff9b0cbee0581c0b6180d9ad10f03dfe22fd2192e0a3b3023e97c153613d14ff0f7e8680c7d38ece32fd872070530231116547732bfacd17d14baf2f360bf8e1a60703b64b452cd1137c75b02c5bcc650587511b94566f01dfe36a6dae7f45c25a09b66acdc7278bebf37904ee43137fa397faf4046064a1fe71fdcde7f12aae07e54b70b3696cc4effb20b384a65056c38b383b5f63290ece33a0e4796c5a32bec71d9c7bb8ffa8b055e05f425f32df3462df1121c8bef7fc16bab44cf7b9c7379c5e6ff3ecae77cb5ff3605e9b8abab243b17)))
(br 99
(br 152
(br 118
(pk 8 23 0x2ee5313f64630b8929c727a297753769eec31ac950e55c249e8b7e20a982d844ae987be16c5954128b0cabb2b023657d51f2ea0f3eb2a1d14c2d14c0947c24abab4256f9b8a3eb23584ac09ccab8d6b6fa1c772781cd738e88c343a8a590d6a6aa55d4d09e786b8e9fe877ba29c70393ca3e29ebe0f09eb85509e60476efd713f2ea1d95412fdac1e64513e8eec979965150e6bb197727a9368ddd987659c72781d15ee51f31849659c05a9949f43486594519b7)
(pk 9 32 0x3899cad116d826c5ee174f21672d9e9adca6fd20b5c83877c29830e5dc7e295dc2977f5184cb862ae2507111e16b02c9ec3052cf3c9632bfc21e09964bed776be4bdea733d30fc1f3cb358628a632a0974867927bf50e5929ef04ab68708a14998c0e3761b9e1d764d72aeef71c29572e3446b269e9b9e7d116cda43ea90b215f8254e3cff1696cce6b1903a1c3f654683a329e9b9fd700e6b96de6e79fe6b27929c7dd0799adf366a503879654c9fe07c30bfcf0959c33f5b2cdab29c7258ca0a53872b43f13d140e6729894ff35fd427c3974e7c55e9ad0fc0e61974840e8a5b35b6cb363be1e25a8f78c312cb279be65522ee8778da25b7644a8b2ca652a72ca93210e84bcdbe4112b5c0e6b2950e537aa9a5b3581d9ce3ebefd349af8f4d64d2aec7c870cb6d43926a404bd0ca0f87a88bdc25f039c73342550ecad10a98d6106ceaeffa75ca685f0a3f3443ccda7ad04a9c7526703cba83c0f526504a96c9350ec0e6b32251aaa0ff4f5dc0f1b2cf12e834bbb41a83be6175aee78aea66dd9517e9778a526273cc2a677))
(br 107
(br 182
(pk 8 27 0x3e9bf2acc271c2ff71f7bc86fd2eea46e05eee7fa942c5605875af957735abe908dce2cd15b0c0e5b7ea58d1b1b55698435ac331578264d94d79506b91fe5b5f95a2d211b8c9ca9914def70bc0e7d2b5771cc69c7293fc859c38b39490cd6bdd752b4e6d2fd299f414731a2b56ce485b103bbf94275cdca42173fcb65ac1157071b9c7299bce79e4b1c944ad5d497f5a3721bf4b634f7336f83768b66bd4fc1ae99956f02b194dbb94aa4168de53f834e4e6072b1495a41e555c5fa8ec40599175ccabb94b6bbf3cc22e65)
(br 171
(pk 4 10 0x459335d6af325e45fe9adb59a55)
(br 153
(pk 4 10 0x177fa634bce39081d6ad16d4ab)
(br 177
(pk 8 24 0x33cea0bad35afd7a92f3586b865425b0e985ff77258831aede837a67414ff7aee8148b199c4a2d899d08ca6ec657a83a35952b5bba2085f4d1f25e7f85dd735a5699d6dc702266165eb8464b0971088bdb12eaad2edfe43b6183775d1ae106fd2e94f9875ccabb5aafddedd28b5c9e35d9cfac97ab44b6525d38fa449a672d8ca6b504ad6891656bebf8677a1a1d60c165edd7f4ba87696710ba099c335694d4a42bf6979e1866960a42329c81da5e65ddc72d22dde590bcad0b86bd5058632ed)
(pk 9 30 0x2d878d6a7d3a7b4495a725967455ce6ce85908d9fabf8d29820dafb5dfa29333791576c67a81c253b7e4666337b5f41765be0a3a02ed16849d30836be37ce4d7c1468b5ae1d3f93e5b0d7e5b729a549d92dc1329ea4b931992f689e29d868666f8ac90ebfc5aef865bf75c3a42106526f0396c14fefdf332435ac42df092fc166f278490cd7bb28a4da76b2a0ab634ee5977cbc733ef78e52994b99943725b5c16e407eee32c12ee1aff06753e5ddcd70d6b10d23997aca14ca6081dfc5eddc297516ca4a6ebb2a3282d77773390c6e074246817bc44865d6eccefa03cec4e8f96e82f07c35fe6a037bea5dcf5930ee1bccbb97715a26598de66b8a07c7fef9987addc68ca56841a76d272e4d090598c05dddba9d93abf05691964c1a5dd3ca49d055f8cad3862d799bff62c7f32f1be196fc2f7657b7796da525962c979a3fcccbfd7ce5a5e68a5dd2f050496d7e2d213e8740e0ad2f36d19faae9c7)))))
(pk 8 27 0x38e32aece20f15842bf18c862829ac556b9fef7a7398dc53995c954cc52183e197d3148b9b4c5ef4e6b392efbe2f7ddae0f9607dbf844b6bdd873d2f6b2a5b43b4a94d622e1dee12436f4e44ab5c1e35f7ed4f721c03dbbf243143aa682aeef7b51c50eaa43dd83dc714c2d9e2b3414e448c84b51724f09ad169b43ce2123169969ca77f9c75d95862f33bc12fcb6ba9c41ea692f1882aee34328bcd2da32b083ce2317d1b5c4e774610fa1dee0a2b19daea53938b9444a4773fdd70bc34a67d07957bcf75d8ee2b01d55773588baeddfd)))
(br 122
(br 183
(pk 8 28 0x1cbb8cb65c6c933dff13765f115a2df688c2b2d4104c1ba54a841b87a6cfb3a462d459dc3b908ae5d52a08b6fc0d6b2ea95f6962d2d85349a50bf98c5f84189936631b9fc1c82730ec3a81cd6e55296484573f91e63f701e3b9c7c175becc6d2960a224ef957e0775c565d191b9fda2de34cf57f2ea1d8ee44614dc7a46ddc626679719a5b7dcf8e5a29dcdb41c09a118c1d11869ee572f9a70dd456c31da869591db7b8e539953dce7238fae3bf84c72d60ddafec35a18d0ea0f9f59c7f7de0c074d9f62db5bf50ed7e130d22ff)
(br 190
(pk 8 29 0x1754e0a4bdeefb6d04cccbe4a3eecb442ed34b3e9fc598cc0fc3cf2df5b868cc3e437c72ead30b31a82d89fcdc0f5d7066c4d3eb095f794c040660f9415ee173f86e35775e044fd7cff4c1a32aeeca90a5cab03bb5d659b005f5336966f53f2b1f764eb35d2387cd3394dc5988c777eb9eb6d7bb069617adc771659b2b432dd44be50749afc119cab33f869360bcdd8f89fb02167b2ce1c83dae1a561a3e1e66c5b9d95ac93e98160dc7067b5c35d973ff1c726d7e078ddbe605f696ff99d831a2b5dc5b6b9c4ea31828ee0703c699b1d456ffbf4894aa72585e569c50794fe2ee1592b613b1b4ebbdfbdc07fe04cdaef4d20b18267f0d71c3ae91c52affe53835c72b3d5773ba9)
(pk 9 35 0x3dc7e9bea59fdbed88a6be8d344b30f828cc0d7ffd369fc1f9d9d70d07d2d7e7987609c116d8c431629efd7714a17e5f660dfc373344a99e1348f3f5bd167903e37cb2e323c1f04da479c73fb1853077c03ed7229a42fb7c4b65c6356a47b7cde3376748fe5fd4fdf688cb74a539c77f8a5b4ff38e571c75385931d738ea55a91e8bce8e3ddc2e678c69d1fdfe0a076b44b59a2d05fa7fa6c37ed293c4c6d15292f19b49360af7099dcd70b369a5bf5ac7aaee7f3182a96be6cb25f6d9a4c75378f752569cd26c93ae85a7e3a875a54e9d8cefe33ed4e5c703c8b62324e232b2ff55387c38c0b4d3783df11c7fb3d64d9229f8ca22e5074580e39432c1fe2d37d69d3476fb45b5f295b80ef2f7190e80e1e2203ad908a5bcb8da2290a4b636915efc8f2fc268edfa325c6d1079c8745753b4909773790b4cb10bfef9f121194538cb4d75e3b4eda6945dc1c656888b7d165defc1417fb8d3a57dbf5a4ee25a2c598bce6527938f7735a5c672594fe698aed12eead69529b9ee75a9d86ee5fa71c53bebec3c5dd659e38e5704c3eff0284d774d96ada3bb5ae8e394e1f2b)))
(pk 9 26 0x3eb715d3bae6bb72da95d7159ac77689fe5307e1df64bbba2c132633c0c3465169c42f7e81efd258994c24d643b19fa5d0a8765d54832cb09ddc17accba85e523f3c9773c9903dc74d853137e8e38ee0fbf54869bf44c0e9b159fe4f35cc2e5318c26e7f2ebdd2cadebb2a2dad51661ebaae1dcebaeffeee1b906ee5a38eaa3784cc2e39fe5527936241bddc77396b0c2b67702ff72db8e16cf930e46d889b373ddcc6626e095a26d172c8b7255031852c74e61bb9655fa49ffcf4cebac8aa9b01bdc032d1fa77538b56cfd6b2b4681f1fd4815777301f07372ee6b93c562d82147f5d975c067f145cc734f03e6e03efdc2ff80ce68b6bbddc834d726c530564595dc73521aa7e53f59d275b293c77c72895a53aa9c42e69930390ca6e5178e5d64794c86df7b9a6218bccafea093664ca4a0a4ca4aff9fe1a09fb6552693298c57096ee2cad87f840fb8e7c721a760ab53915c0c019b285e6f6f90cb3257fd8338888694d646041aa5ef84ff55c71c3c71d77194ff27868b2665690ff471c1f8700dae091950536539d4d6fa297dcd73fdb1458ace21760c5a722241526b7fca632931cc2611d29b67))))))
(pk 0 0 0x0))))))))))
(br 160
(br 121
(br 133
(pk 0 0 0x0)
(br 184
(pk 0 0 0x0)
(br 164
(pk 0 0 0x0)
(br 120
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 153
(pk 0 0 0x0)
(br 100
(pk 0 0 0x0)
(br 136
(br 149
(br 129
(pk 7 27 0x3eb9da80d46d983e5b37b757e432cc87c1a5c5a6acf9640f2f9ca5ad95768a298d6e7f51a9c5af1baebf30cb9bc5f0eb749e447b1c91bb1cd6b9203c3ae7a42272cd84b4fe90f5bb66517fdd70e80d833f8be3e99e4082b443a7f45224f399bf9e3bded462d53b543a2de92ae6f5d9476aeba981e4b53ad97f84cdad40f73278d)
(pk 9 30 0x102066c5c9655fa9da4a28ac2db27c7effaec2fecc96db1a5df5d6a4f2fca2db6975d2675a6f4b6e87ebe5e75e2bca34687643417b27c45d70f0ba538aedbaeb20294cfad203ad9bcf6a71893e7d05d73ca4c1edd0aad52ffa1c819576d965049e4f87a28b5952cd7a1ebaef37eb88af9f27e2cc6d2fd3793c3d7983edccd679fcb72aefd578693c25e0e8a03f5cbaa70debde33f5ed2c67513362cc1378a3a47d4f9f01d84def19ece5836929aecc09667d0f5ac38fa278287b4afcde66c1a5bc3ed81e4fcc2a61172671a9473e6e32d0bfb303c5a873b2abb48d4de7b5a93f46b6348d4bbd73aea65b518b4f6612243ed8e9d72c9951a69511667d1ecd4bd67378bba278a28f6168d8b02b3a6e3dd1834e6376937cbd8887cea04d8b49cdfa6f28cd4ce599f02a0f9020a7f69730f19d8b1b8d5fa6f519029fb70f6a2b74f90296a3531ec4776bfbcf8854f8ad86a8173c7bbb2792c740f17c3e7f1681ee40d0fdbd5))
(pk 9 41 0x18c0fef1c9fdab73bbc938a45b327a9c1ad9c7651d5728f119859c73c9ad85b23808fa1a7f64669bcd4647b24cee72df3c1ee9336390d7d95775c9ec95398cb78f916fc51c3cfa82f187a556ab75a4e4ced993ccddd8aa7b1d1ab85bc29c459527bfe2fbccfe3496aa1d73cb3338398c072d164ac1d9dbe2729313f43b9c598bb61e3963d7c5868734c56e76cd2422dc8f41eddb45f17385505fadd2a8dcd361a1c56672dbbd3e62022071505ab0a954fa253f8387b26c8ad87a43fc5dedb7394cab924d4a3a5badb629c50d2dda862f7612c8dcf6ef4f86d795e78c3a8e4bdc9a6b4d1f5358667b560af53a637f98dff935726432be8c741e61f6437f7b18adee07ac93a34def3e36766bf0d1d61d873a6493ad03b159bdee315b0af439a807ab1d0d0796658143d759fc92a31ffcf2496376a9a674cd578ebe048d3a14b5a386a8daa4ffb8adde966ffb092f13a65983a62637ba3c47b27441d07112b0eeb6acfef523cded521f667e4eb67c9f29f93ee990f462b77b44d5cbd278c051703a5cf99ed5a8e1e987cc2ae176cd5bb7b93fb33cd8d3681))
(pk 0 0 0x0)))))))))
(br 109
(br 162
(br 119
(pk 6 37 0xcfcdaa9d91e6c93cba2d0b4ac06198b8ddd745adc936dead762384823bd8f76d1ebcc6ac18be2d2784b44fe4e5b67eef61a1c7f152105b4936a74b09868aee7)
(br 163
(pk 7 31 0x6cc45ea336d8a3abeded21562b39a5cb1946668f8a7ec93981def6f168daafecc57d02bb0905ad5b6e6d9e51e2c57c40d1e9c57c57d9eb5391c60b38af5b62b6cd76d5ced9fb444a55417f79bdc341457)
(br 137
(pk 9 30 0x1263344a9554d5d23c5f78d6a74e58a6ec2ad3b5193daf9bda40cce36ce76691e9599fe48b5111c72d4d3d51ea725a7bf2a9fb5f0537a5ccaacac3f307a9627219779a076c33bf24df831d32eb6da7dc32fc36be595ea6782d6af777975edd69763499e7e4a00e5866979fa6c788ac57e5e52db39168d997759557673da8d1fdc6e4d0bead2ee833e93651f9b0c29def6421eb44f32dbadde3abfe33cf10f5f96e90c0edd92ec765c693029123bd10d7c6057310d0976de19f1da6e59bad13a6f18d5ced7ce70a78ebc5a1ebcc8fa719a1af386bd903b0ab24190cbadc642d99d6cb4f9656be9d98c5ad1694f1d0efe73303eefcfcb54f39dc9c4722f3e9ce4e17d4bfeeb147cf76f72ebf2d10d4a605e6aa4e72242936c47b2d87ccff7442b5c19ceeb4dd60c9cf372093db7816299af641d37d3cba38f66d9ef76126dd7923aea7b41778dd6a1385cd5d675e7e66051782f4f949c42eef7d2bda3ead8b759a78b549e57)
(br 165
(pk 6 28 0x23811e4db31763711db688d0e29fa9a5a0b447c947632822db11e8c4b9be8911296632a1dce176ab56db2e3476b7b59f823de823f7849cda54e96638748457)
(br 135
(br 171
(pk 4 8 0x1b33c44a16a939b238ca77b3c81)
(br 149
(pk 8 30 0x1edd633e9ceb4c65b68855c39bd978a7e48e74d755193cf178966d995fff0e99061566f696898e876347f6217be3a8343b9340b8b5d5f92e8f1893d96c5f117fcded2a0d9e33ca4d40cbd7678f16385c5244afd5a1c15274b863a9579995404a65d33df91e05d1f7e0420212f8e734b9af795e52ebb48c72fd38cfbbda1e3de7e453b2bdec74395a9fbd28abcb30884abe3b0c270b65efad18f54ef66dbbac6abc53c1178baf163c76233dcaedfc78bb252d23298cde5b3d9ad51b5f09ff2bb822cdde4f499e2d8946938b395d9096da25d3544936833b)
(pk 8 31 0xbb29960b7654e73b1da42ac9b7a96c4e2dd667373c1d29a0a98e0f8a6f10468dad1d49f792d482ae65942725ccca4b323ce64bdb85f5967971dea7617cc77794eaa9a363a1dd72bf2a09518fb15066add4b3320f662809bdb8d8305d4d26d27af6471a1e767ab3c73596477c7149cc757c75797c679128d4768c76a889dea7fe18ee61517c63cec96af679718584e05dbb90669f638beec95a47b56272ca595b8bbf160d2672538593dd633decca0cd8e4a4b0745b6e936c424ded219f2d6f41dd92ea33ac6f52176d6a8b2a72c2ac3a8668b29737fcb29e53a2fd4f629f6453b3355c9aa6e35377477f01d194d5fcd93d84b7198c63e95dabdce0ab796d86a368a04864b3aeee09aa2745b6a1)))
(pk 7 40 0x6d8ffab11c566c91e5b0477b4fa2d0e1259823ddbcd862b5356e17da47af4cf45ad5cd84088e6a6df704779b7854b68718ff20e8504727090234711ded3fa2d50db11c11ff275b3c2e9f13823ea85bee873f84ed3decc5788e35ef15e23f3823a798ecfce6d24da5a9c8457))))))
(br 113
(br 159
(pk 0 0 0x0)
(br 114
(pk 0 0 0x0)
(br 123
(pk 5 18 0xc88e61311143a090c4a53396d82d6acfd2c568a1303)
(br 119
(pk 1 0 0x1)
(br 175
(pk 8 32 0x11e75a17b1678e8cc9b15b48c19649b6117c67b7b31b1dd29be23323e4c32f0b5dad5754b9bca7b138cc875d69f2a76466f2894c6a739a0bb3465226905f39808ddc04a66da3c2dae3db66ca8be56b06229d19e1947471b666d8ad095a535ab186b859cf2adc4173d8d497bcc9d7382e2f2e93c23c78cab27b35865d678e82fa279ba4679b9c8818b5e4d198d28fffb0bcd2e748cdea9f89fb9c9dcfcf373bdcd3bacfc9b4b98d6cc19c4ff88f178587c8a7b105f0c52fd3335ad498d771ee78179f99560dd968974f6de5aee8b5179ad190ce19bd6c6f6cc79e7ec61d222937489aea34736ca9f8bad34733ca3bdb06214d83a562e51ce232c194c566a240f4a9fe253fa284d0e1a9f)
(br 71
(pk 8 34 0x238cfd6b0e327f805af84c009135ccf1585615b3f210769d9a3575cf99e5d27bec25b13fe950f4328ac8af96c49efb75d2a42725683e47a4db2a5990ca560af5a27f4509b6b34e21a8708fb61879e9538a9cb63292f5e8493cf13fda27f450f4261a876d08fee08e00a5c24561e84d4a83823db8a0ca54a5683032e9c5d1f330926c9efb00d094a8f40e370574a9959ad16d053fa286a1c238b83a74a98697b4964b652acf5b9ed3e73fdc6a52a146e152ebec9b12f3bad7a727f450d68b6a1c1d11c2747)
(pk 9 32 0x19a0081b9e0a3dc0c685bf726cf632a7d98063a0042c65213f8accda567c331e84cd2044d416334a93c15f6d8a1e7c379c3f3854e56bec5f3968987ae956b80100384e7a5448fb8b6e00e01003b56ea7054d85cfec31580c657b87a0d11d4a8cfbf22a681783329fe2fd2aa37d8163d295172955b090193d952e936b738a1c261abd456d08fcfb628c02cbcf60a133fa4c2ec31587acd53b9ccda54611ad2ad16d3fa284c350ed7cfc0d11c1a0133ccab3fa54b7252951e84c0095cb802e954bd86370af39cf4e6b9081cf673e92e94af994a92bf2fb26c05d2beed15eb689e23a1c0c88e9f1ab3f5f2c6fc889fe0a88db38a28353afe7c3f2e99e7ba5f9aac336959f3c5651bc5c91c4fd2b86e78cb9357a8ab71b9c42afcbeda2da875b17e0311c6808ea40c4ae74f88b3f53a236cdfc52b3e242747)))))))
(br 176
(br 122
(pk 8 39 0x33f039cd4187db6779f4df490667ef4dd6158bc39edb889733b701e8fdc3acbceb310da17db8a45fdcf138bc69da4c3a59c34500b346db6804008fcdb6b5e34ec0eef35c35acfc03de05d733db17bed18a280465ecfc02596be2533dfc5bed1d5dc3f5d12e01290585400ed79a766b8ccfeef13424f40426b3f009094dafaeee233f21d88b946de2b870ef009bccc3adba731dab6aa8e2700236c026f1cd1f12b2f8707cb333d4d3ebccb2b45b5aa271597468ca9f1b82a5bd5161eb9c81)
(br 114
(pk 7 27 0xd567d397ea651c8b68ac195fc48099ec396a7a3f3a5c7faf28eeb473d4f47739f4560fb6d5e0b8b1d716afb71cea7ecb72b8e705f7faaa76da1c4e7d4b80dd622a3f7a7c9686af8afe8b3f4ecf17986a2bdc3d)
(br 130
(pk 8 27 0xaf73abebb2ea2da2bf21a7678b0b6df6f3450d6abdc3d08e45b546a33f6d0ec3f3e8745779cab396cd2e7141779ae6c49ce67d38f090a757083f33cd4512f953b605c3b36f7658a7961467bf28bf70748f19b74e46b9fe0b13edb4f384ef5296be5941d8b7dbcd3b19b2af1945268a3d39da41f669c5044ebb9bcfa39a7604e777cf897aaeb9f63a71739aecd03886fa73d39abafa5da2174f9cf5d2a31)
(br 98
(pk 8 43 0x56a462015aa2a58d5ea2745b9d043ef0cae15459470e2e3f76482ba23315b9cfe0e80514a215fbd842b9888e0c59a01129f52e9642f578d6a8b13b9c2dab0443a0733c846e97779f72d9ac96ac6b4e05f3abe0ae47c3855f93fb934666f82dd6490f4e006f4e91fb9f4cb2b45860b0fce2d58ac2f05668018a9f7d8dc4e96977a8c43516e7cfc57d0201c7f67abef88496d866418fe14fca5926b0add0ed91d7aeb05fb3ad1b357c670457efc7f8bf57fedab778857e37697db3c57fd592c8ec225da19eaf8afc17db08cf9d9f8c4811b357d0c569d9e2f3450d7bea8da3a8d899d58dcd5f3b44bd6ada27d2b09d9e2383a4a33c2a6f19a904e3c5bcba1d1285f6ac823e5416e7b651b44751327dc6d11dee0b73db294516573fc11c681c852db3092059fb55b63d)
(br 82
(pk 8 34 0x2757c57c2b8e9ae7fa4d16121fea96c57fac192bc38afed4ecf168b3f798ac35ee1c5b704a4533e014533f0d75fa4de35aa3c8622a9f84d7da232f1c32246cd1fa4d23a532cbe497b67d1907fa4969e393a7c36667a93c87e7197aa7f9b6d575a7c65e57cfc5afb49a7d9592e33f73b24288cba2b05f333f25048943ad423f38bf2f761bd45a9722e4abec330edd6b5096ecff8b4a94a94adf883aaafaddf63f892dbdc359fa2f3845abeffab3440768f2952b799ca235a94addb749db68b4eca6a768b24fefb2cad7dd6bf5ab08ac9789474d999b9cff0aadc35eed5b55b4571e9ce811d60131)
(br 74
(pk 8 30 0x53616dd2a605d6b26add7a11cdb1980444a202fc34abfe221abd5b944239034736cc42fc56823a1793af55b94c75289653e52eb11c86ef4b2051425b315f5657c188a489c8f4b29f29bdc349c2df79f79828012b9fd25400f8c0067cff0bb3575d6479bd4d7a8adff450e83b16314b09739021e81d11c9c09ffea3be39ff73917995a3752b53899a48c5a110bf58a26f15c953d7c678c5117134a93e7f15d5fbb0e05256950f5927fb0985446bf4a82afd924e9bc5a7f43becbada3112f38bba56c9ab578d7a216d5a85ecd4b8073f)
(pk 8 30 0x29a54238021ab75ea973ebac5ef8e7fa7e955b9c802604cd8916c46d4a55cc2a2d9894a9649dab2be295d95951399b1affdcf14a910073f002cfc8acfe95db14aea8472be6b802316db3f11510aeef27c02d167e962b457393ad99021de3a6a2ba2926439f83a563fd4cc2e444722891bb39d644f4abdc14695c22215047004234add847562732ab2128d7a54239aa65118c48113d38e711d6a00a95876e7864015306a9535002a547e03b739aa25106e4d2cd2eda535bb95b097ab4a88a9ad135494a57adeebd5bbbc348143b6d538c5ab0688e008542e27526aabfd729513b9ecfce4346952959653291d6d0d0aaf45718847023a9c34e4576c541a58eead6e8af719b27295cfc52b9faedaa5115f67d7295db2c9023d)))))))
(br 183
(br 158
(pk 0 0 0x0)
(br 122
(br 99
(pk 0 0 0x0)
(br 85
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 159
(pk 0 0 0x0)
(br 129
(pk 0 0 0x0)
(br 111
(pk 0 0 0x0)
(br 123
(pk 0 0 0x0)
(br 181
(pk 0 0 0x0)
(br 164
(pk 0 0 0x0)
(br 133
(br 93
(pk 5 14 0x593fd2e59a7693cfca546f3378ac5998e2b81e28de534d85fdb)
(pk 9 31 0xa4f75ffa8b6d69645affa231d4adf7692cdff4b98d7ab739a234ec5f16d676c97397dbfd265a8e81f1b77fb5925b178fbe055ec336d08b5760e4b80ec68edfcda0fbea5ddbde29ff8e30eb8098c1d7fb9ebb36859b6e2c8c730f94e8c56886f118f6cacef14ed5a983a9f81d954466dd79d32d99ebf1ff238d1f131495a8314966f468f87c9794c7e1f90fbe3b4326ad4fa2f8ca768762dd48ac5ac917c26935feda835e9fe21f72cbecb634f7146fc3a0bdfe5b3fd3863f7f316ea31c8df531bad0628a375c265c6f33faf514ffff9d732a7476536f349b54cba7f9fdb6eb05e3a84ca69d9bd7aa0cad36ae90ecff57bf8adeb19a915de62fc68e3098eaff8b4666f0399e07e5dd6fba71d6757a6318ff465d03bedd6678aef309ec425dfedb6e6792fb6f3f72dc5f7d31cc75dd0ae13428094437681c0fd18ff7f1ea1f2b14ed9bfbc3febc06e78be2b6e98cde433994dc58e5bb6cb20b194d8630cf78ea72b76487de65d03f4e2b9fd46597b9ee97218acbaa337b49362f98cfbb628f6d441af73fa8cde2b4ec67cf349bd15e67f6e8cd5edb15d8e15dfe3bc9db187cd898e8cbaf7799367f73c8b4e7f886ddb65f8e3446fb453f95ce4b2e6389fe4f3f))
(pk 0 0 0x0)))))))))))
(br 159
(pk 6 27 0x26c072219f580f473c4620a9bc179dde7bd7b5600c7414c35efea311cbf11d475b6d91e08e08f7f91bfeef75c6578cc709210eb49ae7f15c623411c942696cfc16a7)
(br 163
(pk 6 29 0x13637a6ca61f2cbbcfa6117bae9d86e7e14a0ed4ef6ca7b516cc482ff79804d701f0084fb75d36c7e4831745eb51aaedf632a5a5def1400b1c1456d589d471ba2dce25)
(br 135
(pk 7 23 0x4b4e179c25a328fb135a05e4b3b13c9dfc2fbfcb618e16fdb419bffb57b44132c570c76782a592efc4e332f79cf16d51bf2154d97e2743084d8cb4d9fd46157d8ccffef2bcd773c102c4a678aefb4b05415feacfb129fe5b0921b6b4457096beec252b)
(pk 9 35 0x3093a9dbcdb4f151c44310388a7186b9f92061af5de332749b74e6f2d53c1b5ea30e628368e458a829bdf9e72bca3e770251dceebbf9b4b65618faf2543531f79de15fecde4f3269de6da7f4ba8c2a789b68ee715ec46d5bd588e0bf2fcdfed2eb56179bac4764993deda3353abcff6eb561a4f2b8e908498e0b14e63821a152131db60bf52baf36d82c64e59f99fa7ca609f419ec75271dd647dabd13f767f8cb6c5b12eb8e6167d0bdf66798e5d9cc71ebb61b702f6c2e332d9f48549c4ae3a6556d128f3f79b0c8f64a9c6611da4bb2bbfa5c36deaa769f55e901778ccba6b48f67ebd10bf8afb87fa736892d9bc2f7da5d461a52152131e2a4c0e0182d7eaf2bc3e15c4221a32d9cf74ccf2a7f16bc2d73c0c036491e6c99b15c5bf7db1b74d3e7e05ebccc9f631cd844564da6421d37630ed89499bc15074d8bf1a0b476d2dd39a5dafa766b57a1102f6e8c5723cc612679fe6f79a0a9c9e7f31c742bdcd852fb4840e1d4985444c7b50f738f5fdb847527f9cc5f4ec8f389880fdd958040479f4590b3f6acc78a15251952cd7))))))
(br 190
(br 122
(pk 7 25 0x5ba9379cb62171bf3f7d4b92fff6699b37af933c6617db01aa769ae131999e9da9c2c77acb88fff3c1aa526bf35cdedb66b1c348d29da33066c7173f84d9a712c8b2fa6ba98521a679776ce2cff0c0e015d8c9cc3d45b9c6e9f)
(br 114
(pk 7 36 0x4f15fa6a939ecda4d737bad9f8bb7e579582a9df90ae52cf14e69b148e173fce239d1c842ba8ecfd7e17389fe6b8accc978affaea857c2becf37bfa9cff117c713966a5f6bb9ae9721a762b898d557d7a5984cc61715fc219eaf9cd7e7f8adf929c2b718c69ef8eeb57a8c3aa52e33e715f9f79a286bdc0d9a9f5da05c3e667f33d772caf315c0e713ae7fdda2c365ecd008dc3d)
(br 98
(pk 9 32 0x2be27a8c09ecd3b53a4c9ec3d541689e2fe9f79bd49b697b868471093607008663d01cd2569fa544bca565c1f49a9c2af513a2dab6dc5228d588fb608e3ac341210382db2b9ed50d099ee01312950cfa57f229fa8cf1052eaf42afb0995f1e305b0da4def88d4b35e9cd2ef3411d7f4504f4a8f4a551671116ad6e5691e535ea7ccc4a0ea6c35951bc14fe590d11dee6da92df385300af4560b0f1c53f6e34b9cc249ea368b0d1435260af3458943d738dd4aa7f3f0b2011de01002167d32ca1f0bb5f618ac00c50bc00cb85d805373e2dc0262354587ae72286a4d76971888e028adfb6911ca62762dde08e533fdcecfe0b2f0b81c25a229f9cd46429f059fd152e13270024a11c6a1db2a7134f3bd516246a726c4a12417f2181cb67fb09cc85460b4fbbc268bab1cf6ebb0aaea352cc164373d142546a696cff03b650985d9fbbcddaa6a81ddea7378ba7f2b26dba433fc453eafed084cd16732b52e61b69ccb2a79f6eb34226214fbaf4664e7a88fa357c7a8059ad113a2ccfcfc51abe7f15ffbd515f15ff5389fe59462335393cfecfd866e053dfed164fa54fb458d17a238cd142e9da8c0e7027f848dda28b6a8f451abe4deac2657)
(br 74
(pk 8 29 0x2b915b1888e4f5dcd73f8ac11e2894ff047a3823f390475ab6cc25dec20b0993e42eb09966cd17d2e63390a80409c9e0b475df3b445757c00434c577454f89dce354583fb61b6011aeb0ab5346667a28dde60a322b8d5162fc033e5d88e0d270e2015d89c4dce0501d265757dab4d800ed3988bcc62a389d14db0bb562751d157e1a9b0b601bb0ae9ec305159fcd71a8dd16e712e7e17f1665869d8ebdc354713f5f2eb27aec752988e31aca28be479cb082db30967edb1e8662b02dae0a4567fce215d6be67fe63cf3f1e8c66a1a895d9e3bf39d3c35070ac73938d53c74632ee2ddcbb6d9158ec9a024ccd733f45cecbad149b6c862a6ccfc9e5718cd703849fe5db37d635c0e9f77e5695)
(pk 9 29 0x725f0fb0103b06bd1d7ed2e3225147f1a9d95a5407c0257ce7a55ab4b89709f6337a6ec0ed2acfc7a09d65b65fabe2be2b97c010470e7e0d7dbc34a892a2461343a313539a7ca9df16022be26e95295db2951ee1114eacff9e6dc980152a9312373c6fb28017261656ec8ac2a6272302f4aeafa8f91adbccfe1a1ebdc6211c45d95dc9eef53bfe1d0c42e7b897fce43aa77780548bb00874845745a8e32377386705aa0ff337dfb8d7e72793b0a138f4f74548e0515a8f848a2432e7c589e6ba8da2c22b758e8668b2b9b31584bfeeb67ea609bba54a467e01150729efe4210eccc3a70afb029fcae125b097acd5bb688574d9aa56af8fb7f1ff9c5768936cfde6a384c35143dd5800adb498ce6bf5dc248f4ec87df6d1576327153a2d05ce1e8ae2b0bb3f6adaa37310b)))))
(br 119
(pk 7 32 0x11c11f6823b7909ca831480bb788e067d958ca4e8be4e35623c1047db15c247ab777bdd86967f17a4e5215693c4f318c47fb73bb24e9e2de51506435191e6d2b6d8f5de426b84823bf9cedbeea74b4084988ebb194ff525b0913b5714261a0b183f70081a01e6c3ae23a28238f4e6723345949b93a6b93c25cdabc1696f715b9c261a2beab3f)
(br 197
(br 122
(pk 6 34 0x3ddb5f66f1995a33ded898eb716c6caa7dd9781d9fadc3ef3518049e1f85c97b0c1515161eb35aa2b0d51d2c8113b9c6e9f)
(br 114
(pk 7 36 0x7fd533d3d2c15f64240b75a2a7038cc27e4a0fd366e88085f7d137d673f7d1c51dde23ce328f9159ce0a4ea4534e647875d6a4a9e29db0da41416124f2bbe3abe3bd5f204d68558cd4ef8e598889d3b26c4a2b899fea35d486f37b8334f96551baccf03b0c1133d46070fedf7008dc35143d)
(br 92
(br 118
(pk 8 33 0x23a952da7c9c00ed2cccf75b62076187e967f3784c35f7dc11d0252a618079ebe48a1eb69fc810d73a7c239fe5ba3803a5423a8cff7396d1e255852a2fd9b25ce4e2251c740c166fc181600b67118a55469f277fcff00448a3a5403d2bcf747c9b099fc85b481738695a11d3eebaf07544ff95857d2a5b64897062b66944125b13f119567f87c86902e74f9f4af4f88e2e00423db8138188ef19a46eb27947da4dea321610f44fc241600abc54220da3b490a2c4aa30f49e134468a0b6ccfe966f09579b94aa2909fc262bb0c4af70f4e3cb26788b6bad7a7fbd4350ecad3eb9c815b99445fd826581346576be75a1751db4fe130d205ce7fea9aa0b1943c7554775ad8955f)
(br 116
(pk 9 29 0xe713e52aff2f936daca85fe7602c6fc0823d1993f104752a26d5f3add7d516f2a2d80c1d85fff94abae4515a23555fa75dceb4501a770801dfbec11cafa8fce8ab66f51a2368bbd2c9ea77fed566108e6157e55803e06e72fb180792f1afd9523da4e60768edf108e151902a744725477d2a0895cfeef6d88e3a52a11cafbff9a0641d15fbdb6c60e80ffe2bf7a5f1cf2fc4619aafbdfd35e99e38ead288d4f2acbdb55811c776551afd918a54beb617bad809ff2befe98dc89b7f109ec43de395f15f13cca7c37346ee78279efb6eb763ff5f23e23a4475ade0471d37f38a7e52ad8b9c261b1194a95f7f8afd38afe494aad94a95f4fe13bdd92be0e7fddf475e7b86dbada565992568abb936a7519fc3426876da7d205ce11caf9942e3a81dee0e81c0cff3ffb69d83bf17db4a7c4a0b4a83d15cfaf564af49eebc3295247798948f2ca5b51add3ef7057a9f49b3294a99a8e7d8cc97b01458cb14978456bb9fc3426e753b689)
(pk 9 42 0x2a0568c3d29bec0623801c92957f81a23f39cc6e52a66d2a5745bad0fd2652be66788894a55365115b6d3b1984d14fea70d739fedb2c0e88f6f5e074dbe95af0705452a4e22fb65eeb3fe3d22ab40ee7af4b295c19fc4a033e8dd6f9195f3e77b236300dc8238020cd2adb272f852adb272d97db4fe130d005081e8eb667f0f711ebd46590f4540e6f0475b21319c82397d2d3e27ea74094a82af5d60d9a7bd49c3add75a8b4464db5f33ca547abaa9af35dcff9607b4ae194ac522cf8ac4aa7099fc356ee76d204010b3af84825b056eb624f3fdd7099022b73abe13d144717c11c753e513789fa585f4fd2a31abe08ea540b57f66c347028dbe582a290911a3c5fa559799e52a9b6be5949794ac5842cf6befb05241a8df16cc91cff15c979651e8df4722abd7a0bea34cbc30e9d2a0e4eda7f09868aca2b74fbac4aa739613dc02e7120e4be75d7ae75f8296c96a7a3895070817ff278177194d3fca682f252db8c7f95dcf5e2df3d5f79bdc35143a124586e3179e267bde5bec14cbe2c562512e8f917922cb7525a28ac3f65e07330ce699baf9fe75b4aea852a0e158e9b32b9d69fe1f6953369fea82a2e876cd12b449b539fc3d098688b6902e73908e3fabe65)))
(br 99
(pk 8 32 0x3eebdb5d6c32c9c4af9fe13762f9158c0095f0b15f8219a715fdb1368411c9eef60dd6bf3fcfe51058022fb6e8c57e58e757dcc57f0b2a255a84d99a9cfe7d7598c568a1a4096a23a5b9fdc11cca1bc03771760b0e90a5bcddebb8946a2c591413160aa73e8caf3a5401cae956953bdcc6a3bad9783a4e6195cfada7f4b0d205ceb75e84aaf9b4f17e597bad9a4bc4e82a761a2c56204da571ae71989514475dcd407e0a4c154745a28ae7bd2a2b13a5902e7cfc7d8ce9515db45f88e813fc34fe96e7d5)
(br 178
(pk 9 45 0x14a8394df124d6182d3b6bf2db64f65e47a4cb6f703503944c62f8de9f2e9505a2d9794cd5c2bb6be5b2b8957753853962b67847cb0b96cdec3f30ac281ad2a91e29fcdb5d9c48f15c7a594a57d4261a17d774725ee728eaf857df61a1ea28ae6eff2950c7e66f15c1fd3aee4769b5e8570b1bc0f467fcb458a559ed99fefb6bef5055e94c9796515d863d2958a7f0d09b9ce7d1c561aabe4e1aa576db5f7abcc1d4da762523e5bdc6f23deac37bd196c147bd2a66bb8acfee70986a28fb96337abbdee82c30d3fb9c4abd0bdab475381caf9939dde135d486679c5e61a8aa715c3d15f277213d6ea9904fd55399697997c2f0b91da3c968abd4175bbc662bbdd9185dbc6fbb038ca36e5e12ca37bd5a57aeb61778954ed5a39cabcfe1a132be842bfcea730dfc262baeed7deaba90ccf798687a25da0bf2dde0b5382bbee5a9cfeda130bea9fe59434356a8ce8e4bcd5f566b9ed457c5402f4ab48ab6abcc8f0f511a8e678c74ed7d77965b0cc29fe51dee7f8859e49aaf413a60af37d8af14b289367a76d7c1f61af5aabba09269fe0a594fb16253f868ac2619e8ad9d2bea724bc4ee76dcfc57edc01)
(br 78
(br 130
(pk 5 21 0x52a4b35a55d6bcd920a0395894261a52b1479d2aff6eaee7f205b5ce4d8473ed5f)
(br 98
(pk 8 30 0x7f8ac2e076a89d164d916974a8c9d557c2deac982ba57c6039284e3d3244e23b9c3bfc60b53895ab119deaf99ecfd2c57fedee8114ab35ea515bb6c1c4e008d8eab9d5f0feafa04a711c00e7e23cd7f681c810980f2c7fc595f15fa76a95c11c9e27d2ba76629f684e9e09c4759a08ac2eef455e9bcff67e137b81c7126c0203d2a09e9567f2c11f9c11de340926075112993aa04d7ac296eb5ba250ab9d5f4e9ab4d33c9b73cfb82d16e33e3db840495013a4659b096c5757d54040b7fb35baa712a8de61a1e817d25b09fcd4e226f779fe516be13838adab4aad4011d)
(pk 9 29 0x13e44751ccd8d43ac181c6322532be171aa2397eaf8afb1802696d95f37d399feee13ddfe3688e4e2fad43fd4a90296334edd67e2735452baafa39cd5a86a2a9617d149c65f4ae7e33fa568e52bba1abfc6488e81630c96695cc92b45a55b3459fe253fb6af59524c47f1b9c73a9d2f54444eaf8cd966cfc238f7ae0756ac05cf60ca672c8fae8a0093ca3edd6cd95088024f0f505bac248c4fd92cfd7e7f9449bbb3190282430b87ee7b06eb45648be533911c01136af9fe39bb15f5115f3516f2a1fd5f255a84d805779f823f8c03b18747a2ec3d7bb3f75a66eccb6f330bfd162ba540c193ed2a13e952de7e8aa75b99a8a0a4dd1dba2b3f84c3592da67e012be2be4a51c5457db8df6baa8ea367ed2f37b86a2bad4aea8dd1d2d8d557c2b3f5d5e61a8af7499e466bbad79c2bfaa811a516c34ec662ba554e3d0b)))
(br 126
(pk 6 23 0xe4d964e8cf4cb2b9468f33d4e59525586c64b1e8671433c90cebc42cd8b05e3a8ec72d15ea9e3242ad8ae953fc4ee7205b401)
(br 135
(pk 6 30 0x2e8e1034702e584cffaaeb77854bdd882a063bf62eb9cbe20aec93d47db2b24840e53498c9cd950b937aae7afd7a4e96c46bcef2b8a20bbb2bc9465)
(pk 9 44 0x1aaef0f986fa710d659de0612eed84a2a6b62eb516f34525e2b649fe7d176e81dbb11191a87b9a32311cebeab68ef11db31a8a8b4b1984c57389b811d0208eb6256193c3d4568823f38ae8b098cedc1fe0c99b1a81b78649fb651be230ceccbe73e9a27fa85e45d525d39156e95738352272239b2de9cd833aea71ba9938193e97c0dbbb6379391e138f40eb51a8918eb4299e59cb2d90bcd168a7f09b684f8613bfc810d1e397ee3fe4ec34e66e54563ad515e894f70d099fd9526c85b481d51fe4d9fc342642da40bdd7a83de3341db48113e492cffdb03da5593af8c32703af44aca94414262b7b869fc85b481dd5bb9c23d784f1b30e82a9adb2749aeed575a33a55154e0e8332bfbc95099fc6ac952b0d08fd2a6aeef3417b9368abb3f86b568e52ab653867eeff02753b48ea828b54fc75af98dee4d89577965b5a829fc261a5115eeb25b48173adc2c799b6479bcc6a775e583a15ee6953a10351796570afde66a8867aa693a46ef64958577705cf7278a6d9f675ade5b399f5a5464bf7779445715b93545635c34a94a929fc34264db6902e708e652bc11c6b55ce052b8cd16968a25099cca6c21e82c5401)))))))))
(br 82
(br 135
(pk 0 0 0x0)
(br 159
(pk 0 0 0x0)
(br 133
(pk 4 12 0x4ded3f8ae7d099aecfc9e12a554ef7)
(br 179
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 173
(pk 0 0 0x0)
(br 137
(br 126
(pk 8 27 0x23cc7a584baa4d60e5b5f1b74ff688d3b3669eb4acd29b05fcc3afde5a763f04d7897ee14a71e8f72bd1815f75a5830fc2658ad6c2b094f1082ddc29f75865bcc970a4b88c66956cd6b9a553f0de4a9c447bad0c8af35f66cf0d5e66ad8c69e11f58a68a9d14f792a7d25e692c2b629d923891c8f53a3b4ede6d70aeb28f396126babda53b17813144a4dbcdd9694ec8bee48e5948a6659058b109144b88853d9e0fd2d169743b75bf26787aaf0958448c6d7fcc47ddcdb4b4f2587af35784852598caf263ccca59d7c3ce6916b2e2936bb8cf19f6bce69bf60dd60c891e82428270845cf4e0979d186419f95b56e92dc61db061132a659b08d1964223f39f08beeb5b1cd443242f34f5d859968a9f128be4db067d1d59180d4fcf39c8772daf47)
(br 117
(pk 7 19 0x1c75fe8f85eb0fd9ad8b068b3c49e278902d19f485f622549c2f7212af1e05d638d85e4fb3cb89759563cb3c6193f3985ae0eec4479c0b66696cd91c74178495c332accd6b81d0a12156f378c71a2f9f2f964f5a4b15d255e479eb3add693fdc4f79b06331c5b684b2849586669962b4ed86717a827339ae73ad8a35ffcbdd9a7d49927e6ff)
(pk 9 31 0xa4afa3176c4cf3027129947dd77a856af220963d0ff47a9a0bce5b34b3c971dd787e4f1d25c57b86028f2fc032ffc7960ec764b7e683747c8af7c31d6999ba12b64b2dfe04f3733fcfca83e70e7141ded847941afc745ec04e26ca46ecf322f9db2bf291c52822f8669abf5393cfb470ca5a9fae2fe9a9335a7f98d4e1947abd4ca722fb9c49e7d9f06504b24347bae226919f45f299bb3ed727116fb0c9ea3be6bb92e9c8b127aa8d254ff476660ee192c8b12a7618bf14a30a73c2fa383347077cd2393a761945291d54e1ff5c4b32e29f0c076e5b5c69fca5ccf3ad2dbae9f2905190c892795ec3f35d8e93845aec8eca9778345e72cbdc4a2b1f207aa38dd3d91da27d03e444b7a4f2a796ca8955e2bca64e22cd12b238dd4e3f34b65a30468fee6bbac270a4ff2743089cebdd61f94c6e2f1fee227a9c6e1f20a5b23c64ff2bf6cb2bdd3b1f4ccd7590479649c23ff3776c646f2dd67f93dad09db64f738c8dc93713fdd71456e466c73db68f1985cc068cc053c9ce7a99a5fe57b8980ac8a0f6c8817b9090517ca58319ebbad3b45a7caec20748da853171151)))
(pk 0 0 0x0)))))))))
(br 122
(pk 6 42 0x75b6bf212d9bdafa7e4dab6ab44fa7654d4461d3ff6b4469ad61afc66cd37bac00c52db56d579b6667faa8ea32781d4aee6b8ae270526deea745a587a13205ce37)
(br 114
(pk 7 26 0xdffb8af3ef8e156679ee561ce7e28ca273ea5c152c2640966514eb9d163726cef0382f9cc575f95ff615c4fd2278b1ffd64c4fc90e6fe4a26c57d10a3dd42b0df977beca3b3c5640f3a8d4a9d5f7fc3d)
(br 157
(br 117
(pk 1 0 0x47)
(br 149
(pk 2 2 0x2bc9c47)
(br 123
(pk 6 30 0xde0ef9d755348f688cd16d173bcc4719b9eecbe2375f98dd6c1a830391e6f5208f7a08e650474d8693d773fa5a2909cb3f09)
(pk 9 42 0x224b30896ecb79bb2595afa76c94bbd5f68b19a8c1577278c65619e7ebb235f8d432b24de7e5128c26ec0e093aec1a114dd9c964f32f809439f89f9657c49d5f9fed36a1bbe26a093fec3760e1488dd8e92cac29e8f9fa8c56d949d3314c457ee796583613fce6522fa8884e734fa2e17733d726d7675d49e68a5326da5472cafd4e6a4e13c2e604a61f97d950bce787e518d4e67f8b8ca931827e5feb914634f226ca8ae465ed7c2f2751a767fbedc445bb195904a55a8976e72b06a2effa4ce63271113ee882ee7eb5f89d39cd6d40bcd7085647afdb10508f3a8cb2515dde79f8181f30c27f4e25776904c509f9c1d333e9676c0883b5f0969278bede5da3c96a2092b6e8578427db09fd4d2fabb84fce657acca695db25146e0afb4ede615a59987c9c48f05f9dea973e8963a8b3c67fbec15768f0caca37ffcf5824768b4bbef4886966f6d96511669cc0ed4b060ebe89d039c48f7daff0c1d29399c5f6dbf8a29169b06596c90526c0ec19f4defb247519994c9c32bb2939b44563312b2a516129a2c9b3fafa556eda408e7af6d91e1a8ad12788e15))))
(br 126
(pk 9 44 0x6caf1b094df61ad3833f6d6a6f618a3266d92d124fc67d6bef561a110fc433b3127c44fd4f3e49332ec96471b248f7e0564d73de317c75278d54effaed84e7ae1951f6d88a8c918e661a7392cb0622a3c8c679a64c1aad2625b3c8beea74234c9f39eee73c471bb2c968b0f718854ec974c126bd736c4d1081afd46097c542a74f3c6e7bb853f3a8ccd26b286942c373bb2bf96720d926199fc40933d7ce7212791efc947f75f9e33b3b3f6c617d446f4d8c8d7714254e18c0c4583e769288cad83334995678d4a32d8312f5c350335f5b28374df651f2311f3b28e9ec32cbe63be8e738185048c2afc844dcb69799bde339e9daeaf1b364a9ccc2f7a96c33af0cfcc03a33c5f945b75b127f34e2cbda20904bdd8638c8fd24d9e6135e6cc0c1356e599ad88156d118c9bdae571ff030c6b545765e609a9ff5df6450326c14d7136b616d3791a11eac69eaf2895d2a7f0d09b6902bd1b4573e7d57944b375d2e2466b4852601)
(br 204
(pk 9 34 0x5b03fa96d9bf54b6bf6899f161daf4f98d5f0b6afd1c1fd5fd527e186afa9765a43af55dcd782030b62bcdcc7aaef5eabe102afbff38b7649af161d1984a7d76a0dd696fe4d98c0acf57c3fb9cc65b57cadb457d02824351c264a2be650afd78af8afa938b6d36222f92d7640829fd644e63391915f9f35c264f092bad5d779868a4da1aec8be4db09134587ccd2328f85b233e403631bc9f97fff30ecc9febb48c69eeb779ea6d1b5e14ad959b7aa2381511d9ae751d2e966b9bc844e5b0901c53089b1500801c9fcb21f19ce39dbc767afa4d2562e00d49cf832705ebca683dd844af13b7ad4e6537112c9fb07de1be5990a7652f8fcddddc426f61bd42f49543b03a0abe285f14b7bcd8c7227ed7148cac182ed8bb2db6c662baf17d363ae4709155e6b8281e7c4beb9e5b6d992f085e5a9d7c3ce16d4dd986fc5213f99949e04f381dbb278a2ce419d6b5f30c76bb195f6073ef48acff37b2a3326ebc75ac20fb35b6f56192dae17886d465579fee78baa02ea25dbd5d6a448dba446696e9cdb30382755489188946bc5f3572a19632bd372cd9c5813e323d9526c6531a2d2adea511139258564f7a7c4ded9ab6a6b95e95)
(br 115
(pk 0 0 0x0)
(br 117
(pk 9 34 0x3bdd60393b354ec3f67dd7867af9f63a4f7995e6baeef33c57e256187e4f7d3bd83278509c240e4503ceccf0512b0bce2dee199d7eb2b9eb752ed84fa1d799ae2f35f04e67b2f27b0c75e41dba832855789d460759f84a6f731b0c718bc4f1265eff38f382f874e7af75b09d742b5a54a55fe3bdd6a77b878ef519b9fedc5b10ba8e0ba99d2a56c319516bb197a9f41cd6b69fc348108e2bcf80a3733db8c67b2f556323abb31bcd3b60f9c75b5cc6ec9d6a25597e1814d7d223e2c6fa319e26952dbed4721039ad6d7b8ac810d5e9fff23ae7d3ecca1940acd1d618acdef73ed9e0ec4a8cd8432a13c81c9b7023c7835387e7aa7847ad475b8df179068ecdecf1f63a934273313eea69d99d7071229c4b48ce283a32b5cd20f28f67b4b935766f318e9764e33c4984e3458d7c319f3d2a3af4a99efb0ca575a8076d15d054eb5cdc8ce91b0abdad51c810d6be173f9fed595f9613)
(br 137
(br 118
(pk 9 40 0xe8b8ac3066b4d37a2b490b9ce3c5673e32982e091363ae0cb307cf2534ab3079193cb64b0d77694ec3ac223cdce7994969e2f19be38966abfff81d5f32c3e497837b89fd78d2eb428ffe0cace789d46dc7ceeb521bbcc78d08c1f8fcc9b960b838a6147e1362eeb09e4e8aa564195bc8f21eb8611d73c0f2c9e246e219424b624795228ac8aaf52c919be703b05c2febb2a71e4451a113848cc56eb275e61d73b66710592a578033effe3aa5ba0af7075365360fd473fb9bd924db4908e717121d7993ce2fb13c283651713f3b443f7640ec0e0671110493da26c908e34bbace227ebf2dad4e444a6dd767cc27fd769974704e478e36cd8642bf13f26cb627e9964beb89ee24b876678c1cb0aeb11258f1179835794d9278c4bdd0edd77fc452549b03938a53f650138317b74cf38a081c9ee3c17ac8366a7d6595aeb95fe3388f92b9ce1d76f7654d1234955dda24f038ebecb62b1bd368b39ce7b4cb4bb47cc7897e8f2b92e0996d271126a3cde2b73fb8ebe9a3807229dc5170a48b8f51)
(br 116
(pk 9 36 0xdb75c4b4467826f3fe4d91d9fce94f8fcf3a3cb2866ff6ccfc9e2d9e1873b812765b447e33fed3b2d9a2c34b2b039862b37bc714039583b2da28a67c58339f33cb233c2ac97bd5afb0c9d479b2fb1b244960e7e41d9653ef048fc592b5f69fdb39e76d113b1d8ba716ccf0cf4783a2578e74df119923ad54e377794ce3df97ad35d95f8e311691f91d5b6565b0cded115befcc120f9d9786fe6d11d299c792c88cde902b246e045d564e94fbd9501d36f20c28def3c186639e9c9d67b2f697db440e09c0c8275a65963347e569f0ca6fef24a98c4d114ca9783048d4fce4db456c2fec5ae032ec88f98ca75a6f0a59fcf2dafb452540ec74c64bdb4fa763cd2c7456f537b66bf64b44c6fb33e2d6acaa9d14153c478dee730c0c8f6967bec5636ccb835a9839f1f96b89a35d6de35793c2448f17ee613dcb67c7654103e65e147985b2e460a6593f9c5e196b92c1c2739c5e243343b0ce29ae070bdf91cc9d9afb9f3fea7614f849ae0727b0deefb688502a585c63530b32f917db06df473dc17b6622cd5a965ea38e5abc4e19b3c4d82fe61d8b0ca6f0938baee3c96270730c97f79f2bd6a0e8923d954f0493da55e595afa76f525f996db13fd9267a2c0fde57)
(pk 9 31 0xde9b765ce09db6cd4e73b06b60aaf4f97ca4b293df157f3b4afcff35c849ea37da9a69478335ea4d962c0996e3c73f8d16b27789f8bcf5730f396c3af7e4af67ffc25e78e5966fb1c8eae9d7d382947d7a2c65978549525b182f9cebcd731ed875194d95f3e3a2bdbc1c60cd29e4794ce65b26e5983db764f1e199e07539b6a735d5ea32797d3e570c8cf0afb2a9ebc6f22632bf6c6f2be9ffe17c7e60e1d9e6d2a4db71e15d3c096181e5a5dc9a599fec97e5e3458bd3e57f3fb878cf1a13aede4b6babc97f665254ff6497cb2b0d4e296cae42f1ae5b411d49e59db0cf3be25783c51eee46f6db45baf32cd7ed2732c8db66a2d9b221278ebe5a8c3cebcb2b47c69e876457dc160c832553e1d30afa70974c9efde3b0145b36d88f1d7a5edd4103b3ad4951d390bec7ce2593c869c287dcb720e65)))
(pk 7 28 0xa2076a0afd164f37a76bb8adce323222f8577a9d6cb7af5dc11cae2b0b62383ad576d234d719823c50d4940e8123cc6d161a2cff5fa9c66bba766f129ae4f15b9c3474654b75c242d9bd49cd2025923d057625204664f7389d7aafbcc4d8041480768c8bebd5abae250d0961a5c5673318ca8b4b45205ce27f7)))))))))))))))))
(br 136
(br 129
(br 118
(pk 9 36 0xae0fcf0998a5afc2b8235207cf3cdcfee7365490f14cf81e161a2774586eb18bedaf81d891b404e04bc74b1d338de349ed3f835ecdade6579c68806621e74d6e3d345ee7f438591069e32d0deddcf03bddd7698a2dd5775d918442f6609826fe1eb9e074b058e07626f07bced2c97e8e93e5c3755b1f4e863cf13ba4de37af52c3d207b263f7c93ec7dc787bae39eb616d98a6ecaff8e9cf4fe0214819672e7fd9b3020345feab75ea2c8f379023d8f44b2bcfbcdee5fc110c4cbd0f79c93591ec3d0f9ee130f434f32e444b1af766adc261eb9c972e82924f2707a0fb9c752c8061ea5945d1f7393d2ad6ea514926f2045c9fd51b4344940bcc9f2b94b365936f77384d054c271267dd67f78da43d45059bc2eaa0764c7d4f8cfd941a9f0b6cce047a8ef8c17f983a5a7f16416534900d95169ec876e05a3c8ece3226918ffa94fa8f865524882c9f81d93c8da515c87516ce32c991c98b5f1dd69f2d9af5950e9241dc04c0911924ff8ebacb2cab23a88521f832fc3a162949f8c49acf48929e4b63ea6646de2973ba60ca60f5bce3cc09a42ce5264fb5)
(br 110
(pk 7 23 0x191af9c38f94da028ed6d4d78cf61d75cd513985542bbd83b3ef8b79d788c53930739ee5ada7c9c080c408ae131d7c7ae0ec38557e553261193063ac04a21669302e601a74326fd6c6eabbf4e9cf267f1be2305fa43cd297194f95434f5bf05c51542ae4ea7de02bd77785773634fa2b650d4f)
(br 104
(br 119
(pk 8 24 0xa7b70755a0516b70ebcc1c135507bee2d3ee8d3e47813da40bf8277687bd8937b0c80eba1e131efdc3d84d5b8edb321c2d46277fe0397c5ba73f9c0971bc657074810f79c0f61a1cf6d9c50261e8e8b4111ee89b2478bb0e7f2e3369c6c7dee921c0f3c0f71e38d78164760266c4fc16d9478163f9239e0f43f69cd3e47a8d0e7f192dbcc2216a7174aec05f55ad536f3cba8b15d3e47a8cf6a73697d3e47b7d3f87a29634560266ce6d9877483655998164663455b9b83e3c087e1)
(pk 9 35 0xd47b4d15d4ab3182f2b9135a05a3d921d3f92c4dceb7126a46881948814b5d5cf26434b910ece0244862b971b24718593838e5e3e164e727cf044b2fdda01e474f91e433225cab1d4238fb9e5c60716ce32984e3b3d1f2188ed2c990e351f7e82d9187803cb9364971bc7b30ae274b6f6736491e098e87a25a1dee7f647648798db323ce6a3098756e2b1d847a74178e35b7d89fbe385d3e1d055c7e90a4c8fe2a7b251118c7b43c4628a514930b55124079ba5ce6fb7c72192cf62483c1634d113226d3d80cba0aa3698a2a0db729e541681d6e2a3745696494c2edd0582f9f2fa08078408879020745875ce730583a3d19088988fd993a2add8507fe09378cba076043dd923cfe702dd7c763e8a554fcb3185ed992616c04cd874e649a4ea8410cc4d6c2cd17024e875ff0f5144a6317d84aad513f196973e9c8a550791e408aedd3e85cb32987a9feb06ed2c93d9e72df62fbac3c4aa73fa287584fa55ef))
(br 162
(pk 0 0 0x0)
(br 94
(pk 8 30 0x1756c9d327a636e3eaa5370106e1f262de903d8c3a0be176e6f1555707d0e6a8ccf8172e192a988b6633d874f2876460faf92c8ebd72f4161d0d5f20627dbad505e02a21895724975318f994b8ddff75c3f1656fba71526ac11bcaa7b2e829027f64a286f78b2035b8694dcc75ae8ca7c1f5d4a5050e1ea5df4314fb74323113399eca7ef207566acef52136a83c943ae627b1ec3fe27ba59ab135b117de130f5b373b682d91a5ce3299653e32dd5b8691)
(pk 9 30 0x32ab2a70553c624b2fc2ea8c623a23b4b64b7b73936de6e5279926a69a37a79381d317a94bac2a7f2dcb9ab1718d3a05feab209d3dd67fb712d48fe264a0992c0adfab2996d5496345e83b04ae15d6d9ac1bac142ed5b9c9b2a8967c0cb73349c2efd5f222efff91e73c72ab03b3c4f67f0f426310e9c0be2ffea8aad58a17df103b0e8c44affb65d98935b17dff5faf91b2f3b5473f55fa87da7f4f8ea8d6e5fd3be28a6ca9e24e7d4e1d9f2f20cd265701a9f89f1d0311edd7ba8c9e3164754fd956c5154e430a894894e23c8ac85859965bbf406f53194c86178a3cbf428f2266ca8a6e1ec9b69bd277fc133c9112ef67c274b1e97b0437dd148a65cb9b7ac7b1a3eb31388f79153eca9ec94dd01cf64a4ff7eac7b16640a5b2f21b4a5db56dce27629fdab39c26badaa7f457b9bc4c274f61b96838f4523c0b755b1f5f26f634f90b697033184fa7edd058df950a8be4482d59f310f))))))
(br 149
(br 117
(pk 8 29 0x73d143d857eef29d8f8be6f5e81fb62edf9b7149eeb336ef3fb756496f6070d0987abf30e29fdd64f18b0adccf1c5f0f3e99308a3e62c8dde734f94524c8f37c463a945a02a73fe160ec9316d840ec77b903a75b5143d4e6f134c32db1864c2f6b5eb9a49dbb18cd414dc93cfa7f7796c62eb411d42021ebb2d1ed2c62ef5db6c74538badbc8dd7597fc5f5dbb21dd98db602be59a2707db2ac99b3ca83389458373d8f9cce0426bfedd17d6a1d0583d76ab9d61af8a2b25b331817b4eb298799ae79a97bf6827d9f)
(br 111
(br 98
(pk 7 20 0xc8b42df7054b7781eda07fb8a8b39a16a182f2dc3d1e3bcb5bc16533690e5c29298ddd06a6efbb690d4e2a07dd82cdd5330c3734bfb73694a5cbbd87bd883e3ddb82c21cb0f5d7cd29c4c0fcbb7435ef1f205fde07e5cb30e3f444229e1e019e04933ab4a8d4e1d5bdb3088e8bfbe4fd3350b4a74d29a2647c1164530465ba1c70fb69f)
(br 105
(pk 5 19 0xf696b364a831d486b77228fa9548d4e7d5a9573ae6ad98a63a9741)
(pk 9 30 0x1106a9f5072e0ba59907afa063db6beed41d5aba6088193f363918df7a7b6ca9664755d948467d3e5ea4fa1af913f23c1db5bf00edc4f9968a1c74fdd7cbb201914f913f6462d34da4869e1ecc81e9cd884d2c449efd5dbdd3e622efae970cb1ecc439110d49665fdba9c9e4bb186e2a1aac9bdfa1aa9aae2afba0c43a1491c8678b5f7b87a5244f7e78a44cf7a30cb9b6af92c819d331f4f23d6a536cd4f041bc882e647403b76effc23f235383e9f227e1718b66ff90c979f5bb916f6c499268638e5b9e678b64473f1cddf716e8327e0832b672623684efedc224794da53ee78ea1da71876effa233987a0aa318a5ed8a729b721b441546e78c4e7cb29d3ee4bf4991eb325a4eef661badc44755da789e976a16188ba59320c93a621f175e53e2ea782634a607df5e6c90c53609e892791a5dba3d9ced44fd22ea1d119f592d27b1681cb60fbfebbda2834bc9b0d69646da26ef445486218a9db3ec532e3725f44a3ee798ce686110c566d27b7eb62b70f5c9b109e6f6e91e07f54f90231115d9b54d866eb510d874186a5c37fad334a77a018b8a6d7c7a21fbcb0f)))
(br 105
(pk 8 28 0x1f427ad5bf5cf023ae136bcb2c1df20ea3c44eb4ba0cf8b2478f92bdbc1d92a37ffce3db296cd52adba088c46e9673327d506eb2ca7d6e3a8785b054cabc3ce2596029f5ba0bac75336737fc5f29b93ae1b87e105f350a9483f24350aedfb9ed4e1317db2bf4811cf238d4b607a4dc86ff91ed45467d08faf1469cb72d0e648d65c16a9ebc6ac903889ca1c8fd99d7b72be7c354bdb27d4dff611a0dc2a09a1b0109ad94b335655ff6ebf462073eb08cf299725edc151a6d8794c0e888e3370f959349e6f4b99d5328b092efadd07b6ebd570dc9f3abacb68253b5)
(pk 9 34 0x6a7d3ac010587d0084d64d6473c85c826a97861cb74090cf71520c982bb43518cb8433eb356ec2a55e34820d1aaea1d6473c0c71ee792cdc37bb0375a083b0e5dfb8ead959a45a4c8f66732efae75a0a5cbe0ebf5054cf717d9a56be241c363023043f5b75a2d2c2e02deaaf84d416cc40dc976a25d405357581947c5f66802514153ac85b722fb0b06167d90c343597392cbdca44fca35e3aff60bc6243964f5b802fa451037a3acd435f93ebc41186e624bbab34017120800876dc11aeabd3797515a2a734d161727a58be625072e7ddb0034397578be4e8878f98cab965a4de9567d299cc4337610f9f2f5d70e83d2e4b83c017a94cb36d87218065a1aa5d49d74086a6e1aecc01a5d14cdb326b016caa717ce05830eb6d867dd72221ef564d96dc96344bcf85bf55e15325ebddd661805046e32c2af29966970aee86a00a4ce6fd194bb0a1d6ecf1167d6e1a8b93a13eb7db35af27af933ca20b49b741e15b5))))
(br 159
(pk 9 38 0x2dc6f5b8558918cc1ed507d6a72c90d749f7bcef1aac863b469eacda0eb565b1390c06af0b99edd3711290a24c0eb55d8d406526eb76ac864b2eacb755e711133c2fe67dabca5465d759ab7e6ae96884ed3355e234b54deb5446f5dad1f30b99e3d1f10ea4a91365ff159cfbd755bb34067d05b694c1e52c331b24b291e1ab3dfc4a49ea96c4e6adda496e6aed697985cd26a5b0190fdc3bc8b781e0ed2cd058922e6e8956ad5ed1ffcc14494e9d726276a8c96f6c4e8456c06c95791ebd0bbbc683205e59bbbcd5356880c45b30d5d0a8940352310ceac5d8f6bc5d2db75abb600d6fdd366a86e320b5d42e496cc2bf2d1396dad5a44eb719aec62f71157bae7c074632669b3a7f6d3784e6ac2bb5a8f5b6eb0aa7c92f7e712dfc6a075bbe25b649cbac1d7c4e5466307b71b240e68f923b66bf692d8aa7c26277dbcd6af787)
(br 119
(br 157
(pk 8 28 0xda86149173da46985d3bf6c969318cdce1e0b27a9c8f823da4a58f7e6066860f7d66bcde2db2709dc58417970ddc8d8beee9542ed5e4fb4d7c4e923575c41134aaf69d8c60e1a8bfb86e01cc8e53a82c8d92176e8eac21e05dec2caa55c92059242ec3b617cd754419701e2e23e082e0bd884f5e17904ace3cc92e01993501ed7c3f75d16a74b2785ebd270c8ba76afce86e35199c5d703af57501e4602cddb311a0c353a8ba8787c97c207cda6faa6e83d24076aed8642cae76d0b1d1831d05924a25206abab)
(pk 9 32 0x1f68b3da9c5c3f00dc955b60ff693f5e0b8ab02fd445bf22e1e45a190fde598646e554f85dde2ae11c5ceac56e863076945a8c9e59586479f7eaa7379ed11a7db57401c527cfcd7af41f3334da4f645da0bf39bcd44fa1db71406930793aaf0cfbdbb2c393bcd47bdb15b6556eb9c07e636ea84ca4f67d914e24535ef5eb236a82db4cdba5573c06e77f21d247f1d3bdaab61ec6fb4c6595830e91e6f1cfb8069e01b8b742f95e0eb4b230b5e91eff8cedc1d222d379549fb64ffe8f6278596cb29ad6bef557c9821cfa0ed0f01e22b96481b0aedb73e4faaebd3d867aefd070adda26c8e23d3b03acc71a734de634db8748f4ec0efe010029f07492fefa1f72e1366aec2a1af79cb6c167e76906238a4fd7874fa492d958d5324e778acb6af4392407ab))
(br 174
(pk 9 36 0xa67548bb435debf6ac7560ca2b7416e9bb445b53bd9bcaaf0987fe612f8f7b106faa1f05fd573ca2c1a0b757edb2e8e8645f34d1600b449ed9947cb2eb0e96a1d2e309fc3d450ddb551fc1d6187aaa37410b8ca4dd77b8be8aa44f9db128a8c24a1283dd5b0cfe557b61d548dff4f917c885bef2dd11c53021738f0f41a01758a5f5cf1172164c9abd727e2dc010d6e8dce21ebd41e733d8af085529c68ac9b799ef0a087a7f27ea8016a8a8e6539a398a226f75f23166db0f4debd6a93d7ea775c65de550ea0938c625aeb457ed994a5d17093adb16a1caa826a7593c9b159fc2a00a28fe2613910300c1e6f1a8889f9fd1591baf7613b768ad9b6d848a4deaadc6a556f701a5c6d3da28be355404dc37f4e45056d2b22f5dd6822db6c026f10e2d2fd74b8c0d26da722553bbcab802699bdb62707b558c11bb1d9f)
(pk 9 30 0x1b9c8640b73272cc67f37925fa27aa0e32cab843471491e834cfb705feed1191aa2c6addeed5894fa1e8b492976e9c42bb60755526dd2924bae6c47ac36afad0e2b02faddfad2f37da5f0bad54262b7bf3843edaac50cf0f65b38f32e57faa971811506f3c88cb5a2496d86fd7295da1c3c8b040600f93dd6cd465d31a9c3ad2fb79cb0cf539ed872c92d7df7aab703dc780c3d07bb605fb8ac9c09d6c5aa33d92413ad9ee58be55f74c61d37afdf68715894fe1e8d576d5911b63d6ed78972a945a22f320c92f53c411a5db1960f4ed6e8a340b0435372eebc55d5bac07c553eabae6ae9379aa5605a2bae630e9241e256ac4e78abc5633879f258337e6f691d4e23331bedee2b75eaaed5e9e0cb9eb79f2ca372ccb7b57b9f55edd34d2ecd5f2f5110a976151a5bb087bae0ab3c4a43958aa8601))))))
(br 159
(pk 9 41 0x3a6c167b34d6efc8cdf6ce8c8a487cd9cbf57a638ba520c8af36b77e95c4ddf9f4eb9f68abe2bf761300a2bd7abe0555f6c4c8afaeab2ff90c1f3db3f18a7c77758cbaa05d5fe70137369566c94cfa61eb6e3195d45d6e35d4f1f573bf80af36fee75d4cf1153beb486793efd8ba9d7e9f69b39bce9d7b107c7f9f57c13fc819c9abe01d5f35cff9d07df94f95cb319ecbdb17eb9c569d9e2f60bde58a1c6d044d3137a52a33d84cdee7153c83e0af5bf45d25ef66b5f0a41651736f165e4798cd969199bcf6a3129dc2bddb567d6aa7da2af878abecbcf6a3438acba8606a2bbf5b44afe0b0ccee5b66b5f3eabed59622bfaab56da7ce4132d9ad379ec66cbd866785dd6d5438559750db8ca74e9dbf2cfc620a92057f54571dd0e272c54dcd8afde857c57f3bcf4466cbac6e135e9ed0e272c5df4e04c927b5fabe17b3b6ecfc622a7d6acb37e77457e8ef37b869552c3d)
(br 119
(br 130
(pk 0 0 0x0)
(br 162
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 117
(pk 0 0 0x0)
(br 187
(pk 0 0 0x0)
(br 171
(pk 0 0 0x0)
(br 175
(pk 0 0 0x0)
(br 157
(pk 0 0 0x0)
(br 133
(br 152
(br 118
(pk 4 10 0x10fbbbae7bae321bb4fa3307da203)
(br 90
(pk 6 21 0x36dc454faa9fa2307cdb5528f9c7bb26057eeb81d04975dca5ee3b9c541997364f8eb5e6b8fa3b8996fba37)
(br 163
(pk 5 17 0x14a475b39ed9551da7632eba9d773eb9b0b7eea77657e346e6f41)
(pk 9 34 0x5b665b0b53420da4e9fba281624d721379f40e0cc1180db40ef8ee2a6a2e11eeb8cde5b82cbdd2c934abc89c45962d185596ef7c324ab363e96e9aa4e3c48f2ac43e138f39be2a69aecd4981c1518456ddf939ed1a4ff641aabb605957feeb855d0e9321534e3d2add9399ae23b60734c2f3eb342aebee8e7abd4e6f5ddb466072b4a67dd7112ab0855419f5ff2ce5d0452bd5dd75410587ce79d4125efbaee01b6f08167700c3e615d3e9c78eaffa0abca4d3322dd84e3b67d01b342aecafcc09c7bfe6985b8aabf6dd671548d8373caaffa902f750465d71d41ffd2bcddcd82bdb86aea8a333ec493e1e36f47b4eb35c0e861af6fcd90e0708cffbe99cc0b499aee6c0fcf1856c22a3e066dcd069ccc9f1737d92ddc781a32eb4309956538af0f97aacb6353bda901411907eefb0195e6616edc38f4a9c3a370bcae8a0f1e4cc2dad70078464e60e31fb7451235c371a33cdcb9a5b55ef5368d3b8577bbf4653e3bb0ee8a73bbdc3f2bfac1fcb9eeda24c8a975d809e54f6e0d8a43bdff41a64da331975dd91dd0e630e9cd140cb76ddd1fa1fb1f1135d6c2f535d939839e36d121dc679b1530966aa3dcca9ca45b5509451deeeb1))))
(br 122
(br 85
(pk 7 27 0x30d0ec9b76d1cf39b35d76ec7c43d1bfcd72183f2f82cebc6a5c1b5e2b8cd2ad7505b1ce76ec353eabd1b58eba1ff5e1e7fd2ec631c5e6d30c6b89b774f5bb95f4d36b7a096c64fabb)
(pk 9 32 0xe2291577b60e1cd7b7eb5d4eb323facceb594b77f980b1b9e031ec1985c3a181f6cdb3e879b79a790a8dbf714a8df65b057dc266f7fe1c59dd429f77b3fc659a7d75aee07dd5d82a7fdecfa6e796f752df759a0f193e965039e5c8b37b9e4e576578a8d166b70f88b6e1d5b65b75d7a31d0c5f03a9ff80fb869fcfaaf0ebd736ef5140f6e15e40464df0e691f76bd8a2c6532e6d95760dcf0aaeaff9b6a47721835b75e5796fd6f6cd5d90e641e3be859edbac677577fd4101fd207e790e5cc6c7cba0301bfa16420738f6d725f8f910df4cb752297e9f4c3e4390b7b8d43b2aea6abc540fabcee5b8466d35c1d7fb1f019cc4b85a91dc4beddb318fc7302c6d061afeb7aba8514b8d7906adcf2639ccbe2b4778261e68e69735af8fbb6fbb4bd5f1db2f9876bd6be2ebb70c166d1d3fd26fd2f41c8659db9b5ae09b05e68a006fd3f72cc7e13eb1fa619a2a2fdb90d8f82ae651dac8eff9b65cf4c7bdbb97eb6dd7ba1b70f6e525bb1d9a03149dcf2fd7100cf8e9775edbf4c9ba619dc532e29bd668cbf4f22f02c1b2e5236c6d7b759a3282b603e2f5b854639deeeb1))
(br 90
(pk 6 27 0x36cfebba9cba736efd7aac1f3c9f55ebd155d4b28c79f376ed9aff9cdd736dfe3206fbcba939eaa37)
(br 118
(pk 6 26 0x1ba876939379a6ec8a5fe47baeff868736e2a59af58327c8bccf2fd08be96c0ebb9ecd719)
(pk 9 37 0xc30bf2e0173eb172fd1ddff3eabc1689f72f3506c7deabda1fbfe2fb7577091dd62c9193e8f675aea179c83e0b6c4061cae9ddb67b765d7535d780985624e9bc1f17d5e2af55bfe594ffb9e3f0af7b1ee8ce3f6c9d7c76c43f07d2ac4fce62fbae6c491dd7348d8e5781b8ed03f059e0248ec258f59cc2a037fdc4e4439622d613953463f5f0154fcd23148edf6fa8bf51b67b403045b37645f43b6eb076e301876101be3b896e3fdbb630b8aca7fe49f6af0c9c3ebdb07c3f0a9c95c2dd09753ac87740951fed3fcda07b6a75b0e2227fe12b5f40a95a7f9b4fae3b6f5583e732c4906ffabccc0ab060319baedcfa2fde96ef2bb8160ce99db85aea43b6c19cc1f8adb72c42ea0ba34ab697d9cd833676fb457eb3fd8e2ae2b9fe42af5b2bdd708307d752eb92f8e55c99349063debe3ff06f55b1f0bcf384b760c1fbd1e2b7dd0ccb6fa29bb6ef3e0c242a3275f6ecb5f15b760c276cf29f7fd5e1f8d27cc8840bda3ab6ce465ff110f97d8ae6f5dcfac22fb742f971630548340662afea583056f591d418a4aeffdbb7469db5b19007b6c1baeff966dd5384df5770581cd7fdf7)))))
(pk 0 0 0x0))))))))))
(br 129
(br 105
(pk 0 0 0x0)
(br 182
(pk 0 0 0x0)
(br 202
(pk 0 0 0x0)
(br 157
(pk 7 34 0x110b83ec1906d4a417551bb2aff82c1af3a7907d482a2b77eb442f0ce7e4daee78e2b0bac28c50643f3f7640199d9ad58301ef64daee2d452117807ff0581e4433464b45a4c8415f674d46e71379f84d19b78f6eca8c17a4766592dec2f3a6c939f1645a6d77738e9d9110ea7cb9d90774b90d907a5dafbc6126f5e8d5a5edd62d6493d9d49a54fb76f73fafdb457)
(br 168
(pk 8 46 0x23e5e94469d9ba8b3744ad52e08defe60d65ecd92759172ec97f22c2b4a477c4deecafc5a420a494461e3b740e3715c24979e5afa76c9823783b16ceb3f0905fb06acafd1163afd0bd922912dd4b9c88a23059a46a924ba88b52623d810d6dc339faff9e95295218ca9a033fd7e795b9166eeb446178ba5709127cca572417352950a9f07d9afdd11dc14cbd2b15773e856edb586871984c4ad52745f31dcd95f)
(br 126
(pk 8 42 0x5e93d90d118b4b66f0f2492c35ee6f3fb9f2a5d38837961a796cd6ec3459a79cd981b920acb063ecd32c3f744b9141171ba6f9672a64988e1259e327e64824b72cdd2a8710695193c5e376492f721b459ac1974e2dd7dbf23761a1d17fa7d0add88215bbbd6d2954d87b0f2d99ece8b4061735e2c3da8a8c243f33799fd2c11a542ca57f5ce53396d972ca4cb1439758317d7a2b8295628cad2a6a9f13ad5aa2531dcd8ee13)
(br 163
(pk 6 24 0x73ebb73a97cdabe0f857f9e0915e239d5ff18afe89a3161a02abf2615bb15f4926cb1439556add12bdc57)
(br 118
(br 115
(pk 0 0 0x0)
(br 137
(br 161
(pk 7 19 0x17a68232c3dcf22e7611ebb3a17fe48fc58f91eeb13f6757cb9e4bebfabf49d9fedc09d2a269089f90f5b3fe50103f9e73cb40fa6a8db319bb713aa223d0916fe6919eb8c4998b60e4594b3af192d7e7bf89f1eb92c1c8546df2e35)
(pk 9 25 0xfdeb3ccfe75eccad51b9c79fba8cf6d103bece78bbf3adad1ce15d723c849212072477db44dcf51fc4d35a49518d1ee356e49519bc0e12f319fe65c60f9cde47bf2422b924324e0709218d5f67fcd3c57a16f9cde7121248481ce4feb58273bcf74eb138971d5d6d8bfe824511b1f0f51afccd91e03f74273d9a43e5c0f5505f2ac126feb1545f032e2e0bf08aa6a75b925cd2ab99e1f2e775c11ec1aac3fb2a40fcaa973975a960c0b135956cdfc7239e4e459cf7e7b97392aa23668c92acf7d9521bce548df2eb51966c82e790deed10bcd7651ec6be615431f23c0cb39a122aaf43c9c86d10bb08ddba178f6bf97374aa97f305bad4d34723b2465cb8ccd9a03bae783a2680eca62320bef1cc0bdccf11e678902e8c0e654069a079ef1f1f78ede00d4dfa897508957bd1d5f1c2e27e075a9ac175caa04193f60452160782d4427430d708c0ee85e3a63260c5e6e60da7acc8ee4eb9863a11d981fd6c18cf88c0f7d87c1707890494b48cbf0708fc797f18de3c66ec9be2d991eba2ea17b08d1bdc42246f5b08f98b6438308fc1f38b6479fff34bc29da9aa4cb))
(pk 7 34 0x9f19295e85ef18d1f5b15d0e8b078889c86fd24bd592b7073b4072df5a5337948607541f0fcf2fdff8c0a48237ab256e275ec11274403eb3e892772589eea057f17a9217bfe59a2cfa6a1cda7cdc840e6b8893abf0785191a90de35bc52092734c71fd2d14fb2eaf86936f7)))
(pk 0 0 0x0)))))))))
(br 133
(br 137
(pk 0 0 0x0)
(br 152
(br 149
(pk 8 30 0x7a9629daf5059a177eb5f799b60f194fb0c39b7f643aff9b332e174139fba2fac4a45b6173607db01dacc2da7cbaa7337739b730b35b4785bdbcfcc31d908e6c0647a9cb62d3c4e267ac59f83dd7f7ee01d620b675d62c56c8f67e4253866896f3ec2eb0ba0b75a4d916fec84f50765ecfc8f6befd0b6b15f8746e47b49081c15e6d301d190edec91bc77fb81cad33f6bed86cd199eae2199a66db0dd60f21a4fec67f4db91c32522dbb8a8874fabc1e0b68bb26323da48592eb668ccde5267ed9462b1448c9d5b365a4c61d23d4e42076be597999e569bc2f6683e0f1ba4c5a8ad71ea872e8cf439bc3e2edba09f9569ebb62c69dafa76fd35fbc4c320acba98f7ef12163ba9f35c2402f770cd367f9a3307eec29877d)
(br 164
(pk 6 17 0x5adb4f833f734d3e196d1aebb47d20c2c3515b4791d31cb8f304a3074698dc3de7b8ad5b1316d2fba16606b20ca1964cf41058365dee3bb6f9b589cd928cdda3334c322b7655)
(br 174
(pk 8 26 0xf71b9546d2aadf08dc65057a593e9b7cda2bde1d9a77b6c642e0bde97bee779573081b9b07c697bd63b234dbc2a39730b6e09b5877455d54db56ac4150fb9e320a227e9c3b62fd79a2bdc342ebd2ca0b0c66cd1290eaa1e61736de78cde59065554d2c8e31d5f6933799b1b98175d467307f3c5d16c0d77078698175d8f9ccdf85ba43f7894fb3e27d8119afdc333c774390cc9a6174ab51b06afbb)
(pk 9 33 0x19f53c5ee679f45a5d1b964e23bb1f079bca4ddbb128149441ed982e9da3bbb28a691ac7eec03eecba2c7df6df8b10ebecc65917cc832532cb5f67ed12c5852f2951aeeaa2c4c98a457bb936ec148f534484a5533398dbeedf3e2c44c29167ba1fa5d623e8cdbb1f079544a6f1506ac701526f4f94fa8deeaf64a5c6e530b63384de06162b34360c30ac4a61fa5d497d118d1fff91dac83787cb2374fe1cfc1e556c4ad1a64a827ddbde06690e5f31c3b9f21ac4876454fbbd624fe7ec1b35ee2f086b1976e95f04a0c94f7d883ccd5906aa8b16ca035696efbb76c871e2f70b1974eca6ba8eeeb25c5cb79f1bb06ddc2295d3d762133e93f04aa6125308780fc2569f443d7ef00efc2a92a0991621a87b4156f222bcef06fa975d6dd04a34ddaf150fcef6040da6b982ac6648582b9f82b14f59f0782f55c20a8ba0986ef6c9b9b))))
(br 113
(pk 6 22 0x4143bb27b5f9bf0c8f3fdf65b35a67868a6c70c839c433ff7bc06f792e47095663f5a6cd24d0fc168a9f35a6f38962fb7984c66d736b9f9f8875f)
(br 118
(pk 8 34 0x43c112962121c963b3095dcb60f423919070945e192884bb41652d27f86bccb10bd6e1315d0e7384330c2ff51a97985ebd03cf84a2e1a12feaeec70e33ee4d0983d7731d844bba0e76eeacc36aeec71dcb755c06225b1952c26d2b609657c70d0ae3f3c9041c666efeb4c438f4c3e595fac715cf2bb96c3f038a8a6568e76e7e0d14b8af975cde178eeb70788af4b327d9b0ae2efd03be8165fb1cd32c5aee6fdc4f962712cfdccaeeaf5d1f4560c9faf0836107db829eefbc3b0d3c81f177a9f431dba85e68bfaa4653b498740e6b90d9ab567ff637)
(br 122
(br 114
(br 120
(pk 8 26 0x7777acca3158bf6ef71cff57e15dfe39b363bdeefd73d617c0d7a3bd0d14687277acd0ed9a75ee8c607b5e68aa45bf780cfd1af34566aae5ea3b4ec345c78f685c7735c1a5f18c54a69c5c65b96eabbfc2ecd1dca2153bd4875bfaf0ad55dfa2fc56dc064373d2eca9cb342e3fc37fe3bfc475db9ae170d17ed4b7f55f8d1d5e6135350ed9a2b3c4fe178dce23bbdc1f3ecd701fe949745f75ad42c0d7b85e7f730573ca26b81c5b7716ea7731cf21dbbf7483f6ba9a170ae40417eb2f4f50fbafdd2ac5f2debca752789747753)
(br 92
(pk 8 24 0x16e43f79fe67b0c3414de2b7bb347f255b4edfbc5e0f90f8603146e6e4a6af966cde53da87638e690edee66213ffe9de5704e2875166e63bd78a87500ccf31a9d44a64293534de7bd7b37ac219fa6ebd75eeb257cb620f80c3f0d28c3b7b6203da378e8acebbf90e3409bd5ee27fb5d6e3c0955b95ca7fd00ef92f97306bfc6d370bdee0a2d2137becff36db9fe55f78dbde2b16af43f5f266530ef9aab8dbbaef1b8b855edf6c2cdeabd336679feeb1ba29fc5736c3bb70d07db10194c661f85e170b04ceff70d4994c16cd0bb3b77)
(pk 9 27 0xff57bf44bed16a836d8d79a2becf10be64b95aabc5b4e711b72eda7115fbc2b8193768bfdfd600cb3eb0d57b3607f4672a616e5fd2737d8ee716dabf9e3afbd74af29c7e068e3f501cb90fee179c4d2d999e7102a1beaf7870ce2aea1c6165d5adbb340f25097f5d614043a9a4354ee6f88761c0efd19980b7f792eff01c7271bbdae73edcff079ae6f39fb81c86eb3c4ba1538a8d141426fd2b87c0709b34662b7b8beb535dfa39bf4e5d75ab34d7288185f0b12b186d97f70d35c43fb81e9ce219929e2fd668b8b773c563beddd0fe038ae7f216e87503aff692edbb1f53d5e2172987307f6a28ac38e6c66f129ead7932feee37beccf3ec6f39a8ddfb5146f49afc5f7da9c3895af83c7539dc6f5f9ccfe7fbf4ba26398ef7700fba97c3043b1f90e5cb284d3b5e9667116bf7d4dbde340fc68e583534de17944034317ce7deb55dca6bd3ae4acd8b7636979a8c84de2f8e2a605eea9dae29894b31737)))
(br 149
(pk 9 33 0x334cb8b57ef8e83ee8ec0e172d90c78cc87f7a8a7db5c0355d4652c32eb36dc5f388757e85e2dfdda43a7f1a7dcd70ea8d15e6827f301da43589497f269d8bf2e7dac9b5759bb621dc9b9b7acdab309d6be6c99ed1619aefb17fdcfb25c7f58966cff696f161c58e6976d40a461d6d6dce25d09a8c52c63fc9edb3486218b9663707c5b920bbf454f733f5bad4c83c6f77003da7516264c1aae2dcc81d1d874ffeb8b17336c9867626d5953866ee018eaf8aeea4dade2e98cdc21da4383a9c8ec75fad2fe14c39d97293c92ee72971fc0ca467bb5c589d7f5a3368b1bb9642891c69966ee75a9693f61c6682c92b4d73f9bc4c17905ef6ed3f5dc87593c85db136ac45b967ac6eba3cb366bda8754395e37a939499fcbf2dc3c766dc901dab41d61d8339a5ed464c3ebe43ffd667b968cafab06d7d5ed25694a4d9d4bb459233519ae7f43cefbc579ee38f211935ce61d49db85e106430b84d97589bc1e2c40ce2cd3953)
(br 104
(br 88
(pk 1 0 0x19)
(br 126
(pk 7 24 0x1b83f9719aea7b7b90e1e797e9643703368972cdebb6dc261ff58b3219d9ee2e9305a652e8a0f3f99f0ef361ed099b6766d330fd26c915965fac66d519ecff3c82b49a67f5d25df59a03e973d87e07d0feeaf61bad9a59378e63af790c56398bed3e8c9ff045be683dd65bc3b649fe172b4fafddd)
(pk 9 26 0xdc65b83eeb29b70ac3e5103e2b0e39bafae399df6894f8e6679075b7399b8569456e75facb3b44a0629cd10debcf1cdd7321cfbdd6affd0b3da2e21c37f5f690bb25946ffd519fcb21cf6b1f37bfea229db3dcac936b90febde0abfdcf66fd90ea314fcfe8a7bbd9e4fd0716856d71cc94a356842cc9adb7b9e7bffe171a0ceddb5d61013363fffe43958690d9a1731cb8b37a87ecd1dc86637e9644a7f858696d8b40b59c3ed6687e6d9985c821fbae0fbc67fabc64a4f32e7bfe83bfdbdc5a0e135148721a729c55869a14ed265981c6841db2e679e41f25e48379991c84ccac3ded0d6b95e0b0872e10dee7310d672e37b7295d40f8cf78150f9dcef9da08e6599654e37099fccd8ee6bda8564bc3ee81f4bf5856973afaf9bb4211ffe8d3438cfec32736027f83fa8871582bec9fc6effbbd0e2188d466bdb9d903b325b8b80f69e3764ff0701ff58d6203964ff3dc51c38b20ef321875fd82130ebd66b96e347731b376dd70b8c82c6efa3ac522a7ff64b8c4a88c64d70bb352e0b0f)))
(pk 8 34 0xda6bbccfabb9f818271476ebfabfe78894b2867b146775d21fade307c6b8a8dc6316e03073c57a975dc561a3c6d30eee3d0e1d69799bcab8d7dbea7d3f60a18d8a19c4dc7b253273d77c1815edcb9fcd6920cf12c8ee7d0ae0b744ace8dcf6166d399574520ed9f5d75e0ad0eda64162e2dfbc3d7bdfab16e96e2ee78dc663bb3a5d16e1cde82643aac9f455ebc5a67894afc3a70efaf1b61f6d77430bbfec19b616033d8fc4b8eeb1b5283093f5976e95a1fa199e3b9e2593884c66fd5abad054c0876d82ed169f7bce2b7480bf4e419ae82f32caf437bba199ec345158387a96a1fbc686e4a1b8b9fca6b50f297bb3f))))
(br 114
(br 204
(pk 0 0 0x0)
(br 103
(pk 1 0 0x1f)
(br 87
(pk 7 27 0x1a6a42539aeedb79bd5666f50fc2fd4c854baef55b4bcc872b83c2ea1d0af5eabd88a6573efffbb34161d1b84fa91107d83058ad0e8aa634c9af2b895482fd88e74bd5615eee1321f72186677451586b353b0ea1c3f15038a6d70173ef4c37c8e15d7709bd42ef35061f8ad66dd)
(br 177
(br 164
(pk 3 3 0x1981cad0d)
(br 174
(pk 2 1 0x7d77)
(br 101
(pk 5 15 0x993487178885ce29066ccaeab301d01dad7c87f55be3aeea44839f6473d3)
(pk 9 31 0x5336857a949505f087cc6db0199bcc2f14caeca96e56975e60a17f588753148190fc4b714a98ae38dcf7330dd67c07edca77a4f8b133d41a9bb90e19e178ce4cf3788b6cb2bac2f64701b4bcd7715d41bfebaa89661b6a4ff5bcf962175a85817ccda7ef55b6c9e385ceb67c572cdd6bd4bcc23417e73134539f2b4d68a66b4ccb72b8ee0f058715aeaa577ef01347716a8de33884aed506f8af4c97f8721fec33f8e6dd20bd650b895eab43b521abbb404b16be1f8ae2a3012c41e72d8a1dcf94ebf69379fe43f7a98a643cfaf9113ff24b7fb27c68a687dde1ac199e0ac337ddc87f3506088699f7533b418ac9f333fdb8c940f894bd6b7194d66594ef19bd321d3e57029aefdedb0d12a92eb418cc4c9b6e7a6f55966c3da1f8a866439809cd3e1f2df0ad768956b70f8d2ca758fdafbec5703eb33ade9bff9504aa45258b6ce2e79e9ade7cb28aeb50b0a7d625398adf61a75db8b73329828ae1ad3f9f7fc1de1f2986a93bcefb43f153bfd5629a0cdab2b0d753d305a890e0fbac0fddef7d41b62aad0945e01da990e2d319934667b0ed21fec61db4e17d0eeee33c942fde128d3bfd56f35212998677a7a6d3))))
(pk 6 13 0x1fc7733cd72cddef59f5f212ef123da1a33cbf1a5a66bfc53779985c3d33b85c2f699de1ad10b92f619a79d)))))
(pk 9 33 0x975b17ef5536bccf27a7c58ad9bcab987ae0bc68efb4c21e2cd0435ff078be0e0d6b8fa0f9ec5be11c8ae2a4bc667ab89def21d617e1ef39db0548406f3506eb0fdb7fa32bfa6d15d4cafeb3c9cc5332e79caef3ec182a612bc55b173cc207b4f2fd08b9506611f94c75aee1bde5b15dcf29cf92f0fac40c7e0f8f244c6f3162e629f593fcf0bcc3d8b062c4cbfea0c5f390bfb72e15cc2b14fb9e596464bdfa97396dee8c2b6fa3bc06533ebf709282a2ea419f78385f05d3eeb64aeeb731b06dd25f095cfa07bd0972aef19b7d42e577e9a5c8cd78b6b27ff6cbf2d838abcf9b4c2abb1aef04da725b318b7b79f85d7eac9772b8781a5d648ae5b1637742699f50e2d1281c48589e5830bf083cf6ff9f5d72cb5fdcb70d896307de7da4fa2c5c94c55cca4cd71cf34cfcd7678d3919575dd26f1e10d1b6b60e67f5eeb83c3a2215b50267c971b19f5d58769c4f212b725c971ced4d7759c472699c5d6137fc20c3f438cc2bebebd09f72d70db82bfb9ef3e55d75192ea9c10d5883cdb34c66bd0785c9e3a5c54da2f1ce69f5ba251affa930b)))))))
(br 137
(br 118
(br 167
(pk 0 0 0x0)
(br 149
(br 103
(pk 8 25 0xf37bb34457e6b4fecebec66ff99e2d2ca0d050397f2d4bb28760d4b59bae7f10c2c8876fc8f3f8495716b9eec9448b7badd79d71f4dc7ffc71e5b33c16ebee81608b62e7bbd8782f117a62ca4b17de844474040ede30558b879e99b2f8e66cf5bd03ed464120fff88245c78bd9679f8c7c8918ff2540f4d834f0607a6cf7ffcb7c75a99ef30461717938964464a4e3c8feb066eb9ad726b71b2f67512af51c7a2578d7e6dca697affabcab9ece3d266ca4464a69b9ee653952eb891a4a82f4d836ddd7b30feeb33392105fdcf61a92291382f71eeb94427a3123495249b30ab74f)
(pk 9 36 0xdd0750d05b374bcdee073913f2ef3d7e02e34a2f53d36543e57ed95f6b127abde302dc583cd337fe068bc3f746e073c9b3eb2eabf79abcf3ee5d521e34360c1f35ea46e5d67e0f0be131f0595ea4710f3f85e08a2cd8af52f76e8681fea640e84bcdb334df7ba820749b45372c414b039485e67b901e0d2c544c7c2de67da6de3961b9dc3bbd82ff71906fb7b8bee817cbeb2cb161e305dd46e1d4dd72ad08301b081ed5336592c50cbabd303d9f99fb93fc13745c82cfebc2aed526c1e7975a963e63f9f975291733faf3360b2e8be592fc320a2cad5f20f1f4c5cb2b0d7abf33c25e6f7083759999a717a83d6e7f7d8ea1f15eb10a5783f78c9b03a832182daac7dcf9671e55da45a579119b2ffd7e932db4fcf55fd9360796436be579de0812a45e02eafcd219c564d7fcb2325375c1e793342def2f7473d4b48b40f78e0bdc48d254929e0299846d12724d25492b71b85e3217b512c960e03853db2b043e42f495459449266e7eb73c90cf8fd60bdf82e6ef30d0f193a8cb704cbdda2c2b522194b0e2ffd782e7f09a12af25f8c0e07b8f27b5f1a67724c130c91a4a97a0a9b270cfc702846414303eea0bc59656e328926e2de7ed16135))
(pk 9 29 0xa57512c107a1af6a44aa31aa9a3c64edbc3d830d8abd9703d2e9b0f63d302a37c7051ab063baf7624bf5c3f22b363787a8b0d34ce9829d7964bffcc092f3477415ea883d71114cff4567b9a6cd5fdb8bf78cff8a43ccd9197094d49b50671171049d64459dd4d5b9c5fa42f7454f24c824eb101ea4f7ba4beb02a5ea914b68b28addaadd649743a6998138962079268dd6e6b5e24c656b49d6cc718ee33651c8e43646eb8acde9637c5162b6758ca92511b3465172260417e79d746083eb96c961675a1b1f1fc97d12512457fa112c456d161baecbc3d05a58a65e2875f2a3d8191cfc0f525d91a6160bc950cb2ad9fa78ca8199fa496dbc58bae252de5cca136505d9ff3cde21cb81d6efd75d8fbc659192882f7421a969298df9f8ca280ffac8f5417af72056456ffa523decdba099612b352e281e7b2d891a8d4d7e90c6a4db66af299739209cb2a4d83e66d6ab13ae659fe1)))
(br 149
(pk 9 35 0xba8ca80d6efd6133cd331cbed97e14e6533c41e6dd79c4b3248dc8237a48485cff3323cb6fad7e65cf67881cba3b82681e2c861067112e753990c5e1c7e5ffa05bf066e9916f1f31a6346ccbef30e6b0c617d9e5b6cbdd71994cff2c97de357abf7548957db6de669a2dfa532ca67d39ba7ded82334df4e4dd19a9d5ec272713e82bf5f60b046db0fc63e723f389fe6995fe36e9e5fafb36cd51704371982bedb60b04797814d309a1a961f82d75598ef8b67828cb727f3e95733d7f9a2eaa6c259b6d5e353fbbc660bd558877c58dc69dd65ce638fc27efd90cfd58b0c7782a5bdcdbfd9739b096266713cb748b789fa1e1f87e9baea956bd579ab74f10fc5c8b720b75e88249eb1614ef1162b76643974ab7e915d425b26a4b87c97af1a786cd05bacfaa7399f)
(br 164
(br 120
(pk 7 19 0x7a67f0522fd2cc3fcabc27e9b986a680d97bd4ffce695b331fd14771f86a25f322e884e2568bbcf12da8db13da18ff9a73fb86b74332b01cfedc6420a7de68d54e7db19ff07add259997a1a231fda5eacd28a090dabd60cf4b3aeb5eb4725578cfaeb19e8cb)
(pk 9 27 0x19a332766d85de791e9cc0966bd3a6bf0ce08bec2054ba5e0d808a797765a59a177d9b697962fbf43e7a9a48666e5b9c3f27c2a1d867fa05b98e3d04b641593d886e6058fcc19d47b53cf882168a064b8464159816e49741ffed81061e173e965414f8443ebf60c77fb25cd899b96e72f93831c1332b09cbec1b085ccdb2a51976eadce2138fc1f8466159bf53b1fe7c56733ee89142f379541e27ed950ec56e5ba7d960ac041f5e96682bf60d9528a994e2a88cb218a7144b229f33f6c417d99f4e66f092f2ad112ccc5c2fbae4333d4d0cd4f3eb77d685c56df2db25e0c06530cd9bf666e5c3b90659fda2434533c35e6f1139fc2f3c87bae5917c0653bc58320ed90c4b67bdc86b329e4a85f66d9529e7da32ac25e54b269399b34cfbec97a2fd6c65c25f6e599b15acc4fcf13a82773a581c5704de5394e9f60cfe03e7971fd75d10c3a708cb8274cded127e14d455250cf39c337f4b0bccd80cea6ac228fa8beb4db135e3219e22b39ef3375429dc80f2d84ec9dcfe3fb9d2d04a6cd0faab2a4b4bc7d6692986290fac07fce3b99e6a6302bfbec33177fc1bc29ab47bcc1e14578ca2eb059f5ba2537))
(br 117
(pk 6 23 0x1dc9ebab1f3794afc4f21f79f4aadd25ef70ccffd60e3a73794cb25c51583b9c5f1394c16db)
(br 89
(pk 7 29 0x9c664f65e121d06cd39acb7b8d98b0522cee397b09ff5ba515b9f4a43527f799a824a3c74e8ab11f4dca706b4eef458965c27336982593b98a0a371cc109dec589294afc78f7a13beee25945ca2abfac056e8ee66c25771d4d905abdeea73e8cd621ab9b1f079fe25c2209acf81a820af72789c775199b729760d7fa43b216e595db)
(pk 9 26 0x68d302fffcd5bbf5b1649813347b170ce7d6efd163f66fcab927d4c72978430217b0bae0b7a9a64f5ba9dcbef01301271d66c73411965553349df659e4708e0c66e10f84efa4b75b6cb317d91c1f60d857b16692a974bafbb0a763b86b06fbdd09f04944f129b8178ae5badf66f8a6546e8a1abf37b6d84560fa596655ef1fc1989e14d5164bca4352b7bcf89e4a0bc7a8a1bf7e1452cdc9a4f68a2c4aff85ecbcd344652ef1b8b81eaaac41dd3eb737af504cd1517d61560cb02d7905f44b53e1dd07f821e4e0f54e1a8b7b8acfecbcd315659f4cd539293d84334b53bfe6f4ed3fde3be4cdd5e19a5c51cf12a2b793926ef13f2a8ac9578e34fb9b90713e1a910757b484e044d5926989cf6a3093fe7ce41c27ff83c535efe05214f00e16fc75c1edd241a0b963eca83ebf2960c6a519605ed80e6f28af46eb745a760f36628d8bff586cc1e7fbc724ae797))))))
(br 157
(pk 0 0 0x0)
(br 113
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 177
(pk 0 0 0x0)
(br 185
(pk 0 0 0x0)
(br 135
(br 130
(br 167
(pk 2 1 0x74d7)
(br 149
(pk 8 36 0x45e92d9096619b7add0437f7d19b3d26f53b2f2cc2e5b21758add5ff521926aa65cd7091b30d5b35f271156ea9cb2b0dfd9d2ede8eb51a0a485afd855efb054b1b58e2e98e7d212da5d260d65ecc5b37a49b5653bd9ea425856e6ba6c4b199c56e77f5b09aa236690df659945260b053ea0b75646d49fd25d7aef3f9c9750417973e073be285d77f5925061c07db137ab21c4fecc6cc38cca6215277df24f9a9f90e7522fae08cb305c54efbaa5cfb3641cdb4f82c75b0e7022f94cdb0f3b2e57571960a6ad9cf6cde8b3c4f559694f936a727f6bf60bae67b56baa5c2926ef3721edc0ab67defe6740f4619842d3de737c761981150eb16bd34f59c50e6c9b5bd46534fa4f365b924bf9f28c8dd97edb5d8d4c77b)
(pk 8 23 0x2db92905724307d2df6151abd576dc63a8cab91aaea6bf78380f37aeb4841a5d9afb21a5b5f7e5ecb2220941f098e4f9644aba8a63363af4154918fb42ebb0501553cdaea0aeb6ad5ebb538d57a6e18e66445c78496d76682dfd259d1996d16a76dadc16bd275763566875266b828898e261ffbcac9b3744963916a4b37582a9efd02a0ad7d8f4627b9578e609bbab3b3b619839a3763b2055b6972bd27d0c8b53a4a8f9b137f90db78dc98ecd2c83c509e076acdc6adb1131bf2baaf484d775a9d84c77f1264345b746a59758380f3e0563bf3f677)))
(br 164
(pk 6 21 0x152f54561331a1c250b755fc86fd3be08169c258b3c4bf0a2a0ee18b3da1becc37333bd8d4e63916f669af4fefd7e4ee539ee29772e9f)
(br 115
(br 149
(pk 9 34 0x1d3636cb39b30dcd36679cd9dcbb5949519930dfc6345b54b19b473035faf4b4e6c75839d68ef05debd5d096bbb5bc2cc9b78c8f5f909bc5b5e276d9b48badba0bfb3bf245fed0575bbc1f1cd96a081af45b9659a30b448ef52af6be976698e590baea430516726329e25c93ef19e6ccf7de4702982a303d790c789685eef33f6ea84bbd76b75922326eb77af4e993dfc19291b81c525c112ea931cc207378cb54c75999d678b391dba4377ed09169fd169c7669cd9a5ed7b0ba52a720a5c599987ae9c59af8e12fad6eb45b11bd7a832bd0caf156ba8a5fcc702c0b22cf1662f13683de416ea9ce60b2ce558e5b377e47da88cd9758b3bb65e0464c2b64c45cc9338cc666c7293534cf6cda2c30ea9d41bbfc66eb1cec96d570b37353f3631e55aef68b3395de978a495e4d98c498b212091093fcd16f2bd6c77fadebec45e8d197acd1bf3645f582afc38cb72c1e305debf3bc5c476af415f6ba3ef55ec5d39b5b8aa6334be5ebbd48483c37778b5d66f5f84a5d36299d8770a07fd8a658a4c9ed76db614535)
(pk 9 35 0x2f5fc1ec2537db9eddb16396ce6ca6e7417212ee965097e3f7b9e1720acc2924f6bf84abc24fbd4e5d0738af4f6fee74b2cadb579e44a5ea9a963b623f87c7f3719e9212e4718eb32d85ba2b19bc5d5b336745bc334c33e78bab30e8bbb4b78b7a92452494116be2f56e3674269e45af739165b9d500fedd575b9c2e6a9fe514385dd60b736a63f007fb2d84db14b302e516a731db679506eb4babcb7dd5e810bdb907c5f8ac21d506d15fbad7a9757a2dbaa631f9c63a4aea4de687a92936074bef7db9db416e79668244073b2b6a75e8a7d5c90ba19b341290bd164f759fc19ef3aac75f2c22c8b89d0e1ad5d3db25868733d255ea4da2c26dd3f83b238885052c714d24ef975d9276eaf0963e22fad2cc64ef251bb6dfcb6c23ff382c1407824db348606459cd837e6ca21faeabe5d7ef1e24465b6bfda736861ed260829164afb0b98c9b538370fdb55e17855b349b31aff9b0b9de17c24f110ddd6cd5f93c45f682430bbd62dba6103aba9ba730929b5fc1cdd04d8bef5dd4912841be3b2390c66eb174230fdafa2db9dfcd8dbde4daea06532cc158e7705c22458bb6d7e73046179c45a96bd2535))
(pk 8 31 0x8ae79b193c42546c2bd5f8ae088678afdb4ba3519c589d9a134b31c029e20b5b018cc1e531fed25966ed3ea2cf612963305d6570de33cdeeb82b66e796d86337ac572bd01c957e2731ce6e590c00e7fc502e5aec10790cfbbf2de2d841683bae679931d7a7f2b8644a638de66dc90d9afa49d50b320a7692eb1fe2d2cae63b0cb81bc1fee0926b71b4b5f13aea78bc6fcc5e6d46bd34d5e971740eeb498759278afd5e1424377f0ae86da1f6572178c3f725b3fcb0ee4a7d1a98f3e6de7))))
(pk 0 0 0x0)))))))))))))))
(br 136
(br 174
(br 113
(br 138
(pk 0 0 0x0)
(br 170
(br 118
(pk 4 10 0x6f2ae7f0d279cf2b23018d43d)
(br 104
(pk 6 26 0x5977a58b2674bfedac7d3e1c6e76fbd96e01998a778d0536fe9fc4add4fbacf2b7db7f4d2adff16fb78093ec61d495348cb7c7cf6246f889fe49b684a3ee5)
(br 94
(pk 9 32 0x345d728e6eeaef4d9529718e32f547d274db30cefca3a471f4c12a0f9660769efe85dd775ffd47289cfca37e0216417e3fabbd5b98fee99cc7e5cd50b99d4728a092f83d23d0d406d5baea685da52e432c6ed1cc40114d3f494d6286a82e5188029b394b373b2a8a176ad6e38cce008d1aa5141c18033e5bf783f9a9eccd1af8af7550eef5935b4efca9deb60d75c59ef2746e261706c51ab17e7338c1ac9b4777b56dc1ea28d4946476adf9bf94569f8151c78113fbf357ae75dece3c6ad5ae57f4da20aff80271e8773a8ede170332aa563ebd28ede963719b0c06e5790699d2e250067cc9830dfc7c686b16fc9b73a1cfed26f005de3f3ac1ede80d5d54eeb19fe9ab598f4a25fe545167ff8147e5ec118891dfd2c7ff7dd6e7390648325ef5097566ad7462962600834df69799fc621fa0b68cd2fffaa323692f1ffe68b25fc14849b0d0041d81a79ff8d6de9a696433387eca8c4019e8568690d7a3d34dbe7f692e8c52dcfee6ac01870d319828c5ab7f4385e25327941b7eeb217b93697de2f93ca59a8eafb2f5fdca7fedc1fa8f9099d04ab944cd56ca96f64d8a6a86992837fc5c42ef9fdb)
(pk 8 28 0x55cca8f7569e947ad0ecd6a9e41bde19faf74431f89ce561c10c580b544e1aef0ff233aff76c6e17019cae795701a5da5de6f9f13edf473acdf833d89f8b3d705cd5f59e42f05db68e4f96777af53e3ca0c530f6c6de95b22bad9a7f0999edc2dd1dde7f4fb3a5c69f2db1a2e34ff2980bbd4706ad95a6e2fcb8cd943bcc2e91c35581dbdcbde73d99d3e008fbf8e8a973811b9718d04ce9bed9aacfb004cc1d3a6a698c34d95f96fab6f8f45edf869ec1aebd2826e044ed010f4669e19c1eead7ed3f31075f1df4382b453e00b78de1c7f6fe06640dfaa068604052df1ccbae7dde7f35))))
(br 178
(pk 9 33 0x36e198da2e9974b667b55f7260a13e9f2682702e57dd2bdd4669955874d964bac62ef6f909a0293535ded5b6daa5dd217db6a50d6f9c0b9c5abb0190bf8efdb008671f13e5d3d7699db64bdf1a9e829f69e6d1d3df49a66d806fca3b9dbc25db4872ddef37fcfe34d49b1ea13f156eb65504fe729f2177d8203aa65fa6047560d91bfe002f751e7cb37fc67e6a7a371479ff50cc1390c927a45e3fea8d8e9955df97e26851ed1bdf1c93e4333de12f6809c08fe9eac981b2326cb7d3b293e3fa975d4404d055d1dd649ea81a7c89f93665fa1fb9e1d74bbce7010f20682cab543f3ae36e7bbce79472a7d486b5595068fd571fca42a721775a7c837fe824e978e3a93ea2ef72894676c0379466da0652691ac9ac90fc0355c637edb646ca9ce3e06dd6a4e4d3ff4f58375dca9fbb02767ce9a1d7e06647528864d302fd4f451c1af0227a364f996a8bccd411f8906d2934b5d5d6d152e46673063201c13ca90a9aa6eca9fbff06c6f7617fbcfe4fed9ac5)
(br 186
(pk 8 30 0x3a15bf191b9df61ab02f7088f0bafa2e74d9ced31a0ddf39c74865947311b57e35ee5d648742badde6a9494fceb92331a8e4de163e6ca1dce3306fdb0dee3546dfb7ce5cb4e39d4835e71c636e5bb1b68e63edae773c6986949d34cd926c8436ab8cd30b0d3ee7396d4984cd396350462677589484676c1b06cc9caecf7da5d2dc9dab28b546adbd2648b234d92152bbdcf466fbd9a33d79864620e3296d8d5a2d59a3e88c5017c45bb57a595fc86899831fa0e1184e372098d87576030d5b6a7633da7a67051690bf8da1bb63201)
(br 165
(pk 0 0 0x0)
(br 218
(pk 8 34 0x1327d164c6dab4f495519aa26524571ef50e9a6f3322ce0c339513d811d4080b0667fa6a69ced9171f2b258c9f514f4f6be4d1e7802df0d29b4f4d917de648e3d1cfbd79a7a5c6634ec2bceef4fb940153a29ed4aab8696df3be20ad11eb6a7c013953a293d4a93c8cd012e3c7c8ad54ed3e5143a4cba45f31d3a3339a6d58744eff9a8da6a2f5b4ca763ab7d3d63188499ab08be51f664d5934d9506ef649a6a726d8dcf3e4fe461ae0ce46d0373f3ca219c7d76d9b493f)
(br 194
(pk 8 32 0xda0f947e7b44b8d4a73b7b3ad514b45befe37dfd746d675fdca43db499be147bdfb7d0ea3bbd6a4d4a326fa715ae40e998b6617537aebf17ccaf4ceb7602e7944ebe503ee4c3918a6ecc05bc36618fbd3ce1bfafb53d39df1b4bbd236176acd3cea55faf53d7bcb30d3b6cdb36c367ede9abe775a5b9e314bab4862b68e37bc8add5259392cfd1bbb36cbd2fb8b0637a5f29ab0dafd83189e67aab8f432e74f40f46fe70bcdf7b3ffe673cf56e67a1def84fe4da8c6ca2713f384e3c755b86c5ad2f3528f4f6a36d7baf58329dfca21717f54d5eb3085e08f77635a4e1fb6dde674f9a9fa01)
(pk 9 38 0x1362f88a32ef2f894fe6a38cde00849b48dd31a8e3648952e3d0d36ac7af57bbe21ae1b7cd3798e368936a55ebec84ff950d47ea33ceab24752905e8e515b9ab674b8667cd5f7e119ca54fca03b4986e4f97cd4933217d3c42a3e008daec9f674cf123056f8b5269d82693ba5da49522b971fc936afc93355d0d5d172b2f8be672a4fd231f6e774c1d81c7a315ce5d53426c068c35d7ca579826ed2e86b92d7c352d2968d718be4d61c3cc6b14f35160271e3e0546f768b7dd36c9081ede984c5bc316986eb72f46c5f28b9576d0133827473921197f097bc8360ce058fc509b7c7528aedca9e4993c71e930b8f819f4ec511931166647cf7a4ff29158fbad0edf6172f5c2eb45cb146afb4383b36b4cc9f336ae33950992e57f5219008191453778e0db7a8de67f0854b2584e353b2a4daaedb63))))))))
(br 99
(br 123
(pk 6 24 0x110dad9adbe2247086c06966a679e847742ebd2f754861f8ce7919ef278be736ae39d9c48e63599a39de430f1aeb41)
(br 133
(pk 5 18 0xe2dd8c9ed4e6b458addedf7b9f47b1a5b0eb9546c26f)
(br 149
(br 159
(pk 8 23 0x5f90cd7ecfb9612338bb126f14507764339811cbf73af745ea1938bd270f2ff9422eb339915b84eb722afb6339f7776e2b5767307866590cfbaa7db5516ea4b459d86e2b59fbc3edf5d72d3b49b3a8715be28a4b3534d92b77b989aabb3e88874b61f83ce4e6c235628d65b74bd372ebd6cbdb6275be680f446734ed7531afcd26a6f2d84cb3550824699dc93ada66beb73d46a1b33ec583fb0543859356db94361faebfb3d)
(pk 9 26 0x6b5f72ca5864f36484ceb4dee05c96d0efc8cd44ed17d8c5049fa4da6749d9c459acf4d165e8b7e4ceda2f958672755cd2d5114f49186727db3786917cb171988374f4e4bec3deeb111bd8c9e19d99a5576d6d96d740af74633aec9d2e926ba55d3b16a75831f726329b6d8d335967a88b559ab733bdf684eaac24f2396dd5d974abeccd51ab6cabf790afcefc93d9a3be2d8adb24b13d38d532a76daecce7b4f0895ce94b6c84b6d99b2c97e5f64f5fae8adb5fa9719e2c48d43832c975cd3f007a7e0adf4da0807f675dcd92438fcbb74cd4e435ef0d7f2c63ef552e1e0d65988363506b4ac9438c41f73c14cebb09a42e539033dcf4c8efc5c60f55c4f5f975b546ce074b6cc1a1dee7da97e9e5ca72d5079aa1b3d64adc97b487822efe45d6710f2d3d2b27a1a35db03c969e8db4fce5cb761bbbc28953c5))
(br 159
(pk 9 31 0x1eba21a7af76eb0daf909750fa27bcecdec9697e4c6bf0e8d8bd4d8fb837f49eeafd98c9ecb4387ed617576376907dff3884ccceb74c45d0d99fad4675a7a3134c8632ef6aa5aea3727526244f65e68677dd0ecbd9a1784badaace97b44b1d34c4ebb66975b42843e4891b354a1ae74c9733ad20c4a25ca4b75b597f764222095da90ce4b590d9ab9e521af5db4ab9ad12a1c37bbd214a1efd8dab84a7d8d87817fbdf024bdb343b25f91982ea59d5f8642920c1e2432c6339288b5721619319cd64255c35377e895ab9cd9b6e34eab96d8ce1b895b2bae6bde1b86c6608dfaf77e44a72bb6d85d0d750ddb66afdaeab7779882b7b9aa1cce332177b0d7e106315d41f5d9644a1b81fd606fb11610d5ac2fb0aae35afc4d0d6826fd0e6a55c66596183c066748908e3399378324d8c691288cc66b7db9728cd2f99c2e2259db9ec5)
(br 161
(br 138
(pk 0 0 0x0)
(br 170
(pk 7 24 0x870b8e3389452e3173cf6e57d88dfb66c9535ca7025c6db7b92577c4d1657ee7a5ce6317de0d4a410c81a7992a509fdfdb94a23d64f509c86e35bb066e7bf18b0b552d5707eebeb8b2321927aefef483119aeda53dfb0f)
(br 182
(pk 2 2 0x1750efb)
(br 108
(pk 4 9 0xe46ce6b76d1285d04642535)
(br 188
(pk 7 25 0xfb13f4f4e3c7575ddb06731977b54d503f9e99daa172f1cd4849ed1ce7b95b894a41bbf20f8919754ae4d169c9cf23bb0be64d1ef14ecb3d2928fad56ba955a5c2023a9c7bac5f396cac19cc65ded50f12095b3291b55c3507b54c4321933a5c6a9f23a891b0c6ce652b76d0d4c41bbb35a7b4393fae5961)
(pk 9 30 0x2e640c34034d9b2fb09baa42c97781a8fcbe1a9b21b688e3f249751b386ae649a9357ec671ba092926e45c7ca0664c3865b591b24e61e425294dd9b53c00e94d504a5ca72c21b3893c1e4232ef2203688b44fd4d646dfd52e86ac29b0d59c93521ae48826b83297940f25778a6ec2ec9b7c9b2960c65de44032b28d3d3ac6259aa1c9b5decc66c1ec1909ccf7499a29b7394a4debe1fa1cd964836cdb06135ca7242064f73e7a2748265ec529955618f9719b2221fb2576ba87a0b2377a8d3a88d6e7d8fb51819b536cec175c1bed16a9a5d7ba1e59f69efcb24858c9673cf08b09c84d27b06ef75d11aedcf6ce7a621a2c927b230349b1ad560daab6cefc176a4cee5646e9dfbbc9b03b274e66ab919a8237d500c6cf2fb13f75ce040ec9e1cd0414661b75f564cda4a72ef73d6e17d9d523320cdfaab1ce7a52978e758b4e98232b4d905668d91687ea58251b3a7a6fa1cdc0c03415205c6e5d6d18b6617c9bae55670273d365f0c86c945197c19c3b54340f240b8cc6d3dbb0b576376d63ec943837277e75fbc5c6a6e0cd448a0c87bf39bbd8c4e8795584b5557))))))
(pk 8 29 0x53b6cce351efa20f6ea9d475da6c85922d80d4e5c65564334dab7e5b22db0dbdc861a8fcd1f8e689695709a11bf06a9b27e26d9b08f3d830f8ad95726c8f390b24e73d04f47196166bddb667538d4f7d564add3bda19d3d49a8ef7d13812e33742b554642bf7b22d7e5d6d38116ef77c591b2d1357ae4e9d6b764cabb244def90afd77b31b60f9e8d45fef09daa9e7d826de8dcfb22dd7787e55c1135c227ae30066b2e06a79219139addcf6e93ff67a6a879c833915077e0a65edaf6dd4bb1f73c9d3983ce6ecc26167db0fbbbce9ed0b5b570a393b6652a765b345f2ab534d9215b85c153b6d99d3d09c9eb68bd769e5fefbecc1de97a6ac97789))))))
(br 176
(br 138
(pk 0 0 0x0)
(br 186
(pk 5 15 0x699742b2d1236d7bb9c6bac624200a9c668b69)
(br 168
(pk 6 19 0x6aa28e301df9558624333c4692a2d4994a9c0f0f5be334553a8e9d24fae07f7925407ff0d89d2b9900c1fce15cd776a3)
(br 170
(pk 8 27 0x1eb3a441e63f4769274f5ab7e5f9aac94b8f77c7dea83e2845094a7ba29c6e45eea9c9f714cf8451dab841ace2717ecedd33ab035d5c23cdd947d5b742a671139619a6e743f58fb0351cd5dabe46e03f55f65d7e9c665cf28889b419f9aca2cfa6787e0f5ea8fab36993253f5f81b4af0217a8e1937399e7ea43270dc71ee8665c7d36ec5a0237117c592df33b91e9a641c34384307a08cc678dff606da6c4747a6ab95b9abc22478b61b7c2a97799581b86f0547273900f7c56a0c97338d541ead147af7e70d5cf760f67a394262450e32b213acd7bc01)
(pk 9 39 0x4a2b64a1d3d5da4aa5d2023169394ebac6a990d3e86c569e9680da75f7179e0d48e51c4d0ac35493d220defbdca3f39bcbbbf3f8781fd71a8e49cce24e2949bda46a2703efcce0a6c9fcaed5a2c841d338077445a134a4719bc0d7e29fa5d11bf4c9fad5c26265774219f754ced0114fc6cd5251046c0f09708bf3c8e8dea89d29f862a7fe6d22c0373d56accf0781fce29f8d1034e8ac5e0e8dc1b6715c86dd19074c43467a3de81892f7e4faf3291a81b7f564314fdee1a44613148e0c41f32e773c44a437142fc6a3a9bcfe8a063631699e926126521fb4c9cda44a07bea7a6715bdc34dbbe1b117234d1d3d654d5dd5906d152e29a3b75bec7c2b6faddaa7330231691d37dd80d48926a4756a8366e3a29974f9348c227c081978ebb03b392cb404bf5dc46d224d47c060183b379779184d4b86c4acaa4775c9c0e89ddf27b7e2b8d978e59077084a4e29f923984a2628aab8f4013ae937dafe9c1a7025c6bf64625292c9c83666c27f7b81adf15d3ac8c29f7a4158703fae428b378d7bcd1088d52bef854d531290314e951c7355dce2706d23bbce401a3)))))
(br 183
(pk 9 32 0x6f8abad26c95d89c364caedbed6c249b92ef064bca7d26ffa92fab30f79f636046dc64a49ad84e143f1a46c96bf06edc9c5d75db445d61e1aef84ed2de1aed93c2ef79de6a4bcebdb3ee8ed262692ec585b27a72b898a71373fbbcc2e674f4bf0c57ff69dbbc1551094f5a27df98868db609a2eed9719a6da33b59b69b6889b1783d47288cda4d9b4a151fb8d6de07cb3ec4c14130792f4a4c6a1a86d44bf2dfbd9c0dcb31824d5bc273acc42697b65e849b72df94ef4424d4bc6a078db94e52da67a574085707cef6f8e9de3c73933c2ada2a7050ab56177db69ac9b7999dce5613dd15d86db4646a1d40b4bf86498ed93601071e38c13264d8d99c813563e1ab9826fc03226132724f4c42f8a9274e275573598748b7294f7bc2bdd8797fca2c8e3381694b2103e2401565af249b27a4d7e32c618ec49e97d3b29308893659189ac3c00eddb1081e6b61c9518482a4cd3eadf37c6d7e96699ed1dabc5)
(br 190
(br 138
(pk 0 0 0x0)
(br 186
(pk 7 24 0x49b5768d4ba676faf40c572136592ef1a69837cc1b523004b55a6c28e2badd8fa25583c8c649335004ba42e71af5076004c9e772b56ec25f7ed1391c6395cf7e3e0591bbd68e3397990daac2b9a9260ef2a25ed4e8008d7f1d3212b)
(br 194
(pk 7 28 0x57d29309ce703bf39db34d825d2931acb34b3bb4da960ec011913b45b5ee00bf46be4ef75681806a3e7d09f9e19a381fd508cf92ef230c97c35976e9cb6cc40306c893f04ba5266cf98f407cc4016fa2dfc344febb036919f5617f6c3eef6e9cb94573d24709)
(br 188
(pk 7 23 0xa6f3b6b44561bea8369b5f85fdb228adfc012ec36db5235193780a8cd1cb7d515a6230e77b7144ee7a3b44d333ce9965ee7300462bf37bbc573d4588a56fe7d39e4b2725d1dead553447ade78ebe4d5b73ec63b627cf3d83129c8ea4fc011e832574f13f561e452297c5749947d3e41b27fb3)
(pk 9 36 0x8ac3459ab455c65ef38026ad3c1b6ca7a2b07abeda29e719fc7aef004e793365be0f4af543671e66cd14e8e303b24d3d8372b01399caed3d7ab230ce71ee99ab9e397644751474f52ef8a22bfa1171848e664d7cbfa666d80b1f646c19cb9e39cdab7a4642bb1d49f867d10f46e52076cbc854d1aa6b2607f3802ef6fa6c45739c7922475eaaec66d09bc8c9d5c6b55b2afb1d474ce313f562b0c6e79f6c32dac912f4b14d979b9c2bb6d3651f569eaec6afc4b2e303b2752554d36467bd175162b534aeef1af312f9e4c74d3cfe6984a241df8e66e6da901dae306c0ec0c1b350dcdb26570568e4999c6abf3129a2b6add9aa4f4ec5148cdce2f81db6b56595869b122ff6ca3ebe4a5cf60ce64f4f9728c88a931a1b3eb56498e36cabb7281ded63e2e3278f4a3e3ab2324d48ac1ef39fc4fdb5f878736db326b2f299317c25cf1c9d738d53711836e7a9aff90d3e44aa3b06e563e733933c728faa463227ebb5f9769dd980ec06e76f)))))
(br 197
(br 85
(br 138
(pk 0 0 0x0)
(br 66
(pk 9 32 0x689b25917c169471865d32956c38f66ff80332ef0a9b32f99e3b061b302ffbbd6a6c4d896d74be4189b181a5d94302b717e95938f89b52df213f3cef5b91295442f891496db4361255dd63ab0871ea895f164bfe9e8543c19037353b7c35ef610d9f52dbed589bac4af33bf55f66ab3a8e154f5b326dce0092c0f1b33a8f1467138d47a7dd397a7d0fc1f654f251398d4c083dff03c9448d836bd2294e30fd473385424a2df7fcd953a7a22c9e50816138c3d6fb54e66b5186a101ed65c6d99ad28b7c354a154f54e129e1a89d476ab941f7614fb453f0f4c9f4ff99d146c3ad4950d0b86ccb9c09eabac621eead812797c93e9a1883dd5a90f3abb3354c935126d0927baca4570f426f55e43f73e02610d949847ee725195d577eca026287eff9f4968b8435d6f3d515dc7820231e19e8568d87a4f73adc35673a85bfb195d5121eb57a4d50d1d53d36eac3c4950973a7a7d3515c62c2675106628a59e8e2cb981fcf0d4d5e1221501e032d964c8d4aadb30e8624fb703f54e707a6d4e4e1a89c1f77262ab31b2488c74d933aa6b9586d67f33cd325a128e97ce0a0f77d464b129ea9c016f)
(br 50
(pk 8 24 0x6d6c9cc36e9ebfe1213bbd154e29a3df81b22de29d941d5135795057273cb0ce3dbaeb0f35640929de5b311cf49adac81c7ab22d6099bf5403a0ec6c25bc9d2935495041e6b1881834338deadaa5f3571f3985401938a39c6221e25088fe71f784e25c7c0f6c947a53d46cff83f498f8894e021acb667e93fb650d9e93ddf6ab91489c1d28fced3d0d374dd52eb129ba251b0f06ef84e03c04b709c1964257324dc9470d6b28e3133afdbc6fd5bb3552d756ac453d7385504d675b3894638a6a9883613de41bb0dfde59739f58434ce5f12c9c363d35)
(br 58
(pk 7 21 0x16cbf5db48cd637d766b73b6df9b2a373d4a3ad53544e691aef1f13b52e795abbf20c7f39cd6a74b6f8f4d5a3aec0103caea36f960a2b9f63d3544cb8d4e4eb44d951a2b9e4d86ab27ecc0f734f41382696d5bb1d0a895de9eb0659654aac5f53b09bcd7a41c65b2e33a6c953b1f1ac3c5f01b557629691df8d3bda41b276ac06731889)
(pk 9 31 0x9c368a13a3d6f3cd36e2f9f81156d34ae31c674c9e9d28b75cabf77838fff93b8a28f79df9213ab5be73cc58f93d3a0d97d49bc73aa72b9e556e609d2384e2075436766a83b2ab1286cb6648a2f8aeeb2cb655f9bdaac7c1a64637a3550213a647a1bab2290c575f869be7ac223d6910d1f7795584064c9ebf69379264f37a0f3c755e89585ab6a89b15c2da043da38940a133563d004579d93bd5450d06de99368693dce8ac7dca6f6af9845ab9ee547315a312f75434c9ab250c6dc259e854312186896ec6d32c7c4a08ca21fb48c27068987a0a9642e5ac0f15c3613a3d01e5b9d95c1884caf6ed127074e455841386c7bab0c4d48235510777cdfbd28e4d86b175415a3d0054748ed603c4e9d0bb56135ea5b0e99c6ad956e0f53daa7f004971474d0865ac1d926359acf435b48d15462296425b1a2ab75b54fe29f9b2420f648e7076691b583bbe73cb26c014f546de0a857271299d3d13c4d1e755bebe4456f8d9a82793e78351b0b94a89abab378903)))))
(br 78
(br 138
(pk 0 0 0x0)
(br 170
(pk 9 29 0xd92e30e3534ce9e93f00426df12387a6dc5005d76f89fe4981538c69e18ed8f5d669854ef1321b66e727891c9d8621ef8644f4728f2c33c4ddedf6e36cda2671993d2f540f523f9bdc6a9905fb61eb0d474b8a41bb15a2777a5b5426e42b36f56c1b742ebb0a9f5aaef19ba3bee7ba451db6677c5a20760aadb23da693d2dde5c7a5aadf09ae57a46da28096d1198cd271c594a448b7d88b2477bbbce36c80205c94d827159d6863e69eb064f708ce6a432047a0f6f87d1e8b8565bc16ea7a4d98de7f620584860f410bf5846edcad10a9a3aaef00415bc8a52e884c9edf538d071aae7290cfa1c64e21923902691a1da7acaaf45440a0879cb7811d615e566c476cebd227a276aedb7b0641c7c55f560d06ea8559a5eb182f1eb016d847569648e6466c64c4326a003b6ef102f56a9c7f5b655f20f60d8fa0b372317a431a6acce431ebdc811aa370122d441b140bb41e98e119c86311a923802c05d69ea0b0b56060d628867e708d09c7a5ec10040a8d005167a103aa2282b72185482d230053d034830698feadd8273ad33b75d665834173b7d85ab2883d313ef5415760f65a2a7b47bf)
(br 210
(pk 6 32 0x6964bd5be0088bcc56fb534efd2b6ff9cf2324e9cc95c6538d24c7aa301dc52d56ab8334ec7c9f8501bc0871a745b53a6ce4d6c86a4d97cc949b4e19d7e529d3d7e556bb)
(br 182
(pk 5 22 0x4cbfd513978e0d156ad04e44d86e7857d27f1a8cad9b24da2337a293a4f)
(pk 9 31 0x36cffaed4773d47c5f13b6dcc20227e654c865d336f0cc8d869b72a754a357a655915b7920987a8a4d8181a9d357a43f3ea7abb72b6d9255629f945833fb64692232e32ab7782a2803266cf90612371e2f9fc9b019d3604498d4f04f689f7b64c48dca9d364fe00a2b7d4d34b6d2b2464066974fe2696d649cd161a4f13c7ae56ac0bd3bb6ffa963e1470d15c164c48d3adb7a465c6a6bbc0169453f9365564f648a7e6c9c66db784d1b4fb9726eb34deec977916c9130c4354db64317f111f69b2b07a96de6dbae351bcc99cfe5c61b7ba8e1509f38b8cdfa27a47be008df463f84cd902c9bedbf146b4fb51e25466e9a516ab755b013988b6dbe9ec6779558101348d481aa4627e64b9d71bf02007014f43401b199c6abb2ba2c5579569bf34853f302bf51d8099b2963615d89c4452ce5f8d8c6bc72fc9d69185f6f1bfaea555c6ac13da1afb0577803266ca2b24ffadf48d5e96044ecdeb41c6c972a74919fc88d558073e49b155ae32784d37afed56063a5b688df105fb5faede62b614998c064eb0d05d6dac91a4d257274a7e88df13188836fdb52626333ec62c26319a0bad369e82ef1db8d3d74fec97dff397f1664675ba74609ef826015b)))))
(pk 9 26 0x30bd54d159d7a5be4f7fdcf288366a6ac3d0d7384d1457399f477e14530990fc3d759889418e10dd1c7915eb83249eac9b28f485427ae4f09ab8c1517728c651b39df9193856a3dd9de355ddf815ef33b9cef40895ab2fffe821e89dbbb633b4afc5f5d8c262e5128620477f76d584eaac96bc72ed3633aed8c27ef0c68c74bb09bbc9e42dd64b6cfe5b1545054696e6498b56ff9c790d471404dbe528bae25138955c1e84e3d23f6f309dcef773cc4314eb252c843131a6c13a0456b6a313a9e5b8913dab12bdc62261abf8257e3425df2888619c5e4e824f0ae2e27db945be250c98d1c2cc8a594d4f6fa09449b3f84c5404f0637140aa093a8ec927add15d6df28894c7ca0609813277792ddebd1a333fb48a84fe64d8379c15c4e0814e628b64a09cc57ed2c9728f42718be89e363e887ba09b4706f357507a0f82b7e085715036077e7f4503d1b2572dd859f7936b73f8c57ae773cfada821f8202205661f9f4362e0dff837344edd0f76c1a1eaeadbd587b57)))
(br 92
(br 138
(pk 0 0 0x0)
(br 204
(pk 9 25 0xbe0f4d44f0758dff758d836a3e758cad863d584ab7a3e10d525468efc3b288b6d7d8e0744847a111a6982ff312c68903287b44c1d82674cf7da099de64954086b2424a39883b7eeb2b82b9386347b714d1a6b43d4f062bf0f49c242bcb27eca06176fe984040c4db38da9c62dd77b0a88363127908557ec368b4b24342f80c496f472762b6cf306d457a75b4d34daf3b709d3651da214272b28fb32794715c1539f6b661111aaedff4b2787af51a51deabd11dd29a24221eed81b1ac3de68aec277796406673509f69b60a9c271e9d72de90c7f43718081dda9c63473017226c345935db27813b7952b8313fe6bde09a3c5c8c864e1e9cbcc3f159f4dd2da05fd35e85d75027049b3a65b5d486621c98f38311ea76fb5d5065c43250ae2a07a624d8496c96570d82bcc3234da4da041a408a8698d7d8c5255e64dba60bc5b31eb8da6274c3f0b8283e4db44375607ef41792d1cf325cc44a0abddb0684c5f65575398ac2a21991084cc612d2fbcbc3f0ae6282dbef00edb61b09d032ac3d1d5044a41d5b9c2bdd91063da25480af525425d37387b7e1382a35a42e1ebcc4ad5b9d3c74c15a5f130f2505ea1f8943d0db6c50f)
(br 90
(pk 7 27 0x31378add01b7d86cd0db5677899a6f34b45b9d831289d76da6d5f8d26c1339cdc3440cb4bbbc151642f306a6c4a276e5761b8a0d3feae8e778c6093c189f5f73b6d09d19a38d7a88af483b64f03ed20d4d9076bd49c09d3d709c40a6c346c4ec595c3269192712a2b444db18893d7edb1e83623)
(pk 9 36 0x28e0ae2059f0f5c25142a6c4778f025feba8ce3d04b66a51f9e2045c45ca19195c2e6a671b06347e705e2277f5c9c5350218a5a09d7de251517b61b6272468d344a82651f58c82f5df69633eca516f8cfb61351193a8b08b5b51f237da5b7505ce9b3246a2ac833f5c4e810d128541b8aa74222e8e352e3188a02e70d6fdd914b8d8fa9c45fa270986a3547610ea2cdb777e356271d6f8e328e9b28a2311728f4f73145b9c26fd0f5149b6ac34e04c6793997ce3ca2ca964c315c3dbf1104454f21f84dab4bad8621509b352e7f38c4a3717a0a96135b0ea5c6eef18938121ea2ed8aefd288c5a5b28dc4a27ff9ab7b894365f877bdfa8b842dc9cf2eb288d99d142a4dd1c13b2b7e4d8e32c9c0895d6538556f940768e264b40936677982a2c3d7ba286dd817d7e276d83056298c44e6cabfe255389d7684a68e3f4f5d5709d2f97f91869b1f5d3c8a2239cceeb34de74d615e8c4bfd5b946a222f16cdc5fd1c5d043104e31bfa38fa3622d5b949bb71d36118a0836cee55122afd08e7bf2e32753c13279097e57df03))))
(br 138
(pk 0 0 0x0)
(br 66
(pk 9 31 0x351140f2a2f8758d7c9b41da726de6409a9e4da130f04db5f7546787e0fef3bcea510d489167a1536a2cb87ee11118902fb68a5dde6b80863ce14e6a101634461e664d4573121bfeef51da23a9381e9a9b8c9d6efb25d1cce2b67a4bbd3556e132164897bc1e1ac504f9c011b0ad32e71d4d535d22231287afd0b855ce008c514cea72c88ffc5b8e99e78a75b9452558d3c3401995d4a3e0f6461ae5457534569815f2b268ae5f06d441b3a9ce2b8e8d3f33baac3ac3606e9af928a7a2b9f5de3ab487f808a2e7ff85fe785fc904d202fb7ab54140112b7890d1456934df66baa4f0d6cac0479517394e4e0f7fe0d891173f6625d38ae9e802154bbbcce0300f4332be42a97129a6fb5e802ef131d54d759441a443ae70d133b502111f9de0795c6c32597d80251d2080e480d96e7354ab216907a6dcf5b04e64b2e613b9e1775a8e1126dbc1e13b9964ced5bb)
(br 50
(pk 8 28 0x408d9d4d4fa82796ea5c4a2b87bbdf1c3f018376ea77399c9d95103ff6ca13ac9de2022f8b735c26f8177b6521129020f13d348a2a77988360da29643a4406ffbf4202c2d954d727316c2d8d89d024f41779deced948a62a7079cea8732bb54826b7636b452e1e730d6ab665b5fb08e607471471acb03f0b9ce6b718bbc9ea7d58357383c0c03076ef51d76e7a2306da2253d0054ede7387c802dd05e4e250ab54f2d9462ca96435bb00e8e11e7b49cc22e701)
(pk 9 33 0x9dc9bf6833477395019ba44f2510b89d258ad310f5ff75afc9f952b9bce6556c90a878065f08a196f80af441075cf2baa464f692c93dd8a2ce6d2539e7a2dc0f1a64261796dff5d875d66f603aa0e857bf6d6a84af928bacd43542ed999e8151c7917c86d507cc46a657a9e99f560cea82cdb290c63aab73282eb0fd921e0cea8b8d580a7ad988947154bc51d681fb592170d692db9cfad59aa4a447b2a0b75ff0e8ea514f444253522b38bed9e11c834cf78094c87ed1a86a225708d48ce75baab3f022f648c6d10933a8e3de3b25debf005bc031a8756c4ebfe036cc3a35005dfe60f45751ce4341e0093dde67691844126aa3bbd52364c503c358aa91b24aad11b665b6eab6021d37ea815c5f6889e7e91b0d93506d6d37ad0bec6e74460e91693981f76018d778028ad9a6c35057036f27a2731075d301dc500eed921273004d5724f04b35d513bfee78c41e7200b9c9e069d1441e345d8c40127f3f4a236cc4ba39d36ccced5b558414a20086afd8086d6ddea3ea7)))))))))))
(br 159
(br 162
(br 180
(pk 8 25 0xd81b79f3cf42aec874ba6b078bb9ea136c7a18939cfba0f42bb4273deec4cf387063ce0f4ecc6256e83d36425ce4f470361352efa8c6a13aa7384de5ac6222134aad4d3c9b2cea4d3b52a1cd32ef7cba63cf48d084b0c6733d106cefa76635d79d8321974b8dafa8ef3090987ad5764284e5d65ea51ba76f349bf2eb0eb7cd31ac3daa8709a8fde764d1276ea76174f41435877790a9a5b19b7caac258679961b68e88e5be266efb6dab0a823b6256adb2b95aa117021e050337d9cf89a8179cd54f46a370aaecce6209346d7aca8eab3659785c2466d56ac4afcaeb4733e88d1f7c5e360cba2572b243ad5b546a03b672b423952476fbada21309a1231ef7f)
(br 204
(pk 9 32 0x2942768a96dbe423951dd6332d99f553eef228d9bf9264a967a33b245c23d0a94b6df5d3648ba23691e67d7c3a5b778c42e331176c48894b47cc52db52b740eccf0d854451d8984794dcabc36423d19db7ab3c9140f50e5e56338846d5582e7968b2426f30f4c9d50eb6e7629a683d3670c459e884acb6790a8f1450aec99e6c874bad16fb1e09da57c40ed4d0a9559762b0c8f0e87a5b1592f44266a28e44a49d476f3319e409cb25856adf17e6958657a3cd5cd6483596b63336a128e2a17339b20512db15bbc9c06cd12347029756c0b3e4a3dd43191e3d6703f54eba1da19d1e98c8f66ed6ab0d3b28fe6f89475b18955e020e4768ed5e794727449b8f7c1e958366a174fa7b7628e147e68e631e91e426cb44b6ef4f5e6d303645dbf331bf4a44adabb6e8168e9f13af4f3316742a5b6f93d1de7)
(pk 9 30 0x12f3b47377e2bd4f94c2e150d75586fc8266792dfe3b3cd6cd51aef9b251ccc27633c85396147f8728eaf6b015357f6a82be3ef07a8ed9c111e8e3764ce31602a69de14d6c7c4f9aeca05033bfe2ce9b23be599e5b674d34f9992d8c3525e31c3023733d05565e913557a8e7196029a9993d0f729adde156d1773ea6c769d9b5c99cd9319b7e31422439ad184ed575946ce8ec1ee18a43c1d331863d6b3544e6a0d5fe7a78c363507f79eef26d8a87c9067778fe973d60205d95beeb356ac2a1d35b969496e51d98c620f3657627296dbdd8f37c6a5d619a69eb56cbc9d2dbcd47e702a22997c39a6276193d318a47b75aac334cc37fce93d6302cead1db399b677d79e437ca33d354a45e78ddc9140c8b8f82703351140f404ef132f9a399d39ecb92962ab0a24438ad2ca3ed8a51c7abd4fb0dab07a4edf27f541df725aab228563b534d30d17e54fba8c6ec7ce612f36ad2d8f12d47e39e84ed625e3f44bdc719ac1b0f8af8bd5ba5b4b68874b71e9a67d0c7681193d758dea9142a33e1875e6dd0782cd37c4fa1ea5bd4b6f261975e6f8b44b67d5eb7cf2c781fab07a154b3c93ed8ef9e947da3652f3c871c579b7c2a1)))
(br 155
(br 121
(br 123
(pk 6 15 0x1fd7b6c8508d520213de51b7857a8de33892dde3ce6b0bd0a3f967f3e9b66b4fa5878c7a26d98cef9f73)
(br 108
(pk 8 21 0x121b2f56c450e4996634f39d826fbbd43a7f0ae7f0d7b879ac12f72d9f6d61a8421378fc1fbd74d1856f71d3655fc1b9249a2ce8c74dd61f84a8c935956b0c42c22366903724d604e9f559bf2f78a1c623d662b34c9015b33cf7fb1999346192344a8fd69a459d884c98a147de54b8cd3052750e1d3388afbc91b4769d88bc6f115e344790acc59958261c16fc83bee9d8b30a05bc5f6450da3116c82443e667a1c14aacd34ecf5d24e8e302adaf0249a1d93720d0e890c5cb651d43e5cf2c8896d859c14fb091702f5fca35be9a8c17178367f9cf706e1daf40b2d8bbecf5ca9ce58cdaf0e96c2f38a7cfd368a290a8c14e731c3)
(pk 9 34 0x35228fd665be553b2d95feaf71bc75506c1a9f7b35d63989f2243426f79097cb5d94e207d9539912195a633e926f1857a5c837351175b34e60627c3ff734b9018a29f33d268b8af35189cf38366142699fdf5e5b739f40663395916cce57e56f403390d6bcfa672b4fd319965f5b863a3fdec9739bc6a03c20d37abce41a35221ab596486f73edd8a626c88e4be59e783785689c5d6128a42ffb3af939b08be4308b965472b31bed57a1508f3f9421ef3580cd3850ed952d854e4789cfc6515faecdee573c3c593adce45a42cbb39d2c26b44977e88c2eecbe20bb9ed4c6de72e796c6fbd24c7bb997d639ef3d5cf3797a14ae4b6895a74de35e85eb764bbd4ae77f0d084e7b95eb0be24e9474c50f573e5a2a7cdfa51db0133adcecbc5b3688e5c7d187f7e437d473eeffaf5ce78879918bf9f255eed4ad98be3f859eee55e4b1233949a76d7c5729bf2c35f82a94757a391f82f07c524c6897e3a31bf9c9d39d3644bb1362bef978d164c939617dc0bbc492c8a94122b8dd7e8a7f7be91bfe252b24de5b0909b466cf09a8d97678dc976a2c18bef707b0b971f)))
(br 149
(pk 8 25 0x1570482e4e06dffb18d9de63c50887fa4efd443b97eec19660a92c85663e849cd9798ad7bc2d9ba9adccf7c5935e12f1bf2d13815d493584b31bb3597a762269bcd0ec36f8d12fbc3e8de5bf26257b3b0c57f78566b06b55daddfc5333f5815b3a1675f6c2a5193fb7d6a6f01e2adf608deaf76d9672dd6c91b3bc1209f796c315b356e37b382a34d45b05df439850a9ab356e39673bd5ef277da9d7863c7f6fcb3a2ecb0ded55e0a0ae5e778fcbd9012bf34cedb92c4d7e9386e6709dbc67fb09ed5ea17945b6b70bb7cef1f966eb1ba3)
(br 118
(pk 6 20 0x34467ebc27dc59d063127e2914254bf379b9f7f1ce7ba8dfaf1a6c56a376b1b1af271bc85d60a3318ad86faf1bb06eb6f88a2a18fb1b3f8cc17cd9cba97659f4f715)
(br 109
(pk 9 31 0x5c74e05a4935202356ad859a59bd4ba56d1675be79999e2cbc03ad5d92f13a7ab090abed750d54dfc6fcbdb35fa7c4e1406fed7a6f1d84adbef1b063575b2f67466f35682af26543f5d56ef35eb0b94364263b51abbfb2f21a94066f5fbec44b6593c46e326361310877f64e8ed4d0fcc6e6ab2cc44d1f75ad5be376119b2f216b05f1ac276dfc5995b94b2036ae17198fe144e530dad5c8170cfb01aafec4d298246da4de3bafdc660adf5a8d71d9ef84fbf34f8dc6fd5f3a8cef1cf92937a93ad17648faf2e9274af8b7dab8256c447ddfb45de9b3f85b6579caacfea553425ac51857aadce709db599abb9f094d090573db2b062fb0b7cdfd5824d6f377b7cb6d5c5f61db7aa139c73f9d79fdf5a7e575b1c305427af73b09deb321b62df0db91de6b6a34af0a82749b6d6c275da9a76655c39121472441f82f5c0acae18f11e5ad867cd37a1ad856bdec6050310f2b570dc5)
(pk 8 33 0x1a4176c962263079caddb607938395b317f1c8dbaf1a6afa4de51ad9ee33e29a89c78fece62b690689197b91121bae273dd9f6e218761f94d2d85295c945a449add717cab9cc3f5e8350d7e232acde1e0d09dacc62b37a760af105c6b2c7345068543b0fcff91c54fb2ddfccc7913a981fd7dec20304e426e367d12d979aadd86e70795a2719cf81e27d7a59a59b85d583ae7e29a89d86d40535cd)))))
(br 183
(br 121
(pk 9 28 0x1b112992151dafc9d52b44fb634ed86276ec13ee531ac534c7d396ad2c2ac347191e8ec1576fe03f45be49a38c91cd34ed86b55855a231ab0f969f5fbec3f096f1bd2db6698e31a9b29f49afdee12d5b25f63a57a29fdee0b27144d0bfb322bee2349500d8c734e9fdeefcb6f244ebc5d66798fb6efd8445f16f848efb123a3af39ceb2451fc1e4ecbd236dfdee1ab639fc63f263df216896c17a68c73e91cf262466f72da58ae7d3ff992c45d397b3ae6ab3c4719a66ffe5a24bc3764a363728e489b2c90e3094ce7896dabdb72a95096ab0e9cb2a6c90fd843bee52c8d4d94b35ae779a8ecf071a4a8d5ee5e396d11926965f1db36e3b689f7866c971a8d2c4d39d86d13c525448db372b7c6e6352971891f9d2de3eb6ce4625c622f33c4351d94dee5b36e59eff67dacb9c3c427d9a86ade0fbb6b)
(br 109
(pk 8 38 0x3eef44f8d920321197288b0a4c2aef06dc99266c38a0db3da2f8bb2097db5f6899ef8bb21e3bf225da5d0495c1273e4fb9934a21eb835ad6ae029b7ce72bb3ad1a6b5d968bbc66b6006262a7c45aba94b6c609f323b1d0cf7c61a53ef9ce4fbc935a134fbdf13fb685e6d604aec643afb13b56f352825aeddee0b47014bb1314c6d5c3ac3478c66b19e928e310da7d6af3128d431cab61bcbf2d5869e2359387478ed7b9142863cf4639e8ecbda41478df9653e48e316fb3ade22e90182b45ab8856d6a355d96586e77f)
(pk 9 28 0x4b0e3277db66df259ab4899746b426b0874e56b2cdc6ab677cf99235761382a16d95c3767bac311a82b4c51bc62db75874e586d2bb799e25d4f9085d16dcd21b98d189fbb13fb86a4a048c55e3506a6cb3de1f89c3a699f4de5b156d1f6242bce050b62a8436f779a286b575dbf85b7f051384a8c27ab28f68684a4c457abf288257ed3ce01d79f60a960f7d3f82536739fd2dbc1bd79cf28423426510eafd7a177d9367d2db9cfea454451252ac9366f320980a1e595eafcd33f8356c54deb53ef786ca609828d379afc0fe7126d1ba3da4db460997e6eded1075a65938263123c1bbd3ea59fc2fab35613c223d14fe631994c2e0a993e82aa2966f77b57d604a9099284e52172891e6f0344b91f6d5a2219609eb69109fd6c9637774711dbed2da42fa39fca2b57b8268aaec44a89cdc5c6a0aed86a6de4beca6bb35b141880df16d12ad72f1ab566309b9d77be37e3b35adb228d6d1f4b24db1349b593edbc01cb9f6b)))
(br 99
(br 218
(pk 8 26 0x5e8c47d9eb5453f319575bb3b9a3c094c1b579b84d13af493728e9dd94d5e060def0ac7462738c5c890c709cfd60ae9ee961ad5ab05c1f8dd8637aa72ad40c1d335036e8573a84ae25fecccd931f6eb7645349bbc8a58a347d95c9cd5720aebb7789bbae8bb21d690777d9a0ecf4e56c7913852ecb028fb1a5d9578a459e8752b8a40c6ccd4dc1bde73bbc74493e5de44fbc2ce3626f92cf49ef79a669123327c9b625a5f16112b39de9ef581ebb3817c4ce1fa9a6373da4e7aa04d96ba2734895cb6b58097020e9c605db925b4766b78ce4e6eb7394456966ab0874389a9ad7db54ce732bb9c3779c6c267a0db90ae4e6fb5bbdabe911a3)
(br 211
(pk 9 29 0x3ec28c285f34ea90bc624dd7a56bbceb62b45b5ba28cf2d139113777bd5ba5b216a8695dab5fb6c626b7b8cc4a4c9b6c5ea3987ed89baf4f272db2b462df0e909f4b603fac35ea5b0eb2f507aa0b936142bcec31da75ee86fab962706b1a84644543a4eb06a3f0deec2697684e3148bbed8875a89ab0d3e43a42535e241a0ae75b015e4d8f3d184541afc570d271146b62d5d8445be696b0e8ae43ded5b39d6d7d77f63335a0bbf3c467172f708cfbe09370eb6b49ee5715e4e1d5296db4c6d2df1bd1a765dbee29cce4453561393982dfadd5e89ed479ef64718b576e3ac066ccc90a6bfb4dacedb324ccd1df7e89739643506b4b2e8c670dcd5ad6f140b3b2db75ab13e6869fb0d9083c144feee74ec62374b6f115b36963eeb319a7dc48c46a2209bf446691a9f4e29311bb61869324d44c54ed97888502f64f1842d9b0aef488a231b23dbe031d94234c3356ae59a56c45d2f1b6df1318fcc5bf19b0dd623ce4b37f49ca76d7c66d585c9aadf63a0765b569db442efc83df64bf76f1bcfbe7399c83d15646f6982484bb6f1c6bf2bd9cfbf72fc68376c2aeafbb353620b6acfa17967e8375709ee1bced73d)
(pk 9 28 0x6aa7a75c7da6cf15d9cad977a2d7cd2c62d939a4e309c2c23de13d7b66d5c8f96078d649a6a539a28360da6c63677c4d36ac9652f89e56a7323c62b78ac90c5176815146856b615937f62db7b57420537f386ee73641e72c33190878ecbc16ba8cdab5db345ff38ad864339ccdde96df689bc1773b66a518b7d86cbf4cf4e778c6ad596d92c3eb6e9a7689da5cf06fd91e4288d97a9a6f1a96d7f2c78efb25f95db0c1a370aba9159c0a797d8c5f96fbbc3586baaedd69ef5c965627d50e8433562b71afdb69dabc1d31336405debd05d6c4f2cce451ac922852b89114282adea6cf55f72cb652b59d6adc0a271a8cf6ada0ff712e296cd364aea75a5dfbf59d7ba3390b5711391b9aa17bcfb25c56e98b563bcaecd451bef813b3fbf384ee74b08ddb56d5668d5d)))
(br 197
(br 85
(pk 9 36 0xc5bd9c6fd54ed861c76e430aa8e3549b7c1563d19e9dfa947611abc67f499d34ec573382b7d6fb415dbadff63f2633c5081d9b2246d1196fc956481dd115efcd335642fb4d9ebf13247f42351d9a38d44e23cafb4c9df3382e2bfdbe26989a323434a1872c2687b09a61d1feecf24dc461386daa0f5b859afb47cdab93ad99f672b55a76c33bc2891965a56cfb33c5018b185582b48f57eded9b57e73499cfb66dcf63e36b572cc93651f0cd9649aa33a5b57bd858fb94c684796f3ec2a977e79f38dda390b3a7f29dd8d32d866ad5cd16ae6ab5796ef1ab3a4e51d75394b3486a1d6f61b666793adcd5f581e4a79ef90c0fe55799dbb5ab571eb59f607df84e846bd523db4f3155a13fdd8870cc3969d8d19c4e691a92e94ae3129754f36b2bda6b702adb741bdf1cc4e34f8ed369adaba119da4c66fb5b7836676d1a8d7abab0579c79f3b4b44e642739290d3b61ad4e40b270d8ae0ad5c7b46519aa18b54f2d15fbef489c44ef1a6f8a8d4ef966aed1feec7d9ad271eb5946153b3bd2c4e5713)
(br 91
(pk 7 25 0xd60abc8ae679bbee35bf9cc9b65e78b6afc7f421e5adab36dae9af779afc2ac5726c16530da8ce9b570e9083fa658359a80de6ec91e6396f749936bf3f90c518cd6dadd3f8cfefce05b90c55edb2d87829a3cb3fad41ee7bb24cfe0f1ac7a0fad4e45713)
(pk 9 37 0x1befd93f6ceda0f689b7a4e5bef7779fc6d1ed1c779889826e60f42cf8b7f54df536184f768a7bb69b63d099cd8672441733a2b6b7dab9ad66adaa0f6d0da234ec06bb13976269c936f1cb6ae0f44e34b6c45b4d90c5bc6ab6b34dd8379235879ee1379b4beefc1aadcb181e8f3bc6ae96686b6b1f726f5f86d3b113ec264ebb07a476de8adf6726dab91ef8d2834118aef37b89b6965e2bbc67f378de26a760f5dfd98d9ab60136fcde076a6fd87e679cc63ee7f52b7ca39ccb1f7b5bff16ae5f9bd8de325e9274574506ef3dfa3b6cdaa9da9bf6a5393f81db4b7d92f199e1fb698c575b23c546374c4b6303b15d6ed177afc136bdea15fed925b51d14354a139339c3c44d6cd96d693fbfe0b4557b576cc28b64b6b0f436671cf3c2afa4548f63ed99a52d8fbdc15b33a61b15e94a5359a98c35d37246ce5f8c13e4ed8974a47913e3b46ef3b781b6f0a89c4da309c1323b7f5b61bcc1514db460aa8e3a3fe9062feef2bc62571ff489d8a6dbf49b66214db576728cc88576d27dbf8f4670af384dad9581eed3fa2af42e1adb778cb57275b37dcb14da34b5308a8f840bd1aecfe8a51b39a80aa30d4233e95f9360fd5a9)))
(br 170
(pk 0 0 0x0)
(br 92
(br 157
(pk 5 16 0x1b5b35184cbb2b31bcc3a680988aea3ecd4d73ca2db0e84f4bdcc93573b5734add3a7f)
(br 129
(pk 8 26 0x84af7f68bac63968ae7229ca857645676182b9e4d890ae098ad5c44f55b68a59abed75df9debd33c53f57b457e4e98db315d2022dfb812cf15ce4de917e0795db44899ce8a0942d59f6ff6e4b18dfc97a4da26e76b4bf1d6cf76d58c54415d082a3b2db5768becd310bfb0113645e36928b0a3c2dcb0992f49442aecb562505f2ccf098789415a5f176445abb6603c4ad857637d945ab2598ed34c155da6c0ddb6e10b969480af42e250fc9b28bcd85d6f51994c37144212337db56d2ce057ec2f5d9a6c92ccc657dfb4a28c4e445879e4c675b6599dab129e47fe71392fcc12140ab64d8fe26f71d)
(pk 9 26 0x138b6091b211a26e2829fc8a0f19d082e167f75b75876c7f456c46e62738eb571c884d33196c4e59151f5cc67d116c7465d6531ab0f780a73891b938fe571fcc4277bc1415670186cb2c38a39732dccf9a6d8594d84db3539c2a3a0df5e482a3a66aeb6d8cbf59a5961390583cd9ad8eb8d5b6256e5b39078b86c4ddd837b40abfb6f748bce0c7dc9f4835311fd6c090f6d276dbedeeeb13049a4d5a2cd189de633bf4c5057dc15eb09c4dab84e671b3d659179e8c0d1b2ed08359c1a15fabd03f96dafb3388909ba1d8f12b2badcf39017e86495e9a595786ca66b45b2b6d34df6264e0acafb67ac5758942bcacaeecafdbe276344a212cf6cb72b2cc509824b72c7d0b3d7692c0c67eb15115a469ef7d89cb8cae2573d761d46ca68189351939d33a3b7d824db2796dafd7a8e8db120927696f8779dabc9877b3b6cc833c435fdf60f4b4ed9aca9e46a275f84d6e19f9e4ce74da8c4bab)))
(pk 9 31 0x6d06c22eba8ec232bb23e5ad46ab65e97b4707b77b4f2478d42a6741e4e31852dad40f3a4657963edb4fad7c9daba221f589b688afe6356bb1bdf28e2e0e04ae65aa1fbac2edf26d91aec2a621915f7409e58266a5775b56d50a90befbdbc0f51f9cbb732fcb6ce1e7aa2bcb73b0ad4642c6f51d6a157799ce5a46a4eb66a539d78e76be901758c5e36f1afb9dbf7c16ecb25a26999ef35290bbcef692b8872a73879c9ce7a4b619b2ef7db9da269bcc6421daffaf5ce731934d5ed9851a04d73118a79826ebda25069a9b454a6e8b9e423c5473495c8f0d5fb012740abf3730558ebbcd22b9acb09d1b8604caef3678dbe6bb051abf4cf5b8542eef35437a77c9651d7efd5ebc5a4dd49af564bbfec156ef39dee786bcece3982e0f9d312bad7e1be70eb1be7356acf439b55c80cefaf0b8c44b0f018b8c2ad4f2e77e56e644a5aa8ece6cb7e03ce44afff3c9d31bbd5e035fad46c79301af759e2e7894c8c6c6406e7358a0d5e23107b9ed161beda43596df12b55bc4b57))))))))
(br 149
(br 161
(br 178
(pk 8 24 0x9e85417d5410553d188dc2ec9d2671c878f1b9d79921bde0d0ab56d40196f29778f8d5c7efcd5188343efb339e504c60a9728fde1b8ab3a66af282b6a64ef18aee1c1b9cf7bd24bdfab54380c6c9e869d76fb6e435d728bdc56af6d85d3b319e41ace1fa09470a8712e35a5cfbb325b76e0afd94c9709a36a4372933c2e1d7bc3afb92e34031d4ac52a4c2f459d377b48d9eedc0305c048f20ea9076cd4d54394cceb5078ad765ddf927b4f7523218c0d76f72ab534932b2838b0bd9a74c873a9a86a74c35936d0a6dd2758a652e99e8343673bb3d56a408dd66473de529f6e9b9ed1353bc376e58e5762838bb777b4977ee4b2b07b5547319f)
(br 98
(pk 8 27 0x14727efc1efbc36bb72a5b6db30d42a8f4e97fd91893629d39106e94c3110c76c3619d3a1751ca6140a6c9a81ac151dec962a3126c0cf5a6c994e5a20cf433a7b6a8c2aec6b6ab1274edf5348f3657ea3c04356d86a17086c8e37657ea523d267161a749e6700c542d3df78f784eb9972b01f88076dba70db91e3bb476ff9c423de0a933bc557eb532386f6c6731420d13eec422a170e457bdca670f73d1b5b82bb4778ad3866d41b826c505befb7e854ec8ded8f6673122dde6a268461c8f7b3654a2b39b0611935f8971b0f38bf49f170e6e7bc7346b530c54fb31191f1bb351edde8709afc1b4f8243ed89f4d26cc27253a788c1887524c9f236a5617b3530eda74314f213c9ff5b94cf635bb2ec3cef15109dea74719dce9)
(pk 9 32 0x13ed507cb21a8ede36172a9d7e721639731102ccecca66724c22840cbb19b57788753ad4142dfad52c95727b4bbdd70458d9c1b88ca73d00c131b5251d2631ed6a8a8d3aa36facf88bbc6e9ebf52eb5a32ed2c642ad52d3553a7b07ea38061b9f5a8f79fbf6ca9319036960641dbaa0de1729b5cbbca628ebb6178d7ef8b25ec2684ebd8d98e7a036f6bf3a6f30982b352d3a3743b654bbeca6bb0ab24e74976d506e7ce6ef4f5096a72f73186c44850e971b94db9f6b54b86dcaef186f687298dd3e1b06eecb5841b72cf4854d459c8d36a6c3c27d084d2c9ed38e72487b57b82859576d0a94a558353a635ba8ccfb613fee2dc9518c90e67632740f7554d33cc6d243f64fa784ceb959ab2c0ba7311073a55c9d5aace984d446ca94a1d2647afd762d6935)))
(br 163
(br 155
(pk 7 20 0x10e09af34ed90ec6157ef156be7c59e97be87090bc3acd0583c06c214ef1f9e4317201b89df6a1d870782ca4e55e37cb3d4de86db16dde2487b73bcbf12ba4390d2fec315fc121c293bbdbdf6d9829fc24fb8728b6dbebd2185ddf0e96c165307af5b382c26fdbbac6cfb04ad82bd4a2db3faddbfcabb2ecf327438d)
(br 183
(pk 8 24 0x2ec5696dacbcc96f1900d2d92a56d27b18280624ef4135325f16d29bec35ea0f725794752357e94796009cbbdb65b1b0dd776a2d86f9547a704d310e9a3ea505692dd3c1bd1fd4f5bf3d659b8d4ff60de593f620d2b03cf884ee3f316634ad96b4ef8ee30ef1d23afc3bc74f2b7bc18bec1d81e9ef33ccadde230427fa8644d4b691889e5635e789b33ba5f164afc15ad0a55e5b15848e38273b65780eda53ddeb41d96590754cafa75fb788ed3b0982f8ebb33de61d59de785e2b2ae6305a59065c6f5da5e8e07ee36dcf9270d5f61adae50dc6c9ed25f)
(br 92
(pk 8 21 0x7d16c34dfda599ba592da5eeddeb729d1c9b05574ef0ddb0cbc564ddfea16fbcac15a3209cc44db5b353bf9431a797fea5b6483db41d126972694774e79a9d2ca74eb661d2d8cf0fd9793d5e2b0d1216fd769d73526e4c9319b4e16032aebb2febc1e67b5a2bcd40b1a7d6eadf6c9d7a4e9eef7d94d1af526e4c31a7fc45b27d197645925780fac49bbe2593be24f31b5a49b93bd6e6adb005846c3132435b465de395ba3834366a078c536f51c68c35db16d46f30d64a09ea1edab75f8741a499d35b06b3d6ab0eb689369df2dad20ed93835120abb7f1ad446a688bbc274f5f8b3ca4e98c24f5db1a6e043a2fb0945bf4f9d)
(pk 9 26 0x325b4a6e50d03d6d0ad7b9478c116d4c9c4f16e9db75429f235b1933c9eef2aec63e2634f1d584e4621e139c677ad60c862fb012ab3360089e62eb29a8cb8d5ee788b2584e40c5b350884a8d8f99e29a8e1a1382f011470bf509e5c3a18a74c8a373be49ffc325f3bc1395413509d572db6bed4a1ac9417fc864e5d26ca2df0abf46f3551819ea679c86aba7f5385583db5f6391b5e193e83c25fa6f1f76bbcd6b7c5f28e2a9e0d09c88caddbe73cac26e05e6d18dbc1793c160396c93715abc9d85d6dd09db39713f544fdb24c5bb68d5ba4379a8c9cf2eb6f9fcab9bb0b6d5fa42709cde6351a09269e4eb6655c16af376eb6d85be1422e787845c9470d6cc3f7eb4802af75b7505be7213f7891b0baca8bbd92d99b5f8166546196f259aaf49c356883e760f1f95be2faea078ada8220c5477318c894c36c90e9c82713a64d8f98fadb946a6e4db54fe2bbb))))
(br 166
(br 155
(pk 8 21 0x1b119eb6e7c7d39e185dbe4f6dd7aca8df1705b2f0d4e9a5ef503656eb789f57b049f3257cb9b66d8adc9f70417ca9863f27df5d725e94b3310d462ce1892edb213f862560b82caa2da2090590dcce7f482d9b0bc64237dbf6da27339b51f42bd22a413d4e5b73d4ab319cd9215209cad8362415be06f230567523d4a7faf6cdff0917c269a86a9e93d72eb33ebe051ccc7ae75ed7bc722bfd7bc65b61fb9e29acc6dcf6d5fa035bb25f6578bbac36f26cdde151a056f16ccfb77a10aa50afd59257bda5daf8f6340a82c335ffb6cc486a37b0c2ec8ebd09ace623a6434ec5bef2946c2682ad6a7df6db37a834baf4f34b9585e5814862b3ef663d27)
(br 176
(pk 8 29 0x1aa7c893de3270d23f1b978a58dd75614ec2e4f77991cf7ca35e0effc19afb53c61d1ab9e516f8d9b4db86067bb7c28114faf3905364060084e6247bc986365af8e945be47b2aff8d93c0b651ccea259a852eab21d6d56ab2bfe272427c081b13d78c8542c1aa7c749edf78d927215055214db4324e619abdebc060a55d78e579f6f35b93be2b55b083aa3bbdea0eef8021427f18c3af0d791e32232f89b2e447a7a74189864e3a4789a259af9a8eea86727616d6f06a3a6f9bebd1189c7d8e9fcbad7bbcde9f3116f5e9e00c11de3fe191eb71d0a8c5aa5785bfe32d94b2619d7d551f0878a3d080223c9ddf3914fda024f37e909c268a51ae5a02c328829b2df1d46cb24d47269aa947473a435479089)
(br 197
(pk 9 30 0x3ef78074716637392d95e4f32ef2737b08326f270fc271f36a37a99b66cbde6a1b85406a26d93c622b5aa9436dc5790a901ad584526ae79d72db6cc9c9b229c93bc4f27d2a537b39ba8e5b0545b5f0d0b82dee2b6f87ed8bbcf23a83eff8062a02a1721b9a86bb6c22f910685bef0b3d02b5bd359c6e1b911aa8e1f94dde13fda2c3d49cde6f2c1296d7c3f5babc3456ef66be99bb60b09ed5be00b085dd677c107f3d14a5bddd915947c5f7fd3e40612f182d6adb6fb91b6a9a5841b52adc340ec9b364564f6fb011111edf6d1aba6f71d3d9d7b24d391957057a5927222f8a9416b6578189e26855606af17dbd646912f7378eb9e8dad4d53215c11e59cc9520a0919db20ed2582a083ba4da0ad15b0d3502f9682bd18b5f0d15bdd6e535ab34fb67649381728e36313ccb25959bd7a8b7c5f642f76d86b699d6a27af9f)
(pk 8 24 0x1e4372dd93242801da479b416bc4e51c1fef89d8675802a399cfd30ea4fb5163109c36561b8b9b6c60ab37ddea38c44edb619d448b3cfd200da674d3c0a4f4582a02b644c926c695e12db01b90c4fa5b2bf6cb2726d9ab9e0b01868daf89d3af3196da4c31d3916c3a06e78c5b29a6583bdec9270d54421b76fa55884548f274c8c75cf7fdd717c0663611a9113c0109edc26b452dd697048776c2733f796ee42edf288da8e3ba49b96df6884ff6b76d802eb30c017bc120f79ef927587e27d536987eece6d68af40175bbdbe84274b790d5279634271472796e43cadb489d048592621a9e414e62e7f3a6f))))
(br 165
(br 118
(pk 9 28 0x1c0ad56c7d3ac05b286ab23c240b523abe2a684d3a6d16cc2e33a62421897dcb21c88e9b7c2ac79be63f4412dff33eda62e855a76ec99e3dd79a674dcf79b45b3a514a256ef36f99fb47bd52596c99f7920904aeaf45d67bd5eec18935d1347b0b3ef2497d91ecb4931aba660f54f505fc5cad9df8e996a7c944e3d809cce05bef36d4391e6d5ebccbb26f8d789fecad56b723cd23602df38179b6a55be37e7906f627a365d223c8eda71e1e11eb8a59b08f3cfb16818735c66d0a89c06a4cd894f10e242243689fdb5aaf752afcc0cb0bc7bc37c54d3a6b60192e4d4d3f98f798e0555c593636854cef3366c7d7bed3d1b9fc22619a69fd983d3c49a1d3daf2ab15a76f7799fcc7b7dc089eb8c23d713cf1031979a6dc7b326dee5d439fc1e9dcb137cf14ad8a71f649ec2bd4bda5893699d2259344b258f91e57f64130e2e37b1d35b6adfa1)
(br 111
(br 115
(pk 8 23 0x780cce3500d0d1193a29d4ad8ba249eb49e1fc994e5633e46ec8f76acb5ebecce1f1f4dca77ba4d9e292e99c5232cced922123ccf65e69bd456c782511997bdd91c4febd9d4ecb6f6376bdd1f64a5592c9685fa78af486fc8653d91c3cc795ee5122c9af79abb417338a44b55a27bc32d4fba7019ec96b6c916fdcd5c32ff650b4d3618792cf64fda2587bd55e84f1b94be64d5e89573c654d1347)
(pk 8 29 0x12f52753b1cca4e232221e9f2760bbd03e9a5e97485d90329ab64d8c79a6a6b662b18fd126cfd21ef69c53e5f0ecfd4f79887dcfb6897f5e1793649aef7abccd327a9d55941acc877b4fb53bd4d1ef27b3af37bbc4bd7b9eeb34f941a194e537dd365e9bbecf726da60de8fb65cb825ee57ceddef36cdb64790e757eaa030e3a3e10653728ea9f3e9e73bea5fbbc8f7aaab0261fae57bc4cf04e88e232437e4f16897e240c22b62fe1e5584224ac27a9deebf747c934e04ba5579d593bf24db0964bd4b6d10196597bf22ba68f5afdadd6707ba38bc97b29470f6d9b234d09472cf2f2f41f9f25ea93b12539ec24d91a77e48328f26f89096d3b5d10e8325cacc7887b5fa67adf3401faf1934b2fad65e37670196ce6cd3de830786e1bffd5f473ec2cf551ff2876fdc3))
(pk 9 27 0x25c975e4f6115ad56e19176e82bb663d0e0a9bad6bc73e52c8b4cd8b2f2f745afdcf3771f22e1c3a8df083e175cb3d210961db31e51d481e39eab74c82a3a87eaf1b9f1c0d845f0c12ce7abf493d55a99c6e97119f30d3d1b0755983e22fd3c5f90ccab4f8dcc7a1cfa1b29b0ad5b7de092bfbcb3126b406117325d1c12df648f32667e195e12aac04e5faac934feca3a13bf6609e5126b34e2a367262ef2a2cc7a1d9a0abd86d6edd4f858456c63f6c01b6c54435798f6da7c9789057369a36cbb50077553065ef08234705abe5cef2d84b559cf190fb663c8773e59b5487659f79fffb29c6c67f6e7ad02cdbafc0463d9e4b1b1642cd7edb25c78b2f632f0d8faf6370ad7911095ee52cb55ccb4123668592e74d1918968a95d91d44ebd95f4ecd92f9e092198f1c62d3d93a8ef1f0e62465e46bc0c21af0912e276c3cc37788489ed6e7a1ecb2647f0fb2eea56b7dfab76e86f2e87a387a61fc543eaf0bcb0fd6e877e9f7bccf4f82bb66ab392f356d4373b721ee593dd535)))
(br 157
(pk 9 37 0x6aaece58688c8f5b84ed204edec7974eb56a00b45bebb4f46a3a13ed274bf323ab9e47b1f27299ccf272b5615dbae48e9e93d960083bbe4b8b8c4388361c77f254a35edac8ce05d718923b3bd82f98b7f54ac41197b7c4e60aa56923d641389d1b5bb25d9528285df17dbad7ef6c36fbdc85ca1e0cb4d79119d37bb6b0c3ed104d59a38af27217583dba1b24eec979600b45be723152299fc57bdb7c4e3152b0c75caa39bab2f8b3a5d0b06d3d5f8c493d56886347005bec6335cf63e964ed14f4622fb0b556bb310813b1e853daf2e82df164bedb56adf275aa356776c1b6cd361745bb5f67ba71b81b6cd4e134174bd783e57fb95e7505e14972b2bc26a5fe2e5019ea15eccfa6f79b9e1b75ca788c6ece0ad9a32f37c4e697af0dcf6c7ce632134b2bf0f4e814560569b0df153b181e4798d2f2c9caf1b84e0f33a9366377664251f520b75cb2631b0e0767cf1499b78c0caf7b33adf6c40659296eb98f70f136ec27190cbdda8bb1b5acf433a1b520f194b4b98c9dbeb54f76c10ccad5a4c61ee56db6667d54f)
(pk 8 28 0x2ecf8e39b925b7b6e7a270ab258abf24f429a42dbed99e33d837a462fca0b66df3a65d364cebf34855b0f136da55e373d7e89c1b410f1da20fb7fbc1b3d437de973325c5c14961b6dad44e2ac7177bf445f933c2ad052f75345b62a0577a1cfec318bd49f9e8cce2173622ade605f71adfc96d9d087d2d8cb09efbdfa175db1f06d9d6616c366f9e862ce3393b7edc5b4b379cd6a3372b9ec7cd97e4c7eb3d4114fc14ce09fbf4491ce9b7c2ad4c3d93b4b0b7c14e04e9b6663351fc6642109ed7f3bfc9ccef96bd4f4bd2d7bcfedf0bcbd68c5f91d342697b0cedd6c5b5ea192cd20ab7ee39342a6aef1cc28ccef96d94e4857a9ebc44b1ed56d2b))))))
(br 129
(br 157
(br 113
(br 162
(pk 6 31 0x1bfb48f13f189815d41f5ea29caddab3886e5f14a9a7c92c9d7c836ad14e0c4597ca8e592fecd09c2c331709c94bb2c8be1728e3e6ade473d607d9a8ace6b)
(br 138
(pk 0 0 0x0)
(br 170
(pk 8 21 0x379c6bf39d66d55e997e8ea602a22f5e5b479bf75f28df3291c6f991a6119253e2193dde5d637038ec365bcf6eca946fc309a38c757c48417950b22cf384d0d0c9a6416cd834171a7f664165ba282e14bb6a5da83cf3997ea5dd6c182c8475e78b53232a65be3ae11282f4833030c8597b6ad2cd64bf435f1211d44a434b93aec96437e82df6a736a94c5d6c37fc856a1ae564b9)
(pk 9 33 0x522936e028a135923647853fc2a77fce23240db54fcab509e4f7c0d8669bb2d2d17591ef7456d53b1806f223c4d13f65320c9bf9d4e47b651d5fa531d3b575836536480c8f0d45c23189a4bdd89c9f8cd87c76f1b0d23dd6255aa7b25154f919cea7e78de033faf9655778f8de27050d34ce991eecbdda54e328b7e3fb09be946f7c48f5fa94353636858369e5d7b9fd6abf09a5df3cde84df4560ccd971b6b25e32d349e5bee77c426bad920c98b789190d18da4db45868ac674d4a66dcf18d08c66fd21a246a316aae7b390c8df7c9c52e531edb2e55a89cf253fd8de26a56cdeac323d461913988cdddb45d6f70dfcec3962b57674d46d17f19dc89b01a93dca7e70b1fd08e89e9324c9e16b530b79cec2f61ce316f1d75b45149b0d23c9eecb660ed39e5463abe33e4691e541d3ddd8dec049ea551e46c7d7e722d88c13c6dcf035d8691ed29d))))
(br 162
(pk 9 26 0x3d44e37968ed16d1758971e52df48872fbe322c14e5495e4f766f15e5dd16c8369e82458665dbb671bc33674ec7237970ddf0a49f5613bd122e7949892e4ec270dcad370b221f48c13157addc95ee632f47a992f1d8e7b9df164f1911cc9adc1e2777c11735e39cbcf18ab08c76578c4fa18cec9eec97413ef580372f717db3688e54bb218e4a3b28b18d7eedbc0f6744e66dcf35f42a56c463c96f8be5dc125b7dbc6c93578a5132728850cea0c9dd977919bdbece02d799f57b46cc9d05d66706e7a33b9251d6b69b63b1c6f199d925287744bb08cbb39ee4c40bab3564afe78c75988a7f486e7b9289c45f25c6e0673e3b2c92f5e733c85c733d052ec6d6e250797a91334bb6b3c5037b5be1af8b242e6712badb33cb44b20b078c515e3390687287b4f2173f8951d93dd6820f73d515e973e86dd95580c0f0a13e025dacb560b1bf9e7312b554d396b)
(br 176
(br 170
(pk 7 28 0xde51247078e41ef11d3990be2c96d110d339f41486378de66bcda91c6fbb270cff6d5ef8cf3d08afd5f2e3eaef544a5795f7f6a6ff58cf14df33e5822deecb543ebb2df76592fcc869a696a54f0284a6744973e9f6e44a6719258eb565da8e9094ded28aaf2ab529446ec04652ed5391a5c98e1)
(pk 9 25 0x13dbb190c850b9bca44ef3afd7aeb0c9c988bbf67f17634bb9333dd66f3c426afdaafa82d5805479a6354a59516337c4de7907cd97d9cf7e4e14e891709fc94bd61298ea27e4b733f978e736a3e236dabf5d949c89dab3ebec59bdd234cdb9dc988cbaca60a7d6ac39ec41e4e0ceac6ece75a8f230c56e49a1b6fb9ca20ab23eaec1a1f73bff3d1ce903c44ea3811d5484f52fe76ad2d46311709c076c99f273759cee4733d01e46ec93c8ce713cc4dcf19cb3639c8df8e4ea1c613fc5bc2cc9e02115d83c2e3673888cbe2a6230eaff8dda414e708ff93b442ec20dc14f43ecf5c8359d808fab207a9044254b8dc43e989b8e44e644d19ca4d587a7a7d0b92806134bc738bf48f07b080f7351f5b9b2336b5e4234cb2bcdfd59bcd5d0613abcdc27961931e76893d723fb7ca4e4e76fb3d6a9eb45eea54b0329f54f723dbe3373d18ba23b247be3c4c4a4667d75a2db41b96d1bb1d))
(pk 9 32 0xfe4f6f498de1e11a76ca37f28879e63602822740c27d2453fb9827a772d5e4db4b77d6acd6331d5f13d4882f531cc117c86177596e36df126e67a6af061911e9ef531968e7651af940caeb3a8d8f9cdca220b278f936879a5456467193986f089e1e35d35b95345687a4dbe517b93d64c410bf81f39b669e8a69b4874e49b0d2d2758f82cd776279cad67923c2f36eaca2195dc994ce50f39cbe02f3868d8276b4d9cf9d09cd5e4d2edf39ebca34e19c22ff9c4e4f75a9cafc273fa8d3cfbe0186416bd841e7d64b6bedabc989ed32fc9ed5e752c8f6f3571669ea71309e61a77585cfae7b3a5c3651689a6134b5d83d3a358d5e9c9dc8a314d5b7c9e69d18659af88bed942e270c93c0d8f9759227dd91e42a34503dc9f456bedac724f73abf3a07e1313702ce02669d2c8425c2e509e4e3629c77657b87fb7bb3aed9485cac2bb2743a4da2b574784e75d1e21bb9713605e713c94eb9769c9d6ae1ddf1775ed5cd581a88067d09cc98977ea7289c3ca772a46f3998d7edf4134c4e3259098269b1893a8a05b574f0b69c6fc26aee5466bd51a613f3a9d2cd5f694546df68a285d5e67b5))))
(br 161
(br 165
(br 118
(pk 7 21 0x3d8fd0e594ce07803daa448a7e9e997ef93657a793d0a090b3b2c9d9a2efc4babdedb345c76e791db999216914908b90b7110b04d79eefc52926cfcc529b39a12bd3e555a9c99b73ce697096b)
(br 121
(pk 7 25 0x27dca1f9665129a5c1ea3217e9e3ef60c864b8e454b329bbc930f0b79c8892531cc778f8e7088586e76713ee7aa10ee7267b77b94e58fda82a4b726773e9a072e7270ec301b348b1573bf5aae7a7ccd99ce64c9d0a90cb32e37e80c7183c92d151886f66b2207f2784e98450b06e563e1497191f1fb577966166459d4dbf0e4e70a217b61b449e7f66a5dfa4322a3091b)
(br 187
(pk 6 22 0x24dca957e39124f35a3b164e4cb0c7ee5fde73a5ebc5955c87a3086ef732c10dca93fafd0e5568454a6c21b0b3e75786da2bab092f7aa5d9d6a6121394b9f)
(pk 9 31 0x154dd265210d9aa46cdb7e4da9a6c94c9ed1619ac92dc64bd55655babc733e22669ce9f155ccb7e9655b99024e65b98e516b979be3cb80a4eb570ddad46aa78a7ce7f1028596b24a8d4e6e1248ed125e1f2bd6a975e44bafc9fcd5551a3b047be4b4b9ad5ec22273427c57ec7d4af364974d696509a4790b95b4cbf7df1cad61af56e9f870f21676024c94c99ec9ebf35ac2af5a9fdeef89254aa321124ce8935a9d4af33a61e38a7e2aed5190851cef8aba25d357c3187ebf94ecf1116710ed5c2f780a6e32dad538bf56e050b63e973595ef17e4675229122acb08a12191dabc6443e3e524fbc9325a12e8930ea53d92f9d4e3bfc67b3c6a5ca258f803933217f0c735190a5c6e66dca389133d78a55ee78b326be4ea6b720ab2665ca37b502b9ce712977e2a2762ac9365eea579926955b7c59a9a432eb349dcb6ca63e7525f794c498abcd2e6e595be249b0e72ea1ce65a2a7b6fa953b490df93799e497b9424ecf2512ae876bd77955b7d4d52fe40a893cbddab96465cfca4b21c310b586459b977aea0b0fd832194c28e708846cc7d2f6a9f0f))))
(br 109
(br 118
(pk 7 17 0xd5e4fb5954af2d649367b055246e5fcb849f157bad2e72376cba4253f7e55ce444b2478e36cc135e397b29a0a4f4913e3b13e069b1be274a915e79a94bc78d24baadcf2fd3673e3b35b4a1)
(pk 9 34 0x2cdeec35190b01288296492035eadd83476930abaaf3d3e66e56113d4ed9790a3b49b0d3ec2c8e1733222bf4df8957a53d0aabd85e43e29c85cac293330a986cbc9e45e691c0d999667a656ad57a9f6a9559212bf4bc07dc8dd843f52328b1466a98d2f79197bccf5be7f0fcf5551abfc5b2a8c2680c85260df3c0a442a27a96f95efe7c72a22de4c99b97346b65e4ab6aec935b195f3b1545a141535a88648f120539492f67c45b9054977c0535a6ed2f3f5186661fc3b1eac1851c6a34769d8ea0fb246aec7a4843f00efd176a3570a9373d8406e52c95e0a457e39790924a7e7b0e3571f9f5721f2b4d40454370a058768bda2788806e4f6111ba49e3e539454e58ec137e60dac9ebd4d65119a2cbfc1bfea6adce216a48482ba6bc73d5fa6d46bc2094774643b6afd4e4f3d8b4b74f89458d9b6aa8df7d5e679c66c23ce7389249490b441b51966497bbbc44a485e4e7192969ca9fc9eef8e79f6f926763489da05eaa2cccabc922252e4ef8b97))
(br 102
(pk 8 34 0x2d2abd8499b4ece9a8c26be2b5154ea0fd4b0909cead3705e657a1bfe86fbe0fca692b70c87bf5370f0dc923361193f87cadc2adbe1bea8b8aa66e94b7ba1ca5b67c320f251fc6e17b2f2b4cf7b9248617eb03c9f2cf5925862c33970d36f2e32618524a7dbff90132f54d5d4894668b721992c66d2330fde34aa8526eb573893019709a03147bd7e739975b083c4c4414a7849718e33dcb9661325cdc337f5e974432c49a1449a97d2018b8a555ff04f3c45a94b4934eadd81287a4c842ac9eef1775e1488dcbdc4fd998c1602908559cc9a4986cbc1576632f1d16f773b957f2c88f8a7484c7a418f4b36ecb9e0324b082db308d290b01a339f923937f9e93133d)
(br 179
(pk 9 25 0x46610796635aa5b7289fd764ba4d310e4cadd54a725d3c241fbef73934cc09347cdc1ec304eed5e422d25e78fe86e2abf8cf283704dfdceaa967349b5f5783ed4556fa182d0fd86aa49389644c8f6192455df5780c978cc118cfe9ccfd31772fee6fb9e2d3d8cbdc97033139659fa7bbd9fc8f058a6dd864db0b9484652c92b52987984649218f3c270eff210dea297f0ab9779ad43e426e52cc586e1973cfc8dda6ee5c3aa9b443e56a87199567c69612919219b92f11078b2e76c4a2b561a7e5abc66140482dc9abb9b1f78d0ec62bf01814624f6ae07a589993715466dc73490deec18cb9f729fa978cd16694583faf542af2bf50e9724a7dceaf5aa2c94cbc3722c23df6182827aa1bebeaf2bc16592c9412ea99855df05e73ac4212a35a84cb52fdbabc643c77b8cc4b0e050891e6ed528a3b4ab6474902893fd6fabd2cdc97bdff2278529242a772e56aad44aaf28a5bf8a4df24d2423696c5860f9ecfd37027bfcf2e13baa376cc854e7f02b66c92472ca6793d0ee75db9449260aec93a93cf15)
(pk 9 29 0xc26646e3a83e7939eaa7c69078925ccb5775b90d2e5e643129d37eb6501899e9a6bca43966cc05cdb2948cf7b94ef39b570873269214ed6d5c145a25d544e9578d7842690884e314042e35a9cc49edff2c8b38459af6ae2ca4a9e4c39730304c5bae53619ec59e721db9e57a17668953e0a1f8b31377a5c8bc2a4c21881e0b152aaf973e31f152b91c642c38f842718ea3c094abefc55296aa7a0bcb921cfb7213dbdcf1909d31b965125f81a7a438982b0114cf8e7b15539251bb1266470adf1baee7a1351b093632ef2233603dabeae426315784d09dd27bf882454851db9585e30182e6cb3d57bc613426151881392b5bb2c824eae56126c84130ad186213f893cc949735f81509a1edde33927492c38f8157e466433c87e1772af5859b6e2552778dc88b3333b)))))
(br 165
(br 204
(br 152
(pk 6 26 0x1e972c9e5ea4586d9b9c8f2894d7afb04d157fc5bef616f985553d12e4e154f45abe57ec04aa0af5e9daabb366e61b56c6f9e1103)
(br 167
(pk 7 23 0x8b5b3649e0bd2f2d85589a9dbcce993f860be9a5ffa9861f2fd812fdd6af59214fd753d12364f645ab8ba4957bfb027693cb43d4b659ed9269974d949258c827fd1527d9c15591ba5c23b31672f1b2d9a484ecbc13b32d13c972ca245593f4ec23da7c9227d59b30b5b3121bd3924f73daf)
(br 90
(pk 8 26 0x4b733699d155d52edc60542a5be8576b73e9e5ba1b29a1d2ebf22115b61054c92f5639daaf5de1baf4b649d50b8d0e08dabad585ba325d755ab9613cb897b41f2196525e5d5abf4fa4bd53c6d5ba9e4278725ead6623c9786320fd2c4955828245e3cb0543b5f6fed157b13a134d5d082a92d596d76c90fc24c35d65e2dcd1fd3c334c152d978b7ec34c2f99764224ad97512c2325979a1d4d6182b362cce855a9adf7d8656dd95f83e596adaa69bbd6a8713086e73d)
(pk 9 35 0xd5f99c4756184c9ef52255057666fa2edc9ecfb542c5e3b8f0c8809b351f116af274f5de676a8406f903e1fe463ca8826619129080f5c055bbf03f6c8ca74be4b40b12110485b66972741f647cf0aa65d75784dab57a735739ea508c2d5c854b9e92a5c6b50da945a69e4924e6bb36619d0af18aa5d249d08ada7d2adbac3648bc728b9e24b72f896126e3657966ce11e2a9e08ad84069dbe7e971a98e4125b96aa0debf564b09cded4372794dbfaa276fcafc20488be3a768ed78e114f6182ffcbfec2af0aa5c5abf4b39b7cc824496a899eacebf3d65c4586978968ed9d156e86d853e975aafc9e5f8172475b9d04cb79997ee9392e2633eae2c3a6ceafc144806bf16f642e3fd38143b2e93a4413167656dcf22c9fbe7ff26edabed025432bb96b5446111943b7eadc9c151b974324ed749784ea6bb9627647cb432bd9c332e9e891ea142ab22bd7ad21b54b25d36587f608baebb2704daa12bc1484437a8aa15bd6a975be095bd6b9e53969211086ec965d79a5deafd2493d7b9e24855562e32ab1392cc82a4adaac094ebb2035e974aac91d926cbcc47a15393d7e6711f0efb4f566126585ebd77b7cba6c90adb577b))))
(br 184
(pk 8 20 0x67dabb4b2ab799ad4e297b13d2f0c5a29522d7124aecfe7b2ab17ce66b16c03ba7d995ef66b6ae6d493d62dab22539f7767ac5bbdab058bec2d52a857239be9b8ec52366a59dbe6d3ed9df526e3b14a78fe4dc591dcb8710ee43d91c3169247526de73d0ff978757a8bf3b6179993b3619b34d9b37914d3b57155b6a494e9fe314e4bf3a5c62d7c4ba1b73c7196c1ed5d764935d347ab66a4d35a955bb26b53bcc9b0a12f22f67b5defb61538af4dbc836f611528796cbb6188b719c0849edac7ab5a5b07abdee22870a115396dcab50502b5b36a6b57bf)
(br 214
(pk 8 40 0x30c5adcb2b52d93e4bb8f8c89a6ec4a8470daaf56b6f86c3f3dd553b799bed6df86ff3aed35f9290ef6b44a82dab94df9441ef36abd5b3534289194dce814b4345aefd9dda7f439e61ac8a4a9f6578aa7a26df9f691cbf4e95e5d6d68bc497df7646c8287eda2a9c70e6d5b7b15e5a0768ec057bdaa6a3c3d846fdd93d555926fd91ed13f8476b40597b95868bf180f8761a2db469d7d2844bf6b1322cf7925db9ce4f16ccb8c719b2d17b9ad4d053da48923c5ecdf4db6623f689bbd358e793463d94ac32209cf35e4f92ab6f9ad6b02bd95ea4971f8d6d36fcaf4797ef368bb25c6152d06b5aefc14bf3267549cd0e478b7663da1dd92fdadb4d9852fc4dcfbb2bc2abb63e036cab5c8c2d446f1bf9b3ebb574f)
(br 179
(pk 8 20 0x33268f64de54361399500e949ee98f02642927519d4ce80d4601997024f2986ca546aa493d851ce17081b191c0b233d327030ca64d14cea6ada92f095fab0f01f845161e7323270ab9e3acf90643cb7550dabce7674b8543558ea27be472a94b99cf50378ce55793adc920f0a8fcd5d84a652c957b752ed991ed58545a4ec03122d23dab7e5ce8b65e4d89ae60dc556a9996134b99cd607d79bf92291537fd2305f91b5705426975a99cf17e586e7090516bc74ee428b96fd1d9acf64d93ce6737652f66e8b2daea6b3982ca63dff4c9e04664af16d39387b0516d7925e3446e72d936a71504fa7270509a1c5a1fadce7ca01e4e934165b439fc92f48ca4a54bcd68b09b577213cb71d91dbd89e0dbddf8f65b76023272dd1b091)
(pk 9 30 0x39a94d017b279aca7528aad6494b08bd93e3b26c15bf137833ecbf4bbd8aa9b3fa59249fce0c949741696789cf9d3d7ebbc360fd589f8b34cba39967f2da1cc7c4bcc6cf3b66381c926eec6b738d79273a6ce7bb4808d6d36cda2a70d56ca9cce4280aaa6989f9814babd7aef4b098541e779ec9c13a95391e0a7029e61c7cd926d4a00d4f9975be88db3051692fe76caa52d90c2669a9ca7c24bb01c7d83278b69bbf397540f84c14c0bc68777abd83b532a68b017b278f60f4313f0613a6c2705ef0f62adf25c9ebcc91d8b6654a4da9f9e5a89e5a89a9f032980627377782a95845c7e613cb84dab24936e6095f9d97b26eec3d82a55ffa96151a9d2e13602c7c0f323d93f03e94d5dcc1533d7ad4ffeaaec24d2b02529edb2e43716fd5687365fad9b0c7bcd0c92efc5d72d98a82a5ba57b8b8c8f01e062a076f19d352bdd0e5b2d1b8fed3c0afa851ed2d4e4bc14a774c27f9509fb9371ad85beac1f394e599beb6ce13f7f0e35394cb67517cf7f304eb69b3bc2a7fa339c5b0a578c93eac7b07dd90ed5c4c2d91e27ef36fa94d97b7e4fe0a2d4961233b)))))
(br 162
(pk 9 27 0x6fb76ece4bb970eba2fce4d496e520dfcc55938e497bb66cf31f8eb24062f81d8e32e313bbbd7c9eecbac8611c8ef7e79e3764719ca3b4164b7dcc73d3bbb09d8cc9f7fc894523137ffe73d3d54b77b98c5439b1ea873cf2ec8949775e00f7cde624bcaa270ff2f1c8d1dd0a8465ce6ec88d4bbc72aa055cb98aad97f097561cc2b4a07612ef2ab3a609520465bf5bfb4de8b5b09c2a7968955aa74d4d77aec746adaa8b4193f3364280f14dd82c9af55e499475e4e395bbdc54cd863cf2bd3c603ba1b938d86ddf09c28ebd5b8df10ab49527a8c89b22beed2e530ab788a5eecf20767307ca65917c160a5c6a68e30780cd93a653833749e333659203046535d5e35b9ca0a5e14fcdbe4a1b816bc25df3feac930e9d3129b224d4a8c666cffd927f18980b955e73696dff764160351992243cb9a51cf545f374e54cf192955ab3649f8f92e2ef7e3b6b)
(br 113
(pk 9 24 0x1de3677dabacbfd9412e51da4cda6aa7936256cab73fa9c12e462ffbaf9ee516f097ee5610e8184f1f8066f89bb2dbbc4bdd8c526d953677e1145e4e57f1847e6579cf34e729381671e0372a4b50d93dd74635784d6a1d2e3177bad7672d634b561b75afd4a49a78d5bad657ad6120d85df1cb7fbca31b9cb094d598559fd7566bf29775db8b7a718bbd7a4e3684eb33738b062fb0b62e57fc717217f744a13e69a5ff531377a13db89b1b75ea9de7e6dde6f264788ff2c1577e4f538c0a9bea0c4779e7db9c4d0c7760ab1ddf0c8cde465f1d71d39f0c4664af56a5b7a9fc487561f72efacfc9cfbe26c2a23090cdacd586ef4dae70770e5eefa9c97b69cad67c53de6313cf387e156d57e487fb06eec1b191ff01d201a58eaef273561b299367f5fbfe9614df0cbacf23abbdf96b3e2fe0d8529b8106e06f59db5a356fb2ab766584e62634b980a7b75deeb39edd26d2f7619a709936f)
(br 173
(pk 3 4 0x5b35b8318efaf4cf)
(br 183
(pk 8 33 0xde37f9a586e53b7b572739ff4a70972eb0df563ae3cb7a1da3b3ccded5d0ec0ed1d99efd156bd370bca28b311af98b4ee318de7de7986f7679939adfc84e13d7b49ad84b6721443b3cdb55e96de0ad5db8c9ed4d5949280dd7e7293156336e1bb79a3e3793f3181e146bfcfd978e1d55ad2250fc540ad296678cc3a9d9de9b34b5b6adceb7d4417222af00d64643a4d83d7eecdb846506a5cac191de5e39fcb0bcdd69605676f365e901739ad85ca4d8e6bdeaeb60cad75cdce7e9023bb1d9b7358cc1e6f39e48647c8b7c8e57a8c2264ad3734dd803bbc18254e155fbc6c2c919a945cb86e33703ffa2a0f4bb52d5852c6ec18c6f4e7b7195e9ecbc6c0fa598d46d5db8c941b0a188c95acbd7a0a590d83fab3562fad42bde53df03ff5f7)
(pk 9 26 0x14b4e6afbe29f7f5432deaf1bfb6ecdf1b1bd769b05ed9cb84fde2cc367337da87e4e12eb6101ad5aa1b7655e53a1a7667af471a5c632c6f89f6bad2e3125ebc27a71c6ef4f0e5a20af8b3cd69bd255202079bf9c48fbe6ce9437acdb361765de22535b34c6f4d8b64dd3f9839e7af4866ae06af3a6efdf2d8a8de310953adca257ef9bfde2cf096fb35e937ab37df133da4371887e5913c6f9ca60539da0de49ab511abdf53592ef0f37fd57a7afb8240f37c9f27b6ecda6feac14a6bd0d89c03bb07bd5ad04adcdf4f151069c9653617983c71afc2bbd7a29e9a0f6f8579cdf67927766df75b394657a5e8d9efde15615da6d480ab0c58d7ea6c9a9d3ca6fbb6564bd4316f6ae36c9a582c66f712369738e8b34a7c4d3690f25ea80f6f4d93a3564d6fed466b))))))))
(br 119
(br 157
(br 123
(pk 9 35 0xdb078b8ef93b1705dbcebe1e723c974a49550f6d61ad54c22e522be70af6249673e879b6f9f624923dbea5af125b6716eaf58fb9e557e9f41622798742ab5ed73a76931bc4c229e7d9599270f775338961393f331ebd7588f3719f0908cdbecf057a3dd73df985ccf3c8ccaf73fc760dbe2b6773cfa375e8fc19df3791e2b5299edd0bb3a2d09e16a56468b318b4ce55dd715bc9ecfa49a0cdb00c5c5a7b08d7b083e4997007b29bb2eeb7a85e5117cc6095506df5eb6d85cc0f8dcce1fb6c93aa08bdb684dce7f6461927358ea49e12e98f2924abc3c57b9cc8bad6f887e15939257a336d6fa830b76cd4cd0c912d64733adea53e8676bcdb1696ca398eb23167fea7270cbca832880363f0600d643bcf3650785856847d6c65c59c7c51dd03cf63aa5d4e73c748444a2a49d8c9f41ea6b7484c6dafe6d5784e1e6e5797c67290be10b4f7aa29bd06e44d6272892f5e0e991af6509ffe57a95e8eac26a57a94de420b73d8f83d246b1bed6f88bb62c1b6693210e91e2fbf4a21acc85b232494aac1)
(br 117
(pk 8 29 0x18c2c8466e061bf5c7d8187a9a49e90b2d6fa65831d4a2f8b2406e65140cfa6d6b1acdd0fc2f6a6b66637300dd72cb3600ccb662758f1f28f6bcd2c97a2b49fd91bae07be955ed4e4f075bdf121067ec1ecd2e32cce05be42f8b49f5add6d9b2583e784e15b96701e64e4be00d3c32f6421d6cd91b652ae5a3687ed81e6db9491ac5f13f758eac8cab924f23da08dc5ca21f85f7d60c838479db35)
(pk 9 30 0x15e0bbcdd67a6936d2bc2fbadc4cf2c85e15a9506e4d88bfb328af48631e522fbe8c8d644c9796739ffa33e1045cb0a9a679e566358fa52c3a4d4af2cdcc353cb743895d7f38339c74924e6be4ac452ec2fd55ce715858377d1c79f4c9139b1f73cfb376ca01abcd7cddb107da6ed919750b2bf4fc57fda91bc4e086df519af49effbdca41665547d31e3363ecebcc6e2e00191bb82c7d9ade0b29f887d334d1f4376ca55328f0fb762f3d4f8b6c13caea717b9559a9205ebcbb0366b1f058ddcfc9045f45985b06bc00d498f173204d46ff9f4d6de6e21ac863ccd34926a5d449059bb96d80b359ee92137ded11dd07b350327546429db4a4db3535ce0ca9632ae739ac85b3ff86bf5722d1658f36ed91e397b9b2921eef6d61d198d7053b1ed1e678b4a46cbfe9293538cfe70d8bec5a7d79b5ce6be43297d98f69353712417a933ad6e73fedb5e3cfb9c6ec722b4c7ceccf7d9c4f266a90779e2cbe8e233bb1c79cad9c9c0a5c7dcfbb46b249b102d6fe7889ec922e9244c6fc8e1769825d5cc235e3eeedd82e7d5236c13766991c2e19b584dd96ca964f3c46e702790bdba07c8996d9ce17724e7b8fcdb2edf0f)))
(br 133
(pk 7 24 0x5b806d341b2f72fa76eaf7d6c396ea0c3cda967b35bd4e327d269b5652def90dcabd72dce6942ac3b8c50ebddbe10e913f6e6481b91cb6ebc1936093f8487c8e6d59986f34627e8d2df4da6b678d36e5695598c3f2c889b43d4d2aa76266d8443d6c5967)
(br 155
(br 111
(pk 5 22 0x148b55a3ad3f2b190fc2e702c7c2478e8b0782d925b77be29d92423cece84ce635)
(br 138
(pk 0 0 0x0)
(br 95
(pk 7 29 0x2e3af7a6323de132b4e49e8bcf4c73b1104898ca45f391f907f4e2391703eea39289d7c2521701b9e3a38edb3416eb0abfa4c6486208566612eba9406490e48b08e85612afe932b4ef1767618dd3ebb)
(br 123
(pk 7 24 0xb85e598ea66dcf63ebd28948be1d7656efd216d87e5e84c09d7948cc12bcdc331f85fdbef0cf0d9a378dfcea364864d7a4c665708c6854adb67348279cf6a519cc8dc26ca9cc1ff91ac1ee74b85e582fc135)
(br 67
(pk 7 24 0x72835e6f0986a9257f5c82cf610756c9d84fdc1121b3a4c8584cf557de1059fbd4a5b75c5f05d34c2356339873de82639e80c670967872ae9ebaea533c1187e327bd64eb0b07e5f04feaf4726e6163218246a53042f91b70676e9e8ffeeef193180c6eaa1ef6e178c8ea4cf771e75d8fe325fdf67dc52f60b9dfa4322fbdb8fee2030f)
(br 108
(pk 8 25 0x109b17251bdcde8b4fa1fee7af349b7c249ad5ea366be3bdc5d85d67d85416e6293df50993d1f842eb10b4c551b91d465eeff946fe8a3ab34fb2b72535e15aae6542e69eb4ba83196b10ed78415ec5bead2885fbd1b19e9c546459c721ac3dfca2329f7e82cd207cefdd6c04c52933db9bd2c26ef519243a0e61c49bd46496697ce2078fd3e731995624a29ee9e8796d7a71288ca7c165939bf79e4b8170f10fbcf42a5b0fccf91c2bdac56132d9574561d26a3f848268c6f331d63a671ff1d175073d05e5cffc9815899ea8cfedf09a58fcb717a7dfbce1aa7a0cf1e287e121e1333dbbf5de86185fdbe595b34ab73d9aef09a7ceb67b6217c5d2dc8cedf199fc64e20fff53e934be764755)
(pk 8 23 0x3c171b800cb5cc14f517f6f72ec520fa8650c8391d7a1fb9c57fd84fd26326b0660865c94946bc5929632ae51f5d9c59289498dcc2cb9956290f044cf047f7307957c234e1338c7046723f78ef72a682c3f879119a4d86e71fccad8418a44a4dee7bb0d6b78a6f6921f3c371a6bdfd8093e447f6301b0b0c931ecef33049ec0c8f4f893d99de6566784caf7f359bf87047bebbfe51e12c8f6126bd314fb61bad1696c267f70bb16edce6a613be082c2a0abd37b9df91c865b61b9d761f8c85c229321a2c2eba84deec37380d843f3566bad7afcb9ffa1c8e62944e2ebaeabd9f27f0a7a67bccfebb55)))))))
(br 111
(pk 4 12 0xc8d5ee8b5e9e5fa436d9f49b02c6eaabb)
(br 171
(pk 8 28 0x1499c9e0d6bfec133e822bdfc72cdf79a4255724d8c9e987bfaee792e354f40cd2fb534de381d93dac7e7ec252669af5dbd8d677a79c66d9aca445866b4db2d31b9ebb423581f127b4ecd8f5dcf3bff53e9603f52dc2c972b47f82434f43c6fcfed8a05ace0ab9d9cfb62af5a227ae90ca0e08e4aba5d07bcd318dac8be6034b22dec67f53f83d25f6654ed2c272ef7991e56adc2d673ee76cd0b62d2c2633a119f68676d38b62656e3a90a2c269e1a99d3633a4ea96cfad5cd5d59ab463aefe491d)
(br 161
(br 117
(pk 7 23 0x7db58484ddeb71542e09b7ec2642c331c104dac93be4036773dc985c483d66d3399e712cd6e132f85bb64975c736d8fc7b24b62eb90dfa0b75a7e2cb736d9d83758cf85d705bc9b604c0cc85ce245b90f0dc4e83772b32489d2490c0cf4dd709a7f69e5de1796018e6d6120cdac25b57cb630459676548b490987e17fbc49db35)
(br 108
(pk 8 21 0x2fcedfaf6467f164d35eef2139de59c17732bc482167af72efaf197fcc61ab5965b137fd4449f9164f2bcd4aa134b4f84227ecfb5931c98e63319c7eab884fbb795610d7a4ce337d8687519ad2c9e27fabf42d35bfe6cf3a48252e73075519ad79de578bb396ec633aae1ab58d6efc39219dc9af9e5f21df0e1519af9b74233913be4c2fb0b89ccf7e73af5f0e2c29709a2df6e52d3b398be59fbc45fc8677cf41ffeacc0467f0baa87e75c5a7697506f5219cc2c07c57f3a4b352efb19319484b38925f0491e167aced169f219cf687d83e2ac2eb6db7193de1373dd678c39653d0f)
(pk 9 34 0x72395217ca34975cdf21f4a9a6b7b9be226619d19e4d392135ece14b913325cc649eebd16592aed2288975d80b652bc13045a5c6f8a9465b288c9845acd42d699608d7a595775f092e2275cc61172ce1bb9a5a10ea1ae129524d705754ba9cba55d2dce3737f09c4889326d21239f5cb20b1cc45c9050c71523ecd4a2f7458cc867dab52e71af1cc4384fdc13365296597abad7521bf416c264af1ccd46fde2484a2c118c22ea0ccd2d750590d2eef7930bbce5cf4205e7a96971e3b125d49c484e4163f1cadd757587ec2ab3e111c9ba59093c25a52e6c52f5e6f85975ee1fb24a48655bb037ef39fb73c648631f20995d9fd2dcf5d4b299ff62e7125e7a11150fc3c6f84c14390c1eeb9c5eaf75d516961b9f952ef8cdee874b45cbed)))
(pk 7 20 0x32192aea97cb9578597f296090584dc7373de3f9bfde1e6acef550f8ddab019f5b56e0f7f2941d323537eaec473fa5b6ac3f5b9749db3d76aa720d160ff32743549049be5b43fe779abcfa434583cd572efdb3ddbe33cfad5925b5ce4feba91ca947baabf591f6217b08ddd7293eb56af5decc603b49272a6c98b239a5220ec3b57)))))))
(br 109
(br 184
(br 155
(br 111
(pk 8 27 0x1d045c5f93ebbd26f3f7764bacbc2e795d5540526d5b346cbd8d0552d78134ba361cf3381d20d5b3bd8c22decf71daf3dd743664c392606f1a481bdb26de6702bf69d173c050f5b64bdf7eebf6f6ae36ebc3f3f2fb529246d267b73c156ded20df33bf2f78c49b11b635ead8fd8d9d2e539094391df7a0b9ed16b02a0f7fecabae74dde1baf06d4923bccb612d2f19bdcf6ae87688561a12874103a3)
(pk 9 36 0x358490ceb87643d785cab8afd210d5ee414abbed84b7b65f91379e46cb70ba906e0833bd34c566cf9831b9e65c12f09df02f5e579a6fe121dbf0ec557a6792f50fa211f9a632d80d85f6f309bf1e469865f56414bbae4915bd50ed9bcad5cbd4f5abbad5ee539b53494912a08d26d5848aca4f10d6f9fd3b21ddabece61d07bc790f47117c5b86ffeebaf5d4e991e5b3592f5b8cc753cf7edb06eb8440dab2fdbd7a3963619e8d58d249ac561ebd466df45c321cf2a4732e1e2c949bb248e6375afe1c568ac36f87af7d268a7a435e9cbad15bead2293d0b3ed5cc36ae5410f8cdb0835b90515a831d345490973c867172cf584ab8e2ad2d97b2fb6df75d05ab80cefb5ca865486eb2cca4abbfe335ebae21f6cbc7674298fbc3e174112fcd5bb5701ad454e5208abe822af299f0fc493378c520f8b8a0dcb3f2e1a37e36243d2fdac6b6f3f81f0447e21b8b355a47bccac578d73d7afa294fe9bb))
(br 157
(pk 7 27 0xfb5ed2eb9ca9c9e7fdb316ead3d5aaecd9a4a95b94d5df8ea949b79974d98d357d67f535149e09bbe01c983bd71b1f4e56abb68b94c2366e0893b59a7541346ede0d89c3a4f499ad8c3adee4dbef7358baadca2bf69593d15aa920e924a5ab6d72a5cd6aa3629e9ad06bc6aebd057aeb6f93cf20dc5492ae973e82b2494a9bb30ea8d7e4f73cc66b272bf0edb57)
(br 95
(pk 5 22 0xf64d9ac6e1504ea67ca0e1d86a73cd25b11aef3be7a2fad4ded27f616ab5741)
(br 199
(pk 7 24 0x14edc398cf6c1a7d76d956eb51ff1b55612ef94a555c0a92e57b6920369ee5120a4949855840c12d3aa29eb8aa496b037b8ac2e156a9a49fad41ff5cabb0c1576135ca8ec7199292696be796e4f43e97415da7c064124e46c217fae7db593fca446da49edf66b0e3af0173a111b35b06e537c548f5bc38e4acd32e9f416133c2feaad7be2b5627)
(pk 9 29 0xd61e247c809242b0c86f732f5d1ecacaad4d4ed4ed5124f63d8a986ba522ea4e9dab94e7b2b5a9b7abea48092586cbcc35d2ab5353b158bea76aab4497286dabe613d8772a72ab4fc582f391c6bdabda399716e3d959ad052e82bb516933be1de63db5a7ebc117b6d49bcd25418f6b62924b954d390306cdc4f1176eba93cd6bf3dd7af5de29a714d37fee79397e270e34ef32e9adf6da13c3a76ffb069e8debd3615b6515709dac9e3abae27e9779911aef4ec95ef7266cd36e7837bed5bb04abcd6a90ba9ac04924bbde7eed4ec2714f5cf1ae3b49836e56138abe093d2ab91ff79afc87c1925cf476cdbb08c9c588753a4136a27a36cd8871b669edff0fc233d2b19b05ef03c0d7c384a7ce2552909eb90dc382a495741db0c66b61b489456eb87023b70e25297257c1396ddd70b80d6abb156ac52762be1d04ab94baeb53d87e030d954262916edabb56d5379a415ab9553c739a438acf6d54edabfabf8342b0d26c3af33fdd8443e6b37a8c111a4dfabbc2a27e9035576c2b795a93f2e01)))))
(br 179
(br 133
(pk 5 16 0x15c59f72bae1d2d9fcfadfbb7bb4a8cbb578d358376c5915)
(br 157
(pk 8 28 0x3306bdf326f2ca1bce1f83f15b48deadee3ac7faab51f4d401995fb4a9cfab5291ac10ac5538b543f4767d6bdb345d66f4ba49aa9315525c892e7e5124566b3ea5dce6fbb1ec567d7ab0c5a932743546bb24b48c7afbae4e1da7820a4360cfa1b5fbecad46f335f6f1ec2bd5a3ca33d9ba942738886a3798bdab1a1757bd7d86376b1f45bca414934bf9abd10d6ead6e4109539fedf1c6ef368b621a433972ef8a456497286d837fda7dc3ebd924fe2b6fb45831bddad6bc6aed9ab467b72a5e2b57)
(pk 9 33 0x26082f68ea99e4fc38a47e1972438073f766af28aaab92638d1db94649f55e7803a3f72ed24e7696105654b5bb45af93513c928719615f936a3539c87ee52224a7d0e35db12e250e562df06357fdca3271af05a6411f92921782ed8ab5708bce9ab9d834527bfe126cae7e74a2af525921b0653bb2ed155e126e2f84fdc62b458a0ccd8897f179dbb1b12e6f8613995af17c36649f24be2fcaeca213cad5c5fabd4e4f095d49c862fb0f6cbbb525c438b6775606fa3769db0c8f33a8b0ed5c78e4bb4425f92990ca576df1ba2b575ab906c6a53f0e4a2cab44035991ef706eed4b14ba9db7ca74f25f0dabb56aa391baef541693b34e2d157b74cf0bc878a8b5d9f486ba9558667754548a679e27b2d9ac35a799fce171e761c499d84f86fcc767e51622619396e8c9db5784930a9ce6a166a4646a6e7d21b55ab8fa3d5cb2baba26add465f9d7386f4e4e139cb246a13ea9249b2da2e8c55d588b9d7399d59a5e3e8abcf8428d349c4335d9d713fe718c88e35f3e679661500f547107f6dabfd97622a49ac2517b645d569057d8acded5dab7f)))
(br 194
(br 133
(pk 2 1 0x2a2b)
(br 157
(pk 8 23 0x1a54bd97644d5993e89db31a993b6f1a4ca3f317536e56ae6fea8b57e7bb0da2e56a99e5d696f8cf0a4909dca49db1bbccaad5dac7dfb8dcdfd5bcda5267b6a84830a66d5c8f16b780ac3af5d9b6d56aed5e8bf905ab82d3813e96ac6ad844b7e646ab53e9caededcad9b6c3a9769cd25a31e710bc4ae52e94d867f23da57601bec9dbcafa33452497df6a95867a5ea76ccf11bad576a0de69e8d786a32ec6bbeeb14f2836aa0b489be65ff535b60a74db337e8cf175b48f1679bfe635e18f67d87e9f561e24e066f667ebec8deaf3499745d6305d58b42dc30bff1cafdd728ad4ede3798635a77fe7)
(pk 9 35 0x93444975b373939bc70249db31b6f9684b7da20767b23c2e8762a73a5e0935fafd89fe70a2ae3f0b8f9cde3b45b37880a9395ee360dd673acc126b873f2fe11495a9ee4fb58b59792586cd3fe15544916c276b23d979f7ee3b3bd1db0ccc0a89c6586a5056b249dec71613f98fe49371f96fabc9dfb52889cb570bb0cf71f8a7de8765e8b24b6c66f3971ad04fbe72b5b368afc0a49df3c89f5673b7ce2d157a5dd622ef2ebcc1f1edfcfa8b15e11ad164bcfa1513b9f3a2bd86171982bf854ad3e92f1ff9c337dbce1cef2b39d23b66b536e7cf22768d193e649ac45b338ed92449f378cd99c5f623260db0de3499256c0af60d6f166c137e5b3d91e48ec379a4d4ad9bb3a41aefc8925b612a168926bdb3da7fac12f561b48f15d1e2d668fb3a479c54a48efb03fe7f324b78e73e386dd1f5e8538badb335df9cb0c92ad36d86e51588b34ad4fe88e2d98e71b6ca93729d36cc5c6f4935dd9ab22faf9e6d9dfa68c35eda8c8f2482b9e2b3da95e3619457ad59bc4576ff3d)))
(br 167
(pk 9 26 0xc62b799fd1d9570d4f42d88dcf13d259218fbb7b6914f5c49a328f661b2356c4f3d96d46e2b5066c7a2ede0d412d9917f17dc2b49761fd92ed617028fce3148bb8cf165e6f2d8a7cbdf10b96d7abb4bb09bac1936bd2ecd4e2172224a91836e93644a57ba7e324f1a4bbefdc450a6b6198d6e716be32376931f9a4f497b0c934e2d98b5eea73796cccf7eb1bca42b7e26a78be3b082a7ad7e2c8a0b88a1cd54d15a2dee5b37d19ee28df6661b6cc755b4a1d8628156c55d3f65ecd833e150171366c8dffcf4a4c3551556c559f1cf29bc8b63cc2e23df0e8c6be795e2f9571506bf89e855c5378d635246b970d90d4affe177c49ed06e78f4af2a991ca7a248a95a32f896d8f6c57828f4af6c8df6e15667a2ca7fb2bf49f6562768302a838237d1a1c32f60d539bd3e0f5ed3d438955ed6379aca5afa1caf4f51bf3e6050b9ad6c6cb48f17b6cca0d6d0e35fe45eaa8579b1e519bd16d29e98dfc63d4693ab)
(br 103
(pk 6 25 0xaa5b0f6f18d84a7b9ec9499253e5eb1e4d87aa41b6f22e96cb76579a8be1a87b6a29c23261db77b573084eacd5b6c922f80c45cad5c372a72b9)
(br 183
(pk 8 27 0x6af8bc6552e84d7288a3b02eda4d7e3f1684ae4128512778a8d79202ed8550ec6a035ab244a9f0dc593e4935848deec07fbd76b74ffdc5054acbb05fea9013d32b4ba1745f162ea4d5f24f87de31924076c459f26c2e7a76e2aa7b9527a1fb0b66c926cd7de3c5eb3b388cab6214d62a27bde53edaec9232e468fe019cb25caf8ed6db78d4e935f8b4de6d890d5248a9f779f75e494f27f09de9b02bf6570427c11033578e09ed16bb0eab9d9e98adb6ef02e93487e28c6fe7234f79570501b62bb2a8dc2e2a19f99767afda2c6b1ed5c43b0a1a5d278adb8cf17a8953d75b2f67517ab)
(br 207
(pk 8 26 0x36dde030da8dab96cdef73184972d5c72248bdcba492ab0c0973b6c18ddcf9e9abbbcab6a358a7c47b726f6b22868d6ec8b3e008121eb57318b737cc8a1a6b4d81b5287d9a3533dab99ad5c69bc9efe0d33b9a6f1c7dd8f1fc32a37794b6c37140107b9a1ae133c45abc11ec370bab14609d50f96c935b175de6d17bb0db318fcd26cd51e99ed59de15abe9154fe67a9417cfb6c8b97829e98540a551a3fbdd8f6be008cd63f5619a2a7a9d8286f78fc356286c3e55c6e15799eec796ecd1a6a8f42f18fd10aa3f397bb443d0ad5c51b1e00b0b443417bc9f9e822cd73164107a1fd5c3b)
(pk 9 31 0x693c5cabf78c9eecb24ba3a6fe09cbc125a8b1fe9c7f134de579062bae556a9fdec13ee4588c419f31e31fdedb07b84d549a0ff560ffae6548b66d64549124938ac97b9fd46450300c8df20fc6b73e0b09487a4931e2235ead5a31ec231e6a1ab8b663f98f1b6d9170129e4c63d148b18595ac0652248f4c794e93449d9916bcd407ae54fda5fc44240babc3349a76c2dd501a4c9349055b644a5c83d1ee7a0f7548aaa451245f734a6cff760f7abf63dbf83dc2f7053452546d595b572d802451ed5e6b1972ad417356af042a6aed59267a0f42f95688f66b721227b3fc9a5b154e468150ddb3db570da7e2c7b691ca1b5aa2c7a17fc49069f18d23b4597b9353d325cb57090d2dea90483aad263c25ab33dabbf915ab7604d4f98f3322c6b56ab8f6bb6912f5b1ac7a825637cd))))))))
(br 179
(br 104
(br 138
(pk 0 0 0x0)
(br 117
(pk 9 26 0x12453091c69da2c8f16cb7d9fcd9d38a70a4e1b7ba7cf67fdb2aacb39e891ef33ad32f132741e09db930272d24258bd162d93095b2584dffc238c04992ea191796c32c0c98b4118565bd896924b32db1e94efe341305b3adcbd76c37d9cc2c060f0e8b64e3b33a190a1545e64e61d0b0f49d1680dbef3186e6098565e92631fc4cb0cf47c1ef77dd283d01355a70a1d79817ee0fa7c1e7bd2096db5f68b4bdc157f79bed0509b6a7476d66f94e34acc969a3055668e37e92cdc2cc8a7919c799b19f92a3210cbd997b6711b94e78dc17b467dccc8f1f02f6c4993f2d32f05054be8b51a761e94d2c6e1be3ebb490ff9a679e99c7b24858fb6d3efd52893cbd24261e24964321ec63982f327b2cb9ebc09261af4c71be2ec8e615495f2a34760673d46ec8ad84c6820b20ed8dc5)
(br 111
(pk 7 27 0x4924113f273cb0b375abfe2187a2c5b150181bc99cfffb95756d85659cc49ea6e890183cc91d96db79231f0b1197155ad7497927ce49a6b7c425f9646fd126bc41192d0c5521a7649b2e1516bdde6f62a8dc9322b5b70b39624fd5eeaa22874234974605d2fb0434914aaad43af3018344cd6619910e953cb7dbddb635db8f456af)
(pk 9 41 0xd229904805b396c931bec84e77899e0077c00c3974b30987afd61259baf930ed83df722dbaa97c802dbdd302006db611a32aa6bff8ffed8c93e0139c103ddb4b41399ed0e3200f5914f6e70d220021b79adc865d2cc688bc6eb389fc261ea0bf5f45d89faeb3ed8966536e90ce6ca82c1900411925ba34e7b29f46e2adbbf5857c99e232e6d828363d004948239804ac556d9cc4aa71eeaa2afea7c23f61605e127c0c57ca1909d9312732d874d61b3f84c921ed28005fa2df5a0981db1af2a00266f6cbe0d120046dcf29a95546e7b2dc0c6d804643df1b945673b5012aac38a2d3d9fc9d2dbfe876e87416f6c6e38d4a4e875544d4696008af48e500d781a012de8c5abab4400c54b738883e717ea9c0b4305ed25d6690c3f05004c9eb49be3b0d2c9324c48d73d541b5e75ad9155f042aefa4d24ce8b424ba494b498cda5a2a325efb3ebac4486af15a1c01422a0036e1a430f))))
(br 133
(pk 6 33 0x1b6bf43b2aabcb776376178d8f88a2b4817625690f04372521d9c4ac8a1288c9e5b0f06a6c64d32e6f6f9adba37d1946ba0d8b20edcfbdc2615)
(br 115
(pk 0 0 0x0)
(br 84
(pk 5 19 0x14b6c7a6b5d946924f45a5b4452261aa1905fd0e67bdc35abb94b727)
(br 171
(pk 4 7 0x1ab54ba7d0ba363d3fb5627)
(br 108
(pk 6 25 0x295abe5ff35b2aaaaf29c7ad5cc30e09f593ee6108be0fb94b317a76ff9ff08a37fd170e184ce2b72193dab84aa8d079752716a5c92dd)
(br 116
(pk 7 17 0x12e0f54e73130ff54e287154683f66bdf9d2e6a87b040b3f8473eb39eedd61fbec332e13f73619f5f2caaec2bed7e478b4971b89099fccf43c10eba453614b8dc861365577d719a19556ca833f4e318f6299a4eaf)
(br 117
(pk 8 32 0xaa35e6fb3e8ea5951b48071429160bace66f1d6c1f3dab869842b2f1c58df94edf6dd14f2d979a6fd7e4d3f0bc28255f6d5b23954caeaf7359f67c24cf6bc0ba3e7d69fadce2ffbacce122c10fd0c93378ca996a55272fda6ec132c6e59c54133d6eba90de6f72d87a274353eeb7b9a6ba9147af65937b741ad67d06ffc9f4d9d776270f175199f1b93e73cebcdeefb27e09951e9bdffe5176aaceb62f35f22fb2a67bdcfab72cce64ed7686ba0d1949b231d56edd3e9c5d659398635d0f4113104c264cdbff9a5985230bcb24f6fb2feb7e51667adcba4379becd33eaf95d89dee6f0c8987a36154556aef55a25436582e2a0867f67d6470fdee2765e6b6ad750bc3e1a62828904ddb94c6f7215396cded5c3a4bba968a3321afe49)
(pk 8 36 0xbb6ad9b3e451842a2a4c7c08d02ef866fcfce943f3845e79777419c4ad72be3aeaa32121b449c0997ba4b7880585fce265b3afd358d31b74f153b4a7814cc964a2ed84540526bb3e08c73cbfd9817fcb301469baa8a0e7da7dcc35e63e053204b1f388cdef3ff1c92e5290292a1c6e0f302ffabc867333e0887162af58a50dd5899bcd5f981a1bf7c346d8fb95d6f70cb5a95541e3d1155415fcbb7c7539cc4e4f7984cc085eff9fdd6d587a4307dbb57)))))))))
(br 72
(pk 0 0 0x0)
(br 194
(pk 8 33 0x2ab1eb7693e936255abed46a70ef1b73a7cd7a44fdb29cfcf14054e7b64a3bdf1c6e506d93b677992cc5206931484d2554fa1b74651c76e780c5ae53d8e339a5924b6a51fcb6d685ce24b9fc69353cf49e93d2b6db752e2579bf42615bf8963600a95541be5003f60af7c0172db9b62b72f39b76a4f5ad4e3d2dc26fb6476e829665b804062ae5ab9a426db194f8e37c443f66de13d574555b274fa2d499be922153af5de38cb6564dea9de1f47b2c2a824dabd7ea7272bf5635)
(br 104
(br 184
(br 165
(pk 9 34 0x1147b9373d2e2eb4ce991e9278f663dc7678f942ec9002d9bddce7a02e467af1a5d8f2922b955e2425e2a96130200aa93df30373e0af72cd95005d95351db94243c0adf0882c51b86d85918921e00a3b4efbc0996af273bed424f7bb21bd78be07f239a603fbdec167d01b9ec7c5413a7a24fa155a802ffa3b5f2ef610bb9444235f4e114cf00ded846e71ef393729a61e8b471a3b731251faa6a88bf8e2274fb5877ef9662a079d5f1c1192e2faea96711145297e8fc0ffbd91dcfa6b0c2cc878a96956e7bfe2444145af334c933b14bf42c1fb996f9a7655e5682335bcd4ebab34168643a9ed4367d4f87a176e815de175b854d38731e78b0dba3f22cf955a9a48e77ba621d3fde556ebb3ea359a620c0fa190e70265f177de63fe15af798758a55cd175ee1eab48af75356e69a7e5cf543a5dfc7f6ccaad919549f122ea499ec3054ab34dbf2c0b34c69e466b4bad55e2da79e8d6013f4c8c1e4f61edcd32cd2ca4fa970de10bb1497823778287abaa9a9dbcd4efb6123cfe2496ea82a4fb631e03eeced90c97b24fa931b8dfda7de4f5ec97aa355ec9c2376c30527a55618ead6d9adb57)
(pk 9 38 0x9236091c50e979ec66166307adcad04e69ed2c71fd6fd1baec13a4446c8222c4a1f2444c6971c6c30505e5c981b494bfc40fe527b5e24c5c0c02c446d6a660a8b4b2d40d5e0f1b9e403bb6aa5e7c8702f3d1bf48c55c31431e17f0550e7b2ab4575051bbe2c2af114b03d92133d39f789c27699f4d50913d38d582561b634899e87c6e6afe82555160dbcbdab6e246e7f7aacad618b55e2a1e8255f2f1478c4d182bdde6699f44ff61be92ecad5a5aaf7ead5c00b87558a73728dd162bb73dbbd4a49117ab574b3e95e4e3ef98fa14db9e8db87534454af5158ddfd3ed606eec1b034b799ed4e0f35bdcfaef0096c4f46c1b0792517bdbecd06ff49ea1dfb6e97024d677eda7b6e2a5ba7bcf27a4f76f0c8a4f41b8a7bc9290a9fd1dbefdc9606e7a17ef336bc2adbee7a29587f57f79ad9ac32185c156a1fbf5f40a8b7abddb6966496dbe437abdd24560bc3cd6af5abbcfb3e4fa2837a6ec1b85de6f533cfeb77bcf41b55476c7d9535ad42a060d924d6b531955ca971eb57029ab8f49d8f))
(br 138
(pk 0 0 0x0)
(br 188
(pk 8 26 0x3d4d59ebcce7ea9cd2e7decabe5b71448a7ce1e8d51ba31b392874faab2f0f4d959ecabadff4f56ac215694b287ecbd3d33d657c867fded9930ed606c011af57ec5c19956292d92101499cd0e359bbb2269e8a68fbcdb36f23654e6bb6496546c6099918f4d9518be5931e1b4e947ccd13d51890b9f209816a6a328fa7c9ec9d0f42ea51f0263f881b9e87ac94398c9d4b7386e2663ca43c1e86e877ba59fcc784c7c0b66375e0907a952e8753a8c6cf6cf6162a14c2aa9a4dc436263bc6e8d7667a5c67f585cf62b73a7a9f5b)
(br 204
(pk 8 29 0x3ec526afd8922d388975f16d9a6f34b0d96f1c0082a64aa74c27fde24d5e794e9d1cebc03223546e0b329e8791548430041eaf2742ac4b67b643f98d0aad56db660f8a43446af7992f7c44a631161c14269d31292f19a2331be2f5157652cb402e9cba13529a6f3078b46e494e09ed83f9c3705158684b0a5b6655319a62d64ad5e6131b04b4eea88bd8b4c63d08b22ef7b15b4497523c6db169543d1baa78cf62a09963d448ab35ff306c379c8bc909a481f1323da2fcbb20a432998173c6e322269bcc1e34662d7d80c367b4b0975ad84bc53184d2dceaa0f0d87a0f82bb62ada974e622af63c0348b237b1b0191ef37650e135b331848f6b62d73c010998fbb)
(pk 8 37 0x16e1a0b75412972aa5ad5d9056cd5e3544a59ded6ecabfec3d3253cf546f8925934a51b64a4b66a9afec3d4583e0ab876afb7619559a6eca7629d769a92a88cc64384dc093d9f292de8c8ed8f2dc3d27ad58b4914f6e1ea3cb7f3054abe30936e5a35851c0a8fdd2ac778d5bdb1ff8ec4fd6ae523cd929538b4b6358184f3c24ad41eeb439ff6cb68ec6cf888b02c54aa5932f898f0f45798f0f5d6a75119f149f18f88cbbd683dfff1b812bc93920d5b167404d5e794b0dce1b057b1ad3efd0bb0c4a1346e47bb22d3183dff73c9d63eef3659196d92b55786d3d39a98fb0dc5319ac560a96137398f2496c3d0b73d77a5c1e5d0993e928b6cd3b0535a1d87afd1a24f281e65b65244c90911db2af77285c8f235e2b4f913f08818696cd6c8dcfbb)))))
(pk 9 37 0xba8bb610d8d73cbb52fb37aaa2ce61e38a699ac36a71a0afb2eb0e18cc86af4ee7bb60586edc8a6eeb0a0de5767b34c685c863760c932e06d558c6f3d9ac9e5df3deaa775a5dee736d8040a27a5d1b86f1b453b649bc2400bd8ccc369add4d7b98d6c6471bde097cf5e37d9a6bd60cf69dbbc68025639f1494d5cb66b3da4c0bb6e786cad159bce76a089adcf291a4dbac662fca46892366364b063ab9e2f9c4232715caef615a878d6c2254ec92005ed6a336dbe9b6612eaaeac30c922d1d4f643dd5da4cd9da99b7b86dcf1a6337baf543ce1af4017bbbcde52054d93daf21cac6e2536ed4f6eb6ad189666e2b6cabadce6f55383df6c9091f714acf65db5a8dab9f7480f148198fda9cd2714f6496151b6c36c6c2698cd6c7ca62924b6aaef6aa9dea69b5704357849282aafb7a8ad16b74b983779b70628798a340da7a715530c695bee6f9be35cc6ae7b5e39f581b8ad29e9bce66b57b94577663e2b67a6e06eedcf2914c10572b0b561e02d7569336c19e58fb9584e73d4b7d1ad141e5d578ac35836db95eaeb4b1baddde73459f6d58f16a25bd88dd9ad6efb7b98f1a97438cd16822b27)))))))))))
(br 133
(br 152
(br 119
(br 120
(pk 9 29 0x1e9cfa0bf42d038d99ef523ca217a2a1dcdabc9ebf30d052622178595a25f0964444f32e630d3c4b895783db9ae0d898225af743b693c03071a0d7b9b2ec93dd7736072d9cd7e13a4523f15ee6c264f05e543f2b41313b60b76d5ef713c44b2dd35d05cddfaee771b41a9f4ab5fb66e6c8d5e6b8587f8fc1cd2c66de544fb98e7b784c903ad80fba61593ac1ba5fa97cd99215319d3219b2e6c26bf66a949ed2df1a60e9f35cee4b25fddcdb7c26597646e179c4bafd1dde43c8d55046dda4d70ab6ca9d975be8a2b84d2cb23bc1306302ff290f23bff4173d80b1f39e750eb7e1783febffe55c1c07da3746116646aea1fe1b4b1f2c99eb7111dcb8d469e7f96fd61dfdc52d222be50ef76dc230e0ddc063730f28a4ffaf0ae15d4d4ed26c7ca5cb057735f79288c04750d966bd01adc03931f9a6511a5e8be5c25c99446c50efba5b899ee3b8771ad71b4eee206e086b4fe864d7eee5d2dbd5b4d734ccf45b75fa3b84d8ce665)
(br 85
(pk 4 10 0x6cbb62bd0b45a1c3295d8465fa7d)
(br 204
(pk 8 29 0x966757b846aa9e27d5b80cb6eb4bb622ac119b5f319acba2fd577c1a841ac30e61c58ae418a4b01f2eb70fc4b6faab639a196f9279f468aeeb5dcd613339640eb1f3fd77038d4f90ed64fb7dd8b345adc84ff389868b7d908ccd333ef496266b37878e2b975e4e7be2eb5f865794fc503d766058335b0b9e166173cc21659bfe6784cb232c11b0eb9d53e34c30b61af06c073343dcdabda4bfbb1a02afe21e3badf659be3a7d86071b6f318ded66bb74570afe91190ed86bf769ebbb621f88a0abcd7450999edf0a99c352ee610b0dd92d0a945faffb75b17363a83d76a75dc9e3283e8277)
(br 108
(pk 8 27 0x1741e2afe96613c271ed3f28b620ccf9ad7c8da5599b04ffdcdabca45216a30353e163f0b416f899b7ba7d461fac8b629424fb5dff364d6d8bb20361c9f0b1d07724f1ad987493ff13ac9f87422cb5cf8e0e09dd59a21b08ad193c35a10786a55993b8aa691dc2c0e699f569f61ada6b7eb4d19fed95167d9f7e04d90ef840b6b8ff12071c544ecacc9f289669e380b9fd3f3f509c7b237360f73)
(br 102
(br 99
(pk 8 28 0x18637a0b3a5b5bb0ed30de4bbbd57a5d0f195fa09bc32a7b6865d1f60d0c1628fc710ab4e25dc36e823960d03efca4deeb61873095cc3215fadcb65353fdcc31874d4f43b0908925c7e5ddd9278644838f24207378ea122d615b95a1fc503d7752992657f94d6b0d704f28ec071952ce9bfca68c5f82553e5e335a9d930e826f0ced726883ee9e69f8d3ac2daf987770ca1c65330c839dc1e75f0eade675eeec84b690eee6504a27b81f05fe3ff741ac350c0dc787e4b593e314bb9169435f138fc7c0f63ea3e03fae3a86a2f3cc36e195278cfb460bbb)
(pk 9 28 0x89bcff3465887dceb8a1278c17460ea785232a477b04bb37b582d3284c4f8734c32b6ff8a6b7e11bdfe3c8d53aee8a2eefcff6b1ae58c7eecbb7f8fc2b6ec3b9942bc5aee8a97041a6fdd85bdf3b8ae96da71a3146cd450df89acce330de0d32bfeeca3da5d858743ab015de1b75900fdc3a4e8e343be2791132a9d9a764c976791aa68359dbf1bc65eeb65baed3b112dae85296ca6fc710c46bb3b8689b0f090ee25d868ccba2b9c52ea77f81d8ed7e7f976329753b5296c3bbac74b8dff33a5cff872ec77df0ee44c3a6be26195c1f3b68cb74edeaa6b6b0c48bb7196108d4b0ef86ee195da1cd983a7775c0ccd0f5288a79b424de0d0f8aa45defbedea6b618bd96a7059be64210f37e9fd584bba30870df133c5e6b3eb7696634665db7986a282aa0203ee8aa919adfe66ab4bbed2db4446435fd32110f8c247707))
(pk 8 28 0x28a5c1348d32a29ac2d071ad77123a83c0f7312eee71e2bb4a1cc84266c44d7e54135a2addf607364e6212de79068c4215e8d3b03d7805990f539e40e514541430ca0e1a279957e61debeb6ee84ff145ae083fb06ef819603a4d208d8fa997683432eddf1afa26c504a2ceb442486404bd3313cb67faee1c1aa4d68a438c33364264d6876fcb4560ca252337ca7f9ca5bcf19068af151aa8c1c5fd0eb4caba8b3e98414ae2a68c0e8b7e9c7945ca3b96f7e6f17a604a2bbafc3d6eeb8e9f29bd3eec44070ca9ea37f9a5857e073febcbf1ddac5ecb7ea8db4c65b1688945aeebdd))))))
(br 149
(br 120
(pk 9 31 0x5b83e965ba35381d80faa2cff01eee6b84fbd9a5688b635fb25f62d61795e9dffa0bebe77c11b40f460a33ee5dcc346333e6fadd4e7f9e53b35c066345098587bdbb35fb466bbccd919bec26960aec9de06d7f6cdd04c0e3366996780332e7966c93fc0e0396c38ff4128af56e2afb6c20375d3e61da050b68aee3345a284ccf49a1c6c7b92edf65ed128b5d26f50bce25b96fb33c0cb5c5bde331afee52932d91ee50af36d5792e4b8fc8f5d49f823ab34827bcbd79def2b7a3209e774a3733689a1c368a6539e5b86e0becd92d9041c2aa77ba2b0841da22f50bde65b4bdb698b6ff458cdba2d43afc650540d77c31873e1944f6e9440e7f8d9b30331b941661d7cb0cad3376dc9f5699e75e1c3314935fb49495ab71982279984cd7334541fbb)
(pk 9 41 0x28c2ef3e0eb497b3b0ab6bf867bb5a728bc0e516dbb2ce597b9a29931b85fbfd16433f772c94d4ad2c92ccd35bdd8dd4e6f6d799f7d774ba5187d040e5527d39ee22956af4e7c160e5bd67cde22b777fbb49efcda4d9ace51b49bdca5d1103a4cb21432ef8cc619a60b8122eef9ad534a632bcdea68fbb3aec84d7fcf8e37c54b2c4ab9669b3a0f6f8e908a6deecc7e4c4985d6ca2d9d7abed262d76592f35bcfbfdff6d21071868c2889bc6ccf438533e108ca12fb965b5381cb29bcf217b35cdb3bad4714298af7088eee12a5bb378894cb33b75ca593201e1950e1f4b33f36195ccad61ef2ca9cfa1f86d265b81f33057652a3091300daeef72b45a1eb743b2cf759a0360c0b0d828498d0e3edf966034ab525d148370ece2fe7ccd96673e51fecf3c7be174749f12643fc6cdce50f84cf7333d569f2cd466338f336bf69296ec103a67bdf749f4b169f43d3e4abb2375dbe66ce603cfeedde9e0c89fe8b7bd068f8dc3ccaa3ef6b9dea39713e8767db3bc2dd193d7772a90fd761761a4c0bb67f81cd74515))
(br 164
(br 120
(pk 8 33 0xe525d6cb7f7c22f904c9cf27e67b740ae56cccf318a8bd327730e461b65a07de01b756459bdc77eb80732f703e00ceeca997bed0de6c2d8d551f6646e334b668f32e1955c799f0cee95a590fcaa2d412cefc1d0abdc0bdb76a544b92e653e797e8cc2bacef1b93dd6fd79b68fcff964f7e5d90ea9546632896d7efb799e2df388ddd633197e84d546d1aef5bdf207f2fee4b5692ef78217dfa970dcd3df7496f50bcefd22ad356ef765e69b759a336788659a7cf2328217f9b3b833ba1eaaaf7c33f7665)
(pk 9 39 0x7a8ca1dbecf1dad898c2c2aeddf21039bd0497bcd16d7d957baf4772884379ef82832faaa8ee0d4bc3bc59b5bc277094db7dc20c95167c669158f8d33b2abd1d41a64de432ec298d250960af45d8943cc659020eed4cad0fd831d73fca6343f3ce16cd04de65551f5ace0f87e4363e32ebbe834fe982c3a0b8ca033e9e43f39efbe235b3dd97685950cde8a67f874b5466f60f9e0953bee412fcf81f2e1912bd57ca8c3f17c88655133e5adc0b484b73fbe598a77ed7c0e715d90b7cb61e22d9af97fc699ef71dc2e195d945ff5fb0a55b239ccb3298bd6e433192f198dabb9f4b2756e1739bdc859c06cd3ea2f9407cb19f0b34e6074ecc60a8b2cd04a2b71285d262d1f4ee2f90c44cf194bee8f5bb1bdf420dff5f2d8a1d8e33fdb345094685e330fc2e6783eb7114b9b9eedd5b966eb1bb2f3e96c06321fb3514cf0d17c442e97fd099a6e6c07e10ca07c945a07655eea54072c378b5f95a61970dda6734130d183294c0e4a73654d34152a65fa4bcfa67ef0d906a1019c5172cb2eb6e98cc33e569a6973ebf56e170cf7911c98ab46f71dce7b6195dabf29a5c26677b9cdcd9a6a3ef15))
(br 109
(br 118
(pk 9 28 0x132c5237d4c382f2d04f24b0b14a9d1871a7b089673f684d381611afd79954a4f0931d1e9309997a4ff19ac5de5bd5e6d3266173dbc878a16e379e6f2be29acc6867c2666b9e429f38f5dc2660546b70d03e68d2caba232e3378d4f964a26f5dc9e8b0989361cabdf81d1a8abb93d9bd907465dd04ccc13f138f2df943307e6521c5c879f6ee0221728653ad78364c87c20bd9781a91b02eb7872a9652643a2b7aee4f0d0767c57b99a79e1621e5cfc72a4c693c1bbe336d2e9b3526f15705b94e7acb9b57849ac6693279bef0219b9f5ddff37b064f72b8af9147ee8b5dcd61ac1b9b2cdca2e6784df41a68c35979bdb2926c0b34fa25728cebc1b84c66b1cc0d067cb2c186c1c1761164bb8bb0e8b73de73e17f73dc965d1957731b0b3af59f21946a439f3e6b964f2c81d9aff90d4187c9f8705e2d6e438990e6996341acded2f3973e29d184a1de333c3f0393c3426e6d05f77c25a994cfaa82a8b77c659f5b94bd49fd2f34384b6b16adce6cfc26134c7be9f260c69fbeaf0986957949f8aff)
(pk 8 30 0x17732a74981c75216182ff94c4fd1e919466cb1bdf68a28643304a4a6ff9170904cabe41b56915a794a36b28dff0e67985a435fff6d7e0b298c8ca3555163889837e7e5b099e074bb2f25e5959d6884d55e4e6b70e607870bcadef03fee17007463ab2a6f539e4632ae265ea7d4e5f2982e0bd18095a3ef04f2f5ba7ebc69318e3765930ea565526fb458cdf16be7933d4e66bd52efb19a2dd953a5ef859464bd37e51a3b49afdac67b7e9a21c4cd68aff5dc1d4f1874a8fdc5185b454e05ed28c170e05a9b2adf764a2d9946b6349d98da57727abf973f3ddde578a37b9bc5a7f8cbde1f039ae1ccfca66b1702de451838d9654d31b6f9b))
(br 99
(br 153
(pk 7 20 0xdb77cbc7dec9937bb252934f2125e056b12f0fb4449a79eab6b69fbddc9a6b4b116dfb3a0382c3ddb6d863749e4bdd772dd81dd92de68fd4f5794cd60b147efc5a87728be73318ca5b07ccc0718e9ad0b0dd85edf14a47688a02f888b483ecd25f46ef)
(br 120
(pk 9 26 0x4b834eb0db72a8240637851609bb2edcc8a64c609458288a4eee1744bcc455e2d696da1c3fe5d1ef883477e52431b8dbeb564d5dcc6552ef762ef0515e99770328d7420e1c666307ad347cad3ad21855bed7766beb6dcd2db31afce6b72ef8576e50181f7c51439753a4c1f17df65d2aafcc6b701a281f6214e92896c75115fb0a9de3499ccca2a91449901fcb8ddca227a7a56e4b851b1f5db02cc80c3605bb81c2afaafce64369bb2d8d048ce2f680e2e81d6ef3c33fdafee85bd1bec14733c56e340e03dab269fe7a7de6d86c6406732deedba3fd55debb98ff477afdafb3b0e79cb947be7ec592f2ef2c960630a946d16f209293330d2c697ba417dc3285232ed413d30463ad1b957e5f8da4cf27284dd807971119957eaa79765b6645a16e17b4aa05994f29367ebb632ef7407ef4f)
(br 113
(pk 9 37 0x17731bf52e936d93b2eed6b3a833b0742b66d7d268aec9874a0eb1cb08ef837f40b925dd745d4ed921d337d91e845b075860ea964b2f1adb5f968bf4596ec91ec92ca5d675f6631981f4887cc0728f841b25a43281474dbceb24b68a35bebf31bae1c108a7e7966b2f5349d7d991a2d03d491e936cda5043297e35a5260767edf23f0de621632da1e9c036b684656953a94c72d0ede0d98dfe31a789dbfc43149e241bd10a475b7465dc35ac438ca5b358d6d8cbada225ef52a0b3449d02f496c53a303f0834e6fd681b641cb8643e35466507fe669126f2eec66c544978a14f498e1ca37897e1a4ca16516d86d3b0eb7c1b5f874a4a512a7259d5d78693f530ccdf636265630ca3c706e8d3c3eb70e59094bacf17e99460d89568641cd625e8cde5266dca61bb83665192991475b5755cb37dac3294d6528c3f04cd0342ade6fbfad96a303ee25dccca36b07f16eccd3d42d963292c6ca6a323f7c0dcb411f22959493456c5041976320fb365b092eea071a332518705f5a63038c70e6b1982ae84a9714d47bd4aed)
(pk 9 27 0x3eb496873c5266f5290ed3c326977072ca7e985f68f4ef497ee7ba5e4394be80e5dc3d5ebf298b1cfa337add4cf714cb3ea109d31cb43b955ea37f9ea1dfd3580e038d2fdbc0fbb8ca0b2230d1d534ff3d5d705121b21a0e12cd57adca5264bc66bf64975a2f343ef8ff0d6b04a789e1afe2ff13aa3e7647414e3c351d9bd7fee0b9090ea68c5dcbbdf84b24320e6f6fbcc29934ff525ae92dacdd37c5817ee331093e1c5297468a83b46c352603197c5e331aee0e1228e585649a414072134d1a23168d3c7be51a3c3227680e1964fb21465fb9776d5e87dfa4b7b999b435acda4becb78dfbb9be6b9688d9278a76f721097a768c97b16be0afd19df987e60abd1a5ed75c642ed2f32eb9d49849bcd66b5b16bebd07cf3f719e8801c6af7d73a6881cd6931ad16937a0af4d6dfcecb25e03fe9e2129dbcc1bee039ac292e9acbc2d0f8ce2c0e67d6eaead2f396820f8cc17694c98cbb2f709519ad16a79be7d7bbfc632bca69d0d923bcd1633111a749efd05a2c5b77296be37a119046120fc525))))
(br 174
(pk 9 32 0x1cd8f1a58189fabd15f6b112cc849b91749ac34b225037de12e7b4b0d04b36ca513187e588cd0efd55169ba5577bfc1b0b9de6e15412c895761117cff247602bd60c2a5c666cb2550dac68c452addb7855c7d0e4f3fcb10a8ef264b8cedbd76cb4db1d0eb4649ac99b359a634c67e891576834dc1b32eb01abce6827d6e9c56ef71dc2e358deb3288d6ff6d964e63ba95417ebdcfa69f78618d2c85c77690f6d9f5e66b19bddb46efe999b34d468273254584aa5406635dc256e5ddfe6f399ac65fa6d8b7ba0af51466170f8bbbdd148a249d0d518746c642aaf336d273bb0f59761a949d8a4efbd4e69bcc5b0a1d36f692fee15712da372d971d18ee5be919b018d1fea3c8c12aa16d572237dccf2a5111dcb8d4d41698b12f6e2418dc68376b741a2aa54068baf22c99e3320d9ccd6b7d14aa323ba4c3406afbb58e1)
(pk 9 30 0x7aa8a4e6cab7de307eb1074b14393af88b4474865e52d86c7d6aa9cc64650f3e8d0e3635b8aad239ac44c2a89b78b12dfb8d2376c04d62f75dc17bc661b3785d9adb34cfa770a65a552cdba69154fa975234b1126a2cfa14ef2163379cd4a9473f0aa8436976db7c2ecbdf124d4582d4d7b9646ea55ac1b878cfd20a24af0efa94426b2424b6a6b6d80a5e92476f80cfa0b61926858bbfd4fa170bc6e42556180cf50abc6552c8dc2e1e2b3ef1d32544b66b1a04fa8d80fd6237d36e39aea957bd18afd23295484e212678dc6436eb0ba95318541e19fcb86db6af2d9085468545c5021db550dbe23296411aea0f8dcfa6343d55484e61f34cfbdef73894a8c2e779dc945577b6ce2bde3a584c1e2c46c06bb8caf7458ee7d21299ac4b04359bd9578f741ba32c424b7d2e5162e6af1983e1f99b1bc5c34641b82bba5a286e2d292517717b3f72b48dcfa6874178cde3307c1a3f55bb)))))))
(br 137
(pk 0 0 0x0)
(br 122
(br 118
(pk 9 24 0x16546569668a208f6e56546fb0701c4c84513fd6ebf7f4c45f6793704cff01c6e87ba5f83782ff3aaee6c4c9048b6ef75dd46790bcba571c8acf61d21378b415b64cfd21669fc7749aee13523963e710b92f7b9fe341c61dff3a9bc7bb8aeef65b869cbfc711f82f22ac8b8758763fd14f25d5187e17f3c7f9ef34cd21d14a2930bdb6ddbef315ccd45bd8868aff2ebdc26bb90fba790463352ce397f4d7e66c6485ba393a94be85d7ff6a08cb62fd1ae1cfe2933a2cacceeff8c8cbefc6946fe03f8dec079319a2ca3961dc3ba9038c9e4d626fa608de62e994b16964fe9d8cdeaf1a4d16e7b1f3dcfefe983c66f545a594526a4267530cf7fd03a4d2cf53f56efefb7c7529e5af9ac6a115c03c3908ea2ea2ded9b14b7379ac0ebf38a58a68cfd457b66bfc1dd488769adb14b1ecd7ef7731)
(br 78
(pk 8 32 0x25b396e03bf9a6f37e83d4a6dc54583b75920aa50995db59a522d0d93cb6c4c2b8a8ecba3fdfdbc1b15a287ea54ec159afd6d7b07e8a2e04cafca415880e4a20f7b441f7e82bdd7c87e7315afa6692a94f221b343c2ed70ae0703cfafd2188c16e8959ac335eee35cee35c69ba15e1c5f018576d0f38add0466c31dc2efd3eb34dca66567eb50a8176f721ee361337aeacd52afc1c770d1b9cd7735c1e62228d73390cf20fbf6084c777286894faa55dc2e3132b3f0b)
(br 130
(br 120
(br 119
(pk 7 32 0x2295fcfb70f960c73caf7d25163e0fdccd37e4ba95eaeacd17c4573d60fd0cbf39668d9e456a5c971aff318d2a515e1dee2f948e64d7e7f9146db52e087f8a3e7e997499cdb4f23366889eea519a9e0a5a2c5fd94145cfe8980d0729971792edf09993ac65a445152ce9b690c2f17dae391c9aed2db47ba197103626f74151869dc1b77)
(br 149
(pk 8 32 0xb2e05a366a58bd9717c6b95ac6eb85aa37217ce4c68f5387553728f20656398b1af770572e2f1b977da35cdd29bec8f2ca8edf116b3ad14ed254f152d1aee0ada8b4b1bbf92c2b7fb892e6972070bd2cfe71399c7b699146567f7bb69754e9da94e41fc14594c64cf1b09826bf8737d050dfa0e1f35aa725e33132ef2c140ad736b90fcdb1d9fab292f5f1af0496fe148e8c535aec04acbbfb91db6cfe1780de3478e4d7eb8d77b9161491cfa6712cdb4baa1d83bfe7302ddc2f0fc8f67833d72d9ce4c0704c3ebbe482b32f72cd91c23461790c6e73bf20905c9cd5a7f80e1fa8c866bcb832270fde45bd42479707099aea34b0bc3f38976286d95bde8c6605bfca637218ca1cf217a9d77c3)
(pk 9 36 0x3320701c5e53b4cf7bb7d0efd4b15f7aeaffb3484fd0a5305bad7c8863f0efe6c3068365bbd7c99e2b61a1def2e10c5665babd03bade443038d73b84c5f764ba67a1d86f715b955f4e6d6db98751b036951696788ccba67a1dee2b61bd92dfcd2db04a8dca60fa5c867f61a1c37046d43aea37729c5d6170723cf133ce68b2e8ae28d711292880cf2479cd46ba82df1c6e6787b6be690db164a94438635f7dee539afd6438fc53c551bd5efb4b77f0d1a6ddeed94a2c7db6f5038f67ad1ed29cac1ab8de6333f43456a73f547a486d74b1ecb7a3297f296231b63f799fc1a0d7fb7648cd2c2e512dc2e565bd2f64a7158a5ec0e874b51c51a7f58c2be5970d3a33b8095cd4b7fc85ee8739bac6ed944c2ebea6e767acebdb36a3c6bfe9e4d36e09996f8d76d519594615ed1a3f0f0ec0734b5d4677365019e4e8f9ba8d7539b6991d66ff8d03e43111e5aee52b4b351cb191e1dffbdc9b607457f8061ddae3a9cc8f7fca21fb06531ae45cb77)))
(br 85
(pk 8 36 0x2151bd42eed131999ef55869899b5bc7511196756efb215fa4d460e0d7f0ad723f02f0f0ec3d5bdd95fed0303ee5bb9fe01e5b519fe106fd32ae1fbad05f61f2ca1a3207e1db3a7117cfed76f90eec974ff51aee07e9fd196f29602af3890da20f974fd345a9c8f2d87e21e2c1689b787e2eab54ab7073c85a6603e75045d4383c5d076c5048f6f9a7b57e9343b1fa0f773f90eff1fdae5722c07876fbf5773fdec34d0e320e78afcdb266c4a5cb773fc1ba33d868d37f43b7e8bc43bda877e86cbf79f59a31)
(br 107
(pk 4 10 0xb8cf7a1ec5b603362ba4ee2decce0f)
(br 108
(pk 7 39 0x1a7f1f41d5468fdd5e173fe84b35d5a7e2d729b42c77fbaea1afee4fd82bd2099c0c51fe8521a5bd8cf91a4c67bf2f5bc660cd46757f875f319c88844d9a2e95c01dff0e138b016327b099d5ee562ea2c0f14c605c2bed5790e56c1d1a288285eec6389ecdb1659de630b851ca18fe8b163359c4c3072e57213eb6b343c6705a2b690d756f8d523b9ee8adad7)
(pk 9 39 0x78a07eca9fe62531aa322de407fd66914ae630990e56198b9f407dd1ec19e2db86bfe433ca90b94dc8294e7741368ae758385738cce2bbed3b459135a9666c0f3243e4adc661d2b413d7c3f1c8896da22fbd4baa6a952d9e11f73c8fd03cb6f78728898385b4e7effca3730c95afc11289e45f671a53c987c6deb6b88fba80f166d70f86c665ca34383e09fc06db9f4f2da966d47966c8dc87e82970f90cbad059c422f1ae0635ffe7eb78d7a310fb4354496ba3f46d78d77f1cb69594636e57b209dc15bd83c079d5fcd77f86b99d2dee1f80f05ed8f9444477bb85f51bf4e23922c04728601995b8262f3ca58aceb8d34bfca305d6ed3f7255c7f2fabc8652a88e4cd2c56b995ef20fcf22f1e58083eff67068ae1e15db4281e43970dfb5d1f24cf656e553c11bd4adae8f9ec43df0d09ddca73ba9ef)))))
(br 166
(br 120
(br 207
(pk 9 32 0x576eb61ccb80e7286619b8beba90fd64b8a98f92ee61f0550ec896eab8b70d60c5f5794e91c7ff06cb0545ecd097db96f119885231d22f8e6bd3b5d59a37759756a0a8216779df6ed727682e20c6dd4d0993ac9439743143889ae87dca6b483f188d0bc6edde7ed05f5bfd3bcfd9734d7b6c77cbf59de45ba5bc137c2321cac2b6b9cf9d85ae4dbe68cdb75b2dfec5b297ed2d2e8287317f1ae35c6bed2d82bf4267157a58237db2ba59a52dd15a98f7532b690bc1f1bb016ca2f948890cc7b76d975a29d826ef8db295798f6f867116fbc53134b17e52df7bf79a4e257b4378f2ecbc975b6d0a839eed2fd1b9fe6b8554aef727b9896efdfb2b853f75a9cbecff3f4afccff980bdc26968768baeff388ad7e530ac286235dea507ea46ca509341c62b50d82a952ca63628a677)
(pk 8 33 0x17a5dcc599592f1663f2ca7676cdf2be91882a9bb4ff4b3241cc95d0746c09fea1cea1fcad2cb2af4ba59a1fec8715d0a296e1b7b00ec7af96fcf0fe755b126a1de60a428a9643b19c08e31592037e45788e62ed3863ef7e941fb2f32f0725d8e8a4203df9571686c6848323b1cb376ea5039fd8c15afa284d2552df16b83436071d4c76684c56f3319dc7f35c570aabdba7b15b6a98ff0362fabc8f825705bccf641732925f68541b1fee79e01ce6ff63a9467416575786d7af30a9eefc1b5b01d7e7f8d057bf5304103db94d7f2fb5ae36cd75fb4c88576d0987c3981d0a94ff5fc383f73c36a5e1afd347dccd70f697b6cff35df6e4eb073c8d1f2bdb96cc37e9cf8236649dcc42bcbf7))
(br 176
(pk 8 28 0x618a208cce4bf6cd165e4bc91cd691ea6bf4a68df7b93469e4bcc14de6f949bc0ec14e69db35c9ac33b8dff6d7cdb8a01fbdfd39703807b73ab742f1280c070e70cebfa08cfa75f78d383b6c8cc36d526d9dc82716f01c979e4073a94862770bcdafa6b12863fa15224381c2fb837fff2ee591a09e477057e9f5de2e3f4adef370bafa7bc38ee1f1bd0ea603ebff77e90cd30e769bdf165e9dafda5be1a3bc38e3cfc7c77e5807dad710fbe391b039ae31a5)
(br 164
(pk 4 6 0x751dc2e299596db607)
(br 170
(pk 6 15 0xc7778ee6f05b4b939a947196e1cdf1a3ee1cc41d2b17769a4cfb66fdf86972311c66f8742f7)
(br 183
(pk 8 27 0x7b8d722ca3f47e6fb9299e98adba9d842563a83ea77ae863a9cfca538f49836361829a467ef7d0ff724236415b0ea31d9dee38c362d0ea77b38b5096cc60e18de331c9df537504598a99c867a63f8cfbe430d0ab741b0ef71a766375a09fc8f680acc8ef3f2761a5a41fcf78ceef0ab884ab1a520b415bb77d76de61c98e867123cfeb5298e73f0aa0b74b5f32b02c37735ab6c5f48cf861bc7d20e00ec7bff73ccbf8ed74827236779ea534b94456070fdcb498dbf68f54bd3b4466f5298c6e6dc8ceb1b03a0bf5e63b988626325efb3790b6d7a152e8c7a516ff504bf213a9046ca50a78cbf2137ae83c5)
(pk 8 27 0x104e7d4773bd6e0d72a6857d4c60701cac176b0c37fd12fde363b8c7171ff0bb92aec19c57eafcfcdbee390b06722fd1c61f050bb0c776ea09a6250da9968baf7a53fcb7730bbfaf1a0872ba1bdefef36d8ef188ae677f04c72670fc5adbc3f73f4fe147f9661b88b6313384d87044b8e2dfde396385e37e7ec369da77a0959833394de46d722b8e463ff388ac0b2ebf5294c6c7131c2bfef98e60eb9054130f48b83675c56b7ed34ae906fcf2533bc71b99ee622ebfd3a03f2d67e1b189ad274ff4b0552af5fbea277dc68eea41a0c7d2db1d4696c5))))))
(br 153
(pk 7 24 0x398bddb158bd57afd411639d2fcc4fa731573a8e726b512b5cbbb64316b1aea7130c5745f839ac361c1290c3e7d43bf59ab53705549c84a1bdc9ae6ea5364baf767e1719a1cf658ad5f62b0e44a5a6f7b9b22b098aa09f4d67353)
(br 156
(pk 0 0 0x0)
(br 100
(br 184
(pk 9 32 0x7ddc0796872960b3ada6f535a44df606fbdfcae21eebdca6b74b9acfa7b054680e2ecd2ef6a0a44c5f3f9e9a1da5fbd6e7b9101de5264b173495a9a439ed774ed4ea567468370c828760df16887457799fdea2b66b698cde131b0bb0ed6ce19f6e5d6d4bb344443b3f1b8d0f85d119def6eb299f4b7b5720d81f15bec75618286e1dd60f290abf46f143db93384c946f3d8361f94873d8f634d6d17c71e41cc430c0e8a6b873a85c1ec69d7dcc7b62eea782d73bd3b23cfedb0bc7bddc2f6ea0a5cbba1b34f7316d82bccfebd073df0cfd873d9d72b0ae285603bffd8cdbb8bb48bb95edc8a13da36dbb91c8df71ecfc56702034ec5f6da9a398bc29f9fcf6a70732a2e3924fe3b7c618b682f4e5b1baf4f27b5ddb6cf2dc62375ea835f27304a8acf2db8763c8d93b1fedc62fd0d82f41ffcdb0a7daae88c691426a605e5dfabbbaca67786bc9c431b92ddb814be21b49c828e7d4542b7b2ef04bb8bc17988376daeb1)
(pk 8 29 0x86d7da033f86c1de43dfcabff773dcc43a03e72bde066ca4d05b6098dac458d3b0cdafb2b015dbac41e256bb900dbcfa09a935a29de5896db6318736cb1d237ae92deecd3eb485e788947b36225df634971b0aadd62860de6838caac73a7e991fbd6eb5129f43e00daf044bc86dad278b19bc6d074b0dddcd677aeefd0bb74f2975bb35e6c3450d9bd9fad4dc53134382a1b6d9bcd66b8db1af6375dd04c40deeecd49bec14cf2c41c078af75d11658aea4c62dd0a85c56976d8b16ba2b4adc158669f702826df0e15e7e5715c2e17a8337379c56ef34b0561bdc566b29b951182d9f80e3515b615668c43c49a295cb1537e15c8761a080f77159acba8a63bf00e821f132eeeba90ea457b0d1b14b967))
(pk 8 31 0x1fa2b0e61fbedfa29fbdcfea7d20a34ba15899ac1b7763b2a2b9e4539fc156ae652cd1157bac0b773c84d626d7b88829ad6b9f47905dd069cd950195a59a9466bb9c59a6f4b0b90c45165d3584cf27d35cdc2dc7ed733d3b61a1d2ce21367f040f1cff4ad250e6c7d4d79974266f0fc2ac77b9f1520f33f221735dc833910d34c15ba975373f38bf54ee535ca4e6f6d2150a9a69e785e4bb78bec7759c42e1304bb1c3e173f8bfa54a96c3671084e081ac7bf0dcc722255b1d496ca5396b81a31def2ecd0b8887d91b0f945b95ca6b1deecd11098d71558834b76bbc80ad7ca81acef6397d1637702ed7dd1c79281ba484dadebf35d77759c42639e1f2533f604b625d8e03388979444573ea0b743cb4fd5a9770988a1d04bb9d59cb1162c71b53))))))))
(br 107
(br 114
(br 182
(br 130
(pk 9 28 0x343c6937b8f28f82d4b949373027fa6f6d4b9b835f4d2c0f170ddfc5f9993ace91e15fa9ce286fe91682d48bc2d28f8d3261d28b9b2303cddc40915a5a922a590dcbdf0c6b8d69b43e3429ca734f37ca433f737afc14cf61ae80f52df65e2d779bfca6b9bc1fbb97e7338f6f838050f99b3b1a1b5ccecb90799c2d55c73cd43b1a05fbcb0b58c88e591e154d68b5f43b319bc2f6979b7d16f7ce985b59a0e399490ed3b86086ab8d15fe8a46cf566a78567bdebcd3b3325bf59d6c471a940f979eafe5d33a4b03df93c1be74a64eb5cba3994d079337dde7c109581f3e0d5694a5abe5aeca94849fc696f0d158986b8d1c6636199b63e335f2479bc377e05613fd4fb640fc21b690702c1e6f0da798f8bc1bcf32a0fbb9ea1ad88295ada97140703d817155)
(pk 8 29 0x2d02f3e4f9c417dea9b9e3bd4d57d429e138fdaec9699bd6668aa5cc25566ffc7fddcb30f034f50d49b71bcd4d4d5dde3279bcd365e5a770ee16b95549dbfc0fd37e2161c928911b095acd7ebc6cbc9e55cd973114d989b9e3b85c9e298d42299683d4863e53f61348d9288d8684c37728bfe69e78bba16c9fe2997771e0d3baf973ca3e5aca9b8533fc0f07f238ee56b24b369f948dcb42cc26785d8c3761058d86493efdf52cd2e4fb1fec969cf4f9eb911b986fff3d45a1ad905a98975339966f4c531b31b9029cc6e39dddb1391cd482fcf3d56f35f987867ca9fb23a5d77446a6bc65516aff24371b121981a259799eeb0f9b26b84c9e4bc366a5d9c7307))
(br 103
(pk 5 15 0x25c9954dca6725119ef885fc558ad20bd18d35685ef7159faf70a0973)
(br 177
(pk 8 24 0x3352277616f79fae47e9ec47212a6d4bcad14bf4253c53467ee9618fd7f699a2c3965dd2c5c521456041a96d1a27aee770ee0e33affe66b35c6b97a35d26c5b7c6caeb2406c7665364292ca2ef45a7814246d703a2d089dbf39186599c15fa4219744f4cbd0313beac638afdfad60cb85f164aedea6753ca6d12ebc7a42ebfcdf45a94843a1abf39699624274caf56486cba8bf319dd405161afe3b9fa6f1be12ff964f13d2f211dd7ed2f3c31ae724f6486908eebba31d9bb1bc2b24cedf6dafcc6723b81d46d2f32d0d7338486dbe9d2b05abf5192f0d0fed9f)
(br 192
(br 99
(pk 8 24 0x1b96452d30d0afc4b6b9946695a1565d63fbee786cf4da42c7643a9db49b2d1212b5aea622fab686cde0be6618900beb9afe4b79a5e5ddac330867f1ff377cd61af7f2324e2cb3d322ab5a235a5eff0436bcb8b17553ef18d84bb2d37d0848e37c49ec93beee6b515af8ca1f073c360c6f7769298ca6b6f9affa2745a7ef1d2f23c2dbb6fbc6d2d70ab01f0e5b2496fe4b4465c63c71bf2dfe451216a2afc97bf29db3ba216ddc5f97e2576ec897a10d7f52d962fca9f89f52fd2f2fd089781c3c76139cec97a44214c34ecf12a7fa25ae5cd08f0fa779dda12689351485a5af2c5a298561aee7f8b35845a5f7a4369299553b453ffe8d03299d74d70ab453cc9181e590829a468ffde455683bfa4bcd6d1a3)
(pk 9 30 0x1b41953c7f56913674d686d7e53379a64f527f9fbeab43b518131bcff9792f7aa83218726bf89a90d91e3fc5fe99db77c5d59432bd33490c0efd3382ca6a35d8bc1ae656499c362607f69bf46bb9683652a0c53ef3f41c2f0cd6537d544787b45c42a89865fd27aec85f13fce209ddcfda368a2c2acce4bc16ad1979ba8d3b35c5a391ca9aa90c364bf34da568a62f07e585a32bd40e4f35f98dfda2e1ae07d549fb4fecd0a4b7a9575f451c435c691ed45299fc6d0b1f3ea1ed942287bbfd547a4f5720ab9a672189193a2df53037625879542ad3f39aedf4cbf03d55dea31692eecf4ce7620a24d8b2b4cd4eff403fe93bcea2cfeda961f25da7546d312f49a68b674fdbb1cc2a3c01f69a653ea7f28b3a0b12a43b171adde978568ad6b2748f69829f4d12a0f8d3f516a2da296d68d00b61365fae2dc61d21f5519fd12a17a9acbcdecebcc979a67f893cd4585ece9ad37a2ddcba33c3))
(pk 9 29 0x15994169fe6f4ef7cfe6b899b85c03ddceef305450ccac2b7a643fd2ca1945eda77b4c8b861a4bc537e82849bd86d3f0bc7a6c23bb2a12d3f3985e1b29f782d0f9e993c7c8c7a6d68efdb9d0cafe07f62f345218acce69fa8ba0fa10d76d0584b5f37368d799ac15868a7a64bc5617ab429bb7bc1bb5cd6bb86ef8ce562475d2b486c314dce58773d4d3130d1b6fcb469892eede7e94d7ece9a66f16bfc7f362772e99cb2e906e1836583be19a633171fe56f33f40b96bd4ae2a91fd76126f2786cff619092381c6e35c937f99bcc2b8a451784f7f194a60d422b693787eb9c9b5cce7ee11c892f5deba80f770594db175db3655761f035b125e9d8ddae5a07c6521b6d26521b674c6c9278dcde12df02fea74c3f31ae1be18bea3f4c642f34bca63735b2f33ab46107aec36df6c5bbea670b90c846e56ed30b3ac31b6ef26dd5e82f7f53416efbfc5d8d6d3ad28af4feceb0b2f216b9eb3b359871472c3b61b97753ef798ad4565e156c32b1cce575358dcf1ddbcd148a24361953cbb534ecb0bbab57a0f4f5a0abd7ddf2ce5a41f6499cf4db4b2bcc151466ba2eeee779f)))))
(br 108
(pk 5 11 0x3dd842d078bfd3882a2f1545ad74ba5ad59a9f)
(br 110
(pk 8 24 0xf7bbbdd77f76b875a5e64b7f51a28347df7db9d016364c42771771de2dec8b1dc9ef34501f6b492e8df5aba24c8acf167b2b4acdf3382da5b5170c0f884d72793a935fddc563761a299b343312f7aafc246bfb9fd1546e7b0c371eb46b99dbf2ff0df173cbf8ec3bb64246d93426133772ee127f2127a8fc613ac72c5ddcd860b9af2c321f1af463bfd6d28c30524d480a76357729412bbef31234953c435c5b24f4da497bcd8de33f834ac67a31dc41cfa9dcaef)
(br 93
(pk 8 31 0x6d1c88bda458d07c37cbcde2ef1691d7a45f9a8c1aa3210ad7e7c6667beb0c9f6d2123c0791917267386453378c618dbccd60e0549a52b5ca54bc45cfef935594a1f1ae5633b3cffa181597a2c6ba4d5dc7e9926a4722dbccf7d96278e4fbe83e35ef49f72ddf7bb03292c1adb4a3ba28cc562ef7bee06b71bdf6a74db9797bbae67bc102cb4361af2c653fce6a73eff96776370f06b9f7d07d14375e0d9cb4c0d7a59f27ce6e27245e024fe5e4fbfc96441178e7d2f08b18f6d6896428b9f51a288868ef9d1aebb8ac34779333c1b2c889693e3e42aa0d83bb06cdcd3c239fd4b9fb4ee5)
(br 153
(pk 8 32 0x3d831ddc37166b9a61b84165333de316b23a76c96e3690d949a65d31a5ec379a8c266b2efeffa2cd380e84ef291bfa9876b945de7cf50d529eb772cf082ca61f0acd725e0b2990a9db4a5ca0fab47ae13db4afcb339a8c44c69335c079ad7ea334cba13bb4bc56e5cd0bae5e1e38a46c8e0339113e990ce91bfa67a6a0ce2820f241923dd87b7fdae13e7f6abcb6c92e949c9b21a18c1ca6616b984664cfd0b02c3cb253778b022d7389746b83ddb4bcdee535794869681e393e91d9192f18e3b39bb6e3697982bdcba52b5e885a2624eec1e66ca55ed1169ac350837ea0bda634e8d4ee57d)
(br 115
(pk 6 16 0x7e8a6440bc66106dd2cce2b2169772cdb4bbaa879fe71693d83e3e1ea325ecbc9062b264d694eff47b7303565fae43f8439e1433685ebb8895a4307a9)
(br 90
(br 177
(pk 6 26 0xb54b77693c6bbb199d4f2882ef5862b5f99d7f95af36be51f9f01ff19fcab8b6092d74d6096a23fc6c9ed8b23bb947e7c261a2d6e8382f613e8ad91c1188ed03fbe4b5269a83)
(br 187
(pk 6 29 0x35dfb267d674abbfa6c8c69ac1a119b5e986e6ba13f5fe288bc641b86536118c63f57f051fa9794afb7af330e28ffdd0c6d719484acdf159982ae09b4fa08ca63287e7ccf)
(br 94
(pk 8 26 0x107770bc11cfb5f2e9ac9fdf39b233fc1f34c266780b66b06531b944e3d2ac68a6de964c8d01b0652a994ade52ddcbba5e53f29773306e3efd3aed607c362cf89f1a445de7d74da5e9ae517e94d8f8880e7cba6b2137ad84c6b98f8d4ab35aee03276a6c18d7e5075265dccb809b44980aeb481a6e649f23de529de657f8effd50675d3a5d9a6f80faec3729f4d1456e5549f0d71)
(pk 9 39 0x3436bb9fa536915a558c96d7e179fec19657a652ae827100fb5ccabf1138957450bc03ebf9aceb4fcab889643e46eab1077ac7c69c46608308d8f5a06ebeca841a8f836294a36056f0e3e9d8cdf6b320157a106711adf378cc0e63322435fc30ccb76734662b4508337a794a32b2abd03b0e0974ff014ef334b02a940e08dbe632edf9928b0777065cdfd9f12e7c11a087d683bf0210160d8f888d9cbf4ab8d77a18665c6d0c94ad71595b2c6b99cf974262d3fdfa19434ba6b098b4ff72157da24452e370b3bce253ff8cd19aaa106435e8d2899a366772f22b19bcd60f9877722977df331871424d6f3298ca43fa25a1be8fe1af8b6208cb66f5ddff3e67dd87208c1967c20cb255d761f2330474ac182d05ff1134d2e3727aa83eeb9cc17a193ffa678511ac7cb20b3793d2e82ff9584dde7fa9578f3145af2cc62ef3e840bfc0bd5669bf40e72ffbad2fca03))))
(br 118
(br 99
(br 192
(pk 9 25 0x6d290587c652b49e6fbf81f12bf3dc2878e02fb849fe56afd2f1b9af685afebd1b96ce40e1d3dd773f8b5ae3fc48336ba4c24778eda143c722fd4bbebefa6ff98df03fea436b944ab8ff6b12f32371f5a6fdf14aab7d0b7231c8d8e448641cb72cf735ca4aa2d6461d35a23498654f42c305f14f51fcd7961d6481df92ca35fccb67a9afb12105198febd6986d69e7af80f14c96b36297e683eae8ebddd86f57e2d3fca61b79b74a7dc6e45f50ff33dffd09d0392f27b48f60ecaacd6f34767f8673e81db5c5521b59bca65896c09ec74dba26d0bbe3f998d7af8d7fdcbc19c742ae598d925b12367497bdcb2a766b039aefd45a300aa57e55c5284448637da33bd842a73a8a6b8b4db16d7c0b1ae0b0eb6fd699dbe431cc5b27ed222e782c677f52370cde8a6283c751961f4748b5b10e19c45a7a89194cf7703b776be8b070b6d76195553f7268ddbe74ff42762dac5d554169dbf27f6d04a9c43e5be4369f8d7e5c58231b8f6b7c7559e29dbf208d16ad338dc418d)
(pk 9 30 0xbb89e97a5944247b4bf6d1b16dfcdace126b648fba44bd2f934689e675248e4b8a35c3e456325b79b4d75dd95420d3fa2e18bb8d7f986f679e1054e81c84b29e2fc94c167992d8c342dbb9ff3ac303e75595afd01cbd7a84642daf32ee7f920c5a22e7b0cadbab238b18cac96a237bd83d62eee6e3437af315b0db4cd5651f4bc1684a8d7ce8236c4f64bc6bf9ebe3d46aee4bcff520381f7119112b4979ee08c22f33bebbbee3fc7b889470845ae215330ccb719ad3dcfa36bf0ab3dc2987256ee2116944d60a552ee9d446c63bc717bee9e026bad2986cfa2d1d56568232899c9e4bcd7efaf984248486fca76d20af33f87c8b4aa4f44649bea930d7633ddbc86564b27a4da5e6fd2a90c56a419484ac418d78a66147d2318697ee6b6be37c29d984751197761855a76f5519ee3a935264bc259ffdcf6d2f36dc24bd1193d266b428aba6be1965bcc6e6b0aca46efe7d6dcbc330d7719649b68237980c525233885efa2b07d56cb15a18fa64e781f7ab8c110c6865fd16444bf1b654653d769771a148cccdb267ea882d04dcabbecd))
(pk 6 18 0x18f92f0594cfa03126ab8591b9e2f3fc0733fb822f719fd33b68fa67038334b7e7f9c5ff1bbe7e958452dc2c65e99dfd325e9328a2d74fd3706a5599d5e22a46f334defef715b9))
(pk 9 44 0x306195b4c66b51e11e98a6a7afa57ca8378cb334d2ec7d8468accf758ddfa332e9442b1327f7cca1d358a266e3e3619bbe7ebd31315975bc9e8a145be656306dfe0ebfd2b4f4cb30e86f5cd6da431bf7a5d9ad703fff720cb3e2f3394e391b2de651684a8cce365aed29f2aec19febf0714d9a09177bd6680e3637328bbe68a6c219bc236520ddf8dc681fefa5042734e69a5d41b2389f8d5ddd6bd1b99c0fcf06d3e9f9527c2ebd7bbe13393da4e5743a052e35fa28ac6ed272c607c4c07d9a7d34b9a6b26a5589fbac6e656b81b85cf758294dac17aae034ce4f2e98c5e36737cbfe6403994d6eb611c990bc17b39ae2b5923b09f4384ca8cf62d3fd7e0db390ca4a672d26b9643a440cac32d9488b1f5d5169577c207ccc109feb9457575a0e54ef0fa5c3073f8541b62ceffbf4b26b95a7253e5018da0ca354ee543b0bde6bf068e8ccc8065df53b99665ae227f80dfac8c1bcf20e0c3284b328cf7d77a50960d7ead2e86c5ed2b3cf99e1615a94619aef315b9514ff1116bd5607212b4070436191a1954a8e7c0d99ef7eaf971)))))))))
(br 102
(br 177
(br 110
(pk 4 12 0x29d4f6bf29ac423e33cd18499cb27d19)
(br 120
(pk 8 26 0x437ebb8c477c26b46696f53887edf195de3abfee794c4cbbcb97657410393ca70b0977ecf8beeb38a09057a626d3b84ddd7e135b92fde2f72a310584a83778d322b0879f52eb18bbc7532ae418a9da299dc0e820b4ba31b65c6201cca826989f96c9faf0d3972b8c4773181d7b535e418e336b814f917cb60ed7858a708637e974617cc83b988984ed8770515a5bf4a3136115cfe1deee5df8ceb72ff86216073965d8e1882463ff844bf9fb76cab94b825e57e5dbd94c63ddc7f2bfed9187411a831ff75de69a08b2e5e60317cf23f84c3a827934d2de7857e175dd4e0e1fd0e69bce5d055236885c6b5cf79b442ef88e82ddeb49e702bf298b7060fc41195868c5c97974a3e7832f3cc46107095548da20b01ca3317930d4ce4655ba0febe5976ecaeff)
(br 118
(br 99
(pk 8 24 0x3b86cfdb5bd9fcbbb2ada6bec9b56c33bf1edbeebbc642ec9bc14da9ea6afe2c5dcc4c3b45e6ccffea194633321611133947deaf183abc7f0c768d1ac1a7f7b87069bd8081c6f4f52abde6bf962b33a3d82df1c2ee2fd73c5715a52fa01c89d566b0fbb5bc7de4d1594a4f974605f84c230ae838893a6f25ee78adaca63eef9be528b64bd4f27df3169ece5523bb859c96d4a4e92f78ca6f36e85c3f68cb3f8ad167a65705e2be540f656086b07fd0a2df3cb5b2a7ec15b87eecafd5e62ff)
(pk 9 30 0xd61d185fe6708b231db5f11db5bfcc4b7422b1fe342ef63ff9e30cbf69efb785b31798e30ebc618bd908b4cc7f9bf7443dba090ec05c4eba7b9e17039fd163321c68af68844c6f3ea8dca4f3b87eff8bf3bc163e7f8b38b12f6d2d2898a58de263ffcc967b791592d0e3dbfd9c7f8d368b81ddbd462b710baddfa7fee94d518d66235c3b9e2d0ebcc3426c1b6bd477070d6fd0ebb26f3160db5fc3edb87ecab0120d06dd0b81dcf1fe5a674b01e1dcac8149d0cd6db303ddc477460f60dca6c47d822ccb0f9078f75e2b0bc135ea1715b3bfcae1889e770c5ad7e7923b1a0f158235b85cc87b67098eebbb7c661dcfa5b89aee6730e2cc4c1ec4bd1f90e2e0c6ef2c96561f7685c69baff0c4ce967fd78fe507ba5104696333e9bcff6f83de6bbb620dbd2dd8eff9b5773b8ace2ad18331790f6c2bb98fea9))
(pk 9 35 0x1c82ce98f1652a69cbec7c7871a6e57e3fc3ab7b7fec17b439f4b3306c6bd5f8f60e655b548e482659f3685707973f4f6f27e8bcc4317121c5e8c3a8620e510bce6587ebf98b69487fd8cf2f331535d6e4e2264f99d099943c56845cf78e53e613a83f6c227b6da9c1e7f858ba9f5329cc92e3fcfb3a3cbd81e165218b903df42eef298d1bc2818887a7c232ffafca66ef7a90585aa7595189a7cf89921dc37b15e876caf699460e770fb4fdf98a5d169609876496db4a6720a325ff31077df5d63edb3e30e6f07fb1989bdc96c6fda534b8de7fd34168c871aef6b0e5b414b4ac306feff15ce455645b4c6424f9ec2cde12a735868161e09db3c884c9044c1a14192cd16f5da42189ee9ce5d937e8c5adb359dc6e9882b6c3277523fffe29ef4f01e5a3b9749e070c37b9d0eb2382cde6b3212097f8a42bfeef0d6154c6b7bbb836e8d83059acad6543f0d5f9888a0aee60d12a35c39f4c59f52b5fe3943a91c9ad7e4f194a67a666336e967115bbc2e0d17a5d3e391fd3ec752a9d7eda132fdecffed9ac65770767))))
(br 166
(pk 0 0 0x0)
(br 110
(pk 5 17 0xaa173f952ae059c6c04752b43f0785e284ce69c571dcc71118ea753)
(br 187
(br 118
(br 119
(pk 7 20 0x10e7f9440e4f37d74ce49ee81b0e4ea95ad7ebb89e5a6f34c57109bc1a753c8af15e6da9622fe9bdec7f1f77731ca56ec2341b2c9704c2ff06468f9023c8c1a65209f55a301bde78ffdd9f)
(pk 9 32 0x175161d9a60f6c5be7f2b861823e95c06d892f7fa29fa45e98ff179bf7701cee2dd773bed027b4132b9ad8e0bcbb98e770188b62df2b53c709ded1305cacd61ddec13bb9fafa8ad1430d1ac34bf8a7b873654ae7b4432242b6390e9e0d43b5bae32beb5af9bcf4d09fbea0496cd6ff10c51fef4c65bafe2fc3508bcc3f30bbfa27c38e373cde4ebd5e31921838286e25e34ded7c1bea5ebfb76ee4390c3577930683ab58382cf66f79be97e071d0cc4f436eb2ac2a56886b25d929439c9bc97abc56f31ed09dc19a78487ca09fde66b457a86ed1f65d5ba0c53fb5f5dd5eda57229046c4ca1b0869b11783e6f4bdf52f7a3e7aadc782f5e9b9be7a612a9010aedaf51f4cde1d82f2b5f6ee359be1de60d2b0c7bd5237e09866e0b078e55a7d29a404655f8ade62ebcc56416b070d7f8575df765cf8650b83b6e279ad91c43a98a451a2f06add649f0d791eeee0adfe9352a830a02d64f3f81d770e90b064fdbbd3114cab7bf05ad1b73dbcdb57714cfab48a1bea4f9acf65df7de6f56d6f0ae263367))
(br 109
(pk 5 17 0x65b7165c94c3aee790795287b71a7d3198ca582d79179ec56530b9959f)
(br 120
(pk 8 33 0x42571375af584c8c50e174fb0c55e94071aa7649ec831443267f9770d09a94b591bae0a3fdcabcbb9ece413823febc8314140e0dda3fc5dde247b3fd5a193b8be4f25b8dc2090d6def506bd6d9867c771babcad0ba927c32626309b06527fabc6e2d77df824797fee9858e31fef1fd8ec221521dcc82c188d7918e796885c165727f6c316177c114e342a28b71586945493db69f1ddc9943ffbc6def5dcf67753)
(pk 8 23 0x213f69d48efd92cc8584148639eb57975e6dade8a6b0dd3c37227f851535dc1bb514d77e0ddc9170890ca3fcef6e995776d0cdac9e1b955f27209c99ff56afc1c21bb8ca1abf27a2cb13ee42c2eaf46135afedc660ac9c9770b3c864695ad3f01198634fe0d6b79b6975834399031fade696ff07191fe0994821a1631f2199615b8230d8a7d02d5a733e02c5a1ab3ff04c9e099fe6b5345f73dff72bf30ddc6b325696e34ea1bcff728a1a9db0c73b160dcf2b5babf5ddff1927af5483433fa2aec2597fdb72abe4cf3e983b72b41b4182cf659a1c7579b745e5ddd7b137a1c83147516b09fe32cfbfe0f9527d187d56522f21d661955ac8e5ddfbba05d0637849fc9effa0955aeeda6b7d966a50398d7e42d15345fb70f31))))
(br 120
(pk 8 34 0x27c84c76d17e7733c5a615261e543f49a2a1d2cc414ca2105da5b578dc3bbf4d36550e59bfe376118b1c2e1dfbc63b6b2a32b778c632e340fcc71adf3da5bc6698cd0eef069889034d9423b9597e421a260cc12b8df29b847728a7d80b252c56937fd4baccd7b0cb14d9415782c7572065f6171ac37786429ca1d4a3d8c9479e136f8ee5d6d03b4f9955e0e6d5fb18cd523a8282784160d32af7f0b663a99c82e82314f9958477319c623b3207098adff15c16639c8b4327704e4d3c3c8ef84b6e549a081c9e7b1d466ee058c718e86794b99b1cb0cc44bb2af6540ebf15ca6ff)
(br 119
(pk 9 32 0x1d2d037090c69fd5e5d75a08be521e52b3cd3450998c3f395bbfe25923b9143477364b6af7b0b5bc0e3fcf6fb0d03b5a1dc3b8d16e9412f668a8f8d6c549df8c69ee782972671ac23aa290ede630380ef62adf8c8aa1e3980a93d8bca57104d14e27eec4661e3af4ba6f794114a5a637dbfe6cb250464ba07279dcbd1dc66876d3f877711d4cae16e87e6375a09cadcdf3e3b3261d1dd1d8e318f7ec7d5e3a9ed925d37e89943aedec67f877bf6b0521eb71d4e4f79a637581cba4f04bec77728e3798cd9d2ea4c9ec8eaf3d8affa6d673fa08daa4f6df0e98d040e4997478e73dc424c9fa7b14a86711a38dcb847b5bc537c1ca9283323477413fa2994732f626be529870cd68d75bccfe5d579cf098adf399f27f443bb58fe0f1c0e347707ee45a35b156e6bffa112e4cb2c90eb7e1f67dec26e50c8bcfd7104db8659b0ba64f67724cb5cf0b)
(pk 9 33 0x34c73285cfa9f33f7cf20f4bb0c27ccab77297758e3da55c63a4f09b227f6dfa08c72b319de0dcca2b729c5557aeb3e9e5057ede3783769dc6f02b08dd8f77053328995cd63937869e4d931a08e58768cb142b3c85cd6bb85a77ff82ab96f4fa782b31fbf1bc4cca6b5dc9d1232c8ea4f071a62b01ccdbf0d1e040a9ea536a5ccb3e4f8af098624cf22c3837bc6fdf099901cfebf76505a24f04c38cd2cba5b5dc5af60d4517e3299278df4a1773c1c13536027243a9672ee1d15bec650952b44cf27dcb7cfe69896861eb95cd12f1e3cf874cdda3d47ee414c809955a342b39ef0354aeec26335a0a38cd93f987fe69fe8a5fd4547666dcf6d18d49c57e26148659f77bc6e57255cc7c1d84739514eee19775ff639f4bf3d4a5d9456121875bd9f148659f728fcc2c730accf103457141a3c704fa9a633fad15b85c63eabde63f0457971547eaae15b85c0d333e63fde5d6b0328b86ff9add96d09bbc56e533dfa72aa9e31c791ad109b7c3377397785d6ece29779dd089f25d9dcf0fdfa3a98e72aa31c4f72dd412cb09ed77c7c776026d613966c570b026638e54d54fa975f8e59c0e7f454b3099824aeff)))))))
(br 105
(br 113
(pk 0 0 0x0)
(br 92
(pk 8 31 0x1775895a24db5e3293cab83cfa18fa59d33d8e6d871990ead3e898a73e6f34cb61cc4bfd7e27d8e699bcff729f4b416bf9a44c7e9629db4b4ac31c4a782f5399d875f8c8acfa69a7cee3fc25fa15db0ca2b27a595c0f8ee07c55b65365434ce179f52e96c1abcd3a306bc834c73e87e2b1688a7db61e822d86851bb2c57bb8c714dc9e41442173b8feff7d9f69e1d4496cc2423463ddd04da6497b6973ee7e02e12471996c5a72cfdec43b9389655f94c72c7165fd1ccf96cf669b7c5621a34b4b8f67f825b84a780cf22127a9a7b159a6a33b85d7e8984a9c5696972d9ecf29f331bee5fe7a94dda638ef7706684f6df0a1a746a518eeebf3d8652b7e8552e73019e47b0a15e94393c64aeb1f7)
(pk 8 37 0x2427d09fc73a727c7e69a1c9fa31aeff3289f81c752fb065982ae24cb3813ed73981cbecfd830958b1f169efdf230ca97e7cce22c1a983291ff87fcf9aea313ebbaaf83157531099e9c6b994f63763f8407d2f3fb6966f56f9a647a7dd6965172a1ccac7cf27fc89759f9cd92b11dc2632afd63e6c9cd622d31874ba9f1b8333b95a9d99ece974f62d617eb2f6f8176bbd4ba7b7e8aec31617e587c0e7f43b24c2274e7f94dc855c652fb0ac8c8d3ea315c4b094e18563ee571dd7733adda96a0916d39ecb5612b1b94e2bac47f3280f4651911debc673696e9d776b078b110f5e6d32b921cae3f9993d8f8ee13359ae9f4b19f060f5a8b197db28cdb9f030e6a37fc85a41e530537c387e3fcb467723fdec776daeed3f7d)))
(br 177
(br 92
(br 114
(br 119
(pk 7 23 0xaf6ee6e4ca15da15ff68d952894785caa732b7707d7a9fdaa6b0cd319a2c2ae56549fbb8a3fb37aebd907ee4bbfedd80fddc3ca375aef0651ed96e330aa9d16ebaf0571744bfe928cee4766151aef68269cc26521c0dd745bcc1f056eabd2ca2de9ff4fd1faee263013299561bbabcd3695384e585a49ac35f94428b9da5ed38d)
(pk 9 33 0x5705a12f31958516ff3f8b3a3871583012fce21fa367ee5bb6957b2adb0789d53b0da274c3a5893cace4ae79a8ce993f74a3f886cb2ed464b0f8ad08fe8713053a19f13c24ae2eb7cb09ddc07dbac34642a737a9ae4d4581f4bcf56d87e2617078ad86bbed1772ecb3fa9db45613df2941f94aff3e32dddcf5067c7b725e5127412426f76541cb6199ef3438aec1dd82e1eaf5f93e561589b6ce4cc0ca07f6b9c3af9375b5cb7c4f2baefd607d6ea32f5af3655f651b3b6ce57a33c389f97baaf69258d75946bf4593a2d1957529bad4e423ae8df6bab770cded2a6ed13e5753959b44d5a0ac5ea36d5dcb2a5b4c3313cbb37b95be0bbbcb57b6c5659afda5d669a1c289e13519dc5db0a95a54e2b60dbabf0ad4de6612b976651dc8775d18061f3e6984c2e15d67fa21c5d65774ff6f9ea179c4561f6d8e4cedd0ecb71a438b80999b7fe3fe828a3fd2b8841387159dd7715))
(br 109
(pk 7 26 0x5d07ce9b0b75e6af2ca872164bb21a10d1b9356e0f81fe76ff69b77c96566f6936bd81f4385779b0d3c561ae8f9edfe2595e2c15dfea53d93cfec36e87cddc3ebfc652dafd0e2b33bb0985409b701a836ea0a595a973e8ac650bb9)
(br 120
(pk 9 43 0xff3ef6a368cb93a598237d9446aea175b92fb64ff596c9f0a713c9b5af93b040b7e1c9e65fccc60d4f4584863972b1fcc9041fbb36d77ba2f46835cfe8dd87131c8350bf4c6ce99e5b053d93c657e2b2df769ca3698651a7b414c6a57d96ca6bf78da4840632a7df4b3699832fd0ac2df65bf59ec119e5bad8a1da5dc8a8390fed29abc6531b757ef33db6d46699dc737f89707e0a7135adfc23284ba155b8ee69bf6ee0a8c8dd6f57eb9efb6ed1a7cff30a17234cee820d323d9574e8a3e639a713e350546dd7fde632df60db603125b14677af0e46cb82e898eee5b4f627dcb06ff966af197e8d5fa09c4667f994c23bddcc40accb04a63d857290becf2736e8a62ac325f6906dc977728d3c79325b9b67eecdb0328d3e317e85d0e967f3a6fb4ab53b4b9e32037257)
(pk 8 36 0x90b323c2d2a715edc11baee541af4e20aa8cab96cb203eb7fca3732ea6507d8357862af194ee0a7967e399604b087732a5b9dd068796e566df285ca62f5b10bb934d33632cb3a35f23ee1175c418ed1a4f913c93ffa0ca1a8b1de7fb250617df04e9368ae174b45b489f87c7b4b2b30e0cda314baf0579f194b64ebb2030ca713ce541f578688bfc099f3327c652dabf944fbfc3c3b8add8594fe62cfd7add0bdca0f194a67330dd87e71798ad4e7913031da7d31b2317d2d84e667ea60b72044c4ff5f2590b9663b9a67d28d1994b60f38b06af1ceec1063b6ee39108aafd2c152b8c4c81a19504ff7f15de639a78e746327903d46e444c541b742e2b0597))))
(br 120
(pk 9 35 0x36e8d2c0bbf15b667b31ed875867c164e874abbfeb55eb0b5cc2e6059a6f59fb9eff02b0adcb964a34b7128fac32fe82d5a98706c7e5d7e732d68ce2fd2c87c5b790ca5b63eec974d96d23d7e5ae943bf5b67139acc0a51f1a6f709e5ff67e0b2212ed75b7fce6da0be528c165f30869edd19e45f7583e28cae3abc6d8a582b48ae5d4f5e38875110652bedd1a1cffdd1fe21195467933dd647a2db5ae3a8d77b0cb4e10b5d5589f8b4c21967cad91b74679128ebc275aed22b33dd62d6eabc280b16cb9c5d6874588bf8ffc3530ac42d72f4ae960fa9cf2e528cbe9e3fc4946873b8b55b79b75b50eaf131ed6a764e9bfd9198488856aec974a22d5b67e591ae5f1afbb772fc30da82d6daefd1114dff7603ebb9a5fa784bbbcb621f82ce6a35f8bfa3af27988fddb321ef69ae877ea941f16a9da4668b6113cf6ec98d4ae56117c2aba3229638de307d4e7abb245b7ca28957aa5e7eb4c7722e7c4f2b519d62b0ba8f689f2c8eccac5916b8775bae94a7b7ea2dccca2164b6c9d75d78d29edaff964e6eb579165734d0e9679326d9ae9659b08c8ad422657bfca33fc4b9)
(pk 8 31 0x326bebe633786245fa28c596f2e17cccecd3976773299512e432a99b4ac962e5b0cb7725b3b09b10f2940f96c3ad7691afea2b1dce7d1da92c6bb9f7a56b694dc408d1a5cc61c03da94c56173888831b5d4a53bb39960f09439cdfa976b1af836dcf8bdbb2b4e65df47c1ecaa8db67d29977e79c8627134cfa973db5977fa438babdbaff098ff27c7a95be28b1fcccb6da1f36aee1c9f6b1fe9ecebb90e976a379909e1f4b42085b43ebd39dbbcc5d7f5dc452c4c7fb4c5ab97d2ef747b3fc6787216119db16f46bf69971461373fa35b69df3f)))
(pk 9 28 0xb70b55e328a2283f0f6e568ffcd077623da16730a196ae47f0b62afc2672372934d6e3f02cb5122d649ecde533fc1e6b6f9a6522e2fc4d6cdf2585d9ca48669bd6ee5bee9f4625a80f770b94e5c532fe29fcc6939f169b54f0ca51d3933dff615f27f83e9ed7e53b9f8721c62dbbe456b01e6b327f4b9b287159fe0e6d5dd3c6f8fc4cb3551fdb31c6970b81dca650a6aa32fe84543b921aee5de7cbbef93c6d5dd86e76a5bb0d8f93da4c57e34db858921f740b7f9cf29af2bcff4fa9914c8167f94d54b60f63d95c3f6d36a3d3b4b32aad7314d2535e555f8747207316690dbe7103a5f9f6e99562319cabf071699b210b6942b7f8dc7295b885d162d98c7136cf9ff13eaa4f42bd03f2e533fa784ff84a92ea27e04e325c2c655c89e9d192a96d91dfa71eda07d457abf29b3635a69fa1dd27dc4ac6e65097a5cadbe3a6fddc97315885658dab5c19476476859a313295757bf50e7b099b20f319ad9f94d773e96d7e77))))))))
(br 121
(br 149
(pk 0 0 0x0)
(br 130
(pk 0 0 0x0)
(br 118
(pk 0 0 0x0)
(br 159
(pk 0 0 0x0)
(br 104
(pk 0 0 0x0)
(br 155
(pk 0 0 0x0)
(br 119
(pk 6 32 0x1e9f3b24c6bf5dc1f17c84a20f0915bfe0b82db4beae6193357a733abcaa261ae6c9b2486c65143d)
(pk 9 34 0x389a2e13f4ef51f0b6c2ac92d092e851edf27f44cb35dcb6099452ea6dd06f47b51ccee1685f38a63a03df87d8998c5f6ead5fde6d2c3054b5dcb612530593c56434229d38e75fbf44d771ba9df14396d26d72a842d704c6ac4cdc37a50eeb25f95a5b24c9f701f9c5a7b2ae12ee161229451a38711646d8bdd6ae794d04bf0f459665adb8a7ca6fae9ec773ed1c535b0b69c94e7cd02716e50de95eece0284c24b12afb84a678b308eb34db43538ea7335c68a397403c52ebc6ce0d66ebca385a098cd707505b396d9afd2c4356ef198cd3db15b9f5429d1c2fc9756533e9ad77019cf46f72e89826fe29ea82624566a8d2943e1282cd2aee4a263a9cf08c20e773dd16d553a10a3218753a080c4dee5b0d6ab5cce55325b8e7aa8eb6155795bb54a5af51c1f8eb3b061ddf4e651ac8656bcc69737d1dbaa75317ca52af283d6a0b83ee5113986bf4a6e73e9641e8264519bc59bb97ed64f3fa9c84752cccf475b94634243b854c8aa2edd5ab6c56ba588f4e76a8687e6ac58ea894b6458d06a8838ba84c253413c955b6d56339d042cd56b8ae7f57))))))))
(br 130
(br 137
(br 157
(br 114
(br 111
(pk 8 24 0x277f934d86bb8230ccce1d0d8bf160bdcd1d8baa1d9107894fa1bbf375e23ebfc1ba316828bf22161986c860b389f52669bd8fa1bbd5d866a3530906cbd23e9ca6da22bb1a72a5219ee9a6784d6cac30d6d18eec17671a42fd417365bc1707893699d3a532fd80b06934797a6637be86e59ff34c14f66c8d996720c6cbad2f1d7725890919dcf2cbc6ff894a47b1f09379b2a374c977a78a492dcaa77a88f33519caf65d43cc1fe5261bf2a0b7265f162f99aa63c4ceff10d5a33a9c2e4ebe2bd3caee679752d24c18935f25368dc5)
(br 161
(pk 7 26 0xbbd1a97d86da2c3129e467433c57608c5f08f67c2bd5b80e6e6d6fbd9ceff348b43666effa9cfb65330d3b1701dbe4bdc9a788dca6c36dc999a129248f33d12a377abef4a2cff73bf2535db0db6660f39)
(br 113
(pk 8 21 0xcddd7885e63c3e70b49482aeccd99aa631e2e08cffb38676e86b679a2f93cdd6fc9f21b5dfe4df34e1d87508ca6442266888794aec22a6173cb915a3cb3ed8ce53ee85d9798f29accdfd11c4454e2911dd08ed86c0a346f2f8f292173740b85753aece520dd101839b43c7b7fccd816cf76530a42fa445118bec04a666859e5ccb3080f71a725036c21dc5f34a60abb18172d16f83c3e4cdb761aea2533)
(br 109
(pk 8 30 0x22f35e6c32476d39e76d1bf6d97feaebbf0278a4ce7293e8ad7edd6d90c07319b20af305b090df813fcfa5f2f2f8946de8b747dea0323ffe31e25a26e9d37fc56be895e605bc91ed10917ef99ae70473436702d1619cd8479e7073a3ede529bf7cf10879ac3933689a71cfff7b335240388b0775dd90e81d8d41643cbc5e0529198f0adbe1203796023c90cfababd80ee76f5380e2931b6c3603f5d80874dfa41b63c07a789501de67b09170d6b0d11bb20e0bb4e702ed4785613a27fd9a932d1ddfa2d4d23df179a8c92633da580ee919757023eb0203aeab325e7586fb1f7446996eb4d1cbcff0a7377c96157660ca463ca461be73fe17106f8e2533)
(pk 9 30 0x89be6fde9bcdf979bba66ed08a5aeb3e41424cd83b8be1a12da7fee9ec66f94250f7a9e52c2375323b75caf54372682ffc96ff8283ca4f2e637f3486dd7aa8dce2f94888eabd2f5e4bdba828bc491bb9a5696babe92c25179454a2f9e425937299b1a9488a8312fbd3076e738d92d0c14dd7d3ff0839efc4b9aba985a65b6a2337e8ca4cd10125acda5d92cdca0f3e9b9de32cad9726aeefb61b6bf225a71bda4a4ea6cf477453cb39b940612e4d0d6d34969ed776898f619f4cdaf4450c141ca729da6118636fb2ab705a95a7e39a19278478e5e3fba721b2933608c46ecffa985ff394e0efb65fbaf5689f43f37323998789d4bae125b68592cb4078761672ca4cd9bc97dd86c0fe5de866e93cb477546e4077d298dc6608c5c5385a4df1c14c0aeabd6f849bc44667ddb)))))
(br 109
(br 102
(pk 8 19 0x6f9f60e73644e7a517ea22b5399b1d856df79c5a781fbb07c9ce57a48b3db7f6ce71273e1925a2459ec8abf0703f760a75d381f7e987c81fdb34a48934a07c95a266619d71f376ec9e2e5618f6e3f7c0ebd923a9dd7b6452b36c57a266998562e2b478e49963da2a945a3cbecc6dbf30961bfcbf1be280aae937dec8a92736ff03fea6be64245569960b90f6da3b41e47fb62f90ce20727)
(br 111
(pk 8 24 0x69496cc3a8b348ea727317d174e45126c86a73af94fcda9db5bd16cbc2e595afb666bf8623e94d6d7914f17f8cf457b7daee693d90cf2a53fd7e7d1bccd18f649368969f8ce4ca7336a52ab579e4e6c189f95a3e9bdc83986da3ee76bf0775cbf8b1176d192488de790f961925af98f65e3cbd97525f15268b51b4fdf67df52592516f3450ba4df6d7c7963cad5dcfbb6459ec0e49a23db67d1231f264b71e1935fd30f63a6a03e95dce76f4ed4efb450cda2c74257ef51949953fbe4dfe60a494f)
(pk 9 25 0x104beebabf35be253c4bf7a6f8eeb3899a2f3011ef35d723c7e44ab9689cc613d9bc0efb4135364e6bf12f4b29183a8f01ffc354119b5f059cda2038b03b765fd39ca0aee493882ca4e6eb556279905e8ad88ac4f1ecd472e237cd3ae4b4ed419c4cdeba5e3761b944ac2ff9ec75b760e675fa623d242ed25167fed123bd9650a7e8f87d160ed067296560d69d7ed9b4515ff534f607f08941ccc5ccd3af2d0ed833e99febf089a83e2f82cebe119552b41abc83e29df815dde41f24beda2441d7b23bba92d0db49679dd05fd61e7beda7be77f83ae7d89d634ffadfe655b4ff68a9c9e492272aa6c41d75a2e0885e0b4fe4c965988b0f9595ae72ca0eb3ce77f99ed82f13e58f22f82ce2591160d05be5695baefa5da2c8b074ed86da33dd7669d69e9a76c323d23976e2f53d5fedf7389)))
(br 95
(pk 5 14 0x39b07758cb7584ebdb668455ff63bc134d2d84ff1384b7ebb84b6d6253)
(br 104
(br 174
(pk 8 19 0x1a60ddbc60d1d55e031b3ff0eadf9ac213b9bfa64b1edd6b9dfa1233f5b296f1b1f8201939ba61b99d5622c52d48ded238c2f29611bb446cdd84637a55e68cf48b511a8dd729dec6cdd99be31b38fb0875527ff449eaa7be7848d49cf588f726e56114dd98ce796282af61046bbf18ab926fd29e372a2d05bc732ae61dcbbdde6c03e5b649c5258aed2dcd89f1f1011bc7066474b1f09dcc146e58b094b459b03355cd16a299ab1050bb08dd055e198aff4cdb45764f25)
(pk 8 29 0x75962d274cc6ff807b63dddb0e5b24d122254582dd2eb73b6509f9b4b2e91db9c5f16a9b6cc688e9c5529d62bb197dc105af64bcd32688d1d98da2a77d84b868b8a1ca674e0a69bed7656249d623a68c1ca4f4ed152e92c5b75e417e87bdaf89b273e93ed3d262a8512f199298c2529764aa63288b4acdbe320c532f2ab4cb34d38d953a9491ac4dd493fe22699245aeb53a2d8f85f932ee29fa69a789f2cf88f2552966e5ea745920dd6c7d87ce3627888784a5510dd682246d8bdb75868a3da483af2c2e5db04fcd05589ed91da20f6d9e52ceb1782324f37be114d954cb4fccb96f8b94c09759064e22139922d4fdbe169292e2c27a509ffe78828abd64b33158dc55824b1d3647199e411c76dd9769e11db6f))
(pk 9 31 0x12c1e019dd4d16bacf304cd9b7f43bb9b7427af2c42f28addbe523ab442e336c33883e179fe037590c7b538490dd7b6789b75ee51b331ef30e90cf72c5f094c646e6e84e1b336d947715adc96de218bd91816ee512907019b79c6d7b5509d145663c36df79a1dbd5cf5e6e89ff466ec4561758c9663741dad3f27abd16c325186431291e1ee0aee281b822b97841dffe4e618b0d4363a87e0369f85df6d15b948ddfa55bd0ffc35e03957ac35f2720dd4a52d5e5885df65115adcb375905546ed1076d8c911554c03ff5550ece6d3f45a5ef998454ed307faa8389c96dde5395856204f4e5129e504a924062f94cab7512c9cab7a12c51ca5a254f0d4e652df12d780f273a8a72493d14d34b6fa19546c163212f58b12278e6904cdd1f0d80cb23a8b57810fda7ec1b75764e17864d1bde99e4bb4f1bc375e5d93d7e0f85e3a86cb32272ac5a25d8b94b7dd6b7288df9b)))))
(br 166
(br 109
(br 114
(pk 8 26 0x3fda5ce37ca271ed989c1f63d9a2b1b516568ec36cebf271bf1f4dcdf971250c2e1279cf2fb68ee9108fdff722cdb7e2b2b849f10aefda2fc82c2e08eec59831211eb8d96f22c91dcc8f02deca69a4e310e2b07bf08f4f5a2fbb023101116cd1784924a27501ce05bc0bf35bbce0bc2825b173aeaddf8ea48b2f80ddf83b743f03b7e4f1738be7b1bc9c14e6d7960e6d21b0bcf5a7f8910c237fda7e7d1ff222d29790893f7b4bae1b31e0dcbcd3899a0e0bc3a7ad12a7c90c0bd3f7792ca2ef970a6fd5a036441d4d14a8fc434e6b450ea5ccfb370f3d935cde03ff90ed2337b90fbe28aab8b02d9ad3f277397ea69ecde496489da4369712292fc5)
(br 122
(br 97
(pk 7 21 0x8757aea323f4c5ce666a5959cee22febcde8f22c761e4cab4325f0837fc7ddf3651c51d8cd7539bad9a8b220b720bbd8e52455d7505dfa6a40ae7158fc3375f22eb9f1d339e7cd3f4f8cc1f439587e4fbfefd33488327dfe1969190ee3c2292171b)
(pk 9 29 0x63c00f35ff726035e139124cb18f6418d715fdc9e8701cac5113df8562be9f829115f2ebb9e2f9af56893c63c5648d0f76cd0bcbafb7b93da21385e2d0472552ac6e43720bc4f7629c1bd50e5ddf8842c6dcdaf8a7fc297e228a7891fcedf0f113beb43f31e3c5cf539af70182cf89fcd046e732259f57557a91b82d3e4d739dfed94fcb89cfd3f1beed9abf258ff73838dc14fa0b35d44af43192be7f543fe478e7d72b65a1c6e2bb9023e75f92ebcffe9f9ceff14b9cacd20a7267bc27054f97c33ade4420cceebedf73cff1e79cd7c17afcd1762e16579c9b8163c93ea8e4e6064b77f58444f83368acff03b7dd6220a56b9cf203cb77b450ea44bbe774ec9497c87148b9901cad3ecccfc59d60468b040734d3a2f8bc6bf7922c41b013062e7fc1f66a7d482e0b9588bc4e780e3d8be4bc8735497e171ba7d7c08467cb4fc4b25fa7fe7ab5c146627fb18f73bfc51871245644aef93da235d8f13fc627c8df97c9e2a478bfc0f95f5f3ac449633458dfec3f218d717249aa118be6eda7e430fdcfead110c9fa3e3bef966991b))
(br 118
(pk 8 26 0x6d7c9106e1c4353f739ed4a517f4d2ce73475fbf2fdc782fe30371b5d5d70bc0673a49eb5e465c0b91725788b8845ccaf1239ea9648739964aa036ea0af954fd2e7928afc74c5ce7eb4458a256f8c7130117bf301babae44a5732cbeb5aa6a89e4d125aa1fa1c56dd38a585c86510bd7e20ccd2fc2918eadf07018a3cfaf0927525d9a6f1efd4a0471da58dd75225ffc712ea573be3b231b9246c2f23f24498220a897fbe490be2811b34921d56915eccdeb17508d9a7db4658cf54872484bac1f0523db42f21cad4a45d50895d050808f5565485d78c5cf603a76429743abc45eb1415e6f72c9254ae710efb799a0e916549211070d8470611427327)
(pk 9 28 0x6ca17cbd23cbfd7e2f8e747afdb49e659525b5ca56f02f6b95fcefbf711eaf378e33c6289dd79bc1c1791e847fb651963c9c27493666b9ea17b9c142f2cd684fee57c50d727a5039240b4224b1e44a22b8aca5be0477dc7b0108a8b9e28bfc22a4518ecdf7b3cefa8324199065e3878e511c60f90ce2bc0a76d3f097268cd9ae7051f2251b82127222b2b5d73d8ae12e7a5a4a2c6c4bb9ca2218b2203d7865bda27b091be09ce14afda3786cac1c6dec09cfee13fd684185e52eb778af3e37cfcebe0be2ebd14afef0537808de54a254d71e436daf88282f1289534436895e79ae3d3fb963795fafcf81b8b22c237fcafeb39e592f238e77f9093ce61659b4fd750f9ce5f39d2cc879528a255d486d10fce60fa766b848ae42025658385ead0e63fdafbeb5834ff3d7e6f17ebc64d7272bcaf962b7d2bcbe5f4964e2f9f66449e703e278b0523ffa933228072c56e7cdd5))))
(br 103
(br 114
(pk 8 28 0x7d21c2229fe5f678a2cff2ddf53fbe2fb1e458d37fdc1af343b4df8343e7f0dcb775d4ca22f83e9fe708869388fbb78c250d8f82b7c5d7074a071d5ba046120f82ab447e460bc0cdf7d08a8886f213ffc793e9b1f288d84e17a992469536f04e436b97cc1889a54cf3cf2c2701c4e79222d1e54c2bbfc27a919523c7c3c9151f06fa3e29bf8fb7c86f35d3b0d79939e4572ff78cf1c05aeacdd24363e647510191323ffc53647556ccc04b5c89425e8603b5da411b2377bec425f08b7b7c6e533c976a229f3835cbfe30bb937d245d81fb269377385c5f3db1f1e5ae27248dc5)
(pk 9 30 0x739fd0efd5352cded76ea2c864e139a62d6e21ffcde7fc2e7d1b90c5ab76bbadc8482236435f85c068b055e0d83fcf9980322e415fa4e0da4d157ed6e0e13e7dea7f3ec662d8b1ccb1caeb1472864f954663613c173e69ff15a4436c19f46eeb197e96523c922fadc231161a4efc9bd0e4335c0735c297fce45c575a5bc89f03f3811a53fc369787c8237fff2ce847eda2877ba59ff7cc189f3e6f7583ea22b8f58bb72ba9a497e50514f64f476479a77d80bf4242f56e365732057f1dbb7dd713f7e8382b917ab7efc165bf093cb7d9257218ea7b51044a2bf2bb9e16144aec1d789edec7c6f27bb27c492773c6e7d3f8d79627eeb7fd6e510bc2e1a398aaf15d4cbd2899b3e9857172491e8737954e788a558ea1d0590af93fa1dbe0a2f2b455fd4173a29bee4a6ffbac65486b911390fbc721b25))
(br 97
(br 120
(pk 8 25 0x4ec7ff7ccdf60fdb2948eeaad528c910cb48cffbd9bee7a433073650cba72cffbf4c1f2da7b4527d4fcd2e3c427728865f6c7d1ee4d7efc719fe21dcee4e9865fbefcb917d3bcd5f845de642b739fce2373e92f65515de0b7a454317a657e72439600ee59f5f925eef453db6fd87e25051f7ff19b96d7dc90c774761eb4ca84e86a6d73bc3c748cebe250b964a20fa589d7e38cff8b1be7108cb779e5d6e4a238d7e7f83e7d5234d78e3c73b2aa7e38ca32cbbd7cb37eaf41f5f847bcaf0dbe8e52c7e778832b8576f9fd15de717ea1ccd6b9a5f41f60c871592848666baead993d119c09febf5d8ae0eddb7)
(pk 8 28 0x17476446faf5292f2adf664d38f3db908bf425be657ac184ab1b19a44e253d7dce97393e43ec7d7e590ac665d7e4fe96669b65b91ff176f2fcee17b9ad74f9c79fe059119759bf7cdf3ff2d7afad5d5d63203e70e9b5c1c4f9a52f4ecbafb7e4f6da870b999cead3893cffaf831fcf3e14eb2b57507ff453193cbadf1eed54eb192b50ec19655e8ae6d499a1115c64e236dfb7041820c1d0c4335f7455253e9ce31f167f4386714860a37cb2597c1dc924486a62591bb1d3af2708aeb21e59f5cadcf2bd294be3ca919596571cd7f36398b02e6ca64b373af4ff13f36758833ad240e2f8e46cb25129949f4cc7f87c0f8440ce33e25ef))
(br 91
(pk 8 34 0x77bfe6f960bc28ee114939b594ff9992c2d9a77fd94dcf723bdae3922e8fa2b06a2375d57a3792435e59bc655477172c9ff654b2224782d7ef73795492372109193f4c58c5ee92cae1f817960b763a3eb1602532972a07095f8ea22428b3bf9b17572667371576c187e5952039543eb71ffe7456efe82c7bd1622422f82dca2828ee0f8cdee63d6ebb431c78d7515e8774303e960e4595c85fa495d85c3f0ef9ab71b0af5e6d31e149ae510bc0e75ff554287e736eabc368b9f3bc86fa0f14f8d8c8379abb0fccda2dd3885e6e9cf2ec3f039e54b9357e69ff9bc1b48e5ff795c076b82cb0effa3c90fd4091b24d77f38647715cb7bb57af9289e4ff03819ceabaa25)
(pk 9 32 0xb137453da0bb5c64f24ebf0ceedaa12522911e6386656d5d253163be374605ce9a51486efc738f8be396e94afc88b12ec8f3fefae336b9b6fb55bc1b219c6139937d97a79ba3649c53d517c52f64c8b10b294e30cb365137daa360314aa6fe378b9e67256d7cd0481748e78ccd8483b27e68ab7e5fb9062973469d9ff977160a0b84603072edce590382b9b1980c44178b8b1d52182318eff8232f5a031981dcd88939456617c91e224f9adfaf334cd13b1c720e2259be8c7041af931ca6eca557bd4de17cf5a66cd5ff8560e0f889c80beecf572ec8b4ba33d26ef8cc08be6e9906ebc57ac6fc44fe6fcd374c77d0460a5777cb0e41f60c17a186d7e7922a10b894e2c768869ef0b474de37894cd8e69e73befcd22edb0e439918fba1986ce2ce86b44c79e5ba45f3de9ba0bf621e6c8b4f0fc87af03e2cd0db42e1fabc65cd85e44d5cd18e05dafb0d9f2bd9ad5bb1bcb1fd3e9b35f895fad13e90efe4f31efb0d450733a3373b69f17f1298f65e7d6b88f8b63efd69f923b66f367435b4ad38a7ca612d1ef0bcf5430fcf2bf0b9c81d9afb5d9f5ba5737)))))
(br 175
(br 164
(br 97
(pk 9 28 0x22319113c80ca67377afd2edb15ce3c5f28f844221622753ff8c827bd77faac6ab348c537917c556da9ce3845a073517adb38bfe1b39a5c4e031aac65f9759b6573cbbc3e0fc336e32494456ef0d86bb65eb46ab61255ac50e2fc51a46ab6686ce3d7e2ff3613b4ed36c5f01b08ca1c366f4d50ce4ce17a6a0f3eb7c35ff9e5de44b20b03f3650e593ad55c2eb6e97a2c734c8a7cd917684ab5513de81cf28728fb9b1b14cf2861a95c1b72671622abb3be8a7f77b09f4d1188995613532f8701c3c67491fd30f193f9399aef6f82924d93383cac279a84e1ede2c5dfcdab41bef49ca3e2d63e037d690a9a2b9caea0b619729a530586dcdb1f764e621496d28bfe9714dbcce7251f17076154a6b4f2fc99ecbc67ff8cb7df61f80c2e139ab09fc435881e5703f35de39356221f642eef33b903cc3b72e78d7ced3697a6a4f3fa5d5478a4de31d56fca236d7c5bce6db4864f4b864d452ab77c17c24521c7c66d634d1c4b10ea9c9de77b)
(br 79
(br 168
(pk 7 16 0x396d2c4f886f9cdea684ff61d0ce56e5e720d7ac66a83b4864d4483120ccdf8fbda5fe9798d43c6319de40eda2f83c11aea78b48d4b1433747b7918dc9fda4483550383cde97df09c446a589ba0793990d749ec271a73162d51a89c276754fdcd841bfe51e703df41b2fd546b2e0d83923)
(pk 9 25 0x1beec9b520c71b185c6318c3327e1e4ec1897b7fd4ecb674e09d8ce412a1b1cfa8885e94037654403d941ab19f5bad51681dbcec958e472f89bca2aa357a8a46d53e9bc43c77cc831c65e399df89bc71c79be2f1397baaa7535b349f64df0716843bf7e0387a2843ea7a962605deb45aecbc4326a31e9a32f6353578e6419bf7ea72b368a6eb95467f97d8a65adf6fd20ca13c4685a24a985cf67d87875e64231b78dea5d22b97a22318786554d4976e31783709cea22a86d7bbe6d6e3e6c1b5881ab02e7326fdeb0ea8cf2a9ecd5e7eb1cbebf83e9569541f1985f1b289d90f0bf841ac082f7314d0c077d2f4cbac03f64a27d61534a6322ef88c73505e2a95a91d9c07fd69f6c7348dbf2f8885bc0faa05f9521bac1e7d7c4d391d14cee4298df363b34ea519f9c35eb7e39218d5ecfc844692859e2d1a81d26a73d43c2d4bcf51d29748c897b4a2a94cc8baa0cd9e8ade1259e3576575ce863c257ede633d4a6f7f3b37e4ed9))
(br 109
(pk 9 29 0x1c8b8d58465be1b17cfa05ff3def881b2b77c4e173ebe269ce9be2f9cfbc1b4f48e5fbd8c7d887ddb1ec4e602f27d07d831ec0c7bd89a26cab58e34e025687e7b55016f62b5e445d7e6c0a272f9cf2186c3df362b177e042fff4c56ed9b10dbf0244d8f78addf7224703b4ab351a44ec8cdb71e439594417010fc0e0e7ee0748e0eef8d4a2a72aab6fffe618d275a793c597b7ffe6793cbf1b48efc9ffeb891cd4eb7b138be0f933ce193eb08bed1d53af9d1763bad779718cbacfac27ab3b7e6045f32fa687e7333a140e24bf2e46ff89d73e8c84ead758bfb13aefcaff7c56bae27688bef8ea9aa5ffe79c0df6464c717c1b0ae7302a682f7e73edaa873119cc39f5fa3e793f32ac36e7148ccbe9a2f9b77fcd984178bb55be513f25f09d0cd443388c9f5d6ef1c88b6d11f367e4be3aff9d500fd9bfbde3872ce86c9caad53afd663b0b9d4d3e2c08f24335fc09b415be6ff646abf139879d15ec23)
(br 103
(pk 8 24 0x5d7fee5ba0f85fef299f43cef9906ef41062e0b9f972dd28bd31e41f841b6c54d0467b5eed8444e4ab17336326a0d808db10d82efcfa7b61166c0e722b7e231f1b530d45ca263fde4f1cff878cb0b74efdf4310d75011aae357650e55a9a0d0f25583d15f6ec841bdb9d9d02f7ff221ab40bca286a60a287ffd882fdd41f5510cb4fb083dd3f2430b83fde14f1f6f816faea7e655975e7255846337f5a36774fa6eff8e0cf9ef4366ea569f41f21f3e99b8c5ed8b2f77a2b757a9060d36dd92f1db261e5e2d298cc44af6426c3812a1190e1b4266c895032f4a6dd32f7b61b3ba2764f7f636de4a7f1c33041eda41891c48ed93d9f5a4877efd8e19b02bd97e875681ea631f5c08c6c2d1aa68a62e60ef58e31dbe60c29bc2686ce5deeb1683be257)
(pk 8 25 0x1ff6aee807e02aab3079b76d1708caf5950ad08f54e61f9aaf66195fac58b0857d55330b0c48f7e22361546c557e2533fef4ca21fbbcdadbfc9ff4bc366f45657adc8732c464f615c2bf78dff9722faeabd6af5afca66a8584567cd9de1060f8cdff17c359794c1619397fdb138bb20b113caaaf43f15d836d81836fac89cb09661bff8107d6118aaa6589751f8b81b3bd4d8575eb08339b2f162e46432de0bc23079ba6fdb0ba1d0c6dea80ddeff9bfcd90ce5f4079bcb36d38f6d85ed3ba51199bbaa2a8467f29b1c55353360785a4e55c9cd7e27ee6cfe030b9f514b3155bc533eb9ccc729e3ede962738fbba2f1a8cb540bdf1c657a17b636f74c72237227a4828cc64de59911f4c7d0d7e17b54956459b27)))))
(br 155
(br 149
(pk 5 18 0x3ffaabfbb0fce58f9d6b7c1e0a338396cf57b5e94c07d0b2f0b96c78bd8281e09f4d2c7)
(br 114
(pk 7 21 0x12d2338a5112489a76c1e3db9892a47b55528c7be49850ccd4973388b2f13f38f63a6f9169a290f07092ce03a4759926676fa945a0f398d5a40e1d08c4973ea803b42ce0259db8f2f395ece40e59b541fa57a532b)
(pk 9 29 0x6918f83c2d724e21c118c1e73226c9a79c15d6c269551583976b65db09989f4a03f367d6d9241b7b29a17e6bf24918ffe3d8462f98fa9817768224a920a4186c0e6955154acbb3313c568bdf0aa93d666a0f36e4a6df84e64738472fa844f218eed8be731b2a7dd98c56525b2ecdb47892ed5aeb9f60af37b13e94cd18d3d5473511085c6514f6f88be633994a1f9b0e998d4aeb944e2174f5d94954878b2624723dcaa5330abb6bb4939b78ce998dca5b7e564247db13fd4274972955ce4427edef89e7b7290d8464a444df3d857d7420a6f92fe7086ee2c4f5df589e1d2ac98bfbbaf13c9c42df334500ed0a48d9bed2d10ba95ce736ca5fa94a5ce8aa2e51383b39be322f85d4d36471948cc65e563344693615e90c3a849d76427f196c412b7b157aca2364f7cebf0e3dcb0948c8d8876c03c18a7d2cc256219c1dce556da29620f17ad27249a85293c74baae8f6927bc5158e418ac1db112381ce41efb394da7e331d76967447a7bcdf95f8262cf6ce21483198ba1b17c8f5e94c64f12b69f83d8fe885e55d5)))
(br 161
(br 174
(pk 8 22 0xd44e862907f5d7a33f360def2c4367799c882d5f84b78cc1e778d0db1cfc8cf1224691cf1a88675d2b2f4cd1e548cfafaa538cfa7ec5fb7c38e50f10eed26096f1232c467e6cc6422b6ab6422510788576de28b6466c5a34fff7b948eef2c4aad4e5160c442ee53e3d707abc4e6cb934c61abd73036ce75fbd2e515eafc1fd621e5d76c315bacce1aac0ec91cb12f5d77deae119c4e349381d99c85ca1b43392c4a2735fc1)
(br 179
(pk 8 25 0x3afbdb6f573aec1e63b90bc1f0a6e49c17c597541434267a43444930317df6ceb92133cde3b7b06394357948df761b288cbaf345dc1c231f44cd2eb86fc0bf34d482119deb3309d23d53ac2ff7b6c6aba89da449d76924d2470493a479ea1bd22d61bd884258c5267a9a63212b4b6c3bf1ead131bad24711ecf24b7866fcb2f16b71b44e992f44abb2d248ff66921379a62569c6784ff647c59b8d7ec3169d3249bc44363325ea745a2579c33dc4926b4851648f9d67)
(pk 8 26 0x241ebf1a9cdde5317c0be525c6ca4478f7ff67319756925d0c48d9d09398e6e4365115b6cbfe703fbc12ce6317e9c47a48c7f65702531c8bccd6f275ebac2fb9b8237f79dea427d886769cd5f948cbbd0c739d1918b94ca443e5bb0c890d97667092b345d65282f188f671beed4e129221bacce790945b3abd77ed82f3786f2f94c163782dc93aedca671bc177e0961a93653ad0bf48f203219ed2ee5db36cac2b138d85ac7db65273dec7421cb3aa9f8eabd30dd683e744076667795904119670e249bc67747aed2db67120dfd097e1e35739110884ceceabc5a7309bb07b9cb8c646a6c96dd67283843c505e32ea16747d393046a74594d7ec259b62e77c425620e20dbc89c79cd672991e3aad7a85f67fd5)))
(br 162
(pk 9 29 0xdaf617369390cdbe6c53d93f3e33ff7621369d379bb2f18cd1edd670f7b693df08526f1ed8233b18e6da2f6bd5b1b7b5e6ec98df9698e9968f6e536e4d3c36d1e9368bd94cba38cc69d08f67a51718f3b6243a87b1252d95bfb5266dce8ccd4522f86cba27e823375926e4a61233a110ce307e680975ed39353c48ec6ffb38e316b987b0913f6f69a65b168479a8486e94139abf20b0d9ce6824ea6d8d4cca638f9cda33edd38d139065d3bd4cf648ecd6fed411c6a7096f3fe3e3b5beffb6d3dd901db79ff4301dfe504eca99b5a6279a81e6635ab637d386af4887fdef6c4576e7398d31060fb06633a6ec9bdb211e27a52d8e318ce41b7b6d767b3ea5dfc68852a3c7f3dfc73794167e64cfa4e1b096f9e5b6d536ee88f096702ecdf78cd3bc45f907a999b45b6ca9be25839719ea529855a5cc088b6c71e5e19e8f36b3612101398e305b6c13e32467c4e5f9689bef612118a67f1ed754e07f9cf1e0db608db21ca9654d314e89b266cbac199dca3ded9811137a101469a9dfd76a693a636f90b78491ec19cffec7)
(br 167
(br 114
(pk 8 24 0xbf34531cb7503e6955f1cb317c9ca2df3781e0bdb252479b5bd16cbdbe697bdd308a73448dc64efe60ce55e84efec184945be7d329cd3337c6c33de6f77c7dd6f9bc0e79ab4cd7107c66bd0d9fc6baadb69e57b270dbc6c7c2a93df9757e9888a464836558303c1ccd516d87ab3c341efc88e6b064831a7e3e185e076d8f92fdf4c07f376203ee9a4bd7b2aef97a39f7a12fc9cb2a2f939ffbab0c1062f3483995d883ccddd6f97144db4e3507cffe13ad0180ef266cbf124b8d9b622aa01b786a6c97c1bfc6f523c179a2fbdc66a59c22cbf2e520f2985e03ef9ecaa7f6def)
(pk 9 35 0xa40f32246e6f6883e3ef14c9cef33539e4719f113dd329d8ca4d3d25dbbebc291545a75a2e9adf05bf3ae9452eadd4bfdbda3537c1609e709a5bec328aec64a471b6d53f1a8ccb6bf2207ad6c8df556f4b853a52eba83c243655597a2dca156fcaeaf719df984e320f366fb4dd8e64e03bd537cd4de4f0709e09bf60c4ea5114ebae3ddd4f207635578e31d767b7de67907c4497abd86a9ff8c31d2aab13c24b461bbcf3f144a92f1118de69fa44f9711eb652b7c8f6f679e52ea68559e2ef0d8293adb1937b2f1c6d98158d8623d86a6e904633cdebc737d5a3cc134fe424b6bf74ccbda46af38b09cb34b9b47e7e9bacf4daaef331e44e0b29728e327427d21812884fc6ec6ff184fb63e3a79b1c55a221b3f24782ea83367b906612b58c411fc463d968cf22347c4a8cfbf4599a33cd4e67fce9d345a6311f119bead0e308c67895f92fee8211fe6dc678dd467bda2d3c1b3d91ec2568be6912aa78d4a1b5b1d11e33f69ecdf4e0906decdfa57c41dd98899e5b3192f3a6c19bdb2528f1a7b4e5e69fc8cd8633efc720ca4677b7976ef9708938d3d775a7e6eaf737d541d9cef7f))
(pk 9 29 0x17c0f31dcaa778c755795c64bb0bf08c7226d29b973605edee8e77183e03f947bdaaf190927165b62707abdca29c2351096253615db91907d0cdd14afce622da5d579bb4ac20fbb1584e71336c2e413b9e6cfd309cc8d4dddb2883e2e02ffe9e2ecab7e4252e927b9b1a9444e0e6936b1de35f9ca32a69a1722134f3f6534e023c4e576a571e4e2f84ee613910743c1b24e222f09073d4e6bb23ebcd285f929964e776956431d424e21711ed6bc62f82c44c7523745c69a70f446bf5507c8ae64179cce5f5110798f84366e8578b375a653af5adc656138860e6a51cd7794d0cd0793e93f9a51e7b2972079cdd8c8f1e6f294e36c2511fd20c23b6ef17a66c14437fea1f24837c7108b4d233f4ce3d9d6e848e307bc6934782e4339db07453f6576ebb974911a427719fc9060ff888742bf5eb4bb51145861242a524183b1ca691e127b27aecd472d34ab9b2c7c450ef50583cfe1d09a68f96c52240f5d85ef65796a9c3665fe31908ed8d20ef5169ec48de36d9a80fde5797))))))
(br 181
(br 109
(br 111
(pk 7 26 0x13ea752aee322fb361bebefc16c197e9e6be59ed175291a7c9304ef36d3a3c6bbffd7e71ced7413070e47925b5a2eb95a1197f979df162fddea0cef3331fce24ef0db958e68925f4494324aa139dff648cccf169bc8f4584aeea70bcfa4f18f1df7023933d8d707)
(br 155
(pk 7 22 0x1276f7f9c8bc8f2fd325c236c4863312fbe11496c58e24acc6395845f4cbf1f97f757283e3706693d61afb5dd67be74b8481c6ad131e7c43edb7cf8b1c86e57d39cb2a4c8575038cf547daf)
(br 95
(pk 5 17 0xc1e0f4856ba2521b555eeb3993c6db5f9b3ae49a38cc8333d24e447c11aef639f71e695f1)
(br 177
(pk 5 19 0x55eb538d512abaf3897cb84afd8642077db450e112babc9e8b)
(br 168
(pk 7 28 0x1b42f1ca6b9a83fe6dbe0be83413bc35821ae75e49f17c0f7a5e167df0e4ed3fe61a8920b9e7689afa5e6317d92478791e38cdbadef7ff9c5ff39d36759247bedf1a0dc9ad11b90dd6124f90c36ebdf3e98942f3949ab493391ac58bfda87413c8be68f96612e4d4ecdf56a4cd75506d4192fbb20b95086b2e07)
(pk 9 34 0xd50abb5161b8752e822f8caec4aef7cbd53e6d1b154ac9207584e7bdec1bf88a41e3d79cb062f8c8ac3f5d436552ca53cbec4fc86de234f7f5c67b7f3b0c53bbd8e6a56b543c73d31592f3ad4f98157b06291a83410fdb79cbbb6924352f86ad2e99bd7ec187e43c8e75eea557d99a4c2fe9d3b2097c64826a0ded9edf16aa7d83e706e55b0cbfd8bed97b5c75dae85a277824d716b06cbc9795abf9757b25b15d95c104adaef54591e976a025fad9cbb25d64abcf6bb98ec2527389688cd2635cae43ef1ef942b42c3870deaf0db559d79726a9445a4183af601ddda4f17659d61ef31dca39faf3e423dd38cc3f32f4b8cb446617ccf19f7b3ad70912b6b0c87be4390ebb95b6839040f832df2e569665942f1aedfa7458c7bb8d7c18de77efd7f3b4443b5d12a33218dde65de2d75689befd86420706ce6d979a3ed75dd76c1b0caa1faea2918aa2f75de637c5958e70fed01f551bb2a3552a4ca4dedf0bda2c3459ced7f68ab2e422b9cc0f3e34bbd4f1d8eaec98d773f2d93fec71b3f12d9a5bd8693213f25768a49106def9543bb32cc662fc8cf93e8b594d56b9af8d9a7fcd9aadb79308f3b6e539417af7f3a255f61bcbb458607eb))))))
(br 103
(br 114
(pk 8 24 0x2524d26e8f1b7e125168de97ab32f516118a3772f420cb31781c5eb5cae04afe9c6608c57f70568dbd433e88bbd1ae8607df1aebd63ca70903af028955341e493e8cc8b2b849bddf930d7bd6f056f3926f53e4118cdbec18ae63dff65e7d3907a1f6c3319b09bd2f41eaaf8b0608cfa1995d97dd48702f6c6663c35ff2c1b95259224d28349284bf1d069b77f97893f130b9d4e7d365e7d7bef97efc8dd756494cfa65739e2cbf07124d761bcc6ed16f225e888b5831af97a2c53e77f3ae2f9aed98332f9ae6a3ff64a629e90ccfe532709d6615d7e1e7d37db6bbb4fc2492d14fa2cfa42ecbc9ce0f14dfdb67d0db0bd92ad0c8745838d75fb453e0f34db61d33c368b038def)
(pk 9 33 0xd94c5a555ea9ba27886e5be76b94897e129f6d927b378431543651611b9f4e70f29916b8862f336553eb62ba8dc11a9427bd36cc94dae523d3c2c78491e6f34bd863dae667bb6e9efc0834ff39a68b0917d046e7d4f14c4f96db77e13b93c46b62ce85349d127d77c2826f18f7b2ee0e4f17e4ed18701ccd92843310cff58d89d6833ec7b2af89c89f497fd2f323839ce493d9bca5fa07bb8493f7c4f89daefe7e51682ffb62e7e513e276b92f0453eabce436f9a68b72b6fbcbfaf15cebaf43afde75ff4a21796687e761980b1eba8ea08c2263db10d248ebb66966dee3be7dfceb990880d8098f4f95c3cab50cdb6f90ccd94c2307085f3caf406c2c190ccdffdae1119bfe7921a9afd2915dbe63c1c6bed70bca2497fd4d33cb37bb49cfb6c3275f6479afefb44d32184a2cff4e4f8a63486876d91e6f34524d3458cc9f7f1aec78c938cfaf1fc0fca7397f3e9e6a093dbb2351901b25843afd5dc84d1e55f97e0eaf139fcde4f73dd8e40f5525))
(br 97
(br 149
(pk 7 28 0x21d3e32fb5d4f243296172997ac5830fcef0d75691db30dec25b4df093d8ad86291b4fd754921c6d7a61a2c24f6075de9c4950d77cba8bdb4f83e2d65e120763c24f7b6da621be9fa7d31e43f7b91ca1cd721cd5837f01fad76af)
(br 164
(pk 8 24 0x7397a11e755308887ca833b844dcc19fa6ac798f819fa4ecf60f13c79f5eaab0f7c221b87023b65fcf9a83e2ad3ab422035e94f41836c787ec79241f60c066f0fd9d7aa1dcfb6c3273fe29ccd3b283da5ebad7ab0d0ecbc9d0c36d4b7f3ed3f674b32b4b26f5f239c9cde3721bf4c791327384edb438b436777d6b0f78c7a9df42c938bedb63e0f9f585fc9daf45678a3b39c4e78b2f15cf909ec6e7f3e9553c0ff58ebe8fb936c220953536f064f1563b0d6f4cab92fd0c6eeb619f48ec86773ef69cebd2987e2a9dcc793dd6c7c3e1127a9c3f7393886f61113b0bfac4ef4f9286dbc90df6da7789cef3effb0cfa8700ce4871d8273bac41a7e97f3b2f046fb7269a3efc87e431be567613bbc3e6fa99ecc7c1b2709fbd9dbd15bd61ce443a7b3ea1efdd6c79a5ff9b)
(pk 8 29 0xf6bb92adea34ca5750f977bacd1f3d9fc23f9618df6b08ff7739c849c37778e8537777a4c560e0386d8f9f01d62af09c95766d8aa32e53e28b72ef837b637e743bb25d2131e7e98f37a2cad2b3f4df766d655627398faf29de42b7d1bc745d79dff43bbcf27d53bb25d7b3f89e0e257239ce71a69ead07ca0c9c49fcb0ce72b01f7cc7b08757b3e6f439a8c79e9b2f61a1cb10d938d41d263aad3b0e8cda44bf69e2df758cb6c271aaf4f26f495794ee4f625096143)))
(br 111
(pk 0 0 0x0)
(br 183
(pk 6 30 0x432c5ae35c5e5698134da4b6253fa257bd5e3fe5efd3d91ec184847f78d7280f3b96d92699ec0e0b3f848d8d731dc8862b8eec191e632972b09a98f3d79cef4f0fd767d)
(br 73
(pk 6 21 0x27ca7b35393c2f11eb9c9843c73b10cf28aab1eb3579b156ecd314d7e120f2c5ca432907dff3506d79fa57035a66f29046ffaee4bc1f73658aecaa2b0739d8e7d)
(br 85
(pk 8 30 0xd30253f17bf4fe6f248482da6330ebd4c78ae42bb9ae35c9ea757f38fe65d6e6c5379d772d909bc771ae69aee8b2ca6130ed3cf3f5d0ec739fd8e6bb44ab9a69f43b221ccd70795a792cb955e435dc5fb139cc707cf235d61819f499660fa79ce7ab9f68f2af9fe6c07cf849fc57613e98ad63839b4d30bdd642c2fbfdef13e79ef697fc86337eabdd6e47d893ea61e734fbd8310de224ecda24f579cb0dd6fd1b01f7f250d2638bd84b29ea867919888aefb0aefe199dfbc3f588c75fb9b7d1de661dda61e7bd3fce77990fce7ff833639e2cbdb34907e4a21927ac9f4f5793e4ff7b4fc920f0fcb12cc4a321b2781c064319a1d8ee3f93c3ed17ded0d79ffd07707c2f6b9249e79421e7ad5ec7ea8c7bb)
(pk 8 36 0x27bfe72fc920ce4194f78c9842365e5323c24f64bd54c26cc527206aad238c55788419de661c61e019960cffce6d8b619ff6d9eca6ecb4497ddc01f3fb8e7955e149c8445fcefd9f0d772c7890663db12b597a9586d3f3f82325e23c6ce94fa3b60f9c1f094927ef436459fc11beda2cbd775f94d8642f731fcd9ea861f8e52c55edb43b0d8c9660fbf4d7dac32b5eebb98f07e17bbd4c6b8464f9dc9ebd6c4ff83e84ef31ed8b2497bfe127b2785e87aa1ae66e557b9b279fc360e1aa86d77d3cce6ec6b929fa57))))))))
(br 109
(pk 9 34 0x3cc0ea0c5aed7e9e8719b081cd245945cc9e4786cde16d45de330da909cbe36abda4a7bcc8d54f9abb6fcf68b0d83f843cd783bd7b613bc4db55e7354abbe21db4a3dff921dab9d3c6f10fd9a27355b3e799d0e9e2c39f0be373339e658361e739fa4dbd7075ec79b0f9c79ef3da2db319b62933c487b65d68917be6ffb9242e6a249760f7713e39e11d34ecde5f3cf39815dd832168bdd8e2485f33415fa2d0e352b8a5af0d7098db6253c4cec3b45867b0b975e678d3c8719c5b49b63619fbaeedf4990d380fa4aec2f6f95a790cf9cfa3ec39c40e4f2b0eb4ba63b7d775db1ea5198d5a4b67b759bd4eda0715cd5effb0ff9398d8f0d920c4a7889f0e21bd85eeb296177bf2d2c331c66da557f8fbbb4b9bd97bd516422103c382e3dfbb63c4256db2ec5e7119a67aa23c6a1990c6a2fa2c91dea5dfc9bdee37c39f9535ee7131b4b3486c79def2bb5781c9cef1394e66d53c9e28b37f3875daa0e51331bbd4bf378ddeb767914fc703ec09162f06e0f2e7134f7a9c79db3f28b6919f38f25f11e179cd4e45b7938fce95f924a2c93d90aa46a71b63c5)
(pk 9 32 0x47bfccd6e790bd9a0f0d8d58669bccfa00f04cdfdcef731e1a329f1fe8baa78892ef6a95c3286dd31c5df5f0d2786c83874d7c6fb79dee1fe2d373c464a53ff0866d35dc9e1a91c37c327d861a4a03bc8accd0dcc61b33c3da258b0df679f53d46686279a684074fc101d14c7bb0cf7c039bb5456825722908c72bc3c5886eb124aedd4f98fb631e490d7390d149e07211b9f57663b75ab750930466c1bd38bcdeed14385e7f830ccc067f75c1bd3fda20e4f778698eaa4fb9c9c535262be7dffe70d3a242362dd72abacefbbbec1cf10bb8b1a5710d380fbe7b057199ab0bfcaf1aaed3c1995d244a1a837844f146927db27c49bb0d1293dce8b9d06b4bdd860d17cf6bb8d62c35a722e29869203b1e3f274e768bce3ddd8d303a2af4fb7e73dd4cd03df4cad3bff237cfbed770b93e0e03a4722bfc7f7a617cdebf34cff3fb9e0f0da7c86cd5d583747c9c2b4ff7d68be437d85c937b867ddd83e5dfbe7e4ff2fef5bfee0d7bc0ebab7fcc079bbed770e7d0921ebd2b99503b1e66c797))))))
(br 157
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 113
(pk 0 0 0x0)
(br 117
(pk 0 0 0x0)
(br 135
(br 149
(br 166
(pk 8 39 0xd71a4f17987efb64908ee8a03ed2986d860a11bb5bf379d0583552b74d9cda1881798dd160b758ea0f8c93635171eea565ba1aa7d9cfbfd39b3dc54a7de74cf14b05058254b315adce6d0dd64436d9b34115bf37767360dddcb845c42245e6f9e39b118b176ca0abbd640ee2aeb054bd78dc64369b117de7506df4e79e9b017c70eb650fd9a37dd1a2bf7bddcf917fa057b9a86a57ddb39689f267336322b0929aebde1f9e5860afd45d593eeb20faa59cd9add339646a15db0ef960b9d5d8a7dccec70caecd7631f0d3efbf74536dde9f0d87e8b67425bacd338cc10bb5679694b7b0f1379dd53f2ca713eb66f8a94e04e9b343f4b8fe9fbb36b3b56dd3bc3f0a9454d05a7d76716394af73d9bc6c054efdfcd9e4155db653994e09042eef8a45c349)
(pk 9 35 0x3dc546e1761529ca7cced9b7de6da871581d5e1b0542888c836d71dc82376d3ea1d3e676fa4c154a7f0382c7720b5eec051b408e5155d9f53edaa54599cfe2b0ba93081e0ac31dc458e74db36f948cabd360524fe9efb6204fecea7ca2d9a1cb33d8adff19056fa2889772eaf293509b4f8898eaf6eb4a9db4de12f3450a82ef6db3a7b03aeefc186f78a6f6befc974e269b6a95162b0482924dbf5083fee5fa0f49124db6d14d7d5917ec05c53b6788dd0aea6dd386cbf7b94d752cda5bc65fb152e1ea0f14ee3ab254ad5936da7f4f8af9b0a45ad2a707889b6b21b2ccb6ba8821f723a9df7a77a1aef9b4b88f3be9d865b5d4d6af486f71bc23b32d1506d8e0db5c63afd756d98e7c7bcfd281f12688c65d0543af59bcd814e6fdcd93c9cdff61446cddb14b6e9cef32bb31cef296d8d9cdbde5cd74fa941c07d75ef2feecd72b06c5ac18bea76da5c2b162ee0b386bf77168af602ccf3e9b149a86f29d9516966ba8c9cdf79cca6a4365935e28d46f976f96c24592907109592ee4f6a5338ea4da7c5c9fdd3fcb))
(br 153
(pk 8 40 0x89af7a661b3c9f50ed10ab76ebed161063a8450cb30793b9429dae790a8237da4c849c9f499920ae84f72938787e033706e361f80d7528bcfbc43af27cf753b5ddfb6eb6f9fdfa0cc3f6d83760ae1291ae0ad3c56681be2c127fbb92088717ab308375ea8ca65d5d4a5ee9b9f3fa2bec0e6a1b5b73ecd0aa7b7d1516452ea1ca464e653365f12d875ee0772fcbeddfcd9f95e9fd16cd455794f385335674b35d5eee6ce5b626c55f6811029224869156dbcd148119bf3467f0fd4b2a5122f9d85ca72051b336f4fad589d26739ae537e466ef2057a7f2493e7dbea71de732893c06796470461f8cca6eb138aaf41fb72ccbac7)
(br 173
(br 82
(pk 6 20 0x929215ae73a7c46c8ca411815ec56c20573d39e626798d8276e5293cf7165d1bfcff6ce6d94a17bb9b)
(pk 9 33 0x12d4fce33f7d16ec95e56bd5d4f625799e2332943a07a31ee7c0389874f6d6916fcc39169e52c9917b44b67b5ca342094084496da5eb5cf31b6789db3395b9b44c61d3a051631e8c254f49078b1c2226668b5383db34b35a0f85c6ee76ba1c20cf6518924b1f05f9763826bcad4b6e85cfa0f39d4613d6363defb6c6bbe20f046370a85cd5853e165b34ecc6156d233193ea5c6e0fdf5391692f75185c56a4148552749ae6f6fa1d4e9f2e946241597b43a65a6c944de122719a7dee876ccf66ba4d4e0e2906d25ce6ba04d2f8edc6a7498cd3b4f84a8db41e073906d0253047ab25a791651a918e129237612c9ee812b4653ed589c941b35396a92e9e2128b43a7d2e4f13fb9ae87bc330db7dcaaf6daf4646ac35db56274bb2f093c5266b894b2874b054d73c4a546bb2ca9da4b340d89e120449377dc5081675184c9e4831d53b7d83e789268a79c339293e4d7a0a495831135a6349b3fc433928a8a5641735a6e5324e2c8ae75d4385008a97fd4e5b13eb39decd6a4d0e4f0b4dceb49ef3ae8cdb2e2120428815366adf9b))
(pk 8 53 0x2ec24deb5d7e0749b6d4e198a8d714a12759d4980e1bc27b0a357f9435b82a2e0f684d9381483278234995ad2ff94ce6dc6e7b9429ea4471fc8c86d2e5959a3312a9e092e92ef0aaeab71d57e595ef3614e2e1b255d9b83fe705cd4224e1085fb0ddcebb0dbec66936ac6aa7051221d184a39b0ae715408e5dfbf143dd09e54e0f65eeb7a93d9d4ed0e69965139499a6f32e8664a7b83874d72048bcea5228d936fd3c7bc09efb7177ec8bbe0ac76d4588a7b908dff75d7e466ce81181f9b0d8d548bae76894ca2a31a8cc257aa77eb09b8ba9e454ef791564810eb69eee70d848d4defd4b93d767d13f99ae0b52a2c9b49924144d3edd))))
(pk 0 0 0x0)))))))
(br 157
(br 149
(pk 0 0 0x0)
(br 119
(pk 0 0 0x0)
(br 118
(br 159
(pk 0 0 0x0)
(br 95
(pk 0 0 0x0)
(br 156
(pk 0 0 0x0)
(br 137
(br 129
(br 113
(pk 8 26 0x18c69bdffc5af1a95f9dacbc3dffc29366d0d42fb37cded66f871a9d98ffef8692408d9b3514a9297d125e8c970719ccd9ad85e3528d4338bbdcb011916fb02359ce9617ffb454664cfcdf6b9312c1a972ff9d2728cda5db5a3f9198d6ce93611b52d9b05724bd192e11aee7fc1c67ac0a49394e5d92eb0c84d934f3f4b26c97a4cfd84668c0fbf7ac17fb5dc347b0de889d4c7293b3f320df6df5a92f0bac66f40a2d4b6898f249ffeb0ea95a42e5d7da7869a7b9c56cb4b85e4bf582ece4b85ca42d9f89)
(br 111
(pk 8 27 0x2bc66ea599043c82248f7f4dd1f3c4af0883eea43973892e12ce31e0dbafe82ccb827b3c41e046e2c08d1f791c4bafea0fc71e21e9cbcb338bc9725c10fc6fba8eb4d411b2597889e7fe19d832c353b0465d5a64b720cb333d1679bd5dc6ccdf75d7c3ad6477565e491a85e37a5cb863e2de4494b84639e5850b2e5478d4ffca2d3b10ccdce75a72fc424a6f55beb5aeab63d6b5f4f5af8eb510ce56797747c3d343524f5ab32d55a1a8d824cbf4baed8a23c66712f4e5416f053020b4f6dfb)
(br 109
(pk 8 23 0x23b45d5362365e84f18ea4c356b2bcb413a4120e35bb4d3872db17d98614db2549711e25ff1a88992de4bcffc951d23792ca4b92f17d497cfd062c22828a64c5a59998671ce8e2eb1e44b452e091cb8ce2cfb82ceef81f1995a0bc10bc6a71d3f03ed26f6f89345d178a6fc134e89c40bcb63d164bc9b04bd56a74d16858607c2b092aeeefb0ce8cf2a6054b3d92cf7a49e072bc4941c586bff30cdc7bea4d27fded1e08c145bfe638cd2e1aa922ca66c8d6bc829745f2986f1896fe7)
(br 97
(pk 8 26 0x79cec0e975b2c96e26f01f6faf38f63e3026471720c59c4a8dffb6affbe392dfaf8ee40f25bf5ce7e279cb08d4330febe1a69e3235e7ec345af7ec698b1966f07bf5ff5e8e73f568c97fdb363e0bfa44720afca2c165d7dbf5e44f4b24bec23fa36391ca2d6e2e0f3cf5803fce2e89534ed4bd7163e56a4df1c45d607c6ce77936e7fa7e2ca0cbf4279359d26ab5eb1e0fb2f38ad5af9e9badb5a7e48e8b619f66669a5ef87ea1845e7fe7288a912dbcd90f123aee0b23dcb8303e23e333f4d9833d43f48dfa36cd2c259f83ebca3b597)
(pk 9 30 0x1483ef8eab3d9bd26492f1c48cfc9167e33f4bf9c9e6b3f79e3c8d320c0b9790bec224f0cdeda611869bd9acc9be238621ad658a33993dcf291966df62e3d9ad46e7279b88492d1291ae58cc21b4dbe6b46f96641becf24bec92e2bd83415367e4a41c03999ac9193c333d8c8e63b16f38a42ffe0eaf8b581c0752296987433ce35af625e663793ca54448e689f96b6a02978693c077b2766ecbc63bf3f5a689ebf96b4a31b1ad1706b4cdfe71a6fa63d9ad653f2f52ca66118a42c3586add0c7b93011a1ffce7c351927a422ff8d8a3ca59986f568f586eeb148df927b1f79613449ed259da8de8f1cf86fc8be9f807190f39c56b0f7c7b0f226ccd60fc7cfb3c7159fb2a6993cd64db786e32c1f28de6c4ca3cd21d24f1fc911eb5170883cc7cce19f26198714ad0681b44af7fc1d2c63e934c071d059a7e6fe0c860b2ca076b075ec17b566e2caf2f02eb8935a7f6e1bd405fa936134c737e89f80cad61289a3edf05e5f8cd2527333616519ced4cfd26365d6f6af190d7fd8678f48789)))))
(br 114
(br 111
(pk 7 22 0xdd4575dd951b1f25b77fe33115e8662f6eb2c7a647c46fb3c94d3be5397e38943614783db5e4b7fc17d35f1df637c5116dece0e1adf7ca52220708a180f5e3b895625786c96a6522266d7ae22921ab4dd499e25222fb57878661988cb218482ce6d99ffd27fd26becf245c986cffee8243c33af970a4f4e586ce3d7a66d161e9e90d927fefb1d147ccdbed16d8a95b44db6423)
(br 103
(pk 8 20 0x37c1ea37986a2b3f5793c722bd308d86e737e5823be1ad98404847a77a66c47b499072ca33583da5cc6fcfc6b37c52f4338a6733656e4716358238ec01f678375ccda8d5e27e7b67e24378463a63e0f10c53c89fabcb2b3f1104199adc9e38740fdf37f2f047cf0cc1198645e7e7343020c7cde92c1c12438a175b8c182d0ca273178369934cfcd3f227967195675eadc9934753984d79b9ce968a424918cf649537b6488f21b336bd35ef9cc0df387b516b046eb85da28a791afed17a4493792dacd10a8b79b0de9983398906c8ecf4d1642455e346f738dfbe478b424e61b8f8de69ecb66c7c7c74c5169d788cd3ca28bd8a2e60da107306df23c431d485bc1ecfd809b235c76c7d37ff)
(pk 9 32 0x73e967e59b95ff02dcc5ccdb7c717fc6e295cce7b7cb306cdd78de86459162f223c82fff219f4d2f084c312ce81e5bd319b1bb06a404b9888bca0c8f6ff3937846143569a407e736893cf3ce60f278e72883610590ed8105ff1c120f1f8f2ba8418b90c435d71f1cc1e6fe79673d8fe7e1632cde4b17bd303cc7cde24e669ff9a42d5a2b54875a8951662f2c439f9657dde81cf4b1f338902fff2d9f9239ff4bca744967934d3e5a4de692b7fe7fc4d29dfdd0a26e66ca4446c0bc37ffcb724b375ce6d97ff4983d846f121b024f6a50388aea2b04bd36196dd671e5855a11df1b56667e599cb94467ad52aa578cfca39caf179490cf2cf2c6fe9d3f39cd8d7fc707b086c389546c1e6f5bab4e4b334d4c67fce67330d6446ad3492fffa2c3885ead34892b166d3eab088d19b4c718766daf1ba2928af2a85d167a61a375eb4c230ba9a76949bf74365eb65a7673da7e6c44437ff4f9671b196a68a0bf7c5e9bb4cc2ffadd9b19823f5)))
(br 109
(br 126
(pk 7 18 0x3d9ad5e4922114b23d7726dcf2790c118d8336f29c81f4908cb1ca1fdf6f088cc6f4196413508c58de17fa86a7fc943e11af05f84250b0bbf3c124f8c743722d77232645b986ac19b6bdbe42f57fc490a7c8de6a27e2e796f9bee2ff86b04ad1c79e517a86ab20b0e7b7ed0590a5aead15dd848a98233e437a741eb59539936ddffb9e120b3fe8526af6197)
(br 111
(pk 7 20 0x47b9c24e2569cf169796090722f945e22330497a94c5c191f046b457889fbe38a68a3d8392c892df7b4128f08e49f64bde2211b3ef94437cffc421282ce98f09a732c99b1ab9c23bfe9a5e1249afb249e46ac9675cfff4f04508a42e22cecb13f7c71986e4c711d1fff8480c164122f1a4c364135963a279c4f34922a8cf212de07af)
(br 102
(pk 8 19 0x4f92eea6831d841a2c3e9671283e77c5f5a631254820f4fc13f0ffae90d8e935ae3d2acfd36eb9dca605d72bc863738a4ab9c4da8a08f9ff85693e43e531bb9ed14ab4b31915349253261443e25a8cb8acdd71369c79c5207ffe568d6fd339c4a57be829aac15aa37a8fa72e17d20be78a0288cf6244ab72c762587c07971b148e7d3df3c5eba4ce8ac16e21c77181d8b541f39d972f3c2b648f37bdf31a2330295645f29166c8a79851e789e2b2961b372dea318fc797d339cccfad1f23732f49d297f55916510f31656a5b44255522eb845248b9712548a2218ab077c56070deb5f815f28b66c1ad9b31a5cdf48ee709ffa927493c4bd3)
(pk 8 22 0x31f5c6d55227c4755e070a469b23bbe42790885ad55889bca44366c9723dd635e48cdbec2cea6e2c28b95f24d90d5e0fb9e6f711e98aa1f25889bc9b1583ee207fd40b35e46fb0fe092c23ff4b9cde624dd2354908bae42fb646d94550b08d7b0a1d8cd4c17884971d23e2d9d0d449bcfb01f0d9d2ec50cd25b48b04aa035e711444e9c655a4cd1da24f9b0c91cb50709fc594a12c293479ff3489379276203a5ccc26ab6d1d3c923e765b9e12c2930593adac05b34594a8c745314446a4584839cf9ce714a49092d2f617da764536cb33124d44496dea630e288a4d84f66f6892550a7ad3c4123883cb27894ac5cad))))
(br 88
(pk 7 21 0x26e4ff4f22af5a2b9b0b9ffdd3fe2f05abdc8b173729d76a75c3b10cc8d40fedbc360b690b9ac2f578dcb107b94da656a431a9106c3e3f55e589a68761a0f9adb3da4d849bd141e4a19bde7e1b497647bc8c06128bd460dc50d72d99ac1638f360f962e5094227)
(br 104
(pk 8 22 0x35f1df9cbaa8c1d7b5564b9b1cdcbdd34c5608cffa49fa4a3db2411a9493a207e96df5e1fade7b824961a5b462892dd2bc6dca4320f58ac82d3190f7cfff3f4cc82cfe58507052c497119a528d5a24aca795518d6219b2afe92ef82e96fb689a7167fce7eb0749199ea551bf59789411a4c6e3dac4737bb162f00cc68a6ff360bb784b5e0e39cc61d5505f8b45f62bdf518b407179bcdf8b34ceb0581f74522e6fb98aa644a9e24b942f5b81c2e5bdabf46f2e2a89516715ba4aa5c178579f9b196c60ee492f7c08d9ffeb1f36baeb172806364bcf9117942b58b1f4b859fae567e3d3967ff620470ec6e7e8b89efd25258bc1737b4cb98fdaa492e69497e9ca17ba34ce583cda1)
(pk 9 27 0x45948e3cfc8b6e8bc9358927fa3584666ce7f1b94fdb524faceb1b04a2416af3193642d10bdd6df6191f1421828b220dd1916124f9dd320964addfa527c489084609362c54194badcadd0479faa8970f259ec6dfa22c15b9668b0bda2eb4ba0c226e24642712c483ca730d4ab6aaf1ccb15b965467b1c6e50bdd624dcf4fd0437ba28c3645146a7eb99092835a50d8e34b389ec459b10a5c250549a431f97ff31f605f1c56efadcf4c37bac20f8d57a5d6bc666f9284b15d615e3666f184d379a45a730230d8286b0d26193505b2a68671425e67ff3c69e1e07abc48df1b37e9f86aaf37bc6c375b4fcdcc3781970944153bab13fe8217e5399ed161e1010b908ea66dff3d37c769f9d34b9cd83c0f9652de49a792d757903ebc6f7103c2314eccb113cee4e1be2f9719b75a7e605f1d7a2587ffc17c9bacdd589d7af1bef6937e908954ae6d5e3bbac89ffe534948ee176e8487e6046c07b64e617729a9ff38b9b7294abd9bd14307))))))
(pk 0 0 0x0)))))
(br 174
(pk 9 43 0x2b1ba94d70889f4e26b25c172fc277e762f88b84ac12a4667d1cca46e7d17e59152dad30a103b27c99bc2523768b49ad3e9b62e7cb198bf1625b7d2e27ae0dd2e2fb9a89ec3539bae2fa29f4574e4b8d92c660766fa477e05d73d8f6fa6fcba94aa4d9fe458e720f27166a58cde7be0195b1c6e7d0dd794759736613ac9e8aaf1b9484827fe971b3e97e2b5a256f8849fe73c7d3fd16e722afdf038e2c89ceff689ec25e514e7a2d34cd738cce3da22b52c718e371297e31f7ca52e4fcd0934ffcfa72594173a305f6e89546970bb1cc26a1ab7e8e6182388d8dcab96417d95d76b4a852aeb971b9657a820f86c5f9aaa94abfc962e3fe5f8bd04066b5de9529511649fe7175d8d7a4df396bb281fa3945a427094f288a25d359d122f270234aa8e5e3afc8b12c315d1af473e950f7477e421252a3af5e326ffe35336e6dca1b4b53b7bdc35eab76adaadb0ab39020f19)
(br 138
(br 109
(br 113
(br 188
(pk 8 26 0x3585abfdc86bfebf31ce50a246b408cc0b4272f5c791c7957434d111144968ff21cd5f8749dffb685cc6a74f9498b4fea52784947d6a22ebb94c94710a9db491c12ff1a7f1129bd7729f13323b9710a7b2a3f9682f1473d4abc944c7117281795169ea25d737850950ffdf99be44f0642d6a7287b2058bddb5b9c84e11c50dba764c984cc3fe85fd3f88d984265c737c8d77f460d8e21951909872a6f3fc6d2e3351dd6f2e7985c984dc63dabb2eb8e7955a211ffdf5f255e8dcf7287591944170b395ab0c1)
(pk 9 36 0x5e8539b460b0936d858eb576437758cdee409845efc716d85f7e0b66be26f1b6ca976ea2b2a63bac7528d4ad4db7b8ce7605fff4569fe122d1dcf75c71510ca7cb2f221ad022a3ff4663a2888ea518581f51295a8a55815dd9d32191576443d725bfc5c35b6da21d79a9c670d152e256e7c42abf09215a8754e0dbdeeeb710a058de423dac1713ca7fc32162d455bbaeda7f9bc9e7f6ebaca43346b50ab96f93953b669bd7a0f944085f4f6c3e5d651058b9fdeebda337ed41711c3040b02ce25175c48c20243e51d70f8948f4edf10d31f6e0570badd73a94871e5032598f9702f346636f345ceb849c5d966b3605c110869116e97a3a0b34c82e22332059a436a411b722ff0866644b35b6e12eb7464e432860f8cf6c51c5ec76c5cf75c06a9545796ca3a91edd6c59a3732598956a12a398e5175b8881b7025cf2833f773dd652516182ad))
(br 114
(pk 8 22 0x1978150d8f6ea2c0bcb7a9ea6f75cb8179421b9969bbb60d5d1231e31e0d42167f2e8570c2e852e1bb9ad42f8d8876d5e2217dc7875e45d16a4efd9180dde45c2d6aaf6d9d42d31ead18f3325c256eb9449fdee2f14ab590be9025e938f5270ebdcfe130d2b4978e68b2c74f0dcf69f894faa437049a77c84de2d5dc346bc339a2e584cfef712d9b524b6963cd3a7e0d3fcd72e0bcfa2a40e1)
(br 115
(pk 8 23 0x1cce4a3ef95a8b1ab475eb7c7e39ad5ca93a32137b2393a2f8eac2937223c49f628d1c5c7d4bd5370b5e437430a3ed2d5dd4e679acba5685ce6793f9ca81b71f49617dc227aeaaf4ff865dcfeb7823f993698d4e1d09aefb62bcfe1296826f2798d4a32bba9c79db0cabc86eca7672a76d132d75dca392f9024e138170b5b84b957a514f299bd8442f76554a516482d84eb42ac14e9abcf72d4b7f37efc427f0b9952705a304f6e7bedb088945be261445f3441f534bfb238a3f5ca8669a3fe5e2ddc83fd772997997c17d31fc7fa0c20d6e7312a41171c8fc0fa5e07de448ead2ca354be795eadc9c0b0cdee6d1d8f)
(br 94
(pk 0 0 0x0)
(br 111
(br 100
(pk 7 19 0xdd2af221af764fae510a987fd5364b309f5d141ba32956a9988f6b15f4aed00d7a6e1fcbadb420186eee054f355cabd144ed18ccbe3c9ff66d5e2f9d416db91eda0dead38128abf09ed5dc09bf764fea72d28f8cc9e1b5795f46dd52356299b3f96e9e27d1b9463c6c5ba7a912cfaa45e29a735d1c1d48f5281)
(pk 9 33 0x91836320cb410b7b2453f5dc3a37d975d5e30c48d1685b2fabcc9d3f84d6e8b01b6523dcbdc6655e8ca55fea65e94dcc73f18c7ed99aaf299d4498d8be7375cffa7528c916828a74d6cde37fc5374f6a4d4ebba949e8ec3aa4ca9ca9a47abf2f36c753ff171187f8bea3799add765e3a8cd6e1ea26fb451b5199066ea68b019cc2daf31edb6c864629a3169fea61d4599b1b38f2ab01947b2b6de339a97e20e6db4ab2af953dc6d0836a66d9c56e733a8decda7ca9d26a506c74a6083fa2a914d1cba63c6a8de4d9d3e9b5fc135d47692a6045a73365f10e9ad4c9dc462ed1b92aeff8c7a110acd4aaf5044804c5a5d6f452ee7811cd18d85f52303ff3fdd75323c71e24fadb355cd8c1ff2673534f919e3b0255ce98fff8b650185ca4fa3ab6c5f0c3527329849746fb4c7909bcc7460de5a368b35af50194b54756daee3b7e0a5768d0214836a62f39e5))
(pk 8 23 0x4f3229837eaeb8a44b6cec8e26e6432ad025cb6df4723f024ca5e3ae670e4caf5fb9895632c37c64ccccea744f823d3192ffeb460dc1f0bf68485fb5ee7a9b829d325e7fbe2933353ccd121956c5115fe6f6be799612342091d22e9cdafa7bddc033e9c55e3ed1bcdfc2b484da074605990e84ed96813f7c344bdfd54d1c8b88520c66ecaeabb874dd9a3690fd755dc3af76f059bc99b44856ebabdd5a10f0f2f0bea303e07d9574d16ff8a37d45d7ad412668e788f1b77bbf8df127f65e4f198a454bde66928f9d3cafc6dbcef8fe2413165884c9216968878ece9e22d6bebf65ebb92f0d7b848743e158f))))))
(br 129
(pk 9 33 0xe5ac9e96c2e74ab41539bc5f0b9a56406216c98c69852ae6dff95ea62537d477e2127b24fee73a8e23a8be24b7639049c35902e7539c5d93717c7d63af0227ee780cad5e88bae2561578c7bf18fff04abd4cff2629b49bd2da2ecbdc843a2c8de7fa998d4a6abfee67af5826753f7080c131251acc57a9909285c095185a2cde4785c27fd9730fdc259669bfda165ff4e348589df472d328ce5ce3ab719a6c97f04b1c0b1a7469e5a4b966ee02cb407d84b6dc4eaf1284ab212a9984266b3b8254794a309274e23aadc47df90823c490903b435b7c2c52fa9c7b94a2247b44fcf137984ea0323cd9b71fcb4fd4f3f70ca3222ce591dacb9ee4f2bd550290242bd2a9649d2b5ee4f3f84ed40b4aa17a448d7e0c9b4a1d29a4ce7099ae9c7f6329cfa9e05bed2d08bf593a9b4499089fd6e3f891084d19fa7d29945aabf0bbfede18fd59239a3273f5545f899fed4c7327946309219befa64731aa24855e63858ca787d426be9e51b796502c254cf5df7b884a36f7bb344c23c499fce66b9d67f62129ddd8f)
(br 159
(pk 7 25 0xa519e5f895b1690ddac370b3b8ad2d8e1713abdb6032b5fa8ec8f5b94d0df629de985cdeedd3f4736e6d0b554223d441f50c266c9a6423729887dcf7dd589f6d680cdb551d6aa0b5e894262fb627d0b9cdce536e89ede8c43358dc5dda51df992a651aaa4c3aa5590e68dfe1cac42e63bec4edb2ab756b4e5f90a8cf2277e99)
(br 113
(pk 7 31 0x1dedca30ee7d695b2f2ae58ad5cabf09fd0ae5c15edad46eeb72849a6976f85389fa25e7728adc5d2f6af4177f45a64b4a41bacc0ac4c67fb3a1c65a5db7528c9b73b8ad956f88d726033ae9e15b1ec372856717befb90ee1443774b2ee3b8baf42ce5327941)
(br 88
(pk 6 20 0x303fa8231e7fa1adcc66e2b519a653564636f35eab912fb505a6f31afdbee73b90d743722e55eb74251728886b1)
(pk 9 36 0x4785617c5d5e0b9ddee8b72ac4b221929fa6e51abf9d6ac8e7f7ea128a4a9651e3b4cf61a95f13180b43147ee5395ac4b40637e0920c7e179b5c5ca059a42fbd47d9da133c0b8205b1be29562d28ebcc9510573c06b1d52dc7be128b55622fad5b128c0d4e48c0b7e9ee3aedf6d0b0bcac06123d55889042565f16b235a9ab5e38c2ad2adcf2dd660337e0b2a10cafed8f00bd2a72cb92f8beca318f7f379b296e70856247a94ff539bd2f69e201854abd56b46d648b5e337967463aac8c635dba745895fb414e27917d05fac93558f33d873a0b44966c935441b7127e8be4342710b1172b09b8a3df6d5d042fbaa21ed3570d5e956e780c44b32661212e984b4b23a04bf56ee64e0fbd715884b42c2d7f0e9bc9789dce593b9aa75ac775c85dcd6c3114b97729e479c22eb5397bb9dea7157895fa371622882d3b2b1d4d6bdf685a9d37f3a15ae8c792ff667abce5eb2618fc23a397ebe89c250dc6fbfc2736c5918ea771b2eb2cc854ec8db10505ee89317d6a24c7eab1cda277aab2413a8e36db9444ba39433558f5dd7add0b99))))))
(br 159
(pk 0 0 0x0)
(br 109
(br 77
(pk 0 0 0x0)
(br 137
(br 166
(br 126
(pk 8 23 0x13cf68f396f2d7231c7ec16c211f194a48cbab71df8446fe7e786684f1b1c22e705991dce2e6fb890bc97ea232ae7a94a28f3182d85e3274d968866447e0bb9d5583c79ccbe24249018679e63944d7dcf2eb44a20b17bc61fb0d3466926b09e5e6337db4489172e1b87caad4df513c2b278cd8db42be7731bcc71bd9060b736b560c37af73c0b321137bcc9e47c585648cf8a3b2791e3f1b2a2c21417379c48491c4822e787e5173a5e01947e7717ac129427993dbeb734ad08309187d85a7e27ffc496f39ed44f37fc48ed4c6fdf3c62f59)
(pk 9 29 0x482fda727b053c48bf12299bccfa526cc747d3ed1e52134f4d4dbf11e13ed0faa5bd84f25fa89cc7b1989cbaf3a50a3ea8a37ba4663cfaf3d25f9f7e68af136afc7439db488cefcac6c856395e79534f6a5190c9a6f3d30cd1d6469da1d0515b66921258edad99f656327f8d8f31d4f114e5a4c7094784ede490dad5841456842747a3c2fcd275ea6cb4c56be789e43a0b9eade9e278dd5e7171e4173993cdf4646de4bccca393d80afcfa712293c2c647c8de5323c143aa27313cdedaf8bfc22e8edef3288bf45b799a2829f7b4f559488f2da920bdb41d4f3c4ac15fa9238cca67882b6b9cff451be6c15bd5f5b323d15161b090ce5d4a4f396dd125db44f0568fab9c37df99aa8d26d1b51c24831621739a63027e730db1caa8b394163cf6c2f30512fdbea66ac9b3197d8eab09459652b02a2c63b790c85e61f8acd37e66d13d5b45e052a83f2e5f97ec3af92ff13c474dc4451b4bab431d2f15e97991e59e70ccfa97b5df28e63d050edcf6d03e6e7a672f32c9c4ad073ffe6d41b062f9cdcf29579c7967356a05f9b6cf9c0afa97eb))
(br 178
(br 111
(pk 8 22 0x279ad14869302f064bdac336527f2649aee16033e94b5f4ec2e97077fe25a16cd475dd86d94d6bf25c511ee2f24579fd9cfb4c8f24b618b8bc4f35073425f674154775ce2c30bd24931aca46334a4679c59ba161f85e73b89bc74fa6dfe04321debbe2c19cf5322dce97b4da3cb1f14da935e0beafdb1ad3822a9427fe5e5a76a3874dbbaa73d6bcaf7102df4bf478a5bd8e6d8f265831b)
(pk 9 24 0x6782eda6f15855bd4936dc36f9e659b675ca2a9fabcdf9f985c5a2557a9ed77158e852e18bad4c32b1ba8e0bb78a6c2a260dc47130caf323af88d48bdb60ce99c58617b375f1aa58ad12a8b5fed13cf1f30abcfc67faf380cb1bfe7b5a816c3617118d4c20cdf2f3f420d417da67a28c31745bd4cfa38dc1bed499e4def53d3365d6f3987be433b3fe6c73f1b79f8c8bcb8962e7fb352e3539e939ccf0a259592d2e0b0e8d235361ff9b6a49671f8e07c28179a7f8d9f406de6588708f32eb54ec0af6bb85f49033d8d0bece2df79241b6c502c7b979f9b6ad57867e90e9177c63d24e21af4afd6b860bed5dc9621172b349ec29bedaff7302f0b0ff24bcffcad7d1e5e4843617289bd86edeb748de1b6330f3f128f29065285d14523f178fa3c8dab5771f52d2466c553aeec3a38cdf59d817e68506c2f51e5d4c9661a4a4702b699ebf19f2c71cfcc7bcc88f0c33dccf6df02cd3ad78cea33f7353b0c753a67898f5fb486c74c22f86ca7ff30da42c4abbf4782fb3cbfc3db3498f2b276dfcec7))
(br 184
(br 88
(pk 8 25 0x17e966a3da46cb5b0cdf2c8b381d7c8bb4a792ad122ddd781639c7b45f1cde720b33795ff1e052ad25f60180a8a96c7394113c9b95f632f67369649dd2ff24c97fc65f6f53025f14b9b0fd144add4ba09c8c8bfbe736ff8c89cd1f8e605b46cf508a492f3ef592f6a20b59872e6e9accbd8d05866f6fcb37ccf7b3a661df987f61905f31ed1e19bbe7e3ea5e1089ca5b66d2c2ca92c5c4a52c96e897ec4976a38c105c6c0dcb18f1732f083717a85e0db1cdfcd8a417e6df4ac35c16c4e4962e75cb8922b67ec2f229638d77755)
(pk 9 28 0x27092cfc2c5639b0a17c9f6ce3c4f66c0b24a93df27df3d16569255e4956a7fe2466d87e7fc36f2b51e73f78d2656891ef82b479b19dad419e9054edeca40527ef89c560dbcb36d1047e558f3eb08cdd680b6fb628f0d8895a35bd8176b2c276fc5df815ff0cdb1c1fdf6c5cdb49f44ee64b279ec9713c585eda7fcac88d24a4e7ba75cd792293976524b7c56ca817113ebfe6ce94ece2f1a2c964e63320df15f82717a9124753885cc09f45f73c44dbd68b59b22e9d8e3caab3fcd09c05e966788bd466c36ca4ea7056d0b3d94e921702c6c552b73ffe735a9179fb904e093b293badcf4799aaa4bdf36c44e63030ef3f0c7e6cec2c728587e7117dcf0f8a4639da99fab4fb04de72e90d8beb568b098f2ae566f45bcccff69cc4fc0623cbf9615e7e4f1de7cda1d99fa5a95475699fb925bd5ec717d4b87de6caa6179fab6828458f3d70d6a053ccb99fbcd1652e6b7cdf7a69318efd8448e5b58db964e23ca3e6b44bf05d1f2c1b569c79f52eeb82ee483ca7302cdb4780cd671e6db1e4e6d9e71631f365f05ed4cbc0b073f33f22c9eee9e0958c0b95a254ad15afa671e6cf2e50db0c7d3972fc594df9a4e07ed586299))
(br 162
(pk 4 14 0x2589d9f86e4cb2be2d7c8f36577649e5be2b)
(br 100
(pk 9 33 0x12f0cba0af3614ba5b58d463ceab297eccffe389c1dff84d6e331eb5654ec91cda5651fc67dba6788d6a3e90dfcf146b091cb458e9fd91e2bdf1ad2d36d13d41b67ea394723e4c4e6daa926cb451478b6f22feda259482146f51cfb3b3d516d123c15ce96569e6befb3c5be664b11ee6f9da24525e56c2737b334a08e8bc70b0ac16d7d5e93df1ce965d05cfccff7dafb45f6550d897959be49cb48e0efa81b8b973e8f3b6379b63a4e9e1a9bc8ba3b44a6c2336d4d9686f27c8eb6672135b8ce99651682b7d8dce0b1583af6d11ef4a764599936af6c82edf3d8aa144e6fbb8d6388a468b1bb444a97668d8ccdf7b120d9ea536f623deca479bc290dc11705ebc794ba5582c3601ecb4739c97079407c8e11b28ba3b1ecaa78a5db1db1ed1da76971b615dc7b6f0e3af02f94747b02c76f93942ac16046efb614b8aa44faaf05b51ac967a7b68ad8a948f00db7bec2ad2bd6ad895abe4d439b2b6ca3a2d61a2b7c1697295f24daee4f52b0ad4e2a3b980eb7c64d6b37dcea3f36da0eec455c4a59f28f227f3858c64f3a6d7cde7318c75c4e7cd077c67367b79a95be661af7c9ea568ddf3f00bd976a76dc6a698c6fbe43a37ed89fca297b0d8cd7727bf)
(pk 8 26 0x78d38950431dbe4cb2ca82739f9e3315bedafb79679b1b74b986c2bc939e94a7df0acc736f3bd893d216539edfe15aa9367d87931cc68b3fd1ebf57a4c6adf6f26daf818e6e8e737be552c98c161bbb92cfff38246cff7d261be767edd3e9acf34e48e39e9c8b6b79d294e5a479ce6bdb36d6aaa5391648fcedf336533501d2b51e9c6e6b4c7bcdea7d68cecd7dad2cba8b35aa523f71bed77158b53b3eb45ec15bdb3f25d396a0ba3bec8f3ff773eabd1609f7b6fc2b5231caabb9be1b6b6d2967ff10d635c5853e9c5153b4d8e6e467ea7e72477db448f2ee56cbc53f5798d7b46b4d845f4e78a334b29630bf5aaa98ed7f9d14e4faffc24f))))))
(pk 0 0 0x0)))
(pk 0 0 0x0))))))))
(br 80
(br 119
(pk 0 0 0x0)
(br 149
(br 70
(pk 0 0 0x0)
(br 164
(pk 0 0 0x0)
(br 204
(pk 0 0 0x0)
(br 116
(pk 5 28 0xdd1badb2a7c8ee40974c7868b51456c2fb4380c152ca3077c57709279b2bf7bbae0f)
(br 166
(br 137
(br 188
(pk 8 30 0xaf065cf74c0e20ef8d8acb167e03eaa2dd64273fad09c88e999f86feb4a62227c912991e268dbea2715a482b3867d9453139d79e38d4a1a075e052ad9574c1274c4d02a12bdc455d4417acc51ba9bbf1c7364e44b237758873f2c46477aaf1b0e35e654adc18faf9db7cfeeb0284f2ef449eb9ea34495691e09424ba3add172e2093a5c1612349181676468b5f97e24495325fad9fb55d91067a80f2e0fb25b16f89c921357e0aae9457cf6be1b6fb3f09abf495648919f84f5ecea6c7)
(pk 9 25 0x88cf3092e99a53dc4e840e2d969168f2bdb226cacc792dfc43b423920ca152b24e6120305113383f9f86d15e69c6c9094f1cdd2f6474f1f14b9b115a9049cc997149c0ecc33a9638a25b23db331e58e9b244863ba64f0b16dcd8b6a29568b548cabb230182f0122c5d4b01a2dd6a4659b63e13e58492f44857a478681c774ed174a06ec705e5c65ba825d29a55a933f422955631d9b1d4138592c7d3604ae8ad1615a5e2d6d17578e0e3ebf669b038a6a6c4d2c5cdb984448d2e66cb1299cdd798edd26c17d9bf04999d331d5eebaf5174a5959f87196519f98c713466d7e134b22d63e2466ca3c74d7eb69d92479cb3f8397f92093fa10dcee1b3bf0763ccd4b389657ab7196ab74365616c8f7b924374d0386ab6480e476803bf4bbec0ec236abd4ecbf47b240e3a607a520bf9b508ad3c27194b8063619134cd82c8f24b1f6131d37e3))
(pk 7 36 0x10b661b15f8c2bd292fb05126294b2d5f75a5b0a5d8682246fb3ee921302d9abd9fbc68a3bb7c35470bad5ba4838b1e357fdc21238f9aa6457cce27388685c57e9406121dbf0929624b39fc560a5957d8f9b232f7216b49e4d9622d31e5d))
(pk 0 0 0x0))))))
(br 159
(pk 6 26 0x5d6ae8a49ae78afc6a3226f711736afb9d9f8afc5147aac263c450e588ded457d0cd53b936250d1385caadd4b)
(br 164
(pk 6 26 0x1043196d9f9b9add6eb83cff4733df6dd79894163bc98582770ea94c751c31d5f8b158179dbe2befedafb3384d2efd0bb768c34aa5898f1693649)
(br 189
(br 178
(pk 7 39 0x26e974b3a2396b518eaac7c8f046253494cba760df994dd99b31bc1cd2c763c97d101fac52f3f734c1052962d9f92e1c07b7349597fb5fa58d2a52afe32051fa5968a63da207a5452fe176937e109d195f1abc6930d)
(pk 9 34 0x3c95438bf233af33b15ba0da19aa9e5939f9fb3bf56a2515fa59f9bd8f8977f47822b59a5f99bf81415f27023f33b6f675e82baeb5223f304c9ba524b828a32af1112904cf2f39c674077ce748db8cf123db74923a28b4773fe6b450ecbc0a755bd234462b3817e9230add219beba5b3019048b1f23c63e5e073fcb67496de66ed6897e566e992fe1c5533377f7ee9519a82d563e33b1cd533a89ccb2b7258bc253391335ce48e95693782e13e8d46e17ed673932131dcbaa08c6a32074522aead55f00eafad79b31e872c45af726c92b70d1dcaa256ea08980197f5e436165e5898547dd34da894cfccd2ab70994a9ddfa171ad195f31fac21da42189ac7217bb44c78d909a0e3f2d97ef38cd5fb659c63c6963c4d0d9fcf392312e8f0463d0455892a3b7bae952957dbf8cea43de957e52e8e7f293e98f321fb684c565885c6b4657c57ffe28eaffc4365cbf33bf2478b422de0dd346b4235f64b25d31ed12c5aa6be47b447355663d8e339bcc7a93f8dfb40db3b69ef474dd2a1a31ed10d0991e7f01e4863cfe4db6d2a9e7d0ed195f6809b2f18af8afed931a8c795f078b))
(br 194
(pk 7 32 0x4346af8df2c3dcc6a3499f524ce326cbed0e1b851bcd6f7bf2157c57cee2be49d2c29775b2416f77367027319a341675a242ff4715f5d292c45a1217096921973e4cc757c241f2c45a732967eeb1df549b5dc9edd2a98f0d)
(br 204
(pk 7 30 0xbd124fece6abfebd296bc459f8a5e77f471fd74a39ad0c52b98a3a76fdd6973fb3f638ce255f1682a9f3693f9f56a6ac121bf57e32eb1167eafa5c1f1698f2c4161b4287278949b6e9543477)
(br 116
(pk 5 22 0x6733f29a392548b4d95298f45191583c362796bf4b8493c342e554121a95)
(br 163
(pk 7 31 0xd53559d42d57e4df47f307d7a37bf9470a3224e90fe42f73cad4fa93d651d6449cfcd5bf1bfec2830b47370fece6aa4ae9f63fae8385dd53fbdf08a38ca94bc557ca3a198f2c45a876e9543477)
(br 137
(br 129
(pk 8 23 0xe725ccc87c65d3582b9d9fc5b748ace21da3f86e6608431648c8b1a78ff227b1e52bf32ca621e2c9e3314d8f066f13896d9fbad4b041433f335b6905baf37bbad2e92fc9ce8afb31f2dbc8a19af4d873b77d8386631c51339637b1e52a0924b6c95bae92f230b72fec5b7f0c796755e99fcec35d6116d0809b526c50b13a75e63adc1c134e6c1c929e7a8c78a6b7d82b9de44f1262a1d21cc459ce775a89565e5539e089f2e6b03916ba1981e1ce7dc619f9fdc374b9b2f3fc887971a45bd7ace6c030b0d8898e73d28670f2c421b31ca25940e5376a5deef3fbbf)
(br 174
(pk 8 25 0x527c757856459c0ba982648b15384bf7317e56e73fbcc25718a7ac9e04a996218b27429bb3bf0352a910c8af56a037b3bf279bc703b3375e2d01df36296be23274e752849c830808ea6f1d118b56c22d90c7fe7248a672dbad2eb73f917f20de143e30202a4cda6c2b452888f3ce6f1f05c968a4e254b8e981b756a09af19e231cf6ca74cdbf5bca9f8253a0765696255d7a604456e5e39d75b3a6bf7656a13456bae223743a09fc34565115a36f345af5d6b57eadf9b3ed052eb775d3f487531f66c5a4b73451f026c8a69ce945b11b24228452de7e4919d70185d8442a44825d9690d78d937e29ba593918b10ee4467e784058f9ccb8d2efc081d9d3649b24decd8e6893db49b3f8485)
(pk 9 24 0x526129bf245d062ef5799c42b1b0ac928b23d4d7c737b1e110ad51844266d0c8b9e73036fc6ed5bd2986649170ac118a7d35bb54aa2733523588b023dd0f1477529245e0cd9f3f21f74bf439244a73fb8ee4bbf8adab5e210cc33d1d21433afdcea414fbc708a48aae95ee3b9ac878a1592b75bd8eeb3d59c174786692cbd9d7d8cf5eb50df5628673366e1438979586bf41459efd9f962223399addfa6bfba55139eabf15b0e68cebfc932767ce19a2c4e1a8667ed275e88519fa29149deff9125ef9d6890df6fd438cc332b6fda5f914599c79c2243c5426b59ce7588849c27431b8ee7f08b1e3d3eb336c7dfa975ec10886c4e0d89f680ef48372e6ada9248b5e79854f334c9f934bc6144a652c46c06bcc0847f8e2999a774f2c7759b489e3c237c114c58e7978cd5229be32db9b112eed0d3c716b5299b5ee369722d2df86cbb288d97b75e36ccd68b38114af6fd858ec7ce69775a0a6c29bf05399d34f05cdd63f852e4f691b5bb7e9794b118c72729a08acf28623cccb)))
(pk 6 26 0x451cdd1ccf0f7e8acfcc766b252c4a507aaa57e57aebe701db7dc8742217f1d7474598e7720af47d7f20ea8dca479f3b39473ba4abe1fd5f2b2e8b4b12a98f0d)))))))))))
(br 70
(br 137
(pk 0 0 0x0)
(br 149
(pk 7 31 0x1cd8fb3d9388924816137526b1f0904e742d7f85d4c7bdb41497d682c3c70bb627deaa5aea13fb89b073de2c934f77db19f92485cc8324d3ad0198f3a6909c0fbc0ba6c2ed00db415a4c6ec92f0c173731cf6273f924816704e67526aafb2434fa5898f2ed1bf436a7)
(br 165
(pk 0 0 0x0)
(br 113
(pk 5 17 0x17575bbe2c8ee78d57729b543663d2fee4da9c92e7)
(br 153
(pk 7 25 0xb32a3a9eae6aee651357c26ae0629b694417ce2b2161447abbf49eda51fb10f3c9b73652496a8f735cc72481d5f6f9c8c42ea3bf5aac9a3081454157c0ed1279c8c5dea3b55bac9598d5d4e4326dcd94925aaa3137d15f13bdddea775cd60f7ea08c9aaec55776ac36bd)
(br 155
(pk 7 44 0x6ae4e1f2436c5a497bb2a682a59f43f75964a2d51898feee7063675794c82fed9a593dafb7cc6cfc656e2b61675f9bc2acb15d73eab343a226b8c4c72046afba35d8abf46ae32174ce27fab9abfd9abb188843d5d05d76e6af859f962638d68c6757fb8af33eaea20f5d8ad1ca4e5e697450d936e6c92ef)
(br 118
(pk 7 28 0xe739f7d9dcd925ee67629f5ca32fd0efd8e56412aa0c0367826fcf16d1499cb304df40916dc3a9bc8517e618fcd0c6f21f7259e6ce93aa6ab1c3702c4ea5ca37c10165a63df8163a1689395085a33cdbac2d9703cd43239337799fc073901a931fd985a3558918d8c6d621490dea46a495ffb85ab34705a2739e0d1d6e43457bb5d5f43962dd)
(pk 9 43 0x1b309ea72eabe2619e266f612c4f64ffb3c53b2cc66497790c28c1cb357c92530533fb947f657e8e09cc8f69539ecd64f283cd5d4da1617afc2bf46a0cc826a6ef397b9bb865889c921486f59601d5f056384f7bb23a9dcf0e9a68b4b49966b731ca34957cd6ce9ec1f2c5080a7b57d2658a5a0457c4b24fabbea8c4d70c610a8cdfaa4f2d2cca27b18e4a33c39ab4e055d57c73f78d27b57cff3eaefaa2be3f31d9a2515feb67ed127becd59633d38af8535c637a3555f33c09abe85ee166d1728f9b2c43ef555f12fd07449f78afe7e0b57e953b44a6bc4152cdd4f6d9f577649bc81189ae9282fe082db2d136ab38c4d70ba4dfa58b9cb240a1f5701fd5c3dacaeec33fcd727874de67a4d1696bf090b3abc38b4cfce6ae2efc9abfd8e7d5e9c09eaefe1e7573716fab9450f05aa589365249a3819f940fc39455e370958edbd5c3572505afe8e37396d98cbab26ae2f0fc1ecfc816ebbcaf899627b0afbdc4d485357c6e0b55f0a2bfb13ea0adc8663b3a589020faee7b51f55fa10dba82872c54627cd9277c0398e6b43b9b3d82d4e531aabe01c4af724afd5f333ec4a2c57d086ad715f4083357d91cb30ab1390cb18a8e1764b6aee678a2b))))))))
(br 118
(br 149
(br 166
(br 137
(br 175
(br 196
(pk 7 22 0x37c35ee2bdd33a7ca2c715338f111c68334fdaa4f956a836fb345e069bfaa8e6eb2abd3ad25e370bbb2af3a76a22d490d3e4a6d0126c2ea39e41663ac4df2c56a71f04b566ccff1f1482f673ee0938226e17970b6e2371e42f5ee6d47417aad4440648e971399)
(pk 9 29 0x68b360e9eca5336cc8f05abde634577c65b127e52f04b8109f1f04ed764129d0e39af7fb29407cd38c8ec64a2df1d4b6071598d2f0413894163ecab6bf9a266bf85e2b6f910cb3bb5ea4bdd9219c81fc6d13458c12ba296a99cc74a9f2759aa24e5470bb3610697051691edf37c145ad109b1d8887197c099b08996cadf829e3098f4a222d09a4e98d4c11e3acad28c7df09a0708321b934c6da5d15c58cd7e5063b19b4be30c8972681ce9b640074a64b1218a46cf273d51bb3f23b1737609b29391db384ed900cb474cc627f18a55e0e23b5220c332e33b1d36208dc8f0951f16456479baa20dea9abd61f817b286874f75164785f47fad1cc36866eb573f0755e732186c9c322e31a0a2c56ce73c1c736e79c4866745cddbaa833f20f9a13c105e6e0bdc824a682ce33757ac1d66b65cfd487539b632989c89ba39ac407121b1cd0603911399b6fb1c5120fa8486c8f1397bbf2e0b99b418b6b167eeb2c888cd511b22cac790b965470bcad1bb3f23d7531d9a736e9489dc441e9))
(pk 8 30 0x1bbf6b531d6ed165ebf2185e978323e55ed3479728afd0edba10659302589073f31c97bd2cc2cafd3eb3c76a2475692e638bc970fa838b209392e3750671176a8716ea09ba1b578df34a0d4bada7e31eea25e2ed1dab54bb38b74bb6d794492a0c0a7719c97fb86e12432e936c97d9ad25e5b33909ede216e64372fbe11568febd1bafcb1506569663b94db744af1972698d0eda2106b52bc6cc7604cd1bb0adc71afd7a432ccfd31d23171951cb284198f9fb5479991dca2590fc6ea0cad6692e2ecfc17676af5998441bdf3449c6c9627113d7871cd604274f22fd4f5cfc7a7d64b8bc17ea916358f0cafdba790d7985e712796663ad5aa672b))
(pk 9 31 0x2bcd75fb3f29bad2cc70906a25dec8b9e59693386ad73fd92364be8b3f5fc58543d9b11d2dc13c5a20a9709272a464e4ead42a1b6101a3b3c4152cd74ab63f042696cc76b4458da88194bcb1b633ac36bd4b099f22c01abcfa35190dfbecc26a2309df773ca2b60ab1cc61ed9f938c86b5e9fa54ab669f6ce7f92f3a339bb4a91ecd88b5cc0666a0b5cff3d79e631ecc863433889cf2755a8af676d0463331b35f584675786c178aadc4e7d10ef411a09042b1548f67d613994abc253a5ead4c6b23d97e1317df540ad12280e148f16d08749f788b72cfb6c8a58c5b7f92d5fb423939d27d4af72cefc196d0e85619fc74c1dee2b0af494b2c035b056fcbfc92de6c08bfecc7f1abcebc269b3da67ec70933f6c8d3409b3f71594a978a369e2121b1d57b05d67d204fe2b33a2f49b43a89d10265d9215b44d1daebaf4259dd67112f5f4714ea9ee2a1b4cdee4ec05cf2dadc5612cd759cf3f3dde7154a85255f31e589749b))
(pk 0 0 0x0))
(br 119
(pk 0 0 0x0)
(br 168
(pk 9 37 0x4b349045d752c4e6af1621b2145894155e736b73267ee62ca48e588b9a41f34cd6936fc75781f54d538b3f2c44aeb17b904d05cdf1b2972fb2cd9f85edb0e19ffded056fa2dbc820a0c6d9b8242398b9d66ee473af04632b5224b0182d54d5097b937c10d31e37fd259637e0f9049c75b3f6fb9970298f1b92322cbabf123664484248f0ebce5c347f4523d9ac92ebcd3bb70bc37172c962a0e2c8763c870fbace21bee8d2e4e6ccb656e357b93432e7a3b74c433a865be065f9137cb25dbab2834fe1472758b82aa8352df663caa0a0e166582d7e6f398890d6e4b0f9f66e17bdc34151608f690e0bfa7da582c921b21a8323ce6e793d1cb5097aa5d4728352730df34afcfc3725e6ea853049ca389c56c13c56a448a291f8885ecfc523766b3f6aa88f5e6dbed5096fbf21d1da289c71823158c08dcdaf837979a6d7db5f21894841f452ea765950fe30a4754703abc97ad4cdd7d2db748465cda9d93b8a5167ed52cabdbe29fb7c58d6a593e7cfdc17093995831f0ff65a9ccb241221b964bf73971258567a54261519a7cc7a3)
(br 189
(br 165
(pk 0 0 0x0)
(br 153
(pk 6 33 0x1162f218950efd72695b1dbce9503339b82e78ee95f52955b2957329532717dad4274645ee946debb8d4816d35cfa1751c6e154fbc693)
(br 163
(pk 8 41 0x1a59f418522f1124d4199c6c73a9cd17ace7f88acbd68e5eb887e33757cc0b59e8e118cebd11f8e5ef5829e73366b5ea8b671a87ebd3885b47046b519097f2f7f437e6c73747970cbe4ca68e22eb7a8ac11a18d55ed060bf62e6c6a2a0fdcd8c8ac241e074bbc6bf35ccd0915bf486362263bac6b142da28c8a46ccf0e8b5b75452f11a9cdfda7629454bf9baf3a19d484bf411b9b1175a769721be842fdd5f757c57c00d5f06eaf9654f541babfcd86386055f39be3a8c65cad4cfaabd73bd735771ac575a2c867d5d00b5957df9e76767eeb98ed88cb941e51506710d752a404934b4257afe7bf58ad164087eceb9b3c9748615457ea5c3e63d0e58936495b89505ba55)
(pk 9 32 0xdd208aaa464c8bf75ac174d3af2411abd050e33365620d8cbecfec971528e658dae125e90cd55daaf2241389556a847f03929bc29113488e7eaa530da2c86b71c5a431e92958adcb7111b13e74fe9b62c58e3e2d82124d35e56a2c06e6e09a50f3c8b7301658cb39eead47374a553afba64d7da4fe6cb2448c85f649d50c911d2b7b916e665c41e75a94dfa436e88b82ad5fbedd612fc832ebdd07cfb3d90e088a5d6b2cfd6f39cfb6ecbda2be59c9d6826511b09cc96de22b73c90c11bf5c47ea5f583e4320e6b5f57ad58f2fcbf2eb9cdf2fdc08c246933f966a1e28cd9741d1cc26eb3f525311454babc4ac7e731ef716b680cfccb15bd63917848c2f1f8e544fc85e8629733655914ea9aac39f8956add4b8e448c1f73afd5ec27912cfadebd22516b087ea608da7e31f9d2ab44ce9545adae77d84c3b88fce7e596c40e12638e75422a471dd12a5dbc2b08c38a683739e4e775ebe115506c48c7b7c11f741baccea91d6f347128491e0de8836b2af283d567e978b67a54ff35c6a7d1b85481))))
(br 159
(pk 7 28 0xfc2628ebc29fde6932e8133f9b854d7788937514c3e590467de6ea88abe9f015f69f57ceed10284fac57c51827aaaf88b9cc7a1d3e2be4a2be146fe657d46bbeccc65d69091a9bda26b8898f43fd8d557c1f2c98c44c7a7d0e67df8afbfb9b26dee8ace2bf9f8685caadd4b)
(br 164
(pk 8 38 0x22c6e52ebe73854babe630ef3e676d4b0bb75aa25abefe2b09d186a96d5f51c9d0b99db68e299e5f95f6798c4ec343926a40409abefef186a2abf15f832c57de22b5b90c6a86c978ad1193a96f8888ca5d3eaf98e3533c51aa5b57c4fc5617afcb21e3562bf2bab352e1533875770bc845697eaeb15fcfc2edd18dce7714733f3babe176aafccf4fb75162cb468a5abe2be4e6b75cc767e678bf3fabe1349788c57d8c2dabe0f822bec72d4390dba0b128ef26fb7982beb20a3a82da8e7d873a46af8d7e1d3a356d6aa4a98e0882afcf9fe2bfce2bf2df62b09d1826fe176e99d9df72c4aae6c9b2498f0d)
(br 99
(pk 8 38 0x24d5bbdcd36968abcfe1d029235fb5f7e4bd6b2f0b7154afb7367f3ebd509f62092b9b3e8d5a215ce771f61b8a86059cdcf0b3fcf6d2323537b2f2ca5b8df38231b92e2a08ee0da5a4ab9c2ac11bed2e7d29a77ee077e9ce355a8fffa0b3e852125caf34cb0defc6c03b53ef374757ce4434b73a28dd8e096af9fe33df9bcad19a5f9cbff567ecbdf9319fc868ef712b459a1f85eeb21a2ed26cba176e955aa8b1598f0d)
(br 104
(br 163
(pk 8 34 0xb6f772bcd9a4eb3afcabc6e430939b1b359179c422a9745a4c3a1679dfcd9a49f5b4c76896e39836f5b7291ad294766f5b29c533c37219621671fc74f5430a58cbaf54590d92b245f314fb8b62196920bce6937c72cc1198157b1c579fe6f372c9485ed12192cdfe6f7dbaa3946faf82fd3c98c8608d16d10bdd633f9a5cb7491247e10c2acdcaf49d536697ee4b892cefe25e9591eaf773964b4f3b73fbf24834f969f99b35a4307dd7168e3f3471fd9d33c85246f9fabe876e954770d)
(br 156
(pk 0 0 0x0)
(br 137
(br 180
(pk 7 18 0x33b34fc9b609079f3f529e2970525d8e68a2bae2c43aa97118b09a5d7b9d37d82f5338bf415d64b82a1db5ee6642fcd1c82cd49a641bd4c73ad54a391daa50bd162b3ca1d2ed596459b2af38978e31c107)
(br 188
(pk 8 28 0x8b0677504dd520eb1a1c349d2db9b75a5c3302e0d1e58cd63baefb33a5d6ad9448cb28b071eac78ac23074c0817d79196519e764901c25fad31d2efd25d1ccd91665ab5e6aa9b4043666e594daa22d7d922533a4a9f9073d4cc48ceb824b8b3adfc74ebc11bec92fd438af692c67fb4394cc67da5a4d4b86ec7578b6f232588a74736c5c50f3145684373752c2f9a66cb253759b7ae29d1c1d2466d8b28e79af283826d588da11a94c8c7f62b3692e92b66d18f80b62c96be74cb2bf50e9db887bcd15a594c79fad4ba2d9c1d1b8c962873f)
(pk 8 27 0x1b4c7877b99c8f2482d9a92ac93c86c8b663baf938f6a91ee78ad9fb2a4942a6abc197f68bf219e77b8ee1791df589733148acf4a2748b32fcb44a6cd31db65821cfc0c16e6cc6c95299c92638844287da670dc50a6a58ee5a97d81c506060b3f90ecfb3cc110feb7403326e24b3f1dc6e4563fadee2b36f3917a2af375aae6668bc7f22b1c2ea391e792290949918fce31d9fb1e75fdcc7e0cb9d76a6d57b8904fb039988fdb2c8ec1189486a0c0b75e686e3643e9f9afa1dc45f0253055ecfe32bccfca597e306e465cfcfd867ff9f1b38c922477068e31caf82e0452d1cf18ace3dcf4263e3e3208331d5ea611246d9)))
(pk 0 0 0x0))))
(br 204
(pk 8 30 0xe719cf396fb0ddfd6a0f3c4675433eaa5d3b6cc459fbf237497ea08638dd079cf2eb0b3676cd240b2e249386e49d1127f40537789e6605f6277e9d68922acfe59be39e7546ad789d2e357e4c6eb5adf92f9f896cf7a41759a292bf59a38d9a8efe51c28918237e5079d9c4efd67e05bf2e85516d121193e87c37166e752713cb3f1a8c916fafd28fd66aae8fe2ab54b85ad583855f082afbf2d3f2c4c7f98af9b88af4565d054312936876e9543477)
(br 163
(pk 8 31 0xa59f543f19ef4e20fb95cd885246a31de5fab519139e60afa30bf8a837d53e854b2cebac67493c59fafedc63fb92e5c302cf04290a8cea8d5cdbad6a274bc50de331905af04607506736459fbad7a3546e294a0d8c89c1f339fc1ca5225fad832fb27579a2ce96eb0a6fe08cec72bf3f6f0ca97666a99c6faf127b97e0e5ff36b23670466ea9933a13546ebd7f91673db42305a7cb3591d5e668d99c25056f2e193f3159fb45d66a5a41af29fcb3a67b35d63fadadc36c8e3ce595fa2ce1bdffd2325e7914a0de92d08532f547f351ba4d1c2d20de81c056a44e0e82af45875f9092d798a76b62a396666a08c9265ea87dd1df9090e9f5165a6e674357cc7962876e9543477)
(br 137
(br 129
(pk 9 30 0x19f8b28284d0bc48e43f8c268de2c66cb4af511b21358e2d4cdb309bfa277a7f32e531246c199adaf67f040dddbd2e8cfc684fb8457e5fb7925cf0bc97c8cad5067127208b8bf82c786fb45fc1fb1e75efe73b3f31ebd5525fac1bee965d67b52954af03668885232d45e5c971b0cb9edaa0c3611496e85e432705d2ec725c03bd2bf2c817cf51112a92e3666cb54bafe094acfcc8a5328f06f9b2958c1166bad5ea2737ba2f08a4816224e3a5fabcd94c96b04441eb47a6366eb1c324e1149dc606f752e372bed497c2695907960876e271b991105b230bca2b58b2419d3011bdd0ccce7fd0debcfe070ccb970c8dc5c3c90cc9fd5e960764784fdeb299656d2c541c516a31e5a88a34196b920bf9c7a91d9423cf2fdc46d22921bb6a28ab41b773f26cbf4278c28df91413890a9a4963c0bcb55196a0cb6d7d0e57826d43e57f5846fc8a11849b563caa5798f6e90a2e7e399c541925b8cba0af203a97ef491e39c2f67e07df98a09af668b98e7a6f53cbacaf976e89d045357b88e7c542076f67)
(br 114
(pk 8 25 0x5787a6691bb4a26cbdd4a6f1b20fba1b19a3ada2273e9fb3809dd33cb1565799ccd524b0707d3e754cfd652bd7e233b0761c2b08d7a69f949bb9a3354e10daf40b39b64520e0d84b84926f0bbeca48879d3f1cc4b9a29c2db5e115790dba12dac7cdf3e40d6c98f6d0b84667e69f8279e0508ebd3e59a738cdea0b21b08b4e6179c6f43b92ea9b867156433caf4a5610bcdfaa7bb89544ea60586ca58f8674b9b9114fd878e4bb64f4c37d52a98125ef41bdd159852e2f0525e274266c27128a6c21bdd65bce6b5f674c7a2df1d0e45fb7b85c2211b44daa6a40f922360db02113785eaa0bc959c2525b38502f2ef48ac2f1b49bce3dcf66834973fa0cd203fdd17fbb75cd68a92ca534ecaf330597a3608d14af22252112ebd4190a28cc14442e6eb1)
(br 103
(pk 5 19 0x31f6a33a113847dc1de763e33a933682bd66abd8464356efd67e7f)
(br 109
(pk 9 26 0x8334a954cb364b2c93484b1e3ecde283af601ad7ac29512268b6df83acd730eb65b3afc8cdea5979b799d1bf9cb289466979b285ec2f5118705cdfee2966a1cebad6bd8452364bcb21b91335ad41071ab12a479bdeeeb25ee7439aa91c2f568360bc3e5f935aa68cc9256b562a11f644a6c2ddcfc4e020d44dfa41d87096be24ecc8f08e89cfee0bb68bfe42acebd7c8645fb9e99e40ed3f052ff34b2c22f36223f60b94c11b980ed2eb4389fbe394d4d23cdec7836227360473bcdf645ee28fbc85e96cd0973df5a5308308b78973f1494db4c7ad44baa37bad09cf3980ea4eb1b112caf51b6093a1c13d3492d537a1354443f75c6e2521bd5d6530de69f911e2e8745f3887656edce984a79fc5a0cd7ce7889b3f9696e3529e2d50df5e2212c2732d41d0f2cb563c22365788b44f17daca4b43fb8e622d139c1cd1da11d992d6df668a5e11bf25fb92d1e415fc38e90b88bf1137cb1233c414178b6493b4d94c71da5aa1292b)
(pk 8 25 0x588dd5236a0c66fd055b99a710d3c61b018587ef186ccddf99fe3e4dcb4385fb88d96266d926c9ec1cd5a506c283e05fd3ae2e4b2fd5e0e9d8cd157acfd6e8707dfaa0c15cc32dd42056b1da0a3307c2efd38f1bc1c26f0368207c285f09c494759d65883b985ca60a82c7ed433f962552eba1d8fadcfb175297e2f4ec8436b55eaa805c24a1544abd3cabf0aea2aeb143b5bb9e71824b3261eb01ed497a4de448a57cb27)))))
(pk 9 32 0xd5a5119cc75296d493fdf6ce42076118e1d6d7b27486e6dee22b0907cc1cce0abdd2dec66cb0a213dbf9d733a595e4acd3e86c0b7a66ade2b1c96418ab75a82ca603bf9f7620b76ac8434b738385afe6e30cb1d2bc9352754b719908dc0e0a12bf1c6e6df97db690def0e0a4cdce78a080e326f0a59d50f72cde7dda4bfc914dce78eb9b2490a1c473a053b9a5aa7d25b395ea57898e273f37e3798fee0d9a8f20cdd7e6405fbbec773f8292d3ba53790c39ce7f736f37d9e6e4d967360ad9a2f684fee5f8dccfd61dd6539b42195fb541dec82bd1dca2a507dfa639fd2dd637cfc1b8ceac5017dc1b7f674b6630599c7366f2e5ceb19e58ff9fb69bd0467ebd45b78d7dcf1216ab492f146e579dd268eaf842da7d192cb357e43125e21568b3fd5198ee56589742edd2a98f0d))))))))))))
(br 165
(pk 0 0 0x0)
(br 138
(br 113
(pk 2 2 0xa636d)
(br 109
(pk 7 35 0x654106975ef195e4e53378e58c736e190a4377b1e31fb66b35c63dedf6136d1d54ac201db76ed887c3aaf1126ab0fcf4ce243133e85e9d8af63ca64e5198826166dddd4e31efe6b6968b0db466ce9efdd26871ee0aba90d3b6c49d5189a4cad61b4a0872265bf2b498e07279685c649481)
(pk 9 40 0x6939bacd95f8b484ff764d31fe2cc94f3c9be8e1fd6d5e0eef2182b1e325fd64f6db2c4d77bb375428d1c4c7da71477f6a98ffb10f69b77718f41170c95902188fef5a3947126c9ae416a866b631e31e4a5d84a205bf7d45d31e8723cf7f67ab545d48e6b3db0daf82c104fdc03ad91e69828cca62d7bb0d0eff47a3014b4f1499ecb102aebddf933f684bcba0735e1bbf38a631e310bce3ee31e10ec7b54b2dba32be95e31898e5a3568d8f9c13bf0fcd542026c7c1ef01c530822629d7957c93df39ae6131a3438b7e72898ff714b4796d26b7f0c8b82d130a0b68f4e28e262464d1c1f5790cd6967b0ba1d4af77d07eb6308cd1ed3b216f3ddce72b2be40ef9abba05beee73781c6273e18237fc48242a76b97ed616ed157513b842bd14e8b1dd8f9090d4a0731c3f73f2399e9dbdc3e411bf2bd2d0900bdfa39640e08dd6cd6d98efd6c5f977bdc876e2cae9f45339f09b87732265b1585dbad518464eea37ba5a042989a096d770385dbaef4b0920562617b25)))
(br 113
(pk 0 0 0x0)
(br 129
(pk 0 0 0x0)
(br 155
(pk 0 0 0x0)
(br 135
(br 166
(br 162
(pk 8 23 0xb718e774104565b47193a94f73bb4a295c82efd5739cef717d02870d6ed3f22df70efa5d67e79d0fea1318e15f3f61b9d9af7457f22ecd2d4ccfcf77e4776f26dce67e16d27363a7f5b057da6db7f18ef27451027735073bfeca4d9ed8648e641b2a6f2168b66a682ce6898663674d1fced694384c6384ecefee71fcee0d29efea538b1da242649dedc7115e28692bbdfbc775b9656a25669a915ee814b73)
(br 176
(pk 7 23 0x17ec741294749ed995c3f14c2b9b7e56fee873bdfd2c7df7b7505b67b94ebc6741f244f7f1b9647f52859f6159baa0ef38da0beee6d023f2aff7416688b3a0773887f6f1b6e28c767edb6b896e741d543b69aa142be74815bb74a543320d9c7ba1736db190fdce370ee8af740874b28264838a6d7251b3526735)
(br 183
(pk 5 19 0x2f40e1dc5d16f51afdeb71905b74845953c20d5ae445b527bfdb9b3ed8eda67)
(br 190
(pk 9 32 0x854da7e71cfd2e2f87ecd6e886bc3a74c59c22932571136b5c0df85481806641cc901b0a958ec8e2bc65cd87e43112b89faa6b98eb31849bf719736d22263b743a6b9dc6394ad52b936f525bafdc527718e14fe2998ed9ee807dff6693099263532793a5b26da4ff03a935f23368d531d5e57531126db631d5e8a4d9fe976d8587415f6839afb11aa01f558e7fb494bbaa52ecd190e82c44d70b8ee31f9b26db1b71922d83a90e8776b9284db088a935d9a6a2089c2e22c32b98ea5211280ba9d57f136c36419ab6e6d26d0c7f1316fabf6ce18eda173fa91a9ead716428a59c8bb1e708629f60e3b8a585fc63851a8e7ef61356f5d682424d90d9c01aae2219532746305ecc4226fa3ef20c069d817454a8a7f66d7807419ab9195eb601e480767639a4b301b9e6baaccbbf9b1663391c27b9a95c3e1b1fb217e406a52db66d7c2e9b319c5cda5c23ba591384c4ae72eafeb70d695c4ae7ef1b79b43308af142b83aa6e73b8fe3ba2a94e6d737)
(pk 7 25 0x16efbd53ac8a15ba5b4b3380e77e735536480a134c63daf53362c154a0648ed9b557e426afdbc674d85a27936552b0c14d6cb3bf481734dac7258389019669a2e762085039dc81452b8163ba3b5fbbd2cde698d4814539bdae7224525)))))
(pk 9 32 0x2901f094cd9289f6da5948114ae8a77a77b1ce21fb344e218c70752eb866949b37f79ae733c52fdcbdd12fc86325b66d385ac085a73a9d793c6ebfef8c25a713fc4eba9bea86723b620f9aa511936e373fd2c9e17d4c1ea4b216f38db5bbef5463321119f728a954e2ef36c8e0e2ddf8fed7148d537e4a950a9d9573b23945cdb1e28ba531361683e10e9fe2245639ae1bc99b231c3ec8e40a7419d535cd531d09cf9e05ae584ff35c2d37d520dfb741f0ffd531c81530b05962eab7d3b5398e8b33deadaf7020f557a2d03b9d3b33c86df31c65efde4d891c89c278a1fbae679649d1028aba0722b5c42c75f88905b708483ec8e146a19ea419ef66bae3ae5eb78cf42fb7f3fc4e2ee6a925bbcdf54a24f912294e9f7b119e0b5bb5f2ebd4a2121f01c6426764d90c5982ce398cf6cca5ee22a69719e847f6419ad1dee5e23ff6486169cd2db13c5f1c811bc7471dd4b90c858e38c149))
(pk 0 0 0x0))))))))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact close_prescribed hq (not_goal hs ha) closedAll.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2.result
