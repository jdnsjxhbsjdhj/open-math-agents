import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Kernel-checked branching certificate. The lane-parallel unit propagation checker on `Nat` bitmasks and its
soundness proof are adapted from the merged `Green14.W_3_15` certificates by Michael Siebert, to 279 cells and
17 blue terms. The reflection step (`foldM`) reverses every lane, so the equal pairs around cell 139 fold. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3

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

private def cellTable : Nat := 0x100055800504001d0f7bdc7c1ed80036c00178f5bd47b1e980041c00390f3bcd000df800421e478cf2bc5000493c2f04001da000f8779dd8001f4003a200037000f5800094000360000b000023aaea400454e9ba4759d13aee81d873cecb9c769cd800701cc72cedb94771c93bee440014a000f700037800154000c0e1b84711c138ae01c66fce3b7c7a1bd80030400150ddb75000a780069c00204dbb6c6e1b5372da4000ea0010a6c9b18004d9b06be000f3000c335ad61ae6ae000a3000b1352d41aa69cd9b4c6f1a580037c003560005b000e6342d01a267e00083000d833ace19e66cd1b35000ad8003599865cccb2d000b48001fc00100c9b24651918005b400294c7b1c6418d32ac640021a001d5000f880082c00060c3b0c6218580008c004420021e609818008740041cbfafc6017d306be400400bdaf461179312bc18a5de000fa5d975800399745ce0008b000c82e2b81725be00171000bb2dab616e5ae00183000a12d2b44001a2000b2599652ceb216a58cc5ac4691618004d40009e001e70002c2baae15e56cafab5000642b2ac4002dcabaad000c48005e95454caaaa5000ba8002f95053e0018b0007729aa614e52ca8a950003b80043c003ee002050000c28aa2400054a1a84519418000d1404fe001e44f93d28e9e1484ee001af0007f2729c13a4de000ba4d935800364001e20019a4c931800281304bc99a5c4d12d80026c001220008c4a9292569440015a0013b000dd8007112448c92a444992124e9012c47ca4a3d000c28006cc00222001b6469192368c11c45e00095000c022a8a11644e00151000bc222884000ae001f90001321a864003c485a15000108007f10841e001150010a8008310440c82a04419012128010e3fe000703f8fd800688fc3ee000b03e8f921e7c1123de00173000d280072c0008e00039000161e2780f23bc799dd0002e1da760f43ac7a9d50004c800348e839c749cd0003680014c0008a001c6388e11c6700e437e001a0378dd8002b8dc36e0015d000711b26c0da35c729ac3d8d523a6a16034e0014d000328001a8d033e0018c338cd1a2664001c20009c328c9196644002fa0019d0007a18a620c630e000cc308c118e604002ce000a7000a417a5e0be2ee00155001038007e8b82de000290000e16a5a0b62ce001f22c8b18000cc0002a0021a2b8ad800890ac2ae002110000b152540aa29c5794d000f714a520b028e00066288a1800708a027e001042789d1724e40018a0008e268991364c0ba25c5f92d000d48001c89424e0007b000898006f09023e0004d0001d11a464003d045915000ed1124408e21c4890c248858004f400108419042108180032c0032c3f8fd0009f8003707c1ec3e8f42007980063c0011200069000fa8007f8741ce001dc1c871800758701bc3a8dc1d86d0ee36400332000ea1a8690d63440012e000e4198658006d4000f0318c5000a30c23006417c338bc1e05d12a2e4002fe000fd000e78001785815c2c8ad0003180076400096001e1001048000785013e00013001098000384c12c26895001010922404e11c2888c148450a62205410c2a88416841800318400fe00157000b507a1e03e0ee000cf000af8006b4003a6001de0d835800144000801986500024062180340bc1b85c0e02d0721640016a0009f000a20521402a09c1584c0e82580030c0032a0016008821046104002a6000b60781d03e0e40010e001b90001f8000bc000780b82c060158007b4000840982405011032084002700781c0680d8005900c02e000b9000cf8006480801c0480c028050360202400c2d80434801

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
    ClosedState (140 - 14) 279 (0x40000120000000000000000000000000000000, 0x200000000000000000000000000000000000000) ∧
    ClosedState (140 - 15) 279 (0x40000110000000000000000000000000000000, 0x400000000000000000000000000000000000000) :=
⟨(br 138
(br 124
(br 157
(br 111
(br 113
(pk 7 21 0x8f5685645495d89642904df6bbcb66d7eadc8edf5a9860aec924ff432e4dcaf26bb568bb98615896072d92813ff56acd5d83c8eb2ad0ac8bb46e5be125fa7819c8e4ea33568630af6acd9a4967de2ee61e93fc398d4da4b8ecb)
(br 183
(pk 8 22 0x1de5da4bbc778633ad24735f2c342ef291332e9e7389397124ad18cb13421d43e861ce646e95b12bce7ff0260a972153c02451f41eb7219cf7e72a57f4ff21886ff68da852e9aaf22772ac52efd014ac48b42fd21a6c6baeff12d7ce3eadcb795015b6bc05b22ef5d079078fa6b9a9fb5eb74aacbccd727ce9712d46261f596354da8db4b6ff9304d74923db4ceb1b48fab2977ec102903963240e4c83e79056c31c5946b3bb108bf050ef35962f8634b90a64d07c4cd769d74fd258f441bf2151eb28a57)
(pk 9 27 0x2123f3407b34cdc6271d19e481f6e2500f897f4971dc5d83f6c08920aab93cfd19af19b76025da5ec9b4db7eff449262781fca43016c9f36e0119139cb5fae0088e84b935f876542636690c6ebb2ed1e44f00b7633a5215ebbc3014770138f12b770bd8e5b42c2c599a7d0cd799a6bdd9772ed7e8645fc8db76af9709c044b82be7fb014b6ac5fdabe5609b52abb64c3a64cf427be49d47d129055debb614e18cd2ea71e94d6afeeba2af7eb73262ee251e80a65f2375a9ce5b47a9e43d3a52055a2393b0c17897057e8a305dae328d08fa0284eaed704eef804f2609d912dde2789d9664420598edb7321fdde081a6e1ba5f6f9df6a59056fb144b0bc6ff0a52d35319e4ebc6fed5944f9d328cf5957822cb7f1d029274c51b90b5c0ec52e50bd8e810df772061f15da7fe57d3c0573881054ab77255bf7e37c6ff932d88dae8135de4d7e5b00b1dc2009180b77c122cae1099acbf68dfea79cf6e7fabcf5577216badda617a046f93ce759439b)))
(br 115
(pk 7 34 0x1f819769f79ae643bb40ad44ec700bfdf2895b90b35a6335797e6e0f3cdecc9a78a3da05291990abde6c32cf111f3671870509303a796437bc43cae14fec7e3df7c58a5bdea8f961ad5a4b6b98055ecd698cd2b447feaa289bfd1788bb24a0961cae19a5)
(br 85
(pk 5 13 0x477783c06bf47ababb21b6ab474072a8f23cdd4e17b4dae25fd)
(pk 9 38 0x1e182e416297f6556db2e300cd9f3aa29ab2f63dc49e7851ec8f3d9937a7c74c329a00a5db5ab65fd98bf9a3323e9e54820cf3e30d2e537ef290c6621fc9ecfdbf6990a1fef254fdae0627c0c227e5b4a75d5d59a1b92dc2bf1b41f2ac70ada60d5b90a9ca6d759438f6cdc4263ffd2fc0af6c2b556c2d476cf7a3cef1f8969f49820991d6a8c36fe9ca536dc5f2eff4a59f8b96ec8665858ee33f5ec535092f6a336981805aa7e9ecc37f6ae9bd0233538051489c87fe42f1d51814952361748ae317bc64cf32079437c54ff7a9dfd81a48ae1b9186f3c9aeb36716e3c9b1190d25a44c920e697a86e1a896aafe9e29e6ed34a1ec1f2ac56b85e8f5ba9f16125c6a76babac75aa1cde420770a08fc4606fd1d13a8d16d56dd2bfa21ec23e24af1b68fafed856b9fdea9bb48f74a921b829ea2ba8d16a35e1ba7c75fdb858ee21759cc705578c81c4601e0ab7aadf405bf15e6ea63595aa86c2905d1448aea53d5468a1b89fa522afdcaf66ad915cd20617a8a4a3852d5a7aad4fee0b5688e5a28e371f48b83e6980d4e5325a77d245b7d67228ea1f22957ae6354490c652f52a7c7a8f25))))
(br 121
(pk 0 0 0x0)
(br 154
(pk 8 23 0x1eb23300a1faa33b4c10bbe4c329adc5aa5083a40a5b1ba4ee3fff759375ce235e59a20d9ceda055f85c7a928f5d97afddc8ddbd6528375789853706f2a0600cdce42eb70dce6bc4e22399f25fb40ab2c75112b8a38bd644dba205191180d7e6dff86e26cb2f5928bd64521a04e406a3b2375b85c2fe20dc905d4e6cf75eb33a89b43c2e6dbf2f5fd406d85f2b723a6e080f94b3716a0f24287710d4c2bfd)
(br 117
(pk 5 24 0xbd6d707deb6aadc5a7275469741b34bd7a65ebb22ba9cfd7bc3909869f22a488ad42e47)
(br 113
(pk 4 7 0x739bbdd8e72d29297)
(br 163
(pk 8 26 0x3765c7bffab2bd6b72f5ee92f337997af5da6421e2fef5a54c8bd61e17a5598c9c953f82a569d797d95dc1956985cbd70ec288d7e4dd28bd777024b9983dbd629aa779ebb614b4fb9905e2f5cda7c7e97bcf3d6ab265eb5da9dae17fe97ac5dcbe0ad5a6ddef0c85ef60dbdc9b30c648b7ac3ce82f691dacdb42e95778cdc2f0d469f2dbf5361b59f90f7bd6a597ad157e6f0f06a947a9f7cb495c275daf5a9633119ec2e3b77a7d65c8098bc79317c1f71fa8c95add363b7183d4b4fb896c45aa38ff5123b7143deb0dd78d553a0d903cd763d919b484ef5a4ace72f96d5785c4617d12bdce4d864739a835f38b54ffa810cf64b3eea53865c7bd21f999b8d22f47)
(pk 9 50 0x17f2e33016cd5777ca1f541e03cc52555d9ec669e50714b63d359d569c9dffe923f1b6941b2e546445c432cb6fcd63d6983c454ad9bd619231cafd1cd51112fdaf756b617d5cad5628f5f2332ab26b0760f1b7bbeb76bbe49b1516ff2d90d0495b1d62f9196aa3dbba52b1abae36e8272d5755a82dc6430f19db4aa19edca32a19c9e5feb8f6a77ac51bd764e8f6531f5aeb76e88acc38d7f71952d46433d88d7a2436df90aaeef919786d70ac263e8ae0d62b1cf64e17a8daab2872bfdf488f3a2b8d4e10f6bb747a8911230dd32c7f71da3801f7ac6c8b85f59a6ab512d54a49c672996c4f6e90d8a3b0bcd6ff5bb4a1c8e2357f12f9cdc238f457275106e2d7adc8073237ad1ed27486af1ba1c464719711cca9f83a837e321bb5904aee10ff3aaf69b5c9c4627bbdbe3f2568b756ec75971119bfd06e72729866ff7aed7e2bcab1c8a43f1738428da4b948a7b199c8f52ea56ea8c65ee2273864dd7ae9c57deb425f8a2372721a8d1ffa2b8f4bf17e0ffd418ae8fbb0169f52b4e0a04bf97289944b1c8ae2421be4e8eaf17)))))))
(br 121
(pk 8 43 0x10d7b9675216bb6d8e235e25b8567628cd2e5b51a4a3426cac47a576a70081e880de6f70bac90c77c1e471bafc0afec3bee2a5807b28d12ebf592da8c266f1f94c4e2e23caccade65358a95faa71df7bd25fb5c3d123fb6f370de6f1e432c80dcbbff728aac0559f74cafdd6a7baf1668c91293721bdd95a240e273dad4267a0790d1ae71ceab7bb2b03081dd23a6d5d79a5c86cabc6ef702f7c2c57e755a85c8ebf39dfd814ec675af3da6c1eb16a80c46bf694bc4f5ba8cceb76334bbe44e7385c8efec0a5a19d4dc73eedb63a8feac5c477c66074badda6b50785d24ded50188d7eab39c8efec0b061b)
(br 115
(br 129
(pk 7 19 0x1913ff5062d068c4138318eba97fe4f9e93e3d30fe9fa848a2b8318bfecd742fdebcaf18caa5c137b8289f85d290b1e9100a435e978c5fdaed4e22f77241887ff516258ae30fbbfb36cc485dd9fd93a9cfd222d699091494da6d3f03)
(br 64
(pk 7 25 0x468c3fd9935d46a424a6f448ca3c864bfb830ed513789ffda432a70d3fb51ab28cd82cff61cd5aff59576cd13d4b44b4ed2da89bcc206184dd1352d56f63ce1d45eeb51eaecdea5a368cdb7e10b8d43ff642e94b3ab589c9ec9f0327e8aed472a1140b2be54fc45095f785bfc7a9b52c4476b30e8faacabe23f513905368734f2acd18a8a8cdf18406f71135b89df)
(br 99
(pk 5 20 0xa7db168fa83538c4a633a7702b6afc87fa0719bfb5cd2e033fbb7)
(br 157
(br 114
(pk 5 11 0x12d10295f4a9b1e665ed66b5539dfee21f959)
(br 94
(pk 8 32 0x4a8376ec0c26a37994c66a5f7ed69acec522e9c43191edecced786aee69a278c3f91aaca7a818148f9f70ca86775164ad9c95c510d6c26c70682199302966b8a7e3dfe59eb18bf1e6ddd13cca94d596d6541f09d3a8c47f443feb1cb63369b5cdef35ab746ea771469e9e7aaa5254ef8b20a7563d8fdbfa8b6aa97fb3bdfae2017f622bf4db1c1ecd3bfe56e3d427a4064a9e9bd125b57d1)
(pk 9 26 0x1fda7eac8dbfff379fe8495ef1fdd58dfde6af0967af449577e2eff6556b447fc6cca59a37cc3fb4ad5888effea7daadf4c9acb4e512dad51ef728ca9e838d94ad17bf79e67a46a1bc347b5d4aa77f6251316715294491f2a3d21bdde1a9c4a8ba31aefd66adc022619c86ca7dc4443dda068f7fa86d510f98fd59dd29a9c30c60161480b6390895b0ac5293083d1990a056a0169b55e7ba930ff7bfd9529dbc4586b8d5886204a6d93687afc6fd5007fc0bba2191468d517fd8cd9f1faf69b19c6fb5e6e3de3f44beaaeb03d93df3f65245ed5cc94f6226f77ad4abbf13e61fed2b44ff184027b7137aac452a09ea90e961c2218aa72acd591dffadd0396da7686efef7dd97e959c3257c33616f059d5b7d59577fb1e234e14d4e61a246633c3835a5c4b7fda967c23d2a0763c3fea0faedc566225b79e7a95ef9f79d9b2d7ec6ed2b2e21df074f299565215fda943f6fad4b786a7448f4b2de4b03)))
(pk 8 28 0x2759f3129a0dee0faf2ac3b7c96c55a6d1f328758865edf501af3befcff00f29cadf1df0c94c1b8096b6801299fa0d1262fa93fe9fa0c67c5a3eb6d0687011efe9903dec3103c5f61d12bffd691fa195f2926c321e33bcc6683b14f23b97877c61f7a34a68cc86e5194bc8b76593f43e9c0fcddfd96cc372b6ca69ed8522652cb07a3be6e5b72a1acd2ffd49866e62aebe94a77bac8677caac77ff5fd8297e05597bb4bea3340ae60e3b59b8573196189d4a49aba3f4d8c565020f5fa0de6335aaed4ec281688b37d4ef0f691ffe8195e8d09914930781d7ef721a1ddea33d8cc076e28ff6f74bd4a1ba3ef71eafc26bbe62073d80d46ef97)))))
(br 78
(pk 0 0 0x0)
(br 169
(pk 8 42 0x6aa544eb3b2af15c858af074bfc7623359c96636c76d5ebab2cd184d1f6568d01914d53f32635fecd265de591c6f9191d89d5d7797e2ecdd2b28318ca9ca3ee217af580d37fa04f39e2affed9591030aed4abffedaa3b359c81c8b172ee5f4b95629b199ec64628f86c237adb6ef7ea1348283f55406bbe618158b2bfdb7484644f3db6bbc442f0f08b308340227bf58ee3858cd4a3b13a522d6aa0c6232db0b86d1f250061e14be87fb7189ed366b5e1642ccdaadb5a90b1302b95206c9fde560319b17e7c23e3a430e56c47ca16b5716dd24eaee64c657a7f4f61fc7dde050bd1ce33becea3a02ffba4f6b7a7)
(br 113
(pk 6 32 0x9294aca6d25a255aff1ba96f3d6a159bc1a5b0ba7c7e0f118d5563a8f779142f13cf60c81a6def1df43feaeae5bf0dcfcfeeef81dfbf5b97a9d64e5ef2a8f92b71)
(br 99
(pk 6 15 0xc74ed53a5c6613ea9fa2eb7038142f05e6171e915c2f2d81d1e18c95add32bffdc4417255eb)
(br 154
(br 103
(pk 8 33 0x14a59c2f312d9bebd3e18cb309ff82e1a6d6385cb618c5709c58a559d7918cd4605f5e3106ee8fc82368f888e1ab1f8c41a6ebf02f315eb250057ae1c7f828ecc4e0d575e7ee896fd4703a5e0fbb8a969f084bbdaa7047db07dd85b3215c2715b250962cde57c90bc137b9184a6e172acfd2b0b1f559cdf5189c2b43bea89f711a05665da1daa5009fb2a71d2d630b79b6d062d188d5956e83ec2f696d1f598b483b659c709c890d7966a7418b5b6661e4e55760d63afcd68f896134711c940e2d9f03b97766172e01ce17ecaae697b1c4aad0da3e47d56da5f59a7c5cb247199ab2a8f88c2eab1d8288d1fea89447c46ac109b0a4de313cfcf57431b88353eb1b95b697cdf2b)
(pk 8 28 0x1b65ed54ba25023089f76d84676ec11db1c651f5eb211119a9425c3c85b5ee4582131f87730c662719d4ea538994682adc5a470236294c2f469856cab0661856f020ae37931087b0a48713574459712c4b2144b14836042f71ae6bad8e27add1c7d824127009b5baddd5d09a5232b719cc35394c3bac50e01fd0cde6b795f7375fb853545c425b10984a617a512e9553b1446dd0bd6e6e160db76275e34bbcdb630b744f0f821dc76811963888cc56ca9551d3e2d47d7ad6e62064632ada8a1ddb6278fa3b1f8b4261b43bf4431752a5edd11e3e226e06654621b376d8776d7e8fa8103aad0e2223dfb052acb217561b11a1c5da15b8b5b767ee9f0cf13f56c053f47f2b))
(pk 9 38 0x3484e0711a3ded04235b1ee24e36579a7be69338f72f0783af656c119c1ef0dc27becafdff50297349362b9f5aeb1c119d629944ee14abcd2e5319a9c34d7b5cc4ebbe49ab50ca73a810d78230bdbcd024524c6777ee7b993bd2a8233bea53199ecde875592b16a5e5610a3dc647a18ccbb81589be6ef2a3bee49cbc2f3dc4b53972618c8ea339ef16a37789d6230a0577c3c69fd9f3fcdc22e5e3384c651ffad27fb495a55a8276567b19078a7b4831ffaa57981b4e971711d46751a9c8627574a6fa93aac5958efee88b3f60a54747b3dc4ffcffdd29eacf70cf04a6cadbae11df5295f6b5d4b71068053e3fb769883dee2874591a79a95b516cd185963515c85662179c120c6fb9bcb67ff784f71cad4b13205148f3723e7c3084665caa58618f17354b67e178334ef71bca8a77865b63b8b94463b9088bdc15e563da64a8791e377b36a6d95a7cf6e3560feed127b2ab8a6c4f52f7453ca413979eeb93138ce42e2c289ecdd733434db6e17fe8280399a6a107a3dfb047b8b3f4660fcacbbab3775d5a1945376344277c309d0efa9fba5e47cfad47fb42f47)))))))))
(br 135
(br 124
(br 154
(br 117
(pk 7 25 0xb6e2c2935accd5875e9c64b3dee9790cd68752b552ebf90a4193a53ca1f37c5b716a976dbd365562cbf46a4382ab456be71559e86b6d7bd9009befd4fb5f22b4f081e14ff4675fc5a9b1dee902cfff18e33c434af6a863c1494ba6c77ba0a958915e05593261)
(br 112
(br 156
(pk 7 25 0x66ca5c0a4985e97c19b2977eaff8ead517c932482f10da5e3b0bdeeab359e864cc7b90d5a6f4eeabdd09faa17b3444d73e2fec97edb4bd8e0558d5af70a9e9ea4de98cc85aacda510cd694b5444dd92571be17ffb49b7949b95)
(pk 9 29 0xd54f9a6d534c35fd066bf5514b2339f20bab3750c2fbf0789f83297c97e5b79947f76d0251410c97ffacd454b9c76d5617be71c20b566de7a6fa80b7c87700b34852edb4f8ce337eed2145762d2fb0af352a6db4859ac521899fa573889cdb659e0cdad8e179fa862a07bf7fcdb137e669eea8c3860befaac55e356ddf887fa5f41eab4b90a33a7c267a3567ccf510bd025a3ce8b8d5e42322d09bea0130d4ac719e484406995b708146aff28a2908a264db33e77d495956fe5ccc4f0bc3513b6864cf1c9763b0c35edf19a4d6af13caa948ced502837f4571acf49dcdb315164bbd44fcbd5cde664ba284dfb447a17c1097db1e95e023e90a44226f30bd8f1627d2b340ce8990bf4c15ddb075331384d5687a217867fe3d66c93849e61da6d541f93e5a627a0806c9b619d115b4768ae451e97266187826bf7ea05659e07abdbaf0f6db507dbebfc9eb27c8a6515c6fa07e8c0a42b59d2f8d57e4569975ab387e4927a4fb5827a5fb442f2df7))
(br 167
(pk 9 32 0x22413e08648907f564f7e30befc850890c4b5943bcf43e9e57537c1cceeb2596f97fa305a6870befcbb9b3598e0f43bdc85d58b18472bf151fa8a152ebeea22b088757184d50ad2d3c85e260160c922c72996fcd6b30bcdf21a1d3630e58216fe2daa0d07d58bfa217ff8b60eab385f76ddca29582fc7386772ecb6b10f2e1aaeddc1f9a5fa13842f132fe79072660a640bf8648e4b4dbbf85bbf09e0b0e1735fd75bc9acc6439adb2c4f442f4eeab012cdacabaed70cd64479ea36dad8f5be11b3ee892fe6c6db9385ac86895f8a98e0128f775421e896cd7ee0f21476a58b47a43392eead25366f85ffe4482b7e2b8890cd6d500aac1cd58565ed85aa0135bd53b9beff30cf86120dfebe69aec72b989e534c7d7cdeddc2f3580487b116eacb17a95657004c7721a612ad8e73ba0afe82f35d127e097e329e40aa5034882fc76142da2f3d145fc1d524fff1)
(pk 7 29 0x448b44cd721dc33a628b6a2fe9b66c7a1b3de1cf76d86ce50e9dd36433e4debe618b4a6198a8790e1543117ef8528b7d12a52eefd5614ab705561521426bfd531c2a61045edbb931965b0a661dd7642a96b26f2e4da66190c2a2d2daadaa1e30e94bcf72abcd0e1b6be1555b3cd292428d4262267a966f6aa5ea54d9ace4611e90d7e956beabff))))
(br 160
(br 99
(pk 7 26 0x45ec7f1f9158e1182d752d56a797219b7aa4798493041f9993df53a0cbb796e0e55f10c2e295426d9153ecb24c0a075536eba6d90b69bd2ac2b74f630d8c054fa09552ab71b12ff76a8c2425547fc8d5a6fd)
(br 167
(pk 9 30 0x17e02c54d81497a311321d3df2f6d757face87598ff3a6ad7c00de9f876ac6288eda1d56354fb58bd3fb79b73b83f8088317b6ff07552cdeab1dbfa225f1cc23768adde788a4480bcf1399211fd2834d02d179e11bd3fa2427ff0e1a95b430b6e3a77299d8b60054a748a255663fba1c0111bf55066f44eb9970c7eb3229fc9782f61d85e8cacceedb0a29b0eb3d16be309ef3ba24f743b58768a37efc3f259e436d2a02f31e9a5f9ecb60219825347eff59c58916f7f6dee3eb59ef85a2437aabfd1ef89c1d9152b31b14b6271fa1d578e87c5b1fdd422958df9e4c7e131d4d4bcf7641d976beab0fffe3092e0a6f1290d1200dfac9550efd7a8760d00b84aafd628bc22a29496c7e0d0ad04a2d6977f85eab07b4490e2ef52faac7e7a8aecb455d4fd4235a1d563f1868c3205f3cb2deb308cff1045c56ec759ce36775b4c7c5029b5baf722db74b04da71bd1dbfe6c32f67aea82fd3)
(br 117
(pk 6 17 0x17ad5184327f3563daf9bef738a5ce936f3f84456be570167c0d8cf11fd0295708696e32adff014d4b29f5bd886af365e91c201b70db8b55b6cb7eb4c0a97aca1)
(br 112
(pk 9 30 0x2d3217c88bfd7ee9f99bc26343d158c7ea2ee96e0592f4625868fda2f56154a1dd5114ddb78251f3c97b767cd283b48452bcceaacde17b8ff9396edd3146293ed9b58edbf307509db7020e627f9089a8f3e5f493f0e25f6f0ab3442ff73f47d1da527ebdfcc27b1814f3a561422d159615aa3b63ee9fbfe13a140fd4a2517b9e7fa5bbd8fa43fb66aca92b2f27b1014c24106b16fd59d654be25aea58aff4ab446885ea3379090c3a6fdd3f8b63faac86e53f41159a2750ec75587f3796de7a7c8aa76fa24864bc13ff556e19590efcd2945faf64e179c2b3c4fc1647fa26a0e9efcd62a74befab185e4e810ad12ad61486dd52a8c8b8287558973aa5614bf4bac4386949540bb67fd5a1cd7ee1df3cb3c4613d31c8244055292a1d3524f6c5b4525e0964c8ec79a7f6c043bf2229f895db3f83fadb788bf7ab0fe9f19c650e3516fddac871fcf7bfc2d1448a2f97195b4934beae8fde7d9144f502ac675c6557573219bd2ed30cf9e898b41e202a13888bd8351fc387457e49b4c64f69571187fcb2e26382a5754e22f9b)
(pk 8 25 0xd5374642f2131fcd6eb12259821fa0ea9bde790748d7ca765f8b5366b191fd7308d13d5ec009da557e05cb20c7aac83ee41e11ec2fe2127b6b9a956602de658db98f632125eb1bd83fb2b73b79e3f68f09476a54db0fe7e0a58bcd8fc46c316cc9e68add8524407052cdf9678896f3d3e877baac9f79ede7a1f846883aa3de7b69bdc2f94fa1deec555a57fc3cdee0255fe55d25fb7443fc10ffb51e1e7d5f6c14f3cecfaee947fc6bd70fef97b20ea87f6958a7e54dd3ea7fb7076ddf33d984ff432e13a0c970bc9321db18402f958bfcf6b2fd553ad3)))))
(br 163
(br 117
(pk 7 18 0x1be143acb4d7a97adc64df44bbcb3c40e226cff4cb6d2ee25efe87fcb34d981c458f0ff648f1b2caf61cd20701f5596744bd5c36d225afd8ef79a436bdf78236e0ae1a7977ae607138cc1e9b193b1750f7eb3ce261)
(br 112
(br 155
(pk 6 16 0x5119cccaadaa687331fea186bb99bbb8e2a6cd8b9a13f98ef4d35c661d4f718604bf3b3dcf3d2e21e5187)
(pk 9 30 0x534cabde61a3b0df45c722f77615674ee27f1f6c4fdcff188be2f70f38b6dea22b8b8c1e571ee1a2d29a7a87a9371b4c903cf3261e21af187557761924c4fdd5b9ee1e3f19cf40dd32fcfea72db566cd32ee6dadd08f511b999add4db0afd099be3d5c58a71fd0794b65149b4eee5db16cfcf73d0b7ef24a5639be7f8237884fec759d5d52d645babab6c792592cfbb5d769dc4c2de4ad97d5ded8ff768b3fed8ce5df9932ebab585574f3e962d2ba2622f6e49574ca8b13d9659d3dc923ba55a2d575bab2a797cb2bb22dae6be957467699bd46134959fdc3a5a6a1a85792a7259e63ab71bd6c2625aae0d53df8bb2232576ca9d7e2a24edc12fc169d227a6296d96230e5b845bc3fc96146a1543a2c367e5d986ad16b754e01b77eea7db1e8ca8c7e6fab35c92679a1118b76b2dd1be84535b931eb38632fad16f0c573c3825f54b5b4eeb39970e1d3d3ddbc2a3c337adaba3500fc145844e8ed4b1edf844fd573e110e8ccbb19df9675fa5eae9125c3c9bb3ee209983c778e1eb7fb4f745ae66a5992a31faad14169d69abaa70e8e60eaa31f90a1f8d1))
(br 167
(pk 8 21 0x3b45c6bf0ea97b8506a51d5cc3f9f87fc627cb8475598c1d973df6f1c41e38ecf551984d5410af128866f7114d8e996631feae6c2dd528fe8307a898e76821d9fa0b6f38e5ee15cce10f4f3ee0793cd875f1d8c88a1dd7d56a27e5109fee8ca5d7543fe23cdb78cc266a6cdf516beef36c56e23219308ef1c12b0f1913dbbfbb8bbc614bc7fabdd9bb9ba1ffa03f6c64617eb2c4ee746177a7dc9eab9aa830f1d3)
(br 102
(pk 9 24 0x298ce3b5166e38b484bbdd658df0347f5586ec80fde7ab2dc4fcb763ea98e63ddd74cd51d258ff45fdba1c5dc765c9a0b4d9bd96a2cf0fc6f71e9112efd16ab7747977c536643f908fcabdcf84b7ee1b3943ef508dfb2e881c8be2ddc4f3de3cd72e6f3bbe30fe761c7cf5fcbfbc19f3f541ef11cf1984278cabbba1c984a6ef575aa3a6b8c6565bad7b72dc4f575de413207716a8c208dcdc40ea2709f8edaabf721ef73723fb0cb992dbb8e708f7ecb6d4b10a496fac7a6f78c25b089fdc5966ed8f4cb9a5c292c7187ba6eed864b932a8b577ee06fddaf84c766d911fb2c0e4ef8f44976dc3e007e5e8944ed632a86d8e5347d9361593dd8e113fbb0b6cc3f327bc3f364db1c5acf28946772da3c32cf79fde5125fbc37c4b9b1f54db79e325555cbb5346a25acc8a33fd0f)
(pk 8 33 0x6d7eb1cfdcb4543b6c4e0665d150e45a4722aab6a839f74ac78781fdea503e89be074bdaa8ad2b3115ef64ef02c1994b8d64d4bb1f8ffb625ccbdc9c9dc9639fd24c3b346fbf822c7ee870aaad7edb3bc0fa5e9e4c9896276a8f7974f23f590a913bd56728b36fdf7d1154eaa38dd95c6b3e5f84454c21b6a71fc158cde29eedc5150ed7dfa1eab185ea28fba4afd2f6be4f98482d7fbd0e3f7e861ab1fcf41cf0fb90ad7c7f18556186fc6c23c548a6565f56286744361a1160b3c3f9ea921fe773b)))))
(br 166
(br 112
(br 114
(pk 7 25 0x4e66af5de3a9cf54a4df65845dfb3d8eaf15da6a7326599d6ee319fb46792a243521ab46762c10ac7eab0355ada23aa3d9afba335797e5a41dae55c33d52ab6111d3d99fee6a8783a45c54b558337be82ab8b1fb143af76299e3f33ab5641e13a9cbb0699b941f8e5f905c5e984e07fbabf6d1)
(br 92
(pk 5 17 0x5ffbb489444df5d99edaafbf07b4cbf6fb148b25358f4d48be25b19d4e03ecd)
(br 66
(pk 7 25 0x82dfedb17e1da31611153d93a255a690edf889ec4c8b4319615225adb2d22953a436bb8c23059547a27a521b0f064e90f687a1352d2f1990cce51078ac2f0e928445dd18b03ee608d12d2a8ce1989894875e7be984a010bdc615b6c7aaf6d308df691a575d12b5965a168084fae7aedb6a5233a24dbff69bdc616b19674a21e1790d12dad312abcfd4611d5)
(pk 9 39 0xa30936694e15c767abdc61d2b8026738ed8133a6162e883e0f847fc4b1eb746e8fcb6b76ab4afd8fb60f6680f894594cd3b84f596283c1f81fa20faf595c6b758df57c92b63955ca330d86777c8ab4850982d03fee0ce8c58932beec4fd1f388ba2e57b90ab77d45b620ce887acaab71df6c5fac41fb7ae20f9ebddc57e4286c00ddecf58c2bfd8e1ebdb1dc8ca475589547bb18ae6deb938cb4f21b5fb8c65656e52cae3f239a7fabcc50fd50c7dbaf309d09799a5417d29614a35fb6dab18ae30b4c5a0f0bc4a3d53f861d1e4ced1168bba770ad461dbf786a581f635385eb38947add97c513abb2580cb446f85116dcc8acb5a1f2e7c57552ce2059175a892e7a76c321e79e381e33114e95d794db3ddf8fc616a8ae17a8c54153dc9d16e24592844fc2b51bc30fc87154b1eb3f7d))))
(br 155
(pk 5 16 0x51f33dadc7bcd216ee1278ea779d8cb74aca2fa8091948a5535cc867d317727)
(pk 9 35 0xf5381ef609ce522d222ee99312d9ac70f0e6435fa5e63d94ab68f63de392b1699337c01837f8960ca27b75b42f07d7dd8f33a645d9cb5d3c9bf5e1cd9af97d49581dca7b7180af4dd8781e6649a9c0f956d5503c66ae72885c9ef4cff79ecd4aaad16ae84fafbbcd6337c9d58908f7db6e90832abc3c6aa32284c13f7a9e08f9271cc37cecbc339c84da4b6babdc7f41bf69bebcb55d5ab2c71ee168c5e152ebd14270e1b8a96cd2770f3348a4266879b65a5ce0ff0be4271cce86fae14f27f2283a9c33bbdd7e742683961d2af7e6a0b4ed938c6715a9c6be1572bf8f21d07f3df396eb2c7e15bbd4bafdb6951bddaeed6644e3b688f62ece874cde5e20b59ae119ce93a1f0f3765e39335598f7e416f8d572a5e82bfe3b52a11c527a4ac0263281db505de6fa85db3d5baaea2dae4ea63998ce36c1e4ea97a2d7e4405ab5c20b49ccc7ae69a99bc674ef7137d7e3fb151806dd81c7e4ea353b4fcf17379eef575c6dad719d5a74fe0e99d986a8b23abddc8750aae886a93ac90c8a56213f1b6908c2744f559cdba2455ff1b34964e836aa07ddb5f17266596af25)))
(br 168
(pk 5 11 0x799fc3f326ed92119c3fc5907c8b7e6d8216e5acc2def)
(br 116
(pk 9 32 0x1732ee5dde3b7fa8c7af3c7ed7c4b0da5525a443f2e37cdb330d6cbb861efdc3e101e47fc233c8d6766dcba56ec37d0a5bcd74bccb6d780f97d2b2699dc4ba56ed249609d2677678df1b076bb115cd7ce5b270eebcc2cb99662dcce53c8e43c3671952f2239af25d737be1ae9f309d5fba1dabc3657ac489e78ccb9af8792f35db384327ead452d3a5d9a4b4f7d5d6ebfc6586ffb8db77d0aa2d65dbaf615f2aeb482735f3592110b3c2236ad3a2ed16cf6f0bd04002df19f7342ad3aa31e8b44b09a09afdc6ff3c6b01e444e757310ed02ef4b3a5aaeac896b65bcb87a3301a660ff70ffe4014bf0ab4f76155d4586ffc6156d8beda327d2e1d91e7969862df2ed8c751fbcc4eb232ce4c7d078f5c7ba1ddf5528ce6da133d0648575789c66db951086ad3ef7f7a0bbf5ee5078c986a519c67b60179ec732f48967a9bc6b97be565e4df5b6ab52a67aca42e17b9db3)
(br 189
(pk 6 20 0x1ed70cb43faf35ac86cbbe386abef4190be4db1eb539665c399c833879c86c1a0151b3c6783ef43b8e81)
(br 111
(br 184
(pk 6 20 0x3e417c7d366f6c1e46533d2f8d67a272aee6078eef3c8565048a69977785aab778ce133df63b3486ec2ab3)
(pk 9 30 0xc3bb6e9ec670274854184d05acd7ea519d8ed75cc9714d07b3c8509b8566a5276d212093eff138b4b7a34f3b6f3d8e64df5f79935952f86315c6741f39458d48a3ffbde7975aba2ce6fc45da32e09e9accbab09a79385be098add92ecd4f2a379e4559a9525064b097f0b2d570e627f2cdfb86ff3932dea9e41f766d96957da7a697664ed79b6bb55d4a7b4182fae6339c21ec72159b6fc89797e746a134eeb38e9a8f3765d916757efad674ee2d8999a5f3feca0aeb68a4bf2cdb158f41a2942f0684f5c5b0e72f040125f5dfe5354a4e2d8b717561ffb73ed62163c3801d76e89cdb2e13dd991b68648cdda56b176cdb22578e60af3f7e1d619ae3319dd36c9c3a8a2281ec29d3d8567f89b49aeecb48b0effa0575069be1586724430eab336fd6e5d97e775cbb826b93b3ef46b8788adb1b77a17cda9bbb439685a9799497274177acec81aded787bf70cbf112b4b6c713c58084c67ac0e725355d77bfc2f59c065af0f1b59abd45d7c7916c567fb59c306d37607fc8459ddc2d2925b59be40f04bbb2de384ea2c67e5b6bcf07ab42b519bc07ab7f9576581de7bfd56832151b1d4a33c9779c9ad665dc11b))
(pk 7 20 0x6588aca0b35b607ffa5ea72ce9ef359caacef3bd5e6f4a90b342f3953aaefc275956b15c216ed7c81ce5165d0e111501e33b67b138aebb0facbedca915b46721bd79a1cb57e6df1412147d519bd56920f21598cedaa71b6380f3a011161be230d8e427beab51a9d26f4bd2d29e0d90edcc39a0c66cf)))))))))
(br 118
(br 154
(pk 9 27 0x20e08c7594bc72bfaf8214c24151441af591196d1a0f437280054efc07c2faf3241193f02454db2d2097ee4b6091683c2ac50bf0aff155468d8217b6c1a92168481c9d2f1e88acf21d0c134397ab603a2f128d0e16a2a9662c68131ec33cdc8af5ed948cbd322ca2db7de88c8633e1c2a5f5c259e3c0e10a07458263c1d910cdfa42db328801ecb78b4c5442502b14db346466af5d85e83bf1474426cd2ecc5c40c6fd1433c681d656d8f5a41373044557969a48a642f1c7060c0901da608b42f0f03f61fd03c1cc31330ad63408fa0566b6d4a9b211d8c94d07d7a991368ae130390c6aa30ab17d854bdb6bb168f47eff28c8c942d7e90e38d8a50217805654a9b9793618bffb052997b1cde64b3977e0530c8245c4324287a7ee3f1439bc26055185b7a2a0ca5e6f88c958142663fd454025b21e5597652081716bcfd63ff84dd7ac833369571a8d64146b0e23256bd06928655e8d4795524c74a88c94e3658a7222621284417940e6db6b344a0559d261)
(br 160
(br 137
(pk 7 24 0x355b834875128aed65c50ede45129b5393f7a591d79321f30ac6505361612264d4ebd439f944fe21ee1b89938d10f46bc7a0ee0d5e868f20c94b735e1db6a704a35f2e24ac7f56abc8c22a601ec92b55)
(br 117
(pk 4 6 0x176056d8769308ec0523)
(br 162
(pk 7 19 0xa629cab4a03f98d84f63316d8a66a1dfd2fd3f5e7b0bc8a5455da63ebb483b8297ad7a20d8e4892afd2d88bcc6b7e4ae90ac7a550bc22d2465faca0b68eb1427950db7d0bd1b7a6d8eadc14d25b8886da6fd2a867f)
(br 167
(pk 8 24 0x322ccf504bd469049ffd45a22dff5c910471d545122423f68de94dc2892211bf7112d14de725559869461c11fd07f65a28d4a9198e235b95506c822bf29f985f6308f68e427a232d7016db5950ed847e58c7e46767e9772acb5eb5c95adcb276221798437efc2f3951478955112c02ff37e34b62782513a5f8e5e71b66787641321919ff8a2f50473b74446b1912344611bcefc2f427f288c5db29915d50ebf52b0a4558c85c53eb705)
(pk 9 34 0x1fd162abb94c8a42b1ae6551aa95367b1e944c5c2873fc37d1d2b62db262d86a7c0ebf0fe3663d91fda4b872f2dffc534dbc76bddf659098f6331deced367fc6be43b14d4f8c68dd862629be87c71b13f46772df841614ffe8df4321c85217086ebb8c507ddcb2bf37e3c51310101d44141dd132418bc6f1e91864f6c53f6dc0aa5b995489453ba6c37d6d4b3f4385e1116522bfa2d274c9882dcad2ad11099fc8c3183e099fe3fafda4eb8465ca5943db09d8a233d3cc276d5d988632a21c9ec816c6825b984cb0af3447655193dbe47be6cb7d405ac6428243311842f9f0f33b456eb198a36a76d4aa0a24848617fe86291a2b3875bf1a1855b3137c0a4370944eadc41a3fa534b7b98df3f677c70bc468b7a1471485379fa03ad172e28156521bd2bcc080e7a5dcf9105f02da28246e6da30f139)))))
(br 163
(br 156
(pk 6 16 0x369bbc69b72926924233c8dc44dde968464a36b91c76c3afd965fdd9bd6eb18f4788dca4a944afab491b6e58cd8c9264306590726c0f2a1b)
(pk 9 28 0x2d83ce4f7c13a34f4d3b454e1e6cb09ef210743f5c09a51e7af7a37867139eff7adca6bb0db757ebda70dafc9d5243d60cae1694783a9d4bdba1d7be11af22b9694e0929fbcaa9b216b84e5a1d5edb97f751ccf503ac52d293b602cb505a5e55638ce533bc24de8f58c84d451bb83b21d332c6bb0e878cd8f5e2f45a7a86ca765055e33a326c94079b75ce9eaba8352a07c181e8514d11a98d70f27089920d3906dd3313f2f352be8c837a39ff28c65fe4a12f78a6fa884e8775c6a71999652b0903d765a3948ae66ee3a0ca68b5b4f3efb729dae832dc9c659ffa1e6bd2a914dac6a519da58ee3b24259531be8c3bfecd57b5c669789506893b06c4783d3695725d5ea6f4ee2779e5b1542524370432e3087145dccbfa2b80d1b12b22da7e1e7ee38449dde0dca9bc324b32dfe6f77ad8bb73a432cfc88768d490db7966ccfabcd2f7196f6cb2b486cb6e4b713b5c572d8575f441b19849d0a8a2bb82b379908d4930d46efc6de584d464add918df4e81ede2144bfcd55d169bbe799e3d3fc352ddb04ec43a36828d0888d9633bfc369559923cccc243bfb7a7f))
(br 166
(br 119
(pk 8 36 0xf22c5517d3ca542d0dbbf346b34db42885b12eefc669feb97ef35b9987e2d47c19c78422df5980ea6068ac5f9395c313cff26ef821bf4441954cf4aa349eeca606999c9777e7a8562bb851e6a0b43d452f01e5a53e26f85e7a8ae958d70f427413c16394c5ab28aeda23d66727786888794c3a8533c57e22ca1e8635e89a9b5bebaa28a25127298b462bb28f9e113d4146a1f3d51e7538615ab4575d57e7f11a08ea5a3fe59459ec737d9dc42dfa653ab3915d43bc5b506f4bbe47afc9d963537d2635d47f232fce7fc3fc4818e3b8c667a8d5e1adefc7f7985e5335c66f95b83d77df59555ac57094d1e17d650fe4672198454ce9b444a689450917a468c61)
(br 112
(pk 8 32 0x2d3f146fc8c27ce7e757519da685b5718824233308e652236cb6257ecf52dd0c43b3a965fd19262bb6bc32143f1be918fefc7a423a7f044fe2f412bd1a3ad249b956e5fbd9849f04a08cde190e9c113a33ac99eceae363954123119afdab4934151bc37d62bacea76d69185c714bf09a0a34758a3f538d6545b19ec537d672d029448aea5997c4231aad19cdf5752d8ae49a550a16a197e8d4eebf6499ea955690cabf18211233cd3e64ccf34d0f58d58e3215b5eca5dd19c76a282f25)
(br 105
(pk 7 21 0xb227c4550799e1380f65b417e8824179fc573ab2b5f8b2caa0d298fe979be955bc7a240af8844e9667f47956bc67a25a50c1fd955e39533b930708a2887a4b2848ff8e0cd4b43710ae9319dbf0045a7b72a8ae6efa30894da51aef5bb61188cc95acdae45cea6d16a8c9405fbf19bbc752a2d5b99ed261)
(br 98
(pk 8 29 0x3398b964ee7f6db690a5be8aeff36f79ec052f55c301da69932d9beb8d15decb53926b31facf053e4303bccb6958f16908546a0991e5b298c8938c70f15ccfbb2081f76672ef892f410ad774407350b4a28bde09d767f423743cf57119511fd1fae751223d76fad6570cc9dfa8b1403e44850bc9687f430ead8a5c7cf874d43f8a8bf3a07c119786e3ef28eb9c60f256c75c33262b854851168f1af2ec7ecb2d85eff15c450f16d188a5f8e63e096ce3d735ce8fe19f99af850c4aee2127f932a0beb59c0e3f4aadc64aaa38f1685494a27145cea25e7b16a8c4ac52ad791d57622837290b899ed261)
(pk 8 33 0x3c7f01fdf441790dc32f410b6fc9d532aca35099eaff578cd1e5f5d1412296c3abf0715d124353b850617938270f8f28b48ff461f945657355d1297b85caade28f21b7729a8caae3cea0fc9d9e30831c72893bdfbcd4615bbcbf79cf97e5b5e0bdae3094c8aaf16a888316147b7757905abd63709540466419651e8c4aaff070fe065b2955cb5cc745410f2195ff584e43e315f46fc510167dd82f5105fde64e9442d2cb4462ff4128a290a742d3fadd4e17ad8a24e074158c662ad9b6116ace4330d46187ca4359b8d7595546e54e17e92893e5a2a039e7657790d4e1d2d190bc2b44afd660ce8b04833090bc4b720ca38a7eb3b5d12b3cea4453aa8f3bf5103e350bc248925)))))
(br 137
(pk 5 14 0x3f0a98aec76c76f2297bb4dbfe8d5972a9d5ad207)
(br 116
(pk 8 26 0x51e2f9643f7795d66db3907e934cca0be7439cb1b1a72e5f2d0573a7a5f88cfafa98e6702508865495832bc3662078f60862094aa08f5634b0e439a5e3d214484cec3609d71fe0fc3287acada97a1f37c461b3a895d57eb25916e90a822c56635786c3fdb418cd07d1ac73a37d2cd7b13263fcfcd42f448557e4f76046b1270650e6b28ce42c73ada97f29f59ca257eb9a6c46b2acc859e110d48482c2442260ac92b6548c64dbe4e19f9be8ff141fc952d7ced76d58afc87943791b941eb15ba96c50a95c31678b7fe1100994b8ea61a0fad90b95ba04f9e9fb33dbf482b945fbf659190a32955fb589ea311ab15fe11133d13bb7c116e340f7f8d85e097a4f3c94c952cde678c8cdf5910ae468d179317fd2a179dbd)
(pk 9 28 0x1d19e33cd752d7b749c4d96d90b47331296c4842d17a82ebce40ed2b21d1d879894b62c7af2175bd310a81c05b34baca56283e832171df8b10796d1215d7e20ec3c4f4e416d7119cafda536077283df242978af1cebc9983f3a15a345e9d2d165afd735d1272ff588fcc8e74a8c451d58a8c4617ace3f7fb5c0ed2b63fdbccf58a9c5a07bf26d851953c10fc5bb619c56ec33c9d8ebf4f233f318b8674df3f2f65e43d8adc52e383965577e2a77fa8cc58213accd98a6672577ba8d8263a09c6cb50a36ef4670905f5cc1c31bd7e623f11bb2ed2a8ea5da5f7319cbbdb62f90a1d821351b1c3bb54e4e5d9e78ed3f6870de9bbbc73128d0977730792f3f716dac6bc07b2f4fda1c74d663316b0b8d8b5e1be5eb9b8e343bdb53b8d79177b42f87463f21bf4b1d46b3a0a240e452130d4e1343854878d7d4e57ecf1a4e91867b8a0dd89cbeb6a9c26b38542d452150ebf1bf2a7bb201de7afc2d316149d412154e955d466a344bfc6c539684f78272db3)))))))
(br 96
(pk 0 0 0x0)
(br 112
(br 154
(br 156
(pk 8 34 0xbe64dbdabf865647bf5359544a19330bd7313c7694b6c5b5e0d36acb1e7ce3810cdd67d53aee83305f3ebb705ca2d01368955d16ac71425d37c9139a61965c649a0b47d296ee4eae55cc02579913da681f32101a6e9135cf88daac2b356485c4015b04abfddff62a3f2e6e84d0e23710956e4854168a822155d62b96c0a8f997188ebc5fcf52e23168ae6386d90ce9908e5823b798b52e42ad47dc21b590bc94c327ce24bff36728cafc62d7ed84ab662c7e947eb4c02f37c99a52f26baafe2ba5c842acd59d25795f2f25ec9cb9afd21015facd49ca95e27e0a357530de606adbddab7e199dd5d0048a483daf66a0b19e39e78aff118942519e2596dd21789532e3e531)
(br 111
(br 109
(pk 8 22 0x5957cf99e46a8b85a60d2dd593ed23311c59444642d29fe6a468991532853977273d413cfaba7f89dea19feb4cdb09a213f184e263d69404c591a650be093293f1be671824443f6b395633db0cd0a7ea2847659a31099574ad31aa65c291a55782b390aff79355a9cdb18dfcdf4ca4257ea9444c05a51197927c119f9c32ff046fa2bfd3284dbc9f40d133d5e28cffd4b3f1bcf6c297cde17c120919be4fea84de6ab52b4dd4313fcb6abbf4df442f6a91b5611b388cb4029e4c9d467d0fa65168dedf518de261593e45a6877f88d4a8b3d)
(pk 8 31 0x20859f4bdf195789dbe99e0d130da1d566aff9fe1786e4905567a59e2cd2ab1eb56ea27cb489b770d055ef0d5dc0a018d128341ad9dea699e47a89a7734b7c3d2720aae2df591a6d45986355d5e18340a2743b1688d946875595c3f68ed6b1449ffc82fd695c30da7715c889fa2647f9ad96055c3469862242c39084e485fc23581e26428e18bda67afa692152eaf79aea01491913aac362bd280fdaaec55fe8cf9861580346995e793f1a42bcd16ab22ff445fe9ac850ac1be1946df52bfc4ab61109f2d387f5c6b69dd3ca8c44462dec2618168b545ba5452eaff36a146a20fad8c4d6d2d555b8d2c28f28217a7737e7cc502c0a47f90a67a949e8c5b33f3934ca4fb4898f45b8b6f))
(br 101
(pk 7 19 0x52ab422e2885d2979ad123b7f8ced1b63b193d49485637facb754a0a231a413b465c505ba3f45a95bc7fa24c57f4bc7ad3abc7194103d3e8a699503c14ff3f326217f5b618e8a9f458ecf5c525219ac416de26b7fd58628ba51071dbe7e91ad86d9f55938144618a292b468547a5a0d4091518b78df2ad27d7f4afab6dae64371bf)
(br 91
(pk 8 25 0x1ac7151c511c134c91e89209a2e2c69a70a45b99431320becad847e0c60cf9168706a5f1aab45b1f84f163361a6cd32919c648a3d4fa7721be5bc8b046d262de3203e1fb4ca42a7c2f1aa37cc6f4f81d431b28d4fabc6f51d75fef92166a9c124e37998fb8c0ad85e78254a678d42b1fa2dbd046f9dc07db63d47c86e2230befcd30499e2a3883c9c7ebf02a057e0f9d1a9fb596983d4a3d71311f5651fbe4aec7cd744465107b88a887006353e3f0a88e881e7649055f8ced8bf7fac48a466230a84d02aed115c13a42f2d2fc3f19a9d12152362855cd6fd32962262d878ac28a01f7cc7c336b0b66a644caf7c8a5291896c015f9becb710ac7c861891be445ae81432cf23ffea736c3cb4db10efc242ffd)
(pk 8 26 0xa56df31476a949c6ffaa6555a6c8295835453f7e69e26392988bfc7af288b78e1e79d89e67d1b7850897c04c293cb843919ae0898b39890c46250a90e4ed203e1b38efc5f989aed8f7c844a273225679d1374ce982328f131614926354faad630a8c8ee3e31db6a2427bfe6e30536ce25b59c7f0463c481f0eea59f52de99444667a963d0c50c0ada19d8d65e6db10ccbfc2fbf16d1ae31f3151af9416e90da431bf5fb068c80f9ad8eaf1f56269c7db756228c4a3560f0481426b2c3fd)))))
(br 163
(br 169
(br 97
(pk 6 17 0x59349d1e8cc8a92897faaed35cc841b161562b161c7abb4594d40b6c2c292cd190a86d12bf1991)
(br 116
(pk 7 23 0x5bad9f8bca49fbfd5e45afac6a1dd27145bf0cb749db36e2504f30b4ebdd32b6cf7c3b6fa43f150fcf45bc48ac246490cb7d743a15b10fd5db22c90b7849131a0a8de19f704b6c262283a477c5e41adfc67e1807e96ff3fcfd1a41428f6fcf75bbfcbf951b)
(br 79
(pk 1 0 0xcb)
(br 179
(pk 6 19 0x37b70e654d228fcde33d6ad629b767416d32075cdb0f0751be466dcbc33e6378468a42d3798f45b8d7f8de6f9a6fc386ff8b34ed86c7f7615)
(br 207
(pk 7 25 0x5b6585f5f389c1d4b3c3a95a6bb2fd77e65d95c59e7db65a0f594b7315735b79a1c851bf6545118b3cfb15fe7a43970d6c65bcd2db93ee22b48aef33ceed46a55681a46a58f524d7ab0c8aeb605fc53cdbda6b2c58662d2fc5bb6d726d142766bcce1d706a6db6ffbb03c66db7d6322d22835fe8722091d9d1f8541395)
(pk 9 23 0x1bc3a6f1fb5d5ef32d9061c8a1df492d8eabb3e13e6adc88b0855675587311abd04b67a9b937862f2b74abfc346b8548abaa7177529eaff57ae6262d8bfb23f22a1d6eff3a640752db7d190e37ad8ec1d4be8f53b85556113a2dd1b49eaad7fe297e63a5db6bf03e590934e9b841f3aba1da5cc5db6983a826956eff17757ae6431633a74389c1d47a6ddfd640f59eec8b7fd59b72479e5a798d37c224646a792de1c4626d303aa1cde133fdea6f9652308c68cebab41346bfd5643ae6755b8a21d7e75e18aeb38888d5a8d2d2baa72375d9a3beb12143962cd21332c84813a61db98743c82cb4b983de7ed8472749b65ba9a37d91184edf2fc3a9673196f671bd7372aed16b70e6238ab64fb153c83d5a075cb592791320b19d65be4dd9cbb37f1caef860491add142736eca9b6635b9e9a5f8752cadf22cdec30cfcc3b240f8720a140fb28d1bf7))))))
(br 155
(pk 6 14 0xd2e3b4767b8d9dae6e2df539c6bbe39c66c1878aca255ccaa67f4578a6cf55b895a55ab291846de514da3b119684796110578c38f71b109fc1bda8722b790f)
(br 162
(pk 7 23 0x7bed5d661adf6dee36b2a964adc58a49896a7a538e5477c2a7b96c5759d6648f7bf2306ec66a8fe0f23a92674956ac4895824a9a8fe0f628eadff4bf9fa4e9b44a483764b2460f5952a25b8a9d4a6dc3f9842b3eed535f1c44d73a9b6c2b74516fe643d385484c36d2265466d76f31dfa4992b5bb6f79)
(br 190
(pk 8 28 0x6ab7db4d246928929cfc4423877090e61384fe128d9b5c73f66de26d0d8ec3c3f22fe88af76de50fceac622bf926bf3ce7dcb4c66bd29b56fb66bf865f81f2b4ed12c5224761da6a7355ee225a5fa248cbf06c9fbf79f11b8b0ade1be7ce30e23169848918649e87fde4841d43aacde9243b53ba5e30a25a46fe2a3113546dee709eedfbf235c50e22f75bb6d3e5ade7fc6aa298f7efd03fdd4a379fb0a53b81e36409696522918fe37c8a3d5b633230df125a11c3a9c36ff70b2ca70ff0c5e445c53792499e21d97f8e610ec1ec716a1c42f532d8e7a8736dd31a946f91b1449b1f89d0d)
(pk 8 20 0xb707946b7c8d45b2d5e1c36ddf8bfcd2d1be1a696f3c4db870fd09ffbc8eb6ac9fb8cdb08e9e1cda2d893847fcf93aaeb2a8eeec6c2d331025a61061ffd32c94f8e5948efe11448544e3b495fc1b12ff837c6233f8e25ac338dfe59237b96c1a113dc8edc3de16581af50ef130c5e6fc5b87a19b0f5ff129be83f557eb297b495a472a450186cf1ca86735a6254c3b4b1d731daeb2337f1bed75fc6c32231fc6fc58c2de5266af131c2dd2f1379235950e3308db76eda6f3c252f1d39bcf297e230d8f545f7349ee8b494fed9ddfa58cb192924cc617b9bd3b8df5e71873f6fc6f44a35c749cb363557eff13ced4f2b2f16cde69d8e4ac76d56d72a1da6222312b887c1)))))
(br 169
(br 91
(pk 8 25 0xddb5682ff3d6e75161d713d7fa089ddbc2477ce271468febd8e63cdb6c7f0fdadfe1f9e87f2e09458efdb814a70cf627ce1352d168d4b825aea5188ef90a742d1d6f25213b59e9ac737dfe4297d37a3ec7cee13fe3ca08d9291d37fb9e6312cbb6b988cbf2352c670d290c6dc7f0f8a6fa18be45b37d653be2add2e8a37a521b43a5f0ad6552f888a46ff37ddb2fc94b7848f42fba8fd3a275bb5d05161f9eace45fb9bf3a91a97024eb3abcf1df62916de2359c2fd2439658fae185acb3a9e47ea2d9cc5ff0e9e92922b7d7d6b2ae1a2d8a3d25c6d0fee22848ef90e18df86c7a82de22412a3df51f37ae1b583bfae14159cde0911b73379afdc834c653198906ea3789ac87434a63d33b90e2d35a8cdf9d42f9f)
(pk 9 32 0x5dc77c5a83b6f3d6e9f4691a6a5956dae7e3270eab34d23f753d8049f1d6f3f68d2a1799d7491436235fb687e6d82c2a35b66dd95a446aea6d2e3a7ef9be464273d8eadde18734da5d5d05fab0fd7e456967504d936d1827fd310246232dab9b9694c5695f89e1c77c3ada04dfae6e522b3ab7c584f8066c7ac58b06544bfc096efea1e4df4ab950297ad0272f5d54c6f26e14125f1adb35a1c04d6ad9a6beb1df07557ae6bf1046f9f72d65117fa2eb968a6f617853cb1c4665a2f493e09ff2fc6f8bfacbb2efeb131ea1ee5bfda7145b6b3e61c977eed98adb1b16c674c9d9d44282167f856ce1d2b29bc6f439d13ef5facbf0d67da69dc0a4a6acaabbfd169e4bfb3b7cfac8cbf37e8be2d9ea9dc468ba6321cf46f45b58df8a1797e6b1b3cc17cdd681bdb6ba04bf7b0bf746989d6c97cb8df23579ec128bb40be4ddfa9c8a09699a4333fb46f8d8efd9f716c13a3f12428355a821584c5be12dffc3ff31be6ab104b58b64b5952a18d1617812def706fefa4cab67ef73798af7ff0bce88fb7dd43a3d0bc8c22dbdbfa4f33cdbd2fb756225af9c8516ace949051a7a2d9f85f7e7f))
(br 129
(pk 5 11 0x3b07485b3e3f88c8a3f57a24da33c4ff950ca7da56261)
(pk 9 30 0x388c7aef9d9386e62dcf22c93f109d143995d3b4a430c7cb2f6a5bf157bf16b884ef8e1b8ab29107387388d8b2a8e947f1df6b8488ab2312bdbe94825eee169a1dfb045cc5fd7904049d4c90b4c77d63faae9067cf61fc77d4a1b0943b14e243d9256b97e77b4c73144509e26f85a76d712ac69cda2562a9c77df5588ec124dcfa4c273f6ea2104d7aca139d964948c87139bc7476322dd2711389f3bbf0d825ea20df98e0dfb38e2daf13ee97e9347c4d9fb06ff698e7bdfa5601a44df19c758c959888b1fa08edfbe4762d089e97f292fe3eda6b23117b48b3f1da9c798c6fd14ab2d7ca051f62bd422919b444d5c2c546a7e1c5fbc3116c8eacada46f609cc748bfc7408c5737eb611e90a33a526b438ea353e3bed747df20f3b316816b0df97d7ced628492e36e3a9ab98c2f94d9ec9598e1a376e1bf6e63aff6aeaf904f7e64d351f5693b9144b898f0ed2978b7fcaf192abcd2e422d7ea7c32233f49cc4312fc8edc13ae603857f83282df1df578265e3f9666e5427173af2297b894e2d66346d92ca933dece439d43243b1d16950d914f6bf11847363d08f69364a6f8ef8467b2e4c3dc524e47f143293b771e5)))))
(br 94
(pk 8 38 0x1bbc307748b97bfcffab3d8b48274766f69a94fdd75bd781ccf0aa8b489e5a48a3267ac290d9d222556f7f0acd8bba23ada3fff557fd9fbe61c912d712ceb85e1b16dbd9b3e04ffd169c6e536bf8731d41823838e6f52b4c76d70ad785e7ea2ce466dc8fff33d0c117edfd9a9533ce546d35da8a14090eaf7faacdeba835029b24dc67ab889e7fc7a8c14e2832f7e33cb3b5a6814b9284f12b885e351694c3c47c44e4b605002de22749308b6b35a6b2055d5a52b040ee37e5793c3ab71b118541e25d538acfe59d477dbc8af5beea552e728324ca6b0a7b510a25e5e1d7a652bedc76e524cafc741c14f29dc2f693f8bffee9cd589)
(br 88
(pk 9 37 0x438830e277140f185e468fdf7034079e4893ee4e91b570c7af23c4732a077f6341bac20ecf222460bd446563598bc8ed1f11a340b9657a35bc4685e30cfa94a63dfecc7185faa5298f7cf1e79b515ef9cafffa42815c198445050c366131b6128eb94c7a229d5ba96bc0f04fecbf8c51e7f44e552988c8d051d98f6e3d5120ec242a527dbdafe188f253fd18484cc3a72f7ff23465a2feb74a36e5773b213549cdefac447b4661482304cf457fa18b98df5e57f15297f314be797f99e43414aa89ffe191746338713ffddd48d1a908565dfa29f41fd37e33d44822223313794c3c05f46b294c9648185067a819b0c33ebf66f4f2337e85ed22a3beceade47ed79fa8a22431eac57537a8d3cb49fc104310f41f6ba4fbbfce4871a22bb5d5466b11ac42ba4f60d378f5368f6751df6f24551a7)
(br 76
(br 199
(pk 5 18 0x30b9f74b84bc267ff66f03e1f4a3e3d47888ef9142ade47f675)
(br 181
(pk 8 36 0x9dc95c7fb096cb54dfa47a4527dee72e14ac68c5f5a3ec74e190835fe272d896895d5e1ff64fa19ee8a04f735c355e3faa4ef567f7c42faf1ee4a12984de428f1e9155e0a479fc97b702dfec0145199ecaa1788b06fda65fff8fe5992fe8825b713f5c9ed769533cf4d3dc14a685ed37ed347cd63b2159a21b08b461af528edfe723d3fb5ccaacd698d48576335289c8a3b8d33caf050befcb9db8fec619f5cd625321b4ff47f5948956d592de44d916875e2b83544f7ce3aa715197139ab62184cc07dfa17bdccf078a8debf0bcd3ee7b4db7951a76751df)
(br 205
(pk 8 32 0x38bca5459e37dda40a1ee7dc96f363b1cf19048c2f27dbc07e7cdf7f9bc4446f0d7503ac407974d89c76e28f85ed3962888c25b476426f4fa24226fe27bb90bcc68451667839fd97f07971c7fa2d4d90a554476975d829fab231b7450893f1ad23320c7c33e217c39fdaedb6fd7d642c74b97f03e0733ce46fd2e271998d4453e17a191afed175634c24a65799a5c5405579ea2d394da556faa06297fed2a4b8abfcf6a502a6c5b5edb695b98438426c99ea2330aa556ebb559c42f11a881d2ed2469c77efc4a0f675)
(br 108
(pk 6 24 0x3b21863d7bdefcf725629adc627efd7649a55c6433092ae4e363cdff6b7337f5fe954f2ab86e7cf6925b629bcd63b69be54eb20fa2de47f6751df)
(br 103
(pk 7 27 0x1623090fee1ebaa2507de1a9618cbeb8a2e09ad2e72a2d55f88966466f218e4548710fee3dcdf3d67dbcf5f713bc3395d51211bf1527ff471806ff2c15533de9443a59acdb0a919ef2487529282bc4155f81defabfd8924689d7f352374d17ee250c65f53ef0e08482511c6ad98e8d3f8efb3ab79)
(pk 9 28 0xa31aff4590a67814e404c4a29984bfc7b4482464692c01e213ad95e87fa539efbe9120899634f55116a944625ac7dec9666c469ea8b3ea85f706bfc8672832e46a3dfe433944accb6223d4f9a8ec2f235bc22fb8cdc2355da3e6791ade45a18ec1c6d590bc24de7efba6d76159cdd4e31d94567894ccf1985e2a4f889ea154790bc35d46a0752d368947c4657e5867c433431d85fb63d42a04e3b899e2f27d41ca643414d8ee1c027f4e62c0a353796d2e3b9509f8fa5d05b6051ae39c41cf57b9cbf5ba6b14b4d2baa355c49d50e718d20809fa94ee83462ffaf05586259081d2a6109f094d9eaa2b388cf76f3952c97b7458d47f184af5d9a65e45bfa31dbf8c68f79f39cb21bc305ea77bb6a8bc302609bc31073f74c7669db80e461dd5caf8d2edc40f2e7e90a7f3902a282baed649ffd5b8c45a3b4580bc6354ab1219e841fd716a84abcb6723dba8b2127b2bf886c2f1dadcafa205872c84f5e425353b69551e431d85f2b7f1df))))))
(br 184
(pk 8 36 0x790e310799fb5babf529b65c0fe139d29b3263d209112b89ac2f4080f90b95c662335d93d62359bf5fea546afce52f4dad825d5430da3e594506854310ac7ff6a22ff05962d2c8f709ec8cda6d3fdae6814d85ed72dc1234cfcb15cf6953f688348dd535dfa0a047fb47d029b33cf67acf8148aea52980b1187702b5c2f5187bf3fb7ea1808b7ff64335d933c4697a6d440adb0da3e0f7cf123494f7926a9bc54c9848efb3ab79)
(br 196
(pk 9 40 0x5fc2f7196c62456ab615d51ae502a5ee2c72bc63cd92a64e96cc78d18877848d7087447fcb6de3d8fd8da3d91f347d64b3ae1fb29a613890cd5312d88a2c2b7fff646b1c5ae566b5c0ae4639cd7b340a2d31cc5143d18834b6b121a2dfed555cbc5fc5fe3fddaa2271ca962768f9c85f5e7fbdb5c0b04cf9f0c4e3973d8381103ed341a2d4ab985fc29b7f83eb793fae63877fd964dc12328e9ad614794a4c773ee03f1bf86d9dbf8295d4bd92feb272ff327f81ce4bc88b752bd73197f93e8be7a5688a219c0ffbb6c611da9749ee27dee07daab999f1ab152aead2638390cccabaf39414bf3ed52563b19b6c4e79e632bf6a94afba95e8a530cb6968c4cf41b4cafa2435fc9f3ad73fb0527c61d3ba511145ac6b12294caa82432897f258e861559c7551c7326a5ac6bf8e3ab59f31a9ec767c5fe7cb430bfe0c63a3d64f7db67cae39418288241a3fddd40195af13f04cc2f02f45d7fdbf1df3ddb6c523b11b543d9d41792b7908ba5b54c981c45c6533885e79e13c43b9afd8edab4b199ea83e4527dbc2f724fb8ac5faa52252f0aa35f7e257b8ae6783c542284b95af1ea79693f80d457bb6dfe250a94c6107a1)
(br 154
(br 110
(pk 7 23 0x1aa16a5c67d844e532130e6da6335292f27d2b9702b35072f30d8530830d2c2fa52104d7b90b6c5a6fc4329a524ac1afa94d6156516aac4ffaf7013a56506a3ec779ea5a946769bf689c4ae67944661e25)
(pk 9 29 0x156fdabdb440a4beb1cab53210c6a50fd916851681c2b378e72de7fbb54db33956b636b4c6f16c385a570b72fddaa59a7d6c07fd210f28a265c4ef04c2049109f214cda6338148c8957f2145fb84b254a599840922158db2d8710494c319a5f614a1d9630a2444d4308272542a25250f8e15d6cdadea5b5634415fc6287448c26f113915d1b16d5431244babc419aff66354b8c461712321dee21f614a8ca94a6391ef3e95092cf127c89891bfe18e96f08ed9c7f41faf7ebccc4ca03b084eaf317f9b0e915fee312595faa6c2fdba837e79fbc54a69d3298678488df700b4f183809fd1da8ca8621884a95a6538b27c61499b37dd7f219c20e236994dc4bfe9878227704800d1af0dfbbfc76b9926431163c2f719f0cbf754a3a409072d09fbbed617fa524f806fe721ccfc486310f0a4bfd88877538c2f1181529cb711cfed792a8d7fc138a657b8968243e7b481cc21e9e7bf409dfcf3930b8504859fd85329149de2d7f3263e148ec8be30348c0062e7771ca9fbfe07dfd23407dd32a1d4b4488c76a52da55066f71a35e0769abbf))
(br 132
(pk 0 0 0x0)
(br 64
(pk 8 25 0x51310668965634b95484fd323b114c47be1781436b99543a81d75441318f3f65464c953cd098d2939c87edba5c764eb13fcc58edaf625cca566ce8fe47cdd28a5c049c16ec28244015527ec9e18033e97da55c692b2a94c7f6d63a088ff5ec3b62a56b91ee195698ec4f9918908d5a66fa347f45a57fc2f1739f7e814768d1fd658f3c91e7ecf85eb137b4d17c4fdbad796312b12bb3a5a61b349385eb98867bc38f71a590eed53a46a288f6f9f062aa1de0bc721c620598e9703ff8a6693fd89ae973d8ea1d3e02dff448219f6a7930c7485ba5306955296b845ed821bc71881b42f985e95fd093896313be3b31ac5fab287f3004ec2f9f21eea3f98eb72328e8775dfac2c112f1e3b0bc032a4a8396e8431d261)
(pk 9 25 0x35422097d68d024f569b6f0a04760521b883aacd5af356546f55c59666c8295972bd2e18c6a994b664c1ab37fb2d0e6f70bdfc330a48b750243a8446437e9063512ab6ae91ff5e221d0763867f5a4c27fb5cb7309ec6218654aa4be1491b98c0d3b7ffba250ecb2d91a5b6f98f16723fe358e63b7c785e709cd1af2bc3b392bc14c2ae89c5aab18cf21b0613dcbd89e66a91f0f5e16c6a792049c3abe86caf8b1ff5e17eb95e309d34af168f6c43b82440898d1d2ab029efcdae956d16a2c024986caab12bd1e1b0d694151b231c456275a5fe5f4369b5585e86708e1c7af614bdcf545001ab51af4a8c4c75547bea82410bed71ec44c2b12fa478d90c8bfa02fdbd758d644b21c746c8a6f18f6e62121850eab31e08b4afa26f2c61263989fb64b237c67c82f0d2a7f)))))))))))))
(br 127
(br 117
(br 164
(pk 0 0 0x0)
(br 114
(pk 0 0 0x0)
(br 130
(pk 0 0 0x0)
(br 132
(pk 8 35 0x239fccc652e5d8fe849e689fa0e4ab7c43e792a57255451ef7c861466bfa7a19c5b74387f4fdac3fa6341f55c6b218d2886e9c4698d8c12b3aa25b1413ca32a8d4eedb192544eb29fbb5968e7ec2d05abb862cf1aed5640a7e638851c8da2117e8e635ceecb7f815646c70d155d1a0d53186df2fac4e1acc5b69753bf7688414cf42c12b2220e0fe8a6df24294bbeb0290c66ff28b5e280fff76ea8558d95b19b5652a470168c9bd0cc477381557658966b1fe0857cac07358080398f1fb407b219c2d8b7a32b60dbf59ce8faa7a80544d65b1fc861f83bfcdf55cc9b2c440a25f782367c2b4112c1e8bbfdcda1b59448fe920500b14d625a7f88c78db3)
(pk 9 43 0x11f6a8c0b9f9fc3f221584c1fbebaa15dfb1f59fa8808860ba7c12d35dead2bfb1fc8ea2fafda98c3ff2615b887e261717943faa8906a3d96abbfc02f500b659235628cd1db574c3b470294e2ef9216da5c0e25c87fb3690a19fc629fe883bfed5702a88fff52ca8a242e62039a8a805cff55a693452f0489d640ed60ff556c7d76559110aa8f799a699c4576eb80732815fed0a59b9ca2313a05768fe010fe85ae7f6626ae6ac8ea654d9ad4cd3668ea6c642fee1a6668f7fa3a0b6db5cd3669a6126a828aa26efda1df988e0215a2c1d7aad88e6a1d3fb14da23ee097aa3f91e5c3de48ec0fb48e2ee03eb1b146a014dbeaf31ea2d2ffdb2c5b7b8b945ac77e689e22357f65384856130ba2cd6e129819a6474fb14d6f3111d8d5963d00acdce6d7f63b4bd957e7301dce66b23bfd2e67b2de6af92af81dce6da4740bf56aaf59d527366d8c35ce653439ac669a4994dfa67abe6c273e11e89e0500a47e17d5e4d0fa2de64207dfab5579af55651269a238e994fcb64e67f1ab146100a1617656ef1b415eaad1a95)))))
(br 111
(br 161
(pk 7 30 0xbd22d3e7d09a7959cfa9952effef5d94e9fd71092c571469c66bb216f3551aef39efc9f7e8967a099d235ae098f9509fa209e7d0d38f70b3bffd624f92d650bb25dffe9de6f8b254dc953a1d4a95c15636fef467e380843b7773beabaac94806042e151116bfb2295f49)
(br 137
(pk 8 29 0x38e7d8ab39e61db52730956aae71f78125a1ce894e6adeace42325f50577ae4b8ce1318516315daf4852486b1ed0094e2d412118bf56abd4d804646f5e9d46838386db9a55efe35a7ca3ae1500b56bc9f2b72d8ab351bf5654103b546e3faf44d97df48b1cf69fb30de6ad214b2ca2194dddae513e8ee11812166846fec50e63737826351603c900c489c4baec26158c3dea242b535ef51636de9bf242d8d1b0ed01669df5e04d946b272be09b435cf85625bcf59aec0a4dc2b6360aca8b59c629f8977abba8c13fa1f51a0e468a8ea287539a258ea7896a37793990bcdbbed4dafefd578044fa64b854b12dab)
(br 108
(pk 0 0 0x0)
(br 157
(pk 7 35 0x164e8cc86957fbc30492b1677d126d8f53c025f5bba09778ed71edeb2d66516d58cc544575994c86558ebb5fd5729a8133c0232d7590bb355efd79c68de9559cac1d07221df5159bf54ebbef0aa48dd2ed32295f)
(br 112
(pk 8 34 0x9f34d957b511b44ce2541e9f396a84cb05289887d59048c487fa46b1d766f0eaddc3dd3aecde023313a3c0b1abab773d804a70915dc2ff01c2bd501c87b405132ffeb28c080ade65a5c0b640983c5f19df00f45ac038eb143bfa1d55d5ac57871625814efa9e0166abd1f670534e8241c88f47ea54d6678240a518b3be516f5789c7a8f1171c4944dc5afec8a57dae92821719)
(br 168
(pk 7 30 0x63d9505bba3c4fb51a0128a79fa98f9641030039b367d46ea63771cdfaf19b245c8d972244e626d2253889d9ccc737c0e67b2d6a310bbeab3a3545ce0c7daaf80d36897d52e319cffc2bccce77e00e823aef37e7318f39d940a99cb3d9ea8f273034babe01d3bea67ad546c41763a8a15fd4f7ebcc5a45)
(br 134
(pk 8 33 0x37e5d07d7518873018cc4f47b16bcc52d4be456a85c9abf1bb8c746f0068d4f039b59ef34a5624ca3e81c66975d776049df25feaa56aaca578a612743799ea6af194797d54abb270478d2ebb03a3d4f37988848dafd70e8efa95ae2ba5e8b46ca8552cdd8c516cb53a131ee625b5546979b38d8604c931c624d10a5c8bfa8624d595254a2e639462fba0bacaa5cd08b1d14269265b3e4fa36086f3a84c34a4024ea33615257e822b9145dcf9be34bbdd79efab3d5d3db6ae6cd6db8c623df9727c255e2d0efca94f25d1)
(br 164
(pk 0 0 0x0)
(br 114
(pk 0 0 0x0)
(br 130
(pk 0 0 0x0)
(br 132
(pk 7 28 0x9502986a566353dc2c76eb5cf7455576532c8cadde81a2d733d4f3dd3957bb45b744c4e228f03b764172f4495f37faca0e33c4e6b29b2d9595c46d1da10d1258c4a36a510909b5519ae69610c69e27028df632a01145f9fb269a3fa05e626e565c4a9d2b94f572549602ed09f743fda824478c25fe9c763)
(pk 9 40 0xe3334cf27d1abf09a8c05b0ae31bdb0849966735f3433258034a799fdc344a65fd7aa9465cafbb288b9022a4904f0928b550562ddd775ede497b2995f2ea73bc9f97cd0ed8d023eb67abd2e92cd0a94d6502d900cafef58d44123a2eaf945fe97b1d46b28553e9757988c70518eab5ecb0398ecf2158dac219bb6149268c49e6b94624bd1288b86ba28f6d8db980e57d65bad7216d9ecef0929f8dfeb129a5cdb6318aec8b1dbd1e46e2f222cc61dd7598627298dfc6baac6a56d8cdaa3eabb8240a507c6af0c37924124d4466d854a2e1bd467ac6abc94d029b084b6ac6db29a94660e468990a05634d67f59cd51c75e4356b952fa251e077d6cb92a54b8fa09598f44502b2170a6af826eaf8af1558fb4a64fe69762a03c91be8c6aceff2be021478e6f9cbc6179070e657c49e7463453157f88ace57f1407539c6af85efffb9cd6a95))))))))))))
(br 159
(br 130
(pk 5 15 0xfce2e8a62471e81412927be36bea7ace77c2c4b1937)
(br 134
(pk 8 40 0xdc1fd8dda1f5d5e1b5d0bccdf4494c1b9f7fbea2d52c13de431df4581b517181c066b21a14d8b4e85c21373b05d8630c87e7826d52ba8c23d0a2cfeacdb24efcd00c07f645ad5ef6f26cddfec291893a986c2a70d07de60dcf806570de48854eed4a71eb90a3be21ab29f472e0a7a1317d54b5880d0a8b858ac2bb9358c6e9b4ca77c92750adae9c34eea300f6e5cab1b9680707c53c7d3d96d992e2e7e0695cabcd2483bcf30c3610c2c2e2d51a8bcf499f1dfcb02f2e2d5162ab53ca25c28b41f7f8c52953d460779e3566a963304bcc77c319261a7c36d52594f27ecd5ccd18ac5cf03bf3ed712c7e8442d71a0dc10fcab289880c5b7651ea96226cd218efa0986f37386ed745)
(br 132
(br 112
(pk 9 28 0x37abb8d71ebf00b144b23c9711e43c69fad0ed7d196d59bf0cc14da31b185f63c87fe7b39dc21db5902b34431a59f94f23ab58b12922a8b0e28def6bad1923313a968f29d2b24cd8de62ddc923151799bcecaeebe94414493384d4f648f56ed19356a6ffd630f724c85e5ac6fd57e9b8e11feabeb71d54c6131edce35cbef3d16f0de4d5712c0ac559009bd241c5ce880dc9948f60ec5515f3807198fda25ad63311acc8f6569f58558cc345b966c1ec6be11990a5328d4c998ca563210e1a0f201bb013b586cc46ea2fca670c539ba381564da17ca209a1188d4f62fad67877ce4755dcb8640eb1804420ab27b2cf5a70dca375129e867e2e6621fd8efe344747b8c4f79303bcc8d054a4d65f384f6d3b5159417df5fd005ec2ad121bea7b35bce5c053202c9591c67d345dcc338dab45f3f7cca336da55cc95a8e7eff87e21ad4323d65ff0b4924b5876f74e24dda0486fa91c86d42c6775736a6c8b595852ff1da35cad57d61d8394fb4be9bbbf1b863ca7cfd8761a321dd12aef60ce34e10d37266f75d35757d68b7f90a5ca43926aafec9aa0d0d90a42c2dddfe8d49989d)
(br 166
(pk 8 28 0x778cd29bf3b0c69947f6ba256518bcf39d4ef365b5432e08f44ed71fd6351bbd45b4cb05bf17e8ee70054f3752d64fc5f92eae658eac8fadddb40545ae3110c7305f6adfa0f8df64d571ab7e099610877eb20952c3aac66583875ed12573584bcacdf43b8a7aaac283e64c43abb54e732dfe056a90ce7b387402a27b37cbeb5486ab098b95ab7bc47a79971256f981c62fad6535cf80231402b1f7b855bc6b99265fd10fc1c9b4eead1f89f8f53dac3998aad4fdae1aceab81dab7e2ffbc14e8bf9fcacad6aff9aaa2e70d67e1df79b827e35951c6c1d0eaaead1f58aa39f6563f1b8b)
(br 162
(pk 5 15 0xcb6d44a89971a314e199370bfd4f03b5cf66b49)
(br 178
(pk 8 25 0xa8f47628ee2f1a2447130e67f990098aa7d109a389e07188ed445706d681ce8b6c2ccb37def47f9e77accd42b9bd660746a0bcf25df94f92468cac5041dbf8f3713f7faa2b4e8c40ecb41433d94f6b0c5ce379fc1b9d8bf31f0caef3b947bd0b2ff8c6425b9ce31d9cf96493f88cbae1b9df8a1b2fabf59c2eebf3b7930ddec7b0525fa773a8e56b68053b89e4987fe303b84e742c64f692868d15476ab0b7724c4f7fb85c685b540e56b9d4f192fb1e39c0e8f6b36ad4a6e10ef8c651a0ece9cf1e0a7e07d53aad1218edbba3c479fb7777a0a490d1a3f80867322a87539ec87791d759f1067e5ed844b7fa164fd3c6a2b86cc9b56fc7f32cdf2b)
(pk 8 34 0xa791e07103c6c52aebce9c319721bfcf6756ad739db08c986b10091c550e15d9efabb9faab546c936ab3a24f62ba2c05070fc4c7d32c36e755c97258371a03b0d0688c5345c6323b51a0b2d77caa4346d928e565cc5f398f18040a1f80556c9195ca0713a6c8598862408dca43b9c7b48fd7411914c55b27677b0cef1fb6b14155d1bc367d2885f19876b2a243cac5194aba016d1f4da0b760c67c7a3a1f5672d5d19816343b7990c025565877df63a72ce28d91dae6aa37c78cdb5386e54fd81c64a6d79715dccb7a8048d556563d4ed6747ae18aa8642f6aed636bd38cc4c1337bbd1c311d92d6b7e6b91c767f)))))
(pk 9 48 0x256556b45b6ca6f31a8052eb98cd02279ead7c0e009d5a8549355d12badca9b239ec76ff1548d4ac6abd0e6974164983a8744ad6af3fa8d4556c202a56bafe87fea82c26b9af53b8d5afbcca521099d168de62b503f08e142db3237d8d972ae24923baa03a2c5a766699b58752e07150ed17d37b41c20e748e49877497f90a8be531f5631d8048f1d4537abbed1b08d3eaf71ee5658ec02b9ace3fabfac3b491bf540e3a6b27116315976f79b40c1a09f54d6ef1d4300d1aa2f85857ec26aee3f55b55f5bfd2f069544ecb592ca1d3196422daeadfd917c29dc7a927a8d52ef33fcaf9bce9e71eb522cc46b5cdc30f874cc6bd7cab3f4ded6587698cef157d6270686c86d342284c662d51b55acf546ad5961af69a6c4bfd45f53191c4efac866d151b6ac75363b13b2c6f2b0015518a2cc6557721275973d644eee1d975319266bebd3b20bcac8bb57d69b26cb41a4721e282a0fd81c4acc4936ee015fc76fd2134d0d77a7eb359cde0961c38f314fc931b06eea10ebfde13a3a2dfe6aa1802066ab699656378a9d054b6b5cf42c2ea2e3))))
(br 165
(pk 8 37 0x9ccbfa73aab90cd6ae8cef94b94d9a4e74596bd44bfb0d8c5e6269142691ebaa7cc49ad63d3d4ad27f12b71495b77de4d3ba2c6bc70ac6b8d116486f8a36468984da78a7f7d9c455b55ca5436a826970fac53ddd9b3e9799fde314df5333eef9043ecb986f7c4e7b21ab69db0a96fcbf3f1c54d0b6a8dc9f276e90dc26f93f7ec50c515f527cae41976c23f3a07436014bd3d08ae25a8d2516aea3c8251a7be435d56541135f56f06fe635326b38a3137ce347e6f21afdaae7175a981985669de25a146aae8f2f0d750d98757f9c7e7271149aa76bebfbfb5db4d7af32be5a067d3ce63115f6a9bfeb6ee72d6aaceaca9f6c2a363b8524068953dafaf4e7168ddfd86c4d22a3857e73157eb2b)
(br 171
(br 81
(br 156
(pk 5 20 0x2288b8b9e6f59d8a473ffb298632e811da16b533d5e9b24db436bf)
(br 113
(pk 5 17 0x10bfce927e73f41168effcf6515ff9f5dafafefecafb4d7a9f30c2afd)
(br 132
(pk 7 25 0x31cabfa0d3a3b038da16dd0e9a299d80f0bbf15634b56f17b7e921d37bc24095aa5611c52e11de36e2cf17bc6cf9c4b3addcf7dbaa35e82f83bc6932569b5aa5c0e3634d6f32b338d5c2320a23404551b6b97bfa9b4fd81d8a52ee139e22c733dcae38a026fff3876fce1b739fa1337)
(pk 9 38 0xab1b8ec448b7eab1171dc49353a9e371da05f5275427e72597f4631669f9e5cfcfc60a71d7135b6b1ce755f7b17d62a622dd22cf84ad45acacc313855afaf5fa04ffa0b77bfa13372a9084f6a5ebf6bc64c6f4ae12ec1cd68a5e81e9e1bebe044dc8607359686b2dbd659544f4e7ec1037e26b45194ba94de31da16ea95f561ba982d1962bf5159622a771eb88d45150e9adfa139d41be755edfc37cd67e69abfb754e3713b14a9e2f73a96b9495b1c02bfd3043f9f1c7e742024dafdc5aa573f3e69f9c9603f1aadbaaf69ad45a53f5dafaf47ebf986277eb2b1b7f657c0df68359d4e97ecf57b2c4b4fb888b85466b9f81d2ec77f66b0d9cf3983a177cd46a294ddeb2b2c6222f8445558bcbcca6917c74071c3fa80f9acb72b585b8a58a62916d72e0d1adafa2d7acac6f2be2d1fb5f1d7e736a9bbfea329706ea90c3cd166f4569a3ebb4fc5a975fb29a32c506b77729af89a64e8173c0ea16d04fe71ec371a6b2c8637bf019737843f9d771a2fff3aca5b1b92c1d114b8fa427b37d3a7529e2157b956aa70137b1d1bbad53f3b9c427e57d7f30daefd6be1555b4d7acae1605))))
(br 69
(pk 9 31 0x13980536ddc0ab507739ed668b4aa9742c36c70c46a0e139f416596c6e3f12daad73d85b45466f4921fe77e9cebd1aade216d9440eb56dde8ed2e0527d4cc7d7099b49337a5cfe74860df797ae70e80b7479813de9dd055702bc3556ee535ae5b7e90efcbd1d814c35d52e53436d7373be0746daea22dfced6d7c0ec573a5b12d045bf9cfce6e1bd1b5f5fdfd8fcaf986fd5ea28932fe8d5802060d44426757a7e7430316b1ad2b29a011dfa97d386ac2fcecd658bc870d4c6fad75ab3bf5f09596c08d7bb8efb9e3cc1fb79bb5476cd21b5c5bf9cfcf8e7e7927e707359f9c0dfdafe3fb5f5e986fd55d3cf3413590a9b538758acd53fea5c3fa32998e6b55cb46b6be6e358eb6109aeac762b55bc5f5e4d57498756a2da783f37ef658f3fcdfab66bf66430342dc53cfeb5c359b7d594868b5fd5ecb3f9fa2dd724b74d126a2b682513f35e1e45bfd778a2d6743b8e0b0bf5b55e9f779dbc997d3ce7937d574511545debfd5e75)
(br 113
(pk 6 20 0x39e076ee85a6d965b1ba7924d457eab2ef5d07df552d3296d7ecd27549558eb754ea27ef342ce7fe7)
(br 75
(br 132
(pk 7 20 0x858140f0b2fa1b7ecb27c1a7b4b8156dba799b89cbd156fff44ef7a44fd4341021bf0102bf4867b1155ef0f571aa89d3b8e88a0a372b1fbae533f92efce5f8db9c7af11bb81cee39cf)
(pk 9 39 0xb55522906a341c5a16ad8dc1fd16b412982a7ad702abda2abafede1da77e8a26fde039ded1711acddde2bafefd6e81f5d4d31fc5b663ccdd7f7eb2d5e61e56271e7f131ef43f6fbc99adba16af49677d5cbd71fe85ae330d2f1a272ae2a28bdeb85a31af4525d7aef0541a2d3ab357b8d572faddd366b139121e7500b9471358b42b45469c46e01c5271f7a0482e5c442d070d4eb2d1658aa94c62e780173df5b14b6d2ee3408245aef29a2d36b533d5e49a88fe152dabe2bcdc2ae2579fac60af790d9a979cc156894e7315f39f1bf5465b21ad45acd65a5d7a9f53c934d916fc468ddcf2aa5c73c1d96f318a2ccf57a6c935153cb63f8557e9cffb39c468dcd6e782475661528d05b9e30b4c852aaca43f54082475ae92154131008416e7b8c572beef63a350209a3cd658e7a1a2d2eb533d5e9b1fc1a49a9e7396d457f561b42c420ef22cbaac2c29b7d0888df9dc0e1d0d1bf1e4376793eab8881c259a026b39c215da9802cf3b0feac970490ac689c64e5121d739e42d4f39c8a817d5364dd883a8ecd62724d4ed766b8decdd3d96fe7))
(br 163
(pk 0 0 0x0)
(br 87
(pk 7 33 0xf31db5ff3afefd184026fbf0731fd6a9b42cef8755f2fcca772eff10faff3b2cb685bf59a320171bf7b6296388b4c379ede4c4ec7113b2daea9f1969ce67173a49ad1afec5fb7eac9cc543bcac1555e756be2dafd96ba89c45aa8d0ed5ef41dfceab715fa77450fad140e416e372bbd3b81cd34b477d95f165b5f0695f7e7189acabd50b6f475cf)
(br 109
(pk 0 0 0x0)
(br 132
(pk 0 0 0x0)
(br 93
(br 204
(pk 8 28 0x5a31668aedd6be1353afefecaac5f0d445371de34b93ab2dcf786a788b9d539bf39f9c386ceae3271c5153c8e82dd7cea9cc8bfcea79ce1889dae61a5daa8b16b3ad5cf855ff63a4506b9e277861ffe74e6cea70d3ccbe273dfb33a98ebb212aad4cf1854e3b19e7c4b28f9dfd80539d1033ff3a16bcf8fecacc315d7f6be3f5eb8a8a731b1b5cf7f62704a6ca6977196d16af5aa886f39bf3abe5e87f1473ade9cfe10d89cd51d7e74e6d7c3ae7f9333ada9cecb07)
(br 178
(pk 7 26 0x459fab73c0dcac73f894c1239f2eb55799e39e6e5b098e7916aa6d4f5108ade379faac377ecde751163173fbce70da731de366f39d2e25a0aac26d553c6e09fce22b55399fc16c1f3aa80f27e9a6759f33a9fa9ebf8c2ab6eec71175d4e274f21cdfd86c763201bd)
(br 48
(pk 9 30 0x1f9d8ee227bbc7f7f6551d92b0d8044e0de56e376311686d25deaee351fbc99463f3711279e10380efcea2ceae2090d4bcbc377aaed38d33a9fc027e8ad14612997bae7e77388ae303b1cb6536dad5deaf8cb73df9d9d6acfa98f9d4029cdf9c367422b9e3f0f5b0a2d192becd7994c22b9f2e075a99e1b53d4427fceaf04a731e7fa114fd4b412af4b94d39afe9789f3acfd874cea094ba6e88ca5eddc03ed7133cd354f779f9de6e4ad6355a9c4e011d86dfd95f0b4dee7a7329ff9c1ffe77386d73fcd9ab518a6d44bb51ceafce8a7e9b5cfcac3e7384e79bdf9ce3715c34599eb52dabd36091d7e76754533ae566be9f39e4e67f0da35163eb89fb2dfd9ce3eafec6166b9eceb560240d273ae30b0aca2d9be0d779a99e8b7f6cb073f3d3ecc73c16b9fcaa20735f235146f9d47d5cf13b5f46a9efd48bec52092d95536af33c7f6a8e9d88bf9c53fe77386c3b39977)
(pk 8 38 0x66bea2bb0aaeb14a0b0e1835cf1da5dde277153c675c3039fdd947e0fdcf3119184a65b79ad544f303e7504abccf39c369ccaffce0c5cf6757e715c0e7ef930da731573b1628d7ecdf89fa4fa8e2c6e15d5f273b867e7135ab8abb95dcf5af9106e9e0dd1595a2ccf2beaba9e076f2736753f9f9d9d75596062e78aea78fdfd87363b2c856fb3abf3d59f9d39b3ab1dafa9efd5b0dd39bf3869f9dce2c79d576fd29b357f4f257dfd95618515cf1dabccf39c369cc3aab04fe7131977104ea8dc5de678dae7bf38e9109b2d6504dafe56feca63f0d85a2ffbe89c363b4d825de0d2d99eaf5aa88b5f9d9d51596cacdc0730a9e6753f866a2b9e39e5afd1fae1a2ddea2094d96d5efce9cdfd86c7f5aabe7e7739f9c3b0ab9ed9a7d63aa65416161517c159fdf0a09bed0fd9652765b95f9dcf675abb3))))
(pk 8 25 0x1aa742a3f6631bf5f7e896cb43e6ae574407a7a34835701cb415e12d80e6a94c67aada77a216143edaaba8be0d70de81a6e02d7b3a3d06b1d57bd37c6fe23fb2cbb150b69c6ecad861fd58d7c37c1feb2df1517c43fa0d558551a557937086b7a3745035bf62ad50ff2b41538dd7a5316a8be92448d1aaf45b1bb7bc997d599ea3a716fb2d56d34d30f7c5bc6f2d6ee6fb546f7a88a5875c69a0727))))))))))
(br 183
(br 163
(pk 2 1 0x1b673)
(br 87
(pk 7 28 0x22e7b8d0b7e8073f3f4ea3daf80c2acd69a733ebcead55a8c3b412a7799de7657daa74263f4bb3596a35ea7d4f0396d36e31850b5abf6fcceb95afe0e622d9ae7f1019ac0ebf11e5d0589e739555a5b1d8256ae318b689a8a09b5a5a135ae4684fe7)
(br 81
(pk 9 44 0x51aac057ebe219aa84735ca8ab29fb16cb0988baf9960e72b5af5aa79abe6bb4d6ccd2711714e530b9e1e6e783b3ffa8cc26498c207daa639e5524d96235cffabcd4f55cbb8c136e7b4daabb5eb35248a33da7ef26814b89d8a3098ab4712da9c4f52a5dca3b45cea675bbbd214f7df57789cafa2b611d65661b31926308cd4e675cd62969be462a780557fa22cb5771e94c8e6e0339c4d4e64e61209cfebda37a1018bbbcc6274d35321418ce66536972a9cecd4f81d95aac617edf8adcea09e35fee756bb1d3647c57c83bf3a91a6b18deb74d1d7fbcf71fd25632970999d69da6474529cc36f1eb319b8fde324d2f19b4d2e097d4a6ae6476636396d4fb4cebaa1e66f9d72b33aaf6ac3726b5f5f80c2a57c44e7139684d2118b37f39f9e1617b9d4b6d4113f5ae9b37b4c268bda0735b9ebd53daaad139ce370194c12e35a8c57e2d135577f)
(pk 9 42 0xa373d76d74696dbb9cead5112d7a8a9f1df6ded09a6ca2bd39e5d9fc06d3229f8ce39e66516f1bb144d4e63081f4dca379c6855c5f5af9d15bacadb60e1e98fc74f3920ad59aef3c54088a69ed3b35c7da70dd47e4bd27b2f3a89c185cf1cfda46e754e79a146c5bb9d598dde9f09b344e61aec4d4e673c77e5c73d4c5ed146ac655192119b4ca6cd165bd48be0358caacac75565366d3a73091cf6d4e6af83700e3f56b5ff3ceacaca68734091689ce22d72afb44ecd0489a57ed42523b6b81dc4742a8acac45ef0fb4e927ee9aac4f65e7539e3beaba5c6140824c50b1fae7a96534bc852ead39c6e3e8ca6c4e26824623becaefe4705b17b3e3f0efbd4615aed2eff2f477e79b98a746be27e8b71ad7ad450fe9ed365aae6b93c6b3f95a0e7e957bdda1b86baede27cde0435deea81da2aceaeeab8e8aed5fd13f2b2f6af3a80ce7110a95f139685a3f1354ffcebf))))
(br 163
(pk 0 0 0x0)
(br 113
(pk 0 0 0x0)
(br 207
(pk 8 38 0x1d6f2f427c90725fbd9a1fcb43fcacd7ab0dda6a2404f7a247ee5e3155fe9b58dcac70389e8a1845ad7d95aace28ad31fafe76188b50c1fe891556e256b4d2b45ae358d5dd366e53badbb95ae3068eafdfd86c3861cd2f314b3dc273ad5a67e9a6a8eafccf77aaafeddd9b57a37112d1aff5cca6b8c37ba926e55df4f97d34d0389ec75eb557e1cdf5b84ef2208f11d8eb54a6926e370873ab9ce64062673a96b340e27955c27386d7efed8e67a738f0a3a23f5ab34640e5ed5d5dc899d63cd35c273afebf7f667a736eead168a9f9f1455fe766a8fc95f15b9d404311693883398c51c277e73be1973d0b)
(br 170
(pk 6 31 0x23524828ad735cdd5708838246112d63298feab36cb8451dfd2d5389cfea35593aa94028d0a8bbac54e82d6a5b57aaec56be985b979d43f9ccaa475ebfb0d95f5fbf39cf)
(br 189
(br 87
(pk 7 38 0xfd4e03b3dfe5b7155c2622b2a7d8e9771a9ebd7e862072aded6fe84d05966df0dde6f138735dfbf59466d74b8c99e77d251a1527f2b35b5f1359d426969b5ce6dab0b6fe4e6afbfb35c63f9c611b477eb825559677ce77ec7595afa349cc544d7f6ab16a39f9c26ed450b55a0e6f913ccb4dcf)
(br 161
(pk 0 0 0x0)
(br 93
(pk 9 38 0x22c67eb89643f9de6271d6d29b8d2e312eff3acc4b52d07cdf56ddc7a534fb611a986f31d53914b40e57dfdb5f69889711df65377932da35b634de3da1bfc962a622cbbf389fb2d312ac8a849fb0d234748ab4d7c52aa2dcf0d81bfce12d53f3934e39ccfcf4f289fc1b88b451fed13dcf53c0e334da5caaad1d39c458a42feccf04a8abc4dbd184ab228b54f57939d8a9b0489a2757b8efe1cf2d298fd366f0d8fed51b8255a67b8d5ea39581b8e78e7f1be48506ac7a39f16f31a8e79d6d88baf8e7e5616b5d05b6dbbb8dfd91038febd2ded56b15ab62310d95f39d4e9b0489d44cf5789bfa1f82bb9de3008cccf1b4bc4eda1fc73177fd52c0e676ae5b2f437aab38a2360e667de9be5b071abb6242af7bfa83466ab9db6920c3d57931b008969236debbd6dc42431518d2b69e089679f3b958a2da158965b0e7fa828d6dbeaa519c66897fa9ecad4609b304347f4dc3f321328b7bf39df)
(pk 8 31 0xfc4505ab58b8f5dfcdf54d89a64cc431331e839a8a6d4a33972bf7431db147cd0b9469d1bacfaec62158aedba610ccdd30b2b568dd865780b5c1f93f7b6edaffa249f8eb2b65a9e5b184de43662f68d587f1bc48742409a72987fc6bf995a9d7f1356562a7cc36b9c74f7e827f99d3c9deaacb45fbddcbf65579356e9939758be8635b45f2e5025540216f19c655fd2b6ae72fd60c7bcaafd6bb940215718ca26bc979795e4e34d0cc245a55c77f434d6f8e65f4f559c0ebbee32aed45))))
(br 161
(pk 0 0 0x0)
(br 157
(pk 0 0 0x0)
(br 164
(pk 7 29 0x177d15570651fc0ec5639bbf28c5bd4b93c97dabf837bd5cff45ded13daa3aef62827a2ad8fe97e33f48d1bacea7b8b553f627ebcbc13cfcdac538ff4758a6f427f153c66bc8637e58de1d3f68b8d8abad2c0a5571903912bc65b4472b2f51a451fd586e3faf74f3a8649a57c2af97e739e27)
(br 160
(pk 0 0 0x0)
(br 87
(pk 3 4 0xdf13f695f7e76b)
(br 167
(pk 7 30 0x729c38ab11cd8b7aab6beaa3f9a6d12cf2f47b8a79448d74535ead4c63fbbda63bb44570fd66d2753c1d3f22517088ea884221fd11f5fb76bd1900b4d1a3ab365bfd56451bfc54f15cea7293536368a96d123739e7363939abe1b7f6bf7e7)
(br 156
(pk 6 36 0x3aae82d371191b85595914bd92ab1575c6ba1c719ce1f93ce8c2a83b4d8edb19ab5c46e226f55b5d5e4399893f665ec49b762ef01ff68b74a79d51edddafafdfd95f33c4d009cf)
(br 195
(pk 9 43 0x1f55957ae78b1feeac73e5c7d6563304b6d1a555c34596ca6b771889a9b71ed0f26d85ba45ff7f50ac51fd6cb5677ebe9dc6a076a88ed03bed3a18deb155a3becadcf38c6dbb8cd366b8456e4dcfa736848d773fe44d7295ffd25f3ab588a0bad1e598c7f6be8d4bc16554d824a6ae6012de98efb5ed02eee789ad6cac85e76a64bd55b9df9cdacf0fe1fa0e754b1fc447e0fc6d04398051631d735dce06f54fa12e9e5eb3c1db9c90ae3f84acd966f38e34bbcea9cdac3bc8a358ea7b5cd79d75f33ae56e2235ad148dab2befeda744da0eed38e9dae8929b2ff44245f9256d7dc5399f573cadd555a5d4acea57df9c63d5ff635da8cacee517ae7857d04845ddf518acdcf3ac52cb2da9eab46954369b7ca73d33f5ce679271e1104bbd637ca34a69747bfdaa51da2a1aa77cc4856a1cdcafced37f645190a9264ebf)
(pk 8 27 0x538241f546ef1e7aa923a8d55867ad66d6e24123a64502b25bc8d8bda35a5c1a895ccb612c51cc7eed2163ae6d35ca5fb18d79024ab55628c81eaeb51fa6d156c74d4e2eea56d8cc7330c85aec70ab2b6592b46e99098618f99adb6fd9fb0bdc71cc3a97a6dd7452f52638e9992afca3967eee679b4d0c655378c7ea298531559bd4a3249d3af2062399af4d8a61fc9246e04ebaed56423e93e8adb19b94c39707328c1519657a63eaab8822399b80f5aabb5a253))))))))))))))))))))
(br 159
(br 129
(pk 0 0 0x0)
(br 118
(br 130
(pk 0 0 0x0)
(br 116
(pk 0 0 0x0)
(br 126
(pk 0 0 0x0)
(br 117
(pk 0 0 0x0)
(br 105
(pk 0 0 0x0)
(br 162
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 107
(pk 0 0 0x0)
(br 103
(pk 0 0 0x0)
(br 155
(pk 0 0 0x0)
(br 157
(pk 0 0 0x0)
(br 121
(pk 0 0 0x0)
(br 112
(pk 7 26 0x1e6e78613d754020f072145a0c5cf56c68e7b79d1cf3dff8c573e883479373d6c73e48e7d1957320c56a811b1858a353ae7a8c8465fe2d71a49556edafed0c384e9bd02b15183525fea2e7a3837040639ed6b289)
(br 133
(br 71
(pk 5 16 0x144613cf5b59dcaccde92ef00856b866b7ca1d0245)
(br 115
(pk 5 12 0x17e629aeffbeeab3da873d4de2d985c9b404b30232f9)
(pk 9 32 0x573101f37b84b6cd16d4c6135136cbbbcf299b6ca057ecac8407ccafbd3beaa4bfc3eae4c50c72611cbbe1c2b0d680465f22d8b6622a96579ed218bf21fe98a1dfe6b7ca5256b6ad9bc3b21b516fbe3c1b010c4ca48bffd6dd917e627f75e15fd5d02a0cdb4eb116ffc8642e4f32156c78b2a0f9e79e364243fd1b6e6eb23fe427ec852fa8cf6b9428ca1c31b514d66abe36b9925d9779a38615f9b7cac529418b7763343afd7599a3866115438764be701d51764d8b2c7a5632ad3687970e090cd6f9298c7aff26c156cf6015120e57b7aa3b0fd0eef36d9a9f1a8fc3f70eba1eca011dbfc58d4af3387cf009acbba594f1a43aaad7f8ee0a653fdbcc4315d9fa6d9270bb25e0a30b95135e6c4f27db4cea9ffde394309c6c657aa6613fcafeb3020ab1e5f50fa9d4755cab30ac3f0d98ea8792facad44035a7aac8db8f00afd97d3d44b0ac7eb337d9481874ee416f88797acc39b521a71f9ed9590a6b37a191ffeef473a385b62bb955dfec507b8a6b7e85e4bbb2b2101fd51fa62869266984b302ad008cbe68c0aeef30e1feacae47d61595be547b466b5086d4c2948c8797e6b37d0e8e0c202c7ebfbcd658afd3a8639530ef780c5a8945)))
(pk 0 0 0x0)))))))))))))))
(br 134
(br 133
(pk 3 2 0x22eec3c4d)
(br 101
(pk 7 29 0xefa96bbb3e95907aea16f48da16f2d7168ca9603e15708efa498a37708b464e8f4266b23cf801f379f430dc32874ae721886f4f298edb62d0c37982fc2d764bb69167c451b1db7942b523b9c312162166ede1b6f28d15d08edb4195044a9b196f843d3c4a2b91d405aed4af721a166aac5a4b)
(br 130
(pk 9 52 0x951d5af32d8f4d66f6bb8c640e922ce25ef519759c95acaf93db5d1a0c70edaa5568ae6fd2ba8a31abb0ad97c261a6c25b72bcc9ded657ad913462892b15b402e13790de7a5f2dff8319f9219f30048e67895be77a4c678385fdce44677899a43d1f0188ea22545025f7e5190083d084a0c4ae8e97d62b32da966b09aea0f0080de618c7a426f1a9ca1dce4fb490ccc3de5c94065b69119699615acc7a922d4ee3dd1c2ed358aad4bea324c660137c268fb844787005bc5b0f039ad4b219c88c061b0d1de5de5cf909ee8d890b80c46e30983c362d30c25d2739b8ef39c73f2bcf1ea96424a619de1e99562334be93b600a42bef19568bcace5b0b8cdfe7392a3406373f11bef1e11f4c111def160dc951a1b8586e6f89ce405be562b733d0f986870920d3158a89be6ef3d2f9862312c6b2ef735b6c84863b238b45719199bd174f)
(pk 9 43 0xa27e6376de4bb6c23303a2c1212f3e1b4beb34bd1e565b08a6096c297d66270ddbe97aca2dbc62b2f782c67dbfbd2f7352c2c46f3c97048ef83c5338cb2e272db8d654a3147900bbb361b98c33bf0b11b5ce9adbc8695b94dbf0b04f986679ea53bbef3bd0dbdbc88cdd6acd0eeb88721a137e1f6d8ef9f83283175d75aca5d0fac51e477d091de189d0b6f3452421bb234790db66ff284e1deb30b423be09d227b6cc8b237d25b72aae6b21b148e87c0c1b0cf86cdf4bfdede42186e16de4df5b21406a57299e85c2926b1df258473ab52b8b458c58a5d44dccf58b790ac4b598ec1e61dde97934489dca65a9a15a84db6cd52fbcb2870b9ec2b4bea5b85cb0f8a61258def8ae322d52a2c77d24d74628ef2ab86c8e0937c06e70266f858c88d16de47642a651d59405b94690c44c76e307bfd089d630193e32452ababab281c2764d63710bcb3ab36148ef36ddd82443a94a63b118c98b0af35ab6c7413b08976ffa8b72b0b53b76de447ee1bc47a46e2a734f))))
(br 130
(pk 1 0 0x61)
(br 132
(br 157
(br 112
(br 94
(pk 8 30 0x14f13a9c658b768337c0733adb54fd1b24bd57ce330ee2540883253f84d7e8f1fee79b082d1fc7fefd2fe6ce70bc7db4e33ddb84b2f590ce53c7394d00b15ecdf1efae6aae536cbc0d8b46ac83a69edf2e3629a7271ece7ff5b3fcf56d5fac83556103d68027be995f27b24db47be37e94f3eb194f06dcdfe251b1cf6e0d78c7860d4f8ccf6b3aad8b5617e972601449bd65005ca49b7d6c74aeeff8d3f6b4417c63615dce3d670e3e5fb94f7c7401b2d50b9ce7aa3edab1bf44bbe9881ac512b95aa32b2ad0bbdfadc840a1e01ce966fdfe27ae63fadc26e544d1)
(br 102
(pk 8 25 0x8bd234d96ee81076d028bfa38a2ee18c6831d3be9650c49d207ad53daa0aed20ebab7dab2ae5e188af3655bddecdaab13b8ca2aa883ec80e437be836148a5c6521b17d2f6183c8536da277a9641a8dddc53d8724452ab895d902c995ec55a495ee653828d807d955adcc40ad1657920d37ad886074fbc98277e8b1a8b20eb6ab4d819675682bbf2a9be5fb2ba9cde7b8293d40655a196cd3577d63fff85b6f80ce5927ba4ffa34f71f16c056d46afd3627590756bfcaa138f)
(br 98
(pk 7 24 0xe3f8aac35cc4f5bab5659a055b19256b38fe128f85cad8f06e0c2629cf26ad275bb6b2c647f093cfabbf05b47cc4937c8fe03e0566848c9ec616d0ba70d06a7c484a3fa3e47e3c07834bc077b07a13fe894e0dac887b42e2549311b425ec5bd23f84c89ff112b6644fc4912131f01ccd0909a70d067b1985c15444bd1f1549c64c5fe7fe9056b6132eba2335d8ff7ef5)
(br 90
(pk 7 19 0x15af0de4d468b18b69be1b0ae3e865e1929b9ab4df09f94c4177420618b9576613940ab2416856ec307da3cd5b317db4312ea1ead94a953f637c1600b0c398fe12ff16d0599343d26f986034791957615dec6633ad9be30f93028035b18439c0ab4bf6bb594309e03173c99fd45fe0e0480dc6d31f0173113c318256dff569b)
(br 169
(pk 6 21 0xa5215686dfe03bf1bc25765f83827024f9a97e4b04f942eaba966aa2ead7327dce5cc947f)
(br 113
(pk 7 20 0x13f1ef537afd9a683d5dd656c917c5918c7f860e3f8c31301eae23f16fad2fab46a2bbfce7c51a5fb1285213e25adab42f12b24a11f056f62df97e3985bc579317947beb448075b8b568fe860c7569b)
(br 88
(pk 2 1 0xf69f)
(pk 9 38 0x9f0ced5f820b94a19f56e83449bd5dd5a83594327dbc4e13e2ace18d1221928df1e79383e0af4e0a4b22739f7d36d2c0395d73f0c553d9eff19455590d10db9885527c1d64c5be8624eb3afc0a8a4255959dca8947a0cde0513e5856c31ab62f8f75b989ceb18075695a7aed1398957bf01ec81461c19be04e633e428313c0a7382ff86ab5b1fe943da154aabadc4f0c45c7ff3c4fa3cc65f1bcb9c7b7d12e3e23e7b0f9de6831987acdeabc28272d8343ba056755cab8b9886f71a97171f22c948603d58ffa43137dc61b9b1166f09d124a435fb2af5a12d1988fe2da3e73a3c869956ed5a5afc06cfc085b2190ab39cecb56989bd1e815fa8c967eefa18cdac9a83e95c5637add676284b162146bee2dd5a245bbf218def703ea97f1e2d9edaa42c28143d363fff8f6079be628fac8950218ed108b85b07b9465642e628522dd9c72ada0dfab2618955a1a2dc485707a145bab1fc2d879beb989f7e9b9791e4a4e73dd8633807d0a7871258d136504a8f988ce0f5b90cbb9290141e964fd180f670439f2700a4e895c9b7b17d6c7f16c25a25befc61a565fbdc5b8f90c7fd212a3d16b1f9e0c586b18964656c27b519bdc6c5f27ff54f669a9fa69bfab2522b09))))))))
(br 121
(pk 7 23 0xbf1bc84de774a348df0e043b8fa0958d24bfa37ea968f349fc8d28a96927bd27e21a48eb1595ea87e27a96433dd585b46ddac613657ee29a4221d58fa9781cde218d029965b92a59567f27e8c07518a0c2e3f93bc352d56e329aef64527be18cbc0ab99f97e12361fc20cff76420345a7c2b8bd5b9c5fb5c7d72bdd9b4779)
(br 111
(pk 7 23 0x1590f1dcd5a0dd5bfd95cf86315cad46d106dfb22f93fe62367c2f8277e8febbe3602d59e8ab2aff4e96d4e828d57720c7b2b1feec82a70690dfe3d06fbd7ed5a096563f8afe78a3965dc11316c26ff77ac945f1b656ab64cbb0db79fb63bf6f28b)
(br 123
(pk 8 32 0x1971a136561d03326bab543609a0865aa7abc9836fc75124e4d04c4b9ade5ecac6fdf426fac6f032fe7ecf73e846ab2b7980efcd53ab35d4f44a41fd1fd169210b2de6172ae0c661dc058123f556204e3dbcbbd7014348f25bf41eb7b7c0d6b8da5e2ad9bf35ce8fe253d9f96cab38cfc6f3a5b45a48df1a13049ef49fa6b9d697d68b2d8947f5586c2f82a98c7a7ed62fd5ccf65b0eed2a586c7d04a2c4a3f80d958ed8cd5de493)
(br 126
(pk 5 21 0xfd8a689dfa55ad532e95c634d03bf58cf68f45a0d3a48c2250b8feab)
(br 88
(pk 6 21 0x1de3aabb5c195cb447a59cac7f4bc6fef3bd0ab6fd5703aeaa5b5d16d51fc7eb653d8d737ea4a3d367b)
(br 210
(pk 4 8 0x7f7ecacdf468e8d9bc0151776e7cb)
(br 184
(pk 8 29 0x2347eb23a40b85468d1d6d4262dd98a42f8cb70a775790fe35b7483c0e0bebacce4fc4843a41a3fb9ab4d2862890dbf54c9dfbf47a42acc317bdbb945f0d0a2fbd74aa90d46b3df96689cfdee302b7715cdf5d5aa077cd5c431a3f46771ab4c9df83502334680346cac14802a28159595877a527e6c1fb4f7acacb37c5721a348519b8536caebb88d356aed202ca6a6d4aadbf0c642b84df15c667d7f9de3ab2a35c7ae7b13e33df848da2d2409c3d297fab4866f8357544aed4a07419f15cb27e8b3da480c756d1e25)
(pk 9 29 0x13152857fd272fe6c95bcc66f93db688526210f108286346e335dc60f510ac3a0a4d7821dd07d3cabba2d461a7fa4bf3fa080eb63a69430fdbe629cf3c98b75298e2c7bf07c5b64d1356459f4659fc9126e307aba0d21bf63cd2ae90f544acaeec3f1cef95d6ad161c34bcdf06beb0be9be86366d55c97791947393cc9b2b7e8e896e6690fc7be1ff7d5bfc86b98cdc662f8659bbebb802cfa113aedea18848da3d12aa1d03e7fcc669b3db2b37d76e32fcf486499fa0eff7caea36d544a08fe9265c5d5c27dde719fdfbe5363f9ed45fe3d1f576a582516369225258e70316c5bef47c68a2533bc0c0aff656da27718feb3414fd8ccb31a00ecc98cb28689568ae36d9258df74a0b2b56802869dc0e1881c09641f5eb44b35ddb0acd4a5ccae3fa34df72b7f8d93f768f42096f12939c6c2eda8f1280c12efcfe894585f)))))))))
(br 163
(br 121
(br 162
(pk 4 12 0xbdbd71ac6ae926b758a8f34c3558fefd)
(br 112
(pk 7 19 0x66c9077fa0c36bf15ce7ab807038f5b628063ba05448fab59c5b5a9feb53d83cb930eefd637ebc99fa3c066e38cf60f1b2da8c68c315ccb478d80cde7f8e6ab5fa35c2c54084d673a3345747ad417eec6719abba9de18771b84cb66ff7)
(br 166
(pk 6 18 0xfc74e762bdc3ba3d7e0309a968b41606c6e0f7b2aa0d1756321716dee4b06ce4aabfabb2b)
(pk 9 35 0x510374ecbbf5cdbba2c4f2d8e4ccbac68f6145b7b39d2903c5bbf52a49cea67e5fa88184b55f2b02744a3e1fc88ea1b4991e92529ff187ab919d24a34a7f184a36a0f65d7e8b39df26fa351e5b298b85fe5cb89e277ca3dc6327217288dd5839bf0d96cfc72e758d85574a3625ff18feab47bfc615ab2ba30034dd7f45a436978c96d1e72b1a342f2e7e53ef230976a6b16181e3f4fd9991a33a491a77345103ac63359439cac74cb7b5940eb3a5e268f32c0e9ce71fd567662fafcbf037ba95c65b39edc510747744b603a528e5671dd4530f0ec1f5d0ec5946eb192fedd24bf3f6f34eb539d5630cf86e491dff5593f5762b8dee4b83a559bff9dad4abe339d8af769a503d8aab89a043b0ba9bb86341ebf1bcfc753ef739cab83c6d6c4ba0b0f13be494d2a0554a3b28f9b9a52a759a4aae555586c3a7e5cdece197e306c7f6ae43f668b83f5aaca537d5c74a73bdd561712edc3778632c74fd8be69a30a9d5dcc9b85574fc90d34feac37786ab8d98a7f06f971a6283892de6fa7e0739cf6ab4fa340f1b595c6e48d39f7a20dc13727566f72d8fe06695980d7e46b7d6f11a27ee393f9ef2ea3cadbca1))))
(br 112
(br 162
(pk 6 22 0x1d174f4f9a353d9c21ebf468dd3649aac9c976680b3d927a4b1ec297adc645bfd29e24c329dce4fa5e892b)
(br 113
(pk 7 26 0x69d34d19abbaefaecc9996761dc6f92f263781dbe036fcc9a3e334f27b71be576f266fe29e1c58df1dcda1f124eff9a57f5a2d8ed5aa2174dafc5b818926d1fa58b6aeea2ad07acebfab0b716a5aad240e4a4d8c3259fc8b59c6ae703b895b176b6b7619250876ad5a4fb9d960f4d84cdf1e44a9cf6ff6930c61d79416b2320f37)
(pk 9 34 0xdb983d1abf5c32e4d1e2ae47cf28f53e76281d255a1b6912f192b0efb89c3d7fe37a55a972684bb830613d8ec1e8f128dd3284ce70e1ffa25630b91d417c2dd2a3e0d7e65647b0bfc88412e0be319dbe38dee0f0f5b17cf7cabff4e177ff2ef95390cbc9e768a6a5c763abbe498fe53a1b701d7e3709ae68d1fcf4d0f58f6676d40a5eb70be683f53fcb6b8ff4bf0fe3e3737c8dcd3fff4619847c8cac86e3e755a3db8fdc0773cd97e0354f64a58b098c15829d2ff0eea58951234a153c90e85cf6b5f261ddf4338e9f8131faaef96f30cc98d51a21173722d6a30cdd4756085bee982c5ddc79a06b7d30c842eb566bfd123755fb94ef7558ddce08b3781f4a655c317974fbc9a6dfe738678d28ed4261fc831b3a558eefc59d7e1a35370ea3caac6ef94e18ce270982fa0d3f9a034ed381bef762c9d4952d5ac512aac8b55c073a363f977ee57076b2744e4e483c4a69b73e62d36738dcc3443e50bf56e7be8378638c32c79be7a6bdc3b8f7e6c1ebf19c83b503e5ffe8133)))
(pk 8 31 0xdc20f2dc87a6e3b29b6dd83666b29f8e62c49adafd624b8c5a2ad0e7059fbfeec7a5b6d668f947b34b776822e0929adc51427610e5ade7758d5944a237de47d3bdc8f77a49ec47ace925bbb51a89ed8a83ed2b1ab0487f72f70727d9334d8c479f8dc3bef3913249469c611994d6328dd8ff571ee85be26e3c173d937fe3353838c827f4594787df7e927abe70fda52a541acc7b9f5cc8512d2bb39458ae4fd5819454eef4a779)))
(br 217
(pk 8 30 0x1d0dc313b33ce4fc7a8b498c559bb2b5e84d16e34f832749e071764eb655697099e4fb982c3a0721b49c8e46ccfbaa7d7ecac7a15b912d96ff0ee393f7b86d16bd449ac7d04a386e61d2c5b0627e6ef706cf55d719c2570c73426332ec9ccf6923b2b171ecd6d25b1d8c4723123838732bfc6de780c1267eb80f5c8d9f80d12bf19198e44da44b1d9c396bd3ffea9525bca5cde8d)
(br 121
(br 166
(pk 8 21 0x9c3206df5669f3904f94dd623dd50c94b9fa8c8ed7a27ac58630c1b432aace37429186325539f264f93f563991f2633a3915c2b078d58a6fb9948d84b3b5897a66395ef930c9be9f12e77079d0ee0afdc9eb830d6cd6631e51679f8746218d137c12335d83c65ef864df4f80d7a260dd753b958fd57478f486ff13dd84f03c3a4f446c6476189b886b63347a6e06511f90d1c035113b1556f74a46613f1b92f4240990d1c4e1d92c1395df862718ae7e036959b2b079cd2ca21b06c3ce5372750e186266534761999070d9e218c8dd1c728ddedf2e34190b0a6f99e32bf479383b837563b536562e5587ab2b2d1c7b1b52c7d0ff5c3f02c2b0990f99836393fbf2fceccacf6d2f3270068ee37983cc876f4127f)
(br 112
(pk 7 23 0x5a82e1b18a5755c1c3bee67825867bf864fd9d967e3aa71a896f7048ec7d59d46035bdf8fe13076fdbc3f8925c741f24bf7bc691abfe517d793019ec7d04aaeb530d564bc93714a8576a74a562fac4b0386315daa33d567e3f8ea7d1abf0499)
(br 178
(pk 8 33 0x8d2770c9d46b9690393ac0a354e0113cbb64d960521ddae3e86e8e351d896f0d66aee891fd4607bf1cb587407bf1aabbbc379e25acc3ba24df959ce5fd586c730f864e711a64dee4730f8643c87d5437d21b538bbede1b5586f9627896471dadefc0e7ede42ab91aaae2edc8ec4b05636b2beb3a39b506d1cd692de43a1f9c8da35fe07b58c37b2d473ab04f078d8b84d123791a772b314c50f7f9ad12cb0306d56cb73cf8bb97986278e7472a8dc4b4bb79f7)
(pk 8 31 0x3635bfc54face8d20bab06b4aab54be956d627b17c0e0ba1f09ad5ecbf325f9542eb503a48ef946adf86d3ed74a4d6fac1943cd20c5caa8abae6e32c4b81ce8db79618c3920362f83c416c3034f276613326cbbf4903c0d54628db2b2583ae4271a0d636c33790307fd61edc991e62612c26aa64d959bd38575fb2d6a81690cf56923b13cfe07955ae278730b9ef9ecb533850c35fb54e81cd6135fb5d5252e37196f3c229da436aad71b96a3f93aaaee107565a05bc80d62c36791a25a48d376693f9fc497e2acf9ecd63712fdc09ad53f6c52bbe6b2a8633f599cb9562e11c9bce92fab16156aab1daaf7ecaca5629fc6104b368c1f9b80da6dc721b35a4bdcfa16ab31fd5657781618f7ca5ad897633aa18d3e7e17615c2f71bb14aae031f56ee7))))
(pk 8 26 0x372882e6e9b12d4e13395fd159588cc653b9fac79612b3f192eeae3c9fab9be5ff78bbcb032fc7f58d9326d3e26cc63c8ca03d8c9fbb19e4fc98e247ac3e2db7c4afc9b7d13e02124581d56060b82f3f67109be7bec28fa324fbda9e8de8e43b47efc4fddd5b680d166fbbcc9aae7a0c8cef4c34dbea4985c07bb29a8a0acce47f5f90403ef3d6b85f0ec9b4fd124db51e2181efc8b6f8d80312f7a2d295db2d468faf47d6ad3e8f9f87fd50c9b8e53f197784d3ee4ef6f87e1eb4feb87f1b3bd3e3fbf27d055ac50480dee6f9477f4e458a664f6bf6bed47)))))
(br 162
(pk 0 0 0x0)
(br 121
(pk 0 0 0x0)
(br 157
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 107
(pk 0 0 0x0)
(br 117
(pk 0 0 0x0)
(br 154
(pk 7 37 0x3987f63c2b54b60d56b780473bb8cc55c5b586686921efed4536fc8e65cabcaca6394a48a977c95525fe61211973d058628e6c8c35655b9c53f91565cabcad25cf5102908fa87db018e7b6d5f1cf815e85c3e0b8d6e6791d1f118fef7)
(br 133
(br 112
(br 71
(pk 1 0 0x9b)
(br 171
(pk 5 12 0x28a3c86df050e4523d13c26074b88a5157e03)
(br 182
(pk 5 17 0xaf98b34c25da3a9c2dcdc08c8afd106e48ecea8cd615dce2d3548f0431d203)
(pk 9 38 0x3fc1798d62934d1d9b5115ead96b16fa368716c7a27cf98a057c53a62b17e87a52e29d517dc20f3158917fa2df8666d2c0f03f85bb9bcf6fac0af92dff94d36c3115f6afd9a6be4771b7143989df26f3eabb9fe9b30de18fc7b7d71a1ff9e6f8f1b05bdb7eb37160ea80f63cc43bb4f537cd838c8576aae6ff0141d621313cc236a3f54761ef689f8d4581de4cc562158fead965b59c31459848b7a91ed5837e1d1ae4e1864adf2c2938eeac1e6282314e8ec7d1fa356c3130ac4650cd7288d8613d19ad16cde07bbebfd9b8ab15fb5777cea81c2bc797e8746031fb3e8d739be8b6616b1ec23f558a41f3db36cb18474d6a2435f89c65140e9779a3662ff2a8fa32a27a914260ded0c5ad5a8e0ae09faa57cd7308dbfce80cfd738e73b16cafafeb41b3e830989147d8b0c51c1ba31cede6b351b7353724ff6d1d2aff7488e054921b480d4461810626ada1d218c51c3d07793518678223b9cdbfe133fdaab6036db49a648b6d66679b342b03b2d0605355b48f1a4549184e7439acff5b56b49ea131a8cc065a23c30ed90c646ae6989ab5a189d9d6928c95188f3aa37fa4b4a38610316dace7b5))))
(br 124
(pk 8 35 0xcd36a284745c113d063d1087bd75db0ca5dfa3885b7059268b11ebada6dcba95bb9389e2ac95edc1bc9b95fc0a3b2eb0e54d0e1b175688db51270122c366103097f4faaabb2d753d5bba88ed7f198fdc8ae3d7fcd83f97f925db4cd5555d915516ff212fc8fcd0dafeb3309ac737585473b50e6db26dfc878976d89fcf53b6a4a7d650c07947f9f7eba8c3aa1b1cc12fec9ac4b37c7ee17fbe6b441d5ef0c2186d47eef7f8f50c27516d5d4d5970c3763b20fc9ede4c4b15c7a3fc1ea3b6e50290a83e42a758b6aca8b59a48ae258fc7b568777ad9d3691d56fad5ab2a306a2486645a03)
(br 102
(pk 9 37 0x432adc84fde7e20a9f15bd4b0ac7a87efc0e6b215650a986cad5d198e41ca3c0a69ab291f6c8f310ae9cfc42575746c3fad55c86abd506df0eaacad74180b3d502cad4476aba75681dbe2af57fc3179311f87e4d53218e917ecd2740b6d91aed559a0efd6562aae0eab381edfc130db68d598567093f1fae1543870dc99b9611a62e50cd655854ab43b2b0e1dd7fc1fe6999b7e4db5a21f7b4fe83fab13a055752d253e32b2353f60bfc961bb9fb87f4d71cfebe4df37ad43f4287d519695b1c97e433ebad5af90db2b778c5a4c213e621ead409bcc3588cc8eb58b02caa2a5cf965452ac5532a08c245a7ecfe9b69c65cbe4fd1b2ceb4b3a4fdef0fbb17e84063942a968741656010d9ab4eef29d6c4b30c2b2e1cfe9a5aedb4e32cb7caca45a2ad4bb4737a94a7974923e1c6101855de260aab21fb607beab2d8c82c15a405bcd4a031917eab2affdc9be2584c7e6de90160af980cb1a5d7ef35cc6c8dfd313560430a10ab0402f94181485e60337a2839d844b7f8792fb61c35cdc20171d5f25b1d352f4b0a040f05697980d4a43637f)
(pk 8 30 0x1894ee75594fa44b1cd68cac5ae357fbe50e430d9ac61bf4ee7a8638ab3aae1cc02cb06b2b1ce6122eb473b5be4d5187490d737f9446143ac46efe57515de6eedb4698aaba8c1aba9cfe66d35316c9ac2cb2915e7d1a870d93f46b25d5ce79e14dba470ed06773bf3f1550eab39f777227d7f7b70bfd95a297e5fdd9ced7052fc8bcaeb49b43fd2ac3606e3d5745379ac87739fe0ad736f0a8d6965612fbccad4ecc569fa651935fcf2ceac1aa35d82b45f79aca630ad976d5514ee3d1f94d6735b2cb39cf160d7f87eb6ad18430e56b3357e473e92189a48552d9b63c866b228b6022ad91c86ace36b9bbe1face155bfae513a4e68610c69e5c30a1))))
(pk 0 0 0x0))))))))))))))
(br 155
(br 137
(br 166
(br 136
(pk 5 20 0x598eb9199ee9dde6fbddbca35f538ed59c227e897f8dc651f0d6f54f)
(br 94
(pk 7 24 0x5baf90a09efb4d126bfde7b59834785ad65d92dbc94fcacaf35c684e46411d37cd68d12ed36b4986c71f47af0d1a8f35b2b438b7883bdb4621a0d07d3ecad1e2519a1c546b57bfc65c4f62347a35bc896f51f0b5c847828d45)
(pk 9 29 0x9f22b4d764ad1efadbc8de5157a23394c4ca2caa53cbabdc5a655a6be2d47c12de74965232283975914235df29d853e0deea682faaf4615df3d8b91cd7c448fded917bee7b91006ed06e55947c86ddc46551dd784535f2ed51833cad2a7ff88d7b22937d77c5753ae195596fad5e47b468ae3d9197d7f4d19d4e6f95575f2a9ef72bce93deed46daaf2705ece03e99223753d4dc652e4d77d46b2913631848a7b5df536e82f8247d19db630866b2f6172caa9329da8c8adb1a13e44cc10b1d3ca8e53cabb2c2eaf51acf1fa87630e988919039559732b15a6a75948cd7ca79178b68ef5cd76da6da65320cc27b0ba9e521efaebbe4ad8af36fb4f08a9a175947b6a8d0446250ca2a3ed23bbd1a7aea5846bc7645518d704a78e896f47b231af6907ee4f0e17593fb8355e69e9595dab419875920ebe346e176f2e471e5449afa46722a1f3df7d567669cbb484baeefab576af97853e9c7d2291a847944eb1a08cc742ab26bef62d08ef5958c30e16b906a3e16af5a62704bcfdc6d72a3eff21c39cd9c8a62f89cf642bb3bc7)))
(pk 8 35 0x3347f048128e0f0bbdc2722d2a7815cd1d59cde8b03a5e826fb94271738d921e9e34aa849c4c84712239b99bfe393f0576a3e43ded3abe731b6731929b4a35ae30ad576bd53c4c1bc9cc8d383789398dc1ad84c93993a9e01f39acc2e271daf69d4b12a346a33a55eb566b4c7f6baed5baf8239cc31d225a35bc9b48954613954c7f491b8c2828d098fdca0567449bdae8fb2b5589577dee8ea78256ad33dabd7ad7d0bf39145a83))
(br 164
(pk 7 36 0x237f3996d4181de64d1fb5cfce32bf5688d5d57b1c3dca1377462b230b791fddea78e9f9c3e43ff3abcb9536baca6a96ab11bb39d1a47596f27eab89a7e717449cd3deeaf0dd104af5afa9caf815fdbf42f)
(br 134
(br 130
(pk 7 31 0x16e0f79b74a6db1eab46a8340a6cf68937a485d1e8b22a3ebf579c84a86738a29f0bf7be58eb709d1d07db697d16928d22fb90644a26e3bcde9e06fbc4a47858bb2552c260f45b8a1682db33)
(br 111
(pk 4 14 0x136748e618cafdbcb4c466b3789687656ef)
(br 126
(pk 4 13 0x4f8ef9bd95855169245417c986a357d1)
(br 115
(pk 6 18 0x1e72d766a0c12bf0da091556871da341553c76090da35af642534894e28a51c6aace4d617a70ff750e8366b5d1cb3b642af)
(br 161
(pk 5 19 0x176230aa257ed84850d93f4b0b46914d3069db6cd04aadae3be25)
(br 97
(pk 6 27 0x28ad64c1dd8ef85fd2a32d4ae87d6347a244f4084644e69e29f06f617668245dd3da67d730ff4c9f1b468ec86af)
(pk 9 38 0x10a3a214bb1d4297d4b0eea51a898461b8208d0a28850405beac29264ea153f08f17c8bbbf64b356aea528913821222372835125ba7530eca1d1b07b617d44e3be2fc65ca7be015993a874d193b64e5230aa1d4b7d525958efa9d3c34d38dd0f4f33186b984537e3379894c32a8544f63191df091ec6412deda11214d8328251233f27794f422e412c89c68b284de328752d653df46a08052477e0c3ddd8c83ddebfb5046ed4b44a654145a34874c1ae1e27dda254b4094e77c5fdd9b94ed763ad5076402f4c2f4f559a608955e8fd109bb23e457a2b246533da0c2ed32c8d90b5769cd672bfa781cd0b52aefa6e9ef9299ecc81de9f0e4322823ef575a659bb9948bab04e094e77c4bba77812d32ecdfbcbf15a3c7a5f9fab4c984c4cb76779aab5570be5a0fb847acbe114304a354b08c143836de41d349b2ae8a609f9528231eaf5a86cb30f9585e8f9975653da68d5d9bc4e61805f31677b499858ef8968c695da3ca32150e82177de97c7eb704b4d0f7e6982a5016851a5f89932eeaca6f569a63e9277a296f565daad3a887ef01b277a0d6537a083d56d2173229f32a3e1fb3786df2b291c2c77c4a4b02f97677df2bf77a1d64bf0fdb)))))))
(br 130
(pk 0 0 0x0)
(br 129
(pk 0 0 0x0)
(br 114
(pk 0 0 0x0)
(br 132
(br 121
(br 169
(pk 8 26 0x1f8abee42b856679ed8ab9580a361129cc918476ee509e5579e561b7163b96bb6c1b0535b2b3af0cf3638eb8b5c0c55923fa739d6f3e0e87d02c64e71badc474e0263b940b561f8cb1576cae8c1b6564091aac6118b0c551f801135b919ae3191abe8f43f92258aea30da7d57ba004b7233fb501f76b38059a157775d4625adc068d119fc7be4193d3eb329a1dd0264c4b01ace8d569bcd26e73bdd571707fab09ebb3a30ca6b1c5c4494b9fd6f21f8ea04036b12d46c70980a7f09fca87ca7abace7efb94ede8e253eefd5b98606cc3ab06c32b84def96b3de342784cdeff89019575a014e913dfc31911ab51ba5b940fe205e25ce11231b6a77c8c85f5d83c4e477ba35fa891137bd)
(pk 9 35 0x22232a8ae27dd62743e0d5d91d363739dcaf930d9afd408fd5abd8449ecac0aef7fa759679f1a0134c2c3f48cfe9639dd08ce51b5611b591a23173f49602de81f1e5b89cf6f98100a375ba9cfc02df0611bf5297d63101aac3863751aeae54083d4ab52567391eae11dfa0f37d3aad6a73a97dc39d7a2e33b2dbca4a34450fa3c9312d4ab5216f6db63a04def715d4712017815d4f77acaca680c7f568fd56f972a254b6bbf41773b887fa4173207e29ace4618351b79073dc1ead19186fd5b80ac65cac8ea8918a49ce3f9f3f56ab72a88c2e3d9c83d295b8476a6b23da45cfdb6c701f2b37a4b7904a8d3fe63f7dc7d6c2279866b396e846051bb488bd22339ca6ace9f12c7f711d19bdcf7bdfd469e6d60287a48bac4613f424fdd708f3441deb94f63f499068b476d8392711b31b34147bfd7980485c6824c31f5026ba703c7eba828632fa0be948bbcd8a6b1137c9315d629f6e9b74e30a0412b2b2c6201256d766c783a6b3911c19ba1e4ac025de958b5d3f6a07a9e8c0169d57ee6b71696d83ce3ca923fa3546729beddd02cd5183c8c31ddc70622edd1fdb65551926b3a6d1e4ac02b13913c8ecd6b97b8e6ba51b))
(br 115
(pk 9 32 0x3793ea036381c4b5bb4d38b7779dad57623bd80f8d42e7e55ef43f371cfb94e692e62e7e4a8f8315d98db0bfd05aba55595f28292ef6d29b49c80c8eb763a7c5e93a3e4eab7b5512cc94db46cd04bdeac4355b8a9625acec530f97a0e5ee38bcacdfe239eb1223eac4ea75986a7cb3d11aa8cfc8347b6c109aae2ca3f7a25d232eecf4ab69031eada6e23af4fe0391fbc44bd47c7ff711c7ef718a6dca3324caa3fbccf73d895e790c460c23440e5190da5e6074db972c3f81b911756ef53bcf2cd3bb8863b5e1b5c66a72cded753f12f9f99394957652f6ae6bd959c559ec5e8cbd42b84facfe222ea7f0fe76e46a35e91acef17a235b492c779cd59c40bb44b458fe7a37c7e6e37fa0d8c76d431ed7a0e556b9568e3d23f969e443258d45b83bc3298cdaecb2a8971ed23dd9cfc5e91c12cd028cc6ad2b38dc934898937a1ba711e08d237de69a2156f953a181cd345e5751aa8df5ace554f2a2d2ef3f257b87fbc88886070b)
(br 163
(pk 8 26 0x5b91f0448e250fa9623e81629554b55c49faad1e0e0391b17c4b5a856135b955c43419fd7b3783c52eaf4c1a491f9f2488a9c17535060bd5846c3408ee89fb5a691147a9d968d7e9b906da3b4485c6e4e11aa68348537b4962753e41d5b341c8ffd2a827dcf711a1f1f9284183c7bdcaaff23e343b9074b04a4a7c3bb4f77b01eaecd23c88dc9781c1e23a436f4bdeaf4452d246a19ffc58a21ff584554a7e3a867beacaab2153ecd65947491e0ef7251b)
(pk 9 28 0x15a8d117d5965506aae350188c438b237dc22b2abbdce81d2346d4b729a6610d6ea73f2504b34204fea7568871eab079fbdc6aa27ba3c1e336eea72a889bca7b203dba89d16a7ee2278d5455a1311893c3595f3ade3e0c7dc45171a38aacfc751e4e11e1f15dfe6f81c45b5bb9c6d42bd5856a20d7b92c186fdd5384c645bd5d658aa72149d30d128d1a8cf483cc8a94626fb79a49c5734c4b36890c4307128cc3fad30d1f04c916e0e3f214be80e2669ff34d6a250292033d888951e330ea1a3e099f01a7fc9e26f65aae2e7b4163516b257d19a940dba9177ed8e0bc7db4dd07d923f1a3fe905d1f3f00624428396a1fc1912ace306b2220bcf844cc8e8604bb4c556b23f8631f0905c4a5d93e68df23e7e0922f881c44851fd67f492c538a18fc619281d444e0fa701cbe8feb537fb97559277c5039567b46fb8df594316795fbc4b244b21e4907939d1b))))
(br 174
(pk 0 0 0x0)
(br 158
(pk 0 0 0x0)
(br 136
(br 123
(br 154
(br 60
(pk 5 21 0x3956e53008620e32a28f01acf1645e28facd5e896f75fbcd3e1334c9)
(br 116
(pk 7 30 0x4eaaf469640598d75914a96f9575ef8edba4e71f5732c6122e6afd23f1702455420166e2802959b4153600acd107ad0e4f6c63a171578159a21da032569b00a8d9965b6161db6b6cd20aa63223d1602278dfc465b53618804ed8a1dd621dabd4cc5091bcb3c426a22329a25ac42af171f4313f34edb344599d5e6f47d9843e21735a5e328f03b72ae8d52bdc464b)
(pk 9 33 0x37638c4e4f552c7a171934aa91db919b9ae92ddac64d39a3332e9662c785ddc9f9a670c5734cf8f7dce18ca4319e7667992c8d3d18e59b7197bf1639c1c73fb86227bdc6672811f51ebb52ee97eaf18a2dbe8aeaba251e5feb7118dc97b9d092f91a62dd6dabd0b588c8980773b888c26a2fa896db0116e6ef703c96f2994b069ad1a4acb2b744b680a6d3ba8a3c860cda4fcd662d2b2c4b2decc12abab53e2dfc3658f5d242de431f5b79213e3cdc0d695b8994a64313d1bcd635e2ff83fd3161fb4b908d4527dcf70ff483d180c0d3ea6b490db0a466a58b18e3d42eab8156ede098b7f90d3c8216f7fc5f11b94b3be905cd6ad158466a7d4f4075236930cd61582f838c296f1635fab4d946fa6f92b29ce335280d96ad5fbcc14831b747900814aa33445f2148c8cecd039f9a40f1a695b8fdde8a603b9d7e031b9cbc362aca35fd665)))
(br 119
(br 112
(pk 8 19 0x10f29e7a49f9af1a7172e900784cd8912bff3cf05252f3da551c5bd7e3f2dc95bd8dc03f1abf672b596e6ac51ecd61d26eb0c04ecfd12bd2dffddade6b70a0925fba4122179aca8f1fb36bc018d026fd9251ab29a802fd3334b5d76b20caf66934d7e28b2c3e335fb691e92de1cccd016287ec6b6e47b487f2f468291bef8e331fa0b89b6de6203e16101e48d48dc5235ac6b49f7315aeb26e1f8fffa46bf47ecf3dc40e35b28d792868886712be3532eba96a337b1483ee519b8df37e935ca3011aa88fd97244584d94e28d3cc259b6f0b)
(br 111
(pk 2 1 0x17e07)
(br 116
(pk 7 27 0x458fc857501f46f140b84861cebb78d4f534838e777024f5694bee663a96e102b7c7aabdba0203815a4f5708052638749187d890e5fdc7256072aa5eb26fa2403361ebc417d6324c57298241a69a57f90ab3bc3518563533608fdfa438580e235991bfb44d38a1f9c4312366f2b6b14d64347abdfe18d1b712c51ff3d)
(pk 9 32 0x1752ea41a34ee07492a932c58dfc25997e943e37e290cd671378d4dc16f7551e901890dc145d42b4ca83a7fc1be7f8c7846d345d78a7d8a07a22c83932c78de8b29e28248b85bfcffaf2eba5042bfedf8f3a27b59786626f1d9ad65c59aa379e354958b6d8e6bfd485869af176e42d6f70cb3766b8298bfa53d29faa7531a6b858b0449a215aeca6b2d7070d706b791b689ea74fa49ac6bb2abd3c81dc4a52ea6fb781dea5b97353b781f06adf1666a980d859669d5e0582378354e2b03427a9ec8168c534159a9daeb3fba5fe42cb98d54a82cd35d9adec2b6c17e8862a34123336ecc537d9ab129aececc5cb0046fa35e4111fe9b69f7ea8c760a715c3d26e3371466468db0d18a346f9befa8b337cf22ee19f5cb1a87ad9d263d799af0e16de1aacd451a69cd8242c3f6a62c7041c352e7e1a88ed07919b14c980ffedf9f8cb70b34b2e1e51ea6c8d5e544959ad0faca9f7fa772cf1389b9c63c0ee46dd95b9ef79))))
(br 109
(br 92
(pk 7 20 0x572f24631716148ecaa3d459e18771ea36f54b214e2f0d167b91a999b0791ee048d5ea2c5854a395ee31f35ea34cb89018383df0c756366a347ede594ee7285fbb2164ef8ebd5b9163f4e86b6d9a4584919641c5f634119d13e75e9bd98dfa42bc304fbe9)
(pk 9 27 0x29c669fa3eb4fded12a2fd0cc1c3fd27be3b1af0c2b9e98bfe69b32194b3f5e1a25a4edba3a158775e59d942c551db35fa33a7cb08c0fee067758d119931efc33df7b83f66638d038fc1a7507913710f42b46deb79d712cb329e348d5ea1515784c2e358b08c3b7ab3fa8db66f9b74854eda3a729b195909977d28d3ae6cb5d7750b08cdbabda161441488dbbefa8f659ed4bc51551b5fae1718a0be6bd790d7afa8861bbe87e6edab36f36e03714268921908d4e56647c68e94e131d3119593b14eb3c75cdb54446e23aaf42c2e5d4af8db72dcc4767d3405775f36d5141f1da3c6e3559dc30ec3bb21c91868ddbcacc239e485bd4c7da11dbabf480acfc17f6cd7cd6ebcf2eae51e4069fa5ffa8627a131a9a6c62587e03e258f4e426dd57563a5216f3e1875e7a341c6be3ae6e22351449cede41a330d345f3a84f3e16c511f755162c69a4df19511f8b876f3b191a0e5903add8ec547964fdbc8cec43f358b6f096c57b84d16f0d75038c70ba8aa8f46ee23b1ab35bcd2e4299db1b791f51e85))
(pk 9 37 0x8d1fd12cb1f85dc804398d709beff07031f5cfeb992b82d6300bcdca893945c6443077d51642095ba7d251a39379ecdce7dacbe2491b8fe8b5ce1636ef516554ee9f46b2c02073a1fa868f6585cf0c14c98764b4f9f9ce85955bc8bc819c6ae0d5781735cf0f34d342b46896356f3b373f3ea7d577590dfaefad1a6fbe64a96449e8df166d9085cfe1db5889e257236ce1fd9ab4f971721ba061f0b76b9d9fab426fd1eacd163f8698a0d56bf4d6bd393a6d8fd9a02c8426728d9f08a44bbd06876e6bc8e172aa6ba0818a546a25fa02d75594dd5ab3bfcaa0359d5c46b5d05c6f4261fcfd651f4895e81839afbcd101c37f137d6e0105c6f3fadc020e371cdc30ff57da5565835bcaf748fad044b3af35953eb31f50b30dfab3a1f358df1ade4de627dc7086e7e3f86e0de35247a2634d3ea6f2a808cbe5fa073f4cb12497c98beedf185bd2250c59f269a323d49458df7afde246b90fe088b895e8180f57a27b6923))))
(br 126
(pk 8 31 0x177a44fc719add2476dd52a52d701fa41cceca5a31e856696f09ce47d03b2e4bead74dadc0207f0eda043df3f2316ea572aced9ba88d80d16595044c668da2446a31b94f5f7b8bb0af9bae8f264d646e3f603ea58560fd9efadf6c9eb239f87f443fd84f3faa95ba530291ec26a27bedd07814b6c666fb358d32bddfa8bbf07be4b0ebe6b7563176dedd193d8ccf7d32addf5ed9e7117c9ebbf35876f3e3daf88c3f03595fa42a8d3e8293de11fb6738636e90ac77b81da5c2deb2a2d466b7ea08d526f4fab617eacaa34117)
(br 111
(br 169
(br 154
(pk 7 25 0x1c8170e2304724ce074ca6b15f6f6da113a341546f98041e378576105c46f903bcc0227dd10eaf8544e8508446320f6c2ad115746ebe737bcd5f2044e27b93587746e682f7a0981de18e55f4f9bc858203df8e4fe2099c66f3468fe7d02e4f358fe4ad8e7be377cb74640285d90df64a58242af5e18541592fa91a7f31)
(pk 9 37 0x2a46029d37aca5e1cdf28113d08041e2721f346eaf628c648afa0495be44f638044ea7a55943b046f9f21605d735a1f046271232c4605b9a9d65254f0701e92413e9180c6fd735815644f2237d98476c05da429ae8d3f95dc3ebc32359bf2efa9dc808d5f81378c9ad1e504f54da0b0cd058babc39a11fdb0a5e13ff492020043b8fe19c0e6bcdbad854a4e65a5eb9b75fbf531c7443f4f3d5047d21e8e0423419209afc5c1f4072cc4c710f3034f7ca1f2ca4465b0a5e9b77bf6c8bac88cc6218b78afc08fe63d90f14f8d232b3184d24c730dbab989e896637194a7a9a84c7cd29fb0827650769f2f3599697c742a9e4df11231fc8d63a48e90263aa113dba3dff325f98ccbb2f9e663fd02eb92f234446f426b138f481cd25fc72fdbe3eeba494f15214d861c1cfea3ccec120625651be8cbf136460119c4e40879d0ebd4c5cb57e9d54c724b5d0f86684e8fa6bdf8147f393d4d7fe18ea2b8152fd72488f150ea31b98b04d615d050e6f51a8be1d92428390fe1acb7a0c7c5bf44845be07398d492f76c8d6b5943197f0e4957c3fe4abeb2b15123f81d1a46eb8f572492be0743e896ba9ebfcb1bd9967571c8460a367cdad7051b))
(br 154
(br 165
(pk 8 25 0x2344e8f1191b7581d02133482a9e7d44ec342aebe485ed0094f320f20b61cd0db0ede824280e9c924329e3461898a83f8ccc9a65215f5c543a0dfa3577d0b7cb7748054e25a6515cc98c8f4cd277d4fafd6a78df3eda156d80eec4263c953de7a8de1aca95766f1a925b56402f909a16030249c7d65e92492c433e416687ac3ccb0fb050edd01b924b348c5f99bea7aaf92466a765b34558d6c2618feafbd)
(br 157
(pk 8 26 0x1e6a61e09938caf51a6176857f34810f3782807cd79ec266e95f38cd811dc7bf6453fa902b2b187758814fe638fe31029b63eec333719b0ebb1fd7a598dbf004623f87320c0afdb4ce19138027f2ce3d7837b34a2494d635f3877cd786d8427338c9bd763fa95f559278022fec9e77affc7a710e3d00b6d96eebb4a4671384c7f19528cca7ba799f461a94822343bea49d38e41339b4148d3f95f00b022330da5f232013309)
(pk 8 21 0x21c7f4133443655f3911be7968daf439ac0e5fa19bea3098e76886cd59925781d402124e5db7787c3f9f7498a139f11b966b39236bdb692c51bfea2145427a995fa788d03dfde812f30e60ac095e02f91f50fff82ada3398f9a3f9c8cc7d14d5f054af93c391511b68dd0e1353d92ec57c26fcc9b42799052aebb409bc538d02a29c395fa7c78bbd28d8269189fd7a36ecc2a3d4fa4a1c7d798e63dce1fc88313f9383179e682fac6b11f5b653da21ce6cdb57a2339cccdb3cc9f151395f09cfea6bd051860c3c724c15b6da27188c9039aa6693f8fa30ec9bc4de653416aeaf9c0eafb2c461dcc3189ca1cd22e72fe391f4f574c79963466bd1f6fc4bd8b1a8f494f9861213bcc07cf3492fe5e18c4edb6f0ee3334a14846fbd5742a53a70f)))
(br 124
(br 119
(pk 7 27 0x59dfa940ab247dc37d6af01f1988a8d65215b40fc75fa1f5d6cd570084ebf6fa8c31bcc928509e3d123d85e63e9e29f4b5e42d4f9f06fd9e3b6afd651e99cc70529c888f42c0aa78fab1b7d798978ffb0ed708dbcbf6d0720b915f04fe37)
(pk 9 27 0x32c320e84b24bf5c0a1720b33c73d84eac7f30f0ebcdba1794aca40967318669e53512b2d3897a9f1c1e89615058a7e390d3682c7d1ba14a4d3960303cc753e580b1f56301be5291705de66fb7e948978bc9478ae83e0355c6f9a49249cbcc67d3650e85c54126a6a52faaa9fc07e6a9dd99665aab2614e92deaba0faab74a63ea3ca717528bbf347a4d920d8df559406371fc264b4396487658c8ba0b07a1498ba6c4370ca61cc7f55ca7995faba0be15635512c7a25f17a74a50b3e409d545cf68447efb64f9948aa1e47eb9af5d2c9097d47fd63f8486ea747e687a063cf6f09abc82f986336e94d635388ea1233a8d9a25a27cc8cbb7981c9d4e53e1512b27fcc123313aba7524099480d6519cd20a3f9131cf7d02b2638f4dbb1087b0a22de0799cbb0101c9ca4a631ecc279a3f8750e89396eeab8b98e4b2fc1e22125d81d780ba163814c98961e705bf34077633847750e5331f5c13b4c515c0a27579ec672990939357435156159a0eca497e3954672142307fcdaeb36dfd))
(br 119
(pk 7 21 0xbfb314cdb9f7ea8c8886852ce0aae5fa0bfcf4b36b871b88ca7b95d91e0634b1e2b83d65fb3ef31a88d7ecbed3f1d7f1a31dbc1e6b3fd7b05fabbb284e63d3e480946c1070ae0753d7a0d658dcd672fd4fbfdb642a4acbae4694b7a0d4be59820559aca55359c8e7fd5e7f)
(br 179
(pk 8 31 0xbdbfb2531f6ed242a6396447d9c7bf03c2fa6d12331a10279bddf81d6773090e6e6bbaf210b315df5889d2f2577309e6417c7d594dfe904de29b7a53b183931049ec3c84df22638280fbf172ec2e056bbf42a49966f7ea0125f3ef0c2636903896a77fb78ae05203e3d778dc74319ea9233a65215f5411beb35bc3d826380b4a36f42a7d7f48d53870fadea0c38547f6b846eeca3903)
(br 163
(pk 0 0 0x0)
(br 112
(pk 6 21 0x3482441fcb1ea77df44b6f0e910ba5f0f6348dcd78687bf1aa083a0f243da321ebcd7fd5947f)
(br 184
(pk 9 32 0xe7ac3f1d0219dec7d31d0a95460be538d7cb6d3607a05f2279269b66353d557666992c63a68c531eee34a62a90ab49d4a6743c73e634090c0d7a8cb8d3cc9d4cb739ad3c878c35d763235ea37722183ccd909dbe0310564df1f5bcc981f2f8f5e1888c9f5f78d78d412ba6cc7409094c862218f34ef2591804cc6bb236c831b7c2c18dfc48bf0f57431b6d98d769f1cb1d0bb37c94c6469b331c64e8f47d32e9e6fa7cbf739b6448d2313ac2eca8d65008387ad946c912f3a0ed8c8a1489088cd42895c36f41216fc8d9f00aca931e1ce93499a31bb42dbc4b37d129f192369e73a0f93bc165f50265fd62b80cd3652152546011703abf21552fc5cbf85afa6b798e8527d4ab2d8df5412481c8c572ca99b0a165522330e1cee4450b118a90ebf2fc8c448559546db08e3c8d1711a23828f5958b6308c1ffd)
(pk 8 25 0x115df7e58960711bea3ea3d4a1d3182c52089a0f80fa70de187504ae111544e32a513c44bb0f42df5039d30c66892c91e565de09cb2ea574481e348f59568344b21b6ca631d0923042a6e38cbea85b342636da24318af04d707abc88c3a094ea97a16f0d1262de5dacb6d4a0499027bec6598ea988437d3c6f31c6f7bfae420cb76fab6ecbc309f07c123481eecf7d0b19b6c2f8135e4092abc311dcc824b58e650a2fb794c4e7563429b642fa896f0dde82d2cd01eaa2ba3d0b4d8cd9c3885fd)))))))))
(br 105
(br 119
(br 116
(pk 8 34 0xf6a20cc12db2131b72eb46f3c6a272abea53dac5e4e46bc5411d8896f59cdf3941f5f3a657093861a4e1f14ee6b8acd666c1297c30c78ba5a5f1aa0b0290a242b10fd5b6cdfec82e52239f417f4d2e2f147d41f2149172f8d570d7ce5f4c9a77068bc82fa52c2915de1a6570946099ad78f7d615975e231f4ff6614a1df88da7b6c1a3b0ad1e4335a08bc8e7c33d2c8fa0134dd48d69ce4cce4d5417d1ee15123e240a0e2dcc5fee35e18f402a32378beb259055f1a6344b1e9adc43ebd31a379ab8896b7358f4c5be85607d7c0be8dfd)
(pk 9 29 0x8d1be86856175bfdf6352f8f5bd3291aa6a37d4d6132dfa898b14030420e398fe846dfa658f71519ad0a4bf395e4cd6a7e2e594f3cdfac520c6dfb88566b3397e310636f043bcb2dcdf6c8f1ae335d512f3cc5977e159ad329bc1c6fab262a0b5c2b7d485dd8ce59ba9f9054c053fb7e5d66551aa80a79ef6338cd3b9be7e476bb84821e03e069db0a4b3328f7121fd2c0d072987e2bbf51e923d4f296996fc3f4335f2ce5c4a3fd2ff49afeb014a96097f6a75281c8544de3362a3d1246d186f31416fa8258a7afad3292c8f412243f7a97f3294c027872f7be2970512852413b211fdc133a22fa8e2c8b3fb62a2d04763ddfa94f53280f9ac8b02785bc3d2f2299be361c826f18c6f175ab090a5e4df5b7d658347a43a189664c570acb7e37e4bc046729a8ce4d7af87e03c7b4873359ed1b244a7343f0acbf693b531b14a1f1c8fe101c4be870e82120261c6a159bfeb21ffb01d0876bf517f6824b107343ba95ba15a9dae42fecce43b2d9b255f))
(br 103
(br 154
(pk 8 30 0x2357a5e98607568cc358d0f01f7be3b19efd290c50a58520bd2c2b29e3edd87770d2483b603c5c02a58cc0edb70b34670291a8c656a37eb2347ec2a709bc6701ef52905ccd9a8d41a32fd4c3f4941130246fc7397287302ac6f919c8b3b588de314255eec8b008d7ea5dd9063166b5d8854e0f88442671701d62c277872f0094c530f15840a46ba5a53ba0bc167d76c3b59cd05f1f4fe0783fbfbad9a420172be431a8d7a1f8a94c27961cc58fc0c0b8aafc7f19dba0941378d55f)
(pk 9 28 0x6f171f85479e994fd2f0753153c31b78347d0ac07c6fef20f864291fbe7eb91a3959068636f411fc580520ea3ff3feb17edbc2a218b1f8ec1f22e22f88e316db3417c7eaee15aec3a8d3d90d90ee721f9f46ff0c8b11823781fdf45de5b347f1f866d7048de841eaa32dbc868da70cb6f7d41c98fe621c8feb76f1fc586f0911a532d16213fb345dfa375bd63669edca09d2d903f71a116fade357863e8fd9afd827672a9cbb0ed3bf60b0a3fa981f4c4b709b982f81eb76bb758552a0aa87f765cc73334ed7596fca22c3ebc99b2f1c651dbd29ef510e5e639dd92efb344e0ea3319ca685fbe77e0a81d75fa301b7e1d0bf281b0b22c766a189fca7220bfca8c0a0e0117e7d764e8b32f0925f2942c83fa055b904ce41ce4cf3c1d4615bc314bbf4109814d4bf411731d4a59fc3fc1f4becd0894ab86ae8bb8ac226bb53bea0b8aca3f335c44e8aa66d1a97245435493e9de357087ede4c8523ae2ad21888aeeb8ac6f4be0e4f5a0f854ef921ddf45f8acce66d1842aacd1d83d6edd049ff5f29c0389e69e7f99fabe0bbcd8ebb6ebbc7f2104a9c048af5f1d03))
(br 87
(br 109
(pk 9 28 0x1eff9dbf9f6563528fa2ca1d7cf3350c85c8e87414a4745846633879e39a3c7d427622fcffd2ddafb17149afe69043bb13d09dfa330bed8af8ee24b77e9e7abef35d51235130ce2be76b86a56fa316da0a2cd7f320d3876a63f883eaff15df9335c15f37e81caf8cec5227ad314adcf7db60eaf356afa2f50f9ab229b37f41e1e8541f4e591fcde8e6695fb742c23cc9276453fd43b5f07b37cc21d7cfa415daced8f3f356edb412f7f4b72b08550e339fbd98a3fb617d5fa1fb378deaf8fa37c3a0849befec29955732172a5233b702be79a6b90bf321093cd2f3b16edf0e72826ea1da4c6ffec3ba525f761d96ede55528fd1cb753ac884c45c0966854b723aed9a874117c4753265face4b7175905784c5ad05dfeaa56b84c2a0973291d4d08b7996117c271f832a951ebb0a9e7aec29a63c735f11569be55390982b0b709fc2a8b0a1d120e16f08beab09f94b8b4396e7b041abcf153784d044b1d21d4e7a43e6abf020bba966df863253b70ec5497eb9ca0e79eaf88417c62948fdc26a22d08fe2b09efa96aeb5ff4a740b1c1e5935b114e31b76da52337d6ad14f167acb01e1caf8622a53fecfecb21e170d55f8590b6ba5e3390a27ceeb)
(pk 7 24 0x66d3beade994a70fafaec7ed73c3087c31d44a4c38aa08917f1e1692727a8d54a498ede783dbafd13248b82e125f415439d212166e02b1333a1c2e82bb53824748524be9122a644e1b5f8779f157c8242dc2f0c0edecd49bd2160971113f82e359fd8a87709c282e27a8d0995f4907f859ace5f51ae96e287056a5abe4ca2be7f03e66c9111521657cdffb))
(br 107
(pk 7 23 0x2957679adc7098edb2dfaef5dbeb12098094477ae821f818ded7e1ce52cf036472be876f63f0367ce2ee72229dcc9ab532a8c2b35ff37d59644f7a0b01f41378555f289bddecb58cd67b1d896d7d8a57c343b0355765ae1ace11ef3268757c2bef67e6fa878253cc4f315019d)
(br 91
(pk 9 27 0x38bdf19814352919d9afec3b726f1ef816c60eabf6ddc4e1d20f8ad3a2104dbac6332380e777e0bc84abe04b91f81d482be9f58c5bebdfcd056496ec5fec34f31315f8f018af91e157e177b771381509d5e80f94de095fa8e1cbf0a8fc0e72fed466f2fe2d1e13019ac0876d61fd450e0287415bbcca77e920ab8b35255f0bcebe0bcdf99cbf5f4d787915f13018af9fc2f37ec2f257e9e0102467531a4a961643a1672fd7572f4843c872161b672fd05571fdfae43b057b0ec337f605f3a531d81b6337e043b6b6ee013cdec423bfa81aaa00a17d4f0ac0919546013df6b8fe531dbfb2adb80f6c4977c382b721dad1f8120e1d6f03c0a85dc301aad3af682390ac58af81d573f81a3fa2c27fd80ea30ccfed7bd2ae07f26daf47f0561e48f859c8a72be3b7b1996f16ad0adf9ac3fa1c8fdb01057e4870f4fe8b491f855df446f1ea48df0e8b1389)
(pk 8 26 0xbf15f53deaa7f9c491c1e7d2961d457fcf7b15fa321de757227fb1127da70afd5d4ebf01d115f5fcca0fb126f0c8185f2ea44abe0f190529d7551a880de78172c1f6fd473934135f0fe2aa7b5de66bf7efd45f121d24bfc522c545f4afb5f02ab40626fd2ae7f83e2ae260155f2fb240e82413f9bd7fc21bd05fa037b2be8b51955fdacb8544030553cfc58a24bcafdaeaa315d165f406052b78b863ca7a966f1fcb16bf7e995071ca33d932df8a5dfc5997de072495c7ad687a6f4970bbe24a78b0aae0517e33d71eadea33f0fe3f2fa878f0f525df041745bf505de44dfa9ed779a1d8a3f28cf5aff10d))))))
(br 93
(br 96
(pk 1 0 0x51)
(br 87
(pk 1 0 0x71)
(br 169
(pk 7 27 0x19816e10ceaa0abd40ef31391c3f83f8fcf5af1927b5f29c9c8ec306d5deefa1c032ae1cebc4c4770a9f8e10913a0184e7f0f726f88f64a78baf41b375691a7633b1c842efec8e06f0aae1b65a7c0ef34387ffa84ede71823a73d61bd701f5f35ecb91c2e4dd7bca01)
(pk 9 35 0x1ec7623889551a31f5f0391d0516b290a317e862d7cd284c309cd47acd08d7a34f0c85fd09c1cfe6965d38d9647f9b0138dd183fe9995653b2367c574f287c3ff17faefa9e7b0f34f08c98efd6be8d3493a2419f8d3c64b2cb4711dfbc2078721c768d1fc5c3fac8371a63f0bf55e33ae23856b2aec3b22171aa968d1fc5470a15047f0309965519bc44670d9eba484451ebbe3d49c95ac59a8f23493878c93a9c7319178aff2cb46639aa34c7073f8f4db697d55a6f518ce1b9f14d461b34ddc904fa609a61cb33482f0ec357a3c6a4ad36323d46a7e9e38d989c6462261d81ff6088a8a765ae3ea2bfa4cb76090babc063f9d727137bfb0d9be73b49b83df22dbc6603e15e956a2427d7113f805fe9f03bf54e3252d4a530ad4ed71a8aa356e0a9b9fa06bd439f815e20701af52f37c454f39c0f1dd2d736f94a5e13f59a270db769c3a6f7d5ae97a9e127e8e854e206ad12cde2737c8d615cebd0755e1fd94f2fdb34bd7ba71cfec4c02b7f3))))
(br 99
(br 165
(br 154
(pk 8 26 0xde66dd8ce15a9c0a5f63507de1bea136de94ca14a6abb4209ed8fc1ddb63f618c80edaa3cd336967f34c94f946519fb34541303294de850150e38fe158cf11169e64e94498f1e6dd11513e71aa9e3d367ac853b8aedd68f9dbc8b076c23380c850991692a719b9eca6689d52532abdb5447bf519c0a03138561c272102fbeaa7478f47e9fbb196d6eb6d240eb2a1c4281a8e09242a4952d5d1e13c2b8e66b4a2eed04261578b6d05f595f55d8d4268205284febf02b9a56129f32957033eac29f58be3294f0abdf1f41cf4f93ba1770928cf48bd855f)
(br 161
(pk 9 24 0x775aecfa94b31a7dcfeae15910f4fe28f2bb2a94e74d4210c15940c05b0a53aca3a18d3c2748b25cd0d384f5f18e4307f4d27f23431a7150850edd016c28fd291ffea53d2a05f2bb271ce270f2c642097794f3e3add53cc8bac27475d21f7892621bf6e89e01994fdbe5bb8a75d9efe94fddcd02063fa4281e57bda19c3b2c6f7dec62c28771fdbb908ccc7bb20aeece812ec54e2c3cd0e54750757ee68ab87f7be50cdcb4e84a70be211cc9f9494e55498aa1238a1da397ea0be338bb9263d3df7c89f4a1d344f760063bf2ee9c5a6c94e1e658772a8f49313cc30a7ee4d16c29994a4e278abfadd30b7ce1384aedec7b811273f639d1eb2b611f82f8734a4c319c4f0fe9f1494f0fb983339daf9863387377a1668bbaeb0e18252907513df2499cbb41fbb8f62ad3cbe867fadd048cdab8677ba7154077e64438877bfaa1668d284bb99f38bbae664f95532da40c9f27107d3ba4f11395467a78337ecd53efd8427bb1a942b8111685bbf09f534a4cab671d5f)
(pk 8 19 0xd2d7c65086484bb19e68afec25dd914ddb0c819db8457cfc0f2e62bf9af6aeac98ff266bdf26cfa2bec3a73354f4469a3415f9898e86edcf05ebe6593e69cb5e1dd2876a553dd61ded98ecd618af80e85545da10f07f55a27d5458e3f2a9d34b69886457ccc3b4ebf13a3c1e122cb1d1e32763adaa2badc30ede3e41cda0a3fa25732e4d058c94e1e1da25969bf2fddf1e28a9e957e2b1a2ed6366bcf5942b6f4ca0beaf7d4ef13aa90a52aed9aaf80ca2e2af52c1eb37caba33b6c62cd3fd3c19c8b01c10291ae743a6559546151fcecf7cc307f8d317d54ffd)))
(br 177
(br 102
(pk 8 32 0xf917d29f4b7aae338df44f9a79962aebf5e09c774f6329dec3cebefc626bf4ef910bd90fd5c4f7659f34165f4f38f23b56b6c8519496f3cd5f4fbe44eae95e673daae3183e138a95ea6330ec0c01e5aec146f8736cfe0ef5fda09d76bf02ebe3fd7e95b85ae279dcbfda8b039ff0e8f2bc54b1aee9e20b43647e1f814fe29fce89100ede52cde8f6ea52810a81d3eab89c1253bdbe78ead729cc929da6be31a23310828670e049fe34d20569d5f6ee3b1efabca9be502379fca7090fe62da0547)
(br 84
(pk 9 31 0x1b6ddd3af8cc62f94681bd2baed7f9b75e6947779a4d236e245afebaeb62927557a3ca2d245dc17cc341779ec8e332105191c3af976a71ef68cc8f66539a5fea3b357b7d928b1b6ce35ce43b3436316bab4a7c78129c2b6dabd0f4f3ccddf6b1ffb037b095688e72cbafabe2ef9afe6816ed4e097d6cb2398f5e2ee313d9b635de8b19afa53ce76b97d79ead2bf1e3f1a5195de5d8cc87cf59bea9a0d10d68f4d2df5c54e3362d99aee2cd18abc6682695796e9eeed472cd7d5f2ba79e5de2c3f52d1aef23784afab69f7e2befc9584eaa3222e14fb8a9eb191ca7d17f6051315a239a0c76cecb3428b0ee34536c5632382b6d8ceec29b9aaf45abe1985f0c4246189c2b55d2945ac5bab358c847d04b6caf81ffb06ef05824eeca29a273147905f3ded084d7139de3b4b6c9353c6689eeffb2ca09211eabe0f9cac27f)
(br 75
(pk 8 20 0x3fbdb5faef8fe3381b02f92fc27d2ff716d4b0e6b5cdb7c9888f4f163d34e6d5dd929c240519d775e2eb5366977e6da57c66272c74f34d394f591b0299bae53cc4138e53dfd8bbecb3d74aeae3672c36a332ee1aeafed0257dc5fea794d2b579fd834263fa34148e31ffb04aeb6babc8e3b2bff2398c755cccaf8da273d659c72c88bfb019fddfd131d7692daade26d19cb3b7a40d69a706c4ebf09204c7af1fdb5e6d6113b1f3aae232e904a352b08892a7fd828bf02a32a39a4bf0de39960a477ca8d9c7f70e1f8d8fe47a7bdf29ccd82df2dd2118aec7f2fd1d5e057b)
(pk 9 27 0x55cd57c27476e9fd82aef91958fa433abb5c1af940996e1238d841e4edb46734368636e6b5cc4a5d3d06fdabc0cf9a316d8cbdb758e056b82faedfdf98da2bf7ef74e6d0779b7edfdabcfe2ff5f5cc2b4953caa8b4fbbcc318a35b08fe12b20f6afe695a0abf2fccb755e2be331fd0867090f68f4eb20fe1553db6a6af5f9e1e68ce410902915fd7c33ab916df46d643f9f9b60aa3d397e5f8ae58a63fb2d6436050484dba3f416bf4b3fb1feeccbef09dde8b232a1d07c0add2153c6d8ca70146f5dea06dce599f3291f91bb7487ebf270b1f98c412afd2455a030fe1fc6a04148227215d8120af60dd5c2577e57e3b5f39c065f848172c0521471088b473f9163dbf3371db433d755c420aaf04abe29b5ca7abe6409814a8c13b3188cf494f57d243fc6a7c0ffd9a866fed4e6d8dd1))))
(br 189
(br 102
(pk 8 23 0x3fc144e7d40a094f856de1d7481d6c88796111fc2f84e0ebca6f6d3d596dd574a63382fe983edb1ca555379fe9647f3102bc46f0ab1cd7cc466fdd25755f7fd39c6bcc2935fff7ec3874d71326395e110beaae50750557d1381689c43f918f2e1907dafc40c6f239f944df2c1a5f5f5188544e9fb43ef33cc896663bf50a3a0465e3d79fbb604455ed852a58fdaedbc5247b2c4ac8848932bcbceee6ba6537c688e57abeaa2188bcc47fd05f03a9bc63966e9b64f51f88412af2b2f36d8886abdaeb9e93f5ae060697d72d1bf)
(br 183
(pk 9 25 0x5fb2c9f57c2ae743ec5778fe379f8dc268d8f32d73b865fa117d3e44b9bd45faee3dfae529aa7ce47dcd5e51a5191098c9395ee5374cc4aae518884ca692657d7973d6896631b8c98f0f90828a329b5d76ef8f23cfe136be32370a96723e7e353caaecb10c88fac7b2c46fffcbf3bf2f4be41eb059fd8e31f5f0494d53bcec8a7d3117cda446d6f9f07b0e3f8fe3c3f43fe87f02c8763f790e3faedf2ef27dea6708e280a6e215de2a6e8f58a493614b1d4e3fbf0febf320686d0ea32bed7cde1feb092637b9d12abb4e59af95eafa1c4f88843f8fcef41cb4ffea0473d6a718dfae18ff9a7794dae673f562263f48d78461c53e74af68b9edf932c7e9e5b4144acdd34ff57016ec0cfaa3dfe05191e8fdfa354fa4939346a5207f82ccd62f92ab318ca539a532ebb30fe57ce5537d5761bd952df9fa4fabf5d108fe5fe697f1a929f310867f574a6ff028c73fa16683fe3fe87f0ca7aa046e3613826afa34aaf90aaeb30c6462fd29c399ac76be1b6635d6faafc7f21c24a6dd5d98667198d5f18bf575ed47)
(br 219
(pk 7 17 0x31db5ce8e32af271f906c141aaf2eb8916633c5f3b634edb988e03e535f65865e9b2360e0ad121caf9ae06d2260186b969e5677fa8b895ef506b15bb98b128d69bf31c3159d2ff41671475f98e6444a3834147aeee205eaaa02cd80b44bf7169af11c6466067f)
(br 210
(pk 8 20 0x176b1e3dfeab88fa4a5f96eac822d2ff57c4c1336a1d7cbb6d6d991094c7e33bac57d4a59d2f946bea124783d8f57d16d7c7e367131c5406ef69af31cdf4e668ce428cb8b57c47536d835d3b40ae69934d909d8f759a4075e2a9a72d5eb38a63f11031ef5bf2ceef412c62d0e2be1242198aa7d1a61b6ff41ca4eaa0329e690a343f1b01ffb7d4273684a6d4b8b6d88621a16694c1d58a1c3b209f1ebc019990fe99a2aedeb9a16be5fd7867fa09e27f)
(pk 8 28 0xc51d4fa59a0d90bcdb69dc0ed706a3dfe739561cdc71ff8f028934fc98f73062f9d23f86d3ba3dfe22cd44b5d7d729e6d771238f46dd2a1050c6bc89373e41a22bfa22af6629ade897f9eaab986f37cd99658f873fcc8de6a14f69e9f57f986fed5d192bf4e39f5cff370afaebda6d1b92693123ff45381a3cfc39d1d1f1a7f6bf634ff7b536abbf51a222aa243b48067ea36ba6c3f6f494689932aed4e429778e097d54abadfd9f56d6f14fa634798ab6a9d5f4ddf9a41b09712995512ff368284c64c306f5ce5bf2e6af9a7c32ce89e1e68af9e9e18a8866cf0dfe1b4d9f842af88647f4a59b62dc6c423bd347ad75756209033f99862695f8fe2c2223739d4447557995f1ed9)))))
(br 171
(pk 9 30 0x2edb6136294597f5e7f6aa57c68741c7befecfe7182db5de8d53a8c2642b2f9be4c5d29f0ab5f438feda4ee3f8d836556957c5957e7e57c7a698d0aa7d0ffd91ed2742bf768d6b926b2a1db58a54e0d7f66524398aa5dac7a44357dfd86c386814d84d8a320e07557a4acaa631fce743be4af57c709fd1e57df92b0395ffec87e6d027f65e4ddc6a374f2b40deb0a3c30cfe57d3ffdb78f4adcb22929a3a92af01640df93cf7f10453e61b256c2ddbe5dc9986dd6d82522fa8d250efd728c5b4f35df24c6d397f9af78e39436f7c0d0daa854711b0ea3a3d6fe88be82c2aa44a531ccd7b7d5621c31b90c30e0b4752565fd793ea3bf221bac8fb29eb4e7cff62be2610abe7a9fc25685ba3e8faf954c87021fd163602fd39edbb8e7bf377c729ffbda2be29fe4f7a417c6e3fb0acd0da05758484eba44eb8e810486cc4275a718d147)
(br 183
(pk 9 38 0x5f94f1e66247a1ff46d7e58f68373c90582836b9e5905c8bedb1952e3be557579018884e41bf458fafa8bf6f13a89e9508df3e63d198eb1a5233beac323c6c53cc5c4fe0ff9aa66389d3eb39861269dd235de3f19a9e83e7d46c7ffd3f5ca2a72b3414260ff635f380b3df49986338d59f3b0b9af95887e0609ebecb1e882938b00eba22d9a671edf906948f389ffea19e520d5263d577f449eea4849fa99a9d3eae8ce749f1d29d084902a6af836278e74751fc313eb756221999caaf973920ea39d123ea846239c26bba4b4f13f4dc2a3955fa51cbfaa6338860481198285318dcdebb40ff9a355f8fc2a92091d6eabe8b1997e8730ff4a753529fa62651c3bf954eda1507f42e77f8fd1d40a53e3a3c02edb113aefb74a632db7998faf765f973335fa378ebb06c15c4466c9b66b6a957695818c68a7b1c62db3377e6ddc329f73d71e18c16f929f5e41bc52534c703256235e2fdca188d7efd0d3bfc7a990f5427f4710eee13c0867136bbcc3d502cb5c321b0ac557dcaf3cd256af6d825361b55)
(pk 8 24 0xcd34d7836311bd4b3498d7d3ce1ff6b886e5320dfe975d5df247ed012643295855a4937e8371fc4cd6baae537fa255e42f952bcc14441129a368946b1cdb17d3fb5f1bbbc4e13a78a79fcd4aee2a0e1ff85f7fbbf29ec71cc1fffb63d9c0eab3d68af53556895dc0eb12b386ca6b7758d1f3604f4f02be4655756d135cdcc51558d767ec69fd8ced0fe43c6bfb1bac626435fb776947bd47c88aa95b7eda4699218dca22a090352646e947b8aece80c1f7f4a6dd69fed4e53df84ce5da3d1ba1daf80c8f9f192fdb455fa0d8e6926d3a627ef78fd32af8a7e50c4cc224e697a9bd058cb772abe5039a1889d4e3adac70dd11550ed7c368b7d406a51d0547))))))
(br 63
(pk 7 20 0x11eb1c2caaff23c53c3abc8d3c57d8bc5ae23a52ffbb314eccb0510cfe21964ef49af94f8729dba76321e01ed7d0b53a0e957d968d478145c1dc3addfa32056910fc59fd968d47838f64329ed26979b2e9c3bfd5b94fff0b8dc2286af8d24357c1c651a2a14fc5238b32bf8aa791f5f23440248c38441c2e8f69bd08d68538703)
(br 87
(pk 9 35 0x9fe259ba85c59d7e16ef7e8228515191bc3970e4a3cdf6081542bbc0ce20ebb696b96edf4edd6b90aa2fabbb148ce322ad7b0a19d095e819786fabd556e0be278caebc75cc4e948ccaf7b0855e0beb98cd6e37f1dbd677d424a642c895ebd13dde25c7803825bd8ab3a3d5f644eae8ce22107cc9d69d2924c55273d8ce8f2ae87854a6331ad8cbdfd10a3d1c79e38ceb9a5e7a94d25627aeb1904885154789cb35f4a23aec5cfd07a0ecb10ec7428e47cbc44b3e2039ab6ec91e6757f298eb7024627b577473bde627a944e857319d1e349ec26527a8ccdbd70ceecbb33b4151550e69214c58a9fb068f442f7646f1758886ec15322734d8cd22b31dffde3eaef2aa042abb421959dba70cea70de9424c718d781dc87db5748ea9484bf3589ed4d117c12ef41e4663f5efe9063c221edc3098fc570aca5bd58adcc76f027cd4e04a1d73bbf00c627f23c455e049af5ede41f01026772fc1c5b849b88f1764c02937c0eb86091a9eca68fbf08ebf643d50a13913f844d7af150887fbb0ba1c2692151bd66ff882e55858b874ec729aec7f61496064d742f90569c125d6f63743eb3e580244c7ff1facabdc4339fceff55f)
(pk 9 35 0x1b563415ec395422af89c0a32a2c7205be3b23d7a42a8be789649e04d0f95f33905a106b1492b5cc8bd8584b87b49dfc991e93190376b0c7bd9d857e3f894f5f47b7a91e4f29fbb954df638ab46fc0511ff072df88fac22be473779e3f5e8fe0d8f1921e9ef671f951639790341c2753c045f97af6a23319c7f0375d1e2f2938a43f670f77bb4f9bb3146647ed2aacbe4851cf93b1ec143cc52a90f9b9eae20113d7fc2032e6b703c856e27029be0152910140fefe3c64afbd9d8df550ec3bb37ac70ce2aebd101d785c1d824226facb06b790a53e8be21c7479145f06b7d9ccb79c1445f18aa7b790b5dc052aefb479e291d1e426c94ffd0f3c5bb19c9329a9489d7304846f55e8d7eb69ec77ae6b998c50ee652aabd96de2f7e920de0957e2d17d117d5dc6ae23f2c89bfc4596b714e55c50f0122e66339654c0d6d578de823f09855b6c8291be4a96629555eb98ec05adc3b09d720b7d567f55f0fc1d3fa423e90695f79a3406051e6db642e094940be437f4abe057fb88bce29a6803372bf1e0751ad)))))))))
(pk 0 0 0x0)))))))))))
(br 137
(br 123
(br 112
(pk 9 26 0x3f8fd06a75da8c32de2558b5c7622f30def346b5e8d788d3f41b5ff492071b8fde7a35efc235ebd2b9cc0707fb73f1856ae513ff9c71c9cf491d3e2d438b79f06adb008dc07d2764fd394feef9718349c87321fff87fe793e2e1b9e66f52e7727fc35186f121ccb1c2b7927caae222373f08c683ff307b46b19f27d1d5ba11f392e0ffe7bb1a0a93edede46b263f90343f411d6f947fe873794fadaaee222319e6f918506d71da04399933196a4ebbe224ac386b13ddbd572db8d8ed213ee96bcafddba22d01c7ef909a8d56828f1bb8a7ca30e43c68e2751a479aa8b5cd6038fdbc4b0fdbede4228d9f5bb21384fbe91a1a8731d9f990d5be71e17b9ac33fe71fac9585ba43ade2ae4454233eb38870ffb6abbcc3fb7559f4b781191d2aed42d8e6aa1f7dcdb6f2353e32a56d91dbabb309b68dd7a2710ee884fb6d76946bdc2a9f55fcfaf11c336e86fe45)
(pk 8 34 0x13398de5569ac67e8d58b1c0e713f94e732736f9c4e939a0edc395db7963ac6077289fe47fff656ab0aa9d0f7f5a8c22d28ed07f125b7165b2b438548bfa5b93dee104fe737b11339939c1bcd3ee17ea9d95bdc2aab16a1c8a2e18a5b713955e8ce6cad3e87559156e1512bf6bc7bade732208566cd6e805c6251daddae531ca5622d37eb1d26733d89637834bc2af746aadf9d0e2d1951d247))
(br 193
(pk 7 40 0x4bc49130e22232193464a631090656564282d51d778c42aab12bcdcb4e00b26dd4330646d683d66fce2dc9a5a04bbc26317183de63089774bb16b909a4ecd69fba0435c9abac263fb2b55b2c2a2789cc3a232f6fd06b85fe3f715fdaf90f39a9e5b)
(br 167
(br 114
(pk 5 19 0x7f84de27b359bed7c0b70aefadc26aaae632c9ab6251da5d0f9ac7ee2137fd1a61b75afd1)
(br 134
(pk 0 0 0x0)
(br 111
(br 164
(pk 6 14 0x89bfb1470c3984f97819fd8d72092f648de0928b4b92684d230e557bfb744d0fe4f04bbe5c5d915fd444f4bd563b66dad3)
(br 181
(pk 6 17 0x13453dca2425b6a541bf8de26b99be136f479de817c9ba4436629ede74498cf5a7c38734fdd225ecbddb44d73dae6f35e94d76d30490e73)
(pk 9 27 0x276f55c2b812bd225949e42112da1e7c55e1e24bd13f7423e4c21bb1d723913e2285bd7f77898558d215b896bdfda784e13ebb7cdb0e55415bf82bb7e96565d6f69e6fbf78437e1da44714f639448faaa89e5dc2be75d84ede4f8ae94f9e211598a6f6f9de7f26872a55521dacde27adcf6436621dca4d39db44973f427a78fe815282413dde0922fda35cdb61700aa8d712516f912f6b13cef4a639ddd6369aeda6730ef0beb100ac6e32aec7f6d06530d12271193427dd06fd2bac02f34489cdf83eba855dedad7e5599be9df7eeed442eb98961dc863d9737d66395465dbeb744eb313458e817c23e7073bf7fa155d4854a11bda78a7b96ea5c0bf623fb85aefd515ece61394c4b065214913c879cf8c69aee7309af516150ee2321c4e4d52d9413576dd44a08ea2f4aca435290bf56706571acdb44b5d4df5e89c9595c18554ee77911efce64e6d3c272c49a6e608ce6a7b58c313593273c7ce35f184dd509b6e2a9bed725c8ea40dcd246615b68328249a6bb58aa42c3055deba9becac88d6ef9cc552f6feb9d5b784d4e6a7bd94f72ae6727d44f26b6888ab39861b5089d19c3d158c472f)))
(br 87
(pk 7 29 0x461c1c838685de92fdd307398256ff714e7a5c889bdaf9ed77d3ec526acb68da4d36ce65f4f6b737daf995fc2347326e970a7d657788b8b5db5fae56e7b359bec537b54750eb25a11a5a69ad76ab858a6f4f9ecdf1143b5f26a7397b2b558725a3abab4dde55211fa7312d966fa7dfacac45af8569e5b)
(br 99
(br 110
(pk 6 19 0x17ed7323ac6d31fca6bb09c5e78673273fd14673f32733b1af88aa641a4e6a217378c23331d47d71d5da56e83)
(pk 9 30 0x8d13815ce7a56ebfa496e15dfe3b71d29cc9ad33f8a3398719cd069952f8cd56427f3f048ae469352586288cb26a73d2b7559fcffd55fd2ed3dd1964d32139d13f89c8ed31da24657f6aa0a489bae11739939b7aad7632e733f3f8c8479cf8adda68293650cb9730dc74f2aefa351eb3bcf09a8ddd3f9571323b4cded551a73ef0e3063b6ebfd2ed3468ae32bfe909adce81a937487fc46ee4d18d250f9bda6d51d595aeef2d4f88a1c3794bef04e653594b28e5fd24e6269a6247bc4a36725f697865e61c1a5b0ac15f48568f59de7a8c4426f7a7370c690aecb7d3594bf9f841936dcf0e894cd6bb1df06a277939b7c68ec7fa56702696c68df7335ace0d55c6118b3576b227bbe41a138d94516f197faab4cfe5fc5968a733fa350e74268891a2e130ac87dd35aec7e3a429ce7e9e0fc479ccfe1612fa6b114fa1f683f945ffde8264cabb4c6944959a7fc65466109d47150f85a2762adc95888ee249ad51d43b69281adb7730732cf1a9fb3b0f325639c6c189c8d4faa91ba43b16d94309e8cc9f04eb93f174f876590a8d047ebb135b5aa47fd0ef46aef9bc57111fa5e4d458ce920f8b6bf50eab23))
(br 104
(pk 7 20 0xfd134268e6db518fcbd9cdfaa2623312b531bf95e1ad48dd707330ca5c6c19e6d71f56304b59964fc6d77d7ca2d7d7a2a29f57322739235f5f13688556369a35cd546091a6d3efe135de5a1391ac540aae46805544f72bbf5f256997fab)
(pk 9 34 0x1de12715461eb46acd02113504a1f65beb09d2412775f09a5a09a49db30e8a73778ff065163aa25632997bc209c3d7c7f82e8b841263aa2c8512d6defd118942684f2797d6a282f152f251d698c88afe6f35a7300f228d6dafeaa5c3254fafe3aa313c84628f2b53da0482feba26b36e49beecfad1c83cc6896984db18cebe0b49a4611aa35cca6903c8ed1786473d9ac47affe8de6be13f0db1888a7d4aa3445fc51bfeb35a35fa47a2bf8a8ab5607f56131d4935bc996c61f09c305acd0f9c26427ee83fd7c8bf51b442796a269e0e65fcb42df0d1a472aa9e3eb5d7a0b7eb79305f58c81e51abd2ad770aaac1fc7e5a917931f4234f12adc9e11a2fb8481e51a5596a5d12bfbf41293c9a207955a2110959af5f23b7426975fcaa26d177bf47f79312d5c20c9abd1cd5723e535f09e12b62abb9faae7b2a98b3f6f9713bee706a793577d39afe3269a3e83f268c5110aeedb63dd1a094c75dcf0cfe1ac6a94fae498a53d968d5318ff5dcaee1e13dfc3a45bf5f09a5a0fc97f688bf89a89a2324ac1e3ea8bef2622b1b55fa25bd062ebedef26fda22a169197fab3b)))))))
(br 103
(pk 0 0 0x0)
(br 85
(pk 0 0 0x0)
(br 130
(pk 6 21 0x97b7185ae317981670a3a34f6bbe5519a2308c5e73e9cdba5bb5f95060165a0f2245c02231152e4ad75216ea0c0e7232d727)
(br 161
(pk 6 25 0x27343e277b17941afeb51881b02e155d6e73c47bba914445a07f399076a51d7caaba9c61ec8b36e4e62a727b12af61f1691794dd732192b7e9be89)
(br 173
(pk 6 21 0x37a084b0edfc867eebe0987395094f21eff39939ed2735189556d7f84e22377c669e5fc77f5a04de54fe5068bbe7e86da5afce1da2ace4ee1fa1b9b26eb99be8951)
(pk 9 36 0x13988d5950ebaaf53f611d31be2f3993989ac49cf849ce5d7744a629e73ddc9cdecd6308b421fa28f0165ff894ffd098e279a2b5e8ebe5c982efadd3e8f0876de5651e856a3fa6f70f11aa8cbe95462b3ad42a0392dfd9f4ba4b5f872f5bc87a7145ca1a79fab64fbf577caa2d0a97d39bf822fe97b444f4bb6d5d22f88cbe954a7727ed9eeb12f28a26f2315ab861fd7c9c87c6ba9c5ade5ec26e559d1a5f5fa53cbcaf4d7455616eb58502e11aeff2f1c7944a845f5584aa7a9b4b71e9dc5b72ad02dfda7beb7b3206fa7b4c85ba25a357b47e44ee2814eeddd5a326f256d3cdc9b6acee57b3f1bcaac2a5b1d87cf6ab0b5f479af2f72a182aea28abf89475bca4f2b4d56159c7faf9542af77dcb450f9b932afc57edf59bb7f6beb397b1f4f23d7d2af5a7ea18fd7b27087515ff955a3f21ebe66ea04641de78b4f5f59ce4b66f0d157bfb5f35835b4847eb3a5e271ac5ff94a7ef2825f4e5cac75a6ef6f04bf4cacb4a7b5f04c389689faaba18b7f9cd7f775691b225dfa833f69cfd874bdb6c9573b13c43ed091ca184fdaad128f2832ae697bc98cfc8bbf454f35939b5ee7301339a568937)))))))))
(br 133
(br 163
(br 191
(pk 5 16 0x16e9d7f4bcd8cef4617789ede512e18f568dc4e559df)
(br 99
(br 183
(pk 9 32 0x63e74bc54061b6b0ae69e67339c5dce75dc663ea45ac35e437afa6b5f0dce64e776cc6d3567273a7ce4e70f27ebd423024dbf76c22ffa24ddd44af55c653a5c253773f6bade6870afe9734fdd59abdee53f547ce157e61dbbfd19afe33b96bc9566c3fb2f34c131cfdf114f9d3f63f4387fa641baff52ebf94cee4e5e1f392f79ce65fcbafe867a74bb4d4655f894ef9c597f5048fab1efc395e7ea5b106ee5e8319d7f29d98bf5b43b96043f6875b52639cda4524d5613e22ee7f9d1c7cf0e9f81b8c9714d33e597fdb38dfbf54e8e0ce5d75d7d52e3a6b614e6ff3addc958ec9306bbca60f7996d364e1363f66d3eda5da65b2296ba89266ac0a5e6eb6da6fd4736f8c77bc842bad45730da3bf4c207ff55752e7516fad5709834676ee037994c958ed7ee32954e2729a4ac77c6c80641a889b2c5e47642a35564987e7536da6dfd36ad9df)
(br 171
(pk 8 35 0x815b8f3815b884c27bf852a5e2db6be8795d8d504b7e7adc2ad48be356dcdc19474d516eeaf2452b329c8b135fb6c76dd0f20443d38793b2c43dbaec8a57c06a514e421fcaf30c34495a0b6ef758dd37550d036cdf615f868bc8ceb7816633d35676ee97a9d1ebac08b1fc42a35e56a94d39c068700c4c5f819bb6e5c4f2aa3939e69399d07f06a743ecf9d169f065410e6bbebad9a30bf51a3aab3bee3)
(br 177
(pk 9 27 0x77cb6e17fa9e3c2dad4ec45975d66be6630fbc4f0c2a66bebaf6c6d9550681b5a25aee8fce5a79796e036dd4e3f47f2d791556eaba9e1f20894a0adedea8bf6f39de653ed8b666d7c6a3097fcaf793fca76aad8550e451d96b70cd357ed0fb2be314b8119cf7d2f2fe57f6d623b760b6bacbad75e597abcb54c28f2d2eb25e5bfa1ab7e350eebe73a1c2efebe8f3a875f9cffa5d4ddcab6e2af3b4e2dd6d0fd3f7382db4fdacd06bf6ad2db4c616bfe861534b8b5966a87e51abebfa9c3ffd7177ab597b66e1c26151ebe9f5fd4e8f2bf6a29ff461423d3f6b0abab393faf90a50e3f7855759ecaab71afe9736abeb35aa2cde30ab596e274d7cdaad2a8bb96c6722906b8ff4857fbb061b77194d2e2d5db6856ab43ab56765908e9ab339c1aa3779c47e87185de0d719cecb518b7f5a68d874baff4a3daef7faea41d51fa7d2e536d8755f3f6ece716b2c26150c36aabb795f8ef9103697ed037ce73)
(pk 9 35 0x1fea701a7dba452b396e7f065b0d66b6a34ec850591d56c53be4bbd4a33543eba945f713d5971e1ce771619835b48806374da2dc52eef1ac10dc8d3bf765bdd6cac01c48e63d546ef86ed7c77c2157de78efb5f0d3fcafb5f5b394b77f0ec735d66107e1f926355aa484d773e538ff5f413b13e7630d5903959c61f27c54e729eebde428c9e6ebadbcb31a9c74d2295df4bc77dfe0365c8e0704f7759cef3beb328ef2ff5d79406f2f30acd4f7e73aad6db6ae16d95aacec57934d1baacecef8883bed7db5c46e770257d7591c9c0cdfe82c27cbd96ba81b2e6f6a8f668732db68d84723cfc9e3709a6d0fbfc39aefa05b59a1afa38fc6e4f2df2aea3be74aee23c790a6c8f214bae6a3b68797d67388a8cfaffc23add3630c0ae1b8e25bc8745875406d7263755c2bb436d19db2dce43869261dd1337770ec4c09a5e22da7606badc23a41a396e7306cbacb66e3be0dfd))))
(pk 9 35 0x2733f46c612394d56239149c1bef01b8dec13185fe076a9037e8b0dc9d2970acdfa334dad43406d4e57c0ebf598f7eb8daa1501aaec57b22ad2fd44ef88f958139d1aa0ea8f6d54ba0d575a95f139bdf5a4b2cab1daf2caff4612dc6fcaf88df7a355a6dda4835ff185144555bd861530e8c36a7f93b2c6ca2fad6b502c58f3882c37ec571a5d44f6b5495689c26cb0a9bacacde0dbdaae82a2137f9d36a2aeb16195b6ad4ec7a05448f7b51916ce21fcacb6af2abaeb2af041b7b79365b155a8151ef3bcdcb55d545959958df28cae3cb43944c367b5da28683606ce95f0c28ab3b76dcfdd706e96921dbb5a8b5442ad51ba0557069ec880d7fabca0e2aeb3d889df4e606b76c878f6bf19af6413da05ca5318539b2c1a97591687c78f7670dc1f440dd5c90357eab9df01ad4b6e73340cedc6dfed752c6123eae5309f2e8b06b8b8d962d5a84d750f1ce8e29a4e030ed6ace370de0565398efbd5121de1f7e7be82d6aad13f79)))
(br 119
(br 183
(br 99
(pk 9 31 0x25c854e187f4fd6be5b2a9cf7647869b48f464f8851fbc30e5a88aba383f54a36be11d2e22acfded187f53e6da20d2134cfdcae32be3394d4b4b8256bbe53cbca7d3fd52d2e530f668ed4ad706572a7caf8cea36e26aeafce4740c110ed7ce730cd34ee7acda74aa6d97a0cb1dbb6dca1e2690989fa9791dfe6288f3e59c8b5f1fa6c42a1dafa2c2b4fb776e9ad6123a7934d03eab2ce847237ecb723dd447a32ac7576a59ce3ea7db6cb19dca5340d9822854fbfd0e73a8d0c1a1d13e73ed5b95f6e8fae52efea8e73094d2e421e1d810769dcaa541b31bfd62812179bf76c69a8f1e3f43e886d3121694fbeb06b2c86b37fa5cafb943f1c8f25ceacea3658c2ff5bbf8af94eda3f510f1889a6635f47668563d45914b5caa23c6b2d36f307904a7fa974090f0643c93fd6c5ba23f6db4e733ea1d1cc935d5b0a5ea363beb18835fe9727)
(pk 9 36 0xcb1eb1d4b15c4b46bc9b48d54692db73834459dc27cd05dd1cc473f992b8f34d24caaf97188f27b703a057f2ae6c41476baddf266ab869a63b48367693f56c4d3eb9213f93bd11f7bc44447c1ef0a5bd5d95f4090a0b689adb695faae228ee366ace3179954b6cb974e65f867452d9843f5fdca27069b45350242e50e61e0c21e4f24d9627e221d9da556abacf2b004303ca0ff42b8fde7909a69fb3f7f15408be57cdf5933568eacd53506883b514bd4311fb7bc3cbd33114e622cba489c436abfc669709a8a8b4488b4b2b71a3e2822057d7433f5fcaf862d35afaf409ef52e30afe8262b2ea84ef57159cc58b08a5fc68efd09e6c275555c9711dad2cb17f4f8fdc44f97b585f21fb65888bb19fe91adb317995f8f4b8626110cd401d355da4db81497e70f33f3155d2ea590a48ced26f6995fcd72861ef13879d1029cf6d1))
(br 156
(pk 0 0 0x0)
(br 112
(pk 7 27 0xb72ab4bcead9ad334d1d004d77aa0a0db756ff277458f00357aa189dab446d59e9c585dd0d6cea26286202abab54ebb3e88fab2d9688b45a3fd23dbc46b6d02bf6f934d1adfc776136ed438eac4f31515d682f9229398ebac8add434e60d0f49)
(br 189
(pk 7 27 0x6bfe94d02d37e766a4aac8acaddee35a8aa0e6098dc65ebf5fe0aada4732fcacd3506d713e577d78f2fe2bc5907bc4fe3dda7ece9049f8fa3fd28c31bfed95f1b8d3b39ccddb513a043cda663346ee48a92ab34d59d05a058a5a5a8685bca0120aeb5ffe4db2e5ad1)
(br 207
(pk 7 36 0x5cc5a13cfdb758e5ad10b7bc53ab0b6ec5dcdb5522bf39b45a9b5fdf9edc8487aab3bfb69b942723d1d76aea2d3ee36ee87786427397d37c9dc52ea322a77b534bd595b2d05561fe9857d1eae25d1fbc4769a196ffdace9b20e7327906e34e602f9)
(br 199
(pk 6 28 0x9f1687862d854f1e8b6dab46ec52759d2f77a8d0673a8b4b1dfe7a6a3a6c471d2183a8dd9a5357506a5ea201977f62adfcbaf770e6f9)
(br 195
(pk 8 28 0x316990adc7536b17251ab1ce1d0ebea7e1fcfa2d5a1dd95aac7375bfce75188f33a73358493199f5433867452247f78964ddf98b5a70e939c47b9deb043cef3937003f05a575b753ee318aec3c35f0f73851b94f89087ff265672533e9aa8f41602eaffa3923a7352afde62690addf2ef228eb5ccc37db18addf5ab505a8c7d69b1dfdb2de6e33d5bb94d1e42e4c79cd06011357eef277e702cdbd1d0eef79aba1cc47bb41b6d75a0b11376ee8b478b74729cc473448447bb779d275cc726dd3962db52ebed779908962694ec7459ce228a66cad6700da8dba6b755c66b3b14c652141aed77cdb39b6c02f997)
(br 177
(br 176
(pk 8 27 0x8256f083f70b9d28f15da66f5ba9f15af9869dd2faa7a91fde6adfb1ca7eda69de1a77d5d96414336807dfa8337d58fc86d319cc35fb34d55c3dd7d2eef5aafcdc3715782ef34d1f5afab45bb7e49fb38e4c543bbd7ecd35f23eb898cbb5ae44db3143d4fdc6ac6834db6c8d1576c6a9bbf8fd97ab40fed047dcc45e6ab0eebf7fa03ea5ab4dfb7341f38bb8c2edf92ff5721b4ce8c2bcdb63d7fb3b93531f76914a6c7ebfbdadb2293195543a07d57237bc5dcfdf941adc3f6efed5796ebbd758bb8ee9b2c86b58b3f673)
(pk 9 33 0xb76eaeb517ced98a5afce53719ead308f22ab5fbcdc6ab9d0e33ac7d72df793f16a316bfc2ae88584c651f51e9bc514c6741fb1384e979bdcdc9af8ed5c1e9d39ef0dd143a021b81fd50d773fa01f2d2be53199bd2789c7e5f9cfd1145a8df2b31abbcde534fe5629ce7b596361074d2e5aab9aa98cadd7fb2b154aea3698fa73fe9fbc4adcd117fb1c9695e71f6a730ecb914995fcbf3dd8d76eaac02bacc657cbea3e8b546fffdb38c29547d497f135f5579b4b8c8fb3531bbcb6e443bea55718fdded572448f579a2fbfc025cd45552f656dd39dc770c55aee5f53c8abfe5cfea11b3008bfe647afef512f14b7ab970d1ec650e72b6eaf9d4585698d40247bd43b873bac735a779aef38f0e78f357f804735626335c2bafef0db611a32e4d75a7dded7cf556b955c02632d9c8f45a88f5ded356a8c446a3a3ceaf2b03e55c03f3fa2ace693b49ce5df9e096a2d43))
(pk 0 0 0x0)))))))))
(br 171
(br 115
(pk 8 32 0x5fa3914aeb2a8caef8ede6fd6d40dd6fedca876398edb3dfbfa45f2ebc5245d387320aa9ea6b62863a5fabb0c39a7f702a243b851fb5f9c3c078fe0cbb95e8b5f2102e7ad765582f37c9f3b4f9c294d4b9b7fb0f238b54a073da47a22393bf3a29de308b50591d2efce0999cfcf70c2186e5a1db67a8f46203693722c12ffb7e8aec7298fd0eb71b81ce6086346bf17e1e86fce7e96b34317f625af4aaef51a8a045ad237308bc91eac23b93eb8eb73d5f2ef098ce556d515fcbd27408c26b55bd8a2432cded1d5692c711e7db577df2815e81da5ba395ffe9df)
(br 81
(pk 0 0 0x0)
(br 103
(pk 9 37 0x861476dfb1421a7327557485e77e622c662f91f9095c21989859a470c2827ab4db65c9783273072fd2f95bf39d3168c1a4083f6b2c62a74faca2054d0a6f9cd8a83512190451216dbf5987bf391c4e716b73d5443184dbd9ab29d1398a874afa66d8687ece6c079098efc848609a3aca7e0791d97463045f8bfeca32dce9847b1d2a8c835b6a23f09bfb971b43f2b03b91ca738714c30e56d6598fed4afd5db15cacc659bb41a071fa3426459d4103d39bf59a87416b21b5cde30f10df516cbbffd7ca043b2e830e9f9bca60798565188dfc50efcfde4104dfdb2b3087fde45d39a6a8b4d9a351103061723f2d07efce1555f2b039af540565d8e824372131d07c929d8e0ca82ca6bbe427b7c8c54acd72a0d2e398b6d9e70233b6a49bd1a77c185fa9cc3a45aa3d6353e9723a8c1b7e2d377f3854d6fed0e6e03a7329c8d836db68ce313bed323a08b50f7a06f8a6f2fd0d6722db5c855243fef1b6f371bfb539094dbaf90ba6bc9805966b8bb31166bda4318e9837d15fdfd3e74d5cd1ea5a459169f3130873b5f2fad6718486b734d6697faa3bebd16a8f1cd52bb2b7e70fab)
(pk 9 30 0x510afbbc8e3d5ef2aad399399d6a97a77c45c2e3ab9f51df7cc1139bbc77c45fdaf556e1ab98823dfaf44524765c0df9cabbd477dfa3a0a1d660f7995476b76684713a37e734d6aa2aeb18b6d39b846db551c23f7df88fc26b1aeeb102266128d090230ff640a1ecd7f17e8f39b901f8afac76badc2d5bd111ca9cef88ff21afd0e4c21851d3988bbc764f9ba721ae321473de87bf35867239d1ce6872a0a2a380ea8ee5e63b2bebfc161d3cf186fc7e22ef3100fa3723f11778a304f375f4fa1c727f7e6b7be3929d1c763ccef9e6b72a48c27a355398eebe57c76ef416f971889ad7f15f1d0f1cbfb97db0a70f97a0b5dffd20de88e77c29c4c64beac4850e6fa7c465c2bef3d0fde3be5f56e7adfb3566d30e63b5fdfd8c2fd5e8187f563bcfff3a181e01b8eae07ea9f3398fcf9bd7e8efed))))
(br 183
(pk 9 36 0x2669addfa1358d1a4251cd72f929a3c86ab6da52c7438cbdb5b9677e6f285251a32948874cd6876bb3426a28e6589cde3d490aa3556f93580485a694b1ca68721f99e72e53fe71d8a7065390a34c53623d1c8566b5c7d1d96c4438681da1cd123b6daa32136beb1be5a6314bb0a8d416d2143bcd36409da0efe4516e6bfb597fabf9b63565218cb4976de69c2a877e772be5066f344de5b5f9c2a3f21b5879f4fbcb68aef9438c93e62153f49f317c8f62df9dca83514690d59aa5ff7946b5f2141b4dbcde54ca7921ebb514310690d24d6a779addfb39967622ee61b747d19feadd4e131fa73496151a322edcaef8c8cec71fed9adf255a2a1cb74372908c4de534ba0fbcde7343c79b5df519b318ce02d62bb6eb1d2ebf8c48e49c1528ed066103ece067b71063d1d44d555f6a3514b635ef37a2cd56017ca5c6516b741bcc6297a6d9abbdb12dba036a841edd3aed9a4199c4c9bfd69408c2bd2fac72d9df)
(pk 7 31 0x349ad574dbe4b68f37aaeef1880f9ea9ce08ae63289e83117caac3cabc50d7fa0207c081e6e1df9772a48cc4e6a9686b47aea03e7aab506bf6221e45227957f2b3b1524029744b950233fdaf46b4503ed40efdccd3c20122a1e577ce5377c93d7a2747)))))
(br 164
(pk 0 0 0x0)
(br 157
(br 136
(br 123
(br 154
(pk 9 31 0x12989bd570ad4b06cc5b4b7f521bd524b70d09489463f61328d78f5f704a62af6d7b95c18e2ee9c4dfb0825316d13c2e0565a2d06af09b616ebdcf4068cd4b6e84cc363a48ddca63a48913acd642618e958dee3dbf3ea9f9b11f1b76628ddee25691be4ff812dd87baa19d198d94da121f40a062dc7a0f463718b2dcddbc36254694a09f96ddc42ed8479cf3b5649e546bc6f3d38f860107ab7276d2571d4668cb37e035ca62830b8240aaf59748e5528f52ede7e049bc7eef41fafcc41a0281a6d7a2b84f34f0d3e2db7cca11924fc6e2541afc06a6036dcb722c47653ca5232137120f69c6bc1262b32bd6347993ff3694bb7a22cf4adcf7d630b89ef3048ca8c2b098cf650c7344b0c42b89eff8366a6ca67e37eabdc5bc185c46067f0368959c1a6f857a57a9b12d7e034f84c319285)
(br 119
(br 116
(pk 8 23 0x7084adde790d5e1a9fa8b5c01ff351b35c4448552c952f9c496b3bf5aa0c754de82e502b8de7bc3593da771a9e84167bd3e6cd5123638056eaf719ebae23415157758c0a5d5ec823d546eabd5690c7a2257a1f6903e994561a596e121ec1207ff4a59a8459b66342dcd4bd095fdfad706f9b544bb2823b74a546af3790dc45766b54ff3fb11be46dd446b2fb80dd2cd111290c7a3f51b3)
(pk 9 25 0xd68cdd7e18e97f8237b4184b9a9186815b55ece4cc5b159804863d825b905be9aa5f45b0a69b18cd2ec56f3cc52f99bbf46653628954b1ecf812a97e73faa37a0fa585364352a4c60522b87ec7abf11eb9751e7afe18623f641535d8474b59bf53e3dfd237834dc9492e68baa25ea3d45dba0af9d3b96c7b4655cae66d12247aaf6d59a2ff4d21ec8e96ababdb53b8f7155a4310749b54e9dd449f546f41371bd4b326ba90c571ecf9066534848dffe2252ca29dcd35bd0412b86b29e532b8912c5237e8f51194cf6fe3446b9a6d6e29a6ea7589f9ed3e050df34e35e384dffd64a2443f530dc3412428310d7fe941923da5d456557addaa23bc8512ba0afe348d6ff710a0c75e3506f3ca5355f8dde65b35e2de191ba462d2a0b890c7a9c37874666b79448538dbb2dfe6f824273d7bc907d5969a9d76e23d828d496b9f8c2c910baebb2529de63f5dbea97d8512cb7f3d4765bd))
(br 109
(pk 9 33 0x9788e792a8cdca3d53b7906bcf6f0bb4f14855884f31baeaee270ee17699d08c7ab5cc5ffa4b146a99b6c679c19a4d431bd157353662af40c46b4d7b8a122359a6bb344b1faf4cdf3c2e0d45b7b79c5361c298ad37d6cc6a0959a246a3c06d20d1aacc7e0c634644ea769835459ade43f8358eb91a125e438f6a9c4eb2fa80d9683588f516af11af75ff4159e7b35bc856c2e2b30494fc30b3d6b321f8614cbcd2d2ed30fdbc851e8e846af6e846d35398b6a5c7a88e3431cd5ee93947bffaf7a3045963b6a5e331913ae6e35157f9a9c06f9eb88355b302ae9f38d532bf4c52e0d8dbc9ae837a0fd07cdbc94dafe1906c4b346848de3559a0b4c5e5e1a5dbca169400c1a7b7bbcff3af19198faa769a0c2eb20f51f88dc7e7a0fcd2f9b6cdffa4af6d1ec1f1bec646de80605cc5bd073437e088dc697a6c061dd1e3eb0a4d418a5c65c7e61bdfc661589eb323f68fa176987f06032f20d4c43bb754eecbd36c6add9a3d4e18ae5ee284c614eb8c262f29b298c60c09a2f0e65)
(pk 9 26 0x35c272ba740587ecf50b88f1516131e8d47f0ef9acc373159bae3f9c34b8d314afd769d5c3fd947bc6add8552c627d2cb6492f79f357c320ef25397b652f6dcbd35528f3f5c0c53fd00ec47435c533748df1bf5c066e0194bcabac23b2d369589284f3df29a970a09e0536a5b18de594f431417862514bcd037f9ae7a8bbd377f9ed026f1f56433db8f57f35577299affa378dd7ac999b6220e3d5dd652f89c4a895890c897ad7379d14b6fd3b4b76d12c90de8c01c18fe228f51896cc3fb54d7594aaad53bfdfae13fc97cc327ae6e4bd18d7f33d9187fc297ad70dc0b922d8661a2371af9c571f536c741bfc4f53b5cf7a64baf56569f12dc4a948cd4efd016d31a9d19a7f0301a7d5eacb4c754b8269d9d11634b9bb49ea8f01b2dab3e1fc226a00f9fcf4d7d50f5bda54b8d3f))))
(br 119
(br 126
(pk 3 4 0x6bf4446f7bf41)
(br 167
(pk 7 23 0x1eeb6b23fbfc672ffc35b9ef8e79a25163f7fb8b5577dfab769111b954c411bf7b37502bf410e669ae14bdfe22372aadd0c81da13e996db54f4f817dcf6436ab7462ff5911711faf5af8dcc7d2b79200b57c7f12fdfb8486158fe927ac6bfd62d51bb8b4a2daf8ff5d4b)
(br 129
(pk 4 6 0x13e905c77b88d7afd)
(br 117
(pk 9 30 0x3f6ab42ba21cc57448d506ff11c1eb74168119d46c294da68366e9068f5ca01066ea8ae621ed3ae7b56ee5118dcafacc2316fc2a7da017facc6ae51bd13f3e50a69289fd92cfdc078f76a84839f996d023383c09cd28cbed7e97eeddca2380abe310c5855fdfab13884a48040a7ea049b8c5097bd90c4a5dab35328c1843091894e652dc7be0e6b30167beb7337f64707ac8ff6a5e8119db09fd98afe83b2c38aeb770ee82dfa61b4d6ef95907856f32d8d55f58d063f050b7240d62fcd9a3d3de4ebaeef419a96f9a3dd297a446f915e2cfec355d3df19ac697ac42b1656fc583d7344ac5294bcd55723ace4ca4612a257c7ce9ff3e78809d2230ac14e2866db338838e242ace2c88bd01a31ff164b669a5fe051e80facdc4fc66944124e7aa5ac5fd856f36e81755ee7f)
(br 111
(pk 8 25 0xf3dacaff688c4b3fbfb79886ba97e0e00f8f4fe2597dbd11263045fb84c714b25368cbfa79be344f3055f16d1a4f37a2bf6724599fc37bd4291ac57e97f040ab211535e190aff3f55f65a987f0d2fd242be9fb11090afe3c1afe6efe637248298af62bf676bf51b0e1991a7f214050706a1cafcb8df02acebb1894dbbafefd6bab51a53cdf03bf5ae8d1a91a49877aad9ff66599b88dda350241524890b3e46afe34448dbd78642a0d4682d329988771f29b318117749009c751b943b94d0222970f872ff2c3f918dc5181538dc12ff0eebb69a6ca601e309d4f09ef50e534bdddd3efd24abeff412efb1d5b456c97ab8cb071fca362a498bc35d4a7fd29f3e04ed16d5f1bd92c8252f05cd)
(pk 9 39 0x15efc3166c6a6e0486cb513262b9be00ef7ecbeb71bf445f7a8d332a998abf16eb62437dfe38b66f158de4b17f1a7a14b5bd742911afdbf7197837e99962daa69923611e834bf07057f5494bede5318cb2cd2cc957cd2698da32b4d342d8f6340ed545e29ae3199aafa4f18f54be5c13b156caf9462b3386f8d472345bb3045b1e75bafdfb29652c9c3d4c46be697f5563a2c8d31b70636ffd91b4a2fc7af5a70c432a8a4d909c7ad9f9034a3c582c7864f29296d509dea89492bff58b7c5e34b9465fe299c6be2dfb20a397f733f234b68b1f8ce18ca682fd5d43d57cb3fd80fa4c392f0511baf8252fa0dc40e189c7511d735bc868203e292351c4b05f4bd9236ea6babe59fd3365e2d967cdc6334a54506feedcad158e32a0a8bfb229b2c52474bc674496fc4b212b19e6f6fd09ccc8d3f425fd8ae3d514f3f594bbac58127b1e83c14fe37024013c6d56ee15ab635ea83a2fafd92f57c1aa23d43a094b1b9f81e5bb79f443ada097f4b1f56e1cc1e47c510c7e21ebed5f0c0715f439205e1))))))
(br 163
(br 126
(pk 0 0 0x0)
(br 129
(pk 6 20 0x294bbb1d729a5fddaf895735e955c28f1df315d1a0974d8c97c5f3cd7aa35d88cde8d25fdf0a79cbc234ba489d1a9f19112be27c115f3d35ff483fec14ec4ea0caa9744bfb11d3)
(pk 9 26 0x3cc0c2bf07fd91b0aa52378d5a41a3bfc4f25e5344f0e6ff7f67f641e92f42768134a3fb871fa39ae20cfdbba944ee35b7c9115f6b88feb4c943492ed7fb4c2a2791e482d91a4a5eb1b1512afab51ad313c8e1511ef1124f7caceab8ae0d1e9bd1eddd2f3fbff0bcb9bbbfc126e048dec84743818e876dd572e4cb13f416d5379b5ea498120e418685d67097fd643c2313bcca6ad115db4c39b8d2e27accd82357c3a6ed70488f0e170e689114bbd853493414fb8df211ad8b7b4ad4f8b8d27e23fec17c52fd9e902238f16c34bd1aabc855f24f035922504dc038716cd7cf66cde922be139a43d784e7f9de0649a35042a97da1393c822e27dfdcb8eacd2415530689ecb57c466de3ef338711b7711519bdfe531fc4f5ea344fa055f79c101d7a2714e1cafc1853831dc0ef369f7f64ead2252bf5709cc30988b48544a4ea337fc9cd10f2f0f25c468d7b163dbfa4484f9a2bf0625d30f406a566ac75c69af66ec82bf030ed8562324ea230eea558da62d93cf661bf5641ed71d09f7)))
(br 126
(pk 3 4 0x3dfde8b4b1c2f)
(br 111
(br 167
(pk 8 23 0x1a748e95f7eaf5f2974fbeb5127cc4dde34640377a8b4edab83be9b1c4e0c65e27639be448bdb417fe80cc58308e9876fe3cd2870bd45de57c4efd5eb4cd35ece35114507fb13c198e1cc750617988c9c6a3b42e13cd8626953dd2ef0a77bd8afa6d8fa647969bd9201a3415fecafa89b9a62bf06f3069ea8f0182b2edabd37717815d35305f1a1ee5c75251b4497f0f5c22fec2bafd0e622bef6d22be53efdea7f6c7824786b6d9)
(br 168
(pk 4 6 0x105657d5de6eff6151d)
(br 179
(pk 9 30 0x162fd2c764f3350bcafbda524989c6467064655df0b8c4b2830be4f85ea658cfaa218e38bbf32bf8516c6ed2e351018c7349fd520c82cd79a0d62af9648afca6019fda5859715f2fce8feb31304944d2122731e3d763eb7d28b4a3c0ede51973f4f5facfd535926cf6c70c6ec5fdcc1ecd11e3298fa97d7519ae1d62dfbbd2eb18997e074fdb7771b1cd346e8f5188ad9df3e17c683ea9565de37c694d628397408247a3ab2c382f438a99a171f4a6b2095143c92485bdf55ab19ea3d3a49cd3361c3af3bb12813461d3f82f3524c11b813651ea3ba43143fe8bf6ee0e8235491f576a331eead217a1e36f4030240a54e7f9bbc115dbc27e6f0c851ea4883e77a0483d06330b9397a4a7d5040733e90daa077c8dd6666cd8758c1eddc2196daa66e31737945c627899bb90e0706b2af8d28337eee7f10ab2a701902af8a857e0b17d85116ea0eec429055f491fd4ffb)
(pk 8 29 0x9a4bdf22953ffb6903a1d7e20505ff6f5594cd29e0b5c3bd20b46520b1109acad241725af062650988da506a57be872ed1954e171dc52ab85eeeffdb5d2f3fbf3bac6e6201fcd6292b2a04958553ec2cd99a171d778dd8e276ea1d66b2ac536fd5fdaea7f90f324c4a3d0aa7def98b0aa627cc43782c3182539717f37632944eaf7d32beaf93d431a4a8d66ef1d1fd6513d6232dd4da8848a617c5304abe799f4bf7b))))
(pk 8 42 0x17ef3d7649c3e42b39348be6283ec51f417d634b807e9cc58df359846b3092381223af9a952eaf97a57f6822828dbfaf06a3f92682b3bd51ada7e17fe6aabd5b8fec52d7699b55f5893abe4a6220491a5c8e5fd79047f3f517dba8d433745f8681b05f262e10991c9d47e8dfed65b202768b8836462119f825fdc919a7d0e3db68bc2f5545ffe2bf746a9f59a5858be4525343f6befc1ef6b28fdc65fabdea972069eff4385fde14d178186bf4404cbefc0daf3cd0d2eb7539631277ef94dadd2ea2af846b623abf690698dfdaf5650ec9b25f8190ffe339b8f32be7493188328ce032da1c128d4f867da94bfd4e92fee3c09a3aca234bbfb3fb3f1fdae2b8f40e0babea24a3495f1f8540e69798bf6f06a35247ea36bbe4c4d3050e46ef4bc571eabd3767345589))))))
(br 118
(pk 0 0 0x0)
(br 124
(pk 0 0 0x0)
(br 154
(pk 0 0 0x0)
(br 129
(pk 6 37 0x46a1d0d060f6eef921471944bfd7ae711eb451fe7bbe4f8680c0e3a233f3f140839cc466d358c855dc0e0f7d4a62365615a3d28b2db5d7f478c2ef1fdfae53dbdc36051df)
(br 134
(br 130
(pk 7 27 0x1ec4e11afc049ff3ef4fbcc3d6c5f8d5b8d8471e13b1494a589a0fa5f234cd247e0310c38f7aa43b9cc44f07836738f7de3ddf8f71e877c9bd0524062783db65c254fa2cdeaea09862789e3e5fd12ae1b22b54de8d497280c97738064a47c8c25f9094cb689ea507addba8e2108cf7068b1947a8adc1e1313d25f34f)
(br 167
(pk 8 40 0xddc6a273b0a030a8e8cd6ad359a4aca6f314a3188e90aabef5d56528c41e6fc5722979a05161cc048d94f27aaed730dbfcb65fc68fc53ef235beb2a89bdc63b3e7199422ecef188731393936291f4c5a313c66fc7e8565378544c2c666c5f2757d524c48a823aab5a89eb10dca48d39cb28aa38bf778fc74deab13d0a08e747e23bec8b8848c221ba1252c56ad311ae607e7788c7e3a02a5b20c404731f4660e68562923f732180d46fd6537966ad0b9411df8ea3f1a5dca43bc8efcc96558a38956693a4bb23fc8f6ef2161b79)
(br 115
(pk 8 35 0x1a608c7c665b23faaf916d0da77626e4a6558be7ea37943b294c158f0785c23ed253f1df23f05e647cdf0e25d1d1451e912a1dbcbcc8b6ad8412832ec4fa3ace62a25b7cc6ac40e3765b4d66f359410791f430fe484c8d1ef89f3aa8a128bd18d59f1fc7844544fc68f645063f0bb4d4c473be218ddaae28f19129063e0f7d6035a85779a70c46f52a0b75629b7c8ef8c81c2af61892bcca61704b4dbcca483048948a9b79ad4a68f7c85c1e3252ef2c3055d5a3114ca1fb31608f5651df1b29d6318a1e50f8961729b4d2e8f5fa36ac7b1f20771515d8c8083c66170c576f68a6f1bf49a54769a4fc8f9398628a0d1ebb5dfdaf92504f66d427435942277cbbab6f2841fef34f)
(br 179
(pk 0 0 0x0)
(br 70
(pk 8 36 0x45196913d2ea2bb41825a60343aadde53d097e625b14f42456566f4941558789fa78b88c4a09ef2349978aa61590c64df0294be076aa0a137acd65ef10ed48e1aafc4ccad6787568871f27e3cd2bb0dc6a96693bc4e3d7d51f23a0c6cef8a7cf85c0ee121aced51ea966f4147ada48368fab27f7927d1477b795a8c52595a5d766fd2466903097bf6f28f8c56a6f914a11159aca1737a083bfa4d419d2f611ee8861daa2ff48198b565fada968d493fb277a1c46a34785d2fa963beadf9)
(br 103
(pk 9 34 0x51df91cde23977de3be299d09aca6f414389e926291c12e558a344f1dcac2a439f23e6ede4cb325d75727fe48f919a6971bc7486b351b3933f2386dc7555c3be9c7f328c079a30dc379bd1a9508861c0f670aabcbc311d0c7a863caab96d0ecbcac379b8ea1c850a91d160972acb44a324434e1a9c8e53d59f18b76dd5d5e4d46432b93e21886aaabf290b319264296b440eb392e194bb4728be7e871329f7910a8a486d6672e7260971d48ce5321fb2c6f150aef98a4e036998a45e187acfd1853426a28f15571fb27f57bc0ecbab77d51ace15b5516f0de78fc4c131523a34a32384f2b1decae6505221d2957fa93e71d50e088d551f89cef93e176627b0ad620be9fb47942b56c2d32393aa0fbd16151d13bea83446568f1f11a3bf165d0a8bead387190efef279e3be46c12312e8ba7438d43980b58bcf15da61b0a91d454afa8a643cadbca143fabbfb225)
(br 191
(pk 7 30 0x42298b1d1a6c4e3f42f0d242acadbda6873954c12a70c5e72e17d9f1b3704c8c8e53ef20da14f301d887ff5155bbb0a7b6980c021504ac48eb743d96c83709d93d879445c53ac52e555df6c2076f2095dbcec90b4a4ca571df)
(br 64
(pk 7 24 0xfdec8a42a0a3de1aea0f03b790ba491fcac460312877ce9a7f50aaca11ca73ea790a2781c2a0349128e88c2623c108a108795bcc8aab8bcbc35d58a2303a480d1a3b65bc8876504f7e3f3bf4e2c8dad9bc47ab)
(br 109
(pk 9 38 0x11d6442811098cf93f764fea855bc843de433bf2d6a3304b4d06e2a27787b8c87dd0b947aafa977cb700c8b0addc7d19a34037584f53f94b243ba2d84b8a0dc67089d6e1e138bb55a6a65bc16f2893722c4fc7c8854a61ba1a9e099d0383cb6176f3e782acf90d6acb41aed469d650e152c853b2e2b9ad5069cdc27c865b53d6af0d8f65068cc303b8c650813a604f46bba74714c44e977bcbd80f13832abcb0a4c34a44376c744b8b95737190c317b7fccbde4cb1641dd19a96a615b551a8f82ce2f78fa117b15845e40a5e1a0fa5f5a87371b4d16174142e2a57281d4b1ed191c44f7a15e788284c352d62428f4772b6f236233bc0908f791d6e0f9f510c6135dbcf13d068f11a09df13e6e09d64f7dcad529c7c451e0f0b986b7614cbef43e0723ecad0d186ba64ffd40a5e7995c12653ade446139df27d4b598d2d9f87e1bab)
(pk 8 31 0x86abadcc33bd4d2f23b85aa222ca9a5dbc72b752f656a3330c0215b8eecef9c31ecefb888c13418ce53e524d6761405a8aeacada61b04a1eca6505c9f7b43224996dfd345d9887797aeff7b2b1388ea2acba9ad6c8876e298792e4f37d7342150fe4a520bb0c4bdd87758d5d2c808fa0f30c66157289ee341825b0d88314bac426cb37fbdc627a0c51cfddb55c47e2209496992e312d89ee341f41abad3599d0ad387fbc9e6424629ecb7949fa84f90d4776c5138550e1beecfc3fd36f21f9186d6364121713d6f6510c2ec513d0e5b89a8c46de6949f2cea2842e8537))))))))))
(br 167
(pk 0 0 0x0)
(br 104
(pk 0 0 0x0)
(br 114
(pk 0 0 0x0)
(br 107
(pk 0 0 0x0)
(br 132
(br 109
(br 163
(pk 8 23 0x2d45bd90780f48269c43ba27448645d551e8f85c611ea6c06b5bac9d5bbb344f079877653fb94e8f8c2cd04d8c1feaed25b47aad67f40f294ee58eff7558fd028e02f848e91f130b88dc46a04c6b0a9794f36331857646ee8fef4ef597386f3f0fc8eeb5790389dcb65634dbdd76ff0469b3fab239ff1a7fde886d4d23d0300e747f1e098fdcf0659de4831d46804d38cfdd570ba3ebb559666cfd3b3e07a129dfe7e06a8d76b34691846897f81cb653848ff95b791b)
(br 171
(br 126
(pk 4 8 0x83aa45f30defe63e9ce03)
(br 119
(pk 8 31 0x3f56aa53f189faddddc9aae308c7bcc70467a9f8c54aab8fa8d032cf88a0def44df656ddcd5e2e547e9c5147cdf518aea5189fff4d1fb4e3394dc6bc80bee71cf3e9fb0714f44c70772a3e2351a3c93a8969fb66328fea3645f09f2ef4efd528631a30e9062aee0def4187327ceb1c3f2b9de8a445356ab8fe11b30c6349f64c5d7e61e79fe81dc59fcad083b4499774a34e3121d71554ed243154859a9b9f039a6bcaba37848c2fd01f8de8ddcdf5d78aa29b47c9c30e9c1f69e8b7453e290d14f29b4ee5f53f6dddc58e070291e85fbc432b85b6f2329eccdf4b62b14fde158d566c32bbc7cfc13a8bde9f2b048a21e61d5c6ed11ed580e7f0634e9b3bd0b8c681a108091ba4c49b27574310910e694fb443e230de90612dbb4ea21ddabd66fea328a747ca6cafeb47)
(pk 8 35 0x13e1d0d6aabcb5dfa236ab2c4b41f15c0d1352b94d5bd0ad1f70ab5bc0d0741558fe20a13517b44844b1955b2b1fd0768f0f142b568aeabb2b55a0a6521d1818f7a3e6f05f03bd465ca5384c6817c3a2646216561da3060190647fba48db327c6ea8884c4dd77d386227c7daa10b7b0ab86dd1fc4b7d69dcc365bd421a29fbb120c6aad574bf4fdbd3f08453412cae8a791187ea21a538794ffaaa37a3e13bd5990634868f3bccad049d5c264cbeacd3bb78c28f03039135db4fad3fb8267a32b46b958a51019555e72e9d4610fbde8fd1c048c46add35cada1e6f81c0317027dd05063f5590c1fa123598f56c3498deac5faf3212771081219ea1700aeff7aad96aae7)))
(br 123
(pk 8 26 0xcaf2b411d468fc7d6f24debd38132911b4f4add1e1fe889bc1ddf67dba18c69fa7e0884deed09cc93e7e988638abb6f2abae66f3fedd6ba11affacafea6bfd63f427cc179fd048c6e187e3a2323b7946beb185ae09008c6dc09b52ad7a6f119860106b791736a1e53badd12f32a88ad47ebd0693cfd204fc36420deb9131aab1ef1f7b067e8fc262b8357aff0ee560dd593ebd096f3a59603)
(pk 9 40 0x2f45e92c133e890bfb97b1a2ac5d08bd0958c8576de5ea390c37c7556836badc12b1fb91d66cadde8d1e8ff025551956d715b7aef2fa6fb5c07d38c6f45703fbde6b1848f7140fcacd7b10291fc75767fd59efba832701bee2e14f3feecac0a46ab346a103c7984de896d341bc9cbd0fc506b2b1ab881d663d1d77b5c27423fbd57ec09aee7b8f5ae23e2d5c0f6bd9c04908f43c2de2836ad7a32b198047a6fe3ab4da7557f73bece139fff5bc95abad4ada5efbafdaaeb3a0ce771ddc5e9087aae075770292f4aecac7a6faef65a52e111568aee558856bb59b2b211df71fc27ab6f28d8106affd5aae476578ade68c17389be1391f1cbeb2b9f55caa3fb79431b0b52976e28ab0f3129f366f317c37fb79238d9f9fabd048c8896c7a9f9196e430b8fead79b5cbdfd1d7788caaa31fc78f33a63e564759bbc7f4dad5bb90cef17412091a34aa3f1308de30df46f4269b6ea0b3f4f43df308da8bd9f39d56d759bbc4bdf4efcafdce307a39547e4f))))
(br 121
(pk 8 27 0xb51b5d9ee751a79d8caa0523adc94febd80f66877f5ba3369c240a1de1026d45bf33de88d94fa5958b6e72706e2456feaf4fe0622ce7c31b7475a4690d43e6079398a437b9ceaf2b9967d3fa5ea7e96f65cc24535282b343f71528c28d4d8aa8412cd188ed11b6f22e13195af4148611029ea45feacd4ed28d1b1a436132d896f655deb54751a055106c3c44fc0d9febc181702deadc3a3f4916e9c9c5b09709ef1a02e905e8b2b01acc7f29626de0b9f8ea05e6a72d8059ad7719be551b44a88c55a43117baf426cac8c04a4aad461cc7ea23fb5c2e3f7cc9f316b90a954eb98848815ecc50ebdae61e3613f905c0b83b356e472a94d5e9ced701d0e0c9e3dc1d56cace78f)
(br 112
(br 119
(br 162
(pk 8 24 0x234a0f009ec7d27c966f62f80b58d16628d2202d12b280faa6f07ae62dfeb4b17c692746c5d390589c53cf857ee1707b17d4be629c19769542fb0833894aa4ff9ed7eee9632040536c5f0baac317b6193e1bf735b30c2b3787f075591fd21736e683eef8ddc7d799be9ec93eab738fd4307a944a6fe2294df64aefe6cd7194e64f683c5b6d00ad47f0bbcdba4f2412ed669ce350bbf5560a6ea4b8a9c176f2d7dd56a5468fecd7ed1)
(br 85
(pk 6 20 0x272ec2b184fe7b01d3064ef7566b89bd5752d24220a7286c7c19e699ccdf91bf8a028387d55894de3fb57dc13adace7b37bdd243cab02da84e9f7ea380f7b1fce746d1)
(br 169
(pk 7 22 0xf745217994995ef82f5738b9c253f8ab8be9dd1f83db09081969c3a6f838c342b887488c32b89c06fb9ea923f39dc51482e4defda929329fc9f8d20bfdb2519726c54d832a344e2515c4769eed215c947efac0373)
(pk 9 25 0xdd0bbe4026f1f54af71d09e9cc30034e4fa4de655b20b8791f07894e737ee607ae6f603ec99303c91edb417cde92cd1f5ba42247ce4a7b8b31592af3e1dd6305f6c2faa4f9957a50e98bcec8948cb65ee271280863634a40098c092939f74f76d29b4a13f18039a3d879fb374e3f9ee1753130dfb76c71b4c7cee6e566805f2c5396c89c5c357698da807a72a805c60fae84e428e0091f452ba9164a94a6d8acd5748e612b916599f051be0719be5c44a220f5da52b9bf5ba5cc0e01113f46255b271837b1669f348e03e653d9c4f6ae92683b247b529c73c95f4b5052c8f62eb9b149337c7bf76aa9dbb36690e9a514b7c7bae9fb730bbdc7b054faaf1f1c4aa49a6ec85c0add5cc8eaeb3694921db27f0d3540723b8a770d52c35250d41a8a4f323f4e5723e47d4e4e052ee138451f0d15c3a8a43dfc525265351994f240aa5b0c257c8b6f7731be078d14f8b3618875149651f39dfa9ba71fc6a39c02f923dcd70c55fea9e7d122511433f))))
(pk 9 38 0x574785dbbafd88acec555895aa1300e861736c7cda3d4b7b6e60179c7d1ea7595770f55b071cf0253ea988ba9ec6a572f247ee1859e3ffa498686395c31596ec7e0cdf4f8cedcfddf47d6f64f0ae8f91079f81a18d93a596f034aa94887b44adf46719f2aae39c3dd793ba4119f9c49948dedcad3120040678f29ea8919b6c1888c3c720dbe1c68a4df6d79c1ee89f1f0067710663e4c39e0e6c2b8b91cfc1e0e7655d696fa9f271cedd1ef6fb85743ebb5f39be3abaa255a22c512aad1ee5030c7e42ca0d8fd58fe2272c78d4c990a97c4b55d4b0994d6a8560f37b4bdffc1205f75670482faac3ac37ea9c2609a2c6fb75a5ca1bf4c58c6c9aa12abf70d23fb54af64886f5390bf4c3b2224621625fe6aaadce4592b88f6073fa20735794d986275756e0966bcd4e472196ec888572db9e48b2ff116d44c1b34df4fbdc65fba1e446882634038f68f86aae232adffee6d5b019ffa4ff55a0461b73743f9b6f2dc7ef7250ce6a47e360d24129f05))
(pk 7 27 0x23ea96c0e3d81cb605cb510b9f947480723d5f111fbca307cc9aae3d5754492601172cd0dc27eb3bfc920ba15da1fd52ceb335fbdfe42fe87e7f2d810cfc5d66acae0ef3f7a8b90bfd7303e9113f41421b26970acc5eae21e2361f92cb28facc868f65d3977ee1f8993e559fef25103))))
(pk 0 0 0x0))))))))))))
(br 171
(pk 0 0 0x0)
(br 173
(pk 0 0 0x0)
(br 130
(pk 0 0 0x0)
(br 134
(pk 0 0 0x0)
(br 132
(pk 0 0 0x0)
(br 107
(pk 0 0 0x0)
(br 123
(pk 0 0 0x0)
(br 158
(pk 0 0 0x0)
(br 170
(pk 0 0 0x0)
(br 169
(pk 0 0 0x0)
(br 136
(br 162
(pk 0 0 0x0)
(br 129
(br 163
(br 113
(pk 7 31 0x23aedb1da77579dfa6fef49ec1a8103bfd8a118936d6a65089791fde9c72be3cefd7cd257d6511872798269171c8aaf4472315fbc85dca57d4c6d77f6d31c8abfc0e64c4b11af4238724d5a23c20139e6bdb5faf3409088c472539d232db6baf4c9a3c4b3a15f2259eba1d051e77b90967473bcfb8de5aee5044b7f6bd2be23779bef531da5b672de57a22e7)
(br 183
(pk 7 28 0x55bda6e56dafe8323a5dae23c0abb8773b89d7fc27a4573feac27a912aef9664c7a1c311826872bed30563c47b98d2c674467fc96f3ee11f4b794688c2e976b84caf9388483db7fb4daeda1322393f0e63c399c3d2d36ba34463634ed4689c742a1bbd)
(pk 9 30 0x14d666630988eab1da8f348ba17f636f6a1efe45a374c12e9a1ce8fc3a83e8d778fff4465da968d151250b4c6c339e67ce9727be94b1c2e798edffb4c7fd0eb689e3f6392a04f311dc8fd120d11bf887fb21c731a40abf2e3dd5fe31c7c2466d5dbf464462a5d77a0a6d7dfa23db42372f1afb4c36cb0adc8e5a6ef3a8b11905ce2f9f4c3904fc6be873df97ff9862710bfa089d2536dec181dd0232fed4cfd830ba0acabfaec7e1b20cb84ede2986af453ff06f4c2a2157cae1ce7ec1bdda661a5caba5c9459b9eec464bc6dcb8c9757d7a7ad7103054b58c4e43bfcec71e903bfc83b1a1ce876f45708507044f244fddfd73dc54d236de44a0d9195e874a7d8e8379af9d2e816d62a2c45c57587525e68111ebe6189c64baebaf40ede44a15e112eaf986830d8944e7a0eabe2741a24c379b5c2ae2258f05c34dc3717f83935d643d8c2ef97bed08a1e0c5cf4be502f4d369872e21bbec721da44cf38f3488bdc8fc23cf6993dc8157a0dee2bed19089da1df2473a27e3c6c324603b2c43464a6d2147946e99462310b571941f52c750e97151c650756f0a8ae87d4b2371c268f6f2230debb9a5)))
(br 167
(br 115
(pk 8 26 0x15f1943b7912575b9e18769bfcc9b8bcdfa813855f6bbbc8725ed10e4bf5f723670bdd02d7bd3fce485153790d358f77227358072c3850f6bbc84e5bca24d6fec0d1a36fd238ce92e57f609f77277f68d23b901f4fda11cb5b7920ceda62129b743c8dd72e65f5c5ea37982df34dfa7a2a95c43bbe6e8d7b6644bdca1d1b361cb786876721ddae817799312c0c8343bbc4b46bf57f2974c728d9b1aebb91acb7b89e259bc2a57c7aef06c91e7070243e76690309fbce3d99de6d06bbdcb5cef4957caf33c8e7dcef8706ff4f7de56c57db66963b2d2e0323a1348ef4c92ef468ec54d22965d76e4df4d99372939b77f34ef48d77b4d7a7a7789e0ca51c93d184e477ba5e811ded31db5029b7282b2476a33117)
(pk 8 35 0x72155d8e834195b4868d412be5bc7e2bd23482cb3baf0a7755da6c572978ed3e0135ebe5b099667e55ce89ddca8be310ee1cd123b40aae5b21acee5008378a6a63c588fde5c323bbc0c0357c0876c11d13f0de882f5f4eff584772a3151cb6ff83bbbca5ebe270deb08738e39bab6c1ec57e967534bd012be03dc80454df46d5dcb61d81aaed3407e2abba5cf6b1bf4625b13a24271755dcab398a06131daf7e41dd2e8d1d698aafed2e97a794fa371c86b3963ff5efb8c5f711e480c03bd34d7d637b91d9ec34017fbdcf7afa40ab5d07cde82f769b1c39b946b6b89ee823f6be74f7875e89caf9901bafb8a2c363f46bbcd6131d44a3cb6a637d6f26279ea2b8f5361501bfdae32df))
(pk 8 32 0x4fa400ed2d97d1d90a6bf66e712a3c0613118e854ba8b90725aea72563258e9a34d3422ec9c62327bf903f8c0aa4e18cbeab44a3e85c03d25fc9f4aae229f5773d4be80dbbb97f9f2275d607ddf6c2a70b906f4be718ee6692cc3e5e6937c0615e12cc031a29d0c7d3234c952d3e57c2aef2cc0c7a25386b51bcbb41ae744a04263a7b47a384ac2e32222f2c77c9adc4b6ff4bd028906b9c26db1d278116918a7c8e53da6d8d70854db7a13a15060a878afa1d3e333df6c2ef52dbcd94b1d77382a8d33fa3f4fdd321ae64befe11256ba3d022fede8f00bcdaeb112c45fec7bb2fe97c19ea5fcc9ae672ff2e7ede975c9da89f711ffb)))
(pk 0 0 0x0)))
(pk 0 0 0x0))))))))))))))))))))),
(br 134
(pk 0 0 0x0)
(br 156
(br 135
(br 133
(pk 9 31 0x5b912e8b5a632b2cc607358b7bf238cbdaa546438ca8c5ad3ef1f85e5f8693e4a921321ccc178438735b8b36fc57bd2c52f6e835a6cd2154a8c3dbf199ac26bd1f85e25a50947a923f0bd7b8e1d1eef7543a6e26ceaa4477b1ecba32b72f754bd92179c4947e1ef796e6e5e99ed84abd668ea54f6b63551c4f2f788aa6e27698bf9bdb875aa9f7d6c513c84d72aa31164ab60eafa443bde6691e3c70ed8d97af7fe5f84cb63f79ecd628d5de6f496d81cf61b3fc2e9e8156519b755a5b3a37d7c3a16adda6cd21218c97e17cde3f9f41ace97dc4bd1b2fcf4206dd6e49ae44ad2396dc26e5ff78e37f162f67e1c02de899241a1b19c457e8719face2db6a96caa32c766c7963afb90dca90deddfe97a559a05593a5b099538e179537e3da2c446e1377cf8a94d8fc958e92472d81445021b9d3deed98b6d57f8ba371f97e7b225188afe5559d0ecd1b0eb54640ab2ba9adc6485db3254945bef39ab)
(br 129
(pk 6 22 0xddd7ea447f76990ea45d6bbcc84e3a635034fd026fa24d6472a74a7c8bd5bd2a4952a2d5b967fa15)
(br 161
(br 160
(pk 8 28 0xd6549085d6b7b1ae0b0edb92b1ee638146564ba9f698ce6d9bf106ea66c26e3d5233b5da7c55637c28747b6b070dcd797dd12f527b9dbd34db7661b9cf5e26cea49194ba26cbb024d8d8fe0c83f3cff076636ee7df39ebca963d992b02905d919d6e3eb62499556e320742dd69d283526f6ca542948dceabd63d53543a19e5bd41f65b4a3c728e814bc99eaab8051f25ff2e1cd06f3d667f0fe9b36d275566765795e82dba4af6c6a97a3c0ec2ac683218f8c3084feb16d81dc4a51cc97b9c7654e3ffac815a51f25)
(pk 8 32 0x7a1b3f19b748fc590a4832b9bda5261b74b9ffa6cd5af5990a49d08f0ac682dca2f5c85563d221ceaead757a0c65059a7fcbad7ce17f87f720ea8fb9c8fbbc5a3a24f567cafff3941615729ed6352d2e83e18d9a7e738cd6635cfb5f054ba35b79c356ef07f6b3a1dd26ae5a3e6e41a6f1c2eb2ce77f8dc1c39ef556718dac6c727ecbba54bdba6d80cb8e4e7130f4bd72d58f92ecc6843a2a47e6daf95e2d399f1ffb66db93701dcba563f0a6c64ba176cf8828fff6c7ee70e62a9d5936e5cff9b20b9795bde193147358cfe58e91067e1b5db340eab438bad7d3e6e8f928198f2a506b3ed92e72dd9b12f125d08e41c6a1ed981341b616631924c76895b889cb1e6c94e9678493a970d58c4a579c8990ea9eed53f84ad7699265d05))
(br 101
(pk 6 21 0x7b9cde8e4350589607c7658defcf62a58f7ef76690abc87e952f9d23c143adf1c8a805fb6e1de23f49)
(br 71
(pk 8 37 0x15276b593558507cb6b3afccd73aed3c95b7ac5293c4d344b1dbdc61bcd9b8e71b997bf5954b3fd138df8f84bb254b3562fdd3296546fb3c9742cb47831c9564873ba3d0e8f86c7f7f09d2b076fef5116584a0e05022749c250ab2c447e92873f5eb7ad74d8ec25d3679ce5e8d34364b5210cde139b6eeb3aadde72cb21e3d3baa4b6073d36d36254919d069737d96fdaf086955e151f88aa5aedc27db7526ddfc44c95e0acd490d9081ccf011b6a5fa5d3f552337b)
(pk 9 33 0x715b970e3e4adb1690819ffa5de6555db6c5d2132f757bef86f6ac847dff1c88ec4ddbabc5d1159b6df25fe9917c5640bfb4e2d735b95497fd9a64447f1bbefb2ea52f4a1fe1bcf91e4a923f69416f9bfb2edc5acd591da552f27175ad4eeef39c2554a5d8523f5f7f6684b2ab23b6b08f57cd90926fac7f1edfdaf8547b9d6be1596e77658ddc8e4c3e32a404cf03b3a4a3f4f8bac2a5d6402e23d6f8bd1a64ea54d998f69860b7cc673294b5f7d50638990da15b9c62737cec94bd49a059edb57a5cbd57b90db6d4189475c7366f8cc676b89d2ebbbf1da3d245d6152f71c70538d7ea347d122586ba55637390a8f47f7a79f9ecd5d954bfb334dbcb10117477df8d84ebd212213e397e330c9d1fa7955c02d7d77c59ea9579aff433138afbd4bb1cc7bfaeda63f92566e2df65b8c0a64fd198f31cec0242b3ba7997f8f7b17e12d4ac805751abbd1e9f112a5ec7b41cb844cca94243b70cf2ff5fb7778042ac71f8f45dfd0fc741405c29acfddd713907))))))
(br 131
(br 157
(br 127
(pk 3 2 0x2d9d6b97)
(br 182
(pk 8 28 0xddee07ab70cb3ea9590da3e8362f98e4fa9ef3daea97b9d20e3fca5b86dca8fa0b41b0a0592a8359da0cfcab37620da61dcdfeeabbf90e6b54adce7b1c1a54d3c2f2b85b96db5afdc7eab548e85ea7c99b0e8ed143ea4aa5b48ed2bfa54363b61405a11df24feef658fab2f94aa5e456faab0ffe788542bb53d8edf54aca6f708df479f8ae6b47d16153dcabda5bca81dc4b2a6aec952ca49afdcf7bac0e3b23afed302cdbde36d5a2d96e25724d49ef4a098d15f33e0629e54bdd1f5881c0ca5479f6158bebb7f8a96d9be513)
(br 199
(pk 7 28 0x6d58f1dbba95761d471fd4f09a3f360138c9e41bfd56b18ce7671bfe5e2a93a5483b2b3078d6d719c9a457ca7c3d41aa41ef9d31f483718bba3e1dc26498047d2755889ea7b4be52f7fb4c1fe6e233)
(br 113
(pk 8 33 0x14aef43b5fb75fd0a524ea924fa9a2ee49be42ca1db36107f6f98bba5ec7833cf0a2976d489b429793aa3fc636c1d7452c7d8671694954be55d24c6f625887b4c953ebb4fe6d131c762d33392aa519ceca52dfcdf2978ce3d29ad3718ed853e9c553762e7e66dc75fcb1b2bb1d92bc65b87aa5f263a107f05842bb477f5589081663e1461854d71f275d72481f638be52b17ca68436fb40ee324da654879a51476662110ac40b5d914832ae697a6c364099887b9d282764830f35f6dd702bee8fb0c42da3f9d83b0d9f47)
(pk 8 32 0x137af86c93eee27f974379487317740eb8fa71a569914021075da5e309e7d5273c2f1374a676e4db1d6562e30bebb6141e01e0dafa5297addfe04d1b3ffdd855f382fa53ae556b710bd4a3300bd334c9cff9f2e61e13e947061c1a38dceca51eac987f229473e6c8a13198dda6dd3ed3295efc66bdcc1ebadf2b2bb1db0be67b9ff077f35f0f4f7558dc758535f1da42ab188b4a05c18fa55dd92fb5fb25bdccd74726e1f07aa493c4669f0bf69ee832db8a3e0eb6bdffcf787099028a1d22a9ebac0ebfb4fccd7cfa1d3b590be94d7cc37d466870bc8a15bcc76d70aaad252fc2973f907d40ed39e3b0bda67fa386d56a7cda1)))))
(br 133
(pk 9 32 0x35f2d5594aa9152e26ef3c6710935cb1ca92046ee477368f0ddbc97c6e0d4326e488952468b279478ed122787527fd16b3b5f2e9244d1589f1746e3b499b21abb7083736eb307b85145496b6f0a4bb5fb2496be9489a3a42db078ce27a6d5bba3ac63d92cc26877111be54b529b13c676d823a922bcc455719ce4bbe876e16d59668459e3e9a0c0c890e9cb8a15df4794bb3f15fb229de6ec70ee3ea94bf64287e8aff0ad6226b93bc97e24f0dc2b132776e9ff96b3b8a7d1676a472e29f3bc74dc1c11486a4aae47a8fa31c953c507a61bdd61ccdb74768b478794b3e7bc76e23eace10a419d4bd48bb82b3b5df0ed889a1337c0fe24ac9345b947f2876032220b3b5d6c725649a24aab17c89eef0dceb598e2d018349303aecd6e2d36eaeb5df431fea545271d627cd7cea9683eef598f44d374584c93715b052cdd3752b73a5d10f97486b30ac3ba94f93f6ebcc931081ace2d47b4c8a3e84c8c778ec0e3f44b943b8faa51d6722696cd62ed48a941b93b5b6a41b6d2e230adf2bac4f35b8dc45d038eb01bd91f7f)
(br 127
(pk 1 0 0x97)
(br 130
(pk 8 37 0xde13e56e9c21e3a46aba258e0791af5756e4324ad846d62787fe2428b0694f1b4be15a3ef76d1f89e48dee1b71be512dadd7299e4e3d474ed7f4f9aeda77d937508fd1215a2c766e83b2763a9f0f3c56e0ef15ba0fbfcde3f13c26a5afed652cf799507c3697dbe7b95e0f45a5fcb0ae49eeb34ca97d121b2b858d9dd5fd4b5ba48fd2f9fc3593cf8848823da95528ed653ee52e9ee1b8fa3892236e96c7f06ad6d05697c660bed74583596ff6daf5fc5d35a7deee47bb5bfc7d6b99e72831d8390611f5d06f91983ebc0e72f7715fc7eda6b5b9b89311a9)
(br 175
(br 129
(pk 6 20 0x26c5b6b2dff9a62a158fd2e7aa79af868ae6f29e44da46070890f4f2e82abf9fdb62d8feb7ef6e9468a493775f0aa1d7f5be9)
(br 121
(pk 9 25 0x18749dc76bf6c4b00cd4dd3bc0e062bc92480c0e2d1c94a76c44b696b7f8761cdd2bec5e7a0ce6ac5d674923fe387ac8ca3e9676aa5ae82d031fec615294b9d59742e87f03931f84d6a5a877b5dd8eeda90a6f1d5287acddef2d4dc2a92872d42bb63d5d6137f9ec5d19cf908e42cf6324d62b9fcb31cc93a1dc085b1f2c477630b4dc231b95e742bfe00cb5ba9709cf9a6c72eafe4ba107a615cd781c85bb9ef6f8c393d9b886ac832e8aeb9b744f490184cb53faca1c3a3ff19078e15d5ee39f30a666e90e99571f5fd2f361fc3fb91f8f4c73ab18ba9f1ced8e74c840cae59703b065abf89e0ea82d7359bd83b920758c847e9f5957774093b14a7767dae01ed92e9584c740383614842597403d26e9fc72b31748c3d15b518f96b5678224611dd5676ee1503a7c6e870f58e11b9ab19eaf4fdad4e8e58324d3eaba4a1c4f59aec66137b026930300d5627aca4b8c263fa1d76333b9b0f)
(br 79
(pk 0 0 0x0)
(br 199
(pk 0 0 0x0)
(br 179
(pk 6 17 0x566b29aff035cc747285362d6989f637fc3844a6acc7ac43ee49a8cb190267afa48573969a5d15ae2e606f7711f58a4020ea49ed9b65d)
(pk 9 29 0xba0ef0ef708a9752ca95ce431b4aac735e0af108a5e1947b15c8ea0ca1587700b4d2eb1b1ccf498f65a63aba57844c366369a0b79edd3db915d630ef6c6a7f0fec28997ec1cd614998e1febd65a6428741a0b24deecf2bf84efb38770f8aeb3e5435f2d253067f6d84f483fdb7b88c35d7d661fca5561535d8be575bdc8a58ecc67b0089e9482f81c3fdb9f36d2b02bb6b311aaf0a6df080e6e910082fb61699268a2c60cb4aeca893d708d7585686d45ab903a52d713d7f69aec8419495be466e19b0959141b6e5c8b1c90a6f0a8dc733bbfcd64ffb9ef164f9275652c7dc3c4db47e1c3b452ac8a5716ac3d231d87249f1312789fce238cee49db3f8e67c7a77bdffc2d137095dcc6277e26faf8b9c58af360eed5de2b963c45a926d83d2d927f7d6970fe6bdaca92ee35d38d992a6e872c48c2dab2bb1f7091b70cdb6d321089ad8be428fe02fedb0da76e6dffb1d1f0fe57043e2b6190b5fb711e136eeb0776e331775961563228776970a0c7d52afebbae9bbcb92a9757afebb19b4d063b1fe5f056ff2ac8b318ed258aad396295d6bfb867caf6dee8760e9be303))))))
(pk 9 33 0xaea56d63935cb87313f1d98cdbc4c35cd0f926e31c2235e834aa949779a5506e49b6f1b9670e155581f1edde9e0d729caa78221a3d12526376bfba59d3d3e5581a3c44e3cd914d2856b7b8af6ba076ecedb8f552290bcf6636bac48a52fa7c7eb2535ba97a5ca5c701abd029588c15cda9ee41af888a657225855631fb77708d45736b947e893d31fdc8a019af49fd1cb302ad741a942b22e91a61fe2812148f726bac4f6814b9cb6ebcb39b114e4daa5a24e71c4ae3dac3992454fa6ca52efb892354df2f09674f4708e57fc224725c03474adf2da2ba7dcb1f0474f0b3d24295b776ba05128f888f74f4708e6c4affc01f49a40c93c60d4a03d3c47423dd988f3641a192f5e7149895c487eb3ffc77c8e655e7962c6729fd4ac74097342728e621db1ae3e52ed477ca0de6ddc9c6d63e98fe97491f502d707a9e9b1782f5b))))))
(br 155
(pk 0 0 0x0)
(br 123
(pk 0 0 0x0)
(br 157
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 179
(pk 0 0 0x0)
(br 129
(pk 1 0 0xff)
(br 121
(pk 0 0 0x0)
(br 115
(pk 0 0 0x0)
(br 111
(pk 0 0 0x0)
(br 133
(br 127
(pk 7 26 0x79cd87a4debd83f5f06ace2e9378a0a6a54387367466b4d7c1c1b01113cc64dd0591ff26be2e111924dfe07b96be95250b6f6255512baad639450186ed539478886cd59501d59af8dece686b0dfe40ed50199356c866ce4ad686cb472ab0b805644abd3cc3c75247713d7f)
(br 119
(br 117
(pk 8 26 0x2d6d4aa59c3a52bf72a94669b2d9165b52f316a8fff112e89a113a138b6488e11d863eb7718693274bcaabf19c76034445d6dd88b67e8fb5a204f6a9ba921d31c8e46f6a974d8ae1e25d262e16c5d1aa2e1d2f19d7e3a79b91b85a441755036d4772d4471d0976b62269525d11f958ac5233bcd2e134dc47a32d78c721e8f03c8c185ab5057441792419128d1a3c14725e8c32dc1a1ce423268b0a0d5285c079a0ec3b72f9b10ea1dfebf5596c9c875525f0f0b9ff9a66d197323aac7648b33a449b43952065a4d962f92709f6c4700f2174b52e26ea70a16a5628fc879b6860cb54182ca9377f)
(br 108
(pk 7 29 0x1cc3e6aa57a47fcafcb7170ac9d0e92175f896a9cd15c3b856278791e9241e285c0aa97a8e78c9286dd01bfd661d3d00e95275f85c06ff475d44711ef62c3f2d77a8c3a6e5bd9c4f2a5559a52e55fa770acb6338faff798ec6e050780a86b3b1552bb0152a5a11e0c0c87e336c5c21e8c7887b13fe52f651bf088185f34ba3d944ba42db6e8dc065bb962a542f7f)
(pk 9 33 0x47ca91e72a549d96a907b355e42be2926f609edc4f569db8d6a0ec2733e69aa8ef93376c0f7b5e99ad7d6a5711ea4d521d1efccdf26239e866925b11ae87bf2b1edbcd6aa4beae554a0b065408f44f594aa0577bcd1736088ff348eabaf5ea138384f6ee3a23db36ce1ee3f743d335eccda295028b8d50f37249c209585f6e486ab6f57519c1eb51bbfc1a9ff7a1cdb0bb341e9c37103a6c0a875d40693af92f867afafe926f438152a159ef5444658567f1e27ac0eb6438b29f902df5eb14923f64923aa82d2f08da93d63b0ba98cb2a38df7a87f751eace5483b8ab4d7d75335be2256deadd675fd0ee2aee278b70f8163c6e7411e5caaf371d53ca54ead546ff1f8d5aa0f8b15a4f26b90df17d228b11e4a5f039eccdd7c6f449585ccd2b84de5106f77623d482fe63dcb8f676b3afee3097c7f089aa9b702974b51cc597a3a70d197d598051e3d6e80e4bfcff3f1343f1ea4b8a1c2b7f80c02b65a875cebe1347b7e37b154b1cc951a2c02050edab742b01835fe2dd5042d1b959bfc1a6e2d4f7e43d2dded7f4aaa4ba24b5f1ab9ef43)))
(br 183
(pk 8 28 0x41beabf84193d1e4a1d162e83daf88e2a75f5e936b7aa2e8e6fc0a5fafab303a2cebbc4722db45af52575bea324e0f7d619baaff225d4085c475503d58b62209c1e4222575506a5e172326c4fc4cd8909c386228608e76557f69a0df58340ee20f2a99c4ab90301d45116fc3fab84d6566b9470b97a7a1d6b11c0ce2facf827ca81d032473de39432f4b6bf87114ba4d9183cab2e0465d7d4669722ace3d06a7cd63a6a5e4377ae61c36be055eca80fe5e65fd37c6b2b7)
(br 159
(br 95
(pk 9 25 0x4a6be0618a7ab3495d89602ab42b6281b2c8737de37703131c9f84b7e1caaf377a398736c925dd513f7bfe1ab2516063d19531abaa3439cd58c32b974d347ef261365a7c5525199b61e1715baab39bffc229df489577e6bf8a496ade90c2eb5f28c3a7d7e3f4b90d8ad50d17baaab11031542c75f9b3a137afa952eaacf9c8a52f06895473e5ea4c390756bf20c0dce68cdb16be1dc51cd25191e95a0622055feeb0bd128e62e8bf43b6c2f449f353f66be194128e74a02e4abf15d3e2ea958f9a8b9793e062f734061765aff8a11828ab478366cf43d0881cb84632276590d0eaeaeb5f83df2d5ef5f4f9044832f6b40a6f5f59a131f90c8c6fa3f6e66d6677b5ebab381fb3d1f90ace1c8741ff8be8c539d5cd19ae50d47af9aeaba3d8abd4bc447eb3bfd021345b2d3e32ef0d1637a5515805bd0300273377e15b1e74a29f20dfe757fde3f5e9af8681a03b3885370e3be7c7e3ae4ad8b25b5)
(pk 9 35 0x260e90cbac50ead7fb5f6d9758289e6dd76d425553149cd7c3d64d7e3d4600c328aa587edb76a3537a0c7eb3afe871e8e89a937a08327515188d0e330780d2575eacd8ee4f5f0acbdad55a5d546bfaa195652f12e6807f59363f36d7aabc92d62cbd5500fead7c03335f84b6227135c28f0d0419d428bca28f4de336d946ffbd0eaf6484b0e418998541ac8fdae41daaf6b42e65f78858f19635eaace175cd26f714b5114b59f47cb954cb2d1971f9ad777cbc09c95a9276d1ec56a868bd923a8fa520c0962cdf62a30eda8bb8ae831e84c3babbaaf5a87ddf7e336f41727efc0d8f09a28f41392b2a2c84562f67d8a8305def65c15e147a09c919d16870bfd65e8cd58429dd7cc5219ac4cae6339138eb2550366daa27b157e068e05d034708c7e72137fb35068f5d65a334b95a779ce380fa9402aeb6d0f81beaa24ad76257628b831690832a5d6751da9b672744901a3d5814724e0193d7f438479b13c8a53e8721aff7e08e4a4289ce5c233acea337b344fb1515fc26b543a5c7554a336f3585528358e724322afcd7b501815657f191f8cc845a97d52d4aa2e8791))
(br 163
(br 161
(pk 7 29 0x394c5e27ab7536534a93abbe49afe8adb43cb8d5664292114349d75aac6b9688a374943acf956494491996b16e4b5a35687300ec88b252b9367a0d892ceee12809b64500aac4a937a01fc8892522112e8970d8f)
(br 177
(pk 7 16 0x16ca9e338ef56e5347eab96e9fb43afe8340ae6e4a911a1cde9485686ab9ba3c453bcbcbe95621f0991afd6c5b21f54db978ccbb43cbafe1ba1721250dcbd43b0fd6d0ed5221b8085a4345c736391b89ed5dd)
(pk 9 29 0xbf4396daae4e3c66be7a2288ab38777e55726aebe04fbe4819c6ccbfab1cc78448673b621c8a425544abc8cc9bd57cc08850dc73028a139a86e84af266db45b5f438f53b8977e22915992f5b006819729a6dd4be4b7058b6e54be884eb3abb70d7cb5f5db6ab75644a034384a66452325e010fcec9b259484e0167113c4516430ac4b451fb17c45bfaeb1cada1e5d66ab339c2a95ea8c93b6339b0a8928ab9b4a46740b0ad76a888950c1dcda88684bc619e5c4f592297419beb725b0e649acc674a5de8b4bca5f36db5f12c40b91194d19bcdafa2b9556f91745b271708a2d45de8f08ce56c2e741d9191e815490d1e5293b00c1a28f46a1b92877671cad8e6b44b1ca0e2c422e550de1d663943a3daa12adcf8832523e042e6c36ed754ebe4d895ae9740a5e1288cec2e5d205deba8d43b455797cb8daa27008ba1e9c91b5f498bd722eafdaa171190c7a6a9b9d0fc5d08e5c4a4428c6f3e550bb74068b5694d973549c6ad7d0e1bf786e744512bac02f947a88ba4fb5)))
(br 175
(br 96
(pk 8 22 0x9407c722e5520c0c837c8981a727e00cff6ccb25883a3a2b32ceb4171fc388772b61c9f96c467a511aeb506453a24c9a25f5dd8817e1daf3e4a27b0a51421fa28e5cb2e258778a0acf4742741b583f27129189f25269445ed4115c9867adab0ad34a5b6b313475ba553749f72b617597c8f9836ab758ad305f409c8b585575758ccaa8759a21e10e47450225218ca520326f885c75125d)
(pk 9 29 0x438b5f54da5cd613a26d4ddbf09a7c878135f721288cde19afc26723d872d4468716a049cb1bd08d292e8c2da8b5adb676129caa85a131f8b83b09b9438c85edc1740d905c4a8e1f934bd05f8b5f2cb3e4fcbe25accde4d8cc8d62391596a4d4505d5e919157e812396a1e17169f27cd2d0e269f217253378c2545096046b47316b6898a4f0268724c4f4085cb6faffd0c0d129bc1e06cd90eae114965c52c7f6a269e84d0bd916a1719a5c8c66dc1ad89a6de3320b5b91d093f7e5a8ff34bf252ae3f0fed65c1e1cba32b5f451f8982652cfc66976698b3fb635f3f5b0b762bf5daba2d614f47fdab7d3588c26830bb8c39762d6fd649311d896cc3098b631de89ae68c7427a6c9c47970e6db515d649957cb2aafc6626b909f4c27a1b777c82355cab6a0252f35c60777da590d7ebadc65ab9154734bb5cb5948792ea36413e0d4ab2473210a3a971972aee1341f2fae3b72d40f5fb35c90364b4a2b2135f926721ae3aa05ba347b61701b75291dab))
(pk 6 14 0x4523b9473bb743dfacc27a212fc96e4bb9171c82f6ea2672fd7a1303224ba1e90d44e9ba424d1ca3b97878671fb5f108192e2eb31dcd)))))))
(pk 0 0 0x0)))))))))))))
(br 118
(br 166
(pk 9 40 0x1399e5dd17d6b716afe4eadf48b8ce182d2f28d784f1e754613abc2b09bbcfeaba25e72d9f615697b9bd523700daf169133ce702a554edacd215908d495f3c846aee21b9fdee6f4096cbb63b2d6770dbd5eba82b5da284c47b741b771e43757b265b08b92bc222bef08d18af478ae091fe18b3373f86fb9c47dc371d2d0e8dde1b2c3b1ef7017573d3437b24122dfcf365d3d10dc846708bceefb190477a09d5c300a1f1e834df1e6740b21448f33b643a0e59dfcef41e22b938feff518563cf375993abea42356f21b1cf38d8af5140db89cf39918ecbaf33dbb87325695298b5ca49b8d4e056d5919214086d523755bf04e745e549748267b6cc9b6a053c835fec75b9c4c83c9471b2e3c8f0f04cba3a177bc362c59e896da3dba3d078dc946a710d1ba4a77888d4de5dff19f461c4ba72ff5c32abeb33d65bf617436fa8ce255d65d61eb3efa71bfab7dc82209bca667a5e18cc9aeb668f44894253a2145436d2a32ee38e73fc4a33eeba8d43a45465341a56bc2565d374946a22713751a3c1c0299db9a45e3fa3deb0488c76d3)
(br 136
(br 170
(pk 0 0 0x0)
(br 119
(pk 5 16 0x31fd963b4ab4d5e87690fe8e8f44a6c4eb71cb5fdf)
(br 131
(pk 8 29 0x1d935ba409e14495a1a97d6541e28112d1db4ff035c8f5064377b15a44b871ac890b158b741ed35b4d8e22bb6e94c848f7f8968e23d781847e3665bed8b709019fcff438a81259e95b3fc750b3702a37479501274a6bb6e9083b27e9c7a6fe2b2b31fc128e89114aabcb6cf29c12036ee33b2d366b41a5ebb6eb6c85a669af44a57dc4701825b6a5539a78dfe67a55f2f74d92f855ee3d12d669f19b4c26e1da32892dadc5c77ed0799e0d1900edca63f8550e223705dc96d126f491da908ec2b754a7bd2a912c2b2dbbc9c427b6e855fe9b1ef4c7ae22f)
(pk 9 35 0x1ed36c7955296fb68f019522e0be980b1ec15bab3615e624829b49c76e225ede2e339931180c4a01c172c9500bfc76cb12a388ef60baa43cf711b88ec4e479b08d2b6e11ea7742739c95a929ad9b482e6df2dd3dac4774c7bd4e3a10e8a652aa4a6d571534b652df381b767baaf367b01a140887c330c67798eebc7b206a6162f04a0daeb2373933c1d87209515cc764e436abcdfe09eea4eba8cdb8e6bf78975e639252faf31d4f453cb0a79b6a955e121106bea619ed66c604b266bd5c6fa124b6797e2e32e5e030789c0ecc68924dcbae8758f854564f63b3e68d8e076efcc2ec2a08ce921543ac67b35f1d9e11ef12c14b1f186753db8d772d604822cf026fd44d7ae59bb0b8cdb6e32301f4eb28e014b1e3b77cd243d60701b5564ff22b121a1cd6ef0cedd616fc2e0ec45cd111985477195f6ea7830147fd79775774cd311c2c2f045ca248eb24a14e09295be91c67af82352fafac1a9f20c15c81c41a7678c7038ec7a92e75c47035988ea7d511d462a372ae098729d76b28320ebdae17ef3260b92d6e0b8155fa617b9de7))))
(br 101
(pk 9 56 0x8e1b0361fafb6534d813473369afe1b82aeb5972013d9665462b98f0b9b905894928ad81eb5432cfc9b4aa09d6d6ab7af2ac5f3369d75ae6a53d8cdf558a044f21490905b6c192b455ddcb75e4cb215d6dff0597b66ddfc6769bcd6e32e09640edae4f37b0ceec954de6b7d0509c37dbe30dc4e021b5c96c9c1f528904b65c109ffd127bf90d63719eb6ee8f4491ffee51c474781eb78269a5b95d763744b2dc6c57935fda65c314c64eb79a13d0c36f5d75215fdcb0add4481cdb82d31cdda96d409e5608cda6026d8579534d3dfc9277d1b3a36dc81eb7de2a415a6b10143dfe95232dcdb236586c021a08e4ee5e633a9d7f69bc9b2ca6e315c86cd5b835ba40a543d65127b32390f3ed43c2d87beb59465e6c2b757627723eed6ee8152b2cdaf62ee5dcabea1af360b19c726e69d92550cda9dc4f551ad4ccdf92fe3bc61d498721e278cb6daee3332776da3bbceb1b63ad2f8859f79efaac506cb6fa5b0eb198ab148a4743b97fa55de925a335ed44361dbf89edd71ad5deb75696a6475ac8dc3bfe1ee3d1c30ded3e0d77a77c51ec7505acdd2d2eb9e39e1be226dcf0339c2e3d8bd0b7b89412af)
(br 135
(br 131
(pk 4 10 0x37d48bc76e32d83d6e2a45e5a72b2af)
(br 116
(pk 6 24 0x15dd17090caab186cea3d12dd0a96c65ee73b490815523701497efea258afe6f5d87ac05b7d6156341c1bf3dc5e47)
(br 161
(pk 9 34 0x21f6ce75daa4834647b91cc9068d4de450a9f612fb997debf858db6358720a2929c8e7d19bc36178b2420fe3ee478a94e455336596150e8343cdac5c6a719b5c763202ce7adf1c6abb54837461291fb7a4db1537845f63efbc83534629db72cd2e825028cecb56b34de738b484442f0dc7914e55215978e70da6d8e73c677b33c5fe49fe18d2f11198f5959d7511f2749eec99bcd3de73c2fa236ccc95aeab1229466d7664d5225385cf288565d370c76c25f5f5a52728377edfb85f5e1cf2e873db6e4dc25051f83773c0a9f63a29bd24c77d82573d022d19379ed6e3f6d8154434736215778db1299ecb7f8c7a302e1206c4f7c4fb7d672ad413fcdcdf51957dc05af3dc4a847db88780e37a92eacb221790e197360a2d21e20f1fa5e63ffb856231f6cfb0aa1dc23faf5495e25ef014d4efa336cddce26073e0e6efe32b7668b485520b497bc7655112ef1992829be7be910f5bfefac05af34b3c67d119e0e7b3dc5e05dcbf7418149a6aba64c6aad438ed6e2d2154835c82f2233d1e07110bc3c73c6c7fc79b9d)
(pk 8 31 0x3cf72422d3cf7a9be37c058edadd2a94d7f0bcf38ed522bf7d02aeb6963b8d9a131ac6b35ccd2cf5fc848b52b1a3d4a3394d76c74171a540acd08addba5b4fb6efee15190d92a85e79ce793be54e0f17422bb1c8eebdc68f7153b1caaa958c2f3ce73cc97f00aa40e333ce73d0c5f96b2dc6cd35c295b7c6199bbf44aaeb9b95b49b2d0cee92b3dc3ce12ddc30ccf2077163dd8295ffeb207a6d5e76f939e39f2abf92811414be135dabc8a97a95bea6cf64e2e83d756296c673df21b8a8d6747a544a67d937))))
(br 131
(br 129
(br 164
(pk 6 24 0x19f621df30eefa8d546bb1f45d19856029ef0987f150fefb43bc33bd16a45b1d1e8550eaf202d058048e1dc7f33d5a0f37db75dcd23a97c8e1d3fadc7adb2255f4d1e09)
(pk 9 43 0x49813d94ca6b77154046752a0b59b758fb74905c43d377f34c48630f3a94fbe4674db6edad8b75d1997fd32a5931f84c7546bb7787476358edb4673beecdea59083b87e904a3ed56e1f4a7b567866db952a4db092db1c760f09be536955b99e3aef873740f7b4736855240db33684aea421e8c6a35d8ce3d878126a54ca91ca30ee6fb52efbc3de93a135b9906f49da4707e94da0512956f89242978cacf4aa4b613187ed76339538e476583d6e95779b0da84c747a1d6791076a4fe54bfca97b4a8f562bb1999e5fd0b4d1e2d8d54d5b8edf61d4526dc6322ffb6329b438047ab17c8ed8e3e9f6faed19c821ea31fc0fdd34d74a953779148e3a335d99eb72727c4d877568ed6ceaa54b598fce22669a98ce33379c346159467a9253d745f4da1297c2b1f9accf150243b814dfc6a47f7946ef5aafe15c134df669a285fc7751ed1d80529416c719d6a6d191daff4eaeaa4b7d377e91b4cda632aba094c67778e2a6741a7f1054d4e3a8e210ffa63d5fd4ead615cad21f0b))
(br 133
(br 158
(pk 8 36 0x54eb90d5dc67196e8badd8b83d6ed32ef7d371566d6755c573263fcb3d5766f5d43f6ad59cd618d12430356cdf518d3159b43ec57f86f354f96c07aa72c55fe37c165fbbb3727c4c03821abeafb36ca5f9f7ce79ac485047fbe8fbae8b6659a9ad5ab39d1374b5d9bbf5614266f3ec3b3294b030d717d6327514e6e6fb105f57586e4da3b1e1bc7e1f8a9f6ff2de3d5d1d720f59be4b643e21bb2d5a5b326aba3d7d26c0b9d72030c6a309a09856f478b45d97c2b14e40a96c5fabb0a38eb3f763390c394295dc1b5c0cbbb19f6270b8560f1900d36a7420b67f7421034fc1175126b2df7813cdd6f4e1744a96437989c641e3384352c5f4bca689c65ba4316dda0d7f3fc826fa65d46536b76983c672141b2ce912b727c3418c850ed384ca78203a93bcc90dc8eb45)
(pk 8 26 0x831520ce9b74c64422d870b6a72f0578d5d0b47ec06e4be9de2b04cb68f17566e12a7fc34a96de51cd68daa55b8e9a3302395b8cb6d5d299ea83521682752bb413d4665e1ceeddf05a2f759fe54eef18e794dd0d03552066e169bab75da255d47835c90e4ea513dca42323a865d6228550edb2d0e577f6ad85644f286e1aef21b581772ae854fb034866e89708ce21f1add668f412de94742d6b69d90855397d59b1d1ee1da4fcbc17534450aca682aeeea4966077f1b70736208bb690bcd85598dc757f115ad0ee34d96c2a8f15fe472f62cceb5df2534097d62b8d6737d96ad2185c06758532ef0ab1bcd67683d6e5352f191cd48cea54136deda642b32df1))
(br 102
(pk 8 42 0xe32388ec737adc3b13e74084adcfbef2dd3d62dd31aa529530eed4430677a14420d29b393275d3316ca3387621df47e870d9bde7eb8138510adc42a63b59694c515d6535d98a631d96c24fb6fa83594fe0494e480dad098cf5b62a48c63fddea66f2750c692b284d06b319f68851fe1ebef0959a94f4492dc1494d9e59ac6ad3fbbd6a3d6d4fd74f265f47f1e8ce6b6dcc7c4979a4ff04d24362aba3f88e64ffd6557069b95a711b6919ce3de2197c6a31f89fcb3ee29e15b46e1e1256ad7e218c6a372a84a54da2eae9c60c6738e98b6fff7154f48e8271cc60f8f29c8e72c7bbc7f3ed266e167b394488b75b62d5d8eb)
(br 76
(pk 6 31 0xdaa754acadc6766341ed3696d0fb9b71da697bbcf7b53d53b86eb70f1be367ba3c2c7e87071f7a4914247f575a633a08ecf523ad6160f31d43697e95d8b51222dd3d8eb39)
(br 113
(br 127
(pk 4 5 0x3daf1e0fda9dd6a15)
(br 91
(pk 7 25 0x7e456979a7d06d721ef16f8e6b131cc09df243b010b4e6ba7784937761f76a53db316bb8123cedc723d06ab58aab8965abfa564beb3f8e2d6aeeb2ed02bb53bedd7f1fb4aed14efe12decea4cb4fb15c2e3753bc1cda96a76cf9d5a3f4929d48cd756d6941aed6e1e09a70f562d4b84136b6933c854eb319d1edabaa6f8c928eff)
(br 157
(br 114
(pk 7 26 0x7d4da9ca8e955914fde2e19e26618efc5b55b9acb22e3ea9424355a90a18c2fa4a5b6c196a18c858eb369d3216d6152425a4a69550591c7d574a7b24ad2f58b1cc329d9e6d834a8ecaef1adc0b1de13574d7b46e1bd9b4c2e979987f7f)
(br 178
(pk 8 26 0xe60921a7c9f3ecc9b5b4a087d8ed3626cc61b19e0f4161b3eb758348e978ceb282b1daa0da7de31fbe543ed9e3f52c67528dd2ac2a6d05a3d2f35afed3198b81f5f66a4bf1ef77121bfe1c9b1d06b2298b9759d817e08e10929999369c9bcd6bde3bf7d198faf36154a1ddacef338a74b5ff692fa968f0986356aea6fb4aca103be85c9c9b8eaad05e9d6a5aebacb4fbd65091f46a3f0a9f60a43699e4741538eefbb30771ac1f076da6b931afe531f4d69c9)
(pk 9 20 0x7d883e7c585165ad2f79b5c86e3624beb3152c4ce9f19325f098dd5a53350bbccbf94c6ea79f5947ac119c77162fb29b2d07cd63385d3e1330ada31c90b34ebfed2c89ac61729ed5a61aafe833f1e4d71adae2a7d90c35928205829d3adaaddc4f56b0904ccb03db4935bc9126dc24cf5a9cba7c44b4f2951a8b12c64ed6999eb57d9fcf30ee4919a0f9bd2f9b9323a6571385f6379fd07698ea265214ed65a5f3cd257555d45f47b2dc6fd92fbed63413d49231d77494e835ad3add8be3b94f645318df20630f298ce58a49fdc6f93cc5f4c9e66cf96385db080b09cbc79daa654beb297a9653c7f9e5963b8ca61b0c68e9511c2e83016760993ca54376e994764ea1ada91d2feb8951fedd369784d52173329c1ec5f23ab1493aaa52a1729d4c8e79ac60cf39f0cdaef9594f9da5f09f3d8d6bb4f927261eb5baeb5680b395ae3bacb843fbd4c35a89d5e697d3bb3e759a724e98666bdaadcf570d494ea919f64f51709ef)))
(pk 9 34 0x99ee71d9dbb9867f1fdbaba835fd64b753126df4d765ff1d3e6badecc2c4fef343efa8dc0924ac4feb3b70febed48e6791cf9e79f0b6cb4671c84bbea5759ae958e9abbef93d86d0fb84df5d5cac521aedc6b357ed38412cf1b6a69cd7056569ccf9dede3716f2ff76d27dacdadbaf3ddb67f27e0f8d73b092fedb18c81b3a921aeed45ff6d02a71d99e529dfae43b52dc149935d94c670276953c6d34221fdb3de4a3f14785cdb1c76e0d4565bb9f31cc10ff07cb5b19ae843f84aecaf5a8276ea46f1ded3772cf6f6659c59e0c77de2ed4de62b9f66f04a1f215cacc6eda396f8b87f6da395217921fc78427b578058ee34ad2f43a1e90cb158e57602db45c1a926fe92a4dd5a5f566c54f90d04d64709aea8a9b208c2a050be5b61c329a5a9d8b5056ec77b92f1db59dfe7b4cb70933c354f826943ed99776536aba9b58bea09417bca8f95d9f676b16da952f59d78beb2d66b3c92ceaba5ff595f7f0aee155d8af7453df8d5b52694713fefca8fff))))
(br 173
(pk 8 33 0xcf1ea12026c41e4763a0abaaf224fcd6a04a4d660f216ce588d87f6b3fccfc7d7295867fa04336741624e52a7ee0486e547bebed295e66799c09a59c4d3096d6b9f41ea4a432f5f73f8d5b425feb33335e0cff314b3e9c3852f13a4d22fae6535e4d75256826bfffb91d3caa66c64c823186a6e8a6b82477f1da7b99cdb364526e9cb5599f6154394d9e84f719c2ae11fc959b4ee6d5b43b4a7925efadb53e52926d353b319f63b94b660fe31e0ee42ad47a64ccf21b2c2c85818d364d8168f21333c79cbd6206f8aca129b4a9fdfe34c27bcefa78590b3507771426dd289f722c96d9edba7217)
(pk 9 32 0x363685c7d593d275212baf9ff279b5036ce6bcac2c7dc484fbbee871ea4745208dc8ea76ecbc0cfdf6a08fe3f43d2837a3fbaedde18d24f51da5eb5d20318d4279fc7a23f7a773bced243d157ced38f4cd364b509ee31eed38fbc5f4ecda574ac78a6127b63dc6b3a5e2ec5067a46e1623c3b6d1212377dc3c44f7a91d636c87dc7bc7e9886a54b1f46eb68cfbd921f0f063534761fdde479790c4ee54d3962a6a519bcdc610fbd657ced23ffc7d0993bdaf7b77528148fa2719ac94d65719bbed1dd8b0b11cdc1fd1c058a83bad8a7314a388ffe9dcc52b6978fbeeb2a25bbab476c9b741bbed15c2c654a891da3ccb1b5696c6e1572a10a63b1eb5e170e37dfdb613c46b1ab611f88a5e17af1adec3727f896837acd96c72652d46f4c9242b35b2cbe4d3e1331d55204e3642ef6fddf16c6f8aece1ea7ddef273cfb8f715a7721492de934f2ab6162175dff01de056a54f78fed3f7078fa153dab47ac552c5ac9884b5093b5da1d9e25f07703b974d48a0f4796e94f0a4f581483247e924f138c12170a7bcfed8d69f1aa4d74379a63cd51218c9fe245499798ef67fcd8156b4393bc79112609fd1d8a132d8ec75b9)))))))
(br 116
(pk 0 0 0x0)
(br 111
(pk 0 0 0x0)
(br 91
(pk 0 0 0x0)
(br 129
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 155
(pk 0 0 0x0)
(br 105
(pk 6 33 0x2b545cf3d5fe7b5bca9a6beb3297d4b15b6a177d69dc1ad6117496558a5f51ee15b9edf2e40ee366b891c0bdebf65a1609218dce70d9e7)
(br 125
(pk 5 18 0x3a27669ed45febf73c1e7380c2a87049c8956e476d)
(pk 9 44 0x2d9dcd7d5ba3eac502278ed4a338cd767b17d0541d379ad3d6075b8fd336a99265516b2c8e17157bc35e301d14eb0d67590cf61a00e5b7d6ff35ed2ab6d9a1738d1d4e42835106b932c958af921d19b42a063916896c96a5d54a1c334eb3a1c841ed5d63f323ed1c4f58c84cc779bea2648f6223d6beb59032b4e80712b366a3c95fe11d64941f0e2dd1875b58da4a5d2b44ff2568a80d72e162acd46f9079adf5a2cab8813a8c94b5037d6b27b038541a8e0f050ef2547bf0170737dc6cb1dab41e71a4b91c83d6ce875fc9f6e2ff1680c860d518d86b067c63eefe6a17239d6ab89e19829124a12a0d57668d4761a39a71ad6c7d8d80a3d59710a9f65b6dfcbfc720d8eb35a38ba0f7fb7813d4e1dc8506b1175368f465187da8b26b71afeb53ac022e83d3627a5ea7129911da6749b0ef8c026f24caa1735b2f145887b4ea5b0a83198ba429b79be4332880ed20c679a23991f46bdb368ba4f3796c3adfe2ea5a31c82b5da60fc7590b75061dc5d4db5c4a8f6a3b07b1476a4866e590bb6d24767b2db8be41ab3a3c1e3937d960f54a24865b1bbfce8cdbb9e0942da4e7))))))))))))))
(br 116
(br 170
(pk 8 38 0x51abca6158dd5a82f79cd7a225b273430fffc0ea56983f9cc0f90aa5939df9047e060c5b39f89e82b157bdc957ea590a4b3ac7b8fceb73939c2c1b67a0dc51e6f1ae549f86caf6f2d9beb54af7156ace67aa7fc4a2bd44ddc5ac860ac0c8f42a772a4af1b59c86fb1646fdc568190a6f47a24577fabc3f5bcfe6c037d886cf7b92c3c33b13339456d4b2cc671ac10cdee3215a08486f67e985883a20554a251e9ddc61739c45a4e5ef2a39129d7398548f1f05d95673b36785513c656457b7a558a0f13dd9764b018ce539cc9cd0a51e4ea3899e039cd1ea58586da64e79618c44fd329398482737101a0dc8959e954ca973f5ab8d5ecb4735af4fb02d3c0d59e2a4679dde451d49)
(br 135
(br 117
(br 163
(pk 8 23 0x1f7ef850163521e4e9bea59a6b6bd5fa52fd6178c6d9d320f41f47bbc3fd57b9f665e934d988e07ea9758f45348961b5eca99645bf820df451a8656e9587d7e1b7bb4b8cdb0f8292412f577b6455bdf4bf0ea24cbd25fefc8b1d6edeed975d51b704d48992f53552ef70d91d662da1f5946ae145bdd6675a44b376f4fb2b9088427e95989c337b995741bfd0e80864e547453defd9e4b8899b3a4b9952c43bdf3)
(pk 9 30 0x2dd0884caa7f6c5f52cebcf3f1c59f4bd4a9db409666697492f552bb4b8d45aaf490865fa93f52d2e3312de78aebd2becc57cf2e1628734abeb2cf49d10b3c67f7867dc87d7b242eeaf210e65560790acd35f599e7ee97d95afaf1d1cbd6f8effc9e5a68a0cb8ff57611ccf6c897ec190764839b4b88e8a77c938f688f6e69d3113535e69678ec2f2263cbd6fa56096637f6c84b36e9919e02350ca2a4886bd2ac74d8ec978bc9c549c7b697ca333d158522d0905a664db5995c8fff06f1cdb5d99e7a5ed785ffa1e96a5de6354ddf8323774ecd2f22ea585fd2dfcc33edd08d4a9127a68a974da48ec2f4a869f26d907cf22e49370588f5e077bbfedf36cf43d7ff99fe57225e7e14cac417bfc424997a3d48752fe141f10c548dcfb628ee6d7a23fbffa3c4e6fb54d432ccc1451468a6b4bea92112c6a7dbfefcdb229ba774dfc375944ed377a2da4b36bb4de7fa92245f2a96da7fde692dab2277d8632cdbe454a99e1e208398af3a6e27ab436b28c98b161d2b95b7bfe456a86fa51c37b2178357ed3a5))
(br 129
(pk 6 26 0x7ddfd254669b7f2274fb09856ef47acea362b2c1ddb8293aa7fc3e57dd43a7a54a1875adc26fa943af38553619f7)
(br 125
(pk 8 32 0x1455f766f94daeab9acde25b4ca3ca275ec179e61844543f92ff59bccfac1e27ab5c2726dd799e1b37de79b636fccdbaf07efad733df2aedd90a16998ce44318aead2f4d4d7f3d6672c90d6e55950599e452a3356be41e767f889beedb9176449641b78cf1faf46feb8d806986c2926338b6edcbb682dee67b69be259bdf2451aacd5a1b87e89d16573aa430ec5ae137db57aa2f30e59b515890d05b49f6ce6fe22c4608ecded35eb9483c720eab0ab1bcd7fbf)
(br 187
(pk 7 36 0xa93777a5d96fd79e825fc97976e8b476137eb4c8554ac8d4cb1612bdbe5fd6dde6f458ed5147463ca25705686510d33d14a9b191637db3f5b60a45a122c7d5fc5180fd784c65044b6e86f63452f9fbc77a1a65ddfadab287d73bd1f5c6ef3ec8a2599e970041485668ff7bf1347e923a0f)
(br 81
(pk 5 23 0xad159df99edb1a999072e2b8347a51bfa09449aff1fa2d240a6aa89d1543d8e43)
(br 109
(pk 9 29 0x1ba191051775b6c5f7fbf5a6a9af3f4dc05534371508bfacf3d842bfceeaf9b0775e4d1142b458f6ecdf7f845deefad6f3c6b3506e45b86335bbfdbc35de85f3ccf3db3b0544402dd2f7f52f914b5667d84535ddb262ec892ebc37176af25f6739df46f97c42a3356ebcfbd5986e8a2588adb33c84ed0664b863d718b5ad760f5acdce710b7807c35e7896133ed66ff4122d7a77a90d80afea08f45ab26fa61108d78768a7dacefe5c30dd62ff1690d7b6cd63d01f4efde12c25b7b4a2d7a7d844555d591ceda0c8b3d7f9ae5c54d790697d85575e776422d5fda67212e5c1a7ec5af4ef45bfce7353ec7b96167bdaf5fd8557467418b4b99ab4c840b4d77a458b0acfb09adddeaeae6d33379bcf2e1a6d3bbbd5d7f8f5bcbd97326198d9164b1a60cbe0b748f4265b3eddeff115c9cf96b3f7097cbaf26d1)
(pk 9 33 0x6f7b2953606ea5ec32e52e6f93654d7dfc0a742ce1ea55ea576d2f044bd4a0d8c3a4b26c41533d88953ff5e7f8143d6e02bee48f97273b2c0fff02b4896d3b29523fd0ab5651a9d4b953e7aea259ced26e2f43f27b9495b8dc54495fd0f8f4ea8d751a8e525ca3d7bde83a457faf06b7bc25e82ae5ce1dee71618215c747af50cabdbe3ddcffe085b75f527a90664df2a4eb8c5fef70ab18cd2e15370dce3a9b30552fa42bce7dbdf4f7b34a8779416bd8a9b7a563617f4df4dea37fb5c842262aa4effa8c2ee263337813db153715dde41f7d82a3a22e43373867ee2f25f4589f8d456ad0887a9d37e3ea37fbdce7b3af4595ea6337c10336d9bafe33bbebd66d27dbdf2c3b85698b52e08bfceb8c5ad32bee1c90c8cdbab9926fa8d73719bfc221a9ed9dbaadaf458e9a7244dc7dfe372d1ce832e49a326c6c2bcfd854939f7d0da2c732e35bf97fd22c4cd36e30e6af1e8dd85f7bda2d6028b9bc337d4627d7a4efa4197558485255f2c32c77b20f7aeab72a4dc3b65694547)))))))
(br 131
(br 129
(pk 7 35 0x23a92d9bee56fa7aaba32dad358c7ea6e229c1bf8ce61a94575b8cd762fef7ae4ab3c8581671f308d14d72a48ed43d16dc6166b15c8a927b151571eea51ed7bfaec67b61f77f1988b6bba2245f56fc57f85912d6e1217730af466fb7446119153cf61253d1c1ec0bfba3d5dbe43bbbe4bcf1a8cf451edc61f21f618ae58ac63d7daff52156d9be092d)
(br 121
(br 130
(pk 8 26 0x2cf94252f672c412336757758c0f2ec524a2f8c0953138671ccf2ce199306595aa2c1bbb96720cccab92cc9787f2c3bba9062bbd7b959879060959b5a6c12b25a247bde2781cbaed53babbb151e4b825652ab4a7703a3f8cb28ee2baa5f519b8199efcbb1c1e9946eb501f1cf7d78d4093d52812499721d92ceee596b12e59ebfbe0c0ce7ed261b5d6cc6953db7758d2947935b0aae89d4afad988e83ba91966162bc92131f7c194c562392e13b64a80fbcc2b1bb490b7f)
(br 157
(pk 8 29 0x1de14c1c7a7512cb37d2f099bc6f620356a8d7f35215c43d378ec066fbea8f51ab426bf8ccd854c242a19709861b37c2a1d6ee6180f8b8de6ad920a8250c1f89f384c670c649abaa5c254f9e06954490ff1186f519024e8ae04e90aa0fcb86a2b00792cf4bb8a5ebfad5634a90df61a9bc26ad518fd163d490adac091d1e9bed20b8f455067d8ae15b242abb1e8fc67e50695536b50bb3cd2b53520d1e3e106477198613519a8f6c56a030acde6b568a7c486f34bd2892cfb3)
(br 136
(pk 5 12 0x91d13d76c707b973b63d599ac123a15af1385c8e97)
(br 175
(br 102
(pk 8 22 0x3d6999116c2fa9863b52da8b5db29a94b1d65a6f3d7394e54c9b9257a4ee9aecf0e76da6dd4be2794d270a376d5e7632bd37666bca8bbaf1734ccfe3394f6895d4d64ac4e951dbcdb6c5f6eefa88a6944f0bb610924924cb8abdbad7049edc68352cb889355783b3edcc90092e1230d7317599850499315c59e0f2d7b3dd088fc4b5785cfb0f374aebdb1d2957aec0a43b80474d58be495bc9e5906cf2d)
(br 107
(pk 6 17 0xe4c9ab2c0e0c9f9e80efb112e6bc73631f61e9ac1f2bdbc197218d4b695184dc66fdf497c96019bc654613038b54b69718f88c1204a5cde45bab3)
(pk 9 28 0x1beed889efe5a59ca125a44b3d7ec8b37a968951c3e2f2049af5ee34ab4d06bf9919f366b093ba8cc81da6f3d8aba84eaee4ddd7ee3e0995fc45a6b232fd833570384dc69627878120d778475872caf16bee49b7328a5edda811a7747c2b323b03b8c5a035aabbaeb4b41f4ca2b9f6d26a779de46d24b01695e1294ac9df13ec46325680d9e8900e564b6d7f79300dac2f21a9945769b319651b94494b392211dd08dae4afe7dad5329e8f60f48c4d12e244f194c092d38c3e718f4883c1689b1516e2cf3ec54cb1dee4931f3b05b67e30ecbca6d329beb58fb3d5923e64e37f4a834b167ac67e2ea19cac9136e392ef01b4bead854a71d884b1c04a0c9344c91fd780d01e9e58e4125a03cb6cc39927b41a94a63537b487b2d8b58c4b598f4570185564652a76bf86ad3b597ce34ab7457a966ee12b3247e25b2cfb32a56932c0cf3e650c8a81f752ff36078330958a94c90736259f6d2048aac72f8569e9edc4061516c91fc7c3239e2a329aaee9783d36a53d813ba39031e812462bb49f6fac7ecb4caef6b9708c07f2fb916be5e625a242b59c90189e0735b4ae6b5c2a2c93ba2bb6d32854f30917)))
(pk 8 32 0x923d08637aca644296c923b771e8fc5614ca19f3c3d3716737493572494bf08e34ab4ad58e077b713d45ad31ed1c578f8e4d63d4906b4a547286e1031f6951915c5a8b25c372c534643283e323b841a9487ef347a5da6b39959611b5cd82304666490b5e6f03b480c6e729dd8ac2b7700b57e98492ef316896d2f3c2a353ce6559a55166b0e50c8c122e034fc0cd5d3aa5d2a619bc0b07b92cf2900bf3c06b94aa537ce37d7d5d55d5887dc1cd9ed1ead7089659c88e788243ec5c12ae87b6737c8ce3966148e7e27c912a122a1fd8c2d37a56ce5f)))))
(br 113
(br 157
(pk 9 32 0xdc83ef214fb5fcf3e3d4b0eb6f0d5ada64ee353cc6bde15b7d35b0abfc58830cf4e2d7f6faf3d2922fcc86072146e6b41713cc5697f738953c5c6a95885c6fd6a3fdcaab32e728f583e0e7138cb94d641abf85d0f2c2beb431da52953bfcc29f107843e22631a85d1ef3da12e966152a2621f3726a5b2ca9b87c487ced66258355aaba551e130bc7c1f605fbb612989655395beb2bf9c63e954a608abc1b4ca643f855fdaeb21347ce3b5751da38b11e1a1a8be19fcaa52b2fdebaafe473f002fbdbe7ddcc77ed36bed2a21fef713f699b6e76e19617975ba1e5e4c2671da07f76b369d7246b86beea6a3ed9eb4794a48535a0c57529f6d3b519e477194c2b4a8edb57f1fa0d2f633bd7356b4d052a3b5294d753784d7f47cd6a9043ef926f415fd5dc0ead35aea6df74a9c6a4aa3b5a91ce36794973adc237690916e52cdf61b946d87cee0c97b237d2e3bb51efca12056dfbf815e95952a14f75a8987ebbb9867bdc1737e5ce50924c773ef5fd75924b9d609a2d7f2b843929dc75bdc5709c13bcfae4ab40ed3a6496b45)
(pk 9 34 0x374453b83f646374158c5712c8b8523f0f3fac27ee0c6e55a0b5cf7aae45af5997567a0ad483370d6cb45bf896ad3bdf64b9ac8c73c488453bb194b3dc937ef8ed92fb7d35864c5835a284c644ae5fb7bf9f520c6f7b39c567778ff8471cb6f85c3c179cc6a0936d04deb101f16235208cb87d1701ee5bfeea0d5d253768152d4a43fa60c6660b8057372a9952f60bd933db51402cb354c584c54a29f88ae6e5f3374ddd650f8c623de19e8a07ba9ee15467670fe30cd2908d78ae298b9d8171dc582fdefb0661e8b5882efb43e6a03b2d66460bce62284e910f893bb674f26b691790687ec6a1d9075d2413de779b9e6dea5917571162561a6b1bb4f17ba572c5d78b2cde6b38c58353ca54881585387d5ebf697e20ef02116f32eea6eed618b2962667c924fb9f6b1b48d7e29c34a85d633267d94f6caee58befcf1f66ae4a5a548c234592c1fd9f84118fc8a5f35b856ad313dc608c8be6bd674535c5a976d95d39d49be83b70296e44c6fac7f5254e58ed670fdaca97d8e61f3d4868225c92563e377b96fde3579e174e67a1155e7b6b9b665c947f885c22e9b3dfc5fdbfb445223dcda956e3b1a8252abb473bc77c9175fceb))
(br 105
(pk 8 29 0x349b52ab189caab530c675dbdcc9ec1dc3d1e34b5d925e6c9ac70acde7d8542690f89b66493d37262b08443db31506c4d1eb7deed2354ca37bf893324bcaabadf51edb13ad48e5a9e817d252f4795a94c33977d42443f2fe798e9525967a4afe10c9a9342a67b5da62d3eedc32cb451d0719115090c9342275c2f70674ed4dd4988b2e618ae16caf22775ca56795e729724d4c0548d7b31bdcb4221578667b585e796c2b099bbb7bbdb6827226f12bb844df6bb844e35ddc85e6e6123cf892611da1aab08112d72a62cc260bdc4b369e84b3c9d9f84224d0662d2dbcf898798cd6167c913b89a65f5256bbe375aacac522d4bdaf2a39117dd48321339865dfde190c322aa5a3c1573a482267d876734d99e3d4917)
(br 157
(br 127
(pk 3 5 0x59f4d675183c1d7f)
(br 97
(pk 9 33 0x1e13f4c66042e980b479d0789c26cf06b775b8cc33c86b2c7df66f9eabfa5cd6199ac9eb6c2948835b8cecf658163233c3505afdafe65a8c0ff3e5fdc37d9ee5ef92419d8ae077974ec63dedfcdb56a064aef2ade4b61256a9595896c19c9da6d15893a6f3ecc4499f3f73e5535dd35958c1f392e8ea574d0393719402d19402f17d29027678545dd854bebac78cd7476c2f36d3a3b0eeee00be500be42af3297b0b6a5f5186309a08566b1da526fda927ea37dcaddd5a6b21a3d2f2568fbbd2f8540c6748cb3b8ec3b620ee15d20ac98d4c6f21598d2916c773d52fa3c86ad35a3eb2acd04266fbea1595cb70166e23f673987bc997bf848574a3b14be1eb4a42beec77c8ce5309ace5bd983d664bbc76a5b4ac6b572b0c13bac74de6b510d4d3984a0d2e742bc1f519662645c147bdcdf30c6e159f74a779399d1b9f849add020925fa54a4cf6d10e4c6b50864f83478f9b70df93b40b22fbfdd664d)
(pk 8 27 0x3bc1215897a5f2cb79b6a5d6a2de9afe9b77aecdf1b86e77bde260a2834353d15c54f79ee123b1f90c9a778d864678356522863d21ab0d398ae34d55ae12194286e43e371258a0fb8cfb33a1a68530ce83a361a3d3d507d4b5d41b82a306fc3ebbfee0d7786f84cbaa54b3d56c09451f9cbc3247b889f72b8f73375224631551826269b9ee048dd6daea59bc8515c1a074eeb31e97392fad12e56f826926f529158644845f76fa2d3bf79246cb1039d23e7e0aa7701d3ba3a3d045b6f82ba35da0c15bf834c3458ff48b7099cdacd2b1924923d4633d568d4570a8dfb11f8e95b4ad2d6f3cb63719fdefb)))
(pk 7 36 0x1a43b975a8d49ae103b1d242699065696384d136fa63dd618dc7c42683a3c330fb84cf4d8dd6683ee0c93433ee87ccfe504dd244571e896c5379f61547c8a72496da0b15c21076c05ac6b14f2d26e4dca651b9738b2653f15c4fe272934922e08b99b38d99a4442ae31f8dd8a27aca2975a1f4789c4f4dbd87ef71b9163e113dbf813398e264e8eb47))))))
(br 130
(pk 0 0 0x0)
(br 129
(pk 0 0 0x0)
(br 90
(pk 0 0 0x0)
(br 114
(pk 0 0 0x0)
(br 96
(pk 0 0 0x0)
(br 164
(pk 0 0 0x0)
(br 186
(pk 7 39 0x3ff30ef0af3c6a4ad8e6594eedfe1eb576730b95f644e4efc0f5ce6e75172b332d06091558d2a1b79c4a0113d82659d5dce602673c7359398a80baa1b79c95b195e061e79cc95baa3ee3236bcfc61ae839cc1235359bebf4a86de765acc5dc2a336e8c8144b4f5e88d6ea9215fd16975aa3e47)
(br 136
(br 182
(pk 3 5 0x10baf53dee236f21)
(br 174
(pk 6 35 0xaf30ee1a7756aae995f227bfca607018066e7db484f6b71f9909a8f3fb89412f9805bb8ae7b35d48f3d13cec62223288d8f4299ab6abce702888eeddfa470bb0a95)
(br 178
(pk 8 29 0x8c664dd3d5713df255156bd467d9766e1b8a8ce11916d08dc6dc1e1c63e338891d123ee735ea4fab485613459ce8e0ad689b1bc7fc5f179e8e5504834b622279175eada79466aa96d510388c6ee42237d7df822dca3abdaeb232e28fa796d6e1d2313c2967563814be446e38d1c641f6657df91f73b6a99168638f89d8657eff5b89e171ba3cfb4be823b2188c0c55256328157b8c7d6ba3d4697c2603f71a69e6f718ed6e97c6e827d90c46f71b)
(br 210
(pk 6 22 0x11f416786d5a27aceb3ceb2b17e87ac38ea6162537ddd0cceb65bccf3bf4e848fc3d3e83c6712c2a8b30d7653)
(pk 9 35 0x53ca91535ee2aebf57ce1d71a7eb87796c512d46cc5bebeac7c44e47597e57d3cd435232dc06237390b1a8eaaeb28f1137a09ce720f5ba888c1405857dda163bb16ab1c6f1d117b82aba3e8cf1dfe80a058d7af05f4156ac89df2d5a21d2584f6e2379c1d7b49467e14128ff1bd9ab5e60d7ba8bc34bfae47d4d044b1f825b33d06e25d712c7a5b7bb55077d1ef0b0b0780b11bcf391d636174a8f3a39f5015bc445dd9653c641e277c89e3ba93df8d446f0299fb479dce7b92a54758325b21b3db40e6b3913caaad1d8cfb35111369d64720fd191fa7b89e73dcf38f391b79ee6d67adcb77156acd45b63e1953dab527b9291f95369d6cb3a66119e735ac80c321713c3d2eefa88a8c7dee950f5668eda738f392966fb617f4232cd527d80c4bb546130eb49c9aac9ce3afcc3ebb37d8eb1b0f39e8acc5589d1921ebadd5a15a254617691bafcb61371018769e738773ed1e417d1f00c75d48fbfd0da548f5e6d05f7d4dbee279e70ac3d611db9f485c1092bc0304a75a399e230e6a69e6ee7199c7c827d3467abaaf1dc0bf6e0eb3b26329fae1257c598653798cebb12d85dd)))))
(pk 0 0 0x0))))))))))))
(br 166
(br 130
(pk 0 0 0x0)
(br 114
(br 162
(pk 0 0 0x0)
(br 197
(pk 0 0 0x0)
(br 113
(pk 0 0 0x0)
(br 85
(pk 0 0 0x0)
(br 157
(pk 0 0 0x0)
(br 127
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 129
(pk 5 18 0x65a61cc8eb7bd65eba935bbdaae511a3e056939c4e0fdd)
(br 105
(pk 0 0 0x0)
(br 135
(br 125
(pk 6 20 0x51027bb5fdaf45de3daa89e4356845c9d59b5512b37991512bc34f537d125ea181ce172ef2f496a720822aa757a69a73965793cbd67df80f5fc6733d9a445a89b1b4c0f8f)
(br 117
(pk 8 25 0x11c4711c146a45f2af4959989db74afcbf0d0eb6d5d4e5367b1c33d1edc11ccb3cae59c338fe8d548f1def11c875e7123d4aec1e6d5e90d6ee303b14c563a3e8e6fb2cbd41997777e353bce873a3c788e6f045fb3c965b95dbd1c62c7e27679c4346e23fc51c94e922eac47ef1bef781f22c8f47c50ce1fa66e873c78bbabc02644ebd20dbbcce2b64286596473aba905bed223a3c14a90fd5)
(br 177
(pk 4 7 0x33f1354eee9ecb6dac7)
(br 187
(pk 8 25 0x2f47be2e6008efee49ac6f4bd370b4cadccb45e99c4d36d3df5b92602ee6b377add10668b5c7d03a3d62bf6c76789e5334e0c3b632dcfa15b7d13dae0ea3a1f717d65b45ab1dea545700b1ca77f07777214c3e112ed0675b56ec700966f44f29b56a417b732f7dfcc935b9770745045bd1d32dcae7be692b19b44ca527d68b5d838b78eb194ccf7b03eaefbc7a9b9de0238ea44bdf7ab8dddefcca9b722ece89572eee62794cae3d774a265aab35f7e55)
(pk 9 29 0x2f5ea0119f6758cccf7b3375a4a78fac5cab315f772caaf370a7cb47d8edd4adcab1b86f775798fabad5735c04b133b94846eb3b1c5d78f3575a965dce3ae8eb94b157bd8660ca8158aae15abbf519c01f36e9de0099d8e86ec075bbdab23dc18159e6c7e138e6bc333211df75e338d74ef499ecfaebb6acd487be2bd6b9beb30acbd5d68c6ef73776aeb592d2f41eb5d4bbc7f741d38de228bd335d529519eff7e08e67c54e6f79854b99b8562582daf14f7e2644bfd22af7f965dfb385792133e2bbeb2df2ff4cd708e1d41a2d79a2ccecc7e0677a456ce274e3deda6689446facff7663416537d5bbabd8a63ee9ec1372738dcba3d95272dd3a2d53ea8a2a9145a77a5e85f7795f5257927944935999ed313c2b7781f0dee640d8ca651833bce97a53e7c72880929b1fb9980229c0502e35cccca6ac6c75977b7ca205f1f49313cf673bb7fbf176dc38c19e3ae1afe5d53f147d6e9dd1c837e79d8cb931696df55d82fe8adccf370ad1666d511ec60527aa1f028ae0d41cb218e9563ccb6a88346e2e5bf07)))))
(pk 0 0 0x0)))))))))))
(br 162
(pk 8 34 0x51046f6ac6b2739bc4552473ddb486d237396b966fb4791be918ef2fcde76d1bdf99308cf381c93a787ac848fd39bc236619d48cb79d1c0bfbaa9d29ef73ceb32ee01c8cb6431e722550ea39cb7d1d8fa42db0e08e3ebf79889bddf04711dd39e759b9c7bc7c6c58cf5e64bf1fab679f5af1e7250874747c021991dec472ee43aff770f75ca7b9c7d2aa6c76cf952c4f3e9b0b398ba3ad7f298542f)
(br 160
(pk 8 38 0x288f35bdf85f5202ca64ea465271919ce52f2a9d3790d856991c30adaf337ce71fd14bdbac7192da3ed521bdc2faf1f2f3aa9058dedaac57fb8eace1c365953a5654e33a960acf4de8f9a8dd4744e47ee29786af385e23ee1db47289efb54f3eede8f7af549ce39f88dc37e79ba003ba64fbaf1385eb769bcc94dd1e6f385eaeb68ce251e7824e736306c08d7a3cabb524ea33d161486ab3ce3cb6553cea3690bda6471e728d7fb9056ee72bcfc8f7ba8cd66f66389c7dd5e1d37418e3ef041bfa865ce709284afb53a3adc4e33b4c97ed5e97a2f2d976f597acbd6f6231db8d6e1753c2f423ad0b0780d3615)
(br 138
(br 157
(pk 9 35 0x45c3c7b3cdf197fb15ca89139bd5a3a1ddaa58fcff3690fae0f1f5ca33eea5aae8639e54d620ffb8ead91ca5f7875de5d16ce73bfdc0c10df7eeaf44b88fb6fb1c74d647251788f05ee75db4daee2f72d8bbb959a47615c6f90b89e6781e95fa8acb546e827b2b40382569b86ee70875bde1cf5b2f95baa1ade9cb5e57928f67457974ad3f5f894fb1e9aa75ae3f6af2171ef2c38cf75b2af91d09e1e8123ae69b0bac8dc4aaf87c1f41f05643eeb8ba13c7ac1f6edc7de1ae392e9af615b544a9f5c6b3a05caa61f43d6fb1edc66794c4faf203b69d1666f6126f2fdc35e383db085cf627a7706ace57e6a5596d57c8e60026ea65533d62f923b6ab4537394d13d8ee32fcce13c3c823aaf27bd720f865fde95e4a1ccecbd5dbbd7e25a20fa1e368193c838dd9ad52fc3c8e47f190bee29a6ece0fbb6c5f2079dabd4526358d60f385eab23b6af7ab46baf378fc2b1eaba254585dbda30f676d501683c873517c80c1e59f7d317a429afdc6f531f5963512a2ce7018e36f24d672146e1dc6b7e5b0ac7bd9b55650ad16ee4de1873218067afb518e73fa73ad4f)
(br 127
(pk 9 28 0x10526d73ec74f735c0ec43b05893d52efe6882431d3eddf7ed527b613df4cd5253546e3984f3b1777eef668fe8cd7b39aa3bf90f33c5dc3b94c5314cf74156df805ed8ef93e40ce52f5ddf1893b1aba40878f7babd19cbfda5f8ee6d07e981fdf3bb937294d5e80dec5dbdfbb687736e9af5d887da8ce7683da6d525076b44a761284a3bbf0755df4d8bb8fdabae8e35ce575ace9b471b8fcdeef62a3e3ec6e76b2e565b8cd75e6b8940607bed7b4e5e8ba3b33d6766be536af24d66158f4446bef1f8d6e715b765cd76ddd75f9bd0517aa336b5b0926bb7c8fc39a6d1e2274bf3901a6c93472bc74d6f966b615faba4995f0f906ed1e4a1da70775ad523895f744a68f37ddc994d008076575b1ccf1efe48fff0dced4e1dd44efd326c6ece4da8c757312c7687d1ea2d681719664e0f19d057a2517)
(br 121
(pk 6 24 0x2f4d93a8bab105e1a554789caf12898bc133f3ec5d6aa3dc2e705f7e2a45e446a8be3e0bd1f5b05fa42ea21b591b83ce4067b)
(br 135
(pk 9 40 0xbd5bba0513fb81c1786adc6aa59ad16159f657c13790d17b5269e4c9bea7d914b31ace1cdfee540adc0ecf2c4b167a38d4ff0d3fd056f8e33cf4dd891c776bce35209d187a3a35bd250ba179105eb63f094cf2da3e3e19e33058535aa5ba6b96fee743bc4b65b8384a0220aed4ee129b3cd42de3cc868823acd2d938041a329502c084b8ea33784bbd110befc22cef1695df5949359a0b4d4e3537856c51e8fcfb2d81cd6b3ab506af0be88f71919d047d2db4d464e8921298f48eafef041e34490d1e0d5e806fd5215b1d5ab24aa2226b299bdde3f1b05e0bef59af94aaca3ef3c6a8b0d9642f255bea9aabf738b3afd4e9532e539d52ef116ab89b9eeaf3dcea3e370d9cebf7228ef5fefaa9d762eb4d45c750acde12bec2304e537017552acd2a84ae734cfb16aed2acd2a9bc36571ce8f51aa44545b0beab738cba6bb9341e4ded316a9a8b778788ea2af7b)
(pk 9 32 0x77af4bd1dff074f494f75f4231257db8da44cb54d67b88c39be19232bd0d5a711f64a3dd36ad58b5c4b52c6a277a52fbd16e715ae7778ba8f6a8e90c9c871757a5716c9b6d22409465bdaa5b9cef6d1d17573f70b8763b8e3f3dc2275523f08b9d463b0bde8b7252d90fef1ecf2f41358c95adc85c6a713c430cb6d7ee8aec7f719f4b698ed1e174a829ee5b33c4a063bc065d1d379f68721854aec4cd6432d92b71b5774fb2511065b5525b4780f74450ffe77b9c81951f89d17a45ebf513da09c86c13c73815c6c737c8ed26b1962f3d41af1f7dc7e0be2d1e9780d52b27b390bb88940f41cf7e23b361b697fa24b63521ac55a3ddaed39b82b33ec2e028bc0607a51bd21a08df03df8971e5fd4ac44f199b728eabc942385f367e6f14436818721ea5c75bf2fe0aae1a992776f81d0d03df86ffcb1f902f7e867fd79364b10c26e2fa93ab9c2b81c8e73bfdf2e4b662a96193a53714783ea7551065098ca0c385f49281441f2cf857d55d1e92967ac8682579d6d2fd1c1ad24cb0e438ba1f569bdf63f7b80a2f8b6784717910471ef7018062f66abab31694d172a1ce2f270eeac7c8f37)))))
(br 136
(br 129
(pk 7 16 0x8e0ab188d2aff5390da6a798569bc379eb1936da33814f5e66d08cdffa54de25b2c354a9184baff736c110305d1da7a61ddf56b8cc670691ec6cde788cef259bc3510c0c543d0aefae7)
(br 186
(pk 6 28 0x3979cdf5eceaa86702dde6b1c9fa96b2f386c8488f3b9cc9d7beaab11a9d6337aa466250bb6b351f)
(br 168
(pk 5 17 0x136238f86c7a0353de7b49cb0af739d52836db121)
(br 125
(pk 7 27 0x67f9bd99ef33b19f571c8eccea25f8780ff3f73cc7ac94abd1c33876cf02c19fce0c72679edce41bccf664dc657d5afe7a9c47e338c3b23b3d4e64de7db8339d1da3dc64b16282d4ec867bccef1c4a1d9e63373d6c719cd4679e91d07941b8c8c3a5305155e77ce419ef0a33d66c617)
(br 117
(pk 4 8 0xe2b22bac6b11d1ebfc0358ed)
(br 210
(pk 7 26 0x14e1a823338ce3e7b1d9a91d5d2a8fa03e59e9cc8f3fcfbc33d595a84ab1505788063788aa485b0ac43f13a7a08ceab77aff34858274f19d65417780d9bee45a3ee70f7cc91d64f67a42e8c459ec5701f1f8f44b54bcf7d876783b339bc07ce743eaebeae566b8bdc7a834a8287e3620def0b1154ed)
(br 123
(pk 9 28 0x3608766351bbf53c6e5b6a95e01a0e698a367e0db69e94ed76f693cc7d155bc3fcd09db8fb1f79a83538cef3028771f7dc6f018f5aea2ff0a7e66f5d682a7712daba377b233cfab0f75eaeb887ad5af70976556a76d6b9d2dcf3cdbe72c43ecec379a233d8160ec07d5d21734dbe6833dbea3e9bf0a47913c02c7575c2bbe016a4c9f6e266279b09db1fccf302c57db8d8667b19719405b03c955cbc679fd564333ea543d6be71f6551da10ef0a0ded04673ca391b1f52a3b0d4f723548cabc80ce4b99f41b27b8f996664cfb03e5f88e961673ac57b919647a3627a547ac3a3272dae34a9544f0d873421da17850e8dcad233274f55a98719199a2d5ee2b313c423612cedb43b53446f1eeaa0365a3c7d5187729f9837c1f30ee36ab1db88f69ca79970b23295485b7a8aac4b1180bd70ed4e2e03206b7379db8a881cfb615a4278d9f9ce57df81b7be033da889e32a58ee08a68caad2fd4466d2235514617ee1570b561d8ce231738aae9e5b8cabdef539acf)
(pk 8 23 0x3ddbc339dc6b1271e29127ae4ea4640d49e6af7bace521ab93148de9d43d625abf1c016b99c2abdb5c0b08edcb20154d10d4df7de9cf3be7152a7850f6a61a99add1c2e54817dbc95534b0adc643b058564b0998b3230e2ce587bc234729c5c47724ae14cb59b5c7d78697d650acce074774735ea4de3347bbe2d08430e365f8ebbd523f4a55d1f43d6be712c7a02daf566ba1d4ecb19c4b7090a73889c56dee6585eccb31b07e36172d90aef398f1ca98a6f315eacb3bfcd))))))))
(br 135
(br 122
(pk 8 30 0xe50df1bcd2a6798ffe8f40abc7280595fbae57cb2d73a26eb7744a45f72d89ca7b324af6d9f39061d4f741fd4c7127b6cd3d87754afda0c743308fb98ee733ccf9cdcc895895dd58f7607302cddc7252573ece7ff08b35aee363e767ce0ea97a52833ed7ed525132d666beae3548671f9789fecb4a85df9439b6ca69ecdba5a9883409174b5dee80b15c39a5267814691d33016f7718afca95015baa64a8e208d9384199ed91f8e22f3378e71b13abd7aa281b70d6cb31d5d51658dcc894dbdd4740d38cb094cf12eb816684bfec779add443c0dfb96ecf3380a45d483f69c6b61bcee25a0d027b6bbe5e6cb5386db425df4d19cb68f20f1aec1ebaf74c7a2ba9b6e4a36f12b22b2ad071ca6719fb5ba072e4c1e1cd52727b51d338b4d76273ecd3d22f)
(br 110
(pk 8 35 0xf39b68e03ce96d64f55d95e8e8f84f7e11b72be24e77b2bce2f74b11f847b2bde79784bde71ed1ce8cec28f77657d2d4d2dc1f52239edbc73a638abd468e3907834265b7119d503edde6270bc6d9d79ef4af11e7d9981c1ee44e6e0df78deb5d6613c7d3cbeb37b155751c5aacfb1f96ce46753b495e5d63559639bd2f80dbaaeb597184c6c74245d9c2b31f34e34632d72f6baa7bf2f74833bfb323edf222f5adce37d59d7b1f3a9c5ab8697c83b2b296cf4de42a31acde665ec08fd9aab227d8d6df3937033375ea9d56d2726feda8d1fad037df78fb8a593838476b198f3cc874c1e1784eb9bcf4479c1e8620d632f563713329954e3a77ebaab567559ca3ef70ebcecf)
(br 102
(br 192
(pk 9 30 0x37441bc779cfb1921359bdaa17a240a0d92716f35d6c7579074c7b64312ccf3ecbb58ec52f9e75d028db57bceb1aa845c9bca279f34bb57ee8aa82a26e8dd98367b437e0bd7683712ae91043d8e32a28e00eb5f457ec8a58be535bae21ef87563b886d63df44f299edaa337e470bea41524688a245b09a6bfcf627b549efca69ca5e67b2ca6471956c7c19f17be8cf65837c5839312e8a3cdf9c46d65219bed689569476e9af35bb2dac1e179c64a72d167fedbce37b1cbf678e316430d0bc07d9b07cbf04f8b90f7b6b70e69dc86a9016f26cd6288814737faa0db55f57fadc07c8bbf3cfba5bbd1a59ec747c4e55028abfe2588e399632f3bcb3b7bf375af765ba10f7b707efa45a101f7cde802edd0632eff322cfaeed488983aa2399f9a4a658df417c5b4467574aa4989e53bf5d68f568e3473219b189356e688323e6070651f541e69195f86d524af737)
(br 167
(pk 8 35 0x3ce2fde7350bd562597ac479f1d126fbbdbb92b24cd6e302316cbbf5c30751fbdd8f45b43bde701f21af6fdee3f63b692bf3595696c4a6fde7bdf89171f1e7d522eac6ea918ef3879f6052a496ecb99e72aee9bd660e6b33d8c8447bdddcd22faac058c85edd598976d1c1e7979733cf46ed65b4f62712aa40581467341e66b8bbf668dcfb4a8fd8ead2db31b6e883daa5103e32b70bc4a84474bc1ee323eb264473519cbf6ab91bbbcdef72a488f38c9397e79d2b0db32e407c86274102c473cf9a078281e84dd006a5028f8ce6f5e96644846e952f78c03e8e02cbd7b9911d52fba211d09e77bd71b64e3cc3297a79cd51744589a993694c79f6dc8644f4c6433ec49977444e27a04852ee0f3ba3ce4b1bbcf0295a17d4aacbd252a952ddb32d)
(pk 8 24 0xe5a2b9832bce17b55a5633951d5237ed1c88de8360e1d1708f3f2bda0977ba39950f3b93dbccc8f679d556471dd052cc07eeb6c44c5b94df07afcb46bb17d120be1dccde835bd63a9a5faf41e9593b94d7edb9788fde6baf5e6c76d96cce4191c1e33042cf5d650697e2de62d5e90b350f83b9ad482dddd51c72fbbb125065a467a3bfdee4a6e3ce32830db1d6e3cef65d86c65642f97906a45ae277addca339e7a254eeac65bbdd445ce8b1c39b7733d63192abd86ac73de52f38faddac63225b23ceb3babd13c29b45ba428781e67f30160b4f3debcf558ddee4e4de724cb607b77f35963895b4baf76ec79ec628968fc958958ef31b1ee98c8651f92a8f3db85b6628dd99d076ca2a90794c324b9a12a127)))
(br 155
(pk 7 26 0x1a81be24bdbe8635952c837aaece342a3bf3dcb7437a4a21a2012cd6ea31f28e3805254700b075587127256ff257786db40eab3947c458ea2355b9fafda48fa100b74deb18960bef316a52da33a9ef47a698f599cbbcfb55993ce2ec97344737)
(br 86
(br 117
(pk 7 28 0x17ee2179adfe6fa24667aa8da5beab4b762dbb32b69641f1315df54bebb2c6b171a8d2fbd1f8b37fc65ded47ce77f9f6f99787bc4a6ef3dc965ed5cb68f36c668e23b2ecc25f7effb11b17fb66edeaef1cdbb712aaac75db8939c659eed8c3341b6bdd761e588bb83d463fd3825897fa62df321)
(pk 9 34 0x8afd2ae539c79e8a3cd6da0738151f6fdd7edbc470d139ea4dba66f1ed531f3546c23b8d7becdb3cf631f9c749443528b486a45f5835677fade8b4a0b5c4f43f7ed7b63f28adb15636a9e7067c5aa5789cd77f89eb3b651b77294564b6fc35da515bf736e99c4f38785e6fbd1c544f3fbafcb617a3e3f6937a5f3efcf17a8e2e66d1b6e3df4b6d77eb37a1b56b4a0d8a2fc8b6b0acb62ab437ee8f0383c2fa2517d8bf06f12ab6addce510bcfda62729a15590c2bb940aff6a8d457bbf6dce1e75bc1bf37b4c8f5fa13dd7efb1e743389fb486d56e479daa3347c0f40755d6d66a5ba24287c4f0bef56651d379f7e57b9c17bec79dc94d563ce87e652c03c33017733df5f4d5d5b51f4782f87baff559efa13017e8926b35bb8dca7d4cc0cef6977360790bc771efc18fc2cf5cf3d786cdf43dc683c2a3cbe4d50bd7e5bb6532bdf607966668f255575f23f3ec5b634e190a6f79aacd286d3dd))
(pk 7 25 0xdcbb13e2897fb5c440b5e0d03f551c4e79c5db5b54444e72e721b4cfb2d84235b9d55169de8f38d8e7da2f546be3e398f0dd57a46a9be057153beb71c155b49f60f2daf5c2d37990bfdde69b325))))))
(pk 0 0 0x0))))))))
(br 136
(br 162
(br 168
(pk 8 30 0x7d89f8ef92d86c3b81c773eaf0951c3e9e87a5b726f03cfb017dd1f24bf3a06f4edd138fa644f5fa9564761289d62af6c27b59daaa334955a3a810d8dc0a1ddaeb2f713cb6af019770c89ebf0ee2ef443707b0a7b1e8ea954476d675a0b883ed3be52958b1c4e476e9de75815e73740bc62329e3e049c95586da5ca4e2335cc96606e2118cc149364615264b2aec671aa6bb9a7b1e7f9336fdde3d1d859ca434a48f9acb69327cddc57e010cbd9bc7a549d77876ac27d222b2476e8edb4e757db81c7de4c7cb1d5b481c067b5f9bddef985ac8f48e7386d8eafa786e24eadfea55489ee34bea356b4a0a3e5b59864328f0b21636037c8b154b74eb4a086dc2b301adebd4e01ed7bfdf)
(br 180
(br 170
(pk 6 22 0xeb25524eb1b4bdfef3a29b1578c9371191d93ecf5bafc42aad77d7e6b0acc72dbecf70379ab44f416330b1f627397caac930acf6461d6260946ee6ef046363b55d3c72236f)
(br 155
(pk 9 38 0x1523ab743eb6b3b31b151ee3079e703b888874deba7bd9d3da57eaf0eaa952e4273b018778e54d597ee7216b7fbe01ed1d620faadc6641d00ba7a1f21bcd3e131bd76dce353cf7930b13c93c55e555fb68e75f9d80c2b8f856d488ded8e053efdb8eb5f9541e031bde70e9d83a77b42bdf4ef09aae5f2491f0ce163b63add360149a9038777e5bb9dc5966f1107becfbe033effba9e278ecaaf33907afd5e363d085fdf922bb269e7127bbde6376d01afcfb23f662e70b54fb9f7d4fad24afebce4b711ab5eec56d1d674aeaa97ec779fea7df2e6072d8dd5e5ba6c8fc2d03534f0848fdc23226eecb4df18ec3b598198e2353efca763bce7df0196ef3aa8b337fddc28971568d52fa7c8622fbe3aca779c79d540673b261942c7a929b711111bec47e6caae303b8eaf30fd8472facc6a27888dcfb5780ce57e379e8d977)
(pk 8 26 0x778eb558e3782affddf3b5e7014bb80d96232d896133ed52ab0da3e6992f71b2c48cdb3eab0f5b1c4bf24bb81bdb732ac96719b06c7be20649cb3dc4c3d322a48ce953e62787a76ad3cf0b094eb076dde6f953b7552273d9548476e37281c6ef70dcca9ff7c0f3fc457fee3b13aa80eaa5a95b555c9acf7d539c2b2c7bde77112c061355b4aa51f7df0c90ae62754a4bdcf3aba7866543ac6c359d6fbaf)))
(br 184
(pk 9 30 0x7a89d6593560b0ee3ad463b1f53c07fbe55f1077ef8b9523ad62335fa9ea217712ee79c2b00f3ac9536e21d6d685896b9a9e417f53cefbf24204e721acae35513be5e70b9c7efa9e6b1776f1d88cfac75b3406174a90bfbe217f7cabf27df25875d8d962ee3b11f790bfbe322758c1ea272e2bf39d9a23b474b379d2a2553c7a1b63b2c762327262ef0e192ab344b1567c3ae49ce0343a160190fdf3efb5836461d6c7197d5c685ab50e4a0efdfa78858efdf19e27df279e74706c4bcc56d8cd0eaaef5d635f712aad6552198f8eb06714fdfda1dc47e605fef86c46a90ac6ef366b1d7e0302b2342d3611e699a0671d490b495527fcc11c2ce9659b7f1f00f691c033ac237df4219a43c961a05a4fbf649ffab8cdef7172cad83d69f11c8c236f65b8ea357ca1136b636238c3b27a592dd988966fc238f8cbdf46eb159ac6f738c89ef93d64e4d0b193a1196c175dffa964886d0b7b2cfcc2d9ec0273058cd492f81eb179b54bccfb4f12f139179ca7b8d52da54d9bcce72a8ec36c71d61ecf)
(br 80
(pk 0 0 0x0)
(br 192
(br 102
(pk 7 26 0x2defc1b86e0d876913ce6a5c5f233c5d44774f1292769bc8582ab467afde719eaabf5144be55563729c20ab392b0bb55c5852cb1979ed29554a164ad3c4bee5b85c762521e55b55a55514735464f385cdacf3ac24e6df2e265a393f0ea521cb6f7b36fada3b2aa1)
(pk 9 33 0xda77ff89db6d21b40fbce54f9dcb7f7d9a3ad1f23ecf24c0227a6d632ab342e876390a3c0aef7181becdbc5aabf1ee3efd881ed658d44ebf5487703a96a79c8d8896629ff7e1cfb0db355273b1d0b696aafcef3ad1c1b1d6ff518c8ed0ea7d10d5f7c75b5859f18f9ac260bea7a96a343db8a90396fdd4b21b552a6b1ebbc758885c76b72392cf779c473ceb753c367d9b5c63e424a2a61c94fdf017fef8bba771296c0ef3c4c97a277d0c63b5147cf3b6c8cfbe23bef8cf4da94c86c23e32ce54fbe760da4cfbfa48fc2e9e0c96d36858edf7d9f5d02847587082c8e3f0b6de683e4cb359e552302e469335abae30e611f67b195fe890ee72cc65535be6a44236db4a5ca23ee0390b1bda7bea84611a1c86130b89e53cc90e445f7bdc6b308f881d0b67836fb19eaa0d8296276dad53591df7edcf7a239ceb369cef3926309325ea946462785dceb03a6c1b47568672c23a7a1cf711bce424b247bd3c0bed70bced285b8ac63b288d81b728e426b5b9f7c136abcdb68f2dd3c8c727dff73ce6e254f475abac2b8afa6a5fbf3df34fb6f))
(pk 9 33 0x1e73ac4fc3a48ed8e25589ee3ab123aa1df2d30b089d7b54f4a8324fedf32ab8ca7ed89fef805a9217f7d7e6f1121de74a85d63632bcfbf0b1b11871fbe1b1d7b5b6a22317753ec817d8eae82e75bef88c3ae8ac4fbf65528e1a40c02c3b0eaba7954b7f7d633efe5b1c761b6aafc467d4eabc02cb2a9cab536dd0988d463513a5f27268203fbeda7386d7ec74712a8814de7da4a129e79e3b95b4aa47e1647d4f72b61232a05b495a6d62858078e475a936e146d320a6194faf2164e1954abcecfbe1666c0e4740abcea8d3e71c7c30b0e8fb1d4b786f3cb6a356acf7d131c73edd13a3c87ac647d35854e4c9eb1aa5fa78ed04fb01b6a10073242eccf807b4a9ae9ef87ad2f88dbac2afcfa2cc268e4dbe4c8bb9bbd748fb9c471b138155e3e954763adb50b923eb4f7189cb6c2b2d1f7b8fa031baa78fa853661537c627019a7ef919fe2724c969f10d98aafbede26df7d09d8775e2eeda2e23bcecf))))))
(br 170
(br 127
(pk 8 30 0x4fd153cb8cc86bf52c2615eaa0bbd62531aaccbfd3110d9aa8e8e4c0ae586d577984ca6bf1aac444bf474726e4a2173f4b85d5ed35d54f56072d8cdaa6ba3dac15e30ad046a130fdbe9acd3833ea23584cff65bec6a82b1f71f67bd58cd4b359ec327ee329aaa23f4ecca2d313ca6cb5399eff2221bfca755cfacfbc0f1b0c85d1d1c9819636d955c61b114095e8e2783d2f94c0eb23512d668e4e8cd509dc5f55ef96a2227be999e0758b95b4372427bdc7d8933f03ea96c4eb2f316f687f67368292f44443665ca8327ea639c73990780d1c47078cc02c5558d4e75fbcdee5bb129caa32db0ac4f0651c5cb64ab59ab1f5911e884e4417416df028aa3602ed1a7654a87c925)
(br 123
(br 155
(pk 9 33 0x216825b7112c6ed7d758986339094cf6b3a9d52b1aec859aafc27ee4fd9218c9c63d96a59045c7d839cb497e2b1efaa54e5b69214c36b8cc07c2e55b70ffb347dd9556354804b671370d976e76903adcc30eccce4961d735c4d5a19ab552172d9cbde8842ccb2eedeed272ad098ccd4bf25b78cb859c40eac466b8ccfb24db46a03046f65b6b86b2faaeb2af00990041ce2de1d866a67bb71c97603231714e77446148d0b628cd654e5b224ece55459d5e76b700af9c66a3525486b0bad217a419819964672360d93cfce22c601bb2c9673db5c0265f5b1d2f918cd8a05fa25515752067e1f839a56d6629db87e2f4f0de24c6db52a7da8b7756fb8fda575098346a25aa4aa7232c2e814dbe465767d8aeab06a165dc3273c16ba82fee13126e5444651961773dba8b4a165ba88046cb6130c62dfb96f750054d548c73aaeca119cf1e6592f91853a9df45bb28c37382f81dc242f88cb2337db8b75e722d8b9c4ab66d24be2ba7c9)
(pk 9 39 0x15fee57df9c41bbde5e711b3fe06cd8552d5b04bf2baac9bcb2197e4b3dcdf5be3c38f823255f156a97aaa7895a44619c3e82c31a251ebacd85c0a275935b94649313d3e4327fddb566b2904cb2a8ae3218c0a273df13f549359a25be9e4cbe23ff1d7513d75a96b23556d79c7f58530da3c6aad35cda0b9dc2b1abeeb355cfb72ace1b2190a5f5ae1a253c8ec82461ad2a789649fe6fa9637a4a9d9697e2535e78ce258cdae83e42856890d64f5a70c31a0f835aa25cdbed4f12b4aac46b66ba0898aa97d2e82de6da2796c335ead55d6752c373797ecd4670bacc86a5c1490c9aad5b4a3d4f129f95633892b7270c382e9c769754c1bcd675f9255282d2fee7bd992fda7bf10edc68163954d5ab53d7e7dbcd535e2dea49e47b882fb6153daabf5388c574b8ec6741aed13155e324310cfb3f2d9a61bd4b5bdc7d8fe3c3f1f76707cd32b8769f2cea4650a0d60acf2c4181f1595aff1289e3b41a5db58a43358859f53d81e5962beb8353f62a3d5d4f8a7044c4a4fe9604b4784b9c351614afff3ee0c43174f9fb14577b83f67d8772f5bb2d47547bb2e7f893e17a5d58a909bfc97f2e0cdf0ac7bf5747a0b52cd6172303))
(pk 9 27 0xcd6311877f8c7ab5ba9d4466858c84e3c19ab6f04c4b372efbca90dad826033527c067381d2a15aefabcaa04fab01a3abf499312d1ea25b1705c545b629244c72c925a88cd38637977589caa73d9ce39443c925b47b8654936492335d924ceef51a546efafcf067069cee11ba70e1caabb97c5b1501bff1bbeb8717592b61f96f89257d5694f67386162d977810677ec26cc6d73df2a8f7d8e9315854eb1b143303e55ca54c8f3504786c9870a8656c5c152da1682c644b04cce8756827de2bb87cc8d6651549beb2d9aaead2fabb6937c91bfbc6e721be044c33914a4131521cc8ab84d5aa31159c6eef872323c26376911ac6bb29a521531d0e9323e9c1b7b23d44a2272a0cc3aa50aabe5826bb85849c0833a92ab8d10cf960beb2279eca2a932317fbd07fccc71512633297f833250b79b8eaff04d3f66e2de955b1261c06072d9cac6bb711731c36cb113fe898e2aef2aaa6afdc37fb85607395592f91bf)))
(br 178
(br 131
(br 161
(pk 8 27 0x78ec556889736b43e7b55c934e4149ef348385e01919a7847bb34a91e6b1529b8ccf03dcdba452ef5985e2331d1e0682691dace0536dbca0a9edb55a8743eab87318e9f59b855a1cd5715810ed781d4e830bd2aefff34b7c17c48469f1d3708c39952bcafe287e95ca371555b69ff120af9e0737c2f32391190ed63effcd2cf7081d362e1a727485e324e390f5729f871bb8506a76ebbc2f55834ff13ea6a772af35902f652fd4c7cb21ce54a1dcce32d9e735639d271d41c7b372cd57ba52c8ce8260724741ebb57913b8d758ca5d77d5e6b4dbfda42b615ba69ef374e4730f565291accff1521c239503bfd6433814d80d9e2f4f1cbfd4f1b)
(pk 8 30 0x1ba6967937c6c7a7b942b798a79de2baf0f3de9e3e157b9f682ef3594f06cf96d8e22e2e53dbce5cdd2726fe45585c2b5e649bb212b71b77639d0d89deee12da5d520f53a3ea62ce061cedc321753d2e460075e2e277286dee321187c1815a7ac5eea7491113b951ef9192d8eb888f4c593ae2821529fe6d2a941b7735adcdc29f0e15173955ac4642b35b8df2f30d83c6e533b1c85ca7b3c1708d9ef71b86aeb2bdec02e52bc3c7663db8236ef744b6c027b1d9ac2f525bc19524bbc5741615e6dd59be5ca3b35b8ca5ab01b4c03f771418388b5981b753f6ab698d53e9b0390e76b98ea49ed6445ca2763b8d2a33b42f))
(br 155
(br 121
(br 165
(pk 7 23 0x1ce8b1577380d7eb30a997182a74abc5b3e772130a94e5dcab9d0ee38e4cdde39c8dc6b325446b371998738b2611b78650eb6119ccd85b23a2198f8877d6ab595de9f59aec072f964b2dd83fb8e72ee2ebc0be4f)
(br 123
(pk 7 20 0x597fab46f550385697d562dcf80cadaf599eeb2233d8cc2b4aabc1dd65f35729d482b2d80d560729e38e392559e4558cb7a7c4f0ad6e97d46ad5784dc59334afdc42b29c592a3a57aae599667256c608c3782cc81d570ad02a9bb)
(pk 9 27 0x2dc2153e49bcf710e6371aacc3b9d24c6f6bf471251c8cb63d8d864f71e5cc9e710388c6fee3e48d788e4ac470fbb156758aad5faca15a8c9eb119173f630aa73cd96c235baacaaa65b8db145da9d4976afe303dc846321a60794d8461ab3445b1594405b777f9c87765adc641c11b94f90e150388d963df13aad5986ce747c71251c935d6374fa9df5110db95f3aa5ec1eb5f87acde60cc3c754aa7a21d07d58730e136eef372a95ef8a3eb5fae6e9f424d1c1d221b0eea30e0dce74732ef0e9188f7ea31766f5e5daa47d27ad630d83cabee09cbe7b8dc928f66118ae54955fb775b06e9bf74a8355e42b8f1bc75161b716e8faaf55db96ef70793e0b21d2f8d576a91bbbd573788c2a922ae1a5f44f3d83df5a256536e2ba9f58346ef33d9161e2343a26ce59d57497249073a4f826475a1bb8a244f5da6cf60f0292a9eaffb301dd64f3d7a352ee4df2af25197c675f952ff7c89d54a9af2fa535cca909d543d635dfb8a91189d635cfdc0d474aaff1ce72cc6c118331b59fdcde0eb44a71e2fc9b232a4bea3ffc3745635d9ed6c08ca90e46752f98ca1581c06119b8a93a398466aa32587bc1e496f5789e73847561bb781)))
(pk 7 23 0x4dfb9ce17d2b43575c93ec260b83924e7028cb8cf556b8fd63d8ac1b532dcb653ab4726467ff99fe6eaf45832dea20bd7b78dc2b4581ce4675380f8e9ab482fee288edf63619a98de26ad3dd5a461bebeaefc73bde7c558e71923394171d57e4bf662e0b82b49ee260bc593ba0b5fb029d588170d952ad4c2b23931b1be58dbee321705f2c46062e1cbc03f765abdf2bb59a9))
(pk 8 35 0xd7031529b32f1c0dd262f2952be953b52f5e77b74fa6d57e995e6dd2068ff7035375a490ee649b230a7d2acc1ffe8b568c85654ddb72bc068e2391138573481b5cfb1d9ef2475460a13f63eb7bbd4e3394c0bc90284ca633d5cdb1dc02afaadcb194b86a5f37ac5e6972daeb7fa6c1e32c57c9192f81a462fa7575ca85b92ab84e7c663050ef1ed3f7254880be3ea6d96131d0eed3f75688c3f68f0388df3a963b2389e080bed638776bbcd2eb75dbe5de9ba935b8893fea5d781dc5df6410b91817dba61f75e06298b3da530394a17d65820a7fb69975e6b4a8145449534690361d96ef13c915c0e3b170aa6c062c608aeaba7d3632de2335a3b9c02fbb8b1d24dae74a9b67c744e4a2f51591b9c86d1f)))
(br 168
(br 138
(pk 0 0 0x0)
(br 90
(pk 8 31 0x3efb8c3b86c4ab23bdd19a95440a3ac2579d06bb13b5dee2a84f3ac4e8fb8d06fbfb4ab85817c2ef4b5e077fd0697d7596d2f41af3daba3d6e82fb6906e7128b6d53adf7c6a9d679cdaaf73b4aacf61b53d0b07b153aef17741a9c7a3adb7efa394f17707475a0f2f9e5418bbbceaebeffbd882eff7c75a89f7d6e85a3ef7ae88e4a8f279d0617be703d69ab6d417ffdf7b84772dd36113fb8554f71bfde702bf7dfe8f697181476f77b04a82cc85df7cf39eceb1f58aa759195c52f7faad17b689563aea4471b00e4ab653e3e4be931db94d6c5449ee375ead2aaba278340e06d3cd5437c9aa0a8f3dd6ca7d48f42ad297bef89546178523c2e2ee6903a0c16077efd3d040e738bba266daa53f8d6552638286cb6f747c4a412c5ee16f9529ca89e723)
(pk 8 34 0xf704a2f050abfc17a389cf6ab39591bbfd4ec719031b8fc746a273923be5cab38025dcc7552d9ac2e2dd19d60be2c3ac6c17d3c7be24bc2dc68f82ee2858eb4101875d694f1214eac6d1f18f0b4dfb88e6ff7e7dbab7578fbe8e72373682fbce7dfb71e72339c361cef3df8dbee2eefbe3f17952066d11fef9f63f0dc788e6bbce758affbef65f8c90bab8fa8f5900c8cf6f953c0e72da3ae3e02bf7cf66f1fbbce705434f5473ef81a094cf38063afbeae9ed1fee5b294aaae8bb85516b729ac280efcfbe360a9ce030d94d7edb2f00db4f390203479ecf5477df3acaf3cf650f39d6859d86b877f739cdb654bebd1e7ffdf1f8bc27191db5d4e01d497f6485fb9ce00f5d6502aba3d2f614dd5d00d5ef615b7e7baf3add03be44ada3ae3f6697b1)))
(br 174
(br 138
(pk 0 0 0x0)
(br 131
(pk 7 25 0xd6160ed7a944edd3dacb1c721e1d35a79b6dc1a81c796c666c06a73ecdee321bbcfff3c6a8faad1e45dcb6b742c5c879529e363fe485c36036ea9c4e3255c2c859ba5dac92ef53cd6491707003db36a5594bdba72cb41f6fa6b6da555fee47d27888fcbac8dca6b1798c918928f33956a67aa5c5dcab2b9ba2e7db68931e3611ff925c94f02d050ea51bac60347)
(pk 9 37 0x1851bb94785c22a2513cf1d12a78ec0a1772b198f626a019bdac3573a1c6d73a16a702c91b639f3616bfbcf3614a52987a937643d3f6c49af0bbcd8fb49344f3859ff6353846c7dc3dcf7979ad8e3d5171943d6a5af3558ce76aa1c06e3aa5f5f39bd85258a50bb5dbc4e4cde2ee25a2c3f06f723ff2fdeeca6428e4ed1e48a5853aa2537cc2ef24722eef3738e40ebfcf0ef8ca36e6d250e1c294dceb22ee3f0adc9ad961347abcaeb5baaeff6aab502f93da1e4afd4eb18dc0a8e2379d521b4ba54827986f69b4ce0d9d937966d0ec361af6a91b5ecaa61a9d96a9e3209ec7ec6d927b5fcbe5f8ac462aabc9054e33b9db80d06a7fb596b711f9818b7036edc7361588cbb8a52a88d52c5f19d4e339ba206b935ebf019544697e6c1abb0adb4c99b60f9bcf49b6d970fc2cbdd78c8cdae19ceca35241bacaf030f5b8c1a81a3dc76f984b2f8bb59af2ee09cb9b964b20d99cd556e3630774dbcd731d993593d804aabb58c4697add2ea71f)))
(br 180
(br 138
(pk 0 0 0x0)
(br 186
(pk 7 21 0x33ae6f38ed765b65aa4368fa5ca275866a593778563f15c755706b2cdeb72d89c1e929b17837f7c39ce445960670a9eb3614bcd623b71bfd3679dd9e745e74aaad1f0d853a7adfef8440afbbcea21eb0d9465cebaf05730dc5023eb7763aba7d8ed6557f55b8888c36bb7dfdd)
(br 194
(br 167
(pk 9 29 0xf5b7d26c05b775db8c1e94a16e242dec76cf0dc6c1d81829ce6633ac3acb78fea8bb859caa4f655da018bc6f42d9676a7b949b556921636138f91f3f3dc88cfa91edac6781874546f0539dde53fef9522f3ef9762fdb661586c23aea77d528774a4df59327c8a4c6dd5329e0f5815292fd29bb1d84c0766d539358cea50bc7ef397e65a3e3b569bd9eab2fc89ced5359c815b5f7c75873965fa0f9179c37fb8eb3901afc4cda361595c12ce826066917afc727be33e594f7df2252bce28a0fbce0ab96901bef8fd5217efa1d6b0ac0abce32055680d7eb142d522590c265729e73b786dde6a23a9ecbbd841e17cb86e3b5689ee340a8b773db49c23db3dcaddd530b6283c379d54fb87e0a152df54e729ee5f7c0f3ac2f08eb02a6018ac6f5d8cef390b7df1d617ed006a366bb4b9c87efbfcf)
(pk 8 30 0x1541e033ce1d679d1f4a51d4b3125bed19d9e11f3617b77d3caa3aec834e5bacb7f9adaa0312b1c2f6da937d9b6eee56c2b9a16376d19c8f8d80b037ee5b458547dbf29db08d46e83e3e80c3646c706c9e579e2cf38db837ba7b128aa7585e63b688d6475acde7a25ba89261dc2f971e742c64ecda37bceef1b9ace7196e81963d3dc41e79db59e73854b3258cf356ea7def83291fa92770d29e3653e0479c891fe37c89475a5eec03a9f67ef81f9d79c73b5eed2a9008cfc72560f718ca167dbbd56b706d0b11aa5760199069ca88641c5706f6b563e738f39283ec2bee062f7df1d67b8f617ed9705))
(br 182
(pk 0 0 0x0)
(br 202
(pk 9 31 0x53858e779c8f8da0505b3c06cb1101c6e55fbe33ebabb085a9b3c3c19a7f182fde754d95d9552aa7b25f58a57583505bea2abcf4f6588b3c36aea05c61933282c0279dc6555cd4cb3f7dfe031d65dd2903d0b4a402aeaef68ec671ce1ec5655ca3742c0e3b17542c5ddb536229dc1b42c34fb1eace481c65e784d163a1d378fa051f6388ac8ce553eade8f03866363d459e7f78d4254343f6faee68b03aa4e925ce1d87d9e371dd3daa2171fbf0f70bab12897fdf1a818dbf5dd3ef8bcf3db8aa6ebcefbe5d8bc9ba90cf022aed1d63ec0cd22b1e77df371e77df1e8eb019f8bbf754807f7c75f790b39c652abf5df1113b75c633893bb38deca7b0caadb1f29ee452c91bafd98c0617952dd190bd55c5c6015305300b55a4fb1f8dd530b6d8f8b3a7fdf016739e7348bc759c9d8f6fbe3adb52f90bd5ab02771018cebb54a4d99c77556d58f8ddb41e723606e45eeda6f395dbce49bfc06b7078de64a7d494f534a867ef8f394df535b48ee166d1790b1b35af)
(pk 7 21 0x10b0d7b017dd56256395ee4aecbc161e27daac0e6b12a5616a78d8f39d642ffd360eb1ba20675d67945e70ab7d7ca55f7c8c1db3cae88e16069ce25054b0877579e7b7042c159e6f029aea585f7d5e9d417785894f39e846952dc8fc2d7636fbe7d0cfe3b27df0f7e0fa52ff12d9ebbdd))))))
(br 190
(pk 7 28 0x1251fb763aa8c85d9e3b558948f91d96daa4670bdf7c67ed574fbe3adb4ba8eb0bce566da1d64aa7c95282fa924b784b657e64f14f3b8d4a32f944ab5b552179caac4a3adf7c46373a8e53c363ac4aab1e88d6e170bdc647a297a736d8c05b0abb4726af)
(br 182
(pk 9 34 0x7e2f21fef8e47eb239fbe3ad32aed6547ebc1b6f36d588510bf7d641a3ac07ce5562a2154a5752d460bc567df014e77d5e6276c28f179f7c2fda02c03b7590f6ec3fee4c57595620be8a8c1b15a970453fef9b82f7df6d02f1500fefa163aebcfbf64fbf6300dfbe17d781d3633528b9671b5f7ebdb7e6b1d587e17d104b567b298cc46137df7785e8d2f95e1784bde29fdf4be25fb817fbe7b8bd468b4be25a882e1e8be94a364a5d89170b53c1f3c8e53768fa810ee339ac438bc5d7ce2705e1e1ee2f71191747523282f619ee4417a99b40b5da8aad5e723707e8e054bcf6f7729ac4f2bfcceb0eb1b016160140c671c4044f1f5b3d6b18cd8bfe60fa8ea61993581ce72892976837ce19bcc0b8f8abf3a78a27ba55f380b30c0a173594d4f23d90e48e8f86d046f637b817b1d93dc6730ce5023b2ab8b940c4d8be39654c759ed76affbe217f7caf17db817fb96c760bc5c7d52ce53622b7358dc360ba9ff7c52fefc7caf3ac17d13efd90062f2502f5eff63d595e17a3db1b45c177bacfdf0a7f7c06e47df536d3acfbf1f5ba6c1de8d3cfa393)
(br 138
(pk 0 0 0x0)
(br 186
(pk 5 17 0x548bda5636631b9caad651f1d6fbe03dae20bcf3ac633acd8abb02faa76bef8b96e36f3)
(br 194
(pk 8 24 0xefb8d54fa25b6954944aa2312b6d538f9b4f38180a78d6339c2f00fef9c8eb59b358a9e79c372312d386a300c0f94fa941f19c235f86779c759669e6fac99d08c3b52331f50e4d07c2b458ee198f3befd9ac6da1b219c88e1c11bce2a01954c33d9048ca60ef6ea782308e0bdf3f105ef877a301f19854d42cefb4f03b89cefbe0308bce1b1efc3a148208e0bce7df85b6906a7bc79d66b98234ea36288fb04a6ae9a859541b338476ea90f29eff115101afc4394d1e507e047d4bc0a5548fd8c3f5793ce463df378d94788544c653d0b716d0388d7f56cf1e75493b91bbc2aab53d2f0ea24894fe37df128ebbb)
(br 169
(pk 0 0 0x0)
(br 82
(pk 7 19 0x221b3ce42ec9d0d9adaa253901b85f3524bd8e8ffdf3df4a46719e45fdf0f5beadf4de79d522e208bcf387d173d86c6707ed1d61f7eacce019d617895de77c120d75f5529f7cf385fb4fbf64fbea7a571ca51eacb7d4287273e39773bc3b85efbe519d61cee5e71747)
(pk 9 41 0x8dec6d65fe823756a6c64a7e5a2c568ed9bf1664a6d7e375b438462ac52fd0cb773967bcbff7396789ed501894b779c2f1d627217f25b80fef8aa24c6d6e79c2f0aed16f6644b73b05bb7216b78fbefbfc7d391da6d9eda031d617d49ee531ee2367a5e335763eab35894f385efbe031d69b6de305fbceb71daeb6db2cf2ce965894e77df57436e57f9ed523ac069b0f2499c11f41231d936e53558ede7be4d67df9b42d4ad56d1288325362f0d4ce0763a0162d742f23e17c5a6c64a697db49d57725ec47ea4df1e9bd36ef479ce1b7bbefa0b6896cc17acf7e2985efbebf0f3dc7bb3e3e7b9638faa47655416ab536d12d9001e505d3dc8eb9520b2fcad599d067033acd23ac06233937efa1b0e875d99f8e475ec3c3aa6a50f3dffd4253efd9da1a874eb06f6c120b2ee593ce179c8a82f1d7520ebce6dfbf6eab10f4f39c2f0dbefaac4ada33ec81ea7b936bef9905f520dc105f4a71854eb928f6217))))))))))))))
(br 162
(br 101
(pk 0 0 0x0)
(br 100
(pk 0 0 0x0)
(br 131
(br 129
(pk 8 31 0x10a1d1fa356b4c8f93e108565b15518ee87da18c61a175dbfa527cda9fe858382a9f15c84319ec2b4ba6c54c996d29bfa8c18ccd96d634dfdbe42d6a8189056442682693a6981b7fa7816ccc5474cdb9b546c530d7f4b99332edc4682351ea7c850ea610b15e55cc4b410994c4e32b70557f412da137dba23ae7284ed3b4a60744a0ed90ba70d213b8d8a5f54e6b5cd0ebac93d4318ca161547dff6926b55b9740163b7ca95e63330c840a442d1856db1511ac4698876add0f2331503888eecc60ee265337dbaa741e22d)
(br 121
(br 130
(pk 9 25 0x325f74a253607069ec36d71a5de7b7fa108da5649732534435dc7b7d43794a5d73786c197ff7889d89e40a4d1c25632a744aefb0a71eee975d68e3b0dca8377509d4efaaeb4ba544f1de5967e44af188e3321b8bbc4fdb7cf66e9b56b499299058774bea69b778b3913735e96077879f3790cd2741187aee64e341697c1a5f58bf0f240847367a694d2fab28fca1932ebbd12cc61cc0164672f7a4c3aae43bda3cb88eff86f753955708724efad117104f499cb1aefa8faf94df28cc939492a36298fbceebca5826db4be0eea54be661ce54be5b147a629d5d4afff44a3d3e3721c1c8653f12bd2fa4b39dabb1f249c64b9915e1c8623f10a70e76238ce921cba4aa5c458abac4f7c8ef2c8707394fb588424d4d7f7d4f7c6607529bd5a92d747e5e1608c9732d75779493039adc47d52a9c363b42d1fb5)
(br 157
(pk 8 21 0x15d974b8382e6fde7be06f12af024ef290ea18ef9fab5993e539a6ade664858a1d1b6ba3ed49bad21d6ad621d3ee2cf575564328dad1e4bf7ab649a6e5575058dd03c610eee5ad95196a2771f17932536671d72d46546874a748656ad6ad109b8cd1c172105fbd6a2624b4c6e076bf78d5c6b99de1767b496ad65aa3aba06105d7789acde02c261701ab57f19a8c541de0f4e13528bb2c072e90c36ad2adac9f375fd296bb4c8e35dab7c5f51e97018851cc987a2133d1ead3501abb0e326860ad190ea3e2549673a6e0c8ada94693571f)
(br 161
(pk 0 0 0x0)
(br 188
(pk 5 16 0x6adb173ce3e37e585f23eac52f6ee031b8f5571f956e94ae54e49aba8f)
(pk 9 28 0x57803908967d6e89ef31ec7c85519bce5f2e3558ba644baaccff9692555e169ddd681590b6d41a0380e8113dba337cb8d1f1dd56ef2ae5cc82a34c7c1c47464390bea03798552e335fd4ef9256e3dba90af3a6476d30ecb5c216aeb69b771eb4786446ad7781ed4b5ab01d75b6c47961eceff8768404539ac25f5035e875190266c571558732ec51d47e7c0ca22e51db0a3ef1826e31523edd79ad74d7f27c873a152da921373942d4dd2951a4d48cc338752a9d3eab0a8fae332271079e524d293a929f138ee7b779dfba33799574e71d1b851fa63b07649b4cf6ddc6c3aec5b501aacb5a32c69c4f5fea658447c61c0d4ad5ae7b1dcbac95e84059c7b73616a480b13dba27ea4de1b218bb5e17f0d0be642d5feac19bf8a95fde4ba9dde74dd00eaba961ae6039961439a94765fcbf9f6bc05cbe01cb5b080b6e8c82f8731da955f64a7e333c336a03a3bbbe7d6682ea45d6d80b1d97f32c2abc72663167cf407b50ab8cdc335aa124a8c6ab31e8cac90a5f1ba95be2e27edbb527d4b458986bfd49adfeddd5e7ccf7c33290cc092b3966c4e9523e7d5291f0caeb1b9d40eb844cc49f1b6c3369cbb851f5d)))))
(br 157
(br 113
(pk 9 30 0xdae27161a0ae6072e4d7543c896d2e11b829379ac0588fe28f5fee137a3c47e1d0e7c21c38bad4260864816f75b927584a6ad71167c4d6f37b84c1392cb37740ac67e9a47559b8d52554a5e67cd91756cf93e12f4e49c91e94c845d66b75752923a55865cc87d86e2d2b2ae9d83b2147cf85c8f6a01f39bb8165f567b5ac2cb1dc954986e14a4f9335af2884dbcbaed3ef0cc9259f76936a382f05b84b3667cca4972ae4bfbfc998df8f14eba23d6815fcbcdf50176bde7ce9afe02b1cb2ef35bb6c912b33e2618ecd3535d44b5cdc35d8f8c64f80b3691ca6d6455d4dead19a48058c6d74093fc464ed426d22a49036f792df42b6ba94de779bb1769cb6682cb24c798665c08f42a2dc2e72ed9f1da9c8ea929725971f7faea778c63dc55de876b04c1b47ad07bf2ed923b5cc36add22eb5754b590efde25acd4a3d1f46ed2d7b5357bb7e7d97f20ca49b33df408df67a7971adccbe11e915059ad5aa55fda6d75d4efe277a38efdb291299fb547c2b562ae4a94c358b149b65f6b9f3a6b2ababf854eb)
(br 93
(br 127
(pk 1 0 0x6d)
(br 161
(pk 7 22 0x16a51edd2618344d56b143777f2aefb1575a1d263dad36bab476ac6fc7dc53e352494c7a5c4e26fd19144ad7d057564bf78878fdc12eacda6ee2871d64cdaf72295d61dda8a7ca2a0544d0c6e34fb2fdc9fbac26b5349d34ceec5193e27ba1e8ca3ab2b88fb495deeef0e8d67c9fc51991f4fb7cd3b08a756ff1b)
(br 158
(pk 6 16 0x2efb91441d20f562597d22f79ef1f7fb1426f1115679dc57388d83674534dc21d7152adc46e7b8a8ec780e9fad)
(br 89
(pk 6 27 0x3dcf269ddc28f12d566dd294afe61b4c67253cb2d6547a7c6362d195657114dc7a7bc107b462641350bb0e378d49a22b2671f79a4e8da75dead1b)
(pk 9 23 0x1527d69909a67d62e6e32d71378ca60d3dca34577acaac1a9dc36ae92fe31d6baa453e271935260b95c4216c5d137ddbe6f099ee2a28ee68a37d933dfbce33aab0ab49914a6a6de6dfb2229b925efc42da4fb8e3f7ef3dd1fe2132c67ba9ac8a883c637451d3ceae7c273dc81e5c527f2490fa53e36ee5527ca69202ca325993ab38c7cf7269257d38ca63315153c7363be7e772ace8e3a37789e2fef5f7452efbe5537333b428c8a2e7b95c7a3ae20d49abaa96b956456baa7bc85862e7eee3438458fca4452b93ec98210c746353337cc9a77174c9f3560df8b8c8bde37c538ffa8853867447ee692aebbc49991a8678eb82a1d0df135dbec30ba47c392fde370d4e934498e89cf78fa3f4edc6f815e23513c05fe23bbea9b0ebdfe4aa1f5e7c6c2a9768649a134aad3228e8ecc362958d746fdcc36a1c7c4e9544a484d1b708568cc986319bbd2c25f58a5969b19179f755893c67449fc8ed4c3e92729156ae80bda3ae369eb84e27e3e4b93de69365a6c94ac4319b6fe02f8d2c26df929ee60c7aeef55a547626c78d3e39780d37690ab8a25ee14dda9b4acda75e6d354d9e5)))))
(br 89
(br 127
(pk 1 0 0xad)
(br 111
(pk 8 23 0xe20af77d0e377143e18c2738612c439259ed4115d45f1aa525986a1c87ff4784d5d35cee907670d933895b386e344f781d01d2b385cc65326ad77a251e13ab9462d85dff386899f02eb6b964a3f4946b6372530e59a2906d4bbe4d2efb262c9ab95968795d52e64dc4b6618988b3ead0d324beaca6ab54b9fec989a5b004b521136e64763e71939717dadbbe4bacac33a0cafbde3bc3835b42b7faca8157566e55cd6a21d6a2713dde01171a5269b7fcb82fc664cf9d9ee24724a5cb65ccb7b56b648716125d6b676b9564549d311467c95691c264fd98d5734213c9adf)
(pk 8 35 0x19da94b4c02a5bbe8d2fa791eb1596ab86cc9d59860168e7167871da695b6986cc9d58971e4abb5574327caab697f9b89269e54f2ad1ea3cd5c787abbe48ae3d5a89664d5d0da19533e0dcb6e23369d1a5f7f8963d2186cc9aba9f6f2fd9a9123b84d044925c63d3175ae3b157685d524206d0aa45d61831f784d0bbfc6ad771b4db4cf4795313c54f189a644356742acbe82161e44bb6cb0a3ce631723a0415dab4ccd18b514f6d1a52a9212d5866d336984cb63188e67f194b55cdffe51b7f49676285e095a7483de55cf9934514e530630c90e8d56159be8a0c6263ad70de94f86d53728fa1b09e90ee471e8ea6df2d35aa7ec9573506e0afe64ddf731b5c626ab61f0badf478767d7333c57497187)))
(pk 9 26 0x5946519b0d7f1351eb103602c979f539d5689ac52c4f5930ac64d4e536f416d929491dca1617930cc7d2c28f26f5a89a2981a61b266f3a588ac15498c0b12f6f3e1dd21983ee21c1a159bda5046dbe394641a3d2da7959cc65f71263e632cf8c35694de6a7594e8f515dbe2db78e56daeca4568df6bc9ae80d29d774d7f3de0a9c846d6a31885b53ea553b95bbb14f5569be83e42a3e2621f52d6723c7c2b5a90a826f1e904df4a56a6f1350f5d3710fca42b7194496c3a1a6f8ddb42bab09f8f30d290acfac8f3d768ae895fd29698064fb883ef6711f2dfbce1b154b09783fee867b856d4de62997253b87ac7a4e18a864df7d57f528dc1a948f5a6b689ab20f88f932c2267b9340ad5c38861514e2b33d6f24ab4723cd282a571eaba371989a6f09a1d0b4610adf69986e12d7ddae530dc4dfe430b09eebea1d1e1b20acd25bb8933de24dc764d2aeb443ecb7c89dee67ace1616d1b06d7d06edd1ec53a06e4e9ef))))
(br 127
(pk 4 14 0x1f2e513cb9edc6d72d9c8547476076d19)
(br 199
(pk 7 34 0x5d491d4eee352d6756934ff1b62b8cabad1d7509f8426bd84d95110de8c269d98609a95aeb13a8d0581d6a9b6e9aa6362d96b33d5e010349755e37da14bffb4442607369bab4c94adf59c325dd660ee35427ff79efc243ed2364d07f9376c8aab30df54b080b433609a65f553b14061d191744b4beddc06ab2285547a4f7962ce4db2baa3918cc5ad769afee2a9)
(br 161
(pk 7 32 0xc9bbfe196fb2d2a3d628a7276b714be8f4913b6e915d36ff3fcd65d1ffb41cdde11dfba2e9540e9b15e24136952b7c1199adf7023f777998704fa55e014d827d295a558b0487691dbfc6ccb32cc9eed73e439efb55f1f2952aa7221261b2313cbc6b0475b7e211b58ba82718f846759651b6d0993683a24dc711751e87c37ee3a075d446e64d39559142a03)
(br 79
(pk 0 0 0x0)
(br 89
(pk 7 23 0x103b4026d2be947c930bab664c98bb841bb986300387c572daae6d0ca28ba19b508cb4755df48b8073667b8ea4762682e914027fc0ed4a4d7c6b15cc24c5a2e2bb8ea4e3e10c64664c17ef09a6c744d1deea7cdf7111)
(br 160
(pk 7 23 0x6fb752b4be374dbe4a6e335aadc2258f48a69595cd36377dd54ed7186e5df38f6cde82a63a6ac7a4bbf0fbe4ffa9114aa56f682eb2d04e56649e954afdd79902aa332c99522ea5e157cb8d36535cf842ee537186c972998a76c2a3ee925c6b36be7314b8d731f7318dba7cc42c9a5e0174ea930c9c8c5d3e18d5d1171)
(br 175
(br 113
(pk 7 21 0xda666b37a3e068bbdd1f6d41f5d4cc467118cef9725c5e4ac86d936fb6490bb8d758257acabf69e5961356b8d1f24d67e102e6798667a4b7ab1de235a916e9255dbab4e9882c885c6def71d7a2845c50e2355bdc194c356b4d292e1335a6c6afe9a236eaaf5c7d64433e25b9694b624fd9cda87f5cab9536d26558092b365b9d93ffe6df1ab454f749a7)
(pk 9 29 0x67b546b54b8afbbaeabadf512df22724de69b0776d57be5568f27d211686efc4776634d84d1f5df12536dbb125f0e4e1d9ca6b8c47594b319089a43c7c87ab2211453318f52f3708d7826e4a518c93257dcda175637b8cee7a44a4fa927b77b8c920ee2a38c892b2e82b1f3315617dc5148ff33f3c6d0beaee92c526574969738ac536f93d345e4448a46e2eaaf5c2e84dc94a9524d364d1b648545666ddb64f1139ec7d4bda616e6319dba05bba793ebb995d227ca2932dc8db6f56369757267d6020af8d759eeb79b064ea6ece7fb89b96a3a1584df5538b5b517741ae26910684dc4030eb124a4c37af0574996d02f9f713cf118edc08ffdb8355a49bdd62f4d331a2908dfb08cd96fa413134b69b0bbfee4d2068ae2a6bd2866022683ba2998c89633695b38ddaeac5634a58a50797f846547d0ccbb96fe67fcd847e5853ce5c713367893b5327bd3b0c5c985749ace873eb0923baaca68a9147dba2e96242ddff30dc6558baff9516d1495f7084cc2b658b731946931baddd263ebe5c633d6bf67a6914b318bca545dd363318cdb377773195c66ed9f484495113d5ac2e2ef34d175bbfe0cad2bf609cf27fac5c5bbb0c2e719875dcfaf2ce29359cff9b87c0c693afb7e123))
(pk 6 22 0x3df68348a4f65b107fdb0cab887526409ecb6b3a57bc822eb93224d4ba469a51b2691dbbcda62d4fa9c7617)))))))))))
(pk 0 0 0x0))))
(br 131
(br 114
(br 160
(br 216
(pk 9 25 0x5e0342deea59663859339ed207b4179cf5791d3e8942d854bc070494accd40af6633d2d249346978fa03e928f7406ab8fffc5981a8eacd203373919606179930880d5253b9e85bcf0bc8585e73c07ffb4d32f31c37037bcd873dca7c5a97af58fa6a0bf850a1521e55e16ff20b47942cdfd24d8681acea31b8c8e465160f73cdd17857d1a25c9cf5942d521780daca5aacdd17d980685fb8abd2179cf2310f8fc1b16dd15ce785e2321617e9e10fd6622aba96599b80ce609cf21512ff3591d5eb2f972b341549664639fc2191785469919c8b5641eaf4bd7d26d0bf71c87f4fa4d4723220d0a0f73c2f5985386b9e46b239a910e1642fdd93b51acd22f11d5ab381c570355c7c0bffcabb4d126fa0d4b4947da4c385835563716ac83c46dd395b0e7878b52a0142c06472ceaceb)
(br 226
(pk 9 26 0x8329639ee47db53fdc26f1cfbf62e699d60174ac840f48c96ce79a62f1d6019cf7234c2c07474f8077ecb689f78b2c4ab00d63a42a721593ac5bcf0579701f42395596de787ec07cde379fce4c97d56b552d02178eb24fba7d3280d4a1c340be5e6e54a81d07164bc2ee7b9075c96f1cf37349f49f5b4292f09db5f2e539f164580a54758fa01bd9690b192d88c8b73ec8e7bdc463ac39e6b0bb2e2d5a9f2148ba5b119bee5e78c61648dcf1f418e1633a5c2f6e8a773dc8e79d6f74496c070405f4a55caa55f4d22bbfce53ed621f23220bdfb018ed5cb690cbeaeb211689ee300be442d93d88dcf165ee1bc21782a40a16160bd0b1b695cf834608c0bcbda652d973dc872e7889edb42f1b82ede25a7d853ba39fc2f71c9ad2f03588ae115b34c8e758070b64c0ced39d223b588aae374f80bb9409ed1d0abf635f0a2504319934dac6bc698bc071f)
(br 236
(pk 8 26 0x14bff034fc2e4611f1b7d08dea23ed078a5da8bf4a7c55e9373fe6c177265c4895f08233922f718cb2066d590de5e7b7c94dc62359ac47ee173c6917c7c52ffce5368b10a45c218d127b07a3e179396c3f5969008cb8c8e94af9c6e8f96d248b81858460c70b07888d692abb8dcf5fb0bc37f7018e7b947cb7042222f685df2dd73dc2392742dee8f96d9306fe95f43188ed24292f73df2e417c7cffe1296178e5cf569adee8fc15990269729f42dee6bf0c408bce79adc35706ee7a16af23d90c90bb23f392bd4d2148f36bd66a0e43da6e785ceb)
(pk 9 29 0xfcab2289139cf190bc3db68683d0b29635c91f5387fe17d201bfd46b98068503a24176d73dc87e1539ebd681490bc6bd3c203c88070b138c806e5126d73d6617cd87d0bd6c73c8e2d3ac3581889931a81773c73e955eaf219477cb90bc3973cdc49218b8d22ed6814482ee7a52370bf7417377485fc21c8c652f08a8592eac5734f85431a262c0385af5a046fee1936ee91807b55e893df408ce0d2162ce5ba011b8d41e32223973c2f2388e6c0f5eea6c44d61f818dc40a25b486badcf1cf0f548d68ea57cb92964623a8c3f85d591622d2dd40f090b6923d9b51fe2f5b05e6b118811780ed5f20bcc9a56d7cebd6b223d588573c6ef61681c2e6b00a16032388f5675cb092c218ae46373c2f0fc0d7ac2b16a31918e798b0b0bc7594d1f423f75eb018574aff0e7b31aa52f6e91f096c07cdeb38234c5f1f))))
(br 133
(pk 9 31 0xe4ef298fd5d039681c9419665f14d7d708264624969108c5556496b1ba8d04852919ca3326e893975590621a9b847ccbc3ed3210335964dc9799529c30472e1da3686db813ef1fbfd5649da4997805f20af08ca95041323035ad6e37a91c8e4caceab1faef8555e56e015921be5040ea535c49060e4cb1e58405a5e835dd2897b95d6a68b40d92af2bbe5df437cbfe8c758b8064bd6e037f908bd99121795fba959d75826866b1d64f2ce3ad06f95ba6ce924435359c92850aa5d6e375952a6d294119c7566278cf190605603926199b8172cf9cffc721aeba715c2af903cda2cde8f2f937c6402436e9462e3e926c2a7759eecffa536aa40cef3959d467e3ac55d4b394d9ba5e080d83615852e11fa95f20f411d603222ee08fd854d83ca3a7192040d7ce518eedd0a8fa1b911d6b393cab83b5213723adacdd41b84264990746f90bb0a5fba50eff9a606462265d4b1d5284d3e3f01bfc03f920c8c86bbea94113cd3ddb736856031ca14d62310bfe5b6a4bbd85fb729dc1a2754ace0f2fa6b65a2f4c4f7cb8d6eb22300c7583d4a7b59dc766372990a0c671db1)
(br 164
(pk 7 31 0xd3748c4e5d4bbb7cac818d4ffa35cc5d8e11914393376ba1bca845a5ac70ddacaea1356cf93ef6e3081d2b513f74745e14c5e4b81b17d730f9c49223b80687dc98ecf0076ab3b49adc297aac6ef72d8e85ce43c5a9103f28eba9449be47)
(br 200
(pk 3 3 0xd30b9aceb)
(br 127
(pk 5 13 0x11fbdb64a776288bfcb6b51ace87e2aa339)
(br 79
(pk 7 35 0x52dff463710e494d2af369e55ab38745c4f1f57653552da815bad5a6652ebab2c3ea1fff20f18cfb86b390fcf3eedf40724ab502dba42af53fe4c6419f25f6f815ff1d91e3e7f95c15559beabcbe1647d6c1a7222dd)
(br 157
(br 129
(pk 5 16 0x42477cad52f358fdde9b16eb50292b707a54ffa941)
(br 64
(pk 6 20 0x1ad5a63297a5f41814a054b528d7255743e4337d56a333c14f6f298ea0ca01816b9ad55ad35190a32b3e91d)
(br 113
(pk 8 31 0xa5c1b0c2e0ca02d2af0c979252ccdb4a6b991e1f24967296592ea58ba0f26f36a9ab4262ca9aa7b538e656ff7964cb831657643b4aa428bb1c0b368ee5df1906b5ae92e8ea0b86529d1c43c2b76f90f9d8071ddab0ce5b301eb4e5533944c6fa4b96e7a42560d530f8a887d2f4a94dca4298321566b52571431a046ffcaa487d6b5ab980f75ab20d2608e54a954662fa336190a2594c478f91fff379cb060d6637ee6133712e05aa5f24253589546625ae6f71bf668fe99b5ac35ad5966f90d07c265af7fb95b02098c54765ad2c130714eac8f9f8430981d5ab32c2131a3e0b9f9ad7557418c54131e9c99f)
(pk 8 31 0xec86117fe3b4ab2a377a4fb8b6661bf2b84ab9be05c4e8a4aab52777f9d7199253ca5ad496a025b186335d10e3b3d761ded36b7c87ccf37c1e8e23cb8398f263d231f6a9a37c0705cfbeeb2b7239efcb3655c21a51752486bad5d299eabf6e177e9559fe74a59be9820c84c8baae5919d755247d29e5c28134da965d318c4719e2dadde4e946fc5a58426b23bee97d5a921577aae7c211affc2ebf655e1f4ee53419ba2dde7a8631af155a816386fcdad8f5e11ae49fe74ef67c10a5ff5183cca1e5c26fefa5d4f7ff491d2d6aeab23cbc0b9a6d524d60e97d2a557c90f8ca9b0a69335db4d3ca7737c6f802cfff01e7d2e2483a38dca69ca82f26bab866d6e97e59c682a95cd8569beb24d3bacee54bc76ad41a4ad48f1f))))
(pk 8 31 0x8a0c178b0ee419d9a6bca7f924ca906ba6967acd8eb272bdc66b1493485ebf4cff1113529a44502a68f9bbb40c2b94cd30fd1831ad4c8232b8c884e4d440da9b56ba7a48b9f02b16d615e546d18e8cae98e5b6d23063b508c2372da8fe995f164409912bed7bc9f37556022f6e57893ba7d2100aeb256a59b6953caceab4a4fff3597d63b10a9a54dd499bba677d386edd4147e0c0c3bf774b934dd4f96d6295aaca9cc8e43c5cf6e5bb04cc70de3e5bf7bdd5a06325b1d6d41ac81d77c63d92fb513ccf1a6cedab62f))))))))
(br 110
(br 127
(pk 5 18 0x11fb42ee326c3dc84c7e924989ee7a7702ee7e58b56d5fc1ee7990fe160cb9e75ae43)
(br 133
(pk 9 31 0xea3cc2ada94a655638cc023b13c4e926b7fadc12f2f8179344866d4752f8ddfebbe7fed720335abc8b9961e2d5c9b7fd2e61b6c660105c75f52987d9713c5d5983eecc52d3534374b8565319cbc51b96f36b0a3a15acc4f923929b8bfc7adb19b7576a48919314d4b91f52f00b6c933ec67078c84c7ebf9b63c44a90313ed4a6b719a4cd9fff26d0162958ae6ddc95955f2c73ff3187324e94a6a3d366d87cdbca921fa49555a6b71bf97f0f190dd6a336e06a8dc51e22ff43ee45fc5d7088cd84d6c7219bfbfdcb2f231c9b66cd3926b01acdec2156e5f69566d347b8426f91d21f7bb228ec48ca94b617c8fa4aca6e516f1d85138fc85521dc0635c5886dcc9aeeac5b4bf185b02f2fa96d139acfb5688b8b94a90d65f6a2db6aa5628756e3b914ffd1e3987c29b840c26a323395c6b2534d681bf953f2892d)
(br 157
(br 155
(pk 8 26 0xd86cb5d46c5f5daa4fbd330f88743ce28463f13b0e33bcaa9215ccc301635518fe52409e674c3b734c27bec75a41e55991f986b159ed42eb4929f29f7c45d1aa8c7e61c19bce5130b9a6838f912b50e8d4356bc7c3b662e975b38363e8f1f402270784d642eb32c999272becb3a1d256fc876048f81d3c49977cc86794ccb73880b549651f5da6b9a1cd74f202cb13afb32e3e35d276a17388e8c85e0fdc618a75629adcc8cd6ad33ed6c10c198e9f3ef4cade151876dc2b09f1198fc1dd4c7cb6170edaff8863a8fab4b62f)
(br 76
(pk 5 26 0x23c2faeeb390c5d1dbdffde4c26950bac94d06975b858570cf523b941aab1fa9e37)
(pk 9 31 0x56ffa246e835482fcb558d5750693f4f7191d6ef721c618ca4acfb926598aea5b8596c5568bc84c2b8f3fd1d7588fffe5047f79f371efb52e32d341986f356b946e471dc98c47fb868fc1e9c367eecb175f6ab1d0b35bff1793e47a7b5864f4ca6bfb6aad752a8d42c283590de9ef26b723bdc1b0f86310d6d590adf46731f4c66a5bcc8619b0c7dc79c6ba972980b5ccf762ab47e8f2147aae99322dc50e7c4ffbb78fb171f7fe1b6cca92c44c73efb52d965ba1b7d79c7d0647c9542e2327e63b1fa96714f97f3fab38a7d0fcf388fbd747d3e3b47bc36290d4b1310a2de6ab6fa396962fe42d78bab3f7f93e262102dc61c3b1f54b5959ab5a68f27cfc8fb0c7d8b86315cded719d6a6a394fb57507b46ad3298cd6ee323a5d5af94f2719f0dbf5b2d669b0ac8eab45cf93f3c92f6ac29f592fb6fe35419b50b5cb710b953fb42e6dff2bfb9f2facbc8867656cab583523ad794e5b2bb3ecb3b28634b90e90c3972391e5dc7d735fda6c2ac48559f2adcff27e3e15c63ae869cbee213e50be91861acfb4b89c6ac8e1aaba9f52c27cacb1dc6d71f755c5c903)))
(br 175
(br 129
(pk 7 22 0x52f10ee3b1990b5ffcd62bbfedb6d6b8774be15dfc9b4fa5f0ae258a5a9d34d9e2d9f9c5f62bab61dd2fb1536f933e1c5fd6e48cf193ff4ab15bb9198aaed3c2e96af7a4d3b721f4f8f6fb19eb6b52d)
(br 121
(pk 8 23 0x7451dfcabacc833bbb211acd4214363cda8771edcb8e335743ad324c3197d59532d6548b31486b1cd67be3f4a43bb52d1ef8c1d5acdacb1c3bafeae90d2e91124f1a94de3369a255ad7597155883b5322ba649321718047d19ca889338e4ddd49b816792ab5408bbb571a5f213b29a5c0c3708cae2e1957ed80b9d4521199e0335ca98ead35fc19b384ebc33f596aafd735eae2d6ce6f52b8cec923b2d24c6e28b16908dd0fc4ff8d60357b2d4c615912e5ff2d4447d4fb770bac642f33b27f8c42532290bb1596b1a24772f865aef64db8df590aae45289d3114dfc53951c7e652c2b032d1265d363bae9fe7d8475a89256cf19fa45fcd61af4a9ec5bfe6f1f)
(pk 9 34 0x14b7159256ba0ba54770579bb12df1caee961484786ae987ff4a8793ff8d1e495595ff6c2b8c62522ee2e494dd919f69f11d56fb57f4d8b41a8f53efbff4f2f30329fa6a6d2683f734b7ab565f5a96c559d240bb952d3eaea6caef16195e73734a96aaf225778c29f1ab13efb5784d06d7497097d71aceba9eaa5aac9356b2d0f1f14b24d5e15ece7a863659255fa4e5576e46060fb118f9c9675bdaa5495b14ac819d801b89727674da555d0031ddb7feba84cc9b1ee6572bbc66dabc895e934791c6de2c23d20bb8bec957b36dc8d35752a17b708ce488c63ed3f7655b89db59c42e14b17234aa6d6a72834eee31dff9ed3e640ae47a672c521d358a5c72a05fb5197c92b4d8ed062d5db3dca0b56a229492636fdeba59c5d2f81af596b56951da6c132f1b563aeabb3ec0c44d6aeae6e4ab39678dcb63a321e89)))
(br 129
(pk 6 22 0x35d1eba1dd7ce4297799b6e635a3a492b4bffcff2711e9e3ea052a8910dd6588fa3f494fbcdb7361e878562d)
(br 121
(pk 7 19 0x3dbfcb52b81e45e6978aacc7c7671ecdba5cf2fad8e7f8b81f1e62995154af2f22723ca756b8f6ddec55d28c77162f70652c7ac7bfab1c2f1f26c2e6b24994ad581edb2d07f1f0b9ad36239103108d48f835ff629b175f61ed1d1e1e87b1df5a248fca90bcc23171997)
(pk 9 31 0xe4d61dccffafd8be9fa8c7a9b0f61dc23b3a1591e9f69f69a5ec70e622d70f7dc80be533acd2955dee92d712b41d2ac881ff1adccd8e4735f47b05da5f79e4532944ffe2e59968f69309c645d37a2c195735742b9ec4e7fb9b53ed3e392235c91a5c8bed1bbe5a6c2f7ed1c31d0acd2f94d4bd4a9b4f9bc2e2e8464aaef74718c2e8878bcf79a4abae359d5802db6ff13afda795cd1dee7da5e9f4df09fe4ab6993ed3ee58f96c7b8e562a58ba7bcf8f5a6d6ab47c3dff888ff4af4918e5377538d9cd364925a4da4c2b8baae8e958f0462e1e90ce179953e87ca62d132dabdae63755c18ebc93726ee17da8eb32d91fc21fcdb1c3c358472cda871c05acecc687cf3c474297c0cb6235c932618d734acfb2ae7c577b131dc8e70a23a152d2557c422a5ffa3e3ec5de6061095a3d715df57b5a7cfff3c6a696f495fb70acc9b390bb85e7936e36287d3e18d162d51fb8dd1f4789)))))))
(br 113
(br 94
(br 123
(pk 8 26 0x21a3c84c9a2d1eb34113df6876592affb7238833bad358dc9f5df136dfc1a8ba3c1a8b6d5ba19fe9521dce1603486678ed6a95169edf306af21e532c86c77170b6ed94b193ff16b76ad19c2cd6d610f464ffedd2a2f26f55c18ca7edc93fc5ca5a48291a9663d210c6db2ccd5c2b70f4dd05f6718b177249f45b2e16e35656a2d0fb88de1cb32eb246a4ba91b62d0635febc2e43a7adc1a02d168f55ee8bb36f286d2a9f598d7bb92679072f5682f8ebf9c51e16016d82ff20bd78fbdd29e5adf2ad6edb0169f5d8abdba090e1c88a9221723)
(br 108
(pk 8 20 0x5e1e9d76836e91e438ba16bb881e10dda5f0b5ba5506fab5c2f6a56a382e87dbabb6156aad419696abb70986537296afb6d6bd790b2a55e3ac3bb5ed56ef301f2d78887f8ed6fa6d1f61c8717b30775d94d0687cb3af259bf06b29dd0fadd4f116e9cf5499e6d424ff7aa5e4c318fdc3f3e6f81de9c32a5f1f0b23df6dd5b9cf29ca675875b58bb8854ed23dd9cf1d766af389cf2d9210bb50088847685ce7996b37d90e4b8b49bf9525fdcf23)
(br 105
(pk 8 28 0x1e62fb2459910f3bc63593ce5e59d8ea43b8ba952f3dae6c75d4d69b377fdaef9594a9036e67b94a941daa12a78c97031b91f57f52ea5aeb9acb94bf9136ca9b69c0f2d2a56f6bb679b7cb36392f2181b522f2b75df17396fe2ca1fc82e31936bfac6d4f6e785aa16eb952ef3db6e7a481619a520f5d5026b6630fb178311594da54cf2bed562e56d7195edae3c7bb3485d1c334139e8735b85ac239e86ff27987d626f99eb54a91c4cb38f)
(br 87
(pk 8 37 0x39e10a48ee1641c94da166ea158cde0f97798bec58dd4b0fda6520d9327c0f9768b0d93d386e31aacdc2075a8b9c4ac214d65cf2d02ee7a3d6f4c639e85ac484367b6badde65bf18cb73cb56ae3fe5941ac6db614f622dd5a8b4d6b71d90ed2dc6f81d36f371b68770b171cf2d71694ab9445b70e20c5db449175a8655cdca3ad856ea98c5b0f80f92b22d2ef0a0bb9eb1ad5e6994b3b39ac9621f97b884dc6e17fb95f2d7595b96b8becfef5796b7f)
(br 99
(pk 8 26 0xf35a7d8ebba90fb2ce87c5654e5a110fd3d4bdb17d352cf3e21c70d67d7f01652cf4852bf66f594fb33e9f245ccbba81fca03e5f2207b1c1bb449a7f196b6e14e318ddb6a4be94ebfadc3f8815c58dd734792bc2fb68e6d86e2edf1b61a54aaebf9f76a227b59dcf1be0c74f39f5a0b5cf0acdd25ef9b736f9564a5adc5cd66fa561569b74e1e9bc6aa5da96ecf21f069acdd2b5239edf411334a2d4f8f)
(pk 9 35 0x53d2fbfd4e5f40e7fc19dacb5d4b7d6370694fd227b86d50e92334b94c9716ad506071bb841a2be7ece0c7a4fb24bcdb642b54fd98b3cfbfdac6ee94aabefd8b9676794fc7035ff8bb705613ba79595584dc0e6bb3836d5258e67b8788ad6b57a961617281dfebf692cb224900cb3f571d8cf585840edd5fb17da59f18b34921fa634d9962e071ab86ce258984bffe2e75875a4a3849d4aaee33d81c59cb53bf08abe726b701c35662e0bcf25fb372d4896b5a71708dec95a3ad54dab50bcf97ee1dcf03eb3ad4ef303a5f922ee51697d71b49ae5d62daa78eccf5ab5d656e8741c784933174a4a9dab17f94c8eb74fb8407588bc94c26c772a5ef327c35960b9d69954b70c79b5e7661d68307b875cd205eaf246b0e79da957b196a0b90776facd977967d61dae532aecf2afa5083547b0cfb728eb25fd29c301f598b08bb17036d4dc3eeae1b43be524cf798cca6e363a772af06ff09a5566b497167269633ec56317909867e3d695ad7b54ca377083684473ada68df50b59ca43f25669fe30b))))))
(br 90
(br 123
(pk 9 33 0x3b5bc5c1b94a6d85295cd3e61a9c0d9e602f8dbb94baa5cec87d4f87ae94e6a3ed08930d95de506d364224ede5f1f61ba61af630694b6119c31a7ca6a7215cf68dde1f658fa5379863bf8a7c390f62ad53908ecd6a5b2d3f2a72821db064f5a55f6b9dd9fee3798d54f1becf7bb2de4d2f170775d9a6869f4aafeb76585eae162d115788dbadb10b45ffb0adab716b6171a0feee6ee7d4faec02b399eafe23de16baa4c3ea2912c261fb25f02be522900b1f892f9da6c5e557a790b0ee8b5bafe4dcabdeac43f0b4da545e5ee1300acea587eeb47185a2d4f5684dac7fdba166b3515dedcd70e0fdaddb76c3b071ac4fed7d8b9060af7757aced3168058e9b21fb73ebff2de54264be4b35a7db6ad0fd81c6a17cb085a17db6c194d6b3b2c2b1f6b75fe7dba6d170fd9fe6ab98968703c13685d96cc649b95c60756aec95ba91d487dc7b2cd6ab32f8ace3b4d8e3ad711b5d54f4aabcf6dd6d88a5e2347)
(br 175
(br 202
(pk 7 27 0x73cb497b73ad77dac215b754ef71cf6591ab495971cf5f45367aeb038efb773023be0449dbd7aca0c73d6fa66d6b0e3b6ceac39e5ab729ac99eaf4fa5d3d6bf90b376ddb0a9e72cb4f99e97ae8e2a5b2ece2c2d728edfe97c0e16d3d75a6ca677cb8eb3cd096fc65754f6782d13b2831bbd9e985bb48bbf9cfc703c4bca8ccf63ac4c9581dbaa76d39e8359db)
(pk 9 30 0x538157a08bbbea008ecf6b7c7591644e16832cf4cb3bfa3c8b7591cf2d41f4b903758980ee044fbe6d0e6b11a081d16dad31c9ffdef74db4d056e42b6a0f1d7f36d5f99c5063577805a667abc762d1cb9ea583cef13d66cb4db4b8dfeda73c75e397f83854abcc76f952c6a2d5fd67febe70c62b9ac79b755f3ef3c575fd06e446ab3dc9653df6825ded27c57b71b7cd0e82b747952dde2373c0769909aca70b38ea1595dd0ba5e912ef3dd29a979370b62f8ae259ad062c2adcf1cf724be5a7735bec3684de72e95498c6bde2f2b315c5acb3ec2ee466bff2ee1639a79fe199aa0bcc5ba473d0b53dbee9887dfefbbf94f39a5e14758b82377a55378eda5bc2d2fa7d56975fdc65341ac876cf39ae8454f1d92f078ec936d9527e9d0682bf80e9f09873d26af728732c8c847da5f4adcdb4e7fdfc5cff65fb92ef641b5df2a703abbba298ece792f6edd3da9f88eb59db))
(br 157
(br 93
(pk 4 12 0x4fb6fb91f884d4b18cc735458eb0ba9e87)
(br 111
(pk 8 28 0xe2c83c791c8ffac1cc93131be360d92687d2f016c2b31bec97bf83ee384c1ec2bcd03ca20805e390dbca80797c974341831bee218c0b3f4d588fb0fbe5fd341941e174d0faef017cabb08efb5fecc4be841e5379ac5cabfec24795c9bb98847d77c1590a702edd6526478fd9fe6a6144f79a556e2637c97cd505be4a6b98fa13595da188e8f25ede7f693ed297c27b4bfd16ab9725e1c9713da5f6616550234e5f9790e4ae6c9bb200b9794d85f93bda4970da19f7c63ee083e8f505b0a94a0c0b21185211ea5205a0eeca6ff00bdf4536cafe4ff9ed17)
(pk 8 29 0x14d663c97c747919acc8f63a391e769486742639a9dfc681317f6d8963c45318cda85075a390c4d2a38fbde4d1e77c3efadf2d34092fab9f61bb73bc25cf8634be4d8fbb46aa584e1c59dce08c321fe5413ec75e90dfb115d4b411aa9ee27dc182dfbf17c576fa61908ce3d4286710d963adcbded31e6dc70ce0dd333d641975d67c78b7aeed1fb0eb473be9e3502c29c1b4f0a63b6dfcef69349da5e0f01c2160c863ad2f107758631d69784d0e4ccc618f594fbe5c01637a6408eb59fac0167ddd61329bfd065402cfa53a6e1c4be5fe52918be535bba52a77c8cfde8729ed2ec9b4205243be70dc9bed963ac67c288b7ddfc5c5fb590393fb4171b53c0d817c92e6fe95994f7300bd704cdb06b3e523c5317d31d7de2dfbd765329f6507c57ff3)))
(pk 8 34 0x758758ff950e677a183d5df1dbaf31f5a60174e759ae5c0eda2e4780f3afbc95926f37cb69acbe84dc67dd8b4a0d64cf16abd0e233953c0f593abea970c6429ea97d1c1e10b0f8ae396fa3d70d6625bfd045d363eead969f3587d43e72d6153c894e75dfc53b965f11dadc9f3776aec4b81d0ef30ac4686b73c9868eb170b447ca16d58ab16edb12114f63642de33d94e1711bfefee789f6b20fa182e8f35c165a5e9bf7))))
(br 105
(pk 0 0 0x0)
(br 82
(br 108
(pk 8 33 0x3ee5f06be476e35923f4f078ce678b442a75aa5856f32fada4323eb38739e21db96a42838857242dac0d1eb7d41f13c07d3ba2d4b3788535712d8a3721803e8bad6b659cf392d48dd807109cbece7c5a9e03e37358b84225d6dc30e40e6b4ef171e0fb1f62e6590a694a55319ca5bb56bcdbec2c42b5b17dba07398bf73dcf74994c0597d4be35c2c9733c4476535aaf9c058b4e485a4eec437f239cf10bf7171cf8718c21f1136e50795b0b4bb1da6735218c63ad919d2a69a176e1d969ac42be91ed495172b485be0ba170e42d4c95498e3c05ed616e333dca475b97d3594d0ea7b151efac5bc20b90aa5652a3d3cd4c8e2d69b17cf6ddda5b97d21489a67585ae7f785abb47d7f16b76533b62952852ffc61d86ce46303d08cee16d2385cdfaf)
(br 96
(pk 9 29 0xe7adccf2cfc41e175fb0ee1602d96871b81773d0c423ad7ec6edba6af10dac3ac54bd99e8142d8bed34da2d2e1d68f5a5f46e568e7a14316b0b39f8a1b9eb6beb6dd4bcc84f6e33586d3cb1cb5a790c1e1d83e16036a5b64339e436e59d9e5323f110c84f5568df6162588e2887ff0e59c221abf6dac5afa58e1ff2b6163acd643a72dc85b1d6fffee42c3eb69d68346e1785da94f4bff9532a0aedcd3af2395a5a17dff42d4c0162e6733180aeb6d575d3f7415ad76c0f220850b17ff1b90c4769ee370c6a5b1486df02e5ae78279edb54c1dc3cebab82d73c3145ccf69b1e9ecb2fd94fafb571ab5ee0d25eddb4db73d0e0ad5a7d97ef2db43b73d2b6253d6e46a5c817d0b1690b63a8348eb721c5c1d5c6f26432cfee2fadf708dd2d73d5f6421db92e2e6791cb7951d621131bcf53d656a2d118f)
(br 87
(pk 4 9 0x4ee8ea2eb2b3addfedb079cf39)
(br 123
(pk 8 25 0x3ed29261b56ad57655c9baefa61f44c538f0937d8692f9510ed1d897ff109b8b92a1defe12f7f4df7b72171b12edc7ce16a7903cadb5781af86215e1b26dbf75d8ed67658f482ae8d7145bffd5c0e13bffbecd6b38b864e16bbba95eb5255ae9e1f6e30b53c4c2ee5301f59d7f1796f377229711d81d5a6b8b29e7156c2e1c55cdd4f0f7890a6f09f98fb01f55c5e4c656eb8c3b6f03a2d7f09d8d4885d493d6e137c6abf8355a8fa5895a591)
(pk 9 35 0xe285b4d6608a786a2ebab6adea4e7b920913fc0f831b15ac0785e0b867721c96428e42ed31d88b6d3e9be03ea4e7b93fdc4cf590fb89be25f8632f89dab5b4e48fee2d578dc0f5753c8bba9bae2667153f14976ddc33fdb672c5ce4ca97ba163baea14b5387fd5e6a7b90be307c73d5eb533c8e175b8e7a7770ab61e596458d4a70b133fdc443e1abb667b85c6a21677068e783bfcade12bceca69eb315677ce395b91c758d5c23353ce78333ec2ca73b17f72c570abd2f6452a15fd4c73cb5a631866727fa5e2ec56d873ca585a16feaf02ca7b84e7bfeec2fe3bdb36dcf72ff70a16d31a9e842ea6c6787c42e18c0f87d70b21776bf93b8acb51fb7f94cb76df19c22e09a3aafee3b03b5bec721cf72a701f42dc44f5d9a2d0e25c17f97d7090be65fc7bdaa548e530b81be2b860dbf8893bb580fb858aa787d71ffdb2a4d47697ce36709b78261bf88e226e45a5de99beff39e1dd7f1987a07c65c2d655790b6f84ff8b7d97d2a6cec44596a9723aec590bed4aa13950ff18f4cf7d81e166f0d57687d02b519d6e8b098b54e33378edba43629dd8adb59c4475c79534b)))))
(br 178
(pk 8 28 0x1ea7add0ef3cbfd9b6c57417b83edcdae9032dcbec1f52f30ca82f0d3b80b1d84befb1ad5c9d46627ace9ea58b82165f0b89eb31d81d96fb62a08994f3ee3eb3809addcd4a9fc40be98f08f31d56ea752acc2b55ab59697ccb1bf74a97f5a8383559c155aea158352fc7df6a5b8c2c97c5990a2946c5734d4baffc2ab90f1efb6e88f966ba3f481fdd671f7c54f52c47fcbfaad0ca5b75564384c88d5ac0b835364703aae5842b4ab6a3d32c2c8ea029ff3db2c6a19e15bafb1f7730cdb77d13d7041702d4bef2ac43056052cb59f784dfe47b84f7b347d2a874b95707df6658faa5a0ad5fe8fbf9bef185843cbf0b712199e97a9ecb4152c3607d255ee88b7c7bbbf2c4af4a9e53ece59f8ce33b47b69971f315acdf3bfff9477aa45c7d2188977c54b5969afe9b559edcf)
(pk 9 32 0x3685d6be7888eb0165486776e7874dc71cfad0e7b9214b14de47a72ee0facf6d2f9b70e5d4b3e21d7c24715cde6f8a9ff2cf8b8cf6b75973c9e4886a3af48e7c3a0f9523d5f6955934d6291c4ec453d6fdfe61cb9e22da3ad0cb3c7842eddfc06b956e95db0b2f084d4eb20cae57da6dc68f2fa6facf62df479f6e970652fae137d674db8c2f38672acc8ea8ef30dad36f537305c0bf71de79ea77d8eba93ddbc44df016779f6e7a3c54ed8ac2287bf8e7e28c63ecdf53ce7a0fa968f4be431d6224b2cd664291dacbb7fec53262b84cde9c31beb14666f91dffb76225856071101df66da09e9633ee0f88f5dd1e71722ff663ad0a03a1bcd2e97f74ff38bec4b0ad2fa1c3394eb3696d5681c26173579ae6df4e1874b8672b84b83ee3ee0fbc33bd0a0ac4ba580e97d0e173ed386b3c52c55a4bc5779fba9e4285dbcf3c631b42e13215f697787851ef66f31d71e52c6a97415fd2ab2b76385c9dca592dbe83e2b8eb43858df3becce103abdf7560ae18ea58a25a1672a1e6cd6222ab1d6d638d9a09626a872c423d9a0df6b54bc2cab8edbe8560d59d8acb43eff4784de190cdf4158d8ef32152f4e21f95aca7b6f74d302c2d4a911f7571f))))))
(br 111
(br 157
(br 97
(pk 9 25 0x7d21f591cab597c79173e58d65b56e83a3078a5a35d9648eb753e634183d8529524d71684972c63353db91c1eb52d99185920a492b51ba2dca0707b6f988e9f79a3d64a55a8aecf0424c5c16f1973e8524a3c1eb2b3296c6b1238aeda7a49ef558fb478c9d106073ac337cb76986dfe59d1ec98fb5b24987062bb62b5214f5a085653f7a8c3aa718c5d4318c3b3256aa569f9962422de496e853cbec0e5295c4306195903b0ad30f8b1c7be724f991fbae2c6399624f1ccb4e49256c8cbbe9de32c4cd753e3a3f256a995a6df2ecbab0d8e6bec2190caa5232925be41beda67a6ba0c854ab15ab4e523fccd8ce31f5420beae8ce9e69cc305dcb7bec19be9ead4c7f30574a3eb92d35d664d47751265fb2058b6f0c8f8ac961529bd047af0df624fbc15bbeac5b2394c851e3a1377c99f679bc0eaeeb29ae0f330f8b749c90acc9a8c3b9af020ef2921f6784cb284eff30f56768db2630f7bfc32491c6eb2a8c856fa15986dd35063d0996d5dc87e0fa5f6f87a436a491996fdf3e30e3c7d27efe4d)
(br 100
(pk 6 16 0x1e31975355dcd9047ec35cb099362edd341e6fc958d6a71a3d932957615b17d0eb3575854bc570683d9762ef)
(br 89
(pk 9 26 0x6fc1833893175acba52d72d58663e15ca19ed396fe4dad60cf443eef35b0ac73d4485c66a72129a1ee6448de08c76f879047b7521f34d067bc63bed44d6d0f63d02ad592296e9aaeeab62fb0a8e43eab9be2b909ae6a4be2f8fab33bc4d21648abc3e14d73726f953e83fe077825fd058e4758a0d5de1d16217fc21d676a5c9d51e4336b643d588e4da504d69ac85c8516925b9b26c2eddd0255eea07555d2f4a9f11eb7fcb24769a484d83539083c6309babc3f04e887912ce90cf54b8265777fc12e86347a1d566fe912fa7e244e0f21fc9a08e997a67cb692333cf5d62ddd8513484c89f6be395c94d481d4b9e9aaea971ff869a702c43cb4e3b8ee663ffb5d52b54a44dbe743e1d538b773ba8672271d1ca734dbe3640aeb7c89e2721f0f0ce93cea45703eb4d3e323e630e95a9fff1342f95610f9aa5af248ec30e94e64b22669da8ae5a8ac4d1ccb20b8df1953e3c9139133e591bf4f7582f0f8dfad23c3c3b7527ea4b3132c8acb161876d4ba8df9f5b135265fb1d078c3bad6a8f2d85397ecbfc8fad0e9360c05ffcff83699d5a90f1e6f88e4d0ead8562dd59874acf)
(pk 8 30 0x146dbffca83595a61709974a34294ca335895d1343b84cff0ba4d01746017850f7ccf0d0a48fb119d290c3d69a9c9eb4790eedf5fe07cf0e0f9ff670e42bb036b74390a5e4dbefac8eff72a2648437086a5eb9ad52632652183d52e35ab2d2fe535249249a2b0ddbc327c27fc909826319ffcacb8b07a1b933e1b679a2f8b54b935cab1accd72e83fc33fcb7570baa4dbc7de3849a83e42827244b249a9bd3e15b2cae384b2bc36b9e7c3c64fc59bc7a4595d6c6a2dc90685623f8cdc328e8935fbc93ca4ab94642b0f824582c27ac1d2ab))))
(br 89
(pk 8 27 0x26b5c9cdbe55fb63e74bbcdf2b55d504920ba123175cdcbb402b10774b0abb8e3fe4b8807923aa79dd1353e718b529fe179b08e1c27d722c7b577f36d48d28eda3a97c2623dad91a609ad56729b58bcc84475748a516f358a5f199b70ac5f47a5ce5765b92ef1dd310eab1bace234709aea0824726fe8bff4f9c5c9be3bc63911b3184d711183abcdf2ad5932c75d5361e7111aa4b4cf)
(br 155
(pk 5 15 0x1a6b5bbed22719a0acda6a92da3e815ad39cdbf1)
(br 92
(pk 7 23 0x29465acb232da35daf1ca5192779e70ec26e9ef12945d1c127fdad1db50fcd9ae7f994f96cbaba8db26a4a70f2fd89319921fdd71379f6172363e755cf505dad5dd755c36e9aae83cdc9afdc947efe6d18c27a46ee33c5c95ee36e3fd6ec72da3d13253e2eb965e579d)
(pk 9 35 0x1129f4932feb51a52da137f9a42fc3ca24cba504ee6196190f3654f93f1eb2138d94eb22be2e1349278b7cd2e1528c613e1f2684d2b902d77d48f3aad19a55a62d41a952eb3175853d0d64d57737aae6e1742eb7c6a33598f61c7f9366c4ee4d1bbbd67658ea6dffcaab3ece4da37ff8497287d3c89f75fecb3fccb59b596664dbc29bef3df61ccf97d7fdaa3e4593567e2359f66e392e8da26a2d56661c06ee94a268148d7fc5d4facfc21ac5d390bc952b2c04fbae3b54ac76b1ab2ce57ed3ca24dc98af1670c3ace87cfbd37f470e24d708ba491746fde134f51e49078ddae846683470bb6ab2d3169cb2a15accfb06bdd377fe4ab47ad85f58e5dd6b8731772c6e71158fb6f1aacf7f10c39674a01aad474f213f172aea18c9a1360c26f0ac9b5251eb20f63acf49f6d35a8b4e84d49978fa0f4e9badb2493ff5206ffd2bc60069747d07b8f68f4932d86e48eee8b80c935b6ddca830ea13edc6d306efe19c5cd741a5c85a6dd57bc9b8dcabfad46e15ab53cacecc75224994786d8f0254b8cfbfeb20f9b23)))))
(br 119
(br 157
(pk 9 35 0x1481ce9a7bc5d3bc747a31a1e54a693f0a7ebb4ce94e2aa9f0f91d77dbb8fa2bb4c7179ac4ef18778ecb20c9d4633077ccc53644d536794b5a0fe50e359e99d135e63ebe55ac71983cc320ed4a5976b80fb4842f8529e8601cebbd6cb324aae8f90cb601d57239d32e9eb72dc18cd9eb19a7bc5d3d55a3d7d81701cfb925b3a437cb6a556ab747ee63ae9bc5672563b2bca10790d2a1703edc7a53dab2d5719e0e9e58adaad4bcf8d38f94f927d83486b707b15574197afe394748507a0d6e5313788e3a6a70b83cbeb6a5d575fe7c97ad35cf57312cfb4162a4c39129f5772142e15a772d8756753caebfb484de21d92497db59a6427da4887e4b3c7acb55dbe20b5ae6b3213ed2a174be437ca7970aca1f4fb684743d925cd706cb4a93e2ea72274cef436d492bb9ac6ab3458f48641baac45765a9efb20d6ce8071dacb1c2e434fb5d0e759e77dbaff3611c1ceb01dcb5747d6a9e44b6385669e54ca3d1074eaba6577c4877fd54e2ec30fd258f96a5b7d394ba5b679ca3ed857996c5ee633d0c1759edf29f4a03b4ecc67cf80767a0da602dbeacc072e89f0792e5a300a5462ea7d96cf2b8b762978eb359b6fead19f0eb7ab34c87efff)
(br 127
(pk 0 0 0x0)
(br 160
(pk 9 34 0x2d42ee51e7b7f8fd1c3f1747b3dbecde8fb851fa4ff72cbcc7543c8329240b5772fa41ba9cb674d94a2e3f470fbd29b2945d655d61ae618c29a0774ace17289c47977fd1cf5d26b09dbece4d364365c93d9265f0cb0532496493f0c664f7425617821e24bfc5dc8d6722743e4959ce51ee13ec378919a5fed758a5e7b0ac4f4da8c0ec73fc9c9a8b07721e4e4847e97dc28e7b65d5a7c23c97485bea0f90a3f495751c318d51f125c5adffa4698f0bc5ace9f5583e1c4953b14de8f202c86ff6e8b89a4b831acc9d02557ca1d2f25e3d5d1ccaac847ff7b24abd2a64c8697c2b12d66173fe95c55d5d78447389fda892e43c47269190ee1069edc42b5a9c49a1744dd26f0390ece1fefb1731759c93fd6642f3578afba30dcac96697cfc8c8508e3c721e26cd8215f62eff21b8aeab38fc4d5ac5b2c8f00c72f835f6d316e56a79edd3f23eba2582f248be1375eca32b82f66cbaba79053ee566353d36691789)
(pk 8 34 0x12ea657db90f887927dde3a46b2312c31b1ce11da78d276c54bd730ac858f5ea31741de31d3d5dd2fb15b51e3bcab7872dd2ef0d574bee162b9546af5a9bd5b3e4fcd84704e53bf74979fff3741c11d95b90a089e8f08f495ce2df15dd3e2343eff27e1d5e6ff13f4710ca9c47aff14c8c4e6b03b6a560c1390a9fc487ffc318ae6fb2d6a5b03b3c579d431adc63e25fe36d5a9c60b2c74873b039ad2ae49a927daac1e17))))
(br 108
(br 133
(pk 6 16 0x214182f2fb6c5aba51addfd70d0ee42d2e936213f230b7882e5b922df086ebfb8d9887c8c0772f6419d2fe7b69b5d96170bb24eb)
(br 127
(pk 3 2 0xbf8ae8ca317)
(br 157
(pk 9 31 0x3ea1d82e0cce320f54acc2b23d1f4875a6c81f8e7a80a72d46ef929954b25251f9d8ca7d6924c73f0ad7cec28760d29016a920e3e59bbf4cfbe203a49e679fc6c9e70669fcb2d1f431a68f4943ea947c778cf93e3a936e4492fb0ba5f241d8d4b34e7d968f8b88b071c69c1ea91d8ca2e7cf38f9e78541da9c51e326185c05d149924b0d2965892648a52930df5891863277a4a798b655283b510df23f0baa67927c3b924345c7cc738d9a2d1ed2325bc198ff541669192156a1eb5fb4f215a7d12e3408b94f8fbed089264fa906a73bc5de3d6e6494f20bedf1c4ed2c931603beccb1fb20f8ac15c7d6c15b94ba1be0b8df2facf072a92fcb4f0deea2df18760449459f67a6fc7abb9e71f568a79f3767d90b2eb22bbbd66425b43087cca0e9ea713d1ebf85d5b21b56394f40a394f7aade6cd7da6b)
(br 173
(pk 5 12 0x1620fa5d952169389f9c8e4bab1bccca3e42a3b5439675e391723)
(br 175
(br 177
(pk 7 18 0xba69cb4998ea31941d5e9203e38756b2a65bd44bd2f5d724256a1d7f21492eecd5e536b1cabc0ef321492bf944bed4f6c703dd45ab92f2e34bcd86e3d17cf4f6a429549599d8c7039adc8bd3dc25b)
(pk 9 28 0x1467272748fdd61dcbac3e70ebd342b1bb1492b538fa2c6b4b12d374733fc4475426eebda8575320f2723729d78d7f216d924ca8373b59119adf22b81a5d10ad445cbedd2e8aebf9ad0ee4af9f17375e642a74acb8e4d7348bd790f2e25cb9d7b913d089f173d1730bdaa9c86cd1f126f6cb27ebb4a0381a24ded0eb2957c909d808af72163ba5a834fa1c2dbb778f52a418b94c4f579d8f71f2d694732f8f4f0bab1bcc02a5ed0736a1dd789e871cdfcdd42ab4afb325e3e2d6eec8e71c4fa5c5caf4f29caf42b2bfb2c46a657eb847a641bd96d2adae19b1cabf8ccf0ddd359a9d0697590baef0eea34ba2c2ec4b749335fcdc47e69cf9974e2fa2e9ea8b6e86da837dd539d8cf08e5ca8f77f3cc762f4f6d07a578beda88e9277892ea8ca79f7165b696dc8971d5392e2ed35fcf66e977065fe9d2eaf2cfcc83679c75ed69e9baee6dba84fdab2d622312d2eb312b6150ee253390da7bbd1653ce94f92396ebbd3f8e5b71b6b599))
(pk 8 21 0x1b4bab1ee80b30c2b4bec52f3c854b4bc5eba31f831974ae925ad12df4cbe234976ccb13f2117ae8e7c18e584224bb464259abb2477dd1b44b4e18ceb347e9494fc58e3468f219d2da8fb1d2c2f665a2c5d4f9e85791911fa7c6ef3d2567361acbaa5a3c853e722e8e0168f21740b4b1d4ecc64988eebcf5a9f6f3c654e4bb7508ba3cab885f7751135b91f6f65ad8c59f58f52a7b15c963753702c5f07ce8f2b2435df5d6e37c8b41c5d97243d22cfb56b93da3d6327558bcf3f2eb3923c171ba2e8445cc5ac472d647f0bcf12c1792cb15c770f46b72ba83dc2977994d968b71a545a935d10bcd2ab22d7183c7bc70ba2ea5b2d5d1ed9946518c85d2fc952dc67a8f63f4f))))))
(br 127
(pk 0 0 0x0)
(br 107
(br 133
(pk 8 33 0x9b6d8047d1dac4de7dd48ceb35d8ba9f0344c7274ddce5e639d7215d6555cc764ad463ea7e1f389df06a5279bbe9873c609b5f24f588f7487d461fb91720d0ca30b8edac8349936534866b6e8ec673745d4a3f2d4e89a4bd382fe66e975b60ba126f5cb143e43e22da27bcd764d32dac9797985e25afca94d72eb74b1d3833238d49524f25ef94db0aae8cedabb6e8ee0cdba6418fc45b53e5b359d0f1ca8ca5135621dbccdedb1abfe0c26d99b6b13d09a4f29df633b4cd39f1741ec19d20c650ed6dc3f2a5c8badb53719e61fa7f743fa32d05d526b51b4ca3a5b20fc5c753e135c80b57443dee358b95370e4d89b6590d05a60f2dae181ed4978bb97f97d0ff750e4ff18967f9756497a14db66598bad77f)
(br 121
(br 157
(pk 7 24 0x977787bf26f2acda3d64263ef2bc98cde627908b50bcb9e8c9be244b87bae536990cdcbcbb0ee64c6a3fa54a93641f7a18ae9e86b8c8e7db486bc185ca6a33d4f8d51ed28709a554e42d323c7d7f71)
(br 130
(pk 8 27 0x1c7ae297af665989856db38c660c0cebd2dbadb3def5770390ffe2fa11c88f58b672bffc2621073a225067b06b8abbd7b15fe4287f0c22133e864afff725df3fd1e7cd7a71bea5a27bca5e914d975df4beb2a8cf63e856723d4fabb88dff5e13434788e7f90c2b1ed7c7cef2394ca6856e352a9d06aee1972234784ec9c60751b88751eea01c325994480412cca6d561af0ac833d59b747b6ba3b8a9c474262c3cf7abbaea8fbfed4737f)
(br 78
(pk 8 22 0xbb57aff369521fb1bbe754a57cbac9919a3dc87f3f60f36f771127eaa339769b439bef3e3e5acf874336ae579e985df975fcc9be556eed319d068f1da7d4c8fb77591f56647e7c1957b9b53cf4c8fdfc3f5525d1f379f6df171cabb19afe32a41dedd78ce3329bcdc697594fda0da62e83ce5ddc3f55dd17f1757627be4c8cca6e34b88f9f8fa0f3972a7dde3abb19ed9ae7633a3c26f6296d51f3ec0e8955ce4672142e6f47)
(pk 9 30 0x1d0c89bd615fc81e48598c1a9551d7c7dbbb14af5ab5c772e1dacd46af5fdc62e52b7c3f1312e761c47c775ebfb78465d23e8652aaa3c55cc379ac90bc9d482b7f977dbb9f84d46e29fb5075af52f32990e990dca1bbcb99728ce4adf23b9555842c2063b56f840d4a0b5890a7ec93713202c86a3778567d8ecb3886fb44857574fb96bc9793f2e3b19de65321abc3c9fbe310aaa8f720c6b3470fb722e8d4e90876cd3e1ff16d80564661dd30792627866fe39a3a929b8cde871cd78ce1906abc0e873d48f1f4784cb3f7bd8743b718fb317e7d65c62ee55df37c3b7b6db947d960ec5cdf711159a3c862347db6e524d96017f8692f0b8ee9c1db9663219bef523968762d62acbc30ad366f4ba7d5724d46075df7283dc6ef2d43b322957daf71b92becc5932f63977bd57f4793e379d215e1aae8f0c6a33d63e47dd))))
(pk 9 33 0x26eb9934bac6134ba356d84d42009c7ae8162fa6d2f218e609b2a6f1d1ad7709b06f0d2909bb426a4d4a6ba99f6f90ee3e884b52684daf09a931c9687a5d0b4e85a5357a8ffea43f08ca8b4e24d1769cdb1264d09b2af0c1db5423e84d2e84ddd2195f0f8b52b087955abbd049a1344dc49e61f24d8be4ad284ddd394bc6a1dcaa3e90d77df2df0fecb4c4bb688d0e8fa8d5dd3ea772acaae95269aebd62eb2dec269eb14fb1d4d809a0d579fa8c5d1e9f63a46bd665bad316a0d4ec51aa5ffe1eda557098ea049aff658d57ac9591449bce42343eff0fce44d29a1ee075cde9f324283bc7c8fbec8fc4aaebd61345dd37f4709b1e3b10fd2ce45d1d37d648e8f691709a47f8a24445aa91d072092fef43b6a9552d25d647c976d2cfdeb726d483c857cb1431912df35b4b9426c7f11c49b853bd2ae59b09ab3538ced3211524db54171478389fef6f2250f97435a0cfd2ac284d3626b4ff864ffc7efb1beef3edfe8f432ce2aeb9a0c3e4d993ec9797c1c1e5d65e4be7dc7849ac996b84983f290eb5b9a7d1e0f29bb40fb7069d1363bcad734a6cde0eaba3e8f0b)))
(br 121
(br 104
(br 155
(pk 8 30 0x25fb242dde0e09e4d4094f651c26e385e54c7c728f952c9f4b207ef55c1f0b2cfa55dce44264f7c7d04d479487d132170f2c70bc838f83366c620e175247f0a19955320cb277cc53137fc1c935758351f14ebb986854a41d4d784952e3f0b0bccc40be47a03c94f91f47593ec855b0b778880ca8f47c1e766d058f62f0e97417e39ce991f5694e65fe7fe3918e38f8ba3a814fbe45c1947e16222e88c8faa50bfd8e19c5e7201ea7bf5cc74939416ef59d1f2d)
(br 99
(pk 8 28 0x198d5ca9614a96726a3caa73c321ddae64c1f397f05d089b5e19d35c304d8ba72ff061a5fd3eaf27b05e0b479cf4a4b417f909b641d934e78161352fa3df2351eabe8c53dd60985ebc77b654f7bfd0a13abf94b2e534aad76992654fcb772a6c895cbc4e6d929d769a8c3ba7cc7522c5d64ff0639dd477f5c307749b8cc8769c20b17452a74f87906767b12f45b94fba94fac875ed4ea36396867bc7da5e3ce79aef341a9ddea5714fb6c9aa6519fea3778a71eafe5361832ae62e1d32b35202cafdb0bb1e3b39f36134219b529cf25efe4be925f8c5dca353d839520f3ed4a29997c89c66a7215a673c67595fc73e3dc69bae88145d292f57c947)
(br 183
(pk 7 31 0x3cef534b9ea2b969efa8d66614cd4a3ea2d62a725f6da68147d7fa90165775c4d39e4ba135c5a0d039f62769afea72139e3b831911f1343426b8d4ddecc75e34d7d938c2699699cf63a9c4ee50bc760754cd94e7d476d73eaa50be339372e8f2d31980b30d09cb64b3cf9f6592b8f411a4cd6072045f7f47)
(pk 9 34 0x2982bbca874350b889e3b449357f41a3be41d32d735d1c1dd16ab84c351227b8a0d98c1e0fd9da94b3dbaf0a676a4f9b2d342c3a2e0bc783be526b844e55719f60f29a37e2564663f41afe8e4bc2c2ed354853a9af3fca659472e92eb20f3d57f41c912a1e3b71bcc4ef942d7f59badac55c3eb26a65098ae1614be2ffcaa0f41b4ce7aca3d0b119d5fdde1797c477155c45febfbc345a70de6354faccf506b0a920f69aa485cad743a3fcea3838755739e7a13483231988e119358e7fa950b318235926f29678913c775e1369c479709a0e15aa5a7c9b5edb138ce3353a5ce7f787ab2b319a9d7f218590609a47e5638eebd4ebfdd642fe43849b5e1e4f9cfd30ed5c59ebc26d757565a685d483d85c795e230e6859f6474f8bcd8954dd48bc57afa0f0ee98d5d1aeca0f492a2311c64769f1585c4a6974cadb52aaf5e8f44887482285ac3b9789c0eae84d83199374ea9395530b6985e3e2d))))
(br 122
(pk 8 25 0x598349acb41b4c5a1585d4608d98689acb7c9ff5a15c2be123aa5fb3a542f2571efeef926782b725fc1a15c78dd23b6ebd4eb2431399e8369a3c2edeb539e6e99e05646d4b5c55d4570b496779af49aede17298236a925affb9a90562399666d4de97c7d375fe2d33eccb5bf6599660a4aeb2728f2fe47b91739efb14ccf77b85363d4bec521bfc352d24e98ce815a9fe26d785c06cac1aca3ce79d)
(pk 9 31 0x1b96452648e7b70acf294be53da384d4c60d52a9c47b53d5c6ce57bbce95bf59673c847ff09b14866b59bbd4ee195255ca49b7779a6d6ac50f57433064d4be1599ed3169f63f01a57c3e8f8b42b0c67e6b19e571ffb6de1ddd518318ea1590347ea369579eaff1ec901a92658e0f7c8b5c66f5915c743b37667f82bb559acaba6bfac1fe91306463ef2bda566133d5c5e1acbec8329a5536b23b8a49579111f7fd7ac8b58e31e96c752296d8575a298563fd4f5b24743364925710bc315d76a31137ac63eacc34973d97ea42e73c32c1a068ad5db3967cc652ffc5a431ee542d17c94ca0d63e9b0bcbea512f8ac5385f9618c64ecc347b0d72d3618dae97716ebea64cf497531272d4b59d1aca3c0d173f0e1925f42fad1679217bfc7ade83e9952fb89930ad4657bf854f15777f9bcc5569eaffef159260f94bb282b3d43e0b86817926a974ca4295fb21a3ce789a7db9)))
(br 133
(pk 7 21 0x2d0bacea30d0cff2874bc815fe941e77dfb20979294882e0759a197f41da80e7497ad5f654ad52f59cff5316a06dcb54bc7d0cdfcbfeeb5cbf915fb03aa5062d5b1536add52bfd0e92db0097f0f2ff04ff4319adc7d29cd97fb2597b)
(pk 9 34 0x10c0ef255e97d674b080b04ae4eeedb0a8f249268d5d35966ce8ea58e37d9ae904ffe8f22f94a84ef66e89d8605f31d1e5e3fc9e1c4ac5e35d65751aa5ea586363a3e0878442f3d1f24e17cd81dc2f5907939eee6416dd9bcf01603e97d5dd65bacb2181ca6aee91152d5a658599dd46ffd2d330cddce4c6aa7b3119205d8e0d57c152dfb5a9256af3c567f9e82f0e6634bd8f36538c6957c902b2f6641683bed92a5ad8922f05e75b506d302f336a5b639291685682cb7fb4d6b6e690f1f63ff6c11ea6c5c2ecb7b445c60f0be4ad55bba5fdb60762ab4bea0d96bab1cb611b75a96be194a2e19b4f746320b5849533c657d11d6d507d8a0befedb56a5ebb41eb82eff6ed79bb66a497c43afa3774a4a1ea45c17474798a57f59d0e9244b6e40bc17c088f82a5a1c0e43911e91e31a5e8edd1522fd7bfac9bc3ff4b85366d2736d7afdace6dc3ecb19348bc15d4dfc1799e481ac1d2874911720bfbc179d0eb3f944a9665775b32af2cb3924dba4aca6afb77095edb0efa449dd92b52ad519aeb7b536dfc01e51f4126cd1f4b2c7a6f1f5f59cb14865b43a5546a963878af28e9563f196a69bf8fad719a796d709cab4b643549388ee5b24d)))))))))))
(br 133
(br 127
(br 164
(pk 8 29 0x6e8eccb94d80fb147e532aacdf2ef06a771748fab1c8852d679b8cd3615bb8fdc9a8e7eb0caa9478a0d3ec6b22629656bab30bdeb5174dc37cb32e543997172c61ba3c5d0562df5172a88b8db5ae0777a3872d67d45d6c71d92c6ac7e2eea946bd3347edf5af56f3175c6d51e9e71b053da7d86dbbbcd9aef69d8c95c5ad06ef335acee332f90d90cb622f786e2ed53ce2e9f6660b8187d9966a03eb37d4aa8f2cc8ac51c7ddfc35995b11eacb3e28a6322e6d030e7eb4559255eb)
(br 170
(pk 8 36 0x2554c94e42515d58cc88e4d53b9fe950d16239806f4fadec2a3a558e54f542555fc8d5abda077996c9222063716539b1ad354e4f6f32d8ddf377c29b916ca64a3701e9803952da184995b17c895acc7e309dc5b3bb4c9aeb1a892e439a770f589fcca6b3a3cd88ddf2e30f1a69dd7a1512806c40e0d138ddc764138551e7d835677ca994756979931f66a39bbe43079ac7406b22ebd611dc6e42e8f4ee0d0180625ab4512ae6d427105ac5ca5c2e032aa39367b35a5c4e4402da0976da8ddc658d956af59f21e640aaed1436b98cd2a82629a69b90ca61bd5be5e7)
(br 171
(pk 7 30 0xdd1c77ff377aac05aec5d45b8daa82d5d0f5dfcd555638ba5f423765feadde3e8357aec46b372ed7adf5638e78c3755598ba0d77a9bc30f6e5e62eed97f0a94d8f2a58819464a699901c6f2fb5673ce17)
(br 159
(pk 6 29 0x6ad588aeb0e1aba61a6c5dd6b4e9dd6706ab57a82c661d97659966419172506d2624d14866b0189e79caad7)
(br 90
(pk 8 32 0xec4a9777aad7acd6433ce4b8b9b75417bd34d4daf059edf20f039972673b5aa1534ead3651bd86c9329be407cde8b5f380b77b142eb61af7aab598e8568b475681c2a499e70d89ee51d96df25dc1ce98c834d6434ef05af42a7b3ceef117cb5d7f07a28dae43676d7538584f7d5ddaa535bb8d5da1e0dc7acec503dac02433ec1b2536cb8f68a53069e7d30bf98365d2a84573c636a04399ecded579ace35d313c0cab0bb8d2ed713caa03db)
(pk 9 36 0x6fb36fb8fb296c02bd62702a5bb1a321bbc4aab2b6cc27cbeb39e72388ff588e8a1b7cc36ef12aac8ab37d6dd30c675390ec5148bbb2df5019540aab48fa62b9e72fac52d81e3a6e79dda04aa07808add31b01896d4f6f924c51f9b2d673ce9b3d8bb91df501a5caaa68b718129176d884f970c7373b7cc64e5cde15cf5660dc795f39b6c622b556a25a9d663d1bd188abeb1445ab614a626dc8f71e3701b8ea0d15409b5ba5326c827bdae321be45acfb5d2e745a9d21d3a3cd89f6ab5f3b0a38dc8fab1ac5f2dd4b98664df5a29b48b661d3b0f01cdcaf58958555ed02c728f7f0723a150dcb6bf8e64ea277d6338fab1a6d1e011cda8957af69e720b4704b4aaee5966a6416616d65cda07a68b2ab8de66472450dbeab313b149753018b8436d19c8a618ec7d7987aaca66f5d8cdde472e82e0154f8cfb54e1fb1972f94a4a62e9ec6bf1d597d0bacec51d878da1b0f1cc868107ec945dc06f313caabd77fdb))))))
(br 161
(br 135
(pk 9 29 0x27afe5324ca9976d8148d5cabdcb71a49d3ec371d15037db975ebfd3e456af104ad1ed99c161bfd64daa97d05419955c702cda3491307e74c997d59dfeba9bcfb6aaf46c596f4aa1a0cc7e6e453ecbe834857f9edaa7213492af79f58f058cbb8a546c8a337faa56484aa6b4167470ed8a84e2c1d71bfc9791379481d8b4ab352f41bbcfb0ab8d4f2eb2facaa13c717f3a8b498722ead662b71cad117c3fe827441ad3511e3d873f2b6ea0d22e8c6e9dbd0ce8a7fbec62ffd5904d73bde7791e74cd820d23df6455eca4dd778d5f583516db6b1fedb65b95c67d9160c645a421cd041a5502c0936a3372506c448a13f8854fb54acc656e7ffd61288cbc251cc9b1105628773489132a98ad641b241947fe6e35868ff3a8b35af42a70cbcfb59598ca0bbd6743a48151e0da25d)
(br 119
(br 117
(br 159
(pk 7 16 0x4945c39ffde3b062d669090f44831fdebfc8b4db61bf03bc38ed2d68ffa5da30ab35af7af5f581907566d7dab40e4a95366a8f412b6fc949d0ec3e41b38749c2ed1aac8985117fb856a3f089d0ecd94dc94a035f8737ca7721d2e03ff17)
(br 163
(pk 7 22 0x1068a4b5d525377a8d567d9261d672792536cd4eee11cc35bf95a7e9b0613644eaf61f1de4f51aea3f4eeab9b8756adabf23c7ed160120cd62451bbe09cbba72c7876ae6ec59a6afda0c7d8ba6a5fc46d93ac64243c917717439afeddebc8929eb0ea089c678b09f45f5b5dde45da94c2b721d1ab69b4047344c2de90f292b8da662e9b72eb303)
(br 175
(pk 8 23 0x4f908dd6319ac47e5ea1c8b73c25f49f42b343d1ad9a6c5d13471c1515fb62a0cfbbf28eac6194d4ee0654f908e7144e66828715ce8e13ec174ba144b215594f0e174846305dfe5a55a9ace2e4c389af261cc85514941124d47e06159c493c23f720ac4d0ba04a77500c343d397daac873ecdc4b5182bbf20ad46a1cd6213e6e240343e8755a8d3b8e89c3d372e866db00ab78cdd0b86de1d852eb55fb43ee3a8ba9217068184fab2d65e6e939f6829b39ffef)
(pk 8 19 0xc73942b55df5fd0e81a2d7146fdc673a643c1a770c294d8bee52f5ad88e6393876c85439176a51ceffe5296344e18371391854302510d387c30328906065d1b70643ba2c71ce502d324a8a0cb1215cac6db715de145340cf8e77481bf2d384e133394fd4e1cc7de2af546373917185db05efc06875136c2f24dd9dcb1b941d58be5a098c2e72ed80cb9f56b0d89cb4a858e7172a9f4c5d10b4ed4d7bbe5893e4f9738a889e8f811e4ec57e5fd1da1b9c8fb92a61773449dac74d94d13439b8afcb406beb3e62f894d8a37668b842747aff068d4ffa2d76680fa4c9f04f9fb134e49a6663528ed23f5c84ffbf613cba211cc2d1700bcd8709aad2fa8f71599a6853befc877239bd0f4e4858b22e48a522c5aba327))))
(pk 9 26 0xf81ca603379f6ef3d42e0bc19aa87ff23c7abd912542ebbe1dcf529a045a83a35fc81b39265d1f9b41c246897654350ba5444ef877b15c2304d51b7464eacaa7769afdba1772b68f417e2711dc0e499397a0a47dfd5a175040b6721c17a543ea754acee5419263df7b55ae21ded4a3f55cdf499521cf50ee835fc0f448f978155a4a91973a27c38f8565db09f1f4687027bb0e6876bcfafee283b524e690e2f7a22ef459854f8f6174aa0b155a87926f8fcd564d751a8aef2e44bfc79aa07568cc6b7a74e3158256ce232ead1fb34dec503a7d3c9935d46a6f9d7d842aa57ab562cb94e84b5052f6e60bc1668d5aa952f7840d56e403e70bd8d55ac52fc3a9eaddc89c73edc603598fd2919a08ce268f611f46483a9ea53d5a0497727b089c9b93d70ba398065512e504f2bf2a91ed2f7d45717402a905719d15bb6e345b5d9a0343a04e273241a47d19fe021dbf1744dbd1ec1fa54f6e5522b9d40bfc6a9d6da4a2c5dbd23ecc063ddf956bf00a5547570ef78f64d5366c0ecfb885d363308577cf9eb8c138564f7f9f90b35ca1c1a01134445d37))
(br 107
(br 175
(pk 9 28 0x984f727e155f84f6a9b1342697427a0cadb11d25e0cad3f0d65f29ec6ddc9e52e690b927fc994bfe7da09640407f54396daceab78dddc8b84a5396a53f196ec06dd2784fd709f2c228e0ec9045d14db13b6d589e176d8fdc90494bb9b095ea25acc45269bc1368dac12b937a6d03c67d88a2a51ff9c3561ca28959a7daad660cd52eb7406a607f46269b14ee6d5baab5985c25268d6740664204cc25db7facc737e151356a41228b9048a0239bd20403374612d5825a31901a5f1ea24fb2e8edd439c51e19768a9f0ee03e0159d1ac90a26a966fb28e6ad96595ac97f1ad4ab2e80dba9b43fc48935aac7f0e2ae0b9082e8ab14bdcbfcd65950494ff2e9974536b5a302e258297d06156bb6c7a7d81f095640425ad1ae1c176f1a8692e1700e0d00eaee44b5d417b2a3451e8fc83e11cc48e49d66269ac173a13c4ea261b5dcafaabaf9588e92ed76a05ccd546fa0397e302e33453580912a2a3019748319cda1c4d82d3d1759642c3c48348a9780c45a328d06e403ab093e0d6b28d1273570e67c1a131d4197c4287b120d41d691244b6e773ecfc27a882ea64d2507e6bab9ca1c03dbabef)
(pk 8 22 0x1c9a8ba289b651eb74065571a1ec8a3b2c280406dd5df7cc4957334d8bad74f88dfacdc2ad5a8449a6b174650e2144d0b8cd0ff2ff04f64a322ad2c9f85d0d0361c934f8c8986afb2504f65bc8369b5d4536e11c42f2ea35795df598baad7ca1ec80a44c1b2c07d62418693f5a873e6d42e324a2a934e355c1ad7de5f866e35ab91389baa02bbed10295bca114daae43eb3027a1375487029f70489c520dea72ff21c5c64e8e425890b80d7ad57fd58a38101b47ca875940d3f41cbacc4d094ba15110942a3d4085fe46b176ae51b792e740d174d44b86de85dabb251bbccc55d9d513ed))
(br 159
(br 113
(pk 7 32 0xd4be19226627b2d6ab31584f7ca9b1afd8977da4c1839d90fb93f58fbab84566a611825394d245c4bee44d099f86a9218dac2b1b3833230f82ec8f7c912c4d1fd695bfe4a6f1eb8a155f97faa4dde84ab18f4844b37d3e82ad448fdfebf5989b0eab)
(br 104
(pk 6 25 0x1147ad5633a45c16a30eeef52b77479ee9c27b540d89365a3385b3e49d70ea1096095356e4a6b31345d0e8ae9b51bbc4d41bf)
(br 108
(pk 5 12 0x51175f5b35670cde8b4a63d28efc4a6ab146fbd7fc185d89)
(br 75
(pk 6 26 0x8aa3d57931391e3fadbd72418988a1a2589a8b0ad663d25e7c13c2c23d1106a2c2e83726f01f2f53f2f877bf04ea372b98e6fc407924dc287901f6b2b609f68959cbd9253779c25d)
(pk 9 30 0x2fdfeb2b7d2150f84c647fd6a0c3bca42b3693cff7d8764927eb1f65a5c3490d0fcd6a61ad181a8a4a4b8a9ec0aa6eb4b16d9e785c0af9b1e8120cbb9a93d65ddaa0f9b7be936270b9ac2b1f9682f245493f5056135d1b7d0ac7a137d47f2e1bf5a742b800f34602df5bb6ba0fcfde86b099a9e5d3297e6a7abfd2fb85262c3f49fac15a0c8fb15a9266c845fa3ef4856b2e5ed2dae37d472f9473e154522a4aca3d6ef4613d3eb2a15f5a28b9472fb6c83a26d7d9b7fc7e49e122c4ca27445c4cd94b216d43ac2bfc2b19d7a41df8b5f5d9d0f86692dab53d4199dc284c5716a1f7d6158357b5a7d6a2dde95ae4a3681b6a3ef6d0fa524aa309a3dc2bf2ce2a6f2251b859a42ad5fad5ae3a8f110253b167b66a3df7043eefc8a0689a9b90fb2982e7d9464186df967137241d908ff84de1479ad5a4a4e95dcfb5f53b929efbc7da0a773d94c4d0968d242a22b59748324b2ccd494bebf72553a09f3f4632c6bbd832aac89c35d3184c6f9279473e65d5df580fa4a294e5d0e51502a5a7dfeab8688372ff892993e0d474bbcd4fb906877591527feaab91f7ee157524577fd697ebd82efd5)))))
(pk 8 21 0x429288925036a06136bb773dc4aae43ebafbc455ad18f6519790747b542229f2c7edb29f55532e459a9971e2299954e84f5cd02032f2498cd06f6cd43a482eef77ecaa25bd2a4e37eab43b9eb278d5250fb777d573438948a6f505a52b52afd63d5f5877419065e48707548996252e67b445a1f2522db42b6b8fe2546d50a9477a8fad1ec1d7bcb03894b5ad55b54d3bd4393952744acd43cba25061d64cbaeea6f1a9468c44a9d57d65fdea3c8373d6f655b28b6dedbeb0329ef53e408ee6ddfc931eefcbd87972e67aafde5954878245a7d0e93f50b93e3b46a496f1f549b6a52db413317af6da4eb50d)))))
(br 112
(pk 9 31 0xd5da8deb2f5c1208298eae30acf3b14a69ed6e26a3c0e032f5a5416add15c61ddabd66f09ebd6665ebd320c9dca2c2c4b5ca2c75e6bf9a8ba26b34957b27c5d03510140515478fadbe91b85fead66bcf951048dac97c50144dc62d1ecfc02dfd521dc931935a3d07dba833a0b56d0c6b9f13c4dca89b2d43d077f13a0b15505d889ea9358ced03cdc05e320d3e5a0cd1c1f10f9d9b41649aa4061cdbb8b41e3f5cdfee351c18dd3869fcd7200bf56bafe2d575441bb45dc06f37190d5279c82c931be6be48f1f8dc86462e9a89a28ed8b01e0a27db81edc9bf6ad6fe335b8d50625d2a03f7f3a00ead071612ee6fe2719a0cdc1acd008e4fc82f3b889a364a8b77f13c0aa971559eef5ed8e35bb912ee50d2ac745905177ac74bd7b47344f6268ba6d5bdfc8703b3aa17)
(br 171
(br 165
(pk 6 23 0xa32e80cdd3ea92aafc4a8b81ef6d90a0a241692f81aeb6fa6e8941214952cb8e90de64b84081aeb4bd7f1a82a8dc84e46f9448baa5b714e3cf6cd)
(pk 9 35 0x15670161c37a3016fc1a39e2b1356fe5fc5406b95f89741b8db9bb955227978378303374c7952509445135c635a7dc8949f13117cc6a153ed56214f79de7a13c39de357a9c483ef0337639b5f32a5a01895b6ab009acef254fafcfb2d1bd14f91308edc2dfa9bb2e3a16829b57f03370ddba1e00e56942a112709a5704b2aabb15f2bf799ac0ab3a1c740ebfb8d6e4335356086f465d03d2d04d4096869df570289e6e953d5c6c5549bd06823b447244b954bb50e3a82c0ba6413e4dde708c1184cb5c23fef0ab548726afd058ce04bb489e729bea7d94d7ca95442a0f6aca823f971b17ca6a5e8952b8d1a0b4ce225bf8464e62b746a015107829ab5212a192a72dd72b4ce3bf9dad3d803256d9aa1e4bc3ae6f371b8924ba162440cb42dd32dc9cf60a6465c97833ce2e8d5660b9a03cf537db89c1f41ed50aaac8a0d174bf820397a244e437c94d95516981cf39ee2c79daa8155bcca681b6e895289dbaa22d039edf22e8963c248e916c4d74d6295bb8c571faec0fbad52fe5d9aa525c1546953ec3a5892aff04269b90e8b7cadd70c85c6d3168dfbc89ab079c6bfd1088a9c5052a5d3ddeb))
(br 101
(br 186
(pk 9 33 0x5a82ac9cd0361f7f03bcccd05190812a8ded1fa6d5763be5e713c01768dbe79558e279513daeaee372e20c0ae596897ca5d478e1f3ce0f2ab8cbf8297f5b30b0239a523fe479f745d4da250466d407c9a92558a79de4eb5fe7429f360cf389e32bfaa4bf9b654a30632bb2ea2482cf3908f77f13c65c97f4aa985de3ab1561b3a4a8781ca6dd217189ea9195fc0a0d43289e72194dac2d889d03cf2f0513d059097fa72ff445d3a4a89f6bb473521062bed3aa96b1ed4dc6cb0e56b0679c1e3253cd068a81e79d5a92cb174a6abef15b243aa209c159a6f6b8c9267b4e1a8ad94f8e41b11072b6a7d9745b8917f2ea18ab525ff75fe72268fc8c233909ed729926b1408ddb83651052d05179c6f6afe970a88c861a854152741b57f89a219744bb98916e0a176fe53439b7771bffe4194191926d71994d6eaba916a1e1182e695697029f62e85512f9009ba465a3953a0d7f5d64bed7caac5d278d727b8c1ed66e2ad6ccd1be2111797f1681504153713835fe7fd59eef58057090d6dbb89e1b3903)
(pk 7 40 0xb66ba7d5d5fb039ade76a82d8f52bac9343a496ca6d31989c4d3ce0ce57690b9054ae22e366adc2f713d8954509a6f7ac1bb8deb3dad6fe20cb8681e519348c73560309a00c8aa44e0f95412e81e2ed1))
(pk 9 37 0x124a5aded2ea5f2fa3f234ee8b4fcd8204bb367a2dcf92e4d35b6cdcda4f210cc5d1716f2c5b7d822b75611a6c1dc6179e722557c437494dd14952b48322b30b6495a83115b009086e2e551be4f439281ca9045576bc18cebb79f6a42b30b8cc8dc6b3b8819ba0f6542f3ce557113e6c3c2e8438fdcadbb54b9ea7d5a3b659ac666e4a879b48b8dc4f390914e84a268ba9f3d4a66b212283c2e79c9c5480f6826daa9cdc7497456bb2cad0f37c45e222e32113c12d53e2790a3a350785f4c112fae5094b4844be4b3cb4d670b819268b00e1c0e179ea820f1d3ed5627713cee343067ba6eb692b94038bcb806110b7e52f4ee42499ad0e3a17548349654dd0f139e769b8d12d345692d136ad47d8aa8517119525dda817da352d6bca9b46b1636edb8b5c95458305e081d7ed1e1f72abf6b62682d9f490396c4633a0b5ca6bf626a3ec45b6df19093744de229543cb5d320c9c37ab3cee44d9752f6e7b0946e353da08ba3a17deb))))))
(br 138
(br 127
(br 117
(br 90
(pk 8 21 0x16d9e6db251d795e67c589cb2af1eb951e6792609f2f362e4b82faa064b85c2f2e323b9866d49888ea2de6af7d806537dc27b69175ea5a0f267878b119f5d1907856d505fa2f713b69992e7bea5578cd2f8ea96a67ca8a96076d19b92390b356890f89dee3ed89e4d1d1f11f1d2916dab4eff0148180193ecb2c65ee6b23de945ceb8e40faf0b93efb35002322e2788f02b2ae8cc72a389e4e19fb84f0f6bb68066fb5449c0a8cb20e7b49e6df709f8523b16160780c6c4a6ecfb531866b9ad7e681e2fa6ea8e8318d9f697d66c28ee06f543e728f14972ee02ca31041c7d8149668f55cb026fbfd12226b629cb6962366aadd74814306463031f657d3)
(br 86
(pk 6 21 0xbd652a3ebac9267bed3a338fa33299ce7d86642d4db5772ea3359675b53afce4d504d8a74c77da7942dc272a3a21d17)
(br 112
(pk 7 31 0xb3a4d1ea7b50aa66ddea83e1689408ae6425fbb14b3a19765f44e9b6dd1856cb7c86c066aa3bfc57ea9133cbbda354c86ac5afa20784dee15b6b590b4b9463319dae02d67af47ad88e51b5ebdc84772071d8351ef35da16a75919519e849d193f4e03238ca3c5c3351d62a2977f9c85d5e765f19e1725eb6724147bf)
(pk 9 26 0x1f5aed0591d0b589640f3e62f81cd3a38f9a64e6997df71464b23aab37f8f497698633265dd99e78979a57ad4d418c5f6be7c0f6d9781df4e9cb24ef5e0f0199e01ed29cf48e43ed874e178ef765805ca897c92667abdb4d50734c0caee14a5ee12ed4db64f0cc5b42ebe89ee975aaca0f219d30fb5e532cec981f7d82719c769733c51a3ac5efa651d182c50d94cd65bbf1f657d1727b8770934f5dd807f719bee8e0393d2edb18c03fbe99ab4419dbb1354076f88b84fb3935bfd3e5d86a8acd931eed53ed66c9b6cd69f530d664ca707d675e15431abfdca78a036bd05fe071147b14d60f5b10bbb11cf4cd83e994850c6531fe23eec9a96b32bc77512db6c1a0a46d3275e36741d7f91c26726fd792f04859478ea7d5171ee4b8147a9df2b2a0f80fee03b3dc2ba9beb39d219ef46221d721b0a3bb663708388bdcbe8ae17599c898d53e73b2c2b01abe5f))))
(br 113
(br 180
(pk 6 18 0x8665257a6a1ddb60535a056d7447a47298d5bb0ee0524729a04027b219f86545a6bd115fc7cd5b297c06ffe9304d7dc92b6298fdee9f1fb249559adaa54a54edd5894db67d)
(br 111
(pk 7 22 0xf699b4775f38399f485c085d3726caaf672b6d933c699943e013fdedb51c09f9a8185ed07955bba6df6b3b2daa02d8e014a5627b334ca4c49ff3ff1d3b8c3278a6816949ec8eb119950938591c6edacb1867d4a4a63eb92e1ef0ee4132b267ac78c0f4b91f743ddb07d373ecc320ddda8d3923d24d925f8c2b039ac8637326db7d45d4beb1a7)
(pk 9 25 0xd352cf952a8993e40b4a4cf0d76b8cc3097cca174b9a03ccdd962332a4bb36c964b32e8f8b817df2a54db1d1f59d5d279f22f9afa8ce59ecac4cf3e99a1759589441fa7e62074d9a662166685d457a82aecbac46664952799e930c91ce1a2dab23eaec93dd2885c4b99cddb102652e5f8c91f41d52dd112685e6b69b61e079f4c75e8d6c8b11f9943b50811ae56b4327f458e85b695ba60f2f50c2e97c7d59a703f171dc17ef0de2e67a1677e9a5f1fa9633589936a382fb62ed0b43932975a97b0a199617293af795a3198be18c66a515c2b3e9dfb63ee3ea7cd2cd754c952ced2541af26014dace4d87aca3ec2e69c6278b82ecd5311f1701ec8ee29b3cb2ad0bcc7db44fd30345d3cf02cae1f9125cf3df659299f776669f92bfe332cc2c8fd740dd90f00a656b45322063d61288de9ea84f10f6964cb2d67531bcf3d84f812c90d1e33b31be41e978b9b68bfc85d6b0a22678a6da4099d3007cd4333d65478fbc8f47d45b52a0f4703c2e67ace6b06de92e08cbca837a63ed8c9)))
(br 109
(br 111
(pk 7 24 0x2041e276d72a3ac5ba534ba9c66ebad5291752f6ea5d4e0a23d9902fb11e6dd7ad65b14aae9b6ee7b09e7bd533e166bb58472ac09b496b3d328c6be6de9afb5667da16ddc4f3599f3f6078c9e690b1333cfb69accd77ce1d72659c81fbc3cf1987a8c162c2ad2bcdb44f00926336db8d7aa74b8ee3907815de1de54337794d2f9f6d855d6d955667d)
(br 181
(pk 7 21 0x17ac872e551d1cf6a7d9acade314e1ecf35731867d1d77f94c55cd1b86e3b8595bb42e2d5af1f33c6e052995a1e859f67b6d03f342e8e34ca6c7d5a77b9c0266c2c4f11c5c3b0bb3c02c7f5c553e82e867aa7711e557ac0f516bb386e056ee5f55a47b3caa9b00a2fc63388f0bc17fc7c01cea3b2c6aa34fa9c6e67de8ef3a858140f5705d0db57ae5f)
(pk 9 27 0x14474a2d6bd65b21bfc1e289dbd28828a2d33af3e3cadb387476858cdfe5b49947bcad097ae3ea52bd68fe68cd822e72a7950b83c8625a775eb62ad5ae0735bfd4e8f8cd513927aea568ee03e17069463f7a5ea3944d685aae72751f3e13cad0f4a9261d06af5b2cb66b1abbe88142eff6f03a739a5f43bb40a678dd475a5b35ace4728e0bbc2e2623c743b0b2daf59cd10281dfea77785e2c71b94781d36c524ccf0790c0a1dc8e172e9c60747c0d3a6b0fbdebd76606b55f608fe36d3b45360de691d7ac56d8b9337bcef4f8ee99a66e1797cf30b99b0b1ed540f588ed26db03f5cad390b834c5a347d1c4751aec6b2187a941b173edb6b3ff03d676784f8789f35ca3b58a172a2b5f74e1d2e84742f342fc64083c4e4fa38c31703d9e51d9b8cd3d7175b6956f1a61fb4978b53)))
(br 101
(pk 9 28 0x197d8eebdde9729a1cd1eddc07d6a812975ae301deccd0f590ec4f2d6c95e977235ebcd4b5a594e933eb8f09ef603f7a2bc49a8e680a66f5168f8b8e51f459bc36ef19a963b2f75ec4a31ad5a7287cdeef47cfb08f3336e7a25507ca99a1747a9c86ad2e8199fb2ce4de4f92c3fb17391f0d1742e4341d32bcdc6c2a73713b8d46a64d9be071192f703d4a95f756a3ee33deef9c7c247f5cdb534fa5e3f11cd0bd8f23faebd61fb977e692bc224e5e7bda9bb74ad3ffdf4cb526f4ec5161279a533956a7d163f4bcde228fac5bad3a330a09f5fdce54b1741f5e1075fdd5a92a35a9ed7ac1e0a256bd57b8d24935abd67669a8d762e57d147076d6f737c930f36bc75cc934086b2563a7aaae820e51c7f7893f71569c9ddbf646f87ab43735fc8b293af2b6484f3d954d637e326cfaf8d3b99adf3d5571d954f632b19535dc6b29707a3c755e7b58d1165c64f4306fee8e126a67b69870c39a9cb39951639eaab9bd2f71a8c4f40a2d24862f0b)
(pk 8 33 0x2c83fb92d6ad3786cb1db5c1aa5a3c6a3d7b8f53ed67b4be9dc07ded9c76cb4a91d8ab120f3a61736d78aa933342ecb17723b8da69f5314d6cdc9fa73350c0d4579ae6b59bad52924c6bb12182e1a5b0365f13d468f3f36d9a2c0c83b6a8b9c07ef13c7af757becef0dd676b45a8dbc669bb4cb647379f69dd454ebd2e8324d93c1e2ee618392fa182704018b59df29503d1d625369a771ed5a6b35fdcdd442eaf2d8b65317434e8d3ef00e6ec513c868b69b8ccf5791d5ad7f77869dc6b8251cb06a8d1edf0b3b5a774aa963d4f9f66e0525b1f83516471d0b9bd1eef21a8ffc9b154d6abab5041e7b19397dd1633fbc49d129b8c1df2af1f8d7674a85c8ed365bfcfb930b)))))
(br 157
(pk 9 39 0x11d1677ffa8c82210cf5fae3e8cc838e02db83c09828cade5c6d058f2de54da065d5a6a4032153369e8237b54d388fda2399ff176323380b27558d850563adc4f1eebc1e034794d2f8111f4c82d3016a721986479ebbcfb7f9df734db66c52cab4d6e0570b9c5ea21ce053ec5e57d69af66b50b80e9ed5591b90420d94389dc6f912d8558d02a519a520f3d19b0414d70ec3eb17b0de24f9af0f4ae12f25e6df96536023da9fb965ce1b8199a934f2cbe54b4fbeab119c06533369fde6d36df8ae948344e7b588ce01299beb7599538db7fccda2f380bdcabff754ababb7b415a9f32a2501bfc2ecd512a8dda40ad5595b0d5b52516e261aeddebad36a935eba539d4bc7d2d8bca631c5e3a7de9b8cd7077f8d38f0ac4eda9b39dfe071d71c3e1f22f73b4c7d12bfdc44ee3548082f0f01adc8fee6fa7dcabf0bb48dd6a32b2cf)
(br 163
(br 161
(pk 8 32 0x7bbcea91a908fcf7aea37788b358e3d69a0d2f0ea2d7a88e8bc7e27accfb6aa2c8a97a8b4d7ad22f05e74de3f52c76baa888916bc7a2d66a0ce63e7bb5d9eb52f417a0c8aa356a2dde7db49cb4d9a2d3ce671e4485e3f391d6ab841c10fb8fd2f1e8b44e199117aea892f749ca8bbcd85e73859f0e3ce578be7c40c7d46f755dcaad70b48ae17df8068be3ec75aaccde8b3edde3d69a79de2211daa7ad40ebf6c2bd2040e2227326ef8f6972aa5ee6e4bce120efd52dd24ef50fa2e6c26c02c864946777a17a771e3f54b856fae9f59885145ad31d8fa8afd751145b541aef57a9fc409fba24742d3d711169a0b6acb35069b1b9c99e5d29ef70f0ccd5374ed7a6d45cad2b3698b4e306fa81cd50f47deb)
(pk 9 31 0xefba5edd90bbc3d60797035baef1eb4d52c7af17af589d360bdaeeeb687ac5ecb3551eef43e3365f14bb5d1eaf2330fda1f24c3d68b17a55967ae905e445e8bd2abf7b13a6cbd25e8bdef5990d85c416bd7bce107cf79d7ac3c36a9c8376d85e75eaa467dce1dd5a96c76077100afc2e73a3e6e1145e3a4911c11d616046d237b4ee6fb8b3417aae0e271f22faf35f8cddb74afbafc05fee1a3a22434bd065f59a3b11add2baaa20f0b96c6e9b0daf597409de79b6e9ec76435e8ba97715b85d457aec817b6add048f326dbb0b4ba73acfb82f951396d7e17514d86d7acf382379c3cae15e136df95dbbc7e3722a25466f79cb6bd66f81da4e7511757a3b5b85d1f11afdc82f57ae6bd0e3ee2317af4344b8bd1e173d0262f221b2d9ee077178d576b3236a96c0eaeafe3e05ef64e1eb51668dd36721693f5ef383e9e0a72e8bc3bc4c5e17c17c798ea771b49bea941b88087ac2eed19f70389d7e57dba6c36723b510b8dc1ebd6cf))
(br 200
(pk 0 0 0x0)
(br 121
(pk 6 27 0x1ceff3db148e3b11c947e6b51a915fbba41e8366b4d7e8f53ad4f380ce42e6d8da3e3759)
(br 184
(pk 6 25 0x3ce8b47c8117b881f7ac17b3c17cb889699edd41b35b5a673acb1cfb392296c46b35f80c36172e80bcb6a51f595eb252aebd66e5eb428f)
(br 175
(pk 9 42 0xe76ea5d8a277084d7a252db6d76d72145b5f6df22e95eda8f2ddf74dd81206bae3799fea6c5f0eabef4dd33079af366dcbc279935dec812d0e9e8dbda535765c2d6bdd9b6065dad85d3eb3273af4032526fe5ae82da536e90b6d4b8e3db76dc495ecbca9ba94e9fb8bc18e2fbb5cdba5323fba94f60302f333da94a7296995ebb69a7dca978fd03ae82db476b74aa0da40232cf5f9c8dc4f8e5041cf8cfb1bae78839b5eaef943e19e922c0494b7f70cf77448666e7b01a3bfd2a3b69abe3ecd04a8e33643604a7d8f63ee51d693581c5d0eff9bbb619b5c7acd7f836f43a6e8edabf13a5c470f3db4c47ef0bef5810e45ad76498fc8a57b350e2551add8bfc51dca7dafd06274bc7da5fecb038b502da5b39c06762575c62d24c736ee0143ed2b28ed7579f3364a41de96ce77fb3c36ef01835a69513c2fa25d8faf340b5dba375eadc06a358da82f17)
(pk 8 42 0x27df511358cd4b73b86bd655baa25b95667b5da48fdb475f223039e137c4aefd5039ed2566da3f568db0fceeabbc8bce237f8d9f61dbf2292a068f85d96328f2db4a5dc45d0bc32c9c2f6d3ce6b1e9083d652bde82d32d9cb1d1f1755e73deb021b33673b4daecb03c583c7ec7697fac466220311afd5e270bd9ebd0e85eb15a1d7ec76b713f8beb1793267b4ab48d41a8f038957e418099f717a5ba51c11ca2f88dd0d810cd69660e4a095f2468791daea3f24c4f4159c650fa54bd7c66c728a023810d04e8d675692b8df90e8b5fa567cd2e2f9016759e16751deb43e59f844f691d9f7c4475e1af7ac2b5f8977a956c2c71fa0accfb03a3d16d22322895ae3eef2f4ba036a89c2f47))))))))
(br 121
(pk 0 0 0x0)
(br 135
(br 161
(br 160
(br 123
(pk 7 25 0x5344ac29be7da0b52b745706b1c95beb3eb6538c08dc64aa548195ec0ea7b56b31acd8a017d6e7355576280566443fba9aa1a59c94a51cc279dd78e75eacd5d2563a3740a25526a6a9bb2e7b0704a876d8bb9cb9caa331e1266e81db28dece37a19973ed56d7af06a9d8ef97d51e57a56113b2bce9155d5b81df5d1)
(br 102
(pk 9 26 0x594bc76553585e1b0164ac059f39112dc77ca1c8f44b7a12d68e414c80b047f92b1c87b22282b7257627f87b3752549ac36179ca5233bd9b63344713919f74f653039be2ba0a2967481c369cb6a894644f390da0a498681114a05a4a6b185a640ab72138bd837525df458b03ee8c5ac6a9452459eb3e73947d74518b216bee996db3396ea242b1b49ad62a9fa8821b8b7fb4bdd062551c797598d5355ca88ae825519312ff9151ef70be6cdf69599a9b6257fb49b9525336f94768901be3b6479b8340e4532fdc2f1b7524b6205f532936cc84a336e7b828b312279c9ee0aa9110d8ed44df2ab4e3861d89caf7c0a4ac3b94daec734816e32bcf12dba5132b74be5c7be90149433fe12cbd0e6f9144b0d954446e02db85f025d1aa2792fff254a5ee09414ecf772e1510bcd5370b1a5d57b91af)
(br 193
(pk 8 26 0x12e4ad6e3b416599bdf59b1ced57fb4aadf6479f9aab3450bae6cbaab2296ee3b3d89e82cc967bd17a8f697d4bb297d61071e5d87117c41ec7fb9f6719f26cc90f5a00de914ddab2ca7ea923ffcb2facbda449ea929aa097876c1c33abb06d72299b25659b3548ed456e3f12d7aff379be2289402a92563b195b9be5c2e895f6d2d53ead5078208b06a2ae804a643c56222bd21c4bb61c8d946cd7a011da5e5d2cc9e12db873811ef675e55)
(pk 8 35 0x4b90905aae2d2fa9ba3ba5cf6a32563209a9556617439d040a7baf5753ef959a25f7df89264df29c295aa512498f27cfd4b438ec3963c4f73b5d65040aa9579290e1b0d128d8937ca429f217df8bfd123b548fc885d28cfc3fecebc7756214d46b828f129b85193c46eab029524a3b39c6ce50e735f17f86e88945ad72561c689747e6e27ac944f7524d89416f4a271196836b92b02fb9757555a7c7eff0d93e6e8737d1fc232551db90ec4a4ac2ec7888dc7fa400f2005a47baf5ceab48bed237e235a574439510656ba924c19670521c9c78978427991dcb9bb895fe694ac8fb31b96267211d838177dcf683214919579effe9f3dec47e870ba00d79b8e12ec784f7092f12cce57a3b2a88908fd2fa6042f0df576c412545))))
(br 163
(br 117
(pk 8 20 0x9f490eec60cf1eb1aec27af6f7736e9da65381f9b3dddea3af38a9cba4b8391e21e48fe94332e85d9782ee99dc6ed3d9826b932947338946d589af03bf2a2c4f3ec07d6341a043ca729f6c2e89b4caba29efaa6392d7a2b63deebd1b9b0260fd23d29eb407c8a09bed7aef3b14daf4dbea971e8ba92b3893ec7e695dbeb72dcd0f2071aa3c25fb9d82478e916d8426a70e6ad59c0eefe21d7daad7aa323d143a3359d17a4bd5d734a769f73dda4bacf)
(pk 9 26 0x4174f065f2dde1571aac420f19dea1c8b5e9674bfbb8d0eabdb1b77a95805a6cba4162ee8722955c3981c07c02bd3f54a5e20d3697a9493324af1c72878c8660ff74bd4b2901d7dc63d38fc5a433766195998e9709f7bee83af2fd9675e2e80474d0cefa46501d4ce3a3ca39707c094a65de9d01d0e360e43c36072562eb9d5f75208363765cf7af77868b4e83c4bb7d5e1dbd25d7acb03e1d5ea3614893e4ddeb9d75720eac6e422b953410da527dcbcc7115cf1e29e7959c362ee41871162f8ea88b1bbc9db17b965d2899c0f8f26c1ea34e949b08aacc1d564dbc7f71cc39c67575e12043275aee17d5754783d9e1044c93ee539bbb65d5c304e2c8b3a0cc1b343c8641ecf0772c7e93f536cdb51cb9722d977519ea20fef6af10cb1d971aacd12154924d67ddc0f6e8fce71aacdde924571889b7cf5954a6993edc28733c0f1eb71de9))
(br 175
(br 123
(pk 9 33 0x1442bae6a713c647a4fcd9c6e59b7a2a5ed1acc7aa6e1c229fcb1c9ceb1b356687943f053c936367d946cc645b6d5acbbd3264ac39916c30458b4fb959ab4c7543cb9ccbab0e5ce6b8b6f4ae5ed157506b19eab1168062d5753b355a9f26d149bab1172d6644419708845cdeac6831cd59932d5e6b0ae7920b0062d260cd3716364fbec1fde8b54eae8cc3f106dd14916b36f53c9c32eaeac67d94ce2e5ac0a4237628915b8b576c98536eedaccf50f271cb389934d413a2ac3dbde2b738a77659d15dc2b188aa611bac495a0f547052f4f23f4b0aea87d24b8664a316deaaf89c4e9861ebecd348b64cab7392944644f66b6c826672cb419f6115cc644f659cd78e75308c49a8cb7232c4b2e8aa22b9f6b70a9ad0e3a350710ff0a0b2288b042a3d12b2c0eb737033671a8cde784caa22af20ee7044b1167d386ab0a79326128384afb2e6075391e61d6e7e1b558547274e2f6579b8b575d5)
(br 102
(pk 8 27 0x3fc1e9145d8b5962f144b1d5e69a0bee5416db4dbfd5ac52ab48ca7e2ccd97873105a962cdd550e697a4c49969292f3746c0e42c98e4d48922f1dff04e5949c5ec49e24ac576e9a9e4833d0b5ef96fb6719770a1e53bb1c1eaf411965bfc0e44e2569b6af0d3df58dfe7fc9412281daf4a6dc1a522b62494c703494453e334bb17e6cff110f375fe252dd500d8be29b56bfce2e1418b5368792103bfc89c72d5ec7a2128bc6a95e931686543b9505b847aef15a4bebe0b5ba1d04845b44e5a40e2537)
(pk 8 24 0x4c138bdb59d1b1c7b0f20c94aa52d7ac4378794b85e648b35f6ffc739566d2f027b744132cc952e2d0da52178dd2f53a267c1cc6eb2a29f0a9edc42f87c067666e0f1ef16944865ca5dfe9b12a5fde490795f7a6d8dc942baa1293e3d0655927c6bbd213709f6b738de08cb35a2f95aee42ea24f5077fadc3625db06a5e17f096e0fac5b5bff854a323d8320b19175295285faeb2b139506a57d71cb35305f5d3ea51d8ab47e0bf4e2d4bee8739af85066f2285d4b85e41b6c94db82cdf1641ca443aa59b5734ddbd2142bc2fc5aac2aa27b4da5d7a94a5fae2d2b8e710acc6a4ad57d9661b1ec7a9de9737418d75ec5495b8af45aa0d412f5c9aa1e35abd968741395e85d7c92b1957956c5f56a83c7e97738ef371b387fc0e35abeaf6c5a1791)))
(br 129
(pk 0 0 0x0)
(br 93
(br 123
(pk 8 24 0xe153a964fab5c746070d81b9f03c11b74615905f15d46a719b8963f2bc5415b2de9f60b5651ade8fc8566745cd46ad5754e937a829786beb07eaf31474cd4602c4b09913ec0e3d59a08de1c59dc2b9afded8caea827a9935955d56a0facfc6f4228339edce27e57b912ed75baeda63f4f90de8d97a922d69adc7f461c223afbe9efae63d5746a921f96a0cb1d34143f0e0ad981e2c5ed7ac43659addf2aea5eb159426a716b279a8f)
(pk 9 27 0x2bcf71a95e1521dc2743a7ed3373347f46ab3dc746cf792670dcba1b9ce8755bdc4564979dc5dd271a704c139f3df12d254e3f4bb4cc98ba8bbd349685343bca2e69bf9191ba0b3e40523e7bd33384139283951f8c280b6158b7726e549f371daddf56bcb849963bba0be50ee42835b86e647672cdb5d4e479fbea8a4b2a5eefb2dca3f4ef7ad21581c36ef478541d972130d4ad78b4122941897f96efc505dd60ddce0168b4b908fc74bbac4e28b3258a0b1fadc8470d06f65df18928b1de10de3cbadecf76f8f7df749084c7682d4e83b20dcfad299b5deeb30e23e9c70c1948ca5bfcaefaeb25577d46ff9b558e9bba4a7d847d6c586bac972aed8a470a1dc64acf632667aa6e966912605a7c74d3c2bbe8358cb86199962f6bb5d48572a9608ca9333970deefa550e5399bd37536ddec8bdb3ae419d974b2806c9a720b832ceb974741352dcd5a1bc386fc603bcd898b5e9a4965afa3f7d52e398632d391191bb94ba82e345beb4fb858ab2a5b0aad1d19c7659734845a3fb30328370ca44235add15cdf38714ef4170f845c3c66ba54c870ce402ce1b98dc30f5ecc333ff5cc9bbbd8195af2e4b09ecfdce1b8733b1dafdb))
(br 181
(pk 7 21 0xba97acd5777a9c444c331622649f3d6dbd7698b4850e3d59d3e3f81373dd05af5c609a3e7ed24ce11f2f52aad24d8598d6692195b702b15eaeb458fd5b363dc4ebcaf35f6c660eab1738c6532ce71b99e5caeebbe7a69d0cd0fa49ceab1d43886f4377b1cf5dc42d7af1cf572bc2d82cbd9b4bd3f641ac65d4e448b4939cbc8c9fc94efb25e3e3e47cf719deaedcacf)
(pk 9 32 0x639756281729967d77596a724f6cd7c739407dd02ef1f9b756e33ec13451f75a874bd67770a9ee363c9b970d9c65d884f4833ff37d450a9bb98a76cba4219bd4137fd7acbe4dc3937b8c02679747d8dac88aceaf5f497228baab578344516156386eea719ec6fa6e261d420777cb2163823bba486e26b26f8547fb77a8f83f229ce2ea9c4dbbb94019736f8d651f03beeee536d0abd66b36703381b39bbebac8071caf6ba5d651f00a9e9f392e6b999bd652f57900abdea58963aeb247d96843a8668bd30dd2e5a958db30a26490cf1ee755e5a1c114ddba7da2d250e150653939c4ebc2eb93b64eab2af2e8cb338925ddb16bd342289875205ea2ebd74bc1d54e3f0cc33d737698b566cc2e8d9b68f57e3866337416b31e834fb1fa1d171e2e90226c749386bece2c72d16f3d245d1c3ee659bacb142a53c9db15ca3ff205861b2ce3de88f7384d66be8262e8fd660ccce8a1bdeabc9757b0a222e914fbef20f1cde0d45a4dd445abc5756a7d14b39b8f57330c3392873ec3657d58fc8b22cb86b0cf9bc79cf1f9b0cdcb0237a73967aa3d8e66155981fdc7bff9753e0d57a1d64368f9d)))))))
(br 111
(br 130
(pk 6 26 0x17639dc816bd7f0154d0ee279c76c3b5d3563c0e39c065c64c319c021dd4aaeb74a6db53b9536278cee64b9682bc70e8d8880b656333caa87bf)
(br 160
(pk 9 31 0xf3a5e6b5393adc364244e769710bd4784e439d7922e513da4e74bc4eff0d94d2aac64f84fb56372bcd2f13cf6a739ee651c779e452dc3a8b13af9d8537c8b457e5579dc524842fbd698dc5d36c9bd30dabc943527d9622af217d664ad1e0a15e01f27f5e098633945f5e9d798fa6962bd7b2e69585fb6065ae9070af3cfb12d246e2ea9f3b3e7275a245216eade5c254165b6c758e17488aa25af2ddc45f8367716f890828024e7b3ce09f5a2f05e5dbd2bdc8dc17817cf3af2dabadca7b2757f4d4fdbfc75731c865bf39c3cef3bd2729c2f4ff149694782f2e8de88924ae5369089d5e68aaedf954825d13ae14cf9ebc6992cbc03fb622afa6934d2abeb5cd0faea22e22f1476c5d4912de7ac6539f44f419ac855e6f9a7ba010165ed2c72fa41d50ca1f56ed341b4a5e27b1dccb82f3ce0bebeccc86482bf26cb99a915a5c5068be6f4271624a27823d03b4edcb7699bf5e517b1b9a65d2ad9)
(br 169
(br 107
(pk 0 0 0x0)
(br 129
(pk 0 0 0x0)
(br 122
(pk 0 0 0x0)
(br 109
(br 112
(pk 9 31 0xbab2e8ce33790b9a1308537b955f980a158680b5d3ce66831ddae6a32ed9e6d2d1beeb786b66ba5c5ad371a7accdc7175726a111b13b81734cf0f5af9dba03ed327ae086625f7fd78cda605bb0da1abbfdf59be7ab853f64ac846706a6d7584d6eae86e4ebc328e55d1a85b97bb056d538b65a1b38ccd052de090a9dfe13cb0e6bdac5b270232ecdafb9ed957111e8d61c2d0b5b6b66f81b2ee3029086d0573b215d97bb3c32111330ccd5feb989f028f575b8cbb6258d684de37f9e6d9ad7859e5f5e579ad889f798d6ec66b737b749cc752ae6dd075678cfd32ec33db15860f92e02bdfb2558d66a7d1759aac976b3b6ff41f27ead6e5b160b444841d46fff1ab8d6f96bad8e1fecf429725cb4df1608e3c39a5969732c89c9e9a64b865d897c232bbe1bcd25cdba55ceba33c5b64e8af977996c1f380a8467668b4024bd74bac791399602c1d304d642dd31616a3286f976d66b2d4e3df333d99b023eb8caf37d536b10abcbbdfaf25cb402c1d316d4e35518969dc5adf475a40f875085a737509ecdd8cd3c39771aea9b393d8cd66eda6a7b98f514e1d4cdf563a044ecf45)
(pk 9 34 0x22bcd9a79e1c65dbe27d81e7d46cd197dedd3ecdea503f19e7db896429574cb4525e64dbb24f86ee189eb6da8c7ab6298fccf56952b0a82b757564a63458b9705dd77c9330c9591d49d585f3d5d529f6531996eacb342f82ac4019e5dda2c936d7d7c24ea3265e9971a81ce100dd6b2873a25c88565b455d546b33be98cb419e6c1d5ca77c0b8d4ab742b9976216f28c6d82b992661993db175d5d07c7a669b099b75bd6212f82b86ae9ab1326379b7571be0b8fbcf7dba6e4e5c15dbd08de9746545ddcf85b9fc70f48b82426a1adff3e6f214beb865b4ee8b9f1aaaea365b88f464e7479418b79a5ce0f803ee33e3d41b341f3a94f3b77584d66fbb614910993e28d577f9eb9618cd6c70cd97cfb61232a0f913ce6c3ba45f9e7f9edd9933796d4a83ab0b1db163df76dd232cfa5f1ab61614db7f9e84c9f7d96904220acf38b48444abbbe7d167111b872f32dc82b11c7088982bc29bb450b99f497ac59a2d1a9f6cb1ef083e771a0f84eec8aa5098d852f3d468325a1d66614cb3319770c0754f8cc9c85c59a3cee55712fcb05e16d3fcde223d3912d9b06ecf4d26ccacd0e76bc131814014536d91ea5f7190d388a33b68f4e1215b79e993eb9915a59acf))
(pk 6 24 0x55d798e02ccf2ca4e07fc8b575ab4e95e277f8b5b7b54e42abac70757fabc4ebad733a1d8b539c2d62ebb6278722d16f4bdd33fecde71902ac96d1e9771)))))
(pk 9 25 0x17a2541b35af8eb98657f765fd912e1eb9e145d4bc256d8c915ae22b7e301eb2d713a5ea55cdc67b3c97e9f6ba3d4a6f5b88855257b3bb49be03c952ebb1971a5e1ed197f7a2dafd651e3367ce4ea45a769dd0ea4c2cb4c657eaf03eaf367a07dea1e48ad72fc25bd6381e37ba6f116965f10baadaf54a5e879b649c78a1359ab474978f0d7db66af5278ab46c13d24a04696f46de3cb865266f0daaeba8763d7307db84bdf91695b0aed4eb9a0c1ee1392fe3f2e08e24a1b24c5b390db2d7343ed2b2ba9be6fb7d50c8336beddeb2d46b2270d17ad22bf2f8efcf2636e137d8e4fb6c8a25232eeacb8efdb5a44dcef051e917d7358dcb6e0d97483c4af6f166f489043c04dd376ddaa3ad281079c8389b5f95598d67139c9bc5d320949d762e977c5b427cd9777300ab78c3349bea6630f4081d8ecf))))
(br 191
(pk 5 15 0x2a56e3369d511078f5c6b21790b34cf05f444d)
(br 155
(pk 7 21 0x3b3a088153ea797d0e64a26f139ecdfbc1916b344b02f7adcf746832adf86d8e09eff8b4c7bfae3219bb168966da4df0789ed351ab5259aa7bd004ba0844dbf5bb14f7deff0ab1da61b008ba0f8f039e7)
(br 171
(br 177
(pk 5 15 0xd7f31da5c93668ced569b6b4abd2aa72125)
(br 167
(pk 5 18 0x25c9a1ac7665518ec29d28771ddfa3c80b3df1692b6630e6271eee8d4c79b69db956fe7b)
(br 122
(pk 4 7 0x8b03b8aa54ea5698377f)
(br 202
(pk 8 32 0x1059911f2d2aaed2ea70da5e8f2109c2ccebdf31952c24ea5b1f5464b808db1ac5b9eb690db8914752f7a4bc78efe26e2696aec4ea5a3e86c0eef599f716871aa9d768f52bcda58fb467410eca90e9753f18732121d7f83a2cd117446abf914854a821cf4efcf6d50c7139044e3d52929277f0ed4c7d3d8dc27126c73b19c02b9c1b6dae29ba6cd53df8bfe3cab8dde971921b7)
(pk 9 34 0xda1af044aa7bf00a4b1ed229e09169db955e601eb7fbd13dfe380a026b47db9557612e9aa4359a173bf69db9697e0e153ba1bc44efe77ee233a8d3e26a4a9d5b7ad3358dedf5d954d7a90aa3c8b6ba9da66b1b03a3e7a03a7b364bde1af7b6f2a09add6d418bbdfca695169ada65e8089c0e8fb48e198e5ec14ea105bb4af329aef2f66edcec3cc8fdd1de3a8d06a56ddf98e0e5eeba9da5de0121fa88b54a5e4acde328c9b4136ea54e5b20c789619f4c94451f6d211365cf6116fc4d54b8c85c4dc6dcbaa57f69638459b4b96724dc76c9f03f7a0ea2aff0f88af34fed09feb27f8c199b71aaea797c329f55a5f3ce6569f9e17fdb37816f5c7461acbfb6c9de7c59a86fe2bf86e3c5fcec1845f371b31a62c1ab30396c7633a8fbcdb5fe083a8377f9a0b8cdc35076f67d66a34119c6eef53a3da602d06e38713497424b90aceb3135b613c3cad1)))))
(br 159
(pk 7 26 0xf03d14f39ad6344d73b0954c5d14ec657eda0c5a12dfd3c98f7a47c343a6a82a8cbc5fdbdc9901526942065e88942f420bd541632e42c2a7963a9d7ab1df85e5316a0d7f47d4a652f2257934d503da26e3b0e6b186f731388a1c4f29a0c4b7e79c2f1754a555eaff9601389e7d8ea2c87df2eda53028b506bfb8d0e66fd63174aabd0bcf38098e0f1b)
(br 164
(pk 8 27 0x411a2754f7ed25513d5a7399ef3ce0f7aa645e0bc4402a73d5feb1af4576e82fbf86cf3f1579e76da055a5513cc9ce15690da3e94a9c86bd6e85e97dd82f0f36adc94d53cee43547a555eed13a05b68f391112fa2af3da24e56313caa435edfadcb65bdfcf385e0f47cccd89a5100a0fa79114bc4b54944ec930d90dbabd0dd32830d8eca6896fce546dc0e0f0503df1a80b3da96721eb615634a566db3d12f7996ebfd7f0389a0f37)
(br 163
(pk 8 30 0x1f7377b3b803630cc09be831e9aa755d5136c757abfcba8edcd53b31d41d9343a96e4e4bf1e5569df85ee38af975e89cc854fbd51d98ea5347ae3430ce94bcbfbb29c0ec668b6bafedd016bb4fabb92c3bcb3ecdd0f3236f55be449f6cb7d6e529a0163afe3cab83f4ca7e3821d64d3c86b7a4a35417c76021e9a3b2e41fbd416e57089f1c7a63a94d47a89be44d25d041bf1be2fbd5687490a8ba7aa0c75634f2c71faa57a644180fa95ba658ae5638aee33263a9e4f52569e21d4907a1d7f397109f7a3607)
(pk 8 34 0x9b1147caa4be389d856d85e65065ebdb8a5e4dd496e6e4bb9bf8b732efd75884c4d1983d77aa29a7706744b11348689569c9cedb1fdd801d7a9299520d44bbc6faa6b97f1365d1fb732dec4125175aa6fb6d4add3d9c90afed62fe4a764daa96e737a2978e9b9ede5d16534d67b52b6c76ab29ab57f43955a6a91751f5e8dc4bfe0ffbba297b744d6990afe9494d4b7e44bfe39934c3c6dd57f8544a2f419e7af1ba9b589ece47e271ba0d1f21098544d1983d77ab4e075068f854e70964acb3d95562335d83f54cc782706f36254ba9cc319ca6a50964b5edd62db2a60ce46615229ec4d07aef56ba7782bc0376979972b840eb19acf6b35b94fbefda63353aba8fcd)))))))))
(pk 0 0 0x0)))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro c q hlo hhi h1 h2 h3 h4 hs ha
  have h5 : 14 ≤ q := hlo
  have h6 : q ≤ 15 := hhi
  clear hlo hhi
  interval_cases q
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3.result
