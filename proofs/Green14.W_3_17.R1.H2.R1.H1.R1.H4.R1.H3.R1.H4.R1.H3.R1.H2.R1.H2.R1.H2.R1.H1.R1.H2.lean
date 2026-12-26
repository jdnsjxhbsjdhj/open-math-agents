import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Kernel-checked branching certificate. The lane-parallel unit propagation checker on `Nat` bitmasks and its
soundness proof are adapted from the merged `Green14.W_3_15` certificates by Michael Siebert, to 279 cells and
17 blue terms. The reflection step (`foldM`) reverses every lane, so the equal pairs around cell 139 fold. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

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

private def cellTable : Nat := 0x1000638002a9f07be0017f000898006f9ec7acf6bd5000c43d2f41ee79e00131000418001a9e478cf2bc50004f8006dc00210efbbd0007c80001c00000edbb5001023b2ec400078ebbad0001980008400448e9ba4751d13aae84003ece7b9d0001f8007b400084e5b94731c939ae41dc71ceeb8c781c53c2e240034e00192709c1800379c06fce1b7c799bd80060c00168ddb750009e80043c000aa001e50002736ada1b66ccdbb646e1b1800341b06bcdcb5d000588005f1ac6ae000fb0003b8001b1a869cd4b4d0005c34ad21aa68cd6b446f1a1800574002dccfb3d000678003319c66cceb35000bc8003499865e001710002280081c0043a0021464991326c84003fcc7b1d0001a31ac619462e001d6629898006c98861e000ee6198532ac219660cccb050006e8002f1805fe001450004d2fabe17e5ee0019b000cb2f2bc400308bbaed000a98002840038200053000ee2e2b840009600037001048000916c5ae00019000042d2b416a59cb6acc5b9652deb217258cb9ac45d1612eab017a57cc0abc6815d8003dc00118adab5000742b2ac40010a0019c5595580022400320a9aa4551512aea84002ea001605394d80036c001220009252949296a414c51ca7a8d000bd8006294450e001d3000f380083c004009fa7d0000e8007f13c4ec9ea74501392829c4000e89ba6d000a326a9a40031a0007a4c931266981424be0016d0004c25a96400182001a1000452529412a49c95a4c4b92528a924001460005b000e4242904003888fa3d00039800754003b48da344711923a8c12245e0008f0009d8006f11444e00064449118002011043c8aa1c4590d8003ac00296001a44290921684400352000630002f20a824003f2001f040901800104003e60020b00115800888fc3ec7e9f5000161f27c0fe3dc7f9ec400f5800198f43cc819e4418f18002e8f03bc839dc430ed80053c0013a001363a8e91d6744002c600133000781ca720e638e000e1000561c2700e237c739bc3b0dd2466e15c36e00155000a81b26c4002bc6b9ad000538002f8d434e001b90002c800760d033c6899d000d619a664001e865994348c91aa6440040600026318c58000c0c430e00038308c1800738c02fe0010c2f8bd800450bc2ee0013e2e8b9800534001505b96c2e0b5800654001ce000702c8b18001f8b02bc5995d000b515a560b42ac639550005b800524003005394c2a0a58005a40039a0004d00017142504003d44f93c2889d8005009c26e001b0268998002189825c5192c290958005cc00188499250004b80015c000c200029001108008788c22e002130000d1124408a21c4690d0010810a4240041a0002a20881106404003dc3f8fc2387d11e3e4000d200107000230f23c07a1dc3d8ec240751223a4002b6000c81c8710e6380941bc548dd000da8006e86c1ae001af0007e0d23406a19e000af000720ca3206618e00165000cc8001f4001d82f8bc1805d0c22e06216e001670004a8003885815c2c8ad0009c8001bc00344298a41505180032c001642789c1404d0aa2605a12e001e9000fd8007d04811e001e011845092224003942188500079800170400fc2087d000d580071c0007600017000080721c40001e0000c0d83506e1a40000a000020c831800860300bc1985d0010b8000882c0ae0001f000090521402a09c1684c0e8258007882408c1d845000e10421003c07c1e83d0006103a0e40030e0019e068198001e4000a2001de058158001201404e001d00481102e0840031c0781c0600d03606400286000d6028098005dc001480380c020050160204a00c3680436801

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
    ClosedState (140 - 10) 279 (0x440000300000000000000000000000000000000, 0x2000a0016000000000000000000000000000000000) ∧
    ClosedState (140 - 10) 279 (0x40000300000000000000000000000000000000, 0x4a0012000000000000000000000000000000000) :=
⟨(br 138
(br 109
(br 157
(pk 8 26 0xad773165a734c9eb2629b484c93aeb4a5ba3dc35b8ab2498e32e3c3bc53243c7d042963dfcad3f0fb49677689dcc7d075a6be7cd1d375a646ac33d231093a4f98e45c5b2870ca3eeb35b5cdd0187da6654183b56e88f564ca1d93c49419ada26a28f39ba7a85d646279fedd8f30cee824e93c96c78fb0d923f27cf31471edd55bad967cc735bac85a2cd0f133920e2eecfb34953d1fb0da22ae2bacc769976959adae34232943e1117d56afb256587ef1)
(br 117
(pk 8 30 0x1fef5e6cd57c1f7f3580f237fdc83f66cf84c8a26b260eee5d6afbfc1f35f70cb0774513d4204de8bf2935c89de6cfacc8517006652367b748b2e1db0eb4ff528555aea4aa16d73f8e404ca83b71aef74d2cd3e0f80565c74b98ea27ecb106c3c242390998b9dc75bb2cd6d356c655d30d85ce7acb45b5196f11af5b579858642d355add31c97780f2d9fd9385a6b74683370d9916b40b2b5e91bcdcaef17ec95e22686abeb7872081e85ae4772a5d39b2cbb43)
(br 112
(pk 9 25 0xf33ba0fec355594af51b25e14492e411da175a2144e78b62de1a18fd948dbeea1c5115e96b312dac35e5669ab6ed9efcab4b65de49ba8a5b470cf5a5b68b72a4cc8e817c675494952edb666a5918ce577be18dd0238bb72a4b23852b5887cdbfb208f8288c1ae4629c44d528bb55984bf3a87de9fbad05fe155fbb21ce5c3931b63ead6496e2883e63ccd5b55a7f7ed0e4783e2dfedee7a0a0b1076d57b264f02c9f0d59af19718bcd78829088f130ee467ede6b310adf1b845babcf30abc512d63583e23dfb7b84dbb21dac4f42ddc2c964c5faaf50cf2aabff01ea386ca6e8690e36adf7329a226dd146bfd9567bee153cc35bac9672af623fbce8619fdf34f3233085187f77884787ce2ed15436780508a41eabc3f9655e449ac756dc3dcc8915224caf761e516ca607c529ac3185ea5d2b50deecd03db4558ab3fe49b5ba97822af0c7c5be1e845b3ccd5866b66a924b52a1d725755e4a87edc26b6509a5cc48c2316c6bd4c4ab266cb5c9fd66367ec4648faaaf06bddb52e6155a8662c96739)
(pk 9 34 0x33e3bfb95628c5b258fc315677b53d02cc9623da18c7f5f30a386776893ec94b9eb6ddf64abc05e49560a157860e2da1d8291d5787b94c3b53103fccfea18d16d8421f716e2c4235de5dc364988476ac7b58da234b394b9c2062af82210f66bbc9eb2fd95601685fbc27f6498f6b14c48b7788abd6d12b950b4c956da2945f0567cabf25b6024f4bbfdd6bc56446599196b8ee46894e4ce1cee8081a73648db291be750c838f7f88dd9fecffbc48b3d42dd6c96ea2533abeb202c7bf6523eca68085c236e1a1311feab55e7f5480cc32350ed591259a9166d779f2dd01bf6b25593ec783c29c916b5784169adae527b8eb6970ed9f1fb25d655a103ec8ab894fe723e62f8f76c1bae117e2d0b6dae7a03f72242863b1e95b6bac5bc95ae1af1cb0abd161aa1aa59e6573bcccea56eb45fee55b69a55a258bf6638a592bc584da2891c38c9b94c544468b0e24abcd57a865b7f9976a6d1f0daf751758f58c507b85d6b5c355e559fdfe35a2f91a2a1d5203ad))))
(br 123
(br 97
(pk 6 23 0x6fd5a7f6ebadb65b35a0d947dfedd019a6ab828d56517c11d72305c23838e58f64e3326dc4fcb31e3405f1c498cfe0944de21ff78f5addb65b35a1)
(br 112
(pk 9 32 0x37e75e312e282a78c793fe6fd7620766a7b7ecf97675c2eb427ea258bc4137bee7c8f76cd59ef30f9ff6e0594634c6cf7fe481a9f5a257b6d1752edfe7af756baddcff176f78e3a9ed971d6d14cd0f9dd8d5a1a4228ad96fdbc1c220e0317dc72b5e868de84bc79c7acac91ee796de682d61c76b3b9d7933df3708763ddb6e87d2e68adab5de1123b2c24ad0b8f44e8aa4add88f02dbaeb799495a1afe7f99cde29099ea2b741ae38a42213df905f2289ef66d61afdd0b638abb212dead906b46e84d9e1157689ba14dd6704cab81cca42eb44ba501cccb8503db8154604aee6a3cab02c34d60db74c5d78f9896f465d34c97fc64705c4ae5c3bddacc714c3b05c496e89a2708a1655bbcfe97569f90370844ae23d6fee9742db6b61ae4c1b04ee4bc7310b8764e68f4b6388b68e6dcac8715c65b77f13b4dc663236871482ecdeac247054ae29ee0d56dbf4533317e770ef0892cd2ad0b77a569723a0b782637eb7d56f96569e97566a9731c8e7f77b7ecb67c1732e28fb686f1ac79938f44d934b524eedd877ef85a27f0fbbd140a1fc6111af4d23)
(pk 8 29 0xb66b63ee5d7ce7d8fd2e7b86d6abeb26ff8e63cd2660d0b5576e51da8b751b45bf1a7b92051f1eaf15b0d62fa106e581a85b40fd1c104c173595dce0aeb198c20a37d17d9e8496b94165b1e1377b9ffc1a8beeb35bf8a4398715acb5902d775b1edd6d95cd60ae72d87f4d1a693372ab4495c3ee78a19c7ac6ca844f0d92c065757dfe8a0bb3d0477e722e9a393fc665b659b4527f7793807dea656a35278bf3bac96c72e722ef3d350e438c42ab612375)))
(br 95
(pk 9 31 0xf95aca1db5d8f12bc8e2e9b2cae2937b9cce8b3b95a841755e45ab58f5bb68c79aceb42ad5b9bf657fb4f4d0b7166a4587dfcb90332c668732c72c48a13759ad0e7f6ec0614ad95e59b392f192e1450b77328766233d962b0c524b63cae1fad1a9eacb2f99957f798e242cd148b3bb2b4cf4dac36e55fe6701e9a89ad21d2c858f374a596a191617378e409a61e3998f80f1fabc3f233d439493ad46c041f45a18be4f512bb9cda0f149bdba1344b1e1f3e5de4b1f82ead3998ec6dc37f91db65b35acad51557e490e8a130ec4e894b87cbb1f83e972121eb5931aac8ee724d9ac9eb98915ac9d4af1a98e7a1ae495b0e6fc2b6419ab4b29ec9dd07687198f2f9988769a8a2cc6d592d0b4b8fdd5bf3bae56c02870fbfbfc32a2b5cb6f71962cc742d2fa689d1275a110bb8ff6c0194d45ae48b9765b2142c7e97d36d4c7de43e19a685ef1)
(br 186
(br 67
(pk 8 26 0x28d8dba0909c5f28c79b6a104b0f4d4ac3334d5b2f1893f913fe058731abaa4a19087904c643a6bab13ae3c01a185cc2526130bfd521e290a50db8b75e38d6a8a294398bff9ca33fb1f578b38a7a7f22e1dc773b0c8c8bead5ab26cb0ed920baaf44adf4c6b6989757896dac313eb40b6e8f119247a668921e8669b2dffd464d5ebb1ff8417bc4af9fd0e44f521d4586108fbd6986b870b8d6c41abb02e2714acf4d21c1a6bc643e1abc3687719ad09aaf462075e686ad59b2585a68240bb12bc53188312da5d850ffc27aada32177b4d668295ad162c6461c2fccbfc4783fca83557a3843856e2355e62bc79d2b83)
(br 81
(pk 8 25 0x6b91c5976b35bb75d6a18247750d0bab274d6100ade1ccaef2af4388f4c56a18be0c5488d597a690bbd912db259f1295787b1e22f4d292dc52173dc82cfa86dd77a9719fc63b0f538eef51adaca29055b0e43b0ff988caea076ca87ad09bada6290490fba45b9368d6848e5d8eb070b34048c0998a9286d1828a46b5e54bbd3442c261b711f38da69a35155a8767d2b69badfe63922087d6746090983d6e8964a1c8e20a15bb685e0c6202035c9954ab373bab344eb565909ce53056b87ef1)
(pk 9 31 0x2f105568f444b9107c2e9ba6c7a0e2d2f1b90466aabf0ce7570cd17c69b788105c5219591d30cd17ceed341755eea75b9b71b5a64f67d0e3f06d728a5b6482e65149ad43753155ec3118781ae9b8c466d55eea9582e5714ade2cc2abc0f42c35191cda5703c6ee2fae4e17dd549351976475acc92a5b64b0d9121458f917f2d12a3218e8f2d92d3d3402abd4344a6b619b594018b231dd9687139b512c242abf9c01eca3f1d598d867ed35bfd0383c9e08bc2e256fc9747191e2f468ecb14625b77194ad96dcc3b4ccc892dee78a5d9a07e251fdaea57a366a64969509ce179264943b4135a564eb2ca34a9467e2257cab352ee17cd3b72af890163f9fe42cb636e6574486addbb1f25a1d2e4799499acebfd2b524db99003b75001cfed4b9092a34d5b908f91e64947e22563e6d18c7eaf66e4a0e534c970be25c480070f76e6cac90a715ecd07695795ad03edce579d51925b25ab157856dcc1e319b59722254fc41da270a57f92508d57957e4f386f8dcf25caf24a0455f124a83d196ed5aeb3b83cf)))
(br 193
(pk 9 36 0xcce71a1cde83824f5d4155a0f2af3ce2414ca2cd9479aac835a35596485625cccf47c3fd6b2d648e43efcf5ccc35a2150cd478eede0fb70551314891df94247f1332d5a2cd57bf31593adeadc6a6b55ffe67a25fe2649f44b0d96ab68b258a1cbb049fcf55f099ac9cf743ab4ca6f15715ccc12a187c65b99ace29ad4327eb063d13825a25d93e1f6186a8f1fad5fe1543a86e67a659c584ed5e8b1380cca0ae66ae0d595a9ea1c3ec350d166b4513b4c87abf9cc6e6609a934d57e3c5bf33290457e7aad067a4186b261d8fd868bbf0fdb47c6ab2d75a9ad0ee6641d69e6043fd30255cc7160556a2c1e8d80d48da5317c633d6482406c7b2cae357ba2d0f578e56a8a6739fcd6c31d6b5d436583d650eb51480fcc728d9bcd63520d6d163f69b0c2e318d40bc395dceb7274ffeb0d1faacee7a418135825868969de21d67f049acdb5ac3238d449053bcb93c9d31dca6d68ae2993d6191cdeff3aad9fc6a0f1f0983eaeb2cd8301966a4a98b30ca4622a75bab383e7e630b8b67202e723)
(br 88
(br 200
(pk 9 34 0x3ff4dcceb4ae426d593f9dd9acb1e20f1aabd4317e4e91dcae3b35d52e6b16c9f3123a5c5f947bcfab3609d629966b6693fdc624f9184e2cb558656d57c4662cd27b191cabdfac8756d8262c69593e89239562ae2acb35731ac8ce333a4bf3332d767f9e6d37ff50995d6e3282d9a5cb39093b1fd962411ecb001c1a048979ee8d12dbdc4fa8aafc8a56cd7f8fd6c19a6fed34cfc5a2d8a6ea9593ed17595d2bc5a02cd23aaf2ad96adc92dd122d8faafe703c0d1600c7c671910313ef71f688b594b98b3adfcda358d3df7469e44cf2e7586956135a475931a5f9c7e27e48347f9669868346be666dc6b2974c98ddd0842da13e3019a63e21dd2b588464d3337f9794f31f5ad88b161fa1e9a0f96fa6e66b2cbc79ee7b8d418d6952e6959179669aec467b9769e4716fefbf334ab3f1c931aff729999198301b4d2bd3b1fd6c5f)
(pk 9 35 0x34d0ecd6fc5b6983c07182596426d04f0ec655bcd84c2eaca30a554d03d9161dda0707cdd07997a9ef0747317e97000755e4f99990fbade655f862327b348e95a077ba5d76e66753292c6bf307895a340e9f1c935bdf8950cbd56d8de63538b094d25c4a4ca00e8ca86cd4ac9ea323b999569730b6c2c1a7e235b0c6d646e62ed2a29b7e4ebcc42de2e5db2a2b7e6b44a8d93a29e445bdda56cd40e12aca5dcb8fc6b49702611f7f88f35a1d958c41656393a6ea136b76cb1946812c4cb6f32e2a56cd1b557a38fe6e687ad1767fe5a16876fd155a0567245b88d6f9c033b830258c0c7391d57ab72505ccc12973695d9cd30a2d45979179c695c2d32639766b41659b5ee3f4b91d6a6fd6dd46ad5aea772adff146541aca652e81dbf358241f2717eea56f33011f99adfe1918caea3f35999b2d9a7338379b9da2c6b70d64e99e61ca8cbb311a7a0aac83c722d6dbb17e6b1adb46bea2ac4f86d34241ad4ab439fcc49e21418fc7180da6e6743d3407b2b4d57b34d6cb36b99e3c2ae080f69a0fdc9d29af32587ebb41647080a367bc58a6c34ac1b9665a7b9991ccbb22d1f8986072c87d970b22d0b65e9a1fd6c5f))
(pk 9 32 0x1b4ab41318343eff0cadbd56ccb558b66746f3f9e24e9bbb22db1082b6da55db915679989f27a5c3596e66dfaecff02191a306ada5d6e9f0c68fdc6fd894c31ff3fb8ecd28b99adfacc6052bad8334c0c5a7338b0b6a544912fe1e6ee360fb12ac55aec0f33a16e0d2a9d8dafb16c0c7e3c46233168b38408b7167241b2c46151b734674b9b766b4120ec9bbe6631031f9cceb41ae665255eadd38be2da8d6596272ada66242e662932d761f548b47e8b01f381aca2142c7e0272e714e48ad41c66b50c6a032d84dd5ae1ae39bd927d906c45b0b8b516e7733148fd8f671acab51988fc6b2dbb1e2a1825ee5b09baa5d09bf8be895142db6956395bb18dbcce0c8328f99b390bc916c667f1bf451391727c8e973b8d5b4b667597582e6394855b1033ad93fe3aeb4e3b5a652b3680c7e7719d3e2902c72e66b2352318c69569765bdc332df3883ff319c8f9cfa7a684eaf5c4971c8e831ab94bc98cce83e665da169e21a1a5cc79601d9048ab8a69afe2ad1597fed309e77d35c769b2d927f72a95d412d6630b96ef1)))))))
(br 131
(br 124
(br 167
(br 123
(pk 7 26 0x3d01b7619b3d2b3ec2b279bcee4b130d6feae6b9deee0d09faee75bebcb245a05c64e47fb92106b6e9edc7b463f850346f9089810a89cf662230a45eeef2de32159fcef0ddd0ccfb4b71301b7829f15cbadbb1b7ab12580ea49ea734644d51a9c8cb7adf236967abb73d9d7791ac8c4b27e71e813ad88150de20d0e5e95dcf140a2689d924fa925729)
(br 116
(pk 8 27 0xd5c992939084c8c878f5ab12a468b4e6d102d535f46d49291658724a11417c1bba25933baa7417ca4e4a05a9284f9c5a0f11566f41bce230889fde5ca84d72de4553b5625bb90742c46e8d09abe3ed6b5cb440b13aa43789f3a2c84477886f59b15388cd62a13c59a78bf8ad26e508a647d0da76e8b58829143c4a918666b570f7fc57ffc4c84af4a5a846ee4f5383c15d7c847a6b8d110c5e9de460f358a9ff9f3ff273c135e2b32be34d59dd4e1992d9e57079085553bb068d6ae8ad1529088c365e2fb0f69ccf078b49664b7a95490affc63720af3e0d94e2a3d23055dd16190367229)
(pk 8 31 0x103b96f12dca4511122ffda7c5793ddbf13ed4acee8b01b58534a16503ab8367dae55fef6fbc4fa3bc4de86fa324e0d5cf788d06dc43a207b3b71b6534c7bc28d6abc080d160f2dcb746cdb13838640a53b107a2d09078a02b5a9dca8a1d89a773941b83948d67b79a9179db3588b93c7e8b2117f6bd6ff1c8e5576d89c841e8b3fc09bc7f3d395a80c13291dc75eb94895a735f6c1415de477420f072fecb3b84dfeef1d0a54e133b8279f6ddadb883f79dfaeb502dd66b08b6c52273f1ae83af24235d0b593b9ad388c77b5e727bfc23c3d16c457f9cf43a8ca36313f07b764b458e4322dde88bcec452bc9ad5f15086dcfe8a6bc92be1bcf)))
(br 164
(pk 8 29 0x298a5d310a9f6ae2eb17ebcadcccc6a245f9539dc8b8af9dd6ed133f5c05160316f4eba73fec14b7cf93c3a7ece4d7a377c51ce131f89f15be0368a2c9ecf82ae5fb8a2eab8749f1c93c102d78b2cfe3b8477704b95960a42f600decbb2459ac9b2c05911aadd78b7b27fc2713118b79173e2ba144eef7c712b6f4a8c5ca26257fe771ab731fef67771dae4af7817f2fd863cee521335ce29bac85fe3965bd848a55bf02ade9da7188eb63deb8a2c1bef7feb7c14123df50ab957895c8ca4baca43bd9a8d963564b7ee386fdee2d388ac53e4a88c520b3f6152549d15fbdd4efbc426058280bfd165d0e8a4f8bf8f63db5dde7751b267fff29c5277e73e87472b73bc526a191c745ef0732128bacb37bd109c4f9497426cabd)
(br 160
(pk 7 29 0x14ae5e3ce7c47762f68d8de1e7da8cfe026dae874c9395b8ff7b42f43dded2bff3ec04d70f210e80672b7519cefe347f9893e05854721a8d9f6b77a6d3fa8c043b910727b34893ef7f61eb58d6fe0d94835f2049468ef2de64f196f5ef64faa9)
(br 196
(pk 6 37 0x2e9f579125ae46cfb4532095c43b09a2c1e6f1a863df96770647257148da7b5c7a8eff7df91c9e77d913bd62091b2c45b6e39b67b73375de24f86bcb1a3f8a794cb42b7)
(br 168
(pk 8 29 0x3d8f65df380c568b75ee0306516450f7179d78b582947de1098a9d745d5700fcc3ce70f634267ba113b226b0ecc5e6ddafba906dcae115e3fe7294ac99a454eb4472a7c4d1b8bf2bc91735df215729af3263ac8d40d5d0ab9476314f9ac22bc5def3770f62883179c1ccf908b999168d4a357e49e1eadd769c2d5735c75788f60f08b99a139ff6064a57135acb751c028d73a1d5490b99bbc7b7a7fd195c723d298ab277bb9dfca3bfecfd8334ebc77e7f11be6766d78ac40b6e897ee5cbd9e65a3dfd87bcccd4634e3d855e3ce2749a95825d47b5707874e66a745391ec323d292563b0e4f7161ade9745d7fff01b8abc4537123)
(br 181
(pk 8 32 0xc8e46f99b9ea4d3829ea2dba09518080c3ae70a263fe4eb6c3a036e825160b5f1abcb73301c79cf4197f876283edc36bdf28f7bc53b99baadc0dadce43a8b3580e294fca5bbb82bfdf95d5e2eb3f94e6a1ecc75ca2db4f0e4761c9b7dc39f5d452b23836f7013e26b317e4079af5cf892a36853d999bae640f1d9afca7731c9e3dff8ba757b279affb524ee1d9ca10cfa77337ec1e0c9e54e51603659fdf91a93f5dee39531ce66d60923b9591b2a9)
(br 183
(pk 4 9 0x19f8b4e54e31532b7317a1d93eeb59)
(br 156
(pk 7 29 0x2e8da53963fcc8e4f68392dbff7065feeaa9122b97980b3e8299cd7ecba148643a39739ef6e3dca7998d764659752b75b6dac92733059ee96421779f4628296ddd0a449471bf077de11689ea929752bd52b375a5647996d80b2dfb16a2cdebc4ae42c46a4f)
(pk 9 32 0x3bccb6b0e2e3fbb34192749647410fdf337a75ef415e262b727d4e799ccddee393ef71b7cc2a52e703d740f422173d7ce78239c5182ba0f06cae29a70515c5ceb341ba742d464ebf6ef689e80c1799b110ba766b2f9f22fd9f3d7bb449f77a2ede2eb8cb29eb1dfae3dd3f28092f3371dbb6fdca7a8bf725af1315395c192748efe1179c1ebc4193dd7019147a0ca5611216d296e895623d7f72bdec81e01fef14a422abca24a93e993fa56e51b4d4c56e1af5a091df91d8f7fe0e56f153cafb44c71ab7e4e816ef1cb75d66dd71175de836eaba1ce733a77ec6749d3d8baedf9f27f75b107a568b08baee662493edfb9de94825789aeef3e57141124c578ab82ed3a560f6fdd699e66d13e5deb28e02bd85d7a826eb171d71e7399878c4958a1d0a4320f6b95d45417957e5196ecfb0643bcce1602f3341993e4033945825d57895dbff7115c76d59e52f11d8c53c7bff2322adc065b5decfbd27bad043bdb)))))))))
(br 121
(br 123
(br 110
(pk 8 24 0xb62d8d4f50b0d47ebcb7ed7fa0fc693e8931dfada1f97e06b5f1c0d6dcfb6cfd2dd92dd12b2f36dae4f4863d770b63402f69dee271245ff5b389f28923b7ecd6da65c73f9dce674e2b09b920d53bcdf4ce2d731d951e86f787f67134573282d964a44a0a2487168bac4c5b42a332589344a2ee75db9e82182cbf09def2b9e9fd071222fd92cb7e8c9adeb8167d5915c4c56149bb8867f654591a7f758674f8cd70717771c67f77ea9c7af744aef25b6d8c3d4bb2d67335b0527c8c7a75e3b5)
(pk 9 29 0x18cca7a05b99adf0b43ffd1ad967735c7ffa64dccd6ca6a367e96e774631853ec86d15bf8d073ec14eeaf989e886dfb8e974b4218dad0bdf24f741d46ca827427a02e663f6eba9959ccc6333f864d3c6b5bb285ae2e398cd64f753fae27c5c77b89d9aee35bd19d95319ee59ae3f8e6376eec992c7e35ad98cd532388ee8d90c1eebacb6d978dc708ffd4b87e655de5644b92ae112cad95ee970cdae4af7e4a96d1b06bb9fdf435d5cf5c7644fb64dd67c5f97330cc4365b2d385271912b6af9fd070480b8e7a0490c6bf5b4c66bb291865b68ca8fc3f95bdca20a32bba09b10ae3066faaef3197ac1203de2cd9544a237e8577db58358a95c70ad5f798257231066144c19f5a0ee666b9b4f446c6ce5c5c7359e84c154e9cdccdd7963dc4b5bb371dfaa52e2ae0d8cac1dbf3e9e824c4144ba74e685ec7bb5046d5ccad78d963950730ac5f895b5b45eed779945dd466362893e23d6d5c446ca3d89dd127d9ed5cdad13d7b8d07b6bab8d59a71eed41b6ee3abeeb73303))
(br 116
(br 110
(pk 8 19 0x29d0b0b953f6592d717757c776b64b8e368513f1bfa6bbd09a7a633392c35ddeeca87fccc5cf333adca854e42cf58bf468eee313e7aee35847bcd70ab2a31570da3782de99529340077730d3af998a615135b34d72a5169ac21c5b94ae631304d957d1dcf4f92ba2ddccfafd34d2cb615b504ceb26827a64252dca2c2b95bf6db35de5b135c4afbd312bfccc7da73753e36fbcf57153bb9b4efe39affa3196dfa276a5723)
(br 118
(pk 5 19 0x37429892bdbc4c15f59b4c74e9d86827fa310d37cfb5be0ce0e64d4eca0589c6fe668b)
(br 157
(pk 4 7 0x28c65bd6c263d2335d94fa03)
(br 98
(pk 6 19 0x31a9c47665b7512c161d88d89e8477113b4c7d6b0b719eb09c438bebe5bfc7d5cd7ccb3e93a8589cf7f4ffc92beef6d197fbc7)
(pk 9 30 0x13c74e19816151dfdc4e15bcda6d104ba8eef437da7fe18899189cee36a2d55f8e659f694f763c88460b6f836be1182beca711b686fd7c0b5b7dae41234f91f63ee32d63f3ed5295f4ccb3f72bfca1bffe778e5a7635b3e5930ed92d742c7e7daa5624b0ac32f254e3f4adeffea52de98fbe38ef7b6a3bcd6f5a26d0d2d898c592948945a2db7b9b5398551902cfb359187e635492c6556dee3f52b8e235cff9ff6a34f1857398b6da270a65835dff465572fd3ecee62764a162363b35abbda6afa7dbc01bff18b4f4caabe4f9ab2251a0ac936b76427d89dc71edabf55221c1c0d807a65b1e85369dd520182cff422710c271604ffc7fe367cd6dee3939bec7bfa6342018d0ec4318ed4b74e7f10d7e9f9bb93d639417196c9f6882605bb89cd332ecd093be398da4e929a60902c4e7a43759ae31ffbbdb6298449ef44edfb449f7596c135f4c813c6058b3c68593139f86b3f0df718c37fc4f83a654948390cfb6234ffe2c5b6381fff885a6375c9f3330690cb7fa65869141c9e8b6dffbd087d6d11249f1ef790bf704c663db33edc74af5c4c7c93943f6b2310868331371dfa4f93359a2d5f6d67)))))
(br 157
(pk 5 18 0xf7638b5c7668bf67d32d135886230652b3eb5d2eb2a7)
(br 170
(pk 3 4 0x1ced78cda77)
(br 186
(pk 8 25 0x36bbd8e7683a2c17244c28b5efe679dc9447ce44644154bde45cc72be1371f2e9ae26478e4733974d7171d3fce958654625a3f64b8ede83a251bfdd5c2cf2ae271ddcafcf4f9245c9f378fd0716ae26b3299d8d9101049cec4df39d19eb2560a5b64b75717b8bf255a663b8f120d4293d665153808a2a7e73181a2c0a43169760971da634f45b15ca21a37a8dac2ff4f198de862ae5a95bac135c5a66b71d2b1face48f5952669ea41ad5c342b599959237c278d4ed77580b2d9106513fe02bcaa75240b2baa4435be7a4f9e779448eed71a65c76e15dd78da2cd125ae1598a5cf50b5b8a326f29dd123b8d32a16d398e63cb5c5c742122a73972c85a604ad98e2fd7175a5dc7b5)
(pk 9 32 0xc935bfc5fe316e35f38ca9a307f3255912cde4996527c1cf19e847c706a27711526bc65abd2edc76453c73da995c91bad67cac92a95a941727bfdf431f3d96d39d6447ae051ac1ff3f2b3e4f7fe31bfa7de35a1073bd1edb9f36acf9a69e093293a638763f6bf7f5a5c739ac7739cd6b9f32882e64ab9e64e2ba789fd63ffff796e843bdafcf4c5710f99e2236ae426fe33adeb8e657dc6b1a1ac2cb398828c4146bf327d947fce4f3255c6fe32a416d475655765c48cd331dbabc945bf754ba975c35abff8caf289f1a2937d048358daebca5caf6e2b85fbceb42a736ad88411eb1cf8d793aedcbb04b5dffde0bb8e6bcb04c64c4cc96b168562188f18d6b62fd6acb31b6826ee0993a0ebcf78d74e318b20e146f5704ee79ce7513cd3eb75c5c70d049dfa62a89))))))
(br 103
(br 157
(br 170
(pk 7 30 0x7ed6c9d5941c0596fc9ee4884b419668f7c91118e88c5f264bf8439d86b52e914b868f9016a4bac9d05cfb0eae9fdeedd6b9f81975b5fcc1d4b06a08d4190fd6c7612f5f9d2ce99446c057507648ba7e15392596432328ec5ba979872847905e6431676592de6978a12c86133fb2c2b6e9bd720d37c6484fb0a29)
(pk 9 33 0x25a369d8b7f60a6582bc9ee6f2582b6504c37d75928a99cfb1973ce4b7cbb523de36395ef0dea212b64265d9a567ec760a24eeba645a3f77adb751c31d79018774ee759364a563f05598e54f923bbdef645d73a9d2b7acd311e41a4333c3a1e7b8691cf52b1e4f94f05d53fec4332ad91d2eb283825324f3f8f27cf981ab6f07a9d75ff6ad895a9465070928e37d65eacf96685c19688b642c24819032baa34e17fdc5c9d33eb98e7a0d1c91f9d0b6766be490428967a0ccc8df2e25a794931ef1fb5d65b25329727b3cf6cc7c5668482638b951cad948a32b30b85116a9d74845b27f787819d105db3920f53b2c9e2d7ec960195dae90a32fdf731f2298d03c354f523250e78fa145dad896d11d21c511545dedd08948c9a645a3f20a36ba7eec8a234c4795b18b8711cab34c5ae227b874791d9ce4e8779e47078b6520eac828ffbc5f8de1af40f21b4419eb))
(br 181
(pk 9 27 0x3ceb8b4b672218ceb9d064f41e3f93b27dbe0aff078b7f6c8672864d7ef395521f90ce2e1e9fc321f90dfee7258293e0e67886ca0d23aedb14c1f6f8913ecc49d169969c21b6c427f961e4856f18b72e77b2dfe0f0529c86427d99eb6abda2827a6329dae969d8910ec675cea2c1e3f057fa89af2e57064744b0879e4265ed9fe5a3d6701b5cde1683b1b391ae739133db7642d9c8874e35cbb5b3c94ea975688b47901f8de865952a7dc1faeccafafd19a99fd043af9dcfb313d236b65a237fb912c92f3b0257c749e1f486967eabe7d93d2e5b453390b2c28190f1a8dd3789d2d4141ce4c44310879f419a739c3c8748507019c8879e3e9f63ed7cdeb263ee1fa57de1cb5cb4c56cfb5499c04bb1f874215b0f177ce9580c5bb207cec894b3e5ee0a7d0659532d176d742edce427d134ca4beb8d56cf905aef148b2b1f24ac6bae3f27c0339d8d8fc15ddb651659bc144e75db667054f20e65218c508cabd32d6f19aecbeb1bd97ee0673f99392bb9cca2443882baceb1ce0b2d3c4b6f709d415b8c8b7ce89d3edd6ee4cbae5c2d65eb8cec42d9cb7815bb4b989bc21e5e47f459390256c8e8a4202bf5d3b17eba7a73ab8874ffb)
(br 173
(pk 9 29 0x5d739bcceb9458f2666ea259c8cb96273e737c659e1d5b0644b219ae9e8380da88c8dbe0caa4ca57066ba0db94f88869628969fb065893a9dd381deb9766f7b95ffc6bb135c3215994434643c5b32a3214df215db3cc2a5ca705c62fce218ee19729affe5bb50bbd107553ca5b1e78dead9f65f07eb8727ab218a5f66be78ffd7b20fbff4914b3cbf2ca889d37acb5c7dfd9459e82ae3ed17f2e73832d11c90700aec86292dda843064de5b328e59e51595d10390ce70c9fe67067b9bdcde0320eca032bb1d0861d0f2658dfbd70879e151c838949491e4e55139c8f63524a6221ade4f790881cbb4c94cdecd238baee0a417d1cebb4e314f659ceb6064e4b5064752e0e43b920c9f75c07e499243db19feac3a3c99fae5704ce4c981cfa5386718efd777335f6c1b07a9c530a9f4067799fae7d13a0301759f141d2b138bbc1b27d03e4e32ecfb064a41f89456cc4298135d3c5a1304c280c7d770a74e2db7877e729e0715318efede9965999229a658874cd0cae8e4c9fda322582ccd6f6bbfdee29fd)
(br 123
(pk 7 20 0xf56ffdef917e45cb324903a7c7715a247ab7f10d927d4e6f4ef279e9dcc48449d71ebdff54e13dbdee6548edb64b2daf041993f1abe3953acad7adee3f3ae0854eb6229debb95c17215b67c0b)
(pk 9 31 0x1446a95b44eecb5e4849f8d6a5b3e433fee7d1e4b98fb927a4a8269f8c12bc97663971324bb07323bd5bd3e47afa1f1c7cabcda8c6ca09b263176260bada5cc909eb8c42796ee7de19367f7a2bc6743b395ebb991daf8d4e53adb2d6a017a9c6cb2b90a9c4f6c6db25ef35cff59838bb93c2b05c15ba7f817b20ebb93d498bfef7c9eac1641d44e524af22921f30ca773d31fbdeac7cdaa5cb6d72ec122a71ed9454e9f0efc61927b3c72598e876092b8a8febafd0f25d23a56cb4b93c6af73ead5fab23e31b5d58712669e247f1449d27d4ecf9f144bdcfa0cbf79608295e4c56c5f8b521b3c26d713a840a5213a52de37b19c8ba1933e5c08609259bc334a9dc276a24bf41e972fc7790c6b8aca451421344824c6fb08696ee62e8e8e419c923764092b6a34e0a5792383c12131273cb65db2614ea419594bedbd3e43b0bfcb16cfcef79b5cc4ee971fb26b239f716ad714ac922972edfa3909874960c8924e89f5b7bf28d7db68a1629b38af2b6838d47ef70b6523b278525fb26958522ffbc5b36ef272a0866ff7313db6267fbe495b3f94133bf3ca2db72e5bf71a5d64ee222d45fa893a290673e2d43221a9cd22f76dc1eb)))))
(br 116
(pk 9 35 0x3c4c0da7afaf2df89bae1d91dee395bff41472a0bd7d0df3a93da94e0b9e16af5baf7d73eaf366b907db7dee0dc509ed5fab35e573a4c0366fc5a491434962b09c467bdea378d111faf41422230d67014fa8f75d2b5ac508e48a57ab559beae437bc5a94a7c54978bc50d7acf5cae90434fcca87a12d617de99c4cd5bad729cde75f2949d49122cf1f8578ffc0f151fa34277d3ffbcffcf0a99cff3f3fd94fb02ccabb82e119f4de1f9ab3d71cef1a6f758661f44d72f3139bf5c3ff70a3bf3a4c8ece77243da57bb38917e54e654e75df6a42ff433ad5effe549689c99974fb1eb7854d593e83815dc34faa7cd1bd940b6206b7ab5cd3331223e8d1efe441277711f3c7e57f18fac4eb23ff35c3c170a816138b35cbadfaa4229dbf26668cbacfb0d679eb34ebfde6672bddfa9cc968dae4d599c2a1f5e9950ed923f17234262a45da96affef1bd9ca7d26c46be6fe4c989c7b4f9f3fc839f413f77ea0be42d9b15ce99cd5b11f53e31059190b44aee69cc0b0aae446d6172a78a7a63eb8479a1a09a39aed671c7666feb2799f38cd22e253b9998911e87f53259e47e666d538f5f4fd1132a3f6329)
(br 95
(pk 8 25 0x1ae891736b07acd3add3e43f6253afe11715646a9d3e5ba6fc95e4ce0d5135c37bcee6548a69bf62566839ddb47a466dd38e51a62a71d9bb651fdfbccc2195f6b933facf59313256b14ef6be4de8f56bb63f2d5148d4e337f469923ff70438aee626bcceea71ab695f3f9dd9ec991767dcadb597bbbd4e3b047044353a76620a7ee4f3322caf9fb249513564963553be995e70761aa73d32a6d11b76a55a9faa24e995e645e66ef169df16b3ea3fa9c5135079c9ae1b)
(br 114
(pk 4 8 0x14ad504347e6556429c6a7)
(pk 9 35 0x358f56a8d89a00e638564b6e54ee3f8d6931ed254e8a4511a9d6b9116fd4d9b5caf8eef4c7fe19fbd9e7ac98a7999b148610cee8a2a33f5cefb523318dbcf46de84e24624505ee633f72993c733acf59ee4c88623ef4171cee226db5c696adb67b2a0692a8da0eb995593e8cacee9d89dea7e6609ed446639b4fa8a268ef626bd3896feb5324fe6d0d6d54ef4fa6b9fd947f1342f394a3eb10f1ac34363f83f73b26a44e471e2d753d7d6a82519be54b145b3cca265a88fa808e30aa5d041ec7cc052eed5cacfb24d6b23f4b9957b86a9cfe1139f188c05a91bfb6d732ff9dfccf4c3262e9816d47ef7539f4ca8d7229175f3c37a6655bf2ecd6f4eed3889c5bfe5bfca67919ef41fac8c82f7302c3dd3130d3cfff67028ac3dea22dd3fee4a97f0c9b57a09e35e47f6b6ea9d722a119fcdf1f4dbe6325452b048b6cbbdcfaeb538d7998cfc66554e7d6eae5fe15bccf38bce52645aea7649acb25231ff39cb4ca57d2c1b4b9ce657f07967d4463b02b2963fd05c6b6b87f8782a1718dd7fc88162fda267cca8d40fa72eccaeb369dde81ea7e38e56dea35f3ccecd64cdf0547697189f82a35c9db1939f05eeb525fccfafd89)))))))
(br 123
(pk 0 0 0x0)
(br 116
(pk 0 0 0x0)
(br 157
(pk 0 0 0x0)
(br 121
(pk 0 0 0x0)
(br 115
(pk 0 0 0x0)
(br 135
(br 109
(br 156
(pk 9 32 0x7399cf4558d48e316586b9ca2ad239f36a35b2a0d23d97ec19ff165b1cb5a191563e5f5fa8b63dee1e016f4fb0f99565876f715605fa6ecce8b7f64a078641f6513ed61513eb6e72eacf4cf76b96cc5c34e5db421460601879fd66274ad072183328764716f1e2d9f2bab658919945f45b5c01832b7a6e733b34672d876512144b1eb35185517dd5a24fb9fdc0485fe8abef56b6865f327b01ca693e8da8fd355a0eb91739287d80e4f9975b76574484c5ca8e0c0ce91418acba41d98029e99d103c3efd42c8efc98a0edda6419152648306da75ad8fa03c556cdb55994c405d6cf8b1ca55c1a2e2f9ca654cfb49c16b0c60c96cf3ec2b2e82a0c87b4d16ce34d9c26ad6039f6a9518568b45f799e6ca84d2641a1e705641ce51fdc8b4ba7f06816eccfbcc6a02078f32a14d57da4c2ab7cfe638f27bad00e83a25bb4ae2f972f44e81d9a1e97434f3e70cb2d520344c5917f3ce7670fd94023e51e22fb2b9a6265065cf064599b06840c87ffe3)
(br 166
(br 162
(pk 7 19 0x119cf2f382b4f3e4fb19feee6ee0c0e65d816d85b33b2e0508c7c85e6c64fe4c27c0db4e527de80e63ec7a161d8e4f5b6830e50d8dfe624cc851b63d9165006cfe532829eaac0ad9e6d3ba1dd22721fea439e97264c9d6c323ba1cf79d)
(br 167
(pk 8 26 0xa30ac5d4ccaec945b8b20ddd398832df0d50e8e09758f798061ad739064ce0361e0b5f94a302417f150c539a0c5a0b04820c90f174605cf00ae8bcc1d9401825bcf8c406e522ecf32974c5da62d67d732b9fc7c09a2e1d739c49603458b45409592a16cf3f82a2fb5cc5c15830d67da6b927f78873f20d6c8ba92d73d57d727fcbe1c8c9c386b942b6b9dd721333a3202834cd17c9e84a3893bc4f8d559710fcab2d9b547a242b5cb4fbd0e1ab5b3067d71ae3c7e2d6793c14ca0c87dfa0addce745f833949cb668abec45e41ccb63e037b98c38afc3e5f0c4ce3572831fbf5563be2fbd0ef9f57cab0d6ba8f799e96c8c864ae677386b1b8b22fa1ff)
(pk 8 28 0x1ae7b18be7d8759d689ea86a3cb6b516c69435d39236ca3e917e1cb6e72d5499d12a3396320a022091a86573fadc23438b64f96ae50d56e1c6317cbca2fa564a8923464db9bec1031b9b45e99c842d45f05606266130250d095c0363edc63ed4196445a652d544699fa9ca5b45f6d0231f870ac157c80b9cce4e90b250a2d8f59a249f52e1dbf46c4c183e1afd3d2893ec9b3eab28c0d4c48c2b7d6d93c4ff76b99c35df27da96dafd08f345b1a66bde516dfc4f4fe98064731752ac466d0d0119327d6e1a1d80c183241c7c8bbccfe6545846155289357e9747ed7ef08e23352d8b4493ebf4eef74ba861ae74ab338fdaf6619686d179a2c35ceb97bb5c7e603c5f2d832c7989755203ff)))
(br 111
(br 162
(pk 5 10 0xcb34f187883f2ab7ca4667eb91ce3da9a614722d)
(pk 9 30 0x1b6d17c22f818d05064caa3599dc0a05fe1d9b6cd0732bf2905f4b745f7f83c3b72e4e1ccbb20d61fbc64c3c5645fa1917d435aa5d324e3bfe843c590e372ca1810bbead6bb668d93eb17b88b06cfe0c996ca15bcd46b354974c5c4f0eb600974ae7fb4478917e5a24076933bdf182e740f10e7f63c3d399facc7fa354bf20d5981b02063ec322a04a2087bbdf93f8129f12baac390567d12ef195a3599fd3c27d3c1aeec728e2c96d26b7c0aa539816b306c094c727bbcaec9435122b21c8b55b11670e522fc93dcad7066169900454cf9398956c94fffe13eab831163f518120ea3025629cd92a645acf0fccd030a0562c15fc8b057fd74b33fc48cb7eb499f9564f7d9b75205495e04b7d56e9105737fc492cd3e7daa40e70483478fdac72038ff1af8815db33fff4318bffbc1aedc1805fc1dc0f2e89fa35717070f22dee07feacb6dbb548360a968c73cfe1900959f2add221ea18ab2ec3992c4a0ce62f9040472bbc0acbe2a963c1cc8234ff6399a0d31f3eef5582a9f116073cff833bc14c5948b0cb451c7fe7c06b78c72aad1619f559cb32faef6581b324fdb265951561bee72cb8abfd0f188a9deb6b3d321c0ac02827e3923be95d9af7e523))
(br 162
(pk 6 23 0xff006ba4227254066542be53e28942c02fd0d9fea0adaff31779dd8d6dce5588cdb065e9f50ed3)
(br 176
(pk 8 26 0xdaef32b944badc0c7306da638d06b44fdfa7d5aa2c6898e374c4e6b73e9c99577a25d77f9dc6b9c9ddfac980d06ef233afb8cfa0cca9c96e06277bbfc470e04fa8e9145b3e7a7775bdcfafd4cad4479ca159bfc8f43065471759b460d0e3f5cb6bfc46a4bcdaea4a44b2bde8c51e02c3da6729ccfef7018568351bff181551e06237f83c8428060b521a38cb907e7dc728f2e849c133ef5497511a1e2c8b65055a705f31a1dfeb9f31b6ddcac996b06f7548648b634489c23429cc6ada61ea35498c32477f8299506c45b8544706c78f)
(pk 9 37 0x22fad4727cb5dee3f3fc5379a8d058f6b9f645f0f050ab027e3b81f326b254a699c8be9e728eaf188345f1c829f5fa06860d22fffbcc85f94c9adee7d989dc7380e41c2cc7a0b2906bb31ae8ce4e2ac65e6846f1be9970e64a19016da8f157fa43f50f31f7ad4018be53596ea152eff81efb12ea4ca674b86a7d3bb6de8467198812abeef6ba0f17cab7eaa51245f0f4b99ccb461b79fc65db321c7cdaa24ab5c8c7fd2e654719c05fc6c5842cfae2513171a638731da2ef4ba64dbf7599fc24c4efd2acb306da1ca0d47bccff6e18e24aba379854bb64cba9cd431a8fdcaa3c8309d1fa2f87e04846945437be31b6b7e251cbb51e5d7283263fe6d43f383d33b971a16591db6975a8715babeeb593159b442afd2acdba62ad0e16ffb4504ce773f8dbffc6d102ceeb27d524ba65539bcc8e0a04a8317cca395a9fd471232b0b36adcb931e71ab272ec1541d333f063bbfd66871f854558789331a1e8f03fa818ab36bf40619b0713464487975caf71f8550e01b9f0f27a0c4d73aada25dc631e8f3f74d3e23))))))
(br 124
(br 95
(pk 8 34 0x85d42a0305065ced30abe8fffab231d956bad483968038c6370c0f9cc7f4a9ff00e07b3ebb798240abf82c02f1edb4990837c690e0b69365f52b10feff51e36d9bf1e43f298f31e198ed17290989398f208ab946f9dd3e3fb956596d73132ab5ea00382d26534a20a8b3177f68a8f211ae50a845dfa606bfc4f8dce4f9bda6dd891f22472e73151a8f52856be44b690ec3b731a2dfe8d9f2e70a91b42439cb263feb8fc4e3fc484d8f5c81547a60eb6986fb5a0e9ced6ffc934c82ef4ec22ff215957dceeb3f23)
(br 88
(br 207
(pk 8 28 0x7242b50edfe0e8d8751b193ed1618335a568510b5acbddb60ef9c2307a1dfeab75b1e7f2d4fee531c8ed72ad8f4c83edc233583d64874c4187008d3bd560d2671c18248763e50375c3c460efbb1e63ec98f4ce3f381e13b10a0561c1263acdb9ae81f0c2ae0c46a1b0c9564516c783996fba458169da9659a82d77b8735ad311ad5ce847c8737e34d6b363d320f7bb696e02d8c7c12ea02115c439e1c6a1069fe01c2a5c49c3961cd78e39436df4c69c1d900cc7b53ab595a55add078784df96f06630323b955a0cb9cc7ee826dc9)
(pk 8 25 0xc8c56f0e091189c11f92a8682b954901c468426e7699a98f07435df9fda6a3ad31dd61ae134d560fe3f718c6b9dffae7ba0bb8c29764d38901315987d6ed751d69566d6114da213759fcee21b2890169c59ce427be6b590e3aa59ca64fea1bfcde0f3bae4d6890173c184fc792738b9bfdba89627f8de5bbfc0b1f4ecd403c9569ba04b3892279cbcd1c18c91f67c55c380abef335939cf726ed9f0144e986f63ae519f8c7e55aeff0d657aa546993d0ed061e524da71621c7c1e1900a0d16ea0f3d5bbfd0ed83a0d0ffdc9e7703f3e023ef307fa83b43319c81ee5b71a75af43fe71138e0c77b27283f8e1cd36d31956d746d04f4dab9698fb7f1ca1e2ce76b2c8748c1d6befc03698f55b06e759c9ef))
(pk 9 41 0x1fdf6e171394c5e0e1dd49f36c55ff9f5fa1ec900bfa08f9ffce2d02d72093584c83ad3fc321d151ff4c07aacd321e0b49a863957730ac55ffbbc491bee502c7c4ace5558fbb986af9417c27c88abff09c16b90ac0ca3d33ed63c262a0fdb8682b66020de73372f9cba26bdb6fdba00d0e7ac35b81655b5d73b61aa569b7e2d0e8760c835831fad07c8c21d432acf5caafed9ac26c7b7ede1aad07833d58823ad32a1412cab356dda8d430132a6b0181706dd048a872ff832e7151f30f4f090e3fb8ecbe417731dd462ed172ab567fdae0c8b8c3832b27aea1371d539f5ced88cfac935c58e43f5283665487a37f98b9cf5398df5b82a1ead4289099a12593e4f0cc06b333e0f83ac4429eb368ae40ed6ff9ca1e6b864ca90eda3b3782abecb3564107684c5da2b9b731c06346590dc49c657bcff5984d726f6d9b516fec784b42d689648b76dc387c066f050647263b455f449ff0884ffa6316d8f7cb4127f7a1d5aab1cba66b23f3)))
(br 118
(br 95
(pk 7 28 0x2dc8b1d0899d9ead3298c7fc71641c350ccaa64753b03db5a245b28d1dc2b1e093131eea7263a50f231e7950cee1159b6c0b621d050fd390ead459383a4645ff8eac4ced636a0ab831c66d6187d0e379c1a0a396d8f2c910787b7eb0f3726302d6995869935b498554e0371c153bcc22c947d66e75285bc35bb2fb11ca3e4639d3)
(br 88
(pk 9 28 0x2acfead18ab68669918c61c8b9d9a6ce69e3c2dd38255c3fc2338fe3e1e3f95c13fe18c13395c5aff4b99516e767742d648e5586b9d855b061578c3463ae4b1898ed55ac8d383fa653a1cf56c5ad3d1e319d8ca7e61ff9043d6adcd43633d32a870d2ad5ac2674af6ed3b729b5911f892ae71e60c2dab8af8cce0f328156224b94f91f7f9ca121af318e9b9e676cea04b118ab9ac83ff73e48280ac58fa1cb3549c7e70d16b11c815940a2d9951e0c6ce2cff3b0ca3e960d67025bbfe7fb0fa9e78f18b1eae20ec43e793a8da79830f2699fc253b368699c15fe1e45917a6ea757a0973ac9b727bcd302aab297a83ca57f1f4ec126d0750eb5058b20d1672671560fae5fc9df53582516eb573ff24eb8f055a7ce1fe0bcd6607c3bbc559be53d0c8b9d8fe150930f74391a3fe313b16b18f24e24b94f90d07c181e09ff38eaee722c9f0d73b5883eb8f22c3fa677a1dca07c1824b5a4399d38e389ada64615e2d5ace41e4b151)
(pk 8 24 0x116b707f0ad53b25bfcf58f3581e355a4eda7ce69dc94e7933e6b07e498d72cea556b10f8666f403b76cd51eb7d66dd7952583cad07bfd85ca05b764b8c879b736b4cce7ff3c182d568fb258d9adb07429bcce0f1923b6e0ef59b7727f90f6e790558e9dfbccec6343cb6d938f1b5ac5587c0b2bed67ab2b743a088c6387ce0799c9c0fc23283e3d5bb759b0c46ad6146cce0a6b28f9f4ea43198d8bb17b9954b96d846a31396983c68aba733ba94f6ea188b1d69bf8396228f0f1f738b955ff9dce7a18feff6b048f20bba94f6e3fc3f7856fff395b4f8f1d5ada655bfc9c30dce3699dc171cf8c99ff68a5d4353b12d99ca7b77503dfc0f27dbf3)))
(br 100
(pk 7 31 0x14f9e0972b8eafbac26275c9b5521d1b453f7ada0c837fd350cad7a29c7e1c83ea8b22f08efc350d85ca7cad4f4a4dc77584c4eb90e9e41d576331225094fce6b3b81d2ba9c2683b7ff11a8c17)
(br 103
(br 186
(pk 8 33 0x438a9bdd5966d56d3bdc34f5849e7c96c5588e343783d6a0feec3ae4875b351b56c3d7255b7e475a87913592d6b5921e7227b040f03f0f330700d879c2dc38cc37897ceb25b35ff21cea26e75655b4f0607f1eb92db28790fd481e07f1e05bb8bbbd716fcef55b2e1cc5d0b03cfd2e5ad3b5cc703d6f0c656187920c7c876f56b24ca19a9d85ff9eb9573243cab4699487c284615b892760fa16ad239e42662ff20dbccab96580bf8e787f318c58ca9562480824c73e586cd64b7ee56173a3f6bb268b65f599cb50079e1aa5b280b0d9acb2b7ccb5a764c7ed700e7616c8f016cab954a6596d730d1203c887a5785ad39560341b2d9461657f64c1e9db5dbc03411503e2c82cfa66996cca93caea75d)
(br 193
(pk 7 19 0xd317506dfb1ecbc90e906a7ad7399f0ef3459a672438541e0972a9d8f759950d4bb25fac0734d756c597f0796dd4ce6565a2c3a395716adb0d9a6395bae0207efc87e5593dd957eb2cc3a773ac99cb92958f9fa7fbd7b8bf138ac93ee74167dbf265b54e4ecf56c738ed68798707d95a9)
(pk 9 31 0xe93998baab597d9c61c3c89a2d92c7a2435d3015bdc12b9403bb9b5f3da62de1a2d9241fff598816088a87cdaf320ab5875f3f9e68b28860986645b398db9219f43399e43f8b3393b2e8cc058779c32a3ceec1906418ac831d4039070c058ff507405aed4802e0f3c85058b9858e2e8127321b930aac6543bfe2e99e8b87c1fff12596d362342d80c073c797fb9d726d69b25526765e3d4461559f5fa976fcda82157a6ff40391cda897541d04266f1a572935c9889e5d1e5d4a4e1c5d8b16879a96580bcc5b4ec5aeac78f2ff4387d0786fe21c7400d93a6ff01cf2b86560caec91d45986d35291764bfd97d2ecfa08f83ac30151e9da6506ab09cc2ab79ea961b9d45b26df90c3bf5446dcb0f20d5a1f69a258fa7308c2ad3931099957ba2cfe1f22c1ff77e8eb26c7c39874d920e912ba1e458750ea7558630ec7bad12d707a9f2ca70eff9321e6cc183a438479e4ca825eef31ca24151f45ab73ccf6213f04da7e0ed48857485bdd8feb699a20f32e11e6d34be7482c39267bcc6679a1f260cf2d4eb63b3d)))
(br 88
(pk 8 29 0x28c728966a5c9e9d874c4f4ce3ca954eef16dd4c74ad38208f62558f99129415d34b3d04cdbd434c0cca627f4af0f3bacc48da5a52a39b65b9d89dae42b04dea51684c9e1f338b6c4f22127665590f8c76560885b43caac47c61a0795f08abd33ba8852d0d8f68bad3b5b3d3ab2ac27744869572f3243991c6048721cf2471692eab36de86a8f9d5a41012ade544781a76b30ad2bc6272dd80abee76e909b6ae137fd68ab891b9dc81f87df90e890107eb55f4e8e789990861dfe89c24113ee3b7e9950c3463ed8fb0abe8969ad84b0e57242ff3f9ad6c6c15b9c04b4b3a37948d280805564b16a77d4f6d41a0f3f9201d1cdb03fbd6c1bcb8c11f04f5ac0f65403b51578f03d5a9d0f21f75a3c23ff9e816fd645580e106f395a5b6dc9)
(pk 8 28 0x64a0e0dea2d79dbd0b27c6b8259e3cfe1bc3eafae4ff0512895b59770f6a4a89281dce876c9a16972db34f2319e4e2e13ab44be711e3ce7e51ddce2db79fb5926ac3e8e28e6479c8b11fc3cf3cedbb01fb58742cf572eab2ef05c9f416e9952d4eec94462592b0e843cbfb1e0409e49ddcacb539ac47460acd4c91f42cde99625a9e4174edd4b6a3dbb32aa5010339d5ace310986956ea234edfe086960a5dfe7933b2dcac21e38e1a844e350999564acddec780cab3fae5b4b53596d6facc46ddb2280751ec29d89c05ce0d13d3)))))))
(pk 0 0 0x0))))))))),
(br 157
(br 124
(br 131
(br 155
(pk 9 31 0x3dc155220a29f6a56b2eb5d3eb7e29a4b528b5474e174df59d270d7cfb5eef0ecdc2f7d528b4deddbf82ed74dc05462752b3dbb25a2de8128f4447f8c94e3ed37b95e49d8bad76f6ed52f6838bab90e850c94e12350bd0586b285988f6140552dd06d9e676bef1037857b63fb0dec4fc77b7a8d9973015952bccc3f7b26b0b67d58aa5032022a2d31c4775acd3ae9ae2b3ddfc7b8659c3cd2add9767b338b6175f5e5bf3df5e186ba7bf73f1a4dbf1699e0b0f742ee2a9ee43d12ab955d6ec06df9789d18bbbdbb53b5e055406f71fabefa3173729c37df5172e56405d614af967bb788f737b133ae263b3daf759e88802de7145e13fbaeb74157908fef9c4bfba0e8cabe8592e6761ee94e7d7799d141e0ceb92cde3545844e43f67dde41b3edcb7e0a293fb3da2de805459e1ff799f4e8a5214e1)
(br 162
(br 173
(pk 8 24 0x8da5f382a7228864e7d739d4896fe4c13158197a4a9926470cca69fb04d9f7ed2b4a835760e2844b7ed2b33e8ec5c398c9f3e589d2e65d85ea21d1b90b4acc8190cca3bb06e6b8d5d0929f69b5bf658bab98e59306cf5fb274d73142997b06ab9b345cd9af63dbd06d0b188bcf43a86a8b98c437513d6fc3202397ec878e064fb0478d811c84b7b0cb2d7482b99fbb731d97dbf1ec06648219dbefa03edca41aa93ce7c93a0cb7ed785cf9dec6e993edf1)
(pk 9 32 0x970fa85967b42c69bb9dfc480e0db2dba85a5d6e5cc43bbaa29d78d6638a59342d32cb5d9bcca849035e8472c33314c9a45eac3ee5b5836a8a5c731ff60454d2f0f6f52bcd0bf33e35fab7f17a638bcde9f256b8b68f4b9c15912ef7ac24976aa426b75a5d4a6f17e10389fd05f5c752af27da293691df27ecebcb351cf852b30b591cbb3d9955112f047d1a51d71bbd787d377b41d2ea514d3925af118973e71572df26f148bca2d71aefc3125a10e9170641fb4b46d775cf64af6f088563f898d269673abb63ce3379f2639d4ab7e42c3541d1bcc863aaa57ce3771d7339d5529376101f5d761a19d1f8e0071124c4bc9bb8b8407e752a64984944b5cc2d67988dc959935cb9d5b7171cd05deed01c194ceb91cfb3f694d2f173036374cbdaae587892ca6b767b19d64daf0e8dcc72aa3a74d70026faecfe739d3ab40be649a641ea937866313765e6ee05f378dd841eb70c80dddeb9e203f5f26cb12ab99ae73642e28fce092104469ce43ae7da5c480ebb65996b98192910bd8a6aaca8534326f12b6e5d1c8f1036266ecdd961badd88c45e1d1ba10bf0cbe9))
(br 113
(br 161
(pk 7 18 0x6946daf666ee5d96aacf1c854ebb28ac317e0f21052c9bc6186b647ed759aafe4f37f17e91220452eeb6bb78e26bb5e7d6793364e38a9af1c734f73e8718b0d5527d59456ed2e26badae37e79c837889178d99b160d9fc1907a656484776e450881)
(pk 9 41 0xa659bc1b59a643b52ae722aaa314d9a0f3385cdbe2c8e64eeccd7bf711c9a97019f74bb76f465428feda379f97215d74af4819c338c91d0b7f3edeacdde274bae41ffb15749a7f60a840c8fca4bdf59925242295ecfa5c7f7a8593361b9c19c8854bc036efd2decf8540fdd89a37b6a5d0b1382a92d7f31fc3e396b35cbbd9502a9054fc9b586353dd1c9d4aa2c7ea935a568e6aaeb0ed9fb202a161113bf90e7b7e06cf35be1cc1c1d81848b78283d522573edcd16d38ed65bf9f13b7e694b9ee2a4918070bfcff1ce39ca82fea8714acb2953cf3ecf3db7efde89ae0305f344f8b171f66f03b93d0bf17bdcdadf80898fdfba18a5bb0f742f5bbe8655d62e5e6cfce8a458643b4a9e6facf0ca8644c46c32e7217eecb4af54a33548b0909dbb5b809950f00b76cf519f552a525ce509a2cfb4be435f584f748b61b4aa8973923dba8d5201b2abb032e7df833c6cfb01adc12a308fb8b708ae580fef66a4a4e84c1e19809f552cd22e7faf))
(br 92
(pk 8 27 0x2ea2c78bad54b38683bdc02fb5c95f159e7b3ec3c43337051466ad0b0c6e153fbdf49af4532a0b520106cbd8437b7228ddee014ccd5bf24b2cdba0e0a7b610c8ba3da299c975f0cc1b0a9fc4b2f6b8f7480284fed2d6b761fd83386d52f34267e946efd8668b0dc294ad614c070b745e83854ffbb0183c4b957cda1b011fa959e6141daf4b22d75d6842a7f0cc191748f3904c14c4cf865bc370bf4b3c14fe65566d780d5f5b8fdba83b0d96c2091d)
(pk 8 28 0xa49921a1906fdd72dd80845bf196728c825f51ccca996820c88ca36110734e6b237f76bd52d1d24ec4d723d2d799ee5ecfb732da6560a7bb13775497eb1eb686e2f0ec6a563541ccab5d756dfa104c8639829af4a3def16f00ee824f7eb28996fe9755256fda2aaa5da4c2ba4720c8d25ed76bc550cf5ed7173cb1fc6972f30ae922edf805bf89f39ce130be2abedd027b99396d7fd86545ef6a48a3f255322f65aabdd2e477d216f6659950544fee5cc063c4ce4b2167e269f6de32af7390bcf51b65aa4de7b1ee2c59af7b9950d42228eda415eef32b46214ccbdaf5492a5167a737ec06390ccdeaa7b0d8043a1574fd8e47a093ed3717b7ef337a567d65b5ecb5f5bdd96d1289f43aa51684d0b08acd79014582832e73dbcd9f3ad09bdfb5545c2c3)))))
(br 156
(pk 0 0 0x0)
(br 116
(pk 0 0 0x0)
(br 123
(pk 0 0 0x0)
(br 162
(pk 0 0 0x0)
(br 138
(br 121
(pk 6 14 0x6397593e93a33f1db8baae33c18bac6845d7aee07e85ddfaad69adea6055be104d8c216719d774580d6faf174aad7acab5078e1ccf9b)
(br 161
(pk 8 32 0x2155b1a166b43b0d64c62155c6c4d11e6f0df4c215588f3c5588de98d0f542f6b8474a24a1d15a4feaf86adf5240fc7af26f28f98aa875e458a7f428d979a0a940c675a20a4aa2cb27f362e6bb1223dfc85ce67188f42c17f55a24961885bb9eefc31ae7326a3783cbb1c5d158ca687efe8b4e9e6356fceefa3d6b09daa275dc1b3fa2d0bd78d2efae6988a8c33d3a19d51fb4c95373124fa1da2eb4b21dab5af291dc031b93a592e7362ad369513bf906ecf2fd764d91e83d537f863ce6df40bf370795d3ab2c33f05eab3d1fc3c8748fbae8b03ca9351b8500c6baa1aea86e1349315684fed351a0e695764a23c330545d68091d85f9e8b859186e9b17a0ef337b5d16c67f4135fe8f8a24ab8e5d8693edfb4422fcab4ee3f5bbad8d9f43b3d0b6bbf5af4b)
(br 111
(br 166
(pk 8 22 0xb38a00dad360eee52bd4a198ef061d05698ff4bf206a6ddda6420957d6e0d917310ea0e0bae6963ca29b3eb45566bfe9910360d770cea92a0a1368da78c959a42f030d9565d8ab4cdf9376ec37a90760f5546336a8cc1bb45072e8752acd8a34cda8c129768909893e83b7fae69292cac295718cfc8d929299b544d02aaca45dccd209ba5c14674dcc96fa04f360d95474d5976a91573b6b9b88f259a43755d199151be9a61d19a5683a748caa2a97e904974a40334c6536cd8b)
(br 181
(pk 7 27 0x2edbb994ac491f9fc0b0f23844faa3d790dd08b2427f0f636ea8f4b0c8a24bd6b8f4fbaf4b9a5ac8a35e3d349935e559ff4b0c2455b19ad86da2ac978ac65db0c6a8b4115765ae6fc5f5dcd22e64c9f93a2916ed76aac61e3c4a6b4d41258862ff43f28adc155f55619f4ee5bbd29)
(pk 9 35 0xab32296187b2d6496cd2bef5a69b5914b97429592dff407a4c6d20f6b03d673caa292e6a4ebcfd45b3ed782b9d66a5d967c586fcb3cc4064b413e956b2c61b1decf94b1c2c6bc3641d0b6bcbb4bd5779445cd540e7dad1326a255f565523cde4b9aa2c960eecaac4f9f504a281dcea39de14aa3335e6bee2f49742f5cb93dd26bf0c19b5e5dbcc8ed2c36bcac8ce382431aa851cda209216964c494736e548e33a5727da6aac97354582a5646d310c2d9a6d19e1e975d3f4664c8a450b3dde9b2ee58d7bd6ebf955fa695229da920d8f14b94d25a2c33c79f965e183b4db490d91b5e64fb5e4761b4d8f50e8dae0fffa2ad354623596b1e814110d85546976baabcdaf33325764fd19b0f4b3e1d88ca4fc50c4e8bbcf13acf69aa494fea9e572c488d4d7bd4173aab37e9f1967e95b7697258ce97452bc9ac8f0b0d71b5d9a6fc17e7fa52e4e8ce93e6b7790974f6c8b2de7a4e8dd9a9b27daec716076ab11618ab7d4577)))
(pk 9 35 0x109f564df0a74d1f98885af3ed18eea214b3eda28b5fe635eee3e9aaacc6d37f4fd34dc67d7f35e863bb786e97a8c8c9b55a94fe6d57ddecf5ba1c5a132e8421dc644e119fa7e01eb9ae8bb74c484c794b7e1a67d1936231b08d0efa69a46e6fac57ddd6eb245dba8af369084586fd6fc423451c6c5d86c2a035908a2bf498a910ef1b55c5a579a6c4a02d1285029b5163ba1098a4748d9563ad0919ba0c2f0df1c5ba0ee0c0b0480d051483559dc3baac2b25f7b3cbc14c580e6c2a0bf3c9f4d08f4c8b874dd3709a955f1ac3657cfb069b92b6d34dd741c5a0933e0dbb7e8123a1342107a694b35bf22e031f8554ac9a08528536059576e1566b63d12825bf14a95d6832f0983b6d199a6c381b0a50ae8a459a7d1b4dc2909bf4d63a1a95e558515659cdb5dbf51a0e1d57d060ea163dfa1ab73fb1f30bc1a778b10ab92c1d8e8667f11e269a6dd55a68741e3ad))))
(pk 0 0 0x0)))))))
(br 115
(br 131
(pk 0 0 0x0)
(br 118
(pk 0 0 0x0)
(br 160
(pk 0 0 0x0)
(br 112
(pk 9 36 0xdd1d8d555969da8f4c8661305c6798ca24b769592ad13395f240ef19d47da95f9a798ec86679ccb7e79cb99314bc7ea1e903bc64e25fcddca3455684991b3196abf58cf3b73cf24a3eab23fd29d9464e573104f4614b979bf8f9d4a36498abeb70482baf9a12298d9ef119c318a122f2126617eec695d933239fdadd90a363f4c84a8fe592c8ac642f172599cf12b5bf13f1a2e4d1946042cc0b2f1a5c7eddaf12ed43872862f156c7a833d9a7824d309a3f5a7f25b2e795a14445ff5d49e56d911e290be7edba9427e60ba451773f2fb619bf873d688fd43291dcbc44f1a77a31792c975d877a309114bdfa7ac6cf933755be90be7322c38123334bf8e40453af2361259e4ab181372624b2f098df2b829094697c88cefb055f9c674976652a84fcb93aaa6ed2eca3c5d6b46ac33d156eba48aae1a851f7647c1faaf5e46ed5387a7776956b287329fdded2799488d5a2d057ea9c079cde031e4b6c2fdaa67b)
(br 138
(br 166
(br 104
(br 82
(pk 8 32 0x1e637ed2fb44e776989a7e8bfeb415109a5a14a17c2922cdf7c75de49427616d2c9d9312cc38817d36417e8d9ea2a92335dfa8d98b4f51dd56216d3cf205ffe35423457d35dd6cf04930c2f915f4611b4ff13aae7d58a2da79b3d566672e117e7467d45413f689ccab2c354a36d34b89aeaaa185f1d946aa1de49e65cca69944eea85876ef1b66d5255d280cc63b36a0b0d0edfa2bf5468db74b326a89d223f1d245792f343ed3f1ef3e93624951b0d0344a0db729a45969495959e01b3c97e5c6b43d291b08fcfa846c41dacb35927d4daaccfd34ccf312fe6ccd0e45b29e7d65db34553c52f9af920ed66ab4f)
(pk 8 23 0x8d0eb352d259dc92e2d64aae79aecf1a25a169d09516c647631e79afa68cb94b86ff7854c7260193cab8d8b38a6787c8d7267e3c4b6d197a44866c9b5d0ffae7d42cab9f9a548df6966ac80d2b554be2368c9b4fbe6c90d3cd529e037ccab8dbb878a33d44b2371943c59677203244c4ab0ac4eb3a800ecd7545bf845c67cfa441dcb9e79e0764baacfe4f3ef99dc55a5b3c5cd986806fe87d31291964a2d493571e646d254f54da2c9e8da5f33e8d9c69a30248dae6525946067d0a1dfbf68855a5141437ff48db775206c6724897ab3a0be57118b546a529))
(br 94
(pk 8 26 0xb4ca4b4ecdd8b67d8f35ba8eb2ea57b1850111e5e31b45d196f9e51b12a546ae31abbf96625f5d2e71e8b125fa8a0b363cf496eb355c62775359d655c6ca7f2ba6c7d8a45e3e1ceaeb6ec9d4d98ef134bba2d08df8b048dbfa8a859fc5455f6fdd4fd02b74b95d1292bcb5f94ec1484f32722c54ba79baee99a13eee49491b316e88f43967d6268bf27cd7dfabe46d745dc6315ca5d479e052cd8aa40453e625c2baa1675bb88f4ed1b556798a5f23)
(pk 8 27 0x69d4a59496a9532b40e54caf1b40975d6c95e24baae783e478ea9d2588c9efe31b07d93674c6a4b74c4fe2780b7751b48567f0227a5a6c465a0d65b662163d9e096ef99e6962ac9105a04fb099adbf274249948b26152a588472b2cee48cd18d6158712b85948a5f0cf63c0a1de5448a76f17464788692f948a8ea6360096bcdfe2c3f8a6752a3291097e2df623c0c8c8b3a902d75c8048cfea32159d21697c2dcd6eca9032a5f6d58b22d6b9d612d345ef07e97f49aefa29164cfed2132b48b4cce5c5d54809f32d6e90939934ca03022e953a44b02478caa325d2fe78239ce6c03cd0a368da1b52af897c8c84f2b6e5725772466cde6958256e535721a27a96ecfed1351b3eaa95c7e2fcbb9165d69215994d5ca374652a8c13e2e25f4eb24024be8dbc92bf2abd447a762d29)))
(br 156
(pk 8 31 0x2adbfdd87d27ac79f6270498bf25d9a5080eacbd3319dfcae1f33ea834288fcf73d0fa4bb64c8edfaa8d59451145567a150ec3f3679eb90f8601cb11da4e4657d4f1486bfa8a19ca579097f7479c641225ffa87290fe96448721d9d74d206457d9a73dde3922e3cd2846987df9bf4f005bb43a37a4c586037f3e9a49b7f456fd5621f4f3a0d9097cce2ad1bcb3ea793ae7149968cd76d)
(br 121
(pk 7 15 0x671947faf196295d39b3b2d0b7767d642725d94af0e10eced32ac3e57b3c603332b3e33755c65a3048cb143e51a113af36796a79af07a09a34f7ea32d74566b399f662c456693d0478aeacb7e9cd8cab0485)
(pk 9 33 0x4da2cfa8a9e9d91575d412571568457a922ca49b2ebab7e424cc332ad529f6ecd6334af1a8a44bb5a2c089f66c8a364cdd4ab6192d528cb76fd659f5ae5e679dc0486d9e92cfbc263baea08eef42f559e6c46719e2d52248258fb7036cddec9a5c97873eb5d2c453ea7a1e6c35c0b4b3cbc157e78c4d57cf4bacefe5b98f04c5bec09f1636cc7cc3efc4f420df1afd3d29b24baec5c9d7652b7e9f6cc67292d1af2af9b76572f2e89f14bb048df465a61325a2cfb6b8a48c593d7e8a405966d4ca5c6a1cba233f075e33d2749f61945dedd798a4559aa65153c6bf5128665d6ba5c8718d2f866994527c97871aa7b0dfa55a328db5d965e17a59f68c09392c8ef8d14c546cbe7164a4bb42d398fdd46d3bc3b0c5d633737a558524bf7897d33a47abafca17fa350a72cfa230a02bae5cfe4cd36d7876c32ad8cfa3fd965a8c0cca22ecc4f1969e77259766bd2f98d1ba897c663bd945e798c8bbf0a0551b6b0c4b0182a866fd2a5cd1667aec974faacc612aab549752b6b852ec9f3d45a6d868ad7919bf37e15f4176465759aad6e4f133a413ba8b619b554ca5d6b8e58f359f8a3fa096b25f9eea55b0dfa3f2cc59f67d7f1f))))
(br 132
(br 166
(br 94
(pk 8 26 0xef3490397a8617273ea3cc2c3a768d9538b04dd6a8bd8d05bf64da4a326ae42e035211d9b250d7ed9e1bfa9630a13e14710bfcc4fc959e35fec4f79d98f3fd82f7884e04df8d3f655d3d45b77c3f59ecdd89aa30fe929460b8d49e5b2f4ec0b8102c896367ed0274cd3ea59fec535d09efb4cc27d4dfc0effb972766aa56fc173f69fcbf084ec245d9ae427ef34b2f91d2fa26e89986f2d750c4b00b0979fff661269bb04b92ef563ceac7b6a2cd8df88de67fb5defd9ec496b868f1eb6905cfe1340b10b64ffda5dded72a91bbe01e16fd0e0b84d0ab93f7a56f814241189a1567525be9cf3c3b81aa6cf048d13d9e27617f01c6a74f530cdab84bfda16b7c26c950eb90563dde4cc12dd1becf54de6025db7)
(br 116
(pk 4 10 0x11e2ce762fad431f89a6a277f164c17)
(br 86
(pk 8 27 0x3ad9e8db74a69fc344791cda150a27777b4ae417eb2f1fb41490ca3e28273555c610f49fc4dcf024bc2f3c41711ab97334b3d5302458f8ae2fc22a5f60fe7f515edc2894add74b902573de8ac667b58b7192a59e09ea2f0a5195728df254ca65528c2fa4a3c275ef9a5e62754cc9334b5fbc9573a81cb995c533fb5df6166a56431075de6119dfd61277c64523df0a8bda26d613e5a65c280ba4a9a5cbb1d59ee8ea909bc5c478d4c79e02b74b3adde6d85b4c3e3541f716ea447772a69252a6abf89fc417d27bd250bacf6eaa7ee4cd3ca953469f74b46c260554bf8ab852c6d2478af6e02973f1dc4310bc2029d9fdd58f57f3d72efb5cb63f0bd898c4c8e4b369756ffb)
(pk 9 32 0xd3561632dbbc2ab918fec7dcdaa5d59314c8e1326d4932935c854c52bc9754a9a26b7478a3621ae9ab116525dfad4ab968a01d366d236d5a76afbf6c63c5844d290dd5d7d8a4da7fb500e4cc53099ab46dd49ceb128ba621726f5c7e145fb2ed26916da4bb4eee6779ae86bc40aea6a6171ac5d4b85cbc6e8ac15f9b76cf271ee178c85b0baf14b84da6ce8dff79dc821a77644b6da7e88d75a7a8ba3f456bc42eb90937989d9eea4d34cdb0850a2ba1bf435c85ea51cc5105e5c8e167d6ba78b226e642c092fa99520a97d70a44cc00e2e82f2ed74e8aaa70be91e6355caa65e4d0bcef29a525ca985da4a946d3b646ab5d886ecbc2ed2d72181795e0bd7477a99392e27fd86a23c6928becbc4d6ea5791dae21a379e67bf682d136816d351b5cdf82e5997c5817d245d284d2bfa8b98689cfe8b34f50bc2a57e11530bdf037df6130d6971a16efb748ed74b8c39ffb4af13bbcc4c6142ee9ea6d9b2a84c5ea9db89e2188f3f021a5ba177ae3ab45a359d1d72ea44eb0ea71ba6f9f691b01ca3a3ca3b7ca39cc5dfd149eeca69471977d842b3d6e9d8244e4eaa52c51b1a329717b485458dccc7a70a2b1e51849158adc02ba3e57))))
(br 178
(br 134
(pk 6 25 0x271f70b010b96c8eb71352bd788567b22534c53b46c1e5715cbc835302fd62d849a7a85c851395dd6ea674c9327a5d15ef2ad2d71a91c120f7e5bb0efdda67b)
(br 94
(pk 9 28 0x1c935e3c933926961580bcc79aa6fda14878c939360bd4c3a4f337d1662b73ccbcf64d828043f743bbd5d392663c23d5d3593dbf0502bb936c56e33184afc936bb7e625d17bf8a50d754ec04dc5ddf45bcd55e2e6f6fecd8f1bd6e23cf85f0146d1657155fb56f39accfe46d3cea5e171a5aec2fdbd67530f732e85ef4ee635ae552e43c6d8745bcda73623ab19b3d3dd641011ef50b8dac615852a60a8a7a9b79b4dd6c7ad90402f589df05edd01c0a5b63cda1228933079eaa88f67a36269fd667b758144f84c2efeb97217698f6d35d09c2404acdeec68752b741415e3c42a4f856b7c2f6e34b7f6e27623f9360fefba85655b36bb5e5b2936e6109571b4138f3f37434178d77b7e2702f0b1fc25537ed5cdf8370f58aef4c20bb1e9d9ec2f7c9a5a67bafea057adf13b1edd1bea4acc57a9bcd4933dbfda5d02ec45745611be132db45d48b7aa541134b9dd63cba3d6d10f84bba6eb9b1742addb713784f5df6e988fd8f05d6e7b75974664e65485c3f15d3be9f22dea2833092175334e10afb)
(br 116
(pk 4 9 0x3becf15ca4d593c7f15ca417474c8241e5d)
(br 92
(pk 7 26 0xfb1f3b99ef529657979fd66af9ddd44d77dae1f73717848b1307c8eaa973ba2c52eafd4cb1eefae81475610fac17a6409ab0cc52ea474d9b58f77c26eb6b939158f0ab12a4fc489a4de6d09aa5163f0933edc0acda587ed4daddee47315c96c52f4d2f954c7e8565d616fd9e7e7a4e1bcfda774290af0dec7ef1a7a7ac7d83f8632ea143da957)
(pk 9 34 0x22c35f85de99750205db536afbcdfb631e21994aeac4e2a6f94bb3d14271502fa4fd2933c42f88629c67edaf45bd0870403a4773f16fdee0be12f236488eef754de64f54baa2c2422ca41d5b5e9da640824788662444e261e94b75eefd4c8f1138667e9f25ec7825747710c9e472eb5cd212d30a62fac0905daec7bdd156e7a10e2d8984d2331f30aa4fc29571d5a4d675e2eeb11ef74caa47e1989a272b9482ebab1221f049f6d58de965b0a4170b619d4cfed066dda9644d3e68a35949533774bbb79a65cc67aa9b5c87d28a4fcf00e1266df147ad8a4247b3669134f5e60bbbed321bdc9b025398f6a6a49aa93ec2de37f79780af2184d0bae8504fe122c867a5d37e7a5261d7026798d246f3c40b9f6994f46479816ac342917f58a92f19b764b1f95cb6274cc0b93e1b72c21c5a21d5a56df876d2a52e66d2bc4d308fabed310de6270a7aca9a2a5cb6fd7b8df8c7ab9a6574c47ad7b7751e9224b1f8fd021204abbf7661e9bd4a2e87615a65ba776bddea98f175824da5e045d2ccbd530485df900977be6bcdfbb14d8cbdc23cbb524d898d6c786bad8810c0beedc02d595c2fcf47563f7f)))))
(br 100
(br 184
(pk 8 24 0x233a9ec3883d63f7ac8ddf5d04606095faba2935b7ea7554380b170c735a5687eb13b3fcda25e4ba5b3aefdb4fd413cc8da21a579cc5d02e3f31fbcaedccaa35f7b385daf9b505e62a1b4a45e438a7bc63fe82ede29a0499d74173680a1dbf770ba23fd33c470ef705df201837f3dec5613bcc7538c71bcbf0916b66d16cde030b8a76f0919c05e6ba31ca35d1742e6bfd18f146f259adead6fa944333abe9082ff5806bef66c13f7c4b02475c82e13bd3756d6e1a5cae824772b9745d093d5bfb81227f311ca5ed)
(br 202
(pk 7 20 0x7e9fbd473ea63bac0c9e871395d6748e2f64d0b3b99cf316f0e0b809539d3baf4851ebfd1766c8b7994d520a2c2b35e071799c9e47a333fa5ae299a5f60e65ccae85bd64cf933377a64c740f143f15d1c172e901c0bfeb5fbe26dba0935d375262ecf57ea89dfa69f314baf0805ed)
(pk 9 28 0x17049a67b8a5f752121e28e2db48d0574930578cf50e04d28139e3db70319ce2e5195ecea6ceb1b4f5d6de77e94acb9a6ceba6a4cdfb4cd637dba6c9250fcb76ced289cba95b4d9e03639a6bb09cae673791de6a37b4f301fa4eef379523a7314d488cf75d0273c4929f134efc05f495c462959dc6697a35cd97754d3056b8a165cde54bb048a6ae1143472edf9ef85d9cc693b84cce6f50f1879767a046b079ebf2230cc12c2859732dc5d48a549b0d26d6ceba549318408789e91b76245327789c86a31b4b6290d555f88a34076acea02fba926404124c435340bde210cf57477df12938eac239f48e92e6bc4e91a989d03a6cba3320b4fdff421def55aedfe78bcb63cd6ed777c8e067babba9bb0e09d25285cf70561fd2f3153dcebd3a310fe7326318f4f9b385ca82e1345b74522698e27f76b813df5b9eae8d354332d974cf1423a65e64b3dd28a8ca8e9cd702fa4bc425165d79a65d679c1046afdf50cee69a769d4c69eb07decd8d65b798565db7ed10d3bb491cde297b4349e2cf34f582e05f2228a2ca5df54ab15533733da63814f)))
(br 94
(br 156
(pk 6 19 0x1aef4b6eaf34dbf6464f5afee7b049b55d71099b989af317e029b13f5ddedd0bfa98e1c5b4391dee4e8713d85c4f75a3d2cd4561)
(br 184
(pk 7 30 0x1983c5eeeb9693da5b13a950eae45c773d4f06bfb4404fdf5798b9c3363789d89a7749b8261af9ee1233d5cf77e1de2ae8b629bbd559a777ba1d15b4fda9219809b5ee3f0491576dc27c78aeea19a2a9262d379a2c047bd25146fbbe8b016be114cba3f230549e2992dd65cd0b75317b8ef6e17)
(pk 9 27 0x229ab49a0adf40e776893e85b5dd4d7b4a1cf69b228ad57a631e91fbb1edd049a422dfb1be9bf72f08f1a1df67ed017f1117af57d461350ceef59e4beb35dee0f2cf5e1554cf7094d8079e048bc47165982b8e942362ae7bb188daf63cf6dd2ebaa8de6a1b4c04abf59d732536ef579acd9e6d7595c06248df15da4c7ead0b3e405bb6e3aaeeb989af232f2770908d8f7e637b46d6311e933d81eb7c46dd6b63cfcc6634d9f80957632315e1cc4ba63197e07778a27b1ceb198fdd50bd1545533da7b274baf409ea9d8aa5e04dac7938ae75b486acc06b89dc071955ea0e10cf454d939ef66df825521a85abbaa76825d4595589efae6d61ef8598a80caef7b72dc7892dba0af315c84cb3691793304a2c96ae41637f15c8d4604a8d788cc3c4aa2a87518764b1fb1ed746ddf04814f15cb3156bc46a3153b785d247704b5cdaf73d41027497322eaf9889cd78bc0833135c9fc4642e8cdf0668d93c06126f73fa8d74d7f53daa42e017872ea16248dad609aa1d86b7e8a63a0714dae35cd)))
(br 74
(pk 0 0 0x0)
(br 134
(pk 1 0 0xcf)
(br 76
(pk 5 14 0x4d9b05ca6a766f97753783c7eefb25af2754f9e5b4c8667b)
(br 196
(pk 5 15 0x4eda82d36104cbadd53637b8565b46cae7b)
(br 119
(pk 4 10 0x2e88ff4d34eafa76322f5bc0662c287)
(br 116
(pk 4 9 0x6f8aefa39bd1554fdaef98847c0e578b)
(br 64
(pk 8 33 0x10e5efd63d4e091380495232ede549e7c5ee627ccba32a504b1e276e80d1bcf2e609fa7359dd0b43854089a3f575bf2e685a33044ea563cda097ba741fa46dd0ad14dad3529785546244132ed7e681209d9b7b2e63948044cfdbcda6b96937b856ea1e0adb9365e5744e3e21cbe64d392ef806ebae0cf7af3689333b9767c54e990acb9bf5ee4efec095d63bb3dbda65e0909b7eafe128ca65b)
(br 46
(pk 5 18 0x525f924713aabbd1b6eba95dae01a77b8f62a951963ddf)
(br 105
(pk 6 21 0xe2522704a2a7916a3c6b5e63a9b092ffb30bd21f3409a7024bcc3a4466f3be8cf507a6c9d)
(br 120
(pk 6 21 0x229d7f65d08f4a1d145d4ccbc08bb2bc4e7518e5fde619909bdcf3632e79b560bc7a02527bae89cd3de99052f7ae5d8e6c1dbf6ea2b46c0ecbc2f8b032f1b7)
(pk 9 31 0x4bd19149fb5ae14bcc0345d9939d29fd7204a8cb1efb2aa3bbe090bfbcf7012bd465df43f53a8983fba0191e3610e9bcf3ab6a280dba15854a4cf0fe10fd237b94a2a0f989d8fe92d8eed22e7f6d2514d8178ba9a89437aebf6fb3fbd349de923efdc691d819fa11ae8715249e7701a1cfe5b7b827ac04f9a6cbad33229c11fea0b7ecf04a88f7489f4a050e678196defd441fda6ccfd25b7b9b7742e8259fd7bcbc798f89d37bf6c2f45daf9fc6f45ae6798ad32ef22f7414bcd9e04bad344a1f3bf84065b7bf522dfb41145ea6cbad357facc39146403bb356fda614ec129d585d69dbbe6f6ee933dd14b6d29d825ba77df60313973acaaf4751fde847d63cd33034ec08a2cf756edc9a574a3f7970dbd58664bc87da67f6eb0ae42b7bbf312a364d0f66da414f5a569e8dbbc121f275bad794c7d8a2fda6cc3a5bf972935c9e7166d6333d36d70ad72f49b612449bd261328cfd36a296dae1f3fbbe1597148914756f757da4d745d3d6f35629879de6fc4fb1c8e5b68bdcee7a9b36cb938a30bab37a5c9e91b251b025e6acde2987d8914fb0787d196bb34294581b7)))))))))))))))
(br 166
(pk 0 0 0x0)
(br 156
(pk 0 0 0x0)
(br 111
(pk 0 0 0x0)
(br 96
(pk 0 0 0x0)
(br 86
(pk 0 0 0x0)
(br 180
(pk 0 0 0x0)
(br 134
(br 126
(br 158
(pk 5 29 0x6f7a874acb9aa6136187ac816a4ba9772ec7b198b3e378d16a768596cae7d14a6c7e7b)
(br 178
(pk 8 25 0x6891cf4ab3e9bf06bbf33a9b19adfa6cd51f1a5c12d9cce8159a876fcab3ede4d61d8d2051cfc2386a0ab9af2fe225b1722f8df931db9a2ab00b5877321a87e8e1abe27d6935bab45bf410ed531a66938ce520923616854656c141e9581f9e8c9055c950cc3433a48a6c33b1b2648601e74b7cd6fca6cd4b72d07acf994b4729253d7d03dfc4fa3f6523223855bc6094f9323f8587c8027e29a369fc6e49b7e47645a685a083c031968b1e411a093eaa7963199e084c9986a360f7b)
(pk 9 33 0x1968f536198e01c28713cb95d3b0f10d0b739ab633d8b47e18d8424a7f26c331e888ef605e58c796086068fd2411bf2e164bb192e8e29816f46fe7402ca4bb1153971a1dd872f264ab7e0952bca9f39a4f32868ab41d25cdcebbd0b9900be32548e45c347897312285e593d872b28f30c1b47cb9a83de6b45e55bd8e1c09f039ac9b7efc807451cc8e1c5c731bd3e4d7965582e27cab4cbf251358d51cc8e603bb9e98c2ec70493ccbc33f0a1738d66ddcb32d3b6e99993a9594d07810498ca64be196e5214a787ecaa9956ce068cef2dbd9d3315302a511edc0b8532f2a093389d2c4618f3f7f12ed0b61770ff493c52fcb9d14c8e1a373a9b26c3634cf7c6177cdda9a321eea134d85365266276199d3b43bf2c78b58d0b3db9f760d7193d6cc212d8d959df465a9)))
(br 121
(pk 8 25 0x1721ef2c7e848e1a2f1dd6cae1ff3964b604d4d4621a573aa54e15fb0fd960a2d19d2c950254cf59a03ae3d6bc5ddf9243377e7742ab0141f93ec74ed9d3284bb739acb7c36bc35532bb2d0ef7ef885e886850a7e666859ab698de4ee71abbf9a3da7a8f548375e37b9ff22996c677d0de5b0ae7f73755c0597a712d4e5f842993e6cb8d59d9f255d553645845a4f6bcf6a700d928c86539799fee7d9761e945bf3e593738d49e38b91f349577cba2d1df3f00b1b209e5d76593c47b4e1ed92f3d8505fbf3d57d5c8c2382b2365b7e9713b6fc22e60413b27bd4ccda70a334296d84b5ae17)
(pk 9 38 0xfa7a09186f77e49edf82e2d4ac534b548acfdac9b18b99f8d429bdf75961466a767e2d0512a4e1fcdb18d596c9b3814f119cdf9e67ad8272d8685ea0083c1769dbaa4bbb329a37ab8de53846f2f11cd9e03426b9bdda6575cb1ec9b3cdec72e5772e5b17e17e45aca33cb65d8f12b94d2759369acd8f06b2e13117d38329f8de1ea77e4529de17b8bc5bbb09fee8e6905439e91ec8ce21d27d3d1feb86213fee35309fb0c46a9885e12e4fc6aa3e08b963cd757e496f3621fe96fc35ce90b4f6f14d128deb64cb7f19257b7e0909b2cf36aec85f8938785ccecd59f83c8f31b7e5b1bea6558c7483d1c29eea9b1bc5c2623d46ba8d841632ea7f348e13825e6a3cb14da49e676b88782b6d79f4824f96c8ecbb265c651b19c3d093311cdfbb02d38ce5a61294dbd8319385cd2380231e165e685f33dde996a6997bb6793a33cb9f5ae65e7)))
(pk 0 0 0x0))))))))))))))
(br 121
(br 160
(pk 7 33 0x3dd8435ee8cf6f4846fb70252563b5283a9d1bfb9a926b874cf1dbdc6667e1ad85b0ab74f16fadcc8bcadf98e7668bda2a2431ced309e79ecb3ae033e93c1921a735c1acb13f054e5e4f75c83659c4a563ad89faa37fb93d0720e1087a20db33efec37a5aa92f9ed0751b3ee3b346f9580c8e3d0f6f68dac191876e9e99d7c252ba6c6ea9bac3eefa1cba8a7763)
(br 118
(pk 8 37 0x4c26e44f62633c1cdc4e8cc6fa2da60d85437bd4ac5991e186badbf524a2d3623de752947720511ee8273732b76c20a89acadf5c836dd25a969c7d5bed151acdeeeb02eea1306ff4b3150d02f8426dca947b4f6e8ec2d2f2ab9c6a2f4ad65924fa913364a751e1cf5b8d7fd25f539f5523564c96c9168bdce0a430331d8d5652bca24bd991d9f12e9cf63dd552b3c9ef7f3166a86eb2dfb3e9cc516a564c7aa7e7610ec8b7d1a88610dce96619ed9e9e25fb92febe12821febbe7b67b69569b54d0e772d825158c3e5d)
(br 112
(pk 7 35 0xd7876dd63258088f156ae135cba8ce973c4ce3f29a4b52b08f7ad5f319aae5175e9968945bb4633c107107deb4586b24ea864b63569baa20a8aee289573989e3284cc4a2dd2ad3267c6e3a737ef9bb47687686a13d31c9d1db655a353ebb93dfaefa73a98d176af2a1bdd9624ba9addf7ea0b1cd87aed19a1cf6372da9cdafd82e23)
(br 138
(pk 8 27 0x55076eaca47275ae8ac3659f53cad28bba5cde575919ecd4e619ac94552f33be367286670fc59fac614cb28e5dfa1556acb74af531461c1add4baaa73316710d9b8ec343944c729a5d92dd5153c06d31f87f5e33aca1d478660ac7ce0ce84061343a2d9cd8044f0eecf46cd1dd539730cd9475a845719867a167e73cd530a945af29a0304886b53633f392cc517722bce62cd948e9901a5d4624b5ef337b9d163e610a3087684ae1f54ec9e715567eb1bccab09e7a862c43d5a6e754a732889e51d68f8f4283f6e35d4d0e0fcdacc1)
(br 134
(br 155
(pk 8 31 0x13cf6029af617395cab6f0eca4427d0f16826382ed310c7a159e9645aef344214fb79b7efdba944c769b9d569b2bb75a28e68eedce8ae97c4b9914e5c5e12e96f497cf74e0173d97c3d718ee714d87be3347e7db568b64c576f179330ae152f817be19b5c6f019f65cd1b10c3b6bbbe969b69917ce458de5c6f7b14dbbf7087dea66bd2e0527b792f947a0717ebaa54f1408fae065c5d37738b4fb27bf26acae7b7b8bdf49b3740acddf886d7a1099bfd310b13d2b917ee7b9b87a84efa2df55353bdc6e57415d3a885ce9e9f43bdfb4d14bc573dcff5c313f029b9ed15042efdd9)
(br 123
(pk 7 24 0x17b9d72eacf86b2dee3f43915af5cb3ecd0d1fb394eb24f77d1608ba2ebd02179759ab91fbeda2597713e33a5f9b05f152c5b0a597b5b80a29c517e2f591f9152a65fb9dc8bae7d25c3fcb0213e075ea70d67f9a2cc5d10ffbe15c6fcb0abb421d65e2976cc215b97715564b86a09ed523db79cfbaf709bbe4be8d8b6f72712fa36ae5397e1)
(br 119
(pk 8 27 0x2a65d8fd461bcb96eb2b6df9eef4a35cd9a1be106f069d967d9d5bd4add0958a37ad8fdbacd615bbbeae143745049bdba8d8b5664eb22839f6ab6b84bea19bb5cdeeaa7659045426055d287af15753286fa3da56e811e42a69553851e51292f4364cee25aec0bbf1eea70aab286a73e93ac955f3bb262fcb459efe6964fa05f73f6ba1164f7efb7e14d6d430ad74b97323b2d1b44a4ccb7dd8faa19bd4a8a6bd65e96fbbb2c0b536102317d9059a8952b54d86972e6476fd6596af160dd14376f1bc7f96a9013dc97ecb7e2dd4cf7cd3dd563ed9b4e15aed586f976696e97c9d1565b3f6bc8975cfa3c92c660f56cb22a8592d47976df8bf6ea76a73ba86659fb34f7c253aac2952337b)
(pk 8 29 0x12e4f9ab1aa6cfc979aa98a64bc567d52472d9433352b870ac283fa1fe4cb6b2864919df497a75908bced94ec126ca16a30ac9b5ecd2f37fa22deb8b6b2d12299d16f5c6aa76bc579732daf3fcf228bcd5aa54ec98495b28f473265b2494a4d9a22ccebd86ea3f6bb112ccb3567fee689bc4218cbc537cca09af668dd3c058a8e5e70c8a3b37e7e021e8a654aa9a86852d87df37f930dff7cce84b4d7b7e2ddd2649e29a28bcdf846fc17f659fbefa1b90fb8cef62137f169c37e3f4153b34c50a6cf6eb10ec8bdee971385e43d4de7dd7558cf99f147e1ffb89fae7c976840fcc7cd1aa9d08dc1497dae7c86976d173cb8b396470edae1357d72eacf9761a7cc122ad855ba3e97785bf77))))
(br 131
(br 100
(pk 7 21 0x11934263d6fd7238eff4ccd7dbc5cf9759d544c29f463cc479a4f199fadd6acd7dd984b6caf635c7ffa431bb7b1ed3df44f7bb10c487646896ee56e2182234c435febd2dec8df5468db99af5f41323fd9fb0196c8585724f6fda60b80b9b91cb8639f8f6433177bb0cf917ee3b68599cdba7b3173293c6e178cc43315b3e446c3cf)
(br 178
(pk 7 19 0x36799cbc63e6614f08684674673c8586f73127f568a2dbc5e709eb7f4910ebc670b85b1de98b667278bf1d73c5b7ad165eb9737b92f9b8a2371fabe0bb5e33cf4bc4325abfd5fb2319deed7f38fd218437ea25598fd9fd7134bd524b316e82efda16e7231d7842321e7843cb2657312d3c7ecc5e64365e4846e7d787e97a5c86994be04218d)
(pk 9 31 0x61919e9fac22f27e614f10b157dc73ed3dcd7e10bb46cc424f7a3d7ecca0927918d791e681f7853ecdcefd7c96673a5d4ab6a23d6d35fe63a91e9b39fb1b56cbc6b9bced128b5961a9597a2c066d3ec037d6442a3ef4c844be2d019fb24b6c33e5ce4b54b5e433f66339837c0b31d964f46c2491c5ab6c31ba12888c37d36499443798be8cc225bf685925136a65ced3108d7a15c89d4a1306d16a30cdbc43317edba0de732ad8d37a26b0c8c4cbd6197e7810d6e6b5c417529bdfb08d712ffd42d9e95b5e5b279b555ef2e3b35e6bcb64eb3c6a292f46f5b5bec32a91b444a8cc1b1e8d0d7b7bd2db5c1b853cfc3f68cccc99b34fd0754a58a4a106de66d7505d72138b1be32dd10866fd6208e93ce1898efdba88d841b27b0cb67e43673eb76657b08c658d77ef3e643b2f73a0ef4c7db29fa1703bd721aa933af9764cf6e7a7)))
(br 155
(br 116
(pk 5 17 0x18612a931dfa8d8b54e23d3b69a28ae0bb1d692c8ade858bacadd)
(br 76
(pk 5 17 0xa257098d49d0edaf57d9a7ab575d6bcc585e6650e2ce77410eb7467fd8860901)
(pk 9 36 0x1038a24535d686c51ea2e8ec8d87f56a47a1725dbc6707ec50ec94f5d55a092df5d1feddf8bba8f0aa92c94ae0dbabb9bf2a2d7378fd97638f555714a85d9e3d3ba2a0ffb373dd5aaa3bfed4a7ac3275150e9e2b8e8ad3c5492b4eeb7c6ebafd8668202fd04d4d4e9587db5c6f5a430ba6219a29ba944367a8dd41295a9c261415915863f6135b7ea9a1c177e847be2198a92820975016579865029dbdc2a15a94d6bc89d57166f4c7ea2ead83304a755985caaa7cd10eaeea5d79b3eb4970edbf157a9ed999c222731d1417c237d9d27606e95521993a598acca31cdc172e8983ed8e05d5714acae1325c2ffa07785e6a99bd4a014f0916c2979d546298fc3af3313799c120a7e82b5c6fa76675ddd044acea70edfac949d4b9fb415e4cd1b2684dba8acd14d5a62bba6612b544f96193a1d96d04530e82e279f824ad625528809b90ec21961d865632bb805fda7504a178ea76af90fe656fec1d8a56aaa29bb5e5c0317996a605c99a314595a6f33f4fdd4ea3f1981766604a22f3986f842827cf01aa415eaf8bdd4269b84e82ae6ba2899e15fb5702b0adcde8f8a20d979551acf4bcb68a41d8a78740b9ba7637c3e8c8865d825a7af)))
(br 123
(pk 8 26 0x18974b3575be821992d4ecf0bcae431ee88ce530beb42f6d09c7c1a9be5cdad13b8434aa86aa6e3d1b4a24b21d90f6ca0ab59f3714670ae8aaa9e33ad964bdbb3cea6cd726490ca68540adb84d36ef9ebac22c9598119d3333c661fdbb38df51eb7cf504ba1517e4cc05e62d5c886065999c7ede3be9f4617965cf1f086824e9bc3375a8cb66e15cba9b27437ad64575b1be8210d362bb39f835578cbf437efd6e313602a55967019bd9e774e65775314ba9cc63fba10c33d68866f5951b44336e82b4bfa4bec3b37acadf752f25994dd0edae990acde1329357c7e656302ee638c5e2a948587deae4a39b2cf7c9b10c3f07081bb1d6bec375d7984cc4c7369e9ab67d32dd53a0e65279bcc79e677b)
(br 119
(pk 8 32 0x25c146baddbe4ccdcee1bd6ac93c872d844cab24f4eb8e2dbd35c120e5f0379281299c1984bbd56c3aa975ae6156a1dddeeb26bac9f26b328256cb7ee66e51c6fa96f96fb382bc2b26633d259156812a8f41ecc97087057d0cdc67b7eaa90ac99b730ce9d12620b3b186e2acbea3c87b72f2b64f1d946178ce94ad05a7165df63372867e19b5d46755b329ad4ea527e7c29ff4bcb765dd29c0774ebb059f27ac8478deb54a3e7ea58ceae597b974c959675695b4651e5f358d6d75b16c2415b9216b23e2798e288fb170b3bac7b313d8d5c0b4e2de71a98b7cc424caeeea5125bf0487c2a37d191df0976c7af0eeaa758767ca444d3731c1b3798a8f6e9949ea77b)
(pk 8 31 0xf5531fa64c72d8dd1b5692da6673d83e288f48667c7d4f4a68be49e376bd055a7b8a26e96df0c768b68933b855ba1b8861b9e2e371bfb2055f2193a4f64a7741d75ba16808f89e333d8f43e2fb3325bf23a0aaa323767c17456f9b68f6e8337751947072cfbe0dfa20b6e0af0ac268d9b61cdd153de787a023e4e6eb385ab76ed6e318f3c1566a74b99d155c0a6528e0b5bacad15f754f84a3c5b5bb3c6da72dddcce4f6bcae7b43efd6fb74d7d4dfba8eac977e370189c8632e98554a2f09))))))))))
(br 95
(br 89
(pk 0 0 0x0)
(br 166
(pk 8 41 0x6a959b224eb3ca95492c06463e4f57dae131d04e1c79565ea7f074071b35c09b4599193cfe5a2f458ff8f3396652ed18f76db93e4707681064726775c7a2a8c4311fe8d4b6efb18eb46b26d3f9d4a4024319edc4eaac7a295d2f876c582b4cc5ee654967b63421aa70aad76e988545e4666b17124a971171f77173ed67c51117bbbbfed5e54a871354eb72953e1aeb5f979a1cd80e45277477625a0d964cb912e42a96bf33efb5a257fee552f2bfb34580dd7e9687416989c4cfb4b5c5e29076cdda0ccd8dd77cdf5235b93e1ac9799ec97fadbf7ec17)
(br 111
(pk 7 30 0x1dba5fa8b69b0d8f3ea95eea9b5eefa8d4e02c68a02e345a28cf8054699de52ea76894e1cc94e27ed3b5eba95ca765055fca7c7a5f22decee87195a6b6230d32a25c8d2b7ebdc77c624a1c3b91a8829c500e1a110a900e76a9744966547a24c0bde3deaa7136bf0666c85bf)
(br 176
(pk 7 35 0xf6b1e0f179432d6375a5f65a3621a29eb9c191c8a59c7b61d5f27824d6eeb3da149ed7acfa29ac296eee63cf096f6a102bd96e0659c9316fde6654c75f8afcafd9cafc7496cf8333603211bed2655d593e828a9db4de67b25f2305dfb425)
(br 191
(pk 8 31 0x3f421b28fd45820584c6f8bfd36931969237e1815e9b49d5392e4be955118977d8d44ba7fd77843c33f724da417d2f6bc8255a492f93dae61a9d3a3ee5da4fd5134d4ed728aac529c2e6e450d7f48e7d2174fce3564aaa752e0a476967cda29299d39e6a22ad3e9331ca49d74e7cb0c8e6ddd099728aa725aa86c9e648288da6370f0cff9117548cfd7a0a0bbf9fa4bfaf12e72bde23bed90475497cfd3567cd74f08c9e7f59970789da2564d2b4e3e5f4a73ef39faa707bd8f90d6193315d624b4851ec431e21b0bcf67f6188fbc7d06643c930c2fdf52faf63094525754d8d6e87)
(br 119
(pk 7 26 0x1f65e5386cb4728b13b27f46f97604ad241a3310b4728b0f41c9e55135de7d51b49b485ff59aeab4e0f099b8f1720fe9b8d41e414742ca74e84d16ef6ecde457dbd84b230bc367b650e59502a5e02b945bf20f67c9e7d3adfaaa8b77a0e37c8cda65437d8a9c4eddb5efe27aca737e43378bb7662654fa456bd3b14c1eeb6bd3802fffa37c5dbc252b9dc528775)
(br 123
(pk 0 0 0x0)
(br 167
(pk 8 30 0x72cf2ba9a7bb387eca6bdbacebf2aac8183a967daefa2b4c4b8b21694119c15ed1952f833363d9ed77ced012bf4f08c2a9515a282d2b76234c436b89b6e0a1d1bb1e6e9cb9cce8766b3e82420cef687b701f3515549e2d3edfa3977e6deca69880d3e10cd944fa5340610832d39b108510e7a36ef8b3397176eb2d9f0579f6ae4c4f634afd950a55fe4867328a66dfaaa4f85af6a3c85960332a0ada126f3)
(br 160
(pk 7 41 0x12fa79ad32624253c46b6394d04335867aebdee4b7980cf6a98441592826d6b8699543c434b82c253edaeef4b91c1612999876bb378d7e673b1c7bd4531ace536373dedc3907a7897cb4095b74f5551c25c30494f46aa6212a545ad7a70c92c0653bdb3fa50eeb2b8fcee2963ddf65a290abf)
(br 181
(pk 8 45 0xc56e557a393586a53d5cf06aa3048386638b9a560a7dbf5d61de925f3f5af7d1146a3debb74b99bb0ba70ec14e7a310c97cfd7d1a6ce9ec3c7df72fe1283f1275046b4e5761aa6f76d0c884b154ed7a2da27c9675acaee71c9f6af211368725773b0d537badf3c4253331a865af369bc8b8e44cc25a73d73a2caea9e964a8965c551ab3e7c503c256bc7ea2c32aa458793c516b212be315537bb9c72471a3095171321963bac493ed5e43584aaa1327dde958494b9b7586197bbcab45533ed41239fdf922eb70ec495e5b4097e28cec256ba9d3619738e47e2a9bf748b4ae7d3dd957c7e32e3c52efb2cf6909dde60364abf)
(br 103
(pk 8 35 0x20e05bccc5fa95e041eeb9241269eafac95e190d55ee18a0fb93ef174ba792b19a437ec561b7554829ef75d89e27eca3964fdc97d03cc49faf2ce8a4b26cd3c97dbb1cbf5f61fbeac37defe2f3277e711ca84cff5f20ebedba7d7f35caad74ccabe2e2d12e64513c44b3f112ff5bafc98d3c2577c32afb3d0ec78a4ed1f8b34c9f64f874ed54994fe29738e4b38f0871663d9c1943cd892f36d3daafc7a840677)
(br 155
(pk 9 32 0x950a32ed1267374c47a9cde26754d30a1d544c7b215e69c2c5cf9c97670ddec7d4f35cfb393f5527b5c8289299144b9d7f712b4e42df27e8ec5224abe86e55fcbecfcbf89aec803ae9599cb9bf49f3733e5933e9f62d07a2539115f59afc9f13593e4f2ec7db205fd44a7c99cf6379efddf6c11ec3b0fb47295a727a5612531c97c4a82cb8f7a2d7b773c4be82a731cb95417d4acf67fac0514436cf3d8e44f14c70ec516f6bc9eeb1bf790b3d5b3e3da56a8f74e033628953afa7ab7d86e0a9e2abd8ddbc6b9d9afd66b932474ad44fa6bb20bbe750b41eaebc17f32f56d788f665cf56126b8adf6b8df3d85784309a2cf61b2c97327c05fa0d8b9cbb3bd3acce7c9767d1f6bdaab75df8709452574380d8291c52ef6eb46bf2bf03278afd454b5411ded7f05f0f7afdfa2f6eb45dea9a1d86d247e729301a17cafc5f1657e24c4e2ef9f20875ff541451ebb5a60c9ed9b7592dba63b38ae28dbbd545e7c8bf689452b33b3cf67b8bc9eaad141f5eb30666d8682eaa9bfed53a293eee0326767cff6acda60a9dfba94fa877ea293e0222f3)
(br 183
(pk 1 0 0x6d)
(br 190
(pk 6 30 0x691b9ecd6cf0ed8f4d93e1902d057da7b32aa91cde23d925f4d8647276af315df6590975e25beb5cc74bbadbaef63cd6d20a1967b0d6596032ed5fd3b245e5714abea9a1c7e1121)
(br 100
(pk 7 33 0x3acde12877f41e35739f4f6c367c3290d072e6a3552ec97dee7d45946d69b212babcc0662afa2c75ce7b8a4754c7e25f3faa6f75936bf497c966b6790c043a3c5d6aa5d80d169ccfea9bdd46953f4fdcecf9ef49da32d3bbe29439ed57ecb2ca1)
(br 97
(pk 8 35 0x2e7fac923aaa0b7497cfd7d67deea9aec0e483cdeaa13d992f993e7212a65e85caf9b01c24c5332b9d9c4ca5c86fa595ce28cd73b7612a163554ddf23babdd2f460f5ce4377a091d55baf784bf902fff5af3e9ecc84959f0792fbf9fa4be7d7baa68b7906e7d29a23cdf15af55597baa6fd3f92536392b8641078af73a254a89d933d758363c612b0cbba707b095a46ea9bdcfa4e95ddf590c976c93eda2859fdeced3da8763cd6afd5f259080c223f)
(br 178
(pk 8 39 0x738dd148e990ddae7a1b8ec8e7e252e93f14168a16f2a370ed2e25e4c8eaa75886d2a7d72f3492faab26f268f7844a432f2df15698dc97d544eb4d38fea7e75112f89dc97c43769264bcdee735bbc8ecffc8d7a7cf84353ebc95e37254a9c914daf0250f25dafc32a9046e1fee4cbec2577d3619439da7b55fb1e3f1ce289f2d1d714ee21c5baef7baa6c3212a072669d9210f9c532e6395e629ce8b84be436519497dce9f12fb9d534adbaeffd2389907e953aa6c327dfd04491865e6f1bb24fb3fa2c72cfb74caf364a82eac716831f4935a64faacd8cb8f1a4867e10c1ea9bf453739f6271fd943b1244befd57d044ea99eb1c722d1fb1ece10fbecb43b6843292b9080c69b39ed7b)
(pk 8 36 0x1574ccaedf63529a027e9692f9152cfdc93dd4fae34bac050b25f6e91d86fb057d1966de6729cfd7d9c896c90e7c5d947ebfc5914f1735c1598d5d6c3cf897f5e41cf7b3a1e69033a76b9b8e5ee67779043e2533e6f53bd9a4a69175ccaa319d64a2cf6c33fb5f9e5529dec8593ee759f82c933d3aef61bdcfbce0e60899d3b24fad790e12a6cae290c8455f1a5cf09484a53e786bcf10c48978e55f739d4a5e610d095baa9c5937ee03970730973e7b39d572465ef897c4354ddf14bf5d5055f672bb2ced6d211a5e876b6b39eef603459f841971f92ea74c8ff3c4935b69f2cf9ec769ed54433daafddf6bd968a36cb9f55f67417de64bc947b4ed87))))))))))))))))))
(br 118
(br 132
(pk 0 0 0x0)
(br 131
(br 119
(pk 9 35 0x4c4b0f0e8669edda360af1e20581fdcc6fbf4054e02c5412dbd3d1b5385a2a1b05614a7b7cc883ce5725bf1616a9cbc45e3b587d995b90e262e04a83805bc1e0af730ac1426522794ede9964b7eb905621782d1e91891895148906a91b76b719f83a78a6b767dacb7b9d1bcbb5b968475218ebd184614d638f6e1e459bb132ce5cfab2156fca4b7cc4c71be130ec0b3ebaca7779f456269bee4dcfd0fb376b9f56f918c429aca9b914939725cfea360da922d0ed163f5148d88fb05652e5ac838dc3cddd186f634e22d249c14d3cd59261a2a2c8ea48b49665336abe8c5957b0a32fd2c94de2732a2d49a51521d225f923514b76cdf74adceb7e6d0a46a821c417f481c2a9592a3577b34da0ad66bd50565cf75b8f22d016ec72ca96e2f6fe9f489cfa237f0bb3dfe99554bdcf74f59368b7f0e1a64a4b5bbc1e05dfa94ffba2dc6f054dd73bb1e6a92e1e53414d58b1c85ace11cecf74b056e74d4292cd39f6bf5ce8e497129163773ac46f7b3e87929acf8e48e674edbb3db2baf)
(br 117
(pk 9 25 0x34fe85314d2516208b5fac3aecef3a47662fd04e746faa52b124354a7ee9df9a4220f27b7e8392310255be230d416fc2bc551168ac8a5d49f0d11bad05ba3feff3c67b493dd4fd37554bb4516cf0852c24f64c6a0f29f7e6729373ebcc070a209fb677e8a958528ba237ffbd6093bf3f75e8b2e6fd2c148b92c3492cd46150993c3895747bcd2c94ce4a8af779a457978b92c2b313ec49b32cd3cb30f30d24145fa0fb84ab2505de2fc9e393382e965445d5599f179b5c341159fe9954b93ac2a5457bbbdf4130578c46788d8804ac74bad9815faf338360a858a2fc0af6bc2a521a592c45f660b3ddaf417dfc14976ffb5a714ed9265d2d7868166edfc9a1488d9e19ac2f86ed21ca93452fe0af67145b7c8ac580e26ee6b7cd7e3a7302c1b41339956fc45f81b39050498578a4a24905e839b8a4d7b7efe0ac9a480a89d989a0d8a4df0a4376152beac92cd8b9f4b3e236bc42fbfa934a6bc14e75fc9d5252b1bee714a937a01ea9ea1472cfacd4e2f738df04cdc0b04fcdbf585f0376f9d692457e8a8f73ddae520ce9d2e7e7f52bd2ce2113f77e6efbdfcd7dd6d)
(br 113
(br 160
(pk 6 21 0x16e6f052a6368ca0e2d176490adb96eb23ca0ea3298ce72cf5284cb3ce612f0bc0e90debbd78f51cfaa7)
(br 178
(pk 8 24 0x1723fb7e6e1bc586ff983b9d88b37fd289794ecb7e2d98a3325c878fd377a07754cfc8f38c26f6e25586a5932cf24515b850d6d78a45dff7986ef22bbf5cf5ba7f5e5b4f56c771c9d3391ddeeb61278daf5a2257df5c688de6ad7244b7c217fe4fcbd0bf6b77848b27ee179465654a7e484cc2fa90bff26f6784cf5fb9233309b8a2ef23b352b3593da2e7515fa8b1befc688dfbbd764c762551b326ceb9268e63cbac1e95b9d1ab3d4e1226e1dcc99e68a559a95badde45efc1ef753b0876379d80dc6428ce99057ea2c85f35b0cbe90d67a644dcdeb3bbb3dd844ca454e3c88dfa0f1a8f129baf)
(pk 9 26 0xcf49552a0f278d5fa539e4146e534551bd987e78e95a9f5c8eef18f86291553538e7927db8177e230763c7f4da2b1a5447e27c46ec35cc58de0df7e8ab923b0a9d1659a8f1dec4abd2aa952bc73a1e67750990b37279edbf1588ef47b2475e599145db0fbdba9c23c309551d25277ea536cb8da666f4de8593a4708d51bd8e55ef2a8ec5dcac8afddf9cef5bf255c325c8c9e349addebb758a6fc8f9fd4c86e4647f7216df845867a6dcf8e751c045366957f75e4b86e0f4a8774e7b83c37fd244ddb5e4f4579f6bf4c719d3730ec13a5756e4a255e74a90f0ddecd22385f67e48bde34b393c07cc267eb349e1dc4a0f2de2cda7a7b17e48724f668da19a927b2ee77e552230de3cb3497dde927bacf47883e9c2dd782fa7377149ec30cd2bd923362dbc8be75494e0ce2b5e79aa52515ecfc85cf11652d53dbec7bf77d)))
(br 197
(pk 0 0 0x0)
(br 103
(pk 9 28 0x2097645348af2514e9922268924ca9049561973b9a2d736f914748eaa4cf582f99643dee132c91df9a7844a513e34eeafc84516627e90ddef71d83c5441611dbf86b0cf4510969e1caefdd2b18cb8def445787aa6c86bfa7bd24a42f8f75da567ab23cfe4fd03cde09bcc6f9be08e5faddfb96fe190be79bf7f2098e9731724124a29587964fe5168399c5a650f79b346f80a927f0e81f170b9c2592aa2257f2971e4c9312a7d8f35451555cc4a9aa64ca98d3bf49507bbcbb64cb3321db5f24c9e7454e4bd050ab34fd3522cb9a2fb25d3c8b8664fe42d6bb2a3107d394e6485fae650782d961a5f090cb2a929c497592c16652e958545a2df358afd1bde92fae3748fefd0173a6f552640307b309707a70d580be1e5527d9d2a81fcea9ec8fca929f5253916fbdd9eeaadda2c74c995777ce1c88661a799dcecaebc454f458e2ee75fa6eeb9ced90ed30be7d4c9fa219e2a720eaa53c11ff75ce9f6b344a0bbb37)
(pk 8 25 0x8a29ee2b27ca2b0f4d99493fb777e3fdc97b3e6f41cfd678274edd13a0e6fd729c7ffd65458b3006cc24d4b714541f4ba8fd2f114bfccfa6554e83dc8cb9e4303c287beb9fcdcddcd2a7d51bccde1da2535d76539682aaae4d78b3733e649f56772a361995557e422f75e4dea92383fbc40ee762ae2eb6927c341edfa39951693a7da77734cb0deed13ec15ecb26fc5ec4e1319bfbce6f4acaa47a7208a814fab3521bbd0dcbf0d77a9d23c52a86c3c4223ebdf78d73777a884eeccdcf5725e53b0c6bd98bcf1f451fd02b79952b5397307cb8f6b9178f74906c5fbbd2b678ec8c13028b4a70b5bdedbaeb4b9e716216f6e759e827d6eac829fea8f57611a89b8f23532ac94f10727d542c19cb8766547b3529f26524b54a7f10c1faf))))))
(br 119
(pk 0 0 0x0)
(br 159
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 156
(pk 0 0 0x0)
(br 116
(pk 9 36 0x32964c4ca6f16f3cfb39f1ab99c1e33d5c293befb8e8b38e5277cdc3709848cfb2955f483c664aae34d573d245f8522237748bfc2272a9173171d534391cb62990fa45f84585dc859f72f815c17c47a4a1c4e11b1329fed32a116f1844d37a8ddf3edd229b3e45c1e807139f454df95436df893c34ee6b1aaf22da7c5f8a59f03716150891d0ecbe277a3e77cde13538dc1e0a09339941b71c6f8b63809f39ceb283acdfaae6adbb53adf3ecce0f2e62c2a46dd149949f23cdd7e1a58ebf255726257e23830aff5e8f2bf1532ac6b96bd717a57e531e5e63e57e527f4d9f58f09e8811f19dde8bf6fc571779077d621be132a7309a3b84abd7e3ca9d430135f98e77ba3d156bf41bbea30d8a6a1a9c792d89b9f13bafcdf107afe6c57ede29b441b3d288569b0f8d7f4977a9d431e4d64eb93f8398f99de6b7dd663b1e1382ea8aad)
(br 137
(br 155
(br 111
(pk 9 25 0x83c623d96c93e6f0ca7d0df78fa65244a7373743c06cdc240dc59a55c4e23770847900777d5273ed3bdbd4ac94120f1b8deaf046529faa0cfa37f7ac2fa01f8e549949a329331977592a2ddcc0b911979c4d3783ca957d261b949dc2bfab1559464b555ddc896563beb92aa7117415cb7904df20f78ee1e025410a412af795ba5c727d5364af579f029052b42d97740e2ae524155ea1176f56a09b8accf0483c0b6e94efa6ee1418ae4d7b9bcbf2eadce8b678d6ae4fa08bf3bbd1d4facf0a0552281ddcc478a6b3134128302e1a48951e80b77aa3d0a1d899c59f68f56c65d70269dd497550d95a0ee9ef14e392f24dd777d2b4ed327d94c752d93a248049a994ac80385073aa0544b4e53d1be85bf56b3138167708fef0480856cbe3d8b3287b115c8e44ac8948b283a3892a18d55153991996bc83e4cb6a32cd4a0d968dc34f7996af51dee457612dbaae5df1bee847a59df0f9b)
(pk 9 32 0x26c5a7518c2772ae0a0f200e4f65711df9bdd26c441e5d54a8b6fe8f138acddcd6f89c02f8df18c6fadf9b3feee78f601c7a12551b8bd326f3297259bdea0985000387b11de2f01b2651783c963c812bb9ce6507829ff3d399bd6fdc82bc02fb68b189c77d5f74dd4dd2805f1beb8e933bc7bd472833f8f129a5ceef1c16f3a65c72e4dc52b12f51e4dee8a68539c2bc52706df86c17dcb9d6facd71138e7b91389897653b71ca537acc6e39dd0482d2457026b267bbb198ab809bd16180ec73ac45556a716357099bf9cefb5cdc141b05777c94c782f86223de6bf1c5bec62663aa60de7d490bfa8df02b49997741f722b1a4eeef3d310e89cc960e017c7b4a6f5706ceb36020af3383ce78b5c41477dd02692526e38e45419f9293a17b17531dbb72152e5e8255c5ae383c04634a39268aa2bd915c5e9d71dce16b38dcea1e5516bac5dc955641b738b4de0f4595c269ba3c14473ed64150b15d16c07aa271028178e3733d24ddf3bd0f2ee35c9eb2eb72a4892aad245e377b44ee0a2a2e73c6e572e62dc72930568ee94a9da64de671683d060d9347da9a15948bf0264d4dc1))
(br 111
(pk 9 30 0x19506d365731bab3588e5f8740d986df44ce22a2726c129aec366df89a2ee13de42fdfb97c654a42920ede65049acfd9d82db726937841b2e5567a8df6edda6c0b053140f931387597c094bb1cab3ab328096fc4f8738acd79529ac8e268bf8335ccabf5652e353593feacc9e7c23c2dbd048a41b0adbaea4d35d5d163d75511479c26d69ba26a58dc7a2973ba92bad0a6bba9e9684cd1ddf6526c5a0525eb4a67d80b9c0f4cbd0a6cb4e03b5a77017bb760b0641a3901c4f41ab9063b15cf48edd2039e2df9af4efd412dd505cec9eacaec4fda822fde855bcea750d88379dd074bf025df0e91756293b8093ef5754824d2ac1b2f8b74eb37d028ae413d596fd73ae27016891e6554950615f74b44ad675c173ec881516dcc82fae753235eb49a410f0b4cf95d862d5a52e92dcef726156adf74c21e2badd88ca418b7d20852f56ea92b05088545a2d91ecfa0a9a5bb452c12ded298854bce17ab5c96eaecbe4ed6c6215e902eeb7e3)
(pk 8 29 0xcd439f2a508efa29d951e41f767a152973897933a6556675e1197ddfa1a86a7964ceef775e88f4ca611541d0e62fdaa31ceed781feeaa0a878b057c3ba0f5523b7e1a7ab62ad9889a264da2f3b2df868ded1c26527568b034b5d6773eb3899774c75ceb43d687932f731952df59aa3c6742a06a9695f3a8768fe93c15aaa96119ccbe2e1112c464f21ac24bdd079f28708aa4295470be1ea931c8e112ae13c465f3c81591cf21e119d85a6ed5dd8b9a761aa5f39930e6ac1c558b8580f4bf70388530d507824f26110d72f9dd6c3caf3326101591354aca9e626af295a2cc2b8b9dd4aaa2583d2b8e6d130bd32eb86565f7380fe8457964cfe77337089f0702cac3b30b2ad7ad28f6e9bb0a4708b5c4fbd0d1f6adf711d9530ad97c1)))
(pk 0 0 0x0)))))))))
(br 160
(pk 9 47 0x14799c4c3060d642a04aceac5fd7eb31075fe8b3e423e7d14a3faeb8a86131499c4931daf08333a0c0c24d3b27422370fbcf0a0e6697db9883e3d55bc84cfeb262672bb78ab4b525b8034a5277951e67af83f9285983a5e70cf6e51e267f65f07abe2a65b3435660723883aae75909af267259ea176621d7e41849bd875d7ecb288861d63fab041d7f96aab2ef0d2bf2684996d5a1f61b7290371faff5c7b68e7c52a0a6e0cf4fed714bbc2a4eb7c232d1afc05539b2b91d39b5d07439fc1e3715f984bd072bf0f4e62d9595fa889a57518dcfed38a76f31e47c57f665b6b9ab79b0ab4a4de1d1cb9cf6126b7d9f6984cc774d6438c197d47a0f5fe30fbbd86a9cd98bab4c12cfb4506e4063c16f239ed47ac805b3049742fa8f27bcf09047d9c503814268465b7c1cb25f88265f47cb4bde4473d298b665f8231ee2ad7788984c7d159b5e5b8c3f92cf2c9e273dacb789ece2dd6fd9a39f959b49ab5641b2900c0e5b9b8de020f5bbf85e3e3db11bc9d838043e0a471bab4a78ebf0e8e54edd836bfec1ee2393a1c7e59cb1cc195fd695f85550851e761d63fd886dd61868f2b9049ae0f7d8f453bb482e6d42525f)
(br 159
(br 131
(pk 0 0 0x0)
(br 119
(pk 0 0 0x0)
(br 116
(pk 1 0 0xad)
(br 126
(pk 0 0 0x0)
(br 107
(pk 7 27 0x325dac30d44a2b5dafb557b9e98ecb77d158d05320de1ac34117e4b1b2c3e56aa6eeed01eed255df451ae78b5fb7baac18ed192a1bb4a5fb37b4d5499b3829768533d5aeddfb2d32f89a694ab7e4ee3ba863e2d7ed37061532ad3695b2f260d9c76854577daef766a2e8c4343a9c96b25b)
(br 125
(pk 7 25 0x194b7cd9d9a2957c431bae43e0fbb4958deb4639db1607a5476bf586c68a6383ddf7bb745ab92dc6c37329db4353aa8b72d329343b47cd6ce28b178edad5e5df2db198e6727194edc925d92aecb41cd856e965bb5ae5123b1bbedfac96c97dfb03)
(br 89
(pk 6 22 0x1da37b59539976a0b9d12b0a6b5da0f1aa747ea984ca2d16b3cca65cfda186f76bbe925e28edfc93ef7595569bbea701b7e5b)
(pk 9 36 0xa6b579239ad968b0507bb4cb52bd595d86a9bdcd68afd69aaa8d4e8757c9f64808fbbefd98e5b596300a87fecc63e32c392ec9fb8a5b539fb6b14c1fb925de83fd4c75a56a28e8dd056a8fa9cf443168516fba153fabecd5c91714d5ba621b0cd6c955368bbdae350d52aa813b552a344a1262445f8a6004b2fd6f2ef1beefabf9e8add33cfd8c7a6e1d516043a1a3797b700bbd147e376eb183d477255cf82d67c8b5579f50d0275b9635689dbb647685294be1a725da82cf9e93e69770ec6a34bb4692f967e834ffb47d4326492e71da1a3b47d3bb77e74a1d8d073f1a23f42d876ec7052ed6b319399315eea7555977dfb0196e0c55166b78c1ea99e9da2ddb8953b564c7648498df43949bfcd9bc155f5ca2d6f8e42b50e8c9ae6c49778dd533d0ac5f9bd1435da1f97691cd6a1cd892ddb0cf51516aaefb1bdcde15a755f31d96cf592ac065b291daaee73ae9886ce07c3ffd76a1d04263b81aedf3ad1df8e0d3f62892a183f8d0572ddef11cc7cdcfe3b46eae3b443bb7259f3589ea6aaa7596980cb7bf))))))))
(br 119
(pk 0 0 0x0)
(br 131
(pk 0 0 0x0)
(br 123
(br 100
(br 166
(pk 6 20 0x1c7bb7557c7d80978478faac0e2f6975213398c7d94030bd8d958905c74382bd5f1dafc292a515baabe42efafc3e7ea77ec1a8f6eb5d14ae7b)
(br 83
(pk 5 24 0x1e6a77eacb4cd89abcba96d8c6e290eb9c84a691d553b0ac221f3dabf)
(br 59
(pk 6 23 0xf68101cd88af6c2c7b5fb407bdb0e635bbf4fad737d2a76efb8eb21fc247557396c15eef29a15b767b)
(pk 9 38 0x2bccaaf9df0a1c027e6ad934ec522b6ec08d25d6637a873bba8e92efda6b3d99dde6399998d1ddf54c3f7e496634777c5efb5f8ca6a07a8e6b25bbf2b77bcd43329de5d8c4d5c956b7d204e23fab5f8d1e75f94e0d4efd7bb2dae0d7b457e0575fa2557cc6c48e55984cea193f0e7f07d51a95fcb85dd7eea1f50c1e4ab5607c80f8d46370131d932edd4067e57e9730be95fdbe3f50d6e3a69292dc0468035fa595f91dec3ed7e97efc1a9deed7659ed4f032a077999d491680e314d7e0d719ed72b7d2bc95fb58cbdf65bf409b9c3e81d794dbdcaeb9c78423a3991b9c04efe340e0f91e674b8c7d10a74bdc63afc6b2c5a3f031d75f9b852d7f8c4d2bae56e24bdedf8330f5548bcf6d918ded538691d521d7eb4b779a06f5f8687d54460074ab7afcf61a976f50dee6701e22b338166bafde2e0f4bacb792d46dda76894c4bc59aff9cafd8d437bb0a1ca473d7ea51fadf079ad793b89ab71d53bf4cb067b56c7b6286932aa6d15be058d5df3ecc07b27d057a8d2e0f81afdce9d99cafc3e672babea9a2bdddcafc683626867afcc41e8389a0dbf5ed72a78310cafca43a559eb1b34f6a1))))
(br 163
(pk 5 29 0x7d7b515ceef8075e839b63c5ef77e43a39668d596fd3787f0ac8b5ae9daa989ed92ad)
(br 155
(pk 8 34 0x5e26cad16ed3b0b6924711c0cffdfa4c1c7abb1f65e5b2cbe8fc9647693d84eca23d4d8993a3195543cf7018b4125ed9125ac96f1aa60cd941e1e69d27d52f6f3bc1b45c7d3713a651b8103c0f6f2900b3964efa76b247078fc49259ac85d2b4aa6dd997dc777d2aad8b785081b16c63a4a327740f55df1aa5dded21eb7e131979f44f9ebf5c95d3706d7669ed1ed27bbdc7596b99d3b64d559a1127cc4f71407d8eb104d955f64c8e32bf85e85bb0159d5198c396296550891dde517592f9c6e23b39ee5242cb6bf4dae60caee75ae7bad25f)
(br 183
(pk 9 36 0xdd8bd8d4e04b61e3f2b87f08f6c2c0fded098ddf954bbe1d1c994ae1fc312b9c0d3fb9c8437db9fbcc4b6515f42f6b7c0b138dcafbcca48ccac5e27d9c37fbadcf329a003a928d4fa8d8745e2657c04fe1f5fa2a9e0c31d7e57f2e14692b67d2bfeb4d95f8d77e0d158f0e29593cf69680442f6f29a5b8f80fddcefc93321d1cd5994d1694f013d1ee13e806f561fc66bc687f4b86bdf9cca1f57c76bf1b95d36a7830a99ea85b896aaca7b06fefdf29a29345082b1fafd9f17899c6358f2bfd25bada6e0caff0854f6d903da960f27b4cdbdc17bdb9e291b874726f2b87f0ac8b42b4ed54f65bea1fd7ef7473759f2fc8712107f5fc2caff49f426292ddfebf1398d0bbc225d8dcce2fea95fa929587169179f52e114735abe63695e45242655b01cd256fd7eb357ef22921c2b94d95f8d6ec18afd8ef2370e2a9a9de65b3f8fbbed163cae8ae75d4f75a25dedcd04f33da4cb2f0787f8c819c96ed58d66e56b3a8c04a3a3ed6eca32abea3df914c354910f0b9dc1ccb77ca4a9aa9816025116934ad8bf0d636fafc6fa6e0dbac7a280ba9ed62d725f)
(br 112
(br 173
(pk 0 0 0x0)
(br 87
(pk 0 0 0x0)
(br 137
(br 167
(pk 9 33 0x4ac0889d7a2492e9222f47a654a3aa314c5cec93ca565045056546330367a4b16ac8fd0708a7672261ef04ffce552f1d1aac93e81d2b2088a7659ad13194a6473563985868caa3d07057a76cf01b253273bfbb992d662f025175859d599fcc70cc9f51e691151f389a0e655292d2b6f1fc3c6e269dcc3f8364b396038560561b6f3b9d2c1cfc8fecd5a554703ec87fc92583c059402a492cad80767b4e2cb2ceccb448c8ccb3aaa71168bcde8384fcc1986aa67a298dc223c41e3900e927f1979d72a3afcc1b09e1b711c8cb7aa8a61992d9e7d9ab134349e0f32bd8859648f1304e0e11e06ad138b2f9ea653b079945e26b38b2525bd929f6a52593d5add9ce044da4cfe0f3289a4e258deca9db763293b440617a0e1360ab48e81d9e7b690d87e6ec95a4c1e058f84a8fd924f078e44e52b280d1baa52b78a600d946e16b7bac9629b5f6e552a8e99592558c8dfdc6fcb2a9a87e657d2d83fbca935a01c5ed59586a920eced479ab256dfa47f52d914d3295a71742c4e8e07eaacbdb1)
(pk 9 43 0x2991d2afcaeacc9b4883d924f93a5b16d8b9794f3f8ffdc6a7bd90e2028d83f27c7c5f545d58d7791f93d47d5217cbc934b6298d4ab2e4cc6c8ef40f867ef9c4257bf5a0bde55eab656010e62ae599c052bef2cae295876ef23bbeb7cfece2975110ab72f9873e147c2d97d2fc7217d64f967c7aa2b893dde42ce30e0d23963ff7289243a979bdeb1c38e1df714c957e46a473171fbbe7f67131c38c10ec413ed5c5cfeefc90be0224b5a36511ec3a56ef112df3faf22f3d1a97e173aac91abcc9e42cb3e59c44931d715e4530ec8e11779efdf59d1022bcb2d647feecf9445fb44efc3a8f31d8453d6254958f9760f9240b258cb83ee6b30b1720b1c1f5b22efa3447b4ae5b24faad10d9258bcc5c8b8664f217cfece2638955b088bf1df31c3b2741edeb3ee248a6a65e484f66f16bcd5f02dd65b1f408bf3dc45a25155568d598d224b874651ffb8bc7d64c72db099c62f47a5f9df512a898f4b26f77d2ad146ca2eb29354625fa384a8fd696f8113eccad1a32905ebf851b30f9b85c5884d491117f98f5665205627b11f79a8f5beb25b1484cc7422cbd2899497cfa5af))
(pk 0 0 0x0))))
(pk 9 32 0x14b05ed00b196dee6adf94567a9d1b77ded25d945ea90e8e5cec9a5826fb8f6e3c83a25177cb6c63f0f79b5d670acc5aaad2c90fab45b15de84fbd6777d66ea11e2cc501750fd28c782aa32f7c8b9ee919facb904f81977a18b97c12c9954f0b2954f9a751d3744ea2372cb3bdc7ad267aaeb0f8bddbb2e37af9a7be53d9b470810f0d933acd05ee4f20e3c27fd3f144d21d15e956f9ff755f453771e27ad1d71e2d79bf5535380967070eab45e7b6e753aa394964aa079e6f69dfb3b2d2c97e9eb01c0f1f6ecb36eca5bad8f47413bac090d46013716754b6b24e84c5e42fb764b31c26db89f577784e3a441ea8129775d67da827c8f6e039eb3804a417db99d4954cf50468efde4523daa1ac968b5eeb7b8534b8432fd9adc26aa7cbcd6f87eca08a71409d3c5ad2ef5be2910cfdfa8a1a5730812df824eacadc01b3149b89e03df0fd6eb71a5f))))))
(br 163
(br 116
(pk 5 19 0x597b49e259fa0e5737ba976159f6164f2f69187c3412c2c96fd9ead)
(br 126
(pk 7 45 0x1ed08ecd3f11c2b221959a6753eea0459e36266c4a2447d9792bff2451189c9e831b02c6433e144e8246773127e16f68473f81c7b45e666cd1fbe8f68d20bf26662775a758f14d9612ec7acd4732e6ea2f1caca0723cb8749745efb26839b1eda9b7ed210bda8b64cae6fd78b54efd658d53b07b25555a1f)
(br 138
(br 112
(br 111
(pk 8 24 0x31996411fe9308127e4fd51fc66d12ca389c3b77b7f32423ef5ea334879c91dbf6890acc3b2588e41ce5a45faf319fda664aa330d49fa30b77d86e91449cd3de67e334871f33cd0e48621a49c30715567d91577e1b434f1fd87f4d231df9433f972a967a52e435a616193d4365ab4c23f2cf3c7f1c5bf27e92c93a09846b8e7a19dc6ee1bd443b65bbc6ed7a5d5aaa6783cada3289bd2b144f81db7e5d93e5c9f6126c6637e49390799efc99e9e5f540ecbf7705f8beaa3b0c9742dde629b3502ee5ea91cf4ee40769dfb7b8e3d5688219aeea875f9093af795053d29506f549e8e7e37ebb33364df94d876d22991c38a2853679fb187e6b3221691fab5320bdbf0d923)
(pk 8 29 0x4dd9bccce9e33d2a10ecdee7424b1b4bad92378d68d903f2cf35108ce5dea98dc12573cd532e6e750b28bbc3b1bbc5cceddd187faf0d1ea84a2a36bcae11777e95362970c5468ac646137e623d661165f518a68a46d2c354ee443a21a1091bb846ae6ff26b446eb52cf325face6614b9677247264ab4bc49b707dd6a66dd92392baa6a36bca9b11983097a7ac83dbb6e5344e093aab96664b2d392178decc4af1cf33f30b7992c45775cfb762fd437f))
(pk 8 25 0x1e8b2caadb91dfacb30f980cbb4e622c3f2433c7ae4dd2316ec799708bd9f27c4ea1bf8eef30ec4969ad450624624bf514975a571d34a2bf65c39e70533c9e6e6535164aa179e5dbf23507308f40f5a231de5cb3321373e4ba386b15faa21f64d11994289764a646afd511b98acf731f60a59cf30d692a617d7ea9592b34527fcc23c57c4e612f372b6cd15927db2c066507acaa5bb5282f0f01a163f4bab48fcf33d9633aa075724b7eacd9fd3431f))
(pk 6 32 0x7e67637bb5e3dad78790a0f4c6acb73b5d545b360a2910d52fd0e8e4dec795dc756ace16fd921f))))
(br 87
(br 112
(pk 8 28 0x63754231d19952e323460f0add4a1a1d2315295c479decdfa0a3df785baa195d661f363e0fbf88412dd75314d98e2759adff3148798ecd19b31bbd68448ba53235238ab848af7951f23d922b491f0c1f457a0fab4956317a591564f49597232b4178f8e6a98ec315a4714c79635fe94743098cec44d5b8a4dc091197a253fb0a6c7c6e0fd7c4aaa9f65db083d1bcf08fab8e0f9fbf452133398833b721d78525d91c7e7acba9bb54e032d8f27b)
(br 155
(pk 9 31 0x31788f45d96191dce6addf1ab2679cf829ddeea77b40b2e0f16b5d5412ecbdad77b8a5af1ed7b77ccd971683d5552fd3f1ed055d87d5a2c80c7223c7ed1c21d8dc4e876fa1ceb92a5daa6d7a5c8cb3d2bc4e42c95d4fb1babe1316d6856d944ba60f3ec7ecf57e3605e72cb387e17d69488e7d8b0af8facfcc6f99c1ee714b0d533d31d1739bb4066ed098191daf01633ba8c5acf33b74431cb9d8f3da2f3db113a672b73c5e1f3b54e0bc3f5ba467fd1175f7a109795c9eafa2c15fa0f01d50cfba63774bb5c4331daf0a51ced3747cfc290ffb83e77636219f34e70af61efb99dba0a3df9cf50b7e8a5ec791df187ac67b0a77293548fba94e1f3708f0f18ba1b35f87909f5faca5dd54943e03817c8ea340395a57e3e57f8deea37d8a5afc796709dafc3e62d762e57faf63de60f1b8e402faf2828ad35b)
(pk 8 27 0x9e5bc3478f2a74e6cf8129ac7693b4d66a183dbbb6e6eb08a52f8c2791be551f57c26a49febf3cc9f1859bb58cc2040a5731528aa0be185da3e965267b0d1498ef4cead8a57f2e09e7f356827d83cdd0a8b7680a9cb6c61bd1899b11640d4e768bc6f5f95fbd8ed391e47c52eb33e928f4564aef13a87d407e674b3c8790a7b53bda3db05928f6d7c68bdbe601ea3db9e839f65d93e1ac2d261768edc957ead420f6a10780c9f3d86b0d927856bb68f52b756ecfb2cae2d75254a44f6371fab6c8f25b51e91f1ed1e59c76cb8b697c42054e638f)))
(br 83
(br 191
(pk 7 33 0x1d48c2a16ea471f8d4224f1f08d8d490531c6a02a2276642f296483dda6487ec89f86cb1db0e688d77daf0d23e290d33909e78d86ed1db0e395901df9868d5da3705f2a3abb72fbbe3abb72407f4bb52c61bb75ecb4be11db431dbfa7d538eda9bbcd6032d8f27b)
(br 107
(pk 8 43 0xafce4058504ca2741cd8253b0adceb30eb1eeaeecfb442205aa9b5dde6cde2f124f32fcc5af2be83b2c3768afc26672544941b4dcec78445f3679528eef6a2cafdec76a7cd75b1922743d37060a3b6b4771d7388cd6cd43b4c523f2d9ec0af68c0702534a443a6f73a7d3d85cb14aa67d93ad36bc23994728316cdb2d93149bcf67773d9338677b6cd3b77c3b0f6d914acc22396bcfb4eda64b77cfa6a3dbd63db05a41efd6496d5424c2b610d27ab4f28bc6046edc6b2c30ed2307bf2ef8f2d7b2fa87a5fa7d7b9acb68753809ed531f03ea331078a5bb0d76abe673f68554908fa92cb67b3da04bb27b7b4021504fb0fa761583d54349eadc6233cb0abf26825bda0aaac93ecde62820f3ca1c24c2b42c9e1aad613cdda8bb7)
(br 97
(pk 6 31 0x292ed41459fd4e273b8df04bbd53125fa4773b5c723cbbf5a5b3d9ad8f696492f9ed57e0a67)
(br 125
(pk 4 12 0x132ed1daefa4793db9d4959abe6730bda8b)
(br 113
(pk 7 33 0x76872a3168ed3b89846cf365291e41d9b38936144d0c7afe92641b26df20def9f0ed83d28038b71844b6af84989aa309a949e8326c2b8e873dbbd86a9b4a9c2b217cf967d852f97c1f78c7977c1586a9a1d4e7b6123b9de7367b497f3cafcedad35a861f)
(br 89
(pk 5 25 0x11db9fd5f27ceea482b0d2bad23696355907a86eb0d64a648ecb6bdfa63aa6ed)
(br 197
(pk 8 39 0x15f9a446eaa116357d209c295ca995d943f8214b672f95c951f8449f6bd0b7be17568a5f41cd8055f855c73fd3a864117e125f33782aa56c23ed768bdcd7d975acebf41bce6c19eb95afd97e6d6fb8e875931dd6153f84cbcafd249f1358c224be4657e791a6bf3f9bc6e137b0274642a3741cd80b2543abef308ba8f9bcfe2f52426c6721670b447f5f8743b65b5e4bbe8dc4d1e5eea72da0d539b002ad748bd5919764f8fcf8b2c4d1e50736a9a9cb79e9cc4e6f751f69c5e6110d3fa921325f637733a768b739ed)
(br 109
(br 112
(pk 6 39 0x7c232547ea97572b14d1b2af956199c275a0f1ab24153259c383f644d6bc8ecb1f7faeb27c35537683b8fd693ec908adf0df350dee63a8d4e031e4f65b63)
(br 116
(pk 2 1 0x7b61ebf)
(br 110
(pk 0 0 0x0)
(br 100
(pk 7 23 0x30a579a4a6877e91d4631aa91e552323cacb75f8fe2a31d7e7e371343f2dc3d2e47309786697caa4e57e81d84351cd867708a1d533fa8da295e95beb2c0cc157ed7e4bfa4faed0fb5fd3a863124ddbe61fb5f9ed13459b7a55bef309a8f188cf21d)
(pk 9 33 0x32fd7e7c869dd535be7d3f84bafc2ab7da50eae5b6169c52b798cf4aead2a92a8c0a252ba9d940942aea0f1bd7ed10895fcbbcd530c6caa50cca5b354a9f3d4621d2f841ea9814be14c4e961faddde2996c9efe6195a6eed2bf06f5fde42a0f4b845a2277554cfe769c84aebf289f2b7ee6225afd190a8dc1eb38d4353b4e2cfbcc388e4ae1bbb5df13ac2faa6ee3e3da079da3e7d758568dc7f49edcf07c0c76f557c73a62575f92fb1c679d52f80b2c962482bb3d96b45e971b83ebf139f47cc71d0afd5406fd6977da6a98571865afd2cb61db75be83b2546a73fa5dd4f69e4261bbb301ad00c894bd4eb257f91194a6519f8ca96f3138dc679b866679792c37f33eb5ec3768afc0948bcc9e1e00ebf613fb262754d0ec31bbcfbe3e2b44e97650983cafc09f4c775bcc07f5769c83a769de921db5a2225dda326568e8dc6aed3f83d86d7a9deefd54d0e838f84c7681759edd32bf5b2bf3da792bf41c6462cbdac9054975f816d7f8cf6808444e83aa9e415e6596cf6d9a8c26c30931ed3b5dc76e91db2ea99fc4d67)))))
(pk 7 34 0x12f3de639597e9dc1f6e0a3765a5caf558caba434fef2a4b31c2d434acde0a0ec1b8c9ff3037ab5a85e113a3c6646a289bf241e56e19a6c91d961bfe8fbb425eb592024765bf5da1aa1a1cfa63bdd8cfc768984f619f6e3a1c8e19a5dda3f593384f5eef09d76d4d4e031e4b67b)))))))))
(br 112
(br 137
(br 155
(pk 9 25 0x52562fa5b42c495c5de4b6917e638077eb20aea675c21e5dc2d935d64f95ddf555e4c7778362fcf426de20d9d11d445bf31d32ef1a8fda2afac9e9f4a4b3af0deae12dbd3b554c9bddcbc4b3f59071672ad98fb7aa8ca3e72b595093b75a531c378998ef4570ceb33c50879d41e7a525289a1b1eb2506c52638bf689dc11e777304c8f3383e6c1bebe52093592d669b14d3b73bdfb85726bcc522d3798ea2c606ca4908ae062f1683c0f0204dc47d7bf5138ed0d9343f2780917613d3260349772e3364d9be371dcf6ca57cee140cc7b5b6bc1b0930bb40a04388f7c991c72df8b41e0a023fefb78c9d6f783a0d8f4b2fb32524fa9d0368e23ad93b525dc7781ccf06c0403360185378bccb8c82b89e549ddf9764f9af3e11e9b17824d69775592debc4bc11682d68c5045f8cd924b25e6b4726f3da076bc8e652df78fa02ea26a1309da6916fcf4efa437c3998d7122e2491d2e4f67569cd494d90acd4a097569779df442f3793b5720a13d9d43c45f769b1be18b5b486c42fc2fb2fbd51f)
(br 111
(br 193
(pk 5 16 0x14a5cab3c6b839a45bfaa02f01c23e8f013ddbcee2bd999e6f86fa508b8eea1b10edf646f5b)
(br 91
(pk 5 15 0x12aaa69f7289bd96ef89c26c3b458455d21b02509b9299c5f5af)
(br 207
(pk 4 7 0x37a4d1b77ab6bcee2fd5f)
(br 90
(pk 8 22 0x2cbd3b5710d3b84fbd22e24ae2a48078f478440b771624d1886c3888409491117e573b4efa8f6377d232f26259ea78bf32614844f7722e3b8d34a0398c5ea5438f42f9506f4b089d66b757c9f29a7a1c48b869dd94230076bc4fb19fed77d660954cc6b8b8e6b17f4a11858b676824ae1ad22de177dafcbe69612971a01c124ac43661d7b4990f39845044fa23d20d2ae2a48bf3b5df6bf3e1ee92ba94d1c6afb3e2708825)
(pk 9 30 0x349a588a4b8f2b1eccbd20e20dd24045e5266d03dc411ceac7baf934d39f04ae94a5d3711691e6f953ee613426de6dc95b4b8f9c464e935844fa5b0d71f2f92bc94d3a21f30434094b7a3ddcd243ac8eea3e5c7682e99592b3520fb84d5b31beb3ef406c62eb2c66263b8935dc5c37f3fa5dcd9c55f0893e775bb25f565c5c70dfa9549358125e1b333bab4de883d6610bf048e5b312e232e073b4040d8734ef47198c569cc4aded7c6470849bfceaedc7734dd1ed228be8e3346e2012493e691092a730ac0b13abe3ddf97e26b71d9d5a779c4df9346252c14ba921a6b71d9d5b7f79186dcf62f048289d5cbc88876db8638c51f8c14229704abc135b8eee5e58cbcdc4f9088921d95cbcb1256bb4b9ec12efefc451e217d7931a52b9ef1ab73e63f56276572684d5c694268498dda7ab3d37c67c9c536ee56a94f5af4d50d72b7b9494a868034952a8f59dc597cca0a37d0831a54d807ee573be96104dd21168b7ec27737cc3dccc36e4af250e27d6bcbf)))))
(pk 8 34 0x1dcc81c2a32cb758091c395248c2332eddf239334e7e2f80e2f18c2a7683b2c9d14c8ef704ac94c6534a3d0995c38b8e7f06e8f77a5c34eec70f3132170816a6bca7673d25a7104f01d47abe2e2e65268931eea3cae87bab7c8cb9296585712e2e317ad6595c09d54733e24e91cc7122cb617bde47a9f3aca66fd325ca93c163261c94b8d4cf951f4a464c965cbf8c65f593a64eb4c73f84d0e75e123a5cb6c94c7ee6f51e29379be45e2fddcbb77e087b94cbca57967ca1cee5e609ef15e328fec87e67401c0faf2f265aa78ba089b09547f82653ec2e34be887be31bf8d2b59d124e495a74f7a9a0720e12eccbfc87632d560efd5a294bbbe5b77b5e24cc6ed179c68e0dfc792acc5e6f3b88826dd9f6975)))
(br 116
(pk 0 0 0x0)
(br 176
(pk 0 0 0x0)
(br 126
(pk 0 0 0x0)
(br 86
(pk 0 0 0x0)
(br 138
(br 165
(pk 5 15 0x26564524764c3b42c963d6b414b8244ebf88d0e77)
(pk 9 27 0x9e65d1b44eeaf8ada509d3ce1f256414c9ad3b86e90eeddbbc6272ba28245269632308e6c9b19ead2f3391de662559761ac91f50ae2fea79e48921a29ef3a9d5a2eb61a29dc4e058bf125fa29976afacea163f18cbd686b2cf4dc0ffaa950ebd4322868b243c5ea5a3e6d929acde1cf57e8dd2e64d191d9613b36377eb2c7247314bebcd107a8f7e599066c498eb8466757f028d564a78662fdc7518910ff2d2ef4c91fb581584fea0812c207979bec813860dc243f0fc2566ceb40f2bbcdd4712a9a35aee7995f3fa4279dc6af44929addb258532b2820f2ceb5e61da1201cde51827a32fcf33d94a5f33cc660a1cb135ead59052898ab8ee6e5289c330d051b99f05ff18a23f12541b27d843b5c5363b0de4a798e20f752799e80e569df489f047e59e3c4fe4f2ba741f8445c1e8593ee2612977e774bb483cbc375347220f5a3364ea81b4732506e64ad3b98824f52e0a4f258fc8ed2d1b20dde8926a06d64abaf3b8660b8c274d197692b98829fc12c9d68a65d92ed2ee25eb53e56d923a646ad79bfbc7a553fc31553d86776edceb8e37d9411a92dde970567c8ed7c5231f))
(pk 0 0 0x0)))))))
(br 111
(br 137
(pk 8 26 0x3d0fea9886a1cb6776038b6278b74fc65713ddc23573c094c6d11518d9472373d8068fb24ae5c96415e6b5df8d5afd59a0ea3c2aa3525162f6585f95afb54908892569302c09547acfb983cad5761036f48380b2d666930d8df613daa2bacd7902d00777d220e79479795cc4f60f16571d224ccf4b524d25a04a1526824cae7ab713f4796fa23895a56ab94b669ccf413d8129dd47abe395c9431d2a21da4d29377a00e8b1b9954e2ba9c26caeb4269f8a4c44d365a2c97a9a4a582020598b09e8aa0e2f56b5952e4a944cfaf92cc6aa1403018b1e8578dc5265e45bd86c06ded382fc24ba4fbc41325aff78bf5700f033b49ec895bde11f2bcada302d24ef803906e35f69c48395ecc02a4caf899959f606c893d79259daa3da715980b526a45dc22d48f7f523)
(pk 8 26 0xd2272edd49f3e82ab4fe348760f33364994968b4f07d87d1e27b203f4b442817f26bc27723e289daeaa4e8e4fad131b24abbd9f05eca2759e3a274489ab7f173a7d6b8fcdc6523c62146365175a1947406371ca641ebb30aa98bab3eb3c32ca2b4d39b3e7d7ad791cd105e6f55c932582aca65af3e8d5867b2e46ed072cf45a860dbcccaa3cc206ed41d2eb357d4a27c780b18d36413e7e32da9c1382509d15df66943f152b84eef88946d10a2b876b48d5ae7b53bd2be7e6964a527126699733f1e3d9a55eb48b929a27af56ce2cbeb2a7c264b1e0aaf9498df16989fd8cb704690f6169a9cb69ccfec97aa5f))
(br 167
(pk 9 46 0x1e5855fd12bf26af259ab8696d5363d6f908a867afe2caff240b3f946dd9e0d1b2cb3e96d97dd63f598cbced735d8e1e5d6a4a750717a175f8a459d7f16ef875a621adf63c86dc75d7f934a106bf078862f3132b1ed34582d9a3cf6f3016ca579ab0780b34c78d6880402961fa2ca31e6cd59d5be270aa98a62181cb29a2f33a36ddacc4133a961342c9479a11519f3cb7c693aef88dd97d00ebc0ab6793370965ecd731f6616f68f3293e5077786874caaa68e98cb052f8f68f30a8a8cb26871a94d2665ca8146dbb52566133e9a23f3ed54d494b274f6d79dc0b5f7b44b670eddf413cbdc1e2cbda3dbe60f5b1edcf1ed85825aa67c876c9d93d96cf252996050e8e01cd41c1e3de9b5ddf42d0580ecf2689cfb16aa86b25873e57eb30163d9a62cfd20019cd2a328757cfb41d9e1ca03b25148bd55ae7c8fb8b0a8ca2f549fd5f6b84d070a11afcafcdc1eb7c86dc4377d15e64be5bbbe3a33e969b1ecf9ed3c03c856e2b35f8665727b5c9f3f949a8f821d0f2f727ac917124b64f9fd97c9ab7c228a7728bbcf9124a1ad310edd05f6038a5e6b369688ce97cf6622763d9fad03f77d15ae7b6504c5ee0f057b45a7db3c9ead23)
(pk 9 32 0xbbea76bbdcbb69bda973381f9e41e7b7b4fb4211602f6a0eaae73ed9eea8566d61ac95692f8ead33bac99d162f237687bbba5624aaa959e0fddd97c4952ada9dfa2fc1b2898e6bf79e81dea779710e891884bc42393dd9438689b5f8f6db8ed1da75afc8d435b92f9495aafc4d0184f96de9e43a7b109486944282976b4fa9da95bf4b6d755416195f6395aafcf6bb95f7592aa75567b0dfab3023b4773db4d12f543b38aff5ccfd17ea89d6c8a4babb978f7cf594b89ca4d79259a2274a179489237c1b1da5f95f85166bf0e452ed3daf48caf8d09f936e4bf8417bda3da2cbda4f6892a5dbd798b2f6bdbbef76142cd3b418bb40b25453ea4b2b8d447a9c7912414f6f7ad0d6492fade283c9140bda5107ef6d96b8b554f6adc78d714a5e84fb25bb4768d1db437b9883cb084743667a82fb2fbfed2328aead044d5286d7e325da8bb72bf0ac792fe9)))))))))))))))))
(br 160
(br 132
(pk 0 0 0x0)
(br 115
(pk 0 0 0x0)
(br 135
(br 124
(br 169
(br 161
(pk 7 30 0x146a809f5ee1a9727b2c376b7733db35a4d39adf19c1642fbad97c6f868570635bf9e9dc37033fcff8c62e1b02b8d57b66313df93489f2f6a5028a84cc5c1f558ef9f27dee976f0279afc9fea42f4186e151f379b766757f07cde96bab019feab0567c7465a1258bc5add52bf203339bcfe559ecd7e632f8fbcd2e55864421bf53936c3a0c90a5c3bb7)
(br 168
(pk 5 11 0x3e0c145e3e272b4741d473395a84ad7b0755abb)
(br 122
(pk 6 25 0x569f2020583c4eef1f01acf2dbb0106c967cb1b485cc7d0b2780bf84e5e4182d6e1bb637c140f0d5d20d0806260d55f30645cce552eb3d)
(pk 9 37 0xdc32c9f1e11778eefe99178bf753732c15c7879578e059fe3717a640b65f6b1f117130cbea6201ff69c52bcdb06139b26c6e7960f35906045eb5671cd1be32c2a6b0be6dd5d223e0309e44a5695d03e069b09b4a5ed9f62d02706f4156e35a13383237589c86f6b4d99268e6477952e6c9b34260ab7216ecfb0645a7a5d5d98cdb27f2dd55a42f9fec5ccb3155908d18a56cf9e9f2125368684c471b68e6d0d4c8764f97640777a2c19afab3404de67051b66f9606c1879974a098b4721b6e0c81f45d1596844072f2e23f8d5d822ccdea5d6239965af56952996630fffdb36f7602ce4372d1f6143e0d1abcb64aa536bbc471510e9337acc422b32c4ccf8f9569f083d50bd1f642cb9b0f4dc6fcb5d99a8a13332dbf6cdb438c55426b3f855b3ff822de1f34afc49ecd0dfcb471ff8cf4dafcaaa567d90b2dbba3c3f8fbfd76133670567f753ed1e766ef2669753762695b2c1efc8128566f033366e0c4187f6ca20c9f60a9b7fb262d356396e975d6b5ec1a18a399263e135b9769b64ddedbf3))))
(br 99
(pk 9 34 0x6e318dde809e3af86faf9b9f52bc68dfd4fc91d9a271bf6c56658a88ce30ddbdfc4f9b7b0dc087d2addecd450ae31f0f4ab16ac9ab4dbdb2d1b75c92e6b43f854f72ccf9ebf26d87c151cdf90f66e346c07082b2f1eb1b2512a3c26a1a297645d27f348eef651179fc22aa3f8f807a8d15f3d37528f10dfa854ded607d9314c962f44aadd4043c7e5eb4b183637f3437c838f83d4325a5784c03468cbf27b9b1e8fe36b60c7b0a92adb12a1e7f2ecc31956a362f0111c7d92eaf30c8068ac22f25b760cab4cf6e3d423bc7c631f596eb1e35435b8bd0941f0c819f32156b12c8a457568074ae0d1901b5c9efce335ac8abc78aba3cc7f53ac3d430b7ccba341b2e62299b7964183589742a0d9b66bcf480fe383ad027dc55938d61a220d1be1384a41db99714ad43df02a55c1a2832569fc0fa8b35a36e83c21bf58a31f7d099849c7583358686307a5e8c5087997e984a5d1d)
(br 92
(pk 8 26 0xbad7396db189e6d962d25df59f3ec191f10fb907bb50c0af41f3f836675b9e9f62d099b8899b8a33e6e8a5cd364f35aecc6cb150e5a41a3e5d4577c2a5336cbade214577c63e59eedbe61b9e9bc3f9a16bad49de6dbd1ee7ceb558d29fdf1ebec7abb157ee4d9e9579677d965d259332a53cab2a76dae5da0fa8531ab0369aa9e8726acde63bada4feba6d85ab9e31737d98e0c6872c6faf61b9bc5e976e92c26a3d4a0c8287cd6cd7513c5506420d86f6e0df30154e1228d68b858c96eb07e0c1ff322e946cfa7a3907f4c260a5d1d1ecb7215d3179c25)
(br 103
(pk 4 9 0x41e144aa50943e9b77cba6d)
(br 85
(pk 8 27 0xc63e1506ae5a7054a376dd64a6e9b893193c4c1ace51f50ec19dff731b19f312094f4ca5deed7050eac9dfac75ef8694c50e0907ac3a4e692d04f2c0fe30ebe83588dd1bc70dc4444ed9bc26c662a3c2aa50643ad37a04f833dd2271683f3617d485e193ad749b7b1759f183f96f320d36631265d9757be48040320d6a1520ded3301db35644b7913c75483596fb138f743590645ada3d77cc506d32ec3b59690687504ef8cd5aa4da7dad2d547094836887bcf92d97f4de609065521d0fe1)
(pk 9 32 0x5af5ef94c34cd639def477f5db0e9f47adb45cb425613be3715aeec91342665bd8ab1bab5f9648bcdea3c8b98e9e1ce94dc197596371907c732ca63cd3df44e2ac5e37224a60d9bd4ad3669dc26d7049afac9bea56d0cda659dd8c123be3c1969975d62f4cb262889cb7a3d1d4250dd5acd048bceaee1d0ac1b0642aa9c231cd8ab62dd18b789cd2fa01979338455849debaa194ad63f662a5150602d75a87653378b583db693686eddd4a274516ae4842667adc6632a4de2d777b0f634773be35df43638c63e0282ab08e372477632ad9f37f5862cd13a2a66696f75bcdee45ea6ae64ef0113a28c5bf4c02777d3bdb662f41f1bf25b7960dd967d13a78e8849f094cb668bd8cf7084181804bc15ee1b363d8dbb66e64a122b3936c9658dde8326acded30066c6f5f0dc740d83669eb5c5313a5deef375659dd436241e110c256ba3))))))
(br 118
(br 131
(pk 7 28 0x27edb113eddf29759192e3ff3ff01cf891c7ff5623dbe0bf4c9245c6d8db88d333047f770bd3eeae3834059327cee471256f816f4690df518d1340b339dd496eae5e682156ecbd0757dacb969ba989bdfecfb26ba01e5e977badc5a37099e4e3d7bb4bd8f69c72b5)
(br 116
(pk 9 25 0x8b9328f76b905d669b1566eeaff93e67ed8abfe2d4db3baaca3a57b72a453feca0bab227da0e6ad3310ffe0a82defcc18ab8c2d673567da0e0bba82bf2a38c98c3c574ed56a433d1cfeea6f8315e32f2a5d93315ea5f95905cbada09f8a43c11051e0cea8b00e633ac1db1ef73368db87c7cec13c10a83cae4f559fcdc8c9b6571fb082e5d36fa835b4dc5b8320e4c6395f375a07c8e7adb831678c4e7af32affd8f1ed4ae4bb4a11eff37a296cb90a827f750ab1b608ab4fbaabb1e050b854dbff5256451cff59bcd043e8e63328f6edfef33f9498566c13b07360bb6dd41596ffc3c5b2b89d3b3e23563ea3c170ab74de11cf62acb5ffc3fabe7c8aab0f51e1d4a5a21faae8d3158f4393dae455588fb6757f78b9b8377f0679e0ba945cd9ff9fe3733a691bb68aeba41850dc141c4b43327ada7)
(br 111
(pk 9 24 0x14a8ad21550c1b9388e0be4437a03c520cfc22a8f83c196c6c11563f88bd69be4c8be622ec8ab436a4413706d642b2badd8e31d915d21c8305db6e3a253768a3c14bb4ac9062add923fff83c2b023105b4c4fb4f09040f5bb3c82cf5bc1c3b268a1fd6955466f52529a199d4df9eb605f5cd20be486ec72dcf7439569d9b81edec9157cea0d2f8404f55d1a4e76439bab8e8b509d1cbb3f14dae5b20b1cebbb7facd643956acade2aa48aae5d9b20dfe078b5bb5937ceccfee81e15e6a92e9066e1a575fd80e6204ef41cd8c4821afea92ed68ba0ad38acd3b4d98b93ea3c3aa5638d6ae00c1bfc5a0f5920e95a2c95597135b4998ba0be22eab27c1b3fe6d923b946b45b29b4482c70fc55649c07c18284f37a64d9571455e1c6418d6678b514160e1c5350cef71c9b8ab76ead8ae8343c11acad8a170172d024db1ac844126b529dfd40b5bb1c05e1ce3b4e76aba7)
(br 181
(pk 7 21 0x6bff87f83372ac7e6382bc22f6eb236e07e3fa9bba6057fed3b30a3d5883bde0562feb367fab4abc623b5da68b9eb487a7562dda8cbda22d7998e178d263b555bfe17b3adcb76f004ab278ff1b6dd5f941cd9a764759b83927590e0feaad3122ed35d)
(pk 9 29 0x1382f054add7fa9dae8a13e10532dc53686e77a294cc5560916070de1c14cdd5ce7517276ef4dbdc9b62f433a2feb2dcf6d4620bbf2b71b66ca74d96fd64faac39045565654e99516ec7e20aaa16e085cb55345b4fc502eef4dbd0b74a38b805f64c2b5b809b536952ae460c0c4d5c1a383d52b6fc80aec41ef3e42314a26b1381615adb3e056b70e77012ab688f3b1d074f5b9513b3d1c56d664e83a376b0ddb4b59b3f0ebdca93e2f0ea8e0a56f7592cb59146b455badd3b223b34982f82b7375193ab310682a531203a07873b8a6a23f22e20e1cf43b021461db44da0adac9f2bc8766b3b9b50f4ec8ed83714dd7156a45cc5b63f3dd721c5bc38dc7708a7827e5eb22a92e8bb4af70ea6c6b6d015bb1c8ab755f526d871937a42afa936da757f5699c2731c9b83c677e7c6b1136f082e28e29640a7645d0b56874177a4dc1048b9dbb73aae8c36e6b636f209538d3b04975659313b3d5c6b0e95b8d89fec20badfcf240755a8359b371dbb1ca8cde671b82a0e092ea294423a5bad1615ba9d04abd3)))))
(br 109
(br 114
(br 166
(pk 7 24 0x78f49ed125d50c530a4e24b719e92d4794e06f354aa9ecbbde12664a035728fcbe272106d87291124331deda4f1bb35333f21de9569c5b2983eae0ce2c120c01c551e5da7556bb4566fa1ed93a77b90a0c7eaa3dd7273b514e068600c3a9d9c4b6a22bd994e5b6dea25a0cf7a67521e0daed33d599ec682dc640f148a537b87e2ad76456a421bdf)
(pk 9 29 0x177d157206e1a5d07c3b5ddf1f51e07bbf144cd1e0b388facbcbe416d3d01e3ec70cd5ab22d268a3e4b820f81b418a8495497591d73a4ce7a6dc60047cc5df0929eb25d26d65fb3224f5174485a6a710607d6dac73d1f906538900c5444dbc6c0353a36ef0eceb547f962187109e241f4882b273ad9aa4d675369553a1e3ed5cba756203e0da26b2e80c7c57e0c06479d512620f1987b4e13c1acc06f3056da31299ac8323da39e3220196dbaa4d6275983cdc4583c6d35b2244b869572c7cce053215bf2b7368951ff7da6a751eab0d68a343e25ad95dd40d67cb1b6cc8bde69bd3a88f873b884b62b1e854fb4dacba734f34b345632afbe02acfdf77a0edd9566d3d69b4984efb3aad9153d125254259c395c7a0cee42af321a72ccda2569d9e962e854079114994fdee7484ae7a5d1b52d9e5a9f7b))
(br 102
(pk 8 26 0x15c5a3ecb6eeb51b4cacb22b905338b60cff89526ea2d7ce25feb313e31ff6ad65af5ba96af4ab20c8327cb5db00c66b7c8b8f83f670e09eb427c6559e8127125f8b5ba96966c7b38fb89408a4a931eab59ac62781ccef315a07ac502b96b76023ec7bad6b227a0fd50b43f1263a254cd39e6168fa9cbc02ade911330f083168fc1cc775465641f07d91875383c0dd67b6e0c996ad60c7ec7bceb4c7658bdd41edb35ad908b535ba9f8bbe0265ab72241d507cb4ad41d93bf32422f07caf1d4b69953812707b712d708bbcce155b96b5a41c3bcd1282b25079b6ab216d16c3e55a9c4e0f3590baf4cb20fd6868a76d8f94c87895665bad83fd224263f307c09b4ceeb3da9)
(br 94
(pk 8 28 0x5a1feedf4fd1d64ee159f17e4ffad31227be5580e0dae89414c9310f28d5b2bc2d11e0d1283c55e4993645597485ae0a0f5bbbe8b1ccada1807c5df94f13c1ed227e5adddf6bbf27705cd01ec9c6132bbdd433d44a6d417565b5d6e7777f6cad3ea5889c7e6049b5909567f7e74c525c63bf4611ffef3139fe425a7afcbdd3305a23d9aa3efaacada181dc18fdb42dcb3cce916ddd9df64cda827c8337707ab5931427de8360dde00dac9131f58f47109345200eab0693ff27dd37b146c969a6732419fea33fcfe21a31b76f7621ad019fe1eea5d7b7980adcc61c75b190d19df0f3eceb6b05626f331beb24a36d2badc04c51ba9)
(br 82
(pk 9 31 0x7d412ec9f316d8b459b583c7f1f835abccef28c68520e8605ad3256391506632cc1acc34062ac78bdb613317707783ef0d412e839c48a18564b44c706c1893029f4c735a874e448bd14d619b254e0f0737998f5112631a772e9883db62f50e8d6489a72b7cd098c6b13e244eea5da3269db25adc51ad22f7cc61e0fcaf833134d382285e60363fffa85547a0e2717a569722ec98c5e084dfecb6456e0f5525ac95724c9cd4af69b6c7c4074e1998bd0fd30be51311390792f31e6359d5989f5fedd8fcbf120f244e3e2e53e28efa9cfaeb4f451c41ba60e6ab01f8d77a9d8e25660d5a568184b6b13798d7a655b68cb2715a4e55b4b3c9f0d6dadc6fa32b7dd43f839d44cd7066d28ecde656d38aa2d23c330f54807ed8fe3c5e1560f830d7d156c4037a4142eb87)
(pk 8 25 0x18ccd7a2d2b9a6ab6898e1f07c2bfd5a0f8bdb74e63fa80f2786dc9b295e2ad9239dd0e63956479a63e894a3b51496d6b4ad45796a663c5d92b6591f66a255a1fb6b43f0e75a32d5dc59153b969562dd003853343f7611c5bd4478558da4148b6e5b8fb4d0e25d69574f0620e9c4bdb449b4c729d566d87967ffbe63d722dd3ab6a4f30ab5b1b3d39accfa4cc9fa62d11c4c1e5abde8f5688f77cad07a2566bc5d5f5911c549619bdda4cbbb657229b424cefabd48ae0a83438b4daab09c3fefb3ca9573eb77fe41ac9bbcd0cc7893cfb2e83deeefe58da5253ac538aa19b48fdf3ed9ecbea752399a266574e6dd8e2e5a4f0b6b60cea332e6a47547272acad09b3d548ffe2b975fe199ff72276598eb30389efe23c43c2ed684f4c4766ac9b543dba77b)))))
(br 116
(br 102
(pk 8 22 0xea5a35b6fe2a1b0b494e53ced565380be3a96a86c2d2017d3a168689f55b6829cee39957a44eb038d655e98a32d53b6ceef435e983569e8efe2b265d3a8f5596ca4af5d45be9166bfb437f50987da49ecd1abff45873ab76b2db0fd5681c9d049bd15e1d431bb07f6f19e95629aca1c6b0bf8a381c3b64c34fb4ec8a82d1279f677dfde2e1a5a3f5529f34bb699e2e83edd691277fab347fd334bd34d5622f0e2735566f569a0e2d5ca24534531d85649e171dd0f2bc6d6f1df4cc2a713568382b2ca4676dd01b9d854ffbb14d9a6fff671560d5e36ecdfdf1a3f2da860dad61451d5fcb6da699b994c5b2d2b5e9a79a87b5)
(br 94
(pk 8 21 0x2bab6605c28ac9ff18e349f146b457fff74da63ef816827f9fe06f6d3313056de0936b36db5f956957094a7a4edabcb875952509bb13b19bd5a826d59bfb1e3fe9834a4a95fc9e0d4ce249da24175c86913df13e2a094682fe6d2242b1e6ee9a57815bd5611d0ec7e0390e4e65d0c3b06c522be4b35a4131db44f3ba1f26c27fb08d5c4b6c35df216b099acb5ab5930ec53464ab4577d973bea03)
(pk 9 24 0x376168cf45a16ce6b34734e070d63d64b2f17cf05db61579b6a16879bb133fc57cb1feb6c927c34f9598a52bbe8481c296a9d05a85df09d5634e2ab32d6d93fe51eb377c2e438fb341af4c9a536d6fbf8d6b52ac1b02c4e5b64a7f11e151cff29ca75b8adb015d4361d08ab5711fbebb13a47d31b51d6a1539acdd220f0aac88e789497a8fe17098225a16a5a0ec9036f16c552d40f4eb50ab3c1edb0d0f116ceab9b251c80e0fc51f340daac47b2d36f03f772bc11e7fa1c9e358d27d936da3971c93ad25157df0b6dced5a6036f13a1e3fd49b2447b3ec23f27d54da9d9f2ee629ab505465a99885fe0addf5251d5f4ec1e148ffb22a4a7d5253b27cdaaa826b23c159683e420b63c208afabfc23d5606d49905f4e939ced5c77ffca342aa9db1e346dbbea53d4759886d447ff59d3fc8f0798d5609ffc36afb1e9d8ab4dab36a1dbcff8aa53bf9a95e2bc7322d9d00e0aabc5d8f05d3b56b4c6f0a77d330b6c94684538c99e2bb79085a1e2df5723da64cdf689)))
(br 102
(br 111
(pk 8 25 0x1fbbbf93ecd754568ac98847870d3177d68c4e467c08053eab0a639a193cc5d1cbb2751554c71551c6b48a6d106a1d5659b137da82db556e17489964fb2531da218c3c1edc6327c39a86775259f35ad81ab7472da1d859ab20b3200f49912ab05f4c2d32ea98e55a874e1569f553fd92b567fd90007475601d38b9d0d8477ddcecaa014ed02fb926ff4af1d4e355321558bccb4c8ead011f9dd467f68fdb4953334dbcb644a029f6a55c8ed89d815a949806280c3fd5d32f)
(pk 8 31 0x5b1160ad47e6d43882b6b3b6cb9db0f50bd6af4ea14fe4f0fcf5158546b96335987fd4eef168281375499d7bed33a9d44ceb8f69bac14ad7f417cb975c2c95ff6e0b7b62f33cec9ec60a77a933fb4ddf6200edda6ab16c40e47ad77cd5809bd65ceb2cd6c78fc0cce2f18cc9a2cf95784030a56c1c51ff1a0a6ee5ddaae566d1699b596635256b1a1afaa0bd453ec770fe0a2d68ef859a395930a0b35d6cbc98ffad3e55faa2e3fece25113ae5a6e3a732d5b592b09e55ff747f7536deb0a291769cc93b5aacad8ad29aefcedb6034e013ba6564b6a71faae929cf566d368b49478d888eef8ff32a7558fb29306a362d02ef1caca9dd225b69a79d439535645a3181ad2b676cd5385fb79189))
(br 88
(br 162
(pk 5 9 0x3db453d088da14e29de8af5dfea63558b71f02ad15b0391773a99453d87)
(br 207
(pk 8 30 0xa66b453950d194efaad92da6cd3aed94b46d2559f602b27f2090e7ea3ad2ddd70803b75698e49bb35b3bfc368e7a956ad64d98ab0c68d9a8a4392c201b76fe01c380e312cda820228d6cd7d4c9d36f3fc84221506c9f5995bd7be12ca54385df69630183c8e6259d25d68e817c3a2c12ad84d65182c6f836ad11e0ad5c552741c1e6b629d9d7be01ff44916dc7dbf96e55e984f8d308564fc39549dde8a5b05f3b77dac8b43569326edba760f59d3fa58e847b4c4e755706cddbf92a5bcca8c37d6ec59202d92056689031f)
(pk 9 23 0x60aa9b66755ace347c7545a37da8e4158360403d3591f112a5c6d3258453a43db81e996d3fe86278361ad35b9b56c410f7a551bdd650d8e398213e1d1c8bac95644bd2d53bd4995293d9c5d48bb8e027e5ac22b72ed646d5bc919cd12ad32772d9bdc77511733c39ea8c23b6b7c22ad845b82ddc519c5301d626f1c8d1f1bd2cdb14fac2deab20fc52be9d36edc8a23df08e06024ec7584964aa8d1b64565922d452d8e6b4c255c6e393a1131f7d43369e9dc03b25ad6967248e8b9a20d6b4c226f0ecd6632ad431f649471415278ab1f313bbfd2eaa8ab77556b44ccc69154ab75681b6f11faad8da23bd56a5d171dc5b83648703d6c1fc6b3699c8ab36f18fc8b8680d9a1fd68e8c88b71ab4963937874c7eff794a8d8e546839ab66b760feeae41f1cdb872a3ef90592efb6d46b9573beb9020fff8ab3fc498c418955a579ab156c5141b088e50ece3f87c965b1c8b4eeff77c8e55ef0144a2b26b41a87315ba0b35bc7781e34dd7fc38f8b71b322dd0cf5d68a208fd1eb9098ee9)))
(pk 9 32 0x55b17fa65a4c5ab22f1f2de2549009ac01558d1569635b6a861106be955e8c61d4efe0f8456c55d996e1ac9ad0b41f62727f804c47c36258ff6e0d89ab35c8961707dfec4b3c940b09a8f6edbc62ad0e8516d055ab53d0aedc07dbe5b1bbe248d1be2a01d929dc403db98978c5ac170de6b1f7f1bc62068a80736ae55b461ce3c64b7e98de0f130deff645cd5a1307d380fc977c173b84d5a3f0ad4e048a09d6b24add3b30681e7e0ead9559125b26b5a7164aa359a8677359ff7603f259c0ebbe3eaa248d7140ba8eb4022667ff0bcaa0edbe101884696ea3ad698869c5569e123b385f8f3facc6f087ad550311f6aa4a1d356672ad9107b12aab58ddfff0abff3d265882eb77569976cd2dc1bff9655c2694f32d6cc66d6b30a1c900c8e0780d6e534ff0db4e2a4a76478052c478381e2fa34af2ab1525047b736f00c5e47993ca8be5caab759d4ec6f2f5250116e04969dffda80f87554e6efab564b6ff06cc5089d078de8e11f6eea07cb96f3231059e2e84aa0f40e977f20ea34b9ddbb378fdfda012dc3ece8fea33240ba9bcbc747f6c1780ce5564b6dd9ab529bd92addfe0fc55c8c74c261d338515)))))))
(br 163
(pk 0 0 0x0)
(br 153
(pk 0 0 0x0)
(br 131
(br 124
(br 181
(br 158
(pk 8 20 0xee5d87607b593c6f98aa5fb4ad645adb056ee6236ee6effd494db2d1ffb665cac6751ba312a9ece1e3543a846d878641d5e2fe031ad1d6fff8d76426db611f4f11fea5fb1ad5c66602ee457db907259731d33e6b4210a3acb4b132c48876f1e71e9fc2626b3e24bf6af8976eb7c4aa7819b5f3974575348c966367ad20f254d6067210997fec7b6d11c81eee7d27886562ed55cb766ed99a3275577b)
(br 123
(pk 7 31 0xb3393facb2db76e65898df6ea9a77e5ba2d51aa9f177a0e7285b6eddc6af95f465e96e879c12210d96e1e098539decb7ea73b1de205622df9c84bc42bc472ee098d729e07c6cb3da57b3edb6f2f14f04e2505314e667c3c1242ae739b684f63da32abb82596cfb38992574fb8ee23d551b07809dcebee531d1e1)
(pk 9 30 0x6f1d3104a8c1404214a8b70f13cceaeaf96f4e827f2c9ea6432216963b6613d3eaeea411d5c752c063dd07b74b9bdae6703a24a429e0f3d3916ea733e9e709d5ac832b93e8df2e67d253aba8c82c52b57c7bced71f586971d9be05773a547f398da8c9edb37b0ea40f01b6fbe516baaf784ae9538ef3da90eb0cb9e301b5ddf065ac2bedb9c85a21c554fa7a4b770e72c6da5c6fa13d77988e4060cb9cf12cbbd2e090125a0e0337adffc093a4f5862f3b8af04752b5c8b404ce0aaf98bfca73d5b84ceeff420329da5feb3ce6661db959f6bf3acadc064b339b4c4145e0f0ea5cee959fef50704bbefeaa0e9961d8495aee54af9c727aaa777d01ddbb7369dd2b55619f4f4788e432ba1ad1b77c5b8ccee725824bb01908bd84a3c3bc406c37ebe5cdbe83a735e2897fddcc121329c190199c5323813664b6e9ff073953c0aee05866d1625c94ec4ff6f5192d78b0972d67705e72e5747a57dbcff6acc73ea5667c3659837de82dd9f64b02c3c0fa92327ff39ced67d8249e57c3c6715ba978bb84cc5087a356ef5493a4f25b16f0551b4980256f36e5b0bbe7dae6f16ec5357186c66f0f539e92b77397b)))
(br 197
(pk 9 34 0x17b2597c5f82b45ca022687472bcb3e260e264d4fbe4ace942c29d788ba7cd21912a1ce4a5603064144dea0459247d2bb32722cfbd5c8bb647fdfcc88ef1bef55d44b31d85773ebc9c73ebef139415d2f617626021dae5ca1371a11e89cf6959bc145ee55e2c786697719b8c9d53b8e9723bdc190780845a76de6148c89484deb680bb7ae5e2b336b22e7538df3240a57738554ea48e5eccfebde9d508f7ca69f336c22ee325e82cef4f2e796757393e7c92a9ccc72e662e4f04bcd963902cee7b2161b5db6cf839213177a8593cfb4b9b6cbb3db0f5e575d0de0c9170ea8c04bb2580d399fc020c99f033debc7fbc49f648ce93ae5048f6d782cef3900f221510857a21a96d8f5b5e75f09d788740419595244d3b9747237d4e05abe05c7df0bcb2ef6183cf663ab9f52ef765bfdc7088f7a406020c8e5e62957cda5d210d825724bb3e54629b6c9f39eaba93c1e1c56451babf9f2298374e11048e47f1cb254e6a35382bc7b4973bfd5f48b9137b5e578b5cef043bbdb2d8697590de5fab98f6c9e17d989cc75f67c1e2908bfdc779e1)
(br 93
(pk 9 27 0xf43dcb5c76cf620ef5af5f22e5bdc876efbaa0b8eb51ce95552ec1163b256a71fdda27d3ed0e23f94f6e020a6371132220b8c99c9748c7337894e53bd6d2e2db4ad5f67c57bc5c74f03257dd485a5effcc6526522e6f15bb8e056df49f4b77a8daabb8a90c9dcdafdb24fabc4f6af9f114b2d9ff31a5e8f75f67cf95d2647b091b30a4c4b37fd23d878927fdbbd3fd74cbafae4b2c9115b9774bfc7224a5cccd05ae7b6588f4adf4c70b77f0e8e44792d2a6f26471519741e82b57c8c43a390a8365d5bb94f95cde4296bf6c2b9bfa975c757d78b683de5ad5ea65f1256ff2748e02f56d7bcc193e56a45d65dcaa3e72f3e311df9d2b57cfe2f3f2cfdb8e53246df4cf8730f11bc660a3bbd80be4ffd24cbd171d3926494e32f1175ecdb77012dce52b149f53fbc5715dec9e2b90b9d89740643dbb217fdb9fe25486dea8e3ffe4952066eea504b7b24bb13495557fde23d2e2da53865b91cd1b0dedbbc438be44d798e55dc1e186ae8d80c5ea551a01c74b75d592aa305e722e0d8e4f6225bd7cbc439bfc04e72dcb70c83cde02c3647fc9e69397ecf6a35e3c72114e1)
(br 162
(pk 6 20 0x7a27db9c729064f3ff2e9cffb2dce4db7703d8ae4e77ce91ee367cc6f8af165852dafe7b)
(br 85
(pk 8 26 0x1c73bcf56d7344fac6b885f8e23785ef07e931fec9977f1edcefb522e3bdced7d2636b91b7eceb05f27c5da93056cca44d31a8dc419d6487101057736de90e604ebde8a91be09089f6bcdc71f796dcdb7aee690bedd745b9df9c0414a2f9d27a6f36c3dbab88b4122703399577ed88c7ca6df1cb99172e845e67cbbef88d78cedb9eb5dc7799779f0a44e1fbb8f2bd3accb3eefb1b68e5394e5f717e63b6c9f08dc74c11e8df8dae0977dafbc4075cfa56759f0165af16eb5f946f8f5744ec6839f177daf0495ffc7ff7ad5c767d2b13a0aa9f5ae4f9766e56f14f18c1d1bce4038d802f86483935e7a539db9f10b75e27106ddbb018e5af0f0138e5e45cd7e7c1bc522245d4ba5b63bab89c079cce01de7e3db9f4ae77636eff854774157da2c8bfcb25f78e1)
(pk 8 29 0x5c41c5dc72021dd09b64eaa6f7f9afef349bd8225ba77be2757462420a027c8e56ebab55c88bc05b1c65ed9e9775c71c9ca37fb15bdae18b7659476d5f799b67b9fe516e9e37dfe77c20c4f6bcae404c77993bf611e393ed11c8df06c849e7c84f27bc45eb7b3309849e64420cef16d1ef79a45eac5f86d77ec2a4f892638764777c1ccf8b95844d3e56ef31ed9ae4da37ca4627b3be369))))))
(br 121
(br 161
(pk 9 32 0x5bf3a8d071380b2f33a8f571354aea2bff9d486afa8b34266b02d2564814b4770d7e656054aae448a6554636782ae5fd791fd455fe733d5f05c5a3b8aae40c3bbdd5ca92f64a64120edcacd5f1368c2a42abb5672db8ae4a98eafaca56031facd6aaac94f12a59dc8de5e89448a8d96ce179521a3f978e99d73fe2e30b5927add6cb2cf218aec60aea1527db1464aadc5e13f6ffcfa3a2d33364d1b0c84f02c325523202c7544bc43076e5df64c4e8de4465f3b34db54979f565ee9939c9d9127bfc7606867a30596c437f89f6d08d6b7d0759b45ca0aa5138249ea4ba84d5f2141d30d613525dcc07465c4d7fed30d145ff5f0d6de37b37fca303c6378640679aeeaff39727761d509dffcbe63218136fb53e8130a925460a28fbb6c4eaf9c6669d5b1c7c33b9532b69869ef96756accdb53e89d5b349a129bd86b1fbb8d78c3b4ac77993192c7f1d4f1ac320d2183afa074692cf60bad9711be7f3170e832b74c85613ff0f6af862f29e63bfc34d6274c9fc7fc7d7966173774cacb6d967390c6b34e3938ee2b0518dca8ca36dedda65dcd5f5ca08ccd9634fab23bde54ae38985cd1b51b2d646b26826915e5b6b7fb)
(br 181
(br 158
(pk 7 18 0x8dff8ef3a365dbbe59d67aac33e89773ced1288f15eef80d488677f9fea864a9553e80dee67198fb46555b278dd972dea4a7fede5819efbd80e865de7baa8af1227f23a8ddf46c0697c88971d0756d9f63619f48e9593dfe24515e8cacbbe966d98fbe43)
(br 152
(pk 6 14 0xcfc68915dfd916983a14512b8a8aeda064866990bd98c0d9eae892141c891d5c99f6e8263baff9fe590ed45121d5bfb9b67ba7)
(br 167
(pk 8 26 0x741d8386e6288ed4f7b9d3f355a689217c85ae2675d2b27b4cc56e4713c326bd990d3a36cb0a64cb5dae5e17d9d4676c5335c864f3574e3f35c28b3bb63f89417172fc9f4e0a3f5b8e55f26b825394e5d71d199f79ae6bb32cde83ae7275664f8a6b713e2ff5c8e3f8d8e51d6b8ec1d0583857d7cb0cf5f599f6b90bc362182838e9b9c95b1741cc421f2a1cf0920565912ce73d396d39ab87dd3f29e9bae77f19c87fb189bc96e7016e709bfcd34f41f3cfb29c663944da6a4abeda57dfe62b906dca84db0a09864ff36cf51d9c15e56a492c33a7169f23f0edcaef42cfac36b828a6671229d7b)
(pk 8 27 0x52513e147b092149fdb4bbd368d7aeb70e8f74e7cae4cb77814f4b9a32f64cd1b39c5cdec80e2f274127dd38f6530294642135cbff3dae3a7793286dc4646f4ebdaa447675cb44dab714dee1d6ad6cd74b91dfe8da9c1242d314cbb10ca4cd5a640b10bde44773d10c37fff0c470e8a69916fbc06e51efdc5fb6dae0c8ec0922bc74bb34d09ecce6daa236a732d4e8af2397313ee704c6d2e53a15c8a2c76f14d6c0a5f9f3fb1e2f4eda13016ee094487fca1da2bca4b9627c2b78322980c131d226be3bdc9fb35f51bfdc1cabaae56cdbde1ab6bb8ea24f91c3b0640681d8677b76d8bf1513a33cc9b419019334e7cbdc5fb6d56c80ea752b4bbdc433f2cea2475cb6d32aa03618322fcee9e839fb7d))))
(br 177
(pk 8 24 0x5b1662f1d6dac8ef9b5226274490b5dcacb6f1de4fa935cac6b0ef12ee62b398b60cc6c0cc666cd6582bbd078e64a93dbcea999672b2cd096619cf3bc0ab3e57b64ad6c6fc98328d8a61d77e8c4f3bbbe52b6d6f222a7b9a364332cb754317055297bb9bbe179beb90499d128382e218b9cf5721ff2a4671302d195ca923cb5bab1082ca98e66acffaa02e59669e1693afcb95ee63b5996c9892b671db4b3b51ad331194f41c96b0beea15a73215cffb7953ce630cbd8ea673aa119c363d6b14c33037bb18e06f6895b832a916c13ff44d525c4f7b4b25ec877b55e4b70ba0eff1bc32a51ac96f5463a064cb1992aabcfaf)
(br 159
(pk 7 26 0x31967eec6fe7da730e9df671fe8cc643ef3d1fd9f711fddf5139c7667ad8e777fd85609b9c193d69886b975058293130af61f15b67d490644306c9269bcdce4e3be3b8338582f788662ef9752d8ee4906ca22fcf55c4ad6d3277890efde5b3bee27b4f83bf7a26d477f7e38b66345c196bd39a6e3a1)
(br 118
(pk 7 20 0x35b4d927b29dde263dd5c60edc47a7bd79bbb713ec95c9575e21a8d4f122d5afde6be388e5329cf69e11927aa71a0eb32ec74d60bf6b77d55c5c7db35fbe13e7bbb6dd935f2e35a27dcb21d17a254efa0ec1)
(br 175
(pk 8 24 0xa3131dcd6cb2d8b7dbded5d3986b57218d65b548b4defd976d767c6c1252a8f893a8b6cf0a62b3d30a22cc16f6d6218369cd080dabd383ab79f42b8c9ab0d61b750569364418be6b79734e9f74c6313a91be9dec6b427f2b8eacf13fe34f5eff3f8df72b6d5254ab813de2b899af838140c74b88876e3974cb6548981654b390bcb525fb19e24cfe3806b983afdf53f76a0ea74494b91dae092169a25b6b6c6cb1befda36670d35bef7badf1beb5018240b46c363abfd245b3dc75b6e3b4d963353b79799a85b191c4eeb9320325515ed75a857198eadfbccfa702e581426d4b5cf609a935a9dd6e426690d4fca10ad99b32b24710d4e9cc4ffbe7)
(pk 8 26 0xb27742d7979842e273e83aa4842635a7f28afaf7ec1519f5713217b3341b59238fdfc40ecbe16624f6bdfb7f066431af6b213e2b717bf67b671ec3de7c4372b585f97adc398aad627554cdb5076496bc666dad9aefacb396ca56477f1e736c3f593fb5aa877e25af3c15fd8951d3e8f7965b0a1fc803abb5adcf8872ae52b9172f5e4cf8e21792566a267d5f5bb75fb3b9bd99f0de88aecfb22c95af7ede6fe245cafce2f01af205b9472a35e7dfc5e6fd8a89d27127abe7b1ad09eadba2fdf131092add3e2b9381b036130a799fcbf293a2729241c75e17e9e271d30b68b8137de52a86ddcd495e44e22fa2d79574db62fd8b89e7c895adaf2e56db59f427bde58f8db996cf356dd80d07689fd64c5c430eb9c174c81cd65b36c530e25b5a91deda209de485db967f88ae7b4f77ef)))))))
(br 103
(br 126
(pk 7 20 0x14ed2c955616331eeb0cc8dbe0ce243f91207498fcd5f975bc2796aa9fde2f522194ed277f0e765ab5da49e8caa47b323f4af44aaa2ed3b1ed94f1b14c556f2368975ec912f36e86b6cbaafd9c8d94f72ddbfc266b96bcd2ec32ecf35d6154ad5b66bd7e5e1bf260b9744885)
(br 156
(pk 8 27 0x12563597b9e827de13ff27cd4adf04ee22902fdcb93930f38536727c5aa49808ff0f0110c5278bbfbb9d92e38c3945e26391688732297fbe8e7e3b9d417fbbf0c21857e900adf14816ffd71f5644371d84de05d3ce394f99a585193560238b948b01dd4f4c366a4a7379adf149864315394f304cbf4856c26f278a4cec37f8540b37c7a3e665744f31bdc997addf2974c32193a958bf8931965fdf1)
(br 66
(pk 9 27 0x264174af756177ca9d2198ebcc7f7985daffe1534c496bba7d83b1b327665d1b6c63a19933599742a6f644fb14e0e1f5d6a4ba0bc4a02ffa250ab75aeb5448165d46cbc0a2eb750738fe6a21317ae54934af44a95bb8d26977b546c77d73e812367f8d449748ed73bb39ca721eb4b18146c145dc33333ea255564c725a3976cdb7a0a256c9f58daf21835cb7493a97412e93e9d85b32aaafcaaf5676ddfa725da42f474acf97bb09bc72b202b3a298741d0a2ae95e5ee299bd12b0abf052a8eed9a4dbc2891775ff3a0544a801cc63b02f7c6dd53d0ea2533af2e26df2da8343b64daf5a955eaeae6739560771d04777a2f34b6c2956c92a63f30be578e4d2993d6323876d7ff0290c7298ffc74431ca03814fe2f7d8c3f967daf23bdcf6d43ff6cba1495238e44346ca635ffdf434b7a388f73abf00c4aefd399d)
(br 36
(pk 8 27 0x2b44924ee7da3ff7a5637d5fa922f738281daa6ac48ed956c81f4e3483719dd043c3be9d700b613f86a0b5c753ca9ea091d31b2a9be11f4e4c1ad233a29ef81edb2389144ba88f1b3dfbf5ff24ddf0e816151227c2fbd4e2e7457a76c99ddd4fb513af103ed8953fb535ec93b6bd3b7815e393320b6dab5953aa4a4d7e4d03d64f56a078ea9d740f6d8ff520ab5595390c6dd7ee5122a70920687eda9c8cf3e335c48aaaec3f7d02d6a4b8911fe12a5af03f6d4fa4d7ae968d3660af54b1bbdca38e1ec377b4bb991c05d2de9cd1b1beef9cae38eb5d722d36f745657de966c41771946cc5de85ba9e8bea5fffc890d3f9c98c1d6f3494c77edc579845382637c47f7d19d33238fb12b2a7f3)
(pk 9 24 0x1e2d2d5eec36f11c8623a88fe37d7fde1df4a2502d3b055d7395fcacd26f4ac47b2689390fed59d6f1d1bffc37b3371ddf0ebdce3daebf5dcea92266bf95b0d2bdce1d1b99ce96b782dafe3986999610f4a8954cc482a473c36b8df4ad659f3d7bb3882cd21526416e49b09764759319c7153d59d744875eea2a935d74a7610b71a2bd864302b0ee4587fe6b9a71f99a48afd70a7e4f74740ee70ebfde6d710cfc3f144b75e67d8c9e724c954c8ebbed46bff2771220ab9013f835af9935e52551d6a9b98b46fa659f35629ff349544c26cc8a66442b4e2417f02c77c23fd250f01e144d71d86959bcdcc91a91fe1ec2d73f90c1ad2ba3975de543ae7551234e644017e9d49338bc5ac325604a7e7264912bfa4dd424c1afcc6c2617c41def35f8fe66157c77c6058a443b5985fdb)))))
(br 97
(pk 8 23 0x44844f434fe1d91dbf5e7caa5ca0ad706828ef121553c4c3b23a0f52038c1344be979b23b8365d1689c269771e9cafc131a245a6753a5deeb30ec8eefb5f5f986133d082fd2ba899dd73fe9702d49d237a32f3449774c04f22ff3be933b3e7c41d86de63d5d4136f0c72e9c91674bddc74baab944fb4deb0ceecf848edba86f78b325f4eda3836bf1eb0dce93e666c9a32aa7d23a1695b5d2ebb2f2ab6c040ef4e48b3a4de47d71736d86999bd834e5d34e2c965ee4848edaaa9c8e83cc98ebf2c85e736c83e1b4bf27b279bd9377c14efc4973b5)
(br 119
(pk 5 17 0x49624b88732edce90bea48361317e3397b0bbedd68b6dde77)
(br 175
(br 137
(pk 6 21 0x1b7123fd741c1b2ed93eaa70899e2a67295caddbdcfb4ec9f33d7c4ea48538caf85739fd667b)
(pk 9 30 0xe535992db39fffbc0b071fefe7794b261b054d64e2e24ad90ea093e5d552ec8ef71f8398e540206c299eea2d2880a5c8e4f97a9237dce7f9a6d117f38efc9ff2f7567a0e3a0a02972ac64b986fef4b91c53642eb23a61efed664b4c38886db27c920bc2917bfb44358ae9f79457167b6c9fe382f05dc97f1d67b6ffce70205b7c2a0f0145e0f41135be248db7fff678dfd30ffa643326e729e52c853ce8af0593b0d60f4107562fe65ce8a66f09837669cd334c3d2e476b9c8b8ae60a152ea5dd5c7378e46e93ff0c5d0bf4cd2526941cbbe71cda81d0d7f67110d15ea7238a505a24fb26249adc75e4bb7ab1ac0e87305fe4b18fd55ac26ebb45c77f1fccf0f1a1fad4083a0bf0f0e892cf0a93415f928c6ff4e2cb594e9069ad4e267761c48c61367c8ed769341cfb35667457adf728798e9c2ab51be775240b7386b0d73e95d7b3bc7f1af9e674578b4de0f1ae52242ad5fe0d993deb364deaf19b60f41c149f71df95be1502dd5ecbb1cd7c1d644991ff3b01645adfd12ad4430fcb5d4eab3771ac89e7290543c35a77125307fe7c98925db6c6b021a1d27c1e22779770cd33586cc33909db6f7af))
(pk 9 32 0xb536f7abf17ed785e70c3b3e52eaa393f91dca77ef1120b5f64faa7739461497e1ca44dc52e022e3ca9f5cbf87d7f53e999c5f8920d94eeaf73176b348ae8718277de40ab56d0a6ccee36e186b7736acdca6915e58605945ce89e39de0bc4c2b69d9b9dc711d27c482ef9f171c1b288446bff3e91dcaa757ee769e7d5f2be77699f2afd86393de1631076d9752f12639ddcea906ffbb9f5eafcafe1113af7d1785e89d273b1f3a171d312e76357f4e699ef5fef6edce1db5c8f8d1b013bacd727d1f6a46476c7954978cf594167cfab92fa71f4546f8a39dae877e91d46fdc052ef38df23809f8dbc7541defabf00677af0285fffd4d26ec092d38776da71a5cba0569f73e98e3787f3bd78f7b90ea9c0426b78f164a1f1231b9f49f4b5fcc6539ee80e7c59f779b78d5f9786c6dc33be0f465a58cd5b499f54ed173855ec61f3a24a2577d858d2b227760dbbd52cf169c8d)))))))
(br 159
(pk 0 0 0x0)
(br 119
(pk 0 0 0x0)
(br 179
(pk 0 0 0x0)
(br 183
(pk 0 0 0x0)
(br 121
(pk 0 0 0x0)
(br 124
(pk 0 0 0x0)
(br 167
(br 107
(pk 0 0 0x0)
(br 193
(pk 0 0 0x0)
(br 197
(pk 0 0 0x0)
(br 123
(pk 9 30 0x82fb1ead877586cff11134e7159cf4940e098de0e27078bc4ec9c47113f93ece4f045bd6af608d5115be0719e8caa8a298dea4e0ead17b11e8ff3b078f6c45e148273e3c080564edea30507b1e2f4ec828acec424c4fff56b9dbb01bc9540ab76375c5fc549c39f15e54928892eb5693f842aedb10792de6ad6edce2b59cdee77f591fc08d114449e02a998b8dd645f8925175af24fa95490aecc0ac7b4ade05aca8c156746fb1ec2b7d669dab45edd808f88ceed3d070a82a226113e0e1337c83f3b79079d9fc838bc08265330b9d72a8c8d5ab442f0d81b132362b134e7153360720e6f98a930f893f0e039868f1bb13c791cff06cdc6f1791acb4564a7d11fce81c9e6ddab0d980d814640d3d0dbcc9ede376ac06e08238f40f64c7b0a0efb10711379bf1c21be0e9e1a3787b714d7e9b8377dae89)
(br 95
(pk 7 33 0x1a7956b74bcd9a1d0701b3c4d3ecae7f3fd9d478bc1e21d7ea515f9e5e95f83d8b83d0dd723917438875f80d8e57f9218f5fabe62e45d6fa286c4815afcb3af4fed3451f63e6d531beef9ed9f41)
(br 137
(br 111
(br 99
(pk 7 23 0x1b8b7b98074a4772986b4af82529a26b2c41f6df91becd23ac86c1cd86f124db45142b66290091c9cb7a99076f84e7e56ecf6bd6b070d0890737c8ede00db7c386a760b066dd4d654e26aa4fa02c58f0c4524f47314db6a723d5373ac7b346e35603a551aa5ec825ee7)
(pk 9 30 0xdb2246f0ad057923a76c788e81d79046ccde0601b1e4f89b71382c194a01a0e870da0acdb89c2d8921c3e0d97c23e76ad2e4deee62231708dc70b5c412ae1835cacd144e296ba0e0d6f06f3cc2419b5708723c53c204a37c0de3cb76f0d0896f9f2f05f4a0db25a9003129b16c1b5c23c2d18b70da88010b0e839f13e93e570d72ee86ee6d66a3d92844345acf4ed14af06515cb7512f60517d3865f15d1276f6575e54606e94150a5b825548094424d4ec95aec49b377384e076d756969f68306b5d5c1a8f6e6b8b9ab47e8306f3e4744d7caffab0368b8c70adecdb0fcf72b27d56086f3d538a888526b85079173db3c6edd44e880add07a08a95f08ddb70455c1b448de6c828a14af7447b05eac5351edb7b25683d4cbc8d53b10c32b20ef5bdaf33373a168a3db1dbb01f070252a388e6e0dcafe1a3cc3baa53766586d5ab47b4f0e106de62cf1e8c8b18321f0d52dcb5bba237538695d5b6633e87729e95edcc41a9f73a2947acd5f278fc9f2bb2faf28e45d5a11510c8aea5112c733e0c63cd8e5b72d14836b7dce7b2bacc3244a08193b4ad880774825e4d))
(br 103
(br 118
(pk 9 32 0x3ecc3268d7d15e4a52fddbd0ac35e631c0ba2c35391e1c42db9b1dd612573aaabab6713175cb959f6ecae959fc5e34ddc3a24fa7dee8348e7d6b8f4674b9e8d98d73ecae34a568bd439e4d1345e70b3e4f8ad85a40f190adca5735ff88f2222ae7c224f6da8f3fb29c4b8b9450e14c2a8946c7adedd79893a268f5e115dbaf314c9e5127c8eeb0d232790aacc4d4d84586b431da30e47179d661c393e7cd99bb1ea1f6d15648e4f5ccabe63770ad955862991c9f45592db5c563d3c8ddcfd6847d581aa77734e6d260d808bcfec709a1ca2eb568f28951e3759e3cd73ad1c83db1e7b6041266e4ade6fe4c8b59cbc91c8ced8511cb61e551e624d725733641c5f5cf96f1f6d7464f5645323e883fa7cfad7126a98a6803a56eb36e1cded10a6fe26f4493d6cd16717a6cf70c1)
(br 83
(pk 4 11 0xbcb454adda36f567f2ba1d845e37)
(br 112
(br 233
(pk 7 20 0x1667fe15242f0a62e6dcd8de9e5997e4f8a5648723bac0452f4874523c0e599b8d5b081b7a1d6a2fc2b64a12637019f637eec049f3f2f514114c94e0e1ee8b0bfcf93b9a7d1e13a870a6daf2225281294a47b47ac91f3e27c06b58f)
(pk 9 28 0x1196102cc96d92854c2fa8abab822699f2993ab56185e50e8af4cb2fbadcb4b2b3eb251342af5038684430f0edb35d6870d08979bab46cae2982da5838066dde5049a20de4c3c27f4384d1a116f39d9b92985ab638dc022b4039b07098747984df1ec0e1a09fb74b9f2d5ab6bcdb1513f2f87b4a531ab014ad1b7993a7dad60e37126b328881c9f52d989f3f884708a5d6f57930c120a2a1d1263a789e1120715619f707179db299479b8c2b51fb9d96fe2f4cd870b44487bca081d1166524cb8395f9cb3022241c299adb3797bf88478bd3c7f012f3bb51e23e6c9bb51bb6f2cc226f668181cb32cdbb2b98b796c24c3cb304632c94ecd5ad45e0f0509373948e7dd808df531bcdf00cd8a45e3c9070a59ab9fc684b4654a7f02822f298b5db14d5a0af337ff39d01582e78e6125059944a23d5a8a5c928f53ac34ad49298b83e60bff0d527944839f65b94348ba36408ff8695c5fb2551e890198b9f67f529ea39756a50d758dceb2c8d25447aaa567f46c2d471bb252a899d60acf262df8bf89fdca4fd2a1c154ca78460ad4a38f))
(pk 7 21 0xa968266f81de4bc062668c48a6955f02a96e4e7a3c056bc1cf29596a908b3987d585b66528bf51e8db76a7873442303966cf5705469e4b330b5cbcd9aa596d10b6399ae0b9300a78a4f2cf20b3806ae7fff19cb9158383c2d37))))
(pk 9 30 0x1f6b79076ca508edf14b5aa371ab1edbc6ea325828bf9d894a37f3e69928c677649deece70df760db2f93ab57ab51e1be35af39d6fd56188f7f334e7ab84c205789a1b7ab59a32042e236f2b35a14902a9bccaefcadf1bc077635a2639077f52b3565860719b84df8bdab5fc45b45dca12ebec37e55a2fd127b738bcaac6f24183869ca15fbc80c165f2fd03acd55a2f56269a2bca0accad2b40816a9be6241cbcd986c1daf25f997dab1449b716bf6c0dacc6fbf8a2ab47b37889153c7b1a08b1c051e1c27a399ef34aa68808b4ae24c131d97b64173e4c7b2985fd9956cb5c2c97f193d94d46d4980d850e0dbf8f3b3c9e81daf599cf54441e7399c52af27c76d051b6b81838062d550141c9ecf0f2ce528507d488cc19b6f6298d33564cbf8503b0c9d75be9ce5263c88f51a0741cf893d9e0f01a70cec892e0c145a576166b5d9ea920cd78e7ce4f19f754eb203ad39d07372f2d1010d5398ecbec076e8bf3da94a4ad2f3cf0b2cca92d25b741547b5eaa0f2940d038dd5a0216eb8a51e6d8f)))
(pk 0 0 0x0)))))))
(br 99
(pk 7 32 0x4a4b1093554056f96f0f5f96f815092d92e706d36b701af9537289243dbecfa2b0a6d8e210989aa4c2b77ebf010d17e4f35683a8c1e7b3390a9fccafc048ec075199c1fd43a22d7e4e54dca57f14260cf7f6a3dba8935b1eb55c975860cc1)
(br 83
(pk 0 0 0x0)
(br 95
(pk 5 24 0xb5fb9d968ab2a9b25d66f2934ec12370eb4d5f3fb5ecf99d056efdbd)
(br 87
(pk 7 41 0x31d135fb9c523f596daa44e5d91d12acea2bceab652bd8175d84eab72d878c78918e83cdd7e6141c0ad5af0495f8afd7f4b530c9d2d7ec43257e6e57f96fd8f23ed30ea0ca4cd22b3417a42d1)
(br 123
(br 71
(pk 0 0 0x0)
(br 122
(pk 0 0 0x0)
(br 162
(pk 0 0 0x0)
(br 112
(br 114
(pk 0 0 0x0)
(br 137
(br 175
(pk 9 31 0x2c9195902ef1be0e2739dec021e22e7d2f14883b48b111c056ac28a7d3c68f0d0882ba9ce1692cfb5545d6a8aea1eedf0173a32156e8392b138486fea3bd6abb010d9786f69141d8804c43fe733ab376ee8f1bc6a932ddd55aa3028a96fce058683415d499bf8f652b2110ff28053db79ab6ed1b3ed3b3117adc6ecf0789cfe1104b48ae540d8de049781b73c653b46c47a3d9e51f0727306c09044981356dc8b90764c44133c4a688b9c70280702c147c137b236130af04e8c7d2713b04db9b88af67db9171a465ca8281d6ab7c4e7b2396a12fe09c967f02456de7b32c0934525be1789a82178fb78de6e291be0eb24751f56388d89ac7672de28367da36cf13bb9b95460f29a4b56bf25ecb57cd586f073da766d826de0bce37b359c3786c246583dde83b7b7617dba2bcab95469d8f91596e72918ee5133b718f93569572c4a97eef759f46f57e2a360466c5053da650077731b94c0d86e12058a45f8682baa64fa8e029794d3567d8b59e131fab55f4ec8e29a4e1bbd8535bc26ad25a5c7e9dba84a8c53b51bc09476379)
(pk 8 21 0x1542b7836bc907eb5f19c5bc8555795be3e29ac9fc6f11e3437c50d4ec5ee5658a75321fca8091792c28369da0e06d3306d4c5312eca92eaf2ac96dd0e9da1049f4b7ea7f550d12483e588f18f8a425e79baaed6423c3af2ef63cf31aa99fd07e5138118a1cc950baa9204a63b3837cb438293eea4f568c49cb6ef5917e51db0bc8aa99071f297adbd3b21f2f9792496f2e004be568a4224bf2b27ba49d66e4b90d7c4b7da8cce4cbac9f080209eec37dbd9e1a1bbf85a7fa98842507b7e7))
(pk 0 0 0x0)))
(pk 0 0 0x0)))))
(br 158
(pk 0 0 0x0)
(br 94
(pk 0 0 0x0)
(br 111
(br 107
(pk 0 0 0x0)
(br 137
(br 162
(pk 6 20 0x11faa6c9b81c7ba3c35f5571d7940424ef2a901b9c5e3722aa849896af22f64d9ab2970192ddeaa9cdeac8e5b457db8f6bb1ef2c0d9beb3)
(br 118
(pk 8 25 0x3ec571be2c10a8128051761915ad66457cec3955b16c9a133d72769b0f2b936b6c70de5b0f0acaf2dc1e522dc27d7452ec0515e1e6f41fa9041b4d863dbc4b9d97cae2d85c267151e5bf5e5155656663a256f829ab0f09b46576ec0f529692b83b9ce7025535d1d65ee8725786d97cf759639af660555f0f645bb169927f95e5d5bf26036c745c98169b4493eb357d8545463570720d289acf592af52552bd2b33d3322408644376e3266bd17b93362b7c83abba80b79d6f25b8143c05366dc48def651f67960c82eac0717e6bc1d866b37)
(pk 9 29 0xdd907b7638df2e54094999af47accbcb09046f9f5560de4db63d281bd1326389b62a83824a55be2706fdb9f65e110d27d072bb780ac293e5741dbc129521c12b2529293310764d3993f6ede0f2ba268f10be6137b1ec8069b049175935a243955be0592cd62744a3d99928362f0bedc95e5816ce9073891cee62db518ecf35acadf078bdbdde02f94fa2383eccaf94b6f140c1803b2b357d47a0f522b8470ab56ed12a45362d6b8de5f4601283a0a249fb75be578313abea22f24ead42a04a154798e559b59b444e0944bd806c56f1f84507441b9c5794d82a955202d7621654896e4ccb9506cc56f82b34b652979ad647887881b7986b48e0951c1808a552d7ea31c63848bf2d62a00e0a04a6e006d45a0585496b7cfb4ecb955183c4e0497a6d1306c26237dae7b02554acc9ae7)))
(pk 0 0 0x0)))
(pk 0 0 0x0))))))))))))))))))))))
(br 163
(br 124
(br 131
(pk 0 0 0x0)
(br 162
(pk 0 0 0x0)
(br 113
(pk 0 0 0x0)
(br 138
(br 121
(pk 8 30 0x1ba636716baa360304a2c14ea8b6e8562d050b377c6dd5c59c0b3dcd50add7246d554345943dfb74cec4ea1f2ccdf138e863fb198c59669a57cf058a176ea9ec21d3782483354545e44770ed4966637752b3e82eadf9bf8bde150860cc51567e62ba36b7dd4c7645961d310aa868aef41c48d341d997d746993bbaa256e9e18d18f80defaf10d4c41d982cd9138c7ed141a0a92846f854966f2b973af798ce024b37d4c89ef37ec74337e898a1bdaf89519f2b8a2e11084878a2514d56ed34091a8f9133631031cacbeb18d4d43613af19bca9ab813156e6e8f814d477fc631380907ea3f32f5f06a972bcd4a8b06ee88b06151fff906d7c490753228e907360eb0dbc387a843eef4544aa69b5caa9bc51e177c3)
(br 161
(br 122
(pk 7 32 0x3ecfa7aa87d04ee2784bfcadc9901c22eb1680a2a895f67cd47a0645d49bc1ba50e0f22d2cd2141a1f5707df21ff3a0d07e259342dd60592caf065a966cf0cc06ff1587d1205db8421faa05a25ee72697d0aa1e3e8325b3eeb1ca861ce45ee19a9407f55705011683ffe7ba13de1e6c1ba750b1f8a6f7fd)
(br 167
(pk 8 33 0x6bffc045749ff8913b9ff16c32b6e20a012f4e61f2b9fe2b3ecdeb7891dc1644ab597c6943068fd1866448f62c3c7727d482aff65f124145a19a8c1b3e20ffd835f267b5e961103f483e06c3e6e838cfaf65f7baa5a437570ddab168666f07c3c436e4bc785bc5ebc9d58914c9dcd5b9d568ce378335fa43307aa489fdf58b7996bc0b42c1b0d3d569dc0c110f83625879c8961587)
(pk 9 27 0x7e9fffb264ea9945fd90a2422b2eb833f69d07edc1aebd250cce6f0ee78809782a256e550f9b93be6e7425506788ecfd79c5823cf15aa6506693f079c9feb73ec0438ba9dc37f4bf244e452d520bd0604478e4d587c158b05008792c7542fb22ca6a99b0198f197cddf50b4c808d4720f1dd129b1bab60c2a1b918f847bf759ff8f01d507ff656f3a4b0dd0b06e1e039b56a0dd68925db8418fd569278d0bb026f19a28057f26ffefdfe834fad34606f54543f236fcc773a1ad28afd3e92c720235b53cc924d124f835b92ceead5480c839bb3041ecd90918081e9b773ead5520f9f4dc37a307f483badc30358f0d4460f4c9737950ec9e7d50d0b569b87a6a111683d6ead9b18fd28ba12580d52cf3e41afbbfd0b1fbccceb70d6c8f7423b0d6ab7e0325ab51545fb30cf34dfb9f261f5a730d15cdf5b94d6ecf342894556c1e7c448169b26fdc96cf17e1b06e756a7d598707c1faf)))
(br 166
(pk 8 23 0x14d4141e78234283a9bf67ff98af3611a2df645d48a2066fdfaa9ad5a5ca677722f4d10aa516ff0760e4b81955dde60a3ec79065e18c1a6c823e691f17937a5f92ecabba3f6a79ba2b048a5f85f063f59915e918166ff1e63c5e1f77370d26d06b53ea0eaaf3169f6750a331ee84afc19d7a6907451f5493efd259e81dfba79fbb275e93caf79d6ee278d07414ee4b199ff6b8c1d83b759bfa99a7dcf56a5d919ff9f0769e22f1bf2cf9f491047ee7e0f92e85de8c27e90edd514a3b544aa69b55c3)
(br 155
(pk 6 21 0x8b412883a6a6b3670be7c87617ea3717786f2e0ee964c9f71daf590d70cfcef6182c7c94439887188505f145)
(br 177
(pk 6 17 0x34d554380dbbaa273692d1b43e7caa3321eeac1fd54f8d23fd5c933f43b498e1d91d6a97550cc80e1145511163f1aee318d75aaf54e244f8e61447d536f)
(br 181
(pk 9 25 0x1b9dcc87c6b73909f57adde70665e7cc7a6ddcb32f2bae4cb6ec1e6382c959f4b8d5086e21413f25b2ca2028a0329842570f0a211c84897426d55e7753402370501bbc96a1824da5b879bc7434d4da253c3a534120fb33af2c6af73ed4f125bb37ec67cbbaa646c75050884421f726799dbb3ba0f501f97e60e8dd8d6fbab2545011794d050796f3667872258f216d1f46e67ed5960f4392e8cf727ad6865ca6eaf3783a9b2d50abc5866518b935d255fca63a2bdfac7805b3b46a4b3c7b9651c189f16dda13f517095cb8a3f47596d235c66365b48cc13e0e8e098ca2b9455555ea19171faa5bb28e09bc07320711aa2d3d5782ccb0927ec10fc9f96031c44f4b26596c929dcab1499c637c5932c7bb2ad0c5cc59249aff767aa9ddbb1c4cb4cc1510f1f)
(pk 8 25 0x2aac9eb1e7aef36b1f961d97314daf23a5d6afd5933364f94c7e9395087e23301cd2f32cb7ec132dcad7ad412a189ceffd3d6920bf5978f59ff112ffef3d51816427713b1f661a8ef053e7baca798dfaa19439940e5d8f53c3750d06625df2b8e078e99689dd69265cead43b4b92d071444c1bbd160883433b9430f4218fec9d28a2b49a904a2e9125a0e8333c1f8dba314257e2441c48e9fbaf06f8fd3ffbf)))))))
(br 183
(pk 0 0 0x0)
(br 191
(pk 0 0 0x0)
(br 121
(pk 0 0 0x0)
(br 135
(br 155
(pk 8 29 0x14c6a4e8dd5795fa048e1d07fbc1fc7bdc9f3f4522c146f36666c9f29061cf2d95ab74196ba5cebfa6be91f8758f0a25323f78833755ee20e2a7c729b905882bf4a267d334bbc3e8bd683541bbda42a6707cdcff0c3de3da6b97eabe7d4db1cebd61a9fe1f07fac19f2392741e0dffc741f05987520df4c2483afbcf09368300b4dba097f8565e3bffee71f54a2c192b565882aa9568e8e7eff9916f677d9c83c2f7c9)
(br 169
(br 161
(pk 7 23 0xdb1f92aab067c9f127b94ff4b1ce8a816fe20a0e67bcb4badc7de63fc5f061eeb0d7dc8a0e65f92e192dcdb1d1bb94680bce219d070aa8af2d262fd97c8ba957172a92cf93f8cdb4bbcd6e2b)
(br 168
(pk 4 5 0x1b367b34a0f2d521d)
(br 189
(pk 4 10 0x4dbda0c8eb2f637ff5293e07db96e3a97)
(br 201
(pk 6 22 0x83db419ee6cccc9ef75977945a5d47daf97fda31cdc1039c53e23e4ba2e0fe1987c709c748a313f798d)
(pk 9 32 0x6585f9b9d5fa0a86bfa04515de4a86b3ee53583db06a0d76552d64c35c32786b641a77b2d16e5355579cb8cbdb55b5410e44eff45829e54393559a0e0141f2d93620c907bb3ec6181a306b8e3a65f3906c7933317289a44f96909f3ec377acd6e3e775ce1d3739415e7c967cadddedd41fccfc13e592d2e9d877dc7c2d106cfbbd3b0d02545b77b6a937ac8d22d2603b132f95524720f6d6a1fc1350ffdc1a9d839e182a729a8bd52f732f0c1602522e3a6586bb6ddc51f0332c36c370b40cdf282b741b32c567e4f73a07332e0c38c120b3ed27ca2e517b971c30364ddbe45d8f1a7c46dcda0ea5ef2a86c509d36837d8fe33188eaa62050b6ea8d6a4f5ba5f6cc3b20a8b17a6438b80cd441edaec83311a4dfe8dd83c8805494b43ff30070631276f055e6a337becf30c87e27ed8e8c5dccdec8bccfb6ec190ef5548fb9e0720cdbc7aa8c7c19a86ddb0f59906c787c6bbcf887ef93ac11ab59dc4ef37ccb32cd628ff830799d54f89f2c8acdba8aef19c1bcb1bc68e4ffe719e2c14277da938c27f332c15d4561aad4fb7782aa48e39759b7b)))))
(br 99
(br 218
(pk 9 24 0x6d8681a831f36f772c5e419398f672ec6aee5160ae4996377789cf56e83373cb3279d1c1aa22f33b1ec55a6e9a3067af73746e12ddc709f1e15997d6896f1bdee59d50f065bb38edd4192dce62551f17bbd9e01988d0dfb70de63b01d0701a2c962f270f8b4fb8f06dc845f6c3cc275bdf6cfab5568a647595cadc5ee715b49b6eb1386779cb9641ed8a234f90655a2ffd03f371f738bce7c967936b8bd3799c2d0c8de1e5c46f060187f0819eb1643edb037583e1961338be2c1588f7163c370f5940ec337b099e27183e91d333ad5a4ef6133471f05749309e241f07e3180e37cc1fb731f39d67b267361f5d4689daec6b74dd1e06b7b6c4e13f5e4f7c0f91c9d7ba071acf9e83cab5aa3c37b7057c73e834a68645e17c58540a8f9cb5a4e4189d1ae551e276175c91d)
(br 211
(pk 8 20 0x8b34b133c561bcd9ece5153943a4e077af26892e6d4288ee1074351779a6c3d55924e6f60e6b25c6eade61be37b7144fc8b964541f378764e37ace10dda4741f079e81f1667055bbad12c27b15e584e7b73b6f1e10bedb1ad10760d83590e945a6a8371e0d45c1e64be892032342b3de111c17808af6cdb4e9f2b57b9ea24a2639395a83efc672ac9cfb61d37b241f0df5c597065bfd4ea2b0e97163917449e6fa35a226ee7ac28baece3c3ed6b198fc941875124fdf)
(pk 8 22 0x185e60f186f7b6cb5b8bcefe4ae4bb3125c6e63c2db318647ceac94736c345360733a326da59df5d9ecc592b98307cc9d2cf1b78ccbc2c95cbd8bc27315b92dd4b31a59c3061c5e25bc8320cdd127a3db3b247b0c9658c53c27e63f6f6e0dde471f996345ea21ba258f45ca3f246fb901f376bbdde6c7bad074be5939f4e7419b63ec4fd613d878c46e0e22a97a331edd316726c89e703632dd23bd9066bedb786f8f1786e5537c18563e1be0ccf9233a0d8e309c470d7b33c7f6e0d2e4b0ade60ad9c532bf120fcd8b9818defde719c83c1b9d4d07d07d4fd7def87e7a37e48666413ed806346ed2b91d106349982bcc12c7a6c1d7993a24ce7bad)))
(br 92
(pk 9 29 0xfe3524d965da76a3c1b0ab94168fb105a3e6e0f819064edb12c4f466d8726f841536fcd9c9b7d85a190bd846ed375ae4f4724b44832de77b0d49df6987dde8361549f483903e3893ec83b39bc15ec548fbacfa4b4b9f6fd41a24f5466d8e40c97cb1ed9c39620cb0f536d4945a01a0e6dd5042b1f619cb4ae41f6df987e2a466df008fe8c634a008f97829f6b71eb6cdc390c8e5db6f1f6a46dcda8c7acb373782bd8f613389db673a9576c12150fadc6a29829b752020ab78c9edcbb95e67d65837853d160898718b5d43e8373a615cc0413e3db0e5b715e3ed173ad5448b9d1fe4c7e4fdeec6c20f9c822355cc9e1c8f75db6372c63526965be899cb61368449d0ed16ef75b764f945b63f7b94c3965996999bdbb64db72e227489f31d8c6a3e277506bef7f3e278dc376361bdc2b308aaa5fa3e67d52093d75b4fbcfa07c6e9051d)
(pk 8 35 0x2fe6f192c47b2d2e299f235baa49676d93378560caa4067b1ba3e1b0a8019b8937dc81f0d832f79936b9c90e434897bea6bb38246f1caeadae09318f87e8e0dea7c98d3e7d0644ec4a91138da4f4ced75c5c7138fcc714e4fb5a188fa0746de6cb4b807bc1227226283ede41bdaa4fa63eb31c7b56b3f7c3384aa675a277ba579eedb5c8e091d44ec36331d2bc496b9733ec8e2d7bbbcdc7c14477d36c329719dbc8363c19c93272c0fb0c9c098c271f2fa30d10d33c1d99138de6eaa93d828320914da63ee19d4e7088a2a1fb169259f4f50641d6ae5d60a3ab7)))))
(pk 0 0 0x0)))))))))
(br 121
(br 131
(pk 0 0 0x0)
(br 118
(pk 0 0 0x0)
(br 138
(br 169
(pk 8 25 0x15c4e0bbf4f765c6b22bd4c7e9718c487496c7dd86cd18b78085d6f94712a1b44fdc66bef26e9bd155c1bd895dbbaf150c49dba89cf3182e44b1a883a674ffc902527e0e1a44904034332fdcde1720ab9dda2515961b2436a654c29fe67e337b2c19a68744e7f20e2f383a63350734516b38a09660565910d458289c9d54b9f0912b720f0a2b3886816a189d8736648def37fbadca22ffbcf1816a99fefe9b15f9cc796830663fb)
(br 99
(pk 8 28 0x26c77dd59cdbb9a1049139645c6f814560b89b43ca4ddc9eefe21a48a4d120badcfeeade728abcc6f1f32c43fb62a918835e528b35d4fc9e1992c06cf3dd798414f686012ad0ad885d129b4582f790665ccb7f14fd75872e7c1bf65737c498912170cd0aad422b5b87c653fe9a6fe86b255591224e82a256f93d5b171865cba132c101fc5f2c172e6673d3b9fb3c6782f332f067d45275655a21fcd4c6e9fb439b0f83efe090ec0bca41a97782e5575e333c122adf8129b8a3fb133e24659fb3d5a512b7f3531d)
(br 183
(pk 8 31 0x2144b4d0f327c6dd50c7eb3d60121fd80dde0a8b6e87f195dd56f8247e2141e100c49fb1fe68d1178e094683150d36cc3eb54c82ac80f1e79548bc7af28c2ee8cf8c1b1e58341fc6332241c5a2a1b4dc6510ad960bb96e440be41aba2f1b9d1b66a0ecf87c06351fb2cbb6e825d4c61733f0bf851e7a10cda68a2d7e37782f866eae5ce5705a920d05875319f0689504175b80c5a67d19baa9bbeb4cf972b99f528b0530bf8e9ca06d9bf60e8f9ff092d4345a739b)
(pk 9 36 0x7798c7d84cb3dd946acb42d3585864b41e8ccf2d37318f78c42463cf8b5922dc8129d22e24837991d9c8b151761f198c63efe5198c7ea40fe7906b8a2e9a4eab832d1e344866c2cd72a0d1412dd0a9e2b988b415d661b299cfea9cf8cf4289453159f528d1567447b7602fd59825166f3385c2be321b7324ca572ed2e3f449bf614501b5acaa918c5c657590cecba681b8cb462420266665cf22dcba84236dc8a121a8cfc6cf122b7ad721f1fae2472ed661a897f0859f353c6fcdfccd1e580c1f6f1ee84221f5be8959a1e205fadfae5de8ac219adda696f9fde619a766f45830485196b34f4520f0e7dcffb0c6c5d43b3289a3e2d5ca2d14172b828639efe3a0bbc306a118c4b7e0d7a32483a36747329a4b12597c174c866b920efea919e07c6751f10db94633818b2a866996ff2d3c65c1a2cfc066f73ebc211d6180dce8b2582aca0892e5450cc3e07e9e4b05678678596e561a250539af224a2c1cd99753))))
(br 166
(pk 0 0 0x0)
(br 112
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 122
(pk 0 0 0x0)
(br 182
(pk 0 0 0x0)
(br 192
(pk 0 0 0x0)
(br 134
(br 152
(pk 9 31 0x46ecb0dbe0367ad46789e96b74221eadd09e243f6e918d31f77a1d5361adc3515132e66b759f84b96ebf87db2bca36ea69bfefe2f356ed175a3997354d868a95e997e4d5a7629ad4fa2d69aa5b70769a30ee9075ca9245dbe9662091ba2472d2a11150cec42b7ca1cecc46ec289272e5fcc2213f7fe9a1bb640b4263aa637448680cfe8396b38c2cd1f9f55369ac30217136d71bb38a6e545310492c4e8916bf60b87c09d346622da6036efb1f52e870d612792c678a6fe2427d344f8e68af3357326ff24ba38a60b87dbb3c9127f8dd9daf07f65934f5cad5fb69a42430c5b755145a7d356a93332e6b52edf914f9c4b73a669c4f9b925017135deb709faea43f0247cd22ff8bcad514c231fd37d76407ecc3bbcbb615a91d2c1fe52ce1a9cb92e217755e5a6b137e05d1dca876121e8712a98fda0ad8b7eaa24badde9702e3ec2678a3ac2512157387c685)
(br 162
(pk 7 22 0x7288c37dfcc92bf6ce56e6894d58f79a67c0e19905f61db9d2541764c8e316fcdb12a979a43bac959712a346e6037e5d6db13f679437bd0d01b6d15ec43f293a40714cfbc98536c9d37b9d124fb6ed9e4737e96dd2e681cdcc3b3d86bf4b427c176fdba45c46a9b6ec9caa9f589da69dd867b7e9bc3373eb873cc8764725817d02ebb)
(br 177
(pk 8 23 0xb5370ddbd6ed70ba5daf67a6dce2f1e4e55aed99cff2304fd55ab5c2e2f3398eeb6da957314b7dd69a2c87e593caac48c5f7944bb7b1c4fcd84fba75979d68913a0767aa9f49f5bebaa605e06cc522fb878b9fb780af285a29ded49767bdf5e64c275a96b1213cd9ce793269f9a474b9552faf2d62eda175f585da688dfeb72e5fce5894de68760452e15eeeb6da38bdaf6ba2815153dbb46cfabb1e8d0280adc17c25e4e717a103f395d7230bfb8b9926d7a36ef6e9ff84d7db9ee228a25a78239723bf24f6bdee2fc982242f6b5d3)
(pk 9 34 0x1ca874cb7e0cea59f91d468c984f23710c31fdd769a01e79722d3321f22258fc43739891cbb1e5164cdcb3b2abecd7cf6d9ab07f2faf1ed48bdee05ecfca8b01239f6179e4e5891b83fbf07ee2dd1cb561dfa09bca1f6eb4d5ba7ceb448db26799d3c59556727a1dd62728685ce7dbd86f6a30d507e73fb8f756e283a5c7e17ee29f1e4eeb9cd272e5fc1fc2219b09f6dbf238a6140b80addd6336b93623613fb39d6df90e72baf35ae85848edbfd3ec16a17291f3c210b8850f716226c854343b0bae5dee4f179ab7e4fb7d25c85b7146ff94eb426dc5b21ae5cc8ef7dfb3d65d64b97a9984b98b4f64cdd67d338d2a93b66838fe83cfed5019fbbb679772e4f1787e8e0fb262fdb0d7b9bfb52d629148b178fb3dd6b9b219c7975458bdbfdd27c3eb51b98bdc8ed7592cc5b7d382079d33953f64f6b510c51384d2d2ec091a2e60b108ddcd7e1008f2f5660b86669afb37b271b))))
(pk 0 0 0x0)))))))))))
(br 131
(pk 0 0 0x0)
(br 118
(br 191
(pk 0 0 0x0)
(br 101
(pk 0 0 0x0)
(br 135
(br 162
(pk 9 26 0x2e440f155c9bea1385c0b8adae164654f837564e070d42b0f85c3d9a8ec83b766817d717ed936d39736fcc974b3bc05d0786ef258bd324fb4c9e2bcbbcd8f5c76cb99b66afd63863d559179838718e81dce93daeef3aab92a778ad3e72a0d2c7bf32e2174be7c699a6fe97798e557163d8f6d1715c0a0b9a92aff529fd9f77b0de8a6453bfca839892e533340e7f633e2c7a0c2753ef2acf419a89136ecbf6cb8ed26391c496317e7dabe620583989d8f3e2b8891c989fd71b7191a9de72d281c8e0cdec470a7199911d2ac79f69fdfafce6867d5db3d91d3b13fde7c506f92a88e81c9f4c8d76cc7fe89263a8fe7467ed895d32e3951c17f798e092f291ce581ea9575cef3fb68c4a2574fac9ee7cf22c944b5d4da370523b6cc504726e645d2ed269ef067479077fc120a0bc569a6dce5c9b9a68ba5f5ce566a091767c724f9b9bbd2f0673a9761b48f25336c96393177a1ec3941f1c4ed3e5348e8cfc0f8d04c785c6ef3724c3cf79ed5ad)
(br 167
(br 169
(pk 7 23 0x15ccd41ac999bfdce3e7e992c9e5861ff593c15937b8e7357b0f2838a2766b948e81c5acf995647c9ec7a2868f7d67c415f3cfd8f4db9d15d706314db394a051587d4905604f220c7c748367d9ae533b49a924f8282b1dc2338caf75faa106e2c7bfc35f95e5ce7e574540eaa8b22e66f599f3c9f1b5)
(br 190
(pk 7 20 0x14a2b0a8dc6d91f360d627faa1db94aa7eef519b6759ffbb3e1e46dd51ae577bac081f1ac79d757243745e273e4f7669f23914f2821e7ad4a37b5166ef67cfe1f0e8ad5c6695c57843cebffe32cd8ca7c8758b1e6494c2b22ab947047fc2613fad2e48a4e36fcf0aa4f3651fe9481c2b5cb130f59e86f5fd3)
(pk 9 28 0xeb32a95de648ab327e1e9eea9171221c53a3d249e785dec307e2937d61e30bf2c375a087fb9ee8a1d0173b4c8ec34606d545b1ec34575ae4f2274328fa6c5a5358f5c99cfc5fabeeb73fe9a61fb52bab431cad4c8bc04f23dc18a634aa1aa5056b944c7124fc6541aae48532b51c3b6b9682b57171aaad138bd33fa2fd7b9a4dbd73d35c6a2dfbde03e6c659929ab5189e5faf71f2b55506cd52808fcae0d15892fe798ca511b84cfdc46a1d996a9f114cccc8e45d927f3d56ad44e2244a263bdc9cc955eb0489feb4045f89c49d13bac716185ee754bcc75e48ad866245bcc4e0f67a59de4936e64e71f07e94c3d275b35999176a1f8e76ab346a38618a87eaa2cf264fb9920daad15c56af706e1879c789d86b7f2649725715a6d1b2396b06aaf71bc5ff07c39cd53a2983991764d97c7e514c91c1a99aa63bdc0e7a27a5d5c536c497be9ff0df0c9f69d9)))
(br 122
(pk 8 28 0xeac245879853cad0b87eae27b6c46efa93095a479122b0e7952377bb0ceb9e8afd11bac152b6a46fb22afb3d9fc3fe3091754dcc5df0e1ed682e57d23fb3edb6912233d2e7e45d861d049f33f5a43f290f9333c83ca4e55d72590f460d6a92f9ac255697f21f0d043c47f73dc7106efffad333e282b752fc4ca3722e666c93c373b459f2b91dde24b949f1ff0ab4cf54b0b4ab6e20e67c4ab15c72302baa1d94d7bab45ac8957bc9661a912d5ccbfae9e3e7284eff9ef9b526442a71fff4a099a27553541569ef2308f09d5525741b4c5c9)
(br 177
(pk 8 21 0x16a591f0d2c856d77b0784e7969611e4fc9c479fbda5cada3476d8b26f848aaa1e1e75c62554cf4a78f61ac261adf2a07a59641ec72c99e8aef696ba781e3b7bad46edd9799f169d86da3809947f058f39e6797bac1f1a67c597911c7cdcdb349e6a43fc992c41bf89c83b27c59a13a7c9ee72cde4bb7bb4856f61787c381af555217da4aaf92a9e7fc968b27c0f1f02d14cf97e507cffa60dcfe3ecf7f07ac89ffc61b5e387f054ae70e46f160ddfdec751fa2dfd046ea573f586e1220ee2eaae050598692758a6612f1c8ac3dedb9c5f8f0ff849d3ec976787d2c8e613f07d8e8332b4e98fee3b123)
(pk 9 23 0x1de3fc3b8e8a5af584d1a0d1fbbd175907d3cc982e11f2d69aee52983eef638b33b0d276271f990f736875b95c7bea62297947cc9c5397f44ce5c452307e1e76349f92a298769736a383e62c795cf20f30e4f8553629b8e63badca457b648c6c82bfa4e4508fab95a26d27c348bd681a3dcd8765cd69a5448b83588ad47b5ff1b6abca1e3db1cad0ec9cff0ffe8ad271bee75bbaf08b70e6a879335682cd38f0a60732ca8b0ffb38a09caaa7b6487c51147d3678babe9b1fad5ec8234cf3c80b0a2949c6fb1e9b630e0d13bf49eeb276f6a3d925be136827cfd6822c2c7092cf86f7bf9ac1882021ad91e5147247267f44f6dcb9d48ccf872ceeccfc21d8de0de68b6b979a43e19724679aac8281e6f848e9e67c3f46613c44b87bdd6434fc258d51c11b6b764b5c65621eaf9e60d1f7f993099a9e2b13d36cf905ae1fd6695903c0f336660d85ba3e097853fcc834633309cb9b5a046dc142aa356bd07de65287d3d4d35ccb16ddb3d36d14127d6afdcd1f8e49baaad36f9c14c26ed2417ec1a944de68f8128314ca32b123d3)))))
(pk 0 0 0x0))))
(br 138
(br 112
(br 156
(br 190
(pk 9 27 0x176a386d2cf5dacccf545dbd3af353262b23ad92502c9f4734c39863405f0c352c0fe18ceb24c39fc98e30f4f28a3bf7e59d597e2cf90adcc51cd5f51475638bb72a573ec331c99d192647f18478bc041f2359a1dd669ff00e6a8d8f264d905449f31f59a51d64359a2899d7e7cc2334e3ef1a4789793205f93ed6749919d32b1bf2177a6929c932277e5fec9a00721da6a6c06dc5d72b2673507c029b79b8e3c5d4f37f7fb257783f8605b181efbd24dc49d63d2f77aaa36c3cf14434954caaf7f937e62744b732cf2e5872aa9b6928de65e594b1919b23073cafe1999d1cc8e1120a7dfe5bfd40911f79061c2765d98b32f2bbfc1f3933995932589f1fecb92e708673fa8b8fa4d15d9a4cfaeac93865d5aa888358e2eaf4b0f94676187113bfdd4f88457175bd28c04c36901351fa37494b3a676794949e1c33e38e661691f8cf0b1997579331b2624bf2759caf2d2a34eacc644b10fbecd2bcb9d42c34a28e0d4a3a417d573b86e534f5873192240913fe05fa954663ee39e58cec30cc8e5de6985a77faf)
(br 155
(pk 8 33 0x34aaf0891c352fcc772a16f2a62cd6188ed3549f6fcc9e8907a8594cdcee39998a6659b438f167849eb254b3d127df92ecb38663b7e85ae2f369a825d92a7f64a27167ca6844496fc8bb8e6a59c37f142cab9e4fa3a888ac3361f6ff9d05fd90fb95a7f61ca16fda2b730d507bc629b0137b76d23a34e18d5c737b3caad2c999ede8ef325a6504fc8a3ab7aae189122bd2c7ed25cdceebc0feac1ad1175e42c99b99d6f93299a6bcd7f6dd92c5356a0bbdcea6719867997f53)
(pk 8 27 0x1141fff31de6eb54cebd266efdca5d8dcd1c238f0be203b23328d97d937373a23f263fc61fdaaf799bc0f1274cc99189056dc5ec91be74789a86a4eac493171e26e6cf2e6d21b55de0d5517e638910893eeb3e5bf77b0fe5460e45e42a355321449530baaf993443e8e7feefcb3f0d2801c059331d5f644c36f65bf08b9d72a8c7e5d59e30e34c578e48af474b1fbb2fca8c8f0b3fc3f8747322b38910cc7a5e45e75465cc0eae17af693fb7e0dc27f9fffb8aeb2ede54c00fce9801e250f326542ccd6172b9cce6546d57b9d255fe85cd9b99f2693297683b7f531fa8c96ef5582453fc7caba448847c2d12a992dceace8663a2a8fa36eb69a6f54c171ab4a3991d46e750b6bf0caa2fc5caf361b3e0d4bf5e473aa659c8679a6bd7332ca61af792d46d38c1d63ad)))
(br 161
(br 167
(pk 7 17 0x7586490eeb42a73d92b6095adcc22449dfdc6a67c386ffdc76aa0ac1076ff0793ec8d4cf215344ac3f983e1aebd20d0f96fd7fb21da5ee9621e16b3fa07cf72473da28220bf8455affd20d42fd057f679f58bf3dd54970ef90955b9abf4b986b5f3aeabdc3b17faf)
(br 158
(pk 6 21 0x7fb4a2917f67519f9c274f87619a89ea68cefb06b7e2fdc73dfc9ff1207a1034fea84f3f1f176669fbb83f40e6b9313c766fd930edfe5d9e9df9d21ff4b990e671fc2c77cf)
(pk 9 30 0x34eb8af3d45125a21a93dd624826aa54aa24ae6773d08a868aa2125b9bdc43fe868ebfbf73abde927545cccc6e7f9524cf74f26c1611e9d59f96e2acddcbe4823b3ad045e058913335ba2522e1ab343b8e7de907e675342f4f5be78bb0e4fdfe87456941dfbdd86e2e41ca2493737ed03876f733322e8ae5089e8911330483fb3f0d7f45de90ff762fc5eeee3e279eebb4520e97f147340e41990ec488ff26080fee859ab26961ff320489938aff7352372bac6745f8686753c1eb98763f2650bdd9f2817ec8594b40e99279b992a6bce9a49bf72ac3b26114503e99512fc26608a9e24b3dff65257c895924c230a8ec829e7b976d307266925590e4cee680f9f8bc8d12678fd3c893573a27c2c3f2447c8fec846b29607ea92ff259770bcdf0c17bb89f038ce6e12a1da0efc8fc93e627d992d97c0f9795cf893ee392cee3f23759d71cc4ff73aff644e7cab0b7fd690e59ab59e64f483d0eddbaccf81ea895fe256c7311eb3a1984e34fbb3c6759308bfdf91f568161acfbacf7679b9a58de4b8707c35f74f145430fc49fb9d0670b2163ffd1d)))
(br 169
(pk 4 8 0x67a6cdaa9b76534ae3745)
(br 111
(pk 9 37 0x9e5c7b32e39465da5c3b64ca22f40e9e6509ddc62ff8922b2c5e7ca240bcd0966aaa1eb2d2177ca27750920b4272ee98d15649f1a8ca5db2d3ceed36626ce577211b995ff54da66629b446a81ce51cebc66f2cb817f708ef736a5f2c1536651b901e247735e6a9f3bf2667d4505fab23482f9f37892d34c7518911aacbf297238dd1cf0cc3550edbf25a9292ab2d7a783fcbf79f2aaf70cd9acf4169079b995545bb71e64071aa35369893f94f5c77b9a58efd3f41df2c48a4c4efc891a85ccf43433f1fbdc6e357957e502f8ce973464f5ce98e094487f65070ed8dbb2ee6555cadfb5e42653765da0e657e5fb778258cb233ba4eed791c0b32ccf59d2477e43b6bc967e64943c775585915ed25d8bc0f5ce8c5ce96bc8edfb0c865c5d8922eadbf16bcd40b216371d9fa48e1d55e82c31f60903d0d50d43faaca69b269f74f1cb0b4ba09a397fa0d41e9f1468066977cbf247aac990587ee55991a66dfb77a5cd4a1a79efaf3f07141e3acb1a29187bdc718fca277c134bde6caa9e631a0ec5111b94765c688cbeeea09694b8ec3b146e6aa8913f186a28fc5c93c3ad)
(pk 8 34 0x3f489827afdac87611598fed3499a94aeddbfeaa0b949514c330dc7624546ef3dc6fdeb0763cc76425137360070abf6b8af29ee3976c9fb9566c0ef1e9259a5bf3f750657ba0e438c12bcb26b25df9b8e75e91de6c1271f2b448cef72bdd1214ff5a5716fe5cd269ef07365f2892c239f31863d7fc747b98d94057229846a25702cccd9365f3cc9219a6c6e32bdd93217deade54bc22970eb35a412d1751d92e28957bb7ef2ab768876a655e0aa88669b54f0c3bd9b943b45697b83b2e4b0e572ddab5664cda2a497971dca824cd736e21cf07fe7de21ea286866cb35341243ca2da3bd4c56e37f32d8dfb5799ea9ab99655f8dfae56fc0b6bd2e77569b4dcabe2c4829a84c40fabd493a8a81f6e72f8b9437713ecc4912c30ff2c6a094557da6d9b4ce641198d)))))
(pk 8 30 0x481cb73d93293e0b992ce0e2871d659b3da7cd438b35e7245a9a4fbd59941713bfc53466dc9959c674b19c7b6eff32b1edca933658e44e04b91fc940e9f8c629b64818cfcb3f0fc27b1595e4128afdbcf25a48ca18fd623e1463c45eb4113bcc35931949279fbaa8cf9a9e5513e2ac919e6eb5abb957f464aab0c9f3f62d9a03596781d20b8eb44f6fc1dd905d5a4b11f522cb8056758493525c9b36fca3cb414f6ecb33ddbf31bbb4a0e7a6eb4c31fb7e758ff5e0593ee3bdda48ccfa34f6bd6a7d23bf5ee776ecc403d22894fb0b5ab738fd9639048d5d4cfb7f30d3d6461a31b0ecddec9872e66868519e2365b7fd6e74151b76ea4f89332a1a1))
(br 96
(pk 0 0 0x0)
(br 166
(br 183
(pk 0 0 0x0)
(br 120
(pk 0 0 0x0)
(br 113
(pk 0 0 0x0)
(br 104
(pk 0 0 0x0)
(br 112
(br 81
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 123
(pk 0 0 0x0)
(br 135
(br 155
(pk 7 27 0xff2a323933b9e6d3b0500df2126b8b760f9247914e5a9677cbacc9f7e84933ffc6eb90aabe111c99c152f1462d35c5fa3caccf9aac2b51673640f15ecaa61d3dd3bdd4aa0647c79de4733fa45f98b8e7d597f)
(pk 9 28 0x223ffe73da42ab2621c4c32d48fb67d0ed2e6759054ecb35469a24ec8e34f422d2277df7f61bd98c368f2aa5d649cc677ca3d6e488d0887164e6cfd33e1bb6126a84efa350d65d87ca0d610e891449eb6ddee52d66c22d27e544d238f1d14891df9f1fb0d54db81c159244d241fe5020ffe4967b0fe207a3b56108b976c0c785f7b5a9fd1b28f4d554ad257ee47bc8d2531e89051340662aa05a36a56719c8de452a8c9c7ff2379e5a9546b226e4b26e5d9403088928a1db945a9ccd44b0960b494086e0ac9556459ecb2bc1a02dab3cfe04c503b0cdb672fc504fa0135cd16e64ded337798a57a5c5ae567b34fb33d1db953c9bacf0189c7472338ce51bdbfd72ca11e530a8ce790c7bec62fd85866e31a538f9a2d133cf0b567592274b8954764cce4b025a91c3b4dbbce4cf1d30cfe2763c3adb4d9ead4fecd3c2783b3d844daea3cf2b34f6a98e2905ba62890fa3957bcfe26e632c0ecd01808f205988ce8e7be224d5de1dbabbf8f1b9aac2c9b5993c6ac881f471e5edf469aa2d124899b9725c632d7b4ba7))
(pk 0 0 0x0)))))
(pk 0 0 0x0))))))
(br 156
(br 214
(pk 0 0 0x0)
(br 120
(pk 0 0 0x0)
(br 113
(pk 0 0 0x0)
(br 169
(pk 0 0 0x0)
(br 112
(br 81
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 123
(pk 0 0 0x0)
(br 158
(pk 0 0 0x0)
(br 135
(br 155
(pk 7 25 0x26d8f59b449b517fae2627ca088fd43eef18f271414db94ef1f0fd89de31c7d98eb9bb354473bfa78e3113a7c329ad917a895cc9bd9998a6af9b9976e534eda0845de3bfd48eebcd1d7b6f927c1fd38a17da9a2621f66accdcdf45706c2a7fc2691d)
(pk 9 28 0x1f845d63358c1ed3b67a7d133b2a50797f16adcde6adb43f4f8cfca06e4546cae79901ea384678a1ea2b3c1d5995f9739766391e67bccf591ff3a03cce6f35652b2ccb9dec6d9fd52dccab30b2c9661f55cb1383fcacf44a94f90c4fc3f69590e2349927092a289ef93384cf5bbbf14350d51e160feaf782a3a2648fb61fcd836294988f73b4e3100f5f32b9ccd37e7c1e07e78368f2c947f38e223d55ec23e908abee53173733bee7db2fc4e53f3ac483b8481e94f887ed2f91478e72b2fbc3cace689cc737f9ff397fd88d990b7f28e67c4e52498ed114d97cdba55508b0b341b6a07856579b61a5113baa2584099469cc9451c31238a635d263f796a9f2cf5837e3471383c5e5937c16d9479a11e6744759caf3beca1bccbdffc9a5ca6a7f811bd762a81315ba94b7ff2fc6d4b384aaf40332e9e799112415ef63f2c0231d1e7d654797e201526155c99f4495c0c5256523c036e33f8dc7592f139b6ef626757040306d9ba8bd9c23e7dde95fa631f7d6fa710091c0296b76999dd567966c471ba07b7ff81b9e3ec782e71f2519627be1fe25367aaafb0df7251b206e69e9651e1677c353e5a9a889eb7282f046707e986fe91577b4f))
(pk 0 0 0x0))))))
(pk 0 0 0x0))))))
(br 112
(br 191
(pk 0 0 0x0)
(br 81
(pk 0 0 0x0)
(br 89
(pk 0 0 0x0)
(br 183
(pk 0 0 0x0)
(br 113
(pk 0 0 0x0)
(br 135
(br 116
(br 196
(pk 8 23 0x1fe1aaa6363c3442fff93b529f5fc87c996a3e000e11470e23387a922328d3c6a3be87c786e6d576ed7252644bbe1732cffa663e6d4a6effc0ce76526894da9437d31f21dffce03ea8d4ce479320321f3ed336daed91243da82a367a2d3ea5d991d859f65f08a65ca274eccf33c3bac1577dfc239b31e1721f76d2524cd58764fb3d12afa6f4c0d7f6d173a79c05cffba1b8fff9fe3ca76c6631987c6dd3258d76ec9d4296243b11b01dcbaa71750f97e3fbac5389dfafa1cc07ff4d81b4df3980e2fdb4dd3685c438fa248f65)
(br 178
(pk 7 21 0x6f38dda24f80e298c6b34fe73f2cc9fece739ce372cc6331fd158fa50761f4f2288987ac8a1ba44fc1068449fd303bd37594479698e67285358b8d31a7cfa1da093d4a8e43a9db4c78cffe7f19f4d4a892b87c19b29bbcf259bcd2da63b3bb60930399cc786f58c70dd113cb4da0dc331a7caa2da706a389efbdf)
(pk 9 27 0x4127ca4ed81acadb77b0b8e63d519503e196a6e46585b6ce6de4c17381c49697e6d50593168f26a63cf86b96e516ba6470fbab3ee57f83c5a372d55c9564d86676f1874acb03ec64a9ab1ecb8b4e2d4d5a60a377299c9564d4f128cfd38ec203e372b3e11db64cf0be2d4737e4e3d398eefaf915fe7961b48675ce836d423ea8b73c636553c4a0dcb1127f657d996aaa72ecc708a3f7c2711e31f4a52e381c3b3f8f295f1a678706bbefa7950ce90e24a638d4f2a7913ff90fd537bf8acea0719e29553cbb09e6e00f6ceb41c7cf6a0dfced3a74133b267f7fad4aa9e8e377572c1a93cafd5db3791c6867db22efe281d465d8dc763499e033fdbd91091afcc8cf9308ed8c92ad47967c4a6dd381eff279b73234d1a9136f220b8ccd2111d9a51c7f82b38c7472be335ad51bbdb1e512e59bb7df7c8acb2279cce6dd50ec52dac3e108fbb0d7dcd2242fceadd0f8cd9e23d94cecd0f3bb4af337fc5a36c871a24bbcbbcb2592a4f88f9f2e639d473732fc6ad0ea571d15ec00e5cc9144afe24f4af67a088d9a6a0466471cca399b4224761a0b2f6c5a6445a3336da3c730dfcfbef89e4daa81a2b2c4eff39e1cff328b52bda38c1bbb2cd0e8e37bbe43f3a24f36b0b)))
(br 126
(br 88
(pk 8 23 0x2553229f6c5de69b7d68354a74b1681ddb2ed9f3fbbe4ca7a9e5ccfa5c9272a5de9cac7a258e1ae136c0572249b52e3931438b70c63b6f9d006aa95ce24bf38c556d93d321e5d92cfce744f669134e2330e1eaa644e45d675058c6a8e6d99c726da38d4bb9d80297ab645d8d44ad38bb4ce6932ef9f8efa78af10fb66745dbbf9118b1f8c3ffc87e464b516c86a974704735b33b0395db7f09344a0e5391e598a9eb947feb2253e44c55be0f9df878f63aba4270199d0e2f1aa764bc0e4b9f87f642f1d07fdf45c6696e60ff6fca933f9047864f53a5d1c15c3c743baddf28f2327ceab78a5c6640f8ae100bb7395c85e5a5ce884f66e7144937f02dd624c2bab0d99c89075fd00e6751ffe0bc928a991a06c0d8fe318e95a58d551)
(pk 8 21 0x3e77f0dca72c13e868bb67c35332e2318ffadf1fc7f1f0d8725e296e41e94271dd5bf8f02a5ec86233ec69e256fa362375a7c05dadac12389c4683701c1505f09364a7f5be673d5c82f7fff368351a83147fb30271627ab2348eaa7cacdc75c88d4e9f0a3ff556ac9512b2c9c03ce820329588c41602c076e30ffcfdba011fdaa5c8e73f7362b70ea926d4edd5ba2f1a02d6fa2dca2b2cb98ceb9d64e074b8bd547efd2071d20702019d9b43cff671883c2f32c4781db8c6cc4e59dd00f9c4667c7813f7c7c1fff2765e6f0f1b518ba93c47a161acface1d658467026d7fdb15))
(br 161
(pk 8 26 0x17900c5e6a7f9386a0b51aa9791d21f183afee705da637b38b54388cb5c3db1cbf22674d8764b2e72d36cab0e991a9faead7142d126aeb5a81f9a4f7e4dda53fb9c63b0edc0fd30890b455d5844d3b3325a99cab0e559908ed85b9cd56e6a27fb4cfeeaf95189e99334e5467f81339331213d1e61cedca45d9f73a1e5c09355735e51b738ee7954e73f08ad72c0dd87024e231be4ec6b4c7c551f43a8f1699d66fe43ab96b5f5c86a01bfdb9721721c139fc34d546c31f05fa8894b0be059e3eafbacfffe4ecfeafc490e23e737)
(br 111
(br 186
(pk 8 24 0x379fe8917a598b763fd191d3b21c08749db234e4cd9a0322eb240e5e23cfdbbb1aace92eefb251384fd4fe1e4ba59ba8b6a06e579156b46599912e7f6b7663dab7e78efd1a92b22fd6ed66025ab76a3ff18bfdbc6fdd1bd8f3b9ee81699b72a9bc3b4e20f792f324f0fea87e0631ff26407df2ddfe0215e5bb8fba1e2a07ffec88aa8d6ad3454c9bc43da8df339aa7449972c01da8fc1e2f51a655ca3149a5994a4a836e00e0759a25fe628e6474b8d5075191e4172812d6ce88354ab339113c5e972dc0dc73100f4c97a30fdcbdf2dd5c874bcc92be087cd96a72c38350220380cfea36693bb54cccadd9fa28051cb52f266160673b6ac9dae655a7132fda6f792513a398bd4602e51fa92acea79bb4ec9f9113b992bd937)
(pk 9 26 0x54c457276983b6e198299f4611bf9662377b94c37f371fcef7c877fc29a4659377f8d58d9699278717ea88374e6041b693119f55fcae33a990e20b4dff4516342d930eb3dca6a6791e5c439c7d299e63c57bc470570e01caa417cb2611238752efd59659173edee6329899ef905058aa040fb7690e9974bc731efa009ba7e1ccf93e258e1c6a23d932ed1229bf29932954ca29bf49f31e52a819e56cc357f239fbdf33f461a919553ccbb223b2ed403a2525668dc2ab523836b2a3013fe99cad2577d9b2649e0780807339e14998b774c389f018cc99c886f990a318596b6f9149cf3d94cf892a9a5a251efa2d990e329f56ba5874661b4bf7bcc7f53b999e6f949a2adf44ff86b9609263a658cb9bf21c54515a6efaa90ffae53f45e3b2df55b2011aaca1c7e8e5551ac8765a9fb2955fbde2393c9f65e93709e04aab551f7ccf8e2fd3be63f9778e40e72e13d881e72639f73227d54f9313ec380b3fc2a051c998a31812f039a1e096fe9cd8d))
(pk 8 23 0xef4b81299f729e3f3758f33b9e64403ff9fc536ab226e644969df8b9dfb222e277d65efc9367e3fe3c1e4fe933d6eb533fae192e78bcc8dd65ce99ec683546b4e23bf52ed152991d2b5626965b1a9f3e266369b82b76c8808b472e742ffd19616b20a6a5aaa338c5ec375ff2665c7daab4c72a30ed152ecd69338b40b050147169fdd238ccead4985b0399d14964d91e0a625a8b572065c87919ff05a8edbc889f41639d4fe5e64497cfd300db8c73637394f30c1e7f9d8d)))))
(pk 0 0 0x0)))))))
(br 86
(pk 0 0 0x0)
(br 182
(pk 0 0 0x0)
(br 192
(pk 0 0 0x0)
(br 134
(br 126
(pk 9 32 0x28da21e27627dd671698594aa19ea6c377e998627dbf971685ace075c69e8bec69ebffb9c3f30cbb78276976585b6aac98667d879be325c89cc331da50a6dbf5a850d2849f5ae1b0b7e4916e426f5ab470ddea982c6399a05b9f48d2c8f986b569b1119aa1fcc9bdb629b0b26eb1367e0cc04f6308169592891c6ac7c0b439d6f36117eb7c0b6eb0d3e6f0b54c2b3249912897674dbf11da469542e29e68674fb7e1496e72ab560b8e5735a4f4535b91c952e62451b02db6d30df3237f4026661f9edce6fcdd737fde33be804cced719a627d6e30f1ee98eea8364465d9677e61d988fb6a5376766f548c7649dcec39e0843536aa63d7db6ecdb65610fc779fed86b1ccd2fd0b670111e0b8a6e72383cef2dc6b0bcab260daa64f0cc2ce4261879719d8df630ff2fab5ef9329d92fceb26fd554da16b5168fd8cf7af19c05a14da8dfe7daa61aa546c8ee729)
(pk 9 30 0x1a669986ebdf6886ed8a6096bc04ccc02ef98ec304be896de7e2964c18e7fe75475ff6ececcdfd673be655abf486f70ca55dbefbf495376099b932edee6f618799bce2a937df71dbf690d5abf52f9a3f36dbc66e1ad5a5c75cbac0ff77ea5837a99b32290a37b0cbd1b34ce74178b6df4ecfbc6aa3f4659a35d572627f139e89d8d3d09cfd72625db7e15ce0a67b8fbdc704e62db69c391835a72e1784809651697623a9855efa5c5e27ff5eeb90ae39fda64cf08f9ba553cc156e29f7cb7a3cef89c17abdc638f8863794e12891d645e0b8dcf0cc53c84b27985079cf80e4e233fb5c52d2df866924c5f868170ba8b431d9ec82ed7e693c292ce30cc630a37c52420171b382e4e05738ccc6f7ac050f1a613eba93e292129add999b264f11e66f3cd89fde465fea98c05d85d4d593a675a8559056ea844893e0b5e23d2cf333ba815bad79fdd5fed70d5268c967d89413aa64fa1616bc24098d83de76fc3505d4120b85a70316e86e3069d74a1e63b56fd6f88c282ed7e69f410f0ecba8c34a9e23c122d14a36fb7b))
(pk 0 0 0x0))))))))))))))
(br 166
(br 118
(br 132
(pk 0 0 0x0)
(br 115
(pk 0 0 0x0)
(br 137
(br 155
(br 111
(pk 8 26 0x2a8c67681dddcaf5497515ee237c14aa525c6560d8f4ae3bae6b8b9749d47bee15e57c1bcbe3b85bd5fb41ccaa2b1ea073bbdc38839973e38c5573e13774254bf166d53488495c725b2f954fdb67772bcab5c5f8a6af823dea8f78059eb3ae551b222d6b92c14395171ce7268de5c3b992c4a77e9aa5b67c5f91d0b1965626b8ea9b1924cd3132aa96d9e3e91ccaf2afca56cf42c5f96de8e42d81c7a8b81bc224aa6c74e55092472d5c405663967b5c6e11fba55b7d161f99f6941aaf7524d9423d2d2b9b)
(pk 9 25 0x35d543386d664b44a7e6505524125252f149867cd2dd982825ba2f04566ca3ee7d1617f1ce7a3c572d622b82ba74598b8a4dc3f14aa53b41ccecf258dc04120d989bbcf89171c2b45d7ce38fcebcf6b92c1e5dd55ee11cd057478aec4e5c667988a5e954eb57611e42ddd52525a8f311bd903fcd38b8bd0b51ecf0feaa5659a8f1bb7591b2c5c53898f27aeb04f3ccf2f2ce10b6be66b38dce710e57d9d9b2abad165e74aa6c78f1d66e28a0f5f0ea37debab7b84592abb48c7f5dc9a4b9111320d2822eb2f0ae22bc99d756b963c9a0890544bf16dbb5252b73a4b050444d716e8bf20ebe83c702aa9482af7cbb4bad445711e51eed2fd2da8f169f5ba0a17e9f53b17da135a708c423e6ebbac7dafa0a16817cce9d96c9662e17a0bdd796175846a9af643c9f94a839df52f71349641e76b26929612bf6631a3c12eb5715c0df59bbd0f575fdd5d587a8396b23de41e8f1acbcfb4ebb92be1d1699deea48bc22b35cac2fa59ae31aa825c9f99a9646df6824ee2977b955652e5b5c506952b132a94cdf5))
(br 165
(pk 6 19 0x2f32b4399434bc95e25d2ce2cf84785258aeee69a7169fb4835f1ea1d7311d0e1ae515906dc31d2a2dd)
(br 111
(pk 9 29 0xb7c9a6715e4eb2b27e096d6635eae3047095437e379752ec3b82110ad0391dc7254341cdde2fe570e18b95f1bb93b20cac8e1c453dd374c5ca4909aab8621dec502597e9c07b4b0772b34d5892415751f5597cdb0fd03b2af2299ae337454a747753e9763dd73952a6b1ec508bbf9f4b92b256fa5b1346e058909a5332706135942a8b5aecfb117ef412895c8564b1d147b157209bbd708c44d1886c6fae27744b7454958d4516b3417261995475ceac89295b6c9e110d67bbe16adb5c72970b70d38a52b8b483856444d1259e04adb119708548f29ccae73bae51257e50f4f7abd46e52538f57d6a89a09448a4eee545c3188c5790db745277c659157bd8ae24b3b826ebaaae277cf0fc5675959070c2d0b5d477e54496c3a97aa4b879bd255015ca83d52abd14e947316d1ceb928afdbf8c7531d24d34f382931d2ef65f5734924d20e6ef61b1a0a1c44d31477d1e17ec7ba24b38847b990f2e22dbabce95b9a4c3ba835e61dde3774ab9a492970891e695e50e2fc4d454108b8eef1391761313d7751)
(pk 8 23 0x958248fee2871bb6cc7b0af2cd8e64f0fff214ec8bcfcb347ec793f932f2dd64db624b2551e5c5c2a4f91cdd6ae09e3ddc2d1da29931dcfd1e0a16203924d4cdbab0ec8745d0b14c7ee52eadeae4a2216e5875c49f2f30452365169457150489243607216828e10f16372bb95657127c3b821b8f1447e8ac34ad4e61aa29e773e72bac825fae551f8f75d9bee2a449aead3b1b80907ce8b1e495eca7f1f9b7847fc95cac799c440e75dceeb3aff58f2393e0a16875b))))
(br 165
(pk 0 0 0x0)
(br 135
(br 162
(pk 9 29 0xba14ea83cf39d370b708ef3f85f30142b8ad297679b9b6dde626ebf8f9d40a3e4ec78bba6197ce6c692887d844e71cce858e605d8a5aef0b78e5b59114b47cd47fd211cb67644b039eb6c83cda3985a72f1cf963cef9b26d5da6c2e778bb6e5f2620e6cae7a0bb4b754b6633ce3bd470295c6e9b7f1203c15911d86da036479ab46d1987ff44a4da95baffcf73af3232657f0a90e6e21f3cfeba1b8b564ca8cf53c5ee43172d3ff3d1b2cf511e088fce82e5c9bbd0ceb3e0e1bae44e650a0ede57bcd423c5a247268e6f626cba1d2d5cb4c2d5773972270a4af7b10e5a0a8e6dbc216d9d41906b6fc8f6f52c8a02e788dbf368559179a772e8305c97c27b3f8bd199366225e4d72d341b72a2e8141c3c73c1f9d8478a6e32a66722e66c2d3c8742345da67f2085cc60bb134f0eb86a4184e13b10d5fc9e8593f038e61c7f30c7cf7de048baff6ef320e43810a87983195ed1cdce8d8df1e63cd30e1704fcacbece23fbbae4dac30a88c496ff09bf5c5864fb08758cb6f44ab6c9ecd71daefc8763d85c0bc7382106c8acc76739a9749ed727e072dbbde7360fe9d5)
(br 122
(pk 8 27 0x310b62dfe7e9d916ae7fe4a0c87c20b9fe1cdc2ad17288d8cca8dabe0e245fbc270a7e1b8b3377f577394b6e21dff0b244ba66a946dcadf8b4156e3e7bc2b412b9b7a88be907c27ff2bc1dc4ef5b8fe6ef43107e0caefe0b0278b3709227089fc1706a7e0b9b99f06151f0dc2ba973916ae1f85483c8db8d28bc119efe377a6d8f4dc0bc2c9e395f08b6bb33c29d9873ffe627a63ef1ee90ecdb831a60f24cfdd0b574c982341a9bb5cafdba95de43bd3ddb677826b8eda446699741b24bb144bada070f8a38446e7d3)
(br 155
(pk 7 22 0x394ea673290f6a7b644e5c91e414eac465e741c7c4eb7d3b04b1e75a918f874f9deca4df2954eef7312d976867b22f221fa039b8c7f513b2479125ca1587c2e3bb4f1cb884f3b668e5368be1dbdc9f73ae39cb92970dcbb43298b60ad74bc50ca531fe9c161)
(br 167
(pk 9 23 0xa704fddc62347f652b98f3cacc29eeb08c6077b83b40e3c87e8fde301ddd8515bb9c4698d126457a6d09bef3f418f2827f3d5c56aaac3d202bf9a7363d615726c549b1f418c78ab11fcf41562e62fd5961944f92703c8d63bab63d39d05887e944de7c3da1c1cbe3fbbc659b6e89d06c969b09e8baf63d571ee5f1ed2d7c2cc3492ca7120f4bb8bb1fdec956a2716b5f194aa4934954927e2739e86550db53ccde6c378bf9f325886aef5718a0cf255c2598c46ae28a352dad5e8ca627bee0568314c1cc7ecd4aca2b8e7cc5defd5550d8642fbdd14bf1713d3e4aa490f8367f1e73ea3c5fb0a2e5fff09cfda5c51b64a169744eff9b39ccea92138ac5d623fd29ff8f3f14ac5713c89bd2827c515e8f5ec31169ecd9fef67f450d258f35f01b37c20fe6e7e1fdd2be627cb9dbb1fa24d249c5b0a6c792588f19d0ad15feae2e23e9b05b648ef632852071cbe47b8a32b395fa51954a0aef72a29ee095f3c8af8f34b18387)
(br 117
(pk 5 15 0x837f59a8cc2af8d2eb6c5bef52967498628ca4e14e6cc48b7ac9)
(br 112
(pk 8 26 0xfe122899f280b272d5fb3b5c9fc2a5aad90ecbe8e05cb7a98744cf3c85a293377b2254ec5a4b7382eb70f9ee94140b8a3f3d95ce0a4b137fa5a11e0fda8fc5ae7023d9e7fc63cfd361b8c4cb365bb571cf4eafe1a6d4533cb41f518b5725baba5957220b743271518f3f298eac79b85c839fbb679050f20b93f48999911bb2a8dedcf0401877b04dfaa9462e7cff8df1bb6a2a0d1bfe4b5c2679e514858ec7cb3eab94fce899eaa1bced6c1e43f9e1afca2f7b222da786e02391e4b4dd8533dfeb74b1fcb73ca2e93fc1aa399d954638b856153ba57b94b6f786c9)
(pk 8 27 0x870cc9cf5de3c9071e72d10f3a5b6a37f916fe6945b262d1a89d5c15ce5e4c93073778161beffd2d11f16e79077043e3411cb7deb70f8dfce2d12a8d613abd8fef5ca2e2f49c117d8af2126aa6d5b9ed39e3d71ce22d06c6f85fbfa0e573d0f86c390e021fd211cee9d9d71e7e039dab2b6cfd547ce1ac8769db958f04ce925c0755ea15fd21d543eae33ad72a42a33ab61f94dc70278b4ed17c3fc071fc7dbf22d17f1e0b0e1571c7ab611dfca66a2d8f61c5a8145caed2e571c5361a78f47b0f9105f9a8a64f092855c70cd465b19d59693d7b0eb0e7b41caeb914de78f3cc36af85c1f8a6feea1fcdb682df3bd5a46676aaad71b04dc150f619c17bad56d463dd73ed6940ec261ff59c5)))))))
(pk 0 0 0x0))))))
(br 121
(br 132
(br 155
(br 119
(pk 8 28 0x2626c67c547854222d33bece3f5056150b4329138e4d2138fe6093adbe6e25fbd84f5eee541689449ed742d2b0e6051f287fe5715f4d1dfc76172a165e31be574099b9fd0b356d34ba42577b09c4ed99adf4e6af971723943c61f2b9430d94466622ea5226e098e93bff04f4d21026b7cdcbc1ba949e268295b5dee5c5c67667e62073c5399ea76d35e6c2af826f721c609a6eae1b8e82c9d8cf8dec7711e4ededfdac770123bbc4793d0b69a08ab90bd58751cc5dfd144bc145b4a9fb0e1796dfa037998ba949e420ad743d0c6b8cf5f26fb8b74f53)
(br 161
(pk 8 19 0x21cf1eebe04afe23dced2e6660bcf428380dfc44e093abd84c678affc7baf9df293751680c267f570d4279d81171512df0af0733f95c7c130a6ecf427b46c6f856035295dba8a0ad17fc150b0fb4e73085dd14cf57c853999fdea63bb5c844e7a9755d347c9540d84947ba28a125c2b4a5e2d024371f0adae3f57c0c45dec2fd3419ff84e1f71d14f55f69a132287cddfe0435a8b745a5dbf59a7c9f14ad2eaffb)
(pk 9 34 0x5db5c1b77311e09678f93bd598f7af24e7c708f2d18d7cf886e3a7ca3651b39f82a272f3aae8d6f6ff18dec3f2ef52a93b74672f0bc0c676aceba68089f9e1d3bde62d0afe1efa86a5b6ea0e0377d5f9db4d05130dcff2dfd8c6a60ee7f437ba5d544f87679ec9f1e254ff6756b41630ad0882baa98f1d34503f033f87428fecfea75137f86ffb2a61b3f714376794ca9b3c53275fb4540e2f0ac2c2f0ea786ecf5d3d8c6a22ac0e7884d1cd52370e2ea5c574a986c370a35ff9a69f6878aceae1ac6f8ce426e0d8c59e33a1fd8d7ca0b06ed6a1c1c6b0e633b737f9437edfc55cf8734d55ef0e842570ac33fd99f4a9d87443011b98b8c4af5f233ca358733f9b9a1c7ed5fbcc63e1f853f66e2eeafe24e4edc71bbd90b138f6ae3df501052d8746b2f132e85e1abd5ced39a950ed35ee6e6032e2e7ab513f56c8437e390b3f2731aaa9449c33845ac859e1f2ec6e219926e39a44baa185ffa2ebd89e89794b7fb13ae3aa87dfe15b4d0889255ef50ca1a1d7b88ce0ac2f33da6b8ea22262e17c2c430bef233ab85cd1dc75c5eac361d35276c6f63df2a09ae9e17f79de490ef7da8ad85e3316c2a1e2bd)))
(br 153
(br 119
(pk 7 28 0x138721fa975e60d907894c75f21cbc2b002eea3ea9cd5f2ebe5c75c9ac094b6512eaf24f857bf64a1260379b1bec7cb47bc276c26e2f0addc5413dd528f62fd3457f45a6b7f530dd126b7faa63ccbf4d620f7497a0d9571ba8bd2ef3420df45531d20e027f8997477dd139532f2a74aea8919d0bbe147cb8e3e56ca306d0a94ba09e9aa76d)
(pk 9 32 0x19deaa8f67f98dbf6b93af5df5291d0e1a949ad8f6fdace1d28d4d21cfb679dcd752f34ba11e93c099ec643698c66a33debffacf90aa950ef3099fdba116ec9d0eaa80a5cbdde6313c15e82766b150e24a95ea5c9d77b74fed379aa979533db5bfc2f7fe1d347ac2dfb4d120641c7fad844c5c9f553e4a2ef0e2fcb0e31090cd6971f6c2ee15371afa868f50eabeb90501e17e5547e7b339e85eeeef5e48e5b301d758da698492876d17443b6824a7946b621a9de847b7316d3a1d42750227bb80cc271cf50bad14d6159b8ba22dd77938ba42b62dc508b7e7f35b0b74ee1a19b38862db16ed93548bc3a158296f9b9865d3b6b917be210924f1ab0b7e0af43306d5f4ecd611a5019fe04429bea5a519669eff348bf502f8910e2fc869ff845dea01a5d12424777d15af4e17b69bf1ab1bf5846ef445413586b8484bcc2da4bc485f36dd20e325ccf427eef937ae4b8185ec3a68fb4167bd90c4171d08fc1b3fa6dd56f80c4369ab7fb))
(br 190
(pk 0 0 0x0)
(br 161
(br 123
(pk 8 25 0x2fdbae3824f59d12d14122e0361ace7bbaf1a119fa834fb5292e1a7b46ea5e4b93aff2cf4d52abe7a135c8102697d18f8fb51b692b46ca2c992acd04c6e677fae44e89aaaf9ffc7348891528fdf977dae331aeaa6eff06c3547b18873c26d3437892bbd8ff6b3d9bb881d557dd68936a6c85725154b94dfe373a4a952bb413279afc8ef2b3d4577daf4e3965da680302eb28965b4eb12b446d824a978fcf61172725f973c7d9fe048f00de8fb16e300b561ab8eeaeb17e178d7ffb8a6815a94f8812f4647e7b46cd5a7403011b8362d289ea2572c6cf255cea6c66595c47e9580a2f7ccf2ba6c07ae43)
(pk 9 30 0x112f451889fa744e89a08d7fd5f7abc63d45433621df8f43e2d417707c5467e30fb755c0ba60f818c68737ffe89049ffbac9a89786e6451fff0acceeb2b83bbdc56f41b358b5df04a1370eef4374dff9fee421371ba82d1ff9b31708bd58bf7c80a35d5c6cda70dd9fd40df1a10ff75bf5298e0bbe4eba90c4210c2dead645fae44ece10cdcae7d8f2aa2ff53a7619b949d10d57aeaf61b809ed9fae970a22890d0b4442aa95a1d05ec7ba504d43928ce9b3b88614777f10d38df3a86c371301019791d4d438a8d44fe8d978874c3eda166a70cd3a8951e037b9b5ea8c436ed4c0d8822b0a3df55287cae42e38af9b80c49ff6451036e9d4890dc4ffc85665701b386e0b1dc54d151d4c01bb9e874075c0cffd2edd016b85547874067daa8287dfcd142dd5fe5e7fcad4e170062feb2a71b69a56a74389d8dfeefaaa5f4d))
(pk 8 23 0x16d4a0a28a36436987ebcb4d531f5c89b21b4c5e5b35d9caaf6f567eef2ce2ba17bf76610c6990cfd64ce17bb856031277d3ea595b09fd58437d94478a77ca13a7ce51ab3203b8ea9e89ca1390d878c2f1dcff4d34d0f92415fa329efc4954d092a6ab6d355f2689da24fac8fd39accfeef3945eb33fc6c0b2b619cafd86bbaaaa6f47e9f88507a87da6a5cfb503c389703054da080874bb1258c84f6d755a721654e1d05de353bd66df976a8b6fed74ac55ef7735e9c6709a6ef617)))))
(pk 8 38 0x1ba771df6deac26412fd9307f5c1f2affbd03b0995c347bee1dcf147ad3c216509e44f75abfd6c41e7c38ae67a1b72d4b7d445f510ac7e20d9f233f59f172bdcb605b3d087f180c16e35252b9f42ad50e0a46aa361da328592a0d3ba178d2b6b13c37ac7782415b43827fe098ae340b1fb26b889dc7dd19c67fc96684bbcd8310dbfec1f7fd498cff27b773c2a636b0ecc7065bd31063ab92ba24140b09a362d013fd0a2ccec98f4831f6b96cccc3b75845a21344875acb37f43b0dbb36ed00775ddaf50b3e53b728767d2dbad046a85baefa5cfe4f0fd4c4353a862f1b9eda682f84466d))
(br 162
(pk 9 48 0xba9b1b42971d2873239a5d830bf2b0be25751e242f3cfde1356758108d3c9d0f9ef85a08a6e749527a5681cebcf230bfaa6cc3a4031a5184e9bc2da3b96f262d82d0c00ea979dcb6ef3128b488dacd30e2eb485e5cc2ae26c2bbda59e57612749ef17c6519fda02ddeb80a57233d2749ecfa9805c2cba2b192bd6d039e95d1c57558d85beb614b3760a088a6f340e873f69734be70a860b97414c8d8847b0d4c0d8c0ab60182aa642c65db349efb14d0fbc8a00752546d2b23976cd27a926e9144a5e207c29d3d218fb16dd6032e157ed532ed9a4f30eb897a36b85ceb2da38f111e7a81d1b5510ece86917b8e05ef02adf591869d66b3f6a16425d86a6de87a16283ed6da4bb64c8ea63ef1a1c33e5ef5b41792336adb1a1cee666030b2ed9afb401e96b9577422fde10bd86560ef23eb54c05e55fc79264ae579b9946f495122e7593473acfb6ac2385256476b81a8dd226ac48a9a28c0f3c9d08940c2e070281639b8e1a6ac8e2449d299fe964cd1b00b0ad740e473f9ab67a9566b946c47a1d5ea4c2f177b30817a9a2a6c85d4ba5727814a6631a8db3d0388f3df7f4d02f6e7d41c5ae71c8f21d1b9943b41aaf)
(br 112
(br 137
(pk 0 0 0x0)
(br 153
(pk 8 32 0x8211fb67d8067ecd5cc114c13efa28226a31ff3d33e34dd0707d09fe376718f3805791639e3a0dc23bf6d8dbb0d890277cb19ba243a8392ff59a83c116bf27d9fdb6a3636884c92b54af5c8b51b369f424eed0e12641230304c342b0933f9f6a3d2d197e9d62477c9ffc7ea666a13351fd50807cf3757bf6a983feaf6447e6e619957cec6afdb4d214492d9e839898d9cabea8b533db7b79c5f1496cd66501)
(br 165
(pk 6 37 0x1da1ddda7f6b23fe269b54aaf8a4123b6e4cad163c8c23e6896e876a6c724b5b99423e6893d43a122fe1bf6c905c790187cf62d010527a167d2dbbe35)
(br 116
(pk 6 26 0x67214ccb7c0d76fa9d7bec74953b7f14651b16c16896f919d7fd3306d7d72dd37084ee3744855fe99f380b5925babd0134b448681699bfc46c787e6eaf8be7dbf4526b2d8f265)
(br 138
(br 156
(pk 5 17 0x7dfe4799c9ed375ef7e5a50eaa4f75b4481f7eb2fd2ed2b13f34bc521ac3)
(br 177
(pk 5 13 0xfeff57957bd4542d9f34b68dad35dcabe1ceab63fcd9d4a5d6b3)
(br 122
(pk 6 23 0x1ff3eb54a4549591098768a05b750e08e30766b621999f3b2331b21dd4fcb3316ea1c35156f3607eae4d126d11e4b)
(br 98
(pk 6 19 0x1574fac542c12027f2369f9e05b44403b5b452b553f84cdfe9e903e46d34b6e9084e8b8cea35d636c38872667)
(br 82
(pk 4 13 0x8cf536a36a52f6eb3dfa3f25a003b224ccbb)
(br 94
(pk 7 21 0x30b4a0e46421785e27f9c674d232c48bfd634df3ddb45848c0b6b0d08de8f52aabc7543b352a799e7a6c6dca75c23767b691969adccabe24abc972ffd02bf3050d088470b0e2f85fad25b3dc69b)
(br 100
(pk 4 8 0x1e69542dd13bbc26092375373)
(pk 9 36 0xffbaa52bae4c41dc4bbdd613457fa36ea55f4642098be5527515fe8dbae4c520fb5812528fbd07704c5f1f75b4a36dd3f2af19957c39128cfb913073f7e6225fdd41b79a1dfa8aa32f3352c87972da1645f1095c3e9b14baa24d26e87668fcb6d666bb80de9b1cc2568e1603bf3d3719470755e95b683762dd1ada6cd553d368f83ed3a69baa69a68bfdc5df9534ee548d86fd4a3622f34d0da160be8f3d36cdf31d68719a69a6a5da5d6e5a37bae6775c5648b93d544f876b3d34d1125d17cbb555be7af2af78222e8dcd92e17d53c46b69b45711784c8b8f134dc641aaeb4d893276f32af5cd28ce5ab84a3534b64bb6e171919a3eb9048458c2a3f4ed1bb3a310249998b747c84a489844a6b72afb107cc8b8450b5ca76c2577ed36cd678dc1fd309824567988b17d192365fa6f2a5db72a114b837de7a6466284cfe2b93c9d6749986e8ce79f617c2c2f9b3cf72ad766232859789dba4cc22c231ea132bb3d9a9b4b349de3b7ed36cd6355198ff14f98255f3d6895c2f114bf4d57dfe9d8f9a6a13fc6651898453647946d307231e64219ae40b2bc5f67b224b06eeb4cffc6756dc1d495551b322cf7e976c27a5e79b4c4d9a9b10f3713bb))))))))
(br 81
(pk 0 0 0x0)
(br 123
(pk 0 0 0x0)
(br 100
(pk 0 0 0x0)
(br 82
(pk 0 0 0x0)
(br 98
(pk 0 0 0x0)
(br 124
(br 135
(br 109
(pk 8 32 0x3d07d3367b15988f391240b689b5a5158db68ca8d7295edd92cfb77adc3426c9105896572b363c8da218f37c8c5a059eb6da2c66d0ff79df1434119bd7c8dd1e11849e784b0d314cc4c4113bbb24fa23dd84cc4d3987d8f77cda23ea168568d84d192378fb720b1abe6d456486856d2a3ddf5c84988c13baedabed2126150cc466d43ae4dc5a8d9f68c0c37fd2104d0e822304cb2c4dc96b95b90bf79cb334e38906bde0fa32f2a2d52502e1d72c90dfa92c7b1241b71734f7e82a4efe6309e25ce4bff)
(pk 9 31 0xfe3e827a8dacae4fb27a8cea02299816c45addbf898b945ded30318b39735c8a4b17f19dcffe0e8a3873d61b16e55191aadd9146c5a475c9f69e2a64b9c6a24098eadda44e62db63d4a0fffb2565122259ecc8703067ff1a77317f0dbff410aa289c84ee3e63911fe9991e57e92310b7a8a6c94491c069e21eddf600dd4261ab51be5352bd6fa8fdb46496c94b87642ffa3133e7cf1b62ac975fd21cd367b10f93cb3d48cd316aa50fb100f1ea49adf3d64a5982d72c24e6436e7513c569abf9e0422beb9f0700d9c63c0c66893921c275a89f6ac8aab95df0e0e61cd5df59c79bb1243dbfd44930f4b44878aaf9b4876ebbf1ae413757a6db774c0cdbac34ecc4730f6e43bbd048c63e1dca2fddeb96d9e9b515a44624b458ff487c221d912777b45a415dd6998c6a2d7f08bc3b0d1422efa30364633a11a748711fe8bcbf76d890f66891f0ee999ba72ddb9262712d6aa0addd49536edf597283e0325403ab0e751d9eb4903f7d723445c223e4688d93f50cf8d89c695ee7ff37))
(pk 0 0 0x0))
(pk 0 0 0x0))))))))))))
(br 98
(pk 8 28 0x8b04020685a6c9e5258b2105750fb7e460ff1dda3dd6ae75da4b27a163b5a631ae500ea37facddb1b244754e611c5b4bf6ed020a34dda3e3cb585176b1e1827c561b4bb476b17faa8f2ead3ef085d5bf0492c3eed64aaa071e4431a07d39a2c96d66d3bbbc4f0b7bc3b42d192771806d3d634f231289ffb1938d9c8c15da3b73c76e186b330d336f24d382464264f58556b6dbbc5a6723036fcc63eed0d1db860af431bb406db2e69b645fb551e5af2619235b331ac9136d3ab3dd3cfa6d9bf514dbbe09efc93236963da21aed1db163c87c8593873d8d5536150ddf)
(br 126
(pk 0 0 0x0)
(br 103
(br 137
(pk 0 0 0x0)
(br 120
(pk 2 1 0x2a617)
(br 71
(pk 7 33 0x3a117693a39738ed1d54a1cda85b247ef3c6ef2ea6c7f93d794d99dda8723b8eeb77974128964de8a36a45ffd8920f53cc3364f86bbddae3bf28704a27480ebb47dc775bbd0ed1757ed363973bfaa6041ddb16a9cd04bfdbb69a2d01c5f631cb9d9e671b9482e5b4501311ab0ddf25f)
(pk 9 39 0x1da239781767018fda52f95d85a6da3b452fc84d7215d605ced7f1cb9d149e6207f1d1f20c3aa6575c8bcceed75a29883ea125a5c3b0760b26e3b743e37302cfcc2fec781a07367a3eb116c3ae6af7eda683d76aafc2eb3390b4d4554cdba63a854a8bb5076d0f8eb3d0edd8b45e397399c068ad34a62f8c357957c3856ef048a47da6a9317da4f58f17b74c536eb134ae2d00d57bb496a9338ed828d9dd72fdaa60b8092fff807eafc255e512afdb4d97512c7957d917e95bbcc36a4718fabd39b9c5a0a6717e2ffd45310fc6fbd1e757957b24c7ec27aef7d68c38abcddfc0d4d9fd8fabdb5725769b17dd655fa6771496d5325f05dfb3501a874af4d0ecb6ed1bb95a635c4f1dbaffedd8ed4b1db662fa56777ed0eb9210142c6a3f7996f0a2497d14529bc60fec3578551b3397484fa0ee2957e917b4d8be55ef5d6572af392afb92af6d016982ecf8a4ee5b6354c97d37861d436af45c31ca6c85d6fd82e4be293bb1aa6c3df))))
(br 135
(br 155
(pk 8 28 0x14319d89ca3226eaaef590d4e55283bf4f65d82d24b9b73816159917f0fcfe3a199f1d3e1bf426ea90d40c3e1af1d64ce39739ee1c1ac127da24b64b5cfb503a1e28720bb369df398b7e1f13b767da8dc7753b43a0ea6ced51c599d0b4abe7f7d1bb3fc791dc73e49ec8a0766906562fca3caef599366a971363fa1bb8f31cf286a537788b4411df87efe26c3f05a224b9cc71e1fa7ceffd395fed127dbf08bf6e24db94727dae22693fa45d0fabe4b27836a326cddfa0973bfc143a6777c5ef87b3b453678fc9d1c89d37319b3f814366736bf566dfb4993e26e98397ea8dce8406ff339fc7b9a9be1)
(br 169
(pk 9 35 0x39de876c7b25134baa56e9da670d0f6e3049d8f678362d23bcc827e1d876c16d596fc27fd695989bcf937660dff8f62b8e63c5d27131040c1b799779c35ba2fcdd84ff7525816d38697143ea3f5f21db08b57130e3130564a25ff9b627cdc369ccb89be0982c2b1ef9c378a63c3287c707e1fc6cdc15e0a5cd790ac0b258f5ee6ceac43170d8d4272b0ad5a4ba7da8c064763cef1c42b6ed14675669b0d057861ee6c8b98b9f6d2dd0ac0b212786a2e3319d71e628c92d07450d69fd10d4a5c7c219b6964a67619f152884271337eb94eeb25d37156916b74477ef526f01d070ac0b09c56a4b3d06c9eef3db4e1a5c674f2a6a7e3a9e97553054add691699d8739b0896b523a6d867a6729101a86c7b4867c707c6f14671ab3391ce8af614539575fe1340e5dbf23da3b3415166761a13333b406d2fa1ec9ccf43b3337ab0d3182dd056fd65a45a924c5f84f598b4fdba1b8cdcc7bb463522eb3b09f5fc10e6939040c66bf4fe2dfe1f86dee8a0fc7d935517e7fdc4f94bb3f84f415ced213dd45a7e7a0ad2b3611322e30846f843e34e75d1758597d05ded2fe069aaabdd86cd71c8ed28a133ecfe0ae77d1d)
(pk 9 28 0x68b7ed23d219b5c58fe53173fbcdbf18e92e79f318e20ef1c1b0883ac6344da01dee1d66b1f8c352eaa35ef1e94ca206f0ca1bcdf43f26f3fdf450692d9e1fc210bd26f1837beb97b1b79f613d2ce1f52d4f467756786ef752a504b747b5d0cec8d4a116af4298712618f8532d1ba06fa50cc4e43961b48b41484fc3dd371d1484fa3a3d8531f8d5913d9bb7447a326725a360a2d239f7fc67de83ffe4239c20fba8371fdb3d1690a6c966776a782998bbc7c2b3abd09a28ed1bb5cccc72cd550e8fd08c4d48b5f1def79cfad2259de1abc8f62c19b0efff413f57dce3921c64490e130dd58d1b0b99b93b49e9d474fa75c2677f08a26c88f58613ff9a909bb9c7215abe3fe33ea6dec0dc6ef50cf6cce39eca2448ddfa1c9f606126a3c2a6ad52133abd82cda299dba1d7390b44ef6d8e47c62b8e1d5c4493e49f8268bdf0c7c8e5f48a35a4b569c7df77)))
(br 137
(pk 0 0 0x0)
(br 122
(pk 8 32 0x30bfc1b047fd21db3e3e5983e7bf51be0909b1bd4219967de21571fc28a96d290a7747a29b93aa6c335d10d4d146d87313dda4c8c98cd8b39b693089dcf53b57ee584030dc8b1b57f3dbb3a96b0a77fe0e3b9541cae4b1ffef161766f222b975b457c669806689dc6b1c66eae79b46bb9799b89ea4447b769da92a2534c661676a8369592b9eba6ec0619ff89e5bf36c2030cea4aeea5ab4944f0be6d3fc59914b2ac1c7c7a9b0f948c475eecd936f46e05b1b089d1f3cea6848dda39738bd43)
(br 114
(pk 0 0 0x0)
(br 110
(pk 0 0 0x0)
(br 102
(pk 8 36 0x136c20ec7c1baa5d0893e465d14cf95c7485feda258f8268d984634c1288fb94228902d8f6db584c3f8f8378c1106dbac4076d2516897ed72e1cb552e4f8f82567de3fb75ffd61a5844f7a419b0ab583fdedd20f2abe4effd16b3177acffb92b9d5091be9d7f41f691a0f382a2b344e177bab7e7cb9572db6920a6d84a2db696b77077232f44b1eeb6936d83b6127b959ac99441de8baddedb44b7eafe983eba08d047f48c7186bf4af147f2babe435301f35aa61a4d81b7e3890a258f2eb1bf55f827a5759a39b689ed2c6a99f514eeef31c30141c7abff4db6777e84d16892b9b435870eed0c30eff2176984a63b4fe8714d5f6b03eedfd0ac554e6270fa8ddaffeab354ff6ddac91c6aef9ed43)
(br 115
(br 132
(br 153
(br 94
(pk 7 19 0x493c4bca98577949450977c3482d67b1f7fb016b8460bd45dff0efd5164f77aa602bc8928a5bc790b3ef45bd71fbbd552e1a117f9fd0eefb766c5d3a9786b1e9b6d1ad15df66aaa5dfeead73da6f085d5b2ea0779bf2aa87b3019dcd608d241585f602efbff18baef3d0ab1aa62f16fccef1300b136885f4217)
(pk 9 24 0x19f16dd81c4d7fbc5d6751cc35a9a1d366d529537a27e4ccf95becbc14a92a5eeb82f27d058d9a1b9e15a3ba8cf17ae69cc142b4eda2a536b0cb8c2625ec9a255491cd5b5cb6ff75369efec512a615bd7510cb335b269591d8c1585d4bddf551ae5cea63c27bfb308a49e8da578865d23dfe06056ea368958ca69f6ff7ec47847a5d52067e54c14a9d4bcd552ebc9b58c2e2d82feb23603b3cd600dafa8ee2f36bf6cf356d77e848ee533af194616e8c2e09a95518c2e237a9b0d63fbcff45bbd3601bd02f6758552964e87da15fb43a0a2a6c0d7acfb5faebfc5f6cf0d4732a82718e6876693d0b551aea6a3bbd538b2a7abd0198c35fd450d64dd4fd2ede9d6d635a748ee499f6978468a51410186ad640705d1963cfb5ae4d051fd6b8ef14d6fd85fd7ac35a217c17f9b5372e4dae46b557fd2824262682e13bae144cc0d2f849cc524795e30854df7cb3a7e02fd63acbddc8385fe9b30fecda6b9ce97a05f7a05614dcaf668fb23e325d0efd3d3f11fbe43024398d72427a61132e916fb44b038a6858efd5e2efd21c479f92d1cd3b64c1759d7f17b))
(br 155
(br 94
(pk 9 33 0x97047fd04f38a2dbfde9feba09dea7c279ddf9111248e5c73e5b7ab09ca315a4d042eff96de8f7489e277c8a44b69d00856d2a4ebf5822d30e6917e133c6efaceb972dadfa4bec0581277807632db1ecd6baa9398cfc37defecd7d2675bec2a1e978df5d0be283332f1136a2f99b98ff3c5f23d2fc1aff7679f00f0a1e16617b292c27b8b308459f27d0ef342cba1706b492380a073e2cf9926bab417ab17efc9d7157143b4d4cff43a2de67bea43b3c11045f28e6a4a0af438e2e4cd128eda93c42a13a5b7627b497a2d3b5be16ea6173ac25d55c25b4ea66ed75723ec5667c584f84173d016d36ba5f499e0273e8cbb00e67a01d5c45e7d50bcbbd426177ad53134c5c7439ad8426f684eb0bfa953b3a8cb1e7b6b806788a99785ceb2ba8c538d8baf49d9beef89e179e2c47fde3afbc6d319f6df9afafcc511518ea426c955c1f8a3d64e75818bd06a62912a749a6a61728d00e82b7d5f13539f504eae42b909bd2a8fb3b44eb7dd7acf3024226bbeba3eda4d6d754c5f84dd74c2f2a60784872eff85)
(br 116
(pk 4 12 0x7b16c67c9f629a7aba2687f3c174ed937f1)
(br 123
(pk 7 24 0x18427544276909f0e786aaa476967dfaddbbcf12d979d6ba30bf5bb2d97bd1ed7cfe3d1e93b104974a3621f5480c0b692f550270b1b268d8a4feefae5f6679f8112f571da13b1eb359d3ac24a68a46f80d85aeef9fc0a32317d8fd47129fe7acfbbc1b6e95dab3095c4c6786c9d3ed494b)
(br 214
(pk 6 24 0x777e87cbb6691cf5ae35099fa155363d840814df02c649767eec1f88143bbcc422fe26bd21c2f85fbe053f7b8140ba548bf25b)
(br 120
(pk 7 23 0x1e39fd63efbc5154c0974f496ff07dcbf9850bc0bde5d6bad802baa9b3f766785fdfd4cf757794c2d9f629d1939cbbff4bbe7b8fbcf11e7e17b3d2e6e6efe12b9af5367853ec270914c17750981b6bab8137f68a98df22b82c64ea03e2e3123d660497bfcba7f915de14eaccd2e571e29de90cccd70814bbdf03)
(pk 9 31 0xfd1d79e33cd5552f663dfd511e9c5c55a90bbf2f70240c7f04a7c878d9d01714c168ba4b65e3b404ba1a8ba032ea95546d9e75f542c067a1f59d3aeccd3a65efb098e3c5bcc8b099e772dd6bb8f1604a933cd759f4e612613eb02eaa5b01f956fc8e05716f7bd00e3c44e28f5292a5e6dd3fb499b99f2efbdc3e973bfa82e62d3696ac0ade8f4bd2e3b61617b174af6933e41585cd2d59b989dd7fc0dfcf69403b23d63c4d73b5ac4e8ca1cdcc1754a122c1f549445f9eae01044bf090396d84359a9fb516cf5c8368948e4502ef2f46cc2d5bbe05f5c350d59e5e0baa48ed7421f0bd5ea63f1daeac2a995dde962a6c34681d2e5185c0b3d0579759eef825167ed779baef458a3a9b4bbd04d6cd40eb93fb554d7cf00cbc276135cb827ad4885e26812aaa63e55132be16e8da56f92cd6c68b25c4e04d387addff300ddfd40064d6ec15f9d492d2e54f52a5759f467f69d6ce8a4c120b2a6778ac7cc354033e2af8240b54d9f7213013f0bda4d6fc93d9ac67f6bbefe2477bb3cd32e15ab87a9cee2c2e3abe87099ac4e28e7ff95308b1944a9ae7a632fbf892ceef2b521fb59674ee4e7a65cd2976bfb902fb3366b19af93175e6430b1ee7e97877685))))))
(br 190
(pk 0 0 0x0)
(br 161
(pk 9 29 0x85bbbf8baa09e8f53ac6420bb5d0e6e6137f9fe12b03534a57759e6eb08a765767cd63b9f8d4c357581bf23b85e2ca983c4097b5c8426c8a3621d9d690e75372b6be905ceea9f7cd2961dea4f4a3d2c62f324cb995c291b02e94dbf4267d83ab7f159d59752593a027e153d76b3fcd5d6c6873bbbe4efb8c7a4fe291fbf2f7aa4115f2964da21f7ab454117bae6e5c1f8373c025eafbdffd4a13ab85ecf8d85fbb1fecf35a93773610e085ea501a6c2b57d12b75ae3f75a30bc15a36d73ed8c7e9d54dc9fecf6ac01ff4b007fe2671c7ff60ff186babf9e6a0bb362c67c5f504c9c96829db268e6f675fffd98bbada68a2fc2af3679b4f941088f78d00e1a0235cee06974501d2047fd0b6ba5cfb40380c587b773d3598f3fc9ff6754e8ae999fe2269021eddcd6170471b3dbb9f06aee2769aa9788aee84030a3d3771acda66ccd64c2281c150b1f9d49d6651b4cd80c5e8a9787027369d80cae7a1a79f57f02f6b0d056bb1e9b68f592a12b1b7aefb491bf71b7cda75367)
(pk 8 28 0x3dc35de1484bacd64d3746a992f0eb24763691ac45bb66c525d54d6c0a33f57719f466a2da66aa09a5242dda1592c25c9da4296cef76836fdce63b44463c9ced9b18d2c9128ff2755d12d3329a8d9dcfc0ac78a51604a37f029d74d1623c860ff1babf6d2c7bf25d78b88f099333f99cea43031d68cba773f88f7ec9d54d54047c75299f60354ceba50e7f334a46a24b1aa978841275ca5934171ccfd4dfa29357c9bcfa76bcbf64b33aa61f696b175d5364e4daa612615839a087ccefe550fb38aa70ef47ca08b70b3b9eb3eaa1eeb29710cefde7b160b4ac9f0082aaf1c1b1afa82ff32ebfb1e133bd5333a742f35e92a6842e21c3f256477ac79f4619e6c71147d7ccd78d87c17557b)))))
(br 152
(pk 0 0 0x0)
(br 161
(pk 0 0 0x0)
(br 153
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 192
(pk 0 0 0x0)
(br 116
(pk 0 0 0x0)
(br 120
(pk 0 0 0x0)
(br 138
(br 86
(pk 7 27 0x5c88bed32be30968ca92f3628b09d679e69c5f4dba8c4297826a4b3b5aa5796e9b98167d4584d912583bcf4b88f45f2ea6d662bb39be59bfc6fb7536ea132ee93fc0499a8da65786f8c4bdd5a636012b189d0b2f41236969b09975d554aeff3eca34af0a7fb3dc8057671c221246c3)
(pk 9 30 0x18cc604ccdfe672929b4234cdfa522dd51a178c0217ccebfda297a769b61b220bf0d1cc38aabfddeeb139fc0b0ad148c99dfad21a5bc65a1ae8591978a4d595d363f05a905f8cceffcf2d4eb5af7d980598978549d7ec268a232465ae384434cd04bf428479ed2574da588ca11e6841211266a9237780b3c96b3457d986f417a16333c5f025505ad1ce8cee852b00dc8295c52cd10918473657c438c1709f591b11f78236b0d7a01ff3be28a3c17f34d825bac462b9593d3bad50b2d805adfad21a570085cfb67974260ac7d48521447e86378716178a231ae8542f268dbac48b34b93cd75c7213e23f027e5f617cd8bb66ff08b3cf74c2899bbf0bcdb858c4eb518b36bdc67aa572de375230bf4976d17eb1e1b0e6988b33b74ba4cc0a1695aab3d8f697e90e307581454dbac57b4dc7088fc8dbf795cd10bedf91769e35d2b0ecaed37e59e8593c2f7a7db4bf71baa6d8f04f7905a7721ac314e485d59d6b6babee3ba9a65e9d9ebbcd38cb3dba79b686b0d9a8b1f))
(pk 0 0 0x0))))))))))
(pk 7 33 0x29195e0646fd0d049fc0fbf82bfc34c4bdde37f735300e1c7b5f3ff774c26892b846526911f507dd3cd5d7ecf344aa68401bfdba5d14a00e776eddefdba9190c6c42c7860196993216d1195248d918371edd1ee31b7cd082a25662f3fa1cae1f7f80cc62c08d6a862c2fa343aa6666118199a8d90b14af05cf1e8bbd58d9ddaa18d5df)))))))))))))))
(br 115
(br 131
(pk 0 0 0x0)
(br 118
(pk 0 0 0x0)
(br 161
(pk 7 31 0x3e117b45f9a1ad1369e9dc13b5e0bb9cda03cda71ed7b1edcb46d8c85642702ed847fe55d36797abe1154a9476008551a947cae69a1047be3b9ec52a42e216d1b7198cda37c1cdbf36c684dd66b3d054569d91b4ee3fd794a7f09bacae8af697cfa8bf788f6fede69b870017eded2b99d967745f05ef18710cf68b5180cde2999472a721594f695c83d8683)
(br 165
(pk 6 21 0x17236e86b45fb3b947b680d92467b4b61afda956ed13d3ba79744e2963da61c23b23ca5d1683)
(br 178
(pk 7 39 0x1ed3da6b7ecf5a2cb3e9dc1745bc42b1adc1df7b4fcfa9964cb6c6464363c52ff4d8f69af6f2f03f7b45acfbbd8d8f4d95dfec36796c8d147c3da1f63cde7edfb11eddb1ed7b1f6341ee71c9961c068b1e592834131bb5a54eeb)
(pk 9 42 0x18da68aeda191dd52e3b7f5af1db06e720c244e5d1daee2964cbc609ad6a7d6fd8634ddaeb50dae7d4536b18bc20dda20dda9ed2ea116b09f0dc723a2cfeebdfb9cce298e4defd21236583d4e7b6483da6b1e5ed3faeacfb503bd584caedd7787b5eb1cd3758e7d3291d168a4676b446d85d69b28556a029e1db5e7b7e8f24343c66ebbcc58cfbbf1db9615586e733bdaddbf4ca4697ef85abbec37b42204ef6854a8878e638044c10dedd31ed1f50c8c234f65b458cfc76bb82e1aa731876ef1de26b1857f9bbb6cf11e6db7886056d9fc26c6afa0bfd66044f4bbd209eaa484ae5e17cec8c42ee2879ef2adfa655211857bbf4b6ef53b25df799b78e280a045eef11e572119fbe9dbad4a170bc67234ec43453b75e1bd3ded6e97c7bbdbfb05e858c1ffeb2cee8a9757d9fde7a7f464436e1f2a4761f90daf3db68ed8bf7883feebb41731ebc5e7732bf66d2ec35bf13bbeb311876030f8f27b218363c52d20f87))))))
(br 165
(pk 9 47 0xedd71cb6d06e747e775ae164d86094114d2b22f2cc57235e2c7e82c99ac534ad96994398a123a9c6a7d7a3b62476ae88cf6c906f1bd09f4fc478dab7858f295bad4e36f99ada6147ab05d08bfdfa6c9b7a2f2b9fcc566af8844246e74b79b179887f5f6712bba772ebfdfb45f06c35158c10bd014777ced45f117dec135ae514ffc65d0d7ee863b408bb56a245361ac35ba17ee3764cda29b246acb53e1bc436bb47b06c32e0b6d1423706c048b845867710dae8a093fde2ff35ae5bafdb4a08d4ffc60edc7876c1b5082ed110cfed704bf6dd5cbfc1b088db877886d42033283c5224b5c22ff68ae4eec7cd91769358d58cfc1fbb62c1fbb60cba230a4c3a0c4301698bdbaff5c83645daf788d596d282c392627b538f21b64db591f1ea24eef681ed236582e6553874c77ed72db247edb2085b673dfbe46022199e42ca9b3db4d2f84be843aa777c1ccc5a6eb22eef17e2f6d854f935b76247b5dc128b7885dbdabab97fa5d659f0d69637ed856e834f57e03d7b17e1d0dd7e57f710783a4d5bed7e925971893b95cf987124d657ec714b951412d37fb19fc7d5f5bbcc7964bbd36156150d725d119b4175e24be19)
(br 121
(br 118
(pk 0 0 0x0)
(br 112
(pk 9 36 0x3b4ed28bf69dac82596db25ffb263f06f76aa877fd39b3cd476bf80dce371795f0a5cee2752baa241abb43ad335a083b467d79a80cdd5b51e2fd57f606b02dcea29cf7ffbf70ed1dbff6fa01d39a940b09a8f2b9fd12b37a2769875961117e10f4e5fdfecff682ab9077f67c13d14104c57dd3f828a90bd31399f8914798efd9e39e6ea26be6e829bf896be863d0bbb46eadadf3fbbc4e4a8f2afa25b6d31682bfdafc887f3280b77fdfb68f98dcf69bc63b409bb4d7bb9ac6bf702d791daf423843ad36589d8cfc3b1db2f0e0ed51b221a8965e11be28ddaaa29874de3c92d93d7a5d14f65b7a841095f3dd591168bc07862fb946a026523b2d652eb7c12fd185da7d8080cde2f2bb27af77bf60b8dcb6f47c1a672eeb223fc666b7a2fff86a6d052b17eb8a2a95d61c09c3909944e0ddd1db3295827f6248bc3ef7593dae417c961bbe7d5aa9c466d)
(br 124
(br 200
(pk 0 0 0x0)
(br 161
(pk 6 39 0x18c8414f71f6bbf56a6f1d3fbaa251aa3267811bf22093730983f52fdbd1be368933d37161533b5e577682176bd108ebf6156eb5e11271db86cb3dbbe3753a5cda23425)
(br 153
(pk 5 21 0x33a176babbd363a1352bab9c5f667f4b8edd7a1cf6897a3777cfaa77ecda23)
(br 173
(pk 0 0 0x0)
(br 170
(pk 0 0 0x0)
(br 152
(pk 0 0 0x0)
(br 167
(pk 8 39 0x15ac9a7f83357c968b0dfff178c5d3dac04144c571f687f653b1057b3178980b9c469cc2b6fc1424dfb51e11d7fbc0bdde676bb364a5113b6c9eff0935254786be741c0602c9424c8b89aeffdabe62b7dfcaf8d7ce5152414ae3edfd8bd6fa8f21e503337dca117ed3e06fb59370c2bd9beb6dfe3f1bded076b849b944d194598967398162fc37fd808ff491ec283bce739fc15f96da3202517ecfb4e64d20f6f8f66b29ffebe19dff5f317ec15ca8b3595d668469deff06d3dbc255c975e9b43e7c4f969a0a253677)
(pk 9 33 0x71e9c29833b3015ec07fc0af232e277f2b3efe3bddc9c45e9c4a9760177eb3acbb1fa787bef348addeac4910b9c5eb77ab13f58163ff2b17024fe37d388ff76a1b9b95cbb1ff525bdd0757cce8b053f847ce556f7fbac26ef6890b58236f3bf8e7ff584532a359358087724cb3f65e65bd85f4e42da19efd97b5aa839bbcefe398b4423f71fb256eeb510bb3dd38d06ed9fe7f238477775a166b10fb88cffa36ac629e3563310b9e9c7f73a0e51b3d25292a77d88b33a5d076dfba9d9fbb3dc7d1b1939c4f57b20246b25659a73dad492e4f13dfea9b2a70d4b2be26adc33124263fc1dce3a01685547dfb84cc59129ded4a45c1cfecfea04f9c4cf39f5888d6a8ca2c1235ff93d2eea0633a2dce21370981d79da63865aa9f4fdf1d86ef7b9fb739ef5e7fa1688d7ae02bfbc7f71d9a43cb6a5aa9cd7d63f8fa85d39bdd61b9bffce74ebbd2e2f4cb946ad71b094d7bbf6da6b70fa1de9b56677df975ba89))))))))
(br 138
(pk 6 30 0x23b9efd32ac80ca2ef4655f54e9e30aa37fe770d319674cf5af16db9bd167fa5f33ba8fc177389cc58697)
(br 132
(br 155
(br 100
(pk 8 27 0x31dd5bb328f93d51be67bbfbe1c4432a42eff3befe7ba741f05d9a6e15fbe1ffd0560bc171c77b49d505d4a156eb3ddf71c4fdb1bea19bdfe21813be57017fa3221b7e656e8986baacd275de137f82e9913f6dc723bf4ca5e0ce9e376109f3438bf6ab7e77f8ec682847a52e6b180a6426f730f7e286e09d57b886cf4ad4a859fc5e3f7bc7cfd8ada38e85b6548dcdb55156c31c9c63f9887ab7e1bb68cafe6fcdf33d1686308f949a92eaa198e6d2f04f9f75ef0de8454138faaba8bf415246f8567f0aee8639ff3ffc6d1338e3be4e6e13b585e5c1f8f83f8dbfd3)
(pk 8 30 0xb89aa1acd4a3f8afcd15fe5bf91057abedd1bec27a139d4047dfe52bf8760f8e84e330da7f2fc20ebfcde838df77b177d939e13899fadb611554b5e010199566c218ba678e4e0587d6f8ef1f7f2862b00ff8b9c5370bccaae3690ca53d51bd86f89ddf1111415b7ef53d8457b8a109c75370b8df09a56dd7f9946d811badf3784d4a7b77f3c7b1110c27427e3be9d89d849f6691c3a454221e79b4174b2a87e37e8e9ec95dfa57798e133faa4b3f304c5fd4efb28fe1382089b89eea330ff74f641d492b8dc78a5c28a78cdd447b8e43fe0f53d0846286e7b3f994425eda1b8bc067f316ebfd9f3b0fe79f52f548fc6fa2b7426059c41d850ba8667dac8acc2a1d10cfe130198995e66387c3f7bd3))
(br 159
(pk 9 30 0x331d4844219adc29b9f8867f698bc3a9e9d624fdde82c2c73af29a38d142a7f09cd814342c73f5510dcb36b76fcfe03378bc17a5224138a295aacdb19f9ef128aeac953a117e7886be0f4dfbd363e04e7e1bf54487f6e151b02e99372b1473c3e470ed92a74e84ea544a9c3b64acd5f07c2eea04186c76172bf56f36cf3f4b0b7f184da603139f876ef3f80abea517acdca1f05d17cceab70d2755f1f87c8426bb9829f64aa2b1c63acddcca4fd5b0aab3b3e75d301226dc2d1509fccfe09faf29d474c23e2184d5f9b02ea1bcc27428b50886ccd1a4886dcb78a32a8ca440626c4943219fd5f108f9b996c2b75287bb1ca39623da24cc3b5d5b8e52af21d61b45c7ef86a1108732cc2bc429d01dcda1670adbf0f8aa37a7ceeef83f2b31732b0b7e1a859f8a5bf7e7cb9d46e219b05d6ec7af1050899cb79b4d57a93786a49d46b1abe24422f605cfe04c571944c3ea1a31ca384c20bc49dfa603bb31be892d9782faf02adcc251eb36237d5a6433a8c74dabf12f671d66d127329a0ae8f53d0f86f7a222896f8d3ed332df1b87e976768b4e6c0b59c45a34a138568a8945786a949569a56df99597c291b1b90d0d9)
(pk 8 29 0x67915540a42d19b3d658dc5e3d15e33be1b8ac85e64b0b957353b136ff6fc5b3daa98a4dc499162fd3f84deabe2180cd6dd0880d29554af60521d39b68aaabecf6fdfa03328dcee62ef8569d9fc042645ff77bcc2a7cb4cd6dd9726cff41da27f02c4e571f0a92c3d9b0a92f043e845377437796c87fbe65ace994794789cff6b254c8f87fba150ac8a2e5695a684aac6157594a7ed3a4801ffb4d4a1faaa4cb21fef9dfd10a2921557ecbad9f1be028234597f1465a2fcb242a3767e33dfbed798eb8a95159a2200e37bb6d4acd4ba2efc3380bac159fb459b542297457725c130a05153ed66af99afe051f2b953ba33a10fe94cfd93d8444bc1ef9052daf0be129405c0a86cb7791c435395dbaf397258f428c7b2cf6bd9209f7c849ed3eab7)))
(br 159
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 119
(pk 0 0 0x0)
(br 99
(pk 0 0 0x0)
(br 103
(pk 4 7 0xfdb4d1b1edef99dba1d59)
(br 183
(pk 6 27 0x411edcb239f21adfb950b754e5d0850ae2c76bde85532ef3e27c856e54d94995c35e6dfaccfe62dd539747c3ac359)
(pk 9 31 0x659043eb8e5af2a4950b3176fc46f93d364b07375aa5b625d73553d8fc62bd6bd6a416b4221dd09cb6b53f8684cf944b6c62d6ba01ef9fb37b770897424b81d310b4bb6cb6f4fb0892d6aaad361fd61ac800b260ead86150893ba8bc269b6157e0973456bc8b37b3e5c5d17b5ece7d370bc07f6c15e5d50c298acd5f275241fe68120b95ee11528bdbf0edaf203a589ecd6709e5cddea0cf71273c8024ccfca6814f33650d2fc736e29f5084b97dd80a1f40e1559876af9b87a3ca0b5e114f901d1536db43fa40e3c879c34b9f4aa7e1dbf5cadf98ebcd913b72bcd9c1e44fa1b39f4f575911edfc5d8383f67218862c26b325cdc3f33e4c3fe707eba7d6266a55ee33f65badfb09788baa3e12ece7ad74c0f81407aaa5bf3137e84d6c32c9fc26ef10d865a77f2936fb3f27c5ccc750c9f372ec0ad154e100517579c35e6b7e9b0cd5f2e9f6ae27977931e40f9fbe8429b1bd9cf1bf5527c433ec999ab59abe5dcdb50218dcfeceec5d5964c4309844fb69a6c9997301b9c6e7d4bb76cff7ef918efa08bff68ad359abe2d3d8469ded))))))))))))
(br 200
(br 123
(pk 0 0 0x0)
(br 132
(pk 0 0 0x0)
(br 134
(pk 0 0 0x0)
(br 156
(pk 0 0 0x0)
(br 135
(br 118
(br 161
(pk 7 25 0x965505ffe6aeaa2df8469ca4c8a478fe0dce45ccbf8ca79704eaaeb0645c045e2b2763fc56f97f097ffaa370f1fea47c7cc374f9d4afff8bf08e714588b0166bddf24f844ffe7cf851aa4f8dd9f75a285c4ecf6657e6a88f230ff9f8be671b7)
(br 153
(pk 7 27 0xfcb5bad53ae092c1f2afe5cf0613e69d6a22dcca568a772ab351c17b1d541a64a3b6df95468226a7586fe8cfb4bbd9c447559aea3581c1c8dd36dfbcc0516673f0d599946f8d5893ccf877dc41b154ba955ec2e413f5d49e827e8b85b833c99f66bbd0ba70fc99828a5d05c7923a2fb9c34a52f26d6cce8b97)
(pk 9 30 0x9f5966bd84772a28f8d4955942c1fcd69db6711bf279ab35bb78bbfcc56e9725dd583ab05af6c992222e02bff1256ee5f6712b8f6b2fedb2dbdc6ae57791c34cabcba44ae45dce3e4fe7ccbe5f997facee74957f18a7aa67cabd52e5562e1a3e65fee6af8fccfc2cfe3fd147de2e8e23bb99af388ffa4678b5b9e4fd2d85b168aea0fa665e8c359fb94bb27ccf8d22ee389d15d60bb7e975b8e88e6b73ac93d7922e4b33342d15bf110039d53f451f09e2cceef068251755c5b45a6d2b33f5b3ea7c6199b6dd63cbfa76a4bcd5f74899d4a9b126b74b82eea6d8f2a99238913daddcacfd39e5eadf9203b268be8593d161a3f75a2e11822558d9a40725b268be351f93e5b2edd6df86a0e18391ee9447551fc1832e6958b61e528ff347b81c824ab376cdb1fa16b36ed16c7bac08ab9a41374542d328bffa2d9038fd9b54748ac79fd9f0ed7c1f45c9e61fb9bfb21b70672d90f39a1f8e9731ecdea83b4922e4f6fdac419fd9a0f7f9773c2b691c8bcae8ac79861deb1beaf82f2e0f8eb3f8336008e2e074fcba78a2c3f3754952172d8f9066cc3c7b123)))
(br 116
(pk 7 19 0x184a498d658436ea1b9472bc1f9607f79faa4cbeb0a1939f9172393e09bc1be686e2a0f35308151221f2ea1c61ae1a2dfe6f77e79ee0d7dcde9db1ee741394b0c3fe6d599b974169f8fb2dfc21c6eb3645b9c0f677d02b8c1b43044b58f0f916768db34263fc658fb25d8f1339b965f4b28e4f658c223b28af069be27ff2cd3e47883dca476f3fe6c47a383)
(pk 9 29 0x438c1165a8cce7f2aacc19d434fc11a90bff4de335fa671fa16b2159fa9684fea337fb957763dd0e333e5c2779b6c2bb304e6e06f1a8cce3b66f3fa5e2f097465f59b0fd8e098f0c3f62631d0fe860d65be99e459467efe9b0a8f108d08dd641d01c641ef07587fa634f8fbd22350e5b25d93e1d3f30ff4de96b7165366242b726ff4b26e7edf8d532a33783ab28b936fb061f8d56e21834f1ad878c38b8e115c5bf728095dc9f0e806864f08df5467e1facacd2a2a8eaec392e9bd2c1d15a64fd352719a7ec7a6c6a319fbfa64356eeff70ce86b0e8379e7eef092b0c5efd644346b5d79b9d372e1fbf45902aa26cc5a6aac964dc9e8245e0d478d526f4c8d56e9773ed84e41ff884bdbb5499f16a3738552783278bf7b869b8c5d97f18defe0acbadf09713b91772b0c9f45525c7089accfa17517e6dc133e35deb74b9767dcb1f)))
(pk 8 36 0x3f0dc16126d8eaf9051d15ce8b0894a42e08f26d8560f3f2f241e94b9b1cab8641c44c30e63e666dcfdcbe593507c6fc7acad9120d856c7a0713adf57c43525e6137c482d10ea8cb6f309844b7afa594e419fb6dafcf87e829596c7967d9c829e552799e82fd3f2d96f84638fd85331cc2616b3ee882f92fcb72dd6cdebf0d10574a27cc94b1bafc221d0fdb95fee89caeeb2bf08a2c9f73b4ddcd4784d67b7f77dde037973be2cca4dc199362c67537a76a48560da587fce41bbcef135f95f8a5afcbfb32b8a56e7f1fd2ff45f0c97405432105cda23))))))
(br 118
(br 132
(pk 0 0 0x0)
(br 156
(pk 9 35 0x4b2af3d88babd717f844a2d7bad156e7b638c12058e426572e8a43e2336b0c6db11fd14f63f597e4ff5f1ecfe4b5e422c3d7ffb3d4a4cb3efcb10bbfecf46c2abc9ec4f461182cdb0e9fd52cf015aacaf27fe91308c7d7f42ccef715fd7d97e47da36308e29ed9e2eb7816d7ce1f5ff640b51b6d2bdbb0e978cf62058b5466b13b0c3aa96bc24c2a4bcd03a6f89c0b0a88c263f8b19e28c501ff36aa5afea09bfc0b33a2cdeb5618541dd7db9fe5d4f08bd26bd45d65366a724ae5635a83ab11b0c8ba304ea56e11b786729bf205aa945b689539a321ae79bc4fce2cc4e8cf5ff3d8a27b7784cdedb51c52910075b949cc2543c5f448abc9e28eafb92b84cabd88dbb97b055165709a7cabe0a1e2fadc525d09352a25d43e2336b0e6c0774d9d5f17d6f99c1b57cde13048556e3932b9d14432d8a47944975d5fe1f119b50974de957e177d060f)
(br 137
(br 111
(br 158
(pk 4 6 0x6ef3b754ac27e8e6a7)
(br 167
(pk 8 21 0x3567b1b6dddbb28aac7cd65f69197f5ee69357f092cc2b62ccdddbd5451a966a25b088c762e598e25bf2adf00b3c5a1c50071394436afc18d3544e62af845ca5b2699e06cc465b708d518e95ad895d28d62a4937e50b3d9877927d572b7e112ab1dfb07036d21127b6d0b1a917729f693485e5f07fa2b2e56fc2226b2f98efd8e622b15b82adf1c45be27a3d455f7a22cb8a96f2c27ea399f94a9e4cd1e4dadf740d98e776ebd838e933796a96e094a2729a4b5be2683651f66fd2258e1157d97caab73d821676eaf878dc3a8365377080e7846e835b012883628a2767d5f55a51ec593d072a878dcc744bd8a3d89ab089dc9689693d2de5299e2763a56cbe1ac572917a7)
(pk 8 26 0x2e78405f0ac4b020a0d9d60fbec226b287ba7371df95b152431d1d65caf42fd327da7a6f41c6a5cdf9ef3be61978b308ee942c8b0747afa8368b13a9b94eefb29873e28b2dbd2f73118eab4ecf6039076622008fd9fa79c4ae5db6cd5c462950d2abd77bde0992a0e69631251e02a2eaf572b9c8eb3134eac49c8aaa55c23faf83274786f0a24bb238c7e559db9df1391768a0947e1fd19f697a53a8f459bd92bbd32a50d81615bbe1f43aefe963bf26c271afa65de1599fdd31773ab45a45cd8edd5b)))
(pk 8 24 0x64c489047ec1169ddf26eebd649e7e6494d18af3f5a23f4531dbb279fb6429af7bbf4832b99088f901727046a472893ab0fe564f0b8c1a52e2e26ed984cb1645c731168395e1904dbf31fa0e3c516b3d107f7911294f35416b79077afd36d94b3f320c28c72fc9d92dabe710663cf2f90ac6aaf9fc8b2d0b7746e1fd9956073d22f0991132561f478c785acb7e47458d52b22e3c9e84c2b4ca0d97cc70a31f1e68a0b1e63acc65663274a639e945320addee663f0c6e115b))
(br 161
(pk 8 40 0x359b81f2762783678ff5339e94e1e3e23a2683b49cbe276e745ee8df3e807293017663f9be6ee440b52f31fd9c5e68a173388ac41aa8751552a3d5ebe338f50f8931b619bfe333c2666dc5f539b99cafd41b338e30454999e4799e3737caa8be2b45b9c1d41d7c3731edd49559a2293b94fe1164e9c35370cf3b6b22c6dee450f31ad9f93f0569dc2caff386f17d16f7fe3a9fdca270107a92d266705c0b0ac1b45aa41fdae0c7eabdce7b536d6c8c22f9e717554dbc383ac731e88ff371509c8dbf92c123ded81786d3abcabc55e6fe9c1ccabdbf06d714adacda35db67cc768b4e1dcaefcbb5ed29b41425)
(br 101
(pk 0 0 0x0)
(br 126
(pk 8 32 0x3c63cff27c6c4036a54ab9ecfe7f849a9749a6dc5d97187a56f1b03952b1d20ab5139ff793f616af95c2e8931ff4c133f6e3fbfc7fa55b89fcc2456b1418e9a513a7cc7862b34afe028a646df7e52a083d149f697b1ee374e06dfe7f2ba36b7a3c3fa2899b3c9cfe2afa761e2e8533c5667899ae9c81f6e57a703d3b3395d16f68d8fcb6a9ea63751d4bd6f4e392bb6840fd6abf4fe3f231d55cffcf078293f8c0b63c571f28fa8de467f42dec451fc8d5f7b0793ec7a0e826f81a0fff11a0a0ec7e440ace6ecbcdd9bdfa8386b1e67592be933c63cfa513b11ed64721ca39f8c59e1f2ba644ef2b2e0f98d0ccf0259b1e0d8df6441e97529d60b6954355b6d93c349f41d8f61b3ed282571bf188f1fda85f6f0757a6daf3eb4ddf)
(br 176
(pk 9 34 0x19506dd633bfa99fdd3741b6c9eb2d63fe93f69166752498fb23c41ea2b175fe0fc35286f6e2de0e5cea6f1c96b069602c58e84f4bdaaa8fdde7f0525a3641d0c4e0f22db4bac61d11f9e50c67a3aca2cba4d8367f370569711e058ead4fd6e3e374baa5779734b9fcabfab2679ab7ec59163a08c7e6cfd6ec49d98f6e8e4cafcbf49eb2758a6f836945bbc2e22877ab18e54967dab2b736ad6a44d9bb6cb5eab707aa496a520c1845e81ad6eb1fd560d2498ffc6f4c6fda1fda8ae478de822b2d42e1f9225a83f8d069433d1cfe6b67ed53b203a86a908fdb2e6b28b1f9a8f931d1c6c3f633ed45bbf0c23e6c6dc5413f9743e3f75457bf20b878401e0a748c20cfdacf8aa4de4b2be47a94ba5cd249ac814ae376e85db5ec1f2958873166d3485d6aea77a29fcda6eb74bf9d5e45cc73eb5ed3)
(br 175
(br 111
(pk 0 0 0x0)
(br 153
(pk 6 24 0x55ffe53a3d5e27db71546517b957b6c22dfe331e1cf7e50d0484c525d3111bf5ecdad79f52ed3)
(br 124
(br 169
(pk 1 0 0x63)
(br 131
(br 103
(pk 8 25 0x3f75e309fa46f6a3bc59d7ee637c4d77d03ab050ebbdaf145e41ccc42299a7553eb5c7ea975a541575b5d6b9f3bc9ebb12f0c3eb8e6e9dbdc15e649bbc5e839a6a52e343bf5a289fde996db0cf8868b574a91bb38fea705813efb373bfc74eb67169d6ff0f464eb111fe733ac536227bfed3ed254eb24ad54ecf8730fca4cf97672a22dfd3e75be2778d049bccb8162ee29deaa2a2ed03be8ee1b87af)
(br 97
(pk 8 24 0x31915bc14331193e05827c6ef02ca71371d2e29f2277bf82da9b8b502deea4eb3de18f71922b1e92a5f5ca0fdde8b6a7d52b6d7453ff9f4683751cca32ef7b9334bad4ce8d9f4ee2354847163c4bca329decde8b0f138168a199fc5227bcd52a8d176ad2c9808d45e64983d1b4c8a6db5d87793a76ff773373bd1b37d19690d02d868a135483f5e839af34808d7fd4e7d2a5eca76dae24ebbdd61af73fbfc7e63116f3ff5c4a9ded47b5a8fc8cff3fe9ca6d191b01696db26bbe7)
(br 113
(pk 7 25 0x8db68feabaf2ae44d588dd99be149c6c5480391f16a90cf7f8b5ab791b8a6bf6c55d7de5323fd7a5d86e5457b5cda0a3545119bd4626aa59c7f0abad1911e27023782c77b3f388de34af44a2ac5baf5edb14d1571c5b0c788abb99bc4d2a42a289c15b513117d43c59ea018b2f0cda94ecce8d9f49dec5bfaf5a89ffc7f9ad2a37daf759cbb6e736c549fa7)
(br 116
(pk 7 20 0x6ade2d553ea360fff22918a60d6913aea95f56a1988a6b9e09f38afa54541bd7d3e047fead3915cac3119f10d0782ca7db1b6d5b386a57e9db4ff758b047fefc85192827de512711e329dfe69337cf8a32e746dbb71e92a9)
(pk 9 30 0xd61bb5fd61b92a8bff14de39a45edb1775e8b41c144cf56efd109f19fe53ad74a59ff3b379a63626533177bd642683a32150b6cd8d4a6f46f9caa354bb5c145d7d379b4698d5786a76d2cfdd96ae55be2f0d3fc6f4e7fb79de461bc59af8d85dd78732d4296fb6a0fd46b9b9f56b14eb7f81ced4ffe7631af5e09d482a5a8383cb327378fe151b64992e26a9ce4e3828578eb373b892dfb9447a0ed711b9c5e4b4552a8cde3bf1b9d463c5164b528d59eb34507ffb39de5d51855166f057a2a36399cc3face9bd15cab51be6ee7058fe175cadb7f3bd3a0e8b05549a79c15ef73699c2fc6b51fe7fb5babf976a54646b8da7341d17af0dc166d8a892c371ce58a539cd242377cc2f87ea6878b79f59e897fcb3a7174e2ea31af5d0f29108dde0f126146bbce999915489acf378de4fef0af116641609a5cfaa50d29a8ca8c5acfdd85dff53aa5bb0d52a32a34b2af31f3b38779692c4d54b1a9c9d47398ba2e9ba2b941bb5ffe3437c160de3dbe2eacc27d4b3378741e9cd4955ea56459f1b1f56a534badb0d4e66d0a39cfc26db0df1b8e1ab7c5d1be96e529d4d36c24c2bf9667235e6f1683d7cd7b489b79)))))
(pk 6 26 0x1578abc1f6655f80e5c8d5a95d4b36df84cc71adf61bd957feadcee0914974fad7a9dd4466d)))
(pk 6 22 0xa545d2d2d38364eeb7bd5efd1d6afaae71fed357817b55be5dbf59f8a55e0b09fabd173627c3c9963db098a4fad7974c4466d))))
(br 168
(pk 0 0 0x0)
(br 203
(pk 0 0 0x0)
(br 152
(pk 0 0 0x0)
(br 135
(br 184
(pk 7 26 0x186008fc7565ac1cc9f235395d7172a0dbf50c1b0adc720c1d19d27c04fdbf4136d170f981c67748f935a16771a94fb68e1f6c1da8ab077108f946343cf107d629b6175b8654ed6e158174fe61f8b53f2767cc42d47592a91bdcbae59b286347dd66d)
(br 189
(pk 7 20 0x7e9d5433767c49a950659f53affb2fd9bbd932768cc64883893ab3cf88eef37a29a84435c37293672a0d5233958e360de0a0c6bd865b50220cfec8fec36d93a11015b83c47bf06af6db20cfdcafd67c46961d)
(br 116
(pk 8 24 0x18c272367f8c6a6511babbc80e1fc166d56fca18d3ed4522e758be4f370dd5435cd2abfbbe9c1a348378cfd4f64753761b9c42c8e4f0cd4eaa0b4ca4078b826ea57f4af0371288ae72bd3e931178c92ed44527693388368ec9b19d6be2395ce7b55542c171b4dc1e67db11cca9d88f0a58a4e81da59fb5119b593df8afe36fc476482346fd544ced628e5a72576a8e7951aa652a13e7c475d9a555fc471a73b6d3b27a2e55b3fe6dac93d936fcc6aa8e0b8d7d4bb11ad4a5652bfce7f0610717fdd5e67f2e99c1e09caeef3f9768d9ce7ffeeab5aa55828be8b3ab69ca46f79b)
(pk 8 23 0xb506f6a32e33f6e96fa4deb2cf8ba27d876aef5b9dda5fa5abf9a6294eb5825aa8f9b06e17237bac90b41d509f22f9f41c60580fd2e563239734535ac83ac3ef5bd566a2fed9488028a8bee745917dff6cbb6a1aa9a266d483aa55575bbbd760ead69b0ed5db0571c4e2d26c4f6aca4ca2f03855cf91cc53682e55bc18d0459acde0a95ff6a6241d57294a0360fa3cfecf99efd005fcdc2b328938213b2f9fffc419773ee73293ee579bf43775df8cff4122f9bfb9061aff3fe6ec8aa5d6d92dde65c641fd139ba1b71dd47420eff0417358c5ffdba117527aabdd65df86058d65d59bdc4193ad66e35efc029e3fbabbf0c5583b2550d987c718706d4aacface90ce8ac41819b0dc45e6d653bfd2327647b73f1f))))
(pk 0 0 0x0)))))))))))))
(br 156
(br 161
(pk 6 35 0xfef6272799d8dbd1b17b9d160969d5ea91cf57db8ffabc6a62ec6a952a8f0cd8629a2f3e02392b8a50e6d0f88c85e9441b3e5e6d7bf6d29b41)
(br 175
(br 169
(pk 0 0 0x0)
(br 131
(pk 9 31 0x1ee5d166cf4a892cd71ffc0a944eb88b49ec44f73dbe549bdcef645124ba1171c62eb02c8d86b89ac232700bfd65869ed349011ff427dadf7e4de5d4e6238b1884971570459ab2a904a2c57fac4f7b073396e2e3a2b0d895c4c42c85f39bffddec33fc9dc71ffd622058de7b22e693c8caf96824ae31b887b215be4bff61a2825bb5495c4c5635fecff1d189ec54e7759af62af854125d54b35a205bf6436e3fd8978f6332dce433c6c5eef31c65968a1529133338a4acd3794811bcbcc5fe14ab867e70d78d52e57ec4f572336e527bf1c296f3ac24e75d0a4bc5dff09d8d2402b7518e44e62ff2ebf6331162f779f6511359165975ac72eb01098ebf80afb9f56acb64472521d2e93c5a02cf1fd2c29a30bc8c29690bd161db527addb6de2b8488e5b6155bb787497144f058fe8a2725ff873fb3fdb6147fec311da845b66b6bcfb9a090444c8cab9ee2a8952bdfb2e81629908cd57390a745ec7fb788d8f5)
(pk 7 25 0x833ff1b48b531fcb799dce5e63b95a6a9679cb1b63339bc08f893fde1ff8e6dced38e627bf251cc8ffa6e7550a93fb634f4d936cc67fbfaae91d03372b1ff874ffd282d38a4d9917f3fc55528b0141fd3fc7fa36049ea99b4357975fb0f8a4da23)))
(pk 0 0 0x0)))
(br 111
(br 103
(pk 8 38 0x55eaae39a89a7db3e5cd7968bf6639ec380e757c144825caef3bacd72290e95ed58c34c6eb31be7c426b4c0cf4cfffe1e39e558332f567fefc99e39ff47905dc7f751a4e6803849a60b7681aed5c539a640b41cc7a62f3780c123f14f45448b2ed1dba4a59343bd55e5ccaeddc2106d5060eaf4e6e7324cd59898e7a576be1d12d35c875ee2f7ea641ed73ea282566293bbf6c66d59cb0ff0c2d6af619f438a660da6b90780d646efdacc527736cbbbea7)
(br 175
(br 169
(pk 0 0 0x0)
(br 162
(pk 0 0 0x0)
(br 138
(br 182
(pk 3 2 0x1db3426f)
(br 155
(pk 8 27 0x1d4fda536fe20a4d69a867733544c48efe21fe1a64dc4ed52d5bff707bf6d75934d8684fa45cef4f0dcd313eff5e1bcfca245c9d7ed64dbc70b30e2d67e9941324a355983016370ed7facdd51f1f7619925217cd6d75941d71379eaccf1bc182a76b2b8a9a1becf57d39908a571049ac9d000e50f7e2699388c713b433b8257159049aa85b95ae9930fdd44528bb49875a1cde91654de386e0e8a69ba6d29c42f836b9a633b65c77f012b7c87ab85f0dfc94aac30599ffbc2278d5a4ee4f89c5049d58cea2dc77f1056b8ab37a71462fde3)
(pk 9 32 0x6d8060f3fccabf9e67d9074f11220feabb8cf77c895565ac7f9ff3f1b5c6a40ea4acc34dcf5664a26a889cee8a9e0161e0936f4ea4b89be1df6c3bed8d67e8af6325a2c37ff4eb9d203acfe85e357fa92372645575682f562fcea38891213a8d45d25934ea5913594905d7f78429973aae86fde03dfe073826b6b84db345074d4aa83d30ffb7f4ec957f68bc29706a8384d61bffa56b945b4fe9478d7784fca5d9b1ac6bff632386ffa1bd51c8fec65e34f089adb4c9de6dde34e6629751695a5f5e621eedcc95274f7fcb9d42c84a2cf27b5f0b7e2901ecd6fdae3acfa17b6ef20db4518a1acbaa4fd419b84f1b87ebc990d334a5dedf8dc5e1aa79dd9faa3fa6c1ef745827283d88aaefcf13f5e37690dd0828571d0c6d36fdd6516356bd2e3fd567cba4dcacc58ddf862becf02c9b7f0cc9bb30d3fd0b0c6b6e6678d4dfa6292a74bf78429dfb3e62c76a7d)))
(pk 0 0 0x0))))
(br 159
(pk 0 0 0x0)
(br 123
(pk 0 0 0x0)
(br 105
(pk 0 0 0x0)
(br 203
(pk 0 0 0x0)
(br 195
(pk 0 0 0x0)
(br 135
(br 161
(pk 7 30 0x25cdbee66e4f3ea5dfa4b07875fe7f831fedf7b9086e67a10d92fe628883ea147ae7e5f092bcc15f9a0ed48cbe7feba4c80397e67e4a1b85a84ff4909c2d47e4fe5495db4b8bf66a28a9b68b18b9bc03862e2b8c7f1a11a0d160b0dc06ecb940b2786b190c183cfff700ed483233ebd8270ddfd2e05b1e5fcb)
(br 168
(pk 5 12 0x628b7f0d5aba89c7b0ac187285963e574831c8bcbaa99b59)
(br 112
(pk 9 26 0x1929a472e55901845c08ddbb310e80f6f3e3dad44ec5c5f86fbf0897918e59efa8c694296d406fee50cccff502c23ba32f3e6d9df75a586c69f3fcc6126ffcfb9422343f87ec455d4776f52a0ecf2d4d533040acf7fe05acba8e508db8201ff33f743f6e81b49ff07228e8c50844ff1aef06bdba97754551affcb9aec9bdd485f2aa3b0c1cdfc435cd72a287ebb34bed0fed4374f17e678dc9fdfa08a28b8fe69ff970fff47b4246690044d02d2bc5afd3f0d4c84e733601426dd19b6f66f3f4752edf8782179fb56fdfacbe4abbdf6ac86ecfb95a505fa461acc8161ae44db9b03c1502357e875deea7d97754ea8b9792e28b3edfed82fdfe44223ffe8cd27777798db64f8367ce91ac273f7ea5d916307e3c518a011ab6d462f4c8e5799b2d46af66918b17211a7955569279bc35f964c3a8a2f8343)
(br 184
(pk 5 14 0x28b0c0b2cfd64343a2d4fc3a39ea11f787e5a1fe90ff9d366f)
(pk 9 36 0x4dbab1e7fcf9b705c70545358441cdfc4bb17ec4932549ecd324cccc1e6e9ba4106f076d3edb5998be7cf76a6deecd584fe3fd5242251ed2797c034a4d945ba6b279dc3c9cdbe5072b8f480a9b8bb37966369fd01bec67988376a7cbf5086dde4dccd3f8e72fa99682eb861d3f0fe3f9f84d3572e5ba44eec33171a1f8c5ff7e2081669ad8f65f0d00a17c48a1f8d4d82bfa6b2e64f317990fe63c553627f4847e930dcb3e26b45ccfb2dca4f4531741f7027c399ef3e6f4527b24133e6eb29b729eda48c6dfea642b47562494095a4ca689a6ac9e95ef7679edbb1ca6cfb51884c6d5ce751d694b33e4f9362f3ff9f33ec5c3a73bfadd215c4359286ef6017ec1119f9cebe483d4bb6fcb40dcd20719f6dd8e41e4ab343a16feb2fa0babdc389fa293cbb6df782e3b66b37827c9b685661d31febbc35a4d25b430e423994347cfbf21ad900f3a1f3ce9cee9fd3de3118c5c478606c7e93b8e2a845132cfb07371c9f28cd88cd67b69cd06a5ba4c2d7f9ab0572ccb1253132f3549b33f7a9f827d9fcb67b3403bb3da2c9f8d9134d9b0d52e717ed98ccb8593d9a7c41b27dc775451d2861def5a86d5)))))
(pk 0 0 0x0)))))))))
(br 101
(pk 8 37 0xdd8cfb65ae41ef67fed91cc7433a978f7047bb5019bc0fa530d06c67265f39074c63a120853718d1efacd8c3b2aa970189db550c63a11bee765a0a6ddcc62f0136fa937436452eb552a0fe9ee0150e6c537f5bf14cb56be582825047ba536f9c724fa2b4f48123367c4d64f82a0e3619eef6cb453bb7eaaebde6b97239011a42ea5d89f434161b4dbf7d06eea2704d99f5ce42c6af2afb70a97400bb46dbb70a6d97fe975a8fcbb0cc9f0d056fc76dbb0cfa62f33dba975a61ddf1feedd78a476fec01bf46ebb4754a8ca36271f87e0441bb43c1dc3778570176ed80574a1a32c7b08eaed8db0cdef779b9cdd8c768cb76c6dbb7b95cdec6e7fdb4ddf5521873dacabedaa7)
(br 97
(br 81
(pk 5 22 0x16acbabdc7689fc689ab73b5d6d341bd5b95af53bbe8a272ebf623)
(br 153
(pk 5 21 0x2d6af7bbf49e094bb6c4d69bbed7a9c5375a0c4e76a288d8dfb)
(br 152
(pk 0 0 0x0)
(br 138
(pk 1 0 0x2af)
(br 178
(pk 7 26 0x1cb094f8974122745539038fc8cf7ebe727bf60799163ff524eee38298e29cf4e7d1688d0b1dc5c775b7e0a8a231345a55efa452f5b83d0b27bf60655e7f5b8bc14046e6f8b751ca0da69b3587fabc470efd)
(br 169
(pk 6 32 0x2afabdd52b46c5e7ce5b4a7337b4cf7164b338d0aa952bda4d6e26bad065713a2974f5fb6bd4e23)
(br 131
(br 104
(pk 5 14 0xc6db1b87dcd2104bad3bdcf1a94b4567824260a53406eb6a674ba2dfb)
(br 116
(pk 8 32 0x7f9ad394eeb112d429d4dda2ef335ddbc22e116f73a8b11ea977a03ad4495de1128bada29586e9f32d2adf83d861a474f0294cff030c68a24ad175b7a2c9d14d5203416ac333fc1424a46457591c9dc98fc91cb3a96302e7d196fc95b514c461b0b29d6a0a19f38a4bf237c8b8449ed113ddc460f0d6fd729e64ce2789eb56f3fd1dd6997e5c73addd058637b1898441e7ec68667573a09170d1bd3d50264fff11866110d0799d54fc271dc4cd1eb0786fb8aa1ea77e52b1169dfec3b8866759fa0bbc85fb98cdc0fd73bed84f54ae2b368bfc266e0a95b9df40269db6049f8d1186ecd4f0dc6653bfcfa83a949d1e28b467a837dce7b53fe17af)
(pk 8 25 0x295579f4ba551abd7e6bc5c53758352c6ed794da7335761afb9ca8a1acf8f154be9af2676d9f3bfd5b95eec33f33e7f4e94e3f22bebb9fe028392d9fafce42c110d3f4b824ba0ae6febdfce53579e1535f520f35f147bffdb8dd9c3e2eec7fb75047a2ebd465c7f6cf464aec8b5d55398cf527d55ef74f3dc51a73e9199a41f6dd6fd8a6972baa851fec3d79afcf556453983cfb1625615453368e9cee4b01bbdae3f2758675fb88dbcd21bc663b81258eeba3b807ff5e759e211e17c74512e9c45f49a42f39a62dd5fbb5)))
(pk 6 31 0xabc8468dc726f2af7f2bc580c4d5bb7ed1c64f410930aa953277757ed4789c125d6bd4e8a23))))))))
(br 138
(br 184
(pk 0 0 0x0)
(br 178
(pk 7 24 0x1ff873f63f6daafeab72b869c3abecf835be3053a9c9099cc752635cffc466b0133e1dba67d7cd33571cd31a0dbab1e9b3e5fb033a92e0957e18849d3e5a5fe6f8bc26911f9975decb)
(br 190
(pk 7 26 0xf735b8ebb64dbf4c8696fee7b9fb9d0deaf2e7d59a55e7bb608eae92ce2835a17acd6dadd57a2e989bfcc59a6abaf3ae186b8c0efbb0da657465ceb26ff17b6c3df7a33380aa4bb42d2cd3ae7d143232a9efedae8ac36345c1c2cb)
(pk 9 30 0x871b5724357a561fbcca483d643feb5cd2de8a7d636bd432b846b7369fe4d8dbfdfdf5374fc556bcf20db85ecd688527553b5be4ac1370466df74b1df486a488dbaf832aae63fd45bf4179828bc2a26e9883fd41e74db5535f0bc6359bb6d3f89a153bb488c156e521b8fe2cdb1fe46c7eea96931d55a8466e631a7d55e3a5a96e2f2f630d02d466f3ecce2709b6fdd6a6d1cb0c0dce99f067ffe96faf04aaf2101afb9fa73518684c5ee756ac66b42d0b5e4dffaaf37c58cf3f66e2c7267c181e6e4d91b5e99554e8a4a1291ef0637fd95411c330fdd6eff7ec3f27438b8dc488e576a33dd4d25a2b76113fc6bfa1befc6be75861ba8f6e0d5266b0d156f9e144dcde39458fcffa192d868a55db8228d08d5fb7feb906aa8720b7e47a4c30d509a7ded4aac33ec9d7ea86b74cb375e213dcd5bf41348568ad4ff6f2aeb87e0b2875251ebc96fd6dadf4c09e6d9e776fccf4e9578576d87ee8241b4b7937ae4dfeb9d1be163b9fc699a6f37233523bd5ee1))))
(br 109
(pk 8 36 0x39a18079c8a3157f9f6277af67f1e81c64583d2c39f305b0ed26e1af34347b87658fb520a9c84981875c16589a344ebb217fb9dde7f2580d55720f799f5a4c4d7b9068637f23d94c09a87bb1e81844a2ef4732e6fc8a6825c879f63565c18aa26115484f46d7135722f25bdde6d26371ed4ddb0fcf6da3d09bcd460aff4f0da84373d1bd443e5a0fe9962e719082d41c3f39f5b6f6fd41b245e9d5e28eaf50dee031bcb87586efb5ea73348d85fb)
(br 73
(pk 8 36 0x6ea2c048b67b39b6d582b6a83421bb79fc271be05a86b53910ae96a144be769778dd50dee6edb03f76d232ffd9cd3868250fa9f65ad186e26a9319c9eec663c21a41eb3fed4c346e7169d78650d6a2d830690715d639b20d33f8c7f9684419ab2dd426630f6ecc5d86d25ac150dbcc24246f628e2cce82cb77b49bdce8352bde5c73d0d85861a021d7d068181b84facbeef69b7abda207e6f57aca00e1b8787f66676582bca4fa9d6bafd6bcabf186fa4b53968907ba639f54a55eb3e77b61369addf5390e3c5ed31495dfb)
(br 81
(pk 7 31 0x1645592aa45ad267b50c0b1ec2aa19c808c5e5c2d4b8d30d24cd5a110f380b098a236dc397d69525df578450fd2f02d09ab2cf7852eb53ebbda4de1499f62d3e8e8dabc6ea18ac5a86ef613738beaf5d2af7f77d4e8314b4dfb)
(br 153
(pk 7 31 0x157807a0e1c7fff5a8fe41e03955334ecf5eeb336c3f56bb09b884fed590468a641b785757bf5ed2e2f06ae0cea8453088bc9e7d4b8092f85fb57807f579f66acce7d050d877b1d6af14cfa84dd2f04d40f5086b5c9e7c93a9777f5abce4abebeefa9c3ae7698a5fb)
(br 161
(pk 9 33 0x259712d5660d96db078a6f6b7ff276b7c30100c7415b3178f6b3fe0e69965bdc53353ed46fd6ecceaa02378e8fdafd4f6ea6a3ddabf5bb1f856b759a94962f0222f630cc07fc347e058f6965bee85e07063db173348c7b630f05474fb0e1be0cb5011f8160feae76eb5deec6270ee7a2c12a93a9c8397b10b371354a178ef8f6ccbc94516dd242f7be930a39b6a37515ab124dbf164ad263950733e2a4a01edf4e66371d6a1d65bdc562899d07d636cbc67378a637ba8c1619cf7dd3b09b76c66373edbd85a058d0e5f61c6d8ac0f6589b0c1205db8ea6a1d41b1b6d3a193f71e97b9cee3931c493561b2c516de31ac5a46178d3eb5c9db284295249a0c7efef6b745e9d5e15780ed5f9a0e6bc95de9b452cbe638a957e19ad4e0bb61167c343fc835aac89c1e975782a2dce576998e291bedb0d96a7cf3e2efb944603976bda5fb41425)
(br 175
(br 169
(pk 5 26 0xd757ae21331ca2fd417d0b7b8456684de5d95c52d32ebf6d7a9cfa2336b45bf)
(br 131
(br 103
(pk 8 27 0x4aaa82b26d73f7d62aa11cb5c162bfca7295c576c9b768b2aeda294e6f8ddafa4aa3306b38fe067ffbbbc127dc34fc72e3557b8fddeebb20198cdd162f7f974c63afa5394fca691a53c53f7ee77e755e739d74e0587feb2967c15de67e29ddd7d581e29c334b95fb1bbac4922e110cf8e12b8b8c391a0d7c557b8e63e561bdf2c2b8d17cb87f0ff4a795c675072749532d9e5214e7c09d9816ba349c8163742ff0dc734e024a566330a428a73b9cfec4e816fdbbdfe5e07e9d7753b3c77c3067ded25494f3da83a971092c5b4e4af393e84f1ae39f87fde23672fe33c74660d05673030bb42db1f9fd161980f34771f46f39a2278167eab322f2eef564285fbb0c058dc3a8c879861d467fc217f95da215a49d7193f8b49f0918a53af)
(br 85
(br 99
(pk 6 22 0x5255f7ab67ceeb24ea736d9775e6f09b8dde131af3826e32ed16a54edde5e6bd2c073375248c23e386f17a32d25d92f9daf7527dab22cf)
(br 113
(pk 8 28 0x201d8dac9e35da7198c2bee0abbea8a6526146b971bf22eb3bd662c1545da87e95bad16975abe245916eba49bb0a0fcf00a2df4b320bffb059de0575809f4dbfb231bcbba719c3381993594ab3e1256fc6914f9f165e3396d4d2faa73f6b313294a4d1b7582766670198c57bf9c032cd48896a6d5bf119f46fa745952045373e757c4bca729fadde4f8e54d7027c4dbb611b2f72b5ed5074659669db7ec46f7e391eaa56d178b816b88ceb3596b54c9f445d24fc8bcf6fdb65d82467a4a131ac66ea255fb6fd5c8b467bc029f22d3c021faf)
(pk 8 28 0xa4e302d5c345dfd98d4d0681b6c06aeb58441aff7493f6354a066d626cf572cabf1b44aa953b1b760dfdb5a736d8556fa0e8c82f9c1675eb55d3694911e76355e5ad384c72960d12ce4b36b6da78d2ba235a8741e67596302c09fb074dcbbd4dd8a728f1b58198984949f151ac68d7d55ce7036f27301672ab809c849fb2b824fa142b8371abe13378e9b62c539f6e26d5aba8e7522bb39df10bbce3402961bc594f6f9398480cbc0b26fe73f576b4b875162f15fd58d5ae72da954e5404fd938288d6ff1c7b9fb4917011a88c224f729bdd52ed70502f1b84f9d75ee0a15b44deea4fb5458251963eb)))
(br 79
(pk 9 31 0xd7b58dffe132938c05a5a730a89c37114679c236d319b5af01a651902c0846ff6708b9ab51bc0acf3a0e35e34652f4e524293dd4130f0fcffb5d3d1b6f29a05dab9c2a29866dd84435af6d826fa379fe1114d934ca8cfcbee6866ab4e139916ecd5a92116f467186f45dd627169371ddec625ff918dec619816a53ec6d5d0d69c3c4b0dc1a13e73ad15d44e59da7229198c44d59d46b787d1a5304ede8af7db39f5ffe2b1491affa320f5be6ac0b739b4f75d11b39493fd9ac6de6b0d29108df41e29866a4a6d0a974294f527383cc74e72f61175d014c8fd2ed735ed5a2113eb5e0a467dd494960f27ba8278c743909ffe2c0a1202b37f1974bb4b8fa1f957183d2fff68fa72aee6346326aa9242e23719f54a9f1f52fca14f465fb59ee12631be02f80937fd599eea5d25da84d5393b8ed113c5d1bb6c29bd8a30b3e34eb2d782bac0551aa9713dff6a5ab1e898c9e2836cdf0dd9f1925ff9ac9f8d965dd70dc96eb5a8b422f746404cecf0485627056bfec9cc078d06b582c9651c039466f8281feeb513b6a1)
(pk 9 28 0x13ae56f7b04875647b22e942199a5f442baa5192ab978b3a47d8a6e09bac0b72cb89c334d5195be090789d934c9f5effc0acd47227014bfece38dd2e2f23a70e75c082fffbd9adbbcd4caa8541e42273ed39482bf71f8549488f3472defdab92d8609138ae145f8e55d65d01852839768b048280c4e8cff8dc2074e93c72050124c57fe75a7a9c8bca71c167591e68d78bbf0d47e27da8b71c9f02cee4f3f6f048b0f34417f34a5f9336cccbf17018167d86640711a55ec05a13e233ec32fc5491ba2c72e53e22990bd854badd853fb028e90075702fdc29378756f8f14e62322ff9759f7ec120597da91b1ec9cee37fe4531ca32a48dc3a5d00a125817a2378db3b94e3acd1afdcbadeae0301338b8ba145828de25a12f07466175dce45c5e641e1dff897405b6059ac2f6f9cc4542f71f9bddec3b23dddfd596f9ac4e2f53ad73e3bd5c8c776da9c9566adf4e60f258bff6014f700f1414e2f56c31ec4c8a136b078138a4fb6c1eae425491bee6cf2bb3e46c4d4a5e52da06919eb23696a745276fa847f11aae3ebadeceb136640efb80d4f54f71cd93ded4eb552909c3bfe02cae135bea5548080cfb52b13bac5283bdff7af))))
(pk 6 27 0x1d6af1b757ff8dc738d4aa3dbf1bffb6dff866b271cb9d6f836cdcafe0d8a34eaf0f16757a7c8bd485ec83772affd0495d6e292ebf6d7a9c466d)))
(pk 8 34 0x5d00678c9cdc96ba2d1cacdbf0d16a87aa0dbb5480cde0dfa99c7e6f6ed9e8392ed76da5321bd5356a901ac83cda3952e3cb510e315bd9f6af2af1d15796706db3f8a8566f13b7e1a11e70849f5ad5e5d6ec2b1c98efd23037ea5d056925837199c6337aa0f11b9dfb57a5c7b7d412af42d7bbea7010ea93fed31495c37b70eb5786bfd3245cb22af5984cdab8e3779397655f966f7e9fbd98e7d7395c521d69a0d2eefb5eb7f717b45fb)))))))))))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal hs ha) closedAll.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2.result
