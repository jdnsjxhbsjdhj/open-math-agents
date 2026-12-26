import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Kernel-checked branching certificate. The lane-parallel unit propagation checker on `Nat` bitmasks and its
soundness proof are adapted from the merged `Green14.W_3_15` certificates by Michael Siebert, to 279 cells and
17 blue terms. The reflection step (`foldM`) reverses every lane, so the equal pairs around cell 139 fold. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2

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

private def cellTable : Nat := 0x40033e00079000358000d40042a001f27d9f53eefa4003ccf9be47e1f13f2f81fa7be00199000583daf61ee7ae00153000af3d2f41ea79e0015d000c78004ec003e20020d001128008b1e077cf0bbc789dd8007b9dc76e001e4769d93c6ec40039a001fb000163aaea400400e9ba5000ef3a2e81d673cebb9c791cd3cae640018600170729c9396e41e671e001130006d38ae24002b6000dd0004f382e01c26fce1b7d000b9800611bc6ee00177000b7372dc1ba6dcdeb6c719b580052c00282000a06c9b1366d84001e2000930002e8001c1ac6acd6b546b9a9800339a869cd7b4d000658003ec0022200108689a1346d01a467e0017b0007133ace19e66cd2b35000d58007840008ccbb2d0001980086400050c9b24651918000c19063e0004c6398d32ac64003a8c5b14661898006898861e00178619858003a400138c1b050005b302c01845fe0016b000872fabe4001be00075000362f2bc4000a60004e5d9758004e1745ce000765c9712eeb817a5bcbdadc5f96d332b61b45ae000b50005e2d2b440014a00168599652ceb2400176000a8589618003bc002e8afabc5815d2c6ae400376001be569598002295855e000a25595580034c00314a9aa45515180062400382000430001b80086c00048a5a945314929aa44003b8a3a8d000e828aa214e50e000845094129ea0400166001624f93d27e9e1504ecada7500055800531384de001b700086800749344cc9aa65000e28001840008a001ec4b92d25e961304ac98a55000a32529413649e00191000e58007392448e000ec4892124a904003048fa3d0005f8003211c46c8ea3449919800674003188ba2d000a222a8a4001fa0005b000118000211043e002024390d80081c0007485a14431098000840003883a0d0002020a8210840c88a05000dc202801123fe001643f8fd2267e4002aa0017c3e8f980021c003507b9ed000c31ea7a0f83cc7d9e4460f12727816a3be001a50002c800760ec3ae0006e3a8e91da744001c0739cd000ca80023400100719c4390e11ca70400182000a6378dd800604002d86d9b4370d91be6c4000be00229001111aa6a40043e00010348d11a66840001600006338cd800898cc32c6799500110800870c831e0001b0000618a620c630c6498500015800098c02fc6097d000fb17a5e400072001fe2e8b91765c0d62de000f42d8b5800220b42ce000982c8b180042c001b05795c2c0ad80041c00392001db00024152540aa29e000650003914a520a628c559450004b800658a027c5093c2b09d1ae4e40036a0013c268998002b89825e00160258958002540034e001ac24891126484001fe001d7000fa8008240041e0001e228891164440007c4390c2308511a4240038441905000791024008e1fc478fc2507d80040c0027c3d8f5000bf800268781dc3c8ed000a180039c0036200055000fc8007f0701bc388dd0007c0da360721ac398d41d0690ea3407c19c4d8cd000a88004140035c318c419061800524001702f8bc1805d80059c000d2001c7000310b22c05a15e001a0158558004540009600205001080a2284004160003c1384d09e2605212e00056128490a6244000f82388c150450b62205c10e0015700048800668400fe000ac0f83d0821e40018a0008f000f4800198380de001bc0d8358001f8340cc1c8640e831076180420be0014f0006b05a164001a2000cc0a829056144000f6001b2098258003902408e000c60882180014400032000010011503a0e4004240d8350000a8000481805c0c82c078158000b81404c0f825000f18007a81003c0881d0007b01a0640010405815000c9012044001d40380c0800504e0202e00c328043b801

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
    ClosedState (140 - 16) 279 (0x40000108000000000000000000000000000000, 0x800000000000000000000000000000000000000) ∧
    ClosedState (140 - 17) 279 (0x40000104000000000000000000000000000000, 0x1000000000000000000000000000000000000000) ∧
    ClosedState (140 - 18) 279 (0x40000102000000000000000000000000000000, 0x2000000000000000000000000000000000000000) ∧
    ClosedState (140 - 19) 279 (0x40000101000000000000000000000000000000, 0x4000000000000000000000000000000000000000) ∧
    ClosedState (140 - 20) 279 (0x40000100800000000000000000000000000000, 0x8000000000000000000000000000000000000000) ∧
    ClosedState (140 - 21) 279 (0x40000100400000000000000000000000000000, 0x10000000000000000000000000000000000000000) :=
⟨(br 136
(br 159
(br 99
(pk 2 1 0xc395)
(br 127
(pk 4 12 0x7bb7e1af50a4f01694b9b58e6731)
(br 157
(br 167
(pk 9 30 0xb20b4fb4177d97e6d5531ad32af8a71e5929b84b2e721cd99154b84fd73b10533efed9e64f3eaf44ffe8ef1cdb36d9ce1d21f7f557c796a4d6bbb3c84a493d7afeb3a3c79da365a5cd374a09ee6d9e7ae6b3eef97fb29724f48ce8a9e75ec7137be8720b2dd98cedf8f5930d32c7cf33d8e8f1e727b7c997f4bf4fa5b20dcc67b05a6be769579324e14ce79e6ccdf32ca6dee124c4ce79d83923dbd8e22b64e6a6971d89e243d676975920b4a25d98a71ee71aebe3ce6c02b54d66d89e1d053d96bea946479dff4932ecaf57f2db469712c28dcda58eaf3f04ec670144ede26c4d678d7aba70de767f77dc21bdacbafaa72b05470b2c20dc573cec4f5f688f4fbc113fa6398796f5fdfd671273feb0e72e672ee5a934110477be658f3fd877a322a095f5b3dbc3b371ae1cc4fa7d7edbe3d9889d7a37703bdc825a1e7af06e5b29dbc6f22549157d98a4dfd09ac10a860c9e7acf2151fa6df9815135ef8e13d7f146d36eecb50291568c527d1bf7d4c3cbbb6c8aa4ce72a55f15b5dff1770f410453f3c82ef8cf69da34f69a2aa4bebbf9bf5e0a92bc34bb3c1e3853da3579d82bbfabd2e418a35dcdb3bfbbf)
(br 170
(pk 9 33 0x37ce713ebcafd719cfc1978dd33e8fbd78f43ac84ad637805096484d9a2d05e6f05a6afab2d59251c93d96f9de69313cdb3439d73b5ecab09fc3a70fe7b411a77b9661ee6c3279b100a2adedf42d37aac4c57b5d4e130659a6f2798ed9b6d3eaef84fd73e94ee7127b6cd128d724c47e4d8e75cbb4d8e4b4f3ab1dafa7cfa38734e498323f8944b13ef9ce0142592d1aecc58279a1c7f0981205f68ceb57a48f0bd96deedb4ebc63fa4a1c2756498bc9b7d6a956395d9f47f09b34ed49b6daa3cb4bc2c43396aaca76084a5b73805fb2b26cab0735655f984d69cc273cf63ef3f6ced34eab9344956c4dfb204df3d72adf75b9ae29d0eded6799ad67e726daee76695ae8826f899cf872ab5e4e8ecffe7c15664784ec53cf7391fd315726d2da31fbe7fac3b67ae87eed34d146311c8f869be3f4f072cfdf1fd1e28c02a7476d1b7a5efc4d8f47e0d696f9da52efe93241d3ad56da0a691f5fe7689e26169c89be985fa76319e8f212d2c552993c5a1fafd69bbe97318f6761f6599c8a8e9ef9cced6978c02b2feab2fad9abd020f9be7628c02b4e4f2fe1ccf758952ebd65b34ce15)
(br 121
(pk 7 32 0x798cab3f41fec1b4667ffca906af4c482496d74c3b07e38c6a7bba59abe49ce86b0fdf2f41adf31805fb2be4f491f274320fdc6cf5e5f8ec7969a7ace3065ee6d20835961f4ea3d2ec74494eaabfa7333eb9157d4eb5fd0ecd)
(br 201
(pk 6 26 0xfde834e75d8c13ebab671b53cdf38eaa13c3cce0dbb8c7f99d8e9b39c1a9f244f535675eadc6fb399bdcaf15e91774f0fdfb2dfd35e1df55fcdfcf37e74e6cd)
(pk 9 30 0x1e633da6cd89c9fbe7da9d25e31de72b1db987c736215a2a3387d773f06eb7ee0eda6ddceb29c529738d3ad387c02b1d921d7b560e9ef958a6df0f32d8e1787eb714efe6fb11cca777126fef1889f4262955453c714e740299e765eb1630c67e8af488793ef647329afe2b068fe6b65aaa828a5a5be71bdd8ee155b7925773e87efc318053d8896d8ecb1c99ec876673f7b856bfefafc9ee71ed379a0fc5314c777a2d11188963b2a5fd330050d3edc6e987d8cc767658c11ff7c63bece320dd3635dc3fdf22acb33b9c4fd27f7dc5d14eeee63e84d1b34db5eab657eab020792b6c4f2ac6f93d9d7aa6708fd64391f3cce99dbff8e27a6fc61fceb49ae74f7c76a72b2aeee15c91f49ddfacc79b79ad3c7e9b1489df6bd2fb48a9f75569ca91e4569d31fc64d89cd66f1e0a8159c0bee992434b4c38eef59b46dfab0f13df6bdcf077be5dc1f24fbf18347e6d37c762228c831d61fb25534fa3f0f2efa5b4d15bc69e27ce87efc3f13c55a7ddc4f41bfe55de9d85dceca714b69a82b84a96bd2a9f40f1dbb39b2adac4f4cb4b592a41a13676dbbb9cebd693ebc6a66d2cf4c563e8b7ec07dddc60eb492ae3a599a70c9dad357a6d0fc4dae28d3641ce80563af)))))
(pk 7 32 0x3cc7eb06135a73055f13904d6cf1187d16aab0c56b29308cb42602a932ea2a70817d8357c79305a7138d99522fe26c322cb444eb49312de79ceaa9041e7e79a9a6c63ab07e80d5a6cd62daf0df04f1fcc0a25f50f5a716ab7139658ce757c45b6aa9ad2482af1799e2bf70ae1f34c7337dce4debf))))
(br 157
(br 124
(br 204
(pk 6 21 0x1e34f051d69615aeda5fcb54dffb1d63f4aa4557a0ab6d4e4f47a1c9b1d1f9be4545c6f0f11a2f2ecebf04d7e1d69d8f1694ebc663)
(pk 9 36 0xbfce2d749f143aff278b9d66d5785794aff69a41130f2d04d8826ea149e726aff9f04d265fe533d0b4ddb665ad8ee5fe13d3852d7c1cf965864d392c3e43f8a0abfcc36d9f8dd266b478d75e33d936c0a599b4775db4906d4ea8260ba0e7f38c754f9b58396d7fa7a0f49832258eedb1fc523d3ccce87fb052ce7394c7f19a0a07a0bfa07cbbdce347b4a640f04d7f8cff687e2cd61867295ed912c7f3119f4fbe078b58c12f89b48f3ab36964bfd55ebb7f4e30ea815de75fed496c990262e930ce3a1e753b425f2918ece174149938c7e33241835eff502e02ce413682a25266aa3780c493ff65a14a4d064776f82256a4fe635397a234ea933ee6c4c6f0b8bcebb49af37f5a5a9c6e0f04ccc063185c66f9c6f0e78f5cf1ea402da096fb136ba4cfe7d483f7096c4fac0656439fd92ec74135b384948bfc5f7c17f918e966fb137d6f90ea0af1904060f479b576ce0745f367410fae6f01926da73f645df69f85df33ad381fe990793d2e29c74528bedf57b4a0a2d71bf0678738d054ba3d8eaf15fd82a02293545cde4f0ef4c079f6136fa9de6dfac3af14e772d8fe5d6b98c2e62d3b2c9e9dab))
(br 119
(br 170
(br 113
(pk 8 25 0x578f6e2d56da34e6e650ebb3b0746fce81335a805ce27c39cc41e5d766ab4df913f88e7aaafc0bfbe39d4fbe5d752f029ab7ea1d2ee65e379b1fe66879ff94cbdb2af2ff331a92fea90f763da7aacec9757ca6b2c6263d928d535479ec9abc4d50225bfaff93f2ef955997a589875a91543e5183dc14081426aff66f9ebeabbe22b0e1f1f8bb9a1db9b028139dc384d2f76632d0e702064bb9a6f04cafcd9f0aa9f89b343d6a4debb25854d2e874a7e1137321e9d5fd6a45bc4cd13cee1c3f7c9c9cd9da3)
(br 162
(pk 6 13 0x34f0e25d678490e9e267d25da455fb13f4b1f47f4e4f691dd56537cba6d2c550f43f7a46873bf43ebb2d)
(br 169
(pk 7 20 0x1c5bea0568cdf5a606fce3c18f57c57c552a788715a7f3959d81be30ed3e3cde6f8179a7da30fb4a957ca964f696ab15ffcf3068761665378d5365c8fcf0047cd4fc738d363c5186ce82d39dff8a354d3137b6c8a8fc561d16c155578dd327c7d79f3b893c722d6d312d9efaa3d1ad739834aa8157d9)
(pk 9 26 0x2bd3d9e4fcba3d65d3176e3a425599749a4cba61293c7c9709fc84b3a593b055254390f644b47af73caf5dacc986f30788e67b9f09a438f883d5abc7b69cb72685b25aa9779e43abcaa695dc9a9c12fd93e259a561599c29f8494ab38f99da4d9e3ac691a29fc3aa389d8599e60be6793ca5856fa46fdbeacd1b80ef9766ab6c4c14fbebb14fb67e95b98b4fc4ec7bd48e4b2e2fa14f8c912e4beb826c1e21f594eb3d1533d641234e268a73789aed267dff87b299b94e29dde90a6266f3eae89307e89e7bcd1237df07df52ccc48aaff20b5da95d811bc02a727b3dae756a404be87cc4d3adb34f37b1ecdc13bb1f64cf9a7490fd2356c3d6a5e63f7babd2b2df67a751e934ba6289128a7d71399faad3acbe700ee33e09b144894bbd77ca4d3b04d8d0f48d393cdbd838961f09ccffda9f9249ab04df61c6f86ea662e25d130135f12a4d0ed716ce4dfab5d8aa921e87c6ad6ed487a2aba61f4fbdfdb5))))
(br 167
(pk 9 23 0x7badc347725df273353e44dbb68d7afb12f83be59ed1fd4fb433e6497f68ccc97a27f990cec20976b6756a427e6bd68cbbfb4690cf353b04799a9ed04adc9c92b4c4f135a72ed4e4bffcd3ea43541fb1061efc7b14de7f68733826ad4b377f5a7179f7e49f479d7a376a4a682ab72492cf31fa768ee3ed6f2e8768caf1bfd90e57be9cb5c92d4beeec1ebed7abb6ab5c13f36086e3b7858ed837609fd12f3d241320fed183d4b1073321b9fa09c268ee498af42d7b09c69254c09c3a5c5a391bd6e3d883246648d39e7af75dbc6a2b498948693583aec1c9ba1cde2d3e87aa60f1bd82299be486ff7a4db43bcc3b412b6438e5072effa27b24edea5b5235324dc7f58dfe249b9489439d18c5ec92a724b783d39be99e768dda35d99c84fd86992e6d1fd4d39f6c4de3768ef67c2d0fd1312edf07a4c72252d21c4d3c3902528caf055e59bb6a4b8ed6992efe9ab02a4d566e070257adfd713fea7d17)
(br 131
(pk 6 14 0x92d53e49fb2787cf67d810745cd57d898ddae4f1cb4fbf64d38dd8c6fd92d0ff9bcf8941aaab6cf3022d1593e2f5e355660fd7a08d426921d97)
(br 179
(pk 9 31 0x5a8753468a57a0c16a71a994eaf5b1159d3cc8abefb37fc7d7ef7c4e3990ec6bb99c39df276f471a7e78e331aee0d57b52fb2ddf86e1bb4e9392798deed7a1b9e677f61e8d4c963138d5d441c4ca7013bb5b369da41c721cafd1cf4e16e495409eadfe2ff0244fcda37dc3925fd1cd8df43f5f63b0fd4f3d9f46fbf3e0dc924ef31dcea3916af5ae977f5a6ee6ad6e294e84f971d8b5fd69df13f073f6cf88d922d29c5273b18e75f98cbf8d13ae8d1a7be71a9f525d4b56f1b0ede6b90cc6373113c8399c27f9bfa976bb4a3df521ef827f3fb10cc7773498cdf299aac6e757aeee078933c6b12fac4e5d98c4d8d1304f5360e539ce9f1defbea1db1be8e6468a777636f8c1739685fb3a4fb1df8101dea89ddc731c89d2e9fe6096826bb766ac990fae43baa781fa910dd30c9bca713e74bb1cdc65a6d4a752e6ffe81312fab327a4eedaa6a047f4c70f3e31fd4522ee5387cfdbd0c70ebbb9c5a62d7fc52719cf5e2e8dfa916bd83a4f6a9bd3a6a5d14e0e13c4d7fab349afe8b5bf77c9d2781949c39755e6f3ab524b08739bbd18024b7d17)
(br 202
(pk 7 26 0x1aa259c9ce5367a751ad49c6d7011d93a6f538ded74f8f433f32ee9f170963ed1d7872ab1b87a8701fb7d48f278fc4ad1a4d38c3e1d4319cb455968f69e2585c3a9d65b4f839a43b4f696d4aac3d168a4a7630e6fe97)
(br 216
(pk 6 24 0x99bdaec6ab16a7da4f6412b3fb1546627ce856708fd9c569e1d7663b2d31553a548f2ff835aa69c792a63ca767a7d5fdf0c67e2e4f8fd78730e1fff5f5)
(br 163
(pk 4 7 0x57fd9593b0e737c98d9e67)
(br 162
(pk 7 24 0x970354da7bfa5c0d738325fd757f1e6afc9c6437f53a758135dca6d5d30f4fa2dfb1bcaa1beeef331149f45a971dc6a2514bfa9dd3bec7929975e31a8b8795ed3cf801bf9daaf6a71e969636d7e1755d4d439773f678b4bafea74765fb4e3c86f56cf4e8780f6b3e7d14a78bb469c8f89ed5398a4bb929769d3ed2af2b)
(br 173
(pk 7 27 0x79c670eb67ab5da7473cf74c768f276fce7348e8767e07cfa78e70c8ce5f96812f91dd584ede3703e4d03da9392aafacfcbf67f991faf242d30f4368c5fa7ea9564fc1c3f38d1243555ce6db5eecf093f491ed3be1fb569b46f96f8943c733e691154f53bb878d6eb33d8aad29f0a77c8f3dc5f4e99fec6963f03cb53c7c0f17)
(br 90
(pk 7 22 0x768fc4b5da25aa348278d9fb69d29c0979d66ab0799daa627b1fa4b53b51a4137efcbff18739e1e8ab6a605d5678b54e33f98abdf0f1e36b3ff51af4c3b5abeb0e24b7daad276b51389493b67b0dd9d3e2d23da40ddc24d493eaaeb36a561f)
(pk 9 32 0x78c17658e59cc5a80b5c690b8ee251587d2687a291adf9ed3cfc0f2d7c97f2d87e1c84beafe83c87a46e6737a34f59cc33b51f5ce9e33cb8873eb53f073b5d26739817c3e973d63ca35e30ea989f6aab499cd2edb1b31c9cef91fddcbbf984f6729074bb9a6ac567aca77cafda9cc346baf2478eeed2876b8bb469cc6ed4d396c56268bbb51d1aa7c774b90d12e734a9dd36b85adf25fdc0a6b977349bc3dae0e3def8d4cb3841320ed23cddc043a9d0340979ef8ce5633ba6ff94e5cbbbcdbedb3f15b983a53aafb9c6b7e55c38ce2e9e29ff4967d4df1ce7da914eee9e7d7e57e0dda9cc56bb312ee1c4a9ea4f48376a3f47907afd26f30d034e72e9bc3d29c79025dc674f6f9f811226cee98ade31f87a1e768a4720480b52935fa78bea80f1dc903d9f3cbf0561d92fb4bead48f27ff3c8b3af8a4860d39cd29d679239e5cd24b0f80b7c703cbbfe0acce39adf49afd983d3a3169dae970fbc62546bbc915d59a739d74671e897dfbf139a61d3c3178c8aa7982fad5fd8f)))))))))))
(br 109
(br 167
(br 170
(pk 7 17 0x99ed9f1ad2dfd658761db9b2c7b410f627bed2f76ad191a2e234ed96f3298a3497d7f7a60b36baf43a0d69a53338678dfa817dfb5965a4794d7ab24f1059ce497f93fe609ac13add7f9f41537)
(br 54
(pk 6 17 0x3e8adb69f0b7098feab99ce64bc1f4d5fcce9709b2cd78d1d8ddec8909baa65aee6721e053078b3157305aa4b0ea1da946aff1d8b64d68d3ca7)
(br 94
(pk 7 16 0x6a97e0ee36245b33216da93973055a53c3b399063b99c7255234b5b6c711afabd29c5ad25d6b874b62609c5b35c4c68d4dc1dcccf52c89fc10aaf7b52dac269ce415a96538cc975ee62cf130dd573904f6c5b2b63c9)
(pk 9 33 0x4b9059ee9874cf1f255e2d65c943bfa3b99d3d0e8a5aa418b6bf4fadb68cf3131ad660992d0569639aa57c9116b89d8380d5bb4b1c15894f1c8d48d07b521472e3ce828b53da493fd2ee0612cce8300cbf5a6c8d70713fa6e67388f8d6a97707b966724b52361c1560e5fa82b4b1d3df26aef8264b1cdfc6af3448b2c0a898d68c8fb1523588e79eaf39d8f24ec14888790c1387834863fabd8ff752df8241be755a31cde86297d51124a6718225939882af92206be9125a0f35b732d67fc35ef12188c18939cfad655224e4890a8779f24273eed927466e09d64b6d182a6e1d1d87aea59a872fafea7d574f4a713cd67d5fdfd8d168531555e3b068c16a8768c82cf37225f5c6ba9622635cc8e47ac79227b9d7cd509ecee99a8fbbe3f43903591dabe53b9bdde65611a264b08eaa7c4ecb732149cb5c8d2d638b83b68dff27b6e49af2edf24d5d9e0336c1a54b29a3da5b46df3eab30ea5d043fc14d52583b6a1d899267a2929c9244fabfc4b1e713d0513b463ce3bd56fba6e64939bf))))
(br 179
(pk 8 25 0x735f2e729e2707726c6b7ebea46dfc5bbd2372dec5217b99236ff3199c20e6acbc3318b663290a40809bd1333c9ebcc2f09af4e0727538a7c1c1e5b1c8e68d4f37ca4b48d871aeb67d139b87f14aae752eabc4efc11b8e50faa17475d71122f2f1a3ed7cb613a5cb675048ba9f0b8bc7dfc11f61c8d55c2faa2fd1d98d3e1733d79126e4423d4daa377b30453af5f8bac644cb89d571ef5c292d43fed21d775eb574600389ddd5743a7c61255dacaf896397f0eb631c7f8c557fc1189b9139657aaefe8359c679bf32311b9c9269692699f1a2eeb66e449e4133921d2a30efc0e1db382d936bf5c3ae24a446adafc1a44899ef96d25fb51388d877ed37da44e3fdd4b0127d4f8f413631d6ce49a6763bf6a24e75f84cb5e6e642d393468917aec9)
(pk 9 30 0x41c3c1a311fa8d679862b7c90cd43b5e4b911483c0f9660ebaf7c73abc762d13aadaecf6961d78eee11a0f6b378c820f0d71906e6f18dda5a7d7b5d8ef97bddc791776abf7d5962d7bbe4772e27b9c561f61c912ebbafcf58b5a30e9fa2efe89e33d3dd37f44f0dbb9d48d2d415a5afed711a709f5f29d0bd7b3d7f697ff23deb39c13371587d86c6639d6cb7ca5d7f6bb0c722b3998c1da7b2c5abfb5d2ef9bbde8d5243e6feb95e6e7585c0b883d582e9273bb8b43c939ed74f017f59cbf0bb7dae6711b27e404a96d2ce17f5960ef7d2474eb5fc3e97030ce3ebfafc9e319768d96fe8767cadc178d43d860f4f2049d4a77b9298c33b7c0f0e957be9e0331d7977adc370cc486a638902972bf7fa49f07c17df9aa498c178193c033979e7a25a4ea738ebae356a8bae8bf7c817c796f8e4e67cb5078071be7c388d3e8ee3c47ffebd5f115e98c0757)))
(br 162
(pk 0 0 0x0)
(br 94
(br 169
(pk 9 24 0x579a839bfb4bbbaae6055dc4107a75a69fdd9772d157770174d0520b48b4ba9f69a1fe969d418c407543920d571f2fe62cf9715fbba7d64265b4e852cfa5b1f8fed70bb4e037f0f8b474e234e7eb3774faae893a63a1f155567d3b0343ae2df399a7696cf694148320afd4e87cd473350faafa68d65c6a1cefbe81f565dc153bc1d3c16aeeffa5e7c4f355e0beb1c96c822de2bb1cfbcdb01855ae168071aef4782ad73699da74ef25bf6b6d892663565d9f6af240b5897983d65ae41578ec4be38c71d94eb7cfc57da8ec04e33ce319f22fa4d226f96ba62703eac0fdbf59b1593b8d4719db55f25656757026d5f43ff603fd377c3565c4d66b8fba6d4bed245d07f7cb41fd2c3fab027f38b49eab5fa16835f4df970e9be075f51efb67a64a6932e855ab27a75a6abcec5fa0ea5ceda6aac2f9fc3)
(br 179
(pk 9 26 0xcf35c98a5f60eae96dc4e25a3ba48737b96bec03a752e1eaf03d8862013f6a24d4c66677f57aafd3eb9ae7ce766235c78e61eaf11668c6ec4e575e7330be0d4b8fd839c2f74784c8389f41d8b34ead512da913889c8c5ae026e7845b6a39019070e5da46dfc0301d5e02498789c6a53ab725b077d986c5f49d09da94effabe8d08813eabc7d17d5cc3299ae24319f13b7d86fb478265ad769fbc1f8ec1e12e5c4e7d2ae16e9709bbce935763b12f8ee12dda0425aaf3a12cfe3eea49f71a78054e579ce02fd130c8174f7d571138d2e390f92ce77a1aef89635bbe6803a71c9577694ed49ac4e7d6b9cf073887df3139cc264b2d338ce2763ba7a934e77bb355e27d5ce3fd4fd664e8053ce7f50e34f2d006f9f7c155963379efbe8a7971f8a70d6a4d34c49616ff46a974f0b6ec6afef135de7ee65e69eee67d60671ebc3c276af6a4067a396ab35ae3fb8aecd494ed71fd769ec99a9a7f39fc317)
(pk 9 30 0xe989cb6f9478d2c346f5ebf9a71d38c68bf6acab2918fd4041dcd00e0e2d38b5417078ab91271ad5868d71c3b9723e749eabf6c7d0eeac26174b99e2469cfbc4b69d638df4b3cc2e7e05dae692ecdcf1da3b1d0157d65b6c1feef39895fa4aac15a59a7414740adfc44ab370127e719734e3f0b8100b4f9a5fd9b9e4b015620bf16696a78e12e2a8285c62ab9e4069e8be54b2d303dc23f34f2ed2c1932c7455077e46b3acf66d662bc263bd66769d32d7d4e26eab8cf57d665d1fbebe639d9cfaea808d737ec07957bfa7a4d41425f4d16653aaa711732f029a7cf5ddf20559c556387ffa016b856db6baac5b1e032beffa4d1a0cad3313fe2e66f998e017fdee3675f0edce9715b34cc9318e7b342ef5876c9abf4839d960456971706be43e75beccd0aaac3d2d9051a8f3f07e93fc0e05f0fd2589cd60cde7557d2e8ba35f6130b5aa62d2db4684c26a24b68f79fd4cd0a905d4f3310b82f5f35deb478b72c060bcb9db4b7f4660d1fbe4ce3ec691a176b0e8d54d9e6a855f5e23345d1a0a87e73be4a60556d22b1fc3d713e94b188b53ed569c2e722d8c625566f863e9ac699739b10b66ff617ef)))
(pk 9 26 0x77aaedb1ca7de60a8a5f2ab38876bb4985f0e1cb1778c43462459eaf2bead57148ab9de9c627d6359e3a9679feb2184d26a4ca7784268765aabf33c2871101a4d3121eed56cf1dc2a78dce490702aed12c4187e67b699df1b243bd181549220ed065a713962abb6c0ad5826b20aaae76904adfbc70f1264e6d1c3977d2cbbb884bfa335696ab1ae924d99f1cc77a727d56521d8e8976af955b4ef3132e61d697f524b46d392cf325cef7cfb1693d665db1bbabe20dcd3a1f24b52eb6c2d9f35d713b6d3ebfc83a7a223bb0289aae31df3bd5749b6c3edf6b889c8e3498715f2557ab07c149b2ddfb4ed20ec0ac1c85f13aac151d1e70e4b0c649c65de11f9da27d509ca41f1d9cced47a7a258ee27148c4e5aee2abe8cbb2ebc235d89c23f06a255718d584d1b42af3929e877bed52ee26d19fcf093bae8767b7c3ad22d183e27655f52c4e38cbb068755910ecfc1d914fcf49677f2adbeabb6c0652492587eed20fa74f24c5adf57c9e1f0e8aff79daace35ef36da7c8f133b4839cc5d2594efa099f5aa92cf21f464e9f83bc43fd38b4da9c65ce2621aab14e499d9f4faebf7c3b4fa62259ce3dc5f6d55dc3))))))
(br 119
(pk 5 17 0xafcd6daaabfacb5c3e8f1b863cdab336be0f398fda4debf)
(br 137
(br 188
(pk 4 12 0x1f245080d4a0f0ba1c6ec37116aee3f)
(br 169
(pk 9 31 0x49311391a4492fa1c88b99a6bb4929913c4e260feefde737c0902d4964c526febb189685bf69d0e47c73f9076b325f0c93ee7ca95be1f27b0c1557cf6d1a5c090e9f6fa39c92975c223063cb4af3505446b2c31ca49f4fc3b6c874d61cbba7a927dd3c5977317983fa349bacdaf30febc83a2d760d4797771619ad1664b73bc1cc31f20cb48f68fdc7bcfd91dc499f31225dcc45e68cd1b6837f69be3bf92c83445f3b871cb46df71730123b49a35123f7ed1fce68f38c3eb9a35d8fe1d0fa74a71dc1511bfc52381cec5a5df98a472d18eedbadc0e9695fc5643ed29d7c9cdbe4e31479cdf23f5956ec37114a4bc2f77b388d43be364e2777b9f71627f8cc762f97d0fd2583983c5b7cbbea8960f11bf685ebfa1c23f70ff0d3ba75b3482df71d4787b8f6a52e18c488440be4c647b98e727836c8b63b5f789c43a41d16630985e7dd3a1)
(pk 8 28 0x1ae7d7d9d49f9217011cd8a5c7f777da4cfbcb0bb5d0ebf9521d0f227a2f623f8f077e4f70685da70127d9348fdcd8647f134e77be012d02e028b3ad6eaf3ef54c53a266b87b02d731d93fec45a9f71057cc16a3f89bee68b5dd3e63272bd0ebfb3dc47e62023b3706e8b578ef7c6a69decb6932184c069f63905870bfb98f760ec931f0c5debc7e9e2bda47fbf2e0b5ec7c460bf131d28fa1dc52fb235949555f245e398d772cb983e9baee22abacb49cf7d8e133063cc3399aa6ef1aee634ecb86a1df763be57a4f458fb5c45cf8ec6ebbb8969c5be736ab0cc6bb8a44a1f275d92669c76fa75b69254bcd88fdbc45cdf31ac81420833ff9495dda77ed49bfe8957c6ee65e301a7c43a45a0547d866357a1d4cc3590f)))
(br 131
(pk 7 36 0x632fb35c2ffe62b1359f73cdaaf5aa7e970f409d4d6592744a7d56621dc2a377b1af6488b3ee866390feeb67d969be9e67d7cdf3b2c919f6c67e40a878a62d1f84c6e62bbb5f8a4abcf7478dd8e9f055f60287be3bd8ff0c559162fbe6707abe4f7113a7c2f579c8d71699cc405ed5ef913a7c1e923e63)
(br 181
(pk 6 21 0x257e70d9e92e27d5592ab6618e85395f71c59f2a824ac7b4aee3db0ccc7ec64e6015beaf59)
(br 198
(pk 8 33 0x3e6cbeda723ced2e591d7991e3e21eca786a5557c6c92d1dda2486fd965487dbf213aa5d5f5334d030ee159e213e9afb8f642e65fca859479c253566e124c8e9ff3e8a69ebb016a4334ed343641b9873faa1bf658c7e52a105a80a3c36954b8f75e01c4a76b2c262dfb7f57a3b33b3e94f957af4f6591dc9a25354a93da3732bfc26672bdcc5adec644649295a742bfced2bdf4de030db3d2a1f118ded4262d6310a3ca592fea1dee73b2d9e675fca929abe8568eee55c6fb24f68df6bb2c9647c4b47a95eefa90df27b126ae4f3db4ef70138426d46b770db3efc2f0bbabdfaee0a99df284b3fd3988cc6db4bb19d20f1f805)
(br 188
(pk 7 25 0x8d1d9aa49a6eecf36a7b46f90e92516d21d7ca96bdfd0e54dbc8bd39885c9d45f992614f9d213a109c5392766fd79071abe40d91efec237619b7da70e8947be22b2a4e653355dabcd3c2becda37572eeaf7ca5cdb5669591f078fd8601415)
(br 169
(br 183
(pk 1 0 0xd)
(br 127
(pk 6 15 0xfe184ec63301a5df26d00d9ed3989bcf6d70c3aa52188cc61b29a5c996a904de0158cf1)
(br 167
(pk 7 17 0x57ad8367676a4c3b2d9120d24da112124adb7cd51139ba6362585f4ed1926116a3252f904de0d2fd7b6fbe8b6bfde6731cb5484ed108bfd4469db19f5798966d491cfdaec79a34adce5ae76b54c63bc18af497b1d9068d3e98c5b8f639df0e4f69e9124b998342c45b46aeda34987)
(pk 9 25 0x224e11d8d81b7b31930b9e603f609eb30f9cde63846e1c1b49a112436c42e871794a061ce1c79d12de23c9d2a8db4beb56a8bf8e1d3d285b6a70c38536bff6965fe5c6a3e1b2fe3a398183ade49379d6036a96990a24f6937092fd697a46b167b60ed521a521e480c2e6f6052d369dde76d36928c7641a78f669d267d5a62af4e5b4baedf6f924c5c8962049e37d072fa2f34f269413e956d2669dcc0cde3baf2bdbe1b1be4d7c21df4e744aac36366426b8b63960d5604c58f6c41b7690d28722e3ea95ccbcf4e497cb98a54f031170ed380cc748bffd816a012d512deafb57ea330f66216e1cf5a3c069d7fc8876090bd5f52a79e14387c8757dbc76799990ed3afa79b118ddc907d5882fd190d6a1f2101fb1269dafa57df5bd85c4b1c8bce53b549ebb6b90876de3649379f4bfa743af6768f6725fc961f1bf57e6c91e0e5f5f23b3b4daaad95d9c297315580c876f63))))
(br 121
(pk 0 0 0x0)
(br 175
(pk 0 0 0x0)
(br 183
(pk 0 0 0x0)
(br 171
(pk 7 32 0x43e206b56f0e5ce7aca96da65391efa42fb9b43e3b6aa37f8a17c95ee63995aec8b2bebbb7d913c43e35b83e4f39aedaab32afa4c567cd97152a9d5cabb7d673c6e9f6d9575ddee13168dcc586cf37810bcc69719805)
(br 124
(pk 2 1 0x1d71)
(br 170
(pk 1 0 0x1)
(br 163
(pk 7 23 0x3e94e3bd3a11110824bbe7a247d871ec845cc623defe40bd0c28844e04a1d0b7757129ccdf1f48ddf2ca10bb191bdfc21df39958a5b3c8a98ce7e213c7b7d117c967ecf353ab84f768f31952cf3980d2e04df00bda4a5ce76794c991bb193998de7ee414faac46af)
(pk 9 41 0xaf959d9eb8f423920eadd1a733e8774e0dc9896f97db3d5e8b019be3ebb1a74eaaa5b5dabecc90bc230f572aec61e6df35b3ca95dc87c517a73998d5ec65f6235dbe43faef70983c3a77d6fb7cd924938e4bbcba743b1cb19275c8ff763273358955bb46855e7d09c2a7c6edb21c7756622d2ae2e2c94c497fecb1aab570e6fe250bb2c3c2c61b29ec96df41c93c77673caf1d32f7c83b191bb460efe5be41c6ec6436f623c3925ddcb325553eb075fe306aac794d8cbb8b89f5e678fb558c8dd5f6a55c8faf031190e637303e43b2bfcc6af35398dc46c67dc560fab66b6b8a47f14b7d44b799e6c6bf91b24f642bfce674c839c8870b574f9ce20d4cc1cf655c438d29b3da35b3e8963920f962b10ae68d595dca62e2363d5fee231bf1098b5bc1137fe5a727aac3e636788d5e737b988b426374b9be3c08d47bb22a9cdc47b3987524ac266287169bed5bfaacdf5790c76e2548b4fa9d559048aafe1d4f119571f39cd3e785cc6534bbdc6e85a5)))))))))))))))))
(br 130
(br 165
(pk 0 0 0x0)
(br 135
(pk 2 1 0x1b66f)
(br 134
(pk 8 37 0x2ac27bb4781e1524c0b1c7f0dffd11d02b52649efb04c159d658d68631da873b14985c86bd02b8e035fc0b323379d68ac8fc41e205425174d9bc9c857b38a640aa784f960189c08e873e9d72fdc5aed2fb21a280ca4017b67105e32892ce422b2d59a767cd64f5da7412d57d8944b359dbc5e3385e6d46bae17590193ece9357c99219947235d2456f31611beae3b03b57875c86c3e3303ad59662b95280cce8f1d8e485c53e8719a5d0a67856541d0151d8f5967b88fd96a55c8cd8e39691d8dd160287df)
(br 125
(pk 0 0 0x0)
(br 169
(pk 0 0 0x0)
(br 113
(pk 0 0 0x0)
(br 109
(pk 0 0 0x0)
(br 164
(pk 0 0 0x0)
(br 171
(pk 0 0 0x0)
(br 127
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 131
(br 157
(pk 9 36 0x261dcf1dc9ec72b7194393fa8dadc77df19907494cf70a25e6c44e2b299d5ec6784ceb3a8a456257da4eb7114fb81cc1db3198e6aaf9c26509b7d2de88c75c268f362d61aa8b294cd6137b40ca7e3f5cebb63d102fa2a70e411eccf2e43c5013933a8051fb689278ad649fa24320fbe3b8a4f61c747550ebb208452e03146a8f05f009197f5ddc24b9281219d0e89158efbfe61101798275beb8cfa28aaa9744a029f6300acb2cd88a9ce4fc98349e2589409448ad1eff9d4e179a5dae3ce1e6d5f149ac82f502763b1a6ca7b2890bc673f128fe133d5aaaf93f0e1fbdbcccbb70273e71812d493d8efb5dd9ed735d3f44d640e291c9ed209ea7b455b0c73d76227ad5506b7c5527a7596455951ad406973fe5647c4822d58e0323339753e251dc52631ac52d9ea756bb6e0215146ca6cb63f835d335a5de64f208a405)
(br 101
(pk 5 15 0xe73f679d481cdfe27b5b743bcc6e0f3196d64f1d1)
(br 121
(pk 8 29 0x626b166327b7ca96dc13e21e8c6ad946e292ea7cc767af0452de33145b6c1f8a4bb1d5641679192ef59187ee398f7a6b18e47562ae28743e7609aa46393f10adeaf1e25e322d8b2863c5ce0f95403e5cfd2ea34d68b7fdb6a531cde7c63af4c782c52fd0d83441834e1970999c8203bf827e2974f195c53e0378cce972a54c232b0aff1759aef98f1f440e94c47441ddf218ee296dcc6bd15974ce0347a7c6e2f194d475b4ce7279096960f09f8afe5d3a8dd3edfc70bcce11c57844af30129c77bb8ca81cdf22c1dab1547f0bd3a1b6587d2eca75298ee2578481de6dbad827495e60485b94e5b4b8a71da9064793a8eedfe262029158ef5)
(pk 8 28 0xca3138afe40e4311df3f02f08ca0e9f8ecf5318f9041e5b00ab2dba88dd1e112ca4406a549b5426049d3e22b7c565480d5f5dcc4091809ea8881e23dac6db8cb44adcca45bdaf08128f2a4ea0331b201aacdc655b00b8e1973cc60f2d8056dd451ed61f98928a53f69f98810febe8f2783cea933acb601565446fb6195471d9f2e2894c046a8f22008faca5baeea356e21e9e16daa454d6f15833acca2515abedf9b060d135159d68b6396d8332edc392e09aa4bbb7c9b6a632a4f5026dd97844a2f38916ab37c4c6cde31dcab7aafe4f338f5b1478cf771964cf6e3a6c81d2e4108cf98c2ff3))))
(pk 0 0 0x0)))))))))))))
(br 127
(br 165
(pk 8 31 0x132fc0a94c5e7ccb217db39b4ac3391a0c13328e83a65b383da4d5f2fb5f94d1e6d019700e940fe9fbf5dad82a253138d1e44ba8952a5d24c4cef9149d4da8f38dec33a4856ec7f12b6ce762d7299eb14afc066d424fedc045d82423673519c748a803a7d89c67cf1e38c5c05bc7c6785c3c424639691f3b3b5619f37e03e834f9c2c36df3cd733a5cac0c657ac04634ae60badf9e41c3d3dbc28913e3ce179808acca62fa097676f732aa46f9529528f299c27d61c5c6407c5c4637e796f19319c3696f9c37e325bbf0ccd290965f31a74871c8619f190180abba1c2103c4c2b9)
(br 134
(pk 8 27 0x1338a8b8ec524f33a34a9798f233650cc7b0accc33c73699c5bd38b47d83c828f21019de930e580fd76d905fd4e985a65f3c43df938b6861ec2a0b89dc8c2054cdbc3108e7f3db68f068750a11b793c6bbddcaed0e42391692816e788de1528a3d7927f48be461b438b576567f611c5897230e815bb0186c4cc72733f498524764f29a7cde436a03a2ecada64251e6d27b18f7860744c2b99d9639169ec823b0832e4a67c78f83eac30b712dbefdec465b13932cf4f907129b4a68f7984aede23d82b92ddbc74da262a99cb608c74557b7d8e4cbbd7844e97e2d39845ad72f5a4c2f333b1d94bd768bd6393cc23a2e047ae850745cc705c8c1e2609946ca8d3094c61e2bf6a678b4ed36b197669923e5da1e5f)
(br 135
(pk 0 0 0x0)
(br 164
(pk 0 0 0x0)
(br 114
(pk 0 0 0x0)
(br 132
(br 171
(pk 4 7 0x25f2f9153872feba7d9e7d21)
(br 159
(pk 8 28 0x12e21c2a4bb78e5ab698c43c79b53107a3426fce85304cf6b3fe0565c72a91c565dce6ba2a0f39ee119e4a9e89c3e7633df64c89da8eda76333d04a63f97402a3f65cd660a1df6462769d0e460a94beecc6ccda73becc16d369f5c6ba5c8fe708a4a0988470a0a5fd713a148c2f530f21e54c8a810dbae877d92f1620db7857d6627d0f06b6f7d64675a483e34c654c51b724a76f113852e9e83cc60ab6e3bbc62769f3c050a3f846fa1fb12659d9cf97c0573d2e0f6dbcce729845c533beb4391eb834c4da636d31d8e99e183ae07c2a7adba35e6d51b3384821114b55b7cf359ab98d7b69265f7d01313d47f0e9584547ab7b2f93c8c825367952f36d9b47f3187f1c33e5da8c7ea35d33051e768a4eb54d6d3439bcf544808f2537ce1533)
(pk 9 36 0x350a88439b542bd88bc28d1dd248220b19766e99aa4889d86c3bb18fe0f615cbb6e42225f6b999c7f1dd273c0a8ee3f9ace1633ae4671bf8c6e71ec098874f51eccd3ede17884453d6d34e9cefa3b94e026d1fd3e8714a4afe1b1d854c50a54875f61db18e5a73d62c2367d28c43c35c7ade1bd8ccba2d1a62e64ed017f45574da97b3d4361d6dcdafb69d24b63f9f4e75fc1e70f93d108f88297dbe78fd7666defef0a14f56f3169c106451e622797305f4054ac65f6104ba0aa4a7dae5b1dc763ca3c45a8c7fdbdcc41cf01b9f8cb4e632ea57dbd8974174dff1e58c8354a8f73955199c68f42c693e1e4621632a5c6294c3891521beb2ef31998c062b3d59ede6b8e042fb763ce5df58d665e7a5d0a461b7b3d5e1632538ec3a0201c74598dbcc5f6dbb4e0f29a7997d9e711db6e379138c5d394e9051229730113a15a743b1c3b9239b139c3a1d9fc33cad0a9e9ce0c87a896dc771fc729262c76f2332fbd442c69f5283ca75f)))
(br 157
(pk 0 0 0x0)
(br 138
(br 124
(pk 3 2 0x35c74bf7d)
(br 169
(br 167
(pk 6 15 0x5714a90aae8270a5b2148c727b4da7b756e0eaf65e22d535c09ee4832271cb54ba3ba359e366220aa2a1edd868d0f5aa13217d8e4773dacf054c1119f)
(br 161
(pk 7 31 0x19e860f61b5af44b2647dcb1adf22f10f6e3dea5bca70fd5ea2dd78e897d888fb244e42152863b22a3f93297b69855bd29eb852cf61518ede77383d7d90d8222a3d7160ff20bc21f689c7828be759ce60918dee637c686a9709b6994c84157cea5cf9f1cfc549f299041aa5216381)
(pk 9 35 0x27c7b4bcca738b352f6924f69c93f86538f7b645b1c4c6fdb8de84563b8f65b0f8b62b1da5da9498510f52c77b4e8a4e711a4d67aff2643e7b596d48b378e99e40e7f1b45b9f390ac862a41e336f4ea4a7cc7cf6b27f9cc3ac3db1a8df8e739063bb3cc33fedccf4299ebfc773ae2c3b7a1740c2a3e5b4f9357b9785d7ac8ab52db4ba24e73ac678fde8eec339b2856875c27f5d2cc7d3d057aebbcb2999e423f6f4d7736d8ee0c89c2644359f075b4039ce3f409ae019ed768b1f35c8c265d4ffd8cabd02a2ecbc2692032168ca7fc58aca72ffb66d908325a6978cc5673a0c77117dbe856f0a2b35a7c2b4bc6d92971b3215743fe963bbd82a49fb67eb92f270f4853ad3e844405aa179f6941bc83219ac7f2da5e655d7db6ea500e738ee39114fe7c688b3adbc4595cf89c848b3909fae440397916fa4135bc21d9af6c979d61544bed82528264fbd95beb069ccd61fac1e7a143d89ae8f62f07395bdaa4fa00c4c462c60f84d79793e8520a06549bce3b10435122b6f03e73146739d62bbd6db293e04379cac7ac5b3c1937a7c1a3ad9ee71eb2f351edf20d0eb3de33f4cb4bd4a81ccf3c13ecbaca61919ae06b5a94b615cbd3ed23b85c717)))
(pk 9 39 0x1b4f0cd479d71fca939d7a975552f3e9a936d888a1d247bd733d6c17d194b31ca5c7fc76536915ea43207018ec46334f87ab139b5db736952030abe467679eb1e4e736952650ceba1b54d3d60ff20a7485ff0738d2b209c56f47f20ce74ecfa741ae2a3f8e45dbd4bd599c646119e65c237d099976ac14046d5ecdabd3ce38ce39deb1fe411e7a2a5497a6d6089f971f71c82cf4142667306ff143538dce1c3a21f3d3b861abd8ade30d9144cbd731cded111a9fcbd0f20c3a866388c83658893edf978c97bf8edc0ee99049f2b799825eb9a1ccecf1ed83e18763cbd4787586f9af80c09e3a7d0e0347a5cda3b119a8064185c565b3adcc7c81c20a3f8e7d599212bd384835fc1a0c8750e6d21a3d15ea4399f158e66de31c060f2074b333bec46569d47be46f33328fe9e01678e3fa439e7d29143e3b357c90c46bd52a7d4c35e3a35e6549c24541520bec06532070e9eac35285d5f69278171)))
(pk 0 0 0x0)))))))))
(br 124
(br 134
(pk 0 0 0x0)
(br 99
(pk 8 41 0xe28ebd6daaa7320709a17afc7f12d1260a8a5e07b2f129c2030779f6d39be807470fa1784d0a8eaa8aeb711dac0908fb6c4853ec588e0f2d0da8e2fd1ca4038470f1faaddf3beafebb50a40e2588ed68911d8a5e3b88f160d32b08619f7daaae9b2d7ab939b7cce2932ac83c268b31c6411c3a1796dda976d8079f068e28e5223e32259ad129b09a8a5e6512a983f6ed5bbfa8b398fefb5fb07ae3737c569da4ea335585c1557bdd1e0263)
(br 108
(pk 7 35 0x8e7d9d6c75c90398a38777d00e309288e067c538bcbb854484d5b8dcdf152f1c51d26752931e5c0ea3afd2ef339903b1e2c5fa39d54a6225458f0e68eca6b4382747d719aac1557bdc2e6365f)
(br 170
(pk 5 23 0x3e9cd96616b99dff4598c547298e2d73598a3d1f1de6333aaac1557bdc561765f01)
(br 138
(pk 7 29 0x21847a214b0a3df85226238bc47bb14e4a23b5a2d1f1536854988fae6db2bcc1e37378cd0eab0555ef710ece8b12aac3a2b555e30d9275ecb7bae5b62747a284ae6d71f6ef94e51731)
(br 131
(br 114
(pk 6 26 0xf307bfe3c9823f8ee75372ebec06cbe9747a943a49d78af9564b2c5be72dc8c59675b7c0921a5deebb83d4a8b56eb91725f88b2c6bf8ace72183caf62c7208dd167e56e2f)
(br 110
(pk 9 26 0x1fb0e0ce5f09a3193aee5dd118dd4bab92bc9479e5ff7053ee09176a526622b1294ef774d96bbfdb8a2572a2d467cb1b6d26afd59b67ce0d64191fa2edd5b744eb3698a4c82e700cc48fd1387da871fb69b7deebba7526cbabc721c676f98d838bb2df2bbafe62935caadac57fdb6c4e1339d2ec1c782731d2627759ac9dfb12981d8357c8356533aa5cdc1731f69ae5c46554a3cd6afac94d2e1e31975f62f1041b20a148d9b446098a7fedf6719eee3cb4fc4f36271370c6cbf3844ea76cea5db69b1b7c197d9122f3682fa2ab1bfb8c6f7cbe79869765dfb832a2bbbc67de5f1710715841fdc5c6e6b531943cfc4bfcb817f7384797fc2f57ce38e65829ac9762454dfaa85797c6f9640e025a90b98da7f90cedf65cbaee71738ac4640ef901abe3f0f03cf763b90a81e2764cad97d5e40e97478f2fb0e8c646b91dda75dca7e5)
(br 90
(pk 9 33 0x31813f11fb18a5bf8f44a2ca5394c1bb1fbb06754f90de10a8a2c653bf04da135db066090f6c4a9335acbcd36875790e3cd9c772aa25a884c7f4e8ee1db91e58ed3a2c79b1bdecc7bc265710f3b201ebd16650d952bba755529cfc9b413e4acb24e2be6d4d5f56e60cf330968c9825e0b183dc55ba7cd4edcd8fceb57d8e6e0e74375995e357c4f84e251ba7ffea50787bc47e3cbc6c638e5959e7833dd4d7215ab12dc19e7ebc676dd919cddef0e4fb044b799c2a2236321eaae994c260a9059797cb9e55548a87a19654676bf69acba8b20da76ab0290c82a51486c43964ce7eaff8da72188c36415294e7c1e1ff102e89f10da344665970a81b9d75197f7f2c432bcfc46cb71212aaabe9d5dfcaee07ea816bdf257d673e7ad1a9d2743d5f7ed5543b72032bb2ee5fa2798fd553aae5fb44a636dfb86b69cb3bef72ee5f2086c86235dd4a75895f2b971adc2c8fd32d7895774ff3f3a8ee2b3d6aaabe54997e64e12c6327ab17)
(pk 8 32 0x39429174b3beaf5c853ee2eed899d64baedd516099393ecbfa732fb58b871173ddd597c4cbb65f7c827c689c7cc1d28f1db074f941c0949a6b45b10a8292e8b8273ebb80d4ae2b97b85e0f57da745a3e6c0ee5f57aeec7630e21e0558e8bdf527c93e0122fe69d0bcea5393fe11ddbe65f5d5dc4c1329a27ca4eb12b94535e686318b13b6cd6d4ad8751705e7da732fb5b527f27c59bb60f2fb7c71c4aeee2b909a9e89883cf80920faa7584544b785bf41944b6c4d4e65f625d129e75b9653ef9715c9d6af1294d3a9ff3f83b5f1703f71d7812f7d38f9176b4593f8e638727d45cb267b913c5cacbe6eab))))
(pk 9 48 0x799b66b086cb56edf4753a7a930fa6f47f3291b989851601d9b32c05cc770f5e73ebfa35b6897c995728e1d592644b2dbe41a8963bcc384b9e29b6f468efb6049b6ca036fa1446bf9adf4ba8b5dba6523749a9481efc51479780d3a6a387d47b152e417dbe235fd96e9874a4ca9e812d528cbcbadebb01836fc3d7990399c6e1349a95649c0147977da1da76b80f44e6739f12da6c0a674563caec6da44629d039cc3a60ba6bbbe93b7f00a19c0ebf027ed5b8942642b594cc22fdb449a0576a54b342d14e8747718e5254beb0bf1bb91f8a71d1dd052995852ed26453dfce6230a40bf3a1492853c5d35ddf4bfd50945fc9a1e99ca7ec85011314dae7d1625fb602616212faa99c26520d5280ce6d28d65b7dff7142886d6bb4dab71283ca66145c485db8789880eba38dcde8f8a335582af75785cc6cbee5)))))))
(br 121
(br 157
(br 134
(br 100
(pk 9 35 0x2beed0c05c34741967a283a1ff671bfa10f1ca30627e873e63b2f54434c9f62138e9d7a9a482a1a2f9eb1483efc1d4bc529d30be149b86ff6af732218677c60fbe666314e0db775997eb54d68290466cf0360c1bc5d2ef012d55e31cf93ebf62235aeda8a9e9745275fb3ef7c4e1731c072f27eada31f0e7d29760e8a28ce3078ccbf9d6fa5e6310ffbf52ecbfa78ccf54e832df7d6881f96d70b8a37797e909265ff4b9c69d32deb7eafa890c9e2edfd07bd53d2d841623ada8280ccb3edb43ed57785f48839e1bdea3716e8aac2ed578ca2ab9f8a2e9b49ec631b548f8a5341ea5682bc6cf1f3327c6e9d23da48363d39165e1583ba5561767a5e8a9d415e369d8377e38c4fb1ba5f8383236ea97ea2b4fbed1de8d2c74ebc7440272db6d5638a7ec518cc62d5fd57b5d946fcf4bb6d1ced5056380db6355b0773f1add9d5a58f5e16db596efbd2bd1e9ee78cb359d74b6ccf8f4683c9f07df8e89e989be9c175177938634462b6bd67b6d0a5fad385d96276527eada323)
(br 178
(br 126
(pk 0 0 0x0)
(br 116
(pk 6 32 0xdcc71dd733995268570d3d4d49e608cb262b6783bf823df7b0632864dbfda0af1e20b6c09741babdee7c33e645b62631b77b4998e0ed493d42ea8a42eab)
(pk 9 30 0x1af1ade654f85769479269b8076ec12820cb16d1fc6d250b806dfc6bce7544b6b52c0a8f32a7c2f0a096cec71583c7598a97e8a36d696c0a076bc4abf0d07f15cba7a875a4ce36ea4fd2ccd499c2bdfe011bfc815ebc3abfd8ed3598cebfc7f20ed6883a2bc572c55599aa7c753af61b689fca3f241d8385d7f94d0da7b12efe29a3db38da7b0f8ff76753116e1bea89714b6056d19deca42fd27a25f258326a4a5907311fdb41dc0a4f6b32fe519aaed3a15f7e8fac2b89efe7a85b8a5a90b9dc3bd589f779d5bb69a34da3328da57a1d67866629f57a75ec52c4fb567af4a22dc3a6d3f92deb32f5d315d56c1daa13ca59487f175b0c69d7e09075fd767f03bedbb217c83897cf567af46d9e98c4b416880d4159d3e75afc1e3f217cd475562892b3cea1f37b547742905d714aadde177b1777facdbfb71a4cb44289f8af5e51cf50280bfa1d082a2634eb7c7e166b5e71eda96d5b944359ca2cf4994be47b1702bbdd58ee1ced76fcc93e2d809a804df8e8329eb1c8d6f00407af0aab6dc8531651945b9aa7f31c0652dec2e33db4de17159ea653b8f637290098ae8573adf6fd0ae4fcb)))
(br 174
(pk 2 2 0x2ba5ebd)
(br 104
(pk 2 2 0xa33f857)
(br 162
(pk 5 15 0x12edbdfe2597ea7d56bd0ae1d675fd3d1494e356d)
(pk 9 38 0x758bb3faed38d7ef1aad7a5d8b712fa5bcbc8b7f578f95f3e2927cf3be4da15d839ead1b4e9e80d078768067ff65d2123141378a6de8aa47b8c76ea8bb5d19f322eff48b3e1b62f85dab8e1fa181f9e5e97a53b68a6b9926559bd4035ece9fd07452ce320b696da484b503b4745b9ebf7839f6ef0edfe9f9ea0c92c2f5b4c1e6f212171d2183a1ba5fd199e7229aba67ab071e70e98811a83594978c7ec1fe7a994b6171ce9937abe433567dfe58bb117f1d0938d81456979ea151a2cd838960ce5a815a914b0efcabc37bedb5aa85558dc2eef6d82ccbf403147c8b8e96e43416f452af3531d7b3a0098d359d6c737dd8a425854e85ba7aabfe8dafb55b54a73b8fe14640eff526856bedd838c4f557874965d864bdd48f529b7f0ca6997fd8d6bc19732c0a934d37e5aa023727ffba71a5aefb4b7bb4bd5f38c82a18fc04bf45265b56799e3f330b8d755a7328336a4ba82beeecaa4c83b5e0eabc969d6715f3ad57fdd3339d5124257f4b8aabd6580c1ed38ccde3b975266515dec0e87f2f3bc4a7535ba62b67b8a85743154995f9ead4995cc8cb13fd995a5a0a41abe672657e6f0f5ccba671de91f3a4bccc05eda37f5b71dbabf51f2d2af1f4f))))))
(br 109
(pk 9 35 0x4f48b44a7cf119b4191ba5c7f57a2415bdeb87f163d9f1a736a30163bdc06375785e3f52f5f115ec9435af7d0e776c7357f48a7e0237579b4eadb6311f46ff68c3993915ecb4bb4516d4e7b011ad7b518fd921187f14cc73146ed86672db7d96af3f68daebf9d45d93968b91e44abd86d1af5b6873a8b57f539dc6b563d9242307a7f23c6ec77ba0abb11bdc4804aa29d3d0daa5588da8a7d704f44a33d1703ddf2d057999c65d3d50e7a1727d7caf2acdc4671b552ed18b4fabb3bb97885171bb27128ee5dedb55566ddb89e92412db8ee33bb2294d009bb170d4b0fc664bc79aea30fcd4467357cea9eb51aadc52ef66dcdc73119682e97497d221c47f49b769fe13ebd1064db92bfacb338090fe2e1db5220fe2e0c99d5ecb6df54d7373691afa2ccdd8dd8c066ec476c6072d68c6a231fb3c465553ec919dec776515d771484da57e0f)
(br 169
(pk 9 30 0x448fd1dcdbc36dc93770bd1abd30f7c93bfbed3e5d30cb42d492073708c3e5f6b68881d4f3de3d9e679992073acdf7327f819ab0d88d59784f3f4dc379f38c9d383fbb9f64e1e9cc3e57c96d52ee978ee26bb2ed5f0dc525497513f6e70fc8d26468fe1c1eaece6d29f1488c3b242642676bf834bb40e5dfca3dd34f81b961f0f03c1ad23f0325e1335b2cfbf092fdb8b4fa96ed3846fb3f4874bf54d55e9326ccfb769b7439f6ec3b8346e366090e6dfd34075f08c9f88069768dc59673c35b1f47d63c76c463773ec34259fa5ed50f9cda580f43be43ac476a5e0d39bffa4d2c0c8d3f34eaa7886bbbc697865c40ff43099ce5f6a4c552655f71977e267cbb7c5a47b89d9c40c3b679f9763ad324972ee3a366e9b8b4de86ac4da1d3d8dd5f02577265aa273eb8a5ef519e7ec747bdae1745578accae5)
(br 137
(pk 9 28 0x2d8ea3138ab7cb975dc7e297d682cbd166497329c93a8c5de5e81cbbe9a3982416dac8cc505497d1106e8d07e8b70ff5b05bcba0a22d4653fd897cb8fcc5f62e3ef8a3c8601c2f3fb2e6d99e6f5f25c3cd4fee194fa734e5bbf8e20f3991dcb3d53d355dd1e17a7c457fd20a91f8fb3ab3353e5f47f7d5f67cb699ce8678c3f67219edf531bb99f2481c7624a487a792e4e52f9256981f7a048266ece05f4380bc3d8ecebd13b69ffc33cb868077667d357307c744b83dff1fb50767f8e7332cf03a3e79132ce931e1d897bb1f2653ad53534dddea766368bdaa1f80fee1f9259c81c1e06379cd37a3f0197a193dab376643044eb73929d2482f9f7884f0786927ea031b78f351d7d8fc81c973b2efdce26af70e93c7f9e7ad7c3e87621cbb9afe376396cdabb8764a3440f7a5ecbc3c2c53d3b1fd24446e0c977bdfb3ed25ec3fbe07c9900ebd1d8327e730eb1d1)
(br 112
(pk 8 31 0x56710352586feb2c46905fd3aa3dadec566076b1239d8201eb5af57d0e609cc6fb40978da76180dac5e966497fd7f45f27bfa4363fc16632e8cbe7af1f6a4d5be5796878738930c46caeb27d268f7d9ce6b618ca6f83cb565af3464ac0f7588675ecc6a68cb3892bd8239c4d23219913d896539c862b0647761c9a3565bd451351ab2afec3e2030685ef187e5c0ab266d12b28d55ec709a03be9351aaa87c066085e3f2bccc070135a87e8ae8e34b8cb73df8a32886f79e22c7915cd266533d3d5ec66a52ccafb28076a33d4332ed95ac6514bdb06432cb910d69720f477cea30c0ff18fcf9cad15f5a5e8889ebf611fea7c5a2e2b8eca7)
(br 166
(pk 9 36 0x1146b0a0fb524299943b5db6276a45a5effc3c4b8f95403c57d4e2860fa7abc97936180f976b4416b5fe90a93cb053f10bc6fd1e92f121e20f0e4bc9b0d5f446e67658474e01e7a0782d6a43cac8607ce82f608bb9e332af61a1c9de2049a93c5c11e56c345f97a2d3bfa11cb278b55e6a8daf80be42a4c7ce3124ba792f5f09a0781abd8645330572ed4428fda1f44cb2d00eafbda1c6e4b8f65a258fe6b2721544fdb14a48a2f1ed5ed77ca2d49c526af854f59617ba5f43a4d69f546070078a8757d1ad48b928094985c4401daa34977192fae38dd9c28d7f5acbb374387a6765b4ed49d56c936a8b4d3bd9c0fae078ed87441751bc101e83889ed6cd71c797d9847fa1696c6b1c78745fd30c94857b6aca0325111946abca35f3fa5acb56e2724c86235799b5da9897b618fed3d5815897154e32b63beb4780c4e54bfe3e1e4357c97cf279a8cccb45569333b4eaf7f58c126ddad89622d729c4a0fc53184e44c512995261e78b5e5c274bb0da82ddbfd2f84fa9a2c1cc33f8b6ce44d58b7a7db8ae97b46921369)
(br 131
(br 129
(pk 6 24 0x18225eea7acc623970f875d79da8d44bbb5a257c10fb4782232cb18d523b834860f65e6e179151515a34823a81abef910f1cba65)
(br 162
(pk 7 34 0xd4ce738fc5ec3678744b14bfe3ebb87a9e927a69d5541ef8ca91591f140636b1c5d91b578e5c351f5557763fb83bf20b73f13d67c308feb1aa9e89d4225108c1406bfcb4d8f7692297c9eb5f19ca3288db773d515f2f71580d5f418678b5f2a3fd8e6d2fd69abba2906d51f7dd14bc52ed1053fb0de357cd4ec5dcfc0f47cda41afe3ba27abeb78d3c829b4c7233d5771ddeb4e43)
(br 88
(pk 8 24 0x4685ed47deeda69f638f60d9e18b8326292face73f5dc891d14913f502f86fa88c9e15d3a1d064c73c3cd542070e989fde83e3ca07634526895e1114bda91dda73d8b8d4cf1dbb84426cb064177b14b4e926dbf92f179a7c702e79129ceebce6f3b6deebb9b78e54c482ec76b8ee0d4969c4d05e62bd0e8f786048884f6eca076eedb944ed5f09aec1dbd32f0c065dd82755395f07c2e7394eaf9f958798a43)
(br 159
(pk 9 26 0x7b97bec3ef66b14b55b6e64447b978b8bb8bdfc9787e85717bb07b27173565e29492320576a168fc9a7db1249a7317b18cf41abd0febe359719eed86a71ab2f20af78e2ef2f4b9ace3265e1012358bacaccfb313f63afe9eaf5252ec35dabf44a903d4bcfdeeb323c109f3ce3069b699618a7d39826b128a746b0d2eaf9ecb444c45e6d9ac7761a7a0d14a889a32dceff834519ecb9f5e7bfa7db53684e2697b771ecc6483ae671caf9f72ecf63ea952261e44f9e6b60cf5aabff3fe46417934550eba67cff58ce2b99f776f8632fee4b869b4a93ac82c70bc8c33b0de302f8348a8f046cd5f971d8746b964132d885e539ce3eacbf7c75e9665b7773df7ca9892885c0b760dfd5fe251dc8c52c5569d2f65b5c23d48d4b4ffddc676d31c74c333c8feb07417cf9e9385bd7f735ca4bb89875c963b7)
(pk 8 27 0x548322e04e0b3d20705eaae65ee2329f04f0e88e182f3a296d9f8549ce97a34260397750685714f715c4e5bea65c787f776391512068ba184e785f68f4be5d24f74789b1d9e232d70b99f773ee7da85a249fb6cacf76a978bc8a4bd773dc4d8e0fe7b5da9b8268912f12cf8a466dc0b8b4da1547121780bfff6380ce16f8571dcb912dbf66da61348d5f7c87e96f9ed4278d12c2dd1208cfb648ce3a5d6bdd8dbb3bde18567389abfc6dc265d168098e1a7c76d727cfd827bfda7a2908d6659e41952709c64cba62b0687e6b5f1772fe30e8a5d9b699ce2e11bed3ddf24b68ffddbec178dc75050f4bd6df9152036d8a4453abd7da341fe5a6cf6384c56178a3e357d93c3701c485eee4930dbef7351353d1)))))
(br 100
(pk 0 0 0x0)
(br 160
(pk 0 0 0x0)
(br 132
(br 129
(pk 6 21 0x2adc4d63e7f0348ce990399d6c560f912e956d4068f7f52e03c463b60cf5329baef2c931e9449c3fba9241e6b0e0f9aaf596a708e298da7)
(br 162
(pk 5 15 0x3597d7458d1fcecd4bb4f679f99ccf3321e4dfd558dccf45926d1f)
(br 190
(pk 7 20 0x1ce700ebe713f07ef9ea71337bbd8dfab19a3d0a007539f87ad1d795e7b5b703f11d8acdf3f4f55f38e7a7cf52d8cdeef1bac2af7c7f5e2f1ec8c6ff11271ebb05f19976060f37c7cb6f185f2e198b83df1679ac1fe274942a5f7d0e1785de319c7ca35eab3f95fb7)
(pk 9 32 0x3c7c03f5e147a4b8353e85438f2ff914d63b178f7561e80702fd79148d2e78c1a2961febdff6fa5dbf55f3da49f8528a876067381a6e3323f3cdf63b6e411bf4c5787b50fdb75fd155e171de1808f9129f449716a2b688a1f961123f75e5bb33581273a5da6abe11ada7a9343b539da0357aedb70bf133c2ec5c535b6273adaa44cf6187e7f2eebe89461da3224a3b79221c8b6ea28f429d7598c1d1d7368cef63e67b9c3b35e215f450acb2ef8888eedb43a5f6e0cf26b65da1ce14bd16a45c97c1c2735bed86eb2ec2e2f05cb5a7225b4fad962d0bb6df620507f95ece02fe1a5c6bcf36b5183a3ae6583c771fa153d49a5b4bb3deda3230ecd7173589d0ef76f8175189068323b9fc7b658ed83a3da8f61743fd630e8c28dbd143b544647f07e7b523d8139da7168d789b54eca196adfc2458d71513b1c666b1559fbe6f8b96ced5dabebd0766f847fa1cba7edba26291f5eaf9acd52e47e187e6630f5c17d7a081a9f4489ab368f81c396fac0676f6bb57f12b))))
(pk 0 0 0x0)))))))))))
(br 171
(br 159
(pk 0 0 0x0)
(br 161
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 109
(pk 0 0 0x0)
(br 137
(br 160
(pk 9 28 0x4cfa11a51b53d6a94e4933dccd4235990c5a1b36a5e116aa4bfa9eedc6d419244e5c39cbbe927b7445b7509c49db888b59e3f4c52ce5db6cb2d8ee7569dec3e913d9d7dc1f64d79f62349418899f7a731a7639f5d37b9798f1667c78567e35eb85f51180ce7069eb2983fe948f57a78a68f316a0093bd4622252b5cbdf0dbb380e8b2ca66dd157fc1a6fdfca23e7db52891fe3b19f1ca3ee7e2e83be794574363667e9f3116cf61b9324d0d161f92f2d9f7c61b0ff4e62d4934bd16f506c7e511787cc58302526896d521d285b93c736c7322c64998b1c17d12180bc28b937e13926784839206c580cfea9d79f6ed3d605f5f7a63ab35ef109fea4b8f525c4f8e84aaa4bad302fb8a4afca6bd4f31cbd973f0d817cf5c2f09821ec956e76975aa4247d419ab7a49a1126fa36115b089fc93510a6eddec26248bc263f5895f839aa2e08cba2d25d5ccdf1f9261b05f0fd8e11930f988e3d34c7033c87e1de4d6984441ff5664d724af1091e22492cc5d408fba32489c7e028b60ce6d484da33bb9)
(br 169
(pk 9 27 0x36e39b3d247745acc8b4c635f608bd5358cb6c3d6f43ccf57d2f011fba8ca34a07f1533f7ca5289970504946ed782366cf7ceaa87c463f4e60ff703c9f7ac4c51455c553edf599272f40f39ffdbe2d015d2891fee78207abe3c152b9c425721d216798f1caf94a8bf75e9ad8eff88c3e631109975b62703074d3dc85df70eb6e0f2d3dd724403978352e0f29abe0c8fe6cdaa05f0dbe57697bfebd31a956cd1f44f70ea3dff5b378da80f41b99447363cf28816f9f8119eada3d7ee5e4bc7c86c6476b925e04fb221fcf68411023bfb0fa4d1eb8c8076d89645ad90cb70bc40a5cb7e9e39f6323d118f0b1d1931934db9270c5b6ec8b632bb11b3c4f25f402c61131a9c9f062062f3b6b05e11fdb6134044c63dcb981b26648757a1f49a39ea917f6df2e7e4da399d94e5c9889df676e7aec736374cb9f75287f7d5aa5e024faf55b3a2106e66d6fbdcf5353b57a1f015d93)
(pk 9 25 0xa26782cc894e27a6bbb61adcb88c6fadb0da6b527f1eb6f811b3a245be9e8f11af4e320d7602c3bfc23f2c659da33d84588ebd9e3fefa0abfd76bd7c93df467133b4220364d9da324df4a226510f13f1c5b1b0b745a3049be137b24f0c1731751f37dc4ec02925d10b1099f72c0f87a33be6ee888c7f3d9777a33e792eed3e44d86d3597b708b14cf909a242fe87f6231bd0680b467ed1fc4b0b9d586f090a4c834587c1a6202446fb1e7df52e21cf03d7a0d2d31482b24b865c15b84997150f82f819495306d122c3643278357afa2599f813a8279e71c8652fb11de73f22a425f3834835e959ad323fca2840adc27920c8a8fe779d4d551982c194be0d3aed32f7894b005f227ee2a3c8fd710ef3efc97d19f3cba4f90d88c76f9627d88ce04fa3ed13d87ebac7130166e119ef4bd0d31c3c1c6797f65cce174240be8beb323ce4c8f05868490da59c2175ebc64ff9c9325cfd4c21344afe3f1505e3f81079df338cf7a0f60925063a9aae2a51609d65c2e024bc99155ef10f209a7b24bdc30b626df2186d8944c53d0fbe871d16187c1a5328b38eb5d19c0899dfe64924971b0cfec7cf7aee46709c7fa2513b3b4263f4472f)))
(pk 0 0 0x0))))))
(br 160
(br 132
(pk 0 0 0x0)
(br 109
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 131
(br 129
(pk 7 21 0x195121bce1f452f3afd820c3ceaf345fd57baa7daf5121784d12a2d7297e9cd484d2f6af33a8ee1b69fecf5e39ae3daf52fa2f39341bfe92f33ead3c4b03d158ed70984d1da5e463d819d38dc7909a754306d7b7f1fd6a59e5363b51aa7edcc71d99d8cc7f9)
(br 159
(br 165
(pk 7 17 0x3a713f3b2cc7cf554faf106a94922686ccfcc741479c96e8aaaf6e18bdb6f5b9241d279c216e921bfb1dc9283539e629c93f58fa920b3c8365ae4366051f2a41a531a9f883df1e8417ced4463cb6999ee10106aaa54bfa534246df887ec7d498f9e2963d833722dbf85a53074fdc48b605529e60d52bdab3add9e3f4d4a9c2de64239784d3117)
(pk 9 29 0x13c1d19d2f296f31051d73852f07659093c64f6307492c74ad4363cd7f6a46350fc27a72fd0d5ffa051187a13671ae0e0ee59053d0d917d3fb1164e7ac6392f18f6e32970709b2cec772a424d5d1128ace4cf5ae49623b8c7e6026a4c47676bd8ade89fa33a12cb16cf65a31e9cfb11898ce1dd5727993ccc474921d33edc6dd580989d6256b952f33d96d59cbf89697db62be09c65533fce410fea687a31f4cf9f8a94bc2f8e1cb36f5478cb4cecb2b3bf84cc4ffa09ef1c7cf83c1c3f1b6abd125a87d83279c263db8cb037827fdc24ffdfda58ffb51331d9c70f4c1e3540e14b1b00de0918db9ffd620cedb4ca901eaa454a9c3cbffccce51631695675ab32b3a23b8cf2f74d6671c31b3933c5463d3945c576984e04c78e798e50283b24a9e2e98da7c4d61e369f1fb7ce6de2c67021f55476a604bf8e3a53df1a6b990f2f4ceda7e662dbdc8424321d35f52a9a2321f29b8b698fd17))
(pk 9 30 0x20b3db7450f476f912c4243c2e1b0b43ad3bcc53b10b8d43a0654c2d4246a9e29e94abf3003c70db53de949eda65494fea233d40ee3c786eaabff9e297dc5dec3709b1d1e17cbc09fb83b8e2327952e998f4a8fa236d8ee9a122966b1d9b68302f93d4ad71edeaf32a59e1e12f09bdb50d83a4b22ea8831694b3d48488f991f60f1d3fdf0173fa1e136bbd8085e979ea4f5147a95e7bf7ad4b887641944f78b3f4f89ce109b6c5d1e7383d8a450f07aa61b9550f891ce6afadb4ca60fe245a27ccf71fb4e2d17fd8f61b69d3d6aa8c9ae64130f251373afd4f7accf79ea94cfe220cfc2699fe6191aedc05fddbfaa0f0e9ac048a8b7fa798622e2d0ddc625e6dbfb836e70bc179280e0e4b7079a86d599f7142f09f6e13978768adbde8253adfd567b756e02df13a292ee414b20ee47e451687e8b72f3bd13c5e79c59a9fe80f0c93c8c821abfba921223f71ed4e67c93fb8e1fbf8766763)))
(br 129
(pk 0 0 0x0)
(br 159
(pk 0 0 0x0)
(br 161
(pk 0 0 0x0)
(br 183
(pk 0 0 0x0)
(br 137
(br 167
(pk 9 26 0x222d375134ee72fe797ed3aca284a7103a8888100bc2ce01410f745969fe7393d121be9c4a3b88e3caf5665f9b86e36fe98c46d556e3ca0e3d99dcc6d1cc0438c26e6a2bfc066d57be881c899699bf27ace39edcbf2d103c38874e0cee744454ae2a9667b6dd055fc5a40e73b2da7d52fc83ad8b6ecd535a69ce7b60ef91dc82434b37b88903a1d96d3909bc912e86439b9c61d1dd2dda585b92f7b5ec77327d0e8965d798eefb56675e9c5ee9f2c376725c25377ed33a4a8910b55e92221be9d6c57bdb519cbf289f87ee109c94489e41c725ef5839ab99a90ea5c0bef3099c2cb113ebc2435e9c66abf018d804e38fd252e7192f5e4b9c6847a826e30e90c992784d51bf2fc0cbd96606e4f086f24eb20e412077e0bf6a7a539cc498e7b62720c9212499fe60700e427ad1014b9d9a7108474ff67d9e47b3b82759bfa16d3c792feb37d425ff583439cf0716f54fba22e71cd47e6977e1eceff63b17ec79729ed3b546c7dbd896d52da9ca2c6ed36c6ec185d0e933a8fd7c8943b93b84ab32fc41c9098327d13af512f911ad9c23c88222ce33d6f2f)
(br 175
(br 164
(pk 8 18 0x4b78ef4e3006f74e34ef6260964e498988b078b1ec1a8305ba7014c8facc16d8dcfa9f268ee5e8e7aace3b5660eef475e797bd9afb44d75263cbc6dfb2e33ef4ce6a190ed599ec19d48ee5e808efea3382fbda9a1c6049e8b3380c763a01a5d0e3b8a5df92ef191676af06b3ca67d4ee83fb3ececcdc1d1ba799d2e33b993daf1de3813353445a2738d7f708e7a326960497bf034dc7d20cecdbe58e3696ce20c5a7da9a0113afd163b25a3)
(pk 9 34 0x3eb05ba64828f0bc4c8e94efee9c97c939a2ccf271dab30da2dcf40be8f1cd32e17c5be12f18cffd74beacccf33832262bd06821267ae65a920d9ca30dda827c54fc12d1db7e5d3fc3b4433a5e9fe927ba27d54d55460d6781a3aaf7ff1c0f6e1567a59b54a3725ef4d470c792fc55ff319f7d9a7fd1bf89eaa8a370bfee2abd36817c166769051ed3afe3b38cadc4d8eaccb66b2efab077d88c22c60d76669c45e9c34748ff097de93c83812566e3168ecf74497efd49a0b3414d4366368c77118f983bef2c1d8f4b6459395f782fdaa52e916d3b530701c8ba24ff45b46c636c4f5ecb5e0876481a1d6592c0d106d754a292d39743a7d1fa5b3d8bcf18d3c150e9905a4f473c4f5169c773e694a32e51730f9d61b5a965d6586ef33e91a4e3bb4e93346fb609745b8711cf33c9eed1f745a91e303ea349b7bed0fb5c553d2eb6c778b13bf))
(pk 9 26 0x5e7c9e30d68c3a78c078f7e097efe2c6790d164c8fb6acf8d01df97f8e0b56cfb8b5fc46af6fa0bef0e0996d16adf4e0995fbe1f599426710b3c81cbfd13d80da315e847ac599d45a91691568c27ee57b8cbf8d8ecf221f4d2bfccaf037f5d99e62f20b1c782103f8da76390405f37cf339523c88ffe2f5273cf506bc625f68c361d79b9c5fcf6a3be4333b55664364198c261a90c260d8f6a443bd555665ff31b475e7b82f9ce4c825f27e38748f43498a29286373adabf585b0e10d3dd998d7aacdaadba4a7a04b2c364cc593fdf26df1c60cdf3ce17cc6d5278fa1cd4362600d3caf23d3fe5be1b0ead887a3bf3ecdfacce3168aabf9a91e86676a98c264cb475b9be8b63b46403817c992503dd38b5f396c8b9fe50292c9922feb7fcc1a0aaa1788387513384ce331b46e1a517f6dda71dcce423cd786c3e3b399c54d622891ac6b54d692633ae94a567f677e7327ffa49868ec46261e49c35371a889bf0598999e94097f4e10e8ec46065fa18bf1e4dd4bbe3f55b9f663c737dd4832eb9)))
(pk 0 0 0x0))))))))))
(br 131
(pk 0 0 0x0)
(br 159
(pk 0 0 0x0)
(br 129
(pk 8 41 0xf344baa5df6936a5ae37352151558134c671c29af6f9aab7126efccc64fe632ba19abe4a97a1dcda7512ec4d8355a2bee15b731f15b30a5fedb304f197d88f3ab4e42fb33974555a5e92460d12fc65561e1f0eb2c21198f33b21e22745109549e8f5fd3eae35794e15b52a42f679fd8f7312d7f0cfc6cb279b6487677248ef3a3dc5a5e39bcc991323c3cf18e91e3da1a0723fdf1918c9985fe94f666e9b3f7c764543b0f319f7554d4c64adf27aae5147c199084f193198b14b4e922b235131be88857)
(br 163
(pk 0 0 0x0)
(br 161
(pk 0 0 0x0)
(br 109
(pk 0 0 0x0)
(br 137
(br 169
(br 167
(br 104
(pk 6 16 0x4f20e0d69a20721e967ac2d10386881d0704ef96c5a548aabf835f5971d84efa83c4f40ebb36b7d7f1dea91e063d63608772f5a644f6bcaf8980c73cf479b4f7b609afe2225b1863431d)
(br 94
(pk 8 31 0x4bc6cfa9f6aaed81d3e18a9038dcdf1b82479ca76d86f3a07978eb5b10db4373e080327c0f24065f62403ee41b40e89265b61d74cb66d4fc906eecb9d5040f25ccdc39c92a9a92f92f01f73f557b5479cd57da16ceff64e90d1ecf07a5c523f4dab9351b8779fc6420ebb7d1b8a4da5396dbf53fc7e9dafb09a7857925ac4e743a71aed8c83da96d926fa9f3532fec8c23c81d8cbe9dc7c13038fd6a8a52613426dedc4365ae53e6a5abd0719f83db69226cb20725f6e9f20a5a2658e40ee994e731bb7d1ebc1da6658eb1921c316c3b9f4864db7220982776ba6784b875ae7a5b114f9b8fc9ff33accb1b8116c072e8b684759f64312216b4fb3c7efba7)
(pk 8 29 0x4b3db1bc3832fb44a7c3a3fa5cf5b076dc443b44e58779e89c8449232d08db53fd6ccb490ea3dbe6d2e924ed0e9b59e01cdc088739975e66b1ce5e2d7ed1e7113d671a7a27926d1dc04d9845f660a4cba13430b6f40f4dfa4307bbe0f63cfbaf07adb248f96e5b11427996bc28716e7ced4f4db292be227ec46b618a8fe4c023071910f9886e492eb3b47e932716c4c3ba3d26ed2f7d0ffb54eb7dd320735908ec1eb67845a374380a3cf538d3d33dcc7f964be5c3b8624ad9a863cbf0c37d2d0e9e9b58c91b8a9a5dc8898773218c644c0ea87d978b4892da11b8b7244427a7)))
(br 175
(pk 9 24 0x5b32943e3a9963207f9197da5d7fd2e531dbe55e0988c3ec6cf618360a1687d8b014ff67abc760cabe1da37210e749d7d0daec3e00bf26e5061110e8b19ee464ea48ec4625f297cb9418687d436e576af52ab31fd869e88fecc3ffa3c20da84cc36324c832d498ee5740c357d578a712d1a9fe28c1327a7fa2fdc973f50db7eaecd4b60d8d5eb8b3b4774586e631899f75555f22da8d40c93b9294ee5b5b31ae1b3c41ae4e61a490e959a4df69213632dad98ee23173599cfdc136962f80638c341359e9e0c545b3d07f8c74af583e538f33ccfb94590cd406c31ce3c8b494f5d872893f8641bc6135967d7c9e15173479160be61b46b60d15f161b11897c8306b6987f65dae9473cf6b661d1cc26976580bc645e96c325d05dbad9945b4c32d075e37db91fb6e49e7d86906cb6786d861d2ea95f28f11e9ef41ddf)
(br 187
(pk 8 29 0xc64f95b33cc97d862d7b2344ca5a2fda9706bdb168c3a3ba5e22cb63a2d5f3c14f8b4e76326e3684c7cba09ad9c38133ec3bcd86895b3608dbbef5018fa4ec1463f278cc7c3cb31dbec64c41a6fb443d1931d87764f8f91652c4899744fdd9741ad56da484c8bfb87225a303097c3b47dc21deaa2fac71da74ba4485ef643bcc4c6b374b80ffe7d4f586d8ca493ca69761b7d7af339d5e030f33d8c80d5f6fa1d2689c52bd511d9a9fc273c6a262934a6978eed38967b28c97d2f4fec64366f9258e599efaf0d038afb521f0cc3f757b8a8c4cc56f5b6c649e117e4af4349ec64a2fbe32f70c27dfcf33ccff1e3881d3e625df31bf5e97510f73)
(br 91
(pk 0 0 0x0)
(br 191
(pk 8 26 0xcc93c1e531fc7da757d3a6fa2f2c1f31898aa5b13da83b864902af0db1901f31a49991ef2c74067387a133d66586abe992fe7c8f66f87fe59963eb32634eb19f731ebe090ffa31051d7fc3673b1c3ce1b719eb012983d5e5d8fb1910f7c8becbf97d5f468d8ef47858ed389b6ec641edf1467b659327d9727a31fcb54fa4f5b33d96c51b2c1afb6f91813c71ee7dd35fc7df93ccb42d048866edb98f2f2bfbe57c6f0e2bf173d0ccbc6db9327ca4c3b3d0b70d926fa3df4cd688fa4636becf6374bdbe5e8eb196a88c77cb3b304e7acb11b3d4f10c1257918267b8be76604df232012f613214c86db7117f69ea342d7b09a8be89ee59111b761397b128db361b46f5)
(pk 8 26 0x760bd26b326d2ebec6f9e2d7fc7337f3d7a39e75e15fdf62327868867d0779ee613f922f8f9f603cb0b40d71fb840edf3d75f112184c8bf3abfacc881f2c73f90b7dc99639cebd5a67cbc684975551a815a5835971665996849b997599967f638877daf086fa2ab4eacceccb7c916af1165bece87cc77332c6d8cdc8e6c706af4a93e49ebdcf6fcb836cbe987397c3086bb579ec2f632faaaab37c86d96bd118fd1d1f257cba5efb65ad9de9f7f51e76a8ba1bb3c4be897b0f85e3d7e16abdd3cd2c6d867fc2f6190cbadf6df191977a3a1edf46e46f5))))))
(br 184
(pk 4 10 0x2bd0e8faf13659becec65720de3b0cc63b)
(br 165
(pk 4 11 0xf9d09753d438fc7e886b321932c735)
(br 99
(pk 6 22 0x249bcec65a328ea8a5828b0baecf60b899c4dc56532e71c49048fdf30bcea1dffc3f64c175d31)
(br 187
(pk 6 15 0x103a7e5cd55f0f35f44a2cb1f84c3257f8d862bf7e2c27d167389c4ee1c3c8ede78e57d991531233e890cce76b528b623b3df5d)
(br 167
(pk 9 25 0x1dc93ac6960d57a071183d2e9d350993ce58ef7c21e4bad3ec1da6abc9f1b36d0e2a8c53aac649e910551d13707b4f83dd7246e87111ef558ce963e86e1f933464b1c3ec920d7a9e495b132442a8ebdb4c36c6497c9e8afd1139d46e032437890f3b4d8c99903c7e0e37d925d27a0a876a9e72cd527ca33d923cf7cb62d9db527186a5a7a22dfa7f1d78cafb6e4929784daa41c49dc906e99ab7cb744930eff8979204449546026e5c8eba29e1b93d1bcb893460a4bde944099934b2d9240bfe4555ec72a5e73fcc7d984ca757f9a809038ef7c034fd8e7083dd66dc7513438e13b111b8a3267a79183b4c03e61e707633722e688a2829792cb2881289b9122e6fcbf54971c568a1ca26e02f3b9350f772026b96516f98d3fb33660199eaf58caec9e54a7f88f4b078fd44be975b77b6a9722e874bc09cb926e492a9355d98e8944ed81c3dbe80e7842a43b35752e14e86d7a2aa325b1925090f25557cb92e1b0d13ed6796e4abd7a3fdc924afdfa9a49dba249cb632cec3)
(pk 8 29 0x633be08af64c796a5f29d1468be6a59e5cf0b3c3b1a58f25f6aaa35eb3817c70bc62b28c28f8a9da0dd3da8a93b9719ce1354e8a320b5eb155e093ebe09b18346741d16194c0b19619071e5253d0681201cea718fa2edb68c76d48059c675b097b71f44c921eb9ec58f5de97a7f09e0a9349ffaa671c675a2daa30bb6cbd9f2f40882c93b35407a249014f4d4b99012daf5ec193c71a0193413671fad188b07632c337b93f2e4cf21932ff9061b3b5f24f59d76338992e767156a63a2ba041c5b19b9079afb1914b11fe2f2e927b320a632e327b0cce53de82bb941c92fa22bb0995f5b3f7fcc70e0bb6ae11e57a020d57b3d862b274bd9725c6e179f42ee124c0927191070c018b57cacfe9c21e154eee413719f90931bfe23c76d3)))))))
(pk 0 0 0x0)))))))))))
(br 115
(br 165
(pk 6 22 0x1ed7b29ed593e4a531837be2398070247e2e1cc5c862f68c02278bbe9c4d7b3263eb5d26e2b2413db28ae2c8af577ca2aee42615c84c3ebf)
(br 138
(pk 8 32 0x7293d55984ca92bb099ec4e936a48456bf7d6d895c4fb24097509db4a3a92d8b3c503840fc5747bbd103dd84e25714219ea884d4a429df44f9465bf04c8486dbaaabf5783c6726e631c2f38436ff903938470e738355edb49b0cf507afe2ce59d359ed2bd1cde1bd1c0872b52db90afd956a5b06751296ceb3380c1eaf2b1705fa3f16dc03a8895268b378ac2e3357b9cf88e7e976b85769)
(br 129
(pk 7 33 0x1b97ac6673d44acb7c9a8eed9977265b3ffabe098d8274a07ed9c3ae4ca784da9d2d9cb94c8667137f6f443db34bdb730e5a496c756ac70b75c98df225a244bc4b66d39051287318edf265c1b525b31996cfe54a3730a2c9e1b0276ccecf532b7ded5e0e57ad384c7f3d90b529713a2d1ecbf6cd2f57995148c3a292073eaee73)
(br 134
(br 157
(br 126
(pk 4 9 0x69398a934f527efc8365a5e171f)
(br 113
(pk 5 18 0x1ecf6ea2d5fe5b2755a4dae6ab2a88ca4632cf5a7098576a53e43)
(br 161
(pk 9 28 0xbb08307fc8833f6bb4741fa5c1e61c735eedae59053332cfe5d83d0519b1d44f6d3ac9adafae7abe5b4c5a935a730583b6e756aa3cdc135ded86f561ea26cb6f23c66d2037d57a754246a418135cfe691fb0a18da01be5fd63aadb604f55a8bba691f3a4ebd47f3872c51f1026cb3f3fbc5e312d258e1fceb541a7d818cd321fc3b5ab993d583896fa819fb69c2b9872c3f4caf5a6bc65507db55db5f6de301e580be4dea32f25ec634e8615cba2512d2fdf0db76411290636ae8fe6a10db44a3d4e46d332645347b16e35279f072c2ed0273ea704cb42089cd4fd831fa396f1f66fbb3b4966be387a8f539d77844a4c9da2d8904c9f6ddb04f7c391791e2b83d5bc2641b49a8b5aa2744bec66378f12a4ba8187e5a47f5fbee5d645a9fe60b7d12133a85e6ed647d59960ff1c86970f41ae64836a55bb46b2d0aedf0200e58b5bf2f1f)
(pk 9 25 0x3593068749e979ea656f94c27db09bcce15f89f3dc9e9c6b564bd57a6c9bc06b2d3ed38e8c61b86b56f976f503509198720574f19dd812932edac849a5ed7eabb2495d89cb660aacf6335fb48dad4567f2eda53adf318323936996e0719913aac0996e6ad38999629b19aafc550aeca355f8d4ddbe654f4267a8ce343369cca9904c271f9781cc9b265359ec063f37dcef93d55615d7e4103ae0a6d4dbe9b2f90d75efc0f6f1aafc4cd7f319a3d56d3c48d2df12f0f6b2ee34a61c273b59b81af51ad9467aeab1392811a64a72530a7af35d89d246b4bdbc358cc929da6f468ff3e11df87fab0dd45257ebd36a7d2f01c7b9309d562611aae240576593a4b099ca6db9cef0a24ea8f2d9ad45aaac664ca4c5a134f8dc8d2f608cbbf35aac7f44932df4f9ce60af40f1))))
(pk 0 0 0x0))
(br 132
(br 157
(br 159
(pk 8 29 0x6587637997ae4e65b045a37510de9d73658b65d4cd70d6f796971f35c46e71bc121ae4df40b77d7d4f43d766df6dc1ed4a34e178ca71a47fed7b45e66dc8c25146ec9dbcdba89fc73d728b9c6fdb0f6b7ff5262e25cd2c771d7253e85ba0839279c61f683db769a5615de977aef1d16ab2c1969ce7338b41e6ec8db69317368cc9ed64fc02251f45a6f17af23c3eb233ab9afa3)
(br 109
(pk 9 36 0x2e93f453a9667585bbfa0d4691a4ef33a8839815ac3f2292c3aaee25d4b825cc7525a7a3b1700e8f2eac9c25343982af21ce4757391a4a1ca091a86758e6578072643d6051d9051e3e40eb28d21a7a4f09d82d60b8cce7439051226d11161eff2285cc12ea5ceb469d67c1fb89cac83ed6719765affd725fceec0f6ef6c9d43bfae9b2db6d27390389773dba3423cac25db8fda4bb15ff219163453897ae39b6e8d068baae3e2190393273b2ce11d856dbac8f9188a871f0b707cad04518acb1f89c2e8f4491476f688f7c05c412b4790380e2817448f86857beaa90cf2533492b8d782b6f399d129e7f1d6bb07e72a76d0326dab28a2aac4e7531bcd3e04594527e1eecbb414baadfd6f968094493d0e6d6fdaea58cca349788ea4e3589a4baedeb097fe7121d5916aa559d42789338121f47b51adc51adb0f4a73ad78a712c2690cfc3f459f0726be3e60fd44929767faeabbd9e7a3)
(br 104
(pk 9 34 0x174f9af2e132760b8feecca6763326b6fbea8f6905f154e3278120bb5209ec8b3e039757817977d73228aefe39de93ebb02406af6b9188a7d9fedfa7e3e9be9d74cd466e2f6319fc7e4befd3dafbab228101d92f8343c667a80d272eab7db48fce71ed435fc97e9903f8cdb85dd33e98c9d539a8aa73903afeabc31ecd5f635318114957123eb5957d36ba1c3f539ed2ad3ee61b723facf68dce77a1c27f15686e6776444d939ca6974f8fe2c8952e179fa432af7ea7f95614b0466adcca77b891167c7a1e094ff0e752bc8a56db90cc66adfa12cff619f83f8a0605f1564c6fb3850e1e9d47e663ee242dd0edb982f087ad723229575e3f9d50e45637d09ed90bead1487d76b165cd1a3f619ec8d8a14f3eab3a80c2f3f47b7d5d1f5664c8a270ff5cd6870bd12938f1ecdcd7128fd3850e0d0638722abfeb9752e4b9827e84b25025a8e2bec29751b84b268935dac2f3edd88659bf80c66df6920aadff6b8875e371f5a8114ed70bcbb75199d4b290edce0a4cc1a8d024e727b6e896b22999558bb0f0bce5643119ac2b337fdd3350f49d7d018fe5c6a34b9f9a8a47d714c6977d7fd1203619ff3369fb171f)
(pk 8 31 0xd2399df11fa7c2ae5e247f14da75e696ba287a277665d07f8fc96738eb04826c78a6ab8d25df439d5b480d1e332bf8a343d13974a673ffcabdb12f12d619e258e1e8e4a735a35b4c09138cc8fdd98098a739681902751325796bf680729c664329a34d673a7f80d1e751f8e5b65d798bc7380abe4c578fb5d5e25b9a3ccf12fb1fce28ad46fb8d1abac3d29c71d7530248a7e7395ed6179d48bb6451999fe29e7cd7026b94d75570fe4c0f24ce6d5c515577db23683db641ce77fc2f339d526ab8fd3e7dbb0da57d960cce7595e4b563f37))))
(pk 7 41 0x8ef9ca901abeaa3f5084fbe8716aacea03148a9ad164156e7ac02a68f27abedb9bcd42e2b4b8fa97ab8cdcc3fa8e9f459aafe70834c6d1d785c361d1d9039ea0f436911f89573e9bd15b7356971b21ed69dd9b7c5a3b11febc16919a4dc55f591b322a6a4f20a5d16ab0bb99ec4702abe388ee2af3f0af47717b2351))
(br 157
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 125
(pk 0 0 0x0)
(br 113
(pk 0 0 0x0)
(br 171
(pk 0 0 0x0)
(br 197
(pk 0 0 0x0)
(br 95
(pk 0 0 0x0)
(br 135
(br 166
(pk 9 31 0x5313bcdb6bf4f8035ee0706b2df2c184d4f905ed5babe156050c1e630a6fcb4cda9f0ec13a5ee074101bc2d7e2027e09ce72cbff906b78dadf2514d7e9fee072a4ce5d3d894822f0f36f5795f77c5772e894f599c06afad97e2cfcb2c1a7acbf3f2a55f454f6423dd5b7cbba09753f165f8f8539fb8bfee2a276d33583d5f5faaa437235cfce2268951e42d39ac4ef957e38f3bf38bacb617957253e9eaec7f4bd8e617b4af894ff5cbfac1a35b618ab81cc12e8fd5dab76d33097878894f5abe1f2aeee17a7c06611871df46967d5dd8ebbbf492135903b4e256bbfaca2fc42da3f77cbfbb9745a49612fdf41fab1841f6fa49b41f3eb0ce80a2ca79f09f2a48321aac82b4d96b32e9b8a8821f7e3c834a6037840be03c4e249a066744bea97a34521794cba8b01630c697a1d393aecf5c8b182630276b5c632a45a05f7d67b494d4697b7c4bbb324131dc47671b2c3e419c504dbdf29a2cc77eca05f7a8b0fbb34f9f48a83c8413bf7b2fc619f6a9adae8b099ed1253dcc5)
(pk 8 25 0xde13d70f853411d715075adab6983ce157c1d1fbda29a195e578e95b9ad2ed5385f3c453aa872f696db6420fc7103976655c87dbed49c45bda1d49703a35b77e716b9ac1dbf2107aae7c57bda02fa2fd949e25784ed60d8fa717e7b6bc055565a7ef4d71b5b6971f83c4d5b89c5b16616befaecb67da11160f35b09ec858edb6bcf9be0f7688bdb55872dad384d63df93e3db7efa0d0da05f23b45f1fa7cfa1b22a3da40e7d1dabd0c460f22efc9f4c89e88bb4f9eefcc2f0b5d7f1280c0788c7355fc0dcc509e8ab4ebf63))
(pk 0 0 0x0))))))))))))))
(br 188
(br 129
(pk 0 0 0x0)
(br 138
(pk 0 0 0x0)
(br 100
(pk 1 0 0x47)
(br 163
(pk 8 31 0x1db32fd78ce72d9c92653fa4ca5b1557a63fd4d8fc81d14e75e00e722d7f5145cea1cbfa9fcf0256465221e4fc8b5e43559ec179b1b936774909c222e112d57aad1a139b84e7f10e4a2928f65fd96ae1fa2b6edf468ee6549a1feac4645fdaa9abfaca7fc382e97359ce8f491baad655e7b2082f16249b013587f5e8f1ba59aad25761cad916342dcc15fe6317ae693425393196ad9b6e168b8e64143a3dfd1ba6c1f8aab7b557418ae083a6d9ebb8e5f0eb461b)
(br 82
(pk 9 38 0x1f239d0d36d4992d9b05aaae43018d4fc720f0bb1c552ae5b3d76920ebc447c4be2187cf3809ed9b69b4b57d36dfa437b3093c472f89ed5e8afb669b352d99f9c72de65b3c701b3c2e229d20d2e46f711e3e4308f4b1832dad363fdb356e5b37ad3fa4f685c523a3b1696ccac35978d0e40e8a731eccad28ac331b6e1747803aae3e09adae0363ac89eab9367c1d24fa1abc258a49b66111ebd22e4fb18f83e01c2e3b31abc27bc11aecaaf5e08ec9406d2104077acdbc787a7235c4a3e976ddb639095ac2f2653e8a3f07e1e4d10cb43935ce2a2525cff3c9e9f39c56329ae3ca6d58e433840635d26901c01ec9a47f26ad9883b734a7ebc3f47c50ca455e8a8d1da7c09139adb6112d17231ae691945ce4564322d79b76af31f1da6d96f72077b436e7202488b873964134968dcf6304cff3d70c1168bb849757c6e069f16c0d7b63c60d955d5e2da7db63727ded5721ac9ed00e9eb6e639b36e47c3c57315d77cbe1b)
(br 76
(pk 7 33 0x3496cda83ea6f93855f20a7ed983c99218467ebdaf1a6d9826906a6623663f21f136f5b8ee0c75e9b5eb2c3a2b71b669f6096cf3d565b36bc6ac9952f398d731398b5aaf1bea9f31b2c3a8e0d5129d1afe93db767a5e93771950386c47aba1cf6b46f745)
(br 167
(pk 5 18 0x37b6612d1cd423cb0a4fc860fd1dcc361851c08d980f47976785d0eabbdda345)
(br 125
(pk 6 19 0xcaf673b66656bb468a8739c79849ee1bc2178578908939c2b26b149aa5d15a3439fc365b31d3191e8e39b10451d529d)
(br 185
(pk 8 37 0x59df21b2c7732fdc8d2d6d93605569f195e6d63bcbe65fc707be514f6a757ac35c98c2e1b43879965aaaa437b08c8bb3d1b85baff8f4531853b2a29c93d8b31ee7c8d00fb6ab07ac10b89716b28dc76234f85c882fb701e5f30a5ea292e632d7ad995e11b28dd8eb668b3101619ed4eae42e1b43a29ccfc3589d4516f6faa5e2b3d91a5e718e525e37f5b4c6e5494c7ebd7d5becac7079085c6b6ccc2c35cbdd14c53a7b4c61b43f325b329023292065d67524d3757883bd8f67707c8eba3556329ede61fc6aee5f310ea7b738a97a2c454d68a756f8ec06afabc5c36438b70fed9832ae8fc8d1f8b8f61e01d6465d71956c1740e6bad9d798aef97c6e8b2597f94809fda369)
(pk 9 34 0x13903c5994a6c70fd6a8e11c9f4b2d98440ee72088e3a44d6207035e01f911d88352f494f9ed43b46177ba286abdb66355935894064dc681eef8944ec769d73cd94652b156b2475e1cc504f5355cd9adae2caadeda56da59c24307af698cd7db82f3957965be1cede2b9844659e8b914f73e2baee5b30fcbe37ec9949bf34f5560312a291c2e8768c527b58609d1a9b798735601c2d1735c942d2b01b6f97ca91c31572e60f695b3cb16cf5c561d618e7b23b312075796ce7cc1238273563d7c5bc27b404528ad1a1c2e653f1ed2376e25558ad5f11b0c7ed246a78c113b28cbe639b7c65db8b91c6555fb865cbec75c9077bb18df8a76128fcdcc2f08a52f060ebbcc96492fb665b31d459642b8abcbe922965b2ac574fe92d995a2c2e35c573f18da997ef4cbe44d23f459ace1318578f24c382e81d3ac311d94d23a1b5c83f143f0bb9915ed7bd78d36cd888e05a33f86df0da45c5a39954f59064f353da48f736df1948ce14faac0402d732d939c738a57c0c733b238dc2b239ccfc0eebdb32d994abda397))))))))))
(br 186
(br 192
(pk 0 0 0x0)
(br 103
(pk 8 41 0x234201df3c5554a6fb3d55f27b1c65effbacca5d9e0ff7da71463b1d0fffe06789bf2445e17ce63b350e83a8b1e3d40c867da490d0e3f49b85f46888069347888a3c9ed3a5cd5f5817ebe8d7ba4caf8d9ad2f9aad85e8b78d159e43f9c3b39a3c9e890eed3ba6b6f7512a52e1f3178c2f4580cf5c7bf019214979fd9f38ee44e33ee8b4f73de6f7d319ed3bf46ab6b9ed360f596919995cacd0af77)
(br 100
(pk 7 36 0xe234811da348273b92e47ca9479e367b50832f14c7f74381a7e0fd284fe2da68b2189f1e7ced57244a4cbbafa1dea3122bc7f3a1f0715fe2e7c49e9f4bbed0ea28a17bfe9662d7bae6485b57c7824365a5f8a1ccf7ae399647bd572028ba422e9aafbfef51f8e34fa507e9e8f21a98cfd34166514585ed3f39ddf9148fbcdefa633da9b6f83d643a3332b959b77)
(br 64
(pk 7 49 0x40e8e3f04b0194e5b55a6c354774c8ddde33843ec720d7a3bb3cc6292ebf69eab24e3fb2d6cd8cabc567b515bc81da74385dae02e57788efc2fc9eb94598d7a8eb22543b46d71e544f68342e9767a2b96eee68d4bdb749bdd86fb)
(br 163
(pk 2 2 0xd2fa7b)
(br 132
(pk 0 0 0x0)
(br 131
(pk 0 0 0x0)
(br 129
(pk 0 0 0x0)
(br 135
(pk 8 36 0x43ef5ce9e3c3ed2972988c7e8f2c7208b7bd56f677fd9de047269da83cabd90777f1477e9ce707b48344a3b55a2809f91eda27a3e6c11ef7f5a7591f83c3aab7da109f7e8f12905574d80acdd97f5c8ecda8960e89576537be8fafb633da2ae387be5d36631f47daafb3da37a2dd9de85160f3898cf6b99c532af9de77f14f8b4f6a941e9b45aad5769d3cabef9947d1cbeced3d817bb629b639bb23e6c6fc7072de5a1cb18656f639c2cb499edd239c6b4e69eae3ce3c9e3bef6f925262aeef2263a2ab1c8b4f6bed36f0b7e7c6b177e4e1adfaaed6658fce62d57c2f5daaa7b44a70bfedf0ea2bbd0387fd7)
(pk 9 39 0x3debe3ec051a97bd43a5367a299e4f45996fa8e9f903ef87e7a90c9bfe1fc384f760f2c725ccfdf3f4998a4dfcd251872f50e897c53b24cf903d125dee1f4303e3fa269d152566482f70fe3c86bfefd29d9904f506a2f12947e6afa9c647bd46075349bfee3e657c89536d94e22bd279267c771d9f3e8c63b980f131ca6df20b3c07ec12c0925cfcc45cf94c0c8bf746a2dc91e38f3ceb4b88bdd1a54817d550f8fcfae95be019a78f13f3ce72a5ff297d4a38e2d5523c093f1c605ec937247a4bc6539b5ff4bc03839b8e2d6e628b49a95e139e89128f0a960675bfe3978d552a5163f276fa97ea47c391e3668af1a2d555b0ee937d87eeb60ef311138bc7334ff38ee1d1ec9f1e3980e7ce7611a249c1c7375a1c2f38ad9e33f1c63f8b2a6be1a7e31ef1ae59e8752a1822d2ded03f100e4f44875d308dc84b75b7c3bad9fb4074e87510bd161f3178d557b95203c73698ed96c71f93cf9e29cd9fa427d7cf5851c3bfe5fa45854a7dd968091f961dcd471547885a02861127aaa628757ee5ea6d31f9f54f53bfef0878fefab98cdefa9b07ac8fe65))))))))))
(br 112
(br 138
(pk 7 28 0x10edf431b486f1a5bce93a3e3a8e9be21f2cec6d2332c743c8755f10961d78ccb16e971d87efe32c3fff118f4f1c78e312e645a6c4a60aec771cf1c87e2751390e2697889ed251fe61dde90cbf513148af6917887776f31cd1527b3c8a466f92c499daa8875e2fd0f0f8750f2807f28751ecf3d47ec38739abd2e42cabf378adeed240e9f)
(br 163
(pk 8 48 0x1bd90bc7dff39c7f15952034baadf6225b65a742e02f9e1f31aaab2275db2a3f0ca6f72ca19edc47e23516fabc5720b1d0ed28a8907aeef95c8eda32074f8cb11fbe491ce5fcdbcf3148f84d21e8aaa57e4d9e6f81016f86d468b357c0a247939c3d0bc4a769ccf515cd8e071fcdcf944739b0f2bd86256555c1f8a07f6b20774d7fb7cca41e892fe64f4a4a31a3049da9169a53d9b17744ca049ea6c81c864cb7cf57101578a64c03569f05e51231966c869755cb67afd8b956294947bed766b4d994abaf55c042d9fb22b9849e086e98feafaacd6d36cbdd0e89378ac4a1710f77863287bc630c7fec57368fc734c9ea0fe92a5a7579843a4f118b53ac6f91d9ed09e5f211cafca7)
(br 129
(pk 7 31 0xefef51304763bf185466dfb03bfbef979ef161e64d7d4d444ef893738447f7bdd2ecff318fdea945439de60b2c727b1db3df555da75ca29d5364e7780def37230e31ecfefbd11fdec778d147409f7a98ef8f03309ed31995641ecbf77)
(br 132
(br 119
(pk 9 26 0xf46f2736a7a251cf6d2695bc48fd0241ce240f8a74d8f6c0256f126e4f45e2988d73a20496ceb0bcfd27a4a5218e8c38c77f987e153870bedbc69fe348bada883eda67879868275ab712b4f262281398dc4c80f3e196cad6ae6fb6c81d57659dcdf009c36a48384604c317bb69d122b4ff982f3cf84b02d49750e6f0be0e015fd761905ce64f3a9dad4a3cdab202df0dcee39c4912e720996192cc9a2aae5a350f8d4084c8aeaeca79d7cdf7a9e7c457f7c115a085aabb9957d26a45ad21e8907b15ec6510c99634fa2b465573518532734a1a7a2685b8a69bc77155cff310788118d1b0e79d7c877982dd8c1373cbfe74612871face59e616e4667a1a28dd5fbb10624650f922af26927557c4e1782ed27b13ac9bdcc8d0f05d3c8d026246ad2276585e294ecf93ddb235b69ec780937220ba7c464f8f905144157e2417fac9f0482e9ff355cc35908cf1007df05b68a650b9efa5127a88c17a7ae24105f49873e6073d4460f76ca581fb)
(br 159
(pk 8 24 0x24c05acb2a6aa9045a6d1fc77378ac9331d7927e66da88fe53e21af3d7493adc1e5b13ddb2d948de2d220092d833e629ad245a9358d2c5eaf2be4f45f862d1fc2de4c23b66dea32ecd471240e17b6c4f45fd27a31e8ed89c3d20e2d34b932934e9c5caf27fa24ba23491289e88dc1793013c564158f73d9604647e8e183ff582dcccbcc02eb2dfd857b5c49e6ba134046b0d9e7c9aaab20f7b1262de7ac8b44afb492ec4b6f6a36a1707f482f7323d8c5757)
(br 90
(pk 5 14 0x498b700d593216f65e31583d863e559295fc5143ffd60076d93c7cd6e2022f45e6cb)
(br 109
(pk 8 29 0x4ea3c35f98fed25a68712b1c56af93dceaf13eece633312934bb3661dc88448f92d27b7329e8fe73510ee3749430961d04926b113da98af7b2253db6c3013046f57c479aae247cd2251353e0946bdf5d835e361f9a5d443f9e39d5603305fb53fc8aa7d9e5311b26321c822d6901703a255b9acf6304899ed403cc85e9f55ae90eaf39bff14b3572ec46c34f515a43e12cfc5a41d3edf17)
(pk 9 28 0xd6c9ea01ce79f129041a3ffbf9e259ac69df2a5b4e3f6dd7b88e7144ebb0d7c46658eaa91f5e17a2b495fb204b297ab55c71afb48cc84d0bc7fd07691e72aec93c5ac7f8cc84d019fa39a09743bf9964df46d7dada32750f4ab272aeb7479cebb8936c6e022767acb525b49912f68b31aa24e2053a41cb24b1280a5a92c431f89ab3481245cc6a30f9e8537c655e1870b5bb226482994a4dcd8c00b5358f5243fc558fd6d33ac4aadc4f26c37149fac2954ac8f6e65b35aff469eb2e8dd268f39c7f3a899bb894929b3ccf63af87f18cd2ded744a31b59264e09c4d933e0780fdb694f9da7b115d8ea047cdbdf8a2be7845e52769d44ecbf11cff04838d69edd84e9fe7ebfcc3399c6d48077135c6976045e8804f30fecc998e1e79f11f3b59345689166244641e8beecc7700ecf011fd584ec70f84d018fdff579ac9557fe88d229fead3d87)))))
(br 159
(pk 7 29 0x13efc81c9ce6092e78f7e420d92227330bfa23316a636f31c09ce25470bf5db798894e70147db1f8dc47adc2bead1d1afeb6da598c1e3cac894e65397021fb658fd1180907ab47d3a2d9ef70baaecbe6b68d0f77)
(br 162
(pk 5 27 0xd3afe2d1d8343b7e6112a4cc564479b39cda0217458d6ae9767b1cd6d1a1deecbf77)
(br 170
(pk 0 0 0x0)
(br 114
(br 164
(pk 4 12 0x15737a3b89ed7ba2db66b43b46f301)
(br 99
(pk 1 0 0x45)
(br 71
(pk 2 2 0x25476f)
(br 157
(br 91
(pk 0 0 0x0)
(br 173
(pk 0 0 0x0)
(br 137
(br 103
(pk 8 26 0x743d4ec3b1e70aec861f3d68281e3b0e91fbf7e20bbf8e67ffcaf91f7e066a30743e5c0f0e9cffd1fd0f43919fb41a7ed17b81c87cf2fe4ca32e7e6a378cd4725263b39c4649bf4f077bf5f2990385eecce763afe54b146bb2187d2e3a6d279888c0737de6519fe3f9b4464b76200f8e874937c790e88c7e8ff3d267c11b4178074b87d5bd143a7dcc3f1dafcd6922345f1e1fefa5e28c4f18c43f7cf1dfa1c93f77fc293f4522b9da8df0e73b00e52fe8aa96e6ccd63e08038961c1480fa58966fa072b74bc52fc8d1e15469d39d0edb2073c97ee64ea79af1)
(pk 9 33 0x1ea73469ac98b6e676ce7356a45357f9dad2bf70945f36e0a761d952bf22aadd057fd03924ff4493e66d96c3f629b677e2716dcb305ef08a4ed6596c7779c793d468eef30c817b59daf36d1c0e9349f0bf051e41dc4da04a37ec1dd179becf6bfa230ae4ce49324f8bd91e1de4c88769324e341936c8bcdf66d024f69233206078fdc71c3b968c1082f32e2760480d7f2d9b4a4608640ff1fe522b71557d96bfc09065da0195f6d3936cb66d398e49eafbc204acbda0e436c78a6c90de17675f1da1912f987b7c3f60241e7b634450f1dbc4093c2191ae348d178878ffa269468ecf1b50191bc40c9daf51eaf693ce6990aa31d9e6e78e2cb98fd968a6b4e87404f86483d939f0772070fa8945ac9dd9763f8e459c73dbac192bf1e5db68ebfb0da54bddfb65bcf82dc4b7dbc23baecda7e88f9f032cc68e7b61cce70fddf17b464467a9057e8d4b706aec07e645019cc234ed652e7eef9be7329657d9ebb437f4afbdd2e1cb98a5e387b11da17677b7e1148e4da479296648771789341c2f1197147c68c53d3321f897519b6dfa0c9b4c0be230f94c5677adc44925b23494523949cf944291288d968a3b9d8e43bc987724bb626dfb87))
(pk 0 0 0x0))))
(pk 5 18 0x2aebf39bb453da5df107e351c838dc354739b06afbfa22df1d8145b6dee40ed1a1cd6f3)))))
(br 122
(pk 9 41 0x8e03bdf3681e8f1f97f1d27b3c7c4bf7c7e04a1c72d4348fce30eafe538ae9c144bd2c3f7c8b7be4bf480c17a5c3c73e323c99154d777de0abdf25565d03fde9277efaee8f933144e5f2397755d78617fbd03d10ee6c1de2f1acdaf0b3e7ce2093be1c977107da8e2b520f2737e4cef1e9c503a6e89dfa5125d3101abd5797c8e42e606dd1148ee7383d5f3b28c79bfe33f689806c0e4f168e72492091da3b27b449f0e18346ecadc3fdb3583e5fde2ec3c7739c7e037156e413d51e97c9876733520b7d2e430fa1d1fb6a2b6692d7d61d7dee716dac1e778bdee920d8955e5f239745623d798b0627e2877b697aed8e8f692077ba1070dde2a7e6efc6e1de27099ccf53555a4cdad1a1d8eb6252ea48acc55e97cbfe603992c41c7c86049b617b7d8efb6b36fc2bb07df6132736e5e0bf81cecc070ecfc1f9d8ed41c09012eb87ef4daef4512af2e98a4d5797c8ef3210a203078e70e759cfde21fbf85f1c7bce7433bfaf39de2f1b513e677c904fdd5e5d3149aaf2f91c84e163a6c577e37b2174ea2cdeb9)
(br 119
(pk 6 30 0x23e9df501ac8fd4a137f49e42fad5507847138a0240e3acf11e7c47d28b398dc34dda2b7895f6d38090a2d9f1e1735a1deee2cbf77)
(br 109
(pk 6 28 0x14d03b6990ebd5ba7d574b9b57e8e1a87c9d2ed2da6bce755cc1bf1dd8ea2d273a5f884e4b472e98acab70c147027aa2eed2f0bb3cd6d1a1dee8acbf77)
(br 89
(pk 9 30 0x1be5ff66ff8ec3a7b4f88ca2fa5c3ef70db8e1b30eb7d7f38efcf5abe3b2fdaa5dd9806ffd7a7887fa1bf5fbf103a19052e5789de8bbbf21c51a86edaf1903bc23b4fb7e89e32070f8ec792bfbe8d129ce412a4e6e2a57dd8fa34f6d380c81d96730e8f5fb34ed47925bb0738ade9eb21809a9cf7d3c4f07ebe5c4b7fb5dd6607d091b7f14356f98843bf5fe5b8ece37c9044a4ffbfa976a3fd8f2fcaf47bdc5a3965b4e731d8953ca3bf25720c193bb0bc8b24272fc2725a329c2796e3bdc89eb9502ad4b3ad44da27b545adc117b85f7208c4b466d2d8df6a8984b6ef0576024ccbc262af3df06923cfd9723eb26f77ed0bfec3e22fe89c939249898da931f3e56eaf350faee9749814272edf6631e858e92461d93e0e877726d4bc4a05fadd1e8a13fb3987c548720c8727f39bdefeecb9037edff38f1cc1cb9adc4ed18fe5480d1ea54bc46b32effa278758f24acc82af3c60e8ecdfa227adff78effed768d39bea567a74f1c7fd3eb140d8f6a5780757d76227ad8eade5c9700e43ddfc83d8eabe931bed5cfda48fec0a97479dbbe233fef3beae0f59)
(br 174
(br 137
(br 164
(pk 7 15 0x386bebfa4f59a736b2cf2adc8224e3a7c768aabb998e051a4bb48047486c744abd4c31d69d79a73f15f5f3c98ef50fe295e1a1dafe41b3c039ed96acc098d7bfd879fcc01e1c0bcb75f37)
(br 157
(pk 8 27 0x27d7c97739785b94ed469e8e47779a7c25c6bd926897eaf9b87279c10660b985ba1cda46929d69a53aff69c6b4694e932fc0a24bda8a075fc40e1073fb9924a42dc929ef31dcd1956e3f42de7a12a9cd52f3b3491103c14f09f504c39bd10f44b1a94ada7a6f82865fca58ade1feb289c873a8c3bcb16e345b758b72f0637f9da9c876d49119ecd47a7248b7fb15f3eccb7b4b3271d89f2dca708c7a39e9ab62bf97598477fb1cda36dec77a736e0a1ae5be5055fffa40e931660ecbf4f12ca75b1cacab37f4fe82cd6559bc6e651216e259b42ebfc72232e40e926a36b694bf073fad2253694ec0a6b14afea2f341476ed)
(pk 8 27 0x4e4f13f5b88a7e4e62bf638c53cd3121ff9bd841ded2f011b8ec7e95b9b69f49b2decfcc10f67e4e33f4e47f6accc1c468608dec973f68c8f7a4c1d0c053ed1ec9cda3b1b8f687304da5390fec5e4782fbf7990d3ec73988c88bf69da448f3d987937498d196d00cb756e7de9a50894e1bfdfb8fbd38eec1de60c9f75f1fde6935f90e7da5fd6e205ecc52c2dcbf538fd2815827de939a0efe92f1ddec17faf5eb4be7afc79ead2c1bd79e526fe92646f04629789cf657d2918304f9c6f7e4b13b074f1e5f58be1e62a1294cf79bfa7ac4653069d6d252e8ca10dc9d0e9365821a54312a7ca947a0cbf7bb2c76931d09cfc278b24bd07e1f0473d9f8d0ef7690ee298fda7a16e7682dc8bfa7b399b473924bc923b8f40e1199f24903a1d1)))
(pk 0 0 0x0))
(br 179
(pk 8 33 0x85eab9cd1da42e9f68d0ef713a287b04b11bd8f7f64bc5f88e6da04d6dce398bc40e7311a3d3f8e3adb69f09e3648e70e7d9df788fef07fbfe3c9d55f7d67349a1d0c04e157e5f01a9d877050ef7b4a242dc4b148e58e9dfb3bd1a034e8a33843a81c57fbcacc873aa3e34e6e9a18e3c700e5d49a255735927a81cefc96034143a70a79b5157f1e71da48f8d58eed0157aef97dfd11d1289cd8ed2f7368346b5b0efc4719f839bd6c7716580d3c7f22481dac5c271b6ffcc1ad162e2f30fef1e617ef53009ef873d5770e6137b7d68f30577512303e6bef5dceb36bcd0f5b8e287ef0f9c2c70bc53bc1fbde40e6b5dc2ef6bc1159826d4943b1f6d5e5d3aaae0293cbe3bcef49c7358e44642f3d55ebbe5f6d9de7e609d405265d55c8e1e9b5a343ff57b764237)
(br 157
(pk 9 30 0x1a8ec1b932af90cf1d11e46d1d63b48ac83f58ffb7b9cc3e0e9ee3707de3a2278f498ec1cf1f7fff0757e708340c5623fe5263b3cb1c037672e2dcf9970e9e0fa7f8a590c51abe4c8ec4fbf06b48d6b354d13c3e0d1d82743d11dfe6ee9f1ae380cbb8e9f887bf067d1bf4bbedeb6590d8e9e1d7986e25874664eb63ab3034f87806148ec4d2f6a329c8609d18a2da1c2f57d2f0e8ed3051a97a4d12270dd8a790c63761e81ebb6bc1c6d86e1fa7903bc346fd3ee980c030bc3c56d22fce74513150ec7922780f4383d40e3bbf138f7b6d2f99201c735b1ef4e0077eb60487a36643799ed59abe09c95d926797cfd92f2d9df8f7822d1aed2fef139cce205f3d60d67c538fd853874bdc2f904e606622b3bf4aac2e5d51bf4baeeb6acc86d4616e38f79de1ebf989de06716a77e90f8c4b4efd39de81c825d5dc0476f6c74791abdfd)
(br 137
(br 164
(pk 9 28 0x1111c08a71a3ddf8dc266b3684fa5888f20326f189ea6872244c273f4ff0fc326d1fc42a709e2aae0bc257bd388ec493371dc96502af5a6d11684ba78e1c77bb8f79c2ad02b4d33df565b8c732ff4abc47411a6be7c4f1c35ea64b3028636bbcef7211d1ac3a6e08a79a9430ed106fc0e3f0ab26260fd9f966d097c4b4f1b8889f44acdc77f16c935242acd5f12fbc61df68f393ccf966c743b1fe2d1dc4f16e7639894a63f138755b89e38637071d8dd6da31a8d58e3bd271bc6db3131d59d797fe6658749e17cf95e8257c395fee5fc504f5e8e3859647208f2f70bd558d1c61df2c26f3279a8ec4324dc9f27c5ecf65834e346808474f7b32cb4639de4c96f7e0b898bddb2f6285c17dfa4e88974f67b4bea1d7fce302ccec3b51d348d03129ec1781adc25f31598bc264f5e832a2518a6e49aa2c705e76370179c93ffb)
(br 169
(br 194
(pk 8 24 0x63c913c9097d03cb356e4949c4913e3381c0716c9281dbf53fd5bbc6eb3dc81d1ebfc7676b4bc62f1073938a948fa724a4c08dc096b717c81cd6c4bb09b04f79f1eda71b9eec7072f042dde0e969262bfda8ca70985bb4e01c2f1dfd8b6731dbc6bb24cbc5a4f9c8dc4e02933f2243ed203016da7cc1307d3a49132cbfd4d20739a7a5389db4a50dcc11a78f978e52681ce271a5fa654df9c758243e103d2b134e63a4a557c93c4094987cdb623b3e5038598231fe32943bee6d8890747422ec6089a3c5e9788a5baf058e2492de31db769793927ec839535263b1c9f927dc49bb54d1fbdd3e6e47d6e15f24d9b8b6d1113f66243139d6bb4987)
(pk 8 26 0x15b903b3cdacb1557f09b49267e53b4671e9c722aafed29715b9ffc8b4765112d826db6a5997f22877b9452f1b44c3baf86b5f60ad8765178c166b6bf9ab7e95365b9e35ef66225eaa59ed0e3b93fd855514bb99f22d8add6ebe271124dec273e6f7b37bfde0e479f2da0181691de38daecda71550ccf2fe67bd80c81d0e75ba7f54bc7652a112f88d5136ba6e697658ed7fe20ed0c51ec74bfcfb55f2416d537ecd596f93b4e67b0168c869786a43f188bf6e2cf1f80819cc7be67b368c88503fd5071c246a2cbda31f0eca2bfb480c7afc83f5b3b18b6dec3bc1bcc3b270963a40e348fbcc4e1d6d0757f01b2c046d451f91c7d9eafa1ce640e24cfcedc21395fa257dd6c11ed7f2071d982877a3defd0ed07bb))
(pk 8 41 0xe6af3707da5c59e4a8d3dbd0645557cf574c8697d661d1d9a87e9e22f92f4d22859b6dee1f041f28c534bf57f69a0c85bb52bfc767663b218755ba29aa98a9ea0b369fbf1a1c41b991473bd3193417a1d4e49a43bb4e64481e89e325e3ea620e0ed3cc41955ce640f4547fb5190ddb58383f2fc714e3b8fe3f2d92e6b12f5e3f20e2f4487fe10b738d0521a59aff7c9cda4da24fc62dd5ca7065123b938b481d9669f723c6b46b7bb03ed36ee7a7a977c7fa27aec2fc18452f7b91877d1883a8bddc5a479d6fb578255d1406cf7169232453f13fec46f64bcf7bb2389cc11d88fcdf51cc13369cc9d8f243684ced1c8ee0ca7a539ed5f2daf65df57d88da39f)))
(pk 6 24 0x6a7b39d7938088a3d588c3547a297a488f8ebb4969cb6fb11afe250fa7d5e8eb94bca2046e8f8ad1903a1cd6cf0bb7b472d80b3da34543b4d5c2ef7)))))))))))))))))
(br 129
(pk 0 0 0x0)
(br 138
(pk 0 0 0x0)
(br 135
(pk 8 24 0xe4443a29cb92ed7bb12e1d0fd79760e81536a024f40e455361d06a5dce0e84e44f6ff90eac390efd439adc40e6b16207358e4a957c7e1d0faacd43c40e29b542715ff2ccb15363dc4c279b2b54f4bb6d784f61f7d6fc6b2b753115fd16977d5d427079941a41026a9f12156efa9c4da6f96fa6ebccad6351f82739bb703ae426ab4d9c48b2d5c84d3c4b00efabc2f9bf0e192f91388c1ad76d73152d2ebf0cb7621cbf122efefabc626dac08424f96111dbd0608e9769ec5907bf0e16a9ced2bb6be23ba884fe120711895af3e368af23c3275b99a4087ce76b881c7545ac738b17ee77a7ca4cf952976215caf86b13d755afc2b8edb61f0937ed2c7fc4caaf97e9e54888944fd7069a857733fa058c1a6d4d6a4557e3b8f096c63cabeb241ccaf09b4d757)
(br 157
(br 160
(pk 0 0 0x0)
(br 132
(br 166
(br 171
(pk 6 17 0x41559c312296ab3189d62a9fe2f2ee6c7dc4ab2b07d36718ac9e461da0c438f05e5cf1a6557)
(br 176
(pk 7 17 0xe18dd77b11513cca651172709eff33ecdd86a9c598b72d951873d79ca7303a4d6083eba32c7a464ec16651372ea243b1700f3622cd12f6f36d07ce3964a0ec5cb31eaf178c14dcf82eaf65841eedbeafa0ac1ce33c9aca6d72ef8aca7f6e38bd88c85e7b6ad57)
(pk 9 29 0x35c7b4e4c353dbb54ba171192e0bdd910ff1a01bea8d4cd6d50253d538cf39118a593cba2b2ec8a3581c9e8e5ec04173db7c46111e4e46e5a1071b983642dd864f1fd362d2be02f75636e0d57f0cc35d3d93c15cbefb4bf355ca2fda01317de3d9f2e0beabb4d6962a93ce136fe64be380eecda558ca46f66dc571a556be3f6a37fef335ef8ca6e033a29c44567b2c54c10b74ea1d1a2245618576755f5004bd9c8942ec33f93d7b72cbbdb8390be5e9a7bbfe237083ce5819b7454cbc608e1f9c14e233ce45bbe7b4a722afaa0c9f05fbbecf20e7a29d828d01e59c45d5778de665edd8e59bb514311a56435d85ebc29899f357ce10bc829f5901a246be2392b26ca68615905c620fceab9c47fab1968f2b8a4523cac8c4bb2af04dfcb173b00d2e656327c5387b6259e53dbac866c18a3736e36e731e3b511b88f5c8ff355c3ca28b9c245632250dfd23dff9728928ba8a8f00ef312b5c6ef62bef7560773d2194e4c8cc3bbb3aaac53bdd10b736b2c46f30b96e6cbb1392f12d755cf9ced0e43f99a593d2e8f7b1b85c7244871127fd709d44719ad6c9722112962e6bcd81af69968bef64f27a70d90ad658d57651f)))
(br 178
(br 120
(pk 6 17 0x8a7e0913982e20b70d0b90f36cb012ca0ccb8a6e1d65e6838827d6ca7f05d1751ddb7ca32e26eed566b12a2452d0e6e6d)
(pk 9 29 0x333893a1a868f1fb2d76c392aa87bc1b5052cc730d4d1e3f2ef9c938b5cda72adc65dff3d949e9704be5347b88ed3d1dcfafce4b3c92975f6cd91a3d0cbc4d75e4f4ff29ab74f89c7efadec5dcf0cbc6ec5b3eb8dd71832961f4f5f5a2cc7a5d9ee6d2e7912443890187cba017139d461e96c5aafb21b80975ae65469242643d8b3fad3d49b7697a2351aad2ec39213d93589ec90bd2e4b1ec8c983aa8232725bd725c4b268c19c8f493361fe26c8fe3f5974765debabc72561964886727f1e6c139d9e2b6f8ee4f14dab76aa4d2e8eeab12a7c8d1e8969e927f68b45b95e6b13b2d1234649466609763770bb332f3d5b8f756369ff14b8f637385969716eb870b7ce34b9a811b89512d727a75a43d9bb661c7519d6fedf15c5026877926b35658b4e5363f57f97f01aaa2daf26d5e3f430ee8935b4abc3e3f96d7fa7857e6df0e53d448feaf0647727b24d6caab8716c5a018faeecb746357f8fd3ebf360e1fe7a16cf85a72db14b1768c4943f9a7c6b0514d09f518762dd5625bfe8a171761719fd6870f7484e52c2b0bcf4f38905cfe971c91))
(br 184
(pk 9 27 0x5d5dabb48baabc908cb04abba937b63b24812b1fad98ccc155cc6d2c39e8038b71ec4a6eab5fe5955ce49e4dac982abcfb46597b5b71ed2ae257baf1ec4a609755692159ed0976e5b392ab23ebcfc71cd8058e291e1bbdaff3da253a8bb929b9f06995b7d709e091727c439cc549a4f5fe250ba6c39ab85ba344b68c5e09da482ba608278f3d6db14c5e43a085bcd93641891eb1709d1adbcfabc9b4feb8414e61d2cd24565b3a8071ac72ffa46093f37b735d1f5e7b2ec085e293daba2012ba9b2762aae390b9049eaf1b82e273b05d3e6ba4892be4e2f23d5ed20267f5cf351279aa361c88d1b1c66af1714fae034788f6b9e473147b547a5f04545e2b5cfcbb5d0568913b5cf23935d75d4b74be2964423e634787534d77b18216f2449334304f1745452c441fadb7d2ed46caaf1fa8f3da4e910c43afb230d65bce44c57991f24764c8cda58cd731ac9b924ba6345ab34d5cb21744aed14ff899d2f9ce3198a590d8edf3ac56afa0964dc8a5d9f8ddb68f0962446bcd35755edc3300755c69ed26b6c2e4fb667f)
(pk 8 34 0x1ff8f638ca766b1a8edfb46b8d1991b30f35bbdc2bcf077f37af11ea8dd2c063d4d4a764654f476729f1749e9c81096ac47b51289d12af80cf579d5cbb8a4687204ccab1caed3ecf453f13712d71dab7018fe599e9b9ff12a2a072aed99a472617d7641c56f1a8f02faae03299c2ab4f42ae6f2d3d44a64668283fd363be21de4d6b94d9e1d89ad26e55c3df309453dd9c8a7449fd5e5da367dec384a69f7b972bed985c29c6fbef68f68bcafdb876c6d19c4ba9fe710ff76ab8936e63cf354f85d362deb85eaf5b3a22b78d2086f56395129997572ed753e44d7969c0eadcd58ea27a8ec038ead6ab5781431ecd76320710dea2cbdabcc666650b896d568cf6ad9b6e228b7ac3))))
(br 166
(pk 0 0 0x0)
(br 156
(pk 0 0 0x0)
(br 111
(pk 0 0 0x0)
(br 180
(pk 0 0 0x0)
(br 84
(pk 0 0 0x0)
(br 159
(pk 0 0 0x0)
(br 126
(pk 1 0 0x5b3)
(br 134
(br 161
(pk 8 28 0x1b4068293a0f6dc4eec6e0fe397e8fe8e76ac1c66ab138d1b4aa3092c79c7a906019c8358cc702218c6d4bf4da1d3f873bee2a2497b04c3a2be3cc72e83c25068e38f033f24987e463d23ea2e37f0fdb6af7f47d9ec714b78c6b9d0644c2dda9711fc4b7321d6f906a23ce997d48293220a3e966697a86ec6d4aff1b584db3fb99bb74ce33a28ce2836fbc77a0dc7dc43a4b3418757a338d14d07f7e8955682c76d932fab6e4fb097ae2c706bfa7f43ad5b714bea6112976045344913dfa41c7882fece959bfbf22344c8f14cf94e273a9844adbbea7bc1c148986446ae8a4266135e64c7430757a7f13d7b25b7f2c09dda88aaab78c53405a912a3cc216e25b99138a397837632d)
(pk 8 29 0xf5579fbe4a6df309ec551195f91244dd8726f8e0ef8cbf30fe09761311a18459b3cc10ee60cfdfd7e4cbf05e30bc7f69adae649c28ef4832bc0fd793dbef90984e3f8e974ab9b55ce5c4019ca6ebce376173123064a5f199090f9f51d319c6f42919a6c1e4fd70d7764248f4f00d84464c6f97a9577ac5363aad7a5d310b8befe0997fe2df55d56d41304eedc5066b84ff0748132bc7ebbc75feb8c1e2718f03f4d5e907fb4710eafd57a456cf55dfb48385cc40355d3d6f8fe35134e86e30b6e38dbb7d73894d09c25984c4df990fd323ab3d5755a7c4a61318fcb0d757b697fc48c9b1311957c2f35c7ccb0f9b9acd49fc86e64838d35e5e308131c693059e9b09a8b695e52df064697579a0e5d494f9197af602392d))
(pk 0 0 0x0)))))))))))
(pk 0 0 0x0)))))))))))))),
(br 130
(br 99
(pk 9 40 0xf8f26af1a49d6636598ec46e6700a9b2e8c4ceafb2cc669865cf22a2bb8c703ae6b2be3c0bc0805f30dc02e90083fb288e390cba9b65a3dae6725f495253798926af0cb854e3aac75e7812f09254d952dc4db392c372924a195bc4b2c02f104f6b771a6258a4265b31f8cbb9dc2a595ea1512e7e13798dc1e1165518b0fc235e0ab2cced2bb825811157eb93cc5e6758054d8dc5246d1db02a1e552c738b38d9a2c4a2eed58e222aabe4f4b99da76d1e5df5c3cbd5b71dd96152cac47e163298c3775805b39a14d8f9af0b2d1e8b5dc1ed2e2c18dc02bcd360b6ba88a4b66b13acc3a550ab93829f199bc2ebf7b85f96f2cc6259327aa0a6a6721977443bd77f4451a8f66f113a5c631f00a1d642f13b6c994694ee4b9d22e61c779f02dc3ae1c9601828a52e131135e28b4687c2a0ec0788b81e9166bd4eae56c047733a5b98c4b354ff1249c84cf56f249332a512cc78955ed2abf7ef)
(br 123
(pk 2 1 0x4565f)
(br 117
(pk 9 42 0x13f7a3d4a7399c061b178efbf8b1d91555766d3ab6c6f92ab4f84d5a067ad0fa3c562f1a60339d8e3b35a1d5e6363a4876a7aaee56fb93c7222fbe4d97ceb4b8d35a73b2f8d35dd8ecf57a498a1cdeca65f22c239e1f24f1da98e270bdeb21cac6b2e0bd8cbdaf2a462f5069aaa6b528bca93d415784036ac7130f50f87597ebcdabbb1d0e8293c1549531eb0be2905abcd0ef923a179ac4e8ad2ab4f9d5ee131cb2fa5c66d7cea5d498e409e6a9a4b4b1d1ebf65f6504527df73c469ad27abd1e637bb2fa2dc59a1e3afcd19b8e9357f136b2fbdc16668abcd4e99adb36ab74b82feaf7fb38954c7cbe34ca96a0f82af705b893ceebb07fcd4b7119019f62f732754f4e5728f69378d5a58339cea5d55d69f62eca56dfa7f5447f7eb8ad0bfad179bce74b8d3d314ad6abba74c60b2b7dcba56c9b3cc55e8f1fb5d0ee26e85198bf98f2f8cbed62b49750e669755b910d6ed94de3713a7d723f7b8d55cb6e9727afedaf74eaf43e7a888eceb2e9aeb466bf719b2b405)
(br 120
(pk 9 36 0x77d147a7cfc52af1b85ecb490bb4c398a152a9b1c77ead2b594efcd04f9a15d6bbdacef5d19b5e28e6e92ea7c2e6f5f84f5aef2fd5acd15f9a07d6cd95a329ebda6c723cca519ff0b315af59cecd4390a06d7af19ab67513aa69ebd221769b395aef669955e8f018f837ad7795f9ad633a2f85b87c67b7dac7b5e73365cd2ef4306d9a163346c6e9353edb7990be266487c869e90758ac59d18a4f1d15b442dd9617111fcb60f14a4cb3de8b0ffa0abd14861d0d83d551bb4c39dedea53bc5d1ead04b529706f5a04afe1b4e93c06cf57a5d261765116b66c9f4d85d4acf5fa5d562905af4e763a2ceb01a4c1eef43b598a152b72331de2ec4b65ba63ba747fefff9c70e28c393cda2952b39df14d6d4b49328f4b8ccb39a370ba1597cca9b4af12bc65ad26f34cdd22b688fe56cdae50c6b329dc0fad9b54ef533597d3777063a3ec90d5be68dda5aee178ab56384ca8f6bb4b264afa083da55ee9b5455219af2f916d71d1e7784e12a4550d90daa252de68a4ba6b79b1d15ce1af9b665ccd9d089dcf31f1fd2adb4f82d72f75f9bc2e1363)
(br 74
(pk 8 42 0x35bbbc68b37325498c163f059d11cbc25396caf291944d36219be699b16014ce17a7c6505d68ca5df1c02a6ce26e8b31e242f4f99d5a295fa7d8d55a3ba2434e99d773194e6b4db1005cb1f79aadd2578a6e466bf7b865ad172b5bc5dca2ca6d6a5e3692180522cd94e715b3edeb9a7163054fde6948cd96975fae55ef733ab42acbe593abec7253498a52ecb65f4fa2d1e6fefab0fbcd218adcc87c51cd4f40f8ec5531905641a2b0994f3595ccc50a90ab3d45ea671379ba57704d77391fa5ccdef2ef16cb0bc02ae6ad3e337bb2fa542e6f5dc150a34c7f)
(br 111
(br 127
(pk 1 0 0xef)
(br 119
(pk 5 22 0x1b6d4535afe65d3ad1cd7132aec7705f251622271fa7cde175fbdc15)
(br 115
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 137
(pk 9 30 0x1db79fa54981c86c1c52e97ec18fd1d29aac6f8d3d6aa89c5f87bed0fec682d93b2eee482a0c7fec8e8e34b38be7e2e507c21d9ff3f672e441b2d42980714464da0d3d60f355fd1a507d671c4edcba6bd7fc3f3b0fe29659c3f1b2fcbf631d2ff060a9725f8767e34c3fafba764637fd3e3a13ff45e5fae43cc1b50fc7ebcb92fec87d5e164f8adebd0538cba34cffdc3b1a6a2f09447d1a5d60c70bec9c867bd7dd35558f1e35234fb2892c0cbf34d567ad8e1dde83a03e997e2dc861dc14da566c7414863fe590631b38049d8ad966d1a61e83dad97b9072f801fed3d4ea0a92a245f152747d4a3b38d1ecbe99057f63c9aa333afda5a94e178c3671aca3cbfcbe34c76511f4f3d4bf06fd2c4bbf05ba7aff1489cec7747869bb43d219c61d97ed126451b2d46f671453e0a0bebcaf83a15469dac757afd120ed92edbee4a2f510cd7bf63e23183ae22fcd)
(pk 8 41 0x1e6a28f6baed247f57d16bbb4d78adc093d6e70f5a8d3fc2dd8c2aac87ac72a52670b28090b0feb6431a62a546ec3f95f5e90d83b234ca92d85eeb1a928c7e639d152b70148b05eb9e6a66b04b6bd105bcd1e671490cd402d7e683c015059633405d2ab3d72fb899a6e669951a8f06be65ff6c7f3ab2ca68f4b30fee12aebca722eecab223b8a5248634cf337cdb2a50799bc416d2d71fc513a7d726f5fbdc15))))))
(br 76
(pk 7 33 0x195778a9b00acb0c7663c6a47a7a4f5e43cd29c66cd948d4d10b1b6f3cd6235b6d94ce1b5fd5e156b84d1a04a2d66499bf6234ea8f2ea4c4efb05b1d5e1500ba4014c67eb94b85e9f19463a59b5a2cd6b795b7ef765f337bc675634d7fa147f)
(br 88
(pk 6 36 0x4e311aa8b512c2aaf5fc7e4e431fabb56e6d899e764df047a9d06eff6bb525396f34ea9f1bafc8b5a934ab2c522dbbc5d7216e4f00a85)
(br 80
(pk 6 25 0x29ad2dc557ba6cb65f218d32ea253a33714a86cc60fcdbbc0ab2f8a5e68bcd2233415154b6f74aa7c2eef2229a8b65a74361d27805673d5770b7)
(pk 9 40 0x334376f33415469975955b1656b7b10cb5a696398b061892ef5a3c2ad21f12c72756ab23f318d32e8166bae1db2ff995a659322996bc29854caefe39af75f8cd3f4435f346ddead4fa556c117351643638ec4b3582cc52dc666f49bde88548b5a95778de8fe23782815cb0dca434f4d160e131fac187af0e6acabcb7152625254ed0ea499b1a054cda22f60d965b099883f2f81565334a42be96e3f7346e154799426395157a3527c44eadce2d75157ab713b599b165d4f9bca2455957a7c3ed6b47e32df8cc6bef36bbae4885ba1422d69d6ca8b4f4552bcedfacbe5b3105512e23335a55729b778b9c63ec156396cba6326cf0d6e5de2d2453726d5bb8994a38e4df98dc8632f84adc2dd61bdfc1faf1c4aa2926d05bb95f29663bd63947a78319d71ce107b889629784867a914dfcec8d5e121994171671194a282e3a4c86758a5eb054b2168b2e8650addc6e3ac793815cb1166c4a7563a2cc6ee2651327a6329c52253d4ce7e51017349b055c402ebae52e17a7c2e32a7c69b21705b5d5e624ecdad1a595bcadbf42bdc66cbe1c49c1e7ab2fbc2f73ab4ae52e34c2617a7e89bd1fdf5651bb))))))))))
(br 124
(br 166
(pk 7 44 0x2999e6537498fed4bcd0a28cc29f415d33116e385a7edd20da4cfcb5fec18110da5ac53bf3cf6ce9fc8042cc7e54719ee241b2c478ad481528fd36a2613ea5c165504719b8bcd16aa051633d1d0c16654bd9117db63f1468533a6d1c3c2a51db6653abe5d349a16baacc6950bb2f82af7378ad5eb9)
(br 135
(pk 8 29 0xce359cb2cd2693716948535a5693bcc1e56dfa95ca729ac608dd8356e9f79a2fbb3264554e45addcb5dc0b6d4abf8732da4ce2b396eef97983d86696b56afccaa51547f7f306d4812d9845aecc1a371cb6f7cdd01c3f9394e6fab58a148543999baf3e231d506604fc037733d2e8bfa43f988c5ac3c03fcfef9c27ad30945acc9051201c6e334dffc7e976921aeee56da16fc830595a3b14c737c6fe3ffc86673f90720c3a299593fc46654996163f5dd2e2542cd)
(br 131
(br 167
(pk 7 34 0xac15109d3adde6d3ba2b02b36ebce4d8a8cdbc1d586e861e9da1bb1041638ef3ffccc54e79cf51a2abba43bb3cc621546aeda56c4ffc70f5965387303afe97983751a6798995bbcc84e412c26bf42dca643369f3ba0b365ae4791f86f6456afd5f710dfe219731cb63f414c0e96e3913b08a47f)
(br 129
(pk 4 10 0xf36d8ef2f30a2cc62b29c72ab)
(br 133
(pk 5 12 0xbbfb99d770bd5f078e8b29dabdf2aebd9e55dc9565695)
(pk 9 37 0xc73c6dda35e14d97896b93690c995fc7711f5e147cc82431f9e66f5eb2a659632bd1fd33ff8ece31bcdd344995a46ebf90f54c76920d7f32a24ce2633baeac065d4ba2d3abbb2c1fb1d1617a5d9d96bbae5a4743f4853662cb3ce25aa3ba7a1fed96d1615899eb39ceb5dc438e6503bbaab0a7ba79aec569e94ed53f695ddf2df63b3e88ee5b32855261dcdf63bcced6aa2d77ab372befe74d554b84c6e034f433d580cb6af0caee8679cbd2bee0c6c897da68aae98fd556757b494c634c97453ef83b968909e5f1a609a3299f8ee9d92a4a62b52abe3f07b7c83994d6da6daa27cbc2366aa9dadd6abcc9c6dcb69ab156db162beadd6032e8b26f773dc4cd2b695211a6721b4af6f384c2776b48726e60c4d57d8e09e8aefaa6385469f76389f2eac2ddba21972cc585e93753cdb6d5109b231d6e60aff28b586eb2ea57a183a338e47eba6c1d7bea65ff74e90e4c1d8b0dc2f978c772430e1836db3b195f7f0f437578fcf725a0a27ab11797cab71a5df2d3965d25f772cdc90aff610ddb2fa896cb6794d7f672cb58c6ca3974d5526463af1f9fc39f6d9ed2af4a83c869d09a2d36420cae5775929))))
(pk 8 43 0x2e6b47f3745dd36fb0d5e4326456bf98cd6c5773795a042fd20f146f3298a45f9ee06b57f1587bd6b3afc7253ae44b20d78adf75557eafbb35283c745cd6b2c4bc33185bbe19eb545bef9c073a6f8adbbd96e98d4b1a7582db600d689cad6d29e955c52e81381516eb6c824cafea516b55ee0b5955ba65d5deb5a59eaf31650c6b5d40575a534f984ea6f5798d7f657765b0d72f3c76bc982a3ad65acb4e1a5c4b7b988a572e993c86631af5a97a35eee993d27772da2dba2b70dd60c8fe9d2e8743296c55f8e4699be54facbe3f1b8cd0a0ab890b950ef9))))
(br 118
(br 160
(br 132
(pk 0 0 0x0)
(br 133
(pk 7 26 0x933533ae4bf65469c9664cbabfc266728dcb3cf53fe53d78399b0b05eebae05a17ecfb3322d88ea8e49889d48faa18ebe90ac083d6bb784702b2335cbdda629ff6bf289727b2a24ce7d5cca8dfb6cd)
(br 131
(br 129
(pk 8 29 0x1ebb3e63f9940635cfe1edb19c5e59adc567e9b09dad5f06c2a43108cfae0413d9f902b14c61fdc84e160fe471b35ec94f1c63efb99057a678f2f8a71663dad732f07ea223dfceb46b5209edba6613e6895dbc23b9ac7f7d8e416b90964e4f21b06cbe5c85754fb7a8454207b5b5c6c1b1be277f5d9041e210bb2078f97fe997fc7f97ffc93cb2a2ce09e0cfb890161e904cebb1bb901ff665a0ad48eebfbc6ed7a826b904f7d0c6599705fb146671fa59afef9184edb527233a8b6c4b6337)
(br 135
(pk 1 0 0x2ff)
(br 177
(pk 6 25 0xf507c6d2dd3693db52b0774ca6451314ee4ea0ceaba6676b8ac1bdcae9ac3fb109e341ba292d494e1532f88c5c5941b6b928b937afa10259ba14ad965f)
(pk 9 31 0xd9522b638fea61bfb83ece8fdb6949ba6bfa94870366ef314b22aa216e270f83df2bf98f6c56c1ec9f57c8ad254a7e072418ad3fd1e438a16fb6c1c3ebb0f47f691f9dabfae5ea31d4a068fb16dba678e7fbe739d9e3c912a644ae8c4bfc263b0fb1c3d73296e16e3f89de7ab14cf13b6d8ef9a2659ea563edebae5c86d9da929d242a14c6e3b5fec8fc67fb93227448ec2ae98af8828159c2b72894915b1d64729e7b867cf528d85b9adf3b7c1a0f415269557c67530f8fd6456f1b2a118c13199b2cb21a2a3c3ff317263d6effb2d9ca764767e0f3dc85429d92b3e7630ed0c4f418278398f550fd67ccb3141dafe0a9fd14ce3e3d6991e3bfc1da2d996ff22e4fc9cb9df3ce4d084364d62760cca038b93f35abee9bc6411db7df20571cf367836df278edf2da628d0a7f99ea69335d933c7c3fc19e3358aceb769a41a4cd60b3cf3397e86c152b02decb18a75537e2d1164cb8eeb0191cab74ff04e24c43cc54bd76b95fe7ba2d92293a17a810bfc367bd10f6285bb992eae413893cdda1bc93df5d0e85834f5268d21eec2f02adb751dc4272259b1e765ae829ea29cde5f))))
(pk 8 35 0x428d635136974c4512cbab47aed1a21370a7562336b249cb95e7d6515f569b73044edd327995655e3f3ab4a3c5fd5aed5ee645cb1fdf7166fa5efe0fa7ccab23fb39aa13dfa12bece42b311b99c3e966757d85f8e3fe85693999e2abc6e4f47afe637159658109f940ec83abe731ba1ff8fbf39b42c522c7e7c1ae9936ce216fb1d260d74ccda4c7e2636fd27abd7f592bd5f1bf29144efb0df9525275655a6ccf1f0e3961c4dbec7f51bf3c7be28c831133b94269216f3ebfabc052e3fbfd1c16cbe95055aeb9))))
(br 166
(br 132
(pk 0 0 0x0)
(br 164
(pk 7 29 0x60f753fc670a6f6a8fcea635a25842d695851936fd6856668d3ad957b4a2c088933696d90b7e8a75aed7f8fe6fd72b44d0f51e2c95a1452d3acf457fcc4ea7aca9478feca1a776b45cad0ab8a6dca371383d2a428711)
(br 168
(pk 7 35 0x8332d3a696777eb6773546996bf4f17f642d2f03badb7b6c45aedd27a5e2b1f14659957984fbd4a174fc9e2b219ab2a3555d79c1a0f055e6af88c981de16716cdfee07fbebc2df7ba822f79d99c1675abd8e82b2ce3b2a557c097b9ac2edd056ac5fe03dfbe4ae5f2ff2df280cefd2a293211b988cd3685)
(br 99
(pk 7 40 0xd514cfe9b6f82e7c9ee9abc5b0a6aac516f7d0af0b743d2e98275b4d12a253bd36a9e6260f0da5f7f560fe38b67f45b58b7264db7c89e6d509d925e3eb2de70e22339b8447f133598f94530d9adba728ed22bd1d0e5488e1b06b3d4ac37133aca4d45d33127a2f1cc60f15a5dca66654ab6dee17378082ad7)
(br 137
(pk 9 34 0x4aac9e12e916e21dc7889bb64ba76a2dbae993206e4b095b11139dd5e116a06a3d3c47adef8447c1dc9f5460a55c69342518ceeadd761f369d61e9c6d54faaad7978e28a1b079519217d3a7d3b26446ffbf1461db2fb382f026ad833dd97e34049c65f9d8a31587f0fa76b620e990f4274787a0b0db3c12df147c4e12d4da6711e83c143b63035ce23ce4444e9e33b7ce736aec0965f45c187760c4e7e9f38348387a7194dbe1e72da28b6fabbdf04272df5e760d8f6441a3ce317e83a3ca6766735083aea7883b9d5f24d92c9fa8b0f1057d2d87ac71fc447c715b3e8768f4fa4d94b302444e3ab0b67d3b41453bfdae0f35582223f8c6990feda5973876e30fc6b7871cfabdbecf05b1d3a6d7113f283e278ba7270b543e17a29d5163f87245bc0c3b48114fb547256f248f27bf55c39d51ad20d0bc04ab1d99cfd8322fcc27531977e53469d58397b1cfa134751)
(pk 9 37 0xf331c590e098a912643d1ff7d6af8f2e89ceed2b26a41de13ac3e6a84c4e761b2fd3684b277e08abefe6c5784d1260b3c4da14c5a9110df9b9932db52dfeb113ba9275bc29313a7c26834bc65adabd3ad4f4fcc535643643305aa22979b426ed3ce4d1b9e63dbf129653e759d44655513b3da45e5fc5835acca3581ab02619adea8370a71df5795e44df179164a799fcca3531a7c0c521f1cf34563b3d5e891f86c0b1f27ecb77944deaafc7f6eb1d5ee9ac994267500b58dc4526728e6f51022dd39934f85cde8b2d9be03298d42d057fc4683e776a9ca7c2f647e3312dd37bcd9aa5bbd01f36337fc7ee9ba86b037f81c91c39d11baeed17f44bf58649946f337b687fd941e06f714601c1a6d2f6cc50f72d9073ad15bad49c61abbb23f199af866dcb0e59c208368c4819807c2b5f060b36b2cd52fdf1dcba8d7ed6a80a7c7f6624b37e164ac51b4d6af70da757ac333bfe76b284d2145cde7579d588a679e6b90aab305862565a2cdef31fb3daf27b619acaaebc60d453fdaa65379d7fe0b0161e9004de13416f73aa34094bb4b685cb6334db1375244472119b08ba8eb2635cf809f4c51c6b23f29649d6595ad))))))
(br 157
(pk 9 50 0x45caf787d74c4ab239bf298add37bb3cf56190ceec1aaa5d116de4e2dc69b49eeb88a4803c36722c0ee7e8b1677be0ef7eff17e7d36c5fd97eed2ffc24588afd14ed1be3483aa0fe9f117fd24726d6fe20ee5b71bfdd19d6655571218a31dfc86bbe4cf16c0e934a72fef4ac392ba42e3349a8988dd0a654d80b94110546f36adc4e13013ba89732f3358da1dc4a45372eb557f2185ba4b5c2694ebb23db4cf8714f5bcd9bbe7b60f813cc3cc7e996feda233d096bfc04ba29a6b3b23fe4ed09802f99e9ace48ab2534b349bdc160a92cd83ba3698d87ccd10db63654dbcc4e13313748ad861b195e7671af45184ccee9beaaa8ad2f056a5f6877994edd21d6c867f07a0b57b7c7e9eaeced5fcb345aa8d15a6c7f2c8110578d9c896ca70dcce5b46894ba6b1fc4e92220272733baf90e4431f7329eabdf22697f28f7d795cd0e67bde16387c464eb2da7f7c2cc58e39f3beaa1da0894ef8a77e3b3dc46f0e97abcd6dea54ba4c66d213310bafcca85014d82ae5ab56857)
(br 133
(br 131
(pk 5 24 0x5ca56c94c3ec34783d8e0b6fb527193d5f4b8070f5f6d275b54b6f731)
(br 161
(pk 8 28 0x1f6493ab28da8e6f0cc9cd134d9196e43f8e6fc4732b07134d5fb097dc6f3302adc858b3e8a372758cd5ba2e5e019f0d50ad7360f7656f9ee1f8319909abed6d216e25835657e1ddbc7e33220cdee8f23afd64464ce895d9b42736b911d6486d28f09a3907bdc6692add169b8512ee847307363f5660fa29f3ea5ef747aca2d73e669db0f31fd76df6581bf3a9bda9491bf6d368b2d9eaf7623de6cca2e11958f60c8320e1ea8abcd4725306afd64c1b29ac464038cda465951466d0999d72db42eb857)
(pk 9 38 0x274a258e17b3d260dfa28b7babc7604a6ccf0a42ad8044f740272f32245d3f64850f6d9d4de15dca223f23a54c5866eae4cc60d45814fa97d94f403a3426928f12c3d4ff7d8ccba698bb9ab0580d7f8fe6f3a8fcaf22db4db941e930ae95d708f3b0bcda473ab6d2f1fc1f850fc2f0215ace3b526c5d7a1fbf0452c729b513688932bd0fcebfe53076221e85c72d58e5372eb8396bee4d99806f747c7effa0c0fee9c93cfabdbf3dc13489b4d65304dc701279563d1c8995660c3ec1c7f36fb5994eaf4ed36e19560994f0a55fdaff1caa69d46ac720c5545bed367638ecc8d76d3a35ffdca59bdbf84742eeb6daa8b0f57f6183c1fee94a3e1b5e8cdff09ac329b55ef561737a6dcace165f5abc77ce4c834e31998f2f12cc24091e746aecc7fb3e9eb1fc49946498f932af8fdeea56a135aa6f7285d363575b901b476a17d235956502d8bb2ee97e90628dd365afe4331e3cc739799bada42baa34063f00463a0a3ec1c05949b013f12bcf7485db215b5a9bc66620b916c43d208fd457f82f936a45fc2b2c86f35feaf5cb58661631db3a8e406359102e6cdfae5ff946b2af5)))
(br 132
(pk 0 0 0x0)
(br 131
(pk 6 32 0x7b9d44e6b453dd26fb954d89d1426842f2de180aca82fe4955305e8b2f25494b93777a5dc5a55ec7592398a1de6db0172a8b7c761f)
(br 129
(pk 0 0 0x0)
(br 164
(pk 0 0 0x0)
(br 159
(pk 7 36 0x12ed222a56a8ee5d36d2d4adf384c6c32a5c6aa9d4511532a6456b057918a132ebec3d279054a93bfbd1f5277f01ab1c8a312f7e8abf8ffb49537eb628c554714ec72c18f856ce3faca3b1deedb0b9bd0ed70547e95)
(br 137
(pk 9 33 0x12af567a2a9495b23f5feaf47b6c0476e227e556e2c3ef70aab75b9faec7f1c9c48bb253cf8ba2dc2d80e538a29be9f3abc76a24e584801d6d2a4a2db693e0c677dd27dea8f458b7db7d9ee29347e938f5717c89c7616e934c6bb449da718fefbbf820f2d6df227d76b783916727d2990c4e6d92590eedd3f1e16126089cbb24e3db01dd6e7df20d36b092e807318f4659dab66a0dce87c0aee910c195597bbac00756f1676a5b85e0f9f22d793ec25b62325d3185b8961cc936cf40248bf68b1c916ecd5529c449e894b70f472c109c5f3e6125d38db66dd507ec275ce23c2094f8bb276790700fb6adc990344b5d097f3883a98c263cec0d8b11636c647fc8c13f45d00e1e456d3d5bcf938c830c127cee25491b2e896434b76b96775f2777f92425f100e539d6256abe5142f0fc8877768737f8fd177746dfb3d5ae04181d6ca63f9da4d7843ba2c2a75bf041e718b67dd909f8a5774fbbfdae1e9667ced97c384e264ae91744e2dc54751bf)
(pk 9 42 0x66420df119c93bf012657f1db89aace93586af0afe1e9d6251ba2c6bbe549da0aefc2c1e43679e1199d99c8b1bab21c847f2c1f7984e94f3659acd8b69b3acd6a5375a59f5fd631a9290a2e7c14e8643aacb5fe07dbfab0edd111da5b4ca7f9c62a90dbe76f9b994bde16abf04135d6799299636355da6e6ade9f40ee88ee8749449bce4142a9a5ebd1b837aa5484a467c0ec3cb4d0edf3d6276b3152abca932cac6b255e8f876691b11bfc5314e242f4da146e318b5fe2669275d6f08dce462d56dbf14c1db2efc8b0c5199cfa1f36cb879c59d6bb6edf99cbf1f4bde13f823457fb0c7f03146e83744d5a15a44a3938eac5bf0f837be975fec19b4136e81593f4708e3caf4068f11c6182cf2da6e2af4796c71473b1b3149a37d1cfe2df8437220fb5423f0fe19c2d101b1f21449326b44088f5f3388f2f1516b2d26355e3a54f57cb6dae177b9bc15)))))))))))
(br 160
(br 132
(pk 0 0 0x0)
(br 133
(br 126
(pk 7 28 0x219bd566d0fbfa736dcce1b0251a41058ccbf921db7fb649afc2964090aba2d4b85fa0a355e5a60a3ab7b969878662ed76f12d7f528ddb6f3932bdd48d25f566b4bb6cea372703c0dcacd)
(br 131
(pk 9 35 0x2ac59d534b5bdcb5a94920d3d370db53557312078e89356cf469d64c752b03ca453bb1dcf7f31cc59d60b2c81f750ec4e9fe0f7ba4d5b50bc2b1db069ffe62c96c98f36a6ac4e1d12c2f36aff49b3ce577443709cbcf353a546f8ec720f691580d8e5a5913aac26750b64e882c3a1b79eb8fe7fd646b2cbdc4b166aa1e93dc0c56cf528b9a3e65386e1f3935c2d24529514beec196572d20b169eba356358d9167f248e54a3f8a5d61a8b5ff37798743cd497716add24ba0b5584f1ca32f06bb2d47f059d61b415ff7660493edc1ab5772276b8adf3c581275b529305b1ca71dd769792dcfef504d12935d8dc7f17716a779b11777201e2b8b13d5bcf7c72178fe956bfd916397ed6faf4523ba4c6f9bbebab6b90ca779a5ebb1ff6c37138b3a9164dfcc6da2a5f702525b62b078bdb2430b007b6c497236edcfe6e36c936e2f74cfb1e9d57fa959fa47295039d36572f3d73488772c4592c543db77c078f472f72d61)
(br 101
(br 127
(pk 5 12 0x165a87875fd0b9d5160b3e974c5f6328656bb25d3152b3cf5456a36591)
(br 159
(pk 9 36 0x6a599b299ace7515285eb325a8b44afc0bab0b93d7f2c83daa88cc1f41555163569a336f9b66c1bbf299e32797eb997efa3520aec4694510bc9eacb482bb407e0d151aae8d70a56414266adaaff41819958daffff04e56395f82c4c3570be4c94ec1c3e532b5e84f12ff9d815634ac940596ba817b619fd814bed1906635a86dff00e41d7f8dc261ea8a2cb54a5d1fc6a56ed191bf065a377ed128246a7305932f194f5241506db02dd57bb70272bdf2aad476358505b6f1c0784dc6b50b0b968d6ac2b3b29b1c8339809bd157b7ff879ffadb7d8cd9c6a22d83b2530f4bbb701f0bdbb790a7902d174a2a6fe46d9912afc2e75d26dd561c946768ed7a5363bfefb338e86e5fe459496a14fa978751f929348d891d5b545766df5249ab2c8b816eddbcbabfd4556a705d56ff8ed8e25aec17a9d464cd49d4fe6929d12856b7d9476ee40a9d3b739ca62d0a32b19b7c6eb91d8761f644a138581f39025f7268723d1ae6cffe9a146b9c72e474ea591709c8afd8473590e46c0b0fe5)
(br 129
(pk 0 0 0x0)
(br 163
(pk 4 5 0x172756a261110a77507e9)
(br 95
(pk 5 14 0x1cc4e5afb7994e25afcb24512c7209bdb675)
(br 102
(pk 5 15 0x3a9bc0b1ea2d8ea23b5ac2e611d8febf1cb6d56f3)
(br 158
(pk 4 6 0x16610bd8f0a06eaffe41)
(br 88
(pk 6 18 0x60c5ce0cddae2c664de890f44a01c848ac1fa6f29da4ff8bc6ed4625850243c370b4f9a5744e75)
(pk 9 33 0xff8adf6ab85528dadb14a35bedbd921ae4a77ce1e905fb43911756da2f1b624de9b852340c61c1d3d5dbcf069f16836e4db0a7c82db8d37876ff658c26f1e8073094bec87d8ed253afdf6a2ab528592cc35453eb7de7bf42b6d752c8d3f49e5a25983a21643d8301a2fba6e17dcd84937260c740d01c4a12c4f6dc5a1e4374d3e3f44a5319dad7828946df12cd417644aaf0e94cc1b087a7e948bf61487d60e530f3932c7a5381e361c8e6da670f4a76f8741bb90b4bcdb899377659c71ffb2a217a2d2f45d245acb4a6c3ad4b90d8fd4dabd17ee143904f6fb6d60e66da42f289a6bc2fe0d4b370befee9309ffa3482135eaec52fb196daaf39aed7822a46ca6412fe4b46416290987d91657e0fff81f5e410f89628c25a81e3a0a47b0a0f84de38979b59b75fba62cb585a24d43bb636f83492082c36612135d8b42e6a1d02472296f37349653e921d375d03ffa53e258a68f51236eddbc271afb638074594e048c30abf510bd4adb272ac6e17a6cd25ac408c8074952edc4e2b752df68daf351be1f59920ca61e2a9a76eb939e2b1c67e96f859749baa98875b6ab75)))))))))
(br 161
(br 127
(pk 2 1 0xe647)
(br 165
(pk 7 21 0x5c984cc572de37d8e65546bfabfd929cd8894e1541efb297c2660bb35129f98afcdef8355501ef18880acc8aab90cee6f3b2aab5915184ae4350d8e225960f21a151a454066d8e412990a3707d286db3440faa9676ccbdf111d1ab1072df0794ef339b1c3bff75)
(br 135
(pk 7 19 0xa227df639aabe0d19b49f5b66f9bffd66456af83d7689369f482a2ecdb63fb4df9361b1f0acdf6ddf97e44bfd84ce6dd109da94a464a762099846edb49318504548cd97f0a7d0e5841b331d)
(pk 9 29 0x1f5ca8837ed9bd12dc207ef83fdf394be454df3303c37455507fbfa4cbc65370abc8abb32195233a9a0f3879155fc66ececca7c3b2b310745f8acce1eaaa4b0e9cc86172d30259012d03c4b31218ac2f1a596fedc0c227e8032b6a738cf7a1b298add9abebf8eca306ee4269f317f4b9fb2bf5e591d969f50303f7cbf738358dfd486b4c6b223f7ff360dbff4696985d762f4107628ce679ef9699ce6a1bda9be66531adfce75dabe298ebfe066336b91bba8a6b23704d25451a3b0e4330e86c777edfb23789cacd4081e07b78f396988b0f030076572296aea51a617ed09aecd25051986f0f766d4a0ab9528cc5209db81f1bea6c21ebfae5d437f9c1be8b5cdc2804b297b098ed94a3081b97df97f9fc1eb784be3fc49131ab9310837e0422b4c4357c8abe710efd3e35dc88626b7c076e36fe35fa5edfa2379c9b8d6fa1b827db2d31285ad6f1df8a53e390de14a22d5304a97ae51a6e36538decb3386ca612a1a9414b7bec038b53ed65ce0c632f095d637a9c1bb5d118d54086e1b09ce4a72244a145ef4277fcc228b0c28fe14913c6afedcd5d40dc299e9))))
(br 166
(br 127
(pk 5 19 0x18342e1783c17799f527649e419752f4f9d4b20f67a7c8b485b726145bfe6247)
(br 81
(br 135
(pk 5 13 0x2ac9eaf33a7c05e6e51c93f36fa8443cdb8535)
(pk 9 37 0xdb8c2722716a5c2f559b7224ceb94f7ffb7148eeab3fefa60c7a00c3ce4a28303db7979ee3b36c92ac06568d10a1e4e7bb7856dbcb325e0910c1e5a70d9215d4853029c878d7a4cffdd3212abd2c0a8d38483218ad9c3d16d7c5956ba59db0df16616d912bc2c6dcad5ed53e33a1409464dcaf302dbd0f74cb3a691503daa0a1b5c94a0d8ac1ea241d2615dfe6f5fd9449267225a7cba6fdc86e92a24f4726d5c895764e146c93d281e37b72cbe88d2d2207da80e165978cba3c807f71d3147f5158341b0f0b409b7078fd7bb092fd1be1e896dc474d03f2ffe1c872df0a2ff028313d1bc8d97fc53572896f8e50a7d3b054d9956e7ba1a155e2571506aabff22a4194c563b35670ceb956e2d46d94fbdcc241a07d2a248a97286facc103cac2b6a07c280736eba0a32b033fe0b02bf970730a2781ba81c2ce1e13d119e480c5ae9b7c0f2195242596708f2af069ffd2dd35ffb8ce0f1ca0c39828881e76298136edfb9b27b92b0b966c2d0acab01b2220cb53e8a47f49459da3b42b6d7a3783c4a1583d233685016d9c876022688b1d9cb0805a44abf279d4ed184ae2493036cdc972ce2cfd7fee565))
(br 91
(pk 9 31 0xdb1297516378c21d986fec96408b4ce12ce48bdba34ea016dfb7af157653edb3a9ff250fd2015283cacab6dc7f01168b8df265da4cc41619f6ede896fa141e7536e1a6dd12854bd2a88ea4a15b08fd6aafe6c57b78fe62931585a6041ec745a88aec86f8d6fbcd26b9024042d2f6de7b9416e926ec9109307b7cea1736ab0bdaa8b1163afdb662d40d034b2560fffcf5b6cb42d1b6f85b8ef9ca64c8dd264249e7530be77fd4a3edf36fccbeadb025cad56a4934cdc85a2b1cbb46dcb5ffd344db51d93ab95b6ce017723933edef40b2caac731675305aa22592d12e93ea52b52991569418aa80944b6c9d4ced35ca1ff7db6615c9d8d4592d2b22a6a35e9db6cea15494ce1e558e12d6dcb97509a3b808fe2e15888edf5836fd943f97a44825494c2daf33b1da5aa930697eca499d8af22833547)
(pk 8 32 0x4d16d937d267ab12b6d6653f16168bcde8d7280b3d5e44ae9ffdb9c24285964acf7752bce4015d0bd16610c3ee2b67975733e659100dfb94eb361ee5a373aecae4039740601a53ea2c8dd51d73ee5f3214f79b17005ef650ad4b1db6ab06a264c590b117d64163abd7e8b7b9bd56db6a2080d2e29b4b309321b0b69adf1aacdc85ab9bd126176e0ac5c773b5b7612499640c482e2dc705306b0755b2b9459b9f569a6a1e158080c8349356705f48fa8fe8509a7ac069237b2b93096945ffc41dfb285a21dfa7c65392f72c927f0b4893e223d37c6d674193f26590f49ee51b3547))))
(br 171
(pk 9 34 0x42bab7888b5b6ab5f97e4b97e13efc3fee1786e4be67ff8fe1b9845a8675d96d85a893aea686e4a44b84b3b7469d4dbaaebcffa9d3f165799808c21b472c8728eca429b7655d2e73c53afd5e160af5925f4bc0be892e552f6e11049655e2530888b4a97ce3e8d8b3acea579462ce4b2c77ce4c9ac44c137b28b2f193c35f3a16fcaf334f8083e0d339d58839592992feddd32182692966bc9791468ce2cab4711c5e5fb0445b5c2983896d825db865bf9c20d65a3452853090dc2f969b6c445abfb2de0e4dd721b42ba8bbb247429bd753e0e49604bf1119ecb1bd17a45df904053e70805894c3743097d95839b75a6329fc6cc3db27fcbac70d89673f52f4de2f594db636443af60d4e2ca799c726090dbf44a0d74c363fabca7550cefaa7c7e84d5e05f218b5963cedcc1068ca37395f8cc6f5599cea13588585485486f2f4bb5aaec9b73f8a95f86e951b161bb6e4adb2f5d48970aaa6dd4d3e33238797201395fb6e04a7db6751985f9e4e6791e5414b6e6f22c9c795f99462b4c97d91d52fab36e95cfbd011748bdc7f171722227f938ce9752b28355f1167aea54dbb057e37b1189685a2c2f0bb5)
(br 80
(pk 1 0 0x65)
(br 202
(pk 4 10 0xdbd90ba2c4b67a34c48e0f11)
(br 82
(pk 7 27 0x1596ca81f364e851fcde1d6d37b8ec2e6defcfaafb1d26cadb2986f298ca0f4b99f6e511cd54a7314a8ec07bfa1633812086d2f0bc03a2cc4b49c5ddb5fb1dee1db2fb309f6f502ebdff199b68ee5)
(br 207
(pk 1 0 0x47)
(br 217
(pk 7 18 0x2711498eb2ac87db67d16b519abc591557f98cd9156d83460c28955e4dd55f3b69952068faa5ac54551dabe973eb28cc2c9b59531376556af7ce6167afc05ca47198f9d550d7643556a53d606c9c550f6a60e76fab699f5be3329b295805979c52893adbe08ec5193c4b09d93d52662aff3)
(br 227
(pk 7 37 0x5997a2676b264a90185a549edf7d6cf09a3512850681f4a755fe6d56b95f985ca4e4719994dbfb88f5e2cb54100b429f452756b4690757c9eb95fdf595273b3d2e7aa0a479b5580985ca335fe5b1df601f0b41451bb327afe979b3d55eab19afc11bf55a3939178e25c9ee4cafb30b9497027d2b)
(pk 9 29 0x2d0a50f6fba685059abb71f399371fd953e03fc7c8874d949fccafd8e852a5ae4553a94bf839de71da245522a82a5e41297d3ee2ac755a9706db01016ca0799d12a2bf1f26c1461665e658300e07c5857535ac1f49d5b1c45e0f0a11146415941e971da0c850136b60c340909ad4ab3429eb63b290ca5926220fedd12977d6c745a97c20859ea042b9f6dd907cde751db52ab6390b7e2e019442654b305aa1712cea57e610ad6429580beb71533cd9d42f06b1c6ec18a5b6d561745a98d511e666c9933b2a1402a5f25dd4a9a4a32a0bcca6c705a158b6ccda5e750250a15810892aac86161ba6c3ed1967f946ac049b2507f812757580db6329aa30f1befa9ea22acf99297db6832fd2eab0194b26c5d3f55003645e7018edaa225fa9f3a85afd4aa39e01acb367502486c1c065c8f8cb0af35594c9b0bafd3e7ad2b1db6cf1d05a3ebf8124f4b906371d8740b42c6aaebc2b622952e376aa35b63fa4d9493ab0bcc516aa8cbed71520952c72994be0d57a7c1e8e1acd9f42e6122afb338555922ac70bcb2ca0d00ec1a7c4a5a16dca2cea3ebd41e624795)))))))))))))
(br 109
(pk 0 0 0x0)
(br 131
(br 82
(pk 4 10 0xf7952129a2a1cc545b602e5)
(br 199
(pk 0 0 0x0)
(br 121
(br 129
(pk 7 24 0x79d723b8d87b2f99cca513f37c6e277a8abdf431be3fab65f14994df9b60f120f4fc6c526d41482cb0693df587ea67a8ee756a456433f8bfd0811459cc77aa9c638dae41e3b8a63b2fa6099ebf263)
(br 117
(pk 8 32 0x846cc4c3d4f4f58761396e6d5fc9ea20985a4489cb74f4da52e0fdc1b0fd0fce21db14c6cce78f0c5ea4f4f4821d00e6d303fed1bea236629131694e6a9e9b49e093ac7a8bc36f7deaa22927974f25673fc7ae9306ce3ddae7aff1bf16d6105fb42bf8ecfe3507f4a8486d26d511167e975b6bfa99352e24993aca51789ee4a2a5358ff97c05ea2a63b7ed3d63f5a59e035cb6cda04efc53cc4286759af119e7be3f1197c6cc3edb32fd29fdee7bbe739d8335bd67b89d9e4180cfc4c8db538a98a772ca1fb3c1b1f63)
(br 108
(pk 9 30 0x74dee3ec8db97a94d2452359eb13ae5b6cbe769bfae2631ffbe431aae624ed1f9c2acfdce9f32139ef129220fae8b839c25f6a71f7ee0f6db2fb1d3c7a9dc35fe7154629ad529df511904d9c1e4cb5138eecb1644cf4db93426a546b63351ab73d4d32dc7d7fa0ad514d2c577dc59663fcaa2eb505372751dde17c99f076a524a7f7174ed74da94914b88ae2cce075ccff2b763a79bff82148261f1e7f74ff56e76b52925393f991742ebc23ef50e9ac9e6771455cb070a6ea304c774b78b6a4a7491e8c7290f5d6ed5c0eca1eaed56e1d35ed8a7d70a583b5c9d08ca1b86f3c59b53df7491af6daed4530f1ad089e88cbeaccfdacbfeed74960e260b74c8a298e83b1eaa8ecf76a23fddea3d5eefad1e1635926a92817ae6bb7c3f53f2f91e774303735d53aa4a1c9a0ccc5290d4165336acca97dc5692d244edb8ab732b585365f3ec7e9b71644ba8ebae09e0fddab8435b54c87735915ea1e7ed74d97dc5f23be7845296ab8b2cd5d3566709d5aed49afdd5ba8a49a8cee9fe4b70676d080bd712afeb92ebe4671dfde54cbe074a4d7dd8e6c2510e3b2fa7a6737f3c5236a48a59e3a36d137cda533d536d6459af0734a7b8895cbe423b1fb8b5ca963b299f722f)
(br 110
(pk 3 3 0x515c8d7e637)
(br 79
(pk 5 21 0x338c58e1b65676d37cef0b5ced6979a284f72cb2e50cfec1c563b8ddbe29)
(br 99
(br 174
(pk 7 17 0x20b12a2638f5f721826b567874b93d65b832564de961d7cbc655bd51bf61eb3696ef38b1df6d162913bcd452dca21e14d1b2ac546758a4594ac70d07b074484b751dd89120ded98b589a4b5dd3)
(br 98
(pk 3 4 0x5fe62ab1d9ccd1)
(pk 9 28 0xa691aeda23bb7e9073eeacd5516a1d13bedde71dbe65b957598ca7736c3e7f08cf84673283d5bbb30dbe57f35b11065fdef2dee425ab328fdae4caadcf53aa2de11de6c4c3fea43fa9c7ac7bb38eca905a29734b451e5315ba6353120c7aee41ebac96fb62b79aa5826ace6df23bdfe10711913291ee768a4c6d21b4147629dcb2a3fb22cd4b34dda69b1996dafe7ddfe8609a898e7f784c5b62973972accc486ab4f3ec43b915981a86b9f73a89c77359ce263b28edb523f9b87ddc8f52dd7f1d8ad8e5cbdd89942b4197f02d7fab02d89ee7e5cf10799e76097564c958878e317db2899abb61b8feeb1aa264e55b1d3c29a0b20c9978cce9b1f8377f8d6fe313b74c3f84f88d53c20ed71e884eab51d487f539543ac799d87a2b415d325b2cfe41be5567c9724b7f925b2d366db1d36f0b283e6e2e7af39947f63bcc4e551ee8389c6b8ee273bc265ab130fe18cb756e9b0faacba26373adf2cbc0a31ca66af0b6c56cb799fd3c96e523b841c7aabd494fcc83d3ec4d3606f993c664cadb033a29fc9d52da62b29bcc20c96d342ddff14d1378df2e9d107ba929ef43edd63af1ca3fb4867f46aac4e0fbd4fb9b14eb84b14a7f9ced499419139d62b6bbcca71df07)))
(pk 8 30 0xd87ba6cf7b800ed44cbfbecedf75c8fb135c9946c1baccf36d06c9744f52194be0b717cb48dad5be0c83cca1b353ae2551fb6d8d515c57fd51b6b301eda99172f943768edccb070ec0f6a897ecda6704df77132876d4d53d5ae652ebdefe14646545799f676e23adfca684a7dfbe0514c3615fb894963545159f7ef2cc370f74899e6770da7de0c83fbc92e4f7f3516b9b1724b36a89ab73866d24a4a26d539ee6a1b63)))))))
(pk 5 27 0x953dc165b2a4abd58e7579b889c7f30ae483ae4768c8514a6df4398a8b6d5602e5))))
(br 121
(pk 0 0 0x0)
(br 157
(pk 0 0 0x0)
(br 101
(pk 0 0 0x0)
(br 113
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 126
(pk 0 0 0x0)
(br 127
(pk 0 0 0x0)
(br 158
(pk 0 0 0x0)
(br 102
(pk 0 0 0x0)
(br 81
(pk 7 37 0x398debc5617ab713bcca7d368c808ece987988e73e42292af8b2c3657cd95e26bb1fd8e0ed4d5f6f83e1dc72098e6e17abc258b1bebd531a876bef906c0c5571021dcdc52fd5f651c21311fcc68f63b8812f91384d5ee9a3edc2ae44765694bb3c16e5)
(pk 9 42 0x4373b20d7d83c53a15d9055bbe5442f478fc4fca3310fcb5e255286d0afa9b394da4199d4aadcd6ff4bafd245a628b0e50e05aa308f09cdf3932fb5ea3482f312a2c2b033e1783b40b6b8bcc8b87a297851072d27d88fb36005851afb3aa5d837106a990b362d2906d44dc023a4183b3fffc73e58a10ae2708b5be8b1b58885bf6f9cdaa8b874d80c50e98d1eb23639c485d9cd099d646df58dc5a4f2957b976c2cabcc6f912982adc66bf47b6e1c36fad549311699d4a8b3501e9a3821d1c4737c4e417147acc53b466da11db66ce6c1c76db90615a3c83385b4cc60951feb7fc9e60f5e11d5f5f218fc67644711ebc8537d311f888a8ed457a39388fb629b8cb9cb2f55727d6382c0616ac2ad1e1487e56509f4732a2d36fba4af15b85a4e0d4483d1c7f5db0aff3687aa2d5214588fb6c733bcd72cf05a6e4c22b1e1405651d7223b2b3c4b8958edb5947329f5b7bf6905b95261b13)))))))))))))))
(br 166
(br 127
(br 111
(pk 8 31 0x16632656a98b7484c642b9e1bf19113e703303b993121b20873f195a63196f055aee1138dff20d0b245f6f65414c47711055a4844eddc65ccaef4b197d653a0d7cb2db4cd5e716d753713199f2d93cc2b95f97f99c3097d0f5c2f9eb6eb5c6129e9746f60b75aee346b0672768c27d6d1287d025a8dc6754eaff3b4da9f6ab74444b7238e59f572ecefc8f0683c44c2bf5cabfff0090f5555d30ad91a4e939659bf5c87d5518f04a9642456c3376ec1b8f7ce2ce5f12fd17c1fe530be09665e67b04e35f15e9638ffe2deaa34b4cafb8460b57c872f929859733a59c1d083eb26113afdba4bdb58fbcc643d1701791faecaff860b2f6673872fa329e08df5f79be708b774b65fc6441cb7caed3a5b30afc3eb98af7)
(br 167
(pk 7 25 0x21c64b4c14f5269213110a84ba2a641a41c66fd65969d27ae597cc28d379e692f9c9285f5696fcb148844d3a309f3b7afd72fa2e9864cdb9466ac64d2b21a56e1531910ad9af5cdb8856d9e9d61b38b2855b9afb7978c146a4c6ccbaadc1a4e06a3d86bf181ecb5c844ed24461ddef38217)
(br 109
(pk 9 31 0x112be75aede11741e451e93694bc859c2dfbc432436e42337d69270af4f364c42e0b7bb3e7c1d9f7cbac87c09715087bcdacbe72293bc2a17675f82ccaf7496ac335895360319d6ca6ea9cedfa1e92eeb6189a2f9ab0520e19e7bae25856193e716e266ff27ddeda20f762ddeb52932c82aef6bba66ac312c196a57a841ea7ce49f596b8e5166dfa1ea2f99cc48586828abb72ee4e3204c5573d97d3d498ba1a2b4dacb38bb7e6b8583e0f27c2cca175f8cb642aa11071490eb81e32f90923e41d64eb459b0745f5ea4c52d75d898a81e578cbe596b66d2d02b5bbd35619885c5a03610b20d1e517d0514afd7b2e38e48cfa487bcd665168953603b90c643d0a750dcbb3cbd0b319b2632dbb6a6d7e9d5c87cc31407b8c90ac9aa2cd6bd7ca753ed1dc564f5c96ceabafa2f7c6afa2f85c7931414c61b15a2985724f4eb2fb0da5c1)
(pk 9 31 0x2c96cdd682e438cb2fbbc8e4f458b7da156eb127a450a0fa33e182dba17078953d310ae32632ddcbe4f08d691ddeba19586c65f5be71583d97dee220a9d4b516172b5de935d239c10b7750a979f52659832b561af4b2161783da49e7dad2eb2fb197791c727538297a1516da2b4ad0b83dd65a853ea2ce0889082a0377dc98c807e5f5947e32633e65315ae98ce97c82d153a6a4f5c8326d23bbc4c01932f905a4d4a27429aac9b4d62bc64c5b7382b94523bbefc5d23b098ca283d869798cfbbccd55f0638c8fb4cba0abd3190320ef92d1489c1e0b60e849eb2472cafd1adbf79b5724531ad18c968eb72479ea14f7172b4aa9ab0d67bc4e69177b95a065696a2be48ec21af19429890736b6e4f61a484d72b261451642eb66e7c3745b8c82a9785c454a750fb8ca14d9ac0c1ceeb4d85ccbe268a75c64841f328559c191ee4ff2d31c65158617a2c1e41ceb3e1e93d65725c8b2066dcd617677fc169d4588b2d692fefd7))))
(br 133
(br 137
(pk 0 0 0x0)
(br 64
(br 135
(pk 6 16 0x7ffc7f0103c875563a5e799b8b52622638cf7cdf55df974d4bf35414ab3963b462d0b0b457)
(br 119
(pk 8 25 0x561f0c1b39eb114bba682b580d909fc2096835d00efc6d33889cf1a2ee7827977519f0c597bb3b0c457e73a7d269ac502e358780a4db2533511679d5d2fafd865dcb1adcb94378f88b6e2d3d68a5326467c3079416a01a8878a256bf01110c9ce0f97526fa05d9dd63710772ca497fc52a29311235d53ed7729f8b206756b96493b2d6393ab5e881fa691544b3d5e3e290fd5b61a94b2593c88bd62d8e67c2a6d91b303cb0b59415f05b2f37664c93ceaffd114afd4a6fb945f00cfc2c51110df842b3cb5ce7024eb28ae80deee533)
(br 81
(pk 7 32 0x105276f83c1af7305128d148fe8b3e88916de3724f5dab4b0d17c6af599ce503654fb2d5e09416edc1e69df14644dc80cd37e2201834c1219151288e5b46e58b059b768dca8d51d7011476f3e93372d8ac6739ff83e2b82d0ffb746982b52c44eb182866989149bb464726a022b0ae4c2b8bc304ad1201d72d7598a15a4cdb89c875e15d12eaf3)
(pk 9 32 0xb0894a0486e9a251a6d5594444664e8b309c91a57d5a5c1f613a8570cf5e9914659cb7b82c3c378ae3b80aad2e6f998bbcc1fd9c3693d94b9776e639749e8af7e024de8d2b03f470c5144b5483459b9b57e02e5008bdc87e8c20b8cead7255bacab5bffafdb77286604df0b018572e574a514d455b520f9345b95b730889da5b4b9c62d1ab3956e73ace103260f5ffe148b4cc021ac339688d7b31449efc696417a48d36819bd64ad867084ba2d4625309306268dc2e5975a35a6808e2b677ca2dfb93a816c26f9fdca0aecedcb267638d9658e444183e56353712aa69d404c2c370945f3d6e506b6e1730d9fa6592adbfaed5309aa2e3ae4c04457fff0d564ad4ad2973857e759742e023770969adb8186e012cedebf0bb54b344d41f23149d9429449becaa26d3dc57078dd7e616dc44d76ae5691942cfda3))))
(br 112
(pk 8 34 0xb62dac01cdaaca4298537cb6de16ed8ccca5d314fa88fe7510b57ae934d73ad1a3339c7f019bd969f1b8a4dacf456d9c86b5cc2aacd7a2b90ae2a59a48126d469d6f78503f6cdec332c4964fca292bf9b10b640c9b7567abc856bb48ec2c9dc29d6db57a74ea971fb4b3e8b2c7f37a34e46f5f8db44eb1d90e4d30d373e1aecbdc7eb93abc3e65ca6d14cc6f1fd56f762c2006165a750acc5ae73b7a24192e9170a07d119674abdb1fd3e3f6a1c8ab393aa74a2c76ac36545b3d5e9f1bbcd36628593061296d0f9751c29052336931df2d2e8fe9f1708653ca169ca8fa3)
(br 70
(br 132
(pk 7 19 0x144598531017b8fc8f7e82945a9bc663e937b8edb68d114f86e85a2bd392f443ffb386adf3a19bb32d826912b144b6937b8fd3e67579a9d4566dab0f0091fcc2d88e9785560f498fc05122e29)
(br 188
(pk 9 26 0x935165578df360345529b4c3531d9b79f93bb66ae96b8cad63ce4c3ce64de16b6e9a51453f91da305de6c24e885331f82ecad1b5c3f8adea535855690fdb852d48ab0d8e619d20c1e922d5585c9d974fabd26ecce1691998fb8cad3d303c3307b780c41e9b6db7384835cb3c0f35d78cb8e8ad34a647697b8f8c1871d2edce14fa4c659b68c651b96bcc61473b36dc08e342f9556b9b4dedb9c93612fa599ce52b8f6e9323b4602e6437292598956650117bd497b9a87c7fb20c30a6f35e4eac4a621bba85c37512d05c0bcc148129cd97fae51a2b79809d45a255780dac1ccd8ce283959aa8f2ab5c9ac19308ad94394768c0afa23939db52eb9024eb8b3728eb8acea34764a63f9d4723afdca5b93dc0965853dccc6919b5ebdbd9e02172c98e4f14b27e59328b51acf1f96581c04a68b3635a6e7f6fff)
(br 181
(pk 7 18 0x1143f986e594b96df49b4d5d30fe729f1685a6a2b1fc041a1761b3d3eaf22328b57326693f7b97ec47d50516a18aa6d34f4de329b0ce33293c73b6eaf12d40a9f7d4a5b4d36a0a6520dcde8acd6c8637e3947)
(br 97
(pk 6 22 0x89899357f9daf300e7999cd8fc792eae5ca1fc5cc5b6d183ea56d894e71ff6e1996aac0ba88d7b7b2f7112d9bc4e33d24db951cdbb4aac02de2d39)
(br 202
(pk 8 24 0x2d374da5ce3011174c1db298aff01fc135b2a3428ad265c906828eedbba6dad1b4d148a655d91fb3d86ef3973a59e70528afd68c775d8a4a276e9b4d5d078522e5120c5a5b3907d62ecba74526d347711310887744ed1ddf8a5b968143bef3852ffe1dcb72fd69682947a679dd9676e11d341e3b9385c25390c68968071453cc8447d7155e79dcd11dc527996b8a9e6a632f4c970f0bb6e99)
(pk 9 37 0x2836babcb671bdc2aeca6d4a0339ced5e4eb693abf483b3cbfb979bdc37e56d9676e03442e09eadb6252fd0126c4f39036dd7201f9806e70bbdd7400b2b52db037ba35127536b6e935c8e10fb5516a50685eb9ab39c0b01c2956c4627e476a1aeb8dd5e76a4a94c4773abcdb61eb09b3663457f8cb26d57b9ce172d1943bff8fc6685317b808659d3fec2336aacb689d51529ceca335cb8a83c55299591e2807ec86089a466d164db7b6dca3040d169aab02cf2497adff06476607784cac1cd8fd117b806046a6e7589556db6b968272d29a35232018d16cf7a3b70ed6ddca8b6db5d569d6188cdfae899890032745995ff265129d9b57c14db996e43990fedd122275a35860f37d26ddd4f307c99128ac357b4d5c9eb1fceb499d5b602dbc291dada307c6e3289a176b88a5a2b0ba2d276edb4e91dca6129))))))
(br 76
(br 120
(pk 9 30 0x5a57952dee1f638359d4512bf1d54a4c94c3e54b37014b9ae75c706b4aad9c2dd97fe15e598b6701a7ce7511467193d14ddc2339bcac579ff8b6790937451462b0f22d7f965d0d2ce658697eb4d4148aafceb1cb7eb1dbe28cb347fb3c990d9af5ed19bde8a22d370b2c87d6c2b384d94569ad433ffc7946acc834ba979d0cf566f330deca512f59caf39b26bed9d4f7533fed7d25291596ec2b051d7ffc8b751bc94a61e59307aedb45329ae9a1b01245d59676cb314a47544974d4b60b328ac65d763b7cd7b2759fc8a6b1affed182cdc6114b5c9d6a01c5cb18322fff64ffdfefac7922cca9719b9c727fc34a6bb2f46cea9d05a29965615b52cd78cbb28adb1bbdda4b216c1809d6752caeaedac2dbd5185fae7fdd8527564d4fc9d658a7e37d4ce07fba5cffa34c27e5d278343fcf194a2b6391bcadae2d6a2d8b42c7fcf20b6fa34a64f785cb5e379980b654ef4cafbd02cd4ca029f00caca601b083ee134478c7dce29de9efbe7fdeefda2d14bff6074fa34059c6719e8aed99b)
(br 169
(pk 8 28 0xcb7fce315bb0b5c2bad8ee61a5215aceb378a4c70ae0242ed9385ad73580e5585716e1574378a2e9c90a35a14ba0ffb89a15da38b0b46a55e5b1c7d694ada3852ada901b49ab12145717d93fff381a995786d9bdcbd6f337db61fc574597452d18d5a47f0da2f7416af18ebaac727ee5197642b895a4169d61b462d678fc3cb91faac720f93144718100d0a930d93c53eeafb21e43d17ca2e710a0f7b9a9329767818f8045a0932cc33adf72cd806c9927568ad47f5e805bcc21b7fc39c316b29ff3a6834d86d56db6eb545a2d94606e75eb24d73b4ac9d3bd1c9645747)
(br 176
(pk 7 24 0x2982c0405879d60ff309a21c856a5ab0ae29cec70699d94d49bcc1c2b5cd6b65155ed8ab8575177466d3e4d9953a061bb373a04721f20a35950ac0acb6d967542f459d41e6e5900c2cb40b51012ef985a2b621eea59d02627e5932a38de4f1f96c57)
(pk 9 28 0x8830ad4dff34bb367b6fa630d7806c76a57a35b06ab670afa62eed91ec8562b9caff2db95be1e19bb37207d5615c9f41dba72a257ef981cb37237a8b7cfcf317873128d4596c6fdb3123c9893390ac8ab091c2bb46dd45b94b6b93f965a34bc6e8544aad833ac7f45973458ed2656db94de28f985768db6d701b952f55b1d4a37316942995d34ffa841590aee99bd40adb2816f415d3cddcb3938c61ef3aff168c2b659df0e7eab972ea833b4aad8ea5b3ff6db0c160f8ae7383f3ba68596f4d92d1a9d67abd15b6620fa3ae5be97964b4b6d1b946ffe4738d2e8b6a5a4d7dd0e6f49ed50e54d8e9f516f86d2f498dc5a5b065b247265ff611bb7c41d10d88e5abfca3266737cd8758532a7dae9363a894eac971ce66d2dd6fb2c27d704d60e14ea32c51976c61472c91e6e25a30ae1e528de63a7ce42bd922a22c2b09170c393f057d2229959fea5137d794575e60fa74cf36df31f7))))
(br 88
(br 132
(pk 6 18 0x339d4c5129765a4d3ab2dd2fd6c1ca1b5222378b998de62e118a388fb618a7a955e934e9968616594e8782fe61c83c2ebf2b)
(br 207
(pk 8 35 0xd72ff8b3ad55304528d31cfd4539d2e0bb91d8e4ea6ef336e2edd25faa0f37cccb659194dbdcef86b8bdd349986bb2eb2e6fc1e6f3ab54763985679be328b8d23775d9028c9ba490d7e0f8af31cb086137afe14049854a97b919bcc735e1aee4de752febd168b940c9d6639396d9644175fbccb9510cb102f5fee8dbae59eecd3aaab2f7cd2193157afde60f37198e4fc62db9a45e7c12dbf725351931bec5ba3749acb07b94ea02294980cce9f1d672f3471cacfa3)
(pk 8 36 0x1bd2772bf5fe76ba63c8fce71b9ab3d86af72bdcdf19e9a0d009bde63f2e818067219d9931ca308b6ee5358fd6c652e466c7db90d9ef31c8cb862eb57babdcace72a4c6f446f1ba3456d7618fd9eaf49878dbdca8a4c1e6b728e6cb2c6abf7b96d128b5785c1e758ccc7149bc1e330a77dee02049d66b1bedc35acb0abdee30ba96df519d11bed7ae0676e143f7b866c26fd96bb10d69765298674a528183451b3dee0f57946cb2cce62e118cf98fa30721b3aa4e7461626a675972a7c1e70a25e6028ed200d45bf4f58118afc4ac2c73531cdecae51138ea2e53783d3eb663dc80347f30dd0bb716585caa26f49972b6db88aebaff195ab3d5e1fdf0b)))
(br 196
(pk 7 21 0xb2333505afdcad71f972ba2eb7b7eae5866116814535964f22cb380d3a2946a7da1e0b0eccea620e1ccff4bed772cd8dbd9429ac9f8b61b5c5a332de927dca8e3df7515836bb1174a647932c8b457)
(br 220
(pk 9 32 0x1ba4cdbccb3129b8579983373a85bb5207bb5aa13dc872df44516702308b8727e1449d12f75feeb3317fb3ae574c439353464c51db865b64df28c3ae4709dae625a0b46d5e62e9ac9cace59b949974d4178e6dc726b6db75aa6123b94ed1694b461991c57126e70195e6deca4d868a8d1998b38ce9f6bc37a7860a72859bac24dbdc81e2dce549eb9aee56edf90a03059891c778e6e8b8b64b008c2392d8cc093b5af65863f5ca8d23c49361e59466e5e99ae1dd1729da470c8b25685025d320c04ce93316d91d1a6bcfb50ae181d6c2ba7da3b3b45b396fd9d27c2b948cfa3ca8cf31485c2dc4b45b52752885d1675b5275855c8bb252f24d9f1bf6cc475a8efd3b4313cb084fcad70c0e792d0ae0e4ed1da3fc103c4e20f64bfcfc36e53b45adba8146b9203dacac2dc9b4fb52164f9497aba21436d65d5fe41cec8b165b7d2cdd253e49336d98b96e4394da883deee99aa2c792dc985768f99)
(pk 9 26 0x2df32e5077ccea985052786127f322d4191210f48c3ca65e64c2f8e59c02217cb287cc965845a6530bf720ee6c3c2ca17d848e5b7286ceadb42b46294909bf3e64c2f96a5e1cb78e666d0a2e23df8030a9b32985fb97586b9b019ccc299d2f3783ce652f1b8b5ee1b41594ff9c9ccb08ccb6e9edc0310be03e645a7399da9aa24fdc02d44be64b62707986218fd8685f3105afd84672b1e6d66f328b6e4b960cdee9edc6aea19b84f28dfaf4420e72bfcc297b1cc53e3b6fd5291ced9d288ae13e046d5e627090920f4a6c293f26f94dbb2dc92e65739b786f1bdce374c060f1c83ae7da2e410d8118635165bb235e1967f04de010797594ea0151b92295964a965a42ed9ef5e21f28657e0d15fe0ca2c52db2a584a71c927da5bca8c7589b13ffeca14e4925a513f4b95d2895a7f6ed1b3841d907995a8678515c924f329b7a2618288a725cb776e61019a805acd4879f839519bb2615d7ee51874d23ce94b)))))))))
(br 135
(pk 9 36 0x7d67c6105735df908043b1f36abe8b45f1859d96366f39d2bf7a15c83329e7c54ca90fe437e36852c28b312149ab12c501f9cd5b75844a1b6f8fe929798aec86bc8abb45894c44e924336194e287bf6faaab23631c7478375e6af34f9d610c59b4f49e5b01db15ed603d30fe61279d617a6dd37d8527f3c355841cb09fcc636d783d3d2796c6bbf14eed8ebfcfb0a8a438d885f30f47e9fe275f8966c02ca421607356df12b4655b589dba2fd5f562beff74ab2937588cc7f6d4bcdd92bb3eb1e1402ca4200c29b97eaf19b4b06b462714a5e927d5d9d6f9d9e37639087a361e69baf21e7ae23332a5e7d1fe143d212db3c16c79fe42dfec1ffc0e6bd15c46b652e96caf7588ca7d370abfc26df35e8d2ea7d26157f804dffe5f96e25831acfecf10e389403b61ebcc4ce0b95de2293)
(br 115
(pk 8 45 0x632ff8ad3d1292e3190989675ffce36a5653dc644b0db52427193da5b55862bbd5d906afdf92f05785a4c65ad8e97b78c7439d41e41acb7a5ec349a24baa6634e871e33c417eeb5936e3252979746ccc671d3a04c6504c6407f19319937e871e4fa52c3592094d26256568d97dc1316b8c65c1171bcca663905a8bdd14cbe2146843aa52f32edace71c117977966757e2a7a4fd97fd264ffba1c6e62d71c1ab05625704eadb60e37316b9093c4eab29b2dbe05ba6d09afcde2b985169b)
(br 132
(pk 0 0 0x0)
(br 123
(pk 7 27 0x3a6df351bb498e1cef293bdaddfbe3945f4b9eb4da1c849f3ef90b22ba3dec65e6d34de37318f9ca066337a02af79de5f3531af4a93290e39dfc46df79de2f01b7cc6bd71211544c729bd8ef098da61ca9154262935a8c48dee521cb10f8c947bd8e07b5af406650dba6976931b69745ab97d5fa75a3)
(br 107
(pk 0 0 0x0)
(br 159
(pk 1 0 0x17)
(br 137
(br 111
(br 162
(pk 5 14 0x5e08aa54afca64cb7b99217c9d99f87eed554da0d)
(br 121
(pk 8 37 0x20fd96e363f12d8b324f3a1b20b51be75f9f6e483bddff7c89e0590501316afb1d7e027d3f69b7227ffce2b6d46c1816845cb7b52984192e713fe43f1b20b9e1f8f28b46d7bdc345b5f97f9ecbe4105879769eb7babdf3c785642bfde10fe7a9f60d7825d5f9c2f97fc1be48bf3ca1e276ba697972fa20f45166a498f78c56cf0d46b2f9d82e9086ccfc167ad8fa59aabcb971c65ee1a5c817c49921abec765f7babc797cf05678a2b9458ad5f63a3c34d58c8df1af72167f1519d4c7eef93a5f823ab727e068fc6c5b5f8ac85abe70fe43be17e7942dfaf389be9f1ef9388ed5ca0e1638c36848ab3c7fc4052f1dde3159aa59a2dd320cde6de5a7a01cce3ce8293ca9a16a2f9c8207fc7bfedf29d7d97fb301bc4b9036fc4fecd751a3eefabe1e1f)
(pk 8 30 0x9e4784efbbe0f8038d53fb78bce8f277da276120b33b09e7dbd25565d710fa77f39eb63af5864f6122b514655b38f1812fbbe2ed45c7b73686f611dd053549db74bd1a22dd36a4b99107df2a46d9f2de5d91bcd737eb7946ff733649e14d872cda37cf8d4b09d44df1bc7f5ff65ba765941cb2da9fb52c5107eb79073b632cf2e9eb0bd9ff8e2bdb2c189d17ce13d6f9c996f976fc38d449936b7b1d5f2df663e732d74465bc0382fc18fd4bde12a42e59ab116e8b3573e254996634d2d3cb3bfa8c6f33a3c04d7d04cbf77c8cb3eab3559061f57ca2cec19167cf5d92af7cbf8f0f18ff6f2a439a238cfa4ef0bddb6bf3e7df3190f369eb1fcf79f8b)))
(pk 8 18 0x9ff6efafd24e1a2065bc923b931eb8928ed9257ecb09f985b7d338612769f579777cee6e8bb722e3384cfabfde65d2ed6d2f7a1d9277f19077fda44bf0f59675098104f440769025f47acee4f2ea7493670ee895d8b973b66ff98faa226d34ed729d38d12ecd2e5d31b75ab7e221381034b90c83d3f49e97036b70996cbd17032c0e495d6f20a3b692e9c667c674b0b6de97c3))
(pk 7 37 0x3ec3a1f99087a7f47a35a910db47d78b58664e0575c4920a5cceaa19ddb55eedb1f6ac425235cd96f94e5dd0439fdae8f4335bdc4fca045a0e54344b0deef90f9aceb15a10a89e32bf0b88b6e6f319a8e41e9369))))))))))
(br 112
(br 133
(pk 9 37 0x783f5af7dfb51262ef31cfc660487eeac18656d93d77bbeeaceb1b9563ff5603ffe6f165cba8ccc7482ce98bab6f4fa280d3608a6eeade31db655f60ed7ab9799a9bc58758b6bb10c7496e7cd71499914e3657db4b45f39de37f4a63e353f46a1b766171c8a4e7064a6a58283e9e0ff4c5507f2d5e433adff678ec6bc31998636b28cf7c650b0d42ee48be12e417ee979b2d0650e493695f83ec8f9c21fb5ef1b6f5c8662f3ab3adf68af71f9d466374dd121485bf618a4ea8d07bdc1bee62c6bd767abc1eef619af268e4cba5e69b0dd36752d9b58e0324a145b9b63945d428cabc06778f43c852b0ebd37e03e6cfcacc52828836d650c7856b415ff691f994528d391d4b43ee4c69d67af98ca2b7fcea8d6f9ea375f95f7fbcddfae3dcdc39b2922d4790baeef79ed83099bf726c03b58fcea8f6ba34722b779eb3e5f90d7a8b6dae4eade1befcf57ba6cea4fa18ad8c5349bccc0339e558431428dd56db63abe9719afdb4c25b7fc551dba6b2934717265bd4d426a5d1adf6956ef0aff60c72a23fb6c095b0cb0b163d544d6da0fccb56f58d60a2db9d3e2dba9ae66759bdee037da6d743ddb5b77e2dcfe8c39e5)
(br 164
(pk 8 52 0x1b61fbc56addf3a5d7a1307b0da45296e5368c5b168d218fdc5320c74246c9954484c87de3be49d63f5e697690983c9c7ec368c5a9efb5105b6d3e3b57895ef248cbef3bebd7a778afef06a100ec19e4697de9d12ced65a64f529f11280716f9cef973bc3c01c5cab4dfb0c21ef2b0aa956422e5486616da7d67bc76af63eb9d4ba177ba29052f55988dce0b7d1e9b32a15ca33)
(br 135
(pk 5 18 0x451f3f904b62b0fe4a1fc2c2f0fec25fe914ba64f4b9955e5fc9b469b)
(br 138
(pk 9 32 0x843a7e30a90e2dc6e2125ac8e4fe01fb9c1e53339789accad2ef05e2cc3b2de321daf972f8ef72c14ef610f5a693f40ad4aff265c5b4e577ce9de3685350f386665fb7b80d6429a1762cccbfbbf9b5a49ea7a0a87596a3ffee65acda59f3b2f83524366d058ac667ddf9ce018b5bce097f87529a5081537b0744a598ac2e704da5296fb8337bfdcd8f84c87d40ad4a0a9d382a533032857f2fec86ef46a4bbdce0ab3bff1109d42f07b2faca2d3abd43afe652aca84ae5acdfce3714fbbcc2779d90c360aaf43ff29ca671425c77144f87f8285e3912cda9d874d9c1e50faf290d098952c569b0a99a4ce5f732843f2bfe0a8accdd34799527ae2a9ac2ed21b2f7bcd50bbe0ba5afb4140b033ac568d4998b5201cd6de530685d4a31fb5fe5f21c3ccbfa4bf0a9d5364207c0de6d7439983aa25269b15832de53a949b7581542066b147ee2ffaebf8a1d7dcb397d171cf7264437fc655be61c3)
(br 163
(pk 0 0 0x0)
(br 129
(pk 0 0 0x0)
(br 159
(pk 0 0 0x0)
(br 119
(pk 0 0 0x0)
(br 115
(pk 0 0 0x0)
(br 113
(pk 0 0 0x0)
(br 137
(br 173
(pk 3 2 0x713ca149)
(br 174
(pk 7 22 0x27da87e8a4bc68910ca5c13b7cb2d7e382a29e6fcbe54b47a2daeab3c211e706355f5929c14f08de06705448fab5920aa61860a290f94efb433b5fbe7b2ecc0627385a6beaadcf9d0de13d68a7a87df2025331607f9c122ab2a9797e1cfbbd21)
(pk 9 30 0x770922ab0b82b28a12f15c16a383f2cb5f8772f815518f37b5d568b19676f0908bf63c861b3d40bea20cbc66a1f7cbdd165d9966d2db787f8b7c6b1d3ed6da48839bce52629d59767728a1946ff264ece237826be7cbd41ff70db3d6277fc7cfcda04bdcf58b2ed64b3ea8df27a9aa4d22c748b9329df83a0e87764d4fdc5f2ab3d7ecbf09d6789b4f59c1f089ebf717c9c65925945329f148b7963bbb42aa33b7fc091f7b9c17db2d043b07e86bb3883df3aadbd2cd4b64e11464145b1c2d9daad8ecf529eb7d4820f47d7cf9fdc713b3d6f9c51bb48f2c9db4d52be77b9b4b6704097fc7c92990ed4c6be124ce0bd4458ed76c24e3f77ec24509cfc1e2327abdc61227e2705265b97e1c7065e0faca5d56bf14b65b06895ea351ed7459bc8748415c53ce32659e0323c1e3b967cc69f26580c75659fa4f928cb22b38b79b5a5b3c9930de97ae33a5f90bb45fa7a2caa43be47c0d1b0430e617ce5346a65c5ea1f3a1e2530787d16130e3962321f37fc83406cf07b2f86c326d49cbcb27aa341d614195)))
(pk 0 0 0x0))))))))))))
(br 100
(br 184
(br 133
(br 202
(pk 9 30 0x7e5132eddebaec32accd2f2ab2dcbfd5168661bedcb2cac36fe904fa44d173a4ca3f6fa6c5adbb5c5f6f0a2eaf09afb4fa5e022d1bb3c72756fb947e9b6b9486b651f8cdaa02474db94acc319917ddcedc0594091975cb2164594b57d9e3b09f7cb31eaf1ea7e2fdb7b91fb7f49d417356e4dc1722472e5ae669bdd1957202d3e2d114780e9293115972ea32cd9eac36f1aecadb862f569bf33dfc57b7b48787fe675b28fc3a33592d8df27148b86537fb5fc02da9f6b825cdb1354f5f33a8b37fb66db4878cb0aa2516914a34eb2da2d3ed73a83c5ad611514585dae0f4b33a9ea9f6d853f66b429c9b4cebf0bc9614643f3ad465998488ca2db60ca353e0f6f9c63b312d8b5aede5f805bc571666da441b96da74eadf26dea59a28b1d536176f1996c1f12478a0cb8ea205af265ce6b46ef)
(br 214
(pk 8 31 0xd4df7ab1c377fe8d1e71dd94140517cce15dbf0ac34b80c8e5105b1f35de955fc441e7fcd756a528ba80db68d025ba222d6fe685d2602bf33615f663bad3e0f4a9666fddca26c2deede0a589cffeb8b5a329335e39c241a351e2e8d7e7032f50def98e1e39052ffd671c5bba1b5fd1a1e8e48494be70906eb2c89d4abf94dff5c85c833785d6a0f6b619efbe2b6703f8be3afc1ebd47223f6111d4b655948b16d1ceab94d99405ca2d22c8875028d72994760f16a6dbc04eddee7ab34cc2b6dd3a15a14d68f650ae6dc3c0bdaa382f37e6db6b2c739d165b51195adea2881f70cccade32b6d1fae950051f36fb1b989ad2a6f0ae45df15a3)
(br 70
(pk 8 28 0x11255b1d2dc2dcdafb6d8b4d4e772dcafe69390798f7ed346dc3593a2d3617384560363b56b8cc7f641bebb783fdc9bcd6a6cab3a5a8d51858dc3acecf72a9476a27d6d65953197ed3ebf39c2babfc6350af266935c3348d5948822b8e3f498dc0946b6d9e9b4f82c768f19eb8d7db80988cc7e06f5224ba75f7002deda291d7ee3b4583701a2d6695b0bc554062b09ada37c28ef6e8d09a890f41e1796f4832b91fdd46133e51fb27cd64e47a7f6cfebc6c34f96c76b20f331b589360262337a93f8e33a7cb427329103d7e2b9368f1455edd1adb3a80c5afb15b0c1e3fa4c44f51be6b46ef)
(br 226
(pk 8 32 0x56bfc17699459a95b960e0f49bbc9f4afb946fc02f51113a055ebf07b7402d4eaa22716a2fb5c8f364dbdd2e0f1116aad1ad26b00c2b4645376f729946d6b94c0afcb64787ac9d63fb6e29167de6172e98bec8a5ae5238dbb2bed9653dd1150ecebfe2e89d15b6b2f3223b0741d8aa5597ff4b35a31eb2aef0f36d8abfafc9ea56e83c6d6a7a8df3e2d66bbda3f7032e4d3b7778883c534459d968ca7ee5c8fdea5cb500c1f142bbf8b2b92c8bafe1e74ffc1e6a8a2d6519512598b2387f171948fd81e3d76eefa25ccf81b3d52f5b3195229ea72e5c71bc57)
(br 58
(br 129
(pk 1 0 0xb9)
(br 238
(pk 7 21 0x356519b482c0b676dc455a7fe6ddbdde4dcab4666fb8fdded4df7aac9ef3632b7808caef499ce7ab1d36724515f991da3198d5a4162b678cbae3f19bfec7359eacd77edcc716dc8c5372ada2cea957eecd779b76f1940cf9d9a4411979b11530e5d729b146419b5e339db77a8cc8ed1ae9ba0ec56bb4b1d2a4736e66ef68e7c7f5bc57)
(pk 9 28 0x1ee353ce17a5ffb259f71aef88a2f88e02378a16ebb2b359eef5786a419b5ff657a8cf8645329986705ff52dc767aa7598ab0c3db90ff3e5f91dce1d4145fb14a8f7d2626fe6d592695758ba82aff2f19affea9a6c96cf51fd267380cbb0a55989ea335ca3cec8f159abcdde5a329eab942ba8467cbf472ace62cbf15c373286d302ca0f7841dd25b8a5cbdd7e7ab5349988fd2ba35738ec8515cc437221bd58b53e936f00b7d2a65254eace37c08195f111d1ebae36c69be82bac530f1fd16b2bdda8a6165d23bff36d1895b9053df8a6fe965779a5b71fabdee8a2d2380d922f81c1745331b755b3bbd6572332ceb8ece71686e1931116f22df88edf4aae5deeb116cd5cd58e92e15a5c520b065aa4f2d6e85bbe47810e91dff9b1ab35ea16aadba5b259b0c45ae6b36ef9f1bcffdf8aed1da5f)))
(br 238
(br 210
(pk 0 0 0x0)
(br 34
(pk 8 25 0xdf311985daa1b78f6effbcc169d49b551ebf8cca39a79f8c36d1fb866cd357abbc8a016b6415c8eab718dfcd19b51beda31691da4e3595b2885cd70cef3ad6479d17c032dd8e7ab0cd236418c67ee4176905cdf0259376a7a8dbae3d7ec8f3d46e158b45d3b1447a2ca2e4b5b711951948b1efb2946c5a335cb0d64a5012b3764c591dd2c6aea9d7fc1b971be4ef50b654274ab7d5e2b6961645471ebaf36e5)
(pk 9 31 0x12a5d8b379bf3e9b4bdcad193e32e38fe396fd2e911753e664eb96e476bd46eb3bb3d5f74a89c66629323bfecd1b46dc0eef5787ee70ebc7b9188cf56ba65ea8da5a23a55573e4f912299c233f362772c9bdd7a88f1b475a9d645db9166c9f2235f09362e32ae93617be1b62a5456ef0d9ea32e94f8cc47c6e5d4646d3514d5fd0572863140a5c8ec0b4466a2995074d97eae5a36de18662b82e7a9a65586b2bfb95bff61f9afbe39fc626debee297c6ce390baca63814df0d939af17c78e8e699b5e414cc627aa39b4a8eba213ed9ac8f147a933724ea0a03866f8ae4be4a9aacb0c6ad56fa8afe6ff737cdfc0e37c5f195b725f1adc8c0bbebf420cd586951bd4032646cf332aca59a252a416e495176dc476680becbf689879e6f72f5f046f23a0ac772b4806e72c0239591b874def7779ea6fe186fb61bb588a548f14f7369b3b1d9eef238dfff3de5cefaf3dc2c6737e90cb16749b5fa63e586d867ab97c6456fb4b34ccdd13b6e13bee6de63323bbd2aeb0ae4b)))
(pk 8 25 0x3dccd629b18c50e67c9b6f07a548e139adae6f559ea8d2e9bb26af9651c2d95650ae7b9eac33de548e51cd19ee4954f1ea6615fcc62d2b90089c5add9b2e734d6952388ad24e22f73584eba45ca91d949b4532b7c1e335c9d8c54a2ab14d1d9af70b9bc8a623339d448e0b2ecdbbcccb6d9afb3ac2f0794f4852ca329388ef7a2c33d4cdb900a0a479d37d7ef35fc72dba889ceb3d7fe6db375c65dd2bcb9cdd50ae35d942c018a11b33695372e795a3)))))))
(br 127
(pk 9 34 0x7782b2df1c4bf20f19a14c50932110d3bd04ef73b6e7cee9b45dafc9edd1bdb7bcf99f19ad85e1b7bca6332ea142f1635970951a77be4ea01dc54726b6f6ea2d861719b3812921d457b9c17d9946f779c10b8de89159862e9331f763fc039acbf7c8746675c731fe7197c06b697a14c69452b3d745561b1fece19d74c5de1b158585ba419df8dfee379693292fb382750a466f96aad9de2f3cc6e7c6765fb21d7dd65f3b2fb0c44b7dfb68c77ce8d0efbb8ab4b61b49f61a0bdf9a6c8deea37b690b2e3217517de0a9b4e0a2bdd0a174bd1e65b94d82e94d9def36f939c4a6b35ee41e5cba8dbb75963a4c4e3050a2bcf345fe321c1c64c67dc160498c8ba3526de633f6271298c855ae633de7d888a416857ca4d65de6512c096389d0b6e632d737bfa1d2159319c3658fbc648452dbb0c09bb3197694ac306aec3a4a6d3d4bbef13be51a6a5ab9454db75d647)
(pk 7 35 0x25ead1c31a398908109b0a935541edbbcd4a6696ec1b196dae42ed73588bdcde633ca7a9c177b35a4f7453943ce5635fbcc72db85daed262c65ba85382efcbed19ca36089ce16ef857011f83d656ee6b4a142a979ef44a90bd266238cfe3931b6e5307a7d56f37d617595f9c1cbe6f77b5)))
(br 190
(pk 8 42 0xed1c3af931ac85cd6d77b9bdca22705decd690cdea335ea1d02e2be5cca7c066d7e3f1385e93696ba96259eaf710798c72f36dd56621727acb195107bca85382efcbe72b3775a331966b946c1cedf09aadcbad7639ac2bb6c15b3d4aafe5fb9529f42b74042a931fdf594c2f5585cc5c4e093d65472f9bdded4efb902d3491ef6f239056382daad2e21b36e327791d8cd90b5da18cb5f2d7110bcdbba77e0cdd779054c46d576e13fbdb7b90b615cd02a5323c58d38c91d72f78505bde5fe3397cb94579be4866c3e5af19691795)
(br 202
(pk 9 30 0x8e239fde6aa83ccdb75fd8333875f2b2d70b9ac45726f382e566997de77e18ef659040937b47c556f94519a146e9b328742b8fc72704b6b2df7a9decd72b7f2f9dee51b0d5d36445ca629b30e74dedf66abd96f31862e1da6d3a6d0e688cf964dafd44e7df2ff0c086e9b0f2be2bb460ecdc2f26d2fcb3aa3d864d96d2f27223edba058e6751479d5883b0d8107f99aa228f14bf93165976e450e8adb75293c1bd26f4e8a4da088aefcd22edb9327393d5e6de74d34af3df34e1a4da3669980602537d47906b3c1bbfac91538d8662cb0ffebd594d1e752cc4b0c3a2b5fc730ad537a88dd03366bd78fc65db2ad8e169766b46f50077437dd178b329a49f6e0b09f6d7f15a8a7c270214a162916856dd51975c0b1676e85d25b22c78acca6d6b1a754fc45e96dcb4b266750cd9e04aed3fc2ea25b05817d356756bb1195f64b9ad7f8ef52fdb7514fb6c56753136e65d76f1ba29025d2d89d1ecb4b82cea7ab6f3608c8ccc4560ca7dbe04eb2989cea8b2db6e5d6da5d56d5f3144f5dbe68064dcb72efad)
(br 133
(br 129
(pk 0 0 0x0)
(br 119
(pk 7 26 0x479893a6ada1761c54afbafd0a6e9a93f72df42b0d7f645552ac38ad53542bac338e878ce9f52ba8ec6f3327c660f227b857be3b5f864df595664f5db3d7260719afd869fed51dfd92aba45595fd86bf49ae49c016af503c7e01b27be1afc067a8ec024e7b954ba115f7df1b1ea7bdccb9ee164505eb83d47)
(pk 9 25 0x7a9ae85369ad3a69b314d51ec37997f16bef343f66959b715999151c1d60e476686d266075587a1474d5aa222b778ed86df024f521629156d1e5d35c35f76388ee89d14046ec48a7abbc05a45e03c13551b4cc63e619c99151efc9786e2a5bcd88125ed6358525b8b8ba17db84b7786462ea639b727f7d52ceb06586756d96866cdfb3beac6b4b72564c027f6dcbaab77885c77ad6663a557e6a5d25775f6bfa7eecfb2ce69decefda27353ad8e9500cf9546235cd0bab35da28d654d2cd42ab34aaedf5dd6dafcdfdb88b0acd4f9ded32ace1fb37ec531fa571d6c29b7c7ef313813561f9685344bfefb498ff7f34669799d2a691705ba4ce953718cf86ecddbc5dc9839f5215b715b48a66293a8ed866dee4f56b86d22ffc160d67bbeaaacc7e9fd2498575322b7c560b19b6c445a3b1fa7c190f0df6d5fc567b0db62d4e82cba6935b93d55615cdda36f)))
(pk 8 38 0x3341166ef8ae0b6eb4aadc72fb8abeb4ff9b358fe930d8aa668799aa6c70aac8e5e6db85e3f0b93ce0ae57ec648e6f02bde23cdd4f57d2efbef3bfc2758ba6b57d3f1a6d4e9328a13fbc4ff7b89b65e049d515ee70477b3c680ceb10eeb50dfde5b60c668a705ee6a7912ede825fbb4367790bd4237bcf5596f310ba5e2f17e462c3a0b486fc0acf98f65f617b499d15aa97c64377bc8b6e3c9c1457b98a142e97a3ee43385734d71ce15798966c8f2a0aecde5)))))
(br 184
(br 82
(br 127
(pk 8 44 0x21f74b64c8eedba5c1a37c9afe439c9ead70b6853f2f1bc87422197afe4bf1c63cbdb7769b7b9f921c96ff227079325d6dd72612def379525faacc8a8d9b74a67a87586753bcacef0f068c18b05407f227129b4c29331529cecf354b9c16919ae5ef1e047cb7ef01b1dbc9f97b2ffc85ba959edd4ba14150b989c1358944e33697bafd05152536657d85a0a8d8ebd65f01895de6b8b8aab68d4f82f7e8285a2f6584dfdbae5b8c45afc1732c34ea0a8d4fa64654f9dc9b5d18f987ab2d50d8ce6a16e9d7c896cf597799509c110ba93fb71a8ca5a4e32fb14dc5884fe93429e6dba4d3af945a598d7f719be67dbcfda6b82b951c9136efdb8f741ced1dda44e9b107652d2936e326b82a0ee15439a47)
(pk 9 41 0x1de30fbc122d38cd6deaa90de70e750785d5e02c642ba9436423732fb82dd68d36e523b341de934eccededbb75a37d85ce098bc2029b3f0aee54b8dc21477292ee0b34cc38dbc8e3a77dfc47c33bcb4b3f3141fe5f66bbf48428eef0b007de5d1289c56cf497c8340b5c7def906be7079fe5f05a5d5e629320b485cd602d1b190db1c2b90b7a6c6e705ca29a3df88ecaf73d47a82bf2b1949b742e7bbb361abc04760d557bcef97854828626d65334cd2d3132b5d2f79a4e8b2c6e0cfefaf369f3790a1c2a77c5018576327050a476a07cfffbc9e931d9f8b5d329a945ff783bef8a930ea4d987469ac2e977db755e0b0ae02374d847450deaa5ba488e7f11efdf62d2111cdd26455b75541ec18a42ed73369328cbecb44c2b82e5669eaf7390ef305f382d45b6f739c56af4b9054ad37e6ad70b80bccead1909ea7e674946a5efb4542a6ccae51bb19b9))
(br 133
(br 132
(pk 5 20 0xdfa614b666dd4fa4d1af32162d657ed734b583c85db18a382dca37)
(br 188
(pk 8 26 0x1cb34b6d358433df016b9a99b448f850785c866f827edec76f98832758858fe64335b1ad10095bbd2b141bb0b37ec8e3e75bd18c745478ac2dc2eddde477dbcd9ac2dfbba1c84b856050e58516fb2d83c3f693574c552eb1c162b00d97fd2fb70519d7399934a8c28ecae5214334f8a584dd5b1f9b76512c19033ae45ae837d25fa16ef47a4de662459773496f4425fd8ca566d18cab96e4368106bb2b68fd2b146d8b0df6c655d494fedc6517311140d100e191505311cb086d61979e603f64772b477f)
(br 181
(pk 8 20 0x47310bb6e7ac54ab34957a8e476816782dbeef238f53b611eb5e77e907e8a51b4d27b461b23b49b57f61997ef64429ea7bca89c95cd158eddec26aaf61d6616c3d14d1836e37783404722b513b55f64853b4991efcbf9ae45266d6dcc2474aa75ff0774b748a6fbd41ebf279d85185b292fe502f02596134809f6c22e1b8f429598a6df3cb2d4dd9f1f92f2a4fd105bbc01dd931acb7ae29c363b0b93b4af72da5c167fc61dd05e94fb5d2ac55ee5b9)
(pk 9 27 0x658e7491e290a17337b8048eca1cbed746b111b995b712cc2dee508ed4bfe1bbd5e7ab745255116ddba6a290adb55f4b71b4ddb69d1fb2c661fb11bf491ddf14c32d85796361b8d43aca13a38caf534d61c784ec35b1ead2c552c36fa4757e1b3505bfe8f49bbd5e33f7df1df2a174f5b64a85cdcc526026f1546685329759a17896fb72b7edc857e319b75bed21d1e77f4a29e4abd4d4521b66c141dafe53c14f527f74518a5a3e12414325d0e466df6f34ad9be22cd0db46ddfb0e5dfeee55fae50cf72db6c2e257dd8afcd5ae7a81f0ad1915bd163ae8b948a3949b753e628e72999963bcd7392a35905014ab557ceb692747428dda36ffd94c41614fbb359ed18bbba4acf8528d67a7cc48f14cd3946fedbe2fd0d52af57b9d635d2ef4ed664a8657ab4d07e0e8487ab56977c1423b5df194e31d1b4da595eeff8767a12c4e552b343229aacb48da3aef7fec5437cd68efe451cb4999ee5907835dede68ccc5b7aa2ccdf69311b5a76d2edd2282466d191e2c473156639599f7d9a4bf1f91fb71da2e0f1c9d64714c53df35dec219f2e58651f8670a476977c5175a46cd74f05f46cd3b03))))
(br 127
(pk 7 27 0x96eb2c4cdcf7861ef971160c87bc4c9877484844dff79e443cbcf5b20b2e6341b65fdeb3a40f2c287efc1c66f721ad8d797a4d0a626146938e45b4147bec9e6549016de34b6ff70075eb293ff677826b2a4a7d86114275ac82a853837e055df4a1ef3e430bc4fb75e8657bad91490f485f687696b0d6de35c3b54da43178ca2b348e17)
(pk 9 41 0x18cb79deb69f1d8d99fbf688b31f7b193858f649ef0a5e6b875785c45f6d1b754a6233cbed20276ae484ca37382e5668b6632295a382fb7bd269705b49049e75a5e850135bdc2eaf7848572de65382e51bb1923df997d1447f791cfdcacd5cb39148ecbeacc765d5fb190eb49adb6d737b959a2b8c64ece9e5b543d37a8a2d9e6d14d69add4e8acccce5b059a98d7e468ed5edfef3bd16330d8ad5f5299d2fb93a6de72e70cf57b85ff79a99da31db191b33d4c6b9217d9fc79cbe68a15e1c3f65690225b2ea28768ba6ce258edca29658576e8dd7a3b90f3408bbfef36c3b193ab465b379c84fd2e17bedae7a8574799466a593334d5263f45b3d14f557bdde6d28729dbeb93790b195f90d885d0a150018a8e3b22a3731aaa0f5f9d665210ebc2273a99866e0b4b6e96e290b889adb6f7356bb95decd39))))
(br 133
(pk 9 36 0x19a4738c1e7bb34567199a95b9b263d78e461292559a62024707b39721dbfa7c4730818769e01998cdb94e8ccd4063635828662bb46306c2a247669f72a42eb9448e06aa3de5416bf51346146ea66db238cf9be65900a39ffd20b7b9eacd4a972611735dbe44f72383d26d1b342e0bca9bfae7a8e7070aea6e505d47d7c2b82c67123070af557549965ea3d45e1987afdbc1d451ba2f7b8df8acf6385d7e67ffa49acc100e0bcb73ff128b14ab35fdcb0917ae390eb673ab6dbcf1d13c6a614f4c9f451b28b5d219d86bcf5375ae0f3514d1ca88a6746eae43adb579a84dd21b3d5e68b514e89d8b948a441db0a382d2a4baff34b6f7244b16783c1d0305abd7f2e88a0a390d8ecd734b22bb466e31228eac585e12e8a52a93188123964369333375ea00c50bdf8c55eb27a8cc36db00e5d49a548e1e88fd86fae0ebbac48e37065f6ef17b946a62de18dc97735444f24c8e3bdf15da33f)
(pk 9 40 0x3bc4738266438dc7401efbf88ece631963b870f451a3c3acf7b98cf53396c459bca1991e88ef5fec646ed1dfbdc7215ccee56f0debb77c7874c6f180715665d99fb75551c8de1cb6a574c2e7ab4abd8c85727a5c048915e2bc3b19e518cf2a88099989c14280735a3cbe3bc51efe2778ed9ee9bc67a90456bb57b7bdda3450b989c1bf1c96c6e15cfea3b96740147318a339d2e15d8c9eabf85dee5b382cd37b946c3bf2fdfb35a8469c6cbef74da9358885de1013aabd26de627049e9d68ced1c9096c6ec65ca428ae47669ab76c83bcecb31659bb2e8a6a161d2e0b7bb49b49e17579ac6662def080909c13b4725b74d3add13b946e4766b08159c901f7a885f88accefcb57dfb5c2e89299ea6f3f428acb6621520aaad26adf5933a95ee8a4f0da3ce0b946f7277877af62d268d7da0af1a65c41616ecb08db9efdd32f2fbdc4ec20a832fcf7bcf5058cd9e6b8b57dc42dc4ade377bd9cefb209fbf5514618f1c96c9e3543af5bad2d97da5c436455bc64458cdaa704366f7dba6413d4c69d43dfbdd14c2b98527d891d9a1795)))))))))),
(br 138
(br 124
(pk 5 21 0x158cd4eb94574dae376eafcdef307bdcfa17214db482cc557)
(br 127
(br 161
(pk 6 22 0xde553397e2bdf94c1ee72e7a9b437cbfc9ab0d09d9f17d829a74763fbed26fd08118fb8067c25cb6fc04ce8637cbc2e03c04666fbf4f96dba17314bcce7b8b2f42cea87)
(br 119
(br 86
(pk 5 17 0x10edb56f6a57a2b7ed7b2d60ed778cbb3b87a934fa2df66d)
(br 122
(pk 4 11 0x1f7dd2e1d24c2cd4da676aa7cb6dd)
(br 112
(pk 8 31 0x36c572347eb786d2e16e7b79321df709a0629ad4a4ce735bcc2b9a93b982ba6d6924fec077bb5d4f483927a5ed9527b1acade7c42d01d8307dea499eede6634b032789641c465d994c5676894da893d5a5d6398d62bb4b0ceb7dc58fbf369627153b5c236797ecf057e2a8f73351a7f999e7f382b3375916a5eccbfb324baa5ff25d4c713eb1d6a4e66b4a2ee8cbc2f3369c5061dd3fc5ba8c8f717b35fb88bfbd205bdffbce7aa1)
(pk 8 29 0x5b1fa2322b4b9076a5a8d1a3bb5c7315f6d1ed2931989f358bb4b523ad9d3a33fc9ce4f4bb5c3a33dd71210fd3887475b51d83f8673876421f20b98e686bd07c2da4bf99dd9eadb1d9a85c868f39dc466f35d7666f38deb48192b63fcf56a37b377070ce3388c323b799bce3ba2473f797618cc3add3d67a10ae8f6f7e20ef6dc4770ee85ee01c41f324f6ff105ee0bf30abba71a539ccfbd734b30e816f5af9ee1d79dcc851b767b15ed89ffb67a875bce769bf1ee61f10fddeb968bb6bb06dd155838a30efa94f7dd7a0f88ccd163dcf8bbf24fb789ba994990fd9a49f717d8c0ef68d7c9bc4665d3d01b5d6eb3b8fb8e246cb7b9cc3e4f0ae3dfd85b11ead48cd7ef76053ac19710aee64b667a1498f7ae970f43a1b032995391add6d))))
(br 169
(pk 9 34 0x251ecfa03ef4ff1ddeec322cadb67dc922f543dfed8692fa2b1fa0cd28195b25fae03bede790c760f3561bfe060b15b49adde73969b616fd9823f9adbaeb0d53dedaebfe9d0e8a55d0b079acc10d8add99ce39cf7a45c0adbce3b8bbbd7a6b6d8f82ecc7952a240385a7b77ae82666933be2c7f9f0f6730d88f3cf53539da4169d5db0ceb25fde2b6aa4f6e1f5b66a17c9a4be5aef7529d6d52ea7dbadb90d760fbd84db40315c0ba06bbdb3d9f4b403807d99acc16ea5e9336e7c67c415fd812975c0dd9bbca73da5b6e8a47d9246bdbec7f3684cc127a743a36c7d3988d75a8c0cf58b623d71eb6094f89ea4b84dc4cc0577d779cb6fb7875cac6baeb0c193042bbeceb0f0ee9203966748f502166788badbfb7d198073fc863f64c18a9d6f09ea020aecf12c52fbd7566ef3da5b4fb762c1cc78236602831587fd75f75c1930d826a9f032962f9d61df717ae273bfed7118acb4da60a4f6ef9420b8032e68b41b51a7fb074e8ccc1cf6b99fb739c0c162b05dd66b6e8f505a48aeecc43262501a035def016f)
(pk 9 38 0x528a75d5e8073a8863ce7469ad3efb6dcc129808fa5e8720abe0b1bc211dc0c6741b75f61d5d4f9b61582bb78863c03419862647a083b42d63e7511ede41fb82c1e9f6eb99f3acc817d5f6a4b67b4ba59b75b735a95fb403beeaa7b8f6269e9ec7f79aeda9064b66d0af248fc330dd45df715b7882b787f4f3db5e2c37a1977da7dba30dbf6e66358ce5e2126708221a120dccf637fb8ac7c73d483e3a0baf7036f7d3dd0e1d4f9ee7f867fb43dd9d05618ece72082d1e1d198f9f4070775dbd7d96e790e424dbbd35385868f36c576e8769d333ac3a755fc56af952024f0d4480f2b1861d032999cd486bd1d9ccba73a12096d1697866169f9303e439daa68f26601c3a6a973ac05ae4a39a5cfbde3de69dfa43b03dcdb76e857ee067a57a6795a143a74f71d0cd7497439d8461da525c7615d0e4f690f2edf6876944b507552411efbc163e7b9ece12d356e549ce4107fb4bbc1e0bc3175f7160d6233c0db63b7d60f39cf77335b75d98ad7a0d311707c1070cc17fc777ce4331109d83c3a978957a170bda73ddf0ef501ff7058cc1adb6f02fbd9a33d288cbdfb093378ffb811b65e173be1cf79f69f971))))
(br 131
(pk 0 0 0x0)
(br 107
(pk 7 28 0x1deb91d37fc7ccc7b6f1ff778f9bd726a7f2ec6cefcf3d4dbbbfdcdfaa95236e93de1f16809527b4065d61a9466e7a6be0fb7d3c6fbdde866b90b37d7205c4c506a452cf2032a46e673dae9bfe337bb9e9c74288c267d438f7c5363f)
(pk 9 38 0x1ee0fe9d8714e3fa114b75ae7b4907f3abf694d15f63c4ecf9d66c8fbfc5503a0d43ee1ff3b9fc75093fee92276b8aa23428a4da73559ee24ccd42150a9bb301bfee995a5e373da15cdf43aec267b408f6a17547b46c87931a58ed0c3a13286bd198ccbeb1548219b7c339fa1aaf551e5d10c6cbb21af4857b479067b4ec159ffa63e87ff3bfc7d1586d4e1f8a7250e21131b88353b764cbb10c4cf6e0c1b14cadae37c719c075e42b527d0127c52dfd92c187f5d47b57310eaa1fc43261b1baaa6afb4bc8c425321874463ef4efe0f2bfaaa41333547b1c36dd498dd2f6b7bf1e56dc2e0fa29789fcf6133563c556b8dd56f7e5429ea6f499cc5615cf69987afc160862d91a4cdc7311e1a2652416e1dbf91e766a264555daf43bfb7b6fced1fa356fc9ab77d0f5011b132ec03aa1d2e8a41947a1cf646219ed0e44899b8133db98fe2db9421be38b67b4b9f524fc23c333a5fc4672f6e5bc5cdec5b2c164f7b87fbc3bf7c26ff94dba2b6dcb6d716f11ba1d368a33d210a1ef61f4e99c36934961b6e6ddbd15ee6a35e2dd3a82b8e85d0ed357)))))
(br 134
(br 130
(pk 6 26 0x4f8cd727050e0d058fefb632a1d654b9322b1b82d055e92b723337a1d45bec75f8944e4495113392b73969eaad5ead4501)
(br 133
(pk 0 0 0x0)
(br 127
(pk 9 35 0x6755cc65d4fbec2b9574bb6cd587379c1348663e3fbfa43898ca46d4ee8134fb6f75aec1d766b3a926b785cbb8738372359d49e3cb6d72c64a422202bb6dbad711b28ec9ed4bd04cef3c7b21957bbb90526a329289a7ab97f5b67845cba11aed73ba79deaaf0e3297772a60ae3b08ccc2c23329aae74e2ae435eb108dcb480cced70ae4c9a42b919d5b72e5c99fdc13635b6180d86357653aa4ca6034fb5def2c7f6ae9f60f726f1959c29775eceabf9abfada4c82c41ae7dc9e338f977861efdc8c60e43622b8f635fb60e2b6969eb754a1e93c99619f686b95ee9c0318b2bdc3e846d459961cdd2db1831abe59962e42a561b3cec5d1ce2b626e8ba2c230d33f4a4d4a1193d17631d899b9131d0ffe9c30588cc6adcba5b1da3d9d16292990d7f4f8cdaecf6d845946fcb0ee842b97f0ae3bfbbb0b8846627eed86db52bcd26d760cda6a5d3137fb8c71637c69f3b28463515df6db68ca74861d3787c56a5cb0573b0e7fb216d88f48981a89b990b7bb224c86c7712ca7328a4de177d8570f7070863a6a8b154c6c3338ecca1e959e5e9c69088587a533308b298c86fb0bb0769ef46dcfaae6b33af42bcf4f7b99b)
(pk 9 39 0x2edc8eecb68c82a500e26a26af93d5ee57918742b976051e858705aacfc56176b8fe7b4572823338ce23bd2d84df20850e0f4b86c044a3fd12328a96146df978deec61fa0cbd3b1448c031e8a425ff20c371f4bc1ed77db1df25b0988bd98edf0998f4fca7286de585394dd72f9414e733b1dbe0f7ae6b3a93c828b6f8ee172db6eddbd237d83c262287cb15857059985cf78ede63667ad4482f9d2e77fba7dbe73aacfdae1715bedca3305b1c7f3da3c6e432662ab8cb9d07ec4cbb9079eac3119c2fea158e426f4f515560d7b7c98e3f5d9aca79f1fa0dbf065e62936a14de25b6d1620928dbff1ed74c441676f8570ce7e4fd5b7d0adb2b0ccfe06dec4b423dfcb4622e587f8e62ab6dabdbf2f0ec46c312d3b440b6e7cb182ac362368d5ec53e1a960a8f5193464be2908eb39d2bc7d86bb2d34f6fcf9f1d141e0d1377b8201d778a3fb3d4661b31df894b4cef97385fd1ecb9ef12b4edba5e3b0fbfa4fcb3bfe42df78983eefd1aad89088c7e9eb1d143b87382851b9d748ab80ed5eb37092fd20c51b5476af679c11faad2dd5f625ebd47f0db4f7efeb0c9ed4a7a658ae372748d0a024227299d4c6ca9b))))
(br 137
(br 164
(br 127
(pk 8 23 0x7486d5dd2ef243d60d9223c4bf695e5aa76b3c120e87f2cbb314911973dadb813ddd39ba62873dad3a4c58dec33dabb11694b8781a09ad9288525a4ed084edc41a7921e341936e7ac1dfd113da6d7d19cb62d8fa4af2255e8535f44f4f381a064c877f398262dbddc421dc9113199dfd29c38ce49875dd79112ee7b0c6f09af4f6af27d1169dba89e29e2d88646eddba0f6f17589c4889e4a7d61bd8761349bb9d6048cfdb7d1f50e924e0dba71db96661ccf624bb521d4c973daf41febac32be1f56c346bc40decc5d9729b4df99e1dc38790e4a4988cfb98134fbb3554566714f482724f6a789e0f2374bccf6a49bf74bd7d0378fc97692e2dd2ecfa922649bbbb34b977fd6dc1ed53da227b2d)
(br 123
(pk 8 18 0xf6171e5c5b7638fd162904c0804dc71c383fd50f93cc4269f49a670d8a688f68978cc4420213c714a7dc50e8b7d07e227d4490c777a676fd0fcce3b7ce6a0f3ec589526b073f87e23863464ec099e86dfd1fc19a2514f9c4e1e65e37d02fc7621163d3dd1064dc71c3817cf4f64555f659c7b71f7cc29a27fea865b10ffacb1d99d8684a0a17bcde31553e7b2655f1d80e3bc25b45ce99ec73e80b0c7ed22725a3)
(br 167
(br 111
(pk 9 22 0x2fc3b1b2bdb7bc8b7c541bf7002f0befd8848852de21bb06ffa5dbacc67b432e256ef3a583bdf9f87e3beab74275e4f688bb308af2049ed6eabe7d42e6448bf113b81201d8307a7a297d5e454bdadbb745ea21f885cc0dbe889dc431d0137916c09bb8635b9e9d99f55e2320f3b3377158915e0d05862a9fbf1bb69bfa9e83c3a57ef2062d928e65f8dc064a5d0eec16fd3da07e63bf430245d60dd8199fe0ff5fbc8fb771be4c9cf21384379cb21afe02437036a93caad7ddcbcf8476dd10b2cf68764e4545b4167b99f617aecfdf2ce1cfb33e8fac1357b33b0d0ed746f39bb98757f7dbdd08e73d0b324e3eaefc2e6179e13f87f9ebf98ebf1f87f97e0f2e8e70ff63817d9e2dcb6f1f4deda60c5d0ec9c1ee64f7b37df153b3db89e8ec52e66d6d9f43fa11f7ed95184f814bbdbd11f47dcb030d55d7d80cfaafa2c18b4c6261c60dbf15216732760ee399c1dfe85a0d7d31ebc0d01b5483804074444fa7e17437c377086ee149babe5dd326d099bdbabb65d54110d1fc4396bb7f47e2d7c98d6c030dc05083c16ff6016d4f429afbcc9)
(br 99
(pk 9 31 0x43448b7960f69fdb686379249219dc353db5e1deec02eb3053e3da1900b781fe7642f8778be13513b5f43f444265d032b6af766455453e171fd3b962b25f49cf63da7f4ea2fa7c262911379d4293bab72e96ced1bf743ee96042ec116c444e13bfc3e9ed2da7ced6a974bfa2c11d9e39a82ce3549b7761dc4c6a8a8fd25f15e35c9a5d92d4f98e36a32bc765d3780b047ec494493760222696fa170ab5e513fc9b980bcb7663a5d9f5923709a7c0d7b417cb31d2e059c5b1e75efba704b3710721c92aa6d9bfd8e668b6c770996c2ebd33b99a71b9d8791ddda16c266edb6f31c3792042e9b9bc17730157948cb2121a018e9a323760c5b27dc379b84de67086e991bff69ea273b583abdf646ee24ef8d689a76f1d4a4296072899d7e894eb2cde023b92ca22e05e52c7f9c25faaf3549a885c88ce93765dd44b62267356585fdc3c9744ef2f9)
(pk 7 22 0xd3b74d53b896c71e5ecce631be484c5d5b0b4f7f627a86445d6121bd7ebb44937619e8de46f3db9be43f9047af661dc26f66b923f5763faf2bfdf604bfdd449777f596135e59c7b750120cb756c5ffd8f396cd63b31b7596bb00e75448e31d9df6c6f22019bb9744ad4df93cc6bb3396867fb6a8ee02229228dfed85d84938b6dd17867bb69d243bfdaf383)))
(br 111
(pk 8 25 0x1fca37a49bb8eec30bc5dcb2f5cd66454b9a34865371b1dba0bdf692055e0303cf25ea8d76fc44515fb77ec9c2709efcba76898b446abeeeb609b1f660e306b997ba8eece1244b32bb9d8265a63077274980e4b783ed2feeebb6e98c8667b79f6bf6e9c66357f6755155bb8323b8ac71afc0ca203632bf0cbf93025dedf868f84423f65dedcda436eb0cc62d0fb139b365bea1747deef0846eeed0d319a8c6cdf606c30befc3193c98b07f2a4060cabc7daa53448eecf555865d9441217bb36188b99cc88874ce8b1dddc0703405051ccec5a6336bec26bfaaacb01bc2a9a1d0fd7c9fe9213448ee9f498514ff2727fc692c2f09803edaaaf0b79b71613aec88775b11be31dc568945b7d2559fd976fb2d7d)
(pk 9 26 0x46349c5b071f055f2bff692110790281e630ff2beda13c5a7a35f271884e79a90613f2c7f1d0760a738877a6ea2c7d24360bc0bd9f6afe0c167b8434259621d10f1301b3845e2139e52c1733e5c8333c3524782af8b5e7107fd27ae10d82cc9ebd90844febd0684cf345eb2bc1b7f44be2f1fdd4b024038ec7e85e4ca2179443efc3c9da3f8f04f6da6bf57c92ba93cb0f3a303d253d1dc038fe1745832d19edaadf3aca3ba433e0f73ea22f2e8233d3f49fd1835838d7303d8e05ee13c98fb4c782af817d11fc92464c3ce5b46b4c63a886c06967f61d83b0f4682cde274f0487cafde84b73013a3288b9775e219249df16be809dd427babde784ffd976586c7516b6eba35cff3fa8d6dc123d44e3b2145869f6fa2bcf2b62d9ec451505fee33dce492746031167b13a599db5e7d810bb465785f247d13b46c1824c1f6e2be7a4f7f6bc2cb214684cb68b223d692d1dfc9ddc178793fa93275ef70241e75a34de75bce9)))))
(br 169
(br 127
(pk 8 26 0x20a9e3a236d915498ed24355f39c9931b544f730bc06fce91e434c44630e7b5fda7499b43afbcf03e9475a7f94c3db109a75261a4383ca69f2217917b621d3d75b76abd4cbc301893832ea5ed3a7cc24442fe201975ba873eb4968ba49459cc87cf114bdba0ec6916d42d7ab4e1ac30bcc24c5a5bc5a643824b32ba033e7e73b397166575890ecf7acdb227ca49687b5ea45b9be7018edf2fa69df23b39a9a1)
(br 171
(pk 8 23 0x379ccf199011d9a8bd551b466087da3c13e89d2e1743a8b752c5d7a83ea7076be5ddeb1da95a3179f4f233deb1ebf384c16366afbdffe03498afc99553560eee5dc9cdf3ebd400cf3d4b18a879262a4587ed7ff69ee6b01aee7c17c88352f955189dab3c3e25af43a82974f57c90c3157ed767d4bff889eb0d126fa4cafe16e8be5b1a67ace7496f99ff21f1d878214bb462f297cf2f900ea2ffa98ab85f74c78236607bd67d0681f26afb98b63d49c5bd18f51d24f3c3cc694a2dc8b1e462a294f3fb94a8b0754ed19ea7ac7acb8ec5e29da34b8347697a97c65fce7cfa30fb5be0353154b92f7707fc79240d3d6941dd1be71da3c2f2ee0cdb9ea8df925c3ddb4ed7a8b72cb6031d9f5d1d7ccf7bb46c624f2dee1f6932a2925b67a570f8edf21e65858eb6e8b7a307a5ccfdbabee609)
(br 107
(pk 0 0 0x0)
(br 167
(br 111
(br 104
(pk 6 15 0x4927db2ba7476bb93b51898a84a83a4c30648eb24a1a0e134206af05073f0781a0654898ab6c29b9e13c98c7fb495c1a86ba49227a807)
(br 109
(pk 8 29 0x1336dba139b874ee110ff08d96375b07e77048b6019f874470c04a4e24227b4bc8ea101236c79bb037d31c3f0ff8f108876f85f06984c732723110ee52dd47b7e83b7a9316ef24f0d0743c6965e56cee4f0bd1e276ab6c1d07c4974f6e0d830e83ab4d7f27af043489033519b324c08df69c0e31536cf260c8c9d987f9b7c555355509a8f36f3c013261be11bcedb0ebc2dd5e47c144b8aa7a137587d5dc76d538c467703fe3c5e24c4d1b85e4e6eaeebb4eafe04aa6aaa3e0a25e16785ec10dd1e1e18f3c6e73024cfecc04b04e074261c799e06ba7668f06877276d9fc9)
(pk 8 30 0xb413e0c091b889cc269790723fc2dd3acee1160c764a60e4c03a8360e2d0d47aa6e0c7e17b6e47e788c90c16e9dc6e75ffc7d0ecd3479cd7901c1fe9676bc260a4a4dd985e3c879cb893186d39b042f249dc83afe4f0eaaafb29cb66d6e84c347c10c16e86864f2696c0a0905b0ddd030c1293dad5768030dbb079926642a43408fb12224facb3ccf877199370737b525bcfb649125f6bce6296e808dc664039d79e25730648074480c9a10cbcf92131b80bd068398df62d3b44be272fd6d8195e4ee5e0e0c6e7b56ccf4990bf689d1f352c2d9191385ef08fc4a6cc43121f63b47b744c525e09a67b52bb1ced5b1315449c67a85faa1680e18aae87765909cc4f5965d215b2303ff8a874f570be0fc3)))
(br 79
(pk 8 27 0x8f1095f54e5a7a251387a9c66088ff54d7fd0a970cb32bed0d9a2a65abe4d44454748f57a4d8601c4edf6de5c1e249ba375f6a12bcd9a5c7d3320f4f44a215d3cf2d122eabe4c22aaf57d0b6e0f6d8cc89497c429765aa40387727ecc111bb7e5da6aa6b4d12cf67a88ff69c455343f79942ffa5c0bedd498d36f9c7966f9c623fca7138eb6e2e9be1b017fdaac73dabf9c7961f50d798caf7a91f3d128a9271ccb7508ef660f3c83b889e63b7b452d39bf5edd1f65c3a5d1a75b37420ed110e18735e526fb1eba2849e23076bc4e26446af4f5e6fb0483db6378dd05219aca757d836da59a7df6af07a89d8d32cc812fadbc900fa582be776aa4a1db1e095f332366f33041d1dd795f26ff93af58f5a9d3d128c114b65938a75d2bded07807aa88f733f715)
(br 99
(pk 8 27 0x9cc12d2f3be35d10efaa7b40d5d0899949b4ecb231da5da6a3c9e25809b79df0ca76a982bcbec8f3070f4df4e027cc7b11733193fda7af499ed013babb0126ba2b613aecf69ed4445a7024b97911ce9be769fec337d1e2706e59ec3faee234ae7b25997125e476fb373746f8337d1e230966337578e8f5b0387ed0dcb221cdbc830f4d66d3da24442f312cf60dbcdd2bad8daa22376398ed476c68cfd997e7a732d2b9acf62275a5d7f982bbb74b64926399ed58a8e6469336becee8f013447358a80c463aced26bb8b5f66d9200e6f8240912fdba73ed2576494f69cf59ed36612d269239bda3db76131ed8f08d24f6fe08ed23e24474e1dcf6a89b6d4baf7d)
(pk 8 30 0x3ecba6ea4d3d6d1b41dafb4b09a8f39bb31e40802d6db20e897d898048845bba7187b6ecd76d506becba97b4e5a4f43c1dd772d02e5e09a266b2765caa8e85a1a7d85fa2681ae8ba8907fbb357feb3eb61c7898a85a1e7300f51976c3c19839a99e8d3d3877196990e98f0f7457c0cf5915b0966b2db75a7920a76c5a3fb7577277039dd86face61d4b852b67d71ed461689a13cbc2d3da5e791ec4f2613784290ee0cc1e9c27920189c5a92ba6eb6c3c2722de07526ee5d1d9a8773b442ea7fed4512929d0ee44038090a329d00e839eac18c344aed6f6da74980b09))))
(pk 8 22 0x2746b989aa6aaa030bd7f0ed7f7d49e7d47835e301c03a52e8f231e18b52b8063e09b50bb9e3bcb18cba3c93d86aa8ed7f82c1a8f3e99f2b87d966193da8c66ac301bec126196ad806457a0fa0c161b31a948d41c6edb13c360d01d2bc5b3c65e79c6030d9dc4f6f09e48c25161b379c2f35a22dd54920213512bd33dbd76ee03dcb12eee273ec3ed09cd9b8aa49f62ce2a93442656d967d17aed5f249744e366110d5daaadec30790d7f118e85d1320716d2c774932e3c078363cf203475e349018d9b8cfbaa98c06ae9680d1d78d245adb1e51f4a78f548f1784d5ff7)))))
(br 174
(br 123
(pk 6 25 0x2b212a5c482cf12a7a6ad51fca7148fd16928280a8b1d3a494bd44ec659c3a489450ccbf906d3d07a9e83d920245f25d67)
(br 170
(pk 5 14 0x375f72b9b9d526d29d5fdb73da92229780f1)
(br 168
(pk 3 2 0x12babc0377)
(br 158
(pk 6 28 0x86f28d01529d52edb9bdc46e294bc44bc9a60f179c71488ba69d5fe6d65cf42dc8f871194d16114beee71251b485f4af859edee1f)
(br 167
(pk 9 27 0x995d797326d14a7c4a2329339d16ebed79671adeb39afe3b19dbdb6292f324dd01c2a8c03b092709cee893b3979a8c3cdd75248a4776a3225e409447e09bf65b359849d5749295decbca57d3925794bf062eaf25e4dc2e6a74e69c9e6ae9906bfa4c2e3baf5ea7c0f64bda68caf27b46b0daf483af2366a54fd7ca71bd124af27d2249290dda74f9821ba0ff66d249ed0eefa366fb06fcbbc86cd57f149b4dda75b179a2516d12d2dd2685c51bceab4ec1cd39fd3e49fb14af4193dbba13f2dec3049cb6bfb4ecb21bedbb2b87f478a9a25d5ea7d9695d266eb792bad94e290b9ed00913d9f4750895c8846f29f499acea29696d927ed3d1285e57be97914bec767d8f0345c24a1374f85e9eb49f74e3f1a6db80d377b784db979185e74b3b05846059eecc9295e3c659e4673da6d448a526cb1d88ec554c557f2e9815a58e87913c78777679e84cf766af9054a0f57bdc7354b8a8bcbca5734b5b07a95f3c3b7d1aa571d01a225767111557a7d1a697a24771193241a75969237b98ecfc6716ef3b787)
(pk 8 29 0x8f2d8d37ac93754ae27257a5af39c3c958ed8e4b810b884e5ddc7ac0d1f5069e8793b0da3c34e9403a5769ca56b5ef9caf177087e9d6926f24df44e17016e817fa9652cff57cba67d21a73ebd60d25da87c7615ea7436e803cbc763d63e8f52b84038e5df06fea5733e957f3c4a33d1e454044adb419f5ee20d0a75963b348690d70d12f2849ed20d3aa9a385264167a74afdfede08c9bcc782455eedb1e6aa32a4cb8f2e9794253671f71cd5cc16174125df3dc54767d0188306b6c38760ecfc8367a3db4c34e70bccfd346d530ee952e0b5fda7257f7339ed8ef9c3ebcabe42af1d3492e69cb7f41a54b38ec06c7529a875f60b0f))))))
(br 77
(pk 5 15 0x25ad4b271d9380c369d0661c2723293003e2ce739eaba3199e34e21ed233b82fb49)
(br 85
(pk 8 37 0xba8f0b01aaae227bd67383a6cd665d988c80738449950d57d8312ace11a3ceb9271bbbc65e74e8d68ccf1f065089ff3b781a1f0196cf98f1f055f4ff11960d040992655a36dd3d0116a7a37541be54051a495d69d3c5e4992a92ba1e38c987dd438caa79da3bb4e9660cbd8de215d62492723e2ca6a57b8bae08e0cf8d37d819f89772406f7429effa943a9eb468f7c83f1d447eaf)
(br 109
(br 127
(pk 8 25 0x7c8f9ecfa7f149b4269e92f9e7d493d47604809422d0eddcf916cff1cc82bbbac67af884d327c401c6de221bb8885200f5bbac46b6a2e3c7122a03d2d38ed1e1a9e4b9b309f9e612d561be4166d24eed5f3db8a4ed8111f7d10c90f216e30e06b480c3c3c15dcc67a88c8d9abef9c21dd6d624904eecdb7312da91fa6d0f976f63dc68f77f24b9c8d1d16e5c7f69cf687b735d9ebb71092e765a8b5d)
(br 158
(pk 5 21 0x17913aee1b1684cd271274f09efed19f40bf9389d92e46aa94ce31e6307a1cd5861f)
(br 167
(br 189
(pk 8 29 0x4b1d9ecadcf6453a1b89a11fa385f5c54213703004e6840704d4bc9cbb8686e5d13ea844267e6a34125ed39ec2616e5d1fad20d75006220dbbaece16a9d67a02d8ef93b9c217a74e684237901a84e13f4136309a6e3b694f4c11fbc297ad88f9e85ba49f576132d044ee6981349c0ca13ac2f1fee85d02374b309af0b4aece347877d39ed1a6491dda5a3f7412e77028776e84d7b077427b1a67b5d40d1bb49faa269e7a47a08fc3b96a5e090f5a16a835796e904dd272ee06013f61c980648aecf60d01ad9f429c4d3cc149b0df2e2a95d2cc76411f8b5bad2f0a5e9e8bb6e0f)
(pk 8 32 0xeb421b8fd36b8aaf4ea34d45b760c43bb7906e86ee1b846bbde40c3cc78e7a49234f0c3795c2edde7a49f93e4070a4920b4e84d74fc92bb7d0895b0b5b473a2d19375e4bbae979332936dceb3049c2dddaee33de46988945ed0b474526d806228f89058d3619f88234fe47b5f463de5c5452c557842f31cf223fc1b7622ecd3a0338447fafe7d31be460ef23ac354979e072f3fd13b029c68f678fc118986ecb47cf4033b069f44484e1bb82c672e84b132d90b997713ed8825def3a321d8dce72bc98733c84cf8f1183a4be0f1b36a330e4c931de0c8703ef3550ed2695dc541e9eb845d49b061a0dca91ed9e9c2139261e0d1267c786fd79cc1a2469ea34bc8c9553f495c0eae9b86e95d08340c95f489ec97d7c807738525d3a885edb6f09f4a71a695dba97926f3a7))
(pk 8 21 0x1eb7c85c1a70b2d1e3caf2216dc8aa35c2fa4d1e09a204e7a7f97a9e68f4657f4aef58ea931d8adc24591752c46a78b92e49a7b5bb92be198e4792ece796587da1e5c23b31c34261c37793730931768cf5b3812fe8cfb7350ed7f486aaf8ad5563b3da68ed1e02229fe5d61e90ea240c6704c8c0397409288bdbf48f5b20e04d247683351541788c8ddc523b16a2517774924914eaecd2fe47da17b774fecc3b1cc5d732ce22f94b74f3660e6539e3b9770d491d80df4db87c46a792c7f0db2cce3b85a447492132088e18b75f3c68949b7e8aacf5fc1945a48d48d86afb1aab0e1c3a431d9d3ae7861b3e8ec4619dcfe43f6a6585b6c3eafb06bf8b4061d0f))))
(br 193
(pk 6 29 0x38233b82d520cde71e4d436f1d13d8eee60ca25867519e1cf50ef2a0b2565c0b1d13b463e3f5dc1eaf)
(br 175
(pk 5 15 0x43fc9c60dcbc766325f16971ebfb23c3247c902fddc3b0d6938273)
(br 171
(pk 9 33 0x70b8228adaeebcbed255edd47bb308499dd2f906bd09ff486fc147f100995cb43b1db46fe0450938273d125efeaa92bc7b0392b88aee33f14f0457924a3d0715d13b516dd23d3c76cb2f22ed35ee4b1c1db1c1ff892220faf295d1ece9febf9b5e33b457443ed1db4d1dd535b6f71797738205a7424aef68d3aa54dd4ae4afa35dc44230b9753e8f135e47324fe4399759d559719e3c6dc2f2e229ff770ce228f7c8bd699774ae8f2ec90d302f1feee448b5b02426bb492ef2bb1c361389f2e7190d7a1b74fcbc9b39b7137301d78ec4241f11259ce1a1fffeba61b497307d9cda2d5e57f22a031d98ebe1382f976a0fbec34c8af28f5d90d5f07e57a51263efa5e476887d68df6925fc8ddd962d69cbb5b16dd4f995c2d230ea6d1a60c8febd1f11d7dec34c9fbfbd52a57de90915b3d62abc14aeffb992f5f69a4190d1efe86c1a7d7d9b45ae98ed795fd4aaa9a874f50f14b7765b460f4f5790efbb1)
(pk 9 32 0x179e2718f0d9ea6aaf1f77737648edf24339d9c565e6be95c920ef3d8ed51756d2e3e379c9ce77304e704c2430997332626e607304e73ac569f497fd1a17b6c320b63b705e17339d770e832af8f30e4ea4c2de34ff05b2a5d5e52b9fd25ab70bbf68eced60bec6e16ef2bd4ae3d6c13d7b3032fb22492edad5bc98dd92418ec1beab386f7f0d2ee01671304e740c9fa9507cb5a761cb8b68f7da4da34906b1df2c414d11cdf5c1095cf1f49b462706c683bcaaf2634485cba93515ddaa2706b1c52230e841320b2ef243695cd4cf4456f1b4e3ba24c4e2eb6de5d963b2548c92f6c768d86060ce23795dda338fc8ee5debc86cb119eadb3147a350ec34295a5095255880d3d68c7d66586272e8354a7b0b6392bb831616df22583fc094b8f8e0ffd0e3b5e9ed49176f295c161e51638e0cae9e974ce34cea1d1ba1d1eff83d795dda3f7))))))))))
(br 133
(pk 0 0 0x0)
(br 136
(br 131
(br 161
(pk 9 36 0x3dc1b8f8db2dd76c73ac6a2ddfdf5bfabd7b9124611f4cbf5a69103c2c63768a30b70cc3e344232149a3f4eb1a6033d87ad35eef34e885b4a714676b0d940f7b85b22ca328108fd65128dff3b70608fda881f2dbfb0dc24699ed8144bdf03e44df2183cf7425abb1a697885db963288b0cfe7c9ff93ca04746ff03f94aeeff6fd14d73229b7d08a5aa5c5406ab6922a0bcad1e11f2c9a49a86c7fa5e1e94e0f08ef5e32efe4d4894649ec3e6ed2f5171226adf492a8421772b1fe0ca7a538a5177f80aad7a2d4bcf7f50b42ec1ba68b6fd45987ae51a697a4af5a5e0e05dcc8a48ca7078fe2aaad7a979ed24965172b69470d9c2f47c890c2e536f8d34bcf6bbba6230114c05b5f56e8b7963d9fd86e5d53a6c35ddf56590c21bd219d322bfd3d65aee97ea9ab0731a4a3f4e2ae4aee29a3cea2b0f43e6baac311bed12bfd76c198c2ea2f39b)
(br 167
(pk 8 31 0x2fe3ccfe25a910ebddaa4197f6315d11bed4b2ceadb67173b4766ba1cb8b6166fcf5a73dc63aa6d1db5de6c1d86fb3b844cf241f8b6a644daf69787e4f639c0ea65a6f9eec72ddd5ddf2517b8b48c23298ecd5fdf07b3b4ec320df23b65aeec72198f3c6398b6986c93eefadae22855f0ce0b359da418ee85ee46978164f2d18ee89fe446762d3aeed729c5a7607aef9e21c331c7628c832d93da726586dd06eeec66393cc7676589d9e0b97653826d85e42274f9d46ec744989065b5fccefb2ffd39c17ca5e0292e01ed8a79e253ad86ffb4e353b6bb7fceef360c36d79b)
(br 170
(pk 7 27 0x34e679769a0b1db2c9960c5574d1ec76f835f233b5976fb4f4eac6d3a24a72d2fd2dbea0d7c9ede69d0431fbed2c52c06fae59a8a31ecd65c428b1732fb92e630b83596df67a78760f7fd8e6af92306da705cd9c1)
(pk 9 35 0x510143ed71b31062d24bff8c1de983b9e63f77da7c69af4e757c9e1a7f70141bdf39c1da51b378d249eafe383c76670ce1e5fcf37042f3f31d8c5a8b2afdda72af6c04eadd37f5d2f216510b7d250cc7dc0290c445a62d3b2d561b0748c3f5d5fe97bed1e4f679cebd1a6af83d8e9b338ecacbf99d96e9b4e0de3bec8bd53590c5af749318d5e53bbb82b4297a7c46a23b338fe621f07e90fe1f0ddac41c73dcad1e435fed51169d9e9b57c9ecb1d99c1e3f3298e5c35a9927dfe4dd3f2d79fbafe036d9d6e99d4e75eb2c2d5d4f8cb0177c757fb4e259bb9eaf8ecce0f7c93cc63fb5536222e31cc7974e9c66b1fda688dd303e447ed3405ccaac1f2987f8dc47ee11bb453dfe3b524da5185194b1cf5f2fe060da7d17287ebfb6c05a5ee41ddc7627ef85c29ddf2c28f294da6ee6217216db5c56c75d88d2e223b6fb38f33385db61e43367be9c0eff6ddc1abfda757cced2232f7cb503af78d0f3d5a5efb7c88d5f4baf49ed21607c76e981217a2ceb8e3f5f6fab74065d4f8ac86374dbe5bebb8d3016ba5e23314b82da42e77))))
(br 129
(br 159
(pk 7 17 0x38abc3c3dba8a1d9fabc05ae732724c1e750124c7a6d8481e8f3f81fee8d09c1a45b3b4b45a368a5e93f31b37cedd4900f0eff8dc937bc2842f13cf7c76ecc853f19e251a4386dfc046e8f53)
(br 102
(pk 6 20 0x511ba2c052e3b9f50abe3e894d4cebbe0ce3be1f07642030ff25df1c23710d8ee9f01a5c038dd5f7367abc378a1a637518f21ce7ee27)
(br 161
(pk 6 19 0x1a676d136b7d967d7ca5e1b5060ebe56d776fb2e14ab491e9ba3ff31080b5086dda25d3e87fb8fa3749155ff07baaf40289d3667)
(pk 9 30 0xa61e1b29de62357d4ac743bdce61097745cd96fb5fc7700add3d9ff4bc9e47cd883494bdbae614eee79c879d2ee766e9ef7c5dcdb0bfb4c1c733ce3639b7fe4028ef260050a7af93ad123b89452ab6b835e67b46ddc60e370edfaa944e67b270090a1cdcdf0f804230db440c2aacac02d52f08c36fab98b63a3ef9805f709cce4f0d883bbd787daffeeaf5e9ce92c71e6144e4f47b7cce3b65a6d0c370f3f0d456cf3ea966caa19c3dbebb00a3b11abea543b1defd310a49adcc9e8f2eb2c1eaf1a69e8d70e76a9945823b84b497d24ba90ff62dbd8ec028036b3acbc5b1dbcc02eeb5c227ec7753372ece6147ba2be7c32891d882ce1280a75175ecddd74bc7710b063b9b8d8238757b4d146294f99c3a2192a2bbb7c5d958a4ed6eb9836927610ab4eeefe6ffc821dd24fd44b0a9b1a69f510787a8933abd0cf679cbc8716dcda8875c0f014773ecde4c65c483d1ee9a7a7b3e94edd5dc5b1d0f485af4bc854bfe497f9b7c97879376a6ea5f7f86e028efefc43760d168d6e983c99da439a6307450c92763b88604bfcbc9e8fd2f208ee4386a5c3cbb938cf1e21d73dead5e7f))))
(br 123
(br 124
(pk 7 33 0xf31c0dfd7d499146ffa967c56537fc8332a95831b81350bead2f89cebf43aec4a1737aacc4d2d1a0f52879fa969c45a425ff697864607f8c437a61ce9c611aedf6ce713f19cab2d0185cde6233e9cb75e7daae7a61a7aaf5f8dd3c15fb9efa593cfa8199dff69afea355ee9904e334878fd3a9ea19f69d16876fda2f83fdd8c7db385bc42e6f1dd165b695fbdd3aa7)
(br 159
(br 181
(pk 9 23 0xc4fc459fe78994f2142b6c7b0b7ec441969eac23659763e3b33feecc8bfdd631e9d76851349e82356bd5db549e43a59a5ade0c3f3f4ab933dc7e3874e676d045a48c3e36bd9cc7eff48b35426b1089e087e82758cffd20e769bd665fb47f6daae1c7b08adf105e5de0e75983aed88d2782db253f043e73fe8db37f11fcc4b6442dfb4985a8742c587df174c5246f74eafd5ef199c4be1f07ffa73319b7061d9dc74feafea0badeeadaac1c457601db6428b22c4b0e69369482d70beb851ec521921444fd1bd0adb7f78885e3a708988fdb61f3d85f263393d04e2fa85a47f63689e7677fdb242d33cf6bf92cf8bd625498ee215b27889e27e8b7d4b248ec53cc81b7b7d98d073edf5bfc927bd39249e9bd26a9af72df14587c9e45c384d227116a08528b22dd35fa95c6fe41c776d1ecda62ed1eb7160e197d)
(pk 8 25 0xaf92f9c112d9187c11b9c7ef187d053d663693b1ec3ece11e587838639d07ecde338fafe86c6cccf9e0d5eb461db6cc72c3d61909ec83c467385ccfb49a2cbfb1035bc4f3f4dad1aac7e1fbf152e778c9e3b99d3a7b60da4761f16dcc73fe871fdb250529de641d1a7b78dbc7d9fdeafc252dd5957b6d1e7a15d63ea48b4522a87ad53d9054a379070c5baff70cffb7d0fcea5be7cf3ea25a3245a8ceb1d67f3cfc2fda37559bc70b547ea4d2d8dc25ab4484ac50afb49bc3243864fb8de25db0bdd23f31928bc26c38e276f707807a97eb67f13133dc27d6a616fdf81cc10bd16460ed9fc5cc709f4b61b7d5869d7f482e724bde0af9c5baf31aac7fa7))
(pk 9 33 0x1f2945968fed5732e6bf81f8bd27edf74fbec1bff696bd8df7fb4e6d3ddda0782d675e906234eafeaf8eda53c948b1bdcd07784f78d214db7637b518e9f9607e49bb467b8732587064842b37bdda73ac45778efb5b27a693186c0676a4c775d8ed0ef7068dd1a28c53cb7fc7c673fbeda7c305ae6371daffe23f209f62d1169fe44ec2d82b0c191dc526d2e8c6490857c4f321148fe6d4ea48c7c2fdbf5b6c5b6384122f08b7268a5b6561346fe216a10d16d871a21769240c2d497d8c5c51a9d6d9fbd8ba2e7844326789e1232098a2cda8d0de9d3e49a1dff1480d1a45a367df51cf3cd49f24c5b1c8cc30c90710eb635d3f84236d076e657d0789c4f621927e14e4386966faa2c3b9f1fa1cda2976896459d37322cceca969663f439269112c466d1b046763f710eda98a49163be19c5091a535a59b7edf40b677253c770b8a54a7d7d47e3ce4243e1e8c5b068fcbac743bf6a3409b0ede6dabbf388ed2cd5671036c32794df47f468fd313b0fdd98f87fa5ba607fb0d163f6973a31718c45e6382f9f828ffbea747ee2221a4f9da2d69692235d988189367c5c3ef4b930fc5e6a0d63bf6a0b5616f8ea86276df7e67385a3af)))
(pk 9 38 0x7da3da70eb966a730554f3c37e634b8d7d320e11bb1bc6c5ddf8b8f66f733b05d259c6f7d61b7b94c750a4b9ce88bbbf6d37d7efc103b27c25365bfba709a6f3a812e9a94a6acd7efa93db6f75d85e036921949ef440516d44e16961b5e932dd7d53fdeefeb2dd332c05769be017e78a103e34ba0de5bbf0dbdf48b776f19c2630bc31df875fd7ca3d26cb1da49f44422de1dee9baaa80524da3be6f99f4b35876e7c4e27d7cbb45fe91f871abfe434eb757a1b08cb9c27d7f51af938b9aee69df23f2c27ff1bf7caeeffa5e3a27b381a3e8500ac4698f05b7c7939b4e7adff3d805528d4a17d94cda5b5fcd483079a75e94c848fe17beafea49d5f662bb079ab3a3c86d2f90e92e6ddde297c50fb51bf7bb4e75b53d8056d90d58dfa3ab8449144dabb74465e617626d3b5a7458056dbdd0a5fe8c045b5ecf618dd363f))))
(br 131
(br 170
(br 181
(pk 0 0 0x0)
(br 189
(pk 0 0 0x0)
(br 174
(pk 0 0 0x0)
(br 104
(pk 0 0 0x0)
(br 84
(pk 0 0 0x0)
(br 175
(pk 0 0 0x0)
(br 127
(br 89
(pk 5 14 0xcbb6230fb69a4b77ef3c822533f5c2b8a7d7727d73e6d01)
(pk 9 29 0x33af42f7b9339e1c7ae33be4239e7b55f423b129a60ee7ffe4760d2d1fc447c03e5a1a6445e1709ed35288ff037d996eb07904160d51d7dee16251e0905e6ff9eb19c0c3e05f1b30bd6641a0f03b237a426d496dd2f7bb4e2d19cda0476c762f34c26416a9c654d43966b87bfbf71f085aedd09a740dcb6a334c7b2d4bdaa1f1fa6b20aa47b6e85e43e79eca678ca42f33ac5a7adf6bfbfe1f05fb83e28170162e0596bffeedb80485e4f34c5bae0be49f72f1f62fe60d3eebe67878f714dd16a775434cf5a112b29753e462125e69846cb6536f55ff4507f9734abd4f9d6af83482042d67a283c26566b809fbab77db74d306c79744a759eb2e6f5e66e8b84c996bdcfb97d996a9369744af349031686b8b7ec17f7379d2dcda6beebcc848d9e7894eb650d7329134efe279eef6675fe9447aaa0334d4af70b91f96160b9ed048f19f3cac019b6a934cce60905e62b12d7c1352dd1ebd358967b026bb67069ea92f97fc8ab75ae421b4eaf4764179897ecfb0bdae256d105d63e152857a2d3dc5e29af3e098b4562e33c5c7c9e2efffdc04c7ce11464f74fdcf053af90699f1eafa942b0b1745e413d51413f32112845d6bd04f5d3e3b239b))
(pk 0 0 0x0))))))))
(br 130
(br 124
(pk 8 27 0x3c22af4ebb12832b15ef3a0ace9d01b7c1e63e978463d121894ed065be53f31e477e263fce4b8d956568b4d9be3060cbaca641abe035fde6df1d33a743669fc28bcf007e3f11586dd6d46134d468abe71380d1aab7844a8b35bcd88c71d74e63b10b714b60c752e1b1dca9650ba2ee9eacc57613824a73556d360eaf688a90f6919cc5a76abc6fea2cddf38e3465cbb1b075958cd269cfdb3edc1)
(br 159
(br 161
(pk 8 28 0x35475852dd4698e7fdb0a9237ac75b10695f179c61395217cb86fb54da8e896c2631e88c71d050ee3bd6ff8c1e3d6e1309d89e61b448d961e97ab663b9c516ae39ed5e874c65ee783cec037cc3edda2a6516db546d58d5c7753821ba4679b758c3e31aa409351cb96d7744197844a7539f6e05e440c6ab1c8c06046a6a71c1a9738c5565afe533198e0259e17834e1f329a49d5b63ca548c17b822508ce0834a63b36ca6bd6efd8103a04a626f0c5847362acf3afe5494cc7a71aaa6751dc46576048eaf58e3351d83db4c06753dadd49024552708e6c264df84afcb89404271798fa703d881fe3b8c49c075bf10ed967a87cd3)
(br 177
(pk 6 21 0x12556d57752a2dbabd0466ee3fb07476c1dc77d60d1dcc7625495654b4e3faec523f4f6bd4a245b7109a663b06bb57c1fe3f59ef09ac4e34cc7887997)
(br 185
(pk 8 28 0x4ebdb36eacc5453ac1c4578af423530d99aaef8e119412d857ead6648aa2de641317fdaf0be2481459a9888ce31d1776aa2233b1d5770f09874556f888d353510daee412d97eb069b1d9d6623843de345b6feb1c21a0d9c5bc6e0870d16f8443a3e65e0c1e2a85e955e94fe7046be0f6dc04e71dc69af65cbb874550fbc68b7cedb3858c5dd56a21b4a90444d994c93e6c18120ff7ce0d183e21e3c9e6ead38c71d2e1f6dbc6a9)
(pk 9 32 0x758ba65b1483b246cc361f071d5f138a11dddc261db2c881d31115fc82e98a4c15993c10fb46ccea0da416ef19220b159907d584c8c3b34c233b93df18bb8ee9cbbc5e3b6c1a09b5191571798aaf1b2c3f8e90b9911a7589c11e0b6cf38b13dd493830640667be30744c3e1fc972322306bba7e9d7655e5e38a2ab4b8c432f5ab724edb064bc58a59067b4263c93ba7069c182b7c70556bbbc26b0bdce9b6a46aacadd888c8255ea98ff38854c5263f9aecc713785b67b4698866c2f7a996715b1542f11a6c942173234ec13f8971de1154539e885d6bb809625ddc48ce279388bd560d02357d86cf1cb634c118c7755b8df6b8834796a892dd12743c82a0beb39ca6df5ddb703084c52edb78dba34c05a704e3a8a80cf3cb1dc1d13c708c25f6a53228d20c795e08aa41a503669ed2d455b894195e9c1034e75ff7aef9a58eadf74c4a6cd09177e2b6bb3890911ea13d3887c78e09ed8f21b0f834065354823c7274549183f4b5fc69823c73b458c6943e5fc8809d39061b78dd363))))
(br 119
(br 174
(pk 6 18 0x65f859e84eb5484c464ba9a8aad5ba7f8dda3e665b3f5cd7aa8ba51533d60f11b2caf8be75dd1edb)
(pk 9 34 0x19e0f1199f448aedff49af8a4065396d16751533e71c52136bcc761d671aa53fc57c4db07d52422b6ab4b1554a699b62679a08af9b745f5aa69c6e3154c37d391447e10ddea256b825f1d3386cf367b51e4a2221e94ed46f0c5374526d01a7fc62b1dd160f5d43b34c3b25074d75c516bb6478455f6ba7bc58c15f16e89855d38068a3ba2c193a9ed36a48d351d501e1dd24df8a2cdd5d3892854f1d39c44c69b2c23aea26bf99c54c2a4776f4b0e1245a9528d054b7488dd9ee9a4e9db03d4d4a351d3c2266d83aeb5b7fc4a6b2179a75ae3b1f0f27aca9078ed3acb28b54152426434a9c26d6b80c8c21d38eb69dae0c9bbd65c34cf9a6891511906a7f8dba2a908ceca2a6d7078954a44266d2e9ead38d37980efe690741b3dbe6db7ce9d0f83c54e9af86936c520ea9a69e26baf9c2aa95f7ace2554794cac464e254874f594c8676717a9167cd3e12888a7c761379b4e5115bcd8c137a906fe03ea97590486e728b89d44426232f0a7d534f56d36a256bd58521f1a6d3b8ddc925de79c5ce3c8d9bc6679586c3e00f89199eea3b83d128b7d6f9d3fc93ae252bef68d33d51edb4f))
(br 158
(pk 7 34 0x58782417effe77c745bad1ea50efa460e8cb8869cb93fc9c9f5327c756d56eab1bea325fc2024321dcc5c44c7d6167d9dd2ed545ed8c7cdae844589c77c7710278da71e8fb422f00959c1df5fcf6aec7f1498d15b7)
(br 194
(pk 5 18 0x638854c3ae2a739aa5f890c42f592f962b4e869c0af4b79e2bafa3c438fbe213161f)
(br 104
(pk 9 30 0x29f13383bf5844d998ed41bcb9e5e33144a2cc77d6e07305a46cc7978cc5128b0dedd3fc1df9ce08ac89ab2efb63503c440939c2634d7b2ebb99c0f1b0182c1fc3e25050e08788c837184ec73b03f495207ad335238acbedab74ff22a478196c221e4485907559887eb039c611e383a97db8db2263a6be11ffc1d379c1fe13154e357f899e3f4d44e718d50b35379c263f8ed1e2beeb23971d78ee2704de287041ef320b3c56ff8fb1ce31d9076a4d23afda891b92ef30ea3d8e17edcd65b5dc0fab2152dfc971535f566153e74a107054596cda5fa2b0c86de302da846b4c970f7ce8f10ed9ff076946f8e358d25f49c1df00fdf0bcced3775db757f2eed75da4a5b6f3264236fb5166a9a8be34d7756e82bc62b7d2ce0319dff2d307e78ce82fdad7710a91bcba2c7ebeb07dc671454151f5f78cc4062b67e38a93a63a1b38ce3b733a2c837392ee34a11bc6bd74ca967989c6be8b42712a845e305f16fe10f14ff78cc55b9d8c0f568963)
(pk 7 36 0x14de179a7c4657d89a70ff70befaf3c0934e1e69ca6ba34c44aaeb8dcf59d4b52b5e5c20cf3961746cc4e3712e0a5fad7659ebab5dc36f1ef800e9c478bcd1662cfdf6af9db68f0d4ddc771cc60fabe14cb952d38ee57f8871cf3391546bc6f9d56db63efa982f4afe84822b45)))))))
(br 127
(br 119
(pk 9 40 0x18d7f62510d0af4f734cf39e869eb89f3e7a9ed3183e8bf203bee2e0b319ea8abfa5c8c8aeb031b3f32135c8babe73af4afc54fa3cf5074d515e1cf074d5144a769eaf6bfa5eed241ec76f922eec5557c9fb61798234c0c5519f7ae4216da8ec26f93da92bb671fa7398de14faf45ee78a5160cb2d761d350fdc82e538a0f8ed6aa55cba962320d1d87434c3afb5fc76466d8bd3eeb295ea440324e78ae218d36d1ee9e178ee9f5c8a53d7984c1a037cafe1f3da6b450bddc32e78741a7ad4a0cbf7b67b52a3cc247ea7f8aa3b059b6da0646aa4824ff3553006f190d557fdf3ba60d2a4826de7a94d52bfb1555bb06bb4ff785fd1708c5e08d1ddb33fb906f9c6be12a53fc764147ae85d8e9190653904447665bf86bf6c62519fef6de35fdff09afadd32a4a6e0752b2c03bc26b07f8d9aa68cefadaea9a53650bc7e97482434782c766bb1cb8c6bba100ebe08fddb4d1e0d7d61e9a9b44a2ab2d5ff903a7b6eee73e6f47727f9b45daef85aad196a31156ebd49449cefb0be29b6f51ee26f9c835fce11551e4caaa5306abe654b894a9679a9ec457a3bb92d)
(pk 9 38 0x4f906d531914b463b929cf6a4b6e7d9d9eeb906abe442b7be78762e7b86c4b29daa7b5f6922b6dd6cf74f0797745d38bb2f2492576fbf708a499cbb148a2e6588e9c1f0f07eee454b84cb6633da539783e9ed402f50a320cf521858670991675bedb469fea7db388ff27e58eb6bb9ccb0b6a6787826760b7dcce9733dce4c8e9ea15c16c90eb5c77128a476dba2de63517015c9edbb977339eeda0b32c5e7acbc0fb385e7aa086db38741f2e1739c1615c835f02d521d49ffb63c17d6f3069ce8b12a5c047416a613ba74bc5ac1c4b5dbd8ce26acc76fea4ae628cf1769d2f39d72c605c2ef416b51fb9c60d57d141e974bc7f6a53a6dbb47702fbd93d7faee3bfb6dc046641ec0fdc583ebfa2b185a0380d0375817e96aee7579bbce82b529dfb12a5e76a814eb455fda9064fd525ceb07a101f6bd90f98f2db7ced7018b6f4170b3d42b91b2847b5deedd425b128f9d68b31b070793da712d3d5dca7493dafb018445d2ff902267ed82f56e5d3044bd74599d6c1894978a11132281b93b6a904f52285846425d6db5da72a482034790cc65b78dd352afe4ff77c8acd3))
(br 160
(br 165
(br 132
(pk 0 0 0x0)
(br 117
(pk 8 25 0x1d112438b24d2ef8cc8db131a669e49dabfc0951426fb4ffd2946c978b5445e20dbe55338cfcc8d43ae1270beadb8d68932c7218b48c69c7aa0f7c1d6a9e2156652efe786f899ea83bf87ac92a7ff8a1b5abcc8469ea5c4431abd93cd483fb1dd9e8f074f23f90fea14c26beb33fdd29f7268f6848fb4329732148f6d75260ffd087c46c4213bf84b1f9c3b730709cbce64d3b914c036dd255578d7f65beb1e4e33f6f160cf31a6a6212a91c203299f8d453fdb72f5a949217e78d44cb3e48fc4609a9959ff46d8ea79f6acee5065287c7e0f484a7448a68f5edc4cfda699e0863f104d094277019c71fb7cc7678ea2f076510c70d163)
(br 120
(pk 7 16 0x21a49a5ec3a9ec707eb3264262b36912fdcb07491b289194588372f29c78f52c1989566726516629e3070f47f5b1ef4e0244e48933d1a9425344c1988a5b554e51310990760cd7293077ad151ec5cc73388e5e0ebfb5831d14b60e5aca119275269884d5aa2d63)
(br 108
(pk 8 28 0x1a7b927bfa4599524267132881540a28d4497d8e1f3f6d6628e0d253dfd6a7ed291a9180c87d5993dc248d089287e4c4132133d7ec0395bf665d2169d830c90d724f195d5fd31171ec9e9340b89a3c564f49a29acd8efe90ef8e86d63fd16c1c914905f23d8bae75232d9572332a2708aa4f5028ad7f12fcbcfb194f7be3ce3b85ce109bfa5b211557f06486a725efeb5d1609a8b496ba352696c060f432d4268ac04a79ae2e6d08ff63f66fff46d2309e2e526fa13ea297f49e0be4bd9f68b538195ce9c7b978e8ab83863a78eec188cbf505d48a527542b79e8f8d5b4fadfca74bcbff163)
(br 107
(pk 8 27 0x69adccafb00789194fc1714b5b8a90d3538e7fc75c43f177b5fe2db1d941b31fa94ca090d8f820549fea3fb171dcd6f356efe8980d8eefbed598aa3fbfabfbe57fb52a700a4b71fe88cab914b34c0d118d51b11a7f9190b80518253e9cd627d6e2127f517caffe6435710ea0cd19c1c65048d31fe4a10758c04bc31655465fb2d99d09a85c9e235fca5f219c21c2849061d5290db4ccfaadcbb30122f0fd7586a2c1dc71ec7cc60141392ea5baa5e37)
(br 99
(pk 9 28 0x131599eced29bc63a67fb21e9c3e2e95b8ffa714d58437b171f627f27cbbce1753852b609dfc5b69e49a77321711dfe0fb18632de9c050c0ba741a49dde6d70f676becc1cf6b6496d5cd5805173f6e641b458752dc051c2d692d5a200ac614c697f8dccc8fba27bd70c1feceafebc6634c9ac774594ebfc522e55a49ff5202eca32afd31ea51a82b7de369c26425961f5c826f534c673b4ce8d7b0a696df2267dd5a2c67fe8cfe6d734e6e69c51c91d3e688ce5525b8f9c2431182e6ad382ccee64da0b320af66f8f61304b4d73229fa85b4cc904e886a1f657088b6a1f432884ffa83012c4ca5066a921e8f6363fdfc7cfd867ab92a2a704c024e1d3fd9ad56f3510a7522580a04cf7f569c8669eb3074a4fb0141bfeaff720b995c5ccbfa20ead2dda6afed38eecb5c9057b63b070d94e3f8dafe86e8ea91a698e3158465c9a75b11bbcecb7b732f1827a692deff08cb745f209ae4a7ea338f8d34ce42fb2c7716ded05fb15be5c233b2d0511b4e86414aa4508c3ed4daa2f1b2d7279c384c4a6c776bb698aa8b0b9563ef30bc6e1e997eeb33bcef951fe87aaff136adfce21d12c0504dc5599a6848ce6ac619)
(pk 8 23 0xa6f83423e26a5947e1f2b71d26c053d4dfb9002a0e8acf6d35c84d3a8ebd4beeabe63d9aadf0f913ff388745349eb9c1b4f364de051991eda77594e0150c0174983306263ce6c3ef6605e64ba516a47e3704da99b0fb5ca21f1b864f727eac1c46dfa1eb993b436fe9b452c848fe7b27b2f546a96e4826f6377526daba7027a778ca6a51f93c2ddfdb902c0ff4171e5e24d1352f6a76a384439b0ac055fc665a71fd2f63)))))))
(br 158
(pk 9 31 0x4208cb41e4b73d8eda9356dd585ba42d739bf839b23e2c7ac1e5607b13eb213714f4e69dd67db5269875bd92a5edb9c372232e6b7784eb0db0712daadf1fcb936d16bd276fbd86e17e2a3f44a3ec327db509a427526e7c16b53ec3c940c94985f73245eb8571304c5aa70b9fa86ceafe88f6d5531128875dd338d4a991acbcb90f9a6216b885aef7b703684e1299ce8b6dc5a861687634d08831d47f8a83a99219585936424d8741ea929c56f3e2716b93234c84becd2ead04455f3a5e8f4db6c5e3fe8408fb3ed2f135fe26509368ec3b2314b1ecb4427577db70af8e799f5371fb488d4a28dc4e32090d2f1d84277c3db70ae9e69dbe0ff4e84d5a974dae55e59a741996698698f81f72430d31b90d8e0d6a54d7f1ed040daf77e29ae3a55874ec2b14919728b36148d3026a4234c87a1b0eaf5aeb9978434ff9e5)
(br 116
(br 118
(pk 5 14 0x44fd93ccac7064366349528cbc44286170337225)
(br 162
(pk 7 29 0xb67d96c0529d27ed9c051d87a3fbfa73aa6b54a74260a3454948adc0529c940625e029c2a57d63b412c55598776e00bb4c13e385e5a678120516f9d1e22c050057385202032783d95255b9f80178959b73609e017e49555996f1d955ba3c56d46a27ead9e71bfe1b74c3d478f2548fe2a87f2802e9)
(br 182
(pk 8 29 0x92f1b4b33b2fea1bc71abec08b64b31d4c1a2149c72b74c9e25af41a3ce06f0918e85d669a7b27af54d9641ef98e82328b98e6bc4db3ac4a63959052cd3d014863b225e3f938cd8fac13727136eac3c678a67e3ce4f0b83572ca05f21af4e307be4a915edc3dbac4a03285f2751ba376c1e1718ef9de34292ca1b7be84a74687afe9974d45a5e032852f45e0e9e892caadcb421131483e6db721858f9c04368f15b5068fcce5339c769b21be5720f710b88616060f5b3fef7d5b89d3d31cb47631d95abe5c57a4131c2c65ab1b85d2f02ee486015b762639f7b67b7f4b91b4bcdb2d49019be04df332211760edbc5)
(br 181
(pk 6 22 0x1789a9c4d755a476f90599cb638a79a952da6e05349484c6eff90d1562a25f0d50886ce16e8a350b67beb155a5f2e2cbfb01ff6e28b7c8a4768b59835db8b44b33b8bdff509)
(br 222
(pk 8 20 0xfe9b716aad1ee50c8f3bc6e99c6cf1d985f14ea93f6e014556f80905f2e999c9e6dc546e502d4c4f2b1ee2996faba6f182d72025ca7b6e3d355b7058a50c356e5ec028bde8ad083db6fac261358333809944a4f72813158640cf293da886df897c8db15a4d018b73c05837d6135126bc4b936cbdb94d94fea32ed337c5df5914ac6a5ae217f61edf3c5141672b8909bf057c82d7217bd356df99)
(pk 9 26 0x377df2198a0b094d58b5505cd98e5ca8fed4a1323be50f394fc5385cbce199020ad727ef9478990b8974c10d53720178801572151bc64f1da1084546dfe52d8b43d02f6e00a2e5513fcab97da244f2f0a95fa44edc421a2a7884adb8b9f6b52d1ed23f017116a95125629cbce6f8fda54a0b67a2932130f094dba279416d2729523f20b482d4acf3849e5313b8879125e70945d15c0a703ae5e31aa5cbda17c8ac32135122d9b85d2cc065c9694e29ead2fdb07ea72120a332a5278a338cce410692da401789cbf272c482c579ee4e2e5db9b71737cb799bd37c262afd85ee98262697e85e7ab7323327d8699453cbc6a3de5149bf248610d7b36376d339dfd38cce7ac179d7ff2879c28f0129c500ca1e52180995b6031b84d2f14a4a3e24df1713d276e6dbfa4f01d27dfc81e015837f5f5a24a7306ca6a256dc0788d4a974c06a512d16251fa3cd62165339278b6e1683))))))
(br 186
(br 132
(pk 0 0 0x0)
(br 129
(pk 6 21 0x3397f07cbef6299d9e5355485127db28e8056dc07b5bd9ff295fe2f62ea80915727607b18d30df1c3fafe978943b895135634db77f49ef1809aaff14b3f0ad45ed)
(pk 9 31 0xe336e05eab84d7723f09db4f895bb9c92992e4fe1fdda3ea84ed961c3737f1588536dbc50fd3ce2bbe248f5b6a2fb6fd2fd14642cb1d8fe53d66679a7a9054e90dc2c063ee999c4a099b6f6ab12a6ee442d64df983e708797f6522e0c990ca7974cc17999c15cdb8a909ebabe25ccbc42a71f8433544e2a3d55329ac7e2642d4af1b5dd3df1c52f7ce1665566435fcd6f31588c990794e3f29edef4716dfcc84b96a25f5551e41158fc3e0432bcdaadb8eca745b2f538e010990ba205b102c7f2442627ae284b9b02745277c132b1bff5c702dac622e194090b2c991e751db8993ffb76d3010bce7638ac272f1eb20e131585605368af632a78e83895e78ccafe8d09a25f449090eadbe231f80a33d8e42043e9b0b90cc5b7097ced34d83b992d80509dfe5fce2bf93d24e7679fce2a69b518a58ce3bc18ce1e76bc603c73597f5eba64f019ce34d4a1720fd6ca8f7ce5497f2b458fda43ef8e780a31f89ceda68b3854a3f35952043e32b563005953662376d8378a75a110a9cf59049e3ba4b994bded)))
(br 113
(pk 6 22 0x306251f6f63d8f73e015443bb6293ab576c16524a6a1f7326f9a91899d48463a14b28dbd50eff49e7ddfe5a355f7b66994706a61ec69ed9827f0b64bb7357cceb6b857)
(br 193
(pk 9 31 0xab3b8edbe3f38dc8df926765e9a3cb0617a2ce336f9c6b2b3ec468b3871cd43e0303b7238cfd8eaab06f91590cd43edf027b42b8ca5af18022b63e7e9057b62a85bc4d572c18fc06ecd169b26d0db738a6c2565ab369b85f383f8e161290b6e05cdb1cdc371ae5e0d6399537ca65ae4f9e50ae69826f19a9094e9b1686e6adb8b43215cf6dfe798191a93b53ca1a61678eac7b7483b8e5cb967c72b5b6cd7067c96b6e33dab9408ca4d80bed12e12e2adb9a8d314b5f1a204c8d7b145c8d990897c2d3ceda2ca76dce24a79c92f7c616b2c761f119ce3f5fd724f79b5195ed07f7f458d34bce752b6e014ac4da2d7f9aef8e11f20c4e0eef57f1300ccd8a76d088434df2a85aa72fe0d155e6710cc9133a92f476d26b72138a6d128bda3da69956bfc83138d329c952f6de281e2b08cf6d10fc4c97efd0dcee8b0699794e51a9fdd4b993a6467094fdf05b4852cfd4acb0f994d2f895602e3857d5)
(pk 9 37 0x97f2a483a15cfdd3311dd167f7f57f19ef4f6a4b55e307f011dd8320c2f5fdfde53da56ecc86085fc7e5630abe51e51a3ce3f6a820d0c74243af19062968b0699fecc60ec93daf45a34d1ed51d8f8e53f4f52ffc6b2371397eb3966c02823fd098ed5961f528d9be71698c19c26098ebfa3be38cf7a15cf69fcc70e87ce31e09157ced468d1e70618ed5164f3fea81dc7412fe670ae4633a9467234bc4ad76dc7e4f208b406c6367ff38a5e2d0f0ce6327b8ab4d01bd6419cea56d83fc1ef9c3e3f1e5e35481d01afe7f1b3528aadb2083feb06b29c402d5e3218746eaa8acce5d478f6b88f9c02a9651f9ed554f9c743f0e8dcf68ecc7cbff0fd74e3f5b6c867f06834c1380554b3b9517d33a6d4e10f00ed66236abfb520e99d8c1bff65beb27b8857c70f68c76374cfb718aa433d9ed6a1d0680953ff4dbeb36fc78ae792f71f91977c8f3fe7fd21fdbed53845a6a5ecbc257b4561f218d30ae16b915984c698ee62bd51fb493a646d2e2fe9ed5cc5)))))))
(br 187
(pk 0 0 0x0)
(br 88
(pk 0 0 0x0)
(br 118
(pk 0 0 0x0)
(br 177
(pk 0 0 0x0)
(br 161
(pk 0 0 0x0)
(br 98
(pk 0 0 0x0)
(br 102
(pk 0 0 0x0)
(br 158
(pk 0 0 0x0)
(br 184
(pk 0 0 0x0)
(br 176
(pk 0 0 0x0)
(br 94
(pk 0 0 0x0)
(br 124
(br 122
(pk 2 1 0x691d)
(br 123
(pk 6 23 0x12f0fd81d9db4dd36fbdfeead457fc70dfe4fbc195263a08f7fb2e8947efaa35ff07a998f166b4f8469786f8effabe2535975e60f4f8fccae25245dd85d72e5)
(br 129
(pk 3 5 0x55e9c46031de5ec7)
(br 168
(pk 7 24 0xd48c74213512197092d36db063ce8b0b983f6257ce0346a7adf0acfcdf174d80c82799184c6e750df06bfaacab76f1109ba2edf2d34db69a94079e51c702ff69b8910c59bac4213c40663a7f70a59fa4bd4eba6537983e5e6b)
(br 164
(pk 8 26 0x17e9f85da5a8ca67df865cc6134e8aa9fe69c17cf4e80eff4d9a7375dbcd44297ec36cb28fd5551dcaadda1528e9da3bab7555c516acc6ebfda712c5ce2dd1328e914f3c07ee21053a97b97426a77ed760335bccd4d109ed80c6cf762feed3cf43750fba2c4e9f09b13dccf56149eff6af8aa5574e537844a7129af53e17abfe689c180ce9c3f973d6d28b39c4a6e898aa69e6c4b1b94de69eaacd6bb315101878fb0546a6aa8bbea4ff0f128dccfab1197987a8914ea863cf33c1e372f)
(br 162
(pk 8 30 0x46b14b9ef2dc1957db62712974ea9b6a9e68455dd5fe9f375163771219c74eaf9744a754fb060e9e7466c33eebcc8237f7118ea7db6418aaafbc64f384e75e8b886ff3df57ecafcbc63a10f0ddd3b3b2842cedb2d34da95fd78c7939c062aaf55f32aaafa9bbf39067b91aff6a8ce1f9e0237afddb6fab4eafee83d9ed61c7dfec1ddd78d3e97679f8a21b1d1fbc68b13b6cba338cea92e8955511ee8ad056daac744b1f9b5e3fb4bc554faf4e701aff6aabe6507a6436f4e6b6a88e5f7f69)
(br 167
(pk 9 29 0x79b493dd394d3fcba2e7d8bc4ac7037765db754af54619df1ffb83b2e1e83d5567277eb09359d52da56f5ffb019f7f08aab3896bfbea234eaec1e2bc72ed4e36b042bf342214b87a29732034e982f312d3d29d76a24e02ffbf70a32e64a76e9f74406353efe67512ed9cc9bedd0f4edfb12afe034e982f329d76a33e3ed4e7183d8e9f1deff0ea6712d089d3e9b2dbcdb6bb05f069e94e07ea1f7798ee1d0799d2e71ce847444c3afdc012bfca467dd3a83ba7f742638789429db70380cdc11fb94e9712b1d45a76a7544ffdd6abccb6bfb48753e273a9c67ac260f629781e2b2be42add3ec1b6d2f1b8361e5dfb12853959d990fdc25ec79d6938d446d5fd532efe0ea1cf019d513354c74307b9912b039a42b42db3571dcc8320f12c3d5fc4b2dcc421851973243124c98afedf0f5bba7ab)
(pk 8 28 0x1fa7f9324174d9662ab5d966748ac4633994eb7d452d161baee74a74d90760c5c1029e6aad269c4d57ba1ea243a90c4bb5b382fe65314f56e2aaaee8fc2f09b4e892b2ed476c12e0967fb1b85b95bee86f1615cd95ba9c3aa367bb144ed2d819bbfb2eca4c10f45c376b13fca4c169f99196ac6719cafccfb134219c5d2dd8869d0c4559d0ba6f306eaa638e09dfc96e07ee15cbcbd07afec71ba5e4caaaa2236f94c0663b2abe3fcf))))))))
(pk 0 0 0x0)))))))))))))))))
(br 130
(pk 0 0 0x0)
(br 96
(pk 0 0 0x0)
(br 124
(pk 0 0 0x0)
(br 171
(pk 0 0 0x0)
(br 160
(pk 0 0 0x0)
(br 118
(pk 0 0 0x0)
(br 178
(br 168
(pk 0 0 0x0)
(br 175
(pk 0 0 0x0)
(br 76
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 170
(pk 0 0 0x0)
(br 174
(pk 0 0 0x0)
(br 173
(pk 0 0 0x0)
(br 162
(pk 0 0 0x0)
(br 104
(pk 0 0 0x0)
(br 129
(pk 0 0 0x0)
(br 181
(pk 0 0 0x0)
(br 127
(br 169
(pk 7 23 0xf9cd68b07fa7faa69cecf7db282c0b2b2981a1e2521c820f05becd6e29f4945b5eec07a1b3210fcf830ac0dcfdb10cb90e410ea6d16a9a06bea5cc47820b5d2cc92e8b8a0452a08741e976786fcf31657100929980b6f079f38d57f128fe1374d0e57b6a5116875c432e08ffd95b7108132dc4cba70bbf3e0c2bfb1940649768b38813303)
(pk 9 32 0x4d93cba8f0fb2e33c5874e36f1066c3399a7dff38febbd354633fce11d388fa9a8425eb89b20b38599b6d77d601cb82cc3a7916f6e3e77387cf3e79d19588c43c9be99e697fb0212de0654d6dd3666e986c1f8738d5fcf317d8083cac8f19d16ca0f1582cc04c6484f0cdad26134f5f3cdbed25d30cc7903e664f74caf3c97670109b4b99b2f3c794483fd5527bb36535d52c5b4583cba8f35a7a00e66455f6c4cf33b84cf4b8e85873f9d25f6ff8de5ecdb3e5c0b678598eb3d1150f06876c7a2d123c107f88cb4652cd3d30479555d9a341a6b80e54d43e0c8f025ecb86086b1650ca3ed7ce4b14018e633319757d0a3c2eb9859044a4ded80d28bf9da83229291a1a931bf3c254f76c82328799e32b780c820b871363b8fe146cb30406cf6552bdb07492674e26c883d0ebb69ebe4f3b003c7b3dd982c8f8d35a2d665f3aaa4107809740d4f528ac06a63fe7cf9e5302fb544a892286988fbe985804f245738466db603ca7e6db6b8f20d9d6519504564f7a9364793c0f896647d379b7aeca5dedd4aaa806569d7660f278ca9b8f1958a1cf50129b8b5))
(pk 0 0 0x0)))))))))))))
(br 100
(br 68
(pk 0 0 0x0)
(br 110
(pk 0 0 0x0)
(br 175
(pk 0 0 0x0)
(br 181
(pk 0 0 0x0)
(br 202
(pk 0 0 0x0)
(br 129
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 173
(pk 0 0 0x0)
(br 174
(pk 0 0 0x0)
(br 104
(pk 0 0 0x0)
(br 170
(pk 0 0 0x0)
(br 127
(br 169
(pk 8 20 0x849b6f3e9b61a39e9a01a08ca556dce30e21dfc8becdae210243c5078cc6f4520a248ba515be74f844df3620c56921ddb1266ce714b061ad7085cc668a1d7fc9b975d13c3c161591575261c7d1a1a7ab88fd4fa94364315974820f85a1c4a8b22ccdae0f87b103acf766738cd94d4653b19504160190f103e94651dc1a2b44a7b5c8a422545b5c0883678adc52e1540dae01813fe1e76616e63283d3fce6423f4269bd2e873ec85bced77119b1cb)
(pk 8 32 0x1fbb4db999c2c1f24dcc9ed4bba507c347d2b14bec3a6089b8d8902c88c6eb1285621220190835bf8892ded6d72edd41da10ee6e28bb0b0f43a9e895b700e294694efb6b88a2fed109ab8b10424976ae79e45398598c5801b5279044452608ee25711da4e7b5c42c43675458749b37c57b1f4e207dccea928fcf6f1498c1aa533a6c36252657f0e999261e068e7762912afe3307877140de30e14915bc1a636d90406bf93cd44ad70cf8a9408d7db531bdea1b7364260abe0c8d99ac03801deb8b44b5451f43c7b1194b83d88039ff621a07ce30b069d91e0b3510cda342a36bb064bbcd8916d7037325c6b9e4681928e68a0f530459e1605b13315f65835ae62d476f565))
(pk 0 0 0x0)))))))))))))
(br 132
(br 129
(pk 0 0 0x0)
(br 127
(br 112
(br 169
(pk 8 26 0x7d6f682afe8720a2e2c44c4841d4f03f3d0e718440ca67feec1da57133e5c548adc406160eb072d1b16a5199741e8a62ffa5c412b304635724d55d1516cf305bc4b36537928658d0b08c38f83e8a36450211212650e208f41b020e858aaf50c5164592fdb6d8c37b6c459ef9ca97d4552980d940f7308cb82ced01439c66dddcf487290e217c17857f422b0105e5879304ba28c991d1498d7f87f5c1d2ec7d57921cf6c4a46959d9858658d6232bd50e9202d7306fb31e201b046531abb5)
(pk 9 38 0x22cb13dbc1aacca974d571587da4a1daec5830190abeca7fc2c8f1ea2c65631aecb9e0695809f69ed438d3a2b0bbd0421e97297cc1731e7414e3017da49523c8ade374e294c022b74ccd4a28c35a299a144bfe6307f8a5f67aca93281ef9ebb6c067f5a8c6e30b0ce5c656275068cb57034756a1e09445cd2cda58352452fb55d7a5622cba16823c39e297da241ad2cd4c53c6ac102c66040fa5298f8c52e718f267b5212a506a3c82350f298e865429749a3d4a4f31188785eabaf48267c52eccc23a5914a41f1d29a6401318f8d88fabb5cbd0b208cc9ea51586ca6f50366ca63160d3066fab82cc65afa249e02a51594efe3589e161de233ce60336e2c4cd2974972b298a71e06f157c9e7ab53c6330e866ca5f68e6e32988b5365995a84ff9d89f3e9645f2b25ce74a6d988e68788e339be78a57c9ef50b9b))
(br 166
(pk 9 28 0x32bd9c10117635a72db5c2f717b5d80a155c67b7c987b9bdb23526e20f60d1633382db252951a7052ec4422dd7f8f6ed235574baede693d49ae633e3d8051a37edabe8b32a4cea9f0f7a7420f43c4f498958e58f6ce2593277136f61e8f684c10b73b45bdb5fed480896ab8864c5b60c667041edb2510cf85b8d12c76fda9b382c4d3fe08ef2dc1a82dadf3a75a71c77e35027545210bdbc1e9f31d516f99026905b6bf2d994168d1999fc4c5ccb52179da705ed760f4f9333d439ae75b54b633069cedb060a2e7b4b26c34eced155aa5b650070079706b78617ced2f7e219316c8f55c650d60c974336afb538a2e1c0b1d8d41af693621d988acd54adb49bfe49cb878c5367ce16abb3c1e9e709784ca36645b798232eba1ce0a5c459df98df5707988f910cebd21b54554fbf0497d3b4d67bfa4f4d83cd4c42db5451dc820b5e94b2be67068959e4f351dc1f3af637cf45be649943e0e4b8570e933aaaed760e254f404a4458727ade0f4474fb7)
(br 167
(pk 4 9 0x14b8f59b7b11fa7769327050e6236edfe1)
(br 120
(pk 4 8 0x328c6fc359ebb8a3e6a4f814f4f5)
(br 162
(pk 5 22 0x33a4c2df628c4a5355c1ea569cc43ac1c991d83f7f243d14a2a7abd01)
(pk 9 40 0x76256b96cd6db1a694cabb78eb28821fe2960b01a2efc0b334786604557f4bb4f52b3d3e8b54d7663b35b5c555fe7687a8a296da1cab8caaba2eec769998b848fe92d722310b4bdf8414385f9a4c119b45895e3491fc67f63cccc336f8f0cd7e040133fe97e87718bf7b55c3d3b52ea5498ec3c6205879bf8adae9f6d974852f7efe80ce305b0d4910282c527194d168765529da82028a8f1d1f02229017f4f6318d08bb41e5338d263e3d8ea942d7f27ce89219925973d265fa3c9054a2b01278ec2d9c008ed7e71c555d4ae64c47c1e1d7d8fe3d92a4d9e0d278d9157a4523434751e5f99a4ccfa717e6dd5c84096b9522b298e86d76a5457f4e0a751e8b017a8063b35c75916df3620ec423246f31ab8ffada49291a43a91b623241c4a9d79a4cdfd82acd8b71beff14b2b072ae2d989bcf36178d9bec5622932ea7d267a768ca04cf876a126debfbb104cafea747715a2db655c4a75b12aff6704ea55e3d3e8a93211d6456f29b6cf5458586337ae7683e04cf5541a70409012980c1d3352a3d2fa77b6d045a820a7d82abb5eed2efb0136dfa64626b6d8661642026deba1cd51e3b43))))))
(br 123
(br 76
(pk 5 19 0x17835e05ee63d5abd3a5395e84a58a5b7fc7e7ed14beef95eed0feec3f7a94d9ee263)
(br 166
(br 159
(pk 7 21 0x2214e38793131bfed3edc852d34e623ca2d1a857b14bea9affa98c73f41510f65b250d784a9ac1edb5678f225a7a8293d12d2c832998e42ffbeb1f69c45860d65be98e25da631cd5860d7d023eb2cc58e9d415e36199fdcc7384a936ca952f98e3f61b7d7b53422ce212ab2cf660b4e7d152a30a28aa7fef719ef5810e15354d5998728885825a63a958c5)
(pk 9 24 0x7b458fe45db9759e2db1214a4763716d26635655ea8c488767d609162bf8e56618796c7689109ac05f5d795ec4e3db384855b80d8efe8c60bcae947efb624db3ae1cecc0804cd9efac2bc33b354abe281e0131ed2f90c531eacb645cf0af0c343114baf2981b868b2a404eb1da97ff44530fe9f08ffdb6a33ac22258b175881fb72d91af663818aa700bf3a43265fd0fbc621beaf19096a81a4f0bb3d080e38b47b0645b893e949ff1d9321f017f5e1539fd63c58796d8b4044a416a906e253bfed40d3e9453e1e7ab10812ad8a2dedb73ffa710aac6e447d429694f5e7d4e2affa65e3154c745ce952adcb618e76709fc3d420a62408847e01ff998b62914990c6283d23a757c663d90ebc7b29052876e41035ac16e5a168167df1c20b487e711feab56edbdf34e0576cf57c86412993f2c291134a371e4ce629eb4e937b07fa8a74a70b628fe5bf7))
(pk 8 20 0xc70997d715547f3aa5155e11b99c618de8afe7d6faade14694a49be8129800793296384de89ff5fcf6845649b7d570a8a10ffcfb739f9ff871ac6640486f06bc01af0ad073c7c3ea18dfdd171df41e75904a59d39c3e45b58e7371ed0807ffbecf10d264167bdcfe5b5d94dc72c339e7008d90dff39d05be9464c67f7fea5289f80c8a87f4ffffc330c7ef36fd3180c36e9dd8faa657ed32bcacf5b2c7c1ee35f)))
(br 175
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 111
(pk 0 0 0x0)
(br 103
(pk 0 0 0x0)
(br 174
(pk 0 0 0x0)
(br 104
(pk 0 0 0x0)
(br 181
(pk 0 0 0x0)
(br 125
(br 163
(pk 8 42 0x8dfaacd6d39750a420d5fca69d018ad2616cff26973d6afb06759ac555559485aafb2ec8bc22536a7a36ebb55595e10b24879ed7f4d8ac991ff46a95d37d9e64594bfa17660f6dc52111715df94d565d2fc9d0a3e3c87f18df9eda716c79258c3130e4d9524f6fc15f8ca9341c0b6307f9869b3ded32fd2fd09559744e4c8530a0cb7e3a7915be94a2b3eaadda4787ccea507a181e8561a6c6c10b1a3a0f5ddf98cceafb0d2697f734e69d3d2ec4e62ab359ec0f53cd9118d4c8631f718b2d261631139fc0f8502dbc0f8f73)
(br 191
(pk 7 35 0x1f7632d7e7b1687d9901a5cd617bdda733a7476d1909a13bd652f8ac173607aa5cce124f065b0f63f586034b75fb062b05b6e45a73398c765fcb874d3c513abcda1b0bd09a78f0e6cb5f10648fe34e845c8662ab)
(pk 9 34 0x1354ef604d65b0ca67a86ecc9f5ffbb0bc8d25158bb658f05a4aac0772c3e4275812c19e6db85c4a3b05c4a46ed95ff0bd5eab6f0a77b5d1766f3b595ae049acd45217bdca65d27afcfa2503df75fb4ec334e761f1766b7adc54ea532235aec94bbc182cc197685c26f9b55b98033d99d9583299747d85264d3a11eca60342a7b6e2992abd57261cd9473c30dbdd5e3d4119307af60f53684764f5fb9874b63efd8fa2650cb70f24c7c7b6d29a4aaebe9b212d8b5253d36bccd6ca7a86cd5eee2aaf60c162170937ff34d0fb5d166d46259d6f3766af4b9cd25836f0bd2605a4a6ebe4dbe95f7515974a67e9269badc1492e4a0b13dda69e2becfaff9eb36e9afe1b0e98d866a930acce0b3561afe5d456a8ec73893694e8574df6637fc363e5fc796db70baad24de4e00f9cc7675df91a162328ade39ea9c275213d50a17abc1ed4bd97efa936516b6e32c97d89d881718b5dcd836a8a5b68574cf56569df642d7dff13dd42f68d56925fa14f51285eab3abd9755ba4dee5fbe8aca6273f87b218512936c4162b3555b6e92c190ae6af2d9bc3e9343)))
(pk 0 0 0x0))))))))))))
(pk 0 0 0x0)))))))))))))))),
(br 130
(br 162
(pk 7 38 0x1447cca32d781eb9d03a58a32d8899c990fe3e32ddd1f8e34c437601739ac8a1c61f8a8f2101c712cf838e7d1f15aad3cb8075c6517e69528f064534ba93458463e96e25b4e3b888fe250f42f6ae68fc26afa1dae6e578029f57bc39a96e798f466d7c995de0ccd7099b558aaddae17b884c4e651fcd8d23aafaacea93314383d5e1529a1466956d82c2ef7379857eb9)
(br 133
(pk 7 28 0xe8740d16613da46293d72234152e6d39c3fdf3adb6ab0751ed22727a5d7e75b7c0b1c04e063f8a3aab20d7e738ac3f9b51009193dbecabd09b8a3a41af576171fb5cdaaf5f8ad56b9b26380a103e234bacbe727afd72df30aad8ed31fee5c85a75decd)
(br 137
(pk 9 36 0x5108fffdf95e671f299c55b90c9920c52287c3c5fc5714929aef052fd83af97e6717a0ca347f817c7cb630e598fbb060b5783525c4adc74bf23b21f8baaf510997ec5afff29dcc38a37ed63dcb765c4c4f75dd72412da3dc574e24a0f35b4e389f5c83b5e8ac78707572aff17849fd2dd35b06d52dd58b93f38d1e5cf115b3c3f718a22230594daed24e47ea4877507e0262d4583871390f56d76a4d6d56e85ed25b9379a5cb9953d85de7e88c7b3c55f38c387f16712369cc73415289ef64848f2a567932af0588cbbbb8c3265946f12ec744fab0830ee24ed49ad2e7b691707f72adc080ae94793c7e425ae613dee41e10c5ea21d07bb30680d5e34c15e231bf4b96cf6003aac6cdf3b0764e12d80c1a25f77982a0b0e809ac1e9757afd2601bbc5ef81fa783fbbe20f21e4d9e0b3882c4715c61c4527b058e8fc86e3dd075ba1f5dc47ff2ee1d45afe8a1f4c83f93025971b90093f28f1271ba030fbe595b6a52e6ee96f)
(pk 9 47 0x8711f0f5e4fb9c239715223e24b818ae28966c4e4f2bd942e9098f9a3d832bc849cce738ca9e048dd0538d2f8e1bc587b23bb8ca7e228f28b6787ad556e9352abe4f53638fdc47f00dc484193ac69a1ca95dc21ab6aab74980cc10fe8a9e6e108d83e78d2f8e58847ce2a913eee0e9fe39ce9b18e638e84c1a4f5280d77238b22f06ca27d769739d7b36031a6bbbc2935293c4ec71fc781022af2092ef6612ff8faf43a432d914de7c6987ad5129eb15b06afb1c7ee3a4758ffabe370f9edab1dcd4bac3be39a9d5469d49bd4639f483b1604a5c1d0f812f32257e9c6995f0e651ec9cc628ca84653fb20f95ea6431188904c135a2d5f33a7da4cfe2bb8bc33d5a5d7719788584788c6e82cfb84ab360d16708d3159d601a5c9922a82e3abe5cba893aa0a25a2df38748a8ace359024c50e75b1d831f13eebadcdfa1f0dbc615199c3b5f27c3637bb83a4b9057191abc82b598ec55b812372731d2eaf0b13fd4f4c52798e10919335e130faee7d50705b28ca7e17d1cd1c7349b03ae089ee2caa141f705b615fa39a151985dee6f30afdbeb9))))
(br 118
(br 132
(pk 0 0 0x0)
(br 137
(br 174
(pk 7 32 0xfc469d38452d7a425d3737bb54126a1f3ab0c838281cce78b78addbcf585dae7e1f3b54409ad2ed48a20d5fabd9ebd73d211b3d5e6a1bbb9ede61fe38fee95e9b47e674eb52e25dc0dfc56f7f4a39a98b2e67563afed49b4a901879bf529094eaf5e67b298fdc56c621511ec4150f)
(br 127
(pk 6 21 0x11a9f49368fe41b754ae27b4f9ed3c4724445b3b58e58b65184fe2833687c1bf90ccbc338cf5852f3a92fd717494624e24eb9889aee67)
(br 131
(pk 4 6 0x4bd3c6dcb450ee29223)
(br 91
(pk 8 26 0x353f459b55bc37ddcceb6de54aae608bc6fd34a2bfafb2ca2ed3480e6a75b983f74c58a26d17a0d141a036237ac9a8aa8b5f93cbb90f14231fb4b983f6fd5495146ab755dae17799c945baed2fc69bf01a2b160e8d60de6ab82a171fad90e312e80ed73b5b4afa29cd86b2cf97048cfd23f0e6ee0aba860ebf5957c47a583799b586c4150de8bbb9fdfc738904f392db55bd569f4bc4a1757b6c8aa4f110f7e267b)
(br 212
(pk 7 29 0xde0f4b9a88c165379839bb809f86d5e7b72ac9ff8f09b752f27a49f92f20ad6c9893f1aaa9ed7af087de6490a85e2e816a4d69722e97c817a7ddefcbbe0c13eee7e9d0d94d4a0b5783d64c6244f75)
(br 121
(pk 4 11 0x12f44ed12b3d833da24ea6ac371)
(br 85
(pk 0 0 0x0)
(br 100
(pk 6 22 0xd2d501a94a9455b4fabe609d6f0b5c060d5799ea2c1d5ec30687a944adb0172dfa24f6531fb8ab7)
(br 83
(pk 7 28 0x8a20a92bb1782fbfd8430a485d9e7e620f7cb89cb548a65932c1c3d0d834123fa74fc3ee6f96aa34bfd755b78deadefe5fcbf8a1eb1daa23262d7338946ff956e920413c12ab617321eab77ca48fe1f4501c18adefced5b03faedbcfeef0e3f46ff0a7ca26719e72de6a2de1b54cb37b08e6465ffbafe8a289c9ad83ddc6fc1e921c5b7375)
(pk 9 24 0xf49e454f9a894048953c390d55bc2024cf5b8cbe2e70fe7584b2b602e2a2cdac77c96c7cbf9643e72f77c964e71665c51cc738a2325b6f22ccc80388b119dd3d519656e7db69396936b7092b6009b3ff391ddf227bad5e5fe2e7cda1ccfc7946afedec25e1bf116733f559d48f3f8a5b5d1a42492e2aa835e1bf56f770e577022fd8e2367a35835e9b5bc08c7d9628d8304cf9a42da4aaf482deecf368cf46be1e5d4cb6951bf34e0dcc30a899d8e3f4a6763a5ba25ae174f47f06b3ced74da6b54dacb17e7823cb79d749a9648c3cf716cc26d60c7efec41cf8b0aac51afef74587cbf03cb98258436f929afeaf19945bdc2dcbf92abb21bdcc0917770e7656c67b0a7af70d87df2ab2fd6d77aa8d46f51bb86a4c26ab60c94e3ba2e7d8e9d11379a6aae72e62fdcd457f349cde9ef8316c72da5105ba3a4863bb7e88b5d7fb3cde3fa2c2e7c9c9526ae6a5676237af50e1ad8ddd3eea2f))))))))))
(br 131
(br 173
(pk 7 37 0x85447f0b8f966f45184dfd4923c191b13c8ffd3fd9e8d06e7c3fd73dcfd3a885325ea1965ef4a27af52ea54685d3e6d0dba67bac9fa4cbd75a0b35a93053090befac2e3b8ac83ff5543601d9e5a67acea4602620f43a4c4e3763b0cc68ae265)
(br 160
(pk 9 33 0x32c6c5c04156a5c5ff19e6293ae0b6531906714912c466387c6d7f5298e3f697c90d244b20c3ef1e793d4c1b65c15261ed24eabfc371729de6d525bd105b99f706e7c7b130ed51f74ff3ac4e956ab59065332c6b19c8c16d2f71b27e5b85b93e27146325819c7e9e23d749393ab02b99064e17120d76631382d2a536501f0db3ab3493921a0a5fa25b4d20ca239219093d8a3bf8362606f1fe4611906ed09665713d85ba98472dc299caef2c1b6332fe408c78a924f158ed06a5bfb9942f12d6ccb197ee2e1bc512d846ba89c94e5b4bdccb52955db064bfcc2e0dcfbdc058d9adeeb6c9964b7ff8967d7c61ae727e17a7c56363b5af0513f527c810e5ac672cadb18c67f1656c1e0c974f6a2d74fafe6b63be4172f3544c0b8bca20a7bdfd050193d14e325f3384d13a4c02a63f9ecb28f1795b552bec46c7e07d02825fb24faccb20be20da1cc514ce1f2fd5547f431ef2eec8480bad1394d051fd26e56bb083ff32a25348f317105b4b7d4192b6ca284d0613852ce50bad89de69329c6c25facc534adb2425f531ff9641b5c27e31847f5672dee5a3)
(pk 8 43 0x21b9274944b5cce05c541a7546a4c065498d4ac30bc822b35b3c8a53972eca93c35ee657dc950b065f795adc35b5def2aeb22928fcb6a26179b942e1f0ce33d147875f7131fcb633f4f0c6b0b21be45187fca41854ffbdf483c072848de37d6f910a78ee7c85e3f985f58eece9fef0b0697304d60d12977dcea9f52b5d9e2f4f63d87a9e9dad6611df5d814a71fcba532d8f3b22e0bf3213c367fbb35dd4109f8bfb84ad767bccc173278fe4eb60ca71dcb2f7171fce67765e6b858c1dae373e1aeec3d15416adcea4f6fd449ec861f1fc448fde112c7f21241bdd9e1f12a117d52557a9f1314c1ff76b9acddbb4fd1b901872eca1390f52f2d9ed3fd12c1a347712bcc7f2ea94eacf696dad71)))
(br 167
(pk 0 0 0x0)
(br 111
(pk 0 0 0x0)
(br 107
(pk 0 0 0x0)
(br 103
(pk 0 0 0x0)
(br 95
(pk 0 0 0x0)
(br 91
(pk 0 0 0x0)
(br 162
(pk 0 0 0x0)
(br 170
(pk 0 0 0x0)
(br 133
(br 127
(pk 7 25 0x224f6794e6d09834777ed4ff30512178ca4655b939d917fd2b94fcb178418c55a5ec6b9fe3d8d7721a5caef9e0321bff045063d166ee130b10ae5817e4652e50c5d71ef2f09b4cf83591b2d2f7328fe3b8e5fb53fcc144ea9a59e4a8d1ad15d6358956c735cd28d572af8eeadd3edb304eb52b54b689129ed2eea4532803a1022e5ad8557)
(pk 9 30 0x597fc1e078bb6d65a484f399748764bf9273a3124e485bea3a93464a68ce73a68e3c731b346eb0a68e7c6e9761748a2e74a59cf14626e4d19cd5e7e12b510b28d401b0a335d1fcd649b3fcc185eecc149dd0da04833ba9786c2e3b84c7292f628aea4abe60b4bf6a247ed40393d1b65a312b3cded5027f4195bced06a89c9d4df68d0a9435b790b45a59e3599a94a71fca26b19509cb461ce5ae415b2eeae866d57ce7e0e509668c48ee5f9285dbf979ba68e16497fff0268c7f56e1312bccb68b37b4b545cd1cf98629572222c8a4d6fd30a242f493699c42a14835107fd968d12c7351fc461e3486c82c1cce89b2ca16356f235ff35be5a55e328591678462b94309bd131e1b0485e720cc2c2e01df28aea309947fa51a87c94089d4e63c03a25e68b0bd7a6719894da7e02c8aff5d02c4d729fd7))
(pk 0 0 0x0)))))))))))))
(br 133
(br 160
(br 137
(pk 0 0 0x0)
(br 127
(pk 8 35 0x7c9db15ee655eb4b3c16220ac89094f479d7f57dfb53fceb3dabb6aa7ce16a60a941a4f4b955763c102fbeb39dc5566565f55ea7c8338c9ef9c23f23505e7984cf195a99c8c1a03e2a8583fdc55f59ce0d2d8d52bdc1f8affcd800ed75c2d3689d2cdaa9f308077660d85b49052ec7b23fb9909aa506aee5e13c4883457b82d8ed207e49ef15a416dfa75b522cff7fc41de8139b6094e978108a568495570bb0f8584d4f88d83798f3a0a6a9e84ece684bb65916a247f4955c269b1580a9514c21478ef72aecf45ff9afb64dcbdc92ecd1a332f29cb6924b80e894b3309139d6a5209adaf64b38ef7165f51189e5e454e346a959a1613cf47f451c84ceadb5d)
(br 131
(br 164
(pk 8 19 0x7bab22ebe3a859eb2cd2889b33e212d10939a92117294123ffee2f3ea1b068fef9ce345eb81d6107d4cbb1b2ce9a04912b3aa06c2c86ff9c6f9ca75f02c1bb2ce598b17616f7f19b9169e0dc4d0cdc6c521f42a53a94e5db08ba0bb52361bcb37b1ef0621279ee8833236bff5c57eed961b10de86faece1ff7b3757c1518a5854ac0ad4d59667cbb1486cffa43cbfe1787de6af83633de82ca7643b9e0d9121627fba941d0c977599a7fa4241b2a9fdb2cf02fea41b5)
(pk 9 27 0x323e3fb06f378cf59ad4c82031589d4a7bd105b8abeb7fc06eda397fd964547c1fc71869426bbf71586e167ac0bafbeb078e9a439f7bf8d23f9ed70a5fab1ec3d7a030bc60c7f7edabd21fda5ecc2d4fba5ed35e6bfcd3aa01b527fa0ad6f1b2cdc1a9bd104cc293ee7bbb0dc75bd85b461adec16134038fd68ca756e2909a4917768d0b96956a2bb3684e9416d145b1c06bfc7f0bdff0bb464e1abdb49e6178df061ef4b08fe8bd70dc72a51ec5e1356e8d148d283ae8b1686ed63593ab309a090ac0903e25c547e85e69bb79817c17bccf7ee2703c0fdfa18a8582f1348b34a99eda8c3157aa31ad522702416cf03dd6f31b44bf70fe17b9c6a44e5b462e6e86c8371f1aa1e309b94e1bcbc97cff0e45e60cc1d25dd7cbd30b06d2fa94e290c86f7f81b89b76d61c9875c42137b8b57f8bd9f902f1b8f58ac4d69ad760cd32f16d7fd662be083d4ad77d42c1fcb07943ef65f39ed2e8d82ee8e929de61b05f9ed1b028871ce707e4925a8d61611ff1649c18d4d69fe0373216ed1a5e96e6d2d82f18a9086d76f7643dad9b4fe759f))
(br 126
(pk 7 22 0x16ced8520bdc2f0abf67a5c165a0bfd4172716cda37890cd7429ab6b97f2590a8b0798239edaff79b5c378d7d66b55a7d9f24456d0f5bf4bb5b9790a06c81ebf12b5d5e1ec9f5d60c2fb2bf57b5ccc6e12b9b78b2527b5286d7aa675)
(br 122
(pk 7 32 0xfaf13b5df39522a9ff70a9482170e12657835ee17ca91554a83299ceaa8359cf70c88bd324a507ef95f7ec7053754bb955f529ce0dafcf158ce166b8e93655b68ad25e666896586c9b0eb7c671456736d2bf93d838ad7ed41d06f28dab699583bee02221e85d83b49cd7aff94d94350eb293dbed509cad2455110f583bcce6535e9ac66cf5d)
(br 117
(pk 8 28 0x136cf02b279b691194d0ad5ee6b078336031594c848893c46414292f13c7f6dbdd2f6f114951329c85bf570965ae5a6996a67d6ce01efd7bcd8cb33ae575eb22489273713dee12e8ffc976a08cd49ce7cf144d7fa1b5e858a33684223fbdc5dcc194377ed7b5fb3db77a2217a147f2730423a23db5829174229b855f7ff4806270b9ac6edfa4105b4bdd2ff9b206cde1f60e179d47f29b48dd9446ffa490bdd0a6b250fab2959d6752109c5dffc726c749b146cc9378bb1d1b60e19ec918fd3ac50de3d9097e0b91cd8d905a6293c5c87c9e235550a8969a5ea5cf0bd7a657bbfeb20b33)
(pk 9 30 0x44518787c1bd70b3143c66d34258d99c4f93feebf8a76aff0f596c194c9e0d5293e6613bb9b04e48857f896a5469d505196670f6f87d053338c8a905b6c2039ced6db2233e83338e51a2512c4e1306a5cdc3debb2882fba5d9eafdc9671d0a0ce28c1e2a96c6d44a75db3dabfef701e031b872e64a60379897d453d128ff25ab4ac548837f555c393784d975cda37514bd762d4babe0e436ca42fbddf2faae9acdf0131ac3fe481a671b513929b57bcd8b6bb78c84875a5b7cd71bcb0fa8dbfb3613e9d53541c9effa975db515b7c3a1ba526eaf64148ac06aa9524357c3a2d113912b4d1541e9baf08e39a45dbe41b64dffd3b55ecf0d459a545f785a45327faf73296872ea6d0e46da6b99127369af720bea65658731f2fd19d0da6b2c8483e557d6cb7ce3678758e37615c80f0db9b5c73ffbdc13226122748d5a43783abec79f19c9f5d8db2dee2266379cc4456f7155be9b4f91858e66b81f4bac96c897b5d8de15af5fa4d70f67a7c4411d266ab96472cb0e7961a1cd79066735ee42d031099bea8be133aabea511b566c14ace1bd2734bdbe61b20d96b5557129d572ca1dbd)))))))
(br 166
(br 137
(pk 0 0 0x0)
(br 127
(pk 6 25 0x26f5c52d205f0693dfb53fcd69201cd4420d9793644c144d96d964454a116b469d5b6f75d176e46a4a0b6c814e8c202658a5cffd57)
(br 122
(pk 6 20 0x359b94a6ed7025564f16174fd791216c1afc6dcfd22b1ff058adae9b6f60ce71f8354acf696cb29878af9b331bc3ccd91072df3acdade22ca0cebd7e6569f7)
(br 117
(pk 9 28 0xe4455e8fef7729f0dc5e3db04b312750729f4f674566a1ca7eec46bd196cb062e19d12f58ea2172232a885d657fc720b1bd911bfc32afcf92f72cd4cf642f381cdce72c577d7403a7c4a75516f358ba16436bb149e373a77aff83e16ca5ee9a253a897ae9d47e6b4ada595c9d73c8a5a02d94a60d744a3415ba37cf89617216f8320a3a2525b4485f271a957faa6b394e1c2ce9e176fde884be4badd60e0cbeadf5e858463e2e85a5396368b581c51149cb4d60e2587a5dbdb7e4db207ecede53529ae743dceaed555fe53afc06a535acbeb1412ceb446e1f351f85284770b54e519f1ad44dfbadfb927cce3d9c9b43e73a74678a032777c6c19d12e4d4b5ee35e5a299e480194672bd2896919b17a360186501bd9eb4488a34d617b3ef4196f8bb44bd4270bfe2db3a4515c86d960bb2115bd56f75d6d82d3a4eb5650ac9425420d6bb65eb094b48b247e8343ddeb4642254e9b8567add4d312359bdee0b2106a74cdff85)
(pk 9 36 0x599b4bd44de9e9ec535a6b7eabd242cdabfd0a0ca9e8515a94ab912d8aaa25d7b85926bdff5eb3c662f42c0b1fff99b0353c86d1a942cca51b6d1617bb3fe3e3f87f220a303c1c5d17b762edaa79461f60f0a1ff2c6b92738db8f649314e41bd90d6ed255763beaa5428580f5eb3da33042c6ecb0fb0288a48cd169eaae7212eb84fb2abaf596ca591e9b514b469a22c74bb7df2cb39d161767a2af43c66ea2f41efacda0246ef33841e9f655ecf159d40f9712a9485e567174dee563a2bdda6894ea369754a4cb94cc16223f87a651461f4db7c6c2ae55d952e16c75787ce5961b6799c671bd3dca1f6f994cd59a2ce8bba21ee7236dda35a6b5de6cf3dcda24e36a54b64ca5b63aae37610bba345351fd367e14644b2ccaa52dd90db1d5716e95c83dcd84238dadc93796d1b525db24d86772363faac376b9774833517b9a80d0b2dae30cdb3dd4f71adad2858352ca4b7d6d9f36168a3f9da1e68cfc02b6b4f24d25dad965cd93636928d1b975a91b6ad4a163f1fda514e4b244303dda4968daab16a2a5ecf3e09d1f07974cc7ec7695e85b7ccab26a6723)))))
(br 100
(br 178
(pk 8 35 0x1815b536251fb48de6b42b99a225f12d3a6b1d6ff2915436371f65b1c42d28bee2aa5d58a4592cf3545c06220ba6dabba14ef81075a6d9e2a2c2edf270226cd18a1727b2c444ecf1f816ffc81d035d578309028f13c54b83c8aa2f345f33a1496f80d4b3e08e920a94cadf55a14429b6ab2c3affbdc2e22df0181330de275f8aaffa4888d67d1b366b42ad99752eaf55ac80d8e562bf5e1605eb8720bc3e842129a2921711cd09f35328ae2a5d1e037b810782cd6756da4be429873651e8be828acd60f8adfaf9424d9163885759ecd6bb4ca8041d113315ad9a6d9ef966debbda3)
(pk 9 30 0x74c2fb1ca66f19924bac6e605674e83a6f1991b9649d2c8dafdd604b6638593c9fd24fe6dd84af98dd7f15472fa8fc3d018dcb719cbbaa058740ab3e0de3810a50b259b7600a7daebf1c87a031b1bcb70c89f8a33e689dae25b54849a8e402bf7d49e8f1c909c749c1c12baa834fb1c164253a1d29b84ab329c4b5fbddaafe1add86d7e276b8cd3d83b681981339ad8e8b07b95a49e5d0cc2d9b7696efa82964f4b7bb20d3b72f7f95b377b463ab25c9486d7f8ac4ed712832dd4ff0199cea6f369d6bf0df773e02c702f72d7655b368ddf7a03714093da4037a376b8745500c93def8c731ec9ad3acf7c8cb14664dca9f2190e853c1c1a4f67b48d8d496ef66e5911aa7c498b31d1131ffa4501df36a5baf4d2d1a55de9ea29d4c9a57a09eca6c084e44d657999372acd4517404858a73a6daecd31e543d816d35578d82b8a5799ef84bf91b5a49b950ba891e390d9d6df15c5257e4038eff8979b7c859173cd37a732bdb90f604e77fdbe4f05998175ecdd5334958acf5907abccedf5e99a118a669ecf81bc7596fabcd5a4c7cd0e59d443beeef3dddf6cc13816b974299f27cbb2a3ad166c91f))
(br 94
(br 184
(pk 9 40 0x110a48726d35be68847d15d75024665e6dd1551adf21233ac00eda369f0ac5d2f1b8373a33e0eb90731e5a0a688fc360d6d8e4ca4324086ec20f8a3283f8c26f3e0d32896924f1d16e927c1b81b239bd01d676a86e2bfe519d23f070b406e76f866232b495c93c0263c2315595be1d6abd3ae14b60535e666501678ca6ef7078fd3616592f4368955c5a6b425e9b93cc20f05e38233922039419c2bf91563e94bafd1affa3d94565b16a2484ea250676f654b9c6e9a48aa533586cb62d0ecdb7c2ecf5b35795e669d00c469b52b1d2f490b8dc5adf248ea8984b60f8a08e2fc9ccb1ee432cbc3bba4e08872842c66af0bd4a9d2ea144ab94f8dcb91b45d71b5ee339193b8e0d4493c1633fc93f36bd26c0c5d22db67aae5ce92e4b60d67a2a953a231cb6f5e5475983aac9e1d12cf9ef4e3605298ef72236a9eec292bf84621616d166f4341b35eb8880be0cda2908eadaadd52a2faaa6a73fb89c4ffeab30a6f4bd0c88b5d3e9344f72cde95e366d1ca4ad867ff8a71c9223212feaf53e225a25cdcd6dd47a95555666163a486d2a079aef)
(br 190
(pk 9 43 0xf72ecc1c53ee469d5b313fea20fa4037e579dfd391122cb33499883eeaae08eee894e5da54d622ef60fa968c2dca304651fc8327f446d1c5982dc66bfd34d1dfcf7418bb28c746735e71148dbe0832f9696ebbd2baa5fb54a247bf49f6de90529adf255de26d089b8ad49b954b71aafd31f34e4c1c5bb46bfb7dbbf82055bb2a325fa51af5bebf8d89f2d9140d45aad25fa4dad997636c72d69a66a789ec7bf55dab7c52ccdd180f9b4ab75a3f93464d96b4b34cf99346671e844b5f723d2a1d8a33254a3146629abf0e948a5b7c1b33e8cd1dfc671ebbe485199c5355993dc243d217cbf5bf5babf74d7f7c9f2b6abb7d8466b5278b715be610e6757f4b76e9fcd20e948529b28a490b8e49df0b90aba678a04294f399f097a954285d56aba89384fdda6c328b37b8a5c247f7d52bba077497eb02b6c1a33158a484ea9d479bd56851386e246f4ab1d57610775c1b27eec3a61169ae6837e652af0a24bddd1fc3d16b7eb3755df7233b491ed4b6cd4eb7ebbc3a99)
(br 96
(pk 7 21 0x3b44b6cd32b542cb9db43a8b6a8ac2a36a03639ee4bc84de0536d50193452978ad36d57bb4874c314650b136da6699b0730cf8935b4a6b7c9f151b3826e8b3c7ee719b5c4aaddb553517c1603696fb1fe400b3585f6d732df51dfa9511)
(pk 9 33 0x5b51469ae6cc2d2855f9962af5ae2766b7e80d8e1cf62a9464cae07690ea24d605f4146a8a05f2779abc6d031a8d5cef963af5e6039f22ebdfc4185bbc9d95113bce1314bfb2b3da4033571cef2be29144ecada9228a562f322b6a70939ccc77a2b6df883f91077a22b686d40a8bebd415cc8a4a58a33a66ba7052be2f82d4abf229996c85f4b320da407e3bbc07f220b15944502c700a75952aef15852954196da96cef458ace8cad59a36519c8d206c757b849cef926e2b3d7e334aaf4eb05bbcb49d05bbf7c097d3a398a6fb2b66cf3502f80d5e368e437c1d912aec52f30e45c84c25dcd57d36025ff698a16a2bafbb7c306731409168cd9ea54bb7c0652b374cf914adaa69bd03537cd818ad522c2b7e3c368cd2f14b265a62abc6ccdc706d9b0bd2e05be370ead98f2d53502f80d458eaf2727f5c4f4bad98589d0ea6c2eb66697cea506c073a172645ad45df30205f44b5d9465463aff04b6543ac2d6d9da3))))
(br 178
(br 159
(pk 8 30 0x22e58b42931cdd8f764eab49117fce11b52f41936e70e4da83ce9daa555a5e92221fdd2759c5358ea5594bdfb5b56cd244688459dbb5b349e64272d2ef2c9d1b28e91b42ef7675f579d122cc9c36acbeb44a4b29e51a50fad99664888e863cea6c990fa814445acb8b2dc9d25ed50fad980db7070a44e22d51734817d3777a5d84e5d948e88ad980c7a51354e1346ec3ebd5b3559dabfa4888a31e5b3d02139a97abac79534a2ef82d16d7)
(pk 9 39 0x595d3080416338cec39aeff7184959b8a66d796cf490ad25bbf25484b41b1fad1b34cc669680a1536330b50be4df095fcbfbb4224e136ce718adf26a85695fb1cea057f0789c671b89da41e5b14cd0b0f4b744374da544ed1b3465bb46b1b9c8cc4437bfc9b6f2dbbc619513c50dd369513b35a3031662e386ef36901b35ded1fc9a31f96cf8d207f3508fec9d4cdaf0b6fe4f4e945aabe8f116af6daae8a7a1f1c8a55f829bd0a06fffabf5fa4cc040336d526dcebf26fe54ad75b3678ac52d17b8cedd56670952fad965882d93c97fffbe722acf2fe613f45f5283e6d5f5fe33999a75c74599b57df5532edee16d106b6c1ed2611bb7887541d0fb5614028533959ab7e308cc4e67105102aff4b7bb13b074f43eacc08a36615973a20a6f2f8a69338dc6c7fd6ccb66375e0f57d3602a55fbe59e16074059c5db2d2257c99b16295f82c36b662b6789d4ad703014d2f70ea5cca7ad56058a077c06e66eefbd93ab49ce3a4f149ac36df5b3429a9698f20204abebf2a583daea5678adaaaf0594f1da377b681bf48fdb6bd36a5014f53a224165b3d659a4dfcbbda3bd))
(pk 9 34 0x1938ebfced5b31fa9f29cda12c22cd52abcd65bae4399236df55c79ccb291088be93155e6a978cb8a6a44cb0b1b2ff4241bf180b3967abce742a74059af74f1a4087216da31c09bca77232d5c4576ef92f9577e0e1100629cae4334f4fb35de552291428dabc6e9abc6c4beacccdb945f19b3aaff77090a77d570e5b455ce4f38728499a3aa960753d9a9577a5bad9888aa25f36c598161b7f49e54b4598a69b52dca712d2ab630be3b4886672374ab35de1dbf83392cd0b9bcc2f80a55de27db35c8a5a2a5e96ece1396cc08ca44ed6e8325b5ca7ddecd4ecf4559c9576f0bcba75496e8dd9ae652f4abbf5427acf9a030b88a287222dd9f08ef8677e1cc29952a5cd5ddec21991ee6754376112805d416d7187348a619d06efe66adbbc613ae54a701d61769167b942452d5ee9b2c568f3b53a02950a5e927ccc676f113499b3e92af19ccc757e2142a56282e6acd4aa14296f115fae89f050d59c0c27ee4a5aae6584ef96e00a56e5ca6f5f8cd05018d92defe2e7356eec0099c5529ce8f356bb1c920b854a956370b9743603cd3955d0cf69fdf2bd))))))
(br 127
(br 138
(br 166
(pk 8 29 0xfa2cf8291fb3fcf1b5704166add159d41e42ef0c9bac439e7dd6358903e719333f8605c501606efb25fa7d1586c1cf665b54fb7521ee7d7ebd82b791e37deb282ededb6c0abd5977cb9265a3ae6c9303c94ba62c3d49764dbda4c15778fb79babd651ef5c6f188534b5afeeb2bd42ce6961f0f48515aee644e3bb7496213da6f882de29f920523d9f6fd12d248408b3962915c33ca564168915a5b8bf29931ee28f7de4560e9345e7498f619251277e6a575df3e469acba6f3a4c2f9b07b7f9364b0a75cf9d7a1f5febb1eefd6cbd2dcf47bcdee840a366a4aa5db0be7fd7a719d51a28ac1ef190c36f912f9c8576f6d26d4e449373e754997f7a15c044e422529d4a52eb94dba6700f131498510a7d3d1398b5d166dfae6455491699583b74a787)
(pk 9 29 0xb536029d27896538e5ba6536a5e108b44b44ac8f85726651fd3f92802537a97bbcdb9b456e8e5bc1dc8524a71fd74f424e5e6b7e8ab29b5d8e4cac74158399c196abb14b19906feaf4550aefc6b65bc7709b676f4532acafc8b8e03528667217e190b2437aea94cec32cb56977b341513a285b968d767acdfaf4e36e908ded4774533ce8b28ade864ef17b0f76fbb32b7e93ca74da2a7a97b8b106b590b37d4d472c345f6e97eb38e258877a2cb0dbeb37169497b4bfe45282d9e6765acb0d3776394e9942ba2b8af46c9b2241f5eb1779ef367bb38cf26d75919e28d5bb5938c7eee9cccbdf2de4df10ce2916a2fbb0625af52f6ba13bc704c3455d02d96ce2ed7c671f6f4d9366a337c90a959ad7691befdde14afe28ef3e357332f00ec82bbf2fd672ef46f3ac85ee9b69596dbf047fdd167bc156bbe53a8bec36e9099d37c5ec5d4fb75a586e227459cb308ade0a9fc571c6fda5f2bb79a24c4ce2d59218526c420abe5bd2f7b812308c6f1f2187))
(br 137
(br 114
(pk 7 22 0x4f9ccf69edbb96b6d53b4733b8e6445b6b112e6ddbb1b47d572e4abb9b10871e22c1905761f3f89f315b233897ae67200e5cb1f3189cde1db61846b927da9314782d8623265d32d8e49f9d0f5ce4924e6c39799639a7cbf62b63f8dfbac34be4c497387)
(pk 9 36 0xf997a3f2c52252d88c0b7c65e3c84d73649e4361eb82a6bed85a3e2749bdaee76a3413c7c666ec26c50e1bb3ebbb89756c266d0f5ae7b53a3912be4450ee63da4c382a3dd3d8a5ba6d4a247724ce9278a4c87d7697318fcaff3b57a7b472291cc89f2b204a4e9cda3f90e276925067b9735b34b1eee07b3d647f4b87a133db5da409128a47c9f8f118bc990124bcb693d70bdb6131267d88c4898e4e069697a4ff92341796d1ad48b4daf09da63a75d3897ae69917438d26c9b47f469894e29119322f169c30f7e1767d0427acfbbcbafc67696cf1dc933dadf11e45b4102d4e11b23d9765df4adbeafe8671cb4ada4dd34eacee872a7234a35fe6fd2204645772e71896d7498987236e621eecbb9f6ab1cc769bb9745ab23e5e8d4cedac768c8fed5119277797b0cd22b2a41607eef0cf617553658e09b490c47c4d4448a800ecf763985ab34797b64bb132197b8e716a212548f88e5c7183f1ed2f18f25a27dffc8264b9e40884d83cf4f72e9e1f79893bb695b0db0ee4f94bdc5ed1a5cc8d0190997ba78d29ad491a038dd8d0673c03b246f848d41c09cff20889ed3e01c1916e939706a5dda5e2d309296f))
(br 114
(pk 0 0 0x0)
(br 160
(pk 7 31 0x3296e687f9792f0afc24cd7bc965199cdf2d20f2a4f3b4b5fd76410f45db1c166b3a89cb697e6c557c0f9439a6a4182c0c5554e6bd20b3cb7649e03e85ae1796c162dcd9f04cd7b3726b8577580ae6a9cf699baa22e2abb6d2e6f)
(br 110
(pk 6 26 0x36bd9833fcbaf707895867398df24f0182d8e651fc2f13a4daabd0a73e01c9ed52085e035ebdcc6f9025b05499)
(br 84
(pk 8 34 0x1a46616c707aca283345398de9e1e9ac7d7fbf13c4a8aa71beae0a89c6fd73687f9344f41c5d1ea1d647da965713750e461b04d8ced668e46a9c72c9b1f3aa7c7f09915364a6959932feaede450a81593762edbdc4c59b3d24c4aab9a65cab92d3d11997aac72982615316bb5126de6284456593c8241ccb7e0aa4a34a47847050746b0733b4b9b74ed20d7f74c844b6a88f4e2ba140a96be5727b)
(br 74
(pk 8 41 0x3e6d1c0f360071480a6d0976fcbfa512cc7fc389c4dbf52cdcc9dacd2ec256fdd008bcea5d894e4270962a9d5b9760229f302e4c25a1e489b128a44e9349bb2129dacbb24b3ca7148e58e8965db04e17bcd0e6b379da890275499b5b62aa5b8f445133aa4d244ec719960de6446fab936c47c570bf653a94e871397fb60b697b809a8f9fc15e7a08b077fc168f011991ddbdf82f312c2dd3d3589c1fdd60e2b4b3526e260e6c57299150b24c5a7168a3041a48ae0ae4a3f9db142f4980960ede59e2d29d3514f1d9e6310b3cd4c5c4c12e8a3bf2291359c76c4c52f723228545dee8fe5da4cda63574f4150d83e04728505763136df65a732e1c4d8ae845ae37a7ba1845c76af6014990e18dbf2b9)
(br 122
(pk 0 0 0x0)
(br 88
(pk 7 23 0x1ee8408d78512b4e622590c4a479ebf1dd8edd8abd45982d26ded22715c8bc4076e0515e2afc6f04b7ebdda4eb1f31910848b503f0ee2e64d445a71958b7e84c861ea164a7a65a293d645293459bfa8f058cd4e21c300889d526bd054d6cf05975ec22cfb9)
(br 131
(pk 6 25 0xf930c5a6739eed5ba4a11fa6088bc24fcd9d6455a7158d3a1c72a6298eca0f9b7dc368fb2d7623012eb4f83cc6b94ff2eab767f98058fae6bac9d61632de8f615)
(br 98
(pk 5 18 0x26dd29c0b6c156eaae938b312b0714e4b6fd1ca1c8a85ae623e9e88507)
(br 119
(pk 8 25 0x2198d576a3bac82da4abb385204bf018a11420f4162a9dadfa4c9ab4eb827838556d2ecaf3ee9773a85730dba6bf8dd9302c4f67898bb7ede37c5210bade44ed19fba228a937990eb80376d42f3afced79a29744edb0f58c06516fc4ad2893579b6cdad7454fab739c0af57e7180749acba8d6d9085b3ca435eb8531614252ef6cd6178cd269d450131d5c7c05afc4a3bdd9cd8360e16e0100a785ec1e2ccbf451e9da678ee84951b7eb5da92307cd2261b2bced489477319a88d88378d6ae45ccc6852184ca77980b767a165bdcc057e6a530f59614ebafe62839960f6ae026f212bce0c9069d79b0712c83ba6bf98c87a7)
(pk 8 33 0x8a3ed2e255c7a5dba8450915076db076f107021117883b690c9e93428730070092a3d8e3ecf49b6c15bc625f3c652b41c239d0af391a0dff2771c0fe78586646e283f5749b8b78cb6f4f0ab3dbb0945edfa7262d769ccf0b746827ce41665579c7c14ff3acea8d8ff2e98e2a4cd5c4190b74f6ecc42f6b87a4f1303307acb1c1600e09a14ed1b35d97e4a3e0487f36b9762a14f4870d218894894084a26d2c7069a8ee5305a2cd9ee2adc8be66b47982dd27b6dbf5125d49aaed3988969e8e7ae224e5f88a024948202533159bf14a4d166261cefc3dbb5ea94669d0cc8590d8e4f07b8b4ba66787ce32a5af57f3ac9963bfa0f2182d9c4ea7)))))))))))))
(br 114
(pk 3 5 0xbf632cd779c673)
(br 80
(pk 7 35 0x5ff7804b46afb7da916f7b4efaaaede973e7bc86ab71535895bd7e9ea95c5155ed18a5570f7496cf67057a382cbb6616cdc1bfb74b668a0b7be5b4e97065be2d43a959e677c875c5864337115c16fa1c86abb88b53a677c8752e8b6199957651bf6cf95258c8862b9de77b7aaee57303f767b72e68557263)
(br 121
(br 160
(pk 7 30 0x6390541a0c4ce16389c84ab36af180c75290ff4e69ffa7b92c3f6334e16cb6504dad7aef57a2b886a63de1369079ed0a6531df87ede77913bc7952a3da76787515c5fd14bfe7b42a4b077b98c1ebf32cb9a7e56f857)
(br 166
(pk 7 30 0xfeb0fbc3e7045b7053eaba4dae2347a947d839d4263fbfa6765afc570c3ef68f48082d5701a942bb9c1f8b2ae66051ef67099dacb6fb15fb8aa974b887affbdc550af2e11d3897f7bd8dc70614ca2d632e5)
(br 178
(pk 9 38 0x56e7b8aac1b56edc25a822cdd9fee6b0bd32da97b5d246ddd22948e099c8312dbac1b546ebfced369385a1da57d616f4c0a47c82ba644b5f5d660dc3ab33ef8e3ffeed56d305466eecd4afac4ddecb69cef5b3bdce3f8ef7077c0fbf3bc0d6957b3c9f9351706d98a39a66b699aed1b474b61396987ae418cd20d967adb6374ce7836e6b9920cb6922d1fd2fbb07b6c6ed70d0132cc67335b5b6e64834bd565b16af46e9675b85db5a23f8744ae108bf76d28dd9065bacc338ea5a296aa5e25cd428dcfd198a2d5cd131a9f723488b9aacca25d99890755406c1b5416637fd4b9a25138413679e4550a0f1bb6d56d23c85f1cded3a4ce757b7d942edbfbd7f0e383c4bfc64126ef35d3c30155b6c4a0f1b83f734224e752ef5225016d8dd95ae0dd3f9aab6b8bd0e33714557b1939cdadf49b4e5b5f9bc57)
(br 138
(pk 2 1 0x2aebf)
(br 100
(pk 7 27 0x668aecad3834669d3da2b4b883ce37d525f2bf6f82bf29c12ffbc3a18efa7d83874cb6cc148ae425ae539ef24c5155e7b38dbebf49beb378cd15f94e09a7bca23a57b54d4536cc7c5b3e50ae72e68c7bd0cb667058c383de9766b94665d97f9f6ccef433be1c7ff345705abdc4e56330d6cc74b66e5df68ef431ef382cd3299a2b99bca491d68cc64b)
(pk 9 36 0x1b58ecaf721232fd4e35e8cd1413e18eb8a7d5721bd8abb142994e0bdc66fab07b66a22d9bddf96cc9677c92d9f298c2b80afca7f35a5d9e8afeb548319ab374cc66a1d05b0d2f16b4bdd44704ccaf4c9968892e09e51e3830a61cf9d5b6270b88a280b2d2e3faae8b0352ecb4fa5ec74298c67ca0b0e8b5a5ee7bbb054ba62a97eb4d479d5aadd658ff778605d942f6b8dc571696ca2522d8570a4b5d4b11956e372182e48c3a2f61fdb45b18e0ccb5bb39925d105997ee1b74f0f8ca252d96292eeb32182fdcbb2d8b452517b658573682c861a7fc3b5a8570e82c882b8bff416fbb8c8f0cf44196a5fa7586f3ef08a31fd8c54c527cc61735b8214f2e69ca55cfedebf30cbb51d27b20bdce0f7819eec695f9d49518966e4aef7b41404bb6f6d0b98888cf3e63214740ddedaad75f82d568288deafd18da90525f78c7f4bd4fb5f2db6b3148ed979fd28c67dfa2ee5e296bdfe18d88644bd9d064beaf6cc7c0372d1643ef087cad202dd354bd7f0fd24e0f7ad99ecfe77a0c5bbe3bc77b823b734bf559a48b57ecb1f378e0c39ba519de8677ff49fafb8ddbea77efa5cc6e5f9))))))
(br 103
(pk 3 4 0x38f2857632cd)
(br 200
(pk 3 3 0xae7b5cacd)
(br 96
(pk 1 0 0xe5)
(br 163
(pk 7 51 0xafaba2428902f81242483559c23f0febc1fb3142f05f54a3ee2b98fc4de2d69d0e4f09b82b92dbe524f672a2db31cb6cf46bbb5e14e5430ea4cf688836db3e502629b119952f696320b13aaecd)
(br 94
(pk 1 0 0x319)
(br 91
(pk 7 49 0x711f784d8727bf685e3e09d4fd1a60b3c45974b4ead53047c146ad4b12c7f47b79c4a9344a7fb6da8c00c545bc6737ed2da35abde526b6a5a34bc44f698dbd56d70babd2e62027de9cd1ebf0bfbcbb39010e7de5b5d1df765d8f8f2633da22cf6a00f7c535b6d0ac5f382bfdf76932a4f6a2d7e8ac45c4bfbf06af6f1fb8b4e530f50fa58390857bbaca941e9b329c109b3557)
(br 178
(pk 7 46 0x749fdef90d80907bdaafe82c863c9cc36537cb4e062ab7cd3e78bb339f29e8d69d9fdedf35869df8eecd0b0ed1ddd2f11314b857fbcea3ca4d889556cb7cb4e3f7135875a314a1f498d8642deaf5283deeb2a2b667057ec642ba6ccacd)
(pk 9 48 0xa2522b94efab7d86d2c364f7f48488b76df638aad2d7e1b6193c4b9d05c357affabe8908a522b9746d3912d120945729d2de2c17752aa560fd43b6639fcb88a8929ceb12bdd162b9fd260ba7ab2934fb58872d0ee20871c15e89482bdeb0c360fe2bb1a1cd756d3b82b97c96c5abb82cc4f6b469227f8e321eb5c0536135b366831c0fdd8e61f2e505c633fcabefa9f8379eecf9bb17ae9f80d8e4243ad75596d3c8b7cdfb7c1d7767e5b1b35dc62981472534166d30ebcf76734f2ed0475cf55f5f9faad1416fab7d0707e8fe2bf457841a530f84d45b5cb7bd0b0ed1a5e227b4c615eee0f555642e6202d8bc6d29a2e8ba2f23dedb3e4b62e05fdf1a5ee9cd6850baaff78107acddc3ac3319ed3bf46c47eaab894d6cc2ba1f4b075790994e0bdd36abb95bcef66f980bce65ccb8e5966a8a252db12986d5535b4ed7148750e34e73875fce76782dbe975f8ad14f5b4622172998f15790b7b077b83d64c692b6615d8ca947e9b72aaecd43))))))))))))))),
(br 138
(br 124
(pk 7 36 0x73eba25d34e9759ef346b6d0a3a6f0ac3a5d033ad571baacea620155d67883ae34a0ec7a7c37ee85d9cc19bd9eb344e3726bef8379ca9c383c7e389ca4deedd0e8fc6e753ea7cde66233ddc11bade67731ae0596dd19ae57eaba39ae3981af)
(br 127
(br 165
(pk 9 35 0x66807d76e8a30eb4653d0642f1cc8f0ec145219b586c3378c1f17350ee927fadcf8a6460d9ce7588d751a3987c3bb63acb41f30c46bf4ff398eef6f18ac7b896912ccdd74985e6e82ecf766f62952a3dae339f30df6dd759b6c3530b4ba3a8d0336d3e847339c9f1f623adbb831f69f29d830b7498962e9e85e3d0443641c729367b4895d9b5c5c566b7d35c433fe61da44d2037d65385eff82c5a8f117d35e253e2939b06f3020072641678e5c0efa609aceb6d8a5f25b79974f6b753eda279a875b37ed969fe049ae5a3e57ca330e7a1b02e45ccd48b48c7b4f8651a07f3574cb279c6d2759091f1fa9eabe234fba6f185e1b1739a3526f099bafb65da7d099a8ff30d7b62d1b3732179058360e5d625d949f6db1196ccd4f9adb4c9960ceb398b974766f6db05f57f04849f5d889ce36617b0760cbac77439bd8f40ee291f2223026fd168ac990120e1ea0a1b658e9b4afbdace119ba0bb9b6e7c892d19eba4f4f6176b81b38d6db1e8dd03198a4f687cbada168e9bbe63683a6d897d016f06b93058b4094ed52d9ed4b8899c52dd2eb06627b7982301b8abb3026fe627ac169f36ebf1)
(br 185
(pk 7 21 0x19beb60cde700eb320d7fc2b85b5c72dd11a2df5abe0d4680c56ffb79ab4897174bb6e8ae5b1483fae1639415bc3373895a415d09865a01f173066c3379d16df3e0258190712a7f6d745a829ce2b7fda45cce4fb1)
(pk 9 31 0x8d1676c5cb3f20fb3874030e3db730ae73b5148e4f6b6e00dbde673a354a5a0beb8e7a40aee6040fb9918b29f73146f92a5af8627fe5ba9e1acb93d96af8e7643aa500e19ce532e8de2b8a5a5b76d004b23b8ae1d8bb98f6c5a91c8dfae619694e01220be927be92e25b5c8654ab725fcc23294f9b444cfc435fe76c36acbef1064527b476592201059bce2326120480760d64826db78ae6a56db7353ba6b88e7c855960c1fe15dac23ff1ac2baf4f5bfeafb4b1b352875c4fa0d78c773da3911019702bedab714b78f05e327b0d4ada6066d6a4d6854ba4c4e397cef908f18d057035676db75d0e7ae016a1dd200dcc6f0b7fd2e851cdf5bad2d72d0b2e6549829311942aecfaf0b526b12c7d82b5c4fb602ff8347bd22f7e0ac1581dd8ae537323d80b6b81c38ebdd856f6e64fd00b315f5dff0ebe77c9e415f4bc608f1c30ee3d057b22d2cc864ba9f426fd3d88c7636b5155652e42c1c3d619322d3ea7a8f041df43a3b5ea2cefda4accda297cba9617ab75d8f5e6976a96cce9f3df102f2cc7ec305bc7d42388570bcba0c98bda2c1a8f7664555b907519d60af653fc037159313ea7f9d72e37cfbc23692847a5e67333)))
(pk 8 36 0x2c9f4289f4a785798a79795c4525b0dbfe15dba0b6b0d7ca4516db55ac9abdc1ebf38242a39ed16988e4042ee672eb90ba41df2b8a3d162b49ac82e1d9a0d7ca47732ef4a1d9bcc82173e545b6d57010bafc5aab0d9ab4b347a1121be57fdf59050eb222db3507b4afc8e622d1c9c14580b9bdc2e7e06be56a8e4cdeee68b6d85c0564d5ba1b69382cd3715e4778dba6615c366a62170105bdd576f)))
(br 135
(br 122
(pk 6 18 0xccf3af42bfe6d728086a4287ddcbb9d5ba69d13116a7a27af19d686a3651ad0116a14fc07d6b98ffddce6e54256a7d5f7d690fde764029c1)
(br 117
(br 101
(pk 6 22 0x2e8cf9d6fb33b7c3e6d14eca5d5e6611bb83199beac9f93ef6368055dd5572a29edcc0163422d42649d3802f84c49f6b)
(br 133
(pk 7 22 0x2e8050daecfa2d09b832fe44c2b52c4667c1b1680e131acba01b5d52ffd99d311dd06d3a4ea99f5243affaff6e89613f38a5e8e5cc336f1ae241a052e6f34bbb361aeeffd5429436fafe9d15d90e47d6a163d8d5b588520d449acc2bfbec26631a8f)
(pk 9 39 0x56f5feadca516bd335b3392eaacea6360d14c4c292db23fec4434b78898f3d0e26f31da95a7354babc1c88bbbd221dcc13d3a4a88ed8cab29b57fc3337f0eb78866adac1c8b11469890974ced0bd4a5d3a84f0618cea62c1b79767292da6768d995985f608bfba5b64f977840a64d7b4e621b469754afb4b8cfcd55bbb94435b30b0c65db557d5519b7b556cc452e617d82dca8a4613af9593780a00ae68b1bc4ca5a73155985255b88ad998cd5773f0366f155ff74d65768922a993c36e7b060b872ffe609b9ad980a5176aeeab4930889ab967c6a014e6f355a7c36b66617da5dca0b1fa28f8396f7b22a3c46b4d7bfa134f3875322ed974361f94c89820a48cfb9412d753e56ecf292aa4386e7c9f751cd8493eba43a767a4ea99f3a577632b72187ceb3da7d445e3790f3eadc4b5dc3ec339381d0e6339aef5e39944e409a730eda1074f2e08736a9c6e7ca61f3acea9d8a69df6a24512da71b16807097252eaa9edfd37f99999e05c38031b8a02be8de5c88c16af43802fc95b4e22b666a63dd)))
(br 162
(br 130
(pk 7 22 0x21cb29fdd11264b6750944b7ed3baf3216a4dd9f29ac9773910f7e44dd3f34a64eb56593b13867ab39dba09a8769c4e6283ae21dbe2d1a2bca2827530960cc499019d634cf5b7a7c4e01ced06b3d1f76a5)
(br 118
(br 75
(pk 5 28 0x1cc7757b321f30b3c26a2872e989aefceb1195979b0617be757b488d5f47a147ee5)
(pk 9 30 0x22479c8727511dd217662dc389e4e278f46f8b2162d7a7c8fe56913dca1657b08571d8d416e51f0c7cc6e86da74ec34574c3b730c4b7a7496ea1ebcd3a92985704bba73220d8571f679ba228f429ce7eac76dd9e77f8d7163774e723b1e0969b4b6fd20e2a8adf383c3d5fc6b1b5596f3c5d93dc815dac4129b3f74722267c388da774f48a965ce969d890f8618ced7825d3c2b781b9f3e837e66eb7d172df820a3db4df59c25a6a9a4fbf87075ab3b51e5592d7857338374e578bdaf6f0afa46f7590e4ee9fcc709eb47a2fbeb118e1e9b995e1666110eda42bae4ce7569cd272de3997639dd45984fa6125d60cea852109f844605e7e9f768fa76f9a89d6110b069ad909c9d73515daacea8b61abd9eecc1a03592187c2f3537d5c3b1bd4afb5174eac8b23c69e3d56bf6f152e15cc750ff019ce60efe76bb3211cc9d46bca51f34f552bfe70944f69d7e6714da8cc87dbc1ba469ebccc3b1c9cd4a3603dbc773e2ac36d2429e2b339d5f6131cbe749a11d3a8bcc1a6b6457b5e5044b77f57057353a8b7a75fc3e230b7a77d84d052657f117f4461f3569ab0d95f167f77))
(pk 9 40 0x22d5757d7a1f39ce155ac833c786fd3aac06f93b470b39065a69ed2c553d62ecd4eb3eb789da71280d5351a8700f6cc5d99084cab53afd79843ee6138da9555052de5b57906133cca4d65992786ff55b4e15c721480e0ded89e4e20fa6deab8449e3b0db6c3e4a11f6488570dba6d38e6cca34ba6103d8b99daa242aa84696fc08a1df3bcdb65db24793aaafb3090df87556675288d44d67c03d7f2722fda41cc25e12ea1df60d79f28b209e3c06a6435e9f60e2b52aac36aa87c6bcbae15e3b1b69efc26733b4cc13dfa08579c61887bfa7180ce74154476929ebf88faff187c46d706874536ade11558d8df3e2bbbaf055552904fda36ea295e15f56a535bcdb641c79dfee94ba62a87cc4296ec930b9be70835e66579586c3d0709294b6dbaa3e12fc9d1ad195f141bc2bee84d469d6e6420d12ae544b6337d984391b68eec18ddd7f4f572fb12d79a7ab19904569f0feb9f614afcf0227d69c4a7331495f9a83576dec1d551f8bf19c454c8f29b98e33f6f1cfa61b0297d2eb99ad7a25b076abecc4444fa70ae9e16c4ef9cfa15d3c363952a8cf86b0ae9ea51f3b51b7767a2e935cab330b)))
(br 132
(pk 6 30 0xde39b6cd52c9aa79abff761b5fc7b3b74c3ade768e715b4c1ea23994bed1b7e75be72fc43ba5645973ec29441b86d2d767aae0b)
(br 112
(br 197
(pk 8 31 0x10ca71191f8edbde6c1982a69f4e87d969752acaaef96782cd2364117f4f914bb6dca41de6f0c50a45dc9c69bbc3dd989ce9f1661eae13aae8243a64276d52836bb8f728c557af08b962860aa6917c4d6f5782d2e9fe677e0ff5cbfabc6a14290a6fcd7af058fc76f959ad2ee9f01975d98e4ea8d07ba6534eaaefb20a95e6254ff2167a280a28dfb82bc8bf0dddced1ac52e80d8384f572ffec358a2985229182d9e2febccc334172af3a7)
(br 182
(pk 7 31 0x5919a761dca8d678f2a555cbfbb0d9534cdb662ffa7ced72afe73a3dd3875551a3f529d9969905b0d0a01d69046db7aee028233a69ee12617d86da8cc6be36da743e855961906bdf227dca4122115cd69e602c50752c02c380ccdbf487b36d578d052d6bc4e332fe3c4b7721f076793249226bc288ca722bb5f60b20e9d79)
(br 171
(pk 7 28 0xbb2d84b0e234f90e0287a392fda9c239912a52ec3002dfe78e65b413ab5dbc5ddfa7cccafd382c09efd3eaccc2fb01b4e237f402b0c171e7097f7a0f218cda32a60949f7ed39a98ab74f9529705bb3172de698de22a2aa8341f7a033abfacf46bec6ceb07d69efabe7065d32eee7bf61b79da252fdb4bfa21e8e4d48254a5d9ed3bec07b6bc9c159)
(pk 9 31 0xdf841e6d88a0ae9aecb57821303ca53cd4e73694e5b61b981a61f7ed72ee1b53af306065fd13c33e11aa9728213e78cc02b7a94235a08ddc7253aed5bca72fd8ad798adb33e258adb31234d577361908055c8e555d1a450ad727396295aabb95e63f1189db4ad72aaf7e7297f5719e9c39eba28f8e6d3fc8581957b4e9f079dbd3e030d8ec55309525fa7cd41afe984a9554363ee6235fdb6f90bfaf35594f8cc36dea5bb8c32ab964f9a6b292d75fdbccbd3813bff332f6df20d20e54dca3416768bbc780a118b0ebc9c12ae052bb311bad55c5d870993f24b66172e0ce555d2e8a25b6d1a291cc875c29ad2256a1dcadbf31d6134f8890e0146d9611752d9a809b7f0e22a29f34cbf2bcd54c02f9846fe0d3273ac838a5af24d7d48e7b6de00ae0af26a4b622396fd20ef9148af6f337d869c6af3a79d))))
(br 107
(pk 9 44 0x1f938856b11799a94edfa6ddfe393380dacf66d1f9d434e2c367ba49a82f0b78836eb2c76c33395eed1fb9ce0b98af6ba57ce549772b1777b1130bec4fa70d3132ee39b9f5da32ee738711622dd6f2fdabe72a4567b30d4e4169c7e134faad6cf4c79566a46378069f27bcc35bf129847ed6f2237b6909523f34c2134f4e37b762dcda33cd3f0e43fce5ded873b9cf46ff91a734c4c6f2b6bce822de3f39d1a76aaaa56b8e8af49ab4fb746fbbde4697ca96fdba9d46d105b139ee3c7e1356ed39537e231ae7c36bc95f0edb7cef96e8ac3b9e3cc937e7b1fa135fe229f60dcc56bb138597ebbb7ced528b5450e34c053ed560050588c2b1b5567c764130bedba2756e8b6b6d9ec359edcd7aa21d15805850799a77f3a9e9ec3b5ed71cf4e350dddc3b4d31338223148f23485bbaed14f67043b7ed1b759e0b97069f62296e9fe538944337cf645cc9d9f02ee422b9618ebc2f91cdbc23ae554fb8b773775475f306e3c6b79ad)
(br 203
(pk 6 17 0xfbad331a75af36d333b6ceaab199bc34eaee60e6b4ac8519e9cdf1f9a95a66a569ce77768c0bf969)
(br 102
(pk 9 38 0x17e1290f79769edcabb6d817de75cbcc5aae5dcbc9ac19de61cf6976f88efcbcebb0c69330a6acb06bd0d832232a486449a999182f65ffedbb882a19ce5d8922686d7aaf0f09cd9ddacbc6426ee7d70574c1b65bea3c9cee9b0cecd374869b50a77efcbbd58522beeeb2679667d66bd3303aace72bd3cea13119c18b22c066a2939d527d627412ee2a6dfa78aab2a63373177579388c26fdaaacb9768bd735ca6412b8f18676bce78278babb785335aadcd3ef9ca959118e6663f5290f793b5a74bb95576bcea347332c7305e03a7ce649d0f72384ac5baf0974e5599a941789dfa34ea1bdcc66d646a262d831c88d7972b5cbaabee8d4e60ed79bb7ec352bed3a131a6a25dad2b41dd6b7c770781481d6adaae891c9edcc6b5e56ee95b7e2d0999da743b4ae42feae0f679755b8fd1e6ae6b92a429d5c4ba73770df388d562b695923ebcd697198d635219fad339a6161853e56898fd9e233db94755620f5ce6a2db4bc5)
(pk 8 25 0x5228055688ca7af9138fc27ae55834d0daf5a01557730029995ad990a6bd6a2b51cd5a014677e596bc3847b5b955773288744acf6aa3ca6e980ad7458d9596ce616014735327869e7905e112a3ccc45c28eeee6a898375a6eb78a9a47fce0b798a942028edaa34cd4ed39aac53e5875e420d84ad6f7cbe75594d7e0056f60e1cd5190bf58fcadbb95b9edb55eccf801514d40173c4a75985ae0b6a94c2534e7f49aba338217e7234dcc25333aaf22967b521d279daf085e235dcdfa7)))))))))
(br 136
(br 123
(br 169
(pk 8 31 0x1cf6c4b05da8e526420b899246ff0a4c84c4fd0c54faf81d76378efcc5b9f30911f107e74e322a4685c2f3b576f34e818db735d96c0935d55a51227ce313411046b22ad33e7169db01a4c85a71698896e73cd2edb60c666aaf826e7561f41904d35ea8a7396f27cdfb662e2933b57638a7a5390556db6a953e69f178708dd30144955a34363b8a40284cf643adb790e2e9fedb4bc593e6d986f6719218a8960142635ce8e5e68b0bdbcf9ef04d35fb4d431521d59575504d5692395e0be73e85e015a715862a62b7da0316a0820eb73e014061316d4d27ca72da2c028e526d38b51bc0e24cf9c5ecc516596f35aec02b4e2d46b0944d781186ca7af438a6cf8056d0825b45987ae7105ed3fdb6adc85fb53e015a52e1ffb)
(pk 8 22 0xcc02cf8962bf3e0f354589a34334e89e820141e9282fda35a9db4c52430d7260b3e6d309ece66bd5bed2183c1be619c48662d805250ef3dfb4862907834d7ec0f63668c7f58c30f4486cd4c1a828963e094be17e9ab18d560be4827d4b12c56253a95fe23f4ab3925d27cc7b621be9f6c30c535f9f555f46914ed59f13249ba2c132968cdb5fefa0a5f56cc37b1d634737d63b11be70d81a9e5a60fe2339aac73a0148d2d96b7857f6d3ede18a9a5864f0b86c6faa83f4d54d0199f12d1acf1baa6f669d199c0e82cd449b5f60619dc44f67dad860fa2f4b782f1a38b7f993f55274cd9a14c49b65366a09b5f6a904104d12f9a9d98a98d594be6121d9e75e0beb3f))
(br 108
(pk 9 42 0xe9e6bfe66a9ac975ae7589de63f0d9bd7e5d98602895f6759b7ae8f0a426b6c09c581cbf970a52e8f018d1bd6c859a799bcf679fd8e524b633eb91ebacd71218b2a66ddccdaf516f9bf5666854af3a82ecdecee68574ebc82b3224f0cacafbf2aae706cfc1a578587856bfc78158786c7eb5d960d33058fd094c43f23999cda39a7a4b5b2d7ad490c3696e41d16bfc76949eca71d8fc2693423996cfd1c6191c72cd1edf06a6ff60c134fd6bddd2684977380613eedac835b47a59833839fb484e71fbc2275784d758522199e8859440f158f3beb0b86c0ca71f0d61e0b0481e2ff830b98b075fe53a4d08fd5e33b8d1f1a13c2d0476fc8ce036fafd5ef94698a3c8c21a3865dfeec81e0bc9d2983cf1ac1cf06f6768c1bd9984cc57f8ddf629b20bb7fe4b2295347964077e14c6986a2233adf61737eef266f218106d36b1af0e88a4e70f03c8dbefac0799a15fe76bec2ecf528fc0fc9338da5274eedf2bbaf5be14909197abbb7d1afadaa32ec5c46b8ce76fa4cff67aff47d98b5a87)
(br 126
(pk 6 25 0x39abc6dc41e6273438ac16661f017e533bba5c1df2b587385ff90fd31cc09ca698dd7e8ac31fb4ac9bc15)
(br 129
(br 95
(pk 8 21 0x14eaf0194e2b7313c6c521fa770ee4be710ebcfc698e5f62ed0becd34b6ed1dd7f0126e33a1db6d72da14773b2ece7246b8de2398ec7204beb3587ece02cdf92bf3cdb3ee8aac2e6b212d8795e3e4fdff3585c76874f80dccf20985673bb14d096f6af14a887738fd4f7f612d0e34c259c87a2f3bcdb61742a8b3ddc09b7779a743ef91483c767d8f4ce921fb985fc6668262e6b176731c9fc38ce6e2102356687c6edf5780bfa730ed11dc2729bfc1705eefa9)
(br 186
(pk 9 32 0x19c02256fd131e760ebd4276b2c133bef8d35d96c6b3908f4b3a625fc18739e358e8a32ad44aa8996ebc7b2aefe4228cb63c9d99a3cd505d45bed7559ed9c5194e02e26bb10bd87ace33c4bcc67366bfcb63b736787419b3e966ad78d3354e4fcaa859be3546843c866a3db54d50b8e43a4f6f820962ef6411d91ad413966fab0707aec1ddd93c6e6bbfb38857f34c6727875d33b4518ec4b1cb067360ebb1a643bfd1e5be20cf7c790de259a028f6782c23af1da771d87c866a8edafd88f5555f7fc9e537d9ec73426be235cfa1cbb0f1dd12276680aad9e5657c7fc0bd53735735761e03010ef1e01ece828096c2c3297334ec4f059b30ee3845dd33317f3c9a9c6676580fd41733b071d0764fd57d9ce1e7072d912ffb513dd6279e71f6ce771ae79abb4c7b0200b3d11ec9ecf3668f0e9f8d456cd47b3d2e1d46aec77658edac8f27b3c677b7317f3f2bce7fd9ced1460369a5b10b9a5ccd0b218af4b05cd587158d3358270a5fd3260f4b1ed6c675d9cc771cdfe39d147bef8ddc33dfc384fc0ef567fd997fc16cdbb9773b8163389086ef1e57caccd432fe3ac1c0deee8f3f059a66b5787c1fe3)
(pk 9 33 0x1a87420e69947ec8c7dd1faabc23bd0cf7a33ab57f6a3237da1f54fb7d1f72cd76579f2c2167579ab99aa4b0e4535ec7b3b0f29e1520a941687662a087ea8fe2ce8920e3caeecd569daf19770f6783207dea7435e2e65289f0e7e33998aaab59e2aa1d459ce24f47abd5abbb4d25f1e739af77c73025dc92661712fba6293b55a76357d4729ebcd3e711751493b5ec7319cedbf41974d453a39bb0cdc55e6abb6fb3fe479999cc0f3560c82769755e8f7df119cf3e3be5fc84860f8906724ce0ff91e7c635ac7d91a425a6fda4f39bc2bb7cc296c674fb58fba24f41c359cea4079bb6980f2ced697c59e3f448ec8cbb9cc9f872ef8834a58f3cdacd502cd2b53013bbaf4d629399d4a70ddecd5494fa124d665eff437c1a9b5c6bfb0966ffda487df28afa3e9582776098106e727dbfd5677)))
(br 111
(pk 4 8 0x3cc179ad273491fafc15)
(br 105
(pk 6 35 0xdca7a2fb6fd14b2ccd5b1cbe71a666e9ccddb3362d1a0162895ae34f9a041aa51599ac6668b8c63624aeef9cd8f42a4c2f199cd2e3f37afc15)
(br 173
(pk 2 2 0x13f9a17)
(br 87
(pk 7 39 0xbb1fb2cce92855322aaf812d4be5ff31138ed4a8fd50c250a85aca92093d2e1bed6734b339c76a54bf4cceb422e19528d4b91e835a22d6c96f8354aff93da86ac5adfb0cc6c6a160cf7d76677cbfe73058ec9e93478feee6f31b4eb2d2e214c2e5d22aade2e682adb)
(br 99
(br 171
(pk 6 33 0x3e4d3cf99ca761aed2469a2de125c4da8c1e6b56e1b80b0cc6235da48d30fb8aa8ede6bfe66a2a015553363c068d1f8ac4f1466850da4c4abf)
(br 133
(br 161
(pk 7 19 0x781eadda8dffb21d765772e8b82e69826cfb5c177d159f535623d8b3bfaa7d023c2b676abe3935e14bb9a89927fabfc0fc338e892402465eefb0fa61f42e1e35477f952facce887d7f5fb5c6e25983b2ffabe3bbf6b0cfa8d3d9654648fa3ea07667dac0f3b3b26a4546b038f)
(pk 9 35 0x360f331e46cd6641a7ce0497557b36be18afddc2cc3f90195f537d6ff8edf72e2b2a55f21a3cd6a223298c72cbae987c1db9da80b9ceaa1ece517183ee9ffc730227ce6e74794dff35a88af4d09f976b39b0c4b99d55d9bfe5a6027187ffa479550f01f90e7ecdf60d279897516979d2ff8d25ce6cb7d8a467a2bfb069335526c357df204d5ffdf04d6a379a345656e2b7039e1a32e0b91fe0bc9a2cacc364f494bbfa8d1b34fbac557b360c09f3ff2ff01548a2a94924cba34771b33db5ddc1ceeb35beef047820d4a3219afb42b5a62d342bc2a674f0cc1ea3189166619ef88c85730cfc651c30bcb97f90a5a667fd3ec0f24d1d520c1a4bad8b4ffa1cd8387cf7aad42b3870c855360c4d2fecb1d9a8d378feb3545662ffbeb5fff25dc2f1a4bce8e60624ff8cefc2b42bcd771b33ac04c4260d15467385c0c0cd6cfac577f8a525bf44551a2c977c9b8d99445cf665aee049caa9a93a66718eccebf14ce30fa74ce3b2d34f15463e9cc6c39d6e2701384349fc37c858166b3ea8b0df6ecd3a93d7b2018e72ff3997fefcb92ea64be18d35f80daf643a0b3f))
(pk 8 36 0xeb28ea918d331b0da97d826b63b9645c727b9fcd528058a19b3e0f6a35dc8aa488c02bce2e9c1a73cc531a4e6b0dff06a94d71622e6bceb712809887a71a6fb510b9865b3d98df6a2c1cd0fc13c9ef34cdd3b8abb305813ebd4666c58058a0d1fbb65dc6d1a2b0d5db3358314ba34c9ea50eaee3b356fbfe0f45b51a344a1b59718f01b06d713a146666813e2a45454766a3c11e4a90eb7dc58d0cf0c4fc5633e40c09f64b2d9aec48b5d710080a3927e1525b72a3f39a4c0993fa7951d9ccd64ac592ac48a4b34e1600ca82ce63b73a35e67d5dc69a8b7c1e17bf)))
(pk 8 36 0x2e263f43657f0c3e6f6da3c1a4f3189609dfb9912826ed950a6d73dcae9c026fd89818a44b69ceb2562905a809d995738298b7a09c9846b539c06335e8ce161b95116764d278946a257c948fd26da37312eb7d7767a883f530eb5fc96fabe4b4d7729d8335974c5f60995a7cbb82c47441b45739447a0bb8d1e2788da87efad77891f6067ad77bfb213e360bd95fa244cd637469a94f0c35bbb78ce875a4aafd1ac3498dcbadf67aee62a24ab1e92543dbed4a67e96a54dd31487cdba26b2ec74fbbbcf8eda727b0c36632a526d747e6861d68ed7fb512cad538c6fcc6176bb6d1ed213732288c361d06b0c4a4f0ba4cde5d6f98a7ca76784d44051bec30cfe4173b0f4a689ad0fc7cd4ad8f0588b5b7e56b990c4663697d))))))))))
(br 134
(br 130
(pk 7 36 0x5d47aecb63970945f30a599d61b06446976790ae402db5a56c14adaf358a4c4cebd4eacb8b5c0eb7d5ce08cda43101eeb8904c14e93f764250a4cb4a3d72ab85e54aba3c03a29754a17314ab4aad0a330a85549f748602610987c3623351598bcd3e8f1fb4abdee3387)
(pk 9 49 0x1dd55c24a5f2a59e7968b4fafe15df82853b4b6611daa6c18473d598968570945a753e5330e1a3d4a92976b88db61d351e60e88d5dae8f13e4a1446ce69a6eb099ca74698983c912d0ac0a29390e7efdc1cfbafd13edec611bb430a0aaf7f1db2c4f198aeb23e5fd1edd42b9950d6ae4eaf1ee6a3edb37aff20d3e55cf769659969f2acf257ed9cdd0f578577c8cd1e850ab4687016deec6e3f450d9c10da3323ad034cab79cc91675fcbfb08a36585703ac2bd4ea34e41eaf12adf570143ddb46b23f1ba143d1dbe5be8ad39c156ae5b71686d0c0deba422eb12d8b5b6f308fd9a7e2c18ba2fee0fc6807ae0fb5f482b8540ac58ee545dcab0da5c436371da3cdf0ab2177c4d436b29d1d87dae8f210bcb04c9a8e53af9c1adb95fb03b2a738a368d977667918471e15c363b59435c98637654466ee1b2c85b768c7c7bcaa186c2bae476b2e2663f6f83ceabd4501f8f037fc560f1557f264e34ea5b98493c4e75a48ed86bd785121b36b7c95111d315c82c0fd73dc8c42675a08eb41e56fbb46d3b6da5c4875e87559c113))
(br 133
(br 161
(br 117
(br 187
(br 104
(pk 7 24 0x6b25312c7e837f14915265d98fade1330c416b2b2ffff1b5084bd527a44b9f76e8051ee6bbfa748c41674f933bc7ee7bad4b1347fecabfba7b819ce5d9100542861acba42fa92acdba01bfe867b5860142633ffeda7fe26fc9ddb8031f4e8ecfa3ebe569b5)
(br 97
(pk 7 24 0x9aed5e4f59f4eac1974396f176a72260dbb534f97384581cbc905832eb38f35e7740c9fe159137939793780e0fd06d1937c4924de20b0b589d13119827d15803dd974d6c19bc424413624ea1f818450ca58668c97276d4617b4035e76e00e2108efe21956de5191cac8da3fecc67608e168cb594bea510c065d7cac94be67413dac3f7)
(pk 9 28 0xf6dd115e59e28cda2b54d29c86136fdf58746d6afc9790fb51b4fc272e8e4a5b70330385e8a4d9aeb6fd9a240eefeb2d355544aa69c603366f917928da8b486953dace051df8a4bfb51d8186cd2ace7c918d3e49dcf353b4f68a46a5a609ac1f7d2f38da08cd44cbc88c26c486338073db0500cf6865043f595547d982652c19acf67d1796dbd19d865a35977e42dddf301d6d1186d06223f6e9f2ed14b0d64f6fb8036d098cfee89138a72908d8419db4fbeff22284c1ac88c5211a17ba54d6bf3dbff10671a48ecd62d351bcf601486bc81853ff0752ab2a560cbbeedb9ed308da8422a13417bbe85a136dc617d358e4f6dfe309f4d67e8aa223d234d5413044e5d3a8525a13b14b335581d3fd0504e25de909d4da4300e016ff25998e0c7514b58bf1b2fca5f2e97c86ff87ff5818ed08d06c35ca2f805019ac1f619d2f5860be149827b5d98913fe59c194c14910e81e783bee09987aa01c8a97ff74ff358b40150c5695671ac521359117bbe9edfb)))
(br 127
(pk 5 14 0x1f64e3da1231cf3e6d29566e4231d2cfc8e77738a987dc538d2cbe6aac335)
(br 122
(pk 1 0 0x3f)
(br 163
(pk 9 25 0x37488a4036f9ecac7be99ccfafacf63ebfae47661e590cba11dd976e67d1b08cfa7e84b6fb59eb0839d766c3118ecf590426176dca33ec6b9f5a611826bb3cd8586fb9da21ec4636435fd9c6b11aed7fb3cce7d6df1bbb99e6b1fb0dd99044b4b74ff2ef7fb54521fb45b4339b49612c6c25855a29f35468bf3ae98461bfacb9df2743726b6ecf00d6990dbccb529f452db87c7957db4d7e21cf1464333d909c29425a609cdd13368a5057f8dd5a6457f218664b4d083edffe9cccf0bce8d82722436fd6b1da7d4769d5a636d1314f89d9e5c9487672aa8fc09b21dc5fc969d035909656099167944bfdaf7e981c6ddf21b781bbb9ccfa7e806f91da75beb228fa63cf55830315b2afa10844ced155bf586a22d1dafe13ee912ff1100d0b0cd99e7d31bb64a310b68a2554a4e5bc7d8fb0d5f1dad31b4fdecef409b7cfa7b4fb3d7f1d84f3a4586a20964774da110db58a304b396f27695b7591d)
(br 179
(br 182
(pk 8 16 0x6db677ea4329886014bfc22726f9d2900ca587bb394dd8293f10efd5411dfd0439f5190d9c646dedf8dfaaafe436a8db70051186c8299ca6aa8f233b7cfd5f9d115dc179c61b036dc5c03067f7bb4374c3ebd3eb5f1b4d77f14b6dd7e70aab352cbb80510ce42641368237cffd535a6974d51aee7aefc2994b12c062e181f062964203315fcd7e62e50ca6af9b5be2225b04673fff3550a3dbd1)
(pk 9 27 0x368dbd9802ea3c18d48642db9487daaf873fd99eff2599abea430d86128204a3496dbb7867a2014fa1b19f51afe4a3359b2ccb39d5f44cfffcdd9f235fed35535f529df2675a960bb03a34c1fd87dbfd0b6ea519effee1488c89767d7d86135f12cc0f445a7832ccd4d14a35acbfc82b58885d843385db7230fae57e014864e7fcce5cf679e3d94bea53e94d55379ce6b5fcdacf1f446ecca61f69855f4209edcd77c5ffecc243187e576fe87cd5b70d99c0cd347ff5298aa396a9c27387ca5f2d3042533adfaf87f550d886de215efb42918afd621aaab920e884b0fd0912749d3f0d9c6d53ea066f1188e79ff3e67444365123bf3eb33b3d7241ff49f3e6ff01a59b7cff9f981c1f99cf696edfff8fb41b9fe1f91298a23cbeffebfc44533fdd2cca343eda9a515a62e398e3bf13b7f0fa891bc60d9da98a94cbfb3ce35315671bfe479afdba7192f9e617fa82f9e6119cdffa9c6522cc8bf8cafb7dca087d6aab93d65338c83293546236a319c3e59914da8cff06fb03e7f7f884886d554d4b1703edaab687653110f88daa1b36aed45da05e75352cace8dffb3bd49))
(pk 8 22 0x1afbbe724bdcd40cc242fb1bd667060f87f8732bd528df983356aa48d8c4579e01de45e40d7e1f4930bed7ad5517ce0effdbe42a567d546739cdf3dc740c6a564ebdc7ce6232fdc63544c737a555ee6d3d9cc47c547bea588c8dbbdc869d5e87ce67b61285725208aa1554e65273bea671dae57f154debcbddb731ecc11ff974eabc94c362588bdb5253339ce6a3957c3acb1eeece126136de4feb8c26067cec0e0bb5426dba108303046f63e5f6fb8bc8f8f7bef76dc518e7b3306bbb9dd))))))
(br 165
(pk 9 31 0x359d323591a661619087e548f66e6073583cdf0f915fcda8f08622bf9eb6fd93b4068d1f9ecea8f616191e8a8d6de23d84260bcf4f69223447461ecd0a1a6429da0783e34ce74443bebb8867c768a8c43e073051ad67b1aca584538a5453d49abfc26440e87ab36f86c72cb1192bc97fc311ed69d1112c365d29c84dbf606d0889f9f62efa0243a7d4e896fb1db7f448a33e8be5fc36cf9c9c6e99f5af9f51e67fac551b51b4b21985e1187cd0b10bb9f61a74f3bfd8b06a2846653fde1304699746e293adb48600ad61b9843cde850b80e5fc6b1d0f8aa4eb15ca1452df596a30964039acda3a119dd02434c871e6ef661d43e1461634a0721fb6ba653230d94e9e9d44b42b4d09a3c776e1a6bbb6ef68f697f7d11591ed31a2739d6bbb7c2e6a5a0f869c78212338d1f5f07e0a2d29a0ce6311688b5085ce8bec19cc51aee6716ffc7bc319c754a1795)
(br 127
(pk 0 0 0x0)
(br 120
(pk 2 1 0x30c791)
(br 122
(pk 4 10 0x478dde910eddcc2332be69b7402a1579)
(br 182
(pk 8 27 0xbfbfa65fd6c89c4b159d40be8be01c667d6366e8bb3c7151751292cc68daa66a35bfb1e1ecdc26a20efa660f9635a199f7ac37d06e1700add09a8cf91542cb71ecc254ccb5dcf6fb1fa24b33e67bb0f0a4bbeb9aaf43d22a372f49c270f1d9a9be997844c8692bb6188cfaa200c9cba39bf8fbd77b421da06ddb773d8a43c72d661aecd77d4104f7488da9f5fe25bfefb6f9ce51b2676785c8f39d3eb2722883e36fc888ec7ebfd64b3050367a7df6fa288785eee4306d20dadf6b90fbeb7df18b3765285ba2eeda8d42a75f6463a8ed04424f94bd8458b09257f84c46396f2bf79)
(br 99
(pk 9 31 0x4e2905d444c85c2346a6945ce01c368dbce2ccd56a5b3ceb2f6753e16c468ca326bd97dbe8cf275d981f6d2d8e516cf57e5193ace744b7d06935645b61a8ff459d6cb45f61217357d09a7d0ad56e9a66708a888059464f82366fadff2e86d367a699ca5f6b3756d5ba7d9efebb3311f6f90cce3b30796131b6ff299328be7547a8888cbfacf641b3d7fb7cc4cec23e94d14dcc36b098335b74e77a2dcd6746b2b1b4fc3e92444eb60e89b5f599d9e63d33333c3daee74e63b274761f2b7d27f744422de709801dadbe133100a678be3b4fc7d1a6bb6f90c2621d95dc56d46cb26b01b0fc7b58616d5fe6a3b09d91588beb7496171be92368fc7b1b5d9d334ca66fdfd0647ffd269bf9e0646777597d1efec3b5f9aaf59ebb9b4a9a663ff3bf380762089a6fb5dba9f607b58d30d3bfcb66716eee72037a8f062e1afccea397f5f7475c23aa04fecf64e2903)
(pk 7 25 0x1f6275bebbafc538357ce7766377d8b46b337fc9f01f8e8979292fc6c46c33d6af8ec7a236186ce75e8d6a71cba8a7fda5f8a4127d8768fb59a62ec69a7b836a8d8f592289125ab68289db0ad66feb8066e51bfc46472935f5e6d5036f4e8896d62d7d817ccc8f9f0244ebcacb08516b1847c197d9f78307cd31ac6afce74fbb38f5e40707d7fba11597585a2ecf))))))))
(br 166
(br 129
(pk 3 2 0x2c440b7d)
(br 127
(pk 8 26 0xf2e2ad73c6a564bb59d602a507fa248aacc9849e73af4ce4110e1835d986dbb8309081b681b773d8affa369c99f723b2ee532d27c4b4109ecf8139c4b3545a4c41173eb5c4665983b7ea762d06910bbd538524a6294261209d6893b32306ad8f63b1cae5a6a496d3e049042edd5d05d2cd9c6a325845ac42b669d903fc1a039d2b34e99eaa837fa7b436f91198482c327bb38d106230586dc54f5905d9a5fddff)
(br 122
(pk 6 21 0x3a8e466078190979906bc82787ba9125e74175edd006bb87fb9e1df15edd5e95e5abbb3c3efd725d0fc093d555cb7c2f5e28dba612d338ce767accafde17b8098a1407ff)
(br 177
(br 175
(pk 4 12 0x35cdec31980cc4860f1c86dee220da1)
(br 193
(pk 8 31 0x79c2d36b5992b3ade69a9685b2890af5cb3213dc3ae0f2cdd8d5b30a5d03c3fd551857d997df6868a5f5d9aa31df03d942835125d2d309abed02f965727909dd6ab80a103c562d02f905c6f7129d48a9641cd92c9a6dfd72fb44aab8ac0be35aaeb4cd348355cba5f6a5cf201cb30a6f813a86fd91e5f47249bb8083546cc8fa93ec997bf4a49b96a16d796479d942857b82b16d9496b2ca4c49d4048aa74364143144767b38cd4da2db220815992cc9579647dbea515372253a88c37ba0e1344e49a964469a84d3414e3b235472e2507fa2f8d77c3b0269b5e7d57755c4ad2d067503e95721baa8896ba883c269d6034e544762979a11065a384a3aefa02dfb201718560fa53cc06e44af73ab0bfe1d3426adf45f02f8355e7188f5c6cd57129d5550103)
(br 163
(pk 7 16 0x1c8d35e80c1baa879e99bc43ba11277a67ad7a03379466f96bdc4f8fe9a11078561587fa5c9ee9af5092e07fa11dfc8f65a21df3e483ef64bb1a64f91cb144f37d4293129d5ba41168aa6f1e684eac6e4113155c4acf42411c9d5749f2f5ba221eaea8908ecb4c4e51392ce7bdc5d430181)
(br 179
(br 117
(pk 7 22 0x297c4b1d87c96f938d9643210326a5d54feb2d72f594582d34bf00d7487dc1e0b5759a8d81c5d3063482bde7c3b00dac521b2220c93ee1b35466a96622bbbb84eaab7401ae959090c1ae9a4e23773eb3e13b8f3c7b145ed9eaa8b5d365eea3418ab59845d12ca4298917596722ea14f8537721de99e538d4ac6d42cbdf)
(br 107
(pk 5 19 0x17fbfeaac6b7d776e834ded4e6075f81a06f94271eb9bdaa9f10fb975454a27)
(br 102
(pk 7 26 0xb40e4d3e9a12ee767ad3dd73ad2cdaa35df235698dc8d06cb44b659aa5eeee156e617cbff54f6c31d8acde9660c939aa933ed10764f3e3da0882baf70699db2d3e27515dee9ffa50df445b3db81cba371353eaf6b856135da3b4ee1e715c98d42b37ddd45bf47a0d30f1b175aedf4f89d5e0f1e54e1addc3d0ae8a4968bad7379c87ea34776bbe4eb1b81be9d7a889dbef74fa16b)
(pk 9 29 0x289ecdacb29c5a16f98b71a9e8b65c9481b963b4ff24dfe2d169e79addcd72193492bb511a6a520a7b263db7953479356aa538a545efc0e57534da54d419f3967d69b782846b2457a17b528d9a7fb5904bfc3b1120f0ff35efd8d28a156c0f41216952cc935125eb86bf76b83fcc516b10b6bd518aa3703a7fb3cf66be08eea579a494e7589a3735ce0706ff52ccd41e3b8128d2b11920e4696f5c6e7d46c8d9367bb33ccd7ef7720969c0ed79e8856b6f3915ba179a34eb65bb34b31daff2d88c8dc6b922d4986c5b57be544d60683c25b79cd52cc61d5dfa49a3153b4bb2933d269a8a46ea2a51342d2135a8a14777b49ddc5a73d379386bf71383d9e0bfe8ddc76cb5cb3d84bb9844f765134ce65ed098253829617d1dd2660c773d37b5e7c3589f2526b3d08f6bbbdd8442614f41912f94e7bd710642934f653be2d83ce4326a945293679eb0f37a437d4369739215a8d7721a66a97cb1d93ed048c31a44cf5056f9ec5bba1ddaeaab543b211dced2db3d857f8d6ade4c7d53926c246bdd10a4c126e9193dc7660a4a59c28bbb0c683d758a2849d81c3d6fa3694bcdeebb5d))))
(pk 7 18 0x146bcda9e2954d69a7f6eea502942477dba0f9772a955ab9277d124494b74dad41c80d3fdc2b13eaf96579ae78224f3e0f7be3e3e851b9c62a89c5a792fd3d6aba959ebb957d3596365781beedd7fd9edf6104f57bf)))))
(br 173
(pk 6 20 0x7f5e3355d86d795e9c68310a78d71a970f19ae4a621f081e7e0ccd37d636e9a1499bd4a30fb8d745be28d72973397930ee820d6dadae82b752e28c7244a73a27)
(br 165
(pk 4 8 0xa2c31186ce70f9849e33)
(br 183
(pk 6 23 0x61acbfe1c6496a251a92c724fa12082db225a144a9da50c54ac66c36129bc67feb330c54605f2c86bea8be01d26256fa49bc5a2a9db5b4d678d35a9faf2bf)
(br 117
(br 179
(pk 9 25 0x76394f4ce5fe4e6f5dc677fc6cdd356ebb93fb3144ecce8628b7d7743b93e9ba61bd985b4f91d818c1d10693ca73e86cdf122b7393794c06b9304e36b00c8237b586d4ab95defc2088ee8af3b790c6b391059d96bb9badaecc7b42bfd13f5084a2ce7e037d4399eaeee985a3616b04de38ee4a72ff5ddaa4f4148301ba67399d0c2ddf0f685b411a2033e6ef7e5235935772729c2e42891774f939c92cdf4f90c9833e4d4b6885180d3e718f803f927de977cb1ac33a2ff9097da0d46aef721be885a4e4456e71b589642bba341a7621517ac156efd99ce12d44d4845bbe4fa8bc2bd0647b210f8a34fb5c65cddcfe9c7d9b7c6f969be85266b39fa960e6ee44bbb7c962eeef967c8737f80682df65bb3934a4df531ac828ec6b4198a08120194bb303f44526f5eaee49ac49635cb1ac88dae71a8c039fe4e292ed444d1e61f36a88a569f8512148246b8d39ce4892e68ef9451285746d1b4b96a7ae4d1b7c23682fccae8063e531b52ef600c4d2d28a0a9339ffe0f5dc9cee30d80dd31cf66369aef8e66ecec0307cecf5af5bf3d01a51aec88f1de98525f57fcf588834a6dfcbdd2b)
(pk 7 31 0x9709317b9a5369987e4b955d31f85c3666ea05f0241b7ac221751a52947e5f6817d665d35e444946f1f9eb5e5d37c88c361f0ff2b09d8b3ce34684e840f99948c3977d6e98fd1a1a5ead30cc2e0d418a21bff39c37ee88af241a35a81116e1909849dba437fd4a73f66766ffa985e774ac0c0d3501b7c36c35e6fd77))
(pk 7 28 0x76865c5af93520ce33fa83423b0d93cdebc82cd55032a6df8f9b2970baf2bfdf44a948aa74aca6751a9fbb314b3df449acaff154deff98579299aa357e3f2bb92e5aebf019aaca089c61dd)))))))))
(br 163
(pk 8 39 0x3c22df0b0ec42c59e17219b4b4c698b66f915b0d220f6f88506cf0d3bb5fb852ccde7012de165fe0e910bda97642ee85e6670e9bc2cdab9d4611ecc25fce0ee181e10c1e16857f0eae63c76b0d849ed1b6dc6dc2e3f79bb3368946e7c059a6ea36e16460db7ce75fc3ecb3381805b6ecf313da9d01911b41084d7774f5865a1352eb85b2e610d3e51ae1f26596b913b993688cf6db981cba1697079d6a50ea7a1323f97742152637c4fbba11086817d985ec9773b28173c34dd5f3b51a94dfaf01623772d08d5c7e9f07d57c3d703d57291b0d3897d641019d6977d985cafa02f7)
(br 176
(br 127
(pk 8 31 0x5a0616fc88c0b135c54bb92c6984ca61d4e817df5b74019594cb4c7902fbeb0ae5d3d71522f9dee217b99f0cf735ecb100c571a79984981d1a5a6033acf594c42fab23396b5c56e700cb2469400e3696b0d08887426984a9441b58acb4ecc8434233d925d648a25861d3d94d3a02cd3018b7e40bdd39d7f1293cebaa8af837a687c46faddd665653addcf30c34ab9eeb286e43e6cb3ce742038f0b826889644b0b4e803cf8cfee7b02f0d1e59b9068106c47b7)
(br 165
(pk 7 21 0x7b09815296d795c81796d51687eca49ed01644d36fee8f634c26a56599dbebca14a7e108f6e0340b3904f6ee80cb62275afc40a5d90d114ae59634d7f279f8460f659ba066b6faee3a7d)
(br 122
(pk 5 11 0xe94657772ab5f5f95eda4780df47edd015e5b7)
(pk 9 56 0x60c3c21032d21b51b3ceabcbe7208abeba7c7606c28c3d96431b80de35543fd269e92488d34284ce4e30e7fa117d0a3631a6124686f072c92cb226844121b87c1c8fa7f4e40951d74f93e268364b49d97081e85f24c5f098950836ea111d94cf69fe609bde6624544a71ea8b24e2dc3e9ae5b1a612d52ea7fea6a96cc45a7d3ab684f73772aebfe24b9a50362f385e70f48a7a6d51087fa6774ca6c7f8464dd827b2de10d9d52cc284e6b9cd28366e11250add4aba4cf844d35cddc34c862707fd421303c929cea222f3beb584446b5ce53e531e738ecaaea50b5f4a454b3383406f338ca6fa98cb846bc821a69f04c2691df27859799d03e9a69f0b429d6fc788c0fe956ee56a9adf2eff538cce8f06a7483640abe34d0b02c52f926eeda61f6beb679ce41acc816035fd3a56faab32d38d5c9af5ce3039313d6e15c9c62b217c4e5d0b10d973a846353455cb5047d8f015e446df57d2f7e5c83e36230d323ba5c91faff25dcbb8e57e031b119d53aaf55d17b72495e9e973eaf2435fc3eaf9880b75f2235fae4740519c93afbaebf8b426d92124c816aff5fd62a6d2178c7265b1b3ae4c95894ea5487f0c89339f7941d013f))))
(br 117
(pk 8 32 0x502ce8895b6e2a4f2bb90fe525d9a3655ff01aee9712c8a905f3969bfeecd1a932a9e1dd286cb2bbb744b0d9321f7ce4146be5f63bb91f2160352be776601d2e235f068824bdc8fd128962b67016035c905b712c1b654cc42b02fe44a7ac071e7397711e3ace620d01fb8fb0bd9232e80bf90bae420d99f29895f3bdc7bcab38567e96432338d8232aeb3de9447cac5f0453e8f9573834ba97c367802df857447edf)
(br 129
(pk 4 8 0xce7b5261311be75c7e7d)
(br 101
(pk 9 43 0xffdf97bbe3c9c61d4ebb313a15d4b04f2741e5dc748adf6a4c826bbf2ff2d0ba7d5f641a751b33b3c8db92988c11a966fb74c262ee4d6c4b49bba7425ba6c4bb21293790d7e2fd0ec34886372228307a4bea74eaa54643ed059beeee259a69103d0c766f0994efea74e3cf18d793ecbb37ce9f3da3641044fa8be132649e671b29c82bf0ea953a9f0fef9d44653018581bbf3118b3c4a67aa84c3a014992a57a534f88ceb8627586b933bec212dbed767d4f3ddce9b78a3035d367bec52d3ba581acedf38d861345f20c9e0d34372166197722f338c6cdf5835721339d9e411d12a7cf68d93a0623299d54b9603df44998b7c792d9d55ea53da377221cb512e5053e5e48874cecf8f234b9753f18867dcb1499acea390b579ed1fa7f74bb80d4abc88da58128b1faafb7016c3432a1642cb245b742676e8b53efad72f9dfff910b7761)
(br 120
(pk 5 28 0x1b6ee164f7ce534153afad1ee9834e7679054a1b5ca2c7eaf11afdeea2df0eb7557)
(br 175
(pk 4 8 0x1d6bc752d0e9757ef95921)
(br 164
(pk 7 30 0x1a765774f90ca6afb743e610691527d3f1e1f29d054bafe5a62dc35dd448306acfba2452679382133eecc28927cb91506ca9d887e718477ff0bb298ed86455099e5474f7a56fbec82bf578d61675)
(br 96
(pk 5 16 0x5a9d46835ee7533b3c1ef1a95961b6fafc825791)
(br 186
(pk 5 23 0x1ef7abc95e69bc275abecb39caf6d2eb3ded21338ec3e295933eee5ddd44661ef8163a89)
(br 196
(pk 8 37 0x4db2e993c4b33894e37d6738f2e2ab3262454b4d1e977665e8440992cd338d26c96d3e27beb7700eb323c99ce712a106ca88f1a60142601c4a1f2983656340b237ce23ce97ec87f0c797d673afe172188d2e82ff81e5b4c21795f71642def4a02cd77420609e172abfa743ef09852e0ff766f9c06433ad4a237ce791ab20b5dd1ef9dff0188c74957baf2533784d77893ea527507b7c0bbf)
(pk 9 37 0x11eb2b326d02cb5ac4b22a034ba4883bb85c26620d2d99dd988c2bf08055fc5a132f65c765b11218fe93bd981aa68f97b3e098264b74cb641aa690c06698838ac8d26c81f6188d59a2f90d1ff23a1aa45d99592740a41c4e6d2fd74d5997f89a5b4911ddcce01ce712a17cf2a05a6216230f8941a7b70e34592990c3e1fe1f6a3cb4dd981223a57fc0e71b31682d09eb3da5d9535896189e43a455782616718fd5e6a5510b835670fdcf97b969be77fd77893ea520598684b4c3e111d1483fc06ecdf3bfefaceb11a95f39edf0b43c117b9e77738caab38ec3a9d429d32657a73b7c4584b4c3c00a1ebb8591aaa82c34e3ceb4f977555850a0ae36f04f7a52d3784c5f5d7c2f5e3b3bba4bc630b38a46650a34c0163ce34e97a34cbb86579d8445af761213e7beb784f71d44ba816271e4a62513ec83e1affa3c06177b80b1594c3e1fe1f6969bfe0480d9f4a234b9d486296f83d04079f5772eec2857b8d32eb5a2456cfbf))))))))))))))
(br 131
(br 127
(pk 9 35 0xdb29b5c44c183f77182a6c1c4764d754b0c664f62e417844af331ae51e970235cff636a5c0cdbb90bcb3326a6048d9b0c091567836606ee298d9b0d3fc8af9be73cd04eb2e8d49d7b6d3798f62d3b303531e09151b37ce0e80ee9bc609b9c89d1919e95a8c67cffb6baeeda65dccc8bbfeaa47c6b014dd4f3e4d6e4d76f3a7f8ee00c2a59db4fec4b2ef74d519f79e79eb915308f98ff4f026b3dc8bb3dc30b32bf805308a9738fddbac5c34645c9e3a8f369a94c2c0bb3db4cc38623059a7ee37484727b39d12fb46a2c3c87911bcd76854c6645989298b811b6f47985c0af3e105dd66b2d8d3009d6c1aff5e4e74b98229c584df3a3489e62f0094e7c219f0bcda933fdb70f9d081110bc698bd029fe2217a9b09e63f4a68d304699ce0b159e7ee75aeefb45a3da7216dd3fd257414c5c4cf6fb2d56f141f61eabe22ce413ac1a25bc69d1f05ce3cb4f5270cbd3b3ef5c7bd395f6aecc131dc76f1b4e8b6b90d793da538a4b6bd0edfc497d9ed2d9055f2d5eb68367ee7d9055f13f92a6c519d5f0b19dee174f04628db3c9041fe17bfe367ef2e33c16235dbedaae9a48953a69c774eba6bf98229a257db5d3ce336e19a667b9c0efd9b53d3db770ae15)
(br 121
(br 129
(pk 4 9 0x21aecc6457752be544ba9f)
(br 130
(pk 6 20 0xbbdf51348f46aeacb03ace86c198c7e8df6b169f226d1be475c6d911356e5d69c226988d77)
(br 116
(pk 6 22 0x22c888ca4d12f7db63b8860e82645afd8a4eb1eeee1faba11cf04e2986698262ddd2244649b6268775dceb14b6cda133047a25c69c49b81eb59f0dc34fe76d9a80563)
(br 102
(pk 9 27 0xf4751708c120fde8377591bf62aa4d5eb193e17a203e676bf65a07d962e2b986770744657e2af50ca71962ba7c7dfb8e65a91eb753e1788d2ed55547b382ba9c35f7df07a760ee3cdf3cc502ef4f70e87e832230befa181fcb6fe906fa52ea50bd76cf5551edf02b9ce8f6fc585d453e6e90d9e8f0feb8edfab54537c8ffe2199ec24a73fe54a98ae5a34eadb32c2c47f836be27ad29f1f0eafea20fb9c2b8ec2abdf7cc3bd29ce64efc5496e30ce71eaaa7ac2f29c556aaf887be529fa61c49be1f0b0ee9a1ccef968ec1df7fadec3bb48dd1ef0981cf906e04c4fba29dad5d463f5a69bff58973d7ee0b7d6e2aa5159bce4f45c7ae5dccbc3ee3b3dcacdfd35c55a4fd303b6c61bde263d5f8b1aa769ceaa8eee2a548bbfe8fcf00e3c21546098bc18026243bea337608c3ff9287af5187d2ee2a2b57cc0ec1b6c4ad2aa952f0809ffc682bba9b615d4e307ff0ea24618b9da235da2416c24eb3e2636c828570a69d8b9d3d27bc7bec5fece3b7dafe33c158c264f8bfd6c993d6aa83456a57ba251abb3db745ffe3ec5cdbdd37c305723219be2361b4d7c87cfaceed27686797219ce2b47be416478fb49d84dff10d8314d3)
(pk 8 20 0xf591660a8a4b49fa6d3ac17c19d51e1786a2635dadd9f652d53eb2460cba2f44351f2ec25f6a6d3db3b7d270cd770976a72d289dcea419b596df5dda90642f11949a134b76c6a2947b3dae17b6cf62d371a825f674f52afe9767a3c0f8eddd0c0be5ba69d0b5a96df6179873d15416cba3c557d97f92df3d9182f446e350b15c0a586ce5a026eeb39b86e02b184f1d0fbfe0e99c2bb50572a82bcb977d232d9f0c670aebb6a8a524dc1f630da35bb2da2f900a3d02a85517dd7c8c63edf0f5f55ff0cd3)))))
(br 189
(pk 7 31 0x3bb4a7fa2d5531de5a77d586b90f56544a957e7c3068ac832fab3ca96588d5990d247854c1e3ad54a939c6cceb67b519138e7c3d1b8076e4fe9c53706f2af86a3ccfb04465d0f4eb36abc1ef9de41526f79aa979921be9d9e00de6be0def28f4f5055cbed7f84e8b51b465e5c14ea376c84c22d8ad77282c2ef7)
(br 117
(pk 8 35 0x17f9f2bc5db3cbfa1e91071d23c8c5a6af4c8865191ee39f8abb6e9ac2dc4be3cb55129eb5e7cce394960cba2b57b521c7a7583dc59f6d00d524fddcdd69c56af6334e9ee20536a8635421f69c60a1b78daf3e1f0eb2de145b0696e2b5df7ef223ef273a1df6a2a527841ef24f7096b98c3e61468ccd7952bbb8be5860d6230da0ae9afea2db69ce39efb14a3e7df3a5bb06a6cb0b87d86f945df0f457551791329d52a0a1be2d22328f9f7d456f1ba66a42f8b596fda1d0befafe1f0bcf58ed837ca9d6e01b23f360e3bb4e22415d85e7b1598d3af09ce54a7fbe706ab71db7df2c3698fafae565caf7)
(br 130
(pk 9 34 0xa2759ce413db484d5529869a5b98ebe7184c86db9566e2246a9a11fcef086f7f15383156c6eb10cac061a6d4d786dc7eafee2a92dd8f60ce1f315889d61b63dffaf6b2bdce36eeea3a4bbd5471a9c512854d78af79dfda920b76037fcd328cac88ff1a66db19b7534427eb8f36ed2e31b60e8e4a71160e69b227148b833cda4fd3853a7997faf6318eaa47b49bd58235323de6297d8da335634d76a5f9cd263252c8a75e8257bad7727cf85480c3affb2c793ac678f0793f65ba39d7a3733e92cbce5192bcf049fa9a4f8876597f5886c71456bb93d5f3b21c3aebe1309a739848071fa428d3a8ccb065d785553853a0f2794eac5625e20cf16bdc4c10680c9e34c5555c49ed3874abb2f9c8a8f26090aee0349a9abea53a98c14a1ebde7b734645e2b3835b837231143ab70bd3f1604c0154d66ad833a8f38a1d1d95fa63c44af6303760d5b91b8d5d7cf3bb8378aeb1b68fdd179b6e091e53118b15e793e43edabcdb1daa6bea73ac8dd5f1e4257e92add657d548bc44a4f6a34ea6494360cf58cca353a6a0d0da2456b2f378d1fbe51d7)
(br 199
(pk 8 31 0xc13742d184d553d94c1736dc60b9b896d4696e7b54bfe53426da2a0dd0c7a8aaa6d87821edaa42ed46394b751555ffadcf9c5e2ff6738c3efea4e8c9f438ee92a33fe29f7534f33ac47fbfef9c51b8b4b7c8a83d25553da88dfeb3cda3c185b13f09a32510c1b0b68df68d0bc26ff95563e515857172e53761bb821fb3b44b3adf580dcc8953d1dd25830beee7568d1a6b6ea1ca715e9c44d3)
(pk 9 42 0x1e64798d647094c561d8f591dd7827adaa47b8552ce7146da7ef560dfdf6c414eb3d5247879a8f4983e27bdfebbfb2be4da70da6314fe7ec35dcaa443d391e1ebfcf956e09b60e8e09bb3e1b6978daad394e3c537ac857f3062f5e28e1c2b78daa96e25a7a332bd146759b5b637a201d8ff3ab8b36fc20731e2e5f21d4369c37633ae7cd6e98357faec43db5127d080c8ff3fb15aff5b8ce479b8aca771319c169eaa2c81e9753ef0a1799b9c160d55458ad5b8b94945ed015aee505a29ca0e456637fda7e58f52bdc6da988c8acc6b2f7cf1fa72d6e07999697138a964f39f159cee58f8a60dc55e62e658c2890b6b80d9e4f12bcc46631dbe5a5c5641adf65a660d9697fc8aa3d09eb10d541eda6fac6be560e28845cd7f736c5317d18874e15cdce20281737af5e9b4d302137356286e2e6136fdc5639184b6aa8edc4261707f9a89a37de9c2bddcd33561abdec1a330a1afe28a7e2f998eeeaa8576e8894e699044ae5578bc19e8ab96faaa0ff30945dca450bb1fe29ad72aba3479ac2b88fc1f29b9ca728d85daef712cc2630be8816b2b92990b466115a48576993bb889a6af1f)))))))
(br 124
(pk 0 0 0x0)
(br 173
(pk 0 0 0x0)
(br 130
(pk 0 0 0x0)
(br 160
(pk 0 0 0x0)
(br 118
(pk 0 0 0x0)
(br 132
(br 127
(br 166
(br 102
(pk 8 36 0x12f9f2e613b6a3fdde744a7c40a70abe455c241feb32aab54b6d2c5539c9e41119822087620c555eb2c775754d0357cb52d4d9e0fb65cd62ea348c46b5b0900e13e0efc8de255d8bb34519a3c23b20126b1d86603b79da6201df8a44e8b4982ad73529858455bffe39cabaaa17af59c55c1a4126506bdcf19d52d3eff9c2e28f11ac87639eaf7ed74b82f482bdb1bc2d1693138a4665333bc2970544c4ca2a35d9b4a1)
(br 94
(pk 7 23 0x763887dbc465b6bb4d54dbf055143092e9971a01da5a2dbd65a6b4e7acd4a647aaaa513beab2af84dd99eb29da78a0a85a4c0b6dcf8d7ff35d083e6651d921bfa1f60c4e1b38d32c4d3e46a16b8592e7647ed9a81adf64c2c265da9c2ab509a9d35f6dba9f530682371032c8689d3ed721354baa6df852ceab810123307c359e37d5dae43a43b36c8c9060b6b9150b1)
(pk 9 31 0x6f37437dfedeaab7054139f20e1e89c4a5dd5c6b1602574c13b4bb1d6269f0f64c6ef6641de6758120313eb829c0899dc2e82c4d6c55de776d61aa269d36b787b3d3746b09ddbfabd7fd4ae29d19a2b2e146e807016f42bfece09826bfc3d2fd56e9f449a859072d99cd69d6db3ca4db0588c666767b5cb6019d422cb2fc6b204eb2af1a0b39315a295e7448b3b68d8b0524b13027b7bf4296b36d575e8ad12d2cd64ffe97611a7bfedfb3a14aae83826ab938d6abbb4db428a403bfe41ced6a3024856b7f75c271483d1320e19017268d5f84c535f51181564c2776d53a6d9e8bbdb054d6b66b9ae16bf378552324d0708d320c83d9e9ac267711a050be893098a4044b44a0dff4795767594b92e161b355efc1f2700aaf3e01d721d214e10408042c463e456d9029760b0f74b03749b6850a2641d3a09cf4ecdb55c169e96d88a8c8cfb69d60e4f017324cb5477a7)))
(br 112
(pk 8 26 0x18c0d9ef0edac84e4596d2458e916d4db6bbf02a16058b216036931116bc406f03e37f768b2313c159d02d57331ac781679c7afebf2124cc51177e864d1a6f09a4afe0d2644f098749906a4ed82a38f1dd3d357111eeccecdaafe1353d63068128f9a9dac60ca7a4c8376c772a8552b3d8036a352786df385a3f2c63fe89f3a35181b8aacc80755484d57f47982face757d644fecd3a4637a4c36030bc4a3bbb30a32bfb52fb0984d07d7f7d92de6426635d4f48d631edafd3a2345aa684d6920cb97e6b5708d3fc841314a4d6a4eb7d8ee17a2d7f33083f382f8866ed31afd66281)
(br 100
(pk 8 30 0x8dc50526b28f13a7a236b93d4ae28b4f8593238a3e29d90c9f19df835b704d128acc1752d3e8b49a3c0b6d07d8f6c0b6d84d46b38936333e92c886163ca24cec187c536379a7d16d40b3c46c52d4be23b352180cb6f9c4691b760914ec565a5d4b4988c86081267f3333adae3ae7d16162dae8340b71db1158c66236defc33452ea24bf44c684ad4b6ffb4a2d9ed77b6f3e718db616bf7fd2ed25d19b6e5b67a122d14dbb7c28f6218ac18cc881a15)
(pk 9 30 0x13b4aaa17b751eb2236b9ac163e444a6779a7c8633319af14d2278581666692b34d902f69a5d7f212059e4d51e05ce8d2bf15a3d3a231f4c817964b8ddcf458fb5d7eb314f3e2007f3659b4d47921afca912cc146af5262545a7c3d02de389119b49b44af321907fb0cc156ba2ac9ab7524da9d799c6433182ca4f301536b789d1a29927123b616f5d0823bf4bb06430adbdd800735a5dba0ef98fa257f1299afdbced4690b5dc5f532dc5ae9d479977ab25f8f9d8454c1d010189d25ae3b54d766fea751ecf0dacb886845208f8a42c3a252fd5fd5f0da741a4f21acb397f0a2101a153aecdfd2199d9e8f166fc2da802496bc40d6b94c45a9593b3b4d78516c44ed2a8777a8b35f7485018fa7c851e67db00804823a6a3b69dae42e3a4030b28ca5f554661de271cb36cec5539c08cb033a0d02e94dbbf87d837d637cb882ce379e4d7b253478679e4e9afc4f9c2c5ffb33b274f2ffa5cb605911ae16bfbeb57dda21cf02dc4ed4144c522c589d020142db9f351bd7fa4430a058548dec14e1f0dd5df520ecb214fbe74e9066ac1bfaaf99c460b79b5d651e8b22f119bdb1))))
(pk 9 46 0x2ae09eaf7e2349d564f3a913d7572375195704a4c7d41ccbbf184a2a69cec7b55b6cb4e3517fd2ee655eaa8b0ab7d868af300ec1a3c6e1e3f08f290989c102bc4de03695907065c84049939dc483691fafee986c27c0c55fc457062ca7be01630e802b2f349abfb823e2a7698f70275b3cf23de1c5efa275582c4924d0739a4d7d0f44e6736a747d0f6a96d12539ec0443dcd86fa5b5fd9e1b0eaca4e58e75662435704597df29afec37da4d5e87abb2f46c060d8ba959e3f0e6e093276aecb675b518fdf6870bd647d12430798df5a5560b4119efa1f3590aac2e0b3d85e6e03eafe108a89d50ecf711fb0ce74bb7d7f2190516370b954937e492ae156f47b74cc3dcce13a14984d0accc86fb7fcc6e987a6269cec36c34f43c737d112e6538ed7fa421ee8a5163b57157210f9acde2b0bb0d457ee7143dc3c2d73ab80cd6d51faadcdeaf90dab7d4ab2e28f1fc282215199aaf44ce54523))
(pk 0 0 0x0))))))))))))),
(br 132
(pk 0 0 0x0)
(br 124
(br 133
(pk 8 33 0xbf6d29d12d20f5ea3b753624fe7ecc275b54728d312eab31dc83861b186e536750ba244b6e8cf63b60247951151e7c2794e3b982419d5f61b35975ba7bcbc8e032a160111f771c3147f328bdaaf2e4b3f2df0ea89435e952e8a5f7627b974774bfecfacf93e36592315e843c95db2cae7486b9796d1a756db7e974777da7f85cc262cfbd6a897bdc36254212dcafe954fbee4c6e8b812faaaab92eafe2b0bdb69538df697a4f067cace3e692a60733a242e2515975262586d728a62f311afd5e416fa3536a563a7cf6eb817ca59ab)
(br 131
(pk 8 29 0x33cfd78dcbffc67e970683d9e235fe9d69318651a8442ea9e8139f9aebdbf53a9fe376afdbcc77f97ba0a976fae5e3359525782fbea9514b078f9af4e8f2c65ce90a75e365548f755f275bf962e099d3f927d831e4a957df2c65395ed63fb4fca0fd0abe0f6931b2d3acf72959f26b57b4e7cb1996770a772367c9185cb1f2fda244e953a99dbed2e2f72bc5e5e1e66b174d975b61783d4c4e579fdaa9357d1ec7a24f8dd891c389b9a79f27ee43fbd0dc126dbd66ab84af63692bc8d9614e7d5257b5abe2f0e1a75c9f856a69557d3acb678bd9)
(pk 9 46 0x6b058cc7e531f5d7c1b0b2a47ed21e43f85667c4b44a4c6e6d3aa3d550c0e41c735906cb09a0338dbe710d0d897c5672f312c461ce944d55c0e3327f6b74b8fd3e4fdc836d1312b1b57fb069ff30af746e878a06e2858106b8a3f47cf8967694e4f27d7aadca661201c4b6a4c412b7eeac93241877bfd2f3fe26b9469778a890f2645377da5c56d20bbf05e0779d062b3e530db74d671b93d6e6adceb199368c7cc3f79ae4731ed37e971b99c16752704d23f4932b911bea3f4b9054a33593394c3d79b74165fbce2a24eb164f89c9f39e527c30c086ce4a74f8ccb06defb11807ccc2978722637278e38ece8b1f83d4ad4a5c56753172dfcc37b4058ba3663f15c8dc7e53198460b2eae4663f2995cf9155949aaabf82a6ceb99eb6fa0af186c46c75e89653ae47f15bcd2f6f04adef36b05dfa2cf6a5cea851d36af7b8470de8e72a54bb48ac16af7bb95b6ab734569dae63570ba54c6f9)))
(br 122
(pk 9 33 0x28908155565601af4ea4d598ecfa28df50ab2ac542952842bc75939b2ccd1645cf4dafe0f470c714cfc6e928f15a1517335b7c554505abdf2cd5fc73ca950b9abdcdeb90cc8ec74557b4b6ca6cd37615f67d29dae28efa251ad76382da4668531ab2bdbad76d80a2ae4164cb4b53a6478fd834ea39f53edb7fcc62c021991eac6c0099c9a145c0f316f1883d47669102f2e63ee9530c8e6d39b2ce46bb53a9c60f6fbec16c335a94a90e4471f88c8072eb0742b55ebfef7379bb15247d61e914949b7d14de56958f229993e88ee689368ccceb99b26f96b5275636d2856b9262b76b48ad64c8c76ce60307ba656e195bee56b5298104adf76d02d742be5895a2e536e9f8de4461d6bec7e56eba29f4dacf6db766c635eb2e2371390a1c154ab9579bf)
(br 116
(br 166
(pk 9 35 0x1ff5c8b63d65b3dbec0a0d22935e13acfa9b124fe411dcf65fc3a3dbe5396dbade2485e427dab785814eb29b3ccff50ded7fa357504707bd26e28bf6216c4e6abdbf5c97fbe22478bc66199372fe15e13ad366fabd51125fa2dc911e6b6c536715fb7b589270b2f8a6d5f12f8f3b55e3498357ab26afa9899dfd390b66d21436cfb58147f42adbea131dda4944eadbedf97e3d2be79c1e913a99cd4fabe8ee9345bc1c196a41fefc7741c66dd9d7e09b4d2c7a3ce5ed90cca30ed4c4e96d1e6b3850add13b4df9c883ba93a8314da97a756706b79e6163137cd851efd6307d9d926ab9597850a8f6fbead55e988fa7efe8371c785bcab10e5df80d1e658453dec6e91b91d5f537570bfd3d24190dc883f7fd8b3d8e93ab7e7513ba58f399cd59ec62d858635ecf33b1c17be1522a57edfc518e6cf68f2321cfa439f675f523d8d1a9b2ae4c3f712526d3a162a51f7249cbe5477cb0d79)
(br 164
(pk 9 46 0x2f53bcc3b8fec0af305ba0e5384b132e89e4efa1dc8835f323ba4ec9ab0fedd13c3867f68d05947b1a0a95815f63369097968d7d0dc884a192ac6f256cfb319bdac7d276ac8d2357bf1bc5b63620d4702547bf33abd2efb5280c1eb2d26b1168d0efac473eb2c51a5e436eaf56d1eabc506e8dcc68e6fab14623d7af56c47abaaa16046fc36bd55cde8faa016cddf51d877e538126b31aac168adeabe384f1f4898997ba920d4711d0c2f189b9ad14d5ec558dd553d62a9ad8e8ef08fe621c6bcaf5e90d2e31c79d1074bc3d649d0daff559d855d7f136b544f9d09bed81525a8632f4ee58838ec2c3b6b4755c6fdd468973e989ac2f471b910365eb79ad1df585b84c060b07a1c1aa5313308e9d79be713fd66a35620f0684d528cc06b222878b7ed28f42530317d6b2d26f7e5fcbc4ea15789c56f1b2d64af8f088dd6407095d665e908bead475cbdaa4bda5bcaf635618e745e78a0d085a4c6fc2d1a8e873db1d267e23e0c0bc84deaab483525e68d65a2a3b74c1114394d8e0f3175054dab1bb1a3834d4a6c749b74eaabc28c6ab9eef29b4ab3dee8b6db5d3e17728c64afba3df61b3582d5ee5cd)
(br 174
(pk 9 39 0xab47aaad35e8ade0f43a15ba22d755d364788f12622ab55f79623a5eb7c46e9b15747a53a7e36911ccc1a23d7b3c1da3c51040b9b658174a23a6db4d557d4765384ca692231455a3a9444fc479788e6e7b26cc4ce740ed3fa357a3947627b09a4d2557214bc6f0a8b6bb6dba08a3af5a50a3f0bd16d74dc3dfb1d86177ba7c1511e2659f0dd3cd72be47d95b889f9bd0509d0d478edaa2ded85e4bb789ee5ae8730fc4dc6a4ed1e530f21f5c9d0adfb0662751bc6e8eb2cd11f4b94371dc59c7e5eec724b3f79243786fbc569d7d51ef913a4d56421742a6d5705524e28a1b7d5551db2cf39b1ba3b96fc4c82b8677a12feb1da811e2234c5168fef179de38721e4b4bddf20adf85d567b2e9d5862749ac90aae9b728cdf41df1350d8278b79616e049053dabf138e96977d5163f35d57b99d9e8aaf3161915c7bcef3722b0f3469efab11e23aacd7bb0d5e6d43aac2f5f8ef2683be26285234dcae3ed1c3d9b85de35e98a1df6d3de77fb8b3de2513af4d6975f83d574d8e484671779)
(br 129
(pk 1 0 0x3f)
(br 119
(pk 6 40 0x238e4af69a7b35278defd8a4bb37f41e1b5933904a6cf1cf99f4477511ef27589d478add4388bdd16db6baae93710552ac312a15cd1fa57)
(br 169
(br 168
(pk 7 35 0x52f7a7b69aaad2455e6739047957a4b51baf44eaf80d1e0f1fbdc560138763ef0e343a79bb26b6e55f58f7ef6a13fbcef95158f2dd2310e30657bc9541cef9293456fae7c4e37b21558ea56ab69a3d963b219aabc56274fb5cf60ae7854f7c50ef87b24f6920a5e371582a0b35bdc4aaf13b79de3fd1a4c2e3342aaeab21)
(br 126
(pk 1 0 0x31)
(br 137
(pk 9 27 0xd73a5d61cbb51e7175072181646af9c635ed91a97612058f2af5fd16601c7eafb6f54131791ba9e26ef77da2d648d20e111ff4f4ed93ed6628f2c38b2cd791459cbfb38c868d49678349f1e7d8888dbbc46a4bf8a3ce38670f842d9aa0e43119b83f41c160d3e9d68b0f8738a5dbb2a1a917eec7491e4faf46e3cec34bd243b865e0e6e72608fe27eea5e8d38c97d82362fcf8efc56516675a2db63f8344625beadc39b7e60a97ac48795693b274af592795f86f087737234c106a749e6d176571b65efb5b874b81ac415690e13b956316c0efce290721a5ecf27bc297628f0da3801cec994961a255578da5afe3c96c9e8d6785b4957ca71c8076051fa8a43cf4ec5d1ce193d6a4693d8c5bf300603a376d2fe21c61b497fcdabcb0cc7c5148b1623b246cb88bb7a90fa0386ed5848b68ed26db16f)
(br 136
(pk 5 24 0x1e63426a1be27d209265e75abcd6ab4590d9ed25d0bbdc2f11b0c7e8a87)
(br 170
(pk 0 0 0x0)
(br 89
(pk 0 0 0x0)
(br 121
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 113
(pk 0 0 0x0)
(br 93
(pk 0 0 0x0)
(br 97
(pk 0 0 0x0)
(br 101
(pk 0 0 0x0)
(br 161
(pk 7 27 0x8e08d1cedba5388e4e8739e750a1e8a580721acb4b8b1834627d6ac737d58928f961b5ead812c7d0bd1d8d071bb74661e84d6a4aa3ce13a4b0a77d6347497d86d7ab62bd1d1506b1c1385ab16f55a50e2284728f3daf295)
(pk 9 35 0x438de331dab746ac87a5ed29d65587a296360d94e131dc7f198f28d7087eab27631065de369638df9616d26d78832f7db1974ab629227a106dda13086bfeb1060a5e917cab4a9778ce38f3a1e812d2a788c8654b1e5d6714eafe93962d98ca73ad0509fc42710ccd8c938931214bdbc43f1c718c55fac1edebc6d2558dc4f93265a93ac2f5e9746c8792133b46be82d875d5af452d3e744f17b7e87a8d6363932cb18cedc7cc2188de6b2cf0d87a264ede3693aead9617b593a1b98c56d4a7a856913a5c7ebd35b74ec0fdfa620aafab657cf2720ec82dea578da58e332acb639cb16e5c26fb8f0ec661ba0a3d65ba82bc67ada43675a942c0ab3ac75710e77aa3eb29c360fbfff0b7af2fb2ea14d6921bd4ec426abf107211c99af89750a3fa48f4eb0e75455af2845e20fba8d3ea16376a138fb570994e1e8ee5d0bc6ec779957dd5e853926aeb64312c3d0bc775ee58e2845b631dda466431f88c6e17a4e34abea9571b1a895accb62451c232a037a9d25e67655c884f89570b2af1efb6e9ac6e8e0d42a7579357b))))))))))))))
(pk 9 43 0x8aef2380d50c7f123fbecbfaaf8fd9ac355b6e5712bdef610fde95b22cf7a3b36f206f6a76f13ad4ad557d9e9d6dbbc772b85d8eab68dba373be1c87431fb35f621fbef277a3895fbd9a7bc33be54154f01e4ae59857f5e71ecb1ae92a55f3da959e85dec3317d88a1c863f6ea2af247668d8de633be5712a4d9e170550a4af578b095e1fbdae8b47b1d14f6171facbeda36e8889d26852123a5415230df794af5e19a841595cd55f7d99c469527bbd79f703c28e826968e82252a8d5f214bbfe4be5468f78da36960506b1c33af58c06d29711a35e6b328fcf1c88e5613a824ed5a3d1cce0d78da346b044e9da9aaa23b59570a0b456f4faf35e6295dae8b7b85c0e23b72df583de34b9da4c732b895d3e951686cb3d3d55a5e253ebedba8ad1b4af27babb0d2a0ab34cc0a91fa75982db369885cea3506c5a4f79df8ef0bd8ecc68a0367bcc4e8d498ddeeaba1cdf655ed1a155f668fd5633f9)))))))
(br 164
(br 126
(pk 0 0 0x0)
(br 130
(pk 6 20 0xbfcb4f8ad76c7214698c1a8e27691fa386ca69f059c2d2d8e0d5fa95ef5edb0b80aaed745)
(br 133
(br 131
(br 120
(pk 6 18 0x7b21a3dee5d2997a7e0b6aabe951ec3d2d8fe5d6a85d2f4221064d712973ead7752f5122678d3cfa9e40c93c779f)
(br 114
(pk 7 27 0x7d9d49e3ebf8a582da4519092a55f5978d3fc861ff2ccb2d90f9905e8b110a98212ea2fba5d90f54251650b1529d76c172112887b77a6ee0c2185f83d7109b55518a19bcea56b967cd3fc773d82fba134ea83086c4d5a2d74ff60c3295)
(br 93
(pk 6 19 0x978a762fc1799eda526d93dbedee49cbc63e669d50aa83099fa897a6b55436190b2c6242f554d75f60cbb5548689531f6cb691dc36621f60ecaaabb9f529d4cf95)
(pk 9 31 0xc56c595bf749ad5212bd29a7ac18326d499ba79eaa9512954fa4cbac1ddbcd05209f92686c352abe0c9d53fd1e534aa7da8cbac1a4d24d60bd87a07c5b3f0fdede6dd42a509a2dcf9d4ba8f29887dd2a263b91a5da558ff6eb51a15fe627578c19278ee01c27ae13a1f3d8a379e185b31bb4f4249a1906d87f52ec7a1f89977aa5da127f16d263ddaf26acc93c32bc6c7e84d298329f18ea85a726d312afa54f3b2298ba19788416c1c599934a96c194bb69cbd834f87c435f377ccf3756b0fdee430f9b4f7dd3ddecea2ff423bfd52a0a8e4dd62ee544a135121318170c193686cd2d5bd60ebfc832f65495530f8cb3f86d0dba845effdee9529904774c9ba0c9074b33ce35b049521f3249bac136e9b436f30f90daa1e94c774ac683f0d975e693bfbeac1a2cd83a7c82a54aad9eeea2f176319318ba97a162fece1ff74f97fb21277a7e53fa8bdfa8650d11122e3a8f6adc4b266d0db3b7f90907ec7dcb2a602ecb3682cbb133af36a87add70d26424fe2258af44af73a8983617189f94d06094c64d665e591a4fc75bd17265f5974a6254bd551885d7d08f762319f3aaed833684ca62ffb))))
(br 127
(pk 7 31 0x3f74d4e9773d8894638ea549a7d3acea8af704a84c44d3d009dc02c1358c4cfd2db3062cdbab9f5a2e6c1880a118c92d369a5b55d3d259ad9e45403f38b202bd973a85fb6c31ed7b2cd1af79326f74d292433e00834bedb2339c64f7cadbe755d4a6074b3457bb4b3c42268836a3dcf8f7872f1664da53e17989bab65d3a8b916629f6d86c4a6a934bc27126debb6e47)
(br 117
(pk 8 27 0x11d45f54fbeb3e984de92d351a7511c1b27566fe1628bf6b6a35e383ec9b5f9879594218d93f10a98dbee1bec482ab1e526beb27bb346a1526665367b1c7ef723ffc01c10694cdf6920d67a8b6c7f7e7510959b712537b8c5ac7856b2518a45476da197ecf1e54a3f3aa35be537b90ca2bf590690bff0a4706da82f481be750c549059e72cc2591cac30ce91d3e4367e390ba4474eb3da87daf6164c7ea512cc2d2cf45df0370a26927b65949fbeeafedb87e9317)
(pk 8 32 0x112164e866840be7525866073fb490756c4d7ae31bb189283f62430ba352e4157d4ad26a85756a96c0bdb4d91c4755ee8b216317321b0830b135695957d0a9b2096d45b69342dba1755b7875d24155b6dba2b529ffb26a5e9fb1d0aafb55366b23c78bf4788e36da216f156288f26312e87abf90d7ea57985d269b55fb94d1ac19361693766f9d56859eaf21afc7fdec791d52756666072e8fe6f4b320956c45961156d7ff857363b69a2d8ad36d71294c2d9e593f42622acccfe558b8ea9b6f22fdfb987edf2d85cc243d21a4cf5d374a1ff1c2786d760d13bed9b8d26d4e3f2e8fe6f29a948263aed2d43fdb3cd7edb0ba2628d7f6306368e69f77d11c8536856a94f95b7))))
(br 131
(pk 6 35 0xf9c2ea2670bc26ab735bfe4f019ce0d52bec08ecf78f1f2612786c4b2aa67baa5c5bed2db6b9ae8a039e1f394e7dee61556285e5db7078dc82f35782dca1f)
(br 101
(pk 0 0 0x0)
(br 127
(pk 0 0 0x0)
(br 119
(pk 4 12 0x1cd1e8abf83c2e37713194da50e3f)
(br 165
(pk 0 0 0x0)
(br 193
(pk 0 0 0x0)
(br 135
(br 166
(br 167
(pk 8 27 0x3787988df20c78f58eebd4fdfaed1ad20305b946f62e123c7a2a5ba8f53837b5c9139d4ce3b6fa7c1603425551e424488af4faeecdd1ec88d988431b5ecedf99c8939dff05efb4e58abb972cc44331ab016d04239e3c8637966760c06df3169015782e1cbb1533e030a7fda8f6cb0df7f5675b2059989e4172b49527531c713c71f03b1cc73bb8aabd699b5a580749693101b79eb3ebcb39706b27fd5e0b01a35832ae4eb3e665c785e63964f637a129c83df87a7ac878f011b08a4d9f394856462b37e17a358487337d37409cefbac19088ff21b2ce13393c3c171b8a9cea9adf01acb79758e0b3101729f8760b0d)
(pk 9 29 0xaf14f2630b7908fac4af32db4d76654a350e4ec757b944932d0e4b309ab4d018779f316d36f468ce74096fe74bf2fe1c8bf556f0bedbf2187cf5b84fae386fbfd2dca33ffbeaff22d5772e0c6baa658d4cb6f9d6b1aaaeea0d1f40eefb7e03639d4663745837febfd2690689729cb838a19afc250eed2d6e15fed534d7b78cdca54837570fe935138e2af2c4e0d8bfcc1bd5aae3d395a5565b29ced65bec787d3d6abbfd2c311be3efc66c772c39264f7d67089d097ee55a65db2ca93d6a5338edbec72ea34ed2107abcfc41beb8a7fdf5a2b2d1ed41a444eabd0ce14f9bd1e54b95a4779dc28a9d0bf1c7e040e18f925fd5952cce4caf4de5a655d76c3528ed3f019758319b499ca9cb3522d2c1a8a017521dd23c6fbfb20edf3ab358a590920d257afa8345b2124a4fb08371649c1aecea439e6d356c7069107f7d62b518c990b5e35e50fadf3ac7f784ea6a424e6bab8d596e04612a5f5aec1abd2157d90b))
(br 169
(br 161
(pk 6 21 0x18c791da62438db53b4bb2c86bd1dffed34af3b7eb28cbeac25dd18c58377631c29fcbd4186e34d5b1bccf642bb4598b1c88377f86dff86c4faae5)
(pk 9 35 0xff90be23fc26fb71515fd5e36193c3e1556f6123dba769145b55c53ebb1f6c5408b79f7fee54ea789ed607faa593e3eacda957728595772d287d6ada0f29eecc3e0b2eab31778e4f61909c60f0f82f754afb09f966e8572954e2a3de5af5ff6187dc216655f05a95698ddca4e54b7668b2e8cd3e855e9ad1fa68c2c4265d9ab3ff82de661658ddba1f20d3e716f0644a0ab552292d35aa116b2a5d587d55aaee53d9ad698a5fcb32ef516296351f06ef5a1956c46cc6183911b98d3f3fcecdd62539c19c7969bbced353e4fbe8fada318f9887acb6fd26588b498d57b219aca174b1f55e23eee4c443d605448cd656cda3fa24774794e2233a9a7864d695fd56479bbeabce3bade0772212f88ff96f09da8d7df98937d0b0846d8cdd259ddc90ec6ebabfc6f5db59d6978b6c5aa55c583a5f411e6ecbb78d25e676fda2aa4afacdd0add6f3b47da508858c716d522d8e963098cde332fb4946aed2f1bb55161b9f72c397f25cdd0834b83c767b2a49c8b784c3d3eb1f3ac6fa4da7d65956551f67423c4d2ba8d38a1429a588afb7ea9a694e365ca0b3f))
(pk 7 23 0x1fc9da21795984b6d6271ac9615a4fd4bd3b4bc6e1586d24f6bb1d87a22374fbea1c6b8b02e262b8a4d64af27df5bc27cde2bc28d45aec8aa5e2b5949afe9727b8abd09c5f60d4382c3faf490ae5cea4f82d3d1396ce72ea5d57e61588a8a262a2f7555)))
(pk 0 0 0x0)))))))))))
(br 180
(br 179
(br 170
(pk 8 43 0x10bebf9f57a8e7111dbcc67aeac1a5498df816043e2b6d85d574ab5c4e06f47458084daedb414e4c524e37327a55f3abc1e63ef4b9c2f94d800a3f2ce70ef3475783d2ea54da542eab89dae66d1b34f957c2f784564ab582da9415b671bb30d8febfb85f6a3d73e969beb421f515fa342e6f4ba251e61254468594c57ae899b0ab0a4ab10d72a82ab2388e9747872dea242ecd7e04666bce86f4105a5cc1a7c3d4a8bd184ab9b5be7488e49cda7d1670beb5b77b36b433df1aa2b67beb20b4b355e3fa2d3e626f0bc0bef90bafd5f529a83da3ad3e7be57)
(br 98
(br 136
(pk 7 28 0x7ab625888febf6e984a94d684a55f9adc0e3b9849e7bad7332145e1f4bcfa3070ade35245baf31dcfa1f4993885884f8545ab3299f74b3c2107914f905aea544bec162b219bcd55e3f69ad439c7bcf9718dd9a6bcd9dfa3)
(pk 9 35 0x15b535f3afd2e418f6f849baf3656af3a8851a28cb6a52187d5e8a93515f85b6cadab35c0b4a7579438051c6fef3bc9c4529b9a2387e5e51d2bde67354566f12fc664ae5fc87e5fa3b358c3bcb613e2f33d80751356a55622931b98b4a1466abdfa546f7780a3aff0fb348a4f02dab480a55decdad258ffbdf20201d16f1aff20b499f2aaf0da29abcd56aba4d0aa2429b1b8887c77a1f2d1d9adf0aaf1ef22ca81fe959d0f87ea29d42ccd7122cf3bd7fe13854b791df2a47516f87d06238099816bf19bbeb77411a1a8e7b6f90811568f7e00a39bcfb16239f99fa405a3aac26a519b4bc29385314aa8a6c56db4bb5cfa97e2b9326e5442c46fe7eb8071af9ec24dd11ad2add6a49a6cc47d3094d9f2b59d68bfeb6289c6ab4b23dfa289d3e62d23f4aaad2ed75029f45481b7ecb18e4d21b099c36078b68e4245195f0ff478fe9663ef8426d56a32973384347632b3e999f2acb1bfea75138facb23aad2ad7098df10de7e97456929b2cc41bbe5fd145f7af2e62157f866855e8b5a7513989162d9e611bbe4c6d287714db35dfa3))
(br 194
(pk 9 38 0x1a34e80afc535f80a758379b0778d3e61146a5351fc2b48dc1abb3ad7ce556902fb307ba75a454d660a8147f4bc827bcb146029d3a86d7f2a2b5972a02609d46eab0b9bc518fd3a850db5e5d9e1f2b6ae276ea1c95ef2395b9a6ea1b7d5ebc897432b8dd2e95ebf61c36e17ce17d60f11499846e3f909f4864155d2acd2392677ee9bc447f3ecae23d111eada363041a3c385550d09a91eae1aefa0d098835d5e52f8755d56274afde11ddf0e77a8144e2b678e6f2abe967b11d960d33abeab9eb1b0addfa45e51e5cafaf5c202f90ff346e30cab469be22bd1c470b214d988e52e1755c06c9d6af4041ea54e87d4db8cb83dae3ba7a5d49be72094d9eaf5f8bf420416851ba5e633ab750e6aab516853096bb752f0b80d5e5721802857e532a5f395abf7157dffcb15a0504add52b5827670a07f936b9f4d65dad4eb75bc79d6896549ed8329893ad413eaaa2f108587aeb694ad95cea37314398537a35e42da5e620f6788a4d4f52f2bafc6e1f7c9f47e54becea9f299055e6f30aada343af24e955133)
(br 110
(pk 8 29 0x22c95ef1bd1c4777c390895c2af799f7eee92b9a23833d566f32832fd2bdfc4719d11c735da3e57f2baaddff6d2c8ad41a534eb8abdf20f5fda52bde177667549a88dd0aab8cc8e6f0ff356c477b11c410bf7a8afef1abcef8acd4ae4ae66778672b88ee62dca9ef89de954aece514aed46c3ccd7bdc4833e87aa37eab498dd0aab9ec84665fe5b4766fd443f791d9a262381f39868b64760cea135e0a7d2a7e2df13b42e975179f7a94ef8a6acd6308e12fbd7f159ab1ed49f53afb57aaecdbddf)
(br 206
(pk 8 33 0x1cd1efd3d3847e1b694ea5d36df7db5c39a88aacbbd6e984faa54d988fd7f4782a8db53ffa41e9d1364485266a1b7d65403be1334fdd689c2d84e1c8eab566d2c171859c567e338e68ef3154869eb7daeab31696a03451b9fd52e15caa8bec37decd21e5757af20785d5ff7af559be707abcef9d1bc0b7c79374b6134fde5a61d4445f59dacf0b90a148f1fd6a6d571b89bad953bc2d9b1476616d34b4d5f017d6cf1fa5c6cd573ad23c171600d6a88b97ade56ef8435b36410796c4d91098dcea9f1fa5d2bab36e83c82170165b7cfa5bfb2b6949b611e16eb3dae170110d6caea2614dd5c43472f67467df86e1c65d5c9c56818a31bca54cc952b5aa130f4b61fbd0b8359e0799a94d45ed6c555c4e872fc7e1f51694af78b6ef95c95cdf9)
(br 218
(br 74
(pk 7 30 0x2f4c4eb0df7bcc3dbf099df5677a0e1c44f6a242172af4a5d2637429acbf4711ccd36ab8d677906428b6da7df5a4d9e1735696a25b4598fe62e75a1db5a216b7ec835fe3743b4b8a6cc23977e8c3896df641a4d15bcc2f7f0e227b30a4c846e854daae332711ef271cd)
(br 62
(pk 8 29 0x2b48a55a9715fd2cd0e5b3751ce39a39f79ff5e887ef8a3714623ab45677c39fa942aa9b35a4bd9511d5add6974dd2fa0e11ef544cc1eef6b4a3de6ae97dcc40a28f7dfc2223bda76f73e7426fadd2fb7484568f6a42aafb484ad97bc46e28d16645483afe6a205cb02af7dfe96d192cad66bbd0a394d2f951911d5a95098ccbfb35ece12ef73459881496239469d219dfa59ab47814471bdc59e17355fd561b4aa8f79c29768d3628d9ac618a3c175a029b15aae637113a1cd52a43a397f65a57bc43f7a551568d846f55cefbf453be1c9b2266e90b944f64212d1c37cd32e7789ded46779)
(br 50
(pk 8 30 0x18c8eef1166eb5a421adbf3ee0a23ab4ccef6f07ae656efa6dbae993ed6f20b4afe617c4777e5ab36050aa5195a73bf53a829cc7f60e238fe1c9ceb5ed7f88e3d055ef63bd0fcfc1ad18dce8876d691c73ef60e637d19b5a3ef7f3223b5388cb3798ca6f3ef6949a548670bc202370b89d563355c3d7d77e2fdf51c9b4a82da57e33ad6107e8bde471111efc77a3b78239af6669afdf0f7919b5ba3)
(br 14
(pk 8 26 0x183d6a6c2750d69ac21ad679d46e0417155715a54d5a4ad73711851c7311eadcc86c518aadb52a542eaba5cfa8ad7631560dbea380aad1de6375fe4573da4e106a14c5b6d70ba6c7e95457dc38c2635fc2e7521e2c63dd55b7d44166e1243898365190ff695ef183a6c1bbf8742aae6fd952151116f9ec66612702d5b9a2f59b14115ddef3bf34dd41c5d1cdfe438f527c4a05111b2fd2a43a3b348a55a2c15bf58ff70974ca8c85d4526cd15428cdeb18cef21eeb48ddfa3da1907155dfa3)
(pk 9 26 0x3308d688e11ad77df9c749599edcc2623b35155a569988e3d2b4a315a552ffbd0671d26584dcca1845ce2cfbc8e6fd68cc77454fb4ef56ad9de4e3bf84c395aefdd07d73a2262b5cd3ae98091decad28c551dfc2505cb1ef46cd1da2aa6c56cd5fe546654d1b35df7f11f2a156b5a5d339a8a0a23e963bc4c8eadbf146febf3de052b5de2ae58d88e7d66905ad68c848f49600873a30dd691f3668c4cea7d19f5ac4b6df692b6ae274aa1cd59ae245f7fd8ef6a95238226b4ab762a8b4d69a68c1e5bb4d77a348f22455f5a4f2c2a35ff0568d84384df98987bcd42e1e9f51e932142a6d574a9de43dfa7a61514781ad69b6ea388e66d1b358c2550e177db37bd57e221d9bdf14219546d7f17e99a5ff79888f5b5176a0a12c884c3d1caa583783ba64245b96e12e7a533a5fdd376749d3ee0ac2778de4b6799ce9c5d2cbf3be2b348158c6779)))))
(br 74
(pk 8 28 0x2feb4028e3f7d8960ceae430156ba6df22abf33cae872572576fa8a0fbc1ff78ce8e9b3beb46b3313afe1f154e9d2b095aef155c5f62195d4bf28292b92bd6e597e3f388fd1d5afbd2c43a397e97ef1f5bbdaeb428c3f2bb2cad4aef9e992bbbfed3b5a9b24e570bb6cc2ab1fabd7ed29d71138432bd5c8e8719c8e4aff3de5f91c7f05bd25721d1ddfbe5ea1234be7791d5adf212f9352e6d4034be3056dcd770e1321fec616a7ff49d547bd578a45cd106bf38adb48aacb4ea6df20bdf70fde3f8aa28de6ecde1554ead2171b80a1536ab9ae28cc9b3147a2d6839ef4145190dbe2aa74e2d55ef93aa4c6e854d8091d5a3331113f109d4644e40a778de8e6979b792b5dfa3)
(br 62
(br 166
(pk 6 24 0x51fe9523dd97ec66aa22589c06b7902b6d2ad731558697c1fdbd0d5986d8cfa74ef4267685c1e6aa3de56cdaf27b)
(br 278
(pk 8 33 0xaa84756d166a56f5ba4244728f7b19d51815186c7ebfd5a7d098fe3e95183625a17cef23abce5e946dfad1a57097961c6fd47bef4665ea3ab7a65eba9d3c0acd1fa5704bbd828fbed14d098a3e1214656d16711436828fb2d2ba0e384d1b153bf4b31fecd3b3a2934a60f338a34ae7d65a192ba884d05662ad46485f3386a5ad2fac54fa22e1228d2dd9642559b463d02df7f4c8ebfcedbd4d2fb52512228d363f14d09ac5485f29c8490c3ecb18f4bbc8c6d42d8daf44af0a45426832a326ae222e1242559e0e3bf4ab466d3562a3f74be28c3f670f8ddad3ac50f54ad1b4b35611070f827793520d363e98d697d3a22c234b63b15115847a28c5b95cced1b2c814bf6691dd368c6695efe6e81bad3751d06cf6963fa2cd268c68488f6bce9a5f5a5f0816b358ab888e51b849c72d9a60595d44ce79c9d7b)
(pk 9 32 0x21d1c3f4aaf2828963ce430f9d69d45f7ab55e5680a6c4eaba550e29a0b712f3df14087df7e3547228cc51abd7e6720cbfddad5e586ed9a95cef669843fb78a699b36ab3759b141f3ce6ec14ce431991702a5708f2ad58c714af7b4b11198bdcb472283d2b5a28ccbb151f4a69f5d28e3a5b2dc60167551460f29c3d715fd0f7a474180f6b48e3f2abbc518a697fd2cf3917352b88f259852b95a66ce56914efe37e08d69997f2b914ad415a5a557f332ff8f4c5d8843505e9afe599bd1166e597acd6bbf05a96961e8b6fa3fa55bf4ad1311339a594695f028d8334722f7ab40b39517b5b765ed792b7f38da584cad29a14db1514623a0c33a533b35093bca6171fc446e8555ce32a4756a577096a37e8a9b5ab6778fb5b762dea4bb56de8352f029d9d11b0783d224252bab333a4d431fb4d4509985e6acdf3889042e0f298cc6e428555906abdfa559a473a72b92bcd88e9b676332c8a65f7947356c442d8ccc6fc15fabfd3d1f87a42fb390c66ad8cc6c534cd22b3899ade68ff2b4c7a33bd14861f42a57569df7ed1e92b420d86547d0f85fbd446ee22f6b4cc63cd352fe57f9)))
(br 136
(pk 4 8 0x714dbb57622bfa0dbe6735)
(br 90
(pk 6 19 0x375aa541ef95589d3ed4eb7c95ad19b08ddef8295adfbfc636f94d2b47c4b2b39b2b5ecadcd)
(pk 9 42 0x41c23ab4427bc5628cad19cea814af21be9d6b361692b7e4ad4ab366c25579568fca96a052f3a5b085d2cc519547f29f5191a5b772ca71fe2cc23c244a91d7ebca8147facdf2c0a3d1adfc77ab4167d36a32271ae79f7a4d79448961c9fc933b9d584857e277d6eb77da9b502b848a365b98459c2fd1caad6bbd1ef932dde51ba5f2fd1860a75566e6966bfba679ce98f8476eafc08fd2adb0babd576ba5df2275e5146110f142e179ab9be52e3fef6683f36c63a75a9d20b499c53505659ab89368e2766bd820e2aa3b18c7deadbb00bad34b472fd5d87d7f14d479e777a759a5e59cd5c622ab4e7598f3ba667df07a0efe1732d72138df21595a1cf7f847a7794d21dce79913db880df4d6276105988eef56be50911d0c1cf7ab48671ba6ed30be170fa530b8dd2a271fb4b3d9de8e9b569eb7c98143d86b30f38ee6313ea447750fe59b9b7d7f1f4ed2aa7a306c7ba3751d5eaba552ef913a28fbde33376b5364fb5c6df21afe82a7b47f94e35bb07ba8c88e3e254f5a3dcce33513a1d3d29c8387c555d8c2dd0ff79f466518ad9513a59afe870f8e62546c3de3094d3eb7d763341707076a397ff7ab5f230eea6ce33d6963320ed4afe1f6f8fb816b3059a5f04a738c9683)))))))))))
(br 119
(pk 9 42 0x27afa421b23c058680da88a1b49ef39587d8a2b9d1e38ffac2bffeb842fbde70dd550a337660378d47f835ff7310a3526f9cfc6a0b46a2ca80bc52293fb6a312a1100e759829fe8b1dc4b497342b5bec266f0b9d56c7d1ac6e24119505ee8956185c1a0b5305c8b089305186da986fa44c3fb6eb51eb9d6d544b9c25508fd3a566f212222a88c3e41bfebd2542d3eb45688fad155574f51a7dd76eafe0f212239a0c222e23eb6288cad3344bcc6e851cd869435ad6731b3cad55d2e2b1ce3d440b8a133ea3916bda4c57966860f77342a3352aecc1ebf1fa0a25b4a3daa9337854d5176c75378cd79498dc7ec182ad718c7d581f4d37fa0b7e8ec19c2751199c7edb4505b7b5d793b526170552a4ee20375a56c2988dc7713b5c157fcdee2dbc366b3d5f2ba1da3)
(br 169
(br 135
(br 137
(pk 7 25 0xb7159e4f3f5549ecf49a25496e9aca73ac2f4f938afa2b3f2d88afb130f152b7e21a9fb78c267adafe252785e4bf8a25f4b33be196ed5161abd5f67b10f0dd7f01d1a05bfe6a4195190fb49de2bfb7d441f1e47aab2e37e9)
(br 111
(pk 8 29 0x93484d64af31dca6d2978cf33c951e935e8f2fa41a149e7d270f3551a2524838fa770fa4654be5578a88774bcd667660383fc934dfc1cb71e3763d81c2b79a5988d3abd8509c4660eb77fe27849edd49a0a43298dc5dc7bea4998a61b47b1867a5bc63ad3af0cca9acb20d7ade1b15af26b469750ad2eb1cf54426179b112ce3c62c7160b24c66538faaf0add6bd784660c87a7f16ce6c68b0d9153e048fe9329cd6891191991fa622a6b74fb4b4da59744e7ac5644317694c45839744f6a8f3ea4df332ef23e8c7fb5f8218dcd0727ccc7daf1b88997ba42b545b4b78c5150a716155466d28fd5ab)
(pk 9 39 0x39ceb885e7b3cccf2083d97d310bd32b25f243db9aea367c2537499ff8f5e4a6196b61e8ee41e201ce2721bc798d7a41aff6f32d162c411b0c6ac42de4463af5685486122fad98e196988c9d6332ef4f6df55b793b25576ab9996635e8786d2e4f57842735bbb79abd1eea5bf05bc73252ea4b55450a62ab24cee6ab0956d62afc0e44ab88a9cab32c88d8e67d55b69a4aaf3e518d32e5fc44f06feb2b106378dda9f8abe5aaccf8f3594e4196998c362b1f93d5e1fe479a9698fd4484906f186d2eaf27af456cf31d7c6a2613ba5969a48e5cc7e4f5790a5e2c3f29daa133598889ccc25e655c5909570a366251bc527073f13ea24a93555dcc56714f318fd5a160d9d33a73ac42db2c878b5183fd0ade3e913fe263757d1e9705aaeadc72ad3a664539e907329c551e4b717c46f09ec65b7a4da8c7f358ac9e84bbff82d2f513091be5d561b0e614975d32f1c5b5588c509f14684e38e59e601cc0e4ade6b5e5ff679ffab0e6458499f5f2af1637cfa346f850982e3c6f059b86e4f96c46ad790fdbd261b13f5637a28b57a3d1a4f55d8c5ffc514cc0bd2addd)))
(br 127
(pk 7 31 0x7d44af44e9fef1fc615300e778bceb350c3dec4ef97bbe34ef5d20be52e0f29accbb3693519a24c4942df7a7887e201c9eb3297bb31998a25e30c5583e962785463861cfbe2d0a9317bdfae1755c5602227b2145)
(br 115
(pk 6 24 0x68eb55e8a21d695b7acb31d1aaebd5561975a69cecb9369798aaface6ab8789ca63c8dd0e9f318fdc579)
(br 111
(br 163
(pk 0 0 0x0)
(br 171
(pk 0 0 0x0)
(br 99
(pk 0 0 0x0)
(br 113
(pk 0 0 0x0)
(br 219
(pk 0 0 0x0)
(br 95
(pk 0 0 0x0)
(br 197
(pk 0 0 0x0)
(br 107
(pk 0 0 0x0)
(br 121
(pk 5 22 0x1e4fc9e9f1c4eedee99ccd7bc8295cd622bcbc6c368d5675a3516af45)
(br 136
(pk 4 10 0xe27e7d1178c05a355bcca6f9)
(br 183
(pk 7 25 0x107931bc4baaf91ae6bca7a035fdbbc55f27868fb9e4682f82b66ba249e3f55f6f6d8e6e28d8f1f73d866e11bc5ce7c0374b0faf52f47dd8f2faba64fcb00dd66586e6f217dcd124f0fabd8654d8a0966ebb1ca7c0d7f29ea8e31ce5322b9c7b4b74d96cf27b0d5f3ad5e2f0f25df1f781b16f968c44c627)
(br 187
(pk 7 31 0x2f70c37b8c5539c27147e89d3e0fd745e06af53eaab9b740df9cdb27264c3cb0d87da1e73873c71aaade7ce8a07c4f2456a03fd6c921be10347cfaa29c674724255520ce6387a66a1facde3ef35883011b33d673af203531df1476aebcc05aebc9cef9ca716a9a04fdea64c9bd24e3219de06f9cef02bd0dafedf5555343e7ace75e7feab7c904162263)
(br 211
(pk 7 26 0xda30163af1fb4c7fe0e60e1e49d2f17e9b30cb81d879923265ad92f3716d84aec5b254f474e4d2d9387f09dbdd31ce4b4b7d3b87d258943f38d746f272757ea5e831061fcee1fb8c1adb4bd7da5ea770fbc1dc97894fcbfbeb81c2fb7ea419c64f578357e8cb3b9f45b3fd2fbdae3ca480ed19078aacd6225338de5f28935)
(br 79
(pk 0 0 0x0)
(br 75
(pk 8 36 0x374834bc0d7a38c967357bebe20ee4240c7eaf4a91387f9253df2716302f997866af1f78df9e778dbc2ab2bd4c44d677de40360630af51273aef2d5e3fe27327b0df3de77aa46fcf353594cf201acb3b9ab3fbdf5b5d863bcfc4ef9d8556226b0d94d6986587e77e27d12aaa32fb47e89c9ef97039abc3de221e6f26b7ce1b5594c2c5fe6154d3ad5996cbed787bde6bc8f22277f4cef4f248161b3de37cb46ab0d94f8a95f161f3d6417fd5f)
(pk 9 31 0x39e20c85b3b929c61ddce934e10df3ca67d74c71276780c340d759169e06b3e49abc65ee18d7e43fde07e2b73b78aef793dd30faf2f1a2d6d863f59ed72986cebe2a174bb270e65175bae83cad93806d4fc03af181cfd39c01e7fbc277786bb579494bdf5be738cfc86c76d9f574c0e9f4e87f82516c9d59a7df39ce7ed72a58e1be2a25fdeffbeb3d6d77cea6cf49a418a3bc9c0bcc2247f01c259bfba1e09522701983f853d6e8f21a2d8d8c1bd32ce61b6bbef1107e3351829e1ce77c31f73c273f7bcbbbc8ef6a9f059cee0729c5895e6af6f358885b16c2d8e33f231c7f50de282bc66afb0d81abfabe73bc77a4f28157b86358b22ebfbcef378fba6013982cf59aa9bcc0df7a5b896af265b4da339e7be447543ecdc8b3dd1fc4ec37c98292ba1bb5bb5d86bbc55b63901f39f793df2275d3194d951895bc7e9df9e6b00ef27d57de17988a7d5ec2ab))))))))))))))))
(pk 9 43 0x1ce67a24e774d1e7ff5d0d686df59ac1662223c89d57095c2db4d5994e4ae36d2d081b5f5101309f5567b20b2d27c58e0d61ff462205fad6ebeb209eb4b8f2ab711399c52e9cca6bcbbc1519fdedb513fee66b2d9744e7b2986d79353be282add115585cffd68ad7fca92986d2f558f314d508ad57d22aeb4060f2082aabd781a913ad45f583daaab0baf3144ee20ab13f039aecd49e896aa89f53ec3456f9751ec37312d15e629adf56642fb2dbf64bed7f35c46c97365becd40ffdd2342feb61018e49f6974833ed8484b6ebccee0a899f0815ff87bed035fd6cfac6eb2d76d53cb0dbf63517c36391cd6c61035fda9db07f1add6fd0bde6c34f492b68a396f077515db75ff7d984b09bc092f6ea48e4b6d72e984bfe9d7d9da251f04664dfabf96c73df19930957bec073ed3551689381e62fa493a7a79cbc3d7d879610f29e1e45e6ad2c9346be36c9d1ac1df646c921808987212c129eb5cba13a7bba352e6b6459818f8230f77518e745f603f7af263c43fd194d267b4588aac842ed23337)))))
(br 174
(pk 9 39 0xfc530d1e773115e52bb3b2d8eaba4d9e0570d2e7b568abc79a7bd1c51ef4bba6cf055866e0553ca39a39c290a955e0decb47de44b20c46478c21cc3ea8f2bc81f5986f41c9ae991e4791fd57a32d252f1f121fc4eea2dcbc65c7a39268b9b4b0fbc6ed1cd08ec3ef6a4211dde97384a93155abee627aba148723b36bc6ea1df6753eb4f7854ef4389f5795f89c4afad00a395ae60ab34cc03fb7f79df16030d7ce5a697a49ce59900d8720b2fbcfd2fe222ffa94661b8a63f028e77b57314fb369310cd083c2e08e04a69d3eb5cc42e926f33aa88729a388c555783c2edb6bb74df0a4ebbc7c8708fff06a1406c1d54994bce77ce976b658963f4390813e9156d9aa2d56dd6b9c20f0b9bf1cef2b00e1aaecd05c2afb17a054a2395b6c2e0f311f93a33d777d6c5)
(br 114
(pk 9 45 0x2289d4b3a8f15245cf631cead1a25a1da49e27a1bea2b5e47e0f475fcbca2d7b6c2e23d5d2ad71149f3737a4a3bcc5e61cfd4aaf1557f30e57bc4769478fa1e17679ce69623f05b741faf77a557fad1e19556e17b547f2980d8ee6759ed44444a754697516932179a7c6e6f0b80aac4e2385e7a14663f57af2d2c356d7c69afbc6cf76673abd1e0b1557f61804cd5ace55c7e956b85ce139c731ff7abd15a5a80604bde3fa25e6184a1d97df1efac452ac37301bdf8e2b5547d037febe4ab3c1e0b15bcd1e2555c686ef79ab1eaa8f1fbcc4aab3795460fbdce5d0bb5c13ace9fded515de45e53fde3b8ac7f49119ce6faf693beae77abe22db694a813aa4cc50a27217660344f791fa1486d545f12da4468ebf9793345e20ef0d799ecce626a6efff10b8fea56782ca6bcaaaab86ac4f68a024195619d55340622ecd264285568ccc719a2a3915572717945f450b809ed7f54d55f101bb30f88c44a6c73aabc4e932155d0a33d76dcbb4656aae56c5f9)
(br 109
(pk 9 45 0x1de0ab5c869222935795f576eaac84c6372beb42b6be7ac795997ff0cb6ab2194c161b24ebd3a7355cc6c71b89c1533438ac19abf3d59af4ab9386c8757e191fa43fa183d5662ef1596d5a8e569f867790c1ab5098e5719b6c1ce66416d8aeb74656d795b562b746044668cfc63dd10b2b93b1c155e4d1f7860ef3244ec7304a70f52dcfa5def12c36234ae89e24afaa2b257cf3bf0c05f277854ef01d163f8ee253bda8e4a693766428557b48ce1c083df7915fbc93a4c837c8d2fbd0c2a6f27e9e85e7ac4b6db0c36234ae4e855563bf1310b88b46632990abda4666e014e98c3365de5a55a8e9e1322a4342f513385c16bd557bc7f4f8ad9e6abc111a4d57428cc19fa3346e742664731ad3748f791d9d6af35e56b5979d71de62aabeb0daf04f5e962b4599cd60b27b46c34990a3c1eaf55d0a336317a85abcae778565c3483c825b6d9aeb45656c282cc6ab3d63c89c1555c6e875e47c974783cd45511f7c5)
(pk 7 31 0x3bd9a3c60abc2a56a9a84d16d70baaf1447e68afbcef47bc88e4666e188e04af61edbe55a03c5541fff2088b486c930262cf5299d6aae271b8ad5e86e282cfa8e870540ae694a8ac695dde668a9ef459ec043f630593d97791f13e7f129ad1c637d44672d555cc5b63f694222afbfebd47809edae170552a2b07cd60bad339aaf2e201ef73)))))))
(br 100
(br 188
(br 126
(pk 0 0 0x0)
(br 162
(pk 4 5 0xef72a1abe54777a380de5ba9b)
(br 102
(pk 6 16 0x2566d79cd61b549e8b559cc9b0ab947b39a2dba9b72b34e53f337ed794730fe44acd8d9863eef)
(pk 9 37 0x3951c8b5a00d6a54471ef0c7f15a2a90936897f7c9e9f6a7a6d86cc55be29a0b32b48ed716e3ea4fdf6d2330cc38282cd4a518ad63fc55828b8c5373d079afd861d6c145e725734daa9620f44ad6691d6c54608ead151fdf8c9b3770ffa4aa9c23bd3dc963eeb7e447739d0472a08de345f35fd93d865995355e8975acb71398d8e628d44a79788e238476b151896e64f9382d2a1f61be5ee1b0548356ea92b24734eb97bc45b8cebdda51546f25eb34368166d688e02e672f7bdccd7143b4a2bdcaf396ccd43794a8cdad72bbd2a77c3831cdaddf2b4cc77d6de8dfadf18ad66a172b7fe4e608d0ab51ccdbccee050092b9a0a92a4aeeb34c6b4ad37d361bcdc30e5e26aa190913846d5128e62171582a957b8f3bea1b61a4b991e7ff9452d8695efe64472992b9a1b59ad365b6dd6baad2e3fd68d566d6a57dc6ad6a57e41f731157b5b865691f07006b648ad7b9d50ad7b2568155abc8aaf583a4aaa33078ac16875fdc58656b51b2555a479b25fbc7ffbc254719ab79445a2f7bc8640bbe55e8945b3cd5aac3198a2db031536d74972d6b8a1ca7779dee6df3bd155a8e6f94f7939))))
(br 196
(pk 9 36 0x1be8e2388e1fab47c543b1c0ad1cb67d6388f0f56429293084a74762851cdf89293590bd122b6380b74b2851e7db6170d48525b6850b8adcf95ae957cbdc36d57db0c06eda3c3e3f63a28b6ff9c64ba0d5fe241cdce3e6d76d9f697b75ae17938c5aa94eb4fa2d65a4e26b93ded16dd950f92ae0767af7e456edb703835e6179bb5dd991e1e253b4eb4bdba1f29a2d65a53f15b70f38dc93f6db3ad2f87bf0c50e0f3b59eb26b116ea0a3cee639f15fce35e845ecea2de93765c2f63a383f47ab01df8888d9be756e8b3ade10e23627019c63cdcb4c79353e9d71aa50bc3ef9697994db759bf38a3bd810b873873d68280c1a8f20b06c7799d516253b5b74bdbadb6bb8aac6fee47f2f7a6da31ef363db0ec8cc8dd2e9f798fdded2e2bd72b076f87f345e8fa6622db85e2b94d48e9b6b8048eab117bb11b76186cf98a9b6e88d0ca8dbea83c16acdf511835815f62515a257ad2cf1887c2e3f5ee1e6bbda3ad)
(br 168
(pk 8 50 0x3549e609b5f6acc06239500e8f44a358e9f6dc7edd7feb4eabf7bb4a959ebd0fb7d448a66af1a6b58aac6e0117115b74ab1c9e6ac34483456a549abd16053f0a0553507f95228c84a142e7538d8e02455a5f3ab34ea3d7da9f5fd9bf89cadd74382ae57121a487d83f7b5a844246a567a2b881f9d115eb74b786433c6c3df4972e6b467306b2ae2ab010b87d7a8766d9073d2af6ea2db63f13ad9a82a370a96a739536e3c894a979982279fde9ab46fc38e54864a918fffa12f95b2519c0f86e5ef09e2572f7b5d56027545a88a51fdfb1450555f01a3c1ee29561a4d0a332163)
(br 176
(pk 8 33 0x6fa7a388e7fab08f288ed6c1f1374ac1e55a285823f1fb419143ec63953ffa72811fd474b98c1fd1d1fca1f36b75f63f5fac308f7ee53db54bf48c72a39463951efe11f964c36093cae67536a388d3d047e5872a58353ac3146fa239fafe70a5cc44e8b64214711efcf6e5856911e54e59b6d85deed70548a019891c09f41611eb9365326c972a69ad7c311d2b24954f22a6d2bee3ebdefed35a23de4a2bc9448fc5f6f74f46053f6936cfb2a318af72576e31a245a3a1c870fd1cdb7d4690e477bfda7c4762709f72a45d26913b3d1e11ce854d20a9cd7f02a45b797388944e75a5e8b6d8a582a9f5943e1addf88ec6e5ef)
(br 126
(pk 0 0 0x0)
(br 184
(br 212
(pk 7 30 0x15a9b6a88b3c4ebc91c5ea7d64fd796fe697eadd25695ab35a9d6d4f8aa9fe8485536eb0634d6916db5db75585d363713a1c16bcb94b29b4fe68051e288e028b7f5ff1fa5db6d70ba6c4436e549af2c62ad1c47e55798965f42e9b4515b076a8886dcc152891c62474384a2f380bcdae17bc6d53e9ef3c474f056fd9ae5ef)
(br 236
(pk 8 28 0x22d97babd7f07b6f5aab165ef5a430788b6ec4ad9f2b45c6e9b055ca27438876f1adf1707d688df6a56915b0dcacf4da7c4d8bb6e152b702a48f7ad3945cd069b21b02176da5c1eab8a42ee8ddae874da7c1572df812c22375af77da7db6bf2185d5714150149728dc462743be93c0e62e6de4d28a8e2ca380b98cf4772b18bcd1239145b4711ec90e4773bf2c8e68ebce0e5f97e9e22db439197943fb97e8a9739a2da70d9ae5ef)
(pk 9 29 0xbca2a6ebda4163f19a1446ab61afdca0a846b4fa4f334fa8e66b4acb3dca4f11b0c15ef10d685c7e374d83292020bab42a8f159f59ebcdfd56d743b949e5e7bd15bad2fdccf24a3acb7446334db949e8a0ab19cc8acd566f7110db0cb2d70ba4c4404c3cd117fed8e2a9c6acdee0c88b48a590911ee8669e0deddab5a453ef365b8f19edca0b55a1466d2fea4c468be7beeb5d3621635a56e0527917df5a592c59477311d8c7b23f79463bf753d0a8c727d4598815d2fb0282cc2ddee3cefb07f5abf7bb48dd362f38322743b543fef668d841c6dbb796f92f43a6c157290912f8e5fd179d9e476690556ea88e4b06581482f7823ba8b79d2c56c50ffbdb41ca3b999a8b24ad1259a6df76b5de0db9e967f4814dad36425af3599de47493bc7e474f4fa937e97b9536c7fab35963063473eb4b9bfa3f6d8e445ae1711f94d23f2fd1fbcef1b11fec87f70099a6c6933ad11ef2568553c693dc0b5eb5b74398dba43f79cf0f4d)))
(br 166
(pk 8 33 0x156e5156535c53c1a7560e43ff4833e8eb24460ffca3f06a29ca40ac672c9808e5799d1ffe528d1dee1b1e761a5cf6381d1d0e70bc246d79f441c34f6b6f34f82adb4bb0dae13ca808c322274bb74043920e7da7d4918e1d3ed721c2a2dca91f88062ce074393c8e0ab6ca62dc7a7d2a976b80b0908fc0ec6741eb8b2287769c51fca729463ced3de2fd1e6c3d03df1359d47929ca65b2e89e75ca0f55b4f7d159)
(br 186
(pk 7 27 0x1ff1fbd83db73eac9c61ce1417bc8b2afb45bdd44959b72b7c6607a4c7e954db94d77bb6e6b114fef8452bba4a825854ac55fd9e624f778110b7f36b5799d4bb489fc52acf3b5f662d3dedd6b85d560254b2d33e8352e28d0a331e738d14db958ce3)
(br 171
(pk 2 1 0xdf59)
(br 216
(pk 8 23 0x15a3320c45ad234d82ae543b552a1372b1499cd1af5a9b4382a9572b55bf7e924321df1c8355e2b37d0d4ae1211a0d26b28766a388e9e23a57bc9508d86a35a4f60e92d56790d0ee50ffbfdc9277b071f8ad2a9b12d3c9b20505c2978168917849dea726d9a4729bbc4b6d22fac8599dfaa5145617c86518aaab48c2972a20574becf059b4b14d29de31db7e2b566fe90caabc877caa7aad1eaf43a14518cd36bcb943372a3b1ce9df7f)
(br 220
(pk 7 23 0x30eb58152dc849c69571b2e505bd66a2da3305b1c550cca2ef66d68daade511f88e286542aa566c41df62aa5b9cb6e464382aef2b6b34519b457e95bc24acf4b3ecaa56a7de99a95922555a5b57fea22cc54a770930be4f3366f744a8db5add77e182d8e2fd25b945549c1c474aea811cad972b075ea1af277b1cebc6a3fc85f)
(br 161
(pk 9 29 0x3df7cdab28b357c1555a55cad55166bbcad473bdc656a0e66bead2d864be6fd8a8bd56bddfdf68ac79df259e354b318ddef54d67bfa3ca6dcac76f8fc8e11feac377b4b60f5a08fbd072fd5b442df791d8d563ff5a4766a4998c72a2397b5a95102bfa92ef7bf8d7e9f62395a041e0b77952d9be35147a5440ae97d17cc65501911ddff52360e4ac95129ca671853ef08a3b1b4b78c3354b41871bf7d5a5bed7eb1dfd5eb95bef18cc8e95431095a56a3b377cdf977295b3677ab689c623a1bfa51633bd5a17218815d2f83d9aa28f2a9be12ddead4a954cd494347bfa8308e2df788a0dd9a5dca9b6a32c711c6daddf4bd8615adad6f71fcc6220b314b4bf8491851ef2492efd36e578e2f92a475680d838dfadbd08e8a5e8be56b357fb1fef77794dfd459a8f8dc24551de464bd2c20feadf717097f4fbd2c192b62fb06ab72bbdeebd05be1bdd673aa3fc85f)
(pk 7 27 0x1863880b75eeb22fd87bf45bc6719572a8f78668ebc85fb948e02bcb6b75e3515ef7a1ce8070a3dfa6e1e942ef79d61a8b95ae0ab1c12f9d8738d861792ae1117d80b74accdd7ab67584b4f7d84fb6234f82a718f2d74a809f87a23a562c877ee5ef6351fe21a17caddf08cad2b7dd87655f26456af33bbe0b82b3622418df9d3f2f2861bf797b63a6ce35fd8623e2e5cd)))))))))))))
(br 92
(br 196
(br 120
(pk 0 0 0x0)
(br 130
(pk 6 17 0xd2e4b06bb56e474a9becfde77e6a6f8b3c3e0580b3dc4ce1755d2a9b66c512628d88e86f7)
(br 170
(pk 9 43 0xaca157f2da2cd52e27799890abe8eff88fbe2aa8f1e11d05068f27b309081c708e8410701c84adc951cdd9e9f46fc42316356125d38b11c43e931bb52fdadd732ea2c44c5649c39a39f99ebfb7d3e23f859e9465aaa0507f90770be3f9ce5d6f8de1f8b52423c989987085e25139ecba336a439a3a109f1daabff156e82b7d7a934587e140697068e28ecf6d3068ddaa228f8a8d01bf08cd93b571368eb254a5cdeaaafc2d2adb7b85c564f6bb46230adf8be714d60e22233acc2a9a82dfacb489e17e7f0527bc2fabec06c23733be7566bfc3905678fd17d5b9a82d4a036920acafe977101470c28e8aa659077e37e6af331691cd1d7f0f88fb4c1bb9a1d3d3d2b78a176f02f1cf9f7c39b09d4457f0d9d6d7313d91cbf277da7b2af92ffdd57ef3bd0f2b89b26c8a742f024eaa50fb3d59afc795fdf23302cfc359b8f4febb1d1446a17d4b9144217a49b02c4d4529e2405cdad9364d93c896dee7dfb1ae6a932d9bd12c40b43b6379aca69668d110bbdd6526041e7219b7ca2a7461e65b621f755c2ac998231893dfeb24c0ca822d68eef2c81b364deba7cde6a1731306570cdefa3ad)
(br 178
(pk 9 25 0x218aafcaa6d17c3ee56fb4b888a6dfbe6b1c9ebb19905bacf354d8f9530127d4235509f7414f7931071b74d7627ee9c7ca0de2b9d0755266b2ed3ce3e5696fa6c196e9f4c56da305c887bf2f13aa816c9ac3ee9eab74e5151bccfad77fcc5a360c464cae6f5f9cc616d92f2b809bda46a734afba6c3fe505b46187dd2f9a10ade82db2d86c1f0f7bb5cfa8ce74b32a4acdc5ad0c32a7f0e63f2124f68df601ef9c43cc28b72dfacb48e7ee72cae6092ccd541de171107bb310f81a935aa623062c04810ef76031387700826598849bdf8bf2cc144a83b5183405f2bf89d2cdca03c0a2272c6882d95549e62c757c1ea501b8b08849c53d761bfb167dc16cf52aaa0346aec03c67a7195e1ccf59714b99c822b3ab5d3d7d80c628720e71a5c8d92fb694580d8654089b80dbce70f4eb0bd4a0f6bbdc3e8b3db94c2b3e6cdef)
(br 168
(pk 8 31 0xef6fbc233870fbdd2e62d2e677c6827f7bcc661f73929ea4d577142abe2aafe93559bed8ee51bc44e3de10b27fbca567f67f7349772deb7e573bded2a7783527d9ef873bf46438124bd80ffbd3da4169d15895eee6de779b83cf7ca9de9352b152617428cc855772df8afcab092a14d3c210b07904072a4ae9639a62d9254948a623f639ce7b92813490886548b74dd1735d173cbd95ccf10b265d0bd93ae8c957b9d440a228a41a752bafec0add56627e0ed439cd69ff1b5f35caefad)
(br 166
(br 135
(pk 8 28 0x4e8f8abdf9247fde5fafe95aefb277c53fea57d61f9d07d9cd35fd338832f3f102c41efcfef7889eb1bc7da91e0b1bfbfa6c21fcb259abbbcbce935141f920f8174be30afdfebb339c40ba68df3ae2416fc92830165e7439ce934a633456971e9b1ff761df6584de9d33ba6e2bfd2c14efd577796517df55a67451161bd1aa3e6c37883a1007b3a599c3e27454d8d8b32484afafd1564ed499fd499ae4d20ccee26d4b7612fef445ec0b21cdeab87ac1dde6d117faefd4c93fb0534dc7f9c67496eaba6cedb15096f440a3cfbe06c7dfd2b5df6493e3338ded562a7f66cbbbd10286404bc4c56cf613c2c92b5574267ff4bf3ce9b248f57bf5)
(pk 8 30 0x66498845198614fa3e984466cd76201ff81726c9afa46dd90d9666e54feb505342228b0bcde3fb208aecd98966959e3c9afa49b30ca80a78d52ace5faf6744e90b250e8eb4954dd5d0edf7116d2a8d7138da338ca63bd927ede7b051b2a00eeb459ff6a46b3b4635adc17fbb090e3e4a9290e0f05834455bc5248c1276547eb068d1fcd5ee7ff899fa585a37d21c3e4e7509f62c3ae3ea7cb6d1a29d5c5ec0f1aca99d14eae32e33a1f7c1dcc11f6cbdc1ec2453f45d8b058352aaf89dae13ef9d5a36a445a52e7b3f1e1871721c09c403636fd053a9ab468f7b6dbdd0e1f45a54dc20e60dc6e29f6db7427ae8261c375b087966090efba173511271c72ed49d4c443b89dceafaaf5a93f84fa5bc95ab82eb7f1f3ef))
(br 218
(pk 8 32 0x2550e8521208828a8e4738d7f21222db014adfb067b38565aa3f3c8dc9e77fba6dca4a8aa8a02e55fddf5ad4474788fde23c29edaa370b80aae23ca88f3645437bb959aad9d1a8d53dc515d330b38d720c56c0acd63a75a6b514a67b70930b8ff45971ef311dc56d20f0ba4c850a9b55dca954e90d9aadfb165de7bd694e102afe9374c8a9c6ef7bf2b5219caf771502955bb2ba0a3ced2d7a33)
(br 176
(pk 8 28 0x77815f1474593ec5515dec277f8c046e936fc3e9b697289bc1c0484a7ad30772cae31d3d5bee23d1d5af74ae8623b95ee8a2feb53cbb95e482afc7074f77a35ba029277dfa6c3e8a4b747df2548247c0a2ca553d574d87dca9295fec43a38a68f6d85c05847ed28ad73da55f62563c478bde45373bd3ceff7729f67df2cae155ef5b59895dde3f31e27187c043dfbd3efd2a9b56a2ea88b5a220b11f5a3e56e389bad3eaae2bf711f5baa24dad4f5fcf6e57fc4e876fbbcc2e3fd)
(pk 9 41 0xd2c8f21cfa9b07b1d2e62173549e84ea72fd8acd58a0b49999bcb6dd11690534f47bcec88794fa41abbdddf2b984830ffc62b321fc6c2274722e6ef81295aaa0f059f5bb143f23f7acbfa01c9e674aab52bac5649c6cf5d8328be1a51c470223ee88e168b6aa2fa94c4cc45a36db5c2e453c653877d647ef2781e3ff722a11a51ffa674daaefb72b34abb34871fa2f2846f57f6fbbcb2361fa7cae35e3d7f15a4d78ccecf52808da49617d9ac6242442e5fee94e29a42c9d01c734ea9ca42e995cd3ee12616c974a67d72e8c61cd77d68f860c4e857f0b9885ed77dabe9edb20a6de67b3ed5d14ce871f88f35c6ee9824fa25d35a95fd2cdbbca41afc47ea92ba7f7887ef022bfdf814ef6123895cff377c4186e741b037ef2d33be3cd653199890a1536abb977c8f7ec1ac55fd6933a579271aed8e9506517f8823d3e571f8df95f94f671b1f88091d2aad06ccd15f619d66c0a615faec05a3dbaf7df11f89bd65cabf98479da5a5562a95d9e4f33c9065e343)))))))))
(br 188
(br 126
(pk 6 31 0x59728fd39ca6a51fd26894060b7b85c29fba7bea8fad7f47e6b95a175fd082cea24d68fa2981c26bfae5299989c6e628769714d984c6cd7791657)
(br 166
(pk 8 32 0x471862be5252e9b6d8ac4745ad2b65401472256a75366f09aa21f4bb7c44075c2e56fb88e4e31870c3bec35d88c56a2db6ba485d5eaf93d2e9b4af1478a6928f1e4b6adc4a7087f0d38f846fdf17f9830e4e597545bcc0d594711d887e614689516af7ba2b0c46db6b85c47374931d49b4830078a928be0d870fcfe17182dfe2253c2b6757b8fd56e8d79a7c3f471bcdc01f995d116cb9c06a3e905d49a534688392834fce16f98c5d048dc4f0e62d29e03e29151c7c2e9fa4d6a55ec7299ce1f1b8ee6369f913ec65c01d55d98cdef963bdd14a69f1fcc10f98565a68a57bd79)
(br 136
(pk 8 38 0xef4d8455a8a31fc4a9f35e3da6b1d7641c366b1affd5a274bbe795641662176d89406a542beb3f15aed2e3324bc95ebe5e135d4cd6272a55f63a3d368b4f9bd5a84dfa8f394fe0a719dfa40dd6bbd057cb1d5f8637df2cf35882b4ce71fc4a70911a7bfe8fe5396ed5e93313aa6da416c31ca841ec34da4cea3fb3c16d2afad66998dfe51f1b611efa1335de449b2166b1c7e8f709e52ff1f08d1334aa7183ed2ef4420df37ef4d35432f18ad42e5f908e48dfb27fa6abfa49bf5c1c2b50918aca96b15219041e7f79419154e32a32d35f2f1b0741ce5511cb0a86ec850182ce34b94c7e62f9692cb962ca7353bea21f20eaf5db534e1c5)
(pk 8 29 0x22a38228e87615ebc6c36e9be2acafe4227028f314aa493cc6f94db6dae177b88dca2548d44c2e557b4b8b7cc61f01cd779de66c53680bbcee227ce67bf3517d5ef1a4c7e333bc63476f45916152a30814921dd3d93ccd77ef8af8328beb154d2fb1a48d9c6742bec48e9529a2fbcf64292d4eff7bc89b1b692be6db17fdae334d9ae296dee1aa6c2c56691b2085d4a19c5dd1ef171cd79f36e540bd2630b111a4d5dbfa3fa4beda4d65bffad2fb6cf75f68166f6fa86dae9f67e68c51dcaefad))))
(br 220
(br 136
(pk 8 27 0x3077db5412c945f3ce216f1fabc1b7f61c8b9a1071749cbc42da4d7dfc9f683d6610a1c828be425d35dfba4afef978dc24e52aa2b517f6a112fd692dc921aff6e9519102906e98f3b4b7f4e3fa8cc34bb20f52b48fc419e75fd7ffe097fcc55a9d53955e76f825b22fa12ddf938c86faba77a35298fc5319aae84536f7d63ce71a0a21e920d169e7f52435274ba0a1b4f6e895f28acd1b9bd0e8b57bbd8cf70d9d5ff7da2d056d82da4b66a1f7c98d144e41578ddc5baef43e182bce5b56e8b5fdb6cd52a5cc60b423e8a7df2abc83b52d2e2bd19b46626f9b3dc56e1bdd9aaba12ed7fab37d51794d522bd19d1)
(br 126
(pk 7 30 0x2481e8db2e6f95fd5b9f5eb9640d16252c8ba1ad2b695ca9f1f8ffb95eea542c72990a1f6b508928fadd72995a92166bfd8fb4ac72ee2b5421ade53ad9330ceae613189c6ed20fe6bbcc50ee29b)
(br 176
(pk 8 32 0x1d34774d1c0beae122b47c54a9f564e169229fb8a5db6d70baaea2bcbe4e77b88cf64f11c304fd5ebcaae75799c20d13bc273b8b521fb84a393e3e45374bbe545cda4a6597b1ce57bc4af7dfcabcdb949b0da55dce6de6db72982030b03ee60f9ce6e149bd5109f88d255e49816dc6ecda38e7f247c50b91a8a477d4f805889fa430d0fca2df56e86d15a406db8466d248f2aefad)
(br 96
(pk 9 33 0x7bd6a550e19a39ee430faaa0f159069bcd3486765ff0baae271ba552e9b07a1dca0b25734d28f149d5695b9b5e2beb5af5a2520d842e9d39d16271f8dcdb7b812b62abe9b4388aae954791dcc473dc2e02bdad38d2b17c568fb34239545f5e9cce33a68e56a1d29248e95ef26c33a3c44a895d2d9b5a5fa419d51bfad4b095b2692b24ad6d4f5c7ea2c9155e8ee2e6fab1d2e2aa6c8623635e43315a9772fc87cbf559b888ec6efbb08b491d9a8a37f79ccca81f73636138c2231a38c60b6f3e6559a30f7b888a3e05864adf96695b8ee25699a56cb97a631ab5decd07f940cc69c72439b36b493de56de9c6958bebc8abb1bbfea39a548d6c30af25e5bfbdca9e046b40385c7d768a231147d2e8b52abc0b94c6639cd5e19c5472b7357911f899b449e367787d26aba548a8e6307ccc853623c3)
(br 192
(pk 8 35 0xfaa3cb722a6eb5ca56a6c888cea3742a547f7f44a275d9073ea28b35a41817df59bd5772a145f51491b63b6e026143bddc4c7ae0df78635b9af936e31454a9f5de77d495c31891654f7cd6122cff18810fc1ede57cb81b7d9bad13b95aae2ef07d1c958731884ad020b29abd836dd26374ba6deeabb952a63716a89d8e8722ab51d9a66da0aeb55e71bfec715f5a3e0322a17218219b0fbe7ad199c6fadff0f2b694ad73be52edb2b6551e028ad5493189d0e2aac14af7abe4bf101b8a3ec71f888de778c2de4a76879ad106e71fd783f4a0fc9a6dc51dcd79)
(pk 9 33 0x18c7d682d7f6d2b7fe05f2a1ce9a1d1c4e9f11779536ca0b5a6d45f4988bf5baabb2b48df5b4d0b8085dad2d8dd36d37dd576189d0e8a8f1642d0569aacd868774d5547229151fbc47a57315ba5366b016391c832bcebfcb6870872b4722d690da69988b5a79c0b30b2b7faef11be88e45ef631be0bedfdadcd1f229cc047ebf8dd2a15ad656b08342e56eba3dcda5574538eca944e872bd2a1fef22cb749318b35a36cae688ac207eb559b6a5d5e92873190ebe11a85b55eaba94add28be620b0685dff318889d0eefc32b797e42544b85b98942f5aa3fc738be35eb5ce2cd6e195b5f154adbf8b35a454adbb952dfe44e870fd2bde632fdbd15a006175a166b4ad2b0b8085895efae71b48dcc55761a3d4ae6e531a5b89c7dde8736e82aeca74f5a5bbce579d7f96c8663cd6a57f4f0b292c352d695ab216bfa95862b55c04cce6fea5defae6d1f81f146e35a3bbc21472711e8917948b2dc2b77c395bb711d8cadcd1f15a114b77fca611c35fdee8bae275d9c62311957b49898c7c6f56a39b5b6cd4aa1e6d7a3677f1))))))
(br 204
(br 136
(pk 9 38 0x1cb9e4765ff49895ee21851efcaff904fccce345f064b325e3394ac9b1f86c83a99cb2e42cf90a2ec71cbbe971fa94a6c7679adfd0d9074f3790c27ab82be5678f8a50dec8af97e5a40f2aa1b331fa6d3e4f21b4885d36390d261fe5ad10be6fcea4ded856fba3c7f0a4f6a55d88ab9574f39c56f316dbcd4a91fafdeeafb3d8ed29f1b9042f658c497b8676436bd57ca66f9f9eff22be538c790fe6cf7173790c3ebf3520e8f6931c3b465f98c6fde15a466d57d8e4194d77643e8bef1ba60ca1c1ecf7ca24c5b64f6926d8f34212dc2885bef933493abedb6f33ebeb6a3208461b9f83d2ef737d4caac794bfd23c6a6e3fd7c6bfb4c1c47a58d2c8cd7c24bb586f266a93c6d8e210dbeeec3c86e825d49a1d1a6b5fff3ca21bf378de47f2a8b1cc155d67bc636a917eed4e1bd0b1347360be6f1)
(pk 9 33 0x473530c5fe92d3111f06b7d860d47785a5a5ba670a2d1e63c7355d93d363f876f4ab6c47ab85deed77c88c59950d788b2b4c7e3c988a5a5ba4805b61d86e9b4b38505458accffdd2e1fa55a55ff21b8f8593f71186be1c8e4f631f202daaf2d9f452c7de28f6dc377a1bb4b5da2cc42563415a5ee3c8d63ebe07fdfc77fde01a8e616d8fe9c28e0d6d8f93d4ad70bbdc463f7ca561d0c22d8f7e8dca11e6819a130c0d855d9f48642c90b8fc3cba42813ec5e75887548d8b6dc26b6c93ca9f3ae8cc4594de1ca8c52ad45f94dd3208a5ab352ebb9442664f6790d7adb6dcda85317dabc8ed563808423f86360880c6cc7974c56cf4f8a5bc2accd682b1e3c96ff2c30142abd7e6d311991843647ea50bd3e7b30406fa93c8629a756d88a5cb23653b1fe9307b3d8e92625b51cd0c18fa3fc65b5d86ceadb20b1df52793af9230695f4adb9abecfa02c3f70cc46cdd2efad))
(br 212
(br 176
(pk 9 35 0x8efa2263385fd42d5cc53e9b1b8aa8708f5757d7e1b11e5c562a8974747abcea738dcc6afbfbc564bf9b38416de19e8e8b2151385575f89dcc088e1cd1efd267388f651a37babfe0311e5c3d07a6d0e7ed51ba8f797c81b9f578dc86f31101458fdaab28f4daaebcc53db4a55b6176b88c273784faae6e21b5d93fb622dd318c67d8d39c45731f017c914ab0edba5ceaabbccdd3aa2c44b6f37d46e8a275f86d1c5fb9914de8e637cb5588e6b2d52ff8efb49ec23be9edaedd0da5c559505511e2c0715f2d2297f618cdc8f4462ddbcf7b941160e16d5014ba955557c7e8a535fb49ba8639f0915559be42239ff4ad3a4d919372a171b5887e3948cda5577ae2cc502c47366ea385595255af76d5694e8d8d6faefad39544367d9ad2685690f8327198c4e7578d7692569c794e537422108178915b1c794aa77c39a4ef8ae5bf08dc4352d8ff49ac1c7e7198df61e951929fe657)
(br 168
(pk 8 28 0x451ff46b6e1ed909e0f01b3dcccc4a413e8da63357dee90ccbfd29d6a88c1e4f49c795e7e451aec90ca8479b5a4ab8d4adf7298d0ee2399b7399e43e00ee0738de16f45b982c2e9348b73a95b746abc8bfb72a2c3873d2234b73052efb2a4a6dd798fd143c738fcaa1faea23efcdc8725716687ecaf78461166952d3d29dc526832c1c7e3343b757641d59d91148ddec1c67ca72c5f354e3a58f3bee49ca1ca67aa4be8bedd2a866fb0f54aaf1ff8c23fe82314aba166b947c8b7e728fd9ae3127bd9a9358e57)
(br 166
(br 179
(pk 7 25 0x11c0879bf82f8e1c8e7b21f549ef3ef510de8b473700c291e6623819087fc3d08851cc4467380bbeb400f7c3938fed695a7e91e6c7c5f9de4f01fdec30e334988a48fa89698fd0a374dbaf824202f5a55c57adf6a4e3)
(pk 9 33 0x423e8569ad13b5ac2372b66db602aba557a6338d1eafb7c5fcab4abfbcd295270bf3c9763d162b11f785d833146a54954f2549e1e6fd7c18c349fdf5e1f9d257a60379a4c850ad2334da961d7918c936124f06fac1f49a994e75012118d1e5b2bebf0657625f31809d4b612fff4673aad4d8fc1fdf06b787d6f2fe4c79c2f3cb72758ca73db1fe0c9da0d8934b7d57569142c6f853da3c386fc05e6853b4168afeb12b64cbfef6b24d49222ffa6fe83de358ab4b08c93a63f4a13a29141f437e9b10e3fd26cf0107f7cf62236faaf579470ef9542b48cd4a42186489d157adf4756a0aa3c245fa3aaedb1e7513d93d5a00a3a546e7b516906bc223ef6d2d90be2961eea49507c9dbf4280a395742779588c474ad6802bf475e466fed29a6895a23f79bd45f58a25b96d14472ffbd26c207ff456bcce92b4a56a188d45f55e86c85f1e739cfc43f7a553ccf0fcdb7f7436b6cdf8730a5449874a984b4b384fa43c68f37e236fd1edf6a4deb6d3de0c8acc50a3355c8430c93d6df5e4e13e9cea3fc36feaf4bfe98f396c197d4f68e3ed1217c52c3d4df1))
(pk 9 30 0x4f2380734e507fc2579ef7f55a710dab7341ee2d6a5456c54dafd4dcaaab886c6def231df7e4342908555e51c66cd639d03254b4f5fd6969352dd7fa17cef007bc8df48acd47bc633136c7649ee23d17fdf7a1774514555fa2c1912b95f6923358d0ee87ad569b2b8cd22c17dee54db68f3b4b2753cb60efbf8a275546fadf6ac541f3b2536319f915082daa0d1e72abea4f21f093e81fbdeaf7660f16cdc7920dfb750a3366a3c8536e5233be5485f5e8a587b0ed2063d266dd01a27d1ba1e29851ea547310051cfc9e23cdb6c2eabb6e22e55e5ae2388b0e25f0dd1c8fb37fde0d7151d091477de53ec79a21efcef6342a6cb4d1e42e56e918c5367539d0a2567a7d5e7d1092cc3642feb698b5c628e1fed96db703736cf316d80b4918a4291c1e8d7fd36934b69357b5f7426ccdb73080d9fae1610b0e6bbeb4599f16eb46fcf20e4f5294e42d5d5e4ddf9a57fde6ef29cb0f2b8f847779049ecd9d3bc8c5551fe42f8c72b9446c9d5b3db543d3e8a5b4bc6e3))))
(br 178
(pk 0 0 0x0)
(br 166
(br 72
(pk 0 0 0x0)
(br 104
(pk 0 0 0x0)
(br 228
(br 130
(pk 0 0 0x0)
(br 135
(pk 9 25 0x2b7fa272205e1aec3e56c28dc7089d893e27f08f3ac81714616bd37fcbad28be5349ac888351f0e23c34618abf3fa7ee9a4f793a67b15693b14271fa49efbc8ab2ad6790dded4652f83d302c3eef111ad94de1c14ab8feb5ef528bb5b9d1e70b60d9dc30fd5b66b32b4c343a2859d3ef0a3237a0e3ddd9d5263ce53b69aaad43a29bfde205fa8d455cc587bd7f9076969b3d9572afde874daff3c9b5390e84b279c27a53a83fb0c57d5f4456abb6187cc47e3342ab46e7d691adec77c90bca71e73e8dd76c3596d2b5bd264937c3bea044a8c557fbbeb23095763afdac93e97efab54fee1ad9be5bd2cc7738f3b49ef8ba605551fa3d575685e275adbd2637be87d6fe205d910cd8fa4e7b369c659816a7117c7fbc45f51b0cf935840dd5097e299fe361ab5377a2aec20fb1fe336957d64d5bcef3f0d4fe1bf780c51674b2ff482c7ee2893507e28de4f25361c233691f5f800e970b8484ffd35cf1e7696f0bfe336f0ffc382cc41a0f2ee79ce897f4660242fa779f8a736491b33ef43fe317df5630af9fb53be282f22e2187bd6c429fa28f3bea935eb4df97b5a119bdd)
(pk 8 34 0x314a84524fa03b23b8f2366d6f34f9bd3fc6b573a98b6c4acf33d84424aa6c1e385becbea3f86c9bc31151fe74c3251648cb3d71ad28592a047d188fc52757e592cba67d752d369e164ad292bbf44ad505c093ae70d89f9f7a30d257a1e3f1aef607be50d9d1926a54360b497d4d537bb5aafb7d1ee2713d93cd5057cb487d64c26086a7e0d0b8ee30c7cc257c3ee98c3c4ee4eef8ba9f6a59f0824df0fb0c9ed51fa935e11b81165c6e204976342eb05c56e1cd6304c3679adf9eda65463a313bc7cd57ef06145b1c366a38cbf1f5e86d3efa97e9e8d1fcea17b24eba61faf8d42c17fb81bc61da7bceff34783d26ab8cd0a429b63)))
(pk 0 0 0x0))))
(br 228
(br 126
(pk 6 20 0x61c28aa198f766f4c752a7bccb2a66b9f974eadd4f9f5cacdad0c3ad42dd38c951b96573dcadbf4af2495e6cc263)
(br 176
(pk 8 34 0x7d144336853c5561a7daa5d1f57d8edb29ab31fb490d0a024d80a7c87142ace89efa05fb8559523d6957ff95bca23f78452aba6fa9095668f474a93dca9b7f78831ef8a7147bc8acc04dbe3de2cf7fce8f298f241490ba14861bf8a3b490a55ca9b7f61c71c307fde77caa3d45c53c3bd2b7e55fb2b6bee56fa4987e40f26e53fb904fa9efcb14c4372222d890df843e50d91f572efbf890ae51fb0c3e7198a7959fccae356b76e4ae10aa72bd5da4fafe8fdb74db948e026163)
(br 168
(pk 7 26 0x1eedd0abe617c5b68ffbc6e17498cd0b7e21fbf1cf6afb7d572130b0dca434b70dadd854f83ec4ff9583c8afa3f4982c638eef10dbb9b5ae24e86d614f96dcc87b5a57d0dee2552afdc47bef952f5ca49ae55dc539788cd3df96ec55e4b353d29d1483af50d17ffa8f566228fe1883e32b3bf3377e57)
(br 167
(pk 6 25 0x1c65fbde424061e74823cdf85cf6c749909894c868519af21be932b8f2413e809ed7961f4ddf574a88b2bf2915ca02c7474d827a9ef9858e9dcd69)
(pk 9 32 0xef19a87657aef43cae31c591794a96e1206d9a829051f2b90ccce531b35def74f10eb33371c95db4ad7bbbf0cc36f1cb2bab6fcb3e30fafdcaec30dab44e9eb02952d59cb73d984e12cd21ab338d1ebb510deea59b3fa65b6dc5340ffbd8629642482174990aaee5428cc877e452289cccb6dd61a39be0db0cc6177bafc9e4155dcaa533490d24caa6d9a25b9deda5b63b74377a43ad1151dbefa77de67421fbc1ff79894c6df69321494b755dca33bf06682a51b8334b72130a96292a4c1acf566b28f7f4da49415f517c7e9e96d868e9b20a26c820f28c5018fd9edb42c7a7c330b6ddcbae3a6da470202db71b01893ebfe23e38c7dddf5a439de020b4b78ad72722872a0c5473bc34166457293daefa9b63bfac61cf659e0b7d9eb069c65307b7cc68b9a228dde4ad59179c1949abb30b3d8e8a45476693d7904f3f23dff7979df11c47efc3dd0f745cd55d09efcabd2788afcc443362cf2c39d3df45f2b5ae6f6d9074f85d8edf01905f656fbbfe636ee19efdf2b8f801ad3751cadcd11d5b0517f5acd23c7a2f88e4e4595ccd56a78f8028e5fc56b8fc2e4f4db361db7036c695c9edf61f7beaf1e9)))))
(pk 7 23 0x472763449ad8e924378dbed71983e02dfcd278f6e9f16966b91c669b2dbc77e668619d5fbc7de337c7a43f15fde2b29d40a5b1f78d249e9b8be43dd11c47dd77b53bc89add983c825b6ee93bf8b4b0baae3342a6d2a78d379a26c7e486a36da2bedd4ab5594d87a5b66af5a5fd48714eff7)))))))))
(br 188
(br 52
(br 126
(pk 6 32 0x24d6a28082ceaf9ec94d1e9f37abc7e1f23fd9ad3a94cde0e75af63f9e733714f5a44e87311b814bf9ad60e3743b4b895e7bd6ea6d9a53a573099bde637f455)
(br 174
(pk 9 30 0x4388723dcd1c460d7c8fc738acf7ba188fca929d6e82afa8011e48e7eaf452e89dcaa20ab98e7f21cc348f2e2737472a4a6db5788f3e0ab9a4b954ab26f7cea487f73eb0313e8fa470a3d9645919520b02bee9e80d3a8aa51b8368e6f7cb1ef0e54743aab347377b353b5a43809323b88bca9b694587a9351233524b4e94e45e0ef91986e571894e95f0c57c8b3f1851dd37d5cc557f437e33bc7ead13ca386f995c55b16ea1d5ae6353decd155849f56a388ead311cd0e4737f79de55619a68fe1b61caf121e56b2dde2b48e23f78af4756a150ed677fd5253cef7291cdc83212a57330caa659332b95a36d41cccf88675a450b0c35ac4478711c8b4a3d9a0a69fcad669324f61b52fc1934934892692d8384589794cc8b0a9bd530d4ef995d08371faca3defde6b69054f6425264285199de8e77e6997ab79)
(br 129
(pk 7 27 0x388a64f5113a46e9894a62a99bfe2b13d0a872b806ad05c794734153fe2149cae11beaa624cae2356d94fbe5a8a64f35011dd0e43a280bfe3b99b0765984f65b6e8b8f995d4e276575683c6cc763778c677714786ebaa26b4bf79dea73bd822d9391ed4ef255293e2e914711e4c370223818ac871ba111e6c1519a155ae6f7)
(br 119
(pk 4 11 0x7bca98c8854de6123aace66a4af5a8771)
(br 179
(pk 8 25 0x21b36b44eef2aa5d1fb895a848643b795ba6572573bd1c8a7b9fd6b51df5ab66689c8c168977fd42f2daaa43459857aaf5e466793353e2755a142f4591d056e96cc2bcab54c43f791d4e05cd6b404ad61115e82cbce929c8e45337b2743ccd56ca80425a353eff98d69563f7b8883c2ea24fd4d0135b52d20d56e5323974ea274ba57bdcc5e7bd166aa2974980a3da48f471df8f9a4f118049fef734bd2461330ce144e956310a698a9539b36b50ee295cc6eff9)
(pk 9 37 0x71ef352163bc6af690d828d1d8c86cb38cae23de55a023ab7095f0def019ecea53499095eef4711c1b0a73808a3a15769f017d6036e835c5d9b18adcc1e6677e5bfa2a6f7b1c56031990827c390b9d59ce7b0ba14a69309def29a7a4c85f5b2f8989f88f4a0cd8c9c11e7fbc2e8757886e17f4ef3f74cc68521d218808c71f89ca69e8e85217374f0c9d6f0589f5acd5e584ef66fc83bc2a5355915015e4c78a4cf64285199868e9ecd4a9540fcbcae9bbc26e8fe7555b1cc7a938859c6bc3f275544653ef459dee17cb15e088dc55f586c0596cf1f8ac84abc83059aa57716e94d7931e93da4c850a331ba6371a2ef5794f34dd6694cd5de230dd69de8e959725723ab583779decdbc855a14470292a2c23f4586db62baf88fde3311d0b8aa6974f6bca3c1556b98635aef6f29c95d7937ab45cef23b52b7e52b141f82f2e0fad67a1c445627a1fbc3630b19a95ade77955c52a77de4a7f7))))))
(br 166
(br 130
(pk 0 0 0x0)
(br 137
(pk 9 28 0x3fe97248e36f9ddff4ba7d84ab2725dff9791fca045751e7189d7f9df7e9565d03c4dc7f0fa2cc1590c1d1903bd5ad9abe4a6c6597187c1f38c0713e23b23f7ff94bfcbb60ec915c64c81a38cfd15e15d0fc93651e53471cf9e1dfa1dd3a1e62c238894ee9357a01d8307749b2bd32f75815745982896ac2ebc2de1a1dcdcc4124e9b77c8a3f45814be1ccf004796f20ceadf57d56230553ef7359dc41c585f48c469fdaadc1a8f595b4eaed2f31a4d785bf57f95247f1a225dbfe1478fc29b3e4780e2316c5e0131d541faa52e7ace1555961bc4dd5519d6da6f739c3eb2185bdb6d1b7d255689d28b7294c71b88aad9012ab3f0fb7abc3ff74594ce738f287e041e704ef9243e1e340d4c7b0b94ea8d012041e3fe029ee56f83dbce3e26e3f94ce70facf99be5d7ce412a49e3725fba22250dda43e97cfa2c4fc7116dd6d0207c507e4f5f438c7d2c48baf1bcea9f45aff2a55f1bb1dce0fc01ead3e4f7cede6a6e86a34ba87b28e95)
(pk 8 31 0x4fc50f80b1b0a4c0d0fa107e3d962bd8ccc63d2c70d80488fc3587c04475e9e27bd957c455d7a3c077c6a37b183c853f6536374fc2314da1f8165a6f951d2a971585dee0aa88db015596e247f4bd4426914926ebde8c3ef9d2adf2ed6c5b355274645428a6b52d6384fea20392ba592a3fb7eb7d45a9d74268dae2bf32cb08459d1593d2e8497950fb1043a34f1fb4b57a9516bd79b94f6a2616fd55b491cc52adf4311d2ab2fab511d2ad1b2e7c956b9847a17ad)))
(br 60
(br 119
(pk 4 7 0x21c3d9b2b946b444c647)
(br 129
(pk 7 23 0xa70a8666e1bd1478fe87237885b9816ec3ecd38a7918ee93579261745517f51a3f84f1e9f08a785b86f0e46929f527e6efb460aa1f7e0ac5484b88814951bc7fd4152e4121b7d5ff32b91c25742675a3ec2ac6f7)
(pk 9 32 0x95f347dcae6b2d8fef1b0daa92628757a5ed71f8ce291c1fd249929e1abc95e2d695af7257139079a47319ef791f05d2f0b7065f2d52ea4cb692dd67b6daeaf42bdc667cca8032b83cbfe69145cf93c94c1fd26b6e82dae7ccad6af26323d9186af330862b16b83c4e932782a37112b43e456fcaef18961275bee0f638febf34360156b351c95fbc0cd0b490e2b5cd7f70583ca74696df2db139d46e1b11019ad22a53be49e0fcd7791ec9de30e57cd0123f11af9ac64505417cd2fed2ef63b0df22b05d6861e6a1115e93c36336a82a1feb5df2b9dec72f4400bdd0a3c3d159054a596fc4afe0f0ba148a6d7b83cceb4c62743af2478fca6b2c70fb485e47d8fee8b0e4705997e8fe92c311f780fa941f3fad016b88a1d263778fddc4c79ac2568feaf4c2a5424f78d8e53337c95b1a2ab5a7e4115a8a8becf498f897c56fafb94e274ae373143b4b898ddecdd18ad0f6db7d86d256801eb4c6b53a856135a7d2f1449ad8d2777cb68456a10b2b44d2b47af329c2e2763888dd0ee263a398d794ae319c65722c39c51c46c3ef2b4178bee27bc5bed494e97110bb4bc663305794ae254bdae77b14557a4c0466156f)))
(br 76
(br 126
(pk 6 30 0x6f42b03b1c4a5fc7c9901beb29ba63fbfa5d42935a271b827d6b1c4be4c87fb98a1da5362a90ca766bbd2bb8bea63)
(br 162
(pk 5 11 0xefbcb491e8e231bcccef30e6897cd0a9de9e77b502bca95)
(br 168
(pk 6 18 0x3500866862d6bbc1bf7f11283586df49a13557b6c6e87155c4151af35dee595c35f2cd7979d68b4ff297cc101a740451d6bbd0e8595)
(br 127
(pk 4 11 0x4dbdab52633714bd0abcbbc8e87)
(pk 9 34 0xe32b91c71e515beda947abcc4049bcd00a396dba61257ad057cda4f36f12b807ef952f3da89c515f521bbcebfa0ee5b23ce97a94f6a22abfee986f52cb6782cb6dd309bceaaf31694d9c7348e00998df14c55e2bad423751d5a118559a2d92b869b55435b64addd0327f2f4fc4621a3c16454a71e7828bd3f94cac01ad6f8a3e28cafde0faabd0918320b0daaeb5dfeebc885ca0a6863e737aa21151829b8ffdf049b1a967d45b8ee1de28a965fa1f14b154bfe62b268460d430fc3c934d79cfaf0927a19bebcacdd37ec49a16f8ff53829a474429a3f979cfaff443b34c51c8b5a45ef69a832b5453d2f7b8028e21ad2795baeef6694e778543eccd159a4653abd4484b4d70917eaa5907179cfa896364f77cae9222d6b0bc623b3562a95caa78c153dde674bc806b4bcf7ee8059a1b6bb75e32172bdc9949228fef7059acdbcdad278aa1bf79f51fe57d4ef895f3462014eb2ca6af63a3c7e974229cd96c16f75fd9b5a877105442ad4718a57ef10fde47ddc310aef95c47d7d5ec31e48f62d72daad4a2b0782dde93ad3bef2474d86e1babe575e4c4a28e1b98abc0649df76978deb67b4df1176471bf7a6dca3fb0c84b521f11b0b5)))))
(pk 9 35 0x93814dfa20f5e345226338e5af4636b8fda4a79a333bd1cab8505688a684a8399b24771af3b0729d17cb277f138a3b78a2c685f64b914937bc7c771af3a4b8b2cb292df766fbd86cdf23b57bee84f51453774a7102a2c5578ec89fcd239659a516363b2de32bcfde23c5b7c7c193aa32ecde3d6a9df2493f62bf9af6318d8fc84d2d4a3ef050cdddbb07c7a9e23841eec5de2fb784a6ab6a91cc4195eb490ec6798f7bd84df37cefbf447187bc7e34f79df47defe0eb3d1548445bfc441e2fa4afef1a2c77effbbed814195d8cc1bccd57be366eb19edab3a115e55a10d6b0c9fbce68a231e69e3614927de4bc8b98b94476f1fc166c311f78cd2589d0e630f7e477de44f4730a6dcacd0f586f9e205ecbbe5423aac2c9e0f4dbdc2ee5668c42f5a336b655de34f7de72c873efc68a69634db3c86bc9ed2ac357aadcaad6685423cf89bc31ff34cd0bd692fde117c68b4993d0e71b7c7d0a0a9ecde421b714ebdef242ca8cdbca5536c314d1c66e38c2739b88ea61f05993c7f0552bde430efbccb82a8a0c82d5e929793d1e8b619091d363fa553237bdc6c46c7ba71514a90a6dca4aa2d691cc2d56da3)))))
(br 84
(br 204
(br 136
(pk 8 35 0x6a442a7f120eae97491189285ad12fb966fd17de34278c7cea1771fc5eed47c9a90756ef35fa112a7c99710b713aecfbf671a52088492a26693799c67d6d53e4329c3e1f8cc47ee71413ebe794ad72bc69fe3f0651275139f5457fb60a8338f5fab446411fa2d0a0ab107c9e926f9182a756db4afcc4dee33619e784cf2a6eac217b83fdff38cfae5c1ef19054af957d268f1fa2c93fde512b6d367b8f9c73cde620ab4b7c269b8f70d925122b0f4194591f2b3ca70dc7db6ab054e571916cf20fc9bd7e9b6947b7e1c8fe2539d44e3cd94f9744a9326442deaf966fdf6ab2546f945b1dee230fb3c820cb6da47e871ba6d8c71876fafc9937a89d44e1f6917f0e27528fda54516c62fd658d8f795ae5cd)
(pk 8 33 0x10e2398d655e076d599abd1d2f42af51663068fe1c43a3d2aeefc63bc833470fa153e76af576628b1faf263c70bf475e5c5bcc736db11eae957c8961b0bbddca0a9f38fca6712bf96466a30f6d306cf24f1c6bf5ea5371158f78dd30b70fbdda564e2d516f913c2adbb96fc0bb97fd93e0925f3bc5ee714bd8dd30347df28b3dcba8b3ed90d199d5e9f87fc5bef19f6bcffc788ab892fb2d40d4fa3d8dfc39a5d40dacc3de4633e8dd794718406b69df93a6ac6c1b12fd164497f11e44a317b185049f30c7916153ab6e57bc2165b94deab3aaae85f9694e9df3e892558b3d4a77e38c2861b1fa487dbeaf5fb0c66f7ad0f961d921abc3e25a7fa247707ded2456a502f3ab6c8616ea26d4afbabd2584835ea7c43b767d682a51ef4d91dca8771cd))
(br 220
(br 136
(pk 9 29 0x2c8adb6376ebbc432e14bcd4384ade66cde199a9b63099af6914b058cd4a1fd8a92cad4da4fd83d7863efe9320c99a9b6314b2c9983e3fafd2c849fd2aec6ef5294e296acc45066189bc343aa335de4c82c444be167e33bcc6d2d52b59b8661b35520f83cfca515bbd5e7ac456544071e31b4a0c52ccd331b2ae31e1bbca62a86cc0b46f455b1a1c360f2178dc6198adc32b3df35de779bdee0b598a56b34a5ab31bda41a73a95646679cfea0d7a618cc1945f0182d4a8acd78c44e3566bdd2cd21f961987daa3f6965b3465d6e1bbd4a9e2ca6f0d4af19c656a6df5a5c56a51b88b95e345330ff3463dd2b5324193dded3f52aee526436d269cd28d7a25de77fdf565a199bc40fb7a75e31fac548490c4564ad422b70c4be3792102f287098bca6f3c7445561fd55e25916ecd2568fe14b25547989dfc46c32e141a3f0b757d0ea20abbccbbbe2c34ea790e0a89385abb1b51ba5fae364156c98ce31e721c790b7620d17de37d6924369115da947c7ba1db1093bcc6fab209df0e3702b5e56e69fd34b3ce4244b45f35139c66adef28c50e4271966f4d4c631e6893cb76c11de49d6e1b344b5d832a72b557fbf9)
(br 176
(pk 8 35 0x11b2b966f873a8dd3fd1227059f58606d5be4f68ae24acbfbcef2525dc5515e63c80c8ab0c7ee2c43195d218cde6bef173bebc3e3bd64c40976673a54fd143ee29737fb8e3dfca92aba4d0a429b02cc6e120f45f01a7c82ecda6ba6b2c771089fd9f3685e3fa744ee9f2b2d360d26dca3c616acc46af212d51f8a5960c4e30c798f7a390e1511e884dee9ba8e167d24df2d54f982756d85d576dc8f2a4ab68f99525b492a9b23c511e241f62efad)
(br 168
(pk 7 37 0xad6daedee3f3ebccea9f6930800f5b2ad25695bcdc0e53a0eca882aab12a4a2f87c6e6f0df0d0a1755c1aaf6dd4ae578c4e631655f5ed695b2a0aa2b97350ee25935b5223155252efb31a2b0d4a3f66b946ee295ef)
(br 184
(pk 7 34 0x1ca2a51fd34759658348aaaa169707a7456e67529a95867d6911ebc0f6f11e6c7ef755c441530f34dd170db6e03666f710cd90cde9f6da148f15a5ff0588965bac37844b44b98879a6ea9cb22e66edeb40c765883de68a6b1bd1d441573298152386835c7abd860486dee0f73373491f1c739711cc6dba7a7b29c4b0dbde7437aca9588dc88fd9a7def)
(pk 9 30 0x22bdcfb5abcbbd1e22d6e19879a11c4501c471ba7bcd844f25348b88ede97ef5e485ad2b5de9791e546dd6d6a55f38ddf585b0d17c4a0d39c4e8757c2e8f5e48e84ada512e7ced2d568e2757db687129ac2e95efe256cd86b475685c23efe57311cc3cd77af29511f89f41e41909219572d5e4c98c47a388a475acd7795aef0a88e8a870542ecc5436bc94ecd77ee9caef66a5788f745ad77af3b718f5acd431df2a0b3218fc99451583c4b71578cd790da3d2f61a15570559a9b2107fde8ee56308e23f1658cc7fca15ec68e0d4f6189e1e74c667193cdeaa85a6d2e1b7b82a2b0b94e11522971ae7ce74bc4b0ba26b40b98d16c320c56455bc8e3191d3c47f1e551185894fdebc9c655ce747798b849db648203058fc85f6c774cda533e8cce32187345159f72cc48302fbd1d9aaf26437e3)))))
(br 196
(br 120
(pk 0 0 0x0)
(br 170
(pk 8 40 0x7c39ba61053a6376978ee17ece8eeb258ab8f84e162377fce9beb74f0dd9cf1e3141c9ee61f6747c4ea1f81c8b7a949d8ada64989df38d73e8a1dc8bfe38f749fe679bac216fc708915f452ceb7999957be6e9bcddbb97470ff88cea3c580efda43ccb3c6ad1da5550b5eb6c2e4bc8e01652d3a73528d54acf8b3458fd17ca68a6a3bd3e70337073add76a57cedf47455af3bed7a1335bb6d7a7f0f7e239cdce712380d6648c3b91f1662323ed36388e08fadfe70185bdf82c7fc4eb2e6d3ab0b8f9e3c46171e43654af5bec701a9588add1f488a231fa38f83573477fc16535ea74ea273d6173163d9ef7c873eff711c47739b1643e8f573bcac1ce6dac8e23cf88f56d21777d685d31297cb4dff6e98536871b8afddc5147e17cd03eb2cd4d9a98d68c7be57)
(br 176
(pk 9 31 0xfa5d9e7ba71883553ebea232ee343782d0f26f313eae0c93f14d87c53beb3f1f5b4e2c4df45c51b8462b1550edf225849e0b1bb583edf2782330bcf88c2933a0b78c41cbf53c3e9bbf08c3fbef2b98276f45c747694ab55f6f909d182e627d5ffe1cc406f94b9c59efb2a4072a1b98fd41bc57f49e1f059eb7ce2a9d5a935a5d4af94543984a177e1f559c505646f0f63a5c068e2fdc5143ec747df388de4cdfe955fbc312cc3f7b7d24ea7083dbaab1585c16e537a4c855742a6dc52bee27beb97cabcc4a1f6fb554abf1fdeefab49d4de8a9f6db75570b817dd3072a27be914288f5623044fa40ae12ab5fb7df59d255be1f3e8aa0b1127b172bbeb4e271855548520bfeef3f690dfaa3e7190de3395663c232b50a1df28be3f104991be93519f19cb1e4fb5d5183240a384f2e9a384f2b490ca6754641c994b88cdf5991e6f2ab7c228577a4c84a7959ab6ee57)
(br 166
(pk 9 35 0x1375a0b4bc45816d68b5a54be724e55162506a6ceb5ad2f9cc4ad3fd4add4e9828405b76b7cc9bbf2b67c9b6f26fdc24e56b76c6e22eb6ac2e852b7944e8747b89ca2eda40ff9c16113e9fd3df51892cad9321235a0c63242f3e78d74a49b23cc2dce60e63bf7e33ec54160d7d6439d3fa63143ceda7d40bf33d603457f53a61dd3a8a91524ead2fd378665899f3a8a05ee9f67c1fdca169222ad37a1088d75a29c559230de4990dda34ba62b23790906525f544b5849bb6f12886c6144411893b8a98a1cfff9d3e7da6faefc97f2f1472542734b6b0bbc2fa5fff4a9bef906c79bbc64541bd075d0647ea5ef18344f0e8b0d72ac4bf33e54def745a7d57a4974a9593e306547e9780d41e1c9f1eb7c548473fc4e0722a9713b7b941fc38b90e6fab3483cf5b4b2a51e531fa5dc7ea1bd8c6bcec97e5ff10594cf73f129d4def36f9acff879ebe626e1f4bc513ad2ab06905f5cf7f43e310b14c1a1f3e88ce157d0e5499e1e255fbfe3e8eba589c50473b4858bf3139c2df39ba79be768941ae314df15bf0392a343b4aef8abe530a8ced4bc3e87df9ac0382ec8ed03d769053c03b4aac8a7efa9be2d1fbd79)
(br 168
(pk 7 20 0x3e988fad63f63a95caf193c6e27438bf517c6a9baaad3794fed5ca721cae172b73410b343b301e5e2da4776e98222034fd90bd6cae94285c1acf4978c9e0b49aaef7528fc6e9f43a55cb7e1be57257278fd16cb489f2acdef)
(br 174
(pk 8 32 0x4dbdc84932416d8dc2aead378dc8a90da5ba52c3d15543429ce8f0f47e7d6d8dd3fc65729c2efb7ba7ba6419847592bcbc6cd23a1c25fc61efc41dea1e5e17b6c97d2d3e12ae93c37bc9d55723855d3dfd6df11fc791ede25eff74bcaaf5623d92f22e71a5312f39ad28b15bc65e7dc3e95ca7de3be1da416cd5faf71cad55c8e4afdedd07bea9bf78ac863f91f89de473acbc3f7d0dfdebd42807102b1c410b55d5bd3041f7df8afc61766c5)
(pk 9 28 0x199f51dca1b7bab415fbcae754bcc4f719e901f0fde7be68317d90686b5ba9f0b8dd562743aaee50591d9a6921c07ef0f1ff5aacd4278dee1e4b95cae66de6287d8715a2499f2d94d88cae9504261eca5fde15bbc67a43cd1c93de7b6d83b9b72f69625ef49ac8cce321429bcdc43a3ee98aaefc2ef77284f109bf29f444de62ffcae9b6912fef95e222d1c370b22e549376f76da5d6536979bdca4ad6a5716507de14d107bd2a97b94167aa6abbc632f6788eef7d2b65495f8977bba5877f122c6e8f7e1f1e4bf4111d0b753695c95f94efad11e544711cadca5fd68572b897a3f794b25e0b0dfbd5a95c7b17c47569366af29ca6f2b86c6f1b8c65e61ef3bc8e97d2c95f3e574289dfd779d53e22ab309df7e257e53088bb5d9a743616e871e5a4c48e9be223ee8c217f50bc523)))))))
(br 88
(pk 0 0 0x0)
(br 170
(pk 0 0 0x0)
(br 166
(br 212
(br 137
(pk 8 30 0x2a475d1324e059b7b2a3175b4e7468470b362709279844740aecd1e6aa9c46e12af9fba6f9c771e4a6af159ce5f86b4b3b38afe9897e36c61fa55ec1b6fc9ec6620b078c68e8f3dcfb4279eca74bc2cdf41108daabaf3384cbcdb7e059be9154e9f2fe5415559ec2e6f2fe3d1538d123f946b591c0ede8e378695231f305434a3bea1d3ee5054c77e2fd1e288e8aaf02efc096a86c1e6e3e6a427cea399fa5677df513e6f471f817652f3da8b94f1a887d7697df92ae73957e0b23fd48fe211d441b5f1f8793af1ef8bfb21bf14aa343faad57a09c7fecba6531e58efc83b521e749d4f6ab0542e2535a887fefdd9e79b97ed5cadf22a599545f9)
(pk 8 35 0x10a6d166c0a9321b4a2c9952ba6bb4ed688df445ad62374fb6c56a6ec85849a1378dcc4e76b12b3c895bba2b66cb271a2bb305abebf7fcc32ad40f85d787dadab0ba14ade513a1d1e63711bd3605f28355aaf3e8d6b2237f63c31ddee9d411b1c51ff630fdff06ab53211fea7da72be87c4635f84422379a24c64c8fbc41a5fa7b78605af6f5692cad3ed8a92628af67b7b1fe613aa9515b44be0b7ee8afbf07dbdcadf478361c72b8dd87d3e11bea5b9248bc60f5541a8a3e937141af1bfbe6a655817caad3cd89d44a549f44f6f58ae9a22d782dbe179c8cc672f091f53dfde9ce9caad4522b958c9f8f3e93ee5273a88b568f06a6c7e54b06ad627138df98d3622fc993917dacea8b2fd8b78e55682ced78f8488b38761223a95a453fbed51c15))
(pk 0 0 0x0))
(br 212
(br 136
(pk 8 30 0xabc921d966b1a5b8aa066f5f6db1f7fc56fa8fe2886fc423655afd36b35e22d6a49197a8b2124315a946ecd7fc85237d754b39e4511f2a1c69ad55c887e47e9ef24b4d479d5194ee123f4b745f5fbfae3710895742e245ab6148563214bce5fd595a1902b0e371c7ea109e246930f86ddfcad41eaf484e56a87778a5bfa1b5f9c7e303ec44cc3a14469b668a5b55c53cad3182cd9a53554a778d14366642b746611b56b5deaf1f8dcef8766847c4191e3710f15844c2fce846d4e369a53bbf946ea17294e16ec0afb6a962a19bdf9)
(br 168
(pk 7 25 0x184c6b43ecf378dc7eab0b81fad0be957a14adab82ae51398d4af192aad72e68b35a337d710475ad50e396c8ad3acf04fbfaa88caa7d0f48483d1e415668a1bf178c3dd99538a55a99e43d97f4ead5451f2cb95e3354783c3e8b5ecdef)
(br 176
(pk 7 31 0x388fdf7de77e96e89cd66f1dfc4d64138d2fe69eb6eb314560b4949a54ef63558ef95558546959efdf3bc5c871f55c850a9b218616e88f8acb4a1dbef1957fa93b148b6b18bebde779b9147c7d9b477289bdd42896893e9882f2ad2efad)
(pk 9 28 0x18e2ab4a960b306e8a476782cdba45f1197eb953f5e54b05dfa3d2bde5395f9a07957f7a5e8a52f905b4d59a6c152bf35ca33228b158bcc83c7e5f859a5e3c93d36feb351d8daa28f7aa594e7de12369f7b848effad693cab0a85c33cc54a96cd29f7c369559bb70cdade126f5fb3dbefb6aa4b95f5714382a7d18d1d0c7fc9e155f5cbde360dd2314a76d82c2eabb9415bf4391d5500e5d786fcbf2302bbeab2fdc201c53121f3c163087f78ef0ac79149611ca915df5a31b8e6836df91c1a0f30b759e0577d8357d1fde11caab440acd6dc72b1a2a3daabb53afd3752ae247432b5de56855f43eb3fef4d82a9fc3b352a3699334b3b710c6fc62389f18d4b56df4ba3abde311ffe239588e66bd4788e1618d1d3e0b5919b11f50f377edb0baae22e50d82acd0cc5588aaf352acc787a0b37fd3a534988a7c26df62b590c16176dc4261cdad0dc0ae920abc360b5927aac7efe9648a8e20502d3c82c6cdef1f))))
(pk 7 21 0x2bfbac68fef18f35a5e307e8fef239df9a77e9df159f798c8e850baaeab4d82ad37e1ee92f1b3c2f3a4fef66b4d9117fbc6c1b66d1fedff74d8fda686c66bf590657629621b19dff545f37f893d0be66b8c0552a567c536679f897c1952aedd34c98d7e57ba636b271afd336283abc616f3f9adf49a1cc28b5f8ccde1755d36470df0eb25127e681947ef1f))))))))
(br 76
(br 204
(br 135
(pk 6 21 0x2fccc6e428b0ceac0d8fb1835aadf3172c3a95a94d84e376a5f9f8c7de4389ef25e5d59aad)
(br 131
(pk 7 34 0xf8cf6308c3ecb21b3cc69795a2395fdcad7b3ad93dd04a64eaf35e07eb76e37055de31f28c596d47eec329a3d4a7b15abe0f448ee0bf6eb58e41a4af41967b944e023731b5d2ac2d18061c278858b0d9e376b82ad3ee024343a241ebcbbdcabd20f7c0acd92bf1)
(br 130
(pk 4 8 0x21d47bd8d2a9e90a14669b)
(br 133
(pk 8 30 0x1766f0f84d12e8cbbb2428f35a59c98879415e8d45161e7d7bee9b5c07b96cb0d2eab8d998855133798fcbb4a4989f2bcd92633f70cc33e574dee460ac3dd4439e3a7a37c8673a037bd79676c4997e2b7d6134cca60367e8de6df11a883fee198da951e042574ba14494ecb52904dfab619d55e6f337bb110966fd9ee54bd44fa236f86daef7c72174843368f63932bf4ff37ba6531fc46af42b6da5f23070b2bb5405a8d4303af5aad2c30a3284c5b641834ed7d59e1bb32adb9eeb2c2ef)
(pk 9 30 0x1ebe5e3b2596a55f483cab9a8f9c50d0b3d572bb46376382a3f11abd86df37b6e870668d7c917ee2104d876ba2d3fd572f5937cdc336d8137c064cd50c8ab9bce9feab1ba2fece30a9b7c90c1f831a80e0537d24924f97ea40d9e406240f2121e4dd9260132f55cba4f6f8950a2486f3bfc014d9f5fdfa8968be0caed4e254613eab7e9fc23468087df82bb20d2f45f78d16926b465768cc7ca613db2d2a313dc271dd1e258b7c83cdbe231d78c6de49d18c76e7c8fc937881798de1521c4f2fbf235f66a274b86d4af92e82a71af3ecc3aa1f1858c622f32da3128ee1b3e85e1f8f1887bc297bdcdc32cddf616f7e2b529c2fea5d5e617bba66af90787da5b7593e746f6317534accae09e8dbf139f7edb76d31e42f31a749947904ea71db30ca895f88ac7f01ac89f9472caf56714ae1f3555c5616e8b59696d89d56dbd1ef)))))
(br 212
(br 120
(pk 5 22 0x2559bdee5b29530bc64152aae8b6da15566f5f8cdbe1b351dd15df5a66b958da3)
(br 130
(pk 8 26 0x13b3415a230e9a57854686719458d96bfd3a5388be20512f9548623a55c5a94db0a8ff1aff479d7a4f4f40a9c7bf7ccd77e5967c7ba66999f51b095de620d054e320df952d9ad4a7abd74c8620512f9858feca2630559a875fe3ce1b10f8d969d3094f8141911c63df760548e9502bdebb064ef3bc2acb4eea4ef1b92353bf34360cbd862b3de2747a4a8aae0aa5c66854aa6ce366c502acdd5)
(br 168
(pk 8 27 0x14e1f2b5db753a41c33232cc5337ed5ecf396fcbdacdfd1e3e5155150a0a878156a2157b358dff95d2a616fa886601a5c820b079aee66a21d23eb5b6c73ab37f74429f65ca42b089302a6d1b3407b2f1284d4eb351a85ba6b2b5a2b65466018a375112b5bae217568c4ad6878ad33ab22d795bca0aa48aae253bd8ad8a2cabeb515a34942185a3ad1e95a1e1150d6be8662695b5713bcca71b98d0ee20ab95bc45874687d6e83eca4b98c72b94d2ef30d6ff482a43939740aba8946e5936dee5407b168db6f32eb74ea414e8944f957f5070ff7c95e255afe88c7cacdef)
(br 136
(pk 8 26 0x39455fab4909fb77897da68050c83b46f18efaa53aedfd566bd3469d4f3560a0f58ce23f694db02bfaa054146c1af2a0e4f15540afaaad7ad3526e21b0a6a759ac6ef49a22aecd63493350bbd83887ca1b12df6d3ba59354dda2972347b48fd7ebd7d5e3662a1b3a63d38dde0b32a32a0569a2a94e29a79c8294e417ec596b41659ba6dd10e88cd6b41c92967aa4bc9f3a2f7488dd3fe95a366a5955d8c55e9ef1f)
(br 137
(pk 9 33 0x875d2648ec27d579be878f3740718c6f31c929d761f8d18cdfe24e379adbad57b21e5e21d3bc75ce28f6a4a73587d2f3d8d87943a2fec124efbe3eb74c33af35931a5fc48b1604318f93dae1b6f88fc5b744374bd1ab24737b5697286b47016da1c794790f2f27b136c5d6dd589d3b93b0624cec69258c1fb08087aaf20e11edba62e93d8e1c92ddb246a1c3cdd1f55c55bdcbc61493051a638b1852f15aae7b6aa21be1dd5a4922768c8dd4a2a5e6aa29d1baad8817f17f893dbe97ce8c2d5961eb54c0eab373acea712eaadf3abe0f13b794de172a2c3eb3e6cb7842f6f3b41ef9c7729d1a62ababd144a5d35957166f9b996992c87d5e2545e9a1de637ee926ce8f6838f77e7d351972688b2e88e7515c55f3db4acc96147730dc43ef9f789885413b26aae12f6d1f242a36900e76a2cf6bb614b9a89c4a7595)
(br 74
(pk 6 30 0x6f42bfc0a955effa4c3f2b0cf4668c2cbfc3d36cdad15a79a145b6f4d658aa5374cad9661fffc56569982a055715260b1ba6d5713a1dcb7e434153a359571)
(pk 9 33 0x1149b26dda9b1b5dbecbfffba6cfd7118941b306b2e9be895766a233dc51cd4d086ac7487fb6398cc4aafa2c1e9b6da2b78891fb152a5c1e6baf26df67b6dba826c28596217985453fcbaf352afcd75d0a75ab7281fd942a25a46fbd0d96525a5127910ffd4a31f31bdd4bf9fe531d5ae2811089d42e66acf6d80a15f6632610aedcde7a31be3337c8a33a27b696dd9029b3083f759b5a12fb35a5686da93c5520e8719afd9b2a4329c9563711bc36fb5283eef3a7ae14ff7fc45bfe9bec95260d63228f4e5a212e908cc66b6a43a2959edbe1ba7408de73cb18c6fbf4bc286eb5df9bd833dabdbf7a07d5ee5529acd41a9b737d9edbadf8f06b76736f10bedf5451405cadf69e242809158ca947a6d2e49be858c6613db88d77dd4731f64aadbe0d6a4af02dd3a8ab1f631f6753d4da5ec87dbf72b7c168b0115f5973630f9f8cb57b79e67b02dd056fba4cb8b0de3ebf0085b1998275cc3ed20b15bcc555d907517db5a28d7167d43a6d2e39c9df9e60457dfaff37b18c7831cc04fd88c4fb5acd47)))))))
(br 196
(br 120
(pk 0 0 0x0)
(br 137
(br 129
(pk 1 0 0x87)
(br 114
(pk 8 24 0xab3ec7304c39c7ea9757df3a9439b095585b7dc5247961c3aae2b8f3ed4c47afe1c3cb239ceb52463a696e16e8b351fceb738d2c8f90f8301f8be1fd76bd20ace1883d36fb9bea8e2fdf6c360dc61fdc6f6fb8bedfd7baaedb6be934b52379fdc6e9d33d1c377680762311b91f1cbf23de424de25d7ce3cebd06446537b83efd76ab9153ac3ebcacf9b3435eda1c7f025ba433ad2efb00e76aed3d3595)
(pk 9 28 0x29bc52ccd4dc2dcbab2872381b6fb6f887b02df470a6c3b99d325e87bf497df79c6f1bf8bfafb6bb350e93ba02efcbf93c4a6718f1cc3c8a9ba95649ec3b353c272398b35d65f8d51c930ec355cc59a2f37cdefeb6c8393cd78701bedaa62cd8287ec335592983c8e5513271d4a941ed1aace2ea6a47a75b541fbc7bce5341446cd23accb97e68dbc8e3da9bfa3dd7cd1bb44a3f6f96789ab374843dfa5d56fb6ef138b53a98807a4c3354b83caa768e64a6fa38df876e8ab659b141ec09c25bee7c54a711783da36e9d6b230efcd58bf0e6fa3855fab36741f61dba270bc1ee6c37da5d4a5f915bf4bcc4a377166fc8e62e8131785a93d9566ba5e6370c6fd1e2c7301f653a3eefd8a4bd9f48e873aca9c4d52b8e6e9d31fc534dd29d618debf471cd2ff92777d9ac71f1ec1fdfc3fb88ad5ef79)))
(pk 9 38 0x4b31cd841f41dbc6f7ed6a4fe53b8a34554bd3fdf6fc0fc38f42f6f8fa2b8a37bd84fca8b1843ec31e70da4df53daf4e58919bcc08bb2501154d4f31fdd470c25df2817be01d22133731583f0637d1c096ae282d3fcd487dbc363ba95a4839527b43a2c5487e282d1c56e6fbbf22e0c879368c0fbcdf5694486c8456975fb98163b6daeb2336272cdbdc713da353a8ee5aba55f2d527884678f49d1fd183ec423618d81e3f5fb6cebbe599b529a3e56a91cf7c707c3f9d51d1ebb3063d6a905eedb42a6e2914f7622b275cd7abb3a82c8aded5610ea161858c5d22743f15a936d74b372be52f12b6d56210adcc46df61bed4a6124e6d14cda5aa8523b5845186747c61fa9cd2edf68c8ea03a152964c47eff84ae68d10ae86dbef7bf499f29e696a6b2381096db7d63c9ad3d8e845dd5678a6bf68ee4109a9668d4eaae73a941a253ac978bc367cb6d1e1b7fc26a353a898b457b9a9d42502474dca8d19bf0aa5449070ed858a057661239e7f54d83d2bbb5a22ca89b95f735cc5a3ad43b8e699b79)))
(pk 8 30 0x379f6af3bf48ee428b19b4d4144766f8ceff7df064f771b223dfbea277bd8517dd35d8ef238839df2e0aba6ab2ab3674195d94e5f9ddbf440afe87a23d124d3cec666b8cbf133de363bd9ac71435a3a1df671626ea1e7adb385fd3893a8e538546d5ab11d0a2cf62ffbe287feed48291e6c5573403dec7102a8ff217c4be6a669e72fd69a9e4250519ef8aac0a66f8cdffe8d50cef1b1bfbf565052129d456afd8d5edf545f74c195dc9))))
(br 168
(pk 0 0 0x0)
(br 166
(br 60
(pk 0 0 0x0)
(br 104
(pk 0 0 0x0)
(br 196
(br 68
(br 130
(pk 0 0 0x0)
(br 137
(pk 8 23 0x6f8ea8e443e2af2a1ba39578d3a837dd048228f563538388e95bf25046fc09454bb52177baaf0cab1f17fc52b3a4a91e2ccab4aeabd8c3473f92a471bbe81bea3079c8ea5ec3e04dd92a5fa3b59ba41cbf3f88c38c62cd662373da3ab74a88f0e1190fd8295bb10f5663aa111764d8d0fc5d571d32b7c3934ee43eb9c7cc8a04a542fba115d8ba8f4746eeb5c1ad55daacd66e08a3aae1755a75a95dbd87f167597ee74b97f5f3554c5df369252ae1727e1d2a3d9bb5de63d5591c89ad0e17316b9665dd30453d16faf308ee84720d556aa7b49759ef355c94771fc79d3a425150d8463a32c94d1e27e5)
(pk 9 33 0x2540b9bad086b6ede69f12b3f3a56c488b5bff2b6ac6b3f93b2f2ce189b21ad171ba14adab9ec116ed583592a142d375aaba38228e12eb58837ca4bd86bb3aa5de67b275f55700b47abbe720d3e3378446cf1b8fda42f7fd2e1f22174da5565aa4e1091766b4ad611fc36568b95b7e35cf4b8235b143ed6ffc6b56591987c06dd4bbff86857b95b574f9edcbae453942c86faaaa7531079d5ceb95ba8e936adf9f3e959198fd0a174db5dee958704708fa96af374c2e966c2d2c5341922f91a542c47df2187ad57d47d9d42495678f3b7c213b3954dd68fec9377e8555d0e56f28fe7b0f6f41e1b22affb3c22846ba17d6ad68fef32b494adab3a80b95c3257bce4aea4959f4e95a9b8a235f3aaeb45cab12b5ac345528fe841e1735b142b4bdcad4ad5cf6e513a1cac2feae8ed23f19a5536b2fadcad5214b8adeed7458f085ca8e931111dca8a1b2afeb39515767b6a4a55b94c13a888954d5f157ba7e331aeae3715747211fcd63757d3e875927186152f21bea1715a5dae954db578842854147ebd4ed6b74775daae1eb49d44e871b989ecc3a3)))
(pk 0 0 0x0))
(pk 0 0 0x0))))
(br 196
(br 120
(pk 0 0 0x0)
(br 165
(br 112
(pk 5 15 0x569372ac311b3c56e22195d0eabb95662c446ecf4bde6e23fb95b692fb3df795ba3)
(br 232
(pk 2 2 0x2ffbc77)
(br 186
(pk 6 26 0xf8fc160cd6a2c44ead237b262872571ebad39d55cd452ccdafc564f55dde23e57e5768479e72f13959a624f56bbccd1127ab6c99bc47f4549df5a5f)
(br 72
(pk 7 32 0xd50b5a0f502a2fbea8f74c95f0d4a222b3102f2b9875b9a6fd5c11c5e5257cf12bef889875d36bf3072a4ae4aee5d5217dd315486bf8fe02ab4d9844789ec95fbc951f7caad95c63ded4bfd1863df7976ad2f9794aee547aca7a334aa6d5ad1a12921e9794f)
(pk 9 28 0x184fdc47755a488f7c3989080a1536aba5461a57c307eb509ec4b3bd3f4d0cd95d767b56a1fe9861934dafa5dbbed2548cad6a3d913766c13f4633b26693c7c5df7a57568a6aada89ebb68ffa97119de44dd9ba0507ff5119ec9fca3bcfdca95376b58466b093da6a2ccfb41c3d155a58f384747f8815e36a90a199a9b1e7502ab31dc46935caef1f9ec7f30afc9e3522f1940b5a97ef87dfd7946fcaf59b3562a66e1bfa9b1dc7f30a557e224ae334d9e79a11ca83c86bf355db475a7b2ca57ef9d2816f2ed254955f90a6eb4ad6a425ca66b9657279ec4f6966f79ca612792be1a5789df79ef38779fa5dfd155365390b7cef10aab875a2b2122132abcbb466ab5a3156caec1974d9e11dfa49bdca862b6c94677a280a15574aedf37b9586ad19a6d9a3f05061e6d6845a7bc29a2ab55772b95a56dfe8c29cae22416b422ef66cb369a97efaf2ed5a5fdfa08fef3f72808c4bb9345bed3eab0112c9e6b5a56cab8af2ed5a5f4af7f)))))
(br 204
(pk 6 23 0x57d0e3dca98f79df1e4acbc8f1b6f83bf7a1c0a2d0a9eaac3e423309f338777a3b469b728fa4110b57fc2f52af446854fa55ca6169638092fa377d6b3579)
(br 216
(pk 8 33 0x117e2ac9c60f8db1fee97cdfd2d7ae649e0cb55f574c86218acc311a950a2753e8f157a0bbf11f1c47b2ab8085dae957d435643e4eb0e3df3917fee9883030838b1b60c40a276febefe9044188cbb1c1620f490d1a4bf7c23e1a3c862352fd62b0bb3c9fded1a6dca3e81b09e3ec34bc0623b2853e6152b94bfd3ae45c76e8c204d74d8b9372a22c8d2a54b554fa86d1bbeb401795fa817c51b6990ec952e99848c4ad777b9456f31028f38aa8f0d87dbead1fb4e68618ab29b74bee98815f52193ef2ed)
(br 163
(pk 8 31 0x467d5d9892b81aad9e976180a1308d98904861711abecf27a5c052bba88baecfd201dd00c28027d1fd09ce7520a5c3ecf5f88aae4c278d85d69ec6b3ea14828f0f8840abfca257e57d5761e93c367b30aad2622628f05afc86d21f619b86295de36aa5c8a9d4c3666c05c54701b1dca747cae7de55d989d5262b1fcf6bf1130a7405866ea390f882395d86ad49a6e9495d1e2b5f90c3ec305b49d52622dd37d1c04c556abe38e595c568b6ea6ca6d7558fe22bf69218aa4f6191cf6238fb1c9ce5119f576fab1d9e931fc44191dde3310598456430f91d1455a3df82b478f11f0d370e56a59b52dd29aae7b5fe8d2acd)
(br 68
(br 161
(pk 9 31 0x65495dd6935a15e6461eb4d78c79c3f64ef95c3611ad23aad0e623fc39f52e1e84d209d6273594cf62b03f894e778dc885d0aad06f168e23d5a54174fda46ee3dead037e37cf3cd95cfa1b1fc447e474a8d67d8786dff114ab7c8f5a0c42f2be6a565c8525e8ee20295bf0091ded08635a6ea39ec6b876a82d2eb2aba559a428877cfb2b9544afaa6f9fca73547895d1fde47218b1dd598add53eb5685c1ae2374aecddf037be3d1df164605987a772fdde3348a13cf8608e470caa35210c986df1190f752688e5e82aefe1a137cee35dd1867f8b32571eb5487e30aa3bbc68b36fbe88f2f1168e2195e5cef23bd92bff7bce07f1ec1cfaf31b889ada61d5642174286e8e11e1d0456029535c8e9542bceb4039ac21ac239547d6aad5743cd8e24257a1b7d48fd3decdbc99a0dd768b3589d9a3bbcc82176ecae0f6ba1ecaacf67d308fe1be5)
(pk 8 30 0x42871120e97154c211efc1e9d6a1b11f7cc335d2af9ed2f10e8ee99ba1c7f45f06576ef3b1da6a5e3b87ad54e86d86438a055e85985bb8616eb20d57d2f0dda91effbc84efab8b3dec39568cbce69bf2bf100230f880757c4e0d0f5de76a85e87374ab498df9d7de42cd4aead4ba2c8cad1f35495c7e6b07b1ce30155a5ed19f4f6464aed47f4ef29655aab9f5ff4eb52e911dcc2fb6e8ddaa5355b959e62d287712b5cb2bb46953daf24766cd86ff79de8e95f897ff56792b91d2acd5683ec89e79c95ffa38f7e93bcf79037ef4f179d26174ea5742b34d477256ae75832cfdd0d844acf7b352bf113bdff5257dd4b918d68ff11e2de343))
(pk 7 21 0x11d76854685cc5af7e1aeeaefbcef3708774088e79cefd2c95d5669de35dd4990a14c557239df9a0caedec3db350fdeab91cee9be2389bb0e973a89c316ade3143212bdef3bf485d0aaba5536cd8a456693c6c66c5cf)))))))
(br 204
(br 136
(pk 0 0 0x0)
(br 68
(pk 9 37 0x1de476fa5c9e430635aabb2a31b8dbddc52a973189d8e189fd2ac321aac990df781b19d58352e3f56a3ce9be4712a5c864fa3fc8bfa45927f7c149523cd8df9d38c4576c7697111b0c77de565eee23f4f52f1fc2dce36188d8d2b9a254664772b0ca962a90e742751c6cbcf7d5a5c43d2cd56a7bd30bd1b55c059eaf30b8b950e2711b1cacd1c6295ef9d38c29a9350c12bde4b2361b84952c55e988ec6a3fda5057d105ef56854df77a17c1f5c275ca9602f766d691fc66907d60d4bdaa71b3dee7f0fde3befcc2bcb12157b950a330cd4a8be750698af2028f0578d366977d69e35e4f1d6aef342cf7bdc2e0a905577ed25e735be33214da0af1b95f6538176be6b1eb4960c3223dd5d69043ed6c5a5da53faea2e5011b95b36d56ddee0c98c8e3951e1c35f6f5ac3cd5d99b793dcd2477bdf9f7bc6c7c61ef20c8489d5e3c90471ef4c87c5647904d615bf0ba5c5183da5fd3aa4c4bdfca92ac6df3bf6e02aba14554f4848e23d5a6dca6bafc3e2320a5c1ea2539d512e56aa5e3fa153e62af55b4b0c8ef76dc05df5ad4352428b60d8f65ff29d6ba69b7289671985de8f2a5aec55219dec7a3)
(pk 7 29 0xdf20fbd9a02fc1459a2d8388e05735de44b1531fe470285359a192ff77b6ea2d54a8ca97e33354e77bd9abf6479efdeb1566c93bf4b3bffafa9df7a66f4cc6bb11c516318effbc039a363efbdc63dfbd9ad2dd36de74054cd1b5feb1541897c84881452de34594e9ea1cc2feb4b493bfdcdfca8d7a9e2c8d98da59849e866f844c666eff7985f5089ee74e37da0a4b)))
(br 176
(pk 7 29 0x187bd7eecdeec72983d6788ac161f0bc515f620b59068fc2e6f6f8adc52eddd28b27cb3de8f41540a8b31bb4e82d56296276173238ee89d5ef74eb78090c9ac8b023b48b4c382a93429df2a429b4913e2560d1a758f7d975554994c3ecf5da4abec70590a1cde851b87ec51612bbda4d687bf47)
(br 162
(pk 9 24 0x838c27db347c85f2fd49a9b218b72ee88828f90d45f529a3b4894e778cfef03fde8eabb0af4ef1bc5558ef61973bc3e0fa3b7917ca325ffa0fd2ec20b693be2a64778ba2dc777f506d2d569366a2c5e743335088f36047ef22fe68f979d9a3e39fbdee0fe382dc55eb22a8e70550726b990bcfa92a58cdef63b8a2c568b312faf536af44ff4c7fb8c9367afad1dd016e51ef613b461230529c770c84766bfa3e66a124d08168b3da929d7651220c83e843d7157a0c519155e9928de9c69b07fecef66b8befea4b12cc7cc243e986ec142336bfdda3ba598a5b4d22fd8efa2a965df69f73a96e3b463fcaaef1e7415076a43d07a9b8bf50a2832aa5b90be1a5f12c52c2dd2cda694e9a5f4eaec320830c97f17da6d152a697e8ff0cd41c441e0b2a9464da649bdfa03fef8acd6e909c69d8be3e25460ce053ea8bfd31b)
(pk 8 35 0xd3ba2596994c1e1b8bc566ed7bccc7355666e39a5b8dd32193d0a3f716a48e3be3c563e22d2c5539d9eaf7d9d5e6c71383c668555d2ae228d2f15a95eba6c27791dbc853677ce83fef732d48a34e83524de9b4bb8fb8a523c0df65494ce37b8fb4b74c84bfe4127abd7a97495585c560b4990a750a334d82aabb891efc01a1fceb090c39d44e0b379ed442e93491bb4a1536ab8f86c8e0f83fa52efb216b8ff34669571146e9d90de013f4b8962729a3c1e78afd15bc6d3de027e26fdf9eb28b0dfdef7870f8ef874bc14ef1fafdae970583f1d2642aba14664784be28e9b05425b7564565305abc3e8f6386d0578da415cddf))))))))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro c q hlo hhi h1 h2 h3 h4 hs ha
  have h5 : 16 ≤ q := hlo
  have h6 : q ≤ 21 := hhi
  clear hlo hhi
  interval_cases q
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.1
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2.result
