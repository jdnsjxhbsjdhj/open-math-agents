import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Kernel-checked branching certificate. The lane-parallel unit propagation checker on `Nat` bitmasks and its
soundness proof are adapted from the merged `Green14.W_3_15` certificates by Michael Siebert, to 279 cells and
17 blue terms. The reflection step (`foldM`) reverses every lane, so the equal pairs around cell 139 fold. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2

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

private def cellTable : Nat := 0x400356001d5000293e2f81f27be0013a7b9ed800299ec7ae000bb000db80041c0007a0010500104800079e478cf2bc5000263c2f01e677cf3bbc7a1dd800281dc76cf4bb47a9d98003040013e000ec759d53aeea4002d2001a1000423a2e81d273ce9b9c761cd800374001f4e5b95000598004f1c871ce4b8d0003d8000cc00040e1b8500020382e0400388dfb7c711bd800649bc6ee000e06e9b98006bc00334dbb6d0003f36ada4001e0d9b646e1b138ad81cc6be000d700043800519ac6acd6b55000758006440034e001e10001f34ad24000560000b001158008a1a067cd0b3d0011233ace400024cdb34689998000b99865cd1b2d000e832aca1a664cd3b246a191352c840014a000de6398d80025c0019cc5b146318931ec440034a001ba619858005118460e001746098180022400104bfafd000c32fabe1805ee00137000e680010c003c4bbaec5e1758006c1745ccbcae5000af2e2b8400262001625b96d2deb617a5acc3ad46b9698002c40035a001d30002f2cab24003b2001ed000fd8000c16057cb0abc5895d2c6ae16656cb3ab5000ae8006595855cacaad000858002715454e000f25495180038c00328a7a9c5414d2aaa640013200176529498002a400270a3a8c52145800634002f8a1a85000a7282a040022600059000e78001393c4ec9ea75000da2729c40015c9ba6c4f93527e9a1444cca5a65000568005c1304be001650005a25a9612e4ae00185000742529440031e00061001098000412448e0020c48921800094000388fa3c4811d8007d11c46c92a350002a8007740005a000050010e8008591444e0000f000012228811243e002230010f21a8610e42c8aa15001012128411641c8ba0c461052328212640e000b64090124e8012a3fe000f70008480015c0008a000463e8f91f67c0fc3dc7e9ed0005c800360f43cc7a9e50003b800238f03be000943b8ed800204000d60013e3a8e91d6744001cc739cc3b0e51e2720fe38c989c45a0e1800504002a46f9bd000c11ba6e4002aa00114368d91b66c4003ce000510000b800030d434e00028348d1800868d033e000190000419a660ce32e0020a328c91aa640d631e00148318c58001940037061984310c18005e0c02fe000cc2f8bd1ae5e4001860016e2e8b980026c0037e001bc2d8b5800688b42cc5b9642e0b18002fc001785795d000b315a560b02ac5d955000a580012c0041c5394d000f514a524003bc51945000e4142504003644f93c2a09d800674003960001b000008008989825e00218258951324a4003e449925000f71224809a23c4d91d0004911a46400298459142708980032c002da001c30003710a42400120419042188110e400881fe00143000620fa3e40033200073000380f23c07a1de00069000f480009c0042a002061c87180081400044378dc1c06d0e6360741ae001f9000ff8007f06819c348cc1a8658000e400420318c5000fb0c2304003c82f8bc1905d0ea2e07616e0016a168590f62c07e15c548ad0006480062c00300298a41505180055c0033e001c7000eb09a26400380258950003a0922404e11c2788c14045800584002e421885000bd800348400fc2087c1103d8002ac000da000780e8390761c4003101b86d00099800228340ce00049000ed062184000cc1785d000bf05a1640018c158540c82906a144002a20010f000f880001c004420001408821046104000740f83c0901d8000d81c06e00035001000320c01a05e000620581504a0a02604e000f50003e800174000b40781c0400d0220601202e001a900046012044001440380c0280504e0203c00c2a80438001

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
    ClosedState (140 - 12) 279 (0x40000180002000000000000000000000000000, 0xc8001c410840000000000000000000000000000) ∧
    ClosedState (140 - 12) 279 (0x40000180000000000000000000000000000000, 0x480014010842000000000000000000000000000) :=
⟨(br 137
(br 157
(br 179
(br 178
(pk 8 25 0x3c0bef78aa9b5c5278ac621f39de673fba272c8b7e0793eb1cf227253229ec3513df7afc4bd21f84e2b1ff79b8613f75c51c9cc79ef5f89cef2b5d254b455817df2138679c86bca623048253d88d2a27238ebed5eae1cf96525355bec566d491dac975765df7876f115bc88da652734d14afdbac38ae1b1aa633f5de5d3d3bcbb3a4f1e9b7dc34f97dabc1f29aac757673b28e2ae3522a1fbc4a726815877f)
(pk 9 37 0xd4bf1e95876ba5383df389c36bd23aece732cdb37cae0abd3f91c4e1b71154539ccb15eb8354f4a159d13f481e0b056ae86394388ef6f379299424fb4dc794996af25054dd3ce637486f9d19439abccba5365a92ca1b0d7c8161a8786a7457df01093ef6539ce659cf5c169cb4540b7989e1f7147265b29b4ba0df5b7d07b7965a7a32e56be6f8d47a955e9fde535de1d8949aa1bb39d7ad201bf0d3ebb25268afbc9ff232d2c529f7f1efd90e7915d1f5c949a158f29f3e4e27a9c3b396cb4b0ace84e523b26ef83c659e897de18e1b3693e962b59357e8fd1fa761d8d96ebe8764e737d9afc31e52d48764b0a27c3fa41b77a7d7fce6e2a1c0be5895d76939ae8874d3f57eaf216d3263357911a8c950c9231d320a88cba9f32d0e4f530d5deb6a53bd3f9cb139a6946e894216f91c1e12455f636b970ed23aaf70d5c2b9a8ac574f5da4926ac13641524919289c18e4b0c73e0fb3fe41e73e2bbc573a2bfdd08ae0a73079962b0d974e3c24a15d354a846fd779eb1))
(br 171
(pk 9 31 0xb347c143c086e15f43b98c8f122e82937e71f41223fea5734cfd44fbac64b947175b64afc72d75422f5e93b44773d0fbc6c19554dc6a0effae76bb857a1ad991e5539d2566bd473345abf11a8c350f077669e59bbe547df7d090f5f166afae98c91d2ad2e1b463e509dffdca7f595fae6059f2fdde9f250361f0e314d284bc4d1787c17b8a0fd59fd535195e29dfcf88ea36628589049aa33a65df2cd46532543badbe75b2d74b30e983b36fae9a95e57df816c18eaa94d46f71cf20bfadf26e91f69f7317dedd86a5d6fbd498bd2a8fbcbed2455eb5cefb30b4efd247d8c94dc22eff4478525c9c5d1a996a35386ab39f7152c4b348762d04572c9e55ca9966da7e844b5b25c9e7406fe668829b65d2dbaf5d0e514966586c14bad121b5ce798ceb0594c4fef16ddfbe312bfd6d17325c8ef762a0acd0939931f7b45346223eb9189cbb70ddded772ce6df1a8ebf411a892c155e0584815ba95ea673b33cb448f70d559a05a837b96c9617df928cd5faabe7735d3bf859e7465f8bc8ed12e816ef9f174b7d65c8b694f385a5d4c82a48170e799863a059190ea7fdd3)
(br 112
(pk 7 36 0x1fd259f5e4410a7c79a8415d35d8d3bf314b7d9665e1f9cc87b5269d0bde5c6e9f5835194e7c4b4d0e6ae2f0645c9707e962f7951bac10ebbbc9c97ab2ac49d67ac54745064f6cd7bcb8f5d66d920a65eec6391eeb1abfa0aa4a1dc2d2ca47096444af750e8828eb23c96c55cb0536ca6a33be18d727c984b9f708d4760af768b26fb658dd3223)
(br 195
(pk 8 27 0x3acfe238d9a6314a6ab258a73f669b8ac53fe8e676f9c599cddaa3ae847bd2f5fa2b4ffd8a1ab3f9785d4b6593fee23975ce34ecddee5b453ee3c5e7d67e5235c77faef4b0b5bef77daf473e29b49b2a1ae1d5fb3ed111a582badda9493ea6af39cba6bde8f5de3af726bedbe9411ddffd3f4728fe999129254acfa6d17b2d4dce746e0afb39e4cb3f27359bbc63a37585a92651d96a6effd823b27ffa23cab44bd0a6d32c0dbccfaf5669b8c74b14f6a3f4cbc98a17e9797abac49f5981529ff41e6fa69ceecbb2eb7cc4024c76fd106f4945b479767eaab2231d13342a7c07f194714a988c6bdeb34e707d56084db57a5d76fe1fa62abf3426589762525d4fa540ffea5c9)
(br 189
(pk 7 22 0x65a2da69d7f8dc7f6d15bdd8a6347c47731fcdb66599d81d41bd94b7dd68709689ae65935de3ad2e323d626a347debe2e8f7ec095dca69738dafd0b41a3beaf0785d54efcd57fdc94fe476d02c5d12a1bb347fa0ec1e231eeb7cdd52d93)
(pk 9 29 0x384afa65339d5e877ceffffa394c9b5375c9f4626d0539c6c08fcad8dd72ce7658960a2645d0dcd4d74dc36ffc72b93ea64da624c8b7b57c72cda8e953e9cff628ab66d0429a686e2d284d172d1ca537732f6238ae96c5fd054e7184352fd5eec0db68f496bbca0511cfd7f51e03ddffd3f9a60f4b1cd77962ecc625863e9d085be5e4ca108f25d339b28eaac7afec9a637f50edf1fa1e461a6fecfd2a36731fffac9e2a7f50e0f85aaf1ab2828f410cc9de20b874d96e88f3d308db59414ba4b1fc5c1e79df344e4b3e285ac9bbd4c6ff794aeee712c2e5b779f742ac9a632e8d4eb970d5b498e86ec1b5afde4d0aa8cfee89768218e74cf68f62a9939c627ed09fd26ad875fc26ddd4f86599fd76c55a27382a849684c8a8f629a3371fb31aa8df7e92b452105519752c3b324b8b4a6c9fd9d8ba1fd8a092e1b788eaef5c4bb667d0b4143a8ecdd5be4d72d2cbbaf542530a93e11fca09b7444d29f0ced4bc25a0a54156bbbfac4b59848edbee14cbbcd43a189d684b6534aae415335f1072673c6e77b963d2d9cb0f1df7))))))
(br 169
(br 111
(br 122
(pk 8 24 0x1694ee194e36fd9fd194494c311fb75cbf98c5f93d06ee4f99170d96f9e279053d89ea3399ac4aa73b0c3bf76c7c521ae18a74f61a94ec54318a58c896c79151112856351a659ce1139af74c73b5fac113a11f1febfd835a321becc4cb1186ba6f3c3c3220f3eb58c7f0d77759ce117d9cea84a410e37115aadd60f2390cd4e72ac45552a1df988c74a3fb7f0da6b62a6a4711e3634d3e9947b9bac1a9e29dcf5e2bc27d04d6afd7bf0887e9e733965e739770f27)
(br 98
(br 167
(pk 8 27 0x1a8893f2e3fe4f373cbbdfaa8638b94e3a0a7618f3b1a1a9b9fae1391fff86a976d71e0fce78f81f9ff4b888eef982e4374647ba9b46385ce71d48ea49710cd4e71de7e4f96c2213bcc7e465dc35113689c4620cfef87fffccfc5dac715961f9dd311d18dff29358fe461a8d19c461bff847664a94e07599ae9eb229965cf2cdce0cafc34e3cd43577444db24c47eeef37db8f7696abf57ca71861705f5e5c0852e5b6b91e7390c96bedfc9763259a7ce747cced7f3cbda126f23932cdabf3f8ce2e5b2182af5acc1d309f3e35be05d889693e7dbe397939c31ccebdb7ce77f518f04629f65822eeb4ccfc1f88ae29b9ce0ad31a6bcb)
(pk 8 26 0x36aa381ac79d8049ac2c2d58a6ea21b9b67fc47a7baa1a8cb59a6e7fc27b351af3dfd7f31971ec98aa47bcf7f2db58084ffd7c6b98cd0defc647b9e11dfe5c0fc3ffe46863520ecbbd7ddd48ea703bfeb4dc7b2d7fe6d33a3e393e8feeeb7ca7521abd59939fd09e359f6d75e9ce3f7753fe5190dc18d5566df5915498f75b8f4b888ab2785dae8f28e8ab88d67506ef93ecb21c8dd64fb9c774e232fec8736d9835bfafd9352ffc3dd1d418cf7539cbb9dff40bddc6fddc69cc205cbb86a7a95e9387675fdb4cfecfdbe13b9cc3971fc4e77561673b283dd47722438a75ccb39dfd0f74c789c2edf1d45a94f2e13d986af7511b74651a957d9774f7f49f410fc29dfe631714f6fcb88f662713d2afebba2388f2e76afe39c9ce589d934dccbfe9bed62d593297d9adbeaaaf58aee78d3b14e9711f3))
(br 102
(pk 6 17 0x14988bcf138e61296b2381139c5cc30d69d5847da39ea8ee92e173fd5b5c822b1ff36b84d4fe92fe4c5047ec1f822d642cdaf3c2e6186da6f34f08e8c1bbeaf)
(pk 9 27 0xca258885c47aa7f57fc85107ea6766599c0db5e507ff429d588ccb3986b7edd1ceaaaf3cefa8aa31594c461a888f32fd6191a7e446675798a2aa5cfea2a8ca6e196abf089ba9d9e43c1dc39b443f9cae28aca6232d57e34f27511c9d5f66209cf2a2499af28e79f5c5be317ec1fa5c34a704e19032d65157ce1d50d5fcf8825c45d0e97b7497799262d8196b234fed53675e730f13aee43ff4ed61a632e3e65a996afa54e71461e417f55f7e51d53845c222cd46feb2bad540439445da87231afcc7e6535154c33994e46354c6af39eac731ad1d2aab03b4730cd6ee6588c73738e6222779ef856dffb27cc501fb9b4c56e155efcb88e52191a308210ae2feca7fc7f1fa5c314469f6992e8252274c7e618a2269a49b053e23107fa314ee8452c315a65eabf23b9ec32896a3b55bec355f5f887bf0c61185dc7dba1e791a1efd4e2d7865508efd64570ce2551f83f07f5557318b747fc18c977e1f96afb4c661b868f3ce5c12c9eca41f6770c7ed2aa259d835a3d9c68a46d0e25e988872d1ec1b859dd75b4986d62a63e18bc1096aab79afc4e17af4fd7))))
(br 120
(br 63
(pk 8 28 0x12fcfd73adaebf18e6afb02d90d64276f78e64e35cd42a7dcb931aee6296c55d187ca3430fe4bd707d5e8faab06434b87ea17daed82273badb146b20f8ed2eaabb35579ae7a27df1be7a7750ed31ab2ca33cfb32315bfaacee8c721baca2ed1b4f4ceca43a39c7a587e31bd0e3cadad32515555cc6c98e1ed2adfced55995f9a78aabc69d4375557ab1ecc9555b86514b8b46bbf8ff715e90c3f1fcf5beef64d5e146d96ea3b4acd46c9aac5e2b273a86e23a58e5ff9b4a5c2ac74b95fa6bb05bb8d7eb0c53d2d48caf06d55f87e0b6534315be0d5f7bfda27552d8e19af5aefdc7ba1ddecaaf7deb83eabfd)
(br 167
(pk 6 15 0xffb7c359204e82fe8d64e9a9b287ebd2d886e98c34a75fb5bbce5acc1ba6df491987865dcc2c21a08c5598d65ccbde63882b8ace54bf239181b69abed76550c9ab)
(pk 9 25 0x17a7745e063b5c930f4ece6c9e511eee1785028d1ad4364cabb17ca87a460d648dbcbfa5d8bb3b0da8dda290db5afdfcc88ff9a668b4b3c559302a3475bf9187f6d23aeeee4966aeec9bbc77fd1fd1dbefc8bb4bb0c9da6a1f95e0c853b46d9ab1ae79135abf71fdcd5dc358aaf4ab7f5cde463a64b25e6991a6eb302bee2b32c9cab1fceec959243fd5ddee1aca558f543765591f0b9765ff5d6e8ac5c75e8ca61faad7e5dfccfe854afaafb2e21a85b36f8feb3bb37d76b882aca192eea2a5c365ba2f271ff21819b2df4d35cfe2f909fd3ce1c9aca6d8e94c3f552306ba6f75557c1fdff584dd30eb66df2be18c4e2f4bbadefda149cb1b0b4d4862b1384eeebed2acb423132ccb5e317745e233d413fa511fd1acd65c0a1e887563a10a5c47d1c6bfd7f92125fdad56cd28e2a7f59126726051a4bae22f272489ecd773c8efbafcd7147cced4d3b72aac14c88146abe7f2ee76a6a088f7ef70d48e652b3a530a9fd37fbc3f57915337cc74fee94ab2acced644fe86bdbc32bd344554e57d52ceeebf385bf5f2fdaf43645144eca675eaca6af7583312cfb5421f8eaabcf086feb2ed5faa9ad7be48cc5)))
(br 108
(pk 8 27 0x13cf3175f8f3afd6454a23fa1fa79910d6932191539d19d6a73aec9b60d30d28341b7759f3d45e6aa43518e2b321673af49436d336c8a94ea11109f7eab0e1e622b64169358a6d50986f3c2804f7fe43f5b3984555975d0efea8c2efe29cbd87254d05d3ec19b43f8ba6a98171f94e0a7f3a09aa20c868e8457eee9ad6299630cac94b55559a8d949e7a25268acf27a47bfab3ed1e7fd75bb4967f36f344d79df)
(br 102
(pk 8 27 0x1aef379f7cb829afdadf7d9355fe4b2824a25acd7cb20a6ba5bba044c35782b49a78b8a2ff5910a29e7f6cb7cd6455dbc31fd485c56fb85bb50d055ea921934a2b322aed0abdc4b3ba79ed20bfa715d8229713498ec8453c6baf8d6c88c8e930d13c285feeedab7ff646ffa676ba3e13a51ca64fe8d748c477763999da63b6b1ae557a7d599a67778451c98ee97932da24ff4eea557ab3472be96b62792e1faac9cc8b86e1653684f327f5ac35da5608eb3fdab484ab4b1cbed948225bbaed739fc1cfe5fc05926aef0b4ef387caa96c440a168bc4e2b79eaf23905ac410a83b0b64ca0541e184f6227383230b3689c150d7865b4b2cbec71bba11cd5e3d59a3)
(br 99
(br 112
(pk 8 25 0xf8ec2e1ffbacb875cd47cd73881fd329d4525ebe4bfdf5a7c5da512e6c384e5ff5b6c7f7346ccc24ba897728973d2fe4fb0ba7d0ebb15ae23fe6d864709f4aca60abc8572e1f9ae948594e395df79df666b8563f7d83f974d14e4f6bf5dd5f794bb36acd755a7c85a1ce1b5ce47bc4b75cb99f86453d98965336d4697bf03e9729a1d54a736c85aea67e1aa5daf7e4d0559a51de96aad24d51b8776792f90871e1f1fb4cd67d2d4a770cc88c51caedf6bf51b35549684273d)
(pk 9 28 0xee7944569a0bff497e1652adace3cd6f384e193fa629e6db4fa9d4e9ec7ad75ee9f4bbb20a6b86da63d1caef8497cd25c9594a723cb54b3046be11eb5c869a12d35567d1f8b571e9969b05657653708f7b4bb8d52fe635cedc2a215bcd24dc54aa7c3255b5c569925d36cc55a2aeb39cdb3993d817ab12f596a6d8ade47fa27bd7768325127ef15639d2c563fe0c944652bd776accab271cbccfa3def12f3453d9c981975bccdb31fb2ce8c47823c7fd675d59a9cd9aafbef7c4ba512a6bfa1b6595649ca392ac5cfa3ef6acc7d72222a4e79bf9751eabebff20ff0ebf4d31e07e9bf638b344e064cb21af65c973d0d49a97d7334ebbbef9ae3fa6a1ecc1f9826bfd0969a35a55316673591abfa4349ab4543d25afc3f2ad8a4bfa4f665f93cbdc3f5125c56afafca24547139d66feb7de43f6b8f59ecc7b37856c70f79cc778559b2d58acfa478e47d6fbeccb558d5e7b42ad8f7bc9cd3e5176938a77f5f8f4680c51b2df0b2662bbf91d52564d7ed7985a1fd0d452d96aaa96bd1c7a5e51391e2b12dda1b794931c89e8d2afb3b5f63993bbd933eaeeca7a36c4ecb3060a947351af545714563d13a7ccbbba1))
(br 107
(pk 7 23 0xd5572e9ac9a7c82c55477663c44fc4b9a538517745e73938a2cb37d21d759bfa6b87e0f90459523ba70a9d72aedd03a55a4ab2f0a21f67fe8156d99857121eecdab326a78bdbb5322a23fb44f1a7f)
(br 138
(pk 4 11 0x7f7693fac1494feed4ca85de4e6b65)
(br 98
(pk 8 30 0x79f3e14fae5d5e6459fb7cd6873acb66a3fe67e6589dfc35b215269a18fc24ff0b3596b0562b3f1392d5f09ef6a4c313e5452cb3faace725d4cb8d780a96c9c6ab1556afacbba239970ffd01f2690dbe359723fb9e09eee7994cfaeb5526436f8d48f973f88f5b197e4fe89ec8b6e790896273fbcb2d57b868425a3c4e9739cb29edf1f9d6b89424eaf6fb850e13b9c4bcfc3f322b234b379508d7b6fc53de1a85)
(pk 9 28 0x2786a875da63b3fad6eb5986a78eb0fd3c62ac9396cc3b88346c4fbb35dd7564ffdbb415d0bf89e4b76b309cb2ae850c6ba7ca8962393acc36fea5cdb738b20c3fee087f3ebb99b461d93f714b24356eb3ac6a7bb4fe73f99dafef08b6b29a2e2175dc50dd5499350eaf1c5e435d69e79d59cea61f7c35dd466d97751411c43f559f6f20f8afbc14eee36e1c84298aeec96b62dbbdce2afbc17844bd73bd5ed24b0fdae1abd70faf7ccd0babd3d7630ffac185cb6e136c864543fbbaabec4f4d3ad664d76a0caf5c2d77d9ce45486ab9751b8664415da7f3adf6a675c9778547f577578fcb9ee1a8a1b55a84142e61bbca1fb3aea9bf76455da7f3ac4bdf07d32b20aed29cbf0a897569a3cf0ba1dc21aa5b7d777efb59bfa0aa4b87460db6d1e11ebd4d32de5a5c32ed05ae73e5)))))))))
(br 160
(br 171
(br 110
(pk 7 23 0x90963607e99ce4ac981e07e9f913913857525d47ac0a9d046ec0b76d3578361fe440b7d92b5c7dd6833a5a8e6fbae88ffce90dae05baf4986ba612598cb29a4f4f847da2a44fc731f9eea208ae0dce4325484a2cad7466ac491d1da92eb491c96ca4be4047ad7728d584b85aef23a7172af74b61f978bbeb7979bed5eaa4aa62ea2ed2e1f12db6ed6b88abc0b7d99c943f9f)
(pk 9 28 0x83243a3ccecc30f831bed9a17addb370b557babe7da66b553130cdb799a3e5d6a334ee257c9d74f0a74d5e69ada4bb42784ba35e50ec7cfb01ff75196aaaca1f86be679cba79e60fd781f125bb1fab16ed596afb25b86af91ecd7591d0c70d5e5fa19d058526b75c95dcd7e453856c8f385e46ac0a92a347216ca4955b38eeb5cf34151aacd4d31d8f8d760d1fc105fe51f519d5dc6a65b86cc2ee9a595f5439e520aadba1e4973827dcacda2075ddfb5c2d64cbf1faad9524973a9414b357e3bae53a781fcb8eacd2aecf76bd586debaae8cd7aa5d652192fe612227993c4735afca747f5c259a4339c8c773d9b821fbb54661b2aaa488c0b03cf382a30ce97b753c4fd765f32ad29ce28aade45e5957622279dcfc15ff5d9ce261c5132c3f088cb5791ca55653a53ac3ccb504512353))
(br 167
(br 164
(pk 7 16 0x254f691d463e5c25f3a483f2e54c5a47532da62e896ff86e7c5d437144f8505f2d29996976705e49d86a1e0cb117178f3ba8491cc7948c73191bac93a3fa3e6703e79a50ed9d2467ab9f23e74968a50c95d3078cbd24e088e9ae1b69a7987c3)
(pk 9 25 0x338531ec1ffca47ce9796292ef08167cb0b77b857e9773856d267053ff31d867fe52c643aa392b2d7fee583c9eef1de954635bb8fec32885148b40bc7b4b867782e954c5d97144a51c0c75323a904567b2e9ce2b1df0e7e028452999fa967b3197194f80a94ce3a9f079d87529168ffdac77c781ce95ff3f08a5d61625ef1d53f4512affbe769338ec75056b85af32d897bc1e6d8ad0d36a5b50a6c785a5262b34f8488945e3c8e1dcb977632e130dc8871f9692894e8511e576180a22cb4ea044a23b0b774bacd3ee1fba1792bcb1a92a28d2aee8e299183cec24d27497ef098574e5cf877c36797e5d1d0573759e948a8feb61172c2d1743c63dac16f1e232a5de799288f575f9b6a63ccf9cee58c1a9bace7bf1582a35d58afda52cd778a61e291d996f251111d2ecb93811e170fa5d3de6eb29149a86c448ab49ac53bde6ab21a49bff2b33c97506c1bec8eed20abe3fe4b8bbcf5530c18c47e1a8ce822b6298d43529d5bf83cfcb365d561aa3dfc47f78b7318ea536570c3c1125cec4c9))
(br 175
(br 187
(pk 8 26 0xce4fc42e1abbbd2a5253708319fc870f5ff208e976ccb935348ec630f366877370aff94bb54632e8ba863520bbe498e6db124afc37cf74a4b36a773ec8a078630f75c227b7f254a4e88f286e5382f7eabd719dc25d2920e7e42c67ee6293298e6fe0f5f924fe571d68afd9fe0d5665292e94e5c525d43708d9c8a4a94f2d1f2164fb49b1d0f7242d2a52532ed9b85910c7d99743acee5948a4a7c249d1d3191490eab9a7a23b249b3f7f4fa504836a668d5904fee1a49268cc4959fbb)
(pk 9 23 0x1a6532cd722bf4ae59e2ffcaf2c73ef347b547b15f46ba2ecf9677b1a3a7c53960ea8e9bba2e74cbb1f272ceec3bc329f309442232fe6b878e16e17fd3335b67987f628fed33a1dbb1fc75ce790eb394b4974c56c33f4d4c3aa614f85c5aa7f795e3b54971fc76ccd7aa47ac50ea794dde1d121d73f0c5312fe7e473ef119a674637605f4d764ea34334c3ad30549edfc922dfac8aab66ac5090fc4696fc2ee1b154c90d56059fde4a66b878488cbff10b4ceea119d7747f25c9777528163ff9578978a5bb465302ef3d5ce67fc437668fe1e1de196c3bde25d2dd86364de5fd29568d5de2af669943ccd4322ad228c1f8baba1d5e4be62bf4b34eed587755c23a357b340b07b114876992b842289e05e4c1f6085c94cf2964d3c1151089e824336d629661e29e1bf34ccf53115bb0933495d6abdf773b09c2e85acbbcc9f4dc2678d4678777879eea33c5ced5484c9))
(pk 9 33 0xf0aef5ec2d71593314f93c94d392bf339746bca93dc7bede54616aac860728cbad332c127748badb1a74fcc559387ee3d44fccb0947c37c52992a4f03f792b3734a1669674380ed333c85be73397a7c1707778d42473c926455cbb3493dd5cc1116bdc8f959665d33c3623496b93229fd32f73a42c3a0bf9f9c677cee590bcfc2af98ea4bbdcc85b3f208bf914a62cca37993d8bd2e126e9b6aac1bbdcc859f3a0878f9c741e51bcd98ae3631e5b987c7328d44ff4857734377b96f307ca70e9790b0bc6c568f997c502e0bb98becc8586e5415d67cb2ea2eb567ba84b98293f30b4cb1a8db4bdc565315f8b3e5984f72c6c43b34aa3d9746ae6537790be1ca18328d6a1b3197371e1270cc895c6af771e2ed2cb4afd10e62f2b944ed3c98761ae98513d952b584f6b6984ba66ad26764d48e63a4ae735d24363a5783bba14ce61b078e81f5f14d2d022f377b8a62ffc7fd46574a518d8eabc5ed29ed6b3bb))))
(br 166
(br 153
(br 187
(pk 8 21 0xce1b5094376d2758c306fbc9eaf0fcfef3ab304320de534c1e3aa1e18a5c78e5e9879cdbef31d269a53d968cbb39cf8e68769aedffb39cdaa84ebef20a1dff0616e3e4a58e128eedbe64fbc76e592dbfe73654fae8e6149774c7f5764c96abe7ba79e6860df79a7429fbfe39e507c97e457297ba50a487821b20a8dae4d7957091d8320841f399461b0907f84ab3a75f0ca34126918ce11befd312f2669cdcffc4b769e2160a5d9f19f29949724ef5185dd30f7921e48ba969f709badb)
(pk 9 33 0x1da78a15d3344fa10fc864aee8779ecbb9bb8f387946779d7ac4a1d227aca90ec2d7d7b9dd6d5190c6da1285746e9ce99189c8eecfb3db8421c6e0e87237bd25d5f959f89fee3bba53741057985192d969620a6da6ef770e980dc6eaf31283f3452c436a77536a3738428fac31ba963d971ed2cabd8d70ff704e4ebe07abefe3164c9e220e9fd46e191e3b0fd5ecd5e9dad0879a72bcc0b252784b27243a057f57bccafa50eec515f2e9ec9b9b557387de699a742bb7bb84cf2864b288af9824284dec87e6b495fc545dc98dd444afda0edbe620e5ec4bc5ff986afb3f6692ea48dd9eca036f3d198dc2331bb483767e3bbc330d945abb1e794c2dae3ccb69a0f646f1f33d88d8edb7b2f62d142c67cb2f39d42cdad9c9894c4756571e0fc48883f03f35e661bbca66315f3a8ee484acfe5c1367b4b6a49bb7891bf9eed6509637775fd2c2c5079de99e41edf79c6e388310f78bfd1946f2490f4b13547c3094fea169bdb86f3185a8d7fcc55cd376f7a7c779ddd8cdf3f263cf3b4f21c147530c88a7753754f94d947))
(br 161
(pk 9 21 0x4b76b69fcae3a8b1d32b6ac98da1696aa170fb5f496399d8245c0f7f35d46a704e4c12bad60ed2c599b6bd7598e1da5b5a37048db190ecda7d64eec1377098fcd1bb96eb27f8f5ebbd42afb9b264dc546d64d8a9ce9972d1b86d43e21d95ddd0c4cb3b3685cfa4f1fe7c0ab06a1779669f97bb15e64c8b3f769ce6b47182eea633ee0783ed0f68904f79d6a25dd1c47a59a1bb68daafbba95f089f48ec64e1e2a02d6a25bf879ec8d0bcc5df24d34a7fbdee769dd98c4b5d889464d5a8a3a13d35c7a5dfca84742239e2a5aab85abcc3c223d3067447892846dd62bf9269f7598cfbaaec97de3cabcff36a078ede205a7c82430d924e9ce11608f5feff90e1d5d9576e8af42516b8da962bf5dff693254f0fb5f016826d71e645ee20a889a18cdfbb4c6f3cfeed0ec6d4bef3ac213bfc4670f6d879f92e96aae15e7d28153a79f793fa47384a58820847abb55935e796a117682a3b460f52934251e2b92c75b427c63f13496746f346eed3966b4b0f538d)
(br 167
(br 164
(pk 7 18 0x374c820e52b0b2e9b4a1054871b82d2979d6d4369d9d4c986ffe2936cc60d0a193ffc7f0b5f03848894257c441e0dc0a86f68753172c8ec9c90da3afbab6a1250cb98cb1768248f7ced33752ea1e79e34185b1df1dd9)
(br 174
(pk 7 20 0x110c71a52046853cef87b28eaca192a611244547de44115a471158bb56750d8f136aac69fd66c643b3bd74fe2e491d73d861a7935191749e8223235aea38c434d764291b9f1d615778e22e9ac44113fc90a576c8b3c1cfa5)
(pk 9 26 0x237f20731042eb23c1d2e98e33ef6766b15aaccfc973f9c312476b692ec91cb474dda5deb373a7c7fe1472e4afdac76d2070ee7c0b66221aca75f889a676f3cc56669839048e67aef930ff46ba8f9ce679881c6733fad5693a698c15930288abeffc63666d4dd3ea44923d751bb045d5ad44fc88a4908a79c36ae9d57ab3038a56a9f7ce3bb225518e2ab5933dd513f48488a08a9f691587e598ada4c33ab3da7894631f1d57fd24bd2b59a7c9771ed35f94acc22d690b2661aeeb259e9168bfe9f4714bff33c76afae927b4c645eefd3e24430ec8e534c2d72ea3a0755a4886dd5e58867a398b97664fcc623a2a5308ec8f1111c18949bfd30affaac22077fe926ea93f278bacf84a6fc797fd6612e195f358293d8881cefcffc429bfe920a5aa6eed0dad9129ce43695f96a4d1d097fee3c2223d3de20497ec5e6afab8449a5fa7be7520f18d91483a9cbd9acd70fdf249ffb7c4826fc74e5ab9fcffeac7f11769597103be72ea0aacb68d)))
(br 177
(pk 6 25 0x62528f3cf0a98e995c4306ecc772cc5ad930546e9f594739c6bb367e3bb25370e8295ccfbd7b844e616a63690d)
(br 171
(pk 8 23 0x3ad2ef20f04535b974231555ae6d84474475b286636f81321359448e3b0a0a363a6ba36d7c824af343af4afbba921a5af9e3acd64aaa929f36aebff26f78775f48e3b794f3860b661a674e32a10b589492bba389ad371293e1ce6299f14d1942a377ae8ba32d3c5d620f20f58777043ebbb319d8f3cecda9263243be90c58e6d82d417fe0a52f76f8d21c9e627792ae8ba71b3bb034ba9b9b6bf55ae449e72694e471c65757e79c24d7a30691c1a2685370d77fc7436f4dd4ab877be986b4386ee72650cf8257e3aab07a8d3e417bdd8350e140f2392bafcce32e5905e64aef2d45ab75cd34c5d0da1369ba82bcd0ebb7308fae21d082292bad764d3c9d0882bba3860f209b6cd287cc9aa323cf9fbc481f5662ac5ee608692945ef7e2ded)
(br 187
(pk 8 17 0xba365f8158dcba63bf8157d0c73b2fc6cda826bbcc395505546fe12dfe586395fb9e09166aeffe78c55636d1eaf6c76fb484c93cdfc9a36df5f956e243ab82ad223cfe1aba323b1c7f056efb42bb223abf72d245c5ff57368ec2e5ffbb3cf6dabc67f89daa73eebce36dfced0d9d07e50d19b4dfb8aef0cd35096dbe6dafcc645dbb46e4f29caf2e3b578974689ea7256c713eecf36dbbdbe973ce2ee99f)
(pk 9 28 0xa4ed4361e4a4d06ea95c76775fcf3ca4d628eeddc7753c777b9e9f172620c9ddd8639b4b9e58e53e115990dabe8159e1ca90a6f776491d5fa217f25485d6645c32bb7c754b9197680f6b15745dbb39c5262f6fea40adee7e823f974abc139d2ee5d99cb396ee977260283ef60c793dad8eb339c3bef2797172d5d3e5c5de5528505be154c97293cb396aeb34fae817271b83a4392f3d76ef552b9423e8788a9cb6272f8406fa57f7fca615ded3cc287fd25b620d8a736a6dc6e07bbd56ee34cdd07ca45594b6d46255d3ba9f1e8eab86d524295d4f8dd5c83e0b425fa985897e50d3082e902bb7bcef2094bb6eef615e21293e91eb15c3268ae754e2edae1b23ce5a93eabbcc9aab553bc482a923a0af14f0dd68d563d1d7979b49c89f4e5a1bc4f2e703d74bff7631939c8cf7d98d)))))))
(br 175
(br 112
(pk 8 27 0x1a65cf6682ed7a0c3e9463f972e33caec31a6972669f1e4bd58948c9f6b14f8635a90fc19f7fae5235de964bb2225851053eefd102ed627fb1e8c333d8d4389069d3b50ecaea1bb1e8e8cfa21ef2c468df283a96ed572b32946e0b2459a8479aba865cc893ec3cabb944cbd643dda3729698f4d13a1af2ae52a9743b4ca59a1be7afc144ee61d5d986cd23cda79cfab929692089c1525a6bf59beec8f3cd257975787776fb28829afc39f28473c25f3b4dd6f3c368de3e13e2a138374ca48e8244e463ec47ae3a1d4a2e5ed2f0e12e4e2343dec159114236bb6925828d12d925dcb05c8df64d57ac9c7abe840b0e1ac5dd)
(br 178
(pk 8 30 0xa61c722355af6533590b794b0a4d5c577228dcc640b4cb3d8aae4fa3d06c96186964a6d558e8ea0735eb9ae4eef3c9aeb8aae8c0b2981c7af3578eab9f573a631fb1afa6c89c2ab3bd4dce3969602d4c755eb9970a7c86ddee634d8f5d01e573ee5dc2639f5729fbb068c467e9a5919034fe971ba5c63f8c8cfe28fe4e6bae9cef4e1b27d976638dd72d7a6eac1359e715c6c4def1ad763046bbd769a97ed0c71194f639db1b93e31494ce5377ae806e0ab9e71dbcff304fd2e90a3d9290b5cb63af4c51b975de53f219e63bbf48bac129a7de5ae6b691cfb6c93e1755d554196aab778d4bca06c3c63b4a3e5d13c9)
(br 100
(br 196
(pk 7 24 0x12d1f2322376b9fc946efebba64cd2ea2b9751cbed1ba59915087bba223793c649768f2c3fa5a376734c873b9f3c5a3c517a9f4b270eda36425a927dfc159ed8aae525327d02cc88d12cff5466f0b98e61b25b4567281b3eb3932ee6fa1ddb642ee5b8f15646fe46e973d08c681e5771e8f8eb967f0b89c463d0d645dd)
(pk 9 28 0x8dcbad2e2828a28ba5b261a6d08ddcfa61a1cc398ca4bba693ba4e7089725ac46e6b49e1d104166a4a5bd86bd75b08e843bc984fdafb1f46bce7ceced048c99e4f8e796c114ae99c8def4572ec38e7923bbc53690f9f97fcbd41d1048fe5b29abd5486e5a5d0784aa53bb5a12373be1ce70e77fcfdcbed069a2738e5da5b4918fa6fba6734ddd2379f7785d2c3fb1e20b9fec67b966d27f44edef33a48467a4e7de4c0c741258ff7ba676a992ea477a58d76ae2bec4ec99a68775bb50e67ca6ee99c5b27d5dcf7b124c7a586949913861dac6cbb955fc96cfd2e8dc8dc5d9336b47289632d1b97b3b77493a4d3bd6531ec9c7c1db9c5d8768b26058d139e5f3d9432405232eb85cb5eb3f5c44ea29242104f42f372dce29d107bf8237753ed23fb9d4687ed2ee63d2e70e88ee8b9a30e4bdea4d8a6b1938857750e51daff55cc563f6b451b8169f39aee3b5f9a20b62d9))
(br 184
(pk 8 22 0x1e7b2847628471b857f3ddee71cf24cd2702a69df657607b96d245488729afdfda119ae73adbbe1c3e7ca1e1dab9249d3e23dcfa21dd43aeb44a18dc1f1e876e70ba37973226187ebf0b8e73aa307ab8ee852ac977753e4ebb1ced12ea8d95337a6883dfc9f58a5203d9ce06e8fd90f497df77aed9f83cefd193f614eae8dd7acd1a37a1e5b77935257626945574f86c4618f4d271275fb4eda17743b65b218c0bb867fcad679e23269759f8af571abb337b56546315971446c11d8dd4f977444def2376b50f08e1878c8f79ae18dc2bbd5)
(pk 8 28 0xdf12fbdda9972da24b80b3ba1f031a1afcce926a62ee774d6d7df31477570b46c8a6944177d595efea3156a64606d0d7a4ad7338167fca0506a5891e92e743fc9553fa3d7e122755918e5c43718a0709d052cab11ca92f760def1aebc0b157a60b0ec9897d34386bba43b84d3d1b258a4137d2c4ee5a3ebd5dbbdaf7712c6bd1fb2ef28d39551bbd544bbb57aca1d9c0d774f43c67897a61718e058733863e534eec0cad882947a657580dddd1b12c47a20c796ee9ced26f8558a31ccb760d4b2f6cf64c4b9246e4b3fb262e5de7e491f4c5dd36938afa23dfb09ffb39daeee8537774ec855e15d99d2a1a9a9f2b89c8f975c2d334f44352cc89c2dab2d6cb)))))
(br 184
(pk 7 26 0x1e621de6342422174ba7ce79499d65aed0ffe7e4638af4679539e50c5772c8c1cf9f11892eb49eead6f115d45ee8dc1a5dd5c457b4251f4b8789fed3c97f79de234d3b6c88fbbd3f64c79fcaf7794512729)
(br 162
(pk 5 16 0x35c96cf5f8969446af1af56969dea63564d24e25ab60732c7c2e9f)
(br 195
(pk 6 30 0x9e3acfcb934d67f39e3a27d2888239edf393ec5de953ff234dcbfd231eba1f8c78c703fbc69ffd93bcc79607e67cfb963a955296b93e97614560dbd063aca374b0749)
(pk 9 30 0xc7b59740a9cb293678c6dd62a2ba908f63d93232675c9f4d618496b15291db75d71acebcce589e4339179b5c442565e4ba36b3c8cf7abc7a13fc2624f044150cf31ec11dbffe10d18ae193f5de629b8529aeba6bcf949843d73fa54435355934b62e26823e53ef3ef2c2c724bb3c8de7dde6824c114c8afbac998672c6ea371c849984a3111a63231ed6076ea3cab83c3608a9bbc63cec115b0ef4b3d9866b022aea3e751ba8b7af652f4c2782e974a2d83fbc31d0cfe278d146638a611629a60d94b08ccfb6ae431cc641c14fb76f7135217dafd9332c3f13d4482950788dc51d2581de5ae77f69fcae26de8e5a4bcab922b2ec5935a3e8dd2e70dba8ea9a1e111daa638abc82a31b0457638a3e4151a5928a3bb1701e7c0dddbdd1b8343cf477aca8c8211bb3a0b9181a1788ddbdc7a09922335a782e0f46a7ab95c7a059fc6ea37251d26bcf5c55e341e4f368eaf75978a5dded24b1785d3fe441258eae19de17bb1eae8314d6ed2b92c3c57bb8441bde2f12de6c5446366d591465d3e1727ebe5)))))))))
(br 160
(pk 0 0 0x0)
(br 132
(br 157
(br 94
(br 115
(pk 8 27 0x25c1f3f5f389c4186afcfe9659af3f8daa5df7504a9cfd1dd7eb71065d3989d5e053200d695e34ad61c92bd5a2d004836f32204b48d10692c11d92f7c0ad2e4a9896e34704189c094eb20c6af0d6f91ea92744aae327b78b5d2e05add7ed1094795e4b8ba1db9d69b7651b95baee3dbe4770c1497e304a4cf8252c4b12d24923dd67e8deec9215e2533f53edf350c542b067746edf5957db89692560e6dc359243d957a7c56340fabd3e4b239fa4fd92fca49cd)
(br 178
(br 125
(pk 8 24 0x20dcec8167d32ca472b92ce917965fabb25f7de35633e1d72595d17964d5a42eefdd9db8a19eba0e03dec14725224b21d895d8d1377d2b5747717b8f7147a3905292c8d1ae534d46e2b2bc4cb1c9cca441994ee63824ad07c7241abd281ab9d91dd1babcfe1af14f0097624ea106597eaed5e3547c7231c20d3c5d5b3221060b67e0127aecfd0725d286a75272b40e20e7c270833b8e572d30d02d950e3d4f8bcfa0d127eb1)
(br 96
(pk 5 10 0x20a5a9ab48eb395a41227b521a61a24ebde554e697)
(br 121
(pk 6 19 0x731cc8ea4fd7fe0a53c1143f4499e74f91cc5fde49da629af03f20dee4f187ed370c74a202538e4fd5b8298612569dda6645241976929927e5c5ed3cd55)
(pk 9 29 0x49461a9baeeaf30c0f84cc947672bec3f016fe02d1c6449c0f906ab09c952efb0fc4191d5aab5dd2c3f87cc8abefc03eba5ce966a95f3e884af02da5649629ce61f9fa058488f398162cf0f28d32cbdb8a7d30d52f5a259060d5c9745605a481c9c03cc7542e25df95aaa20d9107f7734add820852e67ae4bf4b56973240eaafe041a86a59f4775685a79d7700906471fd6a64524e65d2e222b6e971d41ae61faca7dae47caf12e21fd5e3088a971e92a65823f9dc222a7a8de5e2b0b1dc7509b702d770efc30b89ec14b0257850f557ae09cffc6e01e304b8eb4031091ccfca7aa2aa79742e4abba5de53e435194e49b7438492e05d6b224935c0a374c868f4b7bb3f4ad124b4f82e552495b89e24cf2504b0d2e9f03a2155cd0280e0a927d0b4750fc4e26302a44b7e897a76e040ecfdf65d1dd41add69ac2c75050fd255e8dc831598625d6ae554430830231c754922a27278ac68959497648e0fc1fbc48329d940f5638662aa45e2b4160a7da657906a0d5ab2470baacc30587703aac979a14e52feab2e7add1781c0b0baeeafbf53))))
(br 169
(pk 8 26 0x52fe5b5206fd62ae22f159961786d78cb4b32247585aee4e9f3ce0edfca758b542e2274f255069f1a5b4b8389f4b6785367b57a90b40e2b1d4cf2bc68a591585db87794076f19e07120b64e96990f75a55ab903aa85641ac2ccf2384b2c91cd0e1f8d5c33e91e41254fadd24757eaf090ef48b68e379ff01d11a4d35dabc6a12e6de5343a7cdf1a9864a9f438d238ad241bca27996df1d496b86e2b0fc8e1b6547d419a65d0e379aa4a7f5cbb2f32dbd9)
(br 196
(br 43
(pk 8 25 0x4f3bb4805fc0b4f23c1086c5e12353e5d938d3688bc253d5a9f6f0ef61660c2ed14fb29b60fa5803762f6997434e6d3c6209bc9428949e6f069ab28fc6f68a4adc943f30d0c494b3fa6436870b82168d58b71a538831382e967f37d1835940bc41b28ef4c3836b9a50cdb257d812dc2a8cbf1fd78618d37e6841ab4960d2e8ff96dcca0b2ed965ba92befc63a1d3e33c4e5e107a2a61a81d250ed169809c7a589c278392d486da53e2f5b09d5647ab571490fda5c51792d0ecd3fd5)
(pk 9 26 0x38d7e3c52eed541747398a1b81c7706a1816cd1ea5c5d23a925f28261c1a5e17e882eacb694b8c768a1cbb9f46e4fe55dd2d32af2e81c144deec5ee28f4960a17439dce193d9a535fabc5ed210f34963b2ec2877944b025d009781b5024f6e2b10b9f4384e7a3417494738c8dd82ad64d1f4de4b2a1c15a267b8a9f17a5c1a4e47523bd21a7d1c89d464775a642e9f055dc773e7530d8763b8291f8cd2ba8715897765b20d0413838681620c6a87463237d29f6f06f7f21906c989d5a9f32c070d0de764356b639f48f20eec528e1f96ea9b350e0d2b344bc5257ddb4cba279157881068964c3f2989cbb2f33cb616a5edc27d4bff1842cee9733d934c98a8fe36ec8e9fca5da496cd20d9f6890c9f20cc98fc5fc670c5393c5e08595fd2f6e3fb4441a993f772ecee8724996569745))
(pk 8 27 0x174294dee483fa9652dd252dbe27d799a577b24c389e419376fbb1a81cfa0a5397546eb32c4f6f1d42edf2196dc3bdb344b32eed5fa45dc3a39a4bc578cb4451dd2408cb0a3fa88074371f59115e0b2884e686ac314cbcba1af1b88a1ab7977957ba1a94dc5c197b8930d8d594f83b6f29038de5dcc8bb65a6e65ca3c4aa65df1814bb523b32c65e997b1a9e592798e1ceee1ce3550d069068e5ed76879247d0edfca6996c17457e5d9797665cf8656f73091dc3b8d2ac831cd1c439dd6d257e531638bc6cbb2b09e569f6c721a1cb620d2fec9f24ddf9)))))
(br 82
(br 112
(br 169
(pk 7 23 0x2bc3f28aa8bab55d2403b786b2a6ecb44524bb71652b3f1e9d894571a97f204270bb723d24c375b441f557f1070615f3364a4b24e259732259aaf268bf9d166aab473f2644de1731291e58673b29bd6e95e5eac4700f77b69ae49ed64539ca2afbf8215b7580a31a6309d4e5076162ba515d91018c6d799eabbf)
(br 178
(pk 8 20 0x4a4b16f7a4b575f80b1de3005546c90eb94173753b81caf1dc4b4d8693afde56eb48727525f4c47f1aa90625e6cade35fb355e14cdceecaabe270b385dbb06ca23c696d55f6fe0eb321e79bb0676476549b20ff0caef2bf03fa4c87b5b72d54619c3af557956812adc44861ed7eab4bfd85c0179ac64419bd7e1d3781c71025798c593acab886853dc6a80bcd5fdba3f931d92ba4bc8a78f48a4de3b490d041cc95d27b9e1d33d2eb253e43be5e29555ecd1bd5d7e20cb692f35f1dcf4dda6470d373c2e749b9f66355b49a42e5ae2b7461bae7ed89319299afe5b30d655f12e5b773)
(pk 9 30 0x7197a79738d208e473c1b240f968ac5eca4b32c8e3512c3a4b39cc99da64deffc5e3d1a0dca20aa92cd439a392e5c271ff3ee6c4bc6ad5520c3076e34565b81657d26581cbf472fdcc53b36a3a653984260d1e424f4cc374bbedfef609d9a9737b0473ca4b20e5a92071cf491c5e2b1a99764bd33d729257259481cb8fda31b06ab25a6585c562f1a9dc1d8a92d4ca5c747a8fb4462a349d720a67b8a4705b3b0d71a90d49c417d05385a39060dca3b8076691c771bda8de1d1ff70ccf78b8d5a0518c7a93f0f43de295c0e8f24fc273ad166cc98327ba0de58e2a0c4201f1b7bb7bd2f65ef15da8d48c9c93199e07463d30c33aeb568e79a98d10aadba083d2414935eebada4d94772589d57370f5a6bdb44cf7144e476595f0101d7e1d1acfd109c567aada47282992f6dd34cdccb39c934ffe0d138ee0723b2b4cacab32feccfd8aae5ffb44cf6523b497b1)))
(br 100
(pk 9 29 0x2cf8a568fd4a3ac4ad032b4ee68cd9ce07591e2757e6796cbf7f0fc0b2b94a8d54e7470bd10e685681042478283d7eb71d625d03d8e2cd9a7324b5c948e324523ec9ca2fedc5d5a66586d5cb73d27cbc711d15d1c1e34659b673fd8d20fbfe7ebb511f964df159a0ab93e9670e59e564c8cb4c1a7f5fb34faca678f6492c02575699e3edf8a357471e81e020766cb97e24dff0f5d19e3d3a12f96bdd251e9b117834aedf69b9d0cbf1ea5cae4b722909351e556b45645d738c4866d82ace99b9e9f351fa4c847d2351965b68bf55f9705295dd7e4b43cd92abd5594ad57322599dcb3927149c57591a03b4cbc5d73d58b60831dd8aef364ab7096dc695cafe52214dbf8949c55e64570c96c96477927dab5948e1b54a7496d5e271ff56aa8f4cf49669440ecab95192416bf2b966be4d8835c94b4be8a5943caf651a51956442861ff62503f5eafdbd99662767e3feaf2399e6449594b3b2238d3876eb1524b14a35413c4267a4abcfecab24bf60d57878599060770d6292ae52554ed944eb6eb26d2f777e8fe92ad0699f945fe7e0c67223d9b249b6c03dfd8cfcd0373)
(br 166
(pk 8 32 0xecb6a6e8e50e1d9f51bae42d4c8692d5eadcabdd2aebe3f591208baaf567e81d3ed2bd50687290fd9357d9ae45322e1ac8984068f92c66a8da50e73e2293756ad322aae451cecc912ce6ba9bca356a5c2d258e60e5739dcb64cfd4fa672899ca9f293786ee687e344de51cdfb7bbbe5581dc0e8c0b57aa81d5797ac4b21d66adab2ff341ae66f06a492f2bad88b76ac73ca9239f8a3192ef162bf18a0957c450791f6949df2ab7de29238904fe6f079ba39dee9d0a44e0f71a7e4a1ce61d7eacb4aacab970ea9c3a966f0bafd54fecd56e0c0ecba1eacfd3f9486b3546bdd47caf62eb3787e03d3)
(br 184
(br 120
(pk 7 24 0xca06e53b85d32d2271066fa34bd9a6e1d9b6c995ce75e98b2d6b8cb324ad470eeb2539a18d68682f5e92d24325f2b8d4c34519b56adaf820dbcadcb7256b7d9a0629c18af7e579d)
(pk 9 35 0x1dfacfc72d24857713d9d58c570c30af5a336a0dd6016558a93f3223b92ae288471ad3f8165b5786aa8abb36939d3ebd0d2aec9956294abe1afd5ee8355c750755719159d913831996be2bad8dcfeb05c1c9757f45281877c7137fed0f54fe1d4af5e6505b78b76cd1d7e4d81da51f71e9f5e948f4b2cf569910e51dd6aa1abf2de68765b5ca4fd947abf553f89c8e52619b6eb3f59aa70ae944a04b394616072889745f69b07d7e4729e8c69b318a8855fb7156a725d56b5d66daff8c5b8ef9a7ec911cfe14a53fab55e05b34aeb923a48e2433ba2171f8b063ec7729c0b9b57af6bd5cabe1ae35f9496c941f2b8c72c93f379459655fd9af6389495c351c1bdfa4b2eafd127fc49f7f3c64996a83f6ac4e3bb4991e3166d7a3fee1abcafca4a65572ad7d2409d0db4ab302ce3ca4d83bcdd15773f55eadab0edf9666fa31fb5471d5cc637816bf3f92cb95a56d5d7c3bb06aae32dd3fb968841f53afd215c486ad51fd97f9ac4b20e6c5652b869868ecd4dd5f5503))
(pk 9 36 0x5703524723d5f975199f12d24ac73878bc38a3acafc765dd21fa89fadd02d5e175569318a25fb32c65841acf22d5887b4a245668e45559a55d64ba9466d469be6f8d261334fd0bab943b9166d7b259bc356fbe559c49b0b496af669dd44fcdd1bc379dd90d2badde21fa3fa6592c8d4fb8d6e07ca69b49fd65c6bf579bebf437daae48de3790692caa614630d0fc6f66adc05e227ba8605abccdbf0f05ef7d2ab4831f69aad9524df070d578e23178582e2bc18978ff14cd0343f5e8dd5bf153e942e259bb0607868ad9a920588303a7d6ee2dff3362107d545ed36212e41cdb4cfd0794e57250fd72e30d0fd2bcc816fbac547fdc31dc63b7894c337a6df603dbfaa80e1b94d32f11c952c379c55d9b0fc961a4aaf6549b20badf9b4725553780b2accf9db303ba18699e497d0170b693652bd9b8a538e2c19fcc55aaaaf030435d01141bbed8ef30b8a49abe228cdaaf4dcf25259c8771064c20de452adc55792c3786ed33f456d2003bf7b255f89ee9bad3579b9eab872919b5601933245a8ecde31c6a185df6219e97e218101add4d9065587d55a6c6cd3e2f70b5eeb0746eb)))))
(br 138
(pk 9 28 0xbf4347709038d6533cfa8fae55aaaae1cb62ab9b1cc6bb551aaa3e418ae73221bd0c8c441e99940ed3064c46c9203b9692bda3c360cb7c049bbca096747f659c8466aaa3fe5281a1ea3b884ae7d65ec4a0e7acef485af670b4ae5f15959ac147d377da0883d6b8b4d3c3ce025710f29fc3631da69b8db708339836cd747201d283d46df2e8bbe596218e996030e9dc41add832e959e4bc59a19fa658281c7164d46620f27aad6e290d5b89d0da4d27e3f791485b16fbad1f1d559960a5591f43b310c4e21c93b8878221867c947711d67e86efaac9e0f5c58351adef6012b8ebc4255a59a90b9bd9aab4c638add5c5541e4f730bbbe62730793d4721350f21afd2b80848de773fd99361aca7eb051f89324d5aa9281f460cb7c85badda8c5663b89db1c85a8d7176a0f559a9673738a3659a78e4562f0f81bfb9f)
(br 102
(br 112
(pk 8 26 0xd417c98d41b83023b9384b8c8e1881071789ba0dd9775601c358cc9320d78ac2cae31c967d7fe578381d23126c9cace30d0a1a8045c5e20fee81ad5b8b328f8213906820dc53b022bc54e3c524186828ad7a5b06e99205ea6ff92c1f70cc329c273525dbcaffba1f8fa9263b151be65559e1370a931f1ab8ad3645ec092fa5f67e8bcb7a20c74ca4b8c0b593fabd6e9abec9b8f95f94315bc7ed309577b03eca94abc1aab99568c623868e47e70e495e4b353c87c7e9fdbc6f578bd76d27371e0c3b69b2193ab04ffc8d40b60d6e8c570cb3f6bf4971cd983aba611ef858e4526bb4160c96aa8ade5f62f177a4410a9239552ec3e20e0e3e18a09a82e3f0fd2591d64563fd33ede6211bad1bdd)
(pk 9 32 0x2ae6c6fc9290fc93c364cfd0d71936feb2539e7010e6451ba79c63bcc28facb872e5da4b8d933f8830529c34ecde826549594b32b7e7c6fabd074936af596949733c74c1ce5d644564cd994b27f935e4f8d6c71362a90767561abd47d8333cecaf2f2ffa588dcc65c526bdace9fd9a4af0787ec6984f10fd96212acd33b28ae40b32257718eeb0b485e21a3a92d95bf5631eccaf67b453e8fa487f4507fb35e862e8a31cbab1d2120af6923fe2f292591e1f86a8d551c25d67ed46bd07c8a81736f162a0c6e194e1a1f9fd5e6f18e9f17020d8c93987e3b1ce5c8e65884caabbed37142ea2dee8de8fa4abe2f4f85f5ed261af752e4fbf593239f6967dc42e28de4bd315ea5cc1fd1448096b317b0f4cd26a30c0956308e2bd9705d619d9892c5d1f34f8a9f0fd2198a59012cdf6c31abc6acf10f99120906a31bebadfcdabe2b8fc9b30d1bae4cf7ce4da3a7c474b57dfd5e3f986df07ac92e48629624bb1373f64fe39aca7c1d10b3da371f64b264bca1a87ed3138832be4aaca73f8df223ce32392ecc5264fa0a24cf3b456524b35d9d8767362c9966b670e1262e7d5a5))
(br 96
(pk 8 26 0x7eab594359a3150e5324d4bb4b00c1b99a399ab2c031b4c60fe8a23e980f62af9ab06d9497968cbe50da456083466f5786b9a315b675d595636d321b4ab426be9baf6b3082570a6cdbd284b4a770bda1816b259b33f44b5a3ab7aaadd07b98e6364be9877920904d964c5651552b8952c4b0e21fce25e886d240b69f0c25cbcd92fe49b159faf2eb01ed7236eaa37495ed6668a5a38c33346a6d9114a5cdb326ae4b0d82405d64b20d6bc8179406e248db99ce9f06fc92c561f248c34103fb)
(br 98
(br 112
(pk 9 25 0x10459adc830d18ae364c25812ea1f97b6ec44b37aab2abc8e578d1391f39105a4d8def859f742911fa785acacf8aae18a0bacbf8c68fa4993dd0afa4830d03acb962776bc2c24517b413972291f1fb340f60d5b87fe2f0d5f25986aae4547c75f14fd55655970de35ecd926919f66bf310d2ea20ab8e4a9338acb7d860e90e40e8205959aaf7ddc4d2eb2baf44e7919bb499e44e16aeb318a92bf2ff49ae3c57ddff0fe52ae3b0d25b4bacaf34a6f7b47dc65997598960520c76c132c9c4b1dac2d940e3a9c8af27316797bed40957c4b164b34628f80f66f9d18c197932c97eb106b21a9091e5725ebc27baeb065f395d5e6196a6591f3758a03f4c2798fbac4bb884f5e06dc272dd24411aa4122bc430abe1a9647bfbb065a48e2bfbb47c8f87d2c1b9a32e5d5e6f5c87e5ef85a32057e16e30b9f6f7a5ce5c40fcbabdd679ca0ea65fdabe3b0bb05a5bda2f114df841f1b3414d986af60abf39d7aeb0fb2620d64cb578fefdb773)
(pk 9 23 0x5d9dd64578715aafc66509d4b8e5c1f0d01f127672d2c2df2c834968824a730d5a0eecdbc57ca37d78decaf157d9371cb90ebb2da09cb4b0226302a593d9bc9091e0f8b868c549b32e78764b391cca4c535e0ee73106f11498dd23d98216892d0d449c3d8b35a734921bc4ea4da219ab2e21077b738b24730c257a0a0f883258a64d98a4c8c8dd64c367c1063fe05c32095c7e890c5973781c1b82e3bbb21d77469207d764b9f0b75a1a3140f5f664942da2bdb115c29020ba9c0f76d139962aec48fe494bab096af2e0eabab9010d6f1486d7b2c139bf60d035862e188136d770fd7ef1b721ef4e70aeb33eddcf9c5196c78599567245fd98e799692aae63e81c14ba52e16aa3103aabb539ead24317f735c94e3b20c1a7eb2d781f463cd05d5e2766afcba831ac52ed2c4b658badcaaad8a3e1bc482003c3636e960d2cc831ff03b4525fc2be54968bac1fad2debce718abc618d70d5ba45bd992d64fe97cd424c4b2b868832d9cef9c320486437ed0c65883aff9))
(pk 8 24 0x12d362892fecfe18425dc818bcfb9b0df260cd40febbdd57c5751d5a984a67d841a9dc46280f2bb045ebd4f8ad0f717141f23bade5042b83e1cb8a9bac73b21aabe032086b761fb8b7ba1af181f2865a6e4d795e0fbf14c25b1787e6533db1570bc97a20fbade26887830e6eaec51fc16bff2af9bd5f2e32c2f07816bf07fca4a7c06412bef26a2acd68f3471e53a484ba35ba062f64c4c746a479a31faca5f2b06bf788b6539a29af698c5b7)))))))
(br 153
(br 166
(br 102
(pk 8 23 0x13b117b31a7a8c3f0e5da7d1d9351c4f6b2bebe55fb965bc3ce777960b864d33dc63aa3e5d0b4fa3b64c1729e449967c8218a16af2f6fee31868e30e8c03a09753e2c71c91cab79ebf27c6e25d7ce6d30ed1bf99b13d92dacca293b848446eb795e4d79f713683be718eecbda7b8e794968f974f3a6ca5bac94141cab29f3e89c59414f8e4ed319cc4da0d59e72687e18af683ee6978d7b4c60c9aab2187e82df5257cd28296259f5a58a89ccb32af11c054b5892bd416f004ca9afeaf5905232c15595f8348518d5f2bee65b4f1fda461b8ef365fb4ce6c40b1fdc79583518c2d5e13d4b4dac6b27b78e379d955e6f6d994975ff3c830f3bdd89cd460aaf1adeedf76b06a3578286d043b139cc166cfa27b78973eb212fd)
(br 78
(pk 8 29 0x8347590382af54652035b80816f9ddadf1ccd36b3f64a371fa498710667acbb5398a77a5d237524f81abec6499af3b590382a7ddaaf4ba524b788e59aaf2afb406af91eb1404a3058a7e7221d75fcd8cb4fb4cbf269fa3235623e99e66c86c47e846318a7be23ae9eee61e5fc7f9b078eac562abdbeb3e7b349b5b88fbfda010559399753606f387eb132d93232ed5a63b5ea630101acbb51babc153e5d57ce6fa1352c0b578c54bb57a7308a6c07c6569ac1ede00d2cbb80c1ee355906169e7aac0dcad0f7326ebc7d2ff906736b1e504d7ee019ac444b1ae4ef9475f125e7ed11c720a52ed24b5cce5)
(pk 9 29 0x39e501abe7e84f5a43a580fd6cc32e9cdfd565dd7e47d287293981d5f9778a8d24feb2ed008183e39decd814e3d4d787f20cab9b25817944b1cedda6b2f1239943f87e435927c89d18d481e964301bc43f2dac55f8884432eb14c3704fc96c9a4906ac068c66455a79115b816b8e68fd9f0ee3b0b4f39cc524ed33580c114e46b6f11cd2bdbf5c313dd768229cc20f2abe6b1cda6063993095b9a11b9fa7381dec82ab0e4ee5ec3cd7243f09c5d1cbadc8aad4cbb54739aadda5212c0f2abe6b4387e8635b2b4c06273f53eb2de56dbefb064630ed41be16ff7b669960a39399aefd7155965e29b60d9b5e5bd689697112f629391f841bc4829b35a4e537a7827b7e91fc216f38229194b2997eab21be725dee48df5e2f727293e926eaaf37e4c6b3e8371e711c835d0511d24625d23d56c98eed6168419c99635cf829d9318fe5d6923a488fd8eab11eb407f24b4f90616a905a4b875918ab1239bd5e13a61056c33d1cbf5b80ab4e3f4ad84f3e9633da70e6fb784abdfa13fdc05ab5bc1148ca1cba49ca8ddc6f109730d3623b27d5baca2322ad089455f240b13dbc536e139a49106e3093791e25e534d7b340c6529a9ed4d)))
(br 163
(br 184
(pk 8 32 0x746dbcc3a38089caf9065583857e1eadfa1daf6308928f6d46d87c20d0c3f7cdebb66ced8f9ad5e479afc6b726c769b86157bc819bf46792387877d63ce56b8d665d5edf4d35c74d6089069e126693d56df71a50ed4fb8771cdbff470165a62af1bf377a4dd195e1e125ea575934fb1348357a78fe76ebdb9360e596b527d8873b6681b89c1e3a12528fcdc9ebd98b3dbcf46eaf8e4648957eb592aba176555a124fbd16ce5f38d69b506bdd0ef5dd6a379e4a4797b3598887aea34da3766a91875e1216b860e292ae1d7b35db56f1657b25df1e21b013feb92bad370780ddab3c67d798a9bf1ba6f7a23fce2f75f8a6b8e424076e09af93701a690e4d6facabd6ebd672f654b6ae347df4b7438500e49376b14adc6be1838a57a6f0384add5aeb0523a7e5)
(pk 8 26 0x4b1ce5d564ce6b490781cdf4b1d27ade54a4671d6f9351c76cfdffb7c064731150f6522707be7953e9ac5badef2cf6465c78389f65daaf6d720d945ba4924831b70e9535c3ca6fb62df5c537bd0b7bd106c12990589ad56123a0776aca9ba18b7f9c0552939f9bf370dbbd67899bdbd956e71d4a2558af667b8a7d66b28299c2d439bcd665aca3e5ea4b35942d475d2f4ce0739))
(br 175
(br 112
(pk 7 28 0x25ca132d7e78d77f08906a4d790beca6311f896e21075a464adab19efd25fdc7303f95c79f44e3964c824642d339efa420dfa4a1f94d64cb09520d897a6833d8eba58d79a33d36ad08aacfd25b8616b35ee6b26c90933d949bc5772d44ea2b9a3ec13ebff23265ed4bdf1e6714c91cc9b211cc9ac9a31b0676107a49414b61699786b2312f1fdfa5ea59d)
(pk 9 26 0x485ee4a9b3f74c18d9ac98fd678f2cf29a5928fd12cbf5d88289bbe69863f4cf3a5bb67c725d162cf99e1c58ad37ea1d3ecd1b0edcb05358ea995ec368fa1c725d690d69acf1b897c62593ec43dd2d96e31ba8fc382a3776a5d0dc90e1641870eeac3ff26fdc4878f807d60f83ca6c190da5ce268e4f24b051c9ac76e34ac397548cbb20a58c38966eb8f1da5475a4bb7aca2548ddeec49abb8e61358ff9fcecf2319fca7dde338d487eca9cecb9ecad69699ce6b1ff719e54a3e3917dec954a4dc920c0f291ce43eb83e18fb177d771e7efde9bfeea39b718e351937aef720d41b867db86a361a3e296b60d3e169d1377ae3ed3efac240a7dada505de369b7d1b9d986fb4d0739dcd8195a20dc65566f88308fbbade79f6a5da6b26d93b5f6c5f663c3605a8c61628baefb20cbffdb1b95ab62df59eef2db05ef7f5e6cf207b8721ccf033e703acb7ccf4d1e78f9c36b1ad9c3b9f149461ead18a465367df0de7a7d0e13c627f8de5e7a5ca6b95a3fc3beede84a7c9a6b01c916d379a3c93477dcf755991063493ce8fafc227f5c41eed51b7d7a0379eb0b6b82d87cf6124afd73))
(pk 9 31 0x1ac6b4d2b483ab9706325aaf91515679ad76b982a1dd6e3c3cab533c81820c956b9d64d0e8fe7b4faee2b4edc796d7f5f51bb4a655ef92d9b255ee26d6d789a3ae5abcfa1f8295e0a7bf1e4eb2b735a78f7b262796b3e9e704eb69f57afd65349ecb2b4cf3589fc7c91eead349ac8319f6e9e43255b69f08f7f32c95d30399c4f6b70d3e01559b75a5fbca8c67a6db9ae1e36c9beec44d32e1c1bb2a06961232c20d88ad349069e3747f6194cce33f632a319f6f8cf2834d35bcf70edd2c5b05870939abd289773568bd347572286d24ad8713444d3c190c82315e790ff6afd5a7d5e8f8418f77356810c387e76c98e6d66739d3ebd12d36c39a6a6c3f25a7d57f3f9525d0cbd4a56c7f7c26e67a49253d8beaccead2092d4d4fbcf57823aec4ab6fd1956a634dcccf0d29a30dfecd63158367b7308bcf3ed5a3e4125cd6bba7c3f18ac9904944e4b5256ce8af5ece674559063fee196ad75dd655e9a9e32c949e24694d6f8487c1ce5477ec24fbad0f6f))))
(br 190
(pk 0 0 0x0)
(br 161
(br 166
(br 138
(pk 8 32 0x2be419bcd62ee655ccf09718e279ab078cf3abdd768c18d24a325d5f3a3dbcf76a571b46bd03b26473063cc235348306843c1a8c836b90bbd8351b80bc1f2c1ae1bf0b28d660718f716933c98a71f5924c2c02d341f288c2ca764c22574b9ac8e35a4cc849c2cebadcb4f28c5d6c729de40ec55242534431175dd8b8dec3d884711fcae81c15da168eeb33741dae4823a5d92eb18e3abe73eb2647119e5c7c0d10fc93d884a5de2111baad76a3f6e107821ac83495daadbe0afd2cc8c9fac12165d72da4c62a3ebb9f)
(br 102
(pk 9 38 0x6b07c19fa3947d32e32165d4fa1ec029dc353e42c396f920d23d5ce19bc4a5d930e485be762acf60a9fbb08fbb0527b268e37e65fa03a4974727f5da5ce6497eabe226b9cc88a62f9c72995da5c278cec67bcf08876cf631c858388f8ddc7abc0b0971959b04eeb6acfc96b12cee4d71b0eff3af4baa45718e63b9f64cfa0abb2ee651f2651c413919ec6b3f2ea3771e83d96d321df8c768f8e5934fc93f549c667809831c8cc851478f3a667ccf2cc093edd2cef671b98cf4cbf4e3c11c1c928c0b6fbc6be7671a48090c7fa33794ec882813dac36a2c76b91d6d5fd4a4805fa0142f3d8a524c882be90611bb8c0e774122a1cb7a65e4e6afa5cfd64ce3479e4461b9fc0aa9460b6bb0601de75c9495f0c6c547f928841583554795f7d24f19073624956113cf3b9578f069746e49bb19e92fd625cc3d8e5be71854b)
(br 78
(pk 8 24 0x768395d5cfac62bb5afbe08d5955c75a3f52cab6b35d8841b7d549842a4ea931c373759db77108e21f86f29d2ef13f898406ed18a8847157b075d18d768fa324360c7f01cee4c81eff244c9deec53822ba381f9228fe34019066b1dc22078dcad2b8fc4558678fb8aebb569e7ab51e083ad3b0181ea9544339c95d8447f972b9fbc304546abd7c0a31558d4fa5f918bcf6f88206afbb58302dc63bcd8ba3cfab1757cf76aa6f4bbc5888f03306d6311f8c5d70e9f47c5ddf104324353053ab0162b70830f8cf970692eec7df9c930e55b98765dcf99efd0b9e4c208a88487c63e8eed8ebb0a7319041b92fc635bce87b248d822974e4aae1a5c0a551d9759346ee66191eb4a6f175bdcb7df00835772441a3c0c7d3ceaa734c9763981906398e4eee38f80e470ded4d)
(br 96
(pk 8 25 0x479f4fd495d8486a83258fd57ab4076e06c95a8f237b3ce973e91c53072ee64735242c1f8d259dc0ef5b6e110fe1c374fdab047b9db8831cdadbae195dbc6168f9355608a64e7055b8ee2c776d6966fd1ce1cb347c7e0e43751f1cf0c41decfd35add26aac6f4301c9041d6d500d2e3ba5eb8063f3ef60cadd2e786d2e437ce8c6ed47c4b83dcdda992ea1b152748a79e9639c49aed564157fac8ead5b55525e7b2898605a834c82ae2739744370daa49e79dddae19fa875de6c5697baa6f75787ed74d1309ccae9b9f)
(br 113
(pk 3 5 0x1ce5c833fa374ff9)
(br 94
(br 167
(pk 7 17 0xe4b75d9060e6b98649ba8fa21eed0c8ecf053760a869723f1879c775530d2e72bb82966220e19fc620ca6357230a3e4733cc36082a5c0720c858ecd7f388fee59cb9d9064703e0e42c1a07f9c0c66165b550fdee111cb14398e237bb493f4367c678530231dc6c50e75)
(pk 9 24 0xe39759fce69f37be7279677622411065cb9e01433e8416f059fa278925cff6e02cebb70300c9f4109e3039a791e0a3bcc6f9c678180724034f9ca5cec1d9251e773e8a4592d6974f83448679dc7546e31d2e79d18c8586d3e993107b3068767f0521dba5cf387e644a6eb411afb43bc980e8e050d4ca4f18256efde1977041e9367d9bfa5df3aabb5c338699072de37238e622106afbb0c4a4cdd4e6abc61257829dc07ecd3e1164d32bb76c90c4837e89e33edcfa7984c764c754ca3d974b3bb10e48dcf1262bc6ed3f50e111a44297ab13c7f430c28738e5c7555ae25396ea671d55cf520511e8ef701a5c0499678485366c193d1baacf39dc391118fceed2cc12db962391cecdc66f7ce03053b216ed79841b5c110d482220d1eecc55766ea79df38cfecd1f3ceb0bb91bacc87214fa1dc6e55f6bde48419ee1f788c5cc7232ec540525da1267cf9322cfee99ef9cf7bb92af6bb053eb71697631c225ddba1cb37349057684e4c31520eec9967841cf82a4b26fdad))
(pk 8 29 0x15c5c6ad2b4830383eeb2cce5825690c4181c6288add25a3e119293f4869239106c110d2cb30895c723bd6d1b10960c9ce0757693e161072e8c60fd43a487d6d5859dba3e4308c94ba1d18fc4e16ab21d781639d575487b3c5191fa20eabc8c63e73a784f5502d24829713dd23de2c70670ca3558c747c72ad39db1c3fb4f115c1a35f0d9e0706a88161103e8ff255b881157b75418e5c6116be19f5c74692a4a733d21ad2d41aa26f386ad49024436e946c3788a6bc299267100fadb1c53418161e1dc395b2e0d607b88780db1d2462a5fb4a33f571c10aed265d4fe11f206ee314e070f4b9bde205bb4036e986519aee256d7a1d82393b853a7956dd4bbb7062bab50c52f20aed02d5e430d3581d56adcc1a2bc426b76a5ce79f)))))))
(br 178
(br 138
(pk 7 22 0x24f1d7974367d491cb7dcb1a0dbbbc4b69b2ee1dfec3cbb4704f9104208d994fab8340168297e3068923845ee9a87b72caeaa9e268facf4be4ce33cc928c3dbe08a79462d26f937ba5d55acd70a33f86dbe1a77994d1599d932b59e413ea7d2e477e831e6b03253ee5a6e0e0d06f9b7)
(br 94
(br 158
(pk 8 24 0x19e06e7e07de4b6869bdbae20d6ea218396e525bf1e7ea6eab3ab2647075678a4c159311bdb9bab499c8c2c311a6ea0a560533f292382b1478041c3cdb87d2ec13edd8e937ab20c21b3dc51d47b47d56537fc7d3387641d93c8c644bb2aa026ea5241b5821adaa949069bb3f3f4cebb59083b8bc84886f36e02232ec198aac06bfe7f62a0ae294816ecb77d1f51b8eaacc7ae5931d9af3f2399c32241b3c073b81120c1f02cc3a0c2d2b4496f5fe20ec452a6b62a67ae4ce3bbb43411bbf70e30a41b047f7d0e5baae4396094ae414d67667e8e169371066bb229070eacf7b8e307c8333b8a021699eb2d7379d3c899f)
(br 167
(pk 7 23 0x106cf27a3767ee18ee125b08f673ea7c0720ca5ae7e828775b35b7eddee3f5be020633c86085ee3cf6fc62dc831a0836fdd84183889760890748a5db8eaccfccf60d1f03ae57667b2187c67e9653ce9c8afa728fa6ec18ee873915ff5ec2d6f94b8a674f8492efd0837185abdb26cf6cfc77290d7ba4fd0edf1fb6e076792e221076474c7)
(br 77
(pk 9 24 0xb2597d0123d6e25ec9661c0dcb37127b00edc7ebcef72c8885bdba4731e0f9fa73b279c177c9b97496b8a03565d8259eb0b311c8ccaadc527b6badc16ee393b57b3d9fc034c87612397891149202f1033faef6e5b85238ba99339e5cd2a2bb20e77b4dedd32017eabc8f30dbe3915eb892e601a4816f91de75588fef88811ab15a5cf3972b76f96dccc139870490e06b2231c90fa6eab19ee229efa652e0a47058975d558ac3b871cbcc263d82d8ebb83dde28ba52659f70e5ba99fca9fa0a969dc4907cfd3b80845569f055da65484f12029927b5ba4552e0a528dc8e11164a4178c9f4753fdb87e5b9d8ad57c603fbe30c9698b5e1ca52e2d44a649ed56392cb3cb61d812cd0601a3d5ecf67fc9a488b4999eb2d75c4954f3e9935587de406af1fd6a55d52d97138c819bd2eaf02df07f037d491db7edc47852acc573f5228cb70fa196a7f17589be8e0b7631e1dbe8e465c63e492f1b88f0a472ad6c2214aed5e303ee3054938eacb578816116fac9c6c3a0c83)
(pk 9 28 0x154871064552e591853ebbb793d806ab7f016b64b92f65e2032dfb9714f0e42d0fc8655d180cab30b279fa2259089468f11e0406bb86127a9c47a7d83053f81667a49bd647f02df519d10ede0ff7c48a30130d5483e335c437f0fedc3b99680e5bb58451b9dd65cd830fbc844dec9a6425e44627215a7b8f7ba7d0f2492d724f89bc0f8184e93306b524add2ea607d2a57a0ef9c55b9fa8dc7565a9943b269fbb37cfe8e38f92b7597d28c220199e246b33d3e0abb0700fa529cee5122a0112bb80cf15b2ec443bcb9f4f2fd248fc037f1d5bf6ec98a64a12185543f015180bd75bd93b2cadc8fc6298080d64de4707e0fb7c483fe308b26347d9d8ffa4c25beaa4c08505c6af2bdc68f3bc30d7b72eb2621bbb48f9f8fe41847b9cbaa89e043a225ba243a14b76faab86106355e4f4fa484dd89247e1f18d26021f2d94dda112d4752e432ec611bc2977550edf5cf11ee3083975d99dae12dfab082f12d906f253b7cde92314770cce5da1ce63a340a24773fe10c771b0de0f90653bc95f2e87736fa370176e27b8f5c253e4767a9))))
(br 82
(br 184
(pk 9 28 0x12e5192e432587b493506884c5713cf689266346a28c527831027629e8de5451c5be90a504a772efe1a008216fbc5281601f3a4ca30f9ba12a193c27fc32dd386df43313a28f867fe1651886773d8c1a343da4983efb791d27d5186a3ab3c93ebc9f1fa10b86bb8eeb8a8c3b020302cfa3b4eb97643bc90ee9e1de39b2ac226180d0e971ddf61a79c7fddae321abd6e7f51e0ca328c3bb8f0891d4c26ea3e971d0096ccf30edd28f7ceddaaf0f0831fedd54a774126972df8670c1ca3c1a91420c440731cfa33d56df256c73e8fb9fa5c1e9bf2c6b3ecf8771ff49c915641cd81e4f25e3522380725da4952973e9e40abd371dcce0477c1e4a57b2b912aefc64bbca78a524fa3bdb92f6e776faaa1ddacf6e596a6f4d9f4a4418e21dd4e4be4cf1b7524fe5181977e360c2d7b4a43cb93f51d9e2538ec9109069bb7d6ea5d839fad)
(br 85
(pk 7 20 0x4a4192c9bd81e772de8c9627e0c86f287b0833a3e9836b573968e9f2eee18bc8ead4db3dbeea7d6e106763f9dd9e1bf2e761147b57983056b5b8977b4fb86359dc1c3abd8c19dc8725c8a49ab25a5d3f9f8625ead25a6d775bb865b844ee70c3c20e8c359063bf94bf1428f86775ba2d0831feb40b7714b222f0830272d1dc337c478bdbdc311c98aedf03)
(pk 9 27 0xe45591f61ef23adf3114fb790597702e16c1830d5b8a1138b6524045bb948eb6e792f158d24976499e07174ff8bc56ab5692d82c9dece229c9f73747c5187f1524c6fab835bd56974ac1a7c3214f3715a7823c96aeb890e8e021106edc531bb15176ca48d6fa2b1a8f8df820dd6a6c9e9fbfe06453be41011892d656e5d60ce2b96a4394f5589f6e8bc56342191d8975beab60a3f7fc13d9e3567269f1228770d57844311d986e3aabd5f96478294894dfbb98db8251b77238adbeb9053ec3801437d25adf09148e8fd938a3acf86767a781edf92fd01b6b7d92caeb881dba8a4c9e2ba51baded56aa9f1d48eb63f98314864b6a308a5a5c0b559bc0ec45bcfaaf92cfea301b743fe9eaf1280adc222cd580cae2188a6e1e5590fecb607e229e218448f9760eb5545075a034b83237b916dddf2ac2997df1d3eabe5b0ebfb8c9f367913e8f62a2bed46bdaa93cbc83)))
(br 98
(pk 8 24 0x1cc34ad20c437d2396d5c08664adac71dc9947bc497120833bb292569c65e883ad154836f71e438d7310e198499c67714b58a55a1fc38c755864340e6b27b15c835530d1c1220e37788a405e2addf0452e08ab80806ad654c095715cee0721dac1f1d563aad6c20cce8f9896c867eaeca39f594bfb0735759ab35a7d24255f51bc70443a494ccf59719575a37811ce5c9725b5877dfec0cef8615dd83e783b8e3fb733ea93c9062bd92cb8e24c7d3a94cfb375be185e2bbb06bc789dc3a95de2fa35ada3700876bb5187cb661947e2e5b49a7caee76e07159571c6ad734caec75052e2bb3902399d25fc4e5889065695a1dfc43541b8c39a97f1d43e1f846dce300a5eb6bc731ae5c41af12ff6e2adf963a57f18835f23efe106dc8fe2110fdefc34f)
(pk 8 24 0x11ecdf05e193202039dcf223e5d24de9b9f6cb8e6cf3d24dfb2af3fe51889be34f21c88978e60ec8357fdb583ad79573639b06e2868ffaac09369ec7392f1083114f114b8c733a65e7b3f70d771cc696d5e7d46e089dc08906996b23ecf083d2647d1ed3cfb20a8cce126790cafc6a41b33c1730b916acf15d5947d8231bfe4181fe167db5841d1b8adf21a5a3c906395ff0836b4b23e25ca4864b5dc447f4f10c099ebfe7d20c4b1ca5a0398e2d9cde7c91cd25adbfc789b9729088ec7f470fcae38d1c7320cb7f62ddff30679bb0fd24a7cf2dd08f9bc1a645f0f607c7fc5e674cae52410816e199e4bd9090887fc2cbb7def828fb20dac7f4b9f)))))
(br 163
(br 112
(pk 8 33 0x1347ed6b193bab15558161b16f2efe1ae978661aad4eb748e26a94978897d756d7cde0dcd894e78d7f6e64b4859e25e35d2a5c0b0fd569b23aefb52ed04f176abb2b0a428ac13f57d36059fc36a391c556fb30e541b4a92e390d6715ae7765d45e2b7895d569baf1e4ae05b8f23a5c4db89fafb08dd86cf45638449536e61fa31b06bb5144be23d7d906f471a0934fd0d9440711f73c4e605af33cc78e6c31eaf4deeb558904aaf020a4719f36e66212e35d8d7321a514a6491f93f01f8f1afc4225e9e9d)
(br 184
(pk 9 21 0x32d93e4ae0771eb73ca501b92af9bd564adba33e70f033126593a25439c343a37558165708b7fc86c93377b2dd57cc1645376b2dd0e0c78306c7e86e4af643eb1cf21d093e30495d0e5b788318e873c3de41dfb9b2b6be0700f1e6b26f04fbeb5bd787414dbd19fd37e62117bbe58319e79b3be33eadf6a33ec3cafc425e837640b43c6e359d2ca37b74b72905239c89bded5eb92de1ed8321ec6dda828387667a37063715e453dbabe4a3f6b40bcf621caf9bd957c72cf73616fe40d6422b747401f0c3c6b6f1c8e1b583967ee94507f887214039b2cc3c90ad53a508a49c30fe3d726e3f475e3241f10eedf3abc72e3c0b35cb60ab946e0e678fe059bb3d8247207923f77c67f88a5bed76e1fb24c30fd67af6478287dd936f7602eda91c235a6b4396fbe9704dba4dfe71cb3d8192e70c0d61631d2410b155baab0dac91cd6fbe34d)
(pk 8 33 0xec04e4fa4b2eaed4bc4d95b77d8441e3a57491a3d4c85a33d74949681d2e8f918d8202c5eaf4429537434b5318425c78e55e7f0610221886834662a15da0ed3d9740d34ad050915e614aae5374b94cfeaf36facaded4449a6e0975b74d95ef2e3514ae7a0f5589a269efd80e8e33cedd80ac6db8ecb7529afb7b9bdda8f52ef12d975ad8b7c18a5534a46c38bb254769233d92fca4b3db8f5eec4b79bb7d0efd15a495de7f6e56d795c63323a12b6a292e924c767a6c7adfbd24d9)))
(br 167
(pk 7 25 0x33d6e7d295ec86671fa3420d9fb5bed560f2ede7c90833a1070e0791cfa67bed0ec1a3e1a2b178b7116755eb8fd2ec8367e875069f1d48f572dc7615e2339ae4abd558ce754b9adeec4674d3deec1525e29e390fdf24f018913f8d640edf)
(br 175
(pk 9 26 0x2ec17ad9c72b83765eb74ba976761d9b291c89c8f49f7d5e8037f2a9da6d2453e977c6bac417a3c079ecab1ef2c4d83d1f990d6094a1dc6e58e45fae419766fa1eaab95a3933aec7a7d2b1fa24e595d0e8dc72bb719c73ecf1e5887b762b4fb8612168bc1c9f738ae9bb26b80f03e2120dda46f0e7ed681dc79ac253e442748845b1159e18d71061e11e1f10a1c0633d5d3e1207b0cf2d73d83d0e058ae2212b2a403dc7c111768cdb72d3e1bdf37c75650e2aec8c788420c168f9ce9f9b25149afbe7f2acae55f680d7623c3c0b15f87e453bc528a76b889be9f6bbcf3b54112ee7d65344ae5a8c360f9ac464a3d70d8773e39e1ca3e5fd9cbf3ced2ee086dd1819f78327c482441a689a0feb4df1b9839620d8954db8983e58225e418179062234bb72c1c071af2e0d8392f210b5c69be5b9823241888f45e7d72c79e5a0f9123e1db58e59069b33bf5ce399365acbaed2a415c9ac5e673ed9094f)
(br 112
(pk 8 23 0x11f15ce7520a92c1aacf208cbaaa49278653897d767b9841fb8956231bd9195c583057bbeeb56ec556e86deeaafb29d25cd561f33f33d342411492dd3794e12e674576709a3b07c22123a49677325ae1ba64ac7714cf5b9f46c1da5dcd2a4d20cc642ec8e65b9d8d1ee7d678ed7b72ce71cfae5e0bd9dee563e9ac15f6af0926b04351f0d8acf45b948ea9520829062b0898897dc7de18f6ec3a1db23d57dc35dd5ef79b)
(pk 9 25 0x9f27c41a5462c1928dd21aaeeeeb27c324d2df91e6df3d8c467cf84aac629b24aa5ec9fb0aeaff955c393ee283ee5aaccee72552d159ee1a7d9b8fa95bb0e738ad64df29b6097565ae58bc569ba3ebbbd8e18af57529b3ca89e5862b75e5c526b3a65b8ad935d9eb0b62acfc9edf66457abdaba535edc97f72ad3424c14d8184492fe49e3c43a5d0f7644adf5ecb7f6a34424bd7d5424b36e3ebaeecdf0f311d2dd2557062deb4c64f398af65b1ba9a0a76cf667b19efecb737a4a9313b57a8c935cc2079ba0a3cf832dd4d09b57c8f24d257f55497d2ad1098b062bf95ba499fcb0199f9f4a42231e79f3dac8d74aeb0886d4631fe4bbaa08a6add7292775a6b823e56edf506bb579b6c1a5c76be2cd58261b3be627f7b924e92fcb0ee0cc370ed6e6c8319e520a79d9ec6b990e0eef58ac8ce9a2b5d9cf93)))))))
(br 169
(br 125
(pk 9 25 0x5d7ad54638f4b507cc333cd76f8cf58afb3ec7a63a512b7db625a310ce92a35c44ed76af03a6c113b99f37348e8f4cf884478eccf35cf6a822d7c18eb1101d6c11aaad18e67abd34618ec62a1c864d578c363226d19a7af64313b9f0b147fd54ecc75c51abe6781d2e955c36885834af2dccad25d4b9c558773f96af3a3e12b6d5fb140eaf19f9695e6da3dcc859bfcb92254b9a673478b6b74e6530420c83eb896e9e743822c5372b1d674958e5e529ae5d581f3f8448f29e0c3a5b3141e0ea955c524d43248aa57d21b29732beb621a5a4923c3146d881e4ba5bd18a49ba31775057adbd59054de24cab24efc38220e1cd2aad24ea0ee3b57365597ebd9d91d424cd6d7295c89b0e268643a8f158bd766fdeaf7497bb9ae1e254957d5a31d6cdb2bb9673bad042b88aaa5d5e4795e7442f7ce75972ca69f350bb9bb49cec83b9daf7594d7155135912ac9136b55f076755c4dcc9acc885c9aac72bbf8b27647a4a50ecc71fd77257587e953149158ea25af2091e97e592fee0ef4c8f7b8d43f20a544b2ee74f)
(br 167
(pk 9 28 0x6954d35bdcdb0c536ec633e04f2571112f2d367389b6e5ba3c1e69df18a3e8af669bab27c11fb0c7cd58e2c18dd5f94cab4aa683cd6b626aac954ff93a10534b63148f3cdbbed0e2b17af55643f2c1fd6251f50ed259a90535b4c5669cf8bd891939f5c954fc49aa94ee591276e9b5fbdc8647b5c3f2bbc977257dd6d883cb33a6ba321d9d4957d6f8dd39e3e7fe9f5ec92a972abad0bb3f2b7ecd69b5f8273b2ea2f159ad2abd5d95dfcf3edc6ea2718acc42c9d7a042bb493785db8b762d37694084ea13c912b9c1f80ebb95dfd5607e052aaacdf74755ba38bc9d1371ff1f83f271d5e4562211e5c81552703a54a2d3089ce0a93ee9e2ea26a7829ad3e388eabb0788fcb9d0fc8a94e03232c1219b652533e8bd9399e6b34d4c2749bd4faec0e559e7b31adc7acd2556fa291f49d24eb135)
(br 185
(pk 9 37 0x1fced34213e85cc65c65e78314ee630ff8fc9ec1db3dbf8ea924e21b982c79910e9dc2f4eefe7165da5766b5c8e27a1eeb8100dba784d7f08292e5addfc7fc18c9edd673bed560fb5c3f0baee9e67ef3df84afe86a36f8c46af3cdb4fa4a6e209ff5307ffcfa0c5325578ffa48f4e459fa8dbeb7ad09f2ef260c1936d46a0d6e91523dd69ab71103bbfb3f79c22530f15b2e45418ca7628770785c8aafdc64283981249e9ce276bbad0eaf79efe0eadd04ff9b6ab0fd4190d462cd24c65e70f56afdbeb53cf166fe4123a215327b06358a0aa725d5a3fe1ffbbb8f5b3964104ab123a09ce734a9e11698947e00a7d58837e3551b060f6f924d10ac2fc9f6f21b714e75ba2158abf20a18fea70bfb7088e29f3999ee8d2e2f07bcbfaaf5c750ba9ce3aaac3a939cca74a111a87ef2436fd69e55adb57134974f0b94c6a922f3ed90aefe6b51b7de457a7ddc484753d46df39b04db29c445ddb67d0b8f4fe1e1fc7ef2bb810e94ec88fe1192532dd22a5dce9ccdb6f94e9a08aeeb7542713d5a7750ba1c3cdc9dbf9b604e4427af4932279c4ff3c14afb255d50ed655e175d9153223a7f5549fb3cd1967be0c408ecba49dc7f539b)
(br 113
(pk 8 25 0x1f239a6e632e11e7c4705c0a6eaf4fcc84f25e44e9bf5a156fe76027a138f3723bac3a42bd07cfe9b88fbe13dfa49daaabf5c47d184ec886fcbc3ae44f9d15832ad51a6feeaf491ad92acb90ebf9cfe4b979efb39efd5e4b8ede4e76554923a7a59645ee9e558ab3b273ce770dbdf37f5d370325c755f568089c3567bdf2791909ff77a3d4951aab1925deeafa8c628ad3711e4fa38ff25833dc4793bee99847120d59d2fc75679f9e40c625cb9a42a31d553d2fc4101ef96cc4993ae32cfd714f861ad99e9f2779e0a92af55519ff5c3a59ca9f5a6733b5ba0c986f2e31c08557ae00df87c7fcfde784ec888f47497bbed5415714f0743b726db7ce44fb3231c86a33bf1e53)
(pk 8 27 0x4abb8aea71e934fb5b34d91cea609d8809b64d23c63560f1f86a4d007e49b5a15a78fe94bb3ca5d23e9e8ae0fd3dbe03af720b68f3b25595dc57d707111014f179d2ac113c8cb83ecfccf18eb63fe9276b2414f92bbebf4d1c4aa74b88453e92af80e9519284a4dd20c6921155f25ba59438ad3771eb8b6ce70ee487856d981e0e3fe03f4d1d5b6d9dabcb3c9839855674c52b5043bf24bf604654cf1382aac56b202ad72ce7692f045257267805f6943b55a083140ac55baaf9447fdf61fb4c3eaf1595e97bf4f1055a4703f7)))))
(br 166
(br 115
(pk 5 21 0x39732726b5959af435a53e082dfbe1a9933e4aece6c1699fd5a0f3119e9a33fac96b7)
(br 125
(pk 8 28 0x4c6b37dd590ee9baf050fc638e4e772dd667bf8ee57a094467b223145286eb1fc7e5ed1e27b0c7f530ef37244636baa1df7016aa2e30e8c19f25d653abca25b0b9868dd3ebb8eab1415eeb29b5a26ab5cb4f85c0b597bbac872e3595e74865351ab8743cb3110766c3953be2c9df3c493a0585d1b95d5518c1e35ef8d622b89bfe78c51e5185107967a1e9277ebe0d5690d769f39b4dbe0af3cd6db)
(pk 9 32 0x12cbac4e6d32e4ba5389c2b0449f74bb7f48975a7f16ea8a4c7a24b8c7708aa9fc3f0794d46df29f8fb30837b7b9b64b06e494d2ccbd9dcec7ba7ce6af92d6b71677e530564c62aed46f102b25779f6e26eb89e7114c5cb21e971fc44af0533cc8afcae971d844d67ff2df1354eab1051c7a3aaa1a53d772e877935eed5c794e534b845e791c76134116b7183e31ab5e7d513c02929f3a27df956a756bcf36d54a736b6a4294f1d441af39a7c1094e3479c16e0276f3d9b965c92d48f3f6a2e51bbcf2446fe7a32491dcc896fac4f3cfe4f69bdc9a25a4a64478dc85896c646376e5acd04223bbd9243b94cc659fa9c54527bd9b98723994d9a318e59ca9cdb49e3c1fdf5242252cfca6af557bb10e7cf5c5bf7a0ec72821fced4e9149ba9ce42d8aac546e92922936a8c66323f8eea98639ded5e0ed4e93eb5954297f698443bf9eaf6237420bf90cd7b730d1be90ef8f7b92c68c44f23ef65ef8f558c2c8aaeefba63211259b655a9d9f9375eb23162ad2445593191a265494eab493e98cb5883ef318535bb7c227335c99f0735c7a5d219b618cd8b7eeb9927f5baa8214b8694f5f)))
(br 163
(br 125
(pk 8 29 0x72aceb4af730c3bb748f08894aeb750c1ea30174aa77c255274923fe575946e2b8d2f6dd2deb8bdfdaeeb40c638ffb14b15ed8ab914c42c1962f5a8d1b96db1fcf01abee6086a6cc7cf3839baac9ac4ee3242dc7b8a3929b63af6875e98f4dc34574935d5a4d1135d5a8f52af134ff8577154b3f5d9572434c7a24d651bb5d32394a290b662dd0e6b6ccb39513acb06f3dd6b9159ce035dabf820a648b753408e55a5685b3159677601b959759ce822cebd56ad1354895b35b5c9ce0f2f2bc3a1df12d8108b94d47f61d419b1864aad2ca6966ecc19cd762b0712eb957711cbdcaf170bdce993ecf9eb648bb95c2ea4ff8b29aad3ec5edd2c8fe6bcb810babef79b4f)
(pk 8 24 0x6b89eaf5775816ab4b83df62b52ada96f8445b2f5666d73e4e3cfeb908928ed1cf3766bdba255783c06956f9b6f2341a5e26fcfb8f43b3dc563cdd9811791d76b959089fc34e96e2f2d463a5d32115ba6451b8099e3b30c67d681f7f0191d653407604e80df7cf28655e5a01e3d379b1e86875369e1ef5bcb8f59d5886eb75464795d6e0f1d0887eaf39c564fd709e5b3b5ba68d6952f1ce922a4cb9ef9c92743430abc8f31bd928526252794ecddaabccf31142451c98c81baf6d70d003f60f7f796fbac9a92578692a789f6ee627b9d64b62f6b2e69276ae759a8e6c9b97a907))
(br 177
(pk 8 31 0x278754562bdb5ca57a0f8adfc8218af5fcfa209da78762e46e61ad9e68ca64fefcd95c2271e8dc7754293b63c52c8aee0edcd3764aa5b5930c829a1d96c9e7d93e6fdc31554751a6e550449e1d7f47b748655d730c0ba8c1faa9f4a80a6e923987dcf7b232dd364cc653ebb6f0876edeabc9727aadcb495180926c802768dc97b2391767c7f1dc93a11e8fee1da37bb9b2ec8e6f4a250e52a62049511559569b8ea956990f9678db92b64399f294bb301baa391eb701557f378ec9ed73c7206e42d48ad3e61bdc2b876cdfc5335ecd3e7f014927d5265866fb74fa9bac9ceaf6b0f39cbc83ea329d5ed74da548e026f293e9ad722395b9615d91a939f39c863d36cbda42552537c7d9abce7691bec850d)
(br 76
(pk 4 9 0xf520a29e356986a29052e7d)
(br 94
(pk 7 30 0x5211d4add2e7f0d0fc0661924994956b989851b96c63874459f8e558ebb4fb7d98b7e437b7d4186d9fb86f495f80d9fb1515aeecd1b8a59e6b7ba1ca66186b119ead4b04b52b6fa471f93dbe0f9b6414c6b155ae330ca22dcf80afd775b8a6bc6f030ea346ff716e49666fc544b67896fa730a1ce4828d83b6fb2b9)
(pk 9 32 0x1fdbcba7d39b4c4fd74f9d0d29c2e0f51844635a1d430fc0eaa74db94c41df0b7afe406eba6d3d5a146f0d46e926184fa9b0529c061f91ef2b0b0794d46dfaaf70b7e5f72a4a8b6aa9b4f21b7c769f4b0aa56a7b7dbce5cb84eb655e33f946c194e7f791125d0c932af725e97dbee8b6fac56ac4ccd936c46f3b2e8bcd33960b7c969fbb124c1d76fb20537ee4762daca90887e14e4f529baa0ea90f26eb546532e4063a86129ccf3e93d91530c75e2172b816b144e645774b98f59948db3b08f93f86a389f5b9ae2f56c75ad69788296e4e6444fbb1d97622a429af1a07cc5fc33d4c92ac7576d3ee9701d4ef489dee9e261312180422cfcba577313ce473fb0eb12697146e7828dc39f766927a24c67c90a19fc50551aadbe110d956f12c1a17c8df64528f66b94a2927a7d7e2f4b986538750ea55d21f92cfe1b5b92aa75205c19126345bf237fb8d236481fd3cb61a0fb9add7ea5e47530c5e4b29cc7bdcec2da916d3df407d492a3d986f57a8d4adcb9e378d11dfdf383ab7a7d67046ff71d95e5b922dbe9ae5bb74b74f97a0894b66f179af56378d9fdee25f97ce863d0edb62939a7c5e5321904c362b96b)))))))))))
(br 153
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 171
(pk 0 0 0x0)
(br 138
(br 157
(br 111
(pk 9 29 0x1bcfb2710608f96021d25bd76ac192cf88dcb731cc20d8b04279b86c2d4f9a883e56e0e6c458e770732c35b325e64276d0ee3f82b3d2ee5b1527dcb550771eb72f48336a674cb372c555859066ab74c86ada5ef153f7752083bd067de9154b88336e9938accb038d63770c90bc8187327312e5b5a6368d99616acc0e9f715747347ced5c5159dcdfb34fca873039dd2a209973e5e3697a3f8286cc652ae32fb20d1b8dadee1a90b45e61937070b6a74d73930d567c21dc3ba67cb7c7feb0ef2eed45261dd1bfd9cbe3218f2c8347651dcb53220721fdb06b313e8c1e4541f759f62577018ff7e104eede57a8d77df28c8c09c0e3a9969e7362a612eb7d287f4f20cb3f301d454a82280e2df20fe4ebd82a65ff88d3e1b2e9cc232f1688358a3abca38bfe57dbb15141256ffcdaf3e197a0362a127d23b0c6f083dbf822abe27ad49d324650404750380e5612158e81c95153863b8774f4631d256f983e175e3f81d863f87c7f2506307d3ebbb86618ea073ebcdb95ef2df0d819a86a1a89b9a86e8d42bd92f2c77239e68a514e4359f178ac0ffd9cc9f4cb1a8bcda4a9e0ad8bec1f28d)
(br 125
(pk 9 32 0x3681193b17346eed42d4f86ccb01848ec291cef42bff13a5c363904cf8314d5b076f85b736fca8c40a9a0f46f66770158997937099f84e0efd0252e3a629964c0b3f44ee65d01a37f30c49474fa417dd6ffa9b4fd09678240b1a00c590a32286d371ca6be76db346318bb518ef3fb57cfd1a0d2f00a085a5d75a5d935e99ee1ca5e8eb26ca6b8c74f88d831a5639a54832424d608b1c9d3ebd86c151baa83e0c8e20d2ed982d46eb054947518c02c8d835ec947504f5039740b7b8a4e5b68a1bbe7166c6374f9cc410757827e0a622abe4ab88d0681c77ff7595ead18d1bdd543c097aaf81e5c0d2303148ad55fa2daf6297ee4cf9cf9db44d0735269726d4bbbe18ae8bb664102a05deb7d9e1040aa6a8df399f7b0df52da5d33d54638bbea375884662df5cbdd2fcb26cc5534cf0323e0d35d491b06946f83730d5496bb56b80d9333cba27bd35c06e655068543cb0b04ea45d6d41799d1cb7aa318dd5520b164cc305071554bf48310c106f3626782b26619677a9aeb57ce4557d28b6fd249ae8e89034baed4114c645b8f6bd8267c05e4cfa4dabe73f8eeaa8fb6b852e67e535)
(br 181
(pk 9 37 0xa141d339877f65e975ae8c7d6e1368d545077d75f2f78a041a0d59b64c2f4953bbfa94d975c235095b06aa77c13b98ee3590805d5b31c79ea4edf9b920923e41dc876df5cb4d7a064900d754431f533d24c881de6b7106515c80c774717ee62749242418a2fe3bf719ffaa37598e53ee2adc9b920e81ccf0c20aabcee9f292e96fdd935c8b45ba6e0402fe123fc93ce5793b7caff580dc85cb355edd665be75d2887390fbb4df657ca966c48e2f5e8e5c51a139eaf192478177bec0b58a53adc755789c8e393e8d09d6de60370b263bb7d549b28fb849b5724a9062f75e35eb47c361dc359605afead00cd84bbcb6df36996aa26f5ae574ac3cf1ec2d3eae485bb56c770dca58a86a1b59b9751baeb18e8f8b30da8d5d189c8ba0d998dc236f84958c5b1c85ae4a5dabacba8dd18eab47dc5cfd7a2f4fb840e26e9f21af5723970b8a0724958902c2d369fca7293bbdc8ec9e5)
(br 188
(pk 8 30 0x65095cafc769747d617252a31dda99eaac9bd4e62f54bff1db8a679b4cb4f9380c41b84051b8ea1234e5dbac2cc37ab857a9f26f367d148073641851619e7cd3d6cc30c69399eb900c06e7320c0baa3f89b319554412956eb32a8188dc6bad910fe342495d6c3bd9d628907be46f9305edf92d2355816515bb055a6d555dc9d9ab95b06924a71d42d64c24bddbaaa6e8df969f70af56667a5d73943aaadf07fb9a85292cac51ced74c77a86e5c557abe9b46e49550179bbcf3bad937f0db843520caa20cfa6d79b8ae103651360426a1944cda15c556c1b7cd48e26e5038d0d536cb2b)
(pk 8 35 0x2d49272bb557c4197e6af726c694346fb018b7de79b29d0d6dc1cd3c1602c8c1f30d569bac55f8fd0f5ba5ca209e27a6bc8a37442aa17bd77b8c9e70553769aae6c941eb7384af6253af73e7adeacc2e678169b9e74ca372f7a65f8da54da5e838da77708949aa1693557985c36f20c81667accd48f61a8824a9e9921b5d540f7a3f6830ba6e59e9b04bf4643605a548c3511935f756fead52515b0b7379a031e71a3f4ed56c36e5ee2f270d5277c921a047eccd5827aa6e5d5886d48c4bd5e9576a49cab6ef518e86a5b5f8106fac08d8a955b85dad1459df9b5de3b5f1e63606fb7f2fc737148cbb57dbbd5e33cbabbcf3b1526d32d2aad28a7936eb20cafb97bb7e420b646aa3afb6f9440b4a8c31a3f906f727652b)))))
(br 161
(br 166
(br 159
(br 169
(pk 5 17 0x33f5dd7d767f550118e67e09dd4e392bd691d9f532b9359da85)
(pk 9 26 0x2b8d367f00e097754bb4f28dbc6d7cec1ab932756f8bbae9b99e5d5dca5244df76f18e36dd92f834c9f42614cbdc3c98c0b07b7d1ba31904a73f8d177c9be5ff0feb3064a12eb791d69494c9f5775f18279db57a9bb490f6347583494cbc9f48e222ec6c4179255d8eae976ba9461fc648494859e747d3ca303aed830db9b51d278e3222d2e44e330b3baabb108e7d21a89eb763b132bba420a1f59a5dd28c9ed755463113dce811575ff46e923a37722e93475f925bb83c4a968e8ea4da942ae4f47b30475dabba9ba8c0f60b118aecdaf2ed4ba0cb63957ae2ed08d820dde0a4b638746dae0af3c4f20937ac4b18cff8413aeb07b79424d5c4ce43252ea657a38eb422b89757730c15eb76d724b7cc60ab82c51f6d18ebd4c91cfa9b4dd24ba0a1a5106d5f7c4a9bfce15db4a3bb149dbd4e31115deacfd7ae5a3e754dd932ed1cbb8dc6d9223fb8eea9b0b737b0366e0723bad7a42cfa6d76a72d74ebab339e6bd8d957a45d122988a29c5d6f05311474ce1b316a4c0f09b318c88a798fe77bb78129bd64f208346cff8cfb90367751d7115e6d4982bc90555dd0b9bda9cee8e8324f5c55ca30518e678c2dee9b56b))
(br 179
(br 96
(pk 3 4 0x1edbde424fd)
(br 177
(pk 6 18 0x87731813ce5df9e3a7f30dcb35977ea05b12eedc58e57106319772527f58d64998de79b5c371)
(br 111
(pk 7 21 0x15e3a8ee72d86c9cc9f4a36b146a7bd8a709f8e35f13733ccb87e71f3e0c9ebda0f6c1ee7812a7b3379c214a6110462eba328fcaccf3109a432a72f69f1ec2e282f2b3a31d4fa113ce093d5e57ce91ed2db8f1af876e591d8212a72ee6e4ca920f7667d378a70b77105e474f24fb31b12bcacd5e3a1b35b3caf13ce8441f59c63)
(pk 9 28 0xc10a76a4dfcde29dc6d637891ffcf18abe53dd81f772081627d4e65a3d9f4de05bee8a72426f18a7b5ebe72ca7b3696d2bc99538c771e2a5db84a7f51bdc7e78def54126649a4c5e71824fb35b52371b7f0c8b7816f56b1e494f3af5f2bf1099e9ba498ca4279cbbd99f453f9e8dc53b58d6fe71a0ae810121f32cfc6464816511af8c750da8500b98d5e61aac9576358780bbb8e844b3e3307e7abe4398d35eaf76f4caad215ec439b50928e925047ce0fb30ddff1be6e1df3c62b379e5392f18a1a3251d0535d7cc12f742f5119bd564a26c423a3e850ef9e36a04268eef9b5263a487e720deebc89a2502b76aff9944618d8c53064626cd9774279f56209d3cfcae84d1f52dda7d3083667369bdfa3f928fe7ce94fd35f99ae743a9e510444f6a4c6c1b8f60df9b70951ef8c144a79d7fe84d71b1f3a520af6d618f1af66b2ef868c5ba57f3d5bc243c6829a0dbf4a33f43c5de90c7c14feb))))
(br 210
(pk 7 19 0x18a6db98b5ae5a4eec95ff608ce1dd0a6325b46bf247cee8edc2f3d5f598ddff3ba3aae4b33b34cc99e33dad36f24ae1c19677106ceed59371dd0760b9667691aecca77aadc5a07792368c8d6626dbd8d61b5be4c6d57)
(br 164
(pk 7 18 0x5df18d6da67038fa71f5a511832df105e73f46f4d6bb6bb4d79fc11aedc6b47cc5cb1db2628b6c92ecfd0d88af1bcbb66c71c92ec82576d06499eb10bf27e88fda36cfdff0ecfe0718b4b697a773b67c8e314fab9d)
(br 169
(pk 8 31 0x27e76eb888c3e35999fde862daa46d5b9d8c4a47547b31c4dab589fe36b9446e8ed6f7106c65b58564c6b076da36c99f4de5d889b1ecc3b9f18eb72947b76f09da6270deeee411b7dc89c688a06e1b533dd0f749b567b1d5da9965267b27763b55b84eea79c9a21ae26599cc64d67753ceeb76ac9a64cf70aadc7ae16b6adddab9c1043d747b1d799fd836f71bac046d99093261463ae4ebb733d263e312382e9)
(br 174
(pk 8 27 0xbb67c60ab150881c0ddeabdae4eea927d4c99e8dd07b626582208f191d8224699c1022c4df464190b47105af883c65cb8c8372f69702a9265a373b2be4d46e6f55758891c3b5efcf5d0ce7638a49f57b47b050b4a6cc62719bdae5833e0375ede7c79320ba5b459a3b04471b12dec58e0aafbf88dc0e62da3b6086da537c99664379b4bb532dd65d38c97fd327609e3045f5a5884451106e1f6cf8f0ecc4f35f03bae37177f321bf91f9b528c95e5d76e2f6c4bbda0552edf28c0832a114fe4bdd59bf9307bb7dcb97193fabe8ddc797b268e307a66f6c64861614997d2ea0dcf932cb07c5133c5a2e6f6e337bb4ba8e2618ecbdf0e08cb0b41c57bb493e7ab4480ede0b372e4cb18e089e8ee103e140e31b318905669f3ecdd4e77)
(pk 8 24 0xff84b463b172cda3b051baed79141d8ee9b5bd9c37105b726228c462de31ccf4cbb4cb1d4da3da6f2297b4f3cdfd733e054fd580e1f46db463af5cb33a7d71464379a931c2cfa0422dae31b5590d7a71141cadb95c463b977fc1bc980e26d5bcd604b585279daa2ab3fb26b99b873db1c9690b59945d6ed4fee5988d49b7a3daffae74836520eecdb40e37b102dc4b3b918ec9af71f16ca25b50212eb3dcfe822f6a2af8eb84cf2e31bf19bc1574bd803c8b37317983e9fb7)))))))
(br 178
(br 179
(pk 8 24 0x2ee07ae86fcd36af77805bcdae11fb1ca8c5cfbf711510c11f322ade1cbcf8c02bfe1e37bf41b1bfd54e8f6055215146e7cc8e7bc921b28bea7eb0c2187a6c7500dff00b7807bc8de3d8466236719cdda680270c286cb50d7e6c357921ef5ed3472bb893ccda9b71a689b3671f989ade7d0d9b72d3526b88471ede78460f6183e0dfdbdd46821ef217981bbfe0ad30a6837f639045faf5df01e1b57bfbbc1ba3b7145f351827ee3578e271a48482a68bae45057aa24c8ee35bdba37a8d5e82fb135adde5651ab83050d5cfa39e23bb69311c2bccdd944fa7ce73e66b0e46c8f647b390aab0e534621b5d7b8ff36ef060a1813e86c8e5d62b9e3cc2ebb85bfe4127905521691c5a4fbc8209f99d46237d81155daeb74ef2b4f)
(br 169
(pk 8 21 0xe26d06ef236df3c84fcc3695e97b3b027e24bb63ce379c473a8cb5e8506edce3ed11c14e462619c6ed9218c8b4e479f8f13214fe764cde982a4ee07376bd9dc469f38c6ecc9c611ed2648f77339f48aadee430472dabb5b3ee31a24c367d51b061235c15e652e3c767f1d57b6d35de6ab3fae332cb5348267aeede6bb799ceea79c2d189c8ff329b04786bd57b6aee41eeddda61b2d5c8299f93)
(br 189
(pk 9 29 0x37b7c6ffb6ba8c1eaf91ef77189afe30535f62221b499c0ea315b7d54df11231fedc99ef0e787615a504df08b484cb9bee2af6235eb4918de70490dc6ef084566764fb57276b63b07c9c55ecce2b1b0824d0f8af1df1bbc73e621ed3748bb4d79918fee3d718bcc3c0a56268c42ef815ebbcc4472719d71d82171155f1ba1848a83202869b231fb95636bbdf35c3e2ef7d042b7dd50fa10d19af83090a7e7166d5f3c6e0167a1ec8c8ac46b0a08c7b021105fca2a30dbc72d0457b291daf596983ea0abbc9a6b78b772da32d0a6779e0f85a92298cb152d98f78b26515b81dea77abd7b12aa11295da797b6f9c6bd88ae4e301bb1bc1c26b78e576bfe2409edf2264440e01dbc73beef57bc9d8bff214f2f661b8cb63bcdde12b926958de16af661b1547b719319264eca2fe311dde8126b49151b98fcb4367751c82d07708506d48111b0113d9ad7b7dab4daf706c3ec1a8cdf1cf0d9880e2d23ea5e6bd4d06c1b0282798bb7837de5e8506fc8a53dc6b979cee5d)
(pk 8 26 0x65d5bc8458279e2a673ea3d9e7bd7b6d3ca3804a7391c44cae253f1a0871aa1973211fb023def5065832099d3615182ef6d71cf9e679f94499f48ef5038fab8b7b2667a31f6c48dc767d5ed727982ae56db4ba390c5351c4739e670f0220c20e9a00cdc28e22db0c8e317d7a89b1ec4739eaa67233c8c54147653bd4fa3920bed5589370f822b26474d15266704fd3c60cc8b97148e47cc988aa4557bb5c3708a9d7fd83708e22e918c2d3e0f7dab80a9a975ecc321ecedee39e1969a60a19e643051c532dabd9dc3cdb476bda69f5c25d08a62a4f3e82af623845130a3d977bc4faa5733d3087279aff9d81ca4bb6e2692d1c456d1dcba0dc24aea3df))))
(br 188
(pk 6 18 0xb7c60733af6c456b8b5c30d76235b96d7b6257a2bcf2ecea18a6b5a91411471ddd08e53e1b)
(br 163
(br 112
(pk 7 20 0x2090da6b638bcc45722b49ae204759f816140e01b9094583c55ff4bcf8e8464bac8c8484cf36fdd0d9fd240e9a03b49893ec5c03460463682121104fdde885710641f76a65f9073d7422855e0762eb4b7670b02cbb11aa1442b8a5632c02820f86d7a0dd09c8948bcbb50a326b25c83f611941bfee161892dde0c563a3751f57)
(br 100
(pk 8 25 0x21d7ad95c0b6f9caff8052beeed456b8ea84394729369ac0e26143dbb53c897653a49fc859b40e2ee8a7753ba07216ae08f697642f04e42f5d4bbdf1b48c79ab99e8dd249a74678ede8bbf375aad08ae012f5e81c5cc2a1693a32f75c28d1960a85c511b498af108c57db7d71bb1b5421485bb5256bb2d880bc65735aef8436b2d5ff6095d1264d23a374933ccb622f8f823c75be6d7e85044da4d047bc7ec920dd9541c0af39c6eb3bc44a4240e79dda411d6b8102c92d266781ceff223afe70bb56597671b12f38a01e117d3092576462097611530f9a8d5c4932ccf3681ce4ff1f1b)
(pk 8 27 0x5ff0e5726b4ca6e14969bc74fe288e8891d821cb63839c512d432b1278cf9dbc6834bccf12d1c8538124cb88c9712bba19c6227dde286eec7dfce6b6bb2d295e91c5e9f03aec074ccb9da9ece33a0d7cecf3f8630ea4242c769bb0572526b0dab57af9c0279ca55a23774fe778396ce311058863140896eec7534a14f9290c755c415cef98a937ac71dde08af3fa19bc368fbe73937c60b0d3436b0b759e70d1ca3e374d60e4ca495f7667a7c920e3a1b02dc5e10178437ae2160d4d2b0afb53eccf2f658e5f3a65774bb8d5eef5c91c0ed8e38f040f76c4d6051c9ba84981616a3e4dcad3e37d962b5081c7175b88af9c6b2f28ae4eefd8f3d9632cbd7b1b0e2ae159fbc2bd6d)))
(br 175
(pk 9 33 0xad3e465712e2d627eeee45e0700fe3622f5ea7dc6d8ec41f62a67bd446f31781c8c9b4858737b0e5dd558fd5ef8a9f10bdf056ec63ae01ce40f6311065633f62d715bd4775f5ee9b72fb465b58e8cb3ba20d10aeedf57b96f526c981c569f1b25cda71bba20e3e106774fa678ed2ebb18c6e3ba366b3f5869a08b150ef3d85afb6f9b48c81c393ccae05bbe338f9626d73f39777315b71f78a71b3ce22839c452338b1b977672eee439659b46c33f9bb52f1dd37439106678faf44f6144f31b76169ad3222677a81ccf06d5c11a10e7969b32dae33d7fc0e9bbd0d7cb2f1ae71dd889b5ea67b9140e1682811e3038da6d43108573681c820aeeaf4cb26986740895f3daef7c8dde6461775eadeb79b5c7414c32b85edd8f9036647e97b2f1b073d6758cb4b6e0d20d3e2db689a5ef5bb0ad32465b844cb1b65c36e58233e7afb8c43e8fb8a9b691598623b906ce8941947c5d8be8c1ac7946465da50e4833c55f72820d3a719fcb88d0d8e845c2fed5cbb1cb963ab74f85a0e1785e178d576b4f)
(pk 9 27 0xc7a5c0df8d9302a8bb4cf0daeea7dbc0b243b7a5eaff9b4832f748bd8984360adb7616c4891c9ac39ea4c7f18e8c53792d50aeec99452e518e8e444114b8dab631d12629e3d727f046d7d056da36b9010a7c569a2fed3b59e38a7776cb148c42e67a8dc6aa7d291c98f5caffdd8463b0a7114c4cf1ccc8360a638237f65aee97665a16486d7f05168eef692476127d31eb976f085edf26436a147663d72178b5da6bdff04918c71ae49db933eb2c0dbbae11d119d625be7d088d1aef7c80ec0af665dd9762d179d6bb392eef499d23f959469b0634fa5ca75125d6c15e300918a3a1268acb64a16888e3bb6947d24460fa6ee414e05fc7f234932d970899e56895cb59c2c3b0ed342b5d36d2674125ffebc98d67f1acfeeb29f8d93618a4084830632ec442d29ea9c60a0fb48ac6a782530fb4cb56b59e45cb6d7128423155e90aee64c4a353c12a2bbb7))))))
(br 166
(br 125
(br 70
(pk 7 26 0xd0d90b0452eaaf1ff64d375ed765dfa89ccf23d9d936a038631eccf5dc4f8231cade5b26585bd5cb3aaed4977d2490314850edfa31bd06d7497c18bb7108ccf4d8c710b1b5d834ec4e0d9b8a574b6ba4f7c9b96188d2ec6e37e6c77032f6774342876fdb9154a477b93f40eb14b9576b)
(br 64
(pk 7 22 0xf3ca34aaf773c1f2eaf6f130c0b0d808ff46bbabc0831ac570dd4f75714841f4b8169a110918169b4b9fd5ef3e63250a86b2308a3e38831abc2e4bae30de795822af23d72491206e175ec461e06b5d7caff5a319e6fd)
(pk 9 35 0x3ac43a07054346318a46e67a481dc2c063b76a315d054dda77c623617275775ac1f1193bac3047cc4668c2b7eae20f4d81a6ef35796a01073faee9758ac124fa8155226e0e520b1243408517414341aeeb5c6d7114a4ae414753ba972cf6b015030f80aa91108c49eac308c63bebd7e82354242b92e837df3f5e60f90b6918adcf26306c09d01dcfd79e4aaa37052ea6e1ae45789cb6bdf18c7c466f991035c40577c445a898c633c0eb95c47e919e6343c3220192322cf30e635eae28dd568d34290530d7a9ba6c4686774375f26e5d0955293f40a97baec418dba06eed537d76e78bb71363e9337c12d60dbbaec528dcf0f349d18ba7135cb7485b96a4ce618283e3e57bd8711347edc4526035ed0f6afb040dc25362684475e6aa05e45093218c5232bb99ee69047364324d68da0b4d031d0eeef88fcf3f9bf5e358b83e492ebcf619e7d50937e319fa0372b2b89be65ec3acf6e85ddfaf83c432699e8c290d4d1b0c8f220aa515f4a04972e9e7b172da4bfe0dc6780d345a936afd57c7ed1ef852aeafb5d46bfe513f45605a5a21f986c4634d0feb)))
(pk 9 34 0x1c6f50078c235525933690b11163e47cb1c743a0214f399dfae599e9b89ec5bea452c1072e5760dcafb8d863f46c29dac5355740aa200b529083e0ab064379ea3010377f75de8a57fcfa0ae3d72ae35bba3cc766b1ae6ecf61b52791d1babd255f3cefedf1589c14695e5388cf3a493db63b5d7a7e8289cba061ac5dbb47cfab96fa9231904e3f3fac75090fe9edfa1b148519e0cc84bfe7eabe1bf22af38d440679cee95eb471e29c693d89c75038318502d500f8c56972bc2b1a4764c4efe61af43ee0fa9b1c639dd1383575c6c4348501f0a3499a0c859881af4c34bbce38c29b4fa676086c565ed57e84e1b3b00436677e9f53757cf3af488a632ad72ccf7a89d540e5d0d533626dfa36b59935d2386b5dbb4dc35bf853af7c297ed78ac5d1b42a88ea79c5c8ac2975d611358d2f4ec0d9b579f5d672cbb55371db63e0937609747ed51b2ecceee95ef64c81cd66f814081fd462f380aa37203d51210aaa0626921df27846ecbb3bf7))
(pk 8 30 0x17a6f038ade536290219ee53602b0b25a3ab040e2f37f1e17f99e74a8b903bff493cebfe67b8faa9528904723a9b484ded31b6f935fa1a4a8cf017ee5a33d45f745e23f151d02c469b9f43b8392a07f50547367063dca7bdce1736935438f6f0777411bf4ac1b1ae592477456c5cb33a54674f26dfc5e737994a3851d871a889bd629174d8ec8354563783a4235d8bcc04a546411cbdc35fd8303a115cd54d84a5c04a2fd22a90a783ab937afc252e55111bcede602fd6fbdc35cbfb1424f055bf544777a42b692937c1d7406a799e12b93e8eed57144e37ddabc5e3923af46f0afba31d5a77338ada5cb57))))
(pk 0 0 0x0)))))))),
(br 159
(br 130
(br 113
(pk 0 0 0x0)
(br 125
(pk 0 0 0x0)
(br 153
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 107
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 103
(pk 0 0 0x0)
(br 164
(pk 0 0 0x0)
(br 115
(pk 0 0 0x0)
(br 131
(br 117
(pk 8 32 0x2be291e3a729a6e541b4e6186d7e755a691997e054dc667457672176a9ba5418c66a28ad046db10ccffbe1d693b348ccea650457d349887fd2a566ff3c9a4a6ed673e5daccc72d6bc7f1f8afdda98053febd66fba693abc9d099f4b529b4d5a8e2d4135cde2473309be890bfaf98f3ef905eb0d2bbb35ecc30fdc7ae424e9feaf98f5062723ab4a65aa895ebb59976b358aad5f91923b4dd6532cfc9cc2bcf31e9409d76a5d67fe94dcc4d2143659e528866fad33fa1994be02e95db1529c7dca02f2ae0501549cf4abe05a16ec5f0da6e695759996e998f0fc4408e9199cd3eb32d5e26d87ed717c4e63cff5c95ffa7919aecc4c796c1e1b17caf570fd5f32d9979be9567b2d986025aa3731ead5f8c7178a49511474dc4e2bd7c8612e7)
(pk 8 38 0xb7e515788a424134ffa736ba84f378ca8ec369f1399e7d3cead3fd6cbbab2bd1d46287efc8579523a848f05532135f94844e8a6be63c9a3fe49765e2880e1405ffbc4faad4926abe7f29e513f94be65e387d67b791dbff31e6fdfb1539828ff335717c9afe84c2234530f0af1d7f8d73805ca32857f55a7d0f12d371ca43f51bc9fe7f57c4effd7e472fc8e6d3990c4e53a576924db3))
(pk 0 0 0x0)))))))))))
(br 138
(br 166
(br 125
(br 165
(pk 8 31 0x209fc4d70cc8a49fcfd4ba379b25442abbe3b8fd1126c32556b047cf5dd4560d5a9ac1afc3f33c0ec14429b0451508f7c11bb81651064820a10c6bfc26cdad4087cf5502358440b30d7ed39fa9b01662aee5d25a3aaa242839b4d358e2735dde780fb8775f8169779e111d4d68dc11ca618e77a4d8d28c3226e4224bb5193423ee09c1b492daf846c1b5c3c388a827ebe71d477df5fa492d358447ffb848e928221e73515e7b062e0afcd9b4cf608130de7eb85d7108fdc1554fd2ff8384958037df9b3f555832562a11493587cd708d371cf0504d7d76f9dcb694d47c8c982e60457e846195560c968ef9888449fea0c0e671c55feb)
(br 120
(pk 3 4 0x134455c24af918d)
(br 64
(pk 7 28 0x6f4566450450d08bc8cdd355f2095f2b78ac6b88e2d26043f2b83e6dabc942e0179080575469b919369a0fac6344d6184ba6bb9e5a816e1a24c6284527e0f9b61f97515b49abcae05e79289433f5d6f3)
(br 102
(pk 7 23 0x62e6d66c221fb4e46059ec14789366d3708a19af5e1af36072802fe311a9735ecef80536af2b00504321193524222e6939845faaa2690c343f4b96a0a6185ce6d6f308c1be29b91970c0436d2ae37d0c2273799ad559c4df709)
(pk 9 31 0x71155ae166b5eeabe23df49369307d7108ea82aa29cde66d857c070315af63fab574961340d66fc8c4d5f92d0cdb025fddcd7aa00aa9dd48d822226c0aae59b948a62823a726c7e339c42be9a4603d8e2b89068c09737056503a7b553f5e6411dd01c179133c7101919fe944de6ebc777ac4357cdfa357060814d6979e21ebcd9a43210e6c75690d930b914a2d3abea335a8a73798e237ca44d28d0e6ce60c899168a012b79e516445905b24a409dd79e849b85aecce1b39c3d9370aebe5d3baf3ce6ed428b99bd20de52bfe63bab591886a32beb899e0770cdb59014a57f7d5c57d5de7808ae0fa508c0c77bb80657af1cdaebd87e0abcc9a4b47558c0b6086ca2a301bd7f584d5edd65d5f3b172c4e1b2ee219375c56270fcdfee799ce61b2bac529e1ec06af111a2186211cdccf46eb14560a9272d2c236b4315c45e792b914e634dfeb09b91a8dcb251a8f9c4ebaf3f5362e3cc1dc082ab4f39457e97a28c55c5a7230fdd6a7ba03db499b60f8ad55be8c6f3cfd338955c48aacadf358082b3a8481d1f77467d8ebb0eeae24daf8ac3f569fde2bf51986575579e82461736c02060c69bf7)))))
(br 113
(br 74
(pk 9 33 0x8d462ec235d3f4829a8f87eb1510b4e7f7195da4d6302315e7af755e0135d37bd9481d765a91f58d468205375ea171fd7657625dbba317e9c45232cfbe4dd1f58a929918a977a974150b80ef50d09157b233f4829ab155f69caeb8b49ac605c66736c3f579dda287aefa3e82619dd5d9fde3562162095cf1b1ae5eaba7ae081c1726e93f5f39371fafe5703ac6c469577745131673a0069abb424c8c4eb1b980b0f811499afb04987e977880ea3573396a6db5dc60fabc2f830c5fe513eae5460a486be0f95f57039fa5601bac60aa216b8af7d567e9cd4557dc66760c4c2302306ee5b8e9a170a970fd4dbb09bcf558e890d26e7ef85c8227d75eea8aaf83ee58ff5709abc258326ed267ed1918ce9cd774250899bd9ccca012b9d50f9136cc1af97129d42ff5d284ffd8ec192d6b80c7f7e8c3399b662576fdd8ffa32ecfd073294e0198c8eb938e744e084e5a5a8dc0a7ed9176ec8fb1f9)
(br 111
(pk 5 13 0x417fb2ae463ae2e58e84c82e5abd42675fd7d5572040edf)
(br 64
(pk 7 20 0x71cbabb147e6840b59054054d2338fae57a0b1484152d5460ca857107cce6dbcf57b8dfc268fd7f23bf188b9e6c604b1b8c5148246b2e34d1fa247f1fbc5e797f5f6b85d86242af9fa04f36313)
(br 123
(pk 6 22 0x3f42bd5ff958c096af156b4e0ca42d7054f3464d3962612101853ba693bb02bf12789d13d56a33e90b33a84191d4b98b5cac5df50a610a7f4d3cd0a8d76b19e3e7d5)
(pk 9 29 0x14e340b4957d1f5eac9cca258dfa07693ba2bee6c99e731946f7aaf5582a92ff28963b97bb8e1cec764df1a472c2c6db1e5156fe175fd344e375631b0bafeb1e92ac9a0e774e8ff2bebdfb9cc4ee39da8e790b7cebd9dd2971c4e39d8df441e589a57c16b891cd3720f9dd34a8b284de5959cbdf1a06b8ee3c4ee6e59d40e265f4858dd79e525ece9dd1b1cdfa140d7f2acaa9a0322b5c9e93f5f95a0d7fb8591c84035590b291b311492a20d936f604884f771d3184946be1b5ecea5eccf13dc851fe8c872c689dc7295c85b21882f22848a4641c2680bcb25aed54252073f9189b7b07cdb026227136ab9cdc51c8451b895fe16623fbf4ee80b7b6081cc408a3674524ece37c7542a36c7216f9de42b3fb8ef7311534bf735edda852bf541d7f23bf4ce134ad894461e083f63f552d2be134c40b7cce475ec636ea84cf1a0d6329737c9c7fe395ff202eaae91b838c6e7d4885211719080c1f7baaabda4da70069a25e56301b214d2955071368c736a9bbe57fcf13dfa39d59e59c0804eeb4a6e172d4154855fa1bb)))))
(br 157
(pk 8 26 0x9f54e948c714f2dbea1018164913e42e4a12131dd5e2582ae8e9fdda98af4e67e896da0715d7b5204b19fcb181259d89a0185293681de262731d2fd8624a95dd5ae5acd5231e4efb8afd8cba1360c86176f9548de2bb80e64218e22ba52e86c73f2df15d8aee3a993c87c570b80c9fd605f7af10c11a1bcd8629d1541eca5ee9615c2e45436f31d11a854bf9ee4a02d7ab85c629ef12bc86743679539374b2bf0614bfbcdee462d0164f29c1570b7fea320a0f6df1388c74fe1695ef301dfefc2ef74d09abbf90fc2e576fa8c177fb18d3ac068953816af03bc5be7325033ad8621d6a831c4f3ee75a91ef435f3f4d2754bd9d0bd59e65758c244658d2c3c7e83c13a786a5d1bdf849e40a9bee43f5)
(br 179
(pk 7 31 0x1eb4267691186c2453ba731d26b58442582b4e571c265211f3ccb7605af7895e134f3cd89eaa77b9e20a79e96a29342f51da6e7d1d5821b259950cb536c75464d1584cc41e53bc5efc627df9e77235ab8932839fc8203)
(pk 9 31 0x2588c4b2e78da40f5255934156b89cf3b8cb8ff538d04f52312ebf541183ee586118b4bb9b8b979bb3b0e3bbf550a497214134b72f8e2f40cc139bd5a495c712f18c1b99ddf3422bf8d34d2af1358c0b2c77e095788975370b8112dc6117f28cd2067115faa7407ae0bfa933d5e4e1b5c9f4f5d21db184d51fa7a8454aeda476c1f58ac13b39ad931d99e1b5da5896120585d5ec312c71132bf3706f8ee334bd40692c9b966b2586c56e33ea6e153c694b5e9fc0b5facb961fb56460f3ba9b94839544a9fe20393d42bf487dc18b5cda8fb48880f6b1a7abcf2fd34d0bcc4f4d6f9dd09aadc679bb572cfa142257c2296aa3f6e40e6b18ebb12e91afd6854628e09bef2ee9b671a689ad26da789e2ea066e18eeb28a4af49ee581c0436c448059ad3ce2359fa8f8edcb57c0b0136dbe133fa0858ca24135b04240ef50525a6e1369aa9e7450f925358324d6f9c66b6fabea10929cce632b1bd6a83fdccb46760c9e05ea62f13f9543cbb388e91e51cbaf811aa040ad6a28324171b06ffd7220d7ab8f21ddeb19e3ec1064f3d4501ae9cd834de84940aa3315700d212300d34744b5c827f43)))))
(br 112
(br 111
(pk 7 27 0x3b80405fe1af9d93139b5a77a0a1dc1d8a8c796699cec81b7a575e255fe57dcc3b7b70d77aa0c46bfd640ee3aef83172ff30601811dcfe231aa24aa59ac18a358347c6381cfae31cee28e2f33b4aec3611)
(br 157
(pk 7 22 0x137630b52aad0b892d8c0bbc1ab23bb4ce9b47667aaa548f5e1735e23bd1ac42747593f40e6d255363b9b40e72b88c74d1f2b03566bcb336149b0ee19de8d4d06937dcaf010d1ddcb4dda60a477ba555f520ae5404953333c3bb985d73ea120d4b)
(br 163
(pk 4 12 0xbb49139fc0b11d52afb8457ab23b0d)
(pk 9 29 0x3a14c7a49c8a78a51ab74e512c4cbdb4f1cd3a630c717285671726702b1ca6d3e80549735abfbb12b27f0e4a444b893808bcc7b3857a6073eeecd33b09d899e4d0277e52145fddd9148bd779463a4c57ded8c57ef620b11583191803993ceb1bad76efd2231b395b7667b4cc46b0ad26773c16bc1199691d135467258535e4b0a3b2a8ee911faba6bfe29b2c1ca8a1671d1ca65c662552f1fff1931e920a9709b8c2319e7e47ca17956ec6607b085e5258bf8e5d9d8c472a405bb4d0a167138305673a62e4a78ad32a855ff1db072a36095785c3a4ee18cc469717844116760c275113d89986693c8487e13992f59ccf30d5a2fe3cf35f1e6c61b79e3a7679b2e3b8dcc09358ffd7d834bb8c22b904f5b499869085c67eafd7885e4d4a9cc4d130ace292a0da5c60fa630394bd40626d695f7e87b47b18e5136fcb8c727f5188c245c85ca01449cb8a1b6b95997496457e78c309b39633fb8da648045c7109ad2c30fc33f1d1f290257e54a9cd7226d9187419d04da57e092b0f97e3a035413349589d7a47ec67f08ce2ef04eb41f0cf8c12a233d50cc7e090630561d7c9518657eafd9b))))
(br 165
(pk 8 32 0x9afd1fc9a0290975834c6a290cce470ca77ca9fe990b5edae0735c4f4fef5373694bfc5e774dfca19b9a6816ec694d7e8ffa30ed50908d4d793ba675db2e09462b4b52a09ea975c7650dafb19b2587f8bd7a9569618419b6baf52aabbef3c0576ca67359cfdcabd61fe9a470f508178c0ba6cce437eb7dbc71e93fcce3bebee6a7eca47fb1be1202ef15bf5f65d0d25bdd95e4441193845c6f753f2a812e94ffccd68dcce47ab0a41ea10a6f15868457a77)
(br 184
(br 175
(pk 6 29 0x53fb1b10399e6c0b07c61bf4143f56b484c2ef731e6b5ddf62f7192a841eef26ecbade614bfc0e5a928a4cc7abc460cb06eb019ac73c36ae11)
(br 99
(pk 5 20 0xaae3552360da602e35d84b3ac85dfa1d5ec054a84abdef72cab8db1a557d53f79)
(br 157
(pk 8 34 0x57a648679d0c0b19a3e3bb06af805f4031a795731531ca7e3a26eb15d3754cf378ae94a20f15c5c33127dfb88d437a0d07002ae366e0d6d0c5e5def333c194dc0eaf2a4d04948c775a488de49a790353f0a53fab1f6577bd7b151193450fdbbea95f5f3ff03135ae3b7e134ecdf3601a6fc8c4c1a6c1e34c33cef331e58eaab5f6c8f2334959b18e496af6272e46d1ec9b31cf22e1d69b13799eeb2cbeea83c949af376a955084bbc46fd)
(pk 8 29 0xe9364d9361fa6abceaee0f929afe61269c0cbb87a84abef19df5fa0efdd2901a4855f9f40b4209b38eaf3caadefd72cefb2097157ed26717026a3d64fa996bbf476a8deaf038958dcbf3243c77bfd8d2b3555f1d4d9e7496b824fe9b1765ed2775374d2eabe15c7b8ef7e30d033f7a6ea80742718bc75215e9b6af1d535fa3881c3f1184cab64d7e3869bdee043aae5ec772b84a1936137d8ae3a7702c1ee372d42ef11bdde23f44d1423693392b8c34ae138303ee91e333efbee44c218cf38639de13993e8cd427dde357e126fd72d64fbab276063173ed48fdf3c040baae38695fac5c93577251dabdf66185c4dbbd498f62a2709b8f38c0d2429f74bc4657b38b1cdd92cf1dfaf70d2bf953f))))
(br 163
(pk 5 15 0x6f2f6c9dd0d1d2cf7bdd8a5565323b0bbdc75883d375ecdeff2beae2b53f)
(br 125
(pk 4 7 0x2eda47e8188c35ee9b9dd)
(br 105
(pk 7 23 0x2ed34e308cbc29adda989b4fb2a363b5422c18ec33b8cc42e0aadf2c524d2179845d6717bc465e26b58ea3e9394cb7a1d5de917ad22f01a54cec7ecbb17ae78e50a55f63a0a961c95bf54fc1aae315d)
(pk 9 34 0x47ca1a521a7beee82776e58506c91fa2f0f83574b2054fe6c1d607725e6d29aa1d396140fa4139d5953f17b286de976d60bd7203695e88dfb77348bd7bf60f03aba475ec82e3c0610d75deb18d7feb9519586cfd057da9f9b4a4720f7f8ee80da4a4d69955778bd97dc154bdfac55cb250ac1368ac34fa6b292eaf4eea48ebdd5bc69b8392540d63118ccaf2f55af6a84b5f54fd1b82abe1b29f978ca5f541bc54463f64b9605d32f6c88e63977825582b5c1959952c91d9c134a828759c5ebf50d4ff8a1641589d5d028d9b02b2bff4a93754c7bec462e5553f11ec6eb7d945ae87b0b92a8cfead4a89b56f4a44326d3f0dbbc4ddebf472231fd2aad1c94a9fd7c158bfc220451c9b3bee0e47588bd7ea7eee9be5c81b5994df6567088e9dd2e955ff4206caa16e40aa4667f0fc94c31db8e2918f4db8e973684d7fd8aa3e361179e9394ca8e14d54b2e9dd32de97ad63a01177bf1819351bfe6c94a77dbdd4fef4c7ab57b657193614e1674ca5eaa1b62673ba6b08abf909bf2018460a9b6e380c0b4b95da7098cda54fdc6416fcd83d7747625ea6c1907bdc06bda65373690414575f2f75626d52afdbac226bf1))))))))
(br 163
(br 101
(pk 0 0 0x0)
(br 105
(pk 0 0 0x0)
(br 164
(pk 0 0 0x0)
(br 132
(br 131
(pk 0 0 0x0)
(br 125
(br 112
(pk 8 29 0xf13c45ceacc9ed2ef155806e537199d2d46a4d931b0de6512ba0aee69c28bc64fef3dd263618055d0413f1aa982a7191f96744109ce0cd782e349539c155e8d58339f5adc0d5cd7b45d62f233ae030749b490161b86eab066bc1082a5cf16f45d63301919fb3ad5771036cfdcb719a5c574b811e7733faee738a468ea50330a57f768bcebe299fd5e1b00b9ac80591054da619452eab7d9eeb647cbc6a031d4d)
(pk 9 33 0x223f45d5f2afdd5a2543590121605b2ad34ecad4ab3ee7f82ae55e1a57732989bab85c748f25a3352512be8dcc569c4a0ff33dd07ec7b83c95cd82c1b4ebd3eeb51f5b907e70ecb29b2453031774f7562a6e21833bf366f83cf39b60d6e172b9be4d579aca4224369d832bbcd8298d1f714721abd2083ce8ace71b57bc4a75c42ebbabea3590d089295cbd9ff0ee9c524ab6bd798af5a4d7316d1e2bc7c3173b72f61c9bb9c064115eb807479fe4101009561a6d2194dc511526bdba29cc9af5a29332bf062bdb8a6b26441556fba2b51156eab79cc32d8a6bd341155aff96d7b2dd2aece6432b83d7bb1c29532ac1cff30cae0226a096c1f82044da9ad75786ce64192568187e9d9b488a5e9d31e071287ac8b1c15b1d821a57f724b5c1ebd5b80f4e14d59041524aeb74a958e04d74357ca737660a62e2721a6877eeb2bd159cedf07f5875360cb5d76c1bad464783cbabcd5f0186adce6172b844d44a8fd2dc5d8a6e1b21bdc11034d00cd95c03d73dfe73ecc57591e0f2f))
(br 113
(pk 9 25 0x669202db79b5c937b3f7ec061840141352988e53b3df71988bd8357cf1148d75df63fde27669e6e3cec67442947054de496aaf8e257dfabb158bb6639acd73645f56029feafae4c744fd5ff5e859dff239b548a18a8fb123e721cf229abecfd92e2a6ebb178d15db282166e2d5aeae420aeabd727e944c58347def7b158bd7a4357ccc78b995615724747c2455ff5dacaf755f953a5eebec41c180c196f8cdaf463e87d3bab0d6cbc4737386d7d9257abf2a1fcfa868e3157edcab25df5eeaf9f60562abccc0a7ce05b3493c51d66ad467e8c4d4b303741157e3831455659b9d78ba415923be9737618a31d5acc82bdd347c654e19cd7b5c827e0fd7c23cc9e75ee3e037bd3a4a9fab379978abbb0edece77b9197cee3c2d598e692ba3f5672a3998b45e2b739d5a3624d6de8fd2fe2f91fe59d939d2aad178282ab8bcd5e559ceb273055715065b22a53a5d446a7e80956a6b7171722f291d81209fe4768aca4acc715e8ab39b8ae39539d7a527fb06669b81615f69dcef40e19a93c7ec070a0da3b8a4cdd8bc95009aaf55f09d45bfebb49fa089b853ce4cbfc5ebb23d98a2fd26f64e81fb73dca605af174f)
(pk 9 39 0x1a9e177daac39198615b53eac9ce5d79eab52954d46350fc57538b309d5a2eb233b74d4babe27bf4a22dd4878a78f2381f9257f18d7571a9351bbcf110bb3ceed5723880919219ce5d5ec36354917abed739a8edebc285725522d04a26a7a97f57d1b9d8224f2533c05465b8bbefc44afbdf15c0c4aaec1cd481d2573f3aec2aca64675eb3369452eab3cc3d5f08bcf008199e16becfd2e78bde23b2bf90afe675ee1a8f38e6415c43dd4ed1c16e0bace7f136aec73bd3efc83bfb599344ecf2b5fa310a0535f70ee9cff02c0a527f844662eb7798ff5691de476ae24a69fa0a49054c9acfa7e9fefb0fd2e5708bc8ff3a5e8ebcfc43a4f5e693b702a8a786eaa5f390cfa738e40eed5c65763b23978f12ba91a944760bc9afd2eaf5e23536d691cff5ba9c08a95b8756eab3ce0596a9760a6ebd4f3fda779e47288ef8f5b17ba53a5fdc920276af95afd6f85c5ed3b8f31e0af302cfeb92bb0c594f0e6352553eb546e3fdcfa1057a7eabe51e1bcf6bbecc35ba735c9d137ad11cbbe2bd31eb9593b6f9eefbf257bddfcf1d38a69bb8d5f5cb4eaf6b879e78e6dcb7f32dc1603d1))))
(pk 0 0 0x0)))))
(br 133
(br 161
(br 120
(pk 9 40 0x26bcddff3828e82a2337a190473c31f9c2ef3f6394c90b3c80c0b5caa954e8e7a65a71c97c3e73bae292d4df4af62b4ab1d70e622ab07c7486ef2885c5f6fbafd42ea51ddf9cd4eb2f33f0c7136ddcc0d733cbf8198cb49bc766b05408bede54754ab5e515b90cd3de3a4a3f77cc55865f0c705e57764e1b8f1daa9bd724618e0ae85f79cca542feb8223a975585c6f3b01b86f50d3567265e631c723cedd767f4d57813f2131ddbae8e9e4c71352d04e3193d9984133fe6d0ee6414b557889be944d2ef7ac95a569af83e64623ce6431fedf06269d45d6f928a3e6825785cfe4a3a6a2898a28f9e3f87c60a5c145cfec3077821f665c54ddeaf2bbb70559d26145be67829ebe6bad266d1d576e32b25637c9a2e388d411ebaad1f15f98e8bdbd541477c23ae7d369cc72058c507de7aee4a31d5eaa410578bbcb55dbcd1508dac7f79031a1b8fe0aa8c0ff88881f4daaef30de556432f9de088bacb7cdf3aaa79d780e56cc5d23cfbb260a188dae069a85a1)
(br 117
(br 74
(pk 8 26 0xec46f358bae4a6dbbd9685a3ac1ae41f19aecf307bae66f929acce462e999826b6323fd7c730aa31fccfea0f9be74732f0aef40fbba0d3582e90ac5a9a6f8dfbb242c43e1f977e207fccf9c09215cf3af5c5e759cc17d45d8d99a8a053986e8cb277c847fcdbe58be49476cd72eb41136fa1711b2d305287e0ab5d0f6df778b468c6371778c8369683675518faeb992378f8c4ecfd06cba1433dda8d7ae323b23dc947372edcc74bbd26a5db5fec3fae21fb5c0b198e2e1f5a64c37d8bd46f53c407c8e8ad365f)
(pk 9 27 0x7aa7b86d25deecdb2e816b309a8dbe6ff98bd3630b506026b9189ec0997d7c733cce47746c197ce6daf446d73895fdf0c621eb18604010f832bd0b5bef5484a778f79d6008be21afb4bbeec515dd07e4336fa08196b8cd363b08fd87f1102fbeeff529d36e1a830160c8223351de22f2e19861fb045e9b2f927eb1466b3279c3bb17c26942c82861f311aee0cd7c6a9f5ec824f6b8ac5f0ef859ac6713250bb8a0274d26a2bfb49cfe71c8b82a6eae1816f1519d6061106fc88d74021f4429b0e4bc02237939a6dd6665efd9be0274353cf7d362f7d8e8740fa8b7511f8303fd633b993e94df331185009e61b394f016b5c33fa6d418fe75373065e59dedf6598b4134d9d4dd5d65634ead0f8ffeafb37569178fee1811e7216f819e61b92611a7edd2c9fd280f817969dbf1b9e679f911363de8ce1b2b1f4670ab2cfc7d1a3ab34c9219b1300c2e236f8e8682736fb69c9eef3313d84d65724765aef2cae9babff255f532d386bcdf7d7760d01a8da7158edbe29d36ef75b06037f590092f0c225f4d))
(br 108
(pk 9 33 0xbb79829ad720462b4ec1af47179e6d837ae4a06412187e5df795a0b79008b96a6bd51d8048742df1560a644aa36840fc0888d7ea08f882e9a9702c1b317fe67a831c31133cd421bb86d38160435be0625d2a853fac1771971eaf93da837aa5c143546e1bcc0b788229ea20cfc31c495e679d7c0c0a2e9750aac1c45d4438d5131449ab93d7cb7c27361af37e613508042247d51d9d26c0b71906fa93d7735a5c4d5dd36a3509569eed47121baca205bc7863b29ce18b89a74a123ea9980679bc404220a599d00958575f5ea7da583555c4eeeb85dbfe464566d5dcdc433bbd675b9954eea3e62416b1e2aa5123d451d5060585f5c82f3ab28a38f675da5c6160c64f61aafb9a213756f92e2e5a886a269306ece3dc882877408d3ce2236f8836b381869fa0a6b67eab78946831d04665341cc086828d510b4e333754d1ff15b06315e7944769978806a8e21fbac953cf30d9b6f)
(br 91
(pk 6 29 0x56d6f5f93ba3b2ed75560ed9ecfbc7fdbee1a8c943ba36fc8ec561fa5cba0ad6a6bc4af352b416ee1d998ffcd72fefaa57fd851af3a568667fc5c440c60b3ca9c17a130d367f)
(br 122
(pk 5 10 0x12ee68fb2d208ec29eec6ea8cca760c0b28bcaacbe0a6b)
(br 99
(br 118
(pk 9 26 0x2ed56472f78d7add69c2ba3251fce235b780c97f785abf93d9b55e042de34ef5dc566f5106fd8fe311bea424c51f3565fde1c8daf0d8af3ba734c84445031a43f665eebbd0c17d79ff13c210437f3b821d1ffbcbaaf8ff9d863ebcab7d81a2a5ff288eeb957462f41f4f388352bc4219d1dd17acd82b2347fd833beedf669a3086e0635a56f3ac9a7742fbb60d72c17da8c4d03b74af3d463d9cf243735f3dacddcf0327b289ae713f8077ab75e2644866f25e1812ec721dd6fd3bcf47dea4aa34f95e74ba7595cc856310db965d5c9dd759f5ae4a16a74ccfd0cc713ba57826086b380f8d0ad9ccf67439ffcec191f12b75abcac73309a1f0840853dde00c664f758e257ae0d1c68cbc00e0f04663e966c7ac9fa1686676ce1c74e02eb1d24c7ee97fe51c42bb1dd4049ea3304e20a1a5fc30bc332b3f5c336c76774ba087eea976253eeab9eebff58af534a899d7fc19df)
(pk 9 30 0x7336dbf543519cdb1aae22f1ca3eeb69c0b4d6f3ad88c7abe9ec4db14bb8289a356f4a59999835a836ad7af00562d7886df143733f23ce08714a13dbccfa0ae0a1983666d9e7aeee78711bfac32791065ae662b55088ab321975ae38e0827ed39b6a3020b5a3cc5d19d583660d77c55145ddf734d5790dae2cd75bebb3897537ddd312e21c6f4361fbc4c4ba1cc932bd0d456ba420121a42eb6d95f56799e687be37ebc041bd61ff2289bd66455772d55f251a70cacc8eb1495e25a83ea2bf9d07db95d69c62362b6ec6fb15dd4dce60fce41b56d256fa8e9af796285e34b16555eb92d51ffb1fc6734a5bb3ed0b519343f02c85827174e3b0e95a1f0ede8d95a4f61a7d0d9d4bb305341f9cf0c4a4b9d0fe8ad70cd62d7bbdcc0b0fd46971d8aceeb48d4ad0f867ea4f60293f69c5d8dbf8765db9dea42a28141a5c9adda53bc7669dfdb61982eb85ff7d63ad2af4a26dbbc76d3934743f12bfb5d2fe22519c34fb820d979d7e23b6bd54f))
(pk 7 20 0x4f021dd780b6f15b7c0bb220a7d9d8d79f7f0ff5643339b25cfe1f10d36afc18152f95e059fc318560583e433795eeff3bb89f02c646ccd8ec3f29d5ea371456335dd2e4f4d0cc191abecff5fafacbbd830b59f82a377985671008d00d1b8a323563fa789ade059de18c1b37540d2f9fd5eef6b)))))))
(br 125
(br 113
(pk 6 24 0x28d5ae4d7dae3beb96995e5698c06e1ab4d757cb9e60b2be541a88cea18ccba7745ebd57cc3)
(br 120
(pk 8 31 0x166fe8bf5fbb8e8eea6906a94e5aab47988f9e067acefd758a9706a8946aa2f96a7755b643a0b08d65371d78baca2088d75d5b7eab12868e35e1c4aa35461f135e72a02c5c1b4182f99f4b06bb69cd2baf3d2eaf28aac2fbba0ca542ebf6bfd9545f618171d77e969d5af3df02bec9dd0382128bc7bc4634442e867f40e0a953f4c436354dc86561fabb5ece6f9c151346c3f1d0aecd565f2185de6d12f)
(br 71
(pk 0 0 0x0)
(br 108
(pk 9 35 0x22b90bafd5a510dbac666b39801d9ffa351160b8aef5de935da7832aa08d2b30631d99c0b4874d57915151099123cd7f3cd72b39a5d46430fc38fd356dd1118a7f5440cf99042e5a9d38f174addd008551156bbc94e6035959e9fe90eac33e9df0ebd2604b2e5b85915199ad55a6fcf317206bebb031aee200ebf832af0cbf323e25fa89ae1d805b58335d7f54d4d679c63ecc2eebd91cdfd0a6bef889deb9019858fe842fccd443b3bf042ef506e1b06aa51198b8436b9299c2d051d573fdab0ecaa219dbcf5c821a92e0caa858cf66cfccf0529cb519efc2e6b3a341daaf101afdd6336b9dd4f067350d8c2c6663d93599ac156eac836ede28fb8a9f255681559837e4f02c1ae9055c9ac366f8d75975e2cfcdaab5fb4f370b8342d57d1f3f414af844d26973534dd8137dac731b02c9b9cd0c02dfa0c029fe66fbba3a9a34ea817556f954e8cf79cf30a4d2ceecaa9e3443706302eca5d5a2b99)
(br 96
(pk 6 19 0x6b54e6031d8966fa4ba4369c661b4c842c4455113380cbeaf9a74304534d2e5bba69bb5063435ad00d547121aed41a653720ab55f6659ca9ae4d20f98949b7e17)
(br 110
(pk 7 19 0xaace4393f58ab20f82872eebcc3f4c8bbb11321f1257a05b7ac6d5d0d6ecc1a28c41f5db4f64aaee8d176eb2efe72f9786a74445782a4f67eb31a4a75b39341f7157a7745e51177d83989b66fe8891e9275577219e61f17caa9efbab0beeb68ac52893c8602fb33)
(pk 9 30 0x15aaf7987e79a53cfadc51a769b4bccfeaf9455af3d2e0f92a6e23461cc356f10fe7418dc35f82d7b059110534fae5d02e197cac73990d5dd00a225d3baf12ffd89654029d789fa5f2f0ade62f3225107d3c3f97ccd7ba748f2d4826d8bce6cfd1f0fde65396416b8833bf9d02c760fd5876fde25d3baeb51b86b357c662f5a564d604e45c2cb38a8fb36ce8152f3f977013cfe21832b69c711c86ce8d75c679909f3bc2da7424d66343a5caf57b1783ef1d385ed257c534b4d747df17ac0a2b1d34b757fe99a31119689fb74697b3a1d17f0dc442fe325baba51a7f4c3fbf19daeee873c1f5d9fdffb04192ec2d7ccf2f80406287ce5a760df3b04ba33df97d66350d68c1a8d4fb4e0ada17c2a5fadd0633a1f889a4e635f13858e9999e0d0e86b867743f506af2d4be954ddc64cfb22cdceac9e9a0e85f3cf6eb8ac14dcba38aecc1e1888160a69ca84e35ce97d6608b980bf12ef5f27d352a9b99fa438f99760abba70eac05444fee1abeeb609357677466049e96a92e7f17)))))))
(br 113
(pk 9 31 0x10c68d053ce4f054255ef3c76f13a4d3546e7741aaf7cf744375696af17d831a3726ef92f2a058135f23c7127bbdbe6f82d2aad4bbc8875e0635ce97c24e9df7f0e9787fafd5135f7c3047aa9d2693d3e2fac51a7f15a5df67742ef2788d2febbb93c54456ed43f0e852ce54338d0c65d3ba03df70d91028484fef848d4d28d0cf25e3cdfcac7698cab567740af0caf971fc060b0f954bb119be146a5ccc0910b1d9d24e9131890f8a2fa08d4562a9c6876a8518dafb4aac66dffb2bde727b2635d848bb86ad24b4cb8fa9b9581764f54b8bc56afb0c00d352a3b02c3693f5962a3ac9a631aabdea24c89fd62944869711de86943178cc462767e5d5e8aee4053effac11c9fa7dddaf44a540a7e9f49ed465e7dd8ace17cc60585ed27d13af5fde3c1f3dda18d4b8ed3181695df322539dd3f8e226788144c76186fbefe0c2d2c4697f19bfa1ff99a66310f06f3c73af846a37a83f9f1d975419a9a47654d22f8cc7f3b2b1e7e4cfdc2ce82e2d44ceea1a54777eda55a04fe75d159e702ec9de6facf9278cc5f15b0c269597636f477934eea55fd1189f0c598985c2d2fb7)
(br 179
(br 101
(br 99
(pk 9 22 0x868c4ff4362704dd8eb129a09352cd5f38818c060e7d934ccfe256d85fae59beeef836336bacc734d591c4eb70c39f59c4d43526d5f78fedddbed7f3c3fbe61ebd38695ae9f559196e8c1d1b5d4c26b5d93528cc5e7fbf3fa3bc6f8a6b3ce7d3bfe71fdfbae65bbbea31cbcdf64d35dbe050339bc6cc93f075f8106c7dd715a7faf22e1603e9c26337dd471ef3a0effa693139938ce5e2dd27b2063179e75dc05a76989846c277d06c02d72f698500c64e0bf74d41ffc4e9fdd767b0b5773ceb20abff3c3ad2039780e9a8f1fdfd1fda73a128103dd91c9a7fcf3c6ea655679e758334dd84ecf7438c24c0564730a1d47c8407fbde7add5e8bc4a7924cd75e9e78d977d33534e045fbe7079abce216fed98e4f3c74d3fdd623ef1462b24457df0ca305bc34f8e89d7e7759c3baf38ba6a1407618d7e6a6ea63c7207fbb6d479fa6b37153f764c8e442e7dc51dd4452f6da97ec427bb2f04aee0263c67b305a6be2826e576b6a07d25f)
(br 105
(pk 9 30 0x17b4805cddd7885a1b31670fd466d84df6d3368c5a7fa69f327ce9fd6081666c9420f36ae802e66da542d0da82a51a51e4c854679f72d72f28e216fe82f978db4a7cd3b26d31252ebc6ec72d88c5ac8e950daca86f4a379b311c629cb31b23bb7af109965cd669f7d34ed3399b4eb7744782af367b65a023bb93eb96ef3537c75e9f7895d61d7772fef9c2ce8770742f307fceeddde61db27605952eea12575bcc3c1765fa1df79818c6ccb2bbfb00a49f9029cde57fc1572d3ec11d3eaccbcbfeb379398298fd234e75e5de2f1300a857edf59bc84de6475f079c8c5e99594f92b9986b229c3fb098eaeceff1ab033a397dc2d575e3b79b7c8f7896a4151a7ce580d911ecc50d5f90c2c1c671cde88c75f613331cc670e1b387c1467f3fbaeeaada73ae8c679f4dca27fa402eb054a0319d7425eb0db482f1451fdd60974b3c50649e3397643f39e6e28e52a4f72d3e99d3097ac2f8d8d4d64c20bd3ed2b2bfe5f4a92dd81f28c9e041fe417dacfa3e8da8c6b7a60aeecc023b69c5f1c5ebbbb04732f1d334d)
(pk 8 26 0x1460c60b589ac9fd239714a3672fce25f052be4799d32950d94766647fa5fa7847814fd597e38df8d8ffb43722aac75c58339bbc424c90f7bcd7c09ac9e46778998619e7c717f17733cbe2acef7bc9981914f5f789911993c2d2849e0addbb55df8627cbe2f26b4ef360d7130c26ab08d3dc886274948e69ebceeae2eb19aade77c0ff8e35f36d83a13868f49351b5d2119842338b80cdf519297e9a41792dd28f4da7252fb86a0c5faeda6be0ab7ca393f25fb166fee22fcbe0336de4bceb06ec9cc5e7f23ebc679677e2e2fcff5f269d11e2f70c94fbefab1a755a84eebc85c9a8f6440da6524d82620a5dafbcacc8a9ac1d1b7935df9187823eec9a74e456453ae8c734ff47fc2e0307bb5349dd2ebc8cc04bedf07)))
(br 108
(pk 0 0 0x0)
(br 71
(pk 7 24 0x1420fbbbfa6d9be05e4c5ae67a831c5ebe415599cd325a94ef136c90a6b96350117d0c13fb05e25f64dab0fc2877c4821794a078bed329c5eb74c3749360c277e02a4cb0686240541bd5f6388bd6eb4ef3de332782782658a18dc35dd9178e57e25be38bed77af2c99f995fb7)
(br 112
(pk 6 25 0x45eaab355ddf39b6722b14da1118a8c662d723b3f1d348e8657a39af046fc116443a668dc79edccf)
(br 89
(pk 9 29 0x63df752e780486e75aacba70eec37748cc1bfe9e61e799d0ea3b950ce66c9e77c5d8e5e5a604bfdefb1ff69c5ef3cfe8431d13519a92b730af48e1add9cb7f422d204cd7bec9fd455e207fd8e7c64697789a7c05349957cbe0bf64a1924778bec2df3cef06aa3a11379811430f2c83e9abd2512a83f2dcc2386752fb8cbec5fd675998b3d2732ee942c7014be75bbb64d647796908f7739f19a11d8864ac4bb11142a3e6592699ef891be2f8c71ab969f79e25a62ecbf421a81178cc237efa71356bacc350f72cda3935dd6154f905a4c023520b5da4d77066ac2188fd8c2c13b14db5080ff31b40bec4966352e827e609e9cdb13bed34fe092f89a7f5ae260f5e9fe8ccfccc3539a50b321bec67e622137e0969de662fb793c889fc025f1053e134aa52c9997605f21dd73dd3e745488a6b792f9b494bbd279b15f6e1bafcc3779bbe877c732f030042e7d59dd79485c5ef2ed9078c3703c0fefb250be8982618c1ff13798886a120f3cc478c9427d3a805fc389770f558bdf7c33861df7708d9369df5607be83ad9089a89ae250816e6103de6c370b17cc24dbde0fe33d649953bccc9272bf17)
(pk 7 19 0x1e7746391ec1975469f01abe0518eef2fb963bcd45d2577ef808be349d6f9280dde7982e02df3517bba59f14df60c629297d343bfdb71ea43354d0db4e62fb1297c1579dbafdfdeb00c8f17ddfe4665fd5872bb518cc9a0f442691a779d720aab0388604d7bcd3e45e69fb5f804ebcf11006a202bfa1))))))
(br 197
(br 108
(pk 6 23 0xe9e71588a8c82f36b83d42ab6999cc883186a27a43677476177026aba46e022713ece765de8418d419913ce777faf233)
(br 166
(pk 6 21 0xee9b40e67bd30667a66372fab4baf32ffe91ce6e5de8417c44bac88774ce5fdf0ed1142edee7e1d2709876ac3baced27f1d6c713f7804d222065ff690f)
(br 176
(pk 8 21 0x8f77016ea3b110449d418ce71053c75cba35d9ffaf2f3177eb69372c710bc099d5ad3889c8f14cf26e671233bba5d79ef12d59763397c2fb597415a6f30bffd6b827bfecd35eb22278be03421d84411af816e3c3bef27c1d42719bfe0c6130533c2f890be1e74116c702c0a7bc40eaf93482f219d763a225f23e62f19f0bdffa3c312f87807961333d42fe3fa257613b38be50979fc0c67508ce5fdf)
(pk 8 30 0x4852adccc5b1cbaf230b6930281c5e61ddbff5085e2ec453d80af47271ff74fe065d92bcd420b1ddcfc2f9988dcbce8c3e3217f7cab1f4e9d89c313a0a0befb09a857b2f47c06bd044eeb17919cc31d3167e24829fbb2ef7dffa6e5d6b1adb400cfe1576a1797feeebad372ea3e0a988e878afdeb3c1cce979c644b968fbc8221ee2bff038ec4456b0d6e6cfcdd5c65329baf6cb5ffa3ed3bb1c65ce5433b8cb3f33cbd32c53edf7e872dfc22a157a7c25e4eea5e8e0daf4672398b8a7eb961b3b5ecda6723cc88161de3218b961b116b0eb3ef4bef33c74c06c3235b064d67ebdb8c81c07a0ccf092f97ab5e661dd876088536d7cd3ab3ce5412d3209887ed702d419fc7113c27ed56cfde6ee9741b0f0bfbe11eee9f5db4cba953baf36fb5d567fa1099582265acffd))))
(pk 9 33 0x15e02d03e9bb9f41236354d5ec1140ddde2f69719134ce56e2bc8e2fb72ce667874e6f479671895b585e1e1cb4ae8db2686b2b024772dae07fd8e2ee804bfec10497915bb9ac60ddd969acfd6b98e92f4cc4e109773bbbe2c83ddd992f84f7783f499c5f1992a4e1b4c81ffa59ab0b95eab2ebec5e4d0b89c4c07f7a597dbba6d3f4676b2fbc459774d65d5eb997a6adf08fb397f48bb56091304ff44e59170be6b79bc53fac6b3fba57a4614694022f0d8e475466203ccb3874eee9983d7129c4be3ba462c97da557de1c5df2a264fa18d0934a935c793c46355969939a4271d4a95e287e34879b5ffafc2f9c40f234aa6eba09ec61b864ac073a1dbf71436ef2fa6e23bd0f13a38a8cbedf13afcbd4a6bc9300aea64197987e2309a56cc2f8673a0facef4e176467130fcba957f55666225f8e6b37f5e426ce351584f7f6021b6577a3510bc10fcbe138beac2f332adf7be67aee5e8712fb4998441020f05466afbfa31ef13eacebcd42177f))))))
(br 160
(br 153
(pk 0 0 0x0)
(br 125
(pk 0 0 0x0)
(br 169
(pk 0 0 0x0)
(br 189
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 107
(pk 0 0 0x0)
(br 102
(pk 0 0 0x0)
(br 131
(br 157
(pk 9 33 0xab954f50342664aa541ab48a83c020f1841a143f4b91ac519eeaa9c57afaf8f552afbb829af5536d5c26bf19fd82ba5529502cfef109f0c691abf5dbd4ae3b4a9fd43e47f2c7006df151ffa3949ce25bb118ec1b4219fa9fc0b16877de119eaae4709b3c1a0e08fd4effb2381de56c5f094cd324784c2ddd918d296dce70f35f7e34bf3b2bef3c33cf78bea65f857950ebafeafb7dd35fbc1e2d8386d3e738ba291d81ea8d03e6416cccae6781c1920a8c8d4c14d6c8ddeaa26f114ebc5f58eac230075b6bd5bc457f238affbec3614dae4634cd461184de2fbd306f0df38a6e759ac619db8bf3600b96a0ce70fd2e2bdd89ce6ffc2d1d9eb665bbf2fd4e29f156bcc1a696996c368dcc48e6c33af16c8faba9937de2d4be79fb58c1e134ca183bef1d466b1bc45f2194c26af51)
(br 165
(pk 9 29 0x62d326c66ef51bce939bee8b6cece2c716acf1d496822a8c1f3c52867e9d304a6e1cbf072904adb044a8587fcb149cc24397574c8ddd046b732198e64634a62f9ae11a50f3c96df652775464d82de22f873cf39b291d4c782ab81c2bd5791a53c54a36b96659bed56196b88dc5b6e5354012317d77794a58aa6f114e5b1d4a652d75c8cd58ea0cb505941aab8ca375cab8a77faf811adb1556becab575dc14a6a97ea703e8de52e33dfc4be233f5d422d97cef168ea78bc96e6c5b533aec516c1fff2be3ff78cd4423e0db3297dd7c96b360d2ff4d77216eb23298be5b43863d08b52b8682a236b8be534a250f4326e17fff188147eaaa57e473058f1c7d56094acc3f2e91c5d63cc52a530711d827752a8dd6d53731e1f82bbe642e83b8ad331216b34c8ea7ff7e3495b9568a7c4bf0233d8be14ba63cc5c796ab9cb40cc468e5bf5adaad41486ef014c6f253291684ab6b736dd6885e63377bc89046b50131ef10538f077f11)
(pk 9 33 0x14c532d9cedefdae7fe1ef1115062fa843096a2d4a64764de528a65abf9e706dc96e7febf06a9bc4eaf3d4196a9b99cfeb964d435e0fe0f66d1d8a0edfbc0a699f3ffdbddc088a75b5eda54c3cfe75ddb95e94b7b336cfe6df2059ff81aa4af5385a79c3f5defc8f3699ac6036dc45a4af57d2accfe6d36c3d422d97c5b51047bc288e2f9dd78afeac348885779e717cc79cde7ab5e2b3433bd9e694a8be0e0a44d0e430fc8eb67743546058440e57796bae4b5230ccfb5b29caff951a8541bbc5f3684711fec4773ada86c33bb8237e2ee0a7cc4bf672bfe52abbb712bfa0f66d1d9a7bcb6a1a79da5aef2a1775495eef12adac66d50cdcd2cf1ce475111aac0f54b6a79de2b95090cfe2fbbc0eb18a75e5733ca2ad550233dadafd96895b407055fa87487643775721aaf120a5cd370107064f2066ac5f5786b2d1638ea5323dc945de184f35b33de2ad00d59b)))
(pk 0 0 0x0)))))))))
(br 118
(br 169
(pk 0 0 0x0)
(br 166
(pk 0 0 0x0)
(br 187
(pk 0 0 0x0)
(br 89
(pk 0 0 0x0)
(br 105
(pk 0 0 0x0)
(br 153
(pk 0 0 0x0)
(br 125
(pk 0 0 0x0)
(br 84
(pk 7 27 0xe7f81d41f1774227fa3b8e4ab62f02e9f82f71d2e139b5779e027d91c685c1066cffdf33b8e622f58c9e1707846fc1f5630792afc9e17089dd475b3f80a6cae1565a496f757c06cab3)
(br 112
(pk 0 0 0x0)
(br 131
(br 157
(pk 8 29 0xe736b0b3cfe57b2d4a6d3778e8b70577d994c94b54d79eaa16944b62683a3733c73ed4768f8babb2cdf572ed47251038e78dd47c36f3cac06a1b98e78f55d2167f1d81ccfb347d496f3e1fd4a6d760746e6783536d75faed2fbe4358e6d453f99e39ed396c3f69ae5761a3fa1948dd76ab19cd3e74b1f9e4a0c71be44d0fc35dea239ab8a28eae8e29ca8536e5a3775f976af3c6efa85d3a9b2bbcf53bd2e504e7)
(br 178
(br 121
(pk 8 29 0x1bef5bd4b9cebb71c5678aabd534d3871de0a9a5e5b87e667adf80dbb5d25327d17a21338cc8a94e314055f2bf54f53880bca5ebc7865e898765673aece8df3a1d0f8cc639cc72f507addc560a1c0554714a127d4745673aec0e67aa0a2f651115f3ac318924ad0ed308a1ac604d76477aaf4c45e53a1bbcf5df07a5c0b088eaaf905edf9d4420f8fdae2b69c82538e226fd874cccac33e9be1f82c436f81438ce5e4938e524739b266781cfae2b86d339ce8bfff32f79ffad4bd97099bf55639b)
(pk 9 33 0x1e722af2625e91e6d0df13aa0c0e5278810fd3433374b52b82171ef3f28fb7ee5ac736aa1d4fa8e5daa95fbc942263c12d3ea8d7431c31df588351cd3c6e26af51bb4de2725acd97a1a5d7919f18c3b364179e3894d5f50cf29251d4865746e7df5038500f4d0c7df49012af89552957cbbdcb19844ae3a9f7d6be1301b96a6986133f8ed770dbff57cc78525069bea7514dd97622c99f452bb0a2b2be1d8a66c577d26f8e42c1c54bff8852ff770775f8dcf3dae1aafbc888f1f3de56391e9b3fbbc09e278f787e61a6c077c4d83705055a76b8cc85a7cc4baa37dbbdc72831146edf1303e78f94a3c889ba0c42a09999746206fbef9c7f05591ef08f7f3a71143e4dc93086e04afd183b469f2e87ebd19a49f927d2a6e526cfa31ee64da8b1c637a3aa7c72874915a3717a38c646339691564d368ddc70571eaa5a98f1391d46dc2ea7d7e75de02aa4733d36e7))
(pk 9 25 0x4422b2e12ea22253fdb9d256ed77da319cca7199d10e84bda50ef8ad89ab778f79be2b70ccf255b8a2839e73d8b724cf02152c78b7deb998c3097f6283352fe2d9dd412d45fb7c616b14108e253a8a5adec8f09bcbbd2eb1cd8bddb8a58f2d55c2377dbbba6f9c9466b926dcd76413393637d40a7d835f41fadae6dccf3227908419ada4a8936ae3bc46c52839715d6a04d441c3ab72dc67e54186aee2f299443a532f50ce69f24b38cd629f65649b717ad96a29ae4296eaf7e0890c66392160733fa84929ada8344274f523e47ce8befe6cda04d3410a83d3ac516c449b572fd6a2dbbcae63620c7a64f38b1d7707baa91ab916db9458ab86cf6920a3ba0efbaf12644df539d3e672f796f12f4bc5dffcf177416ad41143a95b3d5fde7ec5b67830bfb3ec144c5eda3fcdd5)))
(pk 0 0 0x0)))))))))))
(br 131
(br 178
(br 94
(br 132
(pk 0 0 0x0)
(br 120
(pk 5 12 0x147bcb6560701c4bd5c2d747f2e850b76e36652379)
(br 117
(pk 9 31 0xcb6491d9308cf388e6952119914f8a7ce844e6ef41ed41b3d9288c07260fd0c3b14e5673ecffc22aaa446638bb969e21d7f939f6b57f19d8f11de2ca5aa8371c4eb61a123a81a525d5c664bdf229491d4e8858eb96893968ea31d1b90b2d59c9261df3a47d8da1d943596b4b98b652d21a4e1396cff7791998791d528dd55a4c8a88d1e0eccbfa7d96852950d3a439228a49c27bf31e12141b06ef8292a8ca306e79a5a3ff14863a874969881b90ccef9dc50eb4685814e47750dc16980aba632a093ba958865dccca4fe02c11181ba6da70e8dccb24e67f89df4233c42b8ee2a7d45699ccc791da44e5e2e8145d71546fedfca184adbf14939c792869152333dafd6ccb418b754235a8fe52aa04d2ca33609cd41809d4332d448015d2d5cb60b8a7991bf99d94faf9cd3842a30d7946f37ea43825aba1b21988e50e7757d17e560853c763c528effda669a1c2846f5311a0d86bd48e63c15a652299f32abcb6749f21c9310e1c17cf87ccca2289883eff1e2bad8e8f86dc76098f64c8ed32bbb)
(br 102
(pk 8 22 0x4b2b4bd5ff9fe92271e325748f71728dd0c2aa1f48f5df52649cbf5146eb4eaa277a85427231d42b60da70389c85aed54e652235f8d8a278ddbca837a8bf2b235569d6c79c1f4c869f473dea52737f8924f7947d2946fea1a3fcedc78bcca1d41dea1b7a3fe65887f1753dfabc5a1b94515a65454194754f17f8fe27523ae904f24da673e81140e7dca52aa2f5dcfcd83f0a11)
(pk 9 29 0x10df298f1bac1714564a9f7d788ca7d9094d06470283a4bff369a7478ea270160a7d72817766d16a0e77899bef3bff19e4921694387e0fcccba9f0a15a0b33fb2b494a0c2df88f3cfad505f2105e87653bac8428cd2554445533052a88fd57e4eb65d8763385ca4702de292ffc13ea03df89c955ea1d7e7301aaa231e622c7294c667872fa43198091e2b497fe6d1d44ef235466937fbdfe6f9fefeaf02169056343eddb499ec9b8e7753ce46070249670bb272867e23380a880e2554df4a80b5d24c637fbf2ae38c535c341b921c1176212d4020b0384aed713346379918a70a87e02c1ca1dde9c8c6118e2190b2bcd7a46b887e0f918e498df029083e1fcc6e163969c8671eedfc12a209a3f5086c4231b07dc2cc14ae910c4973cbb692540f90550eaaf14f945468228bd453a770b14869f4f3805fe8ab96929f1459c3fa0c7f0163e8146e9900918324ac9351b041509f53d50c1fa28467927197d4a29f55bb2f1e2495d177ff2921b263a8a345ca7ffa54189d54ff2397a0e1ffae82bbe33f55fb8aa3fb9b)))))
(br 100
(br 99
(pk 7 28 0x5b0117b050e1a3b51a4b5dff91ead578e95c98cae3377a18eb7c0dd1be531e9229bd692634732f36a5da3c24336bad8cae3e632bb4a370d2396d7af1f53c47546d72be668a8347e2bfe63377b5c336bbcebd7ad232a9ca55c86f6e2daec8cda290fcaeaf0103df9e2ad7a87ac67f)
(br 74
(pk 9 22 0x26465bb2ee3ddb8cabb3325123889c637a484757bbe1f7294bcc73c50637ae3b283663bce6c955f7143f6b918bdf55d81ca288f2874bcc1397f28c8f776c12548507b0cdba8e260ef9ea466d715ae313a345fc7b522ab5828dcbb4736a499ebd13b5e1c2325b5db171c8f70e076c73f851fcf5bd29ca434b60a013ff892113ef01c99f1e997149c5b6f9327548c4749472d7655ff7178c8a4ec7fef08dfe12c1d20f3261b943f29c467f56afc4e2fc6a3cd87ab9e5525bf9e8dc390e797048ebf297d0ec1cd214f51cf49fd1b9e703ab4cf7f9cb13b26ca12a450d81d1083e396fde83edfbff52ca53995931e39549fe18e340431c7f360178befbc6325263ccf64d1b9d97a0e5b9eb5f2dc08c37f1f3010cdafc3f12c4292546f6e470587571e74c9f426085e20731ead0fd76877d8bc141e4a1b63)
(pk 8 29 0x2b4cc243338b8a2f60d635dde2621a2f16de77999ccf3e88fca30b0a56d2447dfcb85bf1d0dcbb077dd423d86410fdc30965f3c0b1fed2d0dc07bf3f99e7d79b281af3a63c15ea232b9eb54b8aecca730fcff5daaab57eae2be90afc54115ef60a6ec172a544e7fa48698997d5a4ba7452f50aee6ad2091f9465af454d8fae5c7482192679b5c320ea4247e50bd21afc191d7a51931873ca4113aee1ed5f2f41bd78bc8e8dc1d416bf4bec57d7c82137d8bc8f7ef533b737cc1bb69553f8ff7bde2ec1a663ee084daf6e057fbecfeb1bd4461dab81dde94b70f)))
(br 174
(pk 0 0 0x0)
(br 88
(pk 9 33 0x1bf957ef560c8202e59cea2a7caa0a7f5f9f47fc8a8cc38aa5fda5a61ff5f3e510d33d9c7ca4731e57bfda67f0a3d2ca670d91dfd495efa12ba57fd4ca33c19953ebd8b77e7d38bea5796e63385bf8cda61214c9a373fcaf473e848ea5676dc0f43039f7dc5f32ea8ebc0105b73cccbe2d333c057a475539ebce9bfea4372c789d6b875f4cbbe5a98f23997d4628088994ba666f83d45122f7957a27239581e120e5bdfab8ff0c70455c0faa9bea3571ce6619aae0d0e7179a8a2943b4d7a31d836faa8ce7edc9f65e18110a255f21a507104da4ebd48e31544151dab4da7d2dfc4052e05988385ad80bcd75452e4729369f5e3be288d81c437174e3c51e662d89c355475369f48e072b22a28af15638ff94f6e653a9728b86c18166781c05fcaa94653a6781dbeae39ce18513de578fd2ea0c7f9d476cb4ca36c988a8d249be99e7403e7b85ae2e19e2a2ad72cda3fe4874753eb960e058561b330afbc331315c86b7122bcc33dd49b5773c9ed58e30b48562991927d03949fe021377816b60aceeb9bfea2bdfaacd873038441e1b7b63)
(pk 9 24 0x5b01eda4c8aa42ad788cc5aab82214fe675108743ed257c4c822d7c46321174cc55484c356bcc04fa03dae95f7c2b9c6e20ee52bb718994accf02c0e02863fd183a57039fe57362d4a7010396d36e28b7432b69c2233bf038ab8e81c11aa5b5d21a5090cd9e6ffbf5267ab96e9b7f28d368a946047f999379426dfe73bf4397541bcf6501058660580a6ce8ae943b2e130e7415b80d510c66735b068308fb5fb76509816678a6a81c8856d0ec18e994ad5a5f95d94115465b1d9b798fcf30996d2106d517528ad37de2e35594448c9087f78c9139f404ae7f87fafcaccc511995de6c55414227886ca47513b4e0a73798d3a70ea5608f9b10e2e7b73a20d1d7873ad87f01eebda6b8ab5de430b60fae2712ba21316f994ac622b4322a69c6c440b4515f31d18a3571d51528748edc3c3fcaeaaa39b2bc1c8e085715dc5e1ae5828cc224b63)))))
(br 161
(pk 0 0 0x0)
(br 175
(br 184
(pk 8 23 0xa29499ecf62dffe5141c931f0168a5e4d9b4b55dc4817ace582f63d6e054d1cfa2be7f52645f5e2f68a516dc66ce31198a21b9b04e7b178d5505ed4a198f03f92d8f1bd99d7e1a63d6e0a573aaa5ec14bc57a10141fd4230f16c536e225f85f36249b5116cff18eb95ebfcf2b1c10df155f9fcb51d31ffcbfaf4824cbf4d528dd24ffc157eb62db39725f6e67bd41b5f890afeae596c1c575b8c34d2881c2bd5fabccf286670ba4d3379f2c99b18be6c3fcdb68ba9fa1fb)
(br 208
(pk 9 27 0x2dc3fef9999b7dc53e8bd0e8293f2ea0e4cd0cbf8dc4b9da28513be2298a6662234f37f629fac7fa49383f15666742ac65ec5b4d2f648a4fdff20a370dd5c655ece0ab9bb75866ff14e9c331d570e9fe274dfce34ea6fb5ff7a8eb5f91524936324d586729ded2ac195c33ab71576bd5dcfa7745e679cff2136dd7a5a9fe1e4dadd82b18bd7755d8a2ea7c726d31e679f41e33c92b0663f8cfede29af3da60f58c33eb28aadae57aa172e3cba4de92d4cd6e9f5c7159dd263d71fef534aeaa11231a66704edd9b5e949f7429b40a335d8ff91556ad9eaae21af7ac460f12c47a8bc9b17bc4862776ae58e576f3d7a5733098ccc4fe59c1e19bcaf7ac26cba274d60a1c741521eac23eb0895de791933531fe16959e4567744f24774332689e48a34ccd4d327d2eab145e73c09cebd41e82111195ccf5589256e08ab944334d95d4512d238823d6b1875dd2c61e5b959c558cbc4d5339c9543f6bd837)
(br 100
(pk 8 22 0x5dbecce6d2ea7d725b8526c1c19a1e0c3ff9e7d057dadce92aff03c5bf3c3bf6a13febc7ddb95d427f0388dde1a225ec875b4d3ff3fccf5599c0e6d3edf6ee2f15e74af1a6fbccf33a23ebd773335fe726c98ce96de25d41e5746eaa6d670759e8a13d9dbd2ddea774b7332f26c5733fb1f76edf56bd4da7f3ecccae2237fd5772d867f60f3d55d45125e847bde6115b7daf510ae4a49f07714eeaec9bf50cdfc19a6bfdf3b065769c578dd4c0a4919a99ffbcee5a645234e5b38da24775f467f508dea5e5797fccd723a53497fa1b1)
(pk 9 26 0x248fa52df434c67f722a2104474dd5bead7884ebbbc6dd0e66492918572678875e5a96ef52d44874241cefd719cfe1e2d958533aff07d11ebb31b5cba9d36d565aab4263efd524b6bf23c27be5ff88f1338dc6081cb7245b2b1cfa29ea266c2dfbccc4e071ebf73671eb60892b6ea64ddf9fed72ec667545d38927f6faff8699e1b0399866a4bf0a0cedd2e67f585d0ebfa7d2e66ffdfe4da8aef0796f5c9b2d55a2b495b86d419b54517aee261126c4918666f99eddc51fe6c339260f57d526ca6235ba24d452ea92669a189dffb964d83306e74331ae2a1d24cbabcc862f1b06ddd2f7a4539b1d5794aa828481c535b5c92ba62c2ceae86c1533249a8a7c95873ba8592a535dae50e9f4932ea19b6b962b2aea848bcee9cf02ac61ae59f5c8a03d86c565d69aa96f769bf9cb729a6d56dd07a0834995c8c7c9092375c9fe0eba3fc9c5126c1dcb18eeb3fc861a2726d6fc5ebbbd))))
(br 184
(pk 9 29 0x2c6375c57ceadd27a8ae275ff1d86c8d8bc43afe1dde8347e1883ea0e6c14cf7144e5387f5ef315e8c2611efaa8b7424a5f96d8f3482b9cdf5115cb6af1d16ead7cb97d07826aaaf2b8092bff076a45dd25b3a62b968a4635f2a1d9b3edb87d230d6f8ba3d66c9b598cfe3abff62bb64c8cfa05abccf0558ccd2ef107aeeaa1d08cebaaffde6a36f83c3f27d6de35f0ecd8c4afe9d14f57db7068397a2363c953447ce5bd54dfabccf2d8b77665b325fffe5eadd765b3b3d5fc1b363d5420f57d7df4f3c1fc8624d9d0d75deac60f0526dcee58d214a263de2e5d509dcb5e83d5c9b0ee9af404b60ff53d4b7e657adc76ffc2692274ab152d8a42a506736e2aa82944b618e3619f5a5c1e4ab1a6895f431da6853e052bd37a41c337fe7d07bc9cecffb)
(br 162
(pk 0 0 0x0)
(br 196
(br 110
(pk 6 19 0x3f998169af10090e6c362ee6c09a6e91a02d447d2b4f9ae0eaa0f1af54dca65ba1b5d41b06512d945235d924a663098461bcb07de95f3a5155c5bab)
(pk 9 37 0x1399948afafeb8768a05bb51bcc16b4a197a75b7255f5720ce63013d56c8a8bd33b75baa2921432fc16a32ec35a4b6bea9f3a463f9d4c5e97e3a413e9fc0b6f99abd4c1cbdf11fc027afd85314f7e543639055a7558ac0b494fabc34264e0c63a93084ad538abbf0d4932969c152d5a4260757a3c47da7be7d29d0c98ce873d762eb4919b60a90c362b2932e452675330463a43042b89b6b73351abd214631318c8bebd40e538e9991efe69059751d51519170ea8152dab48eaab139d4f92d3ce1b4ca8cfa3d416c5576ffd6ea6e599a7c96a8da770c267f1dabc7dd364cbd525eb4cfa0e5d433aab7436d32a254362d0eba52426e58d4114f4509c2b7f6feb85dd25d55ab0b4a9e772cfb027d0cfd541b5c87e3364f94cbaaddffb96394915829f5321a3f4b8ebbd0f1ae34f38344ee595d632ea6556f5e60386b4bff0e7f2c95bb3310c07575b94fec2b8cc76f52a71f765ee0c2d34851beaa92d757c8c81c76f575e61057af9d34afebbcce792bfffa857c74aef378ca86a49cf7dabdcb21b5c0ef9df44afa94a3e2566df4baa4bec725d0cf969f2183c0f56232e2aec15725d2b5f5ff8df9))
(pk 3 4 0x17a9f2e97a0eab)))))))
(br 166
(br 102
(br 112
(pk 9 27 0x346be5ec1b89734fcebee6268d8e6f12090b0fc377a4ddd868979b991cdc71ccfd20a91cc8fcc81cfa6dd31cef436bc01b9052394b4cfd32e0cd15b62a1cc90d359337642eac7f9c736392987e1a4b47bb32acf3cf1bf70c8e1bd12692f3241c116ca4f19b0a6bd040e11156dc74d2bc05448e5ba4d4ce515f33560a73699ab07c965b2bd355f0ff44af26f92bed171da2823a91936aed561ad339937e35e014d3859354185d5f07fc8948a70baf4797a4652f32385cdf953dd2495f32023f2ad5fe783625c9e71f2bf45c328b153f8ff36570bb79e23f7289d7243d95fe2af82e891fd30e74e1a2224a9166a5e78892d7270f295f0208bf5365cf37d5345249b0a57f8814bdc92935b26273ce9902c8ed3e38b6b7e762656d34af512424d4b25c4ea0caf07359fa4d2f60a0725936fcaf7255a5d7eaf809344ee3b0c52f11572e928ddc73663209d7bfc52171a57827af021ade0996c144402af844fdaba40a35b7d9)
(br 161
(pk 8 25 0x166dedf21aaca27ea8aafabdee11e21a0abfe2ab157e22203a4e0c430889beede49f3cc1af5b1eeb69625b261b490a2de9c6f0249f279731836f571bf5de6b935cf13cfb935d491ce7a2af9f460fc64896b357d27c91be2a23cca7c9f0aaf27c8eaf96a993e879fc4169737b2d3f78f360e75f539fa6ea5d4fe476fa6496920fd1e132d8226615ba5d4fa02aff88e1f8f9e02daede59fbbcd37545b29de6455ae474d95c22aa97e30d13152465ae73af0f)
(br 175
(pk 7 31 0x396d7b63c63b3ce61a634b89e6c5bbf795dc43797f2d49a29131e24d620a3aafde7df453e2fd2745c6d64daaecc5334cdbf49fb90fe5b2cfccd82cc8414df88b60b4cae4153fe4564795b112fc5c7f0f0455c26bdde2ab5b14f1b4a7ccf5cac83cfa9b2b82d50d)
(pk 9 31 0x17a4bd157c53b44534b3478ef302c8fd52494855b34e4111f5ed13fbc5fe14c134d0fd46f33fe89fe1aafaaabda6fde4452de689481d66c548f975e48a8dd1c949bd830a6bc9ef8ed311e02c1d9c93dc53c7f3cd32ea5aabebdbf407d160b155eb07e2523b06d49cfa322514c72eb313da9c20d16be0f8056aaa346ad6cf14b82d1f63365599eee4147cfa2395eeadd22a38a3e05c92ad75166b9f2ff0a7c1be86afd54de4d7317e69c524b135b53722a648c9c79b5d8a6ff136a869bce73e3fd557a4b71c340e528fa7cde4d14e4d908653b4e1a6f1fa9aa62204c9a21cd93757e2f338e132ad896a78adbcc36bce3cc9151e2272e6884d4eb260c447f96eaaff8c9b590881cdebf0517124afd179e265a816bf3fc6383176a9cc2e11378787191b9a78f44142e05d5821bb3dc905e38e6924e4bbf497b31dad5d99b4f95e61ae52e454a7af936fe1fbccb354349a11d718abf4b6bfe7f954453ef226f57))))
(br 123
(pk 8 33 0x2a957d629d15bbdd7b57d2ebf07d66a295c9e278ffa3ae7f904f3171b68323d76c19b668d5975aed39fd55e6132cd4fc56e2b51f286b8f1b414a26781431818ab948204e3b46bc5b81aadf4ad55525c5d6b90569b492c35c794c7647292daaf49856e50369da5a64b0d30ca6e39751d91cb5292da6357d45688ea4f4557e5b8b80206ff1956e5d3497655b92ea6a33e9494e7faacae86559b)
(br 192
(pk 8 32 0x2bfaeac1901abe02b769956ff569bc65ab3748c96d7edf0fc868fa8aa60078204b7789bcc45689bdff80aa8c6cf2aac14c454bae532222adbd7cc14c60678aaacfdc038bbc4de628268a38833ea6923e72bc2e4b78b15314e26974c91c9356a2b8e37a080cbff7510116f3e82b4c96a6b73fd32d24755e4c0fd2ea0cdee392d76528f896949b6c41741047c8a982286d3b4ada69555e5b0f141a63387ee920309b8e7f5f986af37971aa02a62e617114b88318eb56bdd514d1d3b498161b4f37e6cab5701149eab02570f865495bcda64ff35896a43f5dde2af85f7cc44f5cd51714f5585d34020e9f2db441fae68a8c9e7307c867105c864ff3)
(br 116
(pk 9 32 0x1e2ad157e2033691c26b29f5f8051e29c1cb66f14f6e9a09991f3c4daf2ac6d03b2dd80cda5d4a5f389d88fdd14d079d72e4b2a9567f4df10ebaa3aa6868c5bde7a8efc97135b6b628faebc44b3758fd1c372666332327eb88fdeb622247abef9c6d03046424ff918f87ebacaa2647b8e4b626b22af22b891d569717344c1afd5754c35b9bd3cca652d9d6f14b99e991d46bb886a489ec0c2ec55e9a23c3c053fee798411e22e9c26ae845c37798544fd1ed716cda8cdabcf57dc8a5d5ee8f93dd618c8fb31bff045bccf3fc056e258b86daae1b9bdc75c875f72fc8f3eca693ab7e9322aee217115bac54b99e7fa630c600a5a075ff5bd9a6b118a926465a71f8135b9bda2c5e44db4901b293e8a1b43feccf19768996be6f4951406bab71d535d6e45232f9c320fd0fdee1ab20af12381cb6224c61367e30b33f2be735a8aaf80822db1bc0d62abda76931776e05ae4157ef22d267fabc06028f0c29a863dd742e88a3fc450bbe7df3440231b768af75be9a6f01b4e43412acab835724bdca77ce4769816af98aa90d7ea39b)
(br 100
(pk 9 32 0x1c73125f281de2146ecd6bd490fcaffceafb709d4cd9b415fa520a273fdcc62a3735b3f5cbad65e213386524b67ebf57a6c4e01aeacdb81c57dfd7e61bb8e6b03ac896e3944a7133b4326c073e1e7f3abedcff3888603f6f95c74fe8994cf4d89cff5455ca13487955f6f772b4cb366d71ce72b6fcdcc2a462ff03aca7d555cad17131cdb295cd6cfca2af1cc178e9f10eee1702d556c1e57c9b3cebcaf4d1c5d607ee5cc3f4f2cda28e00d508f71edcaa079572397e75e655d15e599887c976e9f523983e655c86dcbf30a5ee4806da02d9e2955072dcb9f7e28aab8e036b96ed305927ce626d1d9d4cf29f485c14e76d3695cd7d5dee098f3ca927faf6b37b85d7ed3af0f238d004d8f36ed4364110575ce39e1ec8f60da26bddcc49a4d98aca63209ad5f23d77552db6c2e0f7bd595e3b0fd7eaf92cfef70111)
(pk 8 27 0xb39b266491dc8baec1bad7727bcc13dcc0ca205aad3755a253803ab6e1f8af93577df412ac5cb63883ce6de464cf3e81caaae3a84d6fca5d29c030f0fc03a33297703df13c67819226d597726bcc5c8e2bc5d950469573fc8e8634554d078e2c195cfd2096c4d029b6d81fb37beaa765537d75da86f289a756985dcb36df391f04d7007ae7ecda8a0aaeec1bac710fcb6aa26a785c1f1f2ecf1678ec0e1f94a5cba84cdb2bb8e4115e4d00f3f7584d10a789e2e926d94e3148e26e5208d009a4d36ac5ba78895f0f0aa040c1e6f2bb0746d12d95eab36436200757295cff4923b44de5b4dcf84f6ff7))))))
(br 178
(br 94
(br 117
(pk 8 26 0x5308aa87e539bc0e3abc472736fa487f6f90546af29ce555a4ce7946523dfc395fddd5eaa53845288f3f6646f9cb29ccbabf7d32abc109ccba29eee34552f030e7947292651178f1853bf6f83e865687dca9f0394e17a5e7e3982cba5cf10f7c1fd5f26555398ecc44e992e96cff0385d833f4af52f20417a91feb0b4adfa64df390352b7c2e11719d4b62d52c6f2febdfa0d93a4650337d914e298bd651b96d7b29c86960713dbdc60a278d57bc44aaf3a87625af5552df0358a7c60d4d7462fa9b8e457a835684de528a4c229e2181822037f3cef814fd0394a6e7daa3ff7d27b9b8f2dd92aad0bb31493b718880c0065ec147949d5ca432b)
(br 121
(br 100
(pk 5 15 0x1d05d24b4f8c64afc050e7f9c3520e90fdd41aaf29f40b2555)
(pk 9 35 0xcaad788c2d7661a5c32667f6bb506ac72d4cf2a83823e21fa672e5149f725caa66f18849bae9c34a5552af061be5f733d248aa5c05463e5fdc622244571e4ad764ccf78a389f41aeca4ffe30985f7e07f574e028cf8ca743887f74bcc92949711f9f6964126e073fca5943fa0d7e13ab2fc26fa250595e3dd7bb54c31c9b5f7570d25e28e8f2ae932aa93fd7e29a0ca74b8fc1f11f5d76292ae51a1bd54ba4fbfd95fa4267bd59574e4b12fee4b791295fae781674239d2513bec33aae31709e6698d7170d418164a1114e4a3a05d5abd7e69173ee7da76f15ac7a4abe1f8281c63e25aabc478992d0ebb506110613a6f2092a192e619bc089921d374fa9aa4330d3192904a709dfa67a5c9955a552e19bf7dcad7d0440e25c630a294c98f47c1144ead1c9f53e975d01eec3301d1c239311e9f0cd2dfe23976480e535e0582227cba55bc69ca576227b99b4983e1848234ef75127b3a3dc2cc6ab11ed61d69c6758e78cb815c35d948e8169e0cd1f5a7fead9208d061db79f4940769c3f258bcfaad19d53dca21321a48cc0baf029484c635496ad174cd24f38bab9eab25e3ca2bc237608210d6a5a48153))
(br 103
(pk 5 19 0x8bf5bd65be59952568a02131bc6894a7aa554788f477ba9b492c66f273)
(br 123
(pk 5 18 0x23cba061f83f31fee1996382d7f8a724fa01bce5c42b5d5e4a5229f1aa3fd3d93)
(br 116
(pk 8 30 0x9e2fd1d5e13d923cabbb0a7478382bc6a816414b80cdf111286d44a752e8211ba8dc065599a493c98ca524d68dc1c9364257eca905bc554adf1d52a98d2caa7e9fd12651012bc6b8698c5e03259052e05b7c4c93f1d80c6ea8314e02ae9f6b41f67e4a335dc11df2ee5cf3ad3818715071281c0d53ed4e625cf3780ac99e6daa7ea6e927d199052ea2788cdbed3d784792bbe06e5903552e0bb419b577aa60dfdf6d38a737a88888f132092c7cdf058da4a7fc6d2557d77011ba7506d6632ee47a5cf3844aaba059052494758935143b01b4edf038e9490430a180211f15591d319e74cac8cd2e058ffabc754fca0625ead49053f5825cf36b8619f880df7954190f7f5496974c7ee1766dca9711558214ca7cc300c0ac99e52072093d5f93)
(pk 8 30 0x764a61df8bb9711fa786806ac473a18bf41ca719d50e9d403f72fc1613c0e04da98caaa279193f29cb557c663fe4156a5d451d4074ba7c9524a728fb86873ab5e058025cf3afb03aec3556538164a9fbf6f6f97701b7c744c018a4deec9bcb7dfa3a8684c4401b794e5d02dbef2115fbdc8fe237a185dfdd3c03e2fbbff8e66d03391148549021c5473251987eab9b848a78838a7256f2889bddd1e93f4c88f1a55fb976a89e11131ff0040ebd4500cea15bee9e112892a630c53dee29339b4e53ab5772e8ceafd90cabbe05e5))))))
(br 82
(br 99
(pk 7 28 0x557ea7aac0e3a9cc8602ad13f2896a8dd5c55abde50452ebc8b75ebf21b86ec1f8a1d2e02ccc06a30d32ef83c47c8dd2896ada63aafd83570d1773a628966314dc48f568bc0b05496f00ca6640257ab869fd5a2e27b286a8c8602ad01f184fbf0d283394424351bcb7c1e70dc5eae6599b7)
(br 79
(pk 7 20 0x9fe4ae3fe4784cb69b9e4bc5393cfe970fd7eaa745fcd8197b27db883462fce95d0cb747f7cdfb88ab4c8bca751d56f2dc3caa557f9c36f1be4ab4141e943a7fabf8c1db4a795cfe679f4aa96b743b2780f2b4e792f2aafce875970657c38d)
(br 120
(pk 6 15 0x2b949771a51656fbc5c6bf21896620df22befb4c2ead4cdb91c1b241aca0637e0c479d)
(pk 9 31 0x74ca87292596d2e1651e740554cc36404b2ff054c6478bfc9664cd9e5ac155c6ac97f12b5952e1d435063a83aaa527d9b474f9951e0a8140995ade25993be0115f655b7bc41524a29f559b3aadc1875f64129dbe9721b222dddc971d2b9fefb60d5a5129cb626559891c74b60a945a717a7d830baaa49214fbf00876a76532d52d991789ad7e135dd71330c49ef247ab1a4b80866fc82a131d7f08fbe7d0fff37e062a8ccef18263f3ca6d242653a4998db8ad01797d78aee2f30cfe6f0d60dc61755a314e1db4b8c4302b71feca027f00b795b6e5b8d1d058e061ece58ba90097eb70e7d96d1c37a9e1b8a7b226ff72e9f574c93d28f394a5770d0ebfde2ab2b94eaab88836e5f8e6ae94aab62f56d37c62b588764b7895944c1fa6c5c271498a44b25cc93f4dd88ff34376f550dc18bc47e63d31bd370d8931ff561384cd60337a3e9b8bd56e3d8e1cf3f0c469384d54067fc52497f8296d36034dc5e0b06dc40eb23ca9ca6937b8634a5b72eeb6ad3e8bdf6ca0bf1a6c0e7e84cca0601a6ec9d42ff14f082f2942e9ba3af))))
(br 112
(br 117
(pk 6 20 0x22837e5f8100dc5a600a5e1bcf30c111332958055c7886d7dd835455f69d8312f94d85d541f)
(br 102
(pk 8 28 0x1fe7188f5fc9297199e91a64e9d822f2f44f36385a3e31bc419883a785a53078a8ff7daf06835bc2852bdbf84c76fd14838f133ca1499918e5ca2aa34c7dbc6283e15260fb4f8311f4f743447949866c5cc4bd78af98dfaf103e99774b149bd5436ec5cf2666cb7416f104e4b4e03d565ab14c537f6555471248aaed2e5a82da46ead2b0b7f92a5267e8ea57c7c9b4b34a56500b3fdbcabaa92e647b207f8d5dcea61a4a6cb60d7d5926c281c263fac84d7b7ed795faa2be555812f43f60c4a6298338b4e9779558cc57addf97f318039416657f0d11)
(pk 8 27 0x15ca824b1da49fdee110d16c7e7faa8fd591db783e3efd8af6f0d08b98378155b7b9fa575fa080f69083e73e292c97b8a6e110fd883ff85817184748de5c52e0205eb7710a559cc3405441bdfa0b56479b02869fa629f60e3edbe4dc4e6e32882abdd1c494629fc1527c4e33f537e786c747cbf26730391c98d4c62a4bcf0d25f8f8580b36caf10daff7348692cb647bf0a77ea40b157ee26012f65fe4971ccbbb0dbdc61a2e3ccde0c521a31426475692abe4b069c4b66f26feca6ff01729ef5e924b3190985c34fead32bc8ac84c961a7f56ffe226609d966e4b1d8fff159794b995bc4139bb)))
(br 99
(pk 8 29 0x5521a4945322f314a203da49fccbe28c6bb0d1792ca54cb52afb80abcaa4a7453c67dc42378d84c331703f788cd294ef75ba55e98549cbb4eaf0cf8c0aa422b0fd6eb4f54578499c37379264fd05b886f538845e5ed9524f7c16955379ee0fea9bd31a548602ab3b3ca5949ee4b4a1369c0b299d1bc5d6cfb55bf0a75514aaabe975b3dd6a37f882ee1d78a648b66f952884a4b495787ef3c17dce25513698bda7fb5ba0fefc2da992cfe5a815f10ee376f8c50fc3bb8b8a374e6af16d5c6fa32eedd60b4e2fca7dc42030f14d5475238f7bba5d6d467f4902c4a3f69c70cdea68619d7c4bbe5112d54091b9cd5cfb25950cc4cb53eebc1da5548696a2f7184c965101238b9540c322aabe0d5ab7)
(br 88
(pk 9 32 0x12d95c6769525ac93dd5956e3432ae49c709311c1d2add0d698bc7d1cec59b2c57f81fef1ab25b28bc1bf90ba6e98d7131ee337cb8431ff360f90b0172296af15c4dee3334102cad719f40effd6404ff165beac47aaae37acb2b8c3556bc8716d2a31aee972efee415ff5d85c4bfb80aecde17c9a3e04fc164dcc655570b7ee31d3e7f5ff3fcde4102d76573144ba64cda67e92cc7aca491ea0d0e1abb293fc0b2babcde86133dd245baaafafa9924de229c8efb830e6970bcdb29e7c48f216a23275e57ead18de7fbc95d0eb1541b282945249bb755f2162bd58ffaf0178aec2e19d5df27cf13fc956d831cdbd2a2dd555994ffb257a885bcb54981664ab058975b33238b72425c08de4ef76fb8c2ebfec9672bc47ec9ab578a1ba7c9271f552618be440b9b16c976f4916ebc5e8f3a3796c131b7a5d5bc364cecaf957943b7e9bd6c596f1a2da58e35b554dc351b9f4a61731c6faf7880a8b9895d4a50f75b1d57b8d2c9288780847213569b5719b15b06ac726c8e956991ead5c434967e84ec501788e25aaa818ff5530cb6f3c347498d4cdebb2b85c0b51b7d5e0fbf)
(pk 8 29 0x19b14f9781c2f27b0385491fe2f5ec7655956a700bfd1f4faf4087e7bfdfdee8e74ab511755fad0af80b972fe213568865f955e19cc61dbdc4eb213921fd24e90426af7880814fb31efcd857cda7c1f853a2e2199eaf7b92cda06971d4a9914978abe0a0329c7143bcf30cfe2f33397562d815dc53bfc2f7e05886ab572fd281cd287d46f3c0482516f91eaf98686030b8161f8fb7e17d797f369257b700c955faa01faf5da4973c965157edcfe679b4b7571d5591c2ef71a4906afc96ad0baa81661db80c51f70f))))))
(br 157
(br 112
(pk 9 27 0x2bd1f379e7360d0736ac92ca43b13536aaf1344275e7497af82741976711d564062ace95c2eafb5c07c62929326e63c06477ce374814a4c49c525be90d3681c8ed37ce7cf25a231c66d7159c8cf5c835f4d25263a8349cbb39eb2073f44dd5ef31f920d2b8930795d52e4454c8cde2c40b4d37e58fa1486949b5f8a88537bd0c4a6ec0e1af336b45246397672ab19b96d7fb1372e578d97d35eb70d6babe137f2bcacaf3492da703a68afc4038325eb44b5169834a6d3ab4dab969bed2e69cd8aca2de7889c454684ea89afb788196ec100e912f2d5c3f0680c6faf99882e587e3300bf8b9a51c923a89c8e07348ec698368aedf631d4de95e02cc8a49e3c6020fcd9f4ae132987ead7dafc9a69ab577b0eaf9c348d01a5c4e8dd1f64cfd1da6cda177ddecab5639e5379cddc62933d1b82af44eb27ebccfa53e2bcb9c626e9e49afb0d15d55bcfb0d333caf69730c1f5dbe7388cfe6cfad8e8fa49a7648ed12d91928ae4aebf098fe13aa268d253a3ff192e062327e9373e8126dbc3566be554d95ef4551af1792a81977826bdfb4cf1d39f655867cc02660d172edf6d29a019b09c04274784cd23524e91f06e9d9af73)
(br 116
(pk 5 14 0x9ea89d3e5b56abde24b37816dc077637c394899bb47)
(br 123
(pk 5 23 0x7d9867f2573012da632898f57c3f51afc26ad20bac342e570783536064b)
(pk 9 29 0x15a258031a04bb9b2dc3d3e01ddc0354b6255700d375a2fe211992fd8ae0db78c7e44d1492ca2337d96d36041e2e5c95d3673c2b93467bef93796c069b4420d36c96c725a3915a7c73ddab4c27ae34a50fd5a5b3f5f77b0697b5a1746ae456bd6b8996e4bcd9bd542e391596e641e09d95ec6c0f2b9d03abf55f21ac577789285c1e57470622903e99b5949f23351b7c94621ec143bac6e9bc722b5eeacf9c7d88e75e70ed6c147d6fd93edbe2199816a31c5e2262e44efcf9d5c479fc27566d770766cd266bb956c90f6629f7a74930c23a957f38768f26c4ca20eae66ebeaf09e4810765cfead13aaa83098095d77288b9e528345fa17ab594f91e74755dca21d4357d5ade2b89c76990f1f43873336f30789b4aee57378181e4b6e01f596e9a15ec55b9bd7a3369cfbaa432bc0cd35f12a323b2a80d34e5d915d1c6b9895555f491f6dbb268bf41f79d5bc57e333ec4cede7cd92868a5375e1df9d720799f8a49cd71a95655c57510c55cb99b5dea8fb0d57af81eafb726c7649a74d731fc9692330d82e265b57d5adfeb1f6bbd54d9f3ef8182e4a8337))))
(br 175
(br 112
(pk 8 32 0x17e55cbaaf49ad87ef3ee92071cfec06d39e2fe7e986b92215baca375a6fb269ce1faf4725b39994b7c666315231d70cce22feaeee69c18c7ccf15fa500c161cbe95c2f17062d12d5fc275665f15eac87e570b92afce89af273af5a4ae389cc95770188f3b54319515af6c180eabbb39d7aa6135f669ce9278d6daee3cfe1af54aa74f3dc3d13cfe217fb81665c65502de7b8d6b94f1b918f98ce3c0c55ca73ad03a9a3f13ab45ef3c716b8eaab39d76d27368a5de4660aeae57e81fbf5e78ea73aeda4e64af14bbcaee337182bdda37e227b8d)
(pk 9 30 0x1b1c53e304ed8ea7ee13a9d6281da5e535833ea494bc415e7d56226a196a0585c2f0f05e438890da6d292c42f0441556bdbcf144f286662b1f6660a5ad68ad4310f478d89c7241e71a98a621f1af692a29ade7bc5f60febf717b4d29a5798a7520583a3f54c2e6782b8d24fa1dbdc265a8efd86c7f77eb8de544fbc1b12902de783de7556c115705b138fdf703749535eda5345b1760cf7a2bcf155eec7ec86e32083caf7e2b8bd32e368eb8650a0f2a697b8eab8e9229e88a686993e95c1ec4b5031f75c69a344ce960ac54936cfa5fde8c55d7badf1c45ea4b1057dacb05a4ea55830e79732abde98c61cd31f39d769f9b3ec1995beee39b3598f2b52a8cb50ec3de67deb9c67ed59912f89570605aee558d7435060a55b47c5f655bc65c49fb059ee7fe33c52e55f189f073626feea9576494260f4f9d0e759caae688fbf76fa633b11136e30896a5779bc6ac3cfe275771715692b9f779eb38ead552baeef7650325c43e8b4984665c7aeea0c0e511d51bc5bef22d851f611e37fe5129dbe43797b9fa0692b9294d0664d8a7ce8bcdc6d39d31e6b75bed3ea35692aa85c1e5701aac237e29797b8d73))
(br 112
(br 158
(pk 8 33 0x2ed1088933b76fb5fbdd8a0876ca1ec1157fc293ab6c721652d30c30432a37b592a752ed482364bff7558dd50b363b4f0534334b43df638228a4c0dc1786e1b560a1ed6496aff98f216d36785376d30c8bab4d7fd1f3dfc8b046cc15c94decbb7d0163e1692d44fc767d69b04d6c1938d11993589757b90b6998f5ec15557152281b89c156d2541c33c22f762638c796d70bf33af0b83ad79ff5143c8133fc880f66f5f82a334d2aab84d5da6dae63c163e527429478886662bb268e95d27e1155449d5835d79d46b893551db5dcb55938a86e3172c3dd2097bbfecf18eaa16ccc166564624e07266ec2257f7d215c6bd31f18ed3089b5ee973e87e336bb96070d95956232c4dd1eeaa450371ba1172d9fb4482e7)
(br 116
(pk 7 31 0x590128a6d5426eb57cdabf4bdda3191f8930187ef719a3d875d3089a6bab96530deaad6e85eee0d36b74e95d55a6e59757b92b11882ea6f626b3fee3d96bff25d36abee316d2ffa1edb1d4ca83242c537b1885493e8da4ee586627bde28c41b8034d056981d25cb2b09ad3bad56893e2a48299eb231d33e81d4572c85832275ec566e822ca4ae7)
(pk 9 30 0xaf004ebf3553679f30b92b8e57ad8319372ed12fedd6eb982626d15f6173ca57141559bb30436924e79389e495ce1f994d269a42c8f39c156981aec7179803b96bfd8eca59faaeab45c74d9aede378b82e825ffb802b6ca26dba4b96464da7d083772ae29cc22209c43f553792f18ce74b370b9f2e64a18b3d5633dcce459f9b4e70a93951be2110bd36b9442f373dda4a534257360da4e211330cff73dd2ed25d576136b94b2812ed2bc934220179b5de557549b29138ed2e172aee4bb4a410fc7100ddd94e446673b45f4f71d5573f00c259ba0dbcc9ae9b15262adece639f90b87e1be1670b1135fec118c625b7657e0ef4199757d2b0a6bd7a98c57ce1d79f78e63cb50b4d6b2bb84d2ba23b258731bf31a37efe26fb9ec3092b682941394bf84ee4506b69a68829347e38b5e4b28a2736b8ad35d98661b96ae19e79b55a65665c1dcda88ae0394d10c3515ecc89fcb9ee38ffa3363b2634d09c3e23f5eb623cf3335fb8e9734e766441f175e95dbce3dc3052e79294476b914e51111fb2927333080973dff9b48f889f6a9d)))
(br 184
(pk 9 30 0x19fe571e79da63b7d79a4a5ccf3694e61aacfed100c97984d09310db7e414d74bcdc9561badd7ed387df26621d7cf20fbcc612be3353cd85123c0c996789df63edf949b4769b09971abaa2217d82cdb4e926d3cdfb4403548f55d1843caab68879a43ed5cdac568a5c026655eb0eefc0fdb9c433c04df6eedd4697024368aadc7bb8bf9b4babdc725d57283d5f35aeeb65fb2a537d5a4796d464d256f1bd94ca04445b4d81e5b442d3afd46e58cdbdd64d5b8b8def2afbcf424d7eb769129a6abaa4935b30c6336256f24fc4c9b972fe1c0f17155f77f5c0f253a9f72a3ed284c2e79caff955f99f65f8dade956e02a3af2ac862183d6e6fdf37ebcd74adb03cfbf309b6394e7da55bab444aa5b9e687e706ae15595bcf3a830579ee3af6ad07d2e0db87493b0635eb8eca6d79e79e860f3c89956956cd302378195b5ebf5c8c517b3799cdfd97eaec169f712e797f18a632b2e389e6c225716d8f14e02b94a91ec1a6ea89bab2d5ee1fc22a358b56768f86123dbc55cd9b57a521123e49e53426a63ab175f8ae261f6deae94f765099f58357879d)
(pk 9 37 0x84e953ce526f3fe06e6190b67e60dd81eaa5d5f531756eafb19b45c7578e92a8292ab08255ab08b8eb60456d3f765c9d492f744cfe5a9a37e55bb97e950319f5fee04c0cea27d6c6d95042e38751109abcdd54196a7f3e808de9b9f5761103ca27d94de75f6ada2836cfaec116f5325a4a998b956567b85c23a45b37a18daab49050881c2e55bcebb954212fee50eaf014786f1157c2e13d54900a16f325a1fb4a52b4133f8bb8eaf6523c29aeb5433027d156ed9fa52ed0c576e579befa4a95e03295f92b36175e285edcae5e27494f928ba89df5895aafbd38ae71f5942e0f2d996aaff8eaf7bb1f6c595ee927d4bb7caf0f0b924e94924a52ebb29d5572bdd9b9928afb49fbdcca9b1b2dadc1e57871441e65b72b80c445b34cd85c5bbb6fa1c1b5721df4e7ab148d65e07198e828b7a4d3a63146556294a5d9d42bdefd80e6e8fb24e743f20eda45bf201b8f7b94ccf2b96cbc8c9bd94e3a6f5a05fb72c0e870da8dd0daf44ba5b8f01f8efa25939a66c0ede8c726aafca91f49b24e381cac117903abc8c83cae9b3ea6eda26e9b11f5cf7b))))))))))))))
(br 164
(br 99
(br 133
(br 118
(pk 9 30 0x1ce0b48cec1148d76a66ade56eadcad4f157d694670f19eeecbec721c5fc3f8101fa96e030123f0f29779a66892c94b4eb74bb9fa38bc4048e52b702d5a97016365cf1caff8366b02d7b8594a5d9f34afca2500f7b7834b15240e144ba4deca56fa95605f6fe7a92ebef8569b7ea047dbb65a970d5fde9ea01acb8f21a481c084b7cde5633b293d9cc15a4bff771a91dea1ae1f716e830b25a943e424f4386cdb0e26fd73062117697eda703b294ce0b7ceeb6487fb3f5c78485ab90d4c4629960c8581c06c829dfa50e36eeda71ae10f9a414e419c6f0b0fa340fbed0b1d9751f0743e699a39036fc7766f40c877657266cc958561a010f5eaec9e27fde50ec0deba42e17b928394b2b4aca3d5132fb1dae4724770b3452fb5caee393351c1d0f552e4c8790d56c9bd74c0ac1c6da6134d634077e9f5ff8342bb5fd32ca59c47c98d30732d7fca2affb2180f56f20562b768bd4bd611575d24c55d74d69c5da646a5c3e78d59de717d9c21a8678f90367d1aa4cf6bf47306fe6b8e2ba0687d0b3bf4c1a90fa9ae6bf78e4ef698dde8475d699eb7b5a66c3d3f)
(br 110
(br 166
(pk 8 23 0x214076f5d954e1b7a9b2d27e80faa88a0ec0b752efeee3c2d5c9fcc11f75eb99cd2eef6ca72c92b2057cead7a9299311b7685a3afced392549246fe5dc8670a21aeae47539c3d9ae5d0f19c09ae8083def261da40fe08afb27f06c284b4ae5f4af3783c752ccc9fda59a875d417379cc6f523abfad2379f529fdf72af346fbd4c91be7eed070fd7f2ea6595a40eb213b73e760ae5a6ec68e561)
(pk 8 25 0x6b286c59ad1bf4b86396706f0499955be6527ce134ad308ef41b546f926959057d2c39a0d8697a6aed4fcca70fd642a77d4fe9f8ed946b4ef506f860329fde976a7e26a2a18860dd3f9267a8f5ca86edd71be5938abd4543442391cf06c32d7f31db4fdee61632bd54fd0e3e53f5e83e513f4e60a1a58729d75e0bbeabbcaafad025b8bbe2514935ee68365e3b7e71cf6be93e77a8bc059ba259d3f20100966ec1f83aad9561aa5dec52c3968b080e36a9b60850e52b156e92fe2f5e7f519deab3a4bbbd45a695168a78909283966aaeda52a730b524def75cb341305b4fc3bd27f5c932a7ed2b2bbd511bd518407030ec26956e9233dd8d0ef44b3a604c6bf46719ec852cfa9ee55a64ba4a871a8fb96bb0c2bd82bd5a52ab9cbfd))
(br 94
(pk 8 31 0x6a21af74eae28169758a51218df94ebad0300f0c90aa8794d9165540d2e52c98ede60f0723ac26538607ea2197b97b45e8b53f0040f343f06fb21efb75bcc05d3f45af494ad022e53f3cc260f559b6bf0645edf694840d9be45dd53043c0a5ed307da77a87e4311817ad4fd16cd3cfb4480bb863fef3432b6eefbca1ae6bb6dc10edd4fc1f2518a01ca2b17bcc6a1ef135ac28b66bf81a7f4cacac2b76abd45e8b66807aba63feb9328b7a9fc5a45a8a79f68b3f9bfdc33d917bd4249ef7d1)
(pk 9 30 0xb717ba86bba215bff5831af44b7ed2dce467950548b6fc840cd1423b74a7eb7fb34fac235b9a8e61b5783ccb15b355521069652a8767fe9e77da200cd7b38d66a881ecacd584d4b0e9819a20d66db8d43e7f1fcf21f17003945dd6b9459936f1bd826a6b4930ff6ead49584d70ecd02a06f59a9961378a1c8cb79502efeec99d8370c0f542ea28790cc19a88dea8b66bac480b5edf5ed766b60c1a268dc0e3ccfd1aab5f97fd754865deb472c6e5157f73e386353ead6503b4d741a6b7d1cdfd1a997055ade0df537f340c65ebf71e204f1aabf2b7d59a8b4f3dc6fd96fd14a129a8d7f4955e4cbe862fda56c97a560f9d7e608c6ef964affef9007941b6f296fe4cb2d60d3588c1c23475840f56fa835bef5a7e1a890ef9ad7eb081d5459e734b21bee2f2a8081c2fcd797aa2d95611e20e2eacff2a2d9ac99cbf54a8bd61fe91e9e118d3b78d7abcd5e8b17befb4158d46b0a31c1d2595ea177dbfab09963890dda5d53f6fbc9bde6fe0d3fa251a4f23b7cfe4ba1af6659c335cafb5c8bcf39a652b03c4edc4f019be46f7d1d7))))
(br 135
(pk 0 0 0x0)
(br 115
(pk 0 0 0x0)
(br 130
(pk 7 36 0x12e62a12e81e2cb66764c4bf2733e828ae3fb458b2b7b41f0fc4bf65153237ab792b4b528a6a594e12e2d56b15ae8841f2694eed6f22c4d422e1229e8b355ee3078be45fb845a9bfaf513aed5f7693daada2a17ba5b8c741ed22f8ed4aabcf369221a47595b9ac77)
(br 163
(pk 6 26 0x1a84d6b9f74e58be95d5d25c2af286edc61ff90d8e1edef249dbdc2ee46dea17195c69ded7aa75bf9e4ae74f403d44f7ed6e659cdfd17c9e6729e5)
(br 181
(br 161
(pk 0 0 0x0)
(br 175
(pk 0 0 0x0)
(br 118
(pk 0 0 0x0)
(br 187
(pk 0 0 0x0)
(br 183
(pk 0 0 0x0)
(br 191
(pk 0 0 0x0)
(br 101
(pk 0 0 0x0)
(br 137
(br 105
(pk 5 17 0x949f650ebd98f317bb7c9afbae3df6171c8adea4b)
(br 153
(pk 5 15 0x578a64e27fe86a953c179394e4cab2338e6331eed2bfcdf64d50b7c7257)
(br 169
(pk 8 30 0x2ca7d4b34afe3288baf1e455beed3f81f8ba1d9ad3b7c8c563c8ba989e7229bd499fdbc4f7ea57f59456e91565a67158e24784ddbae1f9ce42ccd27a69b61de303f4d5314fcccd2dbfaf443a7b8d5e9409f9df12b7938f2cfcfe52624e9559251a996397a8e95676dfa10f23af72723c85b34a261ba792c1f36cd34d798e79fc7f6f3df8d425e38f3b18863ae7656ffe56d7bcd424e6b97897dc47f68568a8ab273884ede39e555c159d83f5776a55c66f69508d2c86da52a7332d3e6bf1e39e1)
(pk 8 28 0x4a71e9efeb2d11a54c44b249a93f4cf1f518bf9ae4e1e68f50764de57871a67a93eb979c75edf3d5654c4f29e9a7d1f7dd71488a390da58c44e73e3097e6b627c4eed7fa42dc7a3e5d3f94cb77b1758f57897da25fd8d3ff5f75c655eae1e3ea6584fe46a134f977faed5858ea931b8b965c62f697994dc7beeb7cfe570bcc8de949ea4539d25e2d30dd527fade7199f594b66bdd0eaf6f896b60ba7d5ea61287e2ef26dbb539c36735dbdf8c7ced3f557bdca642d1f6909ac2d3e92952712a57cf2628beb8427d3da7096aecaec74f35e4ff19654cd7f70bff4fef898f6f9d8ae35579fd4f7a94cbd93b4d76df0713c68ffd2de26f1d81c2e9a59a1))))
(pk 0 0 0x0)))))))))
(br 153
(pk 8 45 0x2512d7deef20ca96bbb521a84cd3ab27657b653c41c7292bd2eb4a7cdef31e627b1844fa79d507b0965d6a3392fbd912ae8c6eda52a0b1cb53167ef9de31b838532729c980fc793f27fa0ce75138e53de6c9afde27d37b9983253faac4b315e61337a84e95f278918ab897db1627a7cc98c2a107849bdf7578b8f492b949f596bc7ce50a5c59bc463a4d5eb2a1d5e732983e4339c4f1f0a63b39bc5aea18b22c49f40e57076078b4b70a54754926bef4c4b89f3e4b769ce431c8ea3ed3399fdc784c59bc4ef32cd093f941e5b2ba1d965964f7c9f63c5f77adde7bd491369acfd)
(br 167
(pk 9 50 0x310a4c4318e5241bf75b1c4a299f3ab4d3cb6d23750728a766f1bc5cba03bf8c4ebffcba8eda40e393555bcb4e1d5a67447d5669453cffd0c4a969ae464846c5d534356686f8cde5b05c4d1dffd4c13a58f9a40e232ce279a86fa930ae9e1b9f069cb92cb39c53f30e769ab8ad254d5371bf8f2a6738ae4d177196c8f39efd0a62e952eb87b46593c3a4aaff606ba7af7ff81d9d1f2166db858fc38a5d785a8aeb4f1c435cd78a3e18f2a78beeaa8ea65a4a3eab1d85c199f4a6987e8f94e6dac92d0db4e7b1e33ff62543243e4ffd7427f5d9c86539b6aa4da64af166b491956aaad23c9567e94e332565f631356f12b4c4f1d21bed3f2eaa1fbca98944a6afb31e1b25c749686d4de41723497f34826174bc63ec6a94a63abc59af2233969eb607c9476ed49792d82aaa0b918e8c510eac2635f308da52af30ff4ffd0c4754aaacd7185dda6f2ebceec908a72b945a7558e2455e67f4966bb4d474352f4214d96957583525d74ab15088c13fb2eb877cf27b160f7bbbc097ff358b0b4c79221a2f32d9af51ebedee0f7796cb5719b40e7e8ec4ae56e2f9f4d647)
(br 112
(pk 9 43 0x29dea63df386c8abc41fa7fd767581f3fe7e8dd6725a1b0ef484a76cb17896ffffd35c745e950d148ae1b9abc88d569517b3add0db10e2bf5ffff532c986c36be053afa60fd2ff59316becbb5fb8c58e79de556ffe7c668bc75a6a27e53ff5150eb5ebc0fbe9e50e135791517b48967d76510d7adeafb21c194fa9e4203e76bf64ca75ba5d4a5ea9f72dcc6bf925579fd517d9150fdb64863f6479b20e254d0bc5869d38b72cc42e45a50394cdb2daf61af2efe90b065c62f33f5bb517a3ed2f76997ef2aeab29b4eaf12c3b34cc239ffc573a315383f5112bdd9aaf35e42e28ce751d28a1c4aa7e1716188eb1673af7d46b92c58eeaae5fab148bbb1ff9562576a62e2c3956db0ed2d5d8abd79f1d34d0b34cbc637e03e978ffa7d8b22e3e570bd908bffdc2c5eb159a177e8d268d49c2416a020aa9ca2f557c632ef1796bbee2d9a175ea1c35ef42b713f1645a7c72659cd2e527663dc245bebac9f7eb8f0eab9cebd2ee848b4d47c2eb7caef17cfe489b4d647)
(br 137
(pk 9 26 0xb24d13726ad7990f833b7ca63038ad551ba642e3b188e9f6a64a3992fb8b64d231ccae8a8d7571d525eea21bee75e9899d5e374a64aae3a1b1a2ae5cdf2d8f47e4a2b918b44dcd35c923af74ab2b853e8769b98f462df0f46a5d5f554d068ea99a695bc5f9fd4431ad7bbccce4e5357c7475491a757e11ef90afee2b9fcdeab0d7a8ac8c57fb04eae75e60ac9d4d2bda5592e3b6684c3f5b24a98df64514fcc9ed5e799f0b696a53b44674024cf45369fec1b5f1bead91da675715d89b6aa3aaf5a63d56a493431c76959a970b9abf4537b82e9a11b99746376cbc612e954d1b87e39ea64b8d9cd3ecd921dafaa84c4aaed384afd29fb93e0e0ff5c08e1eca64e6d27e81fd44a7969dfa25131722132dae5d952bd0f94a0c8f5f84df6af29a7dbc3ffbab4ba95495d87e9f0335f551184c74f5c99cc36f17914c5c3bcbc6096bf9a6bfd1e5be4f8f48f32d772d55f098d59552557b35f6fda13c89)
(br 131
(br 175
(pk 9 30 0x397d3f8e276a8a3d07d62936fc3b6633f96abf1f57b0d70aecedb9759ed1b91ba49cea63f9c59aa4ed572dc5b627f668bfcf3c8eacafc7a36d22b98e5d3141ecdacf68dd49b62da685cb7eb50fd92477a94da0c269e48efc1c0d5fbcd1bb3da93fa0f6995088c0e2f732dc971d5bdf86bbd9a5a97c69edffa1f45b622f29c567350856172f95efc42e64bf03bc8832134cf9e2dc934e34b563c531e718d077e3feb767b58aaf7f4e6bd846e5f0701d8af6feb3db1e5a94e990d6695ddea224be9628d2ba643ec929dfcb173452c7bfa16ec1bea65a57aa524523f4ea0cb541ec562f46e6d67b0bf896e39c87a717895697e5b5088daef177bfacd17849fd07aa2d8b66b2eadc2d0b88c3f79bbf4cfaf9cbb265cecb0bec469fc5de1711d0849a6f317c71fe8a1bb287fa4d778beb7517c8f405bf754742e7dadbbc4698f5c508905fc9fd557ed75b96a5349f3c1694e17c1dfd7957f5)
(pk 7 24 0x2c87618fff99d62abe37c51b9fcedfb1c4fbb705ced0f5710eb729cb47c85b2d7fe1721a87d4f5798c23cde6debcb77784cb50fcefd77ce0907559b476eb0dd53d486465bdf82e0bb3afc3ff957ca2af557dd0ad96e5f81d6c43f544275b6d4c14d5a121bbddaab2ff5d6e532fbcc320f96a63de2437d9b67d97ddeaf4c96faeed094fb4b2d1d5935ec766dd3))
(pk 8 30 0x38cb7e45de091bdc809329682a5d8373cc6c3b4d327245efcf69cb36a4b596e57bd3515f6e06edfc8480937ad5479e30d7f1dfe46a0f2dac9dbc6b75dc3555fa3f4edb72bdc60a85ce533dae285a7f11af456d29f368d51deeaa741d7d708edff83d648e6d75aee1aabae0085bd7c176b4aec36e58872583092bbacd413f0d6f47299595ddbc475b9bfec3a6bf53d2e8be659cdfd))))))))))))
(br 89
(br 133
(br 135
(pk 0 0 0x0)
(br 161
(pk 5 24 0x3fac99cc762e6da548e4d768169775946c80c146a1b359f4672f93dee9b)
(br 153
(pk 7 26 0x59778e4a2cecd7b83c6167f03c4d7627e7e6faed7b7b97d9300364262532fa4cc93ec5ef34d45f278c2cfe15dab15227bf1e7b8b4a4de3397867b20b2cbddd6bd6b92bc93db852e7f37948bc049e03bf)
(br 112
(pk 7 35 0x3fa6702778dd913080573d62bace1fd83191dcbf35fa5d3630b5062f66aeef735ae4fd0b4317f4cb246ec2ad9cbc2a3e7d70b969f697fe01829e71d91ef767efb45d934bf57f54aa9a02d0958338d72c093541b3f1d91cfd58a30685a672bf4b87ecd7db4aad24be0d004be577a55ac2dc7af683dae5241be587e4d166ec8f7ce7e82ac51cbdfbdfd0b5a48e8b3512d725)
(br 107
(pk 7 27 0x69774891c19df69dc326b49af589a826d89a99fb06e9332c59dff20d4691c9b9abd8b2ef72fad7b0dbc5c2034f91e65905150ab13ef0543f7db2603fe8357aa12f8ad160fd39709b61f82afb7f576f9dff89a061372d934fb4c8e43992f1217e5d36d7)
(br 118
(pk 8 34 0x1564206c6f82d0ddb3f58abd1287848bee9b4e5dcd9adf7647230b0340dfa4366af62f1e4bc0fb4e6fd5ddc826d8d0edf49fa0c8f2acbb484082904db034958a7e814e5932ab59d7e4ef2fa12874c508d2686c82399b12fd8bb9ae690e6407924eeeaaadc785a0364cd6fb66a6d0e3900a3f86265360f69ec98abe9adc648f4964dc785a4317b357239ffc48241cd566bffbbb49ad62a4a39fc3344efcb855b4a6c4b7df6bd585b3f7fe2f7d3fa5dc785a6f5c91ed75ecfd76a659a672b0bbb7d2225f67f4bbc80837355a6f29bf155bef20a92fa035ed2e7f71e6f295cb345e0b)
(pk 9 35 0x22bbe0d9daf62f668e4faf9da616b8f5c8db968faf662cd179f4fd1cbe705489283665be497f5ff9fdb2b15a4ba04fc36ec726ac98e60cbfbf62eb482c87bc759ade9964c84c89af59fb87de3456ffd931d6bd1b0137feda5822e9f5f695bb15afeca5c4da7ea26b1a60d6ed7e9753f434d315589af31aa5387fd264bd7a063bd0ca7f9a2f45873f677de9d69521473ed16243650c8f4f9fd024707c97c875efbc5c53ac0b49de93fd10bbb23cfe864ba976fa3919dcc79fecf8bba7e5e217cb1a3e86d549541976344886ff5a43bc14a9fda7e8bb2458bcfa4790de21b5582d5d4129f8bd7745a392e6fc85acdf1aafcf20b6456fd32e8449fdae07317515d8d051772698377904abf63c8d0a485f49a2ee1882f206a7e051764fe523fb212aa56f9448f35bff17a2ca4ff7e591769fa2c5e8e97036c9046af15dcc14d04d457b2c8d52effdf4b267fb02f1e16836e460c0bc8150c51fb10f4e59d33e836ee6490977f6d6348d4717a9fa2c48781907a84bafe945c79485ab93fb7d162f4db349b0a0b1e736059ae2e6b5ea5c97b4d7556f)))))))
(br 135
(pk 0 0 0x0)
(br 130
(pk 6 31 0x698fb8c89cfa16bff5ca4b4c9a8e6d015fb34125765d111c6392d3e916144e3a67650f293796c5f4dbdc06e3244356e6b1ddc7)
(br 118
(pk 0 0 0x0)
(br 112
(pk 9 38 0x312fc975ff584b4ceb63dcb4724263db6cb423e692a140af9ff43565a6263da6fe8d815345dd0943e692bf454fe9153a050ea51a8b4337fa19317d9b6aabf26a886ade2ace7fd2ca7d1f709b4268e920aa178eb9fd0fcdebb3fa741542130714247bb7884e5030efdc65c7fd05064f3ab2fd1e733cc49b6c97ee59468435075ecc7b384a2d796508987e8ebf550bb5c74ceae157fdb3ee129a8486cde314f95c4f4235aef3a64b644a821b1d7087f7e6613ce5c97920c82e267f66413eba88bf4be934c87eaa510b998426046fe19657ed76d04c2e146d591a7a4d287fc671e3b330a38684f66681288db7136d2ee10fc821b7e0d6f3ce652417ac6d196690b4228279eda74fa4b964649c8fe2a63c6d4771e1a355523e8447a634b84c366f75b4b4eab70c5e730fdae0fc5c755c2b84edba6675eea4ac87ecd3affa020a42dc6f297f77e83550e68286a4a75e4feb9b8f7880e4e5912f7064c795f462cfe489ac0b5e9ceb771c77)
(br 153
(pk 7 36 0x459a7b24b4860771ef132d9205278b5dcebecb25e872cf194c8bca0d62f26eb036538bf306b65aeeb13b86d2734a096f04589857b3ce393398cb481d25c6f712c5aefeb2d7689cd68418cbc4de7f0994cd5b55c2cc5891394d356e0377a6ca5c7244fa6b3f477)
(br 137
(br 169
(pk 7 22 0x7983d7ae68f86eb88f350b8f3df415c53ee15715d881ffd66acbac9af20921535b57e6f9384c05941eab7f4fe925fd5b3f87ebf0ee422f4ab8594e9ae34139d57f706aaebf0420c662ad06565773fbed2eeb26bcb3528ae4ade75bb5566f253cffa7f55cbbf0cdb3f9a754d3d269f71652a4ba662bf3a1de3cd2354c538239af2c3cf37321810efbace71da1)
(pk 9 28 0x1daae343f01b831ca8a6a1e1b6fae4e6f23a923a894d475bed30eb9b2d138796a6f0ead945dae31e95fa1b22db8d9302d2abb1a9cdbe190266aa165a510d9bdda5b1eb7c29e795de4b579b2d3fbb5fd39d25c60a6f1396fac3bae6b83bec2e63c016f676bf0e70b9eceb63c3a13fe85c4831a213faebaafb2889cfeed7196cfb10dcc63c3c1332df60731e18b62a511e09b06857e5bc18abe7fd3fa2e3987e4ae712f592e755cfb92209ce57313faf2867f43eaa718af5a94db5ea980f3ee873d816bf3f9ce9f6696c0f1dd394354155dd6525e75d1dc6aaed47c1536d62a5cb229f69d1eafc6a8e1276e4d2124f599cb2920f5ec5effc05cb31eaacb5b4471a16b29da5e8f44dd88ad7c530704b99bd341a9444e2c75b525a0a874848f75bb51f2aca775b8595dbc69f1ed97dafc5b669fdd7be3b728d16c1c355731e5953f7))
(br 125
(pk 0 0 0x0)
(br 131
(pk 8 34 0xd23a3c765aafcdb269fcfa2f1d491e4267527b6dcf3eb075beeb493e45491496abee39cf347d120e6749a4b59ed5f78a9a0ceb3b4e9f54de79442e09ad508b73bdbe4a2ab5f9fc73c7dd30e9c49bfb72cba36de9ce1dd775a847b24533e87862b771e411d5cb1cf7ce0fa6958a21d53177f51d5f0eb9b28099c5ee3ad8432385c3cfabf6fa855c2fde49a6735dfedd9ec76a4042e6d17a86a8ed2d9f4a6e5b16684bfa6b75b2aa9543c2f3ebadcd425707)
(pk 9 34 0x3ac6d3faed34940a06e0a86fbdee147bcfdaa090d5450560b26132f6fd33b13fbdc3c1a8e2e5821b4dabef3cfd4f9fd55cb3bfdf8d6c9b1dc721a9b4399b265891e070a3a28824d7dc9b7f02c3b86a8ac9817de1f4cf256c47a3b97e4eeffc2ef1506f3d56e3cdb509283c714c84dbef3551d75bbc0e6764fb403ae1763560b16bbff1d0e68ae599dc2073498ef6f911f269b1592d491889079aefeaf9c78355b70770dbb5eeb7622dadd1dcb694f99c51eb11f261e73b838156e37ec61aec8e990db21c7e43383672f1038bda673f216dd213f9f499d20f0bbddbe6fcdafc1d03f9121f429862f0784dc64912bd9cd96a697e0a1256592ddcc9c76e537e6eec38fc9e61576057acf22433f9c13fb062bb7269f4010b364cef8bb121e0d8b997dc3af70e8527350490d62f11d9f52e52477081f2a7c75e534e663cfe27019e41677e39e8484e5a0a7d82254b4473a1a60edf29bf36951c9be360d07063b7d7119c3f2b261a79cc7afccb6e5b0562271953e0f1d039cc4e6a773d39c1e85b2ab3efbca66b3f5aeae5d32dfd))))))))))
(br 79
(br 130
(pk 3 3 0x6892e2d61)
(br 133
(br 135
(pk 0 0 0x0)
(br 131
(pk 6 17 0x11afb7fe43072ce1e7f09a4bc593291fd0091877be351f26f78bcfa08e85e24d0fd5a674929288bdda037e7d82ceff5)
(br 153
(pk 6 21 0xce5211dd96fa4efb2ef559fd77250950816d2917ba499c28bcf7f52dc3c5f01809bd93)
(br 171
(pk 9 30 0x434b81602c05341f08ffa5bebe5158d4131189be413fecd89ad7ab26e84ca94f5f77d8e6ed32c6a0a522350bdf7c1b5da64fa35268ac768d37e6437ee7bddc496e9b2f8ffddbff2e9150fc6d86d468db3b25ac147cfd09aac5dbb48342bd233bcc2d36a0c020b4423888fcad72ee54d0dfec4d55b5c8f7ba6d95be5653542f80cfa4ac167b7192976986d7069861370945dad7df158087e437aadefc010641f508190832283184d7e5de0b7c0f97c0baa0be23aaf20af6a5baad2ddef07da776ae324f6d2e1f0b0fc1aad77fd8bba65fa902664c10d79a5c0b5fb7eee1df0dc64a528e64d9506a352ac55c643f2694affb43ee84687ed3792511b86b1525c65770c252975bd0601257d8c2c0210bc85fdf15bb4c8bcc26b14ab7ee320dd40d5488fbffb2692b761876d2ef69b045da107cc3792682109a8a47b8cac54b94adddaa76b90dea1e8b)
(br 75
(pk 0 0 0x0)
(br 87
(pk 5 16 0x37fcf2a63322d35094aeed2bf078bc05c35549)
(br 120
(pk 6 30 0x6152d08ce5e5dd590cfefd88dae78f976b0469f4a1df1faa4a2c543513585afd25a5c364dff94ef5378ad5a8b)
(pk 9 35 0x15542f29b2a9b65f58abb7687edbef82544cd021cfd48cde2880e5291df9a2fbc43f797d91ecfc06f707cfa732ea54360abdf342fb3f99218025fef1dbe745904f74d793ac0cefed6bef917629dfe66f4db28149bf53340af435a13f5ae539bc8ced30c03053cd9f343f1475c5da8cd88f3910265d24d99cb57ab86c1695c94c95edb8156ed750806f395166f1466d7a72014a12f0beeccb2ea7dc2e58f9c3ea13919d429f1ab96914582f9cfdcc80a1add9fb427d72d2b4895eb5ea8d0ef72c483e08562944046b49f4bb2e8ed1725362b296503e2898648f788cca9aad7d8fd0ddf0e6c2c7ee2ad2123d6513ec926caedccffff378981cc0a6aed458907d76658bba1251786c829f31eed019968acc88b17897dbc64277ff562945a469bd36012f9f43dc82f10649af2ed79e02f31a7d27b70d36b0b2e44d1624066f64e4b4dffb5c2f80d5ad304266172c1576a6c5623f5296508d1f5605f37efaa8d7fe52ad09a2d6f7e00f9a90cfa3b5d9be9acd17bd5f61aff7bcf52f837267190d693ee6f28cc2066fbd45e8f69315afedd55e5eeab7f))))))))
(br 135
(pk 0 0 0x0)
(br 153
(pk 8 45 0x45a91d4ce0f3149695c9f5ee0ce4f569b66f26945ae05b260f8b8dc0049e992c59492d421eed2199d5a4f65759356d7dde64584137ab62d934fb8645a7a648bcb9fbc56d4055c7bc5bad774b99c9e7d5b564cc8afde7bcf3426da6a5b71827c395aab34e5d41b8eb4579aac58e672e7b5d6f20374f28ac44f73122569af7b5142dd51e4335148d75c0082975561fa50f09897b5d6517d937dc0b039a794b966dab415cd1d769aa841e0585bc619dae9e72205afde4fa6d508b1e7cf727b66ef84f67980aac3dbeeb26bcafd9a5cf9e0913356ba7dc6c30324f56934c3098ba1e6ea5aadab7c3f3ffed4b1e4c43f31936c9ad77ce13353dd3e3f1664f296caf645f11a6ddeb7018edc72444e6b3f477)
(br 112
(pk 9 46 0x1837e67e16dfd94b1c99b5663dda88ac9058e6a24b92f2ce970a54968ba8bda54b558bdc2933e5fa894509e3c4a7eb4c7c9265aa61c515298f47c563970b486d25e7d6993e71de33e83a3368a3ff4a745d63e7fe24135670dea9c68f1dd7b5350d67c5f65c7dd81226de5f8eb9876bc64afb36c8f1db2284d4244c259ae9897fa875ddaea0c299f99ecd4fd570ce129ccc326dfb96952eacf7a6e3b263c15c2e3d1ff578b28960a2babac12bf64cfd72cea730fcd447a594ec977dab5d553ef578b29bc7eabb684d6d7f4fec3a7c261b06eac27dcbf22a539bcf3aef135fdc577311f32f2276a151fa049a1212a59bd56e139bcfcf3ffeb71a493ed750e51d1ffa5dd8ced39486e1ca1258ea1ca253bcbddc673b23dec857a8d8b5e9ce4889c0b11bbcd6b771c77)
(br 113
(pk 7 34 0x7eb1567eef1b1ca643f099e851396ae7aed09ae555de004f522fd0f26a7a454babb3f83205936dc0e9e9ae4c3d0f439572e9ce9ff2ed02dde8731fc7ca2dcf75c3f4f49c1e9df1019a87a9abd50a54e71e27b3ee3558161377a1daeb92ebb5b42b9aad87e9ed909a7ade1fa7ae6f57994df6658be4b7f477)
(br 138
(pk 8 34 0xed71810bdc849f8bcf289b55a79b8924ea95684fd0553ee59e48cf71190d10832413f9b648aff63684aed2eed1d2aab99cfee3ef3b6dc0ebf7ceb96cde71a486fcbdcd606e6d92d3ad2b7df3aee1f9c78235d51d120c9fc824fb4aedcb01369334209f193ea2358d568741b8352d006aaedc782aed7268ae1ac8c08e2ffd770db79246b053fbddb4494de3555b07e7f3e86a42510eabb8cdeeb72d7679c1db9ae50d72be55da54b60ac49b644e4b7a86ae6a7e2b862a155bb546f94696c1ef2ed293965709a582ab2090a95715a63931e7d1b565249af3e62b9d0495ca4152a9f1b6b9cdeafb8b)
(br 163
(pk 0 0 0x0)
(br 155
(pk 0 0 0x0)
(br 166
(pk 8 41 0x368b4aeb6a7e9b623f5dc311efe3aa64e321bee2546fffb487eb6d59f44bad32699130952ec2c2b8b7e704f989674134d5c8df24992b8507d149aad188540f619318fcac7ffc2087df806ac5ffa1f230d420add44d06a56087e8f12b6c06e62e625fe897b57b942262b1c3dcdaa633f596bb539bfac1afcb579cd08ffe8754a1336dea4d9a4d3eb2d2d4fd76d528819eb218a10f79a1c153f4a3be60ca198c9662133114ed375616fe9457e4d5065ab859d3b75ec8457cc4afe085c3693e8c71cae5e7895dc8ab2d0d98c9441b7609c55c36b8e2e3253d08db1b897c402744ade976c735da5e7dc9b941d695dad3bcfcd26d923d95a40b098696a4ff9a857ef156f19ee485da512eb64edfeb8f3f84d836956a85e64b5b8b17ca6ef1180c913589c76b7)
(pk 9 42 0x6398904db65a16bed2a0cb4baca64a34cb4964c73a11d47da7162301bbd6e270bf79d72bb982d374d71b758a54d932188f56a3e9f8b01e534f88ec86917774a035088f7af7ff40794c87ea910e7ea6746e4350b5873b72f80516b75fa853eb949f10bf8bfe8914b78aba616827e6194df386c86a15f84c3adf39c5b5d6c15fc94e5d0b532c98354cde978b5c94a4bd40b47d1bbc424b60311bbd6e6b19cffde233f6dbd3f17c91ca0a53e5d28aecdb0dbcf1d32c0b09c586afc0657b2730922f2a5d42b977adc91139af8c7602af5fddcdd6b316bb80c461222d5d240623092de535bbd6d44efe8befd6d1e465d3982e6fb691abf6684cdfa10552457993ce4d1f4b9e78cb6e32d315ceacc580c256eef1d9226b13bd45f7d0c5d697237fec5916de45adb848b135c9172476275914fd44bc58950bdc062343bbd6e7d17cd69614c367bd937b342716f20deb1d92245a59cdc66b4f80c4612ef5b89c5f4d05eb692ef9fccd0f3dffa57384689f574b50c5816e35f9162554460335bbd6e2fb285)))))))))))
(br 84
(br 133
(br 135
(pk 0 0 0x0)
(br 120
(pk 8 24 0x29642e6658a7e37436cf9516a7e1f92d7329fe98e6ba53f0262eaae6fe7aa2fca68aa1fadab991e0ab2d79b961f19686769da46bb289fca7ecb5de841ffcc246c3f442b74db0ba8a0fa08cf8322d4ff5c7925033ec945cfe12256084df617515ccabe3fd154fea7e2e6dafc2473f322c8c368ab441305d2b78de7f2d5e201bb3fda49a8486a2b5dbe925100899fd1255f368f7839a5173b5be1bf2f102d72135fa481ca4d76f04fbc01fdbcd5689f624feb5dda1ba7e8b626fa9f8497caa1d4aafd2eae5ff835227d514827f17ca292048ebbb5da2ca8b35)
(br 66
(pk 7 23 0x1be9b0179a01aa6da79284dbef209cc8d179ade40af3eee172facbbb3535f606f7ff5ea0efbd4261d937c82f17dbcb26e10fc9e90e899a1a70c0816b25f091a0dbe2f8ed445dcbef779cda9fa2c49befe6f)
(br 210
(pk 8 23 0x34864f25990566affa4d0b265095b967b82d9132340c435d4d8671a4379513cfd4b3a2ed45893dc7bb3b96908d6532faa2ceb5d34bd5831cf5bab9e2846aadec5d51c79ef04b37cc5665a18b74879aa17ba2cba8a9551635ed689bc8c6732c560c92fd82306ac84686cebf60d45458bc9471f320bdcdefbfe8f5f7147bcd26a1701a6c8265934fe6fdf1ea020302d7e92569581ccbeef3cf1aa134591b7d36d1d7)
(br 108
(pk 8 36 0x798d7645fd1a5d71f5531bcc765164c910526b4c3f255dd2e5502d0b4c3f34d29357ec9945da19dceb4bf6fb2654332818110c16269584c7312552ef434fc439b07f49a3b020ea10fc959fa6d7e37c409d09291ecaaabff71db4fc6b25a201098990391de20c9ee9f420335145344369ff447059ee1b7e5f81d286a2b55ed2869f9bda39a56bb41bc3095fb4c4d9b35e9f92bc443f76689e57ea8b)
(pk 9 29 0x5f75afe84ef4337edd26c5c9b0582b45fd1aa499bdee0327b4c9470d247ed501a447e9ad9fdcb2670ec9d63bcd431ece48426bb0a5daa4b3205d20d406ec1dea3ed15b234779aa19640643fe9710677d54baaf66d996ef209a4bc994f7ad0bec9a4854294aa5625fefb87d9337720ef8ad2e49f7cd06abbe6ae7b4ed31783786cf62677fd564be0d67ee3dc65fd64dea0a2b23a89e7bbc5f27ea9fa2b47d773e8bd9334fabfa0d1de246873554937e0d5101ef8ac28d7ff93f8a98250cf942ab710be564f28b4d1c7bc94cbfaabcb1eb421504935645ea35542b6bf3169be264be27e69040ba15bad302a03f37f426ab36485de433bffb4fca16fa9f9c3f24bda251a9ac97a125cbe4f01acb27a28b126f8be658bdcb4f82a020ad11abfa6f0193dded325d7))))))
(br 135
(pk 0 0 0x0)
(br 130
(pk 6 27 0x12ae96fb6bb4e1f9fd9abf3799ca415ea4d551e62c249a4a6245ccb34ce6f2882a52925b174db29221ab23bb8ee317c066b)
(br 153
(pk 7 37 0xa37ed261eb89f9ae3d2e793508f263389219e7a67ba502ffa79b68169475cda7f13b12fd8f13fec799af68c425347bff78c631f3cb864ddf02d353a1db646d3b798966b2d30cfee3a108cd74f6f284ba6184ced0f65a7f7187e9605ada1370ae4bb84f2673768730e5a67efa63d6d415f6ae13afd4e2c5f779966b1dcfd)
(br 112
(br 155
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 162
(pk 0 0 0x0)
(br 187
(pk 0 0 0x0)
(br 110
(pk 0 0 0x0)
(br 118
(pk 0 0 0x0)
(br 137
(br 166
(pk 7 21 0xd12094f6bb94426870504ff43f79e091704cb957c461807cfc861d087e0a7e97ffdcd07d61e6b2a42172bbfbc6f70f10fa58cf769a0907db61b764149af170d2e1a5ffb84f5cd304de62df9166dbabb2b9d)
(pk 9 29 0xa2eb484757e5738f670fdfbe6bd9545a95d77012594e0b95ba60ab84977e59130d05edd15ce85fb792f4d329213cd7e97fe78369186bf4de570bae1fbe607dcd7fc858bdf38e9047ee95d8e78fd8fe9c0c9259e8a591dfb0748e366747cd737add3cd978b344761ae4a6a2e9967cf0d2fe1cf11d87e53718680aca5aed8809b782bf475c698d457d84aed34671fa6fd3789cdee5759971bd9a0a3a5a98647d949f97578ebbdd2e2f4aaec2e071da8ef4c36bb5902c385e0e4736c9c9656bdf8f0fca614f4cae884745fe65958abb348643a1307c271734dfa6d95dc32ccb84b8fff2e4bff0e7607656734d0bfe8fda10fd1bd5c9dc263d24cdb0fd6e832f11af771cf235508da41fdf89802363415bf684fe84b48cecfa152e2095fdcaaf7ca11905e4fee6a5dee87b3791c4b42aecfb64f20b8678c576d3fa677fe4b78bdcda1a7d12056b9efd2874bb529c7c568ed575d76417b9b450938b4d7e188e6b9db84da42d7634d7ca977184deca1fb9f))
(pk 0 0 0x0))))))))
(br 118
(pk 6 23 0x34e485ab6885be0fafc61b9d6286b4e312b37f5c97ad1afbd9a07fc9da4ddfbc43448b9c56f252aefe8274211fd43cd76765)
(br 137
(br 160
(pk 8 24 0x749c275737fa81c96badf6a623c3a3e6da7c1f79e21d1dea0727c5c878f93f823a0328ea6cd4a4fe508e4a6770c5d3eba1dd388e0ea395c9685ba6f17ab284d9a0abccb9323147d7076672303878483635ce6fdd32166733577dc3a759dbff47c96a7cf7532fd1f66bb52fe6aa484483abfe42d8205e984b2d66afd7709a1df65b29b78ad7bc3f1d903c251f0ef8d949f57353ff2b88c3a71a19e2f37d91ea69f27d2529e685894af1f1725db6d3841ed8a7da48c2dd714c3e3515c486a6f4bb2d60b4eaab6a4b5c794c3d2c2ef6476e3f5c17274b9a7c60cbed1f36c1f4f8483c17f32f)
(pk 9 27 0x3a79c6fe51c2d47c561d4b4da4b20bc8ae26232acf936dc30d09904fe04dfa4b7a99d95640b20a3e1be646484f59a1fc2e63e6a84615dfb0e9f1ba8f98b4e975ba0ff196528433391a5c7a1e36aa8daed708ea9f0bb2ac549f233878699b0e0f9aff66b8d3aeae0fdf3f929e78fdc59233ce6d9fc2613ab8fa341ee109d2e7f09bac34f5bc1ee13d7252306435fa1fbc54516ceb8c82976fbec1f128781ed27aaa9a15c77c8aee6243cb28973efd66ae5e22a4cdaeb2e88ec48c82126b84de448f0113b867fdf7d92824eb4e39cbd09da1452e9adf14b8ced960daead798b69554ed171fa0ebdbacb234fe4be52392c4ad77982d0db260a7e82dd769268691fb433b14b3cea9fca21e250692b055b7170cfe513291ce73e33a584c5c7cefbacd75c50460d2f911d573cac97bb145692315795912052c723d3e0aa58af5ad383cfef36688f7979e0c83dc67f491d4a01398f5710783701f2562d39fde61d2932cbc87824b1cf37b0548f3cd07061044a49fc191d09bc6a81d969d6fd37f5cb7426a090d52d945facb40b5f94ef10fbdd2e6753))
(pk 9 39 0x66c2afc564109816e59fcd49f08d720aa8577c1be7338dd556972cef3ddde1acd813bceee138ceae22302ced0706f97e72876f198c85abf35696f8ad251c2667c0de5e3038e9ab4a541b5b8f833e507d71459f02b3be772d1f6d124d5a52cedb24d8d5ccf46765037269b5f3bb5399aaa91eb20a8eed34ab967f5d85cb67aef07a1e812de5219cce7591b23b5dee23eb07a0fd5af7258ebf5e61ed94396e6c1ee302c770175bc4d64e194f4249a2715ac8da6fedea532e95cc4cb7f40dd736cfe1f9055af135a641e5379b35d6659345b15cd72bff49a43064abd66b16f3ff5d33e9aecd92178bf92b7e4517fa9262f2bf07c350b10daf9405fd40b76cd83e6d8ecf1ca79f3079cbbb8320aa7c075309b34f37e9958a5b6717e4d03fdfea7acd9fd5d7683794fab744839bd75de66dde42d210fca6121a745b3d15dce2d8bc363af12969c560f10e4b35de79aa57a11dfea3ceb9ceef4775a42e3d0e6b269ea241e221efca531ea84d71d77afdd63d09655bfba7e6f))))))))
(br 130
(pk 5 17 0x1709869be2de5547564d6d727b69d360371add61)
(br 133
(br 135
(pk 0 0 0x0)
(br 120
(pk 8 26 0x12128bbe34ad036e6f1da6a730f74c33193ed92dc16fb2c84c34cab204b2c3238ac5d7e0d5be48d233e503868b8cb02237d964ade6bf43329f6940c071fc35da37b9812399754557ff239b4978e607c6c4842fcc1f2897486df05cbb23778bcbace12f22b69fa9ea2c89553f86486f20fbbc474fc09b7e881f7db061f92a9ee9b6e16f28768bd4d36fbcdba5c6705a8a0ec685a7e91e24091a6f77b06ad2887e9702dead15ba8ad25e5592633df810d3fadd25a239515a518deacadf28afd2e05bed24c954fc0cca863041f672b3b75cbe8b)
(br 117
(pk 8 31 0x67ebb694d9744c042d714c78e4e440f8bebf1cc94c8d71e7e8ed93688b1d616ad01cfd2386c308bc1b1a02ed2e99fa494a66ecd1bd00e6a066686cce5d7d8bd7a720dbf48891f51220d3f8ec260d0229b14123b499b3509b43295dc6de4cfbe17fec7fc98cdd123d68ff7e2f26fd42a5c66e96b1d65f2785ca2130befd4da5c5d0333f26c5d2e0323c5f78bb5fc1fef95835f30cc39a354e0a336864df9d90ecf9c76fa7e85a5dbb4e63b1a6b3b4430a5dd9cbb030be76e2b269f3b6c93ff66b15e7e244fdc544317d9fbbde23e82c8f358515dd689cc9721bbd10c05c309cb936fb02c9e6b70c06029737c5c99f272359229b60b8a1685ddabba5c61665a64e105d0b4d9c3323da014f1a5e80ecfae5)
(pk 9 33 0x26c86ef4bbc82a3549369af495ee4f0186a2cde99cbe5e8c520b4fa4d32395fbed6ed50fc2b6d945a29e2eeaa53dc9562afc2a27f9a5dea13eab4c76f9c15497aa5c2397cacd3de4ad17be6834d6f3432ed9a261e7bd2ec325dd28169709827e692d12ed0dea51031ee77fcfa5e60de9f7c0fd459a02a8621ef91c763566bdc5ebbb0c2fde8cf5427362ee6e9fa2c49362feb9bc25023b62acfdffa64f575b06b46a525ab7de29251769da035e8ee6cebf70903b44ed0d4e6ce017d4dbc4d6d17bb79c332b7dbc8f2e7b8a5a42d6f27b29d7769af495eaf3bf0bbefbb9966b5f80c4c185a3e1302de5eac99ac8ebdbbcd2c8cb032b06a6cdecd1bf45ee9ea7e8b231772fbd4d6b2e184c0b29c820a92a5d9a8f808d5ee4f68bac1b06a180bdcd3bdda5a6f54d9b605a5d3c1b9a0db339fad38daa0d97b35240b4b8ce564325c0bd494be02a6a2cd52f816f4eff73bc5a0dbf2af928f589e7b9a8bfa2a7e8b1217dfcde1f))))
(br 135
(pk 0 0 0x0)
(br 112
(pk 8 35 0x43b12fccd97379042a9779986f224be6aa97509a532d6d99a36669a33190449a61420e93873503ec78c7c7c190d75c344d65ca67435732589d457971dfbc88212aa3d3292b202e1896351589896b61b6692eb2bf0fd9434a674150e6b84c366617910648f4ca49b7eefd026f75fbf4ded1232ffee2c9ec5fb5c59032971d7ebc5bc8a91cd70a31bbd38b0d18b62bb8bc48164598bc4e60ad10fcffc6bd917f645a09e2d739828160c88f2e9c069f77adcd6e3af477)
(br 153
(pk 5 24 0xb3162486677593db4e05afde6df65ad717cb6b729a6dde233580cd4fd)
(br 137
(br 105
(pk 6 24 0x6a1b824dcda98f0637581bda6d054b25ae3c47875dc76137912c4a8ed243b7b263b12c5a65bac4b7659735c415888e0b7b11cce1b59cafb47da71e85deef5)
(pk 9 31 0x29a546c3456c9b13692c115da0c88ccb06c3c051b259be4671e0ed26d04508ce84b1b9708c3d0c5905ada27416684edebf0c50c2717ad5ec3a264aaa988796436aad8ebdb2d07b8f0bbc8ec63f08c446974c299d1ca1d7e79c638ad9336822b96d239e43b1658f85303b13ceca95699b6f432e1d7707c347dd0bb8f7987e05a8a4b07d6fc97a260a94e6d92bc59a5fb34ac7ed5d92c3c08417f32e09e488cb20a92da709ad9d0e85c4e87792569c179709b36da82591b7c11596d8e31d761b0fd9a69ef63e0197f21c692819658ebc88cbb2a7551c09c26c5245c741ef725656708cb26f0fd2ecd1bc2e1fa5d9a4e768b7becd5dcdb5ffb84656fd0d196470d33acc381307bf5652ef16687e1a962dbdc62b2f93de8aabae189b4147f1d475eb96ed697991bddd6a2bec6eaed54967a656f91529c35a695597091ecd1e832026191de646fd46e3b1fa26977bbc87f21dda477eb864670fb8fd5ed908e3764d6cf7a2bed55cc3f4659a68623b125a1fa3ebd537b8c405a3a533926ec7ee5398b8f41e1ab3c63792a5c2ef378ab4db75808169946eaa165b6f14bfbf19fc348e4b35))
(br 186
(pk 0 0 0x0)
(br 131
(pk 8 33 0x24838a7da1728beda756b5c1ef105139b4d9ec5e5322a1763c17c1d7e731fbccd8a32407ee78614b84de2743ff79d7a135d9d62410eb2de5451bef3b598f1052ff6ef2b5e21f2407491d0c60335abd918f3db86336ad5bbff759fdde235da55cb32c658451cf36be75ecac1f9b74e29b4d75398d32f97ad826d4bce5eb5ca75dada420f9cce85d07790796ef61777d5148bc482d99668299bc982332cba1f8be0cb5c1eb777bc5f63a5fcdadb3430c9097d35cfa5d72da52469363a0f3d13725d62f8623f02fb19207df7587297537783d9a6bd503e8220919ac3fc9b70c7ebadc178771f6d74c24f9f4e0d3df5)
(pk 8 37 0xc5c64a1a05070980fe596a5dfa7f78aec28b058892126bda7f0d4140b6f216f9d83714968dd0455ec3c1547dae9f3f8c425ae1fab46e9bde69f47c5cee095d83831cc66ce8fe3f82cd8d896fd85357ddd64d8a619b1bf2132723f64aa82a235d81b85293fb26d2f2f102b681d2e05bb7bf2877f6e509a38364d88c2d09bf5da7d83df8769af19728ec985a7ebac1e1207762e3d1b9223b0e51f8d7ad2e11a8373ed70a7927cd40dc47a3b1564c15bb10f7c92bb23dbe9764de5aec10b53eda4848c137db781d6c079bc56f302c6a3eadb3426eb7780d7e2f0d4d91ccb76c416c87d09bf49cf43d029ab987a961fa7a2b25974b61e90b0a1eb5a1ce608ad3019bdf3af557d56e5317ccb)))))))))))))
(br 169
(br 99
(br 135
(pk 0 0 0x0)
(br 137
(br 112
(br 111
(br 90
(pk 8 25 0x35d0e90ad57718acb4437563a85a6f22d54deea306322112c7fc1fb3a49af7510f73df7510dc26bbbad645250ad6a8f25f860229294c1f5abdcdb57d42a325a9c274f9283194efa0fdd66da7b14c6117b2723c47c1ec6b539cbe1b9e65c9f0c94776391ab0d70eed5c3064fa47e993e0dacda669f6abf2447fe1c969767e7ba9f54d682b313385a0fbac9ed46bbaac18c7e2e0640d13959465e0dab479c7d9145aa44e44ee7fb8b5ebaf2bc6bd75b)
(pk 9 32 0x1c78b8958e7583346a74aa1ad2db4e1da89c786cced3694aacc5ed7af0c494edc34a948d56e8e24b07d5f6b9d2b495f4255aa444ba557a986e7d18aca6f221c44d56926eb7d8eb4e2e18dec46a370dd24da755df8a2af0d6ccbf871aaa15b991507b651d92d1712e7c346770b76aca6a5edada7306739267150b29c4fe0d549922ca7d0b8e5f6fe94f46272d6e228f06e1693f5bb455dc62a49897a37dbc887ca33881feb11a52cc9f714359c52d603e2e8596ca7578e45cda70c84bd73590be1b8afb3ab36c27c9d44d6f5146b5c35dc4b17aaccb4d4510e2d730b237ee11a8f2fdf41357b06a719cade45156d7b1d9f9b653bed1f32f86e07cab35d38320d54e3feaf7a9ae911833fe357bae1ad6844886a07c2f469419119b6e1baae1c7e1666707d5ee1def5d7757df752feaaec36d32dab1c308e275a9cd70c94564555fb856c3a3e670fc96d3ae5109f4c8584f666be50d2dbdca729f9))
(br 90
(br 107
(pk 7 26 0xbc1f01ed9a0a94b4accce8f986e1f935ae9f027f5675a5cd74bddca74633aebc9b7e43a517729e1c3bcd69fb145563097ef5158d2bd2ed60c20ff0c87af818a1a7fd2a074849ad0dd6eaee15f73d5e2fbf386a2134add6ce4a75a9d5f14461478e3af28ad97714f2eca6b7fe7ffa1b9485e3187186e564dbf04e56345b1794eac53a5cd7c3ac7)
(br 89
(pk 6 14 0x1784fcdb0650e172d5d63a93438bd4eeb0c2ad38dd60cd638db884b6dcf53aee908e2084308ec8cad453e585c9c9268772d1e1e8d65)
(br 103
(pk 5 15 0x242a303e711d442b51c2c21ee7bec47c6365795dc264f6e1861)
(br 19
(pk 7 20 0x1f8709bac1501e5cb775efcac70c8fa10beccde31d61c528ac26e5c3a217781d428f01f4798a568a75f6bb061327b51bee4207cbf0652e4efb7191ea157c7aa708f4a96064612b1c7fd4724c25a55b21ddef20ab5c197dbac5dd86efb530339aa151)
(br 138
(pk 5 12 0x59b73cb352d2d32695a317bcd3d635ad9679a76aca945e95)
(br 121
(pk 5 14 0x25dad2ae1697aeb94de556eb69928213faa7)
(pk 9 24 0x34c744b2b55aed71322b50e93d99155df8d39f15dba438d508feb3eb90efa75978cb56b6601d6a1ba451a9f8c5baa10c6bb986efbaab1c1086106452e7886eef1f75b883f084087acc370635ba75f0b173f9625b22e14435a5195bd6942335a0d91987055cb4930c29ec7f7bdae268f12cb5e192eef69832e3758a70e5a8dcc2d32b09a498e2e161ae5afd1e1719f2757e8dc365512ac0a6770d68ac064eced2ff4fad747d9f99cadf55265b8c86857424e55cab295ad732d7b6511fdea3d26934c4cbc43ba93650d519c2c8fef07ea6a25da442be1f6a55a8cce539a6bbeb0fda734e316ae3272ea779d87e1a29144d343bed5f5acbbd4354c29ddb3f884cbae31644e310dceff5314531a5954d5f0d5aa849edae3141a13f5be959a67443a9dae6be6a8c3f16bde72d28323ec9d343e51897ac07d192b128d479c665b762f1dbca7c4d76a563a2d7d452975699dea4f6ba8cec55f4e32718ad612ed6875272204fd3d918e6ea172c8c82a4db68c6af81d4209fdd9ae9a35a1c2f31566a1b89d65ee8df183672d9ce2d095be4b8a9df6eb60c9566bb26b8c3e358c5e4570ef514c952e3e25d4d83759e522e32cd2ed7a350887ebcd06c6e9df9ff)))))))
(br 62
(pk 9 23 0x9b9670e79d42055099c7ae63518f9f21f8465a88622bef1ee900214a3de2d3dd0f2e29aac7169dc23ae199d423527ca37370b8a8713922b333a9313b5d20da84aeecbb7a8f4ce7ad9ca8e29e996ffd1f1a85d3e874dd2af707a913b6929f289ab31d6b82a84bc53816f7f5a835f8e8f56643deea8453a8aadba2aeb426537ba8c34b3af288eabe7a8b52ecabff238684a63d42b13384e567acaa7cb3871eb28fc59b10c535ae6a3886a5614c53a2a6aa86b59ff8eb3e6bb6c8f35c5e1b1498d4cb695dd08e189acdae70ead543aa4342b47f78ce268e8d86b660fd96d20631ab74f40fafc230fd35562ea6d848b42fb51a9c13778f41965a1eb2c351e827decb40a341953838d061684527d0b4a8a6752a5ab456a329cb92e9ecb9eab5789efcbc895aa2258fcab2176e83febbbfecb485bc8944a707e1b4bd8e196bdb5d952f08cfc32ac322b73f5c4a20aaec1be157853e14a0c8cfea7af2c57de3bc5587cdbcfc6f4e77896ce74d765d218eba8c465ffd)
(br 76
(pk 8 28 0x13f3885ad635fe8217a87e39053a86a0678587c9747a511977835c5562523ea491179f59a6b9a86b399a3617f90ce7ff9567fae6336bc94cd0a4b0d2986d77a67969e9c4b2ee1e8a6697f2ed3805543e43dd80432185e4b670b51336bd710df70cb9701f0ae1f4d7fc96578ad1f7ae92bdacc4af67098692eb89576710bdb1d0e3f052665ff50b69c9c9718aa357b6c65bd50ee2af68498324bc6357a9c2ae1daeb75c2390647fc6c55a9dc3677ab4c731a34e351e6bbd56efb9711f9c6877fea6171ed738ead4525e699a73055d8d436388197feceab0421a53d781526302af568e20a6c92cd6eccdc1a5ef0db6b810d529b9e1ad3a499a74cef1b07c27733d)
(pk 9 24 0x4a1ab38cf3ed225874a8777608e8c191db4fa633f90a6946b6769c36f3b1c25d32318d99dcb6d846a3055717969c4aa30fbec36a707e01f2d3a7d4529f7843b9b4c62ebaecbc975d8477e5fd1832ef7dbc8ac36858be91496cfc7293f15a1dde3bc7e13dfa8d7dabd58f424d0e9345ef543cdc17f1b0dc3bfd42a3c6b8fd6a4f94f7e57bddde87cd04ae9a9b8f9ba7e5c1583f43dcfa55a685de97269e8b33b0ef8fca7d0635e74a687568ad71338f44b65244cb9303bdd9a07e8cb3671a9df24c5e4b9ea682afb4f95e38f3dca957ba1ca6d312a1f70a7c6c353a33b2c53c7db61abbce25c453b6df6cda1bb26365a67fde954dc3f668e948a5ebb709c2231cc7a7b1c7787df6a714c1f42cd770ca76692c76bfe42d7771fea88d33afb097c785aa157898dc397063579d98c8979a99050f7d5ee5792f8ced4fb4b09b343d9f0f6bdee2ecbc5614bb77c3938a63d57bdc264d71a1efcee78f42c7f51a0a776b749edeecb3186836b1c4ba0c144ba1263bf4cabea725cf3deaffe90e244f5f544536b661)))))
(br 116
(br 160
(pk 8 23 0x1985df9a3e364f891bb33ca198ec47a6065a656f5ca82ee724999fa3ebb60d2ee59fde4dbad39d96c93b52c999ce53c23c998e1698d8e7ad33f5809fd5f0fcc5249fd8bf3f821eb4b96a9f1b2d41f4fabdf6ed5dc1bffc86193ef4e70c5ce1e0cffc17eb1996bde7dabfdcf10dde53c2798fc778db6eace15ff03aecd3bd95b5e60da69bbd525762eb7b391173bd19076935a02a40cfd8a7118cdf6cb3bf96afa514a1de6ed51453f62450ee1172ace74b69795b0950cbbe3e73af636cc51f98cbdbbd4486198ed4e7ff9681965ace16c32975ecabfb25dfcfb332ef5f24e5a57e8a7dd7bbd28d3674a8c72198b497fce25143f59ba12cae6dcb93dafc6287e3329d5f12f56538d9c3a7790a787bd5ed206c5f284daabf56bf0fd5ed3a8a338f9d)
(pk 9 33 0x4ba5d6a53bd456d386dda515faacccab256f12ad84fd61757885aedac32d2a180ccf87c37b2fcda44a332d4a2432b9ceaf0d5fbd649924c7ff66d861698ebbdc2ad03157533518672a3a0ca4aacabf75149405871d4321fbc0f9ba0ce1c5a24e4eecd34b12e941f391770f7b34c9c4b12f4f4853dd32e54ff89765a512c9fbdc763e25497dece77a1ef431e164d1f1399c60acb966dc3a4a5c728f8eb262733b58c6ed7a071b384ac673799fb4a54cc957a69ce9f76ef297e7f5dccb1963a6b6521aef2e313581f842745455e0f78ac3f0ede8b83943aec9dda2b28a424307c663fed3865a5288ac661ba2618f87e53d691f9225a297f2a5955e52ad2fee43a3e3329c952a1fbdfbc5387e0f8cd58ebdd69d4518a437b9d06d9ceff521d65ea07e1b305ffcfe1d4503acb15da3ed20da587ebd2ec3f3921c917092d761b0d066548f958bd95590d5c4c4549150f67222b5de555efa680d1b698c2cae9729e1069d77834af95e64fb3a3e0d82deb4833e1f5385b1d1fb332e4c52b36fa3e67694f98ca5c738b5eb6429cfe49e633349d7a96fb4d8e3b064db79b4ce7692706b631f32cb8bce7c8646493a61d6ccd373a5f9))
(br 110
(br 160
(pk 9 26 0xca1d3b56390e4ea21f81f2bd68ac4c150eead71338ce4bffc4b098ac0855899d80a6315b2dbb87fca3c628a3c55d68e743abaf74791b0c98379a2a22ba660d56de2e69c19aa559945ed3e49573956ae2baf07ed38048c91055562b5a9579a0b517054866d9446eb4f835682e56663985d2a6d82a673848f12c7e46351ac973e1395f6994c5e669c358d8e7b49cf562306f281f0c82feab9e18aba3c1b1308d57c23504cd3e14aa8a76b56230ee91a92a6bc1391396e12b89c760aa3e87b621afacc60d4e6745ae7e398b4737b97af754507c27570643be4235172dea118fcab67f96b38aecab2e11d9ae7c69374ca314b8f8d5c257ae0b8d55eab6b86b54047fc62b35296471548a4d6d4b6b1f31bb21dccb248b9c354b18b388fb7e98ce5634f5d21339cc88ba46749359cf2876bb39c46f525ca945148d9b9e33a59c573b4cbb698a52d2a722944bed176a648e4748e797ff2ace284cdfae849bc881c4b4c75d876150fc67037a285db1af055a66f58587ed38265871881f4ce0ca847b39183f297bfa978d6bb122f567fae0aac829483721329ce54cfdce2be1eb)
(br 166
(pk 8 26 0xd3491436bd72d3e3a312640ef5eb14f5634ed5684fcac94272ef46ebc86d89cc62aabb55ea85a50e43cddea346f75bd6c8375635e4f3f3ade46b9f0a293eac90c15e47565ace339bdeaad656c71ca7ecccde33ad66df216a133bb51d55abd2b3286c15a4a435beb4ca4762b6f92498f966d369bb33f3eeb8da6c4678f8c66eb37fe1ddd807622b925d99f28de72056f2d74dd66d3050d23f963a85b3199dd68fde8cee39f0e556e74b1ce0a9346eb2af43524c7521590650e0e52eeddcf15c97ae304758acd83439ea7fc715d9d7652157d14144b76af79f18e6a5)
(br 98
(pk 5 17 0xf519c68dab09b847ab88e4e13fe1daac2ede55f73c75d6d143f629a9f18ab83233)
(br 100
(pk 8 21 0x972b497ed1d66cc6bb8742827c6ad0fc96cd7991598dcda9b65dc9b9558ea73845e7aab7a877ff9db5e09ab42f3d5639cc144b3aab7a8133f4b8e8e5eae11ff6507e05e62e098730e0c64b0e5cee12ac73f0b4b4d7a870a43af55e13928f95aaf22a539261dc261639f284e032e1784d61690b48ea510d5e9f4e38739dc8873da56fa994f7ac6b7a9c7a8d061444dc2eb0e7b2d6897171f9da8a971bb931ab1d4e1db6c53be6528f9aac511395691b30ed2c3b0b83f4b6969bdd9437ff57)
(br 94
(pk 9 34 0x722559c835644e8fbd4f4ce65abb32d6f0def3a449baecab6f2f1e77dd1b3d448a119d88fe5bb8e179ec836141fa493b9896c16faf5a4ce95072ac510ffac66c996672382f58715673d25ee1f922e105b94cea2b85aecaecd7a1b1ca5532735db4b4c236f3dd59a465ee521d82bb33986c85fdd397ea3d1ae3c59b79784e4be30bcf75a0c6749ca2572ab41f83fcaf732dea83bb86b8f48807b6a970beee4b59f94b4c7acd71e390d7d0fb9f896726767b71827bb8c5fbad30af8f7a891403dd8286f845dfeeffe0fdc2cf65a8245bd6571eed170ac5ecaf771e0c513bd6b385ea0ea9756698d72cfa3b34939c2723915d8e5eb4503ee6650d2b0acfacd65bd384561fa3f66385825a87c2645541b8591e0a87e75ef856b369973cc56ba1886caf73997835210d89794dedf099181a4e7a0dc42c3448de82fbd19b35820a86aac9cbda28e70f671654e44abb31cc385e75c3bff1452c2d4a8bdad399c8d63bca9264b8fa730f89827c612ce4a2e3dc28f32918de4bab073ed31c2df50a2917fedf653981dc88f5e701ec85e876525acfcb30d25b8f2b358dd3d74bdc139521ce4288dadd977be1bba60d3dc9b1)
(pk 8 27 0x10f64e4b48cbb52a1db05ce67eceb2921559d5f2819ead94bd8b910750534e544e92699da86acca1c8f5b9c748c2303d9ba178e98e08d8f2c4b6ccab3787e31ca2ed03183fd60a8ce5cb6a4e0a1b4ab8d663a89162e6c9ac956271d1da5a13b5b4cb3d22c71cc34911d582cd296905718cc8cb4d2ace39c9e28eb49ab79bb4ab5772c6382a231638ce1c03a54ce29b227733913970e59cb9563b24c63e2b86cf9a60dc7d2c2444897b8d96943ffacc35cc73672ac3fa8ab8f958d30d9427fe1f4c80e36f73ac6b049abb8d66e62446389187b50687cb498fb5284342865e3dccc658aa5d9a524b50e6b3b694f8b1c56b233e1d7))))))
(br 111
(br 122
(pk 6 16 0x1be1fb2b63e0cd7f52b77cbdb0694d7454d4cb27fec62b8b7c35d78faec31d7273ed223315ea71b)
(br 100
(pk 7 25 0x7f5f9999c461307cfaa36210c33e60a0f8dd358e4e662353ed6b7c2679adbb497566d88a8a7334c7c2568fc7f0fceb48237f09de867ee3f9f4ad6b563e51d7c2b379ae2675e890eb8fcc89fd942645474665b1718f708fe07f29883187e9f53afc1df98992ca46667558d)
(br 178
(pk 6 15 0x9d6d2896b4d795709f7944af31da334fdc4b9daf3153534d8c8e1351a32eb8ad467d709299823650dc7cce9baec3522118d4359739ae24548fb7c38731aa7)
(br 160
(pk 8 22 0x71a8d6ae3e2dd7c4b1affe9462ab1372c171d39c96f097fee2d4bcd70674eaf05ec7ec294b57bdc2e633e69e92ece747c635f72d3f0e0b95f6b1d9cb9f6939e510cc55ae16d3b06070bf0413d273aeeeb12a92da85e1c176972d5a960bcf9984e65ba4ac5dc3b2a7ddafb6b81cce730d93ee5b2b3f4dcce5f9d5d61b19a5b48192f79d180bceb103e2e39d78a933aebe69a5b56871ae7e5412f5cecc64cef7359ae950ca1cd7ab1bdb60d9c4f3137090e942d45ce9c28a839e9dad4e39ca7252723)
(pk 8 30 0x9f11fdf37dce35798d79435cc5c6ad1f11b11bfec1f9639559ccfcaf5c2b32918b1cc48599d9669c183fe129c1cfa747dcda61858265a8a28a635557cfe5aa8ae14beb99c39cd5a643311bf5eac14e34d57a5637919d01fa3c18c8f64e11a455e184629be260f8e22b75ea826db22ae155b9a5d3715abe4b29df7d65faa998f3eb063550648651706ad076dfae38a3e35f141193b359a8359f4ddb1ce71caffb4c87cb216ffdc54b05c7859a8e2bfed8e879f2184360cd7ade6e28fcb74ccc125bcc729f3062e39c7ed77b8967155ab1192718a444694cb5476a2832bbbaca735dbc72df4bab1c0ef5dd6d75ae12b44c5390dcfe3b9e962eaf4a557319c8cdf1b2ffb4dff30ece9c29108c9df633a3)))))
(pk 9 29 0x1ac9131e0a273f8ddeb294ae28ad46b8b4e1b2891eb339806be19b84ed57dad462b49254d12fd8d76b758fc875580f914e0279314db23d2afbaf12cf9f614784ab6f7599d252abd4d0effa43768dfae57999ea7dabe74a0d378c199bf5659f68bd7a9528a6986e437f0c5350ebd691c9ce2f64c6a559d8e22b219da65f5a48ab31399eea1fb5a7ce7e11354487273d6cd5efea3c1dbed4ec9af4cb5990e9adf6b9221ad06956c6b31e6339475ad9c6ed5f9ffc8265deaf5c1de338853ada4b84568f21f2b7d5a769445c47e0a94e90bf9e8b6945b032a71e8ac87b75d64b338a7bd0d21b292a8d5a9a43e68256cd37cdd667096f5eb1cfcd0fae75e532a19974e1343f2f29c6168faf4eb4b33dfaa6eb3656275b6c4d9218f595997845b3a43d519694644aa7ddb3514ab2690a8a171cd0dda4794eab66a8c741556997cd83253d00ae9d0e925936f2a54cbe61ed5a689a1939cce4a628d7fe89cfe6b36ce61a53bb462cf8f5439cd2ae14ddf6f3847d1841e93b96950570a9145eca73b99afa625ddcf219668f2e7be9f25a123)))))
(br 133
(br 179
(br 165
(pk 5 14 0x92d57e9e140c46e29ff00e093218da64f60c8af759368bdc3)
(br 161
(pk 8 27 0xd799162b7aa89ec3ddef17c9e0f56396d4262351147ccfe816d5b962bba86d5258e01cf60114b69dd7266b0dbd60355abe5aaa8b40fbcdbefedeb6a510131906d43d6a1b99ee96d73d9481437016daaf3563946be5a95f0129b144a0fb72dafdd238a5fcab322c73862d579d99ec1b3b0a326043dd79c5afb815f62818669e17118462fb22dab7c127b0169f7588de4f375b53e67ffdc171e9b9d44c99f0409308ebecf67f7b829adc880f132f69)
(br 117
(pk 5 18 0x72d2a9bb4dc509b842bfa2722299dda93db86d23ab235)
(br 152
(pk 7 19 0x7aa85c9e1a97dde01a1bdc9cf38bdf6cd714722f2ea062fb86f72658b96ef58c03e5c509f840fe681e4614e7e9e138d5c8854f894aa5f64cc40498ba878eca5e4aa9e5faf4859dd537715931d9c880a2285c0f2309fbc2d6d)
(br 158
(pk 6 20 0xd65e9564ebd7b9bc2dfba0f3ee8635fb3f183720e26b3dd6769c01271c9349e6b3fafc280e1b7193ce16af466cfc249841ba4e2fd989b5e2d579)
(pk 9 27 0x590780bcf1d37805e7bc142d5c9488c5f27983a42ea60da6052a9f093b0ef2d60a6e670958875676d172d33bd206702197587f98e6b6aa46d19ec8cd822f82dfd52a99ececde1694957a52a6705e1876734a9a49d9365ab9339b41c2afcd32bf5783ecb4bec04064f09d8a3781ed3abc20714faa3a0f77b859fbf9d62bced53ad5eb14bdd3b7c9bde1c4b77bde75600f58eabc15e61d6c52887c2e03fde2431558135f7c74be01cec1dd522a024ccf7507b699c88ff87bae3fcf3ce0ab15fc7f38e099d7ad33ce0a1358cab07239150b88d5e23e9efc0a1779b7dde18c3fd5aeebf11d982fac7660609c5d4bee5afcce7faa79c142d2cd4967722cd894414e679d3d95786072cebc18cb33f99fee80fa43c5797cabef3bf7c26b188dc3431643dd1ff5c9911639e7e7f589b556351a7c5123134477e11bcc2674bb98226e3c2d5f8b8c463832f829e76f3507f58d757086a5f59b4c9ad0dea8ccde7f48de47f6a9bfac35ef148506de70921ab1ce456280af7effb803963ae4fedf5f9485a6f222b3f3509e2f88c06bf010633506ca45eb2fdbd370be58e17f7db4b9bd3fba466e2acc148f542fbce7239a39))))))
(br 165
(pk 1 0 0x47)
(br 158
(pk 8 31 0x39d50e7bbced464f698a7b51ff58aaf0ec3c06510a010f785ca42bdc732fb79c6456c884f2b3fbffb971e5c8c7bc4c9cb3168d7277feebd2027c793a8c44509fddc7ac2fff29310b5c566b3adde44d39e5b33147dc521a1dcb07bcd7ad34ab84e6ffdde67690f7427b0b0bbcb8f292b6dd1c155ac729559bfa730709bcb8acfcec991d09e5f3cf380709da6b30a3fb387e1de9aa17ef48655f30b9e771e1365021eed6c547265acde5c5317f59f9d85aaf4c8909f26d1)
(br 186
(pk 8 34 0xdc83d5aef609fd1f1c86c256e074c84e2d34dbd66e1b26bd3ce6d23a543aa6ec5524576a62af831acdcb0da91d9fbff3b53bdffca9961c54fcfc2e0f33f0097d1144626d5bc4f024c74a7044450c61c898cf1ed63ab68ad6bf72c9e7c987baec7168c428e5720982ac2c2d5c9eea0c6524f6ffc8ec9db82e3afe7fe1d6bd23684f2b7f4a73f1d014f8e57279d93238e46ccce51bcf3ace885f01b26073782dbd7f5552a993694e68beffd1f556f9cc616bb8e27ba8090b3f996f74faf72b96cb4751c82b35a679d3207494dd644eb919a72fea935)
(br 102
(pk 8 29 0xb1bbc2d053598ae4722b689e60f03b4456e3cda2fcdda62306a2307cdd2a6d086f949ec1f7193f9ac9afb17dbc36cdc9b8e25f37bbc27351af4cd2ffee4cb2a7f34c6a0e1da3d5076da537a1554a3e4b4941e07358e462bb4fbb507c7fc9eddf821311b685f27b28083d9357959fcf3ae42bd330785a44f9255275ff4fbeea24d9ecbab2d62ad3c147ddee3dc2cfdffb260a922303ae4fffd68dec3b2957bbd76e11a8285f0179bbc6f0f0bb6a54e6592e7a7b2632d54707ba7220ac991cd6aa7fda6075ca486a4f3204757c9a577b55deb929797f53295cd15447a5a75c94b26471aef52a992abbf2b34f3a4b45e7dc7fb7)
(pk 9 31 0x15acfb0515b3f35d587b9027dec2623222b8cb9692ad5795b8f6bbd2f5b4b0b43057249eda2ad79c0b2ab20be76304d3a7b6d1cc8a828ff8d53e395e9acec3bfb06d5e767eb902e4c6d0183ddf5f370e2031983de42eef21decaf2d4318b39bb078f23adf281dfdd5653ced11a8b405871b728ff9f75eac758a13799e75ea4bc90c1e230bbbd6e555b9aab54809f052a390502128159dc9eea124332b584f9366af66eb7336491da3a4369930ec1e9503c4f2f8ec0b6993cf6279ac8c2f959697af75128380fc79d79b377782fb35e613fb35a93ed94a46a2d0ed1ccd92d15bf0c1dfa50e2b6bd5273dd5616924364c2d5b9e723bcb285da2fe7db291f658e532bfeb0b5edb58251098180695774903b4acb84b3a22b5985ffe8da362691965e71a85c1eef6f1ffb294977d7f6ac758a9556afc240e6f5eb48d287aa7d95b85966ed11a88dbeeff7))))))
(br 165
(pk 0 0 0x0)
(br 95
(pk 0 0 0x0)
(br 132
(br 153
(pk 8 30 0xd63513522f3c2d1d84d245163986f7ea6ffc141393523720cd3c318968a866e626f970ca7097db7dda315b188c67dc572d3757d7aeb593591e4a9539d562f33996d226b9b786f7323aeeafbb4b575b4afc5ead3fbc8795a0ab3adebb94c8eb6ad51bc8c59757afc1235e669eb2024adf07fb85fae32cdf73134d5e5da024f09052383c0c69974f9910979eeb1755f9cdbc79e9efe39f0c4ba7d789e6a0fb7)
(br 117
(pk 7 19 0x4f977b303dd6f33b834e75da7cecdb198ab77df4dc946376ad15b392a5464d9d77594c8eca4c2faa1a339d53e9a4f9c43bb7c56a626bf82b1a33aeabb7fee29343fea673a78067fe1eaf506d8ec127ab59ec9a9747cd603c6bfaecc15c9220ad3948eceee63998829ac91585b155ca65828fa7cdb4b9340fbb35f25347dc79b66b0db264b291d8d50e994f988f49e9bc9)
(pk 9 24 0xb7e4ed56bcab88f547bf6df19a6effcb564c9724d607fb87ad7eb2a8495d3c35a7bddae9a0213b9ac8e4b56818ae09f24f269ceee3992534db1c53ec1b5d54062455dbc4739abc771e9ace8914976829ccd44de653ef24d398760605a0c56f3cde3426a7978df4d1a96affc4daac193c49353aa67992ece79c6fabc86e6ae37a51be64031a2f3b4e8e7d66faa92e763aabd4c3baaa1c2572bb15a494eda8dfee3cdbed78fa3d8e878914b46f6b278f6c839f9818753de409fb07a7e646a578c4d54c5307bf92427dc4dad35c0bda3d6716c9e3d4383c6b7719d5c9b979f659a99443f1d2b8a451d701b9ea7807244f71e03fba6d83636d895c1923dcb79b5dd60339dbe6a3394ccc730f04d4f991d39ad8a65dd3df64b49f71349eaf7b8500d770793c48d65f543b6fa7d37398d086439a9cc3096c3ad5bed347a7df98e24a0f7b8f3df5706b830614d3a79934b155aae8841e351d2deb87a0f122f6f6d)))
(br 161
(br 184
(pk 0 0 0x0)
(br 181
(pk 0 0 0x0)
(br 160
(pk 0 0 0x0)
(br 118
(pk 0 0 0x0)
(br 111
(pk 0 0 0x0)
(br 138
(br 125
(pk 7 30 0x9a256faf7f6709ff5c56546ad0fdc2e28b826eed2315daa3e5ef5bcf135f6eb35b8577695b06af5c3213843e26a53efcc3c7dd9b383b0db333bb4d6bb60d7a460da25344b0f5db06e16baf4ce5e26b6c926fb59d509be6d756869fd46361b9ed7fb75db8464b6918ebb33bb53e1b557583d24d4bdbb42e137d9d)
(br 167
(pk 8 24 0x2d93c48248d2e5226827ecfe456a8d324d402fbed38afb0f2ea79c32f4b1e70c7d0248e79c05f5ffa1a884de62e38cc9f3c4fbb89e5e2ee2f4f2691f4f9ad68fe4d17f789081b31c794a7bbce868f2abc314405d6f3686e08466ac706a1f54f3e7805295684f3891d7787d63c353e3aa0cd6c193dda3553813549eed35a916d1c31e9effc62aa797b55015996c775fb5dc9a2f32cfa26e4e35d86de6eb0d7d8dcf2b4fb48f3c6cb04d0c0fcbbf3f20f6977ab4fe9fb30fbc37de4c8f99c9e6a1f7c2ea9db7)
(pk 8 25 0x673cc2bedd0c46b6ab60c055aeb3b534fb71a79b45a2798f35bf89b24719c69101b31fced933cd49ac35771d11cbcad6d1c666ed50cf8cfd60d3fadf846c92b71d3f84c13722dd780ab4e30f255093d960d85a2478c76bb93c027434da6a36c3859abf9346d06e37544cb3f4891d931236e122b72da7adce4b7a35088ddfe4f38304a6bb40374daa246830729a526d7097863c665acc06e9a238f6dcf1c2dcfc54b7123c6ce13e6437f67191c176d353f84c9dc33fb121457291e33ec3dde230ed25c76e5b8fbffcecc7a3847e3350ed272627b6b3085f5a79166723b71e47b729c04c187bbc4651ab53c1cf5e2a79b151cac8cd6636cbea84fc7d7181baada56a3806e4b9b23082444d55937d99da53ebfe92289dc75626dbdbb)))
(pk 0 0 0x0)))))))
(pk 0 0 0x0))))))))
(br 84
(br 118
(br 132
(pk 0 0 0x0)
(br 135
(pk 0 0 0x0)
(br 155
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 115
(pk 5 25 0xdfede939cfafb1794ea325653b7e471199fdde76e6da2ed37b3426533fc9657)
(br 137
(br 111
(pk 9 23 0x1912bfc30d74e2f3edfc4a2e6706c422532f6d994de4174f0ff5fef5e5b27bacff3dcd457fb93cbde78af1af684c861e618d75a7f6f81e1f14f426f868fcdf1af79bea41a7bae7a51862717478fba964cbb56b14f484dae3ffdc17e99fd170f752ed2a46bca27172785f2ead768e796c8e4a35e50bdb4ffaf1465ed3c257d08133397b8a2731e8f91ca52e4b1b04f2e3394ffa131af2b5d5ef718c7b1ad1f1f95f7e7f4ce5f7fc3147cff2f11f297e9613b335cd6ca345b759f48ec1bede783f175684ca6a1ef3306997dc2e130b57f520b9e54d68344572f0da4f216b1e1ac6d4267399195d9c8b843495668e35f872e7fe359dff46b0d69bf0d4954263c8ead19acca1d3930691dfe3ff4cfe92d4dc537e6d0d3eacc9c6f87ca35f998375cd66fd0bbc62df52233e4270bab4b6ca6d7221e5fd46afbb5214bbedae8c99129cd6952e7d2cfa9b9cd1dd63414ce1d88f3e4e39e7e4faea5ed4cef0bf14bff279ad0ee5c4b3a8393525aa44937f0ee5ca529c533ff41de1f08a479cef4caf65f7182e6520a67709796677b985dc7a3efe92d9522e7)
(br 120
(pk 6 16 0xc74cd435cae2b04057acbcc98d46fdcb37f9f48e693faedd30fcce1b3691c915692d6c35bf268f7ef4adf)
(br 102
(pk 8 25 0xa73b43f4b6b13804686b6476098a0ebc975ad957cc3135fdae2da9d42a31ae9290612f01086b2fda258fc29fb6cc974a3b6bf5c71c1182a30c9daafbd47129a12e792ef95e09e0a5cc3068fdbe531db9c970985f5ea30fce72bf7c13618e733acc861852efe4a286ede14dad464a1aaf9c3af017f558e6196c76d73f9985ee6d8e1fac52444e7912f199ce17c7cec9ed652453e90e798f3f00ffe17abcc68314f2e17a3e33ac718b3b283f26bf92fb8ce4125c3f1aa19a7926307fb2422acf940149435cf02b9f8dfae7f4f222b5ec9bdc264f2f49115ca6d70dc26619cc32799832d22c2cd65e731d5c78c74c6a3fa999708e2ff46b25ae108a5ce6539a3866941da2a17b2635796b09ab1dc2c135b089fa4e94b17)
(br 93
(pk 7 27 0x5e5e394f9f7522bfd248a6de105fb9e22aa24fb982e4fd7bffdc3f2392c4b0c3fba5e26098d28a9ff5f642e7a9cc34d3dd4cfe358d79e05fdfb44f3556a84021a4649a926f5291d84c66ad22a30ebe7ff20b9e1f70abdea464821ffba8a5aa85cedf25)
(pk 9 31 0x16cff0c29ff764cde4d47a63509fcda09809fcbc6dcaa0c8e77a5a8cf7f24a5abcf128965a83bd46fcfca44bdf01d1c6bcae32259382e78097b0c5295d6ef0bc7edf4c6108c423bfac5e7d385eef28d91c980fee7b9ce1fb293d45f21fd8602977bad9be084b6b17863587e6a329989709999a6fe676f32bb59f5980e863579484a3a0c79fdcf70273d22e692951bc93dfd4f87e7f9f4e64726b2abea0cf2b6f3c946b646b80567bcdb2189abe1fbed4647793fa846aa2709fe4f61f9ce4bf964d96b462e12f02e1fb140f8c21fbb9fee3140ba3f4bcf01278c2c109866e616f2396ceb9750698cb50827386cdef2a12d99bf808404ce8c94275e03b26ca6f25a84616e19442722ae3c6169725239bcb75e0bb2213b0c4374c60bd067d1a7275a83364d2ee2a831758af27b813986f33bb1cabd64f75b6b56abe9108f3fcdbeef53fa8496731a91c95e469c26b2eca4e70d597def8c6ccce1985e7cdfd2fe93d4c62e139cfe5376a489cd945e2dfb808c52536de426a1ed)))))
(pk 7 37 0x1205a5de4767eb8afcd5273536e191ed115a5c2b6bed9364e03787dbb27a998f5ed978edabd2eb21a6d4c9ce9f69945a227dc76c4f9f74ccafdc023468e9b0b67eb25386adf795c8bebcfa3a2417f6e6c4e7f61ab409ed879a2de52caed0b96ca6133fc9657)))))))
(br 112
(br 135
(pk 0 0 0x0)
(br 123
(br 153
(pk 0 0 0x0)
(br 155
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 83
(pk 0 0 0x0)
(br 113
(pk 0 0 0x0)
(br 105
(pk 0 0 0x0)
(br 137
(br 122
(pk 7 30 0x1393b73d2ae1369cebd24c51464c78e77e5ef5358d53ed32ec6ba24ce75e926b274f9fef53b5bf1a91f48147e525f8d652fc61e6a59e4d63528bd41557ca40642017915dc821f94ae290b2868e7e64fda735d9a4627c8d6a79e8f16aaea3)
(br 178
(pk 8 30 0x3e53875c41bd2648a4269ec765ae2bcda417f5490412f335916d2243e936c734e9938aeb3c239104ac2398ccd03fee2b098082a47a88c5a47247a38438dab048e669260fab8a2bb4f48ebcdc2e1b91e3915d91465336711909127d34b1ee235793f21d5eefa2846d2648b6391d2ecae6338ceae23296b1437505f63695c8e93f1c92c2ef353398cfae2b9f33456198632970a7c96f50a699fe4b29161c72398e5c292528751a5a29e28accab20a2b299fbb0ea629f159cc5b5735)
(br 194
(pk 8 26 0xe6b9ee182a4a5ca7ad47ae0f86aec27f329905da80ce6a89e5b66b9188773b74ef478265b57cdb5fbcab831fc323cc32deb97ea757cbb9865bf2a335db6975ba41027ea2bb11fb80aa895ce85dc2fd62c72dab194f8dd33948a27179affa04ffc813fee7813faf8d6488dd69d8e1bae185d1ed2ad26534fa0fb9e42e5c46b247dc27e1a57853cd5c7f43e4f645386f35c51ed3eb74ce522f26fc2c274fd85bd4489ba1de914fcf3fab61a19167de3e3107dc34799a130b9193e57b86510d47ad4277f45e619c2355f7b330cc8f1d7784e352c47bdd2ef20273263cd4d)
(pk 9 31 0x7a933547b1582b6ac9865d9d735654ecd39115a48e46aed71514eafa3335af318055ee1a7c5c296d63c48b158f866bf47258339f0cd8add2ee1f158e49c7b94ef3ccc8eafa64a2af572be5c05c27ecd4ab866693f4101feb7314868ac6a9747c2ee1a3caf28d1eb2d3bc8945f653ad45385e953323089f9108c67da594412f708956b4fa213361ddec9ff40fafc3f4ac630117864387eec47c579f620c92d1eda932ec47e19c8a5e1ab74a496464624e9547c6cd2ca4892cd670979dee459312da6eef666013542c199792d9aa287ed3e4b24385aeb47c8c96c1f65391331793eca2f1aa161a9cb4a8a2bb9f9846db076a37645333a09de62b299cc6cb602af973d710cfdcd6bf4d05fc331e471395e2e1acb426b75e41a172308dad7e14ed68fad46b4fbccb63f08db6249d78cce82efa35949cdb4c54176b59f53dcd4d71987c7f4cd6e9b61305c3e6b0cc7e1983eb501f03e4633fde2587e2b016935b34e6bf4d67))))
(pk 0 0 0x0))))))))
(br 137
(br 111
(pk 9 27 0x55264d55abbbcf3c8bf13ab6e354b50d97e8f2a8b8d69f20bad5a53aeebf6f0d6c8a427f8a767e8714f77a379552aa597fa714fe7986358b96a653235a67e8fbaf864679970d3a091d0eb932d61a513fc18c71143751b85bcf579f41f652591d43ae171313e6af3d0b17153bddc32e354a138b3f3dd7e1aad6b3ca8c2135d3d8f723513cf9e79351bebcd7133ccb823bf2896aa15685d54de8f6719c7e5f8d682b74bb9383f1a0fc4d4256acccea72b7c82f2fe611aa85de7a63578d7c30983182105d54db1f8269f5382f2ef7f2229c79ad51ea129a42b22831a8c13df9a849cff7094c3f2ee6b063479d7ee099fec1bad6e96bae485a4c7135ee20f96a1f9058353df9eff7516bc316a308210dcfbfad04d772087e4b2d542b2294de62ee4123a37dd46f18468db5f07f2e4b92f64520b285c30abe1a137bf935deeb6031a3c76adf3c63c910d13bcc8e0857e1fb06f3d5a5a98623e8d2f5e660b8826daaa2bcf57c6a118fc1fd79d)
(br 108
(pk 8 21 0x26479867369e7c4e4d28acc515df5efcb743f23ea8c3eb34e14d3bac19268ccb6de5514507866b8ccdf5a28bad46909ac484ccc359a7efde48275d536c2f3fd95e45ea16905343f0c3d76f0cee3ee59cd19a1979322b7430d7ec8b5883ee48784ff098d63f17ec31e77ede7fb283184cbb8fc023082111eb516ac1bce8c61f9ee19999a30dbce8b95a4f66b28859aeb0d7b84dc2cb6f5359e72a39f6a6696e7c5995f0837a9cace69f76a1fb36f67feeb1d9a7daff4198ac6d1f5ecdb7f50b87)
(br 102
(pk 7 15 0x35c4e8c7de1f91f6d9359cafd73bc4dbd5f0b5179703faa8e021ab3194e7a8199094e0439a3bd4a75152e27511a7132bf5cafb35b386350ec4d2e98f346d0fa26971911727239a930d26d47db24d0fcb533)
(br 90
(pk 9 31 0x6c94f90b84cb30bf0fbaeef9a58abf4f83e2f9aeb2990b69a3e48b3f526733748ee7e6d087e3b5698b807bca728bcab50ea1f528c1f2fc6e7e68217526a1010fcacff02e537e53ab41097ff37fa7f5eab63bd44886fc05210fde44c9cbf0637eb36975260845d2caf5187eef5a8c33796dead2668085c10bd546adb22922af9901f17e02f357c381feb21d9a564ef533b8542291f96d2ab24b29b2dddb4f202b25b29d64556abdded6af8669862ebbbeebcd5e1379272d87f2e1771f9bceb0c69081cc33cc0abc5d1e09ebc68261b544de1692d64d61b645e18fbef0c25aabe6b16a478986bc94dc34d2fd5f01f4f65fb2210dc0977b14a2efcd2fd1e385f75d2b155f2886e420bb491ec334c823883247afd216bacd71150dfb52f0bc2f4623d7e3f0bfca5c2f773d2ed201f22532dd78a257ca5b5f750c2013786109abe4129b14c8a5c3789a5c055e8f1bc5f860fcde515f8b9ec34d110a3c3f07c4375c57e0661c2e5f986e1f597ff7505c6105e5c21bd7eddf7)
(pk 7 23 0x131f58137e6bb50beba8a1f9e64237d9966dd3ad04a20a253aa93eba421f9ad661519bd7421d8d02a6f130d62ea1478ebcd28bfa909716f1c55f23c26668bdd96ea68046fb8add69305ed64d47944714f81f412166bd987ebbf7135eedb)))))
(br 132
(br 102
(pk 8 20 0x1c3688edb8e0d71de75e7f024de89a2266b1a6baad8ff572f62f4538e36e2835716cc37640a7f804d37fab9b42e69b2ed9ac9676e48ee35e8a3cbd86c67d985fa23b9ac6a1776caf1ab48212595ea86ad1598adc537acc93693b3f23bfc347534ec92c1496a49acda3bb2bb636a8b44252a6634ec99fb3cce34ec99d41bcf3cee4178e67e67170084998ff7f165feffc1555c51999d1e0b9feb2f3d5effc346ab3071a765b4b31a9fc8f240736b58a755ed8fe9757c261a89d102416bc2e7773)
(br 116
(pk 3 3 0x3440729adc733)
(br 94
(pk 6 18 0x1a95a351219fb7ee76cb7373586b69fb87e7d0d5fb78e3814b82a93f23cde6b3ff994e6aca6512b74de1fa4fdee51714ce9b8aea873aaca93f23da2973796d6ea9875c02266b9797fa7)
(pk 9 30 0xaf338eb9776d5f25aca5f8169991f719c5f1086baf7d3cad8d6eddc4d376fec670f8de34aff3c5c59f5ee69b92d72d7e9538e3b25b05a435965276f4ceb2b0cf65b13225b07caf618cf412e7a212d5f6af8909802477f96a09f8686158aaf288e624121401e3df8ff4b26fdc6f3b826eeed8b847d93f81c14b9e5b05dbc56e3d7e4b1c5777b8ef660074497689ceff79e9bcd9addb37bec21ba6cc89befc61ad8ff57173e52470b17a4acc71f2ff76c7739d94f2da33f46b456fdafedd1bc4da719e6293f0392c5e2718e9829dff64341092cce2bb5cdcb3a426175fbb754557f96d7e3febcd6ed8eeca57ae0aaff5394b6396d36e395dcc10b458270caed149f82a93a56e904264785d2e6a28330d6466c1139ce47b8a734df900847ba290436046eb05c534dcd27e26bc57e8ddc8c7a7186fe6f0d367f2d15b2ee266b3cf26cc5feaf18a6c0b8a010a3fcd436731dc1fddcdaed8b81717b2c97bba318cb893208042e342f130d9acac0b8ff271ba7f5dcbcae7386d24e6356880bb77e03bb6ca6f36add0949f8e6e700dfd5f3))))
(pk 8 43 0x348cefe8d5935b9aeef51ad650f76510daa373691cae53ebb04d9339a7fd069d4366a97132dd4ac5daabed36cd209b64d4630b4486be62b7583e398d814bc0fff4137e9793f2e51e59d1379fc02a15dc9c798acaa5e1b2d52e26dd07faa6f23d2e195936bd5a2353a3784e5666285c302517593da832d5e7986aa0fabcfe6f4de5ed821e85323b595efb61b36cad94193b7f676c68e219699f6caa14db67ab5a6f53b7324f665af69c46fe9bd2e24ed865a44e6d23d64bdde4387ca2d10996ca603ee76ced85ce647a5ca2334d8aced81bdc0b35a6bf3b7ea6f30da20f84cb7ae0d5507c26532d80b2a94a92c773fdc7599ce57)))))
(br 160
(br 135
(pk 0 0 0x0)
(br 132
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 137
(br 158
(pk 8 25 0x2e2d63b33d521b26f321f2866109ae8f1ade6b43f05404d3b2fb66955da443ae67a32663e56cb92e43af02363ae8f9fc330075c8c85a3fc611a08c1d303aed2a633e45a41fb3921afa83154613a39922ff0ed1bec399db284d2a4782a193c8abc3e3d78db7ee2b89d1f011da5c0e9608c2e9bb5abe1307c195dc968fbec87eb6f30473cce1cf1b19c668935edf633b26c1d779a1ed9a65d2184a4264b13b4f8a60bfc2ba7b09cfbbee13231dda5c5c976f16b65e41b33aed7b2324b51f2162474d0fc65566826ae4b64fff01bc18e7ddbca6485ac9db10bb48858fa6c7847302a7172d31142d66b4c7448ca8e4476ff9aee64ac24d9df6bd8760ee1377bc2303695eb3fd82e1ef0f)
(br 168
(pk 7 20 0xa541ad52ba6e32131cfeea6ebaa9caaec8e375c539b5dac6b69b13bdae9bd90ed51f4ca642d0c375823615d772a0f39bb569b5d9f91d64ec29334b46b4acf964b3de56caaec959f07b87946b39bbcb2922e9b3439f2a1f9d25453a647738ac5fa569bbcae7391c1e1b35)
(br 213
(pk 8 23 0xec4aef5247c6c7495d315c8c17ed655c37715e6431ba35f52ec3cf5530ae6a7507595925ff0de7e69a4b98acf56713ea55e53e906dd6cfc73d1f3582b2d06e48a5cc52ce49738a43c5df4b2d439cf4c673a0ba1cc4d6d31ba7f828ea949f60a6e739cc7e4e0d8dd1af487e1b53fc6acd3755dc7523273a4a6f930d24f542613dd552f538d2a5d5f148cd9339d3769aa99c75a73453bf34f6d9115ca7794b48ec2e0ecc5deaf3e1d299509816b399a173d87794576b097be486c3b359de4fc78ae1aa50f3b42e7da575887dea65f873c5c26e74b)
(br 203
(pk 9 25 0xd6305ace2a472d34d2ca42b352ed891c0e954f84b23eb975244d3437159f8377607bb84bcb4914391cdb0d949df769539e779752181ec40e31bb09ce80f2a3569731bee26b8a53e87ef35e8c5d48c0fd364eb4b82f5ebba7cb57da9886d342c0b8eaec57a60f81f9a4ff781fe40fd5f30fd2d64a52abb03bed3eb88d55e4f6aacd0bb04d7a315fc94cdb2161fdf85dc3aab5cca56b2cffbd5a43bf87e5dc8f0febcafcd2ec262bd311f7e11bec3f432aa98af462c8b9687ed3299d34f926e4c8505e494e0735976c4bbcf93e365de990eff0ff5d4aebb52686e0fd4eb6495f89b5eb03ca925a6c10d922a30fdae57ee66198a49dc55ec150e7c911a640eb24634aa3e1145987cc8aed5465db11239452605eff88d7f3e5efcb5cbb4dd94d49518dda7f4c5d53e274b4a0da89f270fa6582cf69b81c9134e542d5926e741691a4b8a4b49539e29e7e33f9ba915a75549232bd8dd1d608d5a6957314dfee7)
(pk 9 29 0xbb8c467f76bc905e66f0ea98a9357e4aecb6b89ae1e570b5775fe9996a54963aae2355dc3f57cb62a4ddacd5f95c1e12e8315b8a571338be42d672163ae54cee71e75cd73a6b3faed3e35216f31fee73385be228afefe3568461e4b3f9c777a0ca0c7e24fc32a66b95efd1c69bb5d7259af2a4b50e42d8874efd2af3fbede4ef47b4e0f56904db6c729bdd82f321794f311e59148e5aa1eeecb597bd2e778fc5dd6aaead10e82fe4a92dce71d78efab64ef71e68ae87bf2fd4c1f94fb4cb4e7719d3ccb22abf90d3c6973cecdb2ca64c8dc45388a2e7f03996eef2495213386ae695b122239508c7e1ff2b7fee2d443fba9d7ccc256ec0ee2a7d1c95d305453ee9baf603b4d2260938193a4a89f5ce72ffb2d35b3956c875826a7aaec9134ec9af24d335050fc999525582cb4ff0fc6a859cf0e358ffe6b39431273bd9d9f8f756b0ec919c3cd3499509d4c0e0bbf8ae6a73a5a5)))))
(pk 8 30 0x2e66c1f19a8330cfeaff308cebb3de4df919c3a0c9d6665d4c883e344e4785ea8240ec1d256876a8bd2e61bc8cf5d0c5e0c904c8b26277da8dea974d8e834cfdc1b7e3cbec2f55eef501a655acd3fa5d2843ef087e646de69bac3677e09757159313a7de5366f8708d49541b077640c8d72c137bdf29821b0ce340294dbaa7f0344dc835bd5a2a8185caa24bc35873bfec6935d72fd4834cf95ea1e799a48cafb65b29b8cae7392cff)))))
(br 166
(br 94
(pk 8 31 0x24274d8d38e15769726d944e13e332b7de7da3ff34018176d6805c7544de571ce9eb4cce38e7ad262ccf642eb1c82a5dc68701fabddde4d9212423494ce255a4be69fc1e5211e51ded939ea5abe1f9aca70981dbead6688d652ebf3e80b4ddef74dcce871d71d6ce3054948a86c3f5939bdd9a31ed0d3928705457debfec56ec4b6fae253ab7c9545a09b343cf771bf9ef7e3d029d8b19bdb6baecedcd9dbd2b971b8e7ab48e9fc8c87e1a270d9e80a455a55a1a7b941eb28790b4dda406b75a6870ded0131f5ec067ab75aed34dc3475de9b4b0f6a8127aac75db9616b4bd44ea616b8eadd69bbdd6ff7b87ab626fb6ce7786b4a1c7abf8b5106ef6f44136312ec46ebb46292ad71c0415a76f9074595654d61)
(br 100
(pk 9 44 0x240da89ac96b05ae3a05717585c02fe71b056cf40e1689d7e09f86c86b4c995cab4fa252eaf5f91ed8eb369915593fa42df6b89d942e5b60f1dcc3d7092b5da6454a2ff25b9673a1cc5a41ef72b87471d5cd7ca040e92738c4cb67ed2242eb20b87824ae475dc863affc143bb95fabc68cfdc75cbe91c96075930c8f69c10480f997fa6ce7259e75ed825b871a4da77dec626dae0a7bea390e7f31670e8e0a3743d6b47c576d1ce2e238d8e7084cfd2c57e30287b84c5a40f7692ce7021bb24536543161456b8e467f314b9def161c996296d9c4055d9abb5cb8e3a129b699f0f22ae0a3acfc5b6b8b0d67382b8648a1da4055eb4471a45fb84b1dc59ce4881dfeafae5cb0134b8b56c90962f348bb23de2ea9175ef533091e275d9fd36e3f783d1767ae7c76691eed597baa89c92961ad372ce74f988e50ed20f2bbd5940c029b66b5c74fee35f84cb67fbd5ee1a0ff3df50d76b8c049cc1cae58c19ef6a7a850d90b485d6576998a7dc28769230f3e6cbd96e5cfedf09bb55e1f86d82b14fa750ead5f83f4561)
(br 64
(pk 9 39 0x7a769eae21ee54633fab48f139b40ef5a14bbcf5985ce71365d436645e79e9866760a6fae3fbfda6e32307c94db0e384c1513424a2b5c9fee5a7c3dbb39c8f0f5b40eb2af56bd57e273faee17f301e7bd638aa8e8eb1a2884d2e53368708c3d94ffdb03fc49eafc0ef5594a8757aab8e3a9b5b45835a54b94f167f5dce11d4ff093156a6d73ea45a8576673888b3a9b5c9bae3158508d70a6ee1a5fb5553652873f85c26b95dccc34648917a48bbfe4b09716e33fd366b14981b163b0d98a6d5eed5212e2d1c8bcad39155cb484904273e458789dcb590171c46aed1584014d91cd6b089d64e9e75063192578d0576cfead15ea8e6715dd7eeb0ba1ec62cbfcedd15854c0a2f6e662f5369db071a168253662232daaae544d6739d78209dd86da276e1c05ede5294b9fee32b92d3e255dcae0846b731cce8aa961565a0d86cc9c29f738d61a2d1ceaa1a51251f9a50f9a24a58790f64699f0b16e394d61ef)
(br 70
(pk 8 33 0xf130bf6c65edcd9b6d725bb46e9896cae0e874089cfe019b72d710542db8e774451f70bafd8983be5161ec60c6e21f9fc76aa1705fcca4e7258fa5c77e7c755c150149590afae9f490ba5d94b6ed43b4bd59a7ff73deee2c5b0d3a38b5525998572f55fb96b202ae2862fcdc76884a6f8cf345f581ea13e9fe273fb45ee6db5dc6374c5c725b35da57033d542f54dd37db1d4edc926feebb3d434d7a5c29f0ae33b674db0a2c87b7ae13a93b7a25b7695cc33f9dbca7fb8e4b1ba62739188c9b6a6b083fcd91814dcfaa7af6957cd66668191f4642eb1b8cb6df3d5161e5178576eb3d)
(br 76
(pk 8 33 0x973554346eb5ce70bc59cd72af05d8ab8f23a65cb39ca55a1683f291617bcfe272eaed5f8ef2ed2c5b4afc1a14fead1392fdc8b06e84e2eabd56582272ea4aed5fd080c552ab3f7a2dea434b9756092afc06f7ed8efed9db3744b8e093c7d2257133af6077a9e6e66fe086cd37fd7ee16b91e0a8cb7faca2ced173d19b168776b96b8acae49171ddb1e87aedab5a638b35aee37981958f777b4b5c2d7aab4ffdb5ecfa6776b8dc725e88995529d5a47590b44ef5edaf67d33801aaf70b5eabf36f6c6806f75ecfa67d13b61e76d498676f29fdda7fb8e4b71919bf63344a54d611161a8f29ce44aae722d448b62af098368e4c4864bc4539c58a396916b522ebd770199f7c97ed0522d2c8b2b5cafc318b70ae491f5090e78b7fb8ee5ac80b44465357)
(pk 9 28 0x1eeca5b6fb8c9676e8a2880dd2dbf16ed047da7ab082e230f4cbdb45b342917ee09f791922d2c36390f28a053d9b037b626d57b646525b719fee3bb4963fcf49c243db650aaf458cd251d8be371dda3d68ac201ef9dabdd7b39174d66e58463645f799cedcdc7276f443cca8b5b194f5db9b1a3db4c8ff3d2715fdb129ea2c06d269b584025ff3392c8595c8a1a5878cc32d9185bf75ca6ce88b2d536ad5c89c47a4ddb587be8a6e89b3d0d92d42cd07cc357aaafcff2d80aaa7a06f71d43b4dde76ac81e971612c5f115a2b0c7c258dd13e36d6b33e847cfe0945c54ced334d3ee78b0bbc5a539dea0f2444e038fa6e3922ce7870ce34accc2e5ac8088dc768ab875611c41f6308bcd4b28ae57103acbd54645916df9f330b96b202ae22d5dcb33ccb169165c55c2e1e8b4ab969245ea870d6f9161e169156690d37a1551d71d362768bb655b188c06b0b100a188d291baae1e73acc5b8e274d897ca0fb1806a8f48bcd035562d652e3af5245367fb8ecd13f78ff4a05bc7652301b456173))))))
(br 178
(br 135
(pk 0 0 0x0)
(br 155
(pk 7 24 0x919b07e9a1ab91f728cfc61ba8fabd4509f789a410bb8ddf8339815c846625dbf66f878335199c4b0c77a680fcc967a627a87a35c6af09a485d7e4aca0a3960bce90cdfef71d3794cb657)
(br 94
(pk 9 35 0x7afb1c7e69b47c22973cef0fb49df64f527e1eefb266f9c627ec0f719187a1ef7809283cc472ed551a37cf6f673ca0d0b55aaa1ea45a6d21ef6b26275d958b27a139a15df81d0e9b99c5e3bc6b4c1ee347dc2394dd2a2f31695dfa8ebdc0451704e1749039228715fbad80bcc7a438273d36a5525c2deca1a1e90f58e1ed716c27ee3796d8826ce69bcd978ce32b2324207c3a51da6f339705ea811cceb1dc6908e4965a8984e1f891f717569c61329c080728fbe68f7330a2020dd937959517361cf76f02d09cc533039bc9693f1cbcd505113ac7550f02758e2d45cdae338d1e2dc42438149fa8af3793343e5c4b37a53ddc6e601552327bde71817d325a314a202ed5929c8c8e1a2dcbaab287e762c3d030281c2e1239f7bdcc307d542d5f82d2f13b7c1a2387079fc1bea52d277b7a2cdf3f9ded8177334cfbd63b8d54741d5fbdc9df676f18b9de6f25bcf160cd65262c9593078bd0eca239718b4c1c9edc799e9f6fa987aef3ce1b3796de537338bc74a6034dbdce67714cb22e33c7b94776bbb763)
(br 100
(pk 8 34 0xb66fa3f94d773b22702ddd7e133fabd248f5ece18d128b9944835657e5cf69becae1e1d527490e3ffeccc1b399dc5914fa7360a74df6726d940eb25e0d19b154b3ec4e1d0969553b25af67d338eeb64d9ed8c87f73291997bc06f54f811d9ca3a05f52a9794b4ac7db09b3d6bbbd3e7fe5e30e3236c723bcf0be9835ee47ef5687eca77cf9de94ef16c5e4271bf9ee173d56ce7654f998ef2f39cff4fab4b75e69bf1eec61c230b99afe391d4bb63846964aaf76f990e5b0f9ee6265ef1de8eb6921ace6933aa9fc96f30f05b873b1ba1a4f8d81c727d399fe01c8d3e8e189987c238efce643948875677a8762330cbcf31e676fee70efdc63c23694e02f0e76e31d51cc793e96f7ca31650fde6827b868cda7a55cef3d8b)
(br 86
(pk 0 0 0x0)
(br 82
(pk 9 35 0x76ced91aab35dabf259fe573fc35c5015dd2e596f312937c4cdf553b2a8ece88fa46ff1e5627571786f21d5f7c4eaf1c4c4b2cf5529e6cdf256959768af544e9692e9625bf1220e1d37e9964cd25dbb18046d9b3b8bb9181837d4ca3388d9abf3982e1f640ef51dc06953d03c172ee9525db6311aa9f4ce3b807e53db2f55b3b7ee00f6cc344981cfa73238ee7f9bcb6971595d2433b3dee334ac9cd1099cb60247768264a91fd34ffb9a7295469a68e69d682f2b6930d4e37a1910aa9ebcf2302b33f73147196fddda7304247379cf5e698794503760ce6630e1995fece3cd0c5c6260ac4cb9e4b5b0422d8ba8379e2ee6617541260706777e3042f3c080153999318bfd8c51c73ad55a7b9ce73329ceae0750617188ab532df5569eb64516f09d511f0bc5ccc10ac9b5318684e8e538cb45c28ae266f56d782dffe1b33a9dc2d62a830b4670a6f65550cdc56511994acc63e30d5e2e08d5e631ce8e33a59d1b427af0b5a4ce2dfba63cd189bc8a87f785dc8dc27f8ac0fa6ca2f6c766a5c471733abc7a4430f461382bdd9a539c2e7715a41e66a584e566f3059c823d5fbec3e1959e7c34cd4b43ba666c38e7817855a90a58b)
(pk 9 34 0x90a3e670d89c77ef2083e1f7bd6d9a61a54f4fe0ffef20aecf77dda077a9bd0ef74d928e95c1bab89710f7682a3da525a1db103d0c174b1dd6e8bda709c361c4a3ba5d555e575b15905a69b2f60113accd9888f4b524cb8a8ff57ad8597fcd81b958e20a6fa58969dce89ba5054dabc74de0ff71ed8c3bc519083e7a4b43d33439ccff3fa6deeed2ba5474972f18e40637905ee2b699452ea61edf9ce13bbc8e0cc08b8574b5aaf82e2609fbcacef3d40abea0fdc5aa18eff75065aab65c25218adeead5c4b666fe13a88512d55a03debb832077ba2a022a9f688fa48aca1bde5ae90950f1f1c96d3e1b39c190d769c521e1f7821039e71798666af96aad0991e4ad251514e73e9cc867f2392d4e10e66c45e173f92d55a5db9a3cf5696bde19d549366832ed18a528869cdbc7ba1d793ebb90d041792d05dfe7312cdd0ccafbcfeed3debcf3d5ce73a43a7c9698ca2132091caa1770c5ed2f769c2651579055c3e0991f572187954a4de952d5e79cead4fbb6fc173d8b)))))))
(br 184
(br 135
(pk 0 0 0x0)
(br 100
(pk 9 31 0x7ab6af0548a5434d6738bd0ed23bb7da2ca0f2b8050f57282b4c2e2a817fafcaa3899d2e3bb8e955ebb93486553fd6c4a6f89b145b3a6555f737e490ed31dd1013f973338ed32971e3baec6be88ee1262b96721df467e6d5be3cf67a1f29f669996667dc97f910b86573fce9a6d11fecadf49293a30aee2ff5cb9d3385e8d7c3fce810944cc77171af96acd8b99b3db18fee39ce2f35a1da4776f83d9684b2461e81a7dde015213580d52f3691eef2566944749b2369b7d2ebf497a8cfa43a2f2701e0efe6face8948f536858758fb6e31ee55cd0bac50b55bdef3eb065ae90c38699da4132f3fc738be855f0ff35e1c87ef0179eaff5a4a7f8c7ffd6af9cecb448c7fd42f39f840dfba7c266d91d24e73ebcd0fda3d08dde74edbf3490ea5c608554db5f8324d6f8ebf9da1e0de50fe4628aab9c2891f69de1094afc8844f5a7b832d79f1ade61a13af8df513a1cfc2b889d0e1a9f56a5a11e9578b)
(br 94
(pk 8 30 0x90bcc5e1a3a7ad37f9de778bafccffd41907dbeaa970f43dc6778d0fc7fbd4dfee7a9193ce073583cde1fb85761b0db217adab4d1f6706e49766b9183dbf94ef1bda6470f163bb8e3fc4802b89f41091cec776b8f5ff9b4d62736ca4fe47afd255596c64bb3cce0728a83f75ec30abeb6aa61016979b15053f84da77692b49afcd6d7717443d2da428769337bb4a2626779b7c7768b284cd9640c289782467767f0b44ebf11b7da26f70949561c95165919bdc2eef459bcfe16a6f28eac7db)
(br 115
(pk 5 26 0x1dba1f568b35423932261a548f71a539c36d7fb37a6dda3b9fea379bbc465709cf5c7)
(br 110
(pk 9 34 0xf6c8633897a96dc61b010b296c3c62b8d714426f7b85c162c8b9f699ce3fcbb8b3d27d94d6074b868cd8b276943bd536454de7f1dc24ce4a43b2f6dc769ef83a39dbdd7164c60bc61cf16b9690d23b85cb494d96cdd43916e376ad23aff22f2a7ccc2478eee3a424bae04c90d0b86021769dda94185218b5671d56c592b2a5c7771d364607aff6b89d67ed7647a5d36e339d0ef5579bc73c1f31338eeca65ed88de66606b5a9b55ed247f0c73a31ef8a70c6ff43b2a7c3f2d973d5e5393df1aee7dd6a5c314739d3ed8e6e7a3e09abfada45de639e499f6df431ce1f35c73bb52e7b4ea213694bb7d5fee11b4bd524d1083e73bcf0631693a6fdc62c4dc762e8a05e14f548f296d72f57deba6e474dbcdbece155c20855e7fa7e2d7733092ae772d6405377deb81a6b69c053733bef5f06459cee4570ae5b1c05daaca7ceb487194e084075c34fae5b85b1d6416afabcdbfa612af8cc947771d5cdfd1)
(br 86
(pk 0 0 0x0)
(br 107
(pk 8 34 0x18b493fd94ce3bb8ee5b44940f443be3bb28ece929a2cb34f8f16d551c96a3e094d9be1c6d87d0933fcdf0c85cdf69b3b4ecd03f5feccae71ea7feb916ae3b708eee38bdcb68a6d10849b71ec6d8e76983e2c9467e571cd1658199b3741d8be286f514d6ed4c5562c8bd307c5e4a676965484ff1ddc74d9985a203820e7d8f173e459fee3aab446f57a3097116afc303cec8e52924a454cfbe53b355ad245bfd945e9bebb8aaf1ddc76881f6309eb0d30f8be30515f98716bb96aafb4eb929dbc04d39bd6c8b36f8d5a9b0e1f58b0f3fc947768b8e972319877b6a1)
(br 137
(pk 7 28 0x1f95ad5c4e7fa3e76cf85a0a467396c7a388377c73cba8328c5d0e2db0d5eaa2be42431c59415711e9ce92b2e336cb68730d3e53fd9fd76cd0fc0326181c8de44a77696d96b85ac57d5c6aee1fa5cfe1357b34443770b93da8c3f709fc277e1e87b781e37d719949590136ce75f94ecdfb0f870c8dbd5ecd7d9d)
(pk 9 36 0x195a235dfe7a6d878e8dfedcd95c3673a8c95027eff0157c4bd7bb60aa0cfffb79ec19a6a705619ad2425ebcaf3647b79d0d674611f6de34ad454573fea95e6fbb9af710eaa9fd8357d77909f6af7691d83358612d9fd544d7e5f9f652bf1dce73fdbcd7aa94563adabcab36d369d6e96e8dafc48944a6fd739d832399d7158abf5576c771704aa87f6f9776b284cd71085380bb75c18cbbefbb60aaa5168a4b06126d8642bb7cc5a48e923b86b3c027d8094e2935c4e7576549093ecfbaddf3eebc7729019b8d54a33f0633db636f4c71fed552510b59fda21e0155a30e8760172f296c8f03d1c2629e1ce749d72bfa22bd19af833880f12af76d7e5b33b485cfed151b06b755a029b0f874627f09bb536d33b53274770e813977eb89dae7133ae52d37fabac54904f450e769bf36bb936ff514d70f30ced5b6884c8eed9fd5ed3cb8655776833bedb519be2510a1869890f4d9ed8c68abe1295484177fb2cd9fc26ad55578e21a435dcd60c8f5db5fa8ccc25a7a8730cfed16576cae16c2e1a9766833f63d4bd67dd0b8c6723)))))))))
(br 190
(br 135
(pk 0 0 0x0)
(br 162
(pk 5 20 0x9b84bfc2e974a92d2bdc775c5e7ec7fa099c5e5312a6e94db63379b05c5)
(pk 9 34 0x796c35357112035903bb536d820ab5d7e70f9027297a54f43da303dd2e15966894fb0411546d70b8e4c4d21e874aa6e95e60384bb426bb3589c345e3b92dae4a749b67004267a3a4a0ecdeb87ace1eb0cc404a69ebb42ebb21904ac4956b2b96b227acff799bcb7c719bdda2571fe15cbc038497bfd257633d9ddaaae29a745ee5dad82e347d9519e77358f7ca1c567bcdc9bb787fb4ddb3723aa919090d338eef74ab45e6c119f4baf7c3ee949595ecd3a206e4646e976959b8eee299d0e1ea3077ee9b6302f034d4923b857e7f3689ca565941e4a07e89e6824dc381ede094321c07aeb1f6c708296c775146eb5d828fbacce1a4b4fa55a4f4825768bb7421b66e975232c17150e06eeb317b82ae58ccce039dc62375a73592d0e3bc9f8bd2aa61a46ea07b601e6bca68b3db694a8ac69f475da8bc86f3cc355329feb2bb258ee4d89079bcf4cb423ead9895ca6eb2305e231277f4acf6cfa955c949bd54a65b2b9fee3bade7d4251767a1ef2622b02b381b3dd70f2b67a967f07be5ae93f23d526e8c3d3a3acf68728cc06f711bcca6577a9fed1e3)))
(br 180
(pk 8 44 0x770ed359ad8b338ad19c3a914ff09a486a9338af948eb221d5d6c4103161fabc6dc366916cd239441f33b2b86adf722dc66799d9565c366f7839e2dbecfeb4a2ed4903acabdee3757eaa6771b2851ae578b0576afcb6465c366c7d7295691cecb4237cc986c76aea106c8cce5ee3e0c9cf164586c723de7fbff4722fb421667629565a479ce08a875cb28ed6dcb7ba5aec9be4de9b0194c7401f203ed8ada276c48eee38f561)
(br 162
(pk 6 26 0xca3ff08694c5bb524728ee15fabd9ae3c2d359b40eaa331d3fd956cca9647d9d360307848eed172d63)
(br 182
(pk 7 29 0x1ae4a08d322e0cc1bd52d8779a4cd143979cfba17bca2b78e9554cffd64760b4def38288cef37ddf49bc727f5d81b82886e131d118b84adf9314d55da5b3786e1fdc6d595ff3e8ec1e2cbb4cb2a6cdebfe4b012163a67df72d8a6832a11dda219e3cadae7dc96a32993d92bb414d6bf11fe783d89ba8eaaf10fe4a794875769c2edfb1ac2ed5c23d)
(br 192
(pk 7 27 0x127be2d7e9b018678b05f1645b38e7f95bab882a21e2d299ec51f06413316367f1cfef4dbdc8f43d0917f606f169757b7c74cf438a4c114192190b69a85337645e9097dd19b96d71d6d723c664749288eb7dead2cbe7b634f6f4445f79595d61)
(br 198
(pk 6 25 0xed8125a3228a4d326bbfc73d42cad119eedb91564da5e76fd4364658a3ecd7d94c31eda4ae40e6b7a92caebfedf31157b6771b4d3715a1d61)
(br 88
(pk 7 22 0x5d8175df923d9345f6325a7f82aa115b8c25bde77ddbb52b8adaeaf6f83c862f255094e2c7f89a42caf166da855e67b450417c5a5b2a6dda90d4376af5c94868eee3b44cf6bb4c6d8a1d61)
(br 135
(pk 0 0 0x0)
(br 132
(pk 7 25 0x1555c5f8f36520a057e0c32492995b00cdc342f0b935db67518d7574a1feaf8a9afd62f6bb7b810f38f7105433e6dd61a6b4976d94772536999ae2f759045261b3e9ac9a0fd134b7b10495b7d0e53)
(br 156
(pk 5 25 0x1c6cd4b86c2ebb9e764c913681c33bb5fc5bb48b5b6f8eae4350ef371c24069b)
(br 200
(pk 7 24 0x199825ee3da704f774b4d306e699d9a57b07bd4da3b6b8b250a7168b4b1bf26f517a31a6c4613de4f645cb993037084cfbb03fbe458465c9984b791e3adf3fc4fc222f4e1c34feea1cceee3a1a93f6fb8f35add8b2ec1b849491794ff1b096278b47b22c6c93be1fae4ceb212679acff071dcdb68b8ed7)
(br 206
(pk 6 23 0xff0395d6524cdc6471e86a85de0f8b1b290f42917a785c8a02c5f151f22fd450c5af687271adeacae3c95245798b43d3bb8e71bd50ed28f9ff7667)
(pk 9 35 0x5cc985fbc06e463a69eb9c2365577c38de69c9fb819ddf7afc463ad3b7dae629de6f2f35c0f06ece21f4dde4b1189c5e1b726270da1eff9d9ee531ac2f7bf782e8c65a86d1e6619dba8751447ef8e9a7779186611fba8adf6f384c9e95b0780ba64b139771bd712dae07aecb63aed11b78972770c74cc210692d28a61bf07bcc1d70d67fba0bfdd27ec9aeedf0db485a4b79e2c531a716459de922f8436df590780d36679ac24ff0736c7771da21db0a6dacbcc26ef065a643515ae231d2f71c7a59d2cb42d768ee5b0a73eb8cf476c15ff5c8ea4ddb5cd61e918e19b509780c3d5b75977e6f721b7cc46ddb3b6bb1ed90cec63ed39462bb47da6e11dcb64e76cda62473eb8da6b25b873fc0f2321f9286b2b7ddad277c3b2d60b8a16b4d1f3f81c63676ed11ada8e7b12f0792b2d64c34b9e8f85a43e9fb8461b2dbbdeabd929221a47496718bdc9e2c5d91917a50e0bcf406f705c54773fdc769a58e3c7bb1692f099fde78e8cf2e618687e6d95a1f8694e9709a3e0ff792bcd0f16df1ddc723c056576ae074ff3e934664ba56589db8711bbdc65b2ba6dc725e8f9)))))))))))))))))))
(br 94
(br 166
(br 123
(pk 7 32 0x1eaec3e3aed24e90bb859153f93336e58014d82a15e6c14bcd96d2ebd0d23b492de6a2078b8a226485369e3a093b66ea955fcf4093deb3980f2afdeaef5bbdcff028698cb15297986c8e137902bde76dd8344aebcd22aed025eb6c632edca5ebad6a23b36bc4bbf334966dd53dc14e976ca52bf7f0ac3e2c4e2329b4561)
(br 137
(pk 8 32 0xb21a1fa5fbc1b7ac4260cb5d7e09afd97dcef025c5def75b07e8a9ee566d90494a72785f0be3f5d9d13f345692abe6184a618e6fda7656936d3cbe1869e3a26455d66fd526309a65be3443ef2e377669c3efe46f8c65dee5d4be25cbe029264bcb4cb499b6013a2b7f0e8ac28efb228bdef71d5ea3ed72b6fc3a9e59b313cb6d24b1cbbd4e6725627583ebd47d4527accce4be448f88c8df2cbf75928eaeab89b6de37971173c0986013923c150c7f734da784be7f25eed7b7682fcbad8ae3d8c4f41a2b592dacc76e11d6b758acc8f055ae1fbc8b85a8a5b5797cb75751e6a898979a75df87294743c0d3df1b33b85acd455eb105a56cd7bbcf781e14fe17255f8f474dd03da75c52eeb5681fe495aef307c0482cd1ba2b1e93e8d61)
(br 135
(pk 0 0 0x0)
(br 186
(pk 5 19 0x17a6d37c69946dee0ab236939bfb63b7965d7e6507af54839edfa9dbd179299892dc7)
(br 200
(pk 7 30 0xbb250559c38e5a48f48b442d6917c148f4ddb8fef7fba050dd94b84acfcfeaf5c8d7b9392ebb5952119d2cd8609aa0ddf1ce7caab72dd22037a6888c0612b2af5575b7c3c0a05bd1395f6c33d769f0ddbaf5ee8f67d4bbff49ca7fb266b71c966253)
(br 133
(pk 7 29 0x17a11a5dd6f355cd08c2616a6deaf76fb04e89bf5270577b6d2df4d66396b9283e9136c131712224a730c9e2f85a971388f36f7556f83e643aa4039f5900b7c9e5f9776f29cda4f778ea6ceb5166bd4048c6f8f60d88e7cfe1d6691c7feb5905097785a9b6f88edcb70901550f1a6b8a7732640c826586c48c7ca53ead09bdd2e435b85ec6035fd7ab1dbbdcf3e5)
(pk 9 33 0x23e96b939a7c6d7fbe8a2755e9b12b2bf956ec4de55c99e730a091a6f81469f4064e655d80c1513a4b783afe9b3784838ff03dbd77641237c5d9adee11597ee3bb577363fd535f482fa86f27b2ae4769b0785a13597f944cb4f86d76ed6901259f46b12b67ab729b4412ffd9eca4fe4f4b7d4909b2661abd3211967a442dc48d096ff1769164c36dc8f030549ca4700b58b9bf6994aa8353cb7bba64c327099031ada79138395403278db210dc33dfe0d6d00e644a5cb51ff419fc0e6d82afd25e72a90dbc4b9e7244c3655d99e0155af70caa266d4c9766d4909897f9bc8fd96091ce96e03da5780afdda6b3fadd6c3faadb8b97eaab9278eab595dadf32b7a1c064121ec91d2ea6027d2de3fa59d36c86df1ba0aad0d9968769adcb72d891892d6e0356a98973e29ccbb7445684c9e65a67455e735937b26c1695525d6cd12789f734948feaf0484ee77b3ce99609d5dacb28693e398e6994324d93591d3eb910f286beaec0cd1096f04a64ad02b60180f68d1493aa614d2c5c4f09348df71ffa993ccfc4dbf1ec639)))))))
(br 178
(br 135
(pk 0 0 0x0)
(br 155
(pk 7 28 0x15a6fd59472070aefd24c3048d829da0f868e49e0f76894b9de2e63de48fcde54cacbd78c1a263d66748139b05273bc0e05f5697f3d13d94360f79aeda425fe6fa58be3a6737adcb653)
(br 133
(pk 8 23 0x3963345b3475bfe56e2abdcda4303b18cf23715be34b7131d2de6e01e9cfe6f08eeccff8a25b1b846fbcc8c5f289bda758ca536da33cb96e8ef7ca19c1b96dc25c22337ac7a52407ea91c1c3f8be9564cdbbfea007769951a55cda4036f13847e6bf30c15635545b4ec83b94ced3a6d7a169fd240ebf0964da6b97b9489d9b3e439b5557af4676d4903a1da403b185e5f0cf6efe09cd26d1ccb931b65c47053fae2236fac69923fdc072712209033de1c2e235bdf89158ec983ea8b2b)
(br 137
(br 138
(pk 6 17 0x122913fb78de340594861f8c6f52ed8e3ff9186cbde6513c4f8c6d0d5dd7967b4bfaa7986cd3620abb76b4b6387eaf550f)
(br 152
(pk 8 27 0x158e3b273b7eeaa85ced5b05e633b469225693f13f4986658e29cda2794e6604ef0a9e6de198f74fac71ef58edee114db4f384126aa378b8deb6edbf14c7f2fd4c8d1c7ba78691d5453ed37a8a7f0c5d384de60a96ebcd38fbf70ba987c5f95ebb939453195bcc26d39fc2e0a96e5cbf3857ea747d4509b86eb882a5f0b899b8594c1ef2d958c72448ea284c8fd90540dcf75923d7109b841527e9eec0c753065713370dd5e1303f54b8adbbdee3f91823bfd3828bd9af3f22b54ce41198e9949590424783ee1768e52ebb0fdde176682a0a94ef3bc26bfac709c3409c56ff58ef2e1bf36918ec9f75bc6324b7348d545dbb4debf79513fd781f09bccb8be1e1da1ff755ef24f0ba5c5fa3)
(br 194
(pk 8 29 0x2f8ff06ea59bc8c47f547bd21dcdc377bc0f4108cd2de0a6ba5a6eaf36aed3c6fc10a7232f492523e64f279efbcc79affffdd718ea5279fd4722da3cf2e36d785fe4f51689fb1c5383c8f46368d965eaff06a58962ebd12c1d2471a5bbc1f76c40203f7e314bee307bbc2fa8ddfa7390dade2fbc86f84ef25dde09fb98b4e43552beb4cc2ee322a71cc613ad867b1caf0f03dfdda5c64926f5c2567780457c60bd55fb4e25af2bc6a643a5f3b78417f503d5f6470d795e9e953309d7e0f29c943466b2467084133970ba63f753)
(pk 8 28 0x7791846c309bcc5d5472738f9fc8fb2810acc53bfecef1f8febb945bc23bf17c4b1384d9a470777132b484d5a56cdce6f51c8d3de56f38f8b82b9753aff4e4b88ec85634f73d5ee513fbb4da46651fbec6286f187b91ad84c04fe6f1c8477e3abb17e8a0519a7928462081288cddab211f1bdc9e4abf5325d540e1366878ca56514f5b26f69dee8f60f83b8f84c34d7f73323e052be30addaf7970564ea28bf7afc74177bafd4eb1c23e8cb4b15e94dee921a4a4f0bdcc6dca47ce5c20ff2124cbe3ebd49252185d76ca7f3991d64ca5f2f74e47dc7ee9532af54cca8fc7b13efc3a0f7baec2e534abfc2faedde479ee5647b274a84e5ee30eb2f94dc86666969f840f1b5e6c7a3))))
(br 132
(pk 9 32 0x9e0180604266191d3e4b1d8e7ba7a97291201df9e49c4fa0c79094f2f25d6cf2fe13a9857d95f9fde4d71a5b25a79d0273b7b4c91ca6b3244c6910713c9709336f2ed0ef2027f4fa5c4ed723ca40e3a1337ddc534498984a40e13208ea5d25e77c534c91e9f36aee437d869bc0e129409acbc9cc0b7c8eb89bd3e0a8cc8f6ba5c5caa5314a44cfc6b7c24f2af2524541d934c98cbda4915c435bcaab9e794b49b73c84d91dc1521a4fc8f6bd6a4b7caba764c3b1a4b17829bc0eecf1582a0ac9948ea330d17d7a4fc7fcc883e6f4f09a64fe4a1780367555bad392c625f760a87e7f0ec69575c479580f8ed7777579077c39810b149f201af62403b237efb5cfe8601813734394f94f8277704d914cb5c5901dd81279fe5cf279aab9e2183167f2066f33f1a4b69c731dc3495a751496aa25be7f17b3edc03da5b88fbea637d0e27bea8a47a48bd326f4f89256d2a809e954b29efb51486413fbb4148f093a1dc91239baa7c566d21fec7aed1d3f8253d6f286667050c23b30cde5b1467dbe53f7)
(pk 8 35 0xb90292272641c5b6f05c3d7b0904de948af0a07877243c330c0a3191549975ec76529957cc795f48adf189f5a368995a19b6be9fe718487d92e3ca75ed8ab7d4518d7a01330993ea955fc123761771e055e0ad279dbe139b38fb4fb6f009188793072dee17feaf31e4c853f8081eda345b4db15470c5bdf6ef0d27932c13ce668f82de3b394272d85b7e0b565b1d2ebf5533ca45267acadfa9e8be7181a7ad28f8c540f127aed0b88f8c1ba70f75dcb3ce7c3dbd8c70f77d0f952e275f8bd373103a592adc74ce53))))))
(br 118
(br 135
(pk 0 0 0x0)
(br 132
(pk 0 0 0x0)
(br 133
(pk 8 29 0x6734c286b02af9a4335fabe5ee5fb8367692011917b99e697b5e6d2b2acd86890120a6daad2e59b6974925eb7302402c8b85717140e032f3fa4a5da7cb7c25cac061fc7ce61af2d72569ab4ffea2715bbdc2d456fbc87ca4de928c6926514bbd57e1d65f55ea1f893aedd21b5c943d65a209f9a3b592bb71c3255e8cd450d815b9fca3944382473cccad4559290d45b5d9495a60f6582bfb339573435967c02875b9453e4f64f4db34fef768986f54baf457466f8febf71e271d90d5e332b790b53fb84de1f94f5565957fee0095e68068d2ef5689d)
(br 105
(pk 0 0 0x0)
(br 117
(pk 0 0 0x0)
(br 153
(pk 0 0 0x0)
(br 155
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 180
(pk 0 0 0x0)
(br 156
(pk 0 0 0x0)
(br 137
(br 120
(pk 6 20 0x16e9d70ef2af87e7f463379821536dd72118a1f80bc8b85abeb74b9eeddf37c324304d6cbdbf16f5caf4a09d152e519d)
(br 92
(pk 3 5 0xc854db0104e5da7)
(br 102
(pk 7 18 0x15e7f186d635bfe56f14c7e18bc529cf7f27bdf8d657f929dbe265933af68a09b4f2e65d732866262e6f94c53ca0435a98c6be4981fa99a6d757c04cf540665d9437ca7898d891c63ee1fbec9e15)
(pk 9 27 0x3c8e1b133becfb5799fada4cc47c84bfd7aa60afc96f50fc72db51430cc53321dfd955e3eccd1f6da630feaabe57cad61f9514ced2908e54c773d5e66af9b61fbbc2a77ad90e19bd6a8e521055ae92a296c260458a19f589a8a6f791707eef3fabc335336e5c25fbcc323de44342ed0dcd3faafccd319fcdb517b43ff91e4de65b262f5aaf88f657e024784cf35e3cc39fe9bbad1f25b28fc0fae7826bd2b57b57bce17930d5f18dd96d1f4b8fe2ed2662ddbded10fa75577b2b842a58a191eac50eb757e3b60aedd6690fb29d7c265d14238da4b056ebed370f247e10ba1ef4df61fb116ec39ca3e797f92c8597b94d365867761ce928a01870fd2ebd65ef4854c2ea3fd7df2bcb883eb74a70548f09a5d763b874a709d6154936bafcd76db8a0afe11b054c55ec8f0cce7bbdae1fa3e42c5efb5ec3a8a14f7ee581c1f23dde1fbc882aa2abcdb13147c8db2e77b5fd47237a5d28b9ee7ee298f2a40ceb7857bafb0fd4518a42d6eb49b8a01bb8717df9e6a97ef75061a5aa6323d55941536c26a2b875e57f7b5da74f))))
(pk 0 0 0x0))))))))))))
(br 184
(br 132
(br 103
(pk 5 21 0x12d9f4d3076fbc890de39fc8e61a8d5ef769c1b54752aed9b561)
(br 102
(pk 6 21 0xe297ede1984ebd54d1e18ffb74d1f26984d6c7f9ebb6ca055f3686b4dc733d2e472e78ecb507c7a240a52b2d11db5cee9ef776b7c86a3)
(br 115
(pk 8 28 0x5f9c74b9b449feed98636e8a8de63fc77165f56ed3bff1d9c71ad31257b6827a2472fdfd2e0936fb9bc93db28336b4f5eb741434f39863b3afcd46df3fd0e24b3db379fdee6de51e8df47d9dc75f8ec7a619ad0e49fe9ddb3f9bdee6ddda183bab449befa6db47b4ca56db825ff545bace568a79be255f4b150eda5c6ec4c6a0d45943e3eb39665cdf4b9dc550f9e95a97ffc51ed9c7d112506f738eceafb4e6f27aabb6adbf37db7f6b08e38ef5e33eb4fba0cafa314ebb2dd9407b67f2791d9ad1e79ffd9ecf2b752121b066db7cccad4a94e67b1433b3d1f7fe33fc91e3b2bfed3704b0c4e6b6ba78c1279e73b9fe3b5191ecf6957fe274baea71c687d57d5a24f4ca1bdb2b49f7e797f167286d50f7b5a2b081)
(pk 8 30 0x21dbfda713c709a541572875d922529b8ed5a454fa2efc8344ccfca15a066e7d21ebd94ce24fe010d06b3cd60a27ab6e0d1f5bfc733bff239addb0719e431f46b78d6f2aa068052ae4917fbebacf30ed3b7dff8ffbb91cceed849befc5eca52ec186d766b59027a6d32915199755ed32d3a6e9700a5ccc261add69c3577009da64de3d125bbe9489cfeb26d3b8ce283124b8c312bf1e94e9e7d02061b76be569cde6d555b58438efaaf51996246b4f1cf4a86cda2deee2fc0849194fb4d324760cb743e389efe6189edea3676fe896e33080a8c378fda03e9e5fe99ad3e8736d55d6a36ffb97e1b9fc72e2cc29f339b577590d0078f5eed8b7a24bdf93f9449fc1dadfb81f61817b56125cb6513fc3595610175948f5a721aa84999b6dffb))))
(pk 9 34 0x1323ae1dbe144b0474a27f4badd3e235900c2f488bccc3416dd2e79c67cdc746d0f7fe473052effd2a52246ecf3bec1f6459b74b94678910db7d20d075fa485eb3c20d5f9381b64df0bea590983c5e076fedb8cb67f85b7aa44a446199780c1e127d1d0d2c849fc7536036f3d768c5402672f23f19b6e3cde378d6efca952384ccde32303e971d2eae29e7795194e6db8f7f811b3a8a956903b345fde1e07df80dde4ff6b85f7c9bfa86d231cf47b72cc5a736d1f55597baed2e5d54602d8e0fc39e474460fa78c4b267ebb87709de5e231fefce34f08ce85e1e31671b697aad8235b3dfd5c628afd3cf79712a47be1b7afbc1a6fe13bc6f672ee05f7099fdc646953ad2276bdd51f2f0351e1fa64385e260eb5e50e812d8da43b1921a3121c8d1c6fa33d656f4cf617f1b5dda7fabeaa6dbc8e8e42317279a51cefe1493d8b1dc0be6cf475c6f576af436b733b296dbeeb09e38668759cde99368980df7c6616f6c360ef6cbceddea7cc536e396f4561))
(br 112
(br 214
(br 107
(pk 7 21 0xb192fc743b292cff2897fa26889b4ea366bd4db11e9a5dde9298d7fd7619b3b29a7c92a1cdea2a8c33238b1175ed27f9b6522f2599ed3a1dc768a991622ebc29166bbb4c6b9239286cff69ccf71cfe4b68f182beddea7d61)
(br 195
(pk 7 31 0x12e2c156e67bd4b9ee5a9148e39d35cb63a6e11f6c489e94b8e62ef6895e1337bcb45deaab18338be35bb969b94cbd7fcaad129a164a45ac6b60f811df92267a7dde233c67f58cad55e5ea0366adcde9b5c94bb6e3b3863c7555c4064b4da2b26f5e3bcae2d36d38e5db122395245c39db234f9167b761ea7aaa577ae1)
(br 63
(pk 8 31 0x116199e8e84adc8baab753e4abd33c4b7f9161f2aabd72529f255eb3a42f56901bb625bf86d2f4dd2404d66725d8c1561688ce0eb14f398f238ec826b295d9fde4ff250bf486a6efbb187acf7182b8525a2b0f1c71ccf7aadc0effd7656909b41f33b492da2edcd8d38f55eb7aae3b440f86764d720ebb2dd2c8fa6c669234f80e25b76930fdaed3b8a6d1ea2da2b676e1c3d036dc067f4cafd56c6875baeda2cad7501c3ff0ff8f6efb2ee6406cfc3b2b1d5caa91c7f8d35bb647f46c6237a813e39eb8c35adafd562d616ea15fc72dcbc8e6b1d159b5db33b4497632fe2c8be34dac275)
(pk 9 28 0xafb64bb354528b0e920aae2af778ce2ceddb849451ad8813acfcc3af5bb4e1ff2bc0e74022495a75d48e09145e383ddc69bfdc71ba5825b9a56ecaffebcd6991ff3f95868aeb6e3a5b93f1a345fb2dea8bba2a997e1bc512d38f7737385988c76094b4e1b15b4cd3452f4936d8cedcfac20ae2c14ef5c4e32f4c82a3aa6125cae3932bbb1818afbef9f1782b56abc49fc34ff3906b8c26538ecd91d2ecd04a7f8ebf38fa6318b3322fd5613d1c67fa487f8951550549b6d118ff7e4af5699eac2d253bd3b60901322672892d557eed806bf1dbfccadad1b1b84f2379d8b3448c660399af5edb44a6695da6446aaef43aef16e39ff345375d86716ed94c24bc2fd2c962c96976360366bd45e126799ba69b5b9fe459986b8ed1e33b6cb3e3b656ab7a18a8a48ac9572d329050d1d4f8ff9b5faa84bd4cb7a15f1c2fb19eac275))))
(br 208
(br 138
(pk 8 21 0x136afbd2160212e39c7168ee5e8da1728c4bc02698ffbd3336a6524e415adb284c9b1c852f47e697adc5de04590d308ff54334cef4721f15aab9524fe0366bff13afcda0771d6145a5b2813fc26c1262325aa9b1cb9e42c7faa74e3d3083e06662f198ab4ff55ef251b536bf909753e9649e7c22cac2b34fa3eb8d2c909ac727f2f25530b2c1399a5a32cf8ccda0760b63b8e4893e562c2a3a618e724646c659ff63)
(pk 9 35 0x19afcac3acd79aaa58a7ded388c8594a6e066bf2b793fca75eaba5952a77c9f85789c821318a0a0ab5ccf488d7e5f8bcada719fbc331b55f712ebf067dc752a9b88d54d3d3b29ff3dcbfd3abc5ede5f9e6463ddb4ae1cf70c3f73686de6ca4b719580aa924cf9a6f69c2be5cccea8b771624316bb4a3bb8e7f6883e09018d9d94cfbb6c7244d6aaaf2fb7651d59cf392d1d96e9960b2db1c1dc4fdb8a7d244a48e5de99836592555362124cf651ffe3a8a6b551d59c8e7d4c89cac514ad47897955b249fe9caf3a7bb6924d36d248124e4c6de28acf3bc8cc74912923bfc6711c48ba279595c457ae33dc79fe0f8e381123fce9c73fb7aa9496e9633d762abfec9ac5e93f5b91f72002cf6e7d2df1cde0a994a35fbe9025895fa2514eebb013455e7fc57b1157518f15a723c96d395b182b7935bbe2d7171da20fb5c6612b769ce42b7ba1c7fd451394a5475659499378eb294d8ccd233d52a2c69239b8ca567258f4fdb3b60d7dbf77d8ecfeb75791c741dedd51b5ee99ca7fb8e4b2b69da2e31384cb66253bd137ed86cedb3b34a4fa952ea537189c773fc96d171e7d61))
(br 202
(pk 8 43 0x35a55ae0ad2a4b50ea6275da9145fa6ca66e5af7415ae08404e1f293f23d4e98c8e438a70a4665671c99a967bb79af4614de410b639882c3e9c1ff4b0ea5eca93f3a19826965125acd23f19c6f3df166784adc7771da2048ea271db5cad371be543bf725a15e98cbd3aa875cb631eeb72f2df2ac996c6d145f6c76fdc4e3ade8b715f6d7e7d66becc426f36896ca6e31dc96e3cfac20e4961a0a244e6d27d966532d193bc0a1159a652f11dd8b68e050738f4c1d2b09df831eeccfcbdb1c362d613d)
(br 196
(pk 9 38 0x7a02cd8492dd9ea6e2dfd8048c723a42cd67fcaf3556b865d8e38eed64d61a31e322976a86ebf699e9fcda42d55e6d25e530f4ac4e17bfd6e6f2599c0da2892991220fc71d94cde521ba6094b1d554673eeba4fc6f6b1dc2ea479fda4b51dc533aa4fc7ff8e42ca554561a7db7069fe7d553d2eca0cfb6e3bca00d7eced25bdd82a5174d716b8acfe31cdeaa33dfe32cf474bcd31eb5d95b49bbec74fa3eb3cce036b857f930f8e31c9105019bcbc5603d5238f4da3b93d8dcb00e54e3fbbd4d7147dcf75fcb92f763aaacd08f1399b2d782f333d14c4b1ea325f8d12ea82b29ff2545ebb5557c840d2702ae28e404567aca93f1ff515e52a530cc5fee1ea16abde08e42944b11a8d5edf16358045e67f26f1d49453f73695e6be28cf475c42fd709d1067170e0ce2d46d38c722c1f36dbc4667a1dc7095b9fdaed113f0856029e93239057b8a4cda3b77943dbf554aa1c3d7f87a4e1ab74dca66f25b44cf3e19e0251c85932557b34067f2384c34d6073d690667a56bf23dee1593a6ef533b96b7259bca6e3b46f561)
(pk 9 33 0x4b47b8b1bad38ed2a92465824770858ee1f522f8a45cdc0b44f16465c560a6e7f37bfc7771c0ae2d76cd69d548b6f3f9169658eca3bb8ed617e0accfdc31c8e2c45938179a63238ffa8a9258f0e60b4e7e0ac910d6525b97823115e414fe909baf518ee2a6e3bb8eceb925688499eb717267bb369a2cf35976719b73fcfa5d46baea25c7b37b3c47aad30dd267b7fe272385fa2638d72a69a4fcdd1a7c719b15017daed24a648a8a4b53231cfa33b3c7fc4ed73691cd6565b8ada76ba54fad314989c378a177374c9f527e53b74ab4e1a5248944de0319b5c5266d7933c4df8f45139dce3abfdec643a2c4e95290d69d5564aafeca51a1611a537b44f315d8fb632f6cc34a84cb6e37929928df167212f6c2baaf329b8e7d61349fc29e4239609fd94ac9691971431da67c8c8a8581698418e174cc102a8dc9165b4da3921bb249ff6334a53d)))))
(br 190
(br 138
(pk 8 26 0x15536b1f1c8f5ef243295d87e0a26dfe345d82f1c8c94ebed379764db786e502b7f81a58972e0917bb4de2e0bc90898956928266b6f57a6d7e7f038089d6c2f05edab395f6df3125188ba576d3018785b7facb5f342b650b554da37897d9ac4e133fd2e4b3a008155b026bc3cd638428c759aa04aaf5986966934894a5d9b55704eb1b1ac96e3b155926dd66391d2e1742c9b9f16cac477fca3abf01f185e25b783c571619429b5631397aec56fb0d1bc141e028796cbc75e537affb8ad347e65be1ca97db8406259f328d1207668e9dd61)
(br 135
(pk 0 0 0x0)
(br 113
(pk 6 28 0x910abb64edcdf47028d36857644391fa9bcdf7fed843f6cad95644efb61833edd505fdb3a625b29bc92c7771cff0380b457ee3)
(br 123
(pk 8 32 0x2abdc6653eb0d9c28e8269c7cf7b74191cbcc56513fd27b8fc342097d7823359b4cf2833f5578ac868f33c581d72a3949f76316119d23a8a6702f16bb1d29050179e518d522fca8e498338b1304b8b9733b8564bb7092d05ca7f96c1551b488d28eee3b4432f5b266dabda78b117a71f06cad72a28c562d9c4e475180bcc658bf24a1366b8ed1d71af164334e5c773fda21e030933d6e9f)
(br 133
(pk 7 17 0x2e4ce522f69475cddacb396efeafca11a530c3bbe11cac497354b7271fd7665173281b7c24bb4a486a878ca2e3361c488d773e596f00cdfa20470ed24a2426cd70814bc2f59d1653f9bfdc4f819221dfb99da403a268b791c942e5363)
(br 132
(pk 9 29 0x1a3cebd27e24a6298da344e6f9d806bbdd9771303836dc03d2095b81aa3694d7e3b488bf53568b824530d0391cdafbaab94ad100d9d2a13adc03a212530b8acbc2f52ed0a6ff09026a64e97579ad6c04bfedc357e036f006921fb4ed77159fcdcce6b33d3ebf03a5c2e09d100876562f629f68a3c2913775f9fc47d7a644781877be37c4c386444c90bc060ff7d5ed1ed04e4fc133fe6933a7d0ebb6ff9b728a070cf159915ca64a0c0d5f6f3767e9f68bc9d409b12702b029225f4092f6f066067dd92d14b8ac7559179bc7fc4e17fb19f98dba644e7d251a12988b99d3e4725b3f33c0e2f769b69919a4a9f1c17a1c4b7cde17a1c2f6d5edc557b4806ce9fd1250994c3557dc08c8eda7e38be6e5389256b9ac2e619fdee08fb93f9296f5e6dbddda093368f1cd692c4fa6f7d85e2de6ef731bb13a5cdeb206521a95299b4b7579b6ed3cec1359bd2ef25217251394cdb0e77)
(pk 9 42 0x34fd4eb6d44246315e60a9ba8f65d49625e90d5905f289c26dea28f37ba3e46a29ee36e10b87ecdd711ec1e39fd63798ef3139756947cbccace3d48f057643b34ac7206625eb91b28ad06ecee118a136f15aec72876217f90ce4694d73390c8efb0fc05e5be752eaf0478accc36393d4db7902978e47431c6d2bc243138d6d79223e1c2f6725f71dbee7bbf90e9486672b7485e26178ea58964e3f8bdc236e1da4ac8d6c21fba1c98f7c3adf2bd0ee5acb594f091f0276808ffc24615d683cf513aec968e34ccd64c55f258ad2a21d6df8d6e143f923e1b258e782d2c7239bc1f949495696935babb4c662b8b8458ecabbb96eb1fc048c23cfc9443f70fd7e2e11abde5ee3159d4c34aee27337a8e41d332b01b8d667c24a17530e8e41514e1de6cdbb21c2ef518a2f59657bb78f7330fde44e29959bde62faf49306c661fae23969edd3384c8f6bd58b4f8eee3b442406b7)))))))
(br 113
(pk 8 31 0xe1caa7bf8ee3c35a6bd32a3b1695c80bc71f0b55a7f9760e47f7cf44e154acf50e1ee905299b6fc3d71c62ab5c28730c34a66ded0e39e87ba4a6d74c8bcff0db172dc54dc56e10543d90179b4f5fe329ed929b10571c6ea6e1ec7d0ed2e17191a5469159eaf5c29517b4991536a1c00cfb85a4f376133d49f90c313ddf3cc7d2a20f67b7a1ed1406f7caf323ac891fc2d5dfa99c87ed810fb6475784bedc63b948abb4febf0155298acff71c6edc593d6f258eed1)
(br 120
(br 156
(pk 6 26 0x22c2716c13fac91d721bde0377f8ec77c5b52645d1806f17762f62ea92d7091636871d5b80c2e123bbcdc7)
(pk 9 44 0xbc28fc5b8a97339fef34aaec7725836acf79fc4e075f9bd9a521a1b69bd57a7a64c675e8eca4671326fa6aa7fe8f81cda96272f749578fbcfe04fadc2e3556971e97339fe4b3f9bc3fcd2cdd9762333af4961fabe973fa195b7e0ec4e0a52d30db04ff0def5e9e85fbb59b2a0981233fc72e1055763150eaf4b83eaa943da38b22fcb103dbb3cee3d826b292f7486c4ec52e7f66869bc96e5a6e8770afc5e956999c0ef5171767bc768967b60178dffa64cf51ab42d3d29239b4d6144f7ec1f25147043dd39436c5a6af87a34053daacd3792deae5a6ee13fd0e2f4aac99da259ed8922ddb3ab702fedb44ff11b3496e3af47a36cad20624827ef71eaf1fe1c766b0d3fd823a1b62b2238b2081b169406e2d65ea03796522d285c8b2333d6ec48b39047171f22dff2a2f62c950f7606f4d9336c7652b7424572d7fd2ef2bf0bb3446b77abb4948bca8933fd2a27e11780fc86af9fd7f163a5ed793d99ec56e176f8bda59c45ab654752524cfa235bacb2896944ed2ffccf65a4a929bccf5ba489d94ed6e897d51f0645e6e8aa6f13bb62c277f995b4658bbb79111b499c0eb717dec7771da21353))
(br 196
(br 135
(pk 0 0 0x0)
(br 168
(pk 8 33 0x14fa9b54505485ac2e199782a69f1a8c723ce2f5ff69b8c0e471b328da460779294b4232b037fb9799b7d5e2b67b23ada92d695b05f9ef54ccf38ff2e92df5ec2e6f84239012d8d9efda52b88a42a9c390e940a1ad8e63c6d176691d1eca5bed2875b571e5a81f5c5b0d94eec179d65e366f3b6d098daa4334737c0a1eda4342d52ebb91ccc2ecd7bfa9ea1a46014370e8592d5ec62b0653055a687b1bfd4043e1786eec720173d97f18de1bca71a50383653e4ed2bef8b0d36d5dc5b8c6392b2ae4a4deff0184adc7771c4ed1)
(br 137
(br 110
(pk 9 36 0x1ff0b89c1369c06e1fdf06d0e861c7f591d25946d930385e8fde8fba36a692776eb4a8694ca6f57fdff9fe2f25524c76092d03a49aca161c7f59995ab9ec194f4c97d716654342e0dbdf50df9537dea17488b32af5d2623d2ccfd499868660e273d66431f5d261ec1a24435f40e177abff72279137cf5d3954935e90dafa4172d5c2c346e7e93671fe4b17a5dcb4ca4b2a1c176f6b99db41f4764b51bb1e4631b4987c2e2efad1e7b94cceaf23e5d7fc6df5e2865bb3699b5d2e6721a499c369eb42a09aec96bff609fe1ad332b39b4765605c8f332d99d9a70fb5318103e13a2bc86bf57b92d0d9fe950d2582eda924a86a3b29eb7a460d8a394ff15869e84bbd1f6e23d391945a099385b330bd68a428569619b7866047625b68245391f80b2a941a470ac677a924652a6d7a85a5312d54566dca4ab49a50cebcd27a2997795484eb1314e498639c994ada766a8ac9dd99a3d7a88c15299286851b576270525f7e3)
(pk 8 27 0x144ff2da66543426d2c98ec740e6f495ddbc9602471bdfd711bc5c6f3a1a1994ef7130fe778c6f4a37e6918d7944102ab61f1be042b6aa4746456c771ca89db4df5f9c9c6bf1dbb1da51e36f9bc744eb207971978c4be5eb0d1d6f8daff03d78390a92d71ed728809b5769738ced1847ef415ffbd56d94727d368ecbf1d2ff25684bdf411fe55255f2daec4b47df5fabde475ee6669b7524cf7971045c1dd2861ae5475250f67221734b971f5de51c8997f88c74df314e5e5224e5c277d1fd1f5132d7997dc8fe99cb1b7a306bc23170d6725d5e954c171ee26b6ad552b3dc953308fe6fc415a87e1360b342effc766f054da2b17c3817d231c36922b653d))
(br 170
(pk 4 9 0x719accf1380afc0ef53d5b)
(br 165
(pk 4 11 0xf5a5ee035ba1ca62b1ca54ced1)
(br 123
(pk 6 37 0x7a3cdd679bb2ec49c91de48aaffa42051b3af8e5d837ef38efe524f9586a8c39c13bf49e87a30e569bb5aebf018e88ca6f713adcce95259fed1)
(br 132
(br 102
(pk 5 16 0x13ebabdc4eaf35e8aa8ac4fa990c562f7f8a6667ba3c953ba49efa413947ad7)
(pk 9 34 0x1b44922ed7901aed7701159fe68a594b4cb8689ce3bdc0300c4cb9486cf867c39b4ce2f1d4dbca68b581396a8996d71c6dd132ca97e6d00d22c99484eb413548f00c9cc337bb6bcf710d7624ee13b475c7febf23cfecf63bf1cafd13692d94a5da6f5543c9048bce1840ddc72596c83a27fb2a98954f892194c1c534a01aec5e3baab29e8079f2d89f127b81eef8ed29919a545caf08f6712cf2ead25a48a484df759ec8214999edbaf90ef321deee179d4b5129d8cedf76338de3976e4433abee42d5dc037d6bb1564c764df8e21a4498d9e10d9e48ce9b9d4d65267e372834bb0d033e1735ad27df256978ea6fbf04803056ed830fcdb0d57949dfb4fe5695a5e6b5187e3ba1ca4bb9f49fa64fa7f27c68b80a16ae4369bafc7eaf0f759ed9c6641654917227b78e3b04a44d63381a64fa091a569ff049d4ff3f959a5764b3eab6a8ca75530912ecce04dee3ca417cf6874cf1cfa251a33a1827a4e3a9a49fce444b54064e05ecfe40e3bbb447b57b8f674392a6e678910d27e3f19eee3b4c9a6912b5e748cea4fa0bbf9bc671a2553555d42597b3f12a450e0719f3e7f29e888f2986fd123dda7fc2e02bb95b7))
(pk 7 36 0x16c15b9e7776a3054cf25a185aedabfedf2edf7289c999207290d0272e9698acef2dcf9ea6e1ee692c38e24561689d64f5fe0bbcad2c1057bd5f67b553f976dacd04bfcf432dd9e9e7099492d37922dd951a1c56270d8f9414da7a2b694386ac97549f92d4513a6edf9f021edf9a414959ab2aa87258cd940c752a677b94d6ed1))))))))
(pk 8 37 0x14e48d399867954c87ad0bada8296d9b162f23c8b235cf081d1f039fc245e57f75afc91057981c5e479c8bd8bef11f1cc593892f2245f7b5c150e478cce52ccf08ecd77c5b2aa8bcebe35cd91ddc76880c24e145af7b6059505fdbbb3b73eb08e3ddb5dc26fae788c06a31d3d08fdb1d0d71c96af66aa96ca6b36e0a7238d9f34c057e543743988ad72325d5c57d56bdd7b218bec613f6f95240ebf68aee4366acaec465b29b8c7725b8e8b67))))))))))
(br 184
(br 132
(br 102
(pk 8 23 0x1c70a676559cd93f72184b5048b936da28ab849129bfb3ed377a18457618cdfe71cff35027941f8326d241fae14eaf5465e3f6835c73e9b56536951dd2466de09867c7655b38e1b7e04207dec0fe386d58a8e2bd5fa7c6a619bcb53599eed2560dafa22ad971e47d227f0c3b2245384a54cf0d99d72bf1a5ec1c7fb69ac140d8ff12047159052eaf3e3814ee3384c1a89e3c91fe6d1ff64cf358eebf6f14536af9220269d839749050d57b126938e8828ebe931c410b2aed2ec1f935d24ce3b0dd210528aee30dbd2e3fd6c245bca689dde6669e093295f0c2351336bf2d42e09132d95d57dc9b0bacd5f198484c35e5eecbdb)
(br 179
(pk 7 24 0xffc7d26e1b53940ff333d7b3fc2d4dc1728cf96bf1e40cf40f1715f4cbf7da4fc18cde2e4081848ccce3fce20167aee9e67e03654c997ff33d7ef3802c4274bdc0a52ab93d8add9ed968b36e7aed69dbe3a8a729940defc7329947552d34a8f4ce67d98ff0a3e4aec54ce6f0327bb4ebbf7bb6932ffccf36949dcd20ff6d61)
(br 166
(pk 6 28 0x1329ef335aeecfcdab95d91529d2e52126f5b96c1f449886c5540394b27a790f76b7c03466fb6d61)
(br 78
(pk 5 18 0x155ffbe53afd5deed1064de499b69cfb38957acf75b2ae0ddb5b8a74a33)
(br 138
(pk 5 21 0x16ef2798184b2d69d9ed2e1b13adf8e1eb2ffd663e9dc2e6bcd96dda6f553ce6d)
(br 186
(pk 8 27 0x1c74a2b83ebe3075de633f0f8043cb6f703c4aecda97ca3cf2dc9e7245f225cf612f952996f70b84cdc6b87bce00ccf3f91e79c2ebf32cd81cda218932fc999e537a463a6b09257e922b3db4dd66b12dbac576a8dee9b9bcdba265ed8c5e5e638af5213cf5d9497b759506135d92ed137ac55fa50ee2ecfc71c77689e7598fae225bf0b8e76f34fbaf4e1d309e66cf3af772eeedb2b696f544a7de5570293b91d4e72e729e466e130df9b057ad2bb8b8f9a835caf582d202e1f5b85bc892c2cc74d3cc370652eb14665aabeaa1857eb732f6fcdda38ff65aaf75da3fe7de54337af4bbd6929e7a67987bdc4aae1375b4ef89f0ee095bf9c10ef7279c1b7df62bcd9e46f289d6169b3)
(br 107
(pk 2 1 0x9ebf)
(br 193
(pk 8 29 0x17e4f05c94ed55ca12ae871dcbfd113ca2d35fae4d6e3988ee6f68bb40c0331a307c5f81f900cf3cbbe07c932ad8cbbf36b0860db96aafaf5126315ae95837db7cd70304b0dda75fbb4de3fe35dceae2bad9af36862dc9564b6bff266252f6796b13dbac213daeff5bb06ae0793c5c4ba21383d9607afde725e6d7f2afafcc374dcc52562a126b8beda7485460faecae0f0313d8219a95cd53ef7c335ba24d0c036ba493c4f66263e39feb893c1f2195cf3ae61bcd92e570b84a6c4c575b0203395ff8ee92e5b150492237e8fd97332bf5981d6195)
(pk 9 28 0x29dc702865763bbb6b0b45e448aa5d7ba1313d28d1449bcc26f5ad35769d25a3ae1e028958a170168af64a9e252421ea75847fbb6d137b2ac55ec13556151818cbe66194546ed5c65cf334ed70fbffb149226b7fe5149368eeb0b45db769ae1283d5d7eedfb0c2bdd5de6e6b819c4514abb6314194bac247f90fb0295ffb964f69d95da9549554bbcad89b807c8caae97ed46c16956afc3e6895f0612ebdb8976ba78e2661629457112b080fda0f6084715dcc35ec190b96d6e3317ebdc7c363b9b5a251090262466197f35c4e3e99f721094cedc5267d8b9a4f5d3c1f76a8de7ac1e71ba0684988c7e61e5dc6c0331566bb00ee20187cd1d35e9e7b1cbf522bdec66d5d7f7be2b892606e5aeca5127f6576537b150c209f5986257776a8a293f36096da58309ba5575febadc66866b8d12792e39d95766d25f477e6fe647fb6084f3b884c710bbb4aebdfd89e66a39b)))))))))
(br 135
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 155
(pk 6 28 0xb971a647472077d893d31e27768675de0d9599fc0e4ce904c9e4e769d2e4297613bd827c2051a2f1c9e9236e2c9ebfc661b689bc5f51b295cb6df)
(br 153
(pk 6 15 0x3b7db0f3b765da76c0cedca93cedde8084ddfdb3b7647bf6f7cc3769d34b79f46b2f5bb8d3657)
(br 162
(pk 7 28 0x62a844c287b1ba5538fac5eca47ab7bc5fa45722a3d8dd34f85983de9572f7cd3e69be042faea50df957cc2bfdd14f738847ef1723e74471d4bb342e2dfb8bc0aed1cb2f192e18cffeb524d7fe62d360327928cd6e0f09)
(br 117
(pk 6 29 0x1a9e8d3fb8f2972dc202b32776ad34a8cc36fe8be47154f56c5ebb4dd0edf2bb4b2922ff)
(br 111
(pk 8 31 0x97068ec267fa3032db0fc1370fb9669e0f924efc0fd38e28f3883c6a457860f96ad9b504269efc0ffb55007d4ecfc2732e5d197ab40847f87d5267bf0b37eb946d3a2871d191ca7ed09a3e0fafe844f43bfbe634e9e1b69af4860fc4cfe2e36c1e0cbccdfbf16ef00facc63aaa3ee13b8b11766ef7dab41728d41b7f9e7374d88be156bfa034dd0f427d1962d427d0bafc1532e16277f4a32f9bd5a9b6fbed9c71c3a5d421fbbcff0189c6399e0aad3eb84cfa6b91e731e0a035c99d9f99e873fd322769a6cfa3b27b8ef424a67c0362dc7713fbc880dee976fb84261333d63a4a023359)
(br 137
(pk 9 29 0x17b75a9fdd6427cdbf2873f284e4fe0a29eecc32cfcd7a0841934a84eb4f1c5766dd513d9ab29509821065bc8617c3e27cb90ea1ed2b5d665a123d4569698d52abd2f4e3de5ecd3b8a62a117a8c109e573cf3c209a383b23e9c5eca1fb85c2cc52f9da65fef78fed904202a3a28efb27107e975144ebb7f47137a79d0265e4771e8faf435eecd24e51ab867ffe66dbad5a09bb6853ece6684ccdf226f2d83e7084217fddde478b887ef238d4ceb30504f4af40509f789cbc13a13de557ea305c6ffad549bbc108eeb8e46b97855d8a342669aa5d669e7ba3c514bbac8ef33195eacd439435fbfac745cd77f76f182f3beed3c346a7a0ebae3e673966b33ac9ab7c1a3643699ffff4cbc22cebca8d617fc97803debb8d55252ac1bec6e90c75b6cd1ea85e6ad1fd7daf4a1e28bec124eb9ae66d9f7eb72c8f1def0f)
(pk 8 40 0x165d79477d94dda4ceb372c6804d477d97d9bc1532aa3551a7cd25f27a6cfef73a17c777c8e06834d70532df5993954cccbc20d58db50d9fd65a6e677146387ba775693911adf5d82b968facdc2ffc8e241a726b386e40f1d6c75fb151baf318863e0ff4c16f2c99b969f0b479c6c1572ffcd639d332cb80f90cfe0a33f23a694ce9dc2d451c40f67e722c55e6ffc1a0f0bd6b14a297652f17e17c3d36ef4c84c9d4872e58ec9576b32a599265314fde8489a86837c91cd69f7dc3f6cb6071e87a378cec89e35970f6e4a45f7b84a8d0e48b4b2b7dfee3))))))))))
(br 174
(br 112
(br 153
(pk 1 0 0x35)
(br 137
(pk 9 34 0x1679aeb7ba544b9c292da5dc672f2750821eb2d5da91e23c7dd6d247dc1766bdc9c179256471ee9779f82bf2f9830e0855f72298c9048e65975313fcf72feb59bb52d48f17ec8761b11f273694e573e0bfdc91239a933ad885e9f708d919022f6b2a3497b27247dcf78723a855b466934aafd4cccb3fb0d3f7591796a6677959eeb6350cd9de6a169c67a30424737b6c138db2e534f96a6631c25fdfee831922274c65adc4ebbf69d5afb7991d42ae5f9bea90e09cb3b30e3570bbf2b99cd6a14a19ace525c5f1385ecb648e4c796a54712cafc8e956965a6ba2929d0bc667a1787432eb4fa847abb898a14a3d3cf34cd2422fde66cb8a2a5fe9e6bf4848e5b1c482a37da887121c5e0403de7ba862d25e877224a25531cc229a329565709982e9f570f74e65199d13e663d29bcd466d8e86a97b510e66a3478186e18d8f333872e6b0cc9d255f20b2d591a4fac5ce1bf09c7135ac54fa491ebf2880abe98cb9ecfd665384fc51e08e5c565a5132d25946a2b670bc62e2afccd0e354f904579aa2b4efbf7e3)
(pk 9 36 0x36bed54b53e8e402770b9291f2b489ce3cd895fc827a1d67b94b5368d48f2882a1c3d2f0ba6c777f4df640e75ad896fc5638a6e537995c74ff05c6591e6d49f8a4c48ce5625ca513ce5c4b6e14b078e6f4db2944da126b15a0841b709bb8b671056049136df8fb7fd53289ecde46a04e1207e6c557abd8e2fa04adcae034bafcd6a28756789e3e7fbc97897cae3a984eca62496d69922d26b34e5ed05e7c738e77304d4e9c569593db18be33d081b4bd6408e24abf693d3306a7b9af7006c69bb4afc6dbd70a1c125ecded87a01b5c99e0199691265b9f807ca6cc7f1c26a0d827f289e87ab6bd02d4ae18bd4560a8da77d84a385c3d496085cba84db47586604db3d69d469b255b9dc759eae426d252b2f3df64a47a11d66d809e9d728aca657798e922f7e3)))
(br 118
(pk 8 27 0x79ed8acd38acbc74ede9027b77ab2e3c7676f2a8c26532d85cfa072b9fe33e1915aafe6f29d5a70fbcd2d67590ea72e2ba18ae261384c8eca2e1d9adc2972d99c2ed291031b291ec1338828a94e19f0bbdf613f716d542e04b294b369a1c3cb2113fd2742ba389c91a15f84b0f7a3fc0db696a8f9fcff0bbb4ce66c9b4e36e513ac964e83b46260c4613318bde518797ff65f160ef6d4adc7771d61)
(br 160
(pk 8 30 0x1d6354da5d96b85220f3b765ff99e925303addc6571d96cd6473fc1ef0e95eb69568bd9a1733064bbfbb2d2d541a421355eb33427f7e32422e71d14cd4a0a9c73e6935097ad45ed02a57de25799bc265b0b82a2f15bdd04f769a310426b2ca47254a9d3dccd4b7e29a1d1f5dc6a4766bb5d600f5f79deaeaa1e15fcc1e3bf7162450fa20ce1e9513b4d9bdb4dd36cf616b8f378ed7ef72396ca657719fe2f6d0ea91dd61)
(br 166
(pk 8 34 0x1d0f71d461c4ca747f89439b6eb76ec64a76f340df1cf45bac8ad1f7b86fac79b85a4943fe451a14dc72d32450e6b1d68f1ac22bc58ca750ea2b7d5aa63494c3ac5bf6345b8de5c7584ca7a38e7b6e798f5db4594c3d0447ffd126cf65d51f3e81c2e92c1acb2627509b4aeaaf7359bc7588e53768bb6b0a2da64894c56ce3af8d0e76c49e61ee16b3792badc748b9f3e99ca4565371d61ef)
(pk 9 41 0x1282e3b5ecfa1b76ac5ee034de52440b9ee95f87b9a9f47d7a951c95d37438ac74ff06d12ff0ea75935ecd327148bbacb6951b58922677b9ac771e6ff25e3d8d4265ed8bfec71cf5d692df0f40abf6e096d04d09fdee03cacd0969ed90f4cc910f6f411cf6dc710bbdc0ecd015b4a86d3d2f04d51427ab2770efc2bf47d3e8769078e9fe7d9f4e3e54d9c75b2190e99b338f7b01d6e772f606eaab20c996d2cef70bd8c3389369ef650fdbf21e81eb11c7ed6160f96c72950db04667588eeb2daca429524477b7188b83fc87a969e784199e9fdc238bb4db79cd80c5536b8e130bac9e9292d48471079b6129519f7a6e1ee90f67dee3b950e5715a3fc634f6f45612cccb3e3a0aafda707d82a34ab4b4ccebd5847a6db7c66a1188e95d82a30f8b0099ee5691d68826e392d4840e95698c760a3e9f43b48eed11d79cd997b6b0affc9bc59f6d163d19b4561ef116f2e1b30f146e105496a550e9bb053e6d92a6c3def01a3e3b95a6dc76fcd50756efa76c5ec64595916ae2dc6d635b22d94a4fe6f2dadc063b64c8ee3a8425ff8308bb379f32932d8dc22b4a86d7a33778bc7771d6ed11d53)))))
(br 194
(br 54
(br 118
(pk 7 25 0xfbaa52619452ebd1990ccecd23f6c5e6781cb6532b954ff1aafdde0d392d89e5e1704eda5b5e8d5247216ccd15f72fe5cbf4b8d74955e4e1f70f3862097b53a789eb5508bd7e174c67f6f86a1eef5725dde4f5f89d66b47f8af5a962da23bb8eb758563)
(pk 9 31 0x70f98bf776d610cd29e44956dcb36f4d9e6f3de3fe848bdf1df16e3bb7d651accac70c5a99f6ae1fecb29b5ec671cc351beca20aa136c8c96d54ad2a670938e5e7a5060d552dadcce970238fe6fb126b4ad8c9b09f72cdbdc6e143bb65310e2f2714377042142ea4c9efc156b9b6aa565770cc42daa9e8d7757ccc28c61779669a418eae5e31fc34b99b4e0a8aea2063aa39f7348bc276d591ca83790b82a142f013f70cccacc5968e42d5dcbf97022b92b357e2f19b6d4ac6735bb54a8515f488f47e315d434511f2b4a8eb65979e867c3163ba7961739db5874418e4595abaeecd15dbc04142e9b0189cba8dd68917db06895bb7c7fd8c1bc712f9584a66a097968f8bcc5c207c3cd777ab5e62f571ac1e77f19c8aeecde19fcbfe7751d4ae2cbf2bbfc4f94ddf176572034d94868bf0377f6cb224ede886a874fa6df652275f9ad827382a54565b29b8cae7f8bdb47733d6eb1ac3fd))
(br 24
(br 118
(pk 7 27 0xf2f2d38123c1539d6410ac54928d53b73e67a5c0e132d94dbe573857e2786d92f67cbf2c713c1ee294cc4de16829eea713e90ec9e1ae9cb44724f936d7e4f20c7ca1672cbc8cd1ed7e9f7094ffa70a505c4fbf17edf70c266f877783ecd683564bdcb5ce0b7e42fc26769cff067e53cbe2da2b71ddc758563)
(br 112
(pk 8 29 0x5e2b7fbff5cbd2e12bbbc975064fafb5145c958c469b42bb144e6b717cc7a31331a898dfe47a8a2738ea7d295b197eb737bfa3572c05e6575cf0f5287a8ecd7b88eb925199a6c7db057db11fbf595ba5de52af7064549d8d9c335315f8c0f6fcacfe8e4ce33eb8ad319bc332b9be3e289e97a5447ccdfd7f9fd472eebf1a254cdfd4a37944d420fb80c6a77eaacd15a3ef26f878b1dce7)
(pk 9 33 0x59849c7ee76e6c1e9fe73b5fed1f6930d8099de6df1dedc28d9897b61e2c3bed20f7ecafbcb0e880f479b6a16f8ebc880adce71ddc768ab88b4dadce96ccc73b44741ee3bb633b183e2c8fc90d3fdbe52bd5c91c26a1798eee3a548bef76c7ab0afcedac23d1259035bb449517587b196368ac2585a3c28745b2c2d9ebb6b0867164597d999c7f81f16edac238ccc487b6e59d1344d603f1cce436b85cb6edac3633b65b03e2f858f9063db127f28c5ddae38c6c6033b7ee0caa83504ed8e959db4a797f96dbe5771ac238ff7768289532af160db71e62fbcd40f06f97799e9b99c375a4edcdbbcce5274edcf8bc8ee32d8ac95098adde20b5dde1f16349d7f82f8b15abadc7758563fe83cd6c3bdcdb1d77929db452d99c738ede96ae1c59162eb92917b49172a03098eed11abed6353)))
(br 64
(br 189
(pk 6 22 0x92b1a8cd2a693a7dd8ca43bc7039f4e3d92f6ad7fadce386cf43d5b0dab3db1d9b9a2a659aae31fdd2eb1a98889faf41e71b2d29c3a7c563d8b1dd61)
(br 69
(pk 7 31 0x13c5fdb0d23ddc18ca1fb3b64ecd4bbc9fc2676c2606b33b61eed1a7b7de597f9a36eb90d78e3fc414f3d3b65f0ead88faa1d5338eaee33bcf3fd2c97c53bf6b88e6a04e6656bb84c04a6d3bc8c370aeb04fde6a36b9b64ff7a85546a4b97c6fa291e9e65a1376aa93578b1dd61)
(pk 9 30 0x1ac5c2033db120aac67d159a9ce95693b7e45e39e5b2995c36317faddc605cfe5ab4ea3556921c5f7e66ed1d14e670986bacac2f9aa84e129f185fef2fd5cf21f1619d3c4e3368adc066da1d469f17bcf1c775848f9169e7a4fa1cdb055a4b60f3fc7a57298afeceda2d610be24d3abadc8b4f7d8ae075fadc06fb586c645bb6b195df61e76d164e45a99db2785f160f091ddc77dade8a3683c6ad7ef22ca63a3327a50e8a7254b8be2ccf71e8c2f1a4ce2c7771d615bf91a62d6eb187e6f4d80c2527e137d90c1e7b661981a1e9f022f694b84a1f16e312a98ac1206458ebfccf22d5d6e349a44d6035bb8cdb19e8a6ca47758563fe9e4b34f0ebc70cd2ae14fb49b4f43dfb39c368afb7fd1fdede88be76ced95beeac2d8abff2d836c83d630dacccf58a0a82139d6f54e3abb8ca65dc30dd3c4f6f07efd425b49f90ddaeb1fe97385b4be5fab8f4e1e30781e5e1ef78471b738948ead2bb87fb163bac3c5)))
(br 74
(br 189
(pk 6 24 0x7b6673cee3c0e5b29b7f4e5ff233250e7bc7542672ce93fa2e0795c58df7e0301fdb01b49f4cedf719acdeb224eddc9dbd14d94adc7a3b856f3c75843ef939cce36cd4a763)
(br 69
(pk 7 27 0x1ac5ce3a8e8fa6ee1079170e2b7f5db3b62e035b8019af6c14562466c595cb647973c2542adf71651c04cee2ffa6223f08d42e035b84bb7a4ef790b71674a73b5f8cdc2e347ccfee2b0d0b80d6e124776cbcf27ab93b7f679cd9a56744771667a517cf1d612ccb3623576ccf6334eeb30d7756adcae45f79a71ab937bdde6030b8ffa6c6afb09ac6d153)
(pk 9 31 0x38d6e77d936de6689d22d9da4b61f82bb415078cd4603e2c333d22fb5a2b0bb7e48b2b0f56115fd8f316a634accdb79beca6c44d89356bd8c0ec596aa177ebb7de451f5143f29bacff0119add64063bbed6371da212ae4583b8b0f01a6c66d1092b967b6e13686a348e7f91656523b99eb0ac7fd05c8bf728d9a0844c13977da6dde11e2d4ccf36ab47bd1ab91694063bb8ed119adc2403db585632f98853b3692217f855aef0d94ce73c8d5e83697abc3c5a3e1c8374acb8ccf055ca3e636637bfa45bfd3653592b02b3b166f6c728d1e0ab933a3eeb5691936c323362d2904079b7fa6f17d628cd7eeb15f6c15f6c4bec7ab7688eee3ac235ecce729d8f8a0ada5de1e970eb2d3f91c5677f096a479b6175fb7c666fd685fa1258b3bcf43d9b018ed8bd0e6ffe8be759a81ccf2579b7c7a33123ae2c7aed19f18eee385ed3a2b0916fe8bd366f11dfd7f9fd7757086a560c9ce02b21fa8a51eb848eed171df6b957067162fbfa1fae4747fde69b2915bec6a131dda2a62cc4b44126ab0a6eed8bce73394ec671d6339c561efd99ca6352b8be3bdbdff)))
(br 34
(br 189
(pk 7 28 0x2b7cf4269b38e599db196d54de71d4922e13ced14a81f37122e717dfd13cd4e3e687b7a2ff4ac7db3b70ee32981b8732c533fecdde6739d1eda5fd1a8ace34f2cb6c97eb1b67c752a3d8b1dd61)
(br 135
(pk 0 0 0x0)
(br 163
(pk 2 1 0x2b3d)
(br 204
(pk 8 30 0x1ee6653e1694aa849527eed5fe6588753792f83c4f7bff45373bbc722385f23bfa1bc24a0aafd2a4f3a590bee1330537bcc4e3977a7c1f67166b83df6febc8ea3d663a7f7f53c269b9f4ce6d0d9891634cb438bd5a417d958741e29b3db2cb6c15c59e86d6739d9af3178f564499e0793c82bf508be27cf9287f33019441eef208bd4cdb22ce916e71ff5c87eb2fb570db16d2438ea79d6ae45a98db3e778ebdca65380d2b543a8539cfe95af4471a29b2ddab31e904253652b97df188f6e1e81ea7dbbb57b83eb22707959967f9bc95ae2fbccb657e39dbd11666776c369e73badee95078323d36da275b8e5f63)
(br 69
(pk 9 31 0xed899a46821054e719a8abb8ad7a2f4f8bf66a7bc89e75420f3c97c4f9f8b1e462ddef2330fda77580df6135407b49b62c8ead31effcdeb922e5536175522ef5a75dcd37e9f43bed6c17e2d0e3a77f901a6d2ab37d84b477c27c5a7c6a12a117c3f6f85ec47406b2fb571d716f27ab7034f44f13c9c3665acc6af2a18b2abf9e4be1245ab8b3694ac580d9a71ec426df5684fb89e3d0f65463a5fd2b81e3e7f474d28736af59a5f2bbbc7fc3f5dc2efb1780d6e3d097ba387b726f68bfc722f93cd9f1cd121fcbb61d1abc8add77064ced29e3fdcef70eef9e5db951e9b763164daed2bbae2d777b89c563522dee3febbc38cb62dce45de8bc3fcd25f4ac5baccb1abfab97d8d0780c26b768ac6a6459d669cebd43a799bc2278d2ba7c2b79692d83d7b7e13e2e548b4398996956684dfd533e85c0623d9af74722fb5ff98f22c26ed23c2e7d2dbcc3f31e5380de6a916f27a279aadc2536b97db45c7e3)
(pk 9 23 0x1edbf686d7e2c9ebfcdeaaf3244599d1ffe76338e6a1eb685e6de896e7feb89ece2fbfa091d58c560ececb9636d86b9a3317f6c179e8d56cd70fcdb6fabb8ca669ca64f0d31ed3d777591ed399647bfe99844ffc9ce5dd1ece7df3c9e9fd3a6d8ae0b4ad54b5514176f32c4e6d8569ffea840a9ab7ce7287c8943efc9f286fc6afea8a5f1e7047a2b47c1ebd599785f0bf2e5337bfaef1fee337e3a1a739d72a7f50e5e599e8d6cc587f9e8aa7a660f59bb5a216d896e1b4f03d96df59a547a6dd8c8f9a8b74fd717dfd0697f632a8ad6312d17597733344bd9bdb2cc67694f577194c66bdc0aa3cde6d4c8214ba783e2f8f41e07da7e59ce2b83fbc7f8ac15555df7c5fb9dc675843e453054e9da2397dd69f0be0fd2ef1fea66db7c94252fb5e1ced951ed98b30b))))))
(br 189
(pk 7 26 0xada7b69923ac9f4a4ff71d2a139384cde673aedb440673bddd66d83ec68717bdbcd00ea96cf3be531665611ecc3929b6391d37d65ee4f1d47f049bfa958b00b8f6e45bfbc676fecb1b48296d542b05272936ac9e7339bd16e33d1dd61)
(br 204
(pk 8 34 0x59369ad2e48bff13b853732c14a52ad209870accf6309b9d5ff66679f47f97937a276f3469ed8561ff6738c3093d068f6dc6583c0af49e82ab27fa787bde6d9bda20fb5c4f1325e38abdb2f96e3d5b0f78ca6573aceb0afdd2a17551d7199bb53f9bd27e4799c8e0ad3f841f1789e5bf2ef34bff47c76e1378320fbbc5ffd255289f4229afd4293f7791e3a2f5706dce5f9e9e43c3697ac99dcb47d3e17c38743d7a15ffba4e7156c95d1c4fbf34d089f5a4a5f8b1dd61)
(br 69
(pk 9 32 0x4f3d0b2669e5513ce97c6f132a8d5dccd0a7f07c581e2f81c7a2e1d6fbc8d59a170ceb4ff09a9817d0433eb8b0799d720d8d690b52a1322dfc8b0adf56fb82b4f70a5532ed85cfe137fe679b437fa9b0ac2b0a247f818b3dbd10481ccf5c9db1ad933a8da2f76faee9b298f4b60f36ec61fe3db2e3c1e67052dae53668a448fb70362c912791e2f5b80bec06b2b1ab819c594e9e1339dc23d0d23c2effd36aab72bae4c780c25a3c634c588b3a86d66ef518be3a465a75b9ce7fa78d5db19b170e1de3ae5a795c1f69d5a0f8b794dadc5f0afb6b2fe979173e179e9177a15e2d775fbec74ff5bb7c1e6d8bd4c20fa9ae5c2d1278b17c74be66623538e1ce3feab48bdf7daee3fe1fb343bde1735d5c060f0b47a1edc8bd6e12f74db45db473ec0cd8c6a2fb5f8e159dd61)
(pk 9 37 0x6daed1790e39dd7079b7630f4bc3ad7b30ff3dcd0454421fe7bf69b99c5f7f4f212d23358da2bd3ee1cf39a2fed9c7138db3d5b0cfc75713d4dc63bac2017191579439e4d2e14f0ec8f8b4ac2b6f0ad9a5a85c8e6f558721f8ccce76f9fc1e13ce9a9b63dd3c75d6132389d5ad3af546a17792b7cdb39d3ecb55c17ab92bcbbd27e19959ce17b6c1ffd15a3697aa999ce470cefd4213252ff7c0a8d0be4fcdb584741e5f8b3b6b0adc7a0f6f83d3376d614596fdfe4df76cac3d15fd9dedf7f456336f3c8bc56e31383c6aefb32c26f7971a856ed260f1a9d3b6585db35d1518954c7f62dd64a12031dda2e3bec56ae4a8662566676bbb63d2b83ca66d9db35b1875d662bda3e61b99a64dab21b59a54e39ad8d0e375f69738fe5cb05462d77f83bdb413b7de76e849433b71c717af52ac991cda1a273358cf4e3abb8ca6a3015d750acc191e8e95e2c3d3b9ce9e07c8b572539dbe45815b26d72fac0a89916873fc3f66bee7c459df2032c8bcdb2e678d3c5878cd6e123bb45c722fb6b0ac65f30b)))))))))
(br 204
(br 64
(pk 9 31 0xf3de1fe7ab6a107b5c75549f07c580c09f3db1367ad737ac8482fdb4122fad6105ed27a5b4ab84de870f5fe738eaabac77b704ddbd109b507e6653d1df21d688bdfe6f38eb619f69b601d539c3d76d2a3a3fe4a642679b219ad88faab0b44e70201170cfac1f6303ddb458f42406a32b22d9572414db04a5a498d47631ddc75703b941f165737916ff178ad0e3bb8eb7689b61320ac6a60774869ad24daa0d7733867dedfbb63bb2adda25eda26d0df90689d6e67149aee3bd9806f26776ea8859a2cfe63fd4c632b636697a25c65ec951b0d23e952bd992b42670764ff2c585ca64da14497be4ed4ee77a848213795e99d36d7619282dcd38d6cca1b7f5f89ccb16951c7337f96f633d39d3c769fa78b5091604ce45e5a3fead36d7ef20f5ca6ca48bd2cd1883cbcb22f3a2b090ada475c21397f6ced81b447771d6eb0ac65f0b2338d9968affb61d45f66b4aca7c152476278b709166739e34c59a59d1cd1b90762d6cd2ff11673e1c77a859afb71a5c49b69b2199e271dda2f35f8be472d9fe4a5742c4595d721a5d582a12da6c061395c23645b9ca56eb0ac7fd)
(br 74
(pk 9 43 0xfed9640b04cb1d8ad375c89ca45e875dd25a407db39ffa2c996975cb8566bd43f6cef2b4848e4a24fe093304fdcf72f9db9b76afc927ae33b6c33e9bccbc71dcff0f466b601f99dbd13285e7969fef79bc1ace97bbcbe17d1cefcd79867ef0e97c3c0f4797ae1870c5fb386cd7e19d699a94793b42779ec5ac2598ca7a31c4fe564363bb45d62fdb869e2f848bd2316703dfeb20238f8bbd39d42bf598e9299eb747c7771da2124157116d6d28725569bda20f2b8ad8b2facccf5ba3e3fe529b099054c5981fb7019fe53b441e0d5909b44ceb09addb2de97985ee39e85fd7e462673586cbdd3af347c1e2b43b49b4e9b9ba317580fdd1261d571462d9acfff2d8e893055d6c50e9b8ea51323d47c5fe5771d5826b0c5f749fe1b15a1d372bdecf219299cf63)
(br 44
(br 118
(pk 6 26 0x385422f7911f489143a7af433d389f5a43c908f7a1e07ca226594a2d85cff3b169b6684957b676d0e677785c265b3e94cae1a2f2b3b6a5a23bb8eb758d61)
(br 116
(pk 6 28 0xedaccd5a4abd13c59173e2b76a3fed8e5241166cec67399e3fedd0e279dc339b668bc9be3937a245f7becdb)
(br 112
(pk 8 32 0xef6c4e3b9fee384cb6d15992adcae296947cbaa5521339c709ce9dce813e9c7679b048d6c74a86284ac9b4192d548056ccb332ffac15693feb25ee6e2bbce6d33bb665a547765185b45281f8ff9da0c92e184ac529d32514ba6d2109acc9f936d37709d674e70fdc97792fd9d6e4dc9d32cfc2e1259155c3f368ad41d69666d35922edb8eca59cdc27d8e3b869372eaa43613b4a6e67bd13656cbd7b187fed89c773fdc70996da257885de2af6e841dedafd0e7fb8e90a8c36fe92a85a2b72bfd8e204f6f35c618e08f338f9acc78b436a1051ac9ca1e3c94de69febbc6f1a254ce1e2c06f8e5265b31fec604a215df80ce3f185676cfd93057c769094db0c333b9677a47166bd02da58dfe3fc9c1df2d538d7eb60d8b3b565a54f402e7)
(pk 8 38 0x3b671bfacd7a7a61a5572ad64c91239adee034b84c1e36f6d24e7f21ec844e65b2eb5f826ca27015eda8d0ed2926031d7db7d89e85ee0443a87b661ddd36590c99e76cac1bbf1991ce771ff4369ebb6eb7f57fae6f166f2d227019ef1c32cf41e771e4f5fe71adb44ef7191dfd1b4bda5460cfbf29f68f37afcbd0f1ea855a4b160acf4313d6d09b481fdb3b625d66f590341e3748e62e139cb67fb35c743fd3fbee3bb8ed1415843ab8e32a4f918f5bfc3a8f1dce72b744f3db4a9e4f4261758427e6c3aff3ebafc996d382a1f9ce24d354051b585a2aa8935fab7dcbf5b379b64a0fb183d0f554b614772523d214f8ce7f9f4bd4a8dd8da7c96a31eb3cd92cc4c2fd10f7ec560f1e4f7bdfd39edc258b0bfbc24db011d1ddc7689056357))))
(br 34
(br 160
(pk 7 31 0xd2e1384bc56d61d8f91f16697f80d36085e98bef22e7ccf1169e034ddf869ccdaf165f0cef78b0f22d2ae44fc5c39b4a43542123bb4407d517a4a5cbfd2874581f95a3db22dceb758563)
(br 112
(pk 8 41 0x194f56ccd9529d1f56bcd7b23a6e1af2b305333fd3ea125338f5a46dca3905a95bf1d49f92fdaa422874a7cd687278b0289067165f05627b6329e8ebadc28776dfc870976dbc0d9e89edcd70ce95318b331ff56a7cd23880cde0854cd7fb35f4e5c6424122cbe0b89853c5df90f54db091d23e9542b2b7295eab8d27a2717cde02afe26f32996d64afc707ab6776885ff1de443f69359a4274d2ff04259e55c41572cbfbd18ca874ee5368833a529946eebf09b77bd8ce7)
(pk 8 28 0xb67a0f59b8e4ab2bdd688e209f6c3a57cbe5a85f1fa7d5a87508f4962c1536c26fc9e85f798b71ddb2cc4da3ae0762c7be7bc16f94f7cb8e12b2d13cb2aefdb5eea0bc9e9299e0a8ca7a7524da12d2f222a9ee9d657e2717cde650f5feef39d0e9f0bf7f162dcf78ed10bd97b7f617c8bb33122cec8e9b56ac8481fdb1db3a8204517f4eb70e869b52ebf3fc242e272d80d366f69cdb199e9dba12b1a78b19f99db0ce2dde2b5bf5823e1ff673a7dc2ad0b8cc71778327dd08e92c58eee3b44fa4175ab823c39a4ec58478bfb79a548bbf0be947ff5b8c1d8bca45879a435c22f39d9565c6e3ccfb336c263bb8ed15b9054d6104adc9b7f876fc3bdaaa598b9ce5c8d1043257c7e07fdcb66f0192aee0ab4e6d95c056cc3ca763)))
(pk 9 41 0xfaf3495c8979a49040ddc64753e91f8c9433aa4dad9fd822f7d9e80c3d0f1327a9b7980d9673a5def94ff1fe024e6f76badfd17c17b390e14eb275eb485c9e61b35629452e92cbdb00ffe8afb7640d43a7b35da174aaf417effdc2f9785fef3df28694f3332d94b60fbedae93f5eaccac054f7f5da27255091fc633afdce79279c99414f47f92bfa17fdc3e2c34a54cb55337dbcbccfb17d299cad73c58943cdb1ddc720a9b440bf8e158d3d2d89d6554fe6f299ceed75bfa2f8eed1b709729d55e69e378b89df6877f5a717c5916febec6e98996b33f80d2e8e39e73af5da0f82799afc8a94e971ffee21bc5a6ca45e02032f8d77f62cb37f87a84db08f1638a57bc79bfb16940ac5e2d660c627597d9fe9b3e80afc06f7ad1dda2e3904255d6113ca67f8696d2e0f8f41579a832cdaf6eaa17584ae00d3ca64175b4e00d3cff87e3307c1865c53f70913cf4088fa339dda6d8043c5f63)))))
(br 74
(br 234
(br 160
(pk 6 34 0xd3db70a6e67b5dcb32c4886959a528a11ace76c1e3676e5cede891ca45e2c86c3eb4d676e1cd16f30cc781d7e3b9fe5b29b8cae338d7a496b8f708360e4a6947329aa1e2ce758563)
(pk 9 33 0x5f3b617e2c7ac4ed59670a163b68b623d33d1922c7a639da978bf165d5dabac5f8b2162737f092a848bef33d7ef33bc5d6e12edc385f05f62cbc231c31f2a1375e71ecedac23ab7459bd47be22d8fd8333d8f8ca6789d8a1c973699eebe5de859c3c58cb3d71d6c8b67197b73705f2cc5ff71789ccf16b733c751f4dc7771c7b8245ac2e71962d61095b99e2f07961e384ff63dd204f6ced9d7d9df16779e958b3db587442845f166599c565f22c8b28cbe124b0e3a43998e2676fb8fb31ffa4cf59015b9ce3bb8ed14dd1f5710ecb6977accad2f8cb73a6e17cac43c5f9b8f33d6e8f8eed171c7fca536a672c1d7fac81b80c3fd88f7c8984b766fb1fef31f1dc62e3b2ac9ac34dd328ef126791c762fa07bd97ba206a9873c91f3bb8ed179b38b34d94b11b19eca3b3717b7b1ea1cb7d676cac5e5339ec637e2dde9b3bfac066fb48ac4b8d61075bcf43d15b2db8b8c58e2df1d71da212ae1d13bdd6139d652571689aeed0909b8eb2bd9b01addcb43baec66959244a595d6ad47d0ee13df7d729b0189dc7718497e7a655fd8c9bd15843d3284d8cb6f7778be8745bfc7d1e8b9eff70b35c6e5b48bed11c5be87b722d9fc89b415335))
(br 214
(pk 9 31 0x2c6b765d20a4b56e32e3e2722f050eb1f936cd243c5bb51c99c154dbb6e3ac2b7d738e7a0f7c8e9feb1ef842f4b115b16a610597426976d61d1116b0e93ffacb09dc76c7a03f2fb0f6dc4e6f688c718d8cae0f2f0a716e732916b69b01bad0e0f299daeb3fdc7d26f6895c5233d6b069b19bdc7d3a71f486a24c60d89bad3b7c63f60c95cff29d8ef40d8b31095bb4eb94d948bcff1ddc713b45db584033d37f088b650fc7771da287f267adc063fecd4d8e2d39a3db584d7b194d426d8d82e4d9d2558424a1c1961d13781d3d13b72d916df1d24572d171c7fca5368fb4e45f5ab892c4ae1d2be956832b701b968775d8c1eb158dee0f96da271f4a847170a1c728b587c9254cd40ee1d94da142f2733c8f4ba6c7771cff1c4fe36f6cb33d039bcb3b768ac2120f2b8cfbc7d1abeccf358ee1b368cc5ee303b44e71d84a4b84cb608db46392f58b8eb0cdc07c58d542471dd36123d5bb8eb181fdb1dbd775b2c8b5319958333de8d0f16bf33d2416cbe2dde3fe67296680c2e1e56a99c20e459d1ddc768adc25a71580457db585632f8d2ad4899e8fbff179fe037089da74da8425a232ccfdb3b6da5232f6c68eeb0ac7fd)
(br 224
(pk 9 34 0x3b6bf71c773fdf69096ddbae77c5ac2035b9de7a4adf02d184d9b44664591777011ee662e0c91c3d7d0b71c8c3be0cc6308b33cace71adc9c3d5857a87e390fe632c5867db1e83cbc3a267f8663d5b0f5617787b6e7fc3d5851522c7ab0bf90e458530b16e7a6fc5ac3da76cedd90be2d6e03584b09dc62b0f1c2f43c7c3aff512c3a3e415bb63d5875c03a370b78b315c5ab8f3b376967c6033fcde5722f7dde670badccf5c8eed11ff4dd1f71d36522b5306c1e5b5cb046672d0496832f343d8c65b9c0e62d5d9af709142825733a6ce9b65147e0a8c507c04a3df304c72d874593bae4894ae4cee380c9b3d6c722d287b6e12edb4589bea458f9aeb78779ac6ef0f4ed8b58414b76897a76c7e45bf7916747a1248bb6564dbc8f56111746ef575b876c7830495dbee39db415866e1d533503303e1f4e3a35253394dc2113fad0fd7ea177c584add6158cbfc3e46cc79bc15371ba59a30e9a996e4e12730c1f33d2ebf4903b450e2f1591c773fcb6e32b88e67658b32a9949ceb0ac7fd)
(pk 9 37 0x14c45d0827162776f79168f61f8ffa99df5a478d836824a14e2ce7659177e0ff2034dadc248b5737948eed147c458d8cba1edb8eb0893aedf09bb6caf319bdc5260c8e8dd43d8c56348afecf419c5b4bac95a2bf01adc241e0d8ed8c63db16cdd22d4c410c9db8f8f6f4623d17c499db9b84bae07497b8ee07c59efdb5841aedb715c0c2bdf091e462fbc121a65b4b85c68b66905dac14d827bcf4661db3af3d5a8f631c5d36395ddda3b96c338b1eac6075f8770322dcee3ac234a383c471b58c4963585f43d696f86edc3d47d0ed2f7778e8bc72cd45bffc866b76f8e99ee3d1f77ac6a7665f82f6d1ca8c31c1c3431d2858a6a3795fb638e97117b334eb966942f14ecef43b43168f84add6158cbe3486f6d0e31cff71de4fab7006c5a73ce526f2dbdc6d5c66c7576d94630e1b40c6d8cede69a66ee11c8adc6b088599605e381729c7d231d8ecd37af4f28fd98cb6e9be30b9956d42b09e95c476517d7aad69177efdf378f5615f8268770bac56f31d6f9286d7a73abc58754cd40928ecf6ced95b96577191c94a65b1dcff39dc21998a8c560f1d1a92b5d250f16b0ac7fd))))
(br 214
(br 64
(pk 9 37 0x14c57ef8b76d613cd8c7399d161e6b989e9b622c7a6d03ac25b70dd8b4b44e7a14f98f5693f6e374ff5cbac0b1fca07609ac9118ebf13a6e2462c5e05e12ff4aa9bd0eed916744592d1ab97ab353024f78ed12f40d3abb6d151749b47a0bd98ae3a075baabb6b92440dc6eb05664e53b19ce9e22c17c58b9194d869170eb93fd957a09d44178b3d0f78e1edb87adb3faa9c6ae09ed9556e0d7fd8d3c9b609b5a71dd1f6576d16b73a5322feced8487875afda562fcf43d9b459bddb07d541eef3bc0a7a248bed1952a420c81b3df2127383eaaefb768ac2459db42ad091ff5fadce707929fed3a6ca49113b8ed15c80ab8aad3af63264137f9c38b0ad16153b68b485daba8cfec64e27bb7a245f184fc74fac245b9d6e748c6a66a76dde76c489cf25ea34f8db36870181d7ee35b94caeeb2d91c367f876696717923164fb9ca47758d61fe8fe28aa327889f89e2d9692bed318ffab9db2ef267b34cb4eae47fab536cdbf69c56b4c59ce875c8bc155fa98f3161e07f6c4cf6c49c32b6880c7771d6eb0ac65f)
(br 54
(br 118
(pk 7 30 0xed9b4cf1381dd67d6696ca6972b9fe4fbacd2a34f9f3171e72d1c2efeab9c3a10afeee44f70251bace42f270be5ccffc9289eb333989ce875e91c96fccfdee23abaf494a3a1438bdfc976fafeb427db5de972d4cd0eaadf0b92af57ea6250f8b15b44063bb8eb758d61)
(pk 9 24 0x1b7b6ca079e7be2ced9c5a7584d263631f716565ba6c629fe4733a7c56795b01bbd660f3d0f56133b44deef58d0ee139c56b72bab7ac3d38c061295db58da29b0f7cbb5612c3ee791f961cd2c3be5702da10515aa82a0297669ce5b1ebcb7def166a45a9825b7aa255756b3425a715bddd6df17a6c1929bbd42db0b0e504d5f2a122c9ca1170f66ce35b378cfa2b1928627b6e537795cff15998a1ed8acb69b71adcae3b9feef68ac6b08e72b52b5c1f17fd2b8d178ad36926759b446a0307e03aaf709650cfb68736ddebf0ae2ff702f771ac4ecdf705db4a629f29ef2ead333fa2756b2f78c1335f8bdb64a1991f42f26b8b3f757216976680baddf27e0da2c5817c5b84cdae11e2d95c366651a45d082f8b2734ff50e4ad384a6d6eb92971da3c604a7ccb59bbc35f21731ecfd93cacd0e7accd2b0aefc7f93aa9775b068be2c69fad1cf4e74f))
(br 189
(pk 7 28 0x1f729d3d3147b0f6fcb67f89c3dbd0f78f0f59c1c9ea90f6e537245a4ded13acf71ea7949a26a5b13c0eff38ecb38efa011d66e6d39c0273e50ed99e4ef631c727cd17dfd438d679d269137f50e0f2958fb63dd3d3759a98ed72f19fd02c39d77a7f3783c5f298a75a15923a62d61)
(br 219
(pk 8 36 0x17c9ea5dcb32c3de386a4e15aaf6ce704fee7383e2c5b45b78c48b39d724889c067f9a839bfa2b09d62b0f7ca6ed2871dda26fb70664d9d5b9282a6762259ba1c57630e8e719c5ab8f316a613b49168e73a7ca434da3bb456e12a176d6158ffa1ee50930ce61244a48f35802dbe53d990f59ed3b2d47c4e7fbcf554ddc2d213299bdfd7bb96076889171ce38385ecb3597ab32726eda039a826e3867d7a21ae526ea6696707448f5ae57632c613db0e9a6dd5c159ef1a1cd2612d35fba3e671af486a84cc74947a878b2ddce9e45942d24ab96699d661abd72d55be537f4cce70be1c47ca06639f87ee9fc4efe8e6179f16871d7d80d5c70e2ccf139b406b95f842454a48b0f69c8f15a7c2fed84b447771d6eb0ac65f)
(br 69
(pk 8 32 0x632cd708334f6f509dd448d6c581b16fe06c5a3c8b36e506e2a1d89bff33c77878cd2e2f9bcfe9f4dbffed9db122474433035b80601dfe0f33c6b7ce74d95d95ee1dd10c7b7e43a311a6a2465d0f631b4768b5b9eaaafc4fd316331d3910b84d771ff66b1569d729b7fe6781c5e123d5b85fedb4406f7473c99a312b83cbc7a5de84a69f3f8e71b161edc87b6e9b689387a1899d8df6b3298be87e3847e2c8b391e978d46d4591f2bfa23e915ef4ca8fbfae70f78e1e89ee417c5c3b478c659cead7099dd6a119bdd4662f2b189c069b3781d6ed12bbfa2f9dd61)
(br 39
(pk 8 26 0x2f6c43f6fc8ff3d3de2d613b7a3a20736aa9bc06136f9283c33b1465db439feb08ad3765b1966d71edb9db0f6c61ef5a8c0e8b5843d13f19542ede585eeb1ef9a916a645ac23368f78d78b75b2d3fd723fed3a6c5ed171ca47758d5c258b0781fdb0936b8ce7198eeb758563fe87a4c887b3d2f2999b4e908eb966b7b81c4efe9bda21ae4ec423f4accd66d3305cad6e1d12a28ce7a1dca65aa3581d1f4a3752333706986e38a5fdec658cb19384a5cc317b2f6cd7349d577181501251d1ec59170e2573a78bf14ef7e1b48bc75d60f8b15bed9a45b2d536880c7771d6eb0ac65f)
(br 24
(pk 9 38 0x5bbddae9b3ab084b8d8a1dde1ddf1c9960233179ce670d43df65550adc250e0f6fc7b47da218c5b8d450501a6cde416899eb7286fddb5847b3e7da8ce26bac23dd38c41eb71aad88b33bb65f5856e3d079c2353aef1b1294525a7392adcbe876bb498cc361912815791fb6931c4638e50ee1078cda7518eb4d99f60f50917ae658be11fb63d4c81d160235df2b142338b5c922bd07ce70650ed747c6f988d47e45dfa1d4565a3fed33e9b2922cbc747771d6ed1011c5a7573eddb584cf0796c57fd28dae1ea5090edbbbcd3865616895dbe739db584b0f795d6e9b9f3fa666e86e7a092d8cbf05e33f75092b291d5a1777c58d4256e0d9e8eee3ac276f442f5b96c6ab3439ce0fb1f922d7760937d929f77e3fe2f5c83d6e3bb8ed1098d563533b60c4ee934b391e79c347d570ceb43b41949b4524e09b36502fa4bc171d2b18fbd8dc60ccbc158b2c63aef2f529956666fb3d22ddeb1a982f8b3fd7a3533dc7095bbb7461c61ce74f)
(pk 8 23 0x4dadca6ca743276d615ba8da5e75c1e5eb9cb0f596176df74222d055c353cebd8c5875c56572983dbe6df08feb31bf5c2e120f77bed4218f9eb3d0ecdc08a623fe85be0f39d945ee12c3e47a5365803d25b1ddd6536534d8c8b7395cb3e14a35ae49f63e5c2eb32f29bd63037688bce3a2d61d27f83bcfb4b847abf3789c5ed13fcc37374ae1d2b4dccc07b7e2d63873456e6f2b81f48751ea2b4ead1226b0d654a23e6e2f2cfdca43527b1bbcedd0b85c6063bacbd94de7b8d719989e2c59f911490bbd32cf50e73a78bf33139af0e2f07a8425a2ed948699e6d5b8eeb0ac7fd15a23f8608527eb1566f2973694257227e5365a0f1b4bc762c256eb0ac65f))))))))
(br 224
(br 54
(pk 9 34 0x4a4582f2709f8e0ccf5da8b38e0e45e08b5884e3d3759691617c95cdeb18f316bd09508323bb8e7d11fb70e76d162f1de540f12c5ac23bb8e3d0af16edac2b7078f41f19b07bcb0ef9165f6676d61d116716b0b9ceda2cac653d09336ba84ce885ee272518a61bcca6aa874a8b4de57033b3628fa84244c4eeac10fd1085cccf7d7515da86a84ac47cad9c70ccf28e42f3d8b1dc6e827b6d109125d7b18278b1ba45b15cb8f12c7c142e6f67e5d472672922cbccf0647771da21251f6c2fb1adc7acb39d3cb3035887b3ebdb1946d3ab45e3d6680b7e2cfbd150bcbfc3b64e0be58350bbc65efa3db04a62b37b478405ed91f4f835ce53792570808c5da4af2f7709b4ccb6598785c79def7abf329794743162b1ddc73eadd6158cbe0493fbfdb5fbb5a2c1159fef257718e227910ef96c152ee312834edc60aae69e1c9ff356b3497f706f099a2e1d9589f662ca4fae3ac20d3d0f34f1b6337d4cd4ed9de1e971999ebf30d829f3391c773fc1f2d8aca6e32b93e0a2465594ce77978ae2d6eb1ac3fd)
(br 189
(pk 7 23 0x45d85169ba1c067f2f7b5ca2db7afc87b259ca9e5166f43dae537251d4f8cb6663f0916f3543de3827b34dd2a9f291ff5c9bd6ebf1ddc7533fda227ef4ce9543d8c9b10fdb1e9fc0736d8c71ccd1d3dda0f7095966e738ddb45917942b489dbd10ed8ce70ea99a916956558563fe803db27ca716b0ac65f)
(br 219
(pk 8 29 0x5ef7a6d1f0b9f5e6b0acadc8b71ddabd6706416a7c77050981cb71b0bb8e873b756cc8b273fcb6586543d0dbcc4e76ef52ab34f0edac2a2b1b32de7dc74a8768dbc9fd122d5c87530c4e97a9e2f2dde59c1b0c9b61dd77694ec64394ddb9b831c33ed48f13aa95c6c952a9f43da6fc222c3a9ebb647ec6b21edb9af669eed2b2cdce1794c56b34f99c8be104f6c7771d6eb0ac65f22c8bb275c20a6db34696d941e7d5c94857db06a3d3e12093d3b687488c3e3b45610f5c7b72b9ce51add0e5bcfd8cc1533504f168718f6cfba315b8c8b57298cf3e529539d6eb0ac7fd)
(br 69
(pk 8 28 0x318b584671db18f41909d3e3b8f4578b07b7aff18dc9dbd14381bb1a84ae8b516548b1ea09630cc5c5c49a1263b0391cff20a557a3b832459e91636b9689170e538fa794609edcdc3318c5ac23d39e0bcef878b585469b0332b4f3d048187acb6e09f164f5438b4eae03f16a7662f7ecbda14aac6d117a6e2b0f16e3d22ce8494eef519e43c6c14ed939bcae9f68874af844f7db9c2728e1d3eb907adc25a23b80dc715997b6b0ac65f38e3cf6376d61164ed7b165866e4f94250a7f4f16e1159f5723d03ec6b08d133db591cf6358522533501e12ce875bb8d54ae472d8ee7f83e39e7795e2c3645a990b22dceb0ac7fd)
(br 24
(pk 8 31 0xe34dac2ed5f87b6e584e8487fc8f4d96d6eef3301ec5bc3a4aa61d2b0f64245afc7fd5da20799ec6797799eb743977b19619f3cbe916ff76a5b950ae6f8b32a3f3e3bb8e3fe7f0afb6bd519109e916a6d1077f3208cd2b631dbaace2b597915145cdb19b450ee30966a852a1df28b25231cf866d61265314e8c7a5194d3e3db30e8bc2f3d4aac682458f621629e27ecdce0d0ec5e1b16031ddc7585632f8123ab1bbfb6573fdc70e2b73d0f78d6113c1365aae7f2fcbe0b16585ce533504f16d743929173e9bae52a388acdad11dc3433ed90b0ae848b255327dce52b0ac7fd)
(pk 9 26 0x3cca97d167d768e795b2d3792bec3bd8c2be3b448b7f89cf27a76d635843b8b17f16ff3c89ecf831bd8b58e1c104eb11cf29b8d1099d16442bd993b77231c14a89f0e20fda6e72d37273741997d2a9b9791f0c961438be2b19e2c6c0bf3e7fa8c762d615b85f7e793d3b57e2f0db38745f5b958626779aa8ec584d3e2dc645dfa548abedde0cae55a1301a6c25db5856e159e9ae1e0443a553047ebc58befb3fd9694a6c7fd72b23bb8eaf6627e2d63738ed7c8dd0c5d72ea9f5b9b6ef1ef099ab187de39d0789e565bb39fd4276cec3d593fbceef34784ae658b1ae770e2b8f561e327dce76d614597dbef67d95421729669e74daa83d0e65455c212b73fdc75c85f09edac2279e8e5b1b18d0ea99a83745c8e0bf962c39f0e6543b5cd4eda164aad9fe338d9165e4ab9ca652b0ac7fd))))))
(br 160
(pk 6 24 0x671ba6d8e79bddb120f17a1d95af4279ef01929dbeb5bb8c8e572d86cff3acae9f27cbe75a53c878ae2c95738578b06474858d4367f9b4a4345e135bb454c7758563)
(br 166
(pk 7 28 0xd1edb043676e64d735d3f8ed2525b04dfe0f3753ce27ab966340d62c147ceab2755aca148a8fa79e7591e7d13aad655baee0f38ea61c7ce8a2786f6c5387b1832037b6d73e95d8d08b9edb3b845673b8d610e24f719b62fa5d9af2b08099b7e509d1b48f7a35e913e485f0f21dcf16139e6c66f76ac28b36c1ea1093d)
(br 178
(pk 8 26 0x3ed619f1e8710f158487b6e9b11794a41c62e1da4348b2b01198e8eee39f55c6b9d651dc6692edac2b701d8c45abd187a1edb8e994ff5857e8717d8cb70f0e8b88b3ab7ef09f258516e70e78b530aea2c591e4a2705dfe45cf84adccf3f86327d17bfcce1a0daa070fd6ec98fff2293b1bbdc78ee0ba3e38a2c25ded2cd4a8ee133d22e6e15f0813c59991694cd7f8eeca535b84b499fddf0e17791bab21a7a3894b045e9bb3491251d138c733bcca6576977f1ce74f15a27e9e2ce73fcbd299f1d668bcce53018eee3848ac8bedadcfab0ac65f)
(pk 9 30 0x5ba6ca6ef50824534da0bcc6619b46215bbbcd1a149f9164e2dac3c72214b43ab0a1676fb52f473d9c955846c16af4f589611e9dc1906716b1c38998fa6e33f1c773fca6bd0d718ab94940dc6eafcde1b160665be3459284cfa279f69c6eaf5633d22e541db1e88334ac5bb70e0f7289f418b75bb6d8e6f71da25526209db19959cb1a2c6cd13b8365737bb68b06d9cac6a4d95db106c6571dbd1127170e2f4e877b68b6922e7c8be35b8bab49e8bac3a6faec4458d90b5b84b4e523bb2b8e7f14316aed10cfb6bd8853c8b09ddb1645338b34db9b69bbbc1e538faf47a39efb4a978eda7b6387a14ea1790139169dd69f16b095c6c3d2707961d1e125f86ad60c594cfa7f90b117646c8bbf2b59c0fa0c87fb1d4db343bdb1590e24ed8194b447771c70c597add6158cbe2785f8b5852ae7))))))))))))))
(br 174
(br 99
(br 133
(br 137
(pk 0 0 0x0)
(br 131
(pk 8 36 0xef1e276e405d6ab7692d6085a0c7e588b9eb392f60aa8bfd3d6b42fd54f83fa5fe41b0c8725fef3ac2aa283fe5f3a5aa7db6492f6e4ac17fbced4760af753e884192e7c998cf6b9bd7332c0be746d982f1a9f7f4cb598af4c395eca87fc5ce2a93fba42fae85fdf034cc14db715375e808ae1ccd120725f2e61c865c95ab4bcda737a829752ad2778b4cb590b8494a69d6f24df319da4ba60bfa333e9758c842fa53cbb42638af49a46af)
(br 161
(br 135
(pk 0 0 0x0)
(br 158
(pk 6 20 0x17e1ac2df63a2f93c05ffb39f4157b1c90b46eb319ae53e1b15bfa641ac1f7019bd7aaf55)
(pk 9 35 0x568be4f0507dc90f8c90b020c664d9ca29f0f74dee1948deaa39053913e8d2e40df742d67b31e8dd9fb151933ad3ccfcabc31a27d68043c59cdc8de61d4317b2f80535bc0f17189963af362aceda27a931e2be06e4720c45f25379353e9b9d5c51c9963524500e4cc7bee8aa3637222ac2c9ed5ab962a0782799eea8e10c0f319279378dce181a555f025233e08318e181fd8af81379d1bc5db443ae5b5e652031999d9f8e7bf6383877fcfaaa4dc8c7d26e1ecfdbdf7c653e6706d418c87e2a4f4fe0becfa70d839f89f1b89efbdb1c67d288a0a1e737554abcac662b926fa5c52e9961be320657dedb7ff037bc7196f237d8a4be1ff4f3043ddad1b51c7332690ee0bf817f5386861b6fbbd8a97afeffdf63a994fdb8171193f86035edf6df778e809bd32af556ea3ca7cba36a8f6fb118be08452def3c9e5a86128adc04f3aab18e72af5254bba9ad62a5783a5f118953c9b3737509e9f388d5b80403540c17db5e63ae293473b1949748e996705dc37593fd704ef7d935fd11140ca4fbb1cad3ede80f019bdc30da1938873d9f04672161f0ea19f57ba6c8ffc6cc42d64d9f91d32bdb151c9e58a89bf58da88d937a866dedf5ec7382b9056c7f7)))
(br 165
(pk 5 16 0x37c04bac169809306453191affc2e6b1be39d29543b8ad32e86aeea4f35bfac8bd7aad)
(br 179
(pk 9 33 0x2a8d3379fd1b89c09115ee7d36d56c4d333f592819237dd4bf872ad1937ac65d3367ea9a7df334fa710e260ded6101f0c0710b5ca534df4bdefadd61d25cb3488ad3af03e2ea533b4e5fac7a657ef8040d66e1bde48da60e6b496aaf3f9b6eb28ac2b7494c85c5a2aabef14c85ddaaf6d2fc9cc18420df5ac2b15256e17f7d486f235146283eeb5585c7494feaf00fded2717b8477e169491156e01df43003ebcd37afc2e7f57aa8e9df8358fcc2ee0ac6317db2249f572d369c86f37698f79b6df269bceb035f8e84ac69f11adc4c70919273561232d214d47205f2762d2435ba7de6b32f0bfc867f6129bcdb1d43d94887de251708c06364f08c09838d54b38efaa6f60c86fb096901e6894be5cb49486159d36d449b3d9e64c81b4c17bf5ec8c9d71ec4391aea0bbcdded3d2778989fdabecb92f894a5a67c4f6706c27c542ce2ac2b2d295310a10fbda62fb8bc201a7d6e4f2c97c14ccb947b714c79499c67170d42d984ed25e1380627e7fabd)
(pk 8 28 0x67d2eb7263dc50eb824f7932cc40b7b35a55b4dd59ec2d0d6373fbdd930ba5f5b829f4d4992b24fb86abab457b70cc5e53e16e6a54742bbd10e4f669a91ba1adc159ed9c1e8e688d6c9a3372f7ec4f5914c3bdd931585a274ca57fa04e1638dbcf7d90d9a8dcc4ac9e6f1c80ca56ebd7967effc059333dc978ded32e9f45244533a6e775353fafef767e9964cdd56123b3d82b02173784de6f41665f2793b4c63a3764d9af34aa6e527d1c84da5fd39dcbc99cbcd16b07))))))
(br 135
(pk 0 0 0x0)
(br 153
(br 175
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 183
(pk 0 0 0x0)
(br 170
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 137
(br 168
(pk 6 23 0x29699a8e4baa34425319a24cc1bd81d95fe8d9d6d2c4d32e90ca6df09a289f4221b98a78ad63bffbda35a864b28d6330a35b2c9a4b)
(br 130
(pk 5 20 0x22ad6e44048c83e7f294928832ab09efa8c9a65a5a7d5e3acd09)
(br 94
(pk 2 1 0x314f)
(br 184
(pk 6 21 0x5599ddbfd5ecc7b48bda74a83bc12325149654aaffbb52275a18e471053ae8a5d7cfde0d827ef7244bacf675f6df)
(br 190
(pk 5 24 0xad4f66828c54903ae2d305564c5940b79a513d3eed219a92cba126f69c75bea1)
(br 196
(pk 6 19 0x4b4924564dee376a7c6b579daae55ecd59354f13f4e430964f6578ac9a9d0969fd627ccd4c1b2566fd84ad6fa690a06d3cbc33ff4feb5829745feedf)
(pk 9 32 0x153f6458e06e131d65af16931e173652a14c7ab1c0dc049a5dbea4725cc90389572eb47b65ae289533525b56a4d191426129325463bcdc57d84513cd5f39f3a19de19a7d3c11583022f5a561cfe94d968ea549169b2439cb58539375b35be3afb4dc0e43851cb4decba1233e95714bc9f2326f1d5a525830eaba3aed4b1824ab5816d8ef9c0e4366ff458ecb40dc75690954aed5adf69208a76bdae537590d7823575bed7b4df26694aa4b7d3efb31e9bae40ebddb53265e5d25dff38a0af171e920731ebdb8c140ecb5c373b37abec998f76a8f6b2488cd1263a2eba4d3c55edacc9a91c97492962f673fa920ae2a7dbe63df62f35c7ced14c2ebd63b339a92cde3a25e0c5ee2a3ed6073bec8a52a2f0a48e9835a9c10921a4bccba0c94475beefa11ac76d2f9c15240ec9a1df44f81b816d3beea3ee3da63b332e4911a81bbc7bc746719fbc2475a64881be4d7b4931e5776a544f13cc179b8756299c5f3956751f0ed9c6a0c90c0dd1ec6389f4625431924e1e7ffa278ed921f8ad60bdadc366bcda721a3d8d40b07508e4967d056f8d83348cfa7bad31abe9b8b1c0dc33bd84c75f3876556d48759c9bb48621d4d9c67e29ef25f6df19e3ea1691c9740e7d25e5)))))))
(pk 0 0 0x0)))))))
(br 137
(br 130
(pk 7 30 0x1ea05cfe9627464fa45413ef872a462d347dd6860a8e4a284525a9260bc8546952ca319692d61b196c44b667635d93d7484c32a1da885a9ad28d3ea9894282b9e22e2747c35294e96a335b86d20e37d2eac48cfbdcab2b0ace9ebfd6684c5eaf09)
(br 160
(br 177
(pk 4 11 0x608b84d245662e10bdac639305ebc6a3b)
(br 161
(pk 7 20 0x2d4366732de263c5c2f19ca8ea608be1c65cf8cf6691326877d9964a9f47862a3632d830ef9c3ab7a44a74914c79f6ef2b9894e12284c373e32d2d71e761221779a8c96da891221db26f17ab85f7496b49d4c7a7fdc75c977c7cfe2443363c9525a48a94fc60ea06f65f3a486176a5c87c9bd5c795ce6fba63cff7235)
(pk 9 34 0x10e13ffe14997f58a4d6a655cf84e1f4f1ae4bb51f550984b4ec1848da6e0a89d453596a9f0ec15729e0d9794dda27a326260c900ca799e91220ce9836a4064a5c5eb122f79c529fd87653a30ecbabb52162f5dcce520ae298849b6afbed4665a18d3d22f3a048bd6531d83e4309378d43789313d822f06e3ff1db34246cdebf7d997e630414c7bdcc6b47de6126ff9c04e669f0e73716cc3a4b85a99d7875f77ce9ef35990c26b6029d61933bce1c01eb8f94ccb14cb93f46131d379884a50751d86d4b26f9ce66759bb5e63a6f2d828773e92626a21d2862943363e5417a32e50c87f9c33d243e4c5e2984e3ae0b84e10ce98baa54c59c658be3e2b89df3b15e29a62507539f82518bcce9fff9cc2596b26e2877e738a9531eef0e797f08958c6c48934ac7c4b9d557b90d46f339b2d1799c262112270a965b59f392814a4cb699197ce9e33b9d91ac60b5c390c7415c26a291d4a617b3f5)))
(br 166
(pk 9 28 0x3bdacef12f183588f7ac6bb351bb9e75d7cc1c42509a6c41a7aab69c2e3aef00d6b4b353c71a53ff5b54ff730675f7f6973de4f1acb4754dc2d64ccef3398e44f8766b48a27a6fc3dab42e6f4d47c1326e7ab14f47cafb9826ba6093cd7d60904ae94fb95f5100ef85debed13ecc5197706743b47dda3ee9acce69a1d8ab7592b8fbd5f28e0a8dbf0e175f458e60fb5bec8db2529dda57378ea3dbe76f885a68671bef38fe37be506b7ce5debef379d6ae1b4915e847da312a8728ec6bb326a7c5619196a9305ac56574f98975a42eb617bb476428d6e3d933e949833b59838a29ad660cf78e20d0a8e4db3bcad3e3d232afa8c57a102ec40477b157c27047151acc579f14f73c39e33f9960ca51895ce8cecb4efb349758eda664c343ac966b10ec1c16b5894e4d3d269876c4ad3c29595b565a3b49314adf3595631eb1cf795f6d9e3c6653aba048d09ac89aeb92ab1d5195cfebf71f68ae57e7c92c40e122b1c82aa36fb783d4f295b4b)
(pk 9 27 0x4362aa08a529bb4ce61207c5de66b2506f1b50b83e6bef39949dfc21cfd31cfceac7546449b26bb8d8ec52d27b1c98a5b857baa2a49c2d60582897c4a45d3706f4c4d69e0cefb2a63c45d74175723f5e3286f785c96af2e99cde573d12cf9647ac99cc724f6a31d2b89a2e5d4fbe83d520862ff696b616d2cfa48b2abcae520a07594f9efc65e26ac98a8d4f8bd542e732cf7832f771974aecb44e526b0587091ef5684a8cfef3718cd5e3a6f2ba7d1f2b12d189dfa718becf468d7b1cce34d2c3642df64d485731f033ef4b1706d79cc676987a9ab94881ca5cbb844bef57b35284a531adcd7fd24638e6ae73d37039228f8299d484e4d039acc17325bbcbc0cfbc290b65c53de944b65952ce6f71eabcc64fa1edca49ac332f059f0fb64299db386ae5a76c7668bda6cb4a44e6b05870670e9f2b4f))))
(br 161
(br 138
(br 166
(pk 8 23 0x1725090d32c52555664cb2dc224377288ffb8ebe6f16c493c7fc1e1a132aa895dbe43bd81fd63cb12527db8b743b337b30972b89bd34373c9ed8ec4b7af89f553e0de0da4de4d4970b52621d8c23330bc86db30a58f63cf4a4f06e0b6955b837baa95ce34dd8a83e4a5b7588c157ab486a78c5e7bafc9549436574841f79bcdb8963d9bc6fb18876613f0c4570f9ed1446f0d3e81797188ee3b72a84783ea11bade7b461)
(br 163
(pk 7 19 0x2f1b657fb245657771872246b4f324dabd8d58d3717f88b7e78363d8cbfb3c93cc4ec48fb4f32c36f1ef77d8ec3624fb9bb844f2458fb908c66ef3cac9d8353ecc15fcbdee51ed2499fb58c5eb3da599f64f65b845f54f2129f4dc9e5edc6b7831da921b0d3c89394d154bc574f5971a4b150d1849936aa89f245139bd177fb0377b66151413830c2bd1c85c5e236f)
(pk 9 27 0x17b5ebb9fc5e9e57f909eaf3ef30bdb925885b2cb9394f1b7e542f313cfb3b32c6c39435b0bda3b707a84b9f779bbc5e1711a7fb413c4d7b130aff9b5886ccbad08c4f8e58ab7c1e430b88d44aeb61ac797438de3eeb69a2e588ea9f2e99639718c203727fa9de0f1bc69e60f37a9f9e56d54058303fecae2615edbe2306f7b73c1cb63b73d3c06e71eef27af6b96645130ac671c7b6e7cdc06eb75ff5551b06fb0d89a96a7ccb2ea6e4f5ec4c2fa0346dcf7786c1f47b249b1149fe5c3758d7b18a0a83c469b89858355b7c63f6ce07924494185d24ba059450bf9af69b9fcfff8edcf2b63348555ee4853c467693fbd985ea26ac85dee5757b8cb6b719bc8de342377bcfa9e5c71ecf35dd9ce379c4230d98b67b9ebe577474dc344f177f3b37adb9c6f512196cef378a8a625b4dcb7f52cf8cf358e212c783255083c4686218113cbcdeaa13f)))
(br 131
(pk 9 31 0x1e54a3771e5156a6ec12e8ad4673087de529f2e9cc8f2be972183298c5def03371263ed306b456be99f96f9fedc7f63cb50b817c99b5be315450370399cba067ca8d3196a243fa37b7f508639d39747457419ea94057af7918ed09f20548d7b2515ad9e4f15691eaf99910a688f3a3e98a7787c0b19843bdaa37931e632fe46fea5a81f21d064a2eef8956cbe568edf28dcb5098cc3414aead6fbbc1f2fae495ea23389e4249a8f6235192bd5723b2b8114c29facce29cbe3ff95b39866f22ea0cf39718be73c97fd4331a02f10ec48b6460cb369b62b4c6037b11886b562a06f936d1b94ead4c973cb630b4422339ae4eca30ed3ee1f2232f1209a0c332f8ce712bd080bea1a331c4ae2f94d28625eab15a7c1aed0ba3725aa282aad1cfeb0ec0a542fb902fa956ce2fbc94fbc993f9cc36e3d41ac86b276e7694d6e30ff41f50fc8491f6613158c528a8aad07d460a867be6d92dbbacda78d09fcb5506388eb3307c86184a75305ffd76bc45c4aae035ebd)
(pk 9 29 0x1b7dc0602aac1d989ac525a7039fca3571cfcc73af1dcaa4dfcc9652ad4cbdf7dc61dcc43ce1c7c4ad9fd4602b21a4b4f93fc66fb7b052f6670cee1357de63a23ab98abd5a94b33079348439ab71e5b03be75c443269bc715c582afab4774ba5578ea984303862074be0d41abe326a60757d2f46b882a2f6fd983098c49bcc099d4151bb4ebb818ad03e31be1b67e44baa9ab6a7960d6c218e4e3cb766aa9a57d7503876143bcdda74f94b99fedc14f862f3fd9abc2405e556471d4f0f229d5a0631496926b8a183d77b7789fca6f779ed3a5df602af556f8bc9fd61794dc6d38ebdcc7bec734757b6c64404067690c7231eb7187571dc4db1913b68d6e8192c0c2c4ba34030251bac35e2994bf912f6030dd382a43d5946e3f702bad93552186974e639521db835329095b4d2bbc83c0aed0d4b9bd1f2d8984710118f92ea10f8e64aef1f314f7cc1b864d31259e4a7326325d414531a306c880b4ef3f3cb36f3c416e3079d15f0c2874d1cbcf76a3e16974a39936dd6df64cba8e22ef9012b8645c58abd6e8f828c51c5dabcf79055d69080ca4e3734f35)))
(br 163
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 125
(pk 0 0 0x0)
(br 166
(pk 0 0 0x0)
(br 107
(pk 0 0 0x0)
(br 132
(pk 0 0 0x0)
(br 131
(br 156
(pk 5 26 0x2497c46eb5b471780b4ead57bcca766996b203e27ea350accaeef09244352a5987)
(br 189
(pk 3 3 0x1f51d6c2d55)
(br 170
(pk 3 6 0x5f79097155e6b2f)
(br 165
(pk 8 27 0x15ab92d44aa9fc5ca2cd55518e88c948a91e7f2d6cd7e5729b1502f470c2aa9a1cacd57e4944d70aaacdcc1914d66ba23dec1c978933d855b2ac38ab0ecb02e245a17bc8107542b62dd5250d33d8b5e78097d5f690178b4308092d08b91e7f2d42f8f6098f8e2c54a32fafd5f7595d6e530ccb9f265be665832bdbc4ffc484754234a058f941db8a6a1e114cbeb60db3fe8b95997af65365a0cbb9e8f85a0a4aafa6e7367e5d2fc7654cb43b4be8146719bc4ffe84aeef23e6bb714cbe788d17b5a89016851f3fa8dde38afc5f2b94d2a2e78d9ff4727d26a9)
(pk 8 38 0xb70bc5129d6d64345d42af74715ed215199b0693f01c17ccf3a2a9bc487fd3e8c4e9fd0c9fd730bb7c074d3fa463fa5f422dd4d96795bb34792fa10126891f4a4955cad0ba814bcffa4fc3347a8aed5629f5645bf2a61257506054aab0b935be3aaf86e27e313fb7558e2e1016fa84475419bfa17bc25d4c9a9f1c9cde23a3edba859aad550116f13f2f252f85e5b06bea833bab35c50b81c2f2308ea9fd5723b7c95c253665d0f2a6a114cbe2312a18ecb50b849455af116efddbfd0bc68476617e8304e688e76a5f07c942e2350a6e6b1784f0809e45ebdbe75c92a842e2347d6566fa66a689a5baa6d87)))))
(pk 0 0 0x0)))))))))))))
(br 94
(br 130
(pk 8 35 0x13825bcfe5101c695ba62db1d2aa3484791174ba426da5c5b4e993accd7ea366a982e944bd134b381f648b0789916561545fdf8b7f8178b3a04fa9055a474a92dbfee2cc59b4def534d4405e441456075527b0d239fe5e5d1a62c1e9519b150166bb44ef70399c566f68974a4913585ebde53ee3adc2f601bb2dd2ab5f31b75144e470523263c5eb97faccdab214abd662f3596b6fc730c57bfd4c561a4aed038485e9f8ee03585c69b)
(br 166
(br 138
(pk 9 32 0x26c0aed21665abec127ac69f128f60d09bd84c76af0d9c6499f314df190c8f12410b8da46016f02c620ef764c8ddeee3f50c749038088c9e308140adeb8abc58ecfde64c87bcb8dee4f5ec090f36c1f793faf6f127bdd5e134aeb58c689e9b2e59e990781febc713ec318763054da2c7c6143085a798d972f59b9c6860764d6c0a7bb8ec338f367d58fb728f59b0784df9e6139a4d82939725cfa882157e272970b340e928e3b78cf759adb1538ef66f119553c4fbb925c634cc24dc1d9abf4b188357582d64cd924989c7944fb2b3243b1ce60df99bc4f4c651027b854124bc5459f75b2385c871638ccb02de2df0d7592bcdea2e78e1e2e586b6245b4b387c9043101ca2e30df4adbd9fc2338f2f6855bc91f8d3e9b8ec46f16fe5f738d0c61e6805db5460896f03dac0f073b80d61)
(br 135
(pk 0 0 0x0)
(br 108
(pk 7 38 0xc89b443185f3acdc2d8327a7c68162b484eb0dd46bc5326df3ca66f6a6dbe08f81036d6f2379726c9c57facdfee5689899d3d137c1c8f61a21854717721851d7ba5cda0702e8a90046835bc264f15dec4304b4d831a9f2ebddbe39e4f09e9027cde243015eccd1306b7a5c6dad3cd1c4ef74a7b84a350ef76fbfedac9fe3b30cd63bb8e4b)
(br 133
(pk 8 28 0x47b180975ea674dd3e67e27399745df50d9b4ce994fa6e915d3391c753d665a617f064f5ecd333d6323df744f562eb69637d1d5c8bb372c7a709f6e9b6f8eb9167cc11b19e9b9f5721b139b56e3ad3d98b72eb4e086c778469630d0ad12c60300f052e4f00cfaaa6deed3aac74db942ed8dd66747d377a9ccde7ae0d932878c18d04d7e2eb4c6ae3d66d8ef17dee032169b3990d777c1ada4f3bc3c43e16094966a6dbe4f0641fab3d4a55e6f27bdd360a4e7690d6eba891d100d8cf7d3c38cef71239a568b)
(br 132
(br 155
(pk 8 26 0x52936c8e4794556ad0452eabb8f36e536932cba12edc5d3e99314101abe04192537b138c54c2717cd2641b92f5f01bcbfc5b89ed6f8250c47bf5c9325b2fd4cebdc4fca32d1aacad694f0c2bf298167f578b79a06e57c29956fda5b8b82e65a5d0539be70c2bf694fb4e249ea4afa4922c992c15a53ed38915102cdb5f96fda21ae91ca60605f7e3006ebe32794ddaf71db21d14e4b787ce2eb1122329eff439adda67ae594bf27a9298e8ff1724857b8d)
(br 107
(pk 4 9 0x246b52414969fe36f82a03)
(br 161
(pk 8 29 0x28a7c86132773992c48346ea7700a5873327f646dd6163a86e432448e9f0d373cc30189147c4c2c628f1114a32ec11cdf3acdb1c0d1f291d92c5bd1b12dcfa3754b0547d4539148d28e648e39cf807a755891d78c120a4130d5e53bc53ee3cfe975ec8ead69ca437b40d12de175f472476c747b559cdf3b04c5339308f03c540306807c80edcf9dc786974eee323887dac10598a983c6996d010adce6254194e1337bc4fe47a7c1579555b3e7072a89e1a24e82eacc9eab7ce92f1aa76ad60a3e391dc9169d3e554b219b4829702c4102d8a80b0496073a8753)
(pk 9 32 0x310205a9954278d2e11b891dcb65c86f1b13f94c1272bf69c744b972498a642daf398aa04add2a53dbe66aee4323c4f3a41f238cb6af7cea60a8b8344e0683b7c2e3b8ab785262a61a7379b05a5e4973e1dd91669e5325a79b6eb02ca71855f337c4e66699a1a0aa429e6d8329f2ed14349e6a834f4396d653e5d09a082441b3a3016c9bf97baf373c3b690a2323b395f966622e6955048d39e7b035a53f8c8311b9a66d539c900b128f04aaef99a3e71a0567e4410ba34c6449fca6596f431a6de1a2d06cc83b7ce824f25a92a93c0c624174548690afde2afa5f8edc0d4b71805653e6d94e27788ef5a98d322c8121d2d8ab86e5dc6d50da27045393c5a02d0f9a163835f4da3bacac2c30b04cf56d79c68f035653dbc624f5300abdc6644157b4c64f1cf35325302cdec11303))))
(pk 9 43 0x2acab62f176abe5a9fc2e47bdcde41689b609d1dba04cb23496d2976884cbe90bdc65854de258b8592f46171dbde8f49fbc894724c6f61bcc04db20a19469e1891fa4c0a97cdb27c631fca2d1864430d6368d620d579570f64928f28a59a61185ddcb2de315d4b2a2d1893f9de6992512d45f789fc2f2e51b6c5145f4b9d7de6f120a5abc55e36ea9fc97170217c75d69202a30599aa30bfdd025885f8739bc4142ee1697dd65f718a080de997f443e096470fa498e5eac15ffef5c4db57c82ed518e8bafbb45678c1897de6af29ec89f24c86f118e25e8808e85dda4137b8efc698efbcb2875c58ae09496abf799b660d7c4c6265cafd7bc4fe76e6b8584c0a8bf54122e3acc7fff7208166f279568d29d634e36d355b104dff36ce68f8c68a7bf683241df21cf74f055a5256c55896e21312cd3983497bda5be1e02a2431d2c77a5878361c1a15da5b7185cfe439969b8eb8fdc31dac0e5716035b94de4ba9f))))))
(br 133
(pk 9 38 0x2442440aa8e556b1a7cba65a8aeb47de734e1d313c5a733bc4dbec179a6cde529959966d2bd47ce6954c9bca4cf6413d1ef426df01870d174d23446334cb8414d2726b4ab4d5aeb014392b8abd66fa8342fbbf7dd68f88da4e6955f8eae4a4367aded3f45843cc8d02c0e31c75a74ddc29f034bad50a2459f83c2d0102dcfd9301056b01afd32e32af3dc9d368b2b1ac4712e639e9056b3439acbd18e9f7356bbd1c0e0abf6975d3f1cde7d447b768978f33cecc040b47ce602eb4b33eb2d1ba851281008d69130169e0d6580b294de4c67c54cfcce4f0b5f62fdedb96e8e5b9d387ff8768db72dc5d3601919360b1df526e00630fa9862459f05f6953d4e9a469f4a4f555bd2b66517642c81aab98e5da6f054cbec8e3a1a52594fb18e18788c17b767e13178ebd5320c6594f971c3ad026f75996d391e1691acabeef07c9555be525178abc2eed1466cb29ec260b6f44dd955099d02fd8077b4c9a46a2d636d1742b1d27bd472c10d715d76e01ab05b3e23c0c03f29758dfc4b91ac62f08c6923eeb0e5)
(br 157
(br 115
(pk 8 41 0x6ab34f2794f1a4b1d9e72bc49ec4f6f718035e0eede011a0d5395f66eb36f34cd732eaee3fe57890c0d4f09f41f1c96ca506860c95f7e13b9f91c755c72586b3f5dd976e0372f97d94dc6bf36acae5e28f335a7ad2399aaa478732cb96eabbe25b8f8aa65247721877b77fe71ecacce3898d30c25bea5eb4fbd8e1d4cfdf748e78aafb1f12c37292e9e1f6e5cc551a25c398697656fdec0df2a32eae25be99974e4cb0d5ae3a5ced821d92d2455659cda4c96e398f98c2d108b35f77263ad4b95f6e3ef7c322a7d83370dff30d609dc76872bd0f94af0d7d06cf9328f0768f3ed50ee96594c9d6341a9605db9965c0834771db05a6f14ddffae57e7d2591cb3b223db5a72f1464fcaaa61acab4739fe312a7f6368a6ddef70788c0e2faf4664a1b)
(br 137
(pk 9 29 0x25c34ebe6986d04add618f27d7a9b4edf33106ab8c331704c4815d7a786d0edf0c860f5890f0274e8aef1c6efeb730b6361f3ec241ea2a50251feb78a5d56e169c1e3a8f61b399f3f15be0c8ccbe0354c965fbd13c3a5fa30a6135696d9a272b06f792406e272b579eea6d32adf92972b67097cf714efd653c530c707d7ee1055e613668164ffbba751c38e313959f42d69dea475955cb84e47171788ea45f84aac15879b92c49533914fce43949b5cc31d2eb3c5b309c4a99be75ebc4b53357b26a28e47487bed13d48f6404f75b3defd4d561302c3fa98b8a6bbf1b343b599700abd297eaa1e6f8905e36956986bdd5473c76f15ff33095487be0ec3e25f60d87926f44b40dc2a16a1f70869b5ffadd1ddc42f5e9770f849c7933adf7f38b5ab78813ade2d268c65aaca50a236ffc766d1592d0559333ef12fa6534c6fb51556ef0a7def9c3ea369c5e9e0ae3e67897a61a0d91938f4c0b2db342e12f9ccf05a5e29d7f7d9b1)
(br 120
(pk 0 0 0x0)
(br 131
(br 132
(pk 0 0 0x0)
(br 117
(pk 9 30 0x21b4e048d0d2a24287ea21ad9f388dcc2191c630ad196228ebde6f5af8af33f12bc66d8e8c69579a6de239f94bff9c73c43d310f8ef317b11594a4fd2a9f531c8d3d797f3657dfde6f1df10f34334d886fef169f7823afa16248cdde2b49fa54e6c4cb0559a13cfbae4988273aa06f2d0d0cdf9c5a926bfed2c429f9e3e0d98b8a65bbcec1b63cbf39e5fcf90b10ce7c9e2ba399745e530d16395f63deaef4d8cf6b6ca952e98f0d4db4a4b340d9b78b3554bbeac4afa177a4d8fe3307506f4b6afb108e5de6a31c873fbc29f7904461cd7c569f5ea3e365ee695ff12f6adba698f565d7c321a6af432db0589a60dd24d96af6df1cf4f9ccd3ef1c877e41921745194f2f9d2adf6096a7f022cfaaaf75e63c36be3329bbd31a6d46d3159043e5e97c55494159651c8be737782a52bc3bca11bbc66340bc76985f3e0d520450c7f55d1f4c19da3e6265b4d325b2bb3)
(br 98
(pk 2 1 0x955bbf)
(br 108
(pk 8 32 0x9092109ab4a67d02ec8b24c3055a6a30dae4a48aa55945e7f3308c45e954f8c74974e65baa7693098c21982e814161aee13066c3b74654109b913cf7403cda8cb73dd4633d6ccb345443d260166130b0adde1b086b305a832cc36a733088acc60e786de721bf0980dcbab6a0779a54ba89c268c7dec433f2347ab4974e6df77ab407928c6133272ac4577b362e2c6be4c7d6172434509c33304363a9b64cbaf9e42c527e32c335ec7c85bff2422e25afe311b4314f7c3ae6ad016bed34f81d1b978b8dfa6d73d2ef3243de568bfc92490a0dba32618436c4532f9509c2a02af57b1cf15a4b1a28fe4b53e08abdb8e056421b1d38eba529915d9ad8ba10c6b8f66a282af4e6d2af85c32cd)
(pk 9 27 0xb334ee1600f73c0e5247afc1be6ccf298fd44fd98346e31aae6c62f22e4dca966f2bf2eabdaf52b5e5b04d7e17534b8a6436981321bc588dbd4fa5edf9749fb324354a2eb054568259bcd7c31e5d2befd7b16c333144357d18c8ac85a736c43c185c21abd6d05564f8cd7fe589e57bdf18f0f8bea6a34b9cde2b323e65b4db52b92c9b86d3aac5b27ef57e8221f9030faa9c41178d83498f8e199792a4e185e5f39745a21926f5fc4c77a952ea31d32b22f4f99761602c86ab8c61078fa492b0bf103bbd412eb63a54fed378efb128c320f80563195bc9890b5f88ae996cdff571cbda3dcf91f52657f17f3e072197d985e199597c79430c73307c362f38ea70cef52aab69739b0cf346269d052a2f7aa8c6356cd2928abd5f2dd53a29843625d0be41b752ea34aa7c193a0fb34cb216f139acddf45)))))
(br 117
(br 178
(pk 7 21 0x594f1052f13b8cfe26d7359fe7f5e14561eeaca3755650270a041f53826dd2d5a7189784efe04e98bd0dbe34e34c81d9476a406eca3b4b09ede06d78923fe4f2b394135d6099fa5d7c1a6227a96539c9)
(br 196
(pk 9 27 0x2be0aa31785e8f1a5f5f219f41a9441cd2be97e40aa3bd97721b34942a6936f36cb534e833f830b0b5406f966a0a832da6e2f3f9bd54bd89b3084b46725078316acd3cc97499a6b9e8c68845ef239082c99fc0a21e163f91f834f3c84e412f2e9bd835192b73c0566e0552c5ec1a8c562e3299a2e4f41106427f36cba66e0d578cf35782b8e47a830611de5178e58304bc64cf17a5c084a214f36c2f170272f182efe386464fa5d4a0ab0616abde5c7894af9933df18ac170736c4f7f50637344a17442058774f5067f36c86c18e45edf4523e0df21717aadf9837145e67b255f8a327e0f8badd5184f54db6521a98e3e930ee01098d1bae51271cec5daa66b6c12fa0ec0826af583fe479bc7699654b890a9c65d36d957702c8fc18768fe4c71d3c77133c642973d6e9b69097594afc1bad3e2fa28cf4b2ee0d0b5c7abe05bcd32c157a6e908bd3c15271285e9b8ed3d3e5d64db1c156eb05a666a59d626a633fe381d2e270123cfe3fd533092c5ce3804eee62aa7df90e63)
(pk 8 29 0x38e3b8e496d2b2465a67d491499bc4dd287324e385379c72967ee305d213bd84e0e522928d1584f128168fb04ea5d3ba9d64b3b1dc412778ded2596aa430ffe20abf50630b6960dd602b747fda7e3a0a4a8d5ebb90c5e13554787f57b8c616bb8bc865175abe8238e9703a7829f53265a4def6874f975832713ceeebcd590984f54b1c1394c1551bad1ba5555dd64762f21bc44f5fa4bc44d8f6f823d96d8ec133c7738e02c6e6dec13ef6351b8375900b1e0575a53352d1089fc6a32cd5334bc86244b65a1d8d17f93cabe1309730a77b57de40ae6df3faae5)))
(pk 8 32 0x2656d3ed26f2e996a7d7b522f03acd5f265b497ca2da58510a809dd771243791d493e89d65a70deb332cba6d23ae49652399725fc82afccfc5c17c5524b323e7cc9bee99c7f1550d1a4145ed300b4b4dc76f19efa526518fe39c9fc59cd271fccfbd839f1c0ad966a80e99491a23cfe971386b4db40701725a77e9f5edf15e01ebd964f2ffb11c95f3e92430260822a8d726f56a7c8eca4784c4fb2eb21abefb05836a782f4e256d9d756196dfbe3f85da64f64794e8fa7ccd6d555b166ac3bc4098b91d249f7ea66684a64a566735c9fd94355430afd5f27e5d65e24f49e3))))))
(br 153
(pk 6 21 0x494dbeaf38c97945317fbcbd9ce1ce3bd3b5fcbd2935bbec8c5971613e2fcc19c599645b15180ca6f771f5adcb6f2232ea7d1d61)
(br 135
(pk 0 0 0x0)
(br 163
(br 131
(pk 0 0 0x0)
(br 113
(pk 0 0 0x0)
(br 118
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 132
(br 103
(pk 5 18 0x90a5b075691c7a0d679ad1f5b500b9bec0b71abc637fc2d31ef7)
(pk 9 35 0x3c5ac6f2e868e67639a50ea073bab63a644ec1359c7a440a765d04b789e064b146b4c79da07b91194b588c463372455a67a65724b1db2c05cd34ecb53b705e6eab97bcdcd63b8f8cb37ef82ea374dc969bd727f636e79b6ab0b244db558cb058e79cc6f037db8cb70558585ae3798f95bbe6199ef71d9238f62b5e97289cd64def101bc8923a9771c7d651ec96983661a995ec5e623b3796c481c28c4d6b7c7500f8bc86928ea645e531db3c3b4ab9a640ebb924ec0a8f78941b73c34bbe48f91e5d065d64b7cc6e782d997b393783b17894b90d5eaf9e472b303a31777ce42c0e990d36fc988e45eb768a31016142a79bafb4790300d881d771d9725e51d9a6e0a8eb8271bcd1f75a6e0aa0841eb05582ed515e259f94a011258852097541e0c05733e8e40e2fd38790a24db254babd41b8c72b647de211f0206e678d9868c414ea05249d95e35296d3c8f9e5cf7c623c4bc34b905a210e6066233f1c5e07c8759bbb5c6308c54cff6e6f94c8ff196c0e6f1dfb827818610d4dc727fb7038e7af66d5ddc6531b695f663d8ab4eb330c75ee9794094f04b1055e59ab2659cc066f3d))
(pk 8 35 0x2d8243627ed46c128b12601659545c629e03ad8611ccdcbd3143132ebdf44debd33643e8902ef617fe5dc32099627a42c107c48245cef09ebaf2ffb1eed55e304acb127f76b7c0286bdb6c1271f793ccbe389e09608c53c36f129d6fc84bb1095576f181c9bc42dff70e4020ede2781de48cf315a910918faaf14f9b4b90a36b05db96a8c511b620c9bc0e5e7a0fb624b2bd45ef039e84a7acb790f48c3d4fef3d620aa7d465d4ab055f03b8c36f22332c2d2093cc7b0c3d6f12f736bb5546a3e7301e5338aca63ab7))))))
(br 178
(br 132
(pk 8 32 0x33c045e56d7b061a06920a992d4fe6cda93ea843ad050150c34fbaa3cdcf78d19e29ed3bc409cd774c6538762f47a5c7d0db223d2ca35cf3b594ca3729dc79f41876391e0a5286054ff22911e77be3eea0a86de224cec3aa7d53fdb896120e0490c0cdeda2c9bf5e5aa64de9f120729fb2b407b7ed559e49712b60486122a53a634b8154830ec7322c113ec958fe278a596c3ad53fdbbed3eab4a2d93d3e1330c960a2f5581dbfee052d9fc963b03bb4dedf3a2d8594f245465d25a57691f6ef1039577cfe76cb876da8701967dd4c6d5ba5cc322ab2031daa80b6e1a99369ba96d457ba3e5a8ad6ea9e24b74f9b5f65160ca63a5218414b51d556ee4725aaf8c4912a320a5de2474faac4b02b205bc86bb4dedf3dcabf)
(br 116
(pk 7 28 0x16f1e538ebc14970762a319225bf9c2e2fb8cb27193cb6462ca020ab90389fd4f525a6e3af31a5781ccf3905efc014b6b0cc051f2b0edcbf75555a6b69abc04940b0bbcc4e0ab30e15b94394b15f79a70e60fcc3e2c4580f0b2a96f88d6e9f792e8bdc7)
(br 137
(pk 8 31 0x12484e7b4c65995ee410985c4b64266a58bc2aed09a42d8e9275664c499a8a77811877e64ce9de3e91e5a99b28c503e04efa2aa8eafc953c1797ebc4f7157ed3239bdee7a28a90f79967784c96caa28c5579280a7f19deb60cf4b6525bde1ec4eff302d1f72664c5c2a0760a1ed5e72608bc0eaf3169dcc0358f7be703d59965c07d385d5fc228abcb27a67b4e170568cfba1cfb30e77833c5fde65c56ad721ac4c9d939896d6afabc27fdd0bc3b385e18a0af793d7ef32bc2e17c2a522f25ac99e8c631f12dac3163da1cc701f3d03c95f6c4ce8f87b562445cc1f9ccb5a0bf981c159a6b13b4ca48f24f73dcda24ef0f28a3d8e8771f099fdda01e369cef172b)
(br 131
(br 161
(pk 9 23 0x1c9f0f8a265be3243b9901cbc7a0ec3efa0da9e6f647d7546e2fa85e87c991f091e9c9ea78891ed85873da107d48e6cf21230fd45d09be88c94125e8f65cb3f57928bc761764cfa721c9ed6828d09391591858baa26d038397d9252185720c2928dfd4a0d1ec8c02b9e3cfd4308babe314f9747bda515be393119b382472b97947cce9f0a15bc51f4f9a7392fef08cf5393d425863d15f72fa520e5f4ce14232bfc55f093a0ecd9445f778f4ad233e9258f3b5b07667f72ffca2136e78ef7d1841848ca48f1c73b2932c2983ea7abf8185f66c0a9914b91e216be972e8cdda518dc0d7da0cef568723409c79488aa5f2d0571c4de5a99373fc64972115057157717f8849892efa761dd918cae948115fc34bdfa9d136a2177bf2d608ebb4fe52563a833fad8fae793b7)
(pk 8 32 0x1ad1badf8eb22f2be515edbe8f66b33ac812b60731e2c70135f1c8e6db91f38b8d17d5a0c2afbe8ec917685e38eb69b50eb0c2f024cd353bb57766af6991639f491038685bd31cbcab5c6485a3e7df50a16cbc36a82c763d7e4dabe71cf13ae4c138f61a325d60b1e5fdcb1519dcf391a8f831c1be98a20e5ff1fd439b706dec61ad96ecfc6106128c6e6d0f52f4ca7d6f9faf6faed1d9233633fe3a916cac22a6b2f38eb6c1714b7393750ba6ce63d6f974a6bc0acbc757b2168f6bb80b05c539dc8692a6cba53930279f049199d1f2f8712d71eb965a2c759338611ca3ee3a370d9cc7648b34a462b69f579f40e8715c9))
(pk 9 40 0x7a057cd7b5fbe779518e45f019293fd4593d7cea327bbc76bd8ea995792d23a3da3e394f94922f325cd84b84de1ded8e7f1cbccd81b508a77851b23b38f33cda391a36b3602a9f7b3bc9e57dccdcdf172cf69fca616f078100c4277d063bd478c9b8d8e4f61abc2d25a8f61b3ebdc9b9db11ebde349b84503f8c1bbd8df0c204c53bce7a8eff9eff6386e0a397158a8cefed78abcfe17131c841639038dacda5c8eafae4ed05ef3f837424c028379b1df22abc6f65ef94c3c649312090f7dbca1809430f08d3e8a2ff95648a3d977bc9690f19c74181ce3b24fa8bf607d37884e2decb3ea2cfaefad86f177b99e1a070082bddc712ed5384f0b868083c8fc615e14a21f26e5d08a23442df078926ec9772db781c4c59ef19b8d56f2fb02bbf5430dda1e9f2d8e4266e78ed121b9260160d145bf22af78c27f4840217230a2058610386c048dbfccf4068fe51d5b8c7438bcce2b)))))
(br 137
(pk 8 24 0x70f786fa3d8b4e3d3bd6c4783cd77a23eaa8c3b531d4398e5182abd2af097a96532f8764b36c7bc614cc738cf4369e5507653e9b40b75b8d932d84c0dd8b355e3d0b896ca3b60af6bd0d862b5b8426afef3ac2624ef873ecdb43896f513816bf4b8eabd949e075364dd6bb84cbe6601b81cdb18c7d934b3399faf4910d07ff84c5579b6c9948d90b38596f9d726d138f4fb243b1e9b5cc950dbd4e68735d9)
(pk 8 37 0x50ef3d624af9ccebd0d88cda0a0bc86b2f73d3d6f6fb1c83c3d6599c18affd64766d517b9737fd895636fb2e9e87acb7686ea262ef54a88f8d82875b298ea3e035509096999f38ce57b054c301b150503aa93ec619c0dcf282da78adcb65ea7ab0c131b7089cda73039e87a06677994c56aafb1d0925cd8140f7e926b17d6e16dcc367d1f41c317cc667330cea91f399b0bcbe0cc6dbbe7f50bc2d36b8f2e9f56cf53d64cb7af2b5eba7514538dd8846121a73ed1e7367326d064873f564d5e1a530dc385b9ccbc26ef3baa4b35a6178e2db5818e2d5c9782ad3244a6411c936aa677cec5c7490701c56b14382ae2bbd365e3935975259a1b7a5ea485d0771ec12442d4ab10d3eac95863ea6b3e81c565b658154d3f))))))))))
(br 130
(pk 8 42 0x25a7e345ee3be71d48f7f94fcac764709abb1505405259a0e882b6f2c54b5a7e69af94fd1cce2b31eb9b7097d813a7ed6ed11c5eed1d4c780b157fe6b3e8694ea9b49133c570714fdfffd0b80dc62f83dee6f689562ee24befb04d1a5d7e2bfbbb40d7f9d074689874ac7f939bc7f87b455a4a6b24435bb5a64a33fe99fb6aa83b35aba38ff922738f1a9f6914fdcdf2a68e69256c332f0385e2c64c8e0a4afe996b329d3f36922670399e170d7b8be0f719bda22f523bac29b)
(br 160
(br 135
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 123
(pk 8 30 0x157bcbf2a4497ad07b26cd3be4b4c8777939654cef1769c19983249496a3e35ca7416bb4294ef10246b52b3c550b83e5b6790c4ecd331885157bd8f07891b23a29bb592d3b851c9502d2fb2d603365f399c1f2451f0b8d52ef133cc782e909eafb582dca19e9cef69f59da89ab59a7793ec8668efb1efd6a30f96482694f530d6759a6db4f68471b0f08eef1c8a7d6ac8eb2a5d18b095ba85366d290d)
(br 137
(br 171
(pk 8 38 0x182193591e9ea2816bf03274e7a4ef1b7d9a50c43b30c67c5593bb4ab127333bef4aa93f7e5f1c469badf6f3d3a719c1f17cab3ac7663de2f9982a8a7facc8fe9c712d8d2cdab515832d51f3107cb3caaf9662666ad816aafb36dda60f7cf9782de90d9d34a7828ab2f514db2091949244ce62fb2186c4b783acbccc829f244db3472b4ebf30d3c8e5aab5f6ed218160f84cdeaa3a35a316c4f62bee0dd523becdb02cdeef79afd5aa63bcab2f8ea8d0d24a6628f91ddaca35550f6566a4b06472191e5a9053e2f85aad47c713376a7bb35b6d38d5f39deceb307ceff33dd4d5f0bfdafb11ebfaa6f3b416130bee2a7c2fd9b4e75b4e330f892d9d621f98785ef7097168e1c51a783cc45f09ed3d4ccb098eaaa5)
(br 175
(pk 7 20 0x34469e890b07b598ccaaab3d9e772e159b8caabbc9fc369c5f0befe4a8992f46654a198e72a0a9d10c3c9707df96c4acb82f77ad0e9dacabe7099cda6d1cfcec5729affbad9faac57d14faa8ef3b699d7e64a4f518902c5aa5d542e6627df93eab5f83da717ca6ab7734dfe1c278485d2a3a62d39f743cec0bcd017ef299b6ad3be5cae76d3b2620c7c150983c749cb35cc9)
(br 177
(pk 5 13 0x7ce48a6eb971ec999fb5518c74dd720a734a99cbc6acd2565)
(pk 9 37 0x131cb92e3af85adc649e17c9ea31ad5d3732d3ee32924fc3895fe88ed2474436a387a26239ead32cb55c53c9e4b5c533ab744a769d3729a3e65a7c5735c38d8766b92bf33096c2e66058241733bb83598cb3c58e5a98f5b51aa3e4b57ee32ed4dd7732d250fa39f8765724524539103771902d3776850ae029986c4afcc15ffbb2a49cf440ffce0f9566809497793dac39e488be37553b8a9b996bd988910a927ba3c0b330da8ad6b731ae8a3ebbe901cf4a99b63a1c8642c362b8cf2ee12f10e63306e67bfce5ff9b5b292e6ba2bbb36e43a0f7f01b2796d4c7b1517c2d2982fba4bcca30fb5e883d5a731a96d7eaa1702d9bc78d60d9d0107be729bb5b1c2bf0d9d25375ca6343b8c816bf2190e57cad2cdc989c3343a481e36ff0ca9197139fd9a94570ea199dc7a3e352d8be170549e42cd10a9f27d28d63b058765131466257c1372f13333874a686678d724cb2572281b256b3b0c50c3c35a9853bc4cf70ca3d81b6b43f174436dad0e4a7f09ae44c2925f1ded60f29ae4151ec0dd8aa6e8f8c743b492e4d771a85cb64f15a7c532ba557e2f27d302f82d2e914dccf75724dab26cd699fc14d6659213b3))))
(pk 9 33 0x99d34b683c6a7fe4ef209bda7d9a0a1b4a8cd9f85ac9a64993147b189a8267df74b92758a511a73fa4a4661ad9b3f0f312331d63cc17b8bf7e4f0c23547b01d91e66aef17df6f266f5bc4d2ed44ef74f8b93c03f746661a24ccf24e2ac8e850d583c23412d20a5e5910d65e6737887bad3e592f9653cef330082ddacfd36f7cbdb5180fed8be037ba6c2d490533d729577b8f699bc76275fb3434ce567f96ca66b2381d6e5708f52afbb9e7356dfb84ceb3f229b91ffa98bcc4ceb9619e46125f2d3ace61b0c2038a9ffe55067f14cca7f23b4d6e3beb1799c3653ab8b74ab5788f2944c6952aa2e78adfb401554a0eed853e55a05b4afd41aee3882ad35590c0f362dd2b6d9a1873652170c24703aabb6bf0983e0a6db34ae243b7e4cb0d9b6670299821015ff3b6c4262b4f8962a52b2475181c609780bfc1489eb07c36f136966b53e2bdc91e0aa5c1a0b159e2ce6d827ccb557c9f135063897204bba5cb4229b4a55e22f39b582f0faf6eb19aa92f7e5abb4fea0c04560aa6e6dadd3f)))))
(br 166
(br 118
(pk 8 35 0x68b6aaac2ccf71e1f46acd2206c6cfa5cde0ac98eca449ac0a8e0f33ac80999011aba12f6dda6b59bc8b85a6cde0a4f2eab243870996c0dede5039fe5751924621f0692e09455c786aebc4ed47167cfefa1036c564e7a703f3e18a1bbc94bab2d3b306bfc2ef94ed64ffad183b2d60a36a841c539fe6b7cfa479ed6ed57c86f70984b5adc23b4dc9eef05f9dc786cce4a05acb2609a3e89d61dd1a486b2d2783ed3947670f162b7929adc7771d61)
(br 112
(pk 9 38 0x76e4b9e5378254afcda0759022badfebb99bdb1c7411709ea8ba9b4681bdba14425cf06cdcb1e986cce87f31db1b3e76ce2bd9ac94bdaac728766bdce635e94938b22db63ae2cae76c12cd78b06517584d65a71d62d373b605ad2262c8b926f22e16f70bc840b71d0ac6012ea4909593392f6fccab6e0d884ca273591d647768922ab0db4d3e8275b6c0daa4f8ec45dc75654c62771916942f42d8e9b02c91294380c826d8eee3ade8c60dcc62baf93b6564592b4e6b56a6deecd5b8eef24894b8e8758ecc7196eae6081c49861318a39c6b6b18b61519eae564c4eb23056e0577e381aadcaa4ca1ab1f58a5cc1a554ba412258b13a21a1049dd9a6550f928ecc067a3b676c0bc8b85d08ee9736c714f93e1ad369379441570b36c4bd6c1438ae2dc77902d6e71d9f794c493e9ad9329d1f1391ec155a914afb286f9b4ce39839466d5a6c43b94bc4de539ac35a6e3f0b133c724e521647f85e9c526f23d2160b067138e0d9217039bc91139ac7f81d2b22646f6ec66dadc1523b44366745929db9f159d)
(br 110
(pk 8 32 0x32cc9accf13ac803db62aed1de0dc2d9a5276e6cc15d1d5dd36523b599ac10890c9db4796cde01388282ef6e1f44ff03a5c0b2bb8cf9d55a6227e4955b94dd770b1c5d6bb22ee5a0a50bfc4b6623927b4ff3b6cc17348775f981c47ca69a8537d2484aeed21821d93fe87ada5a4cde170e957ac2e6fd32c8e415df285e236f9c0e7585d5b94abb33352b10cb43d69b9d6350eb31c785c58018b36bfd64ade445b2e0c154d816df1c8e92252d2a19f5b8ee5371d61)
(br 70
(pk 8 36 0x1d078da9b3fca26eb94144ef7358ee32aebffe3937a738f9a4fe080bc7d27465a28498d582a329d0902eb38fcc92cd2d97f37e41d2644e5c5413096566a1dc6eb019b6ed7b828d06995a4e838b30766de325e4a70184bfc5b29aad4612df78ab498fc80dee87caeb5c50c129bb2594924f985d8a8eede1dedd8da6307b694f751aaab4dedf34ab8ba1e9f15bac0ff38b3294bcc2ed5f38e582d279cdb3dac8241b989adda3afcc07c701be4a4b6eb09afc08794caebdacdc6a3b7584f22ab05e2bba4a5307c82a0db181c3607868bbdf29bd611643e2ca3ab6688b62f3be5840cdf9b3d)
(br 116
(pk 5 11 0x14b2c63afb6cca86d369c7fb0c15657e75bead)
(pk 9 39 0x79e95d1f9936c26449edc4170a8c74f8086d827faa8ee56888e0ab4829ac5d519cde60a1dd3a25ddb4a10268c915da4da03553e0708abc44b453e5ab8cb352e7f1dbfc57d754764b6178b0252c383d0f1de3825ca7b6eb08136562abf3a016f76bc415710556156aaaca4b356f631a4ba27b6013db011a7f64c76273591da2b20a073fc7771d08153d013f0991d5a6b6983eb24376efb8e2c2e0f4861b04fc1944239e6dbe707d5f68e53fced35bc457593ff9ee35557c2f169080e8d615b82dcf5e2d248be76203caaf91d64d6d13fc069ae84480b2bb50ee321bc42f16b096406e16ad296536de44fe2709ac3db4a06c59587171d8fac79b8e7594b6f10903b8c04ae09f986b7098eced3d68afe6ca33d672440e059b44c67a343d470f6c88ad14feab79edf5fbb471550f45c96b34065b1dd211ca1da41e7f8e8065dc0300ea93ca2700f8e6d551b66d64e3aeaf3d56ed669496fcd66908e2bf5ecca74b9070b8261c72b347566a35ec2eab0fb185bcbc60a73d09aa87bc6908ea3ea29fe5b76a7c1e03cb426b68ac3e41ebb4afd8d669f05546032be5593fda243347b6b0a2cdbf7))))))
(br 133
(pk 8 32 0x1541e3ff2da97fe9f93e8e8fb849ed360d133cd0c74a2241eadf2d27927778e7a268fd8338da1288096ac9b86037fe3a7f4b816d2336889d3ca4bccb01abfe5e4a1b536c483c757aa2aacba92d2d12f81ef70bea7e74ac5095b4b63ab536174f8e7aac95de5d7d39bcacde60f6094a54ce994586a454fec8568bdf006ef0697d930d8158ab0b4f91e4f0d22b64de5e6da04ea5ddacfc0b4d91c389f61eef6f9f4aaed1b599e7ac7d030e97c668bb27f7be558436c9e4d9d4ce513d96bd989ac157a4a92121a875857f63)
(br 157
(br 118
(pk 8 37 0x210922a5393d9f86ef6b978b8a4b4720a877ba6ebf5ca5c354679f3ee10d9991f8765a5d10dd4298cbbd15f390c95b4a1473861ae2a3d8c733c0dc14da5dd31a61ad2c7e9c42d4269b1e16b4b2c17209749c43730c7b264f6d65694f9cc63a3e132f0489eb45db2278efa1551d097ce7575904a1a332c94a1e2bcf18ad38e41da1d2251a8728d0ca11b07c731c9797ea7f615673f05549e1a31c1b4627e3ec190c2ebf537d8eb8a386a6ba2389d2d9c5bc8ad6e03)
(br 110
(pk 7 35 0xcda6995ff7ce951cf0d71d88e5456949347b21928c507eac1e0c975be285bebd7983ec9ac83239ec18b7322c6c8b0d18b79efbab18a0caf4953c8b3886dbf3e0583118ecfd937305564bd1b6983e4a39e50e0868ce2c0beb22c2ce2d42e19fc32333cfb8af5f3a78160f238ee9b9f53207596f9584ab38b530f7b38b5757c06b779)
(br 115
(pk 7 37 0x19a127ed31c597a4fcb4eaa98c7d0c99a1578924d18c199baee97099b60f21becb28f99ef14c9cd55c77fe93f608906931896d0d8ff639ead31516657fdffadc269f7890c82ae34a79799af17953f9b0823572a7e9b2b90c0a89bf1c7120ab3435956ea7eb8816bb8e7861dfb18e6fb0fa2129f9a857b7b86d663325)
(br 78
(pk 6 35 0xa3e1bec4e9ead18e531c8ac057e4709b4ef35097556aaf11d8b378160f22f7d63117421db1b9b3447df6d38b41ed7a7356b85b34de0fb7c1e3a432512458d8aec536b753f)
(br 131
(pk 8 33 0x1f799212f46631da75f8c56932dbe0f9d06563068995d314fafcbf2f1746b84e8e6cc311383e7582a332ca562ab413f53021959b0cebe3105a8a131946c391a2eb8f07b06d7547cb339cc966732f2cfe775b4833d2cb34b1514411c517976436602455d6b61983ea6292ddedb93e5f8e3815faac070866ca76265bc43ae6a283e0c924348ead7881ecd62816af84fcf0368aac79a19d514da4cb4632d9cc18c26a34841907ca7085e7aade2431667613f3ff2c766020c81bb0cb338829d5140b5558abf172dd2f95ed4257)
(br 202
(pk 5 18 0x8b39c5ab916cb078685dc75e94b4fed826f29a6d6e3379)
(br 132
(br 98
(pk 8 32 0x18a3eca52734498324b45b9dda49bded9302e5abd4b804983e688202a78e5bb35bd72ca20be95ac799b64da7998601ffd6469721a05d7cbd989b4c78ba7962ddc1b5424b74301fec0eecbfb36bcc2c169290d43bc4fb32c5cfb415f8359b6e1e248ef1f5910624ce6fb47b25adf4f849d005adde25a84c7757df66d4fcd609f67fd655ae298f06df89f540cfe3e6b2d8a1cba593a9f6c75317b30c529e06763fd89f9473af98868e3a941186293abcf57cc5650ecb2e21ab3a49be09e653b732d9f572e594a402267f5dd9fb4924a5a5320c9967379a5c774fb7c1e17092bf1c3bb8e744f37d939e2655c0e8fa5cda05afccdb72dca53d5a1b734ee569f6a56cfb9f1bec8b29e0747b495f9b57bc1b3)
(pk 9 32 0x48c78ea53091f2ffa9411bd95e21b6669fecd3573723229e281a27b93923e569ef22913b8a39490f16c47cbde2276c74f6269c2971f4e9ee617fe6ea54c71c35c64daf14139a318a436cc86b39a263b2d252ca7f5eeafdf602cd36af65b387212d5e7a7931a5c726d139fca5f396acd65d384efb5dcb56579ecd8c613e0de234e9ee643327e63ee3cd8b9290d26e4366b22f6953096673d2d34e5704cdef80b2b8ab62394f53090f4c133ec4b2cf85e02edd54b78f6eb3cad8326f1cafc3133d2e316192d39ea0da6b20208afb231c49a6e410e95f3113825042659b96980bd214a4e61d63c39eda3914949c7c92b7bf026e38531e971c9727770dc03db0d56cb07d658530cc7b2d5f8c7ffef26d178e9046a784c6c3593eaabc53cfb395ba7c8638ab80565c491ebb8e95c0b57c3556cab7df34e37565bca1c73d6e32c6b06eb1d1787f983b8903aaac95d9a1a6f0ba8c2fb72dc165375ae21f))
(pk 8 31 0x2cc052476b3f6530318b22d9b4bed9f88f0c6798d09890cc2b0c869d788663a870d369384e2e1d56bcc35287144b05e45a729f992e190b84cd3599d34fac135768cc6558342651d923e139f2cd689139295cafd52ffee853c2759158094f7c09fd966243e2c2dc5905c785c350e9f6995dbea32194c6605e23ebe18f64d1e3b32d67495f18ba255e69a3d6278b78829f49832d21a16c5f9e23e2f4f0c8b2f71c4f5f312cf4c76314a239291ffac71dcb88b9fd318cd8b17a630437ea1337cead5ebed3fdd36b779))))))))
(br 153
(pk 7 31 0x1714f17cc9b2c4ab4140e4899e0f29bceee7f04d95f92bda5d8b35832d6dee2dbeed1ff69db1d1f39917f629f991765430e45e981b8b47d42b2e3d94fee32e9cef45dcd0185a529b7bb8e3b8bde51d61)
(br 135
(pk 0 0 0x0)
(br 118
(pk 8 36 0xebe15ed3704f8bb96229b2d42676f95d3e5d3981c1994e7c1fb319ece5d03ee60c9d6862f0bd1f621dbefb577928256684fb3115616cb42d39b2dc23dd224a70d1c5c12b35a2b88e8f014921eec9becb17b844e2c079416a1dbc097685dc79193390b254976aa10d69c592207650a7d2fd64bab94931053e9bc0ed613caf0eab793e89c0ecab665bd6694b4a6d6e2b71c77)
(br 131
(pk 7 32 0xe39e2fb3e2db170b8f76b04ba71d22179385e8e054a651a02add9193cacb33f525ec5ad20becdacca65454f421edf4c5dac9b34ce9967b23d7e27245ff91eccd6b2e6292dde88aa5ca5c72444e477686b357e6b5e82c9387aedc2e04dab266db91e396c91ea5c2794911391ecc4546b8eb6abf0b7935badaa95ecd8b62ccbd1d541fc8ad4257)
(br 168
(pk 6 34 0x15b17175a2b3781c151d5313a2118adfb334fa67d3108e9e359a730507c865d4aaf4a536a15b8f45eeb71c556fb35667d3d039cc74911594cae629b37adc9e7769)
(br 152
(pk 7 39 0x18365ff9646cba67d98615b55edda63de2172b94d2434e71622d3d16dd48b17a28ff8957508f168f76af122c6da704b17c6820a8ae1f05d0c4f6d95b4622fc4cc27893fa8cae33730199c53d827318a0aa8a434424123b4e0f84eccafee15e2ea9dfda0302f2b7c8b5b0794993b1bcadcb729be8b3161419c5b589fd6bd4da85c7)
(br 138
(pk 9 37 0x2fb71367d8b69970b3114115de16bed47c631e45b70bbdfc95c0cb997fee186cc784d6df7c66d30c0ef72b85c154f11967e63c2db27d9c46d898ca2a29969e17788904f9e27ad8bdf7410096ef626642a28c71b53c151d4f31b58fecbd9c462f28679058776467838e36586c7205f69dc778b7c732bfe678e3b712fda38271518a65b4a4658389eceb377014209dd556e9b5e9f4269ec4abd6313b18b3c1bef232c9ac9499c1e2781ce4bc7b93ccb6227f5b8a0f2181f043ad8b7c04dab20758cc7bc55f496085deea2a87c84749629e50f9e9b1a3bc1b32fb1d4fb551b5cb04576584d7b38caeb64ab74f76aade73e0d80b65bb510910a183ef30e34a9edf41064eda282706ef5ee6e50ae8ce0a3e45e2d396cbac11322a927e6dd65a4c7158c04022e8605aa82a04f9f33bfdc3153cef57189190f304835627cf9f6433cfbd1ec1f9b8c41f3c8f7bcccc2b426f378fdcca4848cc0b015507a6d6351affb04ba39dfb3cad217b9966599cf066d8e39664507c8247b36090cb6a107b132cb30769b49752adf13af414e7166f)
(br 202
(pk 6 34 0x5922d3f643224fef12b85c154f09f1682ed7b80c50d5a482a0ff7916869922d4c0b08b17fbd99880c723fe73332cf7c7dc590597948bbd3e9ac2f0a5b37bad36b7297971c77)
(br 132
(pk 9 39 0xe79db84a91791045edb1c67b3036e3989484c3599053f8c713cad9e2a659a1aad46ed7b824fae3cc7ae5da747375bc57b0794c86a3d39dc3995af2f11d4f5982aa33b94e6c79dbbddc653024950f67760d7b0eec4b7cfcb34b4b7e3d3c3cd88eb05daaf69eaaf79918a3fc764dba9e4fa1364ab37b9dd3c75c723de63e733cd365384d937bb8e0775813cf8f55fbca1a3392904fadd409f3993681c34865b76816ab7183ca6a37baf6b3264e99e770a06db9041525a2d8e5f612731cf8f9377b4ca1279ad25b86a91881c3b25bcfb2beb35ec1206bf553795ca5cf7c0717699da96c910d2eb4e79b7b58344df996d3d324dd9ec124572cb16d95b60f38f99504cb0bbdd3cdb6c75ec86772b19e3cf2bb556024db35e5041911f66a37582a173b9b66b5ec0e526f2f136157220af796f4532b80d373e598b88959966a2f3d559ad29ef279eb2e5f49bacedd7a8f613ecd2d1f67cdb6985cd6526582d9)
(pk 7 43 0x47cb571bbd46bf0e998685f82f7714a639b30bd9c4f97a44d663ccf36d3d6d5e26585e2d4295255ecfa925d295e9cc0e1d6effb0b9e69f5721ee842b9fd7aa3fb5319b043a966190ee85c671f7a8c95d65312ab88f5a718bbc43b334f0484c1eb25e13e66534f3109a2151482570783e73218efbc580c23d99fcb3ef7b9042e059960319f696cfa0b95a536b77971c77)))))))))))))))))
(br 179
(br 94
(br 184
(br 131
(pk 9 37 0x63c73cc65beb7668ba3326feda71eb349422174a56ed308b34cd4767ea0f49c3d1db4844a2b91d58a7d8a99e6dbd1d6ba0bde879f60c73347295b5120908bd41cd9aad3e111b0b4ce4b942229e23a92df51eb355eba7fada90de61699c95727d2903af41f45359e5cb7feb933c227d59652d6be0ff33c22a55cb2d4dad390c8a8cf31e4e477ff66b95b84e6d5f0ff6fb2b11684e0e3fef4ca24cd453592bcc1ea3230e16ff7dcd99e12d3abe39ea29ad956607079f4bc7db96b2671c89c2247b30792849b42eb6abf555ef699ed935b50b4757a93375088eb7c7affccf178ec4729af65a7d59096531e1407c4fc7a8ecd9adbe110bc2822364dd903b4adabb57a52233e9b476bfed82fed98addbe7d292e9379596922b2eb058758c7f8666b9d442059677e5998a4a1107dbe69d5baca37ffa87f9766d222ab1670fff51696675aeb048aada94b13fb217c38a70a7d1a75bd9e502f97b47fa6c1ced4daf53ee581d65a70883edf2ebaca4950e08d5edac65f)
(br 161
(br 130
(pk 2 1 0xf09)
(br 158
(pk 5 24 0x3784415c8a8f630b717b6d386cb7cfcc53e33c4d54ed8bfd62362affc0b097181cdad7)
(br 113
(pk 5 16 0x8705517d9dbd52a393cee20330fb6aa13038084b8c0b)
(br 133
(pk 8 28 0x70d631183dbeed45bec030288bb42e86f7278590222ed29d41a2df756391d4588d0e539fc260f3b03b21111855e0323dda3905cfc02f38059e1d9bda72bcbea207bcbc466df2788d770fdf63a53bb414736e291706541147257bc0864782def74f8e93c1eed06c35a32f86aba0a01d8c8f6e867eb012cf7fd467aacfb113683ca22e9bcb363079ac7276618291d162cdb88c4701889914582a18ba01e0faf990e0bb69b675d8a679210f3f9e7ea011abbdee17279b6de79cabb4c358d2825a055f57bdc9eb723d97ec85a378ce462fb683e435ec8e01fa9acfe6182bb517a4b2b333c30a9)
(pk 8 28 0xe3119be23a197d0e950f3793cc12fabc47ef1ae4260cdcc1464c1392bdef2a87b30d476c1484a2cfde5bee3239fc230ff319e33d1d372ce1c6e2c349ab062d0e9522c6c07d61e4beb3169579bd5a5c6030f8358b71bfd6e9f1dc94ba333ce521bea8cf122796d46a24ff4a8d393762776633d49a4c07e479093b92b2d4f877ffc0e7f19efaaa715fe09552529b34a887a70fdb8b558a2216d40c3a9c9fddb6e13250380eff31e03d529f9c33ab0cc22da1a9d27cb387b21dfdced0947b180f8e4fff365a5d3e8ccf9ceca555563af72385)))))
(br 158
(pk 5 28 0x19c255f35b5d6676f4a6ca202ed379dbbd58ab7aac54c44605bff719b589f8f40ef51ddc7)
(br 166
(br 133
(pk 8 35 0x19b6e0523558a3b7095f82356eff32fcde752ffd4ab6186f031bc441f7a846f50a61afcfeb0848065f0bbbc0948a01e7e4a0aba03f2133ef8de13022de46bf0fda707cfef74db7ce8b759e7cd21100dfb061732233a8b8518c86def74d9184adcbfed3f8f9fac90b7af7be33cfbd4edab1bc2231d36748f650756d39497c276f87c2fb0cb7119862675929965144208a4b5666195746909a6b9e33dfd616faee084e4a0a235ba9e28c45e6df2e84badda75d5ac354b30edb6f5162e822b7a359ac21fd755840c6d02fa99e9093d7e7221689d66f72304cd814777a2ea5f3077e1c5dd3d6eb0b7c2233faca49f02ed148b9fc44536c39eea3a6f7bae6c603bbcdb0fdbe0f8be61abcfeeb3396e233ee83d185f9928bd4ba8b0f)
(pk 8 34 0x147db20fa7c0e05e589c17cfc9b135c9e8e8057bab3f3d1687bee1ea7b4bfc3deb17dde3ff8c22df555b8246d0c7995b83b4f32c9ca42d64cc5c6eb00ee4999f2dc27e728a3a6d073e7177f9c73bbdec66b05d26dfebd5c5e246d387ef2a7ba1767e112f448ee6183e4f01ec4ef735b8d56eb3df51213d0188c71c4a64daf157b060713973da6e309f9aac5f3fb3422f2ef6fa8c75556e1ee176821d91cf21fac495766a3307844b43ca3089bf5c6f2e44a780fb33b1e85f3ede85f07899eaed1eb8429646fd7558f41cab7f0242bfc7ff1c591645a1c55f7e0897180c17e2d3c99131d9560edf5b88d3e79d9a9b1d47771d9c1fe4605127a1735a8d0ef70f53dc6eb77845662fbb56eaa9561))
(pk 9 38 0x7202af4f750375993e2cb32f974666f018e327e98ed8d9a9bb21d87b8f4f81c2e4a5f8185dde130de17f377ae8166c9e3b64fb488de0e3799b8a9f1c9b4fe1b2bec65f944742e48bdd16ef4d939dfd6053787849ebfc097fdb91772019968b33c7a0ba4275b97533d1cd6ed338e366948ea169ac7ce5d54b3d48a76fdd5ff13dda0ea0ca2f7b1986489f5e299052240f630bacdee2f83c2d719e77dbbdbeff3688d3e114d9dd89fb856176c5d02d7e34f6ced857fe4df0b4f7c9ecedb0dc329c0459f6c868769a5446fe2fb5d7a4aaa7f98948d25f11c6923a548fb7bc2fb4efe76f98fea423df7585f7f8fe7f85007bd9ce109bd0bf0f1602c59e81cf0bbe26fb765c52798aaca47ad2661adef6645d5092cd4917a6073ce679912448bd22bf164881ccf022d45f2e80dfb7d361775ada8ea0a035bb781316d2332e9bde6034d8ea4ad7c4fcb39a3b9e7c7f5)))))
(br 130
(pk 7 39 0x1f777cdfd26e28eb266d8171637eaa8aac1525792544ae2cd1a62fdc22bf22fd43ca99892d232fbae3cfa659af7ce49ec6917e2ebc698b6701f16565d15f176634e2dfe2f594f85c2884a4bc4745f23d5f13b343c224755a7ee38eeb0b8c069b)
(br 166
(br 224
(br 133
(pk 8 28 0x9451088957f9946c317cab7a810bedaaa4dadf7d7eb0853561e33cfae9c457f2ab78e807632ac5d5983c62945f3cc9bcf9ec69ba6c4c29699a1bacf728b26ee599d62be736aadc30190deaef0786da6f307042fd57442e7c8eb345ae466d4360f5e98e254f0dd5ea3d9f4a4da1bba6658c772c3ab3afdbeb1c39469be9c00b397c66bdcc30a91c267f550b759c490ccb5bef94e516fd615d4393e9e01b78eb4f821aebaa3d369c14de375366bf7848a42d18cef34cbe5d4dafc8eb0806dcab314c36fdba2394e869f0dd0fe1)
(pk 9 35 0x1369b059ea253e27e439443bd9be1f66abef3256f0193701ada99e83d85a074b12efcf41fe1e9955816af3d3b82efe1ef91ba1e888379eb2bcac94ed33391c9736c1a8a374220f84d6674493de317247253d7192c6e847dc4d9eb280c26b2120f437212190b5eb4d478e1fe7a9eef29aaadc5f057681eb28ee7d33c0c030abf1bac19bcd300f29ff6eba4b38f0e0727995e6e336986ab29aa9755f892bfcfc7a23db46d530167629a19750084a7d6e0eff2a90e0712cf1b52d8994fa111d5c61b0560d64de2edb8dd4392c777ce07278ba63d2293e4b1b61ccf039bee4d3ed1944fb91ec62596616b104c38dd02cdd5e05bddc260f689ede3d18af5de3d28f8412e14a31f21dc3b5ca2aa1e69c36b7f4e4dd2cca1ec5dae10c7ddbeedab12e8cbe15bb40f628770bdc5f37df8f296374568737bb504aa17ebc3f5195fe5ee0a17f844b2b089d3dc51aacbe75fc4b311d7083ddaf73fbd78e2d61))
(br 234
(br 138
(pk 8 30 0x773ccaba92dab899e6181c4e12139b697983d657232216b34e5897984d83328bbdd64e5abe4b57b18e08b7a6be97580d7ede4713e773c0dfe3a074b05a7717e969e3fec66f83da55f5ed3e99278884b13c607fcdaea4822b499e0532075c89c232b03fcc7771bdc9fea4c93c2536f37b91c08b72eb789bc9087b8c56d35e3d44eff58dbe3fc3c262b6904e571f1d6103c5716609a50d3e1be1)
(br 135
(pk 0 0 0x0)
(br 156
(pk 6 29 0x2d69c599c86513cebf5e9b48b7faaae4fab76934da1d2c87e132ce1b33f8ea9f23ac8eee38be5d)
(br 133
(pk 9 30 0xc728d99f57b77b5c2753ae9de22598b49e6bb781cbf2ef2cd3658132360bd748e823723a45d3f38cf397f3b8554757e4f34e9a38a2ca1e8b349996b68d3230890dbccb1d7a61e42ee4d74d81d16b9278e9a7db5637d563b8208f7986bf0196e1e4f45bf808afdbc8ef41dbd9f1215f91aac11e936f806e46dfe1130ae4db385568b0fd70bbc45b31c2fac2a759d7c37ba55e9c7475878cfb7091da334fcc2130c7b304c71767c9e3607aac256e4345986bf3bc86aa13d69f22f7da71d5e97c13a7976c632d48a2e86cdb32dcb5ba124328e8abf926ed1cbd359f097ea283dde9bd769c6b85c3c2537563cd7baba136fbdc5deb6b89deabf232dec64f5ec38ab03b7f06e530ea2bb5d6a35d4f804be8b5c81ceb044271d6ac46a455d4fbb45f1d51bcc3822dd5d3f8be52070b3775d115b83d7e55f9a7d163a435eebcc236290b5241e67ae40e3ade1d473f4d7a31c4dbbccf078eaf5194edb485aea2c0eb910b9f1cf0ddbd0ba63e9c931839f4f67)
(pk 8 30 0x31f4dc36970dc82742fd58268cb31143b7cdf55a1fbcbf7b84f59ded212870f0dd0c82fb107b96eb36b4de8f151aaa5bb78e2c3a86ca117aaadc2df70d9a5f77b8dd6bd6b80d36b769f2778baaf4481616aabd4755ecd797b8c74385d36b717c066f7f88ca6271ddc74f9747d5c96eba79be75ed933e71d13eab26cd378485d892575fe246644f5bb3c09cfd55e611d088b1d48af9c6783e52ddc66f659f01b9c375fbe76985d7108a643b9f2ab3d887f81d8aea7ce6ea993e3fd8b3d81cbf274b00ec8a4b713f2c930d6633cec96b97fe9903b343aff19ea67723871bfc96a65ffbe7515c702926784b4ac8dd1dddb56790885cba8c75cac89da60300dff0e21d47dec60485fef7bbb54625f18c558a79aede31e2dffb7c46531d47771cba9f67)))))
(br 194
(br 135
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 156
(pk 6 33 0x1de9717160f2ea3a3b60a1d73968129755c60710d89b5ee7d09f16ff59b8460b8e2cda8765a7d1d03f6abd9a7f0b88ca6034dadc755913975c7)
(br 155
(pk 3 2 0x7ce9ede09b7)
(br 137
(pk 8 29 0x1da02cda3b2d53293a76bf79049e25889dac33bc0afd5e4a256f945ee61d5aa8eb1124cf36b17a8e9ba34a7d181e1409620f557bb87c8161ce16d9fc0c477d6ab1229fca49468a3ae4127c218b2d57deec6414d64b1303d5e7f55bbc09e5d754f704d949011b2bcef7b89a31816afb7cfe056af0c6fd155eb8827a7385ada49eb372dbc29eafb4f743d1896a31ba70f94ddb65f13deeed05e3)
(pk 9 36 0x1a40802066fcd7084c8cf5b723c117f335b6019287c112f803de6d91e0fbaca717deab7008b80d32870f3d5f3b4b8436b907e6c7991df82f5ef70cfeddee3a81f3532b9690780dda36d793d362f8901748b9cd099199da73a03e8d87db1e6240b788be3a76cedaea1d37090200fb63b7ce3a816137884bb43ccde15f98676e6dc6f73b766ac4393f35eab91d55ef76917d7b01b851c0be37447b60d83ac55f81f56133b7ee057bd36924f2394451f6d3769d24ddeb35cb482a3a4f4d81c8a944de25c6b7aa6b3fdbef2533125948a76efc7556b2cfcb75d7ce6f7975816e329988ba932da9262a6992a2a1edf442ecc1d8385d5f0198e1d4dbff8daba5b80cde5207df2de1c5d2721ecbb6ff027a45ed9ba76fdc8f6307781a4523f6d377baa81c9ef9c7af6dde1b07c948fc21184c3687553583f7e2fb3477b6b14b577b3f7991e4a177fec54fa3bfb6a5f392237d97694e7f3b7ee070e8993c8e2205855edae8beb90983e6b77bff039493cde24130104dfd9686c1f27a8d645f579bde556dcff7194dbe624bc1))))))
(br 214
(pk 9 33 0x1fc94b113d4adc2dfef12fb47af6fb816bf38deebfaa3a3386ddabd25297bbca8c49fc4b18ebd759fdc22b05b89de52f23ae18797ac13390d46af6f8b025ea11557bc58ac6e9e760b4ecd77c385c069b5b88c4e9f2e8eee38461d288a760d36461447a59a5d36c230f13abc06177ba6ca57ede2ee51210faa00d1847834df681e3af72ea3f1bc869b314d2870f81ec334bdf7ced0948d36df3e60ccd01a37f146ba5d5be3a1b76b853fe445d413a49d9b5eaba0ec44a425338228e6b4988d3e099b1b74983edab08d36f55f80f4e6908828488d3fb6b08037e5ecdbdcd68b14449469b8ee117085dee9f3592d9495bc094a1e3fc9b026f031bc6f9b579fcea4c25ee6d83cc163be01f586cf4a65b924cfc92da3d2e81c76c429b7d2091754c9f3279856e3b0371b7f89e3b25adc0f94b70181c14443e762c544e87b1ebb7cc208a8f6ffcba6386326e42590b62cf006936e497fb7c74a60a6f0897536aacee316692cdd1944fb8a6aa9976848ee29b3dee1187238537f9b4cfb3584f9fb763)
(br 254
(br 138
(pk 7 25 0xf5ca36a4a7d7733c0ecb4fef36f0261ac2e384c8c0913b7afdee9f15bfde4cbc61ff2103ac66faf0cb25694f25ae1609be2dd637b28def312c1bad7a57b374b85be110f0821e016bff3585eeeb6f171fc5437028ad464149654f963a915fe55e0a6300a2a01b88058164205bc43df2915442bbd2381e6c71c24147f15b7c166d9af775bc93c05a55e8fb3eb1bfd6103)
(br 135
(pk 0 0 0x0)
(br 156
(pk 5 28 0xe5b1ef8b4ca484c6e9042ef711a7c6394c06b74d9fe2717d64757091cba3bb8eb3)
(pk 9 29 0xd39efe5d612cdd43da641451d285b290463565ef197a1149e559462f9df56c44fe1b81fe42fc382d9982d29273c43a16cb087b63de4f1be6e7f794c828baf9b3c588ca63bb8e9f2e84b588a79593130863f9844b4228c4ee3fdbc3a4b59e3118e6e99786e36d923d8de42c4c2535d79878e1d849b49e67aea5b8c40c6ebdc115570e01b9dc3d853ca4b9f38f722596ebab2c5d0eacf0a0eecb0c73b071bcff598ba765fb2c6392c75efa48f631bc4dc6e6591e7c025f69d560b537b32cfd4234302343d98a47599df5603522b38dd5d01701ae823666183ec1aa8fe269b93f040ebd4a0a76946a20f9e7088ba76faa3d9751380edc5f385878e9e6021365a31d2132c8589ca495ee46d393e64526d21636c6e67a4956fae591c146e92d07c0eb97dd12dbdeb30402bf4a670539e8b08667b96b906e26f1ba670473c5d0a4712b2c968dd3e916cd42cb707d5613362fb4e2ea49499cdad3b967691b045fb328ef61c5c59ed363ed956f2ebb22fc5996accfee335a918317eb160f295585dee0309133cecd4dadc8b1ba8f6b709e96f8c18bed22c1c75bcc5b7dc6b7019e705294de51ddc728fb600f6c8c1d7b64e0a62d0b31c39eba8e94d3e5de1))))
(br 133
(pk 9 34 0x87b33426f332c848c526f308229fc5f47b04637d66d35ca5757a92d334a47633c8c15eb686e53a91546ab2499e04192383c6c114c85aef584376c91c1bacf9b8cf536621c2d1d6cccf119752719f3606c45de293045584911380b6967eaba1457e0f2331c3691de97a51b3d48ae16d3a3dbac5dc9c1e46a0dea73cb742629ef49114e7530c96844057126e967c1b1ba520e08d0c1e3b253ac8e0f558374f83e0733fbd01fcc23ecdc73dea31d67cb01faed38e78146eab27d7b8ed0e275d7ab7c8d3e4f1298e3a499b81d96f9cd710b4df4e59a9556683e9f0103f08e137d0c8cc304636b36699639fae75b96216ba65d149e69311ac29918e658e7acd4504525aa450b4824f0561c5df51ae46b3054cb5874e1371b24247ae0c96ef990b09ab2ac11a16ba31df3a5098548b460f8ee0842dcbc112aaf5ce5d9b7cb33a216ba0fd20da1ec68b)
(br 135
(pk 0 0 0x0)
(br 188
(pk 7 36 0x37c9b8dc1bb26474dcb2cb26f6604501b8ecfc22e16933d25ea968ff7acc9eaff90b7d248ee392bcca26f6b996cfccf1d1d429ac72cd67f66ae2461709a7d56f261b3f6f91c752dd67989689250f011426a457f8e8ff4b57526d959a2a4cd611259bfdc3a6b7bf18f35f83e423fdbc6cf45f29aabb56eef47b1ba3b90b)
(br 137
(pk 8 27 0xf5d24759b84e16095882fe02c6cefeb307deb305405ae9616ae24aa3158f57aaf5fbac0b6f8ea65eec41d7c3c169fbc96d3da1649f83c24b40e37487b4b36d7e3aa360c15bc3154b124b55e518504f6b7de44451b06ea94674bd5115b5cfe1e5e90b1d93c0a1f0e304c11b62c1a498c548c53c73c6e9dfc201b63de4f790fd583b9918ebf59eb3c865da75eb8151da3166ab0de08451c21f2790b51b5c117e73ace13d61d4a506c8f7a2f75d82965f)
(pk 9 34 0x4d81e241f7a81c2ef7056f09bc49e3798cde506ebc4db7cf89c11b781c9e96bf0182302c25ee0360dbc6383cba8e93c960a08a2481c265fa5032be24c46ff500bb36611bf81e2ef71d030b218515267f26d417362be040b314f9bbfc3fb1bd3d1ba1937abcc06513d238ea112ea4b4cf790a4b0390b5eafd827f89f484e1ecdc6e88d3e62e586d6ebbc85aff850e26c2ff8cf2ccb0a073d1fe777191c1eef439583dd2bd669a45c22f2e1024f78e42c6eb0456874ddee2377f594d556e2fbb4a450cfdfecb25aebf291e8e8ec6f76b6b10500ecc6d87037108eb3c65b8e114ba93e3b3743a5b85a5d4cb7fe913181fb71d21a651ed88b1c10b7f9bd8d142ed287b04532c6ebb4d60e1dd93296ff3a7c060a3752ccbee1d8c72bff0e9dccb71c645b4cacf595319e8f63))))))))))
(br 133
(br 161
(pk 8 25 0x7083ad95391d16361db667c069b2979be71cadc2d4dc1e876596e5e02456f4d80d6e473f85a392565e90a4c284acb3689e6937548ace95714baf2e175fa8a300f975db86c70811137ccf9f06da5b432f048be14c99ecac65f0690f02da230be227982fde1c97517a4662f018225ff50be74239b04c04cf789e40494febae5bb4663b408e919e4bee10ccfeed17c1ff533fd38741e02f511efdb8ef3491b6b786780c2fc7bc15c42353bddde304ec3ccfccdea37d741e0f8eb86dddb4623305bc063141f7b807beaae164dd59365f1d70983c569de467ae0f3b38b1d75cb19de467ae0f9b4746ced1d1986e546902c345d9044f36f63b3)
(pk 8 28 0x1c94fd9628e9f85bea34d51c9eaab4dd3f584be7af985f7f1543ddeb7ed05f7a6d495bac2e5f5842d8290d9addde6b97c3774e4319a9fa55d659a3287df2cc166e76829184c8737c1ba1405c369b349ed7247f26fe9716ccd25fc22aaf61ccef54f3ac5fb232667695f996022e48b5cd777d3f2cebe5380afc220f51769ac94d2f2cfc910390cd6957f1ffdc9b33167366b29dae432551b4dee5f3bf350ee1f57584d74e16f58c17b4a49b40e0233dea2125585632facadc46136f85f7b9f1cf1790d257b69a1ec2a9facc42c8c822b4d2aa4531dc560bcd1ecce0d7aa17853c912ad966d10f7c27228c5eb7491c9b44648a9fc3de81d372eac69f591b))
(br 178
(br 135
(pk 0 0 0x0)
(br 155
(pk 7 27 0x2bbc0636a0f238e57fc7acd8043c73c9e0b94991ce95949c107d831dcf559169ac8e035ca64accbc63fc0a56fe1ff361749324583078e4a5a48f7ee13d00acfc745687691ccdbc57ae101df27338ef3d048785c4e4a4f4df9849cae33d1b5953999ea831c80d5ed267f04ccbc5c24a670787aa23a4717af4a5244ca62fbb56e6f)
(br 137
(br 138
(pk 7 22 0x3bdafbc496398acafcbb96445bc6f169946c37f9b49f47262d30f12ef4d20fe11bee4126f05897e45127bbdfe3595816f788da61b4c6e15efb80f47b2d3ebcbdd64297e05ae594560fe32c80bcb5e657192dfc4f47)
(br 152
(pk 6 19 0x1946d9e7bd5afc335119e8e79390885fe12ac5355e9fb432a9e9dc376845fc12ed0f0470ff086cd67f0883f4c18fc317fbc6b08de9c376af41ed3959dfe659272c8529)
(br 171
(pk 6 13 0x3fdea62ad3efd3fba024c2df512c2d8f6416212f4ef46f7a919ca12cfbdfc236b866e69af1f752d27)
(br 110
(pk 8 29 0x1dad30260dc5dd2eb1c4bfba057f9c37f9c3bca6995b1182e1bb18f609d2c08a9cff6f17d7216bec4e0a7f92dfffdd2ac0977024c3153d2d397450beed25a98ac91d218e9a49a7e7bd18cdcb90452c3b18ec10d9ffbeb4c96489ea17ee8b5024c06e560dc63e103c317d44e8e5594c222b3938cac70be47d1f7489c47b8d2cc11b11ee33ea4bdd320585162a5a39ffb86e14dcde3946e1b369f58c8aa367dbd12fc92219bb4ad9e33cffc67e94b245ee33ce333d8fa9952109a547656699be4c1132e4c908729669d57c3f395623a28a77a24222fba235519b8fd4c16919ef5253393df6531ca5af54531425c87c866125f017d4ac63dea8e488a594910d84d7a17cefddac0919e5af)
(pk 8 22 0x9faeb97ce0592864ccf5c5399d552c67a453e7f502d73a4cf2c721b4d2426a455c8164be438f4eba3995461af4e74be17c48de054be725584c95e43c7ce9648b9692f229f29564739531c7c2533851c737a157aed20f60fa84d7ae134d7a06e2779ae2e3ed092b06c432fafc243a67bb4dae3f7139bc1495e6d35ed780de51999ea71212f86de75e279b8561cf39254dc364b1d84bfc3155436134abcb2b8d5e239d89cf5bd08d488f1ec2211a59a6554b09b289d2123242d2ad395e74222b25afb4dd3c0aaf7f8757e2b795ee9feb8aa87849949e4abf0170a9b1)))))
(br 168
(pk 5 20 0x3786c04f46fcfc367a029edc4463b36484cc093d4b438c717ca6b75576add2169525)
(br 138
(pk 9 28 0xb1879fbd4b5187e221b7890b8b1cfe3d5645388809450d890c5909fcb50c26191bc472fb7957b8fccb9e51848780b7783f7c0a2642b7de64b07f7822de2b04b6bc9e646b22629ccf29055ff844da92af0aee2f57884d64b9fee4c90c725cf7880873de6f0986c09eb8c1999bd74367f778612ee7af1e8f63a85718e417365dd1c3cdeeb95de25bed346f3226c46fb27a830bcce7e7f7b92265927a80a7fe02e3d77d4487d6eea0e6de61358cac05ca1e022cdbede5ee4f778accc2da6be680dd464b49ecd29cb51d42d2726ee405a3812da5d1c89d2c4d95919012386c2eaf7984c91bf0180b78a46473361249030ac4c1e4b37de857d8c01c90a0f25893f825bc139af70b4dff53b890886c3655eb4d7707cc784c02df36563d7c9b5aabc9e58c2f9af2517d9bfee199749e059442efbbf3ec6f9b174ade49eb18185118afb09abdbfcc2335e05f78de130fb2ff011c840cd846d709f5506435ea8c33af057dbccd21ecd79174443fd9abb657eb1d3f)
(br 131
(br 132
(pk 0 0 0x0)
(br 175
(pk 6 25 0x7929ca2d3a2ae96a4a79ef7984546cd26edcf112090f0a225c3779afcea28b9111faabc361c836c6f42f9594bb50e7d)
(br 161
(pk 9 22 0x1f61fa8affe6cb7ef28a3688b2d609f6742b78dbf696e3bd86566e7b2d1217b7d2b174511236a390f37c116ff7e9cc301a2b5d820fb498bd770780524c781edd4acdd00ff15b8c50fb48fe2b859da1346778fb5d9b69cda439db2d26c775c2e375c2c8f330187bc21bcf363b623617adc87e401923a96a6194e121848cb70496fcb717c8e48aa8304f6a4825dd4c79da2e38a25243f17bc544491cf7b8a3308ae83ced04db9740b7d91f462ea49d04bb48c282451544cf25a06e395d1bac1715a48a8612d428ae84e5a4d919ac7507fa9f398c866a4eea0588c8a8a66cc7b8f7f9da2f3c53663c63c7828c50b2936bebd4118f607adca476b4e6d72e6ca7c49b13174443b464dfa89b63c5cd397428da85615dbbfc216f38d80a6bdbf79a76183d465d7a8145cdd26c6274bb822ddf11794e0a430883e1c310461c665d57c3fb702fc9e2a34a5f)
(pk 8 33 0xb7270495e72d498f1bacd047a9cf6cb7d425ffdb85cb7230a7939021b0fc9e51e09d88dd33dbe5aae2b90923f5189782a79395b9e786af60bec7564e6c11a31ffa644c98ec78bacf1c872d60a076a813a8cb525bafc984175afa9be522f722b965aa3da8c917f875116097c31485fe3613abde2e28dd368336960b8af336a30bfe252184155f30c95e7ea693a8e59a11454031e8a5bbbed333e6dde5aaeb4e33799ffeae29e20967850be221b17add5ea27d017f8a1d66577d441cd1759e0a454ffcc790d826d2d51edc51d9155cb4afc3624b7af18f7db26f86fccde97dc3779b488cbacd2b0b8be0f9864a436b816f16f84462a31b4989848abbc4e0251db9fe52e17ea1b5e8bbe4567d11abc3c090af20f22a513eb7c2e3960975261c5e85ed))))
(pk 8 21 0xda55b2595f8f39c8176e5d0495abc5b98893b8e966ac53176ddbc7957db8ee9e176dcc5c6391d37f4afdc794c92aa3c92eaee7f99e4af202b743b6f2c99e24a459df3a37fb887aa0a9601d78cf2f19fc6d70cf3aa7825e4391bc48a6a733f33d5719fcec394a024cf2961d42b12ed7979c4b07f7764d5ec18fa561592de727bc974a4c219cd1437a1d9490bd55da4a4b3f84b3c950480f3f76974cf20ef93733d4dbe5)))))))
(br 157
(br 196
(pk 9 40 0xbd12dc7f2dbeeb32c7dd4b6d306bd6d4d3258cc8ca8c36122abd32e3dc52390de472ca765936aaabd46e585ba62c2e2f046591d007977a209785fe495293375659b69876143f3307f5f11d45e2cd0eeaa8afb0cd677c560219bef3bfac650a1e597da7e0ef4d0ed75e8ad9ae58bd364f0bbbdfc4bb19a606ab4fc05be53ff2e3b3596b8cb5244e59194c74cb7ab4ca7fa457d3f169bf2a9219d92788fca173f8ca5e969b0bc4965f4940607438aedcca4b4361789d7a1ba7e0750b091cf6b97a38961f2c7a64a6d9f0ca5f6e7716ecda7e2372de2417d90b03beb4fccc2395257bc3ab7170dd69fb4d4ce58d83dc6f7090190c774392c95743bb781272d7216867be6f09cdb5c4602d03958138ff572c1f094f056ff477a232726d1dde615b2d94d35e8e4fe3b88c8ef57b84979cba7e0b8781713def586c21b05834936bcd84c968e945d6f35d027d49ec1bec363b9967c06b2a7e0a0fef0bc9f633d)
(pk 9 35 0xdf967d6eef5553f07dbe530b33e476594d7b1dec6eb0517b2992b9647658e7b2b7d4fce4390f52c1b8073d1dca6d3550507d653c39f502e57880afc0edf3fff57b84b8d364f65bbd3e63dc53eb4c9296032c7645d7ecda6fd20374fdcb5ed25ff9b4267c1496f51dc06d25f1967d97e2c659a716075bb2bd4770d8f66e0374ff2afdae4701f4fd36131dbdc2525f3b2bbc86d729f93094fe24c4bd67dc935b511bcd837931fa47a0f67c5f7a8192c775d1970e18f7a8e516cb21ce7a6ed70cb339f07c072a1ea2c26ec92c257b759e8a4d3eb743add4abcda4114661df4c093b8259b6e7f29a64b27daa09872dc245c2d0eaf9c1d7e27a3d8c595d4dd6ed349343add79a54115a4677fc47ca1e9cf14c2d13bc57e474dd3f38f1ec5b2c459191d48e3b8f4bb7bf517cac1f4f418e7a4640e0f71bbc2eb72ea9f70dc4c252eb0da9ff2ef6df216532be72b29ba2c7d8722f48bc77bd2c61cb3dbd85a1777bec1f75b7ca663d37bd1f5e5639f39764f55d43b48371622ef41b87a770ce572d))
(br 171
(pk 0 0 0x0)
(br 165
(pk 7 36 0x38b1670efb5e2c1e51b4e4648597c722722c8be123205f7845eec47517f162445f093deed3299ba258e7ca8d3557788c6ec5c3916ceb76685c2d4dbcccb17bff2e96e0e99dec95ae92390482edfa489d7b3343b7dae4a9cf4c9a74d72397cf36c42d5e266b7679d74504853585e5fa7e3ba3b8e45e5158c5a4f406bd)
(br 113
(pk 1 0 0x3d)
(br 155
(pk 6 27 0x250e7d15815b112475593dc6f347a7a8a63eddffbb5566b2f1d177c854c86598dba4bc9860e0bc369ba1dbebdbb4bb6ea6f73b8249de1d9c9f95a69f691eb845f5eac2bf)
(pk 9 44 0x1b8b1db4c942ef701f081b8b2f83d7e45f90be9e2306e648b52115bc3be722ce5ffb961689ccb4a99d1c5e1dc2f13b858b8a458907b8c064597da613b2c9e67551c854dda41aec471b59e5c6951db4affbe72574d89aea73f38c27bce30a38eab26edfba09ebf69f0bec76d2cf64ca4c9ca8e5f097cd68f32c6277f2d9e2c3117dde33daccb33a562dc55b53ced77dd5c8cce411920b8cced767c5948ea79c2d5ca54171522ccf70938bcfaffc2e87088eeb7474b13cf47084944e117ce131d326df689707b791bab878e2c1fd7922058442ebf7feb753f1dce459685a2706df4318b677084b8e2df67d7fe030b816117ba9fadc777ce3fe16abcce4f798e59a79c769bb4bc4057eaa14cb1ea564a7c565d58c0e6f58445817e2d9fa4957d22f8f19ce48bef02ccb62a990cf8b28f9639e374cb35b9122c6c2e873ce3b8bc5616bff2e828456e8e21ccf25845563a0736b8be40e4672946e3b36cf3e7e7d2ea54753f8259e4f0499fe6dc05e721467953badb9e730cfe5d163a376bbb422ab1591e64ee63c37567923a5ba9825bc11f73681d558d8d3e0067ccb78bcbcdbeeb3ba2c1ed25d3d70a9fe5)))))))))))
(br 133
(br 160
(br 131
(pk 7 22 0x118f3de17aa4cf5ab60c8677907bafb14db621b793388d9a65afd660ab2f5691cf518e2fbe1678999ea77a8ae55546389296abf61b946234abcdcc070533acbd4be78848dd0c24a168285d2a135fabd546985c3695ef0203f9bd4717da8ce737)
(br 161
(pk 8 28 0x2ac85f78de237baabcf5df6559c5632af04a25597d1ec2ffce291842fbbd66184ab824f69ceb48c782eebb6acf6e10c2b31d43caa7ce7567ec99bc0c3743a9da1ec2d36c663a9906fbc9ee1189d5e5f7628e9d6a24376974def30420e616fef0788f3f55265835f12baf485cc16444f07bb32b1a1d3ea36085d541ea4020f3224fd7d9f97db464ecaee3b6e00617f305d2a6e63ccb5ec74049ef7c133fa84beab33faabddde4f4f99e54957583d669937abca4766586c26aa9f2f)
(br 117
(pk 5 18 0x3af50d9dd59eda5720faff9cd66bdb8a274f8bdc2b213)
(br 165
(pk 3 5 0x1e64f4a88dee0f)
(br 107
(pk 6 19 0x3a46ded2d3b86c1bf039915ca65c252f14f0a6ce98391d74fab09d56b3de4cb84bea9326f7092d57bb5e51ba1c9eeb77a542954490d9fac549)
(br 83
(pk 7 21 0x3bc716bafd9eca4c785a0a58d57f380b5d6369a785f9f01f8566922b0617c3cd3c543d502fa16c1179e7e9218385ab30570a6d4abe603fbd7ef17ce4f0b4a415e725e435494a8b84e0fcfd61)
(br 101
(pk 9 30 0x1a40da669fba33d58e478a778151826246731c0752bf19ce9a53c5f0617a48c671ee8064f17e7c0166bb55f8493dc3118bd9c1d406949bb3ac62332dc569e919d8f07dff0dace3394996f309babb54f8c707f0ba6103a15676d9de0f951cecc5d16863a4eb4f11bcc1ed377919348176af1178ccce870ddb30d9382ff98476c1179ba9751d07cc948a3bc4748ab94c93c636eb4e49ff98beda9f2ff8e35603fce0151aaecc537e0e2a303b68ffb4ef526740f6ea33cdc2e74ef3fba03e933b4c99521c41eef788632644a5f9f1b61cb9b30193974608edc8a6ef526c18b42f80fde524dcebcc466d85b9a2a934dce784c49a8a405377ce0fbad7e070df081ad993bcf58cc4ba9571499e15fa1c29565225bf09018be0fbe71d1989e3abbc6612c180c5f6733dd08c077371925a6263f48da63f86d39de03f30bee4575d52633878a49843bb326fa60df144f39a64e78710efbc06252f81f04893156250f5f83abd5f3ab4dc559b753eea644c7b4e0252b30b6561)
(pk 9 32 0x31f319db5c1936da7257d8e21beb0792a7d46f2ed1d029ff3ac7ed387fce2261857e1cdd7e606b1d95c956eb58d3ea33cc28e24a019ff69c74d400eba4f7bec711299c713af3d3ebf2481ac61ee82e9586bc1ac916a370388c01877bc03d69bb85899df7736c86cfdc2232370ea37b958d821d9b5c370fd837983e0f76b044a67ef3752943db841c60fcd1148dc7ba608b83dd18977bd3e266a1d0e66bb14301aad09359f78d7517cc944c2ed233bc7593399b9e184710fd7ea3118043f8a77bac46e1698e9b7cfb2951629b5e20ec109886c783e021187beeb8ad339159adab857b1d42d5ca4cc88599cbab30bafda6e1694a8500fedbcb32f046ef077153e1687ba3bcde9b9a9ba81c8dcee48038129ef993becc6f4450de6a15c212b0bede73406b5e04b1dc2e1ac829721f67e63c0e3317b3d85a529e03bb9cd37b2d2165d5987bae1222874294606f21a8901d3d86a4e60d92c7549ac204cd315dee1b3d98f0b45e525f))))))))
(br 166
(br 118
(pk 8 31 0x69da4b5439b6241f07a8c71789bdda52e1adcfeef27bdd7ec1b4c747894b84ceb2993a39949c59a0e213dd6dddc157ce5a9fc1cac70f06fac730f8d73adf1c48f82b181eba7586c1f120386c1e674f92a1da4e64758efea8afd3ae20f1d40e0f33d527b6966a4ac99adaaf143779ee19fd66b0d1974b3032a89e1c24670943da6e3be03f9a9e5ff68156bb4c8c9b6dfef1b4b089efaebc94feed70eac08b181f34ab030b4deb72afbc25023a675c85a12b0b694b86f743304986dcfe1ecb6a04993efa36b22ed0db838333fe17984dd403d2233320a12b69cc1556a4673a4c879bef3e50044661c866713bcef308ffa6ab690b419149ecc640e0fb86b2f765f5)
(br 112
(pk 6 22 0x1631d4036379e75d6ab33f270bb11ff84abef3ad9cab0f9a7372c6e613c39b6237a84658c08532aa9549e8ceb34854a9f)
(br 107
(pk 5 20 0x2ad165aabebd832431cf7d9bde46436c8ce9dfe2ed5157ef56558d3ea3)
(br 64
(pk 7 27 0x130a944d777a85acd43da648cb4e075eca2ed03ff755e8ba15721b6bdda27609751cc3deaf1027ae5ef3348c19dae04bbde05465660f9b6bd255fd5029d09de236d29d28afd6562bb48d955e7f496686d91b5ce25fa180784aabaf30983e0da0fd762f301ede4524d4569055c2609c431aa1357bc4e9741fef6f08d7b3eb1824db468b)
(pk 9 33 0x6543230cfc3e3790fe6da07d75432bf288702cb0933377fbc4343e9873239263392df82fea1fd216557f7b861309f7dda92756339c34ad3bcd9abd69a49afcdf5470d7446cd768903eca625502f569579cda61e0da1db60cf6eb3415c8a3a934bde150e19cd9c07cd7af7b4ed2bd37b4d7e5d7859be4303f2dbac608606968c6f07dc5162eaa957ad95637684fbe860a374639b6d0dd54957770b10c5df36f82837c2ec51c4bf9bac625d255b9008786ecf95406e2465bc6f0715df36570b1858092abc5c07cd3ac3e7f45815a62776a2cffea03752589b42e0ab2ca46c11c5454f83e136f3fac6740f9911d4fac84c1ecb6e07b7d163aaa23ab00f61bd6518cfef9fcdea8b3e7e1a183e8499a7c2c7f6d81f0f0bbd68b07eacaa550a21b7b4c616ca7f7aa2c74d30fb74eb00f982e680980b101ed826d21b7a2d9a21bf918c3c1557a7efd7)))))
(br 125
(pk 6 22 0x47a4a5df82950dae59fa65631c98bdf5c04e7bc9471219b69f008e755bf64a22fca147572b4b4f84b39935ae4be65fb055f9a49c0e92bd)
(br 158
(pk 7 25 0x1cf47039e7e905a333cf4c273aa616bfe793a01ab43a4255736b46185ada98f0b00d14beb1447fb3843c33176909a7e79f317b4fd322659bccdb0fdaeb15e791d9f96aed1cfdf285f694f3e7015ccf51c97c768dd5e52b94385ad2ce17ecd3ee132e7ed35e8cd9686dfc6b8ef17c2a3b48cc67b335f8a03aa5158af20779bd49c7983f293d3207138be7fb7)
(pk 9 35 0x1719bde1273258733b0476d379996c1b5c740e2328f4b861e73ba82945d7ea1cc3debf0b4a5721b5796a122376d3f09a2ca7e33aa090bfd80a2ffa8187fec85f7afb866a8f7d66275c8eda615a4c64f5177981c9ec26b21bb704fc22fb0537232730bac51d36928e4cb0399da5653c01b9836f98db4e3b66fb32c95c275fba8cb1a783c8e1ce911805c8b4f828846283e0da9c9ac36645e791eaf96adf43a65e2ed232cfcc151042525f0e59b56d4fa6583ec966ce76874a8b32fe09e7f6477085fd21f5b548053ea96297472fb69c2d05012c878badca31d7f1a70e7cd4675ad5e7177056e23018fe9e6ebea8b0867898fa9b7c948174b437185aac2eb2118c6f047652ab58c15a53cf365966a807f601918ce67f6665aa807b4fe4a170f16bee00821289b6daf2b751aadf67f2199f87843767e0657bce01fabb4f2a5ee5f3ca3f0f2818bc80d93e97c58ef71ca6728e7af6c99accb33965e769096ca785a925952b90391c2e12235bb4d9aa7f3e3be9f9f48eaa4fbd)))))
(br 135
(pk 0 0 0x0)
(br 137
(br 130
(pk 5 28 0x1d7db2af14b5194bcc9121efbdc1f29c0b67ef292395f8e9ccce799584d66d212b2af)
(br 177
(pk 5 12 0x37a6325aacdec595f75df4512cec4bf17b8ae367d)
(br 178
(pk 9 24 0x5ef1399f5c364915aec7b4e3135248aa52cf2699f5882eb1e967677caa49de6fe115dac2935671ca7b02d786bee7cf0e12530d6a2f7b5df744e677b9cc96abc6a9e25fd84b4f04fbd58e5a9a58f14f0bed7aaf493e9e8df7205058ac530f7956c5f751db724a625d3513d8170d4678bb47fd770d190d4d74f65351bc467a71729ecb9e33f23bde23091ea709ef8458e626bb7abe7feaa9e27a9830a92d5dd452ce3331c7495de1afdd404eea7142947373bce4ce2b0c7e19bcbad6f301f4af31594e5d35ee25370cb8e9c672a278ccde244ffb13dde1639385a5d1a9e817ea778725d3d3cabdacaf3a2bd3f862bb193c45a31e049113c6a6b1b3c5df0e12d3c489e873592d2306c6b3190e31d4cafd713c93da35a5bff3c61cef3d3910d5744646ced12ce358f7ec489de4f35579e30e12946bf79a48cfbac7093c7dd31846ce3d29b7863d1eaf05e5)
(pk 8 26 0x10fb431436f2503e15c6eb1eafc0dc6b2d4a2bf29c5d792ba6e0c6a4d21413ed196f90ad1e24ffebe9655c387def05887ef2b8db6b51d53b55ff71213062d052b694fd09b67dd3ad32af4e4ff795faa961e54a5a9c0a957255a4cc612fdd31eb028db84fa734395d3c3176f79462bfc3ff9d7c32ffb5e55cefe33b4297b28bc4bf6225bc6aaef4c69e263ef27810ebffd41f7a8449ded73ffed6ff53153e89e4634b6b490b55e021b12d74f38702dea1df8aa8df5f1bd1e026ae1b50b7d46b546e02f1759f4dfff83fed0faa0d5fc98398c76d0890ec4b1b379f5f39191d69011f7b416ffe4c7ebde57dcb35f7c63e5fc62abaaff19daf13ffbe5))))
(br 130
(pk 0 0 0x0)
(br 161
(br 160
(pk 8 42 0x1e214c78160f87ea32519886e3756d4eca77684ca22477a8428b8168302ab8cc3f621919e20586d510a3dbec1fea3882e5f02a98bb6e1c40be68f07742535a89466b70cfb7ac12db4fc3ce9fbbdc26b1ddc6af78b1ef536bff0277a84ba6b1aa7c0eb75999d648f719b4b51d945eb8a85711fdf4fc3f29fabd46e164377a371aaeeac7506515585fc9dfea78b6928096a3b8edc6a1238e88c9e4f7ae0b3a7e8f0d88c9e3aa11992bbc85b85e2ab244073d85dc63b8ecdaffc6101bdcfe926f55)
(br 118
(pk 5 26 0x3b5e404863a732de8e9fa375dc6a4f369e22e39fa94cb53fbdd5e6f550955d98ee47)
(br 138
(pk 8 28 0x3783ddec1886fb1769ca70d8480b786151ac60f95cf358c2e90becde21abdba9f9e20f7f3d78cb7331bfdddf6678bbc12269e79177b7788d9634f32c2f5eeb062b18eb85b52424d686f54c919797185d6206e21d9a3daf613144a7a33cebbd4de2b8e143eb4a3cfcb969f497a83e136bd7cff6e25d09d6b36b87bdc4c9fedc75e7bdd632bd79d66d7fe9213013fb4acdea25e34f353c4de17119e26aeb778612cf5eac5ba8dbe0f3793ecdd672792b93cbd9a8bcbdcf8aeb32b1ad961743687bcfd320beb83672c4f10bfa966571347)
(br 178
(pk 9 39 0xf1a0c3660c3dc78cd5ea32d69fae25179e0dfdaaca7ee61419b7bf5d1edc7aace94fe1cfe539bfb4a7ef11d96a3b9fdff8c24a53f6b7ba375ddeae315ea8966f317145ec181977531db4fc487d78f6bcc467f7b944f10f7194d777af901476dedf4a233a7e0911fe21b05464e71c53118ef1a7e6b1ba864dc8cbcc2e3d82e321b52445e6f310b4d6722f53cec55ccf11847d789e27d0a3e999e2a2b19e65c7ecc4dd028dde280c26243e3e79e2309aee6763c5f415630543f7992aca4815934780d54dec54a6a28aff6f583d838ac6187ff77a65e491322e1a0cc9815f4d63a94fddd4a7e3742d1d41430f1e79a0ce452447cc8778a9226f7afdd06327df2e3c25461841082a98dc36b84ca23a1f8f53aa0f60a8f20f6e64a519ff35cccd77df6d3f0a4169f853e4c20934c92d8ab8f0184cede786176ffe0c377da7e47b1501bb9e185e7d06ab9ec1df171e0dab9ac6f5019e3de79bbc6c24574a0d9cc2bd762af5090186d546375de0592d937692a3cde12d3fa0d54a7833cc6e57bc9dcf3dfcf37771db8ae43f1bb51c6bdbbff5ec30bec15369fcc796aab013754928bcf1cccdee9e231ae2731ff6fa8f5de4e3d5cb579e4aaf171275d0e5d35)
(pk 7 31 0x21d9dae0abd801f92ee1ee33fdb809b4240f0aab4fbdca63a6a798ef9e51a3757da7ffcbaf3d5f57a8da7351c80b8d6466ab369fc9475eee60e40c66c1928e983536f1bd27ecc78c784a381b3bbff3fabefb2d4c7b4ef3c91011d23a79ae279acae755e876f98f71bdc14d7b7090780c60c3cc7aac27cdf64ae28cea9e4bec67d7abc4cb)))))
(pk 9 43 0x98cf10923c5e33fb09abe50acc283170a5aa3d817ec33b72dce3fd37f155f9d6a667b5757fd47fe8fda598d812bbc4ff4ae6b59abebff5b90fed5f5668bcb33aa111bbf5c1daa758acdbfb779ab1d72579d0bced42237795cda508bf92a8cc9486ab795c8f53ef3d98afc7531ec15c9ad07b4f8b51d418ecdabd0d85d66f12f9fd02824d7e184be3d5d798b55098a21b9b6756b95f571d11bbc58eb6a5516bade42e53023ed6e88a5f5d4dd721b564dcb1cf70b057ae662471186ecd6d5d614d1d961d5fff92ccb3739adaf0e83d873db849cc36a0c2ac8b53ff73acce251a3867c233f97ab36dcf3ed2dc6d404f5d716a4764c36b5e2dc2fd555b999d3e3d4ea2c731e53bb7aefc5ac1ec2f8c23cf9b5c90adcbe4be207b4f422ea98b947f78e66263d72c997e8e29bd5cea13850b010c264fc507b33db535c53bf1b15dae462dd6a27fa2ea24ceca0c05d6fb1736a93843cd9f092975a6e2b970efb32d654196a6b4f9cdd6d2fa2ffaea545ee129690d773aabdb12166732c36ab92456d5e42e0e2ba7e11d5e95508088c2f4fd1b86d3e62f2535eac9f5c2077f457249ef73fac6353792c77)))))))
(br 137
(br 130
(pk 2 2 0xf55709)
(br 160
(br 121
(pk 6 20 0x6b3af25d3b64d35eb89b679abb8f4385d830539dd61d60c8cb2862eb4bace71399d722f71e950723c269f)
(br 110
(pk 8 28 0x1a6172efab8d96b5af616bb54dcba967cb7147618f3e927195c6276b918ee59c8bff79a7c6cf759bb50b5371d8e7a49754faacd43b070c7bd6cc17070da813b33aadab2d46ecfd9ad3671376769816871ad4a5473f4470e997473d2a075ccc81b1a85d6bb3cacd293169a7f263ac33f6b376ac4606eb36776abd974c582951a92d69b965299d24b983ea2ed999cc53e4e6884b84bae71ce33b4c9d3e352eb84299f81a9d57525ba2c139c135d1af4a481c3b4be529027c33107da76509cc4eccead692b7356a13f0e762733f521462acd7589c26756913da90753bca55b9cabb88db31cb6a46558572239c364f60b4b84ab5ae9996ccca3a97556294f0eb663539c3bd314853a491d708772f6867b5d624f34e51aecdda73fad9)
(pk 9 36 0x1af5c64daf485da7d6e1991294c92d71e02f27385c7436671aecc269208fac26abca6bfd8768f8c3af37e344e87ccb5e7ab4fe61d354b9f39566b9ffe9f0b2ae2ad387acd717f51db2aeb29f33298f2c35f09d8d79f86c25c0c87ef274ab0fb5f0e885e48b39aeb9991ad2a3b310994ee3d5ed32968e4ce71a2d64b59359a5532738d5ea17d2275735cceeb798708dc2265afc28f65d75bb56b5784746fb39cce8779b6c3cd990e52d66dabb4d32c989d24df3e3d75c2757497084cce9f1aac211b78510faebf768db70948dfd6bb9155f96af22729d9a46fb14f5e1d352afcd3e134bd90b3d70bafdea32ebab8756a329df307ff647869f455c4de525ac4e73a541c1d94a6eb3b2e3c17956c717a7c0b5ed47593b22709175de2b6a4b55e63db1d375c8bd2a93a2d25958474d7e17ab48d729aeb29f2917a54910a4f8bd2ad8ef571e0e7a8ec0be5789959cdb2cf842627d718ca837d604d9f4972a4d7cfc48fce4399fe9b23dd5eadd2871759f4a9566a521b38a62a336d1ec6a1f94f0e88cb5ea76b08f59d733fa0cf50a7adc4a735ee4ce1718c3abc6bfab963b35e90ed9a7f4d3c6b59a7c1721b89)))
(br 105
(pk 7 31 0xd1eb311ac72357ad9b4ca5f75179de30bdd6d5a2de435ebc534a285da2ba174d55673cc61b122c78b2dd5c7b285da201f755ac248f6a8ca3a157c7df276853ad3c3bda7a2a1657a989a87c7afb)
(br 121
(pk 6 33 0x9fdd3263c7417d3f50b572af4fb86cc9a235590d969885dbfea57790d5742d5086d3e7bde99da5acab871d9f4e1921a89c1ce1c1877ec1426054f2c8d426e717922eb)
(br 166
(pk 8 30 0xbaab9d4dd7216b963c50fa25df23949339ce9f5eb484f6770af7289e9a65b931953ed6520ef315ecce3fb497df08aab8b8f7385750ebd653190170cfef36b719342df51f753ade379e8f557ca3ed76a67798eb26929bbff69af59685a02d2075578bc94acb5d08f357991f3a912ec5bc7257651ce11154e8f0b34e1e3cb366d25eac8edc2cd294fc91c3a616b9692a139d66576571eba0b664537268b2e4c69ab4e4596aad0ec4729ba6572e347cb2ba16b26d2b3f537309ffe7e9e37a7d1badab2d310bbd4fa0fde7693e9e1561)
(pk 8 30 0xc93400ed69b957ed34fbc4e771bc8f48cf22d6c9accaf54b5a64ba3c73dc411f6a68bb0e9f3c4262759ab0e226fa9c8a2ca0e3def07c6fd7592d48f56833de0fb4d0f6395eb8d7ea32afd53eaf1e9af0eafd53bc26f5173b472cd1e9f4c7b2d4c8ed7207699ac31fd7846ea6f13ec167b714f3b4e093797ff94f236a56bdd46f35c8dde767ff0e538f57977ae5833143bff3ee529f265d0489d91ebfd7f765a6c78dccaf20e9939c4ab757b93ab83cfd44f1f57668f564a702fec39e61bb26132bd5674c4a71afd5a6d29e3d7b49e31d1b8d6fa071acce4f4fb8a72231d1be4d9af70d9dd4a2cb5324644e699ae54577a81dcee3098ae071d289d97874caaefb3d78d5e119ea7d0e739ea07f2fe7144eb93113da786c265d1ea4a7cb9e12e72653816738ec9143a9))))))
(br 135
(pk 0 0 0x0)
(br 138
(pk 6 40 0x2cf3d9dd53eaa16adb48eab966af537593383e437db856319929b4fb4fc75da5212e350bbc0657278ed5ef7378d477)
(br 130
(pk 6 26 0x1484dbbb5464af23a174f8bea17199c0e27368ec0f39dc61fadd326b01db4911da7d5e275595d9ab67d49015cf6406f7378eed1)
(br 133
(br 131
(pk 6 24 0x3cd9dfd0f2e87e023b5c85f7a83b3466bd1885ff535aac76b969abd2ad274f5393d5fd0b8cc3fe597b3e697d05f7bc2926d03ec9488f0e23)
(br 165
(pk 7 20 0x3be984672f33f19f985cda60810081b3f07b68c73e828ea3917cc7a5447c3305c30193c5f3eb7ccf657a609de4d2783c4f018eb864a872f811ff7cbd2f05fd6660f967e6d65186397b05fd2e91970fdf289da6cd)
(br 161
(br 158
(pk 2 1 0xfb47)
(br 214
(pk 7 23 0x4ce9ed9f9c4369baaac66f4f90dcc1bbc9ba76d063004abaa6d8c2c1f008788626176de19fcdd4f38cecfdbeb1be732c1436353b19fe0bb59eda4f385a3935a399f91dbe1731eafcb99ffda1ca4af84f5ee0f4e5ffd239709551d2ec54f39fca4e9a48eb1b8496bb472873f9ba9e73e94ffef7)
(pk 9 26 0xa31f40de61bbfd58c21bfa7d672346eed2eb8c895fd28b8a6205c51baed31019d9ac88a33c16728c3c3040d35f4130107b4fe44310f8204616512fd98ce2e1fd67029e3ebfa671bced467f6be218b4efed2ee934852ce7cc1e1348ec93f0a0f85a132eac61bbd173a7edb4a4f38b37197783633aaaf0bec5636d1ada7e29826a1a9ad750ece409d98d5f46d9f4a829a4df7ae13753ce527f3af705f9b8a5da9753707ef47ce7d009dbd6fbceb18e12eb7ab79579b042ae097c3c671498f598db26e172cba7f49e2f85f7f5485fc543b7b37183c303c5f3dd5f6ef9bb68ba6f7d1f5eee5b266b17dba9c4f3278e8463a7119abef2174a8fa9b8795404be675b877dc610089a46f23387c23388c73e75d5ee330be334f5b866b307c193ce5d44def0ef914a785c33f7ff56e363eae81b4d7f55ef20d9c5de3eae9e4beaf983ee86b1bed7a760025f7f50c6679f05633046f7f49eef27b18e5689863dbc08675e5b52f8da5d6c658f06761de967358d7f64b443255eb3f278cdbaa540ec818e0a5ddaf311bbd7a388e474fe3526f3e7e11fb8c1cfe1cb2d6644f3b733ffb696767b47)))
(pk 8 37 0xa4d45364c7af7a5a6df09df466671d435cd0d42974721b4fa54ef1f5720a6a52b771e7fbd66b8c8e786db4cd023ef0dff8cfbe12f2feadc9e0a6ea16aee1dd6a4a6e79d7b7da54fe9f877b97b662c7a5be5d057da54fb546f1a423aa659889c88a0fbe75b56d21b34661b59ff5da937d33bab3d835d2a59f954ced3b209f4fb87e7d4a9741c07991de4d078be9513a1dbdee53932381b598475b531aace8dd0e7603dc80c03f30166b8f3e949bd6ed164d7a5e11cbdac2fe1))))
(br 160
(pk 9 37 0x13225a479f3ca056575a501d6fda255b99956b1cdc4797c4ab151acbedd5ced05709ad65e5e6ad12ad8b883dad8be2bdba93280c96c122f94c798c97bcc30a6541a6e4ad7297d8bf420385ab6a516939dc21855e4894bb5645f4cb5caead0250941ad94918ce7991df85f1f76e2fac615aea339caeb32dd4b844b642fa10111d52ff3403f8856665434a91ada837d8cb53a1a8c5efb065666610780ab60f05928b90e2f0391c914a975564a97758dab34f9ebe128487d52889466fb21a556a05e85665d442cd1ff23c667f57cb5ad14630aabac08aa51528c556bc87e25e65394217c40f16de40594195183e3356bc6871503c94e260efc7cf46b37081d72ca43f95597c52bf0396a1717c86f25f99ab833aa69cbfae3cf99fd7e5a8714a62d73e7a3154bcbe5fab8c4fe0b9433136feb4fc75c6f749378eed1)
(br 125
(pk 7 28 0xb25901ef9294b4e3300a6a4d99f6b7583ee59eb5537c48076e077677badabb43ce27dca8fb6703cf89a0fbbe569967342e599f6ae9f3a0eed6523a174fde967830569329a9ce99)
(br 191
(pk 8 37 0x19a7b8774f38f6d60f198cbc9157ba5cb65d405e394cdbd2fde72b9e76e657389cd4d671ca98f21c2e57138b63a4f76fba39948f3e35b4c15dadf5babfa456f69c6b6fb2bb4f661a8772874ee172bbf9947743adda635669aec8b670d5ae327bcc7993e3e9f0301f6724fff63b8f35e50ef9a23de9956659d69359fbe707a4807e69f31e73db84f3bbce59dcb4c6bd2bf670ce6dca9f65a6259b5967c7857b35bc3997edd6f331e6eabd66adaafce73ce920ad3699ba64f50575b3d85e517d436c54750b5329bb355a460212cb4b50bcbe43b585b47b205571d9b69f863d3d7a3bbec25da090f0b95d4fcaf53f5b11b8a9f13aca6e495bd9a65eaf717a92e4475b8bd6c753d55cb7af090565a3b0136d502bd56d59357bb4ae7adbabe6b1d596974dab3c27d)
(br 152
(pk 8 34 0x9a0ae8e7a85a7ff6bb80cf5f23b80676d1015ce0af669f5c9551cf1127f1dd8d24b64a249dc8ec9db88e142f9447d17ab394fd494fda2f50232a4a3acfdcb3cd3e9eecab3e304a9fb8d46c19f4db01bd49af37aa115c15daca7d230ce2d4cb2673af572a11d9ad969b4fa5eef0c7d5da9cebd218b615463359add1de5642d1d95c335a9b4fb4fc7fe79dbeab679537295dc47cd0157bdc25a23b97c9e35)
(br 131
(pk 9 30 0x2d95c795752269187e2f28fabb55e59121b3685e0e3c55cba135786ceea3a7f5c96cf33eeb1dae973b54ae41798f31958e362bd0635a3ca27695dfcb2bb6e7da51f5da9a769181bb70e5f41e63c04bb245d71e13eb95630cf616a543646b6030ad7d449b4ce3aaf1ffdbbb541846da4d08e54b7b92e92b4853aec8153ee72e49911bcde253bc82faab808aed573a462bb24a51c07fea28a4e521878cd655a5715fc40ff233dfaabc285bf5eb0517a8215b2d5668e075b50156bc4faaf39d94bc5bbf1735c98c255428ba66cd1d7da4acabca4e72bd081db10ee8cf15d2d4c796c5df50105eb72afda6470c7a1668ebf5aa3b52f09adc28f3da473eb341ccb64cae73285d297c18a743f69c2ff9f54aa6e295723d98bc34c9f5fba3149cb424add98ba8a0b7eabaaa46288932f69246d633d4e43a2f9f24a6ecd4caa849d995b4230a17b9c99eb33de8ca51876dcbed36691ecc5e23554a82bdb8bf662f07ced445d776a6d5911c1dd6121b2f5ea76db91966abc7503be725290a09cb4ffdce5de1)
(pk 8 31 0x9e6bee291dbc5c6d3973ef633aa35fda8d3e5dc0c27adcdce1a18d7a2f32beb4ad23f68740806f34dc3c475b531e52bd8d403bce9ba8dad5aae7691c2879a683f8d56bd2903bca5c9449373694ab5cb0184b440f933ef7c71f691c06b6a524f3584975b26f957866227fc419ebd5093c4f3abbe1df6a7bf6a39db257203eceb46b5531af37ef46d0ace386ce1c9adbe505b3a6a4e3dc096cf3ac92bec06139a3aedd5e69cd59a5b96fc678b58d4539a129e1a9ae8c121e59b8f6b9ac6bbe1e61e5b3f91c9e5bd6b359d2a5d0b5723529f230786f9c244e6d4b997cd648e5b9b6b45cacdb8d4ec0c671dab87966adfb9348e4a7f51b8f60daed39483dda7191dc782abeb759a9ef33a173b8b6034f8d49bbec6619cedcb4a4f01ca1deddce99))))))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal hs ha) closedAll.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2.result
