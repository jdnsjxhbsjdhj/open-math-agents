import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Kernel-checked branching certificate. The lane-parallel unit propagation checker on `Nat` bitmasks and its
soundness proof are adapted from the merged `Green14.W_3_15` certificates by Michael Siebert, to 279 cells and
17 blue terms. The reflection step (`foldM`) reverses every lane, so the equal pairs around cell 139 fold. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1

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

private def cellTable : Nat := 0x1000a5800309e077e0013d000763baee40013200045000ef800179d875cecbad00028800149d474e001d8749d13aae81da73cedb9c779cd80031c0031e00084729c9396e440034600061000d538ae21c670e000ac709c18002f9c06fce3b7c731bd8004e4001d4ddb750006d372dc40021e0003d0000f800049b46ce002206c9b180083c0006cd7b5c6c1ad8000cc00044d5b55000f8352d41ac69cdab4d00015800051a468e00210689a1800159a067cd2b3c6d99d8005f99c66e001946699936ecc400286001026599580027400340c9b25000a2322c819463ccbb1c6f18d8005ac002ecc5b15000478006798861e000a861985312c24002a20009a609818005b9805fe00133000522fabe17e5ecc1af500018800719785de001c25d975800421745ce000745c971800641705be0017c5b96d8002d4001f4b5ad45b16980038c00188b3acd000778002c96458cb2ac45a1612f2b018c57e0007b0001a8007b15c56e00063000048000440044cabaac561558001195454e00204549512b2a815a53caea9d000db8006c14c52ca6a950006f292a44002cca3a8d0009b8003994450e001af0007a282a04003509fa7d0006927a9e1424eca2a75000d980078c003ac9ba6d0000e8000040045a002284c931266981344bc9aa5c4e12d8002092c4ae000c04a9298003592849e000cb000dc8007112448e000d84892124a9012647e00093000fa8001b91c46c8ea35000442328c4002988ba2d000d28002191444e0007f000342228840011487a1c4490d22a8611e42c9ca15000898006210841e0015f000d68001f10440c82a04419018002c4002c47f9fd000b4800320fc3ec7e9f4400f98000b4000cc7b9ed0010c8007e8f43ce002083c8f180003400008779dc3c0ed80085400400759d43b0e91ea74400374739cd000da1ca72400170719c5000c5800600e037c709bd000558003d8dc36e000950006e800280d835c6c9ac368d51ba6a0f834c849a4578d18003cc001006799d000c119a6640031a0013a328c98003c40039a00029000e718a624003b461984318c118e600c82fc6597d0004b8005e0bc2ee00147000e4800520b82dc5c96c2e8b517a5a4002e60016c2c8b18005ec003a2000710002080012c0005e001f300088152540aa29e00224298a5156520ac28c569442b8a1800174003804f93c2809d15e4e0b026e001990005d1324c40015e000a62589512e4a09a24c59925000a98001dc003a84791d000ce11a4640011a00078228891164409021e001710009f10a4208620e001d300012102404003f83f8fd0000c8007fc003dc3d8f5000f5800080781dc3c8ec1f075800130741cc3e8e5000480e238400144378dd000670da3640030e001401a869800434001d0338cd000398001b06418c328c41a0610d63008217c488bd0005b8003805c16e001e5001068007d85815e001e0158558007e05414c2c8a5000e580016c003ce000421384d09e2605012e0019a128490a2244003242388c168458002f40026a00065000ee800138400fe001e80f83d0821e0420ec21874110398005840029c1b86d000aa800610340cc1a8640e0318005d40037e001060b82d8006982c0ae00197000de0521402a09c1784d000b28003402408c12845000ab8005682007e000e50002a8000e40007e0021d001050320c4004060003a0581502e0a01a04c0d824070118001601003e000490003501a0600e02c0e815000858002780801c0480c078050420203000c2e80434001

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
    ClosedState (140 - 13) 279 (0x40000140000000000000000000000000000000, 0x100000000000000000000000000000000000000) :=
(br 136
(br 108
(br 137
(pk 7 21 0x791c22f9db08916c8344bed8faa845088bbe11c49fd56cd1bba834ec854bfdfd8522529d45c7672b301c2566ea92ebd93bbb0c5cd9746d4788fc76c752297ac524593469b603ffef9be3503dbe3e22a12543)
(br 133
(pk 7 29 0xc5efa2cdd2d158a37d19dca615c2eb8b79eec5e2dd116ea93a247767d1a4a02e0e5d26ef95d65873f16c8ad716c55fe9d9216def9e33055d86d5e75e5c97ab1da131457a8defe3b2323eb322ed)
(br 95
(pk 7 28 0xb6267dd468c98ce472cfedddcdbb23cd7007ddf94fc72cb66ebfa110a59d76e5c06ed8d80e07bbbcb02c42fe4b76b6c3652a2929d25ff43a18275636c6c95865b2a21ab8b7be2225c8479cabc7abb53a732932c476d259d515450c9526926e3acbb74b677498aa32134e9ae12634d556266a9960f5122a4cdca4da92df02c45ec9a6f)
(br 161
(pk 6 29 0x15f4d11fa658f395640e1126a506947fcb773ef73dcdfbe5b4fd2fb611ea4536baead555994a34d7fd)
(br 184
(pk 9 40 0xbd369cee6c945e7f25abe7762b8b7ac58905c047946e933b81d8f318e4e7239b40e58959ac96f959b5cf9ddbd6683d4527d4b296ecb51efae8f412e25df556b162f7157d4497ebb9b0680e1e47a4c9655bb9655e4afecc499754c64825d55c01e5d56c78f28dc5ee7d263975dd9dcc6ad2b96a4b239b5361ae640eea8f4db84f711e5c6c21c707a88dc8e6d49ff264076ed90d95c6ec55586e1a4a9f0ae84eed71657a4a6d3da4f68f6c53d6c3752b8960f4bb1e2f7bbfb2103b0957fe0065dcfb15ee0d2168e7add92b78ee765735d84dd2f8712d750c45be15fdc2cd0c57e25d17a64feeacfce30cde8c37633b6142cd06966f6071ec3e5c51bdc91ee1c07bda5d9af71ca886d84a642ebda49ff2a0391c36a31de39fc6ec27593477fe632b9acda4b5b)
(br 123
(br 155
(pk 8 28 0x362660a12d25cfffee932b8f7828f76f577fa9165cfd459254e85c99c30cdbeb3c663b290f5bd5995dfe846fea0103ee8548ec992c0e6e02dd4573437a924d2d7a11cbd7fa6a173598cdd1a07e3975ec35ccb3544bd7fcfc6f1ce53fe47a4c99265daf4ba1a4f83485dae7d8ede397f9acc6df0ddecdd61b2c23b7c38842d11c967d81e9b1edd51e75cd4c8a5cc42953f0aedeba2e8be298614a3952d8dfbe25b360a0e7dc6d8b24b1ffc5ddd0aa51ffeedd0701c8545056285c82efbab747d9365e92bfc8f9905c9f2519896df7f8680e23b5dee1a8d75b2f58edd06a6586f7fd0e4e3d4da81f82d6565a81e8f3ebb49b66b167bbda745db3611bdd99c6e7397)
(br 99
(pk 0 0 0x0)
(br 153
(pk 8 28 0xc73382d4cc02c7e6366ba8ec3cf6c58fd739410143b3bb3b1d1401ddddb2b26c48e7170bcdd643bf5dcc453799acb4ce457f8272bea45a6e2f6d1ce8f05c12f6630153ab29963d5ac2391ba8dd4a8726d3bb358b4c4c3b23bff908fb3353615096f05dcc19ddbac746e5958fb2bc9b63ddcb1e64d723f88c3762a773182fd7610951ae88ee20f338ec4b163bff35cdbda710bcec76bab366b0cc8deebbf40fea6eb59ce4710b698c5d6ed9389c45d334749b05a2f63f211523a8cdd4884091c8dd660650f54b)
(pk 8 34 0x2c8bc3d3ae7dae5cd9dcf2477c9940b7f9092a7e097f12a4d141364c7c57b99b85d88bfd2cd6804570bd196290acb9f2293eec39f742d10b6b9b1c8fb7fb0ba09e77ba8c056f0c59305c6f8773bb1f62f23cda8dcf3a582addf6b6f3f65590b285c457acc6f2dd4ab1cbfde5d195274479317b9816f5c51a12cb5cc82476e6b323dda519cf8962c9a6221c71fcfb368bc51bf98d8f646ff7129cc2d75c7799924968ab377f4eade24e362c5e1bcd46f6e9fc94eb2724938e3ab9cdaa8d2c4b499b45e37451ae20a6ec3a3835bc93c70aff45e17b251cc8dec74cd1ea32199b52692474398faea42bcc915568706b16ff1b))))
(br 121
(br 175
(pk 0 0 0x0)
(br 182
(pk 1 0 0x61)
(br 193
(pk 8 30 0x5b14cae198dce651f71d72092cba239ca4c470b88b7dec653d8dd84449f156186c8b9a884eb5b14cde0da14a3dcbed8eb1170e072521d6dd48a932155f10948b22df24b5c0e451aef6c72bcaeab3f96f7430c1c07222ee39960bb9cdd933af6d57168de59f0776a49be2e7b37faa6a43e18e7759fc6a2501edfdb49125349915d70d14ef9523d84b6c5afb06a665a93eed6f49b2bd56c72157d464b71750799c8aebff8df1aad)
(br 189
(pk 4 12 0x35be59a374c9cc2db2f129baef75595e6f)
(pk 9 30 0x1d62ae2571722380cc9a58ba2e714d825b7ae91e374229878eb4ccbace1f64d8dec5aed11be5f6c212a7b2e8e2e7e33449bd49aa995e26fb4a368246575331d44c98532a1e2967027a947da961eb656ea0b6426ee97d9551acb175f06fea2ac302d4657bb4a68b4d737d1647224d1b06824972fb6768533c625dd4667262ed51af97526eaaee705789ce92b215df57d33475cdd7229da6f268dea52e01fb5265c8a3d66276bb9c56a293914a886cb6234605d4ab8bca2e6515d06e392b83f6d16477095e4575f343a952d9c4b72ea5ba294a478e60e5a95e6da8abe4d427166a66ce6d878bb248aebcc9b612df558e74b9fd2565beca6dc158b15dbc9a1bc54778c96f6dec3acaba81d35c20e47ac45ef954bed9c70935861b2d915d7cd2bc6b6fbabae9a909ece7af99a52932e95eed21493f8d46f1bd499645268e5564257bb5d73da481e644b4c869d56e8df736cc57694cae494b3ac945eeb914a5ee8d6f4c95e2a0acb8dd2b8e526e77bb08aa348ade9975d0af411f7c0eb26f11ded8ee70799cc7992527c2a4763a90aa4a8d8e6775576124868453623f69d57aab22bae6da1ff)))))
(pk 0 0 0x0))))))))
(br 100
(br 119
(pk 9 31 0xc6538c62fc4d246931fdadcc83ece63fe55aed10f5ca67c94c85141f5707ca8fe5bdf4f0ba2a1fb375c870c942919f5136aad86fd61b1513d08b9e22f91d5aed29a8e75d585b707a497a766f6d8297d0ae53f6a37686c5e8d27dbc134a55f1182dbddaba9f8e402b34eb15e5887ed2dbba8dd655a0f4ff0c7ba70b88e0dd1f4ac8be4164a8cb292670164b58b078473222b698c4992cdc1799157b3b4fb3b50b44299569dc1a0b4f199d46632f0b8be98a2d132f71ee95699cae6d49686a3dcd403769a58c7f0d18d08bd653f1275da40306a7cfec4b177623ec5e45b751a09c33d631a9dac853f00c8d6f27c976c238164d46b7be41a109ef771e417fb0b98cfe7ac6fdb27e170cd28dd633fb5a95e87c591ae6436ef69a248a3580612e6c16bbd7acb06ede3dd58df8641434ef00c8411bbca53e693bf6e1ee0a6952244cbbd960158c4ee18357f3bc65b1b59860f2b8049f4fd4edb98d2b6d8a392ebb0034e0e86cf)
(br 117
(br 111
(pk 6 29 0x7e5d4e537fe3d33259960296a12278be9895ea769bb5f27f2d4960a19bdc026f1113ca97a77614eba9ae0f61b6e6b49)
(br 123
(pk 9 37 0xee64d3b72ace7d463e7d7360290fc1af105daad05fd97a6dd1458bd6904f76b17b56ee64dba3aaf30d741b799eba45ede914e6af84974977d87d46bb25b79d475cd6737b7dd992be4ac4986af421ad321f8b07c871f2e048071f997f28413592d35282e6c0397379dc57d197556722cc8b86123f28be6199f22bb5d24b379410826eaf4eb467700d57642292d56edd7b439c20bf348aa24b399500f55cc83fd4d6b3e619c90bb9d1c47795a8f522b16c2eb92f3a6756b69eeeb24009a47cfe6b558e5f52ceeb1e09feb9d74576ab078728664c796f097a4a265bd17c0533b0b25846579321e246703cbe840339932ba27deb71073320fa1dd01c0b171de3e5c2f4e7fabb7b95e6b51ab2d5476607acf164bf681ab1ec271b758b7412f5d79771216d16ea3668d61e7f252bdda5a974039d1320ede05065d95894cd643305a5ab7a4b7661aeb8a4d45d4a9ef260a12c8a0e97f32683697cb3a4ce105fda9d565e81f3a5b3f80e0529deb63c95b737bb2650ab45527fc3b23df)
(pk 8 26 0x2740249f902dda93f8f12c2e9e718569c050388b7544251a4a0becb59a70bbb54f29c1c4fa335db70f9bdee9222bfc455acf8120708ed285f514995e072af3df0ff2adf49812f484def303ab70c515b670fe9753ada4a67a467bb2045496eb9c6a2b361693f8ff50dfe6f957c959e4222eac31197ab34e8ab58e2ff4f3c699a4b6ec3252f4de7d3b611569cc8c3e66f0f)))
(br 115
(pk 8 31 0x18f2bc589be8a40d19f9ce30ae69844acc9611606748197112d81573fbb1ffbf310a9bc96c7accae42d8a9d4baaeb4d61f605099c1e52db4c9a407814120e859a6598fab0687c2bfe06c8203aacf2058a966a44fed9fad287e649934d58ac144b154c8081a9a07b1e177f2bcda03c9216dd3f2c59ac7b6e5d564bbeafb539ec72c27f172174df2feeff36ceef72a09f6fdb559b92f46179dd448e7d4fd264ace20add07012bbb1da83b19573a0defa188176cb4e303a8cd71b781cd3383ca5b69756a65a73c3184cc8166bb7c8a671b8996f9d6a471a599df23e02c1cb51f7ae1eecffcb3cf3342fe3d9eff2580a0d0be9fb1b8b7ed330c62e3337fa099ab528e90c65f1eb1703908938cce27e9dd9beff0ba6674631d89259518f1f474f)
(br 129
(pk 7 27 0xdac323f74446258f22a4c1aebbfc171f258da936ea399c2828fa5ec2a7fc7e04bd80a17e82174be3b17082cf0f93e01ef8f6c79964f98e9c17148cc037c996777f9d6433253d930dfed2524b23a758f36909dcfedf22071ec8e99008571ecb5c44cbda6aa2432452381d9e4cd9bae6569cd06bcf2fce690d1418b49971932ce28d3917fbcc3e77ab269fee2c7b49dde6df1b)
(br 137
(pk 8 23 0x1be1081fa9babd1c9ee5976f2d1e8fb1794a5cba9635bb49f2926bb8012ffc88e0727dfd0cfa4a04a97f663e4b4eb14c693e67b9b494a17c7c0cd2a381c5d035ba249f3dc8d5d9362a5c0e02cafcbd69dc4d6eef8249f49bfb3ba913e52eb2500b6e890692b1e768fb6006a48bd5bc65ba92b74ae2e12a1d595ba58f0f3b2bc7252237fbabe4ae772132c6f4b2e91556df22095196adb6dc030fb0a4d8f558decc6d88834eedf00c8eed6f1b)
(br 104
(pk 4 9 0x554f020ac0c97107a64a5b66b)
(br 123
(br 99
(pk 4 10 0x1e54a4cfcefd61b73e2f2e9fe0b6f25)
(br 89
(pk 8 26 0x45f2dcfa656e9351ab3069874e059324cb798fcde1717c0b76a4cc6c14432c2c361386006f2470bd91bfb4733c959713e9aac9b5daa36d8aa359607d592e3e2641c80d98104042e17f0b0783e867abcb9717200ab5e5bb86f1a46b4b7abe3b36d752677379cca92e6fc221fc96b3a9d4abe4024746934feff53b19a5d92c77d725fb54936f0b7bfc9aa325c35e5aac77866587caf1565af11fa7e05a9df3b725)
(br 153
(pk 8 31 0x2c896de7fd58deff049bb34e6797162cda051b735a11b1d76f7b53875c330eccf6393bb58ee630907d58ee1a9d3aed95a63527acabfeced4dadb07f9635b2bb5f21f1adfc9f57c3096a9ab0cc9f2c485885c6879744676deab53f645bfd08b384b48b6b01e8714b3c4772f8a45287b527ed6435da2376f5f31ef65593e4235e27f0c4599cfbb607a3c31f56a58ae6cedc55f17ce5bc6f2138e936bc86ed37ca35667addaaf8343e7f0d98d8b179e405710c337d9470f97d2f7411dbf4bb585eea32ebfb3d6db9d9e5c4033b9b4dd2fa9d324f98c3e0d01023b7895998c3c76d65d259868a790d90953ae1a6cb16d6a333a6a3927c359963d8fd4e22953db2c7b0dfcb00c848b3f8164c9daa563723d99f4e8a9eb32c471f3b5028ec3403c3414c635ed8049f17)
(pk 9 31 0x3dcf623af723c4f95d86762abaed0a94a36fb7f80b23427b88232b58a4d643f0cd1a9636ea49a14c9a48b7d2e7c67c561a39d80647bfc47d4eaf6de593ab783654ba021732c0dd4a3a64ed4e7b359964d4a592c80d998cf70d6690fdda676957cd35ac2d635bb9b498bb3d61dedc3442a442ae1be3c2a1ef94685532f24f89976428d57c9f6106896a5fc6b3c8aa50bec6293b3f8be63239964f994da7ad31768dc85660a35ed964997b4d108ce129a9d734cca7c0351873d5d0526a5ee2ae4952285459fdd2582a4163c7ada615c86c9a330e5f3e6df144219e1fa7ec022542c52fef7471ef0c926ea388ced327bdb12b748a421e0482d28292d76a8e02b6cda8bc1e11eadb7b2961bbcb36fd423f45618962bee2315ce41e7f6b1f454dbb6c96921e25bb4491c4b7f37457263d94991b73e1adebd3b47b76ed9b4cb3b1b94987573a1f))))
(pk 6 26 0x6be7bb4af0f90ab40e0f0ba9d669d29def024a4fa35d8055a0721205bd441ef240bf93556211b33fabe4bd4ba64a5b66b))))))))
(br 92
(br 204
(br 159
(pk 7 31 0x59d5845ecb69e5a81cbd35ca25b811ecbe65615195e51cf39ccf47590819d76792bf7c94a29d611b4189e832ec39ac7697aab3e93e2f6f9299546aa1956a40d72e9f8976b9f62bddc4a49f3c87cbf256f88bb7966b8dc72c2a21b6787ba812d6225f9e4955f3b94b09cea3b613ead8405596786c449503a699)
(br 103
(pk 8 32 0x139f4356f53f596ee17f6f92c55f3b95cec8b0d2ee6d5539dda5795cec9c9aad61af4c2433c6579fd54daeb83c390e77df598bd3be78274583d4e8d112fd5b56235d97ab336baeed17d55e4c26fe7bcb61acca472b636d4eb3431b0797639551a9caeba0f1c3e31c0f5dc0883dbd30da4e7d712eb3dd71cce8addb41cc9445ee16fa74f5aacfe1b2d9b566ebbd86dd991f3)
(br 187
(pk 8 27 0x4c916cf4d4021f6f5da652f53cddab1a65c6e418b95d9ead3b269fa4703b7c97613ead83ebf1d81d9e8332be4ae5ea79393a4f812049e366ff992e03bcbcd0c171a5ac5e6b9946b9941b1f2efecddf36797443076fb6d03646b2f40eed59b08b79e2da6a75561164ef61f1a60d3e1c296db7cba5f9ac249c0e79af4ce4ad8b17b3c3c97eabf2f7616797a1e32c3a7465a2294f409bada79d922656998e4ae017eb62ae59c7a49d3f0f8bd66832766544a41ecf79a055ab24f11d3)
(br 184
(pk 6 29 0xf6b536bbeaec44336e9394681f9cc9f76abecf1796e576b90c5bea2e6cc2d2077b8bcb721b887d6d0e21af5321db3ce5c4b74cd992e1ef3)
(br 161
(pk 5 20 0x1be5b616db83566ec9a525ea35a6db5683c369943a5c9ef3)
(br 201
(pk 8 31 0x1b88619f1fe1dec7b0fed8fb4fc5c7b5f90ee3256c5a9c5e4be93b4fd1a57768bce6afb0bdcd2bd43b212e19a62b32bbb55fd2737b8bf10bef2751b2ce3851b0cb9da1c7bdb1672e7186d5f4ccbd6b1ad8e6b97e1b439f7892beaed071d65d5aed2bacd86646ee9226734ae876f6228d26b14362f4c99da55f76b0acdee5e8786d77d7511ad6d3a13a2ef6877c9a56c365e9e4453c1b812ccfaa243f3)
(br 89
(pk 7 30 0x3e4c2af032d723edee869ff53e68b8ac9e4bf5693421bdc38ed0eb607df64ba1ecd023bf310fb78b36fb4449e2421c3cd72bdda4f129f97a991163dc59c2759a04449e5b516d2ea9dd7)
(br 222
(pk 5 19 0xea971f64d8b63493f5174fcfe2f4e974441eed28a7a04ebe60b93ce7f72641ece25d7)
(pk 9 36 0x33a50d06ad269f58e991ef7c051f7fb76a7ee26727f441e3ec83226dafc03d430f9f9dfda8d66ed19f56be4cee2998709de4971bea1dd98efaf98b13f580a8a7a0434a7b147dab4ba9f9e4cac5be45c8bcce0f5227b692fb6a28121ad85b368ba649e1b112fd44e6673c8bfdc79a936a5db65d6926cdb5b17acd5c4bae1669edb23892fc447ba24cb59e40fcb66562f2056dd481795969aac451a6b6d9ec4f593ccb9bf4e07eec2ef1830bf814b94a647c4f8736c9efa0b8efa8785e975396ddaab27f5c17998971b8ba1ce8122dd49fc8e73b0d640b2fc5dda6b5680a40f538ed9f41e25dc4335399436befa83c449fa53321bcc9d6d90de6a7114cb883e899c2936890b77b592fc9ead3ca043335f576bcc1eaf812f94f799b4f2db078666bb33aaba1c0f43dd16fafae421de64acfa7363a3d1f68317078bc7b1ad8f0fba4db4c3df55f86cf221b1ec87b879d12fa4dd1af224f21c1f3227fb9d4f64f3ebdd8a0f4cbb59692b398bcf2221b7e703c866b8fb73eed7bb15316d95d3252ce25d75e8971ac86bd1324e43117b6f8f6363dbf9e4dd75f32e90f6609defdd3a811243ade1)))))))))
(br 188
(br 182
(pk 4 11 0xaa7da79cbc52e718bc8e6b3dbae9243)
(br 168
(pk 6 20 0xcf4e9093ddacd84015227d5015249d5bac95440adb7a1f76473da50d89ebf375ade62da185c7d87)
(br 228
(pk 7 17 0x43542a8192f35388857889640aad8b76c7902972ad2138d8957ced5556cf873d84b40bcca77d2e92cf43e3881834943910634e1293b886d253ade9c77cae2b324eb1c36295b6791c1f2a9f20906f3097bf026dbcd0c272553b4aac38a50f8e41a78524e275ecfe9e42922b3221df59ef73f8ed2f8e817993da6446a5516ca9ac94a5e6873d8a53db6bf)
(pk 9 28 0x2b02f3214b90db652e236d2c391c9aab11d3d64d627910d955ec2fc829d07d22bf1ca2273559dd66de535bfcf0e1b0aad90f552083764274d3dc918b81798476c9a4f3da5ca41ae94eb891c43332be16ac9b91f435a6a5fb530643c91b90b89f571c40abb1e028377dc40eaa920181639204a99e1738d54245f06c39ca350ec558aad3e583715505a221239905567bbd8251d64364d63a59bea723ab556c72686d0e7b1ca9e397111a20b702db2a556b290fed28dea542657c9ac395b3bbb455667ca530fb3f6e1c0987556799e664bd921de644135448bcc862fd6aae39b62af64084f0e4b37c699acb1dca21599cee29d4f3ec3167d3da5568971d46f721f3c0ede95a72b23dcb8db39590faad3a849a1b272b8e2171277210db3ce76f40e905563729e6b1599))))
(br 196
(br 159
(pk 7 23 0xa3266a366253c16a3d2d4f77384faab25a92a98f65b71994518159ef903844f57a0c1af1d3c09feaf3ac8e40a52054c0d988167b590d97ac5927139c94af2f585261c574310e5c432bf694549476cd699)
(pk 9 34 0x3faab162f49097c9b44bba01b0d652e57f6dee796f86d8e860729a64b64824750dbca999fa170387686ed5129843877d22dad464dc3b597d2f60c43891f4ef4bb82eda1f64f10a7208499044c19be20f6d2a8d64feab38cddda67696f546642d9acf26d376517dd6947895ce3cd86eda18ce87d33a504f1239fd562f5d8860e656397e255b36b944390f086cf2c729d50f8d6a4f1b162f591c86e64af5563dda2e4a6af8b6f67d30af40e5721a74e538b6b6e5c9c434bb5cb9b4956aac36792fd5443c70c4b6dfeb83b69513dedbdc9dcd9f55a9d3cacd867f5586d5439c731d557a02863fe09d8af717a9cb60755bb810b2ebb5866a7394bf76c7f31315eb1cfa6729995c554daebbddfe9740bccfb0ff2d7aee2a24739cda5786c2533be0992ed2f52e6b7994bac528e94cce99418278b4baeaab275d5672738bf0ed16b6eb1484d99d72ccc9b5da57b74aed23e4e8d84e9962d5f29a041a9700c8e657cacaa86ddde61b555dd567f3dff8b6990728bc8f6bd4f))
(br 220
(br 168
(pk 7 21 0x438ae9e67d540b0978be17a79add48e872569907bb17a8625f31da650e2669d9d1e97fa467028c74393c367917cdf19791c9b465a6c85abfeaa6271949961f4bc2d694cc9106eda5fef3753e50cd191f68f49591d2cb23b9910ee3538bca69999ef417d96d)
(br 176
(pk 9 28 0x436f93c4f8714e3bf8c0528225439ddf2445cb0c63a92aaf2258b407f191e681834fac052789f2ee2af8d87afe345a25a60a77c43876796c3353c745c8ea0cbe37eaa6655830cc3c32c955a534c4b67f4b8131de22f9393dbe6d8fcc8d56423a0e1d4e5b592fc5b7fb1d3ce26e5ca4d89f26a33232f68702721d4e1e89d7a8179e14c8b6032872e40ff650449dc8cd062dad4576d3abe8b86d78f787a25864a4cbea0cda2e923ca2f2897f8c124b68257c68e2056cf6aa3da7afc4f5535ba817977b20529b70e6d8f4f34c89f0e445e9ac8b56d2e7b4c96e4f91cda9a9365f0d73338dfe9926cdae3647738c9f3e52fda3d7726d3396a6d572c31090bf32970797e07790ce9707eb96c328f53317c3326c312fcde5e21723933992d69cdc8f4e71be862975872056c48660922032226e4475aec81e9b0d9cac74b)
(pk 9 31 0xa343408a9d6f392de9363c962a36396c1e2f8e56566ea6b7993c81ff1fde6ea4b7fb1cb686994fc8e24b62f5fcb75392a65c4bf73e4d96ab34907897fc7298bd9024f2aec218d566799bab46e4eb7f94dbd26d338f4276140bcc1e4327d8e37277259d640ada1d1e91e95c501ec493c5f539bf57f96a5b9d6409504e2c37990b64e1eec089394d664f7b0796cd62a357992d1ecb8542a86f33e94cfb11c7da8cce4fb7a41ad49b4cc1e6b79e785f37a4a81278dcb3c5f6297edfeec58e2ceb3391db42a4304ee3245e4f83f6c77cf0396d58a5a92b3e520c48543d33096245dbd04f1538be35763cb1ec93c5349ad23a49525b2185dbd2f5641a9557338545e8b7029704915927bb6791de7540904f127cfecf56aa8d49f324b86388a8dd93ed91c36aa2a091dc0ad8b69e99758dec74aa9247250fa4fba8d5e9944bcf33aad8e4d0d8faa61f3af1569c59e927d8bd2a4f871c4fb3ac171f62417576d7396e4e5)))
(br 72
(pk 0 0 0x0)
(br 212
(br 96
(pk 6 23 0x8b77d6cbf0b8dcdb024707aacbd4bbb484a42405798da42d350cdf29d419078e9e5397fb6550f9111c6cf36b)
(br 168
(pk 7 31 0x15f550e4853d9e5e0383e866483ed37b192b5e6e325885e61e2db0c09dcfd3ca5cfeab21079ac4332419ace440c196c1a791c8f2a5979677a199ecbf439be9e7caec870be052ef3769edbd5a932de95db5eee4b51703f4877bd27a38df472acc92bff3cc9e992555a213fccb50286d6a91c5f6d)
(br 118
(pk 6 25 0x94ceab7a2f0a8971359287cddb68facb72267c54b7ed3a554b8786eab445532c034fc3edfb45a8b3f7794ab8f28bf289ac1a74ca2b4e0fa0d46320f9f61af4b6fcce7)
(pk 9 34 0x5e90e2f5697aed41a5c499c1e5686e64432a5125e2c794f12c9979ff389b5032b609e8b3c67d7d97aaf9f45f4d40ca66dea3ab24b3722dc8c6410130ffe717aed1095431b54f33ac9e55a7ca7d8455c2049e769ad3a64d6b60591d0d3f99e4f97206acdf4a40ab8ec9e4e2b8a8ca9f0e358af689e44904ec9073cbd25b089eaef20855d0d02a37fb3c9e992ac9e17c08b12a4ba1926594ff610d05e66435b39fa262a5902617f93913730a5c3c972f4ec86df078492c94d78e358bd7fa1f9d51c4072fb3298b08790f4b6e7c37e2deb7c9c27ff3bacdd9484f447d932ff4f4e84eaa96f603ea5fe0b4be39c5c4fcf33994aa8e76376165ae27195d3ada2653d33e273b2d61903ea99dbd35af1287ecda71abe30bcafe345a65b1ec3d20e6a0cc4485c644cb2ec8be0651ea9c991891c99a32089e7b36de7847686618729dbd5e8be4738ac908be17ff12a673c65438783e0fa78628133f6c870f21ad9b81ea2199ce9617a865b30e786c33550de5dfe811169e45a45e64ce3ef2e9))))
(br 168
(pk 7 17 0xb505bbe7b762d5faff03d8ece7b3b6d416bcfa9f292e7738cecb52b9d7323f4425e9e0d92a64be238b883765287799f4af0b5e422f93f644cbeb09dde64b7f90c7dbac7a17aff256b5028572f07a659e4cbb338fbaa40bccfad29962c9)
(br 176
(br 60
(pk 8 20 0x869cf692c747a3da1e6a31e653e3cf7c75977b1737e7d621dfc8740e1e99db67e5699e58f028438b8413c9bf78e5ab6e0712e26fd3a49ec7b994a2644bccbd4b93c993ccf64a5e98f0e2f6649e24f340c9c3d2669cbe47a4a6389eb67bdf13e5c858858fa6b064cb0b7a834bbcc9e332322f85d064a07078273ff53b2d437de83caebd7f60d6796d8edf04f9b5879f31e5da4a647192bb2beeef63baa7f210fb7c999c6d621c730d6a36e6a246fda676c3c9cf3834093c27d866563c3e4f0e3de991)
(pk 9 29 0x2327987a6a79b7a3338c220fdfc67538d649eee51e81925b2c3117d324f8438361e97e42d9c8133bb927c0a3ca2f43e755fb7c5fedb8a0d02213d81d3de605c9cfaf373682b7cd6db710691697c9f419e4b6b2862fd194391126f8a7016322fbc98a274b408dd238e0158f0f2be2ac1b1e999133b7aa75587dbe815f97db724eb329736a37f676c3f4d405559fd024a3b75c73cf89b538d5f1d9042cddbe1b17c1efed9ed6d340a3902b6014e30786cfe5b4192bd8838f444bf2da6a41d39646d8ecf0fb8c3833eeec717d2e5e9edbd214f25c1b10ebd6db15ecf26b1b8929d9c39e5f892f9e4bad862574cc12772f53e66410fa21bd97edf115586d1f5b1c7b59b9f6b97eb5569a5a8dee110f3a8f81b8a3eabb896cc7f31213bcc1c372fd55865c4b6070c497795fecf0be437fbcc3353b9d03244306e86f6db2b96c5eb9b0f9964fa6adfb1141c3966877e524179b3cfd0793fbe0cc8e61e81525ac3f1e527cce7e56fd88ef290e25376f2866070b9fa92da70d84bb6d168390436b32b85e644ca1dd81c2e1ab5))
(br 184
(pk 9 34 0x5aa71783d24831cef948e5f83dd566278913dec409592618f6410b720b587b04f5971f6174d04fd2503a9dbe928628c8641870b25f4324887063d9292c5f1523a4886fa377ac3a049eec13a1d0e3d12f646d4e63ffc827c889edfabd0c257439049e5b0385d02fe53a7cca05ef56b90497cc90447158127acd0e16bc0fc5e4f995e79e0927a041e07cb88287fb81f662797a433fb1edf154f8c9fea278cc6bf33a8261c549e84436f41e2b1e82df17383cf6f303fff539e62709e1d8eff09dee490e4f992049ef33cacd873c6a610ed7af7d496b28311408be79252db7c7655462f10cbdb333a64871397a43f53388a112ff538662c4873e330f5194f9462f44be51dc132e1e0bd0fcc2a2f4cdfef307b171e824755ea1b162fe0443f353a66485ef34c91d56debfcf287cf3718b810aa7aadd4d624ade38889f32eb)
(pk 9 31 0xea1ed8b757eb5f607ede512eddb91c92b164e32091dee2a0162d564a5b4312e576d8e17f7c6b17a0deb5e02d9253d6861a87d56810e41f8e3c952d866073f5d934277b0858fb6c59ece32dce3bd2bc561d2c278b6d61b269edb7c487070b9297a2b322584b178976fa0673252dea8cfd47a7d2bdeeb24305a0641e5f88854fbff0e44f156dabef7c67613c49057ab26d97a95bfdbd5704f2ab61229ea6b112fdd67b88eef3c5e86f95dbaeaec339071cfd1136df4f3073ba041f5d93be4fee29895dec7b4a1b0e3815b204a8b6eb0eb2b96f6d7e152f45e773df6cfb2cb89fc7b0fa1e258ae24e1f49d5cdbc767c387e71796a6b835ec775886ce332d865461ce3b3dee6b2d9087e6648768705ae28b5197f9e5561b2d90e41216f89e5b0c4252e1acca6a1393e9c9073cbf3b727d91c8375bddbd67))))))))))
(br 180
(br 118
(br 137
(pk 5 13 0x2575bb1cb09aeab128689484721753ab5ac0e65aa88d6645)
(br 176
(pk 7 25 0x415bc074753b1e538b929ac1e0db5051dbcca1f252702709d54d8afa3ebb2b8e46bbd87cc292d675ed7b95f426123af55bb67103b0a0cedee175991da6870f9ee3445928666b4d3f914ca6e09cdde4139bfd43e6b254386f6f1c37be9ddee57082ad1cad9de81)
(pk 9 32 0x61a529c4e7f4339ba516aea025a242e93c60c0c8cb73b1e7e91cdf7d3bab4720f659095dba6b7523bb5767f406039f57a087b0e9a83587a01a7ecfd7691cbd3d9ba68edd67f5e4360d9fddfd3db043b5d8642dd009376cd635b74947b87229495d247b3923934dcdd019d636cf94dd333396a8cb35e51a151b0cfb6e827d599cdba92579750e0f2286c9b75f7ffa5b3b1f3f99556492b86c1f75c257239f5da5ba417cc147c9382c0e199fd297693774477e8fd1bdb3a8417a9bff5efbe8ddf0da1cfeab00c722326a8cca6b76bfb212ea6b5a01e90fca405377b92b7cae53496a3207768161b2a6ebb037fe9fadf66edbc88ef601f52ed37469ed25adfb46437b78f17a36c122a23268dc723e534683ef6ed4bd55c14828155f038f6d776ab7fa77a62381d6c1af24d3128d0cc9a02b7ef6cecb6eb6f1d9954e93544d139fd0b89bd77d55666b3d96d0f8e6f97da9907d4ae6fe9804461f32b0ce9de5181ab300ef254ad2337d1cce3908b5b6f1e7abae283567f761babd1a42ed81)))
(br 112
(br 84
(pk 9 39 0x2dcf727cb95c64465fb3981fb4ad55865bd6681f862673cdb51681947ab9647a7941f205d93d5564de5e22d6f9780c4f151981253dc8192fd99dbd61903f0c51e93b72fa8f952c0e09095f17caaa26d1e8b496de8dcb499c0cb0c86207eb968f45e3ca0766bcb5204812a37baed9c502198f29190658f63f039386b275240d59226c5f6dd10caf6ced3a521ac6496aa4ac0e9f58061988ce6cd1e538b681fb0c8626738d15cb0325aa2d0288146487266a4f80fc0d923ce6f743eb553e53dbcd3e309cec5413024f7997d350cc9612d57df192b2fdae5b0c8063ca4f8668f4ae2f0c5bd51b4a6c0fcce5ac7427d51e50c4b727311b481f8fea064935eab4eacfc5a1f1a3a71b24db34aa92f94aaf9199e6da254f8949e4339bcd661f18be3668bd556a67103259a7ca671396a0a9965e5ab88d49fb9615a2f3803233022779866154f1676ca51d66b7a6703f510c7a82779f729f19081d5a93a4ea9f24ad69c79bddd8b7a4792be22f834fa532103ac996810a78b4806064332d93572d4e077981fbb947a17cbf6ce2965accc00c8f7503b6e4934abfe9f2b3495a9c55024f590671d20666f35e8f92a14d293b7cfe9d0f)
(pk 8 24 0xc78569c9e47a4f17caa5ed23ca93be00c55accb1a8a5b455251a8cca79a81a7eb6cfee3f667711221935562fbfa0a8fc097a4fb213f165aacf6f300cdee82199bafe653ce1b252681cb54d40a1fd0c66b7938789ef3a2206489ca4f68d7f9c05511e76b0f9969a9284a16003f4adeebb673a74b67790de62556b24f03866059fd9aa74f87e957535ac84e817997c9e1993e27c0a0fa66125a866cd3db7f894edf59aa0f1553ede17c35b7d50daac3327d64cb2aa783f1681fa727f8fd9fc9a03b41))
(br 98
(br 84
(br 182
(pk 3 4 0x3d9174c9e5b)
(br 109
(pk 8 33 0x17a3eaf4493618a05daad6693827147d989b6a662e1919589d35cb23d541310676c9fa80fc1fb6704ebd1f188f4ceb9647ac81966edbafb9b654caf7a3b4963cb125339362a13e140a3d79a560878fcbd329ac549593efe3464480cbf5bd590cd72fb90866b0f9d62a05b14e6ad40bcc4bde66465247b8935ed93487e6b96d024f6dc3e5f65508928642877f1ed8adb7b87c6de93699bb924bb4b09ef36d8af57b9ccb62e5fdbfa0cff5279cc5c96ca6fe95d317be9253fa13f50c495bcd864af249b02e666c5519cd5f4addc12b570e5cc44bb93f995a66b66b389b4b3cea46b99452f723ddf3d84ed70cd5aeddb0ab5b4cfe29f32d879bac20716a5496fe87da565bd2da3d41a05e68a0904e9d1)
(pk 8 25 0x4f13c7c9a420161916258aa75ee0fccd4e455b13fa97a79cfd591d93cbd2710c09fd2d8febd430ea52437bfeb6e45259d90a74bd27a0586b2ca22c95a1ac93b092dfd46a75be256549aa710e0cb73d96cf3853b63ed614b4257a86c7e7eb1edf1958f7b2dd58bd37c9c129fa600e94feab35c3bdcf6feaa852bd3df53ae985ea19536cfa572d9d6b22b3a151f37e0649b6b3e19816aa0d7b935fc6b41216527b0f83e54fd3faada6ea1e032d3a210f5f3)))
(br 178
(pk 6 21 0x13d5f6c463975c1eee4d64a4b505bc75a7c6fbf4be1701bcd507fa0dc38aedb550ba9687d6cfea70fd3ec0ca1c85934067b)
(br 107
(pk 6 26 0x592743bcb35df27f7f45f3ad4e6510c3c9a1f6dd8692036fa0c504deee54b50e4d3ce2fa4bfce0dd93743c33538f3c83b621ba88c3e2b3a5b1bfccf6cd)
(pk 9 30 0x250532b0fc95ec4e1990ab41a76f91fa7b09cf6ed7ce9b7b0fc27171ec7d1a25694dd375faad5e96c0913c1ba92b0dbaf6c7bab554e93b026ff98fe950f635fe77436c79166e868248c8289ffb0a774e412cac3f1e74ade8d0ba74b6f3430c7fd5eed34e9f4d35eb2b551279c3359f63c00c0674d54b6c2de65469a652560c7ee1f9069452eb9210bcb3e47ceeb799c3d548392df468069d09d6c36fd329287e1c762a8137ffa3f56c7b0d49206a8437b124a870df0e00b6c868732bd87cd330bdb5690aaa1cee458343e8182a34eb30fc8c2edf2534ad93825741c3f5ed3c6e8256ca9a7d4129e69906fd34e4933c787c9663ea9a63363f799e76f16c5e968247b34c7ebe8dfd472670fab4ed87e5e92890e407b609811f5034b44be64307e8d90ff4a43e08bfeed87dbc947b830f6864d4c4faad21699bc9c033fb1534dbcff3890b92a822f454039d1bfce6613e1b12eb0fd2704c08fdfea1d6c7b2495aa69a7a1612b5e9b62b87c724e0d69b0b04eae07ac2c72536152d0d8be15df7f449b66d939cecac7dc936c8dbd1a172352a75024f22d9))))
(br 111
(pk 0 0 0x0)
(br 88
(pk 8 34 0xf33ce0d9a4add0424c70487db7c1bac794b50cc9f32dd4ca0bdd935e0d617c8de25d4fcb249bb617a561f79938c783e2810ae75df834681d333f286da82df656645ff4b33ad3cdf7788110306cb35d1a4f71369f947203212eb6ee383e74df5927d585781279531c2f4f6d8fb2eb09148b751507dbc0e5f17a4ebce451b12454233ab7ed81c3eab50472fe93427778dcfcaee46f3ce940b2298e79cbc959b7c4923686a263c1e2e7f2663516674548a52db21806a2cd0ce9c79d0b)
(br 86
(pk 7 39 0xb60f3ebab7b08a93d67c33069de79d54f8c5372d86f380ccd41a81483172a9556d0b01e6fdc9960ea35064a42eb96ee4fa4f4eb1eb4183c759759fa2fa326751692e9b41b63527ac9b6b677badd4c7e6f06a5a018de859e62ee822f894bd1be91537e74c77ea32a25d120320f1b96d46ac6f6fd8d82535e4ad4ecd)
(br 204
(pk 6 24 0x1397af763f032450db2f7ea826d1dc08376c9c9b6f75038e5661f4eaac94d687639de76a5a8102cfee25d124d)
(br 94
(br 105
(pk 5 22 0x92db22c5f3280566f746a96b7c9472d859ad3a5d0fa049e758a97da4f1)
(br 90
(pk 7 26 0x3e4e233c4febb5fd139cdf281938ccdbd7726bed8bd8755154337c547cba076b34bbc6b7f3ad8f3f45e9a546ef6f92d59be17b24d77bb7ae2df559f454fe8671779fa75aaa049e8b2491ebbd0e5e65)
(br 96
(pk 6 25 0x6b8363b0c1a018d7c79d84eef4fac99efd84925c424f5aac95865fbb3ec3d5a0b0fc053698f458169a9b61393c72c0361b1f8ecb38b2bf8c2e7f)
(br 202
(pk 7 24 0x102ed9607e0d3dc4ca6baa811a4e6561155711ed915024f504da141db40aa93d3eb02dbf66d79dc442dd03ad04bf6fe3483b68127938163967ac3ea5ac32fb793a65bbc6d430aba09e771ab2412371d29fc6d9da484e2556416b)
(br 80
(pk 6 25 0x5ebfaeb06de0d7f53adf0387d0eab482249f758f328162be38724176cbb24ef40825e3efa782534087336193994c8b23c9a1fdb27b7f88bd40c93713d14437f)
(br 97
(pk 4 12 0x43939acf5b0dfd32916456f87d3a81)
(br 188
(pk 0 0 0x0)
(br 160
(pk 2 1 0x6929)
(br 44
(pk 7 24 0x18a249efb7c9d9947237e1eb1fed8dee7032cacda733b557f64a7442542e861f0ab59be4636f1d298f024f0216fdb21a749c72cdc10dbcd665897b9eb25256174093dfd63ecf8db731f6ab150f95c469d59f25870d61ac49beda049e2578e9997d9f6f7e227b886b65aada5461f32b1eeb92dc49dde18ff89bd2d)
(pk 9 31 0x1f76e32860ac67fac7b7d3522cca474ea03224ed5a0ddb2b862de92b4cc1235f15587c5585908349ea413350a92788d62714dade1b64e9ab0ddcb79161f4963f2f8d62e082c180a012685c5fdb276dd72ddc92b38ff40e1f368a83ee2099d2c5a4faeb92dd41fb5193495a4ef8df3e80a2f93eda1d35c7e4324e3f1c0fc91bd7c61d88719922f87c2e2a6d4184b5827c72f5fd5181c9a3717c54fa053d5ad0c0e4d56bfa733ec963d031e887526b13b1f56cb0969d55a96939d42554e792070659385d0dc5ac92d6bc0cfb8831a4dd06d6aa4e9ab0b298aa04eb56070db2765e18e24f4b45279cdd0d2ba6ac325645a3d36b78be21e3c9e12b2d34716f6504e9b8ef7b3e09f7d8f012db0d43aac971926dbd36a661aef70fdf16f41bf49d24a3584958f5187c9dee2aebbbc4a2f5add70b92d558f559348b32b7d3a1f0debd25acd3a09c27615592cddac8b4d5661feaaadf1bca81d8e868127954a4c2832927fe89eef31c436b37fb87f66e86fd058fb))))))))))
(pk 8 31 0x1aba8fef6f7c1a4f612489ffd0d64e7fe2ea1f2fb9319320936a5861aba85254ecb66b8fa4e1e499a9840c80c0650b629fdbc1bf1fbe5ab1bd071686f2740bcc1aeb8f3716afca3cdd572d6bbf60f97fa6e2e3ccdee2b96ee563f6b54909ac193d8edfb7cb209ce716d63c0a2d9e61e9586c5b778096d1339bf661033ebd213fbd55af767db599fc3e63f99ee5687dd49df41b066177a7544f317152786c150f3793d6cf3fe312798a849de3e4942f073adfb0ab7c61b35813c1bb63dee7394b0caf215b1032093f898f02bf8cf321671e7071e857529d3bcd617757f18cc959e61f3318ede96a6b33baeea12ede642798abdd86a36399d7a0f5985ea832e667381dd9fcf9525d4d64f55a7)))))))))
(br 196
(br 188
(pk 5 22 0x10d286d0ec7b168e85c999515ea82fbe0ba693cf68e2f513f2a4b516b880a99)
(br 86
(pk 6 20 0x5b75a65d6ec6e7eb2ce7096d90d0e456971848dc464acfe2f3ac031de8a09739e58bb21b1d6796f28d389e7592b62c251cffaa557f85d32a73f2a4b4e761a8b6ca8e76d)
(br 84
(br 186
(pk 8 25 0x3b197e647b349eda368cc1254df836df9a04f6273f8f3a517c666bcb663f6f43aa996891fd79d932d8a7b2d91e870a5f28495558c8f386830de1bf2d124d06ed9daabac3adbd5a8719c910324a5b67710325b652549591e99b35da378dabde0c8f256b34ba66c32b9c6cd124dafcb26b1702d23205a4355aab34aa1c665f85e88ee5e3792965e709e816195995dda664d3f9bc9546cd6de0c332c8b91ef34524a04813dbb36e1d9aa249790b9b6331e5362fd3d569c12537fa749e433d96d4e8399)
(br 182
(pk 4 7 0x1bde53a5b4385cf3924f)
(br 160
(pk 5 16 0xb243a39022e23d937a674b7d6659ff4ea52568b4540517b16f3)
(pk 9 35 0x2900e79a914af4c2a603cd4c31961bdc49ef5adeb310607619c6bd62ab546b329bb61d54dd4f04e9747dee91530bac5e5a92b1de2c25ad03e917cfd4d51957c83771207e1f14f995e09ed10fdcf3029961ef96892996d5f758bdb309de67703f1cbb04b0b16aa0423b02bf35a1ca4b72198f5eb14ac911edb5532c8c1c6ed55da527723ceb11b162a8e51bcdb6f7290df02ed5a23d0c23d1dec71c65572423e497c6d45cc5a78552bff309d8a7cd0241cb93c12770e37d588d54f35e85b81279aca90cf6dea32178b42740ce9be4a232995c9f32408de5f7990dfe79c2e99205c68cd100c9b5471029d5f894d654f6ad55c9248668cb796aa8a642f4e01f9b56f28dab2c8f0cce31b92b88fa74651d1d9197ed9b16b0c80a188251daade8ab0297798625e5a92b62d442a9ef21bdb6df3595e232695cca4e1f51bdc9e6df9811edfa7765cdfab32c17a974b1ec36fa8c5e8ba65eef31bffa864bd9897fc47bca74eb36cad91190315e88312de71bdd1cbf1dff9b7fd1bc1d574a0454f2f33ac464ad8b17a7533330861baa44ba95ea3b9f7fb7a9ccb14b6dfedebb40a8e914a79368b4d2f2cd05a5a9d69967))))
(pk 9 28 0x644f9938ff4ef62c62cc9f5c5567677bce49d7154ca512bcd0227796c30396d5679c9e71d38df4f71fe303379dbe2f13b1fa9c096d1316718904b39b443a1933b64b9861c84a4b094bbd226446861593b64bab5849a6987599b4ef6ed603b8914da92762afa2b933b62b939ca7d1f3f58f25c2f64914da864bf1ab1f4577cdf4f30f993a2aa3ff13db6f3758d68724e719f2b9b48f6f55aff75cc78ede322d5f977f5e6536f872ffdb1ac1c7ac92b3eed395a4eb0f95dd736d4939b566949936a288a7597aaf94da48f1c81d3c6fa7c3e3d9059f45086efae4f7185f1b6a294aeca2d3aefd097297192d9c7014e38fd8b13c498b2f9a45c3310c563d2d89f3241ad4c7db33ccc2a6fc1a1c9e2313f48bc0362c5f0ba8b1c05095f8b2f356a2d6dbdcbf290bc06b72674cda51d24f5c21d97293d4495e4a74381f834f7b))))
(br 188
(br 182
(pk 5 19 0x32d0d40c9c6cf13f448f08a28062f3949dd35575c879279c5f05c3d9142d1c0285adfb)
(br 60
(br 168
(pk 0 0 0x0)
(br 80
(pk 1 0 0x55)
(br 72
(pk 1 0 0x15)
(br 66
(pk 2 1 0x232d3)
(br 82
(pk 2 1 0x6b55)
(br 75
(pk 9 32 0x41479a52592e4b79edc18fa417fb246ba376e2cfe53a9245c710bdf2492879894ec1a4a161a4c839329a9ad25fcaf8aa647d91ebf65745f36dc747b993e64b7c4f2a4792c4f189f35a497f1c76825e22ef49736ca855321f25f6f066da4e93cf7c4cb8da50eec454c9f53a074be38e3de9b921c7d46c1804962f4e914ef27bcf0c13f0c2ff33fa4c1bfa3ca41b28ffbe07c3f120c938d3a455f92ec2f33e83f6e82c7474ad4c95cbf68ade8fb55690397e92331c64cede2c09db6f95cce5f8f292e7e4b9b7e6c325ad058ead3d89cef4e97e6dc91b64f329fb7ac58671909ebf4d44f27a2619fc941a1f7c89f44cd784d797e3f23c24c7fa4a33503b179a1293b7ca29ef3028faf37f4b3451dab89e544f259d10cc89e3eedc39e6bf2333f039b656bec92668f1107b64f6f455e64cefa6a4ca1d069d1f492641c829de4f4bab5e60dfe9beff8f0933517f47a0e98a256cceda7566577f5548a7784f8442df2a7ca7a7c89e7)
(br 210
(pk 7 20 0x52b33bd24314689727dde8ddfb6161f8ca81df63f69b34bf07f999aa3367c4c809cead264ef3b829497ed359f61554cd9b8f088142915229e4530fd25bf607669ad3e32d4e325514cc2789e7)
(pk 9 32 0x54aa453b2056ccaaee6bdb5e77a8b1e7b20d3d8e6f282120292e257cc3a9c3e7f40bcc4a05b7c53f161607d6e6bdda8e93e5b816cd3e95090ceae8c8352ef91fdc39dd552e6f9506c14539aca150fb7de67f15d29f5840b69ed78aeaa12059be552ca70720b8ffe93513b0d29ac057f64b3fbe587e0d8366a2d12e3f26a0b616070fb794938f6992e27996f1208e4cef906a7f0502d8f668a515a6bf187ec7a1cfea5828a797c2c4bdf21e3497029fc0e37d7f024695fcc46a655dbc97b3e864573ccf3ad40a6bc6e59ab3539e642432cf2297eed3a53ff463bbdf33ea9fd2a6fc3857679db4c6e4dfb7326fb6bf0b1f2e303cb854de874b9fdc20705856cfdf62070bbcdb03d1546b1eaa4b10be6d4ecd3ec6f9529a35a6a70aa52299c0503933a5244b5b8415501dda7429c1a651aa733b49d80a9d872cdde36c9d66aa87c77b0540b6151b499c72af849bd8e104b7553bd3a764b7b40d11f2b34521409fceefe97e6fd169679483103183df4b1159ec763c96524fe9a791))))))))
(br 168
(pk 6 23 0x27f029721bccdedfb0ed3c4be642c7eaa8e77b8d969363ec16a3d66aa935e01bccdede90cce5ab7ec96ee61f5902f37724f189240a17)
(br 20
(pk 7 27 0x1f671b8894cc4f4b47567d55320ad903b0edff49a9d2cc394d24fecf27a044b2167a494a0a43b5939557e3fa1dd9b610ec915454e369f1be37a667a4895166b778aaa0a4b880ab611d3db6f66db3897ce7ed2c7)
(br 76
(br 72
(pk 5 15 0x9e9486770e653e4858dbcc59dbbf88ebf1171e23ccd168bf59d3259dec3)
(br 118
(pk 6 14 0x24ac8223d1120e9987ee3cd1d91902a3439127d13ece9e72a97d8f28bb9e22380cab4e17)
(br 117
(pk 6 20 0x81df2290a5cdfcf23aec20994c3e6430fb279d9154e79c87a61377f6e0f719225b219e753e3cf3119de68945cdfa234c54030d96d877c3e430ba9c8a9f3392e4f9959f)
(br 48
(pk 6 31 0xca59fe84ab42f0e7ac0306bb5ee4d008ab0d4efea8a187f534cb0e8cb0c560f6d9e7f0acba049e257b10f6e3d90d6c618959553ecb24f35bb096ca7ccef3)
(pk 9 34 0x552d440e864f25e64e24252534e9dd4532c2cf3b4a4e4f13dee1c235551228db4b948d7323ee5a45bcdc6415113fd20c4b93a94db1b6e8e4f5996cc751f590b3de1f8358564b0fddc8be8edaf63f17c748a120d98e8bca08db1646525dcf1514c8ee930facdc8244f11c1ad8904b69307864c8bd8b29a88e586f367966483f086976b49029324c81979c92d9ed3347d6e2a22aab4e212794d9e41a668e9af120a3e3c09d2dacf65b51538b99c4f30c090d2e02a8cce2f08f6d324b88d32d6c363c471b10e8afee7bcc13c4f617a3ebab9a556dbccce7cac584b1e7e54748594c853341a4ac9b5e96029f61170e4325dacf38e442cf0152edf3152efea1eda2d21c413389e23a1e3c87763ceb6c3799ef794febe42adb6b3380a593ed1f594126bd32076185c065911a898fe9c05419153e0549ef68ea25992de501533a60849d3ea2d3b38c9f14d165bbdc8d9adddb2721f7944bd309c7c470721c6c4508d2d44840e9e7f21d2e4ad68179839e82aa1edf64103efb9a4d7914d307e22ccce736f8b1e4187e64094d71c3f0ab29321246f3fe91)))))
(br 80
(pk 5 14 0x23aa215831c68a8e4f92dbe4f3bdba176380a99)
(br 82
(pk 3 4 0x9e7b43b1e99)
(br 72
(pk 5 19 0x1592fea39fd13c3b1f93e4562c5e0c689fde3c96094f716380ac345a99)
(br 66
(pk 4 8 0x6fb78a93d861b1f65f89)
(br 58
(pk 2 1 0x23dfe7)
(br 12
(pk 7 25 0x1de1be8219e989fee5192648e6f0cddbcc3e7b22927e56d78f74b516b897e34a3a972787de6ee4fcadaf71490cc8ee84b1db3e23cccdaf6199c0537b1d1d79b7c868b5c58fd1959ff2c99905558f)
(pk 9 33 0x6eed8a915671d4e90c964f13c548ae2f6c31ed293447ff38bc927d9df06a29927c63ce8aff9c9e76219946aab740522b4a7c6b80a0fac3fce7194aa80a7da7cf68d02dba76f19331d45a7e5492fc7d15b248c1fb77225986468d695ba3a455509d2f321181442ce13c8ddc1826e193c86405ff3a8b0b63f4686c234f86bd8eaf8d328c9db751d19902fe9de4f9f423873d8acd438d2d357f180ac5be5a52467296789b253b1d11c2f92fe327c661069afac591d8586c05c7e1c6fa2f553583402f9e820ce89f27d991c6c58bd0eaa7780a4b517767c2588d8e4fff9c0547519695562c11edcc932ecdc8e31b63ee0d2cb3f327793d8b5522ccc233d95ca447e76db6e8464cedc1a3a4b1f0260d1d5512cbc8ac5f981bef94f469f64276392bbfa234b6e87cde02a3b067f664bf2671f933d05848a1592a3c4464473247daf0494c93b08376cdb2a8104f984b27872aa1c7c23309148ef9eeaa884a985de13c391dbc11ee92914962af60bc8d3e0c3ce0f6d3a871b9228ab6bc9ebf185e7f367d8586d46412204b7c9706764f27d331f583e472689f0e4fb6bcde113b33dbc8f5dc1a1299db2fc865b375ec4b1b63c839ad2d))))))))))))
(br 84
(br 220
(br 160
(pk 8 32 0x8b4bf3b368e53a7b2196d1963f3ce6f25569a6479365aa1d1d05e669d3fa5b43e7a8c99d692b7994a38be69e2c5479c22d5fb8c41e3ff9224a012db0ce33b45ba455a63ca1984f6d5e7206660e3df79ff8c8cd931fe3d963482d752bbb2953aada6c7a322e2ce930f728f3ccde873b3d96d3a0b5a60727b6f109f0e7b20528eca9c51e392f4f39a56a4ba198f5b232959f2a664d93e2f8142d789786213ced6503c52e433ce17359f2a1d3126c8f178becf2da3d4b11dc77a69991a65d0e52f30f)
(br 176
(br 112
(pk 8 27 0x1564ba96a029b73243592653e99a9f1f9b4e3339c532971e55cb27ce33383dd8bb17c64b89c437b3792ed6a755acbce8c8cb10e493e02a651907d9b14ae520ed5a573287dbeb3276cb64361043e207e33971e7526d1e5248cd97e25eb3e32368146ebb5559b0b3d5f2d8793eee1b7e586f8dcf16e0e4d7f9b6a49c437f36deca64fb7cadf32da05283dedc9078c42183c73b6fe32645e545a532d916a2c9e650fa047f1abcd33029dd23cda836c9fce36b5e0fd88a2d4cf125122501e94cb8f4bf6c321884f24b736a6613cc92466972fd4e5f)
(br 118
(pk 7 23 0x474f7f8efb6aa0f617f4294f26b0bfa7f872f4798789ea59eff015b60e41d34dbf91ff03be2dcbe23af4070fc3b78774fb31bbb6a5ad64f4fac7943cb0eb3e0293412fe0cffb6983f16b0dbf066e94a3b3dfe7f91cfac30faa99d66cf4b9c60e442357aad3e934397beff21cbecf61939b7e66ebb5396c3e94aa6fa7bd90267c397a7b17)
(br 162
(pk 4 7 0x764eaf84ed9fda697)
(br 104
(pk 8 21 0x24a040fa5408dff27f5fe0cfea39e69f3ce6ac363cf3491246f6b3b83124927039fd5b81f6f47db3ce6a4b06ab7c96ac7a489d1a0727c8ee319f8fd86c7949b73512bfac345a52e2c79943e9727991b5097112c5af949df31fa67f8c12dd2ba6a5eb0f5f219ab4209fca502f32783327d320c8eab3fb0d9e1f03ec793c92593e1c6b13e1d2e4af3a71aeaa4b0922cec47eab03a347f5ddfc60753be46fdb7fb7d866fe9938334a4f7b)
(br 154
(pk 4 11 0xfa4e971f52ffd5595d5a3929b3d4e4f)
(br 88
(pk 5 18 0x3ac14a4f5a341ab2db87c7b9710cf7fd3f95ab41df67a051c9ea771)
(br 46
(pk 0 0 0x0)
(br 70
(pk 3 4 0x6ff34b93ea7)
(pk 9 55 0x8e92ca58a9761923c6e4bf64daab340fd72c31369b54cc6b3fa0a10447e0596c499cb73eb0dfe6522ecf812d36bb72c325a8dc97ed9adaf4f8cda9d462494783ce0c85af58fdc74df196e49b1b966bb725fb61936862479b5b207e47bbca11ff9c27071dc4b9ad9af3e95cb68f44bfc31a5a2dcda092f72c03e3f5a0bf8c797b9470a4529647b152eb3ede6b6196697ed72c3136a6d0fe1e80e7512a0831fe1747f334f8d72c794f3a4b94498eb2c2b51d59b09b512de54f8c2f29e75a083971f89ee49b6691d47a3b0f47943136ae5bf8ccbc6824648e93c4ecdc7e1cb8fc0fc8f3ceda96ab96fe361e9963ca3e30486b5e8192b3f1d62a5cda05167d64795fc68f8f04637a3d8eb0cb724cf1f892dc1fb2d9ecbe149b58ea7c5ab1f92c660ccfe6d45b9526b2dc814a1e77b070875ebfd4a040e4fdd08624f59ed024f796b972ec383266b9618a0ccba736bc23a5b912ff67d94925bfa4d9b4cec781fbb966a9c8f8c96ccd832cfbd8963327dc61a8a085224b33b8ead6b3db49799fdfdb3ecd8c9e75512ffae58f3a3cf3a7e235bccca3f92e7d0f93bcdfd2969418f4d71af7d0dfecf1fc870a0a1a6218a1c8f3ef5127f4da729e72827d5e81cdb4adf12e7bfd028e18a87d405d9717f5be817fbcc3ecfab3b9c3d2050eb64cc66a717)))))))))
(br 184
(pk 8 20 0x57128461c55311fe064b14c39730f99e6a6cd33a664083dd52e3cf99dc964faac9e5a90240afc94d65b952c8eef2c23c95490392dcf92a18de7930af532cd63ca60f1ad2ceb2fdfc473ff88493e99493f92c6f0f5b09d2e8353b6ec3239285c2f7ab1efe5b152fc4b094f6fbd82328e4e243e651cb1496072fe1dd8992a24eead9da1d8d044f24966d431669fdbd5999cec9f8ea2d23d9984e92df6b75129dd1ebfd662aed43c6bf3cf0355eb16176d)
(pk 8 23 0x34c5dd477f327c5e79116d8e4ea05339645f91d3f76b32ca191c194e99d3f3ea0db62f712ff4ce20ff30ef6de6f2222479b6a3c296d9e3325cb38d64727917c0517949a62e834ce78970f2a2cb6b145e67dcb1b45cbf156d99f7aa70c447110e5dbea27b69c62f3e9dc4f6dce98bcf01287764e1e12edfb7e637a19069f35f527c0fc9b47a7d599c6274e8bdfe7576cfb201fbb17a25e4096d6db16a636b389d3c88a0c4b3e654e79afcdb7995ea74e902bf7f4db7907709db4e95e6d57c9dec763c6ee0e09e2093bb22f5e686cf2b52c236636c25c4af2709f3cfea5a8c3ea70383cbf8712b1f49af274196f9e50e6b2203a069cdb0b4f3711213b949d7f00f5ed2cfebacda474253f3fbfd9e4bb3d45ebfca6766d939fd4e13ceacccc923))))
(br 204
(br 118
(pk 9 38 0x1fd17157687c6073d934b687db45a3ca61a79bf021d8b92b6e7446b7c794726b3f9ae058d71f88894fac4f47048a8a53c94b3c281ee42078fda8fb96da6c52daf250fb8c4b81dbead6eff45e7f2532a74b66d93ba97a0fe2444a43e4e4aec3c1ef4d1d3ca1db6b8fc0f4d86a9a8bd8f674cc121d4663ca579d9e435339291fdce3f4fadda71f1013b7d5c4d714126c5708893f7a1bd5f5992a88784ea5d7cc26d1e9c5219bce7125c3c95e6572313347aa0f3438796e9d23cbccaea66bc8ea5a5f3cfb963f36a174fad8f0cce3699e753a66de88e3d01e9d0b49b47ade91de68a22a75b6f35a822b523d1695d8f6138d54bd33a0a4aa70c4a5b607e2f1184bce0c6f798f63e09f71ad5e3dd12b9951a3dcbab554fe3581cfa7f61cfebd80e588f80f445ea1c5d5708db2691ffb664f1067b22f6d44795fda077ca7790f36b4d48d873ceebe5be0751224b93d02b64397aad3b3d994b61f554a4b93d8f3c65fb3e862a709f6c9427b1e78d5f510654e4bdcb8b0c9153379a915a8eb1e4ee21cf984a6a7179cc25f048f9e754f65b04f1d59949fd46ed62a2d713d87ccb0e176f87e9)
(br 112
(pk 8 32 0x12e1d46646456322a4fa73fbd41997c62f1a8335042b3eb1e7077193bc43cc6a90445b5ee3b9671c7e154d9b6f302a6a4653e03f3149fdc94123e6688f38c4e3bd2891932a354794995a954be8f413e7ef36ed12f5d4050388d1d45a8f444ce4f89077b6a32bca40b2687c5e4eed4ea2d67b1eea6d9184f2e9984eceaae213b284e5f0f08ff31127a5c0ee29d2f5b48f41ec788a9c8ea7cdae2ea08fff3d385b19b081eb523a9f4fadbd36a9f1f8f3dcb0c41c13cca917c623c4813c6eda04f6e21f36c3de6c7bac643b88f727f6f4cd7aaaacf3929b55a76b367812d266880e22056f287527976295d45beb325d0d84bd28e796d02a736fce3238bbb6c3c510bca66bd9ef3559bca0b6bc0519dcb072055a9194c890c40331d2d88a9d3fba14891bc3dbd51752fe9)
(br 89
(pk 7 25 0x81218b61f4090cc7e8acf4d5bcdaf35127a64f6a2579b5e588a7ecf4779a042ef96fa9fa8b643b316c25d5b60f2a3cf1fb1e351bc54ffc47b8745a1528888f7a76cfe992f486f3369079e87fe90e2ad0e8e1fadf0534a18662f8ea9686aff3a6479e9d354180a9f12e0f0fa04fef36f0bbe5be35d8f6f9fc1e2a2f86a9ab0c9ef6cf1eecc5ee299d31fdf36b)
(br 104
(pk 8 29 0x13bd85247db2820293e24cef75136b3c8a796d6df8fd5586fe34fdbe56abe57512291612e2829acda7f768a427cd3f5540a5538ab0507b6ec79eb618a47c4bbe76ed9fcdb6dcb5569b48aa7dd0970a9cdaf76794a8b5ff41ef1f9393e4d465f2df414fe63f6b34b6d9e6d27d47fa6ed3f53cd02db35d989424733a2587097833d9d94b0f4a08fe879ff1f8ff192ba759e4fdd6f433bba2aaa8cd4a27184b8ba9aca4da454eb1e9a9ee2d3749e5aa8cbd4bb3d1a22da30eaa4508f45d83ed629e1c8fccf4a67c095)
(pk 9 34 0x148ab4c48a5a2e4a232d469179992b1456cfaf32196b3f28ef4de505b87a511884a69a2b37990dbd2d53acb43e0b5b562c95e3f03d6607c390d86a9bace2937b690687256a22407a6c2af59981f88c660b5dc9c64adbd0933c746fd32883db6526f13f4c24a852dd7b1ed4896dabe4783caeb97a4959e09dea7e23f0f40ff70daa5ce52b896f58f7f1a89c6474668c941ee44638db4436f8f7a545664f7f5860f1ed2b3f4c4b3a0dfa744865436d6ed72172b9f2bdcb7224fe875cb23da6cf17ce33ce03f19a74311291c18864be616e7f172c3ea6dd6a1d72c311183d8af76f53a2b3316a8ed5064c32ad4093de6694314d5a7e7f59985ecd6292790d872ef71182b65d0e861f37aab0c9f4311dd1e4f409b79fa4033b7bd12e248c95f51849ca4ed12d37baabcc3c61d36d1b674aa563d4703792c75467d282a5a25a7a6645e097997f58fdae7e14b5b69c66fe21d8b51babd776f5fd34d02974acd3a52b2f3472b788940a4f095868f0e33a7c958be33878d732188bc5514271ba1736e1f4b589eb627a1dd53b444ffecdd7b00fe8b6ca8d3a207e18a668f4b50bbcca5c52b1dc8f670dd6d51c96a8bc4399a7)))))
(br 160
(pk 5 18 0x9e5c3dbe9d40862de8edc6f329d2b2920716694f153fb3223d2cd36405ace5e6d)
(br 176
(br 236
(pk 7 22 0x13317a1edb62a9dfef3219dabeb30e5e44673f5f478e4af6281e8b92187c68eaccb3ff07b8c71acf7a522160f3c9b52911a2d17d2c43a38b8a58fec8e32cc7fa3a9ac658f45a19b8c8f2ff7a2fa0c9f0c4795320fee413e4e7618ccabe872a8f88dfe0fdb14bf4cdbd6717e2581293dbfa871da7a9de6433caad1)
(pk 9 33 0x12ef32d43e3474f6252d49d861f297728710e8f0c53ec797e1e32c1cee4572cc24ced0427c390d86487c276b336b6a4cea89f2e4cd2ca41e8e1195a0912d43c8f36be51ae6a118b4cf079e68738c8ebf291180a4f9b4ce4b79c7d7988f2e5f1169b50787c88629a9e717d55cfa9c18fc8a6bfb9555f90e88f3bc86f3b7991e4f29c8f872162543bb90f2fc8ae594ef208ffd517ef3899f993d5486873d96e0c0cc89b4f383f11451d5af3219b51945ae2a7170322be8ec32064968f486db29599dd1911877475a8dabb17c271708df298fe9cbf08f4f3e53b6f54ee303e2d36845ffc4e2f23cd13727722cff125aac64da4f8bf64970b5429714a1a8c05118b7ed56ff47910e9d7a559c9d81dbcadf08bd80eee30b782fc68953e3cd38869a653bb7cf7b61af0cb8f23e61761b7dce13b0f09f7951522555a5c9a051ec45edb7c3e4317c1c3127109859f2ead5b233649e1799))
(pk 9 29 0x3cc873fa55be62cd79e150f30bb4ebcc88ab0e862f4e7c5e9d6b67d91bf8455e699b890b1ec35585cf3bac08e862f4bbb15ca99cd72c2434215a30af6bcc2b9e092397cf30f1841e4f0f55bc0f13fc583d1c958962497de9c67f83d9c83e22f02bfe40e1094cc7ea12592e1f544b892565f2abb89fe7dbd4ebb2674e8b56d3325b35e124fa2d0defe862460c77c572cf383477e643b8d664317cb61762d4eb3b61de5c9e658622a4a4310ecc4f4b45a4669c8f03c0e7753bfd67b6f617b84234b8e4fa076fbd91e18996b32159152796e6423a4255fe672d5c467c2119989fbe61f6bcc2fa65e618e7d54e8330936adeb3d1e8bd2ce36dbc84679f76207d5218cc248ccd54e6dbc8b62e0643e3178be4f91e882dccd8b3383f658a2d1daccbc67121f63dc4c3be4b87d57681f44579d1afcdbd6dafc758ef888b6bb929)))))
(br 76
(br 170
(pk 0 0 0x0)
(br 204
(br 112
(pk 7 28 0x512781c4639b15a2cf2796a9f0a78ca6fae2f8274a7f1c9defea4b5d043e1e26e96941264f28bc43198edf40fb9613eef1e298f44ff31d707ee31c6ca550794117dd71888b4f7f68bb936ac7b2d1781945adaf01572c334ccfa5aa3d16aca07d56f4ce18bcc88225a8178845b47411caed3e52654821aa2d36ce548202cd5daf317dc4229b3689)
(pk 9 36 0x36c2755874d5bac34eb3cce7b079556c834516faea26d18605dac317b0e8d27bb25c005057964a4d275535c540e75db6b3f6c9b736deffa6dadb0c077f77c23af5fd0d169644e33a7907860f3fadf26ed89edb598713dca279cafe6dacee902947c3509e8159471551710921db59e67ed8543c83c321d286a72a64fd014b6ca11c1e544e87678d8439725150dbbc4f5507baa744f7b0d5b63ba18ed64a81f4f21b6e1c7799015c4efc78db8709d6c5b977521f3c9e7786a9f086bd22a883db6cf599493c9f0df98237b59369beec9ee29901412efd30e8347a9ee090f03f47a73995d5025aa8caf2a5ea746d9ae4dfeb8a8dba7f5697a512727a91b7d48c69ed936070f83cbd2d5c59c65cf25e0ccf1c6a5140f71aa7f50ee2da6d92f9824208a25eb6e4507a3e9b0d063d6950eec814b97a278ab179e4ba743c38ddb4d649f6f45e8a61f377911ce0b12546bb4149a653e96e468ae58138fa06324595b8fdb8c9ab963ca9f599449ca0d5fa235d8ccdbf332b8f4b96fca1e59a9e6a25f1d979e708b47a729f887412218d1710e55044e98277a27689196a32bcfae8311cebad5e754a2aa05046338f0f6eba387d062ebf))
(pk 9 31 0x4f03e8a64df3bd86c7bfd0cdb874b7f4f66f5c68d9e670ef22db0f90c8d2a1e6d90e8f44e2030c64128a7c9056c471701b872d9ed452c541e99b3e4cb7d466736a06533475c445e46b2c4ceda239dd3967d7e7fbfa779025467a26d27bac7629212a11677127d4e5f9e49e875936ab99e4710e0f76ff13a07a3b68ea2d4cd06ed1dcc5091cab41eed3dedace64769d5e9103fcc87714e90caec5421701e22edd639c85fea2176d28d38869db24e836d0892727c39d627ad9e41e96239f29ce110f5f9184331655da627d0bdc4fe5f9628f44e5993e5ceee7d5a2b8affa13884e11d6ff671084918af448eb1e04c759e6443438af644476eb4b10dc58b51258857a7d8b34f20c3eff8127c8667df05eeb15c6775a3d3bd649f179cf8b4c8ee1d446d45e995137262d44fb1184ed79e211b91f7da3d96dbe4a4b51598a90c3c12da35bfa5e9f5449f59bfc97cea899ef4ce990fb6d4509e8e4fbb96196a43799094821d9835563c5f3f49f2f0bd7e1df642e6d4b52b93d2b11db4f23cd16bf6880a6faccc9e61fd7)))
(pk 0 0 0x0)))))))))
(br 154
(br 134
(pk 0 0 0x0)
(br 112
(br 160
(pk 0 0 0x0)
(br 116
(pk 0 0 0x0)
(br 81
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 109
(pk 0 0 0x0)
(br 135
(br 129
(pk 2 2 0x5c96cd)
(br 125
(br 123
(pk 8 34 0x24bdcfd629d9367ba955696d9843cd277a3207050e825eb3cb0d9f2859eb62aad680dbbfccb9d4771b3d6f2db78e9ae4f9d4121d35f2b136fa32deec2feda5552e6b86a7d4fc81bbe6903d3258347ae34cd05bbba0af2c961d657d49b1f013bac79ce4d27c8b656a3f291dc8f517b149b3eb6ec83e2e1dc7c560be3e4f9fa015946b6dbb862581d490900cec96a2f761290d4122b6567ac9feafe0df4b0c8b0683ca9f3ef)
(br 95
(pk 9 31 0x52eafb0c4b9d14951a54d29d8a5ca61e26de5b046ea34fd89b971258c6fb70952fa55f33baf9a4e8ac37c31a65c3a796c20efb9fd83c37c338b3a9863aa29876cbb8ee2bfa5ef7bac92b18fbb729e98fa3b12d490501630076ec312c6ea629b4d7dfc3b9c5cdb36e5962cb4a09e33e57176bb86fdac745ae561cb8a3c371231b3548c676e27cb8749a585860b33688ef3f32b9231b07ae668eeed0c5cdb0816c6cb43c4fa9831a7c974a48eef38069fb0b61824162b09fb6e0117847ba5fb7ae2c6a78e94b0d248f09220ac8c9194dc48f49094b591ba249586373f9edee76247ac425736b727b04ee9fce50ac1265add821c94dd723ecbb8946e7941be97bb8c0bc65334b05c233bafac7cbc4ceecdd06e22159ee0a29b370d82dbbbabe03d763946d6a12ccb77921defb3b03d493d847ee5891f3a712594cf6ad1ce10e88ebb8c62b618be4b335494caf5)
(pk 8 29 0x149dcc32561634e8ee55b1d18efd714fbc81cfc777b005462b14f6c631b9c52f51dd03007a390ea0611ebf527dfc1a0883cd775db5e4ff503d8d2913385c55642b00cc64f8483cdd447d85783d12c95fd8a2a51e16dcd706e923ca3aa4d815a502c72d938ceb0d4c761378917b04b7f256326dce268040ea5cd12fbc630ec05fc1a658562f894dd827b3882ce386b2fa7b9f4a5462e5643ee11b9294d86dbbf8171a59f2c75c567b25cba2c9fac824cb40d959126fe40114d594e949ddd12a6897dc55b1b75dcab7b0cbdb8198f5b803547bc37a554cea2929fb23c24634a8191375fcd26b9a54889d9d5fc4bb66e7bc4a6e7697293de3623da8fe82b6ccea2927b1b85c9782b253d3)))
(br 153
(pk 8 28 0x73b4cb5098bdbd33b891e81b3dd749796f911d58c6d39a66b48a8d9862b2ca2c14ad83ddbabaeb2819ae2e00d034fdfc1d0ab580de9c74e500dd763c1d3f503608dc3509856ab4b2acf74b23dda920e8cb0f7540cf76b12dae40eb401170e77b9afe5d4a8d725d7c9a32d1616eea6375c5ecd771506b89d9f51ab205b4c02159fd5f27dfde18f83e3bc33dd2c1bd305fb53f4ab22e2f61fcb7d273baee276cf495502c5e0f8b765a9d95b34448c61972e6cec72cfdd1ee1dd7211bc6521187c3c376eb167f3b2bca4734661b76b4772d93e0f1706e1b772d99b07abedd7117b7a7d1cb3ca4ed24a81f0343)
(pk 8 28 0xa4ad016a49d22106065f9d80b7f14899ae2e5a586172c335d2c776317efec4497a635d86f6258ac4d32d5acac2b0983a5fb7d299a54d31fc720d35c26e6e9bcb6b93e856134a66cd3523aa696c0df717b4d650d5aa3075c5ee4b5543336ed08d960350c3d1a6b291781d4a0756e29738967e7d818aa632fd6485b499622df63ca497a64d84c2b0746c6592eacdf25f780f458e5a63740c260ea74b77bcfa2e1192d9acac26170ac1d26d4666f0cab16c6fa5d4ae78337a595a7e2f51bf84d9a65ab5ef0b8a849dcec3eebbb4ab22d28d41cb48fb4fd558b11a8dee065d731b2b26c2637093b9f5fd561f53))))
(pk 0 0 0x0)))))))
(br 121
(pk 0 0 0x0)
(br 109
(pk 9 44 0x28ca8af2e2d935d25525d540b25adb362b8acce25d9beaec3b13231a56d3f05746ee155f8a3abc51373cab14e5f085b6984ccef7b361a09b3d568325c5e4d679b85cbf593ac2b9e99e1166e342f308b732b4cef1cd4e7aecc253eaf78eead45d715e487c104afa5cfa3446940b745c2960a19b05e1a3be7e829ca172a1abae152dcee05b9bb2d9ae113bdba3e337ef11a5d1bf20bcae38ecef2482f8fac9d68e9ccae37dbbb07e8cca33fa45e5b1de396ea254a36775c0fb37fe5196f9e6791b1576040a622068282bab2d9eb3604179ae5b95d8a1f736ea959ecda4b9f2fceef763d46ff4be1ed18b025b0bb024094dfeb29f9ce5b84b027d2dce77fb1e1715aa391b90adebaea3c2c36dc3ea28a772fdee974205f9173e0435e0714cd9eb2043446408bd82259eba897749a66c46829eb7bdd82381ff215de20481c2e24b56e7a8bae761b7965332a0a3711a631a02df3ceb336772fc55de95248fd90a01a8c20bfcf587f0f690aadeec72bef83ab33f9ec4e9d079aca4bd6da1c864f)
(br 133
(br 122
(pk 9 29 0x28c158e55e92fd6989360fcb9158269913bd8ee7099f33f31c3efa5415c2b1f39a5d867f7bc92f27e945d3e99d558aa63ee10baae133c653106fa4d9e33f975330fa542ed0840b1c9364b375f5fca0b6a897ef51bb58e01975b73999c3eb72491815b4a4e1551196f3c5b24f526d46d2ed1dc7c988ee988fa99d56e25c53f8fb9e298bf0f5e41a065d496087db13489629b395c63aa650d405e94a5f6ba63cef1f2ab4be41a452ee39dc13a30ae088cc20fa9b1ec76f484e76562dc5fd45446cf04e490696691a931632fb6dd756c69c7096a6c2692a425734e380b5d5b6197de09b85d18d281c8ac7995a6549e898dc88e6fe1561a8165e2a53694a65212e87d8e2b13d12e1aa1330a29741f2aa56306f1e7712c91353dcf115fc8586ea239f81b2defb7b8973f06dfc5d5b6951f5e178e6eaaf9160723a732f339149b15da5756cd384fa229f8567f61cb8935655a293484ba1f60b62ed84ce9416b9b00ce3155d83abe2aea4b7bc6c574b12b87c9a234915d4dba4f434ee3391423c52b9ae5d4b80b426c56c1f778f70581c3e189de4d915851e9eb35d86438e22bf8235bcfff)
(br 117
(pk 8 22 0xaa5bcf13d5375d7dbddd48a5b84c6e4342609e3c02ffbdf12e786e404e3b717eee3d6e2b70477d9dd82df22b3816bc8ae627c4da7a8bfbe5b98cfd4192d8281a0add0dd1826d227ec9fa832e9165899d821b970bced58e7ab618c5f0d7b96e73759f8e6bfaf8eec67f16b8cfe31a696fbb39b34d3c4ba31cec978bad6283eee17e341f5b1ccbbee69eb4663b5c35dc5dc20b1c028d5f6653ee78a39996fde4a0345f329c639cf49e8bec61f7662f3c8f66915ef2eba9789e89b1cd8e5c9e9793f4534ae80fac4dd995f722c57d665717bd4c2e91ee298a4bde104e6ee650d8c63ee6c024ae7dd58ffe3fd4c1f2f3bb3d6e5476223b2f669f5ef39cb7ed)
(br 115
(pk 7 28 0x3e55d7a62c525f0e9259cc5d5bbde0dd3685d7490ff5d4e1999c2b4c5c5a4ebe2b4cbaaa559563e9fb97056eb1bf25d57e592fc4cdf55e12ac6c2acf5a6905df274a2fc4bd70ac2e372dd2c1b2eacf8be84597186bb0caec2b39447eed4541a1b251c95e19b6ec57bffa9b1b3ce7)
(br 165
(pk 7 37 0xce5d672168300ce66dd8d8a31fb82f4ec78466590b00cc7823d73f13fcd8c60edd32954ba2567df08899caecc7cb4c2fce73eb11140eaf0ed28e3df3e84cb12be062e8477e49034d1c6bf37c7db13fabe570ac363b2acf)
(br 192
(pk 5 23 0x1bb620fef962cd33b486c2e51f5e6ba35c5334f4967d05ff5eeba9b1b1def4bba96ecf)
(br 187
(pk 7 28 0x73767d0ac92548f26d9a5d0d89d332dccee22ac9e8ad9ac6928e9e37bcfa73e930c0c36324bae2d2fea269576c56e4ad44cecd22dcdefaa84c3e818fb85c5cfabe076e93c4e1b0aced0984845cebfabaecf)
(br 197
(pk 7 30 0x154c77be94fdbd569277cc6d8975ef4cc1cfef6c50a5dd725ba93c4e1584e225fa341a54961f6373ef74b8fb19f2bc2e1581d45da452166a06debae4f13b1df4f18df6c56e08d587c6cc1ebcebdfc1ba9856c7e2cf)
(pk 9 34 0x1a64c49b732d58b2acfe1739898fbd2ee4c6ed968bcb11159c22e6fde7379a3bad1a58b76cd34b9d9682d2d45e67576f4762445c12aa110ae877d895e5668dcb7a6365aaa12572117bb55f2bcbbee2578c9ed1206c139b2d41c901bbb09a2e96f55a2f60a893d57998aa2f399f4cec77bcf722e0a3d76384af28891f575035b82068bfaf4aa9cc572f319366943c417cf406b090a0c9aec558acdf4196e7f61642a7468166b93de384692a20bde4e5d1af249fa7aa78187dc26177a63f8d93d99a510e0815e27f0d96e198065d4cd2582c6154a85da5a73d711f6c533a4bab7c4e42eb914ba4d7681fc8f7ab571037febd4c362c24525bab3da40e7fd30085d6c5da0c63c71b17100b7c26cd57cd746b3dd496eb99b065e08b6c6aba92dd767b48c451216c51a5d7bd96962cd75c96cf694d89fd79c44ec12a75e36bf34881f5e75fbea6f79d7adc363ef553b6925b0508e73ea29d7f5cebd9d9a75fd4ebf884540cfee27397fa40e977b86c96ebbacf44e15b3d9440c09c92f6c46c536631b1f789c2b0d92dd775e2fca88b9a6717fd46378c4a81f109df475ea629afd9a675b86e2ec71f))))))))
(br 131
(br 103
(br 160
(pk 6 27 0x43872ee5abb94cce6ba677625b862caccd9364d6b9316cca098626ec39db956b14fc850ecdef6d5875be297dff)
(br 157
(br 170
(pk 8 24 0x213b7eb1edee3f9b99666f4c7eb198883867ea93f83067ce7196b7337ef475311bbdf488d07131f9dfaf2b19b7eb0d4cb7c8de7a7f2e19ae420d3f3adcd6872fc279a3bf967b956f71cb48efdf3d4397e3fc7bda3fb0b34bf17b1534b27340c6e758ffa42685196b993f232fc4485ff32d1ec72872333678cfcfb62b5da42afb4b084aabb1d31bd76e6698d47f496a14232fe899aaae7067ff8e568857f43)
(pk 9 36 0x319fdd9c67d1799cef8446c51c9410fa7e76335b9b339dc0d5db4cb31e99f067e3aad6568f43c7dbdf49a78647b7aaaece5be5313c6999dc0267ce6479b6fa693bad1c8ec8c7d6ba06f2c9ade96ec3629b8cacd354f587934f1bcb1c8491edbb3136ca4331c03d5568e58ceef2cca989f48f39ff90e22dff22c71cf5a65f9a5fde5a1cd6c6691f67bc7598e48665a21826ef734df47d997a4bf3590f34f71f67f5106bcb23c0387a89ddbd338fe2566479aef2f090c723dc3c28bd60e78c07c55680e25663d786defeb23cfce7d1cffb367e4f544727d21f48981368f39bddb6b333e19f7b339b6fab26509a63a50a262c2ec209acf1853b9d1ff39fdeb348f21d58e6dd81dbd398bccfef0d3eeec8563a9d5a7b2fdb68f58a2f093eb7a4784def5999c4673ed0093eadc42bba9c3978486ffa40fc332820d586f50cf3edbe382d5135bde39dbd33bb62a1))
(pk 9 29 0x1ef14a148b73e7ea0cd3d21705dd3df2d5ae53573edeab50efa0bfde1726d333ea3c136bb66c305a739af88b721e177deec525d07b381e3b7d0e96677447d768bd96975a75476fbb0cd607965dd3d6196562bcaed6facbae6c8c82874a3f3b83d84e5d8a7cb15a23339d67709ba098da73d34c3c8f2934e8976cc7365299ab50e0776247acd75f9c0f01db367e7ce23ec1ecb531074b523cfd39ddac26173c71ccb35ddf033521f6bbb63381cae817350c4e3969fb8e0f39c9a2ebba10e66291908491e11e5b56a25fb51f9ced7242b2b6dcbadb6f936489ae3b2d6dc24ba63d1619adfd81c121e318089f43bb9ccd701fdc874d03bda3b99b92217d1defd5ff3cb3fc295db33fd9cf7979ff44e71a6ba8ded082ab2891a1d541dc7009cd24ed770d7e5878bf57109776c51ff2b5eb6b8d3c7629740f4e51c9f70c6b4d7bac4badeb8aab5ca6aff56a1dfca5a83a1f629ad0a7ec0b0081d24adc3078ba421339a49641d5aa73390a9f816dbbfb6fbde52d2ec5d7fed9fc72a695d955f)))
(br 129
(pk 5 16 0x85b341a1c8b0741e7588ce6aa1ba28c60f77bdd5f17704bd)
(br 157
(pk 7 20 0x65ab3fb1cff633b68b4c8409c9cd4ccff5165672a48622f3fcddce66a3c15c74d8ed5fc39738a9ad33144ca464dbb2c459e9e68858dcf85e23269cfdbef63b04eb098882d51a10977242ce5179c6232c5f42d5a6762ec31aaa3f2ae5af75131dc669e3c762566a37fe11d9871c77447226fb4eb6991ecd0f29d0adb)
(br 117
(pk 9 27 0xdd31f4cc7df5d55394724d96a9283559ac1e3ebbb3074e73b8410fb9f3dea3f629d84aa9f9dc49e87584c79241e5a3b87bf81d03afaf7bf413638a48b28f91ef52fe38dcc5de2ecdf3ba16d884a9ef5a8ef09c68c233191e4db082f529e9e3619fa47937ef2296aaa0f0f83a0f81d83717603cb576e2d30683f06f2ce51ad9844eb0987cece531be54103e0fb1d72f7c55db9b34c43518fa61f182d63c85be5560d44b3af8ef969941d394aa2377240cf890b0995545c9f259bfbb61f8bbe5bfb39eac1f6bed0aac65235974045d7672d9a4bb4ca739668afecf2dcffc11132dc1a739ec13df4d447ee89bef5a7a7f61aa9141e3f8f916c25a833922eff8225af139dffb676ac84dbeb37624d0f93d7d7f61ca2dcf90fc7b2abebf8460c8433e98bb15390936ac217ff951bb002ed66cd7cbcb09bb12aa16bf7)
(pk 8 33 0x6f5c71c5edb39cc707e519e9d98fec32f1526c2f478e7fec59959a8fe651cb16739dd13de7d46424b5329ef396db8972ffc743a1394c72365a0f5d3deaec233419beba0a165a0f4fc2754097fb890a5765a18e38740f7960206e9a6ff663ed750b6c7d0e8520ea1138e63b9c598bf1d9584cfd51fa7aa33b39f8855ff5431394ff0f11b2d172c201ad229cc4c484fd61d59e1bb8851fd6e6b7f68d22cd7618043ecb4ca739cb240f30b769895e31ac525056ffb8388e5bebc70cffbd742e649ce3ed542b963ed1074aa31229cd9683c46496fbb9ca0114fb8590103f7bc1d6b9ab26994ae4da7e2f1727d599fdd87fb55f)))))
(br 157
(pk 0 0 0x0)
(br 117
(pk 0 0 0x0)
(br 129
(pk 6 28 0x25c1d62bff5e6322baecf0efd7a97bacdb65b5fbfc85638377af7f3196ceebfdf3af65aac0df5eeb0364b7bd9fd7a1db69ea66ff2143ee52140d3a174699b)
(br 113
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 173
(pk 0 0 0x0)
(br 123
(pk 7 29 0x75e05bb50522e92d2cfebdbf562a75e0e057d7b5c2369f700bebfa853d7a2c3af5f82f783a133d996818a81df2cdaad6485a0c02a77caaa06570adbef77535fafad0719fa0f52450c48f539ecef9e7f35c25349475e0edbbde65aad06729ae15acb74948b2154ef71b6187d856d1adb13a74fa6b)
(br 116
(pk 0 0 0x0)
(br 135
(br 118
(br 125
(pk 8 24 0x390fa5c07735ea37c8077de58618fa552943a22beddb1ecd5190b7f2a8d453daf12c147e88a75455acd15096fee83e3f92805ee58bb8d235ae088ed16a658b6d9a1bef8bd4607a8eafb04ee88d6e1fa4425ce46845655546f907463c5a9b34e62ebff112c7722230aac58f0903b0d1acd650897c7f1b3b615123ce50939dddbe4eae8cb58b1e3f46efe2e88d2b191e9fb1e3b223e494de344a5f1db2b4fc95858f66b95f41f6b83be92223656cd63d8746375dafe072e4761d3e65c2351ea319a43f2cfc88cd7dba87ccb44f101c6cea030f18dba230a94ce53a9188be463072d704225f6686d574def)
(pk 8 25 0x35c0df1754e8fea4635b32c7f22d28ae79c634250dbabdf9e394184be4ea5776a50531290902d6d1ae71fddccf03a4ffa90565f119528268b6e8ab5825c37f29be88729e798d1a8332cd67715a310e1b65692596278d468776b3c1e23c44b09f56b16c23ea0b49336cc7f7d00f43bb1e68ddad64360ec1875c38d4f919f6ea8cb7a61ecd6d7532e1a5aceb973e9286a35e7d68540e3de1a35be459f5ba9d3f92ceb251f03e4746efe011fddccb09b4ca4baf7a5a663fbac7231950de34fa4bee00c7fb7f0f290f996f7153dab65c0e2e47b1728d29e1bb))
(br 95
(pk 5 16 0x397158c9c9b6197ec865b60f5317def2685c468199b)
(br 103
(pk 8 32 0xf653195f10c54d8ceaee03d381e9b20f346e0ebde7575cbae71f441019731c40b669ae1af2987abe7d7bce7daa21b83b0309ff6bdea77b1b395649c2e93b89ce7d11539cab275a06d73a61ba4e1707606a759699cd9af78dcced229bab18d3537b7f1e320dd49f075ef5385ce6a2d2d30db3c78dfc9a4784bd9d613c31746e98b14eec2eb81939a883a1340cb7ee38802fa1f1a3383d955a27fc5ac045c425dad7941afe52702deea60c5f402fe6b986368d568aa4e3bd2cd75ce61cf5175f4fd632191fe06138ecfb0523f69f9aef6f7b749a2b1fc1f82750f77d6300574e615bae23fdec2fe4d83cee533b1ce9aad66c4e96d1ba665358fb8240ddc2bab)
(br 81
(pk 8 28 0x78da5d895e29a32c46fa9ea2a9d25ddc77aa2bb4d592f6547883fd53b8ef64b1336eb2e3ad8c594d459565478c54cde192d3aec1dd4607bfba94a4b0e5c17b29d25bb07a156ee45b04260d30d9b5930c6dbe1c8d7956f58cd952aac8cf86ffb1d72f55591562a9dbe45d1bb514eb3cd7ae475a319b1b03bde9d05831ef9ac37c5ae069ad87e012c49a7eb7d55653a2a5237c8c573d87eeab67b4916c36303bfb3941a1a9ae7b14ef8e6d8fab347f5d00f57a6553dd38eef705eaf043739c0c14a58b9e76781d9603e5cfefd0dec8a4d6b2360d8eb6b40c54cb35d559b7bdce2adef9e73216a27655e19964b9dc6c4b5260e98e47b4bf53ddac6b0592e26370f19edbf86b71a72ecd81c63119dc1d2ac5c9f539ada6d753)
(pk 9 40 0x96aa5d53ac9d68184a4a8bdef702ce6559b84b630367206cbac6aa5347a75a6296a70e4a91e818d2fec30380554579e2908c6d9631b9815e790652d61d2ad5f103a2304dec1eb714dd6b47b19706ec1cb4c2b40d647f0e8dd56137bf3d5a772dc5c0f7510efecd418040b26ca355b0d67ca61fc55a71558384cb73b8d417215fba9b5c8cfab5fd9e302d462a174cceb2fd81ea3abec722fb749a4f8d6a4e2f618c18d6e71ac8c6b0f0f1962d6537f6dbbdd0e0596ef2cfe66bd8cf6b07458dd82175fc1d39c0f0301c4c29b1d5840e0c6ec17f0981d158d43fb069e72e96a0f44fc0c3d46058eeb37f56843f4d06a3903dab52698b5e554ac079fb20ec8dd03535b7feca60590fcf607458b12a29b485af418349a12b2318af0deeec5d1ce96c10748f090ac26a302c15b5a66fecd3758be2a2c487a43f0b5ea3f559e326c25d8dcb9867b9ee7b97bb0092c75d696222d344d7b2062ebb8301f0c631b35cbbdecf5535d9b)))))
(pk 0 0 0x0))))))))))))))))
(br 133
(br 137
(pk 0 0 0x0)
(br 132
(br 169
(pk 7 27 0x1649aaedf328ae998386cf199b35d8e3adbc26abf37542e6dde4ddaf8ecf1d10ae0ee6519461b86c06abb157cda6fabbb4867439db5069d3babe78ffc55b2af1e31bda642b7ef3e4ae7673bdeec4af11921ef126d3af0945d8b6fd6af298bc2692cd2132aaa51298ffe8309aa895da5f49ff663b9337c44cf3ad6d45a48e13250afaf)
(br 156
(pk 5 17 0x459ad2ff250b91d9d3f2e966898c9d7799b2db3d245b73)
(pk 9 35 0x5d77446f3c95e47b1ce658b6ff83e1b2b9089cfe47379e51a28d91de13e2ab4a6c278cedc5d51dc142657df618ecc588dda61b308d095e59808d78283ecd8e4ae4dd5510bb395a46a3a5b8ceecaea36198eabe4af3366e19b6fff09f068055f2b49f7c5b1b3bc211b8e6a84138cada2271f1dabb0caf336ede2105dfaa0996c8e423769ef962fece32da0aed7c9947278dbccac5d66ec5b579bed715402a2ce378c63e82d92bc9c5527a32bb0ccdae93176a355aff2dcae2b938ecef19f3196dfe571bf6ec3328e55a271f7c98f66caf731d8acaa568f89cb637bb11b0c2b318e4aeff923796e319e4deec67ff2cd9b511de26f90ac88496f28cc28567a6b3eed4791b24cd50666cfd2bc02634ccef7cd57f88a885f1e74b2e70aeec6ee11de1d93f54ba13575b2ae9984cf9358a65df005f4b72bc6fadc6954dc420eff0aec3bf2459df493b73956cd8666c2b15d8a73bdd662f2bc0b3ea6a77a88df1c473cd3045e5da0c02c798c2e7591c26ad61a349a73be4fa1f03ef23666c766e07516155857d79d799b61acc2ec737c98465d3c89164fd671db79f5869213599ccf294ff0fda2f7299ccfa77518dcf2ed06cd6faae9)))
(br 122
(br 160
(br 131
(pk 6 18 0xffd25d3985ccec369a8cb74995eed40c56c14fcfd32c26730b89ada935199c09e97f8bce66d49a8cce0e69c376e21f63dbf)
(br 85
(pk 0 0 0x0)
(br 115
(pk 8 30 0x3355c571b02d67c7320aafff63d3d1169a40d5656bc71cd1a9059357d8a1f20b12d16e4247eeccf6b93da31facd26a4d541381b4cd7c2f78ae75669952655519f4cba69e84c1a06ce8ff077e9d73dd92e2f3c6e6d5f3bd858351a6be13ab0a5eacab0da343e85bccd084bc3e4719f25a4ea99d360367e1326a7af793d5d3d66ba35854c177fcef552c546cd1c8af4bb3ccaae4d616ed5d90b6288ecfc26ddae9d29aac849fbf4dbfbf04576129abe2bc69b4af2531e3eeb5a0935376aacd67b797584f2f79b51a4a57e928d851b8e19f12d556e1d83899473ac24fd4c8599a5e7165a322ee39a64c7d553f5b4d2a3c79a45f1f04fabdec12a197c55a368b72c5714c5cffca64d8dfa4131a9a64d8fbf)
(br 159
(pk 8 24 0xff2057f2de93162468cbebd25cb6d4fc55b7a519a833bf4e29f2e2c53f9c3e962bffd7da75845e7d0373d41585fe2e94c96ab0d4cb0385637cf4ab7e837057fab8ca22d54963962ce32efc93679d2130aaaff2973e9c65d3f9dbb9a4ea798f7786d42c0e82c0fe4a332c8bfc9eab0d4ca1353b752649e3cf27f38686fa344b4da934171c09cf58a8e9ce077103d1752c29cf5b43e099974896cb34da5de930bf1c53158739a95d87bae8066511f91dbaf926d2c2e70a758f518057f28b0fbbab39ca6937f85376da779aeb71a4b13f9d3d2dcfabed3b466d8d)
(pk 8 38 0x1560ac8ed36f6e8b70588b4d83eb13fd9c9df9669949a2b5e829319fb3526130d4e50ad6e059365d3eab4440f49ad344b41c072691f8f202889949a4b4159a077f0e5c55aff7793f1790b0acef62e09ef29d82eab962bc9aab8edd19cf00b07ed1feabd4d77680eea6ba625788bb55def7e82ddd5f21a88fe7e171176c2c8ed303d569eb76b74fe77aacd79e98f49feb3fc7237ab9949a829fa9eb054da47cb7b499da645bfc7eabbf594ccac7b05d5081ae0e38e65d09bdeda08bb639de97a33aefc9e299f4b741b6e0191d260b4af73e0762a8cda4ed680582657127b3dbf8d1052073d76ab6168d73e578058f7f81cda4f6fd8ea30d)))))
(br 112
(pk 9 35 0xed6fd5b74918cbccfefd7fc0b612a97a4cfff79eeb73aa59838ab6d25393488237ff5df94d4669f68f7b056d09b760bb8b75653e1625c70f857eac73abdddb498d8aab3708d99b76f088693c5bdd3488b7e1f53c68ed56f7b6e92a346b4836610711d1b35ce9768d222dd1aa3234bdbc35d25286b1e41436159bf1c559bc7f742bff946034deacaeff6987c9436fd663d2f786f26c2532ab69ee9612c1cbc1b97c918f056c2f498dbef609ef2249adc657751b49566f9e5415dbf15ea537f9fa7ad841a1b9dc8b497fb0b4c9f569f4364b3199ce61fd20fcc40b46adb05da226f971342fc17f31c0821a159caed7967acd72d90c9f8cfec706dbc57118d6160fede535882cce2bd0b0c57ea31935234e3e0dfa834865ba05abeed5686cda0296c9b4158f3f4558267970df159f3a3de3e459aec1469359e2df4c6e06ad93dc7af)
(br 166
(pk 9 36 0x8646ceb0b99d86c2d67c6edd76ff27eed824735fe5051ba06016993c2b3bc2fc731d3f6f2482c656baa39eba9a6ec4bba42f06c6871bb5528f4fb8efe7ca98e691b856ecdefd13cc2f4ab5ba23f02cc78d3bdef2ebf5e293d69baaae11d93d1fce07a8d35d8eab2acb4feba5323c9fb9b4cfd6199c7efbd5493d27bfaa513f2f73eaaeac52b95e4f46a8d27b42a83b049b6e96218e6f05a7e77aeb144430a5639de23f5d9e9518c7d4673618bec16ce03bf95c65ab0bc1f2a229361987af2aad824f9d76f7a356e27ede7eb0d8e6082cc760bf8b7e7c23463bc527bddd5a508ed26728ba5eea7e91ed2ab9e498ce848c059ee2ea7ea33dc16edef4995ca854c7259e531198e1205a4979a4739ff53aa1017aebb518388d9e39e28c6853555e0ad9fe048bab7468e48f4a57752a57b08bb9e1cd19faf79094da4476612b188e63dbba8c6dbad8af03174567519b141ac369ebcd2ea9facc5e5b88ce6226f769fac16197)
(br 156
(pk 0 0 0x0)
(br 100
(pk 8 23 0xec1f4bf56193e8da5e58a8d9a010f2cebb734cc3b039fa998ef15f247acfaefd864f4de449e2a1d912d855bd8a0d7bc985476b68d3fa8d86ebf3c318932bbb2a0992372f699085f3d04a3d86ff27ae85731a516ec2929d5b0ac2a4a42233d3a8d93c17e791a1f79e55055193a1a7f6f0eca8564be8efc33a9eeeadbb9f5b6e9eb65a7e72c4dd2de78b10d5990a75866c4fffe0398a1b16fee6d7ea4b156d033bca9ae5bc93ba31b9b6e0bc36749d59c690bb46f25e7cfec3363bf13ac6ed51b7484d88dd56073f9bcebfa8efc306bdcb6158fd50d88ca1b257f9539bb42b3bc3b895d956f009d7e7b887dcfd5174a8cfa3a7ad1a6b9f5c5cfbb48526ab3dd7ba91e0b08f0abb362c3c57576e533763bf1bc5cfe37cbe9)
(pk 9 30 0x1b437a73fb1da48584ebf3c37a57260d1834e0d305fd1e93e740d4f5a5fea7279f6307143e779bda556c78b453aacdcff33129dec60dda4354e45ac64f951fc7fab250acfe6a0d23ec6ed67b0bbd03362ea4f55926e7dbc884ff6f354ccd88b1ed26766cb4fce2da11be48571c92c7a313b209073d4fd8cc727e193f4f58f168ec39a3c320c4eb42c216372ac74939947baed3fe91bf3cdaba7f636b0ffbb3ba8dda0175eab03b0cd88948ae818bc382aa574f5cfa353adabb9e23399966096c7f4ea8d8a82b1dbe4c76426dad713ff485b761a63b193c73e45d7f56716e6d0bbae46c79f7eb3b2cddc8584a7cf1bcef3b9111d3f0fb1dbfdd76928161533b68556e29cab8f5aa75e46733af7f095b46a36b2f34ea5b31f05564f710dfbbff3bc3b733d51baadcf9df8c6fd2a27f3d26ed3f93c39cfc44facd11b0934da5346974ef3f98d8e6c706afb8eaff5b97d3))))))
(br 117
(br 115
(br 207
(pk 7 29 0x1852a2f49bae4b22a5c722323b6e5d2c7fc96df916454d4e52bc72f94bb1e238826559f02c432024ee68ca8c98c46ff04e5cb30673ea7fedcdf67072237c8e719ea4ff7cce5d6f09402c67f62fdf2a23e15dbde3ec561)
(br 161
(pk 8 26 0x179294fbe4ac66ddbc6323f129bfb74538fba0d7d8fe54a8e81bb1d87d4fa2a1e9bec525736d711476aeebea2e2479f5eee6dfa21eb09e503099f9dfebed47e59f11e28666f10483699cb0bdb78d1b75d73ec2cffed53413f420bdd8aee62b0f622ebdd4e8f477828d4c55e6dc5ed7257da5d95eaa23082bf2a802de7595e92a71cb41a345e776dd032ae14f21a2519f09a34de614bdeb519bee2375d5ae8d6f3d60d0bf0a6fabeee742fb0a27e9e8827192d46d2ba17e9c71e2945fa5117fb85fef1fa0374a348b475f95)
(pk 9 36 0xd23df255e54135d3384d044da42f91abe65499d683735e1b62acf9e49b8f27c7c805fe9fb02c9afed859747c8e4fb155f32b7a0a432c2dd2cbf53d2c93f1b32c0d75bb55393f471753f819e4a3134995165a435287fa5cbe4b3cb2aae4cea29eb8804cb4fc054158f0d396cb0b758a5f934fd2386675a9d061b6376378961f773118f1362934eb4e9446c014a98914f3bf1343fd4113f630097cafa5af27c8fd816daf7651a4e74896a4d1c75af4dfecfc6f7ef84622a9c27fc679737e0c97eaab90dbe4ca8283e7217c4102c029e9fadd252bd876ec128bfc3fca6baeea9ff8a7fb3866eaebbdc7746dbb7f8508f850353d63cca7e88fd5f194044b8528dd6c2ca3616060fa69644c65dd04c8dd83ef2db95f0f9643e55856f1287e62c17aca30aff927dedf97479f0a3911b7d316dc9ad7)))
(br 159
(br 95
(pk 8 24 0xcdabae4b7225b8c8f6192ee60bb7897330fbdf93abf5130c9bd75ee0bddd98e66fe4f528d146f696fb0f431bad79745e1053ae64d82092e23daa8c0832fa4ed405664711f6e696f096bde37f2b9f6921ebdcc7be02ddae38fe53c6fd6e7d4683d239c951638bada2bda6ab7deefe7763dd3a27bfc59460fb39d1c966bf593a76dbb7cbaa677368ed62d3310ba59d5690bfdd2e0bf16e6edbf53a0d3e28b7e794c4beeabf9c964549be4bef7d67719f57d6e3b63876456d59b7d67ddf4c4762986e91cc24bf5698ff5876b1771b4efd458b1d6e2bebffe538c631a5acb5cb0dbf2587af711f493e5ba74dfb6986c731d7f44a345f794445ff85)
(pk 9 34 0x1a66fa06179169acf9d6579967e3bff825c0c467ac31a85eb24505a6539dbf11a31cf1e0caa6bba4a21b2fc45964fde43fde55402a25fefac91c209958cdf0db567a6fa98b139b18e6e76913e4db4ae9ee55513ebf2c144f574d2c767c5d17ef42e9799a8b1d349146d4f57544f3fe942f51c99fe4c42c6cddd5116b1b99bf8d17f460bfa26d2f4c4af6125974e7590820d7fda6a3f780dc59d6b2a7f902e5579592fbec1aa2839c9a336b2c791268fdf261a68aa3df18ec947068d7be7a28c24340b6dcbf082ff38c45c54526925d25d38e39ac845278f851bd7b9362f63bad536e42fcd1634ee7d8a5b938cb7314ecf39dda658a3a998bdfca6b8cfbdccac706b0cb2b23d06739f5a6b14ccfcee2cd1dd17fe2c75b8cab25745d5f93da332c3bd123a49c6e299816c52fc63a3d2931bf51a4abe5d08b691e4bbe49c19ce6fb7b0995a7ef1822f9349614cda426cd3b629cee2aaf251a5afbcf))
(br 176
(pk 5 14 0x1542e4d4c4af368bb5acd75d25d5442506ff)
(br 182
(pk 9 34 0x49e7974ff2de745bd1a6267bb98714eaaf3e995bf249bc7ccf2be5eea22458b9c2c77f94defbe95c89fcee29fce67edc62b789b5e530d1f99eee98a8cca7f8f95e7fefcfa6fadeab9f15f922323c9b49bde45629dccf5ac299e25aa2332b058f6195ec28042eea4532ba307de45792e68ad9d4bba934725e670343e4ed53c94c9d9255ea0ff5ccfa2976337f7e12d788e7f39bdc5456e2bebe3e9e99e9458ee99f8a47e2be0d2bea99ceadf56b0c3f44df4512b7f7556bc7e36fb9bd7941f6fd1f9fe6fee95e4a23ec4cfc5ed4339191487ec5658cf4a388bef9171caa73b1da675a499658ba99c2679307aeec76e119364c33962ebfe231cb04f584caf6dd2ee67fa5c595bb3d8c1fdd3fe067ac976f117a9fa57d4c0b4f58201c2dd84ecfc3ede22ff2bcfae2934b955fe57a4f7ee7d8533c6f1f76eaf7d984763bb3eb89fad3379cd45820fa2bb41f0146bde18f1f7e0d615b7f9)
(br 163
(br 177
(pk 7 23 0x765f046bedd97efebf54978b2af11dadd62122cd19c99c22dfff08efac39f92a99d4526e22c7fd2e73ea753b19331e26555d3d6e2677fb78f887ad737fde0fd9a7ac11da7277851cb61)
(br 95
(pk 9 36 0xc5bc4609b88bf466359f2bca217e2fcbf5b2d339995060d2c8d93e4b229fd4e7591ce5c7825e503735edaf28cfed275aebba80c9185796b5f8c8d04db9375177cf96f82f0309a1918b25c8c2f73c7d9f25dbe9a0afb4fc57ce4af7c99533514d04e69356afb73626012a92d26b717f193fa9d063f8db195a146b15b92657d69948cf1946ea4740c9b3bbb5259a7266cb8028645f726962dd07d716f8b28a291767c99567d2eea6dc9e32bcee1ab3817f64ceeb9fc45e4131106b4ceedf234fc39ea0e68d142facf80cdfe2073644dc42ed300cb2f32e8337e06ec216ed1f0cdd0bf02d86afbf19b72631ba5f97b4d03fecad57805f24996e725386ecfbb3f9171c32b63b2d3551cb769ae8182fed2dd1d6fadcdefa62b3e7711d5e7e718e5cce37d181c88ddac4cea322ba09b3a91233c67f762a3f764738cbac76f99cdfa24b399bc8bfef7845846a09bcc6ff7bc7293490827f5895e18f7c13c7b7edd04cb762932197fbde8320d7e45539ca79222bddcfecaf8c95594222f99aeb270c45018c6937bf1df3bf1c4ef64ab24af2dcedfe51e3a0785)
(pk 7 19 0x56bdebed855f22b143b56f7bf9b112f2280487a177bcd7df9874d47e55c11bd824d8dd6f2f30fbc46b3afe7927d89d56e33ece15fe10cafb55475d755ca4c23cfb311f9673d22bfd5f3b96eedf3cdb1bb469f2ba51f79e496eb9e34996249d1f9c4eebe3fb77d89c5465d17e49bf3b16f467321ea48498af1bb4775af7d99670ac2ffc7)))
(pk 7 24 0x2f9c4bb3d639eb55af9fe784d64ce6ef175dd84fb7f3dbc6f4d07271962b2cd6f6b8ed5e0e5df698cb29659035167a66d6849791d92597ebf78c77671b2d56b05d7035bd5f4f59aea38d537a3adba4b04faf7e78edce0c1177a6ff))))))
(br 112
(br 135
(pk 8 25 0x367f3988c359d17e4936a4c4cc6924ed3d54cc7c4b0ffbaaca30d1ee3e42e7629ff7c0dce910a9cee3a4119d10407d4d2df5849d3ff5c492bef03e553aeec105e7f9d2595c0fb995c5e7ad7eb30499c352fe8c1b5195c0b26a7e7ace759b892f9f37c8b0d918dd9d11b6946e223d20bc8dbac21ab493c9a57eb9beab3c6c22336e2947eeecf718eaac8e4573c589f65fbabb16fad1e9eb4691e2af70abc724ae172759c9609999efd20bb9cab0bb173c0196c364a4f8ae099e12934ccfaf784749cec5d18ae32ca9ef24c6c124a4c8982fe79c2e60e2a9d4c0cc2edd614ef508ddab4dd2aa73bf1d3)
(br 115
(br 159
(pk 9 29 0x2709d56c58e5866732ad9e73468695e138f86d05d24bf51d4de9c76a7c127927de66cfc76dffb827eb3a34b8e7ab99eb21bc2496155b49a7177ccf068aed24e7d7ba9d8b15e4984e45bfbc0760a29bf1399e725b87c5fea4f6d2589625eaacb0467dbd56a8fe495a55bb6fe4c37ea2c7f59947e7579d4ab2f1d035b572d551e8fb92e299bb151fb7a4780fc963972af049b24a5955b51d392484f47f8b2683be55f713a71bf581ce7e26d60a292e2747d8f248a6d4cdeeae19f56b358b1c9b4ae45c51d67e92ec4cb26c1ac769e788a5598d168d099c6c8ab3703a3a1b3185c358e1050505c6a711dcb9143687e04dde3f01d674c49270d7a5c0e3e13e6e57414fd8c9c5277e27fdc5715f8890c6ecfd4684c330d9ccbe1cf17bfa49f461b6ab492c76e69245ff12e9356d32535d1a5785dfac6522c0b35c2b7eb46b4c9c923e253ba77b9565e1affac5769aaff0fd90d784ba4aec7b9b5186c27052acef04c7a792095653b29545f2e4d92a0a32e086dfeedbf27bdd8c0fbbdf53)
(br 129
(pk 3 3 0x6fda63bdf69)
(br 114
(pk 7 20 0xe7572bd9aeaa339f5b9e3319ddeeab6fcfa36a8d7db354ee7cf7777569b7f9e7fe115e4857f3ccecd568496eae92a702cbd2e3bb0a35649c6fadfe37f3f23070dca7c45ab1b4bcab5336eee6f86caec2def463baaefb12a0b9e15d953f6fda6a7613bac9389f39cbbb)
(pk 9 30 0x31e328f84c2b18e5709a35efa702c779e31ddb692d3f298657621f909b467d4cd71fdbb5b88b058a7775a158f8ec48a32163a290f4a76bb3c246d78e7457c51b4e2175373ecf7bd9b562129db708e63bff35d84842b29fb85eff7b94e4efb15169fb015053d6ed46e8d75d466b92d3aab29f3c62d3d684a1f6dc72edef25979fef7920d138ca1b6ea0a45a62616af2e3fd2eed4c6df7f081aaf632488a38f88e5936920d13a5c4bebb7ecf7fbb2535d1a6fe12c919b7480b11e53d195e8dc727cf76baac1a2729a5dfa28cffdf67b9f76d20fcb95e8d2b9dae2b089ddc1161f765b91482d19bf777bf7c33bbff2bd1a53bfccb0f93ead2dcaf36b6bce6c56910aaa28492def3de4b09dc4eae970733c36c208291fbab58a0e7e94db763b0a501eac765361369ddb7270074d76a35686d248fc7fb0b149f6165376c72135c169d14e7bff9b89c7c298a0a6a8fd0517ddbfdba1b67908056d66a28f78fbdc534650551f9354678c84368a630578e22e962aac4e62e167d92be1c4dcca2fa4bb53964bc45dfa6202d2674fc66d038fcb9b71daba0a451da9946ca39db457772b5e3067563bf738e9611b4e2af9e31f0b08d2e28a6e7e4eff5))))
(br 159
(br 114
(pk 6 26 0x3699eed845523f93a317ca6cf6f4e679d1b560779676adf8bafcdad333d5644df80cd71ae7376a125336b7f3f1dd382b451dffef9d55e27)
(br 99
(br 197
(pk 9 32 0x3b2b4491dafcddcc9d5bbb1629bf49e22fc27d493cf8168bd2c2f067e4d573e0b5d7341eb3c2b1f66fc37928f0dce65b91f671b7a1b3294d9bee2595c88ec29ea8778e070fafc5fe1bf94ab5324f117e96c507a2253adc93d46783df70acde4c06b7e5fb370bb15fadce09048bba8e662f5e2570bf3d9a479ce231d3149d0d39dd4a622f767b68f38ca0fc9258b907a1894de5b7a654cd8aab96798ff8b0cdce276deb5cc741319319c7a093612f745c3782afc7e910acdabdf489d5738ca6229353bdc4e9cc5e05b8fe22f9b8cfba97ed1423aed7e3edbf6b26d53323dbd39dee22c53dc92e212c71f6bf1122e92ac2d0ee23a4a64d86a73b158cd239efc9b1f6f762d988ad20b52c925e6dc594e30b2f328667ebf587cb8ecd5f88c934b6a3a6fcda22d2d3cf17f330ad3a53adc8bef)
(pk 8 26 0x49cf5b992ab3187d7ede8ef347d9ce26f151923a5f0be440d171b526cee9c7625ee06eb138ddb98926d73fde0bdef6686866478ed5ce7def9fba85e45eeda034bd248f37f4ef755c70dfbb9c6f7612585caeed8f8b228156f3aa849cdd98d7ecf465dc5fe2a0a492f816f7638bf3992c5c8a15bdfa463aaac445f791e7717f9eebfe69042d14dcd25f38978e28aae22ecffdfa0a737ef539aef753))
(br 75
(pk 8 32 0x5f0b827e21218c9e4c65669324d7e232bf01a7e4d9b89d8b4cc2e7d5984a4c9b7965fefc275b89323c9db4a32bead0149d3f69d4fc6bb7bf596e6ddb872df978da8a37ec71a749d96bce73b84e8b22ab68cda974fda7e6f76464c63611ff6a13b6e1b1af1649c1611f97f8e69493b4ac362b3c591f63869b7638f2ddc9d564536a7e3969731c34a3bec459d62b081649e7a0ac7b0e3475b2f2d0563c266d67b0c0b46b1e9cfd112dafa7ede5afb22ca77707)
(pk 9 23 0x1dc9244ee765dc5dc251a4bc93ce019bbdcf2d7e459bc1b56468eeac6f223966173f27f6e49378ac0e038be0bbf185f9d76f77bc17493927c0be1719228066e17db437df8ca01edcd22b9c94c1af7a4dee4500c96178d2cbce617d49c760d03b35ee79d3a656dc161b8ab2674ecfe776a5b81c56bd31c701c36e394c45d915ef31f7e7746995ff4e1bdd89cf780fa4e3240dff298db89c35bc393fd95db69a4c327559a6abddbf75370e3a6a9b59ea7c23fddb3d6e05a1bbb30cde6303b151afd62f6dd47edfbf94f19399ab763b9fc2cff30b6f7b8ad28a749efda58e2f807a3298e7a4ee0b32f2fbdd4e3e93399cec64f414fd63d86ec9fac94c9615bfdef398fb180659f5fa0a7eb1e4ed38ee0ec761c9096c6a77bc9e9a0aadb703b1d8f61a0a1a0bf7d92e26f4eaadbf63d86c74149f1a7be11b))))
(br 175
(pk 7 27 0x2343e7646eb8e5cfadc93bf19f1b06bb46e3c692519bebdb8ede3df0ee8fb4dbefcaf71ad08cb956dfa49e35f633eed5db82c51bd5cd34f613b11f62bd0ffce81c1364692c13c755ee22e7cb76fd333e8e49aff753bcf14e9e27910e6223ffeed7113cbc1b8d36e4f19b7c706b147756573173caf6106e5c23f3d2987de49f56d146c19d76bdeff2bd4cc5d277)
(br 163
(br 99
(br 183
(pk 7 25 0x7f08f1ddaac6f4fd4646a3f282ecce51b99aecf7686abf09ba34b0465e65609ae6f55876b526d26aa8f4d767afc971d0bf3baa6725aac2b26c5cbb4e647f17bc9fa4b899db41f28f1ca3cf60bb51584c2926f51bb837ab531541f2f2f91e451db6bb4779ec13383f4e3b4b617bd1a6b911d9cdc48a33ec12998fd4ee65ff33dd585b888a9ca612ffc5)
(pk 9 28 0x942221788a176f019c625e2c7e329d38ab8dc13a9550f137e72dfe298e2ca1468acac323f11625a458dfb5331d586550556440d282f182e0306e9c7cfec727bb08fd5f7111947bf1dff8ee72c58e1632a135dcdaae4855a480cb78d51fa62e2c73b43d016cae2175340cee0fb1a0af2c456bb1cda228d8aff1ff31dfc57d8cd7c10b7035c1afa117b1c898e5331cdc1f6b8958bc7d96a46827fc750842a6db91bfa3f78c7afa1e885de9cad07dfe43d7622f58c90b14992d08bfa378c766536aae5ba7e74956816f2def0c6edfc342dddbdedd06d592453ab33e51926f788c537bceecd5ba128e48b736e4ceaf9df9f1094cc6736092d1d17f7d62178dd718b736b12aefdcf8a6db9713b9e36d1bdae0d14eae3435e9c8f4fdb8ec4febee6c2677113292cecafc9bae33e11533198ffe6d3fdaef7887041baabb7bc34d3ab27edc661b525c5cda118b4750d57506bfcef84770b536d58d19f3b6fceab7cf))
(pk 7 22 0x17e4799eca7e4517d4e22171794dda755b86ea70b8ca1b06c72d12dab635694c35e194beae0286a05a5d7da9d26c6728dc883623b712e4bc66cbf8cadd0d79f8c96eb914e6392c5b7ff0161bc7768d18c6fbf39f493a8d9ae15a34c751efc5bcc44eed3b857dba998e8446789b717673aa1f946f18a7563c617976f11955bb09368ca2e42dfb1dfe8dc3))
(pk 6 15 0x5c854e76478ed2c45e20729ea8ef3c4b71ea097175ff3de23dfedb8225c90cfffee29871e792dd8a6ce36d38458c7624aec7717bcab24df7d2f))))))
(br 177
(br 115
(pk 8 26 0x2a9642e3760a0dd97ce89ce639c922c13c9a203f36a8efcdffb9556748b12ea10c356744ea3d705c26c291c2b692ea0c8b13b09cd67144f3624273fbcf7362c551ff086cbfd9cb21a5d610d5b746abe5b87d8298a7e7d26d3aeb9b5bfaa92679706cf7474ea5d06c14fd8a4215c209dd8abfd8bd44f9319fde09efd274c3b3076bd264145660a0cbee2b3e237bd842b95e7591d3569769a8d2cc92707e5c36ba525352bd2e4d8cc1f3b370af2742590d4b04dc176dfb6e2be93ac6e42ad57d0575eff418ec4f76f563e9389bf78870897d79fdaacca9ebaf7bcabff7c7f395e759be57431a6c4b21a698b26e6b935fe4ffdef2f7cf7c69b5e37758347c7647538993d7ec645)
(br 135
(pk 5 21 0x3ee9efbb3b5fd463957d5ac292ea7d37ca8df043e4f2cd58fe263b15b889f0325)
(br 105
(pk 6 23 0x13d42a711616c17bce6396818de961034f50b8edd15a65f916570c7d1bf97e8d1fd0b7c7c1f98ba8941a6f4697f842b0967a54710f8e5a9c2b2adf3f5a75615b3)
(br 131
(pk 7 27 0x1a52bb42baa572ad564741a291499354e731b757c11144c731763cc6ec4f5ff5457769295f05aadd8498f7c4f5db070965c4e77f304afefafc51ab1a554f4eb3fb488c258ac797eab31a4f7e6fd8284c1579fe818f9836621f78baf7c917e21c1ad)
(br 175
(pk 5 16 0x18c7f7e7288d857ec2a7a579293dfe4d0ad0303fbf6f)
(br 110
(pk 6 13 0xc2e613dba7b3a73451cb28d5c9d1dabaebdf7d560871e263e3b2509a4aac3e2b0e5a7a2356a66a2130ac3edf8e7e4af)
(pk 9 35 0x12c0ba7a7d6299def75caef7632688b3f9afa5fd2ce64d1596e3b93118ffd70aae9f5d5efdf614df61921d6543544a2da69db93906dba8b09aede55df95f610add77bc4f52a59b7776195f655395d081595614b2df1a3b1667a554485857fb7eaf01ac257df5391cd7451dafc4f5c4f786b0b85bf2bede777f6572bcbfed0aaa2deed17d4e2a572fe74944c3b6fda4845f49589fe5fedc87efed4e7590f5ee4d3291caf4c4eedf0ac348adbe8d5391cda4322317c2e6fb24e3e0764f3af7695f8bf927d2bce536bb5277088bb26dcdf27768e5fec29b585fc4b4a13e3f0a868be0bdd895084f067f61cf492a29a4736edea7221d85d57398be4b3780f7deff09358edcba8674638d18f0a6170929a65f90c91ffb5efbe4d3d7824f06ffdeabbe39735eb3e7e35f90c8be3712c561be1628d24fee6fd388f3d099145fcb82fda69e8be54fe9a84d8d64fc6a72259f7bdbcaf0aa62573b32a5274349e4dab01b5eef05fd655aea98ceb6e4eadcc14f5d76fc8ac353b14d73b2b89d084d57bed2920d2bc5925a0ccaeca87c92422bf9)))))))
(br 166
(pk 0 0 0x0)
(br 187
(pk 7 37 0xd7a213b3df49a8c2ecd418ddf2070ad24af46abe5769597bcce1b1dfbfb0a3fd9abf4d42e2f3399b45658a937bd5a59bfd5a0199c72f735caf46b0a9a362ae6502ed8838d8fcb77047f88b62dd06935030ada4af76b8b0af9c2eaebb3d2e4f1386cde3dec173622d3339ccae6e95c9c57cf0fb89daad2e7bd82571b40dfe4f33def39aab4e7a579b16d6190acbf9d75e2a5b)
(br 82
(pk 9 40 0x6d33d9909d6ed57cfa2f669beffc2105648b76651177ef9116acdfacf49034705776ffdf568490acc5627e8afe6ffded886c6063ecf1b45d27c8e9e98c9e8ad063703ff95db116b9a33e787cfe728a6c832f165b6cc6c77e58bb0ba42c3fe2481a7ba58549bde9451b3692ea4c6df7b0a4f6785746eaeb9bc27ecd599cdb49fe087cc1f78480506c2a4c6efe4587f0687dd4a0be4cb6db236a386084b35b4df39cfcdf9307fdedfa0d851bbf9798c2b5bc350decf362da0111705741326f90f98d86fe3775c75593c2b2fe74b667f5e2a971b4c58de930d7053f6505a5d46c514fa65bde60982d8b1a5dc59d563630323894d8a7ec6e8191ccb518ab89f67a55cccb66f84afc8bd31b4844eab179952e9376baecf6149eea6f6298267b7bb546ab23a0643d736572fe74af0fbaf152d856d7037b0b16759effc7e028edcc95a556da1593ca08dd3359615d45434b62a32bc3e7d614d59e588353aab764f152826f594553a5cc65b1307d82736fcd8bae4f75e97151bcfb84b615c687fef85fb3e3a7e7f57cb16c59a371b19ea35a58527aacae2f7bd266f4bb3dd70ec31bb714f59c57cf1defc39b689bf8dc9e998bcbf9d75e5b7523)
(br 97
(br 153
(pk 1 0 0x67)
(br 135
(pk 1 0 0x9d)
(br 108
(pk 3 4 0x8f85032149)
(pk 9 37 0x164bf095386c5167a9f8bc0b97babec5df279177e8446632384cb392275584511bb4ae4597485b141b4c0ec293d56061f34fde1b60baecf7f81d910bf1c76ba396074519f7b8efb4dad890acd1aad0d84a4baecf7fb049e8ffcf4fd7da7a679a647c14f5b59dd93fcd27ec659a723ddad2e2ba33dd86bd88bbee7fc91ba4c76e61dcf5145e33fbcd339bde2476aacd6976acdc4e62f33916b4aa764e9a8846dd7073a2c726d25d8bdc5a5d722c0c81c1a57ce137a8c289967ec201b4c10bdf6fb2c79458c82b0d50f3b1ea70d5bf22b8b4f7f74df9d994af71590108707fc233d239644657714f5266ffbcc17311489659ec657e3821df494f5bd9e476160131b0d4e2622aa849fa13b1c3556d12bcdf221dcff0413c2d3819fec72ae162b3cca5791c355637c8adec151612bda6c33184d3d24868d8c2c153a4c46848e0d62905925793dcf716eaacaf1a4f362da1646f13eb7d316ee66b887ff04b319df197de3deb2c332b7eddb82f38c6026fc6834d88de5e7fa3a0dc410b5d3188a4d83668a7a37670c140f7cce22b711a7a56b0b1d8b4477d895e31dd8b14555a3a33e57bb5c55cdf13279b1f94d4bf9d))))
(pk 9 45 0x3b63a3f4c5ae596d1069ef5a6b99665a46e7ce7698c6958dcaa7624f3a0dc7fcdfd25122b8c22fd34f69d07345e951a17d5b7e13fa2e7dbf4a8362dc48ec237668becc1575c9fa97fc8e8362dc51acd7b8bcce84ff730ab4576dfa355a0d57d7e033dfff4d59ac51789f5945395868d039a5a653ff9097ec59106e4448d319b0a6ac3628bc7291ad0aa47fcdfafd4ec622d5e38220cd2cf48e8d69b7e6fcbd4e2637e2f4fc2677bf24256fd94691d56b309909ce922b37e02b228a396c99c029fbb39a9c5e137684ab527e4ff6fd343687ed1134fddb1c6e479cc5ef955b4c25bf818caa3ef37c117fd671cfd0cffe6e15a7ef72cefa5768d722c4484fd568663ea2e108b45cd31fb101d5e8d57d461cf1ccf6622d341b77dbf62ff866a76305724d5704547fe488bef06f5425761591deedf3951aafa8caf768668b067bfc96676c700c6ecd3390a34af1bfc735d1aaf99cbaa21050612fec459a4dc36137e4acbb4ae28a14935cceb3ef3fd1c8abf072de88dee1366729cd25f24a2f769b4ce572e88a6ac245abc11ef5522451f)))))))))))
(br 157
(br 166
(br 129
(pk 0 0 0x0)
(br 115
(pk 0 0 0x0)
(br 119
(pk 0 0 0x0)
(br 159
(pk 0 0 0x0)
(br 111
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 125
(pk 0 0 0x0)
(br 117
(pk 0 0 0x0)
(br 191
(pk 0 0 0x0)
(br 153
(pk 2 1 0x43f3)
(br 195
(pk 0 0 0x0)
(br 184
(pk 7 32 0x3585766c8849e7da98bb57b9e6d72dd8e8d37bcaadb723816c2860d73e5f824dfd03f3013d8a8be536442b0d9bde51a8323aacf31e6244c9b04e5679d14985673468b93cd4677172eaed37935e4f3130dbf5a62cace61589512ba0d0cf78191ccdb5833fe6437f94c36e7df25babe1a1ffcf6e4aecf392612b9cc2b55a340ee7cbf679bffa4521)
(pk 9 30 0x79d2cf4fce7474779326c7f2bb3cd7c16dce64508978ed21be4f3d58e1b3b5658584d5f39d9e5f586c9ade6780893ea3ab9ab9264637809b5336c5927efcd82294349b097a893aabbb51cee9167e71724369514f4fe7ac1a7c8db1ca3fd00edcad10d035f6958e458041a127306ce6df8201a924d8212736edebcf837bb8efbd7b90cb75f6e7c1a19f1275a2633e91e946f012c4d724305fc3ec8a8a7e177ba1bb2fb21c681c225fa627d513bbfaad137cfa3d2ddd8bdc8f3054915d7c2129ae4d1d38d8b0ba884d64244a0923e095f6098326ad23dacb345a67396ebf02d3f34a4d3563c0369a8a7e8ea06c584d648c1bdb89548ee341106ef5972e7c953d39d7e2f294900c478e49f5ce608c1bee04a499b737ee267bc9bae00a6cf73ec6b7656c7a7311a1a35afb76a94569151838ae33614973624f9b76499dd0f40b24ebe49fb978d32f0b9d69aadc4bb72bead49afc3b9ba664691d25865cc47afa915a47cacafc99d96e5205e08ec22ad29934fd8413d706ea5cc0937f7f96f08ce63589baffd19b4983d06cad648ef775d1a7302c1a2f2943dbf3)))))))))))))
(br 137
(br 123
(pk 9 33 0x12aa936377f99cdaa7b2ff62bdd55fd9946e05b7ed61ce9f48464d8b37f034183d84dd09bfc02c205a060f498b8b2d61a1117e9985006cb4d26b3a209985ead30cc036dc2e73514d08b4bf9278e178667f6fcd706b1d8a93369ac16b9b6100d8b516dd14221347129fc1a05b6eb275b3158cea3b600c92898b253357d645efd68308b384515cd8358ea461156066315d5b2673b36122971b7e136a98cfffe037d39e49a96f4e73384b36c735bfcd25f24d8e667f919119d9679c5344aa2e38dcca74a12876c326274e9f88dbf08d536a09d10a52bce2553abefe73ecd86722cb14928eca59e23226d6185f429ac26a279e065135d91acb52b99b62aa8045fa817138b042e4cee6522d273358dc22c62ba3dee172dcfeebe3748bfdee97010466a63658ff642b1acc5cf375484a500cc5599fe95cfa5d278615dad9e766585d8a526312d5c89acd807d70405faa2604e9e4cc644f74a52cb5b6659ccf3a885fae253b9b303d40ca4dab9b7f8e55ac5a8a2bc9038d)
(br 184
(pk 7 26 0x3fcec55f131762f26d7e7312cf00fa5dc173b123cd88ff908b05b4b22b15e47c99642fb725c24458b0117e93c728cf4eb3145c5e4d8923dcfb34579300c054f4ee396738277444220f07098af9e3d7a5bc57b4c91bade37f367ac3622458d0412bc0c57cdcfe22c77621a84c45d2570ad27fd6b)
(br 155
(br 134
(pk 4 7 0x3aea5af14e62f3191f4503)
(br 114
(pk 8 23 0x5398ffddab0b62b7584926b0dffc8591d857e2f17f4417e47a5d25761ad1a64d8a2f7b83d25d86bff2300e1f66697bb0acc0432dad666eb0c0335d7e1598c6cfec177f916afa51724dc72891c46a44789749d64d6d05fd934c6761a29d864d02d66c71ca36017b9d61599c8529d20db235cfcff29d317e4d40213261b0d4031189aa4eb23b4c850ac0b4fd64b32b55dee525bd128bb6f)
(pk 9 23 0xeeff07624969c930bddc5cb4afc9fa8cee0c9347336250dbcb098e5b1d969d87893ad0e43ccde98ebafceb4f58e630ac8e83b224c5ebf694f546770094b2ddf82e4e4027736a8192b6f42b33612c72bb08bd3d47910891825cdfd288bcce0f4911e46c52939c92b3e6dd70bcd6c52fc7929f9932ccb716efaafa62f2ce6d5ddc2ffaede8037db9f41a84b407e46f70bf7e0f696284724f22bd106ebf4940c17c9736fce7629e716940dd1a67d395b353f26c0d14a4cddcc46490deca0639d1c3749b586b4437038ac1711011add724e93aeed336d2e657ddca44c0d0bf15de48a5cd5f0bcf195d5fb304fb493ee729645617936afb39d7419128c989b49afc72e937e73647522e75ca5e42f2fdee06c9ad4010f4a244cf487dd367b7a579334b99a5ef449366497bbbbb6f)))
(br 171
(pk 8 21 0x7357db4eb33b3d03614260f7b9bf574992697762ad75c11d8bc99dfe452be94924dd964ffb7093c2c5c8a22d236bac373963c97c758095d3d349a44eea0639beb9da483da58a26de3faaf0dbdc1a457c935fe6fa27621bf1373e6c6fa2227ac8a1b8d24cecb137bdc5ee7d969cedf83c62f0b2b8498236ff65b5f56b6ee6c67ea37b9b491cb3f3b2beb8ed27446f8d2b5a59e8abf)
(pk 9 35 0x4d1a8586efb2bca9888b06d32b5b5443435e3ae0ac16164d026859d6989e5448a9331785a0f75bcc2c83616eebed4efd79a249b6b49adf9244caea20993c50deeb90a63cb4e71bf348a6d50693049154423c1c5afcc560d7c2299c5cb3caf7ba66a760a3abe4492935139bf19dabc6164bf13689b512d1cf74818d7b781a082b9225a64567a2c6f1dd1619ff40b9da12d23cb9a8e2c5f7bb84b42b0d93526af88b819e36ff917e6791c8ce6d22fc4c5fa293447af935158f3f25169b267f6a26c913e37fe8bf60b760c515fa14137ca4c0cf91ba4655cb686bda6fb2dcbed5c8fd89fed506429faddac0d85934ed6bede608959e3930bfb5692213f2beeb788a115bf6e49cf2bf1417c13150a8bea1b6c9bac2dfae8e141b0261b1bb7ab525dd851cc79ddc15906edf458efebf5845d68d5380a903a53b)))))
(br 112
(br 107
(pk 0 0 0x0)
(br 92
(pk 0 0 0x0)
(br 114
(pk 0 0 0x0)
(br 132
(br 125
(pk 9 38 0xd26b8756f6dd4e4f83cea378d8387eb7a9a51bc867f46b77e7082e0f690d48cb09b8e59b7af9dcdbcd4cb1bfcb1bc6bc67dd01dae25158de033287307698680e07bb39c6882a50134d3e37fc90c30b7bcbea36f605c854a15abc21d36434d2826345f1bd1e57bdca2f7abef75532c9ff93942b215394f086f1c6dc174ac2d2fd56d863096d8e4320d3954e8d073f90c2b679dc95bf0794c4a53377b88d5f69571db1e74d33aa5233b71edce9751bdeaced3a6eed4cb12ff9446a03ab86e029a80ed700e9434739bf1cef0d731c352962a332db72bb4e34d39f8753dd5a96b781d3f2bcae537b90bb54ee19ca2aa52563da3c35e42dfd8b910cd4cb2367e72878ed3e06b280e7ebfd86c746ad80600b46d582e1adeff328067296c9f159447303a6a064da82d6690a669d57ce523d2a1421ab55b276bb50cd841a650acec85ef32c0327cb6a5a77b1c1e7b430dc841de6b0a7e0f39c0cb2b757eb3b9fadeff36a0b4af57c37aa943772a74b6430ae493f29a340f4e54d2d31defcca8ddb)
(pk 8 31 0x19f6d54aa0286642806ae76c277329ce737bdbf109df4805fef2d25f3b70ecb3a4876e57525539df2478040d77878dbbb35dbf7f9fa920f00ace0a2a8794a0a57ed36e67658ce293b119159ad01f5446391b88f426f56e78ee43863742e423a63727ccac342028ef7f34c033ac5d532d5a15e393552d6790b4c036dcf1996372cb5c9f538b8d734b783d861990a014a36ed32ac97bf1cf9ed593d94eb28401158664280663e19d94b5de4a543bc8d0f6fddbb1698e46e4ad9690b2b493991e17db431ec1c1b553f9ec955613755b))
(pk 0 0 0x0)))))
(br 168
(pk 8 44 0x156c9b41fb7726d424e31481cab93aad8ee7c7dbdc6d015bdfda74030dbcb65672f75231bcb3e86cfecad87efeaad8e94570727cc30e1131c5a23bce2bac53518f6c7f48a1cc6330e5fd7b86aabdad39a13b2cfd3ac37bdca5dcb0fd95aada734b6db3ac5e8809608bbfa22cb5dc9b543239c619a1db71d1be5cb22cbde7e312828738d452099c4ecb5cc1fd126d53e30c5eeff37c60b5a4dcbb9368ba8a1633eaa5ddc9b538cde9b28a170a05c19b857bb1cfd54353e9fa9aac93744cb3983c9f5b3ac8b4190b058e819ce67116fcae65439ed3def0ad262f2284cbf)
(br 108
(pk 9 40 0x1cf5873acbbfd66ad7c8fe8623a7381f084eff7326b1487b31d78b2bd6cae6942cf10543bb5e5b3c364286a53a3ddf277a410d8f2743a4c974b6e69eade7d3fd5d3a54674ac8721ed87213b9bb4cbc3f14908b62776cf29ab454193f5b142a1cffa0deeed29acd8a15571beb5cd9e9d2121ff53f0860dcab8abb9ff1332ade1515ffd859ceee5c676d98df842747d256e2d3a42cf4781384865e7f42cff9fcc6073082d86b68d679094c362144ac2ffde5aaca86a15654e8c6f6154310e8532c991c9c0385c396546a0a69c22553b2466acdfb7b52d0cc367f3351c998a94c6a7501a74171ee33a53a4e42d3eb61ea4b4a09e71cd25ad71ef6e3fff99a8e0bd5cb3cab76199860352d43375d63a8e712433b27299f8244eea7581d0f8ede4d56d109c6f13a740ec276ff29987a95cb62e7f269ca7598d5bbf0799b24df81dada8fc43f732bbb725797d7a5fd166dec5bfbfac0cb0c9a72d256cac6f478ac3be4fd6290a75862f4907cba4d444c37b1e86073d6c33aed91362f9c8ac14d5ef55)
(br 134
(br 129
(pk 7 37 0x19a2e24312d419b8d8b7b89ac9fd196dc5f41a9c09dd3b9368e51778a23965ad277e6a3a4da9db5b639b4a9def6606e88fb26d864d05ec9fce76f446db28d9a9db7419de5e099981c7359c0d6df27bd523caaa6571444c5b733b4749b2dd9a39294f4af3a4e85cfe274f4e6d277b38a54e673fa068506f1dbf3ac729121)
(br 121
(br 110
(pk 5 26 0x2f6ebbcb80455ef844647bfc95d59e9d2103bb5f2db1717cfe222746506a7)
(br 178
(pk 8 30 0x35a3c84252088f6cef4695e5b1093fdb6fda44679d352bd28df1a8211d3046459601b1d561b1adfcdb42cb2ff253f86d56c7556136868e625073316fc867e12c2ccb0d95f84caff2732dcac2f8d4df8ae175f64d377a0bff6cdfd50348c6b1b76a34ed41adad23691234dfbb576835adfc4c36d8a6d4b844a84ef08b5966ccb67f9e82fb222434699607e199cacac3630bfc9da485aac3503f0cce53286d3d656076b7c84ca89409f72cb76d564fe34fe1b63a7a65844868d231b99a4e2a9f05c6d1536cdb30b6ddb3f7332bfc853a2ed6c75986cef05e3444fe72bac67156388cee5700cef29acdd40e5b2686c1aff2bdf38dd1b99657835bd1556b986c9aed7629d1f6ff23c8555a4467cecd87)
(br 155
(pk 1 0 0x2f)
(br 104
(pk 5 17 0x43136125150d7b0fe9c6ed3009fc4e42d194fdb472e9)
(br 120
(pk 5 18 0x10b135590cb99cfe8c9e738c9f46b4dbf554e96c2f4a83)
(pk 9 40 0x1f39fdd6cc9a2f31785fd9951a2ce5c859eed26bbba092f3a6b8e70ef933d6c6b2a4a07130b66bbe709bf54b40be9659ca0d6268765ac765699e2cdc37e2f771ba75b7328aaae5cb6eaf9038d410ce5f28d1513038dd8e5b257ac21134380cd2f3892d7ce5f12e5b3d6178ee15753b994033ab5cbc9aab7f67f1dffc65a1971ffb5ee55ad92898ba32da1b1963a8410abc6f93954b59a42da7f298b36d3a9526384a63b88d5ecac8f2cfb3854dcb3aa4226ff6b1afb4139d67956b615c743b481e9c0696d849519aa21b5d8ed27782f0e07151b8bf35042ab2e269f0a309b9b3fbb543638aaadb5da8767bfd3a533bc0ec593ee31f39ae0c6585532db5e397373e47a8cceedc94dae4fed65e8d3bcde0d185b61dfe429d63b4bac1a41a672990c90c463f9dd09aed659edcb3ff03596219d1dc5c951ffb45c0327c9a15446ff693fb5916af91e2e0193e0299c9a9d8703887563fff621cd5f2695b250850dbf2bc46c7816ed27d5607254d4fd43d390e6b1b134645f12049093eed394fefec94cb35c5f41a1a9ccf1b152bcef03b1df2df9d7a605e546b17e148242d8b09282837311bfc75d503f679085f9acac577ce1b4386a33b2dbf27))))))
(br 113
(pk 4 8 0xf9d0d4e7590a0cef4baad9)
(br 155
(pk 7 20 0x4798dfe4e61f70cdba6683a1cee13a92164275b144417b9b8ddab3796736110bee6bfd3d27b0e250739b3714dd6773b49a077539a7a532ba1dfe57a3e7e21235949a221b617ba1c33318990b449b)
(br 115
(br 158
(pk 6 25 0xb343756089aa89d9e578ba0d4b455637e826858263114bbc5584ca58d824d04c8d28263532c6e28ba89d0d1e511289b986cd609e90dd0a518703a7ad3)
(pk 9 31 0x11c393690a637f28bbc9bc51da686c4762c7443f40f0967dca3b71fcde1b3bd1d26d03daf1fada687e8185f4877994ae7740c5e5f5945bf15a48c0689a1662e0d48a46d132a25155985eac7ce3726bc7eb37a9d25a848ef3f314bce7999446fc5179474f51844cfe634fea819714ef393f38dd85b0d568855dce8da8f186acd3d59c1f3d9b0d5694fc8e319f3b5ca48501752989e73f7b57b9db0b5c8ffa48514bb91c4c4ab7266b8c2689b2c7ce76779d40f3c78d47e2373e76f58ecab6d11f541d947a510d0961a344ba67c8a5f423eac636838c6ca0c7454bf9854c2f4d8da8f0e7a3fe1cdac8f66d38b3858f3bd86656560769be5feab3e766984edd58cff5451375f3a9690b3ab394ccb6596b4df27f63ca26ecad542435d21b955318989f2a58b62895e11bbdca73f07ed8fdfea76d1d5cc1f86eb0d859dcfcff44af55cd3941217232aa6c296d298d5333aa3cc5a8aae947052294339656773e7756991e537fcfda5bc633e729964dccb29cf40c9c039bb822e3b37539fd1acf6987))
(br 116
(pk 0 0 0x0)
(br 117
(pk 6 26 0x5e75b7a33f1126b7a8e8bcce5a9b50339d95ac9dae6414f9c3651ed27f664fcbc9aa3f27e99a1474dba16ad52f7149f3e78a7aa1bfc464d887a5bf)
(br 163
(pk 7 21 0x5c4284e536df9f52ead7b8b964be77612b985bf127282f822252304572dba1dda0bb744dfc66b8be9043904b089aaa82656858e535d958d7171a872ee374e5f39b71bb6594fce8d62d5a5755a1d2d140d0ca6ff)
(br 123
(pk 9 30 0x2108e8494522f4447ee4050c5d51d3387f04df65895ceed36f68b0fc525ecb4b50c4022559125b65849a67598662f00cf59ae12c11761b999a0504acd1e0bcd6a5a8c91e4364263a7b8e786ab689f17e7800adaa520d161179104e573f094e7a67f4fdcf9cb0804ee9f584ae7d55525a43f116d51b2b23deeab0fedd6d8718412a4ca4d252bbdddcbb45cf388f48259c61aa6525752bbdc458a5279d080e66822ea48ddb88ba9f8cb17b826ad0ec20e473124592a7e2e776dc02223286b0d640b46b0b58e6773f1aaaada5eeebda3754994fa372cb4364d17866ab755523f2ba23693587e4780acd7775282396e7c8b1127f75eec26d40fda6ee4334690b2b2d4ced21b45c7f774d433611794e2c76a5ed37bb096a424fb4bcedaf38f3c4cde8ee849acd569ce5babe5a84b1442c57b9aeed3b889da8f56aa9ce1344ce29d22f617ce0c4333742f37689dc9a11aaa1328b9e5a50ee2fd4eb9e1b136152d3f4e50be4418e9df86ddd56643f3f1aac45ee4daab6b0b3c5247d27185e24848f13042c85a45c4de7464fd35ce5608bf03)
(pk 8 29 0x8e51dd759dc5f0be70c4e5119b4d6ed2b9fc027e9364e34808d6fe2613945350099c5cbcabd59e2ccbc4fbf1f3e282727e9734fd26d0375f91b436e6a8fc365751d1b22166e981ce127f0ecadbf39431119f3b0fd968728533cd3ac9b40da6d2a4b23680b5521e8620d33a349f274f45f28e08ef8dcfa6b67090fda73679f491e0bc4da4468c9e70da7ae6cce2f91f6646e99f3984a5bf59b484ddd0373))))))))))
(br 182
(pk 0 0 0x0)
(br 131
(br 160
(pk 6 27 0xb9868a9d82b2738067bcdc4d134d8a62ec596a611989b0c6abb34f0c28a9c6e5a9169b776626c8ee50df7ec79bf9337ec396865e6aa91c37578e5da42c8f4987827fe53a14abbd3e7)
(br 132
(pk 0 0 0x0)
(br 156
(pk 7 20 0x2a44c767be8161131a3d4cd267b3fd9916e7ca6c219aa35be9d7c9e87335dce3a7a1f50a6cc7c238f14237ca63a4b29868cc17b085fa719416562a1693dcfa27e773e5a995c9bb1da4ceeafb9f7691e424f0b98cfa99b35ce1531a143fe793c4b829e9eb73e6b5917b0dbac5518fbdaab4995eb367)
(br 184
(pk 9 24 0xd46be5464a831de0ac9261dbf2789b091557d8adf8e5ee5339d1d27b958afe6dd9bfcd21952d65a7b06bfb35c8f1c878cadfc919a95be844459adff089aa691cee0cdfd3d833702a6e4753bb35d649e77a8aad968bdbf50407916085cd746be439c8bf9faa33371cc175825f5bf4f557a61783c76c35f0df7e7d5100c4b4e3fabe8e531f59cc37798e37b23b5db58a89b2988c5e0fab08c8e67079fa77a8995a64aab0d5ee4c5199a9e8cc774f64bb135564fd347adf8998e0f4f4ab8759ff1ff8eed26cfa09c2763313388cdeb2b2d29844ca43accb74f58e19aadfca6b7f0251dd8474d193162e3bc108b47a2257ee84c2ab5981fb35264d9eccaa2ed239f2879823fbb39f671f29950545aa356a4c9b0f1ef4ddaf76294f3c6d5821293298aa3ab37f83e3d1a756bd5645a0ca628c3b3d5f762b37cb14b73f5062e5fdb4f1d463709a7a653bc9fbf63)
(pk 8 22 0x182379260b34657443cb576670ee4d9088cb9e9b1db9ca604d9af729a66ec4db9dcfb2d23ccd674226c85f457a4ff99583c6e921366ab5da4d8734d0e853050f0611517b94d669e85d16b66a494e7adfc99bac845ef71dd1e43d68eba30abc1cd6588f018872d3767e4284d3d6993f7e63a9bb22fec133bb23b0f3f8ecdd0b2b23c0f37aee485ece37aeebe1799f0ab438cb25eecef519ef3c5bed8cf760f738c62a0f239ec26774d50adf84776256ce8e9c6ad57cab1330e562a6384efc2fec42f33879d8bb8ee49b60cc5cc94785c89a7f172762f10f7b1422a7767be8eb56d18793)))))
(br 107
(pk 0 0 0x0)
(br 118
(pk 0 0 0x0)
(br 160
(pk 0 0 0x0)
(br 132
(br 121
(pk 8 35 0x105aa9d3db1e570af9e73f460115490923bdd0df2a2999ce6f7695f5443af9fdd695a30fe4a8d8af73c69d679b749931b72ade67814af0ab9d33aa511265841c73fb4a1552498d8dbd556bde1059c8ba945a637270383d7545e1cb6151b751804ed6ac5545333c653220daa7ac8e019546d1a731cda1a74a40351679eb6f750381dca9ba7e3969a0c0303bdc5f49b14b1119952e1b06b1ea333b79382a4eb60ea4e58accaee94a4c4c7a8bebed2633e01b3c46a35133bbc3854275b1188b153a154356ff9ba9a95cb6ee4460b59e47f7d9048ff4992b19526b347d921ea1a91683118bd8e7b66a7e4307a4ed99b1d51caee7df27b5996d46527721151b66f255a15aa55cd179543d45262624c4c5fbf)
(br 123
(br 92
(pk 6 24 0xab5756972fad3af9069531ece55e9a7ed455729a9eb67934fe251b06e7e55d699b6da0cf6c7)
(br 116
(pk 2 1 0x7be895)
(br 86
(pk 5 18 0x55d5274fd1a570cd4e011da56ddef3d6cf3fb1edf83d8e7b)
(pk 9 32 0xcfb755b3c1e79d06c217014c72a49931cbdd848424c78b44da2440886b16f926b087bb36ece638b8cdd5d50cc4fa61b4fce6cd69619de399dab525260b506c7abe0f296b1e7755c9bba690495835b734f0c179f9867da3544236288041e6b8be68cea467228ede0ec88a8b34e90b09da1e08e3fc8442f9e27d308a69bace4aeabde679186d9a77b7b6caec339a1cbca2031b73b36e84a47395109ae2a15b306b08effca71ede19d4bb585e5c99da874d09cb72e21cf1162114adbde870b9c78f2698f370e6cf8b19dca63c8d595f7f63969aaa0c45ee2755bb59ec20159a1d5a36659865242cf13bbc2d833e5b25d06859519d4acdcc1c88b65569529a2c29316dde23d088b78720e445869aecd39bf545e585f5951af1156b799d849b54a2e50d997a42beedda1a76b566ba1c279d09d1c030db0d9e017f2ad8f576dd90ed71ecf4658665a8996ad8e01a7042c7f6445a6db90fc8b6f36f5f1bdeb7967f0d9ca6583bdb9489d9e6a43cfc439094d905a0f2cbb69804b6659eb2d44955ecab9c301aedbeed9d2de222f73e9a9f417c33d957a6f2ca9559b36eaea76da5))))
(br 155
(pk 2 2 0x593bceb)
(br 113
(pk 6 34 0xd30a6abbae757d24fe2de97f9dbd26df9a7ff841a37ceb16232bc72be41a0e03ab996154babe5711a0d0a257e895cc024fa9c364e156359949ec44ef)
(br 103
(pk 8 36 0x3afa882aae4dc85fed2f73ebb5f2ff3ba2eb6f62d4e0757cb28ca2c0648def2cc98076eb16afb7d50ce077675b188b8d1d6153742803b7b755f2bccb4999c8445b1d9394ffa727cff42bf48d37b0b76e282a45d92127c2e6362d5f0395ea7db8610599cddda9ae415160757df2ff6160d62a981b8601ceb2396ac53388e616dfaeeb78df8b61a9cc649a144642ff771b7417090a360dbee9093f67a85deec586712de3703b0c676329a3436edd337400f53b2103d5cb1651d2c2c75c3ab9fe7f77869f53b61696f3f648ea6f0da4bb42aef4dec33b7ce8c285df87b530f)
(br 163
(pk 5 20 0x5b3b6f0f5195c367761d5495132dbf8721485ef3199b1bdde227b)
(br 87
(pk 7 34 0xed65550642c3cb88797f2c0e43c150642805efc2ed6fcb2859e92b3629a6b4364d3bd5601924b367130aaeda4e74cc8f00d84ef0e670f30fc8b24e0e5d8962c2d262356a8c9a930fb72a879deeb09f0c6752de2de9813aaae09d39ec8e2263)
(br 117
(pk 6 23 0x2c8de009cc4dee2f1861c1f54856fd5f492ad5b14865d4439ada8bdef904e6a54879f885ed2e632af90d5ba9ab0c1e6700c9f269fd4eaf99b2148e13772bca47591)
(br 97
(pk 6 27 0x1ffc071aeeb6f07cbbe74abe2f3ac0e5aa8d4e1b9726b9b11d57bd2473dfa88728f0e773290a936e9092eaadd572bcf6d311)
(br 104
(pk 2 2 0x1d60167)
(br 178
(pk 7 29 0xb601ea653f4f6438a85c1c42ecabd2cd0212adfa5d59e7d4c4ec46096f39038cf834b15f6a310b55c2931d6cefd63d78615ed30beb3c85118deee1c775300d9aa77215259ef751805dab0b2c484fa650d94ccec261765bb15a60d35d1c2a87a71ecab2a9fb195e591d6553f571bdb7f9)
(br 125
(pk 9 44 0x141c7baf761de581c6ee90b81e1d9a245f62cdb9b85bc2d71f8c317d3ab74bcb12a8ac9bddda1f8c1dd957159e42231aea643ff817647fd9af8061561d2ecfb21a2de16011d7a6556520ad37b6f27d4e25cff5b1b916c588d9a65b28e96ac2c858af7984262de42fedfa8b4a88d1d39c027561539f4840b7f6f77963964f8046f756127c3e3679088d33177586ad3aa5553349d6dfb0b3ea4b3c34f634bd8060106aca3d58477b42878d6d3f52d45a8e916533d86a650681c9f0f0eab64298b3c1e0d492394d2ea732abec5ab860b634bf5dc98f68de1a06a9bdd069300ce553b4c0bb254ca23338ff2a956f32a4c464fa9dee6776c2c02afb14f642bdedfa4b995e555721c372dd917d8a555349b16c2c46f7b7ec30795e57214f66549f92c9ecab2a650afb8ce854d53f41b1869b384856166522c841e0106be53f1b)
(pk 7 28 0x2b8138ebb39b6f4a7d57da66e7d5ade097be30499f29b7aecbeb041a3296716fb504dfac76cf351cd1c532c898d86e351be0cafd2234fc5e691d6e7118dcae8347a4db9f7f29343603985d47e71badedb9ebea2e2f766b8de9a378d8926bda05a7209a7cab27e9cb52bd46691547aa0e6edda579f54601be54e54aaeb9239efc85)))))))))))))
(pk 0 0 0x0)))))))))))))
(br 160
(br 132
(pk 0 0 0x0)
(br 115
(pk 0 0 0x0)
(br 131
(br 162
(pk 6 15 0xed63ae99673936428dccaa33b6cdd967e6145755ff74f01f4f7677b04b121494aec2b32bddc55885bd6c100dba4d63bb4390a2937ff)
(br 180
(pk 5 12 0x38e8bbc6e5064714ea29bcf28a16c359aadeef371)
(br 212
(pk 7 25 0x13d534f6792b1de617ec82755865ab7e73b7a6700ce60e90ac78dcf39860cc027751aa83a6733cddd86fbf39c4f1f33f7c42ece09ef099cc1d2158f00c6e79dfc02cef76aac31de33154710b0d40310b7bd1c0fdbd39ccb63d863b3760b7e8339b941ef6d5fa2af939c3e1ab1f8f2d105ac141a665a852ce531f61d6fc8503ae63728d5062ba51c3a7)
(br 164
(pk 7 24 0xc733e324fee58f4f4859bd372cd12baa3394e5a33be8e6ed1994cba05deb7fa539a99de6729f3d8a578a8a6eeed13d8eae0bf413750b6682ea4251727fc84f1763a9d20b34a4dc99e0267bb3b70f88172858c586e3)
(pk 9 32 0x4f29798b317668e526a1de62a4f4a6ba3ad341b75dac37cbfcd6b33fdbbbe222b8e31dfdef88552d546cd152bf2b1727ef4dcde8320cc1fa4b4f70ff413dc4fb3a205f60f72b28372c821527a163b00a37250ff13b8a6e34645f1c74eaa0bff8442f8b06b820b8ecddfe4f8e7a39769c7ee01f83553ee56554dabb4e3f90dc2a8ec1474dab087dfeab968233d3e77e89dc9dcb8dbd47ac32a72d4f3aa9dcb378f41389d8e5f36f87dd05a6b2c3f556fd80b2082ef332b4c3edf3fa9cc71ff3dfe777b95db74f46ab23108eb8caecacb1519fc629047f69a7c6b3458f3ff2d2d4cb788c1a2e515d1d0b37d4651bbc9e51c77c9fd9a58abe57c31eeec22ab4f2163b94ff30fbb6cd74512995cb151b9f7c8aaad66ba4f53c7dcd4189e3edeb0944efb453cb7de2795dbe0cd0b47a79dbf6196adeacaaacd4ee2264284ad1e806b27ca07e13215bd2bca4dc974b538d8b0e318b4ce5c1730e6f790ab2a73fb8c197554e2b51e521d1d863b917ff12b4c6ee367)))))
(br 159
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 119
(pk 0 0 0x0)
(br 111
(pk 0 0 0x0)
(br 179
(pk 0 0 0x0)
(br 183
(pk 0 0 0x0)
(br 114
(pk 0 0 0x0)
(br 129
(pk 1 0 0x7f)
(br 118
(pk 8 38 0x6e728ddd6b4f1d69cb941e1721fa386e853483d38d1d3882d6b93bc8535c2e0dc59e77475dd7f1f2df563e7ab28ea6e39b2265835b7f93ce261bb77b53e6be3742e44d9eb323910bc69ba134d1ba67ea02215d4f2316ba2fb7e653c9caebb7acf38c8cd5441b947b2a722fcc36954bfc0e975507f097dbd44783a4dee23b8aea8c7fcf6dd1be64291625807f3773cd0a393bdef4989dbc75f3ff3fa79511c9169341efd664ad623495b737a8914279cb94e10743edf)
(br 137
(br 121
(br 123
(pk 9 31 0xad2ed99ac884716dfb4bae05dad7366b2f76a7e99c891e8ca110d908899cc965e19a66cd394da819e42b594991e6769710720c31f77f9c63fc84ba5b8be458e3175708569359f414ad819343cf386e434ea217d8b7bb0a381f1b91e7ccd01f8b5d3ba9d662f694999c2fc1b8a91030cc021f4d19dac030cf81e838afdf1bab4b741867c6ead3ba3bdc17d98cd2f33879dc8e719f2e7398dd959b42bbec98927db8a7b96633f69ce7747f13b46d07abffc56bdd544c3f55e5bf1df89623c0d267781f08f23bf119db45b8c5fe837be90062568e3697c470f33a9ea12d98db2633e7eb29c51daf2f39dbba49be8a48fad14e5f4226addb36d41323b2dea03dc25388f661f4692b1d3425521e6cc1ffc524a79211b7fc622385635d98308ef2c95a6cf2291882b6dc59ee778cfaaa8fc96933e9cf804ef36feb752c58adde21d)
(pk 8 22 0x1741f00f6844af10457df6ff5182698efc2bfaa8cebae457227bd5fe5d5192ff94eb5a098c5130791d4e6722777ba1005278e4fcb753996936fc6e1a379ba271a26cc5b751e7788e8442e306539de3149885e43b846f1104d64428e4fd91ad13f7f2fc60f8086f0ef3e00ff934832162cc4a723ac47e353bb8a7db91c9a67ea008168ad160ac3e58b8a89168d3ce6735db705764efda8ebf20f23a355a4e4b4d51069dc1ec5ab4940e939744d4738928bd448e671589a263161d21c711d8b2eab4f28640748835267e9dc9f00d4e4ab22e8997c23f255123b781d1798b4e02fabe4dfb7806a2937794e43ffbe08df6ea8ebfc9ac2d1a75c581a9))
(br 103
(br 94
(pk 7 24 0x18b9fbaea40ba90e99d317529b3496377175d4ab51c2f26c31429f44dbe4ce4b75dcfabe537703ea5be772158bee0758aea4d0c7b4ea72c2178bb4967d75d3f0ad5f7b94e0cc2dce238db481c0e716a40f73c2683b07355155)
(br 164
(pk 7 28 0x4d8ab309b48b9bb078b11d0b10fde4e530b1ba5627e34dba68da856f13afb2c486314dc862298a0cba428348edde223931e2360bb8a2e62a39e75f6ef095ede9cdea152112901108388ef123962afbdc364d3760d7d8d779dfe422753ef82e6fd3835312c5ee7e9e74190b8e6b)
(pk 9 33 0x5223a4d0bd265f6dfb3c4fc6be71b3e0bb386edf012b4ce33d3ee947e055218a9a719df1a8fcafefc854a0a2f8bc1e8193889fdfa81c95b16aa08b8df60df89c6fe536a736dc3e674fe3bd4a69d9e754321948f3e750b4ea1c65f4e4592b33e685ead256bf66e8142f886fbaa0fa9cd779ca7071c426f7ea7b91f936eb8d72f9492b338b9c6cf83cfc4de0a67847e03b3f53fcea72205eaf4105c0a75539b94f194d1c7a9492c84aaf976bdd3129eb92b07a6fe2d0d4412f744c4e5e91df5e57ba5721586e0985a0ad8b83110bc1eba03f75ae51efb316b731687e56cccf9b9662f340e5b9b76bad68c7ec0fd27bb8a6ea2d85957293629165f6ce1892d2b93bc17132dc1e15c748daf8098ce8523a7ed9bbb7d8e5a3af921fb0b41bdc37758186d5fdf1e329abe1376a95c96e158cef9df07a4185c336fc67cdaa066dfe41e1f4d52135e2992b259ce7336acc9b57efb1b8e5906ee99872f15267505adee699bda36dcb39b07ac2c45bb18e8e6fe53548cdc59740f49aebe797d4555bc7680b9edcacdbd0b9ec4f1b7ed37db5cabe6f566ee75d6ede9890d4996a35a53a12c48b35b140e533915feaa2b3ff)))
(br 171
(pk 8 27 0x75062870338a59de42dd2324d108b7eb4e5784eee53c14a73b92ecca72215fd7746b66a8d645c0eb4d58e8967755ff03a77acafd8e33390a7edfdbe444977d9032f838e4c842e77b6eff0e9dcc7becaf17c0ed9b752b02e1dc59bf3ae25feb553ae697ecfa4acce75f93faca199f5f5f642c59780ea194efeeb5a21bfc5f32cef0f9628185dba775235d118b373b95aef62bb40f51d499342e311cb07b8aad440273b491e7e77368181d93179a5dc930ff68ef9e3cefc41a68dc5e0f2389bda0653d55807a9ee77316ea3f5a1cb24c035f63935a5db1ad60827940d269a092c9a98a7ec1aa35921eb6ec522d8e8d37ea774fab36f)
(br 104
(pk 6 27 0x14e3316a79649f54d6cdfeb54b9083ae6ca69c4e0029a4f192cca4da9dead1cb6fe797d8f9a70e909352b15eb3aa8653b59bde459a1bdf162ca195e4f9fa81acdfc1a8d61a0c1e47)
(br 87
(pk 5 14 0x5e5f4b22d48a64c0e394f50526b7544fa9755)
(pk 9 39 0x164cfa9c5e1b6f42b770983cba7f4c43e2ea5bb5d7510dd4ccb23cc576962f70fabf0349efacfa0a9e8e6b4847f57a5c4bff3e9ac0eb30a0efa9cfe591f01567c3b12fdf2fa0aaa071b89c30efb7ba6a672dc2eee40ecc0fc022907a1f135f2b3e0b40538dbacb0afdfacdd74c4df97bb50f8af07a0e0bc14d73d040bbb99d056e9fc3f1905d08df57cee5e02b755a5f3890a2f91938dad664c41d8587c0f6c80303abedba069f90a59a72aefbbc37178c41b97a59c416acca771c98932f2b50b7d8adf926a57ed0c0071927c5e674c4e30bcbe388bf63be29594c7e4523e7d41438d3f7690aa453645385804791f0981d34c55fb0adbcfd6b3ff148bd642b8302ea46d41697a5605a594fa3242cf181f9c61f769cdf2828be5a9ce3722902dd723d86673eb69ca8e2932b4b0c555d73e91e1e9ef50964c716396bec861b63be5b5e8b4fd214f3efa7e013f84cb12165d629c6b22394ef253d900a0a9ebbc7d49d98f2da81c7f499c8e6dd5fd8de96f25d2384d3d2144e1b0df796fdd8962cd4f7aee8deef397884b17496b0c93e42d660cd64786e843a0e237ad52da4b51519bf69ab17ddda23a9acf9359e1f23d26298e81d3d1c9f52ef9550d))))))
(pk 0 0 0x0))))))))))))))
(br 182
(br 168
(pk 7 31 0x1d794dda17679e3639de7d7f90c44df9e584aa5e4221bb9e7fe79fc89c0fa27eabe7b375fd791f214ebc949ccd994eb3c67d0bbfcd6ab639de22439d1e73faa5d0e4f30e1433faf609de7d0fbfdfd2189d2f3a4f5b01bebfa909de7d6fdfe071127899e6de75fef30a725d)
(br 96
(pk 8 35 0xb2590e91d262f08a9f37103b8514d9b7e9dea614aa1d9e01f156138d0d05a58e7fc2b991cf399b0794b2b0ad0fd65c9b2e93c7ceea2722c3ee242b7e52ff1ff648b0f86ae2df90a4d81d82d39739da52673279b15b0b20195c4e66d24447d9ce234994f98bd1d43a759e2a9727f5614ebd6cc7168ebfab8a499b009f381d8526bfcce6f14ee6a321131c2d51af849f2da1dbf37b894d3a53fd40c2b2141d6965623093ce0f3367ceebfacb9de6c49e266149eebcd8d1)
(br 109
(pk 9 44 0x3ccf35215889e6953bfd216396d9eff3b099fcf6872189c552fd49d1e3753a9be2bed6c7806ed1e3ab5694cfd1e3df11f4fa9be3effb2dbf562ca61af032c2d3f6f2c8b3f4332c53f00b4c53ab79fe9beca4283e2b06a3439a75fac5e66d255f3c6ad3eb15a6532100ff4abf962c1a8d76bde5c69ff5ecff3dbde5d06bcb32ad9fd3e65dbe66c2b2de381acc31beeff5858566526297019f5daff5122ec91cf642f533622c7870dd45b5a75841a1f56b155f3e88bab62c02d33b975daf7131e43cb34659432a0ab7c1a653f86c9b9a225883d46c769a34f6396284d84879e93039317543bbc4b93bb3fa2a42a5f390379e14733b949ed8e8722dfd8ab4c1e0b3a4b26e2f2d524477496a92e60f00dbf1157d8567b1f745557ca7d58e22476fc0af2c2b7f6013afcb4ca4360d2187ffa4d11be73ab368d3f9dec103975e7664f06fb6fe63ec5edf9b5118e46bf97627d2b84dba9d4bf56149546ab2130af3b3feb1cb6ff67a1c867b62834fe272ebde762a4f17)
(br 82
(br 131
(pk 0 0 0x0)
(br 188
(pk 0 0 0x0)
(br 156
(pk 1 0 0x15)
(br 175
(pk 6 34 0x4c5cc98d3a0643856971092396ccdb1ca59a15f514f9a8ff4f20707b7e0eb7d8276cf43b15ee6327baf)
(br 88
(pk 5 22 0xdff3f339a1ff4fec72d9fa127388d559e2a9709f5614f6c12786a63)
(br 200
(pk 5 24 0x15c2a56ed63a1c1fb697fb9a884b893edf91ccd83cf252cf656cd32c2b)
(pk 9 45 0x75e3e5b2990916dfbfc86c74bbfa15f0ebfcae1f33693717624b8427df9e6a45e2343b3c5475eb17b8a6ec7da06b2159e32bd858162afe95d85e4ebf89391dbecf6fccaff35a1d56c73bc873a18faf7b0996d2fd4f342c9e1e74e95b3ca6778ae143af7117cae9fbc9ed9e4db1d0323b7c9c6ecd074d678d0e765b9d7d5b7eff219de97278d782f21f9b3d82ab46b7d0e0d3d8aa5cc6133b27be5eeebffb079abea9eca582870d4ecc6236152613eaebcebf3d2e4f7f0ebd46e22f2ab1a7a57293393b7cd6979d213b21b7eff679decd798cfa4fe1ac4c1d693bf0a4da1cb64f770f3e66b23cfa4a029f562b34ce75eecca3e0580584ae4efebca34cd9ad8e77ce83af8e9f4f5bcb5593acb1584ae6b7f51adf1c81c9a6579639def3458a5fc9d13438ebd79da9cf687293bca90cb64f29f0ad2131131c29c9fdacee7e53e81d0d04a692d27cef0b5e8f4a5a4c615b1d821266d0e764f713cbafeb2e0fbf3ff04bd799d8ac27b3af0ea06a73af63359de574f402876f9fdfe4ec721a5c9f1683ccd6c3792562f3f4fe4a273d96d8e3966a1d3a2a9727f5feaaefdcc0e7e6aa79abca53bfd2db3cf6873b0d4262bd41ccec7de7af1193d8531d1)))))))
(br 88
(pk 7 31 0x1e7cccda07e6594a227987a9693cea9bfbf3cc9cf3c29dfe96c552fd5850d4264298cbaf79d9ecea0c7d4aaf27b46bcb18c7c856149c8e3aff4884effab08f56ccdf2baebde54a4ce75659fc5b1303a4df393b9ec1279b1)
(br 121
(pk 9 37 0x2b9adae5cdb7d85ee6167952736ee42819efbf2c81e890b1ddba819b9653d511581d5994e92cea861f74359ff8a4cf27e60770a08fcc3c260e7670a164d769a7c29de09f17bb5a7a4f9852247090799b40cf2c7656cd0aca65d3bd4079f32399f7d4a8fcb56183c02b36e91eaaff4ba77abf421f33ccd764f26165d3a3cc99e6fd03938c29ccf59ae8190aab2b668567eb1c4e9d2900f57b2da1c3e5ccaf0daadda42076396c94e28606403111cb475037b9fa72e14ab3def2e93a870136fcfbd4b65ab9b2bcef23a4bdd8e79732e9ce8d3a938aff5a239eab162ddbe7d1f7bcab890e2a17d93bb4dab1ea3f2c586c75184cef51739d0081c4585ff16d0ec2b14a6d242aace6fcc2877ff172f7104ced6c72106a34eab64d88cbaaa1fb33ae79ec77430aa97ce4f)
(pk 9 41 0xebfa816370d59e8d336c1551bfd79d7842f5e0122c0ff5e2f7d539d7a5592bf5109ecab75ee36f218faf87108ebd7bc9162aec14f5e232b8569ed907875e856c3ee2c540d86ad1502c021595d3d133af7b0ac39d7d1653585385476298fbdc53a202f50a8788fcdd8f10b030ac7dab1783e0f3390a896223f7b801675102e0f5e57076f5fd41e421590b2db04fe6eafab5540bc20550bd7a0643292d3f51696e458d9e33afe21263ee242f5e75e1a31fd7fc82bd78d802f5e6ec3f11f96c4657b2f2876f9959e6b276fdfec73bc869705beaf20acd60f9165373014ece54b816432d856a300c43c323de435d6ec9459415ab4a60dd55e5280a1a288041686bd46f3ef002f20f63bbc632cf56fcb34602aa83c37c76b274684f9bbd8f3f225ecc38aeba54c7423c8d91cfecf0a93fea7f67f5e5927eb3d795c6e7b0ac39dc8677ef9d789be70a91279b1)))))))
(br 163
(br 131
(pk 0 0 0x0)
(br 129
(pk 8 48 0x17e168aa91d64e51b86c0c65e39a27d568f72605e153d18f7e30bbf668327d4eeb82fc299a17c9b167762985e2614e4c295ee2188e5ec9f1bf8542936a7a29ea918f1cc2a3d8261606614f6ff6dc1a4fb04856391d9c84eb0dad8aa1c083632f06ade140313a9ceb21582c775fe4389858d3d6737b849c66b96e0591ebf9db9b2f30b45fd9327c4ff0a8e31863c28e4d76993e01934fc46e15cc8e855b3e91665558886cef5258b1ec34f4ae6717d0ef923cbaebaa8983a4b1199b0797e79)
(br 166
(pk 7 34 0x10ce087a1d548f524bab260f6c9aabae737bdd9ef1743c48e6fce3b4aafa664e3c89852bab63bf71b8b7cf149dc264a5b96c3a14bb21d4d032db8cd32103f059b0a41e4e6ba66120eb0d06871b85f3cb8bdc6e7bdf2dc775660a50999b5880dafc3cb12bd783c93f5ea37b99b2bab76c44d6ff639de434b9bdfd)
(br 135
(br 122
(pk 6 20 0x126550bf521112a950907bdeeb91699974ea0bfabf84a0d330bb74bbc5c74df49b57e4d316dbb546eb974ee12ad0f90b39d9cd0e13)
(br 101
(pk 6 21 0x630474c1e4b5f86f93f582078098cc35982983e593885eb30c3a3d9c964fa8507f7c40c974f3de409f75e41d02d0ea2fe14c7c5376df075c50e393f8b8a594cf13)
(br 125
(br 112
(pk 9 25 0x9f5380a538d382eea56129dae22d0fdb700913771e5f64f905d300cd7373b434ea1d117f23b819eb79610fd866e7ceeb6efe75158f636213b0d8ae083b37537698d84fedd0aced7b1f76e3f8dbcb19672b3443f253e99621f92bc658894cb9fb3f9b8299b87a88146e9166e547bf71df5c0f51e1ea3d88b7b919fdf23ed846e9234d6b540fe6bc5bac402f5c6375730e582bcb171f4f2d0a8bae9329856829fc6bc2dcfa52a2ad76ee9964325a5194d8b2b8216fd5d04c115af194cde0a60e5af0d79d45726190ffe4eb3f66dfcb3a8d985fc54f7010e9ba5391e23e22d7f0ceea3736efe1b7717c63523778a88dcfb463fcae4c5be6fb52d1e5eed7c5b9da989fb532c5c42b97967fc31fb204695db441e63518bdc4e57bdd7075f344a435e0298d462317bb479c3ce57bdd7717cbcb37404e25885729f8a9ec3a3e597d08bb34e819eb63ca23685)
(pk 7 22 0x82835cdd4fa8a86e617ca7e3e837b9cd26c6a70745111ba87ab41b87c986ea607e2dfcf2b1a8b8a7e776eb4d8f5941ab6a9ba18d6247190487488c26e52d33983a6531a397d88c230f1f54c226e15f932308c5c1d14eebfb17827137dc43d0ea24583a8503e2e5f08cfe0e8d8032461ecadee53398bee510bef))
(pk 8 21 0x5b3e730429c99d56cf6f7a06fed72428ee75b18ebad3e70b7827ce2af794a0a0e88a11b01d4242b74c6767cf1a2983a7ce2e3394fb9823d98c85597bc4508843a215a652432cb2523616dd6454b2c131b6ea7117c9f4c1104e567c65bdf53ac0c752e4f1849dd465281bdeb2fe25f71288b7ca546c34588576f2007abcb1965fb5cf603d08aff67f00ac6758a7793fa57bcf9c7c2159ebf15395351fe34edf23fd94fc3533df39161787))))
(br 118
(pk 0 0 0x0)
(br 132
(br 161
(pk 4 8 0x75a490f65b66dff4cb6fdef51)
(br 153
(pk 8 30 0xdc4e7f4fdfd69bfb2b935e02b5c96a1b84c45fd80b9a871ac050d9d48974ee5b175bc596b699f4365b7f64f889aea3132626f3e936e7cee2dc7ee58de1395ed1e5d82bfd1db788b1e1c7796c98952195cfe1b31b1c44c5bbbb70fea8f2fe81f9748c773c87cb62dc38cede07e5de26146221ddfcd9963b133586cc7542af2717ca55c3f21c4ee7c19175dc2fea710288f065cb227f6221692b0ec36ea6b3fa1cc65b099758b6fdd523d77717f9f67181f862e6c5b4d96a153b6b905e1c0fc31736ed04ddca734a313a62ed379d82d99954aa72ce65879c44e5aa341a870fb6c866f76acc59c2baff3b9cc468f309da4bddd4ee03f05aa72137f949deeb)
(pk 9 49 0xef1132dbf2bb165a92b59bfc8f7694c2e424da66f783cba03e57790326d4a60b49f0baa9db7e19af26e0d2824d781936a013b2bfde999fa1dc7c3d8f41a1dbe698b729b7b1e0f3949485fe8ea30f2aa76c79eb01419bdbeb6669e4566f90aab18a669d15195d1d7f9da6a42ae955d655c49c0562a8f83ecaf254fa15f2c1e5d23a1c9dfef9711cbfa86155cc5e7acdab2b1f60b5cf96a4d91e42f7a56685c02d6e4db9f2bbf594dee423cfbc35e029947caf21805467ea663cefce52a0fbbd8f07d3e0f3da0df21598ceb6f97479552e9bd247bd6e429fcea335caaf23adbf4d6c9dc4450f8e21bde360a3792a14fb42f428351ff4a35a12856a3477fa51dd5d3299b8b2b9d90a7d2a9bd0d845dff273ac2aef1c84c36f7b8d91677c8c52ed3b56b34e6393fe1d66233de5b433ac8426e2ce7f)))
(pk 8 41 0x1cddeeb9d9bd8e970b95cc2d17fa1a4ceb213b9af6c6154c44b6ea39329ca1b219edfe42f71c70ac591d4e7b77985cb4c28cd24c29853995ee2df90cf62e72bdc7be14eeeb95e5d49bde1377a9c3126e8818d97e865a17c2945d6a7778624dcd403aee53c291c0994f0bc5265c39e15fc3bf0b9e4a81a623ec24e639769ca7193511362c7d9cd3109772bcfd4d4dbb22cedae99d8507857ba49f55643154686f83496c9fd1a579ec3363c033584a0d033ad270adfaac54ce1377b3d5a42f7bae5e05d06a740d6485a3a0bca6ab77ac9ddcf0a1884d9e8d568a8ddef49e981f77d529fe88ccd83c4e79)))))))
(br 156
(pk 8 42 0xf9c32bba0c853b0fa1ce77eb38c4e473594c2e5ab7a4ad3656fe5110ac7ce8edb8261ddcb14724a3fdf392bb93dbb836c2d4c7ce8b14f9b1f3afd9e5aff5847cf66596b4187cec4ecec12bf276cc60ebae931190c2b93c4e7184aafaf4b07d7ceed19f2149db153583a23499d8bc792129a1d8e7792bfa961f6fc86277fb3d48738e4b2ef2fc4ffd0095e5b35ab58aff152dc853b0f95d84f64311a57252d89e5fd79ae424d03aadb69e90cd6eaff0db1d46533bdfd4b67fb80df5eb3112150eeba4ddac360a8d3d842503252196d5ac7213bca6ff67bf9bc1bbaf16f9a4c7486c86b32a676393db68d4f4c6a33be8896cd9b1)
(br 121
(br 129
(pk 0 0 0x0)
(br 153
(pk 9 47 0x1f38521008dccac14c465f8534b989824e16cc4da4a6012b888dd3f2386212a315aa9ab599b079496d0ecd0acf2156c956f4b35416b9b56adc4bfcfa188b75789cce7e809d5121a9165799d06ff8757dee572af1638f9dddb2986f73339545bf36a712773f95c5cb2156da1f49bcfd012ab9b5b01cb7b5805867d5396c36459fc9a4f9944cfc276141695d9ac727cb6e25e15d6ffd99635855859340332dddf257298bdfdbfc2ef2a3049cea30f3bc36ecba4de13153592b6560ba9acdfd9de8317caea42a1fdad46525779078bf7e2abe4a86223f4380afeccb9216e2f6f3c8626babe4585ccacd0b2b723ab6a956d9354635a96fc1e844325b395fd996dfb899cb28436dbd37ce32d119ecefc296cfe4749093360f2943aa9e43a4bea0d0b27353a7e7591cc2a4a0d4e7399dd72f0940c17e15a425c45d54859a4bea05ccac34159bd405adfda6a4fbdc614e7651685c9b66909ed8426aaef69a1cfe5b3360f293c8f801d6737888bf850cc97d4c2a3cc2978abcb0bbae92818734969093392faa320d00d9a0e8dc4456aa6ad6c2f727da61cf0ad317b354e1340dde4d91c2b35ca41e79432ea34bf)
(br 159
(pk 8 45 0x614170afc29de6d4de392f30b3130a31639f4c2efc8e0bf0a273f4df24e569ed9e48424c2e90ad9aaa15fa256cc40355c81ec8e70517c316f0d5064586e8e7b2cc995c9c2ca53bbdc8ec7b1c67cef5bff93e5149d3856db08201bb161b0bb2776393e0719f2ba0cf645b7a514743b7d26a623c932be4d22604eb6dfb2e6c8b0ba4b1c2653395f26dbde98104851d0d48b418b7a659932b824e4f64e6ff6a6584d8ef927cca09c9394bc9322358d66eb788bb5bd5b8bd24aed309826f637bb9a7be23c4eb6aaf21a65ec753856472dd0677937d0e6d3453f3953505a479fa7727d4ecd1ac7713db1141b4f7ef9c97d5fac92a4790f3aa19360e9751a66cbf)
(br 155
(br 118
(pk 6 32 0x3cd845e01a2d0d5067391e05a8ca5bd3707888e58aff0d9ecef75c0dfccf34a877f86cf6de4d039e7456574487dbed32166584dd41d)
(br 178
(pk 7 32 0x24c870a262f92fa9851a985cad96a064700cc29b835eea730b3f395356b0c29794d95bfc9891c8faa4b7e07e1aaccf6728354e1377b4862159749b3b949e43cc1a6edf1f67780b26c4dd73cd75859080675b144e7b114b32c2b216d33c94d4e9fa4c4b341e87)
(br 88
(pk 6 29 0x2ca951b0b38e2b38f6b72fb5341c98dcf2ff7cecb4334cc4717259ce729bfbf24d9b119de6f66975a41ef3)
(br 164
(pk 9 40 0x26acd9ae05b9f2562c199360c377e9cc2483711f282105860d6dc0e65aba79c0319b008b826533d0ba2e66d26eb067240bab81d85249c7ea7a77986de2b9720bae9be0b08a189cd68fe65b67ba9ed8a96c29daee01f7ca3acd351cb02ce6d208c1a8dc4ef6139ba0b1cf205f3edff30b823e61a0ebf31e70647270ad5c6e430bb7cef3cf0824dee67982d66d65785f595fcc25f3104b3432bcf3e276384029ab6e7913b49ad46a4129132fcc869a9e5f4b6cf754949a5b0a771cfe169c33f5c52ed9063d9238261705c6f643ed663f6a068383e37791e44722134304c44eb00ccede05e6a7eacb1e7a0bb9b1109949bc8e0b2be21e9747d86bcfae2014321be1692c846eb005e5a4a5332387c9aa5c2c05acc3195c80393f938879012349a63bfe64d0d9ed8aea96c28f35183494f65cbf5acdde5b3bfb98533cfc6142ee6a60f)
(pk 9 39 0x14e17b9e15d05969fa42d9591cc2fbb7d8e22127850da8dba9fbf958a616f6c24308c5c94232e70a5e77bfc847b35c459ece01b5bdc5f238489856cd395a4a4cd9e4395f6e60bd1a2d7623bbea8fc851d6294f114726e36f40ca6ac323738d90e58a5b872e6936f7482606be168c4c05b46440fc2086ac76909336532632bbb3477458f7be039fcaeef229694c4bf6bec8b475dece33a5631465091393599f459931b17d1d30a87639ac0e66c445f32d8f5995e477b1be563eb48978accb743b7c5f3db7e39bca99bf3f9788a65b9bf7d35bca8d8b33073532d9fca98b3826f6afe9656a33bff8e214d9531793e8b757c8fff6f423bfd2a34992b656e70e57dbfc2e5f60c395f66b0615ed0eb393250dbdcce4267c8b1ed6e59778ef4d7985533157ecc29c899e424e717d1d1ba0cbc17c9b744bc4beb32c0e5b95e77acc137721256f76904ffce741c919a8ec939c2e9991e67099fbe775c97d4ba0f7986bc29360f2e9e42c8269a9dd482787e1702c8f0cd910124bf457717304fafe635bc924e6e721b15d52cf6270ac85a4c4b353f6f)))))
(br 161
(pk 0 0 0x0)
(br 119
(pk 0 0 0x0)
(br 115
(pk 0 0 0x0)
(br 111
(pk 0 0 0x0)
(br 132
(pk 0 0 0x0)
(br 137
(br 169
(br 118
(pk 6 24 0x46134a7592c1691e017365a91c032484c6ee6aaeb8f9379329f6e7cbbc0e616f255dd01dfeaf3fc6b73571852dbc47b3)
(br 123
(pk 8 28 0x1c631067a729de50659470e95ed30baba88071f62379df96e2dc6f03499de39f1e43af90734b9f1729e4c9a77e115c560ac8585a6db96a4733935261e4fcfeedb336e37e260ea76157d2f2be4ceb302d060149b0a3769acbb4bc797fa0ddadf55615664769ac99d8aee11dfc1d4b15d6611ecb88473508c4cb50e87d076cc961e23e9c3305f1ae9dfcac56161d7915c93b35b967a407b3abc0f76979feee5695dbd6565f5abef71f647b885f2339ce569418560e81f577e4402df773ec57fb59b5616c32979487a733f5b7079455e7b856954ed37caccef40e48e642d2d0623879c6e2df827448b3b9fc33399969a91896ae93268bc2e597911c0b5e40600c44dc73158b22724377c80679819674a9)
(pk 8 32 0xf39031ae2626b788b7ff209fe59cc2d1c09be4dc4bbecce8b13427377e303a12ccd9bc3a9a5a0efc1e92075289f432138aceb335cd8473137335ce1190d16904c7f79239bc17c2ceb259cdcc405a560ad288c988641f01b6bceb115923a9d25cdbbf7c5928b7a9a43275ef8dcef015202637516dcde777f611ed524027c89eca975d28a55e7d3cd9f1beb0b7235215afbed1df93eb9f07fddd72197f38e58a662297e319f76a4d0b752b12fb7755c8ee8b2bd289c87b05148ee8b6fdd8ac9e40375d5d553d7fb74189dc6e2f338ff5be97621bab827ae51cd34d534d90169602e4c0b9e506778be31551ccef8ccb59c26ee55f23c491c96e21d03adf87e1)))
(pk 9 26 0x1080f17abe1f6fac8e44eebaa211134680d405fad5adf23aebfb4687cf21357d45bc6fb20c45f24e6c3e2f7627f216e6552732d26225afe131caba394eb2709de4271985f3f9106efe98b77b539b930e8e6515dffc2269e45d1af08dde37f6a1197b4c01bec39b7893f81f470991139a61cb0d468ca8d1308bf195a831997d8823f1edc5d010377c616ba5fb7cebed48cc0c0e9383f252931762655702e7e9e43a8b1356f13806ee1eb139123a7a5f9de819e5a673936fec8b3ba1308368a9148936b0670766478fe8e23f088ece269f69307f8911fc8e1f46929dec7521d514915b6652926bd208c8ef884bc3773bae613cb9826098bc85b4c42d1c9b394daa325f61ee2442eba762c598587ee1707a8a48fbaa568ba5e12c283819be42923ece7fe7f975ee2f297743))
(pk 0 0 0x0)))))))))))
(br 109
(br 132
(pk 0 0 0x0)
(br 134
(pk 0 0 0x0)
(br 129
(pk 0 0 0x0)
(br 125
(pk 0 0 0x0)
(br 123
(pk 0 0 0x0)
(br 119
(pk 0 0 0x0)
(br 159
(pk 0 0 0x0)
(br 111
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 100
(pk 0 0 0x0)
(br 99
(pk 0 0 0x0)
(br 95
(pk 0 0 0x0)
(br 118
(br 115
(pk 0 0 0x0)
(br 164
(pk 0 0 0x0)
(br 116
(pk 5 24 0x9ab77ccda9eb00c72db9da0a5302cfeeb994366b92dbf63be52e0f6df5)
(br 52
(pk 1 0 0x29)
(br 137
(br 204
(pk 4 12 0x2919d5caab49ddbf3d601baea5ac27607)
(br 212
(pk 7 26 0x479b6b5d17caedbb052091eeb8125f4a4bbb86a098d024bf1d36eaf928880407bf209771e63a72c737387de2dbd1de949ed8e44613f4ade95c1ec27388ca624ecf5806a40092b7a532f8e635e230d401bbbe5a6fb3b43babb8b75bd15d3feb8e6e751f96e111b28e949ed94ca79f007545d7f)
(br 181
(pk 5 18 0x4899eaccfd69db25293cb4cf586cdb30d2cfd6461a5c1232fe73755d46b73)
(pk 9 33 0x52dd2bb1e074902da4faebc9a7edf8e7853d3d67601b3c008b15d6b1cdd82d1f62bf5c6b1a9ce2ec694d2ecf1627326916c77552af8a74837576107b053f6f4c260d13ac36772388b7aba0d7ae7377d89a4f4dc1aa5fec370d433006ed63412eb3c81c04cace63581c5c896082528e6094aee33edca48dd3cf8d675b04f2db85d8b05c6e8ed26ee386f6436250700c1ad11d6739e86eef5a11d3db1b66e359ce7a4d3586a47a8d8b516f424cec258d697d6d2ae69390572c5776dd93f3ec736985a18654972ed6b93b8b1c22376ddb4cff7d8eeab1cc74a63b69cf0dd1a0b97658ae94c5dc2e712be88d37691b907d98b7348ba12ae5bed8e6a44afa7f08e994d9fcf8e64bd70d05229374ae7d4b52fba1b4f4f58166700c8c399dc354a0b55f3e94c8f00b4dd74b84709d89a73179c42e6ecb439b95a56e199e426ae879a4330321a83f161f716ee2e84b4c75bd08f5f6cfe35f50baa4367ac0369a5c8fe41a8dc736960ed8faf59a7860f5694807fba07a459ad9e533e9355f36ddd28e479231cc94722e4fe236175b30dc9a5818a5bb5f2d3696565d07a5c46dfd5))))
(pk 0 0 0x0))))))
(pk 0 0 0x0))))))))))))))
(br 108
(pk 7 27 0x5326cb8fe4ba68bd07c4536bf5e3acb9ffaf02c026b8ddbe5de22f60e1a1c2c8bf8b053521f5e8722dee364debf0e0c9b394d77cb7cc6a29275ef3bcb2181cfe8506fd7951d7af76650fab546db7fb1c4e0f)
(br 86
(pk 0 0 0x0)
(br 118
(br 132
(pk 0 0 0x0)
(br 131
(pk 0 0 0x0)
(br 137
(br 129
(pk 3 4 0x39d99b720d1b)
(br 135
(pk 8 33 0x12abe43f2077698d24fd39bb50dcc6eea72bc1ba3a442623a586ee67f0953b586b37d24760c2fbc803c9b5888959611ef53f616bec4b9a63c12be8ee78af4fd9f84c311095721404b4bf888dd9a5790bba4a4e30e0edfa9d425dacd5f60f51bdd8b1c95d840475035d48d2c44ae39531d7b63fcb845a5b354a345f672aa862e20f2dd4ecdeaaf8063911bdd441a37039e51a45bb01c6c069dd2be53357d9aaa17bb1162b0b3c76a4ba05a5ecce25359816072b8e786a32bc8ec962835ee8d0bfe4fe4275c239939dab05daf2c02cf3f9aeb379308d8077376976d9d5490a22cdb2ad)
(br 184
(pk 7 29 0x60d911ea9e985de090d3bb48dc9b6fc04f59ae652689c01e3b4ceb1727d57c8b04d9dcc15d4b498974524af679ffa5ee976b35cddc709b7efe1b796c33a89644ba0f69b4b1cd762b7ff28d)
(br 204
(pk 6 17 0xdda20f52398f8c675703f88af240dd49de5e531b4a4c99d8efd5faf91277365a91cdfc9078a64deb5ff26d52a9681dd705fbf2bb4e13b)
(br 171
(pk 7 20 0x28efdd70067e7790ab20fea988afda076d90a4b6e774b1dac1ea428348b56b2bf706c9a9f96e01916ba2b57479ea4d9bb827ba3dbf2bc89d43b4b217bbfbe52545b6df95e13263ba4c20a6213a5ac762d6d322c0c81fa3a4da89cd271a3b7d79652b3)
(pk 9 29 0x9cad5d22497316782da9821695bcf95a72c2798be45dfecadb2f70be7ca38981a3606adaa2c59c1afa914a9bfd28defc9fa9fabe372face749a94c4a6fecfee25c962eba5d9e42d38d618167d039d9ee1b099a4575d039de064050da8c4685cd9fc9de6b032c306d6627772bbb0efdf9f087eba02819714a2512f5c719efcb0c1f85d0f4784dbbbb132ca5a5ce44777befac0106b2e4046b777645bcb1752876bae73e91f5f0b93eb9b31a8dda07e738c6ae9fe5a4183ce50b9e51d08b1e993d09d1088569169b8a7bf24792a4aae5e58078ea2771283a3a6e568fa940f64c49e1ac934c3004c3afb748e6ea16a2075d49995b9cddad594a57c5d6957638e5b18930da565a0191607ac5afb762a33e94b741aa230caf9b86a42c2eb29556bc4ec700dba7ad2ea306afb59b2d51574d879f776d3c109bf2c706c9caee7cebb5b9ed8268f19b99d65bd97949a26acedf74479044d23f0e7566bfc925b5679ba3c639ee9b939f2168f3be4ee2373813ddd21bb1957d899e2723910c64913b2c12dc4b5715dce0f11e4cd20f222cfce2867b287e7c88efe3a498daafb474d76fc05268dc9d9e63ed54925d8a89b523c5326531487bfd0a940eeb9df5))))))
(br 117
(pk 0 0 0x0)
(br 135
(br 169
(br 112
(pk 9 34 0x1ed64440e804be60fcc9a25a51e16076ae40122ed420bb602053e5fc0b0052cb222854e9f8f80b23f09f97c7ca8d8f61f3fbb08882133184b1c809faf72102d0a214dc371a8ffba170889782c2171b804c16e8b130e0f96c2c0b11298076325965eebb502d67c6332db5e2e530db4d3f196444b1a81d14adc44e723326532ffc8506c90804f99752d610d53fa71ae7cb0abffd9b9fdb09f8d2e22531bc14d324c6a2352d374067c809cc931b0413730cd5fc7c1f0b92dba0f3fe18c10fb4d4e729ba6e6e87585805fd3f61040b4b80236c329bb026be1b1ba5d86c792d0a06c47ef75858f6dd86ee7e816619b88962544fc6c855f6dd61ed9380d8e4ff6444851f4fc0b0998c01bd85c86420b8a9ce563c4285cdc3515fbad603cf9530d98d245e172583e020ff1273954edb0ddd88c267f0ee0f373b497c86f4e177125b6c367e84c3a4d704f694429fdda9488c94d79e12d0a49a8c7dee594229a710bf217dd80750a124657c325318a85dba373d86bbe4f)
(br 162
(pk 8 26 0x32c6e7f319624b1cf840ebc6df21328cf96cdf0fbb517c72c27d3b2dbe46c1b9d60198cdfcb5e4ed727e8cf908667b2dc98fe1aeb13e92cc63f860f898b90ca26c790b2acfceb008a9558cec6b91616e8be376fe981d128964da63edf170ed4d2b97c9b806cb58f32cc36318d1c934b18f88be9f85c0f87596a5273296c26d31a81d3193f1b3290e0da398c1296467b06ce5a625374bb08aa1461816a4c25ce4647aa9ae0eb09fdb0c7c1be25b0d4941b02c3503a8f094992acc26fe2e5ac4286cb10b9d64b256089dca0d7267b1184cc37d7117295cafb7f06d6c7f070740ea14d3c39e4f)
(pk 9 31 0x186524b9166bcb4381c265b3d93d8d9e1b08b74374198d5fc102d867581c261db749c67c0ef71b84d2d0e4f06dec49a9df304446a2786e5c3bdf4a51e134deeb6cf7f1fca4fe76f96d0e0767bdc94849eca3993c535b0d9292dca05c9c9e1b6d98dae4b89dbe4ead216793cf586d481629b29f235e95c93f0ddf6728523ed7149cb09c3687f2c52fc67ceebb52c8e5ba97763f83a93c36d92e4f0dbb81d2102d6c1b4ab70e47ad0696fe1aa0a2f32c93221985ce57f655ce68ffe58ff8f52299714dec270724f6c7f651fe1d9e2949ad92f864a4f0db9c14b19132d0e96c63cf0ba1cf77b18c1c234a4fe225d2c364bcfc5525e7e4672a892c23479415934b19645ccd2f27ea4118da160773c5327c449b7cae7b0bb09ca6359e2a649a5cdc071b92b7c1d3bb9846797fdb0b7b8413d9ae4763dbea7088ab7d95ba258bdeefe3700e4786038237341e194b4bcb4651d608bc5c1058c947c471308665cab9a356b02611e1b743eb2373192b58ae4e07548049e85)))
(pk 8 24 0xca7160bf90acce2c67707732c460161acb9d965c6b0e886fb37de4217c874c17f00b7c7c0f804cf5bc1217159e98ab86794b90be8975b5988b0e9fcfa1f7bf3e4b84c71970e8b969b7dee79124381d6b4281d0d685796c13ac26e6dfd962013c687d21b25df49472543ea167a93b053dd52fa8d0d7bb7f6fbcb1fc351382828bee2f7153dd0a079a40f532a947d231a4e77f7138c36c78be42d7cf90e91b86414ae7d34ce73bdd17c0b4fce52ce3cd31b215862a154af24e7c80fc101f82ec973dafb0d7a97bb0c1d716fbf85c8d837663fbc836023ba147cb0ddc022e59e42df214f2d74f))
(pk 0 0 0x0))))))
(pk 9 35 0x2be3064ac85ca9551ec7d94b98bc074d21ea57d365535ae842cad265c390624b2266943a14429fc3a10f543068d9a6698d8049b3585cf11bbaef94acd2f28b91d77dce372ea68c5752e467d0cafff63af1c31350887648332c38afbf8ca2e795960a626595e503d297d1feac715562b9d4c4d133750eb2ab2e94c1a8501779e21dcf1ac46ab3363760aa9f55f33ce6d499b62acca6e27d2e84c6953aa678740b7f093b96fee37439527d29bdcf7df03a7eafba99bcf1defb2a5981e5dab2adfc2095d3f31857ab870d907fdabee23b94ca5a50e1209dbb75c5099e574d20f1e1331e2e43a38877dc79c301f0e79428a67baac47770386f499b2a4381602dfc52428dc3131a69c41db71e5670c2b892dc5cb9f293d9e33dc16a611986e65e09878e669972694d30ca1137ddc5d766facb866d0e072155636ecd975fdaad8c6ca41ac50bbdddf5ea356b1dfe77b6c4e4f))))))))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  intro c q hlo hhi h1 h2 h3 h4 hs ha
  have h5 : 13 ≤ q := hlo
  have h6 : q ≤ 13 := hhi
  clear hlo hhi
  interval_cases q
  · exact close_prescribed (four h1 h2 h3 h4) (not_goal hs ha) closedAll

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1.result
