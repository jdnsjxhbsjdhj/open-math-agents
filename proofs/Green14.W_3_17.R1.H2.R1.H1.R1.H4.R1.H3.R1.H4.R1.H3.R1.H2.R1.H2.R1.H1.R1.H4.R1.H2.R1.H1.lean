import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Kernel-checked branching certificate. The lane-parallel unit propagation checker on `Nat` bitmasks and its
soundness proof are adapted from the merged `Green14.W_3_15` certificates by Michael Siebert, to 279 cells and
17 blue terms. The reflection step (`foldM`) reverses every lane, so the equal pairs around cell 139 fold. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1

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

private def cellTable : Nat := 0x4002f6000d27e9f98002f40019cfbbec7e1f5800224000a6001db000203e2f81f27be000ee7b9ed3e6f640031a000867a9e93d6f440015a0010b000e83caf2400274f1bc5000a43c2f01e677cf3bbc7d1dd80028c0036e001c1000ec3b2ec1da75e00084759d53b6ea4002e2001090001580002400444e7b9d0001339ae61d072e001fa729c9800789c871ce8b8d000328007b400058e1b85000e7382e01c46fce2b7d0009837ade1d26ece9b75000af8003dc001d8dbb6c6e1b580058c001b0d9b646d1b1372d81dc6be000c50002f800771ac6ae000546a9a9800201a869e00075000d734ad21a668cd6b450005d800299a067cd0b3d000b28006e40007a0002e669998001319865e001e7001058008099464e0021500113322c8400410c7b1c6498d32ac619662ccdb15000d1312c419c61e0014b0007130ac218660cceb05000618003cc00358bfafc6017d80036c00148bdaf45f1798002a4001acbbaed0005c800261745ccbaae45e171302b81ae5be00151000be2dab64002dcb5ad5000a18002096859e00160599652d2b24002d20007900036800754000b0afabc5815d2c2ae16256e001970004a2b2ac15a55cb1aad000708006615454e00154549518003ec00194a7a9c5414d80026c00154a5a950009b80070c003be001e45194528ea214850e0018f000a0282a01424fca4a7c5313d2aa9e40029e001764e939800684002709ba6d0007526a9a1384ce001b50002d262984001e897a5d0003f8008140041a00011000052529440045493a4d001108008612448c92a444a921256904000748fa3d0002123a8e40009c8da35000382328c12c45c96a2d000b58002c11444c8aa244c9118003740034e001344390d21e864002a6001bb000d82128410a41c85a0d000b38005d4003f2001ee4090180041c0003600015000021fa7e4004507d9f50010b800018f83dc7c9ec3f8f58000c8f43cc7f9e4400f180071c0006e0020f000111da76400224759d43b8e91de740f039e000f0398e52067210438c829c4440e12767016e37e00097000451ba6e40032a000b6368d91b66c4000ee001cd000371aa6a0d634e0018a348d1800570d033c6b99d000b6800454003ac6599500031192644000c2000390000c80086c0042461984310c118a60400096002070001217a5e0be2ec5f975000288000fc003fc5b96c2e0b51725a0c62cc63964330b18006040027c5795c2c0ad800284003360007a2a8a91565440012200092298a58001740008a001e9000f5142500a227c5193d000338001c89c26c4e9342909914e4c0ac25c6692d0005f8006489424e00069000238000c4000260001d000008008788c22e0022c2288911a4408e21c4790d0008210a4209020e001c8208811224040013a000e41f87d0fe3e0921ee0017900046800398781dc3c8ec1e875800304002ac398e5000e2800158701be0019c1b86d8003a06c1ae000cc1a8690e23407419c4a8cd0006f8006a06418e001a50003e0c23040030c2f8bc1885d80027c0033c2d8b50009e8005305815c2c8ac1705580031c003fa001f0148518007d85013e000481384d8007840042025895000fa0922440021c2388c130458005184410e0017e108410a62040028a001840f83d8005c83c0ec1f874150398003e4000d41b86d000e98006f0340ce001320c83106a18400192001b3000d505a1602e0ac17855000c48006440015c1384c0a0250521240016a000b20882180072c0006a00021001128008701c06e0001f0000b0320c01a05c0e82d000868000a01404c0a82407811800804003e40781c0400d03e0640037c0581500047012044003040380c080050460203800c3280437801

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
    ClosedState (140 - 12) 279 (0x40010180000000000000000000000000000000, 0x80000000000000000000000000000000000000) ∧
    ClosedState (140 - 12) 279 (0x40000190000000000000000000000000000000, 0x80010000000000000000000000000000000000) ∧
    ClosedState (140 - 12) 279 (0x40004180000000000000000000000000000000, 0x80010010000000000000000000000000000000) ∧
    ClosedState (140 - 12) 279 (0x40000180800000000000000000000000000000, 0x80014010000000000000000000000000000000) ∧
    ClosedState (140 - 12) 279 (0x440000180000000000000000000000000000000, 0x80014010800000000000000000000000000000) ∧
    ClosedState (140 - 12) 279 (0x40000180040000000000000000000000000000, 0x480014010800000000000000000000000000000) ∧
    ClosedState (140 - 12) 279 (0x40008180002000000000000000000000000000, 0x480014010840000000000000000000000000000) ∧
    ClosedState (140 - 12) 279 (0x40000580002000000000000000000000000000, 0x48001c010840000000000000000000000000000) ∧
    ClosedState (140 - 12) 279 (0x840000180002000000000000000000000000000, 0x48001c410840000000000000000000000000000) :=
⟨(br 159
(br 161
(br 117
(br 153
(pk 7 27 0x1e8912c2c8cfafc2a0f2f564fecdf8b2c0a734db0816ae48a281c1967d885e0175abe0b2361491c783d96c2a70bc8b5445132a98c4dee4242f6507ac5e28ae5d57c265922bd34a26c2ab56245a257f7c1ed8bc5095ba083237af4fe231aa86f05dc8156e9bbbe12354c68a77d961e0d8a9d2169b0cabcba1230e786409655f19d4e9179)
(br 174
(pk 9 28 0x25a1922f721933f5d22679b96ed167f00d9c2a569bc318ee06feb8dc63436502136ccae67c2cd74aa335c6e60915797156dd8f30b5d5b262b4eb861947b677a05004316ca9d1e0c40da6e961bab4dd3482a10dd1b958aad7451146c37429295be0425cfd38143c56bb06c9fd7b10defe33ccf2fcf9085eca11b6633a440a0f1dd45a168f2ce31d53f9459584f0cd98455bf4b8ceca75ab584c6d92e28b6086f8a9149806f57493030ad848bf16b1ae9135d45af68cd93f6e92a8c316ccbd932183a3c02ba6b7d482a18e5df119d4e4deb955c6f36a366baf01e30b283c6e07e2b1b74b19b26c6ebfa70d94efa552ab5d16c0a4d14970a83ddea700a2bea4aad74a2aa2b5cf72c3f186a8b21e758453ff895e94c6b39fc8491229597ec29a9fcdd24342794ca3d5394e1f9657aa914294ed965be260a86a6d0503d8804fead2ea162f81df15895ec11fcb893647a8602424b6907715cba129354d6ed8bbebf03bc56e48a6bb03)
(br 181
(pk 7 16 0xadbd1386e0c50eb491cbaa64b891bc8908ac245bd63b93643c5a94c5d7ae3ac04bdf8d78a9d7c8b1f158abe2d6b4b1456cc1eafc935d5a19aa093041254f5df13e214ebc9f6ee0f2bf0825f1c919226979b99f22c281475d89141ea2cfead19d7eafb03)
(br 165
(pk 4 7 0x875a0a8106cddb2ff6dfd7)
(br 62
(pk 5 15 0x1ae6bd884edeaf3f9bc1e318ac0e3f0c9154ec9)
(br 188
(pk 8 22 0x45035368557a4792d62afc2a75f83c0f01af6531f9e426bf12fe2b123c26b6cd6d46ef5e61f8eb984458ddf72a5e6e339fec50dbe2a20f6cafd35613752f31562339386f6061447de84e459c65a837229fb4ac0db7854567f5883d4ed62c41e7e9401a136b4300d274786d841b0a8b51e8cf87c6338d72267a290de42fad5883c1c08681c677c416b4e36697707ebabdfeaf8c86edcbfcba02318575aa5e1799e3d09a6d2dd4b3720a6e71494c7e0dc0429e6bdd576d44f9bedf1e4ffada9eb95a5de3c7a605d79f57d5e326b0073f2cffb037d)
(pk 8 27 0x1364239854262f8014b6db0c6e48d6c6da18cd875b9d161dc01adb74ad3adf1ff28c2c730fd72e9aead18d0e3c875f0b323514db58ff460aa5075851b8b7add7a60f64b6f9cc23d756c26cb77c2f57d1e8597463314d79e2ffbee328817c4f0319cd73f919adb25dd3521a2d5d927901ac370804f2a2c56fa0db8cb532cad2bdbce315854f16e5f1d27f3246735d883ed6abfe2140a0dab59362588a65577a661c6abee305b5f8ceeb27cdc7e37d9a31b240e0512cb32c0857e2052de1feaeaf95a323e3928f19d36abf6256b587fde52fdc8b571d6ccd1bb721b8571abeb11328d395e23f0a8b8d8d6558bbfaeafb2c6fafc942f16a1918c0e6b0fbd)))))))
(br 138
(pk 0 0 0x0)
(br 105
(pk 9 24 0x6381f960ad88dd5819962467239f57e597b8fd3657841aad6196bbf43d23929ae933589908901cd616c139f27f6a559b581f18bbb1d927d0a0578428d60e0fb39a425eba1d626b848cff130fca656ad4806c0cd71166281cafdcc999e8d00b58fe5c9f0de6bcfbe9962a17c4b24d6429ba730807dd86a97b1c15890f3be7c02575f9e2b137cea2b4e931be4b15b497efa04619f07be2338bec11e89760653806c0c8526ca2b59239b8d4c7a62a9329f5ccbdc4265ca7079f81e9709581928be471ed9cef7b197679b01cfa2631ece14e9ae1be247f107bee8acb82816a87b4b1eedf25f3c3ad505af1faa7ae474d8cf84aabd252e46308d2278b283ece1935e9d46f228d7a1d5ab1092bd4f5465d3b09eddd23b3cc545b78af4d57e21791e630981177a740669ece3ab109816acf84703af5e5fe11b576cd5f3ac268f48ac5279259cc7f72ed9e3a12eea1c8ec2e30f3ba797bbb3c5f7b91c94a7422a71)
(br 108
(br 121
(pk 8 24 0x51c20ac57498fbe6e3690bae17afc7d1908cbf5cabe1ae79ec857598aaf92809b3fa37c5a9727b2eebf0cd5045e62b0c85e62bc5970454ef77158f5a415e9208497763d2f4d57e48a38df659d014a7c9af3ac9474e2538eaa8f397d23f718ad858b23b247a630e8386fb4996fad63cc5637cf4054f565f5d229dd3696cbbbbe3d35e93495c6b47157cfdce33f3cc28771c4a0291a5d1ecf77d46737f9e53ba44239d3db585f7eaf9ae7d71c98223d5c874644791ce9eddf39a4dfe79054ee19489c491c945)
(pk 9 27 0x6931809820a753c85ef1424b8b1d3ba4526ff450cb255e48fc4f71dfd93cc7d0a9bd3c6c902ca815d57a07755c94c74af2291cdf25d72648df4f956bdc65de6d0bbd70ce398f6243479713157aff519cc2f49965220a19579224736d4d8dc37176b98625ac95e05975ccad657e49df63f12b0c618d92efa28a896d2c5bf47e64c79ffe9fa6fcf97743a54dcfd1131c544b639599231ff4fd0e155cb281dd79f0a637c82ca2b11b5624f93fe6ddc7ecfb28ada6770dc37df4829b15baaed61f48adbfae151735e62abe192c5ae5c35dd643c8bc15125cf98a3ddeabe19555795f8f261933e3161cc69120abc94b949ac4af19388d67ed4c6fb2ac58ea1a5cdf88a5e94375d44fd3192c5f3f2aca9f5b2a99922238a4df1650aac4822b9b44da3bd2d534b8546e87aebf4885e4b855ad947348e492232d3e61d68a19555fc986f5e0aaa9c7dc64bbc299b9bba7705b4b9044b2b4a85a71534b9f44bfc522746e7c78c3a049b52f6e936e586e1be968347a6b016523b27cc97114db1c46bbc246e9f6391d927d4a84429852b5fb655b0ae1))
(br 115
(pk 7 24 0x1c40375c951e93dcf99df9186f9f1e46ce288594e887f4329f9c31e4f1970aea663e582b4b8defd2ec363be6dbe91b2d1adc48db1b5eeedbeeeab4e292ef2cb212181a85ac555231e8defd0de13d804567b48d0b15bebb79554bbf5974fa48e37)
(br 170
(pk 7 27 0xe95445bf752d5dab55129e1ccdcb6355b6558abd5a1df89e637f192211a288b45206a1acab3abe9c379b29d2d5a3d7c5b7dddfd1f1a70dc034ac6f4557ab4dd17e7437df14ff16cd62870384d351e8eacf7a399edfe916b74573140e11ab55ed79700e1009be7ea1581e909)
(br 102
(pk 9 28 0x374b37374b0a6ad66f190b1cddd434eebebfd92ca471f73f5c6f0adc64e15a43c680a6d50d7fb25959bae56c7bd0dafc127c6a95a560db5e447d8713956c42b6bb2b1d2e7b7931f66321f5f1e3af1f8371b2abacab5e38a8c0a6afaa326ee065a58d376df06d958d77bc57a6c35ab56c814dde6e6efae3bc6da4971c573e1c5faff4ba8db9252ec94c5624133686e9286f3719de9b1aff4da388afcfe20498f5e8f373e93753c97bd38bb1e26914f4bcb2129f4b12d144722f78bb4db5b0dff563f145b3e2ddcb74de4bae4253be86ce829b34672eeaf06cf3d74ee7993e39e7c631b557a3aa71929de6eb11c9f0ca5c96d2ad1d7d1e63775c7116a434e37d6c1eb491fccfcf3c91369128bf364929cdffae15a57dca2713249f3b5a6964865e49f79836969ab34672eef71c496a8aafa857e8b6703eeb98acf4d8497467aa4b1dadb1c5637235de970f426b036919d316df31436adfc5eec943e1)
(pk 9 34 0xb125aaab5fa13e5dfc44f9b97725fea5e9cf32b29c6c2bef837ebd88569707e33cf1c78b8c0e1bca18c4c190ddf96231cd46d69d35581bbd22d6eb294ffaad8ad6274719593957dcf7652aa3bbe07b3871c90ef7bd51bb5d63c684630d9bb8774b69b1f69e7d0ec73cbbef323863ee8366eb125bbf0dfdcf72b3cd552dbbe1952f3775f8f5efc66e66a13f4e9abba4b3aefbdcf23dd2ddd7ff985eaf9bc3eaaa6d8ea3067cc74b6afd357bd3928becf1e52c7b961d06c6fae0dd52386215a59e3de1f75cae098ad087d4d6a98e560e047e79211e6379a9c05c6010357e9ad53d9cd5f3cb1c2f568f63212c37d354e435b9248ff9932618cf7aa9a85e7945b78af4d26cf56d12538a2812eab5ece3d4339a1cbabf7fa6a011964ac46e8a6f82fcb90abd7ad5cf2aacb7e86d0ec758b24746f84f09ae539de1b433a7bf18ae6f1c7e7d5712ea9978e034009bbdd927a948b0cd39b947f986f40c94f37b1bbeb536d25b6ffeb3ddf0c5fe071f7ba511d0159cf103bba119b6b3ce6ff56abe193155e2bcb89c6f90b09fe9))))))))
(br 153
(br 155
(br 166
(pk 8 20 0xbfb3b6436376501bfcfb3b2d8ecd4aab7b28dedcac48f6e262157a836e4ffc7a73be223dd15087f891eaa6117753e9b0bf124d9e830c74b65bd39b5d1efe0db95adb32f1d22dbeab4e7e927b9eff93bc36f73be8a2a24936aff73fcba7a6c5933cbcc24f76ae127922ee493aa7baaa531db6ab0610893e52536cb07ace91e7d3c56893574383ebdfeaa7f929564e0c48d292d5b3600a4a0c5fcf3e21161bf1f6c498b656a0c83dbf14259dfd321caf0f556d82bfde2fb93e7936736f89b75e9166e48f8c8b8cf2d5d365d6cc9b4bb92c41ef905b77f)
(br 162
(pk 7 24 0x927957ceb19dde4fd3c8a21023933dcc45efb66af32c18a5cd94fff16336f0431315fe758928e9f0aa4db31b15b36468541eef11f6fe2d914be6dfedc69c496d96f36791cabed9ab4cfff2b81eb381ddf0dc8804ad4524e9e25e388f9612f3dceb7c6b7bfdde56bf9f1af6ca9d226787b6c499e451154ff165bbe0757db33ac45f7dc8e6fff3)
(br 85
(pk 7 21 0x3febc3759cf17c8a6e5e9c98ae2c8929a596517d262f7784ca6d3c1e75cf6d8f4b21273ffca7bf8eee934d9820a25b306390b29bcf8f19d223fcdbc39ea68124d2d808c47f7cb66dcbaa7)
(pk 9 29 0xc75b8fe848adcbfc43c6a5ebf28ec80574a5f4e108529f3667c8b125ea4cf455c8b6bd239e2dbe833f887cb719fdb31ca4a97a634e3de9ac512a4f7114f4ee0692c777c09e59e3d045d35294d9b028d94f16d8467314434a7f043fc99631fe9e98a899e0681c7a9243844ff363977e46256e4eb1398abd4db094edb472752c91c671e8920ffc9b1540d497c98a12efbfe3ccf3e5fc7aff4d98a33a0ddf65db974a710fab9670f28bcd1eb8c0e56f7929f9e9265ff8f385df7c68ebc32fdcea628f506b3a7ceeec2ff77ebdf122c894f01718a78bd2706ef97bf104c7ac42af15e98ae58a4a44af5d20e9dee4555ad1c6bf24e0c42b3853e6ddf1cf77848f28a9120d745d00e7c5b1634948bfe62a72dcba10d31545e08e4251e53d9c7a2694f5e730c5ff366795b4f26d7112574248aaa9119cc57ffb8262ba94084be2a991c25e3d1ca44e6ff317c504da4d7fbb8d62131e95eeeeff78253f571240815f26f38fc529cbe7be79f24ec27fc1addf1228499b31fe5fa453ebbc8e3d4181e4541dbd9e8f6c59ca3a729ffe49db4c555b9f3))))
(br 184
(pk 5 25 0x29a31217c56778291a7c7a15503208ce9e37778854fa77fac67b19c04833a9133e4d465d)
(br 167
(br 121
(pk 6 17 0xdba231d354639ff8cba6bd817294e1da78ee534ae0ea3f74a79fe732320d4e4541b6e1ef2ddd209ef4ff21ce90e74d4a1ec3db6e36951829ba256d8e9bdaec3d8f)
(pk 9 27 0x1bb6d8d56d8e5f9e8951c4e8712fe74a54f9c2150dd2cc6832ab9bb972a5e2e7e585dd6c8a217a5a55de392f9227cdba394bd37f10c61d833985ec90cb6d222a18ffc3c25b48dcab3e8a155f8d8419ebbd535eb72c2c7d25b80688f42f0967a028aeefc86e2a47b1005b20dd7e3d42c974a2b36dddd14408a91fdc1ee977e9f0f234bb56d3513b6436cd615881ff1411f4c725b6ce63d69f9132dc2618c6c2f4fb348ef75f9f5fed2efca5514d36daa63016691dee12ffa794f7baddb27d58b35536e54622b99f1f92dc0bbcb71d6da8d0b5139ca87b8e1421eaa7d4f4881f6edc4c637b34c717ac4f92c4e8d9069231cedf963b9057b9239255db23cf176d06320d9b74fff3e20a197b92ca798d6eca8e1cf6d928f06ce9358354d4634d56e27525094ee24e58072426836ae7ebdfe4c6208dc74fad37e1d64b6c3265df9046e8ea9612ada1d6f8e63bbf3431a39a7fd14f97b83c9685ac5b6021969657f8ad3832e9dedfe126320be48e1365053fd54f7db1ef2db91942c1505733dd2a8c2fe3))
(pk 8 32 0x1067436f4d5f4f89c92b18e4f6093da2a4c167926c7742dee62aaab5b97f8b171b29257e617f2285472b1c188ea688f2308b0ee9fa79065a897488b670dc3bb4f4b71b2b4afce9b71215b9143bdf471366c4753c3bace418e8dcaeb21244d4f229988a839e1bcce2dd15a4fe18aa9ef4f58cf626a4dfe597312c8aad39bfc41a4d2d94937f19bdc6e244b1164196a7b31cae41ac87719d524dd1946939111c4de3e15fac4f9334d53e53d085447e31254bc75354fa2824e3a389a935bfbed86595d2bfcf6b71fe8c3ba4c963bde33cccfe044a1d05a4d45fe54ae82409a7ac6414a7fa7))))
(br 121
(br 152
(pk 8 25 0x493ff6ccb07e607812ae2caaf9cf0dffd12ee4ffe320dd493ad1254f67d79fe37deef9d73fc7fc9f995895f36b1e6e7f2f3399650b013aa491ceee3aeb4662b1c9b7fe25ade7d678d60e5380d79ff274635a0d459e0783aa86b3abf43d5e9b5684ffc22ca422b0d8feaaa349e919df89b4d4c7c86fd8ed74f9e7957a836e554e83b8f702d72e0780f05ffb28eb3d361838ff2fd14e97f735bf93b9f9ee6c838fd95fa954729e7a7b899263a6795a6dfa47453726b6d8f48a271d5ea0d773ddae6b7cbcc047e3d67f1955f2ca840f25c1e0e42f3bf1077e6b1ba39216579e6892457c9657aca6b28f18d8ca7a455fa9e3f0f4e41e7f669989)
(br 155
(pk 9 30 0x2bc4a0a550f7194f3f9d36cdb89823f55471fc9b84abb6195385553fbd3c05228304cd6a9584c5608751b2edb67f48bc84b4f47259067a5512a1078533c978fe48a0c96f4e6be1390169ca20a37c96dca7f932433e0803ae1bf234d51675f31eeb74531a59055ec70509fbe5c86205c28371b34d7718d804140b6eaf0ddf84d7aca63fc955847d4b422dc2bdd94e31be1e7e3e42934077c9f426fe1af45b7232554bfe4869e3c23a44845a9d4e6ad3155eeb4d81eef09fc8af0fca3de9d06cd23ed9f3c65bbcc28a7f97f3cd141cdb862a737e8ca79ee4b091774e3387a8b2ca8d5f6130d79e7c6ad3140f832886b895bfb9043cf2effc825fc332e23992ea6084db93c14784d5b0acd18a53fdf1d2e029f33c79854b4502e511d088fc61869e1bf756c5de383723259f4ee8528e532c3c13e3d2f77cc7f302460eb92496624a863b9256dd4bddf259f5e6adecfc81e7bd3df24216af9492384c8abf36f28f3db3155aaabd41abeddb7cf7cb157dd8fb93eb8e9c09fbac0d9ab71b3ef94cb3e7bae4a75b878078c7dbf1b2c71384b705b2df6a97a99928355077f93)
(br 165
(pk 6 27 0x1d8353fb81e72d941aefb343f45775f20ef6365288af481f22e3d708a636b478bb9311544d7c769730affcf4c17e6fd314d7b030c55f)
(br 167
(br 123
(pk 8 25 0x2fc7bff471ba0241235b90dd3f1d18fee2f89ddf0384cfabfb77c9efa4238968dff0eedc4f14fbe56e3f69010a35ad34f725a469b477501ffe45ad8e997e963f691d1bab70102fce11b7c3cf4ff6da0daea29726c961238ff4b2b9b68773aa6ce99cc7a6b5b8e95856a732c3cef476398e14aa7bff0c9479b5eeeefa7db7d6ea71b0fc1c51cb7f9ba63d6c6b1d554d56effc27ba9db90982fc996453d1232decc67f9d35b8f5f24709a304b31f741a8b01a2d47bd1754b6ee977098eb720a07958f463690ae6cfabb)
(pk 9 26 0x128bf36d3ffbbd0613473a65c8935db1d94dd18c0eef82b954511eb677427c63e9be6958c729b23595c66b1be15decea3a96451be07d2378e9d4d38e01ef27eb6953db6f36d0eecae38f09c8ae3413dc6f91db8976bf12f1b2a8cf4471ecff25a715cda022405c7657b8adc78409a722b8cbb65159fb2c259ec9515842b1f8ea0d8406d36d8f3a8052bcda30eeef17d2625a084d2a12cb6553db802a5ff9dfee8e9f4d808a9a5e918cd70137c7fa4d2e0cd9e324f6f24dff963e97646b1cf14a8fcac779be31d6ca6bfd1e934b61c97c9536052b7528c246f9d26ce6418acf120a54f5ad46eab6d25f85b726c0a052bd2736585d814ac75b9069cdc43d1fefa8ef6269e22d47b8f28f6f4985fa711cea7c4b029b3aafa48220850f407d25618cfcbf4f89b8e694f8bf6e8a1e1e9a48e7d32c0c987a31a588f46534fd362561b704a4fba49a46828ff9))
(pk 7 22 0x29c36038995483c2010721512fe9e24027204d3c05222b1c86c1226a7ff095a7dfb486d4ea2db91853d1f08ac268fef95e03d56da495e83b0306fa9e03fe47d81be81e7786cdf03c070b575ba91bbf464d4ad9637bbdfa3f077f97e24bf4715ceacd2fdf403d5e326d1bfdc7d11108aedc8f07d81a9e8a71a9c05222d5ab9041ea3f9)))))
(br 117
(br 152
(pk 8 23 0x56b09590d52b756e9741c99e4cf46bbcfe4a65b5857b91e99f46a5eee90d5ebd55ff6ba6f0b2ac4922c4279f7eef33d149bee856743173d772fd5f3f0e87876625687a74f8b346fc2fe4fb8d57721acf54bdb92fe7725ec8e3cf2524907621bb59e2ee976951d1b1dfca1377be245078fcddcbb588afe52be21357add4f079ac792b02d463a017181f854f2bd06579e41ee46b33804cf4a7769f2336e44790df9aff963fcb8ff4e612de0cc2d6d76e7fc48bf3a6b0ee102cdf)
(br 179
(br 165
(pk 5 12 0x5731891b9cc32548a93a758169304d81a62cf)
(br 177
(pk 7 25 0x359dfa274dc3b845b722df366284924bf7c422dab8ae62c198c943157d92190dc32a981cc5af26f6cbd0cc88131e9d5f9142be357cf962af5232557ac415b69124d51367a02c2b198856abfe7c87a147416718e6146307a9d6225ff8632b2ed0428d8d06ef20e44e864c557826b40f492548c3782cdf)
(pk 9 27 0x125550a9ea9abed2013719ef905489bce72ac55db24aedf77451606c0c10c8da4960456a78dcae29a84e6e36910962e35f865941e4149418aeafcf6ccc4022b8e8163757ee23e4873c0bf101f65b6453e57605930f4bb66b8f087adb2e40e2b9763a71c9df8eb55053c87416db50db10f405c9d13e2db57ef4dceb2287b540b2a0cdfac474725d8af367c57e1e33dcc967e30fc48a7c6c594721c8ae8d11abb71afc43530e4e872b933c164afcb64acf939ac544571d3dde4e62a70dbff167b24f8f75229f1d03abf2914f14a996fcf90f2ed4e568f5532ee3a9a9e4f107b8c857e452b319852302c57258e7624209a5f2c708f4ad4e0f37c21aa0295e10c884165cff898f18ae93015397602ffc631767e9402f94199f266b3e66c0276c0c48553186f958564a3ddcb3431f19b9a2b130ff816930f47ff223428903d2c0360615ef)))
(pk 8 24 0x28ccd13ac4721e839be925cb08133aa791fa4479d53c06af7e27e8a5641d883cfe2281aa737ceea1007e26f2f73426a4b3b557aa76bee4452df255bb2e6c618fff2de4647946a337df02bbf4556c5fd6f19727f655881e95a286c7e15d8b0af5941d4e1b9bc22d89d2ad788339b8cf43c1bdfb34b25cab64b2dc266e0d6e132f2856752a0aeb5fca34f0ed79df56ec43a1ea7f88f8adf0813159e9ba9d311fc566f96f9ae3db1219708cbc2152b32dde1e77d89b89e917e215ec9f14126f49df1ea8a148a9d16fe404863f9b752315c03fecd4895cb88f1d2b01a91be9ae9b5541af59e45b03)))
(br 165
(br 209
(pk 7 24 0x14f0c6f96ae338e50612235830cf9191d2e94f7c8bcd7a6a8c86ff9334864d6f9011502c1af474a358e5db8db9cb4a94f31823f729e1e0460ba9974d28c794f12861b7a5afe8c988d43ff0c60bf31743cebb5748b5babf3151a1949a3c05979e1d41862896b7f2b20cf2122b6b79f5c7ae48dad9a5fcfe2c7fb03)
(br 109
(pk 9 30 0x53147abe4c633a8e975066b0ebf70ad9337a2454c40f319d4480f5cbb6b4e581e62c1598d63de1be3b2d94af6b92a630f03c2f7b2de998aada5496135bab595620a658786475066b988906e5b2bf4907e476dc731796fa063c5fca7de47bb5a4c5e51059db40b41b5c8d3c8485ffe03dac4b637b8d2a1b6b3dd0ee323425f1056532c3f5c12d7d981f7e01feee01d246a1612d5db7bc108dadcc77793433ddee890600ade6291305b9f7759f22edf20fef13fae743a38212f0e9979def95b4cb83054bb5d0d57d2560a9def7f9dc40f3dfe51a6e22bca1efae1eea7b91b4f34c33e24103424c61d0c64feb86def44f95b4f7124c7720371c03e8b5d5bd0b08dad06dc425261dd0e3c41a4521a8675e96e2750908c1e3a2f348c6ef05893830543fff312796d73bc4b71479ad6e3f053059a5d9ae133e797f)
(pk 8 40 0x219ad06ff6bac0cb039301a1182f358875fae83364654f0102f4f82a568b5d0fe2307fcf97c4fc7c5ad0cc663a29db6fc48056062a4318e3cb18e6913df5c26c6e5a1d6eab784dae14c25459713ca443108cb966914728ff89d69502071f9226b8ee07fb9e42a6ba29ccba48b5c1e6bfa63e9fb576b09319afb2366d77e3351e3191545ebe39aec71c9ae261803464ca20568815162f02f03ffe60be8ccf58182f12fe5618ff326193e75c19e335fe22bdaeb0393151f131bc9f31ecd3e2ba7c5af1605402736bd1107455ed618e3de9bb6863dc807815d9f1f81e51f386a3145fc891f10f7f2b218527c5ebf06383453c543cf35ec0c3674861931fcc6e3190e44f3b73dabef70d8fe756060b)))
(br 102
(pk 8 40 0x3e279f1be46fe66987650886f4662aaabc5784e3cbbab6b16508e2c7b9bb772580d131f325c33cde24384d94224bd6a7bada79a8c5323d0c96567984ceabfa79e7531d3e90c6bc796eed8374ff309547e482f30cb1ac901a7d43c598b8e79e6a7cd706f0e6c5be911cbcdb820b6abf1131f7dbe3ce9ebd1c905550db7ffcb180a1a0c955e194fb6faf4fbc74e7c5c67acf041a33c593f2478966bba9f6df53496ff15c6e8e816fe63b169b475f2f71babd9e8e79afcd2307e43b8ff467b6df0953cf3372e9c662976888ff32ba73168e3f95d9e87260db1fb3daead8ff95556cb7c96d2eebfc8e7d15ca3931d6df4fa103c8ed5d5e424de2f08246ea29f1127cc56d22baf41e3ac2ab6eb03)
(br 169
(br 109
(pk 9 39 0x3168b6733155f47a4cd6391fd82ad41b6c261b7c48ab1655be2cf23f72c5ff2d27c97ce3dbebf0f7f96df77e2da59a179b936dbecb15b34fe6e936758e53e6327c6e84913a579ee179ad5b2283d621356f17d8ea5ff2788e9ee390171afd26ef0bcdc013da0ddb53e139dd7e3a45cb1ff3437f886e56247e4c625fe0e9fdac36194fb16eda6f9fea7b8cf2319addb5a4046598fe475f40d9ffe4f6ffd5c62cdf3dc9137d8b326770dfa98c9f4db1effc567be38ea0e9e3bcdf179abbacfd53c24753941ab781e56b74997cc58e456377030ea6fa6c821908d1e12359d41811221e1358b6ceb63fc88af75ba490ee7cc8b667032ea3ce612ff35a0c4948eae6332734a6877398e5b60775d8cafd9a7cd8a0d26ffd262c46fc85ebf2576fe571f98ef7bf99655e1784915c6cb651be391b8e9a4c68e065ee0f479d67bedf9abe3a8318dc64237cfe0b)
(pk 8 26 0x20d1da4947a608cbf9c583cb25884e4c7ce2ceea3d3c7b1368e3d07d3c9a7785ef115be4cbe53edc35b5ddb45fc5a0d6ff129ffe7b82c61477c4e8ba419d210edfbdd6291964c15b816ff37c36e6d06d7013a6177de4aa39be136576d1ceb8060cba1902d1e936db284ac7e419cd2c439954514f0f116dc26caeda6ef9906d70cabedbe31c637fcc8b7ead3fb3d5e3fb4be239778ea1e48c188e010fade6d8e89786e53c475e4dbc622a9e61f8fc8727c4e8df6ae2ba1c1e83cf3c148cc620fcffddb5ac39b3f0b5c8a49578248a473a02fdc9f392bc6b09cff92bffd26011cbffcc5e561b))
(pk 9 27 0xa9f984aa2f9841f308a63379f3a9e73b9ac9f5c9e631cd4f3bf7ba1aa63f5fabc827b1d02d773127c31f9a7762cea6b7298786e242ec3de21bee479a2b1cacfd21aec323ff3317fa6b1ba8b67e96f849152bf7089e6963bc27dc4b0ec9952ad6c7bf9898c5fb8631a408dd0fdc33e6d6a6b52df297ada4b088fc18e6a561e16fd8fc98b0dc128a1b86ef77862698e7e1301bee2ecac01bef63f24d4456e15baed83c0b0caf5531fb1a034f7b71bad5c26ada1e2dafc119f66cd90ef73cc559b94228243d9a634aac56e2b0cb25316557b6c3193fa562ca2b4ab6d5f44c512b5a47e27c4b95b8169b0922b17fe1ad253612f8bf8bb6db6f39abd5a194d8164a935884d8b653a904222ffce97f19ee7f4fb8dfe9366b1d090e26d0af79dffa3aa5325ee79feac4dc3b069fc3c5de2c37be90874ac0cf9e39ee3741a79e2c836e0ecf8881e43f7398ea0c6f0586cdf76d))))))))
(br 153
(br 154
(br 161
(br 117
(pk 7 21 0x1ddadcab46734a5f3d1fc6170a8beefa9d4473a5679f6c2aa1e7925fe21db3db942d7a0f57c0b4784806b5ab9ce6a742c2243559201bda8a718e8fa1ee719d5a37b6584fe7aa29b48cb202ef8f4fad2379086c0e95f164ab59e5484f2994e6bf91)
(pk 9 40 0x4ba4f73f9092b663b77c827b8b1cbe532d7cf9763715349281056b6113e3841d7bd3ab6111e92db3ab0d83b0ede74e91aa3d08bdd2e4acaeff183b0175957cd1eca4af8839ee2a9df1a3d94373a671ffcd2e5cb1d235ba79314bb77c82cd1397592ad42dde13f11d928a4a91b86c223d7b9097c0083f1a5d8f7e798b765ce80a542482efb9c224a3d43bdc0b6494f5ebf1392fc60af695e4fbe2f4cc548ddf73b2e5dee12c91b80b8f2878b1aaa16cac91d48dfc522f92cf654956f2ef8ed36370d8f43de75929df14729c959a911f4dc0fe3551d86c7a47b39ee7c65d0b14952024abf3e845c6591e9c796ea02b965ced2771ab5ce91a3d36aa471e9086c67488eca9170541e8757afdc691bb46e05897a49739ac8f476aa424759f3c58c96ceddaa2d1e4a3a914b9b5a70ba545f7f4386d35638778536bf77ceaadb29044e264f89b23f6675be37af4c046cfcc521dcf8ff9f18f00bd9d29b9e1b879f1ef83a98cf8df44f3a42207df84928b89d83b3d9e5457e0f42cbaff2501d2cf1bdcc6e4242eef8774aa9c265c63c94363a87089ec16109d99d2e39e388f55d3eeaf8737b4ba5426875f8dec71d21ed1d7927545))
(br 184
(pk 6 23 0x1f62dfdc36b8a0fe5a475bfb1cfb0723d24e3333f5d498ed275237a5b19977daa897fdf10d6cab87109d314ba1755)
(br 176
(br 92
(pk 6 16 0x3f74821b7f9f72e9e62a7d259fd4e7ebbc4ef205bf63a7f23e93ea0d4e4b4fd58dbe8b7e7c8bbd5df)
(br 105
(pk 6 30 0x55a3a5d249058e0e7b5f8b7b3c527189add67488e74eaa15124869ed98cca78cfd4f701e9e15379ef2a71cf9c6494a84f6a38dfe5d73099c666a78be155bb6784f7a217)
(pk 9 32 0x31bde0101fd37bad1ed5de6e314d5b3c96aa830e60e7b2579b3cab38dbc6b69048326b575513e1f95117dea7b8aafc23fbd3c23f1809f6a223d3dea1215e739dee7d17c22f551693e71d8db387353fdc0506558992cfa11550aa5b7ab1ab385b29fb303eff524b521315c6f097ab7050da26971f708b8e9cf334d573a9c96b60954f56552964a8c727b67bfc97ee55d9c026064fee1dd9e4bf909b1ac296cc116f7af9ab69f0a9757eea53ce6754784bbc221555f7c67928de3ac9517c892ace4ba666953aceef85463fb938cedca300f56130aac675209a71d6dd5b63b56a2f8ccf64b67fcb0d7fbbe129cc2a4b1297d435440b135549b3f76f36a554a4a317d2dbbe1302cce03928a508e64b6e250999d5896365bdf884eb3cf7a442f9e71eff2822514ab6952afdc740b41b1cb2c9398f42aaa2bb3cf67573b8c27d41e8e6758d4db3eef3db1d2a71df904670db9dee153a84ae9ea4b19d3c4901f8ce65c8de69b77a956fd2a15471cfc616ec12c6fa3d4919d8e3aa1a7304fe49f153f6b7a4bf7ca7dc6415bd39c6ea95125c61cde58ff2f55f9ddd67f753fcd142dc4d7e8a3317)))
(br 123
(pk 6 20 0x13be2c7510dd3a41228786c274712413a4975b94b8e87dfbd417133f57f22697ce101eebee0ed1ef825e1f8fec23855fb273aa53de9cfd73)
(br 111
(pk 8 21 0x9c8a830bb9c96ada6ac2612af4bb407e709bdf8ced22ecd4496e1cd21e29a85f1cb957f60db6729ee7ef2db804452afdf4b3c1e5eecb2b98f72709a0c96ca25a391427abc706cd955e75349aa8e45a47447611b8ce46adcbe55d6ce73d371e99721c5c91ca12d6e5f4ab8d5b610f6485742dc6d2c9450265c7497f7f131cfdf777805942af05444d7c5cd7a367e2f7010965bbe1d673dcdc874b0dedccbe7a7)
(pk 9 31 0x75aaf19c73ec27bbd8e8de5c5b34d57e7891c5f5bb1d0eef82b9413b0b8d6f07f1045a5d94b887728cfbb4ea6cfd52d6ea314a168f08b5eb3db8ab787720a9aff7384fdeed3ed2a92209da8efdf182e15439040eb76156dceff09c2bde954f8bbc6a69c723aa0dde241027aa5fdc3c3dd50aadd56ca360132f8d6e1be525c5cd24d1071cfdf7c3691245951deb670be262ae7dda5c492d9bd5fa4725bbc699f28e563a1c3c4acbee1b04d7be3125d4147d74925dab765a3d2396ce71dfd39a4d269a7f8957c67be52ae16cf7315755da371bd23479577216ff52e21dc670786c2e4741afc3dd507bb52449952a81ecb00d6d45ace33bd9ea85cb81e926e6440f7d48ae5c78c7b217f14b8e4eb250941bb45fd3b98750736d10aa551b92fc5239f7b83deba5ce5c9a72d06078f4965c86cbbb36fc827ed39fa4d0b91edc49719b7efdd48339adf1c3a1b3a927be69c945))))))
(br 124
(br 152
(pk 9 38 0xf14cf0aa599e1ebf5bb9c8e678ba9fd37ea46f366aae8b65c987c520dedc69f3fce692679a7fc7207db9ec2ae378a04c2a5f44a7ca80292e3559cdce4e24a167301538e5e283dfe27cc3bb9210fe25ce9b19a8a97aacba094d8ccfe9233a5d520eee973e8ea167dc1e7bfeb42fd2466c24df98f454f1c1a5d2807890bbfd2f072641d7892bf67a9f1653890dcf7c83d4e47489fcfb013bba6aaf45b7a607cee75feaf98ae313d187dabc860d2a2dec73c83937f8cd46bf1b309233c92c18e42483ff053494899efb56f076adf2eabb1c724777b8d4e0f6ee1274be485233b906f63d8dabe0dd502ad68b7233569fd26afbd008e6c11bbdb348b1c7a59099f4eeaf3a1548c2ead3c9cd6ede98ae723bccfb45b71a5de983d5443cb93a9d4437bb1e6477748d8321162374f48a5dde6eeab0ba86844f9a73704cc1be76686fd27391efcbd3d34daad097ea60d8e62ac5fcb9349fc8429ab78decf2ae5c22a1a6eea70df9ab1e315e5d56849c6f291589260f720d8cda67c7fa29a61ddf090aa7dde494b86c2e69a78cc29cee53e54c724878363bbb19)
(br 155
(br 218
(pk 5 17 0x135ad39a978ce2baabbd4e9115b9e36ddbcd46d9a89f697)
(br 169
(pk 7 21 0x1dbff29f5ee72cd7a451e977f88fb624e59ddceb36d5ecd63b9c8e9109b14495a91062d97e2efe24abcf4db5797262b9d3545b53d7c24edabde0614dce9f639ddc1e62a2d88b26d4f639394e365373cfb)
(br 226
(pk 5 17 0x13bfd922dec262a455f0e6c93785d85fefe517981fe40154d68a90c896ecfb56f4db7297)
(pk 9 37 0x3d63a1cc731f329c75e43a88a52a7588fb6cd5584cdeefa7caf1b4a3fcc4c7cb29e91a9b9e48b999e4e30d7f8f08f274fbf098e4e68f43aa96405c69b1ba7c361ff6d9e14cf42e7088554d2eb2be5524ee246435559a32272ea3ffcff0c9287855d7a53d4916ef1eec1755f99f6c24dadd19c2e751c9e404eb15bebd3e056de3862751c8ce02293cb6675a49275a91177544bda9136ff85ce1bdb653d789156939b1b33ccf193d04d8e5d7d926e61276cfbf30af495ba9526d5d5f0916f1e9e4c55548c6722a4404e6ada22bd4e959e91dc832933effc9327eb5b79629d575eaa7367ab4c52280a44677fc7812364ab74f27da444a917f613ac0426450673d54b3bbbd02fbb9719e92ff4d432658b81e49ade2cb999f5e0785e5cafdc81fbb2c7be24dd66cb3f76472dd58abe3256a4b6c495e49d38542e75893622a43d57363e5966da91b2e78cfa78ba4c2ac777a5d56e71eb764e73819af0a1673fe4cf23badbb1b0f94205470bb345f22831af9ffb79eab0c9f3969753bc80f0baa4fb57b721b1e925bbd98ade0faf3148a249b7fe163c472468a4955b9d945bd5bdb3f3c9))))
(br 161
(pk 9 32 0x2b5fb15d4554cfd3778f70855c69191cf2170ea5c482be6090db9984de614a7b4795aab9e4553864479bc365af9b485c2a47498c9e6043af34515cfeef24c25cc2977705dee4493fdb661da23dbfea80529e41bcf216fb002effd8cf0b48849ecb22b9e59f84730f3aef42ba44676e4f611e91bd2d424317f8e6672e92c8f3329e2d9f662cdbbecb32bca4c01a36a6a2d9d6d2a2ad3ecbacb61a85bbeff3152633a46465e9d0b86433cf2f4a4730f4b80d78e732f8c29dba7963b346e87559098a5919ac5547a4701f5eaaff31cae47c89e5564745b79852bc5d94364e7ec041e918be79679d6ab3f6afd2693d0933373b1d4d05977f0a9648e17778141e85af5e9d392619c2c2ea723b9c674529d8a7eccb73ff2bcae65eccaf2bcc577de9ac41e3212d99f6f656f8f3f7e7920297392d9b0a9ca939a5cf62de1be451edc817915ba736cc4e22d3e568db8cad62877c5255513)
(pk 9 27 0x67bfd259e9f23b2829233d0b54b1a5b54502154b8934f7183d71c8b3d8e02327f8068d389fa7a5c5cde1ed6f1d7e9aa9f62fe8996c7a5e7da8c5fd2f48d7a75e7849cf7919e9ab1c6f0ad2f4883c23dfac5941f96e7538c832cf559dca5f5bccf1d677d3297b3f8ca319ca2f4ce8559e1eb3f8d6fff067f99e92d9a161378aa6975ceab5ba3bbc89fe9ba32adcc5499cb8938ba259d246774b8769d16c9b1909ea8335653db9f72a33eab6596caa319cf6e715d4ea791e7bff1b09291a9c67db08b3994f19011fe4f062488edd13a97bf525c86c9254b9d2ea7016e2ab7933cf22411ca99efb08a4b0ab283cbb0b8ce7fc199f4f29f2a63d394bf3445cb32ae76c11c2edbee6ca32de67fa61273eb79ff1e24a9dec7f92f6d06adef4c93b3c9196abf912ff3a4260a9f0dbfdc67ca8d5bf9ccb1e93f6e2e7fc5d9763ab7b8c3d9b844ac2e7678379267fa62397d6e3ee5c7cde8b8ab7af4c3bd39fe2907a46db5116f7185e3c7caad97d34d53bafc042ea2aa7a61e47539d0ce4ffb))))
(br 109
(br 194
(br 137
(pk 4 8 0xc7bd3e465267dabd9202bf)
(br 155
(pk 8 27 0x5f81bc77e9ccc70f26d839b26eb5b7adccbf2aa63a0e894f378abff8f07706aacb4383d9483dbf302ee4d5c877fd3d6ef916f66aa956c46f3c8c879fcbff1c190fc9aa976ceb28b8756f48a627cc9bd50b569cc256eb1079b7e6253fd0550fb92bc5e59df23255bf4e40a12c3b1d6ef3f97aac68c0f4c44a0faf26ff596dcaa9b7e64b0c9fa7249e484d3cb7056e7ffdc4bc617156f2cb66ad12abfb27d96a2b66f572fe0ce67763cf257a3d2673019894616c24a375896c41931eacef0a12f419ee94ec1d8cff83bd5cb1edac4f3926cc33b932916ebe890e6ded4eb569cdfe8f4b6b1aa1fb3e4b08bc425964143bd42f41a6d0a8795e568ed63dbe37f)
(pk 9 33 0x4a3df1ff4c74571afc2fe5923179bb9963269874aab7bb46dfb92ac6c93774aab7fcb2822e3e94abbc0a19499cd0e1553c8a2b9d83392e35bb2a394fb1073058533baa7f8164742252acbec971b29d30c90ac5267311caeaa14d2ab7f527f7258e160f03c497ed2755580bd6312dfe3b3748534aa6d63419a9b6d6e0ce491ff23785ae532ea9f2673f6466cc726fe4f9db63458f6f29b62f7f83251a9ab1edaa878fb014a55ade12065ef73ee1d8678c650f78fb7564756f6e5220f26cdd626df18b7adc280402e3a3ed3b42fbac76ca7951be5b6aa14c160cf931c64ed72985edbe2b849287217ed878fed184d7eb1c942d3fcc53fccf36d855ea4c0b05fda420bf2b8c5c01757faf4f6ed19d3158f2c8edc56741b6ff99f394d3ea8f0c7fdf31d0d845ea63dfa81aaa1c835f91f2d5a4623ac967859b6570de3b655ea0cc55547b98045e651705e25265343b02b1ab785ad515c4d41a9e17bb424b2948466afa21b277460587632e36507ac50b7f)))
(br 174
(pk 7 28 0xfff308cfb6556abd227f52f0bfcdfe7dab55e4a7f653aeedfb3cc11fcd975bc6e89e6a3ea52fdc9bb126edd6426eccc1d66cc13eceb17b7212fd8dee60917b7fa0ef429bb8ae12a5e95659d6450bc5d6e845514c6f5b7c96af6d58e870bc8597b445b41c3cee253f7cd942063cdcdfe51a13b02e0b075405ed82f550cb28b5510f)
(br 169
(pk 7 19 0x18b1c91c662ba869d9e65bcd7b4c56483237069556f0ff8b9136e6c2f36c45bdb69250ddf8be1cdff8b425ff18fb07bb47247b3b288ec58be027b7a61b49928bcb382d926383b9107fa6c90bcc5d7cf4efc93ade7f1918a7f559d54f535ae0c5b250ccd82fff1cbb5c67b15ebfdcab6d92fec8317)
(br 184
(pk 8 33 0x19c973377b238aeed5bd9aab0bbd48491935f8330e325ece6f5974180f835badda53a8cc10e0f5bb2be4b9f79b486a57f88ef6ab357bf0b8bc0cb17eec50e792246e44a1fbb7aa44c50b8490ab6ff75b8c63c1b251e361cf2424363d71de526bf3acc571bfef49b6552f1bc33de86ee6cf213ee1b4a25428319d1329c832b75220f238b88ce8f3ecf3eea2bd7a8485cc5db040c7be4929d6bf6cc66e331e0cece338d7a0f26ae6af9f64294d93305b5fa1c720818ec33541cc3d552301090b908ed26d9b8c66ad42d1fbbed0dddebdc5bd541e7fe4b98cc2ef51cb8db7fb)
(pk 8 27 0x5531d96a7849576cfb054af9a8ab5bb7ec91d21b3f8ce0a6f47ab7a8ab4fb3b64cf319314f3058300d50e449b78b1fedef463c18bc65c1cb836e3213f829d883fd49d63392d16c164886d455a127d98a17a2dbd302d2eaa3b7b18b193577e9d9f653d6e474db34f2c7569f605a4d67134764bed091178cb766bcc72edaa1da1652fd94fb2109550bd8b040d63498087633b671816ad55090cc78cd769bb2dffd3155a1903fd34989ae33768554241035bfefdc079efb616d3e31577040c1bdd8bbd58caac2e396de37ab4c12384d621dfeb72b7089d4258b4502916868dc4ce7da4d5a62b16dde511cd9b6ff59a11c65ee2ba29b794271c3b5bbf6d99d4fecb2d9b6837ec7605bc8c584edbac75ade05f16a7b2a1612fda46dd9d410322a1c9)))))
(br 162
(pk 7 28 0xf90cec73aead1567d2c27cbecffca33d15f4f9d902bd43c3bbb1f6e0cff4fecc23d9fbc45e70b38ca7d9605abd29b41bd4ea4930fcb6ebcaf4277c3205476f7d2ade752daab65c4ea9124d7b64f322bd42ac76ecea0e3663d88859e8315f48beab05465b75e4166b2c8ec2f94d92426f50558bf9e74f3766608185d8b09)
(br 169
(br 152
(pk 8 21 0x33f083ceb5fa2d9e475bec673155f33f6c32af7fbb445b0f691042976b3e5d7e93535fecb71bf88ac5db9a41e6e38ca58b5bac4fec74210e5fc8c7cb5ba9e8e3fd15c61b09a9e02292e9ed96f4cfbf3f71ee6926a29d308b9efa59cef5dac5ea1e11d172c34a2fb86edc4773bb4c7a7967e453fd58b03ecf3e29ead1d5d49bfdf215d1ccb42b73ea55fcf52ceff9422bfc0b76b646757aa7a4b2957a9fc8f56229eb62f907999bc66c719c47b3aa6596507bbc85ce03ecfee1bc8efe7b810de33af1388e3619d8dfa4816afe9b5ceb76558df9149ddfec6b2ac5e28ce7f5b87be53571a5d4f17)
(br 155
(pk 8 28 0x494983a788efeca75b6f56ffbd5ce53dff313fd74939b4b8bf7f67db84dab20f2cb73d3bf6705c5d830f1d7e9906f4c77847f3f43fdc67856c8b7b5736d02c19ef94eaf4d853148cb224d8887bd2e5784d26834bbaddf1243f8ca788421cfa7ffb2d56b3bddc6361e80bfe75ab5314da9e96ddf71dfa28019b25353ddfee59239747a6cbf952e741adfe42febcb547b3dfe48eae73bc82eea5df635e2acead2fd15c6d990784490f3ede99d75bc579b726ef8ba32ca92595347f59cec7d0f01678a7bfbd31dc5b3d72cb17abbedc23bf90ff9ef2e7c9f3ef567cbd34502de766dd3c1fef844949b2975b2f35b91449ff2133cbbea56fab83c7)
(br 176
(pk 9 23 0x29e7caafdc4709b56cb2ad97f3673de7cab3f86c6f13e102c38f7e759df28a7f8f4477f4b8dd96ed43c19cef9b109c8b6e58cb6ef804ba3f915c6477ba4d5f9b11fb4b123f8201fe6acb73f97556327180c18362e7b926bc23cdb0809f466ab57bc518b5be830a71915361757dde02b755ff8ea29e5245330a7fc7d268623fe59dff90ccafa7fa9df19db807df3d08fe270df622c524959e27330cc0d124ff3b84f6ef4cff1b0cf096254dfdde9ddb6270df1985b7df0661c5bff9ebdacf4502f62e7238679e7e8cdfd0e58e3984497fff08eff267aa28bb2f4f0f58eed09d1d2d957fac2cb7194fe7f3309fc67fb1677f71fbdf93ef758b8c03f1acefe1b61051e8e4b71172f3cb3b3cdccf12f15bda22e79988a65ede3a0a3d6794f7f59d2eb7ff0cce34731467fd83322a11cace2e91415675b89266b1f59b38c8ab12ed2eef59dceb7f931d96ff53c47a9bd33d585f3ee23f1f99ee1bc9896fe7ee5d57d140a4e4de154d5e05472cffe0f4291d536157f19da66971ce0cb3bface1932f1bc05df0bfab9d64c61d3e23bf86f3313b0b6f832f98f1be55e5243abc8a9422a206b38cc06d25393dc39f5fdd5e9)
(pk 8 24 0x3db8c52dbcea5b87a9e2fbacd2782ab0c54d75a9e92916023ce50c8ed066ad2516d963cb7cf3c0c27758b8ce59c8a2accf7ef94a85f03efd4f1bdd42fc8c24dfacfe29feeee55cee489254fed14fbf59cffab357f919e0ced59c939e4182a9e2e48a0cf233b663923ed010bbec451160c6c05535eae7239ebb5620f45b6578acf2476ce8f903c9c3153fb516cedf154d2e9065bf68e7fc043624ab78ceccbf36e0c52116f91e73c5bd36adf84ed0b53adf2d99d3efd3))))
(br 155
(pk 0 0 0x0)
(br 174
(br 99
(pk 9 33 0x2a6239544b3ed435ceb3adc266ee152ecf48fe63358b2c182b3e7f0ccec2ea7759dfe7ea772eec6afdfeb38cef54fa46afcdb6330a16a9dc160961e9aa1c66154fbb4ff3bde8eb79a89165c84451eb2cfe13654fafc206fdb7622bcd9e37212779f32e9e83657c82814f4f777ce380b081ace015df09cfa2b1d0ef357b2c32cbbb37687040d4f1e8edfc3b052fe9e08181642ddaadf28e5591455fb3782f1945e1745e60a295336332105e638178168a7a4215653ecf3b1053ce43466f039b2a55b5a5bc0b22aed99d67d48b6df53404cb5d02c982f7b00a545579674707a8a331500e5ddde83ccf45ecf3ea45141595f5253c660beab74f31158e5a9d6b12a55a9279b76ca1033f48a735fb76f553dceb393e6642081d10f4019b02f1c10310c1bd5670a8cd2edd9d88ead4b65d65af445a2081b77fe096ff67afc8fe67d086855e9ab46e4232f53e45e3332d527d8206ddd53d302eeff6360bc7c8bdbb238362fa5ccec56ea45eaab6d8846614f30bdb63d63b2dea870ad3c1bdc13d353efc79eda1c2fa5e23b2d9c47081e1)
(pk 9 30 0x873087d8d9154f4da059cc923d33b17ab1d6e9a845dda8aadfea7b3ce60584d061417114774f1e8559596b747115ce75aa82b0a8fc84705058642065ea0d6e9f556f57cbf8660558a29d6588bd8e0bf286692b7558ece603e13d45416a9f0119db31965a55e29fc153561513ae9e58b082c188e103067e4de05017ab3d0b040ff601622d84b137bfd45556e84bc5711455e2aa47eea85e156eceb9dc2d4eb22be55e475155418207b911476b7040d22f54abf6f973abc8e8343b2f682e23b6dce6d97467d5ff73b1c649dc5e017aa9f6732dccf7763d5f9a4c223f42db81f94450be5c419bdfc84550d9e7fe428349769da04955ea2efb6cec79d3f0801a339e427373aad84140f7f5133028968358c314777bd41be72eb0aace6caa90cd561776fec0284dce66ca19bd5545b77894dcde66d91e8ec280ace22a382fdee708833a3958d098b14515c769109f7c0e8755208d88be2826c2ef7f1d73ba5c330fdd92275ace1712506e70881c67195549addfb578ccfe43b93f6103bf))
(pk 8 29 0x38dda3743b1d4f258e42f0818f37a1b4f8ae5d55a44f6cf177977b9673bbc65d865573e7903c545d83ee59aca870579c844fbc595c6fe0ca38eed5330738793afd959bc7967ba1cde1bd5615ef3ba362448ecb65ada1c1ec70ade81e0b83c7df0283c207bb27dee4777d4fc21fd9aa25d3d9094a1c5755854148e9b4992e9585b6aafdfa9ee0819ed55c60a8f49059df38e32152e9ddcb57fbb466e33ca8b3d558495bb3b0f2dc9bb9ddde0629178dd5bdfe75b57215125db9514acf040d1edb0583))))))))
(br 137
(br 109
(pk 8 31 0x251d228940bd2d9d06bd64cd9f5ceca0963fc87404fcfbd1b2405cea6cc405ee4197b3e5ac39d19ee0bfd97a17d104c788a423b1daa650cc3017c66bbddce4a753c8ed0d1efdf68f912b1af5444a927c9dbfc04f68f1ca9b2624fefba7d7e1331c2a1c1e14c6eab62b9fb2a8590f94371fd9ca36d8c997347308c24bb07d13dd281e3dfe76e1967655fa550d63fe6965e302acef9fd8567eb4a29df319367657e9ae2f71a8d79fa6bf184484d3ce9aa1cffc77ba8cd6519b8eabd95920fdd95469e37eb2f9bf6af0a695639726ecea59941ec7739ee6fea257f)
(br 105
(pk 5 16 0x96c1e496bb9c758e9ae91bebdee05b24f6d961)
(br 103
(pk 6 29 0xa05dd9bb9f45659f66b654ee743bfb02d9d7ea783c3b5551e31bd546e3b5ec722b2af51e7da0cd605bcd7e49ed38de7fe559eac5859ba4e342126de79ec8ef7)
(br 188
(pk 6 28 0x39bcd445f2580bba7d9c7264a1dcb89251ed9b6dfe4212f18c9f22f35bd5963f49d9a8f1ca1a6a8738c2bba935baf5ea17926bd4f59f4b3c0b)
(br 169
(pk 9 33 0x5ba9e15bdfe4324736fff1d578e34959f290d9ed67be486b1c87abd06c23b1d6b7f33fec474c256a7956324bc3df97ed76483ff66139c3f765f915670157be5e60f0a4c48e0595fb7ab7d6216b9e1c959363202ff60cd681ef3b721065e61417e529e74b3cbaacb3e489398dd1eb9d0d5beb723a0d3552f54c65cdbf6cf14e4a5b2c5e61e73f7427953cc6c84ad14bcc2f1d45b7a6ade526dfb8730d09f68c9cab23649d95fa421479ed81642178ee102f2d592130daad87be613bf91262f558161921588ac75e7fe7b91cf7058ad9a8310854b9e7928a21dde39ee4b85fdaca53f6d0e4b85e1eb10a7f60bedc3703abdae07f6d9c193b358ad7907ff8e98ec90cb6c3bfd8ac046eb743d595a6b248ad4f63ab7c5aadc7476b39e88ec955851960bc7e6157ef9459dd317dfb8e5d88ecb072979ebbe4db1f08dd56c6587fb36dfb234ddc04af2ac1cd67af7e311a6d81cd603ee72218caceaf0a65bbe4c53696c15978c043c297eec7e4ad58bcf7624836ff070933bf69db06768c72d41526fc2efef5f016ec02ed6b17f319731deef34beb96763e4a2e9)
(pk 9 34 0x2883cd656eed8edb0c9250e47159cc6ec901e73228ed632e39f1f9fee5c18cf8dc044b9b1db6f38cf35a7195b1d4f1af7a2f31d27485f79ba82f473cf6d92718c8e3d2ad6b8dcfb64864f6183e9bcd70cd27a79a4a77613480d0f7bb6dfacbca1bb35e5f4925b6c91351764589141ebf57924724702d85ee3763bf54fd214d73bedda883b769ad530c8e48e6f6530ba80d3c10c65e191bc60adb439b78e63ecd582ff55b8196ec8e946e7d925927308d1ef55b9a64d854f02d08ddcda1a443ba4d456ee9056cd063b09479d4927ef9afd2aed358acddcba2b6dfb61650c9d1378ebf6113b6daeca126b1530fed1ebf61d4764a3d96f70cb8de76707979c35ea0c7536d73ecef8c12ee18ea6c769358b992fb36d90906b3a49b7925895c918ed77490de71e3c8bc2983993cbe5a5443a6a1db896d739f44ecb248e7b95b9e816175e68fd232514d8f51e197b98f5eaf85ec958a540b8592e32cbabddd238eeadfab17b9252a751eec8084fc9c63d01213585e1908a4c75aeb759df25f85cf376f3499cdee8f67a1d62f55ba9e457b))))))
(br 131
(br 161
(pk 9 38 0x6ba455f3ec76ed02c576caab72692730535212c4e9ad92c246a4c6d227dab55f077ad928ec5f094bbbc570775fa176982c902c619f6348269070e2814992d536d425553ba4509ace9df788dc4980a55d576e4e97f531e8ddc67302db54c55476c9451534bff3376d032c7702d94f9640e86d297093a859e2e3488dd5b33ca877b87486fa7e2ee330f34ab75e1dc70330b78d9f6076398fa8a3ef5b957ab6d76535c3cd674969566816a816c2f771d9c3bf08842bb69ad225dcfa5f87b1d0e75fc42d969dc0545feaabf76d2fd14d6741e9702c5c0f03b3aff2566bf64b398d816aa20aa6aa2f8170d92ad9ac33939e2d912cd62fdf8dd5eef079988b227f9fa1dee31d2d7efe19be9be22bdddb58ec92fc2b089861023f48b2c267df386c6f39bfcaaef43b0815da9b3c9d67dff39c4c5f12c2e93865d39c3f5cff0b974fb5e38f0bf9c694d700879d32b9d09c72e07e485f7195cc2d27337c8bf1)
(pk 8 35 0x1673a6931bd5fb054306be35113a6acd617edb6ff578acfe171be15e55f8912d88943c0fc90c7a44daa70c3b3b260a66078df8f076f9654ad22976810577e9508addb79059a31b08be13144ed6cefcadb556cbb86ccc5fbb69d21998786bcbf265870d663f73d5a6c477fcace14697f079f906b118dde117a8e50e95091f83d3eafbddf20a868a0dbbe3f15bfd5f013c9d6333f9770630167a1ce862862707bb6abf7e437db5c5c7f6943058d6d2b3a4d9e3f3e86cafdfa3c042e7fe3972f51eb1a16a6abc04d6ff678eafd27540f2535e5d266bc58b13292cfc7423658ae7d0892bde20bfb27e4873e4329175f9f21e7cdb9f20ec5bd441c276c982b4cbb346ee71be453149242abf1))
(br 161
(br 117
(br 179
(br 174
(pk 9 31 0x17de9937f106c5e78a577784d946712e89146d4432a72e405f5b5bc312b565f3e7a7f13ac9b1dcad6d483b88b33caf7a515e936a2c2f0c6458ce8aba2d86f059fffb1e0bd4a88ac155be6dfe98b2eee189d5fe618b6a2ceb9110ab82ac40b15a9c497eca15055386d5bcfb45b9dc1baa77d84961b2c748dd561b8529c56ab611204da67c6e4177bbe455cad37fc46feb8130c494ea93f88b3454e0a14d1eff0948b56f06fd7452f45ef140b28bfdbea4093af5d7e058b508b48b7ed47725f82b28961b09bf69b4240b73d8aabd30df95170ad45d797009f64996f0ee058dc14ec1226fe237c27d5391522c16c2e37c3c913afb42b245915e98772156f2ae95ea467c9bcae719cbd15b48ff081e17fe2824d8a82f2e2e48b4e2c7945bdda5576113075aa7ea7514d482da85585a46c0781d22b696a6fca207ba9ddc1b2de21d778a33862dc82f0b00f6bfc22c26077a61248fc7be19de0607634ec53a282cc26576a1612911ff7c670b7fa614d54f88380e263b53b6b5a6376d)
(br 138
(pk 0 0 0x0)
(br 165
(pk 7 18 0x27afe59f450dea60f58a4c25b2e324e9d2bae2a625f148f713241c6bfc4ad1e0f1dada4b0febe3cee2933052a5dc25b3845b5533f7e9df80cc9eb8be9b55f1b8b8918af0afcd7ab0af5e5facbdb8aa6173184e0b)
(br 102
(pk 8 27 0x4fdee967abdb5538f67d44ad9394f9a25ec9ae76794ab2429b2ac44525ac4f3ce1d8934a10e75b9b46c06514abaa759cc57a4f29b4859e12bb95b2f749156216c1f8da77099e5470957460f23c608574b692ed8d1e3de549ae7e132bc29865de6e2bab58a543c7bb92394ceae995b9e34ffb264c79e715a266de59ab120df3eaf553ec6731479f4c1e1fb9bc50910e4b484e563c9b84ca9c2095591e6ffbf88091b65ab15b341e45098eefcbd172ab08ed460b)
(br 66
(pk 7 27 0x64d8f81af52a12ade3b192791dd8d6eb8c6af2f72abe0732697e16e42ee30270df8634538c7ec10cbb4bd2a7aeaf1d86546f8876c393263e33e60845534da5d97278bbc631b8a9f156c456d5df66a6ac684586f4bbd2a1f89abe271e94728549be3038633b3b57b7e7c466acb15e9e5f124f49d5c6ca3fa70edda0b)
(br 57
(pk 9 24 0x38db79d98de2abd92d75e95457eee75b6a52f30ac89c25354f84fe271d6c56f251431f69557a15aaa4d22de281c2708bc36fefe115115c62e26f25dad703964a22fca0c6bd549d6453ed923b2ade2e35138e4c576bff891eb885f131bc564a6a55ffaf5cc2ded27c60d78a59550bffb30eb85eade0b6bf54caaee30fdce2ef49642f6b96d54c6cc92776d8824423f078aea8a937c2e2585c060d12ca3cebb07e974587971a58edf4f04bbadf2aa50ec54039e0c67ebf0c9cd9547562a8c4a94daf404548b8a9a2d9e15055aba8b09b1dbc2adc50acdb9c310ed37e092caeea32e92b6b1f8827f8f78fa263aef4bbaacf8b1a3393f2d9770b8ac1e8a3eb9e5496d5fc61d6a9e544a92517c26377c5222af5d228aad648e627ca631c6cf25939f5ce9dc77c9eac2645bfdc8fa37c2642e722ac4eb7ed46d2614a0b)
(pk 8 24 0xada5b7c454aaa2a4c4517049580f9e151cff1ca73ca83ff8848adde1ee51d80e570a65eaaf182a2bd6cf8aa49df642b130ae4f0be275aab65377a549e5222b51bc53ed2a136e53e7bba4679153f1089f663037f1c93575f9d9928aed32985a7e2454aebd5894bb3f1db35626f857dd2ee2a5085c31bea8c6c98c167c66a0f4c6e7451f6ace7e30c74e25af4c35e457ed57922ab8e7d4637cadfc44e3604fc463539525e8be50af98de9d53a6f143bb3cf14bebd28b452f5fb33986ac7da7bf1dd77fe2bf57cbf3b30cee0b658cd53e150b97e4e557578575fd2f0aed7ed325141b92cfc6fb9c2f094891476936ca8c844e1de48546c7eefc76ed78ad758f181befaf522aa7784e360e9a9c73edaab615656c98c455fac69eb66d)))))))
(br 163
(pk 9 26 0xca3a0d83f1bb106fe212f3982fabab6790276a4e8cb1e72f54bcac77d1938b15148be275b784bdab97cdc85dbd78adc98a12737fa8c0badae5f856cbde36f9ff0fc42a5f8bb6aad98c1dcbb25f83b9691b346f755c4e79b1d277c073193ba11d7a43bfefd16a3acdedaa8d5b13b5dab8eb2a9d488c66586f0fc4914eec23785e488918cf8cfb6aad8241d2319ddfca0589812d6197ed26ef8d693478b5911ce635fac80688ad9431e91bd63c60d83aa2d23f158a46ff34beeb8cebf0ebd7015fa44676127245e57a211702d461406cea8dfe2d494c56d55b67bb409de47c8b9da7e2dc9be7c5dabd35a8c74633fc440cc6359d4db0b0d51ab61b9bedbc08147463d902eb879563719ccf7f9d7e205efc6708d7a93489d596d62d57f62759729f03835d89bda6f46f9082e1beab85dcbf4cb16965898278d1ddf9c6b2e4533a39ce8df636559a0d9af629fa31af8c6918d3a7e60d5212ab8c4c3bae3bbbbfce0ecf9bcaa29837ebbc93e3bda254e8b98c3a5fd4d62cd08a3c5ab5dfe565f9ce37518df6b3667c3ccd16316dad2648d1908562e0f7c66a1533bae14d2a33ac42e4212e726efd4614ed27cc60b45)
(br 171
(br 103
(pk 8 20 0x134525d9f7eee8118d5edb47a593f9d7c55b73b08c25f8147bb6828e95444593d2fd14d726d55c4c6eacaf4b84bfc7a4526f2ac5db415979a3772af2c9c7ef75db415df1d8ebbd962707ac5043abbe36adb720f3345a83d14df17e9bcb668dfa726d03abc76eda97739041d9b0e9d6155e14cb863070ae8fe71abcdd576fc431df89cdca5caae271f15796a97055f8eb1acb5647f39fddb748035b37c7fa79f0c60b)
(pk 9 29 0x8a374539fd08277e678db49a4d7428b366da0b569422a1ea9c3ce9dd2eddb48bce04f3f183ad72e57e68bf1ac7553cd8eddb6c4ca1e9dc7a03a6d14ea4627cb03b56c59aeea9cfd5d83c52ef26afee365329a7c4ee77d05164fb3e4ff3874ed3bbbe9509bb68fa147149c139b3b6d181c9f0f03cc6047acd02a052fc601dc5b26509bb689db23d71b29a080b5bd4d4571d9ac65e932a132f7df13a9b5936269e33488875fddb4bf0f1fcc63fb8d9a1597054244197e72c428138c4f08aa4dd1e3519a7e22b65189b9f4b34b6b2514d27a3ff784e16acd2373a42a3a04b22c9e9fddb41e13857eb65dee7188163e27fbbe84cbd2043d41559f10f25f8cf896f25c045bc2a3d697c4c62f4eb64f21291afdb97fbe231025a476d73ed3e743b2e2dbf29b24c17c515db4608f25bcf883d3e035e14970585a9fc168c02e705c5acb527585ed9dba2de9575e964e8174ef10e73a8e845fb6205de5fbf9843cdf))
(br 175
(pk 9 33 0x6513486d88842cd9760be583c7e1f9b996079bbe8d7a995bbe6951b197a378f0a9d0758f44c15656328b7d0ca40d5b13b72dbc2aed1880a1569dbc7e2b5b42c40b283cebb69362f315b90cbb401abaeaded5ddf51859e0c8cf23b0083f1eb49ff089f858565d777c6e8acb1ed04c1c5a8261efc5459fd94c6930434fb2c9a7e22c46d672436fcb69670a85cd936173d02b2958fb630a9d47d69b7984a36e8ad64bd17bbe6df967358c2a05919e476570758844ec46e2b164d7f13e2141b179d14bb41ed5cc53c8ece746588fa273ce937c0a36ff8b4a8b4f9e6b41e8f1d8df51e4abe075810785403466c7e745991ac637dd4131d0595bc2377c35c2fc465ebbbe4bbd718aeb55f15cea2c76e9466c7dd70df1247936b22e18c3c1758c2818cd9b8ac3d3e95bdf3ab5859d237325fb7856d6758365a936633a813a7c40b9d6b1daaabe0b263a97a7416012c41e0b363716a02cc67357e8cad49e4a292637af009e452931babd231dac669bf57c373180d9d07a40dc627088ec6e93022a4a6177ebb69cc0b97)
(br 191
(br 115
(pk 5 17 0x1e563621b3f9e425e1890fc4083a8f6b862436ec89a66dc6fd0074be2f16c994c1eff)
(pk 9 27 0x19645b452dd9f34a2cf857bb8484d94c4bff10ec815044b3ff74eb36e71db4074bc419c63fa694fcb9b79058222a4d8482126e76d2b25c267ee597e0a4b35836d79f45208acd26e067f448167d3f04c14d32f94454b87897d2053f2acf8d6567f25f57039daf23d01dd6120faf325cc051a5f67d35bb40abead02c7afd516dc6c402eda0e3ae441e03236b3eb9cd5f649d68a55ff824e6f12be02fd609d68c9b5f956a2c247a22afc4c6bb19b52051fb29b83ce946eb08a7bfe55af016db4ab97171141b123a07fa5fa8a075183c6e51d6d5ec24113cf85cdf0fd3600b251f637fa8d7e1d9b132c50bbae739cf526d2099b86fad93e1b3a8ee5186b4ac659d210d9d5b93ebf46f4f89cf21fc4c5c433530d6ddb4edaeb7f8655f220f06ca5fae0db1422cad2b9f6752afec75020975b242df00f76bc370952f3a259ae3b56930f4dc25e2b85326c095b7eb770de3d12e712c4e7ca5e17a6f3b3eeda7506dfb8f649e4b53255e093ab744e7933851a64c1b588ada41215264b012c93e094b099d4dbae339affe5ec8b23cb53ac37a306cc6898ded625f681bd719c22d1e6b4de4a286abee42e01696b7a6653309f9827e8d9a724f2edb2ff1))
(pk 9 32 0x1afe235a280b498a634881e4e18c6c6e864670ebb30b0c71eedb545f83d62f03098ce1942eaae55f648ebda18df1d77ec4deb8eafd9dbac3ac053e37ab597bebc1f826b2dbe455f7ed5e6bb6f4c536b389c2a629ad5e0f57c5ab2437db789c674dab615055aaeea6913025f84d5b1eedb847ec1171ff164a81974ea3b0a6ded6b461ba8d5aa9976af8458b528c7726e3cfe9189bf8abf2215930f8b4e12b8fc3f7f7e9261bed661910abb55f7a0ae04c6a354cf123d26b12118c4c8bfe08a31abff53695fc60f0ddeb615461d95c1341032164ddb4dc2aff3f9b8d8b29d69cfd8fd1e229bea7058b1ff98a9184aced205b57611f80abc0f2e5f8fd9f1bc9f1b71b2db786bbf49ab44546569b863da86fff945e480f8d450c7b2af6688a305fb3aefd9a9320cba543ccb9387b3508a632b0fcd37ee306df6cd1e89954f2276c8f4298ed92d74d526c355b15a3d46719e5b2adcbe138d5fde150c6d97f25f295b0a779141459d7305da93145cdc78b1c780a8cdc0aeb1ff5b9205fd8e2ba857b58142db32e36f37778d82bc22a0858c0cb6cbcc53641197a8b15dfe10616a2e8da4bf822edd4ff02370f185a62b247b355ec97edda2beab8670cbfd7eaf2daf27ff1ab))))))
(br 138
(pk 0 0 0x0)
(br 105
(br 165
(pk 8 26 0x2bf1d8b59c5f14bba63e92535fbd5854c7e72b526157583249d784879ee59dcc16366193ae7ce9a7098e6367ceb250a15b5637b25b33ab9d274ec23a153b156630a839fa5698c324a8735df8755e2f0c60f02d4e32cc6d7c63fe9ec40aef65d510c5fb76add3ecf26107b9f5c2ddc2c595c559e73cb5398238eac4997920a0a95830dcbb759e4155b35c604b21354ce6609ec3de96de7d2532c9cc6eb34265db1660906460a3dd3c987b919e231a9d7f0e1042a524aa73bf132b3cf6058fc56116bb2526b14f9f1bf0517)
(br 109
(pk 9 27 0x14bf5d3e37e3be26b166abbb562c5f1ffdbe1effb5633b8cd6f8aaae45fe3be2aa630df5318ebfab65a7cdaf19ac6bca01dbe6b58721774ee9beb107aa6ea0775706b8c7bb2965dd35b8d7f5635fc5620ffd1ccdf3e274f89fb566f18dec659d2f93ebd1d7d1f1caf7359045fc91ec9afc4963dd9c84faaf718e80c99eee3e71ee4febbf6191d84eadb7d365dcb2c6bbc5f0118ead3e0b82aaf0e0c735bd3ddac7c72c99ef55dd21df41eb11d3defcbfe73e3c7a47c448c679cc1399f1797eb2af4f8cd93675ec82423982c544b632fee38de5a925b91631d59ad62a983c55a1d8d5884cfc76a97e84f71787431d5fc43aaa31bdcb50dd3eec9f1e32ceff2e20b0eb2be22a21b45ecaf8849c77fce1fe7e3b3acaae73ab0b5a2cfab39adf1210785725285173e9dc5f0165b6f8555a7d5e9fe1562f8b8c97aeee8f71e72abe870fe979755bd7e3398aa30bcfa438e71fc41e37d79ae241ffb98e63649f42ae3589d992ab7baf46425b74fd3b2bc7614d779090a9af364fae6a9547655ab43b58ffc73e9821bfe2120b278b)
(pk 9 29 0x6b27df14d5b2f60bdf9fe631adcc38f2dec0b3048d62c6f85e8c1502de4dc8e6ea321edad26755486f90952731ef4c781e18c1df149dba01f2d7e0b75a65358a9bf65b081c8eda9d1fee6170c431aa4f8ac9ed8e7e8a9e479d2775ee6b37d3f858b0c8fc2339955d55fa42b14abdc6371ab473ab691edac2fae7185d3e591ad53260dfe7a312d3ecac2d2d742ce8131cea1bea3ad0b8161beaae318ea4c4873ab718165dd4482932fc7e18f8d464149813df1db51d0bac42a7655b8c37f74b75acaa153b094a14bdda92e51fe21d88409572d206d948a97a4d3635d64e74b3664cad6b17785531acb5164ce65b77129c8fc78da4173577e17b34faa98b56b816026f0758f7225dbb6ffe207658ec7ec68b5013ac911cb97a6e703b5c16ad5cf29b8da497bb4ea52d846d15b082d955d9794079f21e6a38d65fe059774d8ce25ec8fbae2de9323a97b246f51ed4596551a97b9d269b37766a44bbb0fb8ebb39ee3190b2f1c47b11307d1e84fe29119d624b472eed949896124237abd959a193ef197b7e9f1d89bd70bb1a4adc14f8aebf1db09d02dce0c9cd7a37b8c7ea20b7677b85)))
(br 108
(br 121
(pk 7 20 0x697eb2dec6bff038df3f7249dd2d2aef94ea373a527f287da71dbf154fc62e9e7cc60674fb9a49ca729c27fc6f8bccf0fcc6653a18fccaf5dc5f0e8c65dec8338e953ce9c94bfc59ee2f016e72e0ad7f2ea3c23b4ed7d2298abd7e88a9b6b56c8faa5c4c6197ed5e9105e3)
(br 113
(pk 8 22 0x71916c77e3def14f8fa6bd6b8cbab5799d6afbfef02db22b7c5ce6323ec6d755cf8fe86379abeb173972a5e6b5fb174e3e23ddfffb9cbfb17e81a0645f578a787b993358a59efd18cd9286d3b3d22179944be715fc7ccf8a7cb90bc32b13a6537031937edf153a55e2bd30c9ac76fc6bc98238f35e2c2705cb9f1138af3efc54f2e3ae55229fc92fd4e74e8cfd0112786bd7b011d3be6a4a959fb4e2e6fd626f9468a5385)
(br 109
(pk 8 20 0x193dc5eaf4d8e6949ff89f12bfdf9c7d4fb1f48bbab7be354d26326dca3ccb94afc42f653a0bc320b26dde703589bb80b319f8b2d29a95ffa3f1168caf971d3f4c60b99ac79fa413f15a5536fc4d297179b82f1220bdd69bf7f34b6af065f487bd7c4f8e521e6a4fe926d3f1af3e874db48fcecee64bf40b52f18d942f1fb9c44fa5b47ea9a55aeba19ccf69b094d47b649bb705ce6eeb14a851e7eee715ac4741975653ebe23f43b58916b1fb531b8e8c63f452086e96b124d362f65bf)
(pk 9 25 0xf301baeeebbcfabd557f8beb748e3d2a46e03f125c4993bcc2749eb817dc31b5f18320b2cbbac7d22ca18924c6377a28a2d248b8f79fc4aae7516f35905353a7990dd452cf0e896de4ab4ff964058562413c4df25df16179014872ec99f2eeeeb1c748a2277818cbeef972a536f1e584307d231a11229778f7fb08563cda8cf70aff786122a32791bd32ef4f1af592c20ef5debd6287651fb1aa5e9ae96b12dba1ec65bebcc0b976c9147b1212cddd154bcb2efa1abeff8cc600b3190fce5db7a8d0432c9d2daf4bb6b9de5781e5cb2866324e8d6265e1e3774bd124b4ad6c2a64f2eef4d4069145432c5748c6a3c7057af556caf585ee414318de46b61650c9d048507b79e5b16472c904a9097de4154e193809279725cf7de042796c1ef79650c8261b8bc232e5cf77e4baf55432f32ca1bc82bbdcd4978f38ddec58f425e68f2ed0c82034758e59788a5fdebf37076455e14c0522d6ea46792c9d5fe977742825e6564b95ebd3ec2f515ff7d3505552c84bba794bf13bee311e7))))
(br 90
(pk 9 34 0x2a54d9691aa80994c8d77ce2a6bf166bdc32fe2f7023b4d952592f8dcbb3fc959687482a364ba4cbb659cd46cf17c9762fd5f8fc21a7757cbbd95b26994d544b2f8966c152b2a4e289acb92c6f9cce9a1c56aa592503f1328eecd2ec6fa437d2e5da6ad9034151b19638a5f4d9525d994c56a9a6aa2aa3766e918f66259f82a2ffba8ce7bf05446acfa751df1e70d5e3b4f8f5fa37b3586aa9fb0a78277e1bf4639b2bc63913bf960cf559a752a3b7c0aef8165ab234861dabeac47d598dfa379ac1c860a6fa4e74b2b60a840157f7d9675253031b9cca94d96431b5fa96ae42ff55052b21d19ae03b599a7e5d80f3eaa0a4123485ec90d8a3e8d92c5da6d66bbed931496a30dfe83f8586ceaaf2a4974ac59a6462a6b406817f4f62738a319ac07cb4daeff395b334be41235961b9b23cdd7e12894c1748c69b6ac966b1bb2cf454e5c48bff18d0e3d9aaf77d966b314ac73cfa109f8f18050392d96fd21d2e73c9d7e0ac50ec71d0be2f2e23f6ccea15654738d2eeea5b6c86dee179f6059ad7e318e845960777d62ca3b1303f47c70ee91554787f5b08a5d940ee3b387aa98fc855e47ef)
(br 99
(br 125
(br 165
(pk 9 34 0x15ff1b752ae7c475bcf5e4598b5e33864c53e322d5a04f896f3e25ab1aafbf61b3d8dcf8d135f1b573c804370e7c50e6b6489cac56add76b1a05bf66b088655fe321958dcf35321c4d35638ec87478c6796cce9b6f80d579449a1fb984cbb9e2eea7dde9abf487191589fdc1b3a5393fee075f8e9acf4fe2c913e5196eff8b1ac706e1c0e294d4ca1bdae19516378d532735b24c7f7216ed479cdfe630be17864e90e17fcc7c7c19f5139c3063a066dadbccb29254313f0f0b498adb33770d85e5baf3135fb6508a18beafe37baa6e28f6fd54fba3b1518ef366ab6a998e7671f38650fae1fa7fdcf8e490e74adf757e6b93851443d8ae6bcb4317cbb27fbebf334fc7b6eec6bd318fe23716dcbc6d5cf23dc390fee131af5b0a43e3c8cc712ab67e63fe85e19b397e1ccfc0e90d02ceee2d5267db575f9c6d718c335c64e3cb1ef0d935f38c09e7fa016b06f6617fe67e4a291d8b54d46b9f8d9d0bc489d65de7cfd0a4a7d6cb352d87e6f0eb9f9dd8d27e1cb5213038f77e9a8b564fc47d944eb48bccfc7d96f6e2649485ab981d5f1bafc04075fb59de2a6345)
(br 171
(pk 8 28 0x50ab0c6df1518c66bf041b51ae205d9815cc86f88f5b5635351bcb25482f780a1d7a89e4b2afbc57a6318ecfb35a8cb53f478f3bbe54a1c0bf132f665b64590ceb1d7ec93e23ac76cb4393a3947ee0171e507e7316f0da8b54c6f08994606ef2edce2fe397735b8c6385654d59b5b5f8145a85af9c3a19fac777b35dd654d5926bf8d38cad7a71975f8c5e0523bdd7eef8be0585e271e81d944c26cfd4596d4b6269ac8f4e1798fee0713bbe53e5b381ffb8137c4f9d9ad55eebf4d54e359bc75816f6c7050c6743f1d18cfb35d4d468618fe20d8bc31f696e86c15791da459ed3629c6d4d91a8c188143d71cdf1c945)
(br 189
(pk 9 29 0x36074fbe20dcd544152b65e566807dcb217afc373552db5ce70c7b02a305b00d43f893e1bda8ef03fa779bcd7ef8917b56aa7446686df187b7b2f19ee1b5f9be38d55f11d63a1e1bdcfc262ca45234371b40b25bbde69b1bd9a57bacab8d3e34456eebdc76c9099e58e870a028ca7d96ce56cdcbacfdbc98f2d95aca47057792fe27d32d0e8aa6513b774dbf543824db2aa88f0e56f8caa320de17e217f99fac72eeeed790cd7f89d06d7e65f77ea7c470a75ab6aa7a63256f8c659ff8bba6b9d8e6f8b583687718bcd5df1c97ba72b4a067ee31aaef61faa50d352a8c9e76702c191f82de8ebc576b7237bdc230583205b1bc69f01631b5cd69b440c3afcdf471c376c8c518cd9c9b79c2c86a1a4f8c9be782bf498de9afc71570df668c63b943431fc5e4d71be3a79ee45e0c806d9dcc37cec36d3f2a52301437821dcfb3c16cc6f59cea1643f33660b0750bd717885ebb9afc3b3521fb9f119016ad551b3ddd9b263b1efb939b58daaa7aef32a491c78ecd66fc8b1268722d8eed3d8ed5a6e4ecb63e8fc158ef765a6c3f7773cbe2cdc945)
(br 183
(pk 9 26 0x228266ba2c2c85810d84ed73ea592ef7b828323b4576c32161dc357afcd67895e3622bea405dfc67ec6fbaca2c90d453a74626b5ef8aa657be34bc2e09acf8e49f1ee8d7a2e8c17049145f7a708a382957538d71e6d489cf8e49e2590159ddea2e4c1dd4617bf6ed09cdf058130322a6b223e2d65a9f6c91ac6c7a18bf63b064ce7d02c4e039606d0e6cdcfb85e27373f1017e98dfaa14fe06afd5639da09bded7f106425d6aaa8a7fe217a29f12282abf5caa7606d468a6f8d6450dbe536b98f92470985c1ef955b9759df1d9652ae75a8ab4fb7edda58fc16b9f1c9288ef0c27372191b9af8650da30ef2dfb42fdddf245acdc84f5aa2fdfc427c34f89f11957eb9f1c990d918a7ca8706e18289c7e1902c5ed7d53245ecfa1c8fae2755f8954ec1b59dee0e779be06e1a97bc57a69ab72c913a8c6fbe23fef82a4c50f1c962d4195699c19c906dd6bf31cbf3f3b3265b457908a4febbf67a63675a8837794d674b63b5504dac638dd7cd8df3a36ed367aea2dbc0e3387e7dfec8ebf59dc64375875b337d267335fe27682c7619066a99aaa37df127114e31dc2ab389d4e8f4d4b886594878e932468b6cfdc276b8668c5e533afd90abaf438237db96b31dfbc9f3)
(pk 8 29 0x2448a1d1ce18c671a8b28b49b986305971aa569cd92d77baaa4e9c875e55b3cd88a6f90e915382aabe2c505431a2b5bb416f8e8e622e6c336e9445d9234ee63ab3a4e1616f88a3a22deecd43a450b64b6f9f11529d70ca16d5c0b3ed7efd515686c6338f1aef81c75958ef7438df0983ad9a4526732475e8b0c60b77c3bfa02f8c297d21c2c916d77d85bf5a41a3243ed456489b731be196cdae11b26bc1d3f64bb5235789d9433670e8658ec96ccf8eb8e67ed5318fb590aa4c870b76d3cf862c36cc6faa9fad6ad7ed5f0c474327616aa291031d78585ab59f1338ab63a68639b13bbcf8852c62a18cfb866be50c686a90150f223293f3)))))
(br 121
(pk 7 27 0xa538640bd762ecc7a79b31c7a960cf9a28ece87ed635e697a56b5df97e0eef84a8b4624e8f24a373138bb25fb832731f8dddf0394fef5e6394e9707ebb9f039cfe65fbebdd159ea6974969a8ac4e4731b9cf156fa8b038dd315197685b3c7b5d3e8770c4198f58d4d251f85e73452fcacbf47139be73e5)
(br 109
(pk 9 31 0x14d77bf597c75b28c15dd088eb26c4bb9626f159e41bac7f431d8dacb765e4a63a25b1db137b267c9fc70dd9a9cf0e1338dfe85a8c63578fd9afd06417ee1bc377e5e90c76cde33eca22f568763225c9618fb2617929b1d6e847ae1bb54f70aa3dda3b1bdaecb56fe815d704e6d8e7d48376e816376e5354b63b5f8bb379d0ff191b47ab52edc92a5b2da0df1aff9c1b3378c10d37a6d446e9dc19bf6cdeead39b58f37306c659a0cbea6a56c9847923db8c2f84cb88771d39bbd636fe876868de74cf38f0ff1c6aba3cf39f48b3c9d3970dd3ea62a692deee30587edbe7d17c9ae7319e6930eee72fcc66b5344739817fec9a34539dc6bf7bb6f9e58e7eb6a31abc9797943735c9b64855daf67580debf6977f92a6d31534e65d0158add42d8ea364ebbf66bbad7a4fa535c6493ed7f99335f312298abc2f5ba450ab28b6f7563aeed3a3f69786f3e450aac426cd4b7542ec4ff9ebb263c95dd3c86eff91f5a9fb0a5efd5b5de154685aaabc8e597fa868deb166eb92f195e79debb49f7d15b8dbb897f31be58147b9f54c136ee86d4d79c56fcdab51eed0121f3aa9cdfe7b239953f963db8cdcc6658dc96d7f1)
(br 101
(pk 7 22 0xaa4301d94632a547bf8c14c6cf8382f9f188d6b66b2ddec9653cfc4f7873281f1c0a029b595183765ce8152e6e7182c0a8e258992e3cf5e19b95fbbebd213192fdd2fd1c3e98f2c763ee49feb20c8c6f231fdc1612c29ace82f0aa5b65af4bb35b366a02e8d14ff02f02d8d4d555affe8a871d4f9f4df)
(pk 9 27 0x5de2acd5892e18777bf880fd573590cc6a3765e0efde7d253257fbf45b4637c47a6b7e81d094d77a3f184b03ac474fb3cbe2072c0a0ef0cf64a02b20f331fc411b586c7603bac3bf4372d449d94cbb1e32bc5e7c4299a1b3c8dc231902c749feecb9269765837940b3c496a5e27c732cd43e2cb2db2e5d8aa6a7d2a69f4d54bd964bfc42fff27cc64ba51f1ee9771e593e29354cf27d65a97baae5dc88ee1c319946c4e3a9aa1d8e0b7e02bfe4aa6c347809be28be236d251af3ff10c89c0b0659b5b9721d5e306c28ebf4adf7b1d950e7e131ae37c638adeab59a0dab646793e86f8eac52d966bcbb7232318c6850635e8d8ee3b2cb69f814bafd4a9791db964a4cab9acb098c6dddda2b40b25a455437c6c643a37cfc3f7597701cc62b4664e7c1b0dfc996c16f56a5b669770986333b246ff4ffa324c78d4c5de581c9f4b176faef815e4ad96a96dd5723b27e2bf1d487f5b3371a3d51be2d62b6d6ad5565b1a9f6b92c8f65a7cf64b5f923df318363250db740b0c6fd5f9d86356d18284bf119c635191a78816ff4b6f30380f96efafe97f182a4b7e91cd763432f349928d95b05bb52e96d7e2f45)))))
(br 109
(pk 9 24 0x3f63cfc4f8832fdf7b1a7efce3cab7ecea416c0536a1af34a56f3a3f6171b058b69530bb5a8da6c6f0e3e2874bb822bd5a3bf12caa8163bfe353a5e0b93ff157a6d05b2ee136ee1537ffc554fbfa4a6834e9d6c27d2fc40b05b0cacf8e18fad46dc617778e8ad456287113bc55d7a1a44eefefe27ed6c9f6ee7c4335327f1c04797dab4873a77cda01933bcdc87551b8ac4677bd54fe2b124e1a8d5efd18b4788d526d55cb688f9b3a1d377aa7fe3a49cb85d043aaa7342f1a1e4679cc595465b33dbf48efa7fba873c7066c46e8625fbfe23aaa8fad064aae62dbf1519d5531d1189397f331c791192e9b635233d84fc50cb78f255e39ff7a7ff1956bd75aa95f1e42049b9d6dbd558d7f9f50d8b4dfc5460b9ece9628f4595b21d54ab9f2daef3f2ca8d624fbf536d97998e5bdc63ac4fe2774f8f9e51459fbe257dba745796f51d9c3ad5811e5f1589d65d42d7ab3bd3012cb9908b6a7f9d2eb89ad7b168685a8dde372c5cd26192147b9c370dd4b8de4b39d58ac84adf1e7d49a6fe27f9d62f923d9530ccb85bff5544db2d5b65e6414a1f9ba8dce42e3f7)
(pk 8 31 0xe9def32287a792295ec96b84c3788b15cef592a50cc9453fdde7de3014a25e73bd375305948d952eb8ea1ab58d0c89dcf3f56719ba4c28b14c49e5263747e961dfae2757b7356c587a62a45fb3e5d43a4cef3739d2d3b9e66f38e6c097fd59f4fce7eeb263fe23b115093ec92b1eee259f508fc26f4c76744ec96c8b83b450b866ce06c84e87ea1456d5b22e7b63abc56c939b8c4459d5e4767a502de637498ad7e17a307bc9094fe2c825b474f656fe98b5dc4bb2b10909b3d94c5a5a4c5f39c9691c339a1c8657ae54cde2543096c8ac5f27f88ec6e110bacf2ef7))))))))
(br 125
(br 111
(br 154
(pk 8 27 0x12838e6038fc940bcc96a680584572cc7fc4035e7c68c7f3b36547060d83be3130a6da977258dec72dad9788770ce3098ed5f4b9c75345087a295de24acd386b4aa2b1bcce6c95561182867db6691479fa6b0e66c26767bbd68ad3f2165b8da382aa0492752e203429b09774a59431355a913987f9207af1771570bf46c2213e3357d92bcf3d747a1b0cbfb90e4da8a96d8e61f892e540143bd37e92c854ec73f4b84c8a5957dde9551d6cf74dcd4a212f7b2409ad2e63c3b65467d2ee96c6f37761af8b0ab677aa49c868326d4577bcd855b3d25c276e47)
(pk 9 34 0x6382b6d316c843ee7bd190e324b36f249ddaca3793dfba7bcd595b7c1fa3fdcfa4b4d483e74e650756ddf0ca5da764a8ab49375a45540e33b67dceb964c65c7b9ef3b8dd2d9bb8533dd7226cf74b4bf1e9c1915258fe93d954c2e00571a7cb10e3ba79756ddf03d780bee4e3f50e4708b6614cbb84ddd56cea1913a54b6b777aa664a16c81ddf551b26cca0a84f4059be30069cfaade9ab1c14ea4366b481a5b41add1436fde9c31550a6a9a545bedbe1715547ee7654c30440eef099950e452a50db2a1b8e6ee3fe497225a26bf185ddf79b2d2e09b587f0a13952891c9d4f448a734985354c6743315e9a5de665bac2f48974a956964a7a312ba643cb663cc42331fbcc7474aaa864d63626e8c6f399d365bcd92af9ac8626ef229efc425ceee42adbbd1031972ef29315eff4611033c92e6c2926799526dc531fccd7862777ca33df898e7609fbe1))
(br 93
(pk 2 1 0x977f17)
(br 63
(pk 7 28 0x127e2cb6d432af238b30e114b8ddce3f4891e8a95430fe7c7f865455ee3f88d89d3508aa3d713925926b48abd0686af91c8fef28dfec6ab69ab24d6e743b56aafa458e8476efb64633d1c69b1d9ad46914fbf86c855b79bbec7c218fdc077c5ce6f9f1051731cff94553190b1ece15)
(br 105
(br 124
(pk 7 18 0x32c936de686547c6af52f152ff13490926f177a628cef04f8c09b7e46fce3072472a9dac03b598c6b32d7a4ca90c42357c94fb970330ecd1289a44a93585d2fae25f2f086df0513e329cde876babd8eca01174a95f8523360669c639a94e0a973591f24213f72fbcbfcd639970e9a8bed751a6cdf)
(pk 9 34 0xdfc73dcff6493665afd92b887721a9a97526dc52a5ab6586e3b5cd619a704b978f0663a8c2f18d92c35ae19cd02dc897e739731cc7f74fa55b2e73ca45b54b8f4635dcdaabd7f549dd675fa5c959a9f4b6952a5356df130b24a38a378658f4e08bf71b7e1bfce3d2fdd45fd3cd4c56d4270e2fe5c26549ac32c35fe3303ff4790a4c952e1363b0d4d7bd920e038fd4784ff4702ee26339e5459af7dab734e75364c675afcdad7bbc09d1b6554a947864ef6b070f263972b52e6bc227e9d2e6fe317e2bfdff46f16a519fa051e9320a0c6fc70c87f2f4e20c38eea4a455a85864d6a349bfd0e56d11ebbde243edf6129f8cbf07239462794020eea98a913c9363392edb5d2b6cf23784bcda956f963dc8b51281a8342d3126d45a0d0b2b894ed221dff91e6739a49b75a63831db9304d4d71dd6578ee1cba59c3b022f98f5be8e9c2587bf21c641db24eb8ebf7743171cb91ca90a18cbf13511085550c97f2ec917))
(pk 8 29 0x3d0f63c3254b9cbab39f5de86971f110c929bd71ea0d2aff1c858d1da54a91bc4ec3444bc6470f68c2e25a724a4c08ae4b3103116d864ea8f56fac63f4fddd79a5cea06b6f89241e728d4e194223537c629f1c87bc3f7c52e27775c6198666916fc436a45469c763d51afc4e568cca887a717095244ec2bd41b6d5e1771d511a8e12fe8fc7a3112c8ea9ff31cc9ef089b646a50bf0e25865dc36e71e88d3f4b91c8a27f7)))))
(br 121
(br 154
(pk 8 26 0x41c791e37c6e17020c40d0da45ea38f9eb54e539f8de0eed7f31c81c67e34798aca3643dac6b79bd30c55f3afc135cb7b243f7d9713a91e6b7ab1c26bd22ad9709d4e3f41bd437209fe5d4645b71c69ab0975064a63b6786226c7ab6a9ce6b9adeb2e4ac26bd18739217658c54ba8c48ed9ffa0963de9c63ef384f2e4b9fadc1b71fb8d9f7c70378e120fca0ffde441ffbd39e6a7abf2578075cd70f77dfa5d1ee92d7a31daf5569e738c7f9f76d5451e6b552eafddf22a1)
(pk 9 31 0x7b84974e638d963cf91f64d7ebd3ec37e50d964248e3905fe665c18db932cb5c7221a12f1f637ee529b507b58b3b7d240f3ccfc4d7ed3c8f49b8d72217eb8d5f3ad967f093b3dd0607be5248adb190cd9b19479d645719b87d7f3dc269f0b3d49307bfbf40fef0d909651e370090965fa37e30b89b49ed8872d6eef02d6f56cf27d1978f95df07fc94f15a62eda566d4bde99cc323b6afee0ff93e63cf71b26dac9383254feb2ad9f69c167e5c7b612afb3d84f2394dfc36ade7b8788cf923e9c370f6cbbfccb74317b84bd2260846174dbd5de78adcf45d49f381e7ebd69d95c6171e9c93641d3d168c6ba4a1678b2d5b419f40e2fabc76cf35bd436450539cdbb2c3e8c731fbcd9e3b3586b0f8f238be42593ebd70af4f5e737cb753a9abd73a4c92fd6531fe4268fd2d8627523bd5fa85a7d7ae7613e72b65fddf03914f94249d3d9f920fd7e0adbeee84dc6ca457a85e9c2354d2ae76179bbe07372a2834c40ee77189cd6c2ef85de6950f97))
(br 113
(br 119
(pk 5 24 0x3bd6eaf6de4ef8c785341aefb2cefbf4f84844b2b13f8334e8637ab5ea1b76d)
(pk 9 35 0x6b29fb6499af5fe2831d8a7d39aff11f44a8792a4ae5f88533e35371ac4ade6cb81e35cb9f1bf752feb64c4aac48b266f0a7f4835de27fcf8b2d4e84a78cdf8a1cbb6c76f309393f63c2caa71e4794a167cc891fe6af9d648c0afd550eef7aa7cc7cf32e2f8298ff339eaa16492adf9f6af9e706758789a66e58ea57c1e8647216cfc9d6bd55af1dd6cfc90893e41f921fb941f2ebf649df559aa791c846279d38af4f80849d64541a1eef58d546f1fab57bfe649d98cf95f8cbf887cd835878ed4e630ca4dea130d91485624989af93a84abe9f6e06bf9f8926c50b7a8fc9342596342249afc3c0f3191e31bd7281f967c6bc0fff5be78cbf2b73d76d165f214935f90af8d6eb4f23e5efcbfad06bdbbf13337d5357c81f9209ebc9bb6fc53efe067fdb607fbeca8cb8d464de676d974dd3abd9e377c9fc288f3e85e5f927fc0a6b0c5e984bd1edbe62249bae70d95f7f972db1d5ac644e7c75ccb9b936ae022fe9fe67ae797e631e653e4ffc153129f362b96493975789b4e29fce6e659e8bfff0d89d1e2956f7ebe2988b56dead3a82a0c5f01578dce5db4cf18c1e2a6cbd74bfc498ed99e329b0549abc7ad9f9a3))
(br 119
(pk 6 21 0x1f9de92f8f9b9d28de73ba9cc7ff89f118a9a56ff9828f77c4efd1cd1aa64fbe845db42a708f42a3f22b6f54dfa1142bd)
(br 165
(br 109
(pk 8 23 0xa79f4cde714f022f2349ff89ce367bac5264d3e265c9bdf285adf8f8cfbdd9a1464fc7f4a79c9cc6b2c7afe6498c4f320db88d10497e27e208498a86bf39972130db35ee873f98c1fecc3217a294f0bd1e3f51829b8d735fc78ddb435824fc6b17fb85496ad9dd0bd154607914647f95066c4cbca3f8c6f24d463dbe09649fd2a1935fc48715e33ee144b7c4e61233b728f49a0c142ff311f5e63a8cb26b0a6953fab60cc3ac427313bf9)
(br 93
(pk 5 12 0xfcc68a3b49b0bb68dd620a1fcc6eda85bfd7f8e22879ce2af5)
(br 115
(pk 6 23 0x29e7f229829dd6317ce6f33e4969a8de952be44ffae3fe4997e6b1c23f98cc2e64a1135cff0e8f21e19ddca358c6ff1b31d153ff11b8f887fa9b34f81c229a8659765ee3b)
(pk 9 34 0x658c613516b9e51e20c38465dc14318783ca083cfa85846d17c27aef505f89f17c955c328308d0ecd608d715f84c51498c2f4195c33c60c6b13ec2f48a3e8df13382378e0efcf93b12ff962f971b580bc092beac90543b37e2e348c31325ea179ad230c4a42432c0e1f85620acd7b89aedb4f4f9c67662c98358bdb30f57c9315cd6833155bdb34fb8cf27f192bf5a7d8fe76c91ac2f3ed0d923bc203cc794bf0fe6be31cb72ff7ba4d3ecdd9b5703e890cb548b2a1ebc07f188ca7f99ddb10fc31d1b8ca90bcd6c91dbdc33f26571904ba1dc3d4611ab4b8a1d8eca35fca44c6f74f849f64579897244bfe178651e931d810b8bdcc622ff977589fd3e07bbe1dc8bc7ae2bd5bdae870c63b9e4825d35a18eddff95886ba7a4526ad1da5515b2178657e1fff8dc6c35ffe8c042bb681b0061cc65d0a6a984482cd7aeb9fc06ac522ca1387a6abf4f9ae4548b8c82140775698d8e125dd77ab705e9827353f8438d75264112cc6548fd3faecdcb0bcdc8c6591c95e937f2beb4e34a4547a1b5bb699617397f3927cafc8aad1af8c647ee599726a7a1b350e1b4f8c6f31cbb6828ffc7fff1e7))))
(br 110
(pk 7 23 0x27cbb97f2059341a9dfc13a99f2930386c8abff702ffbb6805db43e8dfa115e8d69faa3d027f2c2ca0f76d08af4c6371fea71fc0d1bb2b0928bbf3463d516e422538576d21e724d2c0a72f343)
(br 177
(pk 8 28 0xf8a4cdb438a3f2123f41b241522db07e5bbb7ee1b438772e98aa2ab5f36cd3e95fce3e4c7e686106db514a8533ef75469b799aedbc73cdafe46de3b0d09bcc22833e86d2287a5e12beeb7779770892fe43d2443fe10a8dfd2a77724d6f326cdc874d4c621ff6683fe2217c55af31f9e6167cf33f522f317d8d258ffdc4913519ab98cfa129fc3814443fb77fa7cedeea348ab5b95e92d47e53558b9d6e9f64bcdb64d7fca37d0fc9a116681dfe61836a3f14576da70c61b13bbe12bd08b0bb6b29250d063b57adefca9)
(pk 9 31 0x1f1014650e03bba84f72ea6a3b35d7a0c2648eae10697e7fc8be7c7d40463c9879f13188ffe08d35788b1f9b74f9fa0f04c6f67bb6fc40fff1da6d6e9fbf03322af35905264ad92c60d7eff0087927eab73c45fcb1e64b62ea50be1c72fd3dc92591cbbf6c593711a03964380b5c6edb419d6311fc4c0b5b095490af335b2d35f89ee4ef0e6306eca3195e2ff756d06b70f1fdef63f212fcab5b66ceb7abcd6edaef419e257dbc9bdd0e52fc72343643ba696c98f7ab7f21ffe7e266076224d63ee954db0da3e7dedc8ecd4f92d89b6f832498557be213e739cf7f90f3e419b709bbd9a473741ccdf9926eda397986c8efa18e313a6b79b014369ad5f0e5266dfcab783dcfee83779b82663a78d7f8ac4d793079ac63337dc047e82808e59aad199dc63f3a6cba739ca56565bb6ff89329e4a7336ef659f46376d652c97caf8f7390dcdb9cf77ecc53e7d4193bff8be8a1ffddc84b2e70794ffd0d8effd21569fd0fdca79bb2c3931926943b9cc2f76d65bfa7))))))))))))),
(br 131
(br 157
(br 133
(pk 0 0 0x0)
(br 113
(br 114
(pk 8 27 0xbf7ec28adbe0355b13c1113092774688a6e7886fbb2fd85084f9aa5e4ba588b920999cc5b3d2eb23e7763625db91e25889288d3a9506e5c4ebf10899ae5f2559a4f00d3e6a76f0f28973bc62ff5e64ed56cf9ad66abcff970d84c5996c5993c96ebe57a890a52b5b3c90af20601c595b31a75af3221fd8456ecc5adaa2b674375152dabe4ac97ec373677c36976485cc37faa64b42c235ed99da31b3c6708b66bd5124ab566253137ed54038bc21d3426e7e7cb1aadb5d325d5522b255f4b8a563138b30f0a6c341621a595a2d2da74c6f7f89a5dc5f450dadc0b2ed321387)
(br 160
(pk 7 21 0xb72cdbb2c4dc556692c6e85b2c4f85283d96afbbd2e2d249b558b772344f3e4fdbbbbf21de1f6259b2c8d6ec6748b8c4fc3458a1938dc92db14ced16aa848a4950d9a46b1d6e996d514b11696d047ae278706d322707b5c8a598898482843fc9)
(br 111
(pk 9 30 0x9f16f2aad8e89ecdd766a8b4aa6adb2dac285ac6612d4882db6602965ba57ef29959202362196d46a290f76229b8572556dc588a3c507965e9aa6c924b3c5276f82fde14389e4b66cb86dbbcb06fbd32e319a4b66be527f1d0459abeb625bd3be672ab51338c6e195b729b24ad8943854f5d9262c30ee382d86cb37eeb477c3219dab36cc59d684eb625c899a926b8d8ef86c521e790c490f25546e556a3acadb314b356d9a1b2564a0bf7858b09612aa136dbbe1b24045f1bb2c82c592eed2067e06c0974097eec48a55f0992b3c4a6f00e2c61eecb89dc1ea32ebd2d12c04246f17c36fd8e928a4bacd06f77ae2ac2cc5edecf15c94d2e411f92d64970978406a17e29844e66a592e4f3bf8c5232cbe7eb95f1e02bd6d897766b8ae379d0972e1def3774ab8c4b1b134412f929fc33b4dc6bcddeb92946165795c75e9b6e66c4ad9bb337bce53259bbed2e86229256783174cb2c943b2c8b8426b713a1)
(br 158
(pk 3 4 0x10b15c7522c9)
(br 93
(pk 5 14 0xdf0cebf7293bf46ecb20b353f848697b130dd6a7886c8a4213)
(br 110
(pk 4 9 0x97374b689a5dc6e2f9d64a443bbb)
(br 161
(pk 7 21 0x8ac2d764aa985abf7832f4b092786e8978244d9604a29b9ae3b8b12dfe2f987bcc581a04860257891b0de13fd09ecb1ba37271de05961e6bb0c38d7ca658645ed7ed5a59a7c6f6d8df6de42099bb2c96d719794e8c3db0ef437e390e1de2bd391)
(br 82
(pk 7 27 0xd725823c9ca438f31497fd92e2b8be27af4c5168104d6c3661131ddef47bbe86cb972ec5aad92cc521e48df0af5222fb5a9e214fb53e12f970d896662f3c65c2b148b353e1b43a521)
(pk 9 29 0x412a70cedfa7c5c9bf78a59a377497e84ab62f86d9efdb16c94889646bbc6bc3aa2495caa4b31bf424ab8b2a949af6319ec5e32e2f8fd1edc8829256cb9c3de7697c9f598834bcadbf8661c68aa6312c730907f45ff7e59238b36d2e6f07e632cd8ea1ac68be491bd14e8034b943f78b76f9da25c3c911a952cc5afd478d8bf25a1ce8a42477a1cec364bf426788be3786c614b9f9a95b2c7bcef8f6e57a77cd43b8b3c45f0eafd9a9dd146f0d90f266d12c3a39063e08c51d4b105fe916d58e4a62937c3a261bf487b654f2d632cc0693c4558bf5222917d9a4b099b90c1d613752c94c521b0984bf46ec5e7861410da40d0bef0ff16cf4a6125987bc8237cef97fd8bf11b0f088a6f10ce84e78c61b669292d92137ea1ca0ec34bbbe14c367896d1e2bbc634bb72d70917ce8a52f84267883d8d6da3d7a2931425b9aa20a488b0e254e9bc4392612584c5f774f16b93c13f5f34c91b104f14afdca11b2abf5788a1b20b2ddf63484bbe13c55b669773e619a878863977a6490ffbceb35925dc5f2584d5f1ff575c0f0213c3fc21343a5211083c6d3525c8b7e33e2c114e8fc5f0de53702e4b7f2e156b2482338be619763a6bfb11)))))))))
(br 110
(pk 0 0 0x0)
(br 93
(br 158
(pk 7 23 0x6747d787c32ff659e7d09b66420e872fc2b5dfb3241e6e057ed14d99103f6c1bb111e6e6f86f18b1e45779f40ec35924680d2782da329a5e183a4db21e7d2158894de9a89e870a645314162128e6b5c5f52f1391ac933df487de020fe1cb92fb25b4e98e84ffd8a24e3b624bf9)
(br 179
(pk 9 28 0x31fbc2d22bbd924f9667e6dabc74dceb86fb57021b2788226149713c748a3109f9e668df0757c0b1853e6992d9a66a29e29302c362ed94c1b0b6039bc14c96125a3d9ed7512cc4c1209aacf7a6ed6b80a3c6f4fa8d7ca237bfc57252365c3793cfc61aefa7cfd5f0fe5c26903250ff27d4a9e516b646a3be144f57c423566882459725a7d9f7e3bd1e9893e23a205e13bd1e52dcafe5d7a59b6c0424a7c8fed4b967852b5d2634c0b6d8967b2463b4c8d5fa5dae7429b2892f0d6b559a7ad7caf2e788231264c98ab2e747ae116dcdef20892f021d59b3c1c5e82d9ed93a6a5e4177b6f8e4076980a4c058dab63ad7056530f09e614b9870d37ca25a930a64503c6f4d4eab40b1173c3942cb6266a6a5507b3d263aa2efca91562c26206469e3da2cbce415eab049f0fda675a8a54631b3be1c57e5562455b4b15d04abe39d72cc97188c287234e84abe31b5cb686a270a69f099e26da58d3950da3d9a04cf2be60862ada7c04e5b52cd1e05a6a27256ca1f9)
(pk 8 29 0xc2bf2340b6f8b52ed458fc0e0584d9e37c9403c096b25458fc6fb3dfe4a93973e80f03cf92b8125973ea163f7fa1c6e37c37c28914f95e3c8f78869a351e3a5d84d623f13b5ceb25ffcfa31b2fd46117f46558e270f42d3e0581cf978b28ffbea8698b70f792fea4935a93a8b42cb36dbf64a1e7884d94c215ae937f9f46f8c6cf5d30b3df237c484e1778592158a011cb3cbb097ab24268403eab2b24fa13257f8fe5ddf43ab60789314846e0a351b3847e2340e3530fc8167c6345)))
(br 100
(pk 5 20 0xdb17ae535d148480883fb377fe612ba648fdb0a054a3a67eafb2cdf25bd4721fc9b3c0b)
(br 82
(pk 6 33 0x61f91870d2eecf7d3a61b9bcb325a7c37e64292a35093e49618bf0d84b36355aa22fa1674d92fd97494a9c99aae714f9990d596129bdd99236616586a04f17784d9af52340e059a687)
(br 119
(pk 7 25 0x1f4361fceeaaed5ab6a65309017ea54d96995c0d9bb7e15e64dd87e9b3a7d4c809e26f0dd9bd1f7e2bab6ed1f9b90c97242cbca99d37bd7f61f95be7892a3ce8978571f52a645202fdd5c291a4b5681c0b)
(br 96
(pk 6 15 0x311ba7d1e2c92a6ed4c243a9502c21ba3076d921367a28cbc23664e699a0751b50c048d394d2fcbf5debf)
(pk 9 28 0xbd18cd36b86ce99bb4b4daad1dad1e392d70e9bcddb14eaaf1fe756647b760b1ea23a26bc8c458b6fd9234a43af8c91dd5e7fe79d37edea4937675643784c8af50ae0b3a95fbb513d7f6bf76892a654cb963a55c230cea8b622b3ffd20625fc84d5f2562deb3e54cc6e7b762ecebd48f74ca9a5337248ffdcc92add92dfb0be95ea046a56895a7de01d5b314b35118e198daa137163a78e4fd4cad9ad7d4b36bbf6c903e1a155c0d0e86c452064a6593a90d5349797cfa0ee858163957ceac59df1e77fecddb04dde68764d9e593bd283793f384fc489f92282116358ec2452da46a6c5f2eddf0efd4d44b54c4a3138a67a19665d92a55fe8f09dc47d3a9b1f41156d2061b648357d950eaecf9698b9c68958dc341b9f779ae7ef5ab1c364ae492bbcddd042cdf7d4fc3f1bcbe4b1d15d86bb50b4fa1ab7c52025992fc8ebb612c6845feef2ed37b21bb7e1bd536ed1ecf049fec352259b6cf1779058d954eef54cb767e6ec6c1ad6cf9c945095c9f922b5cddff9f2829b2ed8d2da56c53257bd53377e86cba68f376ed0eecf47a1d4c86478967b25de4d2b638bb346d04ab7d3e97f2f54daff085)))))))))
(br 133
(br 158
(pk 8 31 0x7a8efd293861b4da11439a6789de1ab1abd1d7186c87719e87b5bd2a02d2c26bf315fc658d50c9e13cbb6cb4adc6f1e86a9f43b8c28fe13fd5c63b8931a9fd0ec680bd724f3d7abf7ab6f340a02f35c6fa17835634e6951eadd5f7195f7e71de98d3aef13a7c26a9b6db227a08cf1a90f26274d5b6ef0e8509afd7af5422154c13e1edb4a6a05e34fabe27b14a6827a2baa6c6b64845f052ed96dcb5d3e3ec42152c8d27c1c93954d41193bbc262780e2f92c4f8706a36bd27c4f2158dfae48319d9e63504cfd738c9ce38f7e88fe3ef57b1c22b76df385c9742b342f208f484dc0ae73907dbf7f17)
(br 102
(pk 5 24 0x27abc231646c571c83d3e698eb8cf1249f65c227abf8a4947a5d1bb9c241aa1)
(br 164
(pk 8 32 0x85e5419ca6634f5fc0b15f69e30c7df0f7719a8f146874aed90ae4e5d80bcb4a9973e02f347dbf093bd09a52ab61b0c6264795f86319289c96ff56c279c105fc16ad84c36f56573d88135525c9f28debd7186d623d0102c5c4ae758b48e88832c45b355a6cd691384e0b3d61ac57e139e80b3385dce4302d7e59b280a7c6c3c86cf73af4cbf577a3dfa1134c921b2799424808ebbecd7ed9685b64bbab6f557c1c3c67419f5de9ab484c4f73db801d30c2e78af59a7f1eafc1d86a3c666be84c4b10bf9284a3c9bfd65bfd536c8fe224a656e91a65f0d2fc088646433d04edc17c1c3c07079fefae39b47f1e82c975cd5197957a49314951eb708b649e3f8d8d48f37)
(br 118
(pk 6 33 0x75a9b6a9aa0cd324abf2edb253479d30bddd135df0d9763a4158b8c95b2ef8605b9dea3708966b7)
(br 156
(pk 1 0 0x25)
(br 171
(pk 6 24 0x3c52e1f6e3a46b65c61ef8f9d447f31c341b3ce3bf25d6e91d895523ca73afd5b67bfc5c971121a11b7c6a9190e92bcd30b8981fb602c1e2486176907a4d9ffb01)
(br 96
(pk 6 31 0x2ea9c314ab780d1cbf42255a0610d12e462b8fa3ba1c36cb34d9aef2190da6fed958b4a4d6e1dab263eff51695aabf13845b37ed6e0f1c86d96cd07972e84b6c6ee7)
(pk 9 38 0x17a5211a4e19a41edb516595d1e9deb819ddc315797a2e3958c319ea05823aae76949f1abc311fc0ac669731c9ea2f24edff643834382f9ebf7f84c3d6bf0a55d0c1c465cbf46f4d59ab73d6bec73c58d07bf852fad36589dfed954caf1d7a6d777972375dd6cac67da426bf1727f432ec26efe31fc1e57b4e625785bc163fc98d805bf935dbe78add3e5db2dea7d4b0895e25b0750d3fb6f8ce7d8d3952e46cc98a70807931124f2c3b35372363fe7986fc3c6f30d880ffb13893a5449ac192c2687768bc21839a62f0899f55fb6bbf4e443c24b0dbb4c3c65b56267be816fd13a7d96ff1c8bcb862adcd30e4a4f57586cf5f84dec3570f21f1b1d3e374389d621103ddba4afcd036fef158c73ac7c6af834b82c05aec5ddb80924db5fbb4af49438ddceb13e8e976ab3dff1e0b9c6170bc960b511bc6343afd0669bb448058eb35fcb70f05ca40472ff39afda526cf154ed25e11d45b16f7f7eb2caf889e274d8d1fcdea2d3eff07b64edd32e1065eb67ec05d78d9fb1235))))))))
(br 113
(br 97
(pk 7 24 0x62e45964aff1367914cb929ab1ca68885e3e87c75fb3a6268f6ff3c89dc6789d34b3f61e9933c9913329db80dfcb14ead70bddaaa9124b2422c22915cf60b3fc1eb71204f5c6ea8b2ec72098956fabde0816a6844ca6af8af0c63)
(br 161
(br 77
(pk 8 27 0xc5bf4dcbaa9b355b58d2f9484ca6e83769a43de657b02f5ceebf86fc60d4fc0df2bf66532112e163f3db8c0bd73fe60642e6d14dff0e8176bf601ef04e167b22a65723bd2eefa6426cd58b6a276486ceb02f5c85bfbec6577bba85ac5321b71eb93c6b87fff4d782fa42c971681008dffc0236c900fed368780f859f683394c755be9162d25ebc85ae8fcfa42a9bbd36db53592f07e41f)
(br 108
(pk 5 23 0x5d0df059340241ef77f0bc52dadc8bec69849dc69566a6a14d8e9f0d86ac94db2ef9)
(br 178
(br 114
(pk 7 21 0x967f08c267d2ebf46e09a11c6d4b1f92eb6ff83e88cfdffc630cbc5b21938967a2a89c38134b1f4fc846e3dbf04cfa4d3e40b9906df2ff74c7ca3c36c59fd4c971f5fc4e944b3f65d32e33fbc5c9)
(pk 9 32 0x11edbd2e00cb968faa6c2cba3fa097bfe1f72c3977c2155d0e4b972096d27826b61de3f25cba1e11049e43ff2ee749777f1a64874f8fefa5dddf0990e672abab65b4413ee6828da4f97ca7e5f30a109686129f2ebfef46c6deff4b56c9ca9b8cf4aae4f1bd7a4a12ee92991a034747a9dd0b768084c97834fe13f7bbe1b214fbc47ca67b56fb259a3dc21b0c4ba2fba60b927a1a774ca587d7f3166ea3c847a7b010df536d90f32279d104fc3601093da3d063d21431fc6ddfc204f2eed210de53ebc4134ba50dd1e84c37c612fbc244f1bc3032dac3465e42023f1e86ffc5695a4f4f86ceb13cbb8d339a209d6e36d44e5b4047eff1ea6227d6f82d7d74efc4b1d013c296729b6b94ddca236e36689ec4ef0276080e51d2daadcb8fa2677bc5c6993a61bfd162964a439f439c0c4e6125e52530b3c2fe77f755a9b0e084a3c535ca67d3fb0bba41234314792c2cb68faba3252f6f062972d29a12db47ab7cba4b310b40992c287e404c272b1afd2da3d1faa696e34c9d3370fcfe74c4e42ad91a377e8f44f3e841a5bfa5d312eb6d3f84f10590c2562131690a1d632c8be91554cab7c74ba4d))
(pk 5 12 0x7f2c60c84971bfde97212ebf84d434156c8b841b3d13f0c84bac347a872cc6a6127))))
(br 189
(pk 8 31 0x610eeeea03aea2c5bd2314928cf54eb07de0cb96625f5e8996f50b3db6c0972e4f6b86d0795873cd733ea974c533e884165d5132cc2333d927261e35e8fab23b6adf8ce910fd14cf423d4383c6a3702527cbbb436ef1be519d06c26b87a46dc62e5df625ea97a1f212e98a599d007e16ae873ac4f2a9fab4ebaf2e25e7908f427b3c7b6ef05311357a030cd98bccf09eaab731b2448ed53422278e435512e98f97116f14b24956e2ba8bca758480d507bc1971d1ba44675e85e83af)
(br 193
(pk 8 38 0xf97746f8705e0925b79f237f2d459e3955f0b52fb58d07baae76ed4673ad5e1b1c84a3c0d9be33ac6778ca1ff27f1644ab4135f086963b896a0f5cf9fd9ae94b11f87c65d735fe46322b1af0377974c7d5a4f0ef12ddd086a81e17198d6218d157e490d5d5707f6846f6edf148e4258d253ec4f579d09e65b5fe6644a2d17cba16423704b96938f73dfb394c6f9296d30d9509e6a3a4b2be4f328d4cb7e7f19e5a2bb6cfb217ecb357e1308bc2463b743)
(br 96
(pk 9 32 0xaf2beaaf4fb1d649660f8a48fb18467237d458b4f2b18a41f394cfb6099665e98bc115c2e3545a1c136d782b19e5e060f9252aec97ed2cc52290a6db685e2c1f5540368da7f97774aa5a859087d311e0cbd34fd5992daec39e7b2e9e08919675cc2570afb333d75223a0fbbc5c99f54c618c5724bc17d8534af9ea064b2e29135d74c11d22aeef2cd79e0982b1d1677be5e27825375e3cb1974b89483fcf2da60a533d62d9a2bf72fda04a839e5d22b365cfb57c18578af2df915de0f6896c105b33d159a02e6bd83ae8f2556f15fb6a9559e922e2532e7b6d966fdaf44f7503e6b974fb5597123094bd2c5d2e2dc944e55a537c0cca6b70c43825575370478fc9042788b086c0685f53584821bef30bf87884e5b0dafddf6e768fecdf94688ca696644537e5921e56f9711ca0ce95b381a5d7062595352aea2c95922d77ab7c5716ff246a8bbc4f3f8fcc1aa631747515d45b1b9e0f255b411f832e9b3db6c4b33fc112c224346d2355beef3c57a98a17fb06d9e1f092ce194d37)
(br 165
(br 154
(pk 7 25 0xfd5309f96d56317cc71b1fd2c3f67be8edc2b930d956e095a6f21c39daadb0d059546a1ddd9f0ce9450e4f077c5883c3350a64386a8a76a1d9a5c8820b3c149183541f62db78df58c267cc36e27)
(pk 9 27 0x1fd44369f36d3a962313f3fd3446830e8d4397564a1caf33fc9449cc27fbf2fedc1d1dcba14db917d23249d4af6e275f96487c33e47efa08caf609d4b6a81a46bf24975b7aaa52190d5e750f2537ca684ff3322bfb63c39c5871fc91efeb107c8b61b1820d4bb1f91823051a1e7d3f96848a21b64a54677d168cbd0cdab0b24f112c6a1b7eadd047fdbe094ebf8a68705e5bc1a85f119bcaa8a9f138b692c37623f8fc1abf56ecd7d43f04553f229c8c21b65d10a65ca7c3ccb1fcf042fcbc22f914357185a410bf624596cc33e15c5a2fc3860658ada5525a54365b6a641a1caad5059615d6d58cfcc3924a7821abe8a9939c5b704f0c16cf12e4bbac6c77a69dd351bacd71b092986064151b45ac97743fe73c5d06ef62b7d786455ba0f9244e43e391a5895e7f847cd35fb47ac65d110fe44cf21d8974eb544a52c585e1267df93c57d2ddecb4d44f774fa1103e8a7f047c6c6b1c3f496489d6e3f8fe957778ea1d886c19dfe1ccb450b49e16cf818e157c3616cf89e61277e88c77b8dfc44433fa994d4a3b6c4af27b706c0d21ebb1a19d8689e2701ad7c98313ea2c9653504673e9f9fc6a21ac67c3c21fc89ea36905c65b59e035fa77dbd88a60b))
(pk 7 19 0x2be2be187db8d75bae986bdfc834cd8c8a0b2c446d7235853b83d6316ae914e826fa6b9fafc1f4be3fdb82d85dabf249b5af1faa84a5511627f5d2c405a197cb33e89f6e3f1f4dd6ae135f97a9475f61fcb7f91743e64255584b145cf2671618a1e864509a0d7e9ddc63f3f91a1f)))))))
(br 105
(br 165
(br 160
(pk 9 35 0x3625897f27d5b9745221c1adc5e0da5377c873baabb4e2b2f0994da5de66a3532334ffd4469298d40e70c2f5553596227e63e978b0d078494eec2356df6d5b918d92f05e6f08cb93085e3661c96349917c3caf37c6aeb1abeed16c3b298351130a1c6f9f860e1ba4869666f79921b47b1a33fa8351be4b64e387ef577b66294cbb55f58d9add974b68b78cc708adde20e09b6e110df4b07d881e0bc3105b5547972dde16e09d49ea37cfc8d58ca9eacf4abbc1bb7258a6327d494ddec346f4186d9a25e96383cca6cb4aa1d6246cd408c621b0475e9a8b507c35079f6ed3b40faf083bb0914b2d6e1e494e09d563678e8bcc26705f22c681f2de5c96eba16fda8c478b846a0bd0e990630ddaee9725b58257b8a0c5e261308d725e21e4cd4116b74c84a3c0346ef864cb68b7e6833adbde4377b352c17888f586dd974c1e30721d85bb4783eed3efd301b3ecfd2d8defd4d59a758c5c6d6aa1a57e1b0616f0fc33d7e1218d4da84b365407cf6971a1c97544b2356e1ab8cfb557683d35fd96e12edc6241ba83da5deab623c56e2995e5ad3)
(br 154
(pk 8 23 0x4b2dc6581717288234c2da34aa6795cfc2604d2c6a557cbc4c21fa5ae40115d23782593a8624a732d43b8ff8ce33c5de5ca559411b4f6ac99108b713043678bd357d3553426d75b82bf1a9a9a93137f0bf62e4e610d088de952ed8e1b61468f106275234b308b7bc53c5351bd06ca11bd36b80eca6fbbfab94477c10462c997bc557c11ba8636a9a2948a8993e09975736f9864696614680e9446fefe618875aa23a241bf84fdedef04f05f5922b92e2c65f93bec67681a1f)
(pk 9 32 0x3710700dcad33be5bc870d92469e1b855c932d2bc2f07cae0bd0cba06d1a6af83f63334b93780f9201aa215edc073f098def51aa0c77edd7e3781b69e532e6a1d92830988c65698dec941bf6ad07e6a08c9614768384c2f8630f8c3ac9785e14c2bf1be866929cc7563a2354d4d30624a34ede1d95622585f90ae0d43e0d4860ee31bbb882f7d06bda837cd51b899265e3f2dc9a768ae9355188ec30b4088394b716add01394d2c2dcb08207ba38fb5f4dbe61a7fa7083c4f4c470d0a6988997619c51f24b0c70420d44fc961c8b33d2563e3658b4c2f924810b6ddea0dbbd964a6eec39f274c2cb25d899a8d30aabaaf7e439ba0fdbb25916ed678e9aae5d1578de22d5b91afa49e9076fcb9da85c92dc39e414920da5556163689275a7c9bcc2746a1c62338eb5967eeeb5758d9eed0a633b486b9212243c3c21afc88dcb0a6f56de51aa55d21dbfaf0e95f443c169543c95265d5cab4b6add236d58d64b49f5ea0b94bf32cc13f25822cb7887efa25db86cdfd7)))
(br 178
(pk 9 31 0x29a4b4d0185bf522ceb6500f3b4afc0b1d4c89ab11ebbc147591ec965955c4d0958e1603c64cbbd94161c850c36ff1a083a5ff38f427c6c938d55ce7cd25b1a8170db620955f0965e73a1dec18ede46b48e53cb1cda50bba48d46d7d4b128ea4a6c196696b112ce6dbc07092984aaf7d7c8084bce6adcd2cbddd6965219030047e059ecedade330437c3b290886883105de2097cf6a2ca960ad3859a268c1bf37c1ad6f93b87d46a59c65f58986fc1ad78967d37c51b52c280bf39574098f57eaf6958a1c3a35a6b288dc20937c21a0dd6f9f4030b134f68f2d3bd7ee74818f50c3c1a8fa6694d090bd1f7a703488d86f1a9c7963ad27e09d8c7586a04a3320d75702ed41b8730d887d1bbf1e27c968f5363f439b68437436fab131b7e2abe13dbba1eb8f4a587e1e3ee593)
(pk 8 22 0xfda647d20d2dab86afd94d99079666ce3789b89f5eca36e5896e60d3c2fd97caf1b07aab92df69ced23a0de356306ab2c32624ebf6c73411a6a6ac4354a0f93242e738a46b347b875883c07cbe7d9cd4d41b48ea4cf16997a990730d78f7df0c24c6c1b37f1a5494c0f698ae37c4a84efd88370eb186fbbf08969106b32b143aa95eaad31a70637c9a48d4d599c6d3499e20342f552cbb5a4f6992cc7482cb07c860cc30e3da5be88fc27b094320ac4847a5f3f)))
(pk 8 33 0x38d26af208c5b91f51a7146e1be25f189e0dbe9a72cfcbd7cb0bbc8d2738c3c829626b0d099dddabafd36a5b4ee1b01aef1fb358485fa7d4fa1c973e4c6b64a63a706896fa1fa084e41dbe5e9e9a4dc4ce956d6a4717f44f028152f24123605550293d8878a5f78fa264ce6896053fc27793be36fc1b18344b5298b243f8c0f1fe532a0d221b2589f9656cf29166ac4360f78adc176997de869961a833ea7ebc4b3e9c75b305fb0c57a9b4ddd5e1fe543ac41e1f853a636e4d2dab5967798bad9f5960dcda0a793c6d5d5e66e50287bc43fc2270840a34e2fc846b3425e735fa7c24967e6febeecba1a8c6cf)))))
(br 162
(pk 0 0 0x0)
(br 161
(br 135
(pk 0 0 0x0)
(br 138
(br 111
(br 154
(pk 8 32 0xcc31258fc22ce9069b52c3895df1e3ffad6e93eab5c85f3045784ca59f4c86a905a8b674234882375874cc75e1253cb16730206275ec19c4f3c15aadce833aca9ad6c9f03b07de1316f1e68b34b96ad536c38535ba2e72b6a515c4eff5eb9e6917adf60961c9696d9e33d70399eb92e2e74fadd2707090eda90a663e438984636650385919c3a5b6781c8fc36aeed482d8465ddb53ca6d66ab6f58c833834898f9715e86f660986456ef56db3659510d06bdca9f3776d5df542915857ae789f4f6736792a19f6194fa0e9e4a947bc054d6de753a196b56ad4fe6b9ae75a4ccfa4abd97af28f3a61da99ae9596d95368eb478d836fb35ceb0139a6d168651f06692b27f3e1db35506c46f5d39a4f64a1f)
(br 157
(pk 8 27 0xa219e446f6ba64d7b60933093679ec25225d5eb6fdb78aeb19dab845ac8d7551ead25175322342ac5aeca07fd89fdb35b28d9effdb5c0e043721cb96daa47526721cfcfe2b0390feb34c133a8531666ca8fa7ef8a57a993595722c05dd0eea68ccea4b50335c14871fd381f1656d894f9455aa4aca71be79b6935d799b6919b604233ca4545a542c6b8105246d75491250299d1cae01499524b03a9cc5999ade6caaa127b478c82bd10fd4e15f6f09239fc189ba48c79ef6cdbaa08b0da4429815755d736d29b78cc4b234ca6aca8f42d26264383c3)
(br 163
(pk 9 25 0x10b6dce2ba7c3f06484f6d5d9f537d36d1a37174b221f6cb34f24dec042986396099a64a72d80e15c0b2b3c7e2fa8b0982b6cbf08fa0d83b9e1ce991a3f1f44c130afe374aa7d84516fe8b762050f84327b25b7bc7da51f415de6bd23c895f51e3ad740f23025263ac5999db36cae094a751fdec0b5c5d8c8fe0e213e9f8fe1316c5d8955dd3c6e8dead8be10d02aed2194c9b69a6ca133a0ae3f6aed284d31bc740e872444fd6561f864270ddeea6b0949b5c3f9f15b9c05fb3db6f0995327735e7fbd9e5c9098a03f3e6f365a6ad99e2614d64cf8f1de0b587a2bb78183e0b65ddda94da7b6e0bf669ab6324b60e8b6093ebbdae9b4adb4dfa7fdb3bceb057de5709a3c7e01db17d9e1443875aca18e9f44f6c37dba99254651e43cda2c9b90e0ed7f5823ca054f8ad97a69c098500cfa18dda5356cb347b1921e523413235b271709441c023f209f6594a53829b527a938a14c0e7d1b84de612a2d0cbe36cae871e051bbbd9a1fab)
(br 166
(br 96
(pk 5 12 0x11d4d26fda45562c8d9570c5a18953a7012ac5b)
(br 60
(pk 6 21 0x1d51e661f434aba434bbb64d66d1f4a473370da9911b0cdd31ebbe1473c2ff615909a6468fcbbbbe1b0b637b2ddecd4b607)
(pk 9 38 0x11f4e6788dd4b6c2d7bca76d49b7e0679c186e2bead4ab2f9b74f8726af60b66d9a62b86f6a1b7270e1745f16bb73bb9d4f0ae916dba866b1411d5230b36f6a5e853223d0db6b1e15b4cd3df3dcfbb526d9a736843911b3dbd33ed6e90f7a8b662b6da53531f34ff6439e64d76c737517d7662d747342cfb3efeca2fbe7ecfbde588d9215d904d6ef8712f0cf49b79e1d4f6a78ace984c3bf6fd36cdd1efbda69c86b17e84c39bbb0d4da43a5ef04fb2e808ce237ca6f0342d4452699ac911b3dbb522d54357b060b6146ba185c150d5ba497d38fcea4b93775585c85a4fee71ea9e5c4865f4dada90e363398f9a69aaee3dbf60e046f4dae2919d4f29cddde67b47a9e5c565e48c1af2994c0c9a9b6b2ff0331f0ceda916f8314791fde42ccc8f6d4964572d47bd220e444590cf7fb14e6f6db4e1ca27d8097586a0c16ddf2ee0719a6a6d48b7cdddb52e422d1ef034e0bb5263f2d9d34a9d8b21dcd0b4daef91ca7864692a7e43a11b8d3073bcf496d35330f69e174ae1bb350ddcc3795714b485f58964892db2952abd394e14e9896fe5dcd376a487b17ac7a2b0b9df2da6d2d218ad3f9a21ba935832ea44da908c33da86d2db349f793dbf63adb31f2e25c81cd3aa014463b621f)))
(br 112
(pk 6 23 0x1d3374cb168609ed80998ea5b1bc0e5386e6f7ec387534f96053d256110a64d637bbe4a7b16a1f4906d30ff35aeef04dfc8e2b)
(pk 9 32 0x3a87051e32d5358d3ce9d393e6ecd02e932c6279b4ca76d809ec8e188b50b20b4ae80d34a581ad770e13a7a555b4f8dd47b348ed26992d0853ee24b2159ca21e4c997d6d92c5c53c39f4ba8f6684d5a6992d8691d3ed2f396c659d6db48be0a85a1e1219ce7da7a64260ad3df1ceba9419fbe83556db5728b571dad6ccf37d8842606877c3e9b42d0c5f0a05416581d9b7a02f7cdc3d32ceca841b4298adba2991d419f6d5c6ecdc3490d172f47d8503a8929f90c143776cb96aebd38a13c279b1f539987586eb53692b9c83b13bf4a5b0b82dbc7ecf0dcf97a3b4f19c3b0b0bb9f861d90d7ec6e0c1cda6b8739cb7c4ee4b1fb4a173e862df16f5ba6b50d21cde9b56233896fd8db0dc261497944e79f3a961a6ee837ed772b50f9a0d83fc3decd33c7ecb6691cbeb903a792b57ad5ac8955c5de9797ba4b9123c6d6ee5eba91733821b877ecf925e2df7ed36d393f5b0458a615ce64b5e91db36919c7516c055b16f9d30bab9678be2b4a15d0f0e52b78116831d874b63d51758b7b6643ae2c356ea978ce6b0a6ad9cea70d929f62df6af940b82bd6cdd762260af2278b5a5c59e338536afb5d7))))))
(br 117
(br 112
(pk 7 28 0x39d3e8c18dfc1c951e03e792c3a425f6b8c5f7a18b9ad5b21e5c2fc19a66497c69262643f99de7e6103e687e6e62e54c24e3163d69a30a337bc266b3bdfd1f1ad1e3198f928be3a425621f78dc7f050baf55b1b8acf52d81d2a039f80734641b850dcde7f69a7)
(br 102
(pk 9 33 0x39c7a07c2fedbf67c9fab27d531eb4cfd5b6543493e739f163749f374da4390f2e0b7de3bad22fcf8a621cba6d8582bce0a62efbd3e87a07e7ca493b14a8c85f1bf7c6dcfa50f4fa029b4069722ef9c822ed0687da94ed24114c6e89fad3ec16c94c673acd7dfcf19e15c643da78096d25b56ad91ad064dce497bf61be924cdd046950862e7d1fb642ef19dab52ecd784da8847746efd2bb492fced99f174f45f1956a3c94d69527c9d85fbaa7f99e60a5c04aed9a64348ccfc33ac4fccd1ab495df3bed6fdf989709bf47a1ba5819973f365dd9b04cca732774cfa755616c8978a7970dc4d85b38ab53ba4d8cb64bbd22ae9ad9f05b1ba56b6a759ade28ce9dd22fdf7cfb3be62cf1558f5ce9705b19ef2682621d23774c55873e7ee85356c64fb19d0e1fb29add13a6d17d2aa1a0cae4fa0667cdc92f033dd3d0641f19d2f9e421fb64dd6100ba60b6365e8ca7b69ab644e5c9b682690fa4555df7ecd66dc8693ec7c2b82a1a49bec3633b0d24bc16c6ea5d55c590925097a3d54570f482d95e92b98e63b83345b09fce79758c19615d2ecac4fc7b666b30a536cacdb9927fcc6cfbea8bb27e9c645dfed0b04f3d1f)
(br 100
(pk 7 30 0x2b555261df34cbf67db5dde56f395acd377731ba2b0375a832df3c520c90d116c22dfaea21b07b2ad63e9d4cc84bef37433cdafdc386d4906eb4da059e31f0fbf66788c29aa925e4b17c9c4fbc845aa8c9465d6bc39d79ac6d17c936ee4ffa69c119c2633ced10a61be0c83dc118aaae7335de5b355139f60fadd7eccf1ba27990fa879f19bd1f5de7ed2a18ad1f)
(br 82
(pk 6 21 0x1762b1b91f85faab694c92dce0fbf6aa7db0d17c0e1ccac53461716d099e8bda7739ac26d983e2979aae7853)
(pk 9 44 0xc2010de32934ee5dc9656a1a44e66b555e9724b6de10bfaefd308b90e038ca0dabd2585dfa9917cf5b214dfd5b32c518741b0d7e8be0e9956dde7e371fc5e83e14221d2478a5ae5661cd00efeddc2b0380e7ecd4b78d02f843fcdcf00ee73cb2c64846f18c19c5b3e9c038c9d6d9a44f156ddf6c8c642a75567a190e6e5c92c07410646db6993ba2b4c9ebf42bef308ac5c07cd0a72a0dcfcdb869915b3cefa747c1be35a5636a6436ef31a65377a5f1696d85532ab90fb22ef3d5b17d564b7e90b347a03b08f5ce374c910331a3661ee98bfd33d57489955e352d8b53ac5f3a92206dbe6379c06aa6d2bb9af5b2b643b1a07eeb3c1f4ca9d721d6add7cd3095906def3f19efa3f55b48acd575517c8429b355b2e72cc58676a0bb4ef26bd4898b60b5c12eb8da9655752f7bbb2c37a786fdd01a72533c4b686dde974cc39bb9724aa9b4a1b5faefb355b0a6f355908bed937cf84a9ba773167e6ee15cb6cb12df67db21b669ace99087e7a3583b5c129fbca715f3bf5a4cdc26dbfab62656853c1c052275bf6db0c0cadeb19e86dfd3247c3789bccb6a55b30ec6a7d9f35)))))
(br 113
(br 112
(pk 6 20 0x123b397dd4d69e18cb4d94b2fcbe4724e1c31c1936319bafd7f1598b3f2543126fea79e8dd9ea7)
(br 157
(pk 5 21 0xfd25b74326b51b1037818858bfd2ea9fbd0eb1239df26370c71e2fb3d0d32612b)
(br 96
(pk 8 23 0x3bc194726a77b6661a757e8e1b62e5c7a0641f679d864990e326e1ad1c631b8f58be70e99f2f5b17fdf7a4b8b5630f6197bff564ba1d9f84cf41a50a5e950ec5a1b3d272e251293a1d6ec195a633bef42e32e52fef3a49b5eb89432865d1d2e22b73b0b3d7f463a1183ecf973d8cead0acb4fe62c199725a1e0d0df067e92cd8ab8b253f0b495e2ad98bbd0664cef3d1fcf6ad58db307d475677c3023f8464a125907d46862ea5dae31a6acf419d2f867a534bab4e92ec592e4eef15d533e4cef2565c76ad46558f7fa85cd84623ea98b3bd1d06dc8c8083326cf1736315968dc111637c3a7)
(pk 8 33 0x12e5185d02617152d83e874ba6506fd1bafe41c30a4ac94b14712e322b23a3cf64a62b668343abde4337538c7c1d610a6793ecc508c1fef134828335dfb433ec1f41b66f6c5fa51a12e41f4dd07cd7266f4d5df0da190b36fcbb89afd234b11589a497e16cbf984f4b15b42b2f9ab82da32b439b8ebcb09c6f4e1f4b977efd06a70d9e487c6bf4b7506a758e38f4b15fa62c6b1c6e0fcd464194718e5ed897123b1a86a7158cd52fd2b2f4f308fd2d85308db33ec32cd07c4e8323a9c369a946a98c3d430f60d4f5656c318f57f4fe710f4fcf))))
(br 90
(pk 6 35 0x51a35d6c91a3f5bad9afd7acbde62ccba783bcc4d2591f47927fb19d0d2e23f223acc65bbae3bbde2634cf4566d850dbf85faa4bf3b3d3eab)
(br 112
(pk 9 30 0x91419760ba4323a9b4d79725da63c81a953a964851e514da5a3ec9831969c54ee37a551e05ef372b2e5facb1fa6a4cbbc2e433de359bd5ad71d158fe4c2bf30f4166d0470525977be4de63d0f66d43885468647dd48ce83029de3d931924c269dc6715bcf5c2e7bd35432ab9bf6c873bdf47af32597fdf2ee43c818decd4b6821e833de593994726428654b4c991753263ef14fb098ce75ab5ae31a0ce8b4e65ff9876197f2e04fcc29bafe0acef8f139045aad4b8506fd28f217e8dd8d3b4e6b85fd1edab4fb5398af34182b6f8dd7f2fc5bb7fb621c687a6ecd4a8c9aebf13fe946640a378f18d9f7a09a9dad3be64822f972379ad4ecb15b4a5c9647c32cd7f256357aad84db37989c6e0e7fb659acb0c84d320d7b6cb0dd427d6cdf97777c6f43a9d07269b5fcbb0397e42b7482476b9aeb4bfcd21cc54ca6d23b340f7aadf7bf4153352e4d6d70cbfe9219ebcc958d1f82a546f4f)
(br 91
(pk 6 19 0x1cdab9de5a6dbd8acd5e8d16c0a47597e87f4755c784cab319df8d658ffce15e96bb3d4f25)
(br 107
(br 101
(pk 8 24 0xf6a9314232c95716c7e4b02bcc6f2125bfa5d06dc1bf5d0c854ba0c96736b8a90cd89b76e84ffc19bd264146e92a3e6cde794d73fca90b3694f47b29b3d26e19ea9947f0ca3c29e7066de90cebfd712deccdc7b971aea93a9cc233ecf3db3d98a4a834b9763755a78abd2b257065aea22ec32149723f564bb4cb294c7f17e1433564a97419a6bd0f9a52e4b852c9a655b99693b98e09dfbf8a9956b8dce8548667703771b4fbfe732a54c553ccbb8263)
(pk 9 37 0x8d7f09b0d2da9b5546ea763af4ab29d2e9319556ca6d3e9ddb104dfc28ffab854e94ee9b55b6346e4ac709f39a6956b8ef2a85193982b5c147955c829b358c832aa0abab6ac77cd64cef04850656ed582e0eae7da0dc0c33929de81f9526b624d49c9134c46cbf38cb4b907ce320cdf89d2abd26b6ec8c0ab697fb824bd6ca22611a325f075fcf6862df07c26bd6344e633641495ef09b2c8b7dd23419c55a9264e4ef2ed218f70454f3d382f853ed552283d98fb6ae9414bff7bac6975ff3bb359674caae7d925e7d691737e835e9de86d17c4597f6eb70433af942d2518c0fa9c2b5dce699f90e53aaf2afc261afbc5a8cf2616ff9846658661affdb1ad28fe86829947cfd4b8b5a73c131d5543a6d17db246b352aadb1a375390ca918cf609ca80d77cfed934c75ae3f13f7b3c95ced284d2b12c49e9e32c5f4ee5b44d3e91ad956af59a83ca652756d2a992569cc689cc6cf32a9d1f3bc262732a54769e1c87b124d08a97990b4c95a78dcde0e6d35637b34d377dce32b11fa4d3689c2655a3ed74b))
(br 94
(pk 0 0 0x0)
(br 171
(pk 0 0 0x0)
(br 88
(pk 7 22 0x6ee78707c374bd371f79c29b78e53ff5561fe90392c6bb4d5904840e1b3edcf94699fcf03e9135968ca87ef26749d21d9ea7cb83b0ee77e82952ff0392cd7973f5ec9f15e95d17b94759f1e1d5eb3d1ea303976d983ec73ac6eab53cc6156f7de8f995fe9d35)
(br 99
(pk 8 31 0xaa8dcd787a70dcfcba992ac29ae5f27ddec6976974b2ad3d3f54673597763bbcab552d2c8bbaec3822de5d6593f6296cd31bc523227e1cc6ef83dd52ec025b4e46b1cfb4b6272ae8ddf2a98c37a78a4ac193f4b127dedf58e34d63de2ed727d95a630ddca1bb53a71491a4b06ecfbbcfc96d335621cb66e746517eac5dcf862a7aa41f428a6ad6d52d9965f54c9fc69772e477562c72e44f3ecb871f5761d971e2a2cde58b4ce9e793eaa46bf4bb1f838a909d2e7d2ed6d0ca9e4b8525f3d328592ddf148ff9cab9a15f98568535)
(br 125
(pk 8 32 0x1526bf7432dbcea85905fec73fdd31b6c92c778eb9e3e7dab5234d797519fa469693e54c3e536496c7378eeaa53efa96cc683697276ad55a74c6f20808dfce9b1c6e1d7a4ba98effd951fc962703bba9f51b6618a93eb5cb296d8eaa4b4f9f9b3255525654cbe376d80cf7bd89d8e5901973ef234fea93be18be0dd1ba982ff7b6ac6a558e47dab5135ad53e37873bd0492f3285b1ccf6564792d7a47c5f7ed55067542df4374e65a45b2ee5c7f15d185)
(br 109
(br 76
(pk 6 22 0x1b3fea78664ff68347b645a9713276891a3f95e1d5b32952565d886fe734b31a20e542036a941ac5b65fc56cf634879c17eb64e2165e3bf46e9f)
(br 96
(pk 7 22 0x145e2fba11a19ecb21b6c9d31fa54e639a0b2c7d2b7e83a565a4b9cc75fa54d4c3efea3ce654a19088def1bc57fe3c4d72e4fa37cf8e7966e3463ba75ed53136fa56438d0e66e9e2a342d9ec7212a55b65b6405fbce77aa686fd209d323ebd258bed90a69dc846f1d7f)
(pk 9 31 0x3ea8d5ada9ac377b3a82da5484572a5cfde73af43e958ddae31a5b17cb9c7678eb2c638c93b963ef639d2e8cb72c6b9c147030668db5930187194eb673b55cc6a4c5307b3a6e9de5acf6ae0ac6809525f31ac76d457aa31cf836e986eda91a7d3818757602cf63492f2dacb15a8b54ce99bc0ac64370e6aba869d30a6aacb9527d2641569cd9ea99760a7e15a1a789b49319ef73c79ce0ca4d1e2fb168615ae591bd531d9727c5a2b0923e7d9ccf167a585f6cbbacb208de8f16aa64205e72718e271bb86e8b50ca96df7f9d1b89e7db82e705b21ef06f2b5321c6e36cf0ef376b53c564efff209f416c854f0a35e1c36aa2796c1d0ccf8ae0b6733edfb053bd52a99092c4e051b553bf9c8fb3c46cb4bd88c340b626ed902a129ee99542d89d3692c192a59f1e054102f38c6973e8decbfd0827d73b2c6c7e2f92c87c75eaa853211bc75fc105cfde14f6cb21168be3a379dffa7fc39524b9589d9ed3)))
(pk 7 19 0xea0dfaf358846c7498fc6b877358c4d79f3909fa933e8338b25ce98b74de649c1927367eb65e6a6f748728ac028358cbe03926ef6c8de3a519ba08fcd35cb0c072182f98eb9d525887d5119ef96caa1ba151f3fc872bdb))))))))))))))
(br 189
(pk 0 0 0x0)
(br 177
(pk 0 0 0x0)
(br 166
(pk 0 0 0x0)
(br 123
(pk 0 0 0x0)
(br 105
(pk 0 0 0x0)
(br 111
(pk 0 0 0x0)
(br 153
(pk 0 0 0x0)
(br 133
(br 117
(br 113
(pk 7 25 0x2c4f56320d1b2f6c8f463e70e9e113a1d06d90256ada0f596b61e4bdf90b27f9ea637437f743d599cefa0df7173d9bce278b7d55ad50eeeafd626b1d0992983cba9b2cd9e9658e5856c26180237b56b849626e7cadabba836807352a9a8273e32c1b7e873719f3ffa334dc3a7ecdc261b7752d2e4a1382dfad92f87a1ef3bba279f45f7e86abf2ce65eb)
(pk 9 34 0x77413a98b34a4a6d93e8f44a36374ee9ea5d9e9dc5bf85eee950de82ecbc1ba993bcc935eabafd544f098e9e22706c26fa9b6c59a7756e90692e614b32982da1cfbdd4da3a131bdb24eef1b14d8f40fde12d2f84d695138b7d9aaabf3c47d1b37c082cf4184c3255ff3cfa1d379420cf436ca9b13b089e6f09a169b59ea9a5f2cdbc77c1db784f38f7f45f32c0b03b346fb28068c6599ac0b3a61bf5526359d1d734adbc4310e96bf4d5d29e9857e362ef9c3c177e79f099f5206268de77dce7a37427b097d949536870a07facfdbd33086f934bbba4b4302db22b614b3635b297e7039868d57eab3e03e686f97506439f7381d9aaa7a1bcc2140e3759ad98725d280e94c87f59df6697c1ae509e91eb0162ba7d27ae39d4c83d217c6209fae5afd1ba950362df9fc21e29b39d1ae987bc831325a96695d7e9d15b699f0989e7327f9dda4f9d41b57e56dd32b66e95bfd4a95bc275b6f3c83678b7dac9f1384bcbaa1abf6d8570426ed3582d8dd0936f86735dbf614820737))
(br 99
(br 107
(pk 7 23 0x1c7df00d024a5eb306d72f80e266b09fb4a5e1376d160622b83792ac2813b2e994d97246e69412ade506b9665c984e73992e8eee3b32b75e9b6673b5aa8ae06b32b75b7a1d96d9bcb5c965c8555a994d364d8c4e98482c2ceea6463558167d8eb6d7af4daea315c5f2ea6c1456b325d360abd13c674192fdd4349835cb39e649637cf)
(br 159
(br 158
(pk 7 21 0x3be8eacf2fd774351de3513907573e35df84c15b30085d1ac9acd626b9adc6c757e6a1c3be8c18dedc9666e498bdafe32b2b6976e414a3ef75927b67ad3eab439be00862cf49906d7ada8d0c83af12cb528ee4ac13eea5d8eb11dfb94bf186a872786f95e0e733d)
(pk 9 26 0x32a0e4f2c833a873e81efd2eac506e39f481f793f0c6e874df21e127c1d3163bd63a2d53554c96355f28359f589de1e7d06b0f9648b2f93e6fcb85f259ec7522d0d9a1ea60d0d22c07ef8627be31ecdf21e50bf850e7a67b6b8ce91632f07c6ad9ab17e718391afd6d50eb1ef1be276154c96ca6e1ec1ed925830e9be5d67a1c7af5b6c350a0178c83ab1bb6e8cecd2dd02adb09d31be86f59594d219069456599edb351d5964ee811c6864bdfb881ee30a17fd60577b5d55b66f3607cdca518cd6aa9758829f5063a264321c55f79759e15c615c39b02edf589df06ca1a8ea5c6f93c87b2bf77db66b93972d983fdecd297956963d0a875899e6f1ba1c5ab438d4ba4fb2f08098435f58317783ead15db30176a41c0f21daf9637e5c18b5d3e6e3ea0c9f668399ed991a5d668ac0f7e5589f1c37dad728dd30db125e1c6ec3541d41a1cac86149e559573e02875684f7307d9acb2e8dcf6863d51b3d8487eb9b79))
(br 83
(pk 0 0 0x0)
(br 165
(pk 8 28 0x1de3d8d553635b24b1dcb06bddada7712fbc6eb640b73cf93f8e16f8d61f7e4fcd41eeb60f840792e7c620793f9b0c3a4ff3a6abf02d87be2b73e05d88ef7b1bcafb1b58e1dd2b82ade594d5b527f3d5325f183538c77c8b0fcb4a627f35c65f07d3779fed13898571d15f26859e72c26b1489ac0b439906a1dc8d4d562c22fe507a7846a831cc9ddec717d9e37e589a25e5254327879cf39bf69aa19ad231d37ccb77a7e1c2777b0afc287b43a659f97eb)
(br 158
(pk 0 0 0x0)
(br 175
(pk 6 22 0x3d6aa598309cdede9161e78d462b9660f0d4d73612db20ea8cedbe3ae7dbc2fc1a09049dd13de4d633bbfb7b9cdf7b09e83ca774e9e5b7143)
(br 171
(pk 8 25 0x432ac2b6fa46052a83e4efda8b1d246126b8aae435e0fcd8168bbd3bdacfdabd235b2450fb40ae5326c876ff19cc0a9bd6a095507c0faca8ab627f19f67591039b2b7f6fa1cc7cd67376c1803bbee7bd1de35f8bd831205737e8f79a87f771df0905419095b64838763b6fbc84e13f7d88637097d0eefeea7d8e7bab656b554c7ad9235eee1ec9cacfa5993e74598adb2468573856d67782fe8fb6271a0c49df9a1e3350e5fcf9df423bdedbcef85091a936ad9729a8de2717c157e0d7080e2b6b1d41ac44c31dfbdd2cd08ac058e9acfaefe305017df21c8c27eb)
(pk 9 27 0x2f9592c0a240556440db7c133d3ea76f04e7dad5eee10896abac4070dd3beb2ad5734838341885f8337ca37ec1475068ac4f56fc3156af22aeecbcb343958ea7c2b13d9262d720f67bcab3bc14ba55c1ebbf66b551be519ac1cab3a057d0173878ef3bf5e6f2c418aba5e9b9f0f28c9cefc302ae46ebd621c2e102f38141651b0b8a218780ab41d5420cbe55f79df5b2b5893c37c744f5d155a8495a7c4ecbd91aea39f03aabb5b2cb1abc8144dde9d6af6afae6b16a77bbe6749aa814e85bffb1fb6b89551d4ab8ae4c6b7e18a3efcb2ac0f1859419745f3c15fb6d0a4a677f0d58c0b3633906059601f36ad03cdf4989f5c73a3ef0ee07ab4b977cb351b352642076528cad576f0044efd588afbff652fdb35c77ebc1bf6dbfba4dabd9506c2dbc2463775b60715ce3a32786f61138176f7efd67740bdeab1becd6b024adeb130d73635c26b216f851d32f6c1ed5727eab52819c50909c1a0165f746a15e562776a4fbcd6dbdb6d6a121abf6cb6684f66dd))))))))
(br 107
(pk 7 24 0xf03b358e3784d0ed901c82422707903130799e73ad8dd0d8172e9a95acb8e4b93473cba6d6654cde4b97cab0b7e9785fd12e0bfa1d0f74c0be506bee98d35bb5298df08ff65d064b81a2f83d6306895cb0c0fa2ca3db4c8a4563d)
(br 89
(pk 6 30 0x41fd3d9ac258e795e80de76cd2b3c674180ac584e2b6f7753627a65eb1be862b0df7197ce637)
(br 112
(pk 5 23 0x4ff78960b15c740e69a4dc6cd1b9ac269a93f7ecb20a5d842efd4386a7d)
(br 114
(pk 8 30 0x1069f4520b31348b6ba46adfaacf1498291846bc8c5df0e0cbaf50dfb4135a56de3d55b2cef7be70916809ce3d3da81b6f0ee292daa36cb8d7e3296695f4e70f4306ea62e185de4e1f5c0eb61325e462de6b18d535e8485d292d0c7a4366b652612176dec24b3ed5ab4670116f74863d9b2ae643f616cb3153f542313d26b1af4f61565d8ab87055be4fba8ce3d2ef9dfa03533dd012eb3db79ca65b5462b8b5cc177ce292da0286945a976785)
(br 165
(pk 6 30 0x65d7a4d0c5270348195e94a06d7de774d978ae7d6c9642e1e43cbce08c967d2515c75552ab16c84c0b138a65d8dd41a38b3e2f9b781d9a176537c0acbe313c4d438de41)
(pk 9 32 0x12a6d4675078514a4cf6ca8765a64e283e075f9e8566df252f8169313afc09e7bba51ea195b6f86fb2990c9a1be1e933e96856f10df5d854d40295c320b3526370da6a274389e7b48d0b6c8f6ad975327f9c5d8f33e2faa6014fc31d2d26cdd2182d461d2ee9520f0809a695264da4fd5ec90dfb4996495b20e55cc958bb8d8af2bcb208050c74143d039f5637ec75ec73aa0382d326f85f433993c6137c4a577e2192f19f4f685a8ce634e0d499753e26096183aac5a2771437e1c3ba94272b0535a4c3c7acd1ba1343afd3e27a64fa4db96411bfce09c6f8becb2b738dd1e9044fca159c784dfbc1be14cb668281536277ece74aa6c152b64ad32158eb5765a4dced35f8a985e338cdd09f79f45f1bc8230b8d36990d80aa96b5702c5f3eaadce0bfc62b4a318debf099e87a6e876539c9f8e1be21f39cc6f87a659e5d8dc69a7cb42673f1905969b034e70c7dd3be77c2afddd6cb3d0b0937d321320a6c6ffa1cf063d1cf06e60a77c30f2085d8520bba6f89e99098dec4861b17))))))))
(pk 0 0 0x0)))))))))))
(br 156
(br 135
(pk 0 0 0x0)
(br 155
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 179
(pk 0 0 0x0)
(br 157
(pk 0 0 0x0)
(br 133
(br 152
(pk 7 31 0xaedbd1d3511c4d9b8d3a908aa667fe9a623faca3c2d2cb11d09646e858e423cb9be1eb7e2719d7a7d8bed71d2cb3ca4b93e80b0bf40737da43c76cb80a0d26b1adc57de7a8a497d2f6158df3d0f67c591cbfc914ca388fa66cc35677857327f0e4cec202017b41ae8829f1717fea9b13cfe931bbbc933d33)
(br 158
(pk 9 34 0x1eb2b053abbc36f586395a4dfca5fa7d0ef74bb8f7388f6e918fe3b84f51bd602cb6686d3513a4756410a4f437f558c7f5135bc119c26492cbd6af9f6028376b6c1f9b1fcae01dfb1f0b1771de2b5dc747afd8f512c8b23ba81a46e715c725d730ecf946359de74237f57cb2397689c1f6987834647a3a46733935b6c1f15cfe41148d45ba3cb8144f9caaf4bb52bf20a10f41b8897e9fd2e71d02d5c7a462b9a7f52e6f85c0df3d0a4b394c94cb6bbad9088ae7d4fb9cbb5bb3426276589e7f20b4a5c350b9987fbf02afc9b07c529613edc592b95976cb6681485394213c17d4371ac2facfa0ac9e6b2c88a6a1b28964226eee73c59aafa5b5f86feb359d40e7d41a292711ff447139341d58e56fe42fd4d55f1383b8e43eb2cb35a60af49be3fcb8c6fae7c93149fc6a3c4cc2e19b9c6e473e86a85909642e37ce79741cf3d61449fa5acad8eef98a9dcddc6f41a26d74a8d77e9a9de8f2ebd6a9a8c22a062eb9b59475651c1a932acdeed2af5cacb77f0a7aff416c377887f9b5ff74b75d8770ac2b1d0aab37cd2350df1b0ac35cb0773d03ed7cd0565d3ebb5261a853fb4c7f410f48266172d)
(br 195
(pk 0 0 0x0)
(br 170
(br 101
(pk 8 26 0x24e6d40dfce65caadce372547a556ecd1391cc37e177c241946d30719c299df8d2e4f156c6e5127239298d3d58f85c035acb1327851bfa3d7af5279a722634df127a7d634c34d46c6f745fef694189b30a50ee2951a0db2e7ef15c9cc32a47668785164f779c539a4d4737b6cf76ab522833ad2637d47a5eb34fa9d308b6f54d06924526b93652a31d679cc3ba4dce3be2f96bd49e69c785c813d34a388f27b3dea83492f5a8d26733651dfc6cca4499b3acbb7addab748e942e9aead1bbb4eb41cd9a6834b49213ce695eb4991deae79185)
(pk 8 33 0x13dee3d06ee9a6047d5cd232713d63099714c4e639fad7e788cc1e1b73a3dea1dd064daef78eaab3ba53463ba957641b4e59a5566732cb4735184c85a59627739a614999b8663f66cfa918c33e917cbd49559ead366c797e0e69a320e0d1343a27b3645ce6f874d3eb15d9a932548c2602b70d484fe699bc2e2e984df147ea74260dbd83a5b962ea81c986a17eaca5e940a847f1732f481fce7a7746f908dc352569499773c08f07f57f6597237bf0989e67e91346f19cd37ac9435176151c1fdde2387b986a0a11251bef5bb5e98de7b0117ca4570bb4cb8c6dfb9d6e7e85c6ea3c2010ba512b08d457dcc965c1739c6a4e2d41))
(pk 7 28 0x92525797d2b719f9d7a3a8e9f1992f1e3d15bbd230116f9f362396536d23d77ae9f42942198b97a2b2ebd3a30a43fa14f8cc1ed27948d9a055bd2e94bd4ba4e0c34fd4df01e565a3fbbef542d6373bba292ec36ff7e8b28ecb0a45d6e9716e823533d083552f34d2e944d8b998566f93c0133f28f4172d331a7deb71eb5d2b21239b81742c4c8f15b48119d062dab)))))
(pk 0 0 0x0))))))))
(br 116
(pk 1 0 0x1a9)
(br 111
(br 134
(pk 0 0 0x0)
(br 153
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 169
(pk 0 0 0x0)
(br 160
(pk 0 0 0x0)
(br 138
(br 157
(br 166
(pk 9 33 0x85974efd77d3c31192bccf52293db5d7a53ed94e7f85a0d3bdf5fa08d74a7b748eea4118888653caed972d796c43db9f12231c316a2db5c5ff0321cda3fcd61c145ba9868f873e9e4968597422b7158a5da9253da7c1d548616d8637526594a70325a16cb1726bede3a622b74ba21c34e4873e216c8820e932a50ba98bb7a10d272b5f65a7e9c091b78812ab5f8b60b50b55afe6060dcd7290e7141baa2b6ba7c0f9a435e9e536b2a6b624f9a64291af0261ff627e1a3cd6d73d91c561296c66ef4d5b60757d6cc58efd791d5616c0b6522e8115bcc0b65a47a54327c4bef36a6e9abcc6619e2c8e4a36e9cb23d78b33258b2ba1136fbc497a54258d52b8549c928628f5e92c2df0b7d1e11eaba9e19ecefaa234a48f2da7b359b52245925552b316a7330eef0dfc4a5a6e85)
(br 171
(pk 8 36 0x3a8515d0f6a4c0ecf3da621581479233578acd17d5efdb5d84138704ccc2202d5b5de0a45f7b644880974ac2a7b2c82a05abef29336a884146c2b96404fcdb36cb214af0295167f6d76548f1605b1027b31ad755605ef5528e54b6cf6bb35628e0e4a48f6e0501f324484d7ab2398c21cfdd4b0d6de14c6f2eb35959e9a8448eb721ec45c1fe2c0698b46adcf6f30fc5ca9b5ad591fd97957de0262e5b3b6c496c42eda28e62c841cca473188eafaa5d023948e5dd78604d3fb377d9a1b23abeb7439b69f95038de7907ac530aed495c36134f8df44f03b127f57217fb0ff0d99)
(br 181
(pk 8 23 0x3e9b5212ed57d0af46d8914ce4db188eab20c42a5736dec5395f160e5526b8f1675c7b62d1e92211ebaf5b8a467248fe6454d3b0964273c425d48d9e2b8844c2cfd8b8ea2a55e3eaf426e2eda3ddad719abf22046ffe60a816ac54ae8ebf3091c85c54e2d1eca2ea4a160457fccb41cc2c235ebb555de54a45aead8679b6cab61549b66ba70e619e75f0ff0d6405db43993d9e70b249e65717bda5a23c7875125d2cb0e78b69d4cc1b2673c5a61ad808b8875a8f62c96aa127557c9221bf96bba153daf7be8b)
(br 191
(pk 7 19 0x1deeb0aa21bd785c4958cc8ce7ee164cd7c6304608fb44c125736e5b2b7bf66642e3c3f0fccf3c3184f5d0c15b28b6d59b88d3f2ac09642ab1055fc03966df99568e1c84edc39755c5c953c50ab1996b0f63dd5ed89e536b18daef36136c31862cee26d95c0a72cf187644804feeaa9)
(pk 9 38 0x10898ebaf86d5a9163339129977482dc4b212423376bbcdc42e9a9adc5311ba4b3f9e257fba0242ae0b7e8b77d0e0aef42c1ba7328a665070fcceac830cab1567b582da7224312c855563b8d6afa394e03967e91ddea72ca442a25e77eae15ae833cc885561b8561246c106e72333f778c26e5a29c6627f4860486dbfba2c8e51f9e1bb0db8b362615be58151dacca2a435d0b425b6af4cb5cb256575ba7b245a7c6bc27516bbc9218a8b04f69ecf778f30eb8572cbd759e3095c87ef3fb3ddb0cc32d91e67c33ad4c392ea08abdb28b7b3a8e59e218f38a4cbc940c4bd96495922d8d7568fd5c3382b0cf6a6a8185751624820974ca796c86ca6f678597c79f59f5310ba9872cdcab36f66ad57a1975959ed7475480e5adaf5f0e70c30c4f69a886440dacb4ad478beed679990fbc21762db2e269bbcfe5d08c315a3c053506f2b64f6b24cb8a790a633a445cdb0670ce176d1e6dd685545b5c8762c243217f54b2abe4b0b8cf16489afda28bed86473190c2e437a0ae7a900ba9da72a936c556ed5d5a2d42c2e56c33b6be3188c53b582d5)))))
(pk 9 32 0x2c425429f6d731562074b63b4e3d23b9d955496afc79d452a99d329a958405db1c9e55f66aaac4523a1d73d3926ba6deaab1750646c48b9af4299e4ea5d86493ac0a1f568325c827d6cb53bbecd038ea7d7a75ab4935ea6b084c138f3323c3a4aad8caa91c5225813181f18fccdb991620ad76557d85e67514c7bf8adb5cb2f34c96cb568de07256112ca14c04fa54fec35f783f0174aa8c89177ef1289a160cd7894c656aec8d04dfc872503b355aca13934b75677b4c31fac2b0277d895aef693fa4cd37ac055eb1b721c1bef58abd7aed569a6a7ab6991715f05e1d4e7f4b6ed2a5deaf6912f5ac4d30174c759ee88beb19710c55f569e4957b5675534822b2eb16cb25adde6559d2206aa2a63d0b0153f09682c70d34c3b8450f26628de2e14c0e19209d37ad3e130524c135886e2bfad4e3f02933263d035633314b71739328f1753dae53f093204478b929691ffb0cceee7566aa9ea4e2aa6db3e974954f0119c584a07297a8f24cb51c53ce9a18b91edc4a8f8312733e6d262d26a9cf))
(pk 0 0 0x0)))))))
(br 192
(br 134
(pk 0 0 0x0)
(br 135
(pk 0 0 0x0)
(br 166
(pk 0 0 0x0)
(br 153
(pk 1 0 0x69)
(br 165
(pk 7 43 0x521734c26b1afd0e274fac415ce1af1f38fd4d4efe9577edc6d5386db2273bf1d7e188fd9e9554d1e184423f1fd27a93577338feb9ec72916ee8545726791f532271f2d24e51be5d558485ef33595247d8b)
(pk 9 43 0xd31ba8f16bb414e6feb746fc7c6f1386daee71fbbacb24855a407c07e1b4c72b748fc7d96176148925ae23f8fa3cbadc9f6930faab9e19264ec20131b2c92d9862751c90e8cf6a2caf2938fa47ae03fc7c745c1493cf837f9580b78f87dae4918dfe754d9fc525756023f8cb41f7ac9306afc301a7d7ebfcf6115b9a7c7dce3f0a85c533e07d26248ffd87a67b27aac751ee755e3e12497a85d94ea392cb5891bbf8fa7c92788bef534c6f8545203da339b0d58c0431239ef8f98a7ef3c923783e7a9419f64c5f097f38fd59adfe2f53bcca962c8f80eb9153a3e56859cc729f07d6e2391fcf013bc761856f61b05a1fc5b6c16b94ba29615591f48abedb7ee3c2a45bd1fd71fdfe2df311f47fac2d3d047072631b49b8828690ec697c2e7593bbc0ad31bde98f155cfac60cb43120dd4a7734d874e0cc57b06f837f2a4851e56a2c0bfe4907cd7c586c52db617aa1d1f6d218b522dae490dbd54efd95247d8b7985c6a07a04f1f3765a4522d6e90e8c52fdbbaab159080feb94154f268f6b924367518c2f3595247d8b76d7999849813db40e916375da317c3babe9b7fbcc637191db617a183edcaab3dae3323e5b4f))))))
(br 171
(br 101
(br 135
(pk 0 0 0x0)
(br 134
(pk 0 0 0x0)
(br 152
(pk 0 0 0x0)
(br 109
(pk 0 0 0x0)
(br 133
(pk 8 25 0x2d255e29a6ad8de41d59d6af18c2d914c5273612fd91c2e290934d5f8b26ba3eb7c8fbd83059af44bd499b01674ea2cbd80e04071a641c782d2602171d09aa23e6cf675348920f5e6203816d71d016afaa57c19ece2bc8af7b47846394b662b6cfb0505e0ceb46022d252adc83fec5dd7c17105a7945db59ae57d7a9103eaebd4402bb1e9560cbd48b5804e9464f6f36f2530fdb6fb70f21cde7dde944eb1d2217d85c63ac76be903e5b2f5fbca1726dae02f277aecbdad98c1d31f6c30b4730a35b6c9e595551898778ec30f3c47adbeada6d2dd1c85625cafc3bc677948443a47ca1717fde0c45902d99d0bbf8b77f131075b20c2ecd77c637f35adc922734c34db33a4948d37de4f7382f87abc82e75f8f4852a13f1bd62d34d4dde114dacb561f)
(pk 9 44 0x521406a555314652a2d532ed1acabf038fc5a15ab7f974f68fbd602a3eab1fa9eb14f8cd7efd9f6974dc988e4d8152e27651768f262924523782996681c7e42c7ab4f80e052342207ab58b347e78adccc0b851f41809d58b5deb7314ba8fb2952a7bd74651acf69da7411f47419f62961ed698ba7fabeacdf091af5fd5890094fc22e1bba3e3327e5deb418df093ec75fb47f9f6d738160f131c280bd55f2c81d9a32be976cd63cb92f7e9f09ccc27b111cfd1f08817085be623e2ee71dedad23d1be128309a9ecf02ca9aa15526ca5d34dfb14b6dda4747dea970cdbaaad9ab69b5a452ca113b5746ebcdb64bcc9eca31e23eb20ab4cae731f49b42d7813e547cd356d32af7ec1c79a3ffe13a1f5c07653f0724da2b26db238a5e6d7f58e84b9fb68df0b80a2d2a52fdb4267d79bd5a47a15c28348a9e31b3dac04aa51eed4905e69b57fb6bfc7ab15ba7c0b0153d7a69bd6cf19a0c3e27b8c1e7f43))))))
(br 91
(pk 9 44 0x26a2124bda6d1d4d437c8f8dfb561310eae1c49f1aff1c3649bf8d60175613e37683e03436782fefd9b1c70e7c5ef1a0dda9b3c816c74fa1bbe52212446a873c536b1a9ab1c0686c490d760d4268206b0c269ab1c0583e36591c70fbead89c251c220631aa3b4db88f6241e103ea5f9402dfc31a3a7d8eca23994e9d352f4fa556e1f7eac422c2718984976d31066989d534d4f15fc30f1985db1c163aaf7e98409addabf7ec5c4337b661124bc0bf57c647479e53e49781e26bd7ea25585b09940c08248757fb02d8fb5652737685e3e190332c83c7472aaed08f1f38fc1a8d1e278e22eb73e976ef6917c1424b4ba37deac584d05c8d03afc85948e86210a3fc5809f4e6d2b755a0fb6805edb26e741af4d33b6fac046f23adc0e2782db8c3507b4849ccfe05b5c71990bcedbe6a7a5c11a9)
(br 110
(pk 7 41 0x5d24dd780e5fe3e02bf58b648217867d15ce3eb15f8294898f1f07a979d6b12357e5dbb42e2456f4a5db38e00f83b5cbbe3e3184d6246905cf0c068ce3f9e19169c7ce2f5cf974a923efd088547ea70bd326b23bd5e6c5a9e7f1a9)
(br 96
(br 134
(pk 0 0 0x0)
(br 135
(pk 0 0 0x0)
(br 138
(pk 9 36 0xb6d5afd1f451c2455a55b30d797ab6b091d5ba396fbf63ee2dda6983ec2e718ce28440e736796404045ad0e62b3d1fa2af98acf3bba3d0de2b5f0894c642328bc4255aeb32678bf644f2b721845fa428b6dbd0b16bfcb74badc1aa62924b263425c3fc6a3e381ee22763f44b89edfed76bab24c4805f5ce14bdc0c0abd51c8462d4311f110935e4f164bb1735085aca3ffb1b789c528f67bd5ae69b168f9e427913e8b5fee70924eccff33cf58657f5c8492f09e6b455b17cfafd96425cfda73aac3e76a3d0d46d3a65d3c5355b9f45a121907cc66baabb463559d1711d8bf31ce2e23ecd5890eb9a6ed434981c756e2d09d195432fd13a5536ad8c6f04243153546cf21436c8442a2d03946baab7aadcdf00f569f13a8c63831260cd58df3c9651d1e1249064fde6736cc05fb76a8ce283ec59a61173b3c285aed1484a5db79c5678440ec23a02b1519a623a11bea93fdf651e9)
(pk 7 41 0x37455ead84d844f6dbbc3a1e1d49b9d0c4f078454bc26ada5dfa1f6984ef15599a5943299748bb4b951b1d0e4749b095ba990aad364bfe8fd55b0ac845465c898fe13c3e631721fec1094b4dce716903e3ca1adcb7698e2a5e91a38456202278262e8703ffb76a444884117e8bcf956d25a39d9a275f9d5b7a6c05fb16c3089982f1f0c91f15ca92e925dd1bef562cd6f3))))
(pk 9 55 0x2fd63c7cf6131bdfa91a8dde422e9b314e3e5aa98c6b77ada457050ca7c7c0681fdea363976e72bdae7b0f614a8eafc84afe70d8deaf84c1bbd10f1bcf61343a3cc602fd7c7d311c7cb7b5b7deef6e690f9e2698cdb2b105a0586a31a1dd57639ec845f1bf8f8b9c7dce820c2662f83cf7c7dda31ac6f5aad6e2f2e1186db0c8567c7ea79742f4c9ac6fbd5e654b16052139adca95f8df66a3d8e3f0cda34ab5758c5f3a86463314246f7784cccfa5901679744e550a519695fdb39d08864d8e150c615115bafc3fd28f2a67c550c9527e934790839a6588bbd7db405eda8e7f539c7ce297046a408695c2dbe4bfe82bbc57e105f521cc67d210934306d77a6c4e7c613f4689cf5d910db9339e61588893e2a4f9bccd7e1734cab47edac710e660e278df1db48fdfeb5386aa783cfe9705c7d1f)))))
(br 160
(pk 8 49 0x2c88e7306121dc2f16ac69b7aaabb5b60f613d87b1ee8c260cc508d5e99069c189ecd43a54fb6e415843a92fe7b13ac87b0f08d336e1d12ae4ffa7a4927534c1e6aef6b148e0c23391e98f4c3e8c9306c68eb325276cd97658cb42d1ff729f0f947b6ab0c58d0ef5738f5a6ad845b7227ac4699bcad8502d9381e11c8a7d8e07db9c6746e165fc6f3231c301c1e1f0fe1f455e0c241bce34a6c70576b25edc8dc37990f4ea8e190cc7a4731e1688887061789ce06ed6afae35dfff7c7c30f1f831b8547271fad844fa035fb5ba3d322eff0c95a9c669723e1aa9e859cd9e548e2f31a9)
(br 157
(br 134
(pk 0 0 0x0)
(br 133
(pk 0 0 0x0)
(br 123
(pk 0 0 0x0)
(br 108
(pk 0 0 0x0)
(br 114
(pk 0 0 0x0)
(br 138
(br 112
(pk 7 22 0xdb1babe37452cd2e91c7e873e8456e070dc6b1147bba7f011bd2e96dde873fbcf6ddad713a8b0a464d63faec96122d4bade4cba3fbcc54cba393689c1c49bcd4699373306bb73abb4f62d2a64c7d7f51827e6f5152b61)
(br 113
(pk 8 36 0x4d6adfc7e4b8b4d73bfb5ab516ae5e0695725d5f16d3944465d3d95f0bbded747c8c4a648eac48b97f129d4c11393ba2e6191c23208a689d97cd4d78b63277a18b42348867fc657aff3daa98f98a2de2d51e9b55bdab846795162c5f248c655b5ac8b962cf62dd992f9ea32aff794064395d6cc4f949277f6a5b4da75b3dfb57b1adb93c731608b587e738532655e97f0fea57c912d1f9fff4863d444654e6e16a5ec4c2563bc64bbbf4f156d0b7a8e5fb53a8d9e02994bdb8b933)
(br 90
(pk 4 7 0x266ef3333d8b4ad8b)
(br 100
(pk 7 16 0xef37a73be3d2dbfcaa047b973cd2e86fe055935de67f4bbe89c99b708959084b1637431e99ded3aa2b781b5cafde853fb438c94e0ab326210ac64cc9779a1908a59ed9b5ceb08a6433ed9f)
(br 117
(pk 6 27 0x21ca77795d6309794f2e14639f27d08dd316fa6dfe6052df3cedd27edc5296ca7110ffd4372346e9ac84de43bf854372b1902bcc9c7f076682a26cf)
(br 87
(pk 7 20 0x2d1531ec5b6c8f7d1b9361cc387579414b43f972a4ab932ad7493c5bf6af0b6a8c9531b93d3812328ca1db356912acac2b7da7658ddeaf6159522604a1a4d9e2da7b729dfd7e29)
(br 86
(pk 6 25 0x192acfa4b84d0fbdfe15d1f8b18c43caff4d857b46e9957b6c4bd590add8b2ac4b163255c313af48d1fb6d6e133ac6fde9976854b74ebf064a40e2ae9cfac5a1e8d9ef3)
(br 103
(pk 6 18 0x2f78ae4d465d9fd0deb4e25b4de6ab1b816dc84ab3283bcc52fd3f51c6e96db70e06f2e687f6b8ad8b42f29a62621bf)
(br 166
(pk 8 30 0x21bbd26fd965b6ff54abd0b3d92c5f5e8540acadb51c321f1657a45f4057b579d45f65b16ff03a54fa2b4b977aa55430947bf4e4c6a1fd4f5b7a714856cb7e24d963c5ac58a57e6e29cdddecb0ad2cb77ea136d8d4123c2491f792cbb57b5db722658632efdfc5c9bccaf2ad81185778e4bb435bb7a35fab6a0dc2f7cca37159727f872be8f2555e37bd7bcfe86dbab4766814d95f854b21bca879a82b62dfa3fe5d1c5214a4bdea14127215134bfb7038fe6f4d43657c788bafb54a7875167faa4cb1585564dbcdf2e381ba15fd6e861bf31b78b50d964b21d947a5d6e3eae9774a8fe1b95d3a5b3bc6c7d329ba342372ae416a8d2d9095b2cb90da1ce4d9cd364542ac315c8726f516add47946e8f1cabd4e0ed3)
(pk 8 32 0x62c1cb5a5cac14aa7b4245be62b164394ba859256ef33acedaa86bd1fda6c69e75f6796e86d609bbe1d1c1523fed5e358df6c0a9ac7212872b593cd8d991a6363fd0c025fe4f2fdfda1b0a9ef6b211adfcf13db3cfffde534d6edb1bd3877aa50c5a4b9cbfe9ca7db5bb3c52f362c650ae8b43a6aef97674d8b7ff78972b7d7997efe15ec92e247d424b0acdc54bfcb41c938b4268f4ca1a9c96ef4bdba385))))))))))
(pk 0 0 0x0)))))))
(br 153
(pk 5 22 0x474183da78f8b52e392a5b93dbd60a1f53d4e17a642ec5c98d4a5c1)
(br 166
(br 135
(pk 0 0 0x0)
(br 152
(pk 0 0 0x0)
(br 167
(pk 6 26 0x48f6d6d8aeab3366cf809fc673482f6d32d1deb2ecfe3ffb695ac64151d58edb56af9ed544f719a6d326d76386a0f0153db6332d1b746ab3d2a54e1751)
(br 138
(br 91
(pk 6 26 0x1d378b9ece6aaca31f7a7d5b17c1f1ba9ee77a9f4156e29039335bb8b2ea46378eb2cfa028f3da0d4f5bd18ac3353d06afaaa3c1da5566b)
(br 112
(pk 6 21 0x337f2d66add0b0593209e51ea2d73d82d66de9745346cf4b92ea92fdb75e390feadf7b3c8286c692fa4876e77c78fe524399a6d0395274fa6b)
(br 159
(br 125
(pk 8 23 0xa734d5359769d2286f0349898f81ffbbe7f9be439f953ad851aefc0abf7f6690e0e58da9f56d9aaa9a8288816bc151cb956c4b952ee9ab2c827f5b8446f8fc6f0d81d9a11abe1f2fd4e2e07c868d28b5a0d1e5ea1b722a47644ff6b06f30315fa31e0523845b21fa702553458870dc8dfc5d0bb8d77a9cc55ba833f9077a8ea2ea8af8951624d8fc343923b1827fc6e48f30313723988b943b58f21f10e9ef45ca5e6282a44aae9f24bc870e5c92c0e1b9a97fa4b19e474ea48e3c16da4fd23854d62d862ff8221456b19239104ae8e894dac7f85aa5eabe62a0c3e059a9fe7277e937c37e8f2877a386c5c91db34e9f3fc1f6b3bd1a2bcaa36915)
(pk 8 26 0x17e49ae523976ce53bec47b7d1f48d58ca90111e195716ba0b8b9bf43a588ee61d5f8ca7572af23bfcdf194e8bb26221fe1e9e550935e90ef7f9bf954f070fa2f6e09371cd363f53c6e37c5dca91cac23958df4d4823703a1c22b725c6c5f3924d458dc56b757dfe51978f1de12f4c8e3b7eb1314d33db3d5f5107d0d0634cac737a5f8d744d3a30a32ef78ac5cd6aa036555cdfa6a62a0c5c6eaf23ac4b1699cd1f260769154f8877a699961c258b57839ca1bf3e55a9a2db4bfd5f418acc5b4c3643bd8eb9e6b1a75e0bb2c9cb80f91c3bb7055e74365db1d6eafbfd22871e7786d3e6e438dd8b578ed1d395546238dd7afa1bc794fa44337158ae6e8a7aa6f9fe37d55229715d5369431fcf85))
(pk 9 30 0xa66538c5a365f3aa86685356cb3443935a39f65b350ec405774cd965d17c85629ab35b224a79bcdbc70fa662a698fa6f867fa2344404d7499ceb2fe470b812f49d3926148737cfd39d04119351b5c02ada1b72125b4df29de493af9cf4411a2f2893e7af0e8b852930b82abdf65c235cf4ec71474e155bc3baa9d422b10a9a6cd212385cdcff1ff26feaf57c2242154b6c68cd4f070b917038dd4b6c68e46e3f91c67e70a99445eadb53efc413384bc6f05659724b58d236551605a77f0e8c536ad90af4432611ab903836cde73312fcf621494f46fa1d30a46ac57eca070901cfdd47eca2765d265180b9c25d40597539f9dfbd698b2199630ebf053e9564e5ddf5e8896246bbe1b3aa6d05b3c596aa42f51f9fc0e7921e6a19f9c058ebfa78052619d3deac68455454db254ccdce753829f51c5edf9a6110dd6594799717ef))))
(pk 0 0 0x0)))))
(br 165
(pk 9 51 0x11c0fa0c316ba7ce3f6354c224b7823ffd83e7d9720a7793c351d6b55fb5d3e3742e11f8f81aa71c7c5f9c2bec9c7d821538fe91c7cfe15538bd4c224b1f862b2eec315c9add00fc7dfb6de116118e451eeda549242476d48ebbc0cd331f0156f35e883e7d8ccb8abf166bca35ceda92859ec25550c637ecd795eacf2ccc405cb738fabe60bf6270d47406ac7d57ed925984cd3e0f5399e2e3f05ea67ae90c4230daedbc922b937745f7e854e3e7394d6993dbb695213da37de6790bd565d28c8e53ca928e655bd22472adacbae334d5f0df23bd6632e584acedb0c2ac255f0ab2b483d068657261a9ad3f5e04fdb51e1263eab3ca1d620f7182afd84ba6b83aac585e0f84307cfa69b728f18c2a54bf4351757a8cff953103a7ce6794c85e37cbb9ef313c66d771f2d03d307fa8cdce7d1c8457fc7cf11a60f1ca0a7c56c70ab4bbacb936cc7e469d404f671fcf28d18731587e3c43e3e2e911c7c3e029157aa9d24e535bd637d565d3cbf612990bde631952c5bb694a5c1)
(br 181
(br 135
(pk 0 0 0x0)
(br 134
(pk 0 0 0x0)
(br 167
(pk 4 9 0xabedac585efda8b4b3d4e17)
(br 170
(pk 6 28 0x147c7e19e24a6a2de06adb6db93eadca30fb495f5162913bc0da5b7320341594ac1e95bdbfc35538ccb23953ddb58b)
(br 117
(pk 6 31 0xaf37b2c0f9d2194b49cd23c7ddd6daac56421243a35bbbdfb7aa9f282b5d1e493a85e9976d62ca9)
(br 163
(pk 7 30 0x54059aa98dc7ec24713cd308e3d0ceaaaaf6d814fe9151d591fb69db6dd19c0ff8a28afd8ec23380f6d3a7581f61af3b6a9c7e75bd32ee18abeda24edb321b1db4ada6116daab5cb54f7aa0c2f0d41ed217)
(br 138
(pk 6 23 0x3fc7683f4eaa0ab7099dd5d53fb47ec6972411c9cca789658567a0be15163d624dca7ab2affd8ba32d1ff5ca7afb6dfb)
(br 155
(pk 0 0 0x0)
(br 123
(pk 0 0 0x0)
(br 109
(pk 0 0 0x0)
(br 102
(pk 7 31 0x27691bc3cf2e45def399a6db47924fdfa872527d61079a67ceb1325c95f6b5c7a910865a2b9fcad6ebd6ed28b4c351483d8492db3a13c7dce38fcc84675b6c35617a9247a8f7ed36858a4ff560a38d145974b3327214525efda7c92759ce91ce3d841fc7cac7edba33dbfd541f)
(br 169
(pk 8 32 0x997eceb65a6d5eb121f193344d71213616da0cb27d1e9c837c30bb5cfac29b0dbbc3164bc92ed7f42cca529f0e43cd25a2cfff1f2181a0e7321b09a0d56cb1b9f4929f42c722d7fb6f8fba90eb7c0737af59fe64e07c7d1eff42d36db3a7b1a4313a9ed945bc7ce3e2e1b05fea71f9f35e6c9298bf605fc7c495f0dfec21afc7c5e493ec75317fa6dfb5fb0a886d06990f76b6e448635)
(pk 9 31 0xe848e660de9877b5b69dcd34896a3ceb248a4360e90f4a6a494f9a79eef76a161b14b720faf55090d386b708a7c3a0f4ad746eab0b9682b8f29194b49c15db8b73cd2925e877bd6e2195a39e9fad96121717524d338c2e7a1390a6acb0958d6d3e6f03c6c3e4307c5e1dc259833af4db93eceb48bb594ac26db6134c921dd368f0b8a4243672091e29fd0e110937ccb2c2ef542c362640565eab70789c3ffb0f5b73a63954cb237c30b84437e947a45fbff0dc34d1e18e522ef658481a1645af528abdeb0d942e75a44ad84923d1484aa843395ba02cac21708add56f522f5fdb6c8316f14c79333e0f7f86f1c16944af6999e2f07a461bf89d843bab67daac723ffed1eca9b6da7dfeaa12ea4321a381f171a9ef8f816bd594adda5d1eaac2d9908c33adb6b192c7ef5aa86a8fd7)))))))))))))
(br 135
(pk 0 0 0x0)
(br 134
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 117
(pk 0 0 0x0)
(br 167
(pk 6 31 0x6975bfd8d09edaca05393fdd4f05ec7d020757e8c7ea7a3d2286bf5523b8c4f610783e17a8a9c2ed7)
(br 123
(pk 1 0 0x76d)
(br 152
(pk 5 16 0x1d78fc31be7b0b97404d612a73eaab9d85feab)
(br 164
(pk 7 32 0x778faabd61d37c2a472d0b8593f8ecc976cadb106dc9e1df4c1e34ebe3fee78f96f54230c3fc7abca4242798c313ed4e47d18010b5cf8f85bb965abcd307e9093ec631ea9c2e9b45218964dcfa39f38e3eeea97bd32d5501657abd63d0c4527f0918cfb51926ac06bfc727b0576d)
(br 175
(pk 8 42 0x99e3f0d9a1dc6f846426d84fc7c6e39e908b3149eaf9e332dc47e71ff590c1c42310a814df6691cae16f69c7c170a621364fe3e047549057768cec2a2db32380863c7ce86999e3ed643ca13ca4f657c75039fc5b32493d9ac745298d7817f8f82b6c048e3776a64b43c2d8f15be79089658e788df1ba3f8fa7d96021523d5133c7c5f17534431ca8b07f1f76b663a6b01653da3d84e3e6fa818770c54d14b6e8c25ce7d53bfc63)
(pk 9 42 0x3739aad878f8dcbb01ae3d2835eb38ff7419e6d463c7a38fd78f522de9a6c3b9d04df1f730ee376b15c3d40cb271fbd1ad5f9602f1f9f07abaa069b790763e449bed1a7542a71f3915e13dcd5bdb88e532918aea06ed47b5bd91cb5ea1753b2bb68c6ff0280a46adcb7f580f6d34d6276d4c9d3b69b8fd7ee313c692ccca466daed20b6f0eecbc7d848e5a1738f878ba099afe3e60bd35ba7d4f8508c1eed2d57c6f610bb2bfe4471f7376d7f38f8e8542348c7853f6dab71f05b48b34573b69be42477b1a7b65598e8caf49039515591ceba34796a4536db58c487faf290e55efb0d25de3e293eb9d36127b07b6e675c0b5a5abac6f59474be65da3389d6e6af5fc7c2d75478fefb516129b6d8162e64f7ac2e3a5a12988feeaed51f1f6b288b6bee71b6a2794ff1fc234cd8783a75e3e5d4dbd309d7650c42ea3c3bb7345da936a426ade75b5c576aea2cb2af849f66b7b0f3c7e44a36ba3c7e494d98c28f1f795fb5c7e874d82bb4d309aa117fc3)))))))))))))))))))))))),
(br 130
(br 121
(pk 8 37 0x2b1be176cc6613d5bfc22429f2acfdae76c7099712e4661756be584057a4791f53d6eb19fc66ff6baf5f2930bb6603da5a095d1bb9c47adc2fda37cfe76a56b8cce87706910b4e20f83f9da0d5a0fbe404712d47b5d7a93211997475ea4ae61984f2f5447290b5520931b2e3f668a58e6ee5cab5369339a7ddf21419522d53c4e0f84c66c28fc5837c8e38ba85674843b8b07c21c59988f90eccfe198df769fd85ae3b25730964d84ead73f1445d8b05f1dae07e7c3d3b4b9fc6f968fe7e9eb5c77ce07d52143a4a42331f924527b4da4d1e3b2a5fe7f1ed78fe3d4a89dceadea25c5dabd6397452aad71d3b528dfdb)
(br 111
(pk 8 31 0x7b6b80fbcfdd2e7f15af64cc5e50b926353167a4988716040fcdabc7565799edb69b23f6b3c933a24f16a905d2894a915a9c7b6236a7442c73fb3496144eaf994b53955f13995d4ef8563ab4b344c55b97527da1d67aa4ca372148d633ed9eb72ca4d5b840fbac5dbd9e6ed4a62e0cf325b110cf85c3d1a814f325f6924a93db3cb4511d7355f328f6b7b727f6aed9f9ab52316f08c6eb18521f0d58b4f9f662a0eac1baad4e3a86f7ac25cab43505a2658de673df9c2fe654ac50693314876cdcb172e4b92d79c405611384359a46a0db6caed7b969ef2e2b739529b67c3)
(pk 9 40 0x6bf985678eac51e39bf80d5aea27d2d0b5fc37c9f2b3c140d4b64d5a215c92f7e659f0cea87b84046cbf86abf06a5a0f5d5eecb03bd4cc07d223e572efcc37c37cb6dc19a1add5afeef08b0909ec0e742d8f1fec48f49a191cea9f3f3b738d4847ce86b8b3cc54930a90ac50ebd2e2d98fdb6560491f1d4f9dd3c67e52886f9d9d5342ae71344e7b8e89ae709678df69478cfcc7edb1a9a724ca78cfccc56cc7e7551553edb63abd6382a3c5297171fc260c3a7101716121aa9e15434b91d8e37c2ea93163baf0b43e6b8e25357ea7a7d576dfe0b45cfb41abc74dcd8c9bd4b1f71ff49469d2e538aa53d79829509e516a7ce25c851bd55a7db1522e67d3cca177f0b70ba9624fbfc7838e50707a37f2a382e560b9f85a2a79b9a50fe8f92b1d0ec2e726ce2375ea112e84bc8f45555eff3bcec263d39b492d6e23968cc6e4692a850c52e761ca3f0e959e604338f06e290acf03a6c72a7158fd8eb773a3ccf3ac2d238a1ac4964c1d99c19845638bcc2d1c5fc5c0b96bce9e3cc5a4a5d47b9c727683150e21f1a9ed)))
(br 178
(br 100
(br 133
(pk 5 16 0xac762b25bf45dde9b51ecf3596994df1d2532cb85ee7)
(br 135
(pk 0 0 0x0)
(br 155
(pk 9 33 0x19e02af6cca395b6289476cc19b3587708d3bbcc25b3a707d9fe597472f79328f39e6db8316fc91fa31fcf4a7ff94e14964230d6516f41b6e8d7eef35b25ceff53c144ea7b712474df1fd4f2924e3ce6366a7a3e8a49a9e16f5780849d6ad1d4e3b2e7d2a0a0bd25df0124c972892253228c6c9b45b67332c5709249ccb49fdc124d2ccda70fb56ce6cd4da3f77f2d8691c6e60828a49ca329ca30c72c6f3654a64923e94ac60dc192f3c0917ab54ecf9dccf6b6493699149cc9654b248ecf24fbb31f90ea3e1d058f0959a4939b27e4d6bfb702ce5cd8b78769e134626d4fa393419d657ed8cb2ee4c147afd2c91f14906756e944fa3e92731723b1e5192968fa936dcc9462d5fa39268fe736d5ad64c8a725fc4ab753c5a8a366732a5b6393a126fd9c58d6723924a96580974233156f53abdfa27078548a39fb8df97)
(br 97
(pk 0 0 0x0)
(br 157
(pk 9 28 0x114942307a185bdb3093acea15252a4177684968fa8aef219765d2a4ea3d7a850ee9d5a4929cfced5b8bc17ab4e85616cf97436ca4b53bbcea491fbd4743c3a123b249d54e1dcd9769f263b2d0792a9eb753a5b08bbd5a9908a75f4ba26ceba8a42ded0769e561fe4f66768ed24b3fe877944a2fa265a9d8eca4e4ffb81ce513952151dc930d89dee472d3abf47ed98a3edbd4c8e82a2f0899e11a724c178b8799e1763852dcdf370c73b054b8a45c7e16e56585e751be07a5d96fd438ae0a75238df05f2bd47e49779152996fa4c48acb4e0da58949c0b7c4e1217b818d8dd4645538f6dc7f53e6d0945c547ff7f30f61edba3c943bc73f9b3422e6ce9c7f9dc59f6f64bc75e6a714a1bd494f69dd5f578bd7e2b0b5de9b05efe2a3fb2afc85d4171d799ed0d8e7e4912adc9cff53888c7177a89d94290f3dee0b9ef6e32a57f25909e624b7291293936294112ff8be669b884922a5bc310888feca127b25e7822a915249b3806d0f422f1d95eee11967112590855ee5a2a63cca566ff2f)
(br 121
(pk 7 25 0x3ff97854fcbbf96cad211083c7474b197cbefccb3f668ad3e955b80a5d26b7121347f2fd1ba51e5e1ea580a3c63f2fff31e5b3fe773fc2825243b2b193f33e49b2add36c92df978bc3d993fd2db594f5bb1d97b41b377bf4b8b82415a5fe8a679fed611b2409e5e7672f4777c56951f8e4948a834fb2a5cdf32d463acad1eff7f)
(pk 9 30 0x7b82b9e6a7857c91ebf94f1dddd1ba649b8e4242b04cee7625ff3cc6e3b72f1c9f9965c3289a299548bbde4d3600a6cd6ed0c7e4a26eff054ee3b5f93653edcbdff4b653c73266ce7724e7c951f95813270615df945da94d605769f35a762e0ac314f8ec6ed5fe4be97a31277eed64a62ff2da3ba9a11419d928ae6b134929713bdc75f917c540bb4a54a5c5be3b6500e497f063fcb61ebb4fc6ef8e1dbb4459da3bad8fe3b6ae37472971bbbe770fd7bfe2e15a77159308bde1856bf4bbdca37f7fa18fd4f093bba38fe2b05d2a0d32120f56a7d2ef78f0f34db284fc9f392a79b3ed58c56a9bf56e5bdf822c28ba3c221642adc36d5c232e8a0491da53e7356b6a56e4a774c4360a3df97f8774f0aa1a3f3c3b153cbc0ac7ca2b4fb2ced973fa5b1169e0ee4d923765924d69dddbf24ba38459ef713a58bf24db3116dc99bf7147e4b264b7c499f0137ee29d813270649cb62e2b6787336f7424ba0cdf)))))))
(br 94
(br 132
(pk 7 27 0x21168499756f50551c0e4cd1e989ff9975061131ba4b3e7b9c42337f0b50e7ed1946fe8f559ed9e13f705b46a9bcc299e7f651cbb52af2c90bfc56ab47d3857942675bd35e9f65ddfecf2e8454f1bcf6459b16bbef514a1bcce6474a53cf71bcccff45678bb67089ed8d6551b9da4148ea90bb7abf5ceef9cde654a288f55a0e8dab97452548dddf7ad9dee27c71a9)
(br 116
(pk 8 29 0x1db6e952f4876e0597479e694d9f685cb8a36471be52dc9509eb3b9ea1bb9addc86d25bbeb70f3663f113ce9e1b9fb930ddf32a9d837cf76ede67a54de1ba1bce5cf3b7254f1ad3d4f4cc714f3d984b25dc5f359c84fa432b3666fda15edd29f5ad24736614861d9b88a0cb39466f9e31c5c931ca1a8c77dad276a382e7a55cf215d94414360b976d2332ee976ee4da0bb505bc3746b5fecfcd0cced11ae4a917430b7cacd3b5050888f952bb63aaa7dfe9b67a3c8e42243b7ddc3c56973dde191e5777dfecf2108b48a969e6e6fd048168b3f6dce09b6b4cfdc99caa0d6e199e83dbd5bd9ca23d1bc5a930a1f4b56e378dde78e2ce17f66da4d28165f1605bccc7e42c7c16d1eae24cce5c0ffd0cf6ae7871a9)
(br 121
(pk 9 34 0x9c1418132d3b372e602138957a3c2dcf6cc25470b8770d9bba6d24c3fab1747c2395fa272395676ff4a16bd85702f51488e2416a52ad765d5baa6a78e68f1c4723fb3052afbfd5afe1702fa32c8fde9ab4bb16f08b4829688e7616938d996bd5a7b7be0b52c78fe16e3e7d12ac470b96cb9943eab44e2cd54f8ddc73b2ae357bab876956b12a4c52af7f89c77fb047a3ab4989bab4bb60225a3bef9ed2a7314908ad1e6b67b574b85e640b5fd3e95ab0bbac65a26e258491dea3f3ac22d32d26b05549df3373996e70f10b72c24bb7ee39044a6efb6f55792d9e1b23e49d54b9b6d6fe67a13be6e8fa974708e3d7d397ec7f15f9b5791d6e3d1fd65fb0c68b72ef20cefb8a5d9f6910d8b7a648eadf6e52996726391c1532395beae6b1feaa5eac67d123bac3d358679efd9726eee73a92ca9e9737c5813a3f566b1ae4db82eaba773a94da6ee37b1a37a7)
(br 97
(pk 5 23 0x3362d4e9741a14d96410b9978f9b59f679fdde75b1d3b9bbbdc8e1543a9e3b)
(br 171
(pk 8 33 0x36a38afaff268f23edbe9576968b7c7f5d33552a68452e08f1f02f0f5d8f35d9e87a0b5c5088de1b57e5efbd45c6e9969ce608fc8a8adc5ed5e7c367b098a50c76168ec2f3dae4d6fdb34858f947e879742246adddd3d845bcc761321ed0b58e8e378046dc8f8e08a7dda1eef9688b74426835bbfc47ea84651ef9edababc5efd8b80f03f28bf16639eceaf4dfb5eab7ed91ee6276905c29965dee3d1b7978f9d75636a2f559b4c73d8de42276971f16bd52eefb6c148ea7c382ecafd829c52a4ba179d4b3c847e0bbe9ac4ef750d6df579d6974da3754e5655bcc0aeae3b3d1f7b85a1e8f7a81e27ef08a1c27a7bf48482db2a54ed2730af8fa5d8b15)
(pk 9 32 0x51b8f91f552a47e4792d2a8fa25ac58d4841f98bdb825e6c58d4ed8966ee3e20cceac1e85eaca94a8d49bc2d71f23efe0de86f31750dfd9b7cb84b1538e2eabab9da375e9582f1b316d627ca71fd326f733c5aab32d531a0794dc6d3d9fd435e062deaac6e556828b9accbfb33e652e25959cdc7cec7f1df379af2a38a32d47bb5542dda7ddcb5c7cedfaef8772e1120952c58d48cc54170722a564714a1b4e6fd211f8ce9e2e415dacd210bd385af308c221982d17583f96f5c9e605ddf4fae6dc6efd9ec1b1795216fd38ecefed40b8dcb5fb6e4227bed01b8bae596470dd2f08b50d0a6efcb847e4c2f2a4227371f67a0cea5249a59abb8f8dcb69ed6e2de975508b57b8daeffee532b582d5cb8f9edbb9df0af70f1a4a916b2c247e9f059325c8faac14eaf159e6613258a48eaf87))))))
(br 116
(pk 0 0 0x0)
(br 108
(pk 0 0 0x0)
(br 88
(br 135
(pk 0 0 0x0)
(br 155
(pk 7 28 0xe981abf851ab3fe5954cc172994a44a7a0d51d9fb556adde28365b561422cc7ccb27569cf9e6b32e4992f9dc0b8d78a1bdaa556e0dcb76711cde1bc46052de64c19964777a5c96fd052ed2a41211f9f55af54ee3713e381aa57589f178ab1aa4c38ca3519972f153e114b9fe33a71d1bd06efa1d5a75d6c4a2d19a0c8e90d1bd5a3a113ac14fee75163fba9e15)
(br 204
(pk 6 24 0xac5a12ed2a9eadeb6c34aafa37af5443b9f668ce41578e42e8f9adda5d7f8491d7a971b8512e661ac399eb90ad523fd9d06e7)
(br 186
(pk 5 20 0x1fd564b678adee9f47e5518ec7ddab5779ab46ed2653353d0e15)
(br 165
(pk 6 25 0xd615927615fd3badc36c9c72a5e28de439f3989da42d3331f2d4e15328d433cf3f45bda1182d0ee93ca7359c5bcc7d5b5b13e6612c923a9c352a494fe0a3ae7f73f61ddf)
(br 98
(pk 6 20 0xe5e2be5e77f99fde28a4763d649521190d3da4220a9f6521c2f0525b24a93fa8d446a324cbe754ea2916f47b3ca9051bd463aa266e7)
(br 92
(pk 6 25 0x9c9f2d215e9ccff06d2151b48be9dc2e08e48ec3526f4d5bc92bd17a3ca9678d55aed4abc572f)
(pk 9 34 0x3d0ed0eabb5ab85e949f09c7a114f85d286c4b378676eaf82ef7940a5bd1e7a85c8ffe05992ce1b0d68c7dc92a425ab9e0d459ff5e06ffaa77ced92c6994455aa7adcb9cb329732a7989c129fd1dde1120d9d55269979a1a56ac95f565967c95b90851aba31b2ae771bcfa3754f0ae388f298c7c968e5569d07794ca1ffa9e91d1e1553a9e1a9b81a85306af319feaa68f53c1abcedcca7a7face8ec709eb476a8deefd6c0b7ff92925542f56bf4cb8ea22e751fece86053fe11a3c3be554b3d4f0af2f155cbc5d3e42ad89c8e76d38cd4f0a959e61211a18dcf77a2fd097266b08db545cd9c6e8a3475631e55d49cbc44b74b6941b3b397ed4957f1731d6772f471fc2d82f3e4b64e3fe919b3c35caad39788d7e845e6374fab777b8a0b7aa92406ce124b3ea4d6e4286f31bd762ecddfe0b8a367ab1bc6fb33ce7c663fe78f4ab1ab3428ca2e3d65a5b1f9fc4e72fab4aa7c665619896c22a5ec7aa2ecf4f8dee5e2b2ed5ad263a3d6c931263559d8eb74ee3786c76e5d9a7c5cbb67956fe055c5bc7f1fc5c28ffa4128e49bccbb1e8459e6605679727651adefa9e152d))))))))
(br 68
(pk 7 37 0x1c7c08fc99a849f47cb28f2e86d8ea98b48ea30ee2df8b79b72733ab24d612093b0b65c3b05b48f445a92a32ee23c86a5d2bbd1f11f290eccc2dffab3e55223e6e0d67abb66b66f32ea5ca97ec8fc98f95df384a6f8dfd47d36a5dcb56ef36cdcec7e5e156c5b6da4e6f94af5094b9523751a4c673ee71a87bc7c6a429cf0e15)
(br 114
(pk 7 22 0x36af9512afb5fb3e76cbb0d4d1c9909d62a8565b3c472a4222d17ff6a85fdb67804dfca7aa7d560b6e0511d1f3d0f508aa8f909fb482dab514bbf7f243bad28ffc93b16f263752acf768df1ea6d2b66e65ab2ee873accc13c7c3523d55b8f9d63be7)
(br 115
(pk 5 12 0xadb1cc5fc921a7ac68ae8b6686d57a86846c69d63df148287)
(br 102
(pk 8 34 0x7d2ce12bea9d8b0b7bcba378a76a6f8f4235654adc6655fa92d26352e3ef70de5210ccabb38fb4e9957e6a6d154fddef56914bccfb2590b8f8f5273e6d884ecdc9359f9c23aadda29aa63df9062fe6dd24a3db31bf441be334bb6d5377bf51e9119cab822925a4cfbb55bb9d4ee36bdddb557a9978a11aee2b0df23df2f15da2b4da54d9db612a22ee8dc7c6a42b0fcb44ac35fe8f4b9b54778a0b4eddb96ce1be7a2361947e47c8bf44847b462dee3e7cbba9705a94dfc58caeee2f6eac0ae8e8977486952d9b16db1491f99288ec9546714a99338facfea253296b4bd47a47fcc99e7c70cdcf2d5584947dfecd2ea4d28ff4984969d9969c134653f9897d40b4dfb3a9dcea91a9e5e31699db79bbc7a9f1d91d55f2eb)
(br 96
(pk 9 36 0x1486fa3c32df7f401bb537c96974f8aecf5425ea53ab62d31f01479f6bd15a1b416de2a445bc4da7d28447acbdab667364bdfe9189737cb447296915adeabc531cb79aecea329e1c04d52df9ab08c59eaf6cbc1bf56f947a8fcc36b67aa97370a3f929337381fff957e4cd6e6d6ce38ba416c5bc2315b6cbdda1935babeee3e19fec62eaf1e4c90d2a8b455b3b9c56e3e6fbdc90d337cabf5753bb4ec1204fca3ecef57787d55febbc25e654929862f54704d9cb68fdfe02b76ac5dc5b662ec7a5b38a23e8fcf798f422254fdf36e1da5904abf5c70ffdcc7d223eed317e074e33cdf0ec8246a3d1cac3b372cfce3174e16e3bdd1ecd05b7ac9967fd8d4b8f9fa0b7e4bad9d5b9deaf371f1a9a30b49212f52ea3cce892619db9d4fdf9bf50e7b63b9c2d71fab0bcb38b5c7d287a4a46bf6a720bdd0e477985a3ed9ab2255d28dea7cc5bf70e65a398ea928f99ae8c373ef3cc5d8c2ed13314926046d68f38acebf200a537f6cfd19addea1ffb94e00d47cca66fabeb729e8c29ba9eda58e15fc956d67c9e88fa9f3c2d178a9f3738d4f2f)
(pk 7 18 0x23e967c5bcab82e3698b2eee3695707e47cf2f118242d9f216d5b66298a5e291c72f7c84d6c0ab91c16c299da894e2b148f451e5ff24aaf71b734539de341f8edfb6aee72a59e97f9c7047cfd57cbc234f9be4d8b58ecf87)))))))))))
(br 100
(br 184
(br 133
(pk 3 5 0x154c8ec4b2e37c71)
(br 135
(pk 0 0 0x0)
(br 157
(pk 9 26 0x126baf74da7c4e97657b1f84864949dd3415c598f91cf7a27bc7a9ce5e721be0bc5e194477321d9cbc54727b4792d4e12471c73ca237c2aa939784f8b3da19cbf08fd3e6cf29cbf3c141392ed23a9def461db253bb72f724878c9519dd3c0ab726f9cbc2a1761492fd717b86f9f8715f9bbbdcb715ed0e21de147184dddeef56e4148e42713d854249dbaa8cf4a6a8c52ef3049b438b08455fabd6e4b8b1638bbd45da9f65239cbdb97a91d847eed0aa72705cfe3f864f8f4fe17a7818d117a2e1bcaeab9d4b0d2e4c37978572d8bd4b785b82110ab97bc0d8681cb9a1a308b8440ef039a97b7e3fb7730cee4d69c15273287a9e658ecf8f168fb84e139c7722f4a30d3a8f0521651b33b7a7d9941bdcbbc144d7e2f73c9c525e89d8b305286ff681c51c6fd10dfa68485cfb31f1e9fd246d527c50e9289217ed0e891bf840df3bbba9f6bf21038fc7528746de28773b04f4584a91ea4d1e3b09cc8389bf2e0baa67f4c9edb314982f154e37f243f32e17f8ec25b321288b9948e9f78a17179f607109cae5f7aa7adc159a5c81d2db0f1b43f1163f8fdbbb2467e10556adc245223bf8e9bb85fda0be9c65cd97456c299091d9bb82b978a56e4f4767)
(br 101
(pk 0 0 0x0)
(br 119
(pk 7 36 0xff5392ea68d66b291da6d614fbbe8357cf74d48c314c87527a21dc9917857ffb3908fcff1d69c927b4b83c7e42a93fcd6242a73cf39c5cc5a676c54ae967020e2a7c5a5c053bbdc2e3b3a862cf8b1f854e6ad7e9d4fe3b4bc792e6b430925f2c9717aa659ded365c52347b6c311f80849359385ef14fb4183cddd3b96a5ee7f0c0c052f4e4dec85dfe1539a529f2496b7)
(br 177
(pk 5 19 0x8ea32549d9c929dc854e12c97f7fbd50c76ed07a5dee15)
(pk 9 32 0x962c5032eb2982fed9b9c25dd05255347298e178197465a3e2c0bca38bbd1b2f44582ec5e157397b770ff8b0a62e0c23b9cc9cbe7729a4e3ab660741b5847a34f388d69353cfc5d0baa4833ba307677705377249c43c65274ef4e091e58d649a6d9c752928cec3d7329b323f8f52c851cb3b8a26b9ccbf54fa4c2465932f5289a73534a6d1932254e54847167387e796732d53b943096a3253c5e09ecd635d34a35d1482a38ba0483f2e8c948328c4acdbda2775ac924b1744afa26ab5e0e7c9851a33992d86cf4d077d1271fe581ce613a48e929d4b2ac662b70415074e1ac759ba33c8a4a37f6ca64e67892496127a25b7c587612491522f1728ee4b787f20250661576ba34353d2698e2ceeedc85c082e32d84d6f056f46a6ba95a6b290f346a2f53a3b0142c7223be5cc75933d575b92484f68eeef0328f667362c5ed18bc6b62ce8178bc189c47a272f6ee0a3f09e9c1e3a9db720a6cf9e14f68492ff83fb2ce3466ee752dc161a9f28e62629ddc76dc92857cf97174feff4989a9f1287e2517b6ce683a314a1946ba471d44a5dff8b259f36ef5211efb8f9534e6dbc72b7014bd9c97243df2fe5b7d2eff7a8f52db70532b741bbe424915)))))))
(br 202
(br 133
(pk 5 14 0x35b58e908a425289c2f1be9dc8eef4cb3c71)
(br 157
(pk 9 32 0x2538a3f28b8ea8a25e79fde06121fca7660f53c2a0bd94df43799b393c2adfdaafb978b789757057433eccaeac58480fcbb3117cd0f855f4ee1b0bde4a902df0b7d14a39a8eb5bca59c1c170f53c16fa2db85bffa65928a838e517994b7e143846d05eddcea586822c236ae4140bc27671c4b8b66f033a8fc0e59cb7a882f262dce28a33e8845929e6ea1459c5f4f05c3c2a367479a552445799670743099538436eb007077ca7f36d28f3ece0fc2616ee132e848e50c6ef332c9b642a5a11e5ab3ceb087689ed0c52f316d6801e8b285c8a1349780ecb04d6d0c27636e100e748e76a53b619d60b9fb644d2df0250e5536b35ab9d6fb61a057b52ad90989ac743cd4a7b771459ed5db33ecf3845e768a572af9522dcff2a139956959da09a97395df4761a758447e42b7ed0e26f8ddcbc37c2d9cb3c98b7ed0daa62a54bcd5a4e47b3d95e281d327591f263cc322b64ad1324c95b911abea3c9)
(br 135
(pk 0 0 0x0)
(br 163
(pk 9 37 0x16890565adb0facec5b354d3a92db65193906567b14a1bcfe415cbc22d22ce1fa79852449fc9746e2b72f79b720afd2592a9e11693da1a5486a62cf858b0524cc8ca2e1f44a37d88e9b3a16c78758fcec9539ac15cea832efca9d1e092d2515a9a0fcf025cbd4f07a4d0cba5a64d4ce69528daccab387cfb6784475cea7ff0562e3afd0883da5ce9b678a8ff2d0ba9a4b15bcc4d72f07b4855b229738e9be26c37941f1847688ae0f9ecfb21d067b3ec4837b936fbc9452952b7ae836c71729a65aecd8cbf341b174ff26cdac6524c9ff89b35e541a1181cc7d8b7997494d36b1d1e29304fb07d063aff19dce6f994efed83ea2830bce663a388f530dfc592c656b07c0fc18d78422dce58274db6f1d84f6a73592fe4714d62692dce7b3edff9e2ebfcf96b2914e6b3ef160725099cc1793148469211db349e50b9d492a73fe77359476ced9ce2097969b3a94ee4220f6cf62935e783e35d39c4679c63c3d9d4e3261ac6f9c5de154665172ce37c06a8c2eef0b69c49a329c5b7a3e540af66de592844cb678df62d264b8438d3ff8f3922b45)
(br 101
(pk 7 25 0x1670b9b8241e56784c2a0743685e0a88dfe3cecc178fc208ff2372547a9f45264b66939d7da2ddcbf2c8e4eb3a9f46c747827098a7f58cc78328e4c836efb66dd699e9b47e488e9241b66cf78aaf9d49740e4de492664db56b58fe6fa180e1f)
(br 169
(br 116
(pk 7 36 0x3d4a8f53cbf6d82f9a8b7e8626eea790d1569655f6cd0b2e84650d4a8f49885cced291cbd58b4c9b30f8ed933b69ad6398f41dfb60c397e9d4ba1ea3a633b8d665f9b1629cf389858b0e28e293777a8722e0ba120e7720fb4b38536c726de2dac27fc7e0e2d74ec9)
(br 115
(pk 5 18 0x872d77dfe293c54e3d31685dac9238dc8786fd7a81c4a2e27)
(br 155
(pk 8 24 0xa24eeeee3a6d66b65cbcdddcf96fe77708fe2ee54ee2941904d607cf0526d9a4e5bd3451cba7036fe62a0c4e0753c38b7cd659e8cb18a399e6ff242bf24c7a4728a4ce66b4ee5cbbe51277e9f39e9a82de13e6fce5615be59966da773bce9460ccbc3f267ca937266b3c4275698aa7a4e64c7cd9b23977669767889a934ee294a84cd699613f55701787d5a9b2c9c5cb775cecf51b4f106c9abf53c7a2451cb35d398e145d32c983e659cd232ea645a3d7e96d208d9339a2e83f9e3bd230153cb28f16ab46d323d619b26dac1d41e582b6d7e9974c0db821d6b61b753bf94e23e5a133d8e3d4d8289fd6ceff)
(pk 9 29 0x2ce2cff275418fdcbcbb96ff2cf4f49adced1ecc3961edb891ee4d7e077db3dc181306fe51991476ce4cb5f20eb59a20e88d8b9f21d332d36fff20ba3829f70a777f81c4fe6366f34dbf8dc2f59dff921c9d5aca265255bf685e0735878470cb96b72dcff84268553fce8a1d3b985294584dcb72935fcbd4faff0cb1d359dd7d32d2cd8a4bb1cd745d35bb4f2918a5e265358a76f8d5ca4ba3953ff97e3ab5b0f7dea5383e0a5d1385ef2dbe8348d9e7f3ecba7520b95cef51d5ac9b99177fc52aae8e74c4d5bb36ce933b5dd5109dba77257a9fd8e9355778a118a58683d9a5cbe4fdc21e8e41f14bce0cad852396b79b1f2925e2e44b858683ead09b35461b4833597c3dbf36c1f51798a45a4a134368be9dfbe2abb09f6937756777c1ecd79ab5320f8e972619aafdf2247f3945e41b2a6c1f1b17388cb4db6f35ab4ea95055ba4cba5a308e3b661ca6dc1ab536291e8eb3436c91d4fec914ab586b5a64ca1f1712fa89c173f53a143))))
(pk 9 29 0x3167f84dc5beb2c4b3985a6f90975322415ffc7b127f127f1e9ca6424a8f775325d7cb49f6a6a7a6d1c7c8c462cdf4c8447a417f0fffe542ebff387e8a4ad38a4f948b258feba1b1fc9624829b53b2428bfcabe47ac754c7fe77f9ef2ca7a28e5a64c8f3729fd6ce0514b164a9b3fb29e5b36d8c5ed86c52ada2830b45e0f31616ed8e8704dbdbd0b277a773995ac52d3f27d9cfda7eb6c853629252ce2f473b4dba6b9823d344518b9abee72494d6b19c17926898ec2135ad082f9314db3a4cb47593906fb993887569769051ea7984a2d3f217b1d2ccb04a5c19f2d2f52ec8e918502f1b34a5afd8f94e29ff2a536c620f0be9f2520514a16fe4a878ff496b1ae9ccd25a7727309be7149f99967d8a4742d7f4cb2414223f3ea9d2a0f9752611d8e7d5689dfaa7d9d9a51a77fa3ccd3f3342bbe41cca1c6e11c5899b382b089c8fce62d094fea3f9e9050de62615)))))))
(br 170
(pk 0 0 0x0)
(br 162
(pk 0 0 0x0)
(br 190
(br 135
(pk 0 0 0x0)
(br 164
(pk 6 26 0x14d9cfe71431b1f8ed2659d8f0745b6628ec527f08b43f91e817c192c8596c5ceea778a15228df1585d2a0aed4bb3db9)
(br 157
(pk 8 34 0x1cd1430a8dfed3ea42422d5bd3b8cb8426c5848ae154fb6a8772f49010a521a929797a9e8f76a8d631288c24b57f84ab8ac6151d53c24577f9d6898a6def25151c2c3ba4cb70bc33c5cf3b3979cbceab7a8dbbabe3c9db965c49d5c3bad2881c90d9f4bb57f4c11bacc5aa44ee3fe5ea7adcf68f32ae456bf568289224ea2932cb845a2d98bb31cbcddcea896ef22f24c15a4acf8664b767a1aff7265051f8ae08d6737d260772f11e9e59e8c3af2f53c5459d1c7726547b328aa4991793849cab71d0532d1a28189d8559e392a45238b66c585e1da4c1e170a85f32a30ee11b)
(pk 9 32 0x16494cf9330d9c6756adfe5ea1b238290967d9e0cc2e5e94f9150fe64844cb3ca975314148e86123d4c79c9b391fdf34f20e9a0bd3327460f33d14568a4b38bf6ca34d92e0c61db54907264196741eda557462d370674a23a244b19f06a7bd516cbb46761f34552927131612991d9be2545c733b089fc8393051fb3c92152522a1ff87f1d5b95b338b7a8485d389be0f2645d0c761dff8563c7f022fd35f80a9eadc3da27c9f09549c4c5d1915940bece4565bf1d829ddd45db4e0968f085ead6ae7598a45498ec1d37d532e27e6447a499f3217ab5ff8b4ba1853da1189276155b871a32720c421798a91a9d5f017fbfa5c51e17cb6aad1d054ee9543a7cc22f53d26a73571721e0dea0ba125cdf388939b3155f017f9f83b739db2e4b5b8fc2f498570939da926789e649ddd651c3f1465a5ce7b38ae8e37c9951492156bfca91e9bb9edda5d0b8ea4f722b))))
(br 133
(pk 5 22 0xdbc24b1bb9d5afd2e8a4253ef4db9248ec6f82d071509c3e991d07b3c71)
(br 157
(br 152
(pk 5 16 0x128bf8a8b6f4c3da7e153ace59c234357c2a2b273774f952f36e436f7)
(br 218
(pk 4 9 0x1c4fd2f6b72f3249529f61a1b)
(br 192
(pk 5 16 0x61cf5198a296ae86c5862969dabeda82967270264e3d3fee4b746d328f)
(br 158
(pk 4 6 0x128773a7e9b22b6649)
(br 208
(pk 7 32 0x4f0e791c2e7580848a5e677d1521a7988c16a2d0d1e785fb356ae0a3fb53e0ac597274c0f9799eddc30f6e7808e4c50947bcdddce5ea93c5dc967bf05b9d1fbf56e8b79658ea9bff083d4e7f1ca9e62b16da97114f8a3bef69f08d6e9712c846d1c975fe29b3bdcddd1e134672f1b45b2cea3215ba9d21a60846297bbcc9d5f)
(pk 9 34 0x4324bfcf170bf4250ac9c5286cf0759ba2cba2916a390ee2d2292a7fcf32f988a2a1d2b33e4687e284f085777fbf6812d16b74aecf62d24531e651c85cc256f548cba864507fc25cca9bb9d62c49e5f16c24c21cf6a3d8b14848b5ee04b70b8ac03bdcebcfb42a4512ac34eb2a1478761afc4e29498482e5af61d252591c72cf16b6a5ca7c156e9715f9ddc0df3bb97b5b247c2ff1294846da82a7fc53b5bbbdc4ae57981c9c24e228681c8a2fa5bed11c2e3a454978ba5be629da045bd6ea7de7e2828e43f292e70846d7f89cddd1e86c59dbee134672f24ee4e5ea937205f372f1b57c6125397fe8f34a4e6163e92216ee24f7cc22667bcfdcc51277208bdcb7c2a798528949d9e453f0febe04df170b7245ca05fcc5c4b527471012febe153158689dee8f4db08d9e29716aedca186ccf3f1bafdcbc262d8c7c67f6b97f8a2d5b9328d9daddc95bca61c536e5e86eeec34cac2e5e6ee7f4fa9e8f4d83efc954369e68e4e3f9244c93628188dd7c1bfdbee0c4dcf2f07bb40faf9fc54b4ca16a52cbfd1e6ee293a86c4e3afba1849cbebe13a33b))))))
(br 135
(pk 0 0 0x0)
(br 163
(pk 7 20 0x7c894e49ce233a56ce8659f161f37274189f9ef260d87a642e41f052d47b28e8cef4c2f170a91483c20b9714a8b526f7db08f273e5845e951fa4d36a0c2af3db7b82f17377228ea49b661832b0a98e597cce2425d7a91c94568f3dcdf2282738d9c742e99a7)
(br 164
(pk 5 15 0x4fee715383c2a7b8bc760acb462d6e46f9145617)
(br 174
(pk 6 27 0x1df65f14ba93029c54f49adc761c596ce020f29e7e72ff7f145cc5b7a8568c78a714915a71a718addd1e62ddddb90e2368641cc87e1bc345617)
(pk 9 33 0x167db4abb55f0dbc5314671d83d4f6522d18ac37cb5277728e86be50de6735ba6dcf9715f855fe1b419673396741c998a7f2d2517332ad28d061fa6c676ccf60205cf2d47a19ddde98a3a1a172c74d40e6ee9b5df3f85efcb42f1e0cdadc9b5d314b404e746a68e5260b93417537f47f0b857cc24bcb508767e4d85a2e2f26cf6b70b6ce174a01291be87e2f684b7e777093152672f83db0b90be0d3e5a91dcc867ed98fbfdcbcf2cb25fa6866df98b5261733306ca17bc5c58f305d945d2d15d182e250c5a98f3142b4bda33a66570806f8da9e3f099bbd9d7e37213f9685452933b79808ce17a0d0cba2bdc9cbddadb4fa54ba619347b9ce5eed7f61a993774911c4b51a4c76d1bccb50fe437276ed14a8f3c6ef51fe76f775192d1e17b6d1c5693053b92d4a6aad99b38549cf3398928f79be5465d76848ac9d26f4d5a83a70cbe71b9fc4ff212837a8a4724a424b62c2d0491c6741b6dcea714fc99ea7782b7f34e0877ab9f2050c17ab716bfa3187e4f5fe2ebcdfa178a4f6f4d0d36db15057da1e739be8ff7))))))))))))
(br 184
(br 94
(br 132
(pk 7 25 0x59f2c3f757f6dbfc6e731c81dde2b18b7f15478658566f16123939a18dd6e2b51337682871a73d952353461faed33a33fb659e4709fb99615051f9cdee832a58b23a529c474b4f11f679fc33151a953cf5b9)
(br 121
(pk 8 26 0xc582f47cf65d14a651e3be62ce747b745bd5263ea69cc723888e2f3c51f91f4fa0c228f03ccb48ac07a7cf30f69df171df4a179bba0dfcdc9d8dcbcbb7f604fb962cfeeb970ffe7548f55aed09b59fb04d38530998b6b739ed56c2171cabd1ebb5b9093f51f47a6d472ac2fd2b7158261423aa48f8ed865c2e35bf813e2c25da6bdc9fd353c9c509adc15562b0b85ebd615dea80ec2276d764db9b0391c713abb4313d8713a8b781f08ac330ee2447053f8ad3e37cc89b0a11a44f2ea4c3b6a72660c2eda8673b316a929c662fa21167fb5bf697a3)
(pk 8 41 0x13bf7282a688d4b8f8e2c59986d84275ca8d326b697e9327ada9ee2f73956a3a706a53745566b14b0a64fc972d42b470702b47df036bdca2e11630f7f6cdccf85483c19e419cba65fb1523b6b1737a15cfb34fea74185db6eb3286c5c7612fdf7db92a4ea5fa9762c6a5ea0a3f71f3fb3d3b89c22cfb6ae71f75b4bdd54e6ef53b6a2a5ac617535b3ca9651fb8f959463d0b952731c69e55cf94f831adc7dfb3edeec5eda507b93c995b4a0c6a4f77f0587047f2a52a59e23e7e734ba9d3241b09dbc511f1dbf607678ffb4839dc1de55eb59bb82f4f0a836b74ee7976bd4ccf14ca2ded5d3e79a32a53249cbb3c662f1c7c6e1cedf7050f)))
(br 108
(pk 0 0 0x0)
(br 82
(br 135
(pk 0 0 0x0)
(br 157
(pk 9 39 0xaba715267444b465153a3835b7053c2269ee7bd59580e2947edc8af2b084abe9fa21aa65fb4b8ce33304df076c84c1419d10cfdd967bfecc937cfd07132d39be05f446a0d7b4fb64ed584a216c56b77b9575b4a7ec17aa4ce4bd36a81dc7e2b1b9ab6489a422b5b8e295ef55857acd79194df65a7c2633bdc663d8729caba3051569294d9c213e5e2572f238f5b561a78261f4479283996fa37a5d1f6a5c892f254cfc721b6c88e6e1b8982a4c00edced6889a7d845bc50886d28cf5794a2bb29f340ef2a655f1ebc5a33e6ce4946f44bd54992bc5ad8cd4b8aecb7f92ed4f6111c845af5924213a6847a34603db94e0a660395a9e3f51f086ff2f3aece0776e56115391d1ea377b0b6a378a96761ed2ea64a9094362c0aeb2cabe59ce43b85e59cfe8ab5fe617b2cf1e9766bd406addfb088495ebb59a12c5a1bf654d10eed985e3f2e5852eb737c961c4cc0a6e0f4ce4c33f2f65a9e790aa1c0fdf)
(br 101
(pk 0 0 0x0)
(br 115
(pk 3 4 0xfdcd68d1a3ca9)
(br 153
(pk 9 32 0x2cf2746332cde84e51be8f02cf9fb77b95552845b9c26da9b6926dfedb93d425db6799e53946aef98b9f08de28b3b173639f6b097125156c5ade6f6c2602e2d9a5c4276e9d6f4ef8d423e2d74473994a7c5d19acef346fdb6a6dbf63349bb5b89ec5aa48f2ed5ed5037c6a7514fec48177344a2eb0d74fcbc47317f229f2e793e661332f38fa6fc386b490a766730bdb69fd21eef458b19dcbc22d3ecd7aa4d4fa3694782b6c93ee0fdaa9ad1db61b20ba8a59a7bca0d64c42cb59dce0d5fb8b00f45941ae2c79f1709969fe47ef4ee4477ea50a7cb97ea7392e9e093d7161bc6a5dbf5b9213311c3514b72a7ff86f19c8ee759cdf18b2e92c8eca336d68aabd46f9fb7cf788e37c66a37a9cece59ffc37f9785047dae52a8572f1333cf9ca29251bf0e2ea4cfd51999eda5ea2923928df0529f97fbaa47cf8a790572f096e492758df56d54ec1ce88931244b179eabf97a8d5de37d672cf7a0513479ad0f320cca47651c9b3c4a6f90f560df55bb526ce65678597)
(pk 8 40 0xbd9b43148e5b89827d974255a59679e2a8d5bbd4df714a4d6ecd2e2cf3c9f65dace658b336ad3c9822c9cdefc99fce00f456f969ccb84596ba309bcbf2043fff088671e496e4a30bda30276e880a9a6b6e49337f294e5f921eff2293c8de6ef465ddfe14d6747b0b721377ceb35ecc12ff53adcd64a8e6d495f28f64b72758d46baa679d6db03a1d1f3243cb895f27551fec4b4f145ef2624f6c29cfdf7e8136773a1b65df20909767b9ae8c7ec5339ea6a365550a5928e5cf76794fc819feecf1e59d444c53b3ece8e1096db3b2d463fc27cc381797997fe4bbe46a04fc88a9ea925dfaff08a1dee1aadd5659f978ccdf))))))
(pk 9 43 0x195923d1986c933720be8a52ee7333d52497a3d5f12e4a5b0da7771f5a92e27dadddaa5e64de955cd633d5568d46f32e106a0d4ca2f6164bcb8a506f9da4b95699428357f152663ac5a67be69a78e6a2178a8acc9513c517fb8a3b7492127571f78a54a9ea77b8540b54b51ee0e5bc1a85ec902f7cb9759841983817de80f8454a48cf452e0b95ab99ed665c91add767147df4b686cf49bb56e3aaaa719947dcf72b19cfb61ad5c29ab5b52e5354ee75829ac2d8caf73242893da7da3e3523ae3e05fbf465c9ac0b32652b3b27c1a99726a95211f678d5e28bc6b5c8ad4655e3e9dd351bc9dc2f37233846628e8eeafbab49a8ce17ed40d52a3c752ea371f678ecd6f155a5bddf30d9eb6048380e37b8f848e2f565a8ddf1f8d4b48e8cd3225a79e986a9c7e331bc36e3f3f0e02bf73daa4299754bd3ba6ac21555a3c74b94f838f4fee3ea30b8a55a3b35a655b3ad930665852fe3d39acee751439fa0aff56adc3d7b498eb72755154d1eb3a1d1f11ff72a54f4332e78d488f8b0af2f))))
(br 111
(pk 0 0 0x0)
(br 94
(br 170
(pk 0 0 0x0)
(br 196
(br 157
(br 202
(pk 6 24 0x366ce1dd0cb38bdb89771f8851ece274355bbc17ca150bf0894a42d7f3085e4fb4b3d399e660552f99d49943c21754572f2a436ad)
(pk 9 30 0xaee5e68b60299b1d4f519d8674ef03277a67f08e76393da3d0de6198ae9e1177a9cfe177a67e30a9e8e111985cfe63e5a4db3e19aac7254a8de6869325778542ea74f8ac0e7f1d7d331f99079df0ec9309953670f41f723f9bbcf83c6c02e6676cb0ed08da9d9e4fc3b42ae1d876b8a18e58b79acbcc5bcd8f8f25724bcfdae4fdc5b0b6ce36c719d32f151416e7656113c93a7fdc67d38acf60a7fe5e0a782f7c667aef59d326ee765c422bbcfe9b57cb5e7369d484d9a2b2671ceaa37b9f68f72fad01f6649aceaf8486dc6d6d53286ad3f8bcb73727f5592ced5f7818ce5593baae0b947518a45be63e95b383c7a7ffd114284e1551ece8f1c422b71992d2a7f079d85c8b4bd8e559bc2fca2dd14242e8b65dd565a1781508fcfeaa1c54b26169e8136e0e0b92d56a7854fe071ff9e1198a7a577a9c227ff709abe6381c2a4b53cfe15fb9d4eb099d87a6792fa693e3690da17211dbf55426a711d4e0e613f04f8f4bc2f199fece59c7b1755b354bc223f3f92bf728ca2e396783dc214cafe073c5a78f145fcc798bc9878b671384f0c5b0a91467df0254656ea5b508a65171eead9e86297ebd7c51f8cd5f0fed))
(br 135
(pk 0 0 0x0)
(br 163
(pk 8 31 0xf3388bc5aa3434792b491cf6dc83e0c4199e37b925478e20bbd97a143e7ebbcea3f6de7b6e0b16d917bcd3e5d9bbbd422e707b4c1a671c2f43f9e5c5e686a325a7854678b60d143177a7b0fca86df4be0c477e8de29433d82e50aa54b8ed81f0dce2c3edbb38549c0b87d8e67d9d2a452b028cb1716bbc14f3cfbd434c88b062b78a0772f3c89c2f05cfc17950a98b7daa83f080f95b17ee1c54f0dbbc7e62d141e15538cd2629f8bdc8adeffb)
(br 169
(br 168
(pk 5 18 0x16717139cc850b9c516cc5b6edd0bf09ed0c1f091da4d5f08c56f7)
(br 155
(pk 7 20 0x114bd0bedce61f45b78a7dd9cb387fdbccf978fe5ccc837d9dcbd338e0cc8ac978b5324ac73ade8516a2ce1784d8e5c5b77b5a2f43f4f05bee085ee5f7b67653ec9c214533c24db5db385eff1ff2d26ef03b2b97bc5c23f8a88345650f1fd2a2d55a0a71b49e9cdbf7)
(pk 9 35 0x4aac3972fb38dcbaa78540a371f85c668af31ee4cc272f15b34947a11bbddf7a6cab7b3a9e32cac541e23aad943b8b8577f08e0f65c27b125b829fcc71716a02a783ef4ab331b6f98915e8b84c9f6abe0f72ae03cff262b1730f99b736a620799f6ab494ba3cf2811cc18b3848551c0a664e08b065bd56988e42de4b260ab51bbad48285eef957676d5e289e645ecca9eef198dde6ca450b8d82b55f6b6dcbfdc2b88e15e5ef32bf56396507914b3bf957382b742e1b4c9d94e450a58ebd17c94fb2eab56e8f564577a4ddf66a54866c36a7817d40a66e77a69f0e61dc5acf53b1ef5b6fe397edb3dea5db7465c8dcbd4f7a8cdb67f830cc3c3f8de0fa54b8828e42fca9b228a5e9bbe7d97bb62e05cfe06ecda28f5560bd9d9e8e3fa2ae59ea665aafd45da782f263994f6add3be2fc22eaacf659d1c2941a467a23968662eef210bde28664e22cfb3e64bd0ba9a055dfa92e2afa0ce71991d97b4cd77c67639bb8deaf9712de6dd68a5e995b325dbd4ed0f30d3c361783eab139ffcc33f71855acf6590bb5cdcef51bc2e1170b28e45a9689d4f1cc5a9f3777e83dfceadb53bdc661b4cabe7671)))
(pk 8 29 0xa388a407c6d0612c9862a6b725d19a640afb0d8fd5aaa02d695a17bf58e339ccf2f146f2d57de987ece6dab554b57be2c931c43cdb4181cadfaa4b2cf4e0f317949975286a29e4390f97417894703e4d96aa8e26dfa6f74fa0cfb3c84c782618db36e0c1f49a285e7ff3072fb38c46625f9845ea42f70792a4cfe715354e5d0b54f1e860ff68cb47ad79a9a95090781567dcb6dea293f84e66713d871af9b9a701397fb9b91f96a41e9b45b4a7d82909733ccc83e16c99750cec09c3e12472e85edb7fb4d9d94454cf9bb4f33b4353bdf9c228573a9c1f37276b750c73aa05f32e85e79499e71ef7fd80e6e414ccac8f15)))))
(pk 9 39 0xdb07c7e336de0bbaab41f061555a627f1078b1970726ca9b4da98a9ea743e2dea1707f6c5a97b5a39053d906a905d8bc736f3c23a34314f9e8a3287c2eb1846f14ea833d0a3c5a1ed917098b27153544515b8b8308d0d8f320d893cf0faad542fb92cee5e0f03915563c317e9a8db908ecffb1cbe8c72f07ececa275ba3a9c2e1293056e5fb55079d8dba34e098f81ceb317fb5543096e4263b1710fa0c5d7326d52418bbfd284a149fecf46db7a61707a4d21aaa7583e12dcf6894fda8f163b30e7cb8ac1b5512e1309852a1ec9965cfd8bcfdaa59e198a8664e3f7b533877460fff63d67b1dda2b05e23e5c2338ef330bd3e3f59d949c0f22d184f4e0e3b6f7664f8ec4d1f1a9372ab3ad5adb738474a0bf2c1894ad84ea3903f327b7ed1e0ed261e273f9c59e0ef2cbf1f)))
(pk 8 35 0x15265dabbe4753c2a4a07c7517c0747c7e959a07d9e0a12eea1dfb51f0fa38a5e3f945c40f856d52ef4c22c2302d59f12e2c0fecc0aa9568d41da52a40e9212e2ca23b249c6ce06a7d38d173f68d4b49fd6e5c84598fb1a970a28f941d7aad0553c2ad5d8b2a7081f03e35993f40f8508d840e54a7e771855d452e074f8ec3e63ef4d855adaa646ccf498bc9c1511d81faaa7a9c2aad6d55b3a2b78d99f460c12e8e8fa8c2526f51ba434b90b8ed9c3b431c54636c5af42f0a28fa5c2f695251830fe362767a770f81d32a78571c71f768d42362d2ea72a438cc835c2172e4e3f56bd11fb386c2f41bac3521da3e561ed1e4a7524b3c567f47f9780eed87))))))),
(br 138
(br 121
(pk 5 24 0xefb5a7c3c27ca2bb03146c0de4b037f769606fa7b42dceab2a48ea72ccd37ac630cb3d46f3)
(br 131
(pk 6 22 0x328ada4bb9d675e289c72cd6346f691735a3cf25b4675b8ee531a577e7d4fa0d0f2e42d927ccdea01b9dfb)
(br 91
(pk 7 39 0x177ab2c6f2ed23479e2d934d4d43fad6e5d0da55354fb1c2a0182e270f0889abf18a8348a1969abbe81e9651f98f599965357a9a691b1c5a9f0dafc227d258c82d8626b3cd7837ae5094b57e1d92e59cbd2daef5039f5e604a319a10ec291da40503cbabb768e8777981feb41d1a544d258c515089f4632b16e2fceab)
(br 159
(br 125
(br 96
(pk 8 24 0xe9d89d7aad0dbbd0d541f1631b54fbc827550da709edda4564706cfc3f60854d381c8fff798ada48ebd1fedf06f56a1d73074d71e2a01c6c2a2b694243bf8673cdb8a6f674647a58364d6a8ec0b44851e3a16c7302d109ef45393bc1ff25412e68357da662697ea4ce4aa13f87c2a69d0c5da2122dda2730aaaa7d357a64af27a6efbd25e8c2733b979de48a551677eae3b5e85bf19)
(pk 9 28 0xbe1e050fc5b9395a8d7b344d4a8b50797718c367b43a7e8d0c052591a18b54a8e9fc920fbb50e31aa44a0300a33a9a153ad7938569fbf79ab5daab2251cc87f2e7f93e7fd380da4947fef21da4741f53a77033b5938e9bbabe912b21db59fef2e2c352d85377d3b9ac4ea7bf798ef9120bc8f335b662fa8df8fc820f93f4eb9668fe8f1d1f85341ab19292cd64fd3bcc6cef3dde85bcab4af59a9f07cffde247be1d4e2ecfe192e2ba30f0f32f4349880f43d11fba9fdfa63e5493ee60fe7c8d3fadd044fcdd1b491c672571443f788f2ea7208b69580d2ec6f048d93efe53d1a6a424d0cc0c6d2aef81e4d1fe1e671761125f0316acd72f335d4f7ab68751a9c39e92554dde2f91a07d3a1cad3e3f0a12287de753c5533eab626adc3c6701a2f8448d23a6a37908ad462a320467c1904d2de8c3cad8e37bbc9c1398e1c03831cbc034d4227fbf1355343b1a4b95bbc1115254675198cb25fa54c92f85060e0634b1b54b871f9fd4655bd23495ff2e4a70a1e37a6ac725f08540eb3))
(br 171
(pk 5 15 0x1440a923a2ea2c595e76ed00db9b3990083a0cc5a30745cc69143)
(br 165
(pk 8 26 0x318ea03656916a4707b711c85d22578fd0c8e390bdfa55eb013a104e4e66e0bacc7f51268ca460bea305194196627774f5e92395832a31343a1cc1d10ee7ceb6ccb32b85d18c744ef592c04e7455f8401fc11f972d5c4f455e021fccbd96f0479a72389c170a4b134d300da56e7d01cacbf690221f7a9de08bab33981c0333812e6609f5a5de951f45db37fadc60ae8ce698e28109cacef0a37ca3218fe5c24331fa6d5008e54d57bd68f51a0d1340e2b8ee784faea3c25e18a45a461de8a9aa3678ae7b017fb66759255e12ed0adac2bc2a907eb3f3)
(br 163
(pk 5 21 0x77df976473e99e159497cbc03088c66cc8f59878ae9c572a672c6994467f6961)
(br 101
(pk 8 28 0x18c541ccee9d0e54ce5da34c1f07461074e33fe79b97b6f1cb1c1eb708938ef5fd1f7407b187e47813daa8ce7f0bbfd06739b00f07a42f93585220e49d7e153266933cbd22a72deb60ad6a26a546e92c1e11f59a49deb4d429b353e62a8a773fa9c745ff2f1903d19cbc04fe070cf794e2a1128c5c9b268c69101e0d55335e0bfaf4a80bcd9a6284d190a070669e8d229941984c653eb5265fc2217551272f47)
(pk 9 29 0x3b165da273e9665c8dd06ade0180a1d7af5a8b57e9cb72b7ce876862bab7c25313bfc148ca282598b94f5f29ffc3b0e4729c28741c5f91e8f2f29cb2fef31909b0caf4f6edf5b2afd0614b7391f8542c9dbd643b59b3093998a327b56876b3077cbe4605831fe83137a650efbf161ec646f3eeda70d74ee5eca4239615be5b48bfa70bbe706fe1d1d8eab30edfda5dac2f3319eb3978eb4bcdfe32497689be5ec58bab4095a6b3d62e2799a302b1e8c3691434ee75201a7cbbf2f09c4672f07088e9d334c8e0baffe5fdead08cb8bd74e9f3a9ae8d9a0192c8e113fdfabed2831237e021e39556118ebc397c8cba87a71969ca7398c89d327d41bd631a9a7ed1c78aa9959a1c6323a0c150c4e02af8636545f2851ace9fd696ca39f02e1b721d6e4d690331e51b97aa8e64626c1a62c7e3732f11f4e24a3afcf))))))
(br 165
(pk 9 29 0x28f283e911df55661198a831c84a1bc9754e333f83cd773053aabc176bc56f11896b98a29e8dfe57e7432443cdb9ce9cef3984662bfde9b2bf80eaffd929951ce93e63f3ac8572e8e4089f3f57ab798a7f4d44e5dc96cd0502f3999ce0957d06af2531467791717fce7359827dff6a3aacc948f7e330bab64ef940307992f2bc0bb04e8772bfd8f9d490b0196411730fc05fe858ff0c948e330fc3d040fc1f283eb69a95e15722b7df83cdb5770fd4e0a2585a5b430b83c664f54640c8e6163fb05e0a9a1e6ab66a275925320fbf6049faf2eea77d1e4018797f3d4ae98a699d35d236cf296639153ca7f47056347f0f5482e2bd6e3f08d72cd2461c8e8313abe00d9472b7864a330b9e47d0f19318aab3011d0b8289c25329f578cce6fd82e63c2073477f1e12c320b61883d0c9c8e3f0b3cff299c0d313e8e8fe0eb72ccec550ffbd065d19b6a5dceeed5c25e14c6f1345f19ceb259ff5fcc3a12a73aa8d4d6cceb42dfe4941a3ce6af0382bcc63012a473eb)
(pk 8 24 0x18d3e3a7f4cbf6f339bd607ed721f5a1d32e73cc2b0b3c4832f300ceb1d613f81c639f1bc8266bf0077f67bfc1cd3df9dabc660badc14ba0f4a1983db215639fc6f028073e3f83816fc9520c1f28672c9dfcf4e397aca543014cc1eca6517391900fcbc728f078de3a8734d350ff0afd4feba30e5ecb53dfb714d8fe8c2e4b2c8e52a0b57f9d467050cbcd3291bf34edc94fa111cf4ee5ec211cf1982e1e15f5d5a731fbfc2317d435e699333ed06e5e4b0882f9e191ca9fd6b3053bfdfa467559a555e2689c637ac967d090caa47ff2f799cbeddb7db7aa8b7e5e7f5f8c6d766a1a9c57556117064e47f4128c76172c8cbc73ce0bd8c24e5e94e5ef303b6f1cabc0beb4fb9c269a32dfd749609d2a64fefdbcc820a54be81))))))
(br 130
(pk 9 54 0xddb27b235de1ba10892cfeb10482afc24bf3311b37fcffbd4b63ee49769f1f5d68702fbabe1dd88fb4d0fcfa96579f5fc0aabb63ff5cebed2343b7b63f3837aa3b534227f58c2c7f0710e95234d354ea8de1b106fdee25e39cf7ad94d422534281cb958c3dd8c65ecc9ce8631b1699534ae27adc7feec24136ef5089d6bf012e84f29bcebf3778b15f8b6ec48bae662c085077ff0b09b620181c00bfeed8b3339e18fe634ca51685a723dc764ae759d8eb77f24b344ef56489e2d059ee0aff169d6583f12332b0ab674a53476c58845b46ce2d0b5c4964125614959625b3885f4129659fdcd9257f838149e6c81a469d4c8846627eec59c290c9f92018168f860a3edd87633e70fece4918d32c913c72862d02d1464f68944b059db5d9a8659e9b032a59e0fbcd4e1755a5c71)
(br 133
(br 156
(br 165
(pk 8 26 0xb68b4dde10ec99d7ef3bcfb15f9ce79f1481f9030a955ac393788e8207bf3ea88ed2935a0daed95350b0eeeee873765aa061983da45a490bdf854e067baa3d857c16ae2395c72633082fd2dd83e3b35bd48e411ac3fd610bddb58dde9419cf3dfeef9f6cad73da3c25e7514933ce0a45f7ebfcdb4f7de390a699bb3b0b93c396948cffcf1682a7c2347b5c4f1900adc4fb61518aeffd239797691ca2c1d1e416de0b)
(br 159
(pk 9 31 0x1d8cc0e05a8a1d8ebf7ad4bd96ad86eb9d200e7c3677b04fa3f29b847a7530a7c5feec1cbff5a6d221902cf10f348ec82371f9986605a497af5817da9ac18830f6ec4f76865a60764f34e10dc18f59a41879a6d75eb58e6cf59328b946736da3c323535cfd58d06f593d2aab35ce42b7ac166b9e936f585ef46eef475567e016279bbd715d56762f93746bd9197bda06feb6ba23493c739e0fc16ed91297aac6413dcd645582dbb2cb367c370ec9e19ca14478553b972278e40fff610d82b5a3f0c6f23acf5ebb544cf2eb6fddc186a418c85cb35469371d55558064fd10f848dcc2862dd8bfc2564b06bef2117d849e2a1726cfc17cadd41b853d07cf5828fdda353e8e67417eca7a42e787770abd6976b5e7c823d617bd4a8fd44c52ee1a8ae666ec82ef0aa4536629255a6b4c43107d46371d90656a0c760fafdcc742b393e93c7a7506a7e0e35ce6acd726cfd0a4f1fb3c223358d06a44ea3d3c482558d4763cd20399)
(br 161
(pk 7 23 0x6503837dd69063decf2b4aaed2ad9042b3e3a9d89e6997e0381e079f55b9c0b3580b3b8377d35615eb6cce91516a3679f673569ad06699f510a0567fd634850a815225958cb92ecfa875ba5f0d93c488ef93de4676ae3d7ecd7def58d43d18deb0ab4c83177b0e615a44f02db6a318e4669738eb6f0c422ab13d0b99)
(pk 9 28 0x20c12482d66755aaa167db3c8593c6b399d8f373232c8560cc189e2f0d64f0cc89e9854769b052d24f2eaae167aeb8e6922d4fb551d2cf791fda2a9564f1a5ce0c1e7ada71e918067d86a1f0e653de3d4d81c82d2fd83be784f0f8828e1d2b35c461aef4c54f904030d525ce697dc7a81a46ab15d4664348ce4f48865ac73ef7f8329235d58325203527b5d57685e7aacbd86e3fb997ac2f3ac0fa5dadc4e980d089c0c67503569f554314d974ea293dbff3c32726135dd4057eb6b66a89f64736fba9047ae67a9cca4bb1e158c40713c66b213c6477e900c7a0f064ccbdff0f801cc9d07a52ff178fd8f249a69f0c403079d4661d293b3495d563d6ef993aafce66e235fbc571ea212f3a8eedb15cef6e306ff20d74992934e520c3cefa999ed717864e46b15b28146b91278e9827a94aac1de0d531c8aef74610e1e6999cb23991fa5566b0fa4473c180ca3390d5da9198c41f7bfcc521209df0b176223336d5030a91c5dd29191e720b))))
(br 161
(br 159
(br 118
(pk 7 21 0x5ae7b076b81797bb8a9332e7752d8fde9725aaabe9a9ee18c332effac0571fbd5be18a5cef4b3b20d174549a4b8636161abf13a0c4d7bab62b9477d2e3cccf78e636caaf9d57aacfdc40e9ec4d08b2838235b77d0d0ef25677df749a62fdcd855b2ecfadbcd242918ee1984dd94692b2ef5a876d31f4abd30685014368496ee97669d886e2e41)
(br 125
(pk 8 25 0x3f3e90fbd3213934197032c883efd713f0cc601b536e21de5d2751329f3f372ecd75ffe9048d35c0b7e22218be18e94b1ce8c3997e9aab62f80daf2198c33a5532ed467523411fd1b8a8d9a1d952348bc9ccd60fb6cefef8f7319cd8e76377af21aee3f09d3e31838e6147b0e6c681c32db6de2fc1aa8970c8d36b95e475b74aadb43918fc16fc516debaca8c3c7b0caa69ab0b28c6bf51a6465ef152fc29581573431592d853239851fa8c6feb)
(br 174
(pk 8 21 0x12f1bda46336d19d7a0bed8aed727c142e2bf69b79a706010baaa9a12f693a9b6b5c6cf2a06b14885506752ed54badbde4576d9b6d31a60412f177b122f6988ae318b56dbb4675556a9a41ae8dcec51b1863dbc6e84bdde2ba44f2a06b20aac6a6a81abcc51d9e6647ad065d91af24b48b010afb7946649f951e532ca6d4afcea5d5556abd63071ba6986f1720984acaf597e79323f0892d40ceb57a9a698ed22173a905de159706441bceb809d6bd0676cbded2b5f523c87c03eb36decd28ab817aa63ea5eef9d62d4fa97ac797b01a21b6eb992f4d43569a251f5b6e6458bde89dc3)
(pk 9 31 0x1d6ca1b02e156cca1a542e5f99b3cc79f27e1d5b3bc3c366986a06f5f2de97702bcf8cc6f078664b2eeb6519e9d61eed97a2320e115d884fe919d7b2b1c1e34cf95cd377be97e0b223741b17abf2ebca185cc567e1589a62b4fbd64e31d86a774a86b3f2e21e1608d2699d4f60f6dde856152211a5d06d60ddeb2661974350176de9eb974898234e16b0700a5d7a9134c2eef3598cbf7acd39464589f87c766112e58ebba903e1de99777b83eb767c764b8c83bca1118cb9774439f3da45b3cd236914b93f95621e5d39a46f7271ba4bac4dc86373ab1d2efd1725c2e07e1bf07e6b8793ac6af1b864ba735f80c77a7f5c1f358ec030c8a92e1ecf8d466806110ba0dfab17d1ba42f70a86ad30c6563ab2a1c66d262ab46db6309ec41b0d5faad69bd3ac1f0c4bd5d53419418106ad6c200fb4a2e61d8332eed39af6bc861a9d404ba3d58ce6ed16319699d6916b21d86ad273219cd5f2e021bf6805acc600a1878193b33359de3b58cb86b7e0cc883d5))))
(br 117
(br 179
(pk 9 29 0x6e209c2710305cef3f85c1a6cac5ce17036824be2fcfcdc179037ac351ce0320cec28a584e71da673c3d41a94dee73829852cf73d304572ec553c8462fa1c4a81a4457513d75b3e4183efa550182bd69d03e7ca75476b7c124d0e87b233787958865ebad86d04efa8c0f98caa4bd7348c824e816fdeb03687ad2e99ce6e6a8de3a0acf33c6c5c613d9926410d129182c318e8de0b67357c26062fa67bc1231bb5441f1bd4675816fd8e945475a78bbc1d649f27c365da0de700cf127c287bdf17c12319d4c8de1d16f2899c4e5dbd7844c5f49a0e85372c52ad72be36191bd7ef71d691b2633ebbebf1d1a8742e515ae79f064d340c9d2316f2b9b6990ce741609579633183e37816832c6b474f11bbd60fb79ce0758d4eb61be7052da26b65b792a4f3e4a643c81940f5a8bedc4e7d23bfa52c13cf9b875ae058bfde0f3ce7d83caf5f0c7ceb85a2ae02dd31dfd757c3ba1c06d2b44f5302cecafbbe3af58dc0b39b04af6b817fb1536367dded24b003accf9e24b306167e9036b5078be373a754af7ac327d9822942d5a1bac43e5fa5b3c83697cb1378162e510ef3d0edbd0674ceb9997)
(pk 8 27 0x13e199917d6367bf4cfd2373acafdb265ad2af5864d759bd2f5821bd183e31906732e8ce91358ec32db18ceb015195c377389d22591d83c7a0f8c66094794622c4362f9d6a20f07cfb290c933a4adfd1ba3b7ac633a0d836741f18ea899053d0f6c6a309782c0127ce85e31bbe3b7ed220f1b071067d8ec2f3aabd63cf39837fe9b7e90a789040b858355ef5cd227d2c7ce6b518ea64b21e8c477de0ed0735e7dceab6f15d323a6b01d069a7f49f3717c839e678b8ec0b97))
(br 165
(br 71
(pk 6 26 0x1b5e71abe93fde0d4e8d311a6a0981e106b8e3b32d89538706b7e41bb215e40c7d4a677b99dfee6c8b92deb7e8bb4717c6e15)
(br 102
(pk 7 24 0x2182db3ef8fc5f1eebd45bd6f23a0f9f13e0b5fb6d1df0cde3ceded90b84404871f79c2e5db1af58ff3cb143138166e56a8b3acf6590ae08d978de9036b5078be523bf49341db113e52c49e67fe9dee647)
(pk 9 33 0x1ce04fa6a8d46407a1d5b131cea6a13e110c3f5cca1f8d5a5355ba3ac2ee83cc66914c3ccf86a3b26887841a80d3e5572da0387a8b19c1600b6bc33f4d42989adbd3e5f00b1ab09bc87f5be8d334bba0fa7ddf1a876fc3ff732b488c5f04e69afea85ecd4da6b02c3c3be3583654e77510ddf059aceabff59069487f8407bc3b67df5323b62aea6fe906ec83f86ef89a21938790b3f6cc043ad7cf06294d7e14c3fcaf20afb7c8b308166f21a1642daaf234c80b07bbbde35d8bd60170d55ce77a5b22910cd24e698ed45878ced93abb57e6b568de02fd6797d2c0f5f803871a69f13b0807ee25b046f1c5caa9ac5df4cbd6e64397e03cc8d59af734d536c93c551a84e059cf3eef8e89e99d2698a43ba3573f71d9df06bf4cd39facadd8888736383d355bba4f6ed21de4d31ef2a7c321880805bc86219016534ea8f2c101de2753f7847452f58a90ddeaa3b6c8ef873e279dfdd08c1adfaa6b1078be13c457617cbfc2fd02ddaad41a278de3f738b83ec377a9a027e27a819d425ea9845b79cc2ae72ec52173701aab4b2f239cc862a699f0b06b0ceffea1cd7a4ef879fad306abb2fcdc43d276d917c3bca2947)))
(br 183
(br 113
(pk 3 4 0x540b0f0d563)
(br 81
(pk 8 31 0x4187bd6835f865ae5d6da1dc0588b75be2df06ab545877a06f20d436d0f9f5927cfd3527fdc8324416ab9573594506671b37903a4858f33f5f05b0e9bcd3fa2440b00eaec2afbcd8cefa1db25daa8fd84b283657bb9d5f3d1df0660dd23f66976d94aafdeb610dffa0b61415318837910ebaf7058fa140bce0ad5956040363017daad3b1765d131692ca17064c42842af5e0545d5835e735a8da31aaa8dcc0784e030ee0de407816af9d4b23f6573bceb87674d32d8320e31b081d8b6db2cabeed5180982ab73b0bc83c7bee77c740b1dbea4d37a00c6b0c2ff4b29dfd9b9c52c7791ce1b7915bd68631a559b0680476e68751b5b25d811ab41bdd0e37b345f2ece615849e19dce01e7f0c0656958e9ac6d82c2bba15010541feb3989ed3)
(pk 9 23 0xdb41a9560d0155bf58e27939d31bc3f3388454d6e739c1ad689e0d05b07bea6a3ee6b6d0ef7213a66b7e851ac1506814f449298eeb55c2adb4389a3f052f83507efa1aafce985425cf0689f94184b2ef81aee8bd873eabc55cc55c082906bba7adb6ab83526b9c51848eddd17db6a9b55cca6aad5fa0d5f47d0a1e5aaf566b135ce855eb628b0543439f52058b79ac3db61dfab7935aa9e93e552718d7e350354b433a6249f0384a100ef231afc24be092787a3a686362a5eab4b65e1e85e71e7d7b7826aac4f19c04a35b4626533a63b25831d6ff7c24ac0ab118d2ad925afddd34dfa05e956ce669ac44e6b1a7b63145bd22835115bac24e9b1aaf8c67a0eedb08ada507940e0fa795fbf4d383dbc0a4e5fb98f29f7ecd31b1f6c60241b5878140f3d6518c0e6d9d556355f3b0286a4f02fac03436ab1511)))
(pk 0 0 0x0)))))
(br 166
(br 152
(pk 8 27 0x6b25bbe1dc7ef57ecba6c3dce48f4ac7ded7139deab2ee9093df96d5c3d5bdb7bfcb23d5249c03518fc159715dcef60e8e22b83f4677a6fddce83016deb1b4998ea3a1bd2e7a9700c1c85351d2e50e57fd6834493746fde41bcec703df4dbe36fa4bd554052e377afbd63073de4b1980d91b9c57d202d8e7d908b55107cf2f534fadce3754d7fdf86431723b3c01418730d2320db2e7e3c9d559ea71738a32766896eff73e8792e8e01c3c36bf9a8ab0fef81e2f943d8f43c2a377e8e21723bd91c7aafbfc2356b57138b50b93a9b0d8ce3daaef83ec7510b8dc2b948497113588f9ee76990d4594d643eba6a56cde1b7f83ecf238f6cb632786634e1a085d0115f48f48ea98a454cd335bdbd4ea2bb9d23007df0bc32b)
(br 164
(pk 8 30 0x18f4d42ea06522b58d8e834f5e97f963fd03fad023a6da918ddfa33503ef01e52d2adf1d65213d49b6a818dd5a336de12e77e9c40311ef548cd335bfc7605fa17158069b7b8a91c14a6c3c4f0a72bd63f3ec3a6914aacbb13e3cdb5b7deff0fc526daff330b9df23090cfd48f0641d19de9b019a69566a6af5afd940edcc7a4651a33ec1dd22452168104df4f6f017fe6de019b89b5d4d4667db28a40418e7d96f6b6017f84807560ffbf9cef1d7fb289cfa9b559e9ac83dce69fa8272b2794404fb19aadb63a351ad7497a6619cda2ac072ae9b34c379685c33f52c89f5f066030b809a62daa0b4e89b66c0584cc4d31480c791fceaf8dcd24f3feae3c3)
(br 170
(pk 8 24 0xf6870a045ed7449121523a819c43d071b89ee702c32b64e46afc2816c2c389d964f17714d9a37739b7eb02ba904a1bba4b65b342bb52b60e0b4be1fa4f5aa6e25d4373998ad168557aa8d442aebd1b0a22538f519247b0f34c29e81d540e294d069e9ed556308fa91e048e1543290046a82418b422054d9b6a81a8d06bba521c4dc0b0dee2b15f7e3b3d90b2c4e0548b2c9e479585366977d23f7ac1d945c38f62b1c5fbeae748b0aee814527b56af46a1134d963fdb34bd60e01aa433a90d4d37acea291500aaeaaa6dec7b8f26cb48feeb48bb9657c19c50c2ec3829761b1c4068444bf72fc2bea3de90b7f4dbbd1efba2ed03005ef2eac862948686d5be3d9c5965ca0d5ea0611af7723f4e2d30f1ce6eaa67de5520eb73c3dc397)
(br 179
(br 117
(pk 8 21 0x2e60d0ffdc3f3717101a1ecd1bfb86c6f52f15e6e2ee0b0a055c805d2f4d476aba46d9d41fb55e806bf439f47414fc550702d55cf456cf79c551d57e5c8dc881edf3d52f4bbd405850f79c8d271ee6e1a92fd60dc35f7410de2e078f41af3a6a18df46e0580e74416530ee93d47f2e07ae43a2e03bd7d60d41e3d8703c280b379de0a5dc073e73aab343f06d3fce3b756906b2e0d4def50b824ea6a36a742f890d50e0ff701efc275fed87966d500d0e1ffa974bddb3736d7e9543abc742e5)
(br 159
(br 202
(pk 7 22 0x1e1ae93be4637213bc2827efa5e77c893f7e77ba85dd20718d5f5113afc7e7a5502dd31de963f3a642375fa46a602c05cf81f44031b8a95b278147ed3eb3bd044f8d5dfca3d8060580ba980d1bc4f0d5eb0a8dd8e0ad306a4f85170f496a2ef4da540b2c9d30a8fdeb2085f6c2f81524ade94db5c05231449d7edb41a7cd3489d42aabde172b)
(pk 9 25 0x17fde017df232e257cec59753bc0d36fdc034d9767d176dbd2c8227d7554f40f66806f5b4c6e3fc1632f13a62f58ae27aac280bde691520bdc04f520348d421f4cbc963d48915702d232177abdb67e77abcb1d5247447698d0301ef7134dc655d4bd5be910ef6c8355ed303dd300cdbd6aba48f5d40cacdc8b88350a7b9b6de4dc5b3a945643bff245b9832ac569206d2af36410a9d4dc0782da43557bbc4625e8d7c9b477b66902438fa030d4ea490157d8ecad3124b20f3b1e1f86e145c7df76680e352e4dbf2fde417ac3d468ae171729642254e959631eafcb900856aa1c572092c3df70b908b92b9b4056835d5310fef2a67e4356513784ea23d1f8502816a64f2b6aa118aeef9f4560d61c1637124ef8f0ad6308cab0f1d5d5536a5702c8d2fa491a6c046eafb480f560fc1dd40d1745d0a83678e8090554570bed88d3343c961700a115c41a99de561e82e50a9ee6e2799a42f725e9c779))
(br 99
(br 165
(pk 5 18 0x3cc1a33997c8d069105b3ea531b48ab8ecf7de2cbe3f6f9ea4962b9103)
(br 177
(pk 8 22 0x96339449dee74cadce77cf4f53b26c3b865e609c0c04adfb1dd58f72bc74f86702cbe4e158900687a5aa613a0dafa1da89bc05e697f95352fce81f3e2793e558ac3c8e3c8d41cab04f9de1d44b2faf21c35159f44f3bc2ba62c6f7ce4f80d0554c5fc7988767919cb68564e13f284ef521a825355f8be3f3d2b62b3820abbc4db04f62d5abbc14c53edbe1dccbcfa13e243d44761d5d1bc4fb18355f82f39567d4f84b9c0e1bf289f0e03a7dea3dc7065e836f79ea58e1221a364c406a2d8ddce1a84a0d63db)
(pk 8 22 0x48c561584e5035d6d96457232342a4f925e65ed7ef2b7c03016decf1ecdaa8755be91abd547a923818acbaf52778e088d2b87a24e7558f52d9aaecf03854964dee45ddbc793a034a3dbee98019ebe8369abbe5ecfafc4f2ab1c9c92f5824a200cf49c293e3d5d3be2a58e6cfdb6d364de50f41691a5e6d9d93e837d431f6f271e972877ac3d0a4d0ec140f018543bdc8270adc8ee0d57d37de65240cab36adf789aa2f58568da2147ff26edffe9b1c89e877aa8daab053fd0bd66de09c55ef4b18a803ffd5c1a09558136f10d10a8db4600e0506597aa6de5ea4f70395c57fbce9aad53259096d4d855740f6d8ebdd3ebf00c2a876de9ab1d9aab1d3071e9092d532b7b)))
(br 183
(pk 8 23 0x6ae0b4b87a76121a67beabf25e7c5dca1265ea8ae34ceaac3d3eaac0b2be833f4dbc95f34d3e972597613ce279de4bf585c5faf5b7b1db26539438f4af058eab21d9d07636068ae1e42f70b8a876af63bf641a0b552b00b0deb234d7e0f05b18d3f7aab1d2bf542f9772e4bfec02c3c0e77de030071da2ab34dce51835ea26c3c1657de4bf34dea9f57deb55b281feee713cefbe3c3a1a8ef6c9709ca50e77ff9c557bf67a958cea26a7c5b4ac8376c7a138ab5d8b627bdd1edb3b175632c9d5e998a795eaac3c6dd58f57a629644f0b628b6d951e6737872a33aaad06f57fcdab62b85)
(pk 8 25 0x29b02c6a00cfe3ddf0070689eaa09cf42a977b92e923f2535fa0d0f065e3f21c540b41ab189ee78f3b01fee3f234baefbfc2beb212ac0bf51bf78f506ad3ef079de2a172388f7bf7938abdeb90b21f0e0358342b2e9b559d323908485c0d1e9931b63cfd36172383dfb7a848033b2ecb60a9de171ea46b25dff09c2af5bdca013dc2f2e0b9648f2e4db4bbde7147aab0f0de6e7c0703c064113a5b1bc2abf25303c4f958e5665738d33fdbce706befb68725afce984aac7e1e379ea5fe46ac6d938a1713482e71b9091c561ad4cf7139762c89e5d5b7f92f3e15924b2b186deb361c811e85)))))
(pk 9 30 0xf6d2513c8e409c47a9c5d429ff00d69eb12093300dce171f8acab7b8c64903dec34da4ce4c4b4033044f9b245ee367a90c6ff24a6c0852f57f9a62d56b9c4f1b86deb15bc43a660ee921b41a69b9c7a37569e23f13c2a15e50c616cab297f8d35d1d174cfbc24e4ef418f1b92d9195b9e0e438fb9e2038e203244160e63d5ad2332d4296da19ce98a2d0a5a64627907bd9f464702d9b6d8462bb9cce3d58c522e85d55b6cea1b338b4f43dd27f976c6ca77b4c6f3885ad33e696e5b37a6fd9d4ad9b7b9e5ce33918f6240f453465d13b724909913d9c817cb7bcac2784fcae7cf33cf2043f15b9b3d73afc57bfc4f2bce7dd7e3a1207d598afdc8ab4ff271a716cff02168e4ba02920116924ba39697b8f0e28e14aa28d16c7bc8ebc74e5e416c04f6ff1341997ca4cb9e8f32f49968e4197)))))
(br 114
(pk 0 0 0x0)
(br 191
(pk 8 29 0x2fdda47971c400f2bed5a0798c0f7b7ac4f399db6dae156e72b0f8e43677cb962fa388cc8e27b5e3d842be8d1e758e925da729b6de474fac6bd017adaedb3984429540324a463788f8603d26071e5f57c15a35033b21f683ed6a715dd0ee6c31516470581f12431c91e6451829c466953dc5dfbe3c7b053cac61a65e9907da437d6385def1b2c60d0710f0dcf82c99bf3bc86d16f4ab6d6275b66990a170a809cc443f0fccc1eb1769f48f11510f8f607e3c7b0586a6803a3013991d324e1c5255a02bde860b6995f9421afdea02abef8f016711d39b2b9d5a7520e8c56172386cc6765183d84e6bd557684b28ea3f5cf4588e233bb4e44f0884b6cba7307deb6baf4751edbd339e178578078f5198c361ead6ba1a65eb13ced350e266c2dbd9e17a5c1f6b)
(br 176
(br 96
(pk 8 26 0xa328ce54d1d0177a3c51397958a7c7219883cf7e69c30cec504363c3ca8ec6bc8ef703d7e0e579c441ed219d1a6193e5c24086c31c5ec5faabd308cb88ea8e1a4506ed13c2238abcc60019d51e278ce8d4d393daa98d62d705258e80abd9eba3da190d748e7976bfd627db3c16c61abc37824765a4633a16fd5f98e6cf741abdda388c66987c47357150c5fe750c61e557659fb33679ec15cc3c51ead1e8dc565d399a7542707abd2ad9839080fee39abce95e3b220390df9af562c44f067113cd713c8348338d88ad8d33f6cb13356d2a870a07803693b5e0cab2e42abcb10cac3613c27eb84f27ef054c6d6a1b515d5d08b1abfbd3eaae67fb9fb96333dcdbfde1b3f07e8731d6d62247de3ab1259f44d65cbe92d)
(br 165
(pk 0 0 0x0)
(br 71
(pk 5 23 0x219997536027355b9c2e2b3d5fbf58e835531c42227bd64742d9eef)
(br 175
(pk 3 3 0x1897da49e0f)
(br 199
(pk 0 0 0x0)
(br 91
(br 159
(pk 8 23 0x4307b31c30ab1c1cf60e3f57dfe18bb4d3af0ba8cabb319c87ae17cdc07d34673303e44070c6f6db19c667d7a618a8db348b3a5889c295e867d5341dffda4ff70320d3e6986c861dc28bba63c0a2f9580b63ed0b90c14865f333bc2e8797d22c3148cf2ed0d85d2c534ffb1c31ca0dda2b0979ea522c31519f82c3819c9a6119ad1ed79905fc7d8c0ac782c63658e5743905a30e5ecdb532710bb27c36699d37fa470c778513a7d741657df81e0e438f6578c67313497fa1e3f01a75f71e75c5d89a58df44e6b3a673516b92c23038c66e218161f541c40b2e85b107e0b4190821a71658e523d22b0b801d523ce2666babe666c5d48cea00cba3748c734405d7c310e68c39d9906789c40587f5f54873243d72bdae0d)
(pk 9 30 0x28c7b66c707579091dfeaba3021cffdd46dcc32e855622b41a6748efd21e9184bd8fde557439a6aa69018ef1bad81c9b52d3e7b8ab9c4bb109cac8e22ae19d748e3a0869a6455d635897618bb95814487f3e1591cd38343e3c0c736f63101eaa3d898f7a91eba9169950348ff4f7094f9549d46338e862663d8cfb41603d0c8e75b6c158eff19d634651d7df8aba323b98af0a82d5545fe490e574633ed7e02731101f1ea2375510cc6ea0ab123e8dfed603d7efd48ab4d6150b84456f5219d319a6ac8e7d73b1d620a33fec57bd9c0de0afc04d60f62b5e2bdece060b4d863023d499c91a23773ac4fb20e3d748fb180b018b185ab01722c319d28ccdfb4c8bafd9ac4a4624a8d1ce2145feb1d23357c04fb39ab61b9d7e3898f561f1ec313a9adfead55739f405dafd089cdfbd7))
(pk 9 31 0x31a1d1a6422d6ad75f91c966533bdd3176b7d562ebd8e98901769cf4947fb3583e0ec305ff74fabe157b0c600c39f71d87a4c76998f5310c9c284e22bf010760e648351d624cb9924ef696b0c7fb01602c4e73d2ad03cc6bf08ac43f1e07a2dc38f7ab6d0684aa6699d691abe2b924310881e636bac57e5d1d56809cdfbaa17c5d02da6d5f9097e74bfde117755be58ba60780c9b4300c6f08a775fb1d320e07b9854059ee0e02eac636b90c555a4ee0305fabbf01d57325f8724e14ab4302d63782ad3a64b00dda7b4d80b2ba3f6fe92d0ea8c07d358eee9442b5c755aed0bf1ea34d9ccb4e28549bafbf613cc91db6ea169a5ed22f521d7eaf1b60b0a91c31d1232d070ebecd224040c4ca674d40d36eeaa8ae5d479299765aa9846f508b2dcc8731831a53056b267f6436cc3e038b68c7baf823755893c4785e7)))))))
(pk 8 33 0x3bc748f76b5ac781663a4032491f530b8d399349d098f7e9534e5ae9182ca3730e6be2bb6f86cf33c44579c817458a33900c0b189d5626b074279dd3ad609e6f992fc2e941a5134c385d068f444bf43c719fa52274d4d3996e8f4236cd5f1ebddb264775c48f4d1947b4d20b1ac875e5dd85ae2482c3d6223e19af7e032d00656817a45a9b3180b638eafdae91974059eb108863541eb00c1618e84bd5f7682cd71e62af46750c59e24f58ef1682c3c3a030edfac40198c0f113ec2d021d4793c5ddad448e65f96a6c276f0b5a30e8c5ce1f0b5ceb118c4f6585c24142394d22f)))))))
(br 160
(br 153
(pk 0 0 0x0)
(br 189
(pk 0 0 0x0)
(br 169
(pk 0 0 0x0)
(br 125
(pk 0 0 0x0)
(br 109
(pk 0 0 0x0)
(br 102
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 175
(pk 0 0 0x0)
(br 131
(br 157
(br 132
(pk 0 0 0x0)
(br 118
(pk 1 0 0xb3)
(br 108
(pk 9 27 0x16276ec90d1a4135a9869ead39711bee0e14a1bc48f432704f55c6b89536a60ee3b3c42997263ea61b5be6419c462931a699d87666d9819ceda7b511a07f704cfd6c86b3b717c4bbb6bc5a3a4948812d31a71e97194fc525f721ffa64bcf982490ef5e188d5d25deb9a14bc43b0be27dc8f53664ac4b961336e4cd158a445bcbc336f88b34824e09a4e2b5dc279dc30ded4ccb95386cb41a2b668469dc227529f04529e1234b317364b757c5f1227516439719a46cb7690c5d63c9af88df6918adf87456302dcd90dd3148be377e844b1438feb79259a5d7bb64f7f52cc6e8480ef2e4bc31a7ea4dabe24874446ecc7dacc5d88b2e9242f6e7b8fe8da09d905c0ef13b658d80ef517cd9f71dfed3b505eed917d311bb85b5438448f9f65a553ba282fbb046125bb4c3b290a514292b96f630466ceb049692e7e59114824999324d34acd05f7767)
(pk 8 32 0x15b3b1a92bd5faa2cf522db83533165f2e8ff70ac9c5b846768b30d92068dcaf7d4adba9ad9bf6074b6c6abe9b7aa347681a96099721c2d9a59b2c5a94a356bbbe2b06ac6b5fdc4259c39f88a7b8cec713a3d0ea68d55f2ebf423bb59cc72cd5f1700e17cad92c1d2ebd6b8461a8b76876c944b36ed96d70a6d9438d8cc6a2b10a532dd0ec91b845146993814c6a459dc0ee5d89cd320aa6760b6451bd5f1ba5d96b3acb0d3dc7feb84c24b28dbb1a59249d69777c8a4a176b845b62919a1e64c22f2e2f9140321eb88565b64cfed7a85974174a09d902515aea99653275967bfa84e138b964ba560bcface4361dd8b7336534d86d8e7b9fa3cd31b846c42791))))
(br 95
(pk 7 32 0x385b4fc2b86267864a9f61a5d3987e1aa7d86553114834c1c3cc6fbb0d649f43fc25dc731adbbf936b298a36849fcee34eb6b16c89e273089ccc062fecb3f4c4525f9701ef44da247e96779b90ac69b234f6e7)
(br 161
(pk 8 31 0x2ab8f52b1a1696735165358226a467b105e20f7f1057418aa67b00d0f20633034bb12ce4b43cb96d1bb641cd2307c5747a1cb9e21dc2cfab18be97259e2ef6dbde183e43bac18d78b344255f48a40c4b859ed633394da2dfcfcc24b88d6cb13f8dc6e367732351e7b42dde1fa59750f481e26720a59ad4fddefe8419c2237f758f3855720b6dfa977f134faad9e2468beef08b9c5c394c5c9c3ed9c4d7793c970e67b1d2cd5f4ba5897434b3e9fbf87e1e4bd6c991fa113cb6b6497271fd75a46a13cba2c4ecba28dba9962c12cbc65e09f04db4572a63bac620b4b99750b617e9fc2e4a7e85c8a1acb84ef177953d921f38fe1e3dc763507b6c74670942d7ad90bbbdce993733)
(br 97
(pk 5 17 0x58a2f82af77ac6373376b9789e8f3f86c2e59df5964b)
(br 183
(pk 5 19 0x1e99266ce42d213c187f0ef772f00c3534be89f1e5914d2e9d16a288a942d4193496cb)
(br 165
(pk 9 33 0x349ee136bc5aefd34f101c5a5719784d5dc3034a95ffa2941a1164db94d9dc78906db8705b88cbd2ac13298be0d9e29f1ccf115edc33c7b48f12f9fbf89ed91313fdb9144861b70d8c7f71bc235107cea40ec6bc425fc27b11e3a472a2cbb13d2c578673fa68ec5a2be593ec2cb08b35ee788bed5c65e26b48fcc125d4c2543cfe208be8fa69f8fef103d539888f3f65327def6e876c89e45ef2bcef4a905fb6edc4275db4ac45da5914353f9983609a1bb71f8e60d0787e6e90c4bba2e7f48696f756c8a219f97c07bfbc44f13b64b71107d835869159227bddc4efd6cdbedf185ffbc3fd2a9f823706c123ff8385aec71b876356ae9517c1b9ed4792846d7a68b19f24a77f05927523b06e8db5e32f0ae543c3fcf9f89e2e309dbf45da29d6adb1ac71b869f69fc373e788ffee1f97c3f69ef6c8826bbc52c3f8fefbf7178b145112dcac99278ff9a22907621f1c8c1357fda88e7eee3b6353e4abecedaa33a64eb07caaa1a96de99774fa3d3b8b43b510f85332759325d399d0453e94a3fb69877ae304fb6b94dade9dc248a5d7b8d89392088fbf72517b343c5cb24924a1166b1a9dcc92b0bdae2f67)
(pk 8 24 0x3f6ef331b8fd368f3f892c47ee184e1d85cbb6721c8e3c3c4f23f4b9791e352ceff6e198bbd9c4f2eb660c0f621713dfad907928705231baf5631f9fd1e311620f3fa16597a6ebd7ab18dc7eb22c4ccbe612ce1aa7c5f5e81e9dc3eed4a8dc078f58c48bd58d368766a3c36246e9fb10889e3f45018d284f935ebd2c43eed3341a6d631f90dde74c7eb381d060fc7867a4b3bf81dc3332d01c06696989e565baced22f84485060189ef722a16f109e99668e427c313b97806457d658ef2c6b70c4f0b86cb2f4d8dc7e2b4b)))))))
(pk 0 0 0x0)))))))))))
(br 163
(br 165
(pk 0 0 0x0)
(br 132
(br 112
(br 159
(pk 8 25 0x47d4e21b12acfc9641668046422d5bc5722a5475866bcc85aa8d754d35ce85415d24a892af2c9627a70b9081c0b624156f10506c302aae7c05ab21893f690cd96ed1f8ebba25e90aa292aa3c2769673d906ede24ef8f04ba89c775cc718f9d5680ccd1309453143212c6bc2b2da5aca72ea8ced389f4d6af55a1a388aab1164612d150cadef11a14ea4aad8956f37275bd39f649b33bee2547ec284ab0731ac3ee74cbaff028b8f73a66cb0e8882e11a73bd2c61af25a9d92ad4ca549cc757d6f30e9668e28753d85bd777b48b51ae842ab475b97598e8e29fbc0a094565a1255c448f37b1d8d6123b491eef330842845e29823deba9a732e2f4cf94f6f3a9af3222aea7e4651dc9db5b7e3a8ac8923399da731ceb817edff4323eb3)
(pk 9 26 0x12bdc9c840b32217d4f84f562b74b34ef2b624af096350f5c63ed63a0dead4b56d8d4377f9b4a8fddb2694253cc886c4ad13cf9625a95a9f1bd20655703ab6c2b3331cd5eef638641557df085d31bacf0a92ddf138cc5caf43219ef5e661892966d9bccad21d78eaad43a77f96699d73d50d932d8239e3dc090a182e15327af7d964c839d2441948a5c70850c14456710a2b2d32ab25bd884dd8de7fa18cb1a439957929989c33d9616382ace217b20a9a15bf04c75dd54d333f00ef5e6f4f91592ff013eccc755a998f47cb139a3e44c153422b10ca190e6437c19acba21ab1d5d604618923c25c51d596b12161a33d4a33ab313123e11a20889782a3234bacb0bc1a1bc3befbb332c71c8e1f8559f1612d7a0caba3538482b9ef34788353ba915e098f84e2a9151ab791da5eed65111deee6b19953dc330da6951f7c48a8c259eefba854339256cb66ca8d71288eea6897b44a6b2bd8f9d4a7a33b69a6671))
(br 166
(br 152
(pk 6 21 0x3296266bf29dae9592b3e3abc5232f3048e4ad7ff26b5b26a5f12bfdfce67abd9ae8a7fe90969c067a9ff166bafc8a379feac6b53f78277bdd8667f4dc3)
(br 184
(pk 8 27 0x53fa8ce3ea9c54d5ad4cbb93acedc151b40b75653cd417e714ab6ef94f8e638541c27864208fd13cb240bfc951e1291b4a773305ced7325ea671086e7cba0e267293d4251e7b87626573803b13f02e558d81c674362c6e976cb56ddf217a939771fb1c746fef0ff49dd4721bf96258c1a29c5728be7af7807648f6090f5c837be58b98eb2369bb325f068e27b0aa6d67209089c87df1bcce0159c25aee719bbc972c38eae53854b4878b1c56bbbca737aee4353e38d747c94fcf51facfa438a3df9368f533948f5339768f8228d7398efe1481398769c7f119ddc9783394e91451f2d447d2a3c1c424e6397f93a3c42f5b38092b29054e47739feacd223e94fcd30cef844847e1c6ce55f3b16177a9ffbc2ebd86db62f5ff538b51c8db52a1ec85)
(br 188
(pk 8 28 0xbf6c85545ab7de99edb7893a956f08c120304fa96798b3cbdc2aead3d33a4de599d35ff25128e322c47cb54f84bfe3f6382b6f56acea2cf77b7663e33874952d8b9ac236488f998e47139848114e5eeedabffa55c758b609119cda4527fd5916f255bc7619fe38875ff7b1ed746cfff5c2339b24724b2308a94720aef79044b1652123e4b0a9d4ffd7198fc5ce60dedf4d5a40acb7e0b8156f252cead25854e64a471faac5685338cfba63ab4dbf5cd64769cb0482a8fb3c0b563335a29dd01824388b92d96750a87eda939ab7bd8067c47ce81491893ac32d)
(pk 9 34 0x9a814672e2b742323ecb258fcba33da80fefa93a01ca84a6d6eff8467fe7855ae33d9b492b3e7f96f4b69dc4d41f1d5bce3680e7f8ce57cc459b27d744512b742977ee58e4a96f56f1f877160a96df803998131cced751611b1f0491fbb1ed1f2d463afcc55ba2d5ae0963e674fab78b79382e2d6ed3ef335eae016914e2712d9148dda58e22e6854c4e201bcc961565867f5239ea0e7f56f012d6ade713eec4747985209574eef3d5fefc66025f914a73daad7e3aad04d12366da412122850445c2a027f23eec5d9fff06748de6cb0159cfe5dcfc59a41989b11ffbb0a151fb166291cddbf9b7b73ea263bb75349ffccdd9d157cef69b8602945d389622e9ab08c91a3e389b93314eb10a2986748c9c4815de2e888b8266cff09023a106ac8f8169c057135c06c66df4d4062ecf8ab2c643414854ed791ac62ecd98a47209d6196d101d8b1d4b5ab84616826434382adead36d6e2d96b8461def0495de63deec53448f34899a9f6479e6751f2ae7cad58c0812d72e25b62f579))))
(br 100
(br 152
(pk 7 30 0x1062738e79fed6358a4675fb1db35eaab3c7e04e67b7689776d758185c752547de639d18d65716875af4d4e2dcb9c073c7e9553423314a691f51ff20db9aa51ed2eaa67f199cc579c5288feb871a37bb767ff9d38334d8b5e6a32bce26b1bc24daa9745f3dbb404bff351bec833dc3)
(br 196
(pk 8 28 0xb1975b233bfcc503fe5a4b4abb2de674cf733b5824771b2a3afc253d4c5bcfe539f8fe2d860ba9cffae3fd1f5c4fb308e25ded0844e153ef301d99fee61f4b536f36592cdda11c7488f95e71f508f7fdd9e613a5eaa7109c60c73693a3d8b472a79923c2ea8b134b89d05bdd63db35b437cd8a472240e1bcc48ba862dbbba30eff9b30b7eec520ab56584bd4b89f6c20e053bb668066f7bebbb48f388ea2d4d7aabb5aeff399462341a6c5286d61095fbb20f16397576a4f5e7550063605b33a64fb13eea2d4fb03df824a3af389388fb5d1e12f0b92c85465a66b03)
(pk 9 34 0x3dd9af8f230b43f692173c8c29bb6b29cb53763300e190d956735e488fe59fe0d99810548fbb67c7d089ad1efd4ab7afc5a9efd4d77d8d73aa3ed2dd9d3fcd9dea180acecf3da3de0a7dda3b062c70f16b030cd460b9942e01dcfdd21134cc6c0d9fcfaa2c2b06ed9f27cff170a27d468f3373dda6c43671f896518b968ea2d398fc5f39ccc4804242a8f8843fbaeec5ac73c4f60a9b23f0c09518b46f2c090ce6ddd8b4724a23e15cb0ce33adee735ece6bc7825963111f3f084cfdccad91fbf996c71bb668c9b090a2517a70271547cc7daee73984b4a3fd56075e33c95eb7a6c84b5a6d548e9896a4720233140daf9c52188c7d234a7b23e5d7502c8da0153d186b097560894134e5a0bbd4f69f4d8ea0431612e8aa3ebc176bcb7b4bd29c22c2c727694fbb5230ce8c12fb758d65bde619d710cec91dc095567d3971613d9754d2aff95e6651baca302f3d99fe6b3fdeae70559c91a16cc313d84bcdd47b7d86baf05a776a9a2de1de0ce299)))
(br 94
(br 178
(pk 9 39 0x22bbc842776cd65a6de6cf01a39559fe74b3638be2b97448cc9fe25dd6579c79bb4b4e16b8a6edfef32ec363584f62aceb4325bfc248d77a2e96c95eff6c90849750cf6d259b083f7b17c524357460496909ec6d44f7b4fb86609cb062555150ab4a5a42a9a385dc367169d435848d3a65d1434b585dfff2385a85b21412ccf76220bd1e7b7f89c8f5689d55ddca7521054269c459963bdceea3f39448f29e642f557fa1968458d77dee5d73a084b53bbc8729062f434c8cd9a12fe6391fdf4b6f71390bbcd2158d6591e7e0b566dbc99752a6bb05a72e82f833fd9dea4363884dd84e2536f3331d4858e5a7aa5558336d51576cda7149ff6763433c27b07716bd46e274dbb2f63b345f53aaa3d56c35947e143716aa8a556f5252113abd67089ed9bee1ff969d9a0a514263fa9d665869037f0fc845f0da978a58d6177c1443327fc7a1a08957657fd930d4cbd4bba88aa3eb03)
(br 196
(pk 9 32 0xeebccba9b16a3f65b1ac588fb76fec73a2920e648f1ff761dc52417f8f3337586121775a9af0fde63a457ab98fe01e549aed53ec6b5c141999cc259ac708fb91e144d5fe33af16aad50d0cd4e0ecd635e6d93ec9c7d8bc1fbfe780943c5bfa0d32b3914e62721067de7e3fd58ff4f4629a6609a37faace419d6a7c8fef2e270339907b41b347c1d8eb39d58d65bf915ec7f05f8d1505ecf41b72aa67c8d3e120a421d6bc9de68f388854eab6ec14e63a8f43798fd328e228cc75ea99778dd99bf854e60ab389c7fa446bbc245debd325781635ae0908954798e24bbb355a797f967deeabb5c158e9d844529e3d3115d35635ee8682198fe868443f66bba110a0466d3ef7659c450da3d255a651c77d58a822e290ddead2ae3c965c49c57d1a3dd59e5598d8f3b44b495e2f4f94732cf3082fab3896653ffd9c5ed78ea7c66450aa3e5ab03)
(pk 9 31 0x55ffa45e28a5b32e808cfbb2123ed9af23f48fcdd998f24f8a96a4673ec15cb7a95f363a949663f634e7d2733a2be3ce56061d0a51ff314f9e713768f1d7aac0c25e6f61bb83cf17d3521197982d9534e69115cb3179e60aeedd61d6cd606f319f69565a376e6388ccea5d2e2f4c747da3e8f197a9a59a50247129f3ebc570e2730a678a971028ceb030bcf7fe0a811d4e6c5b48b791c5ab576080f4d2282a739129d1f054b52a25486acdb37a27f2b168f399f60a9cc7e944a8a2522e5814b457ecc3be7873a71791e4a9f3048f9fcfb16a02244ab3581a0ea8eadda7cfe57e2deaff23e48d6641be6ed26cec315b0e642af498b0eefe3a9c44ad2ef2daf2cc4a7e2cc5a37887deddbf9985ab1b5069fc2ac2cb2ee42ef8fcb89cc664543419efb4c71767dd38ebed77cf68645798bc95799a3)))
(br 82
(br 115
(pk 6 34 0xd62e7b1effd872a0ca702188715d6b86fbb54d5b77ebd2d8a747cb4bb0ddf48d007ce07659bb4b4f8942f467fc355908036adeba4bb9d6a299)
(pk 9 32 0x4409a7052d253dece53e3b9cba19eec5681574c506ac0c726741a1a70596a5ffe0517129ee8ca76ed56b3b9d0d0dad9a0c7e42f51785abb90ca985c229fdd961150d0b9607ea7b6792a191edd80d969d1e46b1c6e173ed356581c05928f94e8426d9cf53894fce5dc26d6d46297b2c2dad1369deac5a6a6090a8dce388ccf75600ddd5dbbe0be112aad46d73eb9c521dce6333dac0d8b436ef64f59f0e75d7d56c412682e8f54d1f31cbe56d92f427acd41163e16b1d36f51fd58bb7ab9c2e611109aeab0314cd97be509a16d5b65ce6becd6063f0e3eabb995363f6c91f7bab638b3c842217a7128d6a99f4e2b032acb47e113be114fbd51f38db4e030b5e6cc5df0ac0cf63e89af54354c030110aebce61c73c4bd3aa3e611dc0b56cb259de7eb03af0234f9a96c0ec687e1c7d54e4d41de6cd63423ee00ccc388bd5bcfba20b82e8f94756f76592c7e2fbd50cb39744a8fac0c7b1717c0b0c47fd4724b659fee77ba1a0deb57ae08d39eefb1c4ef1bc2ec266f30bd92eb15e144f9f4e29672691fdedbea5e5d2d3bf763ba15ad9a17d58870b2439eee0d964b7ab29f633d25591f2599))
(pk 0 0 0x0))))))
(pk 0 0 0x0)))
(br 131
(br 154
(br 97
(pk 5 16 0x10b85631535da430f89a835fb49ac4f0cd557aca3713c4d451fbd4f64b)
(br 195
(pk 6 24 0x6b1f8aef4c9618acec957c032b13dfb1b8eb5e5c350cc08570629a13108c31ab2f94037823a5d3c4c12b2350b21048d406192e360499a2b6a7b)
(br 157
(pk 8 30 0x154aa24bb010aefddf972346e115348421892b2e8a404be26b5db505fad62d2b2e5c9712af69e2023304e4bf63b1db2a7497289abd1701de4d3194ac0e85974524ad96b80fb857ea0962f947eb33ddd615bc242278ddb51357e2f0e4aa29841670ceaa90edc967e0b9b9df2cc6fea17cab5b27894cc864d6d49513c95070ce5fdc433acb16b164a6b3a8491b4d01f640ce745a7d8a52ec9257ed63f7134b351534facb0fedd1422d17ecb314a9a333d6ddb37a35184fd6703915fa5d91ada89ad925a6a2734c4f7abdc6c03)
(br 101
(pk 7 22 0x6b8651d5ea6e28fc29b386061ccfeb6090f8f1a692a2e0fd932afa2ef66a863e12c956d557db304949ccbb59c9e0bacffb0ccfe4d05f3ec3eb9441f3989aed4b2e258cc4f56c2413cff2fde1890a6c8d09e2e15fbe55d728a52cc76ba219ac26d783a1c6ba24b8b84fadbd4ed832cc03cba51f8ed633a4309a57092d3d5de3b7a7b)
(br 79
(pk 0 0 0x0)
(br 202
(pk 4 14 0x57a513b7101333d89a2d62c1f13c2e371d)
(br 118
(pk 6 22 0x35821ed68b164a6b813174d171ae956372b0b5d4d671bb2cbb57d92c686d5ec25dd7f6e7581c8b2ef7134e6f500e9)
(br 197
(pk 7 29 0x3a3b54fb1febd45a62a9848ccea37779b5179743945146b5c506ef808ae1822ab0409d5532adbbbc66123712cada1e55df172aa2cbf6ac67819ad5a01a6212867578ab18a507ae0789d315064b9777dea4bb99f45afe2b9d5de469080917165984b6aed722acf2e25ce602ff8b1385ff67b0ea5163333b)
(pk 9 28 0x383e6b41928bfaa31782838662b3491619f62c076b2a88c62f6a77b0d501a619541b5fdca2aa03fbae41f9708707efdef2e963be1c5cf62fcb4d68d7f3e806370be027dc1ddf07d0e5114a1929f4ca63a6b06675e20fbfcb80e84da92fd44ac22e5546846351a65c9c1238a51015789661a0f55ae20e1972cc970f9edfc5f9d439662e5b9e261177d0ef658ae1202cd61aa43cacb929ece68338ab717c36f527007eab8ada849ccfd2bcbbd484f607370ef7a8be09957faab1ab655423feae1dd7138dfdf280083a623ad7aa0fbbf2e5137659da1d290dabec5ab6ef9674d4d9230b3d94528ae83b392e25ea946ceef25c97ab7e3383e4680f0c072690c766b5df48be2ba55141880409a55a1a0e83730107dfc860173779d36090c24ae7d1396e126b4307c03951f44b951705c24dc3fc3eb8d6965d0b25fc13d9f8247f07efe86b183b2cb3169146e1fa46cbb3876e5c26b62dfb3f8b8ecf639e488663f4d4c48af53fbed575)))))))))
(br 178
(br 118
(pk 9 39 0xda85e77d34aae4a5b404265c365e3392d2f51b4ef2d25d1f65b166b648dea1a17d0fdf125e2553abf297ed996f22e17c6f64bd35f8fe0c4b9fd890d66d969ca65f700b84c3ac65e19590c5f8fc67578eb67282da549754f2758de837b8acb32ed8562db0bedc971b376fdb2422b762c317ba0d62870bf39a47e028f2cc2f7bb9fd4dda1c3125a5e64120763d0d2eff01118b7bc514929962db5d86f8689a6d5f523253a93aa1d1f778ff6b59b767e87ec463762953bf0844116f29125cba86aa58b584bfe89875725d2b946b516ef6cb70890f35b515bbdab9bc3ee12ecc23f47d956643271701162f0c246f42d62d29b3ca3d92db1778b2cc17268c5cbbe8a533df28997be83431492554eb094cb25fb159bb59b57e7097be5d166aa2b0880a8a5cea16ff1f47d0de6b9da4298e9a71ad92ff289f764bb6dd6291fedae6a54eb0db58d6dd8beef9d31f8a554ddd325be1335760de973d88a1b9ad2113cbf63786d3293670a3f41125d1f3a67d58c82793a92eebf1ba3fda85f8757c5db235e5b0976269447f868146ceb02f946eddb0b2c5321fd4874b1bc175991a6ee65eed23572f)
(br 100
(br 165
(br 196
(pk 8 23 0x2b766b17cbba0d7e15e980aad7f695ef2872e2af857d53c87f819960d5afde17a95a7457e199009e5237a675669ad31091b0dc7425321b47ca6841a68bbfcba122d5689c726b3ac3073da2b48b25358771691874d6755d6695f1e358b77657cc40bd34ba989d61bd49fa935bb4369907709d55e98c302e3a18d3425eee1ddb88dce43b1e1d62c3b810ee990d13e3709c9fc3435b900ea8ea0d855d32f50e8dbb52d27d98496f52e845a5313fc334ba64fb0bab042e9d7595bc6b30f6d7b769181619e461ab0623fe98651b76e190d218022e17fceb23c4b86743a94dea23)
(pk 8 27 0xa6aeba2de2b0d61eb38450d964b19b655f00c0aeb30c18aebc5b95fa4b00c22d2b7047850c5bc861ad6f8428edc386b16d9329856711eecdde157136bcc2b716f2fc5343918d69422cc1182ead617cb427cb2be6202a1a2b432ab9e50e7632e12ab89d9b07541720a55fa3f08a531b3845f6908c667f25396c0b9b3118dc5f15d55dcc5a184975e2abe7541bf52794385a6e051c8cb5574eaafb58de019d6671ad8664c22eb6f9d4250ed9434c49633659d9b2b948d06361b81f21bfb0ff847f2d3ac375af50f2ba0c5b890f7662d76ab66558f05ce42ec1badea1e5746c0beeeb44b6da2188dcca6a3e23e944b020578ac5a0c4879ddfed32745c8e2998376e5b934413f158e403f7))
(pk 9 34 0x145cbc09d4672ece989ac5b9c9636830e81737a3a042dea2ca9f1700b29aa7bb1b14bb5b66eced54cc1d1b3f07618783647ece390013ab199b169b1b65a9ab723ee5e751cbb4e5e765a2b1ed67134578eb02a274a37a291d92b978db2c56b77f3f647c571e0662ed227534227b1feed675bbb40e7099968766e1df2f2a9bbff6ccca63789a12dc9d62d72f15619d02e75bb135068fc526ec492ac894379d1d998045bb67fd9c4b237ed1f11f72f1ba396ed6d1a423bbe7024e87422fdc348b3d8ecb3a57396d0edb8e5d30af16a172f47d6775082fda8b97844eace4ae77f1291f11f3add8b63c2837857bfcecddb6adecd47db2cad2b285928cce7546e9fd0c28868f97cb705ea17e89cff2684446ecbcb697615b2b747dee7fe5e23e96cb15842ddace864b47c66ba199cbf6e73ff166dc7b583f05b847e04e7bb76a6c527b30d51cb9c946e270785d96b7159299ac5e4320c5bc793ac1522cf6d9abce8df76292be3de2b6ca2d6e5e3b1ccc8660501e5efdb16393d85ee7f5))
(br 82
(pk 9 38 0xc5bb4369f6900d0b4c8b4ed8f25586a3c5662dfb0ae3d32cd432e92d123e7c2f316761e7ff380f02935cf7a0d52c0f0d4bbaba5f764cb5703c95fb19b25e17f2d100d1f1cfbb25955dda990d4fda3e2d2e456c90be1e5e80cc59c9b9977bbac394b9286c5f23eddc3876b743ace1723e2b6106e723541b2be98d0f147db9050eca1e110dece5c91acb7791e12ff765e5d4af7879c50a6ad63465e1a057299b9de6665da89a6521c5c9b977135969f0f0bc236e77b2c298cd299e22e59dde594ee9f059b4a1a878661a1985cd00547c4a77e1e2eda89a788534face866e9fa61b534a8cc2286ef4b0280c43a3d3ed9b8da4a6dacb8d41bb2b2d0dde1e5f21029b5b3e9028efdc610f259a42d91acb437790adcfcc306029db5c17eb492c0524cb963fd0d50d4d36a8fb2c960eaddcb92a6cf14782ed7bda467943f2fb0a7d0601be81e2543fbc5d97cbba0cf1057bafc965619fa8d2330a17b2c2e6b64a0dea2be7aa7b88f252480adc2e5d4cace8fbbeca157e3925bbda4b388f8ba3da57e01b2c9691a6404b5ce17f2f)
(br 132
(pk 5 15 0x1df3a4a837ab4b345646b2c96ef635eee711f3f)
(br 174
(pk 8 33 0x4b86ef9667db6adb5698fabcdb58b03dcd06f71571659c78b747d673992cd8998fb190c9666859ec8f25437a9ecdb50b39ac659ae8aa8f9cd0d0851872e7341a167b60860e2ca24a830c4bb0c669b21eb5df3db6cb325cb5fcefa3d5a2de75bc50c57aaf4d91adb58cb3212eace721823757adb08b2cd365957a16b18ce832559c5d1ffe47a18123f9c9737148c32e10a8845670a8f0d532468fd1f2eddef725b4b9c1a8bab6929650b43611b99963738cdfc970f3d492e02c11dfad057b9fc1e41d70401332ce17579d6d9cba3cf65bbb0052e5a831591f1c92e1eb18a5ce24db3c86f86b74386a2b7aa641e2f)
(pk 9 34 0xd61edbaa552aa3e15674191f32ef837424d66623ef51f259942f2fbb05c0bf6aa9ae5dee3f25909dfb3af55a29419edb659b64e42f25c0554ec3cdb8cd2e01ca208146bc58bef53f9748f90b3b430f1afb528303d5bcd73202f7f76cd25c76836ef2d13770ffbda1b8d144cc5e6eeb44947c25ed5d5f69398e9eecc7c5f779ed5ac5de9ff6e469fd0b3764a7f19ececb7a92d066ec8f8465aca863b599bb59c9411a3e62de9b4a1639659fc525d17dbb5931723651fd2c2f12c09d4bbef54ced80a47c76859661e17a191a4202bbced95659661e2942c2f432345d36125108c764690b4968acef168ce3b4323531211591f3315f2f1ead03cbe199d359c8f8ce98ab7764b173061ce359a258965bb6067a9b76b38cd2e145bed705b8219dd49240a29a1651af1679a2f92d95ac47fd6ae10b451edaf1bb9774a8cc05de9f25a777b8b78a546aab4362acb9d85ff50bc8f996d93247d67b50c5976b3166fedb3fcf6d63fddadc566ec6b6ed6602998f2ce722dab762cc11cacfdf36a25ebce1682f2e4b1586dea4a7f87))))))
(br 118
(pk 8 32 0x46cd0d8df6ed9a45bb3e966143f2a8d9acedc4eca672da375acdb860dbe9d404ff9704776165466ca8d44b853706a47852cfd4b7cb00a3432b58a654dc162af4ddb6a6bdb3cbbe4ac3afc3ed95972b62315d61b2cc5c6cdb6ddca96f62af9248d659b795296e553adb4b017660ecb81ea9f64aaf9595724cb5aaf01fffd9db6871b84bdab8b459ecc4e3786214b72b8d6365bb576dc32355f10ebdb66b4a0beec08cceab92056dfa88a132ecb2dd2c9a052545c8d5fb2dea25b7256449632f31f56cc96e2b58d7bfb72f)
(br 100
(pk 9 28 0x6bda8b380d7823aa2b4cac6f14e91403cbc36a6ade85eedb2d2f2a9957b978b82e962f5d325eed5a3756e9b4ca19d6117a96d02a501a5d81ceaaf8243c132ee5ead63e2b10e592f64d97a8a6e1038480d7b89cbbb73299ea6e9994d2dc5c85cbd5f05d2ace9194d990ceb4af3b12fa86e5a4ab8632e0beec9a0f7972c829ac57b226d78d684ff454c806188776579f8af0a2e3ab772a432d6081da65da5d6d810f199144a12f7138a53285962b25fec3a6b7c23730a1eedb61c1128112b095d23097b3322d1a7b50ea09daace87542f2e16c7821c5b78a170bd48a118076c698d857322d19b29849db9115950b6b3777a75ca8af4bd5fd81721568b406abd6fe2b2c4a851b218eddaf5257c5ca4b158f51d8d9982e022deade796cc236ab55eff3ed1e4a9db172efd97a4d5510ef5fb63ab411b70cc9da86aaf57ed3226b58157a3316f0dbd55bd55b95ba12fda5bed6992543c3749a559f12bdaf22119d68fb5cd0d25c85a605286e1a2f88765df4394371c3735b4c0c6988dacb08914969aa54adbf0dd3378a9b76a742b3580c6d9d0ed5e2715b67fec2436b48f97d1)
(br 94
(br 196
(pk 9 29 0x950d5f01169ea608609d92e1158071abd492c97ca03d6f877bb1242d7fabe5d1e8592cdea986979bb1b2cdb6990b21459e5c2e1b597370a054221f525984aea8157286996b0772e0942db8ac5f25c33f16bd9665e505c6a15a344aca84cbbb06b5a6503ebf670b722bd2a4686db014c8becaf516de80b7a6efd30b76d4343517cddaccc332dcae4aa95eab82b9712f5e421feef0bd4aa6eca0e02a3c8d65b28fcf27686dd9bbbd0feb4fb6e4b31b06a45da95c3bf846e1163a1c28ccb3eec370db16af2bcfcd6114d53e87176591a4b90c6eff1b23c1c990265feb767fa5c454b83d9c1b4b9982eb38fcdd3a62e4aff0115c92cb62dfa2f9c52a654d729541a036e0b998fc5a9dd82e5e97236cb6ec223750d5de12dfaae2ec8fa9b76fd08b1a8717c6e171a936bd0ec6a6b25e66bcc225b38ddd90f0efe11723550d478506bb5029b81d08c7c2564bb096eb3fe8c22e3f026db083c2e6e86e99986181764423765adc7e8a2bca06a67ea0ba59d1771d6cb2c8d25984b229b3f2f)
(pk 7 28 0x9f6429d86a42f50ecfc86b30ec796f4d2acc57a1da50fc2203bb0ffaae052e728352e4b30ded5cbc0ed50a0f7592ea6f69cbe6419f67b6ad255b27a87b77ee3be1d87dba8b0c4b7ca377f9d5bb0570fc21a8ddadf64ccb78f2ce8d1ba01b3441616572f4272f35aa8bec34fcb3fb86feb5e6d48499b3e592ce5e6c8381709592ac2db254caf4ffaf17))
(pk 7 25 0x37c23f30a130b4e8b57308a6ad87f0e018de9f30e507f841ceb59c224b029f6078f7747cb8be3300da8fff3b25f34171b83d772dc861c3f0192e88d75baa4b80b86dd3e421100ddf43ecbd416a55f56f7f8ccd7545afdd13c532ad92deac92b36bee02896ed3e877b90b24fa64b76571592f0c95324d17615e125650125bd55f1ff2f))))))
(br 157
(br 112
(br 102
(pk 9 27 0x9ddf5889a374b42d7f89aa72ca462b0cc32658ad6a087d59ffed9112dc7e18a6474338b05c8fb726c225a957abcdb2994ffe820a4d7bccb32123cecb50b311253eab98b0dcb76a417ea4a65b31d2eb16ad08a16f35784a467b044570685a4d7f98b7f89785ac5d9ea62635321ff96a4196285a1bffb64f6b38ad64ea47e2ec62c85a3fc2f31482ef626aced9538adffdd15f36a9a65aed979b666daa067ebd89a0df36fd1974c168fdb2b385a9f4c68f0bbeeabb6a2b213d04e7e2be9a2d2bd25fe1fba85bdd30b443402d6c5a17a8bb7a95922cade1e8fc875ebcaf2bcece85b2a7efa9233216ab31716bab1375ec53760124bfc5a8562cf53bf553111acc7db319108af645d53b766b77506a8b62d9e5d8de579addf1da54f602427e7e8898a2b7a864ffd9174a04e26ba9bac6f4db9478f4d6a12111baee9717a602235acaf59c4dfd2ae45a62a9946c609ad0efccb4dbd8a57a50b55a29305468598a1ef712156808edfe2da218a676b0db76f4da8b0916a9c8402d63dc2ebc3d0bb3424fd4fa12ce2246ac6a7590eb451494653271)
(br 116
(pk 8 40 0xdccc9485bb014797246add0d4d51b5c8482d9333d8665acb0a9ae94ea7710d6c7a53aee0de541c0c5e6293354d2da8cb2cf3d8f45a4d0b73beefb0de4bdf054acb7775ea4a7b128b5459e2296de6d9c686f104e9f81345220499a3db2cfee8eb56a424af550d6b044f64b321dd5b85bd74caff087bd156b59c43d7fc44f5868f1c4565cb664a3235c937e42290cdf6268fd8d35acc42fa7aaa63d134847e2bc70ad4e952cdb53158d3e8de111f9af34f7c9)
(br 158
(pk 6 19 0x869b64a5b5bb4624a5678429286f63df8a25d5c223a51ecc3bae10db8e99e93455a436de75479f64c4752b5c5251ddb243abfad2b7cccc8f09d2d394671)
(pk 9 31 0x2dc6b1ad2ad6bdaec5b09434bbb16b3a81a16123d6ba10a42a52b1bab5d5bd9e2d5ad4313d8d7236e64abe198b438f1ac7bc93f0dc1b7c947b5d9e920e24e87e6138617b2ec311f91a9547ba9d36ca135ff4568659a51936e1962c87434711eb5d5af1324c927cd12fb90dfaf36782ac92cceb67bcdec139da51fa3e5b2ce4a35dbead4751f5fa9b79a3c5be49439f503679d31f9d3160cd9cd74acf798f4564b47dffa83b5696667366bcb18ec845d844318620d3a59f709dacc9c21c7643743d704bc5aa1f9fa9e74d11e2721d718facd8b6de2d54d61a94f7a333091a6fbb571d0a968c9b71296f926b6b8955e2257fb86621fdbf0b266cb7e9ace84f5bf554ca2337d2bf0d88117f82e4294cf12cae4956e99fb847e7d17e6da951979929c7d4272dc702d37b714694b38de5adbef36eefcc94b3e8ff25bf359e24956d6216b6d25aac44bf20c3082b71c44f7f9a16bf494ea299b7d09fa0e4dbcd0fd42d2ad4694acc7257e9f9e687ee25ee841aa1a90356dad4de0218c3799c53ab767d3d6c546cd775fa6ba521038376edb357b34ded7211386e82a37e92fb9986613a5d9a7))))
(br 166
(br 102
(br 153
(pk 8 22 0x3f66db9016cd5a26e881aef95e43b2f62b8ecd61ba9bff1b90f68b197bbe63e01ff0bace1ddeddd2897ceb40c91ed876fff3077b2c12acfe14bdd19561202bd7f8f6b882771357ef92be6511e935b655877124ec852aeff6dd19825a4d83d29ff1684dad31495aabd15e7abf5192b36f32635a02bd58bd83d33a5646d2d486763e2cb04a3db6da3d822175b91a7fa224f987f958f124ecab4e1eec81dca45bfedbb189b491eb665936d42cbabd28b359758fa5)
(pk 9 26 0xd93f8fd463d1ed64876ec583380b6f752f4d6e60b5cdd80a9c5646c379b663a97b37641afec5aced9ba61bf754662c03234b2dd808ad673dff2187ee9be88d51bcc527d5b98b578a547b63f6b9edd476a5edb79382262c75fd4ef3fd1824321559d4b2b3ba92d0f76e3d367162d13cd805371e2ab5892fea72148b58cb895f562d437a649aaff5e9746efb3157eafd13bbadb429efb6de66cc5caf7bd71abb66ff5e9ec5bae62ca89b7f53909150c5aff42cbaf4d7b469417558223bba1668967dfc4a117d02e22bb815bfff893fc7daf1da8f740bff9389bff51a1c2c9b2f884dc4ad7fd7981759c561bd7d162f8705fa3b7f9695fb92a9444d68fe16b17637984bd5eb3bf4576e257fbcd4645db17eff6cc32dec64a4f8b8966cd92b0bf6728bab7b06efd593fadc5f0fc460b68aed0b28d2ab42ddb8f246516b274c82a06137af55295f462c99cb1ffadf6753))
(br 116
(pk 7 22 0x51e512c5aa35dc7adab6d6e28cd4cd6eca17b5e1aaab4b18ad068667a5a751490dec3dff1c408ade9d564b7ab1c52ca034f66ec59461d2d4a32a11c4bb2ea8c96a9b6dbb79b722b77d6e2a5bed43325d9bf)
(br 94
(pk 9 31 0x3f159764b1b85621b1f5569ebfa7b1c49037e94475fe6dbd82fc5a1fa83794715099a94963331f0717db6ff6b92d94609c41ba29c1288741f0d3d4079b53b897296a37666b1a5b62dfe6706d94d626ed56db4ab2a6def91bb26da0bf82b517b243dacd4b113b2bf58b253dab482f10822fbf8fc564a37a9894b40dbd5df765e58ce91adb3d8de5b5bb7f208dc71256bace5dcf11eb28b4444305e95969a8f46db746049992dfaff62edc3a641211b3d4add354b6389c56d89c96ab159b83ea2a33453ea9f7fb2ac5bb1e8dd9626dfece468ac4e788b56ea9e38011531dfc866f4a4d99906caa8b72b714be1ff8e2ad6da3c6bc1a249199c4aaf08cba751ba3db88e212b77fb6e8c155183855a5d7177fc0e6df25a3125b91510c332ed8713a892d0de09f5f2f744aa080ac40e91ac63aeb9e5b61535d0e8cec7f1bb344a6638bf7d44b0b1f6866ba5f306fe7bb18ffa11b384395b92ba7)
(pk 9 37 0xc706ce8223892b2d46a98b44bfa0aec844c50eeaa5daf1da705b6d708b7985dbb28e3c24d9fa91e670b4be85d38d9fabd82edb1352c0b8db344d3c4f62962c17f51eb6edc168bf4ec70895936a72562cccf553ade1938436ecd3b5c670a86d8f92acb1b982cd25bd4417a92a6adca55bb15211341c9aed412feb368cc79508da2df3298d72717134fc371ea24947a116edb232f1b86f427b2ec30cce2cb59c96198b81713bf45a3890a55ab515e233e0ea4f95351b152ee4ab6a296ed365b9e9d4491dfd06c9cd916d78cbc94cc08876e9a85c171c4cc5691d199494cb125293877e6259d42ccb0c955199946bb8b3cd4469ca70b24a299b6c84909ed6f46116de3d30456c5a189b8e06f33639deb809c7650ef4e7d5b9825dc74f6f56d4dc655ae7f624fbd4af43d936d16a0b6ca4b48c65a3659c5a7669638e538871c9c9aed44d2c58fae199ea94bb9f9b213e596c7aa16ed4638b2c9665a7436b6ac345f16f4e4e57d0d05b150c151d8b2936c36baac7e74a766b2cce650972d3856540625589b5156da88a9d8a8aaa6ce291ab71fb6e1883869b2037f))))
(br 116
(pk 8 29 0xf58356f636680e56410ad08562f3a8a414835ed9e19d19b64333089e9e60f4ce1b3cf7364aa9f299407b73f1ec7fdd0113ad751c308db6c2c7050cd6d0c482cf799ecea5f1aeea0e81b1947231eace6bb29596f9e5a1fe2c9b008cc029b1163eb8b6ed94e313d85ac73f023ae8216d4d329442cbb220aa654cacb2997a8852b76c22a1bb1db242178667e4b7350df6c7ac58a554fb679ec9422b7f728ce37e7d)
(br 100
(br 158
(pk 7 28 0x10d463af36edb91bbd77598aafa8b0a8dd6e2b93116f8fdec17a06fd376058e74cebc13ec874619d7c3114b66750ee2c116157f3cafb6dbb7ef9d107712504e2438f648adefb315460adc55f6ecbbb1c363a947bbd)
(br 179
(pk 8 24 0xee9a479580aa999b64d0f508a6888454a98fb98d195536af8d8668f271ff3c496293fbb36f24b73dbfd1e2967a8827777a158fb7f1998fb086cdc88c49c905ca1fa9cfe1102b1f5186f334a0a8f57a9b288f45beb1a6d76c9678dc91895b944ad4e63e09f32d24627d77db63eae1d5185b455f16a1b4d8bc511db573316bcc155bde98178d81254e92b6dac7b17efe425eff8a59eafb0a496e7e1dc425a1be55a9465be652b06ca7b71e844c25be1d7f80cccb719fa9ea1167f13b0bcc17bd8edab8fb4a0a248de230096cc75c3dd185427111e9e094d4951854763dcd9ddd29ea2f077936ecf0edac24988f4945651025a5347fa35b8ae3c42150bd1fbbaf)
(br 109
(pk 8 22 0xff3fc7438d1addb8d795ed6aadd8ad63089fc75352d5939e1c5b682a0466518dbbf65cb0eeff2be3c15f3167fd0aa3e6a7e8ac48b3e784f46cb09011fbcdfe424b158b8829a9b968416df15bfd6f3620ace6eee8cfdc3885948c5c7e8bd8cd5717cea5a1202ddbcdfe14c97f8e30b1f6dbd92be7d863e92eeaa8febd1eff6d819cd45ecd64d19b78fa75741795e2ad66c8bb274799782fbb7997e7ed19d85da3f73f586936db3ec5be377b7e519a3ceaf51fdf98e567d06c06117beb817c7799fb9a2d5356cbfc65fd027e9f84e7118fbe844dbe842a5)
(pk 9 22 0x25173a90ac6ff42cc109478a5444a438b1ef2c6eb3b3c7fb5885292c4a568f7ea8894cd8ebf79944e83a67ae51f72bc43ae0705c953db5c56ddbb05b84713d1fef4b73f85f24cb9f05d6e8f64bc4b7617d05e6ef0a58fd834a27a252d28f2417de87537eb87a9b2f8d7bb331b2dc2ef37bbec1d15088af1b33518971c56f717c9f7db0d6c08524a3d3db3c6ec58971d92cab73f0e9cdb6f62c87f4bb58c5f7fb645c251067d65445f5f8839ac201425b4d9669aca9e536d17d45ff36fe0045cb4dc274d8dceaa3ea7e9e87e3c50a6a21a9bcc6ec2fa21510958c5a3d7e8dcc14d888d6751697a6b4a0be7946c6f3388fe177a89a271fce23e96909fb8b08bfece1f8dd444e85b162face3f9768c7a789fbbb2cefa1688bd42d12d1b7685a8a132f9c8c29479ec5a3ac5db85))))
(br 120
(pk 7 29 0x38da1b7be57fb654d3762a86d61aad8de26bbf5e759081cbba89ae3f1773d47b11751e8b7bc1315299485a0d3871a24d92bcd4766558f0e243a9ff871b70ac6887965b29c51a3dff4e3d03496ddb1a389764690a8e38afa77abec210aa35bcf93a64fe2b)
(br 94
(br 178
(pk 9 29 0x108953625a5f95df410299d5a797f02c8c7acb028161db877542ed9e17b2cc36a8f52f74b72df2ac14ca6d4bfb2db65f19f947a379e44e2df658ff362202a131b6eab17d96f11767f5b8f5976308214c36eca96dfe46b2cdc2126f299b6e15631e96f8691a2fb2c77763b3545bb678beb19ede696d8d7f2bc9cf3fa05731990885f7f657ebcd9a663f8a8fe9600d160bff4eeeab23417a0a55b56522060ed0a65e6129b478dcbacf41a3d2ec7a93bba6536bcdb5b76691a7f2de8b1c5ef85109386f4b198d8fe1bf70c737259742a11a99d59e996ede658f6ca3479d332f1db36ec8d2ee4ab542f732f34fd47d4ccd5d9c6d15054ad2936864255211d79a492daaf4af30abf8fda9db8e292b6c92ee848ad9a1531ce9fd46ddff9e64a4b33a71e6252b7f1383b5e661b21850cd084437d392c2bea1dffd9b63b2db2db08bd563217fbdca9d38acfec6bcc0a7b67)
(br 196
(pk 8 26 0x185eaaa79feb3c82cb2155adcf651946cf991d3aac64b579b50e20e6d4cc6c5583966af1d21f5265ebd979e63a41c705f677f15b0f762d02496f1dfe5a85817e3e78229538838e7bfeceeeb76715321facefdf310f1c412d211d56f966b719b7746dba73d4f6db7fb3d8d08665fc5aa72b0aa7b86f310e2cf5fd6d87179cc8771cadddbf89f64a70895e6ed0bf94e2f9d29ff5b6f51510452ddb64fef541a2b7f8927a3f0fc57842a630d550ce2e1af0bdb61c646215910a6aab569f6585a561c5fa2d03b1d3ecb550237014b645884442d0eec6dbc0e0285a18ae9c2b519992c0a2bdd817cc798b69c55ea3acc87eb35dc2d05538063d9e4b263ea1b55cd)
(pk 9 28 0x1f3c7f838fe2a291068e1ace9f1e8dbea7a36db3e648621a790d21071fb08cd8b3bbab792db6cd6359415a348808a4f7b30225999b8f4e03b2845fc158353e3d19a516412839da1d1b342f5521eda7c96c6fb9b50cc86fe3897f8da1852ca8ccb689dc6d7bacec58f42f6d966867b86d14efe082ff4e02db3f7e93e66b38f40756f2d4a790d25a1b70d052fe199fe64715b85a9e85ad9cb77880a45bcd94974d1ec4b3217cccac0342cdfcbe4c99ec8ab1d2ad2b76b73f8521fbbfc667d92c9c1248710e294fe559685aba62d1a26b40cf66de2edc4ddb9bb764ab55b8ce84296e0ef70be0bd565c8ea50eedd86cbaf72119cb3ee212375b9772ee9cb753965fe752a99fcac24a53dc306d0ccc4a86fba30dbeea7154c7437b2a51e77643410e2ddaacf64b2ec056e372165d6f27067c86b7c253958f454129e5969fc35e2bf8ce3d258fe56789fe4aaaab3d9d844024a0e333edb90ad6e4b5585e2f8cdb675bb09c94f1157becd784b69ab1fd9617f89c714dabd6da3d9e111fbbec71b2fec229799ecf3388763d7a67669771fdfac759e9c14c1f5)))
(br 82
(br 178
(pk 8 32 0x3aa50a6ec823d8b9f6a6af82ffe08b8f235964dd9c31479f694412c71f5357dfe098646b655a4dba8821719db7de612867ecb17c6e57fb882bb90edcf75dd39534b129e81b4a7557c5aff0972b64bb1f92c6effa75b8115eff434aa7f53d452efbcc7a6586b747a979ea2e055dfa7d9d65dccc550a2fadc5d9992cac43a99d4f62b7a8a83375253665a1552f47853511bc3b7d3ad869777ecb67a9d4378d12af22d53990ab181a46b7432e844e282f5417dc524746fd08edf1779554d9ad90a4b0a8cf08142aea67548c2aab56124a51df0a56251e9fb2dea432f92066e1bf342e6ddba5b25b1a330aa1)
(pk 8 31 0x1282a08adc5c35bfe9c94f6291e896446e713fd2c15d91354d7be514fb67e019f056180552bff2d3ab5bb1ba5d89a9f3d90ab64b5bacf530d6713e80d1faec6ea6d8b0e26ea5e46b76cf0b6ce4a61facffa171776f4d2ce126ac0452ddbdd0697b20694ab3d26edcb7c5a1d18375fb4d5b9765034d9d6b762c3b96467433584975b8d1ad487a126ad29d5bb47953c5eb50a7a338a1b16ddb6d8250d63a40f0d05a519c71e89466b29a97647525f50e3fe14608ce9b517fbd42ab72b29c5dc321fa9984325a77a9fe29b1c255bd3ed47af7ca2d55b32ec9b2660b9347ec34bbbbf92558ac17d1e424da562dfa14c7adb255f3ecb94d68c43b20af1f0d659b3ea330ae1))
(pk 0 0 0x0))))))))
(br 153
(br 166
(br 102
(br 125
(pk 8 28 0x3065472b1a6d40d0b0135b572d49157a6291e1cbcd7936ed921a36e2dd7b76128f1c98abd5fab4049ca363e51806bcb5316394928c23d1d6f751ff2a02d984997946d2ad0958c4e4d20aa849034d6db2106f7e98bbd6723b491e5f62d548d1db6e467f8103bff954f9e97eb892aff7753e6b1d8b47ac580fac3700c835e0ecb448d774a915ec3bf58f75e1db593fb6412625af818218f57b6e2d80d3c0c26fc4e213b0ef16370b60a44a7f761d47ab3bdb6c9b440242d9e5ec272d95235eb5f87a3d93806d5d7e3fdedaba3cf4e6c0358d5a479506d24bb4413bd9751f5e2bfbb4608bd65be0d9772fd257af4fbe57bfd1e2d06066e4758d44ec9b1d974a3ff35e2cce6aefd24a1602cab189aee97e8f4e3abd63936d42db3015ea5)
(br 109
(pk 7 21 0x36daf7f84a627ecab2926c64751ace51a088ea3a5ecd0b95b379e5eab546aa49579c90b7fb2963123b2ee51a4f9947b67fa16a357ace04134dc827f7798f9671157f744dfeb8a57bfcdb47d9146572e2a0691ac4febf5ea55e6cf4784b6d281bcfe7)
(br 93
(pk 8 23 0x1ecdeb47ac58ae9b3599e8f78279127f9dabc7bd92b7cc2bbfe627f9c95f463d8ec5258cdc3ba33f9dfc5873e6ba3d3ff519ec2d1ecaab51e37254ee889c92bf7ad62ca7ad6acd0978b8ae85d3def87a6e32f36fbcec6086ba8a4751ba1021da3ca98e4a377d46bdb925473e292b94ce77b16274daf4d66da12afad2bc93b2293c1aacf28f6ff4496e21dcf2c58f75449ad1d96a2e88f5d371ff338cbc5d7faf5b63b14b3c7344dbc535bdce33de2757abbcdb5dc598b234251e7e9d8a5ce3b8ae1c8ed2467bc4b958e918b5d4f9ec923d503a304f4bdeeeef9df33bd5fa1b977494fb2e68cd374aace46afdeee9037e872cf3a8dd7a49a2d2e76dd504d3769432305366a39e60db348d6782dd15509a2446faab485ce51925fbdf6545)
(pk 8 24 0x77c13ce4a25d912d8c5277e8c72fd10b7d2ec523951d9c9f7f1772e23b74c11778f495a7d609b0b6ca8e547d31767f33cd36124a4c5d33c54639175f9ef3ca79c242974d46d0a5b6852b216f799e65ed933e8cfe57822de248cec84248a2be8ede2c739e9d5bb42cf57b518b465e8f798133dea21d2ef519b9b7995de4d0179b043d2579d5357bbde62d6ca3c6e8d33cd6d29198b3d04a2b6cdb4e70262f646e60d8c9aaa6715b2a33a7671f46e788438b035de7ac818ef78f74efa3365fca374db338a608b82f361e908ff468e36f16291b91da5b79048d39ff))))
(br 86
(pk 6 29 0xb757b1d0b08b6dab45a592496f5bcfa044d56cb920b76caaae71ebeb738a9deba2c9f544cb8b63ac482155b89afe213f963ce0306e8cf5552f8ff96211769)
(br 197
(pk 6 23 0x34d18a50b32f48549223ffb6445e72b7be0aa51ed642f3ed56fd623dbf806daf15efef5b4892c42b5b06cec4e17)
(br 78
(pk 8 25 0x66e73305b2e5bb128bd9a37658be0546072089a47b159c8556c71385cdc4d6248cb5a2a248bcd79e33c56c6519ad5409576c9500e3dbb0e48ecaf50bcd7e67fbcdb6e29622451d7b6c24fb58de694b184bfc65e63e11211231b21152686e4720b76ef578040de701d62a2ad5bbfc2ee76dbcf669da46da28c4d2135d1a777ddef5088f491bff49a6acaacf4784e52542acad3b64792aab713345)
(br 109
(pk 8 30 0x455bd246eb751011dbcc3709c57fcff7f2df34ca032dd14a38e638ecb5263edda6fd79e0cfe66b8f33c3bb700d8e4d8ecff39bf212ade42fa31bbbf0e50b35f9ed885d17789115bb37795c50fbcf1db1c0356bd4ff7ee555bbc85b6a3268bf35b1e8ebcfd5f89b9eaf6d81c5fca7947b76025fa097abf57ab7a484d125bf9995ff965fe68ca73465fa11983bbe56e46f3e8531556c4d668dd31ef30d3bc0d199b88884fe6ff9b0dd46b1e3945960938b7e77e681c841126fac96d8e032c612cf4c42a8a5a678fb3d67746db57aa997fd636ed1cdb3d6c719d555eab39d90f5afca05b56c052daf484362a58f3c4955bf216b891540db6f5bcd1e1294ca58d28dcb20dd8a16ddb1c8a472e2d9e7)
(pk 8 29 0x1b02247b76ab45b756dabbdce69ff4da7563a54847fbbdfc94881ace3917cfd331e8dce29ea45a04211d9bd67b11fd62b227bf56c4d0b82899d7aac6e9577fad2d8ab3493467eb6d5b2558a92de6bbcafad0bd54ce490db9c7f6c84459950cfd6ef18bef6de7b588dffcff450cf4855cf7e2bd5a67013a69b66aab9cc5bf8dc8a1bc70f66755e5f5054060dbe83bc858b79a6d9aabf58e42a1bf5ff338cc928f6dafc9c3302bea6b478cef4b951b536b6debb13f862c085edb3ed1f62f5a62b18f4ff2a19f38f33b679f6ff77d9a8f3db9d5b6db1deba30ccb403053a546179d57ad9aa80b6dfec76d424eabf3a6d45b7055fa95256da5b3a9216547))))))
(br 169
(br 112
(pk 8 27 0x3941b27bd5e7b03a7caf5390bba4fbdf25f6e74d06b0964eca7cf29c5dda53a53dd75feeacb02e396e0a994f8870d88a7f796cf7268bf43df3dcf71d49a84b89e24510ac66483cbc58547a2118b3a6119d6af8e6dd8ffa5d7f99b961526cdc7a02bb54f6e4a86d0ee74c2fca8094e72cb7f857bc9102ffaa992bbc2e13b58e510a8a57bd97e3d228ce3901992bf24b4b726499b710a28bf852dbfcf125ba729fdca7ab471df22bcc3bb2532835de7da0c536e2ec9ba437b160f4e4ed450f667f4f79b4c5b4934833aa6212f2e80d6f8c28a7da7c04eaaf7bdb9ee944a259b0eeadfa733)
(br 100
(pk 9 29 0xa6885eebfa74cb577822fcecccf70ee0c08067b5389dd4a72d05478e5b6293d95be0c0b8ee154c6dc53eae5fdba107753934cdf04ed41a9ccc3b0253a6ca7f3f7a26c945b3da5c6f4cf3ad1ec58e4f676a1dc4390ce5a05dbff20c7602ba168e4765d0176ea6510bf31918083bc8b19d7736cdb435b03b9074e26af5361d998b4baff56fb3c528f3dd11b648271d60b6662d0b7c7807fc5dfb45df6c534595ac01936b3b48f472afe492923db2e836d6c2293d8bc0a93b0d3f87606afc426b2e9b33aa6ffc94282978f742f02a3b2cfd1fb67dc4e9829fd6e1773854274a42ee8ec9bff0ef5a8ead626873b34e24349d4e5bcd58b333643bfff70ea0a7b836d8b5233fc0a6c2af72e67c33106ecd397c105742815085eca149d3330cd6427ff3f8665f774cb9186694fd470cf9c422a18e1af)
(br 64
(pk 7 23 0x2e8ed3ed92515cf6c957c52f16ad0dacf156140d611b905ad5b2926da02830edac1d85d996eea00f9d961520de65d264edda2956f8728a53cc4034765d0ef4972eea9d3f5e106dceac7ef8ff756915145d72c420bcf7e29d92f77d84b275bf1788a662117)
(br 117
(pk 4 8 0x3fabc72db65739d44da5a7bf)
(br 77
(pk 7 28 0x5f0cdc757e38be37fe9fd3285d38a417872994156f808ec52fb6d85f831ffbc6eef8fe9942538d95e4ca3db8f441a3bd96fce210bf5e2d5b43df6908f472b76da289936d1507455fa40e71ff59a4f7e17c5c03)
(pk 9 29 0x19736e1da17bb1d673f5efdd007a584c3df4f9dd7bace8369aae2f908f24fa4904b2ca3d286ed9faeaee928869ce36ecc28a7fd025ba36acb753f396720aec53e517d562a16908376e0a2cbd945d605346acdaa154dde25a717111c1d532d0b522a7450a645f694edc65b0a73ba2758a4f6d2152716e4f311234f9419a8e9239a298b1a78b2a9c769c16afb676a63b2693f914525147503651ca6ffc472ddfa0dc1b714b68589c52ffa213d9c473b3f94e0397cc23d5d162aec5a169169886c724a2913c8a7cef5c4ead9418f794dbff3b53b3bd77c5ba97a29fc5f18e5b4e3efcc670dbbe2f1da293ee88ecab47650a94bd143b8328dea7ddf5d2705df125b36daa6b72cf352344e5baafbed2e732bb49509fa6f3f4f4c75d956c7c214b710a38393173af5357f8abdc59edfbc3b2dcfddc66c4b23216df2dc3b751532f74ef7f2cf9e5034dffd38a7c701ff415df349eb29edde5f02b573f5f7e055b8a45b4f46e2ee93dbbe55cc4bb67bfc9a7e92a7db2adbfc7ae717c85df17))))))
(br 112
(pk 6 26 0x649d87676850edad327be494f2d8d62e515dc8a5a76d6f28c2c117e816ec4dd8eb3addfe3962c948d691e98abf2dfdc2a7c8ec25d94f0635fad78276b239172caf1df7c022d15)
(pk 9 24 0x6d40eced997985e1b57d141bdddf65b7bf0c5ce73bf4124abd4ce179259a73b77da830b66596fcbfbd0dc9a5fa5a7376af7f1e633dfa65f67826ee9da5df0b54e4addd34b197dfec2fa29b945f2ee111eb1d84bb177cef5173cd4e1b9693b25ad4573591ddf6eebc4afb6923409f175edd9179ca795013f96f326344e7db2e100d3e2a0f3dad1a73fbfddf2573abc4e73e94f89a09b5ef3ca1700f2c20f6c05f64add9ac7fa4849c96da9aed3cc569d3528eec945ddad845e6ec96a8ddde9282f6b57d546ca75158d230c45f239e5b324bb5b6157bbba9f612d05ad13fbcc47dc42ddd86d3e5118945e465e16b1f1476cfef36e232f31f2bb9c672893af664ed29d3253a645cb42d5fed8d6dbca14789050da2cd53dcea916e76d93a624979b24d6ca761b8d9cbd56f14b6649535b683b73f8fe95ce14ffc9054d6aafd6d9ff441497d4b1eec48e9b21a41a7f2c3fd34be56f1aca386b5abba4d3ba3b6b56ec542dff25246178b596f04fe3ba68dc777ce16ecc8f4939c2af71c91db34d72409aa0bc2b36ff15db318993b74e0ab762d73e1afb1))))
(br 155
(br 166
(pk 8 43 0x6efedaf4d686d6521248e89ab11125ff2ecf25d67bcd46145abf4055b845ab785e628cbd9a4afd2e8116adc46779b3d4723091a62042f64aa6c40ce6597b71ff2ea8e1964c16cd5f658492a0a05b719d2d9255e1feef03577e3bca391a5b02b7648e80660b1d555f788eaddd8946247fd19f52bf8014b567e6ed1c2540aa6a37eb663fabf597e5f28d0c5f134bb4c40e2d4c10a8fd5f216ed96d9ac424b2025a157fea36c89afd2ca88b4291d8eb7485e6123f452c41215bbb39560e7fea98ed58cead3c925e6755192b6424ba148eb165964e4a31df460bfe2f8b805eb1f8ff6758a58e71b26d942f57d5aaa1b13925feb1cd33646ab2e905bb2c90b2caa3f2ecf93efe17330f5c35f9648a7f235360a4acb01124bf5)
(br 187
(pk 8 35 0xe9c998b4ea6b48c2f2c8548e4c87223969d7eb35d58b31b4317e5a3335a29064d7f8060622df5fb9b639bd57d9486264ce8d8d19eb6799f7a254d2ac91f58cd55746d9c95bf6767abea6854ba59020723a7edb57d0cf5acdff46590a91c2592fb0663fef0553405abff05646592ac0a1aab26bdea4b246330c55f552dead0c7ae8d1594bf7d815531e9e201d8814e95f4d066fb45b5165957c5aad6d8eac665ea01ff2c52cab4764c78ef057f8548f46aac92340553e728f7611)
(br 94
(pk 8 29 0x2648acb6eecedb7ab9c2a5d3bc05671e8fc8e0a2c87f67029fc24fbfd0be8a18be6da288b76f320c48b4d0a9bfdb99ffe59435345faf11492123b48aa6db2e8625e852cbdc8e725e96f5e992cbdc248a5a06214b2997b91fd647b6601ffe715e7fb7208eaf5e995e7f0daf5fe076cd2db1a597b8ecd91c0dbfcc8541e85f5ccb358ea2d3e8340e74d2daf4742ac69659436f723b66ff2d36d14591f9fdf75673aaf76669eecd3f7fb6d061fba9dfce41fac366cc25e836bbf5e5907f33b7c2daff0683685975fe594d8b4eb623aade183fa2ef451ff7667461100b235e8323bd3739150d62f51fd563adb990622a558289d1ea68b425ce055457d1eec7b80aa6efa338beb1ff6528dde14b)
(br 169
(pk 9 36 0x1ff6c2e834954c0c76d36496ad5d6d5c1b6b219accec70fce84d7523357db317a662d0947ccab66cd065f0e8ecbd99cb0bc956702d91749c5885fd6396417cb3fa453eca269e2da84d5bed9d354cab4a58d7c0a5f1fc1c66bd4ee0a8282ea68365d47db9b333776c60c330293c31daf0eba2cb7f86c9466cac70bdb31d9520c4b327ebfa6a47266ceab2ebfdf661ef1fc0da1d88ea44cc7eab77fb83faf48cbaff488548ed980af41b7f0c5363f89a140bde05ab4aa640655806d579638403b7254319986be35ca8afb743558cc032cef403ce19cc833c20e0b8a96fde2df0a54b36dbbf66bb91411887090cab4aadd038de03e17b8f7ef659d359f90f34a362590b7f7ef7895e84cc77db9772cc7486b60904f78413f0ab659b067889acb1ad564e8619acc5a5f30810cf7661b393217dde855b3c5bb7f9ac5c5b8b5459e23ab16d4b33286ef7facf8e257ccab3f451dffaa98857475df0606b8a8b2cfb22ebc47a3f0afab8b642189e259a40cea57aa2d531d2e9696442a9ff96f324a16935bb0a6116b768feb)
(pk 6 13 0x5bff93994b40e5d093d55e96db8fc227f59075e7d964ff672cfce5892dfe3f268fe2273ac48a127dbd528962a0b58a5dcb)))))
(br 190
(pk 0 0 0x0)
(br 161
(br 166
(br 102
(pk 8 30 0x2eca213767b3ad91a45ff9fe049188c734684d5959d623dbe976027efbdd59648d7ad63a4447b3cab5b89f4048d48b2b1766901a752224709ea6f59048d1a5e5532b2abe9b309ff0ad6404b42ecacf13eb66794209acb56a9ac45ab3b1cb2413e91cff2b6c96f8732b4b43033a6d92ecb2e73c8890a162923b4f787f893c8891dd41ef4edf1e3ba5613ab4d22701135613be9fe7562031a5e73c3d88b4fe90b57a8de9ac62939bf48ea2aaef3046e7504d12aa4748b3eff824b405742b6b85d95bfdfa3700defccff589e68efe0ea44646027d51b648d54c845f027ab1186fd1772b7795655b9dec5abd339e93303dc4d31ef59fe7c2d2a6db36cb42d5951eb824b5048885af16cc7302ffa71fd5317)
(pk 9 28 0x5a6de7358c2b86255a088a81044575377d1e7b2346ed2c72c42a410564b1520df806fe0b4ac59736de7b1bac6f231c2b867956bf47a37ef3dac5b3f597e8e4f9620892ffc6cfa2f8adeb3f8babdde178dedb3a9e5eb798bead27cf4b24b7ea5b2bc6ccc7915478dc8d69055ed8e47ad8e62d47b66cf15974ca2e39b66ef17cdbcdc497f0c2d593bde6330b72ba8171b89aa090b4dffc9a9059a422b7780c1bccfd61684b6dfe1765177de1500db242e7158108637bf25ab61763b344bd601ac456d905ec67f8a88837bbc562485ce1500c2e8d3cdfc19d88373320df8ac030a91d942e7feed3944245aaa9dddf5690a9db21e4542b337e8442b7bf56ff1ec4bbc792b19931f339d1a5b749434337775d1ee76785ab2a37f82d130c2b4e6934f9a3df83bb558fb6cab0da90d6ae60908dc7d4f7ce368bc8f7edae545))
(br 178
(br 112
(pk 8 22 0x122592a62c225538be224eb390b6a53922946ea2c2b199798840a15a50abf4962f88a3fbe4c8562973d23f42b0bbc563d173bda4ba188adfe7d471fb4e2b69cb3ee48a563437212ad170837d393957fe7d1eac43d238554bc25d572b0311b9ee37454bd2092afbebc634ad5fdf09c5ddfef679054d7f9cddd7eac584f12159cab370c4ff171eb48ac29689157a9c259bf75dfee42012b690bf62cd34abf0916e9793129cddd4f757b6fbc42b57f7c7747a8ad3e615acc271733)
(br 94
(pk 9 30 0x11e2edfe3d1bd9d9e4a270a8ffab1388885d5c32cf434044b7f212acbe22998d21456b3f496a2822c8f4ba64a2742fbe83789772dadb16b4d5b9d0b56a28dd06aacf110f64b54c316344e46e9fd129e204ab13f783dab412b415ff4d105b22777d4d2b0b48fef97c4b5d07bab1ef9d531ec454494bb3a8de9b52ad9453040463594b7bc6e2a31cb7dca98568a8eb10ad0814524aef3be3642fe0c46e0dc229b514c17bb1bdd5889dde7f33790448f56999048d23fbcef4a470a9fe9c0c4cdfe2b77b491474af1cc2bfc2bd21bf6f0c48496f7651e86e6647a28579eb3956b38cdc55896811969655685a0c74091e22e97b3f892c45615a58ee99a3c969ca7c73bda4541515ba94e8e53a3463d38cc56fe778568d0c428fd25b1c4f4e1558b2b49b91e2bb385a1695bdf981152cbe9196877246e6858571efd2173815d4ab1b12f1db56356201679d4db8f4b677c363d38732b4a7e85a3db102fd390a59e271506c2d94513bd3ad486f188e7de27739b25625f7d8d330145a33efb1e4433430abf89653850af1dce16d59fc15e39fc865b4799)
(pk 9 23 0x398a773ee8286f9e8605d27f253da894e77429688311828b82a3c52a107b13fe3e8b82e67b7c2ce331b53bc8bc15e17ba8b4182f3339b492a3d97cc16b48cc5698e14a964c7d436642d3fcaae66ae904b6b285198665f7b99a990bb65e64b6519d3ed83712050289a98f4a2af8654c163cfa54fcc0a56558ac849dd9f4e94a73f4062b650be7a4b21ef1df94f3c796d8d153182f355b9f750c7a2fb6f9771ba979985dde62b54c6ee7210a867f814f75625de4b65d26df799092c5dc4e11ede6ef151b38e06ff72b9c560a888972d94e6e4797c7a25ef1299963858d3f577172898f3136ec475e156b1a9119c97324e3bbee02f321250bb28f35ed9b6c59990b749d4a97739c06d6a374bb2434b45ded4fa3ac79a46242109e9a79e9a47e78efaf5d2545cd22f95933b30a4b19857be45)))
(pk 9 34 0x54af05665b5bf38a692682b3e53be9845c15d7f38a727699dc8353a527d95fc59636544353a646f7e0e4ca9d067302e5a996159d95066e29c562ec29f36d14964e69908a505c0804ae054cbd94d2c8cebd4c808775585894e946181496a77f06cb18b69d0c5e3de9b12c6db2c962040b84b322ae84e87df056eea65ee5a4a638b856170a39accc99f612fd4ec2af0ba7ca70a85976ce69effac247b6642f6da0e88095fde2942c83ff4309bf00c09a3ee3ba5674cbf0df4d584f3275656d5ded90a4ca10d3fe45239b680a9a18b3cb242f27509e73ba4d2fd74092bcb6fc317790fe8ab2aefc2abe8607010a90a50944a64b285a1d384e69ab7e806af97e050c18896503f7ca98dbd22d2e2afb25324f3e3fe9e54af1ec55329184bf894bf27333f45c1d6d817f8e7533046e4a15bd82a4a2e2e9d431168dc2a473f8969cfd1706695a4a59e3fbd8eb845f29cad0ebc3fd38bec40a6925af199df4502ed433cc9578433dbe22e498e2b1babcbaf77f89a8e19c315e5647ef066e6860cfba969c0a2b17f5d18021705ba59e02c92b3f4cd671adfe8cfd182ea093359d536de7b2525b991f5aef8f62f65f3)))
(br 169
(br 112
(pk 9 27 0xd9a13bcac727b1b91d623d0b9576e153bcbe1f9df6eb123b5a8559e073a63dc264e34b767e3984abb725134e99e2b108d5f648547a47fd1d57cdd2cb1cc67bf52ada8f491799c9ccd3ee48cabdb852c886accd2b0acbe4765d9c8f330b733658948ceafd250cc5d9e2b6b52fc556277bc408b39fa14e4731cd5abe7b638ade727439192ade5da0a9576f310dbf47b424f6af96a15a3b2514ab2af6696d9e5d17ddecb0295bcc2e3303a7d663b504250a74d2302f6872b3d99b3b3b1c33b1028ba5b25b512b186441c7535ce55f6381c67478f2e6761163b6dd6ceb783be7839d71fb6a6b9d453bcc22fd5a3893933201426cffa48d621cae87f5694cb9b7b8726e74dfe11abec908230365908091bfa436bf76a834fd4b7e2f97f670a60eae992bf5932aaff73f41c1d74cfd5b6689c4def20d2b04e7e850a716c8d038ded6a1b88d9ec709beffd21f7297e6a55dfec9134e2a0db712b6ea6b2d4bd22adabdad4e2966835622720929997e457b83759ee2a2c75cf36f9392ad5747aced6a714827ee6aac5624a5730cbfd1ba1b5b7efc7e9df78fc56d6aab2147a7)
(br 166
(pk 9 29 0x23c6d92ee92938cc563f2c8dc7a42cd23a5b56f1d0eaba3aefb2ace2d44dd2f158eeee928f47edc43bab0ac54d77face8f7e6b8a98a807f4481b249dd729fab25f9d2eddf19d785d9abcc05366bb713929048ecd211d72dae0dd044d3b1da70f4cc57620ce9eb61dadc067b3292d92deb90b2436af95ed72355be43fa4d938efaf2166e500c494a034e53d6cbf56f9fe397e77e50a86685b67b1e806f044d334032b59d565f6934a9c11db6964ba03e06125e55be2d5e602a7779faea596d97689b3ca2533bf35a28fda735c4d8ee47a73bedefce294e9463aec8748564b9e2de4624a569272deb7c2bf04a74da1b66ae8ea4b3e9ad8f324976890aa6caefff8bb80db51df6ecac71e9e242eebbe35db3656dd39d92ca8b39084f9646116b70acbba4db4512b6d1296a5195ab0be1fb2a394e85dd26d29ec7ad3310acd2dbab35e9c9a28ba73abba3d2c9290b4d89626bbbffa5da0d2344d774562e146df7bcd62d6a140e469b59c9dfa3d21588085c2904039f)
(br 178
(pk 9 34 0xea8a11576599b086bdde78eab651072c2479918f2dbb166896d566e9184b280d05a2c1fa56e21306895c5a7bf2ccf61d348d5eef9fa55cf6062cb77d069c501534364517d671d5f7bd9c0311e17094e4aab17d0906a6ffcab2ce59c418f58b6efd9a7153b94bf2b6f8751a2f8530d8de9ccdc2426158ccb1a7ea2806f777a38ab48d15fe5dc298dc31652348497487e7a668fdcf2153a558ef7114f6ce1c9b97ebb967ab115ee835de023d678e708a79b01714b3b48a6616da6147b729c24baaee3b1d15de6c27b23bbec68f5622a0870bfedc2f65a9c5c4ab393453865aee46a76b552f355db6417f88d4cc796f9ac22fa394f94cb15337bcbb809442f8edddc7acd7bb4b1d56b7755d9eff39266c4c7328ad79458e86d1d51adb1bc236bd536dfc23d1c88d42ef0b7e56266c48aef12d3bbec6b34bbb094eb300ccc779296f969dfe376daa6c6b08f4ef4cb1a2a778b87e84c253d4ec4c2f60de90e55652ffd33d2bfcabee89a375b8f4cfd225714fd171fa4177cf113725e1738a834846e2fb492bfea61455d9c7a75215b8acdbf4eb1f729ccb58a569019dea73327)
(br 100
(pk 8 26 0x2e08c8f27107fc7494068edb3669087e4394ffa27fb2c7546fcfd0925f7a709be653850869c7a661cd0691c2a11d38f495941403af4fee25d908edb33aac8f3a71997c1dd17f929ac757105d35828ec6e27208bdb928be333a617e1289671dd4f327984bba9f1eb096e2e412c8becb19ed894c78342a9900dfe7513a7d84c2f6335bab6022fb6cac10d10acd7753e072ec5f649648eaf19e9)
(pk 9 30 0x48e3a0da7229cc72adf3ab66025c45166e2fa9a53c784804e59a271e872cbb3f787508e6b304cc9ec470522e1266acc2a71b829ed532cc8e9966db875cd61118f647c6831ff00b56b7b38ac453a5901db59ff53e371ea0d3a908be1b6ccf602ab6529c0d1942ed84619ffd6e2a77e3f69f2887be2686f963d1295bfcf66b240ebe05338f10241b6e53fb9faabc927056b3dfa6a74d96f723b0d4ee14c0b8f8432d76b77fb0df839856efd1e92b255fad83706fb5fd355d3517c4e26853a74f8ad85feefab647efaf31c8aab1176db7d3eef635312cc363b0274d484ac7e9f1ebbcadb1ece7b8a61acac973c291ebd5f2ad677786e645ba282ba38688beead86d7a9f2100c4d07654efa414caf3a9667b1841d158d3ddcdc6be9ddfbf14748de474dabd56d8d77c29aa69dc5f235b8abe4a9f65ab00d2a2a086ad3eb71e85784ab2eece15fa7ebbd96b764abf8e153712bcdb5c6887a757745f2dc776df54dad4acb7adf3d95f671773415925e6c97d38bc15d79f85fd219c7ed2373d9351b10db85e3ded8362b597a615ab2cefc3b1ccc8728abb91eefbfc7ec2b70de2a17815acef2b211715e539d17d565992df8061733)))))
(br 166
(br 115
(pk 2 1 0xbf45)
(br 125
(pk 8 20 0xac73d22717c034f946dd364e3f7ad2a51b68b0a22ba8151a2344bc942734dfd9c4ad2076be52ce69bf4fb713a928d8bd2e96e1175696e531134453aad6d9285198afbcdc506b6cf04dd534c494a99fd381b115cc4e7891a7152b7e77aa90c6ead25399ec4ae2807ae5d17739a88ee547309d23d3670a054726c8eb3b71a706e86e73ffe5b90e0db19234a89f50d254cce2d1568a28a2b1d82b04f23fdcebc2d6dd9b1fa1b27af8bf1f915675692cded4439bdb0e639cc646474a92845ac66bd78f)
(pk 9 28 0x35c2eaf005759ed210d01aff57daf44d72b9ae3b85d56cdb594e03b65164722bf7ccef297d3c311c66767b35c1b0b73738a1195588be1bcdd38f4a7779f83fefc55c74ca031deaa6e65e0de9335466cbaff50d782ad845eb755d9a14d239536e8b00c4d45331a4f54e961e8b8761b337be7ca739850f2e6ea554a24172fd1fde4a0cc0bd63f059f5b82eea4121b05df135094ea2423d5bb4abd0c6b893300c0ef5879d7181ac44d4f9596e39b4856bac4b22fbbcd774ce296f2acb1723f22b6d9a42043655e09cfbdb79c51cc5fadf5174e05693da46594b605cf34be9d36592c2e4736dae0a954511c169ffcfd258ace9a5b649658e429f1fbba0e74fde5923df8e9d88be02ea539df6e5fffbc17984b6f2fc076c1debca725958a34e771e2c74b710b9d47edbdfab75391c9b67)))
(br 178
(br 125
(pk 8 27 0x1d04e679b76a462c8b27afb4ec4d8dea06454cbf536748d6f311d331f216ded5c1781b4a7057a98b9923018c7ce9463c4833a46af9b39a6443460a62f677710987bc2472cb159058e1ba13a7eb0a806ca13a594f3b9d923aa55046191dee57d3885ddc7574cf77e349d88febb397f868f714d5496f12ce36094526e3ffc7325854ea1b1b97f1e3cc89235936d53a1d8cff4353a44495978cbc874d4ca5)
(pk 9 34 0x63a64745c99b1acd55bf774a71b589235be532bebbe22e9798ae1b8b908059e2f91c7f843a965880c25df80edf091c54cb669117c227d2354d2085ecd00c7e152391484f4b123e9c77ee1b7fdd4eaf3eac5fa475bb4c7928967a1ea109c5fd613934af9285c858d00d6ec2ea1660777bf3a273acdb350690a474e5166bf328b4a65178f36d5031c89ad2470af78468be3d5b89c665dc96afa1a01b086061577958ef3c69deef306dad9e10d1e96f85a42814247785171d9ed5a75ff33c6bfd0cdbd58ffb091570ef25e3f1af6cfda70a539d3c40a5f2beff753345bfe8541a3d693349a659d23f7872731d7740a7a7558d230204bcec88d7e699074d9f230c5fe9b12aa2f908e9ad14a73d677d2d2a57f6ac4db9953e7908b7aa24b72673dc50ecb667a9fdc7ba59592369613eadc560a23bd3a684f9827fcaa1754c8456c2ecbc5f25a5b4ca9dde4e0cffe7a74d6b8fb3891cc5fe3a77b59e745c3))
(pk 7 17 0x1eb0a2494f463ca71dd8abcbb28ae97eb14fa8bff6a6d4be5b8eb4e39e92c97a945f65893fc96757e91c9a09a251e56ff7ac25eec36777d967144d2da5d2ed14a20251f5816f47e5382d9c563925651709225b7328615))))))))))))))),
(br 116
(br 153
(pk 0 0 0x0)
(br 161
(pk 0 0 0x0)
(br 169
(pk 0 0 0x0)
(br 177
(pk 0 0 0x0)
(br 125
(pk 0 0 0x0)
(br 109
(pk 0 0 0x0)
(br 101
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 112
(pk 0 0 0x0)
(br 107
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 131
(br 157
(pk 9 32 0xbcafcb1a5c8f42542ff64b1aa6844263735be655fe66a34671e92b94f971592c68d66e19eb64a934fc6a6d7dc63cac39767fa18b494755b6487f9a269776d50efa1afe5b36e211b0084cad44a826762e59bf6a27517d0ec721056bee1123596a2d4d4b84c7bb27d2ef08c3f2bd7ed9aa25baed8d3e87e7a6ce399a223e7de1d4d0712bee8703966a2cd15aa9a1fdbb2f794d4377b2cbb35b084dee4f054ce9668594c7c6e5c8d41d814f0f6e56699460e1168eea8ef234927de12543668ed8f86ceb2cc4f5b9762e797ba1ccbb56cdf842350dd3a1113c6eef61f5718028261373c5eeedbea98be5c8b18cf2af92e4829164a9a2b5f73e76a15c9a67cf876b68d90378cbb9ee3671f798d1bdde13f538df4f787027c6d9bf0dd760ddb8ffbf10e1309eab65dc4d5b9762e660b83755729fe3f9714848e4f2fd81c4f5346e6eec6cab6a3099f186fb2367167a19e78752a3f3382f6e26bdece0232ce5638fcf7cb0384592ef324ad7e47a03f1afc95b397203)
(br 165
(pk 8 34 0x769a32c32e9e46e290962e89d6f92aab72277999db631709ffb0c3442d1317ed6ccb896d48b1b942531314721b13c95fb0209db87822f45ac3e7b4fcddd7e5cb1a1f04f4955f20e06e2f7ef90158f6a157b749dbb50025a6b69aac931fca00d50f98bfd98b7689329cd9c18f8bb272ace793ac7e757ef3c6907f57b6cef92682eece950d4c7d63ed2ce75b8955ac6b12fda623962d0d0e7515c4fd92a81f436df4eecf2da09a2f4bbdcc48c67da860d45c162a81f51a475021291f6a1b16f9f7167ed2ec330f807d46bef2cf8b06fe40fbb5440b2cbc49f4d901113e618fc31e3)
(pk 9 29 0x17e1691a5c9cefdb777c6e05e14f80bed0c1b7026387cc29fcd09ac207c12940436ad89f6e7d15ad34bb36a4af69660f8dc5fa5e70d8d64f1fe9467012cd75fb648fa3ef3e906fff46d38a7fec84fb7ca3373cb712268167e0e5a6fc06616781695534d63973b2cff01fb87a3e8979dfb3fcf4759b3fcdd3b8bf94e29ffee0dffc09d32e8fc0b1378c15adb92e2c6b2461f02c629124a16735e8e431416745e8c724cf9dcfb36a1d8c4727db67f676992876f061d9cd7b36016c5919e0acefdee20df28b94dbf2ab585a758e5fba23a3b1dbcd52eafd9e73869185cb2b7465e75abe7dbb426a6af5060436f9ebf6bf3ef4d8c86077cb253e5ec1bb43e24d2e73e41f1d8fb434da0b4ee43f75ba5102f8cd66135a1bd594354aacffb0b8d36e3a03add3e9dfe456ae3e712945f86eefca25e702dea73f188694090e7705deacf0d53b87c1764bec4974ae2f4aa3905f25b384f94abf2f5adc69f7690e6c499ebaf5017506158fdc6a128b54d1efb8dace5edf97e2e0d7d4425f8b8df9c49f4d78b33)))
(pk 0 0 0x0)))))))))))))
(br 133
(br 131
(br 165
(pk 9 31 0x6556bed56bbf6cb012577cca740b1f47473381c321fedae1d4acbe305cdce307d3f5b7e8950c0b9a9dd1ff787f03d5699441f1b07f0c7d17254d426375fc38197c35119cb6a9a96ea8a563017ed8e4a4e3d55ebf864f027cbdac273038161b66bd44f1130aa9a6d63bafe278dc0bf70ff96dc1aeab9b5cfb769fc755e768103e95fe05a1f49a40764862938c0e0bff80a8b5bbf66b7b9eee990e1faec57656585dfb86a8f13fb2ceb31c5ce8961f9d15c071a394ce6af086bbe02ed65e9164c681dfdfacb2da276c8456eafb482c55171f809cda6b6289d43964ead2059dbfe9139b1ac77eec66cd0c0b0989cd6948721e9278591661bfd5a6b3a6c6d521b9957480ac64a3593c27fec3e3510e1fd14187eea076539a45fe608462bafd5f56c31043e29018258d57e3ec3b1d6e373f0df573ac0fb446acd36a5b33a9fafd0611a1c6f548d779e20d5c796fd0887fee496c8a44f39)
(pk 9 32 0x4f04659174ef2bd212e73ef1fec84059661c2608da69f5f87f56fbc148d7a07591a78d01a74c05ded200c1631fa6807f61f033ab63908fc1fdbd33819ddc3381551f90a7d7e699d03e27d7ce30100c3642f4d5f38e6ffc3b77fb9fb51d715bc063aa0d5f3edfb096b83ecaaf5fa1c9ad344d6b8a4ef7034a95b9d9a1b48cfa56f8161b5ebab1c824f7fc318ef28765f721a1088249139dd406117fb29d99484fed30fce9ee77f19f484e3ad9a6129b17fb43b029439c1da55b7b8ac847fc757c341afd0e5984f084187c779441d57ec4b2e848ac9e13efd4d42c04fdde84f9a86dae3b15be74a74e18bf4a746e05abe7eddb845ce73d3177f60fa9a4aafabd7e42cd13b6a3aad8ec5ed16babeff0c7f1308bdcf659aa9a6d64185f3f6d24f358163973b0c37fdb80b0742b9235b24b6e09763d769a67ef8c2fcf93e2e7ef6aefbfda55b3fcafd343e6ae02bd7ecbac103e0389df87d0fe51f40b00bfbc402ff70e7a6ad03af5fe573f64f7b954ffae3928bf6ad5fbfda554ec32f59a78b4ab627afdeeaad635))
(br 161
(br 165
(br 86
(pk 8 25 0x63e03b4c87177bb2905da73906b481ea9a40e0b01349f96ebd8956d1a5dde75ba027b349f96d4b128b8cb3da187baa8697a4b4859ed568b1e2226de2dfd2be4adbc2205bf405820157cea29433d98217b18d41a9879dcc0c587ce77748fb3ac2171a8befd58eb41fe90b88c41a357bb0b2b6f088bee32b8e6058e9b816dfc30ed8c94f70582fb2c6bbd87baf771b2f6b5169b7fba459cee2b65c6ca870b997a42257d28d46de5a05fa06bced2377312c5f0139bf43ccc19fb90f48a50eca7332f78f21e1715)
(pk 9 29 0x1f9dd41a1fabdb2195f92d22ad3a91a1c1678c061f8d4960f059c64baa00c66cb08bdd0e0fb19965f0f3dd56964d316fe8666e02c7eaa38d2e5964f63c87e90a35fce599763715fa4465b41a998b40377cc10158dcfbc57238e36c8169477dc67ed211c30fe0c044a2cf186a74f62be350db8c743f4389c234a2fa6a1f88b1da67a6579db9694b269a0c832d01149daf63d95c7937f73dd96af34cd6059ec3c71e9731ee699e2d91e4fc223ce69646a1b0d3866b3d9643c1ac1a76b9ceadbd5aa067b2c865ad41e791d34c5396088fd045f0918d5cd858e0f6de191d3c452414319f1869f77f43f4337aa0f235aa4a0d416118aed95f8be1b14831e347070e997541ed917c579d4a11281877d2659981a86d8ed350317d8466d93db6f48b5ba110795ccb3712a7714a1aa68f94d243bbcea7d66e595a6e0d51c373787bcb5934c224f0f278b2f781677f19a64732a0bdc5466c25c50e270c83c236cd067155ea6844057e2f8a58e76a523832f86dc8774898a59ab7dda7da9a7557a8b66830117d8e11d689e151be502cf67917))
(br 135
(pk 0 0 0x0)
(br 117
(pk 9 28 0x2c6947ef775f8547af04f52d96de455cfa9697747d697755a2f9d8e6f233a458b273550220a461079c626cfe83d63568cea2c5f1e9d5e0a458b2042bde1d8ee3493d54326b15e6c3b4fe167300b7542d642e27ab5a4c40cbe2ba6c67a320c355d147c66e098ddae5d13cf7aa26d65e9a4581cba1358caaaf079d39929c64f2afb8066b8eaf6b4ef5ef6812bc6413a3129d8e64a154d8745c4f0efb804fc9bab064d8b300c6c6e13d25a09f060584dceaa371d56a162406cf3534107976c295c13c4262f8dceedf81e2cdf9043f7d83520620a530a87d0f83d0e3d1d46c745c10d3a8546f1646f8343ec9b23d7bb80e6e01907dd0ad6f8adaa7956f81f9f078410b9d566be378f2742aeea1c6a0ec2529fb80695b5f863f5a1fe34a9b294c77c0d0f03ce97e0e0bf741e87c386e030e9bce34faec2627dd55aca1ea5339c4c6f03afc746a1b8a80df75e53509a6259654f8dfdf6f06a37d209eeabd009d2882c07379ee1bc170e51ed39c3e5f80c3ba528cbae4a3a3b775de03bbefc61073f01d760083fb874de7bc383c370196c3)
(br 159
(br 120
(pk 7 18 0x55b8d294618f4f67e3789cb30ff2a6a698746a6393c2af72b62cc26834eed6c9e9a9a78c27f7c7e4188b2cd32b0e8ac22d7135ee870aa165d1e9ec3c1d0c41fa4867e60864264a2b81)
(pk 9 33 0x10fbc8707545d3a5ea52a8c483a3d283ab0c4d42c563a07a5e92534da1cc3cb29142d7a694a7dc731dd54641ab1bdfa9503c766a14606f18af089f3a2b6c87720a8da9b55a7d1b8d67d9b61022ad962af1e0c83eee9014d53697237611bc823d2ccf121bf15c858ea6357a758eafe31f495e486764181eb4037b5465037b3f2a9a618fe1cef0ee2b251e97554f642a0691635ce67bd30d36883ef01a37908af0856671b8a84ad7861951974c134bdb6f08c34f18560c0f0ac32c9d1bceafd0e811b8fc57f71f4362e038adeed3076170a878897a9b4d2758e03ceeda954f4371515d0e3f13b080ed30be513b9677e262abbba5533a652f695187528f43ad30eef770ea47ba732ef78eee9cb32bf5299def11cc44a23da6ea8980f3a2e690981c954675639660f08906acfd2b8ba5dbdcf15f9844c546a0ac537bd31865d21c8d4580d2190fdf0218a8cda81d0e59a8d0bab0d408b095a774d42facd0e1563f743b7dd27882a36590ac351334c2e4f))
(br 171
(br 120
(pk 8 29 0x19641cd81eacc7c65f786a859f9a4457e31f3a55e3a1c06b35223f2e4ef0713424ab8309c6c23237481e8756c44866f07abfef1bcd27e5cfb9a416f209fbc0e691ab8c057e84bf58c26591480b8dcc65aca16fd3bc9ddd668f40e8755afd0594f7719580e28f7a1c5a9bb9e2a98495a6aca77ac90e6ee9ab2b1b062089b1c36e32782fcacb32786a27078f5e45404ce83e12afabd9aca59a1cfc1e737eb1c2ad30b6ab6413f138b25f9dd277f1a1857b441b491d6ced131a90dde7e0d5cc864f01c3c563489a132ddd214309bfe7)
(pk 9 31 0x1b9372cdcb2f4ac765eb59d6adb9c232f4ef1bba31cc7efe31e8aca33e3b38dcc6f7ed59de278defd2da3a59bf0e89e86eea7fdc56f0bc966871f4bf73aec6b69831db0d2dab1b6f61273bc799b3c4b2a2cd77e95277469defa75147fa7e2b39c53ab2ac564d09d667744dd5848ed9a9f3f17c5631cc7a5f56ada55aa1b59ba4b32f5ecd6359d0af64834ffe838877a2b39808e9a49cf43cbf1e886f24f8068781e57f7e5c184f7b1ec03619ac778c0ddc74d584364f4221917a42f876180d3afb8a4e641151a71c03618068e8d9accb0dd16159bce99cc2a599047a8e02c5c1d95b9bd271b98f520678b9dfa4703f8d31f439044e20f08e8a8fcfd17ca05756126b0535b5fbf479ab830a8790522224303f07da21c167779dc659659769191ce6fd6984f1339d5ed201ebc57f1b9cd37be39f62cc3f787baf03879dffd0abafef025bab302a741e225ebacd62b6599ec2f23da3e90c0bef3d3e732ede18845faed0f849dd0aaadcc0c55f0142c4e9b2cf79ee86fb359cddaa2cd75984b6f918698741d65843f9dc2e8755afd234da19561f0e892ac0945b9922d62c93d5e2635))
(pk 8 24 0x2a0165d9bef3980f151b431dd861509abe27b4c5035da19a677d8d6430cd81c750eca4269bdfbc05ad5eeea07fa03d744f56bb4ec241dc356965853e12a06dbc26fd35a479c4327e1bd358278cd59b21812b6b50544cfae76df0d4a36e0937c62798aba0cb21af7a1b55c0212489ccfb9bee82427068fcbd0f049f5dead0182aaa2e82cef3a877383c7e762f44f0aa12cd0edbdb20f2e8ece636057bce703dc0f8c15612cce089e62aefa45bdbd9a503835b2871f936350fc09f61397a415177b))))))
(br 156
(pk 9 37 0xb7392ea6c5dd269ad198cf4669bb442ed4fb29a6336942c2e471caad294d2e91c523b6325841a37328c16aec19282c3f13cfe3a17020b89e98ab4e602f6107a4acab275f904fe02ca48e1b1c846698cc2b4b1e15fec155591d2202d2730b8cc6a477d4ec350ca5c4d968ec95fb58d0b2ed967b027d3abfd4651b72115c822927842527d16aaa338b43b8aea37eb49a5756324b350efe3d0af9c4e253f174cc4a3717c52a3172fc2e8f19c6e9b138fc6c47bb52d59ea8e51b4aac2e13cac541503696ad461e2513d1e1ab4c29779a61a80e57976b39d2e089a63c9e1480cfacb349b9085c8fab198d482b559cc085c4e0f73a7dda9414a3865fb48d462d46611af4ba9b55928d43e2ac3cab1ab64572e806a31cddaad48aae919a5c4a2e25196102dfb1cb5c74f62d59)
(br 166
(br 165
(pk 7 28 0x2718da2270a9f6d3595b8cc2feab19ea4f3bff6655c9eab88070bbdc030d55be6092855635913e1c48ea906818e334ccbe621dee84eb70aac641a59ef7ec2ed21abc866175d9eaa2fd8061ac89ea7978a2917603bc92f82adf2e4b89eaf698bf68f58ebc1bde42a1769370549f693339075650ee70b86e2a8f0d96ad)
(br 179
(br 81
(br 177
(pk 8 31 0xaceabd56e76d5b7ce32dda44e153aa56acd3ce788f7724957d7a793c4ba294da831e856fc3af64c4ace315e38b8bdebc3ca3946b3dcadfcbf0ac382a5bfab4c20cebf6cd5782dfab9cb913a1cd3651c957a5f407db87c8368acfc1df53c9e2ab43add94bb07c9e73bfd046a4e32c674ccd238d474924667f1fb713c41f988771c4dd5adc4f3e8ccfe3f1eb1c742acdbf2ed369a6410189b77c92f5377077bb35351bc031e8cd3ebf5b8543307e6d14b6a698d4a1cdc245d5d117171d7806ade6b14b1c1f3c53edc4bb34c8235)
(pk 8 26 0x62804d27269c7a25d2dcb5062e806bd41ee400eac35718fc233c5ddff10bf8fe825efa8cc6a4c75918ef21a974bd4d80cfef519a0c6a49b5957e445de72f44e83078e4a2baf62e8a2ba7602f4c5a9d0a2760f39252afbeee904fee7198d481ffe7f9d10ac8ba591a96e7d7f64d8ed069f7a8acf22cd181e7f639755f02331a97387c392dc27e39fc66352837931df53e0aacbe5320b9dea2e88ebc13e0d7fa6a9f7bb9c7ef8dc0c7eab6d46f00d368540f99adcd314a1c6a4dc56f9eaf61a8f7ddff738dc1e41126ac5a331d08c6a4722d4bb00daf21c95d5075eeab8d562d13cfe9f41de8fe2d73bc8d572acaedc019f8f44a2a352330b798d5974fdcab8d47957a8ae2056ae6d1345d1b0ea09f4b213c8d26c1c66ee854fab71a955fa887333775))
(br 60
(pk 7 26 0x2a626a625d197bd4520fa1cd3421d4a693643edcb7e769256e4850e5dde57ae748b8c9f2dea8d5352e906dc975229a9d1bc1f7eeac07dbbd57634c24760f018845a820774f1add7a3f3713cb721c6f1383c0f01b8cf63a09f6f57481e9f7512aec1139a695c71490958d493501a01af5caf703edda46f26a032a93c3533)
(br 67
(pk 9 32 0x7d23b7ecbaf51f96e03ab07cd36385434cd8ea3bb743b358e2b9767c1f7ec3c9f251badbe2b974d30ab1cde1c86a1515c6ebddedc7a26bba9b4d371b1de6a96469bd9e20d47a1515cba0faa9ec52848f0115cbab1a46079f92980d3da6d1358e4f8d4374546f34c032d0ebf80d67d0e1513403b75d91ce35c85c7f2500d044f2dc5bcc58d7abdd3e26e95f8ecb70f9771c60307a6c16c497c8b8f34bc9a4de4234d45fc09b70ae5b540f7badd3e3cdf81e16c94e879bf0789d3e13e1d1eea5635227fd5a5368de1a8060f85c3afa3913ccc692b0e51c59425d003071180ffb2a9d10be8b2b72a999ec16d0e353ea559f0d24f7a97a8459f6777ef9a4fe352331680a3d6e4d894fd783af4d0e9fa27da0d3680e6991d6e2baa4dc7abc3ca2aa2743928b866870789cfa352aa762e809a63c66dcb1a271a90fe500e37bd4ea26adcaa2a173343bbec71a937)
(pk 8 24 0xaad38e01eae505b77c4ebf09c3e55392466e3fb1c2fceb734c381f03b2976b743998d48fa0be51fd1d6eee9761e2dcb7d33e4a62df0fd765d03cea5b43a441f7ec2a37a6a1723d581f65166afb89e71afddd48183c1ccc3a7a15439ce553a0fb72b747bf7b791ed33d91c2e378ad8e0fa67208de3744d036a5b1a68d03edc46e34698833fdd01cac19c1f7d1735bf884665d47929b6f8deb723a1c2a139bba45eaabf68769330cceadc56c7370ac77e5b7f4393c4fe9ab1a9f5))))
(pk 8 26 0x1ea52ff3ec6b7b48cba35d78ebf6c73c8e40a9fc27d4011a9d2151cb9d564737203ff1e91a440f1a91cd19d87123854351a957bfc3e23c712e2274383dfe910277d5829ef15b59ec0f88dfb1cb9c75285354ef550eeacb4177d48f1e177ed22aa3a39169ec9564012c8e2a263e170f852ab2b71ab6242eff2c83c47559279d28ab1c43e3b81f2b9fe230562915c3ebd08b4f85c920f1baae6c38fa8352d227925e40365079d4577fd78035d6cc3535a871d1c8b522aa7b83)))
(br 165
(pk 6 26 0x1f34d8d4d58e13c7728065f87953157e81586837f08877b44d1fcde2182c7113c7211dc56ed2f724617471a731011943e0e3fa49cdde6b)
(br 171
(br 179
(br 101
(pk 8 32 0x348077f2780b09e071e68f78cd790f94dab3be3cefd254cb486dd737709018abefed1fd0ea2ea87279fe1de296cbb07db7929b35c6ab1ea3da5da6ee125dd3e275ff7cbfe736fc27ed8d4d8066cd177d9426891f89c84ef69a7c8f6e1736417edc1dce1e38f089e3f28b4dda9f2f52404b712fd85cbd6084ef15f81fce3b7b1ec698176ac63f0b84b5d7e747680c0b39c3e2785c4c079ff8d0eaf559a6a9b9c7eca02c793a955f849e26eed743aadce032389a17c739c5a3c9d377139ec6f098c7e39f610b41f9427c3898e9613c8a9a41f1384d941ec750320a7edc0f6983bde84e3ed0778cfc2f5b1a9)
(br 96
(pk 7 20 0xe75ba7ddf42788e8cca22a8347e738ea39b7a1c5c13fb0b5ad92248848e564278b8ee38842e2709b1a7388d6e0711da65bf687c0bd17eced438e4233ed06c5c21fb1723deadd06f707dde3a1e5b88fcf1e693b)
(pk 9 36 0xf1080e0f0989b446f5f86a3a87d2e700f56afb703a1f7a2684808557613a44a2271acc4f7699ee8221c3c5c5ea17b83c3e3520b84cbda20fb9dfc7631c3d7a46976155797761ab48698211972bd7bb82abbb72bcfd7e07c3a5522289d6acd38fc61f82c5787b8c7ed23510da0e74f70d4ded915b1af39def10ea09a6016350f87e2e3520e8bbbe0f81dfde4d93f8fc823977b4bdc0eb7330b51d3aaad36afd5b10d7f69c67d4fa6a0d43b3a0fa7dfdce00c544daa7c61b7b9ac6f1fa7d3523d589fab09db80e7f16aefc20ffbcf4dfceac77381542756ed320c5ce3332acabe30a81fb76106b8e171982e835b003ab6346f4d57a0f8eef18e8db0afd0e150988d00fdcd71a9564d1adfc67a400d6f5617304f691ab63a0fbffb46c99adda4fa390f3d3bda45a73bdc0617edc3d378033f01d360684d3ec38e33d4a8a8350b6473f8fe82698d48cc01a41db89d0e156e25dafd36a548d2acfc660f8f4ff3ef770f5e231f491a87199ffba28d5e134c8e01b9c3c4f8f)))
(pk 9 35 0x2ac35227b5c0a5a6e34daacec15d205284acf52032ace3d2b19f669adc2a3f3d48d4c8c92f2330d7bd40cd77be920909de7a698fdfa7d4f8d48cce6389fcec1e74bf43d019ea50b208e2698fc667f4c4ed37235030d93f83cecaca4ab7d857fb0d8355b90413d5abc6e972034f8fcfe3334d314da3c0193c3ec23a04af0ae3f2855bc8fc086a0f19890efab09651f8bed5d364dc79f639613da44740de8abef0fc2a7f1580c661af68cbab2ddfa916a06768d47748fc7d698d4854360ed097a561ab9dda2d5fc66558784b58ab010e0b728f6dea348b3d694d8ab1a8e2bd3d4b8db224660f13cdc8572ac8351a93287d1c55899562787c5c4d83c2b38c2b7780c8762ae1f564d93de482352333f87a7f470b856ab1ea4e4eb0064f6e2470b8d49eca5943fa100ceb0789eca1a9471b1c601f7b2b48cc1e6291c5aac6776adcc1271f7a6d0b23add3e519f9562a330bf685614bac227d73848f47ee3239fcfb1a91985d944cecb2bd511a5fab7ab0064dfb958d485c666c8782bab4d839c6fa77f380b057de7c5907810061715df884e22e4f1738455b7b84c9e198062791c2edc47612da80327ca38c56031a9038cc2ecbda1f83))
(br 207
(pk 0 0 0x0)
(br 164
(pk 8 31 0x568065c5fb1e0c31491c24bbfe43e73b3ffb5b957d557b9439a8d0da48756761c46e1dd63016e55a25eaf871fd844ff33555e9e838bf6ca2956fadc66e63135a16a2db782b864331d5b09806150ed9b56c317e0caf489572b290ac45fa5f89f6e69149fb34c74101639e9557f017f49dc34728c55e913bdc6e156340b738e2471ff1dfa76115bfa9a6107c78eef8456f565d091c5ee2908b6f56d36adc03277ea55356691c2a15fa9a6bf0f11c6c3f20d4656270a8087f3669f50786cd27131da607d5ca2ae18ddf43c4ecd3016de4108bf4f5159f3d4fa660ce4f41c2c358f1a9)
(br 176
(br 101
(pk 9 27 0x13d6af4a3deeca7f0a8bb16c74058fda55c9e1539ef1e98e94dad4b1934d6bea02eb7a47eeacfe6ee2700c2e69879563aad15dac018799570baab157559cd1e1ebf752a8f5d21ead00c470c024ab91f442f0c4eca7589829ef03cad0e757d2039d6fc573f81e23864789fea48b9a464799c25f460f3de13e1ce30f1471f5b1b20b6981ee76b0062628c79ecf13abbd5b5563d6c30ea732310efee75331d0e029b3d8a3d5d75ce75aa8f0386a33d89e11bb57e79658f1d569ce0c0939489156a12f58d2319c04fe39ba825ec52310e55622559560cd31e911ea460ec76515cea189947b070f3be8f8c227bdb84c6363ce990f1d069d4abb74a90f8ce3ef6515c54119c7a48307f7a8d3efe09a198fde6e399a61a54eaa30c4571c98f225c8442637652715f0cef7f698227e1d08cab0ca3875119c9e172d1a9)
(pk 9 28 0x17a8e422b702c6d78c3c667b9c61e7356afcbb00febfb21695bc32b73e47a1898f50f696590c19eaf75b9c7fb091c9ac268e1af8c0bab1fcf62e2e8e386b720fec1c78eac66cb14854fe0f01907da00b017f1bc420386c71a969871c3d241a19983c2e470a5fca27487ea35200c473938bb4294355b9d180b0b81c6e55578dffd22111d1c4e31f4fdb27f20b499add960f2d072551fde9839cc22ff60f1cbf67b148fc36e7a211ae2d73ec117b90ce1ca2e30191feeaf863a95c39831cce22a93908ae69bddb3419fb2799cba90dad2e4c7d5b091f83d96173d86d3ef708b1c4a26734c5714a0ce84c06dae6e7f57c305e6c1ecb3995574b48721e8c7edfce2ef90cb57f223fc9e2baa9f53e117a8e22734cf1208a56ee72384f2fe8dfc51fd8e274153f968fc5d171a9c728f6e5))
(pk 6 22 0x14626ab2b6f1cab42ed948abe3530c0455862ac7f185c4f5bb7a69bf57873ae791c746793ad557e17ed04a1219d3986bbc9d2d))))))))))
(br 135
(pk 0 0 0x0)
(br 153
(pk 0 0 0x0)
(br 131
(br 157
(br 111
(pk 9 32 0xdf163f42c7219891794ce99c95dd2da9f63873b2d70d6544f65027286a3b454d6699596871fede04b72f9945c5a556b67812d6cf774664a9f0b835c22d316044f1af350e2a884ce54053eaf56b1db2cdf71312808cea274c6eac6a2d0b6b877534fb1cab43394b245a516b67885662f80c75825acb68b452877ec75de9633d8bc7166d61b839f5b24b2dbc61c849587e020113ed33ccf33308679508c43b215c056608cac1b330476a6cf18720212e3a6807f713d0edaf79d29b5eaf83f305b92ca4754da8bab424761b19f24e30e4ac363fa21660253689d14abe3b38f245613ae06a15f1b2a16b316a3af7096b0dd4b0cf70032bab44f3675e769c8cbc7545b710e0a622d2b678567789e13edc037195e19c6b69852b94cbb7cefd73bf6a5bc39c66614a58c40e19b88eea06590b5d452b1bb44862fd8f77792edf166558c639f929a1d9eb1e1acc0dad4ef65c20d5772546cab6e61ab6bf655d732968acd62e1f92db266fb8cc0cb99467c31d6b52b8087477ee014a768b5d4f7ef32e2c4b5bb4c864f2b5)
(br 114
(pk 9 27 0x9e378872a0e13f1d8a33a889d9a379669f7692c4f108c9ab2a64eb88688852875ac5102b313e188d09971b9f80efd90ed455b708619f9e87d3f35e585b4d0240d4391af5d911a423e9f8268966c3941acfc678ae918dd1b9fa1d543bb45285945a4a27b0a5c044c6792c1c4f1cac625c38dc0475fa6b026acbabdfb0098aeb0dfd494cc3b04dee75b59722f9759efd8b452024a1fe113d95da2365d96ea5b413d6c052a135111a6b0721acdfb0eb85ae940113cd04cb99a4f1acdd96bb1f403aecca67d65134dd0c7a5b45dedfe315b06713abead5186427e3d5f846a99abf35b16260ed1ef8cac7865f013b5e51fa5ea9b86597aa59b8c5fd5c4a5980bf63b7a1bdbb6a21d683b0eab255e1208f16fd93c66bbe2baf58f0c1d87454d309346edabc875d635e5c5f8717)
(br 93
(pk 7 27 0x932eaf256b8f5df41ac237bf2193d9aada1c7691638864f0ebb4c7cf2bd569bb976da92e6f7e13e4486268713b08b83a071bace6b1990e5338c267ee09bddfb25bf58b015dc3b2b50dc6c86faf52fcfcd3)
(br 113
(pk 7 23 0xb327abddaa2289d559f04e6a27159c62550e5c961b1c55998f555ecd0ede8b3131664f13e5bf2f4877ee301ef97f2ec347afd884ed10ec754346714b3dfb48d52fcfc4f1358f8465e34f826c927bbe1bda864a7f1d86a8e8aeb621a5f2b8f570ade4eb0ea5c958b7ec76131399708fc370e0d966daab6629048577)
(pk 9 26 0x15525841ddf00f2e759b7ef51b8a37f6715a8ce912b156546e59905eafd15a97e97611bafd62fbd9a00ece3dca6983e9d1b9295f85676d6fcc52e904d6cd34d776592c2206609e49ae18d69474f06bc37afd9a8761651dd7134ac330342ba2d963aa58d6245597b3b164f0197ab672567b163b092cd7e77c33bd2cb26cfabf406b6a18808267d1b537258f4860506dca09026a81a3a04eac9679295cd9ef80566268606dbe0ce3d1389aaae37eff51ad0c7a5d92fba2ec5db5d6605b136101cdc59e535af7c3d25adab3df8f526a0e5cb0ec84c7a03b1a13bf20bf6daaee15c626626ecef55f88945da024afdb3dae3b018fdd13fe3329eaef48809e4527ac3194d2c7ecbe33ad0e1b888d82b03dfb8c07d9f70133315ab34fa05a255fbf255db3c96567bafd7aea15a9b996ce1b2c80bd42235b4d081c52b1e92ea9df0c03e32344f016121c7)))))
(br 165
(br 121
(pk 8 25 0x1558efe4ae51fefdfe3fe100ecf68d3c34671ac4b5c27d9ba4fadbdb2ffaa3fbc84adf6a372dc163fb6f3f3480cef07fc6f71b80d6e720ac373fb0adefc1da5869981160ecd256cc69d7806339772e416d2a63ed72787eed3f9c61394cb3ec21597c6bd234f1fbe0faffaa6b6b85f11f6b342416ddf61171fd95a4af071b14ddbcca4a6b1349613f6ae3052757efe6de663fe177d119dee2d05cffae38c9fdf6ce2c56b16cf27813ffa45b6f0167b26abbe2e5512018167919d6cc68067dabc9404608b99495b257df86d9e4f154be63edc9a613958886f3e678adfb333645f93c5c676e058d613c06fd0113b353fa42b02d7e02fe1f)
(br 117
(pk 9 23 0x1d4a2753ec090e01aa75a895c3bdf15409c85705848f71ad160d5a78d2a916d95032e8acb4d70096bf857f94d45a46159ffbc021a9382b4684e6e02eac1348ac0589b70ae5b89f9096740b56c5c130b81dc65dbbdf27f411fc13f5c7f0b84c97550e271cb0df84ffd9ee7882e5f1a82eada1dee8206a570b8486edc7ff50acefaadabdddf2ee277ed5b259dfc605d4c7315b7ee34da6ab89c5f4ff78492b6e3ac24b0d7645fa344f2636e0aea82c7f3a7efc154dabb3f4846e571bdcf7b7371d217f98615b485655b71b83953da95e74fe2aa883b6a8d3b50dfb58daeef8de55cfdaa8b94476d1076d5e9a9aaff8213d475716d1ba1a9ad5dde4efb355f9024135f55e0d6dac172fea8bac14c424ea7304f8213d28ebf204aa9d0e84ebcae39fef161765667826fc9e13c0804dd2afe92cca2e43018161b3485c86edbf28b13c081615e792f1873126e2042ecff92fc2efe1f)
(br 113
(br 114
(pk 8 18 0x6f15afe272abf13c22378ce4b2a89b5c0b3f28ab4f25cbbe74c4e6289fb527f24135f992c51bc6e3a279d313bbeffb704f0d3eed66bbe4fbce13e584c57eb6fb6aa691a2792db824f9beb602cd7aabf2344e371d13d5b3a6ff61870a612e5b2e226099516fc99206ac65164eb8223fff1f255cd7d375fa4b655c92e49e0b56424c51fe104cd6d73728b6bdf2b6ff5161a4b0e2b784ee5)
(br 111
(pk 7 21 0x6d656187eaabceafd8e84fda07d53a215d2b16fb94f27584f5125bb4fe58c9c561377abe05e380b6d5dd56c4e43678c1aa26534ac05ada0986d540b5f8c2738cadb55baee2d0262bf1add2a796bb5765c2093ba657d593ddebe13f0816ef09c381f6b)
(pk 9 33 0x1bd51392e509eb915b5f84143daa6a13d110f6b9e0b6963593d3e2b1fd557c95f45f84d5e46ed46e9a8fd3ba7de0bf6b19282de57d77dc627ef03bc9d3ba7ea8ff288d377d0c0c26130e5fbc9d61fdfa3eafd6367a7dfa37da9c6260212fdb1794971c32b8a12035535359046e1e227be8bfb509e263f95bbf6e5faee1fd54eb2350e378dcbb976e297e96fd1fedcd6ada6a279d2aafc234884dfb649ac4e27cea4fa58c13f13ced3ac5ac65bdf92e509ffb2ab5be9e4eb2ee37950b893c866793cd6af7eeb46493ddf15db9bb9e4535fd5b1baa2c07b4ca7e378cafaa33e1bbbc6763a8939b514dc95fd558c24046f2a5dc3e04ed6c70107dfb15c78c32a89257b4753e254e8b9278dc4f7e1defca1b32797164b5dda871dca2b13a6bdd2ee221f84c1613a1d9e7f1d33f35e770ea595bd5ca3c679638606026baee0b6a9d34d4226ee2735df8ada7ea90416ddf012eebf3cca98e0b5be10164d70a1c6e6b5b89c4f1b)))
(br 105
(br 111
(pk 8 24 0x5525ba2553373cbb15993b8826ca2fdb8353afd8398fde15dc51ca63602385dec951b48d8663ada21e1aa96d08bbd76cb3f0863f076ba094d3ed313ad06d9b5c0bb709b3ce6950ebefdb667d92354eb11a559892ac8b3ab90c6756d359e6e256552d218e0b5d6378807a2956b98e26043dc1ccb1aa352a8701edc86b697701c6cc9dc4c978809485a6e23c4fc5f0d8e8461186ef3a91adbe2b6580a58612b65a3409a352a6dacf48c97b8b5ce2a1ced3f250aaf0fc13dd96dcd73e8e0808eb6e944ae9256aa965e514b116e186cb27e0c4eb5543844b2fee9c0c52b180928b418a627314ac76e2425d1550968d7837ae737ef1655158b786468cf9264ead436fd99ae329a56732347e9407ef010f87da22d6b)
(br 120
(pk 4 9 0x7eff696208c61867703099d62935cb41f)
(br 216
(pk 6 16 0xbf071f80b6bb307015f9d2feaa54ad551331fa261f7134e60ed74a80fee1b1cf16fd8b7adde469a35e3eeae03aab16eb1b8f187c6bf190c62c2ed16bddb92356e0b)
(pk 9 30 0x31aa0910426c933eb4b69aea8b6b24aed73f1f5b78ae2dc58a20e513a4adc8ce75bf604648c5630916d155cce1b3ac267e0b03f0599cd6bf1587cd2c957c36e2795690d5a4362afdcc070368f296e8806c86974047512317f6cfaad701d290cb70988d377863770b64a0e71905777ece3c68495572f704c839a55f5c2611695e4f85bf084daedbe9b46ed556fc302d8f9a5d63095cc56df6b8072bf0c3636aac6614b5f80c38246d61ac9d3f6399dc58527eea9d6cf6b955af44748695ebb9144c7d5b55ac1dc5bf5243dca46fdf7c6e354ad13255f95bc6f577cc50f80ed24a0f9bc6a01c0994c07c93e9286dde0893457613244c02e2cd424435259abe351ab7678ac8625db94d9165dc1fc9aa1d5bfa601d86b3eaadde9bdddeca873f0d8ca96c7d24a20adc093ab1487f145bd959a4b2f80b2b9d6a2d21dad21b9994b71aa1f0d016e30f8c9074a6431b36b8b188d605abeb7016fbfb186b24879e5d30d290907cd62daa5563a7de09ac24e7def4dfb2569714c706aaaf515839adde1b01fde54ed1d02d3))))
(pk 9 29 0x43324e9892625f279c7552a05ada6e2e3a695e075d8036eca597721e3a7ce3698eb0b4d4c09863109e2589371ac637284c22ad9debb98a545f613edb84f359827502c723ab73ea181acf165e6918f699474b7861269b3cbb0c4a35f2b84f04fef3d40325ac6cf76a869cd6d7b89d3f9427aec740b3bf0adcfc07c9618a193c571f93409b6412095ce915c2e6880d924a04e9364070e555fdb8aad6181ffdbd36492be8878669abae15f3c69511f8915d92cf3a9a43eddc120e44a6b946e2f8fdab82dbdc0ecf01c06f13640fd1ed48573a175450e24035dc6b7593d8eed4fa3425abc4ead872c108c35b8d9072b93ee35b47ef1c704392d6b8eb6f9c6bb17c279ab80dc6fa433bf65ac778e4aefda0dae9892c5ae066ca7c2695134525bbe92d861c87a4759da8698d78904bb42b9486363262430af555f04fdcfb8e5da1cd6b19f84e752abee785db3dc754e6b192c38215d28032c64faf99e127325abf66fd9ac1dd63d21ff9)))))
(br 170
(pk 7 26 0x17b0c56ffc97b881b5e185d6331f7699d10cdfd6eab625758eaa965e3f3d83b17433acc503965e7b1fadf3c4b572cd221c62ba2b72cbd2aecb1b85ccdeed5ceb2cd54f6c58fcfe7d7ab4f78375e8b25a4a5979ec74490cadab966915d)
(br 101
(pk 7 25 0x10648a51695bdc5a4966257935ea212f95aaf0f931cf2f68898d6db2436e34a341f137c12bccf87d78657f6ac620d552398b5ab9d2af51bbb5ae3a2d3accf87bf59ced1d2b51a45a8343bba3a2b998ad485def56df7cbf85ab2f1f813e187c5c2b57b6389)
(br 185
(br 103
(pk 2 2 0x2dcfeef)
(br 85
(pk 8 37 0xd443add53c45a591bb1c553f9d6a2d900c4ee33321e53c46ec59dbb433cf5f805fb86d0ebf34c6ebd13edc058b60ce3f93279c42bf739e2370d452b1b35dacf0f80f84f29e5da75bbe1dd102c05bf9cf0ef9638b8a239249d6c5bb4b22941ac61f0201c3641e2d9ef1563333a4321f185c353ac861b0f9e27cd6d8b63fec56a32f190fa957dc03656b56cb5d537ec25ef152361abf1bac6e35ba8351330ec4c74eb21faaf44f77dce59dfc05f690dc6f56687d8e788ad5dfa442ef7b)
(pk 9 27 0x4196fde252ebf8041c3fc187c5517ad9de4f2dcad5a44ae373a0c3b7f03f7a278e4e35b89e391d19d5bd5aca05a0fe4831dc039d87715ae481f2e8162e3e43694055f15a89e3956bd61c42db35eb2c8b3c65ea6a4602832d0ae1702d7aed3a97689063948b2bc559d233aac62fab79754405eac9d703bf055bcfe1a975eef56ca16040b1d1ca47f60b506e71d39ac6c97ec56a02f56cafceea807289c604353931ffd84d73d7945cdfb3b56a7d5bde98e6f29c16ca44c7c5f5f9d534fb41b5c6b9d9694dc90312f90f5b6bbbee30bbd37a82c98abdb79645bd2356a455f1d6b8b54d31f6494d755fa0dff5426355440b071d0bde8271ef3aab64725c8161a87fe79f2aba6df209fc605e927edc1aa100d6ce757bd31e9c6367f018e32503ea1f06a03e913c7a78b9dc67f0be2ebf29afdb08d9544cb7ff2dc4fc90c5fd817a83f9f0c3b649e4959e918e74ab26bc1992098d57e75aa2ed1128ec3e57fec56b8b33)))
(pk 5 13 0x16694078cecef0f9cf6e1d9d35ea89e679f803f70edde662b569))))))
(br 130
(pk 0 0 0x0)
(br 170
(pk 0 0 0x0)
(br 138
(br 155
(br 161
(br 111
(pk 8 28 0x40296b2755e8ebd63d7ae4b7f20fc13bd1f365cca93bc3e254e8c8971e73e78fe556ba3ef7079ce18428f8ebce261db3ce60f2d06c3a8dc35697237b0a6a07719850fee435911f131eee6593cb6f6bb570991f4f92e44755e19e496d741a15e92dfaccc0c8fcf2f58fe0181cba78deb23ece90e3cfe1b3d75a5b4591908b9ccfaf8533e9e48f92d3b94f24bcfb09abe5c9f4f24b3be1c22e7076df032479dc382d8b7dfa86d0a6adbd6c35ee1e43ee4834a8646f0380d7a77a9e0f3f10e47c3c22dbcfa8f48a9e14c84fee70384d7a5ccf8c355b5f4ee135ee5a70662667c190d1f05e4447c0884efe7a6a9ef5a5)
(br 174
(pk 9 34 0x32d39fe8bd308d35781845b1d559e33a0ceb01eb418e0f7e03bbb846137834eb1b5354b61967d3ca7a6a8f4b6974978e75c8883bbf7d6a6ae729f29776384c825be67ac7533dd951ce34fab5bb8cf11b63cb8d31a7e29e5d14a9a2e96f1a3d4594f15bc7b7ffca38d3fe5516d225dde98ef28725cdaf7884ef35ffc63f5af4efcca23a701ea64be34a753c52c68894e2629eb4fd8e3fcb2d7a22def1432836545b3152b0e7792a06fbca98612dad389b223cab66a29f2a3bdcf7718d7ffbf238fcbfad67f38eeeeb018efa78ddeecb7e8fc961116a3d4d3ca5d0e90d4fa4426c6e119fae94bf21b4436c8caaa8b68312da2253ad2b415751a0f29e53563977171c6fefd304f27d916cb28653df91c52753fa6d3fcdc7f1892d0e091ffff084453d06134effa6a3c1997ef1827a60ef79ab1a4beb07f53b81b0d16a83782191fa5537449dc5ceb6130fad3e1e41bd63f80c5c8ba19e851685d8c2243ee14ddf4aa6a9f78184598fb1ad735cf4eeea3099e0f394f0e9dc56bfb9d4617e9c067b84c7dd3e787dd38c8fee37d30de9e4137b9f9845ca35384c6f2ee51ab41c7feb39c9f7bc38f585eb0f33)
(pk 9 30 0x3fd69db34b689d4d119825d6355f0967860d1b3c1df1ecd5f1f999291c53971e38f1e65f9d8e09e143afc53bfd07cec23f3c8a46f2092a191c03a7b5c56bfa1cfb07d0601984fd4e08a8cfec29104d06f0406021e69e9e3f4b9c6a74180603ae16fcf14f1e973eddd668ff2801cb1ba7def4e332733d4f4720cce1f91d2f38851f1ffce7f1912cde5712e73a5478b7bc96416cb8d7e4723e73bf8be13d385365431e87984370da5c5a4b94bb8dedab5c5cef09cef5f8dd638f1725a77cc4bf3fe1b2d9aaf84bd367de91fca7fe397ebb8d9177f0476a77e34b1cf86e82072b57ac681f090c73a738a90d7fa9a7ff39ab9d9fe04676c90e5c5df5c2d39f1a14d8e9b2cab65dcd99bab5b519c663d63fc61f69d222ecba19c66e63ed482f7367858d470f4737b8f67c971732f3b1db22d5fb8d84fe1e2fdf46647cf90b081de40735f1a191dab44e33418a787ee56e79efce739f9ee8e7fded3ea8660edfc0f854feb)))
(br 111
(pk 8 31 0x15fee39facfb67b284dfbb56ad6ab881f6e9aaf53e73f1806d689dd2a0e3c0fc3585ae398fcf29dd7ac3220aa9fd66607c095e0f549eea70d8fdae731d012a595dd1695ebd63ee7133d60fa8a44b2e72a4059a9ab09d59487194b03d0efa5523f3de08cebd0c8ece6a6827bfcdb25ba6251423c48247659121fbb8c92840190bc8430cccfb10ba807660ac7a535db3438990d1e14db3eb48c11bd6672450c52cb4390faeb20d9e4b2f5b6449225139a73ac79aa1cde9b7a5832a910d6bcd9e8f8118311947de67884ceb15c24e67516a0c74760fbf83d47cfa4b67a0d5a2d1d0c8190fda90ccc5d4f)
(pk 9 32 0x1ce68c3115c96a77f91fdeb758ceacf1cef5b3dded73321a7f0bfd294efeaf1682e522b4a75bbdcfe116f5d192894cceb3b579e4e9ef4f19c43d701b5b2ff2b41c07790cfd6a7adce6a703e3b1e1eba82e5b06548943da3f339c3bee0f5d4883f88c72afbbf283d5ec2548b54f7ac571e810081c2ea7abdeb1f8cc337997059ca1cc79d8ff841e472e92d6e371645de6797ac1b3312171d70a4f5ebb29cbbc2a7d96fe68f865a22f557a19894c7357a89821fefd2a42b707a9c07de741de74709de43f390490cf9efe6a7808547a778c7636fce8b2a77818458ce0260b350fdd0653c3e270ecf3b31ee3399f98660f3d1efdecd038b9bf01866f341877cf0e7bafcb880672164ebcd06271ce51cd06872f460ccfb51f78089db31cfac970ea5f2b34ddc0423138cdb5147dfeb170e8481e133e9a972cd7981c4b99fb9f58e4207bfb6452138b91d942a3d01aa0e729fd7e4f9d48aa91debbd0129affa45eedab66af48c82071e9b8cb0ce5eb1f5fcea7ad2bcd1f19)))
(br 157
(br 166
(pk 9 29 0x1172eef2c9fd4ea329ef403438cdeb15df2ab799b3022d4233c8525e83c97ab19a4624bdff16a118ae5d557ad128bec0e5f2334d8914a8deb44faff6d405eb2cc7b8064a8780bd53658f7744a3435ab98aa322ded4b319d5956397dc79544b97a6ef37b0cffe557d92e736700cb2337adb53c8462b8a9f930556a363e59d56a319a6c037adf21b2a49a2aa9d1e7f7cbd8a81ef032e2f5be42315d561279af3d4f6424731f08c570075e152ea52bd464459b1a9a9fc1cbc955d7ac345bd3bbf5233b6a5dc2e21e7d5f5f85b56ac9faf36bf23d2544587b1c0e510184ec529c071ea9fe5350438d95ef07e362243bf83ca2429f272381f7e4abe40607d796eaf01fe40323ed58fee038842f2aff7783c42faa75f9c51388ef301b1b95eb156daa6beeb71e92a77855d1da87fbfc81e11691555798a5c8de9a908f5ea66c34879dc0f555dc66fbbf81e879f3dc1d8e1c8077e488e47ff9f58f908b57a773fbd57e2725d2dd5af47aa70f1710e5d929cef0f0e63c7af92e859f9f73dd1c033e457f588ef5bfa8b58da55701eaafe65f955eac54198e423a29ab1c2e596500c39bd304313dbbd2e7f2b7fd63df9d1c3)
(br 156
(br 178
(pk 7 21 0xa2970f655bab42a3d25c6eb72156e7d53a90ce4ab1eb7486921c9492efe7b0f30d289594b39c9abe784cab4e873d82f1e1d787d69b011490f685d390aca50d4ea90030fbb1bbade9df2845b3c922a7b472b74875402564b68e07fafe497014abc56e4b8ab79e4671bb8d93ea5e4e4becdb5ab)
(pk 9 27 0xab07f565d3f972cf314260711e6b0c27ca67df8ab877ad7fbb7f8b37a7b19419878dc33d81d3509bd6bf1ed73e62cfe687227c93bc7b66cf57cea5d3f8cd2211bfcf6bd7a6f589e9c392ce970a9f6ddbe42ea285965ed9e4201f8ccf3be5c5d8d568e285d09965556678fd6e66798ac32f51e793cf3c4fea1f70c67024a85587c3a2cf33c1c07e32ed38861e38ccbe5c22cab757a7aecd4fb3552dbbefa473f92d6e116f90a69f1e98f87a874d0a987d59a5b9229567552eb3c279729fd4042f9413eae9ae3908260e016f64a30f0a77668557727f6a512a5de3054d5123975fdf24b59c2e79998eb0b04e3cd90f1e71c868403c321cee9779b1d2994262acf2ad38876bc60441f954e972e81c97ab18687fa986be4085a9992f86544307308b7c3c270e0a9d986171590fd5231cbf4020b81b2e8f3e454970b9b92f9e434243ee90d4d5dd4febed))
(br 161
(pk 8 27 0x3e47d84ec503a16afb64c201aa8afd17f23cb8c2e276e63e880e62d6de611578fbd28af4fb16f00dedeb308983111c36cc04f944ccaf38651093eeaceaf58aeabaebd3bffcc508e44d709bacab43a332aabc57ad0b6cc2bd13ec0e62af4251e11d689c10397b46196a43bbd542319a8deb315440e6704ccb573c3e5475d656555c6428767971315eb7b8ae3cf9132adfc48892a582557d33dd667ba9affeb742333ef40e5d0eee57bbd67dab7e57a05746aa1deb09c7bda8e9c4fa5ab099b52f356f7cebbc52ebd319cf37cc8a9d5f6cceb3c543ad2b5ecd712073ec233157a5481)
(br 188
(pk 6 19 0x8d9f2ea2a714a8f690b759763e59e46a2c97116339655a62b3ce429b19ea7a19e6c2a862d01)
(pk 9 33 0x86af16f78a396baa5636cd0b0e4532233246be4919c86b211956c53cdd59e008af56078f5c6079b3eef5fc91c47b728c548f4920c36581e3d170867b5fea0ae2f94f9089588291b745a922c0766437d817b700cfb2c8ef51588c21d5b8c8e497ac2f5f2e559241500cf50f5fb8cf7497ad9f5e21b72bd1cc56565b664fcb8ace49f55ae8033bf296cbd794c1e14c57f30f37d2b03872ba79c3518f386665bc787a16fc89c2af59750887f22e0ad3efa0acaf2217abed144935603eac1520fcbd6a2d8492479e9d406bd967c8b99b94ab5d0e766b29409bbd52cf01bd0a50de624eb1441d9aca7db5c2a519516a3d3bab6f58ce7548b3eb486d72543e9c951e72bb32af5ca92aff5217ed090e68a172e76a8a48a26cf6cb948f397ad885cb92fe6362e81f564af996a3cc3bf6d3429535b69da6daab2b98d7dbe4f315d563aaad2e7f3ad5f5b877038dc25fef92dfcc53dbde7a83b891d79703f9a16af7b2bdda7d8f1f4d776d130439a68246c664bf79f6422b9aff3235e9fe9728aa6ef57eacc526dec92bd6cd3875f3ad3cf3c4a295ed18eb2b59b94ce250dcfef93d9525d4bebaf4859eb367)))))
(br 161
(br 109
(br 125
(br 159
(pk 8 22 0x1f22444033f827f4abe062cd34598714d0f2f9b9192462d9d922f23ade86092a766b561b7e1e1318a0341bde3c5e8e67641b1e412f7f4b31f8781c561301c07fe470e677a4c68958f0f63a0db2125984ebe1d5fe7d3b57db21719d7aa6d68ad3b1d60ce67fa32a9b2bf2e27774c5638691046aad97f8ccb8b1c3488b23f19db3367776e2512d52e2b0909bd33ac75dea8c9c183569d)
(pk 9 32 0x1f0e1ddf89d8d1821db5e6d5a113f9e31e7a67f569e4f94e70545823ff046fb19d5f315072d8f98ff72a8de1181cc541a8cb91e1f23c64870ea1e7f6bfc8531647eef01b1ac73be5cf7273dc1cf71312f06df81e07eb500def1e26e883e11b1d8d13aa982b192feebf5ea3c5577fc979b51fefc9637b1c6e3f0df303099de03ff1fe6ea9807e4f93f30d07919de9f59c321a390c7ff82a2c752eb2431fc8c73a687e245998af439cabb8a597859781df26ea2cca6435b2f07c3203cdbc9fe7f9fbddde209bf87f532f5f4dbfb883f860748077f43a326e1dce2d4758685378a73fea4236cc561162ccfab69b0f0e89876b4a259f719c875f84d36276380c0e09b14a258d5a871e1f3acd23b7a0a6918bf463e5feb259af644d77316604ff03f0ce662a4546bd3ada44877c7d17cb64742316a0233a45a4e632a9))
(br 111
(pk 9 33 0x86da5e56e59e9ee0b577eb9db3328384c85de28b57678befd7381ccd2301d66d9b0d098d9ad4852d8defd77a9e4aeb9944ce6cb6cae4006d5e1c5f6797259ab56761a14c231b1bc0e2089ed4da9972f481e1ab87b3f6a42a1a86d65b9c6d8681cfe2fa9efd21f4aecd981f0e5603c873a86d5baaaa1a1185373b0d21e77038d865e4a5f0e2d37707ceb77abea7aa84679950c966ad314b91bc8429b66a1ad961a2b03b492a266e35d44f28f6b52cc568359eb1b52d91efa6ee3f21eb64ae57e87b0d213fb9c0e13568fd0fd33ef594460ba82357e9e03ab491871f67543da8e687f594646b22cd35ce0790eb4325a3ec247386a907619f6596cdce7328aa84343bb66e73f8c80bf5e47b29f0c3e169ec0e5483e1bb0c4c831d07c36aa468be076d52aadcf1eb98a1b9d3eee952370dadd8ff7039b779f57d0d454bc96cb1bac6d67a86925eca14dfae72a41f3ec743c262df56aa637b481debbd)
(br 174
(br 159
(pk 7 22 0x2881196da6b5ee1356d8e8f08b34de98f922dafb972bd71a7d36b1cf74f0929b5b47847bc07c68c6af51fc6bf2b38d8698a12836caa9c73b84c0e23d6e517f0d1ef22392bfa2b1bb1c4d4b6d9088b80eca4715b4a7deed9870562e1e23eb52214c969dd5b3eb1abd3ac227b8994fbf38dfc1feb)
(pk 9 32 0x17ec7de45f53459b1a62334d92e8bd631fbd34bc10bedbdda929819fc3bd17b7a6fd48f23ce34f0445d517a0f7b8b5314233c98daa5e99a0e1bd6327b8b34f16a5d944cc91381afdeb7ea5ed5bc7b53d8f557a48fa62b7d83dacaaaf68a9a977ac1c2c8b78cdeb3bbb71864108cf21c70e898336ea5345d8ccfe3065c0f117e91c564baca9a4aaabd18f29a130a6f1456074f98a8f11ef432249b7ea5064d83da5469a11bd3553c119165e82515b4ec5975944a3633eeb41067ec65c4b2f1979b686ed68de2b6559c25315351e75a6ceeef5eb8767b2c8f74f7e812f491478cf44c1010cf4f5d0c5a21346e715b3e424b08a5403238eb7ee76bb1cad63e0f29f55459565c597b4394fbd2ae529b1e13cf043fe5991014d86f7967b5c6e11039fed21741e9e7d29e5f678bb8637ad0bf2de71b1644a2e7c0ef61b90a55c63e4b3f255f496774d4d4d90e057b44cb105091ce32b7ac1e4ee13ca9b463e6e29891537fc0ee76780a8cc53047b8398a87790ddec1ffa91ed4f16ed10181db2f58c9fe593be8b165e4bb3f55b8d6384456d707bd71ea9))
(pk 9 30 0xee89f602a68d3973d36ab67f6384b64b2732fc1c13acead4ab1ced9e7db29ffdc1fd3cfb0c950acfbb39ce3c957bbc90db205c9cdc3cc69e47ebf513284581e54cfb3b6572067c693521ab1b5b3377014b97271544764eec7f8ccf479d5fed93f9e544e7ae21656901c56ff6351e15e561a7f3ec324d0b8de9f0c0ce28ff3aa1e553ca91bd061378c1f50d7d6c9a68cbf4fb8da834ee1e09794aae0f952cf6353ea78fdf57ec7039cd46d24f7a219d9b6bf4fb59cf2d74792aadcf01e6e2e77b991d3694f7f3f78f6a7b9e44ed2bd31f0884a8b651ed70788619f728eb8ed7aa33df3d5ad2e3213713e430daefe66018b313104560f77a3c26bff58199f0bc383adfe7976872083dc628c1c6eaf43266caef15b4fa68efa7fe80353dfcad5ebc1ff0ad02e7ae39cb87624dc84ee360c78c11da38570ca45a4055aa79af9e51deaa43717e7))))
(br 123
(br 111
(pk 7 23 0xffb29b5868531ff6a5dcf7f5876facd7987b0d9e6d406476b82925d95138af05231e977c201ad93fb5d9a9f1b289f9b2e61d2566b3dde6ee472eef339a1af5ae7d950ad7a2606ce8ede6732ee33b35aecf4faf4fbce17)
(br 120
(pk 7 19 0x65f1d6a8b19dfc7ff73ddde82950f4a37f3f0f4ad9a112b6daf39a4dce7473ccb91335dcee34d59a372387e278d0c7ce91de477f39387e3fbfdaf7ec71342d134da957bb9c563723a1)
(br 112
(pk 8 31 0xebe9bbbd32ed637e9fdb33d9528e61d21df30cc3b149e59e867bad0739abe2169d701df62110d9e0c83cd2ce221310b48fa41217f669e88e83bd0f4f3b38c83a1dd7337cc52d94d57a19b3df9a5fea31f69acb39b657e413706731f3a1997349fcd34d7197e57216c845ae975980ceb452758decb31f0cb5c26febf3a6923bf429afc323df330e68444ef71bf79de1d7b254b865b367a1966832fcf5ae61116689c5cff19b352ef73f)
(pk 9 27 0x3f39cefe73dfa8cf6d72ee5fe90890856facf01d8e74dacf8f4c68453654a6a4a27669b5172cfbf1351cbf2b3cdec3c5e6b90deb89b5fc674d8accf47569d107e69b2a59a79d69ec959e116344e420e79b9c7e1da5bbf37713a6e7ece0ad7ed3ee6e03aa99a8b3ea7734c0d636b57ad77d8ecd6cc7f5dc3bc6929ed9ed70a62704e794d57255752f315df1d15a3e13dcf72b1389804fd6bae53e2918a1dae54633b5c9572ed1799d6294f9d122a2d92abba908c59c355b09e12cf8d0ccdcdab9859c888b1e676561773d2347e106cf7e7356c3f07158a6a82b63e3a5be0f8825b45b060aed907fbe29ada9b69d4ae080274be125e7545965ded93d07c33d51d60ca3336df2abd94d19e79cd0c1dd5dc8397e2b3aa77c6d68dc95b55b273bf4d5a46e1318da3252e20fa8908eb4a86958cdbbf18c7c48a89d7b14a190ccce6598f6870602b83e3f3dc8de2eeab843b4628dfd679195474667e1d7d83e199cc8f9e59c642b9511f9cb393de8d918fdebba9a9715b346bd559b3cb694d4708d5a51efdf9846e7a2e49c3c73cbba5f9d5b17))))
(br 165
(br 174
(pk 8 26 0x144a32a11817797ac03c379ada42c49444647a2c86b205d829f65190990e9a03945e4ce3c99de4c1a2dc744557a69ddcbb84de06a06dc5eb28b5941bcca4291462de90219fd3288ba79a2c6708d310941b140f34a183c6094e34ddc2e19ae6a90c253f0bbc8968182e96129ff99dddeb35ece43989ebfd2e852837f9b6a1bbd1ca214bc8c1ff16a1898ac74c41b5d79d8c7d5102820b1b050d04aaf45cef5955c0d8ef4daea6bce3c21647f599d21ad731f16f517588eb39d62909867f5e791e2e546a84d8d0900deb038acab06cf2c604b41300d0c8717218781cc7dabd75b)
(pk 9 33 0x6b887d707f07ce2b4a9770184d3e41801c1ecccc7b286c1878fa045a3742c224b792ca3d9ea69ecba2919ce6628abd74aa465ca1ce9a9a98a6a9f314ba8f39bcd9fce1348accf33c81faeeb23c02cf432b87ee61f0cc030cc3e0ec2238cbae1e7f16d91039662dbf35c39b1f106cb225c445b6a14cddde98a45a967e67598a0707f8c73a1f5ce7831711e2b7781dfe03da5e60cc7cea77c320d660376ea1c1b01bceb8ce2dab3db8e89459df0c86e70109b2975c70637488bbe675966cf611184301856869f0f0bace11d148b2b3cf63207b8c63eb91593ba193b283fc6847ede1e3f2771d9c01e5f2c93955c8266f39ddd2f7b3a1a384e3f718cf08db5b202a25916a16730c81d84f786f2365b563eb38324f7e198ce293d9afc6fe3499b5cfe0a56720938ac7393f9bbdab8207f0c9dc0c27f0441cfe34b3c7b57010c87d5995aed9258fcfe13e11577e3ee519d0b67c303dfe79173f29a6a7b6cb6a3363b08b5de339bb9c8f2b0df8c5ea9060708bdc8247959713cebebf35ece1731433eb))
(br 179
(br 125
(pk 8 29 0x438020f08ed47bed5fc3f715ae1ed181e4d61a9dc0f271b00d0789c3d03bbe6620fdc06a31bd3525af5afdd0068f7a736b80844b32ec2989a5c8dc660da58aa96f71b973f2a33e4033f067ee0e12fdcde03bddfcf99ae91f2f3f7022e1c3d6321d1d35138debd950aa5517c9f4a1d2a9dc277d7b878f5225dcfe0756cf818fc89892c3d3bf7964ff0207ec64d8882d0f7f34de8de0c838327a3356ec85dc5f23e93e9d4951e111bd7a3d07d227fc712236f707dde33966c74fb1a3e939def9475e898873f6346f4d44e26b5d464387af40f7d4f84db35b3e46707aa89d7a59b5cfac7c21d31773e305fc1f0f1b9de969120dad1e8363d3f03d77098531bc0e3fae5848f7e08946fd35639fd5abd2e54bcc5138cbc1f4b6268de471fab68317)
(pk 9 28 0xbf29aca41f792ad913889de234b253bc97fce37ced4338bf039c536fa09d03e2ebdff50d17c019e9ffb2730ce260703a6be80fcc17f9518834d7fed5b29ab3484b335cde0c0f2a7ce3070bf434557f04e3f9098b417fe64671de97a116681ce3ad3cd50eb29f45d2c1129a5f2edee13047e7082625cd5eebf4721d84bde37ba7ce3f30f1e09d36a2ea6883e6654708955d9a9f177c22d27c3cf21343935fc02f35e9f64a117cafd36270994d20c2fde071bbe484269625d6c072cd87fdefeb1c65f06238e8a8dae042243d4dfc1bf956c7f1306cfca32a56cdc20fac9c3fcce60d53c8338d844ee9e9d09882ee8f46ff20ed17c84c2227423ed6313c792d98211ac602dbcea7f15dfee669f5a8c376920bd60dfc8f41b4b06e5b25b306541ba325f3f701ce32fab6131fcf882d2130dec87ff58b87d370ecb36106d7706c645988b1ba0c74c50651e018dfbc74c9d7af5c393e5f12d3e870bb3cf5c6f70f33))
(br 88
(pk 9 27 0xd720959ebad8fa5a5cb089662371f7e4e37cf39087dd6c82663ee6c00d8fbd6c236d1184133c69f29f3a8b987625b9b5d7f566c86e66d3e656fdc33695df59774f92d8d81570234f86cbbf9be76a08d08578d31bce7cd5b1c4388b01b2a8c18ab3f198acc25498a11f5a7c849c3ffac0ecf518f3fc8225bec2452169d13923f5909b79d4be3ec3a7b0b1f6a90ac76f6af84f457118d1161f0a2c675b638678d08d463d61e373b49f60f4ef8361e3634b307cfbca3791e4e95439cf7ecf55abf7a3f9cc3b3983ebd1d6b9fb37fe39a6da7e433ede988f3f9696debd5194875fcaa43321152eb9e2fcf73bf34c5942be36cc87e70fc9c33f583ea24294d27acad9a2baf4c13fb6f19d7451c81ab6ff4c6d2590bd906f913875fdfed99096698b3cb40855b480cfdded971b2cf742c70479c675e9fc2e26717283b5083c78d38c5c5a4069b471cfc63f4eec2115582da5b2eec6a1d9ad9ad89dc36032739ddd1395be36c8df9408f3df8666355b43eb005fc7f832d59)
(br 81
(br 193
(pk 7 25 0x1312b15d7a0f8647ec2957304033cf5d567147b292b7e4299b0ae54692d3dd185684fd333ccf73b0a64d87857c6f58ff7f3a906461d998eb55350ec641f3cc3bd19b22b2d097303bad3aa8dcc5d19b1d56aa670c4e063bce0cfe62ed16cc7dd683d365989c24f27307d521d9741f1709b6acec91d72ad641f1d182a68b94d5d17126de6882f463fead04e67c905fa3fe716a5)
(pk 9 25 0x3dc653b9f55b562f8f485b24d99928ac7e96193a8ac7e336d4e614d551169ec849cf73781ebb9547f01838030ccd4f7212347a1b0ccf7e7f32cdb27b87b5c963f61a5dfe4d986637fb9ccfa9dc47254d8dc7eb96b89fd62887de9a4d33639999ed3b928dc7e5de7cab4d45c270b81d57285f635eb56a0d1eb48cc75e70ffeb473d6978ce6f618bf47a3da38765a1ed2aee9be5fc01d8c2ebd97cf9330be69f95366c79fc891fe6a7ca10b9e673ab20ef47319d53b520b968c9a4f65239856f6330efd6c2a2cf28353424842e9aaf557fce300deb2cb9d4d08d7a91aade0bfc32a90192c8857452a97f09366c6fd3dbe401d58dc7a2d4d90ea2564dbf47a2e4a98fee8e6958d2ae9b08952bf7b9632b6bfacf32a42b7b5d8366674d95346eb1d953684bf484036111eac12ab5345cab35fd633f973a591))
(br 74
(pk 9 28 0xf73d39bf55f6955877fe09a2d76cc87cf3fc96f601c072075a3fbfd84e28adf7b39e555cafada152fe259d9c0cfacf410075b1f357363f8b3f21ec681eab271f45c1d9380603df66c3f2b83e2c9d61213f45ce707904f139b8fe528e3c20f1edfc7f019822baaae9ee3d3dcec5b5c6c12107be67ca5908ce9c13caac0655a2d76c9ee38a979cf771cd43d2159dfc1efb9385c39fc8790e3b56acc870fdc0c5f03b1aad691d1eb9e7c15ced0b08d9e513a37add0b9f429b0d2887a7cb33cb5d8d57f09989554b4549c53980665e94a92975f2d9197f25b4825d25e728879ce4ec68849479fcd6c2e13fe8b7d8d4d9fecf9432fe7dc75ce3356d43429a704d5f28fc173eff212bce939d5f8721f342214c3cbf80cddc1c7fc34b3e3884ad9981c9c1b938b8f903c3ace5d4da16374794c8fad2f29bdb0d738530baad1136c3aee177f765c68497b66116c34796cf6acdb385cfe871b521e8bc9bb8458ffe443fcb990ebb8c6ed7c0c29947287811bc8ea704fa86d56ceaf963977038f485ce3308b32e350f3e1fdd41eb74231d514981be5672ee1e8cf9cddc2e4aff4e09722eec1e383)
(pk 8 21 0x1647db8def49823f05beb11abe13878bb8ac06cf0ac8e3c12b28f6f3c91ba47fe61c52b5345a119666c911593676f34a1587e5a6e16b3c950e376ba8c7f2336a15e91679fd7f901efa4a42af8b860a86896ce56fd25972471b9310de9ab3fc8fe842b1732d67643a51b5f3ccca31ae9f51791ea5007f27f2ced99dc0e173dcccea7bc7856750f6bab5e68f276d5b2c71985df27f1e9723781d357dab))))))))
(br 125
(br 120
(pk 6 28 0xee55064a7d8f01a7f234c50a6c3484bb972914184da4831d03e3c6c95cd08fe4f9072571ca77ca19bc951d25418ce9dd74419586d0f3529efc1bd3a6ca93f92a6b4603c665c4e59)
(pk 9 31 0xff478fc22c2f31c54a84d8e7512478b58f57ab69108e1b1c91f32bc4590cce0ab1f6344eaa09ad248c31e765d07e24adfe219a4ec4974ea469525d90916e3d8f4e09a3f72c824561347b1e5c579523bf2bf611d90456a984659692ebfd46fe7ba1c134e8e17769660bf6e252dfcd868d92b848e733e7dddd3fb49de837cb09289166279dc8357af71cff3f1587609516f31da77158c862a6952598eec81bf976aaabc95febb8324c57a3aabdf7e6c86d04a24ab23b67dee7f4eed24a1ba33fca3f227534bac2f331f3fd52d5ceb6cc9259208ac2ba3339465982b3738a157e9fe3cf2bd1d0dafd0c128633831bd41825e55f08c3baf21e776ae13ecc3b5486b3190c5a2ade1198fb573ac9277d56ee7e8dc363a7f17c928209c76563bda11e268b5708c82396cc2b5eacceb24aa42b15b9587f90e944ed46f7dad38694393b64563275b664128b67b49243891452bdbab88d3f2adfa1631f15344e84363e335e55032b32c925eec30cce0c96746f3970f))
(pk 9 38 0x1e66af4f60952d9b09ccb202dca8b679ed755f510c4c54dabdda91249c754968639774ef370f4754621aa9d1929e8b57c235e955662e2dd2fe453be45757d84047b1f4d0539763d6ea454d1f9d3b4f924b30394f7ad2af846022cea8a7eff91ca102e76a34f84675039477af3ff3cc05da131ca9f2c28c78c84938a6da2fbf54584e9d86b353571b2fc9c60e7cedea067caa4e6d29f065fd9647e132a38e5e624837ca51746cfc13da9a0262bb4fe3d6e30bd187b648e9b218357c92a21dd384abc1f98aeafa885c64a901c173acdc4d088aeef3f895783fa33cc0ea23b1b9ed36af07c182464e81e83aa1d76a5077478477b4b654d2398a9b8315c6708d7a42bf57d44958492ed53aaa9eb329c8757e54048eee8aef30a9fd85dff2912b14faa4715c228757d7ea27988ee67915e0d6e558f1662ecf5182e3202eeda27367965eea6d558e18b2e339bcddacf43bd6a323a3cdc17af28aab6a26b2cead2474abdcc54c59e85a3c04e6af53c0e03aa8dd4aafd8d2b799d3cc3203166921cd22859d1201e74ac0457678b3f323857952aa343390561cc309e39f02f0c1fd169ed0ad52d9a9a859cc72f31352aa367e197)))))
(pk 0 0 0x0))))))))),
(br 131
(br 160
(br 158
(br 105
(pk 9 27 0xca736965d34bc47e25378a59258e2e1a7895e1e7da7757e4c93131d51a21fed5f48abceb732be9a61a94fd87649338ea1b408a0b35da03c9bd407872dad215edd8f5e50d61a2fb358d6963a595e86fb38d8e2361d9a4b3b83f0f66a7c91e385f872531c4d7715e0fb7e5c0f3846c33c39e2116684d425b41c0f2ef266ae97c7036fa269e80f6e4389c78afe391e1b67a5c27849dc464a0f1743381d13acfb6cd4d3bba6c52af9ed9e911775e7510e5d5eba578780f1e85908f6624ba4ccc0981a1f06f4868be699719a7e1c4b794796f9e1704137526ed1e8585b1feb80e43a5d1eedaf2bf5725c4cf142db5c7487c707c435f01f1a5148db3488a4fb76b5d458460fabe9b4be3e610fb69adc69e1074ee0387ccd0b666f55c071d0b82758cef15e4077683ecde300faf1f9e4eb659e214d6e42d9bd5a5a63d2e59acf05b07c6c0f3ee7c1eae47eed57d3b9f6d986f1cc766b09f603e1a334b0bcb5)
(pk 9 36 0x67513c51f5bb2c36cd0a637a7c479e96d0bc82cd4f8dd77457534f64a97176965878bb0bba38682e8f23eb96385ecd0a6379f6dc9c33d925db28f751cc2e176667b19c573e91a1103e19386f7619899a43e07c989e19a14ee13d3b9d6d5dae5187c7ccd69450f44daa98dc92cb3d9eb762ba4ceb07c9cfa974ee1371fe3057c7f1f4bb2ce3f26365e5d8ecfb148cfa47219dfacd3a6d947c97a0647cc4e67b2563904e3e422265f1b3c6e756ec1ce3e96f915fa2450ea5134965b4f642858bb123c2118b8231da11e4fb8f00d2ca282e9623f71750c39e850d96a2c97266ae951f28c892e1f00e753e436383e1158e5d5f1771e4337b2c8fcd31e4c5103bcfec934208c1f75f1f1465d5f2bd368fa165969253d9cd26cbdd8bb0f6b9f8429dc6e46985f5636bb0d31c9cb6a1db29889e5d25a3ee3f5))
(br 165
(br 105
(br 76
(pk 8 22 0xb707bb58d61a7d8cc608a59eed11a413713ecfcc20f14b722b95eddd4db767c321a4c675b9922646a887267423ccf54861e3325dd99a6ec46a0a4de0b37ba24b34fcb1db9715a91bbee225912dc487e031e26e88237e34556a5f0f254746c4143f748711b85226717645b7d9dc330a4dee87668b39658d0475298c41b036c55dc6c34ce71640d43429bb749a4aaed1d41e3e556484586f660fd045cc993e360db818536ef05c63efdcf220e6d7cdc5dad2b687d80db74ee336904cbe1f0bb54756376adc8b6dcb042eba978a93097badebe2343ecd2d)
(pk 8 30 0x23708b3c7d26333c56e1164bdda4ea5da1e9a5d12aa7c188ce922def4db978a2f27e1b5630ce865f6485aa8f68988d288988d41dd96d10ea84989ed58494921b17292fa25b56ed73ac5bcfc4978790c1e6492bc436c684bc1668aef757ceb1d1eb845edd84cfc9b61b563774fb3e988b417f6a972a06caf17b271c5315eedf155f694f8cd2a6f04c2d24b3ea8de1b21f765bc996d1761b4c978a547ee30795e43e1ae334d1e7da1b5722ee2d41366749325abdaec68d30e2686d04f0d21f704670cd9a54338987fae7da1b7dcec5b9fa5b15f2d132519b487c37667553ca4dea0b65d3b16b484d92f66b6a14c083852cec66d20f499c58707e77))
(pk 9 31 0x1d8b875298fa82163172e51a5aaf938e526764a729db8fc82452533a879578f855b7272299b34ed47fb8ed0ba4caee3e8f1d09948f73313fba16ef70db2c29ac69dc0e2f95cb69dec8769676b8ff19542bf1fd219e7e2ef73044a0b51fb72a8b877eef14528d30a3cba2949b8cb298a1df4aaea1d6aa587ffb2df6469adc0f259f439ab8ff493fb257a34a3e096fee63a59ee5275348a6149bc7549fec07782c707bdf8c2fc7c271282e767e37452f7775b2e349a62d23108fdb88c30aa1bcff8fc3248459e731c8a496372dd8d61a2e33f4998ec17450f876d16128c1a4561a14cba2ed269d92582f6ef73a9cd262f057d88196a5637bdb89ecb13b8cae8f85fea0fd442998e76c343fc20f915632da5d14bba2d438bfc9450caa76292558dfaee8b41d6768f9af263af055f7a9cd2314ac6d9be46b87f6954fc47ff64b6e7c8bcb70fb490caba457e91b8b73b3ac9931703131aaf10c7d0c0d18da3a61dfc1dc469dc7f521758d2334f18be664351b462247d0961146bba7d719061975b798692cccb6b64aafd8e84cba45d22b83fbb))
(br 116
(pk 8 31 0x12bb6e4e9845fb668790bf5223d099f52a757186e5163349a9b56e96fda87120e095dc67e6d4ccdda86986259afda1cfa417bcc421e13d212edd459b340e47c4c3bfd0bebd3e905facb76f192603d4d0d7a55761099d55b57cb69290eec0e44bf48531679e84e54cddaddb3406d58d848d1ea450e0e18a46931ca9acf7e974fa9509b8def1e30adc0371b2d1ff911f09234751fea011a109555ea8877712a71f0db321a49d59624a168f079d921bfb10e7b764a8f9f866122f0241d9e1b63bd5632351e130f8cf0f2778f089080f0ed72374663724bc5bedaa7d6366b5a9092ca81e3b2166cee8747c47fe411133eadc5c7a8848db77edbb47cdd91a6e4e998b747e16212d0cc3e5b4bb376a9f1854f760ebd4d91a5b49596dbe1b16e9d9)
(br 164
(pk 7 26 0x34f8f8480d1e8e4e6ed3d922d0b8f28fa6424fbeddaf14b2919d6253a2915f8f8ecb7189ec966901bbb86cb12abc1ddc48c4c1782a6c3330b8c3f56787df1f198f496ed4fb3c5a393d8e83e43563)
(br 179
(br 133
(pk 8 27 0x5dc458eb136ae949342c6826875b8e44e5dee449e30ae1ed91e8365549d209f44ce5ebedda510796a2dd295e4909b64b72fcd898a561b55da399f06d82357c73ad7a0f690db0d43bb7d313e94fe396c90bc403a523c7f5f5b1283c0e5e94a89d288399b19e1c9b0f3575e9b6bc1491d3c4c11e88c4a132117258840f1b669c64e51d2ed09f6a6ae49e9871c6fef10462ef17f65505de7d2eaee34eebd258531dd7)
(br 157
(pk 8 33 0x1722ef5731c0b7da1dfa6a5e2117cbb6357283403444188760e8346c17d701d94c170da595b35a9d33299e23d256341db56998e6f0de072ef3e0f308846f34fcd5cccadc3b643b0fe7c3bc234f0d0883b432a7897713c7a21d5c3d17c5c1b872a9679a54cde6b5d905f5c597a5db8adb1d0824f586b5d3108a1d9a1dec89c9627a7c6ff50cc12c1f25e84391d129f00d378b243ae7aa55165bc787fbbf713e61c259aaaf41d4350daf74ee61c713b6a74c26d4d0955e20c4f1dc49fa2cada59b7fd439d741a56f1a37929f83d8689ed9374076842342d716ba9a4b5e925b951167764ac6a8b046725bc79b7c5c172ef09fb649f33438982617c6d45ce533ebdcb747a118964fc391d25eb98f924a87f920d19bd3304576ec6f6345a117b86d269b7c9f5b2f5e3)
(pk 8 25 0x393f8b90276f3e493fa8895ddde9892b6f11d5e87d8c4ebfa89cdda3febaab575eabc7f1ff5dd47d4a0b7a1ce92e9dd8aa0f139e4f9fcbe06cb34b34c9b3c4e0fe32b7c7508d2d4583c6625c3b3c0f2fadcb72b8b81885f7607b1e4ff61a5fc62d5dc6a2aa59784353109bd815c776e134eee32345c0e1c63613adc4c7aaa035f46f1d81d8d096907a7cfc84e71e2dc136aefe2e0725b65a59e3aeba4cb37cae9260677904cfb19de9e496f9e649e75c2f12d5c3d0de9678a100e261cd5ff656f76662b70e915d21c6c7ec76ca3fdc69b7f5)))
(pk 8 29 0x5947d27ee97574eedea1da48aa76671c8b5648765abd1ea24ea075be79ea8f876aca444cbe79165eb44b3330d818f5eb284724a9f0396685b768f9fbf67ac79b22bd1f3f6116b4a3fe485f1b8f84bbb171650b253d525fb47c8c634968fa1ce8936beedb517c92cf2564bf61771f4787595e942327dc633928461b43c7b1bbb17dc7c6eebc8d330ed2592fdc88b1eedc7c664b67acc172d1d7f36493330f))))))
(br 133
(pk 9 34 0x3ec4f6931544252a8af0d9adabfebc25aa7316afb09f2325b2502e356b1a2613d726b1d24c874e0cb649bfadd5faa1fff9d307d787d93d232d78b926c11f57fe284ab1a4d5ed9beceb569541ce8edafc2551f61f2de099bcaa57ab4c7afc37f9967f0fb34c171d13143f2be1a89c954ce516b0b7af8617517eb2c22ad34e3456e50f93c07dda62d5039adef2b2e3fc69bb4524b1e9cdfe026287df6872e40e6b07e1fbf19dc60f272fc4f358e891949e690ffec51578e8b78a4046f6383e4f3ec6c13d7ec2269135acc35d7aa6c6b1d2a12fd98d2cc9e14086fb95ef5584bfd2b7415df2de4c726d486497d3f3f9e4c21e31f3c82db66339d6493f83e565d1e49fec931b4d974aa1b6792d5e27b5a162908c74275caf612883b661febafc1cd6e392f1e3f96a03bc927225fbacd2d73a49b587426ad9f61443d7b0844f120a455a6b658eb358e4f2fc4f3ecfead24acc01f4b2cd6b7634f12ec82cd27b1cfe3ffd84f0f9478e645f89e1fbd)
(br 157
(br 117
(br 118
(pk 7 21 0x8721fbbc5251d3146f7ec37599ff95d56662d5249f6871d6492bf67eed4afef957dc7a146b77c575b9255f23425b33c84d5aaf1b3760e053fc57aa21f28bbf72e6b829295655fb4bbf4090c07d48799)
(br 69
(pk 7 25 0x1ca63b06064b4235df8267a3b537e82ba7c263d42e28bbd90a78825ace4dbb534fb7516ac976bf6919af9e1d95d3277ce8ea72146cc9c39321329370d90b444d6d53bb6f977611ea29361eb3c975333dd4a9916f54d6cbf4a2ddbc454dfad95342b043c576722bb0cc40ab6817d40681c8d)
(pk 9 27 0x745da9b5e1b3701a46ec97e7a4c82934275516add9aa6b046cdf637ab660b574230d7e516f7e2e50ed4af5352c0aaf1bd959ac33b85d8521f502b6a3a2ee325437114b79513b7687bf0455ddfecb1a17ce99e86ffa4ce690b1b0f255092a635fa859554a9a2b352e1b8b84bc95272cd3e4a9e8521a5c9a1bfa8bbe30842e0f5ced45785109d235842e1b134b34ba21b89a17234c54f98f8e8fdbf03c36bb22a7d9aa1adabd4c32a12f32997e6ed125b8d7706f3ac06af53e66ecb09b9df0aca83689a78aab1ac246914069666e3b4b5c6aad532dd80d635fa2f447a67bec439bedf7aa192929adc4c0dc25bb0f2359b7ead89a1b0992b95850e424b07156bcff42d6a6ef0b6a5cbf63a5fcafb816db92f7ec92340b0e1b2599aa9e5370e6199bb53579dc273350eef86d3e9397c212e1a5d7725c1e7417329bf180bc343938291a439b9e8751cd10de755a3b991df439d4b66a1a11ab6aa3d6df4ab353bb6abd1cb570e8dcde9f0a8437617137a12cc16c05c6d0a67a4a54dc7a610348d0dc7642afaab5172535ba1898d937f5086b687f7d7)))
(br 113
(br 118
(pk 8 30 0xffca15f24a6628b548ea8ae166147a85be4921211969af0c04ca940bdf17d8e21cbb854369d35c0ad612cb15c74fd5f1abe53ed7a4a6bc92a98ab77c98e0587ca6baf176afa55e4130de155f7e324aad7941766167fec7635e292a16cd57c6f3ec92436284abcab8b0472a3140b25d61fe158e027db76d98a49566c295099e46c148758a6b0916d51bceb58de2bbf2e04c6e03955e3a7e9eb1c13bf3ad0eb70fe5eb48721dbb0bfb07f5aaf99)
(pk 9 34 0x2a814592345acbf902d4f5c0b44bb01a25fe99a221df193f8d1f3552ea27882daf728f438e1d6f0822599764b774258fc739423fe2ba16c90881e5af155a9f8dfb519694dd67c9764a14370542611d9871a119e2cd64abeaf2d1bb62f09767a263ac75226ca3d2a9e9a7c4c3b0998fb66859f8f45716b5b3cbf72a9915eca0a8ff966976fd71884dd2b8e4bb258e0299433276aaf8f49586dc3b64b6a598e532976790b34956e8a1b9c554db53a6115b9763d87264552ccdf5c22118f50b1ae7b0c4d09a5717d7ada87984224aa52e48d1b8f5fa74c875371b1aee96d7f8b41e07dba1d771d1875c55953a54c5a97654818be4a9bed7fb7686469533d3590add5a3f43a29660ff0e1a77e626117ebc2ef0dd707a721157bc4752c7211ba37635ae168838a7345b31d90984aead58c16640a653763b0a58298dcbb25828992a1304f5c7f9a0898d4b219d1ea64137178db5bf))
(br 93
(br 118
(pk 6 25 0x4babc48e928aec22fb0d6cc3643ad3acb343b2d1a132a61433ff894d97833bee2cf50343a047d9915a24045abb30fec4bd50162cc12356d)
(pk 9 30 0x7e4314587d11bc7edac78849f7dcd03c3228ce9741a3d17d4bc5a2a6c24a9f3f57cb358d76fd5162666972ff334fd77258848a9751632f3099c7d2f826bb28aee60a6d1b2f2da4b05f50ec8f13cad925d932a1770d0b7ec5a2542f51bb64152abd023a06f57d2e7e2ed670d96ff23cb42ee5d6d051453587aec87662edf497372a77a2285653281ff4a243320389926210741a3d1bb2e69df0787e31168ea5d4bcb699a15fe05fd03cdd96bc2d4a84f0b64977e03e5c041bec8153ea9cab0b3caafbbf0ce754d30898eb1d556cdda037a430ed5faf01a4245015eab474b413f545bebdfe7986454a8283f240bea254297e1ec953729dbfb125104f93e1a5b5b50d9aebd7a5dc8a617e9d6687bd52a13468efe68c9cd3be8a0297235b226c22d2dbf262c39862a944e4ddb2ff01a872e3d17eb6850b6e2ce97e8f9935756d0e84aa8f7d04a591a2e4efa1049f48d01273f11f868dc29a7c36cb21c22dac3ea4b90a650db22d23424044c59826ad9662f9fa6584674396d1d16a5fe75cbff7))
(pk 9 29 0x54ca227431bc8afadbe4b56c365783bd72547c3f935c8a6e5f86deb9ac71344500d4cb77f2af957247d9d986a7ebcafc733cd657b1c96cf229f6fa1880a3c24453b6ee8856806d4dd6da9a685f7cb3639bcc9371f71a4b6a9b353ec6df8fa396b5478dd117d58e7db16ed430cf5573bc921a5094f80ff899df264ab5b2cc957e1b37786c71d6344d5c9fb6409acddf6e086d9ac71d337089d49144d4f8a9e6accd68f875b2a78ed931fbe37898266e3ee1690318fb5c92bdd3256770116fc9546f7ef57e87ed93a35d5b1346f4fbf6953fc68fa132a6b35e8fbb7cc79b47dc9011d6cbf46f3d0f5721401b1d2a1debbd5fa5cfb8d701c3887f2c77a9d486d3e45135b2877be119a098f4c922abe596ee33a54bb25be8defd8e9df61aff434f8ebdd2945d33ff1c9925110fb2d939fb1a2febf0806aabe52d9159aef97659b1a113a6c24d7eb650e0e154245bd36ad7dafdae6b16aefa88f9dabbec76ed647d452cc5a0a37137eb1aff1ee5))))
(br 178
(br 117
(br 118
(pk 8 29 0x21d0f2b2de289a5ddb577cf278a64365d84bd2cf4b9d330d5dd104d950d6677654824bfe88dd921c267a3489b712cbe4b8be9934acd0f7e1be690eda977139e2fd89a1b4abbe5d8873713b5c165a21b80acc8704b29bec945f451376e696824bfe986b2db8af4b3d2aada17fbb011ea1d1d2288beae1449e93f627d401170df48772ecde1aca386cbb16c9552cdd6154266b7eaddb367a58968d2549a5dabd6db65e5dd0da4978be7aed57ef14ebf7)
(pk 9 26 0x55612ac999688a2d6ad5cf155836e934faadc697d1bbd46fcd27717d9ef54b8e4ea126902175bbc561a37af555cd2a9a64ff0a6aefa989d6e34359877ee2cdfc552d1d65d327d2cc956e7f5ea340b2f97490adcf17a9bb97771bf44d41a0bcf9bb0ac36b605fc3953e11b76992a9e8784b337bec35b7d97483c0f2f85f0a77d08b6d8cab3bc993e43cb7a3be994efbb7d3164bc9a64de1b6857184343b86c1e9962cb6a62b327376b18960a58d662fa550ce6392492abc5a9f67bd6aa5c24076a0d84c13af4eecdaf437a9fc84b96d527540fd916a45e3fe2c7ab19f4b30290bdc0a5ab761a1b4da5cb29d37ab0a5896af992bd292e1bfd8fab683b2d61149286dea86988465b4ea7f210bc7a59bf699cf871d03937cc814391d254bc3a7cd5cdeed25de58b6cca22f266bcda89727557209f5365ea7f1e8784c87719df13108b454ced3b92075f0e7882da559a3d0a1786ff71fb530f7a86c85877a93833f54af09b59b8c3776078b909559a14279412da44d555e789fc1776499d2359efa0ec230f6ed26aaad6359a13259dfca4384af017763a95731fa269179e49555eac5de841b53e5dcdd2d313f9fafa99252630c94cf12da053ab3bf))
(br 95
(pk 4 8 0x17f0d5e87012352a0f1d)
(br 113
(br 161
(pk 8 31 0x6509970bc29a8bf4826b25cddc69f08da74c4b0fe5f6a1125de2259343fcb3b509ff63aa2cc6cffbd1082a5d87be3d4c9fa1b9f97afe30ff9fc4b86b32e90e161dd783fa24d21cb984f4598502d6ce312ccd3f35b8c5beb63b12f295f3b9635980b696b1845b5634b44a9fe109a7a16966af7faa430fddaad58cf6fac68ddb7909755beff046d2ccf6c68507fdf64de9df86d1ebac4c259ca6971b9d3f91ba0a12bfb1aa98448d1bb2a1b5f584b92da3d871d10d2e8f57929ed5357cf2953acaa15f491e10264b3f8d786a9d33c53154cb95992e743b0e99bf21c025143a5cba6285ac6115e8962657cf4cd1b1677e99094c29e68dea9b2411da850ab2e7e37bf6550b2a25cd75426f15457e0df7c146faf278975f9b9fc7a3a990f)
(pk 9 30 0xb71280cb9092e6e7cbf8eb010508e1cca395c8abfeb310ecb2e8d25c9423550cb377c87291a9f0da644d2ee7fc24b8770c2313459ff2da424b8142cfcb73d219d6872cefcaa37616cd5afd804b50b57a46f421d6d7ef156397534521b08c58d3f557e26bd0bdfb952abc90e8f3a0516924f2ad57bf6afa5d22871d4c8b785e85a18de75bc5278ffad8fb0ec90ef09e29f09789ef15233c8eb6a9610f2496ab2ddf0eb866b21d5c56eaff9abfed7a02993c85e59ba855ff61970ddf2aa554afa023ae190e4f3c892b31aef44a74850b10f2ffb0bd745f9f2273ffddf28c175ab4049f371b5ab8d0ab4340da5c55a872790e27bec594686e592d1f226ab851e16a189ebf219cd7c86765c03fb08cff5985f445fa464967ab7b342d99235b54ab166b29b0cbba770764e2497d1e9f48dda76bab250db54ee95aa4ab195e743aff2e118f44d5e878c32e3713c748497c584f6b42c2f64a189))
(pk 8 27 0xa1f326b25d58c04eb6aeaf1f5296ee956f89b4ad3545a263a2530d2190f544df487d22d2e50cfb4424bbbf63b2e47daa8f692497f0edbe1b931dfa2f712e1c5f051bc94db378a74234ee77971557e4cd790e96262d2e41b0a3a2302fed5721e1c626cb5790a7c92c368aa8ea1f08967d6109bf698ca811a586d666ec4b0a69dc5f6356fb5c90f9130c4bb44eb2e43ac4cf6188cecb2ea777d6ae913cb247554b3bd1b5134c8270e0f3d7f))))
(br 187
(pk 6 25 0x2bfbe0c49ec2240fd34b2f3f96d331fb7165b719765a4698a9a11af472278dc845707c766b62efc33753d8335597020e90846bd15df2feba64a5d32dc4f76347966ff)
(br 117
(pk 8 19 0x450275eff3389eaf2d0b9f64ab73fe1b24130a09a283389917be2427fecfd9f604139930b34d669af3f90c8a0295038920dff2fc3e0921f126b278ff12ba01752abec994a093f80a57f744098951b18ea5785e0275915da4a0c43ec58965b6f9845c75b1975ff4d1fc3a278e284f0974137d813a96f0c955b4957daac61b98482293edc62f9299fde0d13bf0dfa2e5b8e5337ff3492cbb7aa620983e05233ab8c1e7f0342b9365cb3)
(pk 9 44 0x1d70c17d34f20f07de9a65fb016104c0f54afd980e7d99c74c52a9e2b08eb22d8c5b947abe2609a5986ae4714266983d784bc2fb309d2fc372a0edfd8c5503d782d83e2d6340d0776a0689f25356e4a5b8b7fc2914137dbf63ee649961af18a234b21fbf16a390c55f7a6dcadcbb9e4ba8f43be86064a633bf63b169145f76d56ad5ad68897f2d98e875f24bef86e06a773fcaf12ffd5b55fab77c9f294afed649f332025fb71637661b96899b5b18950d5f7f853920f1d7d8dc6a8fb377c89d0d92fd85e03654053c7131ffe43f2756c39e34a98a9f2ff2986bc8268a5b986d7ab617b24361e514c9d43e121a8be44acb633bf5855b2eb1d0efdb1a513a8f6cf2831c928cc92a377eb258e993aca214530fc0fca9bc9f2e28db9d307abcba4688b4dbd17109144826338cb31030c4ae338b65d632be3c84235ebf849663a4d)))))))
(br 135
(pk 0 0 0x0)
(br 163
(pk 0 0 0x0)
(br 137
(br 169
(br 112
(br 152
(br 125
(pk 8 22 0xc70606cd4d85f7d24bb48242e64c371edc5dc38f126a391a54e7d9706d025f3a69301a46982988298bea272503714391dc3dfe98e94b53362559194d04472897e161ef5abf485a7dc541a2f9349b5b9f43033a61dcb28580d23b3032348323246dbca7d46d80a7d05fa269d365865ccf77669871cf2836b6a5b50e13aec4d3a94eff23d92dfab1d96414fa1df274d06aa646808beb7d91b6a259b1c1f12a0faaa68739a1)
(br 118
(pk 6 16 0xb74da547e3784c4bde3a13eefd2157a65df16f0edb0a67d20832920a7df212be651c87bf)
(br 111
(pk 8 26 0x14412b33ad5b76dbcb67b209d3334fddf32cd32dfea7c59adcb7c4711cb7f1c57f2c0d32c4720dbed944fd59bbec72cb6ce9934598834449db63a7d1a2a623cb79a9f7d1098f320ca389c929f56dc51e9e687c49094fc32199ba69ccb53adc5286439e510ca7709887cb752413c91ada853768e909253e51fd07fdc19f35849b872cc87a71067cf609471c519d3b9d320a1db246b2c9cfd6165a7f1c61a8e6aba189ad284d9694efdf2dc9dfdc739ebb)
(pk 9 33 0x749307c6dbbe11afce8af0b2f7576d47520feccf773954c2f87a8a1906f7897f5f4f504cdeefa8a189f4877dcfd3f21d8e8e1fbd422f342e64cbb06f93d249a3ab6b77e96e7d11875672ae51167affa93490b09b5731ff556dfa95729c3c4e51f7668ef89b2d5313b341e7ee97ba55f5cbf4714cf55f9978ef708d0efd77cf79f36cb32ca1a1f0d36f570f7eb44d7cd26c943e847d2cd0d325916f0461ea2d5cf22487d5f1f7b66d48cd70f2ec12ff53a60246afdbb43172cb9b39acd9a9161a07cf898dbf65e2cf6f132b315d534fa10f674fd5f12e6cd8a1e275babf6bf69da659dcf1ae477aecdde5b966bba27eb5c3a8f0e16647d7099d4b0d4f9cd5f1665bd9edbd2ead9d67953cc596c7b25b471ec13473907862aece95be2311dcc472b8bb429f1fed93fee5f88f5bd22cc3dacc1ecf3150f7a2df6d0e79a2f703e7c9f2b87332dbd2e4fa16423931533b3d5f08b321cea97abedb2ed36bd5459e6db9a199c37bd46290bd4e9db9a1d53031f66d01f1366a19cd9edd8a5df138a63ed148ebcf5692519))))
(br 166
(pk 9 29 0x73153f701c7bf7b76e254db8d38d3d57ddb5cf74d83e59a3dff3699a83e66ed36edf26da6f522c4df997c7b84b6d5ff3a787d6683bc7f9824ae69ef5eab653cda5bcac35798a53bce1d1e9703b2d5aadbbe74f494f3e492dd663b07d2a0fdcd0d07dddcfccf6ad8f30c6cbc5be1cedf3cd3362abc894524e299b3e74d2a5b87d4f28fefb83fdb3dda61c0e0feec7e9054f432eddfdbc705f903efd3db342efe618ae2fa121c67f9ab56e924a0626ddbb13bbeaf63908ecc70abf278124f4a31fe522596c8fcc57b8ed7e422df77b6f9f213448ae978608d229b4c57acd7d2f43e2ee4c13fe13d28db7768e0fb37310948b5798a2f91c97d4efafd4e8f49809ecf77327d6e5ffbfe9b72a51493045f36c498a56a3908fd7baf0e7fa07095f9f5b34b9d84f4af52cce813367bb981d5320898fa937efe6d93de1bfc7b249294619051c47dd908db7ba3931b7437987c86b31285ab)
(br 103
(pk 9 27 0x1e6c7517bbfda56e59bbca21dc1ca2077ef59b2c26dd3e4265a0d9307147b41fa1a11e72ed0707ebc072f8cbef4ffb8a36fb63ed8a1cbcf6f81dfcc7a7db455e269098a18b453f3224fb65c3dad4acc7d966db314f6a1acf63964434f0ffce69ee926ccf751f953db7ae2e5de07bd0b9715ee073a123fd4b83a3996f79b4ad9320ec777c849e03feeb7288ee79ed852c519d7a3a7263165cf7d7289d29eb3147b522bd248e55a3a8f03b2cb3730b3073f44d1c0f877ce43f4f425b93c474f909dca88d29f9ea71346e396a789b4348e7ca17789fbb0a272469d37784abe7b4b732fd4b80f9a6691a1e9f0e76c23e76bd1d038e744926def6511dda56613f760be779e03a7ccd598458edb7c5f36feefcceff7c211a7609d16d8851f79b3d434db2cf34c2746f659c55383ef7f5)
(br 180
(pk 8 25 0x2dd7308d7aadf4fb1ca7876cd0b25238777d2e5da86a684af5faa2f61ddbb3c6993252ec93477e9cb5c1e1ec8f6e42d748846a2734dbe53f5643fc924776eef16fa72d8d246d136b90eb58e414a9ec1de7cb743d39fbea3d66d3f57e6217ea4d2acb2484bd4f5ab3a43669d4b1c299ed3eef0791c8709565cb76f9268e6d2fd1247d9da39fbe62381fb7269856e1e4307cf756135e7ea02d7598fd51f91348eb724bd41e9f499e98f35cbec3ec3ee5b93c1cbd928f6744bbb0e5259ea067a9d95be39867bf984ef9a710fcc3d1f)
(br 187
(pk 8 23 0x15e3e51c62d1994fa9d0c13d3eec47c72bef4c7bf07672bd53b4abc3ced932b4fdedf301dfcd5ac342315c72951dd10836a3dbccaf5bb24efc4fef88e23ccbbe43d39343b047fa629d3e4d925c99fdb747135e75647394d976937c88f323a699fa3b8a53ecd515e9fbe67cd693fbb4311d9a9dd0d4ebd875996ef92cc2947dcdd87701d1c60febb477e4f5227335d31275a9f62b825e7332bd2de5447a75f932141dace4c070e4f17ea2da3cc92adc82bd8708d8e74d2acb3ac149ef71670c3bcf55a1)
(pk 9 34 0xbe4ca3acd22af56bb55f250e5ea290a745df2e477be91efc0a6fa157a7ad584aad7d12d587c08dfe595ea4ddf8368385c9da70ec9e6157c17e449a7c5f7ebb55f1c87df207611a659a6e8a4452f625cf11e72931d08c4f14b0a45afee04bc269385bd9add59a9e9b55a7aa1df4474adaabcabef8e86cbc14ddf47254daab6d55e874212fa95736bb11decab1213f68764209d1db5049cbf576bd579eb56ecbd36e38599391f8677db328aec9e135eae28eb53cf555e39661447d58fdf5b76ca9fe65b90e78b7474f87817706d269f482ab09bfa8eefa979c56398fb53fcde953a646b64d379b2d3e0e238f57b1cb644b6f56ef4f81cb70f67957e623d3c3e510e50bcde069108c4f1d568ced707a1fb8c28e8709c48ede60f86f4fd7d0ca9f7c4320675274c8d6582fc8f7b72cd8e01edd09e6141e872dd0efa25bf3dfd69d243ec62bbf6672020f2cd05439f6af3949a16bb0d31506b6f80724b09c88e5dc9becc8debd0c28442a3b3166766280f5b99f90e92692942778bdc59ae424a4d44d3397abe43e14f683b890f1fd9703fe62186dde9))))))
(br 118
(br 107
(pk 8 20 0x510ee42c95bb99c7732177a976491f376320c8fc5e2bf769723e6ecd6323cff8e6766aba3e1c57c647eb69df098fdce3b7e8deb7db376179bb0bc72b7668a57eaddba5c98a6b14cdd96d0bdb6c79518e76ad0a6bd56d92db0bcd619d987e179df193e76c48c754dcf45847eb721cdaf506d6d48fb242f56a1db6921f885897f9466c29b7632bf56a4b0a6d1e3925436b95b6ef6fb6dfe2979649b68f87e2f0f30fcec7f715ee67d8776cc7e85936243f66d1430a67ca1614d5f970effdb66b5eb242f11fdbeeb)
(br 111
(pk 7 20 0x15b2732cfc36db4819d61338a5d9083ffd0990fbb650ccb7bb81d0c262721097b2b2536c36e4dbe99ecbddb7613db3c977039971cdddb27594654ad4a85e43ee7babf9a77db2fa04c1c066edef0e0bd767b9ef459f6e6e4ee6d7dcd6d6a3b3df1d0e7527d1461c830c7b427ee4a652064c9f56e2756dc52a633c0b9bdc2f481b5ab28fc3642a6eef9c7585)
(pk 9 23 0xa2050be1d925683a0d21c0e75b586f8e0ca3593ee6abb0a8684d2a038a675b1c8faf50b13f982a744644a0ec777b2585069d667eda54048ffb90c301efd32af1d8e65128d5f99df2b93bc8922c528948cf8b660bfcfa758e5acab3b1fa19cb2e4bb6d5de411b0298bcd5716f8ed844d305095ea9ba913b89b970e0a643945d6dbcb3a9304769455f9e38fa020a879906e134bbcf3c313d829b1c06ab8633fcc052ec995219dee60771914c3a821b8ba6ef37125fb7b64829561ca515baad8bc5ded95f326d905b24200d1a97760644917c38aff9bbc27b6c721efc840429fbf39de67e686d6e16ffb9e95a9944fb23ec9fdcaaad5b60cdb8e66e98f5b1498fce7eca8e466e3b1f355c0f96514a95aef1ddb5fb9db5145b796a68a51e6ab8b7d06e385fee8583b954ca125407f728a671c76e73dd0a178473c1bbb3f)))
(br 166
(br 161
(pk 8 29 0x4aed9f2f6adf1311e66d5bfb7e61880dac9569f6ff0136c460f97a0e2bf45b6faf1db5c3b9e4369b4fb31f7fb710c6be51ad5ba628f218bfc7bb74fb3142fbd07c73911eebc189d9e7ae0c44621a1d85e0f965826de6d8dd5034abb6f48a8b4b98edae9b2b83bc2cf939caffca4477054eec7136c3923b6bb9e6f67cac83b95cbfbd3cf8ce73e4dde63b659502e48f60f0ce7470624dedb5cdb7b2c99205febf53c8e85b6d1ed5a2ee164757937fe02744b6db53b5c09f66dd3d534c43bb24c5023793154e0fd7cf6858e698a9d4f7eb27cc7411bccfb6381d92ad3daf43f1c1050704e94f7e1bd3d0f3653b347e873c0215ebd0c27db26cb521e497e73c3be427db21c2c85ec865e8f5f2b5360edc4af9e57a7db25823a00f5cf73fe1d5f7b2be7b6de1f0283e9b95ab)
(br 175
(pk 8 19 0x2fa7be9e5b33ed5f39eb4827f9da541dc1c7f853eb58135f648ee190f1c6cc46bd56f8777babfb6213de194f25b37ad03add2550f6c9b5ebd57e85abf1e0e09adee4262abffe13bd87c0fbbe4ad68280dac743a1b25b6d70bf34179d2881f9b1e4460dd687bd6cddba3abd262cd126e287ae7bb1a116c73ca62923c924751ead6cd04af9db24a2d98ed4fff1ff45aed7e639c1f05f440e5957d259a9b6d84a5)
(br 98
(pk 8 30 0x136f353c0492da91d0b4c52ed75ba3a7f89693995b4c6458e02536d74e0edcab25cff256df9b35fbc88fbe5ac3fd8f87d5b35b5c742339a466d1cca787c5e486846dbab136b6d36d985eb755a797b63aff5703ebf24b1d281f5f9774898e2f86479254f23b57012ca627349931129126356972535a18eb241c07cf6f357c5bc5a8ceb52734881f433d8b707f37cabe0af2f94cd363956f3b74c73a629e6d6d732ed86bc692b6d2db356e6ee0a6286d7739c5f4436c4a1afd2e37cd738066ca3e51ab6d9792292421777776b7f956c1057e80e5f9f24d52f34e8944dc98ed944e957cead90bc995ceff2100d573b885fcab5fe931d4ee2f87)
(pk 9 27 0x37cad2f53ec9509c733f7e84f0ecb537a8f9db74c59c6937de7ce4e39950e42d2f5d907f8e6bbf3e4463d9ad0f9d535bb2fc9ddd314bbf520674dea60a5b64b1aef73abed211a4df439a55d40d0b2cc3156a9e3b6ba6cf7451e0f7963b42d1ea7d1dc4e771c364f99de4da390b1aa2de641014b611b25a59a6b07003aedb3991cf687452851736bf1bbe5cf8e474a9042369799d11d4f1242f957e9b7b580da6dedb47ba98463de5a4545922178fbaf80b99e7a49179924855ea76d9f41dd4585eafb4af43e079b3cc0ffac2c07d27ce9b488f621a6da94398bce8ec3729fe627fc0124af51eb77c8772387d0edb03ef2516bb6d40c3bc2ca3222bb483ce5d17317af6d22bb5a7c51d2f9304148e24cb3b349827ffef98e6cb34dbcc443ab4e67db6cb3d2075b8dcf603b4fc91a0a479b43ab))))
(br 178
(br 88
(pk 9 27 0x76a6cab359f21cf98ed22d21fcba295b32bd0fea622a3ecd9255d78b8acc39c7f9745b56359e4e228ecb3ff3fcad452cd325bc4ff69ad9e917bd6c0a7c63b2111e659223b26bcf53783b3f598849cbfabc71fbf2a7a8b11d29d32153423dba4253bb4396e9ee729f690fb448b7eeab6691f26f77e66ed64c74dacc6bff11d367b3eaac05ff0b24528c9f3cf2b5f7b623b9e187525bc3956a3645b10342c8e12f5032c9d49ec47d5ab75b35392a16f039b26f3cdbd345da912745a5cf8d3c57ad6cc96ecbbb3e7cdb145edf3366b76a47571cf9eab66a64e7cb7aade1c33bd378a743a9a2379b37b291f237d17a98fdf6976a437e34c166a7f25e0963b8dcea77b8b7a7e189f37250ed3c9fe361095ba9c13a447fe4d3567baddce5ba7e12658123e6b7fa9d9fb67c9dfc747450a3b3309fbe4066d325927cdc37db35996032d8f7bb31d76a7b4a1a9d662f)
(br 82
(pk 8 26 0xe51ec93da166159af4071c1ecd086abc8fafc473f3ee64033b66368f72ebd15c3f71a5cecd985a211f1c4957e676ca9ac598b347ffca39e63c343859a3928f756859b89d8e57a23ffe12638ecb3867fb594f1cb9f3c39f3492ade665b5ed8ab7b36edd38db663e86a7c71d828063dacd0bdd90e6df8aa700c37bff57087cf00d5fd5cf2ff11b66ed64bc8b677de4c700d4e96c6db54da8673edf23e7388da5dc6cf1e659ad27818070e61a87af9dfc6b6e88239f27cf61e6cc4963bf52d2792cb6744019eda5cffe65b58f7bb27e19a69d662f)
(pk 8 22 0x4b88f9293f22fcd2e911da2b575eabc1ff6a3ecd0e4cacccf11fa2872cdac97ab31e183bc7fe1d6123aa6d5c5bdfe7facd5686841f9729fd9fb9310d6ff3b394c9e4426b5993745a4f70e566f3a993294da8e58f0cf34cd598e9720a1c86b37ba390c97a22de9b23ebdaf49129c667558dc8efd438286e877631d4e639bb29872b7598599cabf4897d4599c569079f865367cabc38fa3743410be20e3fe829a386e3a3d71cbec6972ab0a66f21d08b34e0b5739c14d1c7ed9b3e883fbe053396d50b6c96ffa26cfcbe2636ef21d71a4dcf3e76d59b5a739e18ff39d217c7d95470c7e77430a625144aff19b57365942ca2f63dd4dee5ee78fe462f)))
(br 94
(br 196
(br 152
(pk 7 16 0x937a665aafb4ed127a6f2f5246670df3255a49662664dead621a39d979f9e4b7d3843755bb6f47be72655e04e45201a5db34d8bded08ce7cfc26caf6b4b32bd5fff2bdec25c435281f9c1569adda872625149ed8ee321ab7d0e54e63e12cd1f)
(br 187
(pk 7 25 0xc332e99e4afc5b00cf63b578e9aae693a756e726428d6b32472a5b8772cc7472fb2393291cb8f68a66915568b60a414a98e8eff1d929670b3cc91b5fb9e70c077f3cb1d95f3241336a66b0539f1d9e69ff34acdee7beb553882954f3b51d0c53196fb4ab3dee8684ab6102f39328e65a10080d0b1f9e73635accf37b2a659deeec6b8f)
(br 110
(pk 7 25 0x1264cbc8f3e6ff1cb3d0c65d5bcced533b50c977657bd80eab25d717fbceb4f06f4f14f34cba93a799382757aab1da6c04f6924cacccd5690b9c8ea2d2edd9d483c74b37aaf492d679d59151ecd5791aff2cc29dda1e9252a68e17737de0187284f67eb4d394f8e2135fa9bba78f3e7cf1ee5df4af25264e4af6b431169eca3ea388ea765eed1f)
(pk 9 34 0x8d971bbcc94c6f4354ccd59ab74940fc12500c1dff47996697d3230097d1e43952a416396e1e63adc0fd5976dda3b3c0fd3c6934a2a2d8dd567683efb358283babc034247ca4ba16f345b4e0809d8520bbb3bf0cc759f38d32e0f43877532cc8f91c1f63b76860a4e52f34f9b9c823b139aae5da1c6f4e2cc1ff53666cc31ed14bccbd7b128103ba5f1ebc9747c11e784a1f3da11e6f647c03ff0a5faf36780b49d31d6610a53d8e9a65cb323f96436b4924c48b4c7714a2935bcdbb1ccc83033d509adbb66a1fb87976b6f4577d36c2aeff53cb880a1f3b47df99ed15458732e291f6740fa3ee23b7cdfe8f8ed7982ae243ec3ceccd427390e1371af11d66611efb664377990fa9a4cb392117c392933e9ebd257b4cb022ce65ee6cd1dac9b072255ecf49a9a57f68723b36e99e76e76c2c376ab91cdbca4f67aa11dc14a3a47bb3f))))
(pk 9 21 0x1c91c845bdab89225ed4b8727e1c925e79e678ee7bd7c3e79949b3679b3ed4dd68427b9f87c425bc3b89c7211bac1f0fe69f93e859414cb79dbfa07c0676ce084607ced86a6325e48fccd24b95364c5ec76a14734c2cf3ad0f9261ffe0efb6443b47cad3deec793a366290c5ab9db98dd9dbcd2342d1e029b24607fcdea797b4b8a50d666ed36769dab6642965c980621ca1df1b4866517e399e5f0f82f719761e78a0f47c1798f8fc76a2c24e82f03fb493ff67b9cea4d642118edd607c8e3efab359443fa65a3e0f63b8fbe07c8ee3216681fcb148bb93398398eed8f39cd9ff98e2b8bc766788e460bc0f07f2a7eac47e1c1cc98ec52fd6ca9ee71d08d5f21693b5ce64d985257126655f49a1982393dcb92368e66e4fc366997ad414fde3247a491cab9c67479871cef61e39d3c91a38c7c60665a11ac3ac1d5ac7e33cbc5053733ef571cd7a7fbbaf))
(br 88
(br 184
(pk 9 23 0xfde71ecc1735391d36178fc217cbac030a7c9d36da66934e4e69ce0b560f8fd7cf38cfca6e699ce8441076c91f17c2ffab340fb0d3a9655103b8dea919cdb6427e2aff6dcf96ee0dcb47802e79f39dec730aa266b4cdd9dadc7fb710ee9fdf5b8e8e54fb31efbcefa38481f1ca8b6fd4739905ef3bbe7da53a91cc1b4e677e770391f17c77f2fcb372ccf3e547573beeb398e9dfe36d47da9fb61dff4999217f681e6c0a96dfee3538bea7aad6eef039568e069bb34c0ebd2ec85b323bd56e7bd914db5b77becbbb0ff3cca366ee7c3f5ba3e67c321b4c69d39220328b3c488f9ed0c1c733b00dad65ba4aab71a7700d9e28fcb6a074eeab1ddd9f7da4da192b25ecb921ac8f8e4779eff696539ecced73947773221e55bb2d9e178fc2e3967265d9176fda7873fe64bcf69456f6e93768e1fa994e370dd1cf57d324ea5de154f1faef37719b6ea4b2c9499960e7e2a6750d9e3fb7193fad9432cadc05fd3f00d4f23fc817b98dce98a494fa39087f7287e0e77a380f4442148d1a70cdde7f39bb3b43e7b4da5d33578e53a64bd2bff2074ab8e98f846139db6c736b4f8ddda66ae8597bb3f54f2ad447edc425da39f215ea9787)
(pk 8 29 0x79e579f6be5459655f08d852e39478c5598a4fcd31ec4936afab4b3bd0fdb326272936108d7a7facd22ad478a7573b40a18dc7661b2f6b4c514846a27b4be798472f347cadf7681f9379abe0efe29e296a0a68a8f094308c5291c9289d1ec3fcb99062d10a61164537725fb46787da659ecceced6595b2cf292be092b36cf107be758b3cd435580fe78ec36759feb3424e3d81de8e553c94d31deecf72afb5a494eb07ef6cfdd8f68f99e76c91c84d861fb3d5af9263da7cbd9da8fbf528ff31ed31431885f3e7dcddf3b48eb4c076cd5de60efcdbb4fa8b0eed59a7e2934d0c29bd0907e76d5fb40714c57e8cc8dbdd9b3ff5e9334475d621f6cb93676f9e795f36fcceb1df773))
(pk 9 25 0x9453db9b79475853ebd471f7f9d0e0f252a6b7399283e795b18953ff4ba4c0407ce4dba22f9cc84b8b481f18a5db24b9cfb451d295ea399acfb14b3c1fe701f396d812f403ffcb14528e5b68f433b66dff56608efe799f96a25c48e67c33e5968f96ecba4ccbab11f28d5a52adcc61b962f21b5b6874c4b692ec82fa786f03e03ffaf88f88ffc862ff304940e0fa4d562b8a50dec3c508683e699c862035b29dc6ec93d9ea8f8a3a5ccfbcb23a9f323ff2c59995b83cf9ef8d9737cd580d39da62ed334e0a6cfc903e033f51f719267e7c850e9e59f4f12081ddeab00d4e47ca7792b3fd71cd2ab6595f29f230af2ae86a6908f63167f3a64bd2931da643b6cfb0ee9a23ef66d8c44b7b6047be31fae67e39a1bbe7b9b21e4828e6e30380da18bf5b7a4469c6e994fcb48157cf7791862efa6c1e48d1db67d8435459442b3d7a8753db2ef53a55c84d34bbb)))))))
(br 157
(br 179
(br 111
(pk 7 22 0x67e55b9fd3ecd05439924e1deedee125fc6eb727893b919bb5af769df0525b7f66bcd5e9713facf59bb2b563e1d64b2bddbb6086cdbe69658e23a113c019391a371fe9c37dda7cdde50536fdcdb7be48c8da8c953f5b1c15eec961d727c698ea7c766b67856a7ff3db133dc271e7d79aadb6c033d784c2d72784c3fbdc644e3963b6c759ea78dc48bc7fe3)
(br 107
(pk 8 23 0xe304b8ce936fe293c14af4cc516fbdd2ef5b767d4b6f8aa755e1b85bce84a5b7addaf713d22cb300f5d2e2f3fdac64e3859ff8317b254bd526ce8b3f5875f52278c8324390bdeabbeafb081384bd3aad578bca5ec26e0caa8eec904e536a723dc5e4f01e5de453f742689db0ee11dd71f6321bf726794c375ab965edb517b20cd7cdbf71fffc3b9947456a392ce978fb57f6859bb7be65e307249b1bc39ff33a9a0ca8b55a257c48278bc2593ade46d2a8c9740e0bceb2cb8bf42ef6489f8c072bf2ad69225592325ff189c3d8ceeca6ff8bb71e125f29662b50ad4320743b764f2bc4c3a2b50c84a4fd67f864afd1db3b)
(pk 8 27 0x5ef589e6ced81cdb698ede66c92c0e0bc9e3b4bafc846e8cbbe133dc27944ef65e4da96b8770b3aaa03e4a492af9e13f763d8ee6b336be84377cca3068bb166aacd7b83926f7d5d0e976d8976ae0f4455d5ef4438df993f5f0ece2eb8d6f7278c87572134db2b526d27afdae029709877c22136c9e3aa261877ba7d5e6bae554d96babed5d44645efe7b84f2fe51382abcc9d252abf56deecd612e27fb72fd84c7c5edb3cfd61e1fd9e54d2fcdee8347242aa2527c5ef73a0bd147d1dcf31387fd90ee85eee758389515aa48770be2fca1f6dde60af7653fb8a2be2f5c90e43be9153fb6177ee63df82f0f31ebc5dec86f4515aa1cf75f8397eaf0a6e1b8e8266ce2aaa979f6076534c76f313a705f245df82693af41af325bf80e04f112d1a7d13b77c61b3ee334f)))
(br 174
(br 171
(pk 8 23 0x17e55608ba6d936fb314c1d98c177d85eebf1978bd0e6dde95edb3798e0e267a89ef157a875fa9f289942f2305248a6ccad47fbdcaa0e495fb72f59fe2f6dec8c9fa26d310d424d0a6378281db90ed2412fcff5af4086a1bf36d65eaa09e532cb97e055e5395a80e3eea8bb2e33445ebb68864920991433b32654f23b0bc85eaa9ddb6f149909915553bed78cf14a723a5c051472873c53c9276cfb376497598f82fdc88d7ac233cb66494b9f6ff678e68827edf9826e35e9f675bfd3e453cb72f30be6c17d786417864842ba4a1cf29779d5d7)
(br 79
(pk 7 31 0x77ffc77086bd50b2ed1deeddbcc2496834f50988efa1bffe819de425f6582f91b4caf5376deb730a9ff20a3e44dfcee9eeefe55734c94db53ddcde374faf565e346da3b2bd69dec5147769b7a117d94fb798eb1223f755506a9e065ef6d236a16717818467cd1697)
(br 195
(pk 8 20 0x2f7efa9a6a6b2be50b3ce16dec68fd06985eedc933eb35bb4251c134e7af6a38e8abcd6ed126ab5c628bc17b8ca73f08b3f72d667a80c09d79f62b513c6f94f505e8e87fc63a8b3c957e3c271ed4ef4a65b5f221f76dea72f8f324e6dea51fd11b4f010aec52a88b3c8dcf9f8bfe75714125d13ca256a7e8480bcfd657a65b520988b11cbb17856a27e52ae79f2f5e599484ff137acfb31547dcf77ca16a27dabe9e166a3afc6eddb)
(pk 9 26 0xa73d69ea2c539c4dcfb569747efd7fb8c92c21c5eb4dd105f8d15ea2265390bd6fdac451c7d3289362fa062484eb9afb61f9fdb7eec13516388ad492a2597a5c25ee36dbfdaf543f7c87e844227db9b79b8ad4d36b9ebea7da9a123f3f8ddef36d0b74cf566c130c8bcf5134dc8a0bc763f53432aab30fe27f7b2e161fff46fb7826d76ec8ae35167aabe8f58dd475343bb76cf11ff447dbc7e847f2b576ff8382238377f47e377976a17fe7ee59766d488f6e4b3fdf5f291b4fd2fd4cf53e8f3fa23d115abb69c17aa95449ffbb29d6a404aa9574c899eefae162651d74a0612f5253cbe19e46d0cf9eed10bfe9a32f14d85bb492cafd67a1c8af72cbdc6cb6ecfabd48da69bfe88766fb615e2f131feca1c1476de12ed0bf663ff28bb42ea65c2ca2922109aaa9f6caa42e8b6f1905d7f425b5b6ca1c13e82bb506bd6ff7c9347f89f19c5ec6b256fd3e077a84cab8d76e5a8b6db08729d3c6e13ef2551a55279f9f4ddfac5f144fdda2f9764692c27ee1febadc95064dc9ffd31f305c6d77fb6e9ceebd6729a1c94d95c6d77bd3453fba7d439c7ee0aa765f93fdbb6b8b54c4716151609c2cb97ff3))))
(br 194
(br 178
(pk 7 27 0x85873d3133ea8ae6794a4c6ba22791c19f7639fc76029f4d944c7659b9fdecfb7ac2b89e13dfc2785774c3ea4da384f196c877eb26e4c1c1ade3d88f57fcf5d3a506554722419f91fc8fda76a6d44527b13d5a37990ae23a57e8705967f7bb3cb6bba451faacb8313f4f937b18e4f71f95cfd9888a33cd86b2bd3c2b9d873544ff3)
(br 79
(pk 7 32 0x1b957fabf540c0eff48b768ec52c20cfac17cc9fe997adda4e9467091bbe48eafd556a9ef144e02377caf55ea06c2bf4983bcf8a424199700ea7b72bd1957d848af599cf77555e84d11b5a2bf7ac52759152efb25e64932e8a58476b376bdb6c195165bdd4f617c8ddac47a6b246b2c659a89eeff371d8cb6c8be62b5)
(pk 9 30 0x11ebc26f6afeb1848ae976b823b539e7e6a74a7d15c2ffa871b73dff4fdb1a5c9b3b3fd1b7e5fd3cfd26da79f9facf35a5d2c029dfa83c7ee303a9e2edd6fd7992d6329e1c9caa3b535459d6990908d0b28b5fa56d9b5933c1974711a3d5c5539390bdcfe4b238fc717ddc60649865ab8aeb1a9efb3cc7adf9a6e29b54aa729df4bfb19e696718e2fa897cc0e4ebb9b7b3dfa6b3d7ccdc7ff9a27991cfdf9f599e6dfe656ac26793c4d8ca9ef15fa7d8fc2f99c8e7d7c80ef925f59faa792e13e4148eff63906df71f8cbcc7cc13709df27dbdc7e7f23bfd869a5535a9af146e4f33cad49a79b3cd6720fc0e65f732c8c153ef58cbbe2ee4e14f19f31235df825f629679b94b809b69ac52cf255f9f623a5c19373d69689d8d64a4f1fa554af91ed1c4a2316aef88e246452cf7accf27ed47ba6ead687697a6944944e27bd629678bcff392fc970bcb2327aced6633c9f92329d878a7d11cbdd5aca8a799282d43bf318b727b5e85759bfc712108efd5f1cb5756b27b47acd6675e9f6ed5153c976cf92b595)))
(br 199
(pk 9 26 0x4a76f2e554bb8d5a5c5630bcfb57bfe5df55f4736d2ad8db7a6d123a2712cbe44f1925c4dec7f8ca4dea5cb09d42f54d22c2764364a4b2118ae77326cdb27dac642990bceac7c29a68ff47c9049cbb42f9d73c7f8ca8b3f6c6797c268343b96a5eb19dfe12db13c099cb717c877097da6526191d982d9f30c7ebced5571ac65d388a45f13c8ec2f338cec1cf69ed2e3b05e7bc26cce23fe706a8765c56456b4413cec2f08d548a2b51caf6540bfb55456a3bd91b34b8e68cc8b77ab055f6de9767a65bb768ad724fb08e029c7d523aa519b7989e3230db8e3b6946784d5e4e4cbfc4d3dbbd5e229d95f973f2da7d04c17e43fb70bd7ad904dda01a1cc14ca54f6bd07b8d7e943b3d6951c7abdd54764571af4f5acfcf6c5513c931c0ef90ee02123f6cb72bd5f846ff7adb64dbe43b84c99efe625388aa945e334f)
(br 189
(pk 9 23 0x775faf358c2794ff464424a4f31f5cb909e2f05ee3c238b6c7d0df1c379565b082f0f7b9fc79a37d67e92b8a3dbd6196ab83271f51fa7ed14bb78f60c9b8ecfd11b069366e43541df710df6f01d9e232a95c9b388dad14df98d6d9b8dae375eadb1b9cd38f588da74a7ac98e23715467ccb1bab6cb3b23a62786b51373d42957ccf359b6ce4f6dd92a32269fc4af99e62781cc11957bb593361da13f1ec98d52ad1195f836d7e63b315dac92fdb6721cd796d255f4953d63294192687fae371f5e645638de873ecdbf5bdc140eef1b89897669e109e424dc74e9e296daa9e63b9b1fc5334c79cdeedb27b58e9a1e44f4a253b1f64c3fd155191bbd7b183b60cd87d19339bb1dbec3f9ded9568b17bbb6da36d293d4773f69a6de4a13c2ab4c7cfb0ce484b54e4f51c5ac2af799c32f5bb5b63b3ed36f56c9b68947)
(pk 8 24 0xdd9eca70e3b78c8625eeecdc32da971750a7199b1799eaf8705c660be75cf5c995f4da4c2f6b5557adafda0bc32d7a78afedfb213f6c3b991ec3b93559714e32cf6bb65b78461883ceb5699eeadb2acbbb574a78115c247eb5f241ed91c497dbcf66beedf2db29324a232b20e39e3ed3c4f30555aed956a5c04fedb6edacaacf13eef657d64abe59976d813a9bd5acd77c9f3eb3d78c6b3f3b7272cf5aab054d1ac75358d66f9ef59ed09c8fec72e2d5abbeed0fe716507faa320e7a939eb4f3d51a3585f6f4413a70a4a7aa3b24fb7647f53eeca253f1ae45105439da52712e423078edbb03fac6e7655f4decce30c90eb98e6becd949e35eda5))))))
(br 130
(br 161
(pk 9 35 0x2cb0a3ddefd4fa5ddd1c405fe374b5e905fa3f7cb2c0e7f738f7b2a2caab31ef08ba9b7d808e2af9ceeeff9d623b08b74ffe4142bf3809cebaff00f5c3b0effcaf3f239b8afeea3d0e608b2d7473eceb73bf46eafcc84f5565b9cc578237977306ffe46a65b27d42d4e539fb2bc14bd8c47b9885eb9f949ce3f2ca9c7657bded8f4c47858e2bd3febdccb8a5d5f3ad37b7896f5f24ff5fb6f4b9767591a07139f5950b15efe2bb29f646829f79d4e94a71dc6de9b1cfe50b1498b5ec6b6c94731cde5b893caf7d842a742d5faf783927e8dcec65d7d50dd4ee71c47761cf003d7782f9539ce76c90e7ffb7a643bb6d1e4acf58fcc37084dcc125b9c3075c0636f21ef9979b79343baa02e61ccef297a0ecf1661de521552e65b1d4b908b7ea44d0a663eade913151eaa57d0ae24b62de7daf459b049c1c1dbe7818775faf23c7713e7f77c0eead73ef241dcaf3b6baf299834e798e7cbad442fef93267c9b268f99b473d8a76c8f4b0c1f)
(br 175
(pk 8 25 0x1f8743be6a9f3a1c3f7f21ed9d61bd7b5c2fc2c3a025b72c86d7016da6c714dd5efa42d0edc7c9e414e7cc586d76cc7e7fc918f0c287298e7727e75648776d90ab8704fa860be67f315aeaf2eff805aa0b6c96bf9fa90c9262975555e39326be4f9d8e9fe9c27a11b7f9890ed287ffef38734e3798dc7057c808be7f5b8775339f24a336211325430f954373adc8bea73f89ab7314855e4a1271)
(pk 9 32 0x7e208751554cb85aac3beb449ba68577b25052b7d39261f03b95f4f9809747ad52e8eaae3ceb578f2693cd53055a0fa2dabe593cdecfb0ff5d6347956bc94ba3c94894291e5cf363add951e57a56d91c7448398fc3baa9660ef2796a6aaccb127b4aa3cc5a2b75391d5f533cf240bf8e7c92e96482a9fcdb93ad5e0fa5b134e2251cc1baab731c81cce09d6e4db5e99d4b3a2f54b633b272c3f5c89c3f1ce4e54e77b0fc4a3c38aaf6c3a734a650a7ed3f9b5ffc751f665926890b41f325566127b25097fc05364b093d904927a90557addccaa55ff07cb94d81573d4845976a6905f265d599726127b5ba9ea64bb14ffdb4791cba7620d63bbe4bce2fa16f90504e6c96b74789a659723b483f0cf32be73a4c7e41f342c390f8736e12a7697aa1c52628ecba7b31d2d14791e6469ff2c98a4157a64ba02932392a16f2f14af37fabc65bc67725d8a43a09e75478acc3cbdba91e6f32ae7eb9fddc972692f9819c50f1fd609e7b67fd4d6e027ecdb99e61497122aff5555e8589a5d239c57536e19e61f32ccbf336f413f21a17923cc73ab0549abfbe0f9c5fc3c87dfe3939b4a1)))
(br 166
(br 167
(br 164
(pk 8 23 0x125fe4c52963ad1566352936dbab7d607554ee54c9c6ec71368942d265ba512ff8ed0e556eb04952b7dd6f947bba5582cb15d633fa1af476af8d9fec71bc7686373fc2bd736cf9503be57e4b5b8fc3792c6060561b4344b4e6def2257d12c2c1dcdb66ccb373fdc51e427643a8fd23fc30fb1baf936760ee86a067d9a69575baff4c47657a21ed97fc752615b7dbf7dcffabcb639ffa49f7eb4bfa1b4cb7b896adfa7d3041ccb3fbdd04f23b4310dfc7ef77e8653fd7b692b95fcfe7)
(br 174
(pk 8 19 0x145e4571d93191694da19c692f0d9efae070931dc6d2f51b8296a44f43d53be4a8390f65ce7b2aeb9375b21c39eea7a81a8b2ac3cf26da7f4d94373b5f6c7034a94c4929e3b80edbf716a47cd9ea4859af375651ad2b60777f4936766b926aecce7eb2ee86adeddbfd366bc898e3be73f94da6876571d109ed76dd6a7731efc1b5fa44b7814dbf5ab6541ef73441c118e260b7156f3ebfc2ba53ff48dc7df66fd3fe1857d74918dcb39849fe6ea9e39b4c25cab5265eb9eef0c07d22ef0e25f1d5da86788ea8eda412f23a93fe09cf6c9455a2735bab6cf38f6cf67ac4a7d7e719d9c4d9098721944e2a2c25b7df137b7d4f26e1aa8b786273b05b93deece3217a49b86d78f5d8a34f21aab99550d824315e6caba498ecc699b8f1eb9bab182f6b3)
(br 179
(pk 8 29 0x1771d4f7e3aaef4fb29069bcff2b8ffe74f8df2a279c69f3b35adbb4afce7a9e7ab7c8d36d478ae7349b7224c0f3edc317f96eefede609296f4f69127ee87697f21efc93259579ddea71ba7d7e3b56e56be1a6737fd11da7fd615db625bb77501d37f24a8bb73a728ee41dd1ac92521648dbc78ea926e0ff85753b4aac6ea2cdb5fef0764aacf932a8ae6e4afd1757ff38577fb04953aa2d8eae6bd49bfc632ae3a8622d4370c54fddbd6dcb3e63684dbacabb72d260aa997fcfb4c6d599b21ffff9c96f96da9dec3f8bba9a7ebeca14dee9dcda838afbaa6c2981c75ddb1aef056492bfea9b573e395bdce33a6ce6dc9bb2d462511ef56be3b56d4f2a0c4245709ffe3b7b1d51eff692acaacc6c43a81ac6eaf70c555459c79206e8a45a772f032be5bd8e3abd92a4debd7)
(br 189
(pk 8 23 0x3ddff647b248f75f57d2a1c76930869f4060bce304fcea49b666e1dc2d9f54e7a71b7d53ab6594ce73b986e13f6eb4a7376af862916e607767836d7cf4f29f0b36c3777b28dfa8f798893d54e916fa24734920753dce4104b5aaa51cdeed981d55b7566e57e731c4f6d9bd5fcfd3faadeb6db340e139fa457e1dc2d0e4fa26d98336038e2dc9f66dfb357d5b39e1c06d28d682a6ce7aba47b654d90b4db9996a9a662b3)
(pk 9 28 0x62258ea74ab8ce2b9b6b710ee2d4faf059e8fa298b252649d69a49476ad9b1561dd314db1db89d51f455a6b7b0eebe2add42457358ef5c12989e0c78ae4149ecc7f4db64672bee67d6b85a825d6886ead2516a9ba71cd5b9e2ee4aadeca275156e9aa3ca8a3ce6f708b0ef226e536753dacc1feed458e21f849d498db89e91b8cbb66a6cfaa7db49b3cf778f071736da3d2063de3fddd299b2cf25371426f6dcd26dcbd656eed9eade7036e28fee8bb25349a3ec62cd1fb79af920aa27e4aaa2634ce71db067b74fb2c89eb936de9dca219fd71ebf6e476dd90ed7651d9f6aa9dc365bb575a6ed5536388391ef58528accddf38b30c4247e378e2fe7b81dcedde4e9262e748a8b48ce757e55ce62ba4cabaedb4a2e236d6df736d511d87557e8a62ee91ad7cf0b6fb89196eae77d3e5e21d529db9efa69f0b)))))
(br 171
(br 164
(pk 9 24 0xca9286596aebf0141524e2c7d9a7913163e117b32c9270b43d998cc5821ba8ed5da498e592a364ad6c9880cc5657d9ac4903bfebdb67ad31af9ea0731ce2f79b3d64dbb24e097f80e3886d3123ec9fefb35b2a6d1edb57ef43a9f65a4c426cdb92b36a77366fddf237d594f5e91760238d38c1077d17e8eb77bd580a856eafaa6cb182438ed2ca0459241fdc4e03dba91aad3754628e9acd32bd2479fd32c48710e224faf6afd2b9946c90d8b6b74091b3f83814dce3ecc2cbce260a3cfa1c408044a1add5d88b78e4e1c40e05bf433ebfd8689d4f1191ef59fd96427d437fde8b7077bb294efad2fd02d851ec63fb79398e0301ced527048e4abd6d212268509c6c0af7ab5744752bf6afda97daab6c98e355b45b6501f1d5bc5dff57cf57d2afddc194d8e5707860daae770dd608286eafc858e6cd94c3767d94375d30ddfd2533f7dc7fcb32d760636fad7cff32991a87572a1981e3957b534ffc0e3eaaf2cbb57c92f197939fa7fd3ce73bbedc9655f2888db6bd39dfdeea72886ea8d5196c7c0abffe1779ec67ba7d3ba6c14e707a7a3c24495ba69a7c0e7dc99ffebcf)
(br 152
(pk 9 31 0x19e5bbfe3f39b2250b3eabe0201b297f36dc90feeff39ef4233c0c9c86c7a2cd39c5bee3752091692dad14bf390fab9ce36c95784879e72bb29451ccf9dd9a9bef8576bab7fd631d9e12917bb29eee4e1ba23a92b8e8578bbb9f81ab7cb38e77d086c5df1ad2f771846caf257a8b3f349b9dcaf4d84df9c47d075ff1d4491f586cc77525bc5fa1d956ef73f4f27fe76ce893ccf33df64c1c68982863af585b31c79cf0957a6db21df5d6cc718271952770f322cfe9f094d91bdf21fd69336b5e951d56eac6693d8d67bfd4f21d1c8586a86a4d3ba6d7aa554ec7124750eaf2390a2da773898efa7af1b48a3b3941c5978ed269ff67939a52626982469feac497940d233d73d922b9399fc62ee1cea4b7545a5d225c50f3b923953d52ac13fcea4cb7927946198e865dbf59eadfb80227fbbff3d5)
(br 188
(br 76
(pk 7 20 0xe724a2ae1273d5b37fd6e9769196a465e792dcdd4d82d9efc624b8f3c20aad40f9c9273ffa6f2ccf0eec976bd53cd9f7489edcc7b234c113a9ee365691d7b9250e5c7f4b92eb895f22020d8fb69c30b8ad49d2450feecf0e9a7fe2819f6f7723a1f3b48d37f2ed0f868d3d9d1)
(pk 9 26 0x6e22ec2ca340f1c7d9b48d9a512b84ab67bb885265d3ee78719b71b6fb15733e622bb24f5470927364e698849d02ba5544926df93cfea3eb4ca7cd719eaa7a3a6cda9d3d61c27fc92ff649f6cad96b9fe0371b45700744e7975bb3421a129b27cb3fd7a794db8e196e7a8ae930868e38e86a99cc24c79b3eebc97d273bbc14f659a0b7ee17c73a773bf82ee1d8d649f6018293a18ea44c105b3992ae7adbdc5f6d9feac9566827cf669350ecb39c4e8213b9f8c0bb25bc3037cead8e84b3c5f649b34ea9a55c6fd4366a6cc9b7f722d82853539fa659349c21a86cd1f48287b213fe65a1d9ab7ab31d96e3ef1b28214c3673fbb2cb68bea7755dde96d3605ab0e39ae34abf84e7fd2bb8fe1d08b35b24b8996cfd711bfe6cb99af23f731d098ecfee95b639570e63e7a44ef918f28267b1d0b578b7d2d9ea50f298e8603e715be7638b7d56129b05b66938375fc8e42c76799e4e0b6870a4f))
(pk 8 26 0x433bad25da9d22a791f9d2acaf73ebfc2347a498b9e0702bbee6558934c27d7d9ad622dbd48e597a4a454e5d9c0c6223bd96f8edb4da160113897497184f7c027b57d4f872adababe2bff97ad329ee39b2b7f6c2ef5f1e18697939a3d229c12ca6d25b8974e34526016c8871189e01a9e1bd402d673add3ccc4d24226abe7b6cb5d8e8700f3e58d344d609ee9ea4a2e6416e291698b9ce22468bc0c0356cfb42db8b5dce86af8465bc00dfc71d5c8601a9cb238b25312ee6c34c268ff8276c86db93af1367f810088d26974f84862515c61add26e44c16ba434a260bc1658e207679ede5311835e6db99d0e2db91823c4b3dce7b2ac4f79a292ff5ea4c5bead8eb6c22d0b6afb3))))
(br 175
(br 187
(pk 7 30 0xa9b1a59056e467792bed61798a5da291a3d2ed73d8636be533d4946dd2f41d21a3598a7b5ba2e84f7b17ff9fe6b88d6e9b3b1ecfb669e4246b029bad146be5a90e9748c06d03a8b3f89eeea9d9a119edae2ed8ea8235519de2a3c5daf90c090c9ead4c5aeb75233ded892aadbd5f516d9d59a71219b6bb0235d8bcf653a1d521ff9d)
(br 97
(pk 8 21 0x57c3e1c12ee5eeae2c8dc4770ebf458e255ceae8ff1e446bda2adb253fae1e618bc5dfe81fad1f92e33ecc03696a24bfc75edb66b9752ead1d63b6dfb54539b92afb6237fcdbf7a9311bf27f9f9fb40c433775225b376db76abdd21e4a1763145935f1b9ec0ebd6389eaa58f6c75a98ea5edc0acab754db6711ec12f3743761c38e381db6211bd56ec38be5541f6ecec7d486ebdb246bdbef526cc389dede1d9085e956ec7047b3a6aedb1d03a4c5ab255618711affc743b859ed572d2e1d90bdb07c0fd55fd7cf9255ff54dbdd955acc9179545321c99b73e57c3e3f43f7e1daabfce32d84e431bcaafc0e3b6f4f)
(pk 9 26 0x256b40a7f934dbf920d86134be4abfdfc57d76db50d38a7037f8fd2337046c6bfced5376041e4bf54e229effabb33352a2fb66d606f8dc76d80f0e176affadd029c449fd2bef27626de5ab8feb71c5f3545e744bf1a34eb5855cd69184945dea2da3d2e02dc8776f4b67b12e7faab203f7ad98b519db542ddfaf98db198df597bb64d8f5c35e8fc795e87ebec7039df211dadd1fac9533da5d24a9fe9b7db37ed8c87b64869d1ef536da19f46f4f05f921ca763b8c9d96f70380916cfdeb5fa55236d4aafe917fe24bfc53c1ddf7ca869babedb439ffb51d51eafcd877eb3f94f3a71a2217962705359242fa1218eb8adc46e0b5cd3f18d49fd32ff92c9e29e1d8d1b94ef9c758c870bff2a78ddb319e5b10badaa0bc65d111aa84bd2e02b72eb72741ac470c92d98debe1baabd54f289d4fffb24f710aa9ddbd7)))
(br 153
(br 187
(pk 9 24 0x4b4d3e1165585c2c4cda5421a9c10d84bde0965b795f318b616f16f6da7d6dc8793aaa1ba1716c5e15ef285974afdca8ed4b25736c753e476e422c2ff70ebbb1e55932a94edbcf73f95d0b774ba37017b51659478b65e241326a7a4a449b28fad40cf65d02d5b8c9b7f4a8aedb3b137a46eaa4da17dd0772e8f2757b44f04fedb3da81964382763c9ef3722c3f9da1288f75fb797a9b9126d1eaf9e5ee5babcb2afd54935721c09c70ae75bbca541345a596858777bee49324954f27522d5c5ebb29da4a29b42c21a422b9746ee25aec15d5a423a5aae3c5d9ce47eae97b5af65822d0ba2c85bf931b56479af8f066c4c66d8aaf9d4ba3cd2f15dc691db0f66da2d94eebdd5f8831e73a36bd5f5e9f647c890b2b8f22f2ccf8a069b7b516d2d30efbb09b7f34c8d65a9d1ea78dd40c5773b2a1ceeed285c5b36c773571784e9291ff)
(pk 8 25 0x1b3bb7bbfcbb7a974f52b81fa06919081b539ff8da2d47fcc0c84144f9b0ddeb3a86069f7cb2b8c6e976ab0eeff0105715267af3982639948526bd263b7abe5d3a9313bb287263546dfdde703e5ddd9ce49a71315b47f18229aab2f3a9d27fedb4d9fe5a99b0979c0cdb76f0ee32f47974ea07ea9823faacec60895e9dd357a77f8ed24ee9241dec7230ec6e1bd254f3826e25a8a07b79d21a212cfe3acb312d4a3cea3ac99753642a715cc1af47216b1b7101af5b7298b9db2ff57926b74243b4e8e1fedb465eaa8e12e757c055676281a3ae93158ce73fb6a60d78087734d9685b6f762acc536d5d6357c043b97418db40c65e1257b050bdbcdb6b3575558c91893a80a165160946bc0ad69267))
(br 208
(pk 5 13 0x55ade7ae8c2c382dbc6e2fa4cc17e9ef3153d5f)
(br 161
(br 174
(pk 6 16 0x1ecee8a3cf2a2d22178d3ab0c7efd0773dd3d96db5ba51782339821bfca9e42fd69658fe6d31)
(br 179
(br 65
(pk 8 18 0x2a7c9b7f4bb8c47ab53c87f92aa554f7acc53ea41f6cb5d47dc8f7ad2fa473e73dca7934f6d2e7db2f4f78f325471c2f3d83e07cf5cfd7c07970470e7384dbddb097f036dfdd668cbcc17bd536f07c674d9ccf632f58cdbc9e60b6c4713c7be72680bdd8af2f05225c79cfb0de8a6d4ea79e0fc8ab2fa4f6d72ab98e7373c173bbdc553df273609a5549f7f422c90f5460aee11a1b5eb0a57da436e36d813b)
(br 52
(pk 7 15 0x750773aade43ed748b1c9fdb3bc23a29b39d095327ded22cc14b36f668734b9b07c07f7304b52d7aa3e7492d957e956bb65cefa43be53e77a5c96c756ca2034a95f0f9efb7ce777289625f3a10ae0aaba5a673b6dee77536fe4f)
(pk 9 31 0xe72a6fe62bba03d5afdeb13ca25f87d2217b6c03ef8a24d9b29e0322dae37704580d9246b5c14d302b15c6f5a9c84ec376db5cc103b1cf763bc83e9b217ae7c7b238f7dd1eeadb646b48bb95f7f6d8118322d4f1c75f6d83fdf0c5ae23c310121ebe7603015727c96fef99b1ed4f23421aefa5d37637b90b78260a9f458f67f0c53602db4ab8c159af751673fc98242a7897a5eb69a533983df38380efb6deb19cc7911982bd0f60f4497714609eeac18f7caf6df3e134ab7f9b36f17b6c60abeb1b487c9b39c146c9e1e0cb8ae11b720fb7158f9c2f01808ab0b08db93157a9f38a6deea55ff36d3ec85bd8fe2687c699e6c63ab98fe07c9c4f5fd7ce73fb4aad7e27a17382134ff36db36f4ba458bc0573b974ff380c7f0398189f01eb954fef5846bd5f81e9c512be38065939bfca5e5bd9a42e3693f98202a7d55fbd601118c701bbbf208bef8f2119a722ca7cd80ec723a6c857ef5846e28dc83953a27f63bd6f9a1a3da6cfe01afc9e55d734bbe2f1e4ff11cf98e269ef6c3b66816ac0ba5367f0fee0c5b)))
(pk 9 29 0x1fdce1ab8ced75ba3f9b8583e07c0f976166087057ef7793572635f6c8cbcc11bcec6e4435abede8e0cbebe6e42fe412e175f5e8774203e4ab9e2d8ec6e976c77b8fd7e8eaf1b9fc85b21dea67eaf69cbd6da23b9c91a6ebe5d9b6e2ae1d897455f197a62a765a7cd348d5be2b9cea2a7a0642df651d728d8c670eebd4d9dd07cfb659a69baab258c1f7baf76cafa784d140cec6fce423f3e8dd1a63b9b6963a753d7bfe29fcedbcbb36d5394ff95e9fd0b2c810ec774b2b2a22ebca395655cefbd11d6cbc91d5877fef64688b677ae25cd859554dc8d764bfc90e235162ef4c2c3bbf389fb604ef7b6d6f043abc9ad4f39d5678bfebd7c976f6670ae3b4389d3662a44235ebc5022164c6ac3bbe916a2c7fbd8bc05230ee6b2ebc148b6ebe24648eaa457a5d481c2cd61dc82ab7ebe545846d24699a608104e04aea7ede2584bd5eadb691a9cd32353e55f75fb1e255eacc55babd039eca204b23f4a877fa9b639b63bb2cdce739cf64f2a7b501de2d9ff56f6975688f1fde7fcb63daecb75e4a988d45be48b623eae6d2fa47f1f9fe79e77cb4aaf5c3aeb8ecd97b781b6faa6de69a3ddf48b5ebe047ae9b09c27ab56bd627b290dba6cbd8c7ee95c2bed55fdbaf73)))
(pk 8 31 0x2bc3ded424bd9e5ea91b50eaf476e23f5b8af31305a526fef06aa3c7f2bdcdad2256ee421cfe7d98bdb7233a45a4d6ef8ff8eaf1795f3b2ab5cd6ad3ab72f949acc31af68fdbc127336d03ca62f48a3c76b18bf0b3e8b3370932dfca9e60b48af44dc8d7442fa2c1bced267328d8c7917a447baf1ee9ea2c93d259b5fd623abe2eb721895beab71782413993ee760addfd4f2dfe4c6d1674cf5843748370d905a5decb0e0b69dca37ec715c5be699c0cab9525ab60c41cd3eb4ffb8c16b966496e40e3739c9c33495619dd0b5553d617b9e94ab1d26bb0978f7ab3102ae56bf955c0ce8f1c9)))))))
(br 175
(br 118
(pk 8 27 0x3fc6e1c45f4106ffec27e35ae4371b0ebba14e7db0bf0b216fe3fa179a55867f945556d6d84ce687ee17cf987ae38a72981c7141adbc7efd21a53b7f33e85e24a5578c71f85e860a615b54a9ffbe1ded9cef3149e4955f091da19af29973458e55ae75fb8260f92197dd41a3881c97e67c97c6eaf0bc961c3a7963d8dddf56f398596dc55dbce6b19f87efe5ba2f1ec7617a51d7932e252bdb66573b5defab9285e78ad77581cd638abf92875139aa8ea13295faf0a6a990404dcf6433db71f92bdca6437cb2ab61b714b69dd4a61dbef3994866c42069cf84e7f310f9ce8f9218a6f079d22d8496378e90f6c0e1b66c1a3ac2deb7b8389edcdce4303d4dfc421de7cb1ec6f630f673359f63b21e71d30eda506e1da164d7a167fbb)
(br 112
(pk 9 30 0x3d2609eddea7f1f7f5efe657ebc4c66ce89a6695bfba412533155e3b3f3dbfc04db3885bbacdbfc56c3d71c4c52eabdcca2248410dba7f7efc89d7e10907e48da70392c3b94f0a7cbe94f3a5910e3563004faa7edc31fc3cf9c2538ffcd0bdd8ed3dd3ca78ee730eff99a249228f9bfc1fee5d3145d3b5790ecc21ed90d07ccfad987ff21fb140e42fdc27af1257486744d127f471212f81d7fdd9374e3b1ca4c25eab77fb661da4a51e0fc9d443f21dc829163bbb782118befebf58c73dbcb26580a55bbdc1e7cbe9bbc25eb5e1bd4721d858492526ff17824cbb32fdb1d49d62f132bd72197877534f674f14c505345b2c83c4ec9794d9f63edc1d9853dee86979f134db25fe66cde65ca19d9e6924f8ea9a37b0ab85e1d6da9be295f4db25e63fe6494aed4f50e4599324c263b57d5ebd4a8506893420f2f89cfffd04c1fe62707d5ee2f43a2511cadc7f1fbcd4f5b9f44df2860e1f)
(br 178
(pk 9 31 0xf353c1449c26ebe656b98a9f1ab5fca2bad5c49aa5175e5112030c39f515bd54ebe68f2533d9fdb8bdcfc56f53fccbaaab69ce974a83c6e0aaf56aa8f386263a09fa89afa6171fe95bc4e45c9334267555db1150cad3f6ae731cc927639b717bbf4922763b24f7c64313d5015782ff98eed9769c491d42d5528f6768ec9dab8a5e9c339b2cfe7b4dab5d5232553dfa5bbb6c23a9d36d7f1e22a1d5218eb2282b9b8c6ecb7b8eb6fe47393ab7afe547744cfca30bdd8bf497a698892e6ade3f19d55ab8f75ed9b584e1657a3aea5d0b75d446bd1d56f3cd7b241353f6c73d3c6e7e1d4a43c2436dd507623556dcaeec75391cdac7d4ecdea85925097a5904f2413452b44651c264ca9b674db51858ea7b5032be6c4fd7e4c8cbf339f2c91b8e4772c3a98b255e94a355ea1249358bc45ff)
(br 184
(br 88
(pk 8 26 0x10f55b3091d9740e3f0dd042357ceebfaa6ff53a18ea6c84712f406f953828ceea0701ea944178c37cab717dfa1c529ed6321cf9a22f12a8bf877431fb5992863b8e0bf6c568bc4bce3feabd9fe720a0500fe4a6a1d7c42fe64bdb9055f975daf14fb16a8f56846c957d4df04420e2d4bc1436b07741104a69f353421790b4aff66936feb1eccf93bea7ac7cfb61f0e80d7fb983b86814fd7f48befa0d6de8592b9c9b399ce42bb1d6468586ff2713be0f98a43ee35f26e183ace2858fd6348fbe8669b1c1fed02f39e1a3baa1cfdd56ba9cdb6217b43554db34c90ae33ba7f4f38c036bfb2415631f81bbb)
(pk 9 27 0x7c16887497766d5bbaf944e21ff764ae61c4a2ea178459d646a86a183ed653c95c63f39abffe0ecbeccc34bb08c82e33bb945adab56b52345aadc7efd3b6be49abf2e1c87c25d6a97398e23385fb32be3b0bffc14e9e6e30f9c57f9ca2aa7cee2872edb03e07e8bd80fece9a54cde1a7569e558721ce77b535b6f91794dc903bd7cb2db6cdeac9659285ea7a1e6c53f2deab748b539084a1a6cf6d9aa6db339ce710533f4e34a7ce4f380d1f41f4f38cf538851ec5e34f34f771d8fc15fa4a3971877a20dce2a799d0dac971565d5f0ee9b092ea3d53215b406b98af806714bb6cdbafbf43bb242fa7896e9ef6e3e71bc38850281a059b0607941e1e5da8f64ba85e25aa0f3da6f713bafd399f86ee741a85b6f434b2a954d3af86ef64a85a1a6ec60a64fb9ec6699047665a98fdf34fbb3d594c9e30eedb1fbf494aa1f57ce6d9ff8f61c5cd0d26393770b39d1a776abb43896f97e6f36e1c01bbb74c921207b4cb20bc829b0571a9ca7b9a503cf63f970abbba78e50d363f5ba9c92698483c0699dfef53ff66c9c727))
(br 202
(pk 7 24 0xa92ff1ca6c7e7943a2510bc1dd0c083c5a87c4dd1f305fc67fb76f375166b6fc1df24027a665fb64d93432f31f5fbb47dba928732af5f28ab5ec0998fbfd267f0fb573c848e22976b6f661aefdbb0bdb32eb6dcc039443ec97bc557ccbca37b8c0fa5439e78edda7efcf68589a9564875c369753626bd4234365db03fb32707724abe9b3cab4ce3dd5)
(pk 9 29 0x26c25b37a6316b449f38eb63eaf95ff31767043fff3fe887ced1a731aa0b5273b37cb0aa9fc673aa1676366db3dc9aa98ab1bb50b1db09d42326945fe7121675768e4764276be9494f2a9ddd8d3554d97424770c65fd3a8e50c764307e88d9b658cba519331f097f86c3e9457c15921ff6ece5c38ab476db7fb9859d98ea65971c872b345da39a2751bd0e7f7390c2dfa8b651ad04d16798a23b8ede09754f090f90924ea87af8d98e5312c6c7c3e7fff367ab9452667125cc0f892393aa6ce6613983fe6dc9fc27669314bd33a3b49579bf33f944e48474530c9316efb0db52e1f4c4ea6cfec3b3718a424e6944992688e8bbfe133675aa68776176b8c673a9cc25ec783e6494c6d14ab7d6e894e8b3262d5ac7328cd83e433bdd9fe0f3f4e45f3587703f0c931ca19f46e4b5bd3c3b4d289e4eb1da6295c67519d84e6043e87dbb3ca18bc2b426c34141dde46e1f30eecad86cb0c741f216103f4f7381f7989809bb9b40987edd45b053761fda4357cb5219495f05436b21bfc7405ccafb76934a498bc9b393ee88fe761d871181b9da21d734d8be277183d5f6ae1af9cf633a9e98b6a734da49fe76b19e6721d4a17e1671bf))))))
(br 189
(pk 8 33 0x2fcec60c8d5451b7496aeddaf63909d85e57ed9c75545a9a69212ddbf791d71402a6b0cd84b56e739d7475b5619f39e541d5df5873b4d586f4d217e8b7cb3b77b2f1823aa2e4587576dba73bd8c21e75a8ab4ec1191d6657d54a8c36efae5b02b8dc8e60b9a1a16bd4af3bd62cce87fe74da536df43b4590ead38149724146ae476ea8b0521535547fdc143b6a4b7dd2798eaaa2db4da9ea2d6321149679654c7b2576a9c6e6b51af3e8a53625e3432be9e2e2752aaa7393c22b34ffe9a7d546ee317814fe3608727d5c91d113d375e950bd1c0609ee751b754f4b6c2d20a598e896d67fa3fbdaa9f93ebf55fbeedea3918f5eb1ecc921293)
(br 161
(br 174
(pk 7 20 0x9ff72e9d5dd7e9827ed3c03294ba9d1e4d91dec5bba53604753d87fa61671936f6bb2a803c6eb0caa793cf6c9e263b6bf4a1e616988ce09bd601949ebf953429860263e00c05f263e3f65a656e88c45dc88b5a0a642cdf5e0a64f2ddaa2f)
(br 179
(pk 8 26 0x7cb9e9a4e374febf2d4a9ec55de4e7af2382be4fe0321b65455966ea263adeb089572baaaadf2975eabe65e1dab4055f4bf81857d350b57d4563615ebe5d4a2d82adf916138ea76f032de5e876e64b4a93459afcea7f00c39d5898ebe9a9abd9b096019fd63381baf984e5fab42df57f39dac63bf5f3ea7552fd44ebe65157de8fed2045faec035520809d4a9899e27b2123a58e2a9f1f8c7517620baa89ed2c73bf7993cf4c01f032cd76af76a8a9fd6639e9a1c9e197fc857fd49f34e4daaae5cb8dda48b7ccf8bb27fe708fe952589ee348b76b0de81b79aa2f34ab55563010bdebf7)
(pk 9 25 0x717ba577302ae3dd39cffa73ee08f3b52afb4c40d45b710c5236aec4dd381262e062bf45a46dc83d5a7513c76c40d5722c5bbf29148d5627a46d15db956a1c774d03eaa5c4b03cf74ec40d5627b25ea2478f0e7b60fa797a7b5515c315d10f4e5d53cfaab13d8eaa5395d45630c5823d8e74a6ed4abdba53f25b95507956aca43d74fb66d86cbc9d4d64bdb958c1556dd5f83d2e3bd278a0af45a47b6177b74a4b882b72973049fc92ddaf9b90f3731eaa39a3c5bc7e0f11b25e6dd11df818753ac4eaa37a55d2e8f57dcc157eb1b8c73c7513d80c04dfc21aa2ce797b74973dd58e61496c9e5f8080c434ef5a501f93c4b01a3976f611a8b25b29015eaa9334d0f6eafe73d392ff205eeef39fcead927ca465e4b7cbdeaca3e62b44ec9252947bcd2e7d82e912e4bce4b9fd1e454da62477b2f5664bc1a4255e904cf259fc859bfafcd3ad4fc55956577b7b9aae5edf972d2a73c53646a597a54d2c367b1667f843b25b304fcad9baa09cfd2275928efccab7b9d611b2d4d6915cfe3fb04bd9b1fd2d4e3f263e7eb21caf3b1bc9ee70b)))
(br 152
(pk 6 21 0xb1c2cd257a23d65be7c8588c7bfd31cde2793efe515be4bc03079db9f098b78dedc9d992653bf6af4b7af7ba198e8a6b55)
(br 165
(pk 9 23 0x3b7d7df3d6f3f5bcc47ab739f2fef54788e29917f5269278a3b255d66675521ce63ed12786f4f8982f95c8a8f535da7309982aa593a934f59761630619eb02499a2765f0fd68e0a5b404a48925757aad1d0de78e249b90ec2c9f90532dbce39d25f27cb5b372c7b11f0bcd6e6092cf34687740c6e24d3c4a673ea2cd21ac6e92bddadc8dddd79b2cd68679cfb98af3ad1799cea938e62ed7aa9d1aba4bd55bee1d0b8e5c2c924ca9feb7a9ea4cbdc4f5a5335894d1c96d64a7f74f5bd9a5fc229cba8fee62df05b616d3455b7acd7ee3a927b4fc776fc859f90b4b551717771c85dc2f488b3b9ce7b7cd795ee669217ceab399829dd299e67411eae8b9cb31c9cc4d0c2fd5e26737b2fde2d21d8786f9dc86b33a9247b4b349f87f55fc05477cb9c181e97d34996a7df92d9f974d2fea06513ab697eb190c264b07d1f7e3)
(br 156
(pk 0 0 0x0)
(br 184
(pk 3 6 0x73e38627583f667f)
(br 167
(pk 9 26 0x1a597f27e415e9440ab9452ae296a51522cc7a73f39c065d9df96efc2b938a99c8373fad25dc457d93daf5242cd3c633b66ac58e8a7ddf12e3853fd104abe37f26d567a96e24a4f1d4fed62b4724909062ea4a119fd2abd8589f549b76b98a69cb711b92c49d24a7313aa84bd56988ce9b3f9d956649449d0e79569ddd3b89e4b38a1ffddd760369cceb0b28de9ea4276b5528a284f4fb63f4afb35459f83efd5b4390bdb4eed2aa7aec84fdcdb538d27eab1b577fe5d573d49eef6ec7db0db56cfeb7aacca64aa7829be160fc73453fb8872ea6c907f4db7321631f6eb7b713adb364bc230799c6382f9fa9fb6ef994cfe05d35bc9492750a675bf4e65729a77eb31c46b1cf6dc9829b6153df2d2b1829b5099d5ff8c7f7309c9e4fca8ecefa8ab7d653be5ced2adf7863bb8f524577d7a6de39e4fcd3564adc89b3f7f04dcc925ef18d27d8c3472c151556a2c94a2eee7f439cefc85b1d0eefaac9f3e9c929b6e6518f13756ea29bb6128f36dd57256f055c41dc7d631f8e1811914fd3b8533eb650ea9d)
(pk 7 29 0x1c0dea3ac3eb1383a5798b9c4f23875ff6d3bb575f8311f70b1c8636a9c037e982d99eb0575da3630ba63f453e0459914931e3c5ddc992f1250f6cc80292d5c036e526f5bacc978e9247260ab7aac036ae522fcc7276482bb6653ba7f8cf5b99141e4afb32e2453819dbdd550cd6bd)))))))))))))
(br 130
(pk 0 0 0x0)
(br 116
(pk 0 0 0x0)
(br 111
(pk 0 0 0x0)
(br 176
(pk 0 0 0x0)
(br 155
(pk 0 0 0x0)
(br 167
(pk 0 0 0x0)
(br 95
(pk 0 0 0x0)
(br 83
(pk 0 0 0x0)
(br 157
(pk 0 0 0x0)
(br 133
(br 161
(br 165
(br 76
(pk 9 29 0x21fba4dc63f53e0b49965b21da1bc2c6a5526af82db202ccd0422cb6785bc2df5eb184eafa2557b107659e1ded4a4c897c5bf0d3aafda1cf6af65845b2326be710f0b4dc6a2d5f07bdc669f05bbd9e111f4edaf08a54c4d649df8572d05b54f602937bb8c80bcb3f02674d0eef199d6795ba1965516111daf65aad687d288649deea2cb68b46ebcb65fa936571ede0bb23597632502d055b3c5d573dfbc9f936b507b6fa1c97eb15f86bbdeb0ee862df56c01ee9299ad221dc43ee8776c9ed22dc9acb464a3265795ef5f7f687b65b3c750abbe530ee9dd320f9667580bf6a692a16c2364ca7c4c93592dd15faaaf430c8e90fb45b640de426934c82f4856fbb5ed5ce532da2d07a55c657e97ade289cc1732647345b281ac929d59af70c83f963a789764f10bd276ab4835ea680bf4dfb15bdd56dfb863bb0c0d2fdccfd93c3a05cc99726294701fde24c9e3a1902cf65789e1902dda934ce58bfcb9fd241045e2ca4715)
(br 118
(pk 6 28 0x12ab75b9df9d952a374a22a2cbe8a5b78ccb6b6432cf15c96268de3a11cb0bb35eef58297647)
(br 107
(pk 4 12 0x554aa23f0cb3c27d229430be57ac0b)
(br 96
(pk 7 16 0x5f8bf410bf68089d50b6a09fa51684be7730fdc50e95d265fdfb9e458ebb52366b57516177ab7a4bf1dcd232209cecd32f3f835b79ec133befd29cf2315d843f2d0780bf3c1a666b5d9698615)
(pk 9 29 0x5fb5ce695fb35ab540db24b85870422f58aeb18b52639fbab75eee60a0d58c95fa3f1d24603f7f545a513a738c8dd61088cf2c111d39cc99a4beb1631fa883e13fede463bc9d499cf0c963321f6a64291912d639182c4a00cb32da916eea5b63a0bd6c28738a73fb8fa321079d878ce70f0fc44af731682b4c86bf0565a40c1ef743b64e2845fabbef1ddd2f73df09a6e3052685c3a2ab819290693b4f38fb13372067bba4ea29088e06941e0b3484c82bf00a7cfdd02f490f1a96c32e305271d0883cae02c754d3a8a46685d1643079697ed757b9c3193027dabf17077aedb7b3c6eb1cfad30c82014a25bf5162d835642080fbe9670da4b498679c65a4fb4b6865eee59d20b878cb2596749ecbb0b8dd2081a0a1bacb3f0fcb47888eb52bfce3f5f8ae26d5cf259add6bb1d0e43e34da69aa11050b97e6631f950cd68326de554a4e0ce9658fb0f8b4e73a9506c442e4690f643f83696d06409cf5ee2819d23a2d1282ff425c37eabc97080b2da4b16a4cfbeb24ceee2d58d9eaf7ebd6e73e02d26b7536b1c366534819d32536de834068cdfa7b34c52d97b81e270edfe5864e6c2f59055a61e315)))))
(br 159
(pk 9 24 0x1d74319cf6db2eaa98acf07d5e03ecb1ec98b27f54f2a3678cdb92a87d5afd35806bc642799071daaa0e59a64f2db256bc896ea6cd748904c12b68d9e199315deb50d434c4969b6fc1e5daadb74bf9faf435110e45aa90d655a3cc88c97e0771a1cc9325586014cc8b3d77ae30ddcb5b13f7e025187ae03bd6d33a3ba6641f0fea9333ba6cf5c896687718d3ca692ba54ab7e55d5cb20e304ce2713036b9170e823aad74a96487991380f44875983a673ca67d612c1cae3d6ef86bf6585ef44cfae7cc512b5f28b31bc20642e7413d2145bbde196de4b00cef0f7de0e5d91a9f1a465ae132ec8d034eb0c192599cca194fb5a889df3269c22517197a546192585e1c995fa5422135912c221477df864152bee417aeac1b12e19ddf72cc6942ca4b34d58f2f63a55bdd658ec3de657b899dd348adf9d414f16697677b2b6422d266088b90dee824f)
(br 117
(pk 8 28 0x10bcbf58655ed22b89cefd73493c0b5a9e0abc06b5dfa91abe12fdbe12f7fbb9ee1d0883e9b0aa45f78ae820e8120edab44ab742bda77ae87aef9312890673cef348aecae72ca16ad27b980129ef6799c3d2513c0ba300b782c233ab473af1def25b6f73aecca2e10b7dbf4bb1f79e7ac4b3e0b5928c4b6f5f8824f166465d57926046709f36ad28dcc3d6515022e6a32b89765a44c8701eb6f739d3699a261e83d68366debf1f83d9e2e7479f770e9c55d8541d4f9cc1f7adb6bf6e4f156edfdd0eab6789760b6134ad238cef79ee5687c0581d76bf6ded2253493c757e17ee9bc1709c9fd70c8def5bdc74071b5fb2ede05cbb77e0d4d9d305cf425b7b35eea992da5640d863f73cef43c36932f6f27fd677f8cd23113e642ec947f3e903691eb285)
(br 158
(pk 0 0 0x0)
(br 171
(br 179
(pk 9 36 0x1a7bc4d3bd64f12edb2e776a40c8257b4c123b7829dd37cde97390459698155bed0b3a4b7be906d01f9ceef749c07de7d1bc1bef93f4bc01e6957d9789a4695b77a12530849eaaec3a4059d6c829ceea73bc40f2beb669e75f9ce8594b79cf2065d93e8269bc857f7bbe9b41f09bb5c0dd97bd69b39c0e05bd60f0da6d63bb2f481b29395694cd2b2dbc14d24d2ec8243232bdae37a544f7ad7ec7099e22decd3ea5b2698efee9e84efa4f851f577069311c5af5e8f13d638298aca02b4df5a5df177ce7ca605a880b5ce803751a64213ee9f848747e0aee8de2e1a7ce38a841fb4c75f4cd2de138b9b7ba8264113bbe0f16f43b2afc4f071f42eca61e7beac3a7bd24f9ced34da381e3828b7b6f77c2f2309a991c0a591dd4df7aa67d13878f761c8d66afc15e49bcad9297aec24d3239042ee985faed95a7bc77e954eadee42133a91cd315)
(pk 9 31 0x9c11ab003599365580c9b5e813acbb245f42a437e5fe15102caf1ccf2a262c8bc11975ebfbd77cd30717b5e37bb4b3f595e1f28af584eb34c0b6da15befe455b7acd63ca0bbe0b637b8c29916699d262ca919377a629cddfa3216d21b31522c1f039224e919a69b59ef1abe9578e8f4f4a8844018f5207ba43d79df416536a74f7f5b64add18f21f4ab08559a694248ac8af913dcdf78485c8e4f2a9715c5d4699d0fc5cc7dabb6f43d56d9ed4d1f65212d91b67f466b5d21a6fba273281e799f3639f3c9e1041f7dabe75b1a3ad37e317d66e4747dacc07059d35fa8b13c7a8eb255af359233f55b7dbbe55872cdeb3ad46db3d61f08cdb7b40ad781131de7e85aa6e738f6522cd6a222913c1116d8345c114267b6d02fce597ac7ffa0baadcf230e8115f3e5927ce93e0b092359ee700fbb827b9fbe47a455fea385))
(br 183
(br 113
(pk 1 0 0x163)
(br 75
(pk 5 14 0x1a426af9e2cb51b4ef0273c1a5d8fcd29b152468c22695934eb5)
(pk 9 29 0x1ae6c3c54157977c2227f784c86022784f28f2965bb53217acfa52f078293cb57c1f40d0b08863df221e8177ddd3f3bc28d9ef15b1381fba9f8613e71ae6df0b02d54576d864834ebdd9e0a5d4da8de588190b5a8770327a4b16f87776f7d25300beeedefa4b5fb34f47d00ea67749a0ae512fdde55aef12ae0745bab0780d1f75ab6e0d36fa336f0a22dc1beee3bbb7bbedb657add97bbd095bed862bf0c420861994f6f2cc6dde019b782c1900eacab5f35fdcef02e8de4867443efdb1aef25d08d164f8a33fdf0ad5709e6b906b5c0b15719db6aa19ef15cb312ae7ae8b9119db6dbd316206ed3a7bbd1b5a9b78ee4a64f8502b6db7cddba2fc0f0c049fecbcef5982ec8274ddba6b19deb3ed0c4f480b216cb6f116c070ce6f5b2b2dad5069962ad303b96835b2dbc150cf43dab07413cc0ceb1340681a97b64d5db6fdac602703ab2fd3632f8626d0832d57658ee16ef7d0383748f2f1147363a4218a16e75d89b0ee869f00d5b28320e03fad7e13d23f149e25df7c1ddcca34342deb39b4d641e61af415eee3f19c704f12ed96023a43eea0d00b5e96506bbabf358ce3f3ad9e27808e81aecbc36f4b1d01d2ca65b4f12ed96e705c55cea8589)))
(pk 0 0 0x0)))))))
(br 156
(pk 9 34 0x136667f7daabc1696deade75a163a6da0c5374596058659ed72ae4ca6de9d4abff3c80a7b563a3227bbe989765589e0f0e83e7d855447a49d3deca3fa09dfeb5fa7cd332aaafd962e08b69593489995ccab79022705f6bd6bf6a526d74171cad2b233a310b05e4c757f7a291987715cea132eab4e722016bb3c570ee5d1e081498b5297b1ec2e671c8ca4f55b4972077ac072484cd366b2c7aaa913f8fd9eed1d610eebf7ace62b905ac0b2d06c3dd22783d2e844d57d3de3ac27787855ceb7487137ac1f7759a4176b29e4721dd3e598f01c1f69678fbca338e51c7d95465eb305844f692eccf2b9ec1f695a4e61dc3fdad702c72ef970298f249cc74f173a8bb5fad2590e9c88f2939b48e5daba54ccfa26f3f673e7bec618fd733f6cd73d4728e7c570887afd987d6e758db7562d05afe2e0a75ccc0a8f739ccffde0cb4793291cbf516c571bda5de599799)
(br 158
(pk 0 0 0x0)
(br 166
(br 165
(pk 5 19 0x3f643fca4b01a4f968d986667f5b8442afd697753103bbc34c1d1d1ead)
(br 179
(br 125
(pk 9 25 0x500b915557afc65306ebe11691afc1c392ba4c3d2ddb8f28f57dc67a3cb6a0f77d0fce16cc43d2691c4a56d0e4af73d0b60d1cf3ef258d46069ec4a94c5debcf6c9792997743bf60eeeb72f747a5b07c6cbf930f51e747b1d26803ef81b87499cfdf0ba48f0d8ce2df61a7881fad91deb77c145a05b87378f2af04f0683b5777c878f5105155f6c2549890f90e13fb3c728427a9007068b748e8cbc26ab7ec647bda4c52755d10aa91e51a5e429f289d319de0b6748d5e8b6db93ecf6b180deaaa4e6cabce0a68b5cff16ae91ef625fd8e55e781d51edfb2d48ff757cf7f5a4944ffaafdabc0b3abdc072e969713bb9dd0f9183e1e906d3786f157380e75034efbdce8f73e055d4cbc3d6d850cbd08528f7ba507a6f0563d76355d9a03c382bd66c96fa55dae73a4bcf7374855fb707de7bc2d17)
(br 60
(pk 8 31 0x73aaabc1ef4d52346f63b28380fde9dc03ffadd2624989686907aa750eef8d3aaa1a872105b1bda4736eaf1ba414ee3a594abbedbe8e1d5d09dabedbd65dc4f3bda4699f77edf1ec434efdc44b6d285276e7f96a467785b15c9b3793e37a09d4ef5d2aeba9782c3c9ed5f55424f8901c0a40d3683cbbb9c4f155df45a4fae93e827552f77fddc34d3e0346f3f7ac8d481929a1c15536c91dce4b41a3d52f0920bc44fabf48fc822d2ee0f7b9d45709ee85a63cfaeccb1e33)
(pk 9 30 0x699fe7def6e4030061f63827efee8574db2325504ef791a6756e12699f77ceff589f2efbdc647697b896fbd9e47cd00db67afbe02e1c05a1deb23939ba27dfc5754c16d5f1cb493b9eb8c4e475d42bf036872a3cbb8cdb725b4a1c3ea55963496d6a7e871d4f87aef7f2391a06e7edc79120de9424fb4bbc530060beef1d3e806852ae9888e4ed309358cde24392794032efdf12d969786bef6906e7cf1168ccea2df77fddcef125fcd62d0dfa5b8a469b15d4bcd3df097bb8ea67caf8ae3784a0d54d3e7d3a6f10fc06333aedf09a091d3a97c2a6b15c29931986fba0edbaa62117dfc59ff3a8876f884ae0dbc466820a9de157f57c1f63905069d33a83d5319b2ae9a457c6ede3c7750a7d760e4abbc7a3fb4cf6dbe01b3eee9ac47412ef9c4287718ae9327f1d36b9c03679762efdf650a21c36fad9239746be718e36821f969ecfe2e9fd8d1d655f80d57d2a379767a3f9ba168cdb6145c24b344e77c3afcd6777dc7ff58fe147d1742e7104cc251e5dadc8e4f)))
(pk 7 27 0x1968f1fdde7794a3ea9e7bcef9b2e35607d9448c5039d4a32d5a09b78ee0487ec62b811b7c784aa8ae333aabcb504e95b6af0a5e8fb299f23cce5ebdab40a4ad5d191e19ded634fbf536ba029dfd2d61dddd0a81c82795565a7cb4cb9e3f8555f6d8704577fb49759e2d5927d94eaad519ec67488b90e8e39)))
(br 165
(pk 7 24 0x3a56f9c41738c503ebc13bf613f56f285f274a6cbcb3e190eb43f2571407d1572bbf45c290badd6cbf6cd3c9a6bcd30d85fa8e2189da4b6bdde5630590c9ef590c1c8643417b98a13768e2375840ef580673490830c77775de6b)
(br 200
(pk 7 32 0x34db9d4f2ff4784deb20a626b9d06e4590839a7dc5d9f922cdd08b01e62ef7ac3ce96e4b742753adaef5d79310b60f50899fea33ade98f392f3a9ef573dcd7ef5b9c825ce2df08c2ad20a7d4bbcf26e66ddd8f1467c75041624d0f689e6280f949f2bcb4fe32f13cdbdf426ed1718efe13476d82482d3fb2fd5e07774823f3f8f4d3019ae18e27365a5)
(br 214
(pk 2 2 0xba46d7)
(br 179
(br 170
(pk 1 0 0x13)
(br 169
(pk 7 31 0x1364f965ecc7f4cea758e5b884c1eef494c4f4c3e2f66cf6fb0fef6f12dd04131bd1c9f608fe1317059379455806fbbf016751c829254482ef5fed8d3f582e4f27d8a2485d0b77cc57ac4ffd8b29baf802ead96f4feef1fafdeb3155f3ec4f8f00393ed4ad7)
(pk 9 32 0x1987cd24f2aebc24d34dadc7da38e55f7ecead70d3ca09e6573abebd4c6bd08497602790f84f172ee76ca827e4d083c2536b1d0f5e27924ab3d07f7d13dceed0f8bdf95eef7509e14f63ec4f3a09bacca0b8050aaadc3e12ed3d9d76c739e82f7e0adb3d9382fabeadee5f8b89e3a95d70e83eaff587e039231bef52a5dc6ce39ddeb2aebc425f0f4e9fa685956b2132bc6af3eeea62f73f87ad37395b5be91ec3be9f18fa26844fa683f257dc49074b64fbd30fa129a82abde07bfd3fae1e9f4822d4b62e5b87b561710c8d069d3262afef29a26aa335d80305b0da882e3de309a5b1bceff77bb9dfdd20ba8b52750d8e54474d5e4583ceb099305851138de0b49bb4fb3d2de542607d64afaf89e5bdfbd6d769471260b20964156e24d58485d7e21caed7addffda51767d5dedc1479dc982130abbd2a47058b46f05b6d97a4e8598aed3eeac05b4d5f27f293f7e02ff629782d049202f589f1e0be5a337ecea69a6d6e47cf)))
(pk 7 26 0x33c8ed2b747aac42af1cced1f5e0a4580a8ca44e3abf00ddfcab746f7bb4926acefa7c1c49d7a6ceb56f6cd540ec69b7ae22451d58a5ee0b0fbab1f6258f89b170aaa6d32a63ece8de4103a1605b4a381d3f2ac83ee523348b42db27f63b9da5fbdeb22628a458498abd0bacb6d0daae2f777c5be8f00c744c9e94ab02da47a5af587c3885)))))))))
(pk 0 0 0x0))))))))))))))),
(pk 0 0 0x0),
(pk 9 39 0x1ba6d632ea1602eeeedee1ddb310eb84a4c43b6ebe1c4de12d70979b676ab9e6d807fe0f81f3273ce4a2d9134cfb1af524db655999e744da19d2cabe391275c4edb219d84ac67fe4a3e7c936ddb1c067ba2a1c1654dbb00d1c0dc824550354dee858bff2dbdea123924e7bfc7567239667e47e93773209f6c6d5567d352ee5b57fe456994dadbea9bd4961b5eb1a27d8ddb03a6d5e9663b6993e8a875f88a03774118dd5f414904eb1f900c767f22b5e19f277514e828fd1369a432bfa7640c7dc560da2b34fba2c92cc763e5fa7d7a905250dfe2bdb0ad8f3699bce8721f744557dcf9e6cbf5ff288a307dc821f27cf9c756c8237536b1a1b6692c6f7a89d0e36beea24556d8d1bddd15bd50e4b66bfc3794c7b134df9f2f70a7f3f10dd5b6cf58c6ef93f82bbad99b7fa858ff77e60eb9d36a1f28e25dc362764a640b6b9d60f9a6af4a1034b952c58cc5acb),
(br 116
(pk 0 0 0x0)
(br 121
(pk 0 0 0x0)
(br 171
(pk 0 0 0x0)
(br 138
(br 111
(br 159
(pk 5 12 0x57d7a57de495ef38a3a328f569667acef7613)
(br 157
(pk 7 26 0x1ee59014357e8964fb6ccc12eb5cf74fa1d772be5b58cc556f39099eb289b30ce56319b5f6c6daceec54d690c26b10aa4d5f6bbb52958f36c591cebbacd90ab5db6d5c25ecb2eab4eb49a3ea8b258aa73cd723e4cb29219837cfaf993dc57cb778b6d0e7f210ab28de3291974fb249d6ad4ca3c0eb1866dd1678c5fb)
(pk 9 32 0x1239f43bddaee703abc03a22ecee51ad02c88ce3cfb6db2846aa3b36c2ec33ed3b8360ed98907d62a2af7382b72320c41f656df5f1ce647787c0849aa76c75322a406070908d955f1d898b2d707d940ea684c7603062c8db8faf430caa8ed5a4a87dce039e0cb5d6658fecd7569cec4ba12aa830775cdd36f05abacb643b4f57d22598edb6d98763c134cce59787736d678b345c32e95219dcc64cf1305954c30905398bbafeb1744bc13026dead933f643ad5509b3cbd936dabe736aed9c78a924ceb3dfb6da3c665c4265987c0dac432b2197de33a6d5247e7837ae7416ccb5bccf698321526fbdd8d70fc333aa3458705b935d625bccf6bbecbd1dad33e6c60ae99e94c7602010f96316db349eecf5acc3128ccbf6af75847b164c6f3acf26dacaaa18a932f5345154aeab5310178ab191e1f08d940eaf9eb0534d66a2cd7123b41bf692062e76b98aa260af5062526adea6924955eaa42659962950fabe759af0c13990139)))
(br 156
(pk 9 27 0x3228b0ec1c2e0bebdf8ad6b92422afd16d845908fa7e73e334c152e1183c663e8cc990fd60c8660f936bb8c0ee53d74760effe4256c3937ea2d964932b83efc0a2316e37c9b8cd3659fdfa597afae8c92fb5f91dbb3ad066990b9328dde57089065a9128c3e51c31eba33b7ec1274fbf1db76f51f89c1f461b28f1845fb67eb80f117acb275a8c23435494f47b5db6afa19654532732a41e0f8b4fa6b888ae723774f718cc1e698298b3e49a3c5ca324416c8ebfbd193761275c2357c65ecb58c321715ce50ca997370fea7d1891199719a3dbb2390b8c4ef0e27f5bd66d092914c98a3b6ecd38f0b9c626a78cc71e597124ef2b846858fb933148f6304c9a047479e376e31ddfcf87ddf838157e0f650b91d26916b8c91e60a2db76593c83d3babefd9a6836d8285d9466274b8ec3fce05c869fdddfadc8e42f53bc2b9c1bca0cfafc63764e4d0f34f19a546e0a732eebd16b3c930f0aa08320efd9f6438f00a4d5)
(br 161
(br 112
(pk 7 19 0x7f9ba625d39828fb9338a5dd0cc13321cff1bdf947ee5fd16274990ef72ea4eb4609af7b0cf76b972133ba78246e22021277e271bbaf2e1fd72e38f0f4e8ce832ad934ba3d0c04b47353d1e629e4ba11a2dab7ab4b2111d6a7ab6ad63536ac51e0f08a55ee7552479fd1f1821d30547440ec27b65e75f628a868dc84b93af247c16db307)
(br 190
(pk 7 23 0x32098eee4d8cd1b5de0b3ce9cc04fdab6c4e82327498a91301c3badbf28bc84ddb1a68f857d7ff28c2bff98a47cdb93759ff0b0a7aa4eb5c76738601d0ed35fde9627a77e2e15d8eadbfce68591f3e9fef2275eb1a170a66e24ec43c9509afc28b107738dc2e2705079cd0b198897e6b8bc782394590ece8ce75a1612f49d5)
(br 166
(pk 8 23 0x9f2d62da7047e2ec39cd0dfb23e031cf8dbd13e031109c0343ba64b7621d859a2741f6cc9374dfb4bb4c7f96423431d3cd3f6c3a3ca883e73077392c9f37333f647d7ec753fdc51c68db406271fb6ce626b6466b17397e5fca97562bd6c83bdea9b6e70a21c8d7f7e8cd3689dee3f05588b4d36c878aaf25904be9e2cd19520a47c137adc956be83165cc04bd51809cf9cfa4bc9883e736ce8ed22a22c67618032c95c04bd730ce43a2d7aa29f0e4c24ef4a9a7be816c846e143749a3ffe163ff7a59399fe140b06861d7957c3e34d3ebf43a8bdc220a731d96f797e2751b6f49a5484939718f96a1f29b91458dd519b0979b69714c43ba1808d33c83d0602b91397b54ff28cdd67bc7f94f591f83d97bf5cd73be8cb86e0a4d23ee717)
(br 178
(pk 8 27 0x4b86e6619ac808b38f1b4f00c9646b0d1b86c1e8f1f822e5b7edfb1cbdca1721ccca7a1c4e9316f4b61719d8ff8ce07dff56d3e7cfe48c7976333a39cad3a60a19f69e74db60f31bc6170fc8f99886fb459fe96d8d1f9bd18ff3a603432c4cc9fe30fb3eb91f46e8f89802869b65479fd641e7d5164393551fcbf2fe4c16c3679554b6bca74f4a90e6ee8f25b2afd26dabf647ec4b1271983c53eaa4ce6ca8f3fb6a874da47c065fa3ca945b511dbdddfb2596d1f91f3e8773a6129b1c129e415d03ccb262ffe2c888055487272e5184d75ddd22aa1233d3d365b5263f5161fcb945fd95c64b9d6a6ce09c694c59bdbf079ad1f9f69eaafd9d6ca0f51697b122dc792ebb2f4b19f330cd2c8b62cd18b9def)
(pk 8 34 0xe0a2e4c5a13a7deb57258a93fef19a161724e6d9e4d9e42e2d4ba1a3cdd1de74dcffe71f43c1377cb67a70623fbd8253c086f638cfb31dfc6cfcaaf8030931d7fe309548dc2e916783a9a2a680675a47fdb6a2db963425e9ab4ae1dc75b612b1a44b92e85c6ea6a620a9b9328b04041293e736f3e9e1715eff85cc7c158d6ae9167e528d7c1537a63e870784414f2f4d5f2e2910bd18f144e968ff15c3ebdd9a5efcb12c78d9e2d4b8cdcc19d2e836d8cd461f2721a3c87fffb28ce6dc982974781cecdb47c29e768d5)))))
(br 177
(pk 5 17 0x3068bd75e82ac607d8a51c19e50cd717127fefb2fe2d9655f5503f3c4947dfb)
(br 166
(br 195
(pk 7 21 0x3fe9e0a83407b7169cc03088495e8f88fa8e4ca37d11f097d7cb1a4c07a33982ac4931819f4cc5b80c158fce34cf23305db2fc7d4b80c0ee700746f724cbbb4c140ae78d657ac73c98b8375f98ac72383ee712021719c5b23)
(br 81
(pk 9 39 0x415babedb23a9e26d649dd8a3cd14894628de68a44a3fd8b2fb28fdd967f516ba3f72e593dc4b994f4b8b9628e741b8e99adc22910b8db9ba7ac77a1e4fe12fa31db66af48abe0b60a1723b9c17b1bfcae0493625e97413984343bb717746e11bd31d8ae122e58a6ca9e868c2ed3fdc5d7f8ece61dd978ab92ea78ccc5fda445db18b9475e9d6cc2edb4db0ee7f36d578ec2eaf97563038e87c371f85c231dabea796ea7998af0c122be8ce8ecb47ba5cdb3ed752219ab7c314b890fffc6e25d97381d8c2d0c54f8619f391ce8b9179886e0953d365d0eb9998542ebd5b8b6a945eb03aa432f0202f54dd1f1cc94d4580abc8f94f831ae8f9221edc4b77034188fc336662a79520979d39a8ffc47c834e722af518ecb92e222c62e1dc05312d153ce5d930317fcb2a79e50e8ef5ee53f9ca3cb24c5c04595d2391f9183119a8cdb404a908a8b062ff25347cbd518ed0cdb545365a797d)
(pk 8 25 0x3a9717aa317937397e0324c8fb1a172cba653c6e0673b80d62ca4d5531b2e0e999579c1f1680d8c270a20d62be97a3b8e6336caa854fa02a3860da0d47c199d097b9c8ffb88f88fc3097aa8770435cc0bee9884473973c45a5d28db6afaabdd7e0a97a7c98cf6f488ed9e12836d84536a9e3ad75121d1b9d16c146ebf45a792ca19f0792ed3c67467dbf6af8096e8f867540cd755f2c91f056ce7c76914327eacb8444fa9f465a05c9d9734c5cc989b3e151e5954368db67b998d3b1057adfc79370ff41cf8ce8d227dbf61157c3347c0433aa23eb22d3a77a0ffa3935531f13476d99f127fef51b89c068a976fd088b52e33a89e5f4330fd4cfc1a0355f65a4e5cfadb2c83ca3024b88952fde741)))
(pk 5 10 0x1467f28c3e519708945bfce4d7afc988f85c3c0bd1ac87f87d06d948aad12d))))))
(pk 0 0 0x0)))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact close_prescribed hq (not_goal hs ha) closedAll.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.2.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.2.2.2.2.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2.2.2.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1.result
