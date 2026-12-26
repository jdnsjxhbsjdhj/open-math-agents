import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Kernel-checked branching certificate. The lane-parallel unit propagation checker on `Nat` bitmasks and its
soundness proof are adapted from the merged `Green14.W_3_15` certificates by Michael Siebert, to 279 cells and
17 blue terms. The reflection step (`foldM`) reverses every lane, so the equal pairs around cell 139 fold. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3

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

private def cellTable : Nat := 0x10006d80065c0010e001af000eb80074c00416002270010338ae21c670ce3b84721c18001d9c06fce4b7c729bd396de1cc6ee00069000308002a9b86dcdcb6d0005236ada1ba6ce001a9000b9362d8400248d7b5d000f48000c400048d5b5500041352d41ac69e00070699a58005d1a468cd6b446c9a180060400270cfb3d00072800194003ce0006e669998006999865ccdb2c671958003a19464cceb25000c28006e4000f8c7b1c6418d80057c0019cc5b1463189322c41a061e001ab0002230ac240015cc1b050004c302c04001ce00049000502fabe4002fcbdaf45f9792febc400306001bb0002c2eaba1765ce0016a5c9718004c4001e0b7adc5c16d2eeb6400276001d05a9698005896859e000f30010480076c0043a0004e589612c6b016457e0007a5795d8000e15c56e000fe569592caac16655e00195000652aaaa400096001de549518007295053e001b25394d8001e14c52e001c05294980076400368a3a8c521452a6a215650cb5a84619418006f4002549fa7d000a427a9e40025e0019e4e9398006fc0039c9ba6d000318000ec0005499a65000038007ec0004c97a5c4c12d262964000ac95a55000332529413449c9aa4d0003624a9240011891a444e121276904002a60009f000358000811c46c8ea35000ae2328c11e45e00151000d122a8a4001a089a244591123e884001a6000944390d8003640026485a144310980050c00162000370011420a8240012481a0500108202804001147f9fc418fd8004f0fc3ec839f4420f921e7c40034a000fa3d8f58005a40036e0010a3c8f180017c0041e002023b8ed8007dc0007c759d43b0e91de74400078739cd001128007c8e438e001ef000081c2700e237e0002c378dd1ca6e4000fc6d9b43c0d91e66c0f435e000c3000481aa6a4000ba001e0348d18001d0d033e0016e338cd1a6660d632e001910002d800834000020000500009800028c430e001fe308c118a600c62fe0004c2f8bd18e5e0c82ee000402e8b9800200b82dc6496d0005f8008640005200015000e3800030b02bc5895c2c8ad166564000a85595500087152540b429c5a94d000818002b0a428e000c70005c142500a227c5293c3289d1ee4e14026e00109000a71324c4003320015a2589580026c00386002042489180014c000684791d000cd11a4609022c49915000e28006288821c4490c2508512e424002da00113000d0102400821fe00179000660fa3e07e1ec418f5000ab80029c00012002201d8758007f0741ce002141c871800670701bc3b8dd000bb0da360781ae000ef000c90d234400294338cc1a86580035c001d4318c5000598005986017e001dd0003980011c003d6001221685980010c000642b8ac1605580006c00004298a5001160a22805413c2d89c1704d0ba264003e02589500028092244003102388c178450c22206410c3c885000d88004d8400fe000c00f83d8007240035a001e40e8390761c4001120018d000fa8000640005e0001c0c831800788300bc1985c0d02d06a160360ac1b8540f02980051c001441384d000bd8003d82408c12845000548005802007c1083c0a01d80061c0011e001d4068190360c40012e000ba0581502e0a4001fa000c4048110260840031e002000380d8002d80c02e000e2028098002d40024c0380c0200501e0201c00c2080426801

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
    ClosedState (140 - 5) 279 (0x40004100000000400000000000000000000000, 0x10010400010411000410010010000000000000000000000000) ∧
    ClosedState (140 - 5) 279 (0x40004100000000000000000000000000000000, 0x10400010411000410010010400000000000000000000000) :=
⟨(br 145
(br 146
(br 88
(pk 8 36 0x7d4ba9cf5e6d96ec9984e731f5d29735bce31e3ca990dbac8ecafdc1e35dbf28b4ca49be6709da1bfb69d1e154287bf4ad2ef393309ce697de4265178ac542a5a12ea695bba4e6978308c7d4947f78acef2d4ca9cf7113386dd697a253c5ecdddce31f0844c1c4bb2ed113d5333703049b5467db2be5f41d1aba4974cd06924bb7e854e54f136951584d2e11ae94e13b3806fb4a83f2baa8b764cc2309c06674bc7cd026ed49a1916bbdd2315190c1f449baaf0ecd6d941c6bac44f0f80f67ffc6d9e84ed0edd20cdad9ee0f79d52964cc2736d129bacd61f24cbb9)
(br 182
(br 163
(pk 7 19 0x39899336a90b2be54f255c9de6033cdb2b77899c85fe2f9a6cd7e28bb8bdf451d7ffe53e52dcc64cca3268ddb6ef95fe0ddf601c19fee765197a520d4754843654b7991aa679a2b7ee5daa5d454f77d1466a5e9c0f31bcc864899b71ffb34437bf2a5e2231e2670de6928bd52211316be5324bfd1c6e697b10db9)
(br 165
(pk 8 24 0x4d214b917ad94fa36e318c453ee691c5e3dff031fd7b81952ddea4d7191076dcdfc926bbe3c215d56f4f099a48f3d2d8336dd47b6e24ef69aa4f506cf6e85e9b9d6ef990bd2934c6db29e27549a54efce4a74293332ea909cfa6d118ca7723127dcf6deecdd9c9b65e8b5fb9f6ef9e335c66ef51ab3c4a2f5ba294f123ac901edb9c9a2541bf775cddcd4bdba9c5a4189a3cfdbd36f5470c118ce9e3ec125d95132979d5352ea35fa49f43772117526ea9749a5a3109bcd8aff53b767bba1b77)
(pk 8 26 0xbb7ee2d7f9a477dbd4bc5d72553c87bc95fe2ebfcbd9babf29be417d3fbe2e332d21463679c20adc292132abbc872ddcfec8bcf13765611976355c9e9e2eb659cc32db37a114732b09ca2bb2a9865e4a11a59df2a89d99cfb630f9f77fce2eb5525146a1bd9aa5e25532643bbcce8f73eeb9ce2d79e5c1095abf08d441eb7257a7380d2c0323d79c8e0f6526e5e3d6ab655f9764aa22d51bce67c452e57fffba33cdda2bc28f15d982bb3db6e9ce6fbcfd4efe31d44b8d52db514b2a8bc5add09bb9440bfbf9f21df2e46e4c5ad918ce11ab6cb76fc2f77b65ba3b3ff6cb3450774635b5c2be18c65d0bc4c6a0989dd45611b2cfe771ff86f115ba9c2b31209d22b6d9c5d9dc579c665d177d7dd9b2df7a61cb962ca530da484c945fc6c5fa0d7acd)))
(br 188
(pk 6 30 0x7d5bf9fa95cdf2a8ad1ed57ee0ea0cb70f3af8acc488f2ba61d6dc4f5c2bbb6e84c03a27f6efa9c4f15a3df59cbb1a96e2723ce1c6a732179c8abae31780d8e97)
(br 200
(pk 6 28 0x5733bf9522b3c3edb212ae48c7d45a25f25d856eb5203fad10ad3cfbde55a663a893537cddbceae133abae8380e2b1e14ac3fb613670b5dfe94b6e90e2f)
(br 180
(br 161
(pk 6 17 0x3b5c7debabbcb93979eafe354ff6bbf754b6d29ba999ff2eeb974f1253d3e7aaa514fdcf5c20c5ebae35133bf15bb)
(pk 9 34 0x25c2b2501d14d9bf82ba78476b9f449f776159cec871dfabbb1c3b55de92072eca7badaa0af7eb72ed99dae61b76f0ae4cd285187bf57e5349215bb223adaed9f08aadda7c7f81bac3a61a66767d84eb331894f928b7f3fdb3bf35a655692fa0300f76e4d3231ffbf6ebc2b1dfc974f9bb4fed52149cff1aa437f9fda6e4c0e2aa9e9901c06927dd19e10e8cf9ef44787ac7cd511648c4bb517088a26f413dab7f376f3bccc498184ffad30f9785587d0e5518ad8cbb357f62a978bf98e384c4df7995fe3b03573fe70e130f94d8429d5d18a7e14189654ed97ed86ff099116be195599895f77784c9fe8c5ff5ea89332d0a266ffeab7d250fdfd46927faaf54f72d72b7a6a88c7a263556e6b5784275ebe42b4badf3308c15e268a08d6fd4454ccc609c51e9fe92a70dc62e7cdb457795b762f670492b56a453b4d8678dbbd2ff943734cc25ec528b394446131634457bb04d6ba9dfb83e562d075f58aef33b8728a2aa499ae82b33b0f5458ffad70797634ffcdb43d6319ab86139e76357d2aad701b4e88bb177c4bc230ad9de84dd63dd7))
(br 116
(pk 0 0 0x0)
(br 220
(pk 7 31 0x4aead94c8fc2777dbbdb1d44baeb9384655216db6456ad1e990d37fef87bd5a4d12acb77e83282f901ec283a4a9c8528b3ba0cbe45b8a90a27ac2513b3e993916b549e789f90ef4bb3549991ce63565ef63a5ba406fadd)
(br 169
(pk 5 19 0x554fa515a3c53d510c91fb0ddf7aa9150aadfa8caf77615b76face13890990e03)
(pk 9 29 0x1d8c85aa03ab2f0bd0373dd58f07877a276e4fba4eb1891e26fa47aab0c5d77c2654e9821584d3e5a20ebae11933d6f96eca0f1eab2cabaa978a3d5c5ae04e7f1e9520cb774efd7596ac2ae9c53a50aef8a71e8247ea8f53e5aafce5e1086efa0d05eb54856eb0c1d7849f73a1c0f12f498c839d25bf213e35ddef3746a47bb8c64f9331dfa473efdf4e670c91def59c255ae8f7af97789cdd07ba42bc374797454e1565f2159c393301ce13c384e8f793b9dbf451081eb7457ca8dfe353ffccbfd4b0cced33ae2715a3d59778b5aa79a9c3778463bfa0eebfa70ab2f2716be5cf867b9fae7fd65e127d544aaca8dcf954275390a0c5b9984b7fef89b14d55fe0e85aeb69157aeea3e11255bb4d45d6d5c31bf1bef288764fff5bb992acd2d3a73b5c9dde31b9f6667753b0d7475ec6c333378cff24ab32baff59c7eeadde588ec27514941c84ade9f4270dff706ad5bd65539e7eb27fc31ebee08bba56293333b77df1dcfdde3fd9d65b769bcecf73ec8ea333abadd8acebfb90a7716889534ec3490b63fe867efc19445c6694cef3b55bc9d1e9949266836aa295120c7f2f277784eff29a3d5faad25bf03)))))))))
(br 98
(br 176
(br 132
(pk 7 19 0x1d66eec4947dbb3d3dd71308c7288e540efac354a271a6eeea55678b4614b5629cae18e625ab75ed94e3ba50f3abffce10cef70a2aafdbbdf9d8e49b6376f43d9b91dd64317511bf29a487c8ee6eaf381)
(br 182
(pk 5 16 0x8e5436b307b0dfee36edbf3cd4c3ba52cb1629f59bb62d466959baccf247b1751)
(br 212
(pk 8 26 0x84fe242b4fcdf215719027989dd6f99639f50a8d8d4cedb073c665bc5b553c470118b76d957e92d6c0f5fc4ec377232998a2d6eff55f5c6a671f3cce7e72fe8c8eee76183d6e67565e15b22575b0e197cb9f53d4436ab497a79826e87f531f24efee6ccd0e710a2c87d6e8654d25ddf2eb4d1bb539eed51654cc6a2e7c2ea7aad63143fb8dc2f10852aff7f371bae79c1858de7f353619578aee4ccab1b024a13aa31abfcf41d565c6db15510ba4bae4cdcff9dbe4a7cd33a33fb2499d52a2db2512cb25d5bac2eac969fb19379dfefdc472a29b481fbbf326ecf8ee364917367e49344fcc34955a9ef9b3)
(br 82
(pk 7 30 0xacc97a2b6da5b36e36c8c7459462773dbe406e777a8f15cd34934c47389c4b4e5b9ac95e2fc19a8cd264e4293329ab2dfa5fd9c235d27cd2cf76eebf33fce29965664783a6924ed35663a4d268ae4accd2f9513e4ac19448ef94754f1de0c9aa63b964b7dd93328b9acc83ca049a364d17)
(pk 9 26 0xafcdd810e2cdcd6d8ab8d8b38f3dcfb0c672dd4f517bb4d86b1bd66c2771b6d071de5b16eb6592651b28809d44ed346456cdb29286c69385aa9c9dfeacad8de4e9b566b2af6f650c809cf5ddb2ca2bab75b0d45cf96434c92ac0b16b8b0dcfc74dd8b8b854a55b373506c373e1761175b66b432ab4b16457663ba692c08efb2ca0f0dbacafe8b0c2e2ac5b9ff38d26abbbd809da6ebb7927dc0d60de924a9a42a45219ced3eb9a5b854f64b362b359a4c43d62dbbb7730fdc9a7f38f71b1867ee0c049ae76b76e6179d94d3bf3cffe678b5f2ac8b76ff166b565aa61fd86d66e34743e94588c72a0c31139336ec7707de68373876b3b7316a33ddbb34a9dfeafdcc83d57b0715b83ac5266ff251e914d6cdab3e6f9fd8acfb808a87ca37534b7602cdc1cdd92808c62af3ea9bb9a056efbf18ac4549f4916bceafcd22c73463cf0f7cd1d57ef624e31d9d58fdaaedcd24a966175a0dd4043ef90d8b9fb02a02d57c3cd1abfde9bf15cdb6d2c3e33c1de70dd153)))))
(br 126
(br 76
(pk 8 27 0x1df53e5cab36dd3988b07e377a09e1a0d9db779c6915b143e967fbd39b4d8683d518b571e79faab47a6d1ba0ce68f4a6d033cdb1606fa7f98b06f34d6cdbfedcff6912b374e3d3ecdfc3336e64d5d177ef48ab12dbe6d5ac3188b524f43fb61184dffb8f762698bdd57ed966eabb7619acd2dd99cdf7547b6d5a4579df408231b1e8968d9b6a99bb120f5b29fb6a70d7c599b4be379c67ddab4d30999cba11ab48ac5a9dadb76ef87d5fa4b49a6366ed2ffe4bfd0f)
(pk 9 35 0x26fbf18cae6179f77cda5a73f2dd673e73e07afecc25ff5385cb3931e73f56ad185137428b2d6168f9f72980af2b9272c61f0181d9f67f5d4749eb6d992859e7d5a59fd359f70b94db34f12cf5df666c32ab65b6cfe4e7c8516b6aac67d9eca0e16fd33fa9ad5aba73fba1e9bfd50fe9ea7b318d2cb355ff84ad5b3165197c9f39e26dacae8a59fd2e9eb538ab51d3fc7cfa5735b3c636ab7ef14d2d971e8c6037d2a0b29733fe4fbbed9ed9563de92ad25f6cc25d66e9db6e3f23a9c6ee4eabebadfe4294c9668fbbfdb2ad672cd619f26ccc63e88773e6147eda9af52c9fb326ea70b92be55a2a53afc74bae59cd4bdbaac2e4a6926e5335be81966e7f75c24d75958b72a6acbe31ad5f9bf9ae779c031d4a638cd3ae07bf00cc6574b3ffe5c635acd86864947e38b6b649b857d182a072bb6acc01e6ffd3d5a21bee20fbf8e871dd12e072b79b1294c4d4f83cf4856cb8dfe991814e4b6456dd53fecb7973ffecd718d72151d3ee865266ca526e59fda7ffc90c06319ac2f8b129679b71aac231b))
(br 186
(pk 9 32 0x1dd646a79be6ffbe59f24aadb55fe7a3180edf846eb48dce43b649b1f777d5a7326c1e708bb3755f4edd9236553d248e62c5c519ac8ceb531ae49c61df98b53a6ceb8325fc55b5c2e0249a1477d6fe8a64a738ac8655cbaad0bb2632d39fe474a6564c29f635c7ab545db732eb6d93ef58a64dc325bc9171fa1e218b8e753d3ea2c73ab4e675d3bfc1eca4d9dc23afc588c54cdf9283d94d2d502539685a6b85a039bb0cd692afc386bf31d98f0e219bb21c1cc3df569c2fa15eb33aec857e866930acded0e21d3c43df8b6aca795c575db3a39dbeb3232b3db21d4e4336c6ad156fbbd33a3dd21895384ad338d7215aa4aa7aacc63be2c735162addcb22d61400aed6e787078956f9d3eae8352b26d5b4e29ab87727d2adc2e24fd60f832b37b0ee470a575b951cf4f16ee9f56371895a6d6d2c637fb67c1ec37585c938e9a73d078f7ad24c2d36b617fa24e13b2d7e3d4b1d702ae4577ccf6e24e29bbea92c5db715b290ee37ddf8432dddcab2daaafdf6ac2198ece5c15ddccefb2ea7398acdf1df977a739aa739be7318d74876ca0e3bbebd17d226e2edb6edd59b8d762d4ff90f6acaee915b1677d1df44c3bcb846ff61b3757e17558ad88ff5bb03)
(pk 9 42 0x7d3368377dfe08e95ed4f5fadddf2cf9ee836cfa9eeb27f92175580f64fff10d90fd49390a574b8ebe451ed6eac62d06eb9f793b7f9b58e3aefbe9ee5c1fed36eca7274b967cf734ea1df77145fd53bcc2e49c8553ce7ea537b79dd2754f95df2974b83ab455e7d4750d0c88cdb27581c042ecab714ff47635c630950f7eda5bc97b27c497b29cb80df21bc598b66eb2228c4fb6ca6a9d5ad601ee94b08d294f0601edd2497aa672186ddc2e2b63acdc0756451bf3437e306ff6ac6ee177a8ef2db78c968521db2738c641e6ac8c00addadb6c3b6aaad4ddd4ecdc71cb4d2a6740d99bcca2d0ca0e2b6c5b0cb3eacb67e423863fe1b65539ac5404f775e6d86abafc4daa86e1bef5b406d5159553437970b94ff45a710fab7012ab3a29985284631493840733a8ed92b5236a9f6ac932cd6f62d5fcfbc6ee7d90c710d96429c4bd506f339d35bf6ce6d86a795c97fa26f522a9ec5b66dc53430dd07776a85c9a9fcaec580d4f0ddf64bbe56d5e78138a71d6d7b01c83ff65618461ae0f567996400eab77492cfab28e85defe80c3638871f90ff8d9fbb057e9af5c2fad9238c6f92b8b4074bbab36867b3e65ab26bb3))))
(br 90
(br 186
(br 152
(pk 8 30 0x1de4bac1e55519edb9ac345fb0c30a7d0ee92cc6428ad856eccdd4a6e9e9c2b36ab4d8b3bcc894e94af5f2fbaafdd16cca0e5357e428a7aa4cd918d7384e7376480f24cdf47bac8567bba6212b23809c8cc66715a25b88f9d49308bf15aa51e13809ec35d2c3fa0c9cb55b519a6dc2d42b3619a63db74791c9b94cb342eba21574b0fe8637b28b2756e35b38bf619451c31a66944a85ef8b7fad51ae427a99598adb1794d509d7f25309be614c9a3d62ef87bea84ea9216d487308f5a5621acccdf2d5192c3cefc9650b7a4577092d14577b7d33acce7ab34c99c5b9)
(br 164
(pk 9 28 0xc24ccb1a9cefd988753c31c0b2b0b255a1a7dd27415d852cc328e885dd6c86364df451983d49f1caa6b08cf753b29290e69569246ad8cc9bec1ca2dde29909f7127494753fb15064924f3ee07f2466ed4f578f69f077d18dce0dd9aeabac69334b11c1a4deec61213190a5b93c23a4fde04d56908c6abdab11ce7266d36b624f2d9b1a0c9930c75664e428a9a59bb645fbbd2ab473e54f90713ef091edc7b4e3d26edd88ccb19331ae3193ed273907438b06ba7daaab59bbef11ce6324614ec5a3a595339cc5f79be9278e9aadbb56a4e29fdf55a6df4efa8b1cf0c9f63224bf84ddaa31d6cc293dceb1569a6354f0766eafcb193662c0849936ca9e41fe8c293ac51a6c2b5b62bc264d6c6cab7b3004354f49d4ecab37d27e4a5978a64a64c53ab63112f7c5311b659b99dafd064614b6ad58bd5a00a4661fa0f0bcd549d27d5724facb32ee129bed323908bc4f27d6235f16d577d56770876edd6fa0f4c93353bbe42d9666b1a7e3b9)
(br 192
(pk 8 28 0x1aac332c19e94599d321216c58177f29e10a7c872ed592384e8d4272f6d8129f1e007f73dca7064cdb76e5b84bc41e4cce6ab6696a9ee3ddd2acb195e35a784ecaefbe4ce8f159ef5891a642f43d389909c19ced7f26651616597c9ad4c2a3ae4647716eb6cb74d22b6ed86540053f93e9ea309ccaf2d0902dad4d64dccef0a3cbd2a88c585b932b768505e1b076c93347a89c9aca6c5b765162b7590ae77d)
(br 183
(pk 0 0 0x0)
(br 88
(pk 4 11 0xec64f929be864857cb373924ea277)
(br 180
(pk 9 33 0xd33724a4eb57ad94947bf403d5566386adcad9566aa6e5bc9690496bbdf4588e93d24bd6c6b6eb3396d39f77601722f31c12c701d2d7f2d3ec8ac281655c63bbe8f614bc6a48c99848999095d86ca4afa5d63a38ad4e17e296bc29b05e0b25ebfb5b564fb9a46bc24cdd41d23a1dbb3929a9c8191aeb637236388ff50a6a88f25a6dd209d596abd6d8f57424b4d5eb133aae1751a01179e9eedab5b75393083a84d5dd8f4272adc16b6cb2e975ab6394ea7c58c31fda24c8999c40be3ed7228483af0b336e9765e318c5d61269785b6dd9840753bd14c6aa72b1ed58ba99adc27cbc43bb09c2fab1e9a9f6455b84a4e15f52c82a46dc4e49994eaacb2acadfa40d4bd596ec683a7dbc36c60d72cadd072148724e0ddda46265f60e9360b53b0c8a4709ef95902dadb6dbb2665d2cbaba42f53a09b70b2a6a73afc324551c94cd20f246471aedd81961d72dd324956eea57539df48ce4b5c9b5d6ecea56f0e389f2acbc91e282f75bd3c3d3f44cbda34f)
(pk 7 20 0x3d2bf47b6e7da72df765b8596f5f9f3aa3c39ae91a9e063ec6fb6e53d57ea9bb9fcfbe1924277eacab725baadbb991ce472115a9f44991d8c9fde82e496a9e5e1dc854cbaca672ad5117f7e59646534f92429cc724b2afcc994df26555abf24ea4630afb945be8d)))))))
(br 218
(br 76
(pk 8 34 0x11b286e9a2ddad530a0ca59ad2a9e3dc926f7d0726bd11dccf76998f5639eec58dc8952ddf490986f2ead062955627128ad2de73d7c8b58a6774996684d2462d509e9d444a0ee9d2463246a2ab0999df3f46cfd53cbfa46ef8b48ed508d2cce134b85f9b7ca8db892f62a7dccef916a69cddf098cb352ed5345bbe42a64f64a3da64bf692ed64948e0c925508c947d9884d56cd9359ba248cd6ad0f61944372bbab0dbb62d0716bbe9afb9e19b22cbab519cecadd91d062d3d9cb648fefa9d862f0b)
(br 126
(pk 8 33 0x137fa17a28e9b366e2a4a04f5d6a783cce49ce173edb16acd26014f93293a0df5094ac787dc59f6db59a4a4dc8d4f3926e7a233d33ea46afc0191698d5a3d04dd332d575217bed26b9c6eca7bdda48da670bebbd5a738b71c6aad7566cdc8ce1753dc8ae7d5f8d73698cb3690c60fdd9def449e0e3dd231556b172c2d0b769c2afdcf9ce31f7ceff9c5636b9c63cd9661af6e4a49e46a32cfe90e2af9169ce2c6e12141d8b3a66b3618fbead97)
(br 216
(pk 8 33 0x741658dde1bb6cf5aed1aa6d9a7f348ad8c61b75d466fbce7aad15679685dedbae1b0599c93a2330dd999f67a4557eea343d26c376667d95dd775b351b76ad79c164515f276c87466630dbaaad9ea322d9bdc7226cbcce57666cf39198db6f3915d455b2aff371cee11cf0773e73e02cbd349e7b9ca58adb376cacf3609c372b86d9ead3ecdf6ecce7a0b55915e775153850773ecdcc800655ae46f274cb3cbc1dda54cecccf7266eb3d7573e83868d74bc5bbe0be6b65df72373eb33695b18fe89f97)
(br 64
(pk 0 0 0x0)
(br 28
(pk 9 38 0x47bd8b365790a0f519ab2c2c79668fdb7ec8f2a6fb3c265afb4c5fd0dcb48f9a59f7c7b4557e6df387ed76acb6e579ad5df1fb165076d2d77c37789bf6bb764557ef38abea1406f6647cb26cfe5a59fd2cd0eafc5416dd917a44ff51d366ce4d7de7cb3389d5de0b0d55b1c7177d37c25e3bdec169aad44977bdaad671925a6aadf5b6afcf715bce7a2addba95a9852cdedcf92377f2328b3ebf6e10839ccf5e2e4692fa73df8b8e9b7363936c842d2a6b36f486eea0dc9b3bf695cf272aea8ce578432cf6d6a217785a54370b2d7599090aea1b9f6ef9adc98f565aff4db34b33891fe12f28b384db9b2474f059f0edaada254fbd9f65e4dd24ce7b8b456f39eb6cddb682cdf39a3a1b1078f573edc8c734f15bce3dbd33bef78e28c8279be0ebced5aeaf3a8c570b3ed9e6700f89d55bb44fbcea33ec16cf58c2a5dab2d55b84734bce48f3edb4f417dea7e6c91bbee7)
(br 232
(pk 6 22 0xcaf6b72c61399cb58bef2149a8f720d53d5616afcbcef8e8acdbe723af5df0f6ab2f6da0e1aeb3dc567af3a3bd40ae4f4d05b3c1a1d2f0bdc8f7b54f42bc9dde4ddb248d2736977d)
(pk 9 31 0xef316f67590a9a7582aefc5e557eb1316a7817b1b52a38f7139328436c76aaac22965cfab366156d35f7c70ab4b4ef0b36e6c35cebfaab57e56dc99f6e27c9595243b7ecf14b4784c276d278ef788aefdd9a7cfbc190d72330dde756a68a337d05aca0e89fef1ca137d2d9fb446635c0ec6bfedde728cbd84669b883dafa83cc9ac966f9def6674d1c464dde83ba8d7fd8168727e2c2165b31940bd99de74d14661bab5f71c26ecfbe0eeac4bb309d7486efdbced6d9e6f82a9f217b33aadf46abf66c7b62d342d5990e7526f4b26db4b1c76966dadb47f896674c784e967b61bab48a676edd4e11ed0e8ce3bce13d07cd966e46ad6d075e133b3dbb0dd077579c5599914fb57e6f9c23410f1c2811884c347b6b00e6c6d9f31e58c9e2d568fecf3ed322b4f1376806cde7fa265b62fc6b76d9f66eca4ddc8ce155b9f1562d5f8767b390b166c9f7d0a0fb95a7802011ba8cae13d984c547156a0ecf37cb4c5fd784d6dd22a1d0b45669359c54d9b6c876cbf6c58af230e2e11179f26f53541ba914fb6ecaedb09d2ddec71541de133bbee468cb169ad930aad73f1e0a96ba535cfe66f3b3656cbc397b3086e49d4d6aaacadcdbbe2d21416b397)))))))
(br 158
(pk 8 42 0xdd549be438b437778bcddb9d1e47b75542f961699357096ba5a56c2f0b4e7bd27177e42609fde777cd3c83f7c6e84c13ef90a43a9e92ef23cb759092cb9bb2ba663d67c70b3660f575e215e672aafe6f9efbd1e5a3f67945a5f1c7b770dbac97ab21d5935a877c753a2b9edbaab739d165b95d5a8f98cb8417d3ce73386f761ed064dde1436cf1f94ca2ce16e9ddd78e938cec981bbb9c253af5a869cef916ec85e8529cf6cc1fecc323d6a2f2d4c9c2451fba5bb7cabf09b94f9bb31855e92ba6f915a64de58b51ef0aca7261437657b148e4290ecf2661d92718d9ba9dbb39ce253e6d8b09)
(br 96
(pk 9 33 0x1fb7b09c7efa13618b2ef79c692f4d2cfa15561b3ee9fd064466abc42ac6f929a65f5df5895ab0db2438ad9e1266eab5d861b1f94d35f4aef977cad4f7b44ff786ed56f562e955e2f77d27215ae9e0076bebbe6770a0e1361a8be4d6ab771acee432ead0cad52aeb0d908bc4f369ae24772ffdf7a83283a890e77c532b4f20ca7d9b7480556c47749778b1eb49d33f956d742f45193dd95f98bef6f99d0eddda641d884fa558b36e6ad128943c77477593e2f3df5462cbd0bd8ab74e27f5890bdbe4245e3da6d4716f384c9f993e9dd5b8a0854a42d56ed5af61356091df777cac6ac8eef41d94ffa0f753be2c9f74b3609ab41d2719b2f3baacad83fda6d455c4fb2127c36a2ad0f76b919f6ef9794fc53acfe11dddbe3dab84ccdd590e2b649df2537087bfaf974bbe138ef9b6aab65c3dcca671d02b1de7df5b20ae6fe6d5adb758eb6b919936cc7bbe7b8f0ed7704eec692b3e9c477971ecd53c97ab73874a6db6f173e6739cc98e2fdbbe3dccc376b65e832537d7c8f57643a0e2b79c8313d5a17965b534d65741c99bd8a9da26076f7ded93b8f7d72d)
(br 64
(pk 8 29 0x846a7c4ca110a8c47d53761e01ebcf3e5333776e3dc3b311c552df3a6ad79c4fe26683528e7c0fd9cf77258b34bd52539d14c25766c555aa362c348f2e00264c49854edd86db76f9e63d99c21665d8b0dfa0551cf4eba7309ced52a36ed5384358b0fe9e42b30ec494434af3c49513b9d7f73d342b7324a104a579f6ba477cda590e3ba6cb9c43ddf6ccd642a35686bcedb154d09ef8c2efb1dab567b)
(br 226
(br 133
(pk 5 17 0xb8eed32474f9c292ddbd9cc35065b3e64ca78b6cb5456d9bb9f7caac92a27b55e6ddf)
(br 152
(pk 5 17 0xae3dc1b36c555b34cb7d61bb89f66eac84929693aa33ed11ed84fab3ead0d)
(br 126
(pk 6 24 0xeb5bb54c9b37b5bb17b33074566f906659b4fd8a73bcfde770cfe79fb56a9fbaf2730a17c1ddf)
(br 176
(pk 9 29 0xfa7c94e0aa39841ef9dbb22c68aad771a654d213a0c1edda14f0f5894d256c75bdea83b95caad077bb6abae6434738da9e13eac7b10bf5d6ab2ae9f8a0aed3be2cf96cbce7a8f0106661ef807eab5dc4f4cb0cb3eef53d591efad561a1b0778b9fc14e55aa456ecc269ef326d914ddd56f6cdd32a7b0c353e1fb2a697b53c3f776c86d32daad0dcd8d355bd804951d4ead0d628ada1264d91f7698522aa51e55194b6abb8d577cd9f5cfc19327a42a5a3fbe3c39be2c83ef36a13be9e163834994f57ecd893fec9e39f428d30ccd9dc2bf55245465df94276ec9c676e13eaf00c195fa16a86b9cfb565e13c53d3fe9c19dce62b6d4d2a3753098ba7238d353b9de7399a4c9baea315b24fe93f8781397b0dbe4f832e1b6bbd525ff49fab676353d085335c9355e2b64fea9a63513d8b41cf586f3baa5a9cd2f083cd52f7d39c694ed5eb06d5c9)
(br 212
(pk 5 15 0x2b4e71bba953af5c6173779dd2962fd86f11ef9f53c26f915b)
(br 168
(pk 7 34 0x559fb32a1cd2db0d137aa4f78bae7d84eb72e846ad0179dce136797857a586d4f4cb64ee29dceeba0c2bcebab976cf13f4f3c765d67ba8d5a1a1b29caf68ee1bd456ce4e7dc25bdb690eac954fa993fa9e29d76574b75ca38377569f8df5fde2da831aeeb29a7f518686d24d2e46990af4b53db3de00673d3fb6595ec53ad4ad5e4e6b574666147e2b643aac3599fc8f6eaad13f37)
(pk 9 32 0x3f6a72bf196dd2cd29f0eda6d5493747701154f8d3b792d6e0c232654fd629f165342f61bb4e96ddf786db3eafc466536a8fc93a708f74f564710d6b50db8b56809746172bad0713c93bbcc9bde6e249932bbbcfdd2709f7b6e8c9b1de213f0d3ff66b5106c727c1c35325e3d89f0bed7c5a1c17d3cad9fb31d4f15a7f1513d1977bda191f90e83bcedde7c7a28b75cc994e5e73145a520fde0c8c93a4398b01cddd6f7f4ad7d0ecc9a0f564fff21076efaa7920ffd9372513c22a5afc2f2527d4e93ab227d4c3bb09fb2f569cceb4fba2bffda9cfbb26d514d094e2f2ef78fd8bd3e03f84725f49b83f760460270ed56e97d598e7eddd5aea3b937156769cddb985e4de8c534227c5fa6490f8326ed8b55a48761788c57775685ff4ef023bf58388fd6f63d8bde22b3bc5fbb754928b7d46471438adbcef9738f675faabc5062f2b5556ad7757e0c3fb31f75aa03956bb4cdd832bf476d2f1192f53d5a7a9962ca687193cdcd529d2f78c5ac62f55ab4a63f42f63b9bbdaeb0ddd55f86d56cddf434ad0acf)))))))
(br 234
(pk 8 31 0x73eee25b3350773b658ada8768391e8b1dd642b3cf56459359370da64349fdd8dd62b21126364aa58aa21b24d999363e790ae97c9adbb4f04d590e0d2f13ca32e9626ac63362f7715b768fcf2cf8919656659e57586c349fc5ec5399937cabf1df36b315bceeb0d0d8905e252e9a85da494d2d0655b91c1e7a17bf7787772986892af4a3bcc8fd45d61b12342937559252673e5ba69dcbb09d1aaaca8adadbc273b6d8e1a9390edd4be7acd4f0b7a7e89add9852a1dc4fed9b35a32acbc9db2439b7756eb34bcdc24a9897c90e2d2ecdf74b752ea21b8b)
(br 242
(pk 9 39 0x23c3b7b0efbb077233393324876ea42e9dae7ce8b4e4e53a2b6163c741dd22a2b6f38ca918935cce11dbbb8768cb7506507255582667e98509bac34127e6b0d9376cf9d17b20779e7086b68b4364dcd627bc9dd2dd7ad5937855647d21456709936da0f6baaff60b64f79bb2e1ba5ae9432cf15b6cf9936ca671d0e0e7dd8daf5c8db631016ece13b8bb56677519db5de1962af4bce136cfa4b65325e64d9f8ebf848ad86d3e115efbe4921c3363dd7b2d1fbbe9c9ce8b2b538507326832d9f24efa2b6ef09bac3653a9755bf64ce9e6385bba2c6848e1b26e3ba7c3b35aaf24e2f41db2ef98e85a26789b3d6784fe977a64258a49c375be8c99ae0d6b11e7bc783a59324ccb2466ba24ca660d56e2eeef1cf700cb142499a5b0a3ae5cb98a5630acf0915b775615b1c6e9e27c855326e2ec0eb555647f7cf70784ecacccf5862b75daed90da8d7f3395c9996d99578bd2f8b1ecc72b976530d8ade741d2d4559568a86ea14bd5a2bb4b4d90977289ed56acb655a2a9f12a661ecf5e77583c2778b2b76d7326f0ae461b3edd76cafe456ec87ef62f37)
(br 202
(br 216
(pk 5 19 0x326eb99caa5bb55653dea5ecc2f8390e59ee9d3f599bbe16f3e7739de7)
(br 56
(pk 8 28 0x168fd07b3215ba73bbda629d7b2575098f667d44eb509d36cc35999936d2cf74bff7ac69a55666a9492cd4e84d1e670d2d755bbe9eda53f75b664ce8cfae5a1c386e555fd2ceb57541ff6b632b5784cedbabc9aeff0a59ec95664dded943843bb53caa24f1eea42a6b74cedb51464c9b65ce74a6e79785a49d74668cbf61328b2b50ec8e6949385072462bf2fabc55a46836b1ecfcc9b3ca6eef39672ead)
(pk 9 34 0x3a4d621c08773eec95ecee2bfd10f8a1ba6b0caa130e7424ab37d08c275b9c3b752fafeccea2f0acf77c439ce53bb4615932f117f7f5b4575d35469ee8f30a3f432cf66e96efbc290e1333a3251664c56cd6ad417643969ce5fb66d39c873b85e5b1bdbafba1a1305a73846f10ddba96a25e5529945b0c26eb99d9ffb1ce776b7a049ddae73ad5d1999330ae916945b3ddc918fc933584c9ba65eb559bac3437b20b47ddd9c29924e573eeafc945bb5d59579794ddd66f621f9f128b46b374b6184c0beadf4a2ca69977ce642b37b428adc1c02d7b785273276e9936c954261db6df5862b725e158a995173e43abf3397f7944ac77975681e9ee7f793b9f6c9937d39c8777d35b5bacf2f25f7a0c9339297358fc53a3f0d6d7d158e19733f74873dcc86ca61f4bdeca6ab7702f73a6ad762933038524643a0c967d2e3f28b4c94dec362b6ab77ab5a78efe7)))
(pk 9 29 0x1fb0b31b4f3643f92eb2138435661bfd89366191df3713707b377586d3344159a79cecd8956967c354c24e7a792a727432cdabf27df21a7e42b3726e1b21d329384ac35606b8c34fb21b55e991256a4a43a6936b2a7fd125dc8515afed0726e4993ea7876439cfe6dd29a5e7eea79ce1a4f86d3253214c2acc7753f9f326e91dfe4fdf9e8bf6db210d365f2e159b9192355e3f24c9f2986c90ff32927b8af3617a1956a43ed1eb6f7c2d72f36ecb148addb0d5aab7777d4f7d59ee8cdbbcb9b2432d975cdf55a0e1adbfa8f2ed521377dd264dba972d0d393fb1599379c959ba1924cd14e894590e17fca64125a5d9befa9774b7716369e73d0af750ec9bb9f3ba6a14bc2b7364deaeeb3f915a5c7aae1e8ace71529d3f7617fd2b5349f77d679b8b58bb630ebb55aacb3727d25075586e6cf386a0e0f39b6dce2b0dcaea2832536ed4f29f66efbea5c5ac5a9d))))))))))
(br 82
(br 96
(br 226
(pk 7 23 0x2cb869fd4876a9856ed4ead778ea6b5dfbbcae439c24286be8f6c2f9b654f7b73e35c758c964165ed769fdde7dab5590d8386cf3ef8958613b54e6efbe9370b86d455aeef919b771556b7638a32f90d86ab2fa2412939e6e711424561a1b2b93e4a64df2439c2cd858172ee3)
(br 232
(pk 6 37 0xc292a926642ca58d2d076aa323d15efbcec04482574b3eea5dab434d670be42eebb9f21c27e6fcc3f7f5df639ac9ff36b6acb3338765347d12a94648733b36fd985388712b6db8c1697)
(br 220
(pk 8 27 0x266df95cd2fa6dd6cebd74b232ad49ba6976d8f0cb25dae6d5745133012bf79fe0f2cf5404d2ebbeb64ee3d9b45c6ad92352b1cdfed0dbfd627458d724e70896f62e351c334019d524d38f64577337d4ea10fe22d10d7be6c9aae16d436cda7f5686a49ad330baf4042722ab4e8b09b686c6a519a57f3b77bef98eefbf236436ea0235db53f89ffb05c68b264eef77d2d3231c4d66fe4895feee01355689)
(br 16
(pk 6 22 0x1350a1d86cd8c27238d76a92741868864a9cdf97e1b517c9fe3b83357f950666c6ceffc86a899b49d27ccad971dd9b0141a4908b86abdefd3710b667ffd)
(pk 9 35 0xaa7b4b99c3607c92ccb3ff2126c266f914ba19db0f7654a0c0487967fb483c36e11eddc1a670d8dde70d56d70954ee7bff97df91c10ff96744d3bf492cd270db5b79fa906aead0a2dec2c270f68c95426f3b9f7099c36575124e9a2e059ed5a1b33d386cbd81bbf5495e0ee121cce455682d1e3df3e83259a4ef0a3899330aefbcedb34f6a508ca1d75d5e76da3c26a22cbc2b68d730a49dcf9931dfbe6756a6ff8cff5105f788771a68084ea777c86470d9276dfd069ff9ed67db4d24313d579bb58c36e10eae143ab527cee4d59f7c57ef41926f2649cd623e8a699327db4d7033b4fbc292777c6b8d5a3d85bea15f2054cf8901568e6274904d39abeb57d12745c4283d06f5a8d7793b58cdcd7d3573e426155921dde164a732bff65f4697fa7f4aee7eeb23ba6c83a11634ccd9d6c3b867d0bff9f5395df419fe7cae94250aad0092b585935963177b258ff9a2c9853ed2ddf498390eef7d097459decd9ccaea7674367d8d4df3384ce8b6cbe8d0d6ee93827e544e11e213289f63515e550dd4e5779c45eb350644535cdd83af92cfa4e9653e6de154bd6a1a3bbd8ee2eef16769cfbbe555486e1a70a4bbc3657254b24ef9090bf3)))))
(br 202
(br 76
(pk 8 23 0xddbef2611edaf75feca59f4dbb2974e4756361825d97b56b36353d87947bd53582c6cbdbaaad84ccef384e732282daafb248ccb9930b85b87cd3d39c13d9569280c56f3a5b6e8ff91cc26969ab42739a5c7b8335768f7064afc3c70eec64f25862efd1068f75ff7d3084ed52c7283d86934e33aa34cc1abf367e80c26973a52f44d6f382d95876e2462fba0585fe49bc61b)
(pk 9 37 0x855f8850a598b7033dc85243c6cfd9925ee218f835385c23d149bbe9ef66a3299a528ae88e12142ef653d1c36ca0b8bed8a0dc9a5abf159275b3ea79ee692ada980f7f661714ded4ffe24612f46bb2cd14a7476d5ae30d36fc94f20d664c80c3c036b1581fb629a3d171807f251d38a6f6ad657d2cc685c36938d97b1bb3eff9e142785f4afb6ab63edac53ffddf973c3d702bffc7bbb9fce9473fc033fcb3a4fbfe8f0759d8b6643b8d5a2ba25156a1b0d318a6176cb8df2dd77c741efa6db1894ff96cf95d069a9247b3219b4ad94e91b2995a9bf6ed45260e7ca0f2c87779452729d06daa2ad990b8a79277e49d5b465ca2170dee9ec05da69e119930da8be435deff6ec748557e9f79c13ea74f7c80d5f837cf8c61a16058df8b92c754ea1fcd2a67b8adabf7d05a9e35d27bdd4d68c8e264db5b2a241ff621b845305993651aeda8518d2e6cf7c14e0dec956e0f7fb6beeeb8c362a9ecce4dcd02c0c34dbf2e7))
(br 102
(pk 6 26 0x1fbdda9cc649d3ee7090adfabf1e8af9f23932f656a53a8652ee37782b1b71bbc2e5903357ee729ea7e4c1273f7cb3dd47415a794ec91ecf331b8d2eb321c05254ffa2cfe527)
(br 210
(pk 9 31 0x24d648edaa77b8e9ac59246428c620f25f241c477b2bb7ed326b852ca6944703164830b618b748db45ddc02dd7cf794e24e1270b07a5b9db211ebf07bbab5ecb186c7381b67cc9df918d6c6ef4c9c22ca18424fabf7fb85cf9f71ae2b64a5314dddf2229e878e1dd214e718de74b4c91c59a26ec359213e0e7390a319d50c374c8871d6cf80dde6edd5325339fe436174bef88f7718c2eaca4fd1bb2aa9b73fd14e11a84e6715bcea73d47fd7527d9b12dfeeecd8adf207cd187e8171e4b2dffcc2faf4afc0a5269ee9e7d3768e6b6fdf2d966c1eceb6a7383778f677991271b2470130a5771aedf94fdf94afdffb3e6ecd21509cdf69aada5ba8ac9982ce68f247a960b53cee36033b766dfef918d9e93aa256ec05c8c67c627388ef6b717e429f74cbe436843aeedfb94c48cd5a68c9a5dc0fafdb3e59f2c649d24fa6b6c9540499b846754ae90656acb367b568b831bd53cf3c93fe8c9a6a6b29e374cbf726ae8f63cffd50a8115ab52e889)
(pk 9 28 0x20cea1ef55530808c54e2a95864d939b16532a79bb2eef86e5720ce4fe6cc2aeea6456db3e3186dbf0dd86d901acd5f95ddfda75119ba9203218b86aefdb6da11a4d9eecfdc2e34c93fb836cf8c49b15cd54be4e7ecc857f967c3d65348c42e43238fde6957fb6935de0d4c630d9669423a3dddbf1aef959d7e53e64b3db367ce2406fcea93d1204a58f06e3af91bb47020d8b8274c0948e0dfe43a5feb4e48796324f55392abf20c3a29d8f2140f692388addedd988bba3dfa4d37f46ebbbe536ef3e73925d703e8c84ba255ae30d55bc912f92146377dc6977d2a092b0d21ead385076fdaa429777dbbe70b80601efd679b06307bd21d1e134bb68f6cc9b9a68541863dd9bb2b063fa9766f6cb7f395ff4967f24d4f8afeccf71aa0de726dc218fbe6da7b8dba17ff1ba0f03fe6ccdadda5c60266c5c0fafc0645568aa4b6cdda7b76efbebbd1)))))
(br 104
(pk 0 0 0x0)
(br 74
(br 186
(br 152
(pk 8 40 0x4785d1e49e899326d6e5b95759d2e13493317fa2e70d34d4cdf33956dcc657d1176cec534a3cfb1328a6e42f7c1e8f6d7ef9cc56f27771d16eb539dd6278694d5f90a2bba3b8b57441d1610b50e6eab82dc62898cd1e696aa0f743be5d3bfba266ea2dba3cb7e91294f541373114ae270d2ad59372ac77dead72c653b762ab27384eb8cba5727ce64cdd64290e2f2c22db98d8b05d561a31b166b9b50ddd20f159cc27519ebdb2946d55bb2bac348718db3ec594e9dde2ad2dc231656a869f7538d757f666a80adc2d7a0b152283d590c6677a38b57e026f48aac933ab69a3c954eef2155ff7cab7b29d8b3da4eb303cc616e50d991ddbf1a768d9819560abd51143fbeee02eba25d21caeca278d727dde7b59b9)
(br 200
(pk 2 2 0x1231589)
(br 164
(pk 9 24 0x21fbfbf24e3af7e10faceb49ebf6cb75ce1ee738b9272788389e93a9abf41b29cdce9f0f5cf4e3ee279bfe4d3715a2e56c0f7ce19afc9b1598c39f7e64172f1df17cdc3d39ebf70827cb752c664e4cdd6ca7a70b7653568ada64d3567209e128c8e5712e9273c3aad8c68739c86a78b0d6ddf7893d5a9954d59c80985dcab133129565badce6ed459add382724fa90718d3db2173ab2abf22936eb08cf769b7677df99664ba1cfd66feddb6996eda6ab3b8bdeab41714fac1ecddb22cf978bbdd3ba6409b26ec5d4f5690a63128c7662addc0b93d0a533849f738e123b321c93a2982cb0b66ab2a33dd29d1c3b38e31f769b5fc3093c56c5214cb4face42f3974bab7613ab52c07cc75011755e745b4cc9b65baab30a5598dce376965326c077ea76eb37559cbee39c9bb6dbf18c4a9f3856653cbc4dd5a4e35b2f519e84b370cedbf20ed2ddaaf59a64e139afc6897c8c5e839764f886d3d3a49db283194bfa5530b9a777604a502252f2edce2bef)
(pk 9 33 0x39d7fefbbc1c9f7938e2ac98553c05863199328b1590a29999a514c6921aaa7d8677c09dfafd94dfb0a9d59b31eb3777dc8773cdef7d5fb76709ee676d975195655a4f8b8eaa7efec8ee558b0f5862a02389084e73bad9453b333b654e919c8253e2b39b1caee92d01c59f7cad1694fc59bb64f54e732b8269e4f8d76385803df3957e870daa6e5333ba9aa630910efcefd5eab0d24f43d98a85a16a779abf39ca7469a65d15465d5adb3757eb76d9d16f2755b7e13cb4c98376446613d4f24e31addd556afecd8b37eee5fd5c6a9695f97e7d846ea9f0d7a46171c265e14fc77506eea8731d4e82c2403bb31ead5fa9c63b317b17320d21c6355b64b14301619df21ebf1794e818918338d207bee10043af271eb0add9074dafe5d32662cbc737efb8fbba4b6cd8b2adce17955694cae2b3bd102c53cbc9fba05896068f395121e9e2def))))
(br 88
(pk 7 24 0x5cbc549f2662b75a6416269e66e9975f7b76cae975299ddfe3ee8412f7919963699beb1399dde8ef35c9ce4d4c83cee8621efcef2c507bf09cbd5af602ae4bca6ea2b058964ce1008be882b4765ba03)
(br 210
(br 92
(pk 6 25 0xeef49e1aa34cc1db243cd811ac4bc35d6ab2675f9dfa63bb98ac776102bf2f838abbcc2b77f79bcdcab2bb77c9c83f236395fcd18dcfbbe1ba88874f)
(br 202
(pk 8 35 0xaea977f764cd46ebd5bfdd68f25214c85c25728510aa61a3bd3cd9298b50c734e6f8e4855b8353eafcee5ead056a15a62b4b839bfcfa9de762f5bf78dd8bcad58528b2464f9335c4c2992154f7590bbc86a70d2ad4d272ac2edd6c95c0fef3761a5e15e1ba5baa2824e7dc4a0b48cb743771b52f219093334adebf589bb1b56569ae49d11e7a5d2f5396a9e17a14afdbb3d0134a0fbc2f172c66ed4db2e71522e20cbc093e7b9ddb2ca9953c5a51648ca611bad5bbf37e1705d290a1198dece179c266751)
(br 126
(pk 4 11 0xab2aff6571594ebf3f73533bf568b2ef)
(br 204
(pk 6 31 0x10ef12cfe6c8add909c3ab405578d4c667ddcee7c596cfa1966eab77ccd8d4372b84fddab50655fa9c253b8468309bab555ad9cd86e2cb67d9bbbeab2f15c1c2f35c5a77e6a65de3ba7d4f2c653)
(br 164
(pk 8 28 0x7711445efd5a683c99847bb2b88a94ebfe1b8843a55cb653bee62c9bb117be4f00b09d74e29f785c73e4a8569897fcef4299559dc0b731144e29d3dc8d253968d839be34d29e83c4f6541b7617fdd9759b07bfcddfed95dca62d4c9333be86ad710d14dd74e78ab85a560d33766c9ec2328093dc8afe0e24ffbef1e8b8901d0d0b8f4093db20def419b557e012504ed46bfc1b94b1cdc17b708c4263df9621dadc6327f4c77a7cb412257395f8c6345bd7f0646b849c638f01188b2b715b4197b5625a7894571386b93f6b73d6fc85319aaf6c876ee09c72d34adf90846ab9a5ead)
(pk 9 36 0x13de134a8cfbff391556baef2757ed921d321aef12d5a72e70f1accb5595cad49c1d438e7bc5756b643d30a0f0133b9c17fdd64385ef9c47ab84eb3377ad703e58f43af3ab4ba9b72304cbbe220deb4dc8df7073f6177717fe7ceeab2e95035e7c555c7daa90ebfbae56a8650641d6cbc29937239a5e0bbd4afcbdd753db22bfb56a64e50c392785843ab53cd99b31831cd7ec43179b27aefb85c8c83c32616ac541617a4e17e6c69bbe8cefde76fdd5aac82c5493acdb64eb511998cc19196353c637390cbee258a9ced9fd92757e9f0bcd710d3416ad7234322a35ceb55161c3fb793b919851528b326d939cb21ae8500beecbf8b77bbb41bfd43fefde4f0730a64caafdceaa92a993a7a8d8631064663357ed9568afec7aab4646f08cf9be8f61a9c276521776ff8cbce67751ecd3cfb23da37eead0032c27656cf8859932acaf7cfdab73657e7ec5cbddc17a8c9fab20ea793c6867476acab416950607b6a2e745bc9c2758908bc250ba1427266233793b36abc9f24eaba7b5455b4c86174a42d5793ac63b9aeeb6cb920e7ee692f4c4f30a9d4cfdcddd59594fef3be3bd5cc892ac7dcbdb29653a993b9cee973eef2d))))))
(br 200
(pk 2 2 0x72ea7)
(br 158
(pk 7 33 0x73bb85dec0956e4849995ab57763899377c376cba4aa3daba9d1e9953c43df8c64795cb4269655fbacac30b9eb7edb7721c4331974f7caa6fa9d1e49d20fc990a64c6b93718c9f4c8b4c2532b95abbce65c0667)
(br 157
(pk 0 0 0x0)
(br 164
(pk 9 36 0x17519ef7ecb3ead0d279c2eba1cdf1afcf9fb0765e5a53aef85bb2b307734a2dba05ff6dd62a6a0eb34b66c628cde145773567ad46d4837aeb9688b6990a8c97bc24cd35b2516dd33632b60ec3557d584f17319a7d4675e6406a7c9b9fb7201d951baea72d6b677f5adc99945a642f06427da634275b2ea1709e637381723356a0cea7c43c78d2fa794f58c72869704fed5feb71bf522e0d56846ca424dc781e3b26696993ddd6516b3df81374fa509cb3e432f465d76eddea35689fca77aaf371de830ecbcf7137312c6842fe4dd601b898422e9ca2c9998cc569a736ea4e7ec4bd5e1bbcea7d2ead83a3d999064bce6adb2dfbb84f0d1373bc4f6297cb2c6516b36c9c21718c58d0c43b677e558ec24edf89ee714668c9622ed953b756642945a652e58d67c99bace6bf023394297696e4d4f0d75c9f538c6392d5309451696ad1cd2c07775655aa51e83caee35d4e42eb2159b8e75359ac477df9bbef2acb54f0b93718c3523)
(pk 9 27 0x6fdebfc0eeab3308c62bf853d5a7a3dd494029a4526473bff61c1c267d96ba6c6ed0a787666d9e7cf0b33553fd1e4d81c21777dfbf30af4ff6ed7f39d8e10e98522d3c451469ba64994530af52d110e9d943411e9f83a6bd77ce97542b90bf5b8cf978ba552d01a9f77d5f80ed7010ec114f75486c1ed70116bbee4ef0b2f5df09845df81168bc9fc0e8806998efbbc1d478b6d743960e7bb3ec9b1691e5e1af5d757006ab7561bd0ddc1dd45a8f7ae4ac39f5b8af1eafffe3d4dcff2c9d2bb44ff4294ce5d72d7778088aba720ebae1347b6a5ba672d945657970f4ab75909289b55a2da95e0e0ab44e407fe09a2807bb2128978e79494369e0064aaddc1fc9c2f26cb403ec85a97013393378547907556142d254b8ddb0c95c3bfef94fea6ec8657b636ed75385799c671152e5cfb6efa4ae28bea5d0ab7bb5b9f7cf929081ddf7580c0203a2d166e7f9784c3fe8bc32ebb25d3e333517b2a316bd19cae0597fac74426552b93e977ac56147a49e680fd313c68aca663))))))))
(br 186
(br 50
(br 152
(pk 9 31 0x1dc75eec9c586f6310cfe51690b50cbff849f779cbd718f547be0b5eb3aa4998fadd3390b4409ba1ac2057ec7933784ce56538592435dd176de588319edc85651692bd2de5d5834dd54c7808785df76899ce12142a47cbab2498f542a38dcab89ca23d4796bd5b615f49f785d1990a30b564cc6fefc5dc59254ec20155b9651d6fa47aa23194725bf5b9332ad74738d3770cce2b718e7375dce58615e2b51385c6572a2badfeb166eaad949434e455bf7d6b6c762dc7d2ef4506a72ad55bfce642a3b5c692ed564ae7789be1baa5d25b8178499837544bdd4515fbc8cba4e7779c9ebef7dec77788b48757ee361974ae05b95f560cd864cf74776118ccefa77dc8e115daa5d339cdddc677ca90eef374b49990d162c4c0113396e17c9c8e88633890add28b0a6ad3b5bb3)
(br 164
(br 232
(pk 7 21 0x3ebae9e49236993edfbbc27e498bebb7175cc75dfcba7a84ebd5037bd2921fd6bf9d8c792776147727c4a49d8515b7dab12bebadd4276fd8b017793742813c94ccab2ab336b6ef84ebfaa405bf77bad8b0b83b6409d6f073dce62b27c9356ff4b00a126653adfac2318ebf)
(br 133
(pk 4 13 0x18eb3b5befcae24e91bbc56ff56b546357eab)
(br 199
(pk 6 23 0x1360e90cdb02afd566dec884c6ad1a9dc28ce8dba758fe56859b6548fe538dc1d55b55e803b6fa855fc96028a21dbe5fc57de20ee4853b88393fbc49bbb3)
(pk 9 30 0x37e41bafe8c5a1c694e8a92bb90f50e3da7b4fe9beea5c7be451c892efcc91827e2e4aad5f84a1362b2bbac1d25459f7fcefd592753201c58bdabe6ee39bf868d72b8af4e1242b72cf92709d9b98cc5e43f34955ab46ad957ec294f4f8dfa1c7f869a695c8aff5d6b71752366e5bd7e2c756355de4f98399db0be6df9637d24693a10efdfeb755b54ee615c21c811a846b75684eeb2566ed51798557edd3baad3e799dfd6a3ed3cddc9178f3ab6a93e2f4cbba4f8e1ddd4871795fcc6a735384e124dd56dd7d57ec59c2853cd56926309fa7b64855f94ea481d18d7fc72154f6613c4fe87fa7d127fb5bef92740eb8506463349dbaab00d7e3ba467594ff648c6799dd85185aa43aad0a6fecc9f6b51e76e574b0d7fb6a2782f23b904e354694567321ef14f1a13e49cdf93e369ed908d5a4a4dc2798d8194fe59fc74c98e25ea8c5b5238bc9e0f2193700efd24c74f9fe6a589dc4ee41bba63e6e28b3bacd231df77568c9dcd586a93fa6ac8d5b6ce9371572dd18d0a0ee045e357228cc774292630b9b98cc9f26e49dba6ed5bee3bab6bf0275c8051c5ea75ffebbc49750bfbfe895c909249e491a25997f9d74e395383a5dd48344a4f9626ddc01ef4fe2ed7))))
(br 204
(pk 6 22 0x3a40a9c5ed374aebbe1644cae6f914e11562d45f55aea12fbcd2f926ea7385e76165beec938b77d45e9ceafceee3)
(br 200
(pk 5 12 0x26c6722a6df5aba62b5120e97d449bfc72b90ee9)
(br 183
(pk 5 17 0x990bfc4e1d86d56efce4b3713e919e7df159ad4c290aafce5b267)
(br 176
(pk 8 29 0x24a6c55cb3d736b6ee16fdf920b3cf67d3242945895c8ef82d9b8e79321fdd19b5b30a5e05f7c9b2aadde166e2d30a93e67dd0733f9d9074953a4e19d52eaf3b784e499c9db0efd5b04e9b0196615adb99df5595abfc9532d6cc290a53dc952787766fe7f2216bf02b4f7c97badfea76a9f76d4e6c58d156c9e6c89bab79d9335fc5a49d2adc96a8f75bef8c653f590a9184a7299ab2b03747994099cb7eb2de7f2a8396fbb35b3c390cb70221a467632675b1ac9398e76dbb7faadefd0c639c96fc85b32ac5e992e96e549b599852145ad553d2c574430aab09dfeea2a6923b37f459cac8dbf2149b57e929f05e49257ae70e4bc9b39d3c856a85ff22bef)
(pk 8 39 0xa8cda74aedfb67f1c2f1e8bc1d6edbf7543a3221e9eac9cb67c2f35594857119f6b246755b99573f87a49d1a26724cf321795b1d724ce1b9f67b9b9c8d9f96ddeffbe24e55efe0e4f78463b84c74d98517ab2318b4874f9bf09393e871a35d56b6329d72363bee1d53e34162ff90bebf14590f44c77ad3aeb6523899cb2eba94598cc346a93ea333966e2b635dbf3ad5d25902efe69ecabf1595cd6aac8e27ddf2a2b18c227e498f56a72af76a2afdada462e8546706ccf2bdadbac49caf3ee9f7c9459f65dd3ddf2537c5d6757edb15f783d51db74a1cdb6ed07ef80fd0699333850e16b39d6ab635647129f0710e81913349dbb785d22b1322f392cad8c2c9e26f8e53a31c6a7ecc4398d5fa885bf5e68518512721ce64951285e99396ec349f8b1c89eafdce77)))))))
(br 226
(pk 8 33 0x53ce11c5c8de4e6145664db2afdf21728b43225f4b1a0c8fb32cdc2e28cc8ec71789e179eefd0e5166ffbf0714f325424e87614bf89326267b2021ae962599ef3efad475b290afe96d517c92cf92893a5405b2ef7f95b33777e192c64c8270b94ddebf84c1c2315014329f10c9bd7ef653c6853f1c5ddf629637d090d42aac2a5d6a79334397683264c8a6b52c6f6f957e3de3bc9c26ab77f7415c1f8c06419ecb3e58cef9ea3d86cbbf06cc8763e4f162b0bbfc953fb1426e930927fa2b60d42abf55be65c7ac5d1)
(br 34
(pk 8 29 0x2ad9315b24e96313c6bb640730a532b287264552db51595cf4918032cba03d991c6b9685a2586168b8abb32f2cd3757e21c5e3405e8cbab4564730ad901d4f756db0c559b8d726e2f57e129f10753db2db1796f18a7d9858c28c72f1ae42bbeafc9185f78871bb32176cf8d766edfbad4f6c94eb8e8e2ceb43864050e610b91fe96309179274c290ab3326ac853a78d5b1bbe9724e53ac71ae4dcc59bf534c99321c559ba5dde9f57eab7b)
(br 88
(pk 5 12 0x6ec8e2f1c7e85aa742406d9f0d27c77c1d4e97920b)
(br 192
(pk 5 15 0x1857b249b2b8adf25d6e807a7b65b6a2fa127b)
(br 176
(pk 5 17 0x713d2d24ea655977c16967b1790a56a5183abf3266154f)
(br 158
(pk 3 6 0x41d32d9c77b59abf)
(pk 9 37 0x18decfdc038e3764f4cd866b57598f6bafe57137531ed1d954e387c2099f7c8ee153bc32e59b3c9145a5cdfcb2b50b84ca6eb15b374191ae38bc9cc28c74477d93b230f6c29932ce0ef11ae57afc53e89ed0a41d4765942eea472556a89f74f4c966a6b236c94ff2714d27666298157e42a196184c54d6aac80e64d3e0ca56d57258617614bc009eb7e5d4b99c635fecc56e46d50b8ac90337e53d4d664dcb19936c92312335c86cdc75efdd2f2741924e90c8730a58d9b8d716331d125c873da9f5661a5c870331cbd67c49a7b0c26afdc8db258c497b013854c0609fb30bb660fbf4e4e56a41e19338e164c714bac8cd6a0181d590c687e8ccef8276a85ca639d945ba9c39c2a75695d27016cbc264c6362d3d2d0cafe971a18cbfeeca748eea2f0d0a2f7e145d3d4e8c6f62cfe28872a3a5c283b388e53a928f97432247b3f44387121d46d523a5cbba9f4aaacfaad42e2885d566348c349f41fe496599d3078f25de92ed6a01ca9bed953c498f3d2461267f09d1f2c8eff247662466ffd23caf7c63d13ea9dc50f4ab53b07565b2a7ae897dfdb147e89e8712f2d3e3d17df558d0f7be1a43979685d9677caf188712f8ecdc2e2f2d0e26b521fe9331e1b370abf7180ddfdd))))))))
(pk 9 38 0x6ed563d0d2f2b933004bd8eea0e84e17be5e98f6e246ae0da739d3cabe7ca653fe8636ec9babf4929b9f01be9cd7f2bb3007d2ab0ddbb7d49096ccbc843d0dc43b872bd98ad6b837c53eb2730a434f0c617c99b775e7152b5474214bf8c53fc90d5f93729c86630ba4aae5c1852f6ec17eefa474e9a6a11e8dc53fe5cc1653c63573764a567cd3d995a9660355cbb8c2d7a799dcfd9807c68f79d34ad527e9f63a172b62ac5ec55ae4cc1635568f7e85cc753a7a3af3b75c707068e12193e1773e92ab31e6c83a6fedd67bbceb893701b6d1eaaf130a6435c8c12d7e5eab0bf5719cc5675a94d243de7c55a6b8ab50d8e1b95dbb7d77d4f106e1b305a5f7e4caad072d1cfbe791ab28eb8cfa5aa9419c2a79f5231e9590d861d85ca606856fe8d79f27c99abf29c97ec3d93071fb73ebfb0dea3ce10b91e5a2f9a1ae153d2abab7f245e1d93edbe73ac8eb3249785db63860e4da7ab5271674f4745aaca0e1724e1d93327cfb355a85248bdb4708dcd8c27c8d7d29d58318d26b65c670afffb3ee55bfa17dd891b3f534925e170ec9f219b7752f8b))))))))
(br 133
(br 151
(br 88
(pk 7 24 0x2d579262b8306c90ec9a6ced22a5bbc161249b74132449e2a131c9aabd065db6ada858aad1595c62f6318318638219fe4d46ad79d087986be223781e9379d5a2b171ec1762b7ff8c342361bd087d25fe74e9d1209266b05a5b74f6270680769159e3523ac54e2b9a0f18af87dc66b417cbbd2c36dd3685dedcc1703)
(br 220
(pk 8 32 0x2f9de7541393af4974f34e1318c0b314b153a5ec53a26a74efc44310f2b86c2a84356106f1a418aeccd48444bffe158d759874e6e326df2589575cae45478acba96ef4d3d96607063cf419cbf6f971a5975df1d82ff7983b22df966bfb4d51e4846e180db326c86557197fa421eade2a129756058b85d1363e20dbf1f7b1cba688b30ef7cf93aedf9e24db4dfba2ef78bacf9a123d9542570aaf8b38213560b910259a88685d2c1f0b031bc4f8ac3f6659a28342c55e326951bfbc451259cb20dec4ead)
(br 146
(pk 6 27 0x5db9c632aba5c60f1658e71a15cfb66ad06c309c55a21b32aaffc83cca9c1512ccc9b61a0d4eff67ba7bedd7795606794b0f8ba67b3)
(br 194
(pk 8 28 0x137a3bf05b8c24b31a18dcfbaba547bf22b4cba9979c6a0c9b8c7e941baea3b33e42c1ab37347b8c33e2ac73983a9263f49be9a4571ab51fdf420ddd3f1bc0de350accfc42db45c6830ef7edd4ce534c12a31acdc6283651bdcb7407f92ada7018e98326c6a8f05bce03218ab74dee3044a89d50544b9c1a9574a9d8eb1078d715b751e924556974e7058b829fa5d5bd441e5d01d1d7ed24877198ce7478639a39f28dee6090621314554ede64e210f58974e60b1bc26cc6ab7a15fe3781b74690c5739f0c0b096eab41e2eca93)
(br 232
(pk 8 28 0x6f83ae30dbe425e2576f01c443e795690769d4c66dfda48ac8a55cb013d63fbf692ab56b69bef1229362b4b672adbbe7778f237c12a10484df4646fa77ec8721a0e2bc715399142fd444f334730f9d48204636d34a158aab7e83a3f8ac07209abfcf36b3fc8a6aad8a1fa241d501693b7e12456a95c8557066d41ebf9145d5a13bd8c70b883c78e9dee641d3b55fef657397c869e52dc6650b04f9d5a670db698f341f035d)
(pk 9 27 0x5cfc35de637c2eaaf62a451eecd2cba2fc6b9fa11edcc379367e5d21ba4561a0ba729cdf9b9d45456431bda46c66e4dc856649d45ec0e1f818b36f1fea8e905e3a880e713fc841e378b2e46fe4c3436736a80cba1c6cdc7b4a2b3221fcc87ba356120d6a8e5ecd6990da49fe44d95d1c4da00b956bd86f1c6fab14484fcf6e955945ac876ad986fbfc364fddf0285ec5dc63bdec2c078b890036ba2070176af56f18fb469b3b79b4ad7b1a9e7a82c0bd53f4b1bca80e3d83c7c7b2b892ac2e4463811a8885c25b5aa79bce2a1a6f90d19558e5ec46680d743ca5d16a8870c355637b595c161219d08f84f661fb92aa0e84df4753203494b05aacf60386a3e2243718276d011235ea8f62ee631c6a4355a8cd0fa642e031b1e625aa59b905b8c36172b70efc7b569e4df09c161b779de26b7e667b4655921dc98f447b9966e2b719469e09562b7edb47e1b07f54de53f980f70d110ab8e38e975fb21e083e06733befd88a0cd26bbe2c8b839f23da55b91a3c3e05669af613e4311e467b34e885c8ea6d580de77181c151fba83dbc1737bd8f7560b0f644847ed5b336f9c06ad0d726e329c4f3e63))))))
(br 157
(br 156
(br 146
(pk 8 28 0x75c9a138b38ea5baf1785593179983a2d0273aee3136196bc21b7531799a596f564a5b91075e3b64d82557b436fae9a134b42ce216f944d4eb1e71f4b2813e3a723d863f6746a7b9b76e094b4619d2ea9565d8dc8f436e58ea904c42dcf354cfb4c441bed48f7b8019cfea214286c62db9a5968c2ab6d7fd5699a8c58fc31567b8c755c9aad6d464d9a4fc38dd288f2d6fcfc8f68b04c85d4ab18a090eab4c94c662837d53aa1385626d4a67e928cef8f74e2cbfadcd2316999c2532c50d9092d38abd56f95)
(pk 9 25 0x20929eec5a3c0a9d2d464a0e976ac84a7f9403e283aff9e6b47f4805848fe130dc8e8f6eba5e2ebf529d946ca7156191dd6db0975499d22553b4d9ee94dbc40226eb1d1283746ad239132ba5d54f4426d34c667968974da106fbf12ac5c98b242279f755e82f9c59b59eacbafe60dc2d1582ea3513de61b4df130df634cbb73c4213edef9e71b376e6fbcd466b69b6c5accd1e965b915687834955662d2f056eeb4b138b72adb757c89e3c736ea2cb6868117135a6c30b83ada98c5a7384a5b6c73c786a3193dd5bf7988ea85a1cc10109dd2abc1d1bf948e37fac2f8b36bbf38d9404e342d56b1f8df09b2b3dfb99fd2d94d269bf3f39f6809b52e3c67757480b3d357653bec2e343942970baad94f9dbe2417578a680b699fae23f6c26f134b0cf775c2eda37d9e8c65c583d9e171b38cd596cba6adc7))
(br 88
(pk 6 27 0x1fb432473b48edd464561b651c407638d79aa767928c4342e6b4171a5be5440620ed97)
(br 168
(pk 6 26 0xdf8d1249d2eaca7f5180c546badde24d86ef94c80e0939a659bbe4e72195b57e64753a3a4d06896c80cd69304cb2ae0a899e4286ca6ef23a580de63fdd)
(pk 9 35 0x398c7569ae4655ae896d6924f2144935cbe4965d73bc430efc5a2570fecdbb73aa8b0095b28cd42766e8f2e8929d539561abfb73ba454e19ae46a253a63146722d6d77c48af990716fc8427d9364830fec4915c9b91ba4e6ac5916efc364dd4fb271848b26b228960eac8fc9b86d446372664d0abe1d6c36a92afaacabe356453e4c8e17538690d079a6b78a32f9e7c06cd120b5f2bea7d929d464c29378c72590d81be664db2e7c7f075135c73e53ab97056681907368b5595b1aacea440734964f2ac6de255fc90ee34b9c4ea159d44518d524dbe462f3519e5d22b2a84da57eac54063f093ed75e7d5a1af18e80e1d78c07348a961aad53a8e386fc9a7283a8c6bb2db2eb3709c9386e1170fed5a558d13e0ddf9f90a2449125ac777dd2034be79d46a1b6759b9543743238a5b3cad51d77c598205f77c494c06550722d5a5ab4343677ebef90ec9f2ea59c8e2d36b24e428f997e7d8e82a71fa4cc86a2d2ef792e160a8552d01ab3091d4eef7c84ed90dda73a58857cb54261ba6a9c992d5d368e95f510156d5a7c86217aa3d25073851ddd))))
(br 163
(br 88
(pk 9 31 0x4cc193345365c441f1a4a29c7f28a23f0773e436cfb373926d3dfe17756c873941f42b71c89caaf305c8222db513db29ad3111abf74e0bb93492732a7d283e8e39da75104e6e486976d6993685340bd9278cff6d13d95340c36f918e941607f6d957a7c3b0fa4adc0586252784f04b8cbe5137691324ddbf8353907b51162fc94cb86d3424316f0689a66184ecb051c13f57e3ab24dbf68e8f62197a7b8c2a96e33ded0ece3cf4d7224ffcdae283cffa8db7454ec53290b96b043534a0353b29a48eda589adca4add9fe63cd28b9626d4a0353b0cc9cd27b80b285c21dbbfcd38a44519eed6c86034aa236de194376dcbb1cd22784e3510ac5b6eaca47b7390374d6d7542f9339beb151816f0271cb7b5b51993b2addc6877e4d5d2881b15fe1b5f)
(br 208
(br 156
(pk 9 29 0x37c9771b38ff4a04d375c52e92a285561f1cae22e0fc4f6ec52396ec235812dc33e950794ff1d8943f46ae137a741d67a586ee32eca2c6738be71de2dd5fc6a169a5ae676f89fac99e266e95d591f1971c8ef978a5cd6aefb0feab09cdf258981d6726cc703b6034855e5cbb3933a9c577937d351e560859057ff4a356c80e38bb82137b0590fcbbbe02442ba58fbf6677cad77f8f7355926c710dc46cc1b9aadb02d9f1cf69acf3cbcc1f3184e926ab94128db80a9c8e074949b4d598687cd9bf8973d6ea2ffca497f9100928abe4ce876a109f8760da34102ded6279108112819b9ff34886e2c3238c367ca34d59ba3e37c9b339509b4237c086e690ec4c4dd9956441f6183e34959e93aa67bcc0ec79a5675918e7e96a329c6b373482c8e1f55b545c37d2a08dfcf77db2024bb393576b3a3a665559fe5da8c351fdb788fd1e131be2b6254bdc8e193c70dc6b06109523e0f4c0faba3c97a326e478215d2b9054272ed21bf1e9a5d810744a275f)
(pk 8 35 0x107bf9f6136d8d1541cfb7f9473a1b655d37c272ed191956ce72d925b6c4bd5d1ef9666a472ce9c6ba78f897bf038a71f23adc2e1b41cbeab35c27caeb17899c6ab31f7c85dfb23a9c883a094e17ed44accb1f688329e5d3f8680b0c2ea23e72dd01dcfc9199afbe44507218e2550ba9d243559519a6de32cc1f6b0b3fdb2a309a4bd8ae2b09b6a684e1cab97416594cbe5246a1a2a672ff99569b9e05a584ef951074ce0d51bbeab53ce16d82ccf2e0d0d72cb1dcf9e4df1efbe709df9753c0e2c4047d4586137edc83768366b3cdb5f248571fab4d2a6df1c1096efd16a91ecc373dadc368383defe88d4ce70f9b75f2a73e66559111c52504f30b154bb8c0b433e57d9e173f))
(br 220
(br 52
(pk 8 28 0x171f77d284dfb289f84e97017b0954c8b3c83399928e486c06ab0d0bb3c4d4871f3fca2e434aa922ad18ba96b5c7c1f038e0f89c4bb556e1b6cf86efd9234901519f9173cab04e3e1b23662cf1d342bd9e1b8a74678ce7f28d5e3856307394ffa86927b41fba83f2d9544cb25460f917b4c80c36cf5586c74399a54921f433a9286a5c2c0be312817b3b3f02fb56b2cec68ae4f01d5771a48f83eda9b28408dad9d91069ca4d8946a2176d28ffdc61a791ce506e5423aba624c571f138967bc705936daf1f36f12b646a950aed0fb1c1d2ac3fb665ea1380b780d2436be06b68a9bd47e79b)
(br 40
(pk 7 22 0x61a8a9c9392d99df1f3585dba0e8e545ec358fcc83e0454470b2ad440c99432ad668299538a82c365c1fe320a6af9073612a985e57193edacf01fe0c723e138a604d2471c8e769066562971a03a85957c424a630d3aa17e845599a3d7165ab13744ab1f83e6b8b8a635c9f5c50649a8aac630ecd6da85ffcda7917e820eb4c2e691b6f)
(br 64
(pk 7 23 0x146b883ade0db48362e47219fef69a06cb9ecd710c0d2482d32b889cc948604a705edfa8d3562fe4a1b3541da76d5710bb0c456e576f0cfa3116f029601f30180fb4fe5d591d466acbb0d6e420fff9ec4435c9d0b9276a0fa4e90c45a689f730d46c1f03610dffb4bb557c2f80e5c3642476980d1)
(br 28
(pk 9 27 0x2728b2e886cc5339536b24622cf2f8fc79fd8f68a942ee8cbe0fbec088a0e966de5f67974a2c02991f25b5c6f3cdecb31f6e97eb24fe5f07dcac6228ae51c70d9c946de354a3789c17f440946be3939661f87ded9e4f9c9748a4a5f0d83e4f11494367b53b2e3d5b0fc1b6553238840a484e170b105bd1d799761f6e97fe44712d1030d56f6109ca70d9cc6af247248131fe41f5d00bec8a344acab377ce50e0d2ce8e68f6b3a31bd849f229ec3f470db542eabc72881dfb798de441b9e5d1bd05c963018e6697f68b11ee3699351bdc90cda272a85c350b5580c8a1f2e80951e46fda6b33e3f955b60b28c934a37a18e47c8a5d01f1803f34b751c4379c9ee0ed59e6c7b599bd5971929473c156f5f00e44b72f819951cb312b7adc848696cdd589f170fc2c4f8d97)
(pk 8 28 0x29c85853f0436f33cb79152c8ea22227dac4f96472ebe28d9ab335df1bc9e1ae06170d70b17d6321849d98bb563e0fc6f51b37c9ae3793c3eef85c861db9013ed35cb19749301c44865f0f82d2fc64159e6cb850b809288bd8b35186ade1a7e1f0540b270ec2e1ad580575c69acdc920c59d394e4ade345483b88834f4659d8ae8835acb3039b203e6c034524cb0559b2ec7101c058f05cbcc863cc9e1a3e369cec4f75075bc06be4fe6b7b99)))))
(br 64
(pk 9 27 0x5ba50d86a8ba985099151e789bc7c872eb6430a3e137ecc9809bc11cff9398aecc79b3baa3c8777e68be9af9015bae2224dc34ca3c8777c4711b351da08b782ce62b4d170359f66a26b85fff6987e36d5012387c16921aa21fecbbe0638d9ff21f09acc8777d1f56069b60b7acd2c06435178536f9e6c2b4b80a6bd8de3694374c9ec449f7559984ae92b8a5c787ab07e22b334b7e191c79a21bcfde6344d6f51023c3add4436cdc9593ac301cd667a7e087c9736cae67754a02453be3e5d5f269464bbcb55bd2c571f86d3601b885f428e05b99ec47170ad115e1be8daa6966eb32e8acd67b85c6f1f27c458692432f8d76e472111decb7a34ee102e2aab23a6912296366db2e305b930880ca67b43126071bdac6fc30cede35059ec59f3157b4dbc696e6795d6ec34980e03b4976992b0d44ce02daadcc23524eb3701c8f04da2b94fb496ce95329712d11bc0a49748a43b8d7f9f)
(br 52
(br 146
(pk 7 22 0x7ed4c977ecbb56cf47407639d6acdce44d964dbb202f34922b8c67514d4a576d6f3be4d8af3bf52378980ec7097be6bf349010676f37f8d9eb88fcaea2034d01d8e35972e914ef90771b78f8cedb2e8aecb8455a6b850e1b)
(br 96
(pk 6 25 0x26e6e30d37967ffff06aed907404f71be1bd443c67faab6a66ca82ca324374b0ab788af6066941397e7e39d5835fe2e698aea99b1b36a5886f656e1)
(pk 9 27 0x871d32a30990751658c05b29366ef89a4db584e671478e674b6c90aec4f77cdf79b78b36f2c6139df69cdc6b2ada43907cd86c3fdadbd0c970b0d18f660b77c8766d321bcf3bed93dc75c62690ffcf656a990bbbe4521c16e3e4c0f889748b560bf58b7ade0ce6da8ac6f350d8b3ab2adbe58b8d59503ea62a4a04b755a8dab2421a8db5115bb79f86f2bb3696bf0097126c84df6f170178e5357e379115b4c378631dbc68de20e5c7caaf32125c5db44442b7c32ac0966346f2a1b33a574a1ee5aeb492d9b05db2da1b229930d4dc74f8ca4bfe5984d143e1f61f21908e67e0ec1c716d11974740703a7f87eccbb4d365bdd7be1be6952cd5cb34380720e3ef62b0db3744a2a32290c5436176d2b86aac9305b8c3738ca1ff6a33e98aea3a251d938f36699bf34466699a8498d3078ecdb9f3ee4dc68ae44697871a69b3c3b556e55bf3dc25987c161a2a4c396efb659e47f1f55f661a0bc72cfc4560ff186d9b1ae696637d2d9d9b06ed9e7e76f16f091cbb366b99b38dbca86f3f5131c7d9b268d058d7154790faf23)))
(pk 7 24 0x7f914ce64d86970b8d766c55c6dd55acc0605c9ba5c6b9a75fb589e0b653908bab6f0f2d673018acf744ab247579c9ed0d9567b10e16e3821ae2a4472655309c8ae30a6de427371a090c97ddab4c86d7c4dab3085d0759a88dee48e04cf2b9aa0672e30da6407798d))))))
(br 169
(br 220
(br 146
(pk 8 20 0x3643e03568212bc9aa7930ed72a9df032e7f9a9aa4a1b4cd18f3b221ddf511f354bb82193d5da5bb55d51e5d8955658e4944e1a80c93eecc12916af6a08d43e5415a489e3a9012ed2d987c84a224793f1e7a91d04021d019a59662e9c1f4b8d7540f818f0c67d64a257913867d46eaeb7186ecf1a9e556d59262cf2ab495ff28eb67b8cd6ff6386ef117ea342b718a8beca30e65e3c6212d5328fba956f)
(pk 9 28 0x5679eb51bfdc6df84e6d4a6de1a0b0b8af440615d5ab409753507426a32ccaef2e312b784f0ddb89491f7cb30a8bed4ca77de5cc2a7915ea966424a55cb3ec7b2b1235b8903ce76a55fc89e5b8c1d51a49f6eb078def21322adc2b2392339ca5d0d9cdf21715d4d47bc65b303568f8da9e5bc6df91a89239568655b9ab4079e06d2addaa7349157c9f25696430a9168b361215ed167872e397b1bc5d5a6fc24f66d5bc4e51033f01b6f5314ef79a5e2b161b646bbbeda07de6cc0db792f46acebf24b8b8361e1fa5f54ab1399556e63ded4a324f903569115d2e22f91e6dccf25d08c4a34aa2caeb15de56e788936a455adeda2acd83ef6ab0275d8b0d9f6cf0f7665981e5d94cab33ec366909cac69ef5186ab48c957188c950d51b8f363966d4ea3164277ca8a5d5ae377a586c742b16f6bbd8f83eb323ab435c613a5ddfdf25994baf724921625dba491c4ca5c5a8d863de532f58a3bfd131ccea5659fc13b5b3c4fe68ce5c85e76ef750f950d0d99e1606976acb3a350795c3e05f64ba704d9e1a0fa5d556b7c1))
(br 92
(pk 8 38 0xd231b7bae6143722a3ac70f8f28741c07464ba6fa56a9cc562a75d192e91457f2170eba1c714648aacbe6cc35aa1701c91b1e5cc0c8d8b734afa4b54e62b2bb3c877385f973783ee701b88565f472487ca648c561b3985cd643a1875dc263b5b7f183fc8c731a43e4551a3dc8d7c2e2ae30d8ae88c73ecdf2e923496191c373a736abcec6b99d2b4642ef10d8abe5c62fb9f64a207a509c2ed5718ace6440bd18a86dfe13b2b54fc1515de4171f6cb55e2de1b15be42c01976aed05673eab31fa8e6c37a5338a80b549b789cc56f90d23a8b36da03f78b761510adcd9b0dbe4e712cb2192e8e0fea85c35b5c62a0b77b91a4e28b78458b8690edb8b)
(br 156
(br 146
(pk 8 22 0x2b8bb6facde2136bb78893f7e13fc3a03e8556258e0ec79c74e09d9dd50dc1380f51465a8f6ab161213b2be5d5661f3504bc678753bcab2cacf31625660ea3effd66fb5b6661f07482273bf9e4d888c443565fedcf2a77ff5c13a9c6ac378b172cebb3944df131e25da1510dc26797518b3a35718886d4eff7d8f21b9366fbab65e7647dfdd709951476eca0ddd71e09d6eca3507aa4bb77de4134781317fe538aa3fbc213074371a91d1eff6f861b7ebb54ce7fbaf660115f997)
(br 181
(pk 6 19 0x4bb1c3cc71f1573c0fa94ab8b5b75155f6c333367952eccef10dd5a1323a63b7c1b9e0e87c099e678d416975fc3775564bb4a1a3c8123b29f64b422a27)
(pk 9 28 0x6c5af086e131aacd564a795bb91b54ada73c394ce13a91e1a7e6971acd860bb84ad674923c2e360bb7c7d9b5795bab4276a8fbac278e495698c4f9c2b318c379e0073cb463f932928686e139370edd6137562a8c1e22c935b85d2ef931f3ca6a38b0b5aaa777a5d08fd6601614b8dd6b9cec1e1adf12b855667188e7a84d7132ea8c2b8ba84c34133cbaae227965fc699665791f83edc0d0267652589d1c6fbac2d79a22506f5aa462f16b6136aba99e9ceb7dab71c4b96ab4c637dc6792520f1e70aacc7b76ab367b77e3a074fb53ab490fef128d2bcba81aadc74b80aac3323ee263a5e895a30a53ed8b5fdad878944e5fc54df09c16e3423cea8dff933b0fee72ad9485621306679164354607c4ea36904e8e62ee21884c559e670117eca7d82c847e23f5db82dfc3d11576e6307cb7e309e3a77d9b7cbbde238a5c6ae312b1ddead7b02d9dce395c4198bf55b4581a62f2b6ad6ce5e69c7852a1394f2ce594797391f553607ef2eb9464e72ea0f34a5599099c26967dab46e0865791b568091)))
(pk 9 32 0x1d72d70d40efae042779176aabe3cabab22bae9f6391afa28452b839d4270b4c58613961a08b2d7d466763b284e573ec054ea25d67fc84a358655128695de42da31e46c8413bec1a0594ce2b2e8fd98ab8c708d41383a356d6796859b84afa956fdc1ccfb7079f609cdaa52bcb1dfab2b8112ad04858b5fbe2b75936965741c8aaff7e557c993718b57cd54703afbf326f970af9cecc8af147a08addee3a28c8a9269cccdd7228ab8dc9666b86e8e82c872e067a4f6444484e552b47d450707836595eac7ec7413c82ddee719f66a21ba595ce4868ea0edfe6d8b20b5b22a3cdf9cf2e0df9189e25d510f1c2720e2c6b721204e16a3096a908e6085d442b3191d2ddf1f04eab731285773a3dfe450dc3f441fc598b123aac5251edaefc5b923aaf282aeba3f976ff55a0e73796a86e728f09c8e12965a09b63e5110963a56e7239c8b4e6973f1e50552da420bdbb28a849cc5663ea9fe6213a491f6a3920a11f84eb751847527a2eb4d90c4556121702ad7b))))
(br 175
(br 88
(br 146
(pk 6 14 0x36cd65392a1383ade5b84f2c785bfbc6f7d9e4b74d6562d393574516f21d4f6c9e40cca5651ff)
(pk 9 33 0x694e7b02ad41bacfb721b1bde45607cb1a6f6757894f945772de03a4e538f8c7213f0e95bc1d33a580e1606b81732e1bd325d42eb1cbcb4582d6f4d3184ca50d6f7589c1ec0a8db4165d0fa124eca8f04861ec9e429939756264dba9918edea6653784e0f9701c29b792e5c16e40b15307e3a4e9766c6ca1db7a0c80ee76b1bcf21fa225e3a7d9e4873f0f073d82cc3b880ee4c966f1f106a305baeb78813acd20a388e271ed0edc3921571556a5ae27e1e88c60f65538d71093db55b8afcc12b790b6a7389e975bb5ff8dab78b84b6f7509c876caddac4f12bdb28ac36daef0d39df873ee76b1236b79ec43f309650d8df1d13e1b6523a9c86d978ba975ba1d8c642964973df78a63e00ed4d715ac8c88165b8aa88f34e5c42dbc83f525d7444233449891098f4ef62b0b9cc926a5dc99748ed31509d6e8eb28ac4f7793768b751530b8f86c340c06e387c490b417515475cb783d6e5d2c643872def602e9c3e37f8b9302dde849e0ac11b15872de3ccb5390e4ba78ac72f6b79729e686572ded6214300b723e1a43b6a69efcc924a2473fe235780b97cf))
(br 208
(pk 9 34 0x76de78a0cbdbb0c2e4243538dc876e8ca37d32b8bbde1a725d99c270d95091ac4a175ba8b6a4388bff7984ff04d6deefa48ce9c92a6c875678d9b0c4d96f1918d59c7cb3b355bc874b95de6ab1a3cdbd67de0f8d837dba0e3ed323a9c2725eb2b37f83aef3961af84df7c4cb073b251c5bd7f21dba6709de60386cbb392b9996bbccba04964b973c85cacefd4b3c13bed5a09004ae739f6da86b4dfe6295d085c946b4313ee44dd38b702f2f31f73e41c8e570b83d956eccc4da5c270bb74bbb8827791ad0c4dd383a251c85c1eca5703526f999dfc41dadf78eac8c726c3486574201971abfd4e1398e9466787f77dad9365da484eb77904f2c54fdbcdd2b0d80e1cae2eb216986c7d6eca79136ae5d974fb15c083b66cf0b036cc364aafd5ed144e45fda1a73b492190e5d6e8e25425e6cf599f6799a53a58f32edd702790ffc77264e95aa1aa5dde7baa69c6b9aac859a57954976ae136f1ae8888ebc1652ecebb96382c0e1204eae5d6a9366b2aad7b)
(br 220
(br 52
(pk 7 20 0x252fa72735a8d955a02164be2a5d67a3b2e154c896c86804f21f0d56f50b8150bd5b4fe45725bd163a5c9132250c161affde1d2eef6d1a951ace28e96f8ed93abec963e4b75db2cccfb0dd7f5189b1f790d10cf2c30b07c09d6a5bc2a0112ff9a04db193e0e9bdde9724d451d05e6c63b9171c7475bd39382c2153430fc9e6334915e89261feca68a2d6077b)
(br 40
(pk 7 18 0x991f20d3928f859d68e3dd128a2a680c0b4367888debe3797dc9aa2b92a986bb91289c09d4d081e630185dac3ae3b7b36f367816253406341adacdd583edaacc0635c6f6b6788986be298d7a21aef7fead)
(br 28
(pk 8 22 0x33666dbdd7091584ade256b0b80dbb2c1b9497b59e6397c365c96ba154d41d556ae39f62387894f2b14300c112cb2e8ac0935b366d9e37cb85c061614dca5d9e5f51656d0151d59de793909de61709548ad56eb654d0d0102e4a2831cfd09282c09ac03d700a19d6aed5088ba9c24eb84e2fe5975ecdd565d41bb78484d9f9ed56032a95c0537cc7b6d58cddcf0f94e160fb366f6b19e67a7dc89c4d3f3587c36863bc4b55df1aa5c993cdcb6b787d359ebe378d2aad)
(pk 8 25 0x55bc8a125f0ef6f3f92170d8dee402fb3c8fb412fbae79678afaa680c0b37d985406ac030580acd744c9fe6d5a20e085d56729279963937b36dadecf4d1234bab09751bc699529532a380c867d855d49216cd811566f0195a21ac88b9bca80a0c248e434d246019217558880356be23a280c921b3dc06fbb73ae05c90d7956fe1cb7510d75c72b5486a30585c07fe2388e720b820d6b0967888057c06431383592222bccbfc6b35dec03aadfe1a5b911bf55460da70d904343c22f21faaff3218ded62b4d06c48273cda975f5698c378102de4ae2b512f914e4352a37cb0d7ff0d7139d427ab0ad81966ba37f7817baad1f))))
(br 232
(br 52
(pk 8 25 0x2bcf0dbbeda83a5d101cc9d52ea29ab89e58c9f0bbbeef21d1d7b08ce4e1936cbd89e174bbbef10d8ad9e432c84b9fc98f78e1a097279af9e14b8f8f6167982a25df4d84b2f1cef1f33799888941b9999fa8cef166c55de221f754d351e5decdd483fd313655ec51c72b98fd5521e2ba688ba9942ce435e25f0f8125ba84e1aa2fb17cd622797897f2a38954ae9a77e3b2ede77a596f2e351bf559e5d1c9bf362f9587ef63d8bc9)
(br 176
(pk 6 28 0x6509c1e02556d3ddb5f33264fa0c27ab8d54eb76ab0d06a223e696eaff2bfb230d8ab791de7cacaf994064868de3ed9005bfc45f39568ad86d58acd99a49cf)
(pk 9 28 0x58474fd5c450db46bbc40d022110c1156986b542e93a5ca322de3c4c60cd06d9650d3580e6ae3b9326fb515deda60fa333bbd2ef1752ea5b689394ba02558eff56d106749e5849d999f6787549bfdf01416f3be16ead9778f9e63592fa6754aeb0ed04a6dbdf510b90eef7207c16a35c48e9386b2bbc6c5625a0cf2ea02d97fb7afb3c4d97c3ec71595d2c56db4342e552eb3c874b95feea0eef3bfb20625fbe3590dec9766cad98ee42ad5075191ababc4ce1b21db5079637ff8dfb22b0aee9155a1a4b37ab5b22b751fab0f2dedd465e26728950d693a52395c073ec56639edb3b59b6797668212a96791586d5745fe5f208f8be8a4756868861607b2a8ba9f6790168409d642ca4f8abfc3edaa6993ac8c368294ca96cd9eeac3f1ade104f2256b210df7c55e25702f367db687ffe1702cd720cd10af959ab6f517285336962b651dbb2bbc1f18e6fbae31bc95c2dde0d6a8ae172c1bd91e5f679e6d34a2eb4b5f116f1d5e4ea2b052e2296f63be7de3bc454ae224301cbe971c4343e4f9373261731d2cbadabc4552e17dd6c90e3c8acd6b33656ada7)))
(pk 9 35 0x975b8490e5d568fb64061b1597d34d96f085791fbbbecdde1524066af79c9140721d7caa548edd41c867dab45625c41d367dd9a1472273ffbd590c68ab721c863584eb741af92f3f8de555b2c43b1d75b2135bcff4ddaa74caad0a43519152ead565b22a71375fba0e590dcdf5fcc9b7ab2029fd46eaab4d22ab4569258ca2c872eb6437cd9e18e7e31a09c95d66ded921d242c0b758e8de2437896d1ab2c26ccacbcb655a44a2ef055ab96be1a8ca4807ab3cad4711e66bcd1d393ef854496616430ebcbc7465de2a3fdde13f7d7c244dbc31d26f9b6404eaeb84efb0d12f8e16dfbfe7c7987359b355a3282dd21b65de6f1c79f01d1dcd81cefc04aaa3838da82f7e75b7e7fbcf987f46252ade28c55bc83d7e939bf20ed6accd2387f4e2ba6d13be43498b372a2070efdfd14d239bc8aac9a6311544aeef18cde01e5db53fa8e091977bccc2b5b0991d4ea226c8aad05b31d15c4f3ead7b)))))
(br 127
(pk 8 30 0xf65fce65cbbcd3254e3932ce12cf1efa83982ea6b2aa64934b2a84ef4bb3258796f8a22399f8b7eb1f88b6aa30966d84152ab3cdf09aad320f59a11a0d4710914f24bb77d8ac1f059f612731539023782d46eb909be1b88b4c8a12f7fbb4e869450ed06bb5489bb925958de2bea3c9bcc479553a8d1e73c6f820d4add73666cde0476396ce37a6b3db5412ec43b90ddadb334180848e5beea4511508ff6f70ea32a3c8af8a5002dfd59eab6d3779f6a3652137d2e9245095f)
(br 147
(pk 7 25 0xd6c2e559eb7720cc35b50ae53090cde470741f2e0bbed5a1631bb361763b3c468ccdab59c07b78587c32a5069be2ededd67aadd75687c57a8db4f41d258eeb83d14256f7900ecf0f8699c5aa3b3146de0b73e0f4d164be2d115149598903c1f63bcc2d74ea2678b3639123f04c9368182c3e83b74c21ab33c91dd4ba1373)
(pk 9 38 0x1a81c9d299985c8622130fcbb3c53f2a680cd2ebb79541335539b7adb8c75d87c6a132b2fec20f07405783ef6ab1369d7ee4b2ef16190b6b1c1d0dcb057aa5858133d8fb6bc4e61b0dc16ba2ed9b4c0fb7c370595fc7f6e81e393afe317ed591a83e77ffd1150d46ef694a7b88575b1ee687ba707c9558f626cf2fa5b8ca75129e55664a09ff8f61f7897e8d944a0f4b6f8546ee31ee6b3e5c06079599777a0c692a3e1c6c7bab20b938712c7f5c42a3da6ce55222c628caad7141a3fbcef28575b03ca61b387395c7fcff6660f63bae8ce9bc426ded7f71b3d8e261ec3e272cb73334a9ad6c0c75cb9367b75c06d30585659ca3270ef11b81f97b36f14f7b75d197880d56dd3be5b5b4d71b3d147b058261e9a1b71afecf7886e696380c8ae66e92f669aba154b3d40ae8c26dced55d73947f7b6791406f14b7fba875e43c8d5bc1d599d5744b2db437210b9148e346f7dab42a0785b380feaad04d5a6aa37886f9b2589))))))))
(br 151
(br 127
(br 96
(pk 8 28 0x34e2eaa77d1591ce682c5cd6dbe42139bccdf9e82c5bbe2412ee22d3d2c77cffbc0dd5352a78cf6779bc82d5da4f985e6ff49213d8c729f40e329ef54872a92735469852c0455423e162de35c6cdd8b0ecee8212d6410f8d62456dbf01c6b3d8a955b7ccde2aa11be6d58341f82cf29fb41c77e7e748107dec49a783f0407db0fcab0fd3c8e7962bfc36587f4e095587fed9995fe2b41832ac02ea1bc084bbc3a131aa0d2cef2a399d85533b039f4a79ce9a4fa6779e15733598a857bca7cb58cb8b4de77d127ab3cb15ef04b1f33cc689bffb7e5e1582b589543f975566613fdebbcae791784c8ef3909672c550959815f)
(br 164
(pk 7 27 0x3fcd47cde430d6bf0ec12ee0ed1db4c29218ac537293984f8f8d4198efa7e021663e351d06bee5d520e62f1c5939a3a129247407cbfb0a526dd321198e8e87db6575bd583e845ef3)
(br 108
(pk 6 29 0xd9fabecdf2c72cf95454ce82da5163bf4f429dd0cbf67dc83f4420720f19233e9110c5fcf825ce63ee9ad1d07cce2f7efe659cd3fd661f6f)
(br 135
(pk 0 0 0x0)
(br 89
(pk 7 22 0x29e22cf0ddb5f25f3dc176635338be22cf12f3b8c09f3cd05e1f11b353b9f0ae64cee3e9026686bdee73b834ce34ea9b604cff39e5bc1b8b0acde0b79cb36aa0f489b8d36b54330eee76e4332b08fcd5473fc8e1a75cf2f3ce470234acc8fd05e6f7f967f50a1f06fd55390ed8fd23358765f6745214910ad8a4d58b31)
(br 75
(pk 8 28 0x1ecd0abf5ba5256fdd3fbcee936b398404ca346f131ecd29dfe83a32fe79fe1667b7cf20c43b89ff2fb6d7f6e87e34f27f86a0cf4062fd5203bce2f77dba6fda2f8af7e026f8ddfa179faa6df7a587c17e6ed548bca7058a43ede6734dfe242b0fb6cb1bde4d45f38efe7507ff4a9bedb2fa3fbbe8c890faa42696090b3ee9827de7b888c405cc24c7ef3a0fd010f82d06976e1076dd2737c9e9a5fe67cf19f9f01d2c824dc7cdb379f9fe44ff18af9bfb73fd0c53d27611a72cf2ff4d2fb3)
(pk 8 38 0xbc1a152f1d8e9c560747bd39cc5696538ae0df6cc2b610ae7f2cd7629dbd2e3b0482436e0584f784ff049f152cc697bc28e81cf263b5827cc15d9afd3c1797f3f7e0425203cf83a33e439231a4693e85019b6132403ff10a44b32ffd0a524f76a8690a0f7e59db9f5347f94b7be49ff30d521398bf1891f554d06a7119a294cb2826c7663577ffe49d9125f37c9b80cf2e377c86f96e967b45c77ede37efa2215e55c6996eacc266f79dff6e7c8aede16419bfa413b79e7e0ea23afe02552fedef32bfd0980ddf6e914bf6e7911159be7ae90d36f354e7be7b68d4474b49830d4df94fc5eee29dbc2b12f33997f161f)))))))
(br 121
(br 88
(pk 8 24 0x39c2e56f794dec531c8edbc345fdecbb240fb7f19c6f0c1ccee9920383f8a653543242bc2a3c9f0ed260bfec7b9a49cf02e5932b1065abe4b9c7d8a7dca6f0a1d893fcf51e5d6d8add2f3b0d6eca4f8486ed153d24f9b4fa1a369ab73876f7ec0b8386dca7937c8ede1b05975f73c1f06fe98c31a663c53345892de582912f937a115198375d6db0fa532cf2f0bd06facae6099b85c8f6f19d279cd622b0d9ae993b8e4bc9f3a649ba34675746a5dbe4361333fd1ee5a6b6b3fcc36a36ceab4e4a61f7190c135d10c9cf68329b145586a3ff28f79274969ab483ca5bbdc248368b18c361722266494ce93159e1b212a5d77a6429aebd03e585225e7da211f5f)
(br 76
(br 156
(pk 8 29 0x1147f511741833492dc893769aa5467e73b589249e69ea91c6fbc878e7281f8a628fd94f28306b948891cc9c62c36ac93eecdc2e720bcf0f4fc3fca8f7b8f429921b1147876ceb54238a0b533cd4607ff83a07bc90a7fd88a3320640f4dc0fd50ece42e27a6597e85b9ff44dfcf2389347282d0651eafcfc4f0db55326babc5107bf73cab2127a3132c1a68553754fa1670e23dfc3b1a2f0cd2c5cf479c9ae096ed6d947c749f8a462d33ebc8767fe2845e5067e8b587e9b99665aa1f98a69d561c10576bab6cce790a6487f6e0b0ed8ad5b103d86671f0a5446cff654107b9268baa841c17d0a47f29abe70c51dc98d7fe7df30c4889e1eeb13da481fe8b1452ce8c4e445a633ec33c91d04fca2366d4ea7e530dac5f5d22a470f8b9a82e11dbad)
(br 137
(pk 5 15 0xef1a25d674a622823579c5e1705b8d9e1b)
(br 194
(pk 6 23 0x8fd55f69188f3fdedcb85ce9ab2533f47fbd8326b90d55258f578b6c3c7a0fc336d3c2e243612bfe97b1c0acdb8362fffa72ce9ee3579c15fa458a49549fb1f8ddf6e82cf2e9)
(br 157
(pk 6 27 0x159f36cb4d193391db696c5651b27eba1b0a488a893eb925e1935acc3825525fc8bdba75c712c497426172a8e21b17b7595042c9a0751)
(br 177
(pk 6 26 0x187f35576a337ab5db71fdcf8aa5bc4d6d96d112f8930a1c456ad882259d2fbe5e22b748aa5a3d24d4f7049784ceffec3637cba5f7563936e93ca0ec5478d6685c5da255)
(pk 9 28 0x3d82428e55f112a28c14cbcdef687cd6310521e327da8241532f9b665e89bb425fee404f0f7a3e1ef6c10d9b66272f97184d44bf8e7f9bae3ca16055fb6d9c768aabe7b41c26ea91509651497de9eed37183a135d1d394262a7b1883cca526a1b25689232e94df296188ba6929b6b6eff26ea33556eff785524d937385f2aa42bd28b5824d7cc310b0d9f85313864d171ce03e1ed6c854cd5eff1213565fb1f833ebab5ddf15a32f12b3dd062976323fdbb0c8fea32eac48333e2b1f03a54485dff51bc60cba45d13f30884e28078f8e2db786afca657635bc12dde4798fbaeb747f785e2b5d7f47bf6dba79190c6a5d43c8b21eefa8c6af09bf24b1cb8e37c26070760789e308b1cbb5499377df274f1bcc5482bae4f6839c3ed57b51b0c443dd58a6f9c8ac55e1059192a4562be603b8c1fa78623bff0f61ef236c3f4c6cc1ca01fe55412353c856bac55f0ff5d7577de6eb8a9be1317688c3feaadde1628f9937b6d0d58f95f23897f74f5a8b9578f6ba0f4c97fd))))))
(br 64
(br 156
(pk 8 25 0x27c6dc67b1881be735a3189ecf75990c1495136ab70daccf2c37ec6ba606cc489f51c5991212906a9a7e2e3146adf545e0b9eefa0b949f6c435abfe21068821d2a53d519ecc2af4da7e22cfbfeda899d9880cc69c393e310ec6c3dcfc374449473c8c6dc3f1736afe130937c8e9aa33dc89fe79c8acc93628694e78efd13c9cea7a68a4f68f5645e0b61be84a643f149af98c9d623f416185db579a88f7fdac7b6d11ad1e46a0d85954997b5fcc99f5ce130d53636c2cf67bd89bee3568f9e733c47076361304f9d9f05fbfa58a08d354c4cf1723ca4c53c99e899e82a97b956de77ec5164f6b123f31b73a421351afec561937ceac8857b1e8c5623d0cc69a321f32c51cf23dc93ce7a5547bf7b67e3dc3f172211ad0f)
(br 200
(pk 2 2 0x1e2f4d)
(br 137
(pk 2 2 0x5e1ec7)
(br 157
(pk 6 27 0x7ff4628c9a4f714a3c3abe73ccff608d4fdea52dfb6d10fe86c62d3accdf267548919ae4fb6e7bf7465e6e73eb5552be0797dd7be6b11120be1e24552d8b8633859542ea2092f)
(pk 9 29 0x3f41d53ddd2795888b6a315b90c217a525f92ff0dbe46d1a5e35c162f85d678cf853fe35179ff86a30d885398cfa8d246bd5886fb1f9adc5e7b90db4d564edae1fd56d321d9c21f3395368d3c3feae2924939c21db6b6ff66d33bc2c556519667cf856c34d855b3f2149bf30ec1f0f410b122fd3fe955441b06db62fbd748363e3f04e3d461f8747a56288de9fd239d2f707d9d0b03c7f240f9649618f74c8986416d957e9ac7e33eea9607c783ab1111594f541487978d3a2960b1584d35049194c6b86d4647628bd08fdd119d0b01d1efd90e9ac76d090ad7d9ff47b9799ec29f54c3fab66b1109ff8e4c6147c7ba7c93fbf459c8d9d1e9627d0a1ee7978f458f848bcd426e7c6d985c6c8f7e8f7fd4f77c0f77c7e896f9b9f50c77c7c84a41f0e89341c71263f07f4d36cc219ff1f30a6a086bf7f9f95ffd14b1c7a82423e23febc9f54c79cdc5bd1c53fcd63a28afe6f8d5fe134b5487bc25321246b3e4d4614a0a393e078ec7f60acde127dfe240f6b34c93171323e0fd9a6b15e66b47a5b6bf64f8fc26342e8fc1e796d6a93ef4248eff220d2f7b)))))
(br 220
(br 40
(pk 8 28 0x1b4de1306066d5531bf3a1b24620b937d132f7c4afc31b5bcf4f20b7f8cf9cbcce62b2e80e2463e34821fe320904be69e62e3787c352a0b4b6d01cbbde19edaf6090c919b5bcbb77c6a0d8fbbd46ccef5f0d7226d4d2a8ab75061a0b59b4fa49382990f693b6876de5987db3e79719bdb495f44c6648ca26f2e99d72a6247c99040b6fcf7fbcc7a71ed5f2c45c41599e665e6e32f14c8fd0bc73b4de0bad)
(br 98
(pk 3 2 0x495bc90f)
(br 109
(pk 3 4 0x1c87cdefa1b)
(br 146
(pk 5 14 0x55f260c1ff43e2784a692509f7a46d834fbd6a345bdc6b859d8849ec9ca1b)
(br 42
(pk 6 16 0xd07bbc25343b92655301f49e4b4590cb149963c99d2d64f9061a6f513d876fa7bab4d6cac9d8a17)
(pk 9 27 0x356de9826330d99efdc6d7541d1edb05c16f01c243e345bdbbc6a885c43a48c799822c8e20d03b3ccf2f265632187617238d1637f43459061bfb0435c8b30d52cb3ea2cb3293629f7390d85f931edd3e6345b29cd68e472f959ab42e8326f1ae65fd84c6a8b584f2f079090cf5b4de58e781ef2ef59849ee07e530329a07f3991dd8cf243319bbdc9a578793d878bc5997a587c1efb054424cf099a9333c765bf9c978ccfa38702dbed747834bc67d064b1a58afb1c106bc89e038b355ef23e28b185797b798c0cf84484f432ccb5d27c98930fd1990b81e97756af0d8f96301d5a96f371bbd3425b59ee420e64ceb57a5b561b5b515687627c14f8fa0facdaa7d0665e4295e6a878a304e72bce64d535c735a7d0f906f2efbcd346b8d59e1b239f4bcfa7b67a6bcf2f4b930d13c861b5cc13dbcd3e177dc721f18f669a03bccde7b1a47d689ea2d6938f48254b7acc246f59e7a69a2f28c486c3392cc86070b807378d6e545359e84ca8e3593e58a4dc980e9a7234791a9c91c7c49fd1bc17f94169633e423959f4954b1395d51bbe089368b72659b590c42071e47c37f49a83e8e588d7dc7bad146dead14a597535f46c4aff353))))))
(br 146
(pk 6 17 0xd8ad45d2acbb56632a9bd0a6f68a15379f166fa852b637dfb0947bce48852f10b2c7af2db1e8a8fba4f7)
(br 98
(pk 6 23 0x4926e58dc6fa49ef91de337c87df53777d3467c3b698bf21b5b6d48e1f3fe0c1e8510a2e492b639c6c53cdc534f9b6b891d060f34585c9f0fb79f7147be9)
(br 58
(pk 7 26 0x240f1ab790a9396326e43035f4678643cfa3dc95d2c6f1992bdfe3da6ef08f8a6da0703c7ded35e15b52c91bf65d07f25ff45f20f895c42e0b01deb5349ae1ab1cbc6f1bd6eca1235d263a9f249bcad89b8d727cdec9c8226e6f0d214d53c51945e96f6171ae12d649cf)
(br 180
(pk 4 10 0x1f688761a48c43ed333039ad2c6aef)
(br 232
(pk 9 32 0x92e91e55a62b21653d03ccf8246bab77ccfc87719aa1bb52c41fb44abdaa5321c7c2e4dc29f98a705edc990c3d8685dbd3e9a12748f27be5df6dbc2b790e0f4b516d3d85dc990c7b0781f059649253727cda3be890ef61b392ed5afaf9750ba956c7bae2b21daa54f790c55db3bece966dd11bfe435da32bdaee38efc7e31bb1e7243b3326d862b2eb55b4cf348265a296d52e85d5a678c834f336ecd71b571c56962adb2149b21be4d6a2c974c290e713f01f6f823787dc99cc94d27c480bb93d8e5559472173d879f42e6a27e893723d440cc2d86a696921a7fe6067e4b78e2a94b2143658cba27b68490c1be64ffec24e897c87efa3dca49235aab70bbf64af6f1ed0c4d3d3c936f3a5b6cc2e38b25d0921dfb0590ce227895eabc7c9ba4693887369a2c4f49cbc9a07bdbe86c9f03848ce7e4fd0af98bdb4164fe787bc77c8921a14a141519f8293f5bbf6a236de3eb97caeb3c07091371f1bcf6c9c4fe28bcad84f084d32fceb55449f5fd4639dab78de2e1f26e5d3cca2938d44df1c342e96f62dd2717c10f7ccad995cc2f038c73939a4e17152ecd6b)
(pk 7 24 0x5fcdf6f510d6a86bb58de16155ff3d9b9cc561df1edff5d2825d21ca2da512b4fcded5757d246abdb7cc73df7b2650c3c56bbec743704ccce241ac92378533a32ef8933dd2a3c63dcb0486b3dc643bbe67753d1bfccbc384d6cf6af9cd04af7b829607))))))))))
(br 115
(br 173
(br 164
(pk 8 30 0xd573136d312bfb4eb75ce09b5cdb35c9f0ffcdd74d0255750095316f3c52ff2c0f170a47601a2315cd2ca756186adee3087ea21dfdef19363969ac723c18862f7a1371d4c8613f62e0c64e831f62904861f59907d58a1e4135cc79a5700b987e8e148ec839641ab424756b9845f8c40fe3f0ab6d9d0b83d56617503a67c5facd06f48e519abf95c887e827b84dd4aadb66ee4c9f628477e4717b1d8b1847d5677ca0c74d8a82c3e23a6046b867fced35b657046adb982af9aad8a64ebf81188a95c2504023eea614b39a11083ce6698fa9ec58bc2e33ea9419dcc2227bfa2cef13656b1cdf4730b9852a4da0d8a7b8f5e6429ab5ddec5292c7284ffc23)
(pk 9 30 0x18b3547c7d00b4c0b6c9f6e83d2739c1127a3b4b11f2183faa1ce93b08be2fdfbfc54667abfb2bfcce031f83f7aac3f62f42bf340ebfc5f9a030d9ea65dc1480cd520b9bce8f7ffd0b30a6bf78e10af86ce11c5fe11c322a5dc362947984049f10afe1b63ed4c80d2d1d00d7c230b9f9ac1c6687b36891134bfb4c60eeda83d51484d245fc65554bccc28f510108c2e42239e08808d2f69e1e9ce9ed3afddd436f9628f8f5acbecf2adfb20e7b15deff0dbe4be5483cf8e1dd769a3c1e1dbfe69fba3dfe7e2681671ee5248584d8c9499d322b8b205f28262afa3adadb67bbfce75c1fb4c376668e4375cffc537e36993ff29f35654d37fc640db9bd3f72f9cccf8f3785d5527a7eff672ace373b7e709ea3c2eef7fa4cefdb1e7f37fa0dd733b8dd5dedb1c4930b3fd0723927078076c31cc8ffd19f069fd8a470785d565746595e77533bea69dc6379bfccfdf978917c39aa846a5eba84c5f69a69eeacb759984a3c5f4fe7a4fa6910204cb670448552671cc6d06f73c757af2ca21fdc2975418c4067962a599daa1365ff08c3dff20ef3f46d9ae92fa8e0185804aa657d3c8479ff7ee7fb394f05afe132c231fb3))
(br 180
(br 64
(pk 8 19 0x7f9aba60b672134c36572fa0cb39aacf6ea291f80f6db4f778a5aa534de21dc9daa01b3915118b1cdac76f2c4c7189fff8bc3f5f4929f04639fa136aa448aea90fc37a39a58991c23115d43b6a83a2f0f99d1e0b07ca7afbd6984c1fe93d8f68ff418879ccae3e71c5eda0b37d5a8c8e1224d04847c473dfd10daa42a30dc259d3983b864b2ada13f28be5df5fd35d4f6a3268926b791c96671f67911e88b4c26e7c37666cf78534e6470947baaf81)
(pk 9 29 0xa9cf0fbf6ef074be0335a9acaaf0a68be7335955fb846c9c61312592c0f5ca9573f7411794f0cdb8a58993bdc360bec9e5b0db6570d94cf74236d5ff864e043e33edb58893cfe6b29fad458b9bfd8b9449c3e1dfd055bd3832098915fb55cb34f6de13cb14ab6b0d9240d945f00d5b9904bff664a26d732660999e790b0c5e4707e48aed6a9a1e20d4c6baad25341e4f911e9863f2acb0fe43fac55fb14efc92adfa2c0fc90f30fed330d5d0b6c7eea6e62b9bd8a25d5b035621ca33dc2c7012f98e79091197fb02cebb4f6db133f615562f54cdb6f09ff986571b31cc797de1ee1a5b9f12e0d4cb1690db6d958aff08cfdd5b38e601968309b3d86da22920fb1d9e333c73f24c63cb4310ffdc9a3db6c51eafbaa8b059fe2249b9f6f0d8e795de0614c0222a75fbefa6a4b9f13c9186c23b4ae36e996411e509e060fe38557abeef0e177a6914f6978e12b93baa0d8655912fb3309b5d3c535586dfe12cf2c5b6be0da887d23fbbf))
(br 103
(br 215
(pk 8 23 0x215f0c62f4039d0443ef5cc73473c808fed0322659b6da9a7a2de9fbef62baef630ff44da8728e6da6d8936f5d9e7930dbc61d4859b57cce8ffa1a6265aa47ec336fd398e602f6ca7933b6dbae3748cf3536558beebabf5e658b99a534f4ea52246933e22a21ec7bf773e1b2abc4cee35141db3861f8b9f42f8b1eab98663813d14b78dfba00fd679ac2c226f18b5404cfde2a4488cbf38c3498d30b3f17d1cef733bc8aad8a6b03)
(pk 9 27 0x3ce3770c6353d1901c877aa94793613338dfb66b2f9e4671fe1b1db54f6f00d5c1fe1f98dfe279caf349aaa15dbf74dbc62a5bdba161302687a803e7619ef8a02ecfb6c59e702ca03211bf74beda9a11a39531e79cf30de2f3b74aa1305a32a2ab7336b6fbc1bc834d7b86ea33ed9e58acb9efdc8e73e930c7c3a89a69955dcd7f08d1ef64d0f7ce3cf0c4426f3b6b14fdbc8e2f718851908e52d54642e6721db55a0d862451f38c4ce8355b74027ad522b7f50ce2461bd79f3c23b5ba279b67bf5de3d519a6dc58af0ca4ca2faa977aadccafca245ba2792355e211bf0d8a733f7d54f49e4573d6d3cfa5ec7b1edcde755b8df2dd0eaeec3127bb8caa13cf749e4cf0439ba4862f7b03934039ea27909aa4e78e3d779ece6d63ce25f4f2e971b75debffb3680c75683f3121320c89b47e577b6397ff609e30f604bdd26ddd019e4ce1f05cb))
(br 186
(pk 2 1 0x3cfd7b)
(br 74
(pk 3 2 0xaf631e13)
(br 164
(pk 5 15 0xfd7f3ddfe038bfbd26f6ba534731323c5c8fc70fd342e559562fa95cdabf948462bfd)
(br 161
(pk 0 0 0x0)
(br 68
(pk 5 10 0xcf42ef65399947773fa65a26d5f08d560b)
(br 192
(pk 4 6 0x1b4f2e78e88b1c5fc5)
(br 194
(pk 9 38 0x186837c8be68c654f3f541c2bd52709634f247fb2c41feabcd522f2a3dea48dcedaca24b16579d0775d8bb62693463476cbe1d1d3afcfa8c29d303bb53273dc2e15e55bf0a8d9eb0d065fffc73f3b16304d857aada39519f3f619269a6154b2bfff71243b16a7fd6384c06ef82cd5055255227ce7b954153b7f754559c264553c13b41394b12f0fc0d44478cdbba0dbc804db223ae53e72c754ce36de77782751b8cc4edbfc16a33cb69142e5118ea84663114ebb3bf7090179df416db55eda64d06d51860e18b17aea28bb91c07cecad515b0fffcff0b64e58b6c49c042a83eb88bb67ea78ef042bfb9b62626fcec3f0bd31a644558a1305bebab2b5423df877abcca6b9a4864fb936fc8f8b24a0db45262e2cdb0211934450786930a8c202f5b6d562d0b782631535b2832aeaa957ea7895f0eb890dcbb327177b6a2039530a4d2f54954cec721c26033cbbe0b6ec780271ac59cefbd073b7a674d3f5fc845702e7dd7ae2291c84f716de18a57680c174f0743d7eebfb5426ea470b80b7b6c8a5f0771c1eb38a84c8aa79e61180c522bb5d5aade2f0597c1dff1bcc33f3c82d8bba01ca73e9)
(pk 6 28 0xf3bd071a2ab2a11a090e51ff9a15edd2bb1c0779de154b0c037a30e697c07bf87a1b3494c274fd52118bd57d77dda6fe0e61bc9d44ce3db1de3d4f)))))))))))
(br 103
(br 156
(pk 9 27 0x7d127558a1a7b9e9aa8526112179f4ce50667b886ab2030b9dce5067b9be43fe08f9e88f3de1b2c5b6790b86ebfbaec51142e7a7b47473ed9dc458ab102a3549f8c556588a462421de50050bf7698d4eeca291ef9c69a9354c4f3cd6b3fcdf7eed6da6b89d4f462dd558881655fc373c8ce8aa909bd5adb59e9fde2d323beba754167bf32c5062213393dc6aab653b9ac62d31486c7c42a26dbf775239cb3323284d218cfd8bf39ecf710e50fa0d561b8236c5d52450db2889caacf267597fd066719f51a0ab89b622b8db57a301244fb9eaec708b6ac9ce937c9bbe80ffc8fe3e08ba38f7a6dfee7489d1899e8fe3574a38bb689fdeb6ac59351c3e7ba10fc4f211b03e8f042331fde8d47a3708f5dfba6b8db4ce1282cff39b433feedba51ca58a238c46ab34d3eb4f1db431d6c6b64e6b73fbf601f39a7e6df8faee739e7d79c8845250607ab8611882bfaa5197adbad)
(br 164
(pk 9 27 0xd24dc7d4dca4f70b90ff8763ddacae33e82d3208e5e85dd58e519a41b304e8f9aab31a0575b4174178a0811fa485c9b6d470983f4445fe16768ff57178954d68f29368a5ff8a2f558e4245e291a239755c01d050bd2af57e1d9ad24e5459d55a7f17b4c34c40ed1dff947af3b61486bf11f909a62e2228ea90c1027eeaa17aad36215d2b9e5ff2c1725bc5b57541a7f675fba6ea8bcf71123b6853f594d48c87c13f2949dce417df8aa6fbafd41fab0983bd5d1491fb1218ae83fad9153754ab0962f8853fe09f326899e67e7517fa9649126895c3fd489f6cc8255a88521fd5fa3b93cd6ce853bf0c4fc1f22f0a966a10ffb5b2298b35e532fd1a2c89bfb307cd5a6ab414b7b83f39f36a9e662295584acf68e4fdb083faa96da315984d56318d2acd52c43e313bd1fa279d5c85c84e4c6bcc798f9088a88a5ac59b58f72296d56d39dfbbc0e6740c5df37fe8feab1631b7e6b0ecfac26aa4cfbfe427d17152d51f62c637ec68e7bc617b884ee7e9679edc77308c7adb092e95d958e1a511daadb4235198ee6519f9b608aa763825d0d51a7f423b91ad)
(br 176
(pk 9 27 0x2efd24b9a3a9953c04d59649acc733fe5b6ccf56570d839ae8f99db61b2b80e5d56d8d49b11d9d8b53cf713c352c36ca8ec13fff662c5c9685b47d33a0fcd2db404716daccfc17225f67a6986967ed94bb193cdf5b69fc2eedafecf731a557a64ff86523989b96f71ccbbd717669feab572c60c69ea5fd468ca695d9408ee5d7d4d756d8c404238679d58b89baaceb2accba22caeebb39aaff619cc023b79a8cae1742f4725f588bbe6417300f788b3dd1e3dffcd27f97c9fcbf0595d4a4296b0332208fd2fe199b86961bbfeaad25d7cc93173fdd4eaf504be1a359a18ac532f326d867bb1692d30db29cdb4d39e3ef997cd502ef82dde09d67809761b9360b4676cabdaa91dc8a5b161b2bb389b245d5f43e735433e85fe0ef3cbc73ad)
(br 120
(pk 4 8 0x1c9bec1c0e150c9dce5e6cf)
(br 200
(pk 7 25 0x33d074190cd622ab3eaf915e73ec7f4641885ba506ceef1d75477ff559ac44be7ee6aa84ded95d52e91f02cce4508e287ce1d7f698c586ef353eb54df41bfcce3574bc83e675b4cef390c55ee4cb13f7777ac47f074740672e7d0a55f4f2c77ee924c3b26fabf5344506ba149784642a26d96ad)
(br 180
(pk 9 28 0x797d731f479f52d6ba3c261b56da63e5208167889f4f57cb5f0c5d9a118db325f0d0fa1354bc928e1cf6c868f07cba0a5e76c67ca9d37a13419f5a5d71ecb32bee292d9cd502679784610dcd8a8f0fe191c26d17a84c71ae88f23efa2f6d6783f047fd2851f595193ef5db3dd35cf957d734b14a93497d8b2c4307c454633e8f3ddb6cfa3a6833e86b3808465106df53fb988b151e1fc31e9ee133a42749b812b86c03861a877e089f47c37a48e43778ba0499f91086cb10af8f31e6db3ce6792133809d3cf8c7a8d51e7fc7c931cf28c41ad696421c4fce443042effaf8bfde67a6fcbd1e52cbfd6a5d7375d8ada576d84cdb5f7c8bef71cd859b8f50cd23dc31ab459e7bf487c1f1a69b387e148fb3c26c30ed469a3d5f19c0cdfa188ff8295f0f88a08d9aa18e1baa3d46cf4d116572e8118e525e6aa384661813af52c0868bd098c434b61974fbfe03358690b9f1f9973c77f7ee45eef0b)
(pk 8 31 0x4918629177aa0cfc26fd926c5a0cd1fb2ec8a11be57f47cd78baa64f45d96bea96ded7ff7b9a7f18bc58ec509ed478ba7e7fb38cfd43fdb6990c8e7979ceff47726dd4851ea96d87fcf82cf296e9550caf3fd5839ac551cb9bfc7c018e609aecdda839b4beaa6abfde7fa2a910f5dfe4dbb631ab21fd9042f7bcdc9a9e865d2bad528ba52d1e9953dfb41f1cc738b16437ca3a6b1747f74da4d89be911098462947a32dd569bea963bce794b7541db66b0ff7c228f937fccec59c28ebe51eea319e777112f8af44f2e9351bbe775d1e5d0d8c4ae7a4286d58da9a05623123a59264bd56eaad46ff0d7d6dab42355e5ecf)))))))
(br 82
(br 146
(pk 6 20 0x25bb1948333486c9f519c746bf33909eed3778ef733099dc6738330972830ba7231d7e3db3fa1c2962ae4eef393ee36e8a4621231ea80c23)
(br 92
(pk 2 1 0x48da6bf)
(br 120
(pk 6 17 0x1e9146fad79fa59e2b34a6c5461fa3a4568cd36a61833cfc64dcebbc72a2e63d6d949e7aa3577ea2ba9619d39772a5746fcff327d2d1d156d9edcf89)
(br 164
(pk 7 24 0x733ee3114feab4abb3b4265722ab68974ad6f357c2bbc248fe5d2bfd23fc19aa631bd2304a0e738d3563fcce13ebcdde738c66f3b8c48486ad41e383473f356e28e6398d35356cc23)
(br 76
(pk 7 34 0xd3f5e7657ec6b626162aa5df0646dacea589292a84d064f3a239e398ee469313e8580a6c4e462dab3bf5358a4f896d2c689620b7499f1f54c7dd1c6167a2adadd4d04dcccf9372c42bfa36254126fed9631fcaeceb14f2de699ef468314451bd33d7edb7d05984358f6f399ca5e1ab423)
(pk 9 28 0x67455cfe6daafc85861b6e9646536f56825cd2cfa6fa2118ac98ede73bccc7efe7cf38eb6a0b21dc69b90c1b4f8de7306435448428939c4f55ed957e93ac747b9f77caae9f3246510a6c2a22fca55a1aa96f0e744a3f6cd2cad354d751847b4871e8b37e386bd14f95fa19647c66303d6f3199d949f5686cd76a8466906225064b3e9aef15b24c9bfd41b67c886773a6acc7db343bc292327c43a6e05514d17aca9af0a64c83fedf5c993edb098686ecf1cb355b7988751fa09839e71d04fec33dc89150aecc52f3a8c9b9234775427b20bbb3e7cf2db478a93e8e8e44f78c743f18ef6d82d9f8ef357e1aa90971b7834d279b0a3209720dc724dc98e70b2cd230aa8d631d26c78c3cf8168733f8cf0f791ede4d0a74e8a9870aa5ecb012e6675684d9e439cecae377a0d8611a8d4d44536f0d8c644532ec9b09a8d7f2b9cf349f1c95834dfe713e9b86c636da5e395a82a97536a9785c2d9246c5723364d4e7f37ecc7e3354e6e3cf0a63a598977ed39f390f5bc59666ac90d5254d99526fe91ea6cb23fd9a71d154b708df8a4396644c99b49b44e651b36da3f3c379aab2a9628ab6c9b4b67b9ca3aa1c334496616e30d7bfbfbf))))))
(br 89
(pk 8 31 0xd50eea2b184fceaadbbc160faa82d666f8495aadb084de70d1afd1f46b39f5bcfaa2198b3d572a3088932f8d75556c771317e2fb38331aa24dfe7ab01fd44341a2437b5368d21baa0679c4dbcebef714cc451b99e4a2f7d30c563940db337e24deca55d1019edac5f2f3ced5699bd08a2ee7b01b93779eec76fcbe6f04d445882b73e3a21f77853b112b307f7e443dd8f99c63b2d7e963bb199ebe09b79bf0b07cbedffa3b97c62db4aaccd21155fa3df982cdade033ef79b71dd8cf7f0a62d9f1e28962bef0ac59dfea6e313e92794ab18c4f019454cbf0871f09785378d1ee730edaca4231ac6a0bad)
(br 75
(br 137
(pk 3 2 0x1ecde092f)
(br 123
(pk 8 22 0x1846b1f6390deca2c3f0954623ef9098d709b30632a9371aeccd944dd0b66be55ee98f3447aeb6c2659dae2ed17634dfa3de2c5d2cd3762f69b6de0da8b6bb817e72cdb4e34d0fa9e738fba8bdb0323b89fa0db1659d86c91a8bbe518c5589f3966f26f220077b24614c4bb91edec58563b22c71bc2c359ef9a88f8de2632a5bd7db30eff4fb441fb323f1c1fef3ce1fce8eeb189e3be508e2eaf2884d66960b23b8d8b7c96b89219bc03f9d26214f3bba58491d71599bf6934fa252dfb876ef056f6cd7cd41226cba3e428311f0db0b68d1bc13b4df049536ae9ea3cfa69bdb339dba1537f989347b6c9194d67d8c6f791bd67346fc710e346f0bcf)
(pk 9 24 0x3dd2ece8869b34d7a4d2babf4a648cc7215ade70f733a0ce5eb3dbccf1a17f7bf436acfa188aafa589035f5a6de03bbc567296f38b8176b4b7d67b68966a515f157eea923f304aadf566ba67acde6167b1ab6673bbd065d6eaadc6126f0d45c498d35842bdaaca66f0bf986ca2bed3651f076fa5f36e8e2c056246a1f748bdbbf57d5f9ee0b2467b37974a61777041d9fe8f33bfd7b04f7cf2519a7d6f18cfa6f3ca6b3fceef1dcd2676787614fe8918cc3f8f9b57c863ebbb79addf7798ea8a3f6cd06c5b3a3be9911574f2cd7f55bb32ebbe5173986f2963e1db54b3efdfb8cc79a53c48273cdfed126f36d3199fe7145ecc2efb758696ee2a8dbf4a9b7ce153533fa5de5d2d7b33ca59f47d7c653032eeced167acc6332e9849b7ce79fbcf259e1911957c3eef0692622f6138b73)))
(pk 8 29 0x3a68b6b490c6252dd10eacea245ec705908523e0dbdcda066106253947301848c5ac01a6b9b6b546a0c1a1e9adec25f47d9e2e39aad7cf233e398e643221f08d117909dfaa310a4c63d21b4d7c736b1ef94fa67d061cc063e13378d1f545b4be3577ae14c2ea88b09b0c5e427d73e79116b5c34d634a4ca4f0b08340d373ed1d98cffa7b0ba0c5e03059ee4f9e7167d516708d5a09f1f1a7cc6b4cf7027cddc1fca5304dea9efe66709acd87f4c77da22f0e6d56b42559edf5977e35c1b6b3c3535415fa5651e9da794b3d0f93e43359377787bf6cc6fa5bdd860c754f72f30d08f60c122ac32e955de4f8bcd64326ecbe70f77359d5af8f679d87b42e33e47219b50a3d06962f1eede0cf1610b0a8d6b9))))))))
(br 157
(br 127
(br 156
(br 146
(pk 8 27 0x19f7a2f6c3d2e313488e5a4dc031e2fd62c5b9f0fedceb46348b7a46747cb12d38c5816b692ea846925291ca48bf588e5a546b714efc0ec52db470e84a1ef704a52a623b91646ba3d9d3afd28f5435a5df81fb44bad93e92c5a9ddc5704bbbc48a137c92ccfaa41d47adde9d2eab736dd2b7fa8f62c522299d8b16cb6dff314a36291db6947ff53d73e21d1ea9ab2cd535cffce9bf34a10b7c5433907e2c455bcb9fe458f3fe9cea53d6117add2b1391fe5)
(pk 9 30 0x1ad9c822a5d6eaca61a3f24cda87f2f6db4396da5319b3701aac3f5349076526dab2ee1fd5e0ec7e918e749b686bd03b16bace4a6ef1fb6dad4e2f1141d63b9cf34d957e2abcd6d091c349313a55b1ddf6cbc594e58a49ac5b42613cf81db5b5b07634d58e72d29999a6cab427edee4deb47a5789d78aca92ff6d12b9df84a534cf992716b6b157151984048524c547b71ac965c47cba49efd1e9d66b6219fbd1ef999cb43f0216f487f9b3afa914ca7266d283c33ffeee66c05c21fbea14531d95245976d01d1accdaaa75b91c62fa7b9c824b45bfd770b4a45e16f58f6ac4ee78945eb77fb2a9c8e317590d93af339298da95d6433eef3393cd4c5eb722c4f12cb92eee75fdc5aada578ac532c501538bc85579ee3166e92ca0f390d7580d3f7a2747bb6009fa3fe8f7552e033b765759c86b6f1ce7558771d08eee5fce52bac1b8b0110bdc1d24bade267012d114f457bfb6cb8127a5a776d51ea8ef9b2ddada5b646777588e74be31ce352e4b365eed9b71e09d5d8f4352efa75faf163598b1afafbc719b2f73e2ae93c3a5d9e5b8d2a33955a553b5b65778ec1))
(br 88
(pk 6 20 0x1292672bef32124d25fec57789abe5ecfda0b1cb5924887334b15feb248d0be5f3297018434986bfde6ef47fd)
(br 146
(pk 7 26 0x6abd75aa4bb72322999b3bf7158f78f1281779f79f12dd4b2ab2bcdf78449cbaef93c915a75fb80b14face965db8de2e712bc5c69613358a75b0a4bc069a1ffb62c5dd6fdf549ff99bcc564511668914c8bcf88a9f26e793704ec911665f2031792777a85bd297)
(br 158
(pk 7 19 0x15e0b36efa3f928b5decdf3ed91c5df6eb3d6eca772f12bad572ca79705e83b77bc3775432e366c710182fcdb8f3d264bbbd0c63bbd0404365b65d5adbf10fcc3f3ebb8be3a057eaac5e73f989)
(br 208
(pk 6 24 0x2ab7faa765248d1b8e5e8447679efc3f0229c373dfa1db6c11b7f4f715b290bac047b9ec279cc9f44a46ac18952f057cd193ec9b6daa45682d625d279cb77dba03a5ddec7)
(pk 9 29 0x36c3dfedaefbb908a5943415ab55edfd3d7f9bf2a3095907574a12d5948971595dc5bfec274717d9a4d6ca7c7755c9227d1846170e954ec517eca7ef64fa8e09d7b91d96387daef82743c0f92e72adaab13962a8c56fdd567ee6e7a5bb9b7b44a2aa95bf7c8eaadc234a14360855d8bb853bf4b394cbbe414bad91d3e84e8ebf4351fd33b2ac99df2112b9e8f6d77d2f9f10a25772f39f26853c5ea7ddb7cb6b64547f9e82994984b4ab7ab7a2a07c656299628fc34a6754b708effb9355fcc8515b9f6da0b5896e9baf3ef1dccdc882f73bbdb29a032addf5b4c8ee037264f8aa49a53209daef17db93446af10be6083a6eea509496c8bddd56eb15b390d13d32abddf590b85ab73ed96d77a580d95877e6fc3cb703cbc9f7c94e95260275ad9dd072f4642f12b1232c24d17b9f312dba0b58251ac2ca49228278a39c90aa73f208bd2de3b79b2592d56fa4f914e5df1fc765ca707aac7720e571deb21ad946736034a66f7e6ccc81a0f2f6b2ae592ec4b1217933f7df71bbdf4a76d972181c3d2f22a3ca2c9b07a5db6f9c7))))))
(br 121
(br 156
(br 137
(pk 4 10 0x1621365359b71c0f65f3549ca093ec5)
(br 149
(pk 8 24 0x3a9e83d295d861739497996f526f84d767569176690af7ee7b84dfeeadb467fcb2df3615faaa55906777f1a7509b8d4a726fa3d526907f0d61bd6c462caeb74d0d3870f61bfd579acbfc662d87e21ab3cbc5645e635886bfcfb96fb6785936b648d2e6f88b09b6b71ab6b3615f16e1c7a5d83a2f75e186be2fdcb71ce13af12baed3264e4d26b9de2ff0d91cb3b2213af0e67ed99f8bea788d5b626098fc959333309b7cdbb129)
(br 183
(pk 5 11 0x11349acffa234afbf763bab6c51b7fc278a14b)
(br 123
(pk 8 26 0x947e5187f95621acbec6690fd55b609ec2a27e633497d666caa3f3246db0f239087e421d23c127e357eeb166dd3e13ccf3093f6f8b11f87679a47076c98be955e6fb36fdceefb8ef909bfd8de1499d78c6512b5c0cde6a2df492b8f526f1387cf0e1cc6798d3f30757126edb6d5fe9242198f5c39a63bd8e5328c6c9dad8eefb91f867e73c746d63d25590db3cc9c256266cf0e67bdca1f874cff08f7a91c843f4dcd0cf0199ad7e5bc90331729bbb0dad9f9ce7fe2f68f71287a5b5b26ca6ff3b1edbc25bd192c6cea0fca078b935f525716b60ea5b29dfb7d6316e35333bf476076db0f07546d2156d83bfb910d2ff7a2ba533aeb651ed1a58e97a9b34b8cdf21ec674aa8e93bbd7dcfb9efdc7a54dbe11f0eff666f08a894d5f)
(pk 8 28 0x3dbf8fd8ab100ca32559b4d5c66739280678e15df78425191b556bb170fe13a2e3347b6b546247feecebc2126a09db0d19bd1b3483d1fc3d5f0dac58acf128263caa3fb8d9b33397acb1c8fe938d3662cef22cf298335135a48fd9d6a9aacead726c2bde11f9a59edb0edfb8d5e2c0cd1985c69762aec749f863b53a5eef158a3db661ff25c0fb747f67159ff71aaf674c2d5960f49efdd349f1533b3d9b6daaf4909caf32fa8df4634b5b97934f0ecf2bb558acd984d25dbc52d2e1d)))))
(br 158
(pk 7 26 0x31d0bcf8b41e13dc85dc8dba54e2cbca639fad955e38bbe67f19234b90d1d152d5153d5ba0a3cad5d51dfa7e6798cd56ea3a2cbfc9f1692330e5ce5df01c2e1b17bb8c7efb3771b65ac3f3bf99e62dfcdaa1d9236299cc986ff4d62f657cbbce7751c5cfb164989)
(br 74
(pk 5 20 0x1eb71551b162bf3465f2ee35c85d6a21a3883417d95b97b5504a6ef)
(br 202
(pk 4 6 0x1297c5f5d7515dc9f697)
(br 116
(pk 6 20 0xda3f72e8b5aa674d13327732a510b8a68b36f48eec26da36aadc8f9b825f3bed54d722f80ed5099746a839c84f7bfc19f1ad526e31779dce43c2e41fa49f3)
(pk 9 40 0x2fe9ad5515b19ad4c298cc7143258cfb8d7dd775893e49df24321c4dcdce8b215cf8c67dc6ba0f9e7212894a46bbac2e444a64b3ee4c9a08bc8570d442e799079a96124d797ee520dd6bbb5b2496967db6ff3f04ac37fee9ce42e783b3844a890e35d07799073d7490b5427545fe1b39bc5adadd0cecb9348c128ac57294d0bbc9d45dce4ddd9169cec594efef8c3bbfd3774f70bbac6334ab4e112a8ab73de4e9939971ce977260707e252607529f392ff62c93718e3fb01d2e4f1eb503cc629210b72cd6da1915b2149390ee34b80e8ebe4686abe2cbbc0d387068c6d32b47755b53b85c94367d9b6f3ff0ad7d86169ed18f6dc7ab76903c1ba3226d97c56cf2383a6f9547a239ebeed6dd8d74666ba6ae466db0ea41aaea325dfee252eb48aa54677b185fa97f479d644bf34a7e89a17f75c638948b2f90a73cfb399ab2e1777618159bbaa9751c5e66718c5acdc902d00cccbc57fbc34228f7579d68779aa2ad4f8a740e728e84ed014f56185e3aef3388cbdf312720e7d519bfbf7e309ba5ba3a89257c9cbeb934109d39d599a2d0f51e9225de2feebe953c8ef5a03b3d2fdf))))))
(br 115
(br 129
(br 156
(pk 9 32 0x773d212aa318cd222a8c3c5e2d8239ea58a07b386dfef33baaf7fafec7079a42ca1b74dfa177b15c744fb518b418bd699a486486cfc0bbdce8da7e5279b0905b5fbafea95658b0dde605c3c061b4517cb258a90ea8096bafe2d548a4d2961b8d76c15f9f3f6d0dbbce74be6c1649f4d339ce27bbd8b6d1780b152d9999e560b3642ff79890aab279ec8efbbae2617499d3608a4775520a4dc99fe424d86e2915094b2d1ee2c5ec58f27f63bfc6362d57bcfac59f2e26d17c58e162d2aa4f3a262c38b46662fcd8a8f2a39fc462e8ec87637a710ad12c9471d147169f1476546254b80f163467c6ee6dba60e9651b1754fdc863be4eff9626238d4c95e6c9c7d8a6f52ca4315114b09136afe04b16533bae27d8d5968b6b377d34e09e752ce92fd633ef47f8919f6662af12aed945d6a93ede7fb8f71895425522f27fb1d5355525a3d290f51543f955c6d57ee29960251915fbb6dfe64eeb178a4f3d3a2aa90b53e9b1e3295c55f)
(pk 7 24 0x83b8ddd5fa486eeb8a86df28f6d3ff3f361fecbbe49b1c3f0b33cbc035f11ebe69358fd9e389768c9290c2e93342fcd29a5c6377dd61b3ae5c11591157c5f15ef9ad4df29617178ee2fd955e178899df23192766e8e8d75489e931dcb248ddeda17c12c64925343c2fa2241e7639e5d69d3b83d1d1c495528c99c48bdbaef1f80ec74bfd))
(br 155
(pk 6 19 0x8f1fee3a2bd4969a372ae8804bd044f3a9fb162c8b497deef99ff4e3570ff1c832e5f)
(br 152
(pk 5 18 0x8acd9e9553445f12eba4d6fb1bf68a84cbed517eac67e6f74dd0b7d)
(br 147
(pk 9 32 0x13d48e5d514b2ae0934b48e979262ec90512913e62f6c90e26fbef9788785d9a7137f322b964071fb9a2d7caaf0dcabd941c918b2efa8e783abb8954b6dd296f1efbe66be532b6378aa4d65d8545bdf164554dfd84dd25d4bab0ee279f3ac1c36efc9a5a0f2ea5d584facdfd10a81e1d8d59e5dcd5484ca45d2f5f1378e2fbbfde094b0b1debe06366ad2406832838bf32c71c51d67ee89a25d45d0308b67f62a0b78b4c7de587773ee806172f2af69d45f042fefcd812eaeb8ab284a257dddbf218b2996380c2e960b51779f82334a2be63ac41704078b0c52ef3cc5eba3a512fd8904d42f0f317cc7e0791fd1c6aa92ec54a437e557c6ae62fd19e616240397fbd8b6eb1fe8f37d90b6d8b6387ded9ee573390e79f58bea238dc472ff49f7545f75da72c2f90b6d18a41e97563aafb3683d636f642efae2c5267ab8525f8b2f13afd22cfb172daa441be51566667d87b4cc9c5abe8f65494155e172f6f)
(br 149
(pk 8 26 0x1f3e63f625e2f977e6a64964dba5e2354cb6caa52ef3a8191dda23ab84323d60aaa625f2cdcae961b9ac91a65de03613bf44570b01e2e5ec70266bbcd32f8251baeccdf29916ac552f114a8bbc5ee35f3a98863e337a22c5f803a2f70c5938a6360942d6c5fc50a51da629d1862371159c678f54a644b456fc4375ffcc22d149e95fec9fe0ccd9222d66e63355e6caf8be2345dc1108d1d9387cf14c44c29328c528e3f68c91c5a51e99e5f252bf51e94b14231fd60a4895d8e1fc79628f5f6745e4b3154bac3c00ffc8aa32121889f9939fe2921b89478a63bfd264717895f8b1703c29eb17b17240f1152aadbf718b4b1ef166dd717c16f)
(br 88
(pk 7 38 0x11c2bcaa717cbbc25c995cfb80ef31aeeb13c0fece90ae2c734a652cb15f292ebea98c41e2f0a652ef01d8efa99007e6e7721b8c1988b67dae3134ae242476f17e5339cbabe24d293e6717d155e3b849bc5f0407b78bc62caeb7d92218b9b714d60b)
(br 123
(br 67
(pk 8 20 0x2487b3d051eda8bc5f8a68e29a533bd5712e15b62fd883a7a64e07f4c8fc64fb55c45f75731072208a51fb78bd04efb582e172ddcb8f5a5bbb6dadbc662fc62d355888d28e64ee4df8775893a52b603d9e5f7a19b0f7a4b351209e326b6574dbea090b3181e70e6b066a28f75b6c6b9677ae92c2c8f4d09f89b68f0ffea65e294ef4d7d17a4bae692fb3f6a09732d17c24de8496cd824c9c8be89668941eccdbc77db3c7a82ceb8fbf)
(br 188
(pk 7 23 0x1dfa9e7f2df80e75d9e0e975593fcd622f51e3526c5f22e98923cb58e5195d7f3d0dbac1ef36fc5f22d584c2e93b42a78afd8dfd1da59b17ec9d6d3dc2eb3b5588a451e3c5ee9ac42a6a34de1d54473deb115d6daffb5b115363dc76f0492575099b6d2f)
(pk 9 27 0x20e4c945dc13f4babe51ab6d90bac9185a6f75b1f3c166b02a273e09c68701cdf9ce4477750bbac7e82db6fc1dda0781fc8e425eebeb87b78bfd337e0604acfab2447dc25d7d912b49d7f17a74d19d51c61fdbca8d21d398c0cb7a13f61f74554936593b8ae298978d64ddc72b2dd21c91aa5d58eab920377e584dfd5d0983f33f7599937fb21de273019f755be4879b04bebbee7dbab183dacbbedfde03c5f8f2280cdd222acda8c8445cf6f19d7bf487117be167bc31aa7a84c865d2c7064708fbacf8eecda484be7645a6ef7ed0f4fbb797807ac45b071f8c73a1317b647bb522ae2a32173e29bee7ee0c8efbac7019bbded635bbcae2d497d63a0cb3c5edd1cf9b0bf30eba5ed49b10cfd9d6f5c47baac36bfb3b46eb2ae64d612fee51ae3b6242aebc6690df9d18b6c3c4b04121d1562a2545f5cc8412faba0fc4be8587aae78e757139badb6425d3afaa3c260bcf0ef5f2e88936ccc5d8c8a846ac49df033ee781e5e1ee98335fce1dfe25961aed83c5e697581f9d5c5bc6f3bd750dae799a43fd955956d61f878459e1b7cbbcafcff746f499e60710e65040f2fcdf63)))
(pk 7 26 0x490f214c8bf19ffcff5d65a2513dcd304936d3ec745a496109b7420fdea160320f79340e28c1cd873a1d59042658eef9219543751c727f3ad58f313df26ec8bb2426036e8ffab6c83c8e920325cd984aba37791147360302e5b58094d77c1fbf24e55e5348c66bea35045b6fea29445dd12f8897a45a7fae9ba26ef4b5f))))))))
(br 155
(pk 5 18 0x15f44e6f169e6c8380eab964b9fb64062d6db16efb1cae5f754d)
(br 123
(br 88
(pk 6 21 0x8f3dc3cdf30ae37d36a9688be0673bccc663f7bf12da3ee6f9e9a2e2d6674d2b895c89091d4c69abc35bc2e5d)
(br 169
(pk 7 22 0xd5df678bb2d22c766caaabefb8c2e1db55d6cdb7ec7130d63c7acf839c8df455df6fc8e73a8a7f4987e6fb8d9b7c9ddacc71c4f4df2173b6f2e80e37f7b682c516f19eeecd955d5e11ea3cb1b641ea2e718db42bdf77b7e55f58632fc895fb589)
(pk 9 28 0x115de2adbfcd28b44401b3c0747b7ef3cda6884f196d53a6c45a4b20eaacda6c799e962601a2b787a96acb14b5d2c51c6ffd288ab3df51e5d5f1759d0665db36ef9bdfb9adaa4325348aa9657257a25eb0b89d31bddf115e9be9a5d24c8e279d206175580ecf0f1a63f9616ea15e6ba84c5709cb01eae47e925b0d140f7391e7a933be8f0998f347bd207911dd15aceb6183a4da5a891c7ba67d8455cb4543f7587717110f03117f71628a7bb1c627aeabe0b2e81e2fa5b9b3d562fdd64bb125ae944d6930ad52eaeb77b7e3ba9aac899529d6a977955a7fb9f42c4811e96f47935df01cb46f1371896dfd44db3378552f971bab74b180c2e5323915f71c239e37f7974763b9df1296a27eeeac717e26fd273a691c067b8694cdf9dcc2b8a5a686d86033f06c5dd65591d623b6f38c25266796ed1dc3f5377b69237cb3c2edfb640f58b6ad56f1df9336a730590c4963711846b5a5b74bae366e15ee4c2416ea6115b7c8c6035b1a3a1adacf216ac0498f3d2639f22070df628e298e60f7701c2356ef6fc3ba39b35)))
(pk 9 31 0x1446bab22bea684b1653348a82465b12a8bf27cf77a6adb34b6985bcba11045e9e66ade0d89a20cfd1c594463499fbb6b17340606ac599f7a1b171cb983d22c775b7fdc30c23f21e1ae213338abacf75591e8c37bd01bea6ba58b75aad7c4ae92f08aeb12967a134b957ba3588e6c062f98669f42dd3aa03d46adf4a6614642eda86ed9ee24260b1868cc57c380cdfe6dba1af8889ac05a6a8c3de8cec575ae80794dd7d2ef161af4f530d1ea2db756aaad08c3a296471b7951ede69558bcd5c52125d30d90ee94a38a3bb92efd17f68685a7ee7da61569cd36daf5449568473de9726e6dd22fee8be126ac599b09c330c0c1216572b3e8de122fed3a9885c30a53f258660665e7d8f3af1605f49d644ead2cd8125d9be671bd1528c51e571785c1759336261ed351217d8725eb11fbbec5b8dde2b78b1d8a97059bda64575ad))))))
(br 127
(br 163
(br 88
(pk 8 25 0x2b17e9dd59e0f3c91cff9611928db39bd8111e08da05043e8453391ece56ef96e99d28f6048402be991ab3c07e662aa9ba9a541f0b368834797924b8a9970ae683d8b4e42b70591f2883f4fb33a5a658a2c47df2673edc8a95406cf2f97872f696344519dd59e2a472501b742bcafb52c5fc6db078efdb7e034bcb6dae220cb6fca692cf42c53c846fa37eabd29c8d24886087894a4973c84de27ddd59d54b6d384fa4ffc4afa2955eff3c8463b01e4304a6d6251fea6d7e60e74e5adc8ec521afea729b3d46fa14a100ed9e4235f15656f)
(br 208
(pk 9 37 0x5fc53e9c7b7e961a6ed5a658a3f385b66739178672f77c1a07f2f5b85fcc995fb69fc0e295641653078fd569248c435798cd93a4384ce1962239cdc03a1b7e01415894ff4fa9188b7eab14fefb90bd956e2b2b91cef8dc1f2453b8e3f660ff182b04722f2b9ddbb2d4edfb2b65c64b9fed1f4463c7eab098a4c9be5c6db6c868bce4cf0723c26d605e78e1f3007e955f2724f9e5e6d94c8afba9abe2b8571f479f0ef917f2cefbd0955755249b4d31c9b28f8c8426f1fbe077cc790b4d6720aa4be5dadcf7fa2b853971e638d4971bea697ca48f6db6596fe14f892c7dc76702016aeff1fb59ee4bd55fcf38f6ea8d948e6a9edb91e373fcbb78cb91ebe9ad6e0c0fbd4ba8c274372f80453b6b747b65e2ca9a2621996db1640b30a3f660cef2c3fa50bf439e679508dbc0bb6f570ed57926b714cb17ac5b2ccce69a7a92118ae35a917626d5010df2eccf303886964470b7db4016fdb7b)
(br 220
(br 115
(pk 7 21 0xdb08be7fe42290a74dbc34665f88812a84e585f8a4d34a8e37e2a68ab4b7c3a65e479d91bcaa2bbedfe9aabf12649313c06df9ecf25e1104e5dac2304679fa2131e5f520a59f6db5f65)
(br 169
(pk 8 24 0xea9f00cb08c5227e9d62a3079569459b93db8c0487b241471acbc2a136c95404734f83c16e3251f25d7cdf894053ede4b25011bc69a7f54647079bf2908f032153997d4ea3111fac5f45247078bc6f4b93a264abec6ffb5c524a198565501bf92daa014717df615b9894b1725e4b23eb6359ca117c3e7b66cea477f3f8bfcfea966fc4da17a3f85ede0dd3b04f6036fc29efe8c1bd88cf9cc03f45f2b08f141f3782f4b66920b2285e34a92a5194846cdbc9d54e472f8bc52cde5)
(br 187
(pk 8 27 0x27dd8c8b6bafe27df0ffeb88091e5a8cd31a66cab3c2312bec39ffa6c7b2b078a43ef4e69626f756a808ac234111c69c83f14ff254d158f47d7c772676821a2ac53ed24fffad54c9d8c3e9cc51859630afb77c06da25cf7d1f6e113ebedf8af3455c65e0deae2294fb26d24e6a778b643454a92b08d9b790af593ed524db3d1d21bbe450ddd4394a7cd5b7b75f459f164e67d8acb1ab2be750b1147fcc6d54afe5fa737b548e2f55e5)
(pk 9 30 0x5501c3427048aff074568382dba43258fba8d6ecd5cd6776fde6e33cf3641c590fb69112af872fb1f915076c9cc56df82c1d3b97dc79e7f9f5292e9c7e42cdb787e1f15bfd4ea935bd9adbeaad94e4b3c72f915072e79954a8be7d9cc562a7243b74732ccaf1f62a3c49fd1c45907c0e2ff992e164bb581de34d12d8ade0387e08d6f6077e79b1563b2f91085bcbe7f5907c4acf5715c374b1580cf6df8a6866f06bbe5d8fa48032f54f923662bfd7198b2e6b515e697c134507ca92de4239b1ec37789f62b1488868aac58acda6ae2f9099539e0b0ff9879a94b1c40707c2becf8353e5e4b6f399c8ad4f66dd0af19dc1af62ab58597efccf3cd8df2e23911dce40406efa5c59058efc9a094e962acdb79f8df96406e34d228dff57eb20f8ab747dd4856f6e34b907367336af9bc4547accc51336f980cb38d998aa0cab02017d83a551ac4c4a8447f117cac230acf252ae07cac8e5f39e5019d3))))
(br 76
(pk 8 29 0xfdd590ee14073198a80c047b1ef368f9667f32b896f7562a02f877c95505c6cf0272dc6f966c54065c575b80cd0940a38f679a480b9876f9719fbcdac59e55b1c7ea782e44766dc6557c86eb75580f64f9338f63eebe20534e56b775ca66cbc293d8532c974d158aa8dbaca55c76096244f11ae42b6d4eefb75c6ca5fb40196164b016514b6d7cda226b4977c471f2197d2c162f7d84625c54f74e9fcdabe670129fcca73f2a82c023d95f5fa558ce3f756d2295d1e759acd8f3ba47d3a53feddf2831f0e721daacef88b38c76bf915b56b67b9a4a6ab0f88762834a07c15c4b8ea952067ff6f2c8f538296765b3c1648c3364ea38f2d50fb68fd6e4741ec934a8f3e2ca3be954e7b496d71aaf5bb2be5062bf4236f)
(pk 9 33 0x1c643854fb398accd86e57719cbbe252bb7efcc54753be5073c129cd5d4f9f2e6d2c8ccc7e8533dbf9187334396f4a296ab2a64062b21f98ccfbe43b8c84390cfdf4a1190ee1df864fbe43bf6e382399237ecbe483ba0e79f42b28af5b00cbaf849e6c0d3f9a21ef85f9724afc0c4b562b9be2c9f65e3893f590f2255f66d99b7ed8672bb6c91aaf58b152c2314bcc533f492147b7b2db8b8ed0d4797915595bb649f4937f9f35e4e83b8c594b94c91bcc86f972377c0e36b785205071bf75c6bfa5a3f1c30a6737658d39b156f20f5917d8e6ad97c90e038a90efa181cb4ad56b6ca429966c3549c9b93e214bccdd5a9c6f72e11bcae5f82e337ecdcbb6d6ed6107412ba5c079f718fdbdb24393ef90b1dfda44165bc0ebd753262b21db2b88deae3e08ee8bfbf798dfdf38e9c6fe46acadd076c846690ef9219c63e3f05fd1bc1763e2b3921df5349b7eccf576570b644a1f6d164e47e26fbedfbf33d1d4e03b1d05f22fb3079b7cb15ae211be86aace66fa3bcf84524047c1fe4c4ae4969f39f2f1ae9c7e477b)))))
(br 175
(br 115
(pk 8 30 0x2fe5769b7a52a8aa6db4ce7ac710c554b2e099901bbc1fb31e9ddbc4a227eea24c4453ff83106698662fd4d1c476196cf0de996d295f1e562613dc45bab3d32439223ac496958acb0429a388f258a1dd4ffc7720e5911a72ec5b525a0d35ee4babb3cd62512a3c125af985f659b1556844a12e86d32c6bf1f96c573e22d8b75678c5cb4fe6b7fb3d7d04250cd8a8e9bd6628f4ae599572fd622c52fbacb238fcfbb8825b642ebaac42de37becdb7b26f515de4db1307d7c08544dbec458cfb3de3375012ab6c85feab6519b65bfeac067923b14bc14bad1c6f4ba4b29eeda8bf309dc7ef22f09ac5fff423)
(br 169
(br 208
(pk 7 29 0x1f6ab010d598963a0895eb55955213558a5d6de119592a41c3a438de67150b1e86e0fa514996b20e9ac5602f20adee9d37cfdc83b4ee3bad712ec267a11cb1e9e556099644b37886e5509bf83ec73d0398fde63ed3bc16b5ca745456745b680f2e2ec26a915a5c847e7d8bc1204235f20eb5cce135486f9e3c9a72c375492ed778be84c5423097b)
(pk 9 31 0x17c465cef1628f894bfbf1fbbfbee46c5b7993105bd19017df1f8397f55158e2220d5d6296f3d4647d8777d9231f4a5aeab2b0ad557f0acfcc553913ac04a8527b2cfaefaf890524a35efaa5e27268ccbb75c048c8fb9dc8dbd8b0dcbe389936c9852ae39d5dfb4071ac43de3f564be2b1101c710ddb65c1f4392c6f3f796942625027a37c7f3c38df2e11039191b84bc454237b3918fb1d62954c29580e1321c16c5e782b37b9f36b30acf42570f04978a3acad263d26e70a3d257a7f69b6a292ccad08f4686f1f1b8e65c7eebfcb7f9cb648a058f83af154ba868480e7b66dacff411bc68bc828e37b94909beccaab0facdd6440fb79ed6675cbfd29c2b7d8fb972a755484ddf6d59e79f424de15d39f62f5f3f778aac075988454eeab69deb84d9b67b6b1c432efa22293dba8104b1c85b52eb5c3766d6613012aba833359e888a406927d2b1df544b2c96e41b94be7e148371f095df8ed62203952256fb3095be5c059e59af8be7bea0f95870ede16cdbc8474f))
(br 187
(pk 9 32 0x83bed59559dd352ea9391f6f4df092fb14c2473db365569d5fc7eea14bbd7f2397c26d9c1e0e9f6225f832cecfb133fdeba85e54473f96048a97b15a759b3dba8bf37c7e042375897feea5615ca25ff92fadfbaa455e8b5ff545fdbcbb464bfd99541d55bada75ba77309c83bfa78eb111474c2776d01849f9a6f40796118087fe2ef37d3483cd8def6a92580951d6fa2556560ab45f50fde64b058e50d9b54995e55bc727d6d66dbf93259edb21ab851505acd9b11c2b7e0348c7739bf9260387e447219d97b3c11f5ff00ce5a6dfbb3c8a0e8467eefabf993b04e5f6ef78b369a7b3c4237aa911cfb2a758ad95870efb26c29967a9acdba9ed522a392b428f552d52292df6c21eb79a6fa1603acc96453552cd9ec292a15e7baefcea962a15a58bf684809eddeced28caf965f78be91d522a2281016defb3d5fc236515dc401ebb4da32ff965f6d3d7884c1256faa92a65c13095ffbc2ec4e663adca38952e6f6664754aa994f2d335fee0e9dedf4d1bd2e9a549b9e0959a5cdf9b25bd89657d4faacaced7f02ecce43f134bbbc5534be7a2ed67e215a905417fe9a56549fe56e2fba7)
(br 97
(br 241
(pk 9 29 0x126f0694d62017200a515a689494184c720b8fe033f1be088385bf775c52de0375b6b169483c7f0fe3b8e53d8b35baeb23ed2c551fd1c0716295d6442ab78f86f6b3e8f8e50a087e8e73cb8235182ddc15ef2107847955611d0980f0556cadbcc55b09b91f019798e3ec561b8480e1f4ba78becc96973becc2b551ea17d4d5f037ab67d7d82cee130191c23cf2ad8bc84340797bec1af4a9793da580c2fab2f847711542f42905d7228a471358aa0b228a50a2ade2aa5bad1fc9617b7a15e2fa9a1b8ade1c3ca50bc861ee46fa2b24ce77e13e5506c122a147d9786ef0ae468fe49c747a451f29c2b1f4b15419713e442fcf0a4e6cc0b154b1582b73aaacc55cf1215af852c9d77a32caf759ceda759b3d3cbcc042354954ab012a17f8b54be6a82cac7279fa1cc93780c965efa973d90c041afa8e4b5f08c021afab108df679e6d271f6012b369e1acbc79ca5f77b3b18adaa52cc4d34137b111f9cb4eb3d2ea92ab333d33952f2f10fc86047de6ccaf67954a870e528594232595966be01eb57)
(br 214
(pk 8 28 0x264f6013d95437092f4d02f2d7b2a84a9eeb1a823d82f2d678d494d3789eefd5e3938824f6ee0b59a5c8e0158b1425ce0297233dfb3b3cf74efa9d0ac94e337a2cdd5715fbca7d982996026f84dc9c39125617a1c7df88de72c578a5d668efa3e66c1aef90edd778fc74127599791c7de8b7784a3e56df4169a7b66c96240be7ccf8e8ad263787d2efa4382d34139eb8bacf78b05e1a2901cb475cfb3ce762c8e771505a681b07367b038e45c7cc6ac4f22b08df50651bb9bf3bff84c062383ca40a893b937675ce7b282754fc5304ac4f701acd71758472c88246f14cb1109b3dba09ef29f6617858deee972bfda90679cd8df343fb12cf28aefddec7bfaf125c52545989336ee25fa1305a3a42574e14a5c237d095f)
(br 250
(pk 9 26 0xb320fd6575835e42b7a37e6c396b96036fc73566abb95644231f6219610dbc05b5359b4a24e434ed5248b448940524542319f51bb8df940b4b47129104adfe615fa5f3774bc7472394a7714c12c49f017d2115ae211a0d9525aa6cb90d4bacf7e238574e61426032a9e73cfc42ff5f009f4bf163c854521184e5bd87b1905b746746404aa11848ce1184df6412ade5f1bc2a247c55058af4e827918276473a1ce4c24bed9b30579f057b7cd34e83a97085f6f44dd38fb2a6f8ac7bbaaa1308c1d7ee438a8acfb20e16b3965981c38f9907220d219f672d9117d37c56438aaccfd35b47d89136be33856573cb49a970d017e6df9b0ac7d88a08091d2b29e42312d5bb82b2c260211bdd9d867b5cf5b4540721c24df78b2b3367a5c2a8a9acd85efb08c25f33ec086f7a03a329a022b4bbcbe8fddbc25662537810bdf62b67b3616798aacc237b57)
(pk 9 33 0x1be588a0b6a3f9be925f3d25f7baca777b3aa42df12a9de56ab29fea5c230102d95d629558adf45e972fbc8051c798977c87058ad6bb4eb740705a7e037ee556f4b95056273c12225f9a0937dba38a3faad2e9acf29c880e2fcd83f1205b7894a97fd16151bc5df7cb7b20e0a659e4fdf48ef1151bd540423558d6e4563d9a1fe6ccdc110b2a483c8a8ea3f9ea0cfde5bad35562b12539125cb91d2ab1f4e90741418097896227e4547f5ae8e90edd4163a5c6f0b4d66ce266c0e0ac4a69e52f9e095fb3b0a846094bef159e42b977a2c8385b14df1f0051cdec54bac41af739d95467ab657f8ac06eb539e4f67a5f4b08ee236a94f2c5317f712914bf0642177dedd05c7f0acb9eb4e9195533aa59e2594958456fccc7bcaf10bdf635e6c2303c51a2a537cf2eb2f8157))))
(pk 9 29 0x2a994b16845e9c8bc2f038ff96118ad3546be7b12cb99bcf058f3ab15a5dde5f08d04076b4dafeda9141a72fb7a2d716cbe90e222b97c4955b59e4bc136a5c08464b9592d2ea7b659e4386ae22b7903f245e416f10daf74414a2f3b83d622b01b3dba37dc477970b258af4e79eb25a51484602ded96e80c823456f17d37c787128f8bf4eb137c3571417a4380e79858273c9246b23ca597f13d415f1dbc072fb3d714b99e566808c37574aca994b83c5eb8aaf490d397b27f753c809f6fa213bcbc8a031fc342303ff4d6239e4f5b55711e08ae0483ea359ec2c824d8aff4d6ab67b2f0ac96ae0284571a943cb91bd093e49954243406033832f113b897821a8e755f492b60d47fb887a0b3791cae832f9412cacfba7251149b1d88eb422b3ed4e29a386b283c5e11e2812dad4d5d2888a7f5945e5f07a4ac504a417894dcf019c58711780783663f)))))
(br 135
(pk 0 0 0x0)
(br 155
(br 156
(pk 8 30 0x543755d58b2ec67d9dab29556eba32bfbbc7ea78a4f62ff4e35953c62a955c75bd80e660b754cf85233e3b14fb496abb8ae33e4bd5db8822ae36775cbb4652d52ac9ad7f5baac52a7b33389d6b755abf41b314f62dacbceb6a9af29d6cf55993016662f78b2b55526143fa79ced977cf71d15cc7a9152ed1959936f112bf547ea72a7a8938e9dde14eb2ffc03bfbe79364bc647eeba59ad14b177d05467d985788c2c65de02cad91e969fb956ebcaf35bc435952375c350b02dfe6bc51cd7e548b4a86e00a59acb55448ecc77c8a938a404aab33d82c3706e5a1e5495295f78c7265a73ec375b8930f923e7f8fffdfac04b5e5ab27d95a9ff4633baf9d967a61f1853fd2a7d258b1cbe978c2fb43f9ab4e54acefe75f5cbb1ff661f2fe95463f64edb953957d9b)
(pk 8 25 0x3f2f808aa4570e0fab83e2f95ffc1f02612ace1453661f3879fcaa25a30d65558bf95e2949c07f2bc87b3a70b5d78cfa615deab0d6fdc65e29c5253c3e5eca17aaffc3f1aefb371a1470ea7738be2f016392355e823f5fdc6a7afc739b08a9ddc598112aadc8d219819949c3915fe1aef3b9bee396387788dc1f02fbca9ac17da599929cedde5541b32bab26b51a9dc62a8e86e738b4ee6fcb83f8b0886f9196ea2b92c974eccc9c2f786b172bc930c7aabf258dca92a21d2dac4a04352555e5e3e3977cc91d751659b3f08ef54916492e153c89cfec6f9c22ba5919714f4306b934a5d7f1c9fabf387538becc2f2d7b))
(br 147
(pk 9 25 0xd3b3108e50759a32f1d316be44dc11eddc063e20bac49ec6aab4c95025e255169237c80c7dac19f474b7cb5556eb152201bc736258925e6c1fb337d5c22b33f746454aa7d8b47fe87b8e8a9f87caffaa2f2b8fcabf7a8f61fbcb7b4c8fd566709e98e4bdd473f47b2d7ca09546ab92af2f6cba904f6199f6faf099eccb5d5c47f1c70bdf5b8cc5a6fbbe57cf18f2cdf219ed9b1f908aa8d9eb7971783dd76662233eb15194c19d9add5f87c730462f16c9ace762cee12fabe0a562eb4985a1a72fb133b962ba285ff5462ec5a1a38b71988e13aebd539d46f14b916098e67c14b4b9cedc66fa293f0839e34d2c5a5dc990cc2ab7d2b80ebecbc8a9667c4aee1e34f75df5d473ab874f1f3b465e1457c766c271d0fb1f90aad2cb506dcf11ac278e973aeeefab71cbec7e293c514064970951adc8ea549558b2fa498cf868fc5a2977f3318a53d3624832c062f493f74525e39dddf2587927e8955c4b6e0975d88f85e0769533b07524d6b13e7160bc3baa16db8e508d2c595cbfeaf58b7eb1799f03ddd463ae48f8cf2d4b9144c75c49d72d9e5db169714d145e771fa7d7c13626fafa61347f11fe8f8938e8b4eebf96e7eab7b6f)
(br 149
(pk 7 27 0x19b076de2f96864876c9c390b3de2a33151c9682359b291856e4262ce8276834f1134bb4d6f246f59bffe9a6da54f15f2cdf4549f62a5d24c25ba3913e97d3fa649f67486921ba087c06c518985a656539087dc9b59c4b779e9140775dfbb6406311f666fa2b5fc45da6d2a973bc8a126fb64fa1987641ceb3c2ca7a594f9fcf0dfeccda87057b59cbfa5fc42fcda5)
(br 161
(pk 9 23 0x49730e63e37a97f57779636e5fea0cddef095ca97a130787b6ed61168a099ab547a5709ff885849747185d5042659afb98ead62d412e23e55b39b08aeb89ab92cc35f08169f39cbb7eebf98ef61bba97d269fac24cbf5a9ce6c5588d3d489d4aed3113997dc39d4fdfb8d47ca2c26c66f6d47ee3e2d0758aae37d49dcaa0fbd0ed7f07c22aa7bd56e34bb9c0ecd5bcaadab3387c70393abfef226285abfb1d8b6b78447770d5541d4ff042a4d7c2bfb15fba7fb10f57f55b718ede371bd6fd4b33ad5dd562fdd2e6f915b57d29a6588eb6f6b753e1f146f7531fbdb59b0959f630ebc55308ba6b72ba4d5f9dc57abd561a86a91945ba8b4aae7155de45247c0fabcfe1f7d3ada84bbcb3a9252a90bd1ee6429e39dd1d01846bf493f166839691dc6cdb160f89493bc129)
(pk 8 27 0xfa4a420fd58fdde6be33d1139022a34b561a9d52a18a5de3877a58c9653496235a721157be8fb935924fcca738a24538875aee44bd47ceaae2bfed9b5fc6153b2a3f914c9aafa7e1a898e12d7b29c6edab28a45a7af09573c26e32b94e6a423d27c19bc22d33a9d9b4a53c0e41c71ef79ec72d2c50d4f64ac77c9fed04c72372acb9b43e06411e9c90e077a8fb68fc122d77bc203fc83e70a183eae22afca797b313feaa64ee5562cd612ac4623877bf4d675cbb16cdffc928426035f))))))))
(br 121
(br 163
(br 149
(pk 8 26 0x3ba57d5f494b8579ca3af3679520d741ea94b2b8fa42a1962b8c26f307cd39ea7985ab21a9938d1ea30dbbe2a7978426ead953d6e3e54908acf2292ede2d90dbccaaf3b0eda6135bbd1d76a587f6c1b10d8e6d8f57f351ffa7d3f1f6c586f72a587e762165d5f83626471ea129e2d0fa3c68fa1e7ba8c874c1a0d4a1f1169bea4e4c9fea2616dfa3f110ec8e42133fdc21a4f98c69a9a8db8521f0d10cbc9b302d57e8f00e9f1afb6621c7d8b074ee5f13dc65e4ba4863b3564e50771b65327edff4f1558672fda513d1d79924699eb3474fc5f9b)
(br 129
(br 156
(pk 8 20 0x1aa15176dacf943e657f8b4e5be5719d66db47f1f87956c834d858cbb416ac87e3c35bf97f7f83cff6fbdd2c3d1eb32b87d0720cb03f3d1fc9abb03c1bab7b41f42987f4b63f7c7707fec0cd6f9d1c6cedb5fc2c37d372bdd284db3a3cdbbf85bdf1be6a11838f334793f18edf57137b45707fefe9b62522eb91d06ff4d2b9fe1e3df3a1f599a4577d0b03c16d659e389244d39b9720be8331f8ff175bc1a4816599dace0b37941db369296e496b76d4df78b291636c3ee52445e33348ff3a3f795056ef73e97e7fbc844c9d1e6f9fef2ce948b70bd518edaff67b90f9789b88b3931be19dd5b0f045b5267667cf219845a405dbbdc33e83428d65e0de743bf0476b71160b19f0f905ac2ec8fec7f952bd)
(pk 8 26 0x2911e61fa22345a48cfaeeb777e5c23442e1b390d7a79f78c263e6d864fff6667151486bbe33f1a191c4fc0ffdcdc39f973d0d9c28677407cd96e02e5ddc6b9e14967e1088f966dd37c8ecb2e4f92e545dfa6792258686f66fbb492da71889f77c817ba1db6fdc58cf77f312e372ab6accb3c72cf3c2baa148af08d647f9ff98e7eb173407fbe4dcb8630f86ebf876b766e43b4c866f82d8b09bbf8e9a4ae31179b584adb8e7d1f2f1e9caaf0eca6926b27ceb87cd737c541f69858634a49dd1ce79f50ae7d8b07f8cabc7a352c0764e93713df5cfb166f8342dc659a143e5e65a255eee8ec1))
(br 155
(br 117
(pk 8 28 0x1448f37dced1ed3677855b8d5b6bfe1fdc651aec55e16f1bf648fb10dcc211146ceb307bc5bab1a22f0dcf7fb1853da1ca22efd1f81f8e7a2e3cc2e3151765c5e19dc3f88b1f8d51e2b44e7661caf0aa8a27edbd5de22b874bb77c6a16a8b3840cbf6df34a361158a977cc4f8d10e1440cb7bc25d478de3f2c37d541ade1b86d1e159719cfd2db62b788bd679b1e9a651aca6abf8f78984444be2de2f6e334f365d8de7d5f1d8f40fcd9a9baba3787f6c8f243fb6dbe5df08ba5461fd543e3707cd2bfa0b36961dbfc5e6f1a48d9a1432aac7bcc79b3867ffa2de612cee140f966567bc5df7843771ac4df338bf6c6786ef083accf6d1e83b728950a89ef337add4f393fd667e2fcd9e23273f1a4d33ec43576ad91eacb4d6e355fc5add77cbb30a63b3975b62ae30b)
(pk 8 20 0x349ccd32b51ea83cae17c7b1696bf984327a7d671d5c348371d3246ff17cfce7d4c2b69bb8ee53c69c83e5c6fc59666ab78886e922ce3d5c2fcde5830ec2ccacdfaa6707b2b1696cded935960dbdd7328fa48cf66223276967499d8576c672b3fd06f64187b1744ca77ca83cb32b1b1bc83a317b14d65d059ec67b314c7e31b16c541692a86c0cf2b3b6e7fa0c35e11c437075d737de213412ecd22b2cf365bd16d94851dba3e0caa0781f94a434291b162521b662cc6da414e522613167b2b25caafe5fcf638a49a45483665e65078cf065d0ce3f2e15e554d1f9ec5541d997f1f9588eafd))
(pk 8 27 0x19e67a7db664e55f84c72d69603b373933190d06cc4497784c7daee0d6700e5a08d3e4b163bb168e83afffa06e55b5dd4ce9613e309454bb6ddaed933b8c3395d661bb4e5db6d9fa20f2ee31a960e84c7cda07e5d8b6d86cc9c974a839acf5b36b99c52134caf9b52437cc0399505a67faf83a2547da433d0d9095434d3724be398f6600cea8ef9e4bd6669fe7b970af59987e261da4b4c19f14a0caea3b5c95e6341a2e5af04ff0fa11ac7f2e5184de644228e9e745a61adb0fe57b))))
(br 137
(pk 6 14 0x558e1bb3a43a8b6bbc1489ad747f7b4bb9d846a646ada84c2e1b1536bb78bde86f35753986f9b0f43c371e17a7c8f7567)
(br 149
(pk 9 28 0x7fade3cba43affe13ff6afdc5df53aade58bc0f22cb7e306bbecc0d5b9acaa2d516fb13b1975a4fb8a03c5f9cb7be9759e2d03f8caa4383aef0b1298beb2f8bd6e43a49a5b45fd1bc4356d13068d6d7158a92cc73b1bd6f1bc2c97c63784bac3f3239fc20d65a0bc3de12cb2f06b93da0d920d0ddc622ea8707ade952688de365befe787a97455b33695a08a8de261b9b449de3e598f7bd0e2ffd617f4a40b154f9e1019b786e438bd256bb15b6df4c5c2a3c7cb107fe944c2b856d46a51a33975d56cc4b6eff053f4684b1e5e1ac9153b8943e2278737cd2fd95c2db31ad7629678118f0fa5079a83661148fdfe57a228d76297a359b366aa7d2fcda83dcbc4a32ade128ac1f1e0b15d3791bc636d0dc269214d3f365b9bc55f09a456351597)
(br 155
(br 156
(pk 9 30 0xc34a972c138e883cd22a2978ba86a2bd6147056ba3fa9f1ec595e0e3082b467af1825da9ef0e0a63c1d23a5fcf6565371f0554ea4a1a9309b8f41d9ce3fda5ca22cd99df0c9a5fbed909dc7366b2709cedfb75ace190bce3ca97399247afe7106bfc73b5fcf5a65d82dd737db21b7777dd633f9e6b607e52a9d71eb32ede263bd1eb4994a4f167a4cefd34b8a8bc57ff2d01e1a75956760bff544106696591e1bcd894479670c3613a57e5f8378b0a7e89764670f3ffc4b3b62f29c629e2fbc880fcf6ab1eef2d7bf9a4bb14dd7412ec36ccebd571e38a997c48fea47b38f41eae7938b264d2cc2a5d3e2ba0d16b0f63c8f23dea4677dfbcb651ec923dbe4b37dec7fbbd07d5250e91e45c63e12bfeccaec5bacc3ac8c44f6c8bdc6eb9e3f41b6f873ba24a5d951e83ae3651f1ced459c2f78cb5f)
(pk 9 27 0x2b984af3855fc560b9378518fe93e431f83f1d0dd9b67859f7be8f4b513588853f1e889b91359c24fbfce4345e3e8b493df18985e8f50a24c3a0d8d57e6b1f54c88bb447c1b2c927d4386944daa1ed728a4ca275b54345ef53601fc281f82efc7947ab360dbf97435964f9f50d9e223f31d9845dc15d12b8695aa0e22efb8c545ac5a3a1b9de5c03fac6a73b1f788abab141f359dfd696941f4332a7c1f12c12f1dd8b2bbf6ef722563ff85a29985243f94e4e1336eeeb9a453ff53c6355f44ca28cee2a0fdb819e992bde2a64dc622fd291019db8d456d317e2a0a81e2baa3e29113930f58d3e20b68e520f8b1c88bbe3c2be14a24a2a29bf924bfe8774a28e52a6b7fa5bc5d56663b9493f3f6ef62d197f9be6b5990ce4ebe3cb8e7251ced06cc57ea252b77afe72f0a8f20a7c738b66c7e35ec2985ff4fb4f1fa5c97eb99c35ffecce762cee2ae35f))
(pk 8 30 0x1485234657bd443f9ef58a7b1fd27d460ea48962c827f995f5b551daf674f0bbfaee573b1acd7c3b194b161a5d9dcbe2a2af7dae57da23d54bec59dd7ff091e163d788dcb5f8d9b084a5fe19db3adabc4e723a7e4f905cb2bd8beef32bdb8c4c36f84bbfbd47d291717be151ba9a813f4f40ef847bca94ac29bdb7174374918595e82c55df1a8f5ecdeb79706852de4a1e3bde8bf2e6509b371b36cec5)))))
(br 135
(pk 6 17 0x12cf695f5c65d38ebf31644b3ab34e0c6746fd326cc2ae4741ff8bb6223d125b39c79b19cbc7b24ffdb)
(br 147
(br 156
(pk 8 20 0x973dbeb4ebc4b5d08872bde6f099eefbc2f4d3b34c5f5cbfed058f59c9b3ae3709edb2f148198be52671ee7847cce5e6d9f9e24b8a788fcceefc96bf3c55295e1facc2c54866ab8269bf64db17ae34aadb16da825f8a2ab0b97fc40b1f7796419e76447be6c703cfd047a3e2a9055f2867b850f9f0e84570799d5275d36bfb690f2624fb6490b94db55f936832c7a3d0f2902f5441c76d01be8d4632fc3)
(br 152
(pk 8 22 0x2269336d622e0c53773bf578167e11afcf71247c470d9e6a82c54ce57824b3490b36f169d6197622caa36119e6b6cb33dd2595543f3d80d4f4d67888b96bd5be9bf0f893bf709a499f0c9b2d74d03855583a1df5c7b8b03a5415b5cbac351bc5f426dd657bc267da34663f1aeb85422aed83bdae42c58fbcec1d2ab6d4f23aacc59133a0cb1aa0ef5c7e474d51bdd100e47128fbee28d5d339bc51fc1e69da32ec8e4aac9e85ff5cd1983f2cfaaa6b1563c2603afa576de15f)
(pk 9 31 0x59d129eb3db62a4bf74799fbe3e0f9c5f23d8e8eeeff98f605ca77ffb1dd4f47bf6a3ba75fa8eb952db07bd83b6b99de74607e0c8e4999d2505568eb49473cfdab83f8b0039179efe697ceb92ecc5d5f26f53395f6883b50767a8c8651f5cd85f2e928e2fdc6add01d25d4cedb47532cfda544d10ae886cc83860f756da3bb4daf67d9780b267efd9b16573ee3ef955e7714dad34b3fdb697c2e21ab17f74fdb6b9f6fd8b55e8390ceeab6e9c47b1d1efcc9e07753410bcd3ded7268e93649acf12c8f746cf1ee65667e3c2511f62a6a0e28bdfb3723b931afad98d686dd475e6771f8fdcb756dcd97cda3f2fd199b2e952cc3e5ec5818837b1aaf3b96ea0e86e7739a3ed70b96ba8d668f4a4bc32cce7e11d5afcc4d9759c55b962917a8c45bc344efbec4748ef613339f94497aa53fcec59aaf3e3193ef0b16773083af30dde85e5db0c557dcd2a5b66775c221fed719f3091dbf39d9cbda177aab875fa8a5076ad99462f385df474d3042e0e9dc5ac586f9e5fc70d566415d0f955b67b1f83fe8671f4b7c904f6034955e1755a3addefb3cae15faf30b)))
(br 171
(pk 4 8 0x5158be4161f66db58b15)
(br 164
(pk 5 14 0x3e7a3f54b6d9992bccdbfa4b5562845bdaaca2f)
(br 149
(pk 7 28 0x25d8ef90387c5a70b46643837f3b67947fd462547b34932742997b58b336ee07ca66183c37bf0a64d988ffec58b60e10746ccf28f726ff23bc2478bb6d99b68a4a257be4be31e4b38357336550ebccb361b162af92ce651d2ab8cefb20d32ad903a8c8e5d7f8fc5201fae33e42f3a2c767945566986b30b289c6957c12e9f6706b10755f85c84aaff2f)
(br 101
(pk 0 0 0x0)
(br 158
(pk 7 23 0x20c2f2d7f65780f2ea947b170d564b25a3c365a4f8df0603aac530417f925c6e4bb09b679075e22a67337430ba6556734a53d7454a5a3c94c24380e1ff9e19ccbaab57178d4123a957e17c9348df7fc324a1986c234a51a84dba1b90ef3559751e73cf20abf6b1df01b3f0cde976fc7e35b3)
(br 146
(pk 2 1 0x5d3d)
(br 116
(pk 5 17 0x59b2b69953eff37f9eafcdfe2c631bd6696ff7b9b78c5d032115fe5c53b945af0d9b)
(br 91
(pk 5 16 0x1ac8631a69dce747fd2c5342da8daff8ba0a486df70c527aa3)
(br 161
(pk 8 28 0x97175e70c638f85df2a978f7c29caf07ec40b8f83f62f0bd0c7470a58ed8f649638b2e83f0c536b8f7e31ee6c8ff30d83a1e806d6afdc986ca786926962d9ca21bda4186e0907322199f140f7fa109b31d2e8a8e8a525e6acb8d04e379878a6363d6709e195fa8819fe97171b5ee6cfc6766f4c73ab18e358f8790318cf3bff62d9b5b33ad24be2c1b35c108f9e18a4ff33a08a4379b28cc8d3b5560ea5)
(pk 9 27 0x2bcb8b1ff298b59d338fdb42b34859e6d0f24a6aa8918fc0c1ef4462d5b1757e77222c5ee7e69845b371dd4d1edafb8b6b6674fd28464b1cbf8ae8f6dab67b04d508e2e0cc5a106a546c0bbd32748745043642c50f0ceaa38cdb6f433eaef086760cc1705dedc4f3ca25c9d0fd099d8323de41fe3bdc3e65fbfede1f8cb9e1fa547aaf25c7c2e2110e567406abc6307b17444b9549cc5fd6ab7f263d19caf2ef31f90b5e181f019cd34a91ef44068300cff83eae8293865c76987aa75c6efb66a31717a2ae31eed21599cc6f66f6d5235074a4ff398a90f34d5c571cf27479f3b5884c560c1fb79672e03ff2ccde2a1b9cc0694a3e63fc22d04fc67d9d156f169cf681e6f1feab141f1bc31ea69ac54bb3987fb4ae839b0747b952b162b6c36f31f59bfdb7e83eced21e87c63c37c9665aab62c772a94c7eca42f15492b3de179936fda6ee83a35157d6d5d)))))))))))))))))),
(br 145
(br 164
(br 114
(br 116
(pk 8 23 0x17eafb53f90e99717229964dbd741845dfccbd6b3b188277d8d6309c3c499cf6c601cdd35965e7de04ea673fec534d2c673a19b23005b669b76473646eb3f62e7edc273824fa622ce1cd6c508d3f87f78f4ef41f4d0c9c85c234d7529bee25b3bdf89fcdaae7a69657592e9bbdd75fc62b3b093df93708d943d846512bc15d72abd1199defdb6cefda6f9752f4c63fe17e022e2063c95d69fcda47f79955c9f2145fe18c609a638b7e29dfcb8ffacec9d98cd04620f6c89f2149bb7e317f93bdaeead)
(br 151
(pk 8 38 0xe60e1afe14e753db40f21d30dcf7150af5da0c2346427756d1166b165fb432388bf29b64c387dc08f70c999a64cd5d5a138dba7e15c9b69fcf92636bbe3a92a7a9d1d6adae1337218e43fd31ea1ab43cd38648648cc4748bb3b24ec8c2fc2bcac7a5d47bc56e77abf5c17ea7b9731b3b42fc4eef5696a778050d75ab7efb926a79cc5615eeb94f9329e573853f9269f23a0e7de99a8d86e4d32d40f7a49d2458edc4cc9f5bb4d258473fb1cb48a607e5cdc3f73ab608e76fcc23141ad7329eb6455860270916293716a864590b5f0a6194d0d3262859be298c5630b5eba3cda1ead77)
(pk 9 25 0x7a545df8827455699554452d8f462c30d1f9a85c2d5b5525da09dc86eb4d169c2058f08d6eae38a32d96e98539cc2a4d3cb5f7e2d8e4271a2edd162d472a2c77b71cc0bfe16c5c0d72a60b7fb7f8b53a41e3dfda1972179a1c2e4b216a1a0237e3a05727ba4116a87194856ba3b246add24ed214a62d47ea30bb9c395dc7835b42bd04ee5d5aebf9e9500f7fc1c83d3c45fec35d68f028b526aec738ba18824f9cc74074d16bd756f5034d9d34316a5d0b7e22ed5ce65300c11260ed0bf6904f7f2fe6a3c4a77f4c9cdd7165b5dc412db6b6c2df496eba8f2dc3a41ffc2da665708c22a33a62708a05cce7d1e07a1aced05d73f0578bbb26b6b80a576fab65809c1e22d5a825aebb725c663eef4ba0b1aadc235704fd715d5493184944af4534c09746a4da32f100b9a0afe11cbef)))
(br 98
(br 117
(br 210
(pk 8 24 0xb68621cb229cc776f96b8ad876c994e6e44784fe2a77ee0e9a43775b3b7f0b697676d8c1bd19bb9bcb83761da64af464a76937cee050139b7e457a1dc35e84eadea0ff747372ae39196ce71fa3c939dc4d65d52d6e472b9d22d1a29dae2adb9ce9cedd2760926e0e1ce3f2e14de86e12020f42853ab6394dd18e7c9b7dcfcdd27c47a996fac5d9ce5a964078151d0969bd387218247dc7dd408e75d826dc4296d9d568b8caeeff0d21cca5fbf71165d5a17e77023f00a5c7b86e5da5a5cd7bf6eb4c63276175655a1ffb11e47c1d6e2b0bd388741fa95c5acd0ab6e961c25c8e4e29704fec51672853374edba1ce7e1aabdba9f0a67321c9d85d4584a4eeb01c13b3768873a5590dcae139fb8fd38acbb23d1c5483451cb9fd)
(br 234
(pk 8 22 0x8ae1cad0f3996b828ab6c2db7c453875683a9726c6a37f6efe0f8133a0fd1d0d5acae910cd4fa2db7cb72b67315827a769cfe228aa9e8c7a2edfe7aad1af5749d40907385140a979b7f37c1d78b746a1b915522b6d9ffd2051517eeb9940aad37c5ad39ad4e7da28e9c72651b814abf8739cfc396ace8fb5916cfbe761a0529e5c61dce1e4ffb67509cfb4e22c0a17430169c797f2b5be998ec76b8a73fb649385ce76d1f89)
(pk 9 24 0x21c5a81461d55ca9cfa55fe5c2f516a0529cfd2d05bf4f9b273ed187ce9f45ca77ed4d4625caefb8f4b6737ec7fb08fbd3fd0ac187e042de18fb87dfab9df87e2e6e8b6a65c9cd2175490e05da2ecea1e4dab4e6756d4503f333ad89f87962a4b7509c096763700e74ffc3ec76b87bd56eff4b82f4e384aac42db3b2c2da6c0a4650fe13ab74fd96c9f17ed315a662762db748c81699cdb3e15fa3bd9d8eefb6227cb50289d8b81ed35b9b32cae2b439fc7fb9298fd05e16d0acae4337c9b02a72729d548b6fb9ce24a714dfe15c1c864293b1ecbbee3c3b74dda702a7f2d8fb8a750dce0d4b9876fda68cab229d3c8e050949c41d4d2e1ee6e1e9fc5fa9e73c106827729f29e2fdfe612ff4e2fe87572fe8514ef6ad8c35216fc3f4531ce838e76148bba30b196fce44289bfb4f29c1425b2ee4ba583d331f4d1459ea695d8711993ef0aa718cd64d4eff616e3ad9f08bfb0516a391f1e1cee8610cc3b941d9d270a6f8abee97168b5028c634a35b91d4eead9f18c5a814d647a76429be49e0935b2e714e34d64ed34fb8b83ac7c55eab8b69fda661387548f5be151391c231aba410dc387a295226efffb9cc61cafb7f46c9ddc8151dda07)))
(br 115
(pk 7 19 0x11c83a724bbbac7caeddba8b50939d4c53731e925dcae96472764f8b52c8efb201d325cf4c3dd8e1e9ce76cc11d74f9424d3e433f337218b50f8539fbd6573b4c1e2e20c14245a9458fcc21f95b3ba5dba028bed11cbb675d7519e8050d2eb8b767b89c23)
(pk 9 32 0x578260c123f39ca3e8daeec25c87c12e162e1995fd4d6dd017c372e1d3f8f5d50734bdc12040bb6e1a38f7ce879a75ddd69708d2d5a1386ec78eefa5d47aa7066edbe31ff85d3fb3a7b89d9f586eb675b56edd2bfb939c0a0d02ed78cd3fa08f5f5ee54cb9d4b5187770f3fc1a1e0ea321f474df479dc49bb0d0dd2e7b9a97f13827028b6fd86eb8f99ce7727d38cdd678559970295c0716a6b7616fa4dd9fa3de8f74161814e6692b987596f8fa3e2d507759e6241359478df3fd906e0dfcc2751918b50740715e68e1fa91e6ac0cbf76eca8559d758b45a84e8f0280ed96ecdf0975bf85afdd52975fdd2ce8b2dd1e1f64dfdb955b4e3b8f41f01fc6b98773940a09cfb959d971f906ce80ff97fc2483771d6fbbfd9d4be1994cbf47eff61e06479b975b74c3ab4fa271f9354c72f716ada84986eef0a7f1d8cbd7a46d2b0ef960dce9db60267473fead08c043d8b461d69c7b7f07ac7adfeceae29fc138d30e3f2ec8a327e903d8461c1fbb08c04eead6fd0c029986dc3cdd469fc5f8a90c56ad08d049f3b84eeb0dd3)))
(br 186
(br 232
(pk 8 24 0xfa01a784eff1dd0cc28147d82774b628169d6462da760b04f77d1f5ef5a594ec6641d67c27266ff55e433b93c2fdf9870d69fc6bc0c88782120c8e0e4ed8a4cd6462db9310aee49d4c1ad0e27aaf26edfbbc6bc1c434ed9b19032276939dcfaa7a7c2f0530efb9244b4ec4edacfaeed96e84f172c642a192f4130e1e70853f583cdf4b3ec90b979848eef096ecf72662762716dffd724a8b4b8051582dd2210205eec2dcb895a403d7abc0f6fb285d0c8d)
(br 133
(pk 5 14 0xe4bf8285b6eaca054f09c6a278049b2b83c2725cba524dfeb7)
(br 89
(pk 5 21 0x474fba765ea36ec236535814ee27bfc4db9a4c854c8b27fb94b9f6dcef17)
(br 102
(pk 8 26 0x75027a90f4872d82957f5a13ae192b2faebff085cf788658734bff3510a0e5c3987b6ad31a91c9f418469fc276120edd9c8117273ad5261e4dcd2708149f838fbf5d2e07ee8e69e6f8c29391d4e55ec39bf3934927779be9727c9e39b2313f0ca51579cb6a22d284fee7a95d2d64612d6d093e53c190cc2dd8466ef4e64f0ba84e15e4a473082b74f3f809d733947a4c92655e61cfb91c9e9479d5ee6722afdf89c974394f49c18cb68403f42192766ea718eafeb1f456d36d407b19b5726913cc2ddb0e4b2cc8c1ba0af5de7bbae9db56ec8ed3210928b4bc11f717)
(pk 9 29 0x1e63c38a74f073b914230560aeb5fe9da6777ae94b09f24a7eae4d3e4c723cc234384b744f497a39efabc1cd3f7db18736ee9d2dfe6a27f2f021052aaf399747bff9c3908bd25c8e72b76a6c611879dea7db846617c100db967d4d8de61780f4a17bce9dbb08cd3b7ef55e4f3ee774ec08e0a4c77d3b4c821e7dde649ac63905e872780ed95396324d0c4a3bfcc6221fac654393cae92798490ce52cb64958cfdc15ada62e057dbb5b3ddbb08ce64aff59d9262fd3e211852809fb96c6aff3ad75d247973bc7784feb2553c5ee56e7708dac4e0bd0c962f4a42b7436ec2e872760ba4cad481924e0515e5d0c8e2b636c93e41cb2920e4d2ebf7a5216ed94e64ec5924cb88ba497e7084f15e7753f7e0083dadbc29fce120656e61432fe5e758330752ea97575c9ff5b239d63d5497c103c4eddbfceb4e0087a9c17a9ed775eb0e1e0cfe2dbff3a1287a9d845754f99d68202caff2fc2e69d3a9d8d76dd71564ae6f85d32019fc83f7883ac5646f3b18d597a2dd25e6fa66fe3aa1a9cba2d95dfedd91cc20eeb60127a5d2687057b4ce4e6f309d52ff3b8bf4f8047a4f8bf439164fd)))))
(br 58
(pk 7 29 0x199f782b67cc3be846647fd3bd1d015adee91d4da762ea99068500969de2cf81d67d1d2efd17e77bd3ea1114baa73df094eef0153a6ea98496e7ad33bb768301ec67868c4fbc34ffd88774667dd3fbc50711ddbb30c96eea11809d753bdeb11456691d4fef130a122d2c6759a0b7eecaa4fbba712f8213892343d8a4cc5b7f90cd617)
(br 86
(pk 7 27 0x3d8405ea6baa53f4fee951b0dbb08d2e3fc8b0789f4ead1ac4e4b92b7fd61e8b9593434badd8461da8c95ead4bb4c568e07fd1bb755684a49f6a4cc2e044cd5cc21169fc4e39d311e9cdfb4583664a7763fa7e2b4236ad76e5384ed34fe4d5892bc3cbc172fc41e5cb7e677)
(br 115
(pk 7 23 0x748163a966151ba8c4842329e0c04fa03d66ebc74c7d73bb88afd9dce7013eea6eb9fb2d82656b7f83c5b3654e9258804bdd2d3173994f34125aa3a0fc5c146b1d8054eb89a48e1da3ab3b2518dd24f27f4f937ae2d9dd5784eda977df3)
(br 127
(pk 7 25 0x37cbc2fb1758fbb7e85952e3930e22db561c67d6295320d96696ec1b4e49d2423653f376692c5ce994e56212d8d32f51845f5b6b9b8e497e86fd2b90af0116df59456cc9c9f34b762af1b4e4713dcc72ee538bc77e608cbf)
(br 234
(pk 8 28 0x16fab76fa2e9add25694dbbb5db4bdbf10b99fbff85c37642fa73f37854969b902b933f017675f7abfc17c0c815fb016180eeb1b63a994975815fb01d08e6998b66b20b68972ad178785e16c5f3f9b5f40a7717f986d09f320fd4640735bac5b72057ec830797bd56d382f821d67f834e11ab42e087fbe6dafd84b74fc174cc3fabcfa120535b373b8bffc76538ca5ee7cbb0116aad1ff9814ee8f55e54d3eec5f9ccc22b2a9762dba8b56065d60515b3bbfd1f1d079877264cdce07fb43fdd977c51916c5abacb19e7d56c6709f49efd9ac5a053b9b4bce772734ad239086e53aa46a924cd3fbc4bb228086e7f2e0b8d5b5f4d2774748eddab45f8a12f4fe7cc2b140a038d)
(br 133
(pk 7 30 0x15ff707a55aebfb6d43fa320b8f3c380bca2bde10dc6aabc8e4d6d1aab4fd81c593cc5b56abf510f4a585483de9a93bb10687fcd92556f5c6d4ba7dd8aeb23ab45bf337e845c4d82eb7f8ecca560bb98e6ad2fdcb93007a4e9a6dd53f9f9955d5a2fc5b1589)
(br 103
(pk 8 32 0x2eceaaf7591cc21da4a7f43224d903835c2e961aabd074e02eb1b561518c3a3bac199d39d17161675d6963630fd630063a5716da6052065b3e58d3419bad3b4b8c3e6e1a944ab8516d86074956897cfabc2a976306c79d257ab53ee9918757ddfb41efe19399d9e64a9b27f5720e70ad32affa7480cb3ccb18d74fefa9d9d649f80eeb426d36b3a968337fd4955a973ae4a1718b0d0692f4dfa4b0d5afa9d9f80ee62b50bc2b10199265d67520d3e57f85c1c9fccb1885d6af4d1db9178991ae42ea3f39a6858fbc0266ef535f70493c5c172d5ba1dfbf4a9fc278c72b67c84fb8465e0b96c3f778be4827897bc236ca7f2f6998524e62332c63f16dcfe613e08f5e22da325da091404af2ead6b05e2ecdd5a977d4743714253dd861180b15acc39cead6ebebbb93)
(pk 9 24 0x675d64a6120f9ba5baba4bb39c5aab40456a1377f586eb2c4a72ab8516c0a83619b668f586532ed5adb22acefac94dafb1e4d4fec39483970d71d6d37a7fb4f2976657320d0f98d4ee74b28d4bb6d914af2ead6b109f6081720a60ff945c49e2980e5d375749cecaf5482caef14d75caeb0c77628ce99fdd658f0cab7bb17fa627fca25ef1529fc2a661a8ca3eb6502377f63a2bf872b82c8a7a963b817578a69860e0846ad34c41c75b4e9465bad6c376769cf5bb23d4ea6538bfef827deba7f42251e81fd4d5a77ff34d5a9bbf2f1de0a16df71a47bfc2ea9754b86a10693e27b0c8322e9dd7519bb2bfd1958629e0d09767dd372693ea3a5d2e3be61b5cbea102ad08c1b5f377b9a7377f55a41e985c236e96a799085c8a1aad75ccbfe9611e1c28394b1161afb4e4185c24ca355a1b81fc171db0e3cffa305c0f9846466329246b15f46275c16355af06477fd39d32c05a6e62386bfc53b90d04e9a6beb6d2e3d4611a5024fa836ed860219fd30d75dc9bf7d591927298c661d322fe6c206a7c85b556bea585c95473fb933f)))))))))))
(br 116
(br 194
(pk 7 32 0x364aa4ba9b2673e415e812f7c305e23ddd30c92a9d30ad88c604de82b752624dcf8185c2d5f2dfa482e9a2e4f693404f44aa51e4d55ee7752dc63621bb6cbb37e0b931a7fb619284edb5ba766d2d04db19fb2c9e7a243bcc06e941cbed7b754cd78582d67fa24dafe305f7e43)
(br 200
(pk 6 25 0x7796e13af8761f29ff4853a60ca0e9339c5903b0af5f215d723a1edddaa74ec5adf8be5941ce66460ab7faf3889a69afed75d4e13a996fe712606076be24f5efa83bee2780e4355e6b)
(br 163
(pk 7 26 0x2c48af094e26050bbf720fa9d5a4cebe69a0ce2db01619a694f15fdb71d5482c1dcfda4f4dfea7da9941dc993b5fc6c82d9d84ee6b33b73ea6b5e118f0f6e0f7f85c063b2f81c3d41345ae24dd87b7747cbf775db2bf92976db54ed2d16486abcd61f)
(br 158
(pk 7 27 0x104025304e17fa61503057f7c9519f98272eebc03eec03a5813c12fc1ed792ca682fb8f457906542a27f9cd3b107e9db5838d6a09c13809142eddd3db5490395a90d263cd3b00edd95abc2edb5e0bde8f0b29241f15b1b7657474931201fbf2517fa7af4c9f733b6c548ab709d4e4dc459269253a56ada88cfbc4f09e7c0457a3f0553de026fa3c71475e7ba19c9e3b)
(br 86
(pk 5 22 0x5d35b6a575fceea29916bf63f7539ad90bf992635ed8a7e71c481973e1d8151d)
(br 74
(pk 7 26 0x9b920b9bb08ead985257f7a5d2a7ce319be464093c3b0dcfdf506e547527f93f99a7c8c56a46605792bc2eca7be692db58a985b0c8f4545979d56c230145c466eed90c9dfc042bcdf0b99c0a557894e8b5b2accd030a0afd8c6db0127bd1529d6fdb29a7173e34d969e1bc1)
(br 157
(pk 7 25 0x105e17abfa59beebbf72aa3d7c7102738a8dfbadc2734050c856a77af5b8090e13a27a0955b231f51f2adeabf81c00f7daead2d17d9c00a6c27a61c5ea9c272a6bc8a13a9ad9755b86c62d0a967cfbb919be96f2716ba8efcc77ebc277505c03271515fcdf72649904144f5b95aa19dd17ea4276beaaf)
(br 210
(pk 6 22 0x1cf8762afbcfcc8c3dd7cd09b3237a7729d109da6be5b33565527459afe466bd0e0ef646ef5f4f16a0e4d1c7745f6ebaea739dfbea05)
(br 188
(pk 6 19 0x5fb271e077f9e97c2fd554e2fdb83c75cabf655dd96ba1c4db76ba26c4c7ace51f50eeabe130f776aaf)
(br 171
(pk 3 5 0x4179debf695df407)
(br 50
(pk 6 16 0xbfef7f83cee0f8272fd06b759dbfc834e7707f6320beeef53c3ee7db21b8f7c6083cdb738f776771c67f1064fffb827dc715b19dc854999dbf)
(br 90
(pk 9 28 0x61e984dfbf790e58b0dfb84c150704d1e779def44825ce09bef7aba0276d7ef27ca80c8a9229cbcecd3df19174f0bd1556fec5db704d80cbd1360ad922aa7e9b4f125dae7afd9ce2eebe9e09832745b91a327ee0a83be874092aa32b97c2356984123bf6cb41c4e2cbe99f026f425dca794fefccc0149e261909bec602a0caa70a32eb9be5d83af4c984cc28b22d50721ce204d4e8fef039b25bcb1a71909adde8e2fa7741c072f8bfdb24924b72ee9f79be3e6d809e29253d95e772a709be64c033f893a2de4e1f1c4870f08f897ede8dbcfb9c49ebc5a97d065c8d077d530032c3737c8a7a8c827ae419777939196159987e3afa4397c277bdd737dfb846ad6ed6bbeaa45f2a8c95a8e2f09dd0c87d7497af16a0740e83817e48f193db29d6c974d6a3d156ca3db6be028afd21d0c8480a43b3354a0efa5d738e253c7cb417ef77412ed7aca47169f66fadc0767)
(pk 8 38 0x54ec54d23b217939360cca6835137c77afefdd76674939da7545f20af0a2d40540d3bef6cfb6d2506a2935f1def5259b8ab6cef49a1c32a7613afd3c92ee26cbf83bef22be5d77af0a2d7e83ff64877a5d512992ac8c5a8aebe0c80262baf75d6e4501e7d3939aff277850ecad7bd265fddca2ce173bfefecd7a144edc83b00af526fa5a6fce26fd8cc00baf498c4a6be2f95a4a63366e617d29a9d6e02170efbc198c66485397dcf271af09bc256b4f49d4822b5ef0afaecce73929f716be5fb893fd6daa54e8a743b1b185a91e0bc9834a0e646035f7264aa929d517d3ee591e8b6190eb5ef7c8b4f9db73e070149e156fe2cee84ed)))))))))))))
(br 158
(pk 7 25 0x248fb5ee31a035ba9cd6e4c867dceee7df272ef66e7b2c0dd26ef3e3509ebdbf1eb92af1f2af920fa3a032799e2784e0e8fe3c15e3f67cb89701f9b7e27b59bb7dc678d39823e75ee7375e6730fa0a4bb8418d75b2929ceef82393f4715297416eccad8c9d9f71f9cec3098eed6efa7050874f1b20814fbbe4a6b633b9cee7cd624f314dad1d66e72cf3b9f717)
(br 174
(br 176
(pk 7 30 0x45d42309c8ea756adc115cb581389fcde8c6958609facb8ba2ca7499808d7678953b30ffb20fe4e7c5c8ab66805eddd631029330108c1e427337f64d27b8d2e480bb2539e8d1e7b74199c236d9e96eeebe1b053222af938b64852d0c97c3704962b8e99f322ff78b21f)
(br 132
(pk 8 28 0x53bd04e552e022e8b3babde957f50145cc38c405ef017cc596d8555c8e347ab3e15c6a5f3cec7341aef039d2138180be70ec7fbec071659ed909c59df9c270dd94bb5c7a9be0eba74051ee40b35e838d3f5c838f9d203c6010d8ca82e23e672d75e9c1d37ce5c69a0f9e8dc8a1379cbb2e3b87c86c394e154aae4bed912699e0b6e015eba81526f384dad8f74eaa443da9ee229eb0a7f17fd622e9a48057b4e218f05dd5c66d6dd94061ea30160c7b2e73137ceb1757188b13846539ee2aea02f1847d23d74ed8542eeb4bbce139d3fe4b8a9748aeb8b2d97fbd7508c8af88f07f7bf7098b59b8468379bab6dd27497c233d6e911b)
(br 102
(pk 7 27 0x8e3a075d22b8ebd25b92195c8eeaff3aa64ae8a2d78396bebc6e59f3a5af32659f21f9ab414a727e5cfb9948827f49c7414a74d7c32f34b9de05470307a0aad15bce2af0a0ec1de69729d2d1ced93884b838f5cab414a61773e927d9be1b3ee23bf045af05e30423ecaf3ba775fe1721a9ce16fcfbb9f396bcb2038615390c060a57cf25c06a73eee7c8672cf117f85d87)
(br 104
(pk 4 7 0x4d6cbfd578890a9c4f)
(br 72
(pk 8 37 0x3ad7fabcc848eb2372635d9bbc295a9c21db75f28217f39873ced8cee6bc0a3d2f34eb79bd05e9cfdc91cedfab59e15e977ca496935d3c6db2ba5a3a1f2dc32c197e9e6b7e1bb6c436ea0c8ae923a3caf864d02118371f679bd37dbbd5f2ad2b87c970ff1a5b6d29fee6651704e254b95d2de7b737c2e1183f94e6062f80fac176bee1c569c9cd6a53ab8ab43726670b8dd202dd7c9e90de7af0711dfcee90aebc05e7343e6f95d9e432d1069b6ed7c92230de965de99)
(pk 9 39 0x2280933785fdaddd6d9490dd6c673a3e0e708754a056ecf1584e5573ef0b07133e935e3727658ff6d9385248876756b212381bbd09c6261c86cf61bad6e83a7075d7f9cce30e27fdb0c6211a0c854e8f5f08405ac949e11822f8878f17044e71145cbb5f4b86e4308953d47808185f226bc0bcd4e72824cfe6695d1d0fb6d2c59007edc06cb0647507154fe4cd4e4fa51872b24f5a6cb9cc2ef39113dd2ea70be5c99fbd7ee9077c97fbc7c90cad49db372a984ae421f4927d9504e7be6404b09d71b4eb268a7d9cee7d6ba3a864bb21c2fc1dc7b3affd82eafbf1c65f75fd8c4ae2fde15e7b632c65b9dc8462969d8d74cbe5ba47046fd8084e0f75915f28e9f208d6f9baf9359fd46b4320ee71891c13253ce9b6ee90dce99607b987bd728bb67171155c23c60604e4bb72b9ccebe7258135fd6314192d6eca2e58ff642470ee48e93d3bc93ee9c493b88b9c7c109af2eceb530a2d0fbd3eed9f31c5467dc1c8641c8826ae6b521cb1b8d32e5046bc8a2b7a15f9d4e73dead05))))))
(br 182
(br 132
(pk 9 32 0x23a5c151e7aeb258e99c62db22a68075716bae9723934a91fa615eec4f8d9dc97a22c8dd82e781f6f04dd81b75c6171d74e85de2671d2e467a7055497fe31ea286c3896a16a2d7e9058f2b91c07a4bd3c2aa1371d13fca34eba3a87ed8a79a542ba61f609d3a3abfbd1cc2e4386a3a1b6c9762d4df5ffa91c09954ce41bed266d11f654e94daa4ffdb24bb9d3a607012c4bf8289ce92c8f4942e37e9c041ef0e787a0503b7602d9479758a67548b25a3fd8655010d2e915c639b8c8a2bcdc54e21b16a172b93e2c91f7425caff33975b72e44479166806c737a7fe89be6ed4ef42e33ab91c5be61e89b2d0197552616dbcc931dbaea36ed0613ba8842e0516aa455fb79a9c4f41f483b9753c2bc6abcca556ed45fe6715ac5c697549bb2ad319dcc2aba47ed9d3d4ea8eeb09c89b6eab732bd15821b5f0df2530b6c8a3dedce659f2080f94ddb2755e1add176ebadd0926396ec4e677ad309fe08d9c84e6ed399cb7c56d88a9544a887cc758effce46d917076060217d0a8bc26713c3b399260379bfd6ea797ef)
(br 196
(br 84
(pk 8 26 0x3a4ae2bbce7da8fa84c8e29def5915b6377af731ecb698270241118329fbcd3079881a73432970118bce456db4d2d3e7e96f3ad762a7f13b9f6d5d27b89f836d857a6d783c0718bacc29a84222e09dde8222eb0ec1e99213774e479e8b81eef3d15a0d157c398bb764344a73f71ac56d4c2db7267312745c615eec24050647329848ee3748b94fd7863d0578b4ddf4ebc248e026fddbb708d46b93b09339174a19474117adaa19097874c87ecf4c857d3c05c677a23b8b89acf7a82770901e9c32ebc4514ce4751657ad777f9c4fb708a071afca1fd39aff38c42544e2d37585cad5de27b9)
(br 52
(pk 8 29 0x2dc03699eeeb3ee5f56d12213908a36e13b19b2ac405de56b96ec9b903259f01809c4ae96b1619d6aef0f7bd7c5a4b19bbb9457de17a6dfee3ba64acb761f4807d4453b0037adb499dec8c5881ecf9defb9cf9dc72e657755681c993f1cab4723934e8a76e3389f7169e73f27cae09af8272b26e68be477bda75e71595c5a3bf556d5faf07ae979dfe57037533a647faf215be789e391a0be1fd1b747993849f72664202ea729d89ead0d17)
(br 44
(pk 7 21 0x4ccf95199db6276447f4462991e7033ceefaf35fbaf4d79dc3b13d57bceeb0204d7db513c5a1267ef1ef052f6e471331a72ad0065ba0c8ae20f1fa8d32ebd78e408691c4ea707a6156e6e72b118ebcb7c37783a6d72ee655b0535bac30ec7e5f276234f9435eef4ecc6673030d39ff)
(br 36
(pk 8 19 0x360cca0e9d46db22b0c0427399324734b8d46ea13a0809c806ee3b47427538d2769a1d9dc1a45620d026d9ef797f174a0dddab4991334ed5ae36ec8e02e4c93a2539dc3761e474ec9f53911dd452ef3a58efbb75b0c05de994984a8c03e355f6e33baadc04c3c6b447df57a3d8e807c296e0f572dfce7484e584662e3c383dc696ddba5e75f057e1ab48eab46ebc771bb069c8e4cc4ae406130b97d862ec4e2bcd3c514224715bce5f5180e07f5baa9e89b65f01c07bc4cf76ad8f)
(br 28
(pk 7 25 0x11b700edd55e229462111332f792c076f44999cd94ef5f07b3ab2326ec9d3918c44c24f876abcf93f17e6ab75e03cfb80a7f79c62e4c2a71f759f55e12e4d5a27b759e3f2fa10ef831d319aaf7ed0c8e2038c62fce67dc4f111a38d86be38ba9cc999280b2a9c8e1272e4c4ec880e1aad17)
(br 20
(pk 7 23 0x393035117c38eeb67d347e4285cff4faafd79af345a0c05af826331c436301ef7a29fd4ead9920a7c4a3b4d79dc985dfe3f7212c9f8eb5e61385e4ee8cc5a9ad4ad6644ffcbf6dd4323887ca7e640e72346bc26b156adc9f1ed174bb8691)
(pk 9 32 0x8cccb4e4cde709d2e8655a229ae608767318b0cadff00799539d2eead4a3f5b8ef4a42029ab71fbfdc9d124dba08ecfa09df3c77d15f1def97ae92152dfeca9d86763d038bfcfae2612e1526ea217740c56d049f0ecfb9fb3767107bb8f6688aaf536339d79af16ebfa68ac8574819dcb7d783f42adc363cae35f0fce20390c915d5e76bce947718acf75c52cd2616526e2b644d781568b9044136cad2fbcaaeaf939bfdaf7ed2ee98e8f4e28659ee4c2edd3ee2234961ddeebc97f2ad718ac4bd25bb0d5af9f39f2036197ddee62ddddde6bc455ae3a22784b930f0134993b418c52f74063184b936cfb0c7e5f7789ffe13c695a84996e84b0db3e5f71bbd5b4e03d7c959e7326642ff3dd715398463726993eeca02e301c35af568b8a244be42d793ea726d06683504785e80dfbcf01cf9e90ee7147407338c6db4b27f5e117dcd7f7a69af4ca190d8dc9afec809dbb74b28277a01c4f03042ea756cc98cc8520a7d35e77f868fc45cc19)))))))
(br 68
(pk 7 32 0x5f14e1b825f698c56e418309e2e0317e580e0df37c8b5a782e3b5bbce7a1da0a3c96270ced460f27c8403b8afad8de145f2c94e90ef316a03b6f5e4acdc21d7d14b8b4d78ba7a864715385c56eb4775d27277)
(br 192
(pk 7 33 0x7c8b7a2ca1385f96fe7692dc67651832be34a9d5c4c3af31986c61d85f09c5907b2cc8c364a53a7ee4cdf0d13e49a3af48a03266a339af94c8e3d82b7548372c56cc384c9404276ed44519234f76b7215fcfb09d7c075e9714f0468f547e5c99cd3c17649eb8ade84c8a2671d4b9f87f521512dd92615c147ab50033dd79cc745a94eed8067a070ad68b3715dd)
(br 169
(pk 5 13 0xa8910c1049116a43bfc95f2e7cee03b5e2d)
(br 204
(pk 7 30 0x1fe0ff37ca3e8bd69bc2a09763d1ba5e68aca3e71774e2aad0af195c0fce2019a22fc372ba9d1e826b578516bce2b15709d30c806b72c95a801a89110c91774bcd1df5e4f95a8b25a91f9edda586b93)
(br 188
(pk 9 28 0x310bf8ac4d780fe1365c275f909d3c26ac3010dcae6bfcc934e0b56bc0320278721de156f509c275c6755f13159fbb2c79e10dd55a62a8e7e54f7ec8730b0c05d778b4dd56eebbe43770e13aa3079747090e3c7aefb30c2bc1ffeaa0344aead3aea7a9f763ad1057fc95d14a72d089de19085874956a752edd7f3155f2a77895855eaa2b75689bd4b81705df651c3f15180b8df21bb765d9bb0dde8ac7d89bcc15ef39ea2f48274e10bb0f17747a9547a373f6268647b9404a31395c8e17fbb15a5cff6ed95c6d791ce1e93a57ce95109bad6e170ddbb4bb3a1396a3ed9574a2871ec7a9d9c34d1594042bdf2dd9f65de95fcae554d84cdafa30d85ca2d215e8bd1ef543211476510a088f03ebdc8d3fe7f81bd1bc596dc27447e5d7af944aeabc93112fbac326f32ed7c51e9bac36ada23ddcebc8e5534c07765ba3d7f23ff805fb8048fc9f23bd14a698b99d10adc2f457f922dc0507af1f83a5d7c91caa22177fb2b76bf86c0d36011572bde2a28c8d9d7fbcec261b43883af116ec0638b933b9a56e27539a60ddd70bdb88f7edfbb8c87a2f9ea56a725534a191e1d7cf73a56f4e673a65c277d95)
(pk 6 13 0x1621af3549d77add993699bb96772386edc2e723d5f1e86e78739c0fefde9cfddf6542d4be0643be5af))))))))
(br 114
(pk 0 0 0x0)
(br 169
(pk 6 20 0x55ba3ce6ca839a5d6316197c92e4934492ee04485efec998ac555aef0d1720889ca5122f8d82224235bbe55aa3fe037d)
(br 204
(pk 8 25 0xc0c9865d0dde655195ea0e3c77050a9749d955c61b9bfd27a948771b6a1b8d4aa2b2bd12fe0504064715dd22b2665d238ab2bea2804af2cc31327f92440b3f41e6b27c06f48e3377ae327cd22700c8e56454b099853203d630feaa4ba2a452384c99b4c0602341ae620de89b0ae0fa2617f815e8f0e55d6031f68e2bd39139bedb957a109383079f7758c30f15babde64f)
(br 220
(pk 9 29 0x14fd42e0556ab23522bcd461b69bfc956e2abb8095c9b7c84353785f279b92a8c58692822797cca561747cd54bbc118a677ff057e1bac94fdbaeaa5646f34a72c9114dac39dbbac94841e697c987823f694aaeb0275e3a2788a4556c2bc2394552b591ac5a642711fb79cd75dbb1af88b28e89e82e43f39ef28ac57c223e228888b34efeba9da6ad288fbfccaf4317208367f3204396ad9ee833871ab774e3415dfcae4dbcc2e327349a711dd54278ad7c55cf1dd251fc9b4167ab44f012fa8b9c15e82e775b81445cfbe4fb929265324c74863f0da649305ff2c1c4b71ee79333961c43e7fb0d9ad044f2f88e39f0dd8962e69d6e5f29c8933699e7a22139026508e98b834c724417a835680bb802f3fd9454ce5e1478844e654cc4f35a50893335a8de16ecbe8fff2a25f406e9)
(br 186
(pk 8 37 0x7908ac925ce3967a720d11a9cde915a6e301239862b8737771927956231a71e99e889e4eca71134f5855ee5ebcd15a6ef1dcaab118c1099454e8419f3ad6cf7788d5de6141a3c44969da61322a08d32af91c82ef3b8d72aaa5fb9d16df88cb042eb7211772fb8d2d469d064834729544e667020a1cc5a0273a8bd115d1adb14ba72a97849b39c8a477790a0e511c0bae5472969984a2aab8ac542b6f9a4377a02e312a284ce661c428e9627015a74635fc146a4d9ccfb8f751a1c9dbac4f18a88d7a73090cd65163d55e6b1886b93260def08ae98732950984515c6015e8d57f479ac8645266ef2139af91c8397fe7d2f81808d17a0a2b6f2e1775)
(pk 9 35 0x30e7e115e622b986dc694889e3135a0894adcfbe544f393d51e5f0b9e622ad3ee82464564f00c878c99156a9d59193cf359e27325e15cf822c38b8cea74f378a9be45a37e327b39e5369b330dd6baa804d6ee3ce8a6cf886e0ea9caa2d864564b5e4e64d1fdf2dd9f6bf96bf5228ab9e5fcaaeb90ab7c4e21573d443872205510dc2bfc438f508f59087e05263979ca664e3241b653231199dc61f0d578c43b7ca48d9d6b70da3255823fc73862d6ed5969be490ff62922ab0da6b747a8a4a99bf678122016b7382e4a756b30ead2a8b49f342fea79242b741fdafbd05b81222b00eec8a139d70bb2847fcd63175b7e11f384e4202f4ccde772512fda620ccf41a5221777fd945bb1b0374951349086c07f704f39ac9e8f16fe75f2a5c41c5ea0caf4efdd52f113de634515f1cf4d4e13846a3015bab2821bde1bb5f43238b3d5a7716bd1ec19905c1b4eea0f2b906b2b73ec9b78477eee324115b917c89cead7f9bf7767c7424fedac34e64a46482857f253f43235b9c35eeedc73fe232c59)))))))))))
(br 133
(br 156
(br 151
(pk 9 35 0x21b689e82b8984d23123f0decd78d33b3a4751bc478946c5136136938edaf6e51907bc40c79a509b505f4db447fdf29a32d4b0d7f117cbc535b69c4236fdb3c6f87224c7dc686c2be0ccfdabfd9d86845f8ce6ab15fc371b71c16e381fce43ba7ca6da7b17a40b63d36ebbf6e30b86b3c3737ccec70d83de29a262a5ede4e7cf6ef47f6d078f6aef94d6799de224ca796788b69a40d5a35eaeca2fc9a72ce271be43443912137379f1c367222d781fc3b3092bc9b80c9bb518ad706c3ca726e03bf8349e433488b0120ab80be75c46fe744d0373cab04c26923d37da0b093d8835ff3c22d55bafd8f69b8136f9cdae2a120cf7f101b068f79dada120f28c4f60d35110ec060f4736a22ffc2182270840d133c5c21da3e1de75554a641b8a3175ceb9089018aa448e317ce991b078aa6d420bff03584e41ea76eb2bae7c3b7c1ba275dec022ee66bde7a873690273499386bf6313dd950647d8affb75ea337c862109bdaf0bf65720e7ebdc99ef386ebf8c406b135bcc451f34832c5cde75c462daa8d8b4e650c554e6a37ec45fe4313d354ef66d53e19346fed3508b5e9936a07443efaf173c95)
(br 163
(br 117
(pk 9 26 0x638df9a63a10b42d9c056e3913ae4ec56b6795fc0e814b88a0bcedabfa8b7cccd9c9705a86f1c2ea49b5932952d716889be055657f6eaac780bdd564548f9a3718ef247c1cb19d34d4a72ec06434b0109ca70b6b6790dfe472bf9bea73586d04447c9a1b3cb4984d6cc9d8f3dd4e6b34b7e720df296ec24d02010188bfc36b705e6647d48835fc37964da7f09044fd42fe966fb75356e178fc726ffab21f7b1bea75113e168d1f7f88a5cce05db01d8f09c45fe3996151b81d790d81794c3a720d4f6e6ef532a3fadf3cd205b3d9cc27987d959ef930a9c374653a5c377539d84e675b80edaa4428f4186ed78e42dfe13bd819b2a091fcb5c171ea97202b707746396b10a364996faf23c0cc209da472db1b8370759e6f869bb2ff64b4bb6d9e030de8b8f1d5c0e8225b2c97ba7f8b5ec1bc60513e0535e5bbca4e1b739c7e7088c77b0afd7bcffb176c353e79fb0d9a5b)
(br 152
(pk 7 22 0x399f81f0b0981fc9d9a47b730daaec343f1e0508c78fff00ed876222ba9f0c17f076e7f9ff4744479ee5fa720e8b5a1013d95cd26726e2d05b8dbadb17e4984e73214353fbcea3045b910d03)
(br 187
(pk 7 25 0xbf1baf238d82f70ecd65769bc665f5c4f09efaf0b667c3735eb897e6bc6c5f6986c89afc3ca05db96ec7031ee5c7684fce36b9a334cce78713d4e6f91c5c6f8b66717e046751d11be15ecece75ec55ba886c37fc2fcc7b89ca8c8e27)
(pk 9 31 0xb8887a99d5951adc2b45861adb5382cb71716cdf3c8d6d06930689f49a19ee0efcc2aebe097cc7472e25a67819843390ebe7f3cb0c3cebcc2c3caa320c6c446bd276e01a221329940ebcf2a31151b3b1cc1a04c2ac97613a8cbfe734cdf157f99ecef388a58b8f7837ee4dd9d11634e6dab0c0773d99f854661912b85d714b4d2f82cc2a2791e6dc2a5a7b6da3e9cfc0de3c736fbce0e95c025b6d9e4d334d54738301adde75c44e2a3097c2769ed05e8c8e6bf28d7f9c4f0d1b04ffe79d969f141a368c39ff2e79ee17e2717e3ccbe719c86b5cdf09de78fe1bf94697f478b622c5fb8db55511e8fe733dd76f60b34e5ebc6fb09e546471ff9e05b6a2ecb535b5c654e7b6c3e2d8136cca05e996a5b3c8f2fc6faa8e7056702604031fcbbf3853da9a4699ee34d25aa8afb4831fc3e2bbd98fb62aff139e754b6d06c223e0c2fc7815345b416d022fe8d0835b3bf705876eadb3da3f2b3a1779caa610ce83ca1779dee398d3cd3b9))))
(br 157
(br 147
(pk 8 27 0x37cd7bf65b4781e347d9138f28bb08bb5c2762b6a6147f4a16dcecaa411f88b4ab239b8a0e9d0f62a8cf77ca32a969a129bac62ca22ef0c71d7ce3679a59c72828e3929b288b7e2c91cd78d7308d10fb5d9877123a8db80c3707b8d7c833cf79b1dad84e5505b4142eb878bb6668f3dd04a639b17ae7872aaf81e6a0318722313aedc07afd120b6a352ab1419889cdd68e03cabc62aebf291e97a8236e1a420381768d7ed17)
(pk 9 31 0x5f36c7a0bec0671e535ef723934a87bebd8a4734b989e22c7598f9407e347bc4bba75c443758d87339d7aff5329899484b19ade6c726c1d6fca65f188bbd796c2dc300656b22ee888437eb8096d73169a68847ac9b478d42091eafb3ad1c8594733ecc5eb718d944fb3135e5b06f876ead04dbe51154786a9e5c09d111fd1e356d188b6028d09019cf5ee32dc6faa5c1d16b0e591e12d79ced1fd6b8d4cb8aac88b0d75cbb0487b1c5b01e8f11eb2c732ed337d292c42b7719713dd76a72c54e4435949694fbea2d0755937d5ac205b4169cf13d1e72da81e1294c22fb586dc54bea4d97f5f779d63d593af89b75207b393528945fdbda89424bf95b2d87512c7bfa3d05593aaff5ebc7d989b4e66b6746212541a39be5075f94348d035c41a8eb71383edcc25b5c63525ea2ad30b6458b84d83cdf8f09908443622db507f597da6f916c62350abbd8e2d83cbb3ef0c5ff136dcc0617a3))
(br 169
(br 127
(pk 8 22 0xf15c3b07a53c3bae25498c40d967da5d3fc13aff84235fb7583e24fb4b96cb16d546ea0ff10c2cf1ae613b1e5a42df50f02636c4eac22a07a508b313458785570f4dcc530f59de029f9acd16cea5c103c2dc103c76e422db541066b10acfeeb73d7b90dd243b3c9cc623cf58865d463f410f9d64f1635303e58157c0d72638124cda85b0fd78047c724f338f3d61f99dd6a3ff00b5e1bbfcf2974b5f3af889b2b1e7f93fb9470a8563c0a9723e518a350292b3d3febc0c8f75a7fb7)
(br 137
(pk 0 0 0x0)
(br 147
(pk 9 30 0x16efb08a8de41a0d22ca079d73ae93c6eb1a3930bec2461ca65b89088ccc56558f5e1f076a60788b75db96c8e71d10693c6bd7697074d2314659e73b79d84d86724751b2929fac5be0f6fa153cf67d8c4a6ce83a03dcf5c9b9263ee7f1f64473d64fe423f674fb29927466beb25aeca5f87db916de2792b8d47c2207baef36e13c459d5bb483fd7d1239946c108b03022f1f8d9e0e8b872f60535a8b6eb165de030d32dc55921a8adc2ef10f84c7807bde3b3c5b5fc2d90a3df63cfc8fb35108f835ebc3cfb57109f68c8d5f2bf95c1f79a323daf1247bad1c06359065d9fe215ae3b3c257f11fc45f6a1c9e57f5bae2d909eaa93490c7e067de26fafee50b2876b724d76a2312dd9e122bb7cf23103fae695128a12763f58c64cb249279e10e8c772eb5bc796eeb3cb6ab134a3c5922827590cb9251cb75304b8e8c34b941ac946061f5f)
(pk 9 31 0xe338f2815f2612d86c7ed780c1b8331a539caf95dad82d154d43e95af7c86cbe1ef230c5b0fbfc9b0d35e1f16dfe1a0dd5ceb1b35f6e95244dbacc47854a8f2f818965dadbce3863e2473c86bfd7f3c3a3fb8c8c9a96fadbf6eb6792cb69257c77897c448f0e91fa8ae26cbf941bea1ab870e3adbf66f950822be57a2d93a2fd6e394af1162af9790d92e1e1ce3b3d7f37d19197612f916c6e054af107e29910fa5154b8f3626a317ec07460eb91b754bfd8f2e9631750907b5e1b7891e8855cc6502c1e7c385adf5fc5a8df70e94579706cc4b895ea4e337dd7474abf241b1082227c38fcbb4affa34dbc9a49723edd460fc31e76aeff5fc51bc8d951e7c20fb984bc7bc51b713035d41d8f424bbec7d8b83f0d8b575df60d3487a9d712f929360e84a8cb71367))))
(br 176
(pk 7 27 0x5d89d7f77c7a0d4654df074ceb71a83d5a0563dfb9a4ce4730afeb779d89c6be3c3b3ede134b4ea326107a9f6b2d446b3db9f515b99c081b1e2e0122ea26c3713c3e1a70e5fcd5fb074cead1b7c856683701733abc2be0df3c5b)
(br 175
(br 161
(pk 8 26 0x787f7208363effb75641b5d836df0b74caed3a94d7b6c191c7db39fb85883b680e7b116fd72739058f65b02a5ea53babbcce2d0d91c687bea840b63b0fe95a60505ab27871aebcfb3dcbe2b899b59c63dfcb619f5e844a5703154be16d2f52d702d766143e278b543fbae2dbf75fd04be7fe9d3ec268ca6c03b72389c1a4bdbf884bdbbbd2bfcce352f9ba0658b91c858863642a7752a6e9ec0a0e8b46aa73907bc44bdeda5f2390e18942df517)
(pk 9 33 0x1af1cd19de163d79feeb736ba8d34025df5db2f22ef2835ef3529b674aa6bfae3ce1b16e21652e4a0f6d1b8bbbfab218fe679ebca751934f74fc0a09bc77227bfdba13addce6778a5c2c53d0d2eff33bc5945a340637c57ca31dc8b69af275c1d43f9074e8bbda6bedc79b899c57eb8d5fef1ea0342c5bd7b69cbbd2efb0d7e38433f3577bcb696ece36219391a1b35a5cce13bc4fb1f03dd41602c0abafe2bb7de2078d007afd316c5c34f1c72aaeb9e1c860ea6cc715e8c8cd31b87edf3277b0b24f1c8d779f62aed0b7c40a684fe3dc10d02ef21afeca2787de2e40fe49cb83c37c7b55075527d8102ee213bfdd75fde3d472ea557f87d7f0d2d95d6e1b423d81a0553c3eabc4bfb995ebb0b5ea499ac4a5af2a9619eeb70b210b99db69c25da9725c6e6df1751cbaefe6d4bdb86c738592e061709ebf8d12e29969c1ba5cd473afe3551a1bbca841c117e1f0da1618b57f78b4c3f411cb0e6720e4b0c1ecdd7f750b24dfec51a80c45947b1706edd1c354b9c84ec73391c1d37db28fe422d02bbc1e2d9f647f02be1095338b2ef638d51fcf70d83a0f3c9be47f3c83a5516a5d76ac9f6d37fd1))
(pk 9 32 0x1fef60dd28543515eff09baef27f89952aaa4df698c586eb0aa5268184e732386cb8942a356789d2e96163c96c15f67609870e2da586a577be519792a89576030da8b0de21e0e8552ff521ba880dc6f2ccc16c30d869761367bc71c1169506135163936d3074e62d91d2d52c32ede21ba706a16976725a8d7fda397884d087e13ab21329ca984372ec844b6e03de4340605075b5d7af5fde25f338b64761e5568ff2dbbc1d0db68d599bc46222cf2aaa54586eb53bec2e02399af03d28d6f33c77903c891cd7bec39df62e25ff38d7cb5e690a9c5fd9e07ae2ab336f8e309f3cf877fed0fb0f4fecadaeba9c85fedd5d8fb0c522d94d22d86c3c5db9d9f0e427301ebd4eeb8fb132509dfffb20ef609ca855208d7d84cf613b29a894ffcf2a874daff8fe38df60ebae5db3f5)))))))
(br 164
(br 120
(pk 7 29 0x3937fb536a8612693087c43eb11025d6dbbce975b9809da9084ebc4fdd984ef05099af49885cc95d6043e0e9a53455e9376474c9a8e63a6bfc8a2bb54e0e50bac25de955cea5b0c294e9a7b720c1e8cb5e1339b76eb2c4a56ad)
(br 114
(pk 9 23 0x2509ba44edb2c832b0b6c215d293673ef05b8f0f2a8c3fa58c8b62b4918b0e58b42655792e877ab878af6cc73c8afae0acb624821616c353cab86efdb6d8a5d2a951a71e0b39974f2f712a3c1f6e374a6940a0b695c974ebbdce9356d091141396e584c792a93d43f096d6cbbcba450624157bf8cf8f7154902a16fd62ff0923fbc16733cb91be1e2ff288a0f75dba9a398fc72e8d427a9d20adf86e2a2dbbce60b26da6055a6d435419082cc3946113888270274d06b17549616518e299b93e920a41ae8243c69cc9de2458cfd7f4120dd50905e6c71c427682dc873cac311682612132c183d93813b1dcb49a62fcc79fd0cc72188642bf9be13721aa291e5a315b5c70f20c838cfb910d071d399064598703cfd7f5d0bae68c8908a9b0534f0c2172310e4e71def64ea0e99058e56382055bbb)
(br 151
(pk 7 35 0xd67536955be8326d075b1a684eb334e3334bc38e20d77a4d977bf607091547c091414ecec8a83021f17e1da33a6434222e4efb16288eae21db4cd6f31b5f351b4cfc0b371747c5a90c2552730f1755cdb1fc9ada07f0dc9364e84db509350b4ac55090fe18544e278c5fead)
(br 90
(pk 8 26 0xef5c297670baec30b71e1b81485284d62e40f6912ed23ca9ee18e5fe3c84163f58a5ca15eeb9a4b850f6ea48c7a8874ce6638fc1f00b2cbbc7d597e1dfb1f8ab927f28cb8e9a2db4c1eeb91c0a73c78551fb4869c07dca59611e03de52b90f38e3eebab91dba9273975682ea1ea1b984e947028b6d34d043e38b6e94a2d23974e74b9368cc781e6aef4939811fb4a5311e5c1eb1b7)
(pk 9 30 0x19ff3568d5b5b605e519986e4ecdaf48130a8d8665574221078092c18051c2749158748103d28bf151289c5bdabac56adabc0715d943e9a8f09bad381fcdf675e495e69078722dbbd345fbc8795765a710794ad285b122b9b76f2ca77b92e519ca537d2cd222fa4da4796c09d68ead00f79150158ae2b74aeae930a4b291c4e445183c4334bae3f791b54a276515d8422f6c8ead2274958d72b50ff84aaee903fb3a4705907bf0932a104810455c4e99d314e229709c060dd717e4b0f3ee53a4dd61112db5b9ee317312867c6b84c2bcf72a86e9605092191d5a970f267c3c04fd3292139f7418bf7593c337eb3de9c1e963f5684e4374808c4a7239cc9f1f84f6e9249423b0491e07d5de4252d5a024bac6fd816a3e93acd70f75356a125ceb4227035f6a61d3e38a7c757db0954c8b96c8eb015311d9f0a694441e0eab52e4af698b6d9f7eca2db3fe1e65ceb89d2cf7189080b992f6e1969c27189cc0a125735d86435b929f8275693c93b7e7590ba984275b94c0a1296fd8e4e606493459dd37ee76b)))))
(br 188
(br 120
(pk 6 18 0x1d4e62d40a72a300ca95c01ed02d3187187d78bf53f4a489e2dfce7481bfc055975d5a93e6492b09f8e1feec039e096b)
(br 181
(pk 6 24 0x11eeba3ce5afda2d21cce04b7ee7cc4535564a8877efa8eb95f919c5798fba4332445cf10ae9554e7909a320f)
(br 117
(pk 7 27 0x1190dc5b08b03c33eca61f6a22c8b904e560ad87518b6c21163b08915a4617dc4b4c4f24c366b2a424af1165d62b4c3675b71ce504b4825c275f937c5a8175e65a76d01a0f9c030396f458e144e142612b555e4516bb436a337dbf02b3caaa7e923de411e91597)
(br 174
(pk 7 22 0x16b9695022e5fe6be4ad8d050661c6abfd29706a382bd740dca924ca37a5c6ada710f5c1e12028d7091baf35e3b03fe4a782470140463d66b219fb5f1e4bb74db1a8c5d826483d466b2fa11cb5eb1867ebc86471a55138aa5f970a644860f238c5d76e3902fedb22d39ca603b4eb4cbbd79c256a6b329affd84da60f71976a35c57d2e3884efc5f39c7101d6e4f1275e37e7)
(pk 9 34 0x3ce19fd4e7e71a5f06875191f6454ecf386bdc1b061d802bee73cf867dc753aab575c72ad5d2edbaf9169f8baebb765dc16283caae4c0bb42a0707eb3b72fdc5d13629d23b41174b53c38b4bb07b74ab8e3ce43ea5d15498047ed60c3b9152d75d5f7c8844e7d8b4aa311f8aa35188904878cbe792050198d15a3219f453ecd2220f5c4620cfb6f9d07184fc03046a2f866b89a55a79c4e0995997a4da62c3874a1da2b830af1c64cad229f6e51fbf03dd8d0faebc5f2cef5e0175fb463d61875e9247638b5218d8991a76066bc85098a8b4a6fd93b2f8bf413c3987a50926351135e457d8c41e1b519548eeb0915ab688fd80e38b90e344aa056eb1e5c31426be74e1b1c2bdd733954e9ebb4d79768f338aa8fce518242311f7d66908a38246c5f0f0c3f9d0cd7c9b7144579a4276ec67c72a80c15e5f2ab0e47958d40ff1fa4c9914367db7544abd5f2eb8483ffc0d034e6fdb77e7078765de5189ad442bd6f141856dc4f1a9943a06f9d74bead134e79)))))
(br 182
(pk 9 28 0x1e77481bfc4f4108be73cedde9d79af6e9cc443d4e33857d5a635fd77673238d1e3d265a7569aff386b4d57b904f0339df9c9adc4f1701f332e0a61dde010b55f74a3a72eadb5d114ceeadd9742bd8eae6bc2de903c6a8c365117c15b60661cd7bc595c81703473755cddea23ffab5d7017771e3979c482eb753aaf1750635250d2df3717c3c2faf17d094d44e4d7814fc5d61c5f1b4bb74eff300a7209d29752e2b7526e319939a9d6ea25f238886e080a5a02f1856258f2c6edaf031697ce424a813f78bf2e35fb6e405dd014be25c0dbbde74b923a9c2bdb8f00b2c5487763e48f2a06ba2d00f8c24d79095c7e170d090500a56f1cf994b164076fc55e6e7c4f39b1c36225f7180fa8cf0afd48a7dfa415f5db01d2cc380bdeb79916a886cba2adf89e5f096388a7e9e17caef177955d62b6ece6ad6fc14c38beba122081d1d2ebcd8e5f6fc8e22735135e06ad9628818d835d2dfbbc8edd89e221b2f974e67781e507edd032a7497d46c7154b0da9e5a02f180bfe2fcb85707b6c3b2ebcd8e2b95d61ba73745cd7)
(br 92
(pk 6 22 0x36d9e64d1e5505d789ec729a5c361d8591ce61707e0e4b8ac268f3995cd6470bee96f4444bed9)
(br 220
(pk 7 35 0x3744f41208f9093b395ba885d2c15fb2f9ce2a2d7197417fcef11c4d6ea348276b03a8f16a8cf755b116389f8a909e6466b75d7b9418ad4e1fb23789768e84e0ebbc04c2473ce85060f29f4dd6f30f8549e5d1a35b7ed3a26bc2ccf1728db85488d7f9c448e0f8d7760f2fa88d9d456f10f86e5897482e821f053bf764827b9f35974076e88a0c95324e39332e13)
(br 104
(pk 2 1 0x2a5b1f)
(br 200
(pk 6 25 0x2a5ab8b25b079e1db2db756ec7c3b21811a71a24056b109f8ae072f83e1621df80b44056dba4b194dd71675eff250b62ec7)
(pk 9 42 0x1146bcb6576d985f22b3a658d1199634b9e4076ed4e1f0505b73e774926973098cc363679e5711199630553be5bf6eda794424f2761d9f725e08cddba219d7b332ae7a0c8c9b76091fe6e4c46624d632afdf848287c9d87653a279f70b3597c127e2c98729b1c1f3ce9657479e4727bbbbd79bb4e05cbf788688a23f0563dbcc8884be514e4f07bcdb272cf11f2e39052da11f8d090ec2296dac03d2e5b09cac51fb764466e5bb71880b8653a75af809f3bbd2c1e8f016d7158b4ae5d3f6be5b3cab2eb8ab768258ca63f05ebc0bc71c810eda5895c47ee93ec0d498582ebc8e79e9c650558c05b70ecd603a097cdf869e5d202456ec54ba3f2216c9e534bb1f9f35edda324074abc7c6d976ad1a83a345ac755905b73f1d972af2d08ef7ba415f729d1c4157a5c82c0e1d50f5fe66e9c99d2f9e754b2c82d7782b6ff603dcb59e7121f7053f25d8707d4c2bf7addd5fb092780a4983a821f014b67b93b30e727dcd65341ddff21af0d092d9d73c7101c14fb89e06c78f91fe760df9164d63f538aec896ea6be3c15fb093594c127e75e9164732e566be8857efc799114aff1d5de7521c24b6b7250556808a82c072dc89b7b235cc3b1c051f17)))))))))
(br 151
(br 103
(br 156
(br 169
(pk 9 27 0x28e45e715deb3700edaf631bee108b271e866066d637f146f98a274471cfee65ffa97fad0093f9fa2813a8ace5fc6e1f87eadbf89e24618131ea4857f2ffe7788069e0b288dc02ae53b39f5e4043fb3bd1cc7b7f139e3e5475e733eb2917f8fd9ef13caa5056ee1c6f8e6267a45009ebc5de616fe7cebcbb27f8c9af7b05a08b5054787c1f0898443d76908b9d8e63c1db58c9cd787d956e2f525b8a4e6ca4ee49f5f20a0fc8c641fd4889ad953f817eba326bfe4ee27a76b10d49cf96bc330df028c91ce6a76513c355afab78239bc802ce055b9ec8e01574658a732ff5a3d1f2fe26618dd1e79da885e739bed12d35ead1480dd5f4bcbfb8c62eb8a5959e666c353b3995e45e3df51edae3d8f2896a478dccf71ba8b5ff2d71379d540dd44e1c8e7e339113c691b4931d087d9d186ced61a3988ff7a87eb5c361f7d33988eae794fb8a213d3f78efa04a25e54a8a3c0b9f91018c40a0387edccaf95134aa436ff750dd78dfad1e8c48ca9fce671bf525732723945ccd6c9e22011aad8233bcc7f)
(br 164
(pk 8 25 0x5cea3f8fa917e31097a0fff68a3d5d9ffde7f948451c37e9f684647f6d7ec08aaa9ca30cc7a9176b30c7ca782479e91426837fb286b3aea843d06669309089e11da91cd62eceba846ca1aae1fb29085d6e312df0c521157088f8c304638bba87e34f23df287c2631720b95c8ac36b732a4bc0234c6fc1c378ac4f73c84ebd1484dfb189a5fe8375650dd78d7ed09a329a426f8ae5e12119ceb4d7ad72191c4417a70f86b2b146ff529c2e526be7f179e42335)
(br 163
(pk 8 33 0xcccb12ed5258a286cebb6ad29fc3e0bb58d4c2926d2953b170cb78205c45a2294153e1bc53f84e9e60d9d14ef4373c8a4df7b8f71a1184cc53eb9f5238db4e5d9545f91dad8a4aed322e5179b43fc3427ac71650739d1fdb22d13ca9fae3016682cdf1762a8d9d6d0d4920c6c57429975348d79467bdb732c106bc8bd9c4516eae35789540cd9d3f84ebd6505a8cf2c537d06130d75d782bd4a6b337182e67c7bb56ea323218aed2216fe1b146a2909a3fb3aea1a5350b1da756e5dba9dc6a1f7d78b5b09afedd2baa452275fb8bd46ca33a381)
(br 167
(br 179
(pk 7 24 0x73147fcf3a15bb4e9c3f501d9845dccc41b043e7547f4643e22f3aba0cd2d78d56fe2313273cfde2fc67c8478f5dccdb99bfc79f7ab8ebebf75043e47f6f8ae83811a8720abf9be64ed30180eebd48f3eb826fe9ad7e7857e182bd52cf0f9be82993484589d5bb383173ca2f)
(pk 9 27 0xdf63cd50fea28fef3b24de4e1fff9ad4c28b2ebab8c73f0dbc9c34c28b283d40abf8037f9fa0dfb79d9be2fda7fb0f5e8e87cea160a27fe62215e6f98f370d046a087f09d41a9c03d4185bf34aed78b4e1db587fe79bce13add169c3a08157f65780b0d762b8978e79ba086dc5a05308b21ada35dd7f88b5e1f17b2ab9bb4e733ae25f0e0af75cf71486eef4645a355c9caab73e1d7f0fbc51ef208ff845fe578328bff0cdf65671f71ac3f53bee22fa2e088bb1edc7de89f73c23b42e145da6fbe530c45e7651b01987f3d164469063e16c129c2e0db69c833c31cf4d0664ea27b8458182fe7077941b4331c680e1fec63b18ba4c2140aab65ac3fb2bab38fa44036b2ad9fa08c57f6d026797986694c9be1aca763f3ebcf2168bce75b5230ffd044591fe706c4a489bd73a67508bf2a5cc42327835715f5ed3049e0d7f5705bc774cf54b5e35da4d610e6f7ca7fb69715769a0ca41babfabaa70c5dd59d65148135edd2139d69af0bf27985fe037d6d678a4bf33))
(pk 7 34 0xce62a3fbf6cf79bc4f29aebb330459e73dd76667bb6b380de70dfa96780fb56e1700c84ea32bfa09e599daef34d2ed8aeb997cee6119b4dae6eb86d6e83421cce1ea48e5d814c292031785c842cd666607a8ce5a21c35686e66614b999d5aae3cf99aa404ce243ae57549bee682831886fa888bd6e1f7d69bbc23453f74d67a884e87c45b5865779c8a673530c53af)))))
(br 158
(pk 8 32 0x4ce9932373fdfaf0682a9c458762764645d244ec0e09ed7b9056b24bbc86e609e35260df971843d7926a79937c9c9cdce0d398230c1f736d8d54e57699df5ab74745a9871c8d1cc17b7cb8f1cc7416bddc24c67ff0b8b51a43497187602b7fa3fc1524e4856ed7e78e4c741421d94f9d016b4fae61de85ec69e67341126bce6ea8cb8cc3b3a12cf327bf5ba5986d7c924cc9f80fbdbe46bebfc6bbc48ac36d4f6355a0a02960d61c45b4c9da4876775b9acd79f89e82e3210bb93dd3743ffa360b818932f)
(br 164
(br 114
(pk 7 24 0x27669a4ed462f48c91673e9da5971c504b4c5f8c769ee62bbe18625dcfe61867c6b48057506ea0bf027aea6f9748620d774c7aae614206e1ff822ee27709d2e97141a3cbb763116a33d5fdd427409ee9fedcf2ca119062c63213789764dcdf6d02da9a444ae3bb75deda9a6f2c5a920c6bfc6cac63b36a7e11d69f875c456fe1d6339cdd2c7d21177337a6c62c6f2611c9fc1)
(br 98
(pk 7 30 0x7d53971fa61ed45cbaff55ece8fbbdc8ee4a71a39db4b1f5d5fe0cd24efcae472347dc7dccc32d4f3398939c65a7da1cffde4dfbeb69e74c9b043ce53fed755e12da5226e5399e5dc39c33c659e8fc2759d0211906df9dedc7d1a11b0c45a0c7e6dd3c53e9cb7e118fdde021a961162f3f94f5a43)
(pk 9 28 0xd06842343fc3568334b0bb3f026fda61a61c458bb6b902e0a139b8e4762d41a3fe6618ea8347bd77b0c5c435a56e9a59d76b5f542db17e4755eca314b56a32c5023aa10b88b1a118a56e2d71cc73937e2e5e1782f65a7171cb9b6d2c236186b1702abdb55a1a4f0ea8ff529a64edd6d58ada6114ffadc5a85c5ff4ca3cd685d34a77529e3f952e6eba0db53f6d26b682ff4f2ad1796a0d56bea8c5ee709fba0d1f028487f8bc985e3fdcd3bb85ed366c60d4bfe6e3417278fab483fd1f9032da1d814249d84677498435a02ca9fdc9b1535d4939ce1cf782b7e2d4ee36a2f39b96db29dd8adffec230f80127ab58a7bb5ba463726cdc6a7ddbf4edb21a61db5f40e25b4cc2690ecd68452b717a1863e1b9398e2a908d4e968c98f5a35778336ea4be9ce2d43e129fcf2293b92424ef960824f309bbd1913d06a91a9cc39efd862e3dff10d694ead417ed94b22d74fea73fda69a187dc9578b521fd149fbb720bc9ce2f24d8b1d)))
(br 155
(pk 0 0 0x0)
(br 186
(pk 1 0 0xd)
(br 176
(pk 8 26 0x1de1152e7f29fe6c592017eece1f96835c93910af82bfc364f0720a23e6495fdf8be359cb5e0a2275ccfb51eee75c0b9e3d5d53adc5fcb432471c5998f50914237f8d794ef7dd57a3acf6d046932f29c5e431f886840bd470e7ba8d4eff35b3a61213986dbf13c7f5a0e206470414696b8ff5f1156b682bbc1c4be770556ebcba2a5de8cbd2f35f8aebb61167b0e75ccf32e66ce7ee3233a322e75278bc72d606de39f066aa45afdc716db5babae5d3492653f69e7f21b39868e4fd0457179520b9e1cfaf3e23f3c05861769b5fb226db6f96736dbf029cd6ea77f8b5f23f0145d7c33a29d7fd868f26e68ef9202611fbfd8641672a4cec37730e69117c7a45d49b4d416ca3d2daf23ff78b27ed7633e7)
(pk 9 28 0x2725dfb6f936c8fef33bcc5f2c054b23c08bd145722bfcdf83004bece39edf49d27136c5a3880b1ef31aaec748aa5a8f47f77828d4ba3a689785547fdb168d4bad7f18860d4601c6de65de660bfbf7409af8df0551afef36e80fd04eb975df20386e455b9046d9d112f8bcae2939f4955465dafe8f6ecd137a7c4db7cbccce6f85c9dcf6de77cfec9aba14af8bc6a556eb5e02a2f52894f3f8e63a9fd06f92f80777d78aaa29fd8692fd913ce4db6cee8663f8285a53af9793f8185f2d6dd3c77b668beb9ff115a46686befeaa7100ce697d55dec726d0e788af999a873ccda75f215e4d84e80a58d4ae8a7ec5e8645a2cee85f01c9bef51228fcabe6377cfd49a15e8fe16fc914e126db66678ecacdc73deb73e75ee4c062f2fb385a33ffa3fafe1b95cdf228a4e6356ef48629afaa717b5e6bd9c5bd73bcbe033bb4e8bcffd79afdd432ea75c7089c423b6baf406defd0bf5ef38b7fb05c99dd8e3fa93642749b01df214a9d442bd6bb4cbe4d976b7e978813bd2ce1cfd4cef47b1eeb80af39ccae8f53dba292d548677af3be58a0378aa4c3bff0de65dcf)))))))
(br 127
(br 96
(pk 9 36 0x35efaf3b3c749ebce85062791df426d084de27aca3169a0cbc1405734d79843371cf0a0c3b4b4d21a727f0abbb3a024530a0dbf6295d7117e96eb9874d23bce449ae32aac49f778d74b22ae2f3b5e31216389e61c5ffe2698775caedab5b4feb891492172627a658e341adfbbc4942ff67a5b6ddee6d79f8e9027ffd5f1364b5eb147f4130e6bc145fb4c92f48e960116301cf47f4b652f15888d7b98d36bb8f3cd3697ff99e75f5f0625ebcd42a21bd6d876ce90a5d3891ac7cd797122c563baa68accb24a76284d8e3f756d59469851fca73123fcb75c043bb1c7edaebc1332abc4f3d21be86b3aa7d33ae2b6513c7f0653a39d717e84a706a115750123a5cfe3b1d3a4908f90631e7fd7b58312d23bfc546aa72f7b2a5cc86f0b6ac571b33010dcf275124d9eee9229ec45092bed987d79d25f9a704318fe62b39e741359dcab3aa30e6d302da2aa363815d2417a7b17e841a433f85f8f9af350766b348bda6051fa8c85343ffe417fa3857e80cc690a087d9d0ee9ca7836f)
(br 187
(pk 7 20 0x5ef4ae2a7933952831e71c37798157f6f2fef60b30b3a0215c2cf61f1fcb1cfc915414ca591cf726e436280b983e0611856242bde14f2e33d9de9309e9ba8925794347375b104b38ae82e3159cca8fc2b398f63406831884ccee3c736b78f67718b8dde1a0517e033387e163d6fffd78c9c296dff36ba92cf6275e471f914ce6d6286e1da09ee6739d391)
(br 89
(pk 8 33 0xa48413a6733e1c84adfeb1679e5c6ef33ba8141aff6f1853fd185267220bd78d37302470f6369c01d7818ebebcc46d91fa11a0c6935e2adbbd3cac52ff17e475380d9dca3c9bc22f76e3baa5ff2c14a5e98c48eff3fc0506cfd7979d43fcac14a661dbaef2b9bf5e37d099e1675029a4753bea58bfce7f85f81d059764326ccfe7d7908085f2c05221bba423f40b7937c799a17ed66bd7c6f1f1bca42355)
(pk 9 48 0x126de210b3c9bece83584eb98b28e60a152902d0c37b1f6d38dfe679eddc6a333bfe177b669fe44be11be853c9b141c56eb99cbb219e834b1985a61a739222df2f118aa4ae4555b26e433dc19b6a7a6bc19e99e726e027b8ed9d2a5856e7ea31a51cea52837f9a65ef3034fde5bc126bec77e411480985061da8da6ff5b8926b647cb04524dc8564e92bd3fac8db57c9841990dc988b12476e4f5ea369bfcfba0ce73f17e3fcff7e5f178298e6541a8f6bb9045effcdc1253f69e4ce65c779d4e42ff23f197f1bcce57ca2fda64709b6ae91483304811518a8d8e83674861daddff34012f3cb2a48d27ece9091d353b1af2a4fceef369e534edc8e7ba8d060cc623a4df1a84877fb8d9d308bd4c3b94b5e1a443f1bdaf92610ed9d7199c2c2305fe0e5674c2b72182de7b10a48fdcf01659b4ceeaca2fdd779d062a960b53c5649c960a2201313dc2366e537d4d0d238bc0c3e7b))))
(br 121
(br 156
(br 115
(pk 6 20 0x3a845e84cf70fdcd191a664f6423d1718aaa0c7ec5c8bd26e1a88c50682fa990584c79cfd09ccf39e5fec45eca1f)
(br 187
(pk 8 27 0x2a7eb0e08a5e71b5fd86b10980ef5e920b95691ecf8e4186bd8525414e7b870ebf87828e519f72a0c9f387475578485852832998756be99cf718b3aa379c9bf99f414a1fdd20fe61fd067b9c911c8468c623e91830d0a46ffcff568c57f14876d60c50636d3a203bd3cafa2277171e8a98f1a2dd362bf8abcead6741db3a8f04cbe6418581fdfec52f00fe442e7756afe27b4d0532931e8499c7cb126d457f23ca8c48e790ae19f87f3ab7f7)
(br 126
(pk 5 13 0x1fb4b6ca436ce8c4d6f3b4cf70fd0a65041bb1)
(br 201
(pk 8 30 0x790a5eb6cfccea917e733dd5a03231abfba45f9876da3c3b2767e2909bf76da3c16e9319b3730e360dbb1bee1fbdc53da99ceefb9439f5478a9133b6afdc16db06ffdea2adb3384da72bc492ff30e530678e771162fda6c5723d2c7ed18c423db6523639533df0c7d924f24b0dac47aa4fcf6cf28fe8c4344ec8ab4162e052df519f9cdb6ef799d45c176762ab5082b94317a1b338f87a5222a369a4c77fd6dac51e676b6e93e8d83326e9268b3f0e1a73a3db2719f30e7ed6cfc3dc2933b3dc458bf066319a2c9b88b4c68927e846251e1c11f87fa9217618a462f362bfccaad6b2f)
(pk 9 32 0x5e61a0cd2da914913c8382291cd6b4c3532394217064eceeabf84fe84987f75da112ae4cc39ee113d5fc1169fae4d4c1d93c8332c7072ce5ada13ce9f70776220dc9c678fe83751a674bc72d62931d062f943992b1187ff26e1d85c0a1cf285da67a4504fc360a5067b9e9fbe518bfecad2db26e458e3f7296d8520a34e1afea9d3156d814e6b852983364e91df445aa64b6a657b99c92c3a31880bb33b831cdf5c8dab2913961ba4f751b0e3d4dcfc1487b34cf24fd0684757a14ca76ae2a9628499c93519ee311d841e57d3f05b1c9321170361eee795f4c38d0664ddb5338bf3eea3188768333a2e73321246d341679116dabfcf73f618a5e624e551b0c3bda650518925c837f433e745ec4fa05339c3aad99388b17e8321345b6a1533b8c245fb5b3d6d4458332124c1ed26e0cf6395e73d17e70e12420cc9b9a2dadb6b9d06cc46d9fe19eed336a397f72518ec77419182619be1714a0cbf8669a3179b14db24bf3c61e3bcc7e39ff0ceca1375c70bbfc560ccb1d328f9263ec1b4d25042e7b9103a7b628abf779db68452651a1b8f)))))
(br 164
(pk 9 29 0x14838f6d14a58a33f0f8446a587ef70ff69dc0f83ef5b612f0b6d190c4f0d239083e22c2e278690c870b9d7634b27cf2e43f29b5ff91edaa34b77b3a29d301d639ad9d588c4e7ff143b9127d0716ac42e112d43f12bf9e60a1fc798e776b31c7e536989e248880e991553c3ee6b11a37ceb7ffa1cc8beee4222a4fe56ea8fdb1c906fa9ad33ccac9d9113c931571d3229da0288bc87edae2e51a71e1a54e534c88336746283ad195ca486a1f1a2c4838e4edd6d16a2bf4a69229188ba2e8f848d3ee9b0ff0e393f2c47f5a3e814443e35271bedaeaa3215fc2532b1479ce79fc38a9276b63fca20e393815b56273ad7116aa923114b0e3a68b18d2e082a1990b29f73bf3a0e4e3b490b9070ccbc98c407276ffd35ae157155b3ef483318b5b750b8f49d908482c629fdd30631a6ae906b4a9ff4b1948f8efe1ce40713ba90285768c55a68b18ca74b3e96e4dff62217d11e4ed740ff94cea380e41f48152d46da31bfd5a931ac58c7e98c57f1be8ead7f8152c3babcad69b2f990d8a5e175340a6b13c26ea1f6d45c5e475885f064747e476d547f58a9662edb7)
(br 158
(pk 7 28 0x77877e558b74361f5bd48fc860bcd06a786a5ba9dd57b3fab6c82e46a4ddb523b4d463161b147e8321adc47b6adbff4f8d72108f0594bc41cebba5876ef051a7de38a9e8ebcd9e43188fd0696548d3baaf5d07c5cd60289)
(br 186
(pk 3 6 0xf326d3fbd6dbc2c5)
(br 104
(pk 7 26 0x1c9cd628d27696650be34d7fea88b5ef5d2c449064b19ae11ff748cfc98c6092784112a324be6a51117dc2fbe69f578544669b61ad313fd2ad654b093de55e7094d2c696eacf1db1dc989f8bb486638346fe506635059e5ab6a9f094fbc9d8e7928b749936c9690ee36daa52c9da3a432fbe5de993f19489364b0e79c52c36d55a7aef475b6965f83845dcefdd)
(br 82
(pk 8 37 0x9b23af34f8954828a4472995758a22c29d37262787631518860cbec3232bfa3c54baf1179279bc2bfb0e961485d876e21798a4549397d6ec35501334f2092adb5489ec3328b8279f4b6c8b324b4ea7ac533a8c3b415b9d25ae391e0504f8676abde627e6e5327488d1ef1d7263dc751b0c622788b2c60e4876964db72f9ae328882a1c9a125367552db076db295c28c52d6e0d8361a38c3a5fc829dbc6396def01774119b442211fdc3bff7d)
(pk 8 32 0x1f44d2a5c45ff3cbaa92fee72a6587d2397a4c9ca8cbbe74b1cbea390672d1631c162bfde60297f6d9c2a3338b5349af455e6f9fa2d4fb711df1488fb066258d690699181536cade2674b73f8779e0a4ac496931c8d0affbcd8ae4dbbde259760bcd083dcaa3ef02a6bfcb1bf85fa74833134ea14cb0d7c7497bcd8e774d55e050bd62214cc15f6e9bafb9f6e14adcf5e72082b1cbe9918bbcfb06ad726b16ed108fea3553e779aad976db958aa33913c62c341bbd326b7897c13cbecfca1a2e7fb39de3533e9854b6fabfd8a27e569bc51918bccd6830bbbcbe0a33e0bbc3b1adca108db9f2f3a3c9b7897ab435169a4627390d465347557b68a492ba174be0a6b0cdb06650b911c8e5746845b57ccb6ef4d33d0d39b6e589)))))))
(br 109
(br 173
(pk 7 27 0xd78f6a54f1eee84d7f088f7af7ca3ab112f916a2fc9db17cd9e5f1f85786ca41f72923f48f429675f3a887a1b479082be88c66b1c11219a35ba4d49aa506cf6bf688612a2833dc7bce8a6933eb0e09b73c2ed6ea9e3f0bf5f2179cf3de26948187dcf2118a6a0ce76a8b5ec779cd6967977f187990a52a8cc935fc842eb70af7b4b514780c7c0d7b0b338bc23)
(br 89
(pk 7 29 0xa4886b6ae66f8fcfa293db98d6d436313917a89df1c246fc79e41b963ba3c29db4b018bcda73d78acf273a614a10c3f42d467db76508cce6bd46610d8bf2a9c82c2318a8d68de22128f0d8c4e54642b708d94ce3e1ec635a29516b048ab8dde6f1bf6cad726b51a3cd7db9e4df058bcebf46242674bf386ffd18a5bbc0a4267178461f5f)
(br 96
(pk 8 25 0xc228de9797da63f21d9d91c67c8f17214e65c5870dad9afca39b7e0ff3b9468610ef1cceca8444d78545df55193b6db990c4f0eca32f0336bdee179cdac9abe028b9d7374b05f9ca30bb0e53cc2c332829974d2c3e9a29d18334791c4f6742e5f33bb828e69fe1a9ecf779dcbed7d11bda7cc88ef57bb1bbd3453d55ec61f387dcc610b3393e4ec3f7b89e79c68bd1ea247affd10a8bec18459087e4f55e2f1ef5e79d1eb171bbc0a56770fe88777b514d226bc48d4175a0efaf0fbdde75111419b547eab4bf)
(pk 9 35 0x657b77029accbbf27de61ec68f826690c3647b79afa20af115bcf26f827a84db673a3d8f9e024e6a3229ee3147a9b7b7eef1ed106f758e17754b2af9c4b17671ec499dc5f87dcd8e1d85ccff45aeaa1378ba8aa5bcec739de66727c36ef096e986de7b0a669f5e16e8684bcdc99d22ade378d93e0d9a7b77b9ed049e7a3cceb5e98c4c2db3da59783d4d3391531dd95ba31da1b4185c5efadfdb844dddb5a37b5e1f35adcce2f56a586d1e1628fd6cf86d1ef3b1d6ecdc2e1f77af829886eaf426ef36edba416f979d2f1d9ee333aa814443605818458f75a11a0c52028b8232d1589e1b4d8f089875f26a3c4a8863846dbaf01526f64d1230fe713cbe1b7c8be060b0ba89a9af08e7b155eb98b586ef1aab4d7b3bccad1d86344a256f987603171576f1cf9050d455a24475cf736ecd50fe4763a8d6ef115cb46a7bb4c62fdc85af61a89be1c5e655521356884cf2137de612e7b49aea8a671bfb7e719cd301bd05b6a6b286a34238f07b9482dd24264ef27549ae1186b1cc7d9f1a8331b6f1bc02bcca7ce1705f1c7b1e23d198fc9afe11adc22060d1b09fc70b512ffd3f))))
(br 173
(pk 8 30 0x34dde73d7a3c5fbced7f30845e95dec4f6384768e6626908f9cd78187b6203276db345e4135b8c269a4ecf61f426297c6269c113d8e0334a38120504be69ebc35812bee826680dd220f7ed2647c8e01918305224be3de08d8a912ce7ec267ba0a3cce47189ce0b3af2ff7b1c4f0d9dfb4061f4d7490e5109358edd71b3cbe88da8e0db990d06f387c2ff4fa6bdccce127b209785867f9dd718a0b1cf2e99a39858422e9a2d506823123bd9b24345f4fc23)
(pk 9 31 0x156ce7a6b8574baa64ce37f9ca2547b4311668b3ab4ebd9d5fcbe0b857a3d24f644daea8f08c6c8ffa39b0de79a00bdcb1bc6f8f4214989b4c30eaa6d3925f3090f5e61d17cb7e61ec43630ca99dd669b20669ee84617638bcc36d75c9dbc7ce13784592bb9915342e3cf86d78fb8b2030da7f5fcfcbf97e08f5de79af40335fb7a44fa486e6479bc2db17ee67be513fed784278e7908c1fd12c75e11dbea095fe7588170d9dbc8239cfc2c38dcda6f354b7b69dc0a030ba892643fa1bcf387ee79547af3136814161249a1cf1676f4ab6de27f3f2a02a8a10ffa4eeea2fe0c9a08f9d046267010af4781448468e1f022269e00b9b4d868ca3dde152d6f008b774f38287322290908c62c79a37b0fa4d636cd02af8247c2d089dcc2431febd7f23b6aea8334846317b3c9e73c8463cb7b39b59d0d8487cce3101cb1e71bfa479edd5f5b64706dcd2c6216421eddc23ca0905b6bcefa315191d44be17cf296a9753d94b0df5463b652fc5))))))
(br 127
(br 157
(br 156
(br 115
(pk 6 28 0x34ca4b29b77e1b19af4ecc39f732d5ef327cd798867625f5a18bb2516a4a0bb94c4f0e794067e16ac4f7411fafae237faf61011f6b1293fe8df4852e47)
(br 114
(pk 9 27 0x32b6a06961da4a64c9d70a428f19cb4541a458087e527b9fe6258bb8ceffaf92cbc7522b68d2f9e8b59d4b3ba3d527d9ee311490b08a9c5778336c9ee2d6547b6d591a449ea585bfe2a45eb184c5eb1fd181fedcf82628bb63bbcae1cf3ad2cf151cd8fb7fcc56d64826fb30809b4dafd9f9b71c7bc7f20d6433b69d3684a4b493fab80426679654ba87fbf2bb08c202c3824ce7bbf6456d028af7a119ccfea7ba7f6b6c53ee434791ffe2fd2cc38a809b56111634c551ac4f72a99c5fdb150696cee62e4311e9484d620d226f41c6652fddb3eda9c4f375d48d2bb3bceb14baeaafdd04bb0dd2c48eb7a0fe1eb4efceb8f1142409e17b845965736c6ef1670a4ff968f5fd25040552c5e90055730ef423328d633136e28459f8f65908da626b479ee7296b18211637a849d3851a050ecd6eaa33dc62825b0f23cc20261c5f88b0c2e6199b54ec82430f258098455b45b41257d8838cc764dc7311667c2d54b4843050303ce6cdc67c060cdee11611686690b70495eb15647a5a8f0b4af589b8fb22d0443b58a032f1c98843e6769903c0bac73df90769d62bc1da5780cda67cf7a336ac777259f615f68a9ad1e3fda93e43189cb154634f5ffa5)
(br 92
(pk 3 3 0x6b0d4a5f)
(br 210
(pk 8 33 0x7ffe96534fe68b678336fdb52149f6b67dc5e2fc67c9bb15290c4c8676d6cfeb5885ed207c966e61ca362a761ca5279d62f3acb6dab6bea5c54d2b11add6fb8e5f3ad0ca3cf30e4edadbfd0884ee5f30e4ec7e622116dd59e27817281d9dd945e920cdd6e49da38132d6a62ff7baa14d7ecaada27b7ecf37e9a4dac5526b3f0ec8e212f3bb966e1fb0e0e4e454b3dd62eb18b143df4086fd7ddeac9f70f7d2155ecf29)
(br 74
(pk 6 20 0xeb2f8be050ac442a6213f0ecee392f1074d2f9f6a3c75503e5d9b8e69d8e69c2f3898ffe21ca079480e05)
(pk 9 40 0x1c8f73f72653cf13e35ca6996b6839e7e06c69fe094dbf30e19de535b499f5ee5381c5f92be493857dcee058c92b967ce40a7ddad8dcf4143b50bf7d8f0094c1d759629b2b089f416b6198565c458053b176fa7a7d8ae7449e298a9b841cf03462113b7d82499552e0cc9b80ec5470e73d0c2676398b73cc39373699f00ac60103a58bf327608d09f1b1e773dc6723878c34624d1e84029da51cb298905324fa9b1a64659f653199f723dca9ddee4c9b814474a4318f599d758365a3c0718ff8074da545b924326e2fcf733ffd1e96359d06812579dd4631276677e865696d4c9c5f9241fce4922d3d29dc40ed1e7bfccf47188f670a8f2501fd849db3a96436b6849935b4bd60ab2c17fcbd5e06a506a1094bb3ac521b293c4a08e973e0bfc763bc5b638e7564198bf3d6551f4b5b4982ab6317f83c865e49045bfcfc69dc4f39d2e52348cf1e2d5491c5b0d29255b4ecf710f513c7361239140b576863c673aa10b76e8dc9b62d94ebf67377a32f90dd63e205ad905f48b3a554721985b2900a8d62292fc548a7eac7fc2fc513e0cc3b7543077d609cb8eb723f311eeda42a97f8c4cf4eca055f))))))
(br 158
(pk 6 24 0xbde77cb309cc5661d24f953c69ddba824c8eaf0bd1d4e388ddd7e7837e8ff4c91c15460f65019af433f0fb97a4ccdf8c3aa3dba37ee3801a596d60d178e7051297)
(br 174
(br 114
(pk 7 22 0x1172be79e7bacef0f1dd2a64b7921bebecf2d01def6d82bd16fe4d58c7a5905bdfb2313aee8be4dc5030c3afef977a9b6448eac3bbc682f64eaa4526762bfdfba3fbc1d39cc3add0cbabce59baae392b836598bdecf018add4aa176be9b33d29d44a08285e41efefddf2d9c7)
(pk 9 35 0x4b6a443b53a591c22477c90ddc4f4bb74ae953201489ce35c8e965753b7406e6299784f9217c1165de03904071c4172035f0fb53b8c1595edd29d0179dfccf5716456b2e1c91ffddc075894ebe7fa9ee2163febfde9261220281ed26117e92532f7262767553f59f6451790640495e615c295b7987276b607f5c445a18440c697fa9c9ec7fa61c3597a5df59e470197cc4016b490290ca6a31891dfeeb4d1ae977d01c4d719ad2c31573ea19df05f2ea2b7fb90917f9ae335a0f592fb6055f0b1fa2f72839edd30e8479b963bbdba0315ca3fc4d83cb9ee44114baffd25dac6230f622781e06993ea525e08eb22fa4a12278ef051c66e4562317fb2a080f3d8e42521d424883e6b7462987a7fa4303ca472946233c150c8b2e3574b2101df2ef0166406c71a3e8fad28696eb29c296929af93e7b86a4b28491217ca0b1d2612b140644beeb3490a658eca317db7))
(br 132
(pk 0 0 0x0)
(br 176
(pk 9 25 0x4ff30795456f4ce2a49020d7dcea937589e7edae6b6bbce7c4f2c9d67304824a431ae7375b5e29bfdd6caa76d87ee6e58a7dddeda2c9108b7c227fadf5ecaf924d8a02d9078a42bb4da5935bb894437f8d0aba913584eb6c62cd2aa3fb9f16a0e27b9db5de30964934bdf8db733266e0dbea7a864b96d7c94dde2d5f04f3bb93fc451e7dbc24dab335326bdbf2b95aa6769af826d5f35fde0a2a8adcfbaef0bf72997667010688a9ca86e2646c787e9baf164dbda1af553f7799dc8fa9a75b91cbf25d7250acf6682b350e9e4d1fef08a4bb7ee670155050ad5b24a38aabfb2113d15479cf3445badc8fdcff5e3d8218d3addb532228fdaec8ae67a2926bbb68b2e3bf807ae391e85336494e45fe22c6fc8bb8c56fb26d7f8e75312efd621ccd6bcfba9d05b5e66666dd3c9298d2b24b686a3805119a477583353adc52314cb5e86496d5fea6bfe73cef0066a48c45901769558baf6fc4f148f5bf67a68f768791c9a932f)
(pk 8 22 0x6bd2bb84d1fd1e2d33ba54f35c9a58941e024bef2aadcbc787abbc627abe00c97caeeaf377bad1e754a17fc9feaa962d722a4bdbe779cfbd13a2fbaf1b3cd7904bc450eb2304a4620317b157dba6bcbeabc7ff27253c9b69d22e799e5f2b2d774904bce233c8868cf38a6baccef9452b5110fe8a07ea05647a8086928bf8c14724d221781daf71b3ca80706b5e0686f9f0455099785ead42f0394e452c2f5f77826039368a0ac7db0945f29788a9197))))))
(br 163
(br 116
(pk 8 34 0xfb355296054c93b046d67d575b80ad79a929afdf9350dbaabcfb1d1c4593d96c2d928a80b8c06557d531c7f56b9e52dfe6b2f93e923e6bd8a9312a9d2dce14c048e4b42797b08c7b4a832218b64dd6e11a649e0320ff426552fb8f1d9e3affb29a66084a2baf0d8df552135b805ec29e4c024f10a5bc5522a21cf00a5538bf656ec1da005f117e4fb3765164c9a5a4d5e3e49b3daf638584f25dfc13b069fdadb3a2fc26d3b2cd2f147f2aafecf755722807f8309a3fb4eb3a557a21297d008d8c4379018dbaf418836d83f1c7a43b5bf0194e598b9e9483a3128a45383a736db6e2b71b7052dada0d1d94674d2aeb8adcd61f6794df7fc54236f)
(br 114
(br 156
(pk 8 25 0x2a56319d1e574a290ae73b5713144dc3da4ab7d504b734c1906d302bf6250f430b50b31eff2c67416bfbae61c790f962fc96cea70a2fedccfbf1e40c4312bc81fd1fd713dc9b9a7b5b5dfe2d70f69e74777c858b6832c3483e586760b27c867fdc5b64b2939417acf1cdfc33077463907928bf4201e50d2da33dc5d4f72113e86d396219a2c8595276d8d0aa0f42cf14b1546cb2454b9108cf06cea50d78bab6a4b3d3f84dcc2d19f3c1e353dafe5536ae20b629ecbb6fdd8c3486841a73ea54c78be5af2f6c1096caf2d1ecf05a5022295)
(pk 8 26 0xa7a1d05d4f21299b82878a7bd90e865c8e4948648701d4f05d903c5f99de6d9359623fa9be7dcd06bd49aae64d6306a6d0f4c985fd99303e0ea78b2be3c83658b62d4c9b64bf8e0d71ee3fb94c8d4c99d669f91fc577b491c90e2dcb1c4c99c22d54c4b28b2b86a5b15e685bd97b0f69a1ea7a3dd4e73b828c394d7c550cbe0f7faa51e2264f7e2fa98a92b6c13da2d4b5d5c595658e3fcf13231c4142b6799349755f548a802050d9acf0af1652d8e5be3035c8fcb190d4f1dfaaa58e534bf9093cf2198723d28978ca61a2a3f317a818042dbae6f8ad52db63a9ebe7b2d0b612bdcb1f88670a3f1cf4f3da3dcd1516b3dc7ba2fe055f4b6e9e8b22ac75510c35030b))
(br 92
(pk 5 12 0x4ec140f5f07e5df42bcae4c4f1873f3582c866f)
(br 98
(pk 8 21 0x2b3ec792a2b857effd396c7d89935cdbf5885b5f1f8a72af32f9ee82b1da118ee04a729fe8d18735d241acae9caa2d4b8cf2a9584dc6b11bb74148a9be7282e35884c8b2e3e391a0f23e50b62fedb70946a0f23ed2f87d6e11f50132a8ac2bf74e54e6769e032e11be4345b960b673b70a65b5751805bedb158bf96ffc2dd392c0768e496522637c87627f9fefb9cd7123a9c69d54ff436c34ae9de88f2439518fdb4dfa707e57b)
(pk 9 28 0x5a013ec567e3798e6f539f9a4df98b9bbf68e80e2fd0654f7ca9d32931166b8c0af1f4d4c82a5007d29cdbe5be54f754f87e8ee353a6be91e0bfe0169cde1e4b0e72cc3babf633ea76f920336f4937dbf029f7b4f90ce0cde22db6c5205bdff9e58928b54c83d2c5883cbf788fc6aa74cb78a419c10922b33f6b14df54829ec174e64e47ca6d0976a65f40ac52de62d905b52e84d24762887cc0914f22ade4b13854b8233b3fa5027dd8af3278de6d4b1ad1ede30e5b119a7f42c504c97ede2dc113dbfd34f884de47a711c6b6fd0a181f47518bf830667dd34048ade73029f661c974733bb4a6d321be822e9d32454ba5bcd0aaf628ec6f019d8eddd465358b5ff88468de7d9fef236d286cb37c028711ff68d7e37c8c76f2137db2473edd4567123e3a051be5df4fc0d1f1adbcc38bf0ec2b9a9727603bce48946b251ce5d1eeaa3424b830fd1c4bb151929cc3cfa730fc93e8ec924a071b694e6f2f63dbccaa2a2da5cd6ea0d6f0ef283fdadfbfc3433ed6f219e73dc864dfb7c9545a03ace3397ef92ec22c3c2d9637ed8cf590f9b69e6fa5d1e0416e6bed09dd06beb7)))))
(br 175
(br 114
(br 194
(pk 5 16 0x2948bde85e54861c959aeb0980c7abedd16c05ea7579058b2c7)
(br 187
(pk 7 25 0xceb75eb1e5b7b334a2a89232521337d52638116de25f6d75151bf3423136770af018b2dd3c8bc374640737d8e2d97c0b056d0278b2c5535f623294df3ec540711d12f496be2dbcfbc1554e98b64b4aeac5eb1e535de039be0b671d4e2d96ea68b6c7152b)
(pk 9 28 0x1458af322a4da322b3d094320b33cb75410fbf7b78a7bd9dede2b721c8d9a779dfd76e375b26796799da194cb7bc495eea3db915933043ca6e69f8ae39d36df9bcbc12094dbb8ce00a6d5c0ad90af755fde27a2b4d75ed0b60b1e80b2db5bc2b2a378110c694cc39b45bef031e80edb39d808f7bc7df885915e16a2a371e9e55c130412ee3cec90edd1ce133ccd37c6f2d8fb051e56b86eeb37d345b2b85e55ec3cc08e2dedd3c9e8a8f65e17bb858725768463924bd2b2d03c5ebe0b6375bdfbae4ebfbdf7b65298a262516dba8715c054a5a8de242f8ccb16aa4ce16f6c6f2eda759984d526f9099d3619d2a5aa5190284bd0076f53caed36e90e4d894142552fb049bc08ce1369d6c83a8caa404a60316d7c1284fbc0aded93be9e02a1c6f127b06817219decd04cce162b8ebb7a533afe2d4d6d9eed374245b2b8fe3bdb4eb8900ea799c145d8997fd3a2ed7ca67995a332c966f16fa95c422af17595cdf021192dde7a77750197db26f90edd15bc8dedd39c061a0d050b55)))
(br 116
(pk 8 30 0x63c1baac49496a6ff13b738a8f6680805ec242769508944f29b9656b77b7e1fe588e8711f749b0991d22829be2d4022534028b7de23a0d4cae2afb3742c25964702df62d90e4912590057f3ecc284cdf4338e994915028493c15832521c124f2ba6ba9be050d5eb9c02ccdb894a594f30453df85fcdf639bcb63e060abbe59e84b2d7f653d8eed0615312a0fbdd47b054d1dc48dee46f908115c056e9a2d9525c9656b6df30de4a2aef099545a439be9adb04f2caff07bcfe82761e72556748e2fc3b217fcb7d54852f2db20811e7aa6af84b5383129c8bf0ed6ed60f7f8daa5009f7069a279f7394ecd3538a90fd24c390f7943014273c23)
(br 92
(pk 6 35 0x2977961b9ee022fde32fba2b3c855eb283c2367bac872762d435b54f041a3a772c148be92c3fb60dea279fe7e433585f2334166f)
(br 102
(pk 8 23 0x1e9e69db449859fe1e474b0b6e4a7039f71c1fd390d32de0add7949bc10276c161f33df602657ff50fd265882a792cf2187995b52579be4363bbca696f33a8fb91cf5854fb47427f9269c03fb958fd2253aa5d40423217b25a14c8cf9376f788335384af6f4755b08b08b9917e93127fe02a182c92bd3e05dfb15e67b315a606669b7a9c8b4d0915ac4231be08996f8e9058461ffc61df8de0a7e2121f588ea7257984c3910c3e2b926e7a5)
(br 158
(pk 0 0 0x0)
(br 96
(pk 9 32 0x77b7bc76c6b4110e99d8e642d2d90d28d703fb1562de12413f08ede829b6fc47770fe0e582103bab6ed87ceec7099be0483157ccb370b607ac5f91c3b13ceef6cf12c3d04fb0f910a9f6bfa326f8e2cf6384855ee69464b1f6c2847ecf6388ac4f6f4962256159be45093ecf6dfb6a5d9e4edb51fc90de0443962d8dfd534f75f17cbfb6a322d028b516535e6c707876de2b10f50fe4a0c44f657fa548a95f286f958df2d067b75ff86f0f807f92613dc1e7715c76d6c596426f856f496541f23c180a837d80bb59e4300a94fc1f4bb3fe87fed7d053ef79ac7a2a3e7b9b7ac6bba8fc24a661c89fe6f9a2534fadee9c2d83a0b622c7d2c6f345b5b152a49762b25ffcff9a75c3fd435a2897fdd5d7497d7b25a0bdc2b7db103c0904fcebca5f79)
(pk 8 30 0x14dd8307fb741c1d1a99cbb4644b05bf6ca9e132de202db7708e94976e4bdb7888e05ec411ed873dccf2de2921e0b7054a8ccb7a0f958462991dbfeb04cd047f4774d5f1e42330e50837ad35c59d35bc4c2da959e45375a326f9adfba56d093af6c6b9ec2a759e529559e61c6ada94887827b9068e3da0c3c157ef2e7a825d8ac6a778fa3212da5f33cb258989729afc90cfbfd52f12f954278a1523ea795cac55b2038b5194d09993a0849ef282b92fa3cb9d9fd38f27f8fd0692daebb2a9c237b152f8265f5)))))))
(br 116
(pk 8 28 0xa93dd8bc9685abc63f85bfe119b08d3073fd54964277629bdffbf3c5bf35129e4c4544996209d30287a7f3d3bbecd16016fd3701ebc3bec4de6924d243dfe7dc7c69a50ec7b77a7fd7a9adc37811f6638b6abc3b02ea030f3bb68aa9dff4610b5e073c095f763b7b6a053d94c552f5e0ef6a9cb11f13d9ee47d9af96be24c7d814f5f253548ec62ff5b8a82cf6dbf41bc0a5a114be8c416ef028d562795186a933badd4f044b00995f2cee674b041e63afa4904a403f462c53da39539423)
(br 114
(pk 9 28 0xac5daa862262a03b4388f724554c125aee6d04d5c626d7a1e19c1e2a03b764a79ecfb926993f0e43d2c689639121e4993fde4bf908cae4fd434522d4bff7b65ed9e557ce381e6d2332c54f2f664c2def417cf5c553640a9613a79be0f464ce2adfbbcf2c7e305967be4f2c215bd85856573bf4c240ac735baf2c591c5e4e70a3fa0e745a9e9fe659b8eb83dedc9933bf64aacf31cb5f23d85b8d0c36bb83c157cea066780cb638dbf0f22baeeabf8b673a64fb2e4e62f598719f2126e34794af2f879045ae272bfbcabb4de2130f27cebeb81ee767635f5bac634fec4292ac4dfb48d3a97f9f64f9271c667e24e3bb87ef0aea8fe4fa083a2762d8ae35c73affe940f922e3fe12aa5c9d32ee638683dc94f62be46abf2c612175877794ca59fc6fc3c7e71bb99dd5d62db3c34be0a1af4d385387327518fb3e4420190cecfe65e76967b78b719ae4e2d99ebe5c5370f096e29301ebe46669bc485462db3f7e4c92633e3418a1f583fb93add62eb518cf9edbf07b087de3bb811d726e694b3b98718b93f0a02a064cea76b11f8083aa316ba8c8a7a0bf0bfe9fd9e0675e5156f)
(br 92
(pk 4 6 0xb9b92ff4be447e6f)
(br 115
(pk 5 14 0xfdbb9e848fd9e4b976d6cbe45b2fbad2423)
(br 96
(pk 9 32 0x82fb84bc26b679361e9fdf23ecb637fec371bfa9be1db69e95c347bc70f45b9fcc74283415b47f2ceb972080fe6a1bb6a5ceb7ac551b3330955b57d67bc46267751fd39d7fe16c241f6f6d3d8e23f4759e31730ea07e950cee644ff30ec74c90a4884fcd653badd47c225b0b6fa1f78f5cac71a136cb8019fcceec631426969d03e0a32a93d0edbc3499dbcf462d3af915bec457c0f05629aa8aa7f492222c4f359c78e2ee5d8ada984ff1d926c5320fb7b3d464cc107e5987a71f97c05e422ce87cf6ee00a7f4b13b3ba65e10528fac54ce30ef22b6b7058aff1048556db3e02fd83dbcd160f99f1c5b1c5fe439be122794d9bb58ebc71c4b189e310283dfe02f603fadf53261c3b01d9e861a3e878a8f7fe1a03d8b870a7dc3b3591546732579a2dd723b684f580a59131c839e0e333db0efa7e941135a0977d63f6d4e1c3462c75480fe75c92f9adde9731ffc3ec53c8f207f0986c6575c5d58abf90bd884b6561887b7e68b23e5)
(pk 8 32 0x29f2a58fb824581fc5b23812b87c8703ea5de0537cf416da840ecb3c8aceb731a984208a99380582eb13cc9c4c916c9b9e4ac41dbf58e1f859bc3e758786b2ccf7dd394f22347dda2d849d6de6bff0b88124cb26e34e61d924fcdf25858c5b4f22b0ac14a7ca5f35e280aee197ebc69e5c23126eba65bf07bc40f0cc61e9c75bcd3c4996c2455b40791cb6da129644fa5616c4589ed34649dbc5d70230e997d827fbb9ad2815ff75099e8ac9dac4e63bc56952c2623cbac7ac961f0f1e4e23c94d639447921a440ff88113c0f0d299f8945a7afd8c5e22b6524eda02922975e381696a7e847ddac237b)))))))))
(br 157
(br 121
(br 156
(br 123
(pk 9 28 0x1db58b23880e92ef79aec2455b60d768d65b096d926fa35e3fcbab3d578458c7478d3e101ffac91b30e4ddb524ba815f261f29ee31210458bb69ee3167ff9ac8e7e019b593c9db377634191efd2c664edb189a40fda3a87e7aaf2f0174d3fc70fd7d622d66e58c9d9e65ffa25bd156dbabc3fb31eaf39dde03bac0b190d67ea63e97a3d9529a6677e89e42066360ba6e7dcdc3fb11374a21531a15da594df1547987fe9519ac7a247dfee4d9243b30d95a4f73ea526e171f76e6b239f99468fb3d07f1367b2ccdc9dbf72d87b7f0916c4b1e96f15afb67d1cecf01de836e2751275f0827b667f89d4caf7a5b06cd41afb1e1168e4d37f6837466dd33697637d2f48dad27b869ac5b30f941bad0b67d9632768cb6cb3e92add95dc37fef78d23d5d84a58fb2daf879107c3b7dd270e6b651aa48077eea616da40afb7f122278340d0cf4e89ec3789a59e7e0acd26f68bb655f4658f2e3c76bacd6319870f77a5d1e4d83a799dcb2e387f151eedba84cfb1a9d20ffdc64ea54dcfdd87f6d9a49bbe9f9158b1c8f1d90d1)
(br 115
(pk 7 38 0xf78f67b6dde3b6e81fd8e9fc9f674c29253678a65b78bab6de993b323d973a86607b0f141bfa03ded10948b4706ec41b695d8c4ce092aeb0f4ae56d06d87c658a123fcb17c7ee63dc4ceb2f)
(pk 9 28 0x5d2e268d87699255d85cd6eb1655228aec498e7396412786bed79f52ff86b5cdf568eae4942236c375a4a88071713d7f4fe82666616db3dba3ecf77884e84f505cb68f37c39eff527561a55d8bb3adfd5a34055ae960d9fde270e823127fad51548982edd4167b6532a337cc9c2661ed0de97a569f6354b99c5a84bad9e569f6e6b206d256ba6a8e3bacd239ed1ac0e3ef3d2e67094655a6ff195a5e1e0905a9a8ce1a3c2fc701c2f4adb0930c55e2db0947b4d5244725b7a137b59c222bd4ea261f98ee62e3cf4c838e25e902bfcce1301dc6b1756b1520572ea1378cc73b5624bd63d0bbadbe0077a8feae6763b6c5b47cbab728e408bdc31e92bf739ca8b6056dab2278db862ae51ec71cc7ed656469591356e51055b94bc0ae55fd2d87f7d79976e7d6af19e7522daa949588bb697587d91b5cc9de3748177b864963b5812e744cfac9d608f5be1e2aad0d61e5e9301b7fa3db2abca6cf1abd75837596d71bf74d327c3098bcce75ccb14bf9539ac4c2e95f)))
(br 158
(pk 7 31 0x1527e410fc3c86a90edd2ca157cc80f9e62e51aaa51ec3066754154b0c3c5ae7a4d2c9f1a27829f2a7465826b99e5eb7208da322c90482f4e1de1208d8ae593380b2cbfae85fbbde3938805cf9706dbac3879fa618a99fa52cbaeab7651ae99f33b8952ed61217)
(br 202
(pk 7 28 0x2a84dbaa33d9aeb255bbabfd5a437ca0e821aca4032f482524f09d298f6699c377574add8a4997cb1aaf2197b3d2e4da7816b345e67dab73bb3cd61bf1843b752e4324c37bde5441fcd1b30e997d)
(br 174
(pk 9 34 0x1d649d676c56b6e903d86459a2d717882975358a6f9cd46ebff08b470d886c3fd5bb289afa3b3d4b5c4876d9a5d6a67ba08d7220dc927dc9848440a865e60173f2822ca248611fa1e12686fb8b1120f8211039f65c946be475993a5cd22b11682fd8d76d4f7223cbba491c75bfd2e4486f94b2ba0c88cc62ad30e1e121a427ece71ce4b8dd69747814aeadca865c83876e9eed94b14baf1add949f2b509225918703cdf71974590c27137c5973f407170aa92120385d06681452d67c81424bc2b5c9cc722f5687852590bedc9bd2396cb9c876b7c9fbdd3c9e6a6799c40559f04bee977190c361a61df5579264f0f307ef07d09a8dd67ab717218886630fbd3b30e5303c6cb7c53cb3d7605c05fbd270e7977b0f8cc9d9504ef5d1e5d25d67a68d5e6b139c37f25bd4934489daa65c5d2b5f)
(br 132
(pk 0 0 0x0)
(br 155
(pk 0 0 0x0)
(br 152
(pk 4 8 0x72cfca7722db568a9bb4f1f76e01cd7)
(br 176
(pk 8 27 0x4a0883c34e242b70b9cb9f2b94ea19925300d8fca775ba8dfb388787291efb22f406afef3479c4aa4455e12908a6e6a645e0a6491e520f3d18ce1d1e0dda46b25f21ce6b286fe6349b4603230d5d66c93951531cec55ae8f79ed06d36dcb720ed2f0b11aadd44e45ed3a7c97985fb66447cd2097bb87393f25d6a439cfdfc2b5d8a494d8b4aef33acd3ee35447592e4292f549b6dcb1770517456cf9e25fece55ada9cc6b91dfe4f0053271727f78751f82d55b7ae339add6b8bf3c22bba799dde2dc5c9f25192c817f7a1e5d465fb8e74c9e014bdf724ecbe4375111f30bd4c56992c6493f1248cd416b0f4ef54a694b6b8c559ec592cdccaa6b71e9a8ef296db3d62c50dd04e761b691c85feb77182987515f)
(pk 8 30 0x111ddc99b8828f33daf327b9e193f5911a421d93b13dfe7708b95682837e4628d59f1ddf70a49ddb9345c2d46c0e4ec36eb8d70a310a7ac84556e5d825e2c9340f2f29b15524154912e8aaf869da78799c54a6a915b7562c539251744c37bc92ea7add7ca651eff188a56e1b568a8b3578227337ccea297fa64fbab454a6f308af86e88aa35384ce27ce272db1cbd5ba08bfc6a9751684774959ef951074c9b5f2a59e90baa8846dc95fead053f)))))))))
(br 115
(br 129
(br 158
(pk 4 9 0x6bc5ab8cce8f6786efa0509)
(br 156
(br 116
(pk 0 0 0x0)
(br 152
(pk 7 22 0x2abe5ae2acaf35aa6845ec7245ae67db18e2f42bdb1bc7a4eba6c75d157f2744abf96c16efe961bc1c4a3739dba5b50a8af1ecb30894b68a5525b2f888a1ba8cf7351ff99c6232d19bddb14d1941da745d879492c2be7b42d83dd77495c6adb4b676281bbd510ec0692827ba76458e69)
(br 117
(pk 8 33 0x119c296d944f0d80c4ec5aae5fe09cec0add0893ba97d41c7e23ff5f68c42dec9afac8bb5fe3de8333391e094f8b51f9a4cfb63b9a8f65b8c39d8e72c2bcbb2bbd3f78f33845710ed0cbae4d0396c371eed20df6ca304fad79dc6c517ada70e6719c57845cedb61b9c514d785d3545d7c70d3a557bfb01a086c6afac76d4fe0cd6bb14cedbcf1ee1b8440d047ba61762b286db670ea933a3c77516986c76eb971da51692a36a8a96caf4d1a86eda3162b2b080f1cc8d11a46c82ee119a112d99d1e39a5790cae4eff9636b4e51151ec21f90c5d8bd247844b65d81)
(pk 9 34 0x65daa2ff01c62ebafe42613f7f14563a688a9a4d910a8a7be4aa3ff9b8c0a674fe9ae62eca4455f2b8b674eb60df6c8fe24fbcf4b39d82af5c53b594622d8693f29ffa58887e53b884562ffa2db0bb15e8a1177268b946326d12f416f3c085dbd51309080b6c245b4b2d3a714c53d0dc848a831e259197a25bedb61d8cf94caedabee9a2d9847aee698dc88ef245382c73fda67755faf0c27e77276da361512bfa714ff311dc8adae9ca6a47914be3dcf2b955c66175c35294101eb23c9af49d98a54ef460b98e3b0f76b7ea34799d358a7d8b60234af87f2f5e0efe9b4379e067191a6481d8aa8ff7166e351b8249bac1749416d6516cf7225c40c7d98e861b1ae2a36d504362249c0627bb92cb125f8955e9ce571e9cc06c756595e73955e3d20d53fa2aec04831e4b673ae84c7e362d10f))))
(pk 8 29 0xef3159e061b86cfe7bae5da32cdd7f65c696679694d04513f9261c2d9ebcc69d657fbcc866b5f031146525745f628fc45af0998739d857b6d6205150dd2c074fa245749754f4b35b1c36d7a094586eb8bf60bc9432cf41c5a690f00c1eee01af97985628f24c0acf3f7af3483db4458e2ac1089f8b50aab8e21b86d199a3164a6852ba490f14e599e5e79f78a6be7993c49625d268916a16d5c2f2a1ba4a589ded24878278c122f7ee61d077899c5426e97fbacba4ecee03a200ec524252dde1b8bc1477b8e88bf6429719fa326a6bc2d40a2f97ba510290cd6610da0b1d9e1ba69e6ee29894a6283cba2ffa01cdb0567b1cbe8c97642a33d16a839a486fa29cd97)))
(br 147
(pk 9 26 0xf32ec5def0b6d26507bafe48ff4f3bc5dc68caa4ae672a8fb36f7ab25567c7b6d44d78d65e1dfaf216296cd217f5a08fc2ea2be67051c7445fba5116d0756452d6c9f5fc862f0bcd6d782ba42f6796178be2f75b5ea235dae36e9517c6e0b7af2ea499d2c84d27bb8c3f65b9a22d78a845e6e92c74cf5bae16e0a885fa8524321054bfac9b2530e6907a59a7448e799262e29a4bcd2db4885e5b37eda9abe2f93dde25ab8b62797cb2246bc0bde27b1c2ee30b03cba38bcd57b1cc25513c930186eb12390c7ecf51fa756da5bae49a8ed95ccec74d47b5b219f622c243c0f29497d188bb079a4521ba8df5251c97d6654a2d87dd280e8f0bb6ce3176257c2ff1d8837f123ca524299a25652d853d644034d164936d1684d8efa7ddd25fcf1cc96af36d2dd2c725ab8b69a6709845ccc24b0315e3c6ea1d19a6376d75b2ebce37789efa314c8fd466933b2bac8ffd7213beb3045f05fa8483347ba49b5186edf98b945b7d189086a4f55e432f6f)
(br 132
(pk 6 24 0x470d843cfa2278765533f8c5af334c5b355f2924c127cce0e9446e0dcd3ac8a2e2fcb8bf8a2fbc974734a0b)
(br 155
(pk 6 19 0x178a45def4b2e15a49429434909eee2fab86a228659ec5052d852590b6e62ff183c66fbeb07f7b5f8e971fa885b1b)
(br 125
(pk 9 33 0x3fa24713c9f55e22d3b674267b80f2a9288b3d6f293094d9b9f74d412af927724c0a126b19e6701c1d6fcf7798abbf6b6a57783d9b8b4ae2a1333bf667a88614aa635dadbfc4a52ee412c99e061ea0a56b60f12744ec6aa58898959cf726dbf3886dbc533f3374f83cd2b7ba88b615c28141e6727e687e6120bbaf828d28fd4c5fb5b078abdede861dd3424be2bb4d402962ee824fd19212bc19a56b68e0951255d3a92bbdbf07b5bc51bf6f36d10fdbf22c929f289ae2fbdcbaef0d80d053b220903d53387078bf58a0914a11436f2fbe5c99ac4f63ae2697781524b6674349873c86ef4b25a56fc6c7bed4d62c5bc0c4a5b1ee74aec333a4975b0aa7e263dc55257a5d99dd426259a5f6b69d87b62616b6db16c454a132ae5195bc24be1b2d1b74c65b11f89350ab5b0909e2887463b8c211615e4af77168f792dfed1ef790ccb0936f030a4d412a6431bc06ef495896cb137af8869d91328de3381b93218a99da253779f9dcb11222c51a8f72da8ffcef0ef3449b775775e11659fb772ec55d58a42a31975e29bf97c1eb898459fa33223cb8ee77c90b)
(br 123
(br 156
(pk 9 27 0xa2348626958a5e6463f75b7e2fd7cc664989e534917c1167baf9a5d6a35c43c5cd31fa3c5424f5d61b9a21bee229fea63d4a298eb8ecc662fc2f340c7dbacfe2292f58864a9d8f73a4bd191e8e51464aa09ad721936caf6b6ea8fdb964b9de06be4fe9a7e25c764b92a885c0c9d8fd46d6fcc6da2bc59d5fc9a7e69cb4917e677ac2deb65fc946acf16cbb3ecc2b8d8946269fff712bae759223a76257bc6889daf831a1f59ee170f223cffc29e9d8a8d9d7507694f718887d69647036c39ee5932753b4cb1c4ed7cd3578d30feb8146a6d4af45df499d5706633def5289536bb66d07f6b68f0b5d31fc4a3f1211fdba867730be4d2f1fdd9d3dc0f7a25eae9033ff1acb368984a3f7a3dd33097c5507b484937344adbbf80f6d9ef6bb3a2fc62610c5d66bec4369d18317d9a6d33febc17e69f591c545b5f492f21)
(pk 8 30 0xf05172175a0af888bed261c9fe480b9e02a5b08db9ba50d8674886c0649b3f6a38c38360686014d67b8ba0cbf6dfa4a64db9b90d57b3c93412f082175f0f588bf2cbbc60b97cba996d55e1b17e093c5f58a989a31755f3f26924be5edacf298fcdaba9953cb44578d1055b65d21a0ac7f63116df2298baa5d6969908c908d14780bb43679979249e24ea16e590d05440f2f00bb52c86444f289fb8f74798764a8203b5e2dcd26f1a0ecf17cfd2d4532fb8d7a7f0dc92c9d71c35b6afa086cc388b5e43308be6a4fe8e028be885f2482aa4fe7e35e1e24034a0917f985fbbde2382bd2cbecdc86054d519e9197))
(pk 9 29 0xc2db75c2e963f5499cf722ef0195c62c73a9b4c57d247bd76cb6288b4175c374ace8bf04e9ab27faecae21989d57c03117b9d43c2db3ebc55177d58e5f1f8c51c097a176d745a200e68bea6d6cf76d01665b24fb37016888621aedfe0f17565042527ac5fe33ac1286472f8d8a96b0ce825b2f954f5345fea430dc930b78bd6a25e479ee1efaf0f29a088ae23dd32924fae28223d4ff61088fcce22d0532031ee9d1239089a8a5883dffd4457a47eb3ac6da6eba3dd696676d8b23d7dd9e2d4199362578b25b221b13c4375936f97f935852c5d90de8c359510b5ebebc7c3b5eb16c9b5dc62eb238446c4f77d5e3d177fe6be3c62e329baf8e1175d9e4d915b62d9b5e89eef638a64ec0d32930466b1dc67a1b8216c076fc5916a0c8d45f229bee279dd8e2e940a3226750febb30a5516bc1e42eb176bfd462251890a8ffcff2fd5923e5baf8a3ad7ceb0f3390d579073cbdbc4a6d35e0bd7a4123bf5ecf050b0eb96d2d0c9e954d62fc6a5d12ed78912ba492c57a3d6c71f8c5d20b97)))))))
(br 155
(pk 6 23 0x1acbd713080edf8b201f785bd79afc731d4c037367868b5258bdd70a5c399db602f18b2c70df50b62f4d571ae7561c2da6bb936b52ea23f)
(br 137
(pk 5 21 0x7aa22f638f4b66f116312986c342e423d7b8f5c8f68c7ac2c54b82c8a1af5)
(br 158
(pk 5 19 0x2b9b94792bad4f6e86c2e036bcd797bbd2e47094b00dac772b)
(br 123
(br 126
(pk 8 26 0x1dc07bb9d7e9ac26537a5c47bd8c5aebb679cb2c7c4ae34af84bbd69ce8f76a4703d9d78435bbc3d294df70cfa5f4c4bedbc4fad20f1f65a5f2b9a79d07f14cd2b13f11495b4aeda9ceea8fee947bc663f07bcff719db11f81fbf04f8cc5ad318cdcee62f9f65c7e1b5c40f353eed9fba536e78a667e6eee6752e03fe9babe93b1f81e95b6fb8365f2767773c1922c73bc761b5d77aeacf7851edb22879376d5d8c2294b1d303cfc63af6f)
(br 152
(pk 7 20 0xc3beaf8e25335b3c5a9e3334e9d779a69d83cfb36a45a5b6cb894de911a4fccdcb624dccdabe1f65370e13479be3fb11dcbf799372386911a53b3cc763deb3ad7fe8131a910ef01922f5e1255648f738262d4df67bae0371ed8345b3bb8e5b697d872e2d6dec7)
(pk 9 28 0x33baf1fb8ca6c716af1993b16be8146a6b39db25b11d3b3d6518b4ea323f05dd6693dc0c03f90d9b75e2a61d7c1a61c7e5f298b5cf33a1a862191d9e5366ef19a3d8efa36a76be3f5d1de59f43f784e778cc5a8b94c3486dd6bd2de7de2185b773ad2d85952844c3be9aca61addb1029fed85591a99ed7bccefb26fe3dd66b9a738c3afbe41adf8b87e8e962cbbdb44844615d8061ea9ba814596d9f469100c6219dbb1b4c5cfc615f2e39b8c39bf22032339ba181c39ea9aec8b1db48578cdd406067af2fe787e9d844bb7708a3844f0a9b68e1ccf0575785e8b1ed647ba611db3f1b40a7e851a6e93ff19a5bada40d74ef6bbd7130e431873f66e08bea4ef7e6bc77178322185b23d8c5513415a44582fe60bc7fd33a78cfb1a4c69187cadb32d8be8fb3f36b9f84d793b6b0fdf4c461cefcebdc7b8fc6206219e8c40fe12cf3efaceb90d716537cebb52c6878691d8fd9b8e29afacf01dd609a9d80ca32f080e5f70e34b9cdae762a354b47bac8677223603c0f690af74ba8142295ed6ccfa3cc2229f4fb85fcd16db489f6d6cf74bda84567629edca2b90fac07a18d05b3d79997a94c89843b638a9ee6bb889d86be8da56f)))
(br 129
(pk 8 27 0x2c4ef115bcb6250f1f954bfed85eba4a53639780c7ea7b740775c568c9875890c2d964642d81c038be3c9f679e3d76d6f0bd745d81f1975ae26668696a33b894bdd75fcbaae1794c86d7b3c56eb9744f0bf6afeeb4b27cc38143449d755e1aeb0b90fd1b4332e20f225db3a2d8141c9135e56fc4f6d5d71227cbc73b155721bae6bd2a49425b6c200e0a3b8e6588afca19d88a6554bd26e96170192b49963c73b8971611a50c728436de6bcbc2f5d0367ff7a411ca2a5d0d03b2ba514dac627bb6c063f1aafe5d39bac35ea5cb9d2da392be51325b6a36b78c39f80eebbbd7f75bd08b9b8cdb2e75c499db6132ed1)
(pk 8 31 0x45bc19fb8a3c9d90cee7b8c5fbbc4d267548782b2d3952dd6de571323826884595de177d2b93ec567a6bacbaa933a8c5544248e930c7176bde24fa894d52f318b799c54ba12d63b9597c39da1b5cb6c3b6e84aabf707866daae1546db69d1167ba32de6bddc4e146a8d9d8aebb98e7f4b18f54bac0d735c658baeb3adc3a192d1c9aeb37b3d8a22cd27d8eefa70ee424c390c62531bae6eb3489efa70b1424e1d579eeca343675ebceba36101bbf9a772b368ce90c88fdd71167bb7995e3747a822fb5197072d2c70331a7a22dbc5b3ae2856fe162372ed4ea2b6115ddc6f15171dcd4065d3a879632c94f730e39cb9e64a1a1747aa4d27b8afea8f481877e3df5ededbea6d36f52b89994ab74361ab232e9e6a3f456659716c611da5a11adaf2f))))))))
(br 121
(br 163
(br 149
(pk 8 32 0xfa1b14c724a72cafb5ffdd75156457e91da69207db90ca88d913ea180a1fb9bb46a432767a0741ca74baa7b74b492038d069ae11cf30e399900e4f2697821da1b078c050b3f65900a22617f9e9086fea59874c9f6494d44591f0b6d6718b78e14df75919116ac9d116d339bc48e278d761986eeb71f5890b8d3223c15ca4a9e499a5ba4b58473db60285b1e5c11057f90c36e31640dcd4b85f1cc39f8fa2d5b2f91f87b3c0f553eff8f72f152397505443e1b5f)
(br 129
(br 98
(br 82
(pk 7 20 0x45bddee45bd55ede2b6ce8def2d308b4db703ec8c9f03cd3b726e2a47a27fa182f06ca20db6f09ee2adeda724309ed449da566995c371593efa2a5bde86974e487f26d1ab6cba4a67116b237d0986e318d23b1b1eb6bfc34946a4d971586c546fbf9e43759184d1e5dcf)
(pk 9 29 0xcaaf6bffb6c6a616d4c9dd7155fdfbb78a5c60cc8e1b69adc00efaf729ee2cadc876d8df7fa0ea2a921cc2c5fd91dd74186e3c2dfe33fd5921b15b5339ee6f82a53146857ca650d4afdc5b5491c9dad7308a56e0cd8af6b88f60cf9bd345b193dc429abfe8bbda91eb1baed37ac57191c3c1fb4af544354cae292384d714786e0f39d25c6053ce796f2c564552975d2c5abd8b5e2fdd9e2ae333ae8f6ca394db8ccace3483d9b90edb474e53852d7050a5ee37f5de8cf8a652a177e22a37129c6df2c19f21dea58b4371ab6c8537ca6ce9939fbf5c54e689457768df16dd716486bfa3dba4388cc264716a1ba59747397119f6d427f5ec6f791bfc237ac6c50c9dbd9cbb0d97fe35b8f81771fdeab8ade178b6845b391c371ea0e5b1433fb50cede7b30e1af71bcf6c23d9a6d290e2da14f8ae86fcaff2a33bc82eb7d95a7525b578879ff87f698a4fad2438ac371f08f065f894f71ed3b41b1487b797))
(br 90
(pk 8 27 0x238aa49f0ef0aad867de43b6d86e6b26e6709ae21bc6de9a44bb56746d099ecda5b6d3dd4e75e952ce25570dc55712e8545b2ef180b051f18fb668157380be14d7bae202e7c79b4ba1753bfa47298666751e8309b8d527b3f36afe398f5c5847b58ae3244f8e3dade1f1bca655886c5fa59848e52058f44b1e7941b79ee967b32b8d35b5740b6e06fbda97ee1ba48aa3c3635c56e17a3d74c394f726e65471f929e74c5c52c67cae0d8b63cf0dfc8fdade15c6d9e4b346b052e8b66d7b3b8780a9a4a7b1a37d1)
(pk 8 25 0xb876419f8d43f96fdb3a9263b081fa63dd1dbc862eb159dfa1a379fb3727ceeabfcccebeb6a8eb9497ec522d4c296391846aad8d48f4db3a6746ad6921fcb14e3bd867528d3385c26e37d1f135fe7e1f0fdec070529e7b88b6d5e626ef4ee1ffd3e82a688ede2a0df1f05671c8142c0703c7fb72e651f92db80f1f31c7e2e4f90321da49dd34de931ac1ec1b2bd82ccee324b7994778e470291ff4bc3f02a684cba2b479dc5bcf0476dac59d5de53c9d2bae2a295bbfccaceadc0af63d8d1e66f26edd029fbe56e9f66e038de5efbb4219f9ae888f1a46a67033a923e0c5a4edf456139237a50dc161aff2433f0d30e77511b)))
(br 155
(br 126
(pk 5 16 0xdd2dcce5aa5db21d9ad2836d2519506feb78a7242226c758803fd82725d)
(pk 9 31 0x799259d9d0f60ae3e5cbb6d8a99c8e53083d2c4b8dd7ef2ef0b8cbb03e5b6da6de6daa8a8b6444f638bd28ccc9ace13158a5598f2e8d41f044b912a8aa49ca8c9b30dfc7fbccaa25cb2e392b6e82c5e822dac42629053ccce5509976864c22abfa659d26afbe44f65414b029a6dc37c11b1a46757221b8769534418fc1d62f1098dfe67b158ba61c265214dc4dadfccb5975cbb3af8e0f77f825e7caf8a80b6e0bfb7c1cbef97890a37a6c889e82439745ae31b03644be2a8607620d5db667ca5d66644bec7588aade5cccccedb2e80a262acebcc2fe82567a0b794ce59cc3a9e0db29a5248f61d545614f884c6747e380b7bba3941bd8533223f8d5597c9559edd5fdbce3577884e68a8371bd1e431b3d84fe8e473cb2e0ab782c5a9eb29aedcba7e33a61d293e0cd358a924ba0985b6ff27cf6c5ca133b939e1ea52192e836d84c6a2dbd9c9712b3099dcad315dcd2493f4886282e5254c9bc11057332b0ec71bcf704028fc91bc1fd2679390415329247bd8f7e637cbb4c5456fa3d9a5d3f1847bfe252b39a0dfc378664acacf78975e626e68d8d))
(pk 8 26 0x19dd53469762d75dc623899265d52ccc5413c726f99257c71e53b8ba896b85f3f1714a5d52c7798a92f3508e7fc923e61c3883e0f9ee59736e3be4ca5a26c6e219a6526c1d0faf90c7344222e23f2aaa64db4a3ffa20c38ed7863d34bb1aba91eda559e1335a48fd32b163a090ee8f47a0a965b07c9783589cdf525a6398d0dc4a5204c88fc059fdb42e6b2b33728952f2c530d4b8445c433f4915fe8366497b11684fcc39c7c1fa3827d0d0f92f0685ecb120fd1b))))
(br 137
(pk 5 10 0x3fde8f46a5c542e3d845bcee17291efa8e504bc291b51)
(br 155
(br 156
(pk 8 31 0x1f478f41b1fd6129a5c07fa7a6713b1f1c45939d94d6e6b07fbcb7654bc782d5298dd7222fec29265fa9755e2fed63b2be39f56e931840abfbe99d2e7dd5793cca72c9c32b94a7e2e261d2ff88cf59884b95ec318bad46f130b29c2778f8d80763c5ab8df223e5d76f1753e828f55c880a3e2787ed67d75a5de2573489e2d96423c8fe1cc3a4b149b7883c4f726571fbe7bd8e523ac3c03cb8e21f1c8ce7e1f64e3271f8591fd723c95d584680742d55fb8ef8e355c9cce16d7616e5cf973b789bf9e4bac57f25fac62be07d7fc73493b7851846b75ca7daff0412c18f49bfc82be5e12f5bfc3595ef95ae291a86c1b5dbc4c7ea0dd32fcb15ca9d68f490d92e8cbd7260d83d3b0ede23d3f398939de46083bc705f8664dc62b71f845d707ed1)
(pk 8 32 0xbc931ae65990571864ff5de4795f2bc630d820156ff46e412a160e60b8c5aff73e35c2d9f8e02c15dc056b30ed9491138dc8ccf32bc8ce1437327188c7f4860a71964724f298372bb3e5c3f0e5a460e2fe4ff581d8e82f951addfe5fc0a5e73e0549114bb59872d82f1f67d3c053f1bf2cef13b628b48b1c17a513c0575dc2a656304eff1014c4544a05c314ce22e158461c334a48c4c30558b33788ab93721297ac603facd2922529666f0a73b32718ac5322ac51868f6169ac5578c455cbc487f422faff16a2af12bdfc21ce47c44684a3e7782959de0ff8cb31c34df2b87fa8552915788b549395aeeb80b1915cb8388d6525413f7b07c8eb3cb6367d5f51))
(pk 9 28 0x1e80a359d251760db2bdf56b9ed8e26c7caa1f308693fa1cebfcd35d257dca4fe160d2d8172ef4daa20d1f16fc233a579fc829f7848eeb51d6cac6d5e92b7b14e4d3fb38536e1e1293ba8c77ca4fed65792fb199c3e1596c2b0b378df6e7b62c791e12b5ca80ccef28176b67b967f519b7b1887c20691ca546945da3d3e47b381235b5e11b2b07b156e3707e993585ce586b5c375895bc2e316d6e29629bc544c05156c875b516d3091c198968e7f478e7ec651f840567ea1f42cdabb0f16d44877c8b4252c1d7785fc0adfd612b727de12e9d6aa61069fbd1ed19f4f0946dd629c28b1f0b2720d1a7f6f1d5bd8472163796a77b1daca29f62975296f2ef1158a8f16c92c070d2211eb15f3c5a8bf35b787a5b970965d0e09da11378452b8c250532b11fa4b1c3f44588f528ac63211ffd06f2e278294becfaea123f0d4caf154f97426b5c5b58e56999d2e22ceadeb73ae58c545cc1ea531faa3de25f5b84c5416fb02fea8cf6676d652f))))
(br 135
(pk 5 15 0x2563b1524ce5d1a9ec05b6ff25ebc5efa6b51)
(br 147
(br 120
(pk 7 26 0xfcfabe9622676da592c88bf3b8bc575f0f1ab14370fdafca2a70d1fe3d46deea0e80a6f1147a38de04f6d087f2c573551993a8eca0ebaa4c51575fc1d13dc6696523bc46fdb36dedd4ee94fa3f252a23d7c9333a59dd9ed7ae8f6c7512f8f9ac6bdbc2c4726f51107b7552554b24cd64317b1c3efb)
(pk 9 33 0x1061f20b4c5c9dbcf617ede977277735895e9d945361906643756fc8e43a512692d6c5223317e8f23e297c4ecfb7b90641c7b4c198bf0313b0ef0695a647119accec3dcbc78d45fc55317d06c36ea49ec94a68fb111f34fb90e5f4b39be4fc887e095fb47adf445f913dafe92c57555ea32197d049afb17d1c3c83078281f3241b490b1c54a4c8e29679ddbae333a6a487cba279ee2a4316cf6abc0794b581efb09dae9de0b0c423dae9ad2c6aa314df64762c19785e82ce985470a971f9cc941e47ca06fb1c782160e6f5bc9b2a83a966de353c872a42d2dbd8e6ba37af8e3d3db34c14d3628c3b794058f12f3a5f62ae27ba8c3c96257bd5c9d1e2fc4af0f3097487c307bbd03f97c6a137547b799c5f8a5354675d2dba0ea9e131699c6a2fc0ae65da251368d4aabe542d8d5a74ba5771bab0db6554b6eb1c9a1efb0fd1eeadf975c643a48def617af1e83e20bda12fbf77c8aa5adb33b741fe379ae8ce61a3d75e6c7a94ca5c6a17d083acb8a575187bf5ca88b17e3f39fd))
(br 149
(pk 6 20 0x1acf130c38eddd157c916c97daf0b85de22d0295df25d6e871f3ba25f9ae354955d42fbd2380bd4b61b07cbd8e0b)
(br 101
(pk 0 0 0x0)
(br 171
(pk 0 0 0x0)
(br 158
(pk 5 17 0x7ebf0cd7b492692776785dbc6f610933f490bb1c3efa5a67978c2ba050746a97)
(br 116
(pk 5 15 0xcac7fa2adf9ee33ece8bf62d8bfc866b2c4b18220d89773c5fe98d6cac26d03c3)
(br 104
(pk 6 20 0x63f67be86e9261c78de3e17e9bb496f700c83cce2db7eccd1e77c31bca43e0efeb5b4a20b5f9e41348787c6b711b70ce61f3b8b6df911eb6b09745a5f)
(pk 9 32 0xc3c948a92c52e83a35157d4b8de478e63d03303d32cef2a3dbc0f3528bc971c536b09775e01807441debcc22781e0362dfd24ba6b171a7460c32bf275eac7aedb338676cdc5768bf674d301eaef6e229aa9846f4fb14f201a890e618f2e91f946f35221452bf6ff7ee6778955bcd6c5308df9d963397f75d8e61726ceed2e86e3516bc6065b8b3baf25117a356f2fec2f634dbd1e5d35e1e379a4222e5881975e88a54d313e0cd68679fd00fe75c4db395de2c56d837da055fca305bca2aa612e90e9645958e6b34cb849ca32ab9157f21a503f4d9d19f14ba134780c88653d0794ff6a24ec86d3df80f5e01b489e2c5951e1322ebcbac541d0697c733c5c4ad6faef861332f06a92765313dc6ca7b496751ea3410b40a07c1276b149789eeb89bb451e177c911f0db976f33aff13e59cc0f1ecb8192e6a62b48df463d1ee1e983a34ed1ea58b92ec251fa5225cf4a57c00ca6de2ae34d75cbac50f7b89ac5325d78b2ce75c6e378f92da4bfa5ab8f2c3860e89e1bc527a33dbf0c87d7b8c060e87f1cbefa5b045b7a5a1)))))))))))))))⟩

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1.H3 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal hs ha) closedAll.1
  · exact close_prescribed hq (not_goal hs ha) closedAll.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3.result
