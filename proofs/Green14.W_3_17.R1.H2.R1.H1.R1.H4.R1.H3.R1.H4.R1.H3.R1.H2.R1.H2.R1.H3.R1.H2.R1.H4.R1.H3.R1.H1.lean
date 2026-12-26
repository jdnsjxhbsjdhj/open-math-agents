import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @para1lel
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c636f3db946caf857eaf42d7dfe468962138e6a2/proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H3.R1.H2.lean (via LTS Wiki)
/-! Kernel-checked branching certificate. The lane-parallel unit propagation checker on `Nat` bitmasks and its
soundness proof are adapted from the merged `Green14.W_3_15` certificates by Michael Siebert, to 279 cells and
17 blue terms. The reflection step (`foldM`) reverses every lane, so the equal pairs around cell 139 fold. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1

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

private def cellTable : Nat := 0x100047800209e077e00189000853baee1de76e00207000fb3b2ec400090ebbad0002f3aaea400328e9ba5000af3a2e81da73e0008d0007b39ae64003520020d00013392e440044e0022d00074800449c470ce2b84719c138ee04003c60003e6f9bd37ede1ca6ece5b75000c8800251b86de000910002b800824000260000e6c9b1366d81b46bcdab5c6d9ad372d61ce6ae0015500056352d44002c4d3b4d000d1800144003d600017000ff342d01a267cd1b3c6919d8004f99c66cd2b35000be8004919865e000b66599580052c001e2001fd00112322c8400110c7b1c6498d326c619462cccb146a989800664000e0c3b0d000028000098460e0001460981800199805fe001f9000f38000c17c5ecbeaf45f97930abc4002f6000fd00110800089745ce000285c9712eab81765bcbbadd000958006096c5ae000bb0009880071400070b3acc5a1652d2b216a58cb6ac5000618005496057e00215000002baae4004520021a569598000e95855cadaad000732aaaa4002b4a9aa45795180038c001b8a7a9d000b929aa640026e001bb00029292a4400360a3a8c52945296a215050cb0a846214180064c002d49fa7d0005780070c0006e002104e9392769c4001489ba6c4f13527a9a400166000964c9318006340014097a5d0008125a961304ac99a55000b38005b92849e00019000f024a9240037091a45000672429012647e000cb0005523a8e4001d6000d6469192368c11e45c94a2d001058007e91444e001be449118003011043e0009a4390d8007540008085a15000392128440014c83a0c4310580066c000ec81a05000cb800084000687f9fc400fd2027e400152001f500115800888f83de0021c3d8f51f27a0fa3ce000c43c8f11f6781043be0007b00026800118ec3ac769d5000d28003c8e839c749cd00072800188e438e0007d000f7800018e037e0004a378dd1c26e0e236c729b50006f8006b4003e20002b000f91aa6a0d634c6b9a4360d18004ec0025c6799c340cd1b2660ee32c8a994500c980027c003ae00008318c5800114003b861984310c118e604002ee001262f8bd17e5e4000c2000fe2e8b98006ac003005b96c2e0b58007b4003685996500040162584003a60000b0001715a560ae2ae000b82a8a915e540b429c5d94d000a28007040043e0020e288a1800040a027c5193d0003713a4e0a426e000590002d1324c4000660001c258958007289424e0006c2489112e4809a23e00171000c511a4640029c459142388914a4440010e00184218858006cc0009c41905000ec800330801fc408fc2107d8001740003e002021e879800778781dc3d8ed000b00ea3a4002ac398e41f071800574000d0378dd001028007406c1ae001a61a8690da34400284338cd000bf8005e06418e001e5000b40c23040030c2f8bc1885d0ca2e07016c438b5000778001540007a0000c158558007a05414c2b8a41605180024c000d6001741384d09e2605012e001090003c09224400086001c6118458006b84410c23885000510822004a0fe00147000128008583c0ee001da0e8398006d8380de001500d83507a1a40018e000d900109800068300be0002c0b82d0621640033c158540c8290661403e09e000d1000e704a124000fc1184500045800194000e80f83c0801d0420e40034200219001000320c4003980b82c068158004f4001b40982405011036084002460018e0380d8002f80c02e0016d00042012044001f40380c0280501e0202600c2c80432001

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
    ClosedState (140 - 5) 279 (0x400000040004100000000000000000000000000000000, 0x10411000410010010410000000000000000000000) :=
(br 105
(pk 0 0 0x0)
(br 76
(br 121
(br 116
(br 110
(pk 9 41 0x6fc31455fce2161cb3b17a173d8a529ba6b170821b0a9abca56bd495ae538676fc195c9b4fa09e62bf9c5da83e90c4758542e56a6af558b5c94522f7a760f26caee9b368f2addbde104974b6c3147baa2a5b60bf5727b70c59dac141845f69488915a830db850f112f19c55f37ac61a337350de5439948605dd5020f6c5a1e72e95b7fc061afa7b4e5019777fc3966ca950da2fb817794bf20e224228af2fa90caef796eec0337c459be989488960b84aa65ae68f0d2dc7c37cb71f0d37702e23af18836155f6080dc21b1f412b9b222ac634ed65e329cd9aec6d6b4aec287285d357ab36cfb05f72fcced7ed4a6f7e4d093e193836f9c50e5750d357bc95ae33709ca03de521d6d21a464da7d0d3b5a49434d71aa6b78cb3588cba6568cadb08ee64ad7ed2bb36fd2db7c3943ef79845f7656097c23fa4064af79ed622b8794e9193e7310fd264ff26dfa14aee2d82097d63e706f9cb0f836bb85e50ac1641e90c227119aa6b927d8e95d1dcea34e1f4e9db65a9eee179431326ee05ca75e86593e3306dfbb0862d6c9b6b407bdec125b457f0cb0726e74f)
(br 86
(pk 8 34 0x7a93c7fe723323ad9d3936f1b6ad662c3576e7a531646d1c64b11d5ca44aab77080c41c3b6dc2432e577e9cc569665a84469dea61679379aca717bb5b622ddad978cb31b4e32e333fc84317e898bb5794b93e2d6da26d8bd0f934895be415c389c03c4e8f8d15213fcb65d914521a699ca8f97d32f9c5b4e7b6292d37c4e8f2115c58528b0d57d0e6b1ff6a445e4789cdb5fdda2b057bf4e558f39365b0881ba617ebf97d73cd980f23af46b6517e945e8fe19222cad2425f)
(pk 9 44 0x4f37f0add236d86fe15b99cdf6daefb28af7fddd3dd9b1d92f0da3efd5b92c4e5aca3fb2457aa0d6e18a3e85dd046b90dee2efe59cdf203018a132b13392ca337dd52289c6687b2c47406bb1b4539be4b39bd4bb80d7633046b91b562827b93fb632bfe5985a5c2b596fd1f9afb2a3a57755d59774c48abcac58514ae44e9186a5ce9c1b96634ac6e60b7e8a572f56f8cacdbe4ce38b4b6c84352e83031990f4a43c475ea61199bdb7760aadfb25386aef5d0e0660dbe32b9e037cbdea18cdff48c6f91c8416a5f63a51232a8646e549ad7ae7bec7ef90c406713a778d6e918ccb32b5ff4c7b24a37cad01911a2bc15e46e329772bbf5ef74cc21a6f19ddf7cbb05b6d0e87a7cac1b4bdef0d2aae45f8d31feb9f332f89db4e326f0d6149a334bf088e8bb9efb66d85b9ebb15a1c029ed5f0186b7bf5eaf1807c512eeea9beb71b5a262ed82195d8511d2b52e53b96bca4a8715b5d0649ae1a0b159461f3b671cb21c0656a1e5665a7817efbf79c0320f48723f2bb0acd824a3339850e24ae7044ed7308fc950e1a6babe52cda0f69390464b191599cdf01bf4475ea519ad76183a4aa8f0d818a79de543ac4cb2a87def7fdae4f35d7f78ca75893dff5da3e4b2b497b2b64ba1ef196c25f)))
(br 104
(br 188
(br 162
(pk 9 36 0xd764d0e2a8f13b1586df6abdf7059f3a1da0b261359d7673760f0bde65650e5f9deabd15ea886539becbeb2c299de0868b1bfaec98e3150c9c43687018f6cb9cc536a5f8bd7bae4463343ca90131534968368ed6d2b2870cb6ac50121479e66fa1c4cd9849b652ca6131cd7099bbe0e7c73a2f5cd70d9848efb088cc167162b2601f62347c266fa3d8643372d596db2b2e740162824165396c66c4656504beb6541f47edcde62a685e0968beebe2398e95ebf43b3e391526fb155d5e84cdb7e9be2f25a3bfe2a1a012b08e8f30a464179b6c562fc9955f705e617995422d1b7526c129c2c91dd7a91ae4ef6db794e573090702e2f2abfe4b18edb1b3dd3e85e87b7c0d71c16581b37d07cef47011519b04a7b76ca7d9de9cadc566c9be878cc0a91cbb98533be1b098ad96bcadf9c0b35f689bf82fb8299bf7d91d1f37c3678a6ada80e41cfb513dcef31caa5fa1e3b0374c6cd9f21e8b3cc069757df733ad764d8b82472fc01b145ed2d960b4516d7b783)
(br 182
(pk 9 32 0xb7031fd7a713d952277db84eee7ccb35750f0889b818fefd48c968f8cd62ef9bb8447fedaba87b847f1ee98b747edb7ca7137098fe6f1397e2b77db56bc0dc287946539f33093c653d9c42dd893d1f43d3977c3c96282d125397d6d4449bb8453e9f31589cf173c27a48f6fba603e7c3fb84d73dc7bedd337c1fc4ed737766af5af209f32afb74caeff87d3c55d3d9bf9f8b1084cf3693799d77daee137774d373bf45a1e45a1e5e9731d631a33e8fd204e3d235e57a2b35eb13bf5e8ca32057d86b34ad1fbf58adf63a3f83b0d479a6f7ac47f29e49d547cb8193c928fd774d5de708410cf6cedea568da32aa64d6684cc72db7cde01caca5cf337a2c9a4b4e566956051beb6e700eef9074ba66eedae7ca98ca5cf301ddf57d5d394dedb691fdb52ac9acd0173cc764e3c2fb71f80773b9e63b2606c583)
(br 157
(pk 9 38 0x21f792db7c36fe62891de51c6c1e32a1c16cfa5313b7bcc74ba86386f25b67cf36938b653791d1e2f7bcc73ab69c8786c82d34379726e98093049e6f29e2d729dd3ecdcf50ddf3ab44d9b49abafb5acd6d39bd9f1313857ea6aa6cdce9079d4a536b44497d6d3821b34de2702b45433da6a8767e2d25f2d4ce951738aa8f05a1c55ae77a8600e84122b058a819fc04b4422aad2f798eae81436a185e6cc0afb73b6cf30d81a97cb3795af6e0256e8b2f37b9e4d7095d8f20b69cce86b350ed2054d5e51f770b9e289d55535795ae54fcd2038ab85cf6d47ea19bf14048f23868ac82c9b2d6ed70121e05c5986af56ee7e4d579bd9a413cc5b53eb2dafd56a22ad0c763edaecf9c4c70d13e4c1faddbe37c061abc90a2bc88de34fa28af4ef088cc762255f43ecd31d0e361fc7f1602157d9be0317addef50c4e1a94e1e10f3393388abbe8b31de67bc4e1b2ebf)
(br 202
(pk 8 28 0x4dcdfd287490d8db3cd374fa1147fbede28ba63343dc253ae43915d9f3bc390ef113cc6671216b4f7e1f4d35cb2ca750d9f2f3ef37aa6afa4e934c39bf16098add63036f458219668767cfb8e5afa79c114f0d7d3ce92c34b93dc27ea6316789e6a198eb9116fb8ffbe63ac6a1fbc0b2f1a09dc2de21fb66add8e9ddd49ba67557a7167d1f2f7dc10d96569665737cafbec55798b2798ed71cefbd631a3b)
(pk 9 46 0xcdf09a4a3ec5096028e7b2f74d4308206fb7dd3513809fe3f0990794ee9bca1b70c78aa546524660f5f1456e8af4fa1c9077fd3511d1596ca70d96654bca78c567f6763f1980884391f8ac26f294e052a4365b870b6ef818fe541b47f0ba658d6e1b0170bca5489de9ca76768774cbcf6c56f1e62b57d636280908b17988e91958fc03e41e49329d8a9aaa6067b92dd327855e41af8abf40a5a9668f1377c7e4fe110978d344f3192786addf764fde09ba0966c1ca97ed7d234b907b45352aae4df98eb143c96357a92ae8227ef2969c83b652b59acb28cb677b6a53adc326ccb2add2e9ba4c79af9f1df7980efb8851e3f3bca7795f750d9f178530e4cf9c466a19be1ca0bab498faf46d889be871f8cd0f94edaa3c555789d8a2a19ae6f2ca8768bd51e548bc735f25e96bc139355fd2bd158bd8a2f50a3e1dfab13fbdf161df0b3884c0c5e5bd163f77ce21df35243ceb7af63eaf9dfe94b808218cc5e9fc7f0ed72aac6c52781b9b8fd5f067be83e5552614d0ed13be7e4933dc3642026392d630329d8a344ff7ba7ce0e67e5e8f2087d6915b3e02328fbd22743b9e78b3ef79bf4e42a7e47c54fe33249c4b65390bde335e80a1c7eaef3ba6c56f6b87f47b9e03bec4ed2224a9239be21cb7bcf148caa5b8b022e29e1e3a5c291ba65392daeabd1f5c8bc668f37c2692f98e354ff1391cef73951458dec53f2d46ac63b)))))
(br 168
(br 162
(pk 7 26 0x3b31cd92db265390bbe9ba2cf77fc96e74919f476159a3f5b8dbd380f0480a1c97694381455f6c46a4d6ec98366fa1d08175e44d239f824f701e030601d37629be26e047ed24737e0cbb92c34fde1986d316ff86dfcd1f2ab9ca720ef4ecda9333e674198516dfd7107167525dc718d501e4b58d932780a870e3ed431137d1634114a935f12ab907b9d)
(br 182
(pk 8 22 0x183b7d1ed735daf4bf08ca5733ac6c30cb15ae1d74add83af5fcdfad7b162c6ab26977d95c0767295a49ad637aa3ca701e11a70a08e2d21adf02b3e654d60247cf80f7f373b356e698f4b834d6a98aadceafb6fb160c01e177667525dc96cd8cab1984cf0fa3fa3ec30baf843d1e7333ab19ec974c5a57b36355f69764c492590a5f8469c28231dbe691ac34861e54a4602414dd2e0f735fd8cad27b66c955343d9b83a2194efd5b8ab7e0cbd1fc049a474dcd6f79d4b5125952da89d8893d9858617f7)
(br 204
(pk 8 25 0xda49be69255ea1e2d4ecad2a49e48d24aaeacad279debd64d2e411a3850bbed9e3f01d8632adc5602551537c25d23f2a8a9a51ee1bd1962c4afb6b8240b4782496410135a3fc27895a2a3432cec0766d79669d56e09438a9de4a47286cf86a1c956e2a098b4bb2c078861e29da50f1e3aa1d168f7956ecd7db7e0ebef78555d4399e7b256188b0da3d9e039ec7e2a552537ef4a92bed72ac0af780f588fdcf3a8242b8259e9a80e557d8aac51f0882d8b2cd0f255e9d49fc2b1ba63445a3df675156b9ac4ec9e54a461bd53776a294c2605c650d8ea4701ca947aba1b358249a9f59bcf916fba187e55692567cd6094385a2a34d83becf76ba1dbe03c660b62c9a359ed16bcb36e5a95e6984dcf2cc227b82442350e670b063b)
(pk 9 32 0x837094e7b8caaea4b14123b77d8687054df8343e7cd95269765809de6795c22fed8a6fa3cceb7358c9a926916cf04331f48097a6f2f4421149d7a930de84c282117a5bcac3ab7b59529767ac6c510a78efc5b48461737c05fa57870de3fc5952a867479bf1694d26158d6e9ba4ae4362adaeb83ac3e2b5e6b794c72694e5521e542602fd3ca33f0e5515878e32684d7927803bbe65b0e5535bcabc8dbf4050a6eeacef2a4942a8f8cd8ebb320e05dacae3339bf7fc077942671212abedae7dc58aa42fb3a8db2d6e222468b5e61e5c878f0ab5ecd86c0754d16c1d1e5491caa4a048a9ac9b7a5a77956efb6fc18328d9be8fb0d7a4b6b9358a03c0494fb26c5aa6090ab3b238f56f8cc2209153aa1dfa565a763a5e816b8173f33c58b06571a398c91ca7479097a679bc8ee9bff164b34bcab1b072381d9911e2dcb43ebfed72a5934b86c71a6a6394e925605cfccef5e8d010fd4d0d2b24f6791c078091e1aaa2a17c35f))))
(br 218
(pk 0 0 0x0)
(br 176
(br 162
(pk 7 28 0x59befba5cf31543c66ae95c56e6d683760f6234af65a7d0298ee71855d62935250f1fadd621f474e8fa728f1964c8396a4257fbaf203d498684c0a3b0390d60a5cefc0ba21b2388af4f5254bb6c9e32cdbed6e1982c5e038da2c2a6b50d9a0308825a23f26addbe0ad1edf7d8136f8bc7e3637c5ecf845824f60f157da3e5c7bc980f01fbc1907b9d)
(br 158
(pk 0 0 0x0)
(br 182
(pk 8 25 0x1c2490ec5ed7b45df38adcd66f85996b2d7a4ae74b98e708bc856e73a3c5e5b2a56edf16d62c1ac6478448e61048bda2bd024545e29c16470486c79bb9dfc59ce2a1b259a1ad1f06fb04985b6df06a3cce02e787d01cc777d0606970abecd6b1a3c419287d478ee1e57259cf24cb5d5127ab3bf8b194ab7eaaf77ccf1fce12537daefb3590f164d6549be354070657739ae2f8fecd9ad1cfd7c9205049ac9e756b4c2b198e1370bbe2f1be2f47bbe77f16c305e3fc5a493ccf23b5d860337cd6c9b9c9195a4b57a8b6dbbe65ab93a8fee74baaf01c19df9df13ecc111790864b358b2ce2e70d6bc79acefd930432a49f5be31c0cc9bab17a46cb37e4a5fabf7)
(pk 9 32 0x2602c303af8720a86c7f70a482c858a25bd73beebe7b0299ef79bf1641e7bb9d138c93cd603c81b843626bd023c22f048724a2ab1a3dce96a889139d4f6bd029bf166382ad1e79953cf036bac6fbf3bde098fc0a6766df61f84f845ed446f80d1e94029eb18ecd6346fbd384d96d71fc6390b2c7f5267cc04e2679e62f73ab28530d6da94e1ad7adca95e8ecef093659b22f3d47f65a7d73d6edbef8a2cd01c71212db5111294d57ae373bec475f7ee9a6254583d9a6cb84b327de494db3cdcf7df99dff2b4e2bd7d8a70d2b4e2bd130cdde112cc564f01d9a63b9c6c1fd6e67f7c6796626bcb35ce779cf23c787e3494c78b084bd4323e1348c0d9ae99df8f19cb82f0da9928a99f251531dac9a15576f47ecd5bbedbf5f7bc2a539286af45b2515addbed453e9debc80f45b1b8cc263f05f9f47807d8dc10ccbe65aeaca943e8ee59ae5ce97659de1abd01a5350c94221791c956ebca3c121b1604d31ef9de1a91a532796d537766aaf5e407b9c6c0ec224ff56fd7c4ff783))))
(br 274
(pk 0 0 0x0)
(br 204
(pk 9 33 0x19f458031543bde971167d1f06b198ed72b824d24f01a620b794128f439deef8069b87e09309f333d0ec6efe687d49b5e5747f04a3ef5d38b4b8a8ca4f013077d80a5d1f07792b98f5f3dda26fa4491016c1ccf018d8aa1ee9b2d4301e47254b909bf064b58c39491a4550e4ac329dae3f89abbc7f1c8896b43ebca03ef31663afcab05e8aebec2b3f17a50e8f73a6b7bc0522033dc649e0cbb1c29b3bca4464f7830fd7e57098ec8f0accbeffb5d3748cf99349426026cda2e72a51e63ac7a4df1a59e134dc3c9df80ec1d2bc7f77d5f2fd6ebca3cf701f0641b9d1e94c0b8893dc964a5f809cf2eefb0cc7708189455a4127f8258d3704d6e614967cdf43a0d34f77a74af526cb6895d2e0b048fc061f90e1f534d36a24b41f0f2e995d1ecfc8b3603916c1d5f5b8e697739855f036bb6a5731c552803418536c849b6a328760185dd36ba8603dce090c1fa57a5952ff64a8320e1264d6a236ba6da824652a51e879102894069be7d9b2ba3916d747b487d0ed9fc1ed)
(pk 9 46 0x1de9f406d9efa621d81d96e9410cb550fa0d8a97398cc93a4d677e2a0641cb374db54594367f5c2a098701ec2bcc304bebcda892c10ca954c3eb0c8e4b5d59df84df683e28e97fdfcdfa5694e6a4ae9737c2d22d2b1d4dccb4ef1ac550e4a41ccb5a894e6f9de8b60f68f9bb4517db5dc2c18f02a4af9b5ee12fe2c88cab486539be4f3bd313146f5e818b6824b5549bf51e83eda952e981737c4142f0e5594e65aff92de9d530b6c9177901f6375462befd63bc98e3159f58d23411c63331cde4c5297d259df8b1c582c4de62da05fca77ce51990b445167c3eb3c73a2da6f21f84416034799c9a4f12f6a6269a174167c64c750c96fb013f2826d726e9526577e8262df690dd52fcb6988ed25d3ce1585bcc727503fb7a177956ee137c266743a386455aed7bf484eac52b99cdf2fdfcdff74cc7048de5f8261c97163541a9d7b7af50b95c396b99c27ce006de5f8a95d2bed63629be0b098ec9e00da4cdc0daed9470e4ce2a872574c3bed183addfa958a4782455f6754381c18df12e1f7aae7036bba60942e5700d376bb8495d3158f76ac78207)))))))
(br 110
(br 196
(br 137
(pk 7 23 0x870597642b76fb5a03cf727c9b756a4d357fd1727b3e1beb95d87656a7d01c7ec50896d084cb4ec6e6b26cb348ca835868b01d0f38aa60df28a4220b60b3e37c16056db0dacaeae887c5de53595677dc3664fbed06735bae4eadb67c2d35b05868557946133dcaee703)
(br 186
(pk 9 34 0x1062cdf27b843122a6e5b4c5e535c945e35d9c6b4497d2b9b36b2bb1289a6f7a80da412ce7cc0a2f0125915766cf0d3765ae32dbcc8b4dd6ff709b9be9e37261cac3d2670d824969be9b94e1a922d374870e83e05dff58c12eebec6ab34cfa45ecfb2db51fcae2adefd084f39bb36673c44f7fc5f16091c22f7fc7e51dd86770bce2c05acfa79c31918171b5f39cce4a067866fe4d372cddd7086c227997d15ac44dd15e5f497c20394e918d3959195f72537d536193743d532523befa6ecd24a4f6b91daf58a2f8fd3bbee03f38d384cec348c7f349ed9b45f0292cb37fc64074862f23c3821becd26761ac4a317b5a9dc55af5cb9de527c9bb849e507c10c839fee5aff91c54aefd918d0bce2fd0daec7e1ae108a502e539becb6bbef16bf0bf64c5e7b2dc0a5f9ec5e8e08643d86c930c5fcdad6d5f7e85c6a85ab1089ed349b01d2073c3c99e6b745e952faaf0c4220253eb8de61239362b41f278b2053dbfe2f877ea9374cb32b92d66daf01c4f22cc22b016be925a5770adc4f2b97a5176561305845168793c0b9364a918085a799ae4d3782d29c258dc83d631649e4a7b0cb0c364a130b482d78b52f91f48bc682d8c84c849fae6f9aa1e0b658456e8b116c9858ad765385a91ac785d3439513596470282d164f09addbf17)
(br 151
(pk 8 27 0x33f370890f3216bfe1525e4ccb41b8532d9eeb71fd9621e1da6e357480ef79879c011990adcaadb112292b447bf3f2365976df3dc260dc5e53836879a2672ee11358cd76849b55e7b9be64c36260dc95963b0b5cf065770bee1914e32cd8daaf11d3ddfa02c3337f73148e4b04beedf41f2a8b35730df6572a04466c33950aaf11d26cb53dc04320211199ca262cf9c918082c66f320daf0130b84aa7c6855061130dbeabcaecb17841aa5864d2a6f23815579062da87c299ca599c596c1c126f2692b58df3ab6bf65768b873ec5c1)
(br 200
(pk 9 30 0x213cc7b238c123c5a1fc2789363291737b6a093dabe5564c54fecb6b8097b346b8bc7f2a0590b2c8ebb87bf99355f2ccea029ba97d3e8ce453db5c6dd59530620e2fca385ae21c3756fe6d69078b95c269b8fef7954a93a94b44198326d8ebab45f7fc652a51dcae72b459609794f6d6e708b849ad08ac8e02bb07d8a62ee75c68ee6b2b48e548bd09fc37e024fb26a9b9e2fae5df0dad794325f851b6d82539a683ec1c8a32c5149fe8330cbd09fc3cc5284bf02eb883af97fe58b0d79ec531773b6c561645d1cbb8218fed725bca6b1b757a445c54a75dc5a50566b4e55d26815ef3e65b830a9bd77a4b292dfa421f7a5af2a5ef01c521716b974c653d99dae0acf335816bcdc2957c6caef28369496888fb22f4ba657164ead1669661b64d72a99ef5c8a5535a6e6680a03bd4bb2aabd16a5f2a49acd4fbae9bb0454c9a545901cd592d0db073dbca8a1826b33a4ce8e55833cac360b35b687954f64704e2cae8ee2f4adf)
(pk 9 37 0x438bc348b64cdee117868ec83d9e4f6cb3bf0ce83a98acf98fcde1db495126bb314add5d57d8a0da1c570e2e0d7bd0ec9afc5459361e0842341fd0c5b1d795230fef345f3dc05cec330d16cecd438caaeeaca3250de05191a5b34858173c4a378d729c99d01cf67f934ae676d8fc85ae8763a38c960e2090b028d032f315b2c2cffd29c96dd31c65dde52595c94324257871b2a8321d8d904b6f7a6eafbca919e5db6bbf4a249582575dc588816ead96db2a229048a9dfa2c059ed6e4d6da2ee4d66fc5e5dafcf760b2cefc57480488a726fc1664cbbb2373fcb65f8e6bb14a16b56f062178b82454b348d960b19c34b302e08cd4becce8a59e47e47255b96dad794ff3dd2305b2e0c8dcb52abee615caeda4bfc98e300e4a54452f286c5e59b2d93576f8649a3f0586cc2b95db847143cf679a2c164f356328fc0a594c26f61b48cc68a997db645de57fd83b5e4d308fed22f8734fbc8b86aed863345bd395672997ca90464f159ada476fb95458aef8436710cfdd6d93c2c2b8702ef195a169c284829184184ce22b170b27a46412b4b30437e98393c26599ee1c95a25579b5c455788be6de57d8bc568399dfa1f1aec662f32abd3ea1e472d60db6d2a5f34db8fd16693567b0f183693bf7fc5eb7629ecaa857219c684d3d231acac8b8ad292c247da2d7ff76f87f4385bce38c21e64ad0b4f348d0e1361b9c689411bfed754ca91985a878fe8befb738359d9a118b0c85a33395ea5987b3fb862cf7738ce36bb66c5c22c4c45beae9f)))))
(br 188
(br 137
(pk 6 23 0x3b4698d63aa989c7509952a8fc076b6bb15a533dca31b412a1966bd4e66e13115b88fb268442bb0d27ac416d102a86c1cb63f60a72cfa3df6bd6fb15cf068b)
(br 182
(pk 7 40 0x2132fbf99eee9b2c04549b88bab3c4a37384ded5b8bc10c122daabcf753b20e91bd57a56a772b9df9664b2ac7e05011386859e1f3bab27d20bcd9a1f5c2cb0332c4edf1bf0614c5742c35c277e78adca348dff1383207ce14cf774c7ecb419bf1ea4c7b4799695c4ef1bab0a6d13c49abb088431e6f2fc562f709c596270337c35fd981e0c30a1e722f4ba79f)
(br 157
(pk 8 35 0x13596023f93ca8bdc2d1479edd30d73a8636a849ee5ae70adb9f374c351e07692fc3fa1d1e7b22e1acecf61379422879ab597fc4e1786b9d541a552b43cde21d8a062f69ed4fa3161c5e075d85381a3edc8fb15a4567e361532aaeb6a19c1d4996affa7d754ad8b9ed0e8f2ca3f0196ddae9a86b70bd634eeda8fd6e17f681f88b6afb09849547aa80895d8d6e2f3d9ee0b01a1c0b9a68f81dbe3de2f43c07438499d410cd599d7e91ddaf2a12bacecaa4743ee70437567b6792fcb32dbb44e50e1dd3658683596df2bbe53aa79f32ca8f0d22f57c3686c6a4da2675d9844b30d74d9dbb44eff8766f954be862594ea4711d8aff86fd9ec7b156ac158babe6ff95ad10e845f1ecb138b)
(br 167
(pk 8 31 0x10469c83966025743c444e23a9a9df9ab150e66e3f526cec695f8e101e2baa0525bde5dcf101c8e2b3984505a8bfeecc9b80ff4038f26edf42e9aaf3dcf2b0c628e4564b47c6cfcd07cddca939b5120f08b1c8594ec99cd621115a6e6ee41ed6af5ebc28f0c8ac4e7150cb30d819863204be9eeff8362ac3fd4fa1d899548769029bceaeabbaf284d1720954044eabd620dbf70cc984c2dd3798f31fa2c03f7a2e03a3e19feba6b17979c8b9ca42918091c8bf7d952c50434dca7e174c54af16bd3dcaa7373bb543619be9e17f16878761edaca7af454a79b8e33dd1e564428fa9a6a55012f)
(br 152
(pk 8 29 0xae899e64f57d6ebd47d8acb21cf685633dc61a997b35b5378fc4718ab74ee138b0cd532db6ca71b2fad1291a3b952e7378334123e183627279ccac79dd83796394fabd1bcc5439848eb1a09fee70ed1dc9a548fd6e8af112db15aed0b5e0ac6d1642bb113dc43b6c9e8f8e485be13cc254bd456db65addce39628440e9151162b012d3a0f89d232597e39669e605cab0ed96114fabd6bc9a2c68284f7e1)
(pk 9 35 0x1868ff6e10d9be130280e974de51385e1b8708764c0df73737ca741f1a7028a254b344e9a8abde716d3a1f74de567c9f6db8436bb1fc78ca6d844753cc9b9371b02ac47f3dd1e02c37ab3b67d1f49520e4fcb3247ef74d35003370de979456a4cb341f676e9aba03bdec34d4bd8a7b1983ae96d92d575ef48c5636cdc7e5b66ba627794a90280ec51786e1cd23f9eec565aa6e12ade1557c2655794c52aaa6f2abe7f06c3ccfe1b19b2c84cf8afbd5337afc5faa78a54bcaafe908e7b37a13f99055f628bcbebfe0509aba3901cb31574e1cdf0f6fbd22a918ff1f1611c049ab2abefd0d9e6b71f804f3703215f8ac12cfb7a4be87d474ff0f228a6adb45adc7e337946f8f2780b69d8aaf821e974c1cb14f64f43def6d3ba67b966afa3c05fa57872af38552f78c36d6b35b56899d3793596e723908390d858bec838e51e163cf0d2bd3e876cb5d8ad7aaf845af47213dc10d3515d26f8cd8a16c766f84cf361946538b69657fc0a1b5d8bc3279b9c9b9e62f45787901caa8ee8596918ac37b0cc20947aaf33a4109b3f370e5498792a8ad96fd01c2c03763ee6e1b5db6a61028b22bb75740286c41fb4a605db51b439098c9ff372a8a21e549b2c44b1a6ec360e87aec5b53e8530f2054796ce2bd6fa3b140cd21ce6e1b01cdf45b0ebe2dad6b153501ca0b5e558797ebee197b0a6d6815ce6fac603e8a13dc8f45b0d1c8fbd1789caf9340ae7692d91d16c332f9ee51b358a114f87ed))))))
(br 204
(pk 9 31 0x39b9bec9955864dd0ecd709be271780c54aa3b32d67947c9b8a5a4ce9bf820df67f5d827b08824161ce9438b255179ab7e80d235b8f62915076034af1821b0aaf8f61d9f3164224ab72baf75d0e5605c55ae8d72543e1b2647479545e035db2c089fb49b30452f79295dff7ebb52bdd3439ab179be09baec1239ec4e1ce937d2bde548c7b87356b76bc3f97936662c1ac37372b0982d1e9aa2d6364cd7709ec3612cdcf6d776824acfcc0748172a8b26ac5e85c9f0e4681ca434dd5f6bdef0ec9407493cd382fd01cb325a57358edd28f5eb04128780e4a872935c69ab2a8aee186d4be55a86db658fcb30135a1e06b05da2b6dadc761b5533a753bf03e706bcd5238b4392b9c39d23fa6227019cf8202cf2d11ae870e6be03cf774da283e54815631504f69ad7e347b5ef0d13addf641309ac25f)
(br 212
(br 176
(pk 7 25 0xad3085ab108bd4299c53e8fe18876292781c9095f5d1e0b0c58a4723d9c1254a86169b2bb37d7a4780e090ae048e611792c847fda086a19b2aeaf40f0d1f05bf6a0c76065386d16bde70bc07c261a3cd6a194e594074593cae2936ab1af43914becd61be7708d3b5579ad06e75ea72b12bb5c522a4f08a2c25f)
(br 151
(pk 6 30 0xb7e5a7fa3c043632af4072d513b26dfacb048c8449be899c7ea9a0cdf7df95c03ac60b61aa61d9bf0e538a4c3eac65fbcc020755e5729d9782e13b45425f)
(br 137
(pk 6 25 0x3e62b358fc229c936ffac4a35eb6dce1d825da7509b058a3155d8b96537a3ce64b5a275358093f60a3d5d3ab3e2935e19592ba3ee767014dc3439)
(br 167
(pk 8 25 0x19d06c54262872abc166174c0455c241952e13e64b454511c6c1e2765958ebf466a980986871537c5e3973984af634f1a4726ba86616bcae2a8326c6511d5c6e9bd4dfc57f363a419bc54acfb2f0a721d7c31849acdb0d9c4c0e54337824ae678b20dbe0e70d8eb5d7a7e35f0730bb4656a2c574cc1e101e28b1d3f37eaa62a7982be141969d57bb59326b0c25ce109bed79bd0c2382da66e04031e5729)
(br 97
(pk 7 21 0xc8d6d78da97c9b165e560824041ca6eed35b05a2bd47d0bbca4f3cd8dc075dfa794363f47c166b43d824f93cf30104a6f0643d866ee59bb366d96b8c9f7ebca8fc792d01c4f5896d867127c2d37946799170d9bcce396372b28f87)
(pk 9 47 0x35e105086d8ad798a7528d7a4f26a6e29339526b574d4a3aec2d15e19a62c99a3204df26c222af283b4a2515e83ec28174fa4b29cf989e136b25aa7bf4fa562e6694e185a9b9e6b720e698440e4a8101ecb164ea8fbca3cd6e3cdb5046c1de5774d35db2ca93a8456e6fa6e822cc5e97f374d9b7e80e10e19be293caa99e6d6d41f43e54483a579ca9ca464f92d968f97ea18acac8b2d11ff158dc8e03c04ea1cb395cc32fdac152298bd22a22483936c75d355ea4c6abf992cd37e9663fb36c98acd6570d9faf75c1bf9358e2e4d99d7fc31378acd62682da4d7cf9ab1bed66f3a91fca9b887956294e0407c183ca862d1763726c88c24dd52ac3133a03dff3aa6e09d26f23808bb02d79cd16f2b5ca709a6ec6e4d80f3a95526e9b366b348ac053701ca4afc211e0c6be29fcf9916390d3ae429f4b3c50f3d733a39a42dfccf9af4550fc3348c815b95cbc00b6f0d066fb2d7643a46714eba0fbb366dff04a3ee11f8be3c668e51e29011a2c98e70d8dc9e4efc96698bcae17e098b5ebb48eb193506395da7f2b2086571e5676937986f28e43ea0c629f87254ae118ba3c528415f296d9b01c3b768a40467c301e59958ae3f91cd6e5f28d5d5e8bcea837fd356b8338bc2543410c521986072896372ee03d350fa5b0edda5f99a543cb36da98422ffa0d7a564a33ab5d5d14c5a7a6f0e083023fb5f3e547e428b61bf9b140730dbe03c1502039bf1eabcae539da53b4a3cf31a7b51e0b3cf0d5785358d96528fb262fc1))))))
(pk 6 18 0x185051505b486887b5d30133a097dc2b7305ae1b70aed23799ab0cee7306e11faecb62a021cb0c1d93c1b96c8416833dac7da0300c846834068fbb425f554dcbf)))))
(br 96
(br 188
(br 157
(pk 9 36 0x1b2a246ee737ed65729c934f12d91cd48ca8750dda02c50b4bb5c628b2d23b0bdcd8dc9e51dcf9b3c8d39df8fd83a863265f6d4dfbf582e7bcab70d869aea189e788daddef5750f76a5c7f35de58760bf62c179bdda054bec467fbd46d26b3cb9ebd23a9dbca21f5e2f0bfcaa3a65f2fd0f8b3de3637adc047f01ddf02d0d4985a3e1aefbcfa8716c98779685d5813ba9abe55364bf138a2f28fcab1d3566fd727b3c5430d35e470d0af5d8dd626fcbf3dae44e59b6d438b5b83984c7e17a450c2c5634b3574b636971fe1dbb43ca1da12a2cb5ddb16c75729f4bf48d1f0d813a79cc26543612f4ebd47787110223f8e6012134c5eb73896d761b60e56e76b236bc6155bbb45e163b6797eb9e1b0f6da4633608180654d6e4d6d90b262a8d9bf589d5ce3fbb48e768185a5c8bcb06d9666599161a71049ed53872d98211031ef9)
(br 162
(pk 8 28 0x27a1238a8848e925605d7acd8760bb35b9bd76c1c872a89d3938a6eefb051692017a93f0dad47db65e4b65b5c92c301195d85e874ddaf3e61a56a3ebb65bec221238c4edceabd62471588408b0456daaf6c6d7b147fd70fe8e87cf80443ae5a72ee38cdddce4b6ca03bba9dc0ba460ffb5c32fc351f3e65b4fa11438348ed720f9b8e4bb30add3711f473f8250e7b8fd223b48a9a36e086a4cab2ba1f497eaf5f61a23aba548fe2a1fd84ab628c2d1b7344c2c9300f907b97da24926d69666f5da3b8ccd367d355ec78fe62f9b987ec92c548ddf20e086859ca4b1af178126a5cf173ac677e9185e1daa8c2354ecbf36a6134da89449ab43e9dc343973aec96674efd397eb6d2377c5e8e87c32f5a240a1a169fed1d25f6cac74ff2a95695e02774aa47b735628bf51e4107613971103)
(br 165
(pk 7 25 0x7d89d0e7b7bc42f92db0d76e166952271981b9e0515f03157dbdf7a92f9078fcaa38572f786df227209c42c665d82f0d9e5236893d8bc69df803697dbdeb1198fcaa1a41e164b2b576972bf3addae70a4905df43b0c85fa153f4b8167f20f5bbdebd8b1347db855fa9aba4d1fcce9f6840321cfa2dcf0985969cad25a5cf17389ce11ad7c1)
(br 151
(pk 8 31 0xf961a1c9adb27c23978a89ce11aca3efb089349f1fc26737746456cfb851db6f9618ae92a4664dd1f4913b9eaf8ac3b7a4be2df4bdee108b2ddf1f95227c12a8595d2e0761bf9109462ffa4e24f8a954042989d5360ddbe52e2287c661bc96918cd2e2b268ec4f87623a65f0e4d943ca37e8ccaa721bc304496b113c926e2a3292bd64c7ef5198ad83b15c28f96636952b1a86261523b47ca1b0c54a9b168919aa691858d)
(br 155
(pk 6 30 0x7b139d4857aaf91daedab9c166bafe6f73cbf794c5097c82b64c9a02e7497cea5b559f6ca050d993471c6fbf13be51f774b69baa53b8fe23e8ec2c5135cfae39d2fd)
(br 167
(pk 8 27 0x45438b1f8153bac5372cdb53c59daa6c525808cc77c15f6fbf1c6abdcef2e19d4f6c98da016f57f9cd862236565f2c122df23348c3b27a5daefd00ae6331faa6612395920ef51ff2436eabde276d5f202b92ab5d3e27a5ce21ed534fc3c4ef92a9ca390e2a9b052e1b0ee2d088243d16fb0ec6a86c84ac926bd25a3e0d9b29b8764128d0f5eb04bf755d39291887caf7a5df222152d65d31591c669c8a9ec5ebd6d5f2c9ae44ec13980a7b448e378def0be1)
(pk 9 33 0x26417c8cdb6cb63a4d47d23259fe6cb5efe7175ea97d72ea864daf5b9042db6332d392dea4d8baf5970f13bde9b9cc2469eaf87933af547cff099c4666f2d525cf0b3bf4e5372a41ca6e1db3e2b472c687e28218a3cb2b56316f28c34923a7d8afb098fb6fc719079fe7b5c84c9e146390293cefd9f1aa6f2b2f9649a2bd47471bd4ff0991f0d0bcacb15193f89ec98fe9ba465b258f7abed79051f0b659fbab2eeabde53d84c32b727afe5b6593709b2cad1cb3e5a73a90433bf1997779557bde9256158470cafe2be415fdde8d9621360e8b3664f39a6ebb13935f2b762864fe78b9f04731f3249e7139b2cfee99f325b6d2eef8c86d1f036e137bde1d9e2d7bf4a3164550b44aaf38a464b47cf9ac525b60fc27c39716fb0b66537072b119756f7813dfbcaa763f65a468f81cbdec58b01155bbed0f2d9ed97c2550b1f6160ff5f27baa7b017d9c28b5b9edf61684b4eeadfccf113e09783fd3e130a8bddd5da13e6e7becea78bf9b0436d7e9304a184c5e3f5babe17f2b659663367cb2abefb5c677e4d8b8e44eabcf10daa63219c1d275145d38b4dc32fb2be8b9a62b2085705372cc657b164b658898633ce55d7)))))))
(br 196
(br 158
(pk 9 31 0xd8a96e4f69152a524c3d9668556ef28cc36f527e0dfa03c7f0e3252e1b06ecfbf4e62b1725c37ce0274a0cb69b876eac6d20c68724d20908fce9d964dc47506043397d20f0fa34e78966549b69b986ddcf0937e92d1ff6407b35ef7386818831b0fa675b66173def208be1c2da633745cfe1ff085b0170b96a1fe485d30b47f2a9ed3748e48592c9b2ec616d459389acac8c935ef0e5632a3f2502aad831a9770ba64b2ba2e7b7abca2b5d32595c9596361a5ade56bc9a359f669f99bf74def3d95c564906670dbca4fa487d25b6d9af7ba6472bb4439871104d8729b934af6583b6a59aba7b27c4c482593ab8648372b92da2db43eb86b8e5fcc654ee75269ecaaf7b9e1a5454da5f6e795c9633eca4bec6e0dcf173a12213946c8e7c93e48e21b23a4b6aa2f87d2a8794d576974ee572515ca9ddd8a7b279f64f0d2f6b8ec2b0e01bde970069f0edf7d95da6a5b6df385436473d93c05243f710b668fe00e8ee9a9ec71e91a73e6e77e8a24dbe46b8249a7b28df21b4c74fd869a6a4c3c92d628bd2e0727b628fd5327eb8d49355d7d97ef9672235c8ca1a0b048a2972b17c3)
(br 186
(br 202
(pk 7 21 0x33fa4ceec8470126d6e08a2e46b1d3172ade50ff01211fa1e6cd93199460be161935339ef495973923031afd124fe0370bb2110466f0569b8b0da522e1b43c7f2557d39195d32390bca8b4ee6b378bdfa8bf0e9f)
(pk 9 32 0x1305b0c3315252595cefc9b7d8cb85bcab1aa7fbf4ad35ae313da4a333a1d632501b3678b1d048cdae0af840586d23f25bd4062677e34033773937399a70c1b8ca6cdea03d0f85364daf19be427b5cdf8698f3ba6cd5bb6c5e4391cc30a6329adaacd814b94b9c41795c66977da6a2b3e91c6d78dce3f28cff4f8c9bb80f43e6cc2996a362d961786b2db6168fc2cb72302e0d9f32a4c2cf815860380a2c591526f61beea6c6e87cb65a80407373d88233458110593c66a65592cff01c8e576bdea15a6a4fbd86b119b9e297e1194acbe43267014bbd4ae2b3fc8e9237cdc9641031a01793e12acd04d23868b6bb4d5adf64b02e96bc44d9ac5936d86cfb73c663f01ddd23e1b9c6b1545a6eceb7d774d961993c36d20920ef1bcaee934efc0325765b74d9695e0ddb924a92784c38b4bd9030a3986329ac6e41e092503616c37ccb6f9ec997c078fe872177c8240e35dc5ce0b197c8246685c9e5b164088e086e71aac1e024db9eb1b5c12c6e41e4b43828f192808cdf2d72133b9d936dd9611d35258b676d701c1227d3471addef48b7028c2b195303a4bedb02b1bb2cf6b7d743fa469d9b2bbf5d31452ef9439515325ec8a2870ffaf02b1b9e2e9adcfc6b836220dcddc88d7216935f62785d4c8e7db3603b5daf04a46f64b3c44104586d702bec64654ee1b25946610b417533ec12f687c8eb1e94b8d0c2563f0082c7e7cc369df485a1a5f17))
(br 151
(pk 9 34 0x659d50e337c95cbf075d38782fd77405f69b8aac13662ba5d270da8a6eb706cd6bb6db0c69c97096cbf1869f6a5374a687ce57a8d50a6c573d53028b2a76619ad9f637669f9b8557a57b9dea5fb14670535d20bea6925fb4b345b9bcb62ce954d9b492588b152f646b3082d19fb3aa5306e49343e03d8a3543cbe4ce7fb6ce5658fea9905c202c31646b6762c8c80f829abde1a5c2a99fef54ee1264b40776687b0d24f153b2db2c82754700f907827b20ddfa5580f00b85f6c337e0978754d1508c38583b27cbf4dd9639f9f27d0ff2cd7ebbe36c64d49f3477208fcd6556e94de9d8ea9d84d83a5cde0b28ecb76414364a78802964ac861c038222330ce2a8702e7379df87bd39e2cb1fc5101e423f2085ab727c2e0c438db26f920b0c83da202cf255a776092b9d62bb292fd06e5d234186a5bd065f80b0df654ae015f6332fc941277ed24d1511d4ee3f0db5e57c36b5fa3690e137e8c8acbf41be52315254b889d9618ab840506160882d937cc94f8d)
(br 193
(pk 7 30 0x7e8bbe48b30717ae5f6f94f9ac1bb596d45202358ebca56f0b118ca45cfecd37ee722e1554e2c26d6588dfa2cbe5e522345f37e4701cd999cd6cd2a8cab973a56bbc62501a9f4f673e632bdeb914e187640bea2a5ed75da4e58366fb27f09391b259e2f29bc6934ea54b0d2eaeae59d9ec656dbe4440886e2e91be45ee705b86cd6d835bc656230bcfe03daee5f3e66b5ca6e7b87)
(br 109
(br 149
(pk 7 26 0xec64f2c96d52a929ed373596d7669db48c0ecb38b6d4515c6554e5b626bed17c3339ec9432836b0770e9f65854d9d966fb6d952392f6460954ceac6daaeca91f0da2c1cc3339875344320ecb4af63a59b0773ab1ba62901fca7b0284df64c92c473d8164833ac126aba9dcea57b2d69b8058b8725b9f)
(pk 9 44 0xa3340a32b05bdb552bdcf28c265526f631926b6c0a3badd17062dc2c70c3c826ccb3398c8b205a232be5370284f897f674ea5f06e16b5163a65f20ea761e4fcd9678b6dea4f43c520500b166fcf924b238df3c28e6fc41909bd3102c3f057275d226e60956377a75264104ade0d9b33adab580b23a6e1d96a5b2a53515e902b04d6297c9fba60ca4825cf2abd5fa8b97ee746d5dbdec17cf09466b1941cc83bd4a32b67d37824ff4eee75397bf84d59accebc64463280ef94f807c719bf5c9d46bca09b075bbd516458ab3e6ad6e6cc7ef2958ca6fcdef91c64b5cb6d28ec82d3739b6cd6559d2e7b13139ae464b578c94d692886751492c68ef96d6e291f984826fcce8592a4b2cefcd60865684c97a469491a55239771b5eaf7ae5392515bc6326753e85c7d9bc2d968b9f99cc979f74c71a5c6c69093fd9b2596d259f21c322c96321315b0dad6d4ac808143eba65b7c9bc90dacc235911befdb52b26173d39575ef02a493c269dcce9edf29f4ba97d350bf57cd580b6c968a5f29dcde13218320a46921f5d32530b0c85c5907691abe4737952138374cce618b25e7c9b84c23a3b017c9a70cd6f78cf232da492ba64192d6f090c86485253e97497d4be4b4d50f2fc9ef93d87b2a6f39b6ab5a1b25b1d20e4b572477ca4e7cdf98602b1a1eb9691905a49bd8ddb67bf74dcebf5f24a131787))
(pk 9 51 0x368b6b26b3d9ea34bf5cb49c23f8373a763a32b449686cce9b934aa1a6b0b0a5247f69cb25bca490de181482d9e172a283870f6b762f0807cb4ec46cd1949b37e0535bca337c95a4d01618162f3f854170e06e2ef7c19553e1f2e29b8caaf7e9f374d7670824b68330404de6109a3b9acce64f10b2f0c8c216d64df9adb6abd62919d426f933a32b9e334dca926e134bb39354befe6c463f9511770a6e54a439a0c2df2076732f0e30f099ccb358906d632b6a95ec74ab093046d658ae78ac524f198dacf2cd7c99cea9f4d985aaf3fdb691812ec56f91984cad1b52f8ffa43563f9ad8287ac4ea7b0d8af48bc10c9e4d9a92a4ad74e4b2c29309f7a5fcd8eae5247f74d6291966552b5b61b25a9b8a9b482c9e84472b4dedb658da46923fae4be2cd3cef28c9c5dce33099bcbea6e7cdcf3666b0dfb0735b9a2cd9a4633837e83b77d931984d233669bb9e92f93e46dfa022f0b5c9a634d370b441ab2cd477238a4f9b49862d15efd5c9ac45cd9829ac8b2d9c524d64d2ae7a6eb978c2df21b430e693be4133a6fd170d8a4ad2327d0e4f241cb35cb6c9ae74dd275c96051c93885b0b8ca5a71c6b98b9bcf7e94cd6cf2d7ae32fd824b4e43f808d552f95638c11955f25b5c6b977cd6fb2f4bbb24ba72b977df67b2a752789f3794d373cecd24e24d0f6086ee952fbd228b6c594e47f17b9ebb8bb44d30d98a4e21de98b6086caa4b4f1d717e73389bc66c9b5e0b7c9fed126bde81f60eae8ca092d92daeb8c3357cbf27da254924765b575aef96bd71e93c4d6b987c3cfbab25))))))
(br 168
(pk 9 39 0x66161520c370aa4ccbe59bc63b20f60f25a1f7eba6675b6570c876f561e0bb4ce76eb92a1cf91170f8afe6abcb28892a5d9ba63f43c04d3748f3e3fa1c2c089b8a987850635aeeac964a2505a2e8706ffb6bb6c94c2550ebd25b6a08656bf56e4745c0a5ced09ae347caa4b43d9b45de574d0e41a1da4c23f74c244ec718a2789d52e348ffc888831059b4588bb51f74c126f1aabd719e2db65a1e67a1815192abec66426b7cb3b63ab9259f9bf99350f96a4760ebd278d02ee5acd0facf96aabadb65f08feae3a91cc270ba6472b00f8e31f909e2c524be5630dbed2ebb2790ab8173f3258cc7622e55f66b20bb44b0d868fc04550fa5b54b954a1b0516117a4ceb073ea1eba933c52ea995c366bbb4d6bd2bc3954350aafc310e16332bbe49b010de707ffb2a8fcc1d74392b840b5ea2d0e92c31b1f5f)
(br 176
(br 98
(pk 8 41 0xd7308fd825708b0a4d3959633139ed7a037ee2e0cea6fccecd1946d4eedb3651f2576824063b2171e9764cab1fc190b458cd934bb6c9406360863d4e6b10d7e8afb259a9d9b2110589c8f179fd0bb1436973da2c9f864b35870a10e4bc7f08bb42a6cf386b7ec8736597adc2c0a062773cecbb5fa8b8f22e0c0b6b470bc166056292277ebd4368771e8be95e1b47c656e97658f98ad5d5bac52e23d92ac2f0b0315f0be1358fe0a8451ef54bf6417064bf9)
(pk 9 39 0x61b5c7f02fb458c7f428f832cc9596058ccc25699d7a05bb4c23f9503c8fe84e6e9a3cbc7e1cfaf3599b845e4211924b5cbd571b5d968b1da3f50c3ebba5ab9e5495c597c8a9a66ad5d0354c9160c7a1701df62e42c95f23f97b15aee999de9cd908b0a8b27e190f61806090b47d8aa9aedf2a1a4854cc41818f17924c2846d7c3fd39150d11158848ef519b9b146410d8cad3dcec98035b0293c94662f157aa4fc817bb4e68e6713a3c124a919cf2d998140dae7b629d516e727bdf87d9097398b7bd028af699c4e06e99ecaeb1eca1ed745bd49e76498a86ed5b8dae792af4c2d72acd78b1fdce4fb2ef1b997d6b2713641b84752e84b29ea1b70b5cd32cdceb6bb48cad9e59305c65195ecb9c0dae2f278fe918847f8b6792faa4dce9c5b6326842a2f5e95c940c83d57ba6c513b9cf7da6ce19d4e119327adc7ef9152da478465486e750c9180e5b6080a3e32f508a865586b35ce8f7bddd0323dac2acf80d1e8b5bb270657cff315266c9062f27b0c7f45b9d1e050d3df69d42c7686d1731cbef87200634f66b4b984ff5eb5c3656151980dd92a40a1a1173df67b6286d7a8f6d9fed7c309fc2036d80ed7b0dda833d9727f35858ce1ac22925128be95ec501c64d34e51eb7028193daee10bd761b27b859a32814f69271479ac2df683ec9074736c16928be41ccbe95ed650f966fb195da5cf683458cf9c1d82d2485ef60ee758a87dea54b9c592b8156e321b74c66fb27a5d7677ee79563fa0c2a0505a5c44838adc3f29f))
(br 152
(br 220
(pk 8 28 0x3602db7d906b73b25b7cf09fe0dd1f3c5fa970d9c283158d768059d0bab3855c573f1fc2f5b8aeb9a5daf949870aa1d9b17a51c3d977c3bcb2593420eb94367ddacdb9f5f767867659f3dbed72cb6da72fd7689d24152b4a6b9fb04513ec4c1b95c15953c2d71af9348a92a2c844e756d5af575823fc34b8163362b49131a49373a34e368cba65b26a46cb7aa5cae36154195ddf0d1fbb61c45ad)
(br 182
(pk 5 17 0x1d991df60b6298613192f5263f58c958ddd5b9c07a5caef9)
(br 84
(pk 8 42 0x170a4633098e123b5e23abb2da4e93385bab795da4a0ce9f195ba1f1fbb3756f4ef18b2a1b075eb98a29ddb2b3678b9d72e7b4be5df0d9d5fa364cc1b96d060bc57156e90c9f20be4d99df86dc2842670984ec81144cebb417810d5bbb2e784c3685fcdd59a47272d923f85d7c9a4b6b8009f343bd4bfaf86dcebbd2f289dd34ee613d86b9e9f099a66b93935c3952665f43e7cde50db3609439d90edea9e82e7d7d85679425b7f37eb5f86cb)
(br 111
(pk 8 46 0xdd70da2c1642f966bc66f4bb9e09315cf8773812913f05f4304b3e871363743cd5a4605071fb0d9e22f6d4546d75531d73386849ae488cb557a5f82c041365979686cff269ca5a8692c6622ec6c2886cf2544beb1b845d9a867cc727bf7f35eb9e6f2235cb9cbf4af189c027f92935f611f9066944ec527c2408a2d5d30b0726d7d433f43c33504730e27c7ef90508ed65163f20f63751d6d39ab6790435ea49b337be412677daed05089439217b3a8fb3396a598bcea92056d8cd8a629d5da2a7b338230ece549421bd75ebf9ae50f9bdf20b4389e92c66f76614d0f19436976d4efd76b9754a32d9fe730580b34ceed005f285da5048e5c9fa2197ed64be8add982c26d7b9d9f7e8e4eaa18d7238fc72c52fa1f43c9dfb3667272127550d9f427f)
(pk 9 34 0x122d7708725f87d5265f5ce3f145d99fecdb9e77efd2ba48c82a8b0d23b9e6142735b81ac5156d57a822f1cbf44bf0a574c56ab9f30a8be45ce116e6429f48adc8e38cad3fcb6921dbe4fc2f41984afae45f6d7cb1190a6e7814b6970d857e5fa3f2fa45add9a2caf5fa0d9c516943242f927ca922b77c9fbb42f6920ebd7fbe1e501c646b1ba2bce2cb2b4f295c5e83d706e6fcd9c58641b8e367966b2c4ebd378764a36fd1339dd55db367f99ce61345872d6596fd1923bb5ae7f2b6dbec0eea61933ac936b5d537702e1686b59336dd7a6ad240e42632f5ecb9cd90daf8376d54fa5bd2d78b1c890872040d9855d014973d97a41535f30c5be5d31a74dcb4ab3c96c42730115b713b1bb44b5e7be106a86e98da5b7c9bda8a777a9fe2aa4de9d96565cf73b5e4701833caaeadda258dd9e58eb9d7ca3e052db2c4ed7a0cfdda692101049fc2c4a3f93c5e5715de521ef93c9b334be47f1f872170e4d25916bd3d9d40b1320f78d15ecf216ae4decb13adc39254963747dad1c67e6ed6d93449020b77cd9aba6fc6550ce61b0e5ce92c264d33b5ddafb3db2db613c57b27b5ba13ae92b854c2752699c8ecd95cf6a1876795f6670c8d93c96ae749a262767948a460da50b49609b5e4fbf41601f769edce9d42d48c840648d15348adebe47087486a47ec9e59e53b92959129504363a271221a56d25b0ef5d8dddadb50cfd2e108ad83946ae82e2cde025b76bf43b0d490d8730e15f911)))))
(br 167
(pk 0 0 0x0)
(br 272
(pk 0 0 0x0)
(br 155
(pk 7 21 0x1a49e2a091fc8e010ee0dcbe90d71984ae750da3df2349362b7c8ed71b5d06574ba171998436323f8724fe710b6a1179454c28f1fc831b23c721630d293dae2a151fc24acaaf01ee7121b78fe4d0da5dd36b8a99c724f28f8b)
(br 184
(br 132
(pk 9 36 0x22c56d8cd1e1c80704815f66a59e4bf7558a029cb2d9b3997a2c82fb50f0b5766734a4366cbf53b5dbbe9dc0a97b7121b46bebd1666ea98fcae2c7ceaf43ea62336158a2b02adcbf66c540725a489f6473710b0cbf5bb14045667659cc672e028ad4caf821c8c3a9bab0431a72b4078a8ac83da8a1e5762a5c515e935fa670e59b1fa4b2ce64e7d814c25b150ec4e41e1b43d7657738cdd4d606f286f6081815ef1525a6e54bed1e6b1a77ea5d9b144aef2872cb13f0ba63149e4926e73e61e52bcf12580ae4d31b4cebd3080e1b238a8472da1199fe1b0ec9692029f4b3399ad7a672d573ae576c29373eb713b07481ca6b3ed4483bd396a9650d8d39660514496b970bf5ce320389d7a475bc7983373ab365765eb8260263923e943d724b60bdf8687cb544eed73a5d376595df28f23cab3986cd66f54d24db099a602bb4bbd4e6e74e5df695e95d828f13e1b140d290f01c125b359c56e35a6e6b9555e471aa56a4dd3339345173b2c0a889ac0fc92a5c2c66a426efa3aec05232d583a86e75fa9b9fe32db398889cea6d957dfa7d53b26a1f3586c07bc6330383)
(pk 9 31 0x691fcce0499f0d0fb6c0430c0c22cfb7890c829b81b15e52fa03c8a937eba63945101c3b0d8fde5709ae3c3fb38721692f9563ef48fd3bb45437a934ce6b01821a5c7c818881687f9482db0995621e56f90986c5b3374c9a03d5d4fadb20a527d970657156b817e573e6cdd3238cacb1dbbe1362a5c7e4a0588bf5f66725b5cd38603c1dac6e101c2212570ca2a01b481d299d492cefc079f358d9692abc6aaddd32bb8495ae3f8f6d8068382048447e7db170da890774d3ba5c2687d04b070e50b85bf9b0a72a5c228f25b6a410fe116d45930a1760e4f048726b47e19a603b15d3912ac01fd856c20390757403c52add3c12b80302c5692a00add1e558a24dd160f4a64930579b2cedd3575b562a0c9e2a41d7195d28fb47b048f67cab513f31a77e9a65725c34df5fb43ca5ffd8274a861ffb5578a2e9a6ee700e3f1c87f01e05d3eb156e329a6fd01cc24b73b84bf41b2d0f4dd821dbb52bf9982474dd257a4b1e971a70dc2cb05a0d1e20f5fca092a578b))
(br 149
(pk 7 35 0x269f7a510d3baedce6989f922886c113fd1ec58b7eba633179a966dc2f19076b52bd1f3a95d7232bd41b2ced198bc64365b4964cacc3399ecb55932bbf4d602b966c368f8ca11382b61957d9073f355ee9a3e275899d96d6849966e7b9c9420e54957aa9f664d95ceacd8cd270537)
(br 161
(pk 6 23 0x4c4d35b690d996130192f7a72cd99c544701a5d1ff27374cf65711d224da628ee273595c9884e4b0a7cd53398cccef7bca7b6974c570c8f8b)
(pk 9 40 0x56c3458cbd4f632620ef7a7a2bd17de578cb6167320f25a4410dce1d8ff25a3fe48f33d26a484fd15876c161bb426051ecbf55e5946a9567fa6ae74f98232cd62918764fbde2747bab3395291d2cda5d76049a3486c56b14965b78a9f37e8c8bdefb14661d95fece71c839b1a5c6f3596c9a92976d8cc9b212bcdd76b943c37d8cd6fb47d29b59775ea16b9e5b0e40b6b205c9656a534578d3baad94bb86d2e053bf26d83b0c2d64dd5b9c398f43d76c566cae08b6ab12b232a3cd65769ed15d9c0b399ad76fb4966c3962b9e052bcdd1d852ace5a16c9b6f6d45b59e45111d0e52edb6595c82bd1127564cce08876e764c9656984259b0b2028f049cc395e95f95c934ff1d4e647058cbd5cf53b2b9bc2a9b4baf49a4b1332724475ea496c9b3387d2fd9373d852695d8a4b2b5b73727022975ea393405a22da87c83d88dcec2b6a2e311010280ed95cf6d4bf48ce75ac03ed642d16412549345b5d58cd85d2fd0facd956766cda6eaf80e5fb9e6f4af047ec83dce324d4b8ccaece37934abd46182df65e4e750bd2f9673ae7956758f044c258f3aeaddd0930b49a576d40a32956751541c1030efc9e8b39dfb5c9771b496bb6d74b15acbf9936b124959ac69d2985ae7824d495d2e7b6581320951a72595c9e4d73a973dbef05d366cc11564ce6cd95c9acb4927d633d9afde9a9cf26d764e9b9820313c7f0854d7ab7f21320f1129c89dac81410d8520e55bde730655ea3cd7f2132a4f0db4a1ef2bd5c2327b0366b69f9497d475acae5719dfa77352f2b84f678c4d76ed4dc029e43cce91629515e9ecff0466e41e28bb4267cc0735bca54665615b2c55378b83))))))))))))
(br 62
(pk 0 0 0x0)
(br 170
(pk 0 0 0x0)
(br 98
(br 137
(pk 7 30 0x8f338a90b97c0bb05ea03bb4663b0764f958df271453ebeefd27855e5238a517338895ce6569dfb5c7e1a64cff2167d7a6cb6c4e37c9e3f02e5719aba1c80cd6db13b3a3df7c336c57241f8a70cdf058aabab72ac3913b440a1dbb51f8b)
(br 72
(br 151
(pk 7 26 0x384167386af469c11bf5df1923844ae2b5f1fc179b5721ae70ed2406c76db20f289526c13661c9a933aa9966fd1b5bef94b90a4888fee132632c177c66e17e9094e168a0cdf3b61db2d62717fdfa1b4ba6236b84e9d257242479ac369770a490aaaf2154cb269b9524232a7d358595dcfd9)
(pk 9 34 0x341725ce4f3599dd934b6dff19a1c164f43e5ddad3e690ccf161fdce8a5d96586c34d977c0d38b6d4ed24ba1dcedb05f7d17c515e59b0e40b6723af5d98b0d3e74396148eb1486da7112b766c3132d73c94efc077952e6f5e8bd5f20bf64c7823398779b285d219bf251f82436e7956bcabac9a6e8f7395f6bdf77d9cdce34d61da9cafb9db687138bd16ce08dfa3fe06c76c99468b334dd0f9772b579739ff0d4f67d2e6b1dec1d15ee5abc8a2f197743e59a6e8f15049ad9b5b876c99a65ea71ce0553b3895e3fd83395d915d33b9d0e3b19905e377d03e18a1f366a9a4b14f6fd0b6f87eb268f57514aa296b2672ac660535b9c9e197f4ed91dbe41b26db1b02c0b9fdeaf289cbc71737edaaf5389b29f57adb975c8d383072f696d9fdaeff9b2ecd9b38868cd0b8a4ab73d2191cdf155b86e2f24874786f9c45e36a72d36dc1bc673614aedaa5a934543327abe41c7f1a6ee9fe5df6cea41b9513bbbc62a5aa4e91391b6766c17160d8aa6e8f1ddde38b27adc3935ae53939f08230edd9422d4e66757cdfbb26f9b269a0d03e18b0553379b34928c8b0d8344eff279b28339f09390d93ff5ceb905f06926737bb284c8664f338fb20c195d826cd71b3eed25359308da368f3a72a997e320cb347b5c35d3252b97745bc63b3db7cd24f1b4ad7a8143b6b8aa3cc9d90d196b37b6c05c5ff432fd38f0a5c8b1ad9f45b048e1b47954ef1391483c2886b94bbf49648479062d1770e905a5d08ef90a48cbca8f450dbfeae847ac60504a2c5876fd4dc370674ecf25774d85359299e1ce1f911))
(br 84
(br 152
(pk 8 39 0x1d9055ac8cbf5beec80aa299e0c36f2b1435be6796a05dea7b37bb5acbb285d5be4b35c8724b0e6271574df2fd258a50667841bbf0a5c93b4fe164d3bde3253bf6ba5ccdbb416832fe716b8727cca302b8509de4a35c4e55852bbf52e1b250d73b7c2137c9435e2ed5cb9d78c053d8a52e6fa1c558bea65f139dfc9538872f73c52ed2513bd454756294e0515d77560d2519b6cd99f34866f3a9def954c56c57381627877a833497a8adce5394645768e75dfcc72ac4ab07484d6be97d9a6d645913ba6473dac4efdce331fb36ed0f5339f67614124a2b7f33dc167fc324b14161b33b6dd9cb)
(br 145
(pk 7 23 0x214795525ce9cd4e02e5a5a98539690194632cb1d8bca3caa6989896a3372bf409d393cb0a27690df2368522ad2bfb0b827b9963202e5af92d5ff7a89ce28f1dc93994e160190bec561b5bb3b62825823786c12f28cc826cb5efd138ac6a9374ce60499ec12ab1d02bab74c34bc67dbc9cfab1d0935ea9367927df738bf4ff3dc6d6a2c295658062f6933a3f5b86c7f64ef3bf)
(pk 9 38 0x42f372a9149601b9d01922a7125178c8aca913a72e98a4cf478304efd0e56eeb7c366155f0d74c15b89fe674c5ac966f1ac4d37fc352edf72d13be46cdeaeeb6e6e02cb1da9c8eb9198319872036fe568ec4ee992b5cf1cba1c0443b364ad778b4b89969de675ea21c3495b627479547673b8285cd3aebc99699d3bd2efbbd70d960d4399794cf0e47f198389086cb34c5623b5e54e9c8234395a323fbd404adfbce6b95c5434397abf4aa0af497c7ea1928a4ce01a1c34ae47526fd3e67b19bfef557dae7bba6252b8691dae277d9edceaac56b28f006a31fc4ee99352effbd4567b152ab15430d6babe4a6b1d97a5219b3e1871cf954532597da109786c7e672aba62749190aa1b39ce602daacd8a821b517a70faa4c367b9592a4df112bca4af40d2e2774f6dfa3f0d2f4ff212a8062733ac4f6552b465ccae8be9702ef57ebcad70d2f25388040297589be4d150d034973d8afb85696ab8f3fa5854d4558f6a255bfe34d7f49152b51efb955291ed3ae2706c07a63b15e192d97d903775881d25386a0cbc6ee36c28cd351395452e98cbcacb0c9c436df438609789c54ea5a94e421a06018e23247cf944b1d52655a6aff8fd6e67a1ca974df758efe368fe8f756cdb0abd10e840f207051dc298232a85fda7b95685c357a712a5ff7dc553fb0a2774d1e3394e1838ed583457a2f8a2a1824341ba177dc6d7fd7a08e8aa1ccec2c186862678172d586617dd7a5504a6e4d4201f6283ca1df75751eb75ea5b7d9619d1e1a8342b95893ed26f85de6264e771658d8c10313808feed5ebd44c40ee4d62fec103cb3bbb0ae9a3c521b7fce32476fd0b)))
(br 93
(pk 9 43 0x32c66cd478c8a42270845246a0c8f6fb462c65844116f9362d17c9b1961b11e0ac4067ba8602f94397f618455d6d92be5066fb511129a9663313b34064d84f81b5e4a2f47aaf13b43af54304514d62761452fb9f2030d4865523a1c5e6719831a71fc73c4ebffabc67110684451e32c161c5b2fba4f0aa5e81f7d89d966f811e1019143647148d32f811af849a1d3b91d962f018cc1b647637c06b9279b2716bc661b6586b02c54399a4562909adf6c16880ea71dbfe25618cb5e4765c5883457dc9444cb08938699c53da0ec8a875fdd5af54ec9a7ccb377d315c815f6e793c55c23846d8b768a9661da1dea344e36e2e0c877094bf5a2c13dd62cb09e1d8bdf6276892373e677b05d5b3cb449acb58c186ddadf2382297bab3f8a436493608dff1903fa157d9c94df0dc35b8cd9be1c6c8a57f5e93dfb06d15889d82b920eda872fb5bbb4e292e11130fe62e1fc061dbe5370e5a837dde3ee8a531399beb11d911b5932d0e4a35393de57e80f38fd35c1a48944e476d90ac5df037c87a8ec664d8bdb558afe926f85edb4a5fc6b9c4e0786c51bf97d9)
(br 99
(br 132
(pk 8 30 0xec1608aa6599df9952f9d38892b24dba6d7b361667fbca225602c1254dcead5358966bc876556b5e8d32c566b2f6db341ecde335e814446a6e4d3a76d4556e55e4ecf8228e87c5ec50cc645ec52385897f26b816092b6c1a50c0a1a37f26b3a4d808e46dd705b159f7c985726f0eca33662fc31ae4a6f0d3082445b66cdb55b99ef91782dac6b19956f97fcbbbd5b6050d30d8a5de2c3b45cdf43a4e1692ccff1535be57a6fbfeabc16a5f43ecdbf53576b2cc32f7a95c1a4edb2509f145530c349d03ec46679c4d98a9ad8af52b03)
(pk 9 43 0x2be6185ff155d158cd8682228cdea90d7f33de5007cd45c9622cb37ebe87e2cf7d213412f2af4de0565c594e02914a9079eea4cacb36573db6c4fc2066b64d320f486714dcbba1f7ab458526d062f4a174caa45caae11fe6fc4e472ab3e0943b84de59a7c313a8794dc960ffa5ea7b33d724d9c496e14245dbe7b97be445c36bf90748a9ecf773cacba65525815f287290668af5486355ff3a9edfcccf085d5abe7503bd6fef297d41f6d5f277b5e9b80d998790293c9b3895bca53946f522e524241ebd7cbc64d139e26cc97c22f3dd9b2aba634295eabab726a62daa1f588d39ab32d3a8cae7bca51ba62f2a91cef1fc41426cdb6cb29feed686f92cbeb3fa411e174cf72abe5579cb82115b2fb8ac4f9988f9f43e8bed6b04ef658a5ea43a1115865e41e5f46aa0fbfe096bc1053e435d158ca5f5ad609359672823153f9efda3047f709ca090d458f7e8d93238c04195abe5864fac5f73668f13946369174287cd320ef554ce2cb011799ec17fc549af28f294bab19a625649a475e8bd9a1f5a2594028f6cd8dc9f0e4550da3c1a2f2a8a99486cb7fcea6988e1afe690dea55b359b028da116bce2cb7fcea54c5cf6276cb5a7bf09771f760a5809fc2c36586fd5fc36bec162ac44e066b18a022f15a2ca737d1eabd9b68b3406d988a5574c7f1951d45f32f946728cc9f66c9b14853e97082151b5e5234064f8d808947b0d8fe4a2f13a2d57b5f48e366c0b1fc944e06dbc3008bc950b8fd7ad31e6680c05c22b768bcaad60899636b126db6cdb0c862ed93ab01bf8895c63b))
(br 81
(br 82
(pk 8 27 0x1480b6661a3d390d804474853e9b8625dce7d91fc022a8b4786cd61fc061c7a45e8f0d05e5191d027773dc222774f0d3970a0c17819bed24f871a0d46fe667be557ac4eee7b8444ee980dbf80e03f68b4b7dc422fe10d8581611692b507ea2bee8228bebe0393e85d57bee08d7945c2c5656851f8c855f27b96ba608c0a67764ad55e571590e06db6b8d8daf5036566993ca3016b8bd660a434220355e288532ab5b415e01f06e08cceb101668a85c78e56d9bdda022f01955ac7f0348aabd1e2a1b459e3a4aa6981bd9229bc4e71479ac0dd31fc3fa1c54862f86d9)
(br 152
(pk 9 34 0xf936df202234164f1a76687386698ccf73ab6df2ffd2b925934ae0cc84e629c3159fe5655d3d8a8d3a72e706c6faba471aa7515629dfb058522a1f73bd452599eca31cd163378dda87c546d739ed089d53c32eeb9078afeffc32cc3444d3d24bd73783647089ec024d9b3ece6f038a401d9c6d724b7a8529ad8c3966dfd852bbcb0e2c6df43afe599b37a8a5727b0d858df6348ed2291957f4d5facedbe1b2557f87056344e7b1b5c9bd6edb679113ecb18d1df1bc55ba93608bc4e7b13c227b54caba6e768b0a6f5c85c1887f289c361994608c12b97a9a6fe60dc56b17ebe5cf867b99eb725b6cfe21f0d796c66f7a98469cb32d4521c4b5028ccb315398ad15ec6ed4583dfcd825aa7f8d513e91ec6a0c2d8e9367b95a1665661117e8359f210e5d366d5d1b496f19fe5714814ad6b8db6df24de1)
(br 132
(pk 9 33 0x4dc577f6689dda470d944911add3937b9d9f7c824960b36c167e665f6b4f72ca03946698445e2a6124ec6e0868be8af5c9664b4d413b0f3e05371519934cf23d434dd82988ab0a15a9bf999eb9017943926860f869ac5608a816fe7b9a64b13adc5fae45815377751dde32692c848e026f1ba41111f488933c1182195d9b7e99d6e6f8273045535d208dafc334fc8cc2ad2eea6a1b5e50bf5ebb64b628cb5820b7a9543ea934dccf4d58ab72ca4b007044e472a84a57a868be712eefd0286c84bc341be5a814bbe917a3aa62a672a86d86086717e9d4353962bd467d1c345e2a4e575c90a1f2b031fecf8555fd9f0289cde56db08e5606b70d88b9cf7195579358a028f218306c09c8fa5e52cc358eac5fa5a86cac44fcde355e4f92c04d34790988ccf01824f293924c24c11b3b6292cab3fc0455827dbca358eba63ca1a47092f2a6cd2a8231458ebeec1cf65a9a62f0d33b1e1b0be1)
(pk 9 37 0x17a6a042348e9ba6acfba65534c2e0dbe0864d8da4b7ddc2c751ed1269df816360dc36b95c7f6d86f9d51e9ab5d25f63a87da2676db0c7f04e911f06d2f2957f32b86c777ca2a519b37dcaa8f0d8fe69b6d865e03962d7395a2d2612696a33089d4074dcae1b3a916d63af1b0a85daf50cce35f48bf0ccf34cbc8ccd308b79c31e4b1b16568f9d24fba64b3bf0134da27528d1e4fe71dd4dd578dad13bf217c8fe564b1dd0b2f6db84111b3338fe2c91d8a5704e183fe1979f9ae55792c1641b7c9e22b46c7178287007df088342cebb597e9bd8a5686dce425605c3b514eed6b0734d723692d1e3f8c302909bed6966c29a6ae956cf80ec13d8afa167f149a6133e9108726f951beaa57259bc7f09bf762b5e611fcde7b23c384ecce357316027b8cf824512bb593dc9ac16b4deb9479a6fd7392c0583954a362adcb29849e51455558b68699d432709d620ff1655c316d3dcde4b16412035c9a60226aaf80fa49e16676b5fa870d359784d7b28cdeef849b05fcc311c6cf8bdad2c6345b42995acdbf5726735b0aa18080d5fd1ed))))
(br 111
(br 151
(pk 8 43 0x178d3b762d1294d10c0b8fc859b3586a86559544737cd327951d63ac467e64db072ee08c2a2f733a91947e87d3153b7aae434e661f4510e5faae92847d21f5b55d5af2b9b13a702e1a59f64be9ee711a6789383736ce227e705881f05947dd756539fe7648a26d7a554394fdd60f25158dae20dc4e3b1cf0495d9b2a9ee1b77c7e332a4df2cc94ab139cf9c454aa4e1bd9228371fd0e06f55e8b371d859ded9)
(br 133
(pk 7 25 0xe51ec17ebc6efaa6755cbe4164f45c4f2388ed72117f68370c4d6ef8234782d0bbe4ea4d89c7fbba228243942fe6d7aaf0a6cd138232ad731728d37366c1412fa0554f69239369f3bd62519b38b0bcaa4d2515936cd966b1338ecf76791aa199147e17a13dc7182bc3eb3efe6355ceaf43b3d89e2e41ef29adaed9)
(pk 9 46 0xaa2930845fa6748e03aa6072578b609be94ef1398a2b173ece6423f29dfab12bbca1c81121bfa2f1674e02c135b9d373665fcd94594e426b4dc76273bc68551e8b0e4ef73869ed3702f683937ccbe9b8a44e6b1b7c9bc1645bb5171b284bebc68f379cc4ef94dc1cbb40978cfaba1db078b86934d98fda2db78c13fdd1d88a218e33dd57bf588c5ee71371db9dbe02d72bbbe32bca1cc38bd0d737389dd915f228234c4b5148146d7a9ff1665f6790dbba6f9ed0fbbe38c0e62d37ecb4497d6bdff739ee6ccd7ae873783b222568b0e537d70730e26e224e77f3eb91f88bb177b1d2fa7b997cdfda22e2b3bdda39149b335b5ecd77cea272af978c1c62ddaeca7c1a7339ee2c56437dabd2375c9bc12873ddff3bd3eb3e6fcea1fbec36878ba2bc54a3117c9982c37b5fb44e05823b4d9459de9bbbac1d77c8082cbc87138bc171e33844d914326ebebf845376691708b351fd9608efe74386762b6a47739cc0e77872297dfb5ff3beaeafef1979ec6a9bfae8af5cbe4d60b016bd0856d17b051fae0dac6e81f2ad7196a2704643e36956297dc396c86c8ac53bf5cde34e8719b0488d63167bb5e6b3ec558253b39a868b873ae290463991d1745d88ccbe9efda45f3be5ffdb1fe6ee538d788a3cd6270d62b6db20b7a9d94586c9e2afbae55795af5088da02b16d54c429378bdf6ec8aa2ecf9c4365ed3b6a25120af7f33c59a14d57a3db68b1b5b2b1966a31de9)))
(br 4
(pk 0 0 0x0)
(br 66
(pk 9 39 0xd6b9dfba67366d9f30a62cb1a76bc8e4afb9357a2f1c86999c957f4ee369118795c99e1ad6beecf276825170d66c0a4466735df704ab99a7d4eccb50b8374c596a74dc313a82341bbe167393989c9cc0bafdf2234ddac9ecae09046cf8fcdf8f6cb3323705b7d822e34fbc66cbee73764df659d38620dd376bcbb935b51396634e3fb05629b3667f82d5b3170bd0eeadf70b0fad6bba33b7dd94dc9b53b42e754c582714b2be453fc96fbbbaef9a66bb7d3723704672b0506eced82b4f9a677e53b5c071fd372eeb7029bea19b2c12dc5e473d952f2bee2b6bae37abb2d69be4da1f3b22b3abeec12a5e502b5d719be7b69e966c22abeecac66fb3fa7b4d22f7948e093fc364f059b33dc18628e75d53609b377d4ed8e9656b241cde4d9fe573d934a8077ddd902df769b36bd4ddad0fab8ddac11a2289685cab029b30c5ac9be4726ce51f8bc162b1766d376bd858706e34d0fbb4df26d460eff5d0634fa5499d483bd4961b21cfe9bb5e6f6b267f04afb612bdf64f8b81c8b93582d706c69becf8aa0dafafa6ed11fbb59d0830726b0bf61cbf9814dfd22ad659b4c46d13843a457da6cdb50a9fb04b35cebac4de4b00b476b8acb33a914121b60e902caac59b52656f095c6695a574c61144ea6f9ed06599fe5aac69b91572c2b05431a87110164d33a10d86760bb2875cae59ba6272519cfcdbcb1aea705978428b0e418d66d7ab98f)
(pk 8 35 0xcb6bc195da2403ed16d52d51a753b20e5dca35c8a47f2a8737fdbe9e77b1d5b9bf20d361fd2c3f85b04efcd7151fd06d24f0599673877a4313f301ca343eef9edff2787257268232d58a0b25b6ccedffb0575f76596b91b5c24f2582c7f43f94d741a1da4564f7641636068595df73bf7695af2b3e5dc6d11d77495b56bc5503e7e6c1366b7269bdea6726c966fbc6b937e7787ea9b5e4d0db4495a6cdea4a6f74de58711))))))))))
(pk 9 47 0xceaec7b5dadc9abd6dbb5be9ba3e33a85579468f1543e2f349347b47dea1d8a5d59ee38d8574c07b35d576bf49e69c3b3637e54657666b2a91747c55d50edf735af5da956e5d9395d8f3f96c2fd168f1a26a52db356e9735f084e1a060fe4f1fb4c5dce4b7551e2a032aa1d377de440e48b163f89dfab12cdea0377d8537ce69110a3dce5748a5c19954562cfec9b9e0d0337ce75f0123c090d1fda51e846a9ee07f7142db2d44e1a4bce599bee79cc4a5fc6a434ee2f010334ad8ec6d5c82aa449454fedb019f6c52fafb97c6915199fc4f8732f86925ce1a8703399bec9bbedb45ed184ceeab6c5488d03e2766ac718533c59b3a9968b269a5d4ede5258c9aecdeaf87d3c5ff5cbec977f2f76a930d6375e801d272d2f629fd0e65acdb6c345472eacf77f37eba67313885be24b9cce7f9173e2f861175f67097d060cd1f873fe272a99d3391dda4547a2db7064b5c94604199c9e3b0e553457af47effc5a07ccb41bbcada8cd171aa23ad65726b78dda6f3656d2e36a3e918707604965527d6e85fa2b4d35fcbfc5b5145f766e7ac5864f936b713b349af2b3c9be4f5da451f2501478abd6487fc768b3fc685fe6ebf01334789de51e3ffcbb3b2548a3ecd7af08bfcdc9522ef90e4306288081da2f6bf40cefa2d8667097ce62267c9e423f99c2d58a3db6e1252f2ed1570929da6fb87d62e67496cd0c42460c9dc248ac62e4b149d5cc5880e0f9c273da4b851774db54aedb111c25e4ac529cf6737ea3c52ed1f99c859b73adc4e838bcb))))))))
(br 137
(br 117
(pk 0 0 0x0)
(br 135
(pk 0 0 0x0)
(br 123
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 205
(pk 0 0 0x0)
(br 149
(pk 0 0 0x0)
(br 109
(pk 9 37 0x12389db4b96cd60e9d4c7099f30b5a30127e4b1b4d695e455eb44a440af7ae52e7d8153de526ed1b34949ef7b3b0a5db2e56d7961c1d2ee56cb0eaa98a48ed6cec96d7bdeed228149b8a4ac9ec75ce69b05f6550b210e72cf133777c9177b0a8f9545173c9f30cb677969cea517c517fdbeb0a1b5d91d2e552b02eeb0352c9b3bd22b7bd0acef920fcaaef19b6d2bc5102ee73dc9a6138b2dd6428fa799a4db1254bd41689589d42be553777c3dad05854e76d90476cde5cc2b1058a835db25968fa1e87d1aec8a3b5c60cc9e42e2efaec569747d243a107ecde0977c1d4920f6a2b96b49b0e5435e9efc96df5a2365a29720a4f6a0c5596d182aed5b8fb3b615893bcd62607176b347616bfecfb44ab11d7bd6c9677e6f35cdccb4e5b66bbb39c2c9d4a67b5eb461c6edb608dacaba4f908d511d26cf66b2b2fe2a8368c9b3bf6d9ad1f1317a754c484efc317bd773768d0e564d48712db046bdeff9365623acb50d9d84caa2893e0b47e4b0a214e42659936eb0a6550aeed29a07cc292354f628b0acec9f3dd96db73a7b1c0cf1a6aeb4ba6e919ee4d91d316bd826ca3e897cde1a04e184d8942e1cbca346c48ccd90320abe2893d71bf43979484160e84cc2560162b7f57c26428fc1b65057bc6c29ec3963bb4524f87d2b92b395f251480e096bc840e93d2ebd0b73c96cb7d99d2317)
(pk 9 36 0x91a7afe33baa976bd97df3664e8317da44354372d3bf7aaf5a89efda241bb3b55e4db9e973589ccecd3bd852bee7aab2c5573fbe0465060a2cd6890f2015565bb31fb3b67c4f47ed0c57a751092c7b352f1a771f966b96885abd258d88e9ad5e8149b1925c90b3258cfdcea9ec2b3b1a6095c15e3559daed1dc7ed6bc608db282189dae4f13569ab0aa1af48eb73650f066b3c66f41bb43c814d6576cace24fdd82552763bf4bf95434e25ab3eb7339dae70d3f23b5aa766b356922705924248ecc7bfbd3bb33567895c4ee7cddfa3eddeed37afecb19713b5b6911399de32babe5f9bd7a1b934b5e42d4310cd244e6723a5e6ed95ef619bce232598ec83c5178c198edcf77bf4830c58389c655e82dad37bed37c999d5b345cea6a675bb5ecfac6338fd837f68950d8a274d9dbdf43e8c0ed82d18d5ba1c31dec5157c8e1af4e9f583862d6bbebfb9ebd139d5068a77b0a6b130743d8282d0e625f726d6373da36bc6f92bcae59d8d13b0acb3bcaa6b5b8c16b0d61a5c9b2d9556ece2c6c72d83a778cd76cf99d354926d2e471fae7b625f))))))))
(br 135
(pk 9 40 0x678a5821301e1dabebf8fdd9073e765bedfa355b6f789cbb9fecf28f92ddf2d55cbba6749ef934c07b3b352d7b05d9321a134a67116db13be386d6a57946fd7c8fd534965a3eed764c71144be9b842988fca97fc9699da457cedb5b928cf2a8724f8fdea4ac506ff29544d2efb914bf3bdf15bb0423898fd6ecb60e9149295c593c09e7c8a1c97ef8add82165189ccb73b5c3d99148d5eadc8a8b058f6c50e49456577db26cb20f32f9f33bf68adca97e93d25b66f27c4ceb0d139bc17f1539cff21295befd17da205d0bbc663be5ff2cc8ebd7a86d8225e7279ee6b032ffcdd164ff39293c689db6305ec2f4615abb7390bee452fdf1754ef58a46558a8628be63b464b1fbd4521b8b608ad14be21325df153a2f862926b1f98e2be8c6b2c44411a6b71395596eebbec53399f02b2cf9bab2bb159b338b25aac2b9e0be65f37eb14e5725489cad7a3f3df267280f4fa64ca7279eedaaf435ac93422369bf73c17d5780f395e34faf56156e1c89c523f2fd242d1627c949235ff77411b5c856ef18a8a57b2e1b0bc3495a377c4bfc232a1cdf)
(br 133
(br 152
(br 146
(pk 9 43 0x990b5af506714382ebe456375e49d5cb05f6575db490e45691b2674b2fa5fb5ac15d96d25af138212bb159cde83799144ee12b2742d7392c59ee4d3d8138b06730b36b70492d7396651a72db27b4969c517661c8232282fb0a92b9389bcae137996e2c06be7bb447e2215bbc7950e1c8f62d240cfa50c596555e32b2dff15bd47e211ec9afa4be7b53baa4d89b6dbf4f91306e71659d4e1272539de4f9d5c2f9046b164d7261379a9016733a3f0ab352c1cb6475b9de03cefce23f1593ecee5f64dcf0ecb229f66f19458ef3abd47e8fb26f9fd5dadd3119f53b9cb6476b65e92e49efb459165bd245becea47f2b2e0d0bab3dc4e20c6aba65f93494ff977940799d1398412217c92fdb97c71a2fbfec9adc3cb9c1e5d48e455e8fda524496bc948ee7cfb58ab7d84dce45239eb2fac0b29f1fa9df213e8fbe4596b438febec6e0dcf765ba6b92392cdeeb3ed9337a8622d52fb379e6a1a282f8371448b493bd8a32b7af9fe03d3b8a773909bdf67b05a776291dd6d7a4720f4d6f95ee7d3ea46c9b9c05764f9bc29a199d4a6f4ec1ea4c078fc125f853a543984ea329bc7a0dc8ee745add5342e83afb1b9ee05138c1cf4f6e16375265f8a2b773aa6bb13a0c941b99d3a8fd564565ab86f42e4e7982d61df2578b37a4f9579388841bbaa7b8236b27548c8edb2d596e70113fd80174fc3bed6ee11b5fa478b4937cb888ce8337aba83e51936dab14fd9735a931fb45d59e6eeb5e113bf269cae72523b97cf765a17c1c49a4ab059113a904561c84c4e472ba4bcc9b486bd48c078a24acd8a58285d96f50edd53bcd6021d3277f)
(br 161
(br 158
(pk 7 29 0x1b1784f8e57ac98ac049a3f13fb5cbebb4c59a92cf21b1d6d2394d43eb6a7e667628bd5d0ecb552ecd0f37fc378c5fc3602cf85abdc37c8889db6832ba3eef98613c22d2f51653e4150c4fed574aee76da0c5392c053978c361faf444cee9baadb164aee741bbd57996a3f5f20f6b48e7b879eee1)
(br 196
(pk 9 39 0x4fe195c3b18655bb37fd3e560dd72e9b48cafb125ff388ad869f2234af708376d9968532b2976bc36bb7c824447e831992c4f7c8ad279d9661b2c92972ad966f66cce328096c44eeee99770fac998466bb1ac122b80ecd83af18723f37aee4823194b35753e0473e368325bbc012f3082f1f8cd0f01eeea7d3174d962896ca30b4cd8253154cd4a486d72446c994672b04d996d96169ff6b8efaf0dad708c8fb3f35db36920d69bd739911ae4d98086d769fc36b4ae32490dc388a0db61ccf6aeb14641190726d8dcbe85366a466cc7308bfd25f4af194dee723a7cae836d560b6dc228c580173d7d3ff24b798562f082c9a1dea0456cd01c66c52b966d717876b992c749236eb0b5f60725760e1885a95eeac2996c361dbac3eb35825a8464a9c7e658f3690491c7e4b0cb5e4b0b46618824c24792391aa9f4ffb2c6609eb0ef0c87865d6a4cbbb4456ff8ff0d067f95c6603a1dc2dbe70e6f529db75330d1d8290cde5b14422d1195067fbeddd1973a5793b16c704f9efac643b3ddcbe65ad17fd9e55d26e19bc8e9766b5ecb64c0ca2cff74c3b2f04e1b348e56db3bc2be778c248adaef341f6891bae4f70c410d0bb9cde6b1470c44eb64cfd0e574af709161b088ca8f5e1a5db541ba434c50b87d2ac512d9bc22cb60b11b48fd9aa77c92d578ca8313)
(br 92
(pk 7 24 0x19b14824d6f602fb739de32cb6b801f536bb07aaf1c6779119afad76f4e4eb347e5f80e1825ad68b66a862b1fa490f09bbe8b3da3f535c86dcc9d658370a691a5c16a4eba578c34b9ec128fb9d72f5148cc379f58dde5f888aefbf9)
(br 44
(pk 0 0 0x0)
(br 220
(pk 8 35 0x5ab9c44bea578371124b3c5d3419355d70ae57195a5b6dbad96d77d86c822680b4a2d258a03c83868fbe4c373a4374cf178c527170b4b6aecd1f377623419bf54dd5b6c3e86dde76b15d6e71332d5d3cd161373a5c568774c12674cef94af3c42fdbe93464dfb1b8377a7356710a6dab0456491599d2fccec16bb2cb60517dced6c7471ba60385499daecd01c3fb47cc18b4bbe44407827daf2c93d0b80e63af5ced760f60e1a1c07b85f3d6db00ab8d2871673ebd2693ca92fa14d57bd39a62765ba603d8208848375cb15532d537e0980f3bd9feb6bbd86429cff779cc11b442d2db2cf3259a960b5d7b86f97daec047e5f89)
(br 110
(pk 7 33 0xd2eb3de7c35f0facaef321c0e3f0e6d735992f55ed1131c528960f20f25a78b8506599a92dbb59a39b5a578e7c32d9fec9b2c591fa72ffbd4a9795af098654e6cb6d16f4ecd80e5c978233da1cb154d245e189585996ae6d764dfacd2a53c729f46a86525ff1793d1644695e94d06d793691b2687658adebd735)
(br 108
(pk 9 42 0x57d632b872cf93e7b63706e7bb3cbc6831957970bb365b365d8cb9cae7b06e5aa7ba57a1f64ce203d8aaeb3b2cce73bf4a5db55578e378cff23a0dc251baacb02677db0426494b85a3f194c28fb0733a727f8a2711957456cf25b1495c1b96aa0dd51aa12ebb1c8cb074f8446562a7267768a25b2d5d5418133ef63bfad82a76b0696b048892d723f73b14f7252e834e5d515b784ba9c56d6d20f06e88695ec74b36d407823389a6e12395c124ff2a0cdec12db9da62c733daec9e321ae7fb9bd516291173ba64701d0b8d5012170964c4ec543eabc07b6a7b575964b00aba4b3bc1ba1eb9139ec1239335bf48ac23b37ecd66715ac5e529d241bb1bb51526126c1e712d4b54d5ba6675ae7384d8a8791c07bd4ada8bec6e79ac5241b85a3905a8b2235f0913b55eae92cfc9880e973ca0394ef5049ed9a26c6e7143d2301e7e93c6aa726fcb32d8fc8e7b5e82209927b80f63a38d83d96fb7792c133debf5b070c3d8f626cec968caa73cd963db69c1b89db96b07befc7192d1947eecd96fd379c4f32dbc628aa6c16b9581cc4db632a743c137257019225d4e77dd92465df64d7a77745f3ddae0dddac17db3667c592fc3e96533a6701e973daf4567996c077eb26ea96afb6baecd4b0497869e5e09a2cae5da2c516893c0f3dcff6db051ff9)
(pk 9 32 0x27b6a610097b4492dd9a0c3e8a411ba67116543239bc794be2c36cd366fd70b2c005ceed2456fd4b91e1d2bc1b8230a65b65b6cae22fb6b8b94c48e2ca7dd31f8f2eb80f5c88b4f3322360f0d9b364fac5128cb6bb6592c3b268b54e633693ae69736d399d010a61b5ca7c470d1f0ca48bd9d8fdc2ff8a2e9934b656b492cdefb015dfc9e364cb34fa4b0d9d6d16bcc2e1575a4661d8087e224b92972b9252e57e741bbc798fcc213e2f75b15ea90d965ab5c9a3f1aa9725b36484fe28fc22cd8b53b1d046e991c7aa2df6a9ba65e3f6977474cbc7ed3393950baf4b555d0bde56bd5d66c2396c0ed7bfe799fe3f6966c5a87d60acb716ed1f8cde55ea4a2bc44ae4eb694916d33ac296abed7aa765b79572519b379b4444fb66d24591796dfa69b455d28d72c9990ed2f86833265b5ea2f9c8b1937777c6aa0da59bf25713))))))))
(br 157
(pk 0 0 0x0)
(br 155
(pk 7 24 0xbf99c33a2880e55f699d7f629ab6b5e313c39099527fbaa33498b26c04ad8547c6dae62c2c588f4ad25fa4f21c486143fac9ee731c8a571aadb1939b3e1c84d622c89d25a5fa220882d897695dade5)
(br 186
(br 158
(pk 6 29 0x14e6b2369c525afc34a6abc961b47d6e07a12d76bc7e64dced7847b5cbea4df21e80f7f7a720f6790d91d270c1bb6cae7b1947cefde6d69969ee27)
(br 196
(pk 7 30 0x3ac66a69bc6574c07028bdf6b71f86c2187b2679f58cb5c8e3b366d4d9f7db1ba4be4932b4d6e72fc33ae8ee39d0bb1cbeaba65abc99d1b5beb26dab5cef7ca685ffd93407eb2176ba39ce321680e050dbe466eb32d3dd5782d9653862bc9de8791d8dc24d1de4e1805ae4d54c8459397de6b8c1603dfcc0a0391cd35759f35bde94bb3657)
(br 159
(pk 8 27 0x186f53d97edb3cdf2133a6057d93add8a13faef5398b2f962ebccebac73164bf352bd45bd456d737d4cfb21659f92bd62b73cc9efb09320e2b2b97d06e65a97794d498439908d88e9c4b6977c80e610125a3bcc203f6921263f6bcaf8389232f293a65a08cdfa462caed9f1f93f0c37bec9f8679e25fcdad47d6e572ff5c6f1fa4b5e973080eeb1e8b28b2fea68a03d2180253a484fb549a1762bca90d630db5e799cdae2ed0f4b809ea4279ae47e976f0af5fda00b7b5ec515af49eeb7ae2521ac63adafed0db6a024203df24b5d9902ce8b4b15be4a2d1df0caf5f)
(pk 9 42 0xc74a70c71fa2deacd5dba60382c14e72a14d731b44e91be553016b6a97d72779bf0d1f30df66b7bd27cf0a9333a3ecbfc313a7b54db6970d85954cfd47c67d66cd57a5daebf0b4028b0d934ca518ebc37d9de6ca1e4d29c5161186dc24d763daa7a2573d6766f21e9dc26239dec4814de598c92d1fb11aaf50d7679905926eac24cd9ba69dd23074e60b7c84c111975bed4e43c36679694ccb4c27dbac64b31f98e0175909bc7e272fabc996951144228864ecc43cdcc82713bd249eeb336370937a91f0c1b7d84ca70fd7373e1e24224e9a6fe6d6b851f2fd6fafa51407a430ef10b12b7629ac0be426731deeb35bec26a7d2a4c352ae9ac12eb29cdfa4fd9b676976b831f5d969c9460af50d259a8b43c9a5382c6609089ad8942fd66f14345b1292fb2a51df2eb60e091529a6b6886a5bc8e04a1e2854fd9bdf22694510d8547760e90cd6ae80e0275a4347037da32a3ac7576c4bad5dd7044b343d16f905af2c49bd9f7582467252d1775e9cc3d6d5346d7a80aa64768b3e0380d9af3ecec11b9d8963bfe9f54357422bb01d79d75f81cde7f66f26af241098b6aed9677ce5b4ecf2d12757aaea48273748f975b9d8a47d223c2e575162269926b6ba935e8acff0caf5f6bde5))))
(br 181
(br 158
(pk 6 35 0xfbc34944314583dd35eb85eaa9b6dce728c82bc379b97cd3275ad7dfa7d6caa19969eec289d9b2efa3e6f7956ed1)
(br 196
(pk 8 35 0x3ec1233e799a96d5f6c1ee74c2092b686f0d474eac533a2c94fd64d6b430cc7eb2694edb3d8b05fe1824a760e169e85b443d6b4af6bc056e67cd6fb75adc16027e1fd9ad6e84652405e665a49ad6f0f55eab34dad68b04c7d20da2cc349191cd8ed134c279f3dd57b97dd580f3a930facbc2f1eb781ea2f3e413c55d66d0adca96bc09fc379a1e675790b4c301d273e85af34facea5fcdd5866df6f30efac04a70b56e6bd73dc75e7dde00749eb2a4f406c0e548b387ae0af398a22109574de6b14f8a95edb015b9ded795948cb1ac1298bba4daba78ba60b164c1e2d2bc36a9b6c65e64e9968ff1334c8e63b074b4549b6a369bcc22b111f62cf59ac9ad78258a1157)
(pk 9 37 0x1e8c84d499bb8236232683748cd373876577086c560b14826ef8a482214f8a2a4caeed2fd9b48daef327401c9f6773a17196084c4127c079d436fb09b1b8a25fbcd230761f521996bf5166b29c0baaf01e18af2779493a69e19864fa2d24ae2702d427539b5df602f37f3274d36d8c97827c33ab6cf333aaebca6a59b3787d0a64faa695e2939f5c188129c3bc04f4dee1338acf345a6216b6de50993eb16b9ae6bac5f6c535f3bfed12a4c04decb3cde30b45954d7b86972c5aed64595ea9cc26744bfa8c809cc9f3526fcff5eb5cde16bed6e8b28db6ed2f4942eacf73a90e7338ad080f3cca32d5df5ba4b8516fb54cff056ab752385a6127de3629e85fbf79d29944b97df7ed12daaee80f78d579d42d5e5537d9b27784f5de5194596bca722c079d5f647187fa9ed1295ef19a6efb5ca7d261b2daf75687c2d28cbfac01386929a886b13c48ef4e02755b9c582ef9bdb6d7186cb7aaf49e6fd565faddb6d695e69e9526da8ac441795628c5a8ea3e568b23559b659eeabde9d93589a6d7aa6750c4261129d5f1211cfb15adc12617a8da921b5c656d60f23b5c2deb2698eb0754d6ec480876c9a46276c1e5642d4b935aeae9dcf5af378446bf0c7a3cc2891f0d10cf7edb77c2891e2c7a61bafd9a69dd8aa18ef62557996a46c1e69becea28b3b6bdb9bf48ed139bc370f31c474b53661d84d71a46db39b5c7314596757db5c05e665a519d6d70d84c055d37a87865ee145)))
(br 162
(pk 0 0 0x0)
(br 158
(pk 6 19 0x2093fa55f7945e6f0f4debd49165311f83ac27ecff26e96bb9c9e9277e2b08a5c5f7f13bccf7)
(br 109
(pk 6 18 0x3f79877c945b9df2ffb2df611c04ff736ba62bb1acde097e86df2ffa7db55e64e9969ee32493589e934db5)
(pk 9 40 0x1bd7659963a03df275208767782d16799a91981329d896b20b658ffacc718e6166ac469d965faed0f3bc1d3cc7e31f12840983a675fec05823acc9a96d5821b42e09016b1add3d79895cb9d7ac145a383b62576779e6bd2eeffa3b83acdbab45a4bd50f33edf5bd82d797996d2d719fda824d701c123b30b1d1945a1756a4cf7609346b6ba9363a2b66a77eb05996d70520f0f3424f8bd9b6b8cb04261d23b5e3f67349d59b30af5e535808364d64de53946d26d25b545f3f34b9968373dc07b2c56417aaf2c13a93a85c04ef29c3bd707bf67e35facd6cd8158dd72c1794563f67378fbd24d37848128e41e0eb5e5243c4f6743e5b165ea0e9a61dae41b9ca8b73a973abe426bb352cd5e4473b327b59015e41d47757cea7799d60eda97ec564d0b95642ed6b18de9f19df3f6d1314055f63ac1c5101cab26962c9ac603b78f5765651ddf613a52e19cf4d679a4eb86d09eeabd49bab66cfb7e984f76a208ca89d4fcd9a4f4b83d4f308ac3bd751d7c8ca1b26b5e6b14e32136693d71b3ec6ea5f249a465650bb2dae03aaf477739de4735b053be949eb1d6a9fd9bcf772fa1f6d578cce95974cd35d914d6c57c8ac2692e76bc8ed73f24985b54587685d7677a3bb264706e0b6794b9e2bc8b24d3586cd49aed21f5b501c3b5d9cab906e4da7773a675af2ad0b9d59e52ef95e4cbab3a672ac4d3659661f47e9247159569f50bbd49d0c572ff94e1dbe579194ef43da5af26f5829facea28b07164059c7e4d55e7bae305ac6d795945f48d76aeba6fd1d60562b6a84c9ad24deeac56f9092919c1332abd4beead3e9a915bad49b365f7f))))))))))
(br 196
(br 158
(pk 8 31 0x68db857cad6935372ac9b69017fcd980115957386caac51fe8c2c034b8740b0567dae872fcf292a9c8478a77028bc8e921cd2ee70bda59692470db9d83b85e655855b65442d049e21b2cd83a172bb5c3cfdc7e7091def3aaba92493d9545ee178edc9acf8aceee98ecc32bbaa03af2779e2712ad061895a4eb15dd64c36d170b9de5afe8c83c6439f3b2d24f657268aabe7391cf78fc57ecee876640b861d3ca2a2c95d25f70b47e0532d619078af8a81ddd4187531539245e1dafd0e7a11)
(br 182
(br 114
(pk 6 18 0x6f1513d7bcd5a2c160af26be4e6d735b0db575b447bcf5af3994e2b6249e556bbad168797916e76960ef92a8bc8e3781870f38bfb342ed6f7a5)
(br 120
(pk 8 29 0x2bbac07908bdea835c9ac049e3adf6732ba4ae5b651b3683420a87445e69f55793134c9407814d2539e683327772abd393cb45795d91c6f2acd6924d7bc64a77db1d23b44299f9bee055db365573a0d0b6c6b75a48fc6f2acd6c1c12052dbaf4888ecf72742f691545928767120c56676192856923b26cce9df8ccc91c7b7dc0aecdd675ae5b65e6759b7d9cd06847b67c9454458e16d08a9285494cbc694c7e169460389)
(br 108
(pk 8 31 0x62b5dd62749f06c749a7b7391da4f34a6750ad8a4a8b01eeb37e7b946757dcdeee80b2c96921e80f6b9d4abce55a72698fb3782f979a79de31505a0c0d298fc2f78d07cce935066b0bfb34a68467dd64f02e91af9f2ba2dd63f012f0b5d583d2f68bec0cb31ae9e54ceca7493d8bceee94d17d8a3f0b4de2ad74b31639d72ef918685eabca5c2999e6b55ecb7c915d591da22a798d6c345b4914f6558153722cb653953e494e603192fcf9ee92260547ed316426b02a480c4d2311)
(pk 9 41 0x158037593cae672f0138935a247048ae1a8e9f9ae4c26759ad7928775f7c355e95e41d7291bde830fa47d24b4b315bed9b01cd294ab6d9579cfb9c562eb67d062a4f7d80e16110a60147b6299cde5ef1b448e85b68355efe6b92ccaa4f756fb088a853252ae2c39a78cdb64b1df879526cd92d2a96da2329ca2b74cc23f0123bacae7ab9358d2fb9b302bbfe70039e979ac760b3dd9b24c3759f7379ab1ebed9b60f3f3309ad3b96c9e5e94ce57662dae997d7e93aabd725959f48dd5956476d8ab9d06973ec0c830185875f2334963f70bee67b6cf6057dc59eec46b96b82a386fb4dd2e6b02f779d57bf506254181a1701d7399c16d3869f5fa14c8ec1e9b8375cb35a255a4e7c4c1f928bc1781c94a6cd20f5d95d8a056ba462a15179ee1ba62cb44ad2abac6966d25d787ce134af20ed68533bf708ca6e83085d69b97b3455fcdacb1d30beceb4ae9935ce473af4ae62cfcdb64580b2c6a85e0304b44b301d9b7dae4970cb633e32d77599c84f4eb09bab48d262c71a78eb67f49ddc69d160be4b5a2aebef9cbeb1c63bacce4205a6a407753d8b22ae14dd1673f59ddc17dd302b6f499d0b12fce8b1fb44b07934aad796de36b4f6db3398eeb03f099055fc36899d3527b47731cb6de2c81483b6c65aec1dc2eb05a6e4dcd590586d10a6f9156bd222f3))))
(br 157
(br 151
(pk 8 36 0x19b4ee5fa1c8ed79cda24b0f1d8f7a1c315b9bc7ecf8bcab6be1e4a330e82fbc6fd6d9d5ce6cd23274ef0983109197e2cbedd7ef05252a959bbb592a20e8fc02e89d4bf074979d29bc65584f46739e694cf76b4ea4f16891b40bbc655bba51bf50eaf909ef144ea2f57db4ed6d05f25a6a4467bb078ca4128dfad14ee594c996b0733a133669b8fc2d66adc17b2d5c9bb47b54579b6f378c17dcb59a168fc6533a7e66cc9a6f7d956399e2eda22f2aa5da37395bde799ca4b1b4bf1ef5fb9c94cf22a7be5ddc49b568876557749a3f33c8acd4c5f2eb154384c84d6b70b)
(pk 9 37 0x21db6338b6b88b3661d9e8ad8ecb0563b8783a12a1c9fc48760517808cda50f6583aa73123d68c66134ddaf0cc1d09a1e36b722bc632fd7398965ae436337c9118cac75cebfe476bcaa450b4a35bb9de63f1e687b1285cbe907b07bc655bba7fb46b76d5a895b4312099d67c540943cff738a828ca453e4a715f94b93f8b3dc9a22c66472a94ec496522bfef2928e365b5d3d721b21f9c964465184c7e73929548aff895cf0f0d935af45ae4963f1db1cf2804ab1d1f91dd4197579405f24a29c365952fbde452691daf65e919f6b80cdc8af293e97156597f582b3a954dc0a076a7eb37b5c36c6e05d311949a6cccf3462633c05ff02b5d96ebc4bca2be752a1b32d51d3dc0b8ca16b34526f795ae5950f7eb1c750179885de50da9c0b164725b9c3a8a53c565f876670740a6f33cd373bca7a51b5e35adc7a1b33cf72295219cf452e74a93bc260ea5daf0d99ee77552f91ca38711405af01c52b709ea701627edb549a5192ceaf2b2fe4336db3365a1757ca727d3db539be5ae5eae07613871e9544fa9c83d6317bde69b5c6b697940ac7d1189676cd8fdf66b5b9793cb449a6c748eb8c9ad74b82cc73394e01059de6395c263f5d9ad2ecb1d907b34af8aecfbec263f37bad72020533e6b2da2f4a3bbcb8966bde03c2d6780e0ea1))
(br 177
(pk 8 27 0x5c9459d5370e4d347720e77b847eb703f117ca7764c4c038906eb8c07b347a6759e538a832662ad186a7140d17dd31f80f66c6d61e63aba6291b127badcefd930f786d193abcaba3f308764dc391501e6b7db143acdb5faed2092f148c7493cc56e77c9f222178fcafb6a11074f716c757216935932fd897391c7b33a2880e5fb13a4cf7c984459859d934ce9f9e180953dc25e18bca709b26476b9acc22b638e43f15179ec524d99ec9b12d1b6a328766b62984961235431ccd29b5ad64825aa6ac6d7bcc2cecf62f78ccf2381a5)
(br 147
(pk 9 41 0x32d530d95f3bdd9a1ec37db5a65a41e77e1b7948b9f3ddd59d49524dba69bb460e8fdef03dabef34ddef3c5b5e1274ad8b64c3325e320e971ef12b8cb6bc9de1fc3cd6b901074f768d96c354dae21e02c70ce1b5a0390768cf7625d59ecd7f64593cf6cb2a8df58c35f8150b8a230d16bff2b5b57632becab66c12a9abeae670e6a9abece33814f67535aecc23265b0f0c5f723bdef4efd275b6e7149de67867bde1d0d8a593539773f368bca021e37be6e842cf7046d70425715bbcc232d766dce02d13cd3717d7f12115ef78dd59ad83cc2c4a4354c048eb19e73727d5f007ad4ecf1195ef1fabaf282d1655e9cab0b5a22973b1e1c677d8760a9d4596d452fb57d8e0e97706ebc86cd667a2cf332d049a2294591c0a698895d9ae5e0291c9a7bfb6d9accf048b20dcb6e1439f3dcea5d58fdf768f49864554cae709fb44c22c99c57cae3f795a2a99586c164f20dcf72ee08cd36b82fd3d37671fb44366154d8ef4efbc3b9c04798558ed6a174fa6b5b9049af4e75203d9afb3dd72e75f75e4efd254cbf5b82cc22c99d967b15b36577dd2e4b5d68e678e435b356e68d8605676d11d9959676bf63aa6c482bc390fbf76b69ca451082d2417de354c6a9658a8eff824ab34655a48fc83cd6f19365f836f78fc1d491597f5d3c4e67b588ca03b4b0c3df0f618c80eafb4602c4f5fd95cbcda9edf654cf03)
(pk 9 33 0x4f074264566b3c7bfed0ec48c9a914add8a0975bca14db6aebee074264762b3f4b4624a160e77aa6754ee877b3deeb4dd0e7e18459d2f96b46d0d9ab766b18a48ee74968c83bde4b5dd0edf7075af68824f63f62a52a95c57d24c707529ec8af7b147e7519cb2abadcaaeb2a5b885247783a79b46eeaa66705ac7377a758ae59f0dbca31c1d6b2672699d7bc3bc3eb1446d398140e4b2c37dceb219278a57bab1459f4716fd6cfe2be5b6678a8aee15bb46a9a6e6d58614de9d88cdf946715c9eda4fcd897950f1864f0ec650a46a9bee2ac730e48ca213d85343e32b46f9d7f5aba5e1655360e475b9d4cf8ce1d27955e2246d2599d6291c96ac64da7d197bd2310876c73ce6ecd7cbca67c392a52bdd6e759ab762abe4b457f3eeb33a03d9b5dadf6a51bee9255e9dce67c38f6ae9f71f8772417ca332d06e47690c9ffce094facec512d9252ee73dbca091448e2226c64127f9e52ac752bccf38bee728a701e675f701cbbac4969cadf46413d6d2709fb9c8e4b2de242cddfbeeeb73865d6e73fc7e4bc4996bba0dc36c74389f0fac75e34af4430a6ee9341d6d86df27fa1cbe817739ce7e3283353d2519a32b8c3a9952fadaa95ee706ed68536d92d1952ef91100f68c07487d667463fd8ff1d8397dbad1c96f34abf))))))
(br 168
(br 162
(br 181
(pk 8 39 0x58df7c1db62c8220a38cf7ee5f6ca95e41e276fd67667150d97a7ac6efbf7f337985f62b0f1158f582c4b1bb969075c987ac597dfb513569dcdfae5714445a68ad17dea7343d3b8794905b6c05ce85d9daba615eb072097a126ad8ddb280ec12ba8eba62c8a2b76bc22aa085f0d16abf7608083a9ba1ec1c510895cced28e35ec1d35164ada5182345f2eeb933ac5fac74ac93697196fa02c12a4af86d6a5785a8fb11b5d28aa4a576b)
(pk 9 45 0x7cd5bb04969debd364de28603b468bfb0292d4eecd624f360a39ab29c04c34947ddf676b92cd6e970129cd59070c4dfaedb418ac23e7e1c6d093ae87158280b5172fa7729cd628a2c3cc1d2add30129f5d24d5a772ca788da7fa1eb7458ac1687113dc078117998e6c825933bd3729c3b02b120b459e287a4a1faceb571faf4a864cab015c93c821e876f332d6790c4a8af277e180a4d4ba2faaf06ecf265a8f9dfb5172fae53baf4d6126c1ef1a86025442dd19073642b87b5a019241e1e9464f9851f7fd27121b0148ebd0ec9a2cc5804ab5c86d0b858ca53f5adc14ff6da992b9e28fa7743c515baf5160b2a1455f3f6bc1929da331c0a2dd59ca8f817046564a34b8764b436b71fb5f0675b9c8e22aa27dea3269b5c9e9735803bcd7a779cabcaaf4d488c8efb8b6907b97da8a49ab4ee4b34c369b8c8752990f0891c3663b124f8b03a4f92d2ec1164c7191d822eb4bba6bd7dc59335160935b6adf4513119fe02ae2ba68ab7a6f4dce995d2e6749afb8aa4d15b36f517cd5a2c445731d870cf12ad6a0c2be185760a1f87f695e5a9b2bb7a74d45775c5bbe8ee51845ad259f999d0d9e22a8a2cd60a860ede934bb9076766f4181dd7d892a4225b5d95f02b8cf70dbadacaf83a549bcd31aad76695933ac2a747db657c352ae9522a03c64a731dacb302c74b292d72db2386d170e32a5))
(br 157
(pk 8 38 0x3d0a813a94a641ed6a57969d3177c71977394a31946d268d50b4cef7b5daf5bb6a5381571bc66f0db12176efa9d0e029b9d7e23cf1208d2326e798f49e336be2daeee90f0d9e698a6ed7b5dcec718e3d3592b05aed7958ce751ea1dada75265a7bb5a38d17d9d85a6f60aedceb70db5d377dc31da34dca73dc96f519862039053d96fbb1204a37bcf106f5e0557323f058043663a2def28c9aa1876f933adc7e6b27d2e843d0111d0e5380cdc9b27def3bdf77cc78afe5)
(br 177
(pk 7 37 0x73fdb0d8277a4ba6bbd28e1e5ef67c9a9a80805934b334d7a4b7ffed82788cc82f2b266b2d8ce9658163f195893bfe4aedabde970167ac63d3d8c488953dc5633fa456538c4b463203ca7f94a65985358bc68bec99b2b925bcaf8b7d1f158c9b352efbcac319916f8e688a1f2cd2bcd595955edab2603c0497a6be19f1958202e9a6aced9b26d7d9a2254c73dd2b5d8ad6b9d)
(br 182
(pk 9 37 0x7592d164ce092ac9a43cd6e726b5d7ab191f1583db6e11eb3e08b1b9ee77e14db282bc9b2b4b2baa98b1196c079d4a9618ca4b5b562b5ca916549adf2c4bab2ca2a1170b3c017f70908b3b02adca91aa7dcf5ad756abd2bcf7efe6698a91654964ea4d5bf5aeab23bd86bf5e18ca6791caa0ed2334c05ef5e59a189369891ccff97c415edb1982d88fd89d9bf63a564ce82bd256343da331ca730cc329da89df98e92f19666adced1fc51f55e2767e6a4cdf9a667b07965eb45f6d934d1fc812f6cec4d33cc743cc3a457ccf3d98fd78a69478b1aa414a57cf30ed6e53af40a07787f6d69ee5aacecb31b483b6dc2165839cee116d2a4ce3cc0a7d676d797755e18821aad8dd4bed95ecaebb07588a174d6eda9cd83b6c16ffc5b5ebb0155e77e5490588d9b1aa5ea17195f6a73dc83c3126cae9762496cf1ec04eaaa57ccf29caad6627e4059077ef87d66b2b9656d91ccf20b3b399546a808ca53a58f)
(br 147
(pk 8 36 0x3db1404eac4a2d5f3cc1d916bd23b15ed936d8b284ea4f7756c6e548fd9a595a3048ae8b1929d4bedaaeacf71a75d863ab81775e37f33f31fbde9dc170e5b70879996907aaf43e69bf52bdd301ec4a3eb1f5b5aa5f2ccefd8dc9b7dfb4b3b794a9145b6638094e612bc786cd726bed1e0249ac1df6fd1590fdc87196293486be5701f1641e1082c3695807d83dd588e8a297198aa4ae49a57afbcc3126cb6c980853de4b291c2ba143eead247e9747d83c11a2f966abebe7b8ab5c9a918ad9374c67c5535269e629cad2ec9d7d3e5f49b65bdf896783cd89c296558c146d909046d5da1ed1d7c3b3ddad20f4867b477fc67817094e7555)
(br 149
(pk 0 0 0x0)
(br 69
(pk 0 0 0x0)
(br 117
(pk 9 36 0x7bc0757c65628244b7dc1d43c120741483d83dfcd9e49b2b21887987339ab70bba598daff8aca71357bc45af7cbca6104beefb1f11902824798b20ee96d4451f2596c83a6203d343c99fc51f778be58a04f95ad05f26cacba6056926907bb335659bdefd1651d57bf98558dbe5e530824f9212b6fdae332d55ee5f6281d7e91d29996a97d9e49d72fba641c0ad7b36c53529af4eecdddeb0a2f8bca75049f69a41e36b512d54ee2cf09d61b5759b3c52eb77cbb30c49b2da6e476715b3d631d6750d99c8f8a7fe187da1c4510d0faaf13b52656588cdf90774da366d634bb15d603d7a92614d2a01ddee1b14ce9abf4512cadb33d6302aade55b91dec329560488a1f55eecd88c0792cac9ec542b33daf0496d0f0ec1d20f6b5718dacec369ba3ea182ca393c907a57b5a0dc11a1ee747daf7990ebb20f2796da3e717d94ee173fc4c768cf603bf760e9dcc2f9625632ca67497497c99ef8b128ec5096e1be2ff8cadab7d3e4a7fb27943e56588c10c9643cb62b186665196a87cbb96fed83dacaaf05f78c9d6d4654d5ebafaff5deaba94153fdb692e104b5b48e0be2cb149b7a676bd5d3d985e5570d7b9695fada36b571bc65185a5dc651b4e64d057b1d6d8a2bb3522a41ee127a4347def67663deaa860f0eebaf85d9861df747d23145b64720f2cdd9b85ef6793e4d8744ec312bbe5896193cac68798ed19f253a5c129ddef2ba481129d9b0ec320f55e59b85f24fa1f395ef0c4ae1d43cc7145a34a1f760ecdb11b85f6b9308758968c8fd6f63f8f)
(pk 7 26 0x3e248f1265aeebbe2b0a73098e366b69045d7f6ecca90cae72e7ec7e36b6c8f1f3765ac631c1d3cda314583ac6328ac9a977091decfbc5047e77b3eecd31cf364c9f76685c5130b12b1abe75e2bca4909659d748b2f92a47f862a55)))))))))
(br 176
(br 182
(br 108
(pk 8 30 0x10679b5d969202ed3524d1e9ad8539426f90944d76db04df20b4b7750f046ef8b28335c791d6ebd19608d0f58d9e4f7e8fadd763fd10c5b52da12e57a34ea3a2dac1e7b907bba6ad0f37e18aedd377c9ada92f3b1447add8a4d7ca7466f3ec2addd526ac6bce887d77c540cd7b35ae2c9d59b628248516ae1ac5e8b7c8fcce5382df7af611ad1e41e5943eadd8dda25d59ee94cea47e6ca5c54aeea9d5f129cd1bb5b64316677c888d1a2e0dada94d25a20b7c908033d459096c31754bd0f4f116e75b68c7e270888901d9687be27574c2d7c82cd601c78544e36d3cbc7ef90b43f274071e49366ba603c166cd56d941467cbd1ed180c6d7f326ac61112b2c22b19094e76a2ceab733845ce429e0b55b6574dec558a94efb879a2ebefb82cf63d68c7be26142ecf)
(pk 9 39 0x559ae71582d9b5e9091df209019855362b84831e92deac504bbef970984bc2c8be3cce94c25ad62caa6090195d1e42f6eda9f992d8a67709da837aa3c54bcc2d49f29c96a9df96c9d194a7459bbb1bb34c74af0c5cbec1cc22b65863efacd25092ad0b95cfcc8e8374dae05b0c56d1bb4c77db5ca770b59f28bbd629966b30807b58dd6e75203c12e1629791e57497c5a2b8d7960f77c10c3ebe57a2f41817b67476e94c07baac57081ebc76a7aa6e10ed4af9016fad715fdadd06cfa3eecc12557a4bebcc366af4549283b7036291619cf43b45e7cea4cb5d5a2f96501e91b46034792bb4bc0e458150b7cc5a538f11272b07862cb6b9857acf1a3098f5241254f6471f892b73dd07cfcc17d9affa3e33210b4c24e5ecd48fc22d7b1d29b5ab8c07af2efb0ad158aed2e06eaa2c73be2a9a5d29a1f32d3bf77c07bd5fa4b66be4ab689ef4619157c85b137c539217cfd8f5d591cf66b3e44e1d99692cb5417d77cf86eab84d1709ac8bf892cf60367c7804bb445b57ca436dabab1b85be8d5269530704b7d5e9fa3b9ac1dbe294de36b59e57180f1aaa4d9ad1614663f754d977c82e126be40cc27b4a0480d1e05a3dcfa3da2973d93df136577867e68be6b43cc3279857aa9814862c05f92f10f47bbe4f20b4603f884d9e5af07f720f))
(br 157
(br 82
(pk 8 28 0x8a563f214799c5f1619ca8f406fbaec01badaf1785a0395df7da17aeccbde677ce580f6b95a7500e08f9b7d8fcaeb7fb9ea8ea2cdf805763d2ae3c6494d6d7e715f2b1658af932655abe0962be563178890578cae7eb3a8fd4302df22b1ed17bd17463ecd67301ed15eae4ef23b9cff19a86bb14f1e4e80fa30ef68de494f3179162d8dc4e753dd23f1008bd9b7393e27c0543b1a4361576039d6e70579047e67365af2d8bf4694de33bd1f02e8f29c68baaeb5efdc7540d76422f29c031629edb13d093c9348fd52adcf795c9475f63713fc61e7693e0b33be24b198176ba863f17b5eb91380da24a1f1014f2b8780f4790f1927f385ef8b9d088b1690d8e13)
(br 194
(pk 0 0 0x0)
(br 204
(pk 7 37 0x5ea2c545e035e41657a17b49a3efbecd149265453ba6291012a69b366b7a73f31948e85dce679d66792c592d43213521b33b6d5aecb45a86fb67cd65e9ef1d7ce71591efb153ad1e8a03c9a4a1b6bc1bba7a30aeeb58c05760b4f2553ae3208fc2bac69ee78b2e5a207ed486f7b9d)
(pk 9 35 0x1f22cb1206cb353a232c545f0c5faef95948dae277bd2e09459295c66bed3d89774f725c2cea496916b946e9b5ec57bdf24a2b0385eeb04ae4168f7395c8f6d40dd37bc68956b282a15caca7eb1a73f34af6762891cefa15d82c8fb460694c53e7d3cbeb9d1eb931ca3afa86f781d23f16b5219ac5c6b136407ed7db6a4aa9996a719baddf046e9b5e2b7cb14bd7ab6a7166cd67f966638c9d483777cad04325ae9af22c89ca7759799d1e1eab8a84d67d9b43d71bfecb38be2d6becea58513b1484a73d02bdba30b7ca8e928ac03156b82ca77c9b3761cdcfdaef90426d1b0a4e94e4b6b5d3215e44e64f74f486f78111e2ab8cd3668cd7a3d6b8c9b35f48c35f44562a03d3ba173bcb632595d64f5e89f12a77bc6d8aa3ebff1067c543ec1ed12569c410cff73b3b60f5f2ca7c58a1e5f62b4774c439a27fcb5eeb0daf5ef13c5b5a90cf76799ad76bd635c6714ee75e2bd389cefcc77bc9a1b019d772e9bbe8784d1504addf2c9323abae5969dd3505ba64b58a458f58a4b405ac9c572c75960b7391df3d6668256e4e95119a46bb0dbdec5138188f8f563164c729c256eed19458aba67549feb7bd767f89da36b97a79463f0cb6c36c5057821bf55d269593fcc77389a022f7e9fe063f24999edaba691b460b1f35329c7afb8f23bde276be889eeb6d48f47669cc8f5760e3f0435e924ca8a72289c5cec54fa02d71959dba64d13ac74345))))
(br 162
(br 188
(pk 9 35 0x1f612c30f2d19ab01d352691d16bd309eae70db12bd1fa020b73fd9f72ad536794af3dcd35cb9c91a3e9cb5c36d1fdb5a2787717b56a20af4ee22d860263b9c3b6bb46c77eda882bd3b9fe971163ebb36b82436d1fdcf720f49bd32da3574a8baa8be95e8795919a3e9236adc0412d69eefbf05786cd5b077b2a627d7da89513fcc3fba3e9241e1b4e4f6d69ab572bac1c0b23a2fbf5393daf5aed44f10da770e40ec1eda9cac48f36193e77a1ed18255d31ebeb8d84f7ad7643d8655b5ca73eed12a5f7f328c36879355cf635563276bc2b89c24592098e68b093513bbe42354f6d12ac4b5b51929dfa16905252e2c87ac73dc315e405a36fa1d824c396d405fa11798dbd7871e7dcc2eb3a728ce60b0167613addd661571d696b6caeda811c32728d3ba2f87228aba8b1b56233cd8393abe3d54d856e25a596b4171ebd0087936cf30e5d64d111a73f3495eeb9536a0efadb2b5e6105986b74711c6553624f3152bb6b1e1b6d83b39b5ee73d8f62c6096bd1cf68f798ae1b3c9ee5451f7dc36758ca30c9f7fc128f59bf5afda96ad94c22a79b3c9ed9a11caefd3dc3d869193a33154f639de3da3c9a57308a2cd5b88f49e7d7a3f890970ed1cf6ebc30c57947cd98a8ac2cc4ed965ad5d8fbb5ad44839cad95ea4b1952bd768f8794e51cf6ff956db058a9f7574516255c05d79d993d631bbd15f027b27b2c36bd26e881887a49079efcd34ee545350b5232b27f8a26ac9f7a8ab3b7dc4e1c86cc2c70c23975a9c9d5e40efac83c513bf77cf32d9ab6236761b5d98406922b860e5b55ead7aecc2afa5ccb4d587d57454f60375e24fb89d6e0554cc2db8b0363209624657e84d2ff60574d17a32f)
(br 212
(pk 9 35 0x2215b7d29cc29131c3b3355da25a8b3cb657df953f34ee1b7390824063ce3c960b0c29758cb28e23b5d4be886fbf7f3395ff3bd967a6fafd358031de1b0ae987273adc2d890a9a96daecef669ade345f7e90b9c16c495b3c813ccb52d6d729c2395c397dd253ca7739eae5ff1f71d845536dadcae53a2f8f4b58f0aed75ba3d258909ae4169695638cb43c2663b122b489341255437e90aa635f5a2f91c164b63ab7032c709bfe425382d869e4b54cef479eb9fec0ae347c3d0ed0f74c128f58db282d9d86c0161ba65382497ac1c9558c168f0ecb21e8add60b29db6e77dc9d0d9aec76795c6c755368c1e786094ad7739d68f3d5747fecfcc15b5d5d68d10c313bba3e28b6543ddf6dac60966bf43623de62b364849584b295e117df90774d7602d9f1ef5fda381c14e79a56bb58cd9cedb05b5a536372ca9c9de1e5762b0361bedae8be9114efb73b5d25292dea0571ba68fe882c8724d2a421ce427a53872daa1f54d5deb3adce8ec930ec4f7e876e74abb01682779e6549e4fcc0e95e8be41cd96db45a35bc588b7aa459ac4872096fa920be7e6034a9ddce3d0595b59e46531c8401d0c3b25473f03b06656d1b7d0ecae094a47210e7fb4a0b0c471a45b5239080876cb1b4afd63570d1f6d935256e2395cc24d30fadb68be0b4939c040b253c4c31e7e67f935bea455d45f2ca926764d54df7e331fdbe886206d7d7803758f5ac54bb6372d47a77eef84ca728c56dc75f4d536bdf63f688266a4f30ec6a7ecb4e74ed4407996a933df9ab77da374cc2d7497a70c40b80dd601b6a429ed61f70d1f2f)
(br 204
(pk 9 35 0x20538b3e3368ae47e422b0892a3c161b4e48efb6bc06e7272f51639c96daf64c1277e855789d24eb1eb3e9dc7ed17e872053bfe702d723201c72daa2f67c3b4436696cb373a79932a2111fb5e7b5ebec8e428865f4f743e14d88c3651a4badce5b05863a861cb982d3c6141f64d7a112689daf1f814547614e4f1c96cd596a927b2f13c30ab0c391593dd642e72488a2f92c3b77865ea6c8441642efb5ddd7fd1f7386e5c0f5092a4e18427b3d73a7ba6b91784f4b908c92d0e5dd089e2d10ef0ca8a2f9076b49adb7fc13e1bd8fd5d73833eb0ec8417af12d2f133be2d22bb23c4e7ea7b3cb5a8f9c55d4b86db65b4af5ca2d9ab76baf459658fbc33ecfcc15e544acac5245935602b96b51f66cf417dfacd04a2c0ec12cd9ab239594d59b868b4a18f871fd67d8b215f0c5975b36cd5260775641d17dd55751f6b82db67ea5d76cb27a482c560a78add164d2a16454aed690728ca8ac496ced243caec16db0249a7fbf4c2b16dadc228e4a1b3d80f4780a7b279590daf49ba20615960fd9b36eb3f0bb1da6a41c07a44643600cfc564b625aa9c84fb32171659b02a4f587ff68b6ba5f5fa31f616422f6da48adfa115e4ae6facb4589e7ad12d105908fd1dc27fdf58b2027e959a273210168960eeb03025ea1f4065e0a3f4f401ced8ebac22d10f55355bd38177551f3081befdd325478d76d93c9a7a8ffb2bb362760e164bc4f2517c5bd8115c98e0b258da327e6355e3238ca4d49028090e1976c302a3da25766c0d2ed71d7727b046fd66d1f0496cac814bf5f89)
(pk 9 38 0x1ccf6d1214b872278f5d6fb6b6bc692972d9de1306e4e9468f0ec1d82a44843e8c86f0dad47db609b5caea1bac3b53836439494f0253b2ce601491dae43e83727427a5a4d09af48406eb51d52fa1f1fbfec4608c9f5cac61d82510c3ea4aa65bc36bc361cda212f6c70a8249119bf576034436d4cb5ea051f4eea98ff018bce6db1381b8b3ae74eae9078286c618cdea5e03d79df60f0a6bb5cbbd1ecf21335cbdcb37777d724d3cdad31c26035ba3f45e9f46619ec79c7af4061f42c0996c3b196b86d249e424bc306e3cc3b26b5e165990747d22db5b8cc0403619cc9d6584cef28c66cf201b5f44ea5e9ccb5df3ccf6b7d1f382a6b4ae726bd387d058fc7a27b9d1e3f1944f9b366f1a0f8df59f08a56b99b58ca82d1e27fb35d4357049cefd01e77ef5365d50e46d3bd9b589e64b54c564ad774cdaadc322cfdaa6f4ecd89d8370a677e1f4bd24daf5bbe2a57006a99573a489d4329dd622cf2051f022068f06e09044a70593c56dcd9ba635a3b87d25adc875ca9a4a3c228b3ddfcc54a705b37d62ac5960ecec5412da907a48080d8dd16eb1fbd4e9ddd02ecd87d2f051532ba57a909cedf57a0925acb2d46d2bf58d52d51949a920208b44e6f4e87cd99591b49663b36bb2b819d62b27593755d366d2bc062cbecbdae0064b8fb90bd7816acb4fa1aa68f3d0559ea3de250d179b72d049ab4935cb2e5f3ddb5415e36a2ff592b5e7580b1d356cd81a9300c3d575839280f360ddcbed44a343dd32f0c44e577bc4aaf2398407))))
(br 161
(pk 7 38 0x15f1fb5ea1a4bee1de1b9c6554cf61995c122afb87606c5ecec12fb258fdf70ecab68d7fe256d01e168230f093279d62f0e5e641e0893a6996c964fc4a437391df22704746d6b3c934f6e17bef517d628f)
(pk 9 41 0x6faca755e729e61e562614bac61cb8453be2c32752ed199dbeda361a868a6166c63a1e7e656d78dad2d5a23296aae57616a5d87f71d80f3bf3acea4b54fcdd5a2faed2e031d642cb29d06dd2987261191895589e656794ee369cca331c3e839539653fcd9a5dae133cda37759d8fcc28aa19ca18f232d543eb1774ff7dc9d30a5ca77a84d79023ac56cb099847ec4af4f3fbc33599ebe05f5fc331ddf2bb84ea4e8c84c019653cdd6fbd187d708b2b1c9d3384c22a39fe1366cab139e6a5f3947eeb4773c4d4a5c5e751933e18ecefccf30d892ca5195c0bbaa5dcdf966fd2296da315669d4c70764e0b6b4f133b854f1e7a0057bd1e2a3f61bafee0157a3f05adfeff12faa4db29e9cae11d84993cb3c996a624ebba77ecd7662f2ca79827a495f460b619e9f99e24e8ca3e1b0edc35f20f33c88f78fcab758edc2c33cd5f20f32d2759a59409fee59476c2b1268cc7625e6913c59b42e0ef0dea9723e5125443148a9d95abc93a03c26b73bd9b217dc7fd665a77ecd189028781203ae576ffbcdaca9dae33c49f619debc908febee18f33cd7cef974daf09cf61d95f3bc83d2e754f486d19858602515890e5f76dbe58690cc2731525a0515de99ce1185fa0ecdf82bc5943d9e5a301ea1bbef7aaccb51dcb62a7525a51adcfb3f48667eb45f144efcaedb3f47ec348c646573adc83d21bbed19df8bc9c1e42c8ed29b6504603d1dc394868796677e5b3384d23049ec6547669d661a396c9267e659a2fb4632fb7ddc2195fcf9ca7179462a3f2b8b35f8f8b00746221868fb47e38545793c849b3ca6265a0befd77ddd3bf274c25766872eccb283d28d7c3d1fbcc92221b3db9c83dd32399daf4d)))))
(br 188
(br 157
(pk 9 34 0x9e4eaf269a5c9f3cc058a0e84c3b4596c66b9378bc1b84ef797e6f7fd2e4d7eb15e545aa6c481e56333ac1cac934f131cf345aa69e02c50742664bebbeb76584fb50aebeae4b5ae01d631ea5d161e3ceac6c1e0af7958e96527ceeabeb1a5d5d458cc04efdf5536d4655728df2c16b82573d60b0163b8f1f8ead123c8ea9bde1680e778ac0adae25a25ad7a70c5df775435e41d0ec2177cde5a744323adc7ef547b44bbb8902e333fdcff2698f8a780e0e86d5f7385ada93eed3cc398bd3da2276b4d37c86def3e2cf874beb968fc2d50dce56ee97a8fbac547e5aa7d27571814de16adc7fc9dda38def104ca5c327102bb5cdaca1d76021cd0ef15e95274ac313dc7616455f66f2b89d8af7a8617c7d9ac4be2c78781ba611df2f2abed13bc862c75b5957456977962daf03ff4a17c8ede65f93cacb6d931fbefc6aa462773858e33dc9a731d61b075af438ade58b7c89ce6a77bdd56b8080d96099b627192fd4e77ef785a91b9d796762f25757465e57cd7d8a92f8b6b657bcb50b5232fe2cd254119a2567988b42fbf6cac1e2daa4dd37bd9da6a4d38b2d233dd312d562c9aec16e73980c653c8f6bbece63f13b470712cf)
(br 162
(br 151
(br 185
(pk 9 30 0x2fc3957dfae7c362305825af3da3cde75c96897dfb49b2aeadd37076eb2137b9d970f0f7962749e1d9fe73879caa5f14411aaf014bb34169256db3ddad47cb1aa6056bcdaabb5a38c9d439352bdb63282d1e6137a3e1be6e2266814c28f8ca5459f5260b479bcae074ee008466e095751e95ef4e7f93e410d82c3b01fef7a02df77390456cd3783a1b111642b0ec3973aecd632fdaf3dc362899d26a3c1dfdcdf861860485a249d47cf7144ce8724d37b4adc3677a5cb2d6a3c9641d3967c96c3fec79b2c364292c1dd63d01c695e80eeeb6d1f33bd55cf38b6a530a608c5152659aba2b7a9b2110b572ddf59f3fc0aabc656da4b5eeb208264fa49bb924d729dc6502a1dad6db3e6f038ec3c83b7ebd87a050f202df55317a7a05fb807c5166b4ae5b6610f6dc229e0ca4b3d2cc048f113da536b692d1585930a793754c968ca7b691b13c9659af45133a4ebc61315b343bc30f3f6c7)
(pk 9 41 0xbb02479eca88ca4d15026320e95cefc564ea627b03f6e77df0d3e9eeabc19d20cdca8b35f76bc562f65811342bf679f3dd3bb35ce8fc3526c70b2d1366eab9c13db389969df2b17831bd48df726242c7c4a4a3e610caa63ccb6b7028aa5dce1d0c5249d2c6a98abee0398442fbb5ef6d94fccb61c8f3349de3b2d5cea461cbf5df1e9ee67cb7cff786d6a3e2da3efd67c0ac74f360e4b3080a4bec618ac9d2093cae87d4c92646e610f27102a3e2da6afb60ae58674e94da5966102a11ecaed7c94ee3b6699d08583cdc5e8d5274f6574386053dd3baaf2d496809e693cec70359388ed1f0750a5cf3e7012cc54acfda49be83a7b7fcb33fd2bcf30149bd1b444cb010c71593ad78ca10e55781496113cd252fcedaab13092dc4f58a223ebb7991f7a94c9d37768960f7a767c653fca8bbaeb7dd2e25c04450fc4a1f2587783a42a9dbaf4ac362a1cd3d6ee76892498b697d7fd5783705f6b54eca3775d65a879394f7258cacd3bf099bf4e4a8a6ad790af404d154c863c73d7c6c2d63c38abcd4a2fbbefd28c56c493cac934593d8ca61fb2ad244f0ecb632bfecd20e110748f96d6e598448396a02d65622b074f34bf3944a2bcac8cdad65a4f5bd46d43887b73da497e0ea6a2caf5d60c143d7f64b5a22c9fe8fc315ebc510b05b627edb53da4b4815a22f422b6f))
(br 171
(pk 9 35 0xe422d12c74563354cc2cb1ea5c045522b3093a6a2c839439906e14c24d6efe6056236faa9abec10fa97da9d38176373a966af42b37d308c952b18241d098a73cd8968c6649ca77e10f734f63a6e5dd4cbc9a023d13e328b61a3e055d98517d4980ebd13d247b83bfeda8c4a7dde9b8370893ab8ef3cd4996c0a674666fdf71957d530fd275d9e7b632c21261c9ed2e2c89d9c4ff4d4ff95101c33f38f072c4a3d2ebcb11b2c1d3fc2c66c7b2cc22b178ae548451e2fd84ea5499f98ca728b21844464acb6a2ca3f072688f130742d029c4654d5635b8b22f658addec127fb045a4b0d9f625de5e6154d5c7a9a8b28f0793d97edf55f2a2617e95c4f4d58e5dd9ac4a2d6e34cef2b088ca9bfd9e654c2c39eb17e32bed2bc3eb6ab72b8ad71a0fb05df3bf4dcf354d8dd49aba05199ed2e0b6699d57dbcfb379e2926109f6254ec36b472fe61f433d637beda2424cad010e55d54c9a971119f61bdd7)
(br 186
(pk 9 48 0x84c2412a51f5d99d074f31c67ba579deda80edb43f4969ce552f907bf9b44a464e849817145ce80814de18749655d5261663d2e09159f61b73969da893a5dcefd3e8627baf2e5f2b20e9b34ee039076233bca703ab973a7f9ab01d0f492a5cec49de1367dd325a336d3a775bc5a3e1641155a7d3bf3dda246d2cdf73d80c7aba57cd33bcf6247f68b5e4365b4dc312a53eadc6483a3e0b4bafde31b4c20af72fb07a7767d533d32d869b9de5593cb514ee564ff739ab01d2e929a95f595c69c3239b29f4b550f20e4b51f4af25aed9d96ca73786c0a9bb5a0b47add96116d3a0f946a4d3b8c8cef0d370886547e0e9f49a95ff73fe53a3fac9c5fbee13625beadf44cb056331312e9e7b68985f6424b7993c9ef86ae8268c8af0de2229f5fccbf04e2c80e9c4b5a6fd72be55ebca9b5eeb6b91cf575a3cd2593d8236b9095fd1138626bc222b9acdc9d870260e9d6d7cb53af2616bd531927c8789ce4c823d19217749e4f72faff946925b69131e2df55cc3861455f43aa66f2bc5a461689efb2143dd6b930a1ca34dd16328f8376dbcc6f3d5f64f9d393c97d4434fa674d96232d90a5c1b9efc29a2d0f2b28730e7d299d4add5f26ef32bbaaebc4b5a09fedb65721dd6f66f6bcc2c72f)
(br 181
(pk 9 34 0xc31b5b9bf20e27651b1d73ac46b947dfa6164c648e675ce79b1213aa602473df8794af2fd5d60e56524ab1de594f154d16c1c54de36320f6ca5ed74ada5649bac65fa3b9695c5c9e632d7427b8177f32b6b5a412b28b35cbf4772dfb01eb5bb6c9a2fcd5bd49ab1af5839561aa02e995923b07ad5d11c4e4d54d83fdd6e127d9593565761057f7a27ad78443546182c264e946d189c2316538cb2dae31d10dfccbba9dbd38235e56241e38d17dce131b3dff590760a578a273016d9356e6d4a886d03eda77f362347cd954d8dcbbbbec49e6d7b5a8bedf4ac9352bdb6b7165f628848f749bc1aa2c9e65a744306e5f53eb44a0fa3ed6b04a320e1b6236da6ecb02693861b4af2ad2ecb279e69f483b6cfb27e8d89d7575af570ef09b2d4e798fbcb0999d43c3e9655ca5cf30119d193e51bf47dec6e9b5c7ac74bf2acf34ba1e9aae5f6d1808c8b386922b93ad2c75f69a99d638ffc4a8e885893cd25d38b2b230d0a4ebfada25e085de3d5762424dad20946639f981734d72e999d4b82c8ebd2dc5e58daeda80e77ec7588cacb5e428f91d5de64eb49355368845170e0b2bda99a9689511eb3b73becae92fa77379c4517dcc2478f)
(pk 8 35 0xbd1f6094269bc605caca6ab774c04f755e0be0568d890377a5f956a98d977a21aba79b46e991c0bb590041685892cc2cdb2ef55e474f309e9fe93d69dcb29cdb63fe59b6d76799fedab4496ae4b783af416472709dbd2e7593d24efd07d3e946efb34dfb5e7123ae5a2bb67cebc4b9c627ed5f689bdd5b34b34b91c2787ae4d1b557309352e0b5ea7734d164775605d351383b3082d1647eb25b0e0122f1b3bf77ca966bf48ec4b9c2f6185399427bbfec4b9fefacb28f4dfa43cdce1260862766fcd34d4e7425640737bf48e55b5c4757c12a99dedf58672821a1e425689d9563221334d5ae6f26fde9158ebb75e91c0a575889cf31e68b27dd808acaf99625fa68af65daf0edb1108404b3624f31e95fe7649bab55e34e05cefeb23b6c2cabec2d11395e3c6d)))))
(br 182
(pk 9 29 0x6bc599b9edc23f6d99efd5e8af8b3ce0b22cafb784d867b977624a807cad1bdedf245be5a2276788aaf13b6b83d45be5534af6257a0b7dc07194f6dab5ca9160b7cb5ed770b3da24b73e0589df10a87ade22496b1cb4ebc99e5aa2be7a041d313f2378cad157f0c0c70a2c9682e6e679efac1eb4b7a2dd6eacf75e9a61ebdeead57a4627654aba6168b5f15f72db6c18929cf4c9390b17ec3dcb526458597ddaf75b448e33525646ab2df634ea5f28c049cc2ae99d709bdedf29722d9627194c2fb99d2adf2db27abed77d951f386497596c04fb3df9bda70cc30175aa65757cab1f8b2cbc4a3e973d032f096ba6f8b11b7d058f7acce8ae5e1b531c224e1242af80adcc4ae4b6422f0743e99d0cc445928d1f6d7ed2e39fedf71658e9fe8f9c52e518218d51e92c5e937a558fc0a6d47b532bb8409e19a61154d89f903006c300fec118e341f774049c1b9e614cb69733a7db0ca7191ef5832e613f91f8f35263f7dd86027eb46dab8517f65a7a995385cec483d05f599d798b69ee4ea5cd7af70c10ce70317b1bbf99ceaefbf774ded953bb45f77b09b85b9df23ec9de24efda2ef8840afb155eb7d39a495e2c4e26bb0a9b5e231602e7018f5893bf0b44e3f4dde6ea9f77543acf8f)
(br 165
(pk 9 31 0xf791c5754cae97745abe2c9de477383b838e32b4df9dfb260567c0425ab2b3e092acd96895fed9e288e75cb26db6895679aaf67d6ddf07586a4c5127df2bb7dc25b4db6f968b35ef5de24ae91b876133cccf63adb074859f7c563923f24f09fe0605aed0f624f37c563018ef67657f943e7e67161becb4e638fc04a8eafb7b178cfacab195cab1d5537d95cc2b191deda23f7dd3b8c34ddb296c9d5cb3e1887426a991db4e9ddad688e53eaece17da5d7679a725b05b4addef09a77308c3195b939fa618760e7882c4ecb353a7d1f98e542101c34af190311dc93dd63151fb451f43e918cc270b6b4b32db6dc243d862f0293ef5274f6d22a9a9cad158cefc66133cc052363a7d0379423cdcf687758abca4eb47120e49d5c98412f34ae9184d6357583b7d6d40c39477959d8fda253a1c56be3121da775ea4c5b511c6b16b4f77dfbdeea81777de55746a8722abb0745713ae32eeb15d9ee2769dd4e62744efc7ecf3d6bc29c8e42b28b1825b501c512723a1efb35ecd750d8144b627e4661f292e15949d5c0de574d9d8472bacae9b5ea98e5a33ec96d7c7e3e525890b2383a8b13808f59e7b6f)
(br 159
(pk 9 32 0x137493bd5f7c50f215265b09c0dd31080f85f21c853fc426a1b46cb3cceba432f609c07969257258921b03574b3274ef47d76db1d985c215c9d0ecec6d7a9f6db7b37aa64eabee130959467bcb62fc3b2dabeeb70c906e053fc9d7d84e873657b0e4bea930a6fd388a216a6a6157dc24eaa656cb27c658ec0b1cd9b5c67c127b2ba113a465b10a3e0e99708f6cedc2fbcb27d4e14ecec9c0576f509a868730ba6aeaf55f1f85fcdcf31fab8699b93b7b85531f607efc4824bdafc7fd7a34b9afe5349ed5f01806d7758d3f131c59279ee6cdfcde330b459db263309996d3977756ae9e6afb13f6d18fc9203b12168ca053521cbfe6f1fbca6157d5f0cf4e12bbdecfb6d57a2fae5a2610296535f0e73378261e41d37be2a1b4b079849c3f13daf2b9847a4e972b22bb792d7955fc31d6872b2e983b15bfec48e6ff86d3dad7597d06e875f8aeea5193a4ef184999d5756e97709bc85ec53b846569575f20edf2de126f28fc0abd43958b)
(br 170
(pk 7 25 0xa7b5b8bf5e815899b9d4b85f28733c60e4e6397e8715aa6e17d8168733d963558915b0c44f73a97dfb1badc7e977c951c2543b31c0e93dd9a3e5597e425b7086c5953bac6a991d1f1aa2c89d4370b2c3687b1cc30165e24e19267b6cf50e06a4cae6f)
(br 163
(br 177
(pk 7 22 0x64cb5586328e4767624b52bd960b01c0ab72a0dd8dd0f5eb5e059a919407074827f8f4b663b0c0c111441bb69d8dda30296de5fb02df278814d4ba85f8725b57c0d5326bed0fb84a93bf6763c596fe60527d9a756bc077d8390750f01d0f879356057dbbe5b2b2065920e5dda361a386a40be4fb0b2746d62378cef7941d059fb21491391d437962c7acf04516f6099e6031eb26cb33)
(pk 9 33 0x47d1d10da24adacb1c6c4695e41cd319b15f24b26b6dc2538a2f2814cf346c32aa18393bbba616e798769eb17d818fd7a4e61039329babe7793e6782c261b539ca330bff88e6a706e4eb07b69c7195a5aaee8082cea5b0284c3b5eb3b1f93e0db9db6cb48c3b5e81b9bfd9ed9f6764e87947794669ab1c23815f6067774d4cf39d3eced235eaed25ea43ca97729cff7947e756b99667b5c05e5495eb856e85d3c488e03a09279a91cbca4ea998ebd0ec542774cdfb1488dff29d72bd3082d9d82457ec6786d19e84db7138b24701df71a678b46c51908e84427985abcbbe9186d76f892cef7174cb36ca2faaffb0fcf46d097f1739cc843113d1f197c4e68786c96e721ccd57b1c87c7a475da48cde60e84c72108241d26b11ae42d48cabfb1ea49fea184e7c58927d0f68b9cc7fb97d33a5181426393af15f2f297ab9192133c36d8161e872212fc649e78a1c412cac5ad74d9f13a77495cb6c4496f3274315e4ef10badce83a322675b14bf5e4eae750c7a07dbd2acbf42b15be259e61af251ae50f01cac821b119a9738c909b333a5597d7c517d9f144660486c4e9af59070988eef8cb69c29b3ca1e51b1190704373b6c6791dce8517c51fb3aadd0e68e2bd81cb15e6131fff256a1f2a232a6e789ec6d8e42d88fd91b969dfccea40b90709be4ad3529bb0c0abd49271f958b))
(pk 5 15 0x1cc9daeeb12425d6c568c9f573f31f82c39025f175abf160525a03))))))))
(br 146
(pk 9 52 0x15708cbed2e0af0775a525cb611708ac940632f914e30bca95727e6b72682c42f94d49a5b238ce98b0479c12d1afa1c5e8f5d373a7d1966aeada246abd39a958aecef6bd6e42d760e6b0da0ccb4ae096376a283e6cc8e4b827f5b67be2da7bf4fabd5da536a2354f701e98909ad257ed69a6b925956f7b442d39da48e427b95160f25add5f01ed15d82588cbfc101b2d0bfc5b29d5430191550fe24ac1418adc2a773bbe7e6026cc2984dd58569f2a24d92c3177416cb0875d9510c53b93e59ac4fcd5d66c0b8cb6dd34ba0bbaffb9dfa4d93cef218b491101fdc3a41e918182cefb42821325b9ddf4dd2e92a1a471605be456877943667075063d19cf2bbe85d9f41a432b4ac8790fa78a772a48fa5fcd49bfe1b6bc11269e24119b6ca34925ae5f12fc3913b775ce2cc3984efb15f66ca492d5d30a5609d5d321dc2d2fb0469f56e2c80f492a578baf936f3)
(br 204
(br 182
(pk 8 30 0x1d7f618e06b2889192b2a9aba559eef55db468b6d41209b6a920945a6e0726b3ed11162705888d184576d9755857c83a54935862fd8ef78194e058f5376250f61a2cc76b956d41505cfbaf49d67558526badaf03775ae42b71fb4c1822d2104c7c37cb843bff8a57bed0f9efcea5ea3352655a0c7e9702b85ada83e2bce8897681b5ab8cb563ccfbad1dc9aaf8c70740cfcc8ed222dce9b9d3969c839774ee4b41ae5af7c9ee36a2f9b3d6d44fcdef5759d8597c89da57bde188cb1e476884e5db7a8f615f1c34966d06eb036903a5)
(br 162
(pk 9 52 0xbd5fa170980ea9b0ab1956cfb47f6021169f3765b46c49eb3636a5c0f40e7d5f1f9fe03b071640a3f79d8e7b81b510497b1e833ecae412acf7e3541255245731c1598eeb9ab3e0395d7a0e8d50e4e60b1558d1e06412187015246da9c23374a6f4e74ed6b36ea80f60e5720b2c36c30b5d58012b9f490dbad8ed16bd0fae2ccfcc648255872c29355d3c50bb6a3f309d62acf9f995d0fa7d0e4d9baa989367125b2cb35c8cac5ff28cab7e9e2976bbd49ad7a6e3f2d5270cf701e27aef12168896892a51edb21f9d83b511d68f20d7c07ac685d9db0ac4b5ef560f2695b59b0b55341af4aecf849b5ab8cab3662c6bdaea9a4b99af6bf3b516b41bb3c904c2c700e5faba3297016b9051fa2948b495bb5ca962320b6a420b42e3f6bda5372695d0e3aa6c9066e8747a2d8e0950c01cdda54325cf9ee8e7580eabd3541b5da57255b5ee7491af7587525968715b44ef6d394e1e4db5ea547e8dad5c67ba6214d8591)
(pk 9 40 0x7d8726a4659daa6539ad6ed726b5ec934af74c221b1947e8b1aa5768de543bf996a8ac45c3a3dc2bd2a9bb07348fc2bb3e1cfddeac4591547a502e44025f521b51366332696d630d9e2136bde532d3f35b92d238fc168f00e06d186256485229bc19861b38bba4fa4844a7659ad6e1377cff211f815227d87285c2d104a74ee4b26deaf18cc16ee8624f84c9167d24b55ac84de3398cd6329f4626a4e0957d259fc3d29735979239f73774d1dc3158d4377fde3f526cd8477bc652e4292af81a44a770bae3cf5fcc8f02b5e4d23bdf1649870d1a7a3d7bf154c119361357daeeb7f31fbe53715814a8c2a1730aeffc5a8bc6565b502f5f26c5426d187d66cada559a92b85a39d246d7c88a3d53d7a2faba6fdfa5aab17bd434dcb63295838f90135a515b510482d96051169ed27e6f968928d6ec747e4b5aebd0b416974dcaa3cf968d7255a44160643061d3dda20420ecd55fbcc5b123d418f7b0d244eb76bd475ad7f350cd6f943bac1dd268b46d789e0d718458381ba6cdbca3e26b624a74f6907ee6d7a1d25855eb12cdac61f4b6f93bc68d899a9de0393c8ecdf5b5141c59efd72e9a520c30a950ee692e12dbe4f1112fa7bf62329de513b7a9ad9b74c3eb5d5f1062b0ebe2c482c7a77b85f7d6bd2a186af9357acec55e5bc9b3775ce80b6d3135b2d631ea1dafa4c4952e11b5f24f494396c1d4acf23904877a6f0f26e1d2d5059ee2764da5de57753127c345faf780f3df883b8611257cc8afcc7)))
(br 92
(br 212
(pk 9 37 0x6b9b3658acce836090a3d4e022ad4a47691b4d358c7193d960b6b90e185606ef869b13aaf51e3327439c34bb6dc2cb2d865b353ab14c986064f608eb24ddc1bae5ea28adc4cbe97e77a44eeaf49a80f73a49bd29f98a20b0d92d865b1bd0e8376819cfc24d98723a3039da00f47ae4b2b071965b150e8368c0d1604ffda3cc207ae596c5bc8916f76a1c7d2b21b4a3d4065995b6d7ae1478cd719bc65a5a32a4da53055f6736bc049edb2dac4870a32b8df1490a6eeb46413791dd40ec1e7288214e172ac2b0a6bce0829303ab90b847db1a8661e7c538acb4e6ee0dd719f9b6d1ee77c482446ee9566194436b76bd72cb32d0a65944b499f18703f4b1620f6b079bb8895c96a220de950e2acb6c6f567d4342e3987a4311e4f6958e19076db2dae6b222d45068745908fd3b9160b47aed4321018de0e5167591d822ac2b5f495ceae987ab12d95a33158f26c0edaa559ac162887fa5a75439fb358b261497c9b4ba460b19bd563ed4948e1a08c8ffa49bcce328f28d2ee17382c7a045701f16f511d20a44ed7da2d0f99da4097c95497df82c28695ce7f8269dac47a9f869f00881b79ac368b26d4339a1d285457b6350c513a825d58f26a175b89e337c582416196d1e549dc5583da42ea993e4191d192e3d0d72a8b111e8053d2436332d804ff1503144731ca3d0f82df297c35c626f30bf04ec780cc251a4525af86820ce45de4d82bbc90529ae301f7572d1bbe071d61e90d83d6303aa4585ff2b5f139a0d8a4b4586cd6dab879d636084c9e2af1e8de737)
(pk 8 36 0xb1ea44067e635471bf56ecb33b6d536ba1d8a9741de56373ae37a92d240582187228f048b2d307ceac101cdcb57c8624f83d030885a76ac5f6834fb078b6a535752ef5210f2e11942e50db6ae9de9dd1e4d5e9791c9ebc232f94a6c1f22cf99f9b85304e8f1575a1cce7a01b14d68713b6a77b46bc8acee8bee9a5d579968532ca11750070a7df20e0ac70f48613109f63d2d825c228a0cd3432d54434af30d2a4616a6a87a0aaf19ae4649185ba32869a8e53722da350dff47a496c06d71d7a412c10a6921ca3cb78690d6eb94b82df226144394eecfb5c6b888ac9e03d71a482c392154fb525f09fa315c1a465949aa1a1e094fac6f3))
(br 44
(pk 0 0 0x0)
(br 220
(pk 9 42 0x6bc77bbea193e7333aa6d7a3e2c03ec9367965b07bd3825cea0c9d4ddae9214ed3f695eabd6ea1aa60dc6d1aa1374d62831545f6791445694d8dc967bb2c5d95c7a43f7861f407b5e4af27aa65733e5412d729c7b0ef4e3f0f4555329c1bb46873bcf701e5193e03691fbfe1f54334aa7af089538beb056874180eecff1974cc709a4969cb29f9bab3dca301e4b24b5f9c3e9e20880d533dc31477526f4e03d1e4b6bcb6cb1f99d8dcf10fa51935cf86eb39e2db667d3d9e52f6ac6c53abde75b9daf5bb5c7e4f0280167eb6897f328d255780f7fd3758df28f0faa4def5baf48b111f952b5a2155b8f5ce57c520da2cfa5c6504a57bde66cae058f153a91f8188b61a3cb2355af01b449af91fb4b152e08cee17d907af164ae418ae54b29f9b3cba6411fb6a4d15844366745c3854d61131dce670e5f6d7b0f5cf100d3bb3eeb6bc6bc827984d3758d5d758e506a98ac58ca8f4a5c934a76968ce763aa6779cec368cef15a0cce6ca5cafaf493445958d1e57150c5436790fa3f74c85b5208f4368b873c45d8fbbb112ca95e1f4bb9e25aa0d6362301eabc96924f6a25a745f2d506e354b6cf2d1abaeb73e2426438a93cb6cb15c39150987d4ee8f492699d63c32d3ae35743315b0f9dd65f4f179a860aaa6cf934aeebc38b21f6c3694538f4ced273928aca76d99f7584ca98ef554c0a0fae36796586d256ed7a1f5fb4ae85424be92ce21f5ae4292f88cad11655362957db8958ad167c3e8ca548fceabdd7e0822d21b7c94ec33ab8457235f)
(br 212
(br 174
(pk 7 25 0x245a26b3bd1e87b4663b124745a1c6a4c3438a997e3926b467ec4a5c696d4738a4751d04330a1747c59efd72354d935b5d283cdaccc186d472e130bee2c6b8342e0b04a3c30a533becc7115e95)
(br 158
(pk 7 31 0x3b5247a3348c73b4f6bac7a4d67972f9b2c2be4ce0b62af5270cea1b00714459ed494104a3dd348685c3921f373b4ddc96d94ce8741bbccb49d00b847a258f16d6d93d0eb70160108984de9181bccd927b6a1e59f5e4ef65a1e65a1880f39879e1a4a52b86d0e53f693a67628de36a4904e6db70b14ce875b9d40fa3)
(br 161
(pk 9 35 0x18643bbe4b3c47e037a97e779b2b1984aee695e474962301eabc4977a7baaaee24c3d1904261b00c5b010195a5795a9f4f162301e41d5d269667f8c92cbb332d3847731b5a25b4f490551e061de6db5c6eb27701c0794e4f399e6f50a6599cac2a86d1690e429cbb976892ccad43e4d3f37c9fa9e6fcb6d38915c9727aaf4d55d15eb31239130ac950c199f8b24f2c46abd0fa4b14aeffbe4be8370a675a86a9a4b495d1c119464b79e1a3d71b845faf25717bd60744315dd655250e1266f26b454302cbbc82225de94917fa26ccf350cd348685c53bad8a2603cb54ae4b1c97a878ff8c580381bac9f0e4ef08a4335b5cae4f09a6e3be4fb46deeb768cc4fb0e4a4be5aa5727868abbdfc3494ddf119a1ed1b9bcc1169db0077de3a4e87211099adb633f2045e70e609bcc343cc25701db57cabaeb4ea432cc26b14d4adc2c53058af968d0e2b13ed196df1925aa4e8c90ebd1fb0e3e2f9c0cb1285c0b58fdf203864a935a57191dd673bee2c4f1b20807f183)
(pk 9 33 0x479b9080c394862c80a49ad6e01ec327c658900e8e355ea333a9ac127a5481ca433cd7e62a38b6b07849a2f93a36b45b6751eb3e288262c07b630390dbc03a176287d61924deada849bf4a74af688796b8fcea2cabaeb67f04d24d0f3fb1ef5a7735bf9a5c6d7aba6d1b6d9f2b81980e022cf39052e3dfb35e2b570c4f7e9dcef1b6d198e1b36636824d92ca72116bd1d2bd7692b70736db46638f3f6b76a27fbd524ae615c632e08180349e88d2d7fdba685c568b1e90524071c9a5d636bd52e92416bd83aeca76d8eb1eb5a4b5e575b8e4dfafda0c768b5e3c8194ed290d8514482757caf5f183072c141b38045901d7ad21840e618f5b53a8fc655e9de59b85a34b94e213a858d3a87f683eb2b82260fd86263b3caddaf41f0db3e8368b468e6b1b4cec653c56e09493a8f521b5e36cf55d0fbd53ba0da20880bfb693aebd0fb515c618a5c647a3298632b770a487d1eb12073a935257c135a6a06c29f63933c780730f68cd6f4e5716d52fa0fbf993a095c6a1af2427780e2be75d9b30c48247ed3abe2bd31292a4d1dc315898e753a943e83eb8de9c84ff1580eeb1f9048e16c58719f011eb13a5069f5fccefc07a9363a3f023f64104b0cc2e16a2d12f5194de3f490347ae3628014f2bb6b06d12329461149044ef4941b6a611ec79efdc238fac51074dcc592fca70e53749cff6ae301ea4c7e9dceabd41807ad6ee1d70ce5731c2b9ee24e2c741690df25b20aed6e9e111f9528b30807dac395))))
(br 182
(pk 8 29 0x7381806112a6f68bac9b95dd62da08d4980f0a647615968b68d7ad11fbe4d1be40426d78190c187a02f8bf40abd758445e5a32125e88b6a5378ce26eef4ebb77cea5f2368fc3e9b2017ec45ada5703459373a844f305953fe3c09b459f8b1aa0273693ad8654fcc064b37a4986031e94da9068f6d5ae3d692d3a2c9b955e9bbd8cceeab0a1f59b02dd642c1e928b1eb464785c07b4431ed)
(pk 9 36 0x1632ad7a3c06bd089a6c1d3b99ddf49619bc66ef21168cce4f02b5e6ea4c3101c2a4393464ceefbca8f42e28a778b00fb24de9cf765a4801a3fe3f64d9deef8dac299dc25b02a5d536f73a1651e15eb5264d5b80a067b8fe0c87a1cd4096b9f6095e4567361bc6e1139bc6550e6ef95bb36f28441393cb5d3c5663863ae59facea4f775654a4bec22b71faf4aa93239f65bbee6a03807cc760e3ec9c9a9dd5325bc6f90158b5e18fbc17c227bd1dd668cc70592c84f78174417ddd6890c54326b5eb735be60c0c158b059adae390d4e18adae336e74f5cbcb06673f370bdef91ef67cde565e523b5ea988be59b31dd677db289da2199d8ebefd57a57bde14c839bf2cd5d754c754c0b386e69e9741b9cb603cc329c9ee7eb6dbe66a4b8b11daf252afc263cd06bd7d8062a3ac658566d791449f73a7898e55a8ba69dd726160ed7b9f5da347a2da2156d5af873445958a0c065a76a27e69ddb2a2faba92576d453a174f2589728b09e21479dd545a3bb5ee9b6c85e1dd69431cf9d48111f9450bb513bb95b54be189fe9ddb299c9d37b5dd34582db52a5a50e096bdcea38223d6198e538ef27ddf37702e7fba672a625b49378ac96a97cfcd88c96abc29b2c3cc592a53a49e29b96c7a438663baab973e7c3e811ebde9cd23d5e9078624fb6afe6710fa41d7968cef78c591594ee9a4a3dce844d3168313c22da95008175fac2adac38a7438a807dada41d7978ccedb75b5c324dbd5faf18ca4d4dc83b467f8ce28958b69968625b6377a72b429af2976ba3dd54af29dd68b6d88a0c09952ebc34f4b35ed)))))))))))))
(br 145
(br 116
(br 117
(br 97
(pk 8 39 0x77d0feb212d955891986695719bdd32b5ae68c563f2ab367789dbf4de3fe3f34e1ecd80f4c5237e96c6ccf2392cac9364fba6388ac16480d8796d7a63bb28f9bae367c12c147ccf6d49b27da326e95475d37e8d34f06e5aa56506674e5df774658ac4bed9634d892a47ec2b9e675b9076bb3b78d06cf9bc35eac12793a113bd7943a4d1af2d7874e11bd77b45d5bd4664de1ec932d572d37773a4e9bf0e5722b3fd3127d624d80eb4629259bae327e480f3dfff191791965b467f93e4bfb37753b048fc4a4b26d24a507cb55a298c7954cff9)
(br 103
(pk 9 29 0x1dd0bddd2fc949f6ca5f5ac9d411add9db6a8325bff2e4eac5ea6c85b3653926d062f4f06b5c8a7337742eee9664b974a6f78e64a3a6aa35d65b42e2da4d8cdae5e50bf4966f3fdef2fa27dfb2d8625693603dfa33ec8bfbe1c99e20c35282ce66eef782325b153f896b571a6e5e4a7691853615aeb8cff6596df2452a2973e6488434e267588e98d735c6d76582c69ac4e6e995db530a49bcf133b2d9ff96161f5c8eaeeb9505cf074e039d5ae87a09a77f55e4f2ccb6daa22571b0a0161a6ccb6d2c555e4743effd96f06e21f068a5f5237ffbefd0e5574e3f2d77fddd75667379e2679ec541acfb4b988aabd9e59f4f4b93afd77d854f92818bbf0f774b6d705a5c9791a17290e8aa8374d21aaf42e28936d75c99dff02b3e290a9e2524d9228d154bcce97f17a515f54d791527c475f2e98d291df3648a34956eda9b33386ca46051aaa5f50ba436d501ecfb3c9777fd37fb5983a0a48a54a1f77dfac51519956c4bbafb4e4aa18ba642d7688d697dfae41d5b2744a02a72d6d6897dfba6df4de2a4f83a7fe49291cb3398d1283a5f2eef)
(pk 9 36 0x1fe1a5192cfd7ffbe104b3ef92da8944b9e23a08c127782fae37eac5ff275298c8da46e9dce51f837d4cc20958d5d4e46b3b41ac5ef2fa46e4eb6ab77e9deffdfc588d239de8f949a4669585f90b3679074ca3eefa723f18947f4a72b8c66c6e0beffbdeda99ff24a1b4f4dcb66d41d3bc9641379777dfa172370469899e06f3f15410e92c525b0b1b4d97a8ae83a678680e82c49b277b44528f1c4b52fccf01cd336452160864e91bb96b5905f60bd454b7a49e0746d0b5c7137e6f6080e67bf4ad74c475719664db465b048a40a2a4f6bbd4849b9de59a3e98ae37e95503e565a27528d4be276e7a465b0cce25bffac496b4643c82639096ca9acb495ce69e4b1a8f11ee2332fc0e97fa4aad65eab73fd2b6b2418496437f47c824a8f1126c954a31533d71bb2e99bc8e0b6140a5aa4ea0c64cec48d97)))
(br 119
(pk 9 45 0x1f357d049f5ea28a4f19bf75a46f52d8a495724f00c9d9260541f1adf41b96a93a672fddd488cd3962bbeabd797d84f92d78da67489deef8a5dd3896c1b924d0b9093a91bac959656c2bf5a306c75bbe87a3c6de32ac4e4ba30e5855ca453101e424f199365529c56347374c5df1458527d224c555721b01e4d9907fef30f25778a4aa67b0465ef2593e29c4e917bc5e452051589d4e4b1ad945b5be93c478c707260d8f806c10d25e8e4f3896ef8bf9bccbbeb738b05d53665faf557b5aead7914a9c6d488ac988456df7da373a1c80cffe71b5eaff9cc43ccbbe5b6b45267bab7a977615af1b5311f872eb4880c4e552b27e4d253e80f0b23e43d1fa34a608d852b9ac8e9880f26c8264db6c533c16552b28c68dc72c4e4a4306037ec821cb04526f0e9ada50b9e26126ce52527db60c4e52b4960be36b6a08d8542ec1db6cf87227255c64f9927927583d3ea0fb5a7b9fe670fab191d394c522cd99e556897e4f15a6e5b111ca8fa3d964b1def1b2dc49d3771c64db4685d72917bd851489cbb93ec52fcb302f0d325b2b0b308724a9389)
(br 80
(pk 0 0 0x0)
(br 114
(pk 5 19 0x1fe1d06a0c64e663b6c4e64ded5f48f3993974fa03c6d3651e2f0b)
(br 103
(pk 8 35 0x2c57e1a9b81623ac5758cd392543f9dff1396cbe85f8abecae1c80cded773b892fa5a9777bd83b144f2eabc98b6d9363b6548685dcf6b4d37e9042db78ff228e6577ebee5dd3e90d0b8372d80f975c694c6d6b5ff34c8323658e7322f48cb6bca5c0535e42d061e7faaf01e67a7dc1064730b0436d55267f96a6a44ecd80f37fb6ea87267a46eb0bc167f9a656bad3ea72f5cb5cbfee72d868344bda89ad4be1ca0e4d8dcbea532fc8dddd43d72e78d396a5b58a7d7380f3fd972fd91ae698d33d225b7fd0f01ae7934bb6fb2419248db69881a4a2992837779df7e0dc5b4cefd5c93a42337fd8a03ddf3645e5b779ce09d2a66e4f9c5cd22eb48d960b9742e42fd6b9de188208626b7334c6852ffb79f30a65dcb6db3493b0a548e7ae85dfa36bb324661d)
(br 107
(pk 8 35 0x17b9b69cbea07d8574c1b9f355ef56b4b322b3c93e918ab2dfa878a4dfae362991f93cc147c34ec86bd452eb228628fa17f35c88298bbab943ed78da6cdff339ee912ab6c5291af3965b0196637b6cb6cb2ee6fc7a8db88231c53e564510e5d59eeb966cff39b597e80f9f2667c3c6b753f7d6d8dd07c51614390460dcddce55c89dff6b5062927c290a436825f41191cbf6dbf51f3294cd9bab48874262a7c98cec4e6f66c34e9d8501b65659775ea445726294145f55e03cb57fe5d3e8c9bf4d3322f22f329eeadd57a9bf6bc4fe76d91e9f1b4065b33c2f0d78cd90a65abad8b2e194b94e240e8cc64f714b9e3696db697489ed93924b)
(br 92
(pk 8 33 0x4114862ea7321e6b228a4c8171ce5d29bab7fd22d77ea46a70149ec689e6e7333ae991bb118ca1f5cae33668f82f8537bd224f6bb6ef267bb24f89f0e69f1ac8bc36f6977a96c9a05359f30a642340c5cc85bdb67df5efed951e4dd158285d1f1086fefe5b47d0f0a6051ac93614cea0b2c048d7dfb0a7cd718530d8c8dad72a4ce8350b6d96031bc9040ac11aaee794a9dfb25624b06d9f1c51f1c57f14b5ccf08437e3151a8beea9591b495041a6646e39869662723b5fb2fd924e99db683034c1245491a7153a2f9f98235c6824765b5db64b7e995884aef6b81b29428be08d624b6da444e477ebfe459711)
(pk 9 43 0x4dc322f6790888ea4495ae2773756bd37e7136c079c464f758fb228ae4399feafb140789fb2d713101e92fbde7b86b69c256701e6fcbf197373a6740bd973d3e0dcea91228a65f121c4524a9ba1e2f970d62f97730bf6cddda583934078d39a618bf5de2cd627164d8e1b53a2fa436b571905ff6092c624e2971626b4fabcbc697eb457a432b6b5adaa5dd3937b6c531f7fd82131c9b6c8f86cc93d8ee7845ff4bf64ce67a9d08fc47c47c4eb893cb69cbe9d39bba536ca5650bbc6ff82faf4f72fd9b48f2623ff4845e710bdcd7287cc91b93fb29706ee784557b5d229f4cf14bd4b6a7cb046473941a322ba6fce2116d3a170faf543cce80f01d7933d3774dfaeb0bcc8555fd3f2e5b5ea51ccaa324e6f659d5cf588d30a6272da5c68c9cc50a9daf2409dd66b764cb6cb60cccb5cb32df7f12b8cbce5b3603c2fe6b25325506e05d7287dd59a96159b275af5eadcb337e032de2571b5c07b2e4690c51608425fa9d814e26a50665f5cb2c4e65b69f406c712b26b11bd79138a4c9bbae37aaaf6d93d3e0e2e665967b92db63f14bf485931b3fc1cc6b5ce2c5255ea0c7655403736d3845624537b5dd30146a7d0b83743cea5b14e265ce57fc1895a5dc664a4f0eb25336b89caaa74868be886b17fe5c11b6c8e4f9ca3f7e96642ef09c0614a6ef7b4429afe5f897930280f19322afef2e799e911a0be4f993ec93cb62dcceaf2bd60a6e272da3d2b69d9dac4360537e34fadacba67cd0f7fd1f3bdead71551f4791549a1f2b49ad7966d74b89c0a14c954beda7615cf33cb6341b22291953c9e7))))))))
(br 119
(br 109
(br 92
(pk 6 21 0x1debd47868da3f23b0747d2bf43e88e97e752cc0a066278f455eafe062b182f37dc82bf8661af791d5a328fa2e578b21)
(br 108
(pk 7 28 0x3ecf32744e3223a56b077950f279eeeea441bd1e79b3d370996fec83da8a5791bb6a9ee36a1eeb65996949e2783338acd28375a07cce93a168230a6eac6d4c50f2da72753795cd2bca4614c3e8892fc119d6a633c34664faf583a3e05552795bb3477bca945ffbe2c34b6a6f28fec5287bca3f5daf4a767916944eb745f3a8ae2e03)
(pk 9 43 0x1a5229bbf9944b3c8530491db2a6adf5ad0b484d9a3ec12eef79a48e4fa62556bcbb8728b8410e52325b1b91182325a9893d83a5b5356e7338c9fee7b365567907b9d6b46d47c7de913e9eef96a8371b57ad782d1f6889f410a621778cff77d1f195de0e5693e577bd63550acae610597e4fa2e878e4684a1a5f99d7f67c122b7fc7e4775d7fca2262c26f8234bf7a95c52b1bca6704b3e1cbfe9193eb7052db2c4f9043b1cc3932aeb5a5f84b9b388c969c69c83ccbe77eaeb3cbf4ce99da21c8ad71aa67fb6e6e42f7a3ed633b49a6be41e46ecf2b70fa4b6dae31b4cea6acfa447ec2af4575eb3d1f658537bcb6de5fd0f030cf2a9e31a5446d7949b3d4c2940632cb7174db62aaa6bd0e4de836b2a6bb35abc789c0e40a6f60b3def20e02611aacb6bd6e3cb16b7837546d2d83b1a289ef5baa80c4582dd6425519f064f2e999d6d964030d13b4e095de51fb2cb71e8a137bc914cf66d0b8157f2a85ada86907486cb47c9e4d59cc06419399de74a667258da4faa65b77bee0196994ebc815b37dc17daf26cff198d6762cb6dce93d8399c7637a3da79ccea72369040c2839353978c17c7ebd47fedbe80e5722ac616dcefdac6452095c56339b91b9fe4f0e4684b6cc563327956c28825e8ed25f04690d9e41ee79dee773ac1d234c66cf81452cedabfe73a4869a934de837fcef20b3c9e4391f99c67876837fcb6c11faa907befd318f1e69af942d8d698b8aa8f309351734cfb2a5371a571de577dd1f20de95f60a3e8be94b16cb13)))
(br 108
(pk 8 39 0x5714bd51e452a9de8fbc6752d79bd72b126e849d7ebba5b77d39138335ac52df4b616a1768b0717bde5513adc0a56ca87a3d579bc12db47c8a15f5fa3e8ae7aba4a06751795fa456e8f2aa3e84cef2814f46636ef2f57951f47c184e4976c859a2741bf5373d2299e33588982c48dda0c84069e78ccf60e570d139cc858afb099d46d2dba603914168327bbe6f8b800d7e1a9cbd5b6c2965732b89c855d3469683337964a29035cd96aa85de53d51d2fa698fc9ec5010e46d99e55419c5310125a7ccb4ea69ae4ab42e1a4f68c2c27d233cc9efbaf2eb2fc5287b3c1a279de5ee78a28becd34c593c4395505f25274b6d1bdf16251eb151679bbf172b)
(br 114
(pk 9 42 0x1ce6cd9f0ace749eb28cf758d9367ccb44d37fd7adb3eeaf8b76bd247e6be73ee54bba77b269dc6816fe7bbb333b3e8f9be449b138a7158499aa2c76ffac5930484d6e47fb95b49b138bc45bca475b65393ae789c0bbbebc9e2c9af4ab5dab9464d24856e76095ad28f84c1d3c49a611ad95df16588cff2ad9ab739e2d92651936276d994fa3ee8358aba7b95aeb2adf641074f5af1907a6b279ee77e569de0ebc72464a34faee9537f33bb347e45280d3583704b4e3557bce56d1a70a6ef8b2f796db56231f89d2255a520f45b5a6726d8e86dce8bda2737a9bd536902c785ef38f5d75f238ac048ac1d47cf645ad26c9f960b0aea440aeb2b5ef13f38acd2c19251a1f7ab2d9b3d6b6a8e8fc9e0b19348163cde4d80a7bc07abfce87c9b3a9de3682d249a57009bf53b4af43e4143c127573cefca377d531f8acae4e96a821b14ced13cc9b1a133793c2f3781706fe8f81856e75e93d247acf8d3cf1e2745)
(br 96
(pk 9 42 0x23deaaeb36290296a0e87287c3ad54f48f1e9bc8ab8d8abf8d303878fc36cb21eff06d06ee85a554f93d1f33af2b6c07bd47343ccf0d9c4aaff93c0a0ef7c2c964d9ad37246d20e8b72599bbeb101e512abd10d0f35ae3042355dcdd595a7a8745934c05ce07634de920e8999d7edfdff68b3ed94c1cd39d8b063a6d7a6e3f7d96d9acf8e33891c0582830fa9a9e2cb692b5ce92d17560b795ffaf907b9d17b3c9b03b677166b076ff8bcb305e330133daf43c7e78b0a610751773de57fe2d5d3ecb2891aad12d92c48de5b8c87876f2fa9d396d39337966b63ac9994a2722dce4165aa69b84cde48c1d7a8d33d8ac287ff48ccaeb71e9bdd75f21398683632731f9aea6c6e34ee74ff02a178b89c72128720579482cb3d33aa9bde671f92ce256804961b68bec69ea569060cdeecce7194f89c17227bdeacb04908ca4447585074ae6f628e7029eac6cb6b68371c65ddcb562276d945f9576ea3a87dfada90b14ceb0af7e0b36d78e732166793c040366cc76b1e0e56b04de548ca5808d13924c0c2b8d39bbeb1a49adce020348adc8b7d8c9e8577ac58b29526714b267a614913e32f501c7f92d6232ae3547180b143d0313b35ac6512711a3b20f138640a1ad780eb7012ccad05b9c06b1b0b821caa8068b83b6f1c6c519e669dc83bdedabfe61795392583acb5bb5e01baf05fccf7bacbf0de92eb8b1eab82c0ad2710f58a87b2ccf7de097842f534c663b098722a40c5168a2eefbca342f19b04df060ec59185ef02add5c83ca24efccf0facb38b44070e55514aca3)
(pk 9 40 0x1e868a43b33d1f7947dceb7d02e05139c48a0387a4b7f08a5fc7d9a168a59b5fcde9149cb274ce8cd4e2dac5224a03c9e836086a1745dea8b5fc3c6731aeb199d5224f035e8a5b6c1251a522335b99c0c943582568345a0bab5d8a77abbc37916496dd6af8680b5e4f5eac492950651b6d163b2451e0b250946f8ceee49345f1aa4db65774a3794cefd27af506db25aed169f17f45190db031935b37044e910293d926eb58d05ff2fd795e87a94028d3794872c287ac10065efb5b92d221c924dfab677929acde7dd82bfadc661b1b5625b0127924c9648a585211059a292dc5959368fcdc3a4186bab7fdb66f5ba6256b480c0bb5a77af5e32ba3d1f1bd4e4f4fa5183a00917d4df4340c857f33a51aa678bfed7bca052799e65c5dd6cd12845750d030ed6ea993db61d1293c1d2793a82337bfe77e07a979307436069f4ef3fcac172478d7914a3d1f6cc66adba6a4c8ecd9e27299dd6c28cc94f47e5199d3bf128a4eadad5e4efe49d38fc9a72b0a1d2593cf515b27061ea3f9c455fc52e72799d199ac82649b9b8d37fdea4d9de47028fd0f93c390145ef28cddf3fce24d9de3386b49061a712d876fbf5b936788ffed4749ba7bca5f4ef73a15c8945ebf86907a2fa57b44e24d8624272a2e679158e9636f0dbca6525ff3d48ad2548f5e5004ff2ccc211d20e6cfeedaa436bd9e4ce99ebe824eb9e224ab4ee9f0b70122a772b58dda2503e189e2e9d7daf274ce0be6ccb6aea0bb373ae78d39850bb5a052588973bfe55afe39074aca38b13)))))
(br 109
(br 151
(pk 9 57 0x4b5f60e59aed2e752133be22a89def338140a2f89e3319492d517643e48d38237ea565b9a07dce909895bde8b2ae8146b4745f0c4ddb59f32d5352595838b256555cf2589d5333a5c56132f4f315a3effa4aece67b8246cbf953a87392d321989cd69773ac75a4555d7d8255321c486c6d73cb37fd0f0740a6753c7f64ef1fa443bc9e42f89e636bdf3721ebb53bf4f88858e31c3b79879b1cef1c8da360d8772463a1f565050b21dc78a24b6881595737191b29c6d33a9dc8292260997f5304c3a29d2e928fc10ff9b9f813f7632ae94efe6fbf53b688d53c41275229843925a169ca6a4824b3fe564e8da67269fec70ad25e667af2a996cd1bbc3cd266e846c927178cab4ee7792cf720b9da31913077dd876fbbba0396c65d909bf42992cea911b3315a2b190e95b4aca464f60b121de13199d4fcce2ef8da412ada330bef3706c3b68ddd6b5df28d623216bc66a48236966c17dcc2bb7641d49215392e5c9b11d1de0e93e6384ce6c496615ddbc642d4483c8dcf7ec934ee518da1cb7d028c9840e8da32cdbfe559cd533098eec90b12bb53bf524adfd85251cdff73d9b21e2758d7605e353b046fd25baccebd269a909684efee72ad2301df747c6d1e16b04947eaa34248ce6e78c6641e4b68bde0e826fe88614dfcc515896da31acb67d9a0ff339848e333a9e2366ed1e96143fecadd2247bdebf84960b0bedb54f13bf5896626ababf78dff66c137f165838d3056e0ebe2135265aabacedff3b39a9f59e5a366def6d52e910d2773d4e4daf5bc2786992fcec9bce6912aa3e1ee7b3677f46f7a5cb6130d2c17d991b5d5959212ee54bded799ca817e92c8e3f490b)
(br 107
(br 176
(pk 8 44 0x789e6b1afe4f1649e521bf9b5b59e5cb5acaf4a914916fbafe4f1648a731aa9747ca713af61ef7950db9cf8bacfda24b04177fedd7164f05498482728ce0e20a7befd7af180e673ac58993ca6af7a463f47c548fdd94ee9752fbd3b5133c24cb543f6082a4320f36f7b44b51aa4d339e22957412d28c475392d7ec54d2e4f988760ae5f57582678b056a9c59c4aa97c6adfca24b6da89d7af5798e315d8b0996ccf775b50b4f729c721885452d794e757ddea1d9099cf7398ad8edf5ce25ca7133f52e1304ccaf51f799d4311b0ae8145b9de64b5d9ee730c466979235b6045138b7647ecb3cd6d2982bc964fb6e3c8e91)
(br 158
(pk 0 0 0x0)
(br 185
(pk 0 0 0x0)
(br 186
(pk 6 25 0x4d8b49151367b6c6ab2c75c5a2eb77fd1f5dc3c7e1bd20989c1d54c7ecdb6e3c1d9bfc5899e612d0289d174f45797d6d39efde36d5477774b66f30a499e16b9e557a8f1f8d)
(pk 9 35 0x7e994957c712793e343c808cc210c22b198c9cfede53c583a507c8dd5d144b31b49aff81266fbfb44ab78d85609b2293a713b2a2835e93d1e362c048b92e71348def4c41fa65e349a9a0c1d137ac8dc39fda13ca9f1638dce276bdff22c0a5fb446bcdb675117a59b3cde5339bd2e25b3426798ac126f04c1a55bd4d586ceab7af8a2225ad0283adaaee2c8b9720f2973fe25dc5b38a49f859b49933bfe429caedb62715976751d5b69e1d36621e34730d19765ef3789d6f7646e564d9af4ced2423c55f73d7acd81465ef6b213d82612fd151f2fa08cde679b331d851a1f477f5eeb13d6e6c95b5931def112f1a3ecd292dc849ef2b39839156e6121d316db798714c61eb6034cecd41bcaf3199041a6467ac645d2215b8b38898b6735d9d4bc6cf26a4bb8da6cd7a270983a46e777756eab5eb70c8dabb31c260e956f7b3ed31669758adff0c95315a0d5dbfa171b57ae98a5adaf51a9e676de8cf28820ec1d13bde54869fe5abadc4cbe5ddea32fd795e6565b53dceb243be92411a72ccce0e899df1489f5562b4197e35761f4cbe1d99de6750ffb65791941baabd0ed851b4699d3e2c8b1928dcb47196a16bd4b6920ee8db671971a44eb74197e65afe628a0f93cbd5d5af4deea99d5d54cb30b5ff47d4e2b166f52a5e50a4261483ac297ef28d145cb5d554da58dd9b33bce2c2933d7a755b99cbf7dd9acfcb977f888bc1b48e68ba7bf989d9e2bd66d25cf5b95267794b67e45bb20d30bb2ffbdef367966cf75e89e3ca9765b0ec2632fd7646784c9e6f1654e5186c7e4bcb)))))
(br 115
(br 101
(pk 6 23 0xe8cbe26f73bfe03277849ac0539256d96ca9a6c1dce910ee0dff37e8c25012299ebfc5d0f37efbaa65520a45a302a3e4bb2d721)
(br 161
(pk 9 41 0xd560f589d9a6176439398cee7af4cedf6795f663b44b628b46bf956eca6bd3b5941f7bc3c8c99ccbec936d5057e6911a3edf506c1149f1649924ca253725a98a3e1d98edaaa6f53fc6426e717f2fdd96bf340725a552bb0997cf7e7cd3bb9fd617e6656582afdb8db167e8663ed7ad1b0b9849a46d693a6727b5c05fa1d2897bcf7366cda6e552d9162663809e69f38b7df944ba603f12a0714fb9c3b1387465a387bde9aa4641cac9a92b905ae6397e0562d6fa464acbefc528b95dd7e548c90dbbb309bf60876d1b9f5cbb55765241d01d68d6f9d8d56dbbc10da2919739caaec9d97c58424d22d1496d9363c20e33cedb7ea727fa5cb4e7524936ca94cada5b75aa6011d91bb5ad64ac9046d09bfe87ae334c9168c3a63a3e2db6cef005ce69e24d48cc92746d2a72e0dd71a436b21d83abf9ce26d698f172a855afafe5fe0a3def0308c40c96253777c665b6db7d5e43b774ce69a3d2ed69050f24a5d761dec8c4d7c1d2fd83f16b004d33fd0f68d1e1d9bf920dc9d3e6df522677fdceee9256c8f490ec4c827da3cf12acd358cd6f509874b553917e9bb126fd1e556fa67197665c2b46d43eed8973baaa98d39ee1d81d32f51fac4a2d76565d25a89a6916899c0173b369ab462998e1dbba51bc67368b7d2a8ccc4a483a64313398968c65fabb7641d972fdac149bf9773bde6385a675af49075d366c82d14c5227bbeda30e5d98f4f96af88d)
(br 176
(pk 7 25 0xd377ce66b4f496dadcce4fa3cbe93c93af57bf124122d0f3a879274bbb6cab33a4854d631306bb1919a2c825dfc4d6d69517bc846a7bc71f4a625d9b47a0c4c1affbbabf9c61e1886b7781482bfa3e4bde91b6d7602323b15f1acfbf4ea4d308a4ae715b99d1e6b6d80aec657fc1764ec90af4e22733b9d8e91)
(br 146
(pk 9 31 0x293993c0a2a925f4b55ce9d46bf59a276d97735c849747bbc514927d0f52624a5c149f52f8e32a275774b37a908d13a2e14c698cafe778096cb533addae9b93cf76d814a712d6905821395a674397a753b794298372cd21bd4efddd4b8a285cf157d7f1482bafec2f504bfe55a72bb2906ed687941f73a8373cbf2799d82971989c6b6cea1d5c60486d622720f32d1c65f5ad144ce872355a2f29dfb6c04b33983a4d7e916fd9723e4b122a7164d1382193a1cb344ed71b0a90c9ec106e83e7b876670dafed173966db0755f8b854c6d6c82c173d1e74e5f5718e31644488e9eefd2173b6af5279169b9ab73aa9b0a559051ee7872c173bd65da2671b5149566999da25b8baff890a5cebeec147c9138050ed17149862d243a344cc143c4e1b32d274beba6289d46a9ee671910454841d5d97d1920f32f8a25493ca5cf6db13f1)
(pk 9 47 0x125a30137aa6832145b6551d477486d2cecbbb9e5a96db6d767ceaf8814cecd0ec218310eb9ee2899cde4935a1768d851afd33abf808998545daebb4951d755b6e639b49ac052415e0dd2bd5d1c6f554cff4b97d339b319b0a8fbe2c1c3b47908752324b12bf17f6e45c3b68d2eb7272ecff54c666b6d9cceb5da4817650f1e511d54dff2d8c80b05b6d738c18b6ba6755ba5c9c05f1b576a9eb25dce4517bc5966df12db5c75aa6aeb5d6560e45052a25d88ea49ee0263bb2a98ca7c4f998b1137c5232d5533c4514d4b3624b632336b2ecb3970670704ba67e6fe6086c2a1766ceaa9938d0c70d8b358760e9c50a789e026b73b0704935ef0e27cc2d609eec29b263ac4b347ceac1dff2bd6f4e564dfb44075b86b8345aedb2bbe0be7bb127100becc9bc4ef4a1e45a10879e3cd2fb26afe1b2fdce6f43d2e711b465ef0162514efa6a7566d0f77404ab054b543cc719956324f02ab95126b5eeb6904fd8e31624241495db5c2d63b1238cb64b9517fce692698da26ef9de87dfd6323dce1084fec6cac9f6879de9dcd72a77e4d58c152e8a345d812177579338caba12695e2766add996a8da90d1ddd373c12eab0a8fac5a2f53dd3e95d6eda9d4de0560904b6db47a5cb29d54b9512d8764158c6f64837649e6e68d2e3338a62cd2a5ef78c8218b5e594c2d77fdb642b7911171373cbbb36db48d767167d0f4bbad895b99cc1c4e6b47dbeb6a80bba494589b9ed2cf99d1eb7075b6ef0b4bfb442748b5cfb19a3cd6274b8d40f908d6fb57dde85f1290d71b0a3b2359aa98a90a3ecfb5ddd389263da24793b0a9cb6d8e47c4e6e39)))))
(br 95
(pk 9 38 0x1d6fb208823333b96a07c1d3bba2fb59238fc67238a41d4f6bdb55791b165ab3b3cb895b85bb6579958b9de788c16d57954df18b049ffec96a18b5a7992d19bcad6482475b16dacf883a450d97116b6b1378cdea4539b6afb9def8b124135a5e6e38c1166e79ad907149acde5719befdeaa3af28da471c68b83a711b31d2227d7926d62f57df889755311b42d47d766391ce6ff97e57794ef6d51e6b23e638da9d8372e916241d37e4b92355b6e722eecbdec1278833738a97de9db613d6e9bad83acf275fa6fd22eb25b9c137c4bf1f131dd93661db9dfabfb5a16baa699dff629cd6a24f2ecdcf26d3b99dea6f0d3ccbc8e5acb0a8f608cfa5b3b6b99dd55e4ea0ea2f8d3826b77c41d37befcce1a8266f95ce7d8256c4b8f60b3c4f2fde50e58927dd945d7f67c661dbee674525b1f958bd2765761bcb)
(br 89
(pk 1 1 0x83)
(br 103
(br 161
(pk 9 41 0x21e79a97c9d05f11d2d53a9614cb4cf6faf7a72189f301cbf48ddf7ddf113af2c484c719b8cc1d2893bccecd3ac396bd172896896db54d5236b8d3b7d5e4aef7a446677be2134ddac2ac2f4e20daf1652374d0bbde9aaa6d76596a5657958834e789199119de55e9c8ec752267b44ce132fd9a0efd8e32586b2a6fcc72383b6e60add63074e66145d245b7c4f35fbcad18625e67796df70995b5ad5dac46d73d9ebfac62c5cd24ef4bb5df657624448caec96b9e4104f940ec263375b36c49ded656e77e32672b6ac4af9ad6d1fa62bb20fc45dc2d5da5c821d3de730990554a976c489677b12b6d6d51d2d506e81f6fa573aa134145dac8daf28e32e87911ae34dc39fd84f2ac83f6925704dfc1b9dfae3615df45c44bde5fb12d7bca9779be21a6f3589052e5b38b5b5acaec79c942ef7aa8c9a412ce490e8d8b)
(br 101
(pk 5 25 0x5d9e61f55d0e535366f78236919b1234e77876132a1b68bf4dfb6a91023f)
(br 176
(pk 8 47 0x3bbb624ef2caffb6a3be497d37efd1a73a89df733c26d1274392ee333386c08f99e2295fc7e570afd4d852b86cefdac88972d37e9dc5977d5d208cb5df713279688a2750b5897bd767fa1e7dba6ffb5cea6758daf7dd6232bb497320f06e970e47e398cd890fa0dcead7493bcb6974f388d2d59dc5860f7f58c697f0f341fd9c4825465be9bf2ff25474ce38c3641e6b1aacd7eb3b1389b652d431624bb93a78a5fb20d1399cb28a58e0b783aec68f327b5cff19b0afbbe2512f4e65a83e276b137e5aaedb2a5cbbb35eacfc58e31aacecf133e091d6e91)
(br 158
(pk 2 2 0x677f)
(br 186
(pk 7 39 0x6824deffd4e2d171323a4be0af2eecd97e7989cbe9bbbaa38d3ba6291b1277bbaf286d8ddb29fe16aedb51f88277820bcd89a9a7b512fa7bf689614cf775d922d7f132acd6daae785abb1a945d8943d164ea9dbf465766bd2f2badb51f99ca8ef970832576c718e2a87aec36ff9de2701b35816beecd65e6f4ee793a5b116f331df7135e44e67b1277bba352ec2b3f37)
(pk 9 45 0x24b120b8c3bbfc94772fcf980e277dadd39149ff0f7fc0dbb588da7fbfef7b5d82736b1d4e6bb0e8cceab3da24be9efc9d366613385aeebbe35ca922bae4b51057837755dd2d562d7addd921fdf3391bba62cdef22876690d2b25ac9731159ac15bbedff6b9ac1bbad5d13a07c69cf9925d922a2ec1dff1a674f7985ff0476bb14ad9aec1279cc346ccd60ebb2cd67ccf20c906e4eadc6629132ed827fbbe73077e277829b1becff7c5065b0359acfa0dcdea455fdde4ebee34e2743ccfc49568bf5b504de514b04de05182bf915d979904b632333bc8316cf12a4ea411933eb89b121b53919904ef34c8a927cc525720e9e055d917732237bd0f2ab12cc121ae3320956ecfd89be2eabcac2bded145d353bd892be8bbcd2e46ebb495c609b1279a780a8b9de54571bdeec904ff8b32a525aee681f79aec64b69716345d7f20f4ca922aba33624511968dae65a779d5e50efffcb96d07d3ca8d5bc59ff73cc2753f1c61f8d8d2fb43c531615359bd637fcc70c14772b4cf2b8ceecb67cce2133ad474449d482bc69d892bb5e5dde633dde60b595831c6fd0d812289e73471fa9db46163832a4edaa5c79badd33791cae77e38c3e8fd356901daf4b9de336d46a8ae366b0fbc1054af0fa85d5d1663b755a313b1c63f3bf3a95c6ab6a321b11d77cd697fb8571241e58bacceff9df95cea675a31953b06e67862fd77daf0b5797dddd3596c36336241ad2426543604ff60e323f53b3799ebc96dff625b33bd2f7f138de5493cd2337fdd527a2bcef2d9df9b34bfdb127d984bf4ba1e056d4a89ddf451b37))))))
(pk 9 41 0x1948c6b45aec13582fb1dd93465dde6bca5d891bc04dd93099574a902814596ce23f3fc6ac5ff60a5cef68b663986cc77fc12bd1943cd66f21e6f5e4eb1b53b72fb5e971f9ff8b3c448d8ebcafcc49debca1e7984d157a34d2cd271cb0acf9164f39bcad71aad7aba2703a779bffec48c8a939bee47759a91b4de029bc12d2bd74ffeb1794c24b460fae734f258c89d891a3f67a3e74d8383a4b405308245275203b0a599d51737a8ea43057b9e6cac5f7ec48da7375b8b69c4ed7abb35262482ae04a2e4e3984c1d7dce2d631c520e9de9b93ce66b13b05791b8cb46416b84f490f20b46f283a27cb8eb87904b6d79855d279d571946ec825a37952ec28296a54de6446d25ddeab766c58fdb52a37a2c559b6d51f4bb126b1fc783436878fd7b221998e133bc641d239ccd4bf41d8a91bbc63340fb968498d3969c17cff3f35c66ada331def4ddd6fbb04269ab5c8e6a5ac8243c1d0edef5e9041cafeff8a9591909a3b86291614fccd495160b9d9b23b4876577bd375eb59d48d258bb54ce603ac67fb9dfa3f0eb465f8c7099c5bebad0f7e9ded719f94795c4aed65821da3d2e20bca5715098cca98ce3cef238af2e65a8f8761d4c4d925d7ec2a6ed11adac5a51c4ae6b0d8cccf7a8cd8fc65fa26b61689d1e7303b6393e33e74bbefc8f86ddec4aa8047ebbcb)))))))
(br 117
(br 97
(br 95
(pk 7 22 0x38914666247cd971ec1075dd4dc049b93e4f1aa7238fc9b45f08b3762596cd1961ae31eda91c968b99c0793e7a23e26f88a48e7c704cee79bc04bf3bc1d04dd951d2d5278626399cef6b2d7614de14915df379dfbba671eaf41d1fc7936bb9ba2ecb6b686e9)
(pk 9 39 0x57df704bcacd9c52a2e02e25ac9f17fd2ec579537133ba59a3e1338b1da37bc4ba558a9c9a45124a59d9e2cb0db1748e23d4866a5d9228b2cf8a762b5d7a477dd9f668fda40995a0fac5faec95b59f1a723fd96ab9e7cd6e0d090691d9f57d9e5b5395066a5ff5b93b95ae362b9e133d4a3dbedaf73d7a6a56e9279a4374db526b9d0db149e27f655414a2f8907426ec93d259e369efe55a5d7aef4f89b99ed1f59d694bb96d0f07596c937f31a758be27c5a369764314bbca1d95a2f92c9b0991dfa3099dada74e7bf45f5c67775b814e543eda86ddf58a1e1dbee450748ecb1152e0e93e47fd4866a49b3c41343ddf22bca710c4a77e80f26c9f2b69259e80a5382351d7bcea4d99d728333c8ebb30758cac9e1260e935a496453a9589caf29bf1ad763a64de154a96284dae77af469cf603bfe927cd6e007dfd8e7784d373f327b14127a4d1fa513e7a93e3d45c8ac73bdce9bcb61594e2627f124765e9079a79c4d9aecab339bd8943d1f6384d626fde56b83a02fcf5ec7e1b5d956afbcdf729d8ec48e379676728f69eb8c1d259bc26054f9de34722bf37388c2bb5b8c8242aca465066743d6e4d496d5d99b8a2d12a4617f377cb37c4bba3ba4adca94acb539364b7ab3466cdc312d82bd4edef73cea7e63aa92fd58c9f0e48a32f33dfa0f99686265f0fa135c936569de5b3a8d275e56d59b29df71e516496876f8a48a27b3f4abf720f4dc397bd847b0e4a71a8866a41294028726609251672cf435d9e3fc1c65f6cb1ee98f))
(br 91
(br 103
(br 114
(pk 6 26 0x34dae799072d82cabcaf799da4524a1a20e1b6b9292cb6f2936649e48dc39bbebfbdeabd9afb876698a5a5ad66c83957948e4a4b688a2670d9369f45f)
(br 108
(pk 5 18 0x213980d2b7ad668790862d32793775c9e2eac474cf4b8f49d)
(br 92
(pk 6 29 0xf341394efd790c4589caff9c61e417bc078fc84f7e4e8624b4f9d49969d52326cef65b0a5999ddf25754ad)
(br 86
(pk 3 5 0xabdea736cc9)
(br 120
(pk 7 39 0x940a8d41929368b86c83db4e886e743933ad2c2b3c99d0fae32fdff4dddf1045eff9b2d69364725f569a4ae7ac15e74e1f5e53bf01eb13be648dd2e1fadc079071b4d3356ff9c436b8ddf2c68ac6ef29dfa4ac4452a5ccce17f9f672b139b968f464b567cf6b8c55049ed9f694528945f0d99eff9c4ce3b68b3cb5a9f)
(pk 9 40 0x291e815f65a9edd59bf2ccd30d904aa155391acd156d56e2f34c3659d7dcf77c699c62e41e4934c36d259f6492d2cf9561aef9668a0b19925df338f4b32539452cf26596cb3058f5df6914bfe6fdb2331666725794f6cf2239e955ff1782c73ea0af2373ac8e676b4e6f299ea9b5cce9377646c04cd2586c9d45c54d326c9e4ea58e99d045e48362b61da105eecbd4e579494cf5c9ec3b0d0292c3762641a42472a907befd10c9d3df9c59e521b6aef9e27cd850282c661b15d34c6d25af8794e53567da8a4befbf41f0d93a5aafef28bc51013da436d39e205614e2cda0bb326c69dad1126733dea9f03d05d8ca97d954686c6bbeca999c45e1ca1b2d58226058eddf48c3eb651125fb48cd76e5afb38a29e2f7845698efacde52d42db54f2ffcf7e1b1e869cccf16b48b8f417a2b64e25dc29b3678956ea954360b2fc72bb3bf01e9bfa82bc39d89923708e7af297e0e436eaf64f9b1d0d059ddcddc6687c65ad2796087a47730101ecd9e216a7311d693e681f6159ab8c7a2b6269a08698da723b0f436f2b3a14b804f280a7774e2e288a445fade54955e32b9217fd4edd99c55d7546d62bbe548d6374433c4c1d2ecf33876d10d8bc977abbe4236898ac7172d387d66a21a9dae45e8239b4c261b19796fe2155041832a33f4a2bdd37bc1b32e92423d2d39ab37720ec465515e5fb3cb48fd9d9df8da711af4ef2bbe23bbe736b86c82421caab45153ef3))))))
(pk 9 45 0xd28aff8554192af5246b15352099e2f20f73d1715692cd6d57afb45dff0d9c5a59f45137ebaa15345cb7fc3b87aec87bbe2968cd3589ecce598aa3431048893461789764d1bf434fbe6c313bf5e835ff4e4a9256d48a2f5c96a090a85acce2c7173248203df6712d5069f52ec50fb8d6b8e695926ceda241c6d69929c9c58ba3198823d0cda5735880f34ce2452ac914876c7275df338aeeb0108e96affac4293693cb48cd2bccf1ad1339ae7333bcabf8a62ed68890df8da821d0a4122a5ab49071d89a7c88c63b12f4e81f73da2b8d9a4d33ce21b43c1d18e0f58e0b2aaf3895c641ccf43c1d3a95c8e9d4b1d2dac58575537339908e8658a2f229d4a437a72233770c5fa03c1bb44512eeeab0a9899d5fcefce64d0e47a8bb361a74e82ecdae659cc67ca46edaa41c9f6c5ff148158ba29175e4f6c57586d88a5d99de789a641904474521b1f6143b1323e3263935d958e24ce0ea1))
(br 85
(pk 8 41 0x72fbd2299bb9ef7aed2e6726d172ab12d183ef9b1ad292788985adaaed2e0665ab95f713f8b1507d0f20f3395b444b12d188e23a5e94163cd370d9e26c93a83624ef5ba2e293be8b9dec49ca094c4aef283a33d3752fb3b2ad2ec1274ef624a24bcdff5b349b93c82bc9d6b5b545cef60be2c49cf4924c160a62e08caa1d9ca331066e7520860af41f2b68a2ceda28beae99680f457936a764eb1273059bf1b59b0c59f795a4ce0e9de7a848b83a2f7dc3b0b5df5d80bfe9748cbf6d4bbb1422e698bd5ddeefa1e9720bee9187604b48f4839e22f7dc83c24cceef9549d6b5a2225a3130752a7c212ee474e2ef9bd4eda32d84f89858bba55caec367299)
(br 103
(br 161
(br 92
(pk 5 17 0x3cd351ad748c8ecd693c5852fe713d275b2bde778bcbf)
(br 186
(pk 7 31 0x3c59b692ac06cfa05ac9cc24d4be5aad10466799dea789ed6f2e74e356976b94e2f34cf5f297d3e685c07add857d99d0c4bb9842d7782f859a1f5f38aa96f12045efe375cff7aa7c7a7946bb35b2879ab76655ae33c5eaf29ec5e168f59b4b9553ecb395cdff52fa07cf9b0a67bcc1ea8245db2c74cd0b82f996809b33bc335b5c6b106a2e72990c4f133d7c4d37)
(pk 9 53 0x7bd233fdaf7946bf132eb126dff490c4e53bdad20b46b8cd90edcf2fe19d9f71292fa62e7a1e470932d56b44ec6d3648230b5de57997fefae31a0d7bcfc7950f2a53aa65e43fee7dccf3c47ef2898af9e64126cd943c8e9e2e784df73d13eafefb8d20f41f1fbde2764766ac5b53bd6eaa43d62efb2c5ef281a2f2aa2ef54fb2ce2f296678b3b366fb97696faabcf65b1e9f66ce8d71a435bb040d4fa4ac4b34b8bcaa3d7ab2da3003530dd7954a8b4bb30b5a3669e2679ca59f7c47466f34dc2f0e5cd77d2e225cf6259b7561ed73660920f68cada77d5f7dd7e1e8ecf646ef2fc47c5555f04608677e98a43766c29f333ada8bf2f6897a742e69b15cf1fb3b388254be4ea6e296fa4d99c48f129dce27a42e03a5e2ed21899e126f29f7c4ceb0a8bf946c95b7ed6eef162922c826be85d1dd9db1d62337ea9a6ac56b83769238fc17d96d6bbe4e984f101df136677b34b6715b96ada99afbe095b477c5d29ae368d370cc349f7a8249b66ce22f58866cd23fdcada9badd967a115e415b3cdff33a0958b6488cadaefb14f1658891a74d7ec83ccf0f34e48e613bebefbf944fada230b5c82fb29cae1d8bc35d64d9373991da58ab72b86876d1937765f41abfa2ef2907b45b55376b5967b5b8cecec5234e095fd3bb5a4da6a189ec3d8b907b6aadde568a62c2a3a26069d2d5b868bdd6bb6261f51d2233775758ad6936d72eefd48cb37984987dfe27b389bfb199e675da2e2bf8517bafca4d95f5fcdf8b2333d43ca7627d58e9945f)))
(br 186
(pk 8 44 0xaa4f9a48bfaaed72c467f9660505a49cf23bb5e2f73d9b74d9f4c5b29859a5597e78a5cce54e2e75e9d10c16fb2aa7dccf98322ae797e5947efb696599c17d9a55b9b6a7aa5f2fac286cbbbfe67bcc5fc7efb059a5e567b6552fb11b0afb955cf124f25b32d1ae8b86b996caaef40f8778ca2b3ecd3388a7a92fb9e85cab6bd8a13632f33bdf71a90c678ff914645b5a5e9dd9b140ad7794ad73d9d99e713663f4e5e6778d65c5dad2a67b7fcce0d992793c525966cf6417c3eb92cce2a9b4a2ee5aa766cca741f73c69c7e6fc9d0c4e555e0b23af2ffbee1d1304c3b2eac69bc7a2641ed95d53db459f2fccca73bcbb93a03d857eaed2e8783b37)
(br 126
(pk 8 30 0x48c5339bb3cddf33fe21514bed9b73d9d99da58a4e8d9f563a678fcf11123d2d5ff348a5f6cdbb2026914bb3ea6accf5fccd718987ac9455fc52ef68c8dd2e0e83b0474de679c9fe2a5b69149d967c7b6267da6c2875a2fd36a3d3997ec167fe23ecb7d91e9bcbf2291ce79a34ce6fd3fd62cf85fabfd6a98db446d614475ea1df8d239ebccef114af2e84599ac89dafeea9d46a933c44530862a999eecbe25ed16159f628a4ce1b3a963a4ebbe72aed066f7a8608d3b65d517fc42d77d7f67def2fd17cbbb45d92743148ccca732b9)
(br 176
(pk 8 33 0x8a297ab0767dd93b275b5d6e3b649a2fa5373a9dc517dccb4eacd3e63277907b5a261e5fa545959ab731d60e91876574520f0578a2ae95a7a7c4fda25d9de625f1199deda9fa97c475fcd21b1d29c9d0f29202cd81464f6679d9190ec4c8dc77876339f338f62a05732ac47486289513fda287aba19f5febe1d8cfad4be49327904687a430f2672ace2aebcc83c078da539d524f415e8be5e77ce27573cce8374df77646c8f4ce6fdcb4a70177c9d6b95a5b3bc79b89078a4cb467997dcea2683e09b9e4566ce27e073afa7c8451292acad764648a1e6d730fda489b1413199ccfd5d272bf9de7a7c589fb9d55d17da2343d15fb1bee130ec66d71541f3abfe4e956bf88e0a65abb2f6158eba669a1e0d5775692b72b58a3fc1)
(br 146
(pk 8 37 0x150673f0f237756abc15e3307525ef48caefb0d7995329c217f341f5cb5a5683a95ecb6b814f12abfc19516891c315091fede53cbd6d72a26754ecad0774906362fed1c565815d6c6e0dde9c15e8bec1ea4cf685ca72753e915af6b9b3074ad0ed88cbc2f923eeec83a85cab29cb349bf9d391183745f41f23b9d13b2a256bcad11a0dc1133abaa77829da707eecdbca6737fc4cf966f29df8904da5e50dbee477db5c7984cefd2374dcea177940afbb041d3a95637a12892d3a2f9ab4ee9a91da55d33a71059665b1a56a49f109b657bc3ea469a9e645f1202cdeb29)
(pk 9 42 0xf517a391717bb2c1eb7fcd354def212377d9bd0f7c41d229d639a38b694482bc11ae30b5d37bc3b6083a3223a923309b443d3c56e558a25ef88b20256becde4513e9bd4ec4d0f4bac6c49cdfcc4ed5d064d9677d6e25128bee9a6ad10e65e51249345f01eeea5dd36b25f4b55ef42eea9369abbee799cc2c2b45173d065cddf2128952fbe26ee03cefc11a2f89db11ae5fa569b2cedf60eb0ae799d4d58271291af3183f16b8a4ae1d9ccce6b9cc82672bb15d62f60a10c436ddbab2b5177640f47641832b5f62f794522a673178769cd897d6d52d4b6a7608d578cc513fcf16b9952f96a91b8fc4ceb60a5c3a10bac82d6d6d548cd9aed962dac757195a0ec5d82ecc5ef78ff58ac641c0a024f83ac5394b34e55f6a2fe6446c4b96a57aed2368c7ef295a69dfdf675ebb9e27d2b4d3291e8d6935cc9177bc825999dff67dfcd88cbe91ba46bb01074ad0dec8d499d57c7eb19dfac4a967df6f2a2ed74522eff936cd1eb49af6773dfcd76eacd349795f633a450f45e92f29592adaf33affab969d352a469e57deb95ab773046b90335999c53d632fb694927c1d1ff69ac4e6cb49198bb5c42328bea7646e4fb517c4dec460e984e7bec85ff492a5cc88d5d1a67ce6d768df685d31496901c37ca34a299c1d794115cf6cf593e42347e7a26f30b6972cc5293d6450d72fa2f8fd6ef288bcbbca3fef9a66f6b80566b4724844c9d72d346af99d45dccb55a41d7795))))))
(br 161
(pk 9 44 0x87ef29f2adaf389ed7a8fa3dd6a3a41e9ba432a40badc3b66aec47bca2faf876bbd1a9dbde36ae36090468cbf47ddb1dd92cc0d75b6adaaf78cb45df1e8bd7f0ad1a5f99e28bee02ecb074e57641b8b45b545ef7a3c65ea192ce624c7be669f0f5066123ca25e31ac52fd1777aaf01cafe67beeae5fb657bca251dccbe7f95523765838392aaf4bcce329f22355e7142ee6b70c29f14946b7574513fc07b3b3395465ea3d78d06f2a3bbde8f7658ad142e8796c9dcd494867e9c45e5fafe3248c523521bdee7a0f46b8dad1b5829b9043b970e287cd378cf64d5eb4b346d2baed03eff876d6adc021a87d76ff9dfb49c45fa34f82fa4360b592da3e9b80e1d2fe1d93e0e90447f5bfe57334b99d3122e1db056e28935067b2bbfe8f83a3dc548660afe5e6a416aabb0bace619dd60ea3dbf34c3b1b5279edf5a317bfe344c2afa96554cbf48d1f7d9cdf768dfa6396abde87ccbe18bfe988a5d90ec641d47e588369bb629f743c66c518e64b4e51234ef7b4451339668ee4d5b8daef84c1d1e8af1f9a7b17aba1bf1)
(br 126
(pk 8 34 0x1aef3d8723d015fd72aea5dd57dc1d036714133cbf2ad2e03876cd25d1e52fd42ec85e8f34dff0d5fdef3fd5d7647a338689db657df95962378d9b5ba1711d0b4a35ea7d33ac1765b5153b31ed10f51fa5e9d8506948ece9338a4312ff350b1c9d419d6d7072fb62907a1f4868ee55b0aff8aafe6646eb8ca368d2eae9651e99c1b4799c823d5c697420768524662ac0a52830e41ddfcce342f4b8744ddf)
(pk 9 41 0x399553e6c88eb0737a467a8e488d7a8f9704376690cadad241c12677e83a568621dac58a3d15d0fa3c05aeeb7c6496e8f758a4f61c8bcdebd0d4247c8f33a116d491e809eda369398bc22b64699d5c898522fe36493ab12d52a5a25a87d7753e9555d33b3e577a8cc3b2092fda6fe454fa3d7a8b82a85761a3252abc9b895c68362bbe0eff5b5d8afe6abdd59edacba6051a72d82562543ca3b80952bfc1ae4c20594b45ad26a49cc393ac3b58a488505ad74c0a02c12de901ddfd6ee760c55c133a670e4bc835c96a4fa495692fbefdfcc1ba43145896143966cce96d792b99c526126c79176243b60beda2699560949575a5cf339f71cb145e0eefe83e0be78c166fca34e52e83ed22760be2f33bfef2a1588d072293ba5747bfe294f99682fa1745cab0e8986133493be85ad11298a17588a2549357aeb4a67b3a80f7bca33bcb73bf120dd83d0f195d8429232bbfbe690799d06935facd4a641ebd3382d7632f52907794bbec21d2ffe2cf31c60bf53148cbf7dcc77fd71a0f997dcb50fbde557643b077ac7e9c5d61d32669de98be22da65f67972d2d568a3b907338f4a9379348257764663c736b955df31cef0f54bb060d7f1983bd61c95c4df106e0e51e7a5e197ebfe92672bbac9a6f3d8bc69733da3cac83705f4e4b56bd5d2b946557645ec540fb4588d061c76a7ac70a4f6678752e77a1cb)))))))
(br 114
(br 80
(pk 0 0 0x0)
(br 103
(pk 8 39 0x558abf8148a27178daa5c4e6cb98d5cbf5f701a6bbfb34bf4a90dcf58bee274fa7d2a5ff0984ac6edaa1899d697560948ca93bf2ca69b1256bca5998e9bc1bde675c985f6ff92e35df0addbf427d625cfb4417bacc96c26970b09d9f7952317ac5ff7dcf45baa67a6b6bc576d46bb30282cce8789d8ad737c886b0c528abdefb48814afe09079d58a13379a5ef338a9d55f0581667588d34ddf098bd6e33b7b15af1df80e97c1bf818fb81bacf66f2bbcafb66c8a4fadc6452276284f06d7877819e67f84d76c53652245191a7dc2ccbd71b)
(br 129
(pk 7 31 0x2fefd5d91c65933cd1f9177c52cfaf79c266c9be6e8f1789a9775abe6f12231dff4dcd325a3f696bd39258d3a91977cb6c52683a6fe70689dfd4ecd947a3e0615f3ce449f19e71ef3595d8aaf813d9352eeb0325aa69ef2807960b)
(br 175
(pk 0 0 0x0)
(br 107
(pk 7 34 0x596966a44f40c9a90cdfb5e03506273222cbbf9a3e6714f59119d48a2ffaf47a3d59a0534c8af2a3edab5ecdbeeff89d7a4f14ba9cc5b8f06ee743e3d4be5934f1c880f2ee599847dc546956cdb145e9133affb3b09adc4b7adcf6bc698ababc10f465226f7dbad5fcd47d1e06a749)
(br 115
(pk 9 35 0x4e4e2b74a27da8b7d3a97f37755d66cff02a6eb76bde50984fa56b17a7d5e9ded70a9ac4b84c1d1943df748669aa6f54fb510c49ac160e9bdfd7a8f80ef2d895d93eb700a5c4cc754caa2f5c1ae5ff32c5ecfb4b9c9f6f0e6e993582b19b324b554741bbd58ac9a729777c29f88920ea0d3962576e732974a6a5f33bbabd6bda49a6b58c266cf5ae5ff2a27b2ed243b5ebbe36bf583ae4bf8c1eee4bba6cdbeb3b4a6cb4a4334d8a0769743cd33fd73253cb90c5aec1c2b97eced83ab52a8e935a4de1d28c278744dff7399d3e4dc9c688acd57df77fc52db54d9f0a414abe02ecca963aa9877242f0b5d9cbbbeb7bfb24d25f3644e78bee95cf02bec267ad13348a08a7aa9a6e055d84a5cc2d7137975d8d339e203c64ab44d62f3d835829badcb526956bd7c4624f73596c1cf62717a58f1e54e5963202a99ac83cadac50a6c74ab4793bdeb076bdd6940a4eed781483d298372cac75ad0b5a2c1c04fb856985b75f4df12f4eabddd73a7bb6a00b5824c2c1f9c2d63a7b58b141bbd4f11252e5aa605689e85e6b3dd8a7b4ee85da2b104bd5ff028dbf99dd99be4435bef3e8f2be5941d02e65af1a3b9df966f7934acbeddd43c26e77a9adcbe4f876544c25f894d62a4d92cd831d2a479cf79bf0ee5d4ed0f6b482f5589341d1ed6e4d92ef9e2697bd8af537e924dcb6899c0a6925c115bfa3cf4ce98a276f059e71d573bbe5d2bca377dad73ab185a4143cb6617fce73bd2f254ec32e70e81d1373d8ad7a4582351f03)
(pk 7 29 0x9c95b5f3db3ef196a7a95ae4513956f7b15a5ea0dd0f65830a51acc2b77dd3bdfc83dd9be2f5139e815af226f1b35b80f27cf69137b3e65af338f18b2b77589defbd64992d7ab36e744ab76b2cde0a8e934ce6384a975bb49e847f7bad6e97fb95b5ce92d9db6cd65b78d22a3a95e674df84cce4d1912e0bbe0edfdaf03)))))))
(br 107
(br 99
(pk 5 23 0x3ac6a44bf0756ec164c3b47b48fccf32d3ab6de57651f2d92d2e03)
(br 129
(pk 7 28 0x7a711a3f0ffaa9155f3f193dc7b07ba628ac603ceac567d221cc3da44fa4165a5fad228b93e1dbab695db6df75e41d0e4e2189bc02f51fb1def2b09946420f8c3faca4e62f4b843068b868980a46db7654e0a4048bf11b5fa7b8624fa5c264f203cf3694f)
(br 175
(pk 0 0 0x0)
(br 96
(pk 7 27 0x39489bdff628a53e93eb95bb0488d930ecce935d95eb499e0af0746957dff764b61da2bcac9fecb0759373d2e7a06d784fa5d6ec17111d7fce6912a21f4eee5655d738cc1d01bb26f2628b8069f13b2d8a1c99ed2eabf4e5c49594613)
(pk 9 41 0x3491379edf6f79465f8bdd9138913d6fd1dd88cb59775a9cd326b5e36802ecb5e8f0d0c48aeb53a145f04647395fa4b1e34e4ca5c66eb0ecacd2e7a05b6f56bcdff396ed21a3de7bce36934a364cbb1932d54ca355e368cb65dd6f525c072669a9fbebd22ee701bb200c64bd6ec75ce9a61e44ebd45cafa3d6efbafe52eab154ecf3aa170ce592269b9d9e4f7755e54c5934ba7853f559f238a56e51a5c6f03d71b6d2995948b6504665ab192cd327aec31122030079c48e9bd060b469d4a2bc3cae57675488cdb6645234fd54e4b417560a4e2a727ac672b596b46d5ebd59f6d92c8e914f874717aaf28f1493db64fa5ca31d86dc7bac1d0ecf7755eae720f4a6c1ec554c7e994f01ea7394de0bd1eb73785a5b0754e23eefaf2a764cb655baf9d21bf5af78d7a6781a44969705e8f39d7def7e97e36af4665e51f37e36af5934f795af78c9789367f10839ab44b50a67b96dcef2b4b3c99dd60dc3c8d389c3155e4d5fcc2698a412a712ea77c51f77daf5eaaf34ca37e8181ccbc5cea20e5ce28b90a78c9cacb25bb2260bf123b2e63d0d05e8f2d5477ec83733a3eb8dff7aae48ab742ae89dd613539ee0c5f6eb0138aed3eaa6f5098728f6272d7a8314823a550d153dcc8da6fd7a54baaa9b2645caa830d3f7ca6acceb0a7555e6fd7a87dd59eeb9759667cc52d154c66f7b2681f38e25ff09b2c569e32f129613f1259bba16800e9229925b2caa3360bad6e7a06db1a4cb2e3e6fdea0f4cb2e3de5046d79cabd7ff9c3b19603bb03b3799e702e4d5e99d5328e1ec7)))))
(br 108
(br 175
(pk 0 0 0x0)
(br 101
(pk 6 30 0x3d4062f7647bd3134df122abe293f5ef38aefbee7b9d099fedb1c577222c9e9099d5c8acde67b5e1c99d17e728d5349)
(br 103
(br 91
(pk 0 0 0x0)
(br 147
(pk 7 27 0x66beee606912aa0dfa6745cdb31cf6fba723dbedb60687aba2917e7b2caae77742e9b8aacd58dcee5a559bf6ca65ad29bb9e2705a9dcf9b0754c592a965b77bce2fbb07a1f225f49aabee7359ed8dceeee5aabc83af255b44cea9b48d55762e94b6051feda89ceafb955d90284fb99ec4efbc8bde595a2354ce3daa6057d95c0cb6ae8d21)
(pk 9 34 0x4ad12a5f1c6f7b4a0f951615a267b98734feb8a5f10189cbb96dea1acbf66d2915eabf814bbb1455499ab1449d689e6f792d93398eb2f156d57bddf359b2e745f82b458a454f8d6fb02c8859cdd9334c126cbde03b0a9dc9656be2d1676c57e95c6abd5df2a928189c0895934dc4ba5795cb496b448a2913eda1e5b388cd17b0a67954f33564b228d52b40adf5d991c71b6a6b26fac15edb48b4408715d8ccb33da7d2260eb717962b70d17990b4e2d72fec1dae55912153a2f92dce0d5d754ce0cf67654824040a297c44ec1df776639cd2ea703931c1267a6ed6053cc920675248164491ba66466b92b6a2bd17c4ec56b8d21e709f1c8a4cf0cf5fc8ec53c53e63add37836caabd5d3abaa672d8a713b15ae43ce0dc276d9d4855f3fd533229e441a06f2b78539ca6777cb6b1759519eb1a49e6476b85b679e6d72ba155e14cb3739e25d99fd6a76ecd17cad73ca471bca320dd9ad14898e0e4d58625b6bbbec9826a9f6c9df3ea5dac1b849bd3b9eecccee73d80465b60d43de531d5333b159bead20af12ec2d77eb6d9354ccee60cb6d88cd4a5cb639248cb6cc285db54b996baa2896cf9b16445257d9a55809cd8aae4bf5b5a9c969415cab359153e5522e7b78b80d2a80f5b814199e321265f5ce85deb7620c08cb9d2579333c4ce7b54c9b87233b64b166f3138f341b6e5c53ad9364214dae1b2e60097a0deae742212ae98c96cbc99b5fbe8bbcbd9)))
(br 91
(pk 8 31 0x334e44e7f86a49accf3396604ac747d06b734d173d7f9068bb34e22f334a6b133d762629baf2efb3cdd924275e472f78cd2e671a2f732d98a4a5533c3947f6ccbab4fa1ad7e5944e097940adb246e73d9c40a7ae5a670e473028d60f068cdce321cb6e2e28c88b337e1a261f713ed8b32347ddf0432d553b02ed64e2bb7daba4569099a5f66fd1f60f73a2f5c93a03d3720e65a34eead76132cc126b22b982ca597153c40a0724547cdfb36d13bd852a84dcc6644628b15ef2d89c6aa6062519af2ef8653777cd358def22342e2da757e825e533cd6e65b0e6f7b1c07edaf7b21e86beb8f9d4b96a5333a5728dae6fc5e0637945d62137310763bb277a1)
(br 85
(pk 6 21 0xeb2449f0d3da5cde292abb28b9eb6c84ce3486263b6d224f9ecf484ce86a8e9368799e4d6bce623a6703)
(br 115
(br 152
(pk 9 40 0x8a83098a46b3ea5f93ec5eb48db280f5d8f59ad267185247adb015db652a4317db596b8a497378f59dfa846b1e95ca2588cf742e0396c6a9ec4e18b1b88947714583996b5968b49a6ec9bf31c35578d6570f255aa67b4771453ea1736583aaf6b20389c558dc44ae4cb5d95d80f31dcc528f8cb5dd612306d70149689fe29194fbca7b4772235c99cb60dd57996a1ee9b593668f89d0b80ec1c7a3d51f0e6496abaa7cda26719bedde15d85fa6748a0c1cb5a3e85d76e628cb86b1ea97cd9b3cbbee9bca2714b074e52eeb4f98e44665a28a1e5dc19a7c2d4bbbe9ca3e85cd4a7d7341aaf2d9bf6bf39066fdfa29688cb24db2ae4f7ed2271de54cb5d347c5101cc739b15ae0dd579449a65b42e6760fb627c3925ad10a677ed27cd9ae731c9a271e89a506b5faba1a6132d02e9c96a18b1466fb19739ee39056be55abaaf6b28f96cceeb42e271d6af8d6eb576375269f2933a453d5b6732a2b91443c9b3338b6aaf049df862d261688a4d3493e685c9a14dce260dcea54da21c85337e18b4a49a677e612d5ce33bc67b66df632db29764bf42cf)
(br 132
(pk 9 39 0xcb6ab7d73dce97e4d02824eab133c0322353b73d0ba3e519d5e311d7bcf7b4868a99e2f04814cb98111a577cc97d73ad6557b3b26af50bbd55d02ebc814de273a99d3702154658ea724d1a733a7cea6f77ccdcf44304edaa4d37825ef33d252bd15e44677767685dea87dd33a8d3a0ddf326b73589ffce5b54c03c1acd01e00f2aeca8327933afb8ca7d0bbca8fb9e7fbbe66abd620f45e553fcd93dafe95af35aaf77c07418dae5ae7ac4de050df8b2a999c0c9c02d647a6755ee7bbe5522347dfa271ae694ceb2e06b4b24621ae4a3d2e0533def338a8bdfa368f1b9d2a3da65f5cf58cff199eec53acdc5b40785ba3cf67cd06cfbefcff25ad7946a9bf4ce335757a1eabad6e9a517aa87933a16956f28140412678cf3580a5c9d4e5ce677358805532a6f1b53fb60f55454a96bdf66f695bbac9882def99d7eb6d2ed101f374199ef2a1)
(br 72
(pk 8 29 0x329749157c40ab728dccff0a69f58adb098bdaefb2104fadcf54dfa67fded794997ec51e89db673831d68f13679df09b36c57d99dd337efd3fd622754c84ef3e2afbed2ee7b9dce8da750c48a193989c69fe056290af5ef3d33c975dac4e6710435f1367bd3beefd3db9c7a4af79771931c4f06aa6b832f2edb5ce6713dadc665ab9cce94127f8da2ad94bb90895f6779efaccf29)
(br 62
(pk 9 39 0x245cf3bd8e996bf57a6c85a05dacb5c156b02c2bd4df89c730b29552a7d07de30189e5c17d1ef883bc66ed2a3c5f911924db282bd8e99ea5f25a8867cdbe9b2c289caa1446b07bde6ac0bb968bda2457dbbe8f13e9ba440ba3dce5c3104c1baaae9a66719ba4c76d922556b33a7b68bec0a8f2d39597bc69cff22b077c44e731ccc701e8366c3ed65418285fa54ddacadab962b5efef7b3b293457c44e341a8f66a0d22e7b0af896de56bb7f383101bec0a7bb3601b14f7aa67b5b935f6c54aef9e21a777028c5832db7d54d9a4d91bf8e6c513952b7178377aa5ceeee99c59abd35283450e297912b80f689e2a998531073912bbeef53c49b27341b89db0abd2aa0f95b557bbe36864ab968540d068f338020698bbff17d824399c42d2a55d33af51e975da0c5aed8372daaf74cab3fc07be2979cc7244dbe731c138a4537801ddb9824ef47bf5b52aceee5b26efd9705f77df647f3be2671b5f3d)
(pk 9 32 0x758c92e6f01a48c9d522e7b49ac56fe0dd1e013794be22100b3d4ec4493a34ed17dc9a59b5d838678cbae5c8dc88ccb4efdcb5578d393553688627f9c40529bd229b91e4a2706eaaba67349accf6da3c8469d499fef887f3334a9b9fe02b139a48250f0199df12ee91628d35dbf9c9bb6c5232e7b49ddddf5ebec9a832134928a21696a23a713e63555d54cab41bd6441200df7178b26b41a625dc9d01e02958a42ef9fe598cfc4ea011947b6d374893e7f90b5962824eae9f3b44de308a5f74780caa5a9ddda4ab6d38859df13a8d3d1cdaedb62814910bdd9d2fb96a1ec749d7dbaa332e34eae8cf42a9b070dfbb3736d406446fd79507c64678a815229bae5eaf180daf2469cd355e67575d513e9b98e32097bc51766c56bdafcea9909d4b6348373b5d9d9a65b7555335bca67696f2be57145ef3d9d4e25b6d9cf9f28d06ced6e2b8cba67b62beeb71aafb4d5df2da50bde57dcf99564b58e8d5629ec0ae71ff6e4eb969c4b6a99d644f43de6e7d8cc0d9b106d6fb3bd534ee288cb3eb189dd35758ad7b36d760e2a949bf58739a06a0dd52a5a2ef3bbba6bd0e42f3be6e67a2afdb2a17)))))
(pk 8 33 0x1bd83a2ef88455fabe6f6b93e56d0a603da2c2a2e550bf3da45176bd8d29d44ef78d05f6d8c530b24d0f1a7419776914a2e973982529e63e2ec9ed2ef502e9f5d594485a333cc8dd727f8f6c52d483a6269bec129f13a5229d5ef154f6ee96a96c8afb2b6a2fae4eaef84def1bd608d49b6aabadb0fb01d2eeb5758528eb9255a936696577ddd6d4ea05bf89d89d1773dcebd4dedb2177b76655913d01a917a9ecdeec9ea8e99d6159b6bdaedb67e6e84ce27d2ebcbe2e79efc0796c4e09d22557c4f8b0b9e95b2b7d04dd944baa13628b24897e67b9e1cb0a7ccce8b2c51ccb7309cd839ea1f2e639eccd475ceb59676db2115f60ec51644ef8b3e7ba4bf98ecd9f362fbc8a0526854afc8a2c909d49bf775d59e68785a6758a27676f8955df39935850e5a57a7284c6b5e6703)))))))
(br 115
(br 104
(pk 9 36 0x772e0dce67ccf358a51f3e6956ea3af4e675e53d8cc73b5825727b5b96530c7832d83cd14ac66caf56e8ff5847824cffbaddd603dcf3a9ee672b814c3820e9de7b629389eb180e3d3a85ac53d879075ead13bcb292abe345e5f9bc5b9965952fd2373fcb325afb15b5eaf8ef99eb51d794c2b186b9e2f2a95933ad15e8ccdee70f5ecea8a07cedcd6cb15bd52b159a16825a4b2914544e05d579bdf67b074551d814ea5f9e91f1554c824f58c6ca2a533c4ce6f1a90cce99eeb0302464bf911540a7b23ecd0320f3fc3ca039a2720f16d4af676b93dd1f34c6aa565857f352b2e3ccd9117909ec2bdbabacb179d4d6489ed34c241e422a13c5973a558bde2a75575979a90cc7033f33d33a3095d1e307eee7b459b0996c05635d97d3bd4ecc7253feaed7cd6aa6a45ed2f2a4468d95f9bc87c340ab75d8bc56133bdd63fe699bcf9aba7ae731cad32d7a95c9a38cc242674ac81456af87a13608d75b9e2f03135d6277b74cfd7bc2641556bd164814c7d231784e0d22244aa8fbee4d37a4add5f339e84d1e1eaec1aaae814de4d493d09a8eb1515fcd2180f4899da4ce8d7581bca273acafb36778765a74a641edaae74b34c40a7f96c2d364eaeb1ae799c565945e0367c26cf1b)
(br 98
(pk 9 32 0x4513adde53990793c87d1a74c4ead12d985630101d8399c39738f44517818348b9333a093783d0d1d8a51e41ed12b4397ebd57195933507b667403e728c03b368d33d1521b366749d35804a4a33ae0c9ec2cb98e6da3c854740ba219eee7a6a518ccef25ad775a5cceb9dafc999c0ecd6292b5632d40a34de1ca6a3368adc9e55b6d9f33f0651bf59b20dfe6e35f6c5654944997c0b9dfaddf651bc6d68ccd30dbfe7f87647b9c9466061d652bf8f48a138d5e43e9d3addf61b08ad68d25039b997c5f2e4f145df0a64f862f28748f9162ecb06cf104afec1eb8c51352569cd9325c0c8a4a3d954344ecd164566b69278081c86954f67cd63388bdffbc8244e9f0d908f6069b982b754c351f0db9ebd3095c17c6aba6fb8722f012127de5453d28cce8143d15b34cf2ac8a4f37b486d5d5fc0e5299ef5758765f4f77fcf2b3e69b367b75e4cde9f19ed7398f50c5c0a5059e4cf8f51d159bcff0e529bf59a0a44e94cf0daf4e20533a09094a4cf8bb96adcde9f0c41c9529a9fe4fb3b6149e6b5b966d799e2f7592b340c3b0ec9)
(br 110
(br 101
(pk 7 32 0x11e75ac66fd7f17d899d5ebf5723323dc49e41eafef2c1a8ebd3bf989d8534c58ddacae4e9d5d28cf77dd9a42b1872eb60a3c063f555f6eb47b14e694717a929ccbcca7d3ac7a8cdfde54a5abefc3e9075890b1d01c9a6f1389eecbca4a031709a844ef543e1791b85adb20e6a4844ec29b0aced88cb534dea2aaf819ea3e4837)
(pk 9 38 0x24603c08a4654ec510a66177510dfa3d13ac42701a97ceee46e6fddd308a5fae65527cf10bc7a13c1bfe7893e29db3fdae26fa4aa7b47bfe05c3c8722aeb0d8ec8768fcdcf6550db999c321d8abac1d8dab986c3b5caecbebfe2a5adfde9c0ba7d9bb0a35ae2941a10a529eef280342eb5e8724dc9c512b9ec1fe4264f1358a9ecf1819cd57dfc4ebd3651f1a8f6b954d25236d3e257b6efe5520944b657554ed0b9bf13aa67b5743b47d6e7f8c537615722b94b3464ce2557a9fec103d6d747a50e2b735b99ec56276ba3d9a2975f9648331aecae4d67b8d21a7b76d7b6c1b24ff37eaebac5d8d6941a3c608a59f48da6eca0c032171a78b49eeb7735caed8a09bd7a5ef4791f48df734c69993160f5db450b8d52adf708e9eb36c2bb21b0ed0997cc9ff377941cc9f2d4f5d6bb3fcdfabac54dcd6dbecb5c34019afb29bb352338a3e2958dea6fc35bff77d61db5d1f252f383214b3ec1d3e90dac9c488d72277569f5821db35aeeb93170c89f34d63d93a9bf42eae9fe548768b8a5b6d7002d940795465934c4829f14b5933a5ab052a7d3e69b914eaaf9a6053896601eb3c4153648a414f93732b9689558564cf63488cd24a4e01d717f676b11c8a4b52289d935c854d6027b32c17569f4e2eb34e2e2ed2a6fce0d6e6ae9b24164d2915d6788142a051a95ed69f33895d5f03923305eeb35b9d9e4ce29794559345c34ca14f))
(br 92
(pk 9 37 0x1175fceb036b285d6341b6d8a3d4aa44666980d28d525f0439a5deac932b69ddda2424cbeb6a9968175d96d8259b590b43b7fd1e78d5d57d1ec6e5f5767cd1f0facf3ab49bc56344f33c3975b9dd930adcb6753793b6c3da5efe19d7ffb23d6ff1717862396b53ba4342eeb2da3e03b04411b4c996a3dce398caed0b85a69bfee760a3ccb52196d1f26b48d6b233d823b4a09f5d1adf46d6cad6b11ae4bf2a4cf02b5e973aaddd66b1796eae9acf6ffb9d2eeb13a431aa05d1f47904ef0d4a0613f1757df79192764526b0c4de94d72e760ecd0ea73412da5cef795cfea1f4cbe7f93c4792b340abf8bdea7aa3a572fd2e6f32d037fceabd4de18c88d360baa67872db45d227333961fe970e4086cde3d43c66b973bfedb3982f2a43604e62c9593c4d67b3bdce6f3b32edb032534c4b929057687c18f44e7b37c8b0a7fcab7394852842ba06910e4e9d5374cd302b9eb185a1db3b5dbf45e77af5ff47b24cbe8d006cf9de757587267a2a449db647b9cde1cb3e1daf291d70bc390260a1ec936ca5f5352d97efd48c395cae317b6cc877f7f692acbf3bccf66a5d09ce9585066f27559f251dbd3af59e576b8d633bf01e6cc87b214481454ff1a6f06da51e85b62575a5c04073d90b35e30d9927bf4a64a3f37)
(pk 7 31 0x23cf4977399e87c4e699151f2b265a65f02e9dcea85d1ed25b12e75bca3e06e7befc6a4366adc47c3b5b9c5b6039ebcad789d9a974a2ffad4742725c4eeb2a565cf32d4ee54935b62fe78abbad2c5c7586a5d6e85cae55afc888f1e80ebebf81c528a5ac7b17f56372fa0dcf9b6cb513915a58a55095ebd68f1e87d32f9653789c5557c0e3e2513915066f48bad17e7cb)))))
(br 49
(pk 0 0 0x0)
(br 95
(pk 3 7 0x1ae72b149cdae8f)
(br 104
(pk 8 44 0xc7a1a3229006ea9cc6ae44ee98ea8d698f41b6d230f6b9a421f9b915e61687641ea3ae7b9d1458e997de332d7bce52d9eec9bbe65b541199d6883a34ed799ce6aeae4ef7fcdebca5c4c5e60d4b96d76fb92d966749af199e1ee7a436bcd985a06db4881035b6cbaf9079f34862f01cd9379061a6db2d061a1d4864f24e97755e03da267baa922741756cd8344e83196d8ecbb1997e87b5e7887d35bca6766d0bb3407614d9a0c52cb0ed8ed700c292aa497d36616a461d86dce90ddf075a57297259e639bbee74b83a4ac10333b446b2c4a0e8762f0da6e90daef799d239b3693d92ddf739acf383145b6b737a4409de5613)
(br 86
(pk 0 0 0x0)
(br 110
(pk 9 39 0x250d01e5567dff309c4b74f9ddc83a1f614d9a170f2cb45c9b37b6d062910f69b3ca6e919e613116a514a4679abe8b999ddd10c96e9997c9f3dcd9a0c7543d373cc8ac1e9ab0a2957c5101e8ba47fa6f321d9e80c66e9f5dd43dea168f7f5c18b68a25643eaf4f5857fd173f5d69432de1dae59ad7824ffb0b6ea3a254fb6c524dbb6b84f989828b8d69ba56d52ca6a4eac1d6ecd764660de1ad63d7ecdf4bde65f3208daf3887dcf4eeea3ad9515e08db55ea90ce533a6fcab13addedff2376bc9a0566b5cde4557d3edb0ee499c24737988a51f2abb2473dd627165a2e659c4268f996553332fac4079cdef3dc3b26e5547dd945cf77bc3b9265b61ee6f1e4fb34eb26e550136601bf95b58a4e99ce521e91a3e661d93ec28d6d8aacb8f09818dbca694dcf66f5d91d8adb6bb34c2e72cd964a38daf19bf4ce2f06feec0ad301e7560e452a84c65c191d311984caa1893685c07baab92ee7b3948a5e64d2b5c391482922b072eefd259bbb25dbd53cbe86234e5949b3dbaab91ad2abcc27f9ead24a4d80f14a467f97d1c6886612d4662766c933b9fad8ebfe4b5b924208a6ed0f01cc95ddfe2ed944e677bdf6959a8327588da2b90985ae737a7c1519aabad377d82a6a5b5eb27920f04324982bcf695e5493aff92cf99cdb6fbc9b5101ee70d55e2c9fe23ac2baa4fb35a40c837a751d6235c9c4c2fd61524ce29238b13fc66e77bd8e9ace2fff59651383b3267628d3792c07a54bdabb2426345e715daddb65db6cced2335b810300a461d84c523396f2a2ed71b2b)
(pk 8 38 0x65aec9eef93e1da6e01936071eb4f9b2c99ca16bfe34de512da742e67615ce554dc7641e0ddad0fa674392dadc52330ae4ae6b93fdfab10dbfe9733a45a43b8bb2c39add3eac65e1ae7496272b86d96cd73f640b047e48996b5a976280db2b597da2e3cc061af53324999c416159f23ac495630e43eabaff8a4de178ab379155f41bac972cce2eac9b4861f59d95173afb05f4e42d37bbe34a944a934fbd392c6ab9c6669150d4dc0ccb40874649d))))))))))))))
(br 151
(br 109
(br 119
(br 108
(pk 8 32 0x37cacf347b6c04cde4277adbf4bbbfe7304de653bac9eb70844f6c5b512fa299e3e38d9d92894352e258f1512fdf6f7e8a992cde1a2647baca75b966bd9720e169395939afe12c6d2cd062ac2bf52987d2b24f02956f19bd3919b4af2269193e7326ca70b48436a46915e49b2197db04c2ca878695e9b9224fb4ac5821a556e152d85373a55b6aa19b36fa4b0178dd64f1b4df82434aafd2d4e26437b6d6da4d31f99d250d2139c7895b60527936425b8151f825fa3e4f82fcbbcc19239be14cd3ef96c9b45782f93ca218b6b3616ae40466db145964257d9)
(br 116
(pk 6 30 0x97479cca329dce4d8cc95b683ed69ca38c7e1f54327b4a4412919de9a8ad15c30e9ee6999e5b)
(br 96
(pk 9 35 0x56869d5828f82ce645836d89caa876907413a1e56f65633205091c1934aa6102add1f098cb6d6ce9c394ee36909cd82ce3357f60f64340a87139147dcdc67c8ac1d26989c3b074b2288ab2def1b50e09fd7f648a69afe7313b2dad1b41d87a3e64926bd0647650ca92157cea3f4e4ce13b34a814ce82db67cc9a1abfb1b821f6582b6de13c16bd13934ab3a99d6d4e2b10b4aaeccb28bee75396093608666c392cb64b4851f228cebd2d807ccea77766e7a724d92cad47c9a876370430b4848af7868169bb3b21bfb7bf406f659def5fd7ac10520d9a45216da444e670de674c4b33ab0a0be0b78c4e3b0fa916b46d7fddf87904acb8cb78d1d857fcc21f49754c1255e08afb2d9db441214c3e935432cb3ee753b80467c0a4d6fd62fb15ec9378295e1c98535cd1f84b4ab1502ce22a613e66983a9720af7347fd92711d2a1d8dc10def02d25f3a720f4af4435b9847ecf8720be34ed69df85a568da4b54d0f0a6972127c8283075148783a359b0db196bea6cd575a27f95902952e7058172fd906e3f2292bdecd956ab1e38a1c6554ca9091257eafed32dbc65999d2128df64554dc52edaa225ef4396488c963f27a723de4aeb7154c03ef1b6ab9e8eec28b2d95b6d792c6d269f37659d977035d973aa6e31ecf22244702af74a5c9f82478fdfa55b350ec1016d8ecb35bc9d2e512df5d65554c9e34f65b6094bb395c3)
(pk 9 35 0x1acf869956f5f65fb36cd26d371a733c1a43156fe737fc766743910667153c68304f638f77cc2410492e274aeb19ae457b26f5b2b24f90716c84de59a0c576c9d3bd0e3055f33929559b15ee88326d799b86957b2b93bcde10737ee8b95b213fc332db88d393c9605eccb8371d8ec89c8acf27fcdddfe765b49ca1d44e74ed699eb120e4b15b37d927c07349fe41d357599e2b26c96f2b9128ab493cff19a0b3c8b69a99cd34b928ab6dbcbf89c566f4dc6915ce872621a2fe0513a1c54de555bad9d39071122b3486a59ca4ff749edb4ee3b06e6419690d151bd430d2cde3155b2b3d95fc2ee976cc84e569738a967b64506e77a1c667648a3255250433665986b2c7e87033dd5759b15cd0da7677b6c4a0923b04ea55bf837278ef0c138df19b492a0f6ce9c83adc563356c6fb4b96b361f4ff37ed9d3b5ab1198df152d95b9ccf65df8ea9f4de27129fe8f1d82fbac8241cb95620fb64ba10cdadaddbe2a1f9d63c0a6716697af82f9042dc781454dfdb212ad541ba1ca70b3bd0edaf77c0b77c9cef0e46d4e5d6b95b90782f9bcefdb64789c546d77e0d163e26f7983b4928aaa67799d6e47956c34b86ae3255bb36f7a1d85339de2d3949e90d4304ff7e5c448370e5d593638ce527909ccefd7256330277dbacbbb34eaa9bde8703afff716454de4b19929de2ee672520ee7438a9be5c16ff99b5ba1ce5049d40a1a6fb15c93c25929cc59bf991123b064d358bed2e4df64de6f92c342abc8edff1fa0cecc7ca7158987523))))
(br 177
(pk 9 36 0x7994e3344be6384cf6b14a42121de9522cbfe7cd6e4d29cc2d2b11952b9cea4258c12cfb1b82f821ac4314794eed3ac398e26eed31d510933770c579269de8ee1343d6ea18da4b0b5a20933cd91951c79a496c2649330af2b13e697076971b5ad309eea4d2336677e38c968e0933db29d4cfd9cd1aae7bde1a0866e73498783b258850e4399b07b69d29b5acf9ee0529d1eb90c5ddbb2cc9f0366eed2796d39ed9f029fe7bc96593aa4c2991e6a5f143c2d2593abd3fd6e053bf7743923a72cb3f0fe0d8e6cd864e4ff43b2c856d2e439c47e1a886971b4cf65905062634a484d4be512a4dfcd1e568531c6e74b8d6596d06f30b2ed5bb4a25f47c661d26e4287a0d76332b4501dbb25b098dfb252fdceb765a486d7fcb67f9de2b7652e8860dc2999e0af1c60e9d59668d2bde7b09f4bb3e92457bce63b3aa9cbb896add9ab19ac7ecdbde4a7799e1fc60906853774b64a3abbd10cf733bbe4dc4d860ef464195b2c4a9a94e97ec8950e7349210e9982fdd92d8d439ee9c9fe56b3e4525659edef33a0da363c4bf7f)
(br 129
(br 96
(pk 7 29 0x21caa639cc85d6cdb9e67bb33567568c9f0984f0263a6e13398da4bc392efe438749269dd1f04d14a98c9397bdfa2cb9e6e5dc7c569fe0568c9f1915a5c260b27f84e6e328778d8616b9def2596a4110b9b5168c763c62d190e90f1b496873a909340b26fec287377c275f47d54cf1a1f5966b10976e60beb16915b9d3a96c263f41dc3159f36b5ce4b48d965698f2464134f4ba3fd9)
(br 103
(pk 8 28 0x76a392a0d79115de752b10a667a460477b348a66c29549f1fb2c104ef23fdfe29eee8d97177c652e4dc7e4245251de4226a4233bd4f5c9ab7fcf6b1194b99d259b689293e6bed10f9ba4bd39663d9de8a8be2257185333def1454358a464b37c65a2f88d0c349eafb40a322ca0d71908fcbcdfc926cedf16b4d667b44b52566899c5851d866136d57f3a8b2ee85a3f5ba486ae4852e4a778743b467868313074ea924fa3f0750f5d8cc3b1a4291a5d23d9)
(br 92
(pk 6 25 0xd1a5c65dd2130da347bb373ada9ab7fd9b5b8ca1c852fdae7b2cb2a4924680cc68091f46973bda49ad6bee6cd2232f1917ed6e734390a4dfc495e908cd2e8337cc2adec85ab7913)
(br 132
(pk 8 31 0x6199908d399eeb2392c04b307e42975eaab35f68360eeab14927afe7db5e598fd96ff93c9667589ccea8333d6ebf895da5dcb53aa0c9e652e92d123d088f1f0d1d9070cbb482ffbf4967312e3ed94d64e97e87a46169dfbeeaf84a3f7bb3e5faf5d6ed57d83dd9ca4fae4a773826665680ec66fe35965dd9db9d1f1995a75af52c914e56a1638732577482a9a0dce421a8f02cfa5a77a71b5f65b2b585274f68f89435eeda733c4be91)
(pk 9 40 0x5d93d159ad220bbe9b84dddedf43dd79fb81487f177485df27dd849b377a1888b960eb0feff3b3cbaad1bf4b300151e126ea0391d63451b1f66b49cfdab16b496cb48667872cd928999cef93c9625f490e26f91cbfbb10f33193dca92ccdf4820519dda97c6d7fe6ef4e026768caf9ca2690cff614940125b9da23242935f7d88413404cc648fce94c6d66904cebfed12ba1cb45637665fa13fce739c94535cdd850a64fa7e4a23e92328a2667ed1ce42876696ddd3f6b5cb488c1b85375b3b2ccff60ecdb3ed18088a267527b614ad254de0d8e9127701c84c775be225da348bde32ad3dd3b9f304b368f75fddad57401df7f8b4672baad696a824d66ca5d9b10a490576288fd53257c58ecb3e37aaeb9ded09847cb685257e6ee4b2cd720232ffb44ff398ecc3cde9cda2ef5c69190429b0d49b2c4df89b314ec3193a71124fa4907589ed2e61a14af2793466b96b5f112d7d90c7cff356ffb45ce8983b77d5b739df377c4108cef77d73a5380b0c64ea2c89a48d33def09e3f87013db0738badcb46573afb0d73ccf4b8344e0d147613e6f8fcf69c935315b8095ab1976332ac96877a700f8a25566a724139a21a531b4bb85ad193e7b176bf92cecdf09addad67dcac7275cf33cd67b9fe4a75a1e774858e94cb53d99e4ae7914264dcef0b50f37c64e6678672e94d224b20b5a4dce677a14961837ca74bfd93e333af744c68ed977f)))))
(br 116
(pk 0 0 0x0)
(br 196
(br 99
(pk 1 1 0x2b)
(br 93
(pk 6 18 0x762b4af2b41d33915be8daf19846872014ce351dfa3ab9c8f0edb0adb646eb102e9f4bf2a5ff1b50e56a5)
(br 111
(pk 8 40 0x4f38bcd9c26f5f2bd265ab192d3dd9a6ac6653b3687aec1d02cb1f82438b12519ece6d2f31904d0f02e46eeaa46a76369c4ad6bc04bf2aa44f6df1fa51f743dbe2b6a241e7bf44332d22bf5631950e674ab394efca377cb61c9d53712999ee7895572c136698bc66081768d4ecb528ddf1994e75133ed080377890c9513c04b04b36996c269a96aef90a453bbb33abde0e946d2f1aba4d716b6b6aa1d767bc8e7bc48a955e6340c91cfffb4a0dc8a616b232aba0567687e7)
(pk 9 38 0x1f6074969d5f612255223756fbf28c1d214430432b48a355ce9355f54c876dbaa7208f5e3cd5f194d482c6563fb6a30619b70255e36891c20bcd893584f15a1fd943bc60dd07c71872d190ad8cc16b73db7d194c241952f191dbece67b1d002a1e5947488a9e66b02fbd23465b48afd2999693a886c1e83e538e373a9899d2ac653f33e6fb9b35e4b283a42c4b512fa519eecb75fbc1c49fd9cd8cce67783a2b6241bb46911e664bb3cedccf6fa67693d8b22fc676b75a9acac83c88d71b5a6749a7e63299d3b9527b83a0b6553991f6c4c1dec8da568bb197ddd5ec9369a9df97e0dd07c3cb361db5a14cceb49ecec89ae50ec1da320e728ad8edf25bde9478c946aa448aafbbebc9c4ea672b00cf5927c04ff7dc77f7a3e733c6d1373d9524115f64e568d62e716c76ef83b752589845fb15874ec8c91d0e4b33e247f8c9eeb1914f6886053527d8ff2b4ee369df914c70fac485a72bc66a40adf6a27bf3c5be872612a5a77eb1d1a1b707373d8c883fbc4946d180a0d2505fd94633309edb620c94a71ffd81454ceb2c820b6d899b6e7c483ad45a3696fb1d0f3193dce241e241d68cc2fb810cbd90b4aa3f0c989538373a96915969d4eda34a056bc1))))
(br 188
(pk 9 35 0x75b9d8e9f68eda777eeda894618abbdad36e5a733dcf67d434ee039d5faf7af4f62bf82475ea861aeccac985b57bca93a862bc90484efdff139c4a76d8a98247208ec02dce26755b6d999df1e0d3dbb442713bc671ec1caacb074353af7db51275e9d5d5e431356b16593db53bc8e0edb92d43878c783176fbc78d3b9e169f6540733d433dca71644e2dc192def0ccdbbb2797563cd317325e0e2411e6f72322d8cbde8f23a6e3b2ab484c32273bf28c2d54c8e1d2e4ab2783a32db0b5376a29dca365a1cef2a8a26ac02bef5efbc7b07194f1b0763ad205074fb6241dfb90782fb2cd5954f9b6a8fdb8623d1ccf2a8cc56bb43c7e3ed1d2e549ecff3bc1da3e72956bc984f127d534b9529e0547bba066beb6638ac3b20f0432d586ef8da5381553259df8989f89491f8cb51fce337fc68cab72dc4796edd3929dfa0af0f2c1cf98cabd21e7e41e4f20becf89fe22d8fd6ecb47e25ad0284e3ec76558920f27920e05132dc55f632195ba797d05f2ee2a89b1e0c2a9243c09c78c8d30af525f3bdad5cbfe33492fa9c9ca545356582c76918727c48e2d6ca36a5c878aedd1f690eb6c25a65cebd2793a77a77fd259f3088f3d9b6af8172b2a4e1dad3dfa4b07d15eebca8a5c1d1cc9e14c3b3df8ca91a4b2c16c1cff6da0c694f41aa68fdeae562e751fb4c32daed89075cebd312e760dd5a46a4ccf4b8fc0b73934f1419a28309b9d89d783ad6ac46d73b1e614923c1683270c702274fa91b4496053dadc54daf6699d57ce6bb0b53b1394663c7b0cc295e09fb16c4e322b31d060757973c562c97eb1abe639ee6a447d7e0d8902fda77691b82df)
(br 167
(pk 7 26 0x68df72a76ac4aec95357bca343c0a71210c807d15ed6d2d4fcca8b0728da34d5ef2adda7791e94870d395e8a95f5c92d3549054a9577361c95b9d0431afdaa86e7b124e3df3856f40a0e5355c6d121694e289ec070fa0b4baba0dd2bdce9597c4ab028cdcece2a5ce778aaba039ab2add4c2df)
(br 176
(br 123
(pk 9 34 0x11e0af395350a64fae40a5b85a411904edbab58b9ee74f69297488ac322b16c64efd1f6d9563f26b0d2277a5d0f2bed7b6cc70995a4a505780e66decc3dad689f44d764f57c63be21327d5d68d5f2b4bc199e7b8264f2a47ecdb0d896b5d533dcf58ae42d73aaea1e7b048aa452e2b0262b7dd89488ad8ca93bf5742d5ca3d2f0651a49644a470ed5f312ed3f2498375c9f9b07bf52bdd9b9ee74e6917c4cf3d957ce35eec84c44a21ae3615fa41d827301cc715b46e7a5492cc7dd82ed7647613677ce4b57441abeec8a2f19461320f62521b9e9457dd92cc7613e725810b2f62a056d96350c3e8a2c1d5d02a399e61bd04dcf3561f47e59bbacedce99e5957a614b99c6d8998eb743d2e25b6d9a91a1e978feca867b159de2a910e232eccb2b12264b43d764f3bd2efb969c82d1b04594a86295ed4522e743caf5f183270e61376415e0dc9f1452e8780a0e3c1323f6bfe7ccce2a5e84a442c19c4c6b47a5d6f06bb7ddb7d94933c650f75)
(pk 9 32 0x60f396d315c82c662b419cc9e2adb1cce205138c132aa64b543676518764b1e7faba674193c4f5b92d66d0655e67b2743063f9c0a7305b6c542a5b79a536b5cf25b36aea45d68327992e49edb2cc16184f73a89cb55c61d9df9e6051520a0dfadb8f324b5e8ac4c35f66b748824075262ca6ad13a956057bcef76a3c96a19df966ef82a320b26bbfda2c91cce8f3b44c967798494e705ded7c83f46f88715b8cdd6bd76a53982c6b419925966272d3baae75cf215740a2a2c99ccf3da3dfaf79d61e29ce6051649d2a23316d377259b2c1e9caba87a45f7759288e736ddeb449ab20c9cefb6dd960958323357f5e67159deed3a975a1e6b2af7e24798665b02e90c44ae48202a39771305796a594f687a45392a5d6cdaf4fd25aec9e3348b4482f99cb51c6b90fa32eb39a5274a77dcb315855d4c9a53bee7b2ca2880e59815223299d9564f4fa94cb55f7ef190b46da87d3fc82b9195fcca9269eef5a24d58abafb5efc3))
(br 132
(br 158
(pk 6 19 0x1762791a6247251b49e53b9eea9b365908a35c9660b6d91d3705f65b9e4b738cbcc31075a297)
(br 95
(pk 6 30 0x3ec9be96891b5cf658b2756d70d1c5ea3b35b57db5e732d3b511aa98bf466a5f1c79c8382d76cb4d5f78f4194e278749d15a1e0cddb8fc141bac168783a54dbb7)
(br 194
(pk 7 40 0x31c2605960e93ca8cdd66b25a3eaf91db51fa5d8ebee15048afb3b356fb20e789667b7fca947c162663889755b2aecf302ed692d2e98a9da2fe099e28a86675060df4ddd9e0e196553b7dfb4499ed78e35757697059843b41a38df31ca715f130ec4eb12acb29e737358a27ba0f347efbc7a4a1eb7)
(br 185
(pk 9 29 0x3ec9e5ca5443043658ca4d28c64e2d1691b46ae1ae3574ce2c89c1658d829bb5a0af43ccee75c659ac49ab72be9bb042d5d8f33d0639d1589d4366ccf13112b920e4eaecbf2b4f74eefb826e77120be09768d28f9b97d20f05f395244e3f028259b6399c6276c2d658ad9b76bee0b54cc7112926dcb9eeb8c9a67adc120ee0b7d2bc4afbb129b876f1946da8c9c5d6d13eddac130b6da2d6e799ed79ed5d4199c4e19ccac17dcc739b35af11d625071e35baa5a7689145726766b9d0469c8d57599ec1d0f0744ee75749748614de3c2cdb3a92faae8a22da728dab97740ba86ed490a64db2c9f05bd7a724135b6bb6988f77a36825da0b1455d339da832b491a705b504a0c9c9f1343c4aa7677e32b0727cf6920b05f0c4b534da2671449266166abafb13996afb34e6bb8f3944a7bd2c7075bf9f)
(pk 9 34 0x23cce337336ce6cb2786db4ce68f011657adf2f5b65ab9da4cf8641d4ec64d59ed62c9330865b6ef934cf0e47e9cbfe831b5890cb6c9ab695ea779a41e4b1330d7a021d1a70f3891f5d8c99c6661394bf4af0b47e7b676b72793a9c94e4b2b5b6e763a495378c595ca72715bb49cc9ef34a2a2b0c1cf167661ed57d9b01d6e57c0773fdbbaf4e67b9eecc1d164f76758c7dc099c3eaeca7058a98ca058eeaac41d3cd17c1f9b1d3cfedf70740e6907b5153b1f9ee4d8f0dfa9bd89e3599cbf0776ce9da88d3a62328f31c77a4d274f71f98ed6a9db0a7b4a675270439edf831aa1f51e0b7557920b9d3097ec15eb494e0e8a2b90cf2752a6e878ada4f30c954ee95ec1db65383a6730f04179a25b6ca773b5a0ea4a1ee74c28f26826db25aa66783a879638347e6b9b1d272f4ce8320c94d64f5ed4c9e4b54c20b6957435a543c674f73ca733cc20b69cfb9c83d1dc1d5bf583b97)))))
(br 108
(pk 8 39 0xdb6b02870fa6caba039ee16bc64f3cd8630fed62ff9073e6cb738891c6d1adda25d52d545f28cf70980ef18ca3219a0df72a5ce7dd9265a702eea97709b7d7385aafa9d90711256465bd7db44bd39ee03b7ca74ad22537d9c2dbed296437edcdb3cd2b448d3a1e4b53b7a73dd5d0b4120399c863cc21cdbe91b6c5e8f2aff6a579ee611950e8e35b9fac872a739cc9cb1fbd2442db2396ed14c5857c44e7bdd9b6bb5e9eeb773b992dd6c3309df6db460513bedf10139ba3be274e93ce4dc2d365cdbf8297)
(pk 9 42 0x307ed04872b1b5af4873580e4b1e7533cc2671d57ab72a4b0aa3cfb0b65993b0aeb39abe872a6fccf26bba42916891d1f064b23c8ea9a6e2aeb39f6fdc83c8f5d9a379b2cf9baae71932d3665389db6134d4ea4b33c392169059843a1f6755eb470655ce0923b499c588c9c454f305b4cde3c96678ca346ee966325495ce8ffb83a41ed6ae36170448a1dd75f5ebee1ada97dc1dfdda3fee79de907a2f9c528e64f5eb36d28ee770c8f33d222719e3dc3f873e6ee8ac76cf255a3d6330726e87d8cb4e539969075c6ae9efcf99df904120b3999ccf43b4456be1320f3a856271533b9d19359d5dd4784df61d31e0d8673b6d1e752d12d94d358a49595757966cd930b0d6301d9f2784c1d15326b5e7cd6232b9d6ed1253a3cd360edb1958feeafa513701ef4e558b655e4efd9b049f35268709a1e28a399c83dce8af6866f8b449076792acb3099cd9265a716d53b32d5c618bbeeab2c96411aa78aa6670aa3db66754c2cf9a4b9c124dda3c360f194b7ed68984cf1dad16927a5d1e3b23dce89ccf419ee090102db6ed3a7011db9ca897ff167908e8f6bd5f30aa6b705f6b497e092689df6c7fb9079da1699eea82d2465df09b369dc3b82df)))))))))))
(br 129
(br 103
(br 132
(pk 8 28 0x19f35b895c66b73787242ed66c3e8eb221a92fd34bac7eb9213e4761a9197e674b67f8430f66d3dce8caec079b33bf0824ff933fbe25c9249fe550d77f0de66c93adb0bd966741b48960bdec3b5fc7a6fcb057a934eea19be72aed7292db1b6aa47d17a834cc03a726e73c6d2bb67c843b5b96a02e2cd33ac71c4b7926c9acdfb9df6753dac596422f18eef9fe428301db0741ade1b34c4b6c9b9c6632f1a72d111ded17d4efb498e94fafd1fb9ec1cde750cb4aa6570ec663524f3c313)
(br 92
(pk 8 27 0x66c1bb48a3f1e928a214cef378043506ee9de4b77eecf6017692cb908624f84306d2ed3b40507ea65a9734b79af66c343901e97084960d96efbaa9778da43467ea65a189d42f199a6753c43b6fbfbb3071cb3d19addd683013aa4f908cc39ed0cc6a5d161e3393773bbef180f3bdcf5ba45838ce0c650e4878cc3b66c699a95966f12ed937d3f237c4c91016b59b1bd06eb25010d66c69d9af4effbb3144bf2d876b92dd3d766741b37bf85bfcdfc9e0d9bbf5236ca8a1bd1c34b61d93c4de65fc66b76d91bbb3194ef3c59db3608c0a7137c7e5b23be4959a7691435857e8a2f8cbaec124f920ec8a009decf9567fa2a6aafa44de3d8cc6a9d9da95851fcdc51738620d1327cf349082046691254fc3)
(br 162
(pk 8 28 0x2084dce92d18d28e8363add2277a776895cd1986d1bd679774ab213ad8ed2fd66cae7db6c9e924a328257a1264937e8f59b4b95c851fee41ee740242db41b147eb7193fce71f868f407d16187ac9af4ff6180a0d7618f93d1637615cbe18b34b54e818ff7a99e8096514586d7b15eddf007d1ac6b762aa602c34f30cf626aa674bb0f7d654adc392a8bd76d118eb7689ef2d9e61e72ae5b6539b3589a48e4e868a73d2130ca70d4e45157c8e878edcf9333a6f1ed763e2f6354ed3b9c59a6f23a53179ce84ff43ee759f3265a9fe3b6d9b358b466e972dc7a9bbbc30db67f8cd04ef4dd3568a4a47f14f0c463b0d96cd7fdf15e464194dd07d8ec3669fe9dd7964dcea4be2b138a6ad1418ec9e411345)
(pk 9 45 0x67b2cef68c074b99abf66cc764de34914e87b46f600e5fa4a5cf32bfc466053db26f931e46130fb59528fc8780be5d6cdc1b5ac53a84cae6731c16b3663a6ec995c7e8799e0b4e2778d55ba6e751f9d499e6cc642664f6c4ac78349bf8ecce805d1a1e6395c6626e63afe05933cd6e3f3bda31a2947a055bbd4cd2e320ed724e8f4cf77f6e0eec5557cd16695487be2054dd9a572fd9d6e3bcfc84ce862fbc0ba31eed9d498eefc18ca13e7024bf4967c4b01c835f20f52fbf996a85a753589eb178ca75db9d374935adc78b6d6ef94960e8e3cebe2c9df7f09e909e67b3b23bec24d83d8e9ace50c5d67f96360ebb43cd48094496d10cea4adafd7a760f754e57585a6f965145ea2cb3706d6b152814ad31c0b26391ebff10280be55426e720f33a42573dbdf7a1067ac57d8cc04d9be4ef0995dfa1c9527b2f195cf0f903a6e8fa5475256e8a7c48ea4d2e549f321048fcaed198e7533cce0f6bf6896557c7b061ea54966b49e34738dfcf791da4f692b74548b7b0ce71ea5d0f7c87e4aeb3cd8602b1aa687be73690c0a41e4936b5cebde5aaef9d5d53d833bb7fd24f32173df2d1af219bbd0fa433fddf01c9693a00a624ff3aec64c3395e67ff467fa5d7913eef1fafccfbf837cf4058ee74ce862555e8147e4e9b34e48e7f9080e17e02c75dcddcf30ddeb13cd2e69f95e50f45346c3258cc644c05388de3338a0d8e7bf5e52e77b9d25cf725621ed9358fd815a2713bc577dce2da8a25b4dcd9be5a24dd0f3362e6ccf30cb626d44ea48a4dc64ff68c664f9c58e75a5cf726feced851d8d))))
(br 132
(pk 7 34 0xca0cdfbd5761d9ec7ab93263f62a3ebb1b456dfc071e8bc32f605552ad852fc3feb33ac71cc7aeb64c3be737d23692501eb4aecae053dc3bbf8d5b8d6b73d8768fb152b9c34e4defad8f249e91075cf33ddf7ca5d0f)
(br 110
(pk 8 36 0x210ec077ce92350ed13bf2a4e2db1b4f6d69fec996d1e01d2a9cdcdf27d396bc1351e4b1a7b4fad6bfe416da4efa9cb5efb1367c0995a5706eee93ae7211a7a26e351e7e3e3db6e2f2ed930d693db5144bef5179efcadaa191ba1d3b9d40af89fed78ffac3f0480e3d4fa6f84e0c1f59305f1fadc664a1b47a2f2541dd99d5d067931e946c335e7b75ce4ea054290cb30342417ed9cc94863edaa90cb527cceeb3dd3e92c4c078b724335b809ec641a7a3db470690d77ceaac290e73a0c4c5b48397d06ed6a433a956fbbeda32fda22116507377ab363f257bf34bb696232d5d9b6cb67f90e92e6abd9d9becd1fbc6024a438cd371a72a2cd58cea5abc69cb3eb775a0da23f6da770e3dd64dd690d6e84cf9c44cdf250f495b673923b2a85b7f)
(pk 9 44 0x1db9b6bda89d48c9bd1e41e5193aef869be49f83489acef57d6e4ebbe878cbac0c95a334dfec7634754d3a920f28d8677f7f47c1986277a7203cebb6aba3398e285f7e94d0f9fed687236a62679b2c29286f76a6a16a57bc3b505df3487603f64257fb9bf6ca36b5d67520f096a937bd1e3362a442880ebca3e7bed7a768902ed9d387d112672750f364ae7101eaa6741aed64dce0966952d26f62abe336bd6e3268780e7b85a3b20ba924c7199699d0e4aa77e21fed47b49bee75ca726c95cde3d7d83a3fdb45f89da5b897c3bfe2bfa5c5199d212db14f79eb24d578cacd9b2972a99e225f34df147bfed2b63405eb37c9eea1f49f923dd061163ebf80eb7075a4b2daa54b9d4d49690d866f145622480b14ead35f228aaefb48fd4366befb4754976a3e1ddb3a71b20f4da328831bf683ec567db667a2924d9b16dd61a92d2cd27814b333db77f6147626106c30fb5f2ca41ef7baa3f3a8142ae2bac7e8a90c07b4b5e8ff89bdf2975fc6be0ce62abad9f479cd1521bed7f693789a25f2f))))
(br 125
(br 103
(br 111
(pk 9 35 0x1edd6a984c54eb625350746a97e2a5649ddf04345f33a64cb6f57ea865657aecc3173dd6afa1efbbbe4d9ff22c280f6693c274c5d603a5ecfb04d6055eb12db473a901fa4661f77f2db4b45b50b5894ddb7223ac0a2899d60e32aa62cdfd1d9b0249c4e9ec546617b3e47d2d452e8becb33a2cbac9f82c28f3625df608a93c26aa03c7304b07359c27dc99dcf7e9feb1ab8eb5aa3550f457b2d89049ab34c51179b62f27bad55a24079366b11b8aa4504af58ea2f97e4fbaa1c8ca9f76ac6e41e4d95177dac96a02b6acfe936ad654c8dfeceb35628b36a1b3b17bd80f0043415aedbad766b3e6daa624b53ccd7d83a79b2667f6a512cf2d65ea4f2d4e2fd625df69112674653de0a3befc4560badeab937d4301e472ee554435d95f279aceb7f82bdf7e886870437a9d7727cc07ed4470495585489ad9b50daf7b1955cd1696232a722d12ee95101e572393eeb43e1c982eb02a476a224ef3db39f757d8ebf4b52cc513e62cb12d13388ea9b7da8a21a1c21ebbfb67667afb12d635ab87dea65e096237e92c6fc9f7a7f977d6cd3894e2ac9e977c50f4d4df356c4b59ecaeaa6752f6bde2c6b97e9a60af64c12f601f0294e6fb0757dd99a962562bb0764e93e7798e13365ef049d5432c6e553574eedf41357412050751da469905893cd93259cd82fd1cc9e6fb4abe0eb05fa753bc5147649a21a1df7e5884d2e798a9de091d64f356e45154c96af7f6159d95360afeaa758e2cd824f6ae83a1329dbedfc5145f6234dda57a944d73616a5cef0e589038bcfeda24b5351450f64cc7eab514ee6743943b1d6923814ef2b955224f8f3c4dfd17df176b38d)
(br 93
(pk 8 37 0x76876cd6899caac993ca436796b29dccf65a46bfb364f816732498ca4b63acf2674cb4e2d6966cb39e1d60f7753b99e2f5dbee109cc1d454f8373ab3627c84e2731143a49363abb01e3b4864d89f076ff0f2741ac148cad33c9f2126d965b2a928bc825717f3cd0f66c68bc943bf27790ecd22a9db60148aaf955f2356ecd3bdb66b1792894d640a2f68a2a867cd22c50d6159b359545596b177ccfda1533add964d909ccd93664a6b6d8bf07127c8762f05ff29aa77215cbcccb4cf6d877d9f6776b34ab232105ac49b7399e14c4e2fc49b3d9)
(br 87
(pk 8 28 0xcfafe1a4fbbacb26cd90a671c4954827783ad695f76b0523765b64f9cca70655b209e659a1e0eb6ca70580f0e4e6bd04327f6a331cc16450ef05befb44eec952476098fa2d12715fc1db737c548db9069541d7c48a7502af5fac16da1e6b5bf3cec86bad0f2d82ce2b76593603a1ca8f8a46cb6dab42d37c16c11a6db195ce7982c2d58cdd791d7822a169b2b10d3cc9f712749b01e778ec0d60e24c70ecd9194cded4383a5383b29dcf75b04c76b2596360dbbde624bced60abef59ba53ad62ec83a7539a4434f88599ec7403c9f79af25bc393a2de1e9510c0a77a796fdf)
(br 96
(pk 7 36 0xc993c82f96a2a3a41e7bf02b2c394ee77e426cd0e5577c264b58930443d8306ad3e60539f0e1cbb46514562135bb3ad93e7b2dc556215ef93c821a5783719469d0f814397bd2208cd68ee90dff27dd591b9c42a337647677e01e1d26c84eaa621dac5b533b985467d241e8af7f301e1c8ca428ee54957f29ab125e4ae7)
(pk 9 46 0xe741a63373bf7a89b9dfc1b4868a25aa9ccb482bcadc391997aeb150b63a33eeb1523a71ecbb476afebccdc53afe83069545522f6a2fb48626b5eb7d8eb0a872fe455e951dbbe774aa714facf2bc9febd7eb4f3936424f3bf0bc11b9deabc9fe05278763395145df6b24d908ccd9359dfbb7b2b64f8cb2b415bf9576cefc1b8720922a86337e96ab37f327c942785a4748a6b439cb5a76c9f3bf5cb7d857bc37f263b48a4eb26188ec2e5d91dafed3274cef528932fa1f50dac9fe5e674ab0e59e4828778c662a5abf5a42ff370bb71326cefc09dcfc1bb4359d6e9e5fd2bde72adaaf73b1c72bbd227385aadc65153648271588bc0b6714521a44d6fd78c94c727b6dbf931a72125bafe203c19c6e6daf06a0d146a8cdef50d9a1691da880f615df692515ad6289729e5ef39080d5680f6bc85a4d6e723cdfb24d874c98b1338aa62bd77dbe9e5f52182fb5af1bf496cb1be7137e19d6eb69eabc07bf4cebc61895cefc953739b1ddd33df24fa1c4a7f92d5c99d7f7dadcea5ba6eed253997bfe03c3403dd50b49585198357aeaf7c03eff92dfaabdd59663392bb2bf8ed6cf61d16eef83bf1764e6bfbe79e1e33bd4b535ac5d90a9364ea2185a0566954b6fd37e332bac66b2b57aeca12ee870d48c94ef93e13e8a0dd0f676b965be2674393cb0a4e8639355e569acaa4df382ff790c50f375bac5cf1385ac15cbaa67b4b26df27c29be50634ef79547358b264fbd50634e08603a2f8537bc4eea9783763acb19ed864dbef5b96d8df7a86b1d26c8eabcce95df7da1f5df1999ddf89)))))
(br 132
(pk 8 37 0x9d221caaf33aed759c466732502cdf93e25197dae44ec5609540797814b324407bb58255db97151b6eb192f68bbe5560a10d0677da41ec2a86ffbc65a946eccd4b6a8f2bb51139d6273aae319c1e4c3120c5ec1259c454f4ceb3464dadad4571872571b4b519aab69cbf0fa87d8523733ad6b159a9f4d947ae42d4a77ef50f5067534d3f2da5895d88301e7357cdb8f2b99dc49d43b278734a83155f64d3aa6eafbd3a21bee1d82f9ec0ac16b696683698f33a65d62a93eecffe70d6383a978689c07858761d)
(br 92
(pk 7 27 0x107f701d9b2ac9e77ebb19d1bbec376b048439c64d7a38300f4a9737cfbe0bbe67aec85861c8cd95ac3fb1a87bf8ef8abacff5caed6e55946d785a29cc276083b3ab98a2b90e50e57c9d2d4ab769df8d77ccf6bc4d8511efbcfa86730e5da4f3a80fb9f754a8b6c6a8a2594a327956afa8675414d43975605d5d3bd14be97ee7bbff1)
(br 108
(pk 8 31 0x5b92b97c96aeb9ea98a8958e6f8b72f478a96555649b650b58534bef344e6da3d5c264536c9454b5e6737d7913b4492ddf0b5ef02915d6fbf3bbaf91931e9debf73ddf68a109a460c390bf639146863e7cb3364b66cd298149586bb7547dd55f6455bbaa16a6effaedd62a9acd3095548ac2b966a219bf12db82f952eb5db0a676399fce67cce4a229799d02b3b3595cb39725c26bc862e795c3989c198466d22471ef89b3695e44e0be7b39f3a53db027b694dff2b5852b9ac34aa870428dcc160aeaac28727327da50f6e7e60bef197e1a2cac6cfbaccea0ca9e71b47c746ecce66a1c664faec3c915f721c1884dea73165f7552ca56537229ab5c81744cefb0fa5f99ddb48af2ef87b3984f6a66d9f4ac1e1890bac164527cce9593529b8a97ed2672fed)
(br 104
(pk 8 29 0x618f494d2db30b44bf35a0cae87278da03d22364c2af93d8567d0e2adf210e4e601c122a57c31bfdad681db9fb58ff720f1b52b996d566909cc9ad940bbab2584d5d279c472ffdcb2abe41e83eefa86cd61407a5157bd221d81d9933bd4e6bb6b6a4407bbe133bfb6f792c84960c2ba79293a7b213bd0613338d1e33dd31754d7933bf31c0757ce642f7a44396df389ec98591e2f1443c80e052792965614390d7580a4b8658dac8454c9ab9a37b20f73ad682d43ed5533a64c8426778bc2a5045e32addad30abaf797e7786b98d3a86754faeb259da1aea8ca2f2175ae5a48dd3539a72ff97d4fa41d9a5f9de131db9e3b5053106b7dff50ceaeadcf0edd7763fc5f06d79df195dbce0b45)
(pk 9 38 0x1064a2766bbaf5619de750b49e56be4cd6919506da9bf73d225958a16bb55f1df92d1640ac535adddf2fdda88646e4f2ffb52db4ed9e99d03b3aa579df85a9102a1dbebb73cb280f6da3df25fd225573da59e51e169dfb6577d5f3d7587a55138d37d693d95d0eeb0ded1b6bfb4a6eed7de4c2d0dc133bce26f5f66daf1d554d5b9e28baaf5179ce327baed62b7bf8ea2f06a0df633f82833fdea3b2b2b128ccbfeeeaec9f439b376e4cce8585a8ab2665dacd75633339b64ad6d7bc39574afa0efe2a20d87933b506322ad9583a727a46ecd0ad5b64d3c7665ac28cc2d3b49e3d0b7a99dcb155a5daaf8459b97f3092b24d83d10d310e4ab5c6c10b4efc35a5ada0bed1352f501e7ab667444a1dd657399068f4dc7a4576bba1d9916e4f38bb59f4dcea188cad119609dfb65d185af50e4ab19a6376c299f9d8e6790906c9333a74e5dcae0be4faa642d78cc0773d86d24a1a0f66ed1b3407756b1338a946eb04adc9ed21a272d8ce4b212786b49ac4e970b77c29b2c42cdac6efc9bb4bec8a7331d9b66908680e97e733ac29ea4a2fc3c150d0e66b46557599a3dc3629be4a6716d614d1b34df3d506cdd150c55a4cefbdb5e455256d4ce5fda12a5db2c3094aec9f6a0d5424df27373c9f0d36daf64caca2193dad27d967f95c5b834506f9cd9b2ac1b4a5c97260386b0efe3b13))))))
(br 119
(br 111
(pk 0 0 0x0)
(br 97
(pk 9 38 0x11e7786ac506fb4b80f0b464ec86283e4b67972d50ccef57597e097d869bf01e324f8749d07a6f30874aba3278e23d25d15ed7dfda8b6a14dd9b9d01e912a9147eb8c9ec2bac0a73658de1a4539954cb043ae8e3e6bc329738aab5113b6ca1f47e8af756d24f58a1cdfa6f934c468ce6f1a4603c78b24f5c6b94c4f175afec9c976476674cf08397e053780f693363d83cce9463f63a870742d48e8c55075a300783a475a63c8dcac9f999d63a870485a455fe48726793a4f19ed908afe8c8a675df6150e989099e4f5fc4c2577da596989df85a569094e87e4c0799d4faff9fe4fadb2b47795ac9869eaf47dd7f73e0c125386b049266eed959e52bc6562bacaedabbecfa25f6913fdb5173a50c3b45f0465748db53a95a2564db548b49e9536e6746687d197f765926086e7571952da95ce6f789c1d26c348ade08ff6bd7bdd6575bc192bc6d18231d9b1872aa73d1435e61e9bda4e681f249a2f99d19b7d6769b9094e8713bee450d764c837c8e2caf737a343c1d3cd8a5729cbfbdec9360f7a733a4dbba7795c2d33dbccd38c39146f62a1edc1ea9cdf26d7a7f92c1ca25f7da1e6fa6f3ebde6f0746f8737733a965c3d050f31644e779eb26f1ae41d7a9be8744be588b2897c4ede1a65f6d43d60beeb8c39075e3438c9bbcbc92b)
(pk 9 47 0x4efb758bdb533cdeefb264f43c821df64ef074261a150d478bd626f228e337effbd5d6989523d33daf3984f9de8f54c8dd620dd5785af7b04de5f9ab7dbba3153a6f60979d4a9d92d9dbac6adf66f2764d0e274aa598da8b2e34e3f7fc12d195d22adc944e59a7a45af0dc4859a29d4a4be56d3a727916d4a632b3b44353b06e87145cb58567977c9f3dc0baaf4c4e24a4f059bd9a9bafe1a4b068ecefcea0eb46270669815a45bb6a05c9b1b99d3770fa81f02e9f5d51fa7287cd333cb6eb53b2b90bd557825622a9238a4928cae4ec9bcb7932790e59b756abcf74faf533d2e13c7a6f2f13bbe1e9a9a4944c3b19cdfa3cb1be79b129115075a49e33f9e87cd31fa25f29caed781d7650fbab2b96a9f5faf792d139367fb364e93d2e32c4c3da3193897cefc2d62521bab66c599bddefd26cff16c16f50744c3b02d2bbd4767f9c5df6250f79b46151e9e6c4add2bc5efd0468782a551aff952df583632d3a1c1448ecd33a450f27484b67faffd93bd6e87156f054b64256a1c164f799be076bd878f4343a778d51cfef93e42ee8697d3cd8a5dc969f329c9d25b0429e2514552b50fa3973946611dd05dfec82d7904b68a0e7cc078d55b954b54514ee0b66a44299ca2f60ae4667a2e53eec96762cb43e24261dbf49b07410a462a5ab9936c1c4bb20b0edff77e5cff68f6e0d2466a1e79b3d12fa440758c65241d0f524de356e49334d0e272aa52b)))
(br 96
(pk 0 0 0x0)
(br 179
(pk 0 0 0x0)
(br 111
(pk 9 32 0x4c45ea99e8377c4cded45f3bcae1fbece6326b7696c571dd32d12d4d35eb26169b201f05f26d88c767144be60f3d72efb4a9daba674f7964f1557a7fa218235d99d60e16cba522a1c325531c6f3093807c96897c9ad79a5df73caedabb2897c1d2d914079bcc3b6674a3439acce6d876714e4b322353b68cff1928cad5d96cce7daba7b0e5cf47939ce277d86bb32e369f6db3ec363c1b91bbd469c9e327b0579efd7633e2cfd9551eae9bcf61cb9e4e279bf15cf623a4d2ccfccc1db623676dae2543208720eae31b42717898cee7afed1bee6128ea64b0d973d13df639a481ed4510cd48719909a6e34e3fc6837615eabb63a506998abe2421551fa305ec7074f6e7456f54b8248f1db9d62e7f641b914ef7c42636a572a9ee95e3029b71e9f5d577da48a7bed33417ddf228fc0ad26f575ce7b178db26bb5a7043b5fdef1644e2f674899b349f36d876c17c55f4d77dacb1d0f2ed36dedcee7a3c5e94f72d4e0b)
(br 107
(pk 8 29 0x34e0b9ddaecae52260bb39305ad1bee8783a897ddf625ff0bc572618bc6ead22bb2d4a93383b074e6efb9e5aa6ebfa25f5ebec5435852a50e2ab3cb9cafd154d6b72dc7a6b075377b61431669fe327ea87b9305f12d399e46ec28624f83a6b33a1c7fb98ecc98c8627f89f3c1891b6d6277edd07f9c85763692d68cf613f120eb4613d85774a241bb35225ae24ea5b0ec1d58bb5f10aba3ef80fdb1bf2c330f7fc4558a1ec98c96cde973eefb276893c51fcf066d8bd0f09b266387618ef66784d0f190772c079a9739bddace228d18ec2a749)
(br 101
(br 79
(pk 0 0 0x0)
(br 115
(br 177
(pk 6 31 0x57db65ab0592665afe6ff90bb34d43b31c7e90d9d87935a4454cee784d9b029ed8a66f652ed19060eb4677b48a9d4cf7f)
(br 132
(pk 8 28 0x12e32f6b928c9e91a0fbab1fa86db36c9413934a6c6e6caaf0e5314fa42ed669a2831fac64ac28a2675e3668ccd4bb4ae6fc0f4c96d54d35ced9cdd58da23d9b1b45572aa2f1049d389ac5e94676aa4e94ddb93154d339a790895ea2b38f387b37c63258e47cad768ceb6c1e1f496afe2f7a87ad795cc90b9c6d8ac191bae46d4faf52fd9ab727093615ad09d5ff2632c9353b6ca3f0fac2ae5af19b35dadb2374faf573a5491dac5cf)
(pk 9 35 0x3d92a6aa4d43628a84a27d1a621331cce7b208243eb9d67c752f0e58a05156fa441ab4d5ef368f028fdf12ad43489ac5419fcecd9ed071e32911eda294b941978953bb1c55be570e5dffb8a2ee9a2db4798e2f0d14a2a4d47fc4cf3465e7360ec53d4895ebe255ba3da26d8c86f8ca6fd792cd5fb766d28e72541e8e3c39198da57fbb5a6388ddcc83f34ce9ce053d8bc4a2578d9f48bda4beb8cf15881455671f9345464f468c94f466e73581704ce9cc730ec4ccf4c439bf88f1784eff33af53a8fccf3d8f60c395758a8a1289dce2b15c98bcce9f40766d8ad2f52b4b6db897c23cebf13d41966cd9de5fae40a6b1584dea1c4f40a13738aefe452b87a64e6efa25f05f1f1f0e8ef488daee8792acd6c531c44849b5ac1ed122a57398d198ef6c52b9ac0aaa1344be41e675ce83a1360d14fb81727da3d80ebb55d157f128bc7b0fae5f7dfa579516b2da73c55d28cd48ca4f1548b145e4a7ad942602b343a2733aafe8d12fcb9092e2a75479344e13a0c2bb5e4ec557caaa9a299d7fc863e1789c7aa0b36833d909de9139a3e8f229e9968744517b97ccb4ad28cce8daa1b071f9acbf0299da4549a8f44bfda33878552cda76c6566b055f3dbb433edd7f35a5ddab1b3691a3ec9862dab9ec52fda309954c71de564e7dfd9262768f6896cac285affae426f550c1d33da5ecdf1fa25f4a674840ad7c9)))
(pk 8 33 0xd1aed625b64c474591e9ac540a97076ef98ebd3d912f98ecd876d195cf695e08677a9db125e915d96a36a7bed97154073c59d815536fa2cdb9a3af73d1cea407512fa3b1277b46f884c3b4b8a939da18955599391b924d2bccebc67cd10c310432ad5f76572bf84cd7ce0ecc777cb37a88e7f97ae496c28626a5767148cc8b66b2d3ae34d522ae81512f8cbbe0e95b4540e9c5df155b9bf73b46c48cc3d2e34b9ccdf8a1f0ed71e083745f4d4ef0e5da0eaba053d0f5d91902a25f15c9b38db2a67ccbf35af47e0bed791ba9db14ae8350dad6fb9a90cd999ee7fc4ce8626744be3beb8c299b325a67872c5f8a25fe707432db26cd964c761313d06c70f5dabd41bda5)))
(br 95
(pk 6 37 0x18a3595d2e3b76f1529bd39f9a219bc7e8ee086b74880f05f38bbf893a9486cecd33fd6287c187d0e4a96b572d20ea6e2b49)
(br 99
(pk 8 38 0xff87b04b313b267695d6e7b5e8bcd6c57fd9343cba6e136766396e6f3995cddcfcd21b2687956d1869f357c0d30b46d24edf44333a6b2cdda873de4b47b6a03afe194d65760e4b496eabe2565a76893f323732d486a187205ca347cff68c1d8d38ada407969cfcc3403ed6d40f82fa7d2bb6a7b11259b14649e46ec2a6ef547b1cef074d10c5b5696fa7b764cf7a9bdcf5d9f9bde4e13f893bdf15c97f2ccada244491b82bca302e0e89c278f0d6f9ced184cf60e969dadab8cdf4dccea1e897c03c9fd94af20e73f15da2a8d259bd0f2e954e051504633)
(br 97
(pk 9 37 0x1550f1894b4bb9aec10cd48cb3b35bb56e5bb1254b360e91b8a267b7d615dd26c6407359d44e7367e1c267c5a3099de5e426779cd895533c1d44be68efe3226eff7e99e5cce9ed8a68d936276c0e89da32fd12fc3a50653762512f8b27b2692d8320e7e64f489a30758927911bbe3295cef69076d19de9719074adbf96d2bc67194b9beb6aee9dfa1e4e1f572086aa5baba7b8f8551dc78cd2aed9d8cd8ed8913a6b4899ceb7f6893773f35d8ca51a3e4547c3b14390282cbecac664f099d48ad45a253eb7d50d12fb3b6244e13a1eaa91614698ccff2da5dbea6e56b9e8f9e24d4a87066ea458f5db4b1468aac20a31964c1d0edcc9fb225229ecaa676286f69d933c5be242d47baa1899e5696df70ed372fee69f512fbbe0ea3e675d950d227782ddb9351fa3da94c21661c0a0922ed8db7bd82cd03c159964dcd2bcb53bc039f1db2d3b4491b87d35656d20e086a4c0bb3cbbaa76f5398c95d219debf95aaa15f6e3db52435fd82612fd37197b2dcaccb9071f1cc0795fb20ed6e6f2db6d62d2cfbe28f609d417c6fb1e9abeeb8c3ea44510e483c99f77b5512dff55e9115bee16b6cb60ea1ec9877d90aee67783a132db6d062c8ca8a4e051f6455b82196cd6b8dcb76d4ed10da2465028c9c41d37bb27652b3b5ca5da7142b12d30bec1d6255f8f48b3b62b493c69ea9c274f6dbec914393fcf9b46fbb4adc68cc22cf6cea417def53b0edd584cf7e6cc513fc612ca432baaf55352169cc3bf0f2da84cab35aab497efb0ee3eb8d430ca03eecedf88722a82f8ace26b7dafe65854dd2897140aaf86147c65291576271ac7)
(pk 9 45 0x6754cf613bb24f2dcae5e599f9b04b4e613be594dd9a95cea578abb40a1a25dc566cfc6e7aece69f7abaa8fa6ecd60bb401e59b3ea9baa3548abb72d39a7df7e6ac1b9b25b145222a0547cef0f6554a45764ac961cd1f769556e36bbcb348bb29e8f83db19e347e6f8cd37d6ec50d97250eac46609cd4b351dcde9b92c7e67478a817120e876b108a2a733c40a7b2ccce01f144ce8be0ddadb0cf628bc6d4dc54ae75db129392d4ecc2b101c0a1d869ecb8ac4cd311f2d84d5f33c2d7aaec8aeff8a9cc489c94c99289df65f83a1dfc47e9baec0a8f0bfa57a9583acd64d1e04b06a73d7c576050776c6608dfb2e877fce261d1962737e9364f27cef23adcd6674d917bb4946560ec568db712f839de5d90eda35dae562b7769acd183af55e99d67de34c5a2678bd12fa5194393a95c3cec98ac113a7b969e22ac4ca334cb6af9140a8faecd49a3f88fd1ec7395af69)))))))))))))
(br 157
(br 116
(pk 9 36 0x565fdff3bd0bb0a572a99e4f5ebb44e9552641c4e6fbb2b232bf434d10d01eafa3e274dc5238dd993c0bcb9b66f1f952575fd9f4dde52fc48155da77364aa2943c5eed3d9da0ea6e9442665c7e0934d839c5a4ac399fe679775e96aecbac852ed64d3074ef5d95f39f9a3c664f348acbf955df0adce2760a2a534af486293599f2646e7e6c2a3c9aff8cd5793cf70c53ee58555fdd93dc5e2760bb5578a53902e8f2d47e671ee94316149f96aebf53743a7d27deabb63b7def059d548c8a4f89c4f4b92eef8c93c0abf97e5dd0f93ee5a7bed9d4bf5cf0d6b29be4cce32bfe9f40789d3d8a9afeb74382ddd379d3911b6c44bd46759fed4a7936145203cb54fae75da163929de3664c34bf3889c8aabd2e9193e989cc6d01ff24bbb2712116d6dbf51dd856b4c70c5da551767891e1c56c6eb90c5432d4e202908d2ccaa52029f904fb7591d7a95372b8c4dd83a63a9cd63bf0e454bb9c64cf7e95a214f257664e89cff90bbcb32b8daec9540594add7f759ca599bd729cbb2271fa1d165690b5a4ac7488db0596f911)
(br 96
(br 119
(pk 7 33 0x3baceef49eeb4a598a4b6db27c82710597a0b2d9083ade67574ec8d3b366ccb52a4529184f54ac4657589c24cb54f7ed128be81f7bc076bd0e7115b24ccf4a423683a0b54c0b43c6d5e92a3ba4469cd9bbe291aa45074857632b788265f21075235e8da4543d5c4f90427b626c6d278ca0b6db3951bf49d69b99ebd2ba1da46b388daa9b4958f)
(pk 9 34 0x1311642daec12395df64a5521e23ad1a2e5b2cdcec495a13cad77cbf4dd2966d787195dadbbb6599c85d90cabfbefc8a052782bccbeae99cf9868bb9c4950e0e93cd6c48d641273b19add6b91b56256966876d527816ecbb77d89765372ee077d9135b3124f84c9e8a5634dcb6d08e64f2d993d82b8796ddf4c4b54e5ff213fc5b1939a461377cd6b127b46c2af5310b4b54e4fffb6a208cf6eac35225fd9ca30b2a4b272c49adb568afe32b5e272296c6593641074599050f76d72a76576b66fc6a9591dce5190f68cdf9f998eed696889c0bb6a36bfe0e91dbeaf5ce1328d43359d4a442c33d6db684f6de1142cf982589439ac52f4e22aaa6e32bb2912ccaf1e33f0ec10d082db424f3386854fca41215fc4dad5d8790ec329e56d2598ea053f2a208fd9d91d547aac6bd73dbe8fd7f2ad2eb4a9bb9caf16b70fc52057a96c645ed7d7f3d9d4baa912fde50299e0993de52dbed7f3f0b67cde012d445279ac042f4866a1768f7c9f6e4589bd44e3f144d586c380e9651f45be26395b53b876678bfa3e269eea89cf98b50749eb72d8cb360256eca50755e858d257c49e131589734b373cae6acbf58da20967dd62fcc71d6ead8eb97cf173d6e6baf97e41ee74efd9a9dcded133815ef77db36a28785a09e7d224c576f7b46cf99cd5addce4b7d9bc9ee77f1399f371b))
(br 119
(br 109
(pk 9 34 0xedce9b907a4333a565df6794892cce36a1dff14b4bd4e6bf82a849a7ba464a7a9df96d2fd479d3e25ad5c60b20866bb27135b6c35892a6f77dfada8a496456593d6c4c2ee2d3fce6bb7395a77e25c7ccebf59e4838541d9364b05f2bb5effbee451527fd95a12f67ca7123c4ffb2756ecda1d04beb6a8efa52a8298b356da9356ed12e5aad4782c4e2aa28ce54f7438e31aa6b589de774963b977eb2c048b05af21dabe4519e97759ac168f65add7f47457a1c19f6452f2b386a2e139c5cb4d33bc9ddf7149ac76cb5bb9e956c4f6592a2e2a77e415e9deef93aa4d537e89e6b04bbefd3bc16b6871554373a2c7c4d2321d3e88e8da5a9ddc29baaa7627239f30468864b2fa3f1c60be5699cbbbd4b6cb2742b49b7fcdfb3582f502e9158c4e454c4aab35da3e5b3dd172528d3c732a92c6d4fa3c660cf4b19a3eefbeee5a4a2943c58d9bfeef9deb63544f12df1d90d43809175e89c262462f1f2fd357da519b7cde48dd84da511d439162d8e8d3a46424b29db61d)
(pk 8 40 0x2bec1d9f0489cab0175b365739e5dcebdeffaa6b1399d4823ca1a026f2b68dfc657d8a473e8d545e2ac147d1e48bd50f00768c8dfd719eeeccd5b0a2f73d1f1485914137e747c6f462a9eec805e568b5e879bc43ca8bce31ec297ec50bfad71a3e7965dff1f8b24f2bbb39642988859e8b9a30ec3667a5c7eff8564f6d99e8bb261da7cde77871024579466569acdee70ed9325f523ec9a113122b117ed9820b1347cf743c6528dd68bbb2bb0b115a1f4e4ce36eda2ea99fecf48868ca98bad6e6f43b35df42345cf4fbbad941b9ab2ad0b96c2d3aa467793c80ebb58def669bd3755e27488eca75a2945228cb8fc9f89))
(br 129
(br 110
(pk 7 41 0x3946d7c44bfb16ed57baa7b022eb66b3f5f6292da3ce09c7ddad76ca3d37a1df16da3cf71387f8096ccb51dca933aced39695fc9f3669f47fd939a1c1dbb51f539bd16b9628f456abdb2bdeea96a16a468780edb0a7e203d374a4521)
(br 161
(pk 9 39 0x34d645cd6d935666d0e6b0edd6336678f809a6d19efc96abafb4fac29df9ed839546afee9b4adc7ef2b7cde22e5b45a1d76ff955dabd19abff5a444e36e8dde9a9c5faec8b735f65ac97afb47cea4926daac48232b5eb75b3a706e4e8a5da02336b772d5b35a5d63011944353b1d9ece6d18d15e5171a3f06dfdad2b68d38d56fa9bb359f013dc4e6f769ace633afe023b20f5ba9cbfa2f0eb91304d0f28c12eb5cb4809cdea4b27a1c7eb17fc641655603862bf969dbebaae5afb37a3e290a67b2599b488d1a706ef28c8ecafedf132fd2327e2e7a9bc9c4e4ff3e70e3f0d3d8cbf4e3161d1101edb3ac758b21a6b02331eb49cd4eccf1f97ec749a03c1dbb7bc69d5d356eab14bb0d62bad5f3238d226f0343b5b16d5f5eb6a3f359bd10ccb4cf39ddbaa7b338323b0e9078e33565f8885d889b2c984da348a9d2c6f8c80ef543bad8a91138fcbf64c3f62ad8e335603d729ef286d139652db5e0eaba9151d25a933799e5f9de1368d7a3fdb09e5c60ecfaecbf1b25fbcaae83ad2b7eb62301edf4f6eab14f5323d6da9d2f169b84e13f11de2db262f5cf64c53ea6bbb51d3a76236962adc97f120f7bdfa1899d7d99e4f8ca1ebf83b326bfabe5f8fd37917e9a6ee92d5d33d7bb6679149c482168cdaebfb6d8ebde0be87ce9dfaff9a61892de37d9dfb4a2c3a8b83b68cdf13378550233fcb6970d75954e25f8cddff527933d8eadc13f12be092fcff35bac7e5537d6eedd19078628b8bfbbacecbb9e2b71f9562ce22643cff0e9764b6f112b)
(br 126
(pk 8 36 0x9c7a3f66cce595dd5eb45da57e45ae1ce77b46a7651f5937d45b47ab725a4f6da8e93c92d8ebf5ff68862d705674ed19ecefd3b8755f776447567e1efe7bb0a8f8a4de0759b1e489b3c9a6276a3c1d7d99e7b68beebf89835f1769cd9f0fd1ecf9fe735e93c275f359430ad7602bdc1ccb4ada08d17cefdcbe7cc651c63f399eff6599bcf6f7b3483cceb1824cf7587fcaebe0b67cde87199ccafe8c83c9e5ceb5aefbaa5f92f0f7befe2711)
(pk 9 45 0x1ff0962a4467e20cfe3b674e94d10d9d8fc6fc7e32eb2f27c8521a5c2f0b01e8b7e8dfa5cb6022c6afbadb554c7eb745016fb118d3b9e4b49ae7058a4ae1f7711f95c66e78b42d69adb63ee6cf6a7d2199d0b89afe114b66ff59ac7e220595bb2b9083a11fbbef54792e1a7313b1a7259bdb2b6a7fbf4f66cbba8f0113aa642195e869debb2fae5a8f3e6b91fa5c3a22b8de32ab6c7a09e1d21fb96da28b8350ec542e7313b6159b2a9079ee77e8bbbecdee8d53395622f5f0edcf66bca7333b65ce3f0345b57972fb9d2ee713e6674d6091fb9d0e77e7b34dff19bbedf67c83dad7956e0bd163d8a2899db61162cdf0d43a3d9b11e8afb9a7531eb24c71951145ceb76d9ac7e45c768525f8f83b5fdf713bb2556b572354e568bec8202af83a324582c1d3b24106e4e996b5141f6d4ef42e4d3577f73a553950e3548b3274eb947bf46b9ce63f111301e01e4f1fbc68babec5016d86883b34aa0e96c71bbe0dcbe956cf2fd3bcce0f60b3fce3163234446a8237393cd63f6d89a629737959d477fcacd9e50290bad9b3bf1b5b551d2a2b9755e373adc966bfb93a753dd8a035ac12e79defb26af583ca91128f5b95d498177dc22cd04603d7297afaa99d3d9bfe291b26cf27969))))
(br 147
(br 161
(pk 8 32 0x4fb4aedcdd54580b149e0e814d53db3899c070accefb8b145e537b125ffc4f2be298a2d377658ac7076c48cb9dbe934ce73cbbcacb34c4e8b17a275fcce7377b2632bb0750e6b4ba6e87b9c2af3bcad2d7609ecf9aff6e56df63a03ca1bbe6fb9dff3992cc733b5d6e4f876133bbbc6ee9bf4dd9339d9331d893bba6e7fb5960edf4b539876698a9ac08566b45b6c649ff74b84ffbb3de52fcc493cbf57cceb7459893cbb5194d5adcb26993456fe278760ef64afadccf795f7e79ed5c2afe2e77652ecb3a96b4df3f36fa7fb07399ec3980e25968783a7b6b5718da1bec4b4add0ffb9ecdeecfe37ae785eadf6f48769bb1ba9316573d6e03c5143d5f552b156fed191)
(br 126
(pk 7 31 0x6289dae7304fd966bb401e18e29943c0b9f373dd51fb499c5e6f9b7ce028f43e246b6287571b5a411ec3b3bcdf64d62d18cf33c396d6e2f76b4abe563e62b1789d8a7b1a6ff22f4e6ad3e9ee8f8ab0a8f0b0164f17b173e8b0173bd3b1d37e7b8175eaba9f5a3358fd5f1547ddad203cd950d1ed7639ae8f13)
(br 146
(pk 9 38 0x9a2773b6c156f28fa7754d8547a137c044e33e73dd9b1451179ac123556ebd7dd54d49ee7b01bcb24c5b5ef73af2a86871390ee7a933dc7eff9ec549a0b6153547b24cbe8626a40a02f79b2e744ea181791b650a9c53a920f443195bea9360f48dd337c7eced4302e2af29feb72caa99344ed94cfd94fe25ad20b043b32d0edb05a8603cae2f3bcb690d8a1d5c66db5c9ebb37c5e5b2595cef7384233b6cb54c566c8897567faf5ae5725b9d767785edf02efbd7c83c4e217158765935f6d737c4ea19df907a4325b48533dc214d50ba1cef2bfddb2e5f1f9d49d62e689f89f88c167c050bf9aaf195ad43e4b496e983a8f7950e6cdac82d53388160eb3b2dce272d8fb83a42573e67368b3eaf92c04d64d1fbf49eff795eaa9a1c87e725adf0a99c5e5567d530da2fc574c4e38cf76b2354d5add1e0b38b2cd64d5896dfae79739d8a6fde32cce6f5012b9df8876c4e3bf4f98a2733ce0aa60b27d150f8913)
(pk 9 37 0x10952354d94e5eacedfad18bcff268adae9737c4e159dddea15ed9d492d0f96673739ee0b37c6fb6cbd3badca1adc4f8ae7af2f2a5cc91e2f68daede6b3b3226db46b75d9c4df1de1db464fa456e6ff3b5af7885cec56b92331f12bfbde21715c603d826263e59b5a3fcbd219d4df3a92dcdf179915e2c2f977b1f86dab8cbe2752d6d6cac1e9dd352df698e757bd8e8fd43178db45b9c07ed05f0ed83c0bafec74c73abde3f50d6e8416e7a286ab9cd36096a0b216da2daec55d8c80f020b25763f648789e1da2db5615cf14b36bf909f3269ac7eb700f3907a578219edbef577c6b5bb164416a9a3c7cc7e2b13b15aec11645e6bdb2465c638bc56271f1453dce291af2f5739edbe9143c1618b9e973267134f66da3c9ad11fbd63e41ef18b2c557d8eadd7a77e42e77566fd3e9ac9fd9cb5574d0e10ffd3899c3bf898e0d7fbb602674f457a5de337aecd704363aae9ad5343bca02970ef3d9f30efed16875daa6788ad2fb6daa6bb78d6ce625f602cb458ada4f6750942fe6eacf74772a43de242678a465fafe0ebcab13a99df131277977486c1e0af74c6558cb2b3b60e0e84cf15eaed624f8098e54a5c87677f37953dcb55c872fde5074c75fccfa35b847e2da35d9376d2e752d8fc1d5e9f6bd3ab34ce714be5ba71e7c57f3a8c82c1d659bd0f9111e42b72783b96c482f95a595cf28ddf5d99c9fec95))))
(br 125
(br 159
(pk 7 32 0x76c99be7c46fa2d7ac7485475a890782bc29b5d4be0dc0b95b4f7e77eaa67629cf051736cd65bc493ebb7646f8e7895c6989f32acb52db36f780eeaa460b5dbb23237d8e3fc3ad1bad17bf982bf825232cdd68b876ec9be0e8ced4078697f75a3db63337)
(br 103
(pk 9 46 0x739661acd375876fb0b4c74acb2295ca9588b373cddd9c9b7c660e8cebfbb291624c1c4eeb6599ec9345da522d77c5da13134ec66b0b5931dbd41d4adf37ad8ef4dcdf1b7374ebb5926d12f78a29dc29a2ed7365a2638766dfc4d17e9b2a18a4ef48bee0ebe2da9d65abeed148b076b2ee272b83bfb7bcdeef92d282eec22c3d96bb378d97689d1dc35aed14c4d991d4348cfbfd907944807cbea4341f48baadf4acbfeecda5cf2fcb2b2ddf37a52cc96db0825b2bb6b5f76bd4ad2cc8e6f37e0be0527a1eef9f7b64f2086f7b3483d8eb9eeaa44ced2d125cdc2621af8c3dfe4db3caa641cb51993e699bf48daed287149cc160391db6bb1d95b05435b51aaed2ee2723dca2f8230ed10c0737b1d25b44bfc3815d64fbb21f6da66eee85dcfa572c958e6782e5be6b37a1c4ed13abd40aeb2ee339b86c9ce1ebfb05ef4dd2319bacb6158763a5f90ecd2dbac66d66f73df125a52a91420e572eec855d3fc0c4e6576f127b059b7d964a5fa45b6455fccfbb63a5ddea4e89c96698cdd6568b1a1d66574c4942a1a4e93cbf58eb9ec2b45b543bac5991d9b6d40a1aeb679199bdaeecb54cf9bbaa6727866b6acd8689d21b9e03bf4cf02cdc9e6c9beed6c843b778ad250cf38afefb2295adf378a86c3c9d57484d9baa333abfe7b0e859dfc524a2fefd9b99ed24565bb4950e296fb1d213bf3789888524a5d8da5490e24eb5899d3bb34cb4ceb3b2b4345277b1d37ed65f16b50ecf277e33074ae4f905df3d8dfd20b689bc85ce26ec8ce0e9de1682dff2d5af199ecae9880f68b4b9dd90d755fa8737aec53378b)
(br 95
(pk 6 21 0x6ca3e2d76117b626779be8bb3d4325869f69ef7b5a0387632f8b2c8b0ebb20a84dd9398766bd20b3a725a44f61a4f11)
(br 91
(pk 9 45 0x7c57f65a6e26e7122b7da376a1d7f62b2dff5d90799d67977dd57e8c832afe22757a320f0a6f7b11a9363aeab5ccf22bfec543f39637386baacb33d76c504914543ab63327c0c89d7c8afd50d0e91a725499c9429db23b7bdad63a34e4b2fd96ff96a25bb17f294df9d8e1fa226522d2cb2db9f6c07a2e2edbe9b9041d15a71134a6abcf6c53993e2c6df32db34c6603d23d91b545c9f2da52a822de92d14b7d82aff68d38372fdcea44f6d2051f163a2e5b2afb7bc96271be0ea2e6422954768b99d6792ee8eeed14a86eb7ebd4cf27dc5376dc3c5da2b517f3486cf25658e99c340a675854eed25dcb2bbe754c57f3bf28cd3438a5633bdb67773dfb3eff98e9bbf4963327d177672619f463ab3e114af1c64f9cd22f880f074540777ccf1989d1732a5f45f63affbab18efbbe20eaf24701e8b89eec965957af50b035299db63233bec9f6d8ca0bff16b9)
(br 97
(pk 8 30 0x32d37257d8879c537bb0d2374775fcea6726c8a679771d99d3fcbb5fdf6710d0c1dafecad0d4ab65eb2c95da528b837b5ada2cdf12b1235ae453bd8a5706a3d96ecb1726388cc1d252d39ab7bcd4a2c96ed2289dd965b15af32076d66fb26ecbded73889cb68b0117d93ea96f8685b45cc7649807c35d622d6c56b9bdef4a4547dd8d68f6096c1d1ac4d71b2cd36b9decf5386f4a3e2c484cdf8257f31d29cc4572e749a456bb3b3aa44340a8b47c386f478a5a57b37659bf7c5171393ed783b1996a5dcdefd3d85a87837ed6fd325dd8eefaf5ff7c41d13954299151733def4e49f4388b1d2580f0b)
(pk 9 35 0x1ff3bccf1cd9b193886dd91bbf469d8ebde4b338274abbd19d4668f6d83b59b375e5cafd0d02ad954e63263b1d379c51e0e8bb4a3b26fb6ae99da4ff25bbe7b1c5161a36249d57d16bca1c52f783a6adb55482adf459c5a314a86e789cae7364fec116f25b159267db1d43ec548a3bb9e5f9bce2d7765186a534cdfa3d4e45f889bad93ed19466fc82f564c960eb5c839772289d8ab10d17f3efb25f40b8535eb0715339dfa7d479df258ccd6b638c9d6f83763af89ca779bd0e4dd9aed43834e2649b1c6f8b1d6bd9d95cd593e41ce53bda227259bc7634e45074cf1116f6c6fa3db716b9130b33a8cafe29bb2ecd6da92c662e46e7b764c7104765191418e6589b1898260e87609191c618a3bb44eaced1e5aac74cf259ee6f7dbfe1137cfd6d954c77fd62716b488d6ffe4c0cd4d7f7ee4fb28ba9d7396459ad1e297d9bc710d6fb9b8a875926b177ceee289774c4e66f328b93e75e2522bb7c414b2cc7bb0c8a94eb9366673d9cabd1397f658ecdeefa1c37b1fb483df1259144d177549f33c1d110b))))))
(br 170
(pk 0 0 0x0)
(br 107
(pk 8 29 0x66d8cf73abd4cebd139cd826c8965bcb3d853438a93e3ed7f60e2bf77752eeb76bfe3f2feffa622a357a8f1315be71b4ce41e5dc4e7b0f6457d9b21d9947cb651bca8be593e20bf52e1596cd90d7aa1d2e65391b5ff5bb9d9e268783f5551d6a2355d52d41bce5f52bcf63699d3668f794bf5e45c91d3eaedcefb1aacd3dca5a33720f4899c8bf11763233bf97e7b47cfb4fa2a7525a77a72a59b2fcf6c2e593e5dd8e358acf632bb25b9c45676055ba3d168725bbefb48c6d3ab3c8e1d)
(br 123
(br 97
(pk 9 43 0x19e4f4881517daf048c9acb6bfbca6764cf666c27dfc1d57d637de6ea1b7d6913ca70ed1f64c1d678c8e2f6f197704d2c29d561e457946bd42933d1c00fa35526c8e09154d6bbf8a07c1d05f366565cf43c350fbf571b4b260fdf15b43db295d2e4f93677a3ecf89b9f868ca9d6ed2ec83a7dd9b28c5147c12ed3bc26ec83af88fb3529737e28b07a77d1a9d85348825a253126d71b0a67a21b459f2fdd909b26b77fa1fbd1d807cd5bcaf503b27e7d7a95af2b12797e28be98bb41d27a5cf63efe277bcaecaec3133ab8ccbe9b95928c645258de51adf5a4f669a9d6e8fc5a50cf3f7ab485a8f228cf75649907b449f9a97cf7e65f58bb203aec9b5c8c88f16bb2ee84cff30758c8bda6acacb9e4db264b1d9d6c1c8afb8b02b127bcb04a989fff70f47b2ca1b2c357a055ba6e6b1953bb4664d92d2ee622bca29c911aa7ed6d45f4af3569dcb36fa32bb5cf04a548d933046a99eec9157a3b2c493c8a7ecf80e228be572b26a4652eaa66d76cfcdc0a257b1eac1d63fb9652b9566999d93228d2703f47c3a226b2dd9b29ccf3f63e87d82c1cefd160ddd323e678d22b264b1348c3f5b80884c69cdcb4d5bc68f8a22767cd4aed4e14d8254936474a87ae5fb893a8162e43d8948d931390f4b96c22f367ea728dbe9e529dacf695220547c3982d2fb27b2ccd5dafe2943a2c349f39bb25dc1d338ed2266b36f2bee2e057750813556d533a886fe68ee188a2086427cc9697e6a5ea8b9debc99d5f0757f7940aec9acc4b96b6ab3e919de1367a5d371487f0e388267164d6c03e8ba2bd2267bca570d194bb1273064d54fac4b06dc1d0c43bdd76e6984c4e6a4ce71874abb2b)
(br 95
(pk 7 25 0xef31c1d3993cb57ebbecd625cf3a8971343d6e9896a095e9ad9ec9350cacb04c9b1263a2d54cb7c4d3668624f9de715e4262b7647744d82291f905f131d97166ba2c76458750f0cf130765fec0ecac3a77488737945e23aa9e5b121a95e0af61522bb78c312ee297eaf256a1d2e651e0871397279560e32cb67)
(br 103
(br 161
(pk 8 37 0x58d6dfaf543905e5273760e99345784986256d623754efd225533badda87be20ee58c85abf582eb13a7d43b374633bac35ae1d4c51768cb8b64720aec7ebfaa636bd48dd229ddbe9dfa46eb1933a2e2a098abfe09aecef2dfab59edb289dfa62516ffac59623a77e3685acf89cbf2cabb76fc59a5dccf5b8677ffd5d603bed232fd76d1a7d23905f15b9d489caefb9ed7f33fca2dd1723a1773c5232fbf94f9bb4aecdafe7b0999e9bc399dbfe5dfc521b5ab8dd5a86d199cf643bfe32731dae4bb85b0f1161da1cef4d8fff88232eea9bfe8bcb82a410ec2d87a5cff2dd9b5fd534ba46355da57275fa9cb9eb19ec8e8b84e1cef2fdf61d16c8e873db3b0b5725aadda47e3559ac711)
(pk 9 42 0xbc7e675fdda64fb20dd394580e2909862c10ce2cbecd7ae27312fb43dd61327d532a47e5b38a2c654753b85b20e6d0f4bb38d3b5d69768dd550cefd7f1fa1e8ab735c2784e7d5bf64b4e752d6a9d956e7bfec1c597da432377f33ab0a7cd5f04d9dd50c4ae1fdfc17c64d69160be229cb117e87788b936ca1880ed287bb3960e8efb27a3976fa2f0451db05a57945dd920e919c7266435fac4aec4f0edff7641d458af868a5fe5dd5d92601f4eeb90f888ebadfe9e4f201f5c9f3458624e85a0be08c3b2eefd31dcb4c83fc6abae4641d9721ef8bec0ace3f112a25cad1151d358bc9f0455375a2c52b743e6b4e4ad2586995e8bfb4bbe29228ce5a397713f5cc49df7208d88dfaf603572f2e252ed18899cffc582305f78cf995b5d66989c3b074e21364e1c9760876412dac5430bb2dbbe977ff0579112bbed0ff14d53148cef02a7fb988a2dd91960e2487a7d6792da5cef16f125dd164fa78ffb2dae47b17a9de4f438c17f8259b765aeb6df4bebe2733caeb2b435ea8732354d626c9b3c1a87192feec89db2bd399697766b7d47768af5299e2355daced221053dcd4ecf6ef931c49b37c404efefb1a64965f42d2d5727fd311f17f89f1290c9d769ec6d6765dcb5778279f6ed6efd0bbc49043b1909dfe1c447b5fd22354b698b457ab192dd6cd7d89ccf33bb32e7d8e33e6091aaefaf5be9dfa45eabb2d5a4f61d17b2737))
(br 93
(pk 9 36 0xecf6053386c9de1d9527af4ead72aa6e27c5a1c452a93b44b9688b4ddfe6fce60e917ecf6d6d6d54ee6795fc3b0df9514955a2fba7d92674e7b795a345b05374a47d16557da6ece35da774b62733a6ffa6bbecaa2722b7d6899d93769ed1e564bc7fa2bdb547cb6277dcaa5df69d392d9a5dcf6254389c8abb1da3c3267251399ebfa3bbf50e455b91f7e9ad63774b36a2b160936e746a9f35eb3b77d6e872287f9b3df33953ac5ce9c967b06d7f969c88dacb96b6a82325ad12d8cc6510d3ba3b9f99528723a8e93767258b19c647fb7d339548a6a51ebd04629238cb96a1d371a3b7689ae523066953702a1cb376b044e452a88b77a6e41e01f58b69df7ed6bba7b9ed3b89d826ccbf43d1e872ed1655e506fc6ad8ddf3dc8e9f4a340147763439ec838cbb5acbbbf42a9b3c113d1845df77f7e89adcef1485e5fefd43aa6ff89b6505797ec12d46691aec1affa1e2c657683476275cbed287444673b4a2424d57a97d218377f35e4fccf9a7747af4a935b36f2a173c51757ccebf97a1f7672c029648a2a320e85a6b1aa673fc451bf1)
(br 101
(pk 9 33 0xd2cd8aac6ed7dc1d5c6eb48a2bda34d4ce7528be5643102b5d2326de576441251de41bb2b2ffbb2199de0533deab8c96ef89afed1ad8cf23abe9f4d90c5dd3dd7f47c665b1eadf9a6457fcb6755fc83b5c4cd996a2519b365b779592ed2d72298b895350c583be20560afed18b6f8905ae554f57c6d098cc5210745dff4f675c9d94b50c4525099ee67158fb1c3b2ab1f0b40a2a23ebf22a3c54b30b40b76565ff615222a85a415e55f1499fe2679d9239e26a5ce9f36bd4ed795fc0a678a8983a3b22e1d98e4b2a8daf5322462e1dac6c1d9acd9468f5b8a5167c53ebd42687ac6aa699f36b24b697dcd499e7c51776403e14c515fcceb4905e5459dfabee7bd4260e99e948a2ccceebffb7d53b6b8ca9c4a53bd89e98a86912fda3075df14bee779d5f10ec368fc79553766c6eb3529431754ab9ac1026573391fb3da8f3d8c705055c5caa7560bb5d97dd7f5baf5f6ae23eed76593623075cf60d8c31755854a8f338c745c3b0299e33769953b59a27566c967104bb20e9e2d2bfadcd76099eb75fd5cada9dc96b7d3ade57d991f99d1e6b2f)
(br 84
(pk 0 0 0x0)
(br 104
(pk 8 33 0x4de3ebc99ef5022094dccf3da3c3452627ede567e2ccd71946fd22cca531c6354e61556d1e678c8ed0f84a2a6fc12fb47b9d19e77b12afaab9e050d2b8a52988b11ba61398b7da56b993998e674324a912fd799bddbaa0fd0f399fe94cf2fa7bf74cbf68d434799dd555e32565fa6badb1b8e3359d5df053a58b192d9499d7da6e1d1783f114517632f543df6b73dcbf182039576adcad1f91d141d63e35375ea729166aed21b69ccebf98a2bcbf51dd6e5f97a6b2fd2bca679156c8383b3986914f71992b1ddf114f)
(br 92
(pk 7 29 0x515d9eed67c54f694c1a94718d526bd4d6fd3991f68c0c9c5625a8d1dbb59e576ffa2d6e3f4f3e66cc2d007239a6731900ecdafe4f8d06e65a7cde53b28f8993a0af48d82872fe2e413d8a4efe5766c12295bb3b0b43b3daf51767dfaffc58f6911f93bed292cc11faddcbed953902eee879259141ba93794f2b364e74e7ccf6055ea3d5f7d9177dbfe1da3c4c9d48ceacf11)
(br 73
(pk 0 0 0x0)
(br 54
(pk 0 0 0x0)
(br 87
(pk 5 11 0x2cca76b24b28c6414e94b333c45cce9c4498ef5)
(br 120
(pk 5 17 0x7956eeb4fa4733b3b0a667c5caaed02a8651afe7b)
(pk 9 38 0x533beda20dccb4826ad314d59f5bb35f76b53e91582ed0352a3e1f835ff47cff66a551d4ee6ad6e98bb4d3439f6ce458b1c633c353767c52bfbca8f5756e6b26b5ec1d793ab5d0e51a3e45f68e3029156c44ffbd8bdfa3edaca5731aa7ea86d2df4efca360eaeafe6fad6752a4cab66cb3609d46b1392b511c6f291767b4633d54efd83ad9d3adddacecf643c5914ca1f06fdfab31996acec7e6b3391dff2528c9f3a92d5275ad50d71b5d235fc5e89dda0d9b8e3027fb1a4a32ed552299ebf898ffd1baab73956ce9cf622129df2558a7241ce25496cce6ac6a3b9774d5da3396641cfc5ed2322626c59999d39ab5fdad755e527d62da9caed7abf746478b4f22e8f862d2bd7dcaa057691471b4613eada2ec48688afe7178c5e7b2cccd29b11ba63550fbf49b84cb522be2e74ebf93a7b0c5397eb4612adbca478b62374c5e9e23edf8df99e9e75290c5b5d560ed7a46bfb993eef1cde519ebfbfe8bae33dd3967d9a4d04b4bf4b61fe67794b67b1923c5a729abf50e198fe2e354e6222691a58ce4a25339a619b5c8e872fe35eabd1ad9a956e255b815a2cfafefbbfecf2a914456ce51785bfb4599e4a2d94ecec463551dcf64dafe291b45e334f43e4f962d77fc5e4f199fe9694c5fdf725112af88eb7d4c4965527a53151a7b22bd4c9cc7635c94cbe8f5ba1d6c5985b11275ea6ca3e51bf4e6d1a555e69a7d439eccd298bfbb2cde5a0dc03e7773bf43951458e32eed22719bb49f151a687fd32c4a1f179ae732ccf6322f4b228a720969c1b936c46d2bd3c56e87c3b6d52291c67255fc8ab6a765dc4ed1bf46a9da4b731fe333999083b5c3496b1228c8be2f129ec7)))))))))))))
(br 183
(pk 0 0 0x0)
(br 115
(br 126
(pk 6 32 0x2db35d6bf907a531c6abc6a9ee8768b6c4eed7eac4dec4aec5fca91137f39ec96668559abfb12bd06e38d8216baa7b67db65dcde871388a3b92da32ec999a1d62301e735b99b222f)
(pk 9 33 0xb750c83bfef517b147e292cdd654b9d0e5ebbc2a210893ce3f6d6d4a66ee0ddac83a4af8b450e6f15822a1a3eeb0cf6daccce8faa6714f6bcd9a2e33c3456db4a6f65afe822be85d7f413bda2cb47cce29f28997f0d138142d63833c79444ae266acc7608a59f1599bf457db3ecde676295dd6e742abd431b463814cefb6d90ba65aa8eec75d59070d1380f33cef4f8b398b1db259c4aa6f2fc48f558c35b57948b160573895f60ff251a4152fb1d138b22b3e6fdea0fda62f6c2d19e4bce6f76b2c440792d6e2f0756c778225733c9e77f392c5e369cc572b5c6d6bc6d65cf7a9043b076292a9058bf11bdce84421dbb19ec52527c592eecd76952b76d45e6a59db455314a1db6368cefb5fd09bc4a54779ed6e0533c8a7f99a452a898e31122b1789d7389d171533abebd4f9ab2ee2937b44157e8993e09aedde38dda388caa4c6abb4f667a3bb9dbe9ee95b64b378882a89afed11567c2d3bd9ecd43891c4cf96178765c5727ba6fd6b2273396c9d68e4c2b52afe051797a2b3659601d7f2fde522c59ab268689c0a7c4ce5fbca0eac4e275029ec4efbaec8a545fd6d7b6d0ed1379f6eb05452572a5b65f9571663b9cde92fb656fa5a9e273609b228935dabd4a4b6896613df69f13b05b55e915dadb3ec8adb2a4b39aab2cf623a31e506ed693a558a2e99346537ea995cad7a99cefd5d0880f7f20e276c1d0e27029bcbd45c7513c2ac077792b98a232c5ce9dd6c75d52aeccaef8bb4ed739ed5543c48543a69ae391))
(pk 7 25 0x42054383acd99c6d625b57fd2e266cb3efd5db04627071a752cc13210d7daf4f9bca335f6cdb125b3c4d94bbfe1aaf89b3ca897e63887422b20e1a9e5989e7e543245208fc9e4f2bb20ecec8eaa0ff95692cbfc65d6676b29c93c83aec7ec74dfb44de5641d23b3b4a7c66e57))))))))))))
(br 116
(pk 8 35 0x4785a496e73795d6757db3eecaa63f2735a1d224f3b26f768fd6e295fd0ec53bc1b93a334fa4b61a476c6cbf8a5227786a1d28b6220a79c0f095b601e32e675138622ac7e4b57d0eeb3b37f41f42ec280f67c3f47ca5b7ce36c70fd5f7657f2797934ac88e99e2a42c48ace7029866f816febd139146d17f5e45273928f92b0734d5d1a90e82f83741f1c69cbbefb1b0d396573a1a7148c5937dbe97a36614e59db3e5b95837738442b5b9661a1b7394a0fb5bda91d70e68396c1)
(br 129
(br 126
(pk 8 40 0x4d7b43b8b136ca4e9ee1c85a8786a43b133fe48fc2fc348dd511215a4b1d9347ddf5d91ba43358edbd3abedfcd21946b148d1f5da1e6b0e5632fc6b5eff95f2fc9e2930b342c71b9e670f6fb7fcb634c23f6bc9e29388159a3dfbcbbb440ecf6bb0b27438cd134a67034e229438ec964f5d9de1cdfc8fc3ddf1101e029638d39b0f9d29befdfa598dad692d25a1c9407b260d14aff245e4f0450f5f77dcf3fd0f325fcf5f2768695af961b9daf6145e1c8746148d9a0e9ec9d6b5df7f347773a670f2415e4d603dcf486c2a3e757bdaf14c78272b3a8313aabe2f05adcbf61907ac5316bc22d1bf9ee87766c2a3d9391)
(pk 9 47 0x1413989fe2089fe9c9de926f2d8dadb479171c8146cac5af6d9fe6f478edfcde577dfa1be1a5b37e1119a0a3c3a38da37399a926ca2cce27731cdc44def3b576e76bcdf1ecdefb37c9e778cd76e78bbf9bbef7a472645c5a03ced229bc9f1780f48b461164d0b9f8224fa6277a726fbfe03dd347b6dce28bded702b3e8b8d7af86bcaf780f5e9bb9eed1e28fd8e9ccde524599ce6d7688bd9a3f0b53b8ccdf104c71b43b64d8affa1db6027566a727167c5ee737c4dacbbe39b5f46bb024074583a116f03b237f09ce66f67c6d5ea2ce2afaedb6e701fd91a94fa7bbdef933aba8780f25aa6e79653eeaf80b0df6e7a1f35695ef2bde617ebe47aaeb146a1c0f26c93d0ec320f44363711227616b079df98e7301c078d92b32d7ea530a6c46afbde037ac51943e368a267795aedb5747b16b7379f10132d55e273bf4770c56eaf849b5ac46d134c96737bdb6fd1b407b14513deafafd2bcce1bec567d5f193dfe2d1bf5dd3395a13459eb5e352916fcd36c26fd7caec07b352205693166f47c6d30898e37c92c07ba6cfa4576db19afb653dd0e2748c04bf31e2e06c96bdf63d37c64358d11274a91b4f9b35315bb2603a35b66fb3e3dd1a1c04d9b44034a62e3d0e4eb5f9ab924e99de53e633639931b417d0f9bb997df2870125ba6db30952cd68cd6fbadc4c1f97e22dabe4d6296db7a46fe75aec224b47c3b5bb359f2ddcdb6f79ace203c8bafe3f5b87694db2b595d99694605d1f0823b0b466ffadcc28fb3e910e46576225b0e93bd94a0b))
(br 149
(br 97
(pk 8 33 0x59a2e3d31c9a9ca861d9859f68c521a3998e4f7fd395dbb5a32cf0c96ef83a03a4f96e9bdfd926b8d434c405e313bb4396153958be2cb3d45dd98ce450ec122b5e30d7716c15ebb4f6a5f015c90719bca4a9c8e378df16589c1d0d1122d370ecbb638cc05728715bca77b2df10750a3e712dc7a9127a174869ddaf1de6387605dd32785a9189daf45dcf074b786b8d0ef8b040f0278947d7acd4dc3b60844b6cb55ed7b3c9b80f312d7a2c52cb26b3d9331da38f)
(br 161
(pk 8 32 0x912fc1ddb1599cf130b3e2abf952d95d99ab4eec98a45bde5238902e7e67b010df7dafc3b14b1c63c7d3704c1d1f15da699cdb27d76f199c3b31d9613477159c714a96f8617d81362587f69af4ec74d31fe6b9ed19522233d5f6257feb5bc589ac1dd6cfb45474cebfee780f1fba67b2a59325aff82d78dab7dd614602eb08ae31c65abc69f3db14c2d7a776096c977f06e3f3c5371a11603ac6395bb7d22cfa8e87919844ac8a2c1cc527c23f61264b01e639078e337e36c05be9108aef12d7baef427b6d16cb08beefe0ed1601fad310d15b445df78d72e9af51f136ca7b4880f2ec9e3367c71b1d47cf131dd33889aeb308459f29688af90766a486abacf985cd1f48ce25b01ebb1c81cb35cdac85a63bad1f64daf2d9c59f01ebbfb3de24bfa861147cf6cd0e87a9717)
(br 169
(pk 8 44 0xf5fc53db44ea7351d6b6b449772d4a8952e789d53089dad139b3ef8b3534ddcf748cbf73a2ca455d01e0aaa691c32fc9eecd57b1185a2747cb6afb358a6fe253968c45cab1705e509a2b866f9e9d65f9e2a9b04369a91647af297ec1574079e2a99513b44a98b479a6872b20e60ee18f44e2c8a898e407386132ad18ab01c56d1b04c25fc592c37cf5838934cacb45237f1cd7f0750ee7b5ed1be2c11a3047b7f625926a769f4f750d8548d1f0870cc22c8697e1d6bd22279b8c11ea3cc22b4c5cea97d233a93f165fc719fe9dc4edb2b079eee746aa1750d829bb070e5a3893d87a35cf6bc4ecf)
(br 209
(pk 5 18 0x3ec22b12c3198ad24a9ed77173f3438da02d1add228f)
(br 29
(pk 0 0 0x0)
(br 201
(pk 9 40 0xcb1560eb72ee039ed2377cbf1593c96f8bfebd2cc3d2cd7fc486f8ece7937940e5175ff0d370e89b98ec4a2edf0986bb48b074725dc4eebb90df3d5b844ed623309a975a3ca5d99ab73de32ca57df141f1c60be778768f9eeecd9320e1e56e2b7fcc345a5323744372d20e77876f29b2421e562c99db8af8bb33fdcf688f4f75e8af6c4d720f58655532b2d12ca6137d458e5474839f360ec500eda8f6f476958f5bbaf12daa75a3f462fcf1352c1dd61c84c0a8bae368bca61bf8395fdb51a09b46df42d6b27b6289d7a8f5db1337bca8671072c351d44332d0579d50f984b641c593e64b5d6bb62454c301cab47d7615c483a7cc596b4d36d58baba3d8728b84dd77f47972ed75af51e63cdde52f1b684c70edcf54cef0b41d68cb34781d25cdcf717a2edaa2cb5a41d7a2a9181e5e96603d1dcb578cf6e9aba337fd0fbb33bdcf33ad10e42273178acb2985d6c1cf754c4e1a2fe7162abe2b1eb6a42b8dbea3db65f4acbbedaa7cda3160d8f8e33db2dfa2f132597e18557c1d8b2589cdcea918cf9e89c224b099664d165d69b8bfb98d6285f9edea4685f12cf)
(pk 9 40 0x93235db7d4e5df74d821307445624c7210ed9363720f19984aca492ded68c52871f1cf84c52c4abb16a3a3be737745e5f93e1da3e92c99076a268159a4514af516df5b8afb3ec12695b4db1e5b54c7e03c669173cea543686d624b34896a9c96d3d218ccf8bb4ff37c45766aeac4b33d334f127a3b9be3f178ad1e27794c2ae8f44caf8754770dcf1c875458bd7e7febe8705f33a0dd3974c3906d91aec858eb8c82a3ae78a43b075df09a578cc51aa6bb74cae89bf4bb8cddf5c96cea03c96cd48c5cc48f59a0383a1326bef837f0abca8f110722a14af22fed19aa691114ab01cb304f91da90e25827e6564520dc668f83ab93dfa8ebbee7c5c2222de85eceedd0ef669867d8bda928b47a864b22ab6b055d31d6f961493547483d83d07c6603dcf2b2c749ec1688727b9ab2cab133a2765bc65a92cf6e9b07178fc2254a3c0aa18b68a3e7e6ead0ea764d1f8df275fcf71c63374c5e4b65bf45611133aa465f8732147d247e615b8a9351e47dd4a889cf57a85c96c158e24b6cf)))))))
(br 155
(pk 8 35 0x35e2932bd62426b925a27338ad2254db575b074dd9a910d33bde9cb9e7557daf1494645d9a27d1764efe2968d88db548b7e1b9c39ee603d7f67c26638a6483af881d329c99db527b469bbadf75b86255f4f8e452329bc5ae5ef4a6786fc314b363c7951f1614aff86c9a6ee7b5e61c5c8ba2d1eb73da3ece1ad9ec31943e0393a1f4cea579594e5aca3e712cd93338ad8a020dcf9b5a36905cf2fd5d31c4e1fbad6ec53d97f57d8938bbe2d374adf)
(br 109
(pk 0 0 0x0)
(br 161
(pk 8 29 0x12d64db62b739cee989b9ef93892c07a1e51807dd9ce8b25aa1956675bb144edb47c1d13b365855e4cf32c1d43d27e2e78e76da7c39dfc9ac5359077ddd9309fe02db638375ca728783a676026b37b12736db04547df0ac157db652c1cbff8be73ebb327774dda33bc3d89d5937eff80bf5ad20eced16c933dd37609345947cd332daccd2689cf9db9b6c147c0ed576ec9348cf663afee7767143576df15f7659ad1876bfc91cf4f83a77956a1b461dafefb9efc3906eb8d375bf39049a1af3e4d3dbca6f15b9ee9aa6b197eecc55935fc672dad1b4f280e55872410b456dbf883bd191)
(br 147
(pk 9 41 0x2105adcc8728b9960b22bb537153bd1dde52d583afe4b74d725fa4b6a9aa765dc15ee717816cb6d92d6b6bab40fb24d4edfcd855caa6756d502ebd389de4f863dbf3a4b9ef28a715a32ba6f90b9c687eed8ac96c4bcae9af5be038fd86f782fb5a5aa7cc69c6d01e8782d72a9a6e2a337e20e9d493e4f2eeeab9e98af2c492d3715996d568cc3e70d492730abe1b5249b9143b37d8930abeb763ae4b30752209e8ac4abf31f88a45f88eadd9a598764d1948dd90744e0d5075cf5fdff2b2c517bde1be553164915bbe4592130d2261bdbe59a29f1b1d30baa3555f45ed4b7b6daa05c7548b2df16d5d931d7a37d224e290d0ca72eeba68b98ed182cea435ec07f392227764cf2cc643b0742663985a366adca815d822caed93a45a26154dd931c7ef29a6ae9a947cb358bde051782c960edf754dd9679d4521d9cfb3b22b040bd96dd33c487872918760b7c8fcea67abeed4896ea9862569df9b285ddd43e5982cb67164dda91abe917c98e64f1cb3366edaa51205c14b34ea0be4f9dfb9ebd01e12276aeba67b9be1c821b26ed3c443c1d3980f1962485dbb7863f57c55979a319f93092d767ed7613805f77659e78a458667f04078a4f7cf1e1ee6abf9a6f4ef93f373cd4b9d01c1d14869ac82b705b9c269ba865b2fe8b91472d18ec8e4f71ebb1f8ac96b789bbf534c21ca1f41f5c821952e9b466f80e779e22f15b0c7c8addf0e9de213bcc7197c62de53984c60875930258ee74def2a86e79de133c40b86ff853a33dc7b6f8bc39cb649b9c8bb1267938c3420b309be35d967)
(pk 7 18 0x16e8f19ebdd7a8ea1f05f2d8a2757cb2c3397eb1adc9f775898bbf9ad225b99e8f6b5393525b2099c421d50dda03cb313f646270cef6583b17305f20e84d88cc2bd3e6daa45d905a6e03da330d170e6fe8f6f)))))))))))))))
(br 137
(br 135
(pk 0 0 0x0)
(br 121
(pk 9 35 0x6a211580a467105a6e2725b652e8f61b040b2f49b3fc65fa4b6dbd50e4143d762a0b03766db5ce85301214dc0f6b99c674781455232120cf6c376b056e02b127a29bd851162e2ca520d2d82def1543fdc0d3bb821b0abcbc6594528f13bf4f66fb5d5d71c85ce5739b0d546b930d35bbeccd628a53bbd4b5358fcea4306577666f13d9dff6dad76881e1590a1ca880c9f37966c3c99360681a1d175b8fcdf00ce66f9086b8e3f2a4da7d48bed863508dfd167686b9d5d0880e0b15068a96d763f33bb4229c89caeb747c0d0a215de71e48a3330b5df066e56880e058aaa61149518b6bbe4fa5366cae28b049b35b0c64e6ec3676b8a525f5c6355161aa3d1741bee85c2280a1ca880c0b2115b9df69f144323561a4e4c9b73d9b01d177f068a4df45d8a2745b9d7dbee038aa1da2ef13)
(pk 9 41 0x1af780e7b1faddb20abdb9a07b0aa19bcce3d904ce1af7a15966b418ee90a3506453da17bfabad115f2a85522f570583cea7cd356157a6b7bcdeb95c65fe895c82ee81a6b5ba0e46eedd9c73f2ee77659e25a892428d2bbb70c4e439301a7ed45a25fa18a726ac165773db6b5e329b9df4dc7ec1e6f26c8e32c1bfa1db29ca0783f1af799dda9228a14b28e76198eb5609b26f2fd0e27942966ffb5a270d7f3c9e8c3b52464f431364ef35a0cb35ea1c9e46e6982d2e02d94b54e527576078c36ca2a86c500a3483197747abd7bd5549bf4d6fb1382d0e91c98d4ed50d24669dd635b80ed69656157a277e82daf60afe4f9ac9b65a174186a260e87b775ce554ba1e2a905da350b4d9a72619ca26cb77c608ff466393cb187bfe5fb9da213835c68bafe8a3db9cd68f8cd77b5a9a80e7bafe9148db672b2d62e7145252fa361b9d1ac552e8fafe26f7a150b928a40663505df3f2783f43dfd9b8642b5e2965b5a9aa45da972549098ac3a22d774c6d47a2cdf)))
(br 135
(pk 8 36 0x33b9e7e62f27d1f259cecf1aaf934ccbeb37e5aa9f57ab71f9ee77a6e64c352565b078cde301d8a132abe27b2588537af4f655658fdd71625eca5cc7058549435526fbf34c9b0d95203cef2b894cf0ab492a14b542d2cb169b954fb3d8a96603c9d6b9b2cb32d8e6fdcf494b89c7e1af64ac8b7393488d07dcf3bbae306e2cbde6a4d6271d963a2d5ddf2dbe473b2cef4bcdfad3eaddb65493e5533c15d2b267b0d028a516779acde67e2133e216a7e133e42afed185fd9f16d1ac63cda32125ac6e7238d7cf086cc765b04446543bb4df)
(br 92
(br 126
(br 145
(pk 9 46 0x32cdeb11fbfed70d808c97e8b01928a5dd25e8c3f3fc6d4786808c83d268fd626995296ef9de6b0d26fe42548deb5e1a7fa3c0c1c517a58dc5b496bee115c4f7467b3fc035b012786b0a4dbbe3fa16ba5c02f90d48c9e70999eec8cd0f12f068b3f52f1ed6572bc96560e3fb6cde3d7fdf242c990a25479911ea92f09e44523d99eeb34cd98080f7a9ab379d5ae4276404874be57f5267cc5291009cd1e32a4d7ad2bc92a4471a2c0a428a5d9211a83ed65ff17c93047a8b7fc4e4f0165bb2678a465df6db5c7fb2cb633061ad64879c3996c822e8144e8b02ef18d739d38fecfc3c662d8d72a1bea74e276147f7fc4b8d19bbacfa0d9a6717b271e594857392e4ba4e6b0a0626a709d932cc9482c46612286dff33a4868a466115df1a415892959774f150d8567cf3668f43d337fe1e3f0340b2c926d95fa6150dff69615dd3c44ec5149ac07fc8fe02bee923d3ec7a8ac299cf62973d17d931e6038138b2924999ddf1fbbac99ad064a3434ca8680ed3d901ed923b9c131cdce3d255b51d3a71c6564ef491752e491a0e51a3f9bcccdfb26972376299d85018791c25bacbf39e9254a6c56bc926fd010d3393ca9f903054766c61beb7a76dab73991c9edaac4603996519fe6f6149e699c48fa4f98ba3d1bce2d79a65b39468a5ce3fc5a5c06c988b5749eb7bf8baa19ca03d936d563a6fd72c2b3406229e9ad964933a91aa2cb3e29379e2e729fe508f964d279c208d628fdf734cb6599d480f3aac54bec290a512f4ec1e95e7cd435c93a6cb6567d9af9253097f17648f1496f3580c4a54a9cdf946f56d99924db54a667912b)
(br 133
(br 120
(pk 7 29 0x7a82e0dce51f97e273ecaebcaaf76bbe6cddd7549a3f5eb9cb29bce6030172757c83eabd1d15499510fc1b948f52ea85d248aeab3b1b562788aac60562b6d1787d398a59b4b8bb7f0a48abf8ccd66173d2eea80a0ce53a713bfee72383d2741abe4743bb5850d9b6a567d4980e061499d0e84adb675bb4e6270faefaf4b31592bf415a1769bc94d9336da0d4eb9)
(br 107
(pk 8 37 0x619ec018317562c30fae5f60f6cafe60af41f28ddad789d9cf3490297aac603befa4122b418d99db214a3b9c5fd5d68c7a9acec592146d42ea180e928be1334d7287418baed614f3158187daf5b567687f0d534a6f564c7a926f3df90a871649efd5ba726994fa4f3158bacf8c12157aa37a81a219e2d6ae5da84768d8a8fdb685cac9514b8da6f57cd901a480a5fbac5d769b24f2ac6f1bc324ac5ff2177dc073fce9db54bb5b5b4ec1eeac1b86d256386d95722b27f399c277a80d9f33b48a97e1747b7f7dfa4bdc890e5e8fdf672aadeeec6ed68dae5f356db55e2f4e5419ad5780f54c753f58cfb9155975d51391c060eac1f0d720373b6d828b3cd9efb011391d145eb6cd6ab7b158f)
(br 115
(pk 8 46 0xdb0d3baac2d1504bedfcc5b515e6eea4df7e83e90d8ea175b984d6ff815a4ce4d14bba3f27466bcbaa258b73ccf01e8306efe279aebf8f48527e1b6cde3341c8b6d5c9063d138bd4758e9650a6ae9bc011ebaa44078ced2ebc372d4d7a75bae4c28b7fce264291fb0e3cbf9563d3c4cf34c3df56145919af436296b69dddd9b3688608d395c9acd97eb5a2ea5d251ebc86f0d99c5e8f14e19aecf1aad6ae45d3f4385e56ed420ff5b2b824e68afb8895e4669733b4abe33dfcde64d3a2daa4d725948513)
(pk 9 44 0x42beebf8fdcedaa1723a1ccf22db59b73c7fb150ee742678f6d7018ab1915bd44f9363737b04ff01dd5bee64ddd01cff0cf336089c8ed772b5b517d578376d3b159d9435584c6f3fd2ae8f6271aacb2b2b13980bb350ceaa980daeafbee5946a4f47dfb5a4bf60fdb26bd1eda406deae8fc035e90ad978de546f73813c980eae5b54cfb099d556bd34ce7139f8ac78ab3da865b774bf2a4822dadb4d37a907658cc0702ebd1fbab4862b6bcd6af80c9b0abc07d6728ffb4644e5955345b1d74ddd6ba57bb9bc4a5942a47afb614b66adafd6ab5749aeeb155f37c89d4f52539debd6a9af26b5eba6698fc4e4dc7832a1193fc055793c94264d628adeace5d526398c9da9116a5337701e6fccf338bc9e6c8aeaf8bcb63f1999ed790b5d22c533b95d588901c570af53629d4ff57c6fd34e6aeaf45d9166cd6e78d3229455d34b84ccf5587ad28e851344a022ad23322378c640aa981bab1f99e8b4e9ea8f1fe576bbed7af5367d6699d667a3d7ac56b9f8a8aca4757d956428ab5ccf8ab5e331586d163f01bacb65e971f62abf32dea2a5721758fcf6445d14dff0d72db1b22fe5f44f866c96e45cf2fcd629196dacd9225eb76db5a9ca0c029eb93cc5fc7e4296cd3c34af6cab96d9deb727539198ed331f91d0691256189db5037664509d5f2501c78a44b3201b0da53f9c3f7fd8a278b01e8711e035765a2d227e6c6e83e85cd35c9c5ae4701dd6bf8a5a469322dc8b6d73cacb6d0ecd9a6033ae3d07c4fea2b90a5e3652322bd5225ca6d29b9e03d96db3f93a3))))
(br 80
(pk 0 0 0x0)
(br 151
(br 115
(pk 9 31 0x4299e36b5e335e4d901e2f0fd1e2f75bb46aa86c28532799e36878f406dff360390b4985f713b8da78dfc5d7dc0a32cfbab6506a14d793b5176a3db6122afe68fd10dcf6a27e6eccde327b259852a1e4578d7f0d9093db6ebc3e76b4695cb9db6c9a5cafd976802e7bf8764df277caba7573aa515e6b57d8aed02bae5d07cd906773ab40be44eb608e0cd2f976b0db6362d999d6d78bd299a428f4dec9afef97659266b178aabad690a1d3919914fc34e72d9cc82330d153659361c3cac39f6cde03cf4665b7aa1daf0d09c54b6674b9ea3507dda330234c661a3f138ab6d06fe6a4d857df9a935b36d69ec0799c5f1e16079c1175b6971fe4b55eed5e4e2c9bfe5b3093da62a0babfe090a50d9f77528e37fd0f64c83214cf873a727b985d270bb1e3040bfe67de9d6dea2a59911a534385306f5ac573a4f3fd1442a17574951e1652755f16d39b7d36638ccf48685cf6d7bb3338ad07dd077a1a4bed294d0f15278d5c9578f4de8f7a8eab90d3388a428dadb2674e565cf42e836c898853a9eccf07b4df5158fce635856910a6d9a6b73d80ec50a65f80f364b4ecf7a9439bda32bbad9330bb373d285d55ecd8f1517c9)
(pk 9 36 0x2c46c25868d9c5d93990b7b3b42e2a877a8dbbf929ca451cc5d02d69a6011b0d7eb6af521c9af26bc2d3384c8e05a048dc8a471b34cf150d225a8cd6c450d739bc84f16692d225abb24396e0d07c8e67259725e48fb86982cee754301e875745d04cd94b952875704660bee1a9408276088a42b045d7ddb525338d02a3a477f816ac5d951d2fc0bdddcf4d5b6b0acd9773ab072b4d964c9d4b1aa3307320bb3da6c8cd7f03b678a44b534ceff38fcde19ac48e7fb34deecdfa34e7502afe5e8d738fc6c7a938619e5cde2dad94118d3b1471b6aa9bac264f7ebfe2f01ef56d8ccf33642acdbd4ced6d2b2354f9a9d9ab73a67a864f6919b0a8735b5e03cff0242162af4aed2ca128abb562732f409f306e7fd7d9b208147a27cd61bb364c5e670d068aa1c2a570d8cd62cf91cea0525877f07976605174b2bee3f0d19b7ab113add7f0d8ba410d028b0f))
(pk 9 46 0x9a4aaf1f92f5c5e3b485458a59db54a88b2273f368d7aecabed6572876bc347e921ea1c523f764352b7c27251596ac50d1ff3be40782c3ec9a736763741f165b4ee74bea3b9f36145269be5635b8da0954dad559f9b1466bd6bc3de743b6ab595cbf434d79fbb29284de3db34ce6f57d6ef9629ac52fb2d435d92549739943c01cd149ec9e3f05b866b16e49d3b9eeab46c98bc07aaf1902e6ac6c3e6964abd15b5e1ac50df1ec58693445f3eb8e37c8da67156befe76af49a0530cc2ed5ebbbaef92100ece215bc71b5f9aecc89f6e71f8a5796b46d575fa096bc54de6b8cdcf9a6b7cbb20203d221b8f1be8b0122cdf48b3b6aaf5a4d37c8cc3d9b2f5338bfac4e67a5c6c11928367e6f06c67b637c68a5f600bfc6b9fe2f5b3d89cd78aafe0526b15d6d77ecbbffeac756ebc92202678fd7f6bedb4922de29cb1f2bfbfe2fe672236ecc54ac97725b2c6d1f8f471b6d7d9bccd1f99e9745c78bc3c51e8b20951358bdb68087962bed8380e6c8d8d1eca42c13d6dbe1b64c67c7bece9db295d390bacd5fc7a021b7c8bf82fac4eecb2da89f9b7d2bb480ef991251be4d13bec071ac5b1b5c1248b78a5b6fff399301e73438a4e26f78d2e4a66afefb658f59f164e6912b8a4df73ac6c513bb24b4d5b9911e32db67b9c567fbec4e6c8a46d2bbb59f0fa38c122a6f3bce70f0a5f73fd7f67c66e720ef93d4d320ebca3dceb19ab50cff27452b62da19f739cc0a87eedff26db43c568d93cb18a5b26f1383)))))
(br 96
(br 127
(br 111
(pk 9 35 0x11c6d7328cef1fdcef54a870acad4beb9bf05f39c7f1791c9e134ba6c3642d4a877fd853bc081b9b25bbecb7a9a50e778f47e3680412778fd2ed96bc162a473abd47f6584fa5eff176773ac2a48047f34cef0ef34c5762d97aaf5d545c8e7a9d3b26bd45dd95c693960167da49b238a43f17fab5127ae34b4a34dae7782fb268bb359b27a5c9a0b49e7eb21445da51673d70d9395dd0b5cd622243f2b7d5a37ea56155d194474f66f738d23bce2d27e74ed459f28cad738f5d64e6ecdfc8dc7338bf51d29ab42e197ff739777ebed9f2395d0a7cc9a73d7ef962778fed724b988e9146523aba051df5fcad4ad77591d460befd022c48eb6ab651aa564bf3c40a293bdce289f99ab78da326baa0be5dc124708905f5fca3238175c6ee9366ac52d18a232914475cee6fd874b802c145d16a30eea39cccf5dd3530b5cdfbb2a9b516d5a304374c8dc349b45c774e657ff58bab1a72a4ad06fccffb378274b6ab1714af54ba58896c11c5a7a134926da5d611148fe337a822f56d551d3a92499a968d88c9f015c61365bf4d343e6b179461e8bc2d6da876bdeaaea5f3798438a1f8b0996d9b7dfb462d999af34093f0fe4a52233382c563c0b4826c9cacd0995d1ed45df182bf84dcda8bf99edcf48c9e2f3bd9c0b0a1ccef47f7cbebab615cea21bb25abde4bcb34c4ba39a67111490e2e61c5cc66d451ddcbedf4f6e7b3b17a8614ddf01c9b20a4634e38c9e5b027cd4ecde1ccb55e9355f42b36eb49cb34cbe84469023f96c9a56b2c6d37a3cae918cc5e4d93dea96947348cb60b2b699e8af53b08bbe5f4e2d19a6924fe703)
(br 109
(pk 8 34 0xef9cc2503a33d99e2902bf4d99def5439ae87174ef2b24d4d471bc6451fca309b25907ed0fa4e9cd59517e83475c3b3a97db54bebc6bd7ebb25723bdbb31fbe43f8f66f5cac70eda76d52fabd11d1f915fa5433cac8ecd38868fdd92b47175a1dff66b047ed684d718a5b6a6acf956096b2b17cbb2544ae569f27b77c561aa3afe65f99ed64be95b5b54a8ae314889608fc26e7934e7a52dfa95cf166fc692efdd4395cab45ccf3bdacb2c8ed77a808a9acd9322099e422fe56a56bbc67102d6426ec82f80dd993efd65915171973c9124092d2377dceb126d7aec99ad1a4818e292bd7a8fe1a325452d71f84b8b1fcd6095c8cb6d4d47e92fbf01b5a1367654b3405ef150f9b35c7b2cb7ebd52c783fb3d237380ce2e9bb21358be4b15c9c5f25465ea0b97)
(pk 9 34 0x135c8fcecbe5ce4b1e65f215ff398ff9b204d33248efe2fecd16934e69241e933b36aea9da2190ad7759a656952291fa11159a47098e328c1a7ed75c8151af96b93c94e9cbe8fe92471e956971395c6e2b134c9e1af95c9dd137df8a47fd6d3169f2893a90aec8e1279467343af59639e976614cef7c8e319e7f6b97d16a521cabf8b4f47edab161fc524fbe65c6aa2e6b64d7285ea5b2b0189a8b211e8028b1e7896a291091e055d19befd7a38ce25fbd8fcd778cb63f21465725f80e943f8cc0c7fd5c19ff9cd2cce759625b35a4ae47ad6d3a76373777be3d21b4a2e0390a71194a44635b847f253fe475b385a638c69c7a4b9d278f40c7fce83d1855e8de9d474f15ebfedf47196a33148259ae72d87aa159abf8ffa3032891068a7b3659f23883e6807ca24e22973c7b0a6999327a1098addf1fb2ccf0b)))
(br 151
(br 109
(pk 9 33 0x1cc5abd058c9f3708fe124b5af78cc2eb769bcada134890a7215bc6d18d6046a936917c84c16935531749eeb4380e19a5226f2575f687530af409bd5d35bac82971fb84ae68b6b69ce9dd9815f9cd259b24267be21a3f278fe158fc7f0ac048fdacb50ce78f25a937bd2e038073553c330c7f27b9d72974e523211b456b47a987e6c389fb362aaf80ecf92c42c31fb2dd6cd92a464b138adda164de83228afe4646f708c9fe3f2b9ac6ee79ab4d49bec87e2b07f15c37c9f995ab909b7bf4d6ed5b82c6467a5c4e421c4e661767e485a464ad365f13fccf78dc2de95e6b0cbe417cdfda764abde0bcd16d25a14f90fe65839092cec869bc547f68c96c1971620242a782f84c658dd966f78c7f738d8a31f87e3583d2e4b65928ac27815af1ad38243b78fe37b6a984beb467ccfcdb53526b54c2d7ea5cd365a447e3f95c3bf87f7643586ed1526c45668b693e3287db2619c5084dad05c9)
(br 133
(pk 9 31 0x15dcf7082c85357bb8d5439d49691eeb17b14d6875ea86e13a810997a511f99e038561b0074b7aaaf0d91cdf5ce95ad2611982cf6d9553018f75bb31665e97158de57479515cf605479bdb68eb2fcb28e88641144164d2781dca942ead536580fdb86b94182d20bed6e2aeb4397e47a0c0a1b17a86fb7665956e3d6917e0dd0e5549984963320c7ab94bb84de8f7d86d533abb3e76af07726b3f0f3ba6515223e48ee675691500fb3b0a69c9a509adc2b7628cd0e0b5cbfe3291a45a30a8f47a7a1c8a9360f27d2e6b66c36028723904263e2bf4a42fb039ac525b6d5f868e8768cb13964429908cae482cb1ff68f2224cf01d0a18386f923bac0528f4c16a2d6d63760f6d4260256aaf37e4f9de9aa462f75e954c557285d6e17bac574632288d24bc34b82436d6985c2322ec89ce02cb6a294d83bc6b909b3ef52fc5eda9147a788c90c1a1c2dd47a5062a177f)
(pk 8 39 0x124b1388f49e93a34b8cc02167b26c27add7acf953945d3db3b629d4165758a5c88db2bf5ef20b26155bb3687bf86b6ae72392842ecab5d5b9d5ca5cb6e76bddf4916a9492568d6d5931b1f88a275b92cde5f965697f32b6bab05b6d25ada8bc29bfe4f9de4f7bc9b394e2c170906428fc4e58b04e6977bc16cda1e2776b785338807dfccb550b8e370f39290868263f738b14b39b9dff1f8b416eac29bb4cc574bb0434e2050e2d99c0497876cadaa778d393dbe8fc6672952721b93f21796aeb256376a20ee28952fb54c4b1afe6ee96c133375614c9f278afe092bad53304b34d4946677a877aa3a05fcdb1b924cbe9ab42e5fd7ad25b13a6a4a472146bddc6ab0a1b036fec9f64cf02923dc32b)))
(br 109
(pk 9 38 0x132799dfa6f08ab1becaca36909bf49e55a32b8cb9c9477d0bf464590584c35822b1cc9e7e6add90566b0b013df1ac28a267b597749acd84cbb8792bbd856946d96048ac841bf042c565743bd8233bc949b6589e13256977cb33ba565f49b5e9de8f212ad70202c8e736b8adfcd23098cb05f7eb173db692c9b167e8ac864a3dce4dbfe0a5cf27b1ba57936e75ac83b9de6726ac4b3739512a51e137648578e2c6524bf1a4186a49f9ab658166568bdfc4db5f489cef925aa8ee0dddd7c54ec7182d96efaf48539338eb5fc2dae49099cc65ef5fcffd238d1e9768cae87d623078325c8221fbfa1eee9b205d7924d5d5c64d909d5ecbddccf2144497ee99bcade31c643e4a3d7a362ca856b735bb216bf5f12fddf45dce83394651e974af548f09eafd1c66c8fd23237098ca1f0dbc6d770b2ccf1051e04571fbd50a5c6b5899ef51f8593c1168bad5eccf016bc3958d3894166bf1fc595c9a097abf61c6aae5967521e03a4d6115dd8b490b47a452e609bc950f149adae3fbf953f916f5191c404fef784d176b56e2b41a5dd922c03ef797d6d4cbe788a48530ba69178cb534c7e38dfa97192acb21f91af175ea4abe8b0491c8a8f68df148bbae70ab33e2eed48a1778d7186cb3459deeeb9c8e457d9fa1f11452183c1745149cacf3592b5c9e2ffb5224d9ea4a853bf489e024dfc8276be93bbb6aa5d9b164293bdeaed7ca52ba451e542a3f493d934a25f254bd52e7f925d6e7378aeb9ab2286c0a21774829160e733fc2685c0a87dae490b4853fc91b7b46779a902a45d61bf5d37fc3)
(br 133
(br 196
(pk 8 40 0x1995b2c3bc8e7fb5db54269a9145d17a4c5f0df220e1624a0d28abddd8dc88de35b9de8b2b44b861b22d171ea1cd180be5062b778931768d07afd66185a7ce50ebc1d22f41a2cc92e55bec5d6093d88d9daa64d8896293e7b37b5d9b4922e3f7597a1f6bc5614d6e02f957ceb8b2282c08503a8d8dcf7e94c9eb188935245308fc09eb6d53bd3517b5c61938675c5a72b7d295e875cb8465ad41a10f47e157fbddc88d4edb52792c8225a0f46152d859ce2bf28b9084b028490adaa8869737e1e4f62e8acff17a6a28b5c4f3948e050db9e48849b7da49fe3f51d11d215ce9d5cf239345fe942f167d85b467a934473f60f4bb6a2e9ecf4672d95c391)
(br 146
(pk 7 34 0x2c649e4b4915816d25f95c524b238acce6f49215093622e4a72b368b2fc2691815ce024fb5d248aab04745677a49e77be290cf1614597661cb5f297bba21a3b8a24fa5c3cb361b175ae84d642bf99362a75ab9ab16d25eeee5f1123297d099cc71bf5f1144e23d28df6af9acce2aca5232b9594b9285914a3b9c9b01158fc3)
(pk 9 51 0x3666cb27dea1e46c97b46c9ae3058f405f103ca5345b38a4d982cbf495e8f445c851785a454b1f9ac11952e5422895c1e89ce557c076942c8842c327deacb739ad533d3f35cb5e5f8c82cd7aa690c5d19b5d3545b07358c82c861db69366bb36fb39483b3b5b9d4596293e0287058ef8b756fe695e90cf7eb964dad356abd3968c64bf21d0a6b6b6befc9b7c48ecec286cdee1042d92b0137ebd49379de3efb4ce926fc36b521b0a755c93642b46320ac66ef2126c9e42c5b84bc75bed1485005d9c8f861b1968c85f526f48ae2b45c0ba4b04077553926ddd70a1e0b7c48e5234606faf0deeeab7df9662895ceeea5f2b69ac267572fae3775d54bb9c8e610126df66f45c799f17596335eb460b439cb22f65b41873c126856c3697a9049f4180eab5cb84de24a2e1e7f86c96a77269c5352d97e54a5dae4b7a8ac9b77426cb3ad5f7a72797ed74d5cf865d1f8d7c38b9ea4f8c80fc8de8b0934748891b3e32f96da8babb2cb64b0db48cdf107e72d5e7b912080e854a21e039ab06ec148d2e33559bcb672aaf0adf143c58de83f915f0c16e122df3a57a2565b5cb6af8edebc37c969d8ddcbe4dbba6137af41675290bdf1438f5a4b6d77a82d868530cfc4943ceee74e08687d88c9f57571feaf52377ce25b28c05f26101c1ba5c26c34ee3f8f4895)))
(pk 8 39 0x33253d2b4bf269bdae1a3f33c8f3d9c49f1ea442c964d81233157df924d21b0a78bde43ca5436b936da89d9a6b338fcb68b91c3ac695092d7bed6373c69faeff5bddcdddd5b0a9dcaa2fb969c59a3f8b2d8f4021638c6a99d3e44651242be2ecb48664f7588eb3eb76b8a41aeb14a0c9ef77046429542ee5acd3ec5748475a45e473d15cfcce85ce24687c6d199c48316c11ea50adbf91b92c8927d4acf5f9)))))
(br 146
(br 62
(pk 0 0 0x0)
(br 127
(pk 9 37 0x1afce024f1b49d22a2e2a290d0c4ad1fbbaf5183b4ce672b0a1a6f2ac477fb05b66ccbff7c851489d14b49ccd980bbe42eb8e3112376230d99cdff0a622ae852d3aedb48a611c64f1946d6f803dd76465438950a1ada773dd9b6d27bbef503058736ba157afb91c35ea8b6b5f73cceecc06477dc0735d5d3785308bed298226fb2deeed44beb118fd8a4f9bdb68f9a95cbe32a6a45087110182465733ef5ce9dd5b69c1bbbec574db68fe6f758fdeba40ca068545bad437dcbc161a251f869dddb54d98e373a874eef5238ce8537b1bb97cd64d82d357dca445b9b2db67f8a4ba05ae61a14deacb06edb4578da6b30814eb3fb97d88d8a0b278bc6522c5db21ff7a808a9cc47ba7f8df3d628fe4f338da2f35804bed1d7f758b24fb0a9a8aa1d2b48bc14a3a4bed458dd15ee5f27b6d57df7ee7bc69a9145d01697fc34d7f545c872f0df018bc5202d267abefe3fbfcd5b9f0c16e13205c1970cc36daf57eb5a2f1cf9a6416df45d726f708feb606a9c6588c8a3f8f49b1b404e637c65ea03cb35b145fdea3464e22a3d45c52eeb340601a6c04015733c39d39147fc32d82e5c65a51377229028cc01732fbefd3ba2fa07d96d737ed2518ad29bdb69f35770c52971c622256f8d3db06d5cb6d28fe06089905b84c35b92042b6d22bee2eb9e85d8557194e23f73b4eb8ae7f6582d8e8e33c67f8c90e475fc9d7aab9bd960b02f770cad84a174857f8ca74e0dcdeae446df5ce82d29a8687c29a49c4b61a07867b5bae5c393)
(br 133
(pk 8 37 0xa42addd198b4824a156d9baa52fd2fc85c33dae529b85ce1e9529a84441f5a1fdecd80ea5f7bbb9d75683e6ee14d7203c5119b857ac557c1dd4315dd54172f865f757ca4de94cbf215a62cbe852728a8c92c8e2b2152980fc98abdf77bc9452428b483241ff199f94e5fd83d6c6e94c049e7fa86fba56972fb148a2ad4416570cd9eb9abe4a6f238ac7e19861b439acdea1b8456c99155f016b8a8f4d20638df71be3db60b92157d90a8ba494e0b3bb9d39ab58b6d72b726dc25b0da1e5c12aba2e5bc3324b4181fe56f1889b28f2b853214165bc330d3d2bd6edb114e62a2890a2ea72afa4be5f4118534a64f06e3377cffff82265ceb98b13)
(br 145
(pk 9 38 0x61f46abedac966975891d1776496455fc6606c8a5c47eef859cc663406225708292abc52af96cae331a032b6d8e24f80cbdd309e41176a6bf92a2e6f49608029bc83a6480c3622970dfa45e160596f793ad721409fac6d6e2acd1492b9c030db6dd9059c4ef5c92d2cd9d814567320cba6af7b4b5a03c312146925713980ddd7644f39dfdeee565727b26aaf4780f1b4d6157641a368f14b9e5f5720bf88bccb5c05963d7fe733b20643dd6d69722a6a42b5a1317b69dcf0d904f5278d65827ae74e7cc2aeca5cadb68f0192a72106fb12b196580d27bfe922913223356cb1953826452795bdef8f5a2f9fa830fb2b19e084ce66102eecb5c474a92cd7a6ca5dfa778cbc64a5393d2bdce47128a427246a775b97722816b13fe0921504be96692e78272e455b952c42902ba64739454de4b159670f5b96aa72efb5c27be24a5671417bf4888cb1160cce9aa9cde5192d263c1588ea08a5ceeb179663253a4a18b)
(br 151
(pk 9 41 0x53c715ea52232b27ccf603d9dbb2131f89e0dd537a97cf7efd3ab4a1d93151aa1a3d738ccbe82d38894346c0793c839150e33152fe070dad39cce6f1e858065c1b92128da5c23da6eb33a5c64b603f9f0cf6f193c556e23776582064689ca96bd8a7b5c8ccdf608bdb63cbba128af72f8ca83e42e7bc603adc820adef694399ddd13b6683edb407a6ad6b6cbe93d879a94dd99d566a141dc57e26c81a8322b4b0aa1fd8bc7a276b49e13a94357f57d0a14c544c4a6fa0d1eb71290a67695ca3d8265d997d04e4299d9a2b7fdaf2cdb62d1378c9eebcb0e6341f935ea2d20ae5e3057ce9726abf0f09869edd6872fd28148a22a171963c56482ce74181538efb5ead257db512cd3b9cc0a2709d156ed20b1cb1e6f066a5690133b895b5b54a8bc6db0fa42099b39b7664e936e7a6a599d7b26cdef439ca2b11e12e74d49a277dc071a6ac098ac6b34bf676ee9364f65b6c9642872b46602d27560dfc0ca51898ac6a774a6453bc82cb217bc965fbee853486953ba42c10ccf7e94d03e34e0dcf9b040acb47bba26545cef7915bf0dad1d90c4d91528ccebf9050f3bbb654af4d5b69def7814eb9a7282d0e1ada773c0a89a29d57f0d99c34b52b495b70643be27790a0b4b478854e9bcc8bd4a13128546626db5b52fd394793adf05b6cea422b20cb8df6906c4e3549bb37bd1e451b2bfb78a836260b61c911)
(pk 9 38 0x9d168f2dcc2c1cea7b259151e926b54c078a99d7f213d1988b55e5b308af34a91f8bc4ee78687d817348ab76db145eb9356290d8b1e9ed0ed7b9c4d1e75754bf25ebbb230dbe1147afe04479e8bd7f43b9d175e9ac9f4b89ccef51f8a96c35b60ca2d0e87d6e3f7645aa180f2fafd1990b2daedb774823074173882eea2cc8fcdf82dad65983bed963f42f436d97d27e6bb3f8808df0335bb9b5dbe8b62aa62a8a2da677a89455dd0d7ab2cce0eedb47a1f2e1889809a1e5939a9302bae1c8a19279149ce2d2e71501659a7ed1e7506c93dbe1b33a867796a8f326ad391c64d9d49d19b2ce68bfd6db5c5b49651b075e90e4f45c6539bd49f4d5fa4e9d57ad715af529d17252741265a5f68f151a7e94e779065cde17f1b77f049e97425bb36bfbecde7e2207b0f4393aefa11f67375496e76f93efd63a77af22ab6354df8cc043f2d405a50e6f0de87412286c9e87c58d38e33bd96225f5b6972b8321593))))))
(br 98
(pk 6 19 0xdd0137fba1b4924b6cdd058fef973bb211036229287990345f04767dd90ef0f02e3fb5a1893a729bad74f1f28b374a7384dd7fd2e53844857eb66d458dc5d14f75df2747f49cb)
(br 196
(br 120
(pk 9 39 0x59be23063ae4849029f2b45f7a702ed2699df693fdb60b11148fc67c2c46611fc37dc292331fda48445f71f9d5de37c7f379c227cfe8bef4ec1ec9b36b10481735b04de729461b1f9bf24524dbbe7f8cdea8725bba39d4ec9345f3948338b6d0e8bbd4d7f2457cb9360ef191af91f9ac1bade0df6df2c46f824ff37e8b328bea5f0135be4e9dd59366fec8613f86b8452cd93572e99be3339648881fe496d626f81cad286d388f5062523868890b736b10decd8cec4bebf5d994e8773baa0275b36b764cea6fec868875c8bce9c4486294cd63295904bdee5a33394f6b72b81009fcea4dfb480f7e96a539be552e5638504662a831cdd920b462ebac0ab72793ee178c664dd88bf6925279ca0575a0d21b464b2377e9ad0e644a8af973e436b7251f90b468323b78fe221bc5482452fdd97527c6d4b9de39da40ab1158d5b984d6cfa5c663ff09d915ac5a319844df0d9bc7f4a3b2332b29cbe48ef99dcedf1e9bc54c9adcea3d02d445e3685380a0b5e2fe119a5c119216060cd91d9cf66f42925444759daf2b8d57ba6a99843c93e3f22bc602366b119b3b3bc9f45bab157bdf71de41048cfeca7112abc0798293d7a52e2b2b9826b0101e33398a9bd9f3f3691055666cde7e15b4c93fd2820e9b7664f60e7fa1250f7ade9df68b979fcbbbbedb0d37d0eec8333a8d0cdbda8b6a924d10cf9b6d2b4d66a5f7493d8b233e7f888f5f72b8ac8dcd67b27cb5378ca4a57a96c1595c68cd936bda47a046d3ecde4a7f0fe2a025e060bc3)
(br 111
(pk 9 37 0x7ea99347a93ae25a5248d7e8cc12eb01609bcd632194896c9b668a4de7128dd61f80a56bc8a09117cdf7166dd67b01e4d52fbf59f149fed441b93d71a1f2bac524de3212cca97cfcc8ab1abe6f0d4b93d9b0cf5af23d492a49d7775f9d82336e9ae364b41666cde4d04b5e3319154883fcd825ea5b3a8c8a8cc687fd646e6b608169a6f1a5faa77a445edd4926c0c1a7cd9a6f35bf596565b638d8238bba320ad29c69adcf3e6db695e7aa52e706e66cfd25822093e72809de09738c94620bfc9a1a467cb4e548cafd567ce9cf991da897d52fa2fb6a886e9ac64d93eeb19489fe9692c14afd22b7496896423f378aa5cef06d8225a44649ab13524db3e4e9ac04853df9ed3ba5cdfb05291b8053d05a8b6a92cb03117c82a67023f6b13f425b51afac9bd229766cd8518fc96d780f54ef1575844ff4add39dff54d17c36b18bacd8cc7e116b82c07b148a4d9fe672bb7838c8fd8a9fe29339e806d71ebad220c5d63d0126e493cbd827f)
(br 151
(pk 8 26 0x283384bf7fdaf2d92e2f66c0817589bf7772638504f4019cb499cd6611b59af52d466b10469e3f0a97e7b4ba44fe6f906418bc7acd90a059a3f37ac72ce21b1bcdd252ee3f059bedb5d58172bbf5d6e1608cc05627f856993786b5e6fa0c11b15ff6db040494da3d2721b7fcdd0101ef937cef58bba471fc4a2d4b8cb9e3786c7e3fa15beb2d839be726c3046ab41e4a737cdd4a0af5742a9e46ef1adcd63bcc3cecb05982053ac1bf43305a0c65ce03b619693a90a3f23b9d9605058a9dee16f055fe4d9fc4405f3815d6c11e8bc82472784d7b4db69cbba5301e18bd4df39c3160a447a03905ff7a8a23f5389bcb384a926c7e348414da4b328d626b2691cf677b2c163f9088c9)
(pk 9 40 0x10be5d6fbb34e5149be9126b5c913f8fc663ba6e8d6ba49bb92d06e337e9a66fb24cbeadcf99859a3f75908887a913a9046c162bfe6155e6997e5abe45ed28b1f8cc3dc89fc75f0b5c7f48bf4d37fdf26f8bc7f249d091837080b3e4dbfe3fb050484453ce137593012bb4b5cbb9666b37ce608ce9c65275f2b11fc0fd4ead1fd16ef609f264736f19add3bcc232c936d3b07bb3676471c62a72946eb45f7eac40465199bd72e782496bfe9726c4d8cdce027f14e6ebac678507c5e3f921b1ec66e7278fe3db9c354eb71becf817664f8611fab47f1b06f08a7ee81938c1a9e5c1a2e4c8cdba8be9c92d2bb6daee14ba59362080b852e4db24dd9ae49f199ae488a50cfc20b34d72599bc82d27a8cc19be0b506964a4728c671fc64ae7740a7fb264d2aaea5c2a5efb8ba37d2bfe4702731486c384ca9c7f1e92911bb3e71be7eb126c37ffefd1fac4b36d936426b92c911cb))))
(br 86
(br 103
(pk 7 30 0x24404364a1a336bc962d9286e0d03ef5766e78caea8fe6f395c24f0558674e08d4ecbb91c2996ab92295134e2ddd2749e2901110e50b5b695127496ee87d73d5d7544e6f37ec28f47fc34af62bfe74eb75cb841dc0dce335cf9137cf99bc662893c732d81b365fbf6497d)
(br 120
(pk 9 33 0xdf0d01d174a428f228a8cc518f466325711e3cce973acbc6c938314f9acde02e57c52d957b6d69179b2f545d499bc7e4fa55b83114a171f92953f835992792cb68b0d77cdef5538df2a3fe5d8e9ab23ac6b90c407946b13649f45c5e8f7c90c18669bc6d28a88b2af1be4df90bee6986cd60ee3f7c44a2a2c9ac7e1b7c4decd88a2bd55bb460eeb19d485df2095105c527f117b14b94e1af889ddaea8c91ca37c90f166f157e90c19ab110fe8b0654e1a023f92c9ff13e21a32272580a4889f327c66a9c9e1980b3648628b9f119834945324ac9ab33b9e7534ddf4b888fca86f84cd495e8fedb437bb4516da92e1cd75690ce9db4e7cdcf356cd97e5947fafbb31783c96506e59a770772d4668727cd94b8fdf2b720cbf1743464440d1e507c656bc9a0eef8a3e4bb45e8a7503)
(br 58
(pk 0 0 0x0)
(br 151
(pk 8 31 0x72d7319883658b42996a2a918f56caca537fcaeb97384e428a274e644a871390a4468af7661a3f00fb9f7962bacdb49d4177de327861fd89c652fd7a834a3f77c9e6f88bf41dc175155f199286cfee11c2411ea9e497d3843292cd5bbb51e3f9b681712c972fbfe0ee32b2c36cfbad1ef91fddb0ba0f975b4e594d597a7c64a432790737ef537c9f48d72ee86ddafb0a9088d2f52bacb3486479faca83e4110bc78f43683012becf81522d7be5536236901e2a717c48f7af520c9cb31b735b6fdc5eecc9d39d96276181acee17a89c369ef77356e79fe25d87ce4165bb44e0d925996a2cc7e22012497ea727c1dd72974af7df8231392c22e17a92cdf61b4aa891d0ba3)
(br 111
(pk 8 30 0x65a59cddd47b9c88cd62f229bc363321f04bb52455ff1119129ec5173daf491b4ea67138cdea5d50d48b141dcde3347e6fdb522851b373dd5292fbf177c4711dae8ff511d7564f139c5cefb25bee57c543c89c0a729041dc965f49e4d77cabf898a326742e4d37abe111f928114a44674ee5f486f96bc8a288ffb4eb17ac47e1120c5bbe5d022c555abe7537a2ddf364a485173f922d74399cbf2786a53348699f152196d9a2a338a992be910df88b9c9671cd62bab278197bb975f7153fcbebf5233525f9ac8e6f8fe4e88b147a4f2dfd96abb36da00fce021119a9360f209ace566c5d289225b34ae4fdb4ddd0e5b74cff3e6fb39a50df7eb14b6e780f67c65281dd5984ea057aa6a974292e025edd)
(pk 9 34 0x7f8090a7af94a190f572a765f8cacdbee7f9ad6e6f73daf05f7ea5c649409bf398a47e2533a3d726f259ec6592e8dff77c6612998f496fd8b830f49e7b614a896513b6d14507cbe837164c20ee02efbfe1aeaf08521a2152a0f97d34c5eeb33f101e4f84b8f45b5cb516d77fcde83e3f65ae469d4ef461a37cca3d290bbfce0693dbe8b09cca07d72429bc5e8f1b3e2322901dce2a3d4888e82373c0a091790a3cf61e93dd6290d526545224d33407a5ce2f54ae741f0dbfef9e166c6592a728c549049e1749fcef53642901df12fdeb252996c7e3aa295393c1496c67a362904e102c293c5e4b252180f35966912aa4c25cda6fc7a4f2cc36fd2d92c8e594a37c8fdcfa31da5992fabf5f2b73563f72d6b2bc9cc365b9396efa2e427f384de1a4f268fc7f1cd9a369bcd68f3f32d5377629a93c4dfae404bf0ba65d99be8b90a2fc0737951193948560f7666fa2f252a0dba35a2e918173d80ee7adcdfbf57acb15035f64547ae496ed6faddce729661bf7eb7ccb1d3794613d4e4b8b0c9bf1f86917f116d40fbaa519bdea3706094c8cc2fbd49e1be12fa0d93cfe10b0eeb0d0cac4de4720e9dd395c9be2a2857668bbf47f4a5f5ba420d213765c3795a95fad7439edea7e9fdff199ab2cc523f219229fbef911))))))
(br 40
(pk 0 0 0x0)
(br 66
(br 151
(pk 9 37 0x151129c538fe96f770d95d25150bb5b429936671fb4675486544959f16d756d6a5d96db52348b059b3755f3bef88badb4b8ca4bb41119495e52223e8deeec6e4da1777df28783b81c21753fc785219df1f8baa18c935b680f7a930baa28ac4a323af51e2b5622b439d57a6f111b5c20b27a43095da077c807d21b97c6d2b2cf9acd94b9be0bc3af853f7507c19493a8257a22c46572f47a8fe12b27e636b0e1ed683ba5d145382c225aaa4dd55891cfcd7ad19665452bc9b4bbe50a08b84a7759c5dd153abe203c84093389c592cc56d2426f1575be203c7a75c36dbab48636a46d690a329765f64238ccd34a8370b7734d588aefa86cfa1748971b35794291ba935e869b360f4e47e068796ca595dd75af5a5ef13b5ea4d430d92a1773ada9be0566d063d4eec103e8db6b269d02cd6571fbac1d50f4b0976baf0db6804ad8a6faf4c31fe48edf882cdd4af2ccddd9f2b8da05df2e1cd6d393a59522e5)
(br 127
(pk 7 33 0x3f80c948a2c07418fcff6685d478a4b62242996a54b6cbbb1bbde330fe164da1cdf1aec115d28f37abe2e86a1c44294e8fd9b86b900e3f669ff29cff38bddc8dc03edb5c6fb92da8b343794672a1f35b3ed7a3cff43e6befd719347f3db5c7e2ea4b0780b6d34824ab42bddd35c34e4445ec9a521)
(pk 9 33 0x599da5ae7339434aa462c94c22725b6d9345ce2294bbe40dd1b6d2238abec16149d2db46cd3a73e654a447e33308a7e208df2709ec340648650f12d4901d0f0771959b7d8ccb2bace287308681ae0f6d0eff9c4b5759ccc39af5274c9d39bd722f01f8a54b92c368ce2f20fe49e08d2357d2eb76d9fe4a05ae5b2d4e6291fb34d184503b5a6cd0bb04cd2977c6b2eb270674e5dd24451745242bb2c9a49ffc72cd24ebad9363728941f48c6a83750d9b35823194718ba6999dd52d4525b256d95af52b539360757ddbe35ff15a2cd348c18fc16429238a49a32b9c52468a5e36d90f0a1ce149194c2cf8fd9a2b5259adb439ece537e1e37fe2438d6db38bd59b0601f78dd3478e21bc26f3864994a1f8a7f881777c84561bcb0ca2c8bf297113ac22ed3e25290d83c9b77c855e93a68e2cb601e440c464521983754367fe8c911177c8eed2d8adf3964593d06e1159bf4bbb4878bc0856f899be4b694963f1edf114c790a2e7f0f5ae16a1e6592cf89cd826f19a522908aa3daf9a08a489e2975befe26b1c64537dda4b43d1e4466ac5e0921379f822a7632c10b5d604db399fe024a9143cacf90bd1ef57c8ab490aeac22077dd219355f42e4aed0563c5e91089ad21928ae329feef9addd58d21936f79513796c547e4b69238a61e4282e6ac5ea3dda4aab3b4baf7772f84996548924224890bf13dbb4b7351791dca2b8f4af90ac6e565ceb6d2ca83ef18795e49ff12db36f947a1776a740841703aae2e7fc3)))
(pk 9 37 0x6ca1e70e6bddcb62f764f880f4590a297c9651c2cd217cb4be28787889a6669596cc23308705d4ec136592608ddadb5ad26d17ca3198245e2b7a8368366a1c65b6b04528ee4daddf115be444c2953ceee6f77c05df119774b6e766b6d28cd92488936eaddf0d8af2c06545879096c9b259202cb4bb467096a0b128f44ee17c96cd926c851e0b926fc44ae4e13205cb8da08a48acdeec8173fddff8b2c1dd2319894d7b36920b2cddd4b9bc4529befdea5715d1823839a90d9f0321ed18e28782ef7706edb5dd57c398bae7254b2ba5df2fd48c9f26d965fbd4b6d1804ce326c89c87bb2f8a5c9b139b22b37bddd5d2ba5195e33aa49d651bee09398cfcbdec13e27a5bcd486b8c6d67c0c178619bce02429cbd45416b95b11d01e2f3da536d8cce715019ea0c8a46e117759f4b839a2f9fe85d21a460dc9ee79f37fd8adb50f95f9c6528bde31459f19a5c0c4d24757c126f90a919073e6e76d8c9a62fca77fa4337ee2fbf06ed79b285c2eeda92e7b3e952ef51105e1b740af0f924b60bde02538377ca5d72cb6b4a893e91a1cdd68c5b4eaaf96cd1a1e5514cb493a96c9652e757199c9b0f2912fd173f9ab)))))))))
(br 68
(br 104
(br 180
(pk 9 37 0xc2bb5d91e9ae4a1e47f5e9bc7502b5f9a1fcba3546543bb431f659391279486a4dc72682474bfdc20b7fcc754d249a90cd31b5fa09c950ec549d39a83e1e455b698c6a0350d31a1f5db46f70a61e53114a46ef92c019e24b215899d4ee3a932fa7e69887948d5d77d5f75416d1ba62900baa54e18b6bc3d71c528bc30d5da01a1c1b458a254af22e8aa577dc73aba64b7398f34d5a3e1fe6324a2ca72fa3551ddea5af2fdd3cd6d389d83bbb30a61a8fa622f5db46e380bcd47db4e2766f6a214d9da6232b5e90dd999d7aea98e5fbb48ef57380b8e6d835fee773ae3a6235571af2bb3563d6fa87dff47c663506a5fadf46f773ddf6ca91e88474a368ca7765ce4b4e81d9b0e790e88a63e0ee559b6e743e2915669bc7f07e87cea2f153d946471fc0dc2558a64b7d6bbba2b928ba3d8b0c63f8ba923f29cab68e1f5593029c371cfe21c34953c06fb64cad71d16e73181ad714a1cce6f356eeb0ceac998c3180cfee7576354548e846acf)
(br 64
(pk 5 23 0x1c22b4189cea676b8bc575166a443caa829ccb0d56f29897eed2acc771d0f10f3235)
(br 132
(pk 9 54 0x9e4a272a23345b9c56af39dea8fcd526e7b260bdd61a64eb0d4a64b02e2acf48c6627458ae960d3137a3ea728dae5d908c8a71eb8ecf5ca46988cabd37b45934595865762a8b0dc8867f5a3f48aa1b71c6aed19a2a55426fd233dd1f28c4eed25488bca9cd338b5c709750f66ac61b4f6bca376a86c9ae53147dff4e5ce643f253389dc723ac6352f20399e471566b263f21920d4d6412d545becf10dac6094794e91e93182a4d768fc1209347e978dff766989d59b45a1e926375908f70c4f05773a54799dd67e6711049cf61263297e2abcbaa276a4d7277735675488bc34960ee9a97983379b628b9deef573d4e8864728ce514e1a7291c9e56ed7e994fabd1981ce71b14cbc66b19aa63f68825d64f38879cd57cea05c02eaa4eda9ab53bf57a2f0d009d39580b95526e7a6aed48dd82b55c98eaf0894071b6b5b6915d8ccf75cb9e91bf5da2f4a67298ec9c94c43547c2af692096aa71595ce5154abfeb93a99348d483a62bd34c47589f997dcea72c99eef5254fa3347c13adcde1ab8a4413b8ac49a332397e9125bf5314a94c559347d2319926312c847e36c65930d4c724c99576aedb55d6d2639bf0121a553dd5e4b4f0fc6364cac413dc303)
(br 52
(pk 0 0 0x0)
(br 177
(pk 0 0 0x0)
(br 184
(pk 9 33 0x3c1b84c9f36baf47e87abec17aa3d4e1289d1e920260dc282afa9c0ba9360f5ea1e1ea1e16709ee02a3d0ba09f9a62d695135f1dfa63a1c0d633ba2e82d7abca3c9e9205da30aa1a9c614f9809ea50a6fe6a9a17211827ae175b0747c198e9176b5d552188781d6342ebd4d485a357c05d6872fdd53bba627e690de331daeed2a0f5a40bac66fd211fb8e3539da522f523a3dd50d50f16478034d6889d0e0d80d6327a1c530f71c0579329f466576baf4032529c965f8c80b5c9e55709ef243f1577d0e4afe6e9bd4ac6f57fdce7755515e92b902e4b5895c531690c17ee744f0f688ca3ef2292a416aa1d22a4a8773a2e9ef09194ae031b4034991410113c0692f700c55f61e452ed738173dcc77fca974f0401e08256e4f015ea2ddad725551a98c71768851e2a5f8258223d5d691ab8eb12549258cbbe87a4315808198c31a44065553b36e9e181b153218d0f16329efd863d6b5313dc6903027091b709ac85a4eee7e6b928d3575562318532591dc74a69f466d7836b4521d7a506efa15d90771cfcc652add36b557bab498b02ed1a186349e7124f120c0cae5ea2c530ee998dad2a8a8f46acf)
(br 168
(pk 7 31 0x4107b933f9ddc5166c5386f856e348d3bb9d3b6d20e28b36b199c95ea4c62169834c44798efbc30161a8709693398e633a71446a1fd06e105a4c5b460ff0f43abe639ee8f8e1318fee77f348687d9b145bea863d19523589cd636b93cc79203835c741b5c162a4a87758f62d761fc6343abe1ad731d9b3dc077a90de1b4621ee133b8e3d6780e63aec163513b6da0b9ab)
(br 163
(pk 0 0 0x0)
(br 220
(pk 8 34 0x1c2eb02e04aec5e921a4b47dd6e7093395e45f0f1fb9c0b90a460ddd5bded15da5360a453c73a0c163f8792d1642a5f5267531ce6ef93c24fa98f320dd22f7a4694c56635509373c31a5302e4af51432ea97dad37e6ee0385378dae1e5499514a6c1e43c23f89da17439d496bb67b365f817b847f153193d43159ce3fb16487d58d769106eb1550388da4a1318fe3d1915b3c82276db4d5e4c9c9ec82c98c9addc28b49318fecf73c44abe915d99c3267f3d1782c4f491fcc7766ff9773887921129c1af56360a4b87262887d2483b9bb93ca44ba577398d1f550c60ee075263510e5d4a7a30249133d764294ca8b05cf77cd67b108cb46276732eeb144378d76b90d9d5d99abc99280edb50f0fa6397e85cfe91bdef524b43e1a43)
(pk 9 41 0x2538c8c6aa85dc23aa661e598063241dae029176a1f3fc66bd60f3b5a0f5c2f56d91c1631b97cdfbde755574dd99669aa1f6b92c046444a4698a5366d16ed920c2493fb9c6d4c466754fadb87a1f556b91d35608c6ed48a781f53573818927f39b5c349405357398c4d466f29ed6ae3526a1a537681742e3503555154fe91a937fcc766c83bde8be05c978690cbf4386c29cf463608fe5e5823d50cba9f549b07a1777c96cf58dcf03fc7b362f6ba486aed1b7230374d547bd6e92efc2e21e92e742efb3d8fddf05e15cea6ad192d71b6ab973dcbe5f863418fe85c1bb0d7189db5a5aae7b6ac75af19bbe0b73ad182e8bea9665e50a62d702fd29340c34640aa9b7d678640bc2e49028b5db9e3576ac6a1a452331d930564b4e5d36baf49415ef19d70ab1b461e8d49a3f1af60935633d9fc941af3911a97c17ca93e6918687eb713a9c040d9b07f0115e143548c67a462d1f830a671fb420e3c07851945694ca927add2361b69cc76bd9d9f358dda0183ba5321011a8530bc06c30f3226355fbe8b6d))))))))))
(br 114
(br 126
(pk 9 31 0x326cc3cbedea4de27215dac32523b44bfbb48e4a06b1344a733956eb5fd0633151486859dee38d9214e61893a7298e2cb0455215b32d55cb5a4a2919b031573c2ec3a4be5575b8e4a32ae5fa7293a638a517620eeeeb48bf90a915e9c78bbb7699d0eeabba01a465ce65536469da638689d2e64c8531d7f3fb1452736943e1891754ab7f2fa63bba2e868361beaf4eed25497dd994673608a4d9332b26c7580e5f8a46556d127957c8ed20a89cad157d79269d52e473fc8a14174079171c52337f095d6e5ad949e4d66f3945232bb3f95be4359b2fe253d8563525f6b8bd62db13c893c91cde6c89a647ed952fc2348cb8e47497dcebfe77ac685dcf178ab15d6c1183a47e2fbf929fdc2bb0d3ddf23d92a9cd9039229c9d2ae3d1f3ad82297ddaf0d028c81a4d379510a6ee9c4d373d6378da2db25b06fed26cd0e923f036cafd47807846d593574bbdfca70180666f4e354b5366db3650e558ca5cac9b2aa1)
(br 111
(br 133
(pk 9 35 0x1c429bd465da064569d7ccb86a1b7bcf619768bbceab01276d7ceaf791ddf55d16a2410937fda5dd2fdd50a51e2e8f44e9150cf6b187d7552e54b5def7da6a2a6a4363250cefed0930abb409e3daebd4886aaa756098e6b73c7919431d540e24aab04368794e947f817f79229a126ab756db45576a86f935b9ed77bc8e1a9d465766c101c24d499ab6da54593d12fc1ae9fbbd49bce525ce6638a405aed24d15da48e0573dff26cac9ccaaaf824d723c8a6a01b78a495af9201e0be44175a45f67f8a4ce161b0ac3f1b494de54ddc1ddf22f0a52234b1d2852916ac4a5ed7c90db263509f0d4e7a439b4bad8e879fe9583c057dc8923aefff385636929ca5fb5ddd20b5937dd8eb6bc95cbc65aa919bdaf06e037d98ebb60b261fe950fbd40ad243e5e7133b26731a86dff0aaeaa1f4b34cad39a479cc18799bf81b91d5f4d5ea7bbb3275f63f268a4ff71cf792934064d8fdc700f89dfa2b7a9ab238949f5e8cdf2d24ddd9b2c9b5c6a5399c932effbbe14c69927fa5c5d57ddf1489c7e670b04ea5697b8dd6ba44ff0583baeefeaff38063ce977b0191defda85)
(br 119
(pk 0 0 0x0)
(br 115
(pk 8 34 0xdb8b86c04e64a6b19378bddd43868ccce2501c6407adcf19cde7b73df7157d8fc52eb60ae465cecd42878531e008df22c6ed64b551d6ca74e4f234e9aa7d1959a14dfa5dcc735b04e229758c8652b5eb99264ce2eb06e90ddf42ec174c9d7fcd32ee6b195da1f12644c74d4ea85c312a86b4a864eebae53eb479c123dae4649529b2614cdef52ef8bd76ffc78cdba2577cf7588350edb37457ce5a9b2e78bcaa923d4ba1e6da1c663242c996a83bbd4a1f1c6d26f17bd5cf77c9d8f138a8d9aecff2510929ebab237439ac362f13a1f6bd6233049de6e8103)
(pk 9 43 0x2533b446605668bc5525a4deed08526d896aa770d6298483a2e8af32fb7d53b64cd6bd691977c3fec5931498e41cdfbfe59aec652d257231cff1977cbbb988255214644290465e36db07984f10770a691a7d66d174d41f2cdea0b77c77b6ddf148ca55bd4162b7b4578bc692af9df7e4dbfe8bbd482428ca5877c6d030b7660dc69db659b15fa4eb5ee993638d76292bcb92e32e7c73ecead2bd7dfb6545f26c9f077628b241195352fdd5274c743ae4de2f29d956429c4650e6769c9966728bfdd8cc856cadf4de0ee6cbb3697fc719eca245e6738abec994694df8682cbf954ab9739a7d0a6fd45c2386a5720baa74ecd8cae9bf4d91656272b15d66f3d0655c961aa56ca0b6bc0b240863af26c93ecdbaaab20b4834ef23a44947e126c166d0ed2ebfbbd49bce545c15cbf4aef429d9bec66ef8f59d90a750c83720b6a750149eb26da210b171e8bae79bb95caa7bb6a754b99df6af93eeec8b06ffae39c6a4b05a1d7a5abba6cb480ddf31dd5209dd3bc15a3f639cddf2582d55d53bc679dea6c87b9dfcf2e5a8059a030fd2bd387d27c356bc1727ee6f395ea63dba738cddaef9de3f1b21))))
(br 151
(br 180
(pk 8 24 0x86d2e63b6d0d3fc3f86dda1a9154d1f0596aef81b0d63997ba46d681be7059ce3f63a9373cc25a8fe920eec1eb77ca44d64bb6d24118e30c4849263f38ac3673a45b67fac4567f32efdfc9b02e6c8964dbec31239d576e383dd5e7537ab8d405b795b34363f2486a2b7dcd5aec04543634b729df65733b444edb213ab8e021595c04dd6889da2f9c46ad950ea1b340e8f9b2afa082f0df91958a537a93aa4517da2e793a6b5d835a5765d9f9ec9729ce9d289c5dd4633ce6cbd43f06a545f7e8bc54ad4e4850e3368b8f25da3851b8a88256999ac5e5abb50e56ef)
(br 196
(pk 9 34 0x3746407aa8793e3f9222a87be5ff1fef53dd2333a1e65c743ebb6d8cd3e8fefd394b51f8593a4d8258277ac458cbbe4b7388bc086cc705a1f0c576e16fa6169668fc1dd0f0ea2f75bf5621b70b6dea3f2232b6a6a6fcd32395a519e2d26f7107b0f774e53799cf6e12a5abbcbb25ff8a3c98f94bbd41656b26bb395ff257098edd379d482325afd3c4ce1b609925d763d5b8cd084b81fe4666395a4ac98d1a89b29c969764d233bc4b4baecef0775cb5a4dac64fbbe0b3fdf232914d4832a359a155b89b43cc7259fd5f7c9f327cd653bbe4a66560fe45a4de56d046a4cac952e38ac7a4a346445d25550d0e234aa6b3dadcde47709ba1b52815f74ef9b1086a63baa671f84bc1199ba0235220d5548ffe1882d9312869cacedef48b5e6f418c7159fc3f8d99e71c7257fcc743cfe3ee2ea1eb775b5e0b258fc0a7bdbc94fe66cd57cf7bac591c73d37a548f3befc6382dc2af8abefd9b3959a26a6a2c98e94f76e80f7074af78ff9d62c153909827571c9a7b2ec7e4b53909ba9cb446c9)
(pk 8 37 0x13a1ab9e9aa1f75bd5daeaa1e8faf23f174124ab16d8adce126db52187d27da8bbe6c9d50eeeb84365f834f99d43f37743e879ac949b48627494faef6b5ef0ab36616bcd6474eeaf9ba022bf7977cb338a8633ce57d7a05769bb24c71b435556081a9147a462768ee6b486ed77a171fa1ed6a863d60bde1067ab72b30a44f901d82a75e87a4d02a1f6b5d5bd4985eaf7b97db535b048eb19ed29bc6c99fc9dca702e42d6d6a287d0f3bddf526f960f73a6b02aba2126eb693fe4b29d2e926382d1ef7b04aa1e8cd21a1d357bc350289d9bf7e90b44d68f0d8ba15a3cdd496a201f3f34e4a8b9d17e944e15414f50f779f21b256095456b186a87a0ccf393694c47928ca5cbf26cd46eb36328f2a2488d52982345f7abbdef09d7a4ab1abec1c55547fb1d0f020da0e6b6dfb9bce5)))
(br 107
(pk 0 0 0x0)
(br 208
(pk 0 0 0x0)
(br 86
(pk 9 41 0xa5f72aabe27214645e413659aed47a1dc70aacd1b4de33062f4390aed05f7f21469b6bdb84dfb65697aa3c6a46e08daeef9223fdae3d57517366e39b23521bb5a59adb192b43c7e3300b4b6a8b29d5f159ec9a5f8e38cd76f514409ecae6fce514b4b6aafb847e5f9a45e5fb864985ae2bbfb6537bbe87479fc3d775cf12ee7aaa1c6d47ebe6ee7d945aec6ed958af520ee7289da5176dae1214975cba6c533b7d3d934ad09b6e6b2154e05dfa3ee03aab6d709ec89bd21a1e29cdd3270808519e2eadf2ea9bf2d5c2fd6eba66a56e01d715178fcf79125a90c4b27cf730aaf3647fd62580aecc9bd03e56bfe2714a5d0f39c7a290ab66b75c23287b9fad2e6f53a1dc73eeed45a1d76879bcff24365d8fc6ea5c6576efa537dbd4dfc1193a90d0e42b841b96a9190429f341535bec3671af8ca477f13b3b2d482873df5b1bb657fc9b6937a7d0ba6b4b86b7d274a8b3b52620a1529b65769bc7f13addb64db5c366c8325d215edff2d644ac923d15936fb1796abd6ba3ed64826c94657002e78b5d9ac6455f6939a6fda5cf6b96a7b766db402bb176045632fb9eeff8fc6dd7b5135997db6e72a9bf00c9bf8013fdb4e94cdfbf5ff71cd651bfb9e877dd22038cdbe9b2af87faec9b5cbeefb486f52db45707477196b26b71d22416de6bb49d42b743615198fc366bc7e2b738a85554df8e570a2c5724adbf89dda873fb651a832939a3fc7a5)
(pk 8 33 0x2ec0b1bae5f228d2db2b35faff9bc4d8f40fb5947c7189d0e9771d0f09a5997e4b6e96a97609bd1e879fe49fe830fbafe3139bfe7171c5eb917557a5ca31c68b6941814579e2d94b50468b99d930dbf4346a493fc96d74586da455769195bbe135aef70a62b7c92c11b6548d62fd33a0d16cdbece6c9a5c4d6943b266f7552ea716614df24beb0ac7f3dcaecd41a1ca713bb4df0f77d1e7580e4b64cce8b4194e08db2a3e2755e7)))))))
(br 110
(br 126
(pk 9 43 0xbb324b139286d24545265f53b194a35e9b34d40719bb4ce872b058ed05a0c0bd6a183757c5d3c4c285d822970bfeb92d41dc36038fd16333fa3e70cbbbac31d9418feed01d163deb61956294e9366f23b499305f78c525dd16e39fe3361aec9e92f520ac6b0c5ed22ecf6a71fc0586d246eb74d45e82ffa2c0d2bf520b14fdd274c93698966476db7f3b45e4a853847f6b8bd76636d39cad136d0f24eb455f43a5ddabd3b4cdd90ac631a75695f74d5dd1d40760bba0fe027fa7d2d4aca71a7279398cdfa4d8afa6a7fa17609463491c1936331fe5daf348fca70da1cc31f9350f1aabe49cbd560f06a47ea5312cefe8f9b20623afe082c997dfc8e7f4d45414f7feb18da3a57668b149a7887905e0768a171f8a87d58d0e9aabe0b18d83dea5315b9677f7fd855da3e6c819a429c6317431492cd637a9bf817077364aa35e9db289db6d47ce5e14e453f65094368a48baec909ca7b33b480db680e298f)
(br 196
(br 151
(pk 9 39 0x1b1571c6629dd67b1e8fecdc34e56e2a55f144fb3dca7c993aabc9b2d4c3eebada88892ccae4d0095063c342b0782f0d71d4e7a013f8660d396682c618c67b8d058ff0f970a7211a332ab4adc42cd1f96a9cb4a6a32b741b593f34c50ef1934bfeb48dff6b50bdd8242b1982c64012b96a3339966c1192b1b4c2f1908fe38cd6cd42efd05e193ad6a789eb74b88532654beb49caabc9f27412355ff418bd6e040cc1a5c086dc72fa6ccc2d7abe4a6f6089a2aeb01c970c9b1f9fc411fc5e8301257abfe5a8256e5f9eec9aecc635037041bdcd366aa642adc1b95c3ca1f2a55f268119905a50ed6bf6ec47459274b5058fe085d655d7d95d0632615b8119a7aaf1ab0794e9f53939b74192ee4d34d0e01f2233f3394c27cd5f7593642cd78f0c049e337fc7e18c731fdc72cc64d326a1dd67cd63c34af2237093dff4baec18d0a7ef737755ec12aa0c262e2599547a4adaa5725e189a69cba720b0141982649b708cdff1eed24a3326a1cde429ba83bb277ba13bc199619c42b5d8c6c371da52e4f268d0cb782cc34a4e9363387b07f38331b66a5c95ad62a1cd26f2691c2b0f2952bc0ac51575b96b5ae142effa1d233fadd760d8daf572d7591bb078ca95e6b55ecd4eeb743a9d3932616251995436eb2235c9a646e85cae0557c7e871c778cad61bee428d46b07a460b29d83ce2539abe4f02908a8bc1bc2fbf29c7182faed9ae76ec9)
(br 121
(pk 8 29 0xdd0ddc66358667375dd416da08d396b4bf6907f71c5694dc26e825fa829c8235bb5a5f888603a2cb53891cd6d23fb170bd4c2989ee5f90e3fa07da4a25f62f2d510ca3c35b8c3413dd39695b9461fcc9bf6b5ff27c0b814f26cf1b0c84e24d91b807cdf82302ed69842eef54ac9bc64d23b5a05059a68326d35190225b7bb1b302ed6b35b56897ee392bc6b734d76051fd172e0d3c330c661d10d0f4badd06f7e71a8e348dae21eecc120390f080a19da6f7352b957d313e6c99541ed2e0237847f2acd251a952428cab748c7092ae32d4d3028bc6a0a8bc6b764db5a9197e9f4deb73992c85ba1baf71ff9c7e3306a32b143c398d6b8fe4acd19a097d26d3948cbf7a8a576e78b57)
(pk 9 43 0x1cd9348c35d72516dd0356eb05237592d2e83459fc364977436a722c8b5d8ac9692dd4b8232ada243a2cfed729f9c611fceee8af7dfbf5ff4ee9743b482b4181589119e26eef1bfe05c9afd308fcb5395a5770f637669663305a2c0967f928b4bb87aa7121e46c1e599bbb4aed9a7ba0b69da20a99a1e85ce4e9ce327166946f533adc5d0593e4d64d160ff58b34bf75bc63d37ed6baa4f9469488d5f3560b3a9a60526993835ba1cce04550d574e24b168af609663f1784a0407179666678908bb458fd6292979dba08c6982cff22cdd3892999ab57c9d64c9f3ddea1549058f5a41e8c9d416545d8335604844bce7f1aa7936008bcffeb1ea33d64a4e90730b5ed10d9c4d647269bdae3f14825a5931cc049f34c0a038c15f8a23d694d50b9d6288bdab34c0792ee8d5ff103f1632289cdaf2fc856bb261a9dd144bf5748537b27a5a24ea1085d64ac102ac49b0db5e6f6be960f48d6334f9c7b7ab040a2ad79bc510b3fb362ece23f39ac4bb82f9c923dc9407adf7ed7b8e4ebfeee9bd72bbc98ccff017dd69a7f82d7682da726da2065e387250278834a3258b1f80fe28a8d7e2bd2570d02fa5668fe4bfeee88b7fc563feaae524f71ff9dc73f5a4dee778eec6addc3)))
(br 180
(pk 8 31 0x18c3de9356db4ff1a8ba4d764838de949b6ca918794b986874e52455f7574a374d357da3eec9d52e1a21f1a95cea4fe75dac56e02e94569182b91632bb49e72ac71b5a538cce695ada9f4c20b211548c1dd5d6e8eda9986b7493797e944e610354bef16e6f1ae14ea2a079a76a3e03297e056ee38c695ba08d0fb7d174ab76a5c7bd29fc6a74ed95d9e89ab1a6b8c17c4e2a5a99ce659b8e717a86d2e9d0397d66d93)
(br 132
(pk 9 40 0x992cd29c1189c71946ffa1e4b535459dd43c5162b5d3537b45adadaa4de716364c9d550bb1e815e8e337eff9ab57d350286b756278a07cb52ac66598fce62f1abf40b92c2cd6e72aba38d395e9d5933db4535268fce64b6e86c91ba84428368bd47e1a2f3393b164da5c2ddf63d68ac5ba35e704625c345e675525275cea74f0d82f25174bf2add566af4b519a7d7e8e31fa79368beff81737bc6737692ced0d178fc9724331e53a6a8b1c47e757b583d17d719bda2b929ce64db36af97e558ac0b92c9eb145a4f3e184add1594e8fd23fe4f4961945d61b3a8238d5ba5392d258abb59b774bf3abadee6ee91b446e8244e820553d1e2f28d6e048583d03e08d3e96aced3502e1f4968f89d9713a4617a5e4bb50f384c993aff813c4b5618629f524ac7e5d97687992231b59db153e9fe43d3d247e3770f9d549b03)
(pk 9 49 0x35d2e9cadc174d50f58af506aa4943da23f5d9082e8a47aa1bf539754169298951388fc96d16a2126ced1f29d3bb0acd9cd5f26b1485ba18e0cdfa1e2783761909fc36d6b84243ebc687287a5566ac211c7158d52e572550c1a93c05234c52e5386d7f0def4e5553aee97e71dc24acdbdeb72ba2c36319ce3190b8582b1a86aa276276da8707f48cdd3fc04324d0594e8b4ba721ab04967fac6f51f86b9d3ddd23c3550cf6272ac5d2682ddaee94e1a0f98f235e74b8237fcea2f7ae181aa1e8b19154ba97def37742e1ae150c794fa0263550daa9e46463e7709066a126c2b6d27c36873deaf027f0c634bb9d0f0160c786a1ac1e18bd543553dc076b49b6da1bd121e923d526f5202988dac6edf464ddcd5b07158fe7550c3582738d5ef4fa4f982b186a51bb543239395b9348ec13f809ba13c8f29198d83f45d581b48941b152575e94af6a283ec4655a62d6966cd93ef55b89cae0960818e3d0e4d06a946d27c71823c306ec1e5495d219ad8515695b89ca705a6a87aec9e06970af8571b968ba9c8870482db343e575ba5c36d11943c87f0a63ce5f492970d94e709af0297653b840e38d3143ebd6bf75579565760f7ef3ac690dee3643523d247e067ad280da26ccaea19ac9a8f60f2594e0dc0ba7d2127bde7305bf79df7e558d6d8f09156ea2fa1e10f0327f3f0bd4aa8d943dc21a8257bc546add29c3692e11567d5c64b60f48627268bad2ee9bbbdc9b6b43c81cd0b71abba54a1d16d44fcc1bae35e86d28a825da6eed6a3ba1ebffb9bce5)))))
(br 62
(pk 0 0 0x0)
(br 102
(br 132
(br 145
(pk 7 30 0x554f66b4a2e270d99e3f13ccdd64d8053a3d1cd62a9934aeaebede30d2173d57ac6f54799dd57393603a5c941f8ac54d59f373c6a8d3ba67b55e42fd58b6dea6364c669701ce6e726d0fc9758f78ebd)
(pk 9 44 0xb1b6c6c03ebb49693d8e9d634c4d6e75db2656810bb2159b5303860853799c4edb2d46d048186d9373873037f944ae5d3f9775397fcd6bb3d4dee74b9eedb3fe0c8dcad71cd49b27b7bdae10b7ae3dba1e1ce8f014baec0ef5c743d28b72140df2673ddaee3a2e733f269ab58847a0fe44e737fb5c7e87b8e01c649a4a6f352ffa0dc72b56335b5d6e878fd1e1b51b27a442bb352bd4b95c04428fd351745e912aeba7872bf4d69158d936966a1e7b8180b5e48c31937fca1ee3b9e42984ad5b8aae3eba49e2573344e87bd4ce6173cbf0d26aec0d932a6309137b4bfd0fb7d774093539257e82699029e788177fd310ff3de75c894cf43e4d27c919af758d5f7ab45935cac4ea4d0aadaba64158b9db6d27126b1d1996ab96b5291dfe78b7d73d0f817bb1fa2bc33cc6ff80e74eb1a6c0a8149034201068bd24de068af63ae7bba5a9669ab7d7ebc6e72135add76cd1ecb9a4689eb49902e18c84abad0f9563f8f2edff01d1e319666f4d4ab695b9a605dd50d1d5cf269ca9dcbf754ce2f5bbad221afd7fc9b1b48593478fcde55ad5cc19a58a6773ac49a6f7bc352e4280e2a8fc8523737e5655f629348434b7d2abdced1679ec831791b9bf55e4d99dcf3dbf4c2c986a3ca84ddd9347e95d7c70912099e57027a1a318d1178c722e386aab34b52cc5d0c6db3c434de6fcc2f7b7d194d5ea2f755ff64dfa924eb8e9515e0d17a444742a6a2eeb80466d20918d938f0976d1ed7e71c454667e2153786dd))
(br 120
(br 162
(pk 0 0 0x0)
(br 258
(pk 0 0 0x0)
(br 133
(pk 8 32 0x28bc0503365cbee74e66ad247d47dea4ab27eaf553ab9ea1ac605d0b8f21e81d4983b9364d692fc459adfabb214945dcf0d984eac12fc8e4d37bd452e71f9eed263275c2df40117c1a48dfa412af8fd0e062bea993eeb6bcef6941ba71714935f6eadef7dcaac12d4ad01b1d2380e6f05e5d0acabce493275d987d78c8ea996a6f7a93f167d9f86d29f6eb73c9e326f3d99cc2df5a525c287269d47aafa5ca8de8b8fc0a5f9162b2a929c53c9b35673210d894ef43bad5f2a97e06677f)
(pk 9 40 0x1a5d6fb2a827e7359eb135bb33fddd3d8686203028fc9e7573d633ddb685bf5b070d1e8dbf23f154cf8b23726cad3d9fa753985d1ae7a4345cf7243604b7a5c0a0d6926a5c9eb73781dfc24f3fc825927358dfda5d3774b31fa0c4e729546636c0649d482315b16b17da089d93e672b9f28b3297013c77586809550d9e6c82c526fba09f20273058f4576d314bbacc1fd4ea4314f3e4d48ccae7523b1405bcb1bee413989d0ebd38a0dea2a378cdcfc7364f6085055a9757d6232b1a862f1b3d434bf955ff2a2771d03e477d86da256b1d1aa5f54373812740cac1b01251ea9383bf49e0234df92e2f611572f8ca4d50d633dc4125ee936e7b6d2fc07668aa7e77b9c20d9ee73c4379ba47be0cbf0102868a934ae2f7e82cf6559eedb4eb0e3d56343a172b50c9a8f3082cf76973c36db4640c58c0b96a4733935e32a80b9ee3984de976da75194ef3dc6882db3bcbeb11b4415e5a9bf3a8caf52564aa7baed2e475b8fdc73d4093665f35ae4de5e06c34053d2b9c25d6256320b1a6b5c96a6f1fc9668cf78dce7b82b45f086dcf58cf773a0c0216a321d20b22eb6cb569059ce2c7e8b9bd4bef52ecd4ecf701359165e65f3aa49bf4bbf61c3bc9e93c227928d57bcef214399ce20572cd2a8fda4a8e308b733bd5d2b576e392bd48375c8170466b397841a049a6f62366bc6e7214397d195ef3dd5c0d71058a8712b71cbb96ab173b9859708bd2b486c0efe63))))
(br 111
(br 127
(br 80
(pk 8 38 0x104cf7550ba547bba3f7d86784a2dce52ead43365e36926aeca8b05da0383de74968904ef02effbc6e3aec7e2a572a232a1758d85358146603049cef7a48cd62e3c7a1f0f525a28f48bb50bb047fae47b5d17f65e4940e6bb36da66a1f71c5e3f19b4bb4bf78c067b395357a93ad11592d5c7274bba2bdff769ca7b7a82e6fcce1ffb63f43ed79d435aea19eda291395c7274ef7fdcf710a466bb78c5e677a97752272b8e7f428e78b0de7b252b45602827a5f4a24d685dd9abe2e9ca6bcfe4460e58b78cf603b6fd1fdeae26fc26fea2f9f3309ad821a03b448e38cae2f3c54740a0378c1dc0b9bf738cafb7fdd34c572f52ccbb80aecc673ac4b317a4455d6368141caefdb199fb7d7aa1f1bcb32518c0c9bfb65)
(br 60
(pk 8 37 0x1b6091fcb3238c6b9255da0fbb36da05f3795a925191c5e3fb8e6fcbbb15aef1b4b5e1a598c6b9255da15b29a726334638b7da2f8370776bcd6575c93e5dc5e41dea0be7b8682c063f78c564f2c6cd250221f3bd9e4a55d70ff8e3fbb3478951e3fddb6d334524d57c3ea86fb45b6d0192b6abb3308796b8d7cd05a3b8e6fdcf178688b3d27b5cf748a2fbb3378ac0a0dcf6715dbbd0ad940921726ff)
(pk 9 32 0xf45e159a6729bf6895a6b7db5e5560946e380cc646e5dcbf9c47a92b57f15394c6d7b48dabb2cdb547bb698bac663296c5eab978d07c6f3d9de6d8acaee38c9eb6ab0ab92ee518688eeb2ab8e5ef505923be68700fbefdef6d52d5af274de3f152c60948b07d22f27c599773897f72bb5b68abf4b577bd5287b3d3899a62f1c59dab933867a149f158baae9f7214aa5e6778f8e0c49d4a0b3f84a31a1c66578b1fc9e7b91cdfbb5d595ad21eaba91cd73dd9b6d3583550e0566b3db686320e0e916950d0bae12294295e78e6fcad7bcbb332bbaaf4ee7a2f8681cd5aaf766f1ac64d112db45e0b8f6ca07f42eab096923af2fb99e4e90a9dc3e9bcbf38e2f192797743e291e9566fc7f11d68a4495cfbfe4c17bb51e4125194ce8732fbd4b3158baafa218fe446613599910d0fa8eb8eb1b1435d6d7842afed3277d4c817cbf15b88c63688e327dda27a85c596bbf9ae327d63158ba0fe857dcaa472f47a2c345ff4528c725ff1533195d9a8f775f60be4eaf210af7729bceeed757c56214779562a53208174c412b1478cae49f3f911934c2956bd4795c824465dc66ed73dae7af1dd90f95cf7efb7fcb541ba1cdeb95eaec1276a08a336b9fb67dc5d35b35160bebd05503572ace25459491ad3558c5d4c7b58aea93a1a2b6b99e2eeb10d04aba716b8ac381718cbf80dda2a039fe3f9559c557dcbf27d7a51267b5dea6fc718feb8c1dc9d53b194a3bd3119bb4f6ca13a092b53155486755c61e5f733d17da890a4a6f526876dabc81727cbf77535755a428c9f7fb7d1950b8177fc9d11d755317ab8e2f19eeab4457a4df9770d0c616937fc981)))
(br 151
(pk 8 37 0x1fe053d97e7548b9d7746d365d554c9b17a482def0246525ce755511dc94124d6d39f37daa6ceddbd527d3105b9e126c9a8685caba203bab526d22aaf2c10d91e2717557baa4d774540a67b8e5ea5237159ad7657cfd632ab9d7bc324a2b1757a5f879c131e6b6dfbb657a93799c513949d0414abd5db44087f95ca902e7497e835e32baba2a9a272ba27014abb345cf0f27e636fa4e8f428d25ee1f4eadb53509e3349bd679b22f3fb26850857a9bc092142cef494ee5fb05a4672a9a8ee2f2b456053d93aeab6ab7d34d0f8cdd64f1e8238fde25575a49e8854a1e95a7893c367796ab17750f8da59ac6bb04a172a49b2575e9326aeac605174517747aa990a5a93afb2a522bb75978aa5737953f82b88e9462a34c6d6d3e687668accf0db6daf037f)
(br 133
(pk 9 40 0xaaf7176422e8bd556289ccff9486e749ad2b1aadef15b5e5302e4aa4dcbe61356474eeee97eea831bfc7efb01058147a6adae2aed766e793e15a447eaa7daf57948ac6c9a43492a40bb04ed2a81da8a9313976cf7bc9a5faadb68aa8be4f93c9525457690cd58cba6a1b04d6126a4dd9a62c9b6d73cea4d42e7b33f442a81742ef7b0524792fcbcc175bedefd3f70c963ed73ad145f6a205c56e3bdeee9ab0db6d4ea2e6f7a939425bd174ff1530814eafb8f4d23d1993a5739aba328acea673a6bb7cb5e57144c26ee715749f43e568adc73a946337fa2dbe9a50b9cbf26dd557ddd6da2e81d3ba62c9935ae0bbf928c36d7a495b7a8b8baa98fddd7bdc7364dec999daedf52b3c5e850852a59df6c46e98148ebb5ca4b9d9daa6c519012ba333bc0abb64cae922a3322c11b4de01c04ff0290a78bf986d764d97ee99f7f7395633bc5fc58cd92616ab5f173c59267bf58ac6bb2b2af9364d911174d7d99df754c8522122a156f014124de08f6355d9a6ae38da1b3580a497ec1ebd22e83cba65735bec059330a2e3fc04ac8b974e75d9367e691f8dbad28847ed78f40560bbafb97e51a1f58d22abcef1e997564d8f6c53390ab918c83ba6731b49e4a4d8162c21f60edabd9aca23f0fd5c9e32c9150ab2a928162c5482c5274d68bb263680a4f598ade5f7f)
(pk 8 35 0x129bb45412875589e573c4120507ecf8762371ddd37895ec6513b76a860d03bec092ae7b260b42a441e22e848cfaea97dceb6d249bd497e039b31aa7505905d9b6cf6e99bd222a2b0295def1961c57488ab04de8b3a8ca4d9ada25e5571efe154cf55c79f7279cdf25abc67bb04cf64dcf06ce6f927dfdea4dbbaa9b8eff82d8a9239d7199c6562b266c862d65fcd623545eecdff55e02a9a2faeb90437bdea0b495fcdeb186dcf1b40751e9))))
(br 107
(pk 8 33 0xff2ebb0232e10ff1678a2e2f6d86c4f14825a5932b436518ba8f17d55e9133a2e7288b38a4b267bc2ed69befe42820b9b26bb38dfcd9eebe456d88d37e05d9a20a3d6e3f869e4c8520bfe32b15ef45d9a6cac5632fc3ca4454a92b40747a1c26a8c5d308793789d1e553fc9338ddce55b8fed14f19c7f5bb4bfd7227b2627b2706d948ddceabe4f90b8e568551e2e9feec098c775e328c64e663588f52ef96ca23a05c9e38f76733752ef90572e32411fdc2834f1e810fef6db032ec56db7fc6d8bdfee100c59bf27cb57a9ee9e5f5b2bba8745ce2921b33)
(br 117
(br 258
(pk 0 0 0x0)
(br 121
(pk 8 27 0x2e8aee14d41f04659955062727b453547a86323f524839a77f754aa6e90a4ab8c3174d435c9ca779b25fc3652214f138d5881b50f25365fcaad7339bc857ea174cae7310a7ae33f0db922b7fc352a0c7f221c39119ed435c6f180e699b683690463f8ef33c9f34e1d0a5f9c2160bf4ae731fc340bedb36a3e5993ef1a3da2cf58d223f151a677d889c8385dd5d5fca33ab3b6e8cad78150602f889712ef0e274782374c9a571fd315b8bfb361daeb71f954dd42fb7ef3b5aff)
(br 133
(pk 8 28 0x337f936af97e5fcf63320946fd2d5274aa4e5b281f61455ea8f4aa5f339ab210a4158f44e9dc9a87217f952ab52675774bf0ff33936f962c1b9cdee11777e8cd2412f537b8e728a58a98bf9b5a61d2570ad2dfd4be429062b5eb144e6725214bf177459e06addea1b3d07dd9a62f19cd1ed693465217fa1f2cc4ec51ebd5dd3269245a6fe545be96a73c3a97dd5b6d7f3526e7bd4a5cc2925986241c5eed13ac48515254f)
(pk 9 39 0x667a4399cf1457b0a8f96a6f62b4b6a18b8edb7fd62fd5e97e924d0850287338ad2efd3d6e91bb5c7e069afe872697ed64128f6bdfedd1547c96bfe66518688126c7edd924e8cd5fccd629242feb6c52972b529ab15a4255b5c9257416a2ffa62b978d03e276698caa19f2c16dbd5ff2b9096a8f81726cd962a865eb71fed775a86573d0337abbd25536faeb275c7013662915b752ea1bfe943bd2543758a456dd4bbff9a0aafe297ffe47a7aa87b646e15a547e1c216ea624fb5a4b5d9bdee748e3d26cd5ba6973dbede30d21c9ac114928f49bbf9cc118cad750d9c1119523d048a5f79add07a4a927bf06e2f6dba698b8e72bf452f56e823bf92d47d8ba4779b370b049415bb6f56b9ec5e7525175bacedad1b4650d43bfc11b6aa624b50badc337fdea5690e4f2fb388f5d656bfe85ad26d2efd3fe7cdeab720ed7a1c976c10efe8fb157aa1c1a3da2cf0547a4a1e8ae83758acbb8f5eacf35294dcf68a86ed1faf5db4a8f7fb5a7acc4ceff8cf7750fa16e991deffa48d87fbc692428bfaaadd49a723f2d571dff2750e8f1395543a3dc5ba3267778e1759857fc1d437e824aeff8ac357232558ff21412abc65aca5c84567bf356d73d95a8fc38d98ff4ae5a6adc74baba32927a08c297dde37da864eae34c444a3e729bc6d19d2556886d1ecf13e32679be0c0bce11cf7f721452676b8699e55e988bac5395aeeb14869b3060629a752c9341f3dfa2bd1f2a22766adb693e1abd15a45ea5cf1c65aa5d5d7aac6ced4376b5c8f0e3f179280441fba2bd2bcb50777566ac9d5ba86d25f80ec9352fb1d093615b6a5cf61896642baa671799fc208c369e27))))
(br 121
(br 119
(br 196
(pk 9 38 0x2562935c23f02b492e4abb34da5eafb2cdbad126b495a5626e8d05bb776d76c7515ed12a4dcf057a6a2902eb1b9cc208cb54e5821a43a5fa73269286cbb78da4067baaf709071b43677fa802072e0d814dd0086a5cbcdef57fda61dc5720ee1883629375c2910d4ba1dc734814e17a985e3375f63fb49acf985f6ed167b6d73cacbfc6b43a07daf1659dabadb33d9a8badc7f1bc5e913fc0ab701e902ff990cf0d3f5dbd49ac5e9768b9edabd4e51bcdd3c6346511d195db5a72b85093c313dc83a44549d4568ee51985e30bb7178d62dd45c9ef54a69bfe976d8fe2be2e8ca5f81412dd1fc1adeffadcbd0e374de2f48952b702e9032443c18a5245ec9984852b9281740fa2e7b8c81576374de921790a943485f68b9bf6b4aa053381e60c945917a17214b8ca2eee99e4572b707925338feaed251841edbfc974d40fae56ed20605c71f95)
(pk 9 40 0xae27338a85e8f418a8d7fe53457b8efd358fd82b1aadd5a3ee75e50baa8024371baa0192da77fdceb9279a6e9bf50bb5abc8fcae988cb3dcbe471126acc2034eedb5dd2fcd12ee4f48bc659b5ed26ea1cbb37406fd1a764db6934522b07727a1dfe6ade9dff74d5793697138ef92ecc427fac50e152b78dda7baec7f994d5b6a44bf6913935dd1a0192a1c555f217a9851e9cac49e54326bbab19bf42e55936abc3c8141a8f35a0c95250b975d98890c5ad64c7faed7a9285c3fd77790c47d6b4eaecd9368ac64d5539d77505cf6da045e9a6ff210469dcbf1b49b3080dc2475bb490f9a6addd4ba2bcacbc64d71deaff89404d31fc521a8fbb28c478117b8eb9754360315c92b8d26e8bcaaecc074c4859334dfebb323fe3e47f459ff737a2e7298a3fa1c95b68897fc9b0d8fd1f7dd9a1f90aec12ed4889cff17a876e99d2ed268e29840a7526a6a4b9340cab7d894ae9abed5f5e934ab9e04525abf4367a80ce24d9fe328af40f8a4ea5a86c850e095d894a8fdfa27588d77a2e98854aec08a5da6703fdba95c20523bec5232aeebd2efd3386c06d69bb89c839a6ad1f2d4343ab791b4a24277b9eeccbf74d433fc37a20764c4d3fd6e6b17b5127c5901018dd4d50e033a76e08c969e2c51fc4d935bc5d7e86d172ecae0764dc74ba57d92e3437a68791f86cc203b387f1fb14592a46d2eeb1197dabaecc07459e85))
(pk 8 25 0x41e890a5d7f3790a0fe04cf3dc65d591d1f7ea5cbdd31482b2145e6b478d094f6d7629546528c09fcb505f1966b9c015344e35ff47ae5b296a327bbb40e49ba21004151e6b41bb52e778173dcb55c8fed77e8cdda7219e0376ff47dd5f53980593210c5ad0d27c9af502e2773984947f17fc990afb80e018fef164993e94dae32f5049bcf79221479043524646d1feef485da564cff1c67b8c80a72bd4ff196e946eaa5c08ef8f66823216bb657e9ccf11f95))
(br 91
(pk 8 37 0x1b1fd7f2149a01d7f3b45655430c5fab12ad7ed95170aa5c65689a66108f8c99d8236555db4faa0c54fe4462b6782b971799c857a9cd0e8b9d4df8ca7e6fd43e65f64c311fb49a636984e55dbb468429fdc2446d950fb6ca30460ee67e7128bd03ed195beac685c4e0be738db650c53978c1dcab2a882871fc942abee5f934854399ed2ff6b45f7a89c36643fa45da87259217f43a0b74aacd76af4ea5d9944bf98b2334ee6b78c6d74c4e9200d04aabd768b26b33c4ee99ca927f6297a95a40b885677fdb2a2e547fac5c23ee950e8b8c9057f189ab58c0ba5dea1b0dbb066ba8b24d75bfc9441c7fbb2894af6902ea9b65394515ea2e6728ca86e0c0a2bcb538404cec991f41b3d7f00f8e36ca564f9a72f1b486954554380b48bc34c9bae78aa1)
(br 97
(pk 9 39 0x17a429cd627a0d66ff9678ac063bc7e55a0cf4e68f3da5f84d34385b9adc74a8f87950c317eaba910299d0a557691b9bf42ec10d2aca32ccf738806e1973d807213fce27bc795add10a4bae0adde67ba669b149a8f23dba46e126bd7bd22b943efd199cd394b9ed0ed7921c770e6b8956abd0e8b89c34312baf5da1de94cf7bcab774ad0dbb19f0646e0ee4d339cc560f4cf6eb85175c83b95669cb9ec569c63c1c7bb68946ef40fb5c1dd57a5d29119ab4e49af7bb5227302a3d0e7b7fe4816ca5d9c405272600c0bb47e8f43a3e923601bb5f6e38f5625dcea7b3b56373c8e85dd9b9d6be8a936daee86da4312ac03389a4f5b69ab029ba348fc0725764218befe5721bbfb653f80605215da24955932ad1ebf99eddd10dbfebb6ca06c563d2aa3dc2577581aed0bd3ac51f1499)
(br 133
(pk 9 32 0x54b7159208ce66f3fc5d0d91e296925199354edea027f8fc8510a72ddae4e63fd7672956b5c72dc56492ebb418dfc92e926eb84de429086d1e717749ae3a0c2b2b8950a0ee615c89c3110a039570a1f26833629d4ad832b9348557cc2189510772b2272ecabadc2b93992f1da4097f2d5269fe2ad2f66c8566745c528f4e4d9b5c4e4a7374da5af0776b42b92692a36d772550c83bc6031bc0a87214aeb747e5d1e0eed26d9fe3f2a25014395642d28f921fddfcb3db2a0b9e159360236bf43fd55cf55a0fb6d239348525da73f445f8151eed0795545793e6b2a26fdb6935d51483cbaa8f817019c576d167fcbbaa4da41f9e9bdea598ba577eaec566e80db6b9e18936eb1ea052ae40255149eca9ea4ddce514ac40afb28cd32ac9b208ad3530804cf6901d6e728aede5586d0f246d8bdf6055d8aa5130605d8ab7309ca67026f2ab9f9bfb657782945c85478036ad432bb4a3c57e5b29cd93212375cbba518f5259e34a8cff0c40764df6b945cd3211792b451ebb23c94eabc862036ca6fd72eb64fd487dad2537e7f885176ece6926db45d6c9a4faf1c099)
(br 129
(pk 5 20 0x6b4824a778f466428357f75ac54edea2e8ca62c9bfff2d95240c4ee9985ae29)
(br 125
(pk 9 42 0x2aaa1c6db88152e2f4eeb73093a699093eaeae6fec569339ca55e1a915da15da05f6287cdad65ea3d0ccaeb7214b34100fae332fa218e54205cdf9d38ca6162badad0d5ea9da3c7fb6ccebf821469cabb6af4173d432cc07974c5721759adb438345f7f04ae43df568958baa429934dff034e4cd15d195e37134d7287d6ee12bbd5ff215ddfd8a1e4e52ec7a0320af5ea85688bacf19e0307d7da3ddacd688cb9edb5c2b197ff74c4e537854cf42f1c6967954ab66a44aeed0d47b86491b9ecb19ca8f7d9e36160d17d9d8bcd315d1feab92fe8205c31062555fd064fae51e2f2fd57bd78edf434dfbaa519a25499e1f588dd34777aaba72af2c569379eaed3bcd9824aeb150cbf20a15d592674ad94f19c7db47ba646ed74891d393593e188c807cdf9edd605d6e51865a26747bb5086a49b2bdc98d355e6175b3487e497d25a6a48dd724fa627b7a8baf789c95a20550afbaddda2e92b44db929a9858add1943484ae16693cb65c968560c4e08d72e3bbd43364ad055635fc315c9b36b49d34cbf754cf7abfe7171cbc2b2e4f9ecd94c4d65681b5c497780eedb2807932b)
(pk 8 43 0x19e4e065f5d9997c69c9f73c9d7abac65dd3bdb2a44bbb2642b734dda3876c7150c8dc969d3a62fd68a219cddab737f1db29a6c98cc1962037abdaf50e1ea5da42a0bfc85dd491902cb81fdb9ac12577a8acde0562a72670a969439d4ab152abaa9cbf46a87942eecc9d61557a86e2c9ae5c26b3958a3f378ba8fc1b4483b3c423d7aa49902e32bb4bf954851e5599a55b2a622962bb65cd37fc0e2672edb2682454f64abb364ad4127d724e8664afd5da8e80e2b5c8175894483ba724eb6daf5b8a9ed1eef6ca292ad93033830d588fd57a3e72ae4f6a1b34126169148acb12b6edfaff629a621452e13da3e85b2b26ff9ea334ad1678c9c19072686be5e368b48a56246effae4ac985535bbac94cf1dba10afbb056e2950d5f66b4bfea9b4495ba4b51776a49368fd7))))))))))))
(pk 8 35 0x63cd1e89267bec36752e8157a0233609c29d74572f4e9dd53774559a8be6b23adda45edb40dd9ba62534c551e03ae5e343e5dcd587d6d91d76328fc4eefa72db56232248f2038a455ce7a4dbba4d694380cbf3f86f14b4a2e6307afbeb2a8bd2eb96bc8e318c9bcae17819ac9d3f836ac4ded2db668af090802b5e025fd647378a51700b0d2a17439fc45c3cbeefd05f3580e1b378c8a4855d0ed2631c72f708cc8eeb04a6d58a9cea350ba1da20725df34929555f37bc6021b709f6fbb44ea061f6c328a4368abe3257037dc361fbec86f287ddd6db37aa33e7bf86329d7f7593d2e03836caed))))))
(br 132
(br 115
(br 119
(pk 0 0 0x0)
(br 104
(br 84
(pk 7 33 0x1541f7bba8ea2bc449bb87d615723295a613a85abb7ab2df720c29b45637699dc21b2585ceee2dad45e9c34ae3f5b85bb9c95d7af1e81826a5a63e176873a5bd48434f6db158c66b2543e67278187a2f1f905d99e2e3a451e5a71c64f26fdd343efb37ca1a2b2dcf5b9525c6417dd2347f6e0f4554bf4866acf7)
(br 175
(pk 7 26 0xc64177ccf755f68fac4cd2a63b2da42d2ed229aa3ef772d7eadc15aaa2bd4691761733cbb8347a2c56f5217664531d2236564ae922af10a8f8d98e565ff155bbad3c31a11384a42b7c8398e4b63af52421b75f3906426fa44854d454bf158bd1e27bb0aec526a57395958ca88ac679398eeb1548c8ab192062147a448a2706c71a1f2b26b17a3c0cc2d22a62a4e5bf5867a6f)
(br 147
(pk 9 44 0x2b9a42b4714c27b1742755d9f388a8ba01f5265dcc71aa912153547da376c74bf194e65b754b77daecaa6730f3a3c345e9241aaf15b356e4230ac5c2f547c36d21b76db77d72670e1cd17adc5d73915352caea92d436899cea8f8370773c494c75c8159d86aaa4363a1b30b49bcb6168cd13c18ba595632d9d58a989851f2fdd57090a914d435ee641e562b1beddf01dea424eb450f2c67158dd83ba3e5b526aebaa820d9206bd0ea2f7d9ee0c2a7b48c362f3382ea50486dc7338bd5cfcc11984e66f9931c0a668aa41049c4ea63b5ab8cdfa47579ab4d48a2a78814852fda40c253205c5485495dc880605c9d4b0b6aa413dc8ab715589bf70b6e3e2a814968f9be341bf062f32e77540b86b486d0a782f2583690ff90a64e605d9b35a3e979c032bb8e96ee9bf7e8aac42d45583d352ee0ee429befd47da265624bdb20fd52985f60c9674e8fb442d15bb478ac41f1ce9ea671c680b6af324e0854a731517b489c0dc7922751f02e9273155bb4a3d0b3c41ac56e064f3a731d234a62e8e32eebd5c9ec5e42a9b15eadb0064d25b199e67418ee93a8f85a91832525a6f95a6f7548417d6320c5ed69fe5637fd4e9ef2918cd50cdee17da3e6f8be0deee39ccc8e14a02c1d4371c5523272c36d62824b577a90817669c44f6da53383b96a6f4d57292d2512cdba6fd43d762bc3)
(pk 9 40 0x2e3a0d8a64df756cd92cdf935ce7525f8ca59b5a48bba55694277735af40ba3e083b6ff844f741963379150984bf2ba1e3bfb67b844ff38b9ed178d391aa7883bb5a8790a0c36e6651f03385a45ec5019a285d5af44e2dad6b3c67f58079665c95d80dbff8afd58c5d71df66f459bec30f5f196a6f32a5f526b948a6affa0c0c5e4b3586fa7436d2cf956878bcf78fed9d386817759c4033a702e6785535bed6e4b42e5fbee5b2140d8eaf5d37bd9b0ebcd174c8fbe6819c57a5fa937669102effc18836fb84065b58dd642e94c51f7ba6ad1bb7540e687fa96c965644ec350d6ebb5c9c5ff696795434aeeb032897bdfacdba6638a9bd7a91a2d22e38b95b6950cae8faba91bf5ff5ea2c3576e3f08e3920c606e1759ee0072ab5e06df45b14b3259bd6cc75c8ffa3e8798dc324b19ee33caaebfbb6528963ae9a45ef2159b43e6778dea41dd352ac0745a3e4b41b5b4b337b07323340bc19bba6ab96d524968b68986ef9d28943443d4ece70f86cdfac6b719b9c011a7373b6ec53920e45032895ebf5252371d961052856bbe82bc9eeabd8ab1228cc043693c265f6590bb4f5241199c586c558bad9641cbf228081a933ae6b9e9abc63283b873011b59f20ed177d62eaa4669a1efb70e0eafaf434035d95c01bac55ee6522715265f9edd5629a61a946299b737efd212f5f61a0301175a21b451be5e0360387dc77e8ba2f33b6cb19c18942d9cc66946cf9907492bb2c353901709098c250771b4b00e7bd15a88e358bb5636586955c2924181aec4543c364b4ea6a5f90b1f4f))))
(br 72
(pk 8 35 0x8ba752e65b9c4efd497aa5dc2fb86aaac57763754219773a482f374ceaa6f38e95d32b485709568b9edbe977157db9f2c1735a0ce0b93b9671e49846d0d5d8832e46ef7b84d5aa8a9569aac4df931984455208b691b9b2429bc4e6f8aae412e1712fd16d264d2e715db9cc99293aa4de363a56d5750bb5ebd5b8624d08bf47e2dad6825760ee2b79c54c9ed837364df0675928186b4806d143370eb032693e7fb9d7abb7daaa6e512fd7bdc770b0a42e9baac1dda436f7)
(br 84
(pk 9 37 0xdf1947b5b58eaf45e757eba636becd6db20e1e9526b4781586716c984b5356ed551d654aec9ee1379049a91b6ce6b7032ddd6e13ab6d765a9be565d5bba5ddaf174de6b178372b95291c1ac41b37276fec287599838b87a2f754df3ba87cdf37adc9d17819a97bc4e9b89b935bee1375b6971557f2535fc839cdb69a658ebb498b789a5493aed031163d07c37d49956afac49a41c5d7ebaa45479927b1d2fd7aed01d183cb00c550186c7a0d152795923761411af4bf1951dc83b5efd7bdc26fa2e2ebb5969a83e6f0686d6eedd15dc19527125c37ea47e19c33742d25db444ee39c74a8eebd7bcde732be1b37e42972449418b1afedf9bbf5efcb057bd4e22fe06367e0df277bc557f22c190bac7ed21ae39bcc232ae58afba49c5176183586411b22e830de1768699bf31024dd3171cd9bb2b)
(pk 9 45 0x37e8f70d8d7a091599c5ee208aaa87da24f0d75844c86d2e05c5eeac3c9bf35952f569158cc422b0d844e6e3b884fa715566b4a7c5806553f22dd6c53ed17199769358bc7e955f12e945ef51eb4456e3a1504be97e919fe20c5ebd2686aa956c30280c4f4297e6f0daeb1e9c57a1a328c8bc9a3f25a513f4a179bd0c0dfa503c31cc94caf4312b8aa7d29856493f6a2b92eedf53e93e51236bf5ea6f2153567c05b61b2da2e32d34ff04b0c03e5126f3096a9a8a9d4a921517374b6b11faec3113a8b9cf6c362ac93d04e06e2eb0abc7b2e8b2119615ad3a70c57603064ba4bf484d6c526aec83c220c17676db0c00868bd55d6e19761aedb61104862925b0338832976580cbba3bbed8a4d13b029d4d4862c754333b6dfcc24dad614ab1740577068bb0f3442673f4f22db61ea2ce25a709300fbd483bb5a34eaeb5ec1cff6d9cc34beb5123720e8f37bb56e610d8bc4137addd6e147aed8ad696a41db6cb7545e9a81b0cd642ae4e9e5cc53f0ab1fada2f25287a4a4f02fa4bf3d4949e1c23d17a58bbab2fa9f4ea69a3c34b62525bda41dd986d7261194015b39b6d9669a6a1a0642b0e5ccbe45d3939a5cb6c30d80cdeb72795764924fda5ee0bc7f3e8f4cedb3a72fad1201f60f575d52b4dfa622b0dfcdbb0775c9ee6138a6a452ca4286b0c9524eb250d02e332749e063344e3d39c90d1f8cd064ba51e33407d61a866ed90cb0c17cd5aaf010d6da5c11bd5316b43ea2e42dfdf7)))))
(br 127
(br 110
(br 196
(pk 9 40 0x41e39d4f66734c563f78c35622dafd7570d2bd3957dc2d73996e2a4a111fac40673cb45b3610a350896c564fb5c7e7345f3804224b6bb2c4c6f9a6024a034f09596f758946e76908c90e54a42831f9a405c761952428bc56df4c2f52da1f75851238b2d10280cea471bd521a2196d83ac61a6fcb502e5492c5e612ca3290ac337d969e3f6bc02e3b8987ce1107f866f8ca724f3fd96b8c4b01b0c7e6fb2c9e82aea7d758ff9be4fb7618bcff7d8aaaa51aa468ba7438b6d31c337c54ea728660cab0d3a957c7e0df34c35ee44a5a72b17e844a639f60f04770db69f2ee8bb5c0bb5aeab847540b853d2366c299041aadc043202552197e4e8e52580b36c1e38cbb8270cac3ad9c96fbb148ad17549ac345cde1bfff1b5fa5dd0fbad2995db36548cec0b068bbaa54935866f2b494aac47f96759d43403e8af2376a265f623175be83720baab7274b29845628b45839525b259bc8e3f6bb4a1068bd0f9ca2a4fb84d659adcdf4e576d68fd725d8cb45e31e8a9bcd65f935d543e6f8fd7294b9db0cb980c8425036b815e315cb9393)
(br 216
(pk 8 45 0x8e69aba110c40a6f5b8e27a4fb8e42218f2797d91eb73386a2e4a6f08ac6ae255f86a21f3fc34e69c8456e1abdc84ed38ae56e65f50cd4af43160ec520ef793e672d86acecbb85366de30d00f83b9feae9cc220d420b8ac708a8f7d44d56d6ac43ac54643e90b3605830932792a27bf01b3b3fc03efe66fde33e6e5a55aba3339a78df1352f965194c2715e82aa3b844e3cde38e18ba42a49c70883717766d061a9bef7adcde42bece68ec46ced62db4b9a4d8a94580a62fb2ba3d6e110f26da545cc3716762892da238a534fa411a9566f09f16c3045c71e8d4e22253127dda2f05dce4d97e39db6cb1900b2dcedb71dfe352582a3537c44e614dda8b8bdee91a75f71073dcdf208e145dce9238f769295af3799d161b2f71357c174c72c65353564dac5b71f)
(br 202
(pk 0 0 0x0)
(br 180
(pk 0 0 0x0)
(br 56
(pk 8 37 0x8e4a2f13a8fbbac5768ff5b844e64fbd4b1572eea6a1aed5d93d25933284d2d0f996e16bb9ce17392c948611112e9b07629f8e117bedab831ae9d02e56a936ca7cdd33daf5af7758ab95d844e6db0d09b26fb4d5d4ae6b18b0bbb4aeb78b8498a91e2f54d35495e869066fa3dc7034e23f1aa74e9deaeac0ba934fafd6d5537a9774228f9b363028a9d515ad7dc9b614e171d960bc0b8649bbae378cb30fad7946bd6b9256ca2422fb4d4346419cc9c5c70d56f0bbad933a96df72ca289bbae322a864faadce18bba5d3dee145c7bd280c3e97d395cea4cb77db0cf7e5b23d7afb0912f3b8555ea44ad2446730480dc326c662aac5432ea252ebef9a6f)
(br 176
(br 72
(pk 7 33 0xe1114df66deadb356092744b5d9976ba6d79d4f6af95ab93395c6882e4ee4f2c229a98434b68b1a212065be22e1031c6512bd6b8d9cb153589ac4e23ab961135b14b642698a9ca1a8b70c90317581af40aed7db85ef754ce6b45ac693ce64c7a92e16b8cde308bad628b0284ccee73f)
(pk 9 41 0x4f196e10145a7bba4b765f5a241dcdf8624f8457d8bfb5ef45abada8370770c49a7f87950c95b2990bc5672846495cce32cbd06412a40afb1a9c42b5ea2c8b3f3381751d112d4510c9a736ca18b1482f19ec063295ce205c3128bdd60350d06410d422d628d0632da8b2572a56e5a7043754d63f0d4731f80b2c657bd6ea19149b25d58371120eec50c5a8af484827a2dd4342e2f39422261a905c7211ea7735c7841728172d4bb92bbaae9ec84ce8b1f93e25b16892fa4f2d78dab908a3ce658cf4e298baa0bba7a545c91f79b479247a7e4460eea764162815fa2a9dd9f57c656d8af0c27cf586a3ac55c915da8f6d558dd560f7bc541dd62fd322246b45b6aeb1fb36bd7d87949156199d3be6848687d11626921580a46f54917a7826061100a2a67132532b638a2c95266a098fd066fb8e0d41bb49e4e65612f0c9e2b60f1454988906ef548c83a290df702e47a11a2962b1fa0f2c6db845e2b470496dfab75c9cc063f417cb0d21921780d868f252b9d5312892ee329357a92e1756fd5b914a9063d6badd2991c953bbee6737d0f93e413393056cb2b50f8f531c98472db2c1257338bd3e2def619862f3fd1e61150f2159e99089d37d9359b4c529c46f904db218b3a82bca31987d1129f4d5bde112d8530340c96fb178ad9a28844d4529d4ce6469b6dc6864f82b25d8c2f47bac943c984ced72ca28abec3028ca2b71cae6521af4d6cd2a49f09a964f0d17b8896223f1d4aa7d1a8629d064355baf412aebed28f4ff57c66b10c4ce5715a2c7e4fe7))
(pk 6 23 0x45c673528f4839cf2da51e1a7286a61a2d36d10ac35389ed169d3b6be8f89d4209e4ad926c7a8f9c435470d0313a729c4551f11c9d4a3940c4371a437df2618817)))))))
(br 98
(br 117
(pk 9 34 0x178ba1e5a3865992c2d4e4ae42b72d4f654549b9dc203a0cb697067c25a6737db5cb7865abba6f659d79a7b5bb842ec1914676597a6a5192cfb02b3e1266fa7d74cf6544071573ce69c8bd6fa48421444aea18d6c89741e3e1a79672957b0d3550d632ca4f65b6a708fad68a290c0717b646c92d069444b459aaa75768ed72b35f205c5ec1e289a583f3e7e6f1b2c9b2501dbe87751f832bbac9eb9012559bfe03b84124d39aaf51d5db2c67f6126106abf2732552f934ead7af5e33d8375db35246636b2c9b01211c6d16b9742d20d960233399edc21b2e758abfef96b92936cb018f52634de36bce69c99c5d492a9ab5b80e09388aae49b25756ff8ca7c8f6bd3ebc6970d2147e16954e55c825a4662250f83728d9a4bae5a4a3022eb2dffc37984ae79848a7574c6326a7205154bb5a61b98891c6b9708cc6d65809a50bcccf37c72de5ce7f96cffbc678d72737fcaa2a4af37380e17731bd41255eb9690d08ed35cb4bbafff7cddcab6680befc4d9b5e37996f0dc23272a7db77f)
(br 145
(pk 0 0 0x0)
(br 111
(br 60
(pk 8 41 0x16cbb9bf22e352e57277472d52d5df15179ea31bbe3d339ed850f55674e85c6d37ee995adb47b3525f6374fa9aa5d2181d9326c45c65f657352ae9ad96eea0fb6c0766aedeee59946ef96d25f0c6cd2d809bf50c071748b90a126d6db2bb9a506e33e2bf9a42a4be126a4db6ef8f5d9e0f26d2b266eeeadaf01d1c88dcbe38d8af18152e19f1e4c69765979146573c4735af40ac5229bdd6022fd222e9406038ba5b6937aba574b8d024d434a452ada525f3a726d8a85dcf0d0fdcbe5d4bebb3c567d8bc56d764ddf629ac124755)
(pk 9 35 0x33a69ec5494f9bfe8f5d8ca55af4c66fc030b47f969722e8f695ff5c2ad7a4a2eb940a38cbb85a92730c95d3ec57a8896152e9a817f44e27515f398cad766c34df9772b5d65ec565b1d26b9e9a95609689c4eb7f3d4ac09a2bf8cbd4565fd1faeffadbb434deae6d747b6ab18fd8abd53b388ac124f326710ad6dd3629edd58141dcd64f77434d7a8f7d868a818bc2d2b5fa92d70d49e2e57a3d49475fcd6fd69cd04709699071eb5d25fa8f28d5cde2cd1ef1ada7d298145dff3be698ac299d4de0be92988b686a8b8050f80cbb8acd60af5e9f35751ed7ae4d37ead888cd18c7a2f025a845ea98cbb2de619a86d7af5d3029d4cf2b8b6ed7a80cb3150b6e4f15d93cde7f8e337c1a2a672b58aed759ecdff196affa2e3f0de632396c33676cf9a68bb24c5b415e65f6bdd6ed43e5a82fbfefb0cf7d999f9bcf980c9a7f8051c98ada5158884750d177ea14f772f8620d4f7395fa188cb249e3d2baf2775793fcb66faaf27bc67286641cb65de4b1196a4d77efeedd734400bcc0df62f37cad15e7d498f4f616b9816845d66fa56904abecf80e75159ec0a0339bb79c2f1947e59af218a4a7737c5616a0f9d3b9ea1bb72c2ba7cb5658daf19fee71ea2e1176cb88e2ebd39ef1e9b))
(pk 9 37 0x325b526bd30b14d33fdce36c64bc34563d2ac096daddeafd1580c860cc22ac7bfe19cb2d92831d11f81703284d65a8ccce9f0e2056c5694c7e72bfef565bccf53fc065b2cc359618cab97d6327d1e972dc663d695da3c55ff11d28372d5c5361ee728165894352ea1abecf9096c56d14da1f19956cd20e4f923547c7a9bf15399362ebfef33647ea54799c8e59b5d967a8ac3466d76c8890c4aae7b9da24192a3dce33215dd26da4363ec1eed39b7c84ff9cc84048ed72ee2a3357f1fa399e1a4b338ac83252a2c9517abc68f74c66a547b1bba6564ab78c17c56419466f2574de32a05e60d5b2b6095f6efbfe5b79906cf4efa517dd30b7a5ffbf8796d59b6b2cb30814eee2e99cea5fc695c56d77387ffd8ac8501d964a5b457a77356e77fda2fd112755c6ed5fdbe41c6cb48395a607bac9328c352376a271334ea67159cc356cf17a950e26f836b92bd4d974d4ed07cf17fc4755f33bb32d5790c4ff47c963195c5b43ef52a3cdd6d7d2e78f7dcc81a98c5fcd33181a98ccfd2a3a87c5632df59626cabda6f19ae75cdf89b0b4d6337ebc672a1f768897dd71956730a655688ca3e79a512c5618936b7241a472ee5b66bf9a1f6762cbf5be9acd937cff0cc7aa618d9cf6db758a320e599da79afe1a632372b92cad37c64ff8373b5dd39711))))
(br 102
(br 109
(pk 9 37 0x2a32ad936911591da5d6bc9be333678e1acb3fc55d73085d02e67394d6ea96dcee393535017dd7f146db2591ceeedaac6e65f7e9774d55f68a45aecd09b4e9ca7fb5c8e914d4cedf654ac5ad45f7bbbf5d99bb95c0ba537bd9f6d6feeab44bbb7c34415fc6667b5c7ee7136b646efbf3529cb5acb6f0bfbfb5a141dd061c4a3479654a6f1badb6e99772a91eedbeac6bcb2c31af583abe416f99d06d137db8bfa6c9d2d4aa3956dfab97a9777dd962aedb7d47baa1a5433cccf76596af50d37d35110cad5bb5ab1766eab2efe9b7a973ae368c932dd671153fdb6646b5e85b20efb58aed3971cd69b65946e76bc35fa67b0ad65aeafb34bba152bc4ec448127a405d6e9984aab1db83b85dfefc34e633df99d062daf5112eb0d4a6fd6695176eb157abdca3394ca3c262de9dd1ee2b75e8ce8bcd2a1f4b82a05bb47b483132bc99c357a2b7a8e22a6b7da1f4baecbb9ca252cdc753b19158fc0a4effdd37a862bcadbd4b6c2aff7dd72ea8cc0d831ad6e334a446b96db48151e0eee72bba63f7559616d626f4aeb01b4ba6f7868ac44924c4edb2bf572fb814ff47af2db2a9bf9)
(br 119
(pk 9 38 0x2ec3f754064f57cb6476894fad150cbd9dbec3e86bf5cf4d4c2424d4ba4457dc7c1db646efd5749e917ddaf0d4a0fd9a4ebf72c017b9859a5558915225991ddea5960520e3d20bfc0ba3eec35ddad83b82bc3427dfe319e64133bfe5b2b25a8cab74f115390118dea4657bc24cf13a75b93ebd0d694c5eee94cd60542e36a455f7dc9b214c2844518c04c23d3fcacb1216f08eae37fc565f90afb956cec0ab73799da4b518c82e39366163a4241f6caae5630d22f2541cc50fbcde31539da4ce8f01a7d2fc5d488c7ff7dd431a75c88ebd46d20993db754d22f4199868973dd7f194de4d1518dfa470192bcd6c0bc96edb66337bfc2b26a3c7f9049d1c6b19857ad17bdeae7a1f758153920d3958f1eecdf96abc80c2b18db2bf549b7d5d984bf5ea3e5d72db4db88b64f30a5c351e5597ecd33cce6933c188a9049d3dd96db033390a4f254d7a70aeaa67afe716947b8e4211462cd0d47b8e2ab365da485e34ebaa4115bfc427fbd4a5373ceaeb54d226997720bc6e73dca37dd8ebf4b527ae43118eecc805b642cb32c06f7741f07758dcf2d58aaf9080e3d50db6e715a5da29b19a1f20ecd27c9)
(br 113
(br 81
(pk 8 28 0x162671ee9f4bbc66ee5fa5374c1dcae2b215f6f562bac8ecb7bda5d52120c8ed766a173dcce9730a866f4795d630bd541ddf6d148a75f721f0df062f5b1521f755c5e9d4758e884adfa214e9bf48ac5d6c30c5963cc9f33c9d754f74b2bbd4477595cde2a17aba752a3afe6c7469c5d06e56b4583a1f388695dd6f5bf99dff930f73d692696cddd9f28937e0eeabd96b13d86239726f4efb95cceeabc6eb7abf5796da5)
(pk 9 44 0x1d5a24d9ebeeae808ac48b15ae7a7cd3915b5e598ba5faf2e137adcf799cf35748ecf214b9350aaf9e3194d6b73feb75fc120295ed789da532ca553e6daa6b37d796d9791d57a6aea9b2f52d173dce344cb1eeb0270cb37dc31489fe4d8b64b0c4d694d7933ac5e361b9cc6e20aafbaff06b7bb26d62d29147af2421be45069ddf715ba6eb479e2eab5ab72450796e1338e22b7db49acc242bccf4a9c235fa7b2eda28337b7d2b8c66f84b79b0cb71f4b32373c55f7dc5d48af2fd0c4d918cdf0248e319be5e7b7a85fd6ea8332f708b2fbb0c9a6775a0cdf379fb88686fb074eb84e9c34317dd356933bf4636d9a2bca6d430d31f94603dfc015bb2ca203a869d0c4f66cbdc19c8ee256bed436b79d16e3d26b88497d33e676b808c632a7d69728bf826a6c526bdcf61ae995cd6f342872b3e715ba0d5f28d5318c9ad27668507181364bcb6fbdd89bdb0770d755792a944a5dbcc8ee5a5a911984de59ae55d02a219e20bc95ee7e6df4bf70bd49f3649d0fa6ee55abe6f43e1799cb63d61b3dd605c25028f3d92caaf37543f33a0dc2e725223755af57d0fbaedcb3717e8683dc36b41158aab42e5fc1b84aaafba64d6195c34f6676b56efbb3c4492a4443f766c9beaebddd56582f4530b0cce3d58a3cdf935f66f2fc355f254a6b97abc6ea9eecb6943ef32b93))
(pk 8 33 0x4a33767fb5da49e9218a3c35a24c49ef3339c45fcce065f8ac632589287c093cbd3501da4b37a966b9d8a2759a471c52cc2f52df5f63295fa58d792ba445ecfb26457392caa92f522e9bfafb6ea8fc79814b333bfe4558ccf2ad57b6c5ea3a5f90778d725a74d4f6eaa1f7a87a6cae57f43e1281e4d352eeb1baa41dfee70cb26d747bd47e6fa5993939616c974ec69d6225259bb8fccee227685dd37583b93dea4f8126da522373c349e329a4fcdf20e2172d1ed97dc56fd33245a4967776ca2cac6f78059607b69b2efe4b7b8b6b4489d9b2bd2d86b5e850776ca83e6f30a86d149275beac69434dee42ebf8c72454fc568f57c2b3386bedbfc9f63aeb4a3f6fae29b))))
(br 109
(br 161
(pk 9 38 0x5d8cd2abd35b4954f65706e94c8ebb759cab9c3197d905d3738cae39fa16e82eeffeecdddceb5dce4727c1fb9bfe56c59ec066fc69737eb9d0f9c5d6f5c330dbc7af74cf7d1f1d6a9b369ab959f6893e5f8b2904bf01ca969cf61a6fdd9ae4de5eb45a48e6b37e22441ccbe34e6fcf7f543e6f73bef0c4e5a6d7399d39edbe86bf5af5c6ffb9ca3379532a8fc581f91c44bd5c50f9cf0d3928e4a6c42825a24745cbb8ba555fc65ea136d681733d4be224be89da7747c64ad2ee5f956cdd2bd688532aa622ebff16d7493a735dff7a8fcae8b22da5f65dc065737ee614d9786963d53651ae47c9377ad203b36d771c05d0ab161434f71ceb890a032eed65729cb3eaf9ee5d5264192c631f825cef53525dd397cdfcf971cd37bbba66a5d543e5dd72835fcf76938e8561b9dea4d47716735bd2bcaa194fd4e58dde9d2bd1743e6997747cf713b4fb9da485063092fe8513b7386bb52343e9b3397ed67313937ee5ae27b90a328e35c9a92a49ad7956550d78c69d0fb5deacd33c0bb59589cdce95edaa5a92c29c91a651be4de615ebab2eed78e32abfe30fd8f72ac18e3e0ef9cd207ce2e61a542ac6e1264934ee95ee778ccf7e955ea2e80dae674932b67fce65571c55d638c5b2c38ebd3291d3ecb39be549ac42d45adc65afd18f)
(pk 8 30 0xecd16fb1a0174e7dff352612a99b2139b5a6fd72e3986d2cf13b6d57a8f916aa7e7cd969776a3c175ff8b4bb8e1a051f9ab37efd6b82cce2c1d53bb45b5d63a5ea6322d1e4f251246e355d58a20866fc9ac74d4a1f6bac4634baddf6aa023e6ef2cf632732a65fda26b2aa3cfc8ddfa87cd4a2e1a03b5ce632b62295cd495acd5bbac040177cd4a17194ab695c947f66b7a95ab775d8849bf4c1ccd73cd6554faaf934ab5fd1dfe481f7376bf4319cd15a89a90d5b3e6053d804c9f31e1528ff90d58bd4ad195ca7316560c97197fccf75802b786a0d6dd62d9bd9dce0d3216bfed2565facb01069524231954a8637e86b9e755892d96ff9361f5071ff254d39215a4d6692dc7b2c96fd5c90b98328dc34903))
(br 111
(pk 9 36 0x8b6b965a48e09e3f8b154938ae6fe9b37e51b34f69722dae51b3404c98f45ac6eb8caa7b2686a2e45946c288ebc62e99da5720bdae32814f749239a64dbfb15854da8667bde3d45d9a7e76aedf64d8cd25ce3f39c9e92737db36330123969ca35eb3528a82d5fc8e7a19c24da8a2efe1ae4a38d0fc582f88e8d53d907bfb3e27614c6553b3599e6f0defb44af5851e97aba7d0b9cad12d92cd722d963375b119caf795c349ad792c5e732aa522b9ed22a9ed7a98ae37746687c9b3a9c7015c651af5ff19b8b6a9d4a6abb17b4b5cf44a5b7e80e51bd46345b4954bc790a0c605f0495c348e4f55e9760ed2b94f9ca05ce4b37a496af53a95418ca9a6428f59ae7585209e2df4f65f87d175632a96a09768d2318b49a94b60b7d469c694a023d28d2c3d8f491c59a38a5997dfa8f76f3a5c9ee63aa16a526a3cbfabb9e85c82bb394ea552585b5fc9695a51e634b8ca663d429b459a51ac528a99dfaeb4ba1f012fa9ab9cd3cb03)
(br 151
(pk 0 0 0x0)
(br 103
(pk 7 26 0x1765576b5c4126c562cead2369ed96354ddcdf966a186b35242d5ca5c2ba593c8b69d59b01cb68eee7774a34b9df2dfc97770b2d24caf4660264c2d75952e14faf520946115ae549a6d11a6f02b3e097a8d327b5dd706bd1cf4b2e2d2e71c5d33c35a4de2a155b67674e734b8d537e8bfc8e3bd5a45ad12a572519cd2e7b6b9ea1)
(br 99
(pk 1 1 0x21)
(br 113
(br 95
(pk 8 26 0x1fa0f4bd40b8cd7f04bad9a87def3a9074e454f7f0984174cf3db44560c4fbe454a91fbb5d98da429bc69afa62cdfae4f7b35d6bb7c8a9906454d4aec9e56c1b5d6c58c9b37e9c8dbf20570b5d934a64b2b5eac1e5c02fb1945d1f62bdf3f16d659bd2e4767d9af919c78326f5bb342dd24b86501c126ee3373dc25b28e3ccf6fa6b6baa9364f4a6a768b86f831f9adacbd4a96945d9a54853d)
(pk 9 42 0x5d8fd165dffcbf2cda46d47c73b763f50de347cf77bc35a5da7502abad73da6d9a179656291df6b7358051601f2d39d3b5b435d57a90776fa6173ae701d9f7d8bc8b3fbf91757ba616a4705c1dd390b4a373bb5579f367c59fabd4984d6d12c578c6d01d540a73bd8d4b38fbbb45be5579519f2add8fcf7e1e5437a9ad5d78cce168a9ab308149ae73d07befc1935f6329563d2b4065c2cd5f4a4f4be693eae4bbef80869bc6601c549e7acd54c024d8c6cd55e4d588f65d5c978fa7d0ba2190a72b44963893cc2b1692b413f067bd6d786adcae318d1699c49f93458e2c9cb845d342d4af4bb97ce6575744f99f4531459be0df2272abe46632467bfaf7d968f87acb0d36b2debb2b4ddc83997c4751f77de34e5b54aecdaba4f6bdea8be8b4be7c92696644d1525378f5df063179ccbf0fac1ccf2ae21b6ab11b653e6c750ba2f8ba8b9d469caa2a87f2642a3e135bfe418dbcad4e4bf66d9a8fb4d7203bd56c5b1f8637693e039cd16f55b9f2e16bb26ed5b82b97c8e574cacb191eae73f41f5808f11b51f45f6687ecdfb3777a93441dff7ab5cca574b91d967cc164c24758ebec03e5aacb02be496976b95cc9eaa849831b58bd9d80ecb7fc9b0d2cc6ab1d43e94cf72a21f5ef395394d5c255bec00e656150d936769c89d944befcdfb11a5365966d6a1f352021a9a9466b7c975d334735ae25bed356b9668be6a5df47cd62cabe31a8e9e2c75d3b71a91b59fed19a2e91d96c1d7193e02734e5934ee2f6b9e86992ba2cad39d9a1acb74d6e33d694eb02b3ef63ab5eeb5b9ab38be44ab77c95c0ad231b5e654be7b35936e165958f))
(pk 5 23 0x197eac6b175a624d33b9dc241c8e56aed2e7ca6cddc6f4ba118dae708bc95cc66b9))))))))))
(br 145
(br 147
(pk 7 29 0x64abc84d9b2a9bceadb274ce330aa737c4e2eb3ae0c0a6f2286db6d2977e8163b9e42a3e3f479081a81d6e5a76d46ab9e78b26efbc64745cab65825242579a7b6c85694dd9b21e38988d1395d064f6d812bf96df75e4d6cd93a63814e24da2ecb588691d248ba4868bad92727164cb6f566c9b352bca2e6c93a1acb42e739985b62c5936b53939435067f951af1d2e564d)
(br 151
(pk 9 34 0x731993122898dac46cecbbbc6bd6947deac98d5bb9c9e5f95d9f668bc23af88cb49119ab63ae74f6e7b3b77d793a99e456db265b0b40acb05f2e1b1509a6ec989df11fe1319b6ddd65936f8ddb9d9a5b915ea0926233d2fb2b22c95d9b3e2730993c689c13279cf1440afbb3e756765f824cf7f6373a93db4b344eb751d6ca6fcae6b164ac3cac8526908563354ce6322a4dbfe0913934844560e1f412ff86afb86d07c9f1c6551399c9abd50de330bf5a4f7191acb175b509d9f0d34cc21699e414dcf3194adb11028f25ca92d8d51648aa1baacfbee32b15b91cd66f1f89c13d20a7ff496686cbb9e25a8cc2ed0bcc2692086fe6d64ad4e54ec83ac5233fc12fbbfe022aa986d0f0aaec9f3c4c2a1bc62e8177dc96424d2d51f3fe2723b5e87c924cb8891acecbb0d63d960113a5cbbbf53926b2cff6d869cd5347a5129ccaad7adc9aae80b2c551e6622368f52a6f2d4bb95a6b208fc36db20ec1c02988bb934faff91b96d96a4c2a1b7a8fd1f2da13dc6658a504513d2728790d4d6551745ef52cd2db2c6996d962d56e660ee4b5fa56b6c352a4727e263)
(br 165
(pk 5 16 0xc9e5b8e1ad4dae1309acfebbadce9ba5319feff1cc726cded792c9dd27b)
(br 97
(pk 6 25 0x2b0ac878ebd33b9d4e51f098c8264f8b0c42b275939b86b31d375f90a8ee8b6a2bca1e85cd37c572db2ca03935d35749632940a1b)
(br 109
(br 161
(pk 7 27 0xb2788d50c4d97eaa633099cd164b4c74dc64a8c2e994669b36dd8e9356348dd66bb3e8af0937bc9f1f86a2899ddfc8e4d6b04c2e9a6a1bfee9af48ed26160e0517c9a78a46d7bf466428d3973992cb63f191acb)
(br 101
(pk 5 22 0x71c26b64145cd6f313eec4490aaeb9d7dc85b6594a32b579275f119)
(pk 9 44 0x17f28de6f56bbee429b28f8bf89adc5809f654d66fdc72745b35b3ef8dd8d928d8edb1e61a9bd0f1909916cf9ac128b91553029befe598086c7286a32b1b484f799368bbf808d11227031afff61a8993c7e43c1379aec9e918d0c5b6e3b3cc70c75d8536d48afb9e23f7bd9b359663199e3326d3cf7e08dfa34ed785a91a6261775f177db66b9937a2c3f422a62c9adaf308fcaec1d76b78b905f120d14bb90685cf19458328b2acb2abe9e61378fc352796376a2d125f415ef527bf25baefd028e3956cd3948b06b7eb1d573d0bba6ae9bc3535a3b8c986fe3444bcc4e1d6073e277fc346796c6afd3ba5b326745c44b6cc71f862753644ca9b645197d9b21ab077eb449f73f3a99abf8989c4482790dfd637984c449ddc3eabe038c914d92742786b7f112276bb2a203950ab589df71a6fc6a91d552e3995c0abb3396a2771cd6025b67dff0aaaf8d22b3eeb0c256917aacfadbd4d6a3a5dcce54736d4cd22a3b985434d47188e96501c67764f26ee5f5acb9ec283b8d5214ce3fcc85a34e7167cde425b77dd525b652e2249d7ddb7372b3dc269ac126f212fdef7986a1b08793d3e5a8ade6970dbfe38a1e32351a330c1ea6b67880e3c48b6e5a72236a2b14d529bc6e9b3e2c9bdcf5fc51356f78622b7dc9b75908214c62b7fc4dc743c7bb82ef3191a91b3d1f0eb6bba6c1d3c26f333c0abb72d1c6b1139d466188c9b231863278d411b65210c6d6bd1d30957426d705789c4ecf7ef1bf466b75ea2cdfa4a8d30f0d58e26ce50292d1dcea5f9bf7dc85ea3188e85d437dcc766b58ba83e32b1b3e979b90f258cd16429b84c799b21a8a90beef18cadbefc4e03aac9)))
(br 110
(pk 6 31 0x1624e45466b4869151dce2d99b8897dd175fcd5dd985579363d51d17696bafe4d8ce497d3389f2eee84dff183869558df71748efb64d6ed235215c89bdd8bc872cde1b19)
(br 103
(pk 9 36 0xcb4dc395099bab3e650c4d17c0755046df4ce2789895e7d37b11a5d0ae5d599cad48c693753b049c4a32782eac7d631a6e5e5129dc15eb90d99cfd9a0474b3bf86a110966cd67c8bf6fe6eacbf4ee4295a672a213ec82d7eb53b2b40a1bd292f341f3a81ab191d9f552372fca35d8a26f2153501069059f2a03b35a5d5a48642d2a436677f36b2eaca883b80e55aed2572b13fcb32b466f5679d5960a86ac616af2c9b9596cd4865191c6a8080e7de92867f85ab6224dfb9edb13c6f23adf48144ea4cf9b9efd3d95c34276db5cff5b9532ead24c7f145c39ea9a4ac5ea4c25f9653d9464179b2ccee7404072a83eb923bfe3f45b48169a716cd80985ff6bae506efa8e936f51173e869856ed2837a9563aaf9c4616b65a2ec9855ae7f9a975bed969b80b4ada137efd6d9cf8e1880a345dfdf12a93c70da79bf0b510cbba86d20275251261046755c9162683e189f109e4d2e67cae2a8b5b93d7f1246b992d765a9a76d434b80e661e71d769d01aafb4b6a6701d9f1790cdcf67125a6294ce6879375d9ca6717995cc5864c6cb6b89c24c9b6da2ec99ac36d9002558dd07cddc119e26fc965b66a4802f3550c6070c4d950cea5abee262a91c6482d3b62a86cccbf4bbaa153896d430c524d91c4b51f89cb6633c59a32e62389d8a555b868e2589c5b64e9513b25a6fdacbf45d7dd430c44eb19b2e6eb084ab6d779319826cfcc7278e35)
(pk 8 37 0x10f92974e5532f0a993ca33f30808232d5e34e4ff0b4bc1f93cff5bb265e55475352582fb34664d45dea491554c07258085a095be94ba174c4eb11c42b272a564c118a95d720958ac655028d3b6a90f1f9e251addb64d90bd411aec85d2e7ba6fd3d8851acb92fb20a5c6a73e386d7a32130fdff64d8aef87b8d44cd485307734d236580e05d1f43dc70fc4289a93279771ee133c55f6db26429cba5cf0d95a57008d00a1ed2f5203a3e168bacd2dbde652392eea2c661f67eb7398a8d501c590d359559f7a93dce9ed242a91d132f51d4d417c66a1b344915208d56345becd619e7e4f5b3df8b2e7a5325e943f1))))))))
(br 147
(pk 7 31 0x4ec1e596a574dd7f6da1e5fc4d9ce5996cff17b2c88cbe8537fc26912119cabd466f37dc9d0d4737fe1f0651fcaed2485690d0a99d46cc46692d137ae5ce9ddd99ad7a5b1f96acd66c595ba0c0eaa9cc48e4232454b75bcc354bbf59b66a0d7af57dfe59615c68cc2642add2e8365b1db636c3)
(br 151
(br 110
(pk 9 44 0x336ed2a54ece20d2a95e0ddff6b5394196db28cd3c655b97d614ddd8a9889d937e9b64764e6e2fed2f8e1f582159aafe1a86cfcdce2a4d0fa776b5062a1bec36cad8895fc355b91b8e54f01d8526c4c32669b666ef52715fd9f7dda21abd4826fa556e9dc6687d4ed8a42be2db1a69ea191b93776042fe4db3ed69adfabb572145e04b6714c44ec9993db6ca6ee0d23ae4a32096cff9ba77973c464b51f85da5cceaaea9ec8561b649b7c44e5fcd9754dfc982667327689d7f1573cb7390a49bc002cbeacc48393276fecd6896adb3fc2683ed9517cddd85199b2038d85fa50965f456329fe98beedf2231124fa6a13359366c9eee2fb3fecb42a0c1afb2fda47e558ebac692b4d6cb76a3cd48597dc4e1a977692151ebfa39f12152ae5f6df013cc49466730d6c899066ea76eb0360caad7ae5962747966558ead8b7ce41c5f90a698ad7f03125a7726d06334a0455b63666f760b63139817dde305f7fca33653125b2c4e20d965b5fdbe1aa54dc672578c544d8eb9cb5479911c31339841bb48c89466ec5572db6149b75485274971f26e4147ceddb7bba2193e616fa6b5d97778cd49ecbf26a724199a2fbf46519dbeb6c852fd2cb9a45543c3529119f3157fc0a7557c8a59c91d69ab452e5da3a77399ec5910f73929434b3356e73aabe451f8ac215be264465f44eb9dd62c95a5b4b8b6b3e7fc9649119edf74d4ea2b09b2efe362520b797f39a0dd684446d)
(br 104
(br 121
(pk 9 38 0x2b192b85ad6b14c2518da9aaf4cf0da0d1eff89a832ba120ea1904d6db47cdf65835693565fb9eb115b6d06fb9508f1e671758a8378c36ff934552d4ae025a72a28f78d88d7238c6d238d26a4577cf37d939bc7999ea9b149a1a03a57a4b20c5d2aa12a42b3dcdf388ba2f77c1dc0e6b1e9c074e562f35e5dd3a741f4faafb3583c839add583ba6ae76dbfe5a92cf7429ce954df0d3dc854d40768f6817042b946b15ad55e2b02edb39b9cde835e4cc1a5459a552a1391c5a11d06a9b15be8789e3e26f52910ff6f82e91468bcb6e748b35f747c2b5be79e592d1e77df715aba6f66a44cc258a42199e6672fd35479bc0a2f7d86f69353a97ecb3a74a6ff8ca6b7dd5f229ee4d66a1432796c3552a7e245dfe711dced7b1436055e9cf6dad2b8aa626b47a0c7337effe58326fa1eb54c4f365808aa54ac9601c8267b14f32391fa51f422143d1e676e1e667f3b2db6830774f74c5e3711aa0d8a8fb3ebd614f991dda01cf74282bd62887cefbf6b5298691f115ca46f5208121a95a42a3e12690ddacb52603beecd55e73db6f8097976a45b55ea58e934f750c8285cb528c5e368f3733e65fa6a38d237ddb614cde08e35bd3cccf58a58428d56216904d6ed33cdf5b10a413cc9ba4db21407575ea7343cf32d4de38da496777754b667869425f3c3558954cf13bfe239bdcf215623333c471a0af7eb9dff139be2b153f1ea6169b3eaf9e6552fc7eda7526ecd1f23986ae0af63a6faf4ed33c5d3ddb61aa68684b2ee285d912144743dadfa6d8cc9a94caeda95ab8d96fd7fcdf47ec528e547cea7b9348a472a8ccbd13a3e45215cf697565681496985da32962a69436e91c9)
(pk 9 42 0xf319c29146bb4075b834ccb51b262ff9ad9f6923aecb6fbb9dd62b9049ed36e5b946d21a549d01c08131faa6eb19b2c6c0985ac9ac6ae36d54b655d56ca086c741dcbf25b4b44854c4474c52379b2c070386d68f33dbf997d4a628a7d1596a5fbeebb58c3ea620978c65ff690d3c68fbeebb7df93a1268f05f6bc9a1ab916539398cd7913b0b5da6f4a2799da48e757b834cf2b5964b2147882fb82faedaf479ac12ef8e23242bbeb14b5c6798b294457dc9e3cd0a276b1a4535759f99a03f6e1b5a2d88fbdccf28ce796f52fd32ce665acbb43b4ad4a8f6fa055c91466b6565cf175fa33764467b4a6611504afb48bfcfcdf88f9f8d47723a2fbf465eee88614c1dcf6565352d59f6954dff43e42a469c8676474aed20aba05690d7f8a8ca21b5948d3951aec32055b00f9853cb11923e9efbf4a691b0dda2aeea3dffef8518d42d1563e886610a69c8aa67ad9ece61399069506a142703bb44c3f0d99d96b1adc4ebb2b129ca4e8cd1eb948c591577d395da3fb6df0ebc37986a272aa3d0627654bab4fa9c85abc92c5638b6c5d3a90a1348cce4e8b2bc904569eea9da428e2327de3d10d7958a8cf7eecd1dc34a9164122ec9e71c1e0cfb5ebfe4f769c4853cd2c82946f90a3cf6c1eda9fee785abc9d5d6ed09735a2ef9c531589d55f4d5792fddad2eb21fb99c5915906dc2b28c9a1909c19f30d07778d393fd7abb2a04446d))
(br 103
(br 64
(pk 7 26 0x5ee6ce3f3786c4bffb444e2df3a0f9fe2ba624d9fe1b7fe441ddb2a770d73d76db19eaf93642a171456e7f9f25b213fe44be8cae7aec7e5ab654c44e546dbfe98b9c87e4ca86388ce4c33c0bac4e3f73f0cbf)
(br 120
(pk 9 38 0x3b42d697a89dcef3f92171f8d3d9a935bed867ca7a0f862753652483879f6b0dea318c86af2eb3644480ebf86ac98f30b4beaf2354b2b7d35bac8ec1e78bbe1880e4d9d5daf9190dbec7e6f7385367e629dc4b5a973244c137cadcaaed67c8a2f39c9c7981359d7fe1e70641bb56e1a8356cb655cbd49b775f2169f6ae4b60f4eee7844ea04640bb86f3098c914ea6cac66f7c986d79d48a6f5760f1a41be4df5bae53920e0be9dceaf52412593a4b98263f5fc2f0ddbbe58533ced18da5f264ff326737cbd471a433ab9cd6c1cde67ac603936aee7b369dd087328d7af9209d6e5a8bab0a6f52565ea419b2bb4e4855cd639db8b95bbe5e6bb21111f85517bece6b7026f9d59cbf90b78ca4833bcc2604dedaadc5b276ca6b2d525a47e632a3ec36d205ea4b33d864c4aab725be59cb62ab9b9d24838cf319bc7e398d0899803addc524544ff7)
(br 60
(pk 6 36 0xe6db1377599c4edb0d4d79a126ef8ba11eaf1741287deee086c9aec1dc1bbbedf4665b0089cb62e8cd5f2f3c535286abc85d203b352597866f130d90444bd4b152e91a449b21)
(pk 9 36 0x25a4911b6545f41f63a225435e97d6760dcdf8cdd65b4b9ca33c4fa71428aa2f82313a097d3a773c12b91fb9dff496ca83ea1ac65afc95a06b491cb62a92e786bb08f865f4bf80ed118c6a9c92c03767b60f50d24844d23768275b2a61a5699c263f2af52ced7a6b0aa163a22469cdf9774ba862ea488ecfafe8354c96ea97702936679520b49d17df627d7a98cce1a9fe2ecc58e9516fa4f43e063ed13b9c64ff27d8c34ce679d4832e0c7da6707598adb9ce60533b5b52bca958b799ed216afe593b4f5399bc0bb505795101c12550d73b9e32cd0bd3d5c66fd068aa9126c356eeb035bc6f673dfbf4118fd532a8c6915b112220bbaba22b76f32c744dd9a224e85c33dbd6e27cb6fa5527e576488691cce19914bd3b88abfb4a46c2bd4bb5bea445166cabf4035452b49e7166dd654c1bd4b49ac2b59b83b390a5189ca88973afd258e350c5d11027b0091cae3f5bb2cb733a624b13b6762eb2d0b9bbb9d2209f7dff35bead945a14d9a91ac67a99756927fd965a88ae576360b23f274fa5b3e65fa936b214cbba866b66b3b76ac52e1945ed1352f525648a576fa73d1d9a38ae562eb58c071759b7ebbe16b3e5733899f30a6ed50d762b946475d9775884ddad25b38a7b6502011b73b2d241369e13672a8c61a276544118535e95966bb56322a49bdb2b0adf47e6786f3109c4b5338cb318099c36b617a5c3633df27a4bfe0fcc60255ea16cde271501cfa86db2d4631c50a937a89bee68a174a6fb862ea9ccb52799d0fb6dea3f491a806a9d97d98bd44dd52fd2985348c08910b523bfe5a8687df7494b905b60d52c9e5abbf8793))))
(br 102
(br 121
(pk 9 40 0xc9c79cc5d2d562d254506bd2fdd5489ac827cb79be9dc366c9f35e5ff26c7bfdc13b9929bd1eff84d2d8adb5d8044e4a2ebaa8f259097d7a9112c4608c1b9660ba4a2737e1a5d1e1325bdcd5a86fd5d86f6d9d6fe9b41f0d9557910bbf51e835d9d48735b218bee0717a6a3522cbee2b26f935b56950da2fbe18bcdec52b8d39a728bda23dcde9b20efffc9a2bc8bdf2fbb2cfc16d48667139d5e603a0fa07d355e49a6cabe9dca37fdce7bb35b6fb35b9ed2eac966f3522606b39a97dd352a29dd49b9c5d2d4c2f186c5efb53b6d9092261179be9f4b525b2cbf4766aba33bab9e2b5bc1eedf37a6c059642f94d6295d79bf862850771aa2bae24d90a6b2fdf7352bf85eb4a54ddd83b85d5fffe599bc041b4ba3c844297403ec57fc05960ee355631fa0caab1f9b71a27f844de3c74a2fa770465a99c4e4ba3cdeabc9ab694d62f5f91b62fc30daddce6f258ff6942fd2685eb66a51f9341905ff5d9904ff24b19e66afeb72fde337cc2fbb266b62a3ac6c289ce512d54cbefd6bd2b9e2bed3d20237f4dc88f9164ad20ed789dff6cac74d957deafd2a4969b1a7cadd96977a95dbfecd7e9ad228648fb2d8fc85d595acb6b5fa8379aed17c5b4f989db655ebd5790c4df497ddb66c883477614a8a7d6caf5352cd85d22da9157a47d7dad359f36e4181d24df7dd543956cff7a9a92b2ee95a92dabee4d9390babeeab3b0fa41365b56bc5b444a7d48af4bbfb80ed69be7cc6d492a485138d2a5fdf66f4bbba0502e6769191566914ea553fce70f)
(pk 9 30 0xdb4a3f693fdcf30a1f57562452ee47649b44966c7483becf3758cdbd3abecf305f208137894ea19b94ddcf690d3ebf52e51abe4727d7f095f2b77327d7f48bacad7eaf4d6414baecde1b27a753509b6c023334cd67573c17c35fa4e896e6834d5b66f4bb64619bc0aeb1f86dfcd92a2d29b33467837bba6ae7bba05fb71c6e75c905ff20dbd8dcf6569ac35764f7548f37a0dcc963f79b88a9d7d7f6d8e613394cd4ea7d3da869ab44f34b867e699b6c9b7dc96944b7dda55f3ce448ae79d4026c93a2c9a93c5fa973cc68058613259384486ce6cb2d86251a86ff92c0abb48adcd6413ccd4bee453f37878d463f4badcb66f19a5223278ba0902914ea1ae7ae5b641d23f285008058f4882437e42768abe0573cea550dc316c82de0773afddb66428c4edb365f726d96095e8159db6a42afc7d954d6097b8795ebac4e4d02ac56e5f95a32fbb6d1efd22c1827bcdf6db1909c1abed260e7f93afe6b7590afbe6841a2b3c352242afedebb09df926c857dc8a8796cde7e543986afe72c3c9b65a4586eb15192dc9))
(br 64
(pk 0 0 0x0)
(br 204
(pk 0 0 0x0)
(br 191
(pk 0 0 0x0)
(br 101
(pk 7 29 0x7337e69551e446598a81506126c1dda31a3e7b3ab9ec2a6afd35be5a239a6cd5afe5dbe402bb7c829ec84d5ae5621ab25abb4d49bed3e6e733d72453a89c36bf9ee2c95ab622402f9eb16d766409adaec863e0ff31a1f4799fe43fc33d90a32bb2b4a8d33dd225195a452a8a814d6c343e757fdd6427392f311)
(br 99
(pk 8 35 0x13627cb67566914aa0528d0f2d4cc926da9bba537a95ac98d21a9685b545e698949c6b17afe6c929ddd8dd9b2d5b6ae955cf12abad2c6e5a955b69a091386dfa2a26e70853327a6e0d2396a2a7b269cc9eb976a86d79d4d94dae378d1f1a4d61b155bbb51f31a1758c8f75b1cc857632d695a91a3e26cd25b48b5b46ab513bb87d25a5788ebefd7685d9f1566d9a555ba9d97743dda1b47d0bf464b53189de6e711)
(br 97
(pk 7 28 0x1be7309cf72aaf53b9bd29b77f06e21e4dac51f486c699368434fe44da53562257614cd6b109c974bcc734dcbea5cf73954311241c8434ce56f89c83a62ef8c862614e5a49b00fa219ed85215d6431f3777fc36cd0ce41a7b44b0ae785a092ee271f915ff01146058f6bc8fd3f27b5c86de6db11)
(br 91
(pk 6 22 0x4bde4729ee9b8c8a99c7e1a4b41a5c03ea5f756ed2aa725b26db239464d61b8f986f18fc5459211462a6725811cd0b88925a3e4236f3)
(br 95
(pk 9 38 0x3791dcf6bc9b1c6b8cd3012b8d5d8da5fa7772d35b262f1aacfb34f9ed11c349ba4025426fe5938f0081496bc6732a5af179f31aa9ddf7edb1967d9a1b76a6a2680aa685d7afbf63a28a6ab1b346748a8ab1e265fda454b6831a4c68f35bac7e1b4af2794e52e5573cf6b725a0db28fbfe2aafe8302adc3582185a0ee94cd5bf4b549f1c67fa7d1fb5eb957cc602c339807dac9522d9cdf2dfda2e99e1f2de0a025b418d3d84b05ddaf776891120bee7becad0c66b6bd9b375d88f6e7304731b5eb71f3dc7bfe10aed77c8386bb77403ed128be4d8236b5729c95ab19ac5fcad5d86a39bd6cf7efd7fd29a3fa44299e1acd5fc0231b360d2bd0ba53112ced765695537358a3b77fc22b959b1e7b2a335062a07ac04d0f8b4ad1ab747a3e36f316e637c9bc8e1f9bd0fa5c69d46f23c791fa5ff3d92c370f11)
(br 89
(pk 6 20 0x1bed9477145d58375c9bc311c6735fc0441cd33983be34f579ac072a98d1c6d06ed22ad92cf0cf6fd7fdea4b)
(br 93
(pk 8 32 0x7aa502b26e5a5aa3c4eed7cb0a9dc1b905e35892c9a009ce21a1e4ad6d1aaf19e26a482bb479993164cabe3cf98d506e6b269be2152aec0bac45e28fb53bbc643ccd373c6a769ba62bca6c2ad5ed913106eb72d58a7232ee86328de35b06e0be4199cde5b02a451e1aff48c2c9d5d572d5c6efa1f016fe8be9dc44a869b1839ee8369a5ae579f920a0f90716cbe97e31bbe4d92e3e10bc192d9bf30f359a936431977259b2cd6f9ec3656aec9b96ccf25936bf9773311)
(br 87
(pk 6 18 0x172043f334a61b05a42984a9029d45e326989d931a604544c9605b3182fa1f1129b2236192c08532a914b55c86c451f)
(br 84
(pk 6 21 0x1c5475ce9ead2ee96ec46a9e21b3a95d72e63d4ca934eec1d793597727cd978c4d1792a774d4838d3bc62763ae6ed37ae439e7c8ba57a2a267a96d2ddf)
(br 123
(pk 8 28 0x4a677ea62ed78d351e83edaa38da48e7cc646505923b3d0bb35a4dfb3e98955370b51e4e2a254789df232bb5a4b301239cc419ee9bdfd6cf6b715258cd33cc4aa2ee711a704b594fab1ac5cb49b19a6a05174aae67bf43eda9d49886d39024594786de33a8f7832abb57b9ae79369aad8a9ed6e1948a1a672cdcf754c0a2a6750cab9a95eed3a996c89b8627b8cad8fc6377c9b0d90b1f11)
(br 111
(pk 9 37 0x1dd50d9f3a89d1e58a867e8beefb4a6241ce634aca16ce654bada5289cff2a9d7353e936efb6ad940fb0a589557f3a97f7b8aabe2f7680e08a625717b534a354f9ac636984d4aba54bc6bcbec713ac7b6a8bda58e8a89c8e9b02e0299acfbec348ba4eee008beaf66991f93402557a8f129f6bc9151ed45d5b1d26d9d83b8373a9ee03b11b34aa122af771c6598e61a4d47bef499b64c678c12aeaa6b102827338ab35dd5fd9dbed5363ad3046b12697743ed25fce5139361ab65a889a91795a06326c35c403e355b55be99eeffc8e31b4a30449afbf1aa9dc3eb0ad65357eb7d2fc12e5a679146d152de92b45ef50e2f51509872a17498d9a67ac5ac9380aae8f73027471b4ad1fb9a3cb7726b02f5751eb92c95c2608a3ef58dcde7ccb569497c29a7728dda634a2df594ec17c260dcea78d36e7904aa7286813a3dc57ab9318bcd6b12b495be9044482333d0fbada7f4029acc651bc667aba2f0d022133dfb118da8be3554330b9e8e1a4d04b592b4ff33c94bfd2b90c65528caa3dccf9255fd62ae040ce07e6443f378146bd59a66cc26f575a525f7a73c4aef576a50082fbe44ecada38df6f1b496e3ccde60337316bfc7e5b4866a563669ac954348c0ae5a5682c8d69251ccdf8094687c5aeac299f358cad1113b75805c451eeb214253319758fd1e5b01d9e368bdb2ed1b3d86ffb42d395ea27d7ab4bb51f0bb88da56946b92b9ea56bb4ff5c96a9b3d85343e4a244bacfbb43c9140a555751ed2cd015cb1d352879e27337e4a5b334b)
(pk 8 36 0xce4a4284eb1914ea54c7c7188eac4cf43e4b0d43c8326c0c64b0547ca3698d1830fa549fe6f66af4345d015c62cbf5e31f89b319289d6c2cd888967667d5f43ccf7e8c7a5e71eeb5fc0c67ffdbf47d99eeb8337bc60af2150f89c356c44b7d6766689c7e31c7bcca91fb90b60be85dfa23af1abea9869a6a76bf95f5fcde216459b112097686b9e5451f59292d1f798626466c7999ec8395a1b)))))))))))))))))))
(br 110
(pk 8 39 0x147765b3992da24d93a5d9ae3ebfa862eb7c769eefb5fdbe0e63f1659f274aaff2ee5ab5d1769198ca4f956b251bf4965b58c8e350bfab5dacb2db7db541ba46f52336b5f1b120e698599597e4b0d562d2b77d94997e6ca547727ca334cbb907bb4f63a0f5cf9555d0126c4e7560e736b868ad3eafe26df48d851749f4e54578b69bbaf58525862518bafd7fcad4f20e94dea447772dcd0544e048e56a1a6a1a2dac28ca8fb449b1757f69bb63a0ef371372cd0f47ddd5fc9615ac69bafe9e699cc9f0ab9a8fbf57f136f990cbf5f667198476b5d89c561b373770d51709efd2db58c86469ddc35377588237544e8eeb719aed2cb8667f84cddc5b572ed691547baa67228fdf18b37b6c84fd5dafe36e7)
(br 103
(br 126
(pk 6 26 0x2afb91098cb01110d55eb75d8bcde6b64c2a48b7b1192c6a9ec0750c69dfac995d162f79bd4b15b706fba496a414bb0c9d)
(br 121
(pk 9 41 0x2dc3501cd933d7f3e4bfbe74bf4a3458446533b2c6c8571c28cbe89b3ef913b4b8350aeddaf5365965d85541915ff3990a357e9bd233fd96bb2f13b37e970238c58d6f06676584d234ba490adf0e3a0d769761a4811945bce466201c044c4696c4ee75bb8ecb6d80c199f66c7556f06130d74515e5f9ab0faaf9466173d62ee96d27269dc55bf82dc190a3561a4a2d6e3f7553697fb95f2a908bda4229bc4ec517a176db2d88cf9936abc26e9b9e2251de0ea6919ec7990955b62f215f70c5cf3d9858af564cf984d2366efe1a6b02635bb76b0cdfa4883799b2f8c8adc135fd9317ac5da713952333addbe5abf47e541a130897604311c6cb493650f1f9995cf8a461b5d96d88cbf73d7acda2d24df33ce6ff832116b522928b212a46a8d386e941f3e65fa9373dd339bfe8baf363658d137c8a0243a4f9b362c89dce8baecbf17526ddfa57245865565a2efbaa66b0b2bccab394a97e67a48355cfc2e8bc856eeeac42d492d8fd3e95d96fd7562acf89d36753643fc9ee9db65b2133caa32b1a4adc6a189a2799cc056e42550d58d1776aecbb1aa725aa5f862e71f87eae6ce4c26e861a9316199ce6331b4e534c69c8b3f58b2d76f36d81ac1aa862c9bb42d2ba49b22a2619db5efb6d4f628a2e616b28374ca8d5738c5e3a0edcf9b3e42c8b35969f5dd091b3e190484b6c75a20bee748b4751d6697d4436b25dd729f583854fcd64b4f98d53d9bf65ac622c98112da445ff61b64cc85b4f64e493c8695d9b174277fd7)
(pk 7 32 0x1cc05bee3b5c369ebb1b7f2bf89d36466db4f2fa274c436350b5167c42d774de1b37e272fafd5ca62db58dda2620a5c36ff9bda49d58d0f5bafe1ab8edb3291819efe7bf0f29125ab95b13dac44b96b7d5e95116ec96277e85a2eb6ab19ec4133d6323b4c59bf1aa2b99e3f278da5c22afe7db5e1e50bad889697a948a5792d6fa34e6b2bf2b779802d2fa26540bccd9197c49ebbcb)))
(br 157
(br 104
(pk 9 37 0x2d8ab3e6b08953628aa2c09efd7603804b6568aa549ed9f58b451f7fdc757d237686c667693a7bb34e50d8a2570579350fa3b8cc2a03f61267bf71ce691ac4652bf53d16335289da48ecd85a6b47c559f07d557689a3c1286dfe737d8a96a87b8eecd23695dbf53cd34c5728b139fadc2ebbe879ece2ed5b91c7ee386d1416809da2a1aa79ed72331751e3396e5a0d4e62a8ba6588c5b5da14d57b2636a1e1d48e359afd1b4b6e391f228a9fadc36ed47716c5d66d9d80e092fd6e1b4a334f0b5e33fe6b66bb72d72278fcaa32c9b5c03bfe8fb3ecb2fddad709a2a45098c2ab3616bb56eefabefbb45f68b58b268f914fcc1d29f9997dce9adacb3e321faddda6b1fe330177cd672bec24c8dccbed659f73a78ac4e6cb3dbb53c367e9945814479dbe009cabd20baa47774df33ec538bc66b37bb42d3aa3e2afb9148e2674e5abd4951154fcd7b70ff4a13ddc758aaf01c1c47f83914f66b3aa7d769bbb3638df65a966d2f56586dbe1947d62cb2cdb79f4e4d31be26195b20e196b8a9ed6e69b97d219a935b2c6a9e5e4b)
(pk 9 45 0x34c0c8fd376c8537dc255ee8bac4f1f526b70d816d962b17194dce2d955beef75c6453b5962736510c546375618ae34a6ee9cd857393e027baa87f91cce7127b5d6d2e2a339adf09e6773aafb3e9b8ab7ceacbbfb1d5c9076d9bc844576c564d0f02fea9a7eb8ca2e88ea7d43c125e2a169bd475a24f98fd72b748a3deafe6eadd31380ed6596e72539a6e7b99ca94b8cdf3c7026b1adbac9e2a51e3191e4a1a7137ad8896bc17c2cf593dd989da4eb398ce5999acdaecaef7689489378391bbde94c4e42d28f10f967f68f5e89da5d6714509d532b9667166b49d5bcafc92dc70fd633d99fae78adc652e1b117993a479acffbe5ce1308e6b0da1e4ebe48e9cd3d2e98b7db61f9d57a4f211a45b3580ed204eee38dc77ea5cb5f90698bc11845224d92bc67e1a039665aacfbfef533f1cbbaaf6f93dc4c622eb95df6cb15cd68eebf914eaa9ae4debcb4b6c310d6b1fb3395dea576db4f19887936cf9d40bbd49a90d27d22052b57fbb2230770579ecd6e7aba5ddd53385dd0f20bfcb36b8ff6c95a1304dc456c8a218cdfa78922d75fcb3673da7b7c270d5fd963f2533a4479b5c513aa3d9afb80e735bb6f8e41ca955ee98da5eaf2abdad4fa2f33ae49e6b27c3cb49368ee98a459a8864bf27cb798ca8d72f3235))
(br 163
(br 62
(pk 7 43 0x17b9f57dac0a455c8cadc24c2d61557aec962f7a9339596d4719fe5197720b96ac5dd39a2cd145c55f6775c7251fabee79adf6d958591139170f5d3504be4f91b06df2e399b260ff5c371e1159f011171d220125bbfb6c6ed69a62c86a72095b548bef9f66b5baedaa02c6e83e6986a78172464fc43133cd9)
(br 104
(pk 8 38 0x2148aafbcd9347dd519d701c120f3cf86a11d70110afb5caf5ef01c122fa9b44997cded7a2c4eee85a98bfe214025b3fd31629ee5f86bfe4bd71aa595635e44e6f4a8f78c8f22b1507d793791ddaff9f90b99ad167c0776bd51ef302ebcac42d458a8244d0fc334c4f6d97d6b2bcbb35cb5e8f75434255bbed718b2ee89c5ec50b572c9b8ee5af5412d52cd1e1a3684f5c85457ac49a6bad97ee7a628b6fb9cdb09a44968f1fb6a997daca2d0f2d9986bbdc6a2daed60f20e8b6d8ccd63f489bebcc90851937d1e8b7dac62090abcb26915b0afdd9f41f3dfb9c965fa53d74235824eddcbee73959f20ee7868fd1ecf)
(pk 9 42 0x21e16b074292c6e94d1dcf7ef4e7ccd4a2fa7d55ec55ebb5857bc8aeccf72ad1e091399d43259feb7388c89ad659d80bc6e75c92c2d209fe337ab442f114d6cfafe32a8e969cfcccbe3373d9af55b2582f9efcf9a533dadd0aaf0a8bcf15d9933aa6b10d1ac8513b68bed631aaed4a62dc9258cce3a8e97d6b2f56a265f05f7a92a48e22466415d9363f61549bd385350dda5c76332725ada7bf2592d4a6844e1b86bd0aa2d6300b916050d7106e14c118d566b96cc5b4e7bf73a4b12fed637dfbb70c03e272cc7aaf56d868b0d34cb39232225ba6ecfc7ebbe41aaa996daef919b34f7e0dd7a7b228159327a3f0c6cf933c5b7f9f9bf99efd29bba6c817e7d1efb7dc9bc337d7adb19f279b24de19be850ab8e857968b9dff58c6507cbf33c67b35b642b44e5219264d2486df5cde03a1e1e6e6db7a90452dac952e5a6f479ed8a92878d8d464ddf26d17d713997db557199c9f37e4abd768fd7f01c9a669340a2686966f558c9b3cf5e5a7356e7afe4a06bc5ad2bdad5e8b29cbee4b34dff12e4a2bdb6b947c4a3354daf0c57f5e5dab17ddff1b1173a1ef90c9ebbee8bb3c7fbe49bbf90a03b24ca968b347317be404beb262737ae5ea4d9f376f7725bcc9a878d4547c89daf4e5250f359ede602d6d145ce54bb49aaebfef57dc54664da3e6c9bf9f1b269a4a1e41c668f8dae76daed8a8b3993c246db359f13e184576f90dc7892714dcd68e7b5ba3c7d9ad9afbe1a2d7f5c8aadd1faeb1a113)))
(pk 8 39 0xf884c6691174b576b34f6e99a964c4ecf8851986a5cd6df7c81325e19969eed78d3938a3e8796cdf04c9e7147de32ad96279a90d6f9bd1e9cfc4bc85de3139adf61a2e9bc16814b6c1c966cb269bbd52e1347e1b36a1a1e05cf73857a9b0a4d73a451e9b8144e5f9b28b86a1c41953bb3b45d8ad7dfc95163f7c5daf4e5a954aff3d5d4a7227cc0a42ba655bcd793651ec98cb6c3f67c959a6b2146a5fa6e132a7684dada0dd71a5373dd9af2595ff47a3e272590a8b2a85d9b93e5fafedf27233caa9b8b14d8ca2efe36bb49626d954ed230655745de61a8dd7))))))))))
(br 84
(br 104
(br 115
(pk 8 40 0x6145e5f7614567b2d99c95631740dae02e5be15e8a4d6069ec949e024b2dbef0a0af2c95c7015d9084ca93a9f30d50d2337ce24f2596d566eeee9a25b70a2b36d73d16d76a19157a6b175d642d196538a447f0b34582cd92aedea8f151ebc23f9289c96452daec0674ef79ce1ed74899b192ac94da2afbd42612224526b2b90b7c3ebbb0601dd2998e8f0322beed748e8f6985018144e6776b5d1ec109aedf6b1a44452bbad632ca6757d7a4b4882d9b114b29773099cf572ed5db5d241714b879d5424db6a1c36768c176fdd9f37c04e291b46b191555219a9366671550e45492ca2af09a90d9b37a8e35d8c129c30fc2c5b4f758c7f20e4424d565e4c677741379ab2fc85)
(br 145
(pk 9 42 0x2a12cfe83ed95d98370fa4f2d6beef185305f58a3ed72095cb61a1fcacf9aa63268c6cc75e5566ac847e75378829c928fe6f3e6698a5b6428faf21aa0c06b46651ef521798647f15a50fa6fceaab486eea44c77dcba74e13239963956e9246ee5f1c6d684d3165b8ed7af5ef0b4248b78ea4c1dc267bb146d77d357eac6b11903774b61ea4804ade31c68ee5485e683e5f5f747d147dc8a02cb05a491cf41cb0f4b59f7dd9b1756ecb31c8e5b60a0c64ade312407c701278c84d0fb6daebd65befce910082dce3577485540c8591fc71aa0dcb374d2184d0fb6d9f35c3c356915b5a057eb2d298abd47f356ee90b3c0d5e36b90904ab691795c7ee507a1a452da4a45e667922ab0770facdb5de365f1ddd09bee851e200c2cb35896cf76973a5fb94c7486e7b5ebd2502e02cad3c8dc448373484eff96da63c15e63911a436b259b5eb1239adae4b214ae1042c8514869ccae6b1562967c8a0b98efbb5d29add08653c4480c6de3085d2fd7bc7e2ae38a45cb940bb4c7a4678c8e324b5cb4904851a225ae0228d093e4b2c595f73fcaa94c1f868cb48ab6cb5019772396516d21766bd7e984de544aae558dcf39bbaf502e164acb024cb6e533c0bb97cde5f90b24174850d31dcaffbd53d622246a63)
(br 133
(br 146
(pk 7 32 0xbb20e037de3c648dcf6d7152fdfaeab9c852502d96fd157a8c8d5e349012030b7dc857a847c5242b8a154ddd2a2672bc3935ff7e8ad432cdae4a4f71cf6f196a43992724b2392b9cdf25966375800dd60b9747a570d53171d76518c9bd249647158f2522362b5def2fc578657f49ab)
(pk 9 39 0x12b0da25d17b0e0b61bad6e923d3db9d33985cbe6f3a93106e9c90bad0f493792d5b99dae2f42ef51fb0cf533a3d0e3d50f060b4947bdddd5a07d6333bc65faa65731a86bb6192aacba74e47063fb17436cec0a1af4b01033086cab61b3b3fcf605239097baefd438fdd683d22895c16bd525a4ddcf732f88930a1dcbeafac6bd1fb0cbd5d08e1642871ea1ec32cdfacfb46f18c8218debd1ec93a74a6eb8f4506343df7068f43e050caed86fd7da4a1e8fd23f20ca55d2fa90cd60dd9b614950e55e683efbaf2912f5f775806728aa6a7a74ee9bc68341f7bdae63a3e32139afaac8ed23d29251b347ac63f5d93d35252e946bca45043de3f689eda30772a2a4d0b908a9eaadcbee7ac667239e638f2586fba44354c482bb017394b2b3e1a91cf51fb8e412125bbef79d70cb37386ad562cb45e622bee559b3d78e3c31949a35db0c0ba8784b3b5d86a9898e8f5b8fcd59d48ad1559961afdd86133d44323766cbc6b31d76d1a535e729156e217586a32d1aed966adc713bec7286a9e919acbd72eea459b05ec50b5ea1aaad7a4d5d9ceeab97d15dd2b2673591c56cd9e8a4b71399c5698b0abd42ecf85af54890bfecd808c66b0b05eaf8ad564572fb36d195835527203488a294c2d36632d7156caa4c24c26f1aa64566dfa417fc84ce47178067ac313b16d34d79069728d586271950de6912fc95560f46a4225f551d2093522a4d0fa283efba3ef798e85))
(br 121
(br 180
(pk 6 21 0x26a2e95df6a1928a82ded48eed25c3490d49606a4cc72d40d586341aaf529e93bb8e313b31d1f159295d56ead96fb8348a6f4e5248dcf6d795a4f43bd4f73be36416bba6a4f44736f889)
(br 188
(pk 8 40 0x1da42d71541e921daee754c34c2b135254bec36b7304f105a7202b7093754a30d9d3bdddcf3988973bd59635105357dc78fd4301bfad7a1f0c175d996c84362b4e5ca87993a73bb8891c6f19048f71e4b2cdab448f2bbecc24d68e0b652fd35ed3b5248274e75258fc51356576d4c29adb81ba60127bac5ceeaa86f189c9e366f32565cbefd77cad7aa1ea5f73c0bb1d1124120ebd01f46b83daa3a3ec0694ccbb63c7e1831e06d2d7278bedd970660af45e5f9bc16093560d59f15a4a72e39d3bd4eacb526ea8fdcf356f7a1e2daef8180b768d4d580e0c449579a0faf25f448c26b19523f028ba34eee41db6479783bb2d0f6bc8efbadcb198fdaa4c018587e8f6fb2d498ca544d589c756765e41d8a47db887aaca8897dddb06d755)
(pk 9 37 0x4394487d20ed763a46e27a517a49ab50c85c36d7b0d6ea18adda6ccce2f4e5ae1a85ba2c133eea9b343a0a0faf21bf0687a864b679d397a0b213fd83f73d9ee0bd1ed118e2cb1454ae1ab9d39659356ea18c7d147d79ed5268796e02c335aba2b7a67b9e6ad853393533a3cba0af0c55395e9bed799d631a06e993dae0f3f576adc6745b7061ec040b8576b0d2435fbaa8c537e0cb5356b18a28792a49497e012272d8ffa7a21b2c2d7b9d3b96ae56ee7216fa4320e0279b160c66d535e8ac82d777c0bb7dff5c9e6569838acdf426382b216f8495dfa02e38eafb54cdf7e9d3a532cdc704c79651a20d3d96db73a3d292c7fa3cf367c8f80ba3ec5832ee32849d3a4be63a0f96ae99650851e7b196d4257a6f82bcb563aefba6594ea1f5aeaa37c9e679e6d72b6dc2dc1addae7e90cae4a5e1be90cf99d60c24ca9659e61be125b0d1ab1d5ba3ce9c03e276db5311395cbf2ca545107e6f82eda9e6b9159ada27b252b291b6c964114a93145219514c4c77662f2ba3e2b0e155af821a0d093a72514521e1ac692ab0f343a6abc84d498a21a051550d1e67834cffb356e38ca36b6d73afb99cc755e9)))
(pk 7 29 0xdbaac31937db4e2da2883b96abc99ee541f1120ddeacb30cd16f8ba32224cf06eef90b4692aa90cbf6936602669dc86c736bce2ef8080531ed19402558ae749e3bd4856e0b43de602adc5e2a9287b0ddaaa8a493488362739a496c0426f7a1c16d19bed1526eac44b4bd4856eaf98e8515583f73a7)))))
(br 146
(br 120
(pk 8 46 0x237a1dea4545da45106e5a8a41217b392d24729e3c237d0e64d599f6daafb5116d279077756558a2b722b159b148fc96bb175246d5e572b126bd4313dc9f2d4dee1bf82ca0efe5fd15ce896e62768701138198d0fbe4540e36fb3f0647250daf206ebcb9eecdce3f7daf452455c92e0a2eb150cb5145d5aec4e43aba48eb4f8964f86205badca777057bf9a9373a1f5b6a1f3089c8a7332f4fc22a4e8cd96aae85ce2022a74ee744e920656f188f398bcaa4abd13b5d8146d73adb4562743ba633812897fdf76d8a5176098cb6eb157ce18f4262af91406171e3202924b09ff50ba0a81cee74e4935261f4bf5d84c8ddf694ca896560b49562972a5d24acd5bc60dcd91eb0de6f79d5d5)
(br 96
(pk 9 34 0x114a8f51e2f3aa2e03378bae739b860c36f525af79ac95963201abe422775d9e8a89c8ecdc791ba21ba690ce6d79ac948514be4193d214791dd35cbe4524ae7a17399af49ec3d0d50717708a7684649f48c945404072409154195439a6a1f32b708aaa4137bd509ac8b9f93e2ca94ce502a8a6f5c7ff27c675a613dcaa4a6b5cbd46acdb75ef0d01ab74f5a403e90cf9907046b925a276299c17c349f2ca56a6e0d784f69766c9ef7a4a2fcfc724854aa42a48d34367c54d6429345d0196ecda6e919ccd608c4e717380ca945e0c9e090a86a4203f5e3b2d2e7f1c62f19028f5a5504bd56f8ecb4939ae5ce97196e8586e8a8fe8705b495a71014dd0835c74fa4bf989d72bb0d41a42928b202d2a4ca246d7e955ef3599c52611945dd342e2a872ac03193f88b9548a7af925150e6169c506cfbde05211573c651494344a1a8542e672a81b878e71dba036716cc08c89cae3b1419a6d6484aa3ff1def2535af5cebb5c8d5ca560d8082e437239eabe2d4de85c2d7a7bbc61a9ac3d2a031e0d5291197ed70ab5c85f6097c91c12ef4eb5f2973cd7a467693586aeb8b9fd0e0e52b0971d9b2a86b5d2ee702456b641359c7251fdcecb42a49cc5f81805f8eb94b9cfd471cb29140c357fda49ec577c56974b45dbaf7e19ab)
(br 70
(pk 0 0 0x0)
(br 62
(pk 0 0 0x0)
(br 66
(pk 0 0 0x0)
(br 102
(br 64
(pk 8 31 0xdaf52138b6c03e4465a8171959d9e26b14af596617e9792ace2bfbd4fe1ae73ba64df16298a784ce632561ebf23d2a90ae1253fb0405767cc719ec4e5f82f86bfe2f37cbfb3e290d378099cd36dbd41dce50f45e642ad7f2f0d22aa9ac95ba418f51e2aafb05c2428185b2f1e80d88dd328cdfbe5ea1a2969378c91c96a2efd7396a6b60e4a3f9661b5d95f1c1fe96572515997565dd299b2f7aedf205dae130967e3d0fadb4ab6ba14aa1544dc7658ac852a0bc09bcd33886a1de34c5ce3d50bae5dd963f9ff014a5a894347f9900fb44a97cb64f2eeeb439552dba43a3c3343497cb527badce89c5e4b1cdaf25814968b23f17dfcbba53615f2422a27533afe8503c3)
(br 196
(br 99
(pk 7 40 0x87658df35815ff6daf2cb71c0caa512e981268718e2e05b2dfa9c914593f354cb3029773ddb4e5f5d362aec26db04bd592694d0e5593dd6b927df3a45d7bdb689f4a553f8033782c65720965b6d3c5d37e9ecd6630dbac35ce4b27f08b70d70859ebf274e4f759ec2f214ea6f7549a047ae76d9bebb43e4c50bf596dd1f27f708c64f7fc132502fd37d76b96d86cf64b2b)
(pk 9 47 0x15212429a935a4345d761b7ebecf99edb52a22cbee55589156edb0cb796acb2f14a07d8ea6a36bb326832b72f5db2d626b33e91fc6551d1ba6f870ff32711a0126a627f8be0c718d61b7bc70bd5312f304ce4d6f51d3a9ac5665966a420ece3fb849a6b42b1dcf84d323750afd0f2cb1fd474b28174389a56b786b1d1940c2f3752984df727dd991c062ebde4a18c68f43661260b84de6e86966ffbc6989d38177681f2292b9da4aafd2d98ceafa9bf6fa10bfe26e75c9cc17d0f8feea95b883b92d36d1743a07d3563a5a915ceda9840b0d818fe6f0d1e3a572774e7ea6fc7a2b257559667e418cdd6da1f37979acaa1a3f80c7a6fc36fd2539b9dea1ebfef19ece50db5ee10166ebdcbd5d2ac71ae3526fb868067b6daaeb3e1f86b3e5e0de17e86cbe9563ea141dc3751737a0cbdef0774d4df92d73bc61b2b8a4943fa0cf6dce1d21499c345e135ba43060eedb7fdea38c36737c89642631ba0ddad2b2533c700a1d03ec741dcb5195f6e39bc18c68bdfa9aa9335928fc8a6f2a25f93c0cab1f68745c5ea5f28922a532797715aec7e297ca6a6a494c7a5d537e87dbebad963d0269a0b256d90e4f3fcea2f19696db8ebb027890e4a2f00d0e4a8552fb7d27977739bf6d8f4ab4b38e6725cb6e825815f2097a9efa452fb990f241d964b4d3238b22b7bc8501aec362e95c389f9bcdd659fef93092d7dcae2c93dd6948a7f2ae185b2598c943c8a29aa1f4e4a37aa2e0578c266fd5306e4f0d239ec564fbba42184c60bc34c64abcbc6eab749e428ba1596026a41ddd64b5f2df))
(br 240
(pk 0 0 0x0)
(br 152
(pk 5 22 0xc670808feea93cce7537c5f5f497d4996ab6d58b05dd75b2caefb15)
(br 103
(pk 7 29 0x84df71cb318d867105e274557cce3d27868bae137e569adfa3f8a4958618c24c3e9517ea723f74c522757cab1fc3fb743feb9b6611fcdfc24a850776938eaf9550bb6d0093171c846d6db066fcf135b4946da9ecdf0d5eb75fa4b452619fdaee1252a0ffc7098c6f932e57bb837)
(br 157
(pk 7 30 0x5e1b01b7d67c9ebd34fc9bed72b8f41f97b745402c9ff2bcb9cad4c4b66378d0f95dc702dbe6c92dd6d75d8f4dd1093cdf2a3cbab029544c48a6eac4ad2ee633d87d486eb1fda50e671e93c16c84dda1fc95a4b4963a8ffc702dba933dfb5caecb0e5f92d8febd2b48ad2051392d6b9cd966f8172fdc2541ad26e885a78e5f95dd641c6d43b9ccaadcbe4a6b)
(br 220
(pk 8 28 0x5ebd47bdea197efb14a174ee7533e96da2e90a0abd4bdd9bee2e90a5714863870d43eeb1fb0c54cc642cb1eb8e4d0d3aa1aaa81f75b14a314b4b39866fadceaeb2b977279c709809657dcf6f5365fa42d649e6743bacaecf82e77742e554a6bdd76e86c0947bde4d2d81709ac5965195cf6d725afd2b4644e364ad7fce6fd49259095dc7478d0bb4c4c6e392deadb2f6b90b2c52fd2b5ba71f9c92bd0d73e915e10bd922ab92baca048ab95b4ee9b14d95bb6d25a30df35f47b24c3c86dce9ecae8718ca8b6d294ee7ca144c49642d7c795d967b27bf5aee16290a326e974aa5fbde7f)
(pk 9 40 0x1fcdd75af4eea624dea96a95c85f6754780a6f47c85f609774eaf92cdef3d95dfa2e93d0e13139018f3fe711524902e77dbd3af28eef509ebc7196a93ce6f947e90ffde63377085fccdf13e09c343e5dca92cdfae76b9ade3be4ddf4a8e984aedd4514447deb6537b0405b852dadaf775e4c17751f319462cfdca4c137586ce71c52877fcce4f256bb2cae8f70909bef92a375b2804ca43531f971cdf375ae24c792fa4a369545950ed2ea994a60ee6c9515d8bc7563c3fb8ee17393e7fb6df6c50d292b9be2f25012aaf2325f5be86f374c6872b9be32b283bbba544df8e3091650fbd982947b5c849e6f9f80be4a85f6e5f8c332b75d8ba0b278257a877c8bd1f80d9265a70433e71e2778d86eaca371d25f2230773647196a23a329558abb609be2f73a4f3db5c60848c847df309196f5e517c0967654a685f5f6b88406bdfb2eedb7c9b2c55de934db98cdf4eabd049772cc597c83b8fd0faecafdb9b2c17587c995be957d1f1ebed5d6fad71f978ba1e5796daa3ac530bf4aedd096b8e5b27909bea32a8a0dd019f89c8e3d67cbc3186dae5281f766384364b4fda8bd38d390773a7b8cba62f153591cf6d7148f468b8f6d28d6f1c045412f90f6e386c8e6b6b86966ce81f7daec8af7af46b258198c7cc39fcdb4ae11e40aead0ae5))))))))
(pk 9 41 0x5b75c1b9cdf96a45028f4ab65802e093e42de318c8fe1ffee9a956db1e9146c545201808ff24cb738c86db62adf3adba23e85d824285ed26f0dbf8172ac55a172689d82cfaf63d96632d8708fce6fb8a50a1c7345756bb6b27bbe572b726ac41aa99b2fba1cce4d8f6598c4e5b08f42633fa1f01758d8324b3647f4797731884aa271b4351ecb3640d1f37e87dd65b39c9154b81a6365bddce9c4ecaca6ac16158a54a1f1957aa1a3e712d9562a293652e731fdba3d0d25e691f9fe4d1b486dd03ea3a0af6b2bb029562cbf4b7179eef7740f9dddacaa6f5832dc857e8bdea369398d2eeb2d8a9622b2db9d1f15cb14884349af51b562cb25c790e27609b2b73dc6df23d016f85bc6d70ba273fd7a0dcacbfe42329735946d254b9d486c56b99d7f05a95b690a0ce9258b8342f5e89c8510a8f138d50cfcd219c40d1722e7f14bee3390728c344e8fd2d700c5e87058b2717dd2582970d3e66fb5d1e8401c799ce64232d28be5641b952a1ba6714943813186b5fdf685d82fb8a4aa0eea1bf59f69059c416bc664d5914f997d5d8d56d8b22dad64f70a6a766300c94672dff06e97154fe08e852abadb24f9145d7dd2e715fd35693dc7f7eb9f5c6bd0a4f985ae92eb17b69c10cdea1a6afb129522326bc6976d82c0a17b3954322abdd2043f9be32d75b6e8df1fdae3fecf996eb1572a1809d3b3b2d5b63d18ce52bc3)))))))
(br 96
(br 111
(br 127
(br 152
(pk 3 6 0x19b6bdff0b5dacb)
(br 196
(pk 8 37 0xf501825ce9e28864721482fff1c4b96876b8bf19cae137db3655253186b7d1e8ba7cceaea8d375952a7638dc77dae5df0597e1f46562915d53e63fa6a7bbfef19349ebb12956915a5e92d18f53e6f023ac5ed2214122f1ebeda5cc03e4461f48a36955249396069618dea78914df9bc7f6fa4b68cbb93d7687c26b611c94fe31bc6137fc2ecc62b776e5e3589a45435e328d3e7b21ffe2f75408f5965ab9c217fe9635)
(pk 9 39 0x268e8f268fcaefb27dbeb0a9a9e2bb43e3f93dd6efbefcdfb9ebd23cabfe5e8b2eb1f99c2418d28a8fd0e2c954a5b6b3b1ce292596cdee7a7705849a2bda36dad44d585a932345f289676f1a1cbd1a775694d725a82dae9269a1cea291f911b3b7e8bdcc56c50d44973d1c4c0bffb941dc449511db62b97fc04634384c02a76870be924f896730d49fe706a1c04ebc9525fa0b438ac793c56c55b06a2a5eab15d35aa93ef57dfb3b2a4ded454300d2ba641338fd0f93dff65aa61a84a32bb4ce3f550915a43356750ceaa4a2f7d92c04e78d5a89d59b13b486cedd99052ecb55a5343b9d6da5458ba25e82d0e1323bb37ebd5b69cc54eba43d43808bce694d7e00a8c5672b9c163f6ba46f50278e1ccf748deaffa597e57158c6870bc328c6c12a9ed960687c56ff95cbf4d427c5a135dbfe09eb4ba1d8a2db4bd4ded167f5ccfabedb4ab0168c7f68fc1fc0b15ae789350fc9035e384c9f2ad96b93995caa3f47b15b575a5caebc3195de36bbd52e47b993d62cb2d5fffd451ca3fb8eb138fff78cb51e8bd299edea4b658d3fd27b9c470d54c9eb9178aa499d0efd2d82c26eaa1f0b41786a3826bd65a500f8961cf6d193d0f934cfa20685)))
(br 121
(br 196
(pk 8 27 0x438fe6915013fdcf0da1c83172a92d299e2ef87f092ba17eae5624a2d9a6872b9d424d1dd0f42e557d8b238e4d16a97dceb1d4775d9f32abbe36a495ab11fc2c922acd90a1f79be78fc96bbe5fb4931091588eaedaf7c9145436929f7e95d0b9d4681ba61fda4bf20e420b43955d59f3228b6de293d8f1c39a9011747f1b573dd98d03526c51790f9f3e6d25f83eae5bd0a0ee5715d58def2a97e9dc590345dd33d928bc7f2a35)
(pk 9 28 0x5b09be405c73b4857a9565a9feda82bc9e4af90de90d05f2ab04d31ad10c7cde342bab27954bc7180b34ce68545c69c17c8393d7a6b0d8bdf2fd74d722e9161c8b9a5eaee9cdd5439afb5eee5557585279a6fdd735c948545cee978fcde7ba1c44bde5a86954a8ed0d4856293cbc42ed10d49e7b214bdae553e62916ca824d13da5e1d9c0d6a5ae3997d37befb5a250b9e328e49acbed5d37934a85a0945cf7ef91b52992f4a10353952529bc8a42d70349556a98bc85623575e37750e2a6f7bbbab112f79ee5959d72ae9188a4235a07d25e37aaec2d6dbf2d452e544bd2a4b0d9ec9f178559def43855afa4d7439486c7856977a952efae33475e0eefbf0b49f1fc0b54c351526b5a93614d9252b8b609bd495740967cd6751f9f34d4352b8bc2642f943bb524d306934ce429a93e4ba25d2a25fb485ab940bb5e71d1f822d909a6022e8a2518bcad3fc16617e8fe1f3f6c26f02ac6d28e8fed21d1e052a47e05b05c73e6570a63f438b684d372a1e134baa61ae7950d8e54c4b6e7be5ce1af7bf4f748c972514d251879358fd5325175b52fcd309bf43511c0d7f5293e6b13a770ffda5f93414643053413c6d69278d3fcee8bde8503))
(br 133
(br 196
(pk 8 36 0x9678b5f170592d2a8b25f8ac06c1e544652372280a9101922ebd2e5f35675359ec562d74df2558594a573782c93e7f984b6aeba66b2782c56c5016bc43a52ee7c5daed1b07905232a6369a75ed1a532376a2977a737e35583cd593c82cf9d5f2022f0d8796d45d23c886a4fc968b24f37a511c940cf65722e4abb3569180d7e55a14910190be960f2ac264f2574c8a1e979a45ed5c91ea5f90c5c062fcd82abfe445267379295)
(pk 9 33 0x389a97fd9602572b4849ef56b99dd62f09ea9bbab9194e6fd7fc26677283ba436a291268aa916be8a49bfb4d586bed174e5629bc52670b2a2d275a3c845e75a86d79acd7bec59493569dd630148cd6d18f1ea1af69785d673aaab1405d7185a55689ee72a620294edd2ab2fc5b1ebbed27f92d8a6cbf5530d4518a2266714bfe33e2969472d97eeaaa64f615b50d8245d33a124fcb36488584d03693d8ad3b87b28a770d79d00fed8560f1743d3780dcf2686c9f615af179384cd28e6774d9b3580315ad93c5e477c952f5575a549b0786d9b2ee4125a506aed1e9ec26d94dfabacdbec826b1775cddf443d83721ed6948c16bd2fd56851ebaf3992d967faedb5208a2efb3b7c9545ea3827d69dd49b3b2d8a34201f7dfbe5a328972bfe559076889cde46ee9b5d2413a5bd47bd732f8da5b7c84c83ae4360b239bf48fd5d007a5d6bd3dbd4de2da879ee6c9055d7c95c36972f05d25819ed2e4f90737ee7bc61b5e9bc8efb24b8ed7af55c045f1e8a6ba170776149e87c16553dc0a5a8bddd3780dff1ea5f954e5edeb1544e4abd8f156447a82e292155c5f91529fca5ca8472fd7a929465010b4827f908e7a157a98bfe7fb3e2e97eeb3d9158a1343cddc52f90cef1ffcf6733fd0b94f74ef17))
(pk 7 26 0x10a5558b0a5f4cbe14db57f34d411b3b2b8bcbfc95dbaddad189d8a834dca2eac5229ab5e548aa1cb6e7b36e6271a72ee1a88eb9694383737e6b73d9f4d59b774b6264f4b93e26a09152b8d6948bbe2f216fecb023360496e73bba934ee7cc5e4f72d2086af51b))))
(br 97
(br 120
(pk 8 34 0xfe8f4e571a62b178d06d1911b1d4436bc839bf7bd171b4a360af52e4a574396c6439494fe06bde5f946d7add066ee1e66216ae571b9e7522b6550d7a4b2da93138190760809583f5e8695e62ea85a630d87efd7ca5d8abf86c12925b77c563dc7e1aef98cdf872a72def90102ee3a3c6d4b87a8fef85a9dcf62249e6fd24f75c8185966bb0f7c71fc63438bb69479152e2cf1c16f781a2e41c949eff)
(pk 9 30 0xaedd1e9a6bb708e2832fa05de33743f8fc3c5a30d80dfcad85047dff914ae50f88f5b25a44ad4b9bc354ddfa1b1c435019065601f1a774d17148fc2d4bac467e572e60dc3d304f70141baa323d032371c6574781edfc0b89d957df0fec4fcd06c28a4dd2d50fbc6bb4786a7b9cfe72c3d2fa0f4077f1f9767327cbffc93c3e9ecffa313b6142d395fe0193f242b43e092142d2d8fcd23f659ecbf7c9fd0e17e7b9fc0f7be563ff930a1c0c77db334ce63696caa3f47b75242cd770a0d373e45625b74521a6fc7f5cb5e6f0031fd399b86a4febf4b5145d0fdd82b05a5c04dd0378da345c355b92b3b1488e9e2b965883bf8089cce4a594dd1486835ed6153755691caab3d09170aaa624ac13d23778cdd45c9a6fcdecdad9c2cd95a9ba0c7f6a2db4de4ad23882dec3f82d0656d65a07c10d10d856230d4f9b3b66cbe9289d719edef194d6676bda40e3c2b709f9b05f2bb62ae5e32b80e4f1c022ecff4f9ac1b8acb57ea9db2c36b17546a276cd8a4967293c8f7c89193f77a4b4ee995d5d3dbc6973991eb6a3a0be4fe38116467b869a606640d0196c08fe4722ba6da89cce7b698f27b2c3dc7bd39d3bab2231a727a9db593dc85398da2e6e8585601195b28dfa78a9d97705f7bc364f78c064b9263))
(br 120
(pk 9 32 0x259cc4a7f27295a6cb8ed2b95d92d88e320a5c541672d77cced2734dc94e52a810d12acc4682c7aed12ee15aa621b453650e5453b8156c67338cc50e2ae520daf1791d632ab3e14c1b86dd69bae30aa6e8a6fd3b9515bb51259d5a496fe044e92067891e3855cac03eed492528c474969777de3690188b82ca19ed375b8274b0aced1dc96bb5ebf4aa3b464d3d2a3a81f526c281705f26bb327b3607942e5e324f3395830d6b285d5ae5d3254381bc2ae7b97f5d96c832a544ea2726b486b8496e7bbef193e36984ff3dc64768cc186b84b28e32ee3689c2d365cb5c75da5350c822e85adc0c8357d82675baf4ab26e55499350ec930432a2548cada92bc651a5c9f69498f020d098ca2fb1d6b2295d9772ad17693aa5dda4b69f20bd4a25cf27bbe1b20ec108b1e5a8a5f62b3e65449e7350def5d9652fd6328d1727d7f692dadc7e02e5ab496c5eb77685909a86f786a3dea415cbb3364ff454ee061605d28cce16f57669dcd606e105f2569289149ed2ee9a2e5be392de3b13188717bb4d971c06564f17f099b2552b00dd688641d396295dcf676af91bac6b9194f64b78d17192df1c02fda8bfc93d158510bfe832527beddf25b844119573fd76cdac572114f5a51e2abb3db0aefb5eb92cd6231819cceb155d6e5526e5f11290c1ddd99ab2a2db5cf66d4306e9723b447cbac96952533dfca24c26f45c712ee6f4b95d09d5c25619692b4b62f47baa51e8c09e27f)
(br 121
(br 102
(br 48
(pk 7 31 0x754bc06e7a3d0e2e82bdeeeda74a6d6b8495630219d3ef55d8bde30a3174dd2f2faa3adab594d5ef45dd30467b95c9a17b49ba1a87589978d96b92510a9d95a4a1a03bb025fdfd8550cea90b945b5ae4b)
(br 196
(pk 9 39 0x1ba540601b05facb7fa931a72cc10dd305f78cae324f7c9177bcdd5d9299c9e2b12b494601f35685df6f78a2cb4e4ce28c85486e99a942e54b2c512f02e08c0b6971d964232519bcfe10f1d96fb5df8c718558ab1b4bde2891c956ecb046d6485032bcc408374b34f9fe5dc57316b2cb2b49eb17e8daf60595c9e6117962ce38cad0ce05bdacb48177ea531fef6f78bac52523bc6430e6b10a362dac52cf11481b1528914b13fce216e392bab2d47ed2e142e079357313da6a55b6d02b04ce42b449e6b4862ef3cbf258d7aae443b481191062f3775c90763adaa931fcad6a2a3a0be94c852fcf64f2ee050e011fd6e877f8ba1b0b78c14ed6d72325e6f5d8fda406a3a5128af4a6c51fcaa16f9e396a4b054978ab664d78c857bc515d80d08a4f170869ac95ca5f40b0375ca732f1fc2f834386a6a38c062deb208c2de32e72c94966b256928da1a2e8236597ef1dd93cae04d6f7)
(pk 9 44 0x1fa16f9019ca6ad4327898b042c0be3b97c515265120bed77fbd44492c229840a6e9ee90cab659d4bf67c9f4e5ef3dfc294ca890778ced42b51138fe1ba1632d16f5e9784e557bceac109d6332f4ec29523f9fe22529bc6735e80b72b7a8ea4370934ad832b8c1ed7bdadcf07f2cd964b0f2b1213790a5ece058b2a175b81a5320e9a8d7f261379f26b6584c849f4e5ba5778d7b1e20d1eed5bd70dd5b4a4f0f958cff194d3352ceca945486cfb5dc73597742e5e6f47e9163288e7b66bb375a4b4e7770772b84d1ddf21ba553fd068f5eb3ebb0b0dd690be3907278069ca16bb951521b8495298d73faa6db4dd0192a1444950e5099f3112f79acab6544374d7ae74b378cf725b076292b5e1c08967fbd4842156e552f438a9baa3ae9b2c7f305c76935d8bd42c10d7a4af6293c409768f743fcac674ed453560b8e756be5f9bc44a62ead7ad72a2ecc8ed219768bdef78da5d52d4d92b47e4f3b4177bbaf5cf6bbd483ac68a0dd28baae502e520593c02595ea1c5d3c495e37c8ac42dd6ba14452b9ba035e8b6bd49f47ac60eef79549444b5ca32a4b1a5da432d582b9164aef50db5dc2f1b2c264b1f9edfa4317)))
(pk 8 41 0xf542b109197bd90a937a75e904f77caedacae47f02e23c785bab255b96c9899cef88ea62918d41b49e2e996a43bb44e4534a1d0bab526b73ddf2368fd76b91fcc108934dbd3562aa675174c12390abd33afe8348d850b45d04d737604f11bd06340c1549a7b02328160c06c930fad44a8959112e99bdb696abd153a8fe611fa1c8e396fe9bba289da4863c2c966e6e8e5a8f0d375239c8acaeb901c905d22cdcad491f8ab84dd1480c564396f192dae05be5a4343b506d33895216934ff5d8ba4b4b813c4aef1a6ae11f92bd442afef9174652e340d6e41cb6068bc8ad23f0b4bac63d963499fb51ebf8ba6f0186a100250a3d6d23d2a3ae98e37bc9e4ae12b8ac09a46b2d72f91f80e49bbc7))
(br 127
(pk 9 34 0xfe3227dcda41bbd4825696c5b1968a1615315caec0412954f72fc8a470d26a3c0638dd50233f256946f5364774aeff8ac0b850fbd47f423f06a5ae46a29daec560be03194852b9ca32f51a89819ef904e2b15c9ccd934436671759933ae4e706f4ef945c0bfe29048e632024de1009bc54e67f07f2a4ce42eec1bab7a7208a2e100fa2bc71af4c2ffc78ff46161634ec846b9616896bf96da4dea3a7cc719a69765934edd76a2cece6e174c7092cb632aa70956a2d77d9660eecf9bccbe973571e42a2e77d9b7fc964f2d2753997fd13be6cc79ee3f0abb56c852c6f54782c646a35cb4f52688eff9a62f6a26f479b21f51739483df2797567528902e28b5a730d7322f1490a032aa5db351d0fa751740ba2e734b12c6a6fd967bbda2bcddc84972d8f51ed11436bc0ad26572731ebd3bab33910c352a56dd3252bbaa6c8ab85177593c45ca8f5ae73193dbadc29b06fb1a24d3d6912ad89da62c52b8350355b692f6a2a3a8af76614d72c5208f4aee1ff8d373212784f76c8e5d174b1da7a42a764f364b62b4e1153aa3faca249a3fae4b6768a9797ed7b5d9b8345eec3db66daa47708fe4f82fa6a6fca36b2bb252b027593e612baedf64148d2e6f2512a15356ba2e7b8b78e25c9)
(br 133
(pk 9 46 0x2c648ed72bb143d00f4944b46e9b3b2395c036a2512db59dae48ef52bf685b3fc07dad254153f2595d378f12ccf1de309854e60327bfe130586ce2323461b239c60cdee3bfc96e9b87e5170559eafe4a4fb4904ad35c9506e130dd966d7f1d7a6f0f50796eabf48dcce8f3994623c82ed279e96c8ddc25686a4fb592fdaf33b49bd9b30a109a1c228d57f69774e501ac49601f3568be8af0776148e594969845170815df20b36b747bfefd3990a1693ce24233f239b44ae8f76c94b99b6295636af5fad7a1cce6f09f7fd9f6299df21aa44841748ddd2ee36814debfb48a32a5d61325a674395834b8242c059c4e601f16d50d7a5f5b2984cbe47b8cdfb594966c9e4177c96420580cd6c527956452102facaad727d432b946410b42a5b68c97091f8efd65a5cace38ae2e04f114806577a82bd6e4a6f196b8cbefa450effafe5600c9157ab2c4745cac878e137b)
(pk 9 39 0x7a42fe6a4ca25d5a6ab9278cabb5b89c949f0585e02f93e4afff585a6149139cc962b4af224f2429651aa4d10ceee78ae4d365b070a21692d828305bdaba1a8f6af914e1556a27525614ce699acde16905da4281aa0c9e360d3d0433c572cb7696a960f43614c828a550d4b327ae4d678bb48566db220c90321e3b9684c3d0d907c2512c75a367646e3f0586a1c739dffd4963277dbd352a4379cdda9296970593e421a89ccbec2a6af533706493031521469e28bfca1c2c437ac3533b0ab965a62c1caa910b78e42369cc6524dfae229ca3aa6c95e6e7b60a2e451527c35059290f1d9651bf5dd4b822cdec485df0b5474cbe0ee2ca5c82ff95492695ec74ac9d5857bd22272793e919cdc20b214e22a670babf9c5852ab36428ed0d42eed475a8b9e81f27c824a2c93cae34c351b0d06ab12b93d7273574f66ac1223a670b5a48528caf1d9606873781)))))))
(br 102
(br 176
(br 145
(pk 8 33 0x3d47aeb1fdc701b2c2f1e9084db64d5ebad223f8659fe5f7f2ace535baa41dae424f7bc9a274899338833192a777dcab2787973abcb0a594847a3faf4b6e3bc66b0eee0af4c6065418d5f27af4e57fdc7269464812d4f11f8564f6891a728dd52683743e427b3c496922da2766c89c7ed954347d1e2e80317b3b7da727150d1e6313b216fa87c7e8f85af4b649479cc84fccead79ad0fa0c17d767ffc99c7a58f1c6865c7e7)
(br 157
(pk 8 32 0x365a305a72dd37c4edd5af241dbeb0a2725a988bf98cdf68b2c3758e6fbe57feabbaa1bd5cbee7b5df745338fbf1df2b1253562e82cb6c51ee6cbba4e9096658baa4d6d4a3339b2bcbba5993add45f614d58ba7b2793e7964707cf8e6b156bcbbb074777d96da32542eee84d6201ac531574e57fd1e7fa72716d42d856ca55b74cb5ce606e179351582225219cd357757f2fff733b9ed718e6bbd2539e7dfbaeadef3abaa274ee5b156e7a2b5c4eca98c4a6541263a62b18c6cf929d4d6c142ec2908ba54b6533baa9e1c59f05b058380df75fcbceabfe54ae4f48bacacdf02788218f83c914a98c9e5b6faae95dd64eb46d725972dd35c424f0aa3d7227174d616f1ae314b5cc66720e64f143e22f1c689ebb2b484e2e3b5e4798c8ddd3339be7b2ecad723291e7)
(br 121
(pk 9 39 0xdd01934120ee3faf496f9728a5da25375525ff344650304367659b6cae00dba54d59a6b18babc924077a4f33bddd96224a204951f005c7eaf39ae8f7d928bcce35ea730dd5e92e1dc6e78371caae9acc725a277d8a529af56eed15304546d817aa3cd669bf49f4c4b6c328c1dcd4a3ed70d35692d11fb74bc31d39152f4782d43049ecd5bdee758a7568b9e67269fd63559d50d07f06fd5d113b4ee6ad3557d0b80fddd588f1381b5d6e47179bb8752a4045d1faf44ef7adc0c11cc776ebd1f6b27530a3dfadd04372f8236764b49e42c5138feeabded10fe7b27dff3fc7ef938a3f7a5e1793cdf54d8af79d4a84d755babd15d735dfa42cedd354def04b44c71ae539a293901589be6e825ff279754d9b9c8f0d7bc9f1913ac6ed0c53561bf5ce136ba2b040a4bdd19cdf490ee9bb8154c8ec36eb059694dd59d4849ee5f3045d1bb6e7526f8c16ebd82bb74572fbab278faf78dd1ad12f4d403cb895ab18a21a1294cf6b70465763bab07723be5ad0c5cea4a5148ff7f)
(pk 9 35 0x4bbf91465f3c737c5b76baabd5bbe41656aec9e42bcb5af79b65199ca9669173813b57f5ba4434fbb44b1beed1037bb909bbb05ce1f49e5cf1754330baa7526afe5fcf6348dcd5ba6598c73d9c525c76191d8e8a869add52f1ecac08a47e018bd6ed6af2f975435397e84b4934c591535bad791f8bf0c6cf74b343eb72b8ba9ab5aeabe72cb642178f4e24768cc7275ff5bb8e42926b754d995a457ca721ea4ab96604cb01baa4f9beed49e78f00b2dce5701b14521ace3dd7906e457384b31e3ceea6a98a1f228bc56e3f68ba7573b0a291f9b6e7926f9b386d6a3eb90b6a445e63bb5723f6bc9ebd37d272f5cc37c80dfaf1a723293dd5b45eee6ee2909b46fb98e4e84777596926b1502e7057ed5dcf42e7b1c727db786e75dbaa4f2b38e4f659fdfd2b7442f9157395c5651b15ef2c4f44e63a4856f973b462a7fa5339562d9d69608c8dcf6457a99c85f20b7eb14d614928acced71789117944be911946d95dd43ed7139344edfa29229ebe4c87a71c85dfa7af7a45f31e71cbc72949f75fd2c95d85edabe54be8af58c7ed191b82c1ba1f15b8e6b389f74a1eb38a5ae5407d558c5dd1569d4972fb9d05e7b7c8a8251ea1aadf777494d6f7edc313abf9347a4b31c8e6b2b4a33d9099c4b0b49614179e8bf8c47e0543e548dc69daf23be5d98ba5dd24b60b1497180955beef758cd335bbbdb8609dc3ed197d865da7a46e7558c5d35f38d71fcb34694cff7c8639e80df24a0dc4ec1dd853ab155f358add52282cce04f17e93e4257d7f4883731c258593ef55dae3257ddeefd358af0d1f3abce9e7f))))
(br 10
(pk 0 0 0x0)
(br 214
(pk 0 0 0x0)
(br 196
(br 56
(br 97
(pk 7 30 0x7fb5e5127337e87cab0d92dc71c7d79562ba7ad24af95d86c9e87c8a7f5e50f866f9866f88eae9295a835ba2f91b956512e99a93d8a5b68231fd1735b9eff278088bb070cdd4180b2d6d390773e50e648727c6cc638edb3770c0431fc9775cc9)
(br 111
(pk 8 40 0x31cff7bbb9e81f2ee6f09aecb619f530952d1388fc7f95c681ae2cb52fb15765dcdf1b4ae3f2b52c528712c26ee99ce2db6d3bddc52bcb447e15cb73d0e6f984d34a65c9278964ee39bfe69be41b9772d93d795c9ca8b9ff5d1a715d5ac50464773d634d48a4b434d6930e6a576f520e6171c214eae3b6d1fa2e45aea49beda77d868a8d3b15764b4bc71982a3a7e64f86232977046097bc24d1dc8395ab19a925a2c8fc5d0cedd87494d5f21b06eb8e9673aeb78920be2b0b9cc851a062d93cd30d15af792d7c8bdb5174719072d406eac11b44de850775e4ae73e48a9be94c60a5248e7a197a84ce2470bdef05bec96be4853787d3ee8eecdd335b9d04afda35d2743f2d5dd54dd36592d7d93cd66f24b74df8c871496e9cd7efbbac4b5f62c9feeb48953d4d3493fd5def4a1ea2e8a7f)
(pk 9 32 0x69157ab5aeaaf2c52b9355d35becad75946670313affaecffcb2ee5b6e8323d3fdff63b8ebb339c42d0e255dfc976d6bfe9c82fbc6b76b24b559cc0676eed82dc41dd792f2b46e96db6e39b37cbde1263fb6d7d92d174ff399918ecb45df25b7bc950e7f9cca95cf195681f65b6cff1648afb3595a8326a2e00dc2dd05b15ef229bc7f25acb74d6e4d7ca2e54af766312bde0b5b80d0e3d48969dcf6fa6fdd507772d3d946db575a4ce329e16def174d66317ec17ca53847f2aa3a6fcae1fe1d2238dd63d1824a6331cbf5d935b6eb2bb2d22dd279ce486cdf124968bed127522e750e0dc8a9c9acce55a0cc93dcf6bdc75e47e6f841b1cf180c0a2f7632671ea6990a166fb1d27951d6daf1907252ba58e7bfcb34e4962f37d3cf515e39cc05b8ec115766fbb448ad257020337c3651ae6498c7ad18d)))
(pk 8 33 0x3898e01395ad214ad8a6b2d5faf9493e4214d6e86dff158231c6eb7ea489a6ea5328be55872b1c34212a045d45c367892a7af22e405b16890464b41b90745dff63807d07dcf5e5f72d5299e292d17bc5273210db466fb8e188ff2c2b1e9be6e93c3f25f97a75e50f95692e3f389673157aac4b636605797587eb93d91c1602ae812cf8a3a5a3486728ac6f031748a5722e6f193a968ca8bd392d2b27b7d9bf395f757d6228bacbc4b659a66f494abc9247a026ccce051655f75953f956ff8d9a5307702e5dc9e0dc71a1f15bba87491fc034392b4dfa1ae702d6ccf837774ae81f2d8a24ad44d5bee34e0ee94dfa1a33ff5e5eaddc3))
(pk 5 28 0x6facb18c6b62b7d37d6e7549258c5a88caf777bdcf356cece6b8cbab1bad22d2c11ea0c55f7)))))
(br 98
(br 126
(pk 9 32 0xc11ce83679dd07c8558cae2eabed7bf80ce9c4ede9d436147a8f6cd1f0febd3789c945e87174851eb841710ea198c05cfe6ad0f9cdaee11b531158c470a9c56c31fc9dd0a5128f86255b5d965547a74830586b0d246d6a2c1edb53542e1b1958cde036c83f868c442c357c63250d6a26143ddac105dcbe6acde6389d856b80cd9834ab76b6d256ba1549bb3042c3c1cf8fc345d659bed7bf8ab6c86e7283cb6dce728a7394165959632e73f85a7896ac10e583e143e2119058d7fc9a82f0c8f8fe5d60f06edb5219ab690b26f8ac5495d366dff7c98e4b6b95cea1e58aa98146d1eb842beed37702b844e470c686a4d21987b6bfe6ac0d3a74ecb1750ad68f5738c635060dc69d0fb3b6d56ec502b9d439d4ce6f1fc5d42ed6832cc6cf821d65582c748ddad7395acb378c813d814ea42d3c5b686e0dbe96affa1f3e42dffbaeacf70172ca6fb9dfa42886f935661ac5ae6fb9c361a632621a7ea724b2bb44166fb9cb37cb3e1896deadb029aa1c549e5250f2d4c3272de7526ad5337dff3fd1f5b91f82549a5a24d30a5c551e54adcf1ed02d624b3fc05fb410db6971ff38ba395cf174698c8f0d8165b588ba73d7a2190a87dff4b87d6d95c354e077eb032a8d14e77d6daa98ca617e859563470329cc3d76d9da3d2ad24a72dbac96978f23711c5632db6ba5d76924253c38067ee79392d956298605cc729d1e57394deafb5dd65e18dda2775a72ee95c64e50125b2dae2be70b6d68594ec3d27f0fe539651d6032b29d1e426f1ebecd9a5d24b28d6bb9daf7dcb6db357c215d17a1ef90b524e505b4b0ebe359f378ff7f45)
(br 196
(pk 9 48 0x29c6df23f8590681a936d92dd33ab840a8b9bcb70b45eb15773df706e85d9f14b043fe699c407dd22a7d351ef3e8beeacab4ee85c1bb5adb5b92b49fe13e35ee0b39ba6291b318cdbee9a91b83bae56e296d95a2f395a48ad698e2c61eee98cab1c6d72a959f990a7fbd42d3dc040d1b01019bda4aa7bbad2e16bcbc6640081b3e4214c9afb4b98e631fda494528bb5143efb8fd6e4ebf5b6677fca84569019fe4b0b5d934ce2ea2e00d393db49845e69bec7ee991d8395cce5ab9e4285a05a59fe6306ec15746bc6970c70373c2d7fd9f4bbc64b7343e06b1d28afaed6d6fa4e9bf2d81693e63589c5356fafd67d4e6b50be5b625bf49f29cff78d76eadb602d3ef702e290379eaaf91fe2b4ad6d6fa87c9d37e5b39f3bac05be1ce3690a9dc56fd57454e2b70b54c5e63256b94edd0acc77593cb51389ab4391c9a6fd39059d48545db6abe4285cb30ae2b78d313dcc6eb02fbb7d6d9ce48066fa2f9e254bab02e5a8fc51175ae9729ce66e9fe1885ab9274de568fe93960a88a8d60a62f1a176db3ecb030049f2f339feecc122a571487118d967293ec74a5b6e9e2c515c2d37cce7f92d5893a18a625696d9d908aeb8c71793a989ca0b028ba7f35f9c02feb0269fa85a5b6e9e29abb3689d5ff7d8251705b6d96659fb9e29f9cdedb411a1e4b59b20e988621b069a171bf6293aa2ed45634d5b6a775d985b52d4a320e98951495cb9e0b6931be46faaea295d4ee2f255da1f2d4475d69a9552ed6d1fa7df27542e060badd45da8ae3275fa9dd248a0b3f9fef7c3)
(pk 8 35 0x36404df18cbaee8c70108a04f6057dc84ab006c71a2ac298dce788a5f253b9e6ad821ca4ebd4bbbff06676d929ba0866178dae1cf1fcb5390804a2c1875251645117848d78d9f4d485b6bd7dcdd00dcf6892f398dbe31c0545e8bea632d9a39674e6adb66b37ce5158139b0648161e8bc9f18dceed23772fb9d13b52690db6569ca327bbee2500b8c65efba394e38d8a754d43454b6788a41ddff32c0af18f5fa9d63b9edd43c11be44e336518c7f62f5ebb5f70acff3ee55f69d521ae32105b2cce3d7e8c8ba31b1dcf629fc6ebb47f1bf758aaba2f49658fdbe99c658eb115a1e31c6b0a9a8baf973b9ebd2f52819ae051ebec4f91b9e22e9fee9b5d8acb5893a27ed6db3b0566e8c6aeb949d0d191513b5cdf50d9d8f5a25e0c6c78f7dd170d54de876945c85)))
(br 54
(pk 0 0 0x0)
(br 120
(pk 9 36 0x1580c2b9bfb69713c823234b377c8a38c9d45d1f479cec45e0f5ff39b6cac870cf778c0461b6c842992986e6bb58dd58b69d5827f93b7f6ca2777d43768539937d86033ab05df366abce87072d0d2a98b0efed150df705adcd93957241c125b27c5b517c944eb9b15af697fc960585379090b8bc945160955d5bb327cde455e965690538bbdefb8a4112df5c69758b6d06e9dcb637f0c71beee3adc0b8095efe38eaea1015c9ee368014f908dab8cd3bfbb5072ec2add1f4e40cc69243a2e3d7fc94bbaf4b33abee318cb6cbebf4a31f9bceb54d49a4342ed24f4c456c2af49f1145ed2ffbefd474a915b364d148ba2afb585c3252ff170dc93fc0a245bfc5da33560eec2bde1b50cead17dcd901955072e228bc9d5c629690a5a4ce558ba5fb89a48a4fbaa47277b47a92de339a5cff3091cde318fd245f7f8ba147cfe18c759cc9f7fcac6c904aa4a8318d3da5251737b6c649a7f8171fc7ad1bc6050fa3e09e64aec51fc2c7)
(br 99
(pk 9 41 0x6f937250d6b95907658bcd9151f86ccdeed6e159e856de4225c7855962961b8e55229372a91465a4e6fbf4866f4baf4c24293e7776d396a297dd964b0ce1a0fb6d6df6ae45fd2a1ceeeda741f356b713c5c325e0dae59616ff9a4b29295ccbebf9f855ed45d3bac64543e6ad72757bf44bf9c7d2cdb0a2e93e2f0d95caa45c8e57ed42154f657c3017a73dfb5af79528715258f3f8e31da8e5380b3578653f5befd856b58a051392a72db379a4c321482d11ff6a57b0adb62ae5ad2cca7e3adced2594e3f4f1c6399c52e1b1fc838e3bac8ef6971ff6b0ad6ae4b6872b7fd766f836e38470df1d2e6995a3ba1d8505a3c68182b538fe2a2947b489b8a80c94514c4c26f5747190713b968a4e64f92c64ac696a158fecb198bae491ffc474dcfc8417c28f832950f82c4b70b5f2d8534819ea545e730cb1e5ca1f2acd31f954545e5715bb4de1901bad2b6c719f32787695992538eb848cca8e570534a01f7a737711238c0a2a6f6b8cc7e1a3e398619f3bf96c7947bf46d5ceb997dda428d5d89596c347946db688c90a2f0242dd)
(br 97
(br 155
(pk 0 0 0x0)
(br 126
(pk 8 40 0x6b2d7955f23d70809bca391984ae9c9fe5697d0fa0bb3e1a368df8776d9cc837cb48f5b360f53b0fe538f53a3fc85729d4d1694ee3d6bb6db2bac34449b352685d637dc1bbdd728f8c3afa6bdd0f5a40b489f92b6cb334a9d821ad73e4a7e18f2fc53be4969cbbeb947c16fb93dae11fa54fa2f4e0be519900bbbaeaaff064530b15d61adb6f80dbd6bdc7269fe7b85b366747928891f73fb8e1a855261b78c91db7759f06e4ebb375b044d688ac6d34db661b6c6d05c8b079bb8c86c9d60b3f7f030456fe129db65711fc2ff61804a32babed747a9306edb619feeb33b3ed99be732aa1)
(pk 9 35 0x13fc9d68a45f703f04badc39b4fa44bbbf49d58bbe6126b3e3fbe459829e0ca31b53eb106e59a725b210dbadc272e6d2bdf26169275df67c0c45cde43d50a666c8452ad28937727507964501b4ad42b3687d7974d4ecc27b77dd6dd4a6966f5c8af786dfa4b4decb0973636b2da8bd3ac62daf1b49bbaf25ddfa97759a6bb67cb6060b1ccaeeb3ab2c1b64494e6d775ad82337758d2e7b229564f5dae4fef93fc849dc3608cdb2c36c1378182581a6f091b8a770c1b5ca247f13e87d28dd1bbc21b1fd2bd3958b05b543c8e37c93a02e666fea19da713393ebf8fc8a1a274ea3f03058065d9dbde36bbe271fe424537d630177c352ec12dbe5770608c09d0602f947dfe5b05c9d14b6dcb4b5257552eef9fc5c8acd9bba5950fbacaebfa9dc75db5c2ff22833d269bf2793aac65955f6bc8a2977c95f27f37f2c4a276d6510d8af19155f35b5d9f148ac9e5f21ecdd4fc79ab0d1c59cd747a9cd9bde5dd96c12741fcad7a6dbefdaf93568f13818962b29dbe7577c870c158189c0175a9e0de9ceb3abbe2e89d064f3f9955)))
(br 126
(br 167
(pk 7 32 0x31c6309d20a637f2ab5d9b13bed7a4a8f3dcab50c8a00efe6341f6a2f4ee7b0aefbe65d17ce5709a5c23f1c2094d1f82e825ae6ff2d3fd1e630bbc763b6d7ca12da7271c9e97211aaed6933b04d9497d864525dcdb2a1caa6f87a318080646e8eec52fa75486c2a17174474166f82343dd807d88cc26f3dbba1d66fdfdb343e4705cbae5ff3980631b8e3f42c7192b)
(pk 9 42 0x6f909a32280bb57a6f48abe8f7c91b96ab1984f743bac48a3f2c842daf58a59acd73f5db8e1f8da3e4a057f3eabdabfa748e364a926af455a40dcae6c8abba4ec88fd2e472fe188fcfb9ee456eb9693d4e448814f0623f25ddb36c2e5a3e0eee79ca21cf5a47ebfa5c7ab2d0ba5c97237747efbabf22c29654c5b61605c78de6947a431951d6145d4b9e88a65f23957b509fc67497c5b4a95d9b34e5b6ecc7182f9f37fcf719608bcb6d7a3c85adaf4e728fc5ff1cb37e9b24e95c36575d6e3afe85c3c8c86d0fb3e8f7a94e3b485475fe5c71b0a094e44e755a57a9c92e42e3fabd38e37e8372cce52daeca31fa7bfec72537c97f947c0c3251ac69ab5ac29bcdfb15763f2382c60f69cc8e3bed79b24ebd44fc739a5f0dad2dac5357fc0c3f9ecfb9e8cac55bbb36b50ba6affbba2ac14ae7803759a647364b64abd1faecff0e1edaf3f96c36db71c97221a776cbd26f85b67df7690375b3690ddd33afe85d49b0adb27494aa2e9bc0be484ac1fd09be035267bae59655174b18f1a2065382d622a2f3947e5b69279fecb6b99f04bba5b4bb5d0f6a3e6312896bb71ca7cb73cf99ca368fdf20cd8b46d24a912b6148521e105d68c8a3c95f7192680c365fc0616126c465f517c4ec136601b7ce571ca33775c9bc8e870df2e9ab438ab48df1965b6c36d1bfa3e8be729b2c74de71c0c4ed951ec73491cce87364c7614a35ebfef967dea31832913d17864aeb16937d637c9bc94ea639b31754ec113aec63cb38496873947f7dae48380dff0d8c60eeaebbadb139bcadae73023f83))
(br 111
(br 121
(pk 7 23 0x1576c5c614a95aed47cd404426ee65041b97d112eccb6574c49f774063ba16321bad71fcac87b4ea2915df74a8f04378cf74b86aa99f4297e0cb74357656a1c05310184a470290a4134c0d0e8bb3f2e5b0d8feff9fe0b0363f82d0ed282030d437f)
(br 95
(pk 7 32 0x338ad4b8cbc6733fc69ddc6d3e65488e8bdb671769ac021fb5cff339ad765aaf26fd046d6bf4b0a4d48a57258fc850195d1442ff3eafb51175e9d21b6d4d4bbb070da2193dff3da1f3c6886d743ee38ff4beef780c8a5710a325ed7f54ab58efe114524d3d5e85ed7f6a21b1554fef9)
(br 103
(pk 9 34 0x8b8a4f6548371e815d533bd5762aefa5d7a18808c753a8e83feb3f89df77bd22759ec4ecd86c7f5e5b4e77773af7862c2bbefba5cde41c04d339b45da33350187e4138e414b1a77a91cb6eb4772fa5dc3f53bdefd25a1b110d3ecb399fd823c4340c9d10a02871799c547e577595a6f36a905a253997bc35eafd25a41d2e1b0c8adeb1a77fd632286def3947e7f12e955d1072ca89777e915dd151fdd63f005c77abac7e428af5469adaf58cb6870d81b1c03374963fdddfc38e4b7f3d19f27d5d04a637f2295c5469a5ce6bf93e324a0eef7b97d7a3f1a6b6bc7b2527fb58e3ad286a44f632b148a77cb64b1fbad769176eb9775e864d9cb4b80b7476b1ca7338bcd9194c4dd6bbde5dc8ad7af25b7aaf463bb4062f7bb9bba21a869abb313af2512fd4c41bbee752d93c9caef91745cf00ddf2d98e7e2da4482538da97bb7fcedeb62809fd8555)
(pk 9 36 0xbf816b8a853b28dea2a055eb447a9d22beeabdafbf614854d45d2fc34cf720eb809ce2e0c251dfc6bb4ce2acce552f628371c6b138a3c522b485da2f9214de6700efefbf73ab13652c9e411b14e25fa2e7f6144e8700caa672ad0f9c5628731c5f80cc743e9719d2d31615173fa7b6c2dff2d86c7e0b558ed45b573aeff685e7a46e4f2512e99ab0faff977629d5cf6b99cab06caad5f55913dfb0a5fb49bc850ba6f17bad9b2b99c96fe2933e057dddd2fcf642bada451d4b3d3a77bbb9e45574d977cc8662e1b37bac5c76bb362f3fcbf954f990a4d576d3b6578da21373e7f93a2f3ba7340fa3b8530f24e97ecec12db2149585037565737cbb89d2ee6fd313dc8aeac7a58a8fdbb9611554568cbd4d3759dddbe93cb3b1b4e37f6b6b0a65f364e678bc65aa1f359bceb7685e5690a7568a3d2def7dcfe38db66931d1e31c0dff58a62ef9ac7e3b76c959b1fcce327a6fb5e53b2b465d66fc7edd45c63b797e4280642bac7f378c99b215e3274df398bda352fb5e5b2ee8bb5d8e1957358068b9fbbf7f4be5a1c36a7))))
(br 121
(pk 7 29 0x58aec6ddfcacada9dcb35b89c964a297fd960b479fe192b5ad3667fa62ed3651f2157aeaa12d8e247214649e4d4c5c747a1d2e4b8a93d3171c4e552530a3d964295dff17bdbd3a3e030bf81a86b125152375e95642b0714b0a6ccb93c5b517d1e2f375ff3fc163484b6df01)
(br 101
(pk 8 35 0x399d4510db5d1e19297bb8499bb82fbbe23af7ae53b91cdfa348a2e15a828b8a86c09da2a8347a2bb34c5dd2fc850e117b45f2671592a9c7f20c5e4a4715854563fe7c9d58c8537b8e06bb19f3dcae42a9dc777517649bddc8e23a4eae43622e552ebb1792c36b77747a568191d1dfcbf99dae159ab5fcae7f7bb89d9f337711d5c91c032b83ee12f93faad5f2ca2c9f70347bfe54b6caee5f62b0563da7cc4182dd55e4d353be4ae28abe5dcdfa72b93664b326745f0fead4b8171ceb47bba0be51bfec57ddae288aca923b8ebb5fda2bd45551b30c4652e847e8f9620219c860c563452326add62c2bbe9771e0cdb179e99d4755d32bd2154e8f2a51f1f8a5f2bb6f88314b5a59bfe75228abad7a6b6148517495edbe96a42afaec5e54a2eb902e3f47a3edd)
(pk 9 38 0x19fd4d31a2fe349ab78352fb24ceee8af60e05c6536572bb67c5e9dca92d51e6fdb68f81aeb2fcdf8f40b6d0665f50cb55d8374789c1e2831799e477f2ab6dc253bb44e08ceab943e41df23d5baf933a9d8dad948531dc201f138f5df6d9bf415d9b216bd7ebbaf18417af0bba27297412dbfe5697ebb70bd408151f0cbd5ffe39c5e36dbe50ac50fa3614123f042bb4089f193658a69adc6d018bcceed20e3d833bbbee9dc527158a1dc32e3eccec125adc0a4550e0da45e5ab6ca2452bd45d762101f0b96bfe8fa1c7e70865fe01f6faeacf9985f238dda05c652eeb743e77dd54e4a348904a7477308caed7c9b32ebd0062f9770a59ddd15e6fd0e20cabb56ee100e5c71a1c0bfe3f0eaeb31cbf02a2e6c9160c963f43d8a3edd0b2da78438141a78f63fdea972580d9b0ebc733bee0db65fa1f47c8a9e870b2fa292db5e6f39bba3f3f84ff58c8da870ced83baba4b57aed05be47e9136daee39ec7f144df94627cc823676c125a272d90768b3e915537720dbec2b4908bf955a24b71c6582832fa5aafd6ca5f83baf4df5c8e32cad2eebb4bb25a5d066f7fcdf19688d194ddd0e5bd1b0a420606a0c0c095832c1bf809fcdbee5ddd7fdf75749aeb5d90a36fe092db48fdb69180490a3236fe568be3faf58ee7bbec2a3d22361d77f2adfa5ab5eb747c55316bbba2ea2e2dd9b68b3eeb15bfa7747ddb062970b65538037686ceeec74654430772376392c2fe39bca77bd85309e2b180327b6dbee3e8af2b973dd6ef8bbe38c86ea7a5d8e83ec2a21ae4d33997d7744bff8bdc234bb27812b47a5))))))))))))))
(br 226
(pk 0 0 0x0)
(br 60
(br 180
(br 110
(pk 9 40 0x6280b9153e8d521b3b6cac287976abecd8ed57f488a4635f4a2e54d2940d76d66c34dd053a1b3b7e95aaf9871748dca374a8e7c9b7dcc5150d492608dcb5a374d231967c3c8ba977bc7329c634aed5b9ef9a2b814eab71487b8627ab77bbbefcb578c29ae43cbb34d5622e96d76fb28d8a2947c84291adf5f7575af0882eb0e4b6d2b7406b1718d8af714bde8721ca928cb71d288ac51f3f8ce3f9d5963d088990e564394e4a1486ca3138f5964b0f82378c9b768531288aba1a06b0e4a3d768681a74e9c00b74bf2ab72386f93acb17e8e0eec4691abab709b7422949f25a270d887a98bf4a61150dd4bef3a89c0f340e5f41b6b9ed864294ccbe8af3df95a564e6369a641c9b71c5404941a4761adc05926da77a96231b5a37e85f91c45359b2515139d4f6db4ae3d0374c4d2bb6d3a89d9b614defb6191dae7b033011f6be5b1e9efb4cda53f9391e8fe3cbab02b140cd34bf42fd7ab6a919d465b67b58aec9e026f8bdd3ae57252234773dcdf8d571cd62b18687426f929e8ced27bed349ecbf154507e2b2be750d9e21322824c654befa46aad9f1867f26cbf0acbf0d57cdedb192ba72d1bb57afd26c9a069d1860b138af4b463559b01c9a57049d402920b61909d44e079b37)
(br 114
(br 126
(pk 7 28 0x244360b439ad244ed7b349469dcbec5045221f4ea03b3ed69b355e4d93a7fb6c871786ce9d07c1dc4491b9460dcf737edb37815f61ae225702d63fed09e611f8d9058acb258ad24d6db55e6f67c2c8e7f0023f9a67fb15adf7da2a6737b3642470d8fc4e752740c42922a3f08f0b9e2440f0c0149036ba460b37dfcdd302bb4ce7b19359cdb6aaf274f3083c256eac6603b14f7238d)
(br 133
(pk 8 25 0x5507cb377cb55269dc652a2cda2cea67229eda49ab726cc330c353fd57b2c664fa2d29d3b9ef515c353ab5e1c1606e5b3fd531f9349b45b2d2e1115f684e2af6b73b52997e72aaf3a9bc96c567f49a5244e0b1981801eddb5434582c55cf1f9d4f7222afdb51de6fb84525a5d0561aa1decb64b4baf2ecfb424d49bee90cea2a7bd7e0732cb527b5a14d83addfa5b29c64ea2f19a2c8af789c0ad29d)
(br 175
(pk 7 48 0x66cd95c9a1a6fac5c745bec2fca2db586354774a62eb985ba08d8e9f377deafd209d485961b0ac38de8db6520e565e31b4d4a43629d40dc269451c728cf758a51522956672782c38d534399cae2da5dc3573ddf3dc65690d47d03ee5f2234af0a6d69855d2b5e305f7a9666fd160505b8e45112112f089ceacb4886c2b7081bcdd589dadc31)
(pk 9 45 0xf7ae81f2235c814f73786c120b150d72f9845ee7b15da6b99c65c7269be920b2139bb48e2f044ae2f0d412677bedcbeae4ff3786bc1cdeabcdf0c49b66b6dbe8cdd5bf572471cdae38bbcd48531de413dcccd32386aaf1076d7386088227f8cc9b4fa1a077a917b9eecdda4e85a15cffc377d7a5faf2e3a723293d6e59a2d0e6da926fbb4b6c52cc9e715e46d4e522e7b3e07756ef2b2d51fe0af34e5bcb69d88deee8ee94c9d73c778839a59ba6ed06e4f7bba3ec573dd9bf40eead729a89ee3b6dee18b5a353350eb109687c32d905e376a21addccbb8699364143f869281f5896aa57bbcf70a6e385d8b0d47dad7e86d112abdad439b33dc6a2da2f2782264b319bcd2b742c4acd6cfb4bf484dd6d56b2e78da55d5a2bd07cdf9efc29beec46df48eabc5d5eb14965386d9657488bd6e169fe4d2a2cd04f491a94e5593ed23297088231589f071c6fd58b6cdfa5309bf8461b84577a789be2a2766c0a7b274026f93a3477b6d7a0b17b74ed4d1bc5e1de4de199bc76b5e6db07747d8a9c8ca32926f84f61905cac9340fa97d2bc1ddb506ef18e34a6fd4970af26b37c31755b6fb9ee0ef1aa4e18c85967d96cd8177dc24ee6b5a2206bbd15e74ed6ae5d533b6ae78baa9a6afb3786d4e24bbcf320b8562cd8695bab13a50ef57c0a225393a92413cc16c53aa44545ec11bb32be6ea5c16424d488115b5ada89c8f6ef503))))
(br 98
(br 126
(pk 8 30 0x122f2b9be4adb259597d8a9d39ee6cd07d6e188ca2767d9a0399acff691c1a924501153d9acde8719c95af57c8adf17b1484450db5c7750e1b72914071ab7138ca2a2f0d622cd0137fb4de63d22557ccf6b824858ab10845ea8b6d1e88bda7987972b5a6f094cf8b4e9179f3ddb6abcfe1582280f5f50c8e4d73afbb6d33dea6b3dc44a7193dfb3b5c9ec6d17aec6aaf658f5b7c212b0c7f2399e7aead7926c0a90c9a334a75d908b2c52682d5795c09ec348a77f68fdcf00b0cd64a538a8cccf1ca1f4a750cc2926f18c6bddcaf5f03)
(br 96
(pk 9 36 0x5e9260f1af573ddf1ca4f23214d25da4d7a96a3fb101d96cd66c666b91c1a94e2e5a92cb06f309146a34665776935258a14d9f0fa27254380ecdbd4332b9752ecd6598ccf3495d0e678336be03a1d439f45b4ef1a8cb3e14ce6efb4d25ba27c85499b37091ddf57cdd21d9e14c652e7f8b1aa5b3d3bec162a4d4d40750d5f23a2ecd0050ea991db6b3e4a6f01d46cd04e9490bc955782d169257239532523b3e45d27f3d4d985ea19365b9f49a0dcb56ee183d9761c5b503ed6b6aadcdfabee78ca6167d96326b7682c1ca87cad7a956d64a3c34af40fadde34e45cbecad37e87f0c0b5aed193d4ded6a7d5b4a052289f70cf75b8370a6d6a1f37e429ca5cb632ed87156d65ad486039bd2e5b1a0b6e82347c96825cd6da5591516df4123f151970c72956455ea7735b1bb2cc24f9fe42ed1902b147c17a4394ffd2871a76da9725ba6cb2689cae456bd24846c0fd2b4914af86f773a75b9d4357680895171f99e2ad2e537a3ed69fc2c468098d259f1399cb613b3e8b9148524a8d3b5a4a5700b5b9e8fa5f84441aa49ac1ab3d0fbbe272bb9e03b7d3db36331e82a6f6d4f6978723a86af8fe7a9cacd3785718dcd96f51983737845a8924cb373c9e3fa86921268af6fa5b3dd356e804f52e9400a51eb6d309eceaa8e90c63fb491cce4e2517a1c6c6fa90d25434bd5e35623740f86c503)
(br 56
(pk 8 27 0x4a022e89cceed09444df1a69153a92b9e2762bb47aef7dd9b0dd66f850e3fb5c88d88ddf3fc7a6fadccee79159e19c0414954ec9eb927c1608ca258e9514fa270d9eac1e0513b1495cfd26b267b5cfe3d66f0cd63b4649e924b4380b7ddf1eb84350ba573bbbddd2bd03e14dad04360f4e56e2966c8a4b7094e28dbecf50ceb5780458614d2195ac467cc96ae99dc2cf55a6a9488c0601ed30a860b690fb9532ca70891d1750dcea6a94c24b05b741a9de67b362a27058181396ebbf0a07d245f85da3e8a4eb9a2f)
(br 214
(pk 0 0 0x0)
(br 146
(br 133
(pk 7 29 0x43a2e5384413e9e3f6596d2e1b258ca48c696be4d82c0fd17c3492ad16d69edc202fb194963249192d9adba947a95e38cc20b044dd458cc3b9837228a708eb8c343a545d2463470792ac65868408a503)
(pk 9 40 0x30c8539028ce1d1f2a4a72b82c1b3f194c281f7755f74dae02b7658bcd6fb19fcd2ac3947a6fc35747cdf9be188fd170f51f74cf67345c12518fcd6728c6669c49a66bb32d4bb8cc6d7a8ba7128dd36bf5cbe80e539b36fa0be05fcb7d8ae196c6b93c12fbf4d469cdf80e712db3e1f517659f349c33295eb93792cd648b7dbb36fa389071fb3417cdf7d9bf5ed7c34af6b4960a95dea6fd791c1264f630ca91fe0ecf9bc8e0992223ef9a66907c2bab16d37efb06ebb6373947e6b76d845f69ca4d7c7e4b4d5ae0f2d6d7bd3a3e2e8d5284e8d422f1b3632cb29d0e72a2e03b3e5205acfa7757d968be18872d3b2deeeeadf7e6eeef9369f5350280ee7b9d309f367f0c52569bf34c451f19909ad03e0c79f57cd63f6b956356713c47275ae354651f8ba8ba5f0d6e925b3580e4b29d96052f1ae472698d2e5392d160c6bcc58d4ce6186a8b239ed2ed733b9e3287c84de922937ed6bee22331a37c34d1731978a5be94efb57d9616dd065299c525586827949287d37b358a6167c6a0d0b013182337e3544edb2486c354e0c65b27412f529c689d936cedad4eedb37eb7016591cae224502cfcd7c203195d7aa76320528a8bdd59be51b9e920493a7317e591196a6f78cabcd6da8794701dbe8cadd30915621b214b92d1f89c275b52b92d01d5f2fa0dd8e9e2b943a53d92c4e35b39086c0ab173c8a3f18d4e95ee11ba670d5240757dc253858921aa97d62276d5cf29c7e9719a55753522b6dc27b02909849699c440455130b6d7a82c64defbaf8bad6b9d028a8f52e92038d03))
(pk 9 42 0x121a515774ce5180e4e956d78d465b6bbe3f6fa42d7128d2d405fabc65cf1f8ca9dc9e472375266102e5aba6cd9bf20edf5ea4d85aef8cdb6bed2ecb37d1735abe38b34e573c927b73c0732ead9b37e4da2e3fc17dbe94026f8d07a4d0d4b8badf2b9a62af34d4808fdb5d7c31a69266d89bb83bb6a32db0ab3959b04b3ecd41f2d48e2eb149e6b490dc38bca88e5348e2dd2fa7cdbeead2e95f645c34cd4af777565aa6cd24048e1b28c7e422adaeb9d70cc6290a90ecd0d8bcc64462b20edf4a8abe92c5138ce31a2df61b21d221ed0d26337455be34b632c366931a1fc376a2c34654ba4adc0528072963aa706557d2861a58765ac4074ba67514b9e30dd343a553a07d0fb6acd8a86361b5e4d8fddf29d1f25a5dcf2a2df45d5bbb4928b3d96a0c6339a7293a19174349d5eebcf68be1a928b9d2adaf0ca76925b1a9df06fcf47d2b6d6e8f6d21452a3e611faba6f6da29ca92d211cbcf6d52fae222573c64846306a356214d3508ea9cdf8d513b6c0d23c5a5d24d6e5a7774eeb725934aecd8c87912516352b6c478461aa62ea6a61629bcf697289145459775b52bb6d03e8badb4cf9f66d3522b84f4bea935b8fdf6e79d4361a835b7d37d110da7763abb77c11ac52e90c298ac7ee792dc34b5f21c94dd490297d3a745782bc9b6375265645e2e8791faf4de611ea6a7bed1289cf69766c8ee1011eb9d174a730aa6da99d246bab03))))))
(br 115
(pk 0 0 0x0)
(br 24
(pk 0 0 0x0)
(br 126
(pk 8 26 0x122cd67d8a6f1222a56394fe2dad653ebb4ab6ba49c4f126e2c2d26866451aec569488af1cfe4701d9a7b9a64d9eb3655ed71a8ee67a1ca1b3e913dc8e3366859da2a92b137869d3a53210b47e7880e1f9a4d5ecd02e4d9eec52178d10cce4d011666300734175f66c3407e38b6b9e67818423199e1c954371c8745eb87e2b18dca7b9362767c8ecd1db9a06e12be69057edea1b359ee5aad6af4cfc2ab1393647018d11)
(br 64
(pk 8 39 0x1b7e96c852ebb76a2c03e65f4773c4c28bb34521a259babb6d9461b01e19169e1eb3efb2ac8ad7459170e17894ff1c6e99edb6b0a599462f22347730bf5af338fefb63732fac47e1a6b6ba6d1f7755784b3fc128fa545e593c7f86a136d2ff6dba1286b6c9e42dde10e6421e5ce93ef27561a771e81b3dcf06d2b0bf2bb34de457eade2c96cb71da47e13d969c9bcf61a698fd0528cd17869569737a0a624523a8e90eda691109e4d5ebecab3d810d1fc89ad1f6e92206ef)
(br 133
(br 216
(pk 7 16 0x524ff1d8633c52ed426ee21d29144e3de9649823486977088a9319e023361ba8a8752aecd1dd2e297bc9696c966962af5762a630cf0e290facf0d49babd1ebdde9cd32b914cf14bde2ee18d4bf)
(pk 9 40 0x2ede402c3690fa7bf37e569baa1bdd21bde29559ca4a4dabe09b6e9d4f765935170d8f4d607d7a9ecff1449f338a9ac9a290f2ab72f984bf755dd3795c8e19b942ff3e9bc31ab6566c0b4bc54dd1e994b9df3fd76fd27c9b4e4d7a72956e923993e8e978b0cc9e2b238cc39a4e50f24d438badf55f3747ec5708cee3954b85917238082c25e7f4a3e5fbbe325b0f2a993c18c7a99e864f9ac12169170d03e87d2e2b05b36324f8b96c3168786d7bb416a9808242dd2ef97eab04370bf4dd45a1dad4216724de32a2c8afb71c4a55725dc2982c119f9bd485ab77086c82d23f06eaf4acbf1f9fe95a70c841ff176b8150e4275d2e5a1e5ad66d2e291961b5c95a41c9e5727d167fe1b8e7d8240a3e974ae10050e12d20b2289ceae3b5ca97eab110ff0da51e9144eeea5c16e78a9d50e32589ba368fc55a496cdabe319a45e5b268a86a318ff0cc30d422048466b702a1c6dba42dca224f7032af2d91d86d722d28ab9ed44d9af58a3f0f5da7b18d355eb9eeeb2c3d0b6ca3fa1a933abc6d6909360de45e683efb9cf708a4a8b365f80b3e0de6ee18375e5392393d764dbee7f8caf51aa2e558dd278c93e9316d95b67b86d2e95d591463042332792d5ad122dad4444a6a7b1382c8a2a9737edb3dcd63f4771aab71a946d75d808c95e1c39b2c37ea3f38a5db64f19aedc72170bee6997ed706d863f71dae1ab9507def75464441e75792d394b8455287058a81862cf))
(br 151
(pk 9 43 0x94ce57239344d04bc5724465f5cf155d80e6f3499c9a4f438681bbde9a80e51b4868bd23abb9a1755d1dc29a1c07179f350c120b52da893dce9049b5d8370d02943982735e372fb9e32a5c55839bc8b97868f8cd4a53b30b9d26c5e3280ef50d2599c0ac5cf379c478bf4967b389667b911997c1ba62ecd3522abe51f1d2e350e79b241a8590adc09c967786d5e276086d6a624db3b2fd1f5e58a6b19b2d2444a0f83737c7957d83df74e43632815b67bbb49acd05e35199be0d6e2a971da4ce7cd4367d767b95b5df2fdb280e6f1594d2cc474661bae51a917bc9f3492cdd5d9460386d5d378b2fd335346a3f73c4b2b76c330d34dc72b6489d2f8619e5a7294c21cc6b6e326303f1e8d52daa6bbc343ed29dc1b332eed44d9beebc90b149ee10135af522ed5bbbc1ee1808219517dc9f3881c44a5cefa487313724beb5173df61ab9688932f8cb6a6b4e4ae1a7a1b77f8e0b6290bba5b43a5ddacd8c30dabd9a336598c0c635175b5c37682c0adde6563bdbebb48a2ad26f23adcd6f79045ea48d375cf30bb4de411e416a18c376a524c7c17d6ef3756f520d78399dbe9f337935962ca1f0c16ed11ccf7bdfa4161969cbeb6a8d382fa5c3cb8e6e8337da9d90773ae3b3da562ed6da6b10e4b23de8c6e39bf588acf9b6d164e26e810df359fe9a9c59262b174b6a76926edeb6dc30c66ea57bf999d8dd627cdb68bae3bb5c29a944e5bb78a9d433cde9699c16e38abb44e7e35cd11)
(br 145
(pk 9 40 0x358678a9ec52d64859697016e8682327ce6357a977c0c651a5198d4858a2a51208c4ed07dcbeb963acd9d5df58bf48a4f814ce6f14b6530842b94e52e2aa99524f9cc664f13b338e33ab8e87c071a8d0cdc765814548aead07d4ed6e276c1efbb6a4b4ea2927d9a7e21658cf4c58d235198d8053dc07669bdfa42b16d8d4f52319034cc94056e1b1b5b60e604378e7896a97318892587e9e1ed1748dbbf99118232fafd4e59b65bd41e524bb8b01dcb5fa410fa971aaeeb6acd57ca404b8e3517493395c5ecb13a44fc0d5ea1b839ece535a50b433250b4d9ac576421a446da89c1a8a354de3f3d7995a3b831db9352ecb375259f1505484dd4923bccf767cdfbab04627683eef9464d6caecc2d6fa9dcceb70c5b6af92c659622e6367b34a40696db6b75751766bee2a63458d44ec3143ec1e169a64b5be9fa4618d6e6ec8845799e85834046606948fc159ac68fde62765dd1ddb64245cd6042d2a11672948d4363f37ec1ecd89cacb6d6e970f371c6addef9227683e169365dddf190c48acb19b3ecd0123b3cae0b6e3bcc6834cc4ec7189c6596df4ae9706af513b0c5d589c7193e0beecca89e25abeecb5b8ca5cac2d7e99e5aaef9bf6da511)
(br 109
(pk 9 40 0x4a4f013da5c8267bf45d37bc60b37cf70cfc33f0fc6985cf47c33e54f71705a2c5d47cc2570d798cc33b3c5219e5dc6366cde7e56b3e4b7bd0fa5f0d1f3e66fdfa0b3d814e19be9767379ec6a18a86ed0119e921a332a2afa9335ac56ec325b9e51a863dc01cf11f5ceb5a38cf74e5ef20ee3b2d6e92a180b6d47175f633cd47d351ac055378dd5769075b935d37ea6a56bec5d2b99ed7a1c2b43986028e4d6bdb6e68b69868b0965b69f7d2bc9a1aa07c2d334ceecdfa32f747deaef27d0e343a49777ea86f57d96a9bf3db7d3d5240bbbddf063f52715b7bccd47c378d03e320370d1d0e81f78dea5aa2a3f194d4a38b7330c635d8ca727b5baf4de47cb71de695ba0d37c2d0c5c71965b072119e1a7b45cab0b4317f36d8d6c34d4342b4a33891cf9a86d6328b1262e34b55d371de687d2b746633c351737b97c844ebb149d5f766d4319814fc1e4df2a8f9175c573d814562cba65b659082c66364b4279465b4fadb7bbb512fa225dd26ccbe61493793e7bbc6b91970d7958a07def04aec16588d8aa3ee7b2c8704869bc540702e39c56e33496413dd2bb32fde321daeaf9f911bb4e29f416456e8943dabe1ae99cf5b8ca6b2daadad43efd3dcbf17ecbcd5d8ca56e9082372f911abaed309d40a4571c3bb17fb45833f635a8b5a355fa274ee0576af42554d9fc37b47d0ee39147e2bae11d7a5f8f997ebd23e68b6a565905d30d2aceac6ee5f13aba450288bc9b7768c966617e9081058b6cb22add250e4f1b79e9)
(br 103
(pk 8 43 0x19a4f03e1909c5579ca1fe69e184e649a716a3ad4588dda0dc5962a44f98f455d32d48e34ebd33a1c0737d2a3b8d53590a531169409119bf1fe03b636aec5da515013df1d2eef5b82c66e926c374d36d9462f3999cfc1516686df749db70dc77aaed7ae7a50463db5c34a56eed488c3faef5c82c1ba94368b7ea72d6825da54add79cd73df64567c0e2252e63176334a4f1905b2ce6420a99ce67b30d2bb50fadc663522bf4a377cae355b29ac2d5d8ca4a470e08c14aed250e5767c5e4a6b3188e7fa1da58e823139145e4fe1a5d2313e32428737bbef62abdd70c6d721178389fe3e8d52bec88c11b656a2757a965a46fd0b52408946c4a5fa5d0e471948c2d49659cc84f522f3)
(br 163
(pk 8 28 0x36cceab7b62a0faec3e8ca6f3351cb66b6faed3d43b5e0b35cfd6e2cbb310f8602e383745f5c9bee982496e7a4434f6cb4a48a1c944e1ac9372fb69dd98b26167ce522340fa3e1b17aaf228169f40723b34dd438cdc30d4aecc4ee3b9e58db908bc8aff628cd2ac9fae1b059c596b7bb2ba87152573cd3358bc161b7db2d6e7e631ae55c58b2ed3581f4ab0397e453df1c87c08550a2eef9cc641616867f0c36326f04b2c66872931bf1c544eda760f1649f17914bf010a9375763519db836fb37b6d2fc122a33439f9764b6289c11aaf63747de36b4d63f73c36cb0d4a6301b4afb27a2d7a03e1c8bcd23)
(pk 9 38 0x1164f1f824ae4b8613cfc52ed17461a7a573deaf18de55ad7bdf69713c87e7a07df7e18bde6b7680aac0757d9a3565adc643ccf70ea980adc66162ac0766b7ccd0052bde673948a2a59a5f8eaebc65b19e8b4256af463492d51dc350ec321dda7996636b7d766d687d3e65196d3926d5f6693433e1c5e6cca337cc257674d5f69173c3dc38bcaabad718c34de36c9b3fcea4b34b9be5dde38776a86573db2ca5af0d9b88d9c90933529aa86368e36b4df1fecd332cc1b99dfacb0e555e4b34c1b8ba92cf489071b4d980eafaa633db3353ca34a1feef1982485b6cb228a9f85522fb01d9ac5768a435fa7b162f1ad9de51b6c31768374a69aa44d6cb26c554303eb36ec09edcf0d7ea5e3a3b894e53fc661892c04bb9be6cd624f0cc7e4d3fc6325b6c72b6d2bd4656599b2261093f4e2519fe4b496d8622b9466fbecdee9aba0292074896617e950e617dbdc8a4f6bd1c024b1fe0917f8f2af98c2e80efb6fabd25e6b9efbbd4bf717bb9362f2ccf76597aa333463bb4a45b8e3fce2d758a49460294596fa610299c96455d9e81e59a5dcf734d9651a51ea45351c4d36dc38372ac6b43e3324abb6cddc7ae3b7d4d522fb9b34ee41d75d9fbbf0c6a10a4808d4652216dd))))))))))))))
(br 126
(br 145
(pk 9 33 0x51f954a765965190d8b6d1904c71e62231bf9ac436879965dcb54c5fcdeae39d32fcacc2638892de6a477ddcf60f1fa7749eb55eb9d204d56919de4d394b298e09f5bbe8796c939a4b68c2fe38fcab1e3ad55826f62beda329cbf048414d49a6f30b0719856c747d7ada952fb81b14ab6767cc7efb68f4ba6cf95c037e8cddf3dcddd794430284dacbbacecdebd6d5d32ee327b0bdfa7b53c79e8e205018eb05a8bfc77a8da612b8e70f28977cb6518fc4e6f2b3f5165b278b655ea5516f8e8fb5d1e220440908ce49eef307715c5646e8af2fa83e8f1125dc4ed6ae4f704a3e1f49af550d8a3f29c07d1806fb208cc7b927b97d7758a1e51f4586362ae4ff388f45632730f2851e551563875c59596d0f3ace531c06038de2a224933dcfcdae1f4b68f156a7df5244c2a2f1e96c7ff70eb2ca571fb15dd18ca245b4bbbbee5f692395436a195a3de653905f7017c8e1b152b6383baf28fb5c5a87d50d1f5cb5d1e26ea9ef578d)
(br 151
(pk 9 30 0x9ca7766b0cbb478c6158c635b541dd299fe0b3d94e0f4fe7371c351e1b29f0d09ee32abce38f5e3bb5af4d4ea274382cf7196b58a053fa3b80e6fb34429ca9cabdcc8f66bac37f2d1fa3d9aeb0599b6a8c88c90d366f59fe0466958fe110121db1be1cabb2b0201f2373f34d48390bf49a5b30cb63202db059fc5b492cc31198fe0b19111fa7818d07c17595b68f47f0fb8155d41f5946bb4cf6bc5e2da0ee4d47c93dd1f57dde0b1eeb7b04a701758fe4fd218cde8fb1459278fcbc4b37c04a71918dd59ecf78f0051c0b8b73947f2b7a82c64e6c76b49a77b6d1e5e88fcd49378fe7303a1f0933fc9a8fb69db6b76da22192b93dbe7b8da28cc2095dbecf1213199aa755fda277774b2b04de4d6925b6c4e039fdad388b61b53b15ac9be7a2d86c56928786301abd07cf70776b58aa98f576611517593cdf138a9ed6203a3f7d1a26ef8363d49198fe6bce62a9287952097aaaf1391e9216bb348d93dad11203b14d782c333d34c36011a87d245b4af8e7b801cd397b57a91aec7e7faaf47cae78b9e1091c2e1c10d532cc4e4958d3160ee781719baaa99bbb5a39457fabb00f8b6ae4f76296a038d0d98c3959a0274e2da169efc9ee3e90a9bc6323a4f6b9e3f0e63195378d47c589de6360b8e3f99e919464b8f1080a3dc73996d1f7580e923622f3)
(pk 9 41 0x1a343daf09844deee985769ddf77d89c5b68c266f50d5362bf7347b02e13668f622732372eeda747c0adb50e3d7e8fd1e360db2c8482fd2fc7e92d7b8faeabc570565ffda2cf11981760e616a236af5ad2eef500eae9dc8e7bf5b69d72db6da58b3e572393aeca9abeeb0d82c8fa39096e474590bd9eedb7dc3cc3bb333ed18475c18f0e0f78e570157c96a1facf76da36af7b5b65543629bd863f0cb7d4ee27249a62b9774e2b76b89da3efbb14c2db55e73210664fe3b2cf65986ddd79af5240ef3cd7af50d9097e32aafafb44e53965878644c29d095eec130ccf6639fee9bbaf529d0e321300fbefd66145f6d90c587a555ee18c2573f33e277d8f5a343d86a18fdd9b14076f0667f95a49ee41c265a8daee9c5ea876bb2ca97982ed5b8253973cdf9e2e39ec54ad3dccf2ec13f677dbc1dc4ec8394e6586cfc26c36b8ef6b2bd6bce52593d8a411937b2d29a6a53b0cc727209fb7dc26d6a11e6427fb9d01196bd8683e126bc94497d45f6b966923699e1687f81d635e87d6d4a3058456e7bf7df94e5b7664b4d49699e75619960b0db1586bdfb1f9ebaeab09b9efbf5925f64f258c9de1361d5fa4017eb43b6d622f155585e9df46d6bbe0ddcbe8fbba67aaf152497af1dacb6abd15c45dd059eef31afc317aaf4ee5543bb5a44ced01dc76d90b1cc15e89c5eb730bac36d79bcfe3cfe15c84669dd3576603817ed2aa8647059bc7e2399e3f2abedfb1e098fcc72acb11cf641cef2dbb4c255adc9a091399e02d771d86768cd9afb6b904968fa129c55579be1e616cb1999e1131dc776905cf8fd2633ac0baaf6b8f331dae6f84d5789d94ee3b140485437dcc6d18d)))
(br 146
(br 96
(pk 9 37 0xbb2145a3e0d234960f26bf5d6549578cea1b3c4f6610b7048a85909570f48dd61347b1bbf989d353959609fdae4f632b5c927ed69ee753c435d2571cc05fad648e271f959872dd1e06ae51b4b9dfe116d3dd83cf148c5d490361ba6e79062f0bcf40aead351b55d6764d175ef154ef28cdec1157a5ae2ebf46a70abe1e4e6d71740a8fa35190b42aae59a5ca24ad6b4f77080e5e2fd3b935df39abec1378fdaf17e945f8e920bcfc2c5c954e316446d69bf4c4bf48c2d3dc3cb2d1719398bae3a48fc440273bbed5f6ba6adb5839a3f2af4916b923917dd4433dd0fbf4074b978abf7a3ba2f86e7b745b8dabb2384dc216904ea09758cbf40b576abd17c7708bffb438c9868be74f67509aacf76b444e92b8ba4583f618b2ebabd9da2c05975c21101b95a59f3dd2fce93eda91c8b9dc7b87017742d3a8ac782d175235d8890a6086ae8c96e4f8c908ba1b018071e57574d72a2278e7ba5e0dcf2c5d9a2e3d7eb2c2d70a5cb61b192a9d4ef0d50e2e9baa4c0e7f)
(br 62
(pk 0 0 0x0)
(br 102
(pk 9 31 0x23c4ee392d3bc8e1b4943d2eeb7eaba225b682417db53a93d0e47b79545d0553cf741f2fa4b6b27cdb66f7d84c131982db62ae3068b74cabcafa3e92db4ab3ac0efb8fa7b8db492119bf58abbe38552444aaf3ab5def27aecc2eb74c2647c37d97eea9eefbe923c5b6913954e48ef7b149f2cd9f7de0d2e870deb762a861308af5d647157de97bcb76bdd6091753b9d407830aabbee61bac8eced434ee59955ad4937abe274e527b156e5b4908bac8efb15d21b4e4bf10bf4e306d78c2c515877dc7d8b3f8bc3f8fc2784add1687f7b2ca957cae8fb0dae1bd7aea8f255952e9b2dc70896d767502bf45d5b8063f87d73a7e225ef01daf1e66c5c3f01807dd588ebc6413dc968702bba9c95d2ecf952c35d9bd17492f1cacd398a8ade2cbe9845e7cd0f7a93c69c0226abc01cdf5d8bc7eab66964afbed9f2ff5cd70997d57c829c952e3b3e03fb8b71fd2631fe54a4b6c8e1160b8e012acbf7ddae05f0fa3fa0d8a5dc6320c6360ede564cb18ede2dd61560757c1b9edd3676476bd1f67cbf7dfef49855d2a95f71c7f7abee2ad823f8f5c78330bac9e872adb47e38e8e5733b04b79d39bf75aed2ed73daba550f4168bb7619c761a2cae55f605490af82778c6c6e599edaf2fd9260af112c7483a4bed56612fa7b80971d828b1e4ba1e84fee5edd)
(pk 9 36 0x75aadf76db25866f89df60393a32cfaf4dfa51eef879108a809ccdf1fc19fe279081a3e38e1b927a66a2e35f7d6bc063f9be335bce744ecec7eefb15b69512aca71ff5ec6eabdf76b93dd6438645c7ffb3d8cd4598d0f9ee0be8fba6eb23b061e2380c4e6f1fc9f45f3fcc24f1fa1e8bbecf7495caa1e436009fdc25386c32abcc27795d96021b0f26fc59667b986d73d439548ea18f1c582c64079ddf722d3b98d358f12c7a03194163f07acb8b490ff0df6fbb750e8b8e54ee8badd9f01cc67b979af2a92e16eacf704326ac55d439c5ae57138fc061b4782acfb4a75f6fb8aa779ccb6b7694783c8247a2f2a2eeac4df5b95c4edb4aa7dbab0935893c65afa1e2c7e13a3d6ef1bed9a363ea9c0dd7d3bb3e8f6da733be1b4780cdd32eadad7a808ca054b98cd28f1bafb0f2c16da0b8b60eae93c36271f888976b845a4b6df2d3a579070150c6347862d6b6d0f24b50e3f1e86d561e3a50e3f02a3e03178429d1e3765a7289775620ee7b966d64e69737d0ee5af771955d7dd9a272d80c572d951cc5aeb5391e1ee7c1855b5c9d5f4d47f3edf713abed7c1e549baee85ada8cacf9540745cba26225ef))))
(br 176
(br 145
(pk 8 35 0xb08b9e1a3072b8fd6e0b4a61e410c6d1fcb525b6a92e99848e54b9f5f2ca03a862bfd65e9a93477868bcdd1eb2e3ceaaec582a53fad431e9650297d5ca218da7b309cdf77d95d1e9a934354747f491580d8e2b975d505d84d632f0d237046d6bedfccff30bf47ea77d6daaf4e64d7bc63068fd5c10e2cf76fa20c56ab50cc2570d58dad5e82193e2709b9e4d3d15d3be688b352aef1cdd018abb34bb3b74df603af4fe35425b160af6d5beac4e3bf4a93096cf4449044e7b81f984f5167b2bf1cfe3563c766b18ba038d588fe4711798110995c7a543d50c2aab308373dde36d80e4718cbdcf3a93477a0c171e098ba14fd62f1e8ac26e7b1556fb89d9341b9d4c71b0f)
(br 167
(pk 8 25 0x5ef7a48c6fd157dec6a995c153cfadf61a8c62f3754336afb1782d795e86a0bd566334679a2dd6ddb1bee2c6ff45aa6a18caf20b43cd9b6ab969f3775722c4ab08b7c54dd43cc6d733bfb83cbcc4e0c7b419e68796cef491386a088a89522e9650280e632d44c0c69c92c7466d1abae38adbe9c7759e6d78300f95960f7e904164b40d4251dca709b9edf46575af56331cb60525a4e819f90f010986a7b3d)
(br 157
(br 96
(pk 8 36 0x3c76bc8e97588c8bab707d1e8252373dae42750572a8f7db145e0b3377c64b68780bc605d56cb01cfef7a3b9e27b9eda30b73d4591d5f01ac613059d71ef79c72e8ca78965cf152d53b95f175dd6b53e96a98bde4f3db1bbd4bbbf4dfa3b89d8d53c4ac80cd36ba7774dcbe73144164709978aed748cf73893d1e354e65b2682c8e7b17fdb7425a4758d6ecd7d8bcdd0b6b8246e93c7f01b6a052e3348cc600952d57a6fc10c96fd50c8e2dcddcd0322cfcf111)
(pk 9 34 0x19b1375776375b8e05c067b8cc04be8d39f35cbba69a3c163f47ce38091cf44f426da5c7f215755362bac6313c7a7e5eddae4f9b5e7508c58ae477da860917b2c9e44e422d94eb11fc660f72feced1755c4eb91f5cf1098c2215cb62f5382c642a977d8ba8f19889ecdd1f85633210589c645e636f9e22618b5c58dd50f2133dd3ea5d8e4fb9e713bc02331792ce26cddaae98ef7842ef3f823676756b44e0b8b6b801d74fe73668e325b5ca3389d52e7b92d32cbdb60b02b6350df72acb67b9fd1605393df1c091545aed1e131feef28904301ce20323b5a3749e03a865b1fdb502d771cc60c58e9dd39b8e71337bcf70efb1b6acec510480ec75432ac5d76632b5def3dd760444f11a8357d91c645e1e57974d72d782dd53c5b68f0872c96b5cb6ef8791fc564ea7710993882d1eeb73c7e6eea77dc4d3fc5eeb1f908cd3b91c9d0c5dd7a93772fa8f8da6cd1ee79e216ae4a702e0b6e962fb1943e5dcb345a3cae7cd7a7b9eddad70c5b54fcc9264234eee946b93c58eb6c16026e9bb88e8c1a9be6d98d4742d3e61663c81845d60be151fcdf1fe1137caeeb23ae58ebb3754f99eddf50dfa1695ba6c56d8ab2f1ea2c09e30f))
(br 151
(pk 8 28 0x35ebd5b91dd98a83f8ca3eb75ef061a389b745d1398c17d7c4efbaa65940758c1fc0e798449ab1beeda8ba31bbe2f71def29dba086e78a9867b258fd63395cf3085edd47729cf63c2b05b0d4ac0a464b465242b194b9fcb563821bbe61269e637d6d4f6b758cae1ed6862778969076d85ad7a6ae74558a320b77d63668234a61890a4a1e3d95cad7926f1c021fef4b505f73aef8bab14788804ef09a3d4e6bca926ac6cd1129192c5d7dc5e059657dc5611b729d8a63ed)
(br 147
(pk 9 46 0xa8952eb2384c16a19653080e08d49b5960f0b4b30a694ddf02e2e9ecf30f287bde77d16da8cb6c043509807d4be5dc314c4a895a7b9cc9d5d9be8eeb198e7b28dcf52687bf46ab3b139d57a2f2b6b1404f589cd338bf996c169cb5d47572bb4432a2974909b9ef7a86a99342f4795137ee79354351d526eb1aa136e8233ab152d5630827e3a3b9e2ef8da54a46fd7ab157a5ee79941afdc58c6561b6c9d13b2a2f50587d78d356768b1530b595269ddf773cd727269bef793f8e30a3a628ee7cd8ada9f8ebe391d4be9882bc316b6b652a24e93e8ee354ac8da7faf201c12fbac6ebc339a483ba53278b175f1cc9be899b59dd5362803f6b72abd195b63fcd00e638ba8b7d966336dbee3f1878e92fa7d6b41dd2373ce52ac2c9594ba49091cc750df76e9be7d86a1f5fabd43c266383541f493da1e1331c0e5449a277dcbef6ab9c767632c33d9259da2f5deab94b9be50d6348d1c4e8ee0b1637df5c8e6fa4f19af4f6f54b8a247497d396b82bd16cec651396eae7327dd55d95130bee7f2fbdae79591e8b7a92d43178b23f71cb77dc85868f2dae416cb3fb9ea7)
(pk 9 35 0x3ad56afbcdbad682341f4a65393cb97c10d9db6c824d39bee6f86acd1384c1efd56a1abe477986afb3ec4c44bf49d0c3e389c792cac756eb16fa3edc7c3eb4af6a2db193d808319562c95ed2cdcf2393a3ecc209e382c8ec306556420247eb0c5cbefb9fe698a98e05a4bc69a9fb5a9cb74ff1ef7924f347d960525aecff38b5c79baa16bd57677b079ee615e5df4a6f1a46cb02e9701ca7275ae32d18642a08f8e7b924d2bd532753bb5e2cb5dea544dff5befda3f2c6a1824cbef52d689da537a75261695a7502ebcbbec1eb968ca77dc65d6918fd2bd535d92d7bd5f8b4785cc594e7fb462baf3ef0dd5a97da893e0b27917d76c3e395231dd5144d655d50dd7c7165faf547ca968cf7278d4e66f8f30d55f37d436bce692b9164f9bf5eaef94e54bee4e84f5c09bbed195228b5d2e3c186b192ce27b05816b8c824ac4c9ef7bf4f72b2737dcdf48da347a38c345add62e3814ab1abd397d7a96b51f60f6ba46efa3c44baafb8a98ccb6d8f331cdf68d86fbf1def278df165ae8f31a3baa6bd3ee8e2a7edd2f))))))
(br 96
(br 111
(pk 9 23 0x921101df6097bce2abcde22f5ca8b6668f024074f8ae477d80ec171c22df47343b2c1b9eee3bf4123d37e5fb6d6fba469c92d27e1e825a4eee7bf7a93c7e5b08a2e5455bec0771c551ddd30296d5f18dae3f8f1ea0bb34631f847dedd0f7098886a6081234368f3e6a1bd49ee045ecfbd46d4bb2c16150aebc515d84e2e86a0b2db5e2af7b355323aec5e7e1b4b98c6696e3da469025b0d7aa5c4c9e012f32e488e7347a498dba047cdfb0915194bf164ae77bad245e49179582c84f40cee9847e6b8fcabed10cf75e80e1efc6ab6a1a2e224b5210bcf6ee9c572af95f6f20eabdd61090596734bfb2384c9f0ccc6d71f982272d50f0985365a4a627f8fc5e16a2cfb1120e6e93efd2ba4334901c490901d162f19abeae7b84451aadd34d49682c631f9a7ac838eaeb2b1e7f)
(br 151
(pk 9 38 0x11d0e8f7aa865ddfa3f41b9ea99bd1f0d3c4dd494a6cfbd4bdee13dddf48c646602c66d2cb19378ca4f3c4f6c52b904240b7a97e789ecae424f37a6bda276692fcf127bb506eb2a2babe6cc9e0b3993e0708f3f8134ce116407178a251aedea8be778ca47174ae7ba0d4ec9e4fb6a5faba9a9bcf1759eb141642dd0d07f2f695db34ed3d50d29a726993c6436ef8351a39784ac3f379ba970d3187f04e8f2b9e82c9e47029359a31f0997c651962b2cf74e436ed93c704ddf0f2327baa63f49248af1c96052b86d2ef7bf4f4e337bb9bf5ea86ee8c9c4552e8701754657bda56e04d6ed20466571937a486c63709d735b52b249cda4048466eaca915278d989c8093c544b4cc79e38892498ca7bb4d5e5dc9ab7774267f8790f21ee1609ba4b09bde7f86c9f626ee612ee43c9ebb2586c15e9abf5b51fd1e0405d89c4e60d525cb4ddde367c719de6ea0ddbc72eeb72d908319547a0c36168537ea7232732102e56b5df21eb76596ddae396e04c265e0b3eeb0b447995b86a367b9ba91a49e2e1cd11)
(br 121
(pk 9 27 0x384e69cb5cd6a132f8230a6617e95cdd5d8b1210437e9ba919ff065489c34ea5730b5ca92c876b90978065c2bf0f1c2ac5175166ea1e492e360db4998abd0f4b8ba0b0d4688b9516da2e8d8300fb96a774d59a1f59f33e7b2bc396a7699aedc578cff39b84c2473ab9e4f95157c2b0d6b9ba4b3c487ecb519e90086bf9985172d49f7ab5d0ecb4943d2e3296501cbc1a329bf2d58a4d145da873dd0f3c4ea3233212c4662f37434eaafa5d0f836b9532c34350108aec5e768450e8b19b9f0601f2d4eaaec7899258386c35017687b7de9d73bb8ba470e605aee390a1ee12f06a4e57384a8671f6e22cea7795b8e2255f6ba3e4d059089daa6e7b2c3647378ccc537bbedb426549ec64362f459e291e90c2355da48cbf51f6ba935b9bd96332a7b802eea461b3dddf20e130b45908ce3cfe41868ba6f0d9a517378fe5b1a8d3bd49eeefa4657438264f05b49d47f15ccc9267b946bd62a6ab743dae548e8f3f)
(br 109
(pk 8 28 0x1df165745d2e471828b21ef9cdf61a130c8127cdfa727ba772089ceabd278e57e868db97c9b0687a48dd7e904de424f3acacf76586cfe76bef5c7fbac65b2b6d2fdd9af4e67b86b97dad26ac60d4e568c10d7ad2429ecb099de8b10687aec2d1c634e594ff3dc64c254b2cae13028b47894d0f2080e56ae97e8f8de11f9e20d3786a571cc26b7210dfb25f8ecb495eb745de97595cdd438fc3f8f02ff4f73f95)
(pk 9 30 0x17efb3995c36134913985171ae9b2c8e9dc732b93ed7199de132f77daf5b96272946e1388093c423297025a465ea33589cc9f2780484e68ee7c580e5646e0989e3d42f776ca3bda302614ee352a6f7b491d57b6abab2b53537934e6c1cb3dcd21aac48e1660a2c349e7326a86f791dad3dd9f69096e6ef8095c8e610d588a31e4f86bc76e9bf3a8879fe569202cb146493e39ee6ee1693e21fd6b10d46580909584a3e6ee9f4f76b4df93edb57ab9058576da039ea39bc2eeba2e1842d65817375df27b467327d72325fc7ed13b3a8fd37908bfd4e56499776b49f09a1dae4727bed274b9ee138e6e8792ba9745b8eae6f4eefb4d63cfe7665fadd632b866b128dcbed7659fe9dd9abb6bddf28905f2db49cf8e6f10fa18b7e8c875d8df6098b497542d04313b3b389850f2b6b5a9f55d4d47a03f3cefbac7795c3d92f770d27bac0b078536b5cf7e952e12dca3692ba1c363d1f1f9a5df2ba3cef112788a23f27a1ce154caee669421b1604ac5164d4c4ef5d86a1ded6813d2793df8aee63f0f535692d8a2aeabe4d7da3e6fcf13095c347f1fc76e9d413eae1a9ba029f4f765a3e2b99b1ba93d1a62bb21e2c396c46698b2c9f6b539695d962613214cf7375acb84afc720d9f5d8fca97ea1c2c94c7a83394dd05a2cf728c042b7aa0ca3709bae782f8e49130cc6d439d5c28b87f5816599c53b892ab2bf1cc23f8f3f95)))))
(br 98
(pk 9 32 0x618c6341bda9ab056e1ab49bb98697179be599fe9ca1ebb5bbedc21b1fceae7b491f0d576c3319bb8f4373edd61266f8fe093754d47a5dc1dd2507cc7175daf776b49f5266fc9e9c89c15df5f62e96dd362a86a99fe69a48f46aadb688ee115347bb40c5436e10dd8dcbba6a83e751ee689d1b4de594a31955ee11fc562c75e06af5ba8f9d4e62f1fabe16557fac3785623fb6b167b9bf106a7196f86f3fccd061ac3ca92c360d50f156cd53935e325b6cb5008ce4853e9156b95dda8f51d2ccb528c05c22fb1193191ecb15a48fee120c7f769be54b56916c5694ceaaf907259caef91c9d29ce6d7217086c6302db1920c9754ddd0d4640524c6471a418ab8526c445f69dae8f3f110abed9acf91d6e833774a618b1d758fdb6eebb45d378b16fa836f9957d2e5f4ea4213c97084e1aafbac7320fda6be49d54e3f8870d6da595246dc231b5f0f0306dae2a6f45a3c223f1c435156ba2ddf0d58a498c1bded9b0e477d9f7ae777279843c8b2db47e2e95c6bd5e3487668c6d78f1ec54072f57dba4239464de2ea2c071f8a857c08ceaf6bc366f8f2d934b287e31a2e5b5e86a42b1d27f0bcde595b68b257157589c2f3d0f23f0bcba971d656545f62a34be835d49debe0786ef)
(br 110
(pk 9 35 0xfb06330b36772a8af2ca175ecf99eefb91fc23d144ed8b85d2d8d61aaf01f6772a421ac337bedbeba6752caed75a3cf7a40939a5c22712393c7f9cd393a96cc20b08bdefb4ee188cc85827f044030d47b0d5c03ef772794ee4fb7d6ea2c03e147c0d4ff3fb84dd5da3c8434c658d82e17bca90881a8b1ea78fe6ea2bcf7ebd0c572871448468c04354f05a2dda279fc5b54be875c82eead5d6bca83bbf993e878e137516ed4f1fc3127c0484ae808346a34ef782e633a9171fcb68b159043627c347d56db43318c5457caea995374ff4d55d145f6276764727cf1619f37dcc2712ca75491bab71990525860622d0f2bc2329529e0df45b84dd62a1f069e730d586aeba632a0fe0e6b3e43e1a333010d5b6cb2da5d629e87c7a55fccde4747832e3a7a5c97336bcb5708696560b340dd303284fe87f0d9f39a740e5f4bf)
(br 114
(pk 9 33 0x8b7d2e8b1792eed47a75cf62c19348f3d623574a37dc8ee38a7478bf84350d9dac53ac7a1a8ccbc36e13f99a8f0893c6427b6c651ec1cb0df5e90a2da5b63278b35fa9e5f4f7e6f47adc441ec350edf114ee1a9bd72336da1ee3958ae7b061589d869df1e90821110291bacf6c75b6b3edb17907588f4568b334820bafa7a6a0730b5c3c93e5fa3c215b88b149dc2256efe138ee13f0bea5c415e8f5061ab14170774ee6f30996afa75b6a6ae740ec1e4d27cbf6b87967c27a49046d7e8d464a708bab07763a9706edaabeeb0bdda92325b4b86a56279fefd43a2d0f6d9ca2b8358bbcd73f06a3f8f3f95f4921399f68b9cc9e2f495eb847e2b6da0f2a9a0c6bbd72dd2a6093c85af7d8fc22d744374c5601589cc962b6bdae65f57c652e1121c5eee8ba9745cb6476bcf7ee78626f8440edd43c3613bde41608f47e2faea8366f7784994e189041bbee3f6da3287e91748e3bc971e7fc3)
(br 62
(pk 0 0 0x0)
(br 102
(br 56
(pk 7 24 0x21ec371cfe6ebed6e710098c2b406551f769c5de066c34927b047a5773cbb8233661260641039f6ed5fa728bb5e0f8bc374b35ca49be54968782c9e1b0fe83479ba2f31863208fe6fc7a5fb6d17863f7ba673c35587a77ac6e7463016e38dd2fcde22f54fa36b0563031f7a51eed4198e0fba69c9d7344fa5eaf)
(pk 9 61 0x304fbafb1b96681f6b5a893c91b8d395943a6a6f43cf14bbf48382f9d5b6a0cbe807c15ee753bb6ab6ae381b448baa19ec1b956512cfb3b2a2e9bd4ae1a30c9f9a8308b6d6e8f7a78f5c74195a2e13cdd7e90b0c1731b9ea4ddd4fa36a3edb5e47f3b47f09d1ebb58a2dfa873ed25ba6fc968bd1dd7a3f6bb5e6f9541f2d5171b4961b0d0ba2f7e9fee3bece210e7a04a833259c5fee38fe3cdebb6bc276b97d6da368b24734dfa2e95d1e83e5b7dd961e4839cd5d158fc8f2b8bc7ebd37955d9ff0cbb878c3768acfe73438689e15a1db67f47cdd45daf0d2a7cd07c448b419bf046e99e2cb39a2e271b50f0da48e555e831b587a4b2a3e15378792cadb5f7174362717bf4a88695cfdea9735e83138fc56dc83ed1a7479c75d87f9cdb6b15df1c09bf3c4c2bd1c455fa8b216be1b2cfe6312c54a3659cdfa0ee7b0d9e22b19b6a276db21759f7da1b6481e81478c63f952165bacde2e8bccb0d908cd0e1a1fcc6e3bf64e1a5c3fc3d6e37b5140fa5791b9bb984dfaedb687badb554ddd6dab70117edd6370f20be2e8e706319b6f6869f34b889314e81bbc334b36da7b0576541d7063d5ebeeef39abeed1f582da9845e6f3a8fc16cb112d65722ea2e1b2591c0b908ee954590b14564b178ccb578d431125b5dae416e396612605f0daeea9fcf9a0f99ad6a0f8dadb5636d868cc7dca88f2cd2cadb55f378ba1b37d0f5b8345d115e9bbb6aef574eaea819a405aec3438bd16183e91580dde7573ab72d5ae2f4382c12fd6dac55d755969750dad3f9f367c342a8311b9fcaefd2afd69771129e6341))
(pk 7 37 0x538550e3f70a3c34fe69ee7beeaf9becd4598cd30d81796518c7966bb78e42876bc9a8f5b86c0cbb9d496bd054eee9e8f3666f3c5dd398d385a5f464fd3f9167e76a0c9d211fcbb8082f9341b8ba06e99d5b6223ac8e7f8cbee6f16d2794437bbb968da59ac4b669ba6daaba736daaf8ba112fcae9713aaf0f23f23d2e549a7f044849d6694e9718c0ddfc3)))))))))))
(br 120
(pk 0 0 0x0)
(br 52
(br 196
(br 180
(br 110
(pk 7 26 0x6e844366f9453e8a8d429a2c56ee89e42330d088cd1a8f59b1981a0a6e11d9a350436b56e9c86a2e1ba334636b682368c10df7ed7944228e12623c387f1ea77352094d5ff1508ba837c0cdd7a7756ea8150f984a275439ab151e8d7bc6af70c583c264f4dd360b)
(br 98
(pk 8 34 0x6e936151791c0677c9b1fc5edd70addd3196935bcc4eeb8e2df0c57927c67c666ebcccf2743f93a3773666a454df37571a7dcfb1b8693edb55ee78ce19ef1706717945b36a2c75b67f8533bc9ebc9be5d2a6756da1dedd1fd76a99ab6682c06ced6e9ad1208d718ac65621b01bbb76a6f3672e8c326b3b79ac9f4905edd35b9c564d37dcf0fa4eba6aebedbea48ab486cea55e02062adcfe102e4232ac4689d0931480a770466fd7205c36d78ba6f676e99b31905b447f4d59e00a2de608d07d8eb5a5a9464f8b292eac9edb190d8feb1275f66f73d28bc92b74a366ac464166b490db4b85a39f1a2dd470c5d98d537)
(br 114
(pk 9 35 0xe7119255824317bcf120bec7ec56bd221b15e9178ba4dd357661b71c96e7488d2681a542df224eb8bc5d3786af787f9cc22516696cfb174a5f049edaddf3fdd98adcf025ce92356fa4dc1c03e249443ca6adb58a69b5d9b3522b7d8badedb7ea505e0b2b255b6d2205fae78a5be9ab766bb37db52126951f891755f61aa5322377c5287dc261339be126c5028c82c85d9e0e2a6f6b2789ee496bb9e565c760f66cfdfa751ad10ff0ff5dd5934b3258d52a6cfe9378099a8e1af1815b622fd356abddf17b8e32d1175cf194ae1de92db3fc12cfb9eecd71a551d78d0f8caea9a678956352e33ab3ebb2b562fb7a99105e1b746db36ea98588c55393fcf15bbbed148c656e90be44a2e93524b6752148f38ad371f82cbf0d8620c455c26e8ac29b078d13c3557862040c0c80d2386dd06522dde739c09225d2fcd6136dd25490d9bbbf50fa9daf28b58956f7905d5278d43f150b6d8627f)
(br 58
(pk 0 0 0x0)
(br 8
(pk 0 0 0x0)
(br 126
(pk 5 18 0x2eb37aa3f81b846371d7f352bb07b4522db5cf149b3)
(br 102
(br 99
(pk 7 24 0x1f21173f082f028b755c2569076db9d72dd39cf5be8cc251e944b7d3e62eb3e057eb770d0e1ecae95c26b23849a0fb11a1f6d411984547ab717814858af9033aa2b089095c662f488f5ef439fc32f80cdd0dc3b1)
(br 121
(pk 8 32 0x1287027b71c7f4592ddd5c8a47e086e9bedfa1170b4a7d1167b5b956db5de4226aef23aec0642de4b5f632d2ecc36fd1292dad4e465fa9a3eac58ea45ce7f90edb45e7f82def68b5e7b7093c7f48bedea484ba6b002031fae4a2ee859c27bc896aecdea484d6d29f468b60b7eb9df257589feb8c59694d5f6c6ebf0db5522f3d9fefd33adc229452f79d424c020325f967d9a48c3908b13cc71bb3774965dd6ef94a63767c22f9872110e947f2127c8e292fa81f6b5ea5ef0936b2e9adcead12b94716c75f6e1014d0462a69452d27b014d59f0937c8adef6d5766a549985d36bc5ed11fcaede3d3a51f815ef4fad458ebec9f7099e5d21cdf3dc83b1d41f7bc96ba6519adf6fd02984eabb708a424c045ef915766423487766f90d45f74d7e9b)
(pk 9 42 0x867c9a914a1a3091c22b7589ec521bc72cdba96bc82780b752f6d57baafd38e1a0284e3a2c84349666d27f8230d84bda9dedb199ed9a67f08049d6a2ea9ad7902eee8c93c85a5ef3d9fc30cce5f58ea44bf1fb9e0b37cef8b8774c618fd0e516da3f88ef623a5fbaa4b49f3e642c505b3e5e0cfa3a1cdedd19e182d1dd2bdcf5e53927cc2b734dff7bc9e6fbe7487f33be4c2e7b347e4d7556e4267a1cdf0310e911fdc719a0b9eb92b93c16e71100d5d08905d9b6a0967d8a67b9e3f268a7841fdc2f32a45b8ec362374c5e6b217ea44547af91af10bc9405f257691dedb20e42ee8158ddfa9aae5ced65cf78d7651985d36882d6ee38cdcebed83b148ee10d48b49c22f131db5bd718cad6b11ba6fb5b90b45a5227e34e6a45d3d9f24db5a32e77eac4ff6db9e6f93ad14d48b088fdce4b697c8cd3591096f773dce6a5d9aba2a6f1a95ba1e722477bc640a678f325871bf482cffaf0a98cb6cff7390b38fe7b28b4482c577527c969acd5a6aae86da41bbbde0e4e8d046b8dd35bbb371c22d9c5e7b0dc386b3c117cfbdcf48b3b12d7eab)))
(pk 9 52 0x399de293526fcd62f27a496d17156b9df3fc2d6bdef7c8ba670d8c7c721d166f1e9ba16e7854634595a6ea48ba1e8fe319de8eeb97c86df64d2b8177dcf43a116c631a399bcbf268245f8274a5366c6d5264b35aecf1688ba570d39f6b69d4b1ba9335b36db5d51749e416bc5c8e573fb9e1b860e6ef9eecf8ca4737e6acad0ad9f7b6e984656ef7be5ce255735c3a07c29a57a7292d12e98737fd5d3e651814592b5f6e99ece28b77f0caef92a33ee995c5d4af6b410d391c64137e7522305f2eefb2595a4d6e853093356ae966b730815ce32477bdf20416c749e7fb8e5f90e3608c9687e2a5189454dd875b9fc840af0dba3f8cf9cc9e6fc38ba07c969597d826c96e9bdaf73bed164f4a459571f5c09637009732b242f7743e6b739ee32e1b97c656eef936f937c5dc70586dfa7f93def1fc755fe90c66b250db9f8426c6337e19c236df49e6b7392d77c0ab6efa7ea9ec163286c6377c9e5d7c97e0d259126631537be5a212751a223b371cea4b6917b34256e82c855d3a9ed9b6f6d4578608c6436344f16e8ad249a7b37eda8a8fc7f3d08f861b2b8c9c471cac7f3d3580afc21c9b87d52e87cafc04ddea9511ae783747f01a9e1eda060acfe7cc9b212b8141cf26cfed4e19fbec9ac51545aaf35687689c70a65d34cef77def2b26b1a45e94f7c203025a6b9df647c3013d95da22e9fc4a7be177cea7a06c7af973bc218cf62b39ee3ba6e704f0b5163a05359755d3a8a8d91))))))))
(br 146
(pk 0 0 0x0)
(br 58
(pk 0 0 0x0)
(br 64
(pk 5 19 0x31ceee92f97d41f74d71b149691c7f7393ef4e757bdea42f0d69418d421f1b8611694199)
(br 102
(pk 9 43 0x7a87088c6f4edf496984a92fc19f1c630d809ec8e4206b186f0d8ac090b8e16e67e5c704695e5abac0c7ebb2d8059f7bd0ef90db04593186308e187f61911a57bded14e4c2cd2624b213180be62f49543c8047f1e954b2abe69419edd63fc172fa1dff20e18c6f23addc7f9077278fe136dafd43aba3f6e9e22ddf66fe39093ca33d82cccae6a41ebb3550d91cde5718c1716d18f66f23bf4d37c97f865e6186c5683458878b6e8bcd2032b9bac32a4427fc5b9c0a631e8d1c7023d2dadcde321c7833d94604f7edaa0ee6a5a3697bca88e330b7d57c356eeb574164d2b96ada9095a4f1fb14f109843e0427ff5cc59d4b6d6ebf42aa770d71e0cc2379bb0e78b6d45888066a4aa9dca9049ecaeb18ef0990c38b66a748ab57c06289d437f670ec6e32b34595b8930d3c4c671cccc12fc7e368c67fa2cae71c636d516c5164a895cbf68e0db69e27c82e1c22d26f3f95)
(pk 9 35 0x7a1ea0c346d34d8a4f38b4a6e3f5bc5a2e6bfe4c2b8da3193787a8b34a2cf6857184d0e4720a2ef9059fddf2c63d493bb9f9b96b6d78d624937df8173773dd82f524d71cdfbf47f05804d348d1769179347f09b8524b60b68c1ec19d634f130add0e85fcca8cc7edd06c165b41a2df3ce0dd427ff588e9e21f52330b3b7bda29dcf6093acfe086d7935ce7b91cd1836d3a629aba6cd5503616f949016bb8ef52610cca945a0ddd7a9366fb4dc368742a4c7e1a1786b8eb10dab9ee552598dd5817f0a5adcaeb8d9a5dcdfbfeefb6a556bca91906df782fd279c4262ca1c54e7023f8b71b833847f33e630993d061618dba7b7a900ae126bec34ae399c563373d67ca3758e158869e950ae2b3d41992374af57c9695a7b6bc6933010d1b18c3fc9e38187f374d65a315231ac50e4727addd6e71fc069bada932084df23da6e31fd87f378a90b5e2f4982fbf78775ba556310c59bf6dac171df203832a806e75820512dc768d6dce9aa2e137ca6e35ca96654b9d379ecf1259ba61689c26ea0cc66fc15318ac0cabf62db44f745cdd68df27b2cd068bb18d016134dce63faecb63fcc67880f4a1c3c95c847fac4e65b248195da34382d06a4d1708e92c85ea50e0549318d1b111f6a3049167fb6a752a4c24d7d825b6b448eaeb5cfe288b234ed19a61b0d0686c12871ae470d2dc39857687dfadd7c854de7f1125aabc23ac69ab7bec054770e263158482faed530982cff3d8f49e6eac602343ebacea8cad7bec0ab18b2fd3087d73c7ecf8f5a47f2a3747aae8ac365e0655c3))))))
(br 180
(br 126
(pk 9 40 0x5437e4ce2f2b467c75ea4adcf65b39c348abd164ad68cae2f6b4ff1b3582c4571c0bf50e58aecb6e3b4677bbee75f667a44d98cb5a9d0c47393cb6732131c6c1326f0d24df3c5f22db9cdebb49331382cbd379504cc7489e60b614ea2ad6223688717b5caee71ee4b26d9a54aec6636aaf2517b9cf135c12db553629ecead1911545e907f8d96a562a5b3ec5d0b5d8cc84ae4b4926dc700f83caa62a4d9d5856b03798b689d862eacc75e4cf318f6679d455f62e92b5d86f7772fb6d379c73782c8e562c59b18d2551755fa872d89bd1bba3331c26eadad614cf150879ab6d68e90b033773480c7a366126d74e40ac52533d25852df1ce74ebf42683e2dabc9a6643115f19e1dcd584c9b79a1348a8f4eaf770932ee8eec56a2c1e4716535774223f3a74a66ee05d7a5768c3e90bec035f2ad07c5b5ad5e53e862c3913f85d18c360d1151d41f16d13b7f355e67beddd38e066fdd5af24e81c6a7622eaac4648469bcadb55f2250d0db48fec28a48a558532fccf2d8bcf75e998945eae11635a525e64eb9d178fc7f1995ca8636b15df2334590bba7145f5dba66b54c2d0dbf4558a558c9bd7aa4dcf269e80cfec45fa4f1a4a571780cf73d89d578dae70acae64dfa4b5cd63d5cbab0c5795d89f09223341)
(br 110
(pk 5 16 0x211161a8fe9c8a98c561a3df8abe74e91a777bd17)
(br 114
(br 58
(pk 0 0 0x0)
(br 133
(pk 8 45 0x69798bc618c80b49bba530a6d681747cf7ee15cbf48236b149eabcff2591d0e54a2c5ef938e3536d67de9d3569917986c55fc5d5a55b84d52925170e08cfccea2f4a6d6bed72670db485354de6477b0876ea2d1f628da2f5ebe2012fd9f26d7a356b80bc348cea8b04be20322f32a06fdb55f68c88a8e912caecfa566c5efd35624f1c0a7b68a1d6ea980f69ba477981b6c4ed7934def2749f)
(pk 9 43 0x1080a72cf93d2517174f7059acaefd04b741191c4e912fc15c580824f77da3bb6df2570ff67dde737bc29a1f48c115b7ea45796d8f32a2cf8ac9b3596abd4a933664e9eee78ef71c9b1aa2bdecdf91c41274e6e7a45f6bd2fae1239561ad6d165995a4f5dabae3b493a0ee9f42d26d79526916377082fb6523ba6c5cd0a88d55ccefd5c810ef73d9b8b1e6545d326b36afbbefe60af2b5793fc7e4eb7b4a2e6b339eeb8dfa276471aeadba274a12810d34a2e4a42f88cbde6b6d959bf47c33408446ae108254825e695beb36292108b88b843cbcc6b48fdba2c93a4f951295d6ed23f279787b35b3ecd4adf68841778da7b8bceaea9a6e98abc6457a95c6672b9fe4daf4652ec0b447fa782c8e92db104fb1535952cecdee720e7cdaed2b12b93a7b9fe3595d9f3bcf74dbbe94ad04db510fa95511a7509378cd582596d2bbe7b86bcc9d57452e7814fc6515d1db66168bf48a2206a95356f83532ead23861b3e5cecd7bb9ab4ee0ee4f85a9c8222b37cae6b71c4eb73d928ca49365b0fcaf86a88bc8e77cd65b61842222b4af1967cd64f43e5748ac5c71b768bde63696e3bc9b6da467f845edeeed6af2b915215db455f2d92468bc3cd07c645e6fbaa910d2b52e1bab6d416dd0956e6b2695dcef94e48ef771c6f32742d0d60bd7dad67dd5b11b15cf6d5b6bcbe22f37da22a041ad68ca7bb4bde872157c6d7fd39017c56e4eef9375c2022768be6b47d6e7b545d5af2db4103)))
(br 98
(br 96
(br 151
(pk 8 29 0x1f1374561a3fec4d9bfecd1fe225ab591992c32044b9f5766b490a6ef9ece618c04de18c0572369cd1f216fa34f6ffb3e6b5da48d8b713ac4acf40d4090e2e86bd3abe545a4f1774ea3f37be4546b1abddc1dd9b2d466636fa92424c4854ec355c88edf4844e927333964f6cdbe454de223d0f524841196ac2b9e733ab4bddc0a9dd5d66c163333c54fe3f6e4169c5cd353ab365996a114973c9e6f6fa333d8feddc3)
(pk 9 37 0x1173d8a82afb57c8f168b809fce221e2c66020b6ebb5ae1aa18170bc7f2bb5d0ec57e9ac55f29205a2c362f23a2e84dd286340b80936631c26ebe434ad29ee1c4090bfe98895ae47012cc84ae4f20e8f9ec6d356d69d5acb4c11b1d1f82c0cce2dd78d3602cd366cf9bbfc8a37f9cf1b37efd13be2b11fe3d059d39f99b3278cf426e894cf36643f2d73f82693c6f0bb44e67228fe7c75c11a6a7f33c57a6e869bc37a44d8fcde676b95df30e06aa25433e7cab50d5f1f9baf91176255f60c81589bf496ac55d908fa6b318d4716b8a976abd72cf82748e32d4d66926df2fd0ad2a6ac9b78dce814de67a2d72ff199fc2af2b40dcbf4520be6b1f9564f5d82cb51fdbaff8363f17b14aeb922e093fb512890fa69bfe3d33c550e183573a9a90b3e0b35825f92386ab73a8a238d3120e2a5595a45216b9ab33a8609668fcaf1611c525ddac8095a09145da6fc17de345e1c717e935ce9777bb8a515e81f3ddae9abecad4a610a7863f70c9643251f05b741192d58895397d8c9adf22a39ae4946516d6a7242dd37d35c943e8fbf416b1d21b12a2ef9213b5177c90e956e421b2b0590e092a25d27f0d6348eb137b34b542d1aadf4ce4b7fc0b67b96adc7f45cfcd2469df25724a5e111))
(pk 9 39 0x39c63cf9b3217c8ccab0a656e186cbbf8b855789b924b78d393e2c38b3774c4524f08857ef2a89562a4a73a2eaddf66f5e48a2a9a99dae558cfa6cced76da2f319b6b9d4d50e4503198fa02fa2ed0c46a5e583dcf68bb55f0a66cd24960ee169907fc5d5e9ca49adaf06a99b9c3181a770a6ed0d90a488868e7c3531b845e3d49f88a5771f0c60444e064fac484e66cc8a9ddb66b148bd9f0595656ba62a5745c047ad70df5c7be6b7e99b67d367f81773a0b20ee9b9e14c317562e8bdba15c0694ff860dba69cb846efd9d3b9d0c4d9aaf2282c7a6f8bb167b0fe3d307f742989dfa6f9fe47324f1bc5e49b28849b5e012f756e992c595cb6d18cd99ac52dd249b1d7d8c82c873f8f5c20a9049be2f1f45b4119b37a730aba1a9d58b3b352fb6da31a6a3233058a5579adaf7675f3849d558cf9545138ab2eb446a344c61948a27378ba037563f8a8f42c8e4e93607fb747d5444b9f228a8feeac0afb139dee74523d438bad11ac7d9e4927c151c6fcf174ce2f275af33c3166928d4299bbbb4d9bdd43))
(br 58
(pk 0 0 0x0)
(br 104
(pk 9 40 0x1a232576ba2d9f179ec9ee3bde026b768bab730d0ed45c74e4acaf28f986871ab11bc6295bb9d2bec3d97e4d871793ca9ae4f57ddadf04ed71493d7aaf90b142d019ab6d67ccf97ef4ee756ee76da16a48fd8a9454d981679abe4ac52f49522053a93c12344e452fdc7155591c5e2527bb58dcbf13b3dfb8fa211d73a4a1b156fe90664f0d4e694d3e9b3755ea4b511d2a4f64bc32232495ac1cce6b7bc8adb215893cac5e36a728f95d6ee70f36db8e27059a6ee96ccbe6fd578bd5d78c9643866cdad0436295cc2d2e75b8cbfef7af202c45a2d45ad36634ef52e748e5abba5725985ef738cb48d45b25c9244a98c2b2ba462a275d97acfcd5eee6ee6cc1dd5f0c60b0d2daaf30b8e4f09373cf6bb178ac2d398a85360f3665767d9ef52a1a4b7c4f15db55d8ac8a2f356afbcc24c4e3cd05a22a0ee6cc081827693c70d9e81ad2db4f6272d8bc6529bab05f4fa7e6472fdd325b6cd6d72b80cc6018426792c5e164f01589de032531b7d27466e706f1c6a918642d3986c06cdb7d17aecae43240f33bcc635aee7917ed8aead57ae4ce4d493d96f222764e91d76e72b8bcea8bd9ee386a02cf8ad0d4824d67cbf1977d2c588f956f349150ac84822b16026fd1dcde16b364d628c9ef082a3d22eda2903eb5cea6b1e966f776cbb6af572a4c24cfcdce93df628b361122f3aa60dda89355f9b36197a3d1745e5f8229522cdaacd233619080d23a20b3a22948b6d4705d1ea2d577941f13b34def2740182cc60eea4dd5a3b8e33dc0ab726b4583cf6e7b367539bf5dd274b308bbee16b99c64547a0ce841679aec95a22a1115bba410491e1e2dd30a70d9e7f)
(br 123
(pk 7 26 0x2b95a49efd8dc7a6ccf996a9ab377628bde3153389dc71b43325b8e5580c54c33689725fadd21148ad6b86a4b9c856e035ba873f148463e08cd99bb86c9e630318acb2db52a1c5e57152589d1f0593c7a4e85745e9452db463766354a96bc8496f7e7cbea9305adca4c36b5e9d4a6df4e9c5d228cd57b3b05bb3af9ee57d56d16eb3dea543)
(br 146
(br 102
(pk 9 36 0x6187179edf6b73595c650293c1655abe185ae4f2d90b140b16c6e354ab5b82d7618c44f7022f91921c1cdf89dbf4ac82cc205672299ff79ec67378cac30ac9f16c53dc163fc9b3dc45fa8fbc67b26950df8631936bd309156e7e2e804ce31bde6b2ac0abb71d6e576fa471749e4b618b7f9279c4549b43b0cfdaefd3d978d774c5d6f2d563753b7bdad5e5b573aecc54d6053d91cce7b93635f67664f04b0c0171db6aba8eec1df2c32d5d35891f34637667b73a2f1490ece091947d6d39ac4b74c4f6a236af55d394d5fa3c73e83efb04bb318dd5af8ba7ba56e86c2f258a40bc2cc64b58ba6276b9de2b1f75605366dab5a410d8ba55857f918c559f9ec559d46bf44ecd127c215159ad193d9c5e36db9dac91c65278c623b5ef47d139ee411742693c295b95284719bbb6c82273389e125abe48b165735bf4163f011ba092682caaec22d7873f91f0f98ca94545e6b6d4f6257bcde296bde9d4cf9f2fab7589ee3f19d0e9dc059ac554def14aac67049fc1189c361a7a269bc4eb7258f4047f12e3eeac0a7b3664f0d8c9c482008fe945435d9ac4f70589c8a2f47c3f98c0a3eb8424c010d8ae680bc7dd5b6acedb67535baa2762ebb35e6be151b482ecc7f71d3a061f386068b1e8fe00c7f6d397d2a2565f65ddad145ae638f9b32295641d1)
(pk 8 36 0x70bee2c361ae2e0fe7a05279cc8a16b44d6cd3ddba27e382cad19fe38235c9f995a45688baf780b5dc260f2f2fd086b0c39d46abd5d27a1f439bdb51653517825b6a507b9f614578e0bef90430a68f8cb15ff26c661a421ce3d33366472b93dad43a589c04ac873f82dc27b5b818b6cd28c96548949a296f6373a849bc60bed133ece4c4964d8112a395afb6bbf44a7f22853308149e27217c85d5b92c52258adf6712396ab6540fb9edb562e72b4542999c65e304a51fdaee9bf44f162ac7e8bac4f6f795ae733815396da34161b1f24f8be171c257c905adaf7745f4430a67573cc245589660925a5693cff01138fefd15e1b8e0b0311))
(br 86
(br 151
(pk 8 29 0xed0d010fcecc510d54c4ee74d47eea936926b0faae97e69bf4c687f0de34e47e9364b213fc838602ff87d7c888a87540b9cb6fd4934d0faec225f4f712fecde330d73f0dba8f8914e4645ebb31808442b19a48d8a9bae1e3871c073ee79d525ba5f8661b5b95db573d393d9596cf42ec0b9db632569eee797e92949e3f14ec65721a4d27b9c7a712fc09bd87f212c05ba7a71f8f57970b348a824f86d25da5ff1cf901279ba8f8cc9647cf3374f71459abcb45052444f96375b89c9aee8a2457544ed8ebab6da77766ed11f49f925bb354c56bed109d7e4f9acd4822e7259ee9127d7978d1f134ce35c2c55b90e7168946d25734cbf0294c635)
(pk 9 35 0x1c749358a428f0d24f6b717be4dd01427b86839f74df909adf27fe1855f7a5b547d6e618bacf80b5c37ea7687ddf40fa62d72d9ee9239bfe54d31cc2d6b7ee1bc6323f4d7862e905ecc3e70d47d290be5bae3889ae877d9d5a32213dcfae475b9ac4eeeb3e2f017c86eb0c7e8b876b93c9d3c434abec667b068c36ba2c567b62adc355168e927dd32bbb49abb27a44175cfdb51f1917bed6ebd1449e43ebb32b8caee89dbab238aa1c1b30882fd536d6ee674a6598c83755edb756d4522a98abec5d04b6a7b0dae3bb3bcb69c82d1cf823e964d87d49279179bb93a9882edb71c567f8dac6ecf8caaf546bedd4a57cab291a90e3330c663692c65cef90d7489dbab6daf257278d9cec310522012a95e2caeddaeaa72e39adf25b6fab75e436b35f2026b73de9d3971c82946acd9e81ae3c5be524644e569eee725123afb9d4935bed35239b347704bd3bf482057759f915e84774a6137b5d22451fc951d2d5676e5a9dcce7f97747caecf86dcef91116c9e9267cbf2b44e7cc6428bdc4edcbe71f6cdfbf482950f9cf37737ec53669dcce355b535a3b93e2f5d89c9e4e9c482db1b5c72a1b0a25597e2e8c6276fb37e38c4e329c9acea4f20a3bb6cdef635e1))
(br 64
(pk 0 0 0x0)
(br 42
(pk 0 0 0x0)
(br 74
(pk 0 0 0x0)
(br 89
(pk 0 0 0x0)
(br 56
(pk 9 34 0x4b28cea1a331f2df9fe4db4424c5ef18aa498c7e0d9b98cd513f8a8851a0bbe9193669ad425139d5516681466025f8c869eb143fc90df1d6ef787f73cf6739ebfec56b5ef5b8ca485b6a06e98a4c3692295d6e6f3da72e75e8a91c333a91d76b715259c4ab3dbfe1ad32785b19b48af1cfe27190d8ba5f9cfe17bc012295c829c9d43465ba27b9c64e27ff9136c46e9ae57197725694fa5fbaa6b4392c365a93cc653b1935bde477fd0e5dcad14adc367b27b9e712d46687c7a18c7e333f858d416b8603d145cae2a7b0d4ea2e943174363f55101ac24d256d55326f0c350304a2e515c6e98a98def068bc0a0962bedaf0d786449186c17c54f65737b5c966e9c70827135a53dc951d06ec7411bd39fe5dcb33382c3687018ae033f817e843ad9fe94a24ddc299b30772ee59bec0673319c2d203738cb8ff2034de9b27a4b9d0f9464b0312dff006e2e6615d814d5b9c17ca322a1f6e8476e93c0a911569d71fc2986f0c45e6eac3326c73a4bdddb2ae33395aefa2e2e93d764b0d8f49429b360c692a8819395fbcc644edd5f1cf92088bf418c6a1a65abf464dd77c9e6b3daa2062766fd177bc5e4b0b8f8b6a5341f)
(br 12
(pk 0 0 0x0)
(br 260
(pk 0 0 0x0)
(br 72
(pk 8 23 0x1ea4b9cb6e10d0cc3443edd7e9a61b6ba1cff2782ded15e8ee2582327af5da5a905fa5b318d4375f22f696b98c5466ffae34203715afb3ef7904d5a6ae79d50ed1917986e8fea9b5c8e2a2f2792c36319bf5c8c96c3f8dd3d8d5eeed95173385314b36bb19e3bcddf2ad289b059fee386dc208c8dc4e3f85a923e50e9b3fc17f9cb64241110364231a4482323fc66ff90bde6b20b9c332b8fd621a5f9eb361e90c94886f8e0d73b7d7e88e8bcdd77d83def35a4484f6166b431c92fa0ee5dd53489bf5ea7214d76410d82ddf2d9088bcc0ddd)
(br 96
(br 151
(pk 9 32 0x3656d2b287d5366d3b8bd0e4b709096c7bc8bb69993c542a35ad0136d1b41be76d4636a232421a0dc8a350a6768f419a5929eda4543d78b6ab6a5735aecdb70a7f0d0e6789295d9a7ae796a7b7bbb6a2acfbbe4d0d6e827378feb12b8aca33de7128fef922869098d9b07f138ccf79f6155f50d29b84630d0fe8503e6ee326cc37278e0a99dc26f496ca0ee14dcf6fa87c2d48fe4e6e70acf43d4935a1dfa2eb15beb366e909fcf6ef8581be3a49361abb57a2a6b7ea1cd32d97a047e86c9b213586afbd1152b9d5351fab1ed1fb8e2aa5f13bddd8dd9b4eea982c34b569258cd27e57601575f22735aa61ad2e3a492c66574ee94c60596ddf0d523739bcff71cea1b26b69c9b345b69d4ad2d5249b1f8bda4964e6b66d5f2a624b9b8e4f54c96a963713b9ecdb4a50f5fa0b450a8b3edb7b4ead24a0b4716c8ed2f19ccff0b5351759f2fcd684fe0d6e6ea86ae7905df3da527a8687da22f19457239fcbe8375d9bc660be610a66691cc2753d9145eefa463295cd3278cf8e2a0b0d004b6d2e6ef86a4b8e3331b770c4231866db5693db45df3e6dd5d95a4f48a51f8fe7573985cf2105f0a6273fdf22b86b70d8d6e70c786b91386cde411a8c3215442d374d9b5ae73082c5d157c8d11)
(br 109
(pk 9 40 0x14731775ea4631c641ddf526f185ad68ca9f5d574def3d9172da7dd7be4349a4940ff3a6ce77d8b681f0b496564bbbbe415cb4a2dfa7db35fa8e5773e1a1f19730a673f8e35a3561a2e4d66cb65dc64a302b73c30d5291767dec29bf416421cc9ef9c32282cff210d3db48ba34c8e348ad726fc34c5392bb985378d2a49acc70e08d2230cd6bb4a41ddd73bbe492d9464b6d5d345f6fa8b2a4f6a4dce0be1f42d2695dcd474b35c8cb8e1266ac29bf55d3a9848a054390860e69e19bbb3b2ba1ca41dc2d6b465a2915e8ba4571cff1f87177cb669e1a57a07db56b42996a5dddaf192d724171d298f5c988acb6452b5764b492b93c846cf92bb5c351491dc74397aa9905df58bfef91fa1cac365484d909bb9588e8b9ba430eb97d86dc7247a5ec2b6b825fa54fe2c46809175e9acbf668fe3f2a672595df222c686ae38fe5fbbe7f95d62f94ae7e1)
(pk 9 46 0x1bc7f3d775768b95ac525966926b2d86c3d094f5ba5647195acd492d92d3c4b37c8c7c72ee3e4d48a98c6aa1f35b8e6eb7d0b0d3f5df149dddb55d934657c9c236354dfa3bae4b60f666567a8700c90056fc2d26b1fb14ad438f4dd0b1da1be382c7a8b3f8542d1f8246ba8c7efb04e92b9da3d2b825f21996f4a2cfe69e1a12c5ad1347e6fd769b35a1f12aec089b5b3664109b68b3e949a94d391948e05694af35687c17cea612ac348a25697b7bdafe39ef43a2dfa5591434a9ce9e3243b5d084d90aec65c7268fdbcce0173ac5af7fdc74a6adacb47e41601069ba84d2457f9f22925a2ca368a86c1d767b4db9cf9e38adfb1863f739ac9a7b43948ab3e4f0d95c075c1edbad2f7b5e6b178086b45769b4a63015db4bf545ce99df69f4d6ed0aa77abd6e3d6a22943af4ed45b8ee72ee7ffca6c364f0f45ec52580935e35d915a2bd1b5cefd61905397c9985b87238cc2cd2f93747e2f43a13f83454a36695daed23f1fc3fa53486f1c1a026e8fc7f0b4777c834f6d72d93cff30b34ae6b7eb8e4a632ff846a02eed3d9d5a89a6ef82435f63376d77cd9a7269937dd7bdad259ab490d5a21dfc52b905762b0d96d534d5f62c86a6ee6fc6abc61f4653a9fb3e2e824c2422f4b68bb6d175297b5a6add35ba725e811923bd385475fa416051ea1c75215ea2c2726c04f50e0b3bba5ec2881767cf66ac3ebeddf39e3f1447913c25ad196d4a9fcc5252b9ac7a128d1fc7af605e191)))
(pk 0 0 0x0)))))))))))))))))))
(br 126
(pk 9 37 0xe38fe0d3a58e73192d6cf6b137d8e415e4cf7c831862bd1786c0dc25f5eeec52b8f48b709c231a13d92cf755e1bc0dd6e3b858a4b4e5627b5ba2f9cbe9547a751758eef9ae7bd193cd0c2d3bc570d2e67aed0d0154f8efd3da485e1a7b588da1c16e51dcb8e04a82e90ebdbcf6fd05d7dde9cdce4f5bb5e36926091c5950cea3f33d0ea98257a2ea486c363c0296223687b8f0037dfcc7a496f8e4f6b8063469d726f0fd2f175b696a1b6b24b33d6e2af48d543e94cff3bddf73c64ded18da8524ad73b5e71ddf213fdfa1b016bccf190316dd62f45b5ed1952b5e86f6da3f279545b9235c716ca9774eecd67677adc9667b9daf0fc54363c4784eb210ac518fd1685b4ef7775646e7b95a679ccb373aecde2c4f436336bc5d1fa481859f6abf1c493d2a1515185a5595c55578c809d391b9edd59bb86cb36b2ef99f1e875ebf4d27ec7bab4fa8fae5dd23af4a926b447e2ba311e42022aa89bb93d1f09b5a335d9ccaac56daecda3175faea8ac2c60bb4547e875b012133c24dc2919fe8f3a72376a2ead83dad09966ecc0ad7174ae004ff032b9bc4e4247ed2b7bba3e55113f87f96c8e0675469d2531217e9ec0a6cca937a1c345d0d859de4b709afe3955d34593cd7bf50eb186d5dae2dd24de59818ff1b1a747cf174cef27b8e2ea2dc237b8e0292426ee519071c6b923ba6f919099debb3da3eb18d6b954d75711117a5c2423371dae2e85d058bc6d0c38e160868eecd37bb5e31795a519667784c0c7f492b9770db5dc28725a2c22332c4f100cebf6512eaca32bba6559667cc839ecaa778bdaee145fec798de6c3)
(br 146
(br 190
(pk 0 0 0x0)
(br 96
(pk 9 37 0x17642dd09bdebd20b9cff688ba35025aa3e3f0ca1caee75891caa7f4a614d2345cf78d92c1ff49aca16d547dd582343e0b02e7b9f35260861e5ce5197eae952613a904aa2e89cae2f0674adceafb7c8bcf9aba7b1530ae4ae550aa0c8ddd32aaba2e9ecae2b193fb446a1b20c356bd5d0d802276082df6573d979bc9e1b0467b9851f26b5ee71fc2bd212519061aabe413a9503e3907c2174aa69adcfb57daf2b9bc5d42eadfa4d00ac5ff20e612b4ea475749e2ad65f6428f95c69a19569f60def7e8bad16da3521da4d2872381709bba1e55d54c9ed13a8d529aecfd0b47a756dad12a4de0942d78ba553f86c2eabea19047f2fdb686d7a4de18b00883715b9d44e3fb6ab92b84cd3175bdb54c21e5cefd6da555eb5c137cb8e9dcbf5e9c767d05ef774aadb4ab44fb258ad061ab5cbf174c27b138353f8351741afbc2982e1e2c5ba2c267795e0c6d17110646a0d9cdd642d23f113525a89c29a464b007480caa61e3bbee121df277c65d6337383622e3bba478300f997c4e55268095e2c6175809520b5884d76091f80c2d3a9e8eacfb84a8bdaf1e109fcab75b5ee70482f84e567cd1dceaa191c35eeb8b0b5827f1550e3cd343a2ed7178736bbedd62f5882c66e380f48020b71dbc7f2a2c8baddc3)
(pk 8 33 0x188c62f20d16df3dd0ee77564f0847e6f92d8f1b1e89c5773bdef4ec6eb120ea4caa6f6babe03174eadb47efbf53b308d537eaebaa7b82c7f934ea2adb5af628bafb57cdb5af3f3df1da2199ba424197edb4beac436a4d5d6bc4ef7984822ec59065f91e54de9eefb2d5faee9f684beac58a41177e4aa13bec64065b7e93d7a0917744fe1780c092d85a3b8ca2c9e41b6d197db9d17fc8177e4fdba05909c49e8b3a72fada9ecc275755dd58b6cdd3df9777cbef48dd37c9e0b2ab48c8dd2cadb5d98bd0a07cbe9de26175a744c6350a71f)))
(br 176
(br 16
(pk 0 0 0x0)
(br 145
(pk 7 36 0x50d9a577661a61e380c546456b181eadfbe4f74db54facd5eaa62f18c8e2b0ddc1f632fa83e0ee5458aecdcf2dd0e2cdfb6ceabc8e380ac6f315278ac9632058adf12798d160d738ac46493a4fa773ba798986223a49049ec7)
(br 157
(pk 9 37 0x1beae8cbbe0b8f8136f808ac060c6032de86eb45b7cbaed62b9e4b1e8fff106e7506f8fe2a034796d76631ec7c822b275ce4f638621b64b3a98e5b50c162a6f8681b6ab6ab18fae313ba6cec8ed72c4df4f190f517ce0540c69a78c944a731f111623faddce6fae5ff7f821862717c9096c1198c04ddd76bcbe2459beea80824c71ba3fb6af7a57966ed04367627268a22686a86df5e808370c44eddd73be576634ee032e8ac6a6cd9a158ebed5b8ad56b8d311aa5dd7a7b27b9e9182191d9d8abedf11c466144ff1392d6b868bc163f1efd393bd3e8da4b4122be38d55e82a7f86f1d1ddff058f7e4f17c5cef78dd02d7a4f6b8ca2a3e98c2ad745b9df11166aac060c611ecdcf58f446ac1eee9ae0232318cabd00a3c16bd1fc584d233985e7a6fcac9d4088ac16e718c64ba9a9d4b6ecc797bc8ed173d9aa9d0c010992d05976bef3)
(br 133
(pk 8 40 0xb724b1c926ffa7277bd3b6502ef52efa46eab0785a6ea77088ba7b5eb5a83ebc9ee18b9d4d5760568805151a93a8faeda231ebb3b13879aada27b5e8ca61b1ce6bc8622e984f47fadda2618b3acc709be227cd11e9ba06f4ea4d9dbbee9bedd71f6b4ea01974d986458de9dcf559e8540aba7568bcc6ebe7aa7b0c4308d5860b54cea8b1f98e3c3df7b14159ebe476bad7adb01a3cff174311ea493c597e89d47f7d2c6f631baa611f5ea43c9d412352b5ff7bd83d7911fbd7a974c5d5e42d68baa5e98c5549a462bf891f1eaf59da7749174b29e626175163193ceac72f)
(pk 9 49 0x563e46ed1205c0583d23366b939b35ef0b416156d771ce23ebab4fad45cbe9dd3523702ed646a9e25651f574ef049ec29bd4b07a932d52377c2d74cc2737eb5e5b68842cd25bde7ad7b447e12ca352fb5132fb5b52bd5d7391c84ae7a46e7be385b1e458d0478b71c6a3bc67aa3540b96aa4c597a90d60f27bde9185ad1399af45a2bcea571a931aa95e988b28eeee85aabc342647018f2b5fa5e922d93c12b173b8e1afdc30fc2de663805d550dce5b275fa8fb8e3337c444b0fa6393a919a9213bdcf5da770b40ab1b4583d790263505b142995a4216a724e816d9be07d4702aaf6286bac9ab128c551f2bbf49d6d5af05af2168ca6f9ecc7e3858fb5cf7382c6af8baaef85a1e80f1c3120e5449f5e4c727524ac10cee87d1747edb38bbec3766271505d3cd278ee7151a68a3b07043758cabd2f5e9da24d58bbda220607d1a87e0909a4b0d16f36d9cd791531c8f8f33a98e2b1e2da08608c652b496a46bcb1456ef9cdf1138fcb1824ad5da4658c158a3458c0a3eb44c716d2b4316cac1e91b17b449574af1e273a807d92692fbab13b0772d4ef73a6fa6ac5195af7bc0a4d54d632e8478bda3f235199be2b31df117410cad62a463f77c236e0609aba4f5bbb45ee38356e0997b351e05d49bcd79d731b3b)))))
(br 110
(pk 4 10 0x5d0343684df155dc7d29b35ef)
(br 114
(pk 9 33 0x11ed702cef6b9cd25173049e5e919ce1a96a56a3eb17e908682dcf37af48e931e27273e74915a0d2338a2e8fac4f5ba272fc3608df1116c1048f46add233bd621b6bd7a9ddcecf8c16e8f51692431e27e107add05b14e2bd191785e3d0591c226f7095bddd24fe0da6fb848482118f9bb9ddd29ae30937a96b5ef60abed7ac59a923f4ee77d9f1971c2ba0dd6f92eeee9522b029e2da9851f2b5fa872d46d4238412b1bedf306d69857a0d577751dd0e54c79c45e2171ce9cd496a78abe2f059efdb575b49527b47c56b12b49efd1a8353f6e89c4582f49d39dddb51a7145ae32eb73cae58c7a933bc47ac464ff39810d158e6e390a79efd7277ade0d1f3c5fa58df6714395c5642eeaf5392a412b967c34356e8dd3f11246cf8fcaef93aa1d4989d8bdae438c86a4117be2560ac163547bae0cfef32a83e1edae8f7e8d72a020b4925824d33fa86351383fb5dde4134dff2b60f4a68b93a1ba2a4115bac7e7f438893e6f8cb6c870c31)
(br 58
(pk 0 0 0x0)
(br 111
(br 74
(pk 0 0 0x0)
(br 64
(pk 2 3 0xfd7c435)
(br 96
(pk 9 30 0x278f1137a95dbba5f9de3f0bcab9dc700fc9efcb5249bf0da2cde3f7ca1c44838cc6f77c0ae393ce6daaf923952fb3dfa2cb34a63692c128460957daaf8f004f47b9ded74c5627fb5b4eabb2384cb6fdd241c5d2c426f93fc56fd2d97831bdbe49e090b4962490546eb0b4ff3dfa531b4df84c7ba5cf0da148cd222f77574c16bdd71e3f0c6eb1b405623f3a8cd7af8b9e5a84df2691160f492bbddd29aba3abae3d8a37af4ae5e54fe6983f258d2d562d7b8e4f1e8ac318ffa50e1e9eccc2eeb569198acde77bf4b31a7269a61b7c84434f6871682cf92ee87c662f2e42cf61304463420de3bf648b373ae425e08b25fb99bba21849b11aec9a4f0d4de2591d1e9257e39f98aeeb33009fe264911db68b2ef84984c9aa327a16d45728a6ad136ad22f5e8095cd30095e1c35b298471d46b1399feaf95db553b490987d174d5bf51e7f01563692b53ba398c239ecbf198a21ab45b69de9a811de132b2db4de0938eeb4775612628b44fe564c49e3fae49673af4eafbb31fc9e1f45d739abc111ed0a32b9decf814929d8533dbaa051b426f89de9aaba4d4905b4bacfe7e642159efdea5cf75aecd37e90b34f9a3cfcc7ef7727a48882f2c8fc851ef7734cb1b3e289d4de73273f32b814ed8754c34c6540c2afb15c9de6996c6305ae31f90e3d27951a626fd1ab078b9021cd3143e1a9bf35628f68a9bd62598bc66e3ab839a467b16b45626f19f6a3c34eaaea1d2c5d9cce2fd136ca919d4963331a8634e481a2e1622a075eb97fcb63f95cef96c17e3ca24d59e234e5686bf4fd39c39bf35d2c7e22dd)
(pk 6 24 0x68f46f23934227f48d76dab6d2dbbdda38e2717a3c7a0be2cfe3f2cd5f37b3b62bbcba126f5242d706ba571a5366a86c1))))
(br 123
(pk 7 41 0x2dc7e0d5dd1fe97bb81774cb2aecc6eb4ee4b014945d0ef91e85bc192c05dd77d9f690b4dd017c6a26e782665e339888ac6d49035c775524b611278da3508e8fd6e7d9ed4749e4a244757ad7aba368ca8713a4be5aa46f1a72b9398cb9d5f158fe0c2cd3f4a4fc5766345dd604fd63f374631b5f2d31f45d5f48cabbcddd71a5366bdec1)
(br 117
(pk 9 41 0xab191a563ff0e2796a731ea17bbbd4a3d03e77775656b9e4d739cee38cd62357eb75729204e1c84e64d174bf78d1f1c6bd3fdf173ae482f7bf4e2920b278889c1aae4dd54df139bec9e0b0890b4b6ae79bd25c28f3f810e667f70a48376296a4f213745f1f3774a675366afb35de0d434418f5c7f97bbbab7f360f2b40a0957df6e5a613d90fbbce6daa46fd08aec421148ca955ebb7eb6b1ebd491788749347edd0460b1997e07a3256b29f9a4904bf4781ab2a0cb34eed79de925f88a7de123c8feb6d398ec3817708bc41c78b26f08b85a5762f438cbfde34fa923f3fbccaa0f91f1748f088fc82bb0d966a1b14aee725a490e4738b5d2509ba6987f1c65dcd31b4ae27375ae3f2cc36fd50dcc15b4a1337997d19f4395aec66928f90bbc34420b48cb50da48cd3c4386c1b5e33eb36bf14ea477d807dda2a83e5f5b6ffb9c35d432b92d77df58997c299ba3379a3e74eeacbef7411709ba01f41f2baf496611fc7eff8bd6ea764d13aec36db6bb9d263cb5135e4f881a4138a155ee98444eb915b5cb97d849ac435fe81f79b9dff1ba9279a1df12d93dde5f5791a93e63)
(br 171
(pk 9 31 0x1580b6be0a2e2b19089de4f588698d8adf50e71c64222b3f95cd23f9ee8f4a6eb0d2c69e16b9e5715a1c087f0115b5e8b95c35a487e431808bcae42e16eb9d2fa009bab347cd9898418fca96bb6aaebecae337541fb85240cb6564269b1517384ae8347db5629bcf11f8adbaf3e39ea3bb6c9d27ddd2770fe31b6ddeb8dff7bd82c557dfa426e8bd622b8eabd78c26dd0462c89c9685e715d8cac4fe5aa3e78a776d4d69f15880c168f13bacbf754c12dfcb6a7b7d8c8bcf9389595cfe698685741946047e2b1790b778e05ac60b7f2519a95eb142cb92b72d1392cc67e5095d764f2b44e4137226051f1f871f04349eff78cb34fab96295d0eb19a44d1f2d4f76221d70fed2519d47e5701addae8f7bd9a9f4f6413ddd5308692d3bdb6ac7f13195360be21375b8e321a0d73db50f26f7fc9e05abada9357a6f0d73dbe8ffe403c70306f5bf9278c9e28f2bbe2b909baddb0e697c75c18c65c7f91f9f33df9a93c51f7e9ecae41d7a136e91ebb15b5d0eda9e2097e9fc45e64e8846e946131637109a147cc6e78ef1937463098897d27c9d73adbeeaf235)
(br 121
(pk 9 40 0x7c416e0fe2bb0844ddd48cf71b4b6c543adc7f0ff1e81f11d738fc2df20892c853c5bb4ac4b60356958ff0599bcc9f03f43f17c93d7602b5d9f2acf621d281f7f355e7bbf4830b2d38f6dd58cbb47d6e42c5696769c9ba7ed44273f1422b2d9627f9edfa1b43a3e167f07f41fc5761b014f35a7b803d15b934df88e92d6d5e9c6d138cabd58cc24f20ebb43adba65a86dfa8f8b7623f08b8e02cb6b7033c604a25d31faf483bfdcff20097be47eb125909a2daa6a549e255abee995cc2d7ae496113dbf7b5530bcf4ef8ac6bb7ea6a0655952e99ec03e41c971ed72b4238593c56422f3ac39312ccf12795a7b628172d4a94fa368250e1b58ddd5d92d1fd21c63c22dd00cf6c5159ba54bb419026e9795a876bb49bc9601f2d49e344de65f49f3e4f920e7bea9bcf94110b6c4ee38bd0e118fa07cf95b27af217fc5de351e6198f95bb12fa74efd3c48395cb35d9baffb6d793dc4ee3819ec6280da89774a6d64ea28959439a64b5c9e247028ed69412d9fd49a3b8cbf436f905f375e6840bc09fca937405a1dda6e86bccef7fdb6bc9ee3242e38195dd313b5dd9c79f14f088b125ae5e6bc8993e6917a2e9edceb8eed09fc43485de5dc059ab8d435dbdec1158453bac46b25df)
(pk 9 43 0x193acdd9246ef892d45c4eb97e93c360cadde6bb2fa7135ebd04c17e3cbe8d40c9f27466ef8492b28da5233991daee7268451e7f74db53e6f786b8441ffd1f6ebbe0c1fb8f2382bc11a9d821bb337ea19e259b84ef1658a276b682c2f3f6d5065f84997caebb2175946185d6576e8cd3bb590be0c9abb68be2c5214d7b434b1759bc4effb6a5772d53b3e6e78cad2c1c347ee1212b03d089052eec0908a7bab274bebc6ed66946db1e6564236fd27c1e6751752d1e75c1b6d5d089077ea6ada9ec516da3295def139a67f50c161908347dba42bb79c78b6a0f9076d95a41628ca2705869e871d7b5a561fc56d782cfd792746a92065be382691d2dc25f95c64de41419086c73c19bd6ee106ac46ca373c649e3f958e12b0b43bcc2200bfcde8f3756247889ee3d1b5ce23ccc6d738f4dd08f1c161fdc73bcd69596ae7324f0d8fc831fcdf96a4f17b0426b8d6216e3c6445a44f1f275791a80d73ac42395fb4fe65f629d5ef0d9772b3746d7986a42e3c9f9))))))))))))))
(br 126
(pk 8 30 0x17646fe286bf8889b9ed94f7526eab0a3d0589740d9f2b81a06579188902e4db2c0b3f95a49d71ed0d49bd486c018fe75492a4d61f4123d21658bc8ecfaec365771d7f7f3dc2d0b7024adf57f66cea3f2b99c549a270d99e060133c5785ae38644cf3dcd21c348aed7cb8535668a5a33dcbf48cc29d47f154595ddaa1b5dbebd5233c596b7356cd14888359a957f33d56f30fe871e86b1ca70fe6ac072acbf1c2035fe8ddf0a6abd7f5e59a7689763818b69d4afecdbe5ae1f5c298bed9ac2e7d49b9d73c549a67801844661b7943e9ca932b49b3dbc65181c524b4d6d70db512ac11c0c0f6aaf1526afe9dc4d229d)
(br 146
(br 96
(pk 9 35 0x8b14b652faeeb0785ae7be2272291d25af7db5cd62e84c4c57ec296c0424df1058fdc737b5e2eb079ad2373c82cb13914ea338c928ba2955b655ca4835d1775ae7f34ccd174f6456b91cd65fa3b9ab2b5af78dfa7570bed2e920b45cf733b442fc7d08ff20920b8e976bae37ebec7ecb477308ba0b3ae6b1ba537a725a2f9f2e38ba5fbedea56b2cae4b7084def14aacd6d11ab9edd157b74684d86a94527533a2eb73086c7ee391dae6f67cf92ac267325b6563716d0770f2ecc29a7d7ea5345f68a467b22dfa9abe5729447d71fb8ee785a0b3568bb743f7cb1b85a4b356e7be24530814de1b1748ed7e10a8ac525fb5c3634440931a847132b04694de9cc2c57d9347f345292c29a460f528548febb4a277bd2e674b0a6446b973c9f15059fecda4f1cea06cce2a6f175ef3ab446a9222089ba1a8d03)
(br 62
(pk 0 0 0x0)
(br 104
(pk 7 33 0x1f5b554d4e131b04b5b8d9bf54c513999d4efb26bba13153d37bf4a305818febd2385b92cf98daf14b5c03572ac1a3f8888709b34370a2e8bc6355ed165baa923d8b00d163d43a3e6b17a493c4f491fc062762ca2caecf84d0ec468fbba63688d41a1378c16273ddd57fd964f0d58a470698d7292df)
(pk 9 35 0x37c7f018c62917b5c9f3dc345d5fc3d67c5a14c8a4f3660b006df0a73186ccee1458d06ed78fe2beb8d3bba4d91e3e65992acff8fcff0d398fbb17ebfef52d9febb239ccc68ba07d3911c34e7c2158c6ce6fbc6096ec5482977cbec9692dd1f7375534a2a6f033a8fcce27575171ee0ac26636bc66de7529dcf9b7d7ea1f194596596a4d20eb73abaa731ff2b4ba7203242d40c963358934ae59baa027b028fd967fbc6736fdfc440d1795be426f190e5715bd4414b51d7fc26dd0134add3fdff259cdc208d8eba675658bdf612dff37efe34c619fe89e2c12846499c20b745675144e6f902c58ff3d5c687efec289c55ae7f0fc026f1fafed786c65f2f784cadcb40b9ad9643928ac5b4f7dac5ff25bf48a320997613658a825291191464ea226b1f8652e2297bf494f7e83ec54e5f63ff95c6459be09252232372699f8e60e5f8d6e8947a3761cfcc9627229c7d71f9fc5e92bec7b853a9bdc738e2f1591d5d7d86cdf1edfcd6e747e132281a741ba5296564066f82316a4b2798c1b8ba0facf8ba6f80c4c7e750f9098f2417ee7cea7b04935ae5fb1b868fd3aee89cf78f87f1e80c4ec1bbf45d0d914263f37d0e163e78452229d4ae6e8373e60be565e36fac566af47eff86e1dce8276dd2f37c359d8070a5fbdeab0569dcf7031fc4ecbe8897dcff11d3bc7cd995632d7d11ab65))))
(br 196
(br 98
(pk 8 48 0x940bd0e0a8bc6add6d382316d1aa789847f356f37666b756168e373a755e49d37e013781b5da4a2fb98f3bbbe189be14da2fb0dd15bd39a96766fc06da753b046a5f62306e0eec74f1493a95cbf483b7d35814f75db2df242c56baf238cd598eeacf9bec310b4166f944ba3f0925173adf55d19956350b4161b1913ed7459ba1f3158cd0e2e8b6dd37e38c6ab9d151bc0da88a4ea5163a6b308d571bcddf74c8e32beeecc298d06f3f34c62cdd68bb360f3a80c2d3566b6979e7ca7)
(br 110
(pk 7 30 0x45d072584494f71aae3309befbf112c1e69a1c9f0d2ecbb4bbddf6331fc9e6310596e3928bb152b4b6cb6e810c441921be952466023d153093c68181b414590a625a9ab41f7bcbf06e2258dcbe9367fb44ea3f4393e7b8684b0d411124d96a98bf5ef1f93ecd7665f86cdf211a856d1ac4668b219710fb2dba1b37c22ee8ac9a333a92d47e1ba368d5dd211e8ac6a62069d5c82d23)
(br 115
(pk 5 23 0xaa5c9a6f0de111283eb7356f18b2f7b9e32985a23f0d8fe6e80cbf)
(br 114
(pk 8 47 0x3466b1493792c5255b4b5dba4faae1163ab9689fef7a4417b751608c0b8535e59b0c53e92d210897d6376893c588d8eb7d308caefb6abb6285635d5b5d15e886e7bee2c8cc9a912af941f1f9be43e1ee3f26c66f30a3194af83aedd98fcbf491aaf2fbb74118e377c314b8f32752e2f7ca44ab77cff2b37e35e92352a47eeab79be95961b094221be327fa5217b68bbeb76e8ad88d8e8623f6582c8e1b0dedd158bf32f8adf73dc57e4df6231ee3614c684b1a84411cd88963ad12e78dab70d9be18b2c08181bdcc8ec55da49ad29d5aef3274825592456fb0db36eaae30a6e9aba5aac46b92ee6fcd67fbe4ab095bb9efb85a910f695343aa1a979bd352ac226b4a5d1fb44052fd232749f088c91c04dfbaa1b66c317fc7e2b030064be72c2a167f)
(br 70
(pk 0 0 0x0)
(br 123
(pk 5 16 0x4b3998fba337559642cd45df23d15a2c9d01)
(br 64
(pk 7 26 0x3747f2b4310d8bc7a4b71c0823309ab26c11033a922314b7d2d47e5f9e275108ac8758a7b6a82352fb449bf4773dcd6bb7c87e694544488dfa1a611f8ee95c516e86b5b4cbe08cc283ec75e335abad2b7339bc7e0678b350531)
(br 58
(pk 0 0 0x0)
(br 117
(pk 8 44 0x156b95c3443bd9bd5d676568a58a4d194bebd396acd7664db4576cd8bafb7095c412adaf39a5239e291b7d7e8fc254f2fdaf766f91ab96ba4b74299fe251af04a5438d046c75d368b35723295c164f0db5c452212a440a2e99a8ea537a730b594b91c876bc953966d766f23bfc6487424b3fbcc4d82c4b01635212a7624c55225f4ddc71984ff7ea4bcd7614d725f8d66bb36b9221a67252bb49bad7333196c2515b7a481484662560fd23d37763763a599f98b255af2c1c11a0fbeed120b0d8c63f6bae4b64fcb)
(pk 9 36 0x152507fd2f937807cea4dddcf66c6525a9f4a32ac5e2e8ff8ec6efd259350e18391d6e4d5b3d95cde045d1f88818c824d3d9f373caef78ba0445baabc060a96cce7fbd496031935e7f223356599567b02610de05cdfa32d2b85ff4380e496a708fe9e9725c5e549ad76920e60935952f35da49fe330ed23f95688651c43ed321238c81beefb2548fc81fcbdc21f996632b14add26bd5e6bb37725a9704b4ba6c08190b2c45c9a91020392fd7cf1c385e693c7296fa788fc53b032541f7566eefb9f314bc6ff95692159ba4a83e6ee6ac96bf46d27d2ef92fd24bb014b8fcbf03e3802947f7a8adc28bbe4450e6635044697b18c2203171f8d80c636f6e1199bba433492aabc96b45231749a0fe2e9ba046647210dc38026371c36e116d0a608d17d7287cf166cd6ea95a92918ba5edf4063f0a8bb221632fde27c35754e61b45c9e0b5f96ab4588c29b9e3f3ab150ed74b8fe190fe32cd7a82337e83e446eac1dcb35e4ad6b9bcae6b2fc9e4fb3e92b7e3b1d7e92d0d82c0ae452cd9ecf435a44bbae32590be466b972fbb3e1628ca2c9baabd88da20e62b6f2e8fc593d91dd99d40c929725bfebb78c0454bf0a4e64afd7a997c59338bdff3750e4b6231f8052e01a5d0488cdfb119d4972484c698896e3be406789ee2cbc6751e36f35a445ec57c8ab442a5ab596925bd494ff5d8198cf9252dbb30ca0638dd3574c2e78a5be8cdff25b8e756e9f20901bd57e18cfde6350f731b145eae92c661582fe5beb8e3674d2e7b3d6b8d))))))))))
(br 96
(br 208
(pk 8 30 0xf7d67488eceffa3bb34666b1a4c7ae355224d07f54cc70e6943fc88a7edf47cbe292e3978d5208532d56375c956fb269ac7e874a9186343a5cd62eaecb6f921df2958ddbea463f116ca0884da522347a3b47bd550d9a3f3da436140d1a9f222da8bd964af893102a4cf6cd3591c7a2691a440c67cf704b97d3ba868acd1fb1bb7d20a43396b3e5111707984d601e15b28ba5fa46dd1173e87ac1e8b9889c8e116695ab1374ac258dbe40b3393ed7a86e7936475b9152ee3808032e1b7c49e5b1a98c29b460c65592d50c962e8d4019448a871960fda6738e5ed94bf3f8827a1942ebec7ae3a934ad6d0578895b9bbb6505f356d18bc29b3b30b4b9eed2fd0edd0bc12bd4399c1a80ce9c1dc2d5ea1c22da73c41750da891429952a4c6523b4b9e261e40e94d9b)
(br 184
(pk 8 30 0x248ba2723bd3b6a6748dd32095a2966d2f83a3b95c9ac50de5f8cf483362e9149f2ded4483ba636ac5ea1371d24ae2e9344e694a6be14b8961dda23ba4d0d0fae631839bc265589cc2c52b8a412307d207e122d35877c952a62723be4f4f91ea1c26297082d170495c06a3d2bc39519aba94dfacdb2c16b723b840d78ecb491584c6308be5b2a5362bf57294096add1f294c2b7213a81522870588725774662b71cc209690d8a9d4260881c4e911a8f4086f32bb71c662a751fa4bd485ac1ecf8de36c460dd236faf78ac7bf103)
(pk 9 31 0x7a72f7695a67cd61b7c644fcd5d3e65b477356d18d1a587059d5cf0b5f26982f8914d52af444a536374af37705f65b0ae7905e9c2d708a42517a440917e5f663129f814785ae5b1e8d46802d19bdf127338c61a92a1d29a4333e9dd3eb7d7fd1f0b5219150ed182de9cce3f3df68631a9181852eccaa930c80cf61b9b1da4a9ae7da8b654a6b8d83d2183752614d3eba6e7a46291f9ec35ba375434d59f4eeecc4d46a4567c8e0d49f7d89d727b68c3417c8fd50466eeff82ed94ea91afc1aabc42022b099db164d48d7ae17d8a4873d5ca5dfa5f9fcd366def10f169745c6d49194a65abf52358869e3210d1fd16523d09b36dd2af0d0145887339eb845ed78a47e130d6e8b24d6b812452fcfe6aca8273f99d17693fc8437e400c5f4bb52e4d48626b397e272af4b8bcff4a68b158fc6bde29005e2e2ebde6e8d41dcf147d72f5458fdf109b65358cf0e4d348d14848e326a2f3abdeecc964522ed74771fd5317b14593a9145d05be6533741dd72c1e5fd0c660fe2a676b9bb17356fd459acbf7bc9a2709a1c8bf8ab98c91808f5f12697e87174f727d3eaf4823f19be528318fe2e4a9702a2c9aed439173f97d3c5ef3b5ef25a934437cbdddadadf4475a337484a4ea2e9c73fc871b04681f11287dc2271fc7b375b57dadd7670bf5ff7da57c8fe673fc3604f105cd588aaddd)))
(br 216
(pk 9 38 0x658ab84357e96c3463068f58eb8d79129072797e1b0c68717e7f1444f3d1a853195cf22ca66ac310f516bb0d252d39ddca2549a1f27abaf5241c9601a87da14db28da672292522ea9be31879526ed45afae791cbf1fe38ebb4b8f5f23345d8a6cd5af49e4538e5e8a2615b8bad7a5def27844ce7b3fb5b4ac8da6f8f42ebb48af7b74b374cf8aad851f73997702f1905ef37d1f2493cdf2dfc45b4c618c7f69011eafdee6ee350c411df2f70c456ef92c1a91afc0d17a338ef18dd68c826fbde9b16d3a70a6b8c317dcd5a460b2fcb64547d8e98e8b3eee91776be23f9ba0034f3fb840b2c96e38d7abfc969c4b6f8f4ff93c55af6591196a296fa9f4ea6fb74bf1a844a5d8eefbf4026ea1c36911ccad21045f396fe683ed132d1641c4eed1fd0ef97e936a4c543694a19158dc7af790b0a750f2398f4949ef93ddef6941f211aa877743722ed033c51f1a85304b6e8d516f77046eeb6530a5c5644678a7d6fa5a86c668f9d45e375086825a5c6ac28ac08cc0d8e5d8a5c25e5c71a911bf4f110c5b46d97e28298a7405489be87458658ab8edd16d2ebb65a6db4e4f86c6608819bef7026ee989b3058a42fcdec576e943976e3becde53bb52ba62a014e412c50b5df29c4f6fa4692988ac54eaf78185579149082c9e61339bee9baac50145a1c8e1a9efc41dc4a20b7571aba14de9c96b7d48c9f3fc4e92cb0d84e8d5c737402f79ba8e126c466997b6e2b21308a824de273a81a626cc16c7cd02d963f86a0d5e464c6ff16a25dd0fbab0a69f5df7dd498cacb73f44dddc2f4e6131c55dd06abb4962936ed29c2d27c12cb15374c7cd14862019ba3d7086df2cb4e8634713)
(pk 7 27 0x12c63a1bee4515808ca45f102d25cb156375e576c2868c634aaf65d0d221b6d44e4d2517429af290c83a3ea4c6566c8bf155a0fa770c5dd0bd45c8e93389c9a8767cde29dda946f2a153d26c1dc317bc96cdbe4ddcd))))))))))))))))))

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact close_prescribed hq (not_goal hs ha) closedAll

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1.result
