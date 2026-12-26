import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @para1lel
-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c636f3db946caf857eaf42d7dfe468962138e6a2/proofs/Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H3.R1.H2.lean (via LTS Wiki)
/-! Kernel-checked branching certificate. The lane-parallel unit propagation checker on `Nat` bitmasks and its
soundness proof are adapted from the merged `Green14.W_3_15` certificates by Michael Siebert, to 279 cells and
17 blue terms. The reflection step (`foldM`) reverses every lane, so the equal pairs around cell 139 fold. -/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3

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


lemma br {r b : Nat} (p : Nat)
    (h1 : ClosedState e 279 (Nat.lor r (Nat.shiftLeft 1 p), b))
    (h2 : ClosedState e 279 (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    ClosedState e 279 (r, b) :=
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

private def cellTable : Nat := 0x10002a800711e478e0017c789e1800494001a0efbbc781dd80022c00104edbb500026800739d875e000a0759d53b2ea1dc74e001a5000493a2e840019200031000ee39ae61ce72ce7b95000588000540003ce3b8d000e538ae21c870e00176709c1392e01d26fe000850009d80082400438ddb746f1b937adc4001d4dbb6d000cc800784000ecd9b646d1b18004f9b06bcdab5d0005f80053c003da001be6a9a9356d41ac69e001730005c8007540003600212689a18008b1a067cd1b3c6919d34ace1a666cd6b346f9998002cc002c4cbb2d000618003f99464ccab25000af800394000f4c7b1c6418d800674000e60006262989316c440028cc3b0c63185322c24002d60013d000fe8006e9805fcc0afc6097d80054c001c4bdaf45f17980049c003ee0021b0000b2eaba1765ce000385c971800239705bcbbadd0009b8002f16c5acb6ad45e169306b419859e000cf0004e800104003ce000130010f2c2b016257cb1abc5915d2caae4002f600189000482b2ac15a55cadaad000c18001f400364a9aa45515180028c00352001a65394d29ea615052caaa950003f800014003c4a3a8c5214580066c000a0a1a845114180034c0036a000784f93d27e9e1404ee0005b000fa2729c40032a0005e4d93526e9a4002b899a65000528002b1304bc98a5c4e92d292964003a200023000212529412a49e00064499258003e92448e001ad000d5242904002ea0006a4791d80075c000408da344711923e8c12245e000fd0004022a8a4002dc89a25000c98002e91043c88a1c4590d8008940040885a15000d8212844002a883a0d000368000b40041e0020a40901206801043fe000ca3f8fd20a7e4000ea000f23e8f9800298f83de000d70002b8008ac002d2000e83c8f11e678400014779dc3d0ed800688ec3ac7a9d43d8e91f67410c39c959cc598e5800514001bc719c50001a8007cc004406f9bc380dd800230dc36e000ae368d91c26c40015200164358d580039c000e200108348d11a6680d433c6b99d000ad800628cc32e0017f00099192640ca31e00069000dc18a624001dc61985000c3800544003ca001f10000317a5e0be2ec5f974300b91825c0c62dc6696d00095800184000dc599642d0b18005c4000b05795d0006615a560b02ae00097000ef8000bc003f45394c2a0a58008540010c51944290a11525040013e000da2789d13e4e0aa26e0016d000b01324c40018a001842589512e4a4001ba001c9001088000009023e0004e2388d1224609222e001810004d1124408a21c4990c2688516a4240037a0022300113102404000383f8fc2087d8002a87c1ee001c1000ec0f23c40008e001f81d875800024003de000361c8710e6380741bc3b8dc1e86d80011400078358d5000c70d23440018e00142198650ce3206c18e001af000148007686017c308bd000810ba2e40036e001e9000330b22c05a15e0019e158550b62a40001a00048148518008005013e001a01384d80055c0026025894130490a62406211e001910004408a224002cc218850010c8000cc000741f87c1003d8000903c0ee00053000f50721c4003841b86c0e835800734000b8198650006c062180340bc2085d000018007f82c0ae000100a829800064000941384c0a0258002d82408e0002b000e90421040001e000260781d8000f81c06c0f835000c60320c02205e0014b001018008a01404e001c6048118008340042e002060380d01e0601002c0a8150004c8006580801c0480c0580505a0204600c4180439001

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
private theorem closed0 :
    ClosedState (140 - 5) 279 (0x40006100010000000000000000000000000000, 0x10000010493000410000000000000000000000000000000) :=
(br 137
(pk 0 0 0x0)
(br 164
(br 202
(br 114
(pk 9 46 0x178e7135ba51903cf08e11d69deef94f8e9672db728451bb9a956a2df8af009e62f5587efb7ead69d11df5555aa6d8b51e8376c4b86996068737aa063ec46c4eef77685a4497ae97ea1526e55d966ef97e7343804d2b70e3f6b70ed768b11b862d4c851b3931804f0b3f39bbe9363cea81926a819bc5e6c7a04df63f32e5ca765fbb5ce69098f9335cd1d5ca1dc0883498bbec75ba126632c5b14442db46cbf53a14d24627ce622e3a8177ce4aeb7474ad278a9259331d5cd35e5ea155034ece49e922b0315d4e5f83226737d55adc4b4d83dfd4db9c5a1349e4cd1ecb9606a5c2a836fa34712e59925ee1716dbf5b8530e27d76ab24cfaed13e3e486fd392e6b7f12ef876162a16b5c4b638ec749dd1d7ebb42ee6821c6700a9dfae56a98c27a4d914f6544e58cb3c9de6dda2167e8b6fcfd25c4aeb1efdadc516a45a1d85c515227987e7253a7fa3a8b42cc8c925079f)
(br 111
(br 82
(pk 9 38 0x71106264d11c57a06ea1e4b49bba112c73ff0242f452085f6ccd138b7edb37beddf7e8bd2afc9397380847c7adb4bed55aec781a17d70b7e4d7d82285cbc48b4a5402cbab4f0b72717e77676fcc6b30c17f3be73ba3c0a4d4cb1c5f0b6779205c5ac73ba9c57bc95ad19a0f04b95af23134bf04b54e6fb0cb5e8572829bc7b3615e89a8191e817c6aa5b969f4a9a26f77cda155672f55b5150a8e8d7194ec516d9b5cece5bf796b393b4755032f4f59fa6c266fba9cc54235142634567738068f1a3836ef9b41279a7b46ceea2becbe40344f8aa84f5ada8bbd099bc54c302e2bd0aa759ebf36166385c61bfefcc2adb2fc148ba9d8e6f3cc579dcb50aed74667fc152a7933b8b8bdb913fbad3f3b2f40549a15320d9cb15e37a152199a5f939249c412fcbf72e4186f4c87d0ace42adb2829b29f4be432f4f36aae5272fcb12d1a3b727306d3a68804ee2fe71358e177f8c3a8182fe76385c7ad511dae7937d3677148542f3c3f)
(pk 9 38 0x28ed79fea77d84c7d82426795edeb0b266e54c888de08d6e32dbf0b49acfda785ca2b9cd32791099a591bb9a13811e486ab1eb89860ba9d120b5d4b347bd25f845638a426b738bc906dbf3fdf63d10aaf74a737e796a334c55f6bd1e289641b6e4920542d8f4e17c033996a835b8b5b330d36cf02a32b3426f1f621bd26ba8fa651e9b1a14d88c26fb35fe92457e15d601ef8ce6cfc4f9646e9500d8b66f24be4c3145a91977c27a4f18848af616ab57d917fde49e16068e59fbf32d42fb72731ebbe93c2789f5adaa996cc025ec78541e086322a9b67b1ea060590c0a288362b9ccf22d09e830f8b237b39229a4c3268161355a251e2a7731f3cb39b4030ce710f82d0b10c52d4d9cf0bedb36216aaca88085b1e0b58e7a279c7a5ae67fa4b204bd0fa155a4309a9c429d396c8a777dbf5123ff719b606872f2c516e47a49029121fa76d99890cde904758451f2f2ccd396fc9cd565a8cb538ae137d8a95ae7cf79251d50363))
(br 121
(pk 7 26 0x51c2f9f3d32dd6d9a51e0d934db4ca3c9ac534fe9266937b1a8a27ce70e1a5dbce5e37bf4c6c5029cdda8f26c489c7a4c8c9ce96a8185c24512c54ed1e154f2f739a04d30e9500e8f56c02b385537c38bd105ee115da19409bf69e71e87a3573c7a0b52eadb783659b7e734488e23418b95f4d138d57388e19c7cee191788d1eed2689d3aaf9e4269b1962bb7ee5049be6733)
(pk 9 45 0x5384370d977eb1df6de9ec517ac7a4b1d45e73f69ce2d1fccc2f97a1fbf28b2258e73169a5328108b1597540c8963b95b62747bb4474ebec6e18a4d3a8108855555796a81ad6bab22736a44c80d262708f6bdd3b2f728b6cb97e8f53becd3ceb71e805516f60b26aaa8a96a59729f3447cce5bbe669514be2759cee4e52aad53b949baf9e4835173e7f9472d4833ba9ddac5dd47853cea818238bda8ea8a96a51d5685576bddce73c79fe3bce934752cea29b45eed3ba745b47bde059f3caf98960967f3c7b327b8bd32d54728355affc4e8f499e59ef45df2d506b711398be66265ee2e0b8bd3b31891d627cf22142aa06fb63b66c64d86947bbeed59d5033fc3f4745c5e2719f59c5c5eed12efd8908b32216389f3c934e63d5382e2c8d9f9ce371685dda271d4f223a047ad76a5452580b1567d36e71d58b6e2fcf3f609b9c3117ced7c926335c55bf39257c18ceb5ff4de115ca7f97e1fbd2a81f3bf0b0313e544279e4924b31a3c7a15fb6911d8b03bb49656ef672da7c19bdd3db742f4385e371d44e9d70ff554a0d7e5ca7faddf663568ee2f13c59a4bdb7516df9343f31a56aa45c42799b3793a133924b0dc96ed1e9c5aaffdfa957d9345f36fc2959244263005161d92d36052d5549cb5557e5b69d8847afb098a9e59f0fe0664e609d4a9e60af711935325aa766f5ba3cf22e2100c99bf4263b9bc3e13e712fec272fccc4d8bf6d1217631119))))
(br 190
(br 186
(pk 9 42 0x18e3e0976f4c33c24e3d30ca6cd24d4c9d36f07dd38949833d40cb5673a619cbf57cdf4a815ee11098a4f2534daa062308d343bca84428ea3db9aef59f328b66944a0dbf1b950333d1b5d8a59732b6d3b13f0d1ca5f5bd16c42b3b7ef5864864d67c6ee68f76b1e9df63fe81a5342bed129db5edcaa0621b3d06ad986b7148dc47563c62da0cc913bd6018649db2ea66fb6daf344d0a3d2667a75061f40d499738222cf9d365e64adaadf6110ba25bc193114bd289032de6e5aaa06237dadd26f30ef1323289ed032835584c2f3a9967da79c0b85574c26488258234d5a976bc2a7d9e4459e16fa0c8b512ed4383e9330cd2385bf1ac1b67d8ebb738dfda0cc522e654b2ea69314188d3276a645a8da0d3a6490d7534b1c1b6fd2c3737d3b6ccd7d823418886ede9b2d56efb4c99bce0ba0c9a43568f42653540d4ebae79cc1734b054ecb8267a321816be51eea13108dd9ea28dea363ecc9238f79a669a305aaf7384c128db3cdeffc961169a0d4c9cd06fa65a5)
(br 98
(pk 8 36 0x10e8934c578763d0bb1d3a6ae7ae15d21fa5f5dbff4ac6e9967c0c9a51efab742876619b337b04c32d4e6e52587ed19334c9e355ddbce17d763d43b1c2e0f4dfa3cf99ae682f366cc3b73e5cd91ac928363a9047df388eb728ed54eb396a4b95d9868b679e6432744c42a76fcfa6934d8e0a844dac76fd0a0287d12494b1081167bea5661b7e8555219a75ac0e2da2e8a66876192d1a5b7e095bb1d2081c4272d16a7119722d67e7c2c693e8698450ea767dd76601ed3e17cdf6fd76e6b95124c9bdf977d07b9aba73e66a560930e764ebddf69376aa064965)
(pk 9 43 0x1751cb1262bb639b3479c4a29bd0b9e07b6062bf5db916dee137d90a93217bd7c6bb0bed3ec8a7fd9700bb42fcfd36bc9a3705b769a79df6d3e59396d549ad546c2e3ed15208242a1603b6fe738e7d9f9ba85479ee2d3137bb5d30ef9daa81d1b7feca0b48706fb4c83ea818d701b9c9a2bc5a7199546536bc476da747afb0c899cb81454d2faf7015821731439345a159b0ece605c5b6769f3c234742bff7a5df24a36e516daf299a499b6dce137daa90cba6738a4e9c79cc999e4ca9d9250a53e3ad5eef248c1c5823e8563c1aa060bb05aa8563dba56a8df94eb9a2bbec3208adc7170cf33eb5516edc100d3c2a8db9335af77d2b24aa066d1e85fa61d916b7225ce69249e62e1316d56a8191662a8196935f6db47a148c11be8465302a279db95db7ef5b9a15457b556e5b8ba1dd369f6be6f74b383daa72e01e8f540d709477e43b2f47d11826a2a3d67ad9e71d3782a9b37ae1196dc8ae956da15ae01e785e5a77aeda94bea8c429d9cb2fc3b28ee68b6a76e9b5eec70aa8da3fa6d79e47e7db1d676082376e3b05bf1e925d30aaad36b5933188b9670ab9a9b60bb625f45716c2243989bdeb21aada7c7cdbf26679b9a5e9e42e9deb5b720dbbe3a9682166fec6556e9b7e1544609969be690badcfb5d16fcf37e556d7be8a61744f690aef8a42aa556f83ce163960a7ed54b7edb7682edebb63982c73116c52fcc48ffc6c9216904b577c9dedca36496e9a33b418fcbb5ff77c92caa81a58874ca74d217e73993205b7609e52aad109cb169af55b042ac7734c93c9e62145b465ca8a17768b56e1683c92b3a0f3f57)))
(br 214
(br 181
(br 155
(pk 8 40 0x260ce0136ccb5c5e384bf0abed54806ada9c998143ee653a8b028e91d46e07528ce019b29836834bd1065ab7002c68f6672687b555272ad59c3f33d75b393422854bbf24360a548b095527bea06b5ace8f5b827e6614732052fc36694c6b760a20bd2ad8256733e8b34d6e81fd06700824e4a3c3253e635addf52e81a9d9b54ea81aad5b038bf336f619cc7d9be15266a532133794c49bd32b85282b59b5828f77ff54e8352aa04afbdd56737da9ca39bdd0aeb7477e65f98876c5478d69d8b42d55a64a613830dd09540d26850f9bf879e36d6c8f4294c1ddfccfa6025f61f7e68e4be52f9e17425424e5eb00c6b77a7303876fc2ab317969334d4ea8184d5b28f99a0d6aa5e8b6fc9243f77d3b11)
(pk 9 42 0xccd8bcb49eb7a6fb52817e6834d0815b68682447e0a5531a766952e9b4e810c81e8cccd2e4b589c937c47409334c9cfbd7bd9e1ef52c1c290cd219d4bbcb08a4929a750688e698143f67a771601ab611318fa51b7230436a644b84d5a112d59f3d28d6edfa9762de93c7fc2426cde0201abad28cbe4a847cdbf1d65454b933088a56ea7479923a8cbd2a0c9134d4e71cf1bb52736253ccd5037d11e9d8fa54cd41a19cb94dab557999849a09c96da5646cf9866d8c615f1ba3b524e4d356d9f4aa1fa0d02ace86972373b8275df66b9953b009bcd2ad0fb331390c34e668b52b050d32a7623623053685a57d8b366662c10369d3104cd88ceead00cc97a73375b8218fe6402c14a31c25993a019b53a9739ab4555029417e4f355e2aad60a151e0934a769426d4adc5bd2804a58f2451d6f8ca7d4edfa653a6c9392453d9a64cda96d87e714ad3b04ab6ad55ec400966c4a6cba6ce2619a2f2db94f6776da140aa81e66fa326b94c62e85d92a2fa17c4b9a130da89cd5a1f89d9fed2cecf1af34b687cb349924a57cc4bb04a67d3b55a4911552df8c8bbea59930dda737db3d5649379f4f7a9656770befc8069de1356d6785048e6626912e050fc6ecfaaf33c3ef257b5d4d262233ed2964914cd3249155846761da01edb3ce685fda818c30f9b4264a887fa7c3f728e7ea19f4b21f6755f0988c86191bbc928e5aa55f66f5551526f9645a3a87d9f36829faf7a6486691d42374cd211bda3937932abcf94760aa064e39d284e6d1b5bd2ab7266aa06db5bd79651d82294994f3f332f))
(pk 9 54 0x3a66668b5598d5f6ea0cd2730f35142a4ff3ce69d45f4c5b4356787329341129bdc128b2376a3df637638646a51e67e3bd6cfdb9272fca0d56619645a57c468f43556fb2c8dd2b64614ee81189e6bd90fe867bbc587d917d966491bb6d1e618642aa8194777afcd8211632775a8d8014ea332ca14c32cca88a232904d17e6dcb395d22b9b41b16a0c228f56907ced8f4a650c1488444c2a6195134bb5aa0fd38f647dda9bbdd7d9e5d42237b559e81419510ce9d814a6697df6507bb50b4b99be88311a3d9e8110a959fc743ab4c36e4a087ecfce26d4ecc69ed5b0c86d9d9348502a1a657ac5547bc96e428ca6830486f97885bac13b87e868eb6e5f997a85cf214544c8331559cc96d8eb06cb25302aac9a61a0c474d34be81a016eaf5da8f77ca683608115d35f6ea050627be337b22f7bc928e991359134daa057bd5f6bcaf8a94d02fcd82f8deb47bbe5905517b6986838b656e40fd02dd72d7b211951eafa56c8c28468376b6e1a6fcf340a1a2157c14a4c5ecad534ca6ba9867753b062c3f42e7fe8e223cdaad53c59c4df9edb57c914f8481e53ef24a88f95d28356b77a950093527964a6376aaad6efb392050fcd2115edda1535e325ebf5819a130df9a0d8d1b06f757bcf7a051d769b4ee53796a74797a09540c50a3d8ea854c8ab72c0d6e83088f4ad0dc9aca6299c75b72ba4121f42e0986328f55f41a04129da2f3df9d2be8cbd7))
(br 196
(br 186
(pk 9 37 0x41b3c7767bbe5319ef486700918b65e370aa1cb3088b31f5281ed6b992fc18cc5a37648c22b9a5943a3dbf0ae78c70669ab689e98639330cee0b08a25bc00ba66f0f8bd8b4906294daec0146d8a19c5b24f61bc9066114d08556edfabeb59a56713ccb7cb525f9128da0c4e9367888c36f28234844d334237138a5677c6239512fd769d3bbbec41f8703d9c46f348ca5936795bb14ee0902a3c4e150245e0e81388630cfba62409c47d9cb0359c2a6f9a2ffd1ef4b973c41a9756de944f4d4a3726adc321547bbe2295527bdd9f7bdcc11a651b1ba3d13ef1a4deb74987cc333551a758eb39cc0b4bc16baa04dfefcf44a0d4a8f2330941eff8d6afbe8633a5aaf99be384c6e543974130dd9118145113add6b25a3d75399663d332bb3133cc336b22116f1759c14c24df9e370a84cb5560e79e2700df6ef9dd5f37b95bfe9a3a3a45a375284c25b2227a65bf138a4a08b5a9299cc649b49a154a23bf355bbec4bc62230fa3df71202f8a6f2cd6736bdd1e6332af8b4afbeaec037db6c26ab0e9ceaafecfae826f85d5f37bff5284cc316979af644a693559b451169663ed21a4bf44a3ddf49a755f08a2894c4ebb6fc18612c55edff7655f77ab3bbfd3088b8dd0a33c4f4998be9cc576a4037dc19649917b937a4a6ef51eef825bbd34728ea94471bbed130fce2113e43a4d8a24d9e0b6e9e615870b9dd36896fd8bd37d89c9aa50ca044afa64d0ca246efb20f9d02272d4428f112746e194789df64d6f6d8e5beda58e7da7)
(pk 9 56 0x348ba9df6376ba144e27d267287ce6376bbe8846ba6c64e78727e6bc49dc5fb6836387334a4c5c4285539dc2f2d4a99a23d278edb5baf6833485e1f478030fc9bd17c6df88e4fc5d56130869cc777335f4137261f6a4d2e5568babe1343a5422ff9af959b25faaccd7a2731baedf1a9df7ce8962c607ee215734467251b3282c19538b4f27302dba8b7db3f15cb57bc6e1373a7493168bc2ecfdbf5bcda6588a211a9cb945a14b57bd3225d9fa4f6060db8679adce64082c5c198b455235704a9442d5c7ad1a6cd1aae1f6854b6f299a4d0b7232c2e66992f2d1e6c8af6a53a3253e93e706ce58b4e66fadc2587ca6dbab88ed54d824d20db72874745e854390aa494bf320c89b15f1aecf341e4ca0f16919330621539ddbaf5b1caa416a58b55a7b56c4ecf03af6449bc2a850b67941bed8a934291b1d8c2fd8a72502ecaaf9ce64b61e7c55b2ed55f6460537b3f13e59552504f2d538b9adfa1d8eb71326f44a779d8683ce631ab88413df32ec74197237118bd7081d1b1eaf63cab40ed51ea6d3261a746e8786bd12c935f6493993939cd239b3c5b26591cdce9286be313e3765c42712681cbf13b7fbacf8198b6692fce61fab6e9a0c56da7fa6ba8be1cb30a08df53bdffbbd3cd6b282f49bdaab7293ccd552655da3dc319feedb96a83066fcc11eec58540ff4d368f37bdd1689170982dbec6e693eb9a0540979b2597e65ab7e5fadf9d3224d06fa898685b348bf24c1aeb1d69dedfb9abb5ba4cb40231356a4cf20b72d56e18f925f955e6f2696a77bc9344f3735bf479a5ae297dd38fac78567eaf67))
(br 163
(pk 7 48 0xa555c5abb73a0689c4fb3941b7e7733e33f9dd395b031ad5f628455aef44edf949223a757a81bb58edd41e0b0cf97aab9f79c7a8cdff0bedfb74e2a81a362739683ddf5159e9622c48f4d81bc969f3644fa7b0394ce9defcd54a06941334b50bea768d2a814e8cb49e0b16d451ebd2ad43934f3379a5df41edf8dd8ecfa3eaf671aaa992cde691a64d7ccf85bf7bbb46e2d632e4c3)
(br 181
(pk 9 40 0x5e9d56b4fbbd0415d9dc460bff49ddf499ccbf0082be944699365563e4037a5b9552f5a9c0e5cb2e090992c230984f32fc8d66c81c3e7857cccd4f6ab552f5aed5b2e59700a3dbaa79589739aaf9f5c2f8c205b55a4aea06b7a3e6bb168155693258854cbd2155a92c9e311df6f716b7e1ffd5292ca4bf3c0592d0a6b9dca6a8182c0265259bab617c4e1319155b86aa09329dc533a2f1b866b4f854ef582fe99f412d4aaee6ab0fc7cc67f282d5b5581cc90bec892c7cad2980815262ad3237fd271f63d6f821e9fd55c5201d73422b8440ec0f1f2e696adc8159f528249649be8eb16c2f84ce68f1b87c5b060bc2d9174c2f1ba651eaf807bc9475cd1adf66f56d572fce6db24556b765d279fa1d89dff093fc978f9b2050abe367da7d54a9d95b903e6d4ade48b4475d84d5a8549e5ecbd40c11978dd32cf9bdf6a81a152c0f670a7d324dba9585f49eb7b3a75af6a5b6a728ead1ba3c0ea53043f02d26019c96eb3e6f4ac339e336bed76d4b5c5e17c32db0fff5339b24cd2a9d571bc28250230d2e1c1f72bbe8330dda936b9bef4adcb31b7fa1f871faa67d169bc50bf37acd22bdf65043ec50bea76fd6e8f13a0ceee560f4cb963)
(pk 9 51 0x245f44624c5a9bfa2d8af76bed5030aa562a06934d9c9672946b85a7db97e62aa27c70bf26f546956a2abd27a3c02851423ad2098625d4bab67168dbf0be6d2ccd2733cb52ad32be8c81c930ab189dd32a06cb8661c7bd179e55d954ba746e2bd562388c12fb76e3865d7a7fdcbd3167c7abb7205389b59f03a950e6330c3209059061f57d0ac721805321fa0f55d4e09179d341814ca1957cbd765de964d3539865f8f417164fc6fc64575b97eed42986f7a655194757c6b04836c734a0d31d5a05fbf65568aa4fc6b28eafb72872a741a598240681b4a60824de77059862f32e092f5aa2fa54ce8f04285245af40814df728fc128346cbf8bcf31bec854987c9a5ecbd74cf09be6a201aa0602872c16e5578a12c8a221cc8251effd0a7bd7b57ddeb3f7a4bf46d825eaa92c96a3d7fe855d699db9049b51e8351d8b56c41b0ae5109dcd28f63192cd9e2aa5c36b2ad1d9f9c5f6afaa9009dd4e22c8507923b6f459c8546ed4a0d57bbe77cda777d8066f41f5a93cefc7b7235a56368dadb2f792dc81c96693c6e1502abedfaad07986b7419355b5037e7677d1960c85483cc90a876cb9bd2b0f73effd3261d28079c5eb41aad76a81b1ddf59d574bd7)))))))
(br 180
(br 121
(br 158
(pk 9 39 0x5cf35e81cca2f154bbd95b22cb8d7f44693d76af868e3a72ebeffd0a730ecd23577a270982ec6bade2230fe2c42389c799a367ea56875b97e4334a0c41a1d7574c5e65dd37d49e2719464d21dfe81fcb994db7d5acde19515b9768f543a0c462b57c944f162103eb89f478fe63d9a24699c51e0da75066938c73148b669b3c2eaf37134c1cf0807a755fccd9f88d56db1f5aedad180117396d700c7df9435b34ef109242f84c3f0fa95aee4cb3434462bb6c42ad4e84cda8912b727193432d99a45a2f6305f6ccda89178fa736a56b47a7536d1b54d26bb6b40cf0972276fc2663435066f254ef7888446fc8b62c4f9950b3b21d061dcde2e875989f6d8ae7d21c2e7d1f3c297c42b5807a1a496ccf188e194e934266968c861f97a8e9947f0564336a1ce66f3b8feafc5a7785f42bfc8b70c3f1f5264d3cb54322f31ab5fa2e874482e545ce2749ad6df9b5ae891ac268524877e1a2c2b0f9b4f36b84d123f3c2f8ce4b9ab71f5b97397e8368cda8744a56494287f5f1f4ffd30cf2ca1d12ab41b9a655f710ed6e4fd5a496b8febacf0a5f4ea4c86d19f5d3ccc0939b9d3a1fb462dce67d5d4f26ad190dcd173c22374d0e6d02516e99255f4181f5c3a625e33b5d1cf7b2e9c617244925eb2e654b)
(br 186
(br 190
(pk 8 32 0x9d6f4c9a5ba4911c9a9b46966958a5a96e46e5973c6bbdd41a959c6af8e365cd5d0a670900f324bf46c1bf3d2a0e356818d1c81e359359700f6f9796494aa23d385d3cd1a836d8910ad62316cee1e4e2d54a8f4dd7d5ac5b1189c00de69acb9aba697c423e428ccd3444721a74643eab50e4d351fcda3e5b613c03c28c42495acd106c473ba25a955a75062da6fb41a9516b9369d9409438674624c271a4d4c8b69b44bb46b57da35d446ea2ed7d109e4d27855192557b2edfadce6834ed2a07a5)
(br 202
(pk 8 33 0x86ab590ce3f89f7ba351b269cc5e9d855277cedb4a9e3fa9551985ae7d700b5e005975973a37124ea0dd357d3201738fe8db5e2e4c9f49a431184d4e3fa54d21db159c8ae57c4e3d4ab556e1eadc7f3c85df4279334385182d85d977113a6b14d46576134d2e9b2e7d7a5cee851c8de9cb4aa64951629bd06872ca369d498078645daf5580155eeabe7d17eb884241705daee71089f39ad6db41a6d2fcdeab62dba9d124ea0dae7f15f2ebc5ce5fb22891fcd465a4d4eab4185df7b41a89c12b71fce496556e2833c6f17a2c511c861ae78843b4f66d02a8d45c5e2d3b5f5060b8b5453eabf9e6de1ad6234984f941953a3613c9a33cfe87b6f92f94aa68805d373b54e6df9199330ad9efa93176d8a71773c48856b8f)
(br 178
(pk 7 29 0x69419647a21bebbd3c603f8ba100f1bd32499a366f24eb45dfa5f8852adb126fa9d13addd0aad8a836b87678925b341a74fedb10f684c2488c86547dee9a55aa27269c4249c6f74ed2adf6babee727214637ab71af7d73ab49a2ea7353458a32468fe737381cfb1e6d23c32a5d3b11d36076bbb4731fc5c3fd3b6c350f864474ea0c8617e7871648695a36e736a343ed774dbf89)
(pk 9 44 0x8d0e9219c5364d528cb7b9a46ad3e02155d0bd637a64a6705e69e716967d2d190e4fa69d7aec03d8a6f3c40e4d1939ce67d3414ce8e57458a933cb464d8f334c600864274193532690cbb8079be648cb37bdc7d5bc7b5ef2446c5e51700db63e9cc522f3b8064e49fa3d972234ab15eebb559bc32db49b759173a369c57032a73253ae99dd26d48bb6c4d05a993245d4edbcf62a94de0e0d8fad66d06ae68d16c732d34428d1ec5743974c464d41b749c9b49fa5556136db9c4fad66f00e2f1e216287e2459679cdce155323aadc5259804278244c83809959c6af8a4b3009e5af098bf3d3a2385506d8ad1b6c4f8fa3e1ce1a644ef75b9e54a23132355b9a6bb37894fa2e2fcf62a1c3fae02687f7add5f769fc633b8bdc68d055653243fc7a36b5837e7a64e227bb5a8a0daa4d398f51a09bca2e832d1555adb62baac2613ab5da352f4a8650e230bf741d242b1c35d4b2271f79d74446cf335104d17ad761daacdeed165947444264ba6c511c929dd713e9306c7697b7e2d399659e77a7124b2c6430260c35117ac924d25a930a5cb3636a54aed0c9243b5d597fd17f39be292a113ef5ba69d9cd4e8dc3a3c7f1de9c4d5d37ad563d11c46c57ba0d1a435285e92d42f8c7cc508f91097e6f196db7bc7f092594ec9b0e656a442fd2be32bb135ce9c1b5ac2358f3c5fce3ead33cf84b7b3))))
(br 95
(br 163
(pk 8 54 0xd5b2c298675d9dd262947b55d1d75bddae8d2fecb3c6785d96a283196afc5a36254bec0c02d790c169251ef1129ab8c03d9cb729d11cd30ada32f48b0b465805e2d547d9601ece49c9a615be8242d65c921db95e900b7a1a2f56877266532534100f1d4bd379b22bd9cb031f228b720116bfc9624aedcaf1633cd221ccb909439ddced7bf4c67eb468d1fc754977ac534dbaa2b2ece51fef0d492974c6b316c3a5163e0fd962755ec5299e54a4b7347a92daf29b72b2dae3d272bb37a1de92e591499dc0e434e929a0a209b2b71451ae75d44343aea672494b3906bba318fcf0924a61f4188e6fbd4fad1a9597459c6c8f8cec6abde718b0e60100d0ef58bb2cd05338079b2c55b90e49fd1fcbbd3)
(pk 9 35 0xbaa57bcb2ad73be84804b95aafaf7aac65fd7ac7f73bd50d27ec556eb9685f7b8367184cde8f3184ee35566f1aa5671b226fb66ba1464d7e4d365c5a7bc7242524fbcf3039742d45cedbdb6094bbef5969d89b751ed1a0c1fb9c7f6819a08d1d9151ca1aaa53da3db61315c3e071a8b6ad5f7b9ef6ef4e9c4ecd4ded98468ceda9dedf2c8a23b72957e79c6f52f86ab725abe2da65a06cfd5a5d0fd68e32cdf7bba0804f24d3247c1fdb3c68694c434ecba86a0cdf1d4ded5e9b186a9324b6ca6dd74c936a26d1a934a632271d996b46db4e88faef5172ba8f7bbc7f61c4e024c6e611a644a5d24965d33992b31ba16f947b5bd29a1576ab7ac7d278e104ab2f754a5df1024a459938b32d9bc017887e1dea3ab14a52e8d4de494b9da0d46cbd1fc737ab529d37a1c7f41e2aa8da34122924d6bf43b3860fb54d4b94aaadeea8c5553a51d769b46ba62762876291fc00a3685d9a7625468a47fd7378eaad16d944b4ed0ef10ec3e4eeb47f0953b65e72f))
(br 107
(pk 0 0 0x0)
(br 102
(pk 9 39 0x52807806ba14f6abd74bbd7345552092c7f2e95e0087cff36a9cf24cccbaa0cc1fb556f32324c9b4bab2d4e29f549aac29d4b16f78c9ccf15d76b037ad5666a6c4a6373c48363e8caec9e615bdea53fc65d3b0fcbf44b8a95ab16a703eb8b64ece30fae36ab9aafadc7d4eed4aa24f0a1a2378b75743dea57ea336d8ca9d0d57c0a6500a275c9f8b6154c65a254d1c5aadd57c959f54a1f322e66c94cd0a364b4d7febb1d61d8a55627768fefd135da2346a95ef4ec9d92bff7acdef725aac4e07448a47f4af5ca38b6ad1aa276f86d96cb2257d24a94ee297b89de24b7fed7a26767859143b1fd56237aae85d12bd5da657ecc9a251c3b55f3816d75ca2525ae127e17c4baec26bda56d9c754ed787df94a9bd5488dceabb2cbc496bbdea57a9ef529bd2d0d27e6687dbafd3cd16231ea3f11b75fa31bf54be21144b9bcb29b2d4795f38b55f84708367729f796073cc7fe32e76d5298a5dae765daef52447e868b5376e3f85d5963f0dd34b7e8f3d459e5ce0d8d63f9bc2a8082a395d2ce5cd77a028b5cae63981694bf7ebe916fd3c286a779b279a5541e4fdffaea5c89c46d7a36dd49a356e7f8e6f79f5754a15acb2dc50c796fda7bd4a8f2ebdd6e324b1f565a2dcafd65ce62f5d804963e1e6ef5ba8b7c6cbbcb645bf02cedfa71857e29a2e0166c5edb0c9c693348ff014e25a6c851a6c54864b32e9e15f32e54529a95fa268f17e637e51b52db9aa3685cd75d4ef0410befc8e955259a54a651cd28f24516bad0d0ec2b76a36f565cf0a6722c97ef5147e2bb8607e795ec3b70dab6e63008568909a6cb315c5e8bf70ead99fe8ba5991fd570ec5)
(pk 7 32 0x9d3dc7f5edea8b31ccaacde0709e7aa6492d99a52a8b1fcbd3c9bdef4a2b52cf4265e2d268e946d267fadce68690c738b56f3253a1c399463439cc864b16a9c4e8d996256b0862d993e9bc0ab7606e50eca7fd10a39672834f26926b2e3ec5b144ccfe2679cbb4be2375173b13e835af46ce6c52f47f38c2b17))))))
(br 126
(br 190
(pk 9 44 0x63b9c2a62875ad1b57d45054e538d5a62991d5af6e97e0d9bddaf2dd1cbd65cb9449ddf5a062bca3a7b4389b3bb032fce2dd7d4494d450ab9b1dce2e0550049487cdfaed51906d06777d039cc269ecf0a3d9644baed8e9b3690f12c5ce13bd5bf05cf57ac1b11de59b4d7891a3ba1109642aaa952ecbccb4faaf3b8f5f4e78316d0a3ac576da9dee1306512ba84e1d3dbece62a39b1c1f6640a1b0979c4393145362ef2c924fdb6877dbdd0b9f659a09962c0a49f93329a34b97d449dcde9b62735f62adc9e621924d26da64fe931ec3ad69d8321554e5300ce6830411ad3d8fe115b9bc2f9e65c97a34bbb74158f9e11166f12845cd3bccadc545eaecfc4adb54e8eb5eaf8ea5363bb51251d1b0bad6df8844e770777d7db5c7f0be95a9c73075a3bd532211384c540f6359472cdd1cf2dd56a246574629b36bb5eec7538b665448715d572abdf601a56a2b72053ccf0abe43989df3ccf43d3b5e65dd1acdeab0e3bac737a65aad3e02a65e6217fe232658ea79b3c89937b1d06a3677568be78d6ab32838547f43f33)
(br 178
(br 109
(pk 8 35 0x1658fe4343da3da14bf7a8671906f45bec7f21d96329daadef436257632d36c538c4ea77ba3c0ecf418262edcd857bd5b5d5ae206ec99a72d2af5038a5121355cf188e5fbc5061934a3686a1a7b7687a9b5587eab8eac556d677320da367bc9742b85b952e737aa3aa759de2ed628cb73ab685099fe1c5d80bd526637a512073241fa4d0e3e2729a1a9546c696a8c965a56fd4194cfb1e254ec194adce9d90d9eeef2d9141f46cded54389c328f7a9e669a54d29dbf4e3b38bb33)
(br 186
(pk 8 34 0xfd19439b58ecf4ec6b4ced71d43e8959f86adae1066791fc3355a8d2fcda8376806cf5c29da241fb3a3d2b0f2e74bf3ef3addae5cab51b2ca0d0e991d42e4ad068dafa3eb647ace69ab5c786c509a7b24a0d39d915c31f297c104b347ab4e223b7e777e85d3b7da1c2678ce19e343e7ae1472d3e3d6bde63fee8de884de558fe3a84d5a9d064039b4ce8757daea72cc3ced0c844d96aa5f78add3238b57753b15c468790e569b7869daacf21353cd9659e8f07)
(br 158
(pk 9 34 0xcf2b41b0bcb36a47d70aadfa0fc9b4fbd6dc8a41f2cbd55a2e8f7d4ed6f5ee6984d0a870bd8e9d09bd53b4287c777d99aba806fd379e31ebb21343de26d0fdb8331ead98beb6fa19a8549e05adb4f83337b8659867099e32c972ba8568f67b6de90be2578c9827dcc4c6a9755e3d43201bba150e6498e270fd9eda7d0082549e3a1c322700d0acd4f61f2ec0317b528595bf4c73b8650e1f87f6645b66dc89c0a3bd79b3f00f49effd56682bad1d764d2fb4eabe8badb4fa4f390e8d8b28dc49726fa3c2ee689d6e73c1ab844af51eb3c3eb1c56951e9246e97a253b42a4fed2fa3deb02bd2137a965362ead52f3e9c58e9da4f3e2d1d1ce19235b9e6ffdb6f736a15261344a7605438fd56e6277f8817196dfbd143c7513856f12e5a34f619ffdf19e35e85f37d0aed2cb72afbc939b75a8570aead9a1cfe3f5b65914a3432870b90de4b54def488eabc4a8da0d4d8f66428cf1a4d565f9a6638bd279bc865fb547a174752a894d341a2b2af02e86192f51c9a69d2cc4752e8dffe0ccd2dc815754747373bcb5d58196666a9741aad0c9cb3eb22b4faed2617066362b4ee2cec9e50eab09a14feb72151b34c4d94fb03cd169f4f625ce2d5118f4b38e2ba4c28c70966018641fa65aa5eab43a37ffae14eb66ba89911e39a4b2fb11d3b5d536d567a4c2e4356864268746cf1a762e1ee3)
(pk 8 29 0x15bda5e63596e72fce686bf5268d8fa320fe7321c39f58efd6d3d40d8fe039a5deb3f7daac86d1bf47f496bd8aba9784cbf46c24ab5aae19784d263a4bf5d4650d3f4da48a0cd33972d7b723ac02256aa15566f37dda8d53a2dcf0fe2f8d6e3c4c55bb6cbd0fbe3734f2278f11c2ab547a668ea43c736d5f7a978fe8da1ad71beab73a394e9cb7658a8b3cb1d0d2fd1b21a7f08a9e1f3ca7175c289))))
(br 163
(br 186
(pk 8 33 0x59cc662719c55f5da4d451de3c22a7334a2a57ca35a1c3eadcc4e61117a9ce37b67b96f244a13adcde3d6e536dd4acc8894c94ce719cb11a6c2512a2b95eb0d2130e6202c783a1e59c7f639dc1546c9a76a71d1325ae8f46d5b6e84ead0ab9526cf48235a0c26455c76aad1df85ff8f95ac5128e2372bcda7d3a9b6e83aeb494aacb856c52dc028044fda431f4338b6b706632d3d9641b4aa9d89250e8fbd95f5ba658e6bce6ed7d2ca3c3167c66e744a76ed47b8a9c6b2bee737a75a880aa5c7ae22334838026fab6155a897e3a9cc5ea7769f4eec76fda906c0a717ac19965ce8f644938da7689dde18fe836cb)
(pk 9 40 0x1eae549adce6129cc3e0153916fa7713e6f2f506a5615a4cd97393906ecb3414ce491ea4b5a8746c7f07d931f13bdec5739bc014396576f576903de5bc91f2957bdbf46a9cee51dcbfa93d573bd7390d0e938b46cab8475d8068f10e19435ba5187c50bcb15e724c6d2f50651e8373a9cc8ded55ed6e53459ea9ce635e3ed48d6238cb3926f0897eb704bf5cd2c894d5458f43201449dc03144ded72fd27dae84b377a8e520bcb28e13c1949a37d42cbd4056e19e3d4e737d1222f5f5a851b2fd06a55a8aea3d5aa1f00beaec4e730be95335e5a0e2cde4ce29dd0f9e3fd960cd0d08356f55ef37a1dce219bdf4f84cd129cd8da355ce1fa9dc5ec6b5d55b7d6ab7e8373b22874abcb499722529f3414ce669251b16099d8aba383ba45bb2b14c399ddcb6e90c2afabaca89bd1cbff57d5af4aed976bb1526b7250892b6aa017a5caabcb96bccd63438250da766f335457a94dda6341a071fc3207df4a6431787e6f2fd2a1cc325fbeb147f3199a1f9bc4ec0c57a554e87218aa073c26aa65a89bd1b354fa5fb14a7161fa1daf4aa0d49e7ea403eaa0c863e402ce4bd7a9cc2311c86732fdaafaa72dc4e1554e95399dd756fd3d88e11b864cc5785511da8a76738b2fc99c543e78fe2a7eaae8b379972cbd53b5d8fed2871fafa6f930cebd96c4931cb0be6f2c8bc7d1e1de599474382fa56dd0379155e68992a29be51d0efc9bcd2730fce34cfebc91f25bbb35749e07ed1a7b6ff221ffc9a19f5c470aaf5146b6e55711cd2736eaeb27269a670c89d1eadab506c58e585f129eacf11a24f36a87efc8f5baef4d339a1c9c9889c2aafc5bc9257579da553c615a3767))
(br 169
(pk 9 32 0x4e8aeab43d8e08f74c799ba0b9aec9e68f7aa255f0aa0da3435ef0325ef5138042a8941efc3f23deaf16666300e7ae106776804dac715cb2f5559947a2925fa76b2c3f4ab7e1170fc5f19bd0d0421f23559f0ba089737b6c222cd96e1b3f73512959fb5f68c1291cec03c1b31995883281766b2c8d0f00f37965129de6602565abe331e57c545eb86630dd0ffd71c5e63e711da8b551e6f93b6227ccaec85e9c5b68f3cb7e1fe394d0f24bb232c0a2f32b9452d1a76d5af8c5ae2cb3884bd104128e1fe39a0b4649378145ed532c585f999ef468ae78d71439f06fa1658ca1c0e9329aad8a24b2490a9333b80e5e784d0aec127887dfae7369245295b75a332b334aa74c6dfbd4c42a13f3c158560dcccf01d9edb345f962a14a66d2f42a9de8f78b1aed27895399a57b8711aadee4cdbf1397a1557cefb30bcb215739be055edba7d63d96cfd9768dea868c5ee878beae6798abec76e85615348150d55e0d127f)
(br 181
(pk 9 46 0x6788c2b34db6835268310bed5f6e9be2c952b70c16487ea0d94c292c8f909bec65804f1907b34936939128dbae954debaa336a50f0fc12b2f1ff5999b71edcbc43dd70b7c820a779c6dcad66f56a6450a1ef244ba0d39d9c9b11a4a0cf85cd7bd8af109cecf330fcccecb08ab78e53ed1fc67a0d36f70065938c7f1966fa1ca3a8ccd35ac46fb5db72737880526ccd0ccd4aa54278d7528eed108942b47a1ebdd9d8c2a598140e3c94ef55d06bb06d3a2bd57fa01498078eb4ed5a0756c7f055ef09a643f28e3e666bb205644de6d87cdaf193666c51bac7e181d3659b3d9fa750f3458adcb5e1512bdedb9d8560fcdaf10ce93678fe4fcb2c7b2d2ab1bd51e31b66251fcded747b335967dfe827b61c4e09c92b2c86369bc2aadcfb5ba65759e10a9a53aaf8a1155266d3e3a2e68f99922136d9c223fb337d67e01ef7eb89738c0a073985f0987c01219bc26fc2d3e9decfc03da31f37962893337c2f9921103b2e7356bc43e85028ff0e8f19116d998e7d6e8f711f6aecca1f6a5068143fd9d9ff442ada1e954a6ad7886cd76213680d5b6778cad8a9d83489dba87d776aaf4a9cc0a9bd9995e24a07049656da5621b1cfada955d058a6f5d50f04fe8ca8d2543ab5e39e3f9562303abefb21a567a8676d7e17c6955762a53b2cccd4ab668cd0e3f51a01a1f6cb3298a5e39eb587c7fb2c128067c290452596bccd08a1e87d9acb138852acf36807b461f1fd3b59f332f35e1a1c43f0af0dea87af62165d166e5e266b6c94d908b151ad781c66a579996677149998becb7bd0d89)
(pk 9 45 0x1f7d4c50627379a5bad56aa0d8bccaed5b8b3570ef1f26cb5e90422afb332981d2b1fc3eaddb3aba7799ad1a0d974987e5ea2d2794c22afbde92c5428aa5b75f2cbdd0663a338d379270f13aac553672cbde01cf088561f8cb4294cb34ac2a9dc8d5a399a54268939378cb15ef73241b4a9665955804e233d974ad06fa9de2bc65966bb1395f0fedcee0155bc95476767ee52373342a4807a5562fe8540d514b86df87f6757ff4cad7c66db55eed2cd2094c42ad42bd47ab74ac8b55dea79855378256e2a3fb337d4e82a95f4c9bdee6d4ad6e1fbff0883632ccd29b5ed49975ec0295b743f5e8078f9fd792271fd33a4f28ee56aaad1081c245f42b16f562a15ef4967e2b8c8130d167435cb315ba56132236d46d9dcaf741adeae048a8440113b94d2835ba56253b8573342cec46d9e24aba56f78950b0e0646d49b6df4be555576ed03316fdafaf9b3f08965d081d89e179693ca628b22959dd563d7ba256e1160929a1edda2893308b336d9b403197d2ed130eb7af59bd3b13a0c54af89c9255a6454856bab1db65fb761cee6a9b4c4f53698beb40c5494d2b2f41af7cf1fecb))))))
(br 176
(br 190
(pk 8 37 0x1f4b5ca19c99a3311c96931bbd40e7939876e324a76692c934429d00b5cdb3137844e2ce45739bec2a3e9b8eb0430ac7f623471f312e082289c949a94d2f2dca1541be842770aa9a491bb7e3ac999bcb576ed2c815ee9a42ab556ee5368d44edd29d8551421427f34d4e892cadddad5729078aead21a7635a65dab726b551b3568cbd7d0b45422a542ade9bf5d6b73d5c4e235b4c4573c84cd2fb0f93570a51a7b7c627475a3144f1a0f499a10e2834b9119cd06dd56db6217d6fc28c998eb3c87649498dcb576ed0231e8ddf40ef356addeecf41a9403d519471d6b7a68b7e2768d2a4d5dbb597109e3d75acb3998fb8e25)
(br 196
(pk 8 33 0x88157745e1184cf2fb469aaec22ef4dece5a3764b283258554b5700f6289d3dbd2850bee681c3712419db4358b1bbd297ce5bb2df81d1aef52aba0a55cd2e527a14425ebb1cb4581cd25c99af4b228cd0a3746969a1418ee17c2af10cef4a158b1878b691e39671784442a50a8dae50a8234aad83c03d6f551bbd13a7b62bd26f2e57b7350ac703eb8590ef1ba3d568d0be46b4f918aaba3bc977affd76697371c33ce57c0173b5cdac8bebbd3125)
(br 171
(pk 0 0 0x0)
(br 175
(pk 9 47 0x15c5e69418fbeecd975bb1c22d3effc75b7ead2ce150645a8821def45d097cb393251d70ce49b28694deb3497e9d52b6d56ad5bbd506110a83616a955a833773ecd2aed1f614759beae01e27735ca49804dadb0cbde271790d4a374eb142aa3a351064d7a22bca8a9475a1a93c5102a54321556eab515548365342b6c025a277dad614f3a746fb300f32e83c356bdbf41e1552c58e776b1c0542b6c570aa3743963b9d0df1a394416065907d3506a94026a1276c026d804c516d0be374293de4bd6869bc1b6fcd22f418ddce59b385ec649a012ca15db5f1520c2af7b1c5e31e4d0adb684b39fb37d4aae6fe81c7d0d526836065f8eb49ec553b2edb1081d6ec71fd3a37386150cb741917a0f494e836f59ef0a9470af4af8c7cfe9ef6eb22db066ba4b37ad9755a0cdc425963beecc03dcd56e6617b40cf0b140e6f6aaad26a0c02db310a8fea7255bd)
(pk 9 40 0x6aa5458ae48ab63fa745a3e00486da59258274666d9e2b88c3384f6d0faa306fc52f8de9c693dbf11d7672cbddae51487f0bc6e354e918f981ed51b2edf9c5209e68f1d2fb2ca0cfb998526f0d2932e50d78a1c8551984d1628be8f8156f475bdcb306c043698af4197eab08b3c2aafb331f7d62b7a28b7ec51d61d8672660702bdd2a692d49e275d801159c40ef708aad5f29516dd57c479eb7ace4f1a1cbd69d66693d208a4cd1d6dfa6d7637a9513979642f8576eccccd5f08a95161aa0f666fabb3b7660cd68e5cb0343962a15bf2ce38c77477a5f53a2725022530f8068f434dc5fadc749647f11c3b3481dee435da34029b3686a1114a642a804e317e63d9aaa9474e9392e4268cdf94349b21b74528b28e013c6a5c26df8b24900bbd1ad32724bd4db6d4a4328fb3466fa957f71c9521bd4b4b37475380a422fa3e155eadb10a75d1cb3539b8c86d5d87ece17c22a567977b30a3796dfa14199655a14f66faada5553b147f03bc4425e29a9c5a9625577a054989c9155cf34c81ce222dd7bd0690dd1cc68300a142a4bce3d)))))
(br 171
(br 66
(pk 7 29 0x14a3c65caf5aba8a8b054462f6d929e6dd31816cad97ab8958b1c734ea0d8adb55b74da63738464ef597e6484c17be98dce4ac70e73c207e1c3ce2dd8f313cc3f998a94382a2514b6cdb4edcd2e44277196454e82a2f6bcb9ed41b743ebb4e6c7139a225c3b334c92ccf1bd6ab4ec1b7a5c683219654e95a35cf999b46d875d)
(br 186
(pk 8 30 0x29cba099fc223705dccc62d0051e5c99a1916d673689c17178951fce0d79f1c3e62b107af716c4e2ea709ad651d3aab57c0e138053a371784c647f63bb5ce2645c262d8f0b58a1f65ab40ef8fcf67596d78654e78cc47f7f819732747a7f4ce0538f6717f3b5d1a78d4ebafb231d659033474e37355aaf85b6bd4e2f4da555f2e8b4de3738c642d992e1f2957dacb894118ba9e3cdd76a3cd34c9fcc6153176400acee73689f538e5c79397651a621fe190f6e8d4bf55a762905e32025941b5ef59b5ceed4aa3d8e620ba8a19d3266992d79b4732fc33b5e32f5bb58ee74798bcecb56dec15218561f728d53b12a1e8f02a6d7ba57d)
(br 178
(pk 8 42 0x76b1c46d96c63e69d539cd56f53d45b14aac264331cc6951ba348cb334c9a730c8540f67065ea3e834382d9cc651a250fa7ad48551c9a23584574bb23adbf15df61337a9c7492dcd12c64daa8ca6a512f8b5c420b671a2f72b2ca4ff418e68e76d66922851877a3d9a24fd3adfa77a673fdae5926ab5a35d50fd552671af981c9e115e2bbed6b37a2d2b0fa71b349f864965b2e5068db38f12dc3ced1b)
(br 196
(pk 9 42 0x19b2cb925a950783313ed78aa35b934154625cd08aa9653aab6e8bd5a958965395139a3d84c758aebaa7427b16cb765b90894f2b2992b41e5aa8c74aacb2adf127ee714afb0984557e500f06669a566827c2ffc9f9be25d6b03bdd5686b9de93690f6e9bb1601ed3e946954984f2ca347aef57503b17c551ba39c55a9df51380bcc99a8e52f903d519bdaf15c4f836135d4e2c513ab56b49f29b4958e515168d16c4fb606b6589dbac749855aa8945d8c3e43dbaafa940ef76fc3ea397a268bb22a7c403c6f42272c5d5189f38b145705f9de96382ae7251f35589d5ad798e3d0619a1f7aa4cda86885b6835584d1e2d07c2da4dcd4c8dd0659a379c65836b5adea779724d00b7ed50c85ce34dcade49e66fab8236d16c423503abedc88e8822aa0db7e5cb6df6274d9355af489f37865cd17a3496c6a2866a8a8338db5261756bd51e14aad1ca75aa2f7d792146869bc9adb25b38c945a952b38c5b03db468d47b435199a10426d596fa4d38bc46a5a4fd8e256287)
(pk 9 51 0x2d8b69c2e831f47a8314f2becb20fd67ad552edab8996a92d8e0ce66a4c52997d398bad1df6db25053a461e1f9b5daf53546d16935de85a3e32df56f4cd0ec322da3611899bece1fce6a755b9c3f9184cd6ae0c787bbbe9cda069ec198ae01335566d05f9c7d399fdaf06d6f4a613138454e4b9731c6e4d41a8a4755f36b9dda69876d5098444a3fb72089f52a056a87e6a8bcba76950e6228a19cc9127da4a32c9fb9dea1f165e89e313e256339daa017a40f1e01abac8d8044a436a815d7cc8e8ba104116c258f5d6e8e32cb23f9c5ea6f08d193b8a8b45b2cbd626457b4157347aeb74708bd5f5222e3ac5707cda00cc6c5aae2bbd62d1511daabac19ba3b3f37c4fbcb7b84c15ce597a9c40e13c9f8452240f5d2ecbff3352a48b4ec50fa013989dea8f35c70667437ab7d80ac54c8fe257ab9dda5e09119a7db2ae87c185a7d24588868788deec5015f7b6fdaafa99472597acdf475222d84c5ad3e2a5f94a99af7139cd8a3d0fe2d3bd2b365063a8763e87e8ea2eae1e8dcda95268ea6e9199a597655f15f710fdd95ec5a3708bd2bab517d9bcda2bc3e3f9cddea9c461ddca59769c6e7009b457a9d1ec8a251b99a95afb747f119cc7b162bbe9aa749d3eb50b4f9c69ded45bf46a3d93f16cb2d55bd747378ddd94a8447d8f7d9342614df4269d7d93532478cb87bb2430fe2d8e8313f8aacc53eb1cb997335170f659e621)))))
(br 161
(br 66
(br 179
(pk 7 26 0x16e350a1f7d3cc3b1390c2d9e68b2689c541b15d0e3f8858a073f51b998971fa711aa6d99885f4dc42a2dfa713cbd5f45e09333370ed0e9dd73bb6c3ca6551bec708ae231784d4add792ad3ccde9daba7b03aea27048099b02efa79b140e8d3980884cd138131e544268717e66aa6764b)
(br 186
(pk 8 35 0x3e979249ca672e4bf629c5266d11b569e53b6bdf5709a2ecb46e821d88e87951334466bc924fd91148a28cc7488dd0a51851b467c21dadeb1533b863edb2fd4e6d49ae9662d1c5ba3fa754a23d702ea4f5d0c7a737d4d84c0e2a0bca50a924ba87eb89736d2629a75c2e57e9b53b0fa51be8fae69aba17fef8c3b26b140e15edd43cb42798c4e6e275f45d1480643368e8bb22d0ede5ba0b5c7488ed4855528fe492f1b98c544278fe076e9a53a3fce3ec7805e739934d22d5155a931fc7b0e038dc2a276eb1446d1a947a35e7324808e326f8cd11fcbf765b911b46c50edce2703b7536384be49c9513c6874ea9d5aba47b5e13c9a7111bff742ef428d8a2703b75365f29d0a69d0f3b17)
(pk 9 40 0x4d8a62c03c7c9a2146e8e9de4e4e49e6905268db72ad13a8aad9cc5725a55cd5384c5e7935528fe230393603f0f7d4d9ba410eddac51d62b89dbf17a1c3e8147d5ad444e2f76824268d0055b0eaaa868879cf23d1fc458dc2bfa24b9d2bcb8e8a7b34c4743cf09b2c0d6f520876c53c62156d0e071ff5f6607a5e4d498dcdad4ad68d9e5af0ad7bf0ae115272c121f15a937d4dbb4a66956c1b6bdce5fa1c7fd9886aaf26836436bb5ed98cec8a1d84c42ed1fcd28748295150b8fd2684cde690f4f2173485524854468b06d3dadea3315c264d351fd8a1d81dea3e1b87c26fb1fcde7dad53bb50e3ac5ee35d4e91a2f1d10ef6f904174713efc87d54ad65eb142789c0e3f9e50f1eab5b901fe653a5e8d90c9b36150f9f4e63ac3fc3ae9b45a53a5692e5db39a3507d878ab4f8a967eb855acbbb24d6a9e40bb95c4d6aeabc96f24f324aeac54389c3e8ba1dffa779a22ba14262f7e167e27cf310b153a7905e871bd3ed8deab5b3764cd3bb194e1f529c64b368bc464d5ad5a520e70f6466ce73e8f51e0d8ea173bb54e6d71b81c7d7e162f3575bb2699a9e13653388446bb3b1756b34227dd)))
(br 186
(br 111
(pk 9 40 0x1a63e7a9979879eea54d30aab76f93186e80bcc5d1e718d6e536829e14cead5395b048cb26522ad31a1c9a4daa72eb6c0a466f7346e1a42abcdf6358dd9753abe1deb8d7c92719b57526b9533a0d78b721147c992a5db6ba446730aa3d266b3fea5417569b5ae15574de861bedf9a6ad311b97ef37908673713f855d91fa151fc6a995bb5e3731ecb5c7173b9a431afd753b6c6e8f78f7a10c5537c6b1c28d09e3aa54224d38b7c97c9516069ec198865f22d1c2ba9e34f66f8b9cd4e689b447002d7806a711c5faa359b49a8f230f5322300d4e2f37c2a7f5b84c73e779d9668299d2b56835710d415f1a4f6e4b34aa3c23371fced468541c7bdaf85524857f53bae0e3ded7ce69d478feb709f380337b343c08f55b30ac659bce69d179eb9cd5992a2a77423ab7ead1ada88d746fbdafb462fc5f8af4e8ea4eabe6d488f52b7382a9756ab6ef61e7a6dc314ec5d4e8d72b6e3c57dce126db3f0ef611e227aafb66430561f6a8d1432cd5193465f7a1fcf3bd9b2734ca6c9987bedca05a5)
(pk 8 28 0x7cc42e0ba3cb4475b9b44e18969dda90567f52b72b38df0abce15469ce2d071ea1e59c222569d974d79c7aad31b950798a1e5e4d08b32fb0e6e76f9729c613c4f9352a63039a9885d1e05499a2ad7d9a6a72fd5f3718b54273a3b8fe6824e5518cb3fd2b04b72b3a761168c9a0d4bdccbf5b81b84f352f3442ab76fd673fc522765c2f8d10b4617675a79dca79515261b8354ce2baf6131961d9788e878551ed198dda850c4fb46e51b4fe796fe9cb2c7f620dc6fe734c7cd1eda35d4228d8b55ab759ce61bbb8f7867931a345c374c9e5bf13e9daf613c5a936aa3435498fe2e1aa76c5455ba9c9afba59b))
(br 206
(br 162
(pk 8 40 0x7d4788df6c5529bc2a277a8140204f0aa7347a95f4de6e288c675cad181f7d09a6d3a92f72cc3500d8a058d334199b429df47d3bced7ad63d5bace5b8b48b0484f538a24ccd314b866d46b5e55dd970c2ab5ece4d2aa59fb7e3d5d4bf392946431c2a73688d3d844d30572a948790d4ababb4d0adca6e51e844552a7968c8cc3e3724b4fa20b3f3ba95cd1445552b1d6796bd57844da878338a5b3738aa8a28b4660936a1e13ecb68c043543c850f80b40c034d05d0a6768d4ab772992c4cd6069d0237d89f0aaea5e99a872613de9314ca1eaa4d9b52e1aeb1a93cda955da691d6e6aaf5b8d6cefab7bae87)
(pk 9 46 0x245757da746e4347411bed32d52187e914743d75e644b934578ea531c2835451eaea7709eb857b77a719b448b39729470fc7508a4949b5509e2dbd5751c26d3794df637478b42a8f5c5e29ec7f3988c1fcf27148eeb4fa54d5818240fe86914ec037a8144f8eb76b7e5ee643f33457cbd2fd7548c3df9157d0fe3b4382fc03489c46add249b47f77afa4c935754e89dee291fcf0a36879c6ed498555f46b39539bc05148fe496a223bc57560627c2a4cb75dea5f1fe1e3477e5a7d2a66935f4af9e8bade8ae0d4e23f9ccee3a4de27468ba1c5a134ef3cd813d321f8f56f658b6719be7913e6d569a0b550d14f661343a54a8b5e8549934c51b1080407ca283e29aa5b946c7f7fa55f4cd76ade8336aab58361deba6ce3399bc2f8b60a4c5dc648fbb402abd2adc9ccde2efcbc51e2106475c3e522d317d469a5373b429c34b434276708cfa214dcfa3a2e510adc221377a6fa661e668e6ef62c548a82e436eaddaa7326a9c0a8d8f4f23f86e175b9229912efb7652a7259fb9a9b7387e3f9ccf2a70abe8d30ed670287e2ba9d3dbd47f21919ad5d51873b5e3e23a0d6b9fe8d8eb144c9499a4228a5bf4a99aabbebb40309ddedbf539b50afae755c159f8ae2156bd516a8c47bd46efbf6598ef61e8b9909b1d73899e5ee3d39c269570deeba90d7b77a056cd166a1db150e0d422dfb551ba73ba645d2ff5d57b16adc7a9316de2493bb228da2c5c9a2162cd8fa7f4e9e2114ba5))
(br 196
(br 178
(pk 8 36 0x1f4a61f4bca60964ae9379a10fd572180526028f3ea3a4a6e84a889d8aba49ac8f89fe29a4cee21e8b7d697b8aedb2584c5b1a4861308b6c6f0e2a852dc4ed50b9dc38d5e6eba44f90d81ee82a7499e58a4d52a2c45cc8142e093497e6854ead9dc86d70255b735aaf2c0f7d7e10ee371f919e2e70b8540e5f8f4e6af83fb76f95d225cc90be6921ba0b149aa51325ead479356e7345da8440dbe43bcc915225c2f9a4bf539bd4a437d6b85b1b825c3237250d3506a8b049c6e76eccaeb7415bd789a68781cdeef5753344e43324e6694e9a13fcbf052030087d01d6b037a4c64955e5441b5ac9a73175b855aa9306e53ae8f08b6e87eafbeeb903d1e5456f44b8545749b556b31bc4268781d6edb67)
(pk 9 37 0x1c53a5f81ce6436fc4efb3784d8a8e87d057a8cb6fc29934b54ec50ad5526216286fb62739cdbf08f43d5f5325c814026d099350e2398d7dee154f35d273150fc00b8815f62f139b47a46ba13940a012e5aa798dde91964376457ae19913e8e574470a778450aa3d23de5f939bc479dd69f7d4a802271e814bf1b919a837728f427b1413d97e237aa8d0d24a3d5a4d59c5c5710bedbad9a1410c671b8dea74477a49a7900324a5617c5ece856dbedf528c1b7347c2627c85099e4e683cd24d568f61cc899a7903b6607c0a01490ddb52ab720d84d0e4d352e5d938c74979dd8da33fc057a90c8d4e84f33442853190cd229e734237ae55b93445bdc9ab72d1707e7a7f9320b8bdce5f988b4ff434523e3856b06cde4b4d92b25b9cc6b76d3484d0b671c499b9dc37d82e2f4ca2c14dd43539ccf246934c42e27c658f4f33617b9c576b919a82b88e99e688c993ec3ccd3bd8b1521315ab8d3268840ed9a2ce49a55f02addf64310c0090c038e9aa64cd56a7b7a84c4355cee8500d3d9e6c5af792ba9c3f15edb32f70f3562df58a871575d57b459b50e8e4a885577a071a8469d57ba0ad6d78f56e13c1b3cb941fbc40ebdaeac8a2c5d8a4d9b32205294e8ff4ba5))
(pk 9 45 0x1aa357d388fd5963e6954daf6353cb95b68f4ac5b7abe933606270ec0e4d12e114571734a99c22c527bdda336a364b0298cfb26c3b72047b54546a0155c7d22a54abd422d19666d24be92dee073706eda55d163f92d4a2baa909e4d72a1e8ded8a2955aab465e55c02b5ffd7d1f0ef1c2904a8a1c8eb5bd49edca544e59b6c9608d4ecdfea4b523f81d0f789b76584496a56e43e5eb72345a994a99a2f09ead24b6c2299da387e71e91ea2ace29157350898c7f4ab553af53481e8a635c40a1fbcb5ba54b946d1ef1169cad7a36734f637478e12a213c879fc7a7748225c9afc8aaeb55e1fda972add8bd53a117d439e9318eaf14abd47b3623d9686b723ac962e728a4c470ba3925e5a4d4ed3eba568e2dbf285334571d6e75d632d3a136d862238bb6e366d05d0e8d5ba152b15cde1322fecd334a750d7fe792686edad987df841746ab4da1f4ebefd41b4a9dc2d539b5ce99d3da14264b5b9bdf67f1e83543c2a2f6710f1ec571b8b71bab9327d1a925454f66d4eae11554aaa370c1b39adc0e698cb09a1c7a8b6abb49a11a57f9267d12de470bd2f70339672933496ff478b877b5e13596fd09aee691fdb613012153d1a4bf8b00d4393fc7f0550cbd6a9e5a7d8184db6fac503a74471f264e2c503a2c7f1393412115969d1c2ad9a6ad0fe716fdc303d9df18a21f2f07f14cc836fd39a749ab759637875d)))))
(br 155
(pk 0 0 0x0)
(br 186
(br 190
(pk 7 36 0xcd46d8efa99d3b248a4d379876ffdee077389d6e833c623abe68a1e5d68cde9d1fc34b2eadb3a94a55ad06ad4ed971969526b463759ce601629d1fc005e6c526d49dd74440cc96bdce3f9a0854e365d4a494ea0c6e87be8b8771eb1d323f94afa3a20cdcd2a29d7b9c45fb5f6d98b61336852b871b0ce5c9e42687bea0c0e1a88c5dbf0ed1afb1b89ddac7a7)
(br 202
(pk 9 38 0x2a6829cdef60779abe8d348241a92403ba11268f5aa87abfda4fdf6625ecb8b6b74783baed4e6a4cdf8536688f9a413c6648259711dee836a251d6eaff281cd287b74ba9d6458ee74987f39add5f0aa9c224d3873a8343d27da6a8951b89c9af33539671bb42a095b88e0719e79969dcbe57cd81e4d1bbb42acc9327f34a755f43d883fb1fd20ac7f63e7a554ec6e639a533ce4d8f171cd5699076275bb86afb550632ddac700836692331bf89b588a2db0997b34aad912459e12f70873af172ebc4033c589cb145b6a2a9e3df6189685e1ffa0ba9cdae18037ba43170ff4ea5d3b1ac19a3ab7798a5c861f2d3ba9de3fa8d7db5e6d62ba2c8b1cbae705dca378f1ceaf9785dcad78d6e6a3bda1576426f28338bd8bd69d41a8d149665fa4d9163a0c6e90cf3098bcb5b66f6a4f259248d68e9b53b14a751ac738bf591a75b8fee73867343c12e85be58e4e4c91554e9336ea3465addce9341b5e16c4741855004b711ce6f34f6e2154e9267f1bb117354469937d56015a39cc42953b98b1d06b71fc43c7f00a55ceb7a5de264b2e2e15ed06a872878544b804c47f5bb9c5c431f7b7d)
(br 178
(pk 8 33 0x5b99a4788e137d5550a33c6495d8d50104a74473ca0deb7651d62b22af9356ed1a9422f7b5e7a46ee73455f3497c95126c79e303adb84bdd263739d680243978acba11031bd6f9345eb47b2728ccc91966f2fc92b71fdaf0549f8251ab3a0cd24d13e598f569e37d3345c164051afab76cc4eb5b6c7f5dbd3ae59c0efb56bde0a4ee7f5babe8785422ad1d2834e935aa73176b8a2db24c6ab38399c6b96e75e2e78df4a8f6884031dce709ce6e77e8ffba37a238551ad0f69f344c9099c6afa37677db66216bd0e5a308a95ef5698af78c7496cc2b475ef355d637a8f635b5cc96bc2abf54a87847b400b888c7f3cb9db6ada1edd7bd5a1aacedd1422108abfdafa5e1fc2f0bbea0c9a14625ca89335dbddb67303854da1a4fa2edfaacb283d76156db5442019cc9a6d8f4ecee43a7)
(pk 9 37 0x39d5f2fc476bd07b15e9499ddcad5764155a5f659a3a4d68c75528f4e58956e3508854c6730d370d6ed2adaf6268bc5a01e835d9dce73bc7989cf755f475d919fc3114e8b8088bb9b9cc4773687cc4b5ee8f4ed38c50677319b62da7148463ba4c52c403d27966a731a3c22f111f7b38f299a2e418542da71035b9e56b6bcb347872a345b7b38b228f6bd2666bb3c33cacef445d338849a370cf1a848676e44a2e37324bf4e84ccd55884b36bd266346b6c3b87ce30bb546f0f6eab635388d68ea358e2912d3819cb526213bb9ae5515ba256235e7167b946b475262f1e17b6fbc4a8551ef455555199a3549bed1d15cdf36b6cd36afbd5fa572d1cbebc90670b9e13417a22aa15145de8eae6ad69da0f1bd37a65f6b756b5e770d78ba9c1b4e84da917aa37d8a4e6fbca1107f177ea9c0a71806151ac426f089c7b4c91f5af671c63672b1d4f1e0864d39aad2a1d84d3a3762a6def5ba0d5fadeebb2e5073447aa5490ac09635a92c83619cbd8e2711a3a71f9cde11125c3645b67749804d334a655f03bdc9a64add06f48f8f4b30a87d4699e4d57c6a2f013c214664a67196b7af762adc0ead967ae736da6c247f2be716ebde59638dc4e250b4bcbe52ab7e211fcd72695f2690a412fce32cbd16fd2a9da358a07638945259d3a75887be9c02db04e3c78e6b71a934e76b98a3452009ce2100a35b78f4bbea0c22d4a4c7f3b857b55bb3))))
(br 196
(br 111
(br 158
(pk 8 30 0x6abd6cbbd27faea9ed1e86854cd0748a4ded53155e9585486db49eb8b671a3c93478bbb266dec7c9720dd232d028a44a11add32d5317346a8e97e1f9feda83d74ef1965c99a4d7e46fa6cd22511addf916dea2e79d5c2f36bd4521734bb2dfa6c2a7338c5b47a3a1a45ee757dba0949eb9d938d9e4312e690abd155c9ca0cc43f4c8b934f3189c68f11b469b0fc9b1d254ce138b1cd06596e91e2323de8a5534465b3c47418b6595b99a2e9d06c571f0b6daab7dbd2599a5b6622d17b1a14f5479ccf55d4e2479a9e125add57172689a232f046cf2587eabbb2afa4d1e7197e4d3492b34a3c5c6b0a9a88edfb92835d)
(br 170
(pk 8 42 0x3b9f0b66d4a0d659b49f9ca692ca1565a0c676f91bd789e2372f9472fb2e49c966d54abb21137ce338b1cb2732488d233868b15e4d21abe7c2ba5f66f52e95638ddef35764429d6fce236fdedd1a8debb26f9c43e5f25caac4621638473e9cc4bdaf5b84f435ce8f07d5f09e8e4f8496384923e5555578451525ca1a66894ba6cae937c99add1d3ccde1123ce6ba21508a4cd2236e9aa74f28305bcf2fc2785446afadd7b3cc6b1bd0a3207a55575d49a9d39844f24e4b911c55506251bad68f499650d27e4784f008fb758bcb49e04b97f16153412cae9792f2d33add5a3d2ea55bf3652b6eaae69ab70f3cc6a11f117)
(br 168
(pk 7 37 0xd3ea2ea702916cefea37f7855aa4356a4f13e2b82bae0db96f2551bec226f7a556933cc6a53bde353109e0d96693d9a3cda8e5b6133fc6d9b5b3f56b85cf08af469fefb4ed5cf54785c52eca0cda7f8adf7bc40aba4751e83334d3d935ba599a5061189bc8cc9fe785af764d7389897f9e1fbd133daa9354e774190dbbef176d854962c17e70368972299d5a019729584bd5b7ef5d)
(br 163
(pk 9 40 0x14f34c9af0a9cc466a9d05a2919c2aa557cbf4c88f3d33a41196b7132155979e8d6b8b52b56d1d089c93cd4a35179256b55c3538c22d446587de58eab58b6695ba34f22f55d35be5bf4e99e3508a9491499b3f2fdd1d2ab594cff4e934510d04562daf468cb73547ca21cacbe549b5ea52ec185aa57351a3763974f21f14d68b749928ab894b93cc6b5d25d528f5ceb5a4c03168e4928d15546e8e4b089a45fea132cf47557b2d2b28a392664908adc05b01f2bf21f8b00f4ef546285d1c6b0893f24ab671b22934adcec72eacb1b8ce833cb763c39b747a9d49ded5a8f10fe56ad5cde4d2e9c3cf65c3770dcb4a830f587919a9538b4bf41f9e6f2721f55c8615341103269a5268e5e8925d937cf341b7e1f8d62fc43b8b6837e147b196371488eb5cc95094d5aba9334997e41c3d9c9a269a755f00f3c2bad2fae8aa90a88d4a115b838e65977e49cb75e295acb27e590a90dd0b39776bd6e7be4d5ad7259286e8970a9be9b2fce6ce45e53b2e2ce4886d7a57ef3414cead3656e53a0d97498b666abe01b55174a11cf2d64c94807ba38a108aea4b1ba77bc49f8cd546ba9392fcb94ac28cd0844b2731babe4fcb69d49adfd41f1bb3cee99d4ed1ab6d5379354a7a82506cf0100f089335bc7b1)
(pk 9 34 0x358b70deaab7bcb26d1555ac42494ac6ee77a557469a40ce5a6d55bdedb0dbb6697bdb32546a140995845882ac767a3d9f092283671a3934b54e68326a7b004da19c87b169f4ef73a54f25a5d4f29d6af88714f612bda1774cd0fcafb74d4051ba0c2a09b5536bdc7516df2e85ce38736bdbd169f39aa36d84ccd45a395f33cdce114e855f57d8a6946d38fdeab18bdecf18b3c478e8e4c96a9a4e64d419664a49137ca6d02a95ce2353cd97596d7788f3118f9e11a3b141b9eae4593ac73692b40d5b22ecb69f1b88473119344d368dc6bb6df9dd3a12f888794be9c6784c222357e9deb546fb6bdf92fc27925a311d3a9b4684acff53414ceb595f6285418a54a7fa582562f794de2150287c6b1ead0232690def19edb8e97d1c972133fc6ef50aacba70910a3daf24ab50a1155d06bab7)))))
(pk 7 39 0x1744a5f8b54a4b0885fb621334ff39abe34686974968e422897993425fb1cd0403d9c9f088e68becdf76526275b9cd3a0157c239e8828eaae0444a09348b8a8cfe1a2c5a6a8531dea15348b50aabb6df71e4c8b60c148069316f74d24322f5cd11ad5612a5bec26abb228557c3e7c2217651d16a1b67132dd1a9a6ce8e8144e3aaaedb08becee2d63))
(br 75
(pk 0 0 0x0)
(br 181
(br 66
(pk 8 33 0x12f5086894ba937a97201a569bc77d21a943b10966c52c87e4916b5c4e6f568b956978ffb37d9ea0915ebd8152a1fa64d1764b334c750faacc68f1199b5be488eae6bd4d312e29f8b3c2ec9e6f4ae89640a1551e1f8b5ae85024bf3d5b36601e79b4f922aa42fa140bb990deaad8157b3e8b5c63f9b5da461d81cd42d319fa29171ad0e4424b65c921d9b4542f46a3c0210f1c7eb25b32f00d56cb31fce6fa2d249b42a1dedba1)
(pk 9 37 0x3f49686809788554b1afa3ad765290d2aaf8c6e19168f38fe9dce6a553bea77a0c0e111675f9fe95acb466d1adc86af9240a412861fbb51ffa5eace3f9fed1a1e249feb2ccf59d8c3bcef16fa1148e396621bd4b44e1489955dfe49b3811371d4ee694a9a8b435048473cad7e11f21469045082083694659aaea74aa33008953d87d4a3f9cc8d148463e8e403468e4b4820da5184f1d2a54cbcb169a47f1537a4d3a596f512916ff7e106d20b72112fd279e568de3cee8322c2b21b3c2a878779cecefa3e9a5eaf741b7e991fcee9d03b1fc50d171a48b21be84d1ad3e6f1684f3b9bf0fc5ae189cdaabb3be35da9c3e071daafa1ffa835ffa55038444a01e3774169f5dad65cb721d8fe15a9d8a1f7892cdf925572e52bb2d225e05729bea55f6ad6b82ed7834b3529bd6f4c976a16aeaf89d9e7abb5f6aba645a8338c2aa75e93b48b3484c5755e85b387e6cbefe95a59f5d6f5198b6695d43e5337c19bc47f0ec0295e90d5a95bed9d4e8680ccd0edee12cc87d33bc95d9473494c1bafb1e256b9cff5da6a1756ea0db3be8d40217cd26f0f94c92698771667d28fef1c72cd8a14c3efaad4796ecc0b75ce3398671d2f74d87c1f3b8ba675bd37aec226484cbd6bc5b29a9dda85ab85d4cd55d54b53aed030669ec4bade89d6b5d9cc7f09bd29bb396653027faab5e93b8065c8b928522da57f82ff1c0afa734ea4cda4ccd26f32492ed066bb13add068cdae59bc50f3b92cd72d1fc2545abed4855475ae014f63fa1e730a5afda1bc797b1184ad716805a9f54ef2492c7f769bc237ac7a74df41be9dd262f65e5cf3))
(pk 8 36 0x1fe594e8dd1afb499bcf1804d08849aee4a7a936aef45da3f92ece0356355d220d8b5c42283d976b94d1b768298b2f5af41e625c8675158efca36e56ba56116c7943e931c47f59dc67850d06ddb5707e4370d0f2f51615b3e95b97f8ba142679b6c5e16c3763a2c12e1936cef8d3bd6b39adc5206c522e834987c71b22850f98dda8f4f669a341b0c6df38f66c0f4beef4f1bcb2f492879b29d11d2a832582e52d184db7ef10b74daf15d)))))))))))
(br 196
(br 158
(br 114
(br 192
(pk 7 26 0x43dba9936a0cdebbdd3074d77750f245566f0fd3201b3f8e37635151b475f90523737b1a7028d49a499bc29e712e7f8f577aa94ea343eaeb4bf2b5b7293cf32cd97368c84cb8df4e6651488dba1f10bf33cdf967db37acde6d5d94e6f1a8a4e6214c995df6eaed9f7af9d4509e5e02cdeef4515ba4cb55da7556c77ad77a0dbae22331b3e1f7e52c7d15)
(br 117
(pk 7 24 0x112bf6a84cf2b743c9a9d0b55792ce3472bab72950b9747cc8d6a92c5e2ffec473cb463d1943d6efc8142d51925917ad323cb550d5d43f5596e8f44aadc30587d1665437dc7cdb906de5bf21553815cd16f4cf3)
(br 187
(pk 9 38 0x31e345d9275dce2dbfe682bade2830f317d911ab199287b3e1fb9a256cc319785d067fadc2615416350bdf5569552b478dce982df6813289f6b8dc3f3ccd3129f4f58f55b0356b6e259fef85263191f20139cfa196ba34895dee9bc913ebb43d9f7352b0fcc432c6ba402cb9091a448bce6abef804160babea45de97f160b7fbd11f2db5dbd5cd34d6e1f969c7743651a467344aeb2d46e3536a655600d1bae32c8dbbc2a44906d74c9e54e955a7d91245b627ce635046c55aaa44fb22437960512ef4a9700c5787ef5a65d1cd12a12c8d62d758f42afa0b5d9a65a224527fb66239e69cc926619de26d568ae635bb9cc4030de645a322ac46f77fed18f5de9e62bcb2e1a3c0a815b8551a7305b9a5a4cc339a623a653bd3869eeab0c87d237b9be5fa74863755d38058ebbce20b418f56ff947474c26ab38a0d94297d7e40a2d9346e19788974ac2a354c92b4985fc581506bac7cb3968dcd1a91683937a28eeb9337e5975de8d35cdc37197889734dea5a122d52d5cd7da3a1f9c97d4caad8e8d211d3789e6ffcb916c99bf24d55ab4262382f74e6712f0bd145dea7098f42fbaba87e868942adb6baac5a990e62340add065ad54ea349a35b1c2a257da64c6fa04c17cbf08a46f245087e5385a3465efb9dcd319c776259f4b)
(br 159
(pk 7 28 0x112994dbe346a1ec65bf32d5759f24b22655527984f6cda37e4422d7385cc6a29b6d70b828ee84c6a897d7a5a3169cdb97a8147d1687e6cbd266b46a774d2b02f3b9abb19f4b3968b328d4f33287b68ab4c9befa0dbf3282b5bbd34daabab3e69469cc6a3e9946bf393f514814b7a2133eeeaacd11ad0f23c7)
(pk 9 36 0x102cbba710ca2da45eb4cb18974825442fb2ef13681ff3a5a9c5a0b7e4ff0b935f99a2050a8d635475363711ee776416f13451d38aaf1db6cfbd439e3c4ad6fc81426a7258b4894d2a2738ba6c2a47a04dc6a2791a9c40346bea3dde92591348af1eb5d7793576cf82acf8aef5975cf06d5266239ea8f46bdc9a695db9c5c26613cd2bb7390c8de9344e2377ac7d357e5b6cfe3c5c99e6e689134c16dd05dcde2010aa0577d5487e00c0ad70a31acf309ea2a3daa84c4ce3a9e1a2852b266b7559a492e6be9c926b3e40aad750296a137ab6c2ae68cd47a6427be8d6aa5af12fc8236aa9d3f67c2ae6a0d327d52eefa1aa28b6695bb3f2d52c937a84c5b52e4fcb2b72fcd2ab20d2a43398dcfa934c87e6b9b55600c4a3c3bcab93398dfdf1c509e6e6f3928d446a897d399c5ee4d364e4aaf4adf91098dcd3484d7792d9f11d6e8d190376b858f516436d9752625df970c026968d33ea007aee74eb9a7fc473e9c7d30ffd77387e8b3e8dde77c68dc081c836688971adf9231a9ce5faac1b1ab6c49bf3cf1ed51bc4a6c0aad538af26835d1e63bb1a71a5f6cd54a6df95154b997a64b1ad578d4570287eab269fe3709a234b48264bf33459f8d679b465aaadea86c4dde0ca96d78956a1a01974d2d1873a972fd75bc4279515a39f0a1c81cae8b662d8f5aa52fa8926697cf3319ba3d6e3215fb)))))
(br 82
(br 76
(pk 9 49 0x6384f9315e61a3aa5da96fcbf468f42a6956bebbd4cbd15555ad549a672cb50c8f25ead9344fa1c92fb718312117a9c6d17cda417fe697d6063d235764d16cb2137bc49ce5a20627cd3266196fd0fba1f867aea619654b8f486231d6a8de596b1c520188e9d0a814dac8906ffc6e3d06db30a903c52c0db6c711c7dc35c20b4699e8d41c987e4d7dbe9515ad0ebb34a411a494d3266d54448063e6d0586730d5acba976fc2af50fd3a9b7d9f7329056b34c999a57609e70ca9e1a31df73231b1cda8f4f631c7c6e0536a245e4d65deafb46be8eb5af75aabbd6d8f2321798effd062f7b33196b4fb3952e157e5a317bead6ec865d1ddeb6cc3e75393334d1d05b2aef29fa63de25d3538060559619225ae173112e8d97e49348aef54cb557480788e2f67ae13cc461e50679bbe3d34b564ca7892fc68eb8457a351e99317d0cee854866182f7d099415ac5b7b8ea8d1e926328f6daed77ba6c7448fae9abe1331b7e3d5de8943895deb1c33bb755d)
(br 84
(pk 8 32 0x5ac0da365d0f515f9434ff5de049325f8eabbda309aea489a5ce17e78f4b44bad6d55f911c4a5d0bb1c546d44f2e767f7ae62757df646f582f8544a0de25f87cad85f26b557da27be7fa3656ce2cf2fd75457e4c726526211be9b0c98a36245ac6dfa363739e141264b46435121f4798a6492ff488778f5f4d3439ae731f5eac724b6aef2fd709c42f249aea5cf28d7aa744e993dc4fdeaeb066bb4d97fdf482cacbaa964491275f65d24a0e14b2c9413d3)
(pk 9 35 0x3d2e365c5e1f1285c86d718c34d04c94ce79b22654490d31a9c9a3705ae70cc34c5069b5145e4363a16644b85c0e69a97bd9fecf8e30d2ba32f8d338257b5460755e6302b5c39a6b0cf30618c9351a170f8f4d2c721995ae16095ec5e114b567e79815f55a9904bb3f2d5f57785d33805f69534dee3a426072e8dd0e2fcf0ddbf1d4339fe72c92f749b030b8f9be33245e99db904a3967cd20cc573fe69b5c7e6a5381c79bbd0f912b9266aa5a7df90496a6a9b21bd37a88e07dcf0d0ead70fb1dea296e40293c2e1ded3e3a4f319628b6c5e5a8f5f533a55065d04bdc86f4c6d638f4c6488e1152d3ef734cdef5aef02cd8df3eea17b0bd4e190295e4d0f8322ac6f546c12435ae890fbfc18d88bc65a36869fe83a78514bead66fb3ebbc25c0ecf4ef5ac65824477b934ff0ab0367daabbe6d761c6c685218b664b50fc63a4e254ef5d1a1df604deb67b565f16a1a3a87389bd6fa8553a1b5b0a3bf0ef65d77aa91aafa3887c266d1d5aad711e7ad6876fc2b750b33d4edf9e5aed531d5a01a3c4711a9d77b8cb910765b7efb850484f6454529e1bd38789c77c428946bbd5de6181d3bd1b43aec1559341a1c7abb1ab1c5e796fcc34aa0726aef5d066fcaf61931dd443934325a62431068d31188dd1a0165df6ad17b034e85f7b482dca0dab65a8a6d24a3e9df51b3fd8ed1a64f5638bcc35d868dce5e5a90d7791596c7995de8377a875d05a6365f4e14135f)))
(br 178
(br 76
(pk 6 25 0x1ab8e9d2ea3ff17638a5bbeb29f4f68dabedb44a565c9942a2f7d3ca1c127ec3fe4e7465c9be59b9abb2ca3649c74cacb368553c97e25dd1f42e2f67a65c615e993591)
(pk 9 43 0x4c85f863587d9509410485d9e64b8f465ca3a2ba36d73990dcd05d2abb37da8a975de62669a45d5c76e67c6bbd29f7358e17c292c54a334f6db1b86512fbffc2d91329e4f31a5751c639d12193498a9dc6f8d3da4f26a4cb9369e6bab92ad8d60cdf4260658e3abec8613365c6ba85a1d7635c5f579c666b220cc26db4386f71c4b0dcd06a8dc7a5b3480c647d61a657628a359e87851339165354196e7343a14262f44b9c32996dbd5bf4eaac3f11cca4941bbd05838935dec71796a5ca646cbd68773855a88ae5f8a2bbd764346b46e99b6156e7b9f45e8569f1f2633659141dd7860cc6e4904d7de208dc90540cb10bb1d26ab14a7b449cbe1881ad654576fcc9a2b9a6b755e873657784d5b1ad5f735aa01d0a3d6a8ea037ad120153afa4d57d9eab1d4da178547aab8543b1f87754be16cfd51a0c3f4c9ae17218e499a7dc2a6419d6d51a27a6796461e6383a9e6bbcccca63128331d25ed76db221faad33a1e238aeef5a37a84cd2afa7506bbcf2fb0513490cbc2e9d68c650e12bec6eb2cda275d45e076b98cb30cb1cb5329a089756f53888e8309c48d203fadb56358e8912865ee2b9be69234ce8f43a0d567957ce2d1ade64353982486a8d0f11d9ef5814bf389cd195b8ae4d348bf24b22b2c96ccc6e2ead05db4b2c96ffc2faaf33492c77d886798d464d271546baadd9131d949aab2906d0b66994178d4ce8e551934bf3892e251e6a9b512090c9a4e3327941be9deb3342a4f2e5d08aa966f57a4470fcda175d47bd7cd337dea7fd75539f42e2f3243f7893968cca6d73f0c19a1e5f9c44bd3dd))
(br 170
(pk 9 56 0x20dffacb15a951ef4d1d6cd8e373e8bcde26e68149617bd865360d5177b8b4321f9e6f6e335d8f0d3a63e27d20a97990b4321721aef4d9ccd37baed8f6ea8c99e18b74484d4e79244c4d363aea4d1d46e1f58e23868fa778331d6cfdb66516a6c2d04d8fd37349a191d46fee2f274f2e1b9ce786a77be3099e1364511692666f6906048687ce5e790d5a85f071e9f0c6e831187d1d2d5cd56cf3cfbed75a5f1579c4e367e668f5bf4083300a35e2db479be152fc3f1d506255adcd39627c6f194aecb6666c8779a0a6749e5963aef0fa1a34aac5a21aba9c62549b3363beb7855796333719798e930fc19b287e1bc92d42faa3269a67967bee1e2757c2cabee2878688f9be151bb3f6e4e6cfa3cf3bd89c9a8ebbe9924c28d215689d7c70c85c6fa74328d1e9e6645a4d5de46df8551eb4cabe432fc2aa1faa2b9a556a7168eb6e426dfbbe86b9d8efa8538a1c1f0bc4ebbd7b6442692cfd3396a93cd225552f15d52a3d2fc5ae738b3c2f9b91aeb7bbd4e7d1685c5eef5b95c9a080574b6cd336b9c1f71364bfe183343c43d3dd2be2647a2ecf4343ee1abe8516884262f3c237afcd75a544ecf93586f10aad498b1c2f57c8d5b1b9243d41acb44b3e490c8b45e9979833ff9cc179cd7787c9150f57d6ee723dd072642e4d0b45e1f435748d627ccadfa154e2de16bef11bd4be4b61b5262c71b9751bdc695af63769f77d3bd5b67ed45b61f8d6fb3287d0d11b328915dce731e9b25f9c5bf6daacd22ddd1c43f4e852645e654bebaa14e35f7e6497d3c94ead6b9f45e7905e01f0c2f49c6ba38056b13a9cf2b71d2d717559b269429946fab692db386d373b22461535)
(br 176
(pk 0 0 0x0)
(br 238
(pk 0 0 0x0)
(br 260
(pk 0 0 0x0)
(br 186
(br 50
(pk 8 35 0x17b0393955e3cbb2e1a0c126f4cb3df49134df6cfb46e98467d08af4b7e17223a742e3768d6ee77d91824093ed1a295b858f97fe115b666a67546d1be894d3aef14284c905566967a0c2e62fb546491ab6c1b5d2599a68f5d894d93417926d3fda3a7438a70c9b87da306cb35d2db34d1e2536624e25a8ba8487c8d2fcdf34adc511ea972cc0206c2f1eefb6cb72d1247d0fae0509bc5b93ec3f12ef54e8512f4f75f98547d179a50e714753acf865f985afb68c2a49128b2f751e61b9e64b554669a1d7637cc34cb40ca7d3d9b2b5a977db6d1e699076efcdff83671e985e997a40343b4ebbc447bfe6d59662df8b48d1e8b5cf328ebf3364e2cf83334e2426a781)
(pk 9 39 0x165ce85fd3474d2d0340d0c8d4352b22da7496adbc46b40d46c2aa5556691197bea3cbf6d9a10a98862958942781c32696a112e93148a911a64bd0e5ff3adc7a2245e4a935b8a271a1e5f964e2f4a9ce60b0bcc300a3dce6229498a22da0df50e1cb388f59acf8b6e74cf4c322e7f862afa3c505e951565a3643396590bbf3e99fe47beeb8e70b8bf74e357cfa53e1465aa1ca1d1aa2a580b3e8d402816d92c4e3934b928a17b559ea73352a8554ad6eba52fb9aaf8641b6db22d7dd7fe5a8b5519b20105e2d92d027fdce8796b1db6250b82509e1542a239feada56737dd1453964cd13e168dabe2525b6cb332457dd43d8f12a8cb57d38b3e833edee23b1ce739c4adc7a5a98683546db0a9c59fab4385e89224b262329549f89f06de229638ae715da0d0eab16b9df6156d805f988f32112e59ff21d15baf173adc02396c5ffb6ce3d31ac7c356aaacd91e9320b1ab508d69356cd7ab4aadb365c91f293cff03b3cd17349a1f1f6bdadc2d36ab67c3c4e97dbc1333ad3ce6d5baed262dad68f1c57b1aa3523dd03daa30ef5ad2aa675c25ab220cc917fe68855762567dcd68d0f5d4bf4e88e810168722568cbf11e8a297ad1e4cf3a0d3afa39d26c4029d4194fbed328f11d760cda7dde9b268b6c2bd321edefcf5c6b789cc2415f3eae4e25ed1956c4f7832cc6d37c3aa305b20f4dbb4e3d00a3de985))
(pk 8 41 0x31ce6e70e712e769f1f2955debd55ad996b75266a8d9f9352b3345b0488938addf6bbcc31eb542c6ae318aedcefb07dce61d5aa308acfd5a830fd325db465f9aaab00f1d21fbff1c29041b68d548551ebd4c56b7885c4e834ca4e24b2785756fd6ee6ee8f967c8973c09c61877b691c6dd712d4990b8fb01b522d9c669e72cc9bad1ad12c0c9a151e986055394ed714b6c517e63e837d17ee74eaac3f43b3dbd2cab4c8d59f8552d40e6f0d51f1288235b6c9143c2a9b310a709f5479bd26cfc9a5a986fcb552e4b36d9a506d516c6afb0d)))))))))
(br 186
(br 152
(br 161
(pk 9 29 0x13a288d4e65e5972804905ce0700ad68f09e4d4e9cc9d349f5646b0293c8fa6df4a2b15bc6ab7269ce295fcd90f9bc86773e9514417471b934d79c6dd5973a8f3fc297999622ef713edb13bce1702b526188d4a151e934533b84ce65f9e6290a9e42e61add1e1b8b679a3d8bea1db64eb556e5a90c0ebfbff6451b13a7b43a3a7957ce2739a502d3e72446d190d5f62bf0bdcc3dd3ce647d26a1cf238b54f237aa8c2adb49edf89d8a4d098bdef995c2a5764d42f3e82e773928cc528f6ab4aeb13b14b35ba1c6e796dacb6f1ad751a3545e7157dbb4546887fbcf352b86529ffa34a37a51d2d527b9c0711b9d8a817b9fea5155f842aaf8d732aaa5d0f2fa4d2078d6530bb3ee547bdc2a237397f03b5e01ee549eec94def0b88dce3585665e92ea958a6a3ea7532f7438a40a4d316a40e87acb1ba04c92a12ebd27f89d1b62b9a154bee76fd7)
(br 93
(pk 0 0 0x0)
(br 198
(pk 0 0 0x0)
(br 163
(br 102
(pk 7 29 0x514c935ef46a3dca2523532028f601f779c6b6bddf7648f5d9a5ca2509743935a94c80a670cf73776b9797669e71adaf61854cf2fc0e46b37b52c76a9e416f7a54524e5e21f46b5dced78d59b3cabee50f9bd88c63c2d72b5ef7b9855d97d62862733baec75f59a49a946ba20da9767c27bddae996a89d1a4947b14f246a5)
(br 111
(pk 8 32 0x26755ce93168a546b52b5fbd7b5b88eafa6b7cba1325eb63a746e152fc16230ddf782c9bc349a39475df5fc46f25e8a4f78a04595d5ac6eb2d4ae76d20c7c1690dd0b03c198f903973a976a2b5bb93f472ba565bc55b5ec468ea34df4a8cb1bb95cc2d2e9c6733b9bdca32d65c78d6739fe16b9d26150108a9dd781d7debda95066fabeb70af0c5b27e5f22a43ef11af0b4ad4aafa751b7f9afef8547dee9a7416ba97e4fdff1339ed505eb9746e4721f93254f8402685d95b9b427b5da062a59c8546eadaf7ce7981605e7b7ed488e434e81f0b4ca1ebdf3abe3749b392ed9613f4c9e6b2f5ea5058dc471eb5b1)
(pk 9 38 0x23c8c0f60b6389d0e0c45a05439b53a8ff7c3d9f7a28e47cdf9a36f15d2ec93507bbeb2d1d3cb9d024d9be054686756d0e6d479e4794d9887cf3269b4ee23bd24313fbcf851cbbfba67d7c25eddee7389de225728a8bbaec134974eb9dddb401739a5aa5956e3deea539d1faf1ac3ec30ab143b86736814b53ca05af7a6fe6919ec79c92358f4b9ca6eca073cf2a556cd28d96a34bfb555b4693a3d1d2399087fbf3d4aefa35ee5ab1d1e4d0aa81738e2cfaf6b77381daf5d6784a846b1d25cb227fb7e97d4bb9ac30a8bd65b15bc3d686e7629e6a29660547cc84363a3f740a239e76e0b1697f70ceebab9a9b1dcf2bb16c338970aa1f2ca6cc5df6fdaf186489ff2d4161f00d969d546dc814da2d24ee8c4f302c509c9df74a6c7e7cf0a8d60ee15774d25311dcbc35ed9cb72594720720538c4a6a932770aa537389cb52fce2df8173c0e5ff9c6150701c2a7a9d3140f8e35c1867a758a3f86d1a39546ef88e7956c92c55ed064636a1c0a8f4ca0c6b40b3ed1c3c2f8de9838e7a6c2a90f74e31c2297addf066347345a9248d6ecb142ae573)))
(pk 7 42 0x5a3174d56468eb726f6397576af8d402ca8a95023a4ee952d016fc19ba100f6f9325ffb14229744777da97a576f5a74b26f13b0c9f894dd0588c4ac8b7c9928eb391ad709b24fcd129975339514ebff06ca0bb2d4a1c93946de9729bd7b40b1df6afa950f2c8dd1afae7)))))
(br 161
(br 110
(pk 7 35 0xafb740336810f8717fef781dba6310cdbf08f9bc5b347470966a56bce8970ea2a3c2a1705d716e8de6cc37bcd4071bb7adc0d42e23af6e264a54172700d1f310bf30a9e111bdddea740e0864fefdd472f16ccf23acd8dd4a79a3c3ed77349b02bdcc977ac8a3dbafc266a3a798199)
(br 187
(pk 8 32 0x26234edf2a8c3bcda27d6ef71ade97385cd251492bf9c6c0d51a56b70384dce359b43bcd1734b2f4a35c423bf35f3792df240f334fa6894de2959253afb03adc263e171a3954664bb2697be363ebedb36d92402777b84dceb7118dd26690a88502349f7755f0790100cdfae171b88d4e6a64aea7309e398dc7a87a6447207becf08de8d6ffcc96dbd2e689f4ea1ceea709afe07108893512c67fb5e0b)
(br 117
(pk 8 28 0x514a534a7496b7276649d7d268b885b37d89de53bacb2e5cd6451e05815eea543d8181d75950a5f3fda5b3d70ba8dfa42442b0ab2c2faa94613e878fb26bad68e8e94f8cb2727f84f9d3b9ef5ca3db362db1c62d51496df21144b99a871490c0f1238af60752a1ecfbf0978d749a37ca38c2924c8ae575bff6ccff8d14f0252a057b6cc26288ea8d6da740f3683de22d4798669a6431dec5559664bc8cffda649c0ce8d5924a551b3fc5b52eb2c4ba8ad9b6c0a073685cc367d128f35cd30081d0ed782db33b8a4ff2e84f596174aea94f8bcd466806bf8a2a292c4f8854e44c784f3d3cebe671925aedb266f743a344eb75462f1034afb2452a715ec0ebfa1c0b25afe0534cbfb51071b8ae8740cdbf084f08b3a059a6bd9f56e52af736fc2fb3ec6e6a817911)
(pk 9 52 0x3192dc329a054a2d008a47b361544637502a500cdb666347fd8541894aea75bab709a8ad7b513892ca2b94d205b14a35555b95108b36719e4f85b33998cfb5145ae19a57b119e4e2dd057a1ea5546dfa04e67911b9d74d2df25f213c866d7296aa28bafb11d3b6663268b66df84bcc37d0bcbfb13244b8456ccb36daf67198d4543adcf26a269f794f8cb1e5ef324d08cb3fdd92e57f5b8551ed997ee716cb54ad4bcb3506eb2d0f38abe23a6dc349b46db08a155d7e12452cd519a115281ad7a54ff7fe32d4b8972450e51e13c4fbd2590981c4ebf98cdaf7738a51e9c5ba0756dee81098baffcc64b9b5465e5f9667f8045dfb7e13433a73bec2e5a35d6baf6535140e81259b9513fd1ebf9dd8adc2d5161c4429b16ba8a0198d0e0d75cba3741e3d38c035ba1d5f6e9d933edd13a6c268f738cb4aa1cba3857def13454aaaa71a1fed25e5b66070af72acb3ccc52b1388d1ec7a876d972af90262fb3eacb6065452aafbcbd2878057d316a11d637a649c683da311bbd11d4a52c3d026889ca8a1c0e435d04f3ab59e681764c3168dc425352bdde5b5111f9db32f36cc84967d8c2aa36784d9606ba2157fe95545196a55fc16879667fa4d4e6225ce65fb522d99a8f099c653596f4b9c57c2ad1b3ee7d74e8554d8b661adc268f38de9e578b671a16c0112d0e53aa71396cb93997a1c460716a34c67fc48a55fdcf325f29512e15439a65ca0f3fdff80416a29754edd0b46f269551a8917))))
(br 159
(br 178
(pk 5 16 0x6e735db9cb2c03379c62d9cc8da59a50a5442ab9d0e3d66af1148051b896277)
(br 155
(pk 5 19 0x3ed366d63d3ad6efa747a991284f1b90d1233e353196a254e4936a598b9d1d)
(br 179
(pk 8 29 0x52212190e556d7a5452358cb46b3e07058365ca568796b66dfb1d76c0cdee98274eb687dbf52e6f3ba4cd29933c163513aea1f0395289711c5785193f6a5198dd8a138d5d308acb14bbeeeb5bd225c98e776692333c1b0093f466f12e57b5282d1b395af05822d78dc16a54ccd93f596d034ce5b6a5bf11d6b3950f596ee16acb9326cde9d6eb4be8b84e232566912a41325579be81d712e7300cda1b4e623174b5db1db32e79c2689)
(pk 9 43 0x17b08c0a959f038d565b866943d5f3a67d6bd5f0fa6c6a69468bbd2890995f1a9a4f09a223844a66ca352aa1e377a40446a697701468dd0e465bd664b396a53af70fbd22e137d89601a566f7a4e33bb5db6291b90c92070b65afba729e2535be5cd2c868ccdcf4e8e96bce37bc27ba6f4a2402288b6250cdcf11836f152a5533992d7b394757544895f5ee2e856db68463752bde05512b964952beaeb474963e9abc920798643d4af78e5a6d4afaec924279dcc37bb3e039a8ba147ac546b98cfb8af635259861139806884de491bbde4e05546a14f852b62922903d748f9aacd2f4bf09a235bff03b868785f5c17348fb1c9f897109c61357d3689375367772b7e3726c440f6c0d554708d65a9bc5b06e46e1c3c26f25ee0721a248d16cd491444bd68e82d7d767bd0f409dc5b29f364d1789c6253785d761fcf7da6b7c965cd388119f5be339dca08dc4a40f4a92d0a6187d1f0d446a7268363708ddb508e8a545a8d1700a256b1eb98d996cd2071b88ccf43c5a16a4daf6a59f56d3a1f77d0f4ac02f7a64d15d27c23aa256b7a50213c8de26f35edd3cd26eca9c6e95408734dbfe879c5e5a8512d4abefaf7176db68af8447567de2694b33519bed761eb6d728051b9eab56df601b5cd311a65b6693bf4db31cc2e2db0cde4ec6033b9be98699449a51a1a7a6356792c862308a34e64fce0b))))
(br 153
(pk 8 39 0x5fdceda73a0d7b1ea8adc92457be355eef836590aa94e6f1089f502bb34a6c462e93cee7fdaeb2d1207c5d8b7edb4289a2f765b86f7a1636db4759f3cb5dd30ce9b2c8d7986237a404511acb22aa5fb9de28d1ba24596022881492f4a3d12e99dd27b3e61b7847ee9b17e56ccb905c9a8534bff6ea6d1a871b81183348dae7870a378bbebb0b9cc6f26d9a246d47a1ee9a4dee11264e5bd2691e8e115e1127e4946855cf0e8913e21c55026e216d9dc172dcc3ce39e618eb5acd96d8e1248dd12fa18b561e111aafe074d6f63)
(br 198
(pk 0 0 0x0)
(br 163
(br 110
(pk 7 34 0x23cc6e58153acb67f3dbda06284199a235950bff03b7575ab6af89d1238b74d4e657dba9b0b6bdb94bab2d1ef74680e8d5968f3cf75911ad1d99398f3353448c0f6316aba15d22a41b334d34acc92ca9d8e1f46c9c9cb46a8a8f1ad123573f3e730aa2710d1aba9ccf2bdbcc46baddeb75917ffd3)
(br 117
(pk 8 33 0x12c4d4a9e5360c726e747e7a651aef9c60d84f5144b0f1ac97ef4720ad2a0f4742a8d7aea8ae512c0acb1ce8fcf26a3943dad664ab68d96a014ca97139be3a9ab9a4eb1c4e28ad7bff4db8b468782f3fa6f144a4f1ef320581ce53cb3e81f7bf3324d1644d325acb49ef17b8eb9e6bd287fee35fd8c02e737d7b67c1605356fd75950a9744a5f618f352a9c3543d355b44b9d1e61b1d3a29c9362c74ca3fde3a125b14785bc4f31229a9a2a5cf46dcd7d0ef92d269ad543dce02b5416812583347e799ea59dbf84bad64fd5b05975ae9d738b931b9d89dd128f1c2377d11)
(pk 9 33 0x2c6ae584397713a1b1681806a3924bc94a8555baea3d348450e439ba4f788b6892fe77186115fc0e4946ccd06db943c33bd332badbe5e4a39266958dc18671bb80a75f56e039351860769e577cb947879a4df47a8781ce6374721556b77cb22ca3c4f12f49338e072dfa1daec60aa9930d1e4367d75bc9207a751b02aea3a96abb6ba6d5f43d9ebfa568749b75a305f4c368a29300a0c5b398dcff46efe692dd7f43b1cc79346a55248557a46ea7399510284cb1dff49855b54e3746be802d24d6359625964e64d1297b7424d29d38059c8ea374aa35851925e2958af03bd229469a79431d3b393fca8a8ad782c026d0fa9726946f48dce6c42cd26357d63a350e5334bff3ff9c31b6a75ce995da364d8921c9cc02288dddc7cba5d9251ef49c6071287c3d3968d619510ab5d4514805ca05c48c65d596937a49a9ec52466ebca94038951a8f3d7288d3d922f4b5da8a9ce68373a24f2016fc4435f76e721b722bd86239cb5ac4e9b16c2573f2a55472dfbd2d7008637392c48dc9143d8e15e465d3951a898f226cb9907dca31b1e3dbe40f67f9725d1489c168769f7)))
(pk 8 36 0xda1f40d5da4d57a36831b4de4961acb739a09396ba350ac884431f78a4da3557c475d5e2e6b9d06dd08b6cbf9cc2a816daead77a59c847a693c85618c321b4a3abad98dac705556c0a49c6bd143d57b6cdfce23a1402d71e8dd789be3d7350f4caad75cf0094ed709e8352e4b2683615248447ace47cc117896649937a46b1b9bcd100d2edbbb6ba4023ed79b50affefe93cd26bb9d3274d32858d39dbd86c6530c3c53792c02db31b9ce731b1db64a8f89)))))))
(br 178
(br 102
(br 171
(pk 8 23 0x1ee17a4cbfb2d104ff2c93f796d755b950ec5095f6c53ec4ac530ecb7e11ad32153e81fd6b5a94de6d9bcc4bf38df69936a2cff3fe2b9a163bd6ab5288cb60598d8e7198f0e5318cc401873fcee13299c65b2ca1bce379fe718da4abe65a8aebb77d6b12ee70988c4e93094de9362b1177b72fcce32562f885d2cbbdf64d49855765ca3356bc5ba620d9dcb2a7434164b052170f1a56c32bbc5b65)
(br 108
(pk 8 36 0x15c4ebb09c474e53e6485f644a677476fe73435b64b1f6d5bfab5ae9aef9fe3702c228dc4663596bb3bb940e290cf2688aec94147b54034c8b67911b96fe5f2d70aa94d35b81fdc915df35e0b315c2904c908a8f5b9e4b73ba9cf2e54798be92c6ede2e126c55aa8dca072cc5102b6de9434da035b85da85e892294fad632d1e2715e137b94c29d6d915b84deed7b2a3a2317f493e98b5cf2779937c6469bb2ad8a57356f9db94ac0272cc6d76d9dc6ca3a713954e058d2f913e6f152dfb5cf217cc97dbf34a8d64e5cd5288dee9c59416ec9269b624b7d0386d9bb94e2493bab55181cb2598a20314dcaca48a64aaf12dc33884c0e3d997bb9c64bc17e6ffb31d324a6826f9ff69f3c934e5856fe8e8a4e6a52584a1514a34e59724b0b1b8bddf87)
(br 98
(pk 0 0 0x0)
(br 101
(pk 7 24 0xc3149f4ee28b9c5700e2ec7096da146e1a8935a6a79b6a96a79c5b14bf806ca2b6c7496a5b6b2c6e6f98b86d73e8e88055669628ae7925a2cbc62c51790c642f2485f335744ff1ea14d2c88dc96cfdee0cd8a8b033e1aa399)
(br 111
(pk 8 32 0x2d56d76ea6574575bedd9392cfd1d6e51b248f56e5c9e507bbe771455f0e6719fee756bc62c16791e9a5f856e669c90a100bde6f9ddaa33c9affeebb23d34abeffc6b27e0b4a932f14a9be7934a18542429b9fd66957dca7962b2cc636bc45b009a4f33cb545227b6d0ab5d8a3c6f264b394ee29e696ee68e931804d938d65b548629607bf0b3937d2a4caddce6989737d89a46ee53bb78bb6cca8505c579e4ca272c5cd21b03db955e21815ef4f669134d27902b5c2557476640b268af4ca2cd2437a55ad76f1911a8eabead0bb1cee7a4934824f265788ca19dd1bd4aa147702b5c4356a6d659dc658f3262d49cd6a2056bcd2196f2f)
(br 121
(pk 8 31 0xaaa71d5ced4b997afe4b434de0a2dabb048bd81b52011d577a3ce33495149e32cc6f2c96771ca099b596718e4948efce48a2bc023bf898c5e796292c6c82d7f0aaa717a2dbf3d9c8b826695b8251adb17a15ae39c1336ab479beec9e4573ccb5596636ba145f9e6a5ae2f53b7c38644689dcd49eef8e9259a465864ee79149aa6378865659a4f28b27ed4bbe32c02dfbb24bf73b24bcf378bb3909ad627d2a856d8e20937a361cca738f5aed53c9350ecf2f99)
(pk 9 36 0x62590024eab3cb751ca7797c8d6d3e0d8a2f7a73b8f5e28eb5dd924a3d765c9ff0534e533280677788aead15b4e4b12b8eda2b9950a01b5f365c9b7765deb84a4b5db11aafac5b4d04ddeb2c2a050574ab6ce337cd90beb2d1ae20500d4beb5bc4b91b775a7dd913e6da3d767dd3b4fbb227d1d39807162846aa580add2b31ca0abef4ab5658147ab7299b45f9b4a6db3cb5e071d66c4fbdde2f2c4c13152ed1af4f3a141f8058e1c6f8ea458ae6f9a63ab6d0a4b4a9349ed8992095bddeb2c0ae689b0fcda6f9354e29466b840af2cb32d4b667b543f028ea6982c871af7876f3546e15139340a87009e5e20dbee6e3d678e94f6abcd902a1d6eba8a6dd4d038ffc246ea6fadbe5658e95ac0e498b0a812f3360f58e3ac5b54df14a544fef3110d2af702988d934dcdcf0aab74723ab78b9aa2bb9c6fe79a2b85bf12ef721adc034f2016067bd1a63d76e47489c1b41ee50a9246e7251d3babe05b3c80612259b479bcee27788b995d99914c2fe92f481c2a279905bdebadd0574a9c266539a2d8ad441562050ef39b0e4313412fb45b49e4990084dca6949a0f6bc863d55d8a625f36d71a4750b90de5924ee8f6d81deead029945ec56ba65bc65df)))))))
(br 192
(pk 0 0 0x0)
(br 109
(pk 8 40 0x382d1d6bcd102a0689d5fd5506a534bde1e302295fcc5f5bf4cb030394a92565bd536071debe79aec7a8300a956b1d223ddda528d1d0587a771b992e711a25368d78aae0b52e1f9a2699313c59b21cb1a9a62635965c92daf219a2b58a416e7348451d245b6aedd355d12de23cd1bf88d5741807ee23536449a48d74a3a5941e6cc09a623b9a1f90cd17b81ce637c53dd12c509619c4e2327295b9d8be2c8a3d07bdc42492996dbe4861ddca288ea9921a3da1a49369a26529abee85555f44e2b81c26d232ab00967bbb0884efeb2f5201029cb0bb9ce9c6a77a6ddf7a85b46b557ac497f4b352896aa3241a995f43d6ed30e21be2f54394cc5f58deb728ea5f21aecd11e88105beb150ed25fe0c6973993cd558460e4957c4e79acb09)
(br 200
(br 95
(pk 9 36 0xeb8f0d3baef6a9c9259aa13728bce315c96db21a5586649242283d6fee72c806d4c5c345f32736fcca6a8bc86b73641286b526d7b8f41998c5734ce6df855546cfcb5249e6c541812ef4bd50e2f81618e8807b0346c3f55a0cf2e68ae37204ee2bb9d5793921aadee6cb3f7fef48ddea724c77f3fc749949733ba68a1e0c3f5149dca6c75399a126f26aaf6d806314d9a6dd2f344ca0f337992b2c16437fe32c5e534e9880781cab47493f09bd22b8af7ab1e05a8aff751338e531eb369947bff5d4c300cee2e4d1eb55b6b2c8d9897b727fa1fba653443f8b7d05daa875fd7792d8a53a539457259dc1752f69a0493cadb3692df5df4385e0eb8efbf539b6cd0a56a577cff24a3cdaf75590d8755e2baef17797a1aca1663418d977a65318aedd41a65ea87072d46e2221c6fb192416625eb746cff41bd4a66536a1bd3)
(br 81
(pk 9 40 0x10fba87bd45ee577d65adcd23d12924f75ba64fafb7923951a3f2e44a53349ccbd56632592454bf31b99444979b575b7cbc91d62a5749ff6db7e9537c471963a4cd219a4c51a651b97e295b89775d3ab824090ba246ed513fab26bf32c8aedfb1d0e6690cdeb70c9e4d2179254e650c9ce649ff55e599fef481475acb196f5a7b434c513f6b7792df9860ea7f92a4cda0934d5787e593e9cd2f30c9356a5c893b9b4335774c5faaed3ba160ab2301815d3ba9ffa74d55fc74bbe6fa26640ae99e5eb34833dd728395b77ae9a1d8e4d17f7ffeae9934cabbce329c4a0a9ed1b3ec0aeb30deb139bc6e0713a191791837d81bca251ae729b548df57789d0f05f4fd304702d2df81de48ae61a1c056aa251a25c998dc4ebf95b797ab7287ba63a66775ca5de2f00c2e0b1bbbd369f088d23050c87d4691faa1d12df9bce674c1c7af245730eeb1604699813289d12e9f3b728db95aa7305c3289e1b391acd137aac6f8a38cda4330d778dd0ed53492c197d9344a628705cf200c65518e903a24ff2061de4b8d7792c6f755fc9266b14ca0ba50bdff87ece56b344df559f50f77ce3596b71e8948139a755a624b3699432e68e977c6e5f9bd6f576d8bfb34031b86e2e59aaf49e056d965571789671ba6bfbc9344d90b9340377c266d870bc2ec7f521d77aff1a2349fffe68bbd6a815570aa2bab4ee9200ccd191b54ee70cafeca1655de474c333aab4386ec89955b36925cd3212a9cde2d84cff7a42fa1a01ef8cd0bf31d627c57acb196669c6154df3b865b66caad0ef2c577ab75337f5b9e5df070fbcabf82c0ea8c575684cca192d5326492db6b777d0ebbc748dce18fc8179a511)
(pk 7 27 0x382c530d558a70e545ca4d00aaea500cc638d32aaac0cd97e6873180557aaee539a94222e7f92c47c39a5ce4300dbc4ec521bd33ec6e6f36c48e9297349e58ae9a246edd56ce61137581d5b54a08a4bcca0965e094353bc759cc9ca565c96da8422b7c90de912da44ba3cca5319)))
(br 32
(br 179
(pk 9 37 0x1325fa76057557d26a708f39cd064d29b5d1b43d7780e0678b048053385f7e6abc477d9355f6a56e113288422a95ae8300dca8d31ccae96da4c3de8b4e73ccfa55c27f804df369346b72ab6930bb7dfc294ce17de905567c695100a4172a4d70977b1d5f6b9794cca86f4ca557cd1266e56aa74e26d5ac9a534ad6e8334b5cde01a64d5409c66973806335baf7a979331844996f728bb6cca02e759391babf366f81271d28d6ec9cad28b2f7d26d0ec713a9d77c4936114adbad7a65a90442f155e5a06df279a1cff47bd273abe074cb52878b695a1a8cd26d2bbd12fc253191fe174c9c9596cfcdf4eb94d20cdf9ab5b6a577c6e72be9f089dce1e6fe7d73b788526018cd03a04868845201a36efeeacb5d635ae9729fe275dea50908cb217345cd3793910806dfa36e568cdf03a55aebbd4a37c518d94696b99452bb0884d32db3181daa4d39806bbcde2767b034389f2f3a62313aef3781d4a838905c12c510b5daa1332a1d77a244f16149e40f6df22bbff4789f3fcb2230bd199a109a740e86a56d2bbca6295e4d2b2d3b26897e1196486b1ef5297a1d7792ab4ff43576adafeb7265bd5f2378a8d4b)
(pk 8 25 0xe62315ade87b67eb2d5f2c9be5f986236ba0c1dc955a2f3299d1b7f1bc7ab74a9be5335664d967e5934299cc33cacb17c3bbe04383b967fc955a86dffa62dce65317dde9974d9417f4cde6d6bafe99324bfa99a113e6556934ffa379436d3b5c77368ffb94253bd5f058045146b5e6f56a4f2829377c5c9a4b32be8e9aff77a65ae61934c61b58e99e9986091bb9e1c637284446e72f4482346c03e57abe91253191912f5dec75fd1a894b21c6e1468f7289f6ba4d7f0ddae090bc65a974c37877b986a7797feb7649eac73292d77b4edae1))
(pk 8 31 0x739a4f234b9dcd3925ebf8d38eb722dcf0ea7448ea7d8246e2f7bd7509816138b6fcc6e5448863f3cdcd0394e8f73884475b98d576da2c1769269e401b9cbc323525f1226bd45edf2be6ada2dffb861355e890137f73acb379a5328e5749fe4d44806da0720cc578666e1ec4c3099f7aac25aae9acb6bc4f8eafb17b7e93269cc963d43aef0242e7d099cd1ca64424b49b3f1382e5ebbd8b6cba9b82e2f389c6c73fc96dc96693d078a2c889c0a217baef3b986376d9e69979628771794b1ce225d32618622ed730d32f207b4ab14b97b89c263d1b87ebbd0f1665cf3de9201fa6f710e0f7f47bb2632e5df24a3a4b1d46eadbecfa0dcf31d4ca8ea9c2c1e85efe0b077b814c6497911))))))
(br 170
(br 109
(pk 9 30 0x1e8fb556e4b35e3481ecfd6b49ec0c2790c4e7362abe1af729975ce342c6b7cba0a410beabcdafa2487dcd16e646f8684c81369dc3ed23ad3646c489717f8d792aaab599a3a4965c864d2bb16dd33de879360c2fb0338d569b39bc48f32b3c6542a3dce6946b78975db9a13d563ab3ec4836bc496894348f556238f8971bd142956e557a4f1d67378a6c258f9a673334034a88edb36f3932ab089b45a4bbb2150f45a1a2d441268e14a9a63ad6e4b622544c39cabb0f8333293cbf1aabd63398bd11d11bd796bb25adcf7e78d527b78478a2518a3e9310d36936f6e5bf72b39796cfd2f9a693c92a7138b7a63d683118ce62a76aa5f92d2ae76b8eb796dfaae351388ed2730cf628f6f6065f293de58456a42788daa80467a3e4cb36d4a311c7a73728117acc7545fa7b3cd1a73ba50340344726bc5e58fbe84a1f8917)
(br 200
(pk 9 42 0x2f434ca1f6eaab84637449f495e4a566d0c8135bdd4d9248f4d20a6697b659b073ccdec94f355c32051b8bc4627d4e137e6bfab6fb32e7c3173a1a170f83ec3128bc728bbd24315cf315e836d9dc2f6a12188c7adb09e5afb753a78a95b9a4e43f249949699cf2ed2b2cc67f4d760fc6b72d4acb4aa1c96e684cbc3211ab2c3118b6db11c48a5a56493c89afb8b3ec3e5cdfd02e9dde9922c6a8936adcc576db4ac33ce2ed7fc704a23bb34a4c68e3e4d92a21deadaa94ac2f9258a59538658e0139aaead1f6fd7789c695fd8836dc98a962f3528d31e6c1b365b94aca0b7eab9392fcb35b92c7afa739f55a2f0fc48b8175dec4759b2b70c87ee9aad3287029649249f392d65b729597e8d35486234c98bb96ee9a23582f7d44ba62d0b411f39f45e775de89255d668b9a3d72916696ab74bf1e9bd0d43aef74c14db3645e7c60626dca2e83db6869dc171552d29f1962beeafc28e5d093f3343f2fdf40ee9e79b295c3c2d1784e87009956589474daa9f4de1915cc402db4e8b5cd1528d5bf0cd052b365caef926f6ab9e66d9e179321f84baa86b6c4ecf17b50aaf1b919c6dfb553c889f5b5115c7a2d36402db728dc92797d4384df6bf9a88d3b8647cde3844e4dc4bb239513362e993a65e719ce4a370711)
(br 193
(pk 8 39 0x6ede1be14da27de91eacb1ba4c8d498f8e8b3e2bb155a6a5f20d95f130bec0c27a6c1e5de6da90f845d33786b0a42b6a560767d7637468215ba79119dcd6647a878859e937d77aab0fa2b8cb52e9511dbf266193889e64decfb0cd30728cb3cd5f4457667cc7a7ae5e868de374e2e9986f28d2f742bb6fc33b3e5faace6f71b80fb5f8b014adeebfa9db985089cb2fdef5b941379c55a8f4341e61422e9b7e717b9bc051eadcf1d155801bd25057f8b62bb1bd959f6cc7956bb86733d1a6fae5a2d8c43137259dd76dd08dfd6e0549e86a4c323baec3223468faaf74cb3369a462cf8b4beef0ae1155bed025dfd34c9a469168bd1ac32febbc4b362dc383e6d21a2ddf56a1c1f12dde7d47c48daf4aedaf12a4cc51287434d277e7)
(br 179
(pk 9 34 0xe98220068f8d429571f482b5a54da4b558b68b19eab8d5396a49a112cb7dfc8d409dcca73890031a7343d56b71381cde8577c1dd0ce78f9f1d13cda941f4c4b44b9adfb5db3539bc94815bb4dde155658cf7db5d56d4dfce6a729c229b37ba65916d02efb5eb7937e6b58d4b7a4e34bfcc9a59ca51a3af48bd130e4ca3442ab7d2068670faeb672ba4754a34756b2a213d0e42a9cc477e6bdbd26d44f3926ab74e1a5b9355a8f04a934da75ce2d97f6587d5a5440283c9cb7ebbccf2a2abab4877f7e6de699642a9a4759cdca3cb94a5c46e654519bd24fc6b3ccd311c2a87cde692f096d200cbd7f2c88ea71eb08a1ed737935b428c2f9924fdd334a7b11d021bc6f5b45b0f88edfa9f3d6b419664df45c4fd65a1e19ddf57d1e86b5e7fdce8734a15d94ef6fc708af46bd2e500c42cfa24b2d710d0eab47ba6879d0acb472b7039ddbf5de6556933563e44b903c554963527e284239e70d4e85cfb784f1d41ba64b35362fd3559a64d1aa2d57429a532379b4338b64d2646a1170d3625c42ad57daa856e867cf7a556d98af3b995f42687449799f832d)
(br 126
(pk 0 0 0x0)
(br 171
(pk 0 0 0x0)
(br 102
(pk 9 38 0x3749a14ca6391e27368b6d54965aa3aad8043f02b943213935a3836871330ef70cb3ce6111f55adc3951ee7435cd5da7bcf2fda89b5aa68a9727e6f84d0a43dbae955d1d0cbdc2a815321f716f21c3df8f1ead4da1c96730cadc0b779928cc1b43565823ae49d3897fbbf8bc4a37aedaf1c2a5d0d6fd36f781cf3139245e2d0989f3294142893bb1295f4b00cf237f2a9d8a730f90a669e4df4ad16b2dde895917bcde995db5c3e5f9eb58de1f368de9916a6c2681a16f3e79ccd30ec307ae745afe2d7bba13487ca88b8ca1f63a65ae01219a4da5e32b862572b9c45ef1b918930f83e6f794f66d1d687b55c27a3dce3d7a75c7125b551a430c91f266923574f29f0a068eb070e7a64f2de2e009e475a1ed3dad613c6e2336a20836c0de955d8eef895aa8b6694d9cd5a5e2baac2d865f67355a4de8a15aef7a3de91bd392685348651e86972f490de76baacb5f43beb8b77d6f5d669b3e1309e735d58a86a6c2da3419a5f5d6e19b44ac55b9e4c334ddeab1bd7791a2d9dc32795d994226e5a2ed26737b90d36770ae3ed72ef74c9136e2dd56c46237f49e6962e38111f4c34c846b53389f49b54d2eed78e64316eedf64e4328d132cf7d2189219e3574aac5b1f2697adef1f2f081a95a1a9900d5d235ab47de95b865560137dfdb916a5527b145e2539b5e9b0dc5a9363b52f794138dba6187cbe403629b4cd6b8979c230fb3)
(pk 8 32 0x10e4353b0d7f6fdee4ea1d65886598e970c3f3ba4d3a4d4387c7c8f9b728cc2a986b2d0dbf8959f36addbda94c932ab334b23842aa55ae0137d6e837b98693d1669894da13e7177924dc5ebb3699536236ea656e876e5c31d2869efce13d0647c9aeb2d2057faf89b1086781a3a53283d568d56a3d9cca0bd27fc9cb5e0beb5265ae8450adcbf3428309ebfa1ae77d03f8e4d2caea9b24aad320156a3d0d469dc5a6f11))))))))
(br 174
(br 202
(pk 8 35 0x7acde1144b3e00da96a2f167c46892cce6b594f9d1b39649aecee53638d22d9dc6f2fc3e9d39a059fcaf2d26f563a0df4cfb746ac31ebe2151a9b527122e67c2effd975dbf24fd566d05b769c4f9ce1b47cdef167227d2aabd86bb318736dca1289e37ad3e48a7c27fd76ffd2a23adc9ad796a72c4fb553a8d2a28da4c2309bedca2570c6edd5d289606685bf5ba1caed1a9313ec575027f7512996bce346cd28d5b84cf2c4d5067d988a97e63bc4c5cdcfa14de33f322743fe7fb398cb37d75118f427934356e8051b53a24261105b9a850c79ff297d818cb26aea13d1a72cbd758062998b6c2f267893e3357)
(br 98
(pk 9 33 0xb88ee778a1c5e8155c05dea191157d24c36fc5b7f49e24b3c5a3d30d32e699574aaf5debf8928917b3c11bbc2f93938ce7456e55afb34aae5edcd474d5bf0fdff3659f19e696aaea1544a0e04f7699cd0e9542a9b6236a9f4255de1f62194ef177b3c44faca0cd1b33d5fc539bfe67b559741a65efbf9b207edc8f577889e136557a0cb5645ef4c90e2f482699be834eab4caafe28e13999ff955c53abe11fcdfc1525a2936870b8bd9e7d4c82e0b97bd14ca1c451293d0605e0446830aaef30d0e4ac55d2cbf8817378c88d06cf4db557f5ba3a0b2d5d953a0f439b2c5cf8170ca1c0a2bbfe99c03cc938d456bb72cf1f5a6bad6e9935e18fa195fccacf11b5de3e9302a9de2952d44acfc9237448d7dfc4b0e83cf134dee2b94d5a8e96a2bd129d31192ef53a8a253414a300f55d1b77c26f2c33a759ebf9a6ad5b84f2d59f9251aca991141bbd30d9f7f97b85)
(br 114
(pk 9 38 0x39cbddf396d51b9febf9bc236ab95c31bbde836e8ba245dea6ad1687e5de4fcbcd08a7658926a65df5b85e3d46e43130443f17919ccf85bf474df34b9b779a149adc9a86932436e82d6e2e2d11d8899e19249143405dca5f8f50d7aa27872092a67348b59777fc66cbbcbf168fa53c4b7ef2d765f8b51c9a09923e56e8db5e32d0a86a35deb2b727390efe44995cef2cbf1929d0d5141316a555f355b1c99ae9606f79bed45ae3477fee705eb55b4ef46995f6f451b42dfcd2739aa2effc99b6c229a68d428bc65896f97bc2fa3632bfd4bb86c5cadc865fc8d370c86b7728f754198cb569be2f398c85e137ba6e64ffc7ee2ec9a94ead0b8b5b6811bbc4cae685d94b6d360165db9546abd1a4e8b6c45a83bbcff88e990e4cca0d1c82d3adcaa3538d62f7f348622f0bf81d7325339a2a8c1b26632c5167e531e8b23f12ea715edd052656ddde7fdcb1297de3f68e9bef2c5a171c973bf29b4e85dcd429febfcc9cd6e339f077fb1916895ee7da659f4989738c5b36bdd0e427aa651fe27d7e851aaace68315)
(br 146
(br 102
(pk 9 37 0xf782c5c6ebbcdf488f45767c3894130c3e0b1ba4dae4316b694f93f15edb46ab44f9944beedcaac170fbdd56771d52adb4d9b4c30abde991bb798ef7a6fec460914d533e8dc4ebab5ec8aef169dcde796a5de986dd7a271bff4822da7b37c46f2ce60b56bc4643d53b5d9f4c85c5aab0a9be6d14806bd17fed3e27de5add2a61bc5bb0e1b8c4ee3714b3dcd1774747b32b557fe3d26a1c08dded726a1d19bff12ecfbde99fb46da7cc3568b4c7310b8cb46db965ddeaaf2d50e61bde996f119b6954659a2cfbde618dc866d96a64463c9c6c5aeffc7de2fc808372d07e1c199a2df88cc332a36953cb1de2fc88637638cfc77d9358bcb30c328778ddecfa644c2d43837a1bde2e2d1f00d5d6df8e8a5f5f35acc30a88d562715df9b5db978b2e1bcdac71bbc45d25f6db0dc65f933cc5321faa376494cbce35cc4de0543ab67d56994cb8fbf299d1b7185)
(pk 9 43 0x11488b4320aeff24a0f6450d392ad738b6773e8b49a8d0b90db6698dda312f8a6777c24b28066f83693268263e955ae8d169f70e596fdaa7ba1c26855db550d6ba8af5ab5ce2dab34cc307c035e88cb6a90df94a8af6fd26a282d4d651e89cd330db955ede7d1f4def17a2e8eba5338368f6d74a8af26a3446dfb546e2f9e0cc1fefcbc5df09b285f41e71aed1a01dde930c8b42e32b79ae870b8b5aa5de170aade435b82efa8e9646e3ec47d9f5aa871110f4e194d8f4fa176f046ac07e1e9c323aaac4a7d1313eb7428a94e85cf817dab9e07192924a6e2e6a5f1acdb77a1a019f5df72a15f9099bead7a87e5a8b6ad1d468642aaedce0fc3edd7d8771f63a6df61962dc9951b1c28502ccab661a0c4633ff61f37cf2134ea7b4188c0a2bb76057534c245b6c7cf0aaab539b26d09aedf938616baddf325e883356db946ca851d1ad2f9a26537cd34eb9a856f0916abec9acfbd4263f4f6a715f7bbd))
(pk 9 39 0x63b94ee40989b4a649559ddba5e373445709abe1f6d83e6f5686d014e9bc3eafab4e7cac8b1dea3866a3a2784658dc1b37df6d53cb5e9326fd4508d62aa4e51b5ace339805be19ff0cf324fe6ce6d48bb1df634ebb17897aac26fa0ab3ef79bc6a7d0faadb663121abde62ca0d4ca496e89ce6c736836896e58affdcb7e51b38c5b73b22f11eecf7bf86dd788d5d09332c8f989c1b1d2fca4dff93f64502c5349bc5de4aed9fa73d61a27c810a22f57db662b595f9d1f2cff0cc91ad6efb4181b67d6b1ba8a13cb37a9cd62284c96e4e3482e5409bc2ef141c4a36696bdde35c2bc373a9e1cdd3e9bd26d71be9cee27ccabb5ded49cce1d589c33c471eb5786c8a6c0a432fc16a2b9a9d6e964a851d2d54e736b8be7c6b3456b2ef0ea2886717c389f066fccd0bcb4a8aedfaecee7d72b14de86bde6a0fcdea744ab59e8741b17c59c84c5ecffb3e35e5db61818635a2b6b1e1cfa7bfa9a5bf7d8b67702d9f31389a6ef434513f351554b54e58b66201e3e4f0af98d6b77a8367134b2a0dfe8e5df)))))
(br 176
(br 146
(pk 8 34 0xcf06d1a620b355cf268aa313e358a28f64cc91d98d51aadd77fed1b6c163e4e556fc9bc5b3bbd4da734d91af755d027906c5b74cda62f44c91ad6f5cd272ab3b8443fddd1a9310aaef7a5f6fd5b2cdee8dba6c88a24e5ce0572aadbcc310dd73bbc51b6d925ce50576cfbdcda371ac517aab5ca7f8fd38216d9253a8136a3d778ead1d172b5de895130c160539a945a8331dae6bb1d28ca8a3c512722d88c4257c9bf69d67e736fc44c321822f7b7a2f3d1d1764340abe6f04cb20121c730c0a545caa5169673614b667f82948a0516afbf32c9e54a773781c9a23859fa3a6f9a60b06c5a42f44da72ce266b110daa791b71c59a72620b479a8d6c8dde53)
(br 194
(pk 8 39 0x9307c748cb16c1b5469552a2bd6f4cd7a46e6d43970df94986cd25021152b9a3743963abe6d777d62b5ca09a5134e35a656b7a988e6813ea4d32f513a5f38a209655f348d56b7a5ae119a5d36d4aa39af4b9475e1b5109aaedfaadeee9bd44e07114746b3798faf67263ce3fcc374daa830d408aaf1c1b49a9c6ea526b2e5f9b4a6abb6cc56e678f9869d458d607233c2277abed060cb9eeea1aec9aa9422239c3ab419b624aba6dd96450d08a0fa644b1dfee68e84cdeafdde15)
(pk 9 52 0xab3c759a09a17dbf31ad2faed0661a36ad348354c53a8346f0c460591a71e99f77a242f16b3d1d57da3379970ef3110b6622b76fccb8445e2172a5f4ebdcf2df9a4da6f2cd9e61aed5bae3df0211891e99f77a0dff1884f6fcf2234d9cf3e35429fe06ac4ff0a8f86e3ee24ded44d28d9b56ee5499e50a993556d4a238757bdaa8d4ca4c54d5114eb0319248350fa25f51a3ac999bc5767ccf9cb4d9bc2a089bbd435448a2d7645e5a4c70aa3344d2ce433a4f4abd4b3268a9475ef68dc3392e510bf2f4a9536157d2d42d3b1c118ddcd6e4d34ba61136cc675f68541dde1b8c5ae2987cc6744badc65767324b1f9c73a141546e19428b485127749bc588f4735582dce85cfb2209a467d429c5ff4759f529395d9bd32894682cd46b2fab89c17f071618ab506155d6f8d7cd70aa37a299ce5b5ed1b39344d93920da4d1b266289a5566f30d9e3fae3ac42b5b2e93dde81d1af7268ddbf73422734dbd4ee0b4d54a81498dd1b14aaec767cc746a146eab6259139b4df89dea7374c7599a599722845756d56fb55cdac73e9a46e17c596be34354ca75577d8dcfaffcb2d189d8af480643369a557e2348850a2db17379cbc2f893b285109c978aad8e62a5735021094dead798c49fe86a3c11aae5e8941a3d5b559fe9b1b9a5d32d4415bddfdf)))
(br 168
(br 194
(br 157
(pk 5 24 0x6f0bbd4462390d5689472bb43df6836b9a53aabba6db4413c84c6e8b)
(br 171
(pk 4 9 0x3d4546a87558a2131d2db)
(br 121
(pk 6 25 0x265ddea3d14cee7d21a4debe2ce5eed7174397f3eb7b1403bba1e6c6b5acd22fe13f1d7d6d714b89a2bdbbe698b1f2ce5278cb3fd549c673132ab4db9b7f39c389f62bb26a13)
(pk 9 44 0x1494d07bc5ee28b3c3e95481e9d41a046f09a4c81e95b2e545e2db06daa3ad2a0b26b3d06f556855561bc2259c78f398161d762ecc61c047b38f36e382b764d2194c4ec0d9cb7e6856b5bbdc1b56cc9515463acd302b6c28a4c91575951472be6f44c96f9606a8d74a56b585577d6e0b2198a9756934f2ab1b90e55aa7bb765bf6d855cd3531d7653498d444ee3a75daf55c6d0f9883dd5777fedfb3f65d062318856ae37546090974eaa906cdf2caa355eecad683c4ec7788da0e957feefbd2ad7abde651e35d0f38989dd2b9ea8dbf5acda29cd8562c3a81532ef87c16ad63aa37bb78c4e6271eb1ca6f700c161f11936993d65f82cde1eb3e6d1cb7c96a79ad627711d2158b764d45c5d94db69324e9d9fb5eb5966f1028b61f39b157b3fe1c1ea3c2a5440acfc2a89d570887d4efcd6b3c87568d1e3a5dde5dfc996f5ecff629cd5a93c5fa6690a4032fcde23a755677055a8a977bcc56eabf51d64da3355b2e3a4f34e9bc6845bcf29f1bd058f9bf2e6a1c9fe7bd5a9300de28f2cfd40a8329d3b54d24d398ee01ab45300d4e1f3b9bd5a479bceeef9664e465a0d5adfa6422f8a579ea8cd233fa0a3da9d1e936a9eaa747a4d3f26844de3fed78e977cda3e67a3c3f552d755daa799bd5ad4bb25999625ece9aead51ab75cf4ab033fc7abfc59161607f027197fef152fe7fc46437bd5a7300ccf02b5c9a8f2fc29311ff9b546ad4a303953af6ab8e91bbcb715d149e3d0abb3167f9c66a2edb7d))))
(br 114
(pk 8 40 0x2188def4cb9a799cdf5d32656e73168baeb6720db54de3ad1a5342a246ef57d9aab70988cfa0dcfae1b22d744b2f0f37ba6f584c8653afc7a648a93fc6b77a3eea9a29542aeb167355bdc1611a897d8b39aafd47d44a350a77fb418aaa34e9126d2fc6253e737de583683c579e47ab73b8e7316d7a9e4ee6f5a38a90392664e554a0f34bde3aab4e2b7170aa2d4caace736bbd8e44a6cfa5deb947269a2c0c4b5123ed78aedf8454ab5546a9d0afa131ba65aacbb1d77bdd36fb3784c8cf363ac19aea27d5aa7099cd120f9fecb8ea897bc2d1b196060ae385bf6e81cb9a01b0346d6ed77febe679816faf7bed0a9963ab55691bfb8bb21535)
(br 146
(br 102
(pk 9 40 0xab16899179edf2946db7fe40f4ab4f8d68f6736ab2e6f628d8644ebb025766f8f1bd0280bee533ecdf15c7c2d43b0c25c9a532cab5f41f2989df91b8640abb43807a3f74163138bdd1af165cdef7b7cae8bf36723d17e9b345ffb396aaef5756a54e27639cc9b67f9e377a2b582281d1fee797e6abd2a0b219bca266976f1148b4de77219899ab58e96a88e2c5d0a2371e6e90d884f1ac7494d1a27122ef8b39700d5acd9cfc03df98b2cbc2aaf7d82dff85aba9dd9e5990c4edb269aab11d2bb46830e1d8eb5a34eed55696446139700f4ef05c59e921bbe95988beb85fe7a3c6e545e8a5f55eef986770289c161b89d9e8f312a2f4428d1981526d48baec9edee377d9bd1a5a866646394cee2755aec275c23dc520b3f02e7b7c8eb5ad578e10393b864f74d9baacb79c33f0b9bd8e43289f536e248bde16a4df70affc37cd8ae197bd8e01af45e2d755bef9c63f385f35d90a86f0f88ca2955a88b6db6cccbe3bed0e0b8584c6387c469917e711)
(br 109
(pk 7 27 0x174384d4573a6df604df60b368f62d0ee997e5d5162e27c756f11bd404a0d4ba1caf7da8a6f4dbbe3e51c8a94aadc26f599016f7a2d1e6d62168f9332078368e422bdc1f317aaaf9c4f8eaef8f47d55bd75d767d87cdf0e5d532f78ba0d6f0f21daeb712e2ba65eb1a6adbd45c22b3f6bd562165dce2227)
(pk 9 37 0xfb45c3c0e37269f687b1d5732285df68d6e4c8854e174684dce639f5f756abcdeb7298463d3a7711c5b84df53af4557a4142a8a5326bec211f363b462ba14d36f4585bd5061645b299dc7ae68fca28445df981cb4f99aec88d2f97ee741b3f77a9d4f6db6fdf6f55d4871bb7ead7fe2355eefb3f4e9862734c036d88443ac922aaf39b6c09313730c4e5cb3f2694e9c27903daf1b309e72ec6e774990d977a2f25578a269aeacfcf3344c3138151a8db22c71ebbe2ef5f7a0f0e717c5dae739dc43174abbec72f929b7ef5374ee1ff11bd139668d8f65631c9a9d16d22117a9083ed5fc9b2168e4e9a3dee1fab5cedd30c7081486530bbf3672abc4e0b4e935ea69bbef1638c74e814a68f15c7c442d0c7dee19861f4394de21fbd113e71a75078a40adf8aee99be8784aaf672f5991887d3ae76389f13a646ead42b7838c55a217e5e968cb347b9ca6771e2c8e3a14a6375ef8f1498807a77a340356ebaaf38df999059a615565d5a78ab45b7e486710cedb65e9d3bca765de2adc76aa9d6bca6faf5139cec7139dd1e2efb10e3852af75d99a5946c7481d3af4b9cc3a74c97530c5c7a2711d0adf179ea8c3eaadaa81c46a8da890c9ad3ecba04226f02db5b67bc426e9d1bd20796a194a32331bfab1144b330c4e057baeca62ecfad781d261174d4c3e9dd3253cf77cde5ab3f11c759cdd05977aa2d88ba14116c73ce6070596b8e6184f69f5dbbee9845ea37a4ddf6bc3262737a8b86e992de79b)))
(pk 8 48 0x33d6eb80681091d669a140e5f81416c507dbccd7a2abd708d625c5b56deedf89f4e84cd2d9a4c2aa6dea537e6212663df9368d7c7bd536534ec489c471bb1cc462cf3fca6f4a363a51aad1aa3da4c1f0a922814d055556b606f2d279a47a5fb6d911bf3c75aaf30d127f8dd0a8d8d5519681ba987ce316b6ab551a77a554186add0498e0b6bf3d6b4ab7e835467f9c71e0d5ef2d5ed4b97e9d2766551be34daaf6fd6b1028e4b64d970b5bc6ed546a73dc65333e3d886326bd97ead396ecb7ee8e93cf31eb2eba98659a351ef452a9de2aad49fe9d44b1dae01fa8b84df41bc3f2fdbaf7a4d8b5ed99655ad77d1b99fea9b6fc999860f9b5af169bdae9549a25ea32df988e34833a3dea9de1565df44ec45ceefbe7))))
(br 171
(pk 8 37 0x3d5f97d4ca36941953bd532ba5578554abec427767c6e718b62397e66a6db909b7e27c3f00d963513881a7111f21bd32277a62dee35735ef251d5560b87daa3453db9e947caac22f7aae55d5abda74ff298abfbca62df55d6ad9bf3e6bce6e7498aab7e48b14c357d5aab5ade96e5aee6992ecbd60767def3508d266f74c9c74c2299265f4dead1a8b89f5ad264a520fa2f752645e8b67eae3a40e6a54e0f9c917b3f577191f451ac9111ef58bb2d7587d55ca6489e6bd81dea2eb2c44e71f4eecfbd4c3378fb1ea8cffb15ce99175d6b5aadd32504a197381df699e19a89fc41288aad161930dd3bbcfb3789d5f629c6073422db465922d4aab8d48b55c6a278d1033426d11c9b7784e5f23a22ba677413cd5f5d4de8b14bc5579b79d061f69d77b3e832d4cb1)
(br 163
(br 108
(pk 7 20 0x57aa3ce68141856f6fa01cc54c02791e854eefcccd469bd97475ce3b94c46f773ba14ce66b5e6b7f1b8d450fe1a545ee71ebdc6277378bd1be2ad3ca3a7bb545ebf87e6abdd2936f70fa34de37268a22d24aa317ab5cf57)
(br 102
(pk 7 35 0x2fd4ecf56b7ee687d9f37daae713b5e0bf0a87e27a2aaf469bd6e7924b9efe95b9aabbddf99fe66b5e7fe6dd92cb129dc16b92d512e3a499b033caa94acb57bc034d0b9afcc5b37c578f4ffb5f9e072538b5359c87d8ac323af7894bce1867d14524a8d1687daf39d8b4fa562ccf2f1b8f93652b56c67bb94c869937ca7d6e66b5e4cc65a544b87c536bd8aaed5234bdcd717d789cd4a23)
(pk 9 41 0x3877b8b392c5039e6d1bde12d2877994ea0eaead846091d30538bd55aa545a9a77a6713a355b334bf7387efebac97cf362add328d68cd52989d1a717adfc3ef73ca94d309dbcbff3ab4f546964da2be5fb8669a05069b7ace65938c59335ba94735306de59417a9ff25378cb1875a8f61f7dcf0aa9c66900a0cd193a51a414db2ee68a2492f63ea649533a0cd04d90be073fc7d6fa29e612a999af735e34194de28fa191f6a22a348b5066d73aeb4be74cfaf446e99c1b47b11d9724bdcde2773bdf9e6820c8126924abe5a2762a34555baf5de1cb14a549a79bf81f37dfd2b0ceaaeb1c2cfd57add5a832cb6bb499ead1497e797a8910fd96b74acd4d2a77965579a5f49526a0c467dab829017aaaee633d1ecd05339b2544d356d5a23f4d5752a64f7894d26822066ca95338367c2fabbcbd1b53ad62d602a54acd22afaa6926c7cd6b7d282a55b929f089c325159f74ce99a565a2c329d9953aef6f5d6cbb150e47d4e89cbddccfafe4899ef534a56b7a2aeabad28df1a779a677138e9cd9f5a06f8d1b528a2bbadc33bd2f59906cd2bac9a27250b406f9afa235d6f8d2a9f09a6544d2f4aef46d751397b2ec553620954aab81209711a662d06a543c7c9335ba756b734c5f9aa97e495e88079a2dc9f0b9d5b0bddd4e49887eab92ad6196e597364f851eadd967fbeaa31ac9207770240fbec5a77aa32caef7c63acd934d3a3587e7fb46fc84f3feb59240ef762a98abd9693d77bdcd968cff6fcd37e4ffb499a8d22d1b7f5d627f1)))
(br 157
(pk 7 30 0x221f10a2d4c433137b3ca659b5526f1373ca3c2149902228e5b9196cfd1ef72fc5b0286711a7536fed7369261556a2f116dee9aaba94da734799a79119a8bcd2169cc86834eb0d0ac5a75ac7a789ae1f099354cdf764cd30c121b98b7b14ff9af1a6d6bcd232b7)
(br 159
(pk 9 45 0x1aab2cc4babedea277bfa699c0a6996461a2dbc7caac4a49348dea55968b12b16b149e93d7aeb2ca6756c0aafa679c7bc0346bd2e868a3e53bd9fa751ec4f99a6f36b7eab73a562eb7b7dbde251035d134136533a5f13e8d8bac0d2aeb14a5ae7469b5566fcf62f8cb2fa73916aa5756bcf26d1b98b9df6699bcd23d0ef3349237a3e556fabac4f9b268299d8a8db557adee2756ce5a94466a850c46b4abdacb7acf2ad81c9174c443d45a6fa944a6d7da28e7abc5a99469a52fa173ec0db946c6abadf842357d738d36f11f446af82db56eb9ee71387e35902618db774e94cb22d9cc1b3687df46ee733495339a09b243d5f73452dfbb2f703becdf1baf6794ebdecf864e6e7a54ac8b67d75bf33416b9cd5679aeb573de696a279bec6eabbdcde290ca36c578bd62752b9ce6233501ad2af666bebdc46f5ba7c355c4e2285a7)
(pk 9 45 0x8ef504d1557b9cc4551b344ff77a6960635903323ad8a9d3e17c6a8cb37b9e4e489d81cf81c7b4a23dea32df64d31348abe33e15d2ad3bb5573966f70387e8da75e967ecb1f2271228d31054c66575aaab033e15bbd4b37b81c3e53bf8818b7b90deaa537aead53444cacb37738b42a7fb86a545e7d75b034abbd46d6e4dab9861867d1e8fb321f19c65a77ab4ee9549e6913b551b116ad9c6fe3acc937de88a1066f8cff7356e69a36094ad0b5f62a94466a294defb2442a9e4a2e71b81d029d6aa56a8d7b55c475c19ac5aefaab1e941e792cc9aaaba17c6b475bd65d5aab2fc2a8154b3167155eaf3fdea66bd103ef7a56ab9c46ae6aad6f5b693cd0acb049dd5a028dba13257b30c3383e0af8de8b3f2fc04f4c51559252b052fa1555c2a9dcc3017a23594f9f0b3e6482a5f2ab8cef8d3bdd0a36bdab60dea8f666eb94110f4085537a56b2d57a29a44683001d145b41c99dcff5699aab91c9e62d9c46a2aa073355ade697a24cd8bdd35b911613ad49aeb7c6ef520992b7a5f9b4eee73e8d65ffc5e8ad1ca0a6cdcb51e4d9e46ab84469d67c4e32cff2cd8af5015aeabdced54e9a8bf2de8f12e2aaa8c6b24b140ecf9ae4d4eb4aeb2cc4e42737a261a4f19064e6f5aad9e2cb1a8aa9fe49789415681d02cfaaf452d7c661bdc16be9347c1ef0ceabe1efa5ad28f74db92aee9bc4fa62669a55f4ac9a157c6bdc189b7d3484e758aa60f9bc4e154799a01b7e59b52d7399aa357d7387909bea0446e994dee7bc1aad279075729f6e4d0b7ef5335ce9b1b96bd6bd8889316b129b5dd385a724d9f409861f25))))))))))))
(br 168
(br 190
(br 108
(pk 7 30 0x35ed72e47d89558b6830acca8f6ccab44add0e2141b04f842b55e99298dc2e2737b9cfa1ace2c1224e374d7232c578361fab44ef70badc64adf29dc7d3cdb601a743299d06855ae870908dd33e92a3c873a6870c854b90b4cbf33643b6cc9a3746addcbaf25ae9e45a5bb9c87f103916a5f7c6a8c39add130efb1528e798163d76b2e4dc10652cc1651ba0d8f57)
(pk 9 43 0xab99e234c85c2b4db962d6b16c1b6fc3f29a0ce63d7abb402f5c95bdf60564db1deb16fca7b37cffad6937ba3c5168c7f6d92a414ef3645b4184ddb1299d0ad9aef1b6b38546e76be8b5321fb06ae320b90dceaa4128716aeb245482fcc7f4f6056a8550ab464d3cc466906a9d60c6806c73e88e8500f344d0bf30987ed51093554a3de2bb30432ede7168e7f1438f83332a8c6e47b9c3ee34180bb8f868b0fc55cb5767e07259ae8f0fb529938dcaed01fe8dc6d735c1716f17e697db64325922bbe35a0cf361bd2fb09977b751a710fa731fc2c0e3709b94d403d0712438a92861ab5c457af09d3faacf09a085d2b6fce2b726b54e6153cb046ad9c2ec11eb5d3bc2ad7bebecbd878fa171126a3e59a9734b5e649335b806c126c6568e905f9a14c70bbd55a3a8a582f77e69053bd4bb4fbed7581577ce44ebee8e736ae5aac10cbcd9e0713bf20930dc36687a4d39a34fa55aae7d1528ed738b040e5eaed9e469867d7387c9b1915503b3f749347aaa8209b2799e507b553afb268550a294388b155de857392ca6353c8cbbfaf3bae85d8710ebaaa50ae7cf5c235a778af7e5a8bb4322d21c3203e7ff1669e17c697cd93446b39237a2bd6b55e21734d34caeae74adea1e27f4cc385c6982cfa5fbb41fd71ac3fc110a57577e478dea0bb5cf853bc5116c57a977884e8afc217cdf7b8975ac6b7e5bf5ded7a1d3db462d10a162df609879dd1215e98297aebaef16ef71ea7506fb53e38dc9ad5098fe6955b6c320caef00f5bd6a8ae9045b69f6dbb625f997ad9aed8235c6e1334df499add828d2696a6eaee68e6c744a0d161960a3575f965))
(br 178
(br 102
(br 108
(pk 8 33 0x18e4d02bd40519539e55b2a2f4475aed5abbc26270edee1291854ffc1c57bb239864f092cc932b5ce5b6dd91ad4efb639bdcd05cc4bf0f43fc72451036b9cb7654e4b32a562bdb66fcf374de35b9af2f51eefb25de5a9c264cc0e5326f824578545f825f615adb66070ec52799b0e2d5cf7b83f0952edf8555d806e512e057dbd4321544934ae56dee698d6b76a22b84c2af50c9e491496654f672db32335e7fd916cdd953b940e593ccca958551ef5398aefb0cab79efe60864e2f529b6c3b0aafd70c46fb0abe35dbbe0fbec2a3d12c482739814464d7b9c582257a807aaf2669bbf8daf58932aef1d15d8f5e6bc88960f3455f61da56fd5c8ae135be15282efb7ebbdfa65131499e7d0f8ae891d54bab4f30284deafb0c8543b1388c13ced70b)
(pk 9 46 0x619f5160715e15532fb2243e59becc932a5678d566c936fb7ac2dfcf5317db22d4a154bb5d4ebb26a1c7f0b629cb39a692fdaea716df6c7438fe891167967cd9e6951ebec22ce5e9f4acd96b9dcf1a5555e1daddb373536f77dfaca4872689756d5637039dcf1876db6cc87767ad8e370af63a3d0ef502876f20756d2b5b90cc7d57ba6df697dffcc872c95261956bedb62d876b59b23a4b2ab89bfaa307d32fb5fd8e896562c6c0b96432c77b8b6be68e49666b6d6ef515c28d5628b66633977f1bb9c3b4d8fecfd7502bc708eb00de6ba9336d8a2e71ba4c3b13bdd122b9cb7a4461933cfaf29bbfc5bedae905df5deab9a4d97eb86c533dce385ae3d0523efb7a9322944a416d8be35b517d259e90fa411ac57a4f2981c9693190fb12621330c3b00db33487c9bbbcc62738ebb6a2074cadc7f1ad948b678a9558a112e0730da8adcdf15d0ae5448b936a56b58b61e9f59e99149e6bb8b7922bd0a7fc7485b479f4e6137aa244ef76a22b9b995566fb6c95a7c3246b6d262973fd8fab700d0e6196e7dd44229be0eb15d3295739867d49fac32da648f96db798e3d39a24326fbdd326537bec7efee25d5127d14994321dbf4bf894969b4a9c36f299416fd4ba336079a2f57ad26d74697f25b04c4321f17715c206771fb6d8bf1bd1e32d4b9ff4f62ba1c986535d89d12f55d10eca3a4c930fb6b8bd15d6db0288cf3e731c9a8943bec7500d1b0cb861f482babbe1da15778af34c59e47f0bd7922bb215))
(br 109
(pk 9 38 0x628fac1cf0a34dbd5df6bc5a2450a54969598adcd91d4e65e96e871fda8b66997bdeac567b9c3269328844cba67d31170370e216b93512531f464ca11a65f6d23edf9ce894dbd4ca51c42d99ea72df7f5c96453342fd8a3c2699d7cd6f5e58453653672db36d9b5ea871d5eefb399f61321b52b71496e137d5bd3b88cd545da891732324d13582ca1e9dc32fb379a6a8db6736a29b7a88c9609107ab324c89994426c936feef8322b9884d0e4d39ade6cb14a61dc4c6df1867a65ef17609be2c2b39aadee831bbec1821ffadf57568d3636a3d7540b460b4db7be37bc5c7cadc756daadee0ae0b851bd319a65f21753bde17c2664bd52ad76dc39cc8dfb41dfc9a2372604e1dbc2ab5521d566f7a82dca4a1364c7cee216dc485c815a376b47c58eb55eb700c9a777a4d960a6df5ee23df5f68143a6dfa0b5d5575b935bcdf0385c0b9bc2b7d43b4902d4bf5cd9919065020b43bbe4d41b66d739bd532ab098789c0163e63837f7e88c0c8fc46d726bff7dbd50f134ee197da4149eabc70a5f1d167295bbe59a549981475152230ced48362936b5dea160952efa2fd26d531479b4de047d5378f79a87858e8a41546abc28d6e95259f5ea1f88c7d5fc0ef74cf38761583d2f5320711c7d20a550ed1cb7ed753bf7a6191755c5fdfa0b1973a342ed55a32693619070ed7699139324a3ac4aac1f12c470fb05b66cc4d57dfd2a876d77aadca6fd36cc60dad68f38da89b4de2843b2fd2afb2585d4e131977d130e3711)
(br 165
(br 127
(pk 5 18 0x35f1607655de28876175db52d768d0e4d1392d8acf)
(br 181
(pk 7 34 0x52cf1f42867aac7d397d478e143977c4e657a4758690ceefa3dd1d9c8a24b5dbdc7d2aa755d36c8ba627398062e7703e296a486d5526bad104d11c21468cc7577cb23ace68362905bf55de5a4f0b836128fc47e3cee4b4ee3b6c9d0ca993a19c5)
(pk 9 48 0x2ecb21551a0cd9cae97965a9473cc22b544f8ae0d806a5d4e35ab61708dc0952d44c638557a06885b337c26c892db6f48b62bba0a9d7446b2d54baec031d6adc7be37299e434a31fc2e594eb954ef481d89dc4e3ba1cc43eb703a69508c6625fbc4eee55b8eb06c266f89d5b0ee9ac7099650f36b851e37caeec85303ae8ae1108e95acb31d7e299cd956d760fb100d1e136fdb6161588a0def21c4e5911d6e51e9e63de584510b52a5ca65c80377468449ac0f7c68353a43334c7275b84d2bfb840e8e2c3f03b227708cdcc9af11c3ab7922ae167e72c26d45b6f7bdda93bb94a7564589963936364a6ca675d52787e1db23ae34aacdf6289dee43c2246a64b23eab9a6c56a61ceeb704192dfd6e7303aef41a1fc6ccd1382c9fa750e4c8fb142ff0627318dc98d6ab8b83fafd33223d0f5ba936398c5aa33e14ce6c9473456e796591f7c6ad89a62de46e64b743c031d23d392c894156d56db0fc168dd70064d2c9471ad3aa76b8b6dfa5536db11037c2e8b0df2afe7342c6d2785f3246b318443ebaca84d155b6c1f00f5fa6faef81f4e9dc5b13a06feab74cde0b31f1a3a5f4ce68b03266736daadf18d690455557a541b49e71a9da9bfc38fa8714a0c9abad33a5f344a84104b56aad181dba99365f189c6b31aec963aa558a5306d1a93d56a78f04ad4aec526f74c5cffa4f9442696bb0c6bf5c9c9a20b789cc6bdeedf34ccd4799edf295570ae8a5f40d6f2456fcfa997bcd7c5a7557c730ca6bbd8ae998bcaca18a4e143dc45573d314ca1ed5b1090cd27d72a4da92fe7305a68fa4f3b82ddfd9178a990e53c519)))
(br 95
(pk 9 38 0x446e8d4ca2c40e394df63701fdd638bbd4ee0908cc9a6074281357ce4d5d49635f0e62d48dd5a092ca34960db5c4e93c517a42903f0e178da557c6c0c0349ec8b963d9c98c86211a9d78279c46a162fd438c5ddc7884c130287b6693de931b1dce211031ba7116bb0bebd8b6df1a144d777289dbce631479be1be4a6f78c3b9dd93998c7f396e500cee1dbd6ac055712556bc5ee99cc69372b510252669ea8dd0ecd31763cda3dea2bbb225a9da9478945363bed566f876fc9af504611f550e4d37967e297d33bf36fcc45dae161588996fe56a1c1266ade8ae6fbbe9b2e486f52a2850feda4b7c65abf5b66bf9ceece4426505d76a76b92cb26d21f5ebad9ca5f7c6214ef2a14abf5cadb32b9dbcd921eace6c31be1112e993bb668b1bd4721dec0c0ac8964e6d5269bcc32986d627747887b5e9334dba5edfdf18e8a51adccd41a0454a390ef1eb5ddf16c1b36ea9358ef53d4c34bed72fc4a72894da997a9dd1bef1bd472ba43bc9a8f0910ff16bda914b22a4f63bd4da56bd40312b5e61b54ef3647bd44ad7cc9a31656afe294aafccc908a72dae624b6f1735ffa8524cdf0ac268d4c9868f559dd910442b2187e71028ea2b9be1f5b9867755bd2534792d3295b66129052fa14b249a64c353bd51efd15cd155e59429dc131608aeae51fcd33b8ea618155a4b7a59131a64b201b7f398fb62651669bc4df8ecafa6294c1fca6db2531bed8a9b08972626f099396a5e2f553a3cda0fb6d1ed4844daad8d38dfb0e276fd6e733b8c4da5dab4c51e3e9053bc3b6bbd54e2881f4594d8c98e753c51b532d71444e61a9dbc24c96feee8d79693c5c43d3)
(br 81
(br 108
(pk 7 24 0x1eb7f3eba6fd328fabfba6534390e25315baef06c46c753bbe4b6a1269f6368e4c969816655b92c03269f43262fd40a5539615aedeae9b7cf7378249304b755b4cdfc4e878934edfc32ad11a6755c9616fd01625bf86502b74caae277ebbe7325b10add33962e37a4cc749ce9335589d32f2cdf398232f42e9d0386433aac3ff1729f6fa8e4b513a646f576159c42497ce37)
(pk 9 37 0x8d0ec73e9fd326c824645b3097a2fccf0b4f8a24e5778f576736aa1d13ef1ad2ab72747aad3ebdec8bd47ca550aad54a673156467d09038ea1663a1ce5a56815b9cdee075da65ea17bf8de9d0bf4cbbdfabb1967102935ea89438dd7f5b82c8678f386232fcd2aa1ef7b66fc2e84b33960577cc6211390c7d3730cf5892a2a5d764d39add578c79d7f09ad53ea250ff17bd6ebf8bc981cbf1ea1941a8cd9154663538160442d503aedb35de85098dd5673a3594e6f8dbf55e61a1f17743eaef258a675aa257a80f35afa9d810962e51d6618ad6dadd5762c082d0f7a4e6ab5d8defb45f4c6b2ad777f871f446533fe993138d0f5de0d9a40ec532e397f2185f4aad3eba57502a1e8752e4d55c915df0ec9cb55eb3baed77977b28d6e51eb14de6e0fec521934d3025fb74e66f258653bc6b1381c1656864da0908ac8a1c5126bd2931b94dea07064c303adda40f62701e65339a235b17c5f98b97f4cb9a6fbbe4d6a8e91aa92b99f4251736cc5bd8a956263631e34e601aec6d1f77f44bd2597aaaddf6273364d2c52ffb64b877289f17f318b14a150e5c90d6e4b37cd24e48b5315e289cc6446c4b1ca6e99bf778258143bd58ebf9cc45c0afe257a9cdf44e99365aab14e53689372c59bde9bf9b2ef89c9f9ff3986588b87a6655621364ca13bf9cc19836ab846fb1ea65b6faef92cdc0ebf4a4cdac5126aa99728dcc5762e5355884257fa635fccb278e4b05ca5b7cfaf))
(pk 9 40 0x11a6471faa77aaf7a426212823a58e115baae376d9cd566bc2b0252611f500d5d64b4ef6daacd785d16bb0eda34c8068209509a22a557aea6f87e4b5baaeab08918f11f7a5f98a4dac58f128c7cda7f3789cb3cec0d0ad5438264d11702fa97d209a2db4389d1b25a146eb70fb26c08f8241a605ba290fcf2f8cd1269331b9c7defac0db68529a1c1fb152d3bc4eb7990568db784557190327d37fe98d766d2993506871baac4e25891acdd089f6faaaabacd04f85d04d1747735bf2c93556019bc990f8fd68fed8ad2904708af236debac4e1149a5f7c668aae323598d5a256503887adfd6fb0297d1f10fef47f252f97c654557a778843b2cb9c86d703a2506c75bccb6d1a0acda4349ae92c9353bde27255a71885b6e6a354eadadc0edeab048f315c4520996fe34a1de929b54da8d129bd8a43daf0edeb62b54ca8313a9e2df18266f4e89c3f62bd79cc6139a5208fade1d8b8d23f8192fc7f7da0f6cc577d22527bf67efd4690ede1f91b6b9b50e8d1fe65eb0f05df6e744a347094dea8b812fe79110ec56787a67e91b8b7c64d0be9590c573928f5698e375f464a89416063e90496256fc8d848fa389bfaf5d6f8df99508ae97dc315e5e89cd16fc12853c81dcd6f026fa893781c44638677bddf10afe0da1c8ae0755cb30ed5a3e3adb6dfbd6a77a9726d46825208117d63b789d124be7012f535e112521a3c7f37be8af60627170b))))))
(br 181
(br 108
(pk 7 30 0x157768d5eecbe38b41201cb273468670f9e61da0c2b4ca74578ec81c12bf10e794f1cfd815db7ef513815e96b8b6fe1f85467e38b5744f19bdf1a0d6fcee5302d3ce040adefb76b19473446b538850f24412fa78bd5fa2d76becfbd3)
(pk 9 42 0x9d638b56ed7313ebf51043bd914b54aaa77a5914caed2b7bce1c281960b294aaf46b526789d825056ef7789096e8352b14e5cc741a64be520a4f282abd2a15556a765df661bb44e1910dfccf027d52fb7ed48eb4e89d063560b15f6256294cadc13fa049ba71329f652082cfcdf324f85972ccde542685b6158fefa0d876039ba5f13b52688caeb4192609c16298c37e7865ea5f9662321a6c520936499aad572d62233fd55ddf7e4d274155edd26a8c6b52e990ac6e68a51ba3b510ec0e22df4de9ed6f4278a2684260902b522141a0736a747f4aa32bb39a343e9c6aebfe0b147c093881ce62731aacda83ed30c1931bb5eaa6127fa378f3e15bd49e5311db62130c4e9d7dbd5da6d04eb88d6d8eb2c87d262932a51ad673620243e295f9bd0237cc881aaebad6b1ad4b8eb2d56f1ef53453a04a3db5da6ec190a09458ddb61598c4345b7beddafa6909ec42f534b5e2ddb1e95aeb5f33647455553a734caac33addee0853281bfbf424d11ac0e461eede1f8f5d668b7e9050adb5ec0e9d645df6b9ccfe5362e3ebc5ff742f851aec7c9b2093442a6f03bf4c88314de3a2ff43205bfbd10beb58859fbbefc8546eb3c29bbe245e5cbdbde290fa044251cb29537d5711a2c1f49af6cbbb4df1ebad3a697b895b230beabb0fc0a4adea12fcd2781c7f7a5e2479cd26cba0c3ad91499c6730ab5d977d34576db4e82704a621557459bce2bf8fec45fd887cdc511912b62d7e9ebe1e77))
(br 157
(pk 7 26 0xfa153653c736cb6f8c0a4d098b506250be682688d6a73358a13b026987298f5ba8355ab631b8dda358b49a05119cc4d468fe53458b44a6ab389d86878b387c03479e64a95bd5e213a3df7bf61daeb3ab6f14592ffdc3c6b0fd8ae18a6c1418362227328a7af16adfa6639b87a230b74ec69cd4e6ca3bb2b3bd5bf108dc12c519)
(br 161
(pk 6 31 0x5926c3c0e2911a1cde4ae366d1bd796725917b8145b47a5f38a8acb8959bc7f26a3c3f0f851f442fd3749e46ccbc28debe32cdd05d949e72d1efc8ae071fd7f5307c6eca2730c6ac5)
(br 175
(pk 9 44 0x638fa4c9a6953beca6db7a9b50a37116ef6159731bedda31d8263c598dff7a2373641f14aaec1157d9b75e01964a6f52ceab5b88df6f541b542b1b34411a0c9a5310964daed7dfe88be894253287d1b29a14998f4ee6d49e8f7a295ab66f88ca098c9a11f179e232d5bbec6e1f945768abb2a5dea43d1e2d31cee0496a74d1cf5ad51a34c61fbd48dfb8d65313bb47bc2824ee430f988b49b82fb21e8747bd5da2716824543b5bcc90f5d99a8356b2ccee2756d4e3fbb4ca4cbd640f67e689e4e29d645a91d2d549cb7e5984f7474a89f6d8553e827050798c42f508e3f1acda3efde2aecadc5a1dd585946c9b8237264543f066ec8775712b8503fde8fac113aea69aec6e23256450699aad99533c6d709921f98cd40a8ff854d5f1bbe8376455269a36bb7fcf58a89f43d903c7c94149e8f29b557a994da8d6fd3aec8392a673650798ccd56c422d11bfb1445aff1b08bd5da6d2f68d499a56ef729b54dec51fc3e37c3bec7a84a1d56fccdf2e47f00ca643a8a3e77644cffd878d6bb1388cab9a61542b0fc2a7d5ec4494d948248267c38f43f1adeac8a2b8af34a3d7cc427755e27c46b74ae15c33285af562bec123fa075fd31afab37be360683cd102934d31bc3e5ace4462146bd47d090b4cad7bd4d44e773b44b824aecec3)
(pk 8 41 0x98d7eb2efb63888aefc836f54ac465a9b73c4ec5571fc6e8d8111ba36e856f465aea5aab635a75577a4b2c89b6fe3e93c0abb29af6f70ce0ceaa4b35d9c6537e46ee9c7853fd438fe95a3e1eed34ace055f68e55762377bc5103a0d56d56789d63b3d8e09b4cf01bdc0a164db8e3743c79faa64681c6a375d8ae233bbd43394d3b1b07edd40b7c83346693029bc2b369f491570be3345bf7651a5309fb129b1c3e7d67a056481e409f4544460b12987cfb3e84de4a5f7e5279477e6bb65c4e8f6fc46cf039be8311e99280adfc44d15d5d91fc5a8d8b6f8d6f48dadebcb16c7ce302bdd7660855168d311bc7bb567349cb039084afd4ae158a23f045a5cbdcb38f9c545428946b74d7b5db15dafb652feed299dc5a2142995fac3)))))))
(br 192
(br 100
(br 98
(pk 8 37 0x5556505b0da06946a8de4ae97e5819665a80687b943f02b515bb14c5ea2bc26c70abec39cbfed6e3d298fedf814b2156d9fe2d60aef43987362eb66d74690d5a9b7c6db09eef9257b7687d0349c92c5d6cc864b5ef550f18fdb99a4f17505c58bae50f85eea856cfc68e4e451546d55de972cb9bebd8f55aa74390be61966e76da1e53a37a293d4bbd41a403f4a9dce1faf6c5d08f93c6be6872f2c7ab7099b56b1440b3632ce47aa36ccd74961f9a2878dc279b5549ff6ccd9908e97e426e76bcbc17a6d16efb3dcd41b0595ca5a33deba341accc2f6ebb34aae6b4f8f932863dd42db35dfd7d)
(br 126
(br 170
(pk 8 39 0xc45a4909f1ebb56e253287e2adc9e40ac70558e87038b7046b98a9d6e7d38bf59c88c5abd0be7fc3bde5ae103a64a387e216e5df7e591029e447329c9cf40d7297edd0753f82d621fbddb79ea8d4b884cfa730ceead8144abbc7ff0574b72e53285f488d53eadc87597c30ef5c293d327100f6f97e6359be7902986653baeaa964427af6a717565a1df9b72a8d27986054826566885f943c3f0c8b6ce03ab799999aef8f)
(br 104
(pk 5 19 0x182c711b7e692187d56d7419f40fbe8c8f4ee51d6eed1f299)
(br 158
(pk 7 36 0x458956582d1e8d03d84c32db7d341666ed00f0ef3650e59fb17b9bebb30c0ad19ddf9925f6bbd8e43328f546b05b346c3f77df4bf23533da6c96ac0df6836f95d9b5778b2ddf62d9aed779ddb6f54ac1b32964daad46f1d27814c18730d740cb045b16fb1f2a8d9fa1ca670be6d02d3a60e7ae17e6ba287ab5a3066b5a6cda2665af259fa670bf0ef2d91175a32fc926d56e384c99b7e7)
(pk 9 50 0x459da9d3b52b62bbe83479660d87e134cb52590fe3807a4f7c6b58a97357541aab68c92532746cd8b9d1f8e01ec53c8a95587cd947b60659aecd24cdee5341d38f5aa3887e957db5516432fcda01e9d7c6a8d578f454a0d29b4649d730dca62af67111ea71f00d0353601666655d67256eb58d6537d475eaf8cb201eabcbf5598617da341a6d72924b7f442fc8151b3b9998953a2977de910a34a613c3f56d8a8d9fe2b75d243edb03f4f1e05366653fddfed0bf824d876b104585d9648a3c6b5520cd278f913e3a97eb741ae736b66d3e2858253328abe31d69d474f2a5de943f5d519c6a702fe9fee57abe8855a32058b49973895757d97e055063d2d4cb1df79e9d4775d51bd22d8d671b46c102bb61d9fb7235ed9b5d4edb349ff70ca61f97e870ef1ad33bd5f194737d6b4740af7248fad7ed796e852798663a0d6d1f2ba462ed652ca2ff42e5aefae70996ae1aea9903b66f762bd40a0a5fedda297d43b129ade6cbe4c30fc65df3b89445b12987dae87087221735af06999bfebb7c67fb74e4a068d65ab3f62e852f9865f924d763f6a4f77adc8647ca9777daa8150eb93baaf14e080cbd11f2016bc554a6efaaf3354bb522bcff9c962233cb031e924da7756bd58efad743c6dcaba2ddae0156e0833342abc57aad1e2d1d116da915d9153bb6ef))))
(br 86
(br 82
(pk 8 30 0x6fc5ac79b21854f51bb3da7cff1fcf1a1ec756df90bee1b5e2f3fe6523a1fce39b30dd93cbd6cf6a15d65f2905709dd2fa06b5c4a4e5c37ab221fbf5af5d0ef1aacf30d4b84f7a45e9b77c02c7128a70aae5a9638bece17c7b65b0419769358ed7568bd9e5f22a46b49e2536bd4933146ecec8ae877dd5f429ecb59d365d46c643bd3384f3fc7ab117b5d36ed32e9b1947854a6f3c573bb5113f38019b5ce8f29a6deb7abeb0c19bf2877baef5d8e7fd538651b439fe5a0bdf486f2dfa2d6535)
(pk 9 36 0x4ad0e4b46d6b06daf3fe0ceb8f4022e4e373aaf47965751ea6daf6e5e959df1b7e879682d43a06b72dd1ad3b2e4e58e19259c4f19ff38ecb49e07d0f6717b5daf1e92a77b22530bebbc1932a9d76e19b6bbcc360a56b2c92871a4c465cd236fb569b2e6b7492936bc51259b42f38671768bdf4ee055b8c8439d5baae1f339b6a49a049b6c6e52289a58399972217d46aaf46257aa1ddf3b89cd97baec542f734526d53895eb9e1f852c749eecab6870a865a369f0fc0ebbc9a2baddee713292ece3e4cf07ddafa0cdeebe6dd15277138f4571bbed673ec860cbd4517d066efb0302b3c3ab0cee2197bcb9b356ecd574f20392dfbe8bc7a2dd7195dec14da4f7adeafcd761fb3dba8730cbd77c426fbfe07d91334c31393370c6b40d15d1edf8c80300894bd762d7b8248cbeaac312f081b22716bd1e8d43aa9314a8d6f4b7e3259bd6bb5585e8f619a97a211f51f9e254eebbbe3d4334e3e99e7d2f607aedf9a35b6a70abeda8b2ec56b3338f0c45e1f7ded0c4bc5729b5c4ef767864d33a87e70cce6d1acf0fa568f515a8adcf2725d0ad68cc4f8365909e4310bd2016a5818f5f4d2d7c7b2d3385c864a68d43e664adea87155c2795dec12f910b3c4687d8ee755e4d4393696687ccc1b7aa9dae21625ebbeb2c00662e7b2ddf55534103dba14ef1baaf41a015ca4f346e1d5966db15c9295bdc3f3689d77a1ece718f901a1b2e4deac173925df5ca56fab77b8c33e4199667fcda8713a554ef5de2b94dae6c864d4b2ba3746a28a74ffb3577bbe71988f915c425e965af65fd))
(br 186
(pk 9 44 0x5eed7d6a556134ac9c92457bec7d0997e2b89cc31936a1c034e4a5f7646e32b3c468e83ae13442a87b464d855aec138d1e8d8dc9a4dab732d3eeca568eb3ce25b9c5aa2d00b7e48aac9602d71d734a19725faaca6b76fdceb3975eb36bb51e3d765f42ebbde75393217bb5f5be440d2b2cc5151556d44c312da8c3b2ee2f2d6f3615356388e0572adeb4dd3af9b515ade91d45126ae6ce07b37dffb5299cdadd3c65300a568f34a8ac13fed78f4e35b92ef6d184b1a9c4c3437bb3d325d03e296e4bc33c90e372fc751ebb5aa5316add1aa7087d9eb975674aaf2d579c632cda8f137b5758944fbd61315d4ec300aac03e32ed31e1b051a994ad1ee2253346b8865e1159cf0ce37e62841b558b415286c440d2a967cf7acb2370668f1ed96bac020fa4f32aea397d0bd9e921541a794abb259d0ee7178066d479cfda2d9bee681421f7ac14e84d33b1d911060543dceabd8eb700965b765d9c258f7d7fe150645ea730c0a01a2a4df139e4b30aa67098f52b2c80583362e44a669a0bd67fd9136b517423a4512cd33ad6abd208f52b30c02ffdae1513adc9246d18cd6459506dec4d9868309a1d9e99056e2b841b1ac2a5902806cb4ac4a23a3a652ee2feb947f1067d2d468950ec73b34e373b9a2c159d1e4b63)
(br 176
(pk 9 51 0x6d77c4aed11a0d1ef56455aad8994d47b5e372f42a9558226c1bd651d56624888d75b159fa0d03ab6f5392ad2d7b8fe32c4e2cfda8f04f4ea64a65eb2e4fc517ad035b623bedae59a33152836eb058e7fcf7b715c2615478eb28e235d6837f5f9129c9e73b8842f108a5ce3fd3982ff72805cd69f46dffaef2345e3d5bb5c2acf268647e8645ee35a3bbe7fcc533bd1735b36eab6e529815f4d738cfe1b94c3e5cb5d8e436a934c453e08643e997e84fae57cdca61b3c190184c194d5a3bd1065aeb3bf49a2962ad7a8c4bca6fa255df160af14644daad98b05f5ae153923e4d963b156e4d8d9ce0e2ce37568af12a9d36f5135328b7fef52662bc2b46dd967e5e38e7aacf262dd56ce4beb9dbe57638ab69bb75de6a35c262b6cd6ebbf5eba6398addae7d26ae90a871a698b5db66d5dea75d9a8dd20b5ec64b)
(pk 9 52 0x623d5e9558b516c50e61b1c5e17a2c6a93ce9051ebbcc6dc8fe7fdcabb3fc96174c716fd7e16f936520b3f299c93baed81a1d77b7e27258fe23b1430c99ae8baba856d9fe8fbffbf2bbdbf392ad06492c66c92d8b82c883d9d22c5a633272465a9daac71b88c0a4fe2bdaaf502c5beaac5edb90dbf0fc97361a5ca4b319766f863fd65b66a28381da998b195d3192df92487e95895f50e285766c89dee075593506a28ab9a04ca6b776988b5c403533bcb5d25a9b2773ca0d72a8aa703a2ce181dce9b099e5d92587e268b5fa3d71a2d8ac3559c31966d6064cc5700db3334c4bf7922849109e158975d422bf25985527836a2aac6e773fc96e57ac5ae753a6c6ac58cb0aa56488a4228a10fc96ffd1af597ee7607be31d6abd9cb72384e4b0326693dca5abb2dfa6cda86ad9e422ecb6ccba598c8c71e7247c9fee53344fa560d84556c964d050863d4db887e05257a84337f5d818b66d73b9a7698cc4f22ba0d6cd565351581b94278366d7ab9ff42e465ce4b2d392ad97be9ac746b6ea36b38254d864a57622d0e29b2f9cd043bde483314295365e9108f42fb6da363aef4ac366f513e054792522fa6915d8aed1aa996fddad7beda34689aef4e25c98b7e3859144f9a5af34146a55069ab0533ae1606214ebeeb8330be235883337cd0966bb12add8e8346663eba4f5ac3eddafa191aa2ece9299da93696e1f35d8fda0d83ff4aeb5d83341a9539295ebd2aae9e70678729c9a2ba3daf1e90c2700a3ec143a65eef8d7484515d4ebd89cd442c555a0d9e235deb89f0bec3236effd1affbca0a464c343b1dfe43a5e5ddf))))))
(br 92
(br 159
(pk 8 41 0x53bded99337ab95820c46e29458acf0b7c9dcd953aaf6bb66bab2c01575316717d9b2ef5c359693d2b2f4e4bdee35d6bb3e162d193684f1bd1b468b4e607182c64e68d5d37245b37ebe9516444acf1748cdae531bb7335dbd6256c495ecd76597a25a9a0bdce6d3e0da77966955df43b728354ad1bd44a5e85f0faef95114bf3439336d836c10ad2bccd3bd1a252f54a206597b815268e5764e5b35d67e5356b3e13d162cec10c9cd563aa55c378832e35db3f2d5af7bb6cbd77a15e8d659b4ed78a656b60856f4b9abdacb1fce6e82d70a3439468dcdf09b7e3a9bd9e0c9cc2b67bf4cf3e856d4aafb2cd94ad9f6cdaed7bc589b50e2509f998b59afc9dc3f72f3aef)
(br 170
(pk 7 32 0x1767d169b7d3207aea1f83669538975c2af628745dfce6e19651a27ca66cb5d575960cb5da936b220cdde78570b3f0bea729aaead43b34e377d56b7039a44af11aff13160f4d675d3bbf28f26b33)
(br 158
(pk 9 43 0x2ae95894cd2e85969122dfee8253ecfcd0557966fca4ce49be2697e2a3ab147881bdc5123d57370ef5ac0a071eb04eeb720d46ce2b77d8eaed56aea6736a4f168cbbec70fa6f67a76cb4ce8352b645060734beda346ce3768fe1887cdf0abf46eb2d1b5d4de16724b2baa8cb549e78cf225ccd325ecf555871ae8dd163f452933fd8895e23721ab403c72cc279166f56e081554be9640eb2c3fcf1a56e185f4ce0d96442c55a8d596325eaf616a8d9f96afcb2293db37b85683e75da1c0cd8bb2d8a3cdadf9bebbc3bc03d27ad6cfce4b3ee6bbebb4c8f4755b90da346d999dc2af149b58aef43c58c77d8dbe3392bb3bbb47f5d33321d8ec137d321f1032cd36bacfde4a4f644da07dbf499f576ae2102b3e13df916856df9389b5bf0b63b05b31485f6e87c5ac440c28d6b7e693c51029bef17966cd4b9a51adfbee4cd059109f17cfd3)
(br 178
(br 161
(pk 8 37 0xfb55fa8b4d9369914251d82784d9119cc75299d378bde8d9bc2b5387e256f109bf4579666977a211552f8f955cf1b5170cde15965750ff469b182160fe2aa55d34c90dfab76cd3384f9cf2590ef5694d4e27f3352bd4a5930cd0b066542cfd4adf87e3a8a565aae536aae52fef78562be2d3229fab662afac56b49e6d05215bfb3f5dea73b9b75c60989653a5346df6689b42a435ded76d84efefd67ef155ce617d4e4c9fdceb7054153d149bea738addaa1602dd33fa65aad30e07cc5aedd4ab66e75961fb5ef52f4e2797d4e81d0ef7126294396628a55a938cb6016ab057cde26fdaa790b73b508e16f967ed755c22b790c46154958a5829b6ab9b326e3e8eb6a4d2d54228af1ea1df859fb72e6a4f099b4a6fb4c8ae9d52855ae3702ecb55e5aaef7bb943f4d)
(pk 9 48 0x4a0de7367a75ef77c42e68942c99a95887385aaf6bd8b5c0a836a9646e9952e665f2770fd91165e90f82f5bee1a2c2a66c39ef158d61fb9a93645ced182c9403d3bd4adb5b976018b6d9b1d2a0cf3297d06254e964be4f2734827ff689b8b2cbeb94159b2adb9aba84c1668bff2cd33884576a9fe27c3e930df9f99ae89560184d2a9b153cb94e68cc021285b0ac521f49a2c0366bea74b25f29054ac4a677094df45aed32f8ca8a945146f5efe1164ac58ea713e217356b16d5b3fd263fb331f29d52ebb7b8a5df29852b75fd7627ca6c7666938d97f1f21c04eedb72b3f49e1f8c5ca8debbb7a67bcb2c8a6e085f6a5f6f51182b08d5dc387c16b77ba55bd2782e5029a2f53b94d06fb6b93a8722d4eb72194e6cb30fbefa6d4a949a37bbd2b346b2daf18b95af5d4a65ca1f9c754721de78d4a4d18b5ef70289f4a8ead70a8040326a393c9c906d27a6740d6cd2b6e5f6534396565e66210fc2bfd))
(pk 9 41 0x4ebec3f678eb13edfb13b46442cfc0a69499340aa4d8e99479ff2cd3bc0a534eb6cda23459f09b2a506c254ac2af8c9c9416fd1a27c5259a94468b108551d6cdbf934d2116e9b33ed09f82cf369f0a3ca85df11836a5d1987efb109352b7d67e47bec6506eb99160894db7d3488dea2b865758d1c26050fab390cdfd919585f2997f2d517d341acfc36f1d0ed767a641b52e5d9f4ea6c326b8ceef90fe97a8d1cd15ad20964cd27e33d3f14aaeab0996427bd4339b47af6be85f3488c68e8cd1caeddf4be737a59f0fdd3c8a0d17f119f71c332b5d7af10f389a38d99855da19067d5f4b33642b67c666194585f4ef4ceabd54bc5aec1e197a33dea35af7debdec8f4d5766aed06b3f10d39562fe25875d68cd1e082593d5f532dfb6c9d3ebede4b4f9f0a0cf1a77884527fc2b2e5326c95177d0e4036fc476dbff66a4d9f85f33e1596816bb45233ae733625365ce9aec237385fc2ad162c2a591d6ab7d5da34d967edf8564d625377d27b3e3b6adb6cf45a3c5a2c8f45b266cb9ccf6f3a63d4ab9c5a6f0b67e74f2e1500f269a56f0e0fdaf498b56efc2cfcd22302d35bf19ad7a56faffcbfaae991e8aaeb0e2b77d854dec40ab9191769973804a77f25d713ef13d5bf4e99a116c5ae1f7de9903d1ec2b666cfa0c666c79d76cfe9ecb68c0ffda29498b4de3235efeefa3debceb585f789e36a576014ace30dca6bb41b3d26c16b8b6ef538a673419f5ce8f678a45a5de9376e0b7e056a4eef17e56e1fa564ae9d9ff4c9bcaad)))))
(br 109
(pk 0 0 0x0)
(br 98
(pk 0 0 0x0)
(br 216
(pk 0 0 0x0)
(br 212
(pk 9 40 0x3223711ba6b756c7fdd1f43e6213c5f5713bd42607109ae6fbf8067f9dc9cbc51a17c1f05ad70caa3713c201edc8af02b9abb41dde01a882bad2faaf6a45b09e6d0fc466188fccd5749644d2ecbc55ac50be96efb9431dbe8b4e804de32a6b393455b1aefec89a4c50185f6667f92409506805b68309aacff64599eedfc9224b336d87fa617cd2abc38dc3f3744a1f6ba4d8b94034cccc452264d551bc930cb21f97ef7aae73109d34ce0aef2f5ea623e952ccda13704c5d34d83b375df260079989c3f15edf8366666a9def45779b5ead749218231aa1c524d01a5516f44d952e25c4edcaaf0981da46f6d9823ebbcbd0ad3bc4f8a4ca3ade913b95b93694c9336b04cad21f965afaf191af058c87f3e9cd56c16355d8b25207365b3c8bd1344b376595c337b6c6b62b52620df2726f2d8dc0673ccc4a4cebb94bc17a4d0e17cbf7fcff0fa1ca6740d365565eb1deb67894dabbcc1bfa77b15061e492324ca1c2d988a4651cadc229b41799a77bc44af55d88726b5d77929b599bec32adbf85fdd4b5d033d332bbe4b0735f722732fd94248dc06c88b6c7ccde887ebb1658fd336894494b43ae8b6ce124167fa56fa6929a1c5e724cd7bcc32b432bac75d83e931788cd079131639cdea6c81d9f876ef4a0804515d97e693fd757b3ba4f47b28b42f46b1d0e6916ceef16db2294cc582c5124b59756d9e61816b141934c3438647df69b29bff33a7)
(br 177
(pk 0 0 0x0)
(br 204
(br 190
(pk 7 27 0xab8c46f7f48263bd293199926fee7788a2691a9f475b721589f00f06856ccc9bda9042faae9372806e0852dc972bf94dea59925a844faaf7285f769a224e0b6c293e8ddb6355d5e976b78a293269646461ebae832dd10f823767a3c7f788a43e62379f4b5a94cdfd2f924d776806f1310f9258f99a4134a5acb)
(br 178
(br 60
(pk 8 33 0x6531ba1cc51a17f3aeb70c9cb1c3f4adae2652b3119369a5eb5de930eda34b365df6cde2b2c1ab15c321a56d725b46c33cd8e370fe468e849fbf74de43789b5eb418dda37d345b3767337291a01bff0c46582d99b577aeb4bebb344e4804a0bb2254187661b5ca4a384d940fcb9129ff4746b78a743b7ba2c035ca63c11b8d44a4b36451ac659862b9e60dad6f17a90d264b7ba751673364c6e56e44e6d0ec4f94c6577932733e806a5f6fc4bb6cca2711b72792e4c6374987cb787676c5b95d913e6b7f)
(br 186
(pk 8 32 0x2689c93daba965b6932f0070eb84a6d734459620dbb209e7528c86c10f8ff99ac475bbe6d439641b439499e628adf9c1e52c325e1f29b5c7f236790f064ce392b31788526f68c16c13fa3911aeaab1459ed777cda837d1f7a66782f19d0e4526d7d2d449bee3851935709a21de505b6831ebedae59fd0b6c76281cde61ba6872487cb3144628737924510fba08cbbe536b9412c84ec72a25c8a2efa0c9f9f4a0bb227c9acf03a336b94cb3b906ecb6cc4d43965a84915709a225dd96fde89511d211527a672cdb607739b2dc89f3689ca62a486189350ee23e5bf13e3ac4ed98dd6ff68069cdb9c1bf838979ff14a0d41965aebfb1dbeca7392d827bd8a996f9144a61f1977d06876cccd5fcda6537)
(pk 9 41 0x6ab6d825043f09a56b721a0c033692db37887c1ff7bd65feb11ba3562296df69b2ef45103a0db3789fa4e70435789be1cdbce530f532835fa135b934d4b136922aef466c0ccd7bb465eb54a67934b74166cbbd4ce39d27f7be297c9cb861fb6695b5c3b58afb378dc2fda6565a941466834d4f2dd472ec97affbff77a9de99d03492f14b59632e51f46abb6cc191787c0e522bc26314d8bc6a16b76bb289b768f5f68d268366194cd5e2db248c43e876e8d5ca2318cdc9a271beed708150653bbcfae70922973e387c9a62db7296637bb49a0b03b443fe6f92bb4966889d0353251cd972a4cde49739abbd70c81a6573a4c3e496d97a4dd983514402c7254998d76ed10edf46b3d064d4c9da62f4c594c0f068061d68b99d035ef3d2292ca4c3fb317fcfba01b826ea6402d1a4d3a3e4a8bd4c6db07d26d95de234ce18a1dc4e6f57916452dd2f5ced19cc467d00d7da4c93dadc89c4fb94da0fa98cdfc7a89dbf0ec3f7bc033988c0e952ccb96aadca6320571963c58fe6fb9c19bbe0dacb1ecda0daecf249cffbd3)))
(br 202
(pk 8 32 0x6fabbd6994d98615bb42f6be66bace60da7784d062d62af64918fb6356a5e9419f45e63a0d0ee821f34733128078252e5c475b3eb73fe3a60b67cff9bc6ad3e8e47445548619c037195b40ca88763ffda296a5b62c9f576d4403d758a4d22317bf3059e16fc2fb3e5a27065a415cb66abc9fb52cf99a7ff33620b2ffa55e96eaacb5119a806aeb6065ebd100f7fe1f4ea0cdca4d9f04e2aaad263524555500f11f39a279514c7493c21f283998561187d1d0593f6284f33c4e0be98e26eb15455b9ff0f8672e7a6d3e41beb40c27caddf0ad88319376b8893cf14bb5b6b70cf4d75bff0ac1abeba6cf62b726188c9a2a4f23d5146e6898941ccd9f8371e1dbd362b584f06c92290ac975ff40e530d51e375585516a0d5a6218e2d5b8eac5da195937fa681a6926b189f)
(pk 9 43 0x904941bacfbfec11974d8ecf128b50fae7319f7ffdac130427c3aec5bce5bbfff5c8bd1272d49828346abbefe6c982e9bf45fca2ef3eb75ae2f11b3e195d6fca5f282c5348b4c3515ff0be960caef6e87d6e8c8b46e6967aefdb7e6f4a7784d6effd0ec140d3645b00d06ecaae1db1d7f4db94bbfa64d6305ac5378d52231a56e743bb52da063acf099aefbdd36165cfae0e8e4262d9a4b91b806ffdfabfe6630c32bf84f148677a40a5aac7accd155c474693f13aaf6d867629056b334b26d3dd0615b3e1930def118153268a4ce66d13f6924cccbd0681f14a3526c766681aabda90ce6d7195a741f2ca0c9a23c7d1a2d9658bf377d2083659a06a33029a53a6d608dc5a2f49926ef5d65046d76b1d571f5cef4bb56e1ff4deb5d4475ed821daf48679d1989f3c8f54543947b282430f965c7331de8d5c4cf1190cabbed8e19d826d09efa23bb4bd8b1385a6e6ca75998051559f36bf09e14be3e5be454bf30ec4777abd8d4461fb5514b1d8261a333e15d89c6e598369d393cf975d6490e9b3d8f1ea299a275de8d7111c6e2f11caddf41bae73b747f77ac73174ce75de51cda8cdf9342599bcc50e5eb40d515565055abb4184f77d8ec15d6156ae1de3e42f9c91afce622f0f8f49a2d1f26899a4fd81a675acb21323c52fb7b8f5eaed70d9fb0302856df865778bdaa37ec85f55b749960b1d9e4db3d2635608bf9cd15da3307c5e9b2d5ed77bd7225dee6baddf78a0dfd1b78ef48b3168faeb344c313bd10289f5ad06a75da530b5db82504fb7f0596f8b46f9109f99b2ecdb9))))
(br 146
(pk 9 37 0x6389a6d3864af8c0a13cfa2dd777c55426d4a6c6512aadf6db0b317d30af36291555bb3f625b80687282a5d2a056a5df28e1556b39a34526d7c65a96b8b5d693c4767e3513f38848b7d81f3fe0b1acadb67c2f2df1b72146b5a3452050086e5a13d1621d777d2798627dee2700d99bc6cb41ad186871c9a873d24d46804032c9ce3fb17e40adb3fd0f16dc84216c4d6cc99b5c42954e23fbff06d578d4030ae2df1917cebaabbf2ccc94e9b5c52013149aef1a9e3faefbf2db1f096b7043c42c9a3711bd149e618a2056bbea650edc90cdae7037993eb337b9344faec178806d1bd5360bfd5defc8c96e234d8babb31666fd596877d806d44d9adc17cefcb53560503865167e8068f9a4f144da23596ad0cbf2f77ab9e64996a98615ab65f81cd4593fc14b10e97a556293fe35398078293d659b57427bf2f57ded3b56e6188d06ad0087c9a7fcfa2d3644e190fa15c5bb5aedb6781c0ace3769b3eab66a43734bd3cbab5c26cba6bafcb3363)
(br 86
(pk 9 34 0x4937c4a4a9c5f65e90c926d09e238ae59568bd2f0472f4bf38bed5b7ef70287627e73a77781d4ea2831fd7d55cca6e8705e62e77d74daaf71be0986bb067539242607349b271438fb6ef5bd45774c7f7343bcb770d0ea5c4713b04bf03bdc5774c13864c677ef9c68df6ba2bba65eb5581aae592fc279d5766098bd249268650ee9aa91254c1b7e576b2dfe37c3c3675eb03cdad552ebb26a540a2b89cbf7b9b2dfa1d8207371b4b24937c6eab09e61bde2fbbe6c5bbe8dd5bae7965e85bb1cdadb62d76443b30dee13d0fce6fbcb13b03ffdf90fbce6f9471e935e59c43bab877815ef5ec5d13e5425e84f6fd4515c709864d53f0c14bb575ae657a84c3b43aa938885d33a7577e565bfdaa26def6bbe9b81c550e9d9d0e0ea87cccbf36bdd2f88e93c426194da3647f53384f1892567c1e718ebbde70e8afc804f1655db031eb54ccd65bfd778df3c39a6cbd77ab61778bd75358699df92caa934876ab9f5f61de2482ac19bbd53927332fb2ece28bf35da0d49e3e55713876f7364c35b9ebf69debbcca2eb8877a6700fe8fe3fd56d58735)
(br 126
(pk 8 24 0x3f4a66538665d70ef20781475a75a316cc75d6e59107fbbcba0ba0f06134cc38e94e9f46531ebb7c87639f5f60988d32fb68d8accd91299b7f56b138525eb226d2fc262724b7e2d197e455eadf73112e092bd7182bafd645df651aead3fe0e1fdfb5ac1b09bcb4c94d2a51f1cfa2d0cdb81f9c5eaa9596ff01d9ea77e6be6a8c0adfbde6d6450efb7b982cf6b9eac167a0d4aa7f97e99629481433ce082c0c61a4ce67f9ff0388cb470c8c9bd57e6a8d7ccdafc8975ecd2f78942aa0cdf6fcf25f9c40afa138b)
(pk 9 34 0x7a1f7dbb4ffae112ed453bd2085509b3e8309ec1342bb2a36063dd993900c531eb059e35419fe17aef311fdf6131455b4e9b5eaef432e6c73649fb86d70bc2f26988dd3246e69b63435e4cff31c17a991191eab429a70be2f7d0fa6ec76084e627fcbdb7ce18782f55d803bbc2607757194c89ca76ebabd83559db373b46629b3e9b4bc00d74ff2fc0e435bab46e625955dcf82fc8ad87c51735dddfdf0e6ffa2c9c9e31b8bf2eb5d915de3fadd8bb373928ffadc4f868dcd6b911443b4c90ce283409e5d739c5f56efb5583ed7738e29bb7367bd3ca0d49fb377ff42f1338df5c46e73cbbe8342f9a42693ce6b76dbdff5758f9218fea7629fe5a305ccfa28b1c4d63db9b24fdaec63ffc51b8b4e61302a1c9ab71fc5d629ff12b4619063cec7271bbb56e353987cff788b42d0f1ab69d39bb56b6a4dbce5e5975a28835737b9b85d2f93c7aa2b6c1b68ece2492bec7fef48ce273b5c1ffd6d779ce625ed4411184d5a6cd95bf13b32c5190650f4e768b432877f9e59f1fd863139934030b4d25e1147aa29b492256fda90c4925db3fe8a202bc977a234692452e753f68e7f6043ba7f4ca0cf86d3e7fc0a491fdcdbdb46fa63ccd57884cf2a227569818f4ff9fde88eacfcbd3645156dce6d5de458fe7d5d6e85bf138fa3f964640e6c95bcebb16ecda324a1c3eb9cbf13bef66d3e7fc9279a551d427bff43972a7fd55e0acc316aac9a7d631f582871d4ca0c8950ec11b88c4fab6c57684399639ccca8d3e8209e63ab3d0ebb910f426a711b3d2b43b667f31e67ef))))))))))))
(br 152
(br 178
(br 220
(br 108
(pk 9 36 0x1f702db1797447555b11d124bb202d4e056a24cc52db729b42ac0e792284543c6b0aa0d32350f50b4bedc8179e6f41a1e2e95beda915c26d98f521a70fd62f15694c2eed3c2ec87e0410d38ea2f02a95912a115232c99bf502ecbcb12e73499be79abe1cc5c541f1d42aa6f3c2c7a9c42cd79df53396ad503a1d7795600b52e394cd88d061584c21d76155b6af9f30b43dacb4ac9c81d77814e5b7e23cf5c27921eb5ca638550af5c9afb3ec92ed139e5ae15b95bf5288cd4f4a1e3e6957d398569c65a643e2ed9f26731d5ce830aa2940f9f8e72cfa1ea55eeadadcc5760b324b50aa95e2233c81cd45efe738dc5f8dcf37e9aad70ba6c1f3fd8a1ca4f7aab42d51935f5328726c9293d916dbd17e113e48a72c1b1450ed71d2277b815323d14978217898c09c49a9ec4e373fda33655b49eb2d0f03839b46df8ab6c14262f4e9885aef5319)
(pk 9 51 0x53865fa3717bbe7141a256aabe9ed4a875d9bc42168e986f7affa31675ff46c8a955aba55f792ecb144ee19872f9cb5960a88c4a8e8f4c32a10be99db9764e2e5272ef89d0614e04c359ddf76b5d767146ccb1d9f9a6238dd9e097299b4d225028a66c191094ca51190d32c50e581b7e5f8f527bbe6192793914d9c53cf8b5c2239a6fae6aef029f7aa77d1788732f45a7c475469ed9fbb2e697e115a937a675bd40d4aa55324bd62bde8343b1c7d4e5f9b66210be6caef6daee063648a36b5db6fd18a4d5b196e533a565e96a8773577c3ccf4adcd40bc9596cfcb530c2aa555b138321343a3664e68319ec42ece4c947b3968351b282b2d5b119330aa7fcdaed68181ede4851a5668a4f64507814e6c0c755ac7ae50fb5d3201854154a8f4266d4d90dcaad3ca36711967ee6986f17d3cefe2b0fa3d09b882dcee19fe692e5b34abf5df02efd5dec78e9a67e87d76f2d5ac70b24577e5f56c1753b1c38e9d32fa545b95acd370cd293cffbbefb59dfa2b6294c5e6a7846b))
(br 182
(pk 0 0 0x0)
(br 212
(br 146
(pk 8 32 0x22135d95159672cb97a40edb0a71e0138d260daecb2257ba0d5b36b6def596071ae3a2c368068f57d6e9341b33dd528007de07cf4d94f334ce9deb767e25d3a953fe593689b4ef7747b33393e2019c732491acd10a60e1d5339e99db9388336b8f99e303957d0e231d28f1f7335d8067a456226663aa058ead5d986997bdbc27e23268f536eeccd066f498a80e118567d40d1e9e26d77379e9ccd7668fad6b1d26bab4faccde40757c2b11bd261c9a95ef352f45c0a96cf2199828bcd9c5ef03bf08ea271e5ae159a9862b836431ff3b81d4a811d2f489c472185665ee1bb782a265e8230edb0990aa810384733134267d350ef7a41b3fea72f5165b5336ca4643d5db6613258e96d817564334c6e5ebde6f0294b8749829f58b6a6fcc4f88cc3529dc29f88b9a7368b6a6ef)
(pk 9 35 0x192f18105816f10fbd66f4c9b40b1ba98cf932947b722ed49dcff7a556d9885ae0f37abd302c46a11258a5e2831acd13fdaeafd380b3ab5d4e1f4cd9c3d6013cbc54a99ad37924afd3a673425044e7981d916ccb95db6cbc6f4ceba3d06689fe5b895aef4a3d77acb37bc459d353abb418a59e8f7bc6a6d37b5e4db9139a27f8b87f8bd2e1c6b6197e150de5b3490c922bcf30fb5db33c8d2378840362795de14c2e057d26b662f14cdb6e94c359c2f10a6d1981ede4b7e59867298eb06d6b47989c5ee5fb5d77a1c99b6ce716374e33fdb62138cd91ede35b5c3e3e9dc428f0287c78f34c43f6a2816fc262adc8d47adb5688858b58a6b51e9337a5f269ba2635950aef40d4ce7989c3bd579a2d987c42f481c16db1afbc640778d6133241050357577df98aab5ce2e6ad64d398fadd1aaac523c88b523a64d1ecbd2ce5b6d6e799fe1547a0c5da64c3368b68f144a765a94def78d4220b6da2f24cd3658eb27281a7fce3249fed747a0df42f2f903d8cb4ad068eb3fc4b89cff85486c55bad6ad5da0dcc5d0e216cc6ebe8555f1a46a431481c9a7bc5b6f97a56581d6e216234c380bdd370bb6e6df85a7dae056e480a239a4f31190f74a8b391e89dee87764ff59c6aaf8d6156dadc0eb2e64098adbcd102c269b0bc1c758e11381cb727f9666d596f74aa3db6b72e88bab447b6d026fbcb3bb52070b89dee6f0b4ca95f85749a2a8cdaad2fc2be688c159c5e5a8422a1c446733))
(br 66
(pk 0 0 0x0)
(br 158
(pk 4 11 0xd16fa19038d55a5eab6bbdd)
(pk 9 43 0x590b8c0313bd4a6ad3fd1a688177e8644eab71e663e5aaaef45ab65685ccccff1ea4c640f690527bff77c428311c6e61b3c9b68d9e29d885d9f16688f97d0c43299769a0bd1482385079cb5ad75ba1266c89de2dffbd2b852b34527bdd9fa1d766188e5edfd778acf08d6d7039b405d6c70cc599bd2f75d81cb513b3d77a557f792fcd068561de2eab15ceed9bedfadc84d8a2b63accc65c66ae68cf3e9feab1aab6904914f2b85b97ad6e05ccdb345ee96e7729f3ca79b31d4a62bad70aaa8e8a566fb72bb3bbb21156e7318e2b8a908be21584c6eab6cf3c2a994180ffc5eb02a8dd95babe492455d69d3c297c6b4ac6edcb467fa1e5382a8aa4f378a977a25ca384cdf2cbd21f4e8750fe7bd11bd44157da93451a8e93302fe2c419a5f4aa16fa1266216f717742a8c19bcb0be130ada889d6e95b722baeceed9becd41547417fbce99cb56a8ee0d416ff8dcc4e5a553444fabe733b9c6fa0cc02c088c67fa46e9b2cb5c4d988ce46f450685ae1023ad859a8334aa5e5a96e4eab7be66075de871327d046bd6a8daa996ebbd0753f15d9c67d9b2f969f0660db5c463b9b492e75da4c542b5de836392615167c403d33ba3a778de9cb6baef16d8e23cf1f5a0672d77adc468354a15a1cb54dabe719a0aa37baec0e95419b5cd46f29b1174ac262115d5621c1d8ea50ac3f409f4573cbbd2940ef4e78de8335c29550f4adda3d38e5a806173686729b14cefb6baeced438a9cba7bf93a4d8bca60efc217da7dd0aef06c54b461f9c953964bd7a85e8b66f8715066796aa39c99325362231a89e54b999bbec87afe2a52ae68878aa6c15d0bd4f0b5df4d45343d7d8718fd99beaef15c46272a2e85ea4d351911))))))
(br 174
(pk 9 47 0x1ff552250fcd3474e368daf515ffb14a38d5f66c8d6bb77d0783f68c4e99243a34a6db4752235a95bf52e230be6d3e8889db93079d76b755ef10b3c2fcb2e6196a4372a6d51bff1359f9a217788a45c5dafcc7affdaf7e4dee730d4a0b3c2dcbc5766a78cbd34c6f7f67c4db3c7d4188d0e4af2403cd939aac9159fbf2aa45b13a0688eed09b954577ce59037f5d6fcdff9a2dca5f1ad8a8e8b417aff7976db14ee99e154463e98295865b97fddf4ce8f77baf4741635344166322f43b3c462235a55bbe341ebf85e69474cf859c65a8d59ea547b0a8ddae01f38d62d9dd76cbbc58b998253febbddf0b02d827d3fe4d41a1dbb7f46aac1f73cb5eb4689432ba9a91e9b45aad0f9f5ae9de8f62bc0a8d0c889e425150fdde97a158d4926217f3e9a2f709b55bf1a854461fa34bd0b11a58d8deae17aaaf4cb3e8e8b330d778254b79e01d48eb12e4336e35745105bf5ad198e90f8f7d4ceb50bbd419865a8144e197d925da531b8534787cde591b806ed312fda9304e30f9cb16c4f9bedc90c0a8db52f10c89adc4616558a7746b77a618a22d41ddea8c9a7d0a8577f7aa659f277832ed5de870b77d9cbdd3ac76793223bb57794f8a217d9fadcf2591688d1b1e854fa4dbf9241971a4141d2ebcd2058dcde7952b228ae8f16807903d1cadceeabd8e876bcb50a94d26db68d560ce13c6e010c94d4bcef8c4baecda83769a507e66ff59cd73178a6471f3b3e150fa8d4cf3ebca3aec1916a0c0ae8effcf08f9298556e922ab52a8730da7c6b06648b1d766f5baaf23c2a724ded031f20cc6b0ceb740bf32fd1a9d49b1d76abd0e16c55d42fd796ab7a7f90379c4fbe378e6617d3becb)
(br 186
(br 190
(pk 9 36 0x79afedf8a26fed11a33804a601ee8e946a5cee289a4c913a759ca5508a6fa333ff82c8a95aed06d498613c5206e430b03856e36e8c13bea4f0b0300f41e8e93446955ee350acfa7fca6cb8dd5a19596590de026789d827d71ad1c2299215ba65362222e2b63840356acb0146465a56d988d1d11529dc52ef5f68365f5d672ec86691a9bcfa3a45adc9b5329b0c9d34ea0c2b3cb3d764d1b88e074c89d5f01c45d1cda6f62835ee61924028d0e6cc9f403d51992f713e7256e2d65c7d3073d7648a8e54ba3d0e67b0664c18311bec92f7e9ee832946f252b1c2d9aec0c83abe5fadd9e62adc15588982db00bdde4ba15db7e69bed0e2b8ac4d67adc21c68b59734df5208cb1ad76146277b91a16770a81c8d23559a80b7d6fd70db169f42bd73c88a397892551854d955efb41a658f4a2116c271b1bd67c3ea67742b1a9bc22d19a211c1881b396a51d0fa796aadd369934a7e6f13b3e435ad768359eef87d079e7d31e5750c88ecf13a3d07808d33a4ca5f00f1f36f9482cb98922efb510c89c46bb059a40a3526a740548261a0c9a1552bebc425d0ee61fed639914d21dece4d1152e8e3ac28c3e353787d31c74ca74a60109e1f65da856b08a6f8437d6901e0d9fc17d89d174394c02db00ce6c7498b6ab0ff6f38b716b9c2c0ed3ec8ab84b57daed0ec70ace233cf222b7739a8fb560ac22e998a06aea599d37d56a7b1528d94d069da32370fbbeab39765b2fafaf)
(br 202
(br 212
(pk 8 36 0x8f4ea0c86bb089342d3e97e6d67aec7c70836dfa542f57d5a599f51efcc19adeacebb26a559e374ecc9bc6941abf8a5f24668f438bca66785a392f913a7576c503bcc21a74bf678b8333c2955ff9b2689cb11d3d922d989cde9330c3e138a28f49aedee372452f95692261dec6b6d9ba67855028b89d578dcde9546b244d16d8442c0aa2e1959c6e0e3e9bfec266cf7b7d94dba78d3a275b9c5eed9a1c0f5f02d5f088f90ad7ccbf0b446e9addeb4cb3c911f27fdb37db5e15b517d268a82f15abf8a6aaddff9a2ba9c913a1d56618cf116ea54def24f85e93446b13af6c76fd6e168e411075db15e65d86e7d7a4861f4ab6615855e49863a46528d06abbfeb884e613)
(br 204
(pk 9 38 0xced99ff55e87a411bb7b3897bd9922a51807aed0e42a935bd2d4da9040381a8e87cb20888ee77e836dfa6cde997a287b4e8a42b7a40711d6ee77e8bcffbbe3e8dcde110b4be1533e8342a15a74f2ffc4737c22296a4f85264d2c8dde8bf34aabae79ba1478a33a5183a84f41855f4aed6b62a3926a6c0ef44b21577d069e653273a60b1baecdacf77e3c5c9d0645b47b36b15269562872b75fc0bed6711d57f4392985e3a0c5317aad3219c03c9271aea838721e3c2a349e13644f88c22bb4be2db5117947398e9e7d8b8ead1cd34bfb140edd3c2a28af088bd5a97c9b322defe995ed2615269cc279864916d5afa67d76994aab63c5db63e94d7699559a42a3fda017fa5a23ef6c52e5d0bcb08a23b522884f995555c2e8eb5a7556db267b44efb24adc67a0696806277daf6ab4cb1dce20cc5e9e7ed1e94c738b4162343dffa55747629515db66fb14b6d56072cbb42ba889c92504a71e767943fd33758f5a93d06bbe798e20b4791ee57e8bf3c0a4d5d5866a844112d06654506ab56f4b35b9347deaa75ce4d62b79a92450663d0f8d693d0f4e986ad992dc52a6320642ee9c79e17e129bbe7fcb9248320af25e5a3928e93d3afb21805ed0bf01b129f607a3d27bbe359254ba0d5690cf30b5550f81f190b93532432d454c30674785d32810aab52794777dbf41a4d299e40ae5cf7dd7)
(pk 8 37 0x5f85d3672532796a8562777c2687bd8457f03d7c7e80f88de9923ad5afb46806ab4994d8ee9816ab57ce3125a59728e93d915e5bd6d9856730f9515b9bcbf0a9868741b1cd0a4d7f176071165d8e9330c5fb417b38f91f49ab3a74e69330cafa640e5eefa0d1e5ec0eb5972ad0ce37282834daefbd12ca3c43d9e79afe07011388fc526c58ec5a2b6cbda042a724c32d51d38b3d7f016fa174cbdd3a4d6ebc94a3196ad3cb3d064c9641d562f469ff2d40080d971182dda0097a4ddf46a0d5abb6e95b9e5a966a5d72223e506b175d9f)))
(br 214
(pk 9 37 0x815fc0eada9438f657f2057f5cbc94ce2937aeddf1ad3aab13bed5b03b04b347ab4458af784337dee790889533a55325be59c8cb364476a53abb0387cdefb1ba685a8d624fc9974c9de9124ff86734cad2d67227c19b154a9d0958f0277747178553100cde33d27969dc508e93428f69d55a356e5f87c4a62c737be8c7491681d7fe98286fe8174d7b0f9e5de84f3113ab62214415915d41140895b6ad988a8dd33e0902630e8f0c311bde9a3cb2e151ba95f4d105a7724d149f8670a8a50272c28c51528bd9735f0ab1a68a4f03b06647d5b88df615857a66f198db3e0e2df5ec9207245260561aeb4bebb7e681a8e855478544660b3f75be5d1d6b558a5750bc4420f86bd88d1e932bddea36c577c32ade99ba6e3dfba38bbd35004c4528f3797efb4aaad742b5b529d41b1c5eb281a6fdd916a482ab05f623370aa95f44faf3b51e13c330f294f36eb142d4a55ec4e6915e0708bb4263565d03c03576b714a0d575f719bd9f5d5ef07487cfaba2e8e90527884ffb140ef70c8b683016f96fc4fc6e2dc7a977a56b3489c5e2ac04f4b521fcf3fe932cc464cc2a374a3368a56b478324e0dd76338070457802cf439668f4993f138a51986df84b2136200b3e35118674c9a165cb93cd4a9d317a43e0541a1d279862889cc8b1526231aaacc419275d68ea94e6c72f0af68cba4fb416dda4ddac51c8541488f1c5a7d8f2957b7bc6a02276281c21edfa91a88d6eba8b4fa157415ad198c90662b70aa13cdedb2481c6e357ac4ecbb1f075f5e78cd35d225e7)
(pk 9 52 0xfd0b889c6197b9cc04420563a34269b21ab40167b9c67b04fa8e4d102abe64b0377da7d034de6f88e2a54bb46ad528dd33a0f7da1c44b35b84c2cd29b1aab678486c730d8aff8b6bb2d4d74687c163d17a3d8779393258194fb4fa5659965e2ffd5ab7169dd1d52af6719e49b35679e110b14863741aac466184cd2c7070a8eb6cf57d8a6188c2aa6d8eff81f746b81c2d7b1da71eca955f629cca65bbb4e6276ea4d5f07325e3365ffb6cdd03d6cd29b38cf08db16806fb2cadd564d4d8882b84f0aa1515a8fc1169c6aaae8eb597299d069ccde8d2d5269b768b9922aa22769a9e17e623559b2c70777d06f1218ddffa95a3bf884274565d9f7bc9d60941396074787d0e35af673add82f797b7d1acb55dbff77d33a56e248a72839838d5fafb09a1fdee9b1f9d1ed19a56ffc22e33c2fcd8a83cf79f439a0d8e0225478fb1426fad1c050e49cad64cd8230dd34380619ad27eb7a592fc5283c46537ad8e7384f74c95df4ce8fd739c2785c13c04745a7d1d68c9ac163ad1d81aaa89f2d5df7e64fc7514ab4e30f9cd1fdaffaec5b40d810b225d5b9e2334bb59f74daa3741e1119ffa16b71f7ff43aec7a2d9b2f740d5ed33ba08e5fa75aa271e9f5fa794cee21227d71393da97db91a0f39e15d68f62aa217e6232e507bbe95bed06372cbff68d4a81bfebcba272ece0385d2ad84dadbdeab48a568311a671e8dd8a157740b1aae93894f9663e63752eab7ac4e8726a0c44d17b8f260695ff1ad76bd874d322f24416f7c6ee8380f5f0ec858e259ab56b6db7e932e4528f4aa6556350732446228141a958dd9741bedffa94d37beffae21789a4271b))))
(br 212
(pk 1 1 0xe3)
(br 190
(pk 9 57 0x14a8b70c26195382552bd456dfadcda3d0a89d779b2adaedc31f4bd11cd14ef5c2f4b3f364578dd65bbeada940a236d8651a1e817b568e0dadd77aeb7e5f9aaf13a7bbfb8c7cbece6ab65de2070f56b8ae2fa677d4c92618d4f08d6594ad06aa93cc78a95a3149f5cd41bbf7f1a815ab65aaaf4f61913b3f5deafa3a79b464d6b9c6fefb4addf66bc95d42441de2250afa6cb8885fdf5df2d34964a08dc4e534e8d57ba347aab4188e71a677e4a397e6f90d750fadc1b13a3d7628a2c9de53152ef59fa7b2d4e68e894f313a3ce23eb468f39bdc4f163e5f9b525e8bdfc173c2b7a2539a3cfa9079d263734e087d1f2c8af2d7787ce6f497a2ee7ed7da0f18bc507a4c26c11930c17529a80bdcf41adce48b9353211c1bfe5d9f6b9ce19128536a5da2b13a233c9bd322ee7bf8b62712aeddf056d2c59f8a227df9bdc92cba3c2a785e5b7205559cc2693392f1e9ebc66d9d0edd)
(br 236
(pk 0 0 0x0)
(br 158
(pk 6 40 0x18838b9aabc3fd3b2d0283d9a7843bd1cbe341a2177c7a155bb46aa4e4b0447d16be01e35b3e799cb49e4d1bb72fcde2bb398d4eedd)
(br 182
(pk 9 50 0x997aa6c2e17d2a770a89c03c3bdeb735f63d10aaf396df84c02255adf94eb9d33aef03a95f1bf340d6e59f9475d87eaa47145a6c4749b2fd15f9b72b755a55f6e7552726fe35a56efab6810f311af4515ff12bf59f4aab1acb55dbdddf5dead8d40ee98a62d15e66b9d76997c6a8d6e6f55abead3cd1e130f86a09b5432e74abe34ef7a4bf1e8d4df47965da2bc54b3d209b4deb7075db8a05bf77c422341b46a50fefe22cfbde05def0ef41ae34ace580dfef4d77a6777c7eb8e2d2f8226adc8568b81a9bfde116a9e45cdf1383a4c323abb5c502785e4ba3884462bcb2e98549976c587ebaca8a3db7297ddf55becbd68c6f7fd78fa93514e9ab51e0a51ae317396abdea990fa6941af6f2dbf7da65df6db5456cd15ac8a5315eb97a51c7d11f4eed489e1039cb0be9056b5d278cb21f806df9337abbe23aeca6aa557d7c7a4cc0b3f1ae2dcd36556493ccabdb6531aeaa4cd3c2946f45bf39aece48dcbd5d5e2e84f373968368fa75ac38d889fb44a3d77c533fe0d864de19d549f51aba9aa63e217cdf7e6e73925e8b9d3cfdfcc30321a4b4daef89c32536aa8a0d85502957a6785f99d30bb3e155db54a61f13f6a4ca89e6f2ce637479860a8fa178b59e2749b9d06c4517ba3c2a785e5bf3553d367e5eb73aebae2cd95b9bc07d5a8739ebb29836ed4e97a01865cec6feab09ebecb)
(pk 9 43 0x9d879f4026d00d9102b72357bd97399345eaf80ce234e6d7ab6d9757d2765aa341a215ad1a006c462e246fe1de2f2d4ee2153a7114968c7a61bbe0bafe0fba6b2c2e51da7cf2afa05065a8156b4c9e6d9bbe5e89f0ef3b88a0d378bdef46eba946e5baf60b0b85532fc2f25f6133e87d8e6f1f251cb543a9446bf97f35e75db3e24cc46a317d4ada7cb55589d0e8785ea3a3a94c0a990f8751787e8a01b2db960a069390ef77cdf28e8706d06a34b578a0418cdf7acf0a96bb31f279f4ce586df3b5c2e7d0fbc42a490b1adfc424d117bd161d32f5ef4e83e27997c623bf9bf5c81ef154625db96fc555f94da0d7d84dea730538461fdef4c477bd51a0de77e6cfcd20aafe49b1c3e53a2947482f13ccd36588456a568c73adc46bf9f5f1aaf789471d502c4057d33ef38557f13ef10414396aa8bb34aa83d068854a4d68c218bdeac168df57f41ef743d7ddf1eaa9718e36ba8abb61b342418be70a52a0b1b966a2b3da9369344e9d179078557671a0c6ebdaa926c9807a411c910c2f67b743ebda447cb3f4743382c26cfbb3d33c201e798ddf98cd1d6bb469b46efcdfd2081f70d16cf05aa94fca8a342619dbafcdf79c21adc5c95f39e1475f6545e8bb28d55e0d84f638436ebbd5d82d6eec986274988d57cfb6cfca08f4df1482b5150e2a1f397aedc814e76589f77c3bc42a578b2faf)))))))))
(br 190
(br 108
(pk 9 41 0xded733e0de59e405e784d5b0acf2144d59fb942a5ea94796bab6de19c70a55f528dbf7382a6f679ba6c718bf9cf94b93168496775ac15b4f4577d7601a3699418777f55c334b9bfa6744a9de2017c6bb16d079c65d70cd77fd9f856084b93ff7fa565c6a8f258710ec977f8de3ad7eeccc2d0629044a3a8af9e9d56e39357456b3422d1edfd9741eccceed702daecccee3756df5bc1456cd2a951482c8aab84537c2b0ece37f469f9be9bdc365d278fae8f12eb5bc46a8342accd367344964964d3bf6e0bec3edee27c731cd70b6f929f54694672d9f9673dd05ca0539dfd5707ad19ff6e9737f70d06255d1466bb2d4b29467741e624d106ad9335db66e1aafee62013ffaecfcbdc15ac6e0eba29c68d9cc13ab4e73a379e8332079a6234aa9468dbec1b039282cfcbd1bcd8a3125fc7c2b02dfbb6cd09dde225cdf2fd1f82b5bd262731f2e1a3a37cd814da2305672f55069465aa8b4a12afef8c5552a9be1594fb95339e4f840ab589f37a9ceedfaaeef9654ad5ed224eec1514c59e377da94d47b9bca59b4a36fcee28a3c6a5ee08e8b956b34205368a90987edc494988c238347ad6b756c6a9b1b969c3528079c6710ef54668422ab6488dd575d697c199335b89cc97e613608b6593692452c4b1d9e17d519c6274ce6856e2d41ab6bfb04e237734de9da2a4d2eef07a5c8d5ba2146df49b9d139669936925aeb70edee60f3a3c5d469ba1a88c470546affd1b38a395aca385a747c745b6953b5b4fb9b2cd1edf9bc2b09a557d1d6275bbdc5ac1ccceefc89a3d11a65f6b7ab9e59f8891f2365cb9c37629469551e8cd457d1d6794aa65eedfadcee2da51a3a57d9cb70d99a4dda494b19)
(br 117
(pk 0 0 0x0)
(br 84
(pk 9 34 0x39c7f49abe4597e837abe804514438fda17d6b099ccc72351b5d67c9f85f0098c49dc7d7d8dc6a28bb5ce3f9769d1e4d22cffcffab4d700ab5f9a672c8a526cd65c25498a68a72c27a731c7269ceee69478fe8de09862362376d5cbacf269869b183ae7f65c5b038dc1fd068b7d88ddf895a396efb1fd07d33c94577d8ec18d9b26d73189223763972214aa99cf84d90be289332e95102a3cd315ead8f5f6cf0db372c8a5afee628b1a377cebfb15e3d3c99f835a3a6730c035b93333eb72660b4d8a704c141e79759a8d94e3e4d19bda1ddfeef076e9b3e9b1ba36b5b9c1f44bb46ae75d30d82771d30aa9d5c2b74f625dee61b3ea5cd33cad65f964570384ce653c4ad1cda1d9329a3e0166c9e6b6fa6ec13be66321b86e894723e617ce58a29ed9f81c8feb75da3cd35adce4cc42f50c874c6acfbbf5c66c4b3f5adce8f7a86f1a198b93734d2ab3fe993b8684699ff77c0acb807332fd54a651abbd70beb74797f0aa830bed78934bd43cabe9934be8cad6e71f0b39d31a9c4915a0607b69f1bd5f31f30674e9906ddf00a0ce6ad1fdf40f99aaebb5dec4b42f6ef1697f7dc6d2ab3f67d0351a9949b9c32ccde2494b)
(pk 9 50 0xcf7abe837cf8333e34f22f4f20b45b5d893462d2e7039aa4d3feefa6c7a8d1384c27a64923e9b8f985f67e3aa672fc1b5ac5b10ab6d9aecb2e72e806c8a4b3b9e11ad6eccc7d4c9c925adc269b6660b13aacbf2ea971cd21bb114538f1d125926ab4efda0747a3782fb0f7c1311eadfa68d815f66925bf31fca389c42790f84d5b058d6cb8891584c7b16312d1ba67039354acfbbc38d99974e2fa1af129303daa953992e747b66fa4d16b05ee4b3ff1ee66a8ca3a677922156c563acc33c9dd7789b3ebec56263592270d829b3badc5a72427d3138bb320935d76935f51a2b5147f245779dc5b167840e3205972a282d4305b5f330befcd3bd1d56deb4cb9c1bb1dda2e465df5de8f719e108a5a8d6e6ab575069e426092c776be9861908acbbd28f5149136a7b16aef4ce1371c581c6aaefe196b366a08f7d1384defdef7dc339367))))
(br 178
(br 212
(br 146
(pk 7 21 0x22c0a4ccf19252a8aa9393fe5c9e44fb54116b9724d7bcde0539b94460da2f3d6e61ad601ba65dedd0b61545b746accd8e619651e0471dcaccd27dccf666db5d8b62ba6cfa4344b94030aa75bca7821f)
(br 216
(pk 8 53 0x176ef4e2cf45b14de61ba66933cfa37c485b26a2d8ac4c55900c2a20c22fa6ec89a7051043e1ff7d5de0b64d8105a2cf2237b876b71a81d5f5f36f974ce234e66057aaef1f6095130c7583e5960844de957b89c7a384428b4be3acc315c460727e1d95114577c48c82e44532fb1c2ba52fb7e68452891d67252a075de437acde0b606c5e8bb2c57a47d693c61543b3883b37a6465917965445540a289a2277baad4ee51e98659177cb82e9893678fb1cd9482593c6433fe49dac9faef7a4c53eb497af50fa3e931bb955b7bba6071c283591108a5326cb7e4d0288c3b1113aad83e20872322b67876c71f2a297d2a8956a9c22399be665e0ed1767)
(pk 9 37 0x556b989e2351ba136234f3328ed55911eaad5ae55ac920b55cb2f51a8f9793f13ac59f778976d874b33a735dd35df8230e0c2a8f05cb942ab22ab9a4da8f268c97e2bde929bd7ae17d6f46583624c6588a663eacf1b4d23a45b67bd20dd39999beceab56810a95e9466b580464ffbc5af5590f332cbd54e2c924e3ca61a977fead2f1e5d359cc334b2214d27ba375039994cc31acc427325f9915bdd05ca0a7ece2531999e7c5b629c89b54bbd22217c6f85451789bc6e8b2fc525326aae6194712e35d78caadeb478f9af06fa74d5b15e9b088e9317a2e823ac86c14a31f313bbeab67aecd2831bd07778fea5c65ab58af5b71998a9389beb4da8f53b071c4d3e8dc1b8f94cefccd09e66faedf63531d8b15b359c2a9eb5dba643cccc30faab018fee9a2204b69b7aca65972a946faf0b6ad80659728a40f60cc7cd33bf30be685af3898f76e82abad672c6e2caed8f82ccc3e9a603528f9a2118cb56daa94c42297d89d56c49b1e9e446df8336bc0ae5765f613139a81c2a888d65e6d011e56eaed99bff59cbcc44e35d38012f458556aa796d9b6bbd89a159cfb00b6d4b9993a2661add1e310994cccc03152233c84c2b6bdde97adb38926c5e94e8a42a88a3d77add4b8f8d64319732ce1560bd235aaeb59b5b61909a3389)))
(br 204
(br 146
(pk 8 26 0x1db123a56ed989f21b5492bb0fb7fd198b712a524a3cdabb3528e1298cde9d62019260b6d89452f12664352b54f249371f673894d41862fb06c33bc71d3a8326b6f3cc305b13937d6835324d06ab1a9cdb68f29b464e80524511d26f859148ce4fd1a41988eb21966b740b3355a3dcf26b474411425a9474c92a7d314beb84d12d48d16d6575950b9d4b8c4a57453a896f092df46a2cd16db9c94f4a5f6455f315d064cc33b3335539a0df475a64f225fb71c030a8fa8309966997ba3339a2d778a2bb0455f2cd3a834d299a24cc92791d2b700d1ee7e5c1)
(br 157
(pk 7 29 0x2ee6c7189442133c299c6b41aec8cb3c777c030a336986190c4d4e69a05729161f248d52f98dcaa524c62351f1acd93189f7a442e65e1aadd06d5d76089a8cd2619318149f9410cee55adeadfaecc4c34aa74de2f5584d06fb16d5f89298325341b3cdadd37)
(br 161
(pk 8 35 0xfab762a75d31abb215345915034570ad826f277b56f4c3102717d89015817dd72c96a3588cce68b315ac9fb142b5bb8c031375cc915f6dea8f0edee2cb5f94528547f4c90d9f84cde8b34174db6fa1ff7d4d344b515dcac57b9417a8f53feb5b12f0287f14ade8f5aa814bf7a45126ad65446aab94706d8a077bbd492b718bd64c0661808ba6c4925e3d268d452f4b95b6155bbb4d0b99e2936d93f178a4de9d6aa72c2a846247c7a885a474a985e8967eb7a35bd5b3728851e07c06628f448a5b34591ef52cdca4cd3a4902bd25e8bd829b2cb7e155e22107c92ffb8df5eec50eca6dd37319fa4d49a7536c50be372d4d115c42496d05c908d4bd1e14a746e0ff026f1a97986055b8a23e93c6953319b5dadbe7)
(br 165
(pk 8 45 0x11bfa3745a671ac5111d99b755f16c813f85f2986e05448d506b6cdf3888e434189568ef45d0aaaae114251c228554c885ae5f8f931b3326672474adc21806374a93337d1ec5bcd26caac8955db34193310a3c7338c6a99c734f68c55f4d1cc476667c2d54a398db31a9e6211ba4356b475c264b3f08a2a5d96b8972ccb23a4865e530922538b7c2a8b5d66823e533ae1764d2ab5ba3dce3709baa2f76a3ebe269be8f26c264d47b9d06cf6bc9ba177d33884f2995b924448f219ccd52ff2be96ac51f4e6468fe4cc420762836cf29a0cb3559e63a44e49399924373f2a5f6ccc6b747b75aec3)
(pk 9 37 0x408d4ffadd56fb1cc6e7a8dcb23527272c425c9ff5adf42b418a52f9a2ccdc61de35a74d55e92c8dcfa688d63eb6a5f4e8442a9395d884def4532295acffc6875a94926d1b88f5be3aacb72cce347b67261462706d764d8555bfa4339bc42c4ec88c220b3511a8cd1e026d2902b6f9c0458be8a8f44f8db499a17a492212e5aa87d2f9a2abbc5c61de35bbebb08de2db8d0d5d311b7503ce48a83ed72873db7a43ef145b14b2f5728542b045ef1a799924fd76838930c274098a4f5c9a01852789266962206b84e2f7c0a5f1ac923718a251a29629ff09a673249a530ac6e05a951d72b337642b6f93c2fb24bf42a88b3f3cc24d8edf23816e8d6e64fcf141a619db99aeb6a2efa2dd35c297c6b764d2213255649aac7a64a7b08a7999aefbde990990d9e25dd96cc922889f2cb5f1cb310e5e2ab0adba2de7ad68d1f29859811bf29bdf4e1a2c2b7bc3b353c59986a4668297c6f5819cb2f4264fd6b0f9666f4483e35038d66f0b08a08f1c03109a1144cd27ed70fa3512b598949fc76bebd174729f344b2f5bedd93cce24929aac4ef774c6a076e834c0beae145bdeecbdc6e7174d5f3452f8d637a6f21ba381c0a5929a4f30ddaab138d49216cfd8a1a58bb5d3747029640e8cc9227728d5e48d6afb6653ce5e6b8fe3563)))))
(br 185
(pk 0 0 0x0)
(br 100
(br 158
(pk 6 26 0x1d95dec76663c603e5cf7dfafa997429062c3bdf1bc9734d36d81c4eab5de3515b0b74cdac71aaad912d786837747ca3a15)
(pk 9 34 0xe98d7bee1a255a370cb04dabbd7f22d82bfbb577909824ae70fa694c8f516e98a98ddf5fdb356bff5dec718b3370de976b6d4ee500f3c6c8a94c6c10caef266fe3e42a892fe6e0cb6cc7c12fda88818a278c554476ccf2bfbb4c373bd6c8a0cc6fa00a94037abf5ce14678dda151bab4a889d77c98c6ffc3ec88554a4a2b0859989d56a77abb5ced98c58a9d1e84d325faddeeed1b89d57823a62b392e705a25b302f33483fa7eb9d6e63469a42a6662f19448a23e506ed5fd563e250bc7aab4487d5acfbbd723eb94521f70dfa61bbe5debfae134df6fd70c2fb22cf0b2c9e4c163b66db2cab4c62d36c50c9a81dc67846aae4e5814b538a3a99729649aab76b6dc36668900c6668d68c529534dbf26bb2f753e781f00e058e377abb2c57096a6ca65dae55597ab6095cafae72d4b3821ffb8616a5db3666797d350389c49644e30fb509e54bb5126a55bf315d6d545131a651235108f90be725ea5eb94353e98f3b228c8c4e5a6c9144eab56896dd77849149a81d5b72b861584dd36455b88d02a500d5662214194c2e4b32552ad6153fe2d8a492d98f5327d46a6dda5db6f1dce5331245c115e596677f110b534d8a15c081f08bf5914912a7798e62c1214aaad3196a17d915df34c0e3e532ad856b8520ffe7902bd6e98c114be87d15972217ec6b22f513a9736649e703b6e2c2f6660b7eba69deadb9f8607ddf608a5f4dafd4581cb5310db5b190be24f2c5355de02c6a0db3c5b15c865e96572620ef0ac426829059e99c9f98d7485f39207396812f5c377aedbbcd973a7b49ec88a43f7fdd))
(br 40
(pk 0 0 0x0)
(br 108
(br 161
(pk 8 30 0x1123e594aaf440f697c199a25fb5513a55d356c0ebbcb310936a61360999b392fd3a6d4d843901fea9b054ba677a99994d885f066891e5c6d5442954d128ee9966faa71fa934ee66e50fa1c9e2ccdb60168ce2130ad4a9d536aa3337880dea3b7c4bda89351217cc699daa9c60162a2d9bc5edb38b75327909924063ee502dbaffd4ed55ae9d3cb04b30ad36996d9c54ac5f59a6446a7138cf36e1dbdc533117965da41a6d21e7)
(pk 9 46 0x53ce27768d42615556e1a0fc71b9bd570aa5528e8ea671aa6f5cb16b9cb6db94f1638de24032696599869806c4be4b50ad912cb9c67bf316c052648ac0f3c288264a972d4f19e6dd31966f774cbf64512d735eecf842f88568e99c75aaefd56c5229d2568e954be419b229510beabb222131a0c16f4c69ae3d6454a8d3eacb6c7d41f3e394c6f739b8a64944bbeb737d76e9aa303d71bfa95c617c6efd0ed5773f2e0ab43774c16633442f8552821db9afb1381d4e4085534d5aa71381ce3ccc7440f66cb46d72c87c3fee19a68d7353b7e5916f3c528561544ecf408b6e6c5ca374199a2ad31364f21548c2629389c90acb5606e6bd507966057d81dd9529644ea7728b66ac127e991cd361555a27311cdfaf494114a9dd37413fe19d5a5300c750fae129f1d2f74caad5544ee5232cf39bc0149a89529a97a0f4e92cb55738844a053ce7bb4e5ba726c129f7a23b533b1cc4de725129541994fba6f45ce059085f2cfe9e4b39b5c2a772bb2fa5e08d1228bd44e71644db8e9d039343efb1a6a729e7ae13641380659935262da6f05e2fb1498f5a1de0539ad6e536a25708defb621f3442299e0e53bf846a54ef69baada24e338bec49ab5779e48aec876294aa5f0be16cc43ed54d56c89fb29dfc0e6a29a276cad6d94c5b36a940364452ef92506ab03b3d826e49aedfa830994dd31cf0557316fc0302ad6e536b6edeef))
(br 146
(pk 6 22 0x67a0c9a623ca0d9e4d16c9568e6cbde815b9cb00dda22c625b7c63acf192b3324521b66e702806b59353bc2f9866314e0a67)
(br 181
(pk 6 24 0xc591149e36cdda103c3f12cc4e937ebbe4fc75a0d76a35762727d78b13beffd36373eaac037e9ab665e31cbe9c4a633f4fa3e57cd2a98c4b8765c81c7f34aac4e61bd2b7c11b43e6232db)
(pk 9 43 0x24c40ce281ae858a1155b5adf6f73185f11d4b8e1039039a11d426b7a275de352f6cdb6251fa1f1a97dd8e6f8b662db6c52ccd4c6de3e09260d8c85b17895104d042fbde0cfdf4beb3976c10ce66076cd8a9c3b7f599aeca78ea76d0c582ed59d5b8f06188fef5559a5b3769410aa53219f4bd672effd0a36083f54e2ddac15deff8b659f8836a71f45e0caec7f7bce5a4f41e6d6fb03d2ab66077addf13966cf282836bab54ec1ccc6d250fbe2ed41b044aad93107c98195466c8eb28e072cfc55ab76ba994116dda255db15ef41977820fa35fd74d9e2daed6b2f60a644e9d41a9d5b99a480c9f8fdf56662981f59d9e43fd931d5da3ad8af4bded724d8e3f87f33038ccdceed2a8765e8353b6663128252cc5e2929bee089d496662d8e90fbb4529554bba09864fc4bba38fa3fa64bd82d9a7798daaa9c4e3217f2230d8e8313b14fd12e27c4a358b7e697df1a9703ba6a78905b49666ed14b553482d6e812e419a5181c8450be4fc756d999b106d91126ed2a9360b250990e45ba72fd0683c56c7f5bf4c52ed7be0874c0692f17a5b62d94c8cc5b7d90c0ccd52a97251c269d7bd33a65df2f27e24f1d3a01aeddf6dadc5bf50be89106c54cade05889ff424f4c6abb77d327d30de9448040eed666a77e6b726895b4322813efee3a24352e4863a97a0def1f8d0df2fd4e6f9ab28ecf7d88ef7ab5b66d0991b12056fce2ef53a43730ec2aa0daef54cb043244a354e13689732fc2cd55a6d3f5135651d3a4d8d48c22b3f3ca2d3200d4ead46b6cda4cdbf77cbf55b6635389258252837d37)))))))))
(br 171
(pk 0 0 0x0)
(br 181
(br 108
(pk 8 40 0x204e2dbcf3dcdefb389aa97108971dcaab8545a8328e77528c43ebdbdc74cf3fb099ccda8f0ce81a594f68e9bec8876db5eccff7792ab5fca3aae67d296a0c5f73dbdda244c6799e36452ae1a94d37646ebd88d069a97b21c71d046e3ed77b96ecff52aa9da32588f3100d5d2385561da7496bbc76b82c0a273a69d39b3c6aa520c0ecf70db613378555ed4a3509e32d1a149735a49c7b2e01c716b953d85417ee771be08c167bfedf853fae8e6cbcb0ece2fb56d5648a4c4ee9aaec8a205ae46067cf1abb40e4b213c4edfaac532cc95f99ddf64dba69287b797fa784a3a3a6f41ac1099faed40d5ecf0ba3a208eb5c2bb6b8a43b0aaf71a9a09e334d834a2156c23abecc0e5e07c5e217d0a827f6599c6d1b949113bdd3260ce81c968f5bab6772746ec6a719)
(br 214
(pk 8 36 0x4abbafc8eb7a58fdf55aa95dbd6adafed559c8551d765c31086abdb16dc81e2ba9ccb856c117877aa9145aab3f1fc4e2b81cc309b15f92cd760153864c62536d5b569a4c6355fcb36444740aaecf55ad62d1b89c3227797b0526cb94af98971da4aef8a56b0ed5b7a5e2db30dd37e5826d0c89c0f6fba8eb346b37a3c930f924020047df96dc7a0d0ce0d42b7bba67d8f6f139eb3a498a51faebac0a61bd23790c523734475b516fc3b74702aec428356b0ce4967c29d7144c34d968235fc470ce9300b5cda48a51d06885078fda93de2074aa3fb155a53049f5b22684b911d4a2d9880506935d697d19a75c36ee38fd935b8a5f59f0289cd25330d8b8214c028f291198c2e5e924fe9b45aca56e131f5d66fa2cb3365f4c3145da9d192b4c45a4967986c1109bde941a5faf)
(pk 9 39 0x167608dd76e982cf19748975acd0a54579a557769390be1f0c85500c5528dfca2d32abb225a9c50357b418b4ffd9c8bc174d9f2e4f18d7f401568298b7eb9a59aec02b2c50aadff7c0e7ea2dd369f645ef4cb3edb2531dbf16c4e8356b6d32ef8954e2d60b18522f77d6ea505f52b9299c0a013658aad81c26bda754e6374c3ff5e9ff81792f5b3f7355aa76447f74c42ad81c7d53b7ec711ba6488d62f76be359bd9151e4b5fc07ddb09e8d2cb3eff83567b6a0d8acfba6b738a1c8b6bb7d9a5bf0d5d90136554949472721f12bbf8e2b815ca63234b4c313a4c2ffe8faad2b51a010992d3237aac26998f1d2aba0cd957d75a5f23ce6837d0ef482c5c70a8159f058de6eb594f040051bfa63d71b674e37287c4b9a149e17d6e131906a61865f69952a04de2d7fe93dbf0f81d5a5299de585f31f05265faf)))
(br 169
(br 108
(pk 8 31 0xe7e268abe718545abd3c41d2fa7b0dc65ae60ed9476454789c963506ebbd82cf6bab5bf179779297e9dea8deabd03d28e30ca746f99ae12b6913a67340856ae5d802acee08b7dc1c16155d9b51a1f7d8d75c7589716ddaf57e5364b304968dbb5eafb4988d4a2bd02abb46fce3bff109f4e77f33355c2f16c8d9fa3c4ef50ee6f04daa831534a48a63334479e5aba66d52eadbec52e3cdae1768cd3baecd40a478aef48b68152988a2abb7ea5ceead295ae9a7b9255b40a955b067302e0b3315f7f1bb2e2949adeafa0c6e732fc0aadb8631a9536373645109b7e9d6bab666a362f63f99a4f4abd2ed5697a977abe86e2a179885424c7c9a115369556b6cc6c4ccd5a5ed70ce93df5bf55b0457d562308a0709bdc7d8306f507d066e5bb3)
(br 100
(pk 8 31 0x26b3df45aab666bf8bf9bb1cc6bd9a8f90ef365ea4b349a6182e32510b331fc96815fdf95c22707d8ca3b92c559cbd8d4bbc7f644d30097a6d59df90cb6c3ec66c992f547b460b5da36e992f746b0321f74dbf1fd9713e83149b2ed6382f608ddeb418a4c49bc3ccd1efa0746c67ab62bce2d44998fb140af735e0cbf268eb475b6634ef49ecfdbf2f554b0402372d7a86ef70d45b248fbe32f55600d16db3e988949abe661814999a6668b55b82946817aa3df6edbf8832d09582d71b9a6f2dda830bc7d9724b7ef54eb1d1efa78551b15ef4bb3)
(pk 9 36 0xdb5687c3b65ce663b6a970aa5f8dc34eb5972d5a3be30ef282ed3422689b0697d518778a217c9f9c46f4bf6dbed3ad765ddb763f8a45960b1c4a2f76e66690d09cbcba4d8ec117a0f569b6ad1f374140d2a2154e5aacd2f525628642f874cbdae9b16b1e4d8cf52931f334926d7f6098669099f4348ec5f5d28e432bdacef24bfb95debd45797e7359d0716c5666348760f8dc3228b5db6690ec5e385c327ecb9b2f71d20d8558ec16aa3cdf571a5b61d9860db239983e0fb1c7f4eb05b65e855bcc35d2adbeefe712b4b2291fce48042a60c7b558eb7ad549f9e11445b3657b178c1bf8b59e7d4965dc32fe7d1687ca0836e1b6d9711a0cf3998fa4d6959d91a2eccccd9a2ac6e5a196d89ca08368f63b04c31fc78def1fd3a8d639a42aa3d824d4095b7d4978bdc1be9b3bb3f15df6d572ece356a21de5cbd45b3651e697bcbd3ff2697a1de5c8e11426c9c92fd56436aa3df47c9e6c7482638bc7d0c8dd06c7216aa3c2fc12820a46a1588568ebe6724bf7d418976fc708e906d82372d38777b3ab92c2f916d52c8a103836ccc351f28272def0aa8f7d9c6ffbb1b3451d1ace3)))
(br 175
(br 108
(pk 9 45 0x107b36d98bedda5938811b77666a2111d4a72dd355b877f4ea354b9bc6e4188ddafa9541641bddc3666ad55cf776b6c026faed56270ece2351ff109412ca3646d1c806a5180781ed2aaeb5c2e8ef2d761462aa51c50a3a3acf308ad1a4eb5c37e62759eab4957c27877b61df8e24fddda8155f94c5ffdfc72c2cad8d6bc2a6f16ec7058d53259ed37d9e76d6a3662784554d166659935f46f8231d5afbbf84677fad7c60cd744bf0417e6505ca0b5a39e14aa054f6bd856e8e5683666a4c9528de58778a4a628b865e80704dad7bb42491bff5bd70d5f03b5e4d6082cd4ab60b11d66f1bdde46a4c7eaaecf40a488e0c19adea941667afe99528f4314cb6cf319be807b9a8d15567e1156b05aae3e3ac1f6f4aa372d7a8a8dc376b94bd00f3c2f44a7d1edffab60b6f89a231c26f1a9a149ed54e5a54035de53234930f97a295de997b80bc927ee8eb7ac0c0e5de9c4de92955bf56dcd5adeaab8dcb5f6ab7ac0e272f3ec37a1542a5902a350bfb6aaa5d97645ca212cd9fb6c2fad97e67f822f62acebfe6826c9b5d311d6e3e9bdbf60a353a2f5baf51ef50381be666d41ed78a442797fc0ee56fdfab7a502a353cbfe076313aef19)
(br 146
(pk 7 30 0x4b3fd5dead7ad326d5d8a5da99d0781c6a12b6d998d4dc279458b05ce78d4e28eaac2aed34d02aa4428b12fe906628cd1d218b427b6c9a7fc4e0541e59b3338a646a007d33eaac6a270390d5a725025e9a6cf31c71af06bef511d5e82cda354952bff0ec212cb6d99aed5f003d449a8b72c9a518068d63adc37470394706c161577d1a7d336364e5a3)
(br 214
(br 100
(pk 8 35 0x5aff60f0567318646a4c8e98bc7d8e37a3e59f85197a6d31a77a3a8f56acfc32486a6798aceefa0f34ad6b71aaa36dbec460524eebe30db4341b3fbd725e48d61ab8a0d109a28efebd4ed2f6dd0ac65eb1370506c77aab40ac6b8e050abd4c71f1617c6df46581c31d9d99ba6c13f9064d5ed320547b6c6e7d108cf028dc7adfa656f4f1a4f24ad1ff506c5a552ec86db7b9aab6cfcbf7a81d6ec51f5322f6dd244e215b3fbd3bd67f0de49a4a3a65167908a8e8d7bea1ca20903d75877b7cb551f264a06bc91ac325fb6cb3342ab62837f470c2b2bc6e3d6440eade66f5186f57baa91b9a8fab4ad8d8fe5a3eb3d76349e5bf1bb047acf2d3c2a8c65add8af7a5)
(pk 9 36 0xd58723ec129c1934c6ad1fd8e2537c9344ac760ab4dafafb13bb432070d4c3312ccf853bc578055b56b3d6777d77b14cccbd338cb5dac8778233331927eb7aad55a0c5afa4d5debb371f6c629608642a23e492cca683cf2dfb40d269d30c7091f8e48aef836cf07cdac72f4191653c17aab44d3163b3d325994cc731c11194a15ba6ab11a6582c72f7aa0d5a27be8838130d828f5b9bdd33eaeb747264fa8f379879ea51bc555617e4902add578122ce2b72fcb9645e92494903d759a297c6b5ad9f30cb58c81d8a6f7baadea18b3f5452c8aacbc7d27ab44d11aaee9dde17a2ac17a8bc2a9e53288215f06bad555819a297d33ae8bd693c92215d98ddf6fd8aad2681d56cf5de6e5baf0bd9ebb60aaaa0d5ac70bdf4c521335518d79694c75a5f342ad8d65900c15214e99ac0d778324d3ee0a51bd61ef8e2d1bb05561f1d27fc2dbb334d3ba15bd17a8d61537d9cdd5db04c46a5f573444e070dc3eeabdc816442794dd3fb142271d68729549e3a58207194a306527ad6fb4aa07b04133475951439349bd2ac8bd2536289c338e16081deb5d986e98762963979a235e671b))
(pk 9 34 0x65d82e997abb67d078bc290a47d0358a93c2ab7e271b4658a4a087c9a2316ed9b6c155bed8eb755c4705dd9725466a6cfeab41f56aedd307d76ad3ea0f8b4a88e271fc296d7358a0b1f7f4b3df0380336b6cd09862bd1ed6b7aaef09ea5d5aefb146581cfd8d00d251b58ebbc7f13e07349644ead0c8b5b6f7a0d8c559f46b5189cc305b055a23a7532e98ff9987f17b94d267969397411b94c42192c9f533a3c6398623fd0c9f0a4f7aedab5df0068d55d8efb62a3c6eefbde22ff45ee5058d6725f55aec9a9fa25568fee563aae01b8218e077bd9e5e636082cfe7d546c54e9649a37ccd4a150042349b3e69c72c8f95ac16619fa3955a835eb1c6e6f8fe8b2c966fabbc1057c1b1d8d338296669afd76b1df66931a4cb26d6aa5ef5478029d0fb40c5549c8ae285035e9364df2cbd533adc7f2445e694794d262dcdbb6c63eb0533cac0c8cc1f5b9f45259b6c5147876536097ec54e8feff964d97ff998c9826941b1c0355eef81d7bf303b0ab06ae66ae92e4e2790a6690ab3dff60ab5675db1d1e933ee66c545b3f3de17aed32c77bc9a27d82916819a09b293c425fa4d2a154d20765d6ef774c09a91796ab2effc2a9c4bf41aec4705a746a56df6f7269c59f8d62ece26e09b2692f5efaba3d8bba688d71b055670cb0b3bd9c9ecbe337dca3740d49e5a99a8eb1c46bbd56a8cd7b74936fd82ed11c468363b3c5a2f7d1f25b9f42a3d15e2369139bb560538b9a8e8cb5efe8d6f556c6a8b5bac30aace6bd9e43e98146e7d4762c8e9a6073658a7156cd51b0e4e8c0e815db1dfa8b5df4b5f))))
(br 208
(pk 9 37 0xb77fecf93bb672c52ef9d3c13060c7fece4d5c251d9e051ab15548c74d9e44e7134d2adf8ea2a4d5b6fb41a749b60a0fa6c0c2284e2c2f370c8fd55cc6e997a0c6e5a0e26f559c6812f299a496a55b92aae66a67796370cbf40ffd30992d56a547e3864fd37db16bbe6331d7f1b94d5af5af9a4f10addf611e21630fb6dfabbc730dbd758173cad4d41b94a529a2d0609c4f92daa8b1e9cf8f2cd198f45b14972fd3988f39c0d5f1d68e1460541a5f5adca61936febac5a37c10c33f92c2f965bf3481c323777df60b7e83e377ebb43269318fe0a7046e6308a13daaf45eaab93f56a8afb0fbb46fdb94c978e2f7152bb26baf7e6771bc1d8f536f78dca6fb41ae94ce618af56cdaf57fe8b0fdfde499a835976288d672745e4bdd139a23585f038663659c7f4db5e23299345e8b1866acf1b92d1b026c5aac26c13fed530ca770a3aad9b26997cb9a6afcca39922340dfc61d2d7c67ef715f3c7a8e9aa1da6c910704da651c4266bff68c23d286f6ae7c086b5b20f6bcf36ebff5597a32c91375039e51ce5a9768d5f1d5b6465fd6ec1e986aaf9be811d5a309823350394d5f1d5eb14b6d026f56b477f282a5cb2adba63eab82d6b728145e8d57082cde8d94710b9576d1ab557fb1020b1f2d6fc03a8aed7fe8fbb45a53737da043d37a04c62916aeefe7903aae23b07553401d02a50ecf266966cf7e6f8d1059c97feed57d98201099cd4a937d816fb09bd79e0dab54c07ed7fef504deb0ec0e3f7f5ee741d3d47df1c025e9cdcadf8a25f8eb5acb51427702a3ce24d1692d9ea57687df6238317afb419b86e9d1911)
(pk 8 35 0x55dd33d4098bdead88ef5ab5f6191fc5213025fdbf8e6bfa6b155b1fd822f5916877b7e3ac1ea0457fd609b432ad169b81f5377d829367b6c2636dba8b2e452b2f443bd759a26d08e3e97c4fa748f0ff6a0cede98eb205da466929e384998eecd58207efede9d34a68b44d56a75d3313690dba81349789a9d218a94188d565fbbe23bd63a5912cdaa9b14bd14be2d65c4fb3e530caeb029b5822f37d79dc31191785e3fb04cd5ba0d8f4a17c6b7ac0ecf010fbace3dfc4f1b126489e613369898d5756d02b2a57687cdecf1d65e88c3d3f4c11abf4daf48855759207a4f6fc7088db62ddfdaa8a23ac4e8da6840acdfd6ff6098a292e0a675f3546c0f796d54516e8eb3428d815bf56d5aab38bb5f6cf83168465960978e73a3711)))))))))))))))

private theorem closed1a :
    ClosedState (140 - 5) 279 (0x2040024100010000000000000000000000000000, 0x10493002410000000000000000000000000000000) :=
(br 103
(pk 9 46 0x2ac22355d1fc99b72872aa42b2cdbaafa4cc22db2e012c84559ca68b52aae8d6bb9cd7a1ef784d020c97af796f56b84339c91a856d70abe3049ef812f95d7473c8fe11b71c7a357640f066a8d9ee74ce2555e504b52cdb94ad0693f29a15babad2fb3f344c96ba20be32f95c2358d5a92f42acbd5d4a281a5975538a900856e530a041ac3abe6530a066d9c8c2f5aea2229140d1a3a69b6e85556d7c38a066977c351fd943bda892db972b4f8560b46fbd1c9c6211aff2c4fbb2191394ce1a9ebecf8ea0584d5f558a902878541534d6b32b56ad68ee8e1940d09e15aaa89f258a24935e853fc9226735c3af95fdd59c7c29f4d36ab428e10fc854957da06784d09f0b3e3ab140219c2b0e57d4e1525ace056e4f215bde3a6339267678c431a2909deaf4c4287b7452a757d569b61234c287353d6a746a4cf2dd115d0816bfbe26055d6e8e78d035b9245c355ee74be5eb5c47139be295dbcb04c4a86ee8646a9b1551afe98d4a38e94aab6493ca6e1c34ae947af8fe87c58d78fe051f514ff3ca34e3177aacfd51820806b59e575a068eb458561de93ca854e7f81ed81e3516df98e91294d9ecaf8d104bd0a8a4426a9e556f7a2c4272ace4b734df392155daadba3f5d25423a46acf345de8a676397cb05aae6c2274ce35d8561eae2ec3f3b43cc28757c6b4b4f205bacb9ee26bad104be5709a283da911c503629850f0aa950d74c230623)
(pk 9 37 0x4b9567328cf56a35e959dca613fcb44c68edc88e9b15c40abe53739822297c4e86ed4cad79373b6e88d564a84dbf40b54ff4b38c953bcd90123f99e3ac5ba39e34ef742d442fb9a6219d4edf84dc49db6ae197a23815d697d9736a0167d07a0d2e52b06da900d4ec110a36594098aaf56c7f56aadab0f0ec2225b9413bb570abf2a1b3b088ff4a02302e709629b510b5ee51d22d8041b57d16a61466181c50374d5b00c13ad1ac3b6089ccaba2ce5d89434d965d1e9324b55ae09aad6ea574741a6217d5b0adb52dcc346c2b0aa0574f271a589bc545bd65fabe0084eacf240a1e2a11a78751fd16d504adc0f699c032cd4a7bcb20934c9152abecb9c68b1367cb77bc7f6d4e3187149142f833145b6e7607bcb142cf82c60d5c25d0965d1c3f7bd59e4458243b13558a9b54d81581a9e01a2cc95c2b7a32d579a159c4f93f24b759fb3e8f29bd68797e0db6d261d9e604239ed48a0638dd33114d74a0992a2a0f140d4a13b256d4e377d75676a582a2b5e955ec7cc33b3e2ba36abb155b1fe24614594d12e9c3487876dd40992ef85d096a8feddf7af683c8943e958a882f8cbd0a69567aed564ad787d1cae8aa96d42fa151d0ce93739fe719e55b52cec86940cc34b8387))

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private theorem closed1b :
    ClosedState (140 - 5) 279 (0x2040004100010000000000000000000000000000, 0x10493022410000000000000000000000000000000) :=
(br 116
(br 162
(br 54
(pk 0 0 0x0)
(br 178
(pk 8 38 0x21a2bd855f12e776a59f78b75ee81618f6dc021f856e9bdf0ea76d9e5f66988d43a245e8130d9e775d7d674019b50d06c172b5c4e20d677bd699403324ee15379e40a69b7526533b5ca936bc812f734df3b8062759c2a6f1af3a9da4fb739b576fcdca504525317019d9132c284ebe7943cdedd0ba1d3429d0d30c0357c3b09a4dbab9ad72b5e2f08d43b7b04530a86b74a69334c86a4c54d17a24cc3b0bab45fce8e50793f37d3d8153a8326a251e6e09a8f37348556eab3794cdaadef817cf1e597ea737c4e893ba6f75e4a39344e4b9a35864dc199b44f986ed559a56ee19eaabcfae9f14beb3a3a617bba61d)
(pk 9 52 0x8c6a617d9e4f367b789d069d74c63a0d7c61dee8e3e47589f5bd515e92e575ad62952e6d764269b21eac9147cca39a43f47b6fc8646eba5f3c67911bbe772989c0a6b6e64bf27887cb47089fbde69368a4c34ea390289c5ab72cdb6fcf38ef4b51e9b8db1fb74c34987d8c3200c3aea7fcdae69a5569d063312337169a43287bda0d65dd35b8742f9a634b2e2d0e269d798cde2df7aeb11d07ace250862f374eba66930aaf751c922a1a6182dab4193300c7a5facecb9ddb68688e13def5142a0e8d29a194da74813788f1ef655db9ee14a1a3927e7702bb446276e8f726b3d5abad06a6c7a5c3ba537a71edd6b3b45e1f77cb4d5951d1af7f0abe72521b767419b3f77c0acf479bf21b0c2b1c59e2556a3df1a4f1f23a4517893f5144bb3f5adb62738cf3266f51e843e1dfddf3c995bd4e1f9ce8357500c99afe8f3747235dbf618dc86a731369a90d6fc99995da291aa3943d93f67e1f9bcf36906e6a9a2fc559bd9e1f7d87f0e6a7941a32d70a1ecfdb99e6935cb2b77b806ae90be544d08a5eb52ef130d4eed4d49e8356746a0cf21a9bb3ee99686e4d1585)))
(br 146
(br 182
(pk 8 45 0x1ee2f16adc4e8d31189eedd429debdeada9cc41cdf53dcd5166c19b2e4b6bbb2219c46b78a1435fe5e4ae92484e9b219e51fee6fb2e625b3b06c2b0ec1027948b96d197af253bd54a6fde08d9e137db6d4e773652fbe31f34d8652a698d7ef1fae929f3444e8ebc4ff3fe83df90169dc328fd49bfbc469b53ad62bab4037b9c45e950fd9e0ee1811bef37a7a1c9adc0ca9ef492d9e6e933f31a40f1186e9f91bee01a3a45700c1761aa95b99a6a6104f5ac5b27e9b1ebdc328f3f33b0ef67e97db93b9fef24cd43d915e215974032fda30019bb3def9d9758876b765e15bd9f60bb50615f30cecb25f561f44a75d3)
(br 178
(pk 9 49 0x9b5d8a54ed76e4cd0ad4f42a36ef5c3606718cb4ab74e2057966e468d73cbd0775dcec5cc21c45cc2905ff9be4b1967fa36ef58699c570c90c1f918df21bd7ba13b1735270dc767940b3e0dca6bb175e89f70fdcc41e9b7dd4f7345756cc4875f09b0ecd5ee7fb9cdf46c9fa7b77a05196cfb74512fd9e6e2610c466a790d59e610efdd2ae197a9a1362e0e2a03a8d3094c278ea2bb9dbf029344662be697cff46cdf0aa9e0d59f29cec2a7b8550c5730bbd11a3662dd9b19630899bfdadcbb1f1ddea61c3809aec1fde740045e27c8a5c894a7ca38aa9922a41b5ad5b27e533125864da6f1287817a4d4f3084df689f59dab11a8619fea4d56becee19931740b7e0ba599ad3e2b8061144eab5b984c46793f5d8bb6d5a770984abb735ce19478bf11de45753ce2ad13a541f9afcf4be6988e231a38d63856b1451e6bfed916069553a3905e6da7d20a367be1e077dc52e715d772653dffa1eadab4e2264b373133403558795d5026190c4714b3c40c74520ab6e18d66f9a64978fbc0e8e57494fb9b0eb7308622376486ba419a9c9a957b99ee22385f98f651a8753ce26cbff67bdcd33cc7e6e27d5630d856e66b9a6b3b0f8ee87972e70ca5f7412ccff37d5b13e151b73b258a47b4f5daacbf3100c3e02de78ce62d98a577ef29f066ba5e26f99e018b63d7a9c4eef70c84cdf3c87e0ed3eb5ab66129e4b3c9a99a7ac3e1c7721ab4c54f308d53422ade1412a064c9712de21cc330ae15d14cee767fd5104a38ae15b86230299aad0389f13a7432d71498cf28cd266d6e83bda832742a6142a553c68ea330addab7074ee896e94fa655935b9c1)
(br 174
(pk 9 49 0x8d9bfb67b939f6e4f2bd49a051c894b556c53c5a8d5acb21f56d819b5b6930c93f029e4df515aef50744ad1eed4ce8765d3916aed4f0a9652783b9f5e8de142637a9eca38d6ef59134de8aa946ce582f4d8be7387cc53a87499dcc717924c30fd02baa9e3d4eade6c2a63dd9b50aada7b2d51d5e865911287bd9fe79d244477ad753ca559e433887edd419be71a9e62875d854c3ab168fb63a8a771ee8c2f895ee2f788d64d169c4e34298db90f90c3abecb2230b8f5b95dbc56b796efa6d56e730dff88e6997a953455b4746b42fbcdf3c8774387cf2e686556e583e8565dcd365ffaf465bc929f066aa536358b61e83da7c4edf3b31c4b5f7e4c22443f1c56eef4df7fe9556dd934def3b8bcb542a9e245ef2774713e93559ef618e91f2b5a5f69f6d8654e233086780c7ef760677428042e430fa7b53cc261b78861f312d07c1536fc9e676785824efc41f9e556fbdd1662d5b87c76ed3541a893bd0ed12274e9c5da5a9cb1da25c743dcd1acc5829567aed26490fc2a61d5ae94f66988563aad029b60986170751d139c4df53a249a1f24bc746ba876deafbfc2b)
(pk 9 44 0x39df1ba39475ac754a9b47a154e85ec43230c7ccf6f3093a6180e0f91e1f3170cfb152c96617148f575a3abb1faac239e43f878cbb855499a952f42f4dc9a3d4a9e59e12292b85c377d2f8b55a59b6d1d6442e35a54f23f334df21c86e716a77bc9742b58e12822311cdf55aecb36d9e5df87bffd79a2905e2165f65985dd9139be9511b6c338cb11d208ee8fabc2d2cd1a770fae46bf785cb3c8c7abd47229f71002c8ea28d0b8ea794addf813451d55dd5bd6ee6815ae67b1df64d168f59f05a6e597385c3eab1eb1cda68bff3cdb68ea5536e197a358460b9669589ddffb3421936b6d1d55e7cdf56fbc7c96aef5079ff5d43a69984d443f77d70ad625cb934dcd4f6599bef111cdaad09989659f5baec7a0ea0c4e776bf4cd78e269c9be3066aa4c97e6df99a4330aacf2e68141d186d783a03a6e9534c0e3f5d266abe5a84f5679249791a77178a44e1715eb7734b330a9e434ab7e0541eefaafec30324fbe6c860cd760d9a2db0b934f33d72abacf21cb2b9be359e56e951faa95d266985cd6f2dcde37b0c198f91d2a7aa96db5c6b21814f23effcd45d985562930ca8ad68102a9e951d5e25e93439887c7bbec6beb53bcb6b9851ead03a0d350f6d9e7767678d8210e2d37a9e33accee2d8dcc4776baed362d16d1e7909988de2d374e9bbd3716dae909d1e78c4b966a5d0e433a63eef56e8330c74815ff8545a0fa6b6cf23733430c6e5a134666f876b737806ab60a54910f9aa4bc5278570a378051e618b46bda89))))
(br 178
(br 127
(br 107
(pk 0 0 0x0)
(br 117
(pk 9 44 0x18a5ebde4cc16cf313b80687bec6b74128283d76e56e55b0b9a69552e2b4755db3ea71f32ccc283cf25f82c2e66bc4ee5eb8c5e986ef8cb49e8784db64cc2f98493af7340ce01b95e92489fdf0a13d0d9d9fe40f33d6756a141726c13b23d6ad17fbc6093ab634ff30c46254343d89727e60986f7008061956e1c3def3a924a55eec51721e250d498f2c5d0f1e114c3ce6fbd49a8d9674798b04a3a5f6456e51993f145366143815e6f88e4d19db37ac26ef8974d80726c12a228b72621350c4712ec162a1e1587661098369b43c28bc4af207b53b6c21b7ef4a4c477ade5966fb59d4e133ca3d2adb5d2f455a2f1398aaa9368735309a6039e51e69b5156cc2cfe2926765f2cfc81e28a336cc2b0bd1541ed9c344ac18d44d3c7ad2a2f24bcb6bab54f2664d0b97a46b0526770ca19c421e29e838a1045fb26cbf42a9e8f6fdaee779679a9717b2a7f9c4d921881b664292ac152f1a8f1f992384228af9e67acea7a6d1ef58658aad8f78b90ca7c758cb41e1fb7e018bc1c57790eda7ccd05c868d49a3cbe581e9de78d9fa0d6449f8a4576ccf373ab5121154b886f51e83a0f4a84af559d1e46710eca7855ea628f27f9e27cf8236793486ad479a6dfc9be30ef4a33fd1b148a11d4e285325758e1335a7cdf08a791388e158f7dc52e0ec21a67915d2a3f2fce21dbdc5e03ab4cac50f67f99a114df27ee730898742b97acf46b9a698ea86a1e51d9f934e4b22bcb179841d0ec789396bc1d9da568508a37a64b052aa79e2c51b3730f41a2547fbcff4b)
(pk 9 37 0x6526984f852a85f74769f49edb606432f53d1262cf2fcff59cda1930c17af7dd5a1ebbacfa3cc7de14f157bbd51f9f05debdd37c6596aba994c4f3f68e4572ce8f53c3b3cb15ea6515d75734e2856098e7922986193088d53c2ef517e2a393fd6730986d797ae68868517b151eef5eb34ddff724531079b76432ab526893e115c869bfb2d59e190541c9a61a74c2f73d1f6f70ea3487308ae6f9864bf2cff72863f77a88c1b328ae626143fadd1d81a544b7bd8a1e92d1eafb5172a152f82deaee1dace5041b4a994573090a0d9b2074ef4661dab5af32aed1ef13b99a2a581a0f3dd0da84c949e385ca2ba99df0751d62791de1cf513abf4f9b0b3b68656b7adaed78068d9da333fd76e19943b435ca51d4f0bf7392fddf62aa0db74f3469471d12985d6b0ed0d2527e878923d4fc1214524d72a3c24aec52253169f3342f94d079843a0b25a5f6e4b362a15cb3b1d213d8a49cc2237ba4f387638abe53e6372b0326876ca1469e3898abeefb9c33b95ae6553e24bcd43d466c153d3d9e6629d6a581bcb135bf37d4ecfb74eef2fecda1567a1a0d4bfffd3bee53d0d41a68278c81e6494c1b15527e93c709dd19b042b538769b13ab4ca6d893de1c4d0f)))
(br 119
(pk 7 36 0x10a3abcb434f21331764549c6baa761c7eeed0ec5dd08175f308e2ed3515ea76094c388ec52879e45eaf8d63569f4342e9dd3c19a1c325f90a1f7bcf1b05079fe794b692ec3b1ebb28e8a96fc5788e053084c59fdcd4104b51c2c125a9c02a7ab6817bc5e1d05cf269995ff83a13438ea5f37fe6a0ccb51c22f00a1e616f282cf11855f689)
(br 129
(pk 9 40 0x7cc4523beca5ebad0f625c74a1c98d828cc020c98bb5ae610e8eb41ea713b7bd819ff59cf286b5cff02a559f074c33a961c73e4b15d0f4345788ed7474d34ee9e53c1eb740ad7855a3b3f607b4f8364bed6a17a27c272d07b22c146bc50d4ecee530f475f7742a7b74d856276533142aea712fceef717ee84f74f314750a4ce6d1c8819a1546dcb3e1f196f53bbb2f717839da62f57b88f6e811e9cb6b92f142fd6fd37ac40925da857422a50f46d26b77acbf0286474a9c033b36e6b516b82f7ff74e14f194734cca14637a7fb959160814c207629e8e182e6dae071eab67f9269e7fe262f654f227af89b392dcb9de274d363473bbd6edb71427fa1e3162d7d8215ab73ab389c5c294d83a6a6f37c2a076ddc5434ff78bde536bd0f7b8316deb636176e21d97ad988e0bad851bd4ce64a068f9b3e62d453b7e6154db5e93cff6e5e2b383b099e475017750767ecfbde2d856de879a60de86fff6fee7a5f8929dba66f0aa36a76bb098a3530a598a496bde2614ab5d0a32c176c384e0da4dca66b727741e35b3e813fd6760aecf376bde14d5a852f434c79ce5855aecfcd09be8d95f1e9be3ab041ed7dcecfb742649853fc7cc3b16d0e1562d3c6f97aba94fb04ff98da7ca84a3a7b77a7facef16fd2ae9a050d03a1ed73b774c273bd7ef6e30b156e9b7b8d1c50a0d0ad0f5d23589cff1714ccac8a9cc2ab0a9b50e3154ef2ebedd30aad0f67cf303bdef59ca72c6a1ec28db946d0e45493f7645755a9ee6a9ceeb5a14bce9c38ce2769e6567c26f785d8a7fbc4df6ea1cdac5ae4ddd9af679d83ebb43bdd6776876c54b83)
(pk 9 34 0x9a6c1f7adafab49e5e81d02f114f2184e76293923a42ead6bace4b08acf925915b36087ce70f876ad16e155554e1ab5c961908acf9240ec2de9d39d4fed6a40ea76bb0e28553d1ed76cca6bb30e790a6aafb72ed1ce4b615d55fab09e5ea715c2ab3889ab76c38647cc8f06d56a5c032cdae4953d0a1f396354d9868cdb60ecc90a36bdb9145aeab1aa3325a1ec23e613cee18192ddb121f6b8750a611aa1a650edab44a059f00d3633b66a7466db5d50da7adfec3203a9db5f1a5054bb3efb3ed2cc91f31555556e4cd27e0d8937d97e9b9dfbcc56e350f9be19768bba61e99d96d0f63a5b33cc2b74c4ec54d30661581c6a7fa9e176cc4b1ab08f9b526781d6e1311d12616ccff3b9a67b1a64a330fbb61dbcf216ef7ee9e52a49131e9e31ac2b475d9266ffc16afa0527a1e17435eecfb862f0cbd0bedeb44a1a879e4daf73cb17b5e9310ef11296c927715506cffa9d67309e5aebb7b9b67678c32053fd19a1a961e81519a1d5f6fd1d1522bd0d73b861f2cd913cb5cdb4f03bf5ba6edb7ab67cefa83ef5a25db06e5))))
(br 62
(pk 0 0 0x0)
(br 190
(pk 8 31 0x1bd4f05dae7ab1f9c998d6610fce2012cd5afb552532ebba0cd6b2d4922d87cb2afa054553ecef10df8e41a6cc2430bbdda53a32ca6006de5969f03d8d65a8af7a528d078365994c2aed7d815060581c6a6f694e87e35563845937bd55a9d8d5a95ad1237609b43e1debb1494e9f0d04efb6be39a4de3e55183306d6b3feaa4b50a87e8116cc51d53c3a38d5f0ac52610398ee71b8d34f1c2b853b1acd4a3854fb4eb75eec100a7683ab448fb28e35a555ad2659739e36cc0ad490d02ee798ea15b5c0b03947392d740c49ff60836150ed761d65)
(br 174
(br 242
(pk 0 0 0x0)
(br 60
(pk 0 0 0x0)
(br 170
(pk 9 42 0x2adca5e9ff5bb75daafa744ceffaa9792ba4d900c9f9856714b764d8a353b894388f8bd5f6bdb6f797a272d7a3d4f6d9862dab0ef1ac2acf03e8fc753cd2de3728ef8d6efb6284e61ee8f2d7bec5e6af25942e08eb889dffb4a0f77d6702b3c9a3730df7753659f43dde9242adaf24a0d124ae59c6072c8dbd564a7157daf24a141d5e8f91a41d30c2a231688326bc5cd074d35d426db316963978dc814f6bac6f5e88f913a5f4a8eabaa159f734d2de16700dce173115e6513897606c7734d340fac262d46865b6d23737b8f66f61def249b5d9dddf7350e8d5ec572ccc34486185d2b9e152f47a0670a8ea274a9884db62f9a23a2f11e86e7185f5e951475379f33d0ea789c269b7926a779bebdbbd19e6e1f3291aea5a8752fd8e316d80c40c658a179268877a974ef3652089f5dad6d72cc33a6dbf44a350e1f78bbe8587b7a1a09d0e2337ce259a24b6f24a7cc947426869875605135b6853143d565a831065e6f69f795617d079c492d037923e57493343c322b9b25f8f50d3085d6eb387d1abb30c5bba1c6864e5f61fb5e2d0dc358fc034554466183a9edb68e9a67936c339a63a211432233b9257085dae0ea354e29734f20529c5e5a8548a27def25e2b3bbedd350371e80a9ecf2fc32652496ae6985bcf093f1ad9f84f368156eaf9c506fb5478b3b)
(pk 8 44 0x5ec11bf3a368d5140293cb2aa54e8cc524d4190d4f3d46e08e86489ff0cef2d7b2fc3979fc73c6de5a8d62edbf9d322545e97342695075dfc7029e42a59ab3760dca33e7fdcb05934bd69204d38a7d9c45e79678dcd595e2dc85c173baf633c1d6e42ebd97ec0f742ba2de07b69f3c227d4bbd4622f1319653e25c0a6d644caa71d4dc0f98aaf6f0771cbe50d31d4fab31d56d2358abf5cea0c0eee86e71a9e2317a0c3f4e85deadcc48d262c72acd2934ebcb30ca57456b55edb419ba1f9e42ea7bd446ab30cd2834ecdaed0f05fc7be57a87cd2ab639949b7db3d0f0fce340a36a7b16f7fde2ef8c5457294144b2e7fdf949e654a82d362727b2d43f21d581506690e5af6de9d4daaa8d6e6a3a32dcaf2cee5a815f968d0283514d3753d44e8330f750d5e86ecf0ce6930df683c59dbc9))))
(br 182
(pk 9 37 0x1955b4f6b9bcc22f0d4c29a9ec3e72c4e84d8aaba7fbcf25fad695bc41955aa5c02131a9350dae2db7a9dcd5ace594c513b8f53a8368dba6e81472f251ee9817dd0519b5ea9099b528f2d1b8d2f74d74111eb5f98651d3fe137536e1afd96f3a0a86d70ba6c637adc85c49d3dae1f310b9dca624e9e173bbc475298a2650fc6add269bfde5fad60bc6a9344b79ff28a2d9242e59b6e9e6d02a9d3a831eb74a66e8e5e4819d9e6941bc5d355bfef246f53dab51e3a85c274c4bcded2371a9ff4d97a6d4486e2334c3f67d1e815baad9e35c51bd43d2f935c64ad2419984cd13bef70c9330cd26d5ba75d346b960da55334569b9a9840bd9e5a8d448d52b5baadd372ce362f24d141e93f5e3787e59abe79316daacd25f8a21502db858ad30631e98653ab76bd27a5f43c9b0a0925e172d73a9e8d7bd028938b177405d268f27e93db6132689dbc3289439792cfcbe40aa734dcd09ec541fbfecf1316e8fb1ced970ad0d)
(br 168
(pk 9 38 0x18f1a8700a0f5ac0a4d1688f2665c84c324d6f2a25044e296d9e6f7bb5f683df90999a5069d55a3c3bf9c8db74392cd079415ac7af489c9b8e87d78fb2dc5a838f52e599b507b6de3af6510e6d6a5764e40a01f11f59c618e7429b75d0e7763b4b7ca9721fa679558546e04cdd36ffdee7944b86ab4ebb287a05d3fb69f06d0783d6fc0272c574aa3c0370c9bc77922bddea1e7934a394be4884c9a0e09994d27163b9c03bdbec6790ea7f0c7c84c86ffdc4e58e88ae4796c5af446f52f950ae95d6fcde22334934f22caeb0037fce36cd0ef355865749cb1f9aba6de00f06793096a35a1e056ea043f2fd3ad2771486b8ed737c9a7852f95106d1e2346855f65ed748ae8500a9e07b328e8bc4a09dc75aecf2171e934d2f241b6d8d6fb31dce1778b6c462956becf26a30c54a8b78def76b87e1578f4d123e3793a870bbc56e6f3b8543f409a25f8d5aed2234497b1185d36ab2fc0e134197ca555d2b59a213cee0136a247add7bd3ad4e382619e3df603a04df167678c308de4d069d1a88346eb8598f386caf8cf8506ad6ef8f4b9099df1c9c94c75855ea7913a76dc70852378ddef09c2a7b59c5b43d1e47dd972530f939a794f4ef4c830065eba69b6eb529d30b5da5b66d0a8a434cdb743e349aaad3a61e18cb2993a389655af52662746c032a2abdaf0587e7943c9aef9bdaed2b39c6d4b3d1e350deca535dbf32ccdad759c0a1543d069d68cbd6e9bd3e764ac1)
(br 176
(br 212
(pk 0 0 0x0)
(br 170
(pk 9 37 0x69a8217a6f9e6cf6f34c7a6157dba076276ef4dcb4da053beb1d174769f418650aab0d7c9ab5253b24c754796d7ccf1864fb5bb7556133bbd6baca8ba396ad3e238f9aaa984ff87c32cf40aee7519f38bcdd5ed769b7356ef587d6755bec549513259159139272c3555876611eaf62321b5d676451965fbb2b77e49da062764a5959ddf64506d5485f7e4e34d3c635b050a1d0abc74e949a65e9bc9a4ed3c5f8055661148d40ed79bf9cd77922aac89e4dd9d4d986dc2a49b9cee292ad8a6f0ead65d9af37d3cc352e685e89a23596ae68a297cee17de2b5aacb762b9d76ab2f58e1d1bc06afacc2ac8cecc93c6c11d4f737b152a0511d3b3cb5eab4d9b5ae6bf39f096a7fc2a1913b045b84f15eb57d708d632c4e352f5af269be9e3a95f55a766f6e8a46a5e92499bd75ba3a9d549e53a954f098694651cb53c6050a856c1b385b31269be5930b9d5f6bcde350a9b44fb63feefb230ad26790c508976b986250ce19139ddee6159dff8564ab044e8f351765ec101c3b40b3e4cc2b5db6d4edeb7a4fe9e051e863bdc03d1c922bc91bd742f8c198e8a9ece447388ae13cf193341f038a5f85f42b056709bd65e8753a83372b44e56b6c4faec2607676be65f9a61a81d855f3b814dc5111adc2bf5abbd540edba6abdb08e888d34afa9ed773b6d76c56955a7b09ee98afba62aa81a270ce57e765f2aaafccc5e74be5fa51855e2d2ab4aa289e67967836cf9dd828f1bc180beefcecbc2ab73bbc54ec155b3e13db671bf2e762b105f91852d35e810e597abdc1e17c3a1f89)
(pk 9 36 0xbf62a9cc5a365d9e6e1f0bd8a431e9ff37c16070faf6e689d9793ba6db2cb2f8eab04e232f53af6e6aac1636c02533fe46cf5682cdd972fe744d69023ceaace59be5fe3f68cfa2bb45eeae743bcdf1a9e4a66eaf6710ed9f266ed3c9c65e8bc524d6454082c2a6f1ab497617aed0a27dba869d29877a0cde9e4e9bc2f1a9b9be1568c4b982cf9a71c6955c188cdd07554ecc4d81db324d52c8ae12cb9a5ebf353cc5b64e67685e70f1374ed15f95db5ca67167ccd65daf77c4e835590cbd8901d3615629dabb3898eed9b735d930db8e74eded3bafad610d06d729c827fdb37e5a90f88cc53b1f302b9a8cd9e27428308ed373acf41bee9ec0c0ea5e8eda5eabb3bbd6fb1d6f25f95ad9ed7b055fb70ad58563b4c22f1f2a8ca7c0215877ba1da290adaf2a25a97e8506d917a5baf58ae7105b6cc38e633a2730e6d4f2c8f5a7617561502f0b7a4c2f246b344b53928521a8b8ff6ec87461b3cb71382094fbc4029ecd30ad82f588d9f8efb0d34ef58bd4f76986610ed34d4f596ae682cf762abe1db3d4f059a94740b46dd67cbd65d066e0478e1d89e1a39)))
(br 54
(pk 0 0 0x0)
(br 170
(br 192
(pk 9 39 0xc38e61a755f1a8bd4f15a6d53dff295add1d278b6134d80e30c0e3eb58640a93de58b635b39393d6b75daadae622be6fa75a69ecf2a2b5b4faaf6bc32904da3ab7e274d8bd28c1b67def1a44f8e385f631f5c7a3aa5662b3ae88e97b9dcf2db6f4786fa7b5c52775db1d063d3716dc57483ba1bdda56e1a69eb74ac1d6f6ea6d57bcb16c2662db11bed1e1b60ebdb78d5767767cdf14418ce7bd8a4f59c1bb090c0af755a0c7454b8cb369a4c4515bb8ae974cb4251abec4ead4e8bc6e63ab75d361678351e8323d063b681e38a4e9eeb6cf278c658149a619b42a63ab75c6b6e384466a7371bda55f2cd3a831283784c3bbdbc969f28e0725aa0d6b8d5ff8653ad2dd7bc7cdab3a3d374f16c26fbcc28f09ace2bceeb714f13a3deb1e84d366e777412fc46f710d356eed1d13509e6d00d568329e0514854752fc573cbddf9ad6274eda582e996a4bc42b)
(br 173
(pk 0 0 0x0)
(br 165
(pk 0 0 0x0)
(br 258
(pk 0 0 0x0)
(br 196
(br 153
(pk 7 30 0x6bb48dc690751a598aea709b6c2a7974e4d12cf9ae8f1b8e936bc4f266bcb19617cc50f57cbd74d062be7941b1692f5585790c0e28ff7c6a4df1a9c268e4228ae6e2fcf1f32079512cc1b70d6e4d33c4654228a9d5a8eb5dc30badc86c4d2615acb70fd4e2b9eb623a5b6d73c8333446b334d22f309aba6ab6f)
(br 84
(pk 7 23 0x1242e08d06cfe1fba7b438647a33d22d9bdc4ce7ab38a1e07107ee79b3d362b9c6dc2f5efeb67a742e3d669fdc6a6d3bcc2714184a7738db86492d030397eab270bb8343a6dffab5e2db11c7beea786a5ef79e12d4324198a1c3e776b8bd2a357b8a47ae9e2aada4b762bde615520e8d5561907e1c462747b0c67fb8aeb3a9e3badfed2aa747b50b40d0f06daedb3ca0c0e494d)
(br 132
(pk 8 42 0x6e55e38f96db5cf26900d69f06cd34f60500a9e954e934ff9c63d07acf21bbedf9dd13f6d3e8ea9c3d232f97fe698142bc86618f51eefcd9b53a0dfa9fb4da4d4e8d12e95734c34e97903c40dc315c3e599f6175d8a5ce892cc3edfa9dcd2fd2a2b9371c326f872d369347862de9bdb3449f9e67fdce5c8ae6e2ff1d3a196fcda05133eeacd3ef3edee1faddff9e6df84fa6612d507bbd5d4c71bd366e8e5d303bf9fef6f4d9bbdd07966e9adcd28e5e4c0e2967628af128bdeb6a100d7c6285078e10a845028ae69aecf34e9e53615eb3a3d76d70f8ae43244f337cc227c706e876f17b153ac774dbf09e9b137342e5edece19223d1e59e3d0579b93537f63a454ace6faad8a01e195d2056fcd949eb75edee897fe3f2d5df35)
(br 102
(pk 7 39 0xcf30bec3c985bc26f737742af9a4c309537f7b86ab2ada51c8671186ca9d2ae1a82598644b9e55f3484530aedcd0f89e3512860d93f1e8d743c6be32f933432af9a9bb09e6d23cbd12e1966290f8f55669a7814696b985cd1e815343487e9101f88e2ee724b66599bee2d715e277dbf33688dbf3b8ae48a3af300d4f6afa6c95e1ae978b6c9ae68e2d333527814c279b7)
(pk 9 42 0x22586fb1790ec74da1effdae3aa240fc8d0eb390c57c689ce24fc5ea787ce767cbb0ba54954374767223b7e285ff93306c339cb17bc9272ad3bad6a76063d4494e8f6069531196bb448434943f6c531a6f9bb86ab26cdf0ca3c0e952199efb6fd7601802dfc7ad693d4e97dae27312cc6aacc9c778fbc0fcdd4f2cdcecfbe31d108aa8c7096a684998943eab2fddf3ce28cf478051262174ac4e2321e7ca84cd49e7fc4743d2a46aaf7acc50f118fcd16d90f4f6ab0387f7b1ace2bd73410d022bc5737d27b223d23388650e8f53c266e791b36dacedf86727e2915daf1e9b9330f50e59a07be40f5d6284471784f3cd11df3c8ae1709e7bf09515acd97c6ba4a7c198a1344b22f1ac32f77acdf4aacf0f70d561f166d9bd643c5155a1c0e5b47af98670c85f0f80771a06b865913b5ddf0fb14b38d3471ca7b7ff7756f08d1e11bec0ee6c68362ba7b18a5a9393cd028e79d6b06ddeb9af485c47538be74fb27e981402805c6d7aed67139885eb3cdb9adb05c5e49a34f2151f06640f482359722730dffa543f56b6c92efb5daf735279bc32f2d67a795f5584cc4f253c7511cbf2485ddfc51adcd7fe97d6717b71aec4a2955fb8e387b5c1999a498975e1f89c136f0af38d731d797e6d78a9dcd1acd30a8f4deb3b0b484798a24c2cf376f4d31d70b1506ab4d89deb7359f34dc3079696fdce599a69d0774d568e44e05418de2603cdbec811ebff38c4fb3c508651a0cd748d6bacd1606b588d279e40a9587d1ed77daaf16ea954c215b7)))))
(pk 6 16 0x164025f8b4a0adc5b0a98e4d1bb10ef41e834ff814fb378dd68e64aeb1ac32f4814026d168579c0af7e55a6f4d011f))))))
(pk 5 10 0x16b7e60de3a9d4f0087d971bde90f9ce615ef1df7b3))))))))))))
(br 121
(br 102
(br 100
(br 162
(pk 7 25 0x4983eca946648de93f4ad8a270cb2e2a5ba257385b6e72c2e1b8e12d42a8f11deaa71282d1f8b559be2b8a6d76bc2f9ff59e1dcfb509ada9959e3d6fd376e2f4f615b74b509b15161513a3cdf6aae8334aa89)
(pk 9 40 0x3954f7192cc62e698e16e56b36864ca615f367a3c2a2773b14268d5fc2ed9e6d0cbd4bf60b5e4b59c5cc2c53d099b8ae1ae53429949c9b4e3845785c166115c717ac92016bd0a6d70d168f53b06edd1cbf0ceabb556184f71e807a1c8f932428ca385f245555820d8e8aea176fcdd8aa7aac0af567ad6527c2e8ebe6e8253098ae5ece411eee072f52997e2a4dae1b054f628b8f70167b05973fd67498af5688e2143bc3364bf9744d33a2d8a71d533d84dd9caac0a7a4477bbd56b29aaa833152011d11c2ab6fd4f30b3d8ace49109814bc126933caeb776cd956617bb0409e19b20cc6b7aab4cd039a52b429566942ab59ec1768c1f75b984d2cf71ae8ba9dd9d7b324b730b3c57324037e4eec62ff82691bc593d8989d92b14b93354508af511d5ad78257f2cc2e53d4cd9738bf9b49412615d00c579a5da679c6dcef36ce4d55fd8a2a20619871c39d85332a9e4bb39f08f94ef27e51cd33bb7432019c6e56295cd955aec2fbb412f50b8bcd56bdda1526a2c63735c349aea1599aad86496dcb14dddf4ace2e703a0932d9d76e521f045eba167d515269af61fa1cc2ad5594d261d62b7e1902bd5cacb84c122f67d385e3f12389c666a34961f806ba13c278d91520a4f28e6faa3644d17fe8342abb0982c3ec12e41d1c43eca05c276aab0ad2b768576d54e72ceee75d85496c107512b70b867d6aec7bcd396690bb5d1ae50fc51324745573b09a56c6ce56722409a6b3ce33b796c55d54f19ee1b7eb3bbd2665f836d458a1594c16edd544d38e887c2ee734c58b3a6b3c3eff2d))
(br 196
(br 84
(pk 8 32 0x1e9698ea8bcf308852f1ea1a6d73a34966e1bc387cd218aba8b7adaa4b46a9ebd8ae6e1f5bddba0b397298a1ffaefb9652ac553c69b55758b3340ab715c4770ca7896a7e799aad4687eb78753a980670cc6ee2eb954f2598dc330979a66c72809665f8a2d7139c42e09435ce498dc5ee53b81ccd6bb3e654ac9cb5ec0c4a2b83aba99cad739755b32ae8b3e2f4411035f35ac32e53baad2b139a6d76069516c5762b1aec7897ecf0ebbe6367d0e8d4a85d0d2eb9e2c62a2e1c5ee689cb2e725d3d1ee24355ca72d2b30838e58e2a7a4c968577b9e1de5456b5d22854ead985a0613d9f632f29cc2126965d0d3fc0572f6353c131270c9a206fc28f6bb369fecba1adf8ea2846e649bfaacf80cd657b39b3ef5b087de59a42f160b2d)
(br 68
(pk 9 37 0x28a9d4f3925aab63d5597c9514ce17c40c0ee859c9e66f88ed45ae55b3dbd4b86426434da534ceb38818a95ec7a136fdafaa3784dd097e2884f52e598f44e737e4163a8a4ef1a2baea53daea72cd7f42bd16729587d7cdf947b9dd1c03440dd0865079bed488d4d966ef84f37c3f56dfdae217d68da7bf2a28950d65d6ede13166ef8ea8567b3f65df962a1a6fa2d36b5a1ed1ee18243e135bbb94f39afef70c9dc756a5ced753872ea869656edf9caee68440d9caf6190f8ea076a5aea798c73e7b5d4f56b5233ec0fdcdc74b78f45cf76786f12fb9ddb56ccca6349dfc8da78af766903fbfb94de650998402a79923d5d5563a16cd16659b1ea7b5140ea7b98ae0970c3ead349783e1734a9e6a87d6e3d53ca45714f375bacf76e1a682519412bad50fa344e17094bc9fa670c8256d4dcb24e5af2cd9e270b87c5ec6e66f33d4fe760638ca63d5143e31a2cba12b8dcc16cdee3434035a8440c02be687b1d25440a28972ab77d970487df96ff9eced75db9624da995ce77428671394d1a2f0f85c3be61a2b28d664aaf19e5e59a6d4eab30992cb9bd6fcaffc5705dfdb970d2b11a616ae78c25e569cc5c7cd748e13559e4eb715c1b36a3a69632d)
(pk 9 34 0x7ac4d03931b86b7309b44e1bb3dc69599ace51e3192dc39b1036fc7488c7a70db567a1def31bd2cbc4928645a35ddd765ecb3bc57b31bde232ea9edf8a4eed7a97371c2bb09ef4c493370c891e8aef1369ff4a88e9b05b3cb5266fcbbe5d09a3e4c2faea0057b6347c69921f08feced4c6cfacef58b8bf690c82fe4e6c40d0e4e66d526533fe2432d4c3c5809ffe0b77a4b8d7aca62bcbb3b98c5c81e193087cd22b84a935399115c0e8b31bbb9d6e8f59ca6206196a61c6fdaa5c9751d2516ca087db50bb9d9e12c5a20a6727ed7aed9f46873f5966595684f6d43770e4c9f87c7caed9f7a58c7adcd9f4a3bb6ad494e1c3313ee11a342e636b8f5bf1eea50fe3c4afc83659a8a650be8515c4b319973d6b6fc16e1a566c40c74a9e1f0b2373b8ae27730f58c9fa9e8828f62db9d2b895d84cf76129822c37dfd50f8e88335da9d12e195abb46b50b40c7453d8a21154ec64fccd396e70b969eb692f)))
(br 132
(pk 9 48 0x39b0426f71526102bea9cdc3266bab7ed44d2a53887ef58eacf2826d5db05e93ba9f165a8f0bf7bb0852cb94d10403cd94ce64aaf0bee84b552e4fcb934266b3915c3f30aad6731809fbc95eeffdc305b04be52a9e10be3a8d6dd51496ef41b2fcff14b2e2eb6a8b05acecf39b04b3328375a01e904c915cc2ab9b1036fcdf15e3d6bea8563076acbacea796aea1937039b3cd338b5cdd82e68094c943733e4df18f93414ef1c22a4a856f556bb77a4b47b7a58c1b364c95d55b59c3f0be959b53085cb5e8b657bd1a1c683d1ad7bc516f7a3d809dcb933582b3929bbe3245325cebb25a56baa793f0c82a69a975ecda4758c75ba153ae88d67703922ad87ead7bd4f128f8dd7bce2b3bd61537516ba8f6e61ff6bd6247f1361f7aa2432695d1fe964883ec6bd8b4776088926bd5766f261de48b5cd2191685a3fb576a5553c5c7fdc32b4e730ab41fb3c914744f1b7eb5985b306685539396e836e1cd881af98e90994c9a1ff115d4f5d17f7887d5a176baed758cd30a737678ae8b4ce94615bb2611f2206e82b859cb7e3a422ad63f9332582d7b3cc2f88d2a63428f5afaa1f5d94d95da37a69016bd9d6a17befcd4e63d51d930b54ffe78f8331fcd2ed652d029768b6bbf765893965e3192cad9855a8b1f3259153c3ba2c2e692fd83b52ccff59dc637a529ee8b3ba9497b51bd00f0bbd56e699b768819671ae4a6376ed52aab64fd4f47b1adba1f973121987)
(pk 9 51 0x1df318b63d7eb9af99b2505ca83cff77a277fec0cd2c15d8c6fd5551d5e48deb059cb55739ff0eca0b3cd30f8e8a0f539a5f9b95ff9698acf7969b1baed9f13d3ee91671281a5cbf2354dcc62dad8c36e12974feca9585c8910eed17994f73726683d375b0be3fae8deaf61db2e2342ed549fd4cefc8582d7689c3e37ef4608a576f776a45955785f1fc463066c5ea71e9e61f5d88c1b5d4cecbbbe17bf9cb0514b73a1d1243895aa8f17a9eed0c8761cfee6e3fb293954628aea672cb2e65c91fd319cb32e1265c9a1743a24babac58b31843eed657e6abd069411c2958fe1f8651abb53cc65d8951617df9a7b03b661d9e6ba72c96090bdfce753c578f44e1356c56def0c89d8ca6a7807b74c967c477fee194706d708062a57b05b2e5fb516fdca25434b39536575608ae03efd45867ef8f973ae11c29edda3f84d7b34b5c27b28ea2baea1fb052b235aec63059794032f04982bb17a2c5734a6adc4589cf356c7504984a6191eb2ebfbb76a6953c5e2e22d7f149a43e735693582f48dff4434527373b07f57f29ed52aab6a78bfaacad73b7bb76ac664a0f12c38e61f0489c32f576805cb12dc8e345b948ef7c7096ad3e6c864e4a0f56c7f6cdfe37a4c7abb44bbe0ba150d7e864e63a9cf8283cc932b5155a255784a6fa79b8ae3f8e6937eb9c30a9e5b7387dfa082ca37a5a8aee18ea174497bb4d22256b7334a6b5ced6d43e6f0c8dd0f62baea23b3c9a67e08ea7f9b58977d1e6a4da2560f3b5d0799269871ce298726b045fb95d71d79ddd90aa9567))))
(br 158
(br 100
(pk 8 40 0x7ba6d1ecf937684c3bde483340d1447f37c99922cfc3272d54ab6b703bd5ce4b5eca6bb319843ee9a7445b2e92ed29aec5a652e8f9792fcb726cab663026d4806152ca9daa617ac38b7a70a1709474c952716f255b41af66313bf23d7869619109b27124a14cfbb19512632d0b5266c92d76273b20f6a175b5039221253be99be2bb2e288e11d693f86649e346627d07c3a24ca3d1682ec2c38b4709509929463ac5106693d0798c428f1ea241dfd0c8543a9bb7f5609)
(br 196
(pk 8 31 0x1549c65bc0aeb335e2359e6274751e97c2a233981c890a88c3f4daece353d4508d562da6c4e2baedea7254f0aa5aa3478759f85b348debb0994cd2cffbb3f5c26c92c4a0dd129329ffe3f3344e8eba62ae746ecf365cd2f5dea3ada9e6d72dd9f7567e536a9ccc2e99959126a0c0ee2175076dda4a6934488d06cf815d1086f67f38e63eba21de1909ad6ad05b6f8532a3c422ad377b67d2aa3c424cc0367b8827024d13aec1eb43fb9bce29bb7742384578b66fa143f0085426a7a5f0c8a25faaef6d2f241f3547abdb797c8d66520c2e8753da52a9a61f8051ecfb86bb076329e5a0f5b1b5d4565c02a73fe1f2eb7aed3a7313bf2171299f126788cbaa6e99eb0a94c9abd88dd35153acb8957626930e87a2d71049a4186f69b5d5a446cfb465e9cdaacf838b)
(pk 9 32 0x695b8f979269a7b37c022b865ea1faea43a2c4cc9249c91b8b5126511b3c06eaa6ada30fc2c3b515023b94d4516cff90fda01925ce1f8b1f23581f4ebb99ea74e9a42a3faad761f06c9bb37921de83d451eb4689fd734945ec945a611088c7f0a9b5561f1e9a576c6c8b2e4b33c464d2f97927f93f56a0f3cd5b3484d75aaf0be27345cd258feab3781c6eba2762d6e5947ab40ec1099a41a4f75d24ff46cbb09aeab6e985f38c5d891fd566f7aa6c7eb073d5623dbc7cbd140d4f68ccd968c57b86e736bd4b3ae051ff12730c8fdd9a989cdc96caa785b24bb402bb0f94cd9bd140d1387efcb220549edf9b492f167eecad6e9a1d76f5309a4cf67daa1fb86430a9471acb5308f452a75d935d31c6e99aa2af1466597ab86075d8f49bb3258b365cd0c92ca7995da1f37ba6bb7aaaf5d4964967ae83ec70a1d)))
(br 95
(br 105
(pk 9 32 0x3f8b56e6328e0539a9e2546d07b726494cff1cc6ea7bd574ca7bc57aea37169ccca16609944a5d32442e19509b26fb2e8340a3d09a8a8cce6f53fdca5353efe3a97f09366ad53d06c1299df6cd95b97282426892f1b4ca5d49b5dce8529b14b731bde6136a24df298ba8529d3d978729ebf985452f03ec63aa9765d451ab7fdabd50e9b21b1443bd62d63514a775472ba4ff4299766e59d9e301d60c6ee6c0d4c12d70998c2da0d8a5afd23daac53f868c572d2f1d4b3354c27160b661207b1fcbf09dfd6e62bde595fc576084d1229728365ed3dea0a781dfc7f7bda89dc578a25984dce637e96af5629a68953e1cf7b860b5fcbf319c486fea1ee854f7876774498cba07b4aac8b5e19d0a2bd36d19819957f7e9751ede289bea797f04f4ecee59b9c8560bc43b2509a252c1993f02b75b31aa593ba25ce8f78ed7f4b912dce1fb5cd34ab74e2850e26fcfed4c9552b70284ceefd63871d5761d)
(br 107
(pk 0 0 0x0)
(br 117
(br 196
(br 93
(pk 7 25 0x355164e574a3d94f84567c5a799941d3442f8245b1ea977ac578da92cc7753de3fd2c128f2eb6b0e2d4ab3e493290e231e8b42a7faec3e8f32877c45d58d0d07db54351ee78712825775db9d1e154eb3e9ec3e1d6f915e739a74f429976673978e76d61cbd1690c3e7fa14d3434708bccae2c5)
(pk 9 43 0x11ef508abb79201e40f15547b1962d53c9f88e9d5b81df6be22e01ee841b11c572d48601a9c6f52fae95db72ffd6e5911607876313e3a52a8910a9ed42ce66c8911775710a3672c54be27d2ae18054f4bb513087c5ecf88953b5c9442d7a3ce76d5af118676b85c2a2d53c3ece52a8f5db1824237aa9e295d040c3b1903df91d2cba543e89178c65a0b34fc4e2d710e86f59a116903c74b0310aec3e8f17ecd4f39629e8f1503b6ad1895f97a581e2842282c5704a75162fcfbffef82e010ef27e684574bed79722d10b6612d388f45f78862d68ce29de5328006ba936ce1d5abb3fdeee1a2c3ea7207aaabf2cb8f51b04c081d4ba54d37fee55148f45b5e2177d5a40a2d8dbe5f932557b2e78f2b726170cff2edfdaebad2f9943b85cbd1b8851201606d747bdc2ac6fcb2e653fc295d24a543a18cee2e493fcba61b729cb2f4824b57282c2e5a23d50e2ca86bde5d24a56153dec6e5853c49ca36c0de8a3dbd2e7119652a6517a9e8549e2ba24b577ad70a885870bbc5e4aaf672d443e1517d2b227aae98c52a6c5ea78b5ce5d295d25a81caa317f2f4530e374ea95362f16994a5e5a298c570ff0b7bd8a8d5d49b49e5ea9c4a0d9dc02295d65c0eaea7f87eb84d0b2eb72662b9a69d1488e86b6b4a63328ba5e2df181012bbef58a92662ad1af7dec515c474a9fe0b17a48a4e5e4adc46f2d9165c5741efc87dce9d179852a1d2d574bdccb9f4b))
(br 132
(pk 9 37 0x251bb5ecbc3ed410c6e2e2560bf088c75854b259ed45aee611e884bb0aeba55eae8e33e3d2cdabb5168858312856f93241b41e1f876958bc7fc3e005e2f8cd35e807ae1482d443bca3bcb4f62d8dd3a1f67f6a83cc90ed120ba743ecfbfdae2300bf1171bb3e93dae37a23324574a9a61f9cb7feeca27d43c5efeb429fe1349c3984cf809a63d5d855ae3472a12d5deaea1f7e17644637b1e2f4b3cc23f6a2ec138c428f6e706cc2134a87e4300c4a4b67cb32e50ad744817933c6b46587788c577474ace31fc3f388064303bb27f8844a855db5d1272dff837eab74eae83e645ae590f9c62caeb7c6aaac8a1decfcd1552fcd4bb9dae3717428f4372d5da3c572cf6a156f93252b109b511a3d8197ed70ab3eba798bd8c870fa3d4509e9b4e8f45ae731d3cad1ea6d12c109861ad008331421468d97ecb854e5b03152f53fc0ea79f092c2356c4b9cdd6e9d65)
(pk 9 42 0x3de072f4fe3d5ba7b6e40304afe39e1deaba1d65d3045286a15af0e83c4264b7279806595bb1b868917b94890badc5e1f728065a18cba01c38b54572b9c2f4f28a617e9126e87b4353aa781d6eca0ed82f10f86b84f258700f03d8552af482cff008dc86d3ad1cd0b2eb70dc86bb77c167fcb37aa76ffb541e2136bca6494afd07c52019fe1512bd63dbe5078aa88446bb1ba552b2cc097aa3d5ac1d706fb54352ab7148843e1da5625e755e22cdd3bcabfebc78c9b05ceba2950e37a9deba40e4eebb6a22aafc8dd2acfb0443b57ebc927e79a0f0ed2b05d75d1c237b52ec39fd57b9e241715a4fc03448a40e44714520aa92ced5aee7439325c38741eabdbe44a215b966c67298c75bff7397a177a43b0f9dc465a45a95a360a24ff77d2a250250d52a3d7f45ebc198a2cfc3b738a910dda974c92484a7fa2d19836c0c574acb344ad1d1ed7f31974c955faf8717f46f6a86ce898935ff5e7777ce5b2ee55dbc5ff8bfb2e72c3e93435f96ba261dca3767ce30dd75632ccbff8ae93bb176ae8e649af5157552805aed5478dd9f4ac3e897f97fa70ed07847ebce35d87c13b53fc3b12a1ae75d16a59af2e945728f5bfcbb82c56a21f272f44754662ea244c5d4b6f95d269985770d1d6cfb9e9e72979ea44a9e86b5c7ad1bbe6e714a9c6355824b53cdd13af1fd3ab72eb2c0be35d697cd9)))
(br 93
(pk 7 29 0x6d4bbfa2d00a765fc10c6b19a6fc8b4c90a32ccff3289dc68092f54dd4f066cfcdf6e8fee77ac5787c15deed7a15b563325be520ae92e51b67e0565d19a8a95a3cff12db3235eb15d8d4f9b0ec40c1994c38c1b09ead773fe95b2e6d47966d798ff61c49369cea69558190c4f8760cd0f614664b7ca36872019fe9da9e4b9d0ba57f52bc47d2afd16dceca32b1aaf27e1fbff028fe4d1d55f2f)
(br 81
(pk 9 34 0x931a0db07548601e648a20ccbf028e88cb2459f8aeaaa6fb9d2a12bf4c625ed5104f09cb1d6072193b15d5a8b0aec6146057ac867f94f81ece285144a08760db040eef0e09299fbbd73ace4c2f513b1645c3a20b50a77b395d4914ac6d2fd07a3347b3bbf338d76fca562138922f5b058cc97e87636abea57ebd627d822daec96ba437a49fbd6242f7debf9be53ef25ba1d97e4cd4a72d977e4ff225773b2f955e07324166116d9ca05454e91e5d36b82df2c0f0412fd2b2c9b5763d20f36a59e3ea14c490ec661f7218b95af2db315e699c499985762bb9cb4634edeba78c28b15d76a5448f47f266e73bee6bff03ce9aa951d4df0e37bfc55a2e893c50a0da27d576afaeb727a80512a52fef546ae8e1466af8ba2e8f30a59e2ad244df3b8f512c0c9d969e37e4471c23f98496c602f26ba89175cef55da3d952aabe668b4c7fa5eb7)
(pk 9 38 0x4498c4e92b989cb557c3b11836d70392d764582cbd77d0a1db0300a241710a9744a9e0708513eaafaed749fb723dca43b05922654b113ea1c44e4cd2ac0cc2925d2f59428c7cbd14aa17d756e55f67cb2bffeb5c2bb058cbc50bff218dcfd2582d3b1bd388fe6983ecaf4473630fc4685038fdbf836798dd973fc162f52d3388c5d850fd4b9cb34c0e651bd7a2b7ad7c13090e4b0fa8afd7a24fc3f11a3367c7f0b9220b891165eb2a3c3e8d25bdd4b82c2e5fd1e17fd4498cbf5403fdf5fd5f68d76a7a556a10ad209724d49ef4a147510b0316dce19c0745b08fe2aa51c0a5e3744b28bb469785dce85635b90cb445ab4bd26b030581c42a5dee012588c2f99a238066fa7663d51d45799232c46b1bf4a6652d7ac19b3f5ba9e53c966337c7dea22c1b1bbb32ca8a7e8450ec52d58b6a12e43bc1b57cfd6f88c7c7560b28422d5db050ac67e89deb7a9be3e440c19b509512e52b02b9abb6b8eaafae93b1d4df67d5f29a59784994c6e9d87dabe22936b76b738aeae1552fca3305805971245e5d36a5b512cb045a0cfab4b76b165d0f8bd8d4f1711b16257c6d429de233247552e6cbd6c0d2b7e61f6457ebd20943bc4651d548eaa5c96633706c51466af8b43eca1762d4a95bde7125fa93f47b53c1d43eafae9c51edaedc8368cd765f1210316070f8767f97aca01468bb4f6e49f81f8b632588eb7448c1449fe930087d0aca4b318cbf79d3d))))))
(br 109
(pk 9 38 0x7e87689298fee992a530edfaa7a6d1226738101d4a2bd0699afc9be59aaa8cb16815124ec4ecadfa554f7a857a369ecdf796c0d36052597a32bf59c88e9b15fee95116070294dcd5f892ec645a273d2660951eadaf61fb04c64e78c03d20851a519a13246cb2ad1da0617dbf5550ac0ea553c19a9737d9f8a2e716899ef5d58a6982de912e8b52ebfbcb6063ab9ad9b39049742b15e3d6f5178f16b04ca07e8b0edcd5db66c1672799be6982c2b12d94d4f381ecbaaaa867bdca7f8bbcba7872b6bae1767c3b10a2c160978975fa653fd76863287b16c04b6a08e014b9d9e35d287b34ca3b3f3cc168b52e1dc0c39ee8ce240a89e64a8f4ef0a31f37a43b55508a25d3659c382cdf7ac7a935da55cb020e8ba870ad26e747d3d9f9951226df8d58d16d1219196a5dff9bf3fdf95d96659244263ab9c4ac144ed50e4c908a35876213dd945a0ede37a9eaf8257f11d0e1362d59b87352aaaa7b244ee072870edfa6fa3ccacf8fe7ac22b95554ee6544b3f3651d7f1ccf4bd6ab46238110e055ea2c2f8d63e5e59c628457b95da813d6c51d4104c9066eca2425b48b4c73b14209bdb3f546d188e5157cc32cca862a4ee9ed7f11d13363869b796091d40abd73469769ddaec651cd95d48dfd29e3a2babb60afe23a24f51f5f1855f03a2de587d4ebf9ddafeec0c4e3783355da2d6bb6a3b2956fd9c86716b9afe7fb728cdee376bc58a10289deb0fc4baec7ea27dc4a40f3c2aa5e4b2251ccd1428f65ab391c2231088ebb0ad19a0432bf8b5da1faf9aa73108af0284a8b0f866245aed53c1c53a764bd553da888e195fcc62bcc21f131d4bf4d)
(br 165
(br 119
(pk 7 22 0x2f6158b6efafe3d1bab68f439c4cd0badc3e4387d4ed74485d5f47feaea7e8f446277bd7659a3c2e89da98c44b2a9e632d2e90d7bd16fd52b943dce23d25076dc09a782dab5a10d4ab70e92cd97420822885f4350a66a54423a9fea7b282e5a5d69)
(br 107
(pk 8 39 0x38c5bb578b9d7556cdf2c90d6063ec50410eeb4236d7a1a9b7bc3bad4ab3ee325c3877a068a929884ddd70c75a5e5d1aec517f38b4f84744573192cbf6515a998de9f0a20a673969ec5b2cade947764d0aaf1687da06871d108a23b5d1abb36884ff434c56edbbde09258f9d3c5d5fd16118075fcff12a9c7f2cbdf55954f47870cdb40d5183e2546cf35fd4fb74085c13ba359a28e871928fe6bb2a6767e8f64e502591a58c2f917122391aabe1cc915c1693eb7a78bd1ebfd7fa618c2985e766dbb5f038f9974f46e36a6577d12597ee7c915d90dbf34bff53d6e3aa1a1145a091cdcea79365e50575606bf8b58a870b4250ddd49ee99aab74db46dd17bc90666cb528daea7f97533a20bbe3a22337c7a2d5fc135fab)
(pk 9 43 0xc5529a6950492d760eaacb703be33c63a52fb723d6a28d72b0312edfb75d37bd8a15a554a62a2ebe4b558250de58bcaf81d729c617437866847f3642f9a6f1392606430b83bfaba8da8bb1a554beea5d4ef58dad39a5973dcd36e34d59ff52b5e52aae54f09b203aab38a9d24da8152b5217049fe868c686856afbf0bc95465a947672fc9727fa95ce950d2c6f781c16e74aa9e6c954344d5634704ed5135a0747f681947245753421f77d6ec0c74afe135599283d4a014354c2672ab584d134f871ee173193f7ecd881947764659e6cb87c74cc6da9747fd54ddb8a962a1aa51eb9863606f79ff68d12f58754f04b140e3d270ca5d2546b955b038fe13cd927e1f282d45b54ce40f0befcd752a225d8a5425e8eb747474e31964b49b9cc63298d024fd1d0adcef768c962142b94bd4a86825af0b91ce8651eb3e8699dce5e88e9b4393f7bd1e44ad6872ea4f54d94f6c0c2e2f3884b994bf478f58a0751e462845ed538b78e6e717a9e091688511d4e6f2553c1217d5b5d45e3d1685a1a135adaebb6289123ab37)))
(br 100
(pk 0 0 0x0)
(br 119
(pk 0 0 0x0)
(br 42
(pk 0 0 0x0)
(br 200
(br 60
(pk 8 44 0x3dc3df1e6d16bd266972d7a1a893284c12ba4d952e23b14dcd236afd44894a843f2e4ff8ae1d434d2ce5749b285769761ca736dfa75d968e95baa8c229a69556c9138cc6f513b5411f3e81196f5ab6653cd70ad60da0f10a975d44e5421db14914a902ff2d54e51d4aeca1a2ba36698ff5fdea1f245d93cdbac5614f62d3f90ec5e98bdce8dde8af98eb6446b0488f374eb784c2ec516918c2f745bcb46a55f1b72544b51d28569f1426f88ed51e8caa5cfb148717825b56a8b47bd33446b76475119dc6e8983)
(pk 9 39 0x8d8add6aa3c3b18a7f0992ddad7b95df44b9d1ebfb861fa76bd83fa53466d5617b3b90dee4b0b94f748c7f65d760b734f311dfab7175ef308245ef742a2c2f8d66d25a55a4b707432d52fc476f5fc7a9cedcf40ed585ef71307e8750286f6ba152e3a59c8d6c5144426996a83d760d9b5cacba56d9a36fccca7f09adc86124bc2e4b319b44730addd362b9afeab9b52ce9ee430da98c3a814342294c7caf9ba11adb34acd35b90c967f9b70c5486465b9d7f4ec26094aa94dd3756f3620617c6b344328503bf414ed51e075fc3e71876fd2cdce530eb8673611655ad56ec496edaa1a632e8b57ba2da373845099164b6bdef08aed65c5b12e9d8ae2a4b52fdce6109cdba10c9a60744ceb55bc1754e6c260e9fe493cd13d30bf4d87cdec228bbd5d5ea132c88e0726c1623ee8aebdb53570e2054a077968f7a9850ef75d6115bc0a5a9958a15a870fdaf2bccaa5c5e8d2f48f2e815fa2f12c7ae6542616d4bf36a54f7c494bb28863f0ed2cd8b4a6270fd0fc3a6517a266c40de49a128e3d6d4a6ec8b5bf08a27130f4f3dd34daa16c7ccc2c57e9fa2d62e7c471efcf8140e2b50f9f03b7a363abcb36bbd5d4471684ca6650eb6b566e1fccafd4a8d1ceec5039e356dda1da15b5529ee8dab53ab76ab3ea7248b5768d4ec12c515e651854a5e952052a9dadccafcdcd4f6c5dd1d23d9b0af049da7698cdf258ffaa9d348a93090c12adb173ebab7eb711eac4e348e6871fc658f58a2d5ed84ee2ba7b6aaeab711db555f4cd11ac7583))
(pk 8 33 0xa7a762362aad2b14f428247f4b6cce2798f40e6547278d57884b577ca3b15d305c0e329843b79a5615bde770488c54aed74dd53cca2352e83c3b1ea76097ac5afe35ed2236d41dfd3d4ff4395acd08eb3965ca8ac8a2454b034d9dd7b1e9bdaa32c46bf986ac9dd298ab71fd0ac73aaaa194789dbf5ba0e8b9228531936893fcbadd8b4ac129552afee98babfd588b52a5422b494b1251dd905a9ee9a3cb95fcc6c50481f5f8c65d6bd12fc235a3365d1ea5d7f29a9e31f686554bf51c876e2bac3feeadde5b157bab2666f6187112633d4390c0ef712aad3c6cfcd0a561db86a51788e8530a3c8c61f717a0e115bdba2d629c5aa32b5ee192cc6193795a4653628e69e325aeafefd3fc1d16eeaf60258b3b6bdc347bf4c66d43a6f87ab37))))))))))
(br 129
(br 161
(br 119
(pk 7 26 0x52abee53fc96ab8a529b2c0aea13c87a2c86610adb33fc2e239cc73dd7bab4c6fdb39b50ef2c0e077ee7376bed160cffa72c22ab4126f2565d7ba1cc253dafbb0ecee3d6ea677e6277655f6a1789bbfa78d7b3cd4a0e8593335)
(br 167
(pk 8 44 0x1a67fa76530b8251b4692d7b45a1ee51d174c7fd5aa96e80853b099b5d52d7d676452a9333e7387d268692d1a8722b8f53d67dcedf88e8d25e8d4f022e9950bd3276c6bad2f9e349ec5728d47a4969db10f9e100f6aa8722dadea7b0bee684f498ea8d0ba56094359f95087659f0ac756f81a549e78d5ac56e50f458d1ba757b38ae3a2270f5d36322dba6ae50baced0f6e8e78da7d3da555b68dc5baad3fc2a2ba966d642197271b94e28d4585c52d787e69b75aa4e59cbd412279b43d560ca86796ba3362a053b5f3645b95bd4a9242e0943c26ba21d287eab15244c6ad0c60146a2d4e135152a1fcd9ad7feda9)
(br 155
(pk 8 37 0xdeba9583afd12da36d5fa3990dee0937daa0b0988e3a8166cda698967690cda4929aea354ead9be131773e7ff12458a017b567e8e46f52f833546a73245b396b5876dd74c2e133bb554f669a358a0e92d079227f196098f5371b6225b6afd0584d3b04d7c38a76095d7eb6af16e83abda3362d59da5d429be599b4962909e1324b18da98d1a3fb5c9601ec0f1adba64836d54a6290b8e3148060b25aeb724cc0e13dc5079e4ab6bcecf1b50bb2a50755f4a9a826ab9e6d1b86a2bf5ae2902824fd02c7f6f3242b049bf0f5551aa56258245b41e1f99293d45afb1487abe1f0481d167316d975557e545559e73b0fe632e9222da3329ad1df1b9afd148deed14d2cc90bec0f6aa9539bf4d91fe1e39ced5546aab6bb084f15)
(br 109
(pk 6 22 0x3b916878594faa3049e6b38fe4eccd00d57196d45af5d2058d0f6e50f4f2cff4ce623aaab144e354d98a3d1aa2da372922631036bab62ef4d51a8b5f)
(br 102
(pk 7 32 0x458a6ad6d4c405b98fe3ec0f03b8b50a355f5d253eabdb934d67764270ea9d3b3baec13c54a8064a8ea610adbd4a17e0b717388e61459e42b0535da5a35575fb758a790ad17ee776a13c6ec8e20b6bc5731066cfd970484cf215a8a2bc3e957643f56d175f39aac6bd7edffea3352fdb5c0a85)
(br 100
(pk 6 20 0x4ddbf5b542af6711ceba959e7a6270433f92ccaa746a768bc72ccc2dd6a24cc1203a650594d75ca95a764b46c12e746ce9e44f36ab)
(br 175
(pk 6 15 0x74ece615282c7f31b95bad79881d2ea767f92b15a4155283ce21725bec10f39fe2368a8ded46b6e53b25aaf4aece939d)
(br 163
(pk 8 30 0x18e12443605d95d3641b3cc9c9ddca71f89feaba8acb87cc45297daaba67f0fdc3196090092936a6f6e9ddaaa4f5693f33526946c8aaf1fece83dca37b174d2abaae8811e8cb5d5ba1f72cec123fd5c59dda46c7f30bb575107dc5b1d2e98a2797298cd8b3cedaf63003739c65ffbb951a1f82def86fd8734692c756f1eaf985f41e01b14df639240ef2d2a23af6d19f7368689ca1abda2c96491488e7f05aaa836050ec1da5)
(br 179
(pk 8 34 0x2ca040ea5295033b0fdbf1490f7a53b2e85d1090d8a9d9fea53d466e992259b9e7581e8f6276f05d3d03a94273a6984f075cd3259cb556fdf9836abc524b73967b4df13a7a97c1057cd4ee543cbf149be3e075d3ab2757b0ce8d99402bb1480b3fe71a6cb2a585ed16d3b2747a9d83a9b6f29b0810d2c6b9d36120b28d3ff3eb3b74dd856a167e35a5f7c66885f37cc2bb4acb3b9e76091d155e32c5dced2d5abab96ae0ee5946a764b6f8105b474a2735ee74ad977e53bfa74c2b40a743e215d256a59bfb)
(pk 9 44 0x645f93f884ff7383a4b4ac4b8068d6cc768b2ca3a29ed198b65f9228d7392d9f83365d5783619cd368dea0b4350a35ee730fbaeaf9a36a73f87e7f8471ea56966c0ececa7ca504a56c542b7eed46a761244feefd07fddc500d2f95d10fc659fe8d52b7f36a6ab00eae92d57434cabb73964a69321af9b2efdc70f76a053fd4e071b5ed03ac25aa56595d4548eb64492074ec0aa73ba364b5d825d3ab37d9c0c3afcfacede542e1a56ab8cb075744030fdea012666fa54e59b58a021aefbbb4a09cb36a3de0627dfa737a4a6e84b95ec0e8d82cde7f2765cff27e9eda309e9d8537390d5725b08e739aaf9f7e14bece533aaf27e3471d23a20177a68aeaf17fe1f9a6ec97a0739613d4e9ed9725b467fcc60ef69f0ba17aae8b16aca473aebf4e63d4692cfd10a6c4af9ce63d46ecd1046b1396aabdb925aec219dd9c5153a94ec9647aa524b225c8b978b75eedf9e5457a4a651d5672c1613259feca2b84f3ba768d17497b5155235ce8b14d0d319fe5d76aacc213f759f9a10fd6b6a9c93ba36ecaec96c886eaae8d81d1881a5f515b313a4d56639d9beceba9ba9d8b683d455392ce5a367fa943f4febd70c163474ab143f4aabad9f0be359a25d5bb3b6a21fd678d514dd4ed1b166152fb9e66f1fec27c6eb57dc3383ac89245eea59faa30395ac1b00c7a775d4391d128248814df65dca5903824fd9587e78d1a9d8fd3fd560b0ed940ebdb221fa56a709e8d0753b291f))))))))))
(br 126
(br 100
(pk 9 51 0xcbbb4ee3a28d8b54e1f39c36a1bd56b68d07a0ce4b4fb6adb5d1ad519dd973fd4e2d653c8333250e95853f71785d4f6699c67fdca159fe29515ba8781c228af3a1746bbe1376a2ca08e11acb2a71fda3a7a0f4aa1c3f3c8b5ea0c6865fb9df932add7a10c7abd2ebd1066785339923845b6aaabd07a5f4f6a729836a8d54a57fa34765dca7fdba62b6a2bd2fbd60da0f5ad1b5baaf53b2ee542a8add36f0c6b109f616615ed0f0385d3fdafa78cb7ebd62ffedde8d68e84c7532507a9714b6c0e25d6b05c58b41b58cbaf44d906d6b7e5451082c5b3b1fddf7e978575ecbd7eb86c538f6a1c3f3c9dbeac66cf189f5584d97edfaa3629c9409a6adb86a2884a6e532856954310367e3869eda9dca38457ac9f92454bf462bb72bb56e770fbf5ce53032fd8966d7a1f738158a78d2fb22992215ecbe5d1c5b168e16459caa368ca3ab6e55169ed753a546b1520701c2e8f2ea27adf22dbf25046b3bb864894d5b02b5454a9d3664c5c1a973c87e2e9dc9134c2b2fd450987eadb2e0b3153b5dda3fbf61c54da94d33af9bf35acbe520a0f1c2abdd1c74ba13422b8061c47f2e8baca2daaf1961522f9ceea8d5707ae64b720531873c19282c0a2edb13a86076eb869eddf6d86705b9cff0f9f08de941325519392c9a6811684f43d5648af6ada785d31ea8a4170e21b754505815df369787e79c1)
(br 109
(pk 7 34 0x39b1434c6ed4d808575af3b1f355dda16090fb7ec56a215b9def164f4a098c9137c2621cdbd74f17ab3a6d1d3bbf5aeed1e8b65a8e10fed54dfd8ea2a4ff55c127662d4e5f93b2e97ed75398c75612a324536a2bb4ff4741227061fbc40f574ee53482cfd19a8aed7e4a84c52a262d8e89c97342b67c12e18af02b5dfa1eb5db3769bc3e7f4754bb0452c58781)
(br 165
(pk 8 37 0x1337eee8575ed973bb955a593fc6b73bbec8aa9245fa636d45d62649b36d54c5d13eda9898dbaf74694c5a114ff738f8dab5d671fd6b29b9c94e25d06c5a488ba4139d0d29eff0ef67edca06b94914d934153bdd0e713bb74245f0f139e61be712f53a5fbdc57738bc130f2e994c60eecb86c5831fa63ad42a1a772e9b40a534cebb7e6df81286af60511e9ed707fc3dba496b92814baec81dc316825cf06651aa01ce80685f041764e34a81cde0931fbb16dc3fdb5489cef75edfa432f95ace4a9ce581cc6c0e74eedfa362fab4743f)
(br 88
(pk 9 33 0x24b75df3bfb3282e5d7bd15d6f8d2fb2efcaecbd53b22bd9dcb24e81773bc492bbf6f45f965cdf5ecb2d9995916ecec12c8a7daac4fb50fd0e7a995ae5f8f574454804da5a9dd1d539e4bd3887bc0922654743b6e8f40b6e2d96a3842b7bcbf1d67448a3a3fa18bc244bd1d51d32db9c45e09a79ef2a0fee7171b7da2f0ac5730aac127fb9487ee134abf313340ace0b558566bc7abf066bacf1ba3a5f09b3f4f60968e9ea7737ec3f1aed7aec3d5d8a1c42b04985ce494097eda9cfee358f9bd6e69e353fd8763852a8e8a79ce7756873dc0a531adcd3115d360b11c7ad5629caa785c2b40ace36e76656bc5ea76387ddbe5aeb142bb3c6d735c5ee5765b90588e5c9fe43f73bfda551d4381c38f9c92533c6ad9ddae87ab5d5ec3fe1881d7a1e35e1edd32db99283d4e5aa3a2da547a537889c355bacaf110d6ef15eb22a06aaf41e0b4ac4abd992f25b928faf3faac3f0286cf9cbbaf2f1f6f5878ba1ceec5fd1b52ea7605fb54e7711ca62f048af59c9dee8f5eee62a5fa1355d8e6fd576a8f5fa857ba180b5f84dbf429672e90daf7be1e64b2283536c513899b545784cbd4d9ffba78c2b04d3fec4b9be1f814574757b0ed0f162d)
(br 60
(pk 8 36 0x1c5baf8cd94bebacd11ade5a9c571787cca07e2cba93789fe46c129b7bebcd94bebadf19a167e17db92d5cd7e62b88ec717b94c6652367f825ca9b40ee9374f392a7fb475757a8ef47a61d7a366dc3a3941e69aae7fa9e97d75b2e2d72a9c5e17184ff0572eebf6a97cd11adb6dfa35ca959a6a73797a8762babe36e4eeb39fc30fbc917bb462baf6a76ba9e7f97a1f22cdf4a8ae07f16bddae2bb9d9bb5b39c91adcd3bb94176283dba7153ca7a1ad7bc50e73090fc19b52ebdc7aef9dddafd39cb23f97e2bb2e8d9dc3bc6b342bb41e3ad2b38a9e5d6264b73f66822f02c3c3f)
(br 187
(pk 0 0 0x0)
(br 158
(pk 9 44 0xc2a7429245a738b6b9aaa7d59a0be3734d33c8061731378d7129c68577ce7163e59faa355b464fcc7f61f8252cb54c22475cf2879da673c651c4ec357509a9df9b9a953cb66b770d5b392bda6716ed486f89b2f52f5df248059b2baaddef3b71ae8f967e2199a711d49221630fe0575a5541e97dfa3f92085f41a8da5639d4f85272baf24eecb8845d107ce8d6fc034aeb877ba11442fb6d76698f41637b14d94cee418ba9c0a42c386f9d41d3d970feae2d1658e870bb6ad71775402bdbbe174e2e336b7532527aeddf7ba0d78bf53d8d6869295b5e9a09dc4be8677342c89e5eefdfb52e1fbd40b1683e1e1d89c7dab4947af74985b53d759fbd4927dbf79c3f5d8b420c94b56370d549259faaf77a72d3db465f89d7543c0a2142a1c5d8b4be2d18fdd975143f7e4e2f59da0f3c677dd2ea2ae55d2b334b2a601efc9e4515ad4ed57acee1adc89d06a0f55e2d0fde24977dba1235eae5953d0e9d65c0306c471e85df6f12f5df7ef690d087ce737bb3f0be6fbd4472fd7b388fe8e53daec428deeb03538b44bbd169f64502836fcceedab2271bb5951d)
(pk 8 30 0x22db55da9dce6a8b4e657820b2e6d2489c0a2ebde9db9cc6adee8df40af4ca56c868d6ea1daa04b6a7fb9a436ab50a5625c872bb3f3661e3d6fc5ae19947ebb5cc86e7169957b17b088ec445d3c86fd5ec5b8aa5c162920de4be347253e05729b4d346cff05b155753c2e628ea7a689e45a735b515d2b5d9a6f5739954e669fef752ee5218b4f2c22f3f87e073cb4a88e5941af605275e5a9edb4ed2a1704be3482df89f1d13c87e297aeea047ac51968edb9063fbcb2489da313acae517984f2713fc12c56aa2c2e4ef68eaa7be355cc77502da8f145bb52a820ee9e32e52abaa36093fdb5434711fd0d817c6612ffddebfb))))))))
(br 109
(pk 0 0 0x0)
(br 88
(pk 8 39 0x2197e6afd8f912a2080699281a93d9cb2e935ac02d72e4a62f4a9a15140a2aef79498a952c3bc7be3b98d7f7bdbbead8b506f13c5b62521988bc0abb3694dae835d05e521428cde927e010be1340ab679bb3cefc28e45728283cdeefadc7a575cdaea296a07adbc34b65d760516a0dc575b952f8e67b9cd740f68e41b4abf365cc5df00f6daeb78aedae7fa9d6b3423d28283d455ec4a2d35d3abdab76ec0c2fb5774ab59ce62f6f79c5c965df9bf217ce6ef9febb55a0f1aa152c5a3de75aa73a54bf3b)
(pk 9 42 0x2f0e9a2c8a78cd0b2edb3fef546cd30bdea2b84d76593faf9ae942a9c4e2cee9c417ecef67d8bebe29d34b42d833fcaba596e0b12975ae2d96a1594cc64b7e42994bf47aabb0378989fe2beeaeb765ff81d4e790d76efe98cc79c7a133fdff856a292ebe29874b79da95765ad577969d81cba0e8e1bde3d3ccba25ddf552bdfe97e7ed7da85f9ae9734ff5398d3b3c2f8d75a5f78bff03aaea56e83a3e0775c4b629a059c0f5e86a14f37a402293116b8b79768e47cd339f097c99a5c9e686aadfa4fc26ab98d3b378de8e45b13e53ebe6384f84a8972a29fe8cda976bb26988e536fc79fea6767e636ea4f6b84d574dfb1fbbaaf894c4ba134aa0822a51d466f17642b25a8a9da77a1cba08f4c6a75ad4a052683a7e969bcbcd4425babe7118181c1d25af68d8568103b4bee2854e0ad3ade791cdef13eae380506528fe3a89cbf1e94d06c4219aa9452c0f5d697c2289f606dd56cf26f16d0a276afd8b43581d7b314aa6f96402f57d8d54a97cde32da8b66ab8b4277901d4a63aa5f361cd0d38d1b6dc982cf0a8a72dfa6e8a44ef5038568dbd2b74e975fbae435fab71ad5ab5af60707496a62e98c4efd175fa66b6619d3507f625c1b0624d4ddec3bb755c0e356f27433bbe835edaab5a6dea59268b4d085f539ffdb67)))))
(br 126
(br 109
(pk 9 52 0xb53b12ed455b474472fc65aea5e90cee3bdb8a90ed4e7f825164fd7f7eaae798109c9d8e6bff59cff5fc0a5528e1708a8cdfaed7e61f08e810ac7f7bc3251d8a65cf9a23aa0cdf10def34c7f2978111a0ca5c579a62341cecf5750dfd50cbe328ee84c54e69b516dace1712c8821af7b52bf95f4bc0bb90d76b6afd328ea1bf127a53ed559f93316dcadb244b56a269bd6df8884e7715220653e3a2e82545da23469bedb00c87eed98cb67297ce373a542189624daa9e27daf7bbb4d0b4fa0f27e6f96442bfbf0947066c89c6d54c96728f796b3a542c65aa31d2cbb9412115b36296a69bdf56493cfdbd43f03813c5d65c27a0d4d339a10b9ddf187e2a6040e48a0f645549aa3e97c2f8d6796a2b3aeaa793f38d4e14bacea2c49dfed361bed45670fd7f3d111ad2f9c73b04aae16dfad996ad1876ad9feba9c64fd7f06c3f4db5173a8aed04d5a3b0e55c287f5ef04777e8fe15b7aed5f)
(br 165
(br 153
(pk 3 7 0x3f324b6a8929b66a7)
(br 100
(pk 4 13 0x62afe46f76d8e12d41f6289a208bd57a1dcd)
(br 105
(pk 5 17 0xfb6a0948b03434ba2f87addf965c4e054aacec5)
(br 107
(pk 8 31 0x2ce3dedd7f389dd1687a05135a8cc511d62f08a0b7f7f59e4ba23ee806a6779234714527ba1345ff9472d4e30387f2f1ac75bde1585d164e876285ec7312fcee3aa243e092826cece1711e2e2b922852ae48b7c756eafefd1754ead00a3cff02fa8ed4a099283c1057f219662cd04d90ea3ecfc1f53a1cee01299febf848be1e8ebb20513827dd4da1ea794d1e952e851bb21f499be70cef9645c28c2f9a2fc8d62313ef110b529d0fa4c548aeeca3a775ec258aa7b71ba925f9b5df0956eca505ffa243e12ed47f43a1a5d31a3ae70773)
(pk 9 37 0x6a8ff94ffb8e888e32b9eb4c43ee82074bc759452bb145fb67ba1705edf15d36e70ba1ba3a330ce772974987c23ab7dcf84511d662c52ea0693343c2e3543a116ebd66fa1e437b9c92cda99505db8e1388daaced718d672eb10bbdf0f478aea7458ef84fdabf57f6b98919c4c941e17d1d3cc3b628bc024932b799f1d4dd5fc1d3fcba636e1308e0e84c7f2ea240e9bf700d45a671447596f8a0279759f65493fe5e173793bf0a7b12ac536877b62f0fa365e88e773cb551ad731a14e2878c60e78cb90ad128b10a1d03b0382db514279aec7cd4b84ceee76b87594d91d625cc6ab9bd0f10bf401bfa208ae0755a5eb70b91b9a059b53fe5d6bab65eb3e896efbaa3145752d4a3856f7bf47fdb55fe2d338eb6285d0e9785c9cc705ff03f74aa49b66dba79b7e9047cd4e62215ec86b1a251d3d6437b8f9b22c0cc6daade897729eb3ba4b6dd04571244ada93315dce777ac914d14751abf8970fa9a1a090b9180e05059c412e74f65eafe058a4a677315ec472387a04328229dc5c7ca675f33e1441207ba0ba38a22178a145702ace9336975ce03022b9f1c5081457729b487eee843f523ab4e32c1f62b1b70c4426d1390d9412631eb65318242e468143cbdce7473cdadcdec56fd174f08e131ce62492ebd6c7119d47b2e8b87)))))
(br 107
(pk 9 35 0x3a18f289388c792d69f65c50a3abfb5c4a9d539667708be33925056f4474486163a3c0e4ca1f73b989f6a35aed2b439fe091af2545afe2b9245ead0ec75b863d369dc221ac2b6fcb545a76f4afeca8746c1130833479a20da745776938cadd11c4e114864899ac54edce21f16ed533fcee5946c0aab04a1a319dddb0e0dbba159747aca878244e0515c7f2f7308d0f2d0fe9da2c653bbf44ec7478450e11486212e98d6eab2ddb5558b446fd3be2a3a3f9b57389c5a772c85cba11ed1751d559ff1fc7a5ee6a704b19b26dda289dd1b7e85d0ab73ec4a15845da8b38c9d079be89498fe2763d44a4f7492a7169be7904ce2c4bba814d8ae71b9ada8250d7e98ddac218cbb12ed68c2efd42a3db5225dc6b4befcc12719e50d15d2ae724fd9a2314da4dda4fc0ae19dc12abd078eb1521dab6868bb4f196d54caa70fbeedd563fb9d9c08cafceb756a26be07)
(br 153
(pk 0 0 0x0)
(br 147
(br 117
(pk 9 39 0x3b454ba389f15d06aed2b03a364abed02efa4d5a8d925741b12bb52cd399283d8a2fe8731297d966762f0fe235b9be7130bed0ac881c92c61d8c53b62a74e6f7650b80be712bef2f4c8f65e493913ecfcb9499227f066a287e01a74c210d6e3f9afe70fc1b03aeb228f51554c3cff7e57b2aec8b5c522398cf12e4c574ff0fc2505974c2177a9cfaf0fd163e55710ede1e27da99283d8a2f16e725af2189ce6f5568bc2ed75d4290ef7789cd1e274be6f81c46c6d9cec3b0bf3188e6fbf5b6689ccf2649395dbc979683cbd1f2adb469300d12ed3f82d3a6145a76c53fc3b65cf80bb96fc8973e8e4d9475cd645456ccf5d75d5deb2ea734d1b31792d1bb49b0ba3deabf91a7b094bd765a356d5746d366145a3c47f6270fd6da25a3cf9fcc2ca0dba387695b8687628acf310e8639d3b1f28e4a7d2099299ce4aeabb46d06b544a628f43ae83661644bb314787d9146aaead3febdb1b2e217695a8f7a9162549bd4bb3b41a51ce20da1f5d130f41efca3a7989c3b39924cb67)
(br 113
(br 158
(pk 7 21 0x75ff9c97e9b54ecb7468fe0eaea557e507a8ad9bf51267e48bf4ba5eb77dd9710928a2c880eaeb6a53515b37e985971085c7fed03d09fdad729b669d8762c3b512f74d85ceecb9650b16635b88b7bcef3e0b0ea3612a2c077dceeba724597b9dd0c323feebf5b5fb)
(pk 9 43 0x8b6eb661596a12bfd1b4f60b0e99a3fa677a26cb2ed785390aeceff65356af623a36136299a0bdb7c6730390c6d8ff7f39b5e9d4757b119ddd96281c168f77f3e19235768d8945e1dc7a4661377ede8b7243398c26f9dc6b1e9e4fe0b34fc5f181c768f4f26f90c32d70e8db47922806aeb6454be9ec46f52f432133bfbcfef701d42dfddad790c3f8c9b2efa246f7ec0e0b62e7d7426f76fe3ec7a610be2f652e8f97924e5b97e695b5c0328effc16253f9e35461d94d8af8d3d87ee6a754e8911feaea46afe0ebb5e90388ddf5ece6890ed8a33e6a512a76bcdaed613259cbd15c29ecd324aef8aeaef40355277630b83d30b57c43b5a3f7ab6592473e0b3fa5f46c54aec2e2b97a05a7b3fe4e499a34916a88c4713ed54b530b5e435d9642e633f31eb54b2631488e68fdc5111b5ebb77f3e8d966d4fdb5f6a1794d1e8d5edb521b542e3b8951ebb298bd6f51b55ed55975d5af42bb2958f42e14fc5af5d9dc86176dae82f1bf611899ff195b55edaa4d974ff924c943dbb2daf8bc977ac8aeae6a3d8dae7bb5624e6079d81f90ce7ee2b8bc5d32af6257e82c7a5e88ddf2fcf2dabb4e7e2f8c44f336a07edd2c9fec56117e3d11cd8059f3ccbd0ea7b68dda73038fdd998ccf9a6baba806a281cbd3fe7f07a0b68c3bcd0528d2aae8aea97cd967e018e155e9ed768d46d8acbbb50af13cdc34acee1d318b29b3fcbbba193cbf4d998cbad42ba2e8e83d76a2bff3ccff9ffed883d0ed7b491298c466f806ba1266177da5f28e2f5f61737d3db547f5ef740ec5b7))
(br 103
(pk 8 38 0x3a87abe1581d32a6eceba98c6fc260b6ba9d7f43fddf1b9a59ba16288e171eb547bcd30e9ba69b29b2f594c2e3d7eaea158aed9844da974d36e8582eedaf426e2810e2bd11ebef8dcd9b3cc655b894ffb6a0060b0ef3ba167d12e696a1755ecfda59dced554e6300abe7ba6d5f1ddce8b334425d67ecee696aa2bded53cf6a64a0f045ce536aa54e20111d951232276a744ae86376b50a552a2ce4f1820a0d4a9c941e72c3fee796aab5a36d9bd6abd9d554509471d2e6a8acb9e61586749b15aefd87)
(br 115
(pk 9 38 0x2f7693303947244b5475ef05bd6773cb2271876eca35aea71e316e18757cd2b256326c9c90bd8c2e67ffabf82edb78bf4924ec1d318d6689c659afe87fb8360715787bb28eea9aacae86dc7a04f77150e7104d6ebf864ed5681d4eb71eb6e150e7146d5f1bd324d308a7672c2e5bb9cee2ba042edb088bd0adce813b92bf2f7af643dce7703c5abfb5244daafe8724a05b6c557cc941ecfdf91d61708fe9ba952fefd39aeb4a34be288a13c9dc45977bcb56fdeb53b3e239ba772d5df70dfa69afecf91b9a62dba36f8d3b1da190084d3d94dbff75bd7d94c5002ca253fe5ebde2388deb43d2b5fd0fe26cb9aaf9c58c08a1d852baf8c81e3a2a8cd96e4b941eb5aea95aed1b469ff43dfa63233081c7585db6955cd475027157cbe6cf305ffb87f9c4087c1d4ef482d5f7614beb58a213cbd43d9c96a17c3187c2e877b440d519e32cc2b6b94db55159708903fa87fb9360e89a0f46ebee69470bb3e730cb4ab66857a9b519441325fadf9e1365aeb585c536bbb93b87bd60766c8c6b9194532bd5fa87aaed98442fda4fc55cc65d2fcea01a0821468cdb938cf2599a65ec8e3d3da19d5064999a67bef6f67)
(pk 9 42 0xf70c9333cab4c6851420da34bf3ba364964507a5623bff3423e6d7b7e9d91d6ea779f6a108a6ebfcf47f2a103a1e9b1adce1737c0f5d0bfe3e8f0654d57af9b9c4bb3e545ef315ee8b6ecd81c9b0c87d8a367f99f1795015b2c9a3dda87b669549f9c672c5087c860b3b6ce544f22a51b7e85cc43679f62fbc910ed6755cf37c68e468ecbbd54534dff82dfa31c3d02da83b6efb8d5f7b141d6d66d1b0b9fc0ec2126c6fd6ebd2851d4425313e254a8f974c557a3da060d91e17298ecaf6c64a68b46a29943bcfa6d208f13187422b39be6ab09f081caea3585c53da97deae73b81d7394cee612442227d02d032c9f0833058ca932476a245ba3d9da3ce1a04ad434be1fb3f05a7b7ab467fb6f3e8d81fdc630bb6cca1db668dbb50afdc5b71ceca6318f3e79a3a7390d8aae1ebb87e45f6a1e172f)))))
(br 103
(pk 9 39 0x7bd978b4098cff8b6a281d4088c71613415d678ce4b3f53deb08a2b98fbe97d2b2277575728450f2a2194a3539642e0bcb6590bbba1c44b86a753d07a573b43ce368c2b77d0ad781d0ca4dba537354f47237a505078209cb2d51e15a04ee3fd1a939db14867657f7be24f1966a70dedda78a78d890fbddda78c2b24b085e893b8baeb221eeefa244baf5fd4ecba0f7355b28e7742b88bfa7672dcd1fc758f4bd4f317c687b196be64fc10507a15e96d9fe610e1dfdfe61893ba3965c3243dd1a3b1594074677b9dd2621edf9dddf7ba5f73986242f7f3cbf2c51fcca85da9ef0ac9dc3a5527e235bbdd8add24de2db2ebdd4bb9e25914efa4cbd7453a44bd6b76445ca3bf20bbc5b65e922657342fdd325e8a3928e17d8a97cf18d6b76451fd7f4976864d577d8a496da3dee87affb51bcb262c55fdb5249dd3add856300e9c77e951036aae764487ef47283cff30a1c854ebcb7bd3b07440c12c8924cbaa32c7bdc41d3d62bdc5ab5e2764978bcb9eda36457c6c5074bcf19721587de965c32d9847d56d881b5542a1cc217ba8bde0ea55eb30a9e192cb550e7bbb179f37d0d126f710805da111fd1e4308a192c8b28b776a17e6b76fc466f924c67a2e8fe6321add1b1388c2ea2b2efd0acca19435b6da9ddbc29c3a11f146c5d434ca6f08806176dbf2a5cdf0fb2ea2a2e76954a3a0d0c824ef12e7214a5d12857694cc24365c166512b479f0cadc548244710a36a2a1ad9b6b5767)
(pk 9 41 0x67d569b03a04bf825b53bb4695966a740a9e6f22d7f28e83d2a23aca9da4ceee530825c499bcb628768122d02bf825eeeca3a1d994c271629244cbd8ac95bf4260912bde1755c7a8153d6e239c40fbb9f7fe869ce7185c4e1102a51b5570db619c628937a2d942b28aadda8250d39c3e776cd3b85b38ee537bafe2344b7ec50accadd0f6aef78af17f3185c8cbc32eea1e0e82d91440d917651d21b035fc12194294e2ce21957b23088250d769fa87be346fdd1d734e26f3ca04c2b7366dabb5faee019eebd9ddba43059e2437adaa932e58a8d644cd7fe35aea5ab46159ff1ddee35b46ba6ca56632343c2e955577351d38a0412a797cd9e603a2c3223392ada519228e936b70cf68818e13cd4e7a8f58a654587a0711cdbff5d42b0b9e6716f1d63d646078907ac568c75a05bb365e1c6efcec220e85645fe9e6bab46ed0f42b08ed4e26342bbb11bc3ef7299dc40d20bf31d6c885d9f3c225cd96a27915c3286825dada9246f1ea9c936e112d4e367739d1fcfd0ba9d12c5768a526a7a1a00e9500dfbee62b3888435677ecd83a8953a672f90befccf271836173cc3e633fb0a3a1fb2ed193693c40d708334744f9475fd5a0db5e896285d3fdbf9f3cdd96a2430fef513b62f73fdc450a9e950ec1d0c67644b15c376aea393c6cbaf61da8b9f3cc473f44a5d4aa78d06a0f55d7b76d9d8427aeb560945b9a3c628143c920d7a767ae756334fef2d914a0a0d7fe8f34d3da0574f1a3afc87613b3d24a4c0353c29dd12c52f457876e74ea041d6346d4f0b87f869e6bab5c2e98bb52677731fdfae69e47543d7552e1773b5d3a13b38568b049336f87)))))))
(br 161
(br 119
(br 93
(pk 7 25 0x2fe4b1adbf56a1e5313bb40e9bc0b6ebb4de792e499bf29542b661590c461fab94c0e4912d745fc5bf6ce6d016275aceeed2e506a8a01ace950eccabd856f2d1988ed5712fe1f32888164898d7b7bdb35b96475458755f35)
(br 109
(pk 7 25 0x466207cf24cef65d03b5137cbd0fc86e6a789c3d07a6f90c6ebf87ea713bdc3aaf82e252afd0ecd50d5b8250f06e7aa507a37d57d922aa96bc0a331ad4eada1e48a1c245238581d7f368cb13985ee2229f4ad54498a3c3f1e88e1587ba3df65faf54e8945bc934d0f4a7bdbf45c3ca38f605fa9559c6a2589f245ff87ebdbdc7acbbf57f0b6f)
(pk 9 49 0x459bf1cefb5007695fa42892199a1173149dc470faed19b86d75ac7537d0add6500d4ea1ce21950b4bf6b7ad185d2b3fdca1e9ff4f298255f56bb44e13a5837f776a14235d4beaa4a0a3df90ac4204cf1ceeba2131449185697d5497a19df97a4b2172981cc3167153b5c5490d4565c161e82d76895bfe96a35a9e08c0ef2dcc4e6153d764b57dee9d87bceef6fb57c6ef4a7b6ba9e27434ee6103b1a9d54a3df9244421183bfa5aa8a22879eeed43c6e0f5169dc0856796e985cd5aa784bf77d9c4850b0befccd11ad2a87b4f94119634753a9ec8824c36e5ab5eae00b27d561005c58fa14c21d088dd1e89139fead3b975ae3a85d8e07237da1ebb7b81d42986dc370bb86490ec1d0933bbdbf25aa5b7d9cda52822fd25a763fd3b03b163e4f08069b227c3f52a3c9616347514b9729dcf55b466a7af61712e63181efb6a225cdf319fe716fc0e6884500938a3db6dbe3e8b3d76c4b0a15b30ec47e3bf5ae8911c4b4ade27f8eafb1c248bbd4a84f466b3b2e5376b5e5fe2daa6c89f1ad1e6d6baae1da147cbf492168698c37c3ac209f71ee0b4976bf5b3429da7aa8c1b2d50d5ec5781c2b04a9e95270e6df309f092294faea9ec70b66dca1caa314251c1996a488970396db7e370fd16be6ab82c513fdae8687617259a2623a8921d94d2af70adcaa7310bb5db36eaae6330f6a141247c47f57f3b85727049181f32a3d96678d6b26662799722759d7b08c17fa954f84961daf9bed4b8f6e2ddef139ddf68711daaf71ee438b11de59fedc8760dab51d4492225d6e11de58977471f2a706d6e859d89daa8cdae6ca9e1678d7b0acc2e204e470b7b85cb576a1cc66981df661116f35)))
(br 127
(br 108
(pk 9 39 0xff2e8bd1e92d3a4302ceeba53eaa51b7a922a29e4439852eae2ea1d3bfa2e99412e792fcf486a2b86490ba9d7b409852cb910f1c474a3298c4fab36b859c8eb796d72f60b1f326648b46fca8a6287885ce8692c0b32a3a66a7b44b22fcb46ba9ceae3983bfb6709b5ecca86c0c5b435fa5a972798972660770c3f0ed128703baa69d2b556e5a32459ca3c2298d563d02c7a5ec3d2a2a6a89cd31185d32bca1ae94798c0ecfc9d97655e5856610b9226a6e87e811552cdf96aa9e437e8d6a292237a976fdaaab258147ad4217c9f8d6ba2175d427bf5a33b856ae87a7b3d40ad1a975582456677ce01eabd74507a5629a25b525a1cee623acb327e610fd7653c96472a237ac731f9d7449aead6a7fd56858dd6bc570b21b54f2616fdfae1a069474ce2aaaa4b2c72598d748d1d9fa8afc856699afd9b4a55d84b4994ccd474464cc866f5d98b7442afbff73aeaa92cb5e26d0e955a13c2c915ed0d136de898109)
(br 102
(pk 9 42 0x1f736bb44a9e7345aeafd5fc1b0385ce5a5439edb9de93114519b95aa3a80bfb25daca847cc4ba155b7966d6b936da85d5a857282dae9264a556ea0f29aed4f4ac613df9c5febbf084f36b54a683d19aed2a16e9e206684a3aaf1d766dc9aeff23a21dbca6abe727e4e43b6b9b495a5a9e64aed740e29a1c5594cdedb5d316cd1e4fcb24b038f76f13a1e54c3b532507a9f7f7109c4cc5785dbf55c027756d3d9a62b8f50787e018335d7dc1b5ec4ba9e8b39895f7a2c6a2b38a57e4936402d54ab9a850b12ebd886bffbbcb1d40e21a565dd729f3ccc286b79ce4b32aad0e8f3153d75bb3ecde6129f12ef76818068d1c753fd5b6bbf097c9e6077966d51624611ea54e73156f6afcb5c755d59773545c52ece68925a9ecf9e473aba54abc58037ddfc0ebdeececf1bb21507e073fe3082d4f258f58a4eccaa7b14b63ad9ca54e5a25aeda90ca39e30ad757b3c8f76d66e2d97514857289d97fd14ceea2b1d4e4325a7b12c2cc4f1b5d12e756cd35d976719dbd10663ac1b53c2b6e986ff5f5291ee190ce2d56bcca636d4da9e5aa8f44112eba416cb92c9f9e36e5de8062d87e19c4757d7b7345759c279bf2659ab4b9176142ea5c6d5e38e010ba7b43994c68577276bf8064b1536ac54f116bf98cf336d4bde0b0877447505922cfdc377a799a106daabb2a5db6a715e4652b6af2d4c9fb9dbf0a8f2934782ce2c51753cc2ab3100cc587bb672d70e2ab6fb14be5e5be33b8977a2ef5aead5154e2959711cb314aadbe5305cedf985dba7987e073159d2b3c44b5fd16bb368a52b4ecb96f836777e6173255aba271d7121d)
(br 114
(pk 9 46 0x6d4ba21e073e93c6b474b54487683d1cae929f27ecfcd14f6ec89768cff435ee0ad4e5d3ba1af768c3b2f5ef67ea78971283dd093f9b26cf5fade09bf7aeadf0f09058e7aa6f814abff7c082daa78c9f83334ca85ff94fae881c9e6ce55b1d51b15eb3b7a1a409ea0f67e32d6b37dfabf8772cc3f6d5fab5aed8a9ea72ea9749b542e899b33e818729aeb49e97dba0516773efc5f8561fb40d3385f7e6aaa0198da89c6775d608278d27b5572bbd67ead82c9cbf52fa2dba9eda342a1e6d9c9128759cf5079bfeebafd9b415ee6bdc3b448ead9b5d0e869cb53ddebf5d9538bd2e5b5d53694cdf02896ef59cbf54f6a8e897e53e2416ad8965fb46bafba1daafd9a6734aa2e048926d7f6068139cf29379615afea787e868e507881a7b67e3d43da9d2a64b79b40a28a9653090f7de1e2a0a7f62bdaaf7896d55fd3a4fdca2b9dcc50e64876fd73e7cdf4aab6799b10328e83dde9a65fd4f7353a4b1557e4bd37c7577a651e9cc1b34cc941ead824f729e62e74f69d7ee7f5e1678cf74387e5ca3685514c5f63d335fa04a15f63d44a377f3cba79cf757505fa59ccde7715d4f9b0fccf82b740f637a64a0f46cb3639e4a61b7362be7fddaaad94f05966ceba87adf8788756d4f29cd815ee8e5de950a3d81ea7399e4df15ab)
(br 105
(pk 9 45 0xc4af83a8f09e1daecc2dd2c817e262965c8851207496d794d4542a1e89025889f6abc450ed404b54a7ef077663fc7ad73bb54522af724e342bdc1b0be6fb561e6481dbaba5e29583a1de7c29f6a3a97edf9e5ca2167d129306d2b08a0537c870936bdcc987bb2072076befc9e62a6ccdac8b149637875bad78e6e7f13965fdbf25bdcff3b81c814bd6cd5b70c77796d9bde1ebe6e543d9e36453252783679ae937cb56abc58a090ec62ceccaf770de2d7ee8ae44bdc9151c992072731441b6e8762137c0a2b9e6534743a5ce7c79a7b5cda9ff6cdaf7fea7aea212988e5c8250f678c04b35af2e61e1db74ca2378a36c4bf81dba5e83b5f1e5ba6539abe0ed9c37c3a249609499b5eea7967af99295328767b8758a25abe0ea99e62ababd8fb6fd8a8e89f6b8ae9d7966f8149cb52652e4e3337de1d88ef72f5aaba81d6728e78ceeb847533e792e44711bf26fb864b6d507bbd15d7532885670e80ab3e73f7a0d6b97a233bab51e86b7bddf1b1d0799269aea6d15daab38843f789728e4df879f75f63125b3399759f7e110341e51d9c922b72684b913ee502a1ad70ed4b8ead52fed79cf75e49dcf334d3aecb9ab39e2db03c54f3fb50b1a3a673c8d6946d3eabc2fa56a287e2131fb8a20d9bed7310cabadae28742a1aa1d63a14910afbaff5ffd)
(br 84
(pk 6 29 0x8d679b68db621735ffb86798154f6b8f5126c90daf29aecc59f5d0929b3165fd0fc9105afe71)
(br 117
(br 158
(pk 5 13 0x11b54b6792582c3a31974ef0f515972ebfa59bcb)
(br 109
(pk 8 39 0x72db32a9c4710b95ce8626c3b0a8e440c7599283d3dbb253e7f8244095e87b607b46c0d1e6bd9475a4f34d2d0d498852ea1d3c4b93f2763de1f87574a3a1ed5489f1d678cf30edaab5c128b3fd9f174488f0ea05d93fc8f4b0ec0367dca214344732b5d0a79a9e68ea9750b19f0fd129b438562ff557488184568c476fc1f9ea2cd355505b5581fb672dc8baf732a25a91d54f7964cc86d3e20635b72ce5d93cdaebd88491074a8622e49aecc6db6fc433b2f91d687b49ee70863d91412c0f4da3940d5d2cfca7c6b7ba557b3fc5d47b94c6e78541ef16bb3e869ef7fe436fd7b31a9d2a05d7fea87b1d6e747b03d07a1a96019134f1759f4ac5b12ed44b20100d74283c65aec99bc4124ef7ec8a5e881b03de4b551ad4e816db2ea7a547abd859930f)
(pk 9 33 0x23abd9ff3343f3c90c12d734d4f43964ee238a42e2762a36854adca7f974e2fb08b11e976a52aeaf98d6648a4ff6fc0338a561e83c892f496175fde4aa9049fe1f9745fc96c51d6041d0ffdd7cd2f82c17fb56cc861d13ef796a25c035da1a79329cc7353cf25ddb5385d7ba9d0e1d852721e33b40af54ef2581e4e5ffb226139b14ba094b0bdf72a20d89f3458a21728a914a1a733088e8b3c997546a286b6f66a7c7a536aad32b6d0a1def8dd047552e4329e1db91bd27272c9173a9e69af60e2fc966339afedb0f57b0b7288ef5345199fea70fcf16d8a42ee7638c574be4a7d120953b54f7a5806a7d2ab70f38902930ac468946d4f25aeb6e403527a5f27e093fcc6496db554bf7363ade589b0adbf5d31984f7a2cc615919651d3cd8a08fdebdc08767bd16631382c3af2c8792deed53088e1d82df9796fb3fcf36396a8e8568162b3f45996959712e8a11bdd7b5294ad5319743a79b958bfb9f)))
(pk 8 41 0xb39dccad57ea1d13eebe64e5f90ed5b245d0b7e6f9331441b1521143f2ca3def3cbd4c6d98a66d9f0c69d974fdcf93f55eaa4034b541e054f60da157f5292d767957e4c9d1acf2f5059135f2fdf91e24cdb73a6882087e8f142f5218ebef36fc2463ad4f0f791c494dfa29a27dcf20e7123d22422fbb50851c98b621539128fd52ed0cbe4a8972aaaf50fd2a3a9e5b342cdaf9b9c65a9e2a5fdfa0b4593988badaa25f9258baaf8a93f36b5137de59e5aa1743a75ee0713b8973988a2f49e4868756a3d762b966173ba9d2b027df9dac4ab51e7710a150ed553b66c76324c4ebbaedb66f985e5e885659a3db0321bd2daa9c0a05cca0219cdf1481d2b2e62457315d53c49b2bdebdab486a70ce8f555266488ae8eb9d972c89d0e63fb378a71)))))))
(br 109
(pk 7 35 0x2ae5d0987bb20727937c2e95a9dce075ec3b31a147f24a2d3b1a887b4662896daeaaefd5ba7663408884f04b7bc19c4859853b31a3c126fb7e8553c119eaadaa7fe0ccdf1d12c8852a1f0b8d1996ac8e2da3c99a9e62e73c8594f888af6cc6a3fa9517f631728ab59895f31d6fcbc49993f152a70b8a2d71abf4124b64559cba08a76eece51ede6d5db15eeaf83a27)
(br 115
(br 179
(pk 8 37 0x1a946ad1d104034a0a7b3259cbff65de2cfc126984f4485c96bfb79e42283d198eae7022b3b3e4892cba3ab9d7f11fe68789bed5add012ff4ec02f142b6afd08bbabe27044ff3bbde87b75fafb73af6afaff56c52f69b459846105a76a508a1e9b259fe7a97dbe5d1ca7da8922172e8b37385cbb4f466875687a1ecd8d601a7c225c4e3fe9e206be699d7f59c22a70ecb311c48cfa1d02bfa76dff67d9953b30a2c1d6288c2ea608b8155f568ad492d3b5694d36c5769161d428977773)
(br 175
(pk 4 14 0x22ab258d60d8af55ec8b668eab499af6e7)
(br 158
(pk 9 37 0x4353b31a2db3796fdab97acb867308af11d7b43deaad24a6cdd5d844f09413428f653ece5cd764a3abe0d96679856db7a98411812d5973b9ba0270202f14d98dfa22e850f42aac40cb555e4937fdf385f08ec8a04637eabe9b2e9e81ca332488c0882eaeab7eb669b207af984c926ffbb71380bf70ceef5750ace27257b319228e85c92fb3b9955f7640ebb3fe393b2eb1e2455bed5f9da8a2340bb51a110ed812e9871c28d9f3192297d9f88cb54acda9bab90c0a2ec4a9cb31fc12966cc46852f5da76aec3e6111aeaa96e5f91daba082dcbf3168cca0a8acb82c3a1573fa6c96daa7677378440a491390c127a97d1992227c57bed4e237339d1a4b4ec39c2f0201ebac6f4d11ad2793346cc3ee2bd2f88d9fab4d980654b3ab81cfd44aee2c1d25422a700d2a2ce44e236a47a86966fb3bb9a99134f)
(pk 9 38 0x4a9cd5aed6d46144a2cf463fdbb42b1ea553b04bde8b308998cad259947abb0ecc68527666b5e6531a24bb4f3d7edbc4e2dd8416130ed0232c0aa788dfa1d0977f2ea337e619d57a97245b33fdbaa2a1ebda56797eadc95fb2d47b5611bb502bf89dee132181c16fd07f38cb56440e21119dd74dafe98c0e4c93cce7656292455fc3319e68d09a2d4a95a8b3b0ec1d6f0285697e754ab0a20aa373b22793fd33bf31d1218f4555f6bb5fdca5ab2e0702826afc49500d1297cee429c623469fee73b806ad02e1d0881d08a0575916cd07a8a15b2ebb244ab08dfd0f0eac2aa5fbee6d492ed32b9df183628b74ee8ccf19e141ea2922cb9e42b6a96a19d0a2ba054e870584e2c08e0bf7ad6f175199dda351442896a28173b2e48a9cdf8a11b157f4589c7ffb042a7207a3378a768daeca6893981d24a0f3c9856eadb3e158768143d0abb15ef2def37a5dfcd7a4cde23b9c873694d124b6bede99283cf2882b75ac1b00a9c93bb5d097eea7869e929bed6e7373b2af63783349e8cd0e43b0adf946a56dd09add7605889cd16c5fddb6ab8e21496df4f9b))))
(br 155
(pk 9 34 0x4da768da1a35309ee71409259f144998ae1ab08972393f6aa9eda3478ba86a3d3b67c40ca7d079472cd2b559e685308448546966cb85627c5b3cd4e2ba8a6108a3669a252b25a76bacd132507964ff47b149e11d368b21a94d7ec4d9c4f486c51d697ca7d5b5d5078a9196053ba1e8da7631e6d9f0f8768525816057bdbab746c3e1d90c65b235724b085d4e868240e1eab512772e8c225f3e5f28f6d558afd0aeb730b1282be632d4e5984f0bb78a6c50edc71494c129d8076df1af98cb68d7f46cff146551ec1e27fed62806a671d10ed7b4acf465b755a13c868db9d89667702838b0afeb2c8a3471d6ba230afec54bb524d824c2dd62b8679af6d487c3b0290e552fa333b92232f3ea7ab10f218240ea502cd8884708aab4f61114b3b2e9fe8b1a39e30fc9f8eb765d08e93b85601ae890d6b1d445b15b30eae890d57039de6dfaa5c3e113d3569cd4cfa0526fd31a1abfa7602dbc2b0af7e9e8d1cf1a5f466adbb2a711d4a6ac50af2fcded1a1ee742a4d6ec8b6669b143efd1a39dc47ab1968da54698562249fb7336abed7)
(br 175
(pk 5 19 0x5d123f85681441207a7b64567283d5a8f4a88d0f6cc4277)
(br 167
(pk 7 33 0x4d82d0d590bafec0f0ef5bd6e44e072c89847509a2d19824021aa5a06b22a4f53a555a5e974189775e9dacede35089e362a4f44863cf916159ab1527b75ce53e6f8b60946d6708aad65cd9caed5f)
(br 163
(pk 8 33 0x610ec3aaf8446126c443bdb93fdbaef427aeaa97e51ed7b319dd3d9676dab4ff46987b57ccf84d0820ad64ec4661c5434b7fb1657f4dadc436949214aeb03c40d9c94f950b724fc7484512eba25e89d3daced1bb44ec3f1a3f99a8f43455474b46f56d9fe6d53b62a1e1159d2dd1c3b46c6bfdda95d44bb6543386355da30adb6891032a2599e346d4a8797a277b54b3fca7d659159cbb447f68cf1cee0eb781403048c28b1f31962300d6a28f008fe0d584468165d0dc543c596f27e5429eda3768e76f0f8363a507ad67fba39beabd915bf3cd0f334b913ef50eda346d4a8f76ab4a686976543542cd4c287b46158fe8dadd674094c4623b74350acc6ad73a1a87a5444659bec5fb73)
(br 117
(pk 9 48 0x102a56da1a40aeae897a27103672542dc89755bb56702263363552e8162a2c056f79ff5e9de7d672eb7e2bb2288ca521a8931b22b2dcb39629331184d26df89deaab39a345759eb44ed0f7a87e13cf9e51b139c556112f76762afe35612393f4f6d18c51e8559ccf8d57f20536c68b46deb3b1675ed0aed47b1a56928919492187df5ebacf3342c57bd7f6443c80bc6764363d1b06c468b315d36c464930a05368b5fcc5fe5b985fa5d058febfa04f227d8a43ad5f315c5ecfe8782cbf7bd56204fe1105a1fb68903a2d8a21766dab868b4ed8ae6a1e1d81f3e53ed54daa1a654da25aa1302dc36a8887679b142b309a87ebfee1affb54ed56b725b14bd038d5b695a1516c4ff5995073b8985033b00f49e0cda7d9f9e36e5754669edda35ab8df9e4b61f5bbb574c63aa957457f1cdea930887d671ac48daa1e1476da1b55a88cb7e84d0f448aef48044752bc47568e05758d693d2f96a274acc38e7f89546d3b5fd160b3c6d55455ba9575a4f4be273ff1e6dd1ca7dca1105f39db6a136cca7cf34f6adaeae7713c299d81ebac198d1ca3a33448ea61009fe1589f1d4a6aad05fdff38ff5759a2d571d5b73a760860bcfa6c4f8e1196e6b6c5b34c0356cc283c528946d3b1a91b47d2e3aeb34594ff42aaf4ac96e8ee526ead5a276209768af0d4c2ab08afee6b22304d7f1aa762779f1aafe2bd1b59dcc0f6bb13bbb39fb061cface2305bf5cd7f4a84cf41d)
(br 125
(pk 9 41 0x59d02cfb74b262a5c6367cc4f51ecfc1d5f32a10394f69543cfd4ab3ee6a3343c3b07422bdd596a32c2b1fdb67e98c42cba1add6d4b24cc4b9e53b43d1b3fd02bfb084f806ad42b5e86b3ea2a3499bf4df46d0f7965d528116dc755582cdf3e1478cb46d0f52a972e9333d3c836158df611d65baad9f30ab4bb2a04f3d2c9dc9990d5a614be8cc9163aa04fda80567248cb1387dd041b1fc104d112ebe69ece28d5694d7b36ac659ab65051204f95311fb7b4deeaf9bff2ccd12827251253569c51ecff29f56ead0f0460747b5d52a0698c4eada1ebf888db0f94d24df316f956a34ff3e16fcd52fbf0a33244878c79f74129f28223a8ada87a53569a8d1cf228519a344baa976502a559d8461ab822efda2ce35449fecfb6a9d9dcf46b56c0e685aa8a4df4d9674ee550f175b5318762321a1e950ad7b52a76fd31769dadd11a33310edfa6a0752ac0d0f4ee6d84bd17b0e93c581856e62ca6dbd4c5757cc4bab52fb721d7fe489dc868d0c2590eb1a1a8cca736684b367c3d21b03d7cd5627ca61fa8acba949fa5f1ad19bb4d30ca279dc49473cc2b0ecd5fb8a2fe5e82def4597ed1ac9dc6b4be78d0f1a38e94668d97f110ad023f88dfaa5fb)
(pk 8 37 0x2397bab12e137e15522d8051ef24ff43d84f3b93337c54a3a2b87607088e89660724fc3f5babed18d42f66cf53d8ab059c46a8d299fed9bf4ea544f220651c509894f88cbf889dc233bdb823d59e40e43f5ed1615a34755bb09662babfda68410e6cc47ababff3cd3d9dd12ed7343a16c338850adb7a568e53e87b041334f35d50d3113efc94d12e6ced6ea2b2efd57da32cc0f8a2bf360b76a8aba9ba3e52785f10377a35af9a5f142cb9ff03928e6fa24eeafdfca7c6e9e966ecbde6a230ac7ffb)))))))))))
(br 171
(br 196
(br 114
(br 102
(pk 7 31 0x9a71aadf63767de8bf2cb8f44b16b2b721e87df61de13d76f490cdf739945ba78652b899dc2d093034d9c94a9dc5ac45e2a96559c4bb6c2e092e8143f7fe2d9e6ad97ee71161f6ab982e5ae73cdca2f315d99a46d714e5ab94517390c7a620945b98b62f611866d4f32f56cfa551afb194c54f0e7eb65c3f2fcd37a299d76dcae153a54cd56b9d1ae6a9e161767dca8b37dd52bb215)
(br 109
(pk 6 21 0x297a92c751ad4f04b6dee0bb7aed2a8eaac7d8afa79b47532a04ab050b81c9beda9cca79cd9f02ea825ef3bb5d4af737)
(br 88
(pk 8 39 0x16addd54410ef4ef4722a4d11f2bb08a956b85dce358af734f321814e4b6c12e516cb917bed026389a94a716b6d6767825ca2da5516d717994f37d84d36de3ed67d46af0df6837ad9e1f98d166fcba8b37f751cbbe0972fb9f6831bf64dfa0e3a7bb6a737bc1217cbd15c750f98964ee2517a2cf7f5a393d567298ea1f40d2e4574a98bc9108af63bd13bb6a0941e65ab277549b7bfd84c1cfcb7192de8877a4f2e457a54eeda8261e04b09e6a53d609bdfec2ed712e7743cdf59e05cd0b)
(pk 9 38 0x8b389bad57ad8e6545a779b2dfb3f2e55afb4e97ef717bd5d907173f58e7aa79a353a30bec6e094eee871f7df9dc0925a9fb6629585bf08dd4d639cc8d228377c0910b70d0ff76d98ce98c513d4dfce093de35eb075309bf3cdcb2ad0bffb49b3dae6f0fbe332a3a5045143cc2fc264a412a25a98d4efcb869a6a5eb37a340a4e69e04984961133cc21fb78f9b52f587cb4f5568b5a85f84554b52ca4daaa78c44a01538b4dead2cb86437aa9ef5e7a56ac1fe28bbe57559bc967852fb4fbf36d844df31335579c6176a8d1d26a79a2fc9e6e746a2f3c4b1e9be5fab68b61730dd8e732b687c5aed70bf37647a058336d16878b4967d934d3ecad6174189a7322deb56d06b5ab51af505b547348bec5bdd69f15e4eb561e950ffdc4d218f52a1fc748ce68b6436a8f5eb312696a959414ab46799fe83498b457ab51ad0353c3f35403328f45b738ea2b9c45a41fb85c27a3abaa1e6e355eb1e91b9c0d9cfb4184c579aa5f87edb67fbaec5e626f1e89659169dd268e87556fb9befc8bdef0285b9443d3a71459dc4b32b6a71a0422a7ed972958ae831bc5e5362911a3a677e5df0f7dd392e6845aa6fa2c2d022341d9daf72b98dd30a2cc73df7eb36a5))))
(br 98
(pk 9 44 0x211f35ec37dcc6e6f0a8b6e716a3445748a2f7bec4b0e9a61704a560f77f97aec965bf70d759a09a26685f03a544752eca871106fd57b8361303bff46b9c86238eadfb7caec44da1f458ab460cc515d22bde5a0f7dbde312f5ef3febaa1dbe5f6bacd93cc3f2e52ad19dc5b56a561d0b9a6bd827c5b90293a153bebda4c966a9b833207a1cb72d55a90fb14125d43c2efb7a53a8773bde31f53569e3e6de6f8a7f792dcc511344c7ac27b87cc46e46b5a0c620b1497a3a88d6b2e97e17204752f59e17bf700d165ec388c423a45ea789f1445a150958ab42e1fa561d04b53c2dbc2a3a88cd52f67e171445a2253371eb08e062f0bab4a6189b9be2ba1cd956bbe9544fb7228884cd4ade5a9edfb5ecb9cb4357b4746b0b855161605057fbc4bbddaa8b1690d2b7adbf7a8542ee5434a6c2e61b9860e6cf52ca9e430a88ee7678b46e0768deeec82c077e5ea151888deaba1f2f59729ef53116db6eca8af79e2ba5e87db5365974b2985c5a1d6296a83cf83a85af669896ba88cdd0d3343e5ec7a374d90cf73787c5e37b6adf1f268a556e4511ad1a1653e1773028dabf316c030fda8a9c47058ae6e29c9534d16fcff7d9a1679dc5a3d6f78bc5acba554d7db14ba24c5e5d12bdebda691b5c5b175ee2d154aaeca088e9b1cc54268a3d8a900c5a79a7b40d6bcc5ef0b3dec5236b855e49b9b2cadc8e74f39a8eb557b39cff87ad54758ae767c57dabf08451ec27ab54ee6649b2d73ccee5ca9e95c385c3a0935)
(br 170
(br 32
(pk 0 0 0x0)
(br 101
(pk 9 34 0x15a6d3113b40d75a551bd4bedc8362aad7a1a214740e27d5f418f42577d266d13e21364e58ea6d8958a9617568bd1a43c4d0646af6226e3c405df7bade93f06d0d4ac4f8851d47b7bce581c2edb46b98b41f498a45e2508ec56e8b5b545b50a20b7ca75eb06c962f1281cd143fbe0ddb62d48846bf9ed484a129cb56e04510be958d60515e8e9b4862726c7a0536bd62f3451af8d765ca56217a44eab7daeb324d96b87d9e430ea0d8a39b3c4aab418bc2ec513ee8b4b5cf8e6e70751af440a4fc517d98b6cd134d16bb1b4b62d1381d6db9d9e23a5576ad0473749b5d5adb16c6b5089df61144adf6722dee0dbbd9397fc22171eed56767b99a2e503989ddced755b144e0536af759d9e5a2f09a343d15d9f3b844d94ad5b2589c5eba2e77e6f5aad2a0b68d8b7afdd9e9dee50ba1a1377c0e6e6f350966e0ea799b935aa2d2d5ae273d37c86776786e289dcd112e215db9daf57cb534d2a610287e6d6b988b6271688b9403601dedcc3f3dd1a3d13bf3329b422f59ba77b942e0577c861f3503a0de915)
(pk 9 32 0xd0ab5bda06b5a1a2115e3a5a91447a837adf613313145b1d27bf3ddf419c426113036f4ef3cd0d0393916272598b3eafaf63d1039ecfb7eb3a4cdf7bbc40e87af6de8343413af6e2f8c40d0351c81cace3e68eab55f3143a3dab2ac4c071133d5f0759f5ed164d22dce4bf73cde2117ac7a1335370d57debdb75ca21ab1acb50b80e90cb32c8a2ddab9b10359c0a814e8e9268f5c5b50a77a550390288edc935b503e79ce5d6d4510f4b3628ba649a299dde9e683ddf56a1a71e6806836074687ca44b9819be5997e43568364fc4b81e6ce6e7b5e171c5ba8777d5a9b53daf4687c4d3d1036798adbb6e53edaf38deb67a2d2b626f3533e1f83733dc9a87af68777c0e9b40b3d0627150389aed5ced757c04daa7b9426111ee737880ab44e2147b59db6d033255783695b9427d8b9d4f6f41837e7a6b7cbff152432c8457adae8d2f2d)))
(br 153
(pk 6 25 0x127e0687a9e8d59ce238e7d6b13bcb0b87de91784edaa069b54f29bcb57c9ca5f67dba2d48de8a0f7642af10f8bcca6a32dce83)
(br 82
(pk 9 47 0xbcfa6cf78a94f9a0bdc91678e10f8bde94379c3bd6b46d4ead6aa8a1b9869e4d0c48d36cf731855b6a5bf62bddcaa2af6b3b89e68e9ca657a985e48a912e59a9c57388777282cc3e28f621094bac486db32a9e6bd7edf39ed48878d1b8ac08eefc9a8ed96403166f5f8bd5f1ba3a4113e3f3456d82c465fbde773dc033bfadd1f3da926cc2bdbd62af24273bb9d5a595accd31d66f246f52a87d9746d1ece34755f1226f1d7b66db11bd35ae79b5243b3d74bf2f52cde2799cf3e49abecf7a9bc54cf05a9ed43f55e475ee7b88d5fdd029412cca2cda5f408168eb9dc6359bd0e931d43f6726c272616285f28295474da5444b8a115d57a0f12cdbd6d494c4e4d0abc93422f3243d7ea25699a2f1cf02a5f10b5ecffbba16b96a26a36be48a799dd4f5d2f43a0908ceea77d9855ae8e9302cf41b47b5ac05939dca6c5762b86d6a507b1f510ab3f6de248a5adaef4b1c5248aa5c75bd102bc4ee26ce3bdbf2593b8a58b7239b3c27b6d363d87da87e173455525aaea9052687b3808d84dc9a3d369bef59eb17a37dc68ef25d0b5c0aa789e3a775d3253385c5d5cd7669b4f85f4697267cb95d3414ce1727e59a9dae0916db953c4b8d66d0f975b38bcca86818afd4e011ea392a24fd9e99c3e6fb85cc2e2f52e0965ccac2e2e503a48b5d4bb032d5df2e9e639a55ce3aa6c6e8d2eb3c8cd3139dc0bba21856be6a83)
(br 66
(pk 9 39 0x189c5c6ec84f6a5cd058bdba650c2375321d8aba9c6efa1ec40a936e48373545f17e677f6d2cd546dbbe59a5a1a2911d84a7dd1c40c0a13c129599a1f21aeae5a78c5016db2e877d9391794d4f6bbd79db533dcd258c5eafb17827eea972f9607b554e62a59e6b5997c52f8d6146b84428ebb272db56a4d57d9aab944ef541b8aeb7e6ba279a9d81995b6e6b74efa5b6a43368273ed75d02dea2a08e8a4b5d87d26fcddf3becbed855ae176e463ce7703a36718c79412904db273b54ac77d278a5b71ada93955ee71cd1a1300b9d8bc91bd0a34aa35aeccd4beb85d913e8f621396d489ce2d78abfc5b662ef8273e738a86d9be7e9ed732894c95d6f374578158ada82d7446b69f12e8e84f5ec3d231bdaaf10713ef8cab3989cd33792cdf205eada9353a6f6bb3f7acfb27058bc3f6136c8f3da908e531ea8a235edae13c036e5f94748637fa9e6598eb0f8611bb3f475eae5a5aecb9cf83d26b0bc938db93cd2a25ccd6bb5168d1d7a9bc552b31c5e8e8d1cb55d4d3299b55a7fd3db15ea774bef45745aeba5e85c3a7e64896a9ec0ae76aa1f8d6596b9396288de2058bc2a2711a3d9ddf97e662905b6fb65334e304e16235463adaab3f0faea5ab7205628576a9591d3bb15f6bad3e171b62525b72096aa2f2e4ca175d5ec435cc9adb514cd5addf67b5c7503b9a6f6d47acc44ae61352e6fad63a4c96b8eae532972cf16db5269bdcd5d17b0b8a6735)
(br 58
(br 102
(pk 8 46 0x875f91d9e0725a81d5a62775ac3e2890c2fdae2936b2ed541b066ec8d6072d42e71679293b4faa313e6f4ef67ec53094f9b23159dafce8698e7f9942ae70ff0ad9c71655d59e83c2edfb9fec1b15527225ceead72a9e4db6ae70a84988bf46b799fc52ce290456a94153d6b4acba53606771390d37cd47b06d0d36ae26f5f3048d6cbb5ecf99fdfbb237da6dd1373d4e6d17e4b84b9bdf6c5b6171b5eb4db3f9cd51502dbf6e80baa35b55729b44bb1d360a42d9fa6dba4881dcaadf76285cf3434123dc54a9dbfd4450a4133526d56d4daf385cbae6972e26f67b08239a6cfc4ba6ba131378245162a6cb573b3c8c941f0bbf094fbff4becfd519b248b14b52a227c0a13c758975ac0ea767d81b9d1a592f27ee6afa67)
(pk 9 42 0x3992ce3f53eece87b69f4be37a4e5aead6d452d7b6ccaa7a1d764eb106dd957ca7d1d36c2592ebdb297557b52718150e882dcad6f5861ddcfaa317a55aed190e62fb13b6d759d334617ad069da7aec13fbbedf84ee2f6d473db72b5e3358aef9dd94755f67e4ac51aa16fc2be6206e85d1cf34ace32d5d946ccd06c513bb5cdf2192231ece6500d2628b5ceee76db3e2f7a91801b3b3e019dcb3fb546bb62b3f21db6285d095153966fb13ef8c4e85af79f103546cfc3fb557c63cdb745e4b2987e628ea9ecf9dda37adf6275d2f43a1947511b9a74ba19e16e6c768ce32589ca7c28cf306c555709a6abc5114a1c4383aad00fdd5605418cf53b7e4b17bec2d9f87e3596a6985dca83733cc5fb3c9c97c51ed1d0df6389d450babedf9288d2b53c5fb67881635aec1b55ea7a56d55ca1faf6cfd0f57c9551b1365a9110558f7ecb2ce57b679221f6aa1753dbf4ac968d0b34129f34d2fb3f3646b1165d0789d6721b3ec54d984230e93f475062a3997e072e8f55f17496622357d0e95a9e61cf29f1ad1d0ba0f728f7bdbecba07091da8594f9e14be2bde5b3f474861741ea7ace2898454b517aa327ed765c5b41a68240ff8bec2e612af3e53ea8d2f83695b5e27629c45e72a1d2d1d12cff2687463ed79d768f6a799e9b3bb13520953c9a777b88f6ce6863a1dff4b53e1e79aa3482097e52fab44e8e96a86b54e3671ea1ebec2ca7ca88bde5b94ff2cc753083ab8428d5793f56f8b6d4f6a4f5074c39f5db5c87985aa7155f6719f0b62ba33e430b5ec1d156f))
(pk 9 47 0xfb378225582f773d9f851a3a1f86f7d8588d751cdf62711aea1f9927fb5e07dd67ea8d708336d49cace25474e31cc9aa7bbeb3ab66537b8bb26a6ee7c398d59e9ecee1fb7e23a4c0a650b30895aa89c428e8ab5c67dbcc56739a068df8eba59cb3f6b87e64a3a5336a3665029c44a6f935aab6a83811dc0edd59c3a01e1edd27e66ab63e570b5ed4bb2114c51d3466d6a44a2715cdf7ac3f53cf7dd00d6d5cd06c0e4e49dd1d272d7259c4120fb119b37638f486262f298af41e1b774e3ab2f9796d50b68d1b8bda841b36a9e5d5cd258bda963896adae8e9d5af0b4be0175b3889444967361192427da9e2f378b6136511ada9cb16c5e3a259a1a950b06d6b6bc3f539c551aaf32a9e1de2aa64a6cf74f60b6f67ed77966992c42838133cdad4288248a97d1c8364fcd95d1747108cb15e13c03272b5aeadaab53dae16bcf31451aa7b745ed73b9897a1d57c28c37e9b7353c5b558aaa3a224fc9615e4353dbdf84a7d7697de5877b5e21324c2276a8c21d57d9fa0c544fd8ecf43a9e25335f6097355f389f6137388d9e3d369ddae2aaab6ab74d0428d6b3fc6b16d1a537966127e090b0a78d6e2162321abe276eb282f4f6ba88edd7359fee7757cc54f13a3a157d874d7ff))))))))
(br 190
(br 168
(pk 9 32 0x16c5a94c251c2fa55792359660dae134475b9a9de7156c7f43a9e5d1e2ba160726d8e5d77c2a2528e0db5c0e488fe8738c3e0ac9aef5e3d51aa738cda2d269cece07239bd7b4578ed73168f97a716d4ba02f2e7187d5497506da935b62d11e785c3a4262abb52b9412edb1c46f50aaec428316b95da1fd7ad677ab83e374eace0f9cd4e65f75f8551aed708d6950575eb5b945a830feae73a0d5d67e7713d580fd9db67163975f63fa76aeca0e3ab975e217c5552aa778dc0e46b7e4de29275bf0ab525926bed4e1f08ececf0b0bb9aedae1cc6ebbb3b94bbce058b6ed6d9934f13855c4b0267ace2ba6d4e9d03ab6fb0b29f72a5534df90296a27736567e70c561da9b6714b5e1f4d8dc2a5a0dd0e951cf3d576a4871b8aa9f02bac2e28a5f4aa8781cd12d46b34d3be94442eb98dd4f7a89d16fca8a8d65c07c52ffc510411185cb37e4e327e66b3c3b7ab6a3589773139bc2d97d79229e3039dc2a14f0b02995cc29dbf378ae16e6375d47299c2ea8c9faedae2db6ab3b9c5a22a535)
(br 184
(br 108
(pk 7 26 0x34ce2a71d6b5815021513a168167854cae500b985d0638d82174ec685600f38812e5da74a3612cb58e73efaeb5da675d25343a342edc885af12c6eff9b2e70c40aa5c279f3a87d2ab626ff2c177da36b9e3396155c22aa6842e7753934e2cf244dc972e571982625a2125bb4c177d1b7d9858e9d25aedaecb57)
(br 114
(pk 7 30 0xfc972217d854250ce7372855f9a04e25c8b51b3415ace5bec42e33c28e57679a3a3f9c902ade936da0c9a71bf2c11bcfe798a22aa6f96621118b45cbd2d54e9cdb6c5ae1718b07975e4b36d365309aac962d5ac339342bda6d8b4e6ca5acd5b9)
(pk 9 39 0x275ee59f131c79b0a9344db1f6c425993afb15e532c9beb5a9dccf84b54f648802462d0bbd49468b4d46b5c2b26119894c0a23a55ead50ce15ed1fefefc9476084e6111abe077bb509508af4f65937c7f0abf360a94163b5aa89f2cbd38e3f8499bbd58e68c5a95b91fcb2b580cd928379b67a3dbf2f2c2ee56b9ff4aab607734e21f9a2878ea2d8fe33d2a1585cf567d281c8aa9b22bd1ecb2cb86711935ae2d0ea1e8d0fd5b72c98f9b5202fee87cf10edb6bd1b7bdfccacf4eb9e95e4b2eadb52d713e39b6775ad0eed1eb5442dc9345afcb5d2667a2d9576e51382fbe21dda597c62aa8eae15d9a11b89f47bbfa9c0eb2a35a926b5c5a71a581d3d69d7625dce19c75438a91b72988b4162aabb1fdb92442aa743e08e563b8d9777d3bcee2103ab6689b2f13292f3ede7a8546e954d130a3aad43bb4e2db1022acf0b7e526e717f4d2d2584b82652c8db6bd1a4b3fe93438b50f0a806be315512b9e04578f6947f13b3e07134189b719942aa2a1e832d55f00a3ae52f471f394faa367e81a1fb5c36c3a0757d0f313ad76f58143f0ce3729f152072cb8af729be5911bbe27cb339a0cc23fbb45a2542c0e3a985ae371e8b5ee3fb861fb5f9eb85a917a0b2194fa06aa35522859e214aaed9f8976a2798ead772bc5df1fc5a610fdda2a3733a2141a4b78a8abb65c2a8787ecfcca83728fe6116e7eff5614e150389e8a6e4b30abb4b22971aeacf65c3a534697281a130fc2ee56bbbed79ff27ed3e2d9a08fe2d046ca7fe94de6ca77ab64b35)))
(br 195
(pk 0 0 0x0)
(br 92
(pk 0 0 0x0)
(br 204
(pk 5 19 0x1e90bbdca659855b6931285b12bb4d106c7f608a49f8dc0e35315d5dab5078b597)
(br 176
(br 88
(pk 6 21 0x515dae62d5f328217d2ad75d856a5c574189c6aa0eadee3f975b62d0fa2ddb7f7a88daab9a13)
(br 153
(pk 6 25 0xdd4db3c3aaba0c517059e7355c454f6a106cd08f496ef94eb3bbe434ab9aa540d4ce2bcee83de90a8239e3d2369619c1b1ab78fe0974aaba6f698956111f)
(br 174
(pk 7 33 0x1e21dbf8d669a4d078feef84cde09d37acc03aaaf9b7e99c26688364fc5713bbe719825b1ad1d1fdeb7f36ad61f0abb42c6f50343d63b75e2fcc22230ece357d76d48544e0b351f9fe4112f57f41bd21f769ccd04d3186747f7fef50990269a75bd28c6a37b454aa3589d7e5bdeb0ac3e838dd2862296087e3757)
(br 167
(pk 6 24 0x26aba0df6f5933059ef2d1d0ed5b46d76d547f6a507561ccba4af510aec5b2721b945d7a8a82daebd2cf21bd44e6a4fcd939ac11ab556f0c68a2d9651bdb769451f)
(pk 9 37 0x1c72711a0dee135d89f6a5df7a884c583ba77d1b6db22d5d519a28e81d4a5d0ece31ef4e5d569a63adaa9ff1451b2cdf65a8a177c7dfb84d9fadebd73a0db5c4e22268a4eeb5965f669b541626bed9e952fcba19d5a9d11552de2cc7dda8b1ac274eb1ecdb3ceed75d965a959c6a7b8da019b28e2aa7c23a5339e69ecd915e685e902b3c1b3bb5d6b15af110b3cb6bad42df26490e4cfb275d1d66be651c4ba416f92c81c8af0ec228f60d8e96a44d3128aa727568da8e918378ebb6b8e373574bf88ed64a00966d49b56bcb88b3512a6dfcf3c7c8518d62bc9f9ff0d49bf63e6054f6dfbd68d8017da9d826edf251c9f8aa9a20503946de92a111deb2321d29aa23088d5822a67ab4cf2eaced4857553aaaa8f6c11f35d98b78ee3511aceab1f07c4fabe216dafeb3f68ba6ff50e846b598a9d1b03915eada51836f52c87c6b22deb4a3fb6a5da1559c7adbacf60a0f14b9a8d87575035ca8e99aef936db3105bed8ec12ebd6ed6a56777c2b5646e0c9d118dd062ff3a012c9b4427fc3eef9df5d2d5079e39a17675aceff6851674baed252ca0e6cd55da53e954b56d89c3b7ad362acfc442754f06ed6db2e8dad1d6b64510ee9bd818542912989a28d9bdb6e51bb042a2235d5c2ebd6d4bb5f662db60a9c2a1d55c6db1ddf013b87c5121a36229da5174c71bbec75b6d4e154d8e8f160121bedcd607a555461567a7b1ac0a9ba5325eac17ad6756cba1d4ce7df7cd9379eb119f900bbfda53efc281a48b94d08a53662ad8dd456ebed3393f0289c0e226ae60abb52c101aa4e33893f0fb9a62a57d8d637ab7af50ab9836ab41941475ae1357c6a7f)))))
(pk 7 27 0x43bd44f450233615317b89c2e685bdbe41b73b042b55229aa99311b6c8d929b4c90772985b9a8111b1df987cde006040f451f235ae8b6c224b671081f736feb388ca3ba39a25aa7b06cf30ad564fc4e9d2fef49bdea4b2db508fed51a98ae8ee718d4a60d87c8b26855eaba6cb3f1adcd2cc0a5e85f0bbf2625925f68b597)))))))
(br 184
(br 108
(br 153
(pk 6 25 0x3c7dc528da0d6d988253427ca9bd6b4a30f9dd0f5389acf2450f0fd4e71bff34cbf39637b2a0cc5da1f434ef575c20e9720dd858dce27)
(br 46
(pk 7 36 0x872f4ff87d06fb811debff1abb2f5b7e6f3885cd90b29f2d51d418dc2fa6d6b7357dae6797a51c9afc26ca412d5aea70eaa37920b29b60b98cb43a1a536398e3e1702cead74194fa51a3d9a65aa3aaf984fb4d97b05b096a1503bf0875e482495af3f5af2e502c104bd6afbb506ffaa367e17f86e756c960559e3adb90bbb536b596506e6610998e4d60be35c2bb0bbf341b5d2cc1e767f57)
(pk 9 42 0x20dbefb73269ee3e37d384556c263846fe75ad1a7dfaabe6393a1a056b86f02cd9950d552dc94daeab6fce35d13189cf356c22becdd709eefb29f4beb7abe68696a2aaaa51adc88551897282e70b825363728ed756d571390dea2a1dcbf316fd450abd54eafc0e786e6529bb4756aa0c4e71204dea5354de6e8e5eafb672719b5c2d70f9341bdeb02077adbfa555f3cbdab62ac2879ee370381d5abc37ebdc2e3ad8e25dcc2723a97e9d0b97ad51d7c30eb9fc426ad8dea3da5f53a3a4b0dd8ef70b825ea8eb7ee74ad2aae3d52613738046effbbe718947ea0447af672ab074deba54e275e9e343c60a1d72ba2f40ed187aba8687df6a730b44131b8a5409baaca652ac9a8b7d4ee60397a777a8a279aac4edf85f68c3a16601e1aed744f3099b2233b9be27e71952fc73da921c6e126531d2ffc8e25d82ba2985f87472d42e844e62436fcee2140d2caf6aa43e43b551a25d9e9b1b8a2c13132b7f068de93f7e5df004b329b6c464302988972fd363753aadbf396213ccd14aa2743554b72175eff421eea81d576b9b4a8eb9aece1a5b9cc2ab8ab5d5f0b1946f8b6adbbdc77e8dd0d69f5d554814b9468259e05ff0cf36f8ddbf7d8e18dc4ababd9bc0aaa4b2170112ea5468eb001269951d6085cb32194dda625fae4cd12e9b1bae8947ca6727e5969f13af628bf2a56fc554ee6329752c1e63a9c61f53b5dbe00754dd5fe18f93ba0d1d6436792c3a1603a6eed0f81486f52e42ac24741c37e735)))
(br 102
(br 100
(pk 7 33 0x17f25aecb248856dfb54b93184c3176fd93adeaf6c173bf2d73089ec1d0bea5aeefa6c2ae70cfa2dd4ca04c4f16d54aa6dc5549c93ff1fb9df99a6ef9292c24f53a54ff8742e69928519b2bb4ce9deadb5efcb2eef90e96fd0fc93e70b27ebd8d7f709806aec9fbf57b73b09b8144dfb854c2ed05972ab5389cb412329726365c7deac5)
(br 132
(pk 9 36 0x65736a855ea9316e5c7c03d209a293d768d73b7e05005e24aa6d9e26bf3475ef55a676b8564c4639f69b2bb067268fe5d208ff7f3cc0ea71857f4588c5980446abb59508a9329b69ec7d4e8d5d152e019dd8a70d1601b15745de8a92d4a66552e1f5397ff630f38f93f37fd9e25c010d312ebd9dd3616655384bd2b9a5181c6a6b47a95738ae535d45fdfd7bf71f256bfec12557f1ce2da84a3a51a35ef62ba115c8c4e73cdccf29eb8578fe3d6a1103144bf2a146b05eb32a9c37d7546599a63adce5aa54ff8f962b3c9c7b97f16072547acf919a225df90ad563fa940aed0f90dea61153dc7a1d5f6d52444e6fbd65422a5aa8aa814d338d4e3e4579dca6f2c2c8b00a548c7583d6aa9ca671bcb731f2f7b08559e1bbfe7bb6c46c1539dcbf1f6ba69287e5c62d8b67c72de22543bc92a17c6e75d8fef4b1daf610a34ef5d53db5dcd0b92d9ebf8fccdc9aff8f9094b36099433b6c2a3ec6458936137c754743eed345752d4f34f62845555b12e4b7a85c513edf981de900c2e6c92deaad897015ad4e62e65fc55ef5da55ae8f63c7dc4ebb6a56b1451ed82173176893651849575067d7806af9b04c59cba152bc42e635addafcdcdf192d5b6ba6b1401678a5d08563a4708a953a356b5db55034576085f7894cb34abb2076ba94f19af0a88c5278d035e2ca8e5cd7e61851edeec8a37a01a81ace47c8aea57fde897f31984b352b3e78d9a5289c4693477f3472ba9293f259b852f1775d)
(pk 8 25 0xd704f7f2e5f970daead1fcc25ff3d7b02f2f8e79bd605048f4efafe077385cb943412cf7eb2ee65422fe4b3998ea5c3282ad1ebf5ca633f57f3192c0372a1ed6cf5da1ad7371a931377db5cc6ed04bfe25b1d0e0956b5dc32e53426b9906bb4c60ce63769bf7f12e134ac98d1de8a1a4fc9c85dea2772aec731bc6b5c273f98e874b5d076b2ed806bdbbecf1fdaa5c897737a96a285eb5da1a8d6b96582e51f)))
(br 114
(pk 9 34 0x33fdcdf608de4fcf315e4b2c92286c38a240fd950ab6609188437fb8af37c263d25affda21b3c28cd90ef7c620697cd12a14a3142e6bb50e5d53a36c5eb3ba0c236099f14c5da8412206072cfc709e617c96e684538b9e75f98b42cea824e28b67e0cd55387cf0a06a34df7e66cb9a6d8aed55387e943bd2f85f378d7e7eac96091188181cb94f3418b584ee02cbd389be8b63b54a3bb27987ea511ebd753d4343d22d0f04c1be303955a9c540b62cb26fb3ed1b9c2c2b1fcc6e1974ef9aa8b1f02a7536df8fe23539dcd92ec3cf352e7b98cf974b95d5eb77daa3d41ab5bed7f4e950aed5b12ed7098589b7300c169346cbf15e590af2ec394d2af75acee252a13be8b5d4425d7bc9663db56c259761d9f8975d87ed72cc2e2129bd66315879e6e533efb439ff1ff458a8bf1325aed3af8e05062b8bf8ac9d05922a50fd9f309be8b40bedf9ad7af538951b329748b29b99e677620cfa773dc4baf45e485ca85deaeccd7e4917e605409b2b5b5d4bafc10a5030d3705a1f90dcd2afb5fce222cdf2445a1625985aa43058943ec743b7f0f3cdd952e7bc903e87923af1cdaa4b3c2badf1950bf43f3cc2fad61147acf236a15db9b825d4d)
(br 105
(pk 9 32 0xa4b21f46d5a19deabd99f7392c2c0aa2a7b2f5cacb8242e94824ff9856b2cbbe4b4eb6d26a2b537f16a0ccf9845765de26338b05ee595ed454197a48b3c2a1b9e2fd094bacf8e156c9f9dc75f0d972f42ca7dee83386c2632d40ae5735d84c120588497c94eedc81de2cbaea09e7236634b3be9d048a737739873c03533ab6db2824b49965aed4bdc33c4bf6f7049bbd4e6e7cfaec10895df517ed9f21a6cef92dbd1ed976fdeb6b84a096bc42cbb94c5df7b9b84cc2bb1fcc62b7f15ae50abc59777cdcff87cb61ec50949659bf221499ff7e8fb1287cb2871b9e17ad76cb85e793a87c16dab6245859faa3515a931974f1258372f5f971b19f999a611b6295fe3bf4f35bd21a3360b72a8dda591e98c3080bd266b04e6f518e023f87c4f98d822348aa376b968e5e488494271198bb496f52f574e74e82f2f9f2d4951d6d49ce591ebc545cf9a61f4ea9cc1d7145da1a306bc57576ad884bd07168c22a43e2874609889c9b94f9e35d87ee52ccc2bdcd85194752e1356c86f5188a9be090f8b4bb5f)
(br 107
(pk 0 0 0x0)
(br 93
(pk 8 28 0x21e6f96d16b584f10ed7dfd4a2326b16a14aaeca75b61f5ed9f609e926b3d2c8612b05b64331bc4476aaf7e733eb2868092311cbf7bb6c2a8700377cbfdb4a895f1b728ea5f13e71b524750ea73ba75892aa5dfa5a994c6934744fbbe8d6a8adfd9f2c8cf4eb112bdd0e6c8a16e5e58973b98f9cbfa94095d7c6c72cbf296869b9af04894ee430ac2d9c67fd1b0482daf62d429551d0f8fbd7989dd2615a8a9555532a974754abd82536431523565f967286fa8f2daa9d11b3e21764756d82d70845435ce7126c0b089ca51397f53a333082ce29ae776ad63f87cb58a07)
(br 100
(pk 6 24 0x116075298d0ef488e2505982622d232a11f376bec40989b8a916273090d7b68c16a50c625139182c917db9abd9842e5d038b54a27447b6c76ab044f5a2b9899f0e6e6fcdbd55b)
(br 119
(pk 8 44 0x8722708a5fbdeb5984c58e689645a8719e625711def30d2b9a0579616a1cc582717bc1dda0b1af5152abad9ca3dbf4c5f19a2fcae94bee69394347496ac12598c3f30a97138bf4087c7a0b5152a62c113bf2172598d764890c3a8712f5db902cb411fbd82db21984974f9e3e6ad9be2387af2d1d6fc7515e950fca72d7c63e6fcab60b60a1d0d04bd219c3e2ab5bb453a974387eefc59c4bd6bcbf37c4ef76fcc63d1cc7b6b1f25426cb9afcc47188045ab5895e4be33410b88e87108ca25678747ce946313ad6ad88e210fcbdc115b7816db53bdcdf30a9463529ff059688e5298d2d770f0b6151b8af0089c5a0745a7fc6e2bc4e170f92dbc03429d975496ada1e2bcf37b89d851045090c168687edf8147538dec094dc2ef177a32de927e3853db3f16c03ee273131815ef9d)
(br 109
(pk 7 28 0xf79ee014d90cc326aaa8e9958ad75ec0149bdcc21f72b5d4af8c6f4554ca2955547554b159f5ed2df9672092fe258959f6bc2b12d74a7c6f59f8a9317e44fbf4b26360c3a3ae54358a1749994dc5a33cf4bf313bab6a77adbf4db555db5d1d298b40e23254d112edfbcb03bd62d0bf80c9bf2a70cefb13b545a633617379b9178209d8df9a9ef61d)
(br 113
(pk 8 34 0xef92f3d5b21b5cbd245757b8f42c16e7b098e0ebb72b9d8286825363e66fa3abd8fe17ffb5698452bd9671c6ec51187bbf2252ce3fdaa315502aedcefd4a9bddac51baf6233ba77f8a5f1841165900896ffa3c711d2a379b3ccdf12e2bca60971ccba74e695fb3640abb379eaf6378dcc671a748f3e2060339ea6cb26f9b2a5d7b4a81ed7cd33a3dbd585104034d15d44bb6cf32ccee1e8597a8d73b16b8dec55edae597a4b36e4e25e85def822d33e737abdcc20eb7bc5922619b4a964df3cca60f78b67cdcc5ea5963929eb145b9e1d)
(br 153
(pk 6 32 0xc67fcddef5ec0ec108db3e61074b2e19ff31b9a3d93f628f73d7b2fc7ff04a84bd6f219e62888d5b7adced71fc3eed31)
(br 127
(pk 9 47 0x1746974e6fb529f6a5a74a9654b97e017cf8b52ad6206e84709508aa88e956287e6fab6fb2454ef260416bdb39344d903977c5be52fa3a8f631fdc03538bfcdd2881a3a595da1ac54aa376c2766c8cbf52a1f9ce7d76a438db6f752c3d0272cf1469cc036db1974d17e9958a77cf93ab5a4dbe4d939637a01e285d08337c6b7a6fb1d2fae88a92d45551d309a1466fccb2cb9c6952fcb36a5aead85df95ed9f31a3d812babb62a5830ea92dcca511b7aedeb53a3d9dcb310a742fc57a9c4756b7a6774727ef5bde1713e3abecd36fd7648a3d8a253a1f14c6954e8f747b3baf619df62b2fd760b12e3a89f239b103355e89e68f68ccdf77af7be327e2a45115dbf6288c33966aaa3ab9cdb546967e8b9eea66288ce3637da5f36400d7695028ae6fb3edfc994c96c53bbde235d245ae5fe78741eb9884ba8785da95ed2adf8144d85cdf732f65d0e8157646f2c5b6bbd6532cf048d6a58ebf85665399a2e82954b2fd2e9c4a5871b68b399754bf7f3d8ac10c72562bf246cf609750e1d29b1)
(pk 9 44 0x15bee8700984fe1fb942f9ddda65c571092219ceea75ac7516c865937c96d50b15e2730f5ecfb43e951a598240e1e2efebc1d7eb78f56f611eba3b2ebfb9457af79f628a21ea525cbee1e72d1d65cee3a90c1d06f1e33bcebad2a9b297c549cb0be2aa1f89703a337aa7277244ff9bea521e394fa358a099b0aa9eb948c40d0d08d934dbed20b7217df967c0305c3a53ecb965f1b3932bf33350e3fa971dedfd2c9f8849b3b87d1a3d1d4034354ef721a976b93f25966a567daf296f10e6a8a486179b5d697cc2545d90f9a16b82987a77bb79dc7b8e289bf9e8f61198b7af2ea9d457fe69a36cb922595284643bfb9c4b894c253e788194fbb38e770753ac43d6bc965d30b3efc8a4758843e2d9669ec0e4fda95ec35e9b29238f7769be43bfad75a2b99ec54edebb3b8a259db7ac87533cc0a0ca47230583ac46882bac0e675cd15cdf5fd4ae821f9b2504911960515ef52c9eb6138cd9e6e502c659720515e43365ff89f2c98ddf5fd8a712f4bfe7cf35c2e504a973ba04461fa1a7a206379ddb65930b1298c212d4bb7b155b2d44f922ad32814c39f4ce54286825cef5bdfec43319666219cdf259642e1033a5ea4e6daa638b85181c9471fcb56a2230f965f649bb81dbcf32980bc727ecfa8a2313ef5258a4c4b26f3dcf23343af6db25a969dcc18a1d0f1d3adb5d8b35a542d55cd13b8e1d5d13cd1adc815eb2cca61f0485c4aa9ca55a78440cd943da6704147b4692c91678676e4bf728247a173cc0ab5aedeb16ca646d7c1)))))))))))))
(br 168
(pk 8 44 0x6d7346bbee700c467704d8e6788df6d5728ae0556c2b52a1c7a8353b98eb3cc0927319a6652d48b0b9dcca2da4155e3e6631489d1b6387c13251cf9dbd8af79ba9d29844f7f397c877a393e1099b6ac11739b937c54f47b18c3ea78dc9a04d3806253bed851ae16a4871fd4f1578135546bd4a65f85cdaa78a225ceedb56dbf04a6d570b67ef2dce617bc7e85d58af138fee6d7628dc547326922b508d1d758f97a24fc28c27b3df1a51ba383678d3d8af5ac0a1d8d669a9dead56290df62d9bdae018554a4e44eec8e6f57e89bbaf8d20b2284d56956d81704b74c2e6e716fc457aea015f61f46a1dcc4e6f7642af454a17d7b5c7f459a6250b396128dd26c7738fef50f89fde6abb)
(br 152
(pk 9 39 0x6ef58d5d98b3c9fbe3144b50fc2a1f10bd14823e43bc5e8770c0e5d4de679bd36151ba1c0abbf26e69056f5aae1a51ad60aea42c9d532694f87796a83f13242342c2be37f6ba9415877cddee73119bc7170dcd9b2f928e2f558f370d279e1467fee1a3a718945442bf888e625abaedae1653e95a0c9a5d2ecd296a1bc2d4a1524c5e5ea9c2b4db9b5d76db43a0c9a87c0b3f09338afe1315ae171a942e51cb568c464d73502abfde8b6692c36ca66d2589442f11a90abbe7502806fb70c0e216db9a676b87c2d766f26a0c83bf88c6d8a4082d7f55d7c178f5aa0516c26a737cc279ab6ab1ba1c4e621cd3b7570cff8b73616b5b5201e6494fbf087787ea8d064d33efe1a65c9b9e6ab78b868741affc4205987de7757c9a831bef5815d2bb0a4229ecee01aec3eaf935b77f458571b0a32d5cbba076fd8588d36cf12a5f1f2ba5ea2721a3496a77281c45ccd59f)
(br 155
(pk 0 0 0x0)
(br 224
(pk 0 0 0x0)
(br 92
(pk 0 0 0x0)
(br 176
(br 100
(pk 6 22 0xc10e84db6ed0449df1ae10fbf4e28b08dedb045e250e9b93beae5044545ea6aceefaac160b61313bb6fe36dcaef96d82297345e3d7ee8b0592b5093f139bbd486b38158afd35)
(br 132
(pk 8 25 0x16ce64e9d1b9bc638948c7fc10f84a1f7da2c9f8844ef48bdaa6f53c7f7a9882753f74e3529b6de43028bd84fb08bd6479e1bb1ce646c4f81c7f67b1deb8b1f2955f1a5f09e6cba38a29ed1d2f6ce6297a69aecc5ea6f088fe23ab1cca0897529f6db6bd766e62f58376dfbb1516fb13a749416fc4bc2db7cd98a8d81ca66155a6c31a33db12bd6c555b04a6116a9b93f7a8a863b6804955a953129854756bbd5561f1c3f738aedae8ea944fbd42ac534f9a97c135abaf56c989d8a4e45ef534df996cd413bef1c9316e74d97e94117bd4deb39347cbe328e99cbd1345450a9e05ed)
(pk 9 38 0xeacf90d762546d4f3177c622755bddba01b3ea7bbf3ad729ace02c45af7ab3e81a8e454ae8851992b846b27e9ecbd5db5dfaa560a0c4613d162365b33f6d0346b31b3ebb60b5d75be315278c1b53b7b14c486dd1be6fe251577f30eeaa315278d06230f5aead7ab5269a36bb78a0da3116293aceefe395619ced7ac9491551ba17c69467983699df9a9e62932ac6bdf0bed1bf4fb55a9e2f0fb6c5217becc59ec17ea670fba11bd77d6b29bffaf3c655b1d8adb0fbecdf1b4198edb475df769df83245379eff622a7731e938de25b22c5b5d9bd5adb31cf6a12451f3345aa1eeffa2d7f6eebd02b3a36bac28c7cd2f9e303a95cd03501b6c2d4a5cbbd40966432f5bab3b509229470a31f310aae62077e88ba17c635bb2e6d741a681c7da48a882a79894c511da16bf98c33fdaaef50ad36228b7367e4fdaebb628762716c7f150cd257284d82efa7793f4ce630bed7764debb6db3dfa833cb53c5e17225458bfdc17fbd5b50947196e1a412d5de885ef4aa7b02a9e27396cfb550613bf93f06d76c1317eee9e35285417c75df3783885f651d03b9b5d76dd1137)))
(pk 7 35 0x638144e3f8553b7f004c2070fc5b5096a9ec9f8017bb9a94c2232f628813bb3c33a9d8a0d8a23a533bf393178e17ac96f496daa18c464e9b0b9846b1d5aab460752966f499aad539ceee216454394abdc960977f931796c6587c9fc6ad609deb16f1c8d6f02a9c2afb5ac4225f51cff43d638b6a77a97b671363a7dc2f8778b16dce21c73446b5d22aa6d028440e9567dea4bed31))))))))))
(br 181
(br 153
(pk 7 29 0x1ba8107574bc4da9304142fb8ad6eecd9fc52d4264794a86ab6c5ad72ba0b6c6a25c26de11259065e1a89c268157c1d49a7b2d45b06d0f0174da34d49cbc1277021ec6fdeffbc3b328f97c6946cbb5509b879ef58ae35049fe85258bdbc67d3bad6babefcd572fde287b74122f09d59e215a050f57d161583bfaf6c1)
(br 117
(br 109
(pk 6 21 0x4584d2a54ed82d02434d8c5f6014aa1e0193f32b52ab09c7a1edb908a3a8b6770a90cef14693f21bdc92d9b9a15b6a857ec391e0e85d0ebb00e9e35)
(br 155
(pk 7 39 0x17a8b6bc6f3b63063bbe5fcedaf6cd8f3d56075b9241625089741213da3479fe14b361db869d34cb57d8af099bb1d19bd128e431ffaf31a5609644ba398883329f672882963f87d0be28e84ecdd2d76c755c59c28fe114b201b2efd6d588dafdf6a9ed4817ceaf6bd1ad9cedb5734cd49aedeeed7ea154f5f88e617131c44f09e349e3fa0d35067ab75f8f0a09c1)
(br 147
(br 196
(pk 9 37 0x2c86f74357b55be35d6ba53ac55bb2eda92cff7e617d2fbc5576dace4082d5756d67441796932055705ab71e87b0befca75b64b1109a1412b1974962f11c9d6562adc86fb346f785d1e9581cbf07bf6702c7d96f94bedcb86ab17b55258073da92f62925805a319e8f633282d3d9fed19df7baeae956cb58121e7d0a8e85cc6b40c40d75b509927c21140e61335f917b553fd0a9587d5700daecbb6ac46d4e643aba6cba655b92223af62444aabadc019d5599f11f5cc2cf7dc3c936738679b3cca5aa3a43546fc9226135237921463df9e148ba20aae6f96a6852b5ba4d0f00bbeda8f7812fdbe5f18f929f6e44ba5f0fb9a115baae1faeb6725d34411f11f35dae91acb537d8d1d428e6965965c5f974c94beb7abb0be1f55cff78806cba56dab6d750981d0f77d0ac5a912a16c0f5d1365754adf900b660777a8ea6dee6123a0b5ba6db57d804c5b61765c968825d43dbdcc2e26b7f)
(br 110
(pk 0 0 0x0)
(br 108
(pk 8 28 0xdb434ff37d67010dbb6c67cf55b144106c96134986bda0cbcf559be5a9e60705ab71e47b6abda1a17558bd0fd0f1a91d1ac3f5edc31abdd756ba04bd0b9546607d9402931a82d1a956bba3aaf6e52b59d56358dd0cb38d584aaa434dfd96e5fa552fbc94a35d12d486c0f46695805563e5b943daa8bc2623bc5c34de79185181db5511cf2bf5a3a1ec1989f06d7496afc805d94f6ed1183fc4cc22b5bc0aeb1963ddb6f5e790d758331036078f943d8eb5d12d4466f8865e28470bf5da9b25d2aacbb6a55a254d98b4608705fe78c54b557e4968f7e9642cf7528939eba4d3059fe0f7f)
(pk 9 41 0x4eb3e15bde6f9ccbf1fcba853bfda0def6cf985bf37eadfafb528bcc486bde81cf0c53389f0f9fe596a6151042f9920db2e95985f6377fe815285cc77f1a15b8a224acbf0a1ec7087e5abdeab6d93f70d97043b542b6c4afd1780c65a4c3e1714a594aaad940e87832948af05ae887efb67c09824a97cd11acf30befca330fbf48cb365d2b6cc05b955e7fb5c2af0568e87b1d127e3a45781d7b78a3d81ed75a5f5d42625b7607a2c5e158a4fd0b2c85c3660bfd65db4ad0d6e557b2e8d3feb41fe049b1832a2bcdf1792491148ae46abf668f6df87e0b206dc32edbdd85f85e5a336bbec0ceef9a106c02ab529b73629204c3eeabf66bac163424fdfa933ca6d1a0d8af60db85d2fe78e377c3556338ecd1617d9568e882be6358368f64b2ca15b601eabc0e7955cff78a579f0cfecd950aadb52cb884b2437042e3e40801cf1486778b2881a5f5d67f92d19aaf6dbf34ad75b912c7840fb84c02172e9856f7f3beb756aacc3e297c3f03a95f6930bb0231a4c3b47556d55fa25230ef4bedc9e4ffcfaaed7ed1e22933c3385f8f12e2aa8556b6d2fb2ecabad19bf30a55adb7d964c230e7c40d572cc018ad8253e8f67ed4c17f8949611e13fb22db6d56296546bb50f4daeb108607d714b6cc59e0ae9b09bff6dbec4745a4966629ec02ed7b82cefbdc165cb2efb2c85cc5dbb530896fe4b2eb728cd579c695b867fa1a6baf))))
(br 175
(pk 6 24 0x55e7bdc7c806ba174162aec5e431ee437ac22f7d0a0708bf49c3114d5a3c6acf187edd058a0927eba2bb4697e15c9c508eac10b90c0156aea35f7230a3)
(br 91
(pk 7 29 0x4b7ea1af2c2b6a5ee353cd1d15c7cc428f13becdf11db342a4cf78d69e595594a814411a3bc44b824910987ebdb3e87b0a30667fa4c22a1adfa5403a959f0ff6df6f58aedfaec5ed454b8446a135ed2736f2c25b108e3440dca2517b7248836879a15ede584c5749a9ed4c7936cf568451787e79388d7dccf4daf62f67eac4d847be4b67c3bdbe412da9e6e1bd61fb52135ec9cdd67)
(br 167
(pk 5 16 0x52eaacf2c8bf6c8f62e189f144125d796d48d403)
(br 159
(pk 8 35 0x9297e23521823259dbec3b4289f4cebd85f2ca95561f10bbe40a943e2177c037daac578568543c47cac54749f81ce76bac1258b99e8687b4ce3a5768ccb35ec3f10b15562bb3efb00c1d27306b5bf1fcdf098862300d82cf55b228e10a327e0db143e3f9a12cc426f89d8811ae8752fb223f85f1a9c4b26f8061f42a5555c9fa1e1303ae59db7eab628863c85d9bf44da54468eb9aac4e3b89c0f63a4f367dbf42a5556863f9bef2dee0bb4b9be4311fdaadeecf8faf60b6f77310343d9473cc65b7e1f1fd76857d9dd573ac5653ddf6bf9beab0888e35ed)
(pk 9 48 0xdbad2fd7bb7607b14a7c28c0214a356e5990db69d92d9f363843b8a5af00dbf9d009cd2a87b6e465b86e515df62ce6314ce9cf523504b0556271dda95682d67219b72a2a50e40e857d8254ac139975435fa0b4098cf18e15d81d8a1da4c86a5729417a5ebf7144bf6723513c689708a8f18d828543cd084f6bc9db6cd78af10b1a5685d4bc41218e74e6669fe8f10b6acf60c09b68636e76c16cd3b4a67d28c737dab582b3ed4d174755eab65d2b5da17f477ca942a0d72b86c55d528d9c8045781c520905a9496435d6227efb2ea15a91a9dc4e39bdda956bf5bf0ce5fbd6a50ac95138d5ee212e4a0876d98676fc2b7ea19e37d99b1a25c22aad1e36a9df7da91aa3a03b4a230fc6a0b70d0a78d2f9e6f8cffaaf72aed2bfd1ad973fc67a1f3b6a51e231aa58bf43049758dfcdc3e6f8274b789dc2278cf34ad19972fd0ac1d0edbf335767bd6974fd6daede2c41b45a3ddad4824b74abdd1e113c20d94fa4f466ecbf5bf76a95e2628e876159a8920e98dfaef92da931c1498fe6f843fd63a8af5dab42b376a462c167f6c0f61da4d1eed1fcbd81d165e82de8881aaf6e40357cdd91299acfa55142fc8e128e4e5bf24bdef8cf1ba39a61f876ed9512bb68679b15671273a951892d8a5ea957ce043f21903d9cb95c301693371d51e953cc879f55d679d98aee271a85ec2bf5bf5675e8d4764d50f9543d94f876d192263110fadcce4bf31479cd2ab7fb12cba935dab5828692ac6352fc3b4781cc41b04881efb050d038243b1a9ddcf3cdf2317))))))))
(br 113
(pk 9 31 0x7ddfd1e614b53cc4ca1d9c4ef36bd87efd2f364c6b3ab5d918567789753b3bbd611bf4bcd94acb2012597a710abdc4cdc2f7682452d9b6a71b9aa79c57f2a164454a1ababec0b04b5e23038bdba7eb143b17ab679a7625cff3c84c12070bf2953c0ebb17bde6d0d613b8097bdfe0cf730d7deb26c46d03103679e30a312e7fa0cf34f6597642609627d88ecebd9bd585790c3f5698d9eb3b6a869c6170ac268b7eb227f81c2a1d906bf201a3d5a66b950ad9a9efd328ae2ec52657ed7da88765e684c657c4c19aaefe6a17809173290dfad7559855adaace461468cd0d77dda09dfcb2630aa0c4418e8dfadacdaea8b6ba35670394c4263478d5e92fc2a5e85c86116450d04e09beb707eee81d9f7bb521d9ba0d7bab0922e09252bae532b6a77128ae1dbf4d4120531885da3f4d59ffb70d5607756c23465f067bce82f4dbbf9e954bf2cb52ed6e9dd568367e8f318561511bf87eb773)
(br 109
(pk 7 29 0x26d82cf03aab995061957a87b3e158254f0566a7983632de20eaa91310302b5c9b7baede22102a5492f58254f49d59bbb40748d009e4c5673cdd931bf4ca22ce4dd19b3c5b37c22a1eb76baae83266ed231fcc21f)
(br 125
(br 91
(pk 9 42 0x5ec573129adc167fa15b617628df0bcdbb20738f1c4294d26db25e7c548dcf7cf0bab6869ee23b38f7f58ddea8f38c517bc4a1f6d98cec8b128dd7f52b9af5418856e5d7e85d0f37573cc76ab7d63ab3c4708a6f8f70f8ea8b36b2288c917fe0dade845315ed9ead6547eeaeb55e146dca565049338e7634703bb238c3aa5628537efbbb436dead54757ad162dbb57ec8abacd1039e41b2668f08a62bdb3dd083b8e015ba959468e6fcdb392770e053553c12e57d865db56cdf6c50759f2910bf4d081d4c28d3381ca3df99887623af621a0d989655a630766d1c9474667982c47678761f1a3ae127e5aa3d9718efe146ab87e8788cdd11afe25568eb1f37646e27d1eb398b17f4df0a422bf4d33c6f8c28ca8520a1c9410387e8698dffb6a48a1e3f377c1b5ed950f9b4189f2b58a3d671a38a1466ecaafdb8ee520cc69e87ab)
(br 167
(pk 0 0 0x0)
(br 105
(pk 8 41 0x7bb52cfb6ac13197e6211178f74d8bc925e8881c3b7bd8add3773e3ad832a8ccee87e3bd6cf0481b32eb2a766d2f6f8e112e5f8dd67049dc75dd0bda8c3dd94740f0667a1b6c67d82f8d3bd0e48a76113c60cc28c68e5c9dd4b8a903a1ed543398ccfa550d19e3bd6cf028a1049e65aa7b37c1aae7a4a1e357bb3e6d21bf52ab511d6593bb538e5ee5315b87b948742201eb477c678c81e6859fb2e7faae798a177a53e0d94d4bbf5ba870fd6fda43adc54847ec108450f6797a06a77ae169f4ace48ea7fb6a0103876497e98bb5d931a3b077f)
(br 103
(pk 5 20 0x67d9142787e542ffdc33cdea6f989d97b9be6a594aa1e71b94cf11a74c4458a83)
(br 102
(pk 7 38 0x1ef82922308d4af782d169b0f51f7baf9836fcd252a98876dd119b73c7f4371d0f68562936f70ecee31c2e6c9226d9b1035f328e685debff1c2e53cd5a1faea854358225d9e2a48615bb22b87615c93fac891aae113703f293b895ca530b844f852f806af62bbbd55cd0ab5161f7e9be3291d198fe090ec8b14a143efd066834cd04a343b3883bf71fd5770dba6d3137f3cbd0eed)
(pk 9 44 0x52a6d9ee85757bd3db9402d1a1c127756c1b33c92a54d94c2f825a8f7cf43deb2fc7cde900885a95280672d9666873d8293478f943dba0e39e34411d100cf5896b5a93c9dc7cc86f485f142052c9a31f5d66d652d5ca1cb3a5d3bcd84947111b3abc180be088b74ee9d90f218caab8c1b3a3c861da950f4d8af40caa677e11fcbd4ee38dfdca39e60767c8cc40834dca88e3d9db617dcd7427103bde87310b87ef2d33851b94b30f9654bb3fda21a7604b6ae515e9d9dcc6854998cdbb62c7b91a1e0908d0f40b94bb3b764e2d180382d3b6e8eb4797536cb8e15d0d578f7f104b045d0f01dee8152bd73ad49b4147a56543c12798a94ea3aadb740e23b521f09f06958b34994ffe9369d7658bb447b460b76447c772bb4a6dd7b9dc964197416430923d26537b9de7695bf47087c0ba77eb499be9bcf23112f6283c908a51a371d617792c8af4ba100a977a297c2f87edc8159703bbe62590394a9c50afd1ee2525e3989eb15e6fb1d2a5e47b2eef989fe637e9ddb5179b7640f768d953f4ae9475aa96e4f32444b9a67112a761783aaf14213f1ce85a340ce9898e4b3103bbe7117335fa590098c473d1d6a4bf76a1c67b3e2b9332ca15b6622165db576e392b36e84da05b72d4076f710bd6ed4a96a284c53bdd1a39c607c73d62bc3e6238eb2727fa14509dc4a2156a3db510597e28a3cdaa508a32c964afacdf5b9e4115eb34c2b46a04911427956a3cff12f6e387e8cc096547cd6e6f81c50845196f5e3a7588466c684222b8853b4a94cee7937c0dd4940bde0b4692e566d4bf898f68e8bf4bc9b1eb7737d365e3e5a856e639e461d))))))
(br 73
(pk 0 0 0x0)
(br 107
(pk 8 38 0x35ecfa4d7f00a1c031797a1d9ef82c0f344b538840fbbb56703daeb607ae91c20db2bc4e2bda6ca8b3f6e474a352b43c6b2d42e8700b465e88efb117bcee1f681bf89a1a4959c0f668a543393b2f10306ca38ead70b9c65d479dd823661329ace5d7d8818766d308451829dbc66cee5e7928e4614659965ae8753d3acf117340e713708c221576567ce3da25b3851bb28ea1d7f60836932f62ffba01ad3e68a3c96718140eafb952aecfb9e4f347422711b5e2496e94cbd826e43ab2778a1f)
(br 105
(pk 9 41 0x2f6cf8fe710ed36bacf842fa331425a8e1152e854b8a2b73183a130568876d2625f70ceafb5529f698daec14417c6be6e84a395096a2856e9597228a76f1bf836773cdef008a6fd5fd104f081c9b25427755dae57c1d21e5ee7cb506c0e08e0eb4d5f25b5e792d57f7bd9f9bed2308d27a330e11d422619b1d2542e85d934ceeafb04bc11e6fec7bb6e6dfac18735c4db18bd577eb3e0cada94bf4574abc4269de3ab5eb6bdfdb909f1e775ed3d8265300d0417474ef4390fcb972a14473ca7b39219db330aedb6ad2ffae8697f07557bbd6450d5eff448abe35f581d3094d9fc5609ef5fc242236b1cbafd2f232ce0105742607bec4a4b6d5fa23fed2a5d0e820b510d7c7f72c94efe9ec278a2771848c22092b4a657b940ac15de7805b3d957619c5ec207b5ed1eb3b069e03bfa116e8672c975363ad76a78244b8769d5ed8204c8cc2fd6b978da237643f0ed7bc5622e8245dbb74767295214b32498c33fe8366d87372189da1ce4bdde37f11af61d846f755c53ba5fff4ee43df9a1dee4bfb04bb27e8853b7ac12770990cc268496bb5ec22146e856e5a9b50ef49c5f767f5)
(br 102
(pk 8 43 0x23eabf52ab64da4cd7077dc473ccb527ed54c6d44b3528451e03ad708b77d7ed1041bc7428f9a9e1ebafee5ee56728e82fc86f2f488e5767d2aaf898ba7a8a4ddd706678428c4badea5653ece5f97a51e68b517641d789754a1580687feedf251c1b42b943b53c0262430573ba959f6ecd85f875ba873bfb947644f353d5f4efed1d368cffda9e1d8cf653192db5bb65d5af767224a950af72fd9ffd13bfaf6c118ebf498af6e87614a1ffaf1c534a87f361d853ae07f728e798cfcd8ae8f3090c2b6d43bc52760b0fcb9335b36a516df9848615afee55db5c2e255f5b28e93425315c3b3b84cbcba57f3bfeb2229676651123)
(br 165
(pk 7 35 0x4f0fddb00daa82c47f70fd6804e697a20a334ce5a8363e68d0b974f711d67039b2dc8e928eba81c8fe3acf3428aed19336d56ed755d105198a2a55fc658bdeb2318eba63c7922d4af6770591e85b3881b6daef4a4ca605e3c6ce942440ca7dae5308a489dd9eb3bbe637e88a1a879bba12c8154f)
(br 159
(pk 8 41 0x26fb42edd5ed8ad981d3b059daad6500d103364b52cca39a6e84573cd5f3b81dca22bcc24608201a75d042e8352ca3ae1365d0964e2684b90394d7671885b30998e9d65764f33354f2ccdc3ed77e87a84d76abc3f46b5d1f3bbf8fe1597447572aa8e5074128f4b3b994c29d372ccb28cce2a7bf444fd6eaf6af803a4696a7bf40304113e2bb9a093716e6c10b2a562578a357b4292c1217d0f55d68ee6a9f1ed74661f1fddac433f60793309b2ba0aea718a9f757def6ebd60188df6d1a562892db677009b6c2e1d88dffdc463f9476281d164374287824daf59dfd4c54fcf)
(br 177
(pk 7 35 0xb254986756bf4f56506da93245217103474f5ab820b22076bb950a878fd0592c5219cf2d4876bd8ae2a4472eb465f8062bdb57ae74f5becbf005674b4755f05a95973fca6dae395a3e855bb5d577e5ca430b85dc70ba35ca63568881c8c0a09)
(br 93
(pk 9 37 0x3edee157870881d16f50ad5f00bd632cc77f26d577ebd465bd646c55285eaae9b05fb80410450bd60da3343d162306651cf36e9b58a1f43567cfc7028252636d26d4918a5eb567fd3c66493f56ce27fb2edca14b32f5eb55cf5009b78ef8c9c96687807f6075290c127edec3197e934f6bb56c164b066853fc0315e743f0adf623bd6f5528652eedbc4c655db71a99c104ff2e40a115a911bd615a4cda0cd036fe0772a1ed18250d21fb81167c8c4b6dbf5d09927f81d0f06c3b68d0d788471c27af6938f2c9b6ab92c19b7ca3a0db39218a9309728781dbad19b5976a4ff47a144a092ec388f8d5d82da96bd0af12eace59a1d3b55c11af59f55dbad182c965d34575729fe852cc5ed7c63ed9753b875d687fd83643528ba12072cb137274c2fb29bd623a55a921b143e0947bb56eb3d3c7f)
(pk 9 42 0x2fd840f6bad0f6596454ac4ba7b56dcd15c3f7ad57a14fff747433884ba28bf51a878242184994c22278c7cc9c81da378af6f2d8aa79b97f7d897ee599650e62d9884236ffea6d009e262cf232c82314bbe95fdc7ace47bd44ab3b6cc574cf7d97cb72146e84b556b553caec4fbcb38984572c8ea9ec47734bd43b18208ba6d56a3c5c0f362cecf31876465a85197a954ac2e0b7bdb6870069367afe4b18dba7967d167cdf8410428d19b9a7fa15e58ea0b30abedb0ba20bec577ad6e071449568def03972ef51acb82deb7daf99e42b474913fd5a8cd6ebf85ce2db2d474457ed742879b9d7640387d27eef559dda7eb3ddb3651dd08f98949d9e4a6db2585c4af168c16f58a13cc5143df601cc6fdf79b29f7423e6ed06ca3b537f2d4bd009fa61372c89711219ba8102e633692fddeb31152f787615a96fe0dba14f68e9c69543c222b5ae29f73c8dc3b7ad4a0edc35282d179ebac509e635bde12dfa876ccc63fa1e8cdd0e7b46ed56cb5bfce8049da1e8b16d5a9567a4c8eaf8ee5))))))))))))))
(br 101
(br 191
(br 153
(pk 8 31 0x68ef68b015e2fbeab99a111f15721b511f9d806a5194fa4f6a16fd4e95298fecfbd66fadebd39effc6b72bdc1b01daf7a5b613c1b5ba159e9d80762db57eb86bbd55390a9da54d1245cafd3524554628419b3f6aab70dabf4df015ba77df42b755fcf6bc13d4f82aba0f5c2f9c6771cb408a4cd16d0a8d81c27b04ff53851bc4eec44ed4e637eea8fd61cf28ebb2a27715568c6b6aa284bd0ad065e9ac5)
(br 127
(pk 8 33 0x4ec3f75e9d9dc8630845638adf1ae91420b0ed0d3fe05bc0ec0da33f6acd1418dfa7b31a6d1ecfd0d68c5b4ab94915ad563aab61d88e3d6f111ac13bdcdaaecf33697c751966cb6d56355c279b18dafbd393662db15d671e925a95589bec22067175b6d4ed5a84708208cb11cf19c9552359b279a158d454a81c16a709e59fdd56116f0563500b1c477db3d670be7f92486ef9e5dc9ba509c161dace136d93457392ab3522753876b3b6cc6a56f08a141051ed198e094c9555bdd363782c8b70c2f89f7b805a955a498d06acf3a6c9222518362149876115829b1494c7b16a53921155ecd1ed18530cf9eab57d4ad498972b39c66f68c22bbfa1d)
(br 100
(pk 5 14 0xbc3ef598aba9329bb4220b528741168dfb5683c7)
(br 119
(pk 8 36 0xdecf1a85d76a545b498852567318560b33d8216dda3b7e416075294c6b152f4a542b6d46b168d989b30fa75ba2da760dbd27fcba217f875fa299dd6f49cb463d6fda5d6e63369e44ad78ea629d6d8336066c972857284f53af9a1a7f8f2dfbd6fb37b54d96aa7fbff42a1ae577309bf9e3588eed7b86fb7e3d52e3a889c601ad550a8b0ec6b14ba13114edd4eba2076d9841d445bcb75ec0e8b0ec5b7ebb9a8013badc0e922f41a9cc5fa3ba9bff275fe853646b6da1b82e6d7)
(pk 9 40 0x47aafbe14deb7a4c6e568d9f49776a137dff89f26c6a793cc3b03a944bb14c5fa089eb00c421de08818e11acd08fefd3c87ce3074ab4d9aa5f0392b9e9226dba15bdd9f953c2791fc8116f3c6b03b7cabb757b2e8d46b742ad81cc5da9b2f59f4ee2c2f7ba9502074db86c5458335a3bff4aa8505820b7e3597215b55396cf98bb5dc0186eecc75cae08d6f48b60db3e103cefe3da8d98bfc0eb40c6b62a369db087094762a76f79e6cf8af2d4c6b38d47f4585e13daaf5b512f6cfdbbd17c6688af6fd674da1b7caec8b0ac5b3fd0d318ff9e23cdf5edeeed6ac0a94c56761558d68503b7e384c3f984b737cc24355e3b954a931a988b7ea2042271a5524dfa711627eb99e33c869b4757b31515b576a369ec167facec10eb3e669cb7e9bcbd0d5da5eb3cde8db5251c99b146b67cf36f8ee503a335393ad63769737cba623e46b74141ac5282e55d94dda6684c57a554a3d55d6b67cc2a77b89d37f6db02f737aaddeb59d3b305ee017d84f7ea2c5e2da9df196a3abde7776b95b6de7ad7b6381ca9d6767dc37dcdc082b17b3d2a8333c25050ae56bdb6ed459eb9b15e9530bf5f7ba17c6b3447081c4e6da3360916fb31266a72f11d6e09ea6011dfb4ff309eb174c62dbd2ed7ad6e13806f5975fe8dcdbb21fc76b8740ed583b76acef5907bfd51ae146d0a1f0ad5661139d012dec33bbe22ab3fd166cbb4a668a1a38422b14750f9859f1ac0efb7383)))))
(br 153
(pk 9 41 0x960b7f9e9b6e82b95196631c2a556c0e47ccb50ec1b6a4dacf9ba15afe77458f5d949a9d9f14c96e5318fd1f7700d29f482abd6f5b91fc4f99a1f88412855386746827e9336b2b947c77c7e7694601ae8e53e93de970d36a74aade8fe0967d1b163e5eb37dffa1e3b87c036a94d1a35048be78365e5fa1ab3bdca718c0db287e64ab64ccbf343ae37ae8eabcd17289dd9d4eaba05ca79bf5ba736bd9e1378bf24fc104a0b09b50686877b6cbd0b3ecc139d9397fe850382094109e5eb28a772b6aaf9fea545b522bb2884ff850506c119c0308af4d5daf2f5e8a560725a175d28dd1dde87ebafb89cee0883aabace03a112f75506abeba9fb5b920dae9dbdd5f3b8367f848b3f7c10a4c921d82cff7a28351b7ff6760b95ef2d40e8152a14a542d3b5faa3e6285aaadcbf6f0be71896a73ba51a0f0397ac16bc2142a7634703b464b18dfa117884ce36dbff46c0e4b615bd5b90b4e6abb83d30a54441d552f146c0ebfb3dfeca0936a0c2aafbb58824a77b3396e5681bff364a3adeab615a1c9a105984124b1969c035d1c6b7bea86577fb2afbd65073c6f465b462aa284ee5e93b7adfadd5ed708d6d1bf2959a10383aba8244e0b729dd5f6253f6a0cbc63458546a78dffb22a4f46667ed5e49475b8d68360856070edfaaf8ba1e9ac5)
(br 196
(br 146
(br 109
(pk 5 16 0xf703a26c474990dcc440aee32d2a612f50f04a0d57)
(pk 9 47 0x139cdba7fb03318dd16cba556e61038108af370bbb94f8aa99a026168b3298afc31371785ddc861b89731a7607ade04c2a5c4e12a7fa042d81e284a7de8aed2d0aef4476ccf36a98c3b9345e1fb1c59c69599acbadc0e1d6f05c7326bbb3f0290cdf7dbb2496bd5c6f048bc92f5d59c3313194fa0f55e0cdf946ccd7fe8f37ecad1b952b4ab5c611feeec0f41e66ae88cb77c17a58ba56950b11c0a220397ad1b5e743d43a5e9bb55f63b94cff13a9c225d458de13ddf3982ca611f1c731c5e07b56c422a4a6ab845aa0205048db2eb6a6346874a6abb3df66f00ce85e11832746372975769300bd496decfcf2053689dba77ca6276e9b502a5318888e8317077c27a2dbd3bd2b0ce850fcbdc0cbe5763a4df6d58e3aaad6f40f6ada0cff478a279299b85d57178258cdb52178c746ba40af570c3713a5486d7678a775d924984bb45815da337f79cd167a9557cd6b645f94a81dee135bb2e0b1ac3e9d06ef714925df10b860737ce68f4ae390c7444b8153a17b15bb2e3d9b01eac3a17cf87addddf2455f313effd0ad79ff4aa5f77a4fdf93715c4ef8c03c7499a4e5b90f94d450988e4d058f59e616e8529b6e9df542e2db94ab0bdb332b3f55a34c7eb7473356b1f2db19f4ae3cdb2eef4ad9a6fc9e5b377bbaa572fb82436aecc4dcf2271e8bd9f29b552b167bbb2a5218eadfa8a9b299228337feef51a0152ee5313b89af7176b89db661110d3cf37dee8d0f90c319747e6265c777a2730b7814d432b6a5d4e81cbd45e38dc17ed8fb376263c7aaf77a52aea561f98d973c9dc63566fadc2e119b6a50f04ab75f))
(pk 9 51 0x7ba2d362f35e62dab666356dca9510b6cd7a96f6d184c165d46d74bf35da1a7f93516abb5dbc0acfd1d0ef8b6dec60b179e4df55bd607029fe3960c71d6f8b7c63e5f94f6cf5581c17671ee5e533b87daaab0c6cfc7bb1f299d6b52e0565db6c5459a86ebba50eebb10a158aeface6e951e9b59cb2eb7144baab03b86d55ece18bb3b9e4dc37139e69df9145678b6a1392cbaddeb5590ca70b254c4877b03a378e0514e95c72184e6d7ac168eaf73a625f361d02717ab6793542bd4b509842fbcf0bef799a9ecbd41b3ec568d568b2e93fc75adb67dace532dd3ab38f4a42fa55065eb3ee6e513b9e0eaad2a8f6da0cc4ff37cc57da2deebaccd196d7a571da37a8166c53aacbbef7b8f2358b41814bd3be961ded737dd33deedd1ea5591764ba93249e4a647502433cb7ca36a8c26a29ddf65e92ce5b465b92dbb576785f2d4fb2f6de9ec471a84c2737a596ad303ee601e7c2137e5450a2abbbe9617dfe2aedec38e0d71daa13c1d5ecdaab4da4f2454e082688f9066e825051d6fd76935ac4e764e5b189f4aa8d84daed1ab6f537936cf6bc520eae9e17e442ab99a3197557626ad286ac2ffcbc17acefb29b9c18145e82c3534cc2950997eecb474a48aadba6e221caf5bbeaa2c81089e65054ed737207b3e28adcc28355c5413a2f0ecd8f45709b526cb74ba5eb95970398506adace6e05e9d9b7ad7b68d677b844161d2ce494b364b57e59741a8b8e31d67632ed599b5f))
(br 100
(pk 8 37 0xf62c0e0b0ab549d3689daa9512989e33c9becb8675b855da779b56c1af8b7ad74c6459e8d6cb90c26a5c718e9d8b05922bf9fea77adeedb0c78b5d4ab22d7a4f13ebf934d1129a62f0288ecf7ac86f75d67a3581c077ebec4cdc95268a867c5dd108e631784a2f62b475f30be5ca54a7cc927e4cc910ff498071e9d6b29c5e866e057bb6ceebdbb43df05673ba3a238564b06d7b62b2e2aaf58bde976e39eb17b102b6e74a7155bcd85ea9582b3af62f249225fc9deafd76e381d17a675bd0666c89706c4e66b75df59d5b31974dd6e22ca0bd8f3628b3937cc2bd90c3eed7a8161f25d9c9cb727977aecd5aaf0fd0f4ac2e09)
(br 176
(br 108
(pk 9 38 0x1e4df0ad063ca94004d499836d359d36ab3c97abb3d5f3066c89416a2d784c1625d0634da36e8baff1bd109dcf84a0a362709bb2bb258297036995cba4cc4e285c32f4966f05e096ad7825c2c9155181c876f45d09412d44e136e92cd5a7142bb0760b6edfceeec9aa691e730ad4eda8455ba6cde136065eaadba268f9ee1587c0b6f2f6e182cbd4d6f897419823505afe3d6791d8a24ccbf29606ab6eaddfe36a1ca85d95ddcff06d82297656e5f232c74b5e7fcba23dd93ba68faac1f95102d36f24506679cf0ef7f075c30acbd21bb2adadd37f78edfb6cfd0ff735fcffb5eef8eab7255d9414d89cd04d96fd1b56c1b3424b1089a4311cd089d560dad6bb38cc6ecafe5d6784c96db1e9ddbc17be96da6bb3f6c4b3b5447218d43ecf312589d76fb1b35acbac887ceefb735fd1b435769a3aa997f769bca3b551525355d4a0b1d2fb41eb8e64a90d76c141fba0d4bee8556d7139e8dec96fb6786fb98df1ec893f1bc7dff9c6135d8f2d51d41ba576fea8a92984c7aa731b057677357fe72d35f61020b21ade83a9b31b9bbb03d0681c8cb6bcff84dcabb4a9bf9ed703a5d3cafe4e26c1a49799e621586717bdc86ed52af6ab59da96b99e4e5fb7506c25ecbd76ace2105b6a9b0d4c4422955c2b76ace9353bc5eeab5157b528bdae77075bdb7ea07f8fbec17aac17bbb813d260dea87d4d758a113eb7ad559ed444b8a26f8a81431a590dfa5d099fa5d0b29f34570814cd645ae25a9d761dd1e7fa3adb55bed5b68dcc4e2392d8b5dca3ab79b420c269506e95c36ead6534d8cb13a4c752442bc101d2195cd55611416adbecc262bb7fe03b4a0b6eaeb5ccd2f37)
(br 84
(pk 9 38 0x59d1b17b5ca63faddda5d4599af4b5eab0eefb252ea3666b5e5fadca736cf9039e957e8c14d84f77cba869844fa4ddab392d9f536787c295ecee3ba3c354d9dd4c81e17c50a48337fe7f82cd1a6d74df4a96acfc717b5aff536214e84f7684521a9deb1faefce84f5388528d33ab68b54617c4f98da941a54df5ec5255cc71e3b8fad6ed0eb9f3f4d525ffa14ab29a749d47fb81d28c7f5fc1b5398ae97817a4a2da33fdddee3dfb730284a5d78a54470398af6c56da2dfbea3f516d189d6064fdda531aace854790c1b31875ddf92ee3939fa8f77c1b7d81cf34e9dce494141aed1b2589cbd538abbbadd02634ab46c0c0e7fccd2ee79b5cad7b6c9d1575fc5701266b7c7742724b55ac96276da570475099a497415d574970d76d19b502bf99a5d53e79b2e506d6b41bb42b139be5e2ceff5acbd1eb6c5e1f624f659d8ebb491f28da152792d6b3640effef60662bc47428f44e8694cd91d22f41836c0d19ae8bb545314a9be072e97a66b5ed1bf57b130572eaff8e1e78e3e5303945b944ecf0ed6ee84756d81d625aad6774abff3530815ae9a17aacc22e9859f10bff3fd4e9d06a9de19fe1da042b62a2d07b2e791eb461df74a30396acf33d82297b8d507876adb46b3a151e7fa36ee7eed814178f5b61d334ff59cda1353b1deeada185ebd2775c356bcbd3340f601e2aa51dea4e5ffb959f05e6aab2194d740a9568db77f314ff45a36c4bfc19af5fcc58a2f4b37)
(br 132
(br 109
(pk 5 18 0x16e5d1abde0da99e92a354daed26a73bba093f19627c229e5eb7b9b8fe61)
(br 81
(pk 8 31 0x6f62b6afd5db6c966e294bf68cff59db62a5f66eeebdb395bb543698a4d566e688975db156f4510ec1b769e424e2cdf039e4dc86f5922af985f7412e426f514227daaed29c4ff6815d67b2ebd982931d64cc7a72c5098d02d9a943b314413244bbd6be6159e48ebdcddea1367bee547f9da473c2544c906d9f8eb5d89c0b609e4ba8e81d67371dd03e97ac4b058a4da93cf07f266a5cf2b388bf73a0bbc35ffb51e0721bd4c6a75da94c6df1c0a0fb3cf6aef1cc4debab590d2faa924416bda9c96056aa7709cc4ba2e98ad6f7bb7d8e7da859d2f)
(pk 9 37 0x1ba749adff7c7a9ece48ea1d9b51b42b466cb8623a95eb4ab544287c42e6138eaf985ef5b6b8e78c210cf4e0969dfa2f39a36d1b8683d76851d5b61f4ebb8fe297466614d04f1d6f47f68d3b7b65c6dbba15fe4b0bc92436baac23addeeda8f526db55b98fe793d678d708fe9ec0764e9300b0340a55eb7b9cd7492b472a12192cf5456b82d6e6faac538f82ed1aa1d98cc2850b67f975b6c5d05278eb3fede53342793690d560474ae951dc581d3d89cc4ee9ab729b5c52fb4eaac178ef502831975bd9749b1da37e815c378bddb65309e798b3dc1cd93725d9c73638c78b273e10a31fdeb10342926d76a881b150a016db78146f07ab3bec26c142a54a613d973ca5f369fe43370f5cdaa2fd973ca97c737e2c96bfbd62ddcc6e533ff7bf6a0cd1b00d9712bf243344d91cd8e2100bfcf1a14f26f85f7cf5138bcd96aa8adf98d8a8511daa8fe0765e62376f029e5dcf7876d57ac1c770fd5e797b13aacdf178074a8a225daf608bd6e2b9ab9e688a11fe5d271fd5b21e38c7b7538bcbae6611752aa72fc2b313755fac0a8b35)))
(pk 8 39 0x7341e66bdee56447497a3ab5e8eb6c7ad75fd6e868947ea55ccd337cff316be08492e8ece4a8af5984e32f0c5066f9fe8f6dadc7a43739b7694a5ea55570cefb30b3ddf4346fa6df6cf0ce614a32f41b5d09acf4a8df05e2730cefb7f8f130c7aecbd6b4598201d710d76cf77124ba86a8a3e55db52e92219cbd056ff25b16d88b7db229e17415f31f20728695089f15f1c57a6da30982d5749a5440c28c4b8f5b60ad34ec87cc2b76de7b94752f45bb3f8e6126eb91e4e974264376c5a362b8364b33edf72984bc17bb3c7314751eccd1d48613d3abb72895b686b5cdf5edef8c0a15))))
(br 108
(pk 6 28 0x5d57728d50f6e856c1cf41b66adbed027f88f29e3b3c1b00bb2db5da34c2f537bec3e71854c4cd10bbe1d029e669b5dfa63)
(pk 9 38 0xdd2a489be1156ea71ef372e934e60189b4e6c8fe23b545708ab76394fe7885dad4aae05dbddac5d1c173bbb4ba12f8cc96727981506d767c2ac10ec4797bf5b514f54a84026d49c0ab712fec7f1345e27c1354e3354bebe6b5aadda9d18c164b42805ea2f7415ad1b09e3e679b86adaad4ac14413247f6e43b0389ddade150351f6342817ff4ffa6c6a63f6a14d921854c7b54ad1b129fe83c0fdf31c26159331fc6b67ea517a045498c4721bec3c43f4ee390c0ef44744b965c475acc66e7355b55da76b6c3f05bd5fad52f34e6cd93cadcdf3087c6987e159cc5e2e82c3f34d2d2abf2ef516632e56e3f87dda6a6f31cc2634d1be8d2184f7e98c7f6d94f044d15f731c0ddee8b39e38eafd283e2cf9b1d13641b24d16cf351485429f6a6325a14e7f6c582d75584e536b98eaadc3e45b46fb7ea69976e40e0da3685268eab760b543ede29cc685374beb474aa37a27c7f6e4162934c0ec10be72d456b97bb40aee1d102a617318bdb3499a6a710814df5bbf4b53ba368b52e6bb66fd2f507a567902a05eafb059922f02fb542b1cc6d7771ff3da941877515fa831ee38245e17c1768f73776bd63d678250661cf80bb78947f42bf59f7ded4962f04b10ac3c03aba6376e386a7fbb47521beddd2fba103a7b4abbedb53b948b0d5dd0685f4ad2a5e9b5df55cdf4bee5392db30a689b0631a1e2f7ea0d88fe17bec9dae1afa81467b3e354b6cc33885fa17d5b235fa815592cff0581c2fa8a1336aee9d0642b14a9b8de9cb34c3755c6a1217dd)))))))
(br 146
(br 165
(br 152
(pk 6 26 0x27caa7811a538a0c0eff2a283c9cb22ba9a62710a2dba0f89d0fab52a1fa044794f0a34d365c42cfa1c0746a0d54b75f9a9c7a1f25be334d9f9b5ff884cd55b3eff0ad16e6792e5b3)
(br 153
(pk 7 46 0x2202935adeaf8d50aca4b6d8142a59aae8cd760d7dd0baebabf2dc9b5972cbc54e34de28153066cfce62d93f478ad7fa51a5f196ad9391ab2e2125b942ac4fd17418fe6fa1ecf9e51aab06d361f)
(br 167
(pk 0 0 0x0)
(br 109
(pk 3 7 0x17428f98a1d3683)
(br 100
(pk 6 23 0x1d46dc993f17a3c26ad2f5bff74a3144509dcddb70add0a0c47a4b5c1b6dab56e7f93817d15068b49498f56e212e57666ab60b16c27ab34daa84dd6974bc4dfa019d31)
(br 119
(pk 9 58 0x6f7f8bc67498573c93f5b8a5a8574a0d0be3ade95acf356c4e1311dc303b54de62ba15bbebb02e2be78144ec6cb8ffd694c49fd049fbb68078e8f11657015d65441989c26266f7238561d693152dd7962846a5f815452cc4e8f0993f14d392c8f953d2252ebc4163d6ea2da884f0089c42d7aeb5a38336079664b1c2a746cf28f36aaaed83552aa2b46437347b9e01e59b86ab9473351d4969f03d9392d4c6257e88e33d02545e2abeccc62f2cdffb551e99ad188a551ac50822d54d575ad1f1c19a5f365d1c74b941044e0b0adba8cd4f5a772959ed5138670de271146c7a8b6e80ade8a109822dd0ce8d8f43b099c6bad105e278c508844f5a3596a599ddfe11c4aa2a3a4fcad49a2cff2e4f0a5f0411964b6aa27c0ebb36a7b3ba3de900d28d663142f7b744e12657f716d68e01a01e97d74aeb7fe3474a3466d3ee844f8aa8a125a7b2825c804eea76aa273505ac8ddd9975eb11c923d03add3574708e0b409fea5735bd75db804911ad148a911e94164881d105aafb89c509e60fddb13a4d689e3adc027bc58d73a01c4749964454ab7458be0c56d3adc19d5a2dadcba01a4b7e9ddbc65a51aec758bd888b21fbadcb2628f6a8050677535ad945d3b98e621f7f93977dbf65dfa2709ab44b4798c161d84d5756a4884b20aede13568a52b4ab58ff2498cbad54c465814daa56fedd5b728ba4b00a3cb2d994dfa65313b8936e6cb94d5070ad7)
(br 107
(pk 6 42 0x15a5d539dda061deba2e8ef5a3a620954f5a09c45249143bd339a2e82d55709391aca0972ffc548a125b3e8543cba544c4bd976bad63faeca6134e8eb13a07117fa1c1d6050a27f70fa342e8b)
(br 113
(pk 9 45 0x8d77df992c6af73bb3ea772b74470bdee1fcf568e95506ae97e5757feb5b2e217eb86ad887ba87b0390660195094727e4ccbf0acff9a6cf0ef7471a6cf0ece26a67cbaf72f93c2dc95143daf9aa92cdf96aacb9ff2fcf3318a22100d6b56dfad1a9c4d6e0ed4e5d07444ad398feec8d627df956d76ef8a91aadcf1b03c745b955eb84f35d4bf552b5b3e8d073dc2c396ca5e9240ec0f4cedca0d3653daea5a9e6aa4511d6b597ecba3442ad856d7a15fe19ea7650e877b7279b461d6d736b52cf856a747b6c26775d90d74167f8d6e1aea9ed5b5ad971081dfb1611cd378805ee7be7b72abcf35d5977bd19ad6df8e0505e8757605bfcbe57446b64554e39a6a8d2a8566326c4705a3a6300b6d768f6c0dc33cc759225996a69ab6b5a9daacf8364309c5a557565cabd729bf40a210387fa552f9607aeb066a8d708f9966e8ecfdffbb227d76caba96a35aa93cd6b108560146bf4c6d19a622e59d18eba7f9bd2ab77e88ead17)
(br 115
(pk 8 39 0x16e136d837899aaaab69b1117b5509857ab9e349655a38334aa15ba382082c2cc451b7e4ff8676aa27d36019bc26ff4a3f75d5ae5aaaf6e474ad68d65da367d0f0bd696e13075366d53b6c7a1156c384cc867ba9895519e106608238402d53fc0f6954f31f3539898ca3836ca05e175554bb037290c023dd95caa6cfc2b0dfef16f590b573cca3b2e0d98a9f3c6b43860623eea77acdad5044560cc0234e2d75a5f1acc50b4acf8ca4b03daaf5f37e1607851ba12e486dc836f5a9ca66d02b94ba63eab2ecfa6ccf1e94d8db99e8b529b44aad29c3ccf03b6cc4a6ad7e8bb98d7f7ab)
(br 175
(pk 0 0 0x0)
(br 205
(pk 0 0 0x0)
(br 163
(pk 5 16 0xf979bd1b9eba4936bbecb93f29a1d5afd73)
(br 159
(pk 8 49 0x50a4b0ce288f9a3a4cda955ee1b550411550587e8799ac0cdf11cb243310fb725a8a12e41b09e15a5d0b72ab471097caaf8e87b0fdffa555d5069517416e5d1c4704160666b9469c6ba15c25c94c0ad547590cc437ca64312e8d0eb5ee515c7d0f2cc1b3b80044253d5148768f55f66ca4b469a63ab746af716cde1f59024888d754045ba7cf2d47cc50b9a3336885d984f2e87795082ceeb476a12a2e8eeca7b1d6a70df1143dba2de784d766356db)
(pk 9 46 0xa5cae23a07dc4a1a88f5e909fb3f7db5a3b750a0bd55f67ee8b6e836ff4a31459f653b9416e43f2e5974692dff82d0f1d63188f39ca877bf0a5f5c2badd1c50a7b00da36a20daec266435da3d0e5aaa497e7906deb6a9ef169543bc1985625445eeff5a3aeb4bf9e0b2e50acaa76e5976f4678e07537d2beed546922b03db943c758a22133c279e4865da561557b7ae147519e3ae8ba0e2cbb7c7515dfadb3be78078d6e1b98dea3aad94139669966d4a9c7c33c7512877a06bd174704f2ceda559ff77fe9464e4a3a7b2663ac5106c33cd37a5253db463a9393fe0da9447066b4777af4440c74bc6b49b2c97e5e9e43bdb7c6fc23e60b2e50adecaa7438db42b29dd0e9643dd8dd9519ef742b78976df8557aed1986743cee6343c787331c29dd4e7f8f8cb06dc7b2a150f8ebadfdb9b42c87d974693f43c2798dfa194ffcf37c8634741e72d977e8d54e597e15d528d19b7b7e6dc762174c73d5aa53dc8604fad27f2a8b2079725aa1416b706d947cd19b0337c4c0a06dfb9d4df044570097ade9eda367d94238452db92e5973b877ba3aeaa7c705a1e2151fe26d00886d54df009bc6b4a32d59fa9d9f656e4d08147f65dfe37b40cbe57ccc976475966055bb74f2d55d7ac1ee3b109aeeaca6e5))))))))))))))
(br 109
(br 107
(pk 5 20 0x2950f792689331d5fa956fc0a0d9cc9d84ab6ed67e7987c7a61)
(br 119
(pk 8 46 0x2e88e65429e5b6a78b6fcbbefcd3d9a2e84d92663e6d54aadce7264b1298984f75a39a0a5f5f31f227dd1d51aaa9b2505a882daa8b6ada94b51ac756d86702a556ea79841249824b50e6d7f5f6d79a8176aa1fde6fb7e499bef5b55e5a846b1f3555049c91d405e76d99274f79251dd0885912e903ca0bff5f37da9d16ecfbc22b55554ff048ea48a1ae919679a5495538fc474720ad021f9ebdd5b0868b17552e8e082488cb1adf952ee855b16c031d5b92cc52db53b541d6e32b6a161885d2a99a3d198b60956c7ad45ee0b5b92d846ade16b5417a59a9ec0daafd2ea9dbc36fb62a5db57b831b6b02defd87555139844c093132836db2ca4c2e28b2609058b66998c0e610fcb56abff7e969b444d1bf5b51085db6b71f)
(br 127
(br 152
(pk 6 28 0xdaa59746b7e4dae50ba96c40e259753b10a9eb4755227cd08f45b37d2af5a3d26df81d9f16899cdae5145ae510b3ed9b5d27564913a2d5f)
(br 179
(pk 7 28 0x269b43cab1e82dfa8721aae03aab84d0a0b7755cda9ed7fb4a85605ca7b3d0a5c9e5cd03bbe3585d8d9752ef57e44a879d9e33fc1602b5ec58a5e48d6dfab6076079e328eba5f93fd2aab05b28035583a2fc039b6079e3207947645142cfd70a9754683519b86fb439668f4b05f6a318560e85ccaa790d754e356f)
(pk 9 49 0x1fab840e818b3297447931292c256a89c5a85319966ca3a7b08b0eb94cd4292a779921468355b27e950865fcd93f78ab61f9b50a6349b510adafee6c82deafd328bbaf3509dfa13f0588e9d93cdaaa8337e5bf67a047af532a17ec9ba78b61de6dfad78570e498a70ebbe9db94c6bbf73c9e62d15f4593b3da066881f54f1b7e5da34c64b2eb6e9e6499ff60cd4baaab3f3f42b8716c16d1898d798d749e334d19992fc99a15b3eabdfa6553c03c745bf029cc5a9593306e06ae4989736aedf19a097caf999268507aaa93337c42791d5af0f1e34e99cff93313e952a20b3359ed786704b1acbbf545171d1482946abd554d08eb37df60189d8a1cf0f16a574c6f8cbe43bc6b2663a4a8836ec89f7e597475b6a2bf5761d2d41695175551d54f1e2d828b3b5d85c05e20b4fc104c941e25d57ba3a3c4fbdcff9fe3e63ac7516cb2072f5af06c92ef9b5633cdd94ad572cd0a35bf202cbb3fe1e07b74214669b2213d0b3b2eb03de494f8e919693de597c8d651d51a56aa42f8af0bbf26364555cffa0d6bd1edaa5b3f7ec3b7e6d87965fb6cf285f784d3649a9db6d488e6f85c1b4797e63815d679cef94f19391d2724168736d3601a1c168f4b5da4f6455468cc2b3ef6651d0697227726876e54ad9b6c029b29f34c96a705ae97cb3fa784345d2b3d0287b55529f546631add1dbf56c4f9a6257340e9b066ba49cb3f3fe3abd422a55760b6db28d5bc37b3c968f16aec174f7b9f65db6a4fcff53a3deedb09bee1e79bb2a5d2a497ec3bf2f1ab)))
(pk 8 38 0x5173dda4fcf2b77acb222abbf41b4d8968f3155555daa8fed4b517e8049f965da6fa6c6ade8e9b4c60166108f69e8bd55db33cd6e076dbde857aa04c6fb44128e542fd775f312ea524a2cda85dda14a6d6f0a3589f21ffa83cc955c2e97a7abe6504a7d555eea50ba9d6eadbec2907c3380452adced1d482aaa32d1f0235a973099295aa955d2df967225888d5bd2b0e21328309661f49a5977ed0e8d14b552e442d99ca9549b5576a1c3e5d6cd1b0a5f2158c2ab6546635a789c112d57d76d7))))
(br 88
(br 92
(pk 8 36 0xe637cf30bdcf1a7799225d07a56812e442634d8816d9882da3c74ddba0d76aeb1ce0d914a38fe871c9d9a4f4f67b8570bb222d8977ba4db6df8f54a054692d4ee6e53199e6e3fbdfb502fcf73419680a5cd06d9b47457bd3bb52584bf471a152fb3cdf6fc54b1daa0b77d0602bcdd8b553a4330965b6cf2f5d1152cb93a73fb177b5914fb67aec86f5da8e65bef4724e9ee968e49fb5569f47b56ca38f98a2f553c59ed7d8b414966765e3fe8cf5fd1b5f7b46d9aaf09ab26cd1b55eb0adee9b3736612a5c7f4a87d02fd168988e8b)
(br 115
(pk 8 42 0xf7b1b3f6d5105d09a2cbb46e53100a9cda132d412a7a6c6ea8c4a610163ab54bd2755dca212fca6da82526d7096170e6854f207adc0ef59eff55f312e625aa97219840b567ae9575b7264bf37888e97d160bdf64eed4396e61730edd1a1cbb259fde88a96fd6e148bd762bd2a8700ab50e4f22a44badc27a3491db55ef581c4f9cd021de3cd9472ccfb039844dae3753c9513805f6db244bd029b4ba3a9843b3cb2ebb4ef03b7e7bd69a12e5f96a28531b5d6e2105092c1b3af6bd64353cc6ac1d88e430b97ad1988bff43a83)
(br 107
(pk 6 32 0xbdcd898c3eed4992cbf70d76fd16bdc12094b2bb10ae95c33b7b97e877e8ea2a5aa0dadc0e0976816af75913446b47447459c61d925b5)
(br 113
(pk 9 44 0xddf615cbf37deed5d1a543b49ee1adddaa78b40aa2b2efd2975db1c3b47281afc2ba4759be9512ed51f33fde58b5da3f884da1fd851d02a9eb73d1ac163097e3d31bb4f20bbef1140ef9cafce28d12a3cb219c0279c76aba0aafd18b62a45715b5d3b97ae92cc744476cc37f731815faefb755bf6a787695169ce6c1ffb53c99468e6d2c40cd0ae95c2a5c7f1ee3ab4c651c0a6f857d74a836bb30bf43ded16896b845716a3cc225c0a83d579415d94daecf2f4bc12e52d49b7e83ad4836bb29825dad73923d26c7a617eb3cbd4a9be2d31d0cbf1fddabb04fbc0a073ba6eb569e318eeac0e39494965d17aadb52151a384df1ea2d2a1705e3d5dae9e2dabd14b7e50a7bb1b2eef9dc3aa7b740f364583a0e2f7ced0a9145a340ef75582d2a87b53dd92f0665fb6a5aed7dbf40a090ecd4249c50a4b5a3af9966b5a7b039142537a545039feda8971ce5a4f56c2297e5aa6c1b65c5ad1995fa22f1f752a28bb5ca3fadd4f13bf7a2d840a0913)
(br 104
(pk 0 0 0x0)
(br 105
(pk 8 32 0x15fd65e874dbf2e18b43bc0e093fc31c394cf2dcc7a2d038bc853ca6d3d9be956fdef17bd11bd0397abb168a9098242df93cd97329bf6aaede5a1c57048040e5e8b73c0a68d5a15e1d6b3c81412e56781c5beead9b9f6adb8643678854f16824a6f5638bd84c903fa7316cc0a4367b5d0acb9e47a1d84ca6fd2e442a7867948850e6d5f913e3ac7acb88426495397bfa9b0a4a60a6ff6bb7a8dabd613059b92ce5bbe793ec3b36aed8c42fd153ee1ebefb45a1d076f790d3681a0cc9c9845acb824188a75ce6052fcba070edb6f11e84c5a09cf4d8bc077f55b3c8143b3922d04b94266d78b55a3f737cdcfbeddd)
(pk 9 40 0x45b6a8f0acc486efb6c0228b66e542994c6a71e9a87dda074b4ff04876734b20531bd15d617d2fae921b0312ed98b59710b7e077e84b14ba16ab2e13dbf7a5ea2840e0db6a216da346e253fc4729b99e82dae6d42e27daab2e0db86df9dc122514b9aa71c9429b814c91647a7f9846e09dd546a50edfa87ab8a9cf53c10afdfa3f42eda8020b645f94acb338d972cab50aa79e5fba35d2610ecd9476e814a6c0f6bb3c68d7ac8a99d75bf3325f94ad199660723a2ad87e5cab50a6326debab9a1103048ae055c2ce457b5cf26108b2598d0a530eafc0347caeb728aead55d6f5198af52b5cca797e9ab3ccf45b5c6ad1eefbb540ee477b9aa05ef38cbf15fd6213b4c66545a1dba813d1ac65825ca4330b9fd8c767c28b4c2874086acf6a8b5161d99e2d1792e551e9b0eb75a30385a810c64b350ed977e814508b4a678eab22070e99feeb95a3f7048980ee3b461db743d67b1ae95ac3f368cb03a6c1ff6896214dbb584120503a9b55dba2898dda09177282ff6a7b7)))))))
(br 102
(br 117
(br 108
(pk 8 40 0x18bfe5952a545a493b21749a35f669a943f169855b1f1bd6e41243a3cc2253102c5c576d97e314b05cb9093b87d759fbf230bbef5add1d4a99aa5e50adb31847baeb668703a3a612a2e53bb6c5ae2638fc96796339b4f0eddaf57e87ea7ed56985f3f76f9a61d81d34b556dea1e42b4aac8a2064cd7cc4fae884c75a8aad0ef49e3e5f98a17fea8dd95282f1cbacf430f20705e3cabb438fea9c96950add977a9dbff2d5a93cc0e13059755b21b6c9ac202dc5d92ebb4f3f6dfb956b3b99e0faed2a8f7415144a07f772bb41b47470b7eec8aeadad6771dd5acf3ca19da8f56c86f5612f09a0b30cecee01eba4f1bff38d4e952e965883a8569a699e43b4ab543e5a679842b4ecba3ab54f34f65)
(br 68
(br 258
(pk 0 0 0x0)
(br 196
(pk 9 35 0x11f76b470ef324b905aaf1d4ba012a2ce427bf2cb9cc33b9a05f48a5a973fee5429dc493dc473b90dd1cd91acb95da06bbe592cdb6c6e692df965d0ae509e66c69af47b035d8a54e3e5d1cc97412d4d34ac26baa543f735b6854692dca46ae9dcbc27b45b1895c6d7ba38d6fc97217d7613c2f6556b9a853b992e51f03f11daa9555adf52c4e567aedb68f46881992b7a0b25988333d6bb4f048c6e6a9c67a5b66073187e3a84cdf2180807a779a237ae84c92e56f412a7a3dee678ea430ce632e50a9589f0fd6f42784daf3fefb15d4f47ae93d88e6fb17e55ab78730303a544b9cc4ead37c3f1b54afbc3e4b245aa6f8b6efab42dd1d6b3be1fa1ce6432d4cd9b29f26eddcd170968faaae52e9942e98b551e01559945f70a15a84df72a9e0900496a79652b7298d3e0607b3242659b088eb292c26db65cc68f05b6a4a82e356e0cc5b27e2b54e9ac4da98b94960b170f917ee197664b5baaf4793f0b825f92e52b65cc61f612d)
(pk 8 42 0x4b2d607128b60d84f152bb05707efaae5cb28045fa3a594ac3f6aa33468ae0777d4f1f729cb0b98e7ba3ddefebd16a2a5c50a145b13ed57a5970b9f7da5ca35df03a1cab2fd898dca19c1352dfa63313fe68a1433a45e8a6772a540f6fb54aa091ad678674dbdd2a0177ad4a3c28c3bd91422a972e5df6a8ad48bbd2828f008fad6459858a14952187deee82d5450a14bd952b27272c3f18a3c0261645aafb5bab493b546aea8cd974387347a4b03138e915e0829b334512fc5b06dee612cd765c87e622946853b664851a972b5765e1152b43b183e85a7aaf3ecc2b7a25c1b311fcc955d57a354fedd98163aadc5763bb4198063aced7aa4c3e4d39b6645987521d9b6297687c9abf5bd55e9581cd1f706cc42ba6c7f1bd5bd55e83ca09cb7b88e0d9668cc4a1f53dda6187325744b09)))
(pk 0 0 0x0)))
(br 127
(br 72
(pk 6 24 0x2adaa796529988f767a9e133cecc03312b9e15d52792c5105a1c12bdc5f164b56cd136527bc52a01856d53ca1d75b965ce5bf30ba95d9)
(br 153
(pk 8 32 0xc2938f539b55f06c02ad42b6c52770664d16e76f13c6835278139dd1e7a132f6aadb6ba9d5aab67bdcc20cccd57c30ecf746b34d760865e630e8c3baaf8d1c19bc82c5b65375e285fd65c4690c53b426999a8d0668f38d5aa78cecbcede278557324f194752b22aed06a4f77c2be5072cdab58d4f3bcec5c4284d9778a9ef78af3b4b0e5875574ce81a3d37d973fe13c3f00de25942a3c96d70b95f148cbee0cc5b27ecfc2ecb92e4cefb5)
(br 162
(pk 7 28 0x63a68bcc56b654298dca8f1ac0317e272182d0ee531956a85c4a4589426698562f23c5e25319506683d579b217af99279a56f11cdee5997e25314daadaeef94d0bba7704a8d63afdae49a74aadcb2ea5)
(br 189
(pk 8 34 0x57ca66e8935f1a3a5f1d2ab964df27ed44d094cee79b03388c6ad4a1597b5271b6cafb6d1e1589e9c53c2bd9ea81d6ccab139780679a95ef6d8db2524abe3d4f617d2b49bcb144b915dae8f3684cf2633b3de15aaba8d28e2e82eabdaa1f9b51ed9a9f3b1eebb0a51df9789e355ccf09bc5b6a7ba16e53d93f1ac548365900def6aaae4d27a1d8c7beeabfcacb826f543bc4f0aae8f627d2b1adf9479b50a2ba3928ee84eee555e834548a26353c020da94c42b7bd2c0e972850bb5c576bdb33d43d29a2c161332a9c6dc1b5f2cb5d0ab5ab6f59b448a76850adaf0bea87e79f755b964cefb5)
(pk 9 45 0x11c4ba54c20b312e55b3c89deedcaeae557cf1b2e3abd4fcbd2af867788942e39c9a1ed9715e4bc73de657bd59926f80cf91dab942e6cfdc86ce499a518eaef9e44e3d0058c034f199240f28e6fbd5972c93f7e4b92584be253b283685772be2b07a62df9bff60d98d8e4303d9d994dabada85f7e42b6bd0a8f29f77c6b2993bd422a5557438c0db546ae9dcf0992ab94f9b217d55557a3dbf2ef9331ac3f1d47a177aa55af0ce853694d1fee23c7ae62f611f6622f0b3181c874987fee27ab291a25c8fb4999a8543fb98e8749a599228966251bffb7ba4ccd568165989c961d4aa64bf225b2a6755dcb4e5c9f665a793b4a8ba973552af539a15eea6234a65d5fb1194e60198ddf059655b72a3dea27568a4026f8f53d89742bb8d5698ae956cdf66139a66a15aa61ab7a84cbdc4f0a4f0ae48a9d8193f7355662737bcf1992fcb229cb5d2ad82c864ec4ec953bcf196a7153d0a7fcc57492fca8acb9cc161d6e5571f9ef4a09aacc54f6785c3f073dcf74a8d36a922d7bc52a62ba96aa5248982df98d325bf3c8ae47a9e253188e856d82cc4bd970aeee3dc4ea7988af5fab5ef00b7e61324df12e9ec475d413639894c5753ccaa7cf17a55c62c03ad4cd396a29c5e88d6abd9e172f92a299dd05549e349e7914259546ef4b91e9ff77c6da1c2e4313fba1ecf0a4149e7915e66b1b2ee57e438ed5ca87008941d4b324998755312cc617478a55a0b1390c02ee3347507416e52995ccf2182d882390c57b940e4e3d0fcc4bd4f02d9ea798c961329a8a71650bf6a939c5751ebedbf553175f18495ab1d4f21f94f29a1496904d93282c3f55cf2ad98afd5afbdd9b)))))
(br 119
(br 153
(pk 8 49 0x22c5e3a84ecaf5f181d6e7a394a37411d2d4268b4f8a13b8250f6c0f7fe159b28f64cc27aed1ef2d9734db5276d85e4b2c9eae92768f67b7daa9c61dad63f37887e5e0931b6ad3e6caeacf72bcb7e875afae955daa87677132a229e2709955b9b6592989fdc19b3f27e2d809a73999afd45b75a89666f8f4160dbde8f0750a6353cfd57dee8e4198a128effd9f8f9aae4314457a2def148b6a7b3dae5e71876c219e1f92c52dd0596da0694668b50aeda90be9597253368f9ab6e825446b1454f479855f9d89612ffc3b7eb5d97620bcd9614998dffa9e8b64513e93c0b04bdfb555efd2a14661d8567717)
(pk 9 67 0x1bf77d4b87643539e37a2545572e4d172856dd5ac4bbdc3e5334c116927fc7d1c807922806b40c6f52fa557a2904c934419a4f5157443bd28daaaaecfcb55f3272e84a88208e17a51edd05d91d56f45115ea51d685657294cc51ea7fd2f7fe6c8225b65ce3796da9650e18eabf43eda9747aee1be161dbf45d6e3cc5d3112e43152a2b773cb56a46b6a8a133ddc2bb5511daa43516be7b9cc7c2b3226d6dabe4914d76937c601a48a28adce59dd0e43254cb5f0be0d8ef1662d56dae8774e51c498883af7876bb1707c0207e62fb47836952d95d5728ec8bde15852bb8b0aef7ea8b21f1d85c1e84daa1f88b4fa0d0bbff6fccd2456ef7a2d258d971c4925d329ee6d47b037bd2a6f94af9b22a0d528d636d225d56d33a06bbeecaf9ad6fb4a84cc4b50fd3bc5d24f89e34793b539dd51bb29509a3aca784a3a0d318883ed5bb0edf90ad2c6cc5b2c845aa13714660169f317d8069e10ef7c6bad2f8337e6be6ba4c62927e8f2996a3acd31ea7b06dbf6e9393dc4e1367c58aa867fbb8b7654ddb700f49eec9175f4aaa505fe857daf009cdc726784be5e8aaaa94b91d4b2255685cd5093e4e9c9677f715ea5142f7a2d556ec9f8505a7fdc5544e01e51cd13421fb7e8705adc1f248a5bf734d36456e7177c4e0b23e9cd9afb72a50bbc44bfbb5c753dae61))
(br 167
(pk 0 0 0x0)
(br 79
(pk 0 0 0x0)
(br 113
(pk 9 49 0x15c0e7934d1a37aba4df43d83367e4fc5b7bb740ae227555b4fbb20d96666bdebb6a9e41601e07b5c24fde2785f9b75ff8865ac58865215abe6847f1ad198760f4b357c525b5dae8da9d9659f4eba80124ab6af8a49d99a59a9d76bace4f3552fcc9f9787b1eba9470ca7a432cc3b57ddde5add8d6b65cbf0bcff8a6db7bc52ffce35da7797e639da35e251d2b276ba835f90ad6b4b0cf4f7b30eca65767e4fcbf7e62977dd97bc7a0b47abffa0aee2254ed5fda8ee533699a8d7ef6e381423b55ef45b747bdf965cffbbed9a2ca66c9a27769bc5bb36fd1fa2bea90dcdcbf608abe13ccd568f915569f1ad818fefcd4ef7aecf2d77ba0b1d6329e4da3d7e69598d549dd1eb593f46ab5f73b28eab6d43bd73dc22bb129ef1d957da978bdc032f5dae922d72a2a5c8f1ebb97ecbb6ccb9c51af7a594d456d676fc9ee0bb71dc249fad6ed7293b5d5eeddfb2bffa050ec5c8d7b8a45b1e45d748a2d541993f0edb52d)
(pk 9 44 0x32ac832bde8ba28b67934d64458af2d9bec4c97424cd7452637c36e82d545224b888f3b64528e8d7bbf41d845d9314587e4b2454aa50475b953b1f2f45571a389f2a254272c75742dd47b2ca34865303a9d92cc4b41b3bbff1f048e5012987d9fbff468778debf083313e8f12b22dfa977bc3b16dfb4e7b87daa6fae8d37bc2b3887d26d5219660db743b3baada96065a8a11ad5b0bce2cf3b85f10d24f09e36457fe51d4a95823a6cee6d310eaeb6c179c4da6271b5edb2eb54447d0696afc856961df3c3d56c032583a772cdbaf13687629f749e2846b0acb95acbf0ee223e5a9476318c3fb51222d9ff6bc68e78403c3bd27bf34aaf8c1993955dbf552daaea51c6b69f396cb8365aad6f136bb215a943f05b77f412596dcbad52583a1598c022f313bf6a342bbb229313ba951adb0f876dd8bc701dc7126a6ad316d8a20908b661f592825423acb552e159661d8151a7916d4e7745c3936ad0d3459c66c1b568a5574ac8666bb2f78a27182db5048f2e3d5a8d38c3a9c6ee5f2da8a2ec8a575aa04bdc160edb9894bb547c633bb6a4b0f96b773cb53693f0edda877e8b843369722bbdedd6ccc451318cbdae8266e381dab2d54a7b98a2d577e4d96ccca63429bbda792d40a3d52cd8ca3b0f849678f452256e9227fdd90bad6e6e394ff423d3b94092d611654ef70d3d51eb7e3a9eedf769dc3bc19b3f7fe622d88bbe091d9b8b7516ec9dd4ffa3bbf5ba115ae1c17cf65fadcc22ea5fb)))))))
(br 81
(br 153
(pk 8 46 0x6a90de2bbcf308399780b2b725c97ed19dc03cc965dc3334573fd4e0dcf1992785278e9742ba23a2cbaa30ec5b3c9be5ca1e7704a9c03cbf5284f3cff1c29ecb509e01b47571f31ad5b1646e6e92c922f615d11e90cb32fcf28e84f0755fab2346e00d58e1038078d65f814da8e8561357c9c8d110255601ef8cf19924e4744e4ab69ed578f98d608227c0309ee1b46f5b0313b569e03adaabe8b7c65f876a505b2e8d81da3514ff299dc104b9cf308e904a9e3855b4745c12f74dd1d68c92daa1eaf85d4f45c18389ff4aa0cf24fc659c68f1d6014ac42d7a15579e5451a8b1a3ab66d9db11fd6eed)
(br 125
(br 108
(pk 8 27 0x2cc65d3bea92d4a29408a91d4de8d3cb75ee2d87ffbb3d4a5aadc0e8d34d5787521b18578edf86f40ab475bf32e52b33442db5bbf4c65dc76278896ad4798d02e56a9c40a1bdab3b2e5dca687b773c2b474dafd1705d1a48b66127a55a23f68a5f131a355adb7e85c12ed873c456cea489e4b5498141d72add0e69a5a3a3941d8c421db66fd053639b4bc1d574756e713fd95da76b3c5ec502cfc2b9d05dcf312f4ebbe8e8150ec756dda0983)
(pk 9 45 0x25d0f126c77ba35ca4910a5537792f8d748d66cb72abd974ad0f42fe8760746c18b9403152596525975ee4963a1e6e5ece4310b7a9761c27696e547b6a4fd5a15b1cdd1eda30ed1659176fdda3f487a5b797e0729bb5840a3785977c0e3e5be4f1b39396505c37341d49b7aae5984f6365c3f46cdf3fc6527e932c8052c120eac0c16250ce93219bce28b7b8873a792cd0a66aaedd0acb2b4770d940f6e82505a300ee6bd68d0ead1da84c969f74111d209b2e18a2256aa6684505a1e797a90cdf5d0fc96dc825ca5e5c814f13181dfa8145b74ff12a3c458b649f14f6699c4ff03a3db6a3a4de4b12806ba0917016e181d161714b46956f05cbc3bc8648b747597588b25d3668131bcb42a4f52e791d44e8b4a36eb4656ae8761fb86077e51b377b94adb6d71cff048de0e97215a2dbad1bd25d0ec477eb1c5ddc4b17bf4c54add53cf56c07663c743975bc0e14a1c8562fc2e8228428c6598de5b552659ed29f46dca092cc31dda5147ab53ade2edd028de091eb1ddaee6d3b54edc10f70c919d97b100f2453c69ed1b34474b2ec8adcb7e5fab68e876877eb6ad1b5e7f925da6104c19ba37b18d6cba36f556d1d0ed198a2a29243f3fc014b2fcb30c78eee5cb94fd5302bd629984b2fd6d98d0f8721e872fdaa3acda536207048f79501d85d056e012cb50a5f29f7e155cc6b58849114c0e47acfcc97e4e585f0edc37e98d8b9450966093bb57b47eeeb9a0976c190f14b46536e8ef9b6765d6235bf5eef10492450a3aed2fab))
(br 115
(pk 9 42 0x1dfa1725a05bc1bc077614b121824935dd3a9edb4a8161de5a51b7e271fa29ad138952fae9514b368c2b538ba2eabd97245ca950481d3285bf330814bf03fba0f3c7be7a9ad6358f9bd6ad96a8e9b5aa2f18189d5a6c81fdd4f3098c5e3deea71259e5a88ead18bc6f298bd889f1430f67efd6ad585ea79886531974bff712b7e9464e47088e5cb2e2a44f8af7ad4f2453d8d619cda2b98896625e95874c28372b54135f0fe04d021103d694f3deb57d33b7efccb54755b1bbed06ab0959e8737a4d06139b40b1bf89e50f27ecf6fd07b517bf2488f117aec22072767a975b9bd94a74e57c23fa1ee6f40e7d6894220b56c7ccb538bde8ebd67943df6b7298a283171e3ee5fa1c022eab605f924ae94f654581bf5aa35b7eb5a5f2d4da1b575b567a1def37a5f7e9fcd943ddf0debe8eab68303aac22c61ef275d8747acf1fe170b032edaedb52743876be816fd6e87a0ccf43bec02d55d88802de961743a6f6bc0eb5e19cba96610ff9484f24426b705c2992fd4681d43dfe213c80edbdad12c0e222fedc7)
(br 107
(pk 6 21 0x475026325a1c0a7fbedee678c5aa4b56cad89d7537f75fa0726e35a3a05ab672b71e925da1745abe11)
(br 113
(pk 9 39 0x35ef2d2ae6a97142fd6a21d8ae5fa9e5e90c25925df34c8edb7a26489f1d14ad1e856bc514662bab400b29251a5ea7a547aa58b82fdafd0e84c194f2f12d4c2ad97e774ceabc0e5e4bd64e49131e3b552a1d1eb0a0b98cf2611425f8044a489fe9daea776e4df65cdf8ea753f3cd1a554ea789824a7168e9b41b32e84d7a1d8740201a975d9be5f8f44741efc824fbaf4bf3b9be791e8bf6a9de2d97f14f6724e697a166f7ee387daf7dceedb1729f3640a59b94ff15d2a5353cfe17e7f98c6e1763deaa76aad679fb76a77b2e6f9671c17e39b53bd81ee840e40a2a4579e4c6952fddb5667899df740e2f457bddba950da49c70249fc022b975c3c76efd8bcdaf74a8943a59ed81c7cd57b941261af9eeafbb4de950d311c2ec0d5635aea1dab65f9671cf18f9b515adbaa7bb41cb302b3f0adfa0911)
(br 127
(br 105
(pk 8 31 0x3eca6df964c2aba540e87b74bf11c7a47ab4c20743cc6b5b5450b9412af88e59fb972792d5eb028f1149392e93fdaaed33b7cade8d6ab9843b2cbf26f65deb2ccda05479ee055db2ea2964b37a2a8c6b474549c62bcda614996aafa1e967917a0eabe072d4da4b78b19b547fec39b65e12e1c02d19b416657ac5ed5a78025d37db659b1c5d78b5edabf54f0098db330abe3d00d37cf259fb28225d7653d4533442af84ad62f36b1)
(br 100
(pk 7 30 0x45804862556b75fa6312db505994c695ba09e4c225038970ac6590248857160121e7a3a2a40a7ba1db534d97475fa250ac0e4316cc226a79b45d15e5eabdeb15c09b1f3c3f31bf5df4a81cda3d5d98486a50fb5e81d173b16dfa66984165e158af62d5)
(br 93
(pk 9 30 0xde5d109dd4b924b35db1f6a03a018f4389c80492815ded47c90d8df96ebf4be4a8876379ba025c81422966ca082851969e531dd2a11b1fee7712b2f4e648b68e88e42979b56b5d94dfaad081abbdd8effd9f4a01a23ab60b6ea198c048fdba8b4ab084513b0fd8c4a0b55d0f7eb74ff6bd1ea7824bb0fb6f5869c0bf5af429fe5eb94ca5d2492c121da5421d336fa55acdaad97e2f7d853e7af5fadabff4a8ae2f1bd95e49ff10e6d7aa3dfa158bdeb2cc3a2862d5b0fdcab590fdc5a8bdf6ad9229ec14babf5b50fc914f6167e8bcc2432e9b55aa7dd29f88d1e797ab582c6500d1efd56b6b4a4336ab618f6d4ec72e9b61cef516094a9e4bf68e3a31de3f66f152b7a5a9fb0eef94cb3429170f3445e435d6c0f474df0ec2b5acfda56d5dd88c5339e130975872a12f93c6dcb4faaf37df911c3f07)
(br 197
(pk 0 0 0x0)
(br 94
(pk 5 19 0x2ea7a14175d4abcb11ca2bbe8532fbb1df90c594bc4a0f73c3f6a97f0f31ab68e814a6dd)
(br 92
(pk 7 31 0x12c2b63bde5d43b40cf180694fb228b65ca7b6cd4e9327ed5188865d5d8068f34507be347253e384f188ec8a97cffa2d8d035749513fc4398ced06a597c90e632eb6cdb4b47237a648e8b1c105a844fb94c69d4fcf7bab6956f)
(br 84
(pk 6 29 0x7ea3557cf181e782c5715ecbb86a2b66fd482abc6f40a7155d759a64332922f5fb804d5388ae1f97584df2d52a09)
(br 91
(pk 6 23 0x7e4ec5e430ed8ea738696d52ed2a55bde583ffb1f329cb370daa1ffbab61a7f6635f814fb029e93bab94dbf)
(pk 9 42 0xcb2f4a7db932554ae955c2b6ab8678d2fa97248767f93b075754f2069c47805aa8dd9b950e4933db6fd729951e634eabcffa14db53b3d1e876a9769e67a3d1b68daf6da9e651fec5e49752c5ea76932e90e62014b53c5c5d7f51bc7a5062aaa779da5a94ff49a3afc9b24fd5a5c99ada903d914f1a4f41a1d87e2170dfa38d39746b5ac2d2adef2c11de40ec572482d7497e959342994c4d3638d99743aabd07a3929f0ed2a78cc97170c775553142a36d1bcb6a26d45cdf70c75729fe2b12781b1cdf41a0724fdaab4fb8648ae90ed1b3c9fe296a2db68e0481a753f3c65b7f163153c96badf1992dca0f3c635b2e959c697dbf34d2a5a82c425d09276a76cccaf1639751e5e530291e0b7eb5ee5258bd0a4305f6dbe5e4b1cdb656079721fa636f49b554397e4913fd744122b8f54eabc3899ea815bf11de94aaaa9947e92dbc27aed5ad55e588e2ba3da4cee63c772822e4d1e1d5d7e9e2dab19220f4df0e96e570c4aab8ba0a091729e7fbab63883afd6bd06b03d1ecdf048cb1d491555796ba2f131a14817eb6a2bb9a6cb868531b7217c70b031dcba8531b1cf4df1f8f98f95ad5b25a9e21cc4bf4587445cec548457ac99bbeb587efd2485daf2eade89f47b0ce8f1e8bcf23b9d47cb03c709b22be8c1175412f10b1ac1712d0a5fb15bd55266b722d8cb46a9e871c22b87efd3c8f917b03d4b966d5a50bd9da1cb56a97e6303ff56a97e87815d678db93252fd5c0a530daf892e9d19b3c2e17a173bb9a0b0fd0a4b31951c717bf5eb8f29f2cc0bed58e630fd0a4b87568144343d5c91f7fb)))))))))
(pk 9 47 0xcf249851a29da81f82c23e29546f4a7d4b9517a297c6b56d577bba39c6852d4e27709a3db5e8d2e86743cc56b30a5a9e597ea3aed8732885ca956d9eefd3b9654f32a3a3ad6b7691efd2ebb5168784ccac2019794a9da9eed1b611f172805f6f8d578e9272e8ea2aae8e8bcb762a7895da965d172dd2a27d977e6b59c6fb78972018b6870a4928ebf69d27a0f325d1df90ec0e3a8445e47bc4c54afb2fd81e1d8b60130b559e933cb2aaf0930e8e8aa9beb5bedd04f2ab13eaa52b6bd2a2f2c86736c026503d89f129e5549663d578ff5ad0ec52c872484987cf3c6955b81c228f632ecc95b8440e7f8eaad0ed1eba0881d5b55a15aafd43cb245ab42b1fcc687a0655bf1df0fc97b6c3ee7a9746998e3c0f6fc9721d96aa2b54f2fd49a3a2e52985024097e1155984f0a333152becf3b7db8e09)))))))
(br 95
(br 105
(pk 9 43 0x3f74623824960d81d76951e89cb79743b02cbd18e1efcbbd70cfddd3fca381c9d9940ef105bf69d2a5d4ef048deb9755e5bdccbb6afd311ba8f15cc4cd0fcba834c613515b37897b4edfbf5b97aa4f3d46edf1968f6b721a55264908fd81d5a2149c4a3d49bf5b30df5d5a17cc6490394ebff71fc4f65fbdd260163058450f3fc9623f474e0d98b7e38d537a7bd6024921dbdc26f2d57144c4d57baeae1066097de070776a8f663472176ed1ea76f07eabb47f624b5dba955be5a7cc90bec8bf3fa6e3ffd47f7ad6e5308c38125a43dba374dc25d97ad9f98d6e3f925ef0656b9afd6a9648605b55eb0fc0a6f218f9066fd1167ef71fcd98b70f02f5c13ece0dbaa798aec265e25a9dffb9a5d6066f97edfa972182cc9335ae3f4dce6276622d7eb5f9af79c42c7ca3651dbf038eaef58e1d41e7fd6e075aaf703bd6631d45ee53cd9fa9dae3b55c0387f8ea7a1cc4125f8b445066393b7b9775c2fb3947b7298c22074a90d062f6a2db3104bd45a735b8ea87dd1ccde70cb51cbd62f52e8343c3c7f61)
(br 108
(br 152
(pk 5 21 0x536eb945aab8f43c4bc2d2d02612fd5f5d8568309a9ea56ba1cc5b3)
(br 113
(pk 7 29 0x52ef5b86e52e94c168f4525ea7479ddb67fbbe6f52ee51c2256065978b2b72a7b511dd5f2cee9e31f25f81283aeca552daea79bdab3b0ec5a2153825cbcc76f098ae66aed744bf3b90c5a252cb5595fa16cfc2b)
(pk 9 36 0xf753d6e93539fa5d870663c43a66a9ead47bf5ca2e0397416628121cc52df9515e21e5576a8068818334be623119677e3c19a8adb61a51fe8f6f25279c62842f9c92184f4ab5526fd2fc2cc60597e0eca8cf1cee3dc166f8064306cee158a21bfee48ad0300d5d6b7a94687b1c2624309836bb3dc5efbafbd104dde9ddf650670fb86db3babe0cfee795d4df546434b55e06d5a931701d8c34e9417fa9a596b814179fe4aa9cb296de3d1be4cee6fb555db755f6b94c0a02ff4966ff71bc1d7e92c5cb43d52b95575154b8aead5398abe0589b5cd72f6ccc20777ca5d5f7b8965ed703b28f58581d5d6819e32a293d9152f9473659fbff2e5d941a66a8a158855f56b5db35287617bec2607b1c2f177d76a287fbd2bb09fb87cf2017da975d6e8450bd69a1ed6b281d9a6afd282ff41eed3794a8a43b0763c79d102caf18303af2d2a1da5f28e66a1e48b7edd68d4e5d6045a294688e3e4f181c84b2f0fcba959e6fd55e13d4e2131d8ccd6ab8617a9daa471f26aa35df6fe041f4eb7ea5c2d2419a0c774e8de1f313ba51aa343c5af731c8e8d4b41bfc26d14629640f6e52b09eef98dffaa367e1594d278a269a34f591d0f4983316d06296dbddd1dead556eb23cb47a04162d966ad5a38336f95f30397fe25dea87287b553c8ea7147b14bdc1b11cc4bc08ef597ad1df1a519c6ba2ca0731a0cc47cb727943c3f3fc960de3b7c6f9bceef73fd3bf65b9bea5c3f0ecc62381cef8ba620da3c5a6fa975685a8a07319d0b0340a8ae56d91e76fd1773)))
(br 114
(pk 9 30 0x7bc0bed4c67e8b4de37366c627c1b12edf94cae25325aad1b94ff1fa0f69f4f666814ed4921337a4c2e6296ad1082672ff4a8a0f13af716d2dfad542bbe133163b2992f7bf2166392dc31b5d9b8673f7a77a5664b55a316e9d7b82fbf13e32cdf6ab7c99225dea1310a9e0953aaf4ad221683ddececf1b88f7989cf1dfa6330b032c9eac71e8ba9e6f8145a83cc0c3f21b7e9512cae6100f2828cd0699a0576f68f225fd394e4b53cee2b96814df299bb5c63afd4bbd62d8a42eb7152536bb46055d6ba5fa9530ce86f060c3b5728b4a6ef8362bab4339e4df3168c7a6e1753dae770907af510b6c269d34dca7140d41e9529a9c166116966bb53c12efcedfad768cbe1e29dfe2da352ac0c917bcc22d354549358e612f6b945728b8fff541a9e8707eb295cc3ee6efb3de2125848ffbaa5)
(br 107
(pk 0 0 0x0)
(br 93
(pk 9 34 0x5683677258a22852ada88b1f3bb6af7b181cbec3ba9f160b7d8956aecc920bfd528c731dd884a60b17a6529feaaa833f7371dcc4570f968fe074863854b8af3350a2a5a30a79bc988fef08a63a9e1610c6e5aa5d555aa091c2e5258367fc473fc1895cbd27e6e3a88e2aa5cbd62d947728af0f89a5ec768e95f6555878ecb16d5fa7fd260912b5570876f10befa5f4584ed457282d0f42b6cff7ed6bd5a32767fb6aa7622d9b89a8ccbc7f04bb8637704f4b46c7f17eff4aac0f2a2c707d899a0953cba08e2baecbd499276a6d4933b3ca561f815aa30fc0f897c807a0f7e5548360b3125a943ba78702857aa7329b8bcbadb1529508d811e8253b27ed54199ff24b9450a9715ed1d28bc3e9529f08a25318a92448ef2469b6c2debf76f3461da94217d50e1f5dd3de2c77e98cc431370ea97458257ebadf19391c28cdeb18f0e374a8774edf8140adfa934a97e59a9e0463b1bf50e1f4694cff1950e161defcc198af65d2a1d7d817de746acecff6d51a5d53b1dee9d0ae6d5fa7712dfa77f14ce668742d2a16ee8249c219b98895eb6a8bd8e1f2ebcb18b1e744e78da855789f65c7f2588f5f)
(br 84
(pk 8 38 0x7fb22bd1245482d425447489f3351994f87daab2e790fdbf5babef2c2fee51c02d506c0ef785d4687e2c529059152787e13ddebde7b8f476050396fc86955b8072c7297f85e770ec5cc2f452fb2e07736b80678b14ebab4bc96db7890c16591ea56b71522f5feaf85c2b82d16afbd584a7d2a5f93b0353cf12765d15c5130b7e79796f7a58aab22abe0503a9e216ccdc8d3b9885d07b728cdaea79e30fcbf65d6e7f87c6e5a07d1a436abecc2e62707d1ad5f77a299c3f65d2b5ba1ff47f)
(br 100
(pk 5 20 0x2dd3b4f6a28945e0b7ac0e650f8c6b79d55e3f8360121b5d4f31)
(br 117
(br 92
(pk 8 26 0x2edb6217e8f66297fde17f1ead318b1fcb94397a5f278d8d1ca361b64315e114dc7a7fb552adf8242ef5aec52a298afe9e478dd0688e615142fd0a3777cb3ef2f76ca7cf198be355e96bad1986fe355a25cc4dd0adb0f83e7f8eb6da5856fd049df06cba4b498bbb842e530353d0ef24b2e521c9a55555761ba1d2c105d1cc91fcf2a5c5e097ef8747836159871d1cbf4c69d6e18ced2ad1825eb335c30ad165e9dcdb3b8674797a27cff8065f92cdc57214965ea78feb72d)
(br 60
(pk 8 33 0x478dd1bb542a3928e27c7f5d9a62911dca094382ba1debb57ac4ef76fc7a238fe1f836ad17825ca857741ee8e64bf2798769d165a7c930fc5a390ef5d2239a679b7e277ad3a3f99a852045a5e27dcad1b29fe3bed57ad7627429fecb4f00043b166e8777c3fb342b18777afbc47398ae1f32a9e32c39b1a743e7753e14c96e41262875d10ffa5d3190c7cb5577c2f8952b46c7f0baeb4bece5f19e334428dd1db965c02a5c4e7fe38653cbbba08a283ca3922649e6d1894ba3fbd62b9170e81a9506cb2a78251ca562fa7)
(br 72
(pk 7 30 0x1737398b5768f77cc25912a1c5e493fc17c877f9dd9149e274a988bc62015d2698d2c16f7a635290c1618d26975c2814eb94f37fe385a310a364e9a6297354a0b16e4df1ae91fd6ea73fc2f53c3e793963fa9d2cf149aed5a4e4baf76d9ee317100c4fa5427b6f5ef8d2faebc713755947f94fd9b544fbf25c895977298e15c3)
(br 76
(pk 9 31 0x2760ebdd3a0b53c9d31efdf60903e4930b2a9e177282d6353cc2737d85dca3f7fe2565c422353a5fa3cdc40cbe442ba2abc12296fc99bd62b4b21f77d951e8d10895ca3e4e25ca56955d8269ee68fe53bf4bf5d87d1ed7a9f0e1bbd51e2f27ef7c6ba4469b32f5df637c6cbb868db467f8ad7e9968b4ee55d240f2fcdd555745eb310482d53d151ae5a78ee8f266d190d768d99a296bcbf7ba9e7f9670e7e98cee375d2ba2a78b8ffaa39aeadca7988063a88e9d52bf2796a20113337388f10fc3a3a9ebbd1e247d55389a3e1eb545aca610498c7f02bf5e9ac0f00d31895f94ac12fcd4eba9a6796a270cdfde00c1d17bdcc29353d7505a3d87d2b46d752c328ea628bd795187c2e3ab668b43ab5fa637531a4f14423d7613c3efd55e8d9b51777cf3197af5d5bf4aafd4e73325cd56fbd74a393c661c7)
(pk 9 39 0x3d071af0f9a385b2ed3e53aaf04a33392737ab037e8bd0ee1add3a1f0b8f4d32f47fd1b3f175c33b87d2b10aec99b5486c0ce62bc9a8f438973115c7a2f365eb7345aa74294f31728dd2af8cba1de905c37ab9a873b86fb54e933058242a5199cd8e9d2e97e59a1d1e777345c5915e9c1d9fb2efd1b32d52eabcba8753c473b83668c91a71e82cc97fe297d8fc7ff79ee2b9dcba171d417b2a9e9d13eabd970b93adb0ba3d2ac60b108948549a1d759cb942eee16bf6ae54298be36f91bd7a2aaa4e557b2e2f36b8e544e62cd74c76505bf2959dfbd0799269c59b53181ed2a851ba39e6ef5d05f955ecba560908adfb9a955552cd3ae52ea1cc54e4b058d9b1a9e796aa8cd9704b94c4be59cbd68d82c5ee692c3ea72d32584f1828b4a0bfd21c931724528ecfcff5bbb9ff5d8fe9dda9245e34ce205a2d8a673cc752e5eedb27b1f5ba7491447804c25a7711c4e2d9ff06d3a625e1de8d8fe7fb2a39428e29d4a9cb3c82c508854a48a53ecfdff90b165ea5543d9a68e47f5dd3c3f4ac7a9e51f4f0a45df19924e41b5557acc56e273bae82b96b229d2f4f34a88e2752e8708f37d9b8bd16726493930bdc15d26172d7ba543e3f6a13c6d3e8e47cadd3db9a3fb189da8a9edaa3d2cbd1f7a0f1c2cfc7923a77ae94be68b726577cffbdc9151caa95c2ffc2fbf2ecadcff30802df85d4f4786e1f30b7e2f49efcadc2e8e52b7dedaaf10eff2f51eb730bdfe252bb24897ac42d5184bb7e3d6a90c1b49addf6773fc2e99c5085f41a698c2c4475d84f43a9e3f318fe961d)))))
(pk 8 38 0x63872e8c78e1de23a391551962a5eb16837d2cbb762d47b6ca60b7a21de2aa597ad451d5fa2a45c1d838bcf5794f615c2e3ee8431e3db8fe4306d4f31017c72594f8e9f70396e53d8fe4fc510de1d3399a1466397ac6fd3cb2ee841b3cc86f5815aea798bdf3a0107d3a8b06f86714b55f1a5188e1d54d2a9e6e85ea27d0a9d8eb2e8f8778b677d89653a0db2978f955edca56cb87e7fa34268bcdf638587e851b8053b196ef5819e5450ad1a5d7bd4ba594bbdd910393cc52239bedcba106dfa9d6db1b985e979e34aa0cd07b5efcce268bf279aea25644bf1e2854ed752f31856fd2fd1e7f93f53e2d9727)))))))))
(pk 8 40 0x86a70ba9e2f3b8241e9dc5e85f7b1cdcc941e3ac751682e8b17b544b88e4304b7e2d18ef2614d672958eb0201a5325822e3deaad65f6a77ce5b6cb90fbf27fb2922b461da9e85472de42984bd2b0fc6f5d1d4a6c725bb43a05e1d4299aa7ade9a23e63e4a61fb2e7fcf29aab88edfad62bdca87a1dda77ad34acba4b68c123fdb553bf097e01a3aa5623a1cbad19b4d325824dc4c42b7a1cca5317a9e744a8f53a69a9cee2d0b83ade7f56daedd11d6fa54c25fa9cf259439ddf1bb2725ae1da747f831cc63bfdaf3fef539b8623a75df68c965d5d2aa4a669bf6942eba8d68d4387e0972bb4e338a1e224e8dcf35f)))))))
(br 109
(pk 6 25 0x17e270f3796e553c42531e8a28f15edb39916a78af3994deef17e4c44f3b6f94661333dee19ce61376d3adcb534da3fb153683)
(br 125
(br 153
(pk 7 35 0x15b06d06356a4cd03d8d6cf9e607428df3b7282d1b434ff03a8141b3edd7a22715285a72ce83628d4cd76ab668507b3e9d81d4c754cefcc6ee2a76cf03db4f8d651d5b55d02e50590b4e32d2a27028a946df9885af6d97c92c7346aded54a64b6bdba9a3847aed41d3c7f14e4fc7a6355d7b6a4228d76683621f)
(pk 9 44 0x56b3a4c67c5b156edaaf6b387c6ec6ce56b0dff40a01126436d92d3b741742ef8f71c51459e31d17a82c76a3f76cec8afcd1b2ce3eb5b393c8dd06fd6798b940a011eeed0ecb25d29145068b681b947a32d8188486f55b98bf66cd11aeae0726dfa189fd9e69f41e7183aad2769b2cd8cf0fb85f4a31e8a2074c6ddc523e2c869ff3fca6da92ddfed0f8479548fa5527262dd2d452e23473c264a5f3caeb78895d9d7fea971d9c814d4356798b15b61f13bcb5ec1da796e158d534138ac6a930f8fe1151e816eb3ff6a729dee6f89c7acfa3adb6a5ca67c4e59a6d1d628970ce6f87d6eed5ec11d939b0ebb43fb6e56a69ecb8fb2cf55ef4d11b0ed9cefb54b2255ede23d3fef562b2e59b6d6e00884ff129757cc4bb2e1daae59c2b6a52acecf4daf69d5ba17f5899f05a95ee835b559d749c6e5435da8db15574b02cba9504fef55c179e31606abb528b3fc6e5976b3f4a97d7581d67c70b7d798ea2a2c5931b3c02a798a3925ebdf7819e32cdc4d5bc1bab4d41d53c03dca435ad060747651df6dabd60b5ecbdbbe074199a1d8fe25b669dee8d1cd33c643429c60ec3e6f03a9c3ae5f78851c81d03b8e8354f7d8ea0740ea1526d4ace29c77412fd6b25a9e25b12db2286feb1679db759fbd9e300ed692d7b0f98b8ed5063476346ca78def5bb4a67fe537ae3a685069e312a9c35f70fb8922b94508e6bdcb68363bb56e8f0589f21bec7a1f31dd5d3b54fab816dd14b549170de5876f703d768a4d59edd796efebf1c68ee555d7bfdab))
(br 153
(pk 9 43 0x452b54f3cb52d789b4f97c8f9b863850aadb95548a259b556d8a52aa75ec33b5c0eabe0b52bf3039728cb4350a4ccff6db5570d02dd15553ade9f08151b5d272c96cfaae01e2be0eb764c6cd6e6add5edaffd42a76b7a21409fe4ed0e52a5fb522a4755edbf0ae2d1b1fa220ed2852ab405165faf726856ed392cdd7a2b7a4e4708d671adc9681aba6ab6f58c61d94dbaab92c1dab22c9c17e0cc9acfdd67eae1157c4ebdc1fb80eb75fa4b29e78c75601e05428f5a967d0d40a0f147e8b6b590ddf0167ce20b36a3d9a12668e836ecb52d755c6a72d5f53c66815eeafbf452bf5571102a2ce20e9be356fd28c4f9e62bdefcf14251d069a289780738814ff53b755f5b9aaafda6bd02cf9e35556453fe2b83a8b7a2131abe31ac7a8533e3e46b728d44bbff42feb151b3fd0d0d51d49b3e9c1e60b11074e29a435590d272a2f7a1442cf8a28356ec540b5e6bd9f6aab74791e521de946ba4a3b2ea701d4ed4a8699a799fe812f97fe28b7eabb7ca5f4d6aa3555ae94286f4e790100f7af3dcbae52acfda4b1cdad53b95ef429c44edb3cb5529f3e384511eadd2af5af6eda79af4092c26955ec99836ab67d8a0ebb4bdbcd70994e0b1489ce2204850a59d74aaf3b28e7f96e96f16bd4f9e3e6dedb466832fd88fe1f)
(br 119
(pk 7 38 0xe90cbf7e9aa1add418144e794e917673fc4c745ee2bd9e05215fbdabae4911c16d423e4104ff36457a3af2dbf1e84cdf7ba04226a8574a0746d4e3e64b72a1aab8d45ede7999a1a9bd9e790f39e2f274a94dc36aa052fd074f)
(br 127
(pk 9 30 0x547ea9337aac4e0162a15761bca48b62a971fc4c7003769347d5877a1ec913e11f37adaa6a51d9cace99c59c9cded53032fcb2dbcf0ef1f2ce4f19befcd1d09aac3ed56badb00fb84cd422afb196649bdc4e05b2356f51ad5f1e87b4a0d90c2645ea7f59722dfaab499561103a2c276f672817aa379e3e50aa51aeb8fb2709ade8041b0ed4a07474b2ce52ab5a758a6cb2edabf41e96aad9b5a9aaaf5844d30ec0e8eabf565594ba173cfda509b7b10281355bdc5dcf2d487fa856bcda07088946aa610fec221d8af52bd6dfa541b044865336abed514a9cd4a3bd147b396d7375029536a2deb5ac86239e31961db7ed4416c4bc1342b6a632c81b7bddb03daf59c635da14b22762c79bf41bd42651c1047cddf18b07568f13a98cfa77e23556ce5b142b57deaab9794ebb368941b2ca76cf89dfe514cf7a4e2c531a146b6bd3abb57dff34178a3617d4a6ca0f33e9daacda954e89dfe8362967999a13a958adfa9c57c4d6f59c8454a8af259ff3500d3fc9fb559ed72ec5eaf83a05a6ca62f3500d72b3eacd56781ede880797caaab391f32a251c9cbf346c1d5d989ff17aac965d98b52cf93b78146f5597e28a79935dabeabb74224b09a7ec0f029b45b4594cb3b74f)
(pk 9 49 0xb7116e8fe38bde136ee7cf0a5f1adcd1454e0757d36bda766345a958a0e807111c75714251cb5144f345a9575ba162a6cf0bdefdcfc7312181fd7b6eabea79b4ceb85279417aa36117bb22da925b6317655f6d5ef9e66b2e7f82d0d5b81d6776b3efdc7298cf5ec7ab72c8fe1367cff47286a15df1258d3bcd941a17da946d1f8e15b6ab3a5a549c10b154ef52759d27aece5ca050f555fdf3cc40ba7f08b8643022f5aea6da063a278df96201a07b5c225c6583662bdc104475f343dadeae15da363a41b1c22a4d137c8625ce4989c5d957c239e0b539643a4794cc52dfb8e072702bb59f3cdcab599a14abe136cf4931c74b3c2e53cd76f588ed76ceacbcab844257bcc5574b3c235b5d4ac545c183d4c7038b9b0afb034db6fcb7acc4b219c3a5990d97dd764b3a6c5edb3d67ccd43506ed7efd8d433dc5da69b3e81c715ef15151b0982dca97d9cad68559c4ec51eaf62ae55def7fc572d5f962e3a146a7f8d683de217c36c52854ebde639eedc7a50994e8f0584d769b769fea55d697c6b4289fec62a547bdd659cb956b1e8c4bd26967840e8b0adae67a6d1efb2487cdf475e5bdda90eb7811515df62cf0ba1107557ab33f3a3a859a951681a292c3ebb0ce9353add365d6de7b794e9e01)))))))))))))))

private theorem closed1 :
    ClosedState (140 - 5) 279 (0x2040004100010000000000000000000000000000, 0x10493002410000000000000000000000000000000) :=
(br 137 closed1a closed1b)

theorem result : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal hs ha) closed0
  · exact close_prescribed hq (not_goal hs ha) closed1

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3.result
