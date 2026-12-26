import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-!
No extension of the listed partial boards avoids both progressions.

Use a search tree whose left edge assigns red and right edge assigns blue.
At a stored leaf the checker alternates forcing from red pairs and from
sixteen-term windows. It also looks ahead at three more binary choices.
A frequency table shortens common branches. Each board uses 480 bits
in the parallel checker, with a gap for shifts between boards.
Only the search uses heuristics. The proof checks both colors of every cell
it branches on and derives a clash in each remaining case.

The search, encoding and certificates here are new. The lane checker,
its soundness lemmas and the conversion of fixed cells into bit masks
are adapted from @bigdegenenergy's proof for a sibling, based in turn
on Michael Siebert's work on W(3,15).
Source https://github.com/lefttosolve2/open-math-agents/blob/447c1230348e167c34a4d588c1a9bc79c8c933a1/proofs/Green14.W_3_16.R2.H3.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.lean
-/

namespace OMA.Board238

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells below `e` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ e ≤ 119 ∧ ∀ x, x < e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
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
lemma pow_dbl (n : Nat) : 2 ^ (480 * 2 ^ (n + 1)) = 2 ^ (480 * 2 ^ n) * 2 ^ (480 * 2 ^ n) := by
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 480 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 480 n = 480 * 2 ^ n := by
  change 480 <<< n = 480 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 480) : tiles n m < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (480 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 480 * (2 ^ n * 2) = 480 * 2 ^ n + 480 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 480) (hj : j < 2 ^ n) (hx : x < 480) :
    Bit (tiles n m) (480 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 480 * j + x < 480 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 480 * 2 ^ n ≤ 480 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (480 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 480 * j + x - 480 * 2 ^ n = 480 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (480 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 480 → ¬ AtBit j m x
lemma low_lt_480 {N : Nat} (hN : N ≤ 238) : low N < 2 ^ 480 := by
  change (1 <<< N) - 1 < 2 ^ 480
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 238 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 238 < 2 ^ 480 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 238) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_480 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 238) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 242)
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
lemma run_join {N c j g d p q a b} (hN : N ≤ 238) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmb : Masked N g b)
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
lemma st15_need {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (15 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
  refine ⟨false, x, d, hd, by simpa using hx1, ?_⟩
  intro t ht
  exact Bool.eq_false_iff.mpr (hno t.val (by omega))
lemma need_left {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmr : Masked N g r)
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
lemma need_right {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmst : Masked N g st)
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
lemma force2_ok {N : Nat} (hN : N ≤ 238) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 242) (hmst : Masked N g st) (hmb : Masked N g b)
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
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let st16 := shR1 M (15 * d) M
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
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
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
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let r := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u m8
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
def step (_e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let r0 := Nat.land (s.1) M
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (480 * 2 ^ g) ∧ s.2 < 2 ^ (480 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  let r0 := Nat.land (s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left fr
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (480 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 238) < 2 ^ (480 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (480 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (480 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 238)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 238)) (480 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 238) + tiles n (Nat.shiftLeft 1 238) * 2 ^ (480 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 238)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (480 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (480 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (480 * 2 ^ n)) * 2 ^ (480 * 2 ^ n) := by
  set S := 480 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 238) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1)) < 2 ^ S :=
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 480) (hx : x < 2 ^ (480 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 238) := by
      have : 1 ≤ Nat.shiftLeft 1 238 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 238)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 480 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hle : S ≤ 480 * j + y := by omega
      have hle2 : S ≤ 480 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + y - S = 480 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + z - S = 480 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 238 < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 480 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 238), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 238, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 238 + (tiles n 1).shiftLeft 238 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 238 + (tiles n 1).shiftLeft 238 * 2 ^ S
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
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 238 →
    (Bit (Nat.sub (Nat.shiftLeft h 238) h) (480 * j + x) ↔ Bit h (480 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 238) 1 = low 238 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 480 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (480 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (480 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 480 * 2 ^ n - 480 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 238 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 238 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 238 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 238 ≤ tiles n 1 * 2 ^ 238 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 238) h =
        Nat.sub (Nat.shiftLeft h1 238) h1 + Nat.sub (Nat.shiftLeft h2 238) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 238 = Nat.shiftLeft h1 238 + Nat.shiftLeft h2 238 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 238), ← Nat.mul_assoc,
            ← shl_eq h1 238, ← shl_eq h2 238]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 238) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 480 * j + x < S := by omega
      have h0ltS : 480 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 238) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 238) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 238) h1) (480 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (480 * j) ↔ Bit h1 (480 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hleS : S ≤ 480 * j + x := by omega
      have h0leS : S ≤ 480 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 238) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 238) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 238) h2) (480 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 238) h1) (480 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 480 * j + x - S = 480 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (480 * j) ↔ Bit h2 (480 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (480 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 480 * j - S = 480 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 238) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  have hu_sub : ∀ k, Bit u k → Bit M k := fun _ hk => (bit_and.mp hk).1
  have hp_sub : ∀ k, Bit pool2 k → Bit M k := fun k hk =>
    hu_sub k (gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) hk)
  rcases bit_or.mp h with hm2 | hmu
  · exact hp_sub i (firstPerLane_sub hm2)
  · exact hu_sub i (firstPerLane_sub (bit_and.mp hmu).1)
lemma pickMask_props {N g : Nat} (hN : N ≤ 238) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (480 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 238) has2
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  have hu_lt : u < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (480 * j)
  · have hf_y : Bit full2 (480 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (480 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_480 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_480 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (480 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + y) = true from hmy, show full2.testBit (480 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (480 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + z) = true from hmz, show full2.testBit (480 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (480 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (480 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 480 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 238) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (480 * 2 ^ g)) (h2lt : s.2 < 2 ^ (480 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 480 * 2 ^ g
  have hoff : Nat.shiftLeft 480 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 480 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 480 * k := Nat.mul_le_mul_left 480 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 480 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 480 * k + x - off = 480 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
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
-- A 7-bit index handles the 124 most frequent splits.
-- Indices 124 through 127 carry another five bits.
def choices : Nat := 0xedecebeae9e8e7e6e5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d4d3d2d1d0cfcecdcbc9c6a68a8884807f7e7c7b7a7874726f6e6c5245372723211f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100282425ca20aa2accc8262f2b70c333c1bd2dbbc0c7c522312999b430c2b732bf3539b3b62cbec4ad2e3d3bba4a36867634b838bcb5a8aeaf3ab141b9b2a5823c4b613e8c9f444c3f9e9b944658684e64ab43b0a79a965662ac488da35a6ba2a96a537d42a0a440495093679c476698654d55605f92698e915189839073a1758785819d5d774f595c8b977963578f545b5e956d71

def indexOf (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 127

def splitCell (a : Nat) : Nat :=
  let i := indexOf a
  let j := if Nat.ble 124 i then Nat.add i (Nat.shiftLeft (Nat.land (Nat.shiftRight a 8) 31) 2) else i
  Nat.land (Nat.shiftRight choices (Nat.shiftLeft j 3)) 255

def nextCode (a : Nat) : Nat :=
  Nat.shiftRight a (if Nat.ble 124 (indexOf a) then 13 else 8)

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
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 480 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} :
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
      let p := splitCell code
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
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (nextCode code) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hbx
          rw [hsub] at this
          exact hfbj x hx this
    · dsimp only [leaf]
      exact ⟨by decide, 0, by decide, fr, fb⟩
def reject3 (e N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance e g M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance e (Nat.add g 1) M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance e (Nat.add g 2) M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance e (Nat.add g 3) M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 480 z.size))
    let off0 := Nat.shiftLeft 480 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 480 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 480 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 8 clashes) active3) active3
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (480 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (480 * off))) (480 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 480 * (k + off) - 480 * off = 480 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 238) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 e N g r0 r1 r2 r3 height code s = true) :
    ClosedState e N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance e g M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance e (g + 1) (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance e (g + 2) (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance e (g + 3) (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (480 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 480 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 480 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 480 (g + 2)))
  have ha0 : Bit active0 (480 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (480 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (480 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (480 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 8 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 8 clashes) (480 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 8 clashes (480 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 480 := lt_of_lt_of_le (by simpa using hx512 : x < 256) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_480 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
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


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : reject3 e 238 g 3 2 2 4 h c s = true := by decide +kernel) : ClosedState e 238 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2

/-- Bit mask of the cells of `F` with colour `v`. -/
def maskOf (v : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | q :: F => if q.2 = v then Nat.lor (Nat.shiftLeft 1 q.1) (maskOf v F) else maskOf v F

private lemma mask_fact {f : Nat → Bool} (v : Bool) : ∀ F : List (Nat × Bool),
    (∀ q ∈ F, f q.1 = q.2) → Fact 238 f v 0 (maskOf v F)
  | [], _ => by
    intro x _ h
    simp [maskOf, AtBit, Bit] at h
  | q :: F, hF => by
    have ih := mask_fact v F (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    unfold maskOf
    split
    · rename_i hv
      refine fact_or ?_ ih
      intro x _ h
      have h' : Bit (Nat.shiftLeft 1 q.1) x := by simpa [AtBit] using h
      obtain ⟨hle, hb1⟩ := bit_up.mp h'
      have hx : x - q.1 = 0 := by
        cases hd : x - q.1 with
        | zero => rfl
        | succ m =>
          have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
          simp [Nat.testBit_succ] at hb1'
      rw [show x = q.1 by omega]
      exact (hF q List.mem_cons_self).trans hv
    · exact ih

/-- A closed state excludes every avoiding board with the listed cells. -/
private theorem use {c : Nat → Bool} {R B : Nat} (F : List (Nat × Bool))
    (hcl : ClosedState 0 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 0 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        exact hr a d hd hbd (fun t => hap ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        exact hb a d hd hbd (fun t => hap t (by omega))
    · exact hns ⟨rfl, by decide, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  subst hR hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed0 : ClosedState 0 238 (0x200000000000000000000000040020004200000000000000000000000001, 0x111dd149100000000000000000000000000) :=
(br 96
(br 148
(k 9 16 0x7c332ac77044951f7167154315d3486ae3923a17724510ba3a5a168cc1cc4078f17194650b0ee315d3e8f85d478c45c572ea3d562e98aa8e898b21f84cb20a4443e0f817c8b427eac23aaa044a4ed74110a43e6a026523a76fa0cd3c19889484b3f1f07034707c0a5642c131f6702e16111542229230ddf4249519829233e8489b471c40a3b0cca5743727918b74f16ea233297d110b4267d1f031902413d74c4cc992663c5c3ba7838038c4d69e66119f4240c01ae80655199c53c5d11846a211b2c145d990064fd289c53ee4315580a38bd81cf888461a862119a80e54ab01cf888c727cbb6e223100d3e01e598e625a1355024af0385a135d7701c7709ae988b8e85b04d74740e08f2c0a6e8f1a8b2047242632844cd74132303988cbaf255f41b8887574cb18a88ba073f00ee239d1c6e22093303290dc713524592620991e310c55ddce20b4275a370a4052d0998e491e370e81ae823a5ca83809aa9b80c55357d1fa50744e16474590ed591e16474c45c2c8e8fc664e0e1181c170a41c3ab20f80f5a3571a508c810c67d64161f15c4e98a4846b656aac319f0c45d64744c0ce3c5c132305c2c5702662461dbe8e86a4f0ecb29d1d07096d)
(br 156
(k 8 14 0x52338ce8f2909034a59b33888121a88829250c41d0c4a41f2189a88d28121dcd4440cec111ac239e2682262be1493229650e89931113b26462293687e3c110c8cfa526cd8e6cb8f016324c8881a02761226d1f4a32e9432125291c76220601613528f0334a0fa381b38b94a191964d0c8482e3e6d5f0cc0bb687dcc6d12c5ca504746da3687d357f2e3c33368526203034da2c8c47404c0b3dcc09018c8b9d8176506437a51f67130473e338d69918d2846120959c67358c69474250246465a51117294a50cac924cc67d29c4050b8944f0c98ac82e31096d0634a3f560082422558263e0f80622189531e3a2e05c0622768e16e131d0d06e311d254120652338069e9531426ab651f1940d11988c518bd81aac9d3711a5c9)
(br 144
(k 9 14 0x2947434fc0743e5a0699d2809198c81af6061743377a50babf2b1e148b2211d03429111dc7694290eb6838b80324998ba490da92671e044674a2e89d1d0253c2db41c9c034243e9a048c8da3687d744fb69181f04a6812321ab60748c92198a4461dd6c7704a686b484619aee5c780d0ed28d6658eb683898660c8b924a516c2e26035d0baaa1654a5a130b426b62e951741652824065a223a4a824950301119045de94125a048ca0908d280ccc2303acaba1913293b294da0b42e5504c8c230cc35ae940bc1812d6da0f89e13030241f0681e0a6ce80e04a68ca19a784695dc08838941f198121f134d0b0ccda27c4c8c031940309130d00c9466ac04844a41d0422907093500eab1d0a43e06258d2d53f0215d1d2d1705c1081dad544d1c0f8467d2a0441c3b94918521f5d2d08c1117d55740d14954051488bb9f8652901c3a1a1f13a5c9)
(k 9 16 0x370d6067e13a50e6139f04c34af2949a1ce3c0676ba0986cc876042ee26aba51d170ecab1903694529394a069e6605c061a069a8cf9b156d73a0766c2306ce8186617cba51322e0d28b13030b86a684d17658467d02c26330d03190915455a50d43f4a86eab4b92074342ad28a70735c9030060d99035ac5c5d06e9afa5286ea74d0d0670cae837d47333864dd544c7c250139e4d01216998f170094799e583a0e176648f1d17270d6aa19ab32c99173d4715d3e8f8d6478ba594df59f136d03a0601c9c713d88e3a066a1b8464e868486e3e93a1a12e222d3d9e470fa6a3701ce8e8070364bdd287b275589d71034ab4f7b03190164e8e9384f1a93aae95b43d91c74330d3b1103e061ab2c4a030fe481a29044ce6a4d02e1f690fc441d3295d9e940d148070301eac8f018b8ce268e4c87c1d6f1481d035588d28078307d9c226b8e0940f06075320eb78b87da40701a977052730733c9a070298b4ab89663c5c4e1d88f1ece0b9b41709ab63e0fb3bb8cee2260b83e22e959c260a0443e2e0f89a38180e018b81f00c5d1cfc0d23c062e197528e3e2792ba0e8240a63db4294d25d1e0e2e0b8ed1e0127eda0e4e04d588ece0482eb211d9d5716034243b1e0603a2e00c74a414c79f4a710838fa394e6580a1a129a4786e65c78e80e3eda26160b8da090f89826910302eb61345c24290b8980cec0341424060480c3e2756026b66e0585c3f560367194b))))
(br 92
(br 144
(k 9 14 0x88a41c1fa51543e06014db26078b9560b8ecda1e02a98a41c3b014038646125284aa61485cab0b8fac8590b838521fa50b91f1485c954dfc230ed5605c3c41c0a9c983848114f046aa170f24c4625530f81bd83e2ac2e3e0ddfc4694ab17c5c20c5c2322fea608a541d879aa2e1d96f261bc7b293a4f5ba4445ec0c8f4992217559560b110ec2e29030f14c2e103e67652463f8684a888f01e299d0709023098f0a41c9c1385cee0e2880f912741ded7c0cfc2e938760687fd51b5643c5c36a793838229f0942252558693eab4fa52148e23ad926ab1dac8ab51148ba253bd50a326ab4f2ac9355ac821912cbfbda992605d56160baac443c7f1eeac34293d8f66d17138db562c8a4a6760e12238529e27a7c498ee14a4149baeac85214a7816a60e144657b7f0dc6b7bab0d1ec293dbf8a6764a06660a453ab94e1e671e19848da3324c76ae3694c52462f86e19d3d5868174f8a5646f3f81276af060aa9e53149182e1af6b60b81e660d27c2e522e88c5d32c8e9c11b2948ca1a2acb6ba3f89b561a66a61daac463faac34242c57068af4a689463c23ab8356c0f06bf87b1fc369c8f1db283b0524cfe5f9f6d0a2c33d968bac8f819a9a39941713ca6294f99ac8532923055095f025fc0932d58695623c78a6290488eabee328242cd687b592d172148eab8e1e061ec34da599654e3d964a4242a849b43bd48dc06669e1de0c1a06848b20b33532dd86539f9064ebdbf86e14ece9c9e1211d542e0647b64176d590f0713)
(br 152
(k 9 14 0x383f4a0147c0c0b9641c11a502eb616a764ae20396a8b257f5313c59488784aa606f63d814110a60a0e7601c16ac8f2680f562e245160a2553dec0c2402d4c19491530b7b0300c2e127652800ac85a98111645dec0c1709ab510d51e038249a8f17052a60bb2c251e0453c290907271ec7b91012f71e2391e537b07033f0140907b957f1f4254cec7b014f6122bc25345dcc0da987c291663b14bfb2c0a12196947cdc0909faf2e8342c090753132a7091714c71591fab042b60bb28a72b8146c2403a385b07a75314ea653ac8fc78122d9666fc71641ad69965036701a298f1b4129a4780a120b89aa6295bcb0a61481a1263a9bbd4812673709eda068494c09914d03c090d15e81054f8121aa7561627852172adb564185dea409ab5314c0d29d38c3590f8f0723c1e298b20523c7838534799ddcb207966040aba1670d161a3e0f86ac59645c3c35a7a9802c35ed3c240d03ed4918b650313)
(br 148
(br 88
(k 7 10 0x26333d80913046127e3f8259c135bcb0e62e339cd4c05148a2467d091b19c1bab83d4453730e25b57079ea5b59131f19c092991833537d2c8059b2892a17149f829172a89878181bc2a9c7ca60f0a6e20a43c0cfc1f298b21ee60dca4daa72982e530f3307)
(br 80
(k 8 13 0xf87f4a39a98022641e2e256bd4c1424530f8985b530a43e0fd294c4c0ddb8481c13c1ccc070901d4c5329c4ca7591f6701c3b53164b62606edcb6070900e03aca994e3e0384b3d6d48121fc12a23f01ccd4c6f048520e298a42c35a8902523ece06c3f6e2dd9c1c338d8a222c20a322a6070981f6b14b38583f53338530b136f7705c731f816a2a61459c7c0fa999e64298d80982a985b787e1c694811da9b9876510911ad8504e0e1487e9419e58289dcda947c4c0581c24048d9490a28d2881d9131f673704e12a51447f0fb99c6cb3f531021201c36fe04e5a98a6711f6735)
(k 9 15 0x7705369ec2435530a61f7b032940e530f6a756e6298a4298a41e146e13ca60f56025c432cf8276199298282cb0a6ddc056b2903331841f375584d94ae8524606262c8a61333bf8351b848d8fe530dc6aab156fe1e12222b46aa60910a5904beb385809ae9f41eaa0f9c4d40f8cedcce7b2e8f6670b3b030ab090b876061e388142ce0424ec031abda98f673014767b671f070060a40d9df4428d4240f2c818b22142406face1629837852054dc4530dc7cdab201485170f014761abda9848e20507d54713507cec0c1f0c1705c9905090ee0aa64c94c66062983e29130cc76062145c075eb2019cc42aad4c71028ec3b29033304f6e0f80ca44d744f8a43f4a530ec3b33037d00c09199b53c04b886609053da9853731f075b8306e661aa995a198a4dc4cce0fa12ce16c1f0a119aa98d8a2289cd4c7d2cb38369bac83c4c7c04c28dc0de947c1ab5a9968537114c3529093f07ca6e60e1ed3c1e09824130f5500ef61c52adea2039f8e226a60dc12a20781cfc339183c4ca43b03c0ef61ba6d441d9ecb4a2ce2a898f9869b3389929828ed6c52cd83b99299956cceba265847609c61855b6b5914c71297d3303bd0a60e048883e81c1e139a2e1f07e335303ee2ce205320f17088a60e124f8a66d070246c073384c0f40848b87c288488d6c280e289b467961119c55a51644c7cdc0fb88531165849a867330494c36368a6010499838e209110b4a2131fab0e23b3d968e20883ca6f67e0a61f9b33b08c267cb0f78e670b5101e2e2743d544c551d8a23f6b33035f)))
(k 9 14 0x29036521226c04d4ab8d8359115e142d4c529c614651be154c7c0d8481ac2b88f8371fcd44447dc8fd284d57245fc7f048d804abc28ae6a22058a4ca26cd4442ca142c4dc288b88b257029710b8547999291e3da680461495c4d47d4cec7f022aeee26d5c2b9dd489b574d5315c851115b064295e442c240902cbe15a3efe0957856707f99250aece2ba64246e3c5c1113622fe048e20facef81e257f0b22c92a982e1216be0dd649b328e6b24a26c5c12371f560ccda53048534d91071855332b3ab8da530342e12be3283c1a2e835c40f1340f32cd8530aaefe3f852763b81a76ca42b883b854781e9a2e1da3d56dab23e261d81a9482e131f1ecc291533b0b0b27607ce3366afe09846ce2c8dc9d6719453224f8d66dfc0d148a6e20994ccceef407c88a6c20f844660454def7c3d83e443d9a81e9b36fe04a8e0f91cb0b207d65ec5961ab3381e252c86a4f0cc954e442d7c23a986e12338ed96096d436ff320a4252a148b817131f0f8f03))))
(br 88
(br 148
(k 9 16 0x2ad4a07818f81d05c3e7415db4c30f178103cda078b828481d079b45d242987ecc530f8295653018e816070245ca51f3b9b132da05db424a6528f8ab6d1d14c3a0e29a940dec09154762e2a474164291c1d4c3b03ae2563ece1ec8e024c70c0933ab95615b3ce87b5319c2e924d84d4986576f1d0743e1708c3b1aaba984c9495848d86a04d286e148487818065307c0f030b94ddc04f59d85a88a60f85ddc05a981c038f9a8a62b90a0e3f4a6d710da0a368a72c0e82c3c5c243500e2e290fd288e12a52133a1e067e049b40f0d8e20ea6078aaa53694a3b530243fcc3dab83b571b9901eaa24825b40f049d92dbc990781302562e338b2079b456fe2e531f7305cc31d0f8520e8b8b23e760f8aea61747c02d45dc062e7605aee031d0faaa387b5b11d363896d5c7e941f8b8315508f32211705d6429014998117091d27caa170ec28d8bb92ca40bd9848589b05d447eee3285d647c4732818787e028ba2cc08b8ae599f5b29c590487858319f08caeb6028633e175932caa568b5022e123a15ae2ae0f145647db44c0a59cac596d529863f0f0a62e5d0db867b590ecf6aeb61d9b4535d052561db6ac9241d8b94c14ac96612261e164282eda158ecda52216954c2b368ec53cb0f0719403a99d93e29a50333)
(k 9 14 0x8b32655ec05dec0d927e29c1c21cf1ed6cc901c5898a604e483e2620424fec9177302199171482e075301c7d9cc9558f6d205cfec97b950270bca8180f927e2c8b68b171303e7613092af093fb245dcea46781c7e26648922e2a85c527e4f8a49f0f88e2e1f94d489e58120faca9c5347677732d2a1b45dcc923982e1485ed44f96261245c2602f96268e7e0273e21470ca2e1f0e95b3ae8ab1b45c7612298122ee65788c6d4913f861e26817c3458783e17476907d4e0f04812f58b730253e4fb685c3bae8f8771729cb130122e65938da53398ef9607d88e6cb45a3899f80ea9cba3e5347194121a8e95b385864898b8062e87c06762492207e7848bca89504c7cec40b3c16120acdf9f922ee651946ba14d1c2d9c1489806408499c0f238ac496fc91f414be89925dc5f2d4449198135f0da4d1323029369189a58582e3245cb4648ba88232907e512317068480187a9ca5651342434974287b236504948ba589741aee068482147174ef245c4c5585c1716c4dde940795c4cfeab4d01f565612974525314453c30f17452b67666d20521d230905d2425e4bd81df308bf32f848b8551192fcf24fc528acfe2e03924ae2485974eccc12c24be04a49c54bc9170242584879749276a32a1dca2123685109368a25247920e8da664e2f811879369ddcda1f026ec8494aca46521b57c2b924530f4d773313cb31))
(br 84
(br 144
(k 9 14 0x3444025b245fc3683d264c1085a5292108443cec4985276924e248158ea48221e2e0799836ac553683a2e164a4591d04aac075b52485079b4245cb47703402123682d57d3d5452124e7e108ec04878b8423b0bf5ada4e660e094ab1d8ca172d590b40ec94b43c5b4d7f7b0ec3b06a68522124c76f61e122acfe937b0f7569a05967bdb4879742cf284494eccd4c194a646120786bab4d7b01a221d89aca171221e22f60781e1a12a20e9ec7b0445c4e0e7e26825533b330301c23111e746028a4da3b230903c4a298a726461b44726d62996c0f9288a4cedec6d088da2b11926078b88f8408959b5ac1d0784a2276f6408ec7b230684a886d2aaf8da467b17c461208a1436af8380e6e2f88c268c149b41c364881dec530684b582214c3a1a2909d553c2a9183425dcff24090846490aea38ca248b94c211f0b42369174092324b58ba2393293b324921547425b405c7cdab2035ed4c29076529213dac3425344d10716fe2a82104aa8aa2923c79314c59048b2060b45c53cb26760cda433025564eac550354c06a7b2c27243c06d383a0f1727db45336ad8aa0cda43c276d4f11c523317c5f9f6dcb0713)
(k 9 15 0x92981f3b36898049ec3d4c06119f7241f0b8f6a603049d82e0b84804d59d8d54dcc1487cec1700ca43c04d6b6898566d00cf511bb878e2232146ad60e7f8603eb45d078184ec909b68cec92b0061e6a09992079f45a7153350a48e0f01e5a6a07c23e81c8e0a44c061e138aa3894818e2a62981cce3e6a6483a29672b04c13471a8ad6ddc298263eee35154552d0303e261cc275aa62987c1e07ba29811171a80c1701e1878490a0b87cb6ee3512a71850cc268e0f03293b830279221554560e90aa66ace0499c2b368da5a024acfc41aa8deda275a07c12ce4287413921f8c967e15335c70663f530987e0e1fe48130a615541d1487ca66a1643a3e049495b38428983c89c2b3aa83fc90cd4c533ca144c3c096494e090a6159cacc907d9c3f33a99ae3bb8014a43ece5603ece5613b6d683f072987f920a4acaacf0a648521f6711d4cd5ac4284c7c130b466ce19c263e175104c616705c672929b78121333e4c1bb82e0532453675d14714853243c3799c230aa7075a215c48553353b572ac389aa99562604d546a061983e39c083e173fad0cc3309a38aeac47031b422530f9ab58422385cdaf20b8d556030f2ac174a88e6606a61f3b5f00c07350da0e6749164ab1d0b8b21c4ac759c5585c3cda1256aac6aa6038c77b0f032d19c389aa98566d1a8488e0f72a1714ea93c3c0cfc0b8486aa6e65580c096d0425929bb8ab56030f134b))
(k 9 14 0x271cba198744229770127e33270db8a658cb1d0cd3c3353a5771314a5a14694cc921ef1c8377288480e3699938663d8aa4b268da1685e947b4df313f4aef06b64184d5b7b8b137f05c0e049742985c25dcb4170ee534a07174117753331dc2e330cc5207cb41f14964ad17f30742d290fbb83a290147d760d6c4c3d92f1c021b824ef4a164ee660d844110f095305c6626a2761d8760e03938da0da0f0fcc19d82e0e049ee94a65a1d89c5b1b4523b113dd2877a51d81ef6a6278a43dd2a9839981e122b799113b07c7b048bd2822198138e910fc8f646a6a2528aa3b368172913dee956c529bdb45220cee418496aa8a520cee760ed3f06da5a2e3a27c5a7f02e655b5b945de947c4e4c4aa7c3b931703af614cdaf6b63d817493de3f99741485c05149184bb8760740e120e87cee0c530f81cc7358eca96f1d7b932d0ba4679a77144f00a275514e5bb9f81f27ca42f060ca09a50d07b23092908e962ed20f84653962a9b54a3b06d1f2d7b03aa56d1482d3b17839313c9)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch15 : ClosedState 0 238 (0x200000000000000004000000040008014000000000000000000000000001, 0x55d5548000000000000000000000000000) :=
(br 146
(br 148
(k 9 17 0x56271cc88880f036f104210080d0c031903a0a0c81918056f0150cbc3788abad822054440632108041d03432b8048c83a37432b88843370543a32064600a3686218897dd8190301509c2874275b0dc32120a044321d48bb802b60c848b8ad770040b6a0602404050f908e23904a096633110215bb50387183760a904011d050740c8d8433214856d370644c15090327a2e1f06e33271846f0a1a86474374086e0a339135c24455c030071e00ca41f21d50980a13ae0a50c220ff481232c20ac723e098ac5c0da184c16443c2c191bef16f0c88fd75bce87836370e4125b6f2f16c56379bab8560b484126e788470316a2e03d20a9bb790a090ac09012d40fa41d10413320182454dc2c15139c472030e44e035b0e40a5f0a848cb0c68008182e1e9e06dbc5207dacae9cbb0045c270d8f4151c158480b4247cae9c0f09ccc011a84a3f88088a4245e38824751c420886c1d3291c294f212739422088482266560a8ad151f2d42387f4825a2e02055cb6a2d2346c278582d170ab28de29470103e9042010f2047a0f85c042c011e998811e8210b0780a791c390e40595841eb88e4211e806750e4407818061603cac473283c040ba39e81e078a51c0165036129d520b0ca063d0096a08c2a3b0848c83e37e3432c20743e292fef40fda8828391ab88824777ee144e4391ab884e2b950e406951637a8771059904e66032ec7c71184b71a38958333d0901828a81f0282a1f03a316c15a383433707)
(br 92
(br 91
(k 8 10 0x167d0c4161a088160aae6e822008350d6c0f317902206a1ad83a0300c3cc40b8b4021f1b6e188ae2388e02b600988886e03ec628e65031040263ee9024100815772882d78580b1b818af152f9e8b715018d6111c1505462b66e28d3a274e3293c1315d38e7a70dde68c3d074051537b7a902b3da73295e20af854dc3131c5c72214e57c0300814622a8ec24282b83003b21577a91c4051539d44be0280ddc7731a30a43113610b07)
(k 9 15 0x44074147078329e8056a0098c887a0e2e11c6222328842c1dc636e3e9488815149051c856c0c4451c1c9c051a84e35234167242088226205052422e3282e8e72023b89c0588e0eee2e0581614838bf1a8ee23e81ce4f614429083c1502e15019905117050a29f170a80948b7070f47244a20b5227a011714428ccc89c9324e0041c7718c88ab281831351187a2b15036562e26634598b484071b1701cc49c210d87a0e03e440e270373f0a221eacc1f1a238ac1b03614845ce40e888841e8d194653d11a72468b8c43ea40aadcf4394ea3594390b8712d310f6111a5b6127644834e8528e0e16069e00f03988097a313b828a862188625603828a80a6d4a8048c74154782b8a83c161415016141ce4d91840f1a020adb0c68e24107bd16c16ee0a07a4171073127254272548c741e290e471059920c0ada0041cbd050041e073115033703c31055dc011081a0f1b911703b988086277051527c5102c3c14e4211e8c20d01178501e0b91908466a3a0588e30858b8620b5f0466e475b052c20f0842790b080a010f0b91054f737918e81a18160d839513b858287a0f0d8757637ad8913d0b171c420bb86988160283a02460c4840b9d0086861369887818412a46c7ad603c04473d019480f0503c362e07819582a03029b85b018b8543729c9e0fdd710da4107b88c206be058be156177310713))
(br 156
(k 8 13 0xd4bc0581cc44c4347a340e17e021a161200a54169ac352ac24ac88180a0480e345746812030b110241d0501230b1070240e910b11023b31a08422094785a344f0097c1c11919f244db04a3c6d88c8858aeb1070248f378d051e4861b92a11910b23cd71a00d3c021580f4c2b01c88be4f10c44dc1c7ce42b83807618d11d1a2102c422646959068d034f062072642c8722223a83a4323403652351d843b8eba8381483484870a1d18f4674b08483b8e6177d0603070b0117)
(br 84
(k 9 14 0x3432bc8482c2570129a1c89d05f4370d472420a8196a11cca066d15130e26e4e0e1049c131398872188990e07270e41256be208260e158b87ddc210ac29030f09dba1589c39035f870e4391deb4544efa13a7c27098b8da075e1a86e21390dc336f1326415370307ae2d11990e37032707834f0e40f8f41caa4e3108c610f9384e474681a58562307c9c0393b88e4230c45637e508d3c0d7e54090e47a0e0d8e56c397505621391eb082b0f03f88351d0d424061581a5702406c2073d1500c562e0cd5c313b8d47ac21a8393f481b2705435270beee730a0d49c2f939c83e98460a9ddf477571dda613a14150957a30ae2185054412b93ad806151388c74356c83e2a12c20a97c27313b8ae120e6e11afc351589dc49d08d04e40609f04c4270ac4ee2034b00c7a00c5c7223b3015234f0cc82170e59584ac230f45c850d9c88633030d7791110062e20714156b76c1cbf2b424075e2a0480c4308824551b81a0f9103151bab60912246062e960a9885a0860e2186968b80d2d016b4545506854b5051541ff68ad45c8ddc0267c091713c0c8c211dc741d031bcaf2ad1848310bbb83e720c4842207221a04c2109d700e443c093445c049084c9d773113c26060b82472031f075f01)
(k 9 15 0x118122ba44e46cc509e54022bc72860ab7c18180d011e486720cd5c9c7c1e8048607bc8a988032da681100878751f1a04c022e1d4045411359c49c150544ed65f82406037a3a8263d01b581d07ba8080609115f070447921818035f00c2a8663833a2144e220084e22f200475bc01186146b00c44750c0e86c5c061f4884e2b1c9a626358d80d6b0307227711f4f0543e6b03a2e4881918081d611846e1d570ddd4308470205579115c1e3709b22cb3a238a0dc2442010bc6c20898de6b1b0460d014bdac844d3c85a23430117106017d004347c6b08c049a4c9acdef200802460d4303000b0b790d94215710cdc572686e873a22b6388062a03e2b069e018f5622184c560a330ac05211e8ca06419040a3752158ca2e039d6b08c0d0ff82b1505152091d0ac526f16d0d945c078ddd4651b9d50c170dc56a47c0400c053c3a652b82343370726e578521465d348ce888389d110862a020ac06136b274de01a18894e1d075bca743010d1e43500a18f21a8050e74bc010062b1e8c226d600d0c445f11cca1d15019d073177)))))
(br 96
(br 139
(br 152
(k 8 12 0x1640407848289f38a3884064a1280a06119641213e440c041280405244040c2c642501916488585eca0312004060b270e178840d119e8217744928ca4591c1085c8bb87a120bd9624040683c144625031504a278440f3c0100c03019914846448280c442c08406ee4a62a2208971b1ac3283b23488bd3518d88b9740b285bd329cb3462db2a09081e0d03364d98703d0185c590f26148cd8916188c92a385199036652f6b18ad61902e4e1c14650242f655b034912f1b0148e210b11cb20d030113)
(k 9 16 0xa84f075504f03155f08c075508c5b059288e650715770940845495dcc41951032b60b0189e41590392101a783c983b0b0c8228b21c551ded858642101c4af826622d82c470d83bb88e01512ec4a070ec2c32311a45e2741c55dccf03a8b28018def96c09b291c03548d83803b7196f9701c4b968192611e4c2101a883808f93a753792e0da081dac231102c6453918841b03010073e97130467a2113c1e1b0302c04543588c24cf39018a33a8d80f3aee08c420301088581d80908d61106c040e240040c2c657c2f8d606320048407126c9a432014f8099d0c806025a1080c5a9080c0455dcc40335846031133c231080c2c044c8442c033119510d21c1e0e83c1c29156bc1e8703eb601a6404220e1605a131dacd881b2d82f6c770e11cb2b645a8c2ebc64af5f95e122083c5907d796a46569ac346519404360e5a2c40e56868d65e36069e87a2f0103c0d1b23818a8ad99065bc03868bdac4ddc133a9ac3d2c46c44cf0599e4381c1fab30fb28083a309643bbe16407221632a2039473a02aca0e2c83c6507830bc0f3ad21781c479d911765b4708e2101c3858850dad82d640b0f199305))
(br 90
(k 8 12 0x4a2d818120301150043e03129c81f3907c062b7a04c5a7227806b609808a988051d01801b5231c8051b074f41b088186e022a348360e01462b201d380898c232838721e8aa780e390b206071316c37071501a9771523a0880a062f8ec6c410140c0d828ee4b03b71ddf0065f2508c4a3a08c1472b3760a84c722dc94263a0e426309da38263b055911c6e098ed64b71d03310363d1bc2837251d01446418c4ed64051dc94008298898d334cb20a3a2c894dc0d6c644b0c83b050780a5e360ceec611780235198140519595b110321e4382a1d23bb1840e828cd656c0c078018717ea90e8e4a8cc0f040040e1c0e8295261030f19311949e19d1806050b60aee1e8041d004dc143703a9830793)
(br 83
(k 9 16 0x198492a5e020c8568a41c240f5781d65a45e0a00a629333094740f6fc14198380848931b12979d9124d0e824b5395a4bc02794b60e0486845989d4f20f692f1b014188142434f48716c95890700b0e18829bf050f0841f24d6efc1f0286c1f028c605dc1b0ec16241e1443858323e205761f0fe83f5a0e120840ed29f189123ba271405b3e5ce51b34c86fc14bc044a97844028840777850108e3d10b56043b0eb546c950097ad802ca97844210ef544b029780c4928a84b4482809050b2246b772880b260e0763a0a1456444f42885e370b0513c1e0e0cd6444042540454078887602b234a54749502ab60ac48097929185e0d03c040d1121c460d084025f3e2561c5e620a82b2a0d2512e1a251f0bc010f068831b03c8429010725c06eab48882f9503c5f2e620a83494128025e070bde431066f4ec543c8ec6c421a1e8dc02792926462370c844871080878288f1292651073720c15157565c6c4707808fdf8950c9b90e251b4420f06344542d0ae09885e208287e4eece43592c3401a33775b1122a2901690700e3b179c92c0f039688e66042b64bdfb486988620a9a56c3718c582a0aa5831210d192534c320a82a230d20b586b28b4cc8010f2245476933107a34978e8720097878d2190dbf1263a410f2728915bb1ac1eb5b487677550776641358c87a4137810513)
(k 9 14 0x38580115195e8160540464c44b3888cbd189cee872150541c02a6e02477bb600c71598702a0611232546a050045405132f1c52a1a8cd3c01018a87c1e4c188a825150135e960a98858960292c4c38c28af375b06e02122a32097ba460024a3e091551025a8b4837110382c048c1b9280a250b03898004240191110b07a220dc940a1b8f808380a0288494251780988abb822310452c0506e4b7a0dc4d2c0531193b014458297859179a82f3701110f8b216414bcc40842584011a814265e1601f0905210442909109a8210b0551c3b08ccd066e020f2702238844710c383987032011304da4343500978d8108586a370e0377e6a5e0242c1300424ee36059086988462c8245e2c8248c042f08d642317849a8469508d3e4135069c88831151c4732a088041100ec91c04e8a79a8121313c227a04cb26e1e84809991e008d8093d008842c341c1b80f3aee0d8026ea21a4c46e110540431088dc1c10ca8043911910b026160886c02388e402430a0081a0131591925022212140777011503602473901c1a123e0620e251501602961196a231505496234f9501d929881e74311b41e4c252646d4f070b330649d19891b3010b0d00b010d0021693071f035f))))
(br 121
(br 139
(k 9 14 0x701d7c03904140086af8c46da68093d16c12830620902052084b489a04a080a5858030d2580d311042a05eda5b080a2b896ec6f5b0943d8b37858d6029583c18c88b970d642358040c561a4b8024583d8434c401003523486199010bdb4b890326fdf2d82fa30b014421ae9e5c1cb11282098b48681b4d4581a310b01d10f31662b7a74323c864798b15c4adeb637952548dcb81e0db7828382a1e8faa3414b2642a0a1706344d2198106504211583a812084868d63c8159eb484c58d61519050553e050852cd935854b40585dc20c380c04e2115b286c8e17020d832b60be642d042b90934870b014b017ae02c660c194481682c20b26068822b358285621268566b0d2042b694b4f0f49a1348332269585c98524481cac03310522bd311cca0607189e85a15868c26242068560a1632014190307036169a0c81cae0692c62290b210151)
(br 90
(k 7 11 0x2513c0301077700216128caf80a039300263ae0586a0520bb82503bb866169e02c0e5ab040ddc7727c2cc404350741d3d050146607262089e852c858940503196103603054941b0149406014956c07a783bbd481b2d828a9bb2d81c996e0d80c0525bb2d8c93e070540c694f9a80e251ced50183aaa4ccc2bc28b60199064021980c76b63a41050b83)
(k 9 14 0x8299041352f017121a06cf8d80b01274c2320e34435510b2246c058080d6119073101c458786e24189e8620b03b68c929062b9f4018a8b64e0e312585872150c4d40e8560c620a4b191b40b419303715be8965e0d02a16058dddc155107692bcee3b9f01c12412580b1bc18c80199770da410b9312d44140722c6c8b2783484211b8c92c0802190340d076908b00a389e64190e4061e7c054052c79039980b1901732d24582c04340c45908334f0706c1a324a0381941082320e6a3b8820110849164e8c8040c3402c041cccc57e8c51258345512e6e2a0d891542a2a9022a0d7705544190661707760e0b62444cb816194481e0d03bb96e88690e96b080ccb9c83544c40a8c906318b0462a9603864318b042076b054c404b4893c80aa7d383998420b046d6694f1ac96318b2752e69188c868180b00e2c840a8356c0d054cd3c1c0396ddc1c80d3d45e419ad9ac0d1890297171200c5423204552c189092e061a324a0383bad1052c6216055840f0ac18c869008c42c1f1202d04611993004324980664624c802621e358c4327aa20f4743922c025e1e0c62c321b7e24c741949a25043c9ca24070315bb24c258c80eee936101d262d81c6407025042e0c0b01c4b0b1901c16370151810565)))
(br 131
(br 104
(k 8 12 0x2caa0093a0b019281c09af15012804576e749500c4de93e6206806aa2082704cf5184175d7164120481b08599e0561faeea20b3c2d162081e4a20844ac0b0361895f002122b02c0c0300c1202088291856094dc0456a24042403824041bc7a7818aa8889072c846223782405591aad20513ab8d5691386e0a0e7a0483a0e83c54570f41f56fc0ab28441e1a4542444b48dc748c040a81f0a08938c23b7e0dc75c40f118e269055915ca2088d21e4161892b0deb20e8241d0583b460e8022acadec21bc3d61a7194c2a337070393)
(k 9 14 0x1189c2d64442083e8f261186e4e188164eb2221b964041c062561e22164ac4137070224a011384f112b0b8901c22039e88b116782c9d0701116220b11d3a0e56120481c038a80e62160164622410d2372b0dc566a0080c0300c1ca86e0e8dd848c1e4c0a84ada3b944f41c07c542cb22201e4c461d9e8511501e4c76020a82907932b09811e44e944c63c0ac744e1584a08910303424442c1e80c2201771dcb2095100c18849583a224c9043e8f37930dc1125104113727044ac17d9b4f4850f808243b36a441fa7030b075fa32240680ed606257701544111e81d11102ee0e0901246128632bab1202004ee00a89187a1a008a2777908c44943109402ee08a883818a93a1280c2c5b22406f400c4582160184a070189313b082110381d070b830235e2377044110731270441887c541483b48d25d8891808d21101c741188ac8160083849581686e460e824a8b446224e08c87118588a24551a4442da708cdc1c0e4d941280c7706094ec4e62128020e1281497030f4072a4a889d87a0300e593d04a780413ac8243b03115f17c0957c4402094470584c42c104ac6e311d07a41050b1a4591e8dc142c89f7d843d008d256158f46e0b060e1188e3d2716c743d1588c24311849d64441eac82a239482b060e00664523291c44473d6103936f))
(br 91
(br 156
(k 8 13 0x16070880a158047c540582a0e3f261ac226794616021e80c02321a0bc0ed211c42733e10464c4d4011c80e6a0d1f5f0324080828213c864140618814f49f1881607258287c06022a002190bdb0f9c80b0382803071f936515c41056160ad22b8d20e15c2c0b2b838fc98970307cad3c07135139e572045767cb8b30db48285888cf07e0c1c3c83ab946cf0222b694bc195c31158f8d29616020c2062b31002223d070f4022b0ca7a016100c020e16322e078062e1a45c732e10822193d0c2320617c47a20f02c0c0434196782a1702cae0a8bd864f9c0df3c04a306f520e61190172621c2c6e0211d7db05004690641430858080a3080d78a8460c828ba5869931c80b03866a40b0dc65840fcf0324c21171f41a071503c191139011f8d)
(br 151
(k 9 14 0x5cde02804fa2fbb02e5f0d12f1c050097858320097c68010f816fcde1e86c022e008ca1b8f63466f4015f05c0b260e2584262028be4b01890621f0297e06ca01efc5e4c35816232e0f5ad266f3145c14cf3791244ce8389621448580893088043c012f112020dc164c1e376f5c2f8d83e8e11a22310d3d0172e01c66340c1f0b9581886ce831b71d8be3107190581b2f23444310bc582fd70385c480e887249808144f85c96021b91a023d05af11a0a2dc0b1a021e02ddc0b46a7d765a568b4723efa084320b044de1d0e47a425a0249856469b84f011590d49bc01018ac42163e49864936f06eee930dc66a43d0087c0101b2858283c18653d11a0640816198d3d0d00c24c326f02563e0f9940fb48e4ac23994640c42f387603653d204936f0320e3d3cb2889110ca4e34dc140bc18c5264f85ebc49b485c8cbd49be86e1beb9e4691b82e8d01d94660c14175e8c4341d05844893c8467a2e2b8aa370b0c82f37898d4b11a210385831b71d8c8ad07931f0161)
(k 9 14 0x396525c5d1a038731b7a06af81a2308c11353b036113539c122c0d1c88804ed0146a221c97c04c4118146a220dc8c2e02961a82e0a39830b06a221b0024639650e439018d072422b12c4b5f011789234961a8340ebe0ec4715af9a80581d7cd4e74435194011705014e60c029951a72258b86a033b0e42b239aafb08c82e1f002de1d9c4d62e8d0ca01d185a340580b08c902650822dd9a248e35326e0a0581c204143b1f0b188361d0c4bd025f07a301c22de6b264680c3286f1a320a01815dc34e0907b64ea24326dc18c41f16c62076b776500c310b07c1f03b5bbb798207912078cdeedc69c8320cb5816439ac6414af55097211540764230695232b090ade0ed6ee0061aee622e02219073503227b3c041c46aa08c8907410043c071f3900c6f00cc5a41e884073a05c68888d1b1e80c64108580632892273c04357c0d42c0e310f86e6905811540e0398af95a872a8b80f208287e3407ec060a0080c5c0587cd5f4030142c2087416348c692f8d21f0b83e0bb60f8022e0510e633a02a24646f18c6b08d2350b8d20b060e2fd234460ba34de3783e1d8d61076b932d)))
(br 81
(br 156
(k 8 12 0xbc59179180a498f83eee2a2fd122083d6a72039502317888720ed2250e4c4d4951a80c0101894540c8789447159e45b8c8780c1ce47d7c9500c144b1041e0305230940a008c44a1f08432790382df82f0bcc40467809280e0b124880a038ddf818a803b1188952a088647c4f0940e32114a8524389454f20f0501c07838c9620712888fdf9cb281f95254590182c984492a580f1d1959e060a464a802251f04402008782856178c4044a2a61416240701dd59e61031533ccf0a8be4b2a0c2076787b4a3c2a0a066146787ac82b6a97c3c060e8f1f398d)
(br 151
(k 9 15 0xe19448620ca24962c011887cac0b2143a03190040783db0142700814440e3080a0e07260440e4b044423b310b03e250280b061d98c28c80111004560f2604e3fa2ef020e41c07031032a626881c01032500e563ebf460882108b0858f29d084220718858110b0020f050793d71e42217843020eee2b88413b08c8290b0149c440fc986200c99dda41d6c311287c950223b0b0c5063277050fdf8071900b2a62039e60eece41125ce44a12831d1950106c621a41c4a8398808424a6d92b02bb05850449c348c4044a5f121183c4a16e55845e8c455932d0c5272a03cc84ab4be8aa0e377e4e817d8385831b7038c8624b891f4c24a83c9dd81b289500b084a4a81c1801b4ad8c2023080f060180d4bb906c10f421074f0972a10b482157835b01c610381808580701c05a4622380e020615cf4691580c1c164c1f1283e620280ada16094a30b831d01f02b69a606c2b632de3098aaf830851f3a07444088875c3a02074851e3095c3a22e2278451e72075840c2c30de8b60e96c0d2cbe0430a4a2583a5b830528cb66103af0e4061c80ea4b66107191a3164a9a2025f18838960092f14951d4057f5c108ac06138ac069f2a050bd2a310745e9602c312028839501c7c2b81e141e0b7e02b883e80b0c481e1bd6c1c5aca87c99056103938d)
(k 8 13 0x2043a0a0307401038d6091b12772f4328524101c6c19dc140447c94c49c6ee0b6c051887c310162219208fe092a2ac18c6ed94310187c1677364da32de608b20f0c2337bb71a720781c460787c0c22444b23c83a09b22b01878075b8274136b08c8f9c84687832890701c2709c074632894692e893a3b858da59038c91b12c262be01cc439139547c05015c4460f93c08550301c7c87078c20e62be116610f2082871051c88220d9939c255031f8d1020a316d93)))
(k 9 15 0x7daa2f108364e0371b12565f82207771ca241b22444bc041ddbc5680894569a8d15a022705d1a57123606c0ebe8d16c72de7a4997c691889604190f42d2606495c4291ebb8e5bc230d8942901170df260b4f44ae2390062634847f20164a221c9ae891c859580e0eb54d58922522162d8b6ee39196241c44040e4b76e320b02d340e0642b51bf8d1944e2682c045712360e865910b04e4a360da4eb68519184011885a341cf74431468398d0b90862170d31e4a834e40dd3c4c6958110382915c28e635a4854681cc404238895a3b9780884943c834e8395f191942f120856c21008384210a2404c5dc084942f2b00988be0ea2f22440e1620e549632db08432079323c00c8858910b1924c1619075f034960f44bd26901c660c8349836740725af5a20581e0c071a44a16a32e0622289d1258a20b12e265c05940d89434b50d8f877972d06c420442c07f44594b51bb114808b80b1b03a9d49c584a0f002c23a164206c74641083a3316a78901e1636c625f8b1903e4c0dd4a8c784a1b1e8ca8f212a4c2750f078d03)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch38 : ClosedState 0 238 (0x200000000000000004000000040008004000000000000000000000000001, 0x55d5558000000000000000000000000000) :=
(br 100
(br 125
(br 131
(k 6 10 0x12a01045b49a0188cc20e80c4686428237204874090f072540e9b808122246be4a989d8764d045b49c0f0c51a564790c5d316d01e28959881286ee2c80692159b474230f3b93)
(k 9 15 0x391906c119d81e01469c888722ebe028ec590ac6c022e960d432be0b8221e766212c5c4b8b02e421185e2dac118ecbc4f2a922585ca5af89500a5919789a35b686a6b3108c0f0700af9c862250888c0f073b0394d1daf8c46b0889a1607804252c5d0c1baa83d722e807049ec64da624e0452a358140286ba2e4240f433111a0e3491b0e46ca87bb57ce40083c0300a6a181900aaaf8922a9dc3c32622e1888f0f8d248063517b1a310f36bd8da0880c3d0c024921e620c4221e86ee06256127b0071d6d436b0dc01807326ec200cdc22468c43dec664cb40042e7c11b927c146b008682b1a8680b110091978be06a3db6ca8e822469ee543c1583cc7b41a2f91ac7b95086af6d15888ba3104a34f63372068095f1ad0c098d3d8881a9f01233909a861a4239e088042d2c0c8792419098d0110b248461297ba0c81696311ad241143770169a492344d158891a3201095f170c461bd82c571a0ac6a6243770c51ad606e628d591185f47e68f6910498a343c664d441c5761409b90243c0724849715cac80e49234221e13263486c1112a341588ccdc80e8d0d86a95968ba51b91112879c8228d025b93b0242257320ae34d2114f172221a0141c49a5c684b3b250d2122584a7772221e5e026341104c085e2e4b256362e4ec3217958882664090ba9a5a0ae4c1b0b5257d553c0511b0247a34ad44219dc98598881e74b30d8942d692c45ab302155d6357c8d1642caa094b0f1773))
(br 104
(k 9 15 0x17462af1246605525ee4c490022a42d600abc4909ccc270dcbdcc3919d7ae80d030a82ee601c0ccc07495f0161b9275c138d82d84541502cbc0b17d545c370849217825234137d706e820d88b093b984617514b75094511cd7c5c054dc164c398065a0937094441bca844112f4de4f84730227357ae944735f2d044616bb985ba91801bdc9849199cd740ba49cd7dd554016eae64f458a84f088a84620afb9978921642c125573128b824b08a81605bd98abd6173934b0f04e421381816a88aa962e13c3c0c105852c9c170381b171384eb21643c0d857c5397a2d13acb0c9b980f2508c0e2a2bc415f2d1cc2aaa72039325eb980a59018ab09464c24d048c5f498254107730964a49828a939b86e2706e2a1d0109c2508c0e9315370781bd818a4c1c40b0888d822020548c1a0f1445f49ad838721cd049c0124c145584dc2464279681ee6068d23a6603466b2198152a6e5b8aa0e362f8c4b45407875ec2f96b3c0b57bda892a0506804541687905cce4bd1d4961602c44953713c6c54952f92a460d8aa481a0143c0337bd08c5f11a58586e1bafaab99784b0b0aa022a0f64f4b0b01cbeaae6258015f5549170549d2b82d240f4782ccc0b4b01e0724828cf0c6b1540d8046e2a730b4b1cc2a32c21685c370513ccd309b8c85ad6a32601d04f62553c192580f2a362a088ba3a838b2224aa78d837d50366e0e12cd26e5e82e6109746208c0eeabe9333272b)
(br 139
(br 152
(k 9 12 0x10021600bca4802120af3c2b310062b4f088560216a200c56250d16414921245e1621c0b232b09011502366048284a921ed3c1e1e6ce04b13e83cf77236064244f55010940259678443aac8da0b980d2790484058489e12cc8d8f68b2442d0534731ce1c0681924c43c3c8780c0782926921606564694f2ec620b911b2b1302682091cc358d81282274e09dcc0a23b660212221280c0512a49322e46e1c22e6249cc739924e1c4931130f06c0208814024b8040500965846dcc051a4a7731f65c0a360a94404245989e2cb9cb8142c4b955cc6c0553c2c05240282c6c439455c3c0509132b07d80bc042cf2920900c86008480292a22489227590860a363d92849b10924d0b2f011510c124900649b102486d32e2482414252cbd8752f0482aaa02219241282e614484790580b2a9e5ce6469310f1365)
(k 9 14 0x865f084108aa4988654310c92beea08242262897c62127b190babe2b899ec3497c6c82082d2baca869a1689a26b98ac0990924390a84caddd5c8609c6c5a085540415002465a1245805240a8c934152b22c3201551306400958ecabb6119545627825340f209de8b9875732a8060139a6855733b435f1ac550f04ca27b19002920c9244cac493b31970ec8f7b1041e2607a484d2d1ac021339aaa181e4902426e103cb40f158192b1324bbab8d673024663c4d43511340792424ac024ec3c9a2b144640495937155c4d03c4c0f092489a24824af163c03c24ec0f1682d350e4c140ac0524268589a5a860c8869a2b1303f6b515844021763c646b0248622010251e0719775102a0188544641509959882345806221e00206860900c4d340084835c89e4844c64132b5f0d))
(br 83
(k 9 17 0x149198bc722702c6e0f130aa6d391387537178e44e3b73001750308cec4e92138953980422467666079b44f5c098e44eda088c8ec1bc88320f269c89c33399dde8063726c7bd834a686eda55391b45b00aa8984608c2efced0c01018ec209280c76208232581277300c4e01dc84902c04144a0dcd201051e44e4b02bb23150169e8b398060a9e4812093928c8812500c4ae6059380a2ada2696028326d031b40096bb9c87b6d271546d271ac962a36e28ba02d3d161e01c1e8b2d1903d0ddc4c0281f2b7eb90021249004cc15004cdec088282a02860e7662129cc25858084919ba8331e4b0317200918581c7309616461883818a8b96d0348cb903802477e722593c8125b9805736d03603cd244c412e4494624237191351016761680631550ec96161e24806961b82b68038f0455c570b4d0bd0982ab8268d8280c171e015b4098241464c54403c1937070dc4e077a1340e3c0b026db769600c3c0513b684e013b0060e3262f613404e60d8980b0f06c169ad2078051b0882db4dc371240236054041e6d0701e424931554393)
(k 8 13 0x25161d81313b08c9b81e092492227eb8989219841237324aeba86d15998e607c9a49d84fa089825342c9d06a56320ecea9224a0858730c89819905a5cc32561e1cc3c560bd05d4398480492760b584350900812024ace672349cc9c2682326e0e1583201cac9ca2153709c972089cd4352b0910213c346a565e3693e6a4e921b8ac0f03835a43913aeb989a268d231199709ad6248d2e6aa398c232561a1b82d3e970ace66b26a09a898d922370ccac1cd646407b986a2337392d0cc230ac35732f750bae69a199d8581b730bcb31c81a6e4673350d48b19010e4360105e9e16879a87666561219866da104ccd44f0489e410b2b0d841353727111cc0885998e67200b350f0166a82e65e1b9389a1936836d6331325)))))
(br 88
(br 148
(br 109
(k 9 15 0x4701c14072a8150501c7db50c21268ba4b4e85849471240e67860de741f471b4766686be3592c072b3693419838f49a0dc146619924334d5d09ad2372acedfeb8376d26a7431038ca88038c9b8327a4d7b6511c491b8285624b6934cc1783c0e1ba4828560dd240eda3b33c303ca70e89d49376d0d6da3b17554962671e2d1d0dbc133d87c7b05170152f06e2a92960de8caa4b0f0b4e6275440fb983e2b4639a59b8d6a303999585e156dd241d16d3c2adece83a17ae2cadc330b814d33aa21245f6ecd7b4d0dc079be68150f0398986b72d8c5ecb74e86f9a026756e9aa2331a2488ea707d3d34a723b683e4708f9a290b0f11a1e5a96a2d09878bd340701dec66dbd21688d0f4b03c924b6d372a4048e8129e462389e375d274b74f8d0f0dc1c64fc049245527a18786e7b190468600aba87c23d8cb691a19065b5442f014961e191ec0a2325b69f80e0e81247293b1640e496d3363)
(k 9 16 0x3880a2a920f9c5cc0faf8b6de6333066c6f616e142136ac9942ca488e7ade19b1a181f21318e6635503c7a321cc423d7b219d8ac029e98c561161b1f73134323b0515c3846b2814f55c168143e422b0a31ac61e28be87a4d03c76162a9341f1a92122e3e8660e490e63307259356c723e9242411a566e2a0a83e26c6c384803a39042b8d1f730140e2cd363416923298ce35f03e571a660a85d038fb988d233e8480e8d330ba0e0b13635276f5c4087c8401e34dc547d0aa1c241f7307d1a3687b7e0e6602896399d8581d1a93861347c0e134423d5b135644909170cd8c0e6155496049640e322c95c929b1af60e5b405469183d17134ba361f136355c052e89a4b0b0249b1a9228cd66a1be8c211e847f16f6b6d0dc7a320e7e4e21cd46d208295c055d1bc6f3307aca0c9f86ede0a3a1c51c823797ccc6d0a43c711c4a524fc38a48de5f33310f46559086ca3f0f0fde2013334722920a162e92435204168c2482b280514ae9f8d87b1e90e041907a08812085a48ae12d043c2685a49f82b83aba9a3613564ae7a04a084d0b0f05616920a2e260d50c41268b9166f0fc269a0298d0c740905612260142e96029a8ba172cc14ad24090144c17494d1246a051359405171cd8d0c2c8b04c2c3520481052b49081051f98cd50c6c5502c0b371c5245543a30926ad611cfddc1c02cac9a9206c925624828a8127b1341e2b0503c56c6e6014c61e18cdc165602a6a882707a5872494d3f8d2f))
(br 156
(k 8 14 0xf1ccac324897c15a5b48922343c9ac62b4f17dcc31c68360dc6a68f464240c83819078d0ba3263468326346dc8193f46839c91a27b19ac16a78dc091b9ec3d1b9fb299a5d630246e16a7c68c80b2e9fa35cc8c4d3b80d0fafb58bee63c87d3a3187d1d1a11a8e1e120698cca8d7b1917030d4b93ca185f350900e86d60280d1a3911a03bd00ee57e548d1741631818c40ac069abf1a2f900c0b8d230d41c25858965f79174f00c630b97c2c0e2fc6b9978772f9892c20968cc5f3520405174b6902e3f7713a5abe4b4f0390d210da1e210fc2e9a3a3c8849a361b83c05194345c313f0300a0b9c964238b8fc0c3c41238dcf41c641fae8146b2589a2b05177313)
(br 144
(k 8 12 0x4c694aa2f1c2f0fc9c2e134bc513d2a8b026da2b0fd568d7c071240f2a765182603cab6817491984cac331244c028985dec0309a19dae85f130a82e15198de1713691bc2ed61544c130b02603999d8261e1998cada4248bc5e88d6039bcc60601454bc07968b86a1d8d56ca301b3a5d5b6b4589a184927092aa261384c12d249c491317eec585e4e898492701c4cd5acfddc039380e060380e4e018764681838a9b84e439d85a06af8ec5c24157b01c3b818b86d5d06ebaee07273f02d771d9ed942e0781c01e1a742115a086af801868dababe208f4239b8061e3d07773f1319)
(k 9 13 0xd87c33030b8d60e0d26b0d0b5557363171cc0d6b1bddc0c6b092199e80dac3d6977079d00395a339534733b1666d09d19dc954d254e6773204e8ca33b370b026da398e65e45a54e6061355124c61185c0c73134d0cc0395399dae89a6b046028ad786e4e3239806d605dcd34550bcac3f0ea68580601c0dcc0700ee6150337046c60d090122e1185c0e067e32be0b89c4d00c5e0f939ecadcc7e09af649198fc0c951f97d78230325524273300c563440d54108191b984d733f5f5d8d03f35c7f1a16348bee7722a11a16468c8a832953f0541a0ce99ed1ae646028950b4900cfa230c8825c8d87c8d035d7308c03490c83eee388e201b9af892410cbbae9f9387e2f8d67e17c0dcd74950ea216900e5454272348c5d085a406bee6165e21886d2139f8034309cd67e209645c8d9240a1f03735d12486150924e7e1081256d22c90e6f158491a06e61601806e62340cfc1d81bd82b1e8a9cc273180c363d3f09191705b1716d0da4158b87e028bb588236934b2361f85c0dcd741267d7c0a51c06927e268568209d7c2f8601e2b415f1345f6c01868bc1e374369344090140e1c47369b812028195b9858ca3f17c5d3f1b17c2e9edb4233d869f8180480f344d5bc301e8e73149acfc3b7b1719134b))))
(br 94
(br 104
(k 8 12 0xd6358a8bc4e398acaa15802aaea0248e06d6be1d4730e40686755f550042f0821f7327c50753abe56ba05ebe1d5cc0901230f2bc3987a022fb61cc7c0f1b8e4bc9d1cdd40d7cad4463178630323002121384e920129c6e07320f8cc54b709e0f3121435505a1e1f006662fd0cc9217866066f320e8dce200ac86e062a56168cc011c8bc068e19924630f8a4023f17865991487c0d84adae4c4702985473d17dcc9e1e87b26f624c6c1e24c634e7a122085f1c8b2e6388e4fd04499487424dc24d842a6e7a4e0b2f605584f68e7a00951230aed847093d85218aa8ad864c39baaf878630f148342f87928a25f498a8b6991263e2aaa04e151f592b370319)
(br 96
(k 9 15 0x1a8037503c06deaa0cc4c6f318340dac3504a9f6f3303d8c010d3b1466e1d06c5e0d81ba8d40de8cf401553b13c2d0f88875550f80878de018d476361d003754f1d404221e0b8c275633787613a30ea6f83358470d1f1c088e962254713c021280c396376888783b4707b7cebb8731184db419b48072a00cdcde757306eee75015512a8e098ccf40040ccc0f73553b5d00613008dc0f1a88bb8179b9081e009a898990881b6d192a731a52a739911d466e1233ac64aa468c44ec2c352a800aaafd192a1e889d8262568d54333b5d02e424f0bc2117010422e264044d1c04c05543c009bc4cd4353186619b582b06b65c857c7059e888151a814c60a978493e153d2641585238ba1eaa0276ee621a8e6771cc350780af8986b01e6e6b730ee1e0226ca03c8c233b8d4bcfc3987c735f13c221f771cc8c3c5d44210d8e62d631cc92189089e9947002476b1f0741ec6aa13ca3010b58c3c330dc7c6300878f68eaa2a8c6079181ba71bd1d568c3f3798dadb40c08cab46024fddc3c2903ce6de049f8e6c66a5e0126a01690d4c40ade9320f09051cc060f5f0aa02398120266054b20937056508e0634986a32383cdc1483350f43a590d4023d0911c0ccdbc0b11c360109054f45c388251c716d0aa06090f398e20901874090f33633b93)
(br 92
(k 9 14 0x17a723088e013685af9f82a7315ddc0502a6f7a1babb28095dec4e6727e27473411f92af89856af0240a014563a7e0ac247ddc010d83a723dac80c1b00d3dddd41e8983d15abf1c241e8987a12eeae048721591c240b04d1c0cfc00818ac3473158faf8b8c61b5947e2a318122d0566a3d16cddc4fc9c1b008a49e00474513595954245c28b292e2e389f817610dcfd6c4c0e25a293f150b42a08e7e4a630540d3c51348522a318e848b85396b485430856a21a2e07a9c8e710e8362a7e26ee0945611c94c6034f11c2b318e848b8821d0a86e1d09024091c504dc091d369f9383527238413500d18a3370d42c090fc306c09018ac34090d9042b0f35610163d018ac346aa27889c0103009a306d869c3bee85fb8820f53882e20d86e82b6208342435868040f34fc4d7c028a80a09cd57c0f17133b3107b65051c4690298c3eb2e600436e60d804ca0a11c46735f3507d8c242c86c2409371cc410e876e615370743b1f095f02d0ac09b8241d8f8140f9bde8c5840907d64375b1648262f6ca0e4441f09630b6395d12b066dabef414fc9c0502a567e048fd8ca9194c63f0b5b1947e1b8fd8ef447078766e510467e1fb185af86e1680a1dca8ab281ec66206046dc02408ac475f3f0e68e1b0fd8c069e0047b9a20804593d99088c662f62087c7ea30ad8ca905ad84e0086c8e2a550f43e633b15f881f044560b065120cfd5ca703d1c0315a88561f0098c2d7c6331091793)
(k 9 16 0x27368e2390ac245e119540f0c3536ad80ec1aa83a6a07c84331d2b36ab846005bcc30a9baa8991d109a8411987c7442561992406dabe18c562a8ac5e0c05485546ab6092562eaeee00a1f153998f0c173dab895e31941f173190aa36f0908492093283e2e6f57830d4920fb98061f3083f8600f8c1f3484c199af9d82e5b628ec510d42a7e1a8ac4c0240466ca6f3b04c023b158bbb837088124236cc892332894c08054a9d9b44909ccca256ca16855bc2f2613954151c89d945f630046a6d6f0ac950540554a21592a0980aa8262b066d295555d0ac6aa2be18c42aa124b42a335d83b06512b0bcd43300d25b64e8c02a51930095948092b178e83182a02aa28854ac5c068a856a25e420848e9e4c83c046f004fcd45626ee17506b60bc0692019997654832e44ec231975ec4443a485471194c72ac583933b0b31))))
(br 148
(br 115
(k 9 13 0xa82ea20286a22920552c00898e60089c8818d19a80a561282028813b351ed4495008120a2a384d435319d803c313a5b9888763789c6a2b18c35293b5912c56158834602e39d848633512c6257229212d2403248040a2a378824e3502b982e262fa884b1715c012cadb7bda6858630b92202848d922091100237090305cc6318480a1731c88580b0a760e826490298c2c7b2089104c09bc7e0a3631922630b0467302d198c2444d42a9d81118c0c24318d8c623238a018deaa0b822c722ba2041406633105caa63026ca1731e3842130b98e442c3c0b8e87e17030140600b28e605170b4d4300263118795411124e63f8b28dbcac0883c240d844021ef62c80c120a812e63f47054e63f2b6f21a581539925bc272480c55017b12a0601434d08ed63da58122380c02f6434d5b8d)
(br 109
(br 104
(k 7 11 0x10e8c42b084e154900143313787aa8661b37958de434b092de03c93be0aaabd83a24c581f3a869a0def6b2048591d0abd878152315b081e34855643187c3c750c6423b592c669b8f6de0dd54152361184b2863213c3af6048750c7b11c7a9943594d5b)
(k 9 14 0xa1f199244a98b2892050247c5c19ac85929496f264da124c4cd8c3f00a76de63092aa7712ade633b8304249550ab062a80a68731f3189208554743e6676be1bf84c63b958335d03c1292aa0285d650a5bccc4a99b19d989067b0aa9211d25bd7c01127a449551712421e93f0927ec6978e06cde2155368221ec44deda960a43e424a8145f3308d8c440cc7433298536b79d82e3f066011d3d81d7b596f4d5b07e2ad78c6761600f5502426770609a38120216be04c13163dd48123f1bdec2d2c1f18dec2609310fa289ed643f0f0fcc66fc3bd2ec3f5d4b0b42a1dc3974153785c51630f31b711c05319b946166f0dc051315476fb0600a013785919f80b172a425d78ec2d943f63165bdec119b8150fb28edec6b1d8267a8e19454521f01615b19154320c95774b602a6eda1b96466dc049983c0fae8c41d9561401198485e38b215134d64b11a78aa3eb6be0f82457ae83fa45d03a52163212db45d19b71841b874648d6cfc09964920f4b0367b5bae82cb69a23814ec8b2791caf358ed841680ac836470f878c82d078faa8b80136d38323a132da55a70a51c331e91c75743b0e85d550c4295d3b476111c0111c7a0a32b2429b43304c025915164a51d242c8c83b47c5064590ecc9540c9571d1d740cb6802aa2a8120a76621ede2a8bac2028a564092dc9e148e82f5eb22c8741d3f5d13c3a4632014b46602c748c0e828d65a5c8a48d6414aca4b68ba3684441d68c2a2521616944c46f03ecba310772a98c18edb878368e8a5649204af4ad550f0126d23948236d1d333b6343))
(k 9 15 0x2495457925dcac490430210809220a56961252d34730f81ee1d68d3061eab92c1473633b0b0a222268f422b604414990880822c60e9585822028d881110104416570e1598c3c2047622c6fa321d8441911cec31a3805656c3d064042c8cb18580a7301534028d9660232029dc38188f9082228d236616c61e862582a4319086b29a318b20f1900a0f24c0a68c6aa0298ce6976f1a2485bf88887c371e87e9a08fc4456c3531190ae91124de631fbb87e966a1988252212b1ec7b3d074a3b30f5ed6c3f3dc88c85b7d0cb067b5905c0a929a5680a46105257cec2c19aa8ae494b0fa6e5907af6c208cf6dc6416ded64929b1a4e1bcf491490826a0505a27411e8245c02b68246c459bd6412c1e360a316d07e0a17039913f5d4d1d190663505415644707a8e048090e820ec247a0a20934b5645c2d0d45bd20541e5a07a38c862050a8d62f224897c050b9d848d8660c8280f3111ccc3701e36320ade2087a1dc88d66f1905171d430492194b29bc353110c320f37828278110c921e9255c9a0a29c929a022e0968243650cdbc2d118da29393f082663531032ca0c9f8574d6f050148201171d134249983b4935310493b26d989a351588c7448d989a2b3f0f06492820a12415a4879f8320f408ee812b31506433b0512441874b17090b13)))
(br 142
(k 9 14 0xbbd8c7488f1115b06c7a162e1221c145925094028584c080b9f1280d7c2c80c130e4fa1ca45c4c088298c020847a635b089cc2c013191c3d0158c2c643798c442e39ae8ca39b18e62e165e1490f6e2327c01152e8e648888580d8583e44b2053b70e154719170304a091900a1216148048cc38289402c32120a2581650092e809ce647300c12330e438125b1080c64790129171310ec611b989f2e8d8e619250ba36256f06c820d032739706805644b06848b8982202e0226ee3983af2555d02ee63188859781e4a836145d21c1a05cab1e283a004cc345d058ba0b190f230d6190dc04342e9985b190d6f13004c600cf89243b1878261a2e06be864fa5cee0b0c88618c442c8719170cc4fa5527141744ab62eca99c28222e0b854640cd7402c28cb789543e2b1887631743030540d846142e920a81711490b00242828a817318885863875d432f06f3d5b008822ead8586a03b7e0aca170d62517bb8056b5d5b006aa091bc2eba028621cd43925882155f82b285b410360a3a0281b78520f025041b008b209414b17191331)
(br 70
(k 8 13 0x124464288c64551581647144169a3989e5988b187a180215398010b3f063b3610341e7e62239cc1b0091c439882ecd8d0c731581e0b3cb1a88c8b80d2b01e473f0fc1fa59187e0fa88ba7846598b848c8a3b91341f6d1b4021e31e284b720f90da2d0d0f804773580216c53f851341d058c8320b4b0784202274dc3309e4202161cdb43e8c4f06874010f63230433a06dcc02ba23a88969d008583607c3c37a631ce8152783cb43e0787d8d1c63011917430328c4906958d4083a2634e1887934161ae7c9f2e818064a0481a0103313f1c4cd2d82c240d00818d6250ac3544612880d00819f988b8c84a03c646c0d0310d9f0b0021a36121cd749d1981e0216078c818aa0342cba9a104021696408029600c35ac553119174313)
(k 9 16 0x1b966dc8d231913423770b29b1a0b08f6e18c34b36613886c63a322e3b827250f45c161386c0d170913420e68dc2c74c33087e3a0931191743725064c41e8cb780b4d084645c238d9044d0d1b432de3a05c64460053a0b350422e9a1885c6434250c4c0d368da239b5ac0d31b05340cc02460d5508c4aaf4d7706911c05dceaaa04ed446556d0dba609a382e47014b096551b4d5d11661002ba8e06d1aa846256d05c266d4b3941731cca685a18aa30485341990ceaaa21a58e610a1a6aec687e8527c3e5d128e63f1b52a1f068da9506d78050e14e4371cc9a87578349506928adc8124300801151b4af00a1869b81537048fc8d431d2310c9d00858ea8e2e11d2c1d239683a1f9bb6837150e8083a374ea5c021a263206098d404a68553f5d8d0e61b0040c9504c34a3054c404845d75550621889bb8411331859a8c6791051a3a01a3424130b4d432f)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed1 : ClosedState 0 238 (0x200000000000000004000000040008004000000000000000000000000001, 0x55d5548000000000000000000000000000) :=
(br 112
branch15
branch38)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch61 : ClosedState 0 238 (0x200000000000000010000000040008014000000000000000000000000001, 0x40000100055d5548000000000000000000000000000) :=
(br 90
(br 121
(k 9 17 0x6a0501e5d6c07003b16b2a882d21a19482b64505074065a8380b080e0365eb60d83b580605451e4061d46c1c04fc208051d65c6c1d6c3a8d80e2f350ea360a1d6f435141781a2f591b25c1a060d8380a186e188fc7f189a8415b0d028e82d8683fc32cb8971fb283c04836a0e278141a4ace1a80e0a1281e5c038353cd600c0e5a02c23f81b17128360d92bf89e1b079701cd4094f62c020f4943d575b06c1c160c39c3474651941d6c03c141a060d9941c050c071029703c0f062e9e068365e076b042371d0546e1d032d4620e8d83809f8151f86220bf9a81420ad868e8ae07a78382107a791c0a0d2567a915c7a4ba0d043f1fcd445354562e7f0d1e46700ab828e806cc8744706a79e9285a2d8685a1680a38c2f2060141ad6010780d02a5c7eb6012f2dcb686182b65ef2373600e7f0620c847d18a08d21a188822e7e9e038474f350287e1a8a1f8341f814312d61069365e82074821b050681a7e9a0b60c033f0701021009aa787a015709e42129e9689e3481594ae010d670b04eb2570682d02b383f416119c7e1a62188d47e050422e0507ece621a3a214fc1a410c40a10914359c2c06a18d80f3f02aca1d079681e0a1fa6c1d430d030b633dd8a8653d0517cae1a4a3210c3456bc8b42c83cb40657cd6861a624d81a86fe3a0040698a1ac8f2430f1b014010cdd80ab200be8361e17cd6629b1fc0c8e98a1868188621034f494413286c348943d3c47278345b3a8fc6d140d83f41e03c6c8e65030107a1)
(br 106
(k 9 16 0x2c87405139b8b2039bd188a0380a22b2128967a3ac22c84220dcacc744f59972b3a3375b094023f86a118e484562222884943f821084b66008943ed4251147c9dd40101c4baa2cacc142c8887cac593a93ab86e03c5411809f8233d15804341198976fe6a2fc7e467f10c2a5a0d2b828e83521008b237410f4020a8e4853c01214f55c1c0283c04350372db305531c40a014b41a3a7a0e53c06f66a7c60a3511d660aa79683a1a424a008590100e252d072297f5737050e51c0f15c24ac3720938fd48151f83fc3f1287ed41f2714c3e34d4c221f750d47e158fe021a3a3f8447f1f29c10fe41239682b11004152b1f0e4953e0c2148e0a7a012cc0d1d02928029c8794c7c9909c56b61588e4f6e42acc8ec222af360fe7d35028fa7fc60856421252d16c169189d852c392f846393f0f442252d0d1c4150e9682a274b470b41a03e53e0e908bd2c2d0ac421a1683a2a274b610ac42b3756505a971f87f6006d43ecb93baef8617508c2a3a1a8fc1a151c9085a15118fca7043f2a80225151c45212da9cc188e114b3bec202a4627c55b4b4f0b27a2ca9966121e804742cc9c570ab613846238a89d2d846aebbaab8586a4d8088a011e92e3525834842c1080454572143bb2428a8c28a160a1e8040a1e9386e6112d641a4208a020692c85842c3508c350d2116a0523011d312cc6a0b6cc1416b88a60a7a0285a0d1d011529e189a853e305182625a1c8543484942b0d41a3a08a3a022a0c414e429271f19)
(br 146
(k 9 15 0x158f4109c57c452f350a4e436104845226d04191d2b2708c2b9e86cc10d808a90a1b390f43611d5cb4713509e421d2b27bb11e7214d146116cdc649c04614541686c5474112f2b16c021e888c2570b090501419429681a06c29c90a11034e4ac190af0a227a15814d30682416b088c1a3b6a0204461212d086cc4d8c844f49c2d82dd42b1d1f4390d210141e0d17a184e2b25cd78a03406d4272b85e560b36362e064026e0e84e2b050a42a033600918211b09c52530506c05f414c4453192d0550a2705046578ada80b080519014043c9b08632011d0d0305c2a1b9383a151393c4d9388ab85f479c878020e444f30a0a8d8374526c449df40a9580c3aa29c8be150e80868f82a051a81937270034e10a78320137230440219006a43c43054465f14a78643407406a4bc10888220a83a46022f89c15bb19b70b46a0508c040110d485a2991858be11938ceeb098845350089e0f83514036a1d514394f01eea02362b87a1c90a78ea3708c7406a403108423d4f07c0a4703a7a0f90a7a284f851888815b508cc406021623ce44f0b4440301003525b0915a107)
(br 96
(k 9 17 0x39074144b12cfe0b5e2bdfc3c390287205a10701402cf80a3e720767dfc94970460e9177c5f0e89c64c4d4273f8fe7139a116c00bf8e5147f0e8a40c343107c2e29010450108d98f23a4a0086401a9034b00c0319006843e118bc4f024c8363a04812021b178fec8b0d89c5f60da0dd85903164042f1b1705870f4119e8e8d2428c8883a060145c7201404821d0146c71028880a070e3f83a13a082d78314110474064b8881127104521d3119235900a3600ac232060480878221b022b21d3d024110dac8080a061a2787c1e285fc3fc1866d4740e92d4262e213829281b8300237be3286c9e1102406841cb40fa284e251b0071b9706c340c0687f141b070100c0301a111c251f7105a1b0fa58063d0d508e87aa11680781d092c04a42d83622013852e8bbe2d8041b3c96cff37060eaa52c1d4d96c2530dd822b0f0988c88a18b083c450d0448a0107a10515)
(k 9 16 0x70fe42271d0d81e071f0840c070048f64031fc6203590c43c690083d0831711fc00b0989084e09b2313d9c5a9829292e05258d6c200414721c8291f057f8301c3a028d205395b47d092e050bd2c0d0280a014b6102101171c8d44b2655c160c2c97508d41a20834f208ab82cd86b6103e07390a5fe0c0700a0f0625804460dd90b01a3a105fca4591fc3e0c1f0f4742b11579b0c411590443c030d10ab60f425a122c48e108a4052c0738cb81f7d078020f4200a36a600237420e6e0025e9603d08483e12a5864079f68714013e8563d00ab83a009092858ae2a484ea0f01070028943eae7dc515c5714c5805fc57158041ea47d128055310ab81c2cdc010f83c1d0f87a010b570024fa9056011d214014f210b07098302e2501da852620960c218106e25211eb28328e3c85e42089480a588a1d20402421a1c83252008014b0b090517622006ec0c11009889e188083d0b0804b5a3d1d15c1e52025a609625687b82023a1a0055cad1c8c8c25712801297f830511c3e2386cfaea0d8363d5715ce4165c1f0d804c20f86df40de29fc3c1fc04741b050da19b15)))))
(br 139
(br 121
(k 9 16 0xfa820382b51811f5053c28c080ecaae109028e0196c0e2d8b7165eca2d81d05e457018ca0e252d02f23a1ad95c4f2dba906438b22cae0fb15cea8b0ac64274365054820f4596e8736361042a0e06d342b790fa821083de440909d41e0d3c2d17b58822b02a7aae188ac3c4127829b518a38a9a71b07193f06589d12258403578950c3290812f21eab90c1e9084a12c5a181e82170625d625a588d8fa1ec585e9f026c93c2f3eada0b48474103f640dab83c5b611500c03c0ec4c40f09d64a50c03108f50e00ec4c494652c0b01cf407430bd5a25be87a15c6ec55a25979f56da40250c9b0e07086365ed6012f306448b6f2c20483c5a1b06de66caf00c370e2f438b054ad06c820f43870f5ac1507958c8285fe9136438b97014d910af93e3166e5cdb43a5beb48979d05e0520bfa689d074b8b51690b6504fdac288280c511f9087204818861c0701cfdac01884fcc4511455c153f2b190d05a4b4307416820745e377e0bd02360e45e363e8bd0757640b05e36f216829874b4303a381b2f0bc82fa179c8283a1c9885a4b0b038816ca58165703968fe4208fa1a5e02cae072d2907e90a1b15c1a690a87e5eb623838ea068fcbc75e484470b7540712c1a875e438b53e1686af85a01c6ccb6229150301)
(br 96
(k 9 16 0xc8181c65084533a148c81c83894847f0a948ffc12909445306025a1af8c36150b6165061c46076b2d00601e3005e4360d9ac22178a404791641e3632a226c74aa184b20f29412def0518b4a4861c29518b6bca30d83c1828012101402fe084142a3f81cb5ac211445ad61fca24a3d03c0c440900c0a3603de1a3aa4406c161c1525470793a198b03c5e0d0820209c0f2f051b3ac1b91030332275c5804861c2d0146c1a22160721e9e472440300ba8d839228b078b2698bc05228b1d4236e36199b00b62028344a7210ea8363d00ae45425270142a512f042720e487542a009783b2cb835da85ea2270221e07044bc146c1cc38c223068721b2f0e41dac138e61c3123068c9088e0781c7c871b00e8e9b6b01e5a0d111364761068472d0686c3c640c110b48c1b0706422210d3d13cf21b144588a6bcb58418969e48c4f0529e42470a594360e288310b210d13c21028d97809f8061280c16c231219911b47ac84a3d06484118bd049c74bb0050e00929895e018061c4ab68e6b80310ad84a8e0bc9c77ac0430f66d23ac8406320ff5d623220449469188a4841098a2405842c1089c06628903fd5b0f41bd62cc8402c217161284e051b03a82473d1163606ec4529e12a3818410dc481647290107d8108d8251f52108154e8b1900203871887a037108d442f0505e023d2901366b9208bcb9310b47a1780949085d195e009189421a709c3a7a0c404bc00a3802461e82d8ae4230bc9c13d788cf42f0129654b)
(br 91
(k 8 12 0x1a65c03158be02960e404340e404ad1b10b48021b1d06d371e0a188060187104024612ed211419084203b20367432070641d07227bd844381c7429af830390514b4a3c3b36d65a028340d028055c051907c1d3482c1805beb4cb86947e280b3296a202823292d0b40c5607c0e7d2b028d85a148283a0510869e88910cb92c7a022a108af0a818ac2c2107c0c392b4f0650e8387aaf522b81c07659d15e6dac15e14633a158f437361c80a0d3d0146c2c440625a22148143c0c038d9589b05afa3c05153d191846119065520e088a21d10868a2c20843a51a3070b013f)
(k 9 13 0x2c7f6b128096822010747d698305e22668c95e1cc38bc06646115a3a535741b5828250284a1b91111ac024888ab81bcd190d0e425008f6fc111e80f69178d8281991032441112be85cb81496908ac0d168182d06818fa0d2b1b084a210a58420454442061a4a0386c420385144818d83a6880e242301a888d88a212d9624bc10a5948081b158f4021a0f436222900c7a1bad0507cad044a4160c010d802c6efc064aa21e811571b0502227018d8ca088165e3603132f362a108f223872ca0ed61e9e42757166560189cb4724289cf42c440c48474085e4742d650719414988882dd541097b215210b0102721570041e411672285210b00c030b40414969ec29662915829150131054212d274707b0a288840d9464b511d5aa2598625a03453b22d435ace4841b0d643664e058511b01c7c1b321508c1a1083b58180742c322207995e6cc0fc29c81a753c81a11108583a51191b2b0460d2116dd40e9086de41d0e42d2921070846c9088d041d214231d0a64584e94ba4434441d108a4a21481838580a78f24100c569e0f63c82538f46dac05a08085713b283c0d0b09c5605f7e7229d68ad445717828d8882b018788e028d8880f93d1322935844f43d2b1956a1ec2818053d2761199b3f))))
(br 83
(br 133
(k 8 14 0xe423d9166841f2512ea11104436f2031e4311287c0632113700a06029e889975093e0a23362a0885b2950964140e988140511015661c05014448c4b0293f421e454e4313d05444110540ab64b814e47c94114b2e559f19e49f408d8297a18fa08cb4c4810a92812a1a28f20ea050cbc433d20828981917a580a014bd0c17a587229178290858233e9089f118b4a52c411485414440a8161cfa3ece0540b5e02c382246661685e362086c6b168ed98d62d19c1ddd2308cbcc40a4c4b47d21dac462d0505a422917e8421d2b1101133570e5f47c045e416908146584057d033f)
(br 145
(k 9 15 0xe11414f8542161c2c220729036310f05632830701fb20115948f84a26c87125a0440e42ce629f44a1680602423e8fa2f9b0365e87122a094d6111f02a9f1b2c4440e250161e54833220e251fbf511760e031289cb8430499e7c1b0945e0fd0bc45259b0945ef22a0881c09178466ca4290bc543c1b856c44a3e218b41f6710d362d395e4542d4105e2a27760a0b4031509d883e130443ecfde19cb445018ce422b2e04c1367122226751ef04a158fa8d883608c45144233898289b15045441b1d4841b2288a1856216709cbdf8060b0b50c8900c84542f4540c4a260fb3e086882028781b03c38482d8927c3fc3869090e0d0501a4216c4eaa3c210297a185a01c221b01012f20b0e00a36d20d809780607fd0ed2110d150b41a35c78bc070b41a060d80c0e022a2742098a43625c46422906d440b0d8a6ec443cad50485048bca43cc38bc54148f084a213b9084261a1681a260515032c46a8899c3c0b05414520e33855f41444514062b0d1f3f)
(br 151
(k 9 17 0x4f80ca5b39885a22168343108c0b480e03979a697087e5bf69111142199ec4bc1783f4670f29210248a03426b443b10a169432f1b0535443452243a03497059b15a0a893345110748a4b835f4842125814bc94050142c45110142202b091836fa1085a3a1b089363305570841b0906362a1028e868860695a0b3601514cc94f41f02486362b88c0c6150c94b404ab8ce090b44a58ce430a4841f1a44b168894ea81fad0901c36108fa291215c860b2110e252c7e14829783f4110584d08d689a8a089e8e80c82cc52d4413d145712d68bd2c2fa189d10fd42051180a11610367a4d08ab82d02d69284a1b2f9b2b429050c45242014214b0b0d81cbc3c28a280f42046bc460e91496b4570787e2d0729330112c0a269091625c8c48551b071e44b06a8412331d12d4212a84ce27441962916fe0663a4a1602c841e0c330f23a210d01e846b1e6b5420ac212834259702c0a0dbf5109425330a2c1b10947a661a568296e44becb82205448feeb4336088f46b1888c0708c0f76312d2101f36169e584120a7e0600a240d008a48406908e85707d68f45e0a07a24a114a18f4230783fb150869084b068150d125e6207952210d14e8a012f07e1a7d17aec7d17bfbc8190f2b94e450d285f4189e56c31012f891b1a40d7f13c3357168087e0d40843ad10aa83c6c0d16e5c01a10c4fcbc1c0522819815391484188c9e8f24b1ac14bc9416998461a00d080183224f3363c94242c38216943a23c8966ca161bb06e30988c9e41b073f0313)
(k 9 14 0x451e8a6fc141a268447c0500cb4dc06c161d9b051066929069680a0d510901d2d0d05a5202114070694df8af06df90f42ad6905008474b685a494439286938c961b0187052f4300a8a1e8042405a0313420b4aca5a40727c9444cd944340ccc330682d17948081a179a4a4ac7d085a43d07412537e15816025e0ace00286964d80cf24b12cf2860a129aa0d2967a1e5a484750c34814a424b40be04146b24444321a128622c8bc69090b814b5100f2e588b42d3d15a58a208874b42d2b016110e969e868292d0044b5116c081e0d3e8a6fc159c010182d297f06989030d0a44114dd82998420f514211e804323a220e816191ea88110edc909889e0f1ac342d1e804740cb51b83a7a2d075e414fc8c00c66a131251480140a58b5546b0940e03970c50e9601e5c03038c42684523a8a502fa1a078346ba13e8792f1e4798b18886363c978e906ec5117a842b7d81052b4aa128a4b46b0d0520225117120607af14220be82843093e86843998342c0e52d20d252252d394438515828820850dac43690d035547481102860a349444e8386ba109084a50c34bc1081a2f431d052022f034842cb51883b3bf81499835a40210b386610c16ce108ce2c34740d0823d07f8f3163a0a1f841674b0288912d0cbcce2c40ace16218640b0cb38e86988663f85312312d16c3f02b0bc8692918868380d6901e331e03484740c0f5a4692f81252313))))
(br 76
(br 154
(k 9 18 0x3b1251149132e43854521692d081241114943d159128a22228240c0ac49446c340107422561688c0c8928929982208ab8d345790e4fa363ec08286a0047401890023a525a284041a2a1280c02228051712008023a03293315c410e9183a030d8688a1b25130360186ca102beab47a0494b4f2806818486e2c508283a6a09868cd890999a280d12d081e52037e0043cfa00624208e812061b130d0cc012d22434364abfce4e81a055707a4d08abcb8115704c724a7d8308601450482609be8dd08ae970ce0a0494c1856149e88a4a348546e860408ab829099a872292d0a4cc8c410243309a08e86c1d4487a0129110d14cea1a80466a11d05467121325c15b036ae00602521e104d45a09803c1293323004260995802107044ca420898d67a1480882563a098d868ea004b41a331d0025a338910c36264b4e04ce44a2094829110a611208047441296700451e0a0899a84622d9df41408c4b121289846538266118941b08abcb8221b22c86b20a81b8b137d0cc264325a1bb1e405104cd642285a72821b0f06c51028d51411218e4525f01116014d21818ce561a1154c3619889283753089355c17c45441b151047983677d1f)
(br 84
(k 8 12 0x4e098d8114f0dc4eb81a3faf055160a84da415288fc45f40d0860a48c48d80a8284c6e2c15718821a158d80912198147f4645a24346ba45446c449fe0443472288cc08c286c3309c486af81b4521436220a80a0d1333bef0882698d80267910362a677d970021f01e020686228046c118341fe59c289c7d1b113fdf0b4661a9c83e2a008d21100c48ce01130d041d7750cc2b132e17c463a2ecb4a411184040c00868f9fe08a345209464f11054270a828d8033f28c5a270528c5b0ec206c3502c39cac8151c8887e061f026821b050f07c664d1d43a02390e5020a4a04483461a87d3c459c89f8c3f0d41f390aa884e0a131b7d83)
(br 174
(k 9 15 0x90d9ac52339b812410946cf41f0186c1b13006661f0d8a8fc15c5e371241067128a2b81505bf1a8c8324167370ae0a1f4640c7d1b06c05098c929e942190362a3f0fd9df41a44e725a3325c540d5c40a8a1b0bc24fd5c47343d104f23d050cc37790267a324a0a42a0550a0a0b454ccf4640c351982d390ad085716c48824e0a38814149b88ea61248bc80a0a948c9f88b081b0525c543502898cc4b9c92e2b829d014230a41461392d1983539028992e2a3202839112c894b46630836fa2f151e42f1b0f4944e862c05114151c8260a361c8140c055987146190323005a31b2f0142a28d14051b87250cc0a0185e227e0a80c2f0512d0d78208f4b445790503a8a4a0120b3e048a874151f82a664382cc81833151c4fc3f0d4792fa105116143)
(br 184
(k 8 15 0xd5430e034945e26720982203128087c1f00c3c5f42218a14f110f41100c490c6c34540d962021f150135b1b0947ce41f09422fa6a25c4c078bc893abe8d87c5684078189e451d4046c45a28ea36f2670943e030eb2e3686288356700919620dcb804544434130ce2b86c452ea26b15034ae5233a0c0789cbbe82f15a1114348bc2b6222348bdda3d1b10c4e2f03d5797155b0347ce416fc2884c34133394413a105034224b928ae3e2b021355cdf2dbc85e2715c5e2a361a88cc10d8365e72118e2564e1389a8513ab8389b93bc82a27178d828881e151ac0f450c2f2220a0a88c040a9c88c340c010a2970f0681fb0abe9c8717d271f3f)
(k 9 17 0xcc640c38a88881507d44341ca88283f02860c837078c81817b88fa4e0a220721e0d978281e0d030fa19f86a13034f416d08ce7e0a1380da7131443d150199703cfb431226d23e85b42811f828d86a270a83f272908c56a21f65d020a89cfc14440a8d8364487a780d0294c3c4f0900a2a37160a9126605427121a508fc15143306814447d03cb4610448ccc7d508fc141b1e84f3d130d190301119c48a81b5308826332e1991227424a1f8541519cfdf47c018a2221a33072a23e4f80f1906c570c9c88a88280a110fc0808a883ebf620880c14df82d78220519c7df60c1c8a26a27711f41a060c80c3d0c8d8713506cbc44140f04e22ae3e7e4f9cd026aa198261a2a0a8220313c48140d10e7c0a035a42a060c90c944e5c0500c03290345e0a2a17834fa348181517c0828944e840048c5213030f80c91487ba7d1d09a1157178a9424bbe93829f82a39164115712829f42909dc4713e852130d0315c1c89d5cfa2f110bd0c1408ab8f9f93e56c1e85e13e865e263608cb4430c88ccc0c3eaa122a222030f4022b0180243004225a0ac44062533890250a1b0f805457ce72284bd0916435f691b128a169184d6015f03130d10ea21ecf80f2d0e25b124f83429a7cd41abea2225081e5a2884c340ca1144261a4a338225f511f3902f431ac4e84036a30ea62dcf8221a1f392b6041471046560c9a8e4391b510b40fead46735d8918d64e118bcae0021e730a168e49c442f438ae2f271b0501408864860500e9918261a219359a1e0440246272641e02a98cb08184e1c878721a571f3fef)))))
(br 146
(br 62
(k 9 15 0x11186a0c83ace453d71054843d1b8462db50546c4c710b4022a52114a62f05e455171351445e14d4514513d0d4848c05a885382288d9c842292705a4e09cb446420b4e44e521a86a4ee3762208a8642914642d0b6105202fa04c22660e854048c1d00423211484c2c343302a9e00869081a068553c4500cc8dc4c712907031f45e0f46e361c88ab819610a66e1d2310cbc210d839511157ef19c573d032061b370dd0c570dc3632118bd0c46ec09104a68ad308a1db54289d8429a286439288895e1d06c54255c2c229c474a12286d04450e8e5442f0363d10ab91c431c9b8a8163741148461b8f5c4363a120e0a0a89c0851415010e44e2216fa02c042a0442c5145390d02c27110459d5c0480c0404515c4126a0840a022a1150c45111c41122a89b9c838f8011513801150449d84370a80a3a2c4d5029e08832ce8210d14090a9b8c2160c8e809180622a88020321002422a1143aa233804848c108cf4e320b130d0223380485e4370886d0cbc09b88422a8541a26be009e4130d235b8130b03a461319510731)
(br 41
(k 9 15 0x3513cf456210e4a41ea78674e20854d629b51305435198048c3579054465a3a064022a3602c0ed6808ac5417949c93a430e26a335705ac2164e2201c544e2688a1933858850e9e8841bd482c241c1e8a82a2f391ace24e22ae298522a2b83c0e3909c28224e5a00a64014d04c025e03ce42a1cc285e4e220e875131c878562a0ef20bc9cb116232721301c5e122a360a01e262a0e8547100d8aa7874644eecb413c64f2c20983826466604c4d08d0c75ac221a02c34ad1502ce40f1b8323a46023884e5a06e0e2a1ba98467d1d7900e2a360a0603c6721a90be021b88ce80e90b59420222874b622c2285accf1e030a2979a8031d2886af805074d4365e4e1b81a01031acce3a4686218dc138880c0a819b9158421538ce6e004dc0c01098dc42431d230022b150048c2608848588a9688a2905030f1908c032450c2625b387802670d104230690813eea28061190c88c82a271108c05842c05888160200474521304c6a01004b42179090525a792b004232f908a453b58986ce8052f2f8568402474d41d23074522a00c46154f0d80f4f104374e1d2d131907310d42a3c938aa1142267b1390f0ce03d9dd5e44b09c6c2df4058480b010300d440d95816022a07822163a94514e4342b4043475115c410ce849a8562280802362a2280c5a1b9d5e42b0191434511b39071f)
(k 9 14 0x351e41202231c8162630d080b452a59d5c279e8563a290375204a79844c640e8bcd4179ab88e2064ac7aa2212308ce2516082b8be45446ce4570e85a5215c16191d2b270271d4313cce370cc42c2ae1c4520d804845471149c8c8090ce455c15c88386a471982a0241610bbb110c2431910c79190e761190710c26368e184640f3e8d81ba9488e71961073703246272840710c3c64b4271b086b6f23a1384c6720864413913f18b436161849a510f442090b4506c646109cdc0b0e4642444078f6a59d5c14070848a0a80953221088a37df0052c1a804be856d0c2781e863c08a790cce228023a130d104026084e9622c2070b09c11096823a228dc41008ee99182b008e833908e89868422b00824261e10845150109d04008489c45843393c7427d48560161092a40d27b089838c9881b1083d3cf20053c1c150048c1d0d2840247610035322868f0669e0a8660d130160d1419b081a334f1451c44488683c151089e86c207010b0dc860cc023a19a79184204c842d0da18e82c344f06287221e11e441ca88a450d489a783801212283c1499804dc0f39ca51ca10696e669ec232060680f4d0041ca9439109c8a6b33c7825ad9b84e014f0ce1110cb82a021a1580414a79c878351c8053c1c2c2683c2237390840b1127571f)))
(br 160
(k 9 15 0x45807548e6a1845e624e0340c0d011503405868080c509693a0bd5239a8488211138220d0301c04cc01c321a02239ab38ce01c4a2a020487f18e0a0d0c071c83efe0c98b39a8860bd0c15048e85a5806070bc0e011501c2f0398848620743a101c4a118060eaa128ce3a1287684c4ced401894b41699ce46731419a80189464c4cc30dd866090723c0e621141c16d998a1d08062504a2a01848c22f00c8a4a861696e20c49db211619316103d087f83250943e0309462038b1e4061a25a84dc54188c20f3a0342d35610d4fa07830b090625a038941287d14b233720f84b0f8361c2eccf20540401a1054008aa79687c07e1da40b22808681a18961893a220b4c4941d07351de7f250893a85071886b39086a18998166706616021a1a8252d114cc250748cd4c4643319a0e838c85a1b0b3583510d49645bbc348b7f0cc1d228252c411e88485214249a01450d0021a06896025efe163e8aa352f10c3405be8bc7d350d1450b0d9f0fa0d178590dfc6c50bc8b406a28860221d080da7191b070040380d0801152d00f0603d09987fed0254225a28128543693441b049150c04340c1342c0b190550d2c3d33042d2670d2505903894b4cc0d8c887826a2199c190589d1905a1e086861074785a0d00c0ec232038365e251a403010d43a13113)
(br 167
(k 9 14 0x5114c228fa8835290975e69050ae3ea2120113d09293300e1228815140082944bd0c1f0d44a4229828039e848025e52cefe1280a0096848cc05042096900968cd0c111a46917808388a710b0dd2c0b13d1412259b98a886e12d451414bfc588b05250341c1906a53824b31672308a4a188621f0111445330f831d14b255101ad20386c627a01da42f1b0bc443e022c52c1a14e8a863e4a421e88a02218d807d161c09073706c7a2f22a1d0828a8670500aa5814943e8667bb0942a17a185820918945e861083e52ce624e23c12454b10a7a09208288a009085e12417f0051e2f1381606a685e86d2035a44e2197f6886323604904864f9a48420829b859279e89e420a9543228664a14f69451fc66053707f81537218d8384293c6e27191b015191b1e47da14f064d21a421a415028cc28160702c8a329e993d2513)
(k 9 14 0x1422302742fa2f1f4052f0b054460abe8c85a05424260a0b44e841c0125a840940e3a20b8969b8154b046151d3896848233f8b5423a71330648b05808d4005042c32960cd089e884b350bc14031384e3a250f24f421040246a1092d2848e2580f42021090a327903806231781c8e038084828a85705908094f024047d0292d1504f2129420503190d40a0082a33420e263c82a031902a5a6201c5684cd84062412d351985a168ad0b88011509c7215a108cd4508b282d25090464231c8253115012d210bc1c8be1c22938bc467c251f1644687198bd043300e3611a5819e454140cc58dc051988e37011522c3505414a133451fc8717cf88a2a03320d85e168226861286e290a5fc430c9880846388a4072089969985a168522fc123074421301cae52fe6a334f4425888c4a6e290ae8b1ffbf8e223310500221cc44c3123194b67))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch85 : ClosedState 0 238 (0x200000000000000010000000040008004000000000000000000000000001, 0x40000100055d5558000000000000000000000000000) :=
(br 140
(br 76
(br 121
(k 9 15 0x362501c0a257115a494f22879833f01abe02408bc450d078b629a38d216b5d68868a22a48ea792180ae8d836470be8f3a8fd740dbab4a78ba6901070a67d178d8861a298bdbf408dba8361e0bde5c414490687e7d038d21ab619835141529c3c1a0206aa17887977d0de436b0083606d3c02aad20e3e80140e994d24298256c020e0041c74491a5f47d56924a46dfc0f299040e2094c99070d35a17b580475e443d6882536b16e046c14d400575e40900868d925c9e8a1a01543bb87078435b5d86828be8f16d6eea148343a06af89d0d746c59078153497d6c6f0bf7e87761a16dbc5f7501b850d078750d740c0300d7c0d391727213969f88253104a65a7910ca6811b06829291e1b94e1e279ede81b2dafb080af3b487e4a299041a0a037507190b41a2393dbc05411545f3f0f3061e74c1ed2fe20d6c8f8b050b1f407c5bf9160a278ff16922d8553ea78fa8215ad7902cbe3082d6c291e53c8a2e8cbac48d85a0d0360aa7e6832c3120282afa0d79032b)
(k 9 16 0x5a039f4f41ea687a4381c6c64143502a3f01c1d3a8896a382a0f9fa2b885a2380e322a01cf4bf1b095341b0f00ee26a7e0a032be8a2b057760a02c0e6a8604420828c9b82214c3a0a323601159680d450d80e1926808110d2b15893900a148340a9210c04b489004a4cd3414999580a038f8078ca381e9e0c81e87124f8342bbb052d2d40a01e8e4f1903c143ee27e7205ad2ea4527d120222434be1f41a7a6f2bcfa0d7505a05af06a1ad87d22436f416d78350eec5e828a5122fba838c98a0b18a0bb10f0156a2d01405241f02a24343d34bea682daf3e88a028c84434ac540c050720a861557d24028450512479451135710114701b881b5305393f03ac480aa80a0be160222028040d341101814ac54bc0d87c230e014fc94298461cbd7d0fc97341b0f87e2202d78debd7d16a29829f92ad8660f81406860a475055304a86067eba033124488c38bc710f9f819cf8e93e11897d1f40dc4a4bf861430a63692438922f111245e24a9b59f829a8050b2987c59111140611490147e5e2088a054907cc5750e8536b053f2504a8a1287e2c751122c8a1e5d445fc8f1d60c2df534150b4fa150571474019f854a41b168fa6615892b27))
(br 100
(k 6 8 0x13318b134ea479d4e44fae024e44d0c9398a1380ee48a2a1d5541e1913d104cb77f04d54110f0360b390bc4525274d43)
(br 88
(k 9 14 0x1c640c4e1380d0313968484e108649a06176320653154320e6e29848a81903139980c7b4d2aa058c52c3119d10360312dd81c03c19cd5f07312ec2f0c4c49066d26b271140d95b489b284e138486b2293a484d4514c07862a13c0f01dacb42b0dc3136f04503ba8d642be129381a815142c360701454bc17835546a0a42c8a25b4c080d078380e319d1041e078485af8980a2693896450340ed626ca248940aa2818068181d540735136f430e44e2e8c44c051c8fa4d2700eb89a98894351b2f06c55388b4c44a27160985e270540d342f124fa4e18899a83502978f226aa8a0280a720380e62278dce40c018dd74fa108dc949c0b40cc4a93a80f2d315d00a03a93a8387508372625a4a26322e8940e06207357114ce4bc01a4805352f129749c22caa625e109d4aaba1c8b4940cd488ede7507136b3f)
(k 9 14 0x7e0a8cc31129f8c835870fd740f8c92a1a282a25055bc7e048cc13ae894fc654c551bc4256035550c0e834dc2a1b81a250b3a998e27513d0a4521430542c8941a3a86de005744a7e320600203550e27e6a865e34b7412010960c2b1a82402de008ac4a7e0bd540bd04c4d401868d5bd0c3f0023f5d1b002ba219bc340c2e8d8ba5a21886de1a620fcb4962186928c8985e130412997899a883035bc4cac26a28de06078d44c2f0985e6ab686fe094bc1fe189806278042a721c804bc052e83cea002ba2e9fdaaf8be2d1943cc44d5402884fc5e02514d283009464527805bc05189f899a80ad188a016f5503601a307824915c4fcd4bc4c8d8024c8746dbc45054051c2f1484500cc875bcd406a28ca6f010f134300a7a2f8c2ca168a4bd18829f8180515328037102414fce4bd184c40503c8a1b158101b8603f0c5d1280dd46c4f0e98af8625a8d2151b05ad21531616520c1d0ade8ba255f095d416af836dd15313f131907))))
(br 144
(br 92
(br 106
(k 9 15 0x6808520a108340108c14050090a58a85a0a48cd40a72258128e9096837030348554699043466053d131140a096e4842102a4a1f453b0dc7a2121c46524f0200c2309809681280cb44ccc2307d141d213500c009b8061e3a198061a42198d4ec01874b47a27820988a031f04c0666babe0283a0d0100c11818ac023a1e8ae0096ee8280203819481e028048c030d07a06dc88ea72dc72521150e205571180a4a00cb43d01b888e0b018ba23d30b4824a437229270069e570026eb6108960d8fcd00e5fb0026e215b11c3d4f03a901c42010b15c4f2108f521e05b1e07a92b823929688ca6215ba701c2fdc0109cdc030f04b4e169547484539280cf68c4cfc0d0280281d4bb123211641a2da040a467a0388cb528d882d85039480846029140e12c148ec40696dc818a807012c414ec871491400cb61c9f084b576e416948148c9c4b198141d07854b40f10912aa0aa399aeb0b046822c95c545b0d3db112c032d0b4cc411986dc84208d6cf44b1693948981f07c46072907406265a20cbab61f5d829cb283f0d0341e1d2d00c168340c45011d148253f1ba01234b069081ea597e43d290b47e11a5ee828a8e2149688e20dc514d3213503f46570741e231654cb414e4209680641710d43520dc8e4841f2988a53390503e058705a9646524e20cd41f5d259d8820102c571d350f4ae0a3288201004869c279094c2c47108e80a239e8a747210fd0494651648e1e1d032d016025d11442033f0d136f)
(k 9 16 0xd3083c615b3f07c2a2e9985d711c4812090ad9f87e2ccfc5c46124e198de710de9e3a04625cd37a784e1761213f04a13c849c2e7e3085c510919b1c8a98860e887041a198662300a1ae8a67104a5a63068ba0d1299804742d068cc3701213f10c1d03c87041a308c601168cc3a21435d13ca67108c1a2d510a60b08a788a23431d09e5a0d1980d07a180909fc8818660dc050919818091bb2812336327d106e1bb18183d09175109409170429e3706e3a0eab849381390a780d3d078482add37033f8f0f4c601594c6478040a0b5c4522a7e06048010d948520e92852069e0ac023a127e2e0e0182a6e458484e661c89c2d13848cd8c00968962a40814960787208939b96803370899b1b086e029c803f8c24e58c4b12c245d46248107203635118c0e194146a05aa44b3563870908a0e01af8120181d85942eaa8a65d0563330c6668702f0e123785c0e83d1487176303433b036c13510c43c12d002866f0d1840680a1ae86e1d058462d114121a82118954cfc9f1c861086b7465765330d6de6a1e8141b23904022e96760b8669eb2e88ca0f4345d441d2781a250344b16069083d04cd1083c2300a412d258b530a75320834942d06819e9fc782704e68dc1e16c581e0951002960d288bc480a968058330aeb281a2e1553c4f0f16c9e550d49e8e11834269c0aa79e8034f1b8738e84d394e7b520069ee21ba9d7c03e49e362ac22f854091d0b3f0713))
(br 100
(k 8 12 0x124460519834390e44d7433908dc1b2b81d0c573c8030266760bc72861304c664b4f124062589c5806220182cae0988d742489a5b3878925d08c49099586812c5a48d22624c08921341023011522c0a8580a484cad2c5c24902a2085140266760bd440597a48112713ca25e86049240b08a8c29a90e2d1980191978e443049445a2e9e0142c174900c123085a181df0ab83b0b4b5119a2812330cc2c1b848cd844b2757c463302457e1076176148a5a882e5a86221e014240e846747916ab8afc21d8122e96a2332b63)
(br 88
(k 9 15 0x661303a7414914d692330342e4710492070b9589ae8050918c21148ba48de238b8a84717134b01a89dd835068b44dbc2e19b1f08471731a5e181e8b02492018becc071d1d8be2616066208f44d75a433098267a8a0e84c09aeb485b281245a4896262e0163a9e1d8cd158f440fab8273a0b05c650b9eb582e29b18ca068b89224abb1a2f0813651a4491a44d145c115245d8d2d4445b78351db48a28ac6070bc260b41a26d6279028a154768aca04d15bf86743798cd40ba782e63450f1bcc62708ac62e13474b05f0d1312cd68e0bc0613690bc268a1e2d866d618e1c2633453b5d4300f63170466a632f01d555f149385324aa8980a17178b3471a938462600d3c363888d5c531384c497111a5eec584e2f0987127098ba029784d551c17094bc630281892412a89878861d0ae4917b883a02877b48c9c20815c44cd514050345a028d908ba260e81427210b44d1c230f4a6ae14c8cae3a38d7d724210ecc3a5e17834a64908e426f0713356b3f1bca93288e1287c3dbd5c21218431604d541e3ba911c562b9d83b09878f43b0344d0f1c131d85b28135504c3c76deba07e042b0271f43c705b281e01a382dbd2c21028b15d130ba4e2f0ba5a2604c545d274b472cc3a0bc1f57b310938a606908deae4582d2c4cd400edc4b2115006532d2a898250b40c8c03150b4aa154b40c4ea44f12c544b130b0f3f67)
(br 96
(k 9 14 0xcc9c119f866015d06818bc006de01c12e868980057c4c35fc0507e5e168045c841c098680a0689aba0c2f1944d741d0284607178461a427ece00206135d05d21170b41d00ae898383915c4d7487138ca2696ce8e12c4c06b781842288858c29c04fc2e630317c8826042c62e2f09ae82114b18946302842025e088040cfc1c011fc94030faf842250084a012f046470b00205150040a4746067e004278e0148c420298f4e4b130b650021301cc8aac21948ec25a8969f1c1fa96f670f1030e11924fcfe08874b6230918c29c1258e27e91162054e8e83978b610e2317a088a0901382021ab6be0709d208070400704345efeb60783b7898119084f042309a58232908cbc1f278101e099b9177d7c7103a120ebc918412317939f899450134599155843c4711e643d0480a29118bc70dc8e11dc43e1f52dece6a04b7212a2b3972452f1741ce32e867c34e9aaf8ba2e9ca04670981c00b38fe260083ab9e4cc01116052d94394085e131fe0cd4009782a0f63a2800bfe3b3a5b780d925174c2f8102426821144c061e1240c45134704c5e09a3808b8120300b0e5e178ba5119a38e803512901c050301405112042201512f0f633b)
(br 84
(k 9 14 0x9330124e08819f8660a8242733c12e841089394c067e3a048022a139984e530ac0cfc84068d704015d14c82013f1314c5e299983557090ac4dfc1c4427e09270c66a0d87a981a004b41a009f878ac0c1504206533315c2421004a5241a88a8bfc8812130cc120ccf40941135b05d0980c1266be0492435136f007904a64a92249044d2c5c109981e92c68a0c65ea21140ca66601445352f0ccc60503490d437828d4c70e0ba486a02b19784889d8031c8496317210de6a3299866c676004565a1ab785c4c0bcac76923303c762d85cac0226ba0a40f15908182b1d0f44a1580908b82a878d53c5f034ac5f2eaaa28230f1a80899f8380f0111c25018042949108785a029197c52562a049240a1288c47b921149382922a488e2f99aa9b1034a53c840f15cac2d470713014265c90866053b0840e0a898ec491784d2d1c03818469217854b914ac48c05392590829490341c4c3c2105a0d7f850e41c6290944520e4845e0a460a41a420695c1c4cad94030288405068981a098bd3cae6a3b0b4ae2b9a84e963b476f67)
(k 8 12 0x26198c612531784cd46318d4c5e130f0cc1bcc622925e0cd8d4c1eb2906de41866837f25872a2c63192c5c2405249bc2e26760aa172b1318c2e05cac4c35172ca66633b8307a470f4ac5c088e8450895909788a6f1a88a56267e0e0ec1e222a8d4960f8460424098ed741c3707e2c71458887a0e63a2c350a4ac2b070ac7c3b52120148c250e8a8a6261e7e098093d01cdc2208b09d8221e2fccc96051380a721312c790d1e414bcad94094caa435259adba761a80a76074f4265b9a83e053ba98500237056a9243c0089c4a13a70e36e3b09cc826388e8151d1fa9476f67))))))
(br 100
(br 125
(k 9 16 0x20408804e42e1a0d87622088048a0b179701445178d86a0508cbc449740856022e9625842d600c2993d2c2dd4170f4549005171ca68290bc882c4e053b17402d345c3405c1a0f450d4465ced7c0f0ba2685a29d811009197800a6858245d2d0c81002ea1904455028e42cad742b023812053e652f08c05d47f02958580500ba8180a32918ac6a22961a84a1a8ac44061a00c365c2b868641c8595ae84f814bc8c2b450bc75451102c4f4508d943206970ece0e51e439d022860a3389a860201e1222010d59c17550573a088794ce57c078b82e0343014640148c242703c5d0c441950c5c04b900c5d11270243a030891b3a59681a55056cefe2709cfe2aa6c1105b3aba3c27029550cec0648a3703550adfc01b88877f0d01a06aa76be6621886751126c16433ab385e8225abf9a0dc8aea8f02217e35f7f9d00917450b4fe221c85c9b7f4d00a72172b05cf206bf9dab89fbd0245c3521c6e1b99de4120a4f85c37078189904a455cbe225a720b9e4ec645ba44026743003bd62805391d859fd14118745f360d4e50c440b01c302e129da280a3926c37912f0ed0c442f0d44456ce05cac055c373381b8e82837392500a33cd03bd19e113e0305e9a2e435d4860b6c4090d314125eae220bf0c86314a65eae1672088a6067602cac094d01e3b05cdba8560ac25a44d15978ed5c245342d0c5e5c129d85c04447220284424bc2284402122f8a028040899c4d01232f08a4a760936216c08b169974f264124945056122201170b4b51)
(br 139
(br 152
(k 9 13 0x4e2b8100cb4450ac2c04811380dc3be836520a21c6cac1195808480d96ad8012d5d11422fe02a09054509406221e014849e1089e8a82349146c2c8d89e8a029a8610c1e2c42cac5b1606c20b085baa286baf8454f1517858ac0524058781692279240dcb857a70243a08820f054511e27d32084bba32048840b02a285622ba8812b4f1b0c2438b0fa4e3085baa0b4842450d82122eb98422a79045e9216458c836212651534044c4b8186ec0a5c6cac2b0106c15270540a1b2b008485222c38160ac581602569203c9aae17da402160c8092495c580217b60a69c105142c3c0f0488a191b05e0a1656c2260ae042d97124120a09924134d13c8a0102444af14494b88a110504c0180a7a69ba9702804ac2d4404e65141b20888d3028d88a22a2c4d04018d87f2acca280a6a183ec27018040a48c1a7d4d0908a2e82c05d524016b816a227a2c3c5119130220145ae81180884b4aa275b0a5fc1e27a2cb73aa28fe0b014d4365)
(k 9 14 0x321e66c0109218014d2d0029a2b130d0b427158d8160206cac1b27008022a1382242012d0922c8a0580a481915c59d4750781a564381a567519611309c9213802925a2484e3601151d4320f0b41a9a273613854260796a6d0e5c432b86400958450c8789922568a55d1e120793439169e5d422878fe9aaf36005350c0d888492b0104e3f84142b275a68a028ac0991110fe9a3c95808220881602560cc7f0868018066d340887914165630c3336ea0980213450223209a68284d132124892029a47212049e44cad5c0382e6d0e5d4415c14ec2280206050b06c0a017f4d09a82689ac220a085d44c93c6c5941328534e9a025a2a8ac2b8b0770e8a568a5ac2aba8165602920081e2b2289a03ae0c88a1b2b2f81eea0c8aad22757610365622a681b1e505a44e2f00a55691780ba81e02959355c06a6824aaba88a9a02bf36005d41e208d2451b06c55a7014d43135d))
(br 83
(k 9 14 0x390ed243b139981e028c8984909ccc271789ba89aaf3600c640785ab80f0b8f0042480427aecd0b09c4448e38f271866461a4fb0b41b6e06eace09800898dba8278719802ce1c9243301073b0260a392787222670f0045e349ac02729a861981e3f80d34340bc573929050443b670dbf0ec191381006ce0290c44333b04402574d04c098286e3c899280519e681de8cf080a3a818322615d3411038c9c8068881ce406772ea2172324e08cb42403002032322baa48fe2502da69700e085d81896c4258108a1249050120b232280e88a8032045714b91d89e01019185a88754504a46012f0448b22a693a1820bf8148402178920297938274900815212040a926b8097918582d271125c0206119242211818782d908dccd750319670068a2885b411146d0da45d0182c0401028539a036702c9e8b102fe0501b38794e510347915031044e792519134b)
(k 9 16 0x14024900361196706e320f00c16052b02d344c7f0649ccc15b38564d13c508a6b00a48230d00b383600c0f320b3c868791940828044c2d19dfc4e660461ace138360d0b3c89e2ba9ca0f0c8138d958ce131d878220fc8cb08269aae178e44e0d898074920826271b7509201bf3a9d89e1282c068a3888882ce1e1284c02079140d350c00432ea43351fc0cba95ce414752189aae1a06c061106c22033f82c04347f350526a4d0c82f080a3b0320605153145c8271444161a83c07e414641ce65c17828941112d8822257181510e40967cf2766600e121b3ca89c69f39124071b3c8225afe6a4582c86044240276004cf86059e41102c04cf866aea458068a1c80c441280f0d9c3c250993a062282c05341457616222283545670225a72137f14426331159cd606561a2c9244a098b461bae684d15866640189aa8324d095b1d41e06c037e5609a6bf8fe1344da401a68ac4424878ad9c02161a40904218d82e7c2d848725a6711016764a16916261056d9dfcd40105876271101656132c2b632065e8b43b0b250dcea1a83c448b059d4adfccf041ca087649002065a09525c62300c1602ce0ce164605a68a7750c934044c340d01a132b7f09c26158640d542b13804eccd740092574349a869191324886020e005d427009d8130361da4d41e0a837613a898c8d80233805d40d0f034029a079321526434dccd7519030545a1d88c046a08c345a061f46446352711975f))))
(br 96
(br 152
(br 106
(k 7 12 0x318266f7f05ec60a109040a321e88a2308c3f37a2979a87e23b78052365270341bdc824bc752393b188805098b66e3208c261a118847613015f0461a11809f98e0287603460548b8e8e1b91c1e4f8e8cb780280575d48e1383a4632c6060480c3502a280622808063d1140434544e3e00c5447272e44e0c91832148789b285e11238292719630b)
(k 9 15 0x18c64318cad802246cc3ac6210b02c0b3f0465d129f83e2ab602c5c0b23092713c3e11975d40fa288c7411416c61f1d51c5dc4418045cb14182e2301a32105410d1a280163034a301212308eb371175d416cb81602422f22060e8847110d181d0b4d18c79004fd75d4bc9f0121a068be7cba3606904942d008340c993a8030187171303c23055149c07b7801291712e05008bc881805451184a05008b806251142e0a01152f06c061143aeaca1d514022e1158e360b15241108e8bd9412c18029a2eb626fe318dc92209283f80a40b185d780b0db1c38c61a2e1203514006b4a42762db80f870370e1a8ac61a68a110d1382a078550f620a11c540414b88910b04c3b18b819026f3184a2c8d8b82a17010946a05194c6058ba883c92b298ede028045c5514bc450c8411934c1e0ca0a2928571ba28584e351a4021abe0581a4a024641922928024504eb209191b816504a10475a56c1356cebbe698cb2e69c734cd25193ed332168a08e8af214bf824042d858b6ea5b8bab652322e26762382e5e2717c2e0b9458c0c252e8166f1f8180514818b84e2c37846c60601403108a9448cbcb10b57c5c0b16d94b108482be2e26d20ec4e1318c5e3f09a6ae82a21c741e16fadd4bc171f85e3f0148e2ade11e1d8c0c173489e382f5b0d71c4d2fe8239344c5cc7a30bd8e64a3370b458f))
(br 156
(k 9 15 0x68f40f0cb198a7f134321a360d804c631b88880a2107632c61689a1d8cb1b8858290f1ac347c29064021a02e5c54837f20c660d5f23c710fcd91e0785a3336467e0161a059f9fe440d3b00a3f4535c781e27914029a0f4f21fdf199b17099088c8584c8a42d363c278793adf05a68c24f93f7c666c332b434ed8c0c1140211810b82802113f0060b26c448d8c028e8638f4d8186900cc80252169a0fcc71e0d81b79250e38a091c5e44417366a0185c3505d8d141c869366a078e2253563110241286c2336f205c35fc04ecbc8f3f87622bf9282c8f0450d7f03494ed944d1341b1e12e8a1916236021a762e12834350281b010c86df8663506af80617719b130940d5f0441a0565006460642ce4fc089a85a9c85872230720d451185818cb18fe0508cfc9f6308c0d132f8ea377f1f8722f6325032c6064fb07925079ef111282d7cd4033f0190b39094ed8dc40d1282c0a66c641acd8782ce422a6cd5fc7d9c05c14670096802110d044fc650f85407d14144a2e0080a011b2f014012d0686c4e043c2f1c44c9d1781a26be1c829972f0044e6c1f179f9a82e0d92403360442501812f99871811acce358a40423366a408feca088045c35a284a351e889a66567024173d01ef05c499b970d3b07)
(br 121
(k 8 14 0x1362505d0b1740d545d1283dfccc7f35154761905e0783aa88a2a809d865bc079d82a320a83d566c871fcbcd46c17cd96c9b1b004920621c46164388c0ccc9f0e85e366af21a8029a1fc2e1e0ba09c8ce06c664a320b808a8925d0465d030bba85d1b0041c078081b7aa9680133b4dfc5d692667c0e0c99c944529c828b0d4aa8ad21aac482d60256c6460bf81c046c0483fb49f10b48850490b580f236716c4507b381c040c5d0d49afe251fc372287412b6065183c228068d342c008589407808791900df8333e070a1e9fc609a9342c4a2753432071600802f21a864246e6c04804ec9f0240206211916c0d80bf82c013b46d75345c1b06c4503851d455008d8fe5d853b01c4b905a46cd41d0d8943c1d0f28a364e81f2e0103196f0d)
(k 9 14 0xaac611cd4c6ce2a8fc1a9fb1978ba43848353f2f273dcde069558c0d0bcfe141503cba2f5513a9a2e8c86cd8183e67178634d030b8062f00c5e6e01b7aa86a1f1760c059ac39c83e1287c9c4107914122e032bb324f0f819f84a2aae8cc7f0bd0e726a0ba078339630943e12938820e4c63e0e0d98c245c672d8330fc385839835d033f1d05a0ccb81813a087ce42f0021ff005bc0d5574970bcd5fc00878022f3506c9e248d43e00e0d8d14036701e1f031780aa83bada827019982d0300c5e4a00c65be5c350d5e4171740cb44f85c064e2f635518c6a4f8324e418b47d74129740e9e7907d8c1f1516cb9c86a0c8443e4e228320f090e47a0e2e032112d3183e435a685d0785cb42730b18ca781822032f3f7104a3e1a854721c854190d25671780f85404b40a87d54cc1b8c807119680f0ed21551446070108dac340c0a82b6a4a114949c5e0083a320455b014d02c3a00c88ba0b6719870741a698941a6719370661f06ad81dac0cfc0d0e82e8e87d149c5ec6268453487803014d18c1f16a0c0206330e478bc010303c01550700f3a018cd185e2a83b1ba81a0356c2323839fb58b908aa3909cf21041e7236de09e1c5c7f12469419bd360e4b978d90ef26a039fc351283511279b3c998030b8d61c6701ae806172f20c663a0b90e72550f630bc061141c06020d492359146c1c3fb48d2ba34cb81c381e8e8c65f3600c13460e2293a0f86128d40de8c1c06159c630748a09006141c1761514076303330d3b))))
(br 92
(br 152
(k 9 13 0x23128e2278b9024a7e0a8fe3c118956d1e058ea0b90ad8b510928ba2527094b527318ba79fa981605ad9771e11d6c478f3f09423151f8ec5f318fe3cdc0c00c2731cb22f661d5b0b06c4e02818823f288bc780305a2891635309c06631e90eb63180a2a2058d442c5cec2403129747e0d89c5c21f0cc22e2e8ea4a7e16114a64a0b1d416be2e8160a0e9649406ca02e1c5210936dc138f4120bcd3a93e52b62e766194466e894594c32d974a22e0a45c81669d46e4a7f1e26194c64200b78de22b182801069944c09c0938462700476276f31cf84e2d89c4c451654dbc0909d4c5313a2b182858020288a021a008146f350a60a3e91cd58cec14c6ec66f7d271f03a42370baeabe0ec26161191426ea0b6422a1b82c4eed9403d1cb42309868152116d2216027e0345927b90ea2a27b730c7a0e85918472c9d45515bc45174fa4e0e8529e28808451d0523630367)
(br 94
(k 8 13 0x1f0dc7a3aa2b38e20d5147cec2502898ce0f9c8013319c1cec914dc126a76034944d7c3b07ce4350e4143b1f8300c76588980f00d887ce65c530255a0fa39d8e22702198ea6a0f8e2158f9a9c82d0fe185a008fbac1afcd8261d9b82b0b004ec0b135700a06018723e1f1eca478c347818021b036a62083d9ec4142980ec494e4769c80f1cba8726e4a267e006025a2ba3c791e87e0c3907d5c240b0243c413d13051ac012b848d6261a0481e261ecd8472440e6dd41139c269b3d06c2656af2e23a6c9eaf02c740123914360dc89363aea04ce412ae059d4472285a069ebe8f3f17)
(k 9 15 0x5c3887d5cbe73363b09b3f5f030577900cf66c4c0f4943eaece06c3d250f87505094fcc65f119b04a63044f4751b9b03c15c45866d1e122e01ec27e2f9842d0c6737a1fafefcd81705094fe3c0c371e83a0307a68f2ea3c80a25019e80a9b1e2605d5c13350444a0333066a603630f9d83f27d8c260a0ea5a7e319d87e6339250b40a479f91e3d3ab18187d9fbc088d88f4d15cbe22c61c86cac0fce58c0f8cd8cec109298c0f098f0e407c44e4d48a122473904825391f111b9b5305cc305c4a8e099b0140d1b0141a2e14cf21e21258f1318c0b4f27e63390727e638f051361c9f8783963212523c3e9cba8fb382689b87377a0359c2e33b18bf31decdba80d198c62513c5cfe44ce044cc1a619fcdaf85a0d0140ddf86b289b0526c345c0f1bb184a0f1ad34427f1e079a068fcb54297fcea0c24a173f530fc660600c17318484e0c0318d2212135f3b10aca5aa158c050f8fcc6ae2e446534296a8575635f670b)))
(k 9 13 0xbc2e2995e23092d02f16454905e0365007624702b78922d82d1c49051715041690b328ba02905a45c4c4909a2e2604d1429826922f1675c705c4e4905c54178b13c2e0189c5e3a8b98d24dd2689e2f268b89a285e88c6131247a4d1702e120b898174905c4d17342f1a44c119784d943b0a649232f630ac09099f5a448a8d9a75491a44d145c2d441242c3e4e1388ec62e3a8dd270928e0613a900c29270b84a2617162685375c733544248b80c49270849a751b8985a29f8a2318ca49148f21a3ab1d882a27470ac3ae3b78dec60a060062b318d71e1c050d04eeaba3e078d413470f80c15dc9724e3a902052b2309e2f79136504929da8924eea40814ac1390e5ea68ec6138ec151da2966279956c4ec32b167d605e8fae34c8407d76a1745e7deb27756f0b67))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed2 : ClosedState 0 238 (0x200000000000000010000000040008004000000000000000000000000001, 0x40000100055d5548000000000000000000000000000) :=
(br 112
branch61
branch85)

set_option maxHeartbeats 2000000 in
theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro c hr hb h0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, true), (136, false), (116, false), (108, false), (104, false)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, false), (138, true), (170, true)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, false), (138, true), (170, false), (148, false), (172, true)]) closed2 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h

end OMA.Board238

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := OMA.Board238.result
