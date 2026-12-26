import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
def choices : Nat := 0xedecebeae9e8e7e6e5e4e3e2e1e0dfdedddcdbdad9d8d7d6d5d4d3d2d1cfcecdccc7c1a684807f7e7c7b7a78726f6e6d372827262321201f1e1d1c1b1a191817161514131211100f0e0d0c0b0a09080706050403020100d0c9cbc825b42bbb22c6242ac52fca2d3529bfbd2cc431c3aab92e32333a8c8a343dc2393638bc3cb6b3a8b73bbe30c0adbab53fb2b841a5b1ae978e8699a445a03e4b4344689f7196acabb0af82469e4c9c7653488f4ea9a1424774515057564aa39b92819d404da77d6a88496098696c87a25b8393655f545261588d70629485895a90669591638b9a756459734f6777555c796b5d5e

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
private theorem branch0 : ClosedState 0 238 (0x200000000000000000000000040020005000008000000000000000000001, 0x2011dd048201000000000000000000000000) :=
(br 118
(br 119
(k 8 11 0x2190829c276eb41d348e604d1d389cbdbc098166f4609806091d09c15bc050584c42eb163791a3e428dc0504caeb45f510167016131fd2c2f4e88da38b1d2b43a8487c1fa42ba09875441d07c84155c178885e260b0d2221784416fe02a555d8b1542a962ab78e84846d990c4c7ddc488dde4912f1b42c51158da750875a5637790ad2bf30b011bc00cdab8972f21a6e9c21ab404431175004dc1786e5cad6f2b03fa245446e73b11e8a2731b770907)
(br 84
(k 8 13 0x851f05e630cd5d180280858751ace0e97e0bd8c9c561e05026560e93bc90a18c638b85a73684b31891638bdd271f01fad51d380fad2b096f0121fad24cbc26078aa32fe0c84cb53f879260f1f631167f31f3809a71be0954751409c3dfc3724c4e37170748606f20b1bca12b22e4c241c09bf9e4161589c850b0f1230a48b9848058557486759163a609d62b86c70a271f77)
(k 9 15 0x1dfc39691a4756a3b9d40e2203c72ee0703dbc5477055bc7c0884dbcea0762cd21928abd18d27f5a86e0f1d144732f2c4246915ce65e091d03a5e69271143b6a221bca22f0f00c768c09c0bd63a13908e47df4a50183c821a43dbc6f1bc8a1e039f504744122da906691dc0f421ddcc4e575d37914753795c397703ca8d2288d21d27e70748b6a24c1cde77097d111dc57f703a63571dd441d22d8c9dbc1c8755d146f1450aea1d5bd5cc11c9d5de54b13a962ee2b945b431945bc9df47e440104e8c1387807228784c04378784e8dfc6901c1421132d5144407079262115898a96625915fc1646851276f1bc8a4b770f0987505211f5f07c5189c581d15424040fa30244425878a2223e044262dbc51c283e696d1a4dc116f41016021550a021109070d20b6d1bc7ddc09ba8088eae94628c244475ae9447df5bc348785d110a87c85040e814442a0e1c83969110745408ae9447ddf1c130de8277691040e03bb8580f0ea0da8b505a08930907025dcde2222dd48277074ea25c4efb82410283bee93b18eea2de3f2236072ee07a101607411d02c4e339140b07a10e8080b1c875048b4608504ee4681c038e5cddcbc1d19c1c2c1220914cf6a22378828d2b4421d13b7be8728a29ceb5a009bc9d9c27771f43)))
(br 136
(br 119
(k 8 15 0x44791d0697f0eb6859d67555848ab2f155d675091d42c0b1e475442108474668c7d3494e6902848d2230b0178269d752c1e40da499230b20c094b3488bf84627409058dde88c69178252d74235e91e96a20482c645ed6a3cfa0a3a03f4461575c750b29ceb373a8487d74a1050246484043700a5e029b42cc41d03adaa228bc86d1d1b46e0a0ea885808462f4583fa3a8baee36569e6220882938ea5685f5d51370109070166e09d4e08bbc88d20385b6988aa0b1d4de8c2375c847c05b687c3a9bd1a886d310513)
(br 98
(k 8 14 0xa8930911072d22f048aa25914467c041c8581c97f3e3638c6e4cefda09f9c279fab0028dc99dc1c24448b38c8c0a60a7c4a263e27eac9f00b56e3930901910721715024239f1124c15771f0eb050929c42111f01c42499d4467c061422838074b032cc8a49918460e26028a7e71308aee72d238c449108898f88322b18e4230d92c8a0e08e4c045748c1c4e7c1c91e260112e88229104b2227c608d3e2608c6ddc1d50a080a0d93e46261d07ed0b6d)
(br 154
(k 9 14 0x51954dc43d397e0f9383e9fa71101202aade00517d8488856ae8595a1202378dec1011745d75171f8512c26104dc223a8983c7712d04e5a441144046ea30b02d4eed29e147c1304c1e7db4190287c1f284142c0b0652c0b1f7f0649608828a7088b946163ec6234de2e7582a0165df4440404be8122f55371d27c4f8a804229617824740108828393208ae9d601424455475deafc1f05cc8e8a318ca205112f09717d9260a221212fac7df43c148a85112b78f81f4f8644ade0c894de8c1f0967c2514a8c2db44f8c7d02c743703c1f136f469b40e68e34db7a4a045f43483a12237a0a058961f7f08c3c150883807d1aa8110f15044121f7d038eae8aa0a87e14bf0a5dc440983c72d21f6d51072961d19c70e400c941c72161c84c131cb481d038ba2313250b00e13259f6d10472348bc5c0283848889f4baea14e70dc696d0b4fa880e97016b424041d088ea2e3a9fd6616318eea272129b49f6f131f91)
(br 161
(k 8 13 0x3497c0f03c2f450283848124b00e0f094505c120a46114ded203d4205e92f18e1e123a1486e2905e1edfce9f38d5615a9bc7f30f0141c249c0873c838e8183a45397f0724e078e475a4119ccfb688f12f4825912703c9293c89228d6d392344e09b215f1cd0b6878f8c618c6514e3208e86d0963474e42f049b46d89e2d1ec607db57c118bd741d51c70fa303c030381474050f80a3bd6539143a538fbf8320f0460fd05371b65e51064a21549c165c050f80a120fd01e12368fa7e6c444f82514a74989c518f03f413a28766c1fe045143b9a18fa45d8f03f536516d15a120264e5c16443f888840e4d878d208cf8a20f1f6d0466e9338c07ab27055f01)
(k 9 13 0x9309472da0581c45349c80b039a4464a2604889387f8334816698b30d44129ca2c3c904e5a49c390b8240727110e401c7945fc11c5872072640e3c2c459cb4b68e81d70c4ec61d1717f866d08b7925273923ca26927c8c4c9770c166db3131f04c09bf8f81f13038160f04afe26076d2304c1e098a8263e3f8d226099fd140e224e1743cf3235bc22059fc8c4e8d7c05838071d01c8c6f1d4249c441e40dfcd2da032de2e049a43c5409bf8545d211f05e8ebc864dc510f08c32379b46ea2274602c0b070305c12223c9a4160281d8f118992b683a174dc4b8f510163a32288dd268f05010046f1308f31c1d394e251704b6627821b4042c28b788c6f028b82c6089ecc4dd47e44111fc1c231460109a17581c3c5085844211e6cc059e6cc434203918082875a30a8fe51856640e462600a17b31108417b30b043420bd4767d61e131f5f95)))))
(br 100
(k 9 15 0xbc144421908f805270e8a214404220a5e15894ad1293874733749ca25e3ede02c9b2449ed4841e85ad4740f0e85eb5117d410726f12272f20d92262823a0823a46f3b481be3399786216719cc261db51101b1320b981589afc6836de2a096b41bc8a08511d3c8bdbcf4a74987af31aa73225617c4d5a48b9928be014840de689c8ba84a146449c2712944f43989f7413251b6f1f8b09c6210c544318808863f5a04e6c7dad210638f6b47dbc9b1bd44fa1ba956a864795ade7af21e93662823a568b53fa857d44bd9c1ed684e7909c7e4c111e8132a9ebc81e9bc5da827391f1d07d5a1e9b83db11ce2cde4e5e8a4882b0f29d1a01f2e722267a09d2c3a48a344c040509474138e8083d1d218a82a0104e962e9bc748a2294566267afef21b89cde914d9441d06c6226469bd0c54bc8d09c4ae6371aaf2731ccc44a7a528569305010b07)
(br 145
(k 9 15 0xe45689727159787b783e0f86d1d26c7e446d51be9061d1b3902c0fd08be6ca363142367d2b0f07c4a07cac344c15be8565e0f9221236068563626de0281f833907c690f8689bac580fad4e40fbe82bad3d0f8d0441a3d3700afa310680b381127458225e0283b16160d8a14ca2c6c8b311d1a4fa2f4548546d18465d0ce431a86d4850b1425eb57d0150a4d97ad43722e6c1151c2858d87a081302d08740d89874a10525c0dcbaea18884dd08987408cba18a9221a09474110e98f424b81a18863119c043d25050bc973380868584e12c8a4c430a12197938dca193051106ead036aa4e0a020e90c1d219781e2865d0e4c1b08ab40454251542215c88d85645811f348cb9397871cbcd8432bad0122cad01370d090c4ad2b66c6c251889b12ae8d8983600a3cad25a1182d50127439f07)
(br 154
(k 9 15 0x1f2fc05270904e121f0ac4e5e1ede07d6b422f2fc1f5a92d18b5a117c881d1f9316b4236d182a7351978783e15a44bca318c4a2b1f0967c4dbc519223e02d223f660f8912442c7d74ac4dd62c9916afa13cba58bfb58b02c419a444e64c1d0ad6622ce4742c4c9f4ded413d09f45d2458c8d488ec59787a0822230d37a414c8229920d0858f573468f8465e2f5444e2842c391fc312f431a509b82a82c26442a3784660b7c88f97878910f1c81e03f22e673861c85448b98730a3e3988cb8036d089bc98ba14516c6239924403376907a1e311827a4a044c50a1e845ce4c2140f2301ccb69b8586218868de73152f10a42b9c98b312a142cc57ea16751cb9e18dea227911f137705123c9e660c97003324e9646856021a2cc47325d130c4de2197472030779dcc310d09c136f073e6e603f8ce71a2a258572e730972e4e25a89e978232ed98972715d0824c4576cc3d0093212aed99191e5da1130ba5481684ac34a904aff33066781a011309c0c0089482a25d0bb4f9b424d9064e00f5494419c895def4742709f8cad8d2447a7189c049b13a4c465d0c2c930a1a70f02c88f3551dc558b910d097ed4b0e9e61e2a138ada7015d41d0290c9fcca70862fb379381a1d21bbc88a9831dd2e865090c1e550593113cdc624c57a6074864e2bf3970ac4ede02125ea8409c0401468a97e54f3209ca37e871cc4e3d11a722a1449c06652c271e854ad245449b4b9380a1815631448c991187311b35d23cba51a1054026f43139f07)
(br 73
(k 8 13 0x28c271594e277d6f055dc3d26cee6d93bea29461b4f43c3e978512f016f05e1e188461782be80a285e1787bb8e81ea29b83a2b0ac348b5a379d46ed1834ac188a8621aee09c6e7a1bd1a297898758b16623130e432131d77064c6368067aa3dd0f4221780988270f175fc05118e98df5164c22d9a7c5e1509b17bea283197a58a938129f13e4e95ad04c9b3193c98931b80a4efa310a80a931b8094b0258e9cf4be849f08a5889c020a129f9308a0509188547a5e46128a2021e8620216008482a3d2f1d0126e28808991d50aceb415b78dc3bc8988fa2359a845d4b092f0d07)
(br 172
(k 9 15 0x2d47b163e8544b3d410e63eee1e83931acc44271f7d4501a1446e1a96f21f705142760842c68a9e88d1b9e9b4020bddc8b7a2093be8786d5a99cfb1a468dddcdd1cdb56a258226d8b3ea084e13bea2873112c47cdaef2231d9c237743004c4e4741f0682a1f07c34398f836d40f129ec684306c68c62183f44602ce0ddb45a87894027a0cf3e02628a0e87a1c8e9b8621502345c8b98f97bb8980fc6c58720f22c75041d07d8c0622fd63119f09c2f019e85e097d0f0bc019e86222019f130da017d2184e62728a0983c620623f626d04c167b0a03c91392307d230a031223d07c88b9bbc98127302402d0c1a67b113b98880ea865e9ca212e2c9cf4430bf8617816865fb111041b1431513f5a736d0daf21a2b6843a0f129ec68860e80f0740df5fc16da078865e219042c122204c3c6d030961d0320bc8ce413dc3cbcf73683a820992859e8796398ea9d50b03af2112f01d07c9e9282434dc0f1c872058450998cfd0888263688d0c540f09a1407844160f9730169fa1ad3d044126d044830b079e93c98627d0cf5a510d074be099e86f89c765d0c56cb8a2fe1af204c510dcb2165cf3e30561a56a1b3859d6ab17c1be6e3338492622be88a13312844627439f0107)
(k 7 10 0x4a882453d28d6a2750be8777d0c4e406bc8a2960509c7a3145011d22c021d0ba2b0d0c4010d670c516b4a33a81ace7718d425d452f131fc1e475f48602cdc621b9286d6862338693e8621938fa0ea183a47bf86a88086e770a879373d10c2a4b9e9382a3d1d0dc621a5e0e0c41d3d8b1dc8a07c22e6011140e7b423e8fa8b465e10dcc3d8b2793))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch14 : ClosedState 0 238 (0x200000000000000000000000040020005000000000000000000000000001, 0x2011dd048201008000000000000000000000) :=
(br 150
(br 118
(k 8 14 0x68562628824132b0f004572281c441a0a044e451858a5043977430240e00828770901cee561e03914ae039e4dc5672960862306007b151bc88622728a008437908d189817ab4f445848d85e86220a04c042d028486ba8960041496fa04d06ea411b0728a2b4059d0c64218884c430d014f2288648622038aef2966e10c3438e9cea128a17a0ed80e8387a2d06bcbf8260f068592e572f19cae588f514266c038780b07b381c34ac0986c54228497c36048bd0c442b04424f42b02c08d5878486bb8182208a1e147a0f51ace412345f0957a700a82518112dad450a2be02944b4050d576d02c2d098fa2d219cbc85710ae8e4a20d8f41416a299d0c4435a1c18860b10c845a130d750867a4292e51ab09771f)
(br 136
(k 9 15 0x14272284441150808280a006151a723e318c602070943c80a8cdce52c4b1b422061f0f0062201a2837110066e020a048147f8c07c164a26095dc3f420f83e7227d7426320c8da3e5987dd414445d1dc4a06128f8780a0f024dc439c83e1e4a963603942721e404140308c644c539b44401a1684e43c92898f8095e6840c598879c79851f0f0791103028d60234a841f7f044f21f6b39264d61e0a8041d2c00c4496018791812b09b43c1291898f8030f8784c9747ba0243b81d08881f46078960f6d05e6e0a022881436ee944e41e3efabe1281401888da1b61c952ce4508440c3e2612ce40187c944c6c1b47cea2236a580988f200d427222128987d110182836a326c6925030f234251cb68722885c2836a8814048d369cbc8099b0da72c600614857502db544446f53885511cb680637c292878f81187ce413361c9769b0f018020a6e0543c3e4a965a1d4690587db4040aa5816751f850a73a8f8083c24042023eda0f8da05c280c79d4144b0ead62e9ac1484088a80ceb0b1d190d)
(br 94
(k 8 13 0x10806958f8bca2088561aea5a025ce53e860d791d0ea43370be1aa22736089e403029e8c4030d00a1f06b59689f9b0282d756b1300c02d38ac7c8306435d486b59c31cdab41cab4c4740198c0343ad2d00c1175024dc979b2f4521c262f878561a1b1621e1cc382b0d0ac3e5d845100caa3ab5d6856750acf45f158683901cba1cdbc82647a18851c89ba856419c81858a20ea8b36871444d0c79106285e50e6c0c9b4b399f07)
(k 9 15 0x780b672d02c1c2d458ea0e5fd2c1f0c0f066d8a8444b14b189c8e81e0f23e4bb1509c9680892ce47421a58a8344115894f41e5c00c3e5a1301a26eace3a8741e13450ea2b03006ce6200c34941c518984a1e3a9c8ea089041e03e68e14a3079285942430e83e958684a7a1e10dacb46b28e2c4c7e36b4128f814750853a88c6a0807e865c75dce41f00f92c6c5b790a8d4107c39048464a0ac7e365ddc3c6f3b898062b03c967200c3c941ca584a2b037f10c1306ba83692898442b0d030b0526d399c8967c1c6c28c441d445471a8207e362c12e5ae7368a00c22c230b9bb9c8821cc7b368a0f8519dadeab1f8d8b20958de12d842406818390ac0d847dcddc3c08835d456ad07c0d75a30f5468a771314e773a9040f66cef4e068639a34ee46984731b11052962a72068f4140f0961e13150167531018695839780a1dd0c7420a5872285e422068a01836960a5a0282510c745e82394b015d43f8548a218ebc877431103070941e41c362298ed4941b22d1ba8751b228c845039de841b218374f063b81c8a2206260857c21088140e7a2b537324da2968ee360b59cee16a087a0e3b82f3d16cd88237ce9602914072d5062c2d6706dbc1e838845e1b77030f37))))
(br 159
(br 99
(k 9 17 0x5f0f013c1850b15a2e0f17d82267a4a058c70b933d49b0b0a879583606e147b739b2458c212b3904e5e1fc5a4b0f1b144210d8bc9c5ca72889e2421024bc049591a4a3606c944c2f9581413074267a4a2e29c240b1316de2350c8d2101a421e096344c098e6fcbc4780561271d2b4a227130ac840421216fc429e9591a6f2507b391bc146f251d270bc4e2b12a88b81eb7d695a51bf0e49e259c009bc110b42db46f0440401044025a1309b7d2d0f05b6afa894e168422d27498bb4ebe044df4e93891f41098cbaf64e0866e9c5f2ec98784806153783cb084a1c2a8d0be1bad16b7879366f132140556752da3686e145f2e98e3454b1c6c5adf32164a1bc5c2f908084280af888954cd98842c14a71283afa65968a29b09df413cd96bd8233e8b66e34e55c0183716560ac4a421461491090c30b8d48928d8614884978be1522cae4c378bec2110917cfa628d92ab878152100d164b8e7228d1d1b04ef611b0a445f11a45cc398888e34bc8510cd51b739308ca212a35f436ae7221886be0d836031673216ae4a15c4a161517c861b7339130032743006150f1bc21031109023569139897715d827f31805c105e7c740baf85f128bcf968171d0791d49b984dc9818884d8ecb89caf0f22448f213c38c623268622c2f26575f027498957c0c335ec9c093989b44d593605dccbc46f60726225a728a28c576f2515846cbaccadac3b8df4e865382c2111058941)
(br 93
(br 116
(k 8 12 0x3872091287cb87d39049524a4e098341c94827ab091100e559cb980e229c811cf4b89c3c2584bc04878d21c858980b04cd80b9b0da8968035e545fc0d090703c2655888a91681c2434bcdc0597cdc174bd140d0b1b82a2e868443c2405d1b6d130b1b43c94368785e1b06d366226038225e8a72ae00e228a088c2921e0245e97111ba18371522cf4ac731b836ae09b28ab3d81f2e622732602c266e430161a1e879581a308581a1e25851b10f0cad62d03a2857df2911090e61e11898862d453989)
(br 121
(k 9 14 0x3703c370d8f06e5e9f1e45e1e008dc3426be4b92e8f2b52f26924dcf83c808972f119b0b83493138bc219f135f1623111093ad13a48bc4c9b11292bdad1267a24d84979b448897a2d3a18150f0c21b972b8884495c45169c078a9562254869b81ea2bc86e15a90169115cdea43415c36a430a4d38784517f9221b0b55ea457df112715c17d5443892b88a297aa709362be1f261217c3c2606f37528a63a9d521166c178f1149de437d51d062fe13a482e1b04c8a4f3eda2f83d52116f44e0748a4e5af2020c71c311b20d52430f32e9f1d2b45e9b2ba2939064fa242f5745931139114b104ecc3745a9124a90b4f8c713548c72721bcb08e82603af22e17ca76a8589abbf836174906c79179f6d07f374b29c3c542fb08a997048d8fe6e1a4a3c87925f56543cad0a2d72a310d2b)
(k 9 15 0x995a138e884045e0723a4e2e0749cad2b890028e4049cd60e49c4a2e3a01b5a5712f2028025a1695a4204813163609c6e121f49c14bc3c12c58981ea8e9c2400978280f65cbc6ead052703c0b2b43d9cae25bc06808da160783a0d0b8f0bc0b4341e6ef2be0741b120f07b077ce6c3c9c11548ba5f51bc9bcdc2f87c984826079463afa09c3cb4131382736621463afa34936a228a596bc9c80a9b5a416b6858a96129c54243c5d2fa3cd21b6642c4c03c26362d0b6f02e394b254747d2f87bc9283a0f1c89d2625002be4397d85a43793a4cbc1ba4d940f0d090c41a2cc6c47895b4c41b3216009665532ca8551c8ebe81e1af20aae12cb443158b83ea18e816242b96829c6e5cb4ac7d0bd6a360ae446e7a0a1e8226cbd2ac9c490c0bc3f37a650b332cdc49672622556b09c43890c55c870e65e093d8880fda5d0c7b2745bcc99c83c8b928aa890bcdc144989c448315d069313888fa0ff84fbaf32226c44c4e4741d4995cad5a802139e86e3d552f050bc4e57136dd0be55ed7c9b4984e5ead2b989c8996a5397926568af366e120b84e264a1ee9c048737b2f932557a4e220be6d262779392d45)))
(br 75
(br 101
(k 6 9 0x2c08c698896452d1e4a32f0c42d5ce42b858ac3d2b8285a721e0567b1a0f6341539790722a3d2f086392349474110bcf4142c1c6f0ac7202db4146c0b08a8d0c452d89)
(br 121
(k 8 12 0x9317a364a0357c611e8291b0b55db4944c56a5d0c56098b57c0d8c6512d4b0ef2e9f1d0ac29a70d09034570b0343a6e4a2a1b8da5686cf42cc12f95a274904c34271ad7de42758acc2c043718522893d1543d7901224ae48b8cdeaa13a4c6c441a120a01a3d5f17dfc1e83414bcdc1b1386e4b8d897615725022360d0529014be1682b289bafbc80852149bc441b0acb4040118c44e3379e87d0d889c66f3d050364a1aaa1e8347b3080af848785e4f84e1f365712c6b1d25c057d0f0767c6c6b4fa186d371e4221dcdcaeda520bc363a2b8e0742c2bbe874dc539dc244644ad178da1504e1e03366b12c8a00beabaf8270902b2e5e0dcf8019715c8c3c53afc4e46bbcba7c74048889b492c536124608978379b27452d39)
(k 9 15 0xdc2400e0814bc3c6cbf034fa6e03ca7eb6f4d6860085ead8d31391d0140941fa05ad6110dac4c028e50c130786c4b385a0daa30b251301600afa88c260948f2de06c5b66164a154cb9602c6c5a3e8b57ecc1b9bc6c32de88c271d7d0de22012dc1090f12c1d25be8a22325968a7613689c110131011a70464c4a622d00546fb1a03a96fa2596bc9c8720101e120b02dbc6c5f0046e0965c270472fa09868220b098e4c4155c1303d5f159b822068f57c07e6f43db31acac2c243c2ba4e0c11b6812221e3285e46260bcae1b9726cae4b8d8a21bc38502c2df53cb58a517c9f44474e5dc49a244480462aac656ad45e260a2250c4b89caf0e0464cee123b9bc8827135f074273b978090108c985e008484a7761573101fa6b06f6a6d0097a22465a1a4dc2baf8c4a47b0ae89117709a73945)))
(br 129
(k 9 15 0x7454820b8ae6e0a15d140a722b872ee1ca28981b410f212ae1e06c741b13036243904c1e4a3c82ab81e22898731204c1e365f014355f7ca41dcf27206c6272823a21cf2728a1b8e4141282dbc6905ab872ee438e5144c41132ae411b0748b7f7d0f01b84ab878ee261b0a06814793780a821e3b9144cf40ea09128a1cbb80a3903c21078684ab9267d072ae6208415121315c3c35ec8715c141e4397c4c130d0e45f603c35e4fa0c4e5141d06c3c875a9ca0c281d9f1dc8a261e42e3a1305024f2670f03d04f45fe1586f1700828ae8915c3c244382644be1de1d261331390e4120288a732a09af83afa022720557310ae1e130d7b1040a19c82920b126ae121e3b898459524d7c771b21c2262730a0ba4d12025bc2b6702e0a2b410f1dc4cf7d49f22442820aa12ae5a8b8281b87258ae0a0c59c4d86cc55c2b9890a0b048d815da4c413ea22ee3a720160da246e12df163e95a421c8ae259c6b10a087929095bc3912858557d068226f1b09570f0a2ce0e5a4391285ab80b2502ce5dc054513c7)
(br 63
(k 9 15 0x73101d6117cf41c942c128e84c1304d9c308627a4a0e173e03ace2e448ee5a1a128441b9286838a84315c488642229682f4507410dc3c8e97e2ba25dda4543c85a826e5e8ae8915770b015573781c5c6f3b869153eab81cdd7c374483613a44bd1206e8cddbc110448c1d108215f608462a5aba06d466ea2ae0ba42161682242be12cb455dc240dc7a0b8b8d0162e1b6f016c26d0dc5a6f3c8aab8210b15c55dc149bd546f1baf8927f14ec3322a0e4a0d86f218b2259c10af8f216108de5a2aee349acb505908b504068f27ad60e561e168ae2d693586d2923d466e168a8e8ae77208860e359a52c8d12e9b313eab8a56afa812faee03177d50b26c4f3e0e3a221886c084bd040897a4ddd0c08222d6ae96428dc2f1445d9c1b25c8f9b315703498fa91a17aaa502c6b618f771d870245e0386eda1bd1803cd9b86d1216ab8acc80e6ade8134ed62b946d58d0222ad57704efa2d791d0f27d671455c0745614460488bb85a82d21e09d1ace1886d5c6136bb86e0774fa3cc475842c1c4ce404212ae04a28886f2b8784c0bc3c2ede044bd5c857c0dc44243104a281e0943c25bd54174481b8897908366b0b5371106e227a421e8204e2e6f14a495a0bb78a456a189cdde405c9cf40f209b978382e890bc479b8ebc81279570370f6d08a08da13888da2f37073905)
(k 8 12 0xbce42e89412259c2d0b4a32b4172f1193394501604d3d69440bf45a220d970032e00a8c78ac2f4b872098ad6c983813152082a1785e1b06e4e5ca22272ee078ac0387848411d05022ae450441c8272078ac01d7c5a1e1200474141680ebe1e0526c1d2293889123eabc39cbd81e1b8291a413901eee5a0e5fc150784a7c1c0501ce624393c80a4ba3ce5a41c808542212af0a0740e2a05c740e2b4105682070f03c411d053d00e03888b4545a8ba0803cd8acee121e05c744115d543c140115c54570bd14442fa702e1b1d054d2af1e2b39f54b))))))
(br 60
(br 177
(br 116
(k 7 11 0x258a8832285e860622034544a128862206260755c1b15d2c542b928180ecb89d84910a8730325b09782b260a8346f1157090f084099149c431d6103e4c8320c4c1a5b422fa1e195a45e186a422123a360e99c4a41ba8da11030748acaae720441a1e4101a1e08c8a2294848881843228882645653989)
(br 136
(k 8 14 0xc1307b48031d328340d01790067c018693e175189837a30692c3d7d44030b83a0e06d940dcf818980a8db4879281b06cfb3f0e3ebc8442f34a7cf22600c45141d13e3a37061288a79179a40cca1e21db4520102abe0a875e4913d43a370e3fd03a365f044b70411af9f45a21c94878f1b8d09cbe7d454b3909c3a0d03c720197374033aca875953e93879031d0072aca04c0c35a41bc524e223e952112d012f0503a08808360e1a06c5a0e9141c467c0d0caa34507434dc0d00f2a3a4511030ca0d370340da901194271ac42070d75110508cca088e83706418ea0311450444e2fa1c7fa1697f045f454b391f52e3ecd86f110e92e15089385a025e1941b762a4de8c0d01510cb0a1b806a437e38de9765111b0f09)
(br 121
(k 9 14 0x961326c3c920298313399f10c4b219c89643091106306130bd2c4fcd8391ba58448d132f430e422248249f11830782b12cb897392f04424119f4b0bd3e26362a1890c83258d8258d837064339044b321bc8290a07cb8ce6e136203dfc16bfbc9361b1be24241325cfa8808179690636720123658978a89b9725cbce431ec66e7d0c4310ca2088d8a93e4fa5c6c21cf979362f6727d44e52c511789f431c895512c50de4454a8883167839b06ece0d99ec4a24a063a2882a094a2fe2f849b8863c9582a120336158942b12bf84a920880ca90f091b024b30f0ac92288481c48683780c442a5e9f05e4f8ba1af8820d2a43c26560ba252e490a46f112f050b443a58d88a971060692c205526019b17c5c43897917c29971f514bc26c8af2865490e0c0761c5c36973e724b884219312c1e11034ce6e0543c23260850c066c870680da90f27d2e6f111b0927)
(k 8 13 0xb93c9a24146b168681b2d0d22f004c111091b0f03a2f050bc3c5c138025e0a138bc3e25bc2d20c96722d4ca0a2e418220b120e46c9925968391132be87a081a410285a10e5c97611d0b4791d3712c3c818d6963a5e7209f1ccda18c41a3a2d01074052f0146f3c8e938b8111d0b45f110d2081a04888276f010509cca16809cc4b386b0e9b8462d4b43a6e271718c0f0180665391d05c1d0249c0307da9b96cd83a4b808721c80c440e5a40c742d011ae8ec4048e66c349c8b93c98226d026d443010243904b9872050040605093701e12219cd1d8c48052d0983c0f028e474130243c0ebc83c96724e048123997089399b49b981205370243904cd85c9c449f048c2339b89ce41105012f45))))
(br 186
(k 9 14 0x1c802251e4e474010500479151301c310d9cc186f6d0de8c13838ae5a021e0745a070ac4c540a12836892b84878683604c4809897708c071b01d1213679b26c131b511444a4f81b1d69390361e0d0957bf0728a0a8996a0a0384c34392285a070d0ac038093eb517511c89816fdd411228342b8ac544c2b8a8124511378ae45171444a00834241c3c114445d12210055c1411228341715898b5174495c15d4450680e890055c142d069fd3e2601cdc2b828080d0705a02ae121f5366049041d9f0ac79069289815379288a145ac112357090f02efe228482331c5c4c0d8885c75a4e4210083a10da8b8694193002d208a44690d095705650020d9cab8731218ce42700c9873128a0c6209093c984f12570500434050dd04068085c5441d486b0db4a7e1cf24f889c8e826e4c9d147f571319)
(br 195
(br 117
(k 8 13 0x68c63a258344b0681bf8bc1509c14255c088c4150d670223a8a21d2c04e5e0afa1b11054c20a97824355c0415054748a3381b1d570bd14442f15cdc576f0517022ce570bc3a8a02202ce0e8bd140957052d546650e845b511418920c964b8e83a09df43fc38da5ab8368305e1b111d771064b8709c86f202e46277d0bd0c4514e40aa18c41d3f8465e1b570af1e6315c8c632f4513)
(br 129
(k 7 11 0x1b03e24498843ad2b54102e3a06898821306c4b3863028ea283a0189827261c822390989770c68a01ca89629d2c3a060ea0851090f0246b31b482be8221306387394b0d63ea584878d803078481269050d57)
(br 93
(k 9 15 0x26c1b390cf362281c5d265704d063e81c3c6c9457050361e0386958822242e3ace7719c371c8361e4a9f5720c1a1d075101d125719caf362b9c842570500e7d0f069581d4105d9c897703c1a8327c755c830e83a8dd80f4105c1106c4b380f0997a4c0bc3c3625dc0d9299c25419121a1d510726c7351c4a2a48fe6b14457038dbe8890915c8a5f2a1441cce12ab8b94e1d078ae778901b360e2b9c8ae0a4485e1b072b0fa3a34968ba4fbeab90e1d0751bb4b0844b838d826016703a8a4100d0925c946c1ec40f1ca4c2a86c4bb936390464f8ec78fe69048d928460d05570ae7206c1aae1e13054de0905c940f06f38e47401106362a1d124121a0ea3320117d1d4100553ef3360217448e8d65ace06c27260883625dc3916a2801b114411971b1ac4b08be8e8896b0d822372f0d0743)
(k 9 14 0x130e9e4135d01c1d398303afa01c2407391b06cb43c070144c050f0d04c3a09bc826ba03c18671189868391d418fa39690f0ff8137901e0c0db781c3c0a898121e1bce228113ca0ce474890501c0a1a208362f770e46b0684ab81a0e1e01c14088e9c80937bb81c3e441c8e91477038784e0b261882a397704672ae4503c0f2d0a202250d0713bf014173b883130771b4984888341c5417410543a1441b97072285e9751c9926890d72e36ee227202e04c4b385a8a0b8bc1c140b838a8159303a08972482a112f4f8384aee738e1688a4189054ee260b42f31c4a2912088dbb9c81d79418349b3587fc26c543af22242444150dbf07a94317c07078485a0f050ae2a3ea3c74e41d014b428812362a0e028ac09510f1445e1b478ace43fe078ac0f090b4140703afaae722080a2e890940a209dcaea22b0f0a2ae720e46c1b7f0862a392f10c39519f070ffe3806ab87f0d1d10c1c542d03a085a0a15c0ed66906c5ac61e2280493888386b3f8d8b48708beab9c8bfc0a21aae1d034b45407411e49f2280e452711224275715c0e363187391fc5115b489b510941d08a88ac6df40896a691d7d01c69571b1a4b58c3c571f4b47d1d05e74b))))
(br 117
(k 8 12 0x2282581bf896412f1443612ae0c41a451d1f43a45418117d0bf636963f8245e1aae020bc420a6709c27930dc751411075e445029788a1d9f57170843a0ea18511d02ab8462f3f8ca2b8bc45ac23338bc7516240890a24772bc181718b391a1b570861b11771d0363a0c47512ce0837e363f9adf55d2c17888932b93c89266209e4d0d14e4431880191862cf362709c11accd60622012f45039453cbf8062cc8a0622152f5713)
(k 9 15 0x7057890d7660e061a01898b3258386eae1e00296ae15c5d1b4b0708a075955c4445418871b4b079f0369b2893696ae2281b111d068220db30a2ae1b4b070d223046cd147703868ae9b4b890306c9344a284554d984e06d98192c1c28c4bb808b28da6c11d98d6ca2f97e03114b51570f09106261f5a42683082d623038ed48d2130f2ae1f4441c7427119361dcbdad12928a063391200da44c3aee348755c1d2ba2b280e8d8380e0ebe8d65ace47846277d5719c4dbe9ac691040f0e1b806a6fd5d452ce41cc48d60e0383700968d60e061a09752362346c657d4112c2f4981b1206ee035ac1c3c771d41c4cac0849c5c04e5a0db3070a2272d06b3c48ca211140e463492a217d2793034824503827b30688a02de008220d7328b397808806ccbc375104766656b039290e495110900938bc37517d0032e6eb4c7ab82811930173993034840ba08ebe8010b968720722213a5cd8085c74b506827110096876259c390490b939cc985e2c49c5c3384c4808d981811b1399b2d45074391300c11392f25e4c031cc4bb8120a834bc58848bcdc3902411391b06e4c1106814065c27c066c361789b110684c4a892e0065c9209950027501bd89309044065c01679b270743)))))
(br 177
(br 51
(k 9 16 0x2bb6912ee1e448650b0f4101c1e03816aeda01c349f1375011044b8f13e26ea2e0b40e1a2b8d2ea77135f51104068381a032e0986703818e80e1b5a22d1849a244442569681a7c9f27c2b620d0711b620d3b89af8ad3c82e160e3b898260e84c04130e8bcf9120442c1d06150c1d04511044767c041d109d4ee0ee1a3a8472632bb8ee936b24c7514440e240b0088a418d83658a292e7c4427c460c962a259dc743b818683801c4b7914ae06c1a0e57195166c3e86c44150707a4ba2cae22068b260885401c980348b9a5e24f4b30186bb87848028f02236ee0f34a9f1115e4c2c526f22f4306c699565771d00cca21a8d6a1d2c546b50e99655e45f18c3a6231968772f2b64c5a5ab1a18ee75328ea449cd472639bb81ca88a282915c0e770b28dd71c31946d2ea65074ee86f22602c1ddf4468a223bb98181b8f49b28789f1d1f59c0a914cf625e1b0541ad961c2aaf1e9672258342f0840c3c1b4495c170081ab50f03c2eccca22913160083c175a05abedb6826118582105c482e0e0b899e80b891c88a276a0d752b42e036b484071b01e162312c04016504c355e3c030e994650780c98285a9681c140183868063b8580e0b019e8ce41b501683464192c542d0d60e2d030d036826749b2878ca750541eee07132b)
(br 42
(br 93
(k 9 15 0x11e7721c93111dc3c240383a8b26773903af20e84c34930f0500e1a069dc82070f2b0729557012314acd8380b1c875e414328455cee071301c18ab8369307111dc248d8389c18773c9041d7dc10caf20446c1e543c1b44912ce0981f12ee1dc240aae144dcee1b929aa560e1a1695c1cbc89339111d0e41e7924c72225e8a0ff046650508c2a652e8996a6522875e4038365739878302c1511af86d428d8165a11a8d6abfaa00a8c2a37b2d396a650ebc87889014b43a1605a1c1c87131dc0e038144baa2b8b43af21e1b320e41c57038894e2d54656656b255a43c21168422d89194e4b515d943c1413eda4605a7cd2caae32bb81c4c8902cb4892b878ae26418ac1c3417044937b5701409029b895bc0b078e5e41b9c93e0d25071d044373b87926328755c948908c4c230b4743c15171c050980e39228720a13c701d12b50ebc8270620912ce25e6c971b0e8395a51ad4bd14440b0e84c4bcd86c31ad070d43)
(br 81
(k 8 12 0x1123906c39270701c72209ae2bb49c80f3e23060885a079f20ca30860e4eb57925d5aa30b49c44e5140b0ae72460b8dc953c98e796d3927112736a09ecc13be8ae63ae0dc5c62390432610c484e382e22c484e0e1149e4d0c44140b8d2724eb50dc73462bad42bb490d6a7204e860e022bd1bc8171c9380e022bd180e2b0600a8c860511130ad430712a220b02c5711890892b888dc241c141a40e6e4a01130d)
(k 9 14 0x1444e0e4f8b80e3917c5a1e5e0a84e7312028e55c673b8ee5a0086c1c77891040a089cabc2906110781e1a2f9f43909844c4570d07f8398903c72ae96419e4130d1143c1341805371c84de43b89868de06bc9048a1e0ff0728a051e44c1a0482cf21f32189f40f0d20c220d07c58f21891444398304c3475849e48a1e0ff1dd122083c72ae962ff856503409158784cad2b8280a0d21c4c1bdb42a4eb506879288a0d01c140b0361c4c0909c1a0a0597d0e130541af24a1f3201e4e2e1cc4a4c39570dc0517114e4451319c7d5722879280a130681a1e0590672438988a369e5bc3c9665942889c1c139c83cbc08a882a4e2e0284e73120781487395700e6e038b86e36c3ab92a5f38370b80a5a1cc4b380ec39cbb85a8a05e1c25088741a160b8a8ad1d15a2fb1273907045112f06c2c444bc9c1d042d02a3a41028ba241fc5e6e17150705197af9b94622888485e1b150f075121b9785e821383a6e0d8a838dac104e2262ae72960164c1d208421d051710624371bc6e075bc8a22120e8a8416b0e858782b92c38793b9285898824988312348c55eac832584e6c7906c62ae771d3965c7)))
(br 119
(k 7 11 0xea421d15279032d0b405570129c032d8900a772d01b8281b38168184bbc48018526c791d0900cea0aae1626cdc370096a2409169526e1a4dc5af2ae0d95b12538060aaede0123a024dcb6a41bab8570dd49681bb878ca032d416ea214dc3ab482ab8a90f0dc860625771310c0f0dc2b04808a82ea40c20a6e12ea079dc0dc187424a92501faaa92b02c3709430307)
(br 103
(k 8 15 0x7a2d1f45a3d5f048460b3216aad367d1122d67025dc823f839e8ae7718212fa3a048260a0f5dc0efe16ea869570b5dc8c2b9dc24723b3215d7c071dc0507dd3d13336128248241839e8d8772bae80b325a174b40fcb5bed9d494e791157c453cc28ee4103914f40d8b5cc7722af87d26cfa1d1b16b68ee455fe70f20216d190669150ec28bea701e54073bd8914f41fe48842be1e4042da3118be2a1d851e4be24de49149a269c2421053d990eebe4d8d8b40fc81c5afa2b8ed4818ae451041d45911bc0e44a16091d57015046c0315c091b6b112f2a9631240512bc9527922848ebe804c5b78791d672082689453d65)
(k 9 15 0xe47503016071c81c380e058dc72ea0a016ae05bb91594073b81898074500e5382ddc0c4d74179c82a0e01e7c8d3b81c7703d49c8e8250701d05143a904843a2d03807870840eea2e196ac071d390521cea2186e32c38e9c85a8296a4aea0741c6577399513c707312008c695270e4541c434f835ac41d0c77017cd8a183d49c8ae05f25d434a83818e8219684e1d07030c6225d6b50c0b4740c3b96b12ea866595394522437070dcb41c8b40c6b16d48a203431525a6703d8808ae6306e4ad6a1838867221b54b49c1cc48271bb382f37452db518c6337498e5943903872ca1c818e8285f114f45b52128251ca2da8054615814370b929e855d40e474ee1a4955c9c5751652c40b1c8549cb11d0e5dd0c4de40767c5d121061c2c0d8a80c4101a29224304c3838ae3b95cc44f838d8eaa921831abd498a281d4ac887703cd8ca3a031b218ca00c6c1c031d1a4fe018eab98c39c81dcc4e44a064fe3831390f40f4967c6c1c611ebb872519284a399f57a90271b07431383)))))
(br 51
(br 186
(k 9 16 0x260284c3af20ac120f06006440501c24f45a1e0384c1e1a0e5142d45db4893d050544c130d7500e0d1b4570b0f09f07011351093119f0685751ae81aee1e120b4d61e28c2e2a265608c2c17b503d121b4561e2e7a03db4040f4480e021a0b660770f098d8752d012b8da0444dd45c2b82eea5a118ae5a26bea23a8af263ba4c3c53b58461e418ea223b908ee1eba48a9c770f6389090741d1b1d4ee499dc742642230238b228e6ee57911d4ee571b1d4b58c1695dd4eea272008a76f3a80417120871c2d79170179175638d21d7939050b36b5d418b4723c8b8ba6b0f15a1ab51d46c17670c328c88dbb89958f8260f8421a0fc98a726d5a57111f890df12574987848d245098d20abb8e863338e6ee3e339dc4c8b2a15c6c3ce40b1ca2433c48783eb50d96ad66933872498ba363eee265606c3c261c8c413262294404108747c5c06808255c15949f4480200c9a2514328b804143905c720191174018315ceeb515e7c446c39008ee16623a1d4e42a2268cce570b0e4036a260d19)
(k 9 17 0x45a4161f894104263896701216828f92c86672f05c0187d46120847c16262c108b47c1f6301a650fb7828c632ae0e43ee603d12124484d0c1707486832583404659c110fa084312c6c442ea192c54830e52c74430d070a4023e8c91612af36225048a0b80b131607e2c1f1b0cab844c595d444503a18ae3336da22c5c051c8ce450122c0f9ce18fa8b51171d02ece05c75144c1f0163e2e0107c4b06808ca0d0f0584c142646c3c188a8c70e96724f83a830b19578f2240f97878108f8b89102a1b1a3e02a0b1cc68f97878360d7465f1a65138b00d2f0f0356a2f131445c13079941b12ce1c8ca4b0f03c5d12822192c048a83c0f030d072b01b3906cac7c0f9f5cc7d51d88210d90dce5c02b287e2d040783aa339028193e119c8f83900c7222463228ce50d1422a0c0c4b8da1838ca030041e2e98c447c0fb19c83e6505828092304c6c655e4c130781d43390724231898f81cca239cb888e9c839248250c1c04818121cc74e4563e1e0baca161742c72511f131b0e43925864062212c1c43390784c54430184c1e1a3787308b0a442437958992261468459173391f2f07c32328123f2e07cac32038361e12c2064241e089c839631f851040f0905422653904c16390435607c88832c20603626561092236723ee7260f80e0686c3c240306d948d1f3908a7232ae158e4394301c090f4b0e59400e862239450e44c1b0f0262d5502444340c5118c3a21122de1e17c3f22f9ac3aca21110917c2345391f8977))
(k 9 15 0x450684a261581a4a1e03db4021b82e1b4495c9c4444b781c3414450944c953e8ad692284cb43cb50091257110504c0e890dd7114870a8981409004146d0a928780e02a243c36644504414b5130b40907098681139228140151ad44c0709402261bae1c9141a0382837250b94672278e27d142d0d0996a11212362203868282615c4414890044c375ecc3900f3e3c9ca288902c5db414390ba8c0215130b4028483802261b32ea028347722898de1e1dc6c2e9303c16375707f88a050684c6f0f990e41200414170089af893057d15cc4890255c340502e26be04d5cc4890155c340749c5c1c93a8e2526088355c1fe119bc2e1095c16679dec934493e089c86339894516a2e1b8e55c7906e1223260a44868220dc94344c450e414260940a261b32ea08a1e120b88a0db78781628b789928ae1e4742736721bc4cac208222e131cb482f6a0de4c1b88ab8482e3b2804a7c455c010244624c70e42af233872ae5aa0888e87908822897d189ca2879369ba2475058b8043a8b8ae450108b261186c756b10c484888281082a8c3a8580ab86889a328c1605c9d46d244daba862ce1e4dc044de8c2d5c00c388b34938c4e5144c642443c821bc3c6f13771b02236750b5140405022088e48e6d14091c842048dc2bbc987211044b451046b5bc753796aa21bc745a4ece58ab4168293a28b89302d9b11753b848096708cc68a773908b5a06d5ade4e0b1220db4392445e1c0dc8825230885c110682b68a21b850b0ea5f5118ce40d15a517b24e144414040f009230e168e5d4911109571f))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed0 : ClosedState 0 238 (0x200000000000000000000000040020005000000000000000000000000001, 0x2011dd048201000000000000000000000000) :=
(br 87
branch0
branch14)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch49 : ClosedState 0 238 (0x200000000000000000010000100008104000000000000000000000000001, 0x144000000055d5448000000000000000000000000000) :=
(br 139
(br 148
(k 7 10 0xed4a8dcfc367250195bb0b381961148b7613b0ac0ab3db80e7a682b470053419530a6012b05c6466208fca61580e2bd8194108c238a250476610c152b0f23e0a69d80233038662095b580237199d86e08c64678a3b05f112b014729bb)
(k 9 15 0x270c233150560ba0b6a3811118a91cec099350cc6ec26a3a34209e9840788939db39420ec209edba696e4b32289324d2b01c2e337614cac3125094531295cc96e3d8040f3b2b4d0ac662c6d1d86c011db38649c2c33908665a0ec622e3209c52663357e82320657482860e144b4230b8c86620a18383891c645c19054cc1e3c4301c644a09e61cf4d139db3c08010728815172500f321182a0d2d03a6db89923db87910c184e530d1ec545c152be0cf20e3217ae038cc190b8cc30d2dba98323b4d09a561914ede2c0c4f49a762080e4700af89a11a789a82768601c8ea640c688213d1c1e9a76012b008d0d34ed1c0e0a876822e320c54c07cc99604ceee5c151f8041fc08b80f2395847813305c95b42313dac19094ad064d00a39487a2909e193d370fc99148644e22598648c16994fc5e04128a93c4315878461110c57828e9a76268fa234304d113b25204cc1d8a83c01de5351cac171593464c40c94c3c85854193b2502a324e2e05c642933078f1b4991880c9dc7e592876045ec253d859880e239de5a6856192cc0d190ed342e2eddfc0888eec412ad345d89c444c4d0f2b08c640983c33762044496345da2c6718889580902190663c52a98946c5c110442ea60885c941711e045288a054c5532856d6408888ca6ec0a864c62c1119734811927332946711cc420d2e5928016711c02621ee5a681917e993f8bf4416b2ba50664a620f61656414d8bb71f))
(br 133
(br 162
(k 9 17 0x2e0aa98944c9a1bb280223068a64d0991c0e29934057c01808466581004a401270bc029a7634854ca2311c349432af8aa2fb28693c81151f9984e0d1345464028080a15950dbbf358288c0101595a42145110047613995e4fc228d4a4a60085c6eca1e5ad34347f25fd04a8e0309a8e0711c82da46058cc1fc08b938aa154ac0a254100f0226149b47bdb9b4dd3454250dd34341f80c0e6e01854cc330fc5c94170c29a6e0acba201807058cc8cc4028581a32158ec320599818b86602c774a31030100c264100c7e038980e824601476822ea540c053f65810640a3b194dc65330a5032b294146637012906c820880d940b018982313329983f81058b9282a0706c01c64c5842c20859d81a65034376e6e1580e2a3f2acf61d8a6946e6105014d02c62018d6230283f7b030b3b2045231332a4191d81833030586677022e728f6060560605a52908a0a9a024faa0844ea12b0681395888376c528294a31270ac4210918624e06016ad4c030aa8e4a9540cac660225e37ab1f82948081a1102dac15a39189e3f0585e1d85a38cf4701b702a320e0a42c760a834dc57db884af4501054d1743f2e9185d470a902531288958981a174d417253f02b2bf82e011d84e1189d040a8384ea902b9376032313810541b1189928567a9048e762511c2337008382a3b1022a0d0d9b94a6101050473b01b74d0f)
(k 9 18 0x8d1945c030b9d80b23c685276328bde82e010dc6b01290cb020bc04a49a3708afe3f9a939d98a1393406d9c69d86e0106a2f05809d94de828018b8c431017b0ec624a0440c2a55a951a7609c442a63024080ad20097948a61b948276d09cec4c0b8ec52d2cbba09c4c5307e052f290112a0d2765bd33017a10764a290d990760a074d1931419311840c949b8a62933550a4c20c9ba3805651298a6d531703f0b19b28940d3d1941a02cf40c650529194bd11118140f0286a69da8881231026601204ec9c4100805119da6cb83b4d1180507a293bf8026282a3d26944c58414ec88213009e80a9a76d21488c02a688e5202134ec34bcac05098b929948cc04129d8665206a1e85829480868760f406764a1294c07019499802129d802520aca008a41a949d864811480617149d9993c786a0c8142c51014dc05d58ba98053708c0a0342ca4ed340a8b82e6a158ec22050b85928133d2684d3b23c5c173505c624d0b2514c524d02c6b7a02ca49aa20a19134183429b2e167f3495dd8a6170f4520214934ec0141e9a137f2b0c938d81b32859742907a9a6e118343b270b09c040d1346c0d6c8086aca078cb3b35275d050021a01dac00b58ec2c03098060501352733264074d190d6990ee049c1107802ba0760a9a1a5e56ce3d9040b13069cba103b8f0b1b006156917868a10b4102c4602f2e844c94058a11185845840a83584ec1ec4a62670b02cec06b38c584f40b178ec626715ef6310359d84073c3703cec371db487b3d1b80f153b0bcb4db7))
(br 129
(k 9 16 0x128813b0282a3f0fc2c952414dd4145f3a8f83e9e126043b1d46eacab175f4f2520600d2471118acba6a00502067101b826081948f8834f1060d38e08e22e3e40836a60a158930606feaa1fde44f01c08da291f0dcd2528f8d8037b00e044a29491114c11aa852251b14d0225295022b7f171a4463a8681a56d63e08852258d22a782283158341586a0f04e206160aa3e032051a0a520b81516271b07c060500c0b420f93207060f86a4909980095894298042c0666f60888c128cc7dac06128cc5db43f2540c198bc09343f253b1f46a094663ed63d8ec0e3c5109c9a170e356a6008f958ab533304446170eeec946c12b492a861a87cad9c4d1289a171504b1a15008f822c1054114c8d5a6540c23604ec3b2345c94fd244c53248dc2281892ba0922e07061a8022e81a4afa18fe0059cd4674328b88020b8048d00c7bd85d9a80948c97f349066a36105a42e809ab382a269b8114d01036210129490509202294049c17810dc0a125742aa4c1a79485d41d586a8129533307)
(br 131
(k 8 13 0xdc5806922683e1b8b07c4d4701a4958a6158148407cac32a76e2e248711d806dcf410809382f9b89202069d9780d13a4908776e9a1e188040842c05240322e47bb1f8111c1a6b03e322211a363e01052901f6d470b745859068e3e0d116164701ab1ac0a112953116170285816550140436560160d3c18c58ea1c4343e162e102163e2942c0414d48b23c362e324e66238474334958cc4914abc141989a0b760291d25fc5bacd7ea6bb02e2c01404a5246c170082e01004ac66da2900401298f0d84d41a380ca61499801d78a694054d01492707)
(k 9 14 0x52399e3e3f8187f06a48c4693f9ec5836670d6476755a4a98310bd9f3c693fc58550342c148e929a0f88c1a0180bab53010044e0088c01271104a160180d0834011b210541f06858220d030fe060200c5871ab5301611190441aaa0db892db8b97600c7c8292389280aa4b08670d370140406d59da68036b00823470d80dc107e2c0a2fcbc9246ce9a420587c07ecd16e24a008f4ab3b4db70f07c672100c440ec9d9c2c0307c843581888760c49d9c25095163e0db71163f8a16f66288153079023eda3b0d63e522981f6d25b70daa81f310cf4a0b989388e271b948da2394adc36675301330496123a181e6b69044e20791d34475b8869202fe29cd6825d90c4100a4a3886222dc9282208929a8eba1acd56ee224976673d0da6e014d0f230928b011250424b091649014d1b0a453330a4041c405346c25404d59c2541e828e032984779078b81e52933b24d95014927070074d0b5783b8b0b81d2417038761d91c441aa19a41eec04b719e2c23858d61712a2dfd248b264d2222091a16154d482f20d42c3ccd116bbb1f11c821f02c18858fb588e1f110d3923480b31816b0f5b886356700e8e0b01c04ba0f863025311c9444218886e014d02c943d248c6d016471f1b54ccc0202eac0233310235e760a91cab312982a2e05ebcec18d580a481e1f18956a62999892070126421c0935246a76ce4e0767a253503e0d246073d0f35bb1520a82db4769a1d92a483b4929556250ed347a161e9a85312d28f47e2c3f9249535a90440f76528ee2c03808d2353b3d271b13)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch56 : ClosedState 0 238 (0x200000000000000000010000000008104000000000000000000000000001, 0x144000001055d5448000000000000000000000000000) :=
(br 142
(br 131
(br 108
(k 7 11 0xf9e8243caf07c613a9ae78aa218b084aa048786a0a158847f2c04318bd1c659e8353d0d13878069ae7a2c3a878aa0a47014575f9602760221f478d1b80d0f0351cec0d08c090d4702d472307610f603b0848af473b270aa5a190322255630210f1f96d782b2f85dab04aa968aa2b19024235f0747014908c1a271247e15af86447750104601470731)
(br 96
(k 6 8 0xf4026d09c6e3607c2c8e3702ca517a380a4866071b43e8e620f9b5160cc8c032951c0524388b89e66089c4040147275b)
(br 144
(k 9 15 0x162f8e1b6c43c2c87c0d87b89e8242e6e81796024f9064590b8060256210240200819685615802a119c7066463f86d596b2b711ac5a2c85cac421a161687a0367806029d2b09d0b3d005d406421fb62c8b21a368f674669fc2c32070c46d592b71164034901c562d2f4fe468fcb01470cc0907025640b1718e71d10ee945e021c41a0287c06220f5c43e031642e1a165605c660f80888e2a11642e0118b5858c8753f0cc021f8342c7c591f819080b030bc04b76c04aca740b08c640b179581dc45480d247a2ea972c051eac3307b11030f9c45c0f47c43348840c44e2020f8da3b030661b7f711fc1b6939d4e5f2100642551d9a9e878e211884051d6c4701dc47601d847602ce3a2b20840555330381a109a87bd848210b38a740f1fc5621337b312a4061b0bd640c88e5607a1007190b3ae3842750f0aafe0f1fd1c0ee3a2124b4213318b740b554434a03c1c0b1f96f6021f91e021a8843c0f23b681e013b1c4cb010d6746c0877404c460818e330f0848aa01389c33ba21a86a197f278863c0d8ec42160f31593daf)
(k 8 12 0x187603048076136989180598ac81609331f010b18598816123b0d05ff0365c0d02ccf3e9405bf8ac0d01a16fe0695f4978612b00c840e62020186218998662e3e1081943198c5fc1903d08081218998e20b170ea423586443b6109558c04362c370be06021bb68021a9b8d8374f11c7c0d9bb886dd1035900c74a5cc48c590b8f94a359782b2f951d50ca1093d297233101024b21582f63551080816030c616322e1af73a1986601cb01e1a1f6d1d8210131174aa970d5c41f8307c4bd79a808d8b206c84aa06c843c97072c4051b06accc83091eac0aa70b0480d0d879aba8b2a50842163311f9d3d))))
(br 133
(br 144
(k 8 14 0x14218888029ec784dcb5d0f08f4211888361d989fb08078363c9a7615ac57a0829b439a05ca64d2b0363e65ec9931811ced3435744d18cd61731b1134c618d891eb8461b07ed6170f4043f4d0ae64c426ae89a460327ef6078fcee3f2dfc2ccd4c8330be8813614dd718cfe2b11802138fcb00cea078763ce1479e856234d3b004a65791d34058683decc424333085d0b04c5422a64a809155d17134ecbc4d3180b53001ebb08583cd133090547e2e07b681e078ba161a185ecfcc6c44110406ba176bc3a266bc3a7a1e33474fc630f407321b1e6a134b6ba1889a022688e4164ed976a411069740cac012f44c010258401ab1da69040e157528e3f0440c54d08fd041f9889802474dc92349)
(br 108
(k 9 13 0x5f962860bec4d42b119d86a1188886009a9f80b350d310ba3a128f46a1a5f813610906115bf2f03761468a86e1a6b62ce1842c17d84fc61158d01f1a208fd84f47f1781a309f9a88ca11795808ec6907a256b238ec2c0d3501a56692848d84c418476470b0d0020a2f8a85e7e158fc76fc010791a011e9f8740acc869ab3e78a24cb380a9d8e8a2673d5d0761dd0a89321d06b388f5c2b0a25d3b0d11848bf50974ac0f0691bf80d5d036cc11958643086c775e255da169033829a43c693f1b02aba3a348160a9dae82e9d87a6e1e3f02b320aae80b3869ae58d207b8d54894ae842e958d8a992070439adb0ad86ba8e31c7ec23b11d423f07c68a8448c3d858a90d5ec254761090241e0241f5e8e76186bc091dd49b8688e0680f2a437a76c0f2fd1d74acd25e80a3fc90395217c3c550dd147230ac2a158551ccd071085f1dbd856bda90d670149)
(k 9 13 0x6312ba101c313240c4c1501a091952188ec2e05c2c613b63030d0174a598ce561531035e95d0ad9cbc50834acce320441b4a08952110d3119c4606ae9781808b60fc2c740085d28b630826163b1e0e86f563634874b6105a4ddb49904886d2ce238c641371043f1315026b62231eacce08ad80a4a982b1d0c4ce3d0d2cc3f1d4118e11079047e3a2611876317f0741a6a01a6ace0a82ad20b2398e18358f23cec478ae656619310741acec22646b1e4c9059c0b02ecc32627b9e0683c8f0b2387a154f7845505c1e31d842def441d8771c3d0f06c78a83f1d03c7e470d6311c1e9b7441d8f0b4107e351b42c6c46478d4744f2c15d0869310b6ba3f410ba2e98b6898d9420f1f88e0e1f8aa3f4703899423f41230220615238473b630d4925)))
(br 137
(br 108
(k 9 15 0x29425a1389741a0919b4a232e8f8150698bf861672f076165502cba5f338a82f1d0745f9535684d583132ce1a160d8ecaae2322f81aaa3d8c2a5310857c2c7c20ce20da50b2f862fe339798e0d4582b7e048c4550cd2a3476aba949470544938849193186aa87b3d20c6c670d0b050101216048a835230e835270eca91c5288c2c3d00af8fe38490e8581b0b1f8300400d28f4c40f806946c76e226048f4021381b163507a0d35cb5517a7fcb210f71a054f7478d1f0689c4701490931a108928e021a9eb38029e8964402fb802254907bef3b1a360d89c920d4f47501ab1a415068f42c6a498d3b0f2440793af80f01049e82ea84541ebe0249c8d1533506028e9200524cd230eb38c70744c2ca70bec38e2a710544901473102a021241902859c406940112c8800a385524259d8d384d2353d1b07)
(br 102
(k 8 14 0x1223d1fc471f03c8e03c2a3e179623a5e75b4330b8a6c204d84ec5b339e93ec991fc990c82ed3966711d2684099e8da4930a391a23b68ce7a663e2a844923b3686a1f3308ec61e9b6743c348325ecc41099a8269238cecda3d8b2349708e92badb3a37c201c1e110307c1a0f83e6a0fc583f3a36e2065fc231b46c1a923681e33e11a28d550ede85c7d1c3883c8efe691c41e6a0983c55331f3da5047279183524230682ec5e18eb397813610754c7a0a87c07111e91a05b68f5ac1109b08611f47cf244150e834a51fc30cc3ada1d9e9a63716709fc6b3a0448c46a3836163e1b51c220e0d93a136d0f4931)
(br 96
(k 7 11 0x3f88e163a6707c1085c05ec470e96db41b004bf331f67a503e1d2f659b41f278cd9ca10f83e3a62058d4621a82e014184c7e946e2c2e9788e1d2db68952e898d81f1a82c125b13312711cce3687c1b2f85e8e0356098a947015b49)
(br 144
(k 9 13 0x1107ba8366d04806a401165d41a8d965c62c010046c0884ac9b40c06c2ce34a0180d0b1841aeab2122f94a8e528d871553aac80871cb0849d1bdd0248bb3bc2061747ccc2c2381b8acb682e5903ce2260113c0f7538817712381ce85f058f816470304c03529263a2048e2031641e764a8b21a1083eaa6613c203ae2274cd1974a4858cc5ccb2480d284a8480b3300ba5952e868bf480180af800e57a45c3524010b82564bc0444d840cc1b9fb6d63a8220d1f0440c84030354a059248f3dba2e62f603e260f07c550933e10551f3300d288213091711f471c43c4711c556303c4c7ccdb40082601af2de59d8015d01e820787c4c359de100435410d44d3b4a36176bc9d11c8271069a44611db5772f44238483cd5209c66109af024e23883c1a5de7d1e15901f34e186bba02105a40f351317db663184710daf59313d)
(k 9 13 0xc8c3e528bc057c594f00c0993c2c06461181c1e131502c0b13078f9520303e03d0b081e1117cf01311640f85aa46103cab0b6d031714a2e649a22f52338170b05c46640b07954d40c04341706b4a2f010743e3580ac80a87c870c596d1ba42248b809893c1d05c7497849866d311f0be5e0f988099807cd6210b3133016622a84ac81138f29b45c7505ece1600c03632f55062ea4202d8c5c04362c00ac87538ac8d8374f0b25e3e00564351b71bf0be1b8d964539c565b7440c5914a026d1b8dc58062a9842417f483e711b40c345c068842f4a035540b02c345c0d492f0100b1901d384464e78f83e7f24908b24917317b9d1fc3359164c47f08e3b971d1fd2e362fd0d2188f967746d339c2b2662447cb2971b6b00109b89ba70b3a5c3c6cd4330cc0fb187b688e3567004c44713f4a53df09bb7a35954a547a7590d1420de10069452858d4a51f1bb6807babf8d40f384db4a3e36078d41329c047cc43311c241fa7145ba3882463c629463bb4e1fd03a2386cc80a04b883c8f6620cba362386ba94a311fe7599d3d)))))
(br 139
(br 144
(k 8 12 0x5c2c2a6a08e2a620d8c6940687f2c62238c5fccb1d8c4d43b2f5d5b00e120d4bc5cda0556c3e7f05c171535310125e1e93cc566c42cc4c2c6a5906abea909988012f812015500d35a917150c426012c81c069a8bb89225f05c3417099885bd826598d46c1a899884f0d1c50564f45b00d995b208d5c4411916da6090fc0f5b7f16682b23d96c5d669febcd4f4191a819470d05e350f414d3b8f)
(k 9 15 0x559fd841bd588e016705d4a0b84e3dec2c831196d1e3e3f8d4266d1d86114d1c05b089838135335310549e238397e5e5e8540e6ace0f91e16069a85c23b088f4ada2d8d47f1ac79d8990839961070b06647151f104be0b0a81cd4c4470387c19039797a15039ab3e78613b0410b3b3d00b076dd10825b1f05503b89180ece6b4a2cc2a0d83cc83d3b7f265663e3f8360d99358fcb2510c0b0a9a86a760a93c61004c28e0e038762a6a62064cd2e839e80ab090c1c0585634d6c59c068082a27855fcb32f034d4ec4703815991846147070b0f82a130c22a0e6a6203d041a118340d15d70548d4f1f09f7e5e054c4151f9e8153b0d3567cf0047e01d84544788c54ec03df806a391dea9c614684f06b0bd84f1ecf48d1b0f069d8a85882468a8f836412f4fc1d9e8a82a0f0d35cb4d01615269a8da590bc2a854d5c71d321f5b00e161f09f7e5e1eacc180fb0a85d4d4f07c9ec63042b32320ca557a06c1a2b32b65e817a383ec9aba0e26a546b1dae9ab3c5817a50042e5e02d4a020a82c5f2c11c942c3d1287e94350d4f4ddb43d094234d0b1347c150dc9b624b919a8d807610645c4680ec3d24a46a681f973586a1f07e5c6cf4c40ddb53c3e10634376d711824f6b0bbd8b62fa780720b8f188e1fa73d599d))
(k 8 10 0x2489c59550624e1606008be250b1f054591f12a16822987a8214c2c5f3d1f13c7036020c9995e1f0ec3617064cdfc2c1e8d80255271324f5e0b825a51e8d8f84a4626e2006664a458f41c6bc5c9c9d05e2c7afe160664a2a1f210d08c010d4580686ebc0caf1f9d035661f0460d1c46ecc3f3a7a388421b010aaf6121ec2c1b18b88b81a763f974da0cdb4624227694995eb4813bd1c6663c6c20816f75e767a4e0ce313db10c47c3323264aa45b88da3b22cf44d3a361e8242a8b8a8493b030d250f)))))
(br 146
(br 133
(br 144
(k 9 15 0x318af3402b180657323588c290ccf706f40f1051c19046ad845ca080ccd016643cee040535b340318c112b05990fb1e328048ef42403a050c0b0789a020a1351c4d318582a051f97404644701c07470110c13630160600d49d4318784f874411e5988ba2198f8407918440e0082e7a6b08481f8358ef43a9f58c8c1908d8c44b918c2c0c430fd8c097d0a829d81603922110084c24750385b580a018f42c7b6c8c424eccf5c1501d1c0f031f803d138534244d16c2c26a605988077b3301406048561903028460f520287e460c40c0abacd5f05456cd110109e3f11104564f6b11c825c91c6141a7134348c6c824a46581025341474cab04320883c7f0254834a40ced24131980f090950d6302ccaba76055743b0d330302a0f0cc02653fcd070f4120a8f4121e1e9987e1f9742c6b1ad76a4045d0543c54ae8341e3f7d3b0535)
(k 9 16 0x741a050ee0404414ba0286df80a6b014366463014010286dfeb8584665090140388d750da43f032330110475ac150ccfc1c150087e36008ed943b0d05350440a05d58baa206998ca121981452194c84600948650f5c43695300e3a1a8bc34039ab281a08e5e1b3265006056506864d73c1d0690c068881664d2034141d32839ae5928431d3282b218e82b3b12868ba43656103bd31d0761602cee643469653d0bd37ab0c86e86510075d21b084d883181506858c888010d0dc03620b32024763a0d01ec4290100e05610e8161100414375c010e83b1b8041434befc3f075ac2f80854151d328391a370dc54021fb28150f1ec043414d73c0501ad631864440b0086c0b0d1a5941664070280abe058040d0f0241d740e836f45131864445d07002121b076161a0baf7e358155d07004058543c7e362eb281e1d8086829ae5a684369002866a19904024d0769a01090040a81c0574db43691042615a685215a68097918a6468ec94051ac42660cc2c2e99865a4053529010ec129d8d8549ecec140534344300e4a0ba769a0a6acbb2085342e89934542236cba2786016a95d41057b612e68988d1df4a6b082a2b0380c2a4dca9d9d52e47fa21581d0ca4435302c8e15159920e214d010240730886340510984052918534dc230280511a6b09d8061d8dca41f9181c152f8fc15340594250a6163b7b14c25298884a76c61bb2815814dc47014461e76c29a0286b95188640c01d28dca41997d6d4c108adac5f23054be19054d010d49))
(br 139
(k 9 15 0xd4cc7107ccd4c05d28fc2b2796c3d344d0ac091dad8784f329f8ca56b22d83e3f35332702c3e4f0ad040119a9815a3a0812191585a680b4f9d06a66530bf0b2b0ac3d34332186674350c8bd0b0c9593e0b59020b0f9ae17e442637510323e66a62f4acca278675c195f8b121158673cbc945b0c886250cd285e7e9a158568e2d865ae742b04831958791e0423e08662a19d716c1200734ac320c998f8329fc0ac9388816008f856a66b9625e4a0675cb10028f9e5e9a35f2d0c009d94cbd252f40f154d3533427b58c64f4710eb9646b3a4616d1c650028ec63d934a65629804644f1091c244a16066f612531b84b862451cb229824cc5337e5066620927012331f2ac66a602be064190b17f68f64dab134247b1ed4ccc331792888190fa38dc2b03465640f0d4dc0b064563e21864d406ac0671404b21207928278f867143537333d0a52735178649e06c621607905642d83d646b8e02c6b4a2c9893833c51669462327a032225e4a31864b60db0442152789e1bd30b07a161527b4cf6122791c025e09816150f354d3b8b06f02004642c6a0fcd4cc1515e79470ca085219a102341cb43178152905464d494471290c15330a4326a0a47ad60c90acce823b88f574558ccf44b8e198b0c4ab8d00802120f2161230928475d191044687ae086c2210d8a9a89e472f4d06a662b1f47e2bbd07a47cf164ac8f2c81b353f33cd2707)
(br 129
(k 8 13 0x13852762797ad9230923b184249c0ee4278481fa784b189d3d05210d25b49158fa53af8139dcaa182771124292f939d8764b860606b4a1590c9b5610848083553269b89a7716076922bd93e86c00eca191898cd2712431aadc40a1384ac8ba2ec18015dd90543aae92212253f950ba46866b921342595192ba95433501441e683fd14793654249d842ca189a1a944f4520a251b07e513649e92121a9b2d24a124d27e14934934283052107)
(k 9 16 0x162100d03358581a426617806420344f160a9181a3d138199878061f0cc9c46264081a9a285340480c599b3a3e0684dbda1491349200c5916491353c710a89a03b24600894309b892d93b00a686978462380c7c2320c5e3e0d0465e02521d8262c62d0834473a27590033101004a46300a98a6010c7c2124e0d8028e02c8bc57b17c310b016b13b4a4598908a60c405844c405ee2c60bd8034a4fa63e358340d8300a74488588e3b090d7aa013d275922c632309434d91a7cb16025e0040c3e63095831b006ba95174950302c193829052658c03950d0b18d3a1e6a6630c5f24b58883101004f667166c86a590fc58d859db1a8b23b0773383160ce643e298c402189da4902b2224e03ed616238bf0b6b218880b47218021a85b5b882a41104270b6b218784105b2524d9198825f0a8251cbd748c4c0145809014d2c84212a388233585345410b6403317b3648e4329055340524590e20f459e854d46c35e28d612d0ec8013591e8734411c44c4d471e8e20b0101613c9155d2301201cd00c8e10d3424019a3522947268d652a3ec80a483d0f02b2a026a3893a01c18043d71cd0a47a81955927072b))))
(br 144
(br 154
(k 9 15 0x22c75388b80042cc694762f694f40ccc4320c0741c7974643ea3cd4cc7447a18fa148f405949dc782864b4a526869172cb8883493651eb2694305d012d12476b21c404527d34a0c1c142a42eacba9b744a4a66a974f40b94db477b20f83881ad87a0a02388b669751707c6a6953a50a6018760a034b1e66ca3885b0181c040300c1e0c076543006350f052920840cca76b202c0149cd070061e8a694998f012d050162e058181401248ed642cc194a8f0107190ba161a96d542bf5dfdb21e8c96c5b03ccb885b0c8b86a0a07010325b1ac585c3505164920f060a53c3e298f4523b1a82b299a28821889934418993407352cca93a2c81e0cca41a74c4079da6e6892669aec8348d65404331d9563b0ca061f333d076b2332929f08350981e0c0f0981da7640983f040f050041d37543300c357117044e2021985c0286283030b3880e88bb3b004d24eaec7c0135333d0b4260280948a12d0781e1703c0c41076902e264a839a81e1d0f40666131f37c819e68f87617493340305c4c0f2a6bd34a0cc24f089262b2060a693b22a524492cf2988bae876039ba0a0b832af050925a074a1e9962e033101166740500dac053365452b)
(br 162
(br 131
(k 8 13 0x70212028c49d2684b085b23a69d89a159ba420602042061e08cbc091d87a687e2bcfccd470c8880b2aabdfca905958841405109b610ee9581809686c81b29b24615814120f0090855030651c033b20ca40201a295500d5846037b092f5911c29154424709af08606336749a834709a8ea6169065e083a9f7474d096104f21c0819b2af2910c294f1ef64256409510e6af818a45f0c816bc5f0ca3d28af05064cd5f474d010702c20c041d1c01294056d0b1f00a3e0923c086208c0a07a501032161201424ec051884607470ca46050384c0d781e4f09f060880a3ad95e11814840b029a80a5a4f15436a3c18041c0508c9e0581652933)
(k 9 14 0x4a8344201a06761e0084676261180117190a82e1e002166205c170d0c4042dec550ab062f022bdecec0ccc110ec5c2657276b61d82800c2c2a663b5b175d07e02018ba2a260050c01005022e12278042665a69da384f43028527682326eca1cd075c9196803014fc4d09070234d091307e26763488c5a028fc4683070101454ec848ec018fd0c0b1f96c08b84f06f0806011d8762e0145f037b09d917c3b4f0fcb903a540d0e0564151b47c058485f01a5030551f090a83d8bc19827959038100c03609183b030f63b06b2a0781031783af13c0bbd82f023d9d81ad8d2830d55903164aa3e3ad3fb42ae884c09499b280669a394c0f0995481470901c2603a3948869921104a60916cc4232a8068211a6a3902050d412060893a06b61e078c4a90916d4c4611e04a62998888982a16818820f470be54a3a68481600e0d1d4c1d840198c03411ac472302a6968046acc604521888e0fc14d133b2a4555f2d884470c8dda511828475d176640cb455978c44caf149b2430534a4d2ad4a32094707d8420192a8e0fcd0d6f21100c4d2af64f28f420c90406479507daf819d923a84220f23070103b4101d588107191525e0094eac41d4d29b4af738830709d48da0643814714cab5285d60a542dec765e1a02dec4781218475d05ef79e55a08ba27525288c4720ae8bb32065a2640c00d5864b4ab4089988b8af0900c762784f085f0300cf6123b2f0c6018b0184cc40b01d323503044410300c862e8f02044765f2f10c03471dc081a2f0929592b))
(br 150
(k 8 12 0x130ac1c00c0eda099895864099884b081911028be3d0718c072b01c420ada31835072b08414a41101988082f190480913651c412560d45ee2075c424340340c3e812b6d0323a0c84c06352b311707ca50307c5b3506a061f813d084aa1202206254d45e16561d416713565172042b1708315838142f4a039605e7e0e1a8242381c080a60a540cbcac2787c175e53f441180d54221302ca5205c7400a380b033aa045cacc4cc052046414838142e562045c1703b1807811e8fa3d450503b0232018140e188b95e780632ba80a1905c743e8358d94050b95bd8c610994141098959e848621ae9c650b19554241d014d51e6ec0d96044f038038147b2847812b3d3359)
(br 158
(k 9 15 0xc81e1e8185c408b989982d9d8782e3b0475e12b20b8765907829081700828a617008c8fa430083205af090320210dec2564028094838350500246175b01706010b9881f8111c46053d5906ad613d548e1e85918421e858281ca4cd140fa52e2030107e46033b14c21b8814049100848437129414a41c4081806b6024a61c5adf4ed29858688fe081cd10355811d9499863712187a0a149d87e3a81aaa0a1ec5206261c50c1c2491071c100de74604cd65940d4163d010502c2e33c142e0232014260f10cc60ecb6148804191d58d961798c161d47e0397a22e120340c07818f612010503d522e9a8340507c08b846032045d6cec3d006ba0f0ec027a1203df4911d9f998630fc045c6420476660603c2466008c8b9a9882a2947a0a021187e0d031e415318681a9fd28f40414ec010035579811fc6a093b33292d13c5a65034648610dc4321a98c0b0a80b0d35190907b09a9394f6e20270604c40584ac80d21b88e2410a8c8323cad90441af813b172541520812b23213c8e152933071d)
(br 137
(k 9 13 0xe4555238063d2989a1303c1c242d0988e0e0983bda1e2ac1c26a6da16835c108e0b11ab044244cc584208c48e5a048c43c4129824da0f226c81415415341c0511cea03268380a2683e5b680303aa8fe1f17a39488e0331011ec53368a594348220f230b130081e818b6a64884f480f02848051401298226881423023eda09804060888a5e3e52aa4088afe05827022f29009110131473301e2689a1f820051c1e223a034a49a088b61f021180a0f457f014030a6948bba0be48cbcb41a8180311810c40203af02302034141ef6120d58c089a40535a5013d3313462230c45b0fc103c3d3111133b11c02291e8aa03ba826013d091983d3091f3c47ab1d806471545503239e99c0982112f8091d9e89823ba80c24ccc455106418100a3806293b0a40266098047b044a5547604756ea4f47092f59)
(k 9 15 0x2d721180c118780f7b033b01aa5118584c11c0878b99831110b8218cd6c32220d4cc32d61982a412c8c838825b0c8fc5ec48b0885c4f208fcec3b3f89e2f8396c241da0aca18355b1646abe2c8d4fccdf43b09a4f3b8b0b80e058b8cc18e83f070345c349f81a46815916426760042e0e3e88c171db48983f2040eac762780e0612b2861b45202170a412b20a0180a120280c5b0b5301404408f84616088340c5c058f8043e88d554ca5408bb68090505c0caf0480a2f027602972117d0eda4b9232908c12b266ca19886009022e5f1f8282e0bc5cfc17311901705811880581178c57c2f3f33b12e41e1d828640f330fc3b0518c640288854be67ae02865fc0b9f83f17190341e1d9ac2e7e660683c17008ca767e0a6afa1f83c1a32ef4fe073eeb85f726bae401204162e1f9057276c60a05c1fb183cee050c5c876291888876170f81052316b0c45c753b0b0c67608ae47e525e66465a07d65035913c3c031182f1111a6ac4b4008243c012c85c0c4d08c13068e0e05c7600db455579d8a404b404b08da2926808166d170700c352f0047a290f4241d64140d1d89a0bc9a7631012d14c12010b8396208f562e5884978ab030085ed9090759192cc0d7d0447e0d230fad60f8b8140e27fcc823015540914b58da2f0214964bec41104419171f03222070ec622e7e1a83f35058bcb40e0a05d6c312c8c81d1c040394829110500b17811f653345))))))
(br 139
(k 8 15 0x14839297e3508e013b430fa6b9e231ec520e9a4a8a6252d09a255108c642508d34ad1c2d88c24152982607090171611012b01230a98384606c58081653171910212010ad4ccc230561912858049527848463f3355c57b0669e1f82b19878227eaa0c91c9f061185d06044111c442e4a159446095cba3c2d068a21903c1a568e469a7615856d6169450623932be5622208fc0c8cc563d062a82283472b0701c9e0ecfcb42f93c2a111faa8eccc2b59a39194876208ec191702b1f41478108c56012089e83209d82b0120a394acdd82b47204cc0719824331707c32020c858018b03e2bd88f2eb5841a78c8ac862513c7e660e5203506322b0097b40b585ec48b01599d)
(br 133
(k 8 13 0x460d25094a61294c441901534040a8050c012b01c02228b8c8015308c5ccc0582e4622158cc0715ec5505c0ac6411185411e2a3494228881a158568a020a11c348d34eca111cfc450678a5123110322b19aa8ec54692288e560eda41945158183f33159182b199d828094dd88a175445d2b1500cb3050fe863fa280182a2ed958564514c5c0aba022e8452b6305c056a574452b0308afe5b53010a25d054d0d07f1513d02290153634a3ae6188e02ba135fc11024fe7e17ecca92b2787ed8048561f523daa4fc05772400aedc8c200cbb0188edb180d6db27a53415e49aefe0283c7e03db01452349)
(br 131
(k 8 14 0x191eed642e3200687924707029072c8ceec3f13c8e0e2687902bb3349017630c81e57b2298a4cc2ca38cd24448c15c089a9d45849024689ac2129212a337604ce8b80b8102c22a60c82c5c5dc0a4855bb293308e560191c640a2399833552902302aec2c061180d1e045501467060cd56eca524066040c0a179d591f01612332ed3a2e3b0114d61184dc4d3b14ccd2411848e20902c322f3ab21a268560c8b8a61733134ec9519e28be3b08c0b56522a82bab4719acdd812158243205864345c2f85def14520ac32222fa940c0a09599d03e2181bd88617f8d1ca45f00d3b0ad7dec0c2b08d6d343c0f916230b7b334901)
(k 9 15 0x49172c892262487811905245c1348d243c5419865ecb262a99340bc188d240417026be920cac8f801299985c7609a761e12af616019d8ba481e1f590d01e02056046109012c2260703ea6661562c551101808331f012335501c57b2044a4d02b0225004230d4d0f3b07908aa8f82208af8088e112301f5f11118981ca4198081a121542a9078c668e3f0215433471f066aa00c23563347012959066520880c38be816662e3de2823ca81814a46e8cc0c0ab20204266068b1fc05f4804cc5c1fc120605332908f76b23e00c0403032fe04b1b8895350c858b96436740385c8eba018145f218891c11131343c030ba2a0343044061710a3bf808d6213042226088016b1081878a6812045c0229006a52900e05651c0f4f1f11c0e239ac441300ae992072e82a01d909a3e01472353c3c8c3d8949ac2370b69a7602af6064d0104f097b59106a60a992c14a85bd84a7bc303e046540decab5301170d492b)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed1 : ClosedState 0 238 (0x200000000000000000010000000008104000000000000000000000000001, 0x144000000055d5448000000000000000000000000000) :=
(br 140
branch49
branch56)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed2 : ClosedState 0 238 (0x200000000000000001000000000008104000000000000000000000000001, 0x144100000055d5448000000000000000000000000000) :=
(br 148
(br 119
(k 9 14 0x49091243612934ed14268d84a63269d8497b0b6073a4d0119c3633baaa4dcac2b0469e1227928560504807566fde2ccb6c609158c645129d8633f82212062e8c8bab32b02b7b0304432a6b6920c60617554fe8d598ca285d6316e0d3a56362e0194c0d9540c3c02c0d24362e35a74762998c5b83046746c7311c07060dc22a602ce56002aa17030b6e2005542e073a319d83f298c87f871fc22475b034901110bd80802a6ce961d825194909c4a38a98da2873eb5c8aa6e046690373bb4387287b9b3f799817330c64a23846558287a69d8fa10d884d3b008fa2b0f5d003523da982e3b00818961c01299344b660854c53268848e02018bada482e3995602a603dcc9763250053baf2d80a258d4d1b00f257300c3353010fcbf1909456464b0366e079d8760f01054d6702d819b89554029565b033719b9f796819c84d4b6009c4274ea38c8632a84a7a584f090e6321b012324f49270129e0b8ccea28630d9249cb423b98325b5511c7e238221605097507ebe19162464b3784a786a1b88e55091971ef59)
(br 94
(k 9 15 0x18a592484c245889a187117190e22e1182ee2263a972059560cf2923d86c9c831fde4a40ccc629fc192d88a48223fa48ec6c111bc2e5d96cce531488a383fd38fe8f06628a4cef2558a4ce06dfcd6b622061d966366729c2a0b089482998361d4d6216700d25ec0dba8b6073a1256c9c1bb788d15054d0f19c0f38918361994892090ea3647336709cf619a98be33295b11314b32da486dbc29a4866362e2656048d656330ac9a33c50660619bd89c9a760480666190649d6411cac4c6917c8c475b11c0a56665205cac3515856065b330cc2a85ccdef1423958b62a97f441a9fbd8223cfb9742b5f0333290645b0c848b666b33a5888e4e4396cf6a60c8822b0cd6c33ae19bd948464103c8215350a46413079582711a3add484641bc61cba02a462b17c9e22315bf949724715823551ac2e11a3bf99ad81a48192494810919585f2b4d0f0249224824ac4cbb05621037b2cc5623ad82f8feedadd4a44762a999b3a5803331ec533dd58cf140ac32abba065542b47ab0be3f11aa99948660c8142300c46aa6652b2015342b0cc566323017c4a4ec1481e3f7f7d1187ef10847ef17d159628d1fca48f242987f5296f1159f44b23b30553f12cdd1727a901534171380c054d0f035151715a1ae815ae88d548e05ec447722091c1e037d5b490ac0b9520abaa6118220a52016c4560291a4802b48e64652763601803258c8420a2da4815856ec14050300dd4e67617c7e76b12ec8ccca4108292421335312c24848ac8c3b2ac761e09054d672d)
(br 89
(k 9 15 0x3fae554421fd7292388d8b8660db89343c099484d073b00533299d05b476f7885d07078ba26460b93a48212e8384d9c29839341244ade2e1bdccce74374885d49a70a22ee22999898d958521343c4110e06f629144569a0e7604ca6740aca4ba0e130f7522d818b6a62e921d91a3b4d2c41c090ac844d9d2c299586f9cd54cca423046f129410d34e731480b1a9a760b6de56078fdf44df103bdbf12cdf41703bc496ba0badd089adb6480a25c32304c54b9812f62e149d93895c90dc7333550a4054d1b8e666421cd4cf62f62922e8fc02af80a7e420ac4a8e3984c9a42209d2bb4d3b236709562046920a3b12b98a62924495040a54cac4c02f1a3403814230faf08ca4470283e34ed346cb40501c244a0c826a61091c24735892b38710f03ca626b62189e0f2b0c84f2b0ca48710f098d14c0c8253dcc2b02a08734f16c0c3c015cdd40653070a656266e3989e259104c72a448dcd9c03845c4260880c0e388fc8d54118db95cca4cc2b389e23204cac32920ba2371e5244ba237b09086337f0986a3883c88e5730263435094b47107915d78c386f2b00c240f09c4dc47f195b17ef)
(br 79
(k 9 17 0x16bc42d2c41d14015cdf48a048940705b1ef05219a5a7859451912c3f018065203ed1d141c28bc4fc17690642e3483a296dd86b108a62e920b93c01848784fbd6c0396c43de01d445b0399807832d8ca5b384a158942e05d2ccdec1ec0d2c0f23a68962b064942d4daf3b2c88a2384c13334b0d20e132b1548e1cf149a633b2d2900c9a229282d258d07b4f0196426960941c668a618c613e55888a0290bf824b4a45c9681e03455b490dc03730750f2795864b1258d04a3707098c6092c524e351590a76be9154514735f28e613bb33291642e05dc58c1315424e2a2238e22e32b7de06b10b981cb213490c87124b58268e67de11ccd2c21128cc47108ed24b4358b40e2780c4a1ee603b88d62656ce460de422c94829442127b491a124a2b2132ac0727b99994918e22885c656c4e8b82e4a0b80e17258d09402ccc96bc258dbb09506136706e6f0f3bc5d6c419cccc2652562d80a5115e4a29231596d5405298a4691585263016648c95cc298a4ac4a260948cb6378a4147e9a5a0b9cc732537c3325af1d43238867bc078b42c32398392c6807030cc38e20b8c8cd6c248ed64ab129c6733b0716c563a90cd20e66528a361ecfc06134ec6659090642d22818b803a28ac6c119682e561f876068a920328ab24180ed2633b0bddd787659248fa5a168a60e218187659194505c734f29f7c389a418b45602a28380310c03490745014054904f7ac8f6156ac248311863099c48fbc1304c8cb4052b1760e8bbe665203fbc23a488e521b330066f05633037b491146c0ca48e6df09ef175b27)
(k 8 14 0x9a2392a3404a3466aa258bbd85618ccc1e96638649425878b534ec08e17e9634b59033a731c963f2d55045a70713c0a5a760bac65a8e522685b860cd2c5b62159622781c3cb574210f69e085fc0d2c3f8dd141c2a8848e96b21312c7e7f04969485900cb4260f55114842e475b49033290fe660725451c466239045d71071c44cac3f0ec0a9a1751dce1549b1a730b252d1b01e130cc3242960384cac031f83c5d01814250f7307e4a2606c946e2383ced34b59c016c6662e2908a0e0383c2e0501cac259196b19d8694b22ac82b171488ab33a049be5206406962384cac131cc6405bd81968b8464b042472a84873b129455916407831580a0f0198c234d2d007328301c1e9a8a76921687e03029060e8a199060e1c56c135d172b1b27)))))
(br 138
(br 112
(br 119
(k 8 10 0x6a238c8138fe50e06ca339540b648232933b58032355990a60a5da1c0d94b405824b2ea252749d32c7833070e0789435059667506ce2c80ae605a9c2b3a0142e0ca48418ba827036502c322b02d9574711283f0b0ac2862188586a650fc8d65d4348adac46331a084640b65871d423190468502859a8aa2ab542c02859a8d560b89546664089588e740300c46050b83291b)
(k 9 15 0x2f0e11d4c2d1552d3c2d05290dc8e2383c2c471c44a171a1553c75691a906710b29230d2079aba9ce9e388c89e25014a4292788a23250bbf9d4734687858d85a418fa5a2b030ced620d8d1d3c8320d8c1c34b1859374f0c40c073a82c9e0fc8e058245d8c3f23a7ddc697205824d2596b6713c2d551651c6729a9c7518d3da40993f4c4f692d6b2923012c605a077b538711c5a299c42b136b6700e0b7b1542407019069e690b40e031553de41231855634f03acef94938692c9b9cc1f8383188d06b27e9e046c67145418c88e0b2b8d064514f115060f0e0c81c9e0d6469ed24688755bfc2858d228c184307451577646b25236222188d0e1594e465209a7423470471a2f726491a2e5513c1e550bb999211aa8d28d17132d0fc1e23279723984da409bcae413a113c7c393a04b991e7d11aa8566911898066a523984c9d30dcc69132367211a45c949a8d223288b92935990220b2e4d4a411b48d6367411822d20b29131b150c61b2eba94c1e42c4ea608c0e1627094f1646308cb74c75c5138163617ee4f22c8892a790c445d405a9823110927bb0306a621c49415171302149151e42dc71921fd72a484a7c680446da54c62348b8060718d548f217908553128980e9e030b18c5a1c6445c8321098765))
(br 106
(k 8 12 0x2d93c6321814841480ace420e288b6c6070651a6730ca6e44905212c619212319c02a494412524e0c807050c90686522dc288503278145b20cb65232922161c8508cdca4370b8070ab6a23601b7513aeb88172d108bb370859cb6066a8dfca0df1bca92274f090363add9b803216705651940b238c832094f13c04a7a18588594828160b6161247750253c41f2ac4a46484379630a1202ca414029491c64b443016520a19014330a028832a948ca48050d432e26e43816525b85511b0d)
(k 9 13 0x1742c730887816110704c851285c38161622a4a1e078c46525135b0824f490449485085633988994942c2b38a1413a1adfce0885928784a6aa0d24159285832154e26a0b85150a10b2565078d0ce5b2105b6318d95c44299c8cca562613d0a5b1259cac531ad22ce06948281a325a33816338a5248c854380a4967150c6e23382b28390a211450a261088d2d8a48c4c2919c52460e220d412491ee35886c6140b1d50a6a42c3a9ea87e53110765c51751a5b2344f2a904a408b1904cad2158640515865a48703d75279cc901a52066a2099403050c80f114458cac2cb4490a4ac2da8b881610416da521053ad2208593a65355b85131b3700f0b25214e5090c71687928585a32221d4ace2168c813169585a329211ae4422d0901f2286e4420996f284221864b6c42b0cb9d22370a2a02dc431c2cfc942441c5d2d3f096501485084141a8182c946c1081809030850b1b252d11009430291ef125210244a4a82c14b40d9621b43852e47f0d9ab881b35050dd722d188e322120e2a0985a13690142d254905d2883b888307052642d49253507e2d250b0fc0618cfcb42d188277191070965870060f0920685111bc54ac1211c8cca06ae61e2a4a059060608c0c44640d8194e31a995842630dc28ca348d46dc44706a06471b1c594944c150d8151307938060b00c440da88ac282a127381e1615252d5b17)))
(br 140
(k 8 13 0x26088391a5a0c47e263d91b0a4d076500515c2b384203c9a562607084532683b2e29b84319c42562638876861d84d7938b58114d2105076d2559b84c4e1c4dc2646212bd1a1b94bf95838c5315240b24b395892016d68f2933e186771a694f1414b404350c58b721390e8d5c8a815bfbd8924e24a98081610c0b06029f9c5fd941c420f2a60a1912a3c0324f935e1d8961c05b69945301c5492d17)
(br 144
(br 112
(br 133
(k 8 13 0x176d13c260f259d82e31a58b16318d474de4011554c031705db4010980253552900c63035945c52761602c5c022981613176d0040365579d83f6309804a4d42900a3f230104603beb221c04551543501df37ceca40fc06440114efacc782e0f1f8de1f4fc04649e09762fa23030cb2a0085f0d7429b68027904ef8020490d4c3ea58fba63e9d8840dee1c3d8291e232a9ec0c6d34c42f7626183b0501e9b187e10829be06020fc151f81be8860323132914c4c9f40c044f01aa8378081908263d818bada480529298116b1d818a63584d883f4b0fc0a993b0fc96d602298244b0108c960380e54ec2b1f8063f016b1367)
(k 9 16 0x12407b78ea71171be5202616634a5cb7818d81507b782a751703c14aa8a9720206420081ec2ca5ac4c0b088a601368a5548e0180903af149db18296301a52433a0021626ce0358c06ba82e74353541a17060a4b6d22200d6cbb14806b6defe05802ea33a98160729131b2b1ac2d81c32030109dc83a9a8b824da1ec0d0e00cd47b09af3b0220616c45d4c4110aa47df790fc066a00af67612522780c0175149bc4f0ec0c7529df04acb18352915e525b05b47631094c675c14a1c1ea46308c841def842f70e0486303888077ca4b606920486f1ee1cb606921ec04c47b34406deb201f7c03c3802be55005d74400826ac1a809677eec1301c55213f02bd82f9a85caf9ad5808241121cf20259df03299d0135f17c0c1c190393c190380dcb3a583b092388e226b1069372278aa433d94a3c841a96d54190396dc44f0396e0c6d1400a480209590b85147d7a1cec0080d649db36b059090529876534f0c4113b2c92a254ec36bcba1dc3818765916675c58c1a50e064f3b02e3b033113c06b22da48872d81cedc80309c396c5b9516d3b720d210b216795bc0c13088710b1d81988da00afe595536b780e349651e07be0ac0a872d81d2808fe37a890e295c406b6d25d8e2b66a0b170175622a0cd20b87531b65))
(k 9 14 0x642c1e1c5444c5db794c1c14a0c9a450fc9aca0e578a4311fb2898923508206d28594847af14a16529a5a7616c42962b0e243836b667111c467439d81b2836bb14836ce0dad95856490d4568f33821f7c0c5276938696265d88f3b290c8338f2527619c34906304e1e3cec794382524ce4190669269d8760a36ca0d831d79d876ab1bbb0ec9209a5c6ca4130d46d9cac1c6d148c67d2bc52467621cec531e478fa8f8714856b6920a774298f3386700d6cac6b0a4841432938621c5276672ec92379742cac0195ad8d9680882049046fa1c527606c64eaeccf7218c92670e6c75e761050e023209070fa23034e8531e424e80314a49090e29086bc1c028640e923b1b4500ee21cc041400a181b0105ab00cbe0549003af2e59f7cec12ca01806023b014015f1d9480114d588e01378be52923bdf11c050117c76008ec14a419028290549c3730496ac84b0fd958c31104160359b90141243abc8a049ed94ec028ec0309655907164a6299646413318026a5900b63165940c32a898ebdececb40eebd2c18ced2c1c5b21012b204cc6f6873b2d8f056196d0de7b5104acce82b070563242048ac06588c968066c4cb2ac32d5d00cb901b285900828eca6032d8701508f39682b21264125a06195b491771e2084d4483076860500b56491dc392e135d692ac695d18c0e0b8751650655d05006b28641a746514a50edbc079704d75665600cac329444dc401195b1b17))
(k 9 15 0xb01a16660342a661e131b0cc3601001150799869080c83ed7f4223098750c8a426020d33024092330cdc49628093223008161a66420324a08948029a0e0a40429068460ccc4289452223883c8c1488854bbae2602c0495830041c0380899a8d9580c869031f99813620c8ae841c041a2c80327999185400e5205c3490c832073301b9007a4e19b8070294c32358d40d258a0206a81e1a4824051f9a8083f350d330640c88918664f0c8686601866523202b242962c84a692144a02a69a8014a8eae20050cfcd44c01c14870ab2360120a512149a6e0101635250ed446c1c2143f6060dc02060ab242ca07f576110129a0592b28a606996146b10829b81094828645314e9c535f1ac03210511e52329205834b5886ac1414d58c805353488c1902a69d9563b3d84e2809cab100a42ca1f868924314edf05559869202086c40573008694ac8525300c0a420b224a7a5e481fe1a4908693b09eb63153da5ac4403c85cc0790898a91810918186a0b2c80b5d2ace6be2f9fb5835df3b07e6a59255ac4362314ec420280c7ed646520be790302b591e059190a980825211d9d202daf0e640fd2d246a59358525321b104b352c8ec3c8182c0b756b109486a1e40c16d60290a980869980a1912856255b0ac0a6519494840081a9a1301a9a577e158fc2b2321d700c29269d894269d80a6ea20a404010aa6802118a81c4cca8601c0503934ec0465a4008284d128a878321da3c1434014dc653b510c90cfcd40d009440d3b1943f0d85591b2d)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed3 : ClosedState 0 238 (0x200000000000000000100000000008104000000000000000000000000001, 0x154100000055d5448000000000000000000000000000) :=
(br 138
(br 100
(k 9 16 0x31168620a96e18636e3207dec243f059285a590622b6e00ee215910b322362d18e1c28168a98e3e320d8bcb2b77102d5b8a87dec240b02c323e4ae60d47c11208fe318e32a3e6a5e02cd42990c85310320b1db86231a08d4310d46d944c0300c110a8060b3187e6a3f0b6e10c62065b8f8487e63a441f63523dcca64a06391058f90a9112edc563c0f995d416de0a4204e140a2180a42309658c5e4e398841b175fd2a863885e12962a38884511b0fcbac6ca0e0fc44ca478aa1b5bae8a84e6509cca06150902b2a0aa58cb02328551e6f53052d8706a2a41106dc118581b5d12c8c541105854fc5d0d40e413f8702d790fc366a2a2ca0a187e0f8fc2c35150d4b2836f0a1940e32c09f8545b8a8f848431f5cc961890c915136ce76e6a2a0fdf4319f9ab280b3f6a8862f0490a48a89ccd4541c0b2c85159070c436516505f22b715417106a7e329321f9a8d8586f059f838861110a86fe1cd0b86511fc5e429aa9c881b219adb8a92906710da6f1b1f1c5042f1a885371b1e4123f8df2a6a2f430dc7125db9881b17df92cb4546474250c8310dc5db83e1788454f2129c41c475456f2204f176e622ca1ea83ec09a9c160f032dc9c0b208e875910d8f8511b650862d10cd4bc360d5fc8b1cca26b2b6e2aba21c3c8c859c4740c9084a3adbc886c7c218e8b4851b2544b611adb8ac780f09b882206188596ed70c9327f1d150322a024a24b39888183eb9848fa4a1e1f90745e3101e125b9e388e2262146c862d0304206326e46032220c8f978e2030782f910d8fdb8120f2d455b)
(br 106
(br 80
(k 8 11 0x420a1a1a81dc40e9d67bb73d410210da7a181ae22789e223d074421a320843f20d1e8210711052916e1a2789e163a489e832220885e1a3d5516e0a06474418c83add3d843d0683c3d0f59c520a06a2c0f0691adc61074f21090656b0d87520b586d8dc4231c4aa1105b58be3d1853c741106a2c46423229c825201a175687044a4bc0b154551905c38a484141785a340cbf8329e1a834861c439053c7410c380f93d5bb71f)
(br 146
(k 8 11 0xe3180e323a5f9681204b185a0a6e01c745a4e1d40628824f41c650121e1f5b0fc1c323a01a1e039f8123f0507eca072a01c3c09051940e7f7e5ac2678240d30419071d064ea1e83e1c28c6430283a126e16984523b4c3023d1fc8249c2f16c1d16af81237429f87ed861f40e40a78e8b71545ac029f80c1202c063f052ca1f06e78286a330a2142429408f40d0a596158a2f053721)
(br 157
(k 8 17 0x1f190487e6f21cc6dc050f4060196e07873119c30d4292dbb5541f06474235b210a4b621cb63f6e360e80a0fdb81e1c1f5b6107c1f8d1f462c221cb61d911687ec07e34876131b7cf0fc1d1f0a455149823a872d8f8c2290315504f4650e968d26135988623f07d04410887e1c3a07e40a2d292d8de1c2836429896e194f10a52191d13c169482836e2ca0d635c3e50b687e516fdc07cbdca6148739774850821d2dc2fb8b687e5c3b73d3700e622d01c3a5b3d07c292d9eaa8521d0294f1110412193d0f47d6dac0eb78dc520b6c23214829e803aec387a2d290e96e146d4405018245243875843f081616f1ec387421b8814a43f6024613d87b7024291f2f27)
(br 179
(k 8 13 0xc62069b9685a5e0b6dc168697ae8320c8fedcb7090323634968840f9a8821f19034b42f8fa5c86de1419329ca0d8861434b73d378d154058c83e05869adb8220d6142c35131b005694a9e834b41907a17868481fc8bc9c0b851f051d6321bba8d442a5c7e340fc285db90c38288147cbc02864347a1ea881f410cc28d8123586d44276518232050d2d06e320882c4e370521292dcb7312dc0c215b848018c90811030c8d801e19e8346b00c26366925c847ede1410a18423206cf41b6e6eb620994122f9049e861ad049ea203c7e5a0dc3d6c71304f506dc1ad1642164122cde114f191d)
(k 9 17 0x32ca9685b03a890c323a01cbc692dc9051952d550b6221e834ca692d098327d328e83a654e83b58050dfcaab1906524dc2d81d0c0701ca4147f168740e320381526140c94974071d08d6d446c07078b60600ca43a01ada18061f09c6e520a1487a2d888188d0ec289c7c64840519e3e0319006626f1edb88d21168460e1d0900f90db882208ce4836bb1a038b4430e1ac1c5a1b01484a404464840d8847edd6c091050c0707d6c3d18a0db8e287208c8ec2852168bc2921050c42f10c38823a321090e1d190321a5e120edb938ca07048ba870bc5a2129050a47a2e96c3b0a861e8444f2a83ae21a320347b1a06ad8e23d0fc830a3b6e6e035740716c381f2f0d8b4a41b044bc3d1316ad89e1f1f816414aa75ac09c28d8ea883237db8520c8e86c1316cb40e1d615120411090845f0e13c240586a1c82323a4e2dcf40ea88b76ec20856c3b026e4f90dc12278215f3a906142d888347a1086e14dc4e860061f21870ea0303909482986089781a5a4a8380e08a78e85b02ca8110e9bc180a1a4232254351304d6c6c5b2d07cbc0e0f8fcd608a146c75447f66fb)))))
(br 115
(k 9 14 0xaa3a6b05ace5b0d5223a14c823a2d874b55418cf45a695b6b8551154656b710461eb1b89225f18c551d06941292db59ea8e281f1a8e83eb63a82c753f0d4ba3281cfe1c1f1a8e96d845b0b46a3fb0b41d35db1fcd235633708203370a54c350d4dc1d2db0c2a180f8d4fc2a3a870c4511f5b08c69651a8ba1891ad9bb88d21f9c50a6a428583a5b1f01c118587e0e3a0f82c06b6c24a3616c0c82298a842154a46ea2be1196c23046a6362a144466a5b1f7100e7e118460e220580ca21183682e63e4a5e02c8c3f2d0ea3e1d43c167a82184f41c188f47c039f862164a0a86a0557c847c0a989543f0a82a5f1f21c3850941a8857c7dce34151d41b416305361058bef44b152d18c960e096a6c2018fda4843891a6db09f9e9ac38460d9687e533987e2feb92838460714cb4bc15055047c4388dc41e3040ec20b54c1b25553f351d0691ac2a08a210938f80671055046b0d9060f211f7318e7a1f02ac23086c43b66385139880b8302c1f8308c29c54c019c416461a8e99a10b48d4f4211f255bb7)
(br 121
(k 9 13 0x338e628b38580c8ea8bf83a0fd942b2a1499c05064fd8cf41f99c3aa25a6a1692c29630b442ce92092fa24a789e3ada31954356b0fc8429c897c9faa13d8db5945510888fe2899c2c511d452c619353dc500a250b07e3a6a10c08a98287e31198710c0b25094647584430832e188fec64c6730d416613993a2197258d1b0a61f92c261c04894969e0497a4a7e3a0c8be53250287e0310fbe120ea983a4ac243846521f8eaa8463f02a746c5f10c060f1fbe84a1f8c918ce2905211103afa911220a192d1f45312a180a192596b086a2449474962d5517c7d48929420a5ea19085253015cc08a4474946c54bc37058163605a443537309e89e20b881b7125062374f0790a7e220fd843537094972e7a64a540b30ce9cc962b1a0189c7a150420fb308884e0fcd4f430a48bc1222c60887f61049e86218848aa5c3819044e2a62a41a78e2821e8250a550d9f8aa4f20b983f889048d3f8505e220b0c4aa1b3f20cc81615192502a278b4fd843f07b7e2d090532d5d2f554b1db7)
(br 103
(k 9 15 0x525b396c630f430adc2a8819e157cd48225ad8129f8a3a017148402b490a7112c68e224454064ab62882a412db890a1196e64152d8f8161535251d1b03e55511383e2aa88215b27091444ede638064f2502205090ab565b030d16c7c55074b6422ae61f85b711faa896de25048e210b784210ad8493863710482a0a13c2ace1d250750dce4408c9603515f02ace0a218060ae66f006398ab387e1192c54de3a4a054157d16b384a3792d3c74732580d16f281873e51f1cd3c1cd3c8c2fa7a58be4f144345a06f6b612c20543e122510c3192d3c244f256110c1518c7dc46168848110f858116f4f25738d0244f2d8c227b58120521811100c7284a7805610148604544f018056112486043a99c15cc34dcbc8528806910061a1fed034bdcc0f41a06366e18c6a3621085ccc303e152f975d8d0d4820d2789e7e208d4234f6b02a6a1f1b1d0033d350f44c918d43424850f412a2058fe4f1f2452e12e61e80c8b22a79bb580d49454691ab8ef87a38b98d23537031b07dea1cc547a5397c7c5f03990f41a1f07c06e62f95473a72535215bb7)
(k 8 14 0x1041d3f214d632050fc5e80c46c233908480632006c2120fd8604520a5e1cc840db48e6430e0f42b7e31c1ae6d2ba1f87f7e3a208061ab76e185ca81148827a530c4064100f92933874fe154434ae8696b10948962490b3828278ea88ba3f691901a0c8a8285327f689ee6c20144402a98a8347eaa01454050d212f1047e0316c8203104070a861f9ac640b4381a0b29051b0344b4f208220d3985e970e02a9f8e1a9f834154b5d0547e4f0fefc2797a58e84b4112c8a9e035bb737))))))
(br 142
(br 139
(br 150
(k 7 12 0x5c57340d278580e010b83207330321a4f0b2f0044f0b10c7a3fa79bb681e1a92832021a9b80e374d1b0f44f198190f85dedccbc7127882070c95e9f0a539e9bac805dc42cd4231c4d5041f099fd6c2cb882c643313421c2894cc232d89b083e199a8d85c540ca141baf594f0b30a3302c7e0c8a8175e3d99a973d4b12c3205f492b092e331b0731)
(k 9 17 0x58547a05898070bbd9b4356718c286a67184c42ea20d4c431130ba98532f14c18c28a9a9986606c7866da2782a3e19815338f3504c0e038541573332f6713c388547e6a1f8544788c7f32418c85b08398e7928160c56464590c43c26b60703ece2894c66622a0f8fc1a5eaf83e2a411fc3315190ce59334f13219048823f5907d82a259f9a83e4882191043e5e87ad85b3307c0d208caca7b580200824ccda428f433250664ada2096c9e20838048301c6a7e5b337bc5550045b1f214320fc830a193520c825b1fc50f50a02d4c664a6216c324f590546f054fe14326a6e361c4da662d86434362096c8f1b8cac8821a8a81632622f1617e7e5a3994c4127854e61e4385415530108604968a90430a9a78384127878820e1f96e2bd80b411042a1e0980b8d39838044137c906e9ed6068860d150985d1f88c54b410c9454820ec2ce30832020b4544c09122a6160271f0e20b3c54a10482a831911e23cf250b6107310a77e29944d448e18dc3e0260791c31b9ac58da6861090bd4c73048781253054829a1f978381a81cbc243f53330540342d545b1a8b4563c064547e412d104550aae9a978b9b409b08321ab88b86616864b6db0046613af25b0809388c26a858cbd8b8a93cc409438fc5f13c827a21d0417208c9fc3f077b8f024417313dac2d172f0f4614f315927))
(br 125
(k 9 16 0x540699b085eaa1b04e1a22c7b270d97124318b5d170c42489d54cc171f03d93988b84e0aaa864cdc4591282e257106c92062c90a2e398cc1785490b2aa1b9d0b0d7f07c2087e2f1dac270a87c0b8c65419928a88f591f0d210947f0c43455710940217151905eaa15411244e188345c5485a9ccc9d24ac81dc841189e846a65e8847c1e89c1f68f00c8ee4c10d85c6d5571130170d7300ccc150cc1a070a00c330d8c614543dc286842a7254542cf29ee14f40bb981671035cdfc1b06c5c540b1ce9c955f211f8b214210dd78da492c8e236e73a1085c330bb68170939a482e624e2483ea21e83e360b8aa061ae60546c09084aa17150d18c28716d068f41b73e64920c7ae1454cc943c0adc93ad64e89c0d49551547f172fe75111ac24cc84e6afeaa063d9b4ce274f3302a4a0ccc61b1623c5ec64e07e5466da0fe2a1a921388503113117009db40dfcf425031358b139e8a89e1f128665f2e53c4f319d6b07a0104bd895199ab686692aa09c4b2233188b87a583d0b0847c06c4416ea0daa88609ebe9cbe4206019223e1bb686c5c53092a6250b07a270909d4d3ccc108f842850306e061f27ceac812010421b85030da7a398f46e37161ac841bac9e82ca5cf5cc1a819b8d806374f9d0e20b1b199b41b1f1e9284235368020949270f4501773042072e0340b86cc819985d22f082b1e0198c28131985c544b0100cbe232288a9a481e478c65e2e05b6812058454caa019084103174912c2e2131272d)
(br 131
(k 9 15 0x13c1904e7e5a018645aaa2687c1109e9cbe064202368211f0127e9e8502c7e4a920126f493f064423e4f2733003858f178dc4f10ce85a4f108fe4f0fc863c11aa8de734f2f275909ce22509a0208928284b094f1324b9d12c22925093818381f1b1d4630300c19a58faa8271992427590d0b03e0d7319879a84e5a2c84e660f41a1f730f4f0367a14d5436612680838550342c1e89d543cd43307a78274f2d036593d2749a020f5eba048611a998f80427964663f0a2145973e103e07869a81cbc6d15f0a3d59379d06c320593c3c08a49b4360e6781f0c858fd24cc9400bd86e01494d8d061193a81a068c8b5544d024be3e55896be0642020862d422f629984e010704a6613a74046e0663f178ada108dc7f01a6a191fcb5842d5507c2d06a96be06420223c7c5a0c6a6250b0fc3e5312bf8c83e9e66184661225a98610301074914c020714c4f253314cdc01b994c0e108d45c298942c211f3302c6a6f161b8e60f3a360073ce6004bccc0cc847c6f0a4289e6e0c93dce747b00cf430808064f0b40e337b091ed78613d73275987)
(br 133
(k 9 17 0x551080815af2e8b82a10b0e1c152584b0187054152f8193c3f00207691519afc91640200c077c69975d019073117e3207064844b10e180b3b0842108796409018645dcc109186a550393d751a0644b10818085e210d87021310d01c4202ce6612c542f8888f154b1f8361c4b0547e3487e460d03af069031f88854030d87c921c21c3a095e46258ab0e05c1e3303c7e6e075e2a09517184cf253235030d5d0540d0fc57240d01a4b3100c627e2ac211834859e1420814045092c040cd08a85e0576cd37e03110e64b011cc094b155d8707e2a008224b10cfc55840ac78fc3f232167534906c6200bd80237490613f7b016c2621b0cd4c8a90a483609984c41500bd82a0a888fd272634732987a1a94c0714010982cc40adf8d8c2219a807b98a97e7f07d7e1a4ae8611086efc531b944240aa585f015747e2b7e5e0140428ae8a837010843c3406ba97e2a5f909f9a8532fcdf24bd038865d10e543fbf15610540a2302b7e953f00237950d2149674d0a96dd08a942213f284199f908689e068fc848c6d2bcc4b20b8d524178b85e66198042e92008ea6617314b5d0421617998c23500c2db40fdbc611984f08de058042ee6278de060975202531ffb08161080bdc7827d0976545d177252cbd2413f25840917066136139c122e960d76c3d0d21312841a708036f2f0ea07612abd8e118a3d84f65401806f67e0d21598727)
(k 9 14 0x18b19fc3f2101a06c581a3127633f81a422e1fcd43f1900ac69e0fa0c1a189f90998424113007061a405041c359a84ec601b2a6a1881a3127631709c0329dd40d04ed67eaa6a2a84ec69e6618d044c1f998626e6114c6624aa8080600af90430988ad783ae8379d0f69b8a0820e133d05415131043db08a83a68150784cd4324b8cc843f1047e15610d4841e74c40faf83241038617b0861454c49e0393c4f1f33498d0324f7f318354d210324f4d45e28222a8453c3ab19fc644589c24eb1f21332745313c79345e0d62f141c9d1393ba2371cc4e330cc27a237e900b809a8663f178ada0c81c07c14842618442020ebe468dcc29e03eaa6a191086a21170d1fc610f804846310a78fe418348464531ec041ccd246110832661d40c5cb93f8849e221850401b082484c1109a898370a9a8353700e486a4200c2a92009722a9a3f8cd3dc99d6107318704c6b198c818a5454d61e0f899a81b8780467164781e014d03c026687bc22f8fcc4ce2c7c098cc94254f4375f0f4d03c3106808e1188f8be0a3f0699c59a81f2146e2a1e23d7c1a31010623e0c8699a4908a219944843f0be3f210125454d40fcd4f46115250127a01012422f8f462c22a9a0c4543301490767)))))
(br 146
(br 133
(k 9 16 0xca52b201014328356614dc0d0a8040106854a4018685614cc374d23c9a1e8a564009e999384e2581c232997965242980849c30a4a640a6979b88149590500a075f8fa074b0113d7eb2322c8012f4d4b376525da98461aca862354b270193106405ec3f035661524010342b0a008061a038331e2a520041c3d0300d2c9c1f267921a60a018fc1f0a5349062c51386ea64dab0549605014320e12c64193129e1a4803e7a691e4d2709010641f8a828055f1fa881212c6404191047d03014574e0524050640aa234c2c151300a4a9800d5828640087e15204dc021e0a921743a23014073c2534bc1f829447a00d8662007a6ca6e0c47e1a2540c7ecb0292019020a048513d2e41f0207a64eb234cc4031780800c574cc6142580a0bd3030d4fc030292d1e027a018fc3e81f242c81ca805d11663f4c248f0112a06624e035d42a231f97e0ae9c78130b02cfc2706818064788c7e262a620565405bf02ba601492f5333610090cba805270701051029497206478493ac80b030149e014d4375913c0e1776523e93d4c050340c234f273304e4f1f99a58430283d5933bb0be1f84815641a81c35753f0253c011d58422061f83dbab04fc0c3a9f89859993cab58a2352990a1aa8a68d83f0d414dc3f0699832051b8043f0699a9802b9e5e6e010507e0a01194d21403328280a0ce18097a3e88e640f0489a0d0082ca978060a4343f01b28280646b24c89503150a4a625818089625de80a53950d334921)
(br 139
(k 9 13 0x1340a8f816153525135161f9a838c311a9935160886a460745928989a058462a4f251444c4d09ebb732892839780e038bb0a03c857d4428e286f5c4d090099f81ebe42a211642a38a42a2c6cd4070489aa25e6e0540e08d6d8dc4039aa1820c1b1616421509c6a0e3204d343d73134dc0c83938480832090f40ea2048f48f06b0db8f68c61928e1988d6210d9bc2c580e278490a863990231851910a6e35c0a8ce82083465ad1632864448f0727592f426259f5827e5e8c26b7d1f17b0a03f37a7d4b0f12c25a8af4267e0952c3c84bd07e2c3f4286f166a0a44c911b9a873252f192219127516263e462a0be45c79a8bc548b388463108c42a62a260f424e222c467a1a928a87ad86214ac81788e08847c354584ff2308ee42f11151912cd61b90815149cc94a65e0d621915cc78bcbf1aeec3d299ee2f147c850dcf46b08d4f3a2729594f027592901f21b10a6232e2138a429311846a489ccbc94541db0eb2521489c253c270a564258a494bc15334a25d5ea597a5223f24596b27353f0733)
(k 8 13 0x2f06466d6134bc3c233586c4c018ce5419054cc3400d7d44151646e7a0a819987908a2491449242108980a9aa88241c130641c018286484040857d24514d128a2254f17c4c128a93c1cbc5b0943c3513038324f1f4035b0c81d86e4010894c112509eb7721f4d44c0253c353f3d006be1a9f8083b585e1f94e06131ba484e9b9a9e82f1b9f89206023a85e6d9a9f868018b026918b00d2784031cd24bcb909988f9099a587e210866a365c83f510487e0a42134d46c1c051f834096993803119760e4f721b0921223d030a14b980d493705215965)))
(br 144
(br 112
(br 162
(k 9 13 0x2e25dc80e4b12c8f95552bc965b172d16c520b9324607af204038714a5908a6378c25b533b44bd129e1016966bdbca6c31e1682e421192a119096d7842c605e1c522a9842e21034b05a060b40d8566043f6438a419205810d6509e03814b631149601d147f09a5c380e0383594965201ad9084f2cb79b4f6048540601a5859030bddc08050c2de06f600d2c2f030e299ecda2992c7d030bc0ad8ed68b7a3c2300d2e04a4b74c2302d022e109fd7240898180102dec242780f94037b6f04247022987e1081bd8b3030e02247a602abc84a40c2befa06230bad96802039ec2302c08489ede089bc53078713ca6015b03f02108463ef6528a05af612278b49d2a81c089e009540dbc0129833021087e5a0714c0232f70e2a806a62a8480487175b010818fbd8425581294b2f)
(k 9 15 0x934d946ac61d06b2a1bc162fa65acb02eca0b80d2c3a0b9ae35030de0617d32d0745b970207c03a20743cb90e8f81d16b2426c2a63782cb91690e26c22f02da25802d65502d09e9b5f09722d0e84b2d0ca12ed111942dac4f55812901229651680a6f2e40f4a968183a033d17221e54b40d860564258e8b411b292c01b292ee411258e8131f80e54965ac219654d2019d52dac690f60604d8d721d0901e5c8b40c27a20584fd03618137e8b9885b038e8b60708c451401b782407088ba587e53046063f058b968962d3d8040b08805ac6f55290020fabca5143a35852aa039ac742564bc2132874d31096954013d408136512281171d204fe1a90969881482852de10879af65030872d03618113c1e050435e296521c52438a65429212d22c0f6f1d3d598f042060b8625904ca5ac01ac8c6e4b907cb21a42ca0c862ca20565bc7f0644417afacb587119188b8b2478bca41c7410c08de090d43207172f0d45c8840e04810fdecde5e52408320361314b9d))
(k 9 16 0x2908a2d050b6151d168ca680e1d024b4531e2580e8a0663c228381534b52427d8191d01419d32d8101c1d0d9d043710c8e8b41d098f04c191d014058ce996a75b421102fa0d4b00521816500a02c95157b198f15e5d951080a210fc069632078640582dd80b0e5bd3812d49188b8323880ec7c884878e653244241c3e956110d168c81a9116848b8110709804a4130645c09028c20880ad8876107d2193c227f6109af074513c095b0c29e0e13022210d174b0a59204865542d879080b530be050300a06e605b7807d309af0240905024960e13871a612b6c2118146f0640c0b2a01ad80a194b064b642021faa4553d81896ba5b2544b5d052ec0aa5ae8c8b96a49780919066740188d3cd319492744334ee5246b8f070618f030131e8601c16520a421cc2e321a5ac0186655542e12038844301c661c05290435e131e13c247d0502f020bb995e12333a0c83db7c26bc05735515e732921492f18c5c818c4078f4311e5223ca41c146318a7410d78a63c24631085c04dca074c6310d7805635c81208829094a4b28050162e3211a8c0803438c81767c08bc1431519521c52218642905950520a068c9090e291750e299521c5242131e10229550303805810fd8058117154af172f00702478163081c0d78b9030b9020a07870340e0529d3004a28140e1c230bee60a5242925a21944358f80d0b171900965110645cc41ac242e325e0486b5f18a8812106053c409c45c3462333a3190c17105160702c5f3c648b378160342c645c1907098f1d59))
(br 139
(k 8 12 0x199486c940489401197b1486d340ca985a4f5112e9a5314d0c168b804070085d4c640f8ff1c4f0c87d4ccc038c81e07510de3f251847e1f5333c57b04f1100998039f93ccdac038489453a78b4643f07c6f3fed0b69e379fe38220737a999aa948336b0645c6b2959bb16c0e2c8486f1b2504a9a09eb2e63702a41731b8394a184b010b84f07290d9023581c2ee6b23213d2c3e008c86e73378946c6f0387e0fc55bc37dab92909ede16f049ed60759339d)
(br 133
(k 9 17 0x641e068b805868b99bd81cc145c3564088547301330644b0a896c7058099aa9490e5b10c17190fc325b00834cdec15014040c9da662a015529530a2008cbd86e2980948a2369a5d89e3fc901d74030e606090f5b033c94f4b264b6078ff2484730b8dc3f37824e6269b846050fdeccd775e1567b4d3f049cc2106d34de3400b7e431b533dc38e62780e7ea60867e035f0c814dc55332917c6bbeae48c8ab62206e7e409343ca6be16d32c92304c1e962e8c3a64b071cca22e120385c25838af5fb4c354b7b175d19016c2688ab1a6e0dc2f0ea6408c26e08c3c7e8137c6a68a414030421e460521c815b5315455813994998a8060192c644b0c85d8717d6c0ccc1906c420a00c963255829b806259f82a3c81815cccca43788c2905374d17f66209be0a52114642115552960afe154420a193d80a531e10a1866b6a60212c51170912ccc4b15e2a3f17190121e011cc322e4a92c175b33030fc02b0878155d5987eaa59909b8210f332c8185ecfc64288dd5430e7b9828d130e7998bc08de1091902092ccdc020a9a2fecc6f0b82a7d4a818e64780828191501a58f67f0e1f44266175b530d49)
(k 9 17 0x3c1f131041e1f6b274522e57c12920f8996453035d401291021e2043c347b3980a49981972248784c292e4260f491c426a6664603564a6204e640a88482a2e4fe1a163202ce606530161b0266922e2680f0384866ec199d3ad2211042351f0d4b6210d064425b019d3302ea20f998331f2500ef69b8a23454129457c4c27888d603278230327aa8f8d65501042351f064b6029080ce99948320c808320f15324b6b310944212dca86a21130541d7c0948f245bb903a78c6210d4065b0cbf8680f030aa07022a9480191c0823031fbda1c55292d889020e6060795426bd0ef60193c5f212a948f83e29052877f21c840c109f8c8feb60216d8d660c82eb6fe210d33494b01a320cce89425530946c0482fb084a68873a257b0144a360be0d27934244a4605258b32db0809128fc68045f278be4f03088c2111f046c21a01cf730210d8100a7e2127a69ba48782f8dca692290d88838520284f06e78c82674210173d240d04402522180674dd64170166a3e590442a9f8140425aa8f9498a0094a981fbb07ca4364a0f9bc0c8687c241912c7c042103c220d0900a16871f810220d6f250841903c396d4c12e9d3c0a3f01c32221f81404111192ce6811f29493345)))))))

set_option maxHeartbeats 2000000 in
theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro c hr hb h0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, false), (125, true), (138, true), (105, false), (96, false), (108, true), (141, false)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, true), (172, false), (170, false), (166, false), (160, true)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, true), (172, false), (170, false), (166, false), (160, false), (168, true)]) closed2 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, true), (172, false), (170, false), (166, false), (160, false), (168, false), (164, true)]) closed3 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h

end OMA.Board238

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := OMA.Board238.result
