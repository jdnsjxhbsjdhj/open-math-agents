import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
A stronger result. We leave cell 125 unassigned on every input board.
Even then, no extension avoids both progressions. The final theorem
specializes this stronger claim to the stated hypothesis.

Use a search tree whose left edge assigns red and right edge assigns blue.
At a stored leaf the checker alternates forcing from red pairs and from
sixteen-term windows. It also looks ahead at up to five more binary choices. After each pass
the checker retains only the unresolved boards. This adapts the compaction
argument of @bigdegenenergy for the 279-cell case to 238 cells.
Source https://github.com/lefttosolve2/open-math-agents/blob/f52030a916d7656d2509e415742eed565a74b1ee/proofs/Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H1.lean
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
def choices : Nat := 0xebdd85807f7e7c7b79787572706f6e6d69670906e60ce8078204e4130805e900e70bec0a03ed01e5e3ea02dfe2d8dc1410da1b0e11d1dbd0d71dded615e0d9e1d40f12cf1a160d17c9d5c7222dcdce1c18211fc8d22726d320191e2f29c62528bbc27673c5c0ccbf74ca37c3bd3330c4cb7a24be2eb5b2ad813432232bb4b62c367db73dbcb1b9393e6a9238aba5b8c14ba7886665778442ae68869f3b5a62878d98a66b6c41b05b61aa57913a453f2aa04746505dac534483358b568c93ba6499b38a49a44d31895e52968ea163949da940a243484caf9e8f9b514a5c3c9c71605f4e54a85859979a4f5590a395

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
      let off := Nat.shiftLeft 480 g
      let keep := low off
      let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
      let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
      ⟨Nat.add l.count r.count, joinBits (Nat.mul 480 l.count) l.red r.red,
        joinBits (Nat.mul 480 l.count) l.blue r.blue⟩

private lemma nonzero_mask {a i : Nat} (h : Bit a i) : Nat.beq a 0 = false := by
  cases e : Nat.beq a 0 with
  | false => rfl
  | true =>
    have hz := Nat.beq_eq.mp e
    simp [hz, Bit] at h

private lemma compact_cover {c : Nat → Bool} :
    ∀ (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → Bit a (480 * j) →
      Fact 238 c true j s.1 → Fact 238 c false j s.2 →
      ∃ k < (compact g a s).count, Fact 238 c true k (compact g a s).red ∧
        Fact 238 c false k (compact g a s).blue := by
  intro g
  induction g with
  | zero =>
    intro a s j hj ha hr hb
    rw [compact, nonzero_mask ha]
    exact ⟨j, by simpa using hj, hr, hb⟩
  | succ g ih =>
    intro a s j hj ha hr hb
    let off := Nat.shiftLeft 480 g
    let keep := low off
    let l := compact g (Nat.land a keep) (Nat.land s.1 keep, Nat.land s.2 keep)
    let r := compact g (Nat.shiftRight a off) (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off)
    have hoff : off = 480 * 2 ^ g := tiles_shift_eq g
    rw [compact, nonzero_mask ha]
    change ∃ k < l.count + r.count, Fact 238 c true k (joinBits (480*l.count) l.red r.red) ∧
      Fact 238 c false k (joinBits (480*l.count) l.blue r.blue)
    by_cases hleft : j < 2 ^ g
    · have ha' : Bit (Nat.land a keep) (480*j) := bit_and.mpr ⟨ha, bit_low.mpr (by omega)⟩
      obtain ⟨k,hk,hfr,hfb⟩ :=
        ih _ (Nat.land s.1 keep, Nat.land s.2 keep) j hleft ha' (fact_and_left hr) (fact_and_left hb)
      change k < l.count at hk
      refine ⟨k, by omega, ?_, ?_⟩
      · intro x hx h
        exact hfr x hx ((join_lo (by omega : 480*k+x < 480*l.count)).mp h)
      · intro x hx h
        exact hfb x hx ((join_lo (by omega : 480*k+x < 480*l.count)).mp h)
    · let j' := j - 2 ^ g
      have hj' : j' < 2 ^ g := by
        rw [Nat.pow_succ] at hj
        dsimp [j']
        omega
      have hshift (x : Nat) : 480*j' + x + off = 480*j + x := by
        dsimp [j']
        omega
      have ha' : Bit (Nat.shiftRight a off) (480*j') :=
        bit_down.mpr (by simpa only [Nat.add_zero] using (hshift 0).symm ▸ ha)
      have shiftFact {v : Bool} {m : Nat} (hf : Fact 238 c v j m) :
          Fact 238 c v j' (Nat.shiftRight m off) := by
        intro x hx h
        have hx' := bit_down.mp h
        change Bit m (480*j'+x+off) at hx'
        rw [hshift] at hx'
        exact hf x hx hx'
      obtain ⟨k,hk,hfr,hfb⟩ := ih _ (Nat.shiftRight s.1 off, Nat.shiftRight s.2 off) j' hj' ha'
        (shiftFact hr) (shiftFact hb)
      change k < r.count at hk
      refine ⟨l.count+k, by omega, ?_, ?_⟩
      · intro x hx h
        have hc := (join_hi (by omega : 480*l.count ≤ 480*(l.count+k)+x)).mp h
        exact hfr x hx (by
          change Bit r.red (480*(l.count+k)+x-480*l.count) at hc
          rwa [show 480*(l.count+k)+x-480*l.count = 480*k+x by omega] at hc)
      · intro x hx h
        have hc := (join_hi (by omega : 480*l.count ≤ 480*(l.count+k)+x)).mp h
        exact hfb x hx (by
          change Bit r.blue (480*(l.count+k)+x-480*l.count) at hc
          rwa [show 480*(l.count+k)+x-480*l.count = 480*k+x by omega] at hc)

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

private def active (g n : Nat) : Nat := Nat.land (tiles g 1) (low (Nat.mul 480 n))

private lemma active_bit {g n j : Nat} (hj : j < 2 ^ g) (hn : j < n) :
    Bit (active g n) (480*j) := by
  refine bit_and.mpr ⟨?_, bit_low.mpr (Nat.mul_lt_mul_of_pos_left hn (by decide : 0 < 480))⟩
  exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 480)).mpr
    (by simp [Bit] : Bit 1 0)

private def unresolved (a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (diffuse 8 (Nat.land s.1 s.2)))

private lemma unresolved_bit {g j c a s} (hj : j < 2 ^ g) (hs : StateOk 238 g j c s)
    (ha : Bit a (480 * j)) : Bit (unresolved a s) (480 * j) := by
  apply bit_and.mpr
  refine ⟨ha, ?_⟩
  unfold Bit
  rw [testBit_xor', show a.testBit (480 * j) = true from ha]
  cases eq : (diffuse 8 (Nat.land s.1 s.2)).testBit (480 * j) with
  | false => rfl
  | true =>
    exfalso
    obtain ⟨x, hx, hb⟩ := (diffuse_bit 8 (Nat.land s.1 s.2) (480 * j)).mp eq
    obtain ⟨hr, hb⟩ := bit_and.mp hb
    have hlt : x < 238 := by
      by_contra! h
      exact hs.2.2.1 j x hj h (by omega) hr
    exact Bool.noConfusion ((hs.1 x hlt hr).symm.trans (hs.2.1 x hlt hb))

private def clipped (g : Nat) (r b : Nat) : Nat × Nat :=
  let M := tiles g (low 238)
  (Nat.land r M, Nat.land b M)

private lemma clip_sound {c : Nat → Bool} {g j r b : Nat}
    (hr : Fact 238 c true j r) (hb : Fact 238 c false j b) :
    StateOk 238 g j c (clipped g r b) := by
  have hM := tiles_bound g (low_lt_480 (by decide : 238 ≤ 238))
  exact ⟨fact_and_left hr, fact_and_left hb, masked_and_M (by decide),
    masked_and_M (by decide), land_lt_of_lt hM, land_lt_of_lt hM⟩

private def trail : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, _ => false
  | fuel :: tail, g, a, s =>
    let t := advance 0 g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    match Nat.beq a' 0 with
    | true => true
    | false =>
      let z := compact g a' t
      let g' := width z.count
      let u := active g' z.count
      trail tail (Nat.add g' 1) (Nat.lor u (Nat.shiftLeft u (Nat.shiftLeft 480 g')))
        (splitLanes g' (tiles g' (low 238)) (clipped g' z.red z.blue))

private lemma trail_sound {c : Nat → Bool} (hn : ¬ Goal 0 238 c) :
    ∀ (rounds : List Nat) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g → StateOk 238 g j c s → Bit a (480 * j) →
      trail rounds g a s = true → False := by
  intro rounds
  induction rounds with
  | nil =>
    intro g a s j hj hs ha h
    simp [trail] at h
  | cons fuel rounds ih =>
    intro g a s j hj hs ha h
    let t := advance 0 g (tiles g (low 238)) fuel s
    let a' := unresolved a t
    let z := compact g a' t
    let g' := width z.count
    let u := active g' z.count
    have ht : StateOk 238 g j c t := advance_sound (by decide) hj hn fuel s hs
    have ha' : Bit a' (480 * j) := unresolved_bit hj ht ha
    obtain ⟨k, hk, hfr, hfb⟩ := compact_cover g a' t j hj ha' ht.1 ht.2.1
    change k < z.count at hk
    have hk' : k < 2 ^ g' := lt_of_lt_of_le hk (width_ge z.count)
    have hclip : StateOk 238 g' k c (clipped g' z.red z.blue) := clip_sound hfr hfb
    obtain ⟨k', hk'', hbound, hst⟩ :=
      splitLanes_sound (by decide) hk' hclip hclip.2.2.1 hclip.2.2.2.1
        hclip.2.2.2.2.1 hclip.2.2.2.2.2
    have hact := active_step hk'' (active_bit hk' hk)
    rw [← tiles_shift_eq] at hact
    change (match Nat.beq a' 0 with | true => true | false => _) = true at h
    rw [nonzero_mask ha'] at h
    exact ih _ _ _ _ hbound hst hact h

private def rejectFast (g h code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add h 1) code s
  (Nat.ble z.size (Nat.shiftLeft 1 g)) &&
    trail [3, 2, 2, 2, 2, 5] g (active g z.size) (clipped g z.red z.blue)

private lemma rejectFast_sound {g h code : Nat} {s : Nat × Nat}
    (hchk : rejectFast g h code s = true) : ClosedState 0 238 s := by
  intro c hn fr fb
  obtain ⟨hz, htrail⟩ := Bool.and_eq_true_iff.mp hchk
  let z := collect (h + 1) code s
  have hsize : z.size ≤ 2 ^ g := by
    have hshift : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hz
    simpa [Nat.shiftLeft_eq] using hshift
  obtain ⟨_, j, hj, hfr, hfb⟩ :=
    collect_cover (by decide : 238 ≤ 238) (h+1) code s fr fb
  change j < z.size at hj
  have hj' : j < 2 ^ g := lt_of_lt_of_le hj hsize
  exact trail_sound hn [3, 2, 2, 2, 2, 5] _ _ _ j hj' (clip_sound hfr hfb) (active_bit hj' hj) htrail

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
    (hk : rejectFast g h c s = true := by decide +kernel) : ClosedState 0 238 s :=
  rejectFast_sound hk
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
private theorem closed0 : ClosedState 0 238 (0x2410220c000000000000000000000000000, 0x20c1010000000000000000000000000000) :=
(br 98
(k 7 11 0x1f8d90e3fd770543f0ffc8ff0262a0fdc501517131c22a6f2e057ae660ff4547d240ff52a2a2545452c397ef3c295283fd8713dc8290ff47c1fedbe41febba8aa82e2a91c3c4a004bf6ea4b82ad6bda5c9721e13a442e20eee4fce634154cf69818d5c8a52c8a6343da387fa1e020ec7fa8d1d49d440a9b8e357e891e3f7c338cfe8e2e40fbe36b802297f1fe82a0d696444e0f2b1931)
(br 96
(k 7 10 0x55ccc306f86521e05c381519244a22df7c7461e1dcdb6e618ffe1cc438e94a3c109f652e61b65452caf1c38955fc952609e25347c61eaa08b4b465b8d405d2d1ac8455b8aa174b2a2a82a07d87389d1a8e7887822fc30911d4a22e18e6010a2e605b4d2e78cda5618c92a192a88e0bbd154cd289be469e5ed087e314556948e0fb2f11c45c3298d)
(br 95
(k 7 11 0x1f9b43d86ecfbf7098a83f1703ecfb0fe16262a3fd771dc2a548262a07faa20ff4555fbae07c4c0fc18589713152b03fea2289b981fd914a4008ff48e5efe920a807f8a81f098aa3e75c7b84c578c149caec177704c54ac470989bf7098a80ff87fa524efe62017a36694a04a773247c32707df181da387fa52b97f8d)
(k 7 11 0x4761887151a73c34a3c4bce6d2fa5154a4490bb9120d47b4242fe9440af3d1847c309730aa2bbb1a2492fcc4aca4490dc4cbb51124544907cdddf0c18a39da0212fda02155451f0c084e554a41304fb486563fd0fa900aa293a482a12084bd860bdfca31508a52a2aa0c33945a34aa4879322284bd3c23f0a55a550fd1db4690f6452955158db5))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch4 : ClosedState 0 238 (0x12028c000000000000000000000000000, 0x24c3010000000000000000000000000000) :=
(br 96
(br 142
(k 7 10 0x2505597e84b48de3b87e79521dc3c140fcd2908e375301a6e020dc246fe31bf3414fc2ae08844a2a4954c2d97b5fac34ad8f4c2079482bc803eb3ac0dc3f7523bf59fe43406d8d3fcf486f2d36f9d6a0c141c0073e1e620b6fa61005fd946d15091b403f7cc141c091890631258d41)
(k 8 12 0x110f2b052372b27c2b370522f94f8886eba0a7a155d6a94d01c142a5365cc475a692e0a2212855743471608010f0d003bbd486d785a46d188dab411c43bd5aad4a695637ddc0797c6cb88e3bd5cf80aae845f457c191e7ff0c3ea8d23d5f6fabfd0a43e3babd971f5712389740b4be5fad256854ba1c4dfe25cdf64f977ab37053f002efc1082beb60b80e822637cb44a068047fde04c3625dc2d9d84d12ada08b63f0d2b60f41018db7))
(br 98
(br 134
(k 8 13 0x455287e0507f820507f82250283ee8c03e427f8205511c44a05b929013452f4fd0ca300662e2250fc143d8402a6e8a0b0e16f390dd248a0f859aac89e09914c42bbb92415cd233130331211cc19c8b79ab88624980f033107d2484eb690bf6055653cd7041514a727e0a020c454b220525042a94c3831398d0c2163097ef3c0fd561c0fce45fb558db90aa160626e528a2e47c41433f514d)
(br 144
(k 8 12 0x124ddc424e3f6925d174de5c24b890eba24cba6f2e7a04eac8e0786623c9a486607908883d07e88f1e72761742bce09326098ac79c9b80e5ce3cbc37c79e83bafee3cb9c5bf2905daf8e524842a821604c5407f28df9a4210292875d0b379899c8a9b8086931e427215410721ef311f345340a1c3f6528a6fb140ab71f781111f12e227521174609c514ab10d1fe6e735a103eeba0dd1f02a539153f)
(k 8 12 0x1466f204e60205977722ab786a3f73150310dc2c368c79894dc113f010f094cd489aa082f85928013b00276017f808590c79c86282e23d82c3d01602727602c040b5f2911570910141072290c504049450a0831412b5426e4a0995c85c4438a942284c5044c10684c51ceb0034731a10a9be08a1131d6728e0941331a10024339438a9b86a2882055041aa085897eb0547b314127cf382a0a42fac4946a0dc8aa07858aa87eb07f72616b91ad27f41514d)))
(br 99
(br 137
(k 7 11 0x2b9fcef432898421bf9451402ebeaeba162d9448a084d42c09189fd085183184d751310f02b91352bcfe184dc5c1310a29881fcdf2725d57d8baea7e2a6186214816c22f460c6f45edcf19fe041fdc98544084b717bf5b6187ec229698d)
(br 144
(k 6 9 0xcc8d5d1d2663990a482f90bf833a573150ad37752bc54fc3cccc1c15ada86a28d5d05e02eb0dabb1c83a18beb6920b62f11286c3e626af1545)
(br 74
(k 7 11 0x11e9c56921d6a28d575d0be560d51a418d595755c2c05404016102a57a32201f341bde80847bd61430c506730f0060e1a4fe5e288540c07ac310257a2383a1a5c690c4df2bd2375415075f5b4507605862a3420f03e34042e859aa07284bf60f8d5bb7)
(k 7 11 0x15c2480db8925d36836af57d3c7e36838aa29423ac682e8d32ae8eb09c16906249a716c1e3ac9217436e2844c3147450a7491f0868b5e1269ceb45a17102624d0abd1423ad83ea101b72d21073c305fa5e0a9a4457319aef934bfac8094e14c02868ac26782a4fd12b35))))
(br 100
(br 84
(k 7 11 0x3437a50343f7339d46491a93958195ec7e2e6e0b66ef7d61b8b65e1b9a8fc2d342f81f4e53cbc6b1e1613816220583fcf40e4deb4559f42e3cfc14050ca59988124f1fbf862aa7337e72b4163cc1fe73bf954dce409e082c55057945)
(br 91
(k 6 10 0x9a0b82f94be827f48fe46e2e4aae02ee6039e892d5a79d84ab6ae02128ad71929495ae70aa11cb36c09f8af370afee0fd02e3c75ad3905)
(k 8 11 0x2e1c8613517810ae522b9b82b170728b5e184d55ea4352b8163945eb270169a450020b3b09a16008bf4dd5c243b9443f0bb712e09e3c2c8414a901a9d858b8480b170fa16524eae220d49cea56a896e450392893f46a1a0a2b8ae5225e4cdc1aab8b85928aea50fc141f82b08d2014ef343f0b90c573b4f0109731dc05f39485c4d148e377288280604690dc37e73f09b2277170909a57172bc0b57c50ae15e0c7e9fd1751a987)))
(br 101
(br 89
(k 7 10 0x8320d54a1419883e509f81705ccd543315c5c453c172a80a15a987d242b9d8fc45f42c1f2b42149050fc573100aae43be0cc7c3f2b94e3f1f210b07c622b9089bb805bb8453c0bd48148a7a1594e8a6202eaa11a9168050b156b5431e7e2a024f25e53988050b9b9e82becf77cad7b3f61)
(k 7 10 0x29c0b82eaab61214e8a9e01a72aa3abb9f8a8160163f3927610724e5504ec29352188f2922b4204d39150b3a46202d34560875e6e8a72188bd4b283f11d34ae160167e562a05c4e1a1f80b47174d142058a9f95816af520150b398f054ae0d05b8f390b3b02f210b3f0511))
(br 104
(br 89
(k 8 12 0xc5ecaf18a282e792b422578b8058983df20c4ddc1d84c340d1144c0d57eeb80ff948a7210880823efdb914340c4d03f21be43f0197f43f6132909a2e390d5551037569fbb8c422518053d79491507a92711344d1b95bd80e83450a14ff9c9c42b53819fb0876d08ce0c39418b82a0d028380cc7df41fe108bbb81dc0a0c2cf68acdf29a07c1fe0cca64fcc159e93a483b14908422e028a8882e4180ff071fe28ae0501434294d5118a0e2a0cc42170fd96c71c14f550b)
(k 7 11 0x1369c7c26848c593073903f9609e9c9a727e0fc1555070fe0c2a8480d4f62839ca280d5509fa22c19781f1fe59142edc4d056eb3be41cd4a301fd43551ac8f49d240fc2d6c0a2a8c20b5b5707e8e0fda45d341fb481fb49542f142a03fe2ea30e2b8c2d7790c45c238682c2385958140b5729015ce6f8596f427e4e5083fa10580bcb152b054142df6c2f96e9570711))
(k 5 8 0x15014011595e842c014542ddc00759370b2b08ef52c8582a48990b00d3b0b49b7)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch21 : ClosedState 0 238 (0x30028c000000000000000000000000000, 0x24e3010000000000000000000000000000) :=
(br 99
(br 137
(k 7 12 0x188785ba9430bacac62e83c5b5515089135bc30868f722a826b63b29059012d8998edc4713de2865e8090607954c56c1b218b40206e7c2ab7868a0655d4f41df89255970aa2fa7e6fd2e52162889f0568c3c3ffa8a49225b90c5183fc553e1e28ef4fea26210da40a95f5dc62f75da68c9919350a3422a774169f288783503fe62260d64499113ba0fda35915550d)
(br 149
(k 7 12 0x320bdfcb6039100c3c178482f57c9ab4828e7cc43c03514fc80602fd09690d6441e5e024693ff97a0c693567f835910b3461e9f927f80c40d46841ac885e5381a88aea818d95a4d4b70584ac61f1601547cac9a864651658d3ed25b98c150693f9a920368c59cd310f0328f90121887e46a4feaa3e419692f2e40fc8d4bcd21a1a4242feabfc9fd50351bd)
(k 8 11 0x2859436e05ec605cf08b3e00e4a8ab763590f0052287a484f91310dd4cc8dc8177f59071906b222489113077f0936e1460ff2aa28a819459f0f16e01c3f2060a83f2aaa3721a0598c97145740aef8cc0f0d09266063ff0a29203fc76afb05437ea160a01acb220f11c5fa60807e501c1eb21a248a20e0a0ff0bc2f092441fe200e440351072d454301a348bc5d1889bd82d5c191c4ba16c60ffc073541f94907fe1e061273407b90b0529)))
(br 98
(br 97
(k 7 12 0x15ca4330bc38a749a30102c2fdbb4f4570298ca5e443928f28705015ca43f2d302870f6ec0b0e2ae7af222d60588ab60c48b427a2b88a92fe1ec0866811242b9e88bcc38c805490344fd29e0c1718ca4f441bca9c2f2e660a41fa8f11e8a4fd29e0ce4575d852662200171571c58cf41a0dce4f2a745310f)
(br 95
(k 8 13 0x1b8a98829474d042220a24c36be036ee5fd1244c27e4a54f06089dd3efc0fa480127f8811124afec5f23b544ec2789a041f06eae0ddcbc1b8ec4419a681524331b8c62eef2e1604cbc76009b866521444471315708f90edfd45221fd44770fcd4d0d071299707c8e160d2de726e15fa69d72d99ade0a05c39333103e160fb88890ebaae7a2d8f43b8c4e63c18b373c31930a10a9ea3fd1e057cd4262726e0dd2e2f6180893770bd130131a5a745)
(br 89
(k 7 12 0xffc8a4fd29e0c1700a0142d8f8c1f38d38e22e6618cf4e5dc1643d2905a30affbd2aa885207ccc2b4e02921e863479e9b79a6e0295c771bcf58ca40b0520ff89fec67af2223b90237e688a37d9be43b88a2fd3701ff17e9be9ef457229e80857fde95544095ddc437456305945c111471570da331)
(k 8 11 0x510502b2e9aba111a42697f4d2034165e9751e72905bb9050a44d18ca4dfa0845f277710b10d1418e0444f5e412e169aba2e0ffd063c801979149010a7b899bbd381b0b15a728a5380517c859160c3880a74004e42ee2ae29c3969c108e421b254531014051100a222a13a4569c129c168c18e68626f908a63aa6685fb7953aa92cb8227180801050e447940de5c3e0a114e24a6206f8c2fd1d88e682ca29290e14a482ea8e9dd24e1f60b9981b25310e4393ff80241a0473c277e311693d6f))))
(br 95
(br 140
(br 71
(k 6 10 0x3bec0bfe61b9caca280ead04d724b6e0b5b00399c185949da01e53aeede31641787f6ad81f46622afea08b882fed0b693d)
(k 8 11 0x528f42c5cad8f43fb07294ed3d371c4f60b291dab606ed617e8b9e816669e9488e5b0bc04523fb6905c1707bae2917c928297b571c4397b0e514dc1e87f637808f63d37390036e1b9e8b87a3356c7f60fca3783db2d68a4139e9b9c83fae87ecb61b80838faab8f54bae9b9e85b83b7176959062059e817f68d2b27a6e721e96c972dcbc3d2de196f1e37011716ef30f88a12dbe6ad83897f51a5c40dd9f272f603de34fceb9def3ed0b290f))
(br 154
(k 7 11 0x264b61a012943d6b00a28768bae8bbba5c811ed3d14bc9da0124ca43c0d05d6508af94ccab8d76b09d223d34c6783c4addc8d357f98a378de69ae6fb929050a5320f1325207dbf83b2f5cf68ba07c781e6eb605e441ac98df3ea072ba4fd1dd3c4c869a898770227a4c894caec1eba68098ba8484172b87ccc1ad0c986f0115a7)
(br 168
(k 8 13 0x2644193abae82e051ff868b602e625d0d577b1062e0e45d26dc370660e1b9bf7cc2524e68d2796d4505c29edc22dbc18964cc43493ae80f1749510ec269788ab2b6178453753ac808a403affc0cce45d5702ac934ffa0ba39271724e68620b83ee86bf8497b1ec1243d32621a9a25d24141cf99f431038626fce0387ff3312e928fe53b6a4a28a802e934e036e0dd6e2eabac8aeb78913417bd0520fd1cf19a478a6ad87868a7e74494e924797e453c4be95c7d1964c65798f3dea715374577)
(br 175
(k 7 11 0xd40d1b5164422a3e6042d8b20a7a29c06dc48c480ff1e68781ed21a0081bae03f340fb0347bafc60e595a41b499a42bc7b6ada2bb96e00837d453a7c18030206852afdd77683bd3808a74fe83d02aff0a4175380a7b4a885216e91595f16eb2da1f5b02e29591169225d255f34e027bb4d124980fba03f28ae6569590d7f)
(k 7 10 0xae050571753db8ae7a0216c9b120dc140f82ee2221baeabac8683d790932d5906e241d4e8a13c04690d30d72619737a4f01116943fcc9ae1e690ddf510043d0506a0ffc1b2e9a0dd727a1c868281eebbc94b4e07ff5a490745df01480bd8353407fe4a499705036ebd28394b4e8a0fd15)))))
(br 97
(br 89
(k 7 11 0xe4ddf4450368abf0622adc945389f28933490027a0700a5fccb83701149e9461f837d0b14e071f5780d37d90621872d95e8a2ba0c83349298898f25e038023e16ee478bc37590f25e186726eb27a188dc5b888b808117b1542ded0b2963)
(k 8 11 0x63b720c762f0b1ddae31f69e83fb18fb56c050caae050b0ba4ec602d5c0a02e33117b0bc7a16c6f25205d4e5e6197f4a718c5d640c7ca2e3194888720595cc62ecb022dc94250b0a58e1c18d64dc59a7124a68c041ea28140fec448a050dc043a964043d4502898ae050f514bddc2ec49a62e82e58523d022ae055b790b0070b5b0162e2c81cb4ac9282e3c6e7a1a42b88bcbd8edd30b29636b))
(br 96
(br 85
(k 6 8 0x2a1e6f03c3437a19aa280b432b43c3cd1416866a1e41694878588b1831afc1807bba287ff5a3787911e700f77cf830b05)
(k 8 11 0x26c882185a6805a45c31914f4550236eb63db93c59a0165e9e6b9eb4a185b6ba2adc1ddc8765e11f26fd3e9c75c2d35e40b0c6d3ce1e826bbdc858b22ab5a28451ff8ee161dd6edf5c03f60a3bb18594bcc388a10772f2290516e2185eb96e2e0594b1805165ae8af217156f0227a0887d4530c2ddc9fa3108605a6f881607fc9463113dd70110b6311c1dcbc2d34c71e5b8169a0442d8fd45c0681fb0b551dc0b110525cef710443d770b63290f))
(br 100
(k 8 11 0x2b44d39002d3d35a50c5c134dce405a68b8a8058ca026b176905544447525da423b69d5ac050160a57211a4fe351751133462668c4335370d27f511a9c89a05ab816c62eca154629a51144fe4cd1b8ca40b244a26e722a4e488150bf4ef962b5a594691559fb229a2a80317eb4a880682f2cda9a015ac02a7a88162a6be5d379ca4511dc6927a8ab827a8938458cb706e0209f22b2b6297b10cee150d05fb4a7a897237e8afaf22002bfb37cb0b4d1787)
(k 8 12 0xe5e49e0e8a4901c922a01e0d6e41a4a88d229106a22e5bbc88606e861ad20f51c37636b09d3b435100b9bb19ebc9383fb21944f20e0a90c14f98e4f6b7636f110aef6329066219a4a28050b4347ae27b0cc923489cc5150c0715c5747e9887b5711630c43100131a70babfef44d1eca554f30883a882200a521ff05e8cf2922a01433ef8302f2f5a0c72e2e7d0631797ad3705dd21f09ebc114f43fea31549770f)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch40 : ClosedState 0 238 (0x2000010028c000000000000000000000000000, 0x26e3010000000000000000000000000000) :=
(br 148
(br 144
(k 7 11 0x2f7116f7dd42afa47f24514a5e53dcef8a8363b017ea5c3fa1fbab06dea10e5d721fddf3703e17a0ba9be07e94bc77e11507c86699a1f022203fa10d2d69c83787f4e4237601b9dc081f4b5a721088a884b87f77c29f7f6d7f2073561fb0defc0e6e43fa5597efbeba817a18ffc1b81889022d86e734a875d159f)
(br 156
(k 6 11 0x7859d40b53cf8316945952b753c395215a081ff9a8c69f4443a5a120403fe1ffde8790c0c86e1beac1d12b538168d4d150161e2b025342be70248d315b831c12b411b)
(br 162
(br 96
(k 6 9 0x2b3e60a18a303ddc340a869c78445a1e095816054377c8b05745bfce179d08117e8891661d5b8b18d261d581ac3994d)
(k 8 12 0x11bb28807fb443f2a5439889a06d28a5e126439810d42377a2037851ff8a18e3f23d03c8f9a50d69b0203fe1cc4bd3bdc20fec383ff35e881b4b2e2a09f27c9c9bece1110399fe147f9be68a19bf3a38b181e3bcfa6988e10c82b11bd608343fa135ad16abd1971708ff9f10d3e624f90c4f95d034062a0a81e60e8cf86887f434d1c1432b03fa1ae8ce8c31963059988ef79c7e67f445fab927dac3b688690eedc34dad))
(k 8 13 0x1ce50b9f44778c806e207f4b6944b93e44d0b5b05c4e858493e0b1502a6a0941c111421906b7bd3e305142ecc8e7bc0ed47044be0b7e41ff176967c8d3b8441f22a16a9c394511e8ab616a9c049ca2d2d0f086a4d0c4721c9bec39e9190d4749c4e4b953988c8629b3e04d0fdfbce96f82164b84d16f48608ffc6419df37dbbeb4c10b0ad3a19277041ffa6cf8a9a218dc5de9fbd0b94d9f3d42d6c05db8169b823630d345bb88b6948f159da9a264bc176f82269ee5b8bfc5c11d19da1ab))))
(br 99
(br 76
(br 169
(k 5 7 0xc28f9bd167b5ecae46943322068d66517503ff133363403510fb7)
(br 97
(k 4 7 0x1fc06e29fd1b46314fecb222df14258d0f)
(k 8 13 0x49131ffbc2dbfb88561b8be4b68a2d8adec48bf96cbc689586815250c90cb601a2f930adc5fe1144cae6107e9c43c0c811b96c2cdb835353f203d233e4f99f22fd1341fe244644d7b01e328ac201e8f951b705ca3e5453451cd27c4081d682b8183fc0da307e9463fc9023240928ffc3d5fe09a1e2e1468f95103e3413634deb41422a8a261f2b83f41fe24a340614522c2a37100c289ca8dc6b40183fc0687d183f67c5b878479f5b98c19a747c96c1b9c714a12fc3e7cac7fe6f9bd007ff3f7a5ef18c2562b221284591195bd5)))
(br 67
(k 8 14 0x1f42e75bd69030a28bf45fdbd5116e765fb0ead23d95f2c30b759690c978637b186def4df202f134919d5022d0b4dea1810a4828eb6e779a1ec30858e76e5f9e27f8155917b47540aa3e4dfb0541502a576fd3fc8322cb982a56dfb97f86359158631ff8682aa715bd8ca15455b9be6f644ed1da6fd3b6192248f68a15b8ca16cff690edfd64ed0a33e3200b6550b3fda4feb21a9a3a8a3610165609986df16843fa28430cd65a58ce1186443ff0982c2d2185f40bc5a32b658b)
(br 58
(k 7 11 0x9025f449c528828d097ed9a8b8d1249700f030ff827fc6d2a2851490959a0d87c6db908a17b124a245c6a284d8db76de1092f60eb9a0f8db702c5094e42936e5e0d84fafa499cb8f8158ca481947314a29a16834990b5765116ae28828d24097ec75cd4d8d5d)
(br 166
(k 8 11 0x11ab70c60bb7e90247fe0b82e2c9e66fd1340a2f9377d06e2fce235359b5aba07d13333fc8ba2ed68cc0515f314464538f8fe02cf998a2ba144bf62a429238a356e46adfa402848ffc17738cb3e8b85946f30541fb0ff82a408bf48bd69488492ae8661fccc055d213554e355f414514d15495fc8120e24a75b78d3a43f899088f05530cc7d244912432929251c8439928dc751452416b4751b0590b4d0940be924db86ec62eba4fd)
(k 8 12 0x22a4828d085c4edcb70148a521fc13514904e0b888b5e835141829f91fd89dba982ea9194b7058b9cb188d052355c370d04cc6929251c8d57b709a42570d89107fadc5c2d7428a28a3e62103c178b6903c0f05e2da5df628805490f29204121cf343c6a8b872ea0ca0f92bad84b4ac8d5491904a8a1c8ffc459283c39518d02c5b45007f227f9bf565a56edc2408735021e3887e9c1089a284797e4be8a0a9205cea096900b9aa2329d41322ba4fd2f)))))
(br 134
(br 95
(br 76
(k 7 10 0x2e0f8a82fb8c98a11857f040fa5130e2c203fb26266e8a1b86f2e5e9bc2f7f17e86e3ef62844c50899328e2ff0bd0fa50dfdea1c1932847edc07f544d517fc6294547f77b220df64fb48bfb02718df217f53e441da7e47217f4d3eea21e25e4c5fd2b8571be78571750b8b48ae0fd8b03)
(k 7 11 0xa2250968474db9b438bd82ce45c3fa78a81b53e84945bb6897b793178b00fcb9986f0b1bd164e7c49adc2c1bc9cb8b822dea78e92ac1fabf90dc0fd74a7cb8abb81f0bd9103379ffcbc1f02ee21fa901fa3706f227ff159707e0d246f1436e422dc5c1b8bd48fe660bf482f859c90b887f331f1438209826e2a50fdb9edb41ff9fc7b05a95cc563b2697a0fff5425f7911535))
(br 97
(k 6 11 0x7a1c87146da186dcc684d411785b4a13100defce53d061618dbc99421724c3943d096e2e9e509a8c5c4940ffc92064505)
(br 98
(k 7 11 0x1263d8254f453905e1f2fc6f2f930b0ccad93450ab713311b462593977707c4bf092e3e424b8aa488a0b8ccea05f846687e9114130b21711bc0ffdc42cf6751f05fc9247322e62183ff916f153507c0f1505703c4dc484085c43c940c304bf2e22680fc12fc8c13fdd08991ebf389ba280549139596f3501e2fd4d7b31)
(k 7 12 0x13c77970424d090243897edbcd40b0be43784839a120cccee2fab46e62d38212514140597af4d207c160fb0bf7b5343ea424b881421249a8162b85f2e20dcaeee4ba48281783ef8d343c4d0bc610e43e16423135a1b3))))
(br 155
(br 89
(k 8 12 0x5ab82226835dc7b0dc2c3ff0fdb186277033779f6f1dc1ea49980d9f03363ed1931a302a2203fe2a9202935dc418f4143b4d9f00fd9be4055fe83ec1131f6c5c0f187639a78029de3257d9eb487a57ed15c0fd8281c08ad5084593831deee9f7e7988b4262769ccf68c09ff3f0200a7b3ed2de721242c27f93c4d029dcf8bfd8b0628a27f81fb1670c8d17e95f67ad2318058d1b044ae4502fd3d059f6f1ec0379f17861c70d3f20c635425e8ab601fb57d8379e7a0d82519114f73cd)
(br 98
(k 7 12 0x628a35b7e22978de7a0c9cc9a28a78a834eac584d0fd947729e268518d14651d11db9a7873d51a5fe2ce40af1abe34ee8326951d5c5f181b11288514f73062099ee78edbf349411a9f96917f202c1b78ef340508a0549a321ced0188b4857ed018cc58d27f4d81)
(k 7 11 0xa1fb038b81006b64d0ba05030b71a8b164a2684d4506e680a76398974d8d4f08d2540b4c584d1bd1b9a3602986694d43876e6ba21c058d251142205818b47fe588d5d1742c11c962c23a062ce473235bd165bcd45022de39e88e22f3dad819ed3b43d372d92c5b18b6459c8df9a0a204b63f96c6e3535644d6682bc6ae881058b3975)))
(br 78
(br 169
(k 8 11 0x7a21871110f144730f0d2d22c0f6f0a6efd03c4dcc2e748d00fd3d1ea1e62e2278e67a0d5d33c5f08a9865e54fae85ab8ae0b11a46b7e6a2f94c129a5c35298587327a88fec9705ace5830e692ba871e91884f8b49929caa10c20be949e68c81649b84a61fd14c3087ff8431715b210fb72cc0ffecc3c0c39a4fd0f12e30bd87a3e6f4b34e984b307dbf8322b51b3ea21843fea30fed4d)
(br 162
(br 157
(k 7 10 0x39881192b174124f965bc2cb182fd9dbd0716b192bcd1a44e98dcc569e128de139a86039e5653505dcb3ab48ea184d4aecc442b1900b74b8816a670b188815c08c80ffc08d5a574962c2502c440d05958e2ae02d86971912e397711630f)
(k 8 11 0x34613188f594d7b04d0bfeac66fd1845663bd7b02a5fd99fef1e0a89f95d6501b59cd68859ed4d37e859a838ab8191a4918c692bf506317eb4926f430958591fda68be5ecc4d117c1577e81f61601a26f606c349351af859582c8be51e165e86a68625d174345d0b57bf01b710b05d137b07fd5d4999ee2165601367daeb85ec5d165c42d34134544d0fecd1269bf4d1bd17eae807f4ffa71770b6397))
(br 190
(k 7 12 0x78169a3b5351602fa44189908c43edc1125c2c0b4d0ab2f0b630691b59284ab0ba918c16279dc1f2a10f2345d8300b2bb902d64592f4f25b75b0bf560b2f4169a2aded8c07c8bd53285c4f7560bb7610265f4fcb8492e898f4b4ab0b455f286a0da7be92af8a6ab0421e260f90b686dc0224d07db1d580f152e8985ce81eaeadc4cb71d36eba5a0f4beb75d0b57)
(k 8 13 0xb7a9a100d52ae22c8b3513fa1ff82f2d17ca7dba5c945723a5cb72f8349a1615edc8e971fde58ae1a8e69fa2274962cbf0de6aaff57b6e5eb63f85eb69a05bb72f4709757cb185e58ae15ef64454dbad843a36dc962c5d0da1d1a9ad2b204a249e96849f2abe4ee559685ce857c85b1a18571918c5417c98405b1ae92cf8492d07ade0bcf5cc2c08f7a92f63885a68f6972f894979f16cee16c600dc4030e29e092f0b571d29311c9fa5e24d24930b970e4c60595fa4530077a2f5b3845f242934f284535731b70f))))
(br 162
(br 64
(br 157
(k 7 10 0xa0d16586028bf604bd285c40fd88a57bd0621e561a47828980517e80b1e0298d9e02836f43e9421816c6b24782a381eed03dbc708695cc6e62181aef91421ea1fd15f347f80d0fe85fa62cf92bd1)
(br 76
(k 7 11 0xe2ae2b868459a8615f19069582ac61656c592e5841b7a9af60340d6fcd183fb1bd9f2167353f22fd0345913e8f907e5bf34637916562fd3045b716137e8d1019647ba517e843ef142d31ec37a508544a0782be6b3508c847cacb0d348d458a7ea1a2f945)
(k 7 12 0x6556ae83212542bfb066b57e4c408a9422502376255fdaf806344b2164317c92602d7f62aef1e05514ee5dad2b4ad5d1345594088ba2a0a28bd82a12c5815651650c650ac7bba29260328aee2a1b7a9e0150c5d0af781587ddf93f2055eac630b89bf44303fab221d28714361bd03b6131d682b191be7c55eca313e191517c8575d02b197d0660454dfa162b4940a150d35)))
(br 57
(br 157
(k 7 10 0x590458d1a15d64a5059f006da415dc6a121642c9204ae92b9809b88bf4afb4587117ea18970502d641371cf2b18470a1984b28e0025163f39e2fd611b16470ce8acb2865d8a61e1a1fd1c4faab04c6397cfa5bd)
(k 7 11 0x3a4a63b9264cba04424175642c947b01e09430256516f53c75378ba4506c2c940d37a8a3612248928a0be40dac9bf42ea4d424ac80db8975a5164a2f565869a18d64222e4235a60566f535ec2741ff52de8ac3c34c45d0c48d39aed68492b22824aca282c98160d02cac2e928ea3ff051dc9f963077cf8fe974318d451b97))
(k 8 11 0x182ebeac82a116315bd82a6890cbe0ac7aea280242c6d7a3e0366fd0b632b47b06de804d6be8cb020242c6cdfaba6a06d8c0483b7f251b094135aba088ee111f0cf87f8282212ba0760a112fd837d828ee33227ff0fe22096b412055d4f15971cc732b1d8ca490a6632b258b0bb5a37825dc2e92aa4d50cf44b8d95a1ba925c874525046b4ac928ee87468c82cdebda6c084347c88a9f08a78332227d14817b4d1531)))
(br 169
(br 57
(br 136
(k 7 11 0x17fa5e11cbf7c441a0fa68a63fb0de168d234179616d2406ea5fd1adfcab20c346360d92a05d41b0620feab86c6147252360664471dca20db08c3c77a6f2fd2e04c64bdcc09bba340d9df7c167089ac9846fc83e5f92f5b0f)
(k 7 10 0x8e1e0610f7b47cde83630abe5fd3411c3d1f203c2c4705cfb78de04c2c4f1aa39280bc2c0b0fea4c987b9ce8260f06f812351c44ba7a27c9f17c9a81fd0f8f707e87dbcf447c994c11fe223f91f2f0b572e4250f82f9532f0e6be0bf2ee64a11f37a1265dcc3c342487823c613e928e1867c5e26e624a0c07f48f2e388885e3ff9f6f3d05))
(k 8 11 0xc2f6054d4932f0b17e060a49aac5c85ab93a0443d5d1f3a20582abe0ad589ab7a11755c27ee84051547c85f07c87b15ab03c2c39aeabbe8985f051160a0f927c2fb888932ba4cdbab83549af8cf7d0249f35a127c1ebe264c83d5c2c84b702e746f0182819531bcf4bd00fea788df8c40c59269c42d5e042c8597e5d17c2d5ced05a68bf1e8ffc1465a64c4595f8da5fc20c421490f93b747))
(br 98
(k 6 8 0x24d7c2e74ab23b1817cd08fa18856844ca15e84325591bf051d1429a28254f1c4bc6a16ae0be4ae55818a6ab07fe8e7a6098247d87ec5d0bd4f3415b34505)
(k 8 12 0x458240645bf9bc4f3345f27e852dfb3fc6f57c9bf57a5eb6388576523685143de68e72248ea88d5b4f0c4469092c58feda42295d4c0a1ea388e570b24431d52791b163fb0c68e0a85ace583bf42e745f7788e16c62f924144585417cd08991c0a8a8615dde320173d7a6f90649fe2388a71213184721bf27e8ad515d9424a66945765e01ab54228464cd8b25bd4f016c6248280a8a7a2b5a462d0c59c632b3310f)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch76 : ClosedState 0 238 (0x10028c000000000000000000000000000, 0x200026e3010000000000000000000000000000) :=
(br 137
(br 154
(br 148
(k 8 13 0x870f2360dd0849561ba187c54048e684372187c542dce6841f1547e8bfc0aa3c7f23b55f21b2ac6e1fdd307cd33734eac3f64093f21b9421783306740fdc0a780a814e9deb83e8d848861f1517f83b07e86e8623db80ddcfa8fbbef9c0dbb9528d0d8b85b090dea6848f27f32e3b8f8aea82e8288e07f48e0a4222478111cc79736e8e371708f1e1fa103b81438292e6e1f15022aa1e60c41bc888e27bbebb8485e5fe86fb23fdeac5c0f81f5fea3fd0ff7d151bdf)
(br 166
(k 8 12 0x174472103f91326f0ff06fd679be9ae86ec61f1b01b1106f32ba9e2a0b8ee5f150250e1b8a8d8096350e2eba27cba262a0b8dcfe7541b0f85c0d908ba2abe06beeba18ddc6c1de587d1b0d7c5dc54df7c1f03b90b8898b8b6538a55415495f05c8229ab07c41ab08306208485241495f47e83e208411f495f10223565fb1578235de4820a53aaca71daf8f9a8fa351041fa014841b02f4b898c5b9bf54e3e7fb33)
(br 175
(br 172
(k 6 11 0x24c986edf1b17eb62e0b9955c06c241eb60256c866ea71493fc5a1bbcc37650a4436a9b8d8570fe86e371eee29c645203e3d6c8fed61)
(br 100
(k 8 13 0x570242fae769d8a4870a8a205c96347ff1ac0879651ca2e7ff11f269350901f61deb8593dc7ada782a0a82b1a874f35c3bed810e41579154d22e133fb37e8095b2df5c43309b8a4760ef5cf10130277da02e2647add64256cdfa2b81217d7149aeed3b6fcbbe42d8b8ee613710fae55290a3da2feb9de781b0943813320aa19ae0cf19491a0d8ec2734110651e35153908f122d8ec47094321c1df6877375b0959177d)
(k 7 12 0x4f86c0c9cdc85f393b06dbf21cadcc276dc9da760ed7c362a69c776f3f9049395f04edc36df977c85f3b17d1eb713cf06c1219072be05ffae5523d6cdfa2f954b60446c5fefa9e2a2b89d02a1eb8871e5491cb905290360869e9ff2fd8d45f22c9bf247e781b8f7d77376327c791b14e0d9bf4faaa1e0a37f3f1a289ae813b4ecd478e788fa77d771993)))
(br 184
(br 49
(k 7 11 0xfdb44a45b8b717feaebe089d6f94eaf1f7215c0bc7bdac8a42be564552de8dc8b28fe96c0b57f575f04dfa16447e8bfc2b16d677cf6860bef6b3820af1ed160aa86e562f8dcb7415bb94ff8261707b595b8f0b7728249d3817f87ecd1470655f4787ed5d82524fb01b25cd0af1e0a9b9c81cab878c693a90dc545c318b9943915410d)
(k 7 12 0x247b37cb3fc0fe85fe7bf143274ed35f54ed7b59c10593739167462e0dcdf20a89a08685209c9437770dc524ff4fc85f375512425126924ff4fc836aa174840a931945d251b47e8bfc32c9bd82e08c785d250b91e238a1750441794c88256caae0b82e37aa4fd132366b95252c605f5c09d1cae4a052904b1a23972aeca82ba3d807bbe4afe2d50beb87f93d95ca49fa79383))
(br 67
(k 8 12 0x2080fe882afe2c22c9ec0927f8b24eeba789f604efeb3e28609893a90a8b926a90a9b8c615410d165da2beb82a2aaecff4510ccf80baeabb5813b083ec9d1955f5f8cec244aacff410791b0dd7424f11a432f8c8a7e50584410826fae2082e4155d104ff3455507b4340a3273753905655413946aab220b0f6847c807ea7825a564099dd7c11849d0149d17f86bcf5747ceb81202a08abb0a3e5440aae93f68ba38976cc01f2f2b282aa766fd)
(k 6 10 0x23aac23e8aad0cb749841149bf5744c1315daa2b8beb904522e810afaea08a63fe7fb036be6315c251b5d0795f3b2869e4cbf61f46c5217c1499575d2d))))))
(br 134
(k 8 13 0x42bea13b4dfa6250deb0897508fcc81fcc58417d842662763e184c57e59864bf051edc509c33f82499120a17cbd2e24dc440a1c3f7a6626e528a0dc261235e920560419af311f2b0159fcf0ccc8da4f9b41924d79c876d0a08fe321790c27521241ff3e628ef62bc8e2e3d8a8ea55839af0626fbabad15ef0758d0aa086624870e51c608c87f441d4f687ff4243a34154e45fb8db910411eb634e4ad50988aa2aa20a8e91f31199f3f)
(br 144
(k 8 13 0x9f5d39cdc239d8255d4fa18178debadbc82f2d0bd1c1b2388f47590dcbd0c8f11f7e8206e0c192e84fd012ba9ef31e5eb602a829f1071a377e0b31ada0fd9794a2887048d85a2a06ddc695dae8ba1ac8d5feb4aac6e0c0881555026357fa6f8e3778dab1b0e3adbf104bf60a97fa36bafb120bf042f1ae2497df3b0558917e87d2f72348e4d72f35cec28888ba11bb1c9a6f50cdc0ffc1ffdd8e45423ecc84441f20fa6f721d9490456c6844e41e0d8aae187159f3f)
(br 104
(br 179
(k 7 10 0x238821461eaa520a44cac03e45f565718c26e1375b017c5130ed0d1dec1fd0cdc43412841e06ddcdc5ba78c615bf0556e6282b618c4f46155043ca51410e620acb939b822bb045424e18d5463a35d879c8e2bb439464e0aaa14fbb02aaa7d0ddc4bfa3186eef461e2e2482eb2b49a80c776ec5554518154fbb550f410d)
(br 169
(k 7 10 0x7b12e261a02a6f027e0dd3a1a06e23027f962cc3ff2a8868fd0c2f5b83e6db8ded84239c449975b8b80fc1a48aa62821b9c8682f512f5dac207347db3a106628f91df8c1555813f0f)
(k 8 13 0xbca415170bd610a4ac3fe15aa9889ff0434161bd179c831a5c5eb647170621e836e158f61e56f78d315f3807fcdf69ff0adc6b4dc27049442b427e18d6c8e15892179bad88613477b1de1e0d8490f29cd05224cc51c3ce45b15815a32a924a50514271543c7b0641e52088640993ab43cdce4271444fe243ea822b710c1b9cdca7fc439886357110fda7819d315d18ee43aa8a3488e524c377e52ecd7a3b30f171caafb418622885574154913410d007a7f51cafefad0868eaf07c80ac7eeb4621b373fbf)))
(br 99
(br 169
(k 8 12 0xc310c432ae189f23556f40fed59470473117c809e97189ee337bd61024de863be2c83ee345913472f586dc0c87fc5785d5dc41f0be462bf07c5e9ca3f797e11ebc941f1597490dbbd1fb71251a51b5c35ed5109718c6d191aa2aaba1a057cd0610661bbfe345c2bc601b754fe9b82a0f9024ab4202584551577f82abac7ec75f32860ddfbb6054dfa0bb881b3dc4c188d4706c8d8137ad2648d37a1310eaaa8d154239cc6a887131199f3f)
(br 174
(k 7 10 0x30a7fcd45b158b6f129bf0ace15b0f731e19ab0de82fee783fe0a6bc5f22d82a562dbc4a68cc327863432ddeb0988468a91a366e055551b3e235d41fe6346e0c285551b466182e1ff13cc35cdec6b09883dcfd683747e9ecc4311c6b70d1e727e05f5b8d1718c096104ab71a3616e340fde8c31b3f61a1b7)
(br 136
(k 4 7 0x5b7f0c58c4707c340937e267b475b8d)
(k 8 13 0x5518d1ae228cc4ef0565c7ca34ba3a484b8c635545fa5e35a41a8ac8ae97e1510cc613e402f06d2b77f1a1e5545574af0da7d8d01bb1c7ad9760568d5436f53ca12e8be23b2d7c18570ca266e1a32a39a9c86fd19e721b81b5e2a2f9015371311aaf020df66e2e18cdc8d57af07f8238bfc3417373f98c56df837bf13e77457e69cc686e13578dd371715a3317b027ca3cdc34189b95ca4431958d3e10dfc5194aac6a38924790c8d1cdfa788de183036c61086c1fe156343763a3315b45))))
(k 7 12 0xc328d761a00f93fc33082ebb0d07d80ad186ebf19ba770fc55547928cf21feb818e686831a33fbd47c97a8d04a5a4683e734f218d1f1851869467e2e1fbcaa8d8f25535c7955df03ffda3d87fb6c327c8470b8310ff91f39a1a1570cfc1f73e0ae0fd86d18660e435df342f30818d18bb34341264a33cd0de3bd08340e19f86e8307fd431130dd70ff28128c34db61ed19))))))
(br 131
(br 104
(br 95
(k 7 12 0xae2280bcd05291a34a3d0174ab6c607f7a4e02e781bb1d2ad8b63fb6916c02d6c1f5c22e896cdc053b01c5be716c7f60b87217c509cb7cf67ca138dc2dab8b6c62ed2b200e160a14b9e0e8a1e96cfe24d11d8d2164dfb27ed3d0524ffa78f60b016c76eb23b5b7903f15d10fc1fb0626e6783898bded0dcf58c3f8386e7a164e2dd8c2ceb85977370b5b2b)
(br 101
(k 6 11 0xa760ad826a2702942158a88802e788e68ad6950844e4dc0f5655cb61742c6e8e05817ea05b44b66e562e1589c0a0dc5c028184e817d15113f)
(br 88
(k 7 10 0x55791540dc5d8d6c0fd5f24ff05f850da45b8f2c605d8d0da41485cf2c6ab0e1e4141ea3e40952adb48e73c8aaa8c60ed5c8eff9ade2dd1cae0ec7c874207f6154df3d8c43e5171540b631ce7e0b05150700a2a11c4f53529587e0a8611c15372b29502210501c760dd64f55c2c0fdf4dc370df9c0f9ebe858373d576327)
(k 7 10 0xa2a0ae49792918c350b171e4549c051f87f92c84e694f7915c0593b18bc38219f8a83fe70b6aaf30e4883f05cd20c2aaa318fc794518edcd4335fdc4c5bc0bf616ee05f996e1d94a86166a0e36608843e3f00f820f5142ca2a187e164f8a01c9c07c100727454915a1))))
(br 144
(br 148
(k 6 9 0x27c37f8d9c2036df03120606caf907ee04a4cb3a86f3f4a224553e056242d6c5d0ad17fb7cf81a5dd3fe3a81fb8a3612073bebd5d1543)
(k 8 12 0x390385e0d8381b0fd80aafe28574f8f390de360f7e2222c1e5c0fd85457395d0b41b1bd2857daaa2ca429064248c8a852ba4f820d97437cf9c93e1753c3f66d1500e3612868a166aa08e6e789238852c623160d8e25280c7c44ec00ede79111e5dc6c241dba444361dc5a22c61386c1b7913c1b83295d251c412876321ad9b89165b21b188822c78bee24210dbc3311639f17c044bc863d74e4409d90c2ebccb85d79086f2219cdf8765e9e04bcc0da1bc9a83b1f09177e71b07150b))
(br 154
(k 8 12 0x34939c8b994e71c86093a395c5c445706a2763098b7591fa38f23b57175d2dc7e03a28b20caf222b63b8b50d8c6c0d8dcac5c8ae2c3b9f5715c5608f426a0ae722e2b88a7c596e111b53011595b01bac9c8b866231605dbc66119f0866a52bb48b0dc250cbc07fd47ebb9b9e8db1897630982e294705c47110c9cc3b091b02fae2907f2713b575d2505b1fc843a52dd587c1c9dc4e221ec4e22be0cac9bb1813c107a435909f04dd140c8075b59770373d19272b15)
(k 6 10 0x437110cb6bcfc3f45094be1146cdd8c3d1b827076b8dcac373f0a42d37037273d14e0a285a032119f7b27c6e7ec603fb19071ecdc370c87b7a7e5607ab22d37204a42d3f45a515))))
(br 143
(br 99
(br 165
(br 147
(k 5 8 0xd4450d54af66fd06517ea8c5bb4bcc5818a2ade8c3ef48b04f79bd433f)
(k 8 12 0x29edc07cbd9bf4b73ddf80e17ec9eb6519cc0eaa1e5242294c1fea3658b7f0fc68a7fd3c13c3f2d14ffbf9160bfc667b4f788452bec5ff54fbd17e83d8fd3ef41bc286086269e109e55403e5543c0fdd42fdb3c4d5407d93c3c177453c1e1fa5cb21fba8059713556fcd1806acf92feaf50d3c3d8fe8d542a9287e421e2fd013d121a783c4bac8baea2e92e9226abc22a03c64056cd5627faab3c5fa5c867841be42fc84df20ca79887817e87fa25fb1ec753fed0843d721f83c1f602adfb7bcf55a39f))
(br 161
(k 7 9 0xc28a0b00ec206294d40f9d6f407c2109562e1fba84d85c407788c77a0b01c1501f2eb7a7e0921fdbb0c3220e060a1241477b1a9853af2a4a96fc9b813d70507f8f65498d4c493180791b905e10d)
(br 153
(k 8 13 0x8a0b02e5c0b04edc130580c4dfb56276e05cbb8859451840763b720c15070b5f2503149d527815279fe41f907f9339125ccfb77f0701371b704e5c038983e5f830b4fc92eb7bd02b2219a1f0632cba49226202f142a1244c16fe0fe2322fc2ea48565c1b0a83858292e18b7e497e112e925d86273bf3e298143d9881e0ab94ff220e44b7c377bbf591314c172781e620e6441d658c249549e2ec1df9a2d7971df271070b0d)
(br 177
(k 7 9 0x163e31d28bda506333a5713517b2e00fbd63a5710073e25e958c470b5f2506346354c46a02f142a0cc0dfc1e4445058623e3e93e15bd974f1904c370f83f3e2387d8c1bef85fe26b228c2f9370b0d)
(br 173
(k 7 11 0xe2f60a859a8e2058c8382a055bf6034f62a61f1351c2c66107bd02c05d1b8816058d564570d57d80fe8e84a3499f146b21fe5d456f5543100e164a4b9e428d5ff7a3df898833c50aa041c6403f6ab460c55c8e2f97086878630b066160facff0b3559035a30b02d85c43db3fc57d94dfc596317c8e1f0b0d8b)
(k 7 12 0x128381269e94d68c0727d246437ec0b61b900e162fc0e32f607f6dfb97a50140fc81fde3190301d3e0941c3dd2834d456f6447528e7c02d98757301456455f67180ce3a50a40d455bf74b479eaa0bfa06488681afe678356503c8859460280e45862c610e216039072201834c44f1449038a319311500d31211e4bf31199f0f))))))
(br 134
(br 95
(k 8 12 0x1ee2a0389fe2289fe6fd07f9d52bec0c4c2f696dd844f0387824bf8996ec220d461f3f160935fd8be42c0b27c4fc08a9f8f80aa7c0c7c1513e7e94018fa942e5f44124d40f4a02ee406095242a0a83d28618106a499f2045696f41f52e8c8851a4bf8a540838af09a4988a87ff1989fe68d2bb938fe77c84959a30c22e07818b066172497e633e2041c30a29d2f6622a0fb7c4b8aa3f4a333770ff1)
(k 8 12 0x7709c519a8aa2adc3d8fc540a93d0d9942c10638a1cbc9382728495a5221d4e44a5d8797ef3c1d49fb461c1345820fb03e291305816c39f462dcf626768ff951e0b090db41c42c945913d3fe30d193dcc588bed0d7040a17ec050f2f4add103f0491345bd166a0527cd19420590b22d19a849a3977305533970168c3f3c248bfa1fd1b99a2436fb99f043378b20e6a058c22f859c82a924f421886205ddda7041089f82bd772fcc49c3f050fa9))
(br 104
(br 85
(k 7 10 0x1abc87f91a96e4a5fd0163f0510ccf3c9bd54d46c2058d42de03fb4fd12d8fe2fd83117cd037176320455573cbfa221e83c9df2ff917ec9ffa213fca50dbe63981330e7137f0fe0ff3fca95249c7f2799eb218f36956c640fc8ff2bb0fc8377055241415f345c07c8a8880b3300ffc58120c153df4924833379190f)
(br 148
(k 7 10 0x448bf41aff905c153102fdbd770f1543d079543f63856e4ec3820440d0bfdff2294a6c2578ade938aa3fc9ec1bb188fd61bd0fed034e75681f20fd11dde08a5cdd8c17a202e229ebb01bfba7bd47a224e07ed4ade418de7a139882a17110f43)
(br 155
(k 7 11 0x12e089e9434619a4a62a102aaa05e684ed1344f60445bcd125d6c3c5dc932e2041fa0d4b9e815493127190340b5f22837238598c0d0c8460c6688a7df8224905c06f1b34cdde5c22e28542be8888a33325dbddcf4cd057bc3718d5c0a86fbe3fa8fd0617b229bf4372b9eed8392bffbc27cdbf310f)
(br 162
(k 7 12 0x44f25b008a787ede50c4f1898205e89aaa8311b508c60b2188b78738ae881de5c2dbc59795b190ad739a9c8f21a82e7a4317bcf2e5186b2ae8933502a6a0f9ea4d0897771892e3d49190721ff0e4d439c502e6aca0baecfed202f9c72de10c2c7af2224e1880fcd98884919114924e6283f222f2218171124d24f7343d8f77a9e21834f4c531390f)
(k 7 9 0x1ec24878ab0f0fd8310f133bc5d576313c050f433d10c5fb0b67fb9701b835b2bdf8d44501fd27532d9e8585b7b09c1e1a0c64f9972b9e824af81fcc18f56efc278224ebe6a160cadc57cb95c3457319e8355f2b849bf5b0bf517)))))
(br 144
(k 8 12 0xb645836b678a18585b592f5170206c22c607c8643cf4037be3ff3d1c4920d8ffe5c408278a1f1936c6c2c8b1c43418e2c631925971fd8920a67b031603ccc81112045467d41c0387d2e066f8685c854b9394ff858350c9f026afb679390316388cf7117e8771ff8fa5c3c6327dbe07c98c3d0cf4dc10c3f639bf10c1c03f881e861a335077e0701f9a0fda1858abaf00b07ecf8981e430863ff371c4ab430b1b3d291751605fae2ab0f01f3e173677a529397a1e2b8209fad13fbe0fd39b9433f)
(br 89
(br 154
(k 7 13 0x84c69324e856600fdbfe4dfa0ae78c8384378dfa5c973d50acc4317ec10e0d6efc5b97164637115c64f5e413c2f907f92248f19e5dc641f5c5f039655f4f044362047c641c0d8f9e8116f97371de51d0c58b218e94c2e20d1b077250681b7711639f00ebe9701c070dd11e8b26123f88c9481f713f)
(k 7 11 0x4908bd8320e3db4451ac9c4f48601d14f6be1c7365cdc1c5823631cf866328a0cfff1197b293053e07c822716334468b3ee0d02189e8c9f807edba1b3e1821b3e0fb22c4922d3d842aca0f53c070790fd9ea48a81fc08c2f2224ba49460ce8d1fa508ffb6ed1df98cf8c83f7d044f6ae08b07f988c8cb6bf788cf80e1e80d2c9e93fe34ffcd2dc8a1fb0dc5729ef256353))
(br 84
(k 8 12 0xfda0347f8276967837aaa148fc3f910bae6b30bb461bf08ca7e881fb09ff48b9acd3d0c0fcb9ed6c4906f4624bcae8194e4f4dc7f6613fcfa35565a21b8a4ff21ed1a48c93891d12d8071f01d6d5f21b96c59be89173cf590d16b9bb981c3400f223fa2098f56c65dcc26880e26034dd741e9b8fecc2041c7c3d4deb3a26e324e16278f7220d413af8fec641c13de8cf3d0c9642eb1decb90c7b0f663ce188f66a72204641d7cdc07059ec13f8965832e526890cd11915491192cc324f7a13eaaea3dc13fa5)
(k 7 11 0x1161993126be2fb08334f5b1755c5c2cc59261b5b0f1b9bf1eab8275d07a572da7c594221e69a8b8172b8272d8bc98c83eb868d1a04b28e09d7c19071eab8865918d466113afd29489d1eb88935938cb8862e64f44340db180739935f37)))))))
(br 135
(br 89
(br 161
(k 7 10 0x2380ffd1cec2e3891c1ff82d3818a62a47088de8b51cec399bfc26089b83ff391be24abf75c496f79053d062a6399d8051d87fe5e9ba3f46672198b86838c78dcbc373d0e4175f37cdc341aebe42760765ebe720d91f26f7905126723c9fe45f8bd7f0c636f470b)
(k 7 12 0x533727ef479c302a9f556f3fc10c2a61c4443949053d14e060fda51634a7e08fec1702c0335c2c5c343928cbb519c9ae73cd0d3b0f20b82b2264613b03014c382308220a2bc5313053b00b1e72173dcf1e4b71711c111697b83567e1f9e40d57f87e67c85cf2aa2b9ea988d3d0f2bd17dbb083113d1946721a1680c0d9f0f247edeb7ea4fcec1841f606389529fc13fa7ed))
(br 101
(k 8 12 0x61069a27e1382b938be78361b8b84e37474304e862d308861a689f8a858860d212867a0250c433d08e1a239e8863d0b398f006b273821f38aafe65c0542d0d3c1be04139e1bde50cf4dc056bc37827e0a0451c0b0168e053d02f848150c2f5de45b82d840b4709c3408ab84e1bae09c37d45c0510c344313cbc2c67c0834bc9bd0c24f4dc5788117e9e943da4e0b979114f102224fa27f526081757b4704fc13d0859278b03a7)
(br 83
(k 7 11 0x5828559f0300bcd3b00abcaa828d8679285a9c78aa83f7d6787e5167aa83d1ff8fa7e25f3c2cbf6760b3e0d8108598c9c46a6e407ec37cbc5641b090b0ec1205d38110ba94702ce60ffc15970779e173e1b0543)
(k 8 12 0x171b3c405bba7b982e0553c58058163b27f80afa36aa249c61ff68881527f8ca92ba4e7195402cec9c138584fc65525077c889278e04140593d3c582855f216016fa6ba78d9eb483d110f4150b5d270d224858270b1c77a7a4a0aa78b43791751a4fa3e407157d9be53c4e76060f22a1202cfaa8a304f88163f3b730095539c9d754e022764f53da0060285f88481cc0616be2d47021d7398580c142fe869d81a0142c1bae538182e4bc2ffe705473be330b734f4351))))
(br 144
(br 161
(k 7 11 0x3881722682a37a3ff00ffd7d3ef40d9447fe0e0639a0c06e6be226144d5c4410481fd01f3ea9f1f7a208544187d49ca0f3c8d83a2847a28981e0ec3887f4def5e46cf44fd693e42386f46fbab9d28df891b3f)
(k 8 13 0x1b249e9063d01fd03070b07a6ea70bfa0e8a0f5ff200cf43c5b05e077300de68783ad8580f2d979320f87a9c1c0c072661e66cfc79ee78c837cee3cfc3d1147e3d0f17e8399d8733b37e8581529d24642fd2f13e263b036e66e7b9f66225c4411b8ffc1db8803c8a096c513b1ff818760edcc3b0beafb8f5b2f0ece65b070b295163847c77db7d7b1e76017a613e5c289df1b5b3fb90e65b07112b65e00e735f3b0bc0fe2162251e765b3f00f1b733d29))
(br 134
(br 165
(k 6 9 0xec65fc3b73019da99033268e14a280cdbc98d42cdfa16e1fda5e14cb947b7294260d29e1e01c3f3c641354952f239a8a1a2de8a5ad508b747b0c5eac41d09424ff4b3ec3f9473f)
(k 7 12 0x7bb4869f2dcda318b050db98d98228fc3ea41ff690e2ef49c5ccc9723e14a286a1600cc5661cd46e43f293b22c910fe41c6202c623f0f212449145d99a916188fecc9fb404c3e42621429e6204c3fa24d47d6f5147e86e23f8cf9133c1dcc20e783103c093a2c1e06678526783edfc03db8fdcc3f93827f280e4f2fea8dc97a05fc37b9387fcfe6207cf033b19))
(br 136
(br 89
(k 7 10 0x3e5e217f45fb00ea47907c9d83f17aa633822fd11a321dc194a14e3c5cab412f42897f57a0676620bfa5b71a09521b110812fe83f20614f356c641f3c299890651989d80caf60cdb313b79016668314dea3b311709403e46c445315af2812fd88157f96c7f6320e0f94250e0d594a0b473fed)
(k 7 11 0xf24e235202397521ca1a76820d8b64a0389ea420c956d05e6e4732d9339e0ecbc0fda07ed4a1385d12798f16cfc3b60624f277520e6763caddc8918915a0ea199cf41190ec0b86f041f93888582d8b88a847e0884ef20472c00d3c4e2f12afb00ddb0277521cc5fb0e66a315ca79d819315b41b3))
(br 142
(k 7 11 0x47e78a43987e084f0483c4c208ef1379026721f7b82041bd13ef007f5df77a26478f0d05e98894dc6dc50c5e97a1e2fd148323714e783f7300e1e8302a0f02a5fd913713bd43a503c132f81e3c38c79b83983f880f733d290b)
(k 8 12 0x370bd3543410dc5a5b3f01fda23bbd0c1749bd836238dfb4471ba19f843151ea0f91c4dc3cf54c21b986e3d21de83ff1e84e388790cffb69433d7c7af614c8403fbb662cf7108111cf14bd9d8679d8c834ba0cf19175b05d4c1fcc4ba3276f68203c0c449dbbd742905b390fcf2997a0be57cedeea4351e80e1e478c9a62d9785bd307b90b43b5f290bfa613a2c1757eccec5105f09b32737e9a9260e388261a01e5b713908c78e20ec9fa095d5f2f0e21ec33ded0b57)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch135 : ClosedState 0 238 (0x10060c000000000000000000000000000, 0x24c3090000000000000000000000000000) :=
(br 97
(br 129
(br 98
(k 6 9 0x1f0103f911508851c4b94801dea7a5cdcac1be295f1e8a174427228d65e4bf004bc08c79e94828977525c971f33a7)
(br 154
(k 7 10 0x11cac2fb282942558dc3cdd8a4144402b743c14828ade46dc40ad3c5c2397d3e84370525627cea3888159aaf8799d22a78da98fa43d08061bce8ac443b538d8f9a6128d6368a328dc3606a3958972b055d)
(k 7 12 0x5ba9c0401c0c7c0fd7bd959141f03e46e0a0067406574428e12406bd1406ed279af2fb284a2207a482800d7a288a17c83e926d83e4af3705772f02f6e5b95f4e0206828661b0dd75140048b5eca2dd4d5e2e03d24cc57a2877371282aebf83624892e24253a24363e0beea0a24a2d7825455dc513)))
(br 149
(br 157
(k 8 12 0x491a8937610d249c57f495f4629abc519387513bbcd3b057d1b9ea80776521d68d1a35164eb763a0580b9dab578c68e2e4a0a4cc7718d5e57a482e7f86015da0287ec74a734af15e720b88a78223f91fdd8793e578e4ec4fc7948e7370dc5caf1b9bfc7f20dc5c9f1d8a42383e4630b176fe819e68e4442b650c68e371767ea79c6579c822653a949082e530f88d650fd7a483e1790ebc43053f81)
(br 175
(k 7 13 0xf8920a77d785d089289725274c6162e2bce5240788942124937fa381a8ba080290b286c31485240e96794d2cada1250925d25081f4f7286a0969591254286da11250147e05d1f6c6110d8783e4a73d8050ff9ac3f0fc9426a012935e2661c515ef63f771a4a7919f03a120b87c6ba824829c80b6508422930271822590fcaec3c0bb2805214909b3)
(br 193
(br 148
(k 6 9 0x2486f42067a40335d98b94204f8a860cc6a4b6966ba1666a2e3635803df7715647fe2a5e7c0f8d75)
(br 49
(k 7 13 0x1607c84959b702eb2bb2b03ab2c22441f202d9813175789f2f62ca381831cdd085c8d7fd8442ec747da7f9be41d0568e2e4f9e926c3b464a57b3407cacc5c171988eba3a120cc7411170f2ddd21f006575e1b184508fdbb6d388e0503727475d2dd4215a38c20aa66882b07ddd80a2ed3fe3547591ed858c1241f2b3131658c6b00f9653543af39)
(k 7 12 0x142da35b984a421094d5e9210a7c2540c68177305c858c32a08673e40c693f41094e673e8d3ffcb8ea239428ada04ebcc61380f90507d80da1a5c3ae69057dc4ba3f937f8752523604468e8491a824204f8b5e29d66663e930619a849faf36c6da1016c6663f900ca157958663a0fb03a1200ecc65088ec0946824205c941205fa51d6e3583e429f05841a59a37335)))
(br 151
(k 6 12 0xa1685abf5e0296607c842ea59bf80a2577134f8c31f057bf82c60e6bc1363091590912ce8be4d431898dc330d8f93e4d958bea60b2e37ebc0deb837be6e6b8edf5df053f)
(k 8 13 0x5845432bcba2606cb3af458311b6e9f7e0280acfb0154c2916e66263f2e304846b270842e327e11d563f92cd3c30b3f4f633f4611dc10826ff104873dc44f98457d204d984a37fbaae80f92353eeb5e0157405711d4ab651d57ebc3ae295eca430ac5f7503e59fa07f2b25f4717c411fc88e21d79bfc48a090e79a8be4015b4a60dd7821a7b6bfec1f210db4055db30a43f924805712ec18426aeb7e124cc360df480a4227c154c1651cac254f82aecb838d0d58dc4f9581f35e03e4869f053f03)))))
(br 134
(k 7 11 0x2a99f859818f8331f0a4331f59250034ffc3acc166c1b06fa41707ccc37660b80b8cb6d086edc038d474251adb82e1b3f75610649f1147ec26fd1053fe059043f61e30599fc12183e4361350167ff204b26a410368a0b06cfd86f4058bb191a9c8164ab20f06c1b0b12e673e24b0d193ec0f8050f2fde784e3081f332591b905d5e3200e828605e450241616d032b)
(br 144
(br 143
(k 7 12 0x2ecc21e948039b4ffa7937463181eb1cb82de4330759184293087b7630808cddcdda7fd3c4ba499430f68c2afd2726d3fe25d24ca308f49ddff4601f540ddf15e6e4e2f8494f03eadd81631cb99ac9c861ed2192fe20d564521c7c43743613d0860e9b2c81c08523c8b60cfb59fe2dbf93ec53460ce7eec3c0cc6c1c811e77c7f9094cd94614941)
(k 8 13 0x7aed176736607f474b302cdd92c68e88703e41c6686062381f21a905e46f83e41f4300f91f31ac8789206ab2ca9f1952604bb0fb32f2cc6608dd8bb1d3c928ca1b23a0dc80dd500c0306eaa383a4f999e948065d8b2861a4667a52f23c87b021251c6507c9c8c80b811280f96504aeeea091d0753fcc087547edd87a2a85a0c8d07c8d83c949e9987ce86e1fd187e0d750336513128f219813d0924e330fc24490f59e2f3781b361))
(br 99
(k 7 11 0x2854c0ea3a283b6e1683c19cbadc252dab23406d780d1d6d0346c1f21a8426d2e928491d0786a381f6eb33618594a1328cad22499484b403b084fd03b192b584a035946b035953d4c60de8653512d584ff80e6b7ab2c207d94609c8afbab0f66ab34250835a1590d630335f250d432b0f8b88970f0d0b2b)
(k 7 10 0x235760fabd1c7e0cc94330f8883fbb28d76b21b36238b2971e868ea1b3f27c509cb195a982db181b3f1db0b583a9103a7623a1bcce8a650b18367e03e76228e0c8ee22561e07c43478a51d8c0ea3853465091c47e90ec5346d6c20987cc20fb188f630ec440e9093f61df4aea3ce83e284225d47292b250b))))))
(br 91
(br 149
(br 99
(k 7 10 0x37c82537cb4ad837cdd89f914ea8e82a310f074710283a0f4fc9be41d0793fc0a3cb9ad200f909691d1dfd27b0fbd2f33402a98a36d07cadc745ba8cc43c349b1365e148a25e7f90d3345b97ed9aa21d2120c0f31250fc20c435f255d4706c2a0f9053b)
(br 96
(k 8 12 0x62323a8c53466cfa8c4d1909b9666934645ced09eaf91cb9b7ad23b0293b4f035103f3de90fc4276037ce7f49785e211f9de6b7c08ea1ebe9d2538eefb46160dd34311d0b83e40653c3f4d171a402ac948ed68a853f3a885137ca6803e4bda49d1f96f4ea29e13f6de0d0e669510626f96f2fcd0900d310169c02674dcffdc311d0de52189e8ee1a4c4a43456a895aea269897e696e0a43407c8df23bb497a686e2768c2ca7579d2be37ad191960f911170f)
(br 100
(k 7 11 0xa3170cb4f3b2888e13ebcbc76b40c824a214cdc4d0b17e9052d22713fc6774604fc676018c806a22f7343ddea784e060baf4862705f34f5a6b6040ea384f26cd89a1aa28e81da3cd83d22a38e82d6808aef69ad033bc43453d1daf2bcaf31d5822269d8224783f95f3bb93689e128e2e4a0f5f4a30b3a459a32bdd494f709d9643e313c9a2e2bcbc7f291dad15)
(k 7 12 0x26d1d4208f36a72515fa11c8401d78deb5a427a38104fee29ebd9b5a1e620289c4aea3a45cdd40ac8a10fdbd3827250ec9a27812b42e1e620ba041e2201fd3e19dd184e05c3f61e0680d37c8d53f2d51026277862bc7421a7efad0c63a40ab4ada30f3d1519))))
(br 137
(br 134
(k 7 10 0xa107fd3b460b85ba3a16d0c337dc78aada0aa6f9cf4ed18a82e0b9892e3f1507e1babcc43f15c3ad286dc6457d69d67c4be788b860b72e0bcf0ff0c0caddb93ec4c8299755cf0ff0d6e761d8d2513fc9d43b8ef9f0209871127e0256d170c5bb72f1b)
(br 144
(k 7 9 0xe91423cdcb80f93f13a295d2743f291b0a40f919f1115ce7382ff73a29484fb13fc2220546c2db4aea2cd8da8125424153a8fe40f1ce36128e07c9f97852de92a090aefcb93e4fe7ba82fe1058af07576f65c75249033e7e8e05e8a360f93b)
(k 7 10 0x2a4ed183f152d4f8621519334559fde875dd04bf8a30fd825540c978a4812ae1f18d81d03fe779e164dc56f28e8cd348bca978630c8b95ebf5580f90cee8d878f60d4762f9b450323a4acd868ad282a2e86c1725074573c1d0a69433d745c3603aef96a31537871120f150546c1f21962eba1b06c3c1d0bed55d1725470b)))
(br 141
(br 99
(k 7 11 0x16c051b41f21d9726f95bad8b62907607c82a1a780ff39e9fb0141ee4050694aaa880d2a824d6ef83e4543cbd11206a7d500c4bf4829970a40f54474525590a43f5292eb24fb0196847972281507c81828172f40abe84a5f94fca7ec312909fe3519f2aa5eb207e2a0f9050d1d)
(k 7 11 0xaa3a5d0869f2a13a4a1106ca803ecff2590d32c5ff0620f9dd111b00887ec5c16c0a8c56548115bba6780c54b4dd0a868dd28784581278440f7503fe812d8869e0f4de4a1ebdc0f5a1e2a3acf92a0ea3b5a2a00eb62b4f53e54228be4475f1d255d007ca1a88aade0e81d3d3707a3acb07c8a87a569b8a33e1bf2c45ad07c878d8281d1b4a82dafca9280dd54ad97cf1b05a7))
(br 135
(k 7 11 0x170622e8e0689c31193f0373f2d06417950d2b59a07ec3619170f5301323ae8b886120c654068b8d8781a3f00f9190981a6e2e2a160652b020f0435d8104f5d3b0483f34dc9f5f843e300f9ab1ba9a7cf4a411c9c1fda27d1c37533b03be31506d9a1e7a7e0a14c19036109c27f103386533b3fa7)
(k 7 12 0xeb48c87b2a01f22b4a06a08121f84e19071505aa3290ec863a828a1d859094ec7506dccf0820862f9251d030d45e1a179fa9875ad1a40795208a886144bc15073b1b07c95a03807c86f5a363a2a1480e4e3b21c09e828204ec645405c2a76323604fe2679de1d18389bf78cf5f53071cf0bf0cdca68a7094cfeb41b75032b60253121a10d9425098862811b193bb7a7)))))
(br 85
(br 95
(br 147
(k 7 11 0x1f2172b4336b6941f93906dc53be780f93b810505c0ed6a046e9cf11e3aa0bbd87bf1cdcf08a36b617d140dd6b582e2999fba376e7682408f1911e3239e5b2b14451450a68adf7788abe1ee54dcdf60ba4d688f9063b63648b7c5c3d1ca0a77020f915)
(k 7 12 0x149e828b637d2a287e1dc163deb3ade61ebadb45514f11396d8dac2043c08a0fdcf59c12f41fdfd11507727f8783fa21606e9c0a03c0c1f228fcf60fd2b493be2a5292a1e056314eb227fc23b449fe0635810bf104e0f037ada502ef8a80ac60360be208cb877151f0b3d2b))
(br 99
(br 74
(k 7 9 0x16d86dc2b308588616d85442a8a3ac2c0af1f78c2eb090ad312ea885514bc14a89ac03e4aa2a09f7722f519b15a1c83e5146b4a8b6a36ec2764a83c472dc6d07ccd80a37a2f5a8807ccdbacd52b1503)
(k 7 12 0x2bc06868a60bac75a2a1875a1a2f88edac01f3e2d603e51584590186d81a8854ee6c471aa060aa283e41b06c1f2c20a42c2902cde8607d62b024eb450360f908ad507ccd8ac6514527ac0c47086060f9308a3d6767f90a35a19b28432283e4513c41f2c227f58ac6c159bab457cc14611bfc7582fe81b0a1a8808a2a0f94303950bfa0ac89d691032b35))
(br 96
(br 88
(k 6 10 0x184160a6c2da0f92dcd6120ac142b0b0c230eae583e45403e4ac3c4cb9c0a9e8a2369453c15079bfc40c1f20a3797c28f986215cb07c8a3428a2beb)
(k 8 14 0x114161530a6c074860600e24af436b45eb03c6f3703c1f201983e4740c529e01507c82c74de07e3d601606ee560a66e5fad024cb1507cb080f917c0e818a53c19fc60fc8e819bfc7ac05bb95809f26e9fd17d4eb4f11bc241f2c3e60a53c297900c6f3700f4f0307ccd8ee02ddc0cac41ba8bf5a076869e01fa76f20f9613fc828ad611442b77eb3acd6308e9be04e33b81d61159fe42bd51510c1873e4445436b06f4543eb0935))
(k 7 12 0x7a16c60abe23da545151d54e7b817ba4a1d85c0ed1f2f34a2ac20b8097c6b58c161aeb584241ad688a4a0dcad4c2b0b1508a5fad39d5a810a9b851ad0f4549412ba8a602a1fd8110e94dcbf5ac209cb7aa112b0500ca212ab55e3a5795a8ed61fcad128a8e8430314a88286a2382c2ad610cbfa91032beb5d))))
(br 79
(br 175
(br 99
(k 8 12 0x5796a29060a074868a20d0c156c02a18a2b7b90d07615450b582c611d5ac60dcb5150dac1d076dcb70b2c634815055fd8bf438d383ab36ecff37c847630541434b19561d1a56dd6cf917e82381f20a865b7a2cd654e0c6456dd64c86f635bac82b4e3a4ff07f5147c9023a19e7d9951cd3b010de0137c8de4fc8de311af88738d91fa55a00907da0f9bd910a26f91660a9e7612a0a0f901089ca80686dc65b35b61)
(br 96
(k 8 11 0x30b786b6130d344e9342c37a1966c24d05e73709a6a0280a35a6858d6eb2da2c7826b499514e72fecee3a566b2c2166e185343ec19089e2276f209107868586a11479d1d66a11b704f9470565c30d5db8d6610b4d170045980a185cc8b0845310fabc07049725d7c6e0a3cacd860082cd44cdbb0a6d38611861fa0fd1069b562d8185cd3b084c908c29b4ea34253c494a07f6c20a6e2cd346b37c8614d831ac9b029d0b3f)
(br 100
(k 7 11 0x6a1e57c4f1a9b82d687d370370535adaf06397251b84a26898dc2c5c1d1086e2105025f747030a785a69b8b8883a9ffc59354d0fdacdb15472a6d98b8595e1da38086a17eb58415cc172b47e1de94162e9b0e1f8451ffe3c691853d9487017adf4dcf76280bf4a7b2875a69bafec32aaa1c451b817adf42c0513fcc1ff1a743a42144f33a26bac011de535ad15)
(k 7 11 0x5c13da45cea9a32ce4610082c722e2b4fdd5cc29c05d41be461f2b48ccbb314d170f0742103a6b5a7202d8ce74d17650e57d1d0df9c0a16e3a8e0e4ec1484185e414cc0751c6fce1c5356e63e51711b3))))
(br 151
(br 99
(k 6 8 0x2a3fb1d21f2906b7b900a862da453f22785323dec8e0b087e16f06219fcbef9443b9074b7915901)
(k 8 14 0x26bac1ba69dac11d27f81501d51ccad151f55a39e695bce6e4a93a43c8a68b82e1139802f5be8a8ede89a1ce8e740e454dc150b2bc957f24e82abb3ad3f22ccea69acb8ad1531061a3438a62a6e7eba13410e74040b4de73706901146d21f3a0586a61914d170a60528b0934c3013f1b04c86392b4663a06c4edc0e9a82857a287e1a8fc1f20d9b82fa8a3076f47e8a1b82adf040f630100a6e3b1fb08ca3f2bc2cb9a39c986950ff8170fbb4db3))
(br 163
(k 8 12 0x33450339767a18284e65014440419a2b59841d084142e07435ad051d5d75e17654384fe9b805eb0b0a272170020a3b5a2aba02801c11ac3b9d2d028de9d35f1887ce7e274c20846a62af1f80e086f5f1b82d39665bf58164043f6b3fface44d4b711171b2e407f5142460dbc150c075222643c50d2ca13f7d6916f7f13f62d9be522a2305154e1647e0f905150105137cad93c05016e4028aca8623f6f916141)
(k 8 14 0x5d4d5b81b6b45184052ed346b1ad76742c358d61ff0fe8d7821af9582cabb45bd02eca3085c6d6550a083ce6b88cd3cb88581ad35c42c5f266df8dc194e23847130ec7f4bbdb4d4e93a23836479ffa3f49dc317c93a0ea7fe03ec1b21db4dbd0229d05ff8236142024713bfb7030a8e09424a825d051cdcf1b4531014d600a368f3a0286b2caece80831016becc0c5658746360a8c46b5da7aea6cb8078dce93a4e968c38242055749c9d050ea0fb31842aba0c28ec39d1b4d3f))))
(br 73
(br 151
(br 129
(k 6 8 0x146ca151dc2b0e0a47426d19422e0153b463a1e3639c0ae19c9b8e30f299f05a5e508e8590fb70522a14878293e4b8b997f5152b41)
(k 8 12 0xe6867c0e5cd1d7439ae8b311255cce414bb15a721d274386c872949c3edd9ccf829d18eca4144ece6541ad2a6b98a8a33905ca3394d00b6329033632907e479b1dd879be8a8ce8ce67c05674509be4a16917a307e31df19816658bfc0b33291370f8c6c34dd8014ffceece4bb4ab0f8ecc3c146e4ec0f0513f4206ad23a07c8a82a18bbec3918ef8970df6269e7d529987ac82a05048a7b19473f423187891bd189472e2ab21473f423067c0f931879be40b832b41))
(br 157
(k 8 12 0xc69d158e60ce8ca414cfb780e73cec233f2a148726e560d21ce7cfb79760ac3fa5981b39b0500b3a0ac2b57f87ec2b4df784a1584c0a1772ba06b4fd8a5e61c4dc48ac0297eca5697926c75bc6c1fe0867b7cd8280a731e7460ac14bf635b4b79c827bd2c8529b1be7415e67c5414828b36602cb3e4bc52de0b3e022f2363cc14f33f3a26d8c0143f62a0b1b0ef460152e529b639f2b0f0151d01d05156f00a3a290f1b0d68a5c86f8f29059feb)
(k 8 11 0x51528a44105e652d27cc14129456b0363e13e421bb914858eb1cc942c028594a3842270b99f5323829fce8cf1514405cf9f022059f0f010cfb7aec16cc4b8f964678a96815b91bc7697ec3cbc15066c02d943f152730dc6286740a49f66f91771d18d8d60f0546b27959f03cba01f2e4fd03f0f8c970fb3a7e02855768c4f8565c753f9573176721447f874e27f0cbb2f0fb34d)))
(br 67
(br 157
(k 8 11 0x2763c3a0af4f1d190ad660ffe339a0fe7c2f0af36cd0c05d95753e4f02020e86f614d808cfb7822cdb34313c081a27d0d1427b2ae84233113905002ad003d2563206417ad0173032566b870bad24fa05bc19f2d26f01164d6954f734326cde02b9802ba15ec602323a4e862799f15a72790e95a7fd27cad37f30749d79ef5d271502ade0ea1d74450148aee0af1d4502bb97845153b8981d450b19eb)
(br 151
(br 99
(k 6 9 0xb8d22b650942557f851eb0ef98a817ca8cac31a88a2aff7993e611f15016562ccac2b59c8e88568615f5d09882b4306457d611d14599b1d49)
(k 8 12 0x1cb5a4eca3989c73434900107fc21c1b327110741d0502eba0e8c809287d370566e2e0591907cce8e8431395828192b13806567c5db3a3a0e69ff4f075650d4c950c832370ba6d36947d396b53e299ab86e60770ca605da3225632022a3953c2bc2e72ca1f4dc7d1d1506d4d17875d04408edb34a139370bd7609db816562e13c6c112713ca377871db31a4bb02b8672165fcd22be7370276e44817329a0a82cac5c2f04aca49130588927b49340105151d19eb))
(br 129
(k 7 11 0x7280b456b1d055bc017942b370b816650a8e93ae97e014754e16439782386d140a3a0dd3c08b22b0b81143a2814741ba74f0154228514372b10c1444e6cc0bd3d145ea28425fd1fc911559010d291152b41)
(k 8 12 0x1ac9f1047ea51505958ba05f3661514113653e7a76048127f97ec016ce6c560110e00564112482d9cd97a753d0c064e69c2869c2e324a0570eba0ae9453958082c95d28073c2ca94af4464545bb8d3610cbfa19611aa45a13546ff748a9598a0c88720073e043f06302188ad3cf89d1940604ad0ebe67e2aba4e1d4541540a1c6c0dd3813d159430a7ec1fd178880c0d980b053082a11e040ab75901703322bd269c0464538a82b360a8a7194961411d))))
(br 61
(br 157
(k 7 11 0x6115cf842a1192e86151b984f3e13822cf9de68c63a32046cc32146ba324f02020467c275d1bc184bf6de76174fc9e0415a324eba042263210cfa488e9b113905146ee873784e43888c127319f0747ff04b469e2dc383a4eba13a765fb164e51e6ef44013b4f056724e0791b05611d191510eba008c16f6b182296f059feb)
(k 8 12 0x361509f3905758299c8c8a81d5141492cc1925185762a5df58884a104152443ae882937b06208e62a20817732527e84b062ee7c0539128322ec653ccb3ff8a88819510cc239082cf89ba30e46451410563202cf9ffc9b0e4642b414f1549971749f4900f9008c81d194914c370115f3e299babfd74540a26f90e9c83a2a92827e284af01192b53e02c6e1c1d1c8c69d16cad4c2cd1808c8a8379f0a4370e21eeecfac2e7040ed0854a5442b146841d49194131))
(br 76
(k 7 12 0x1d19a115e320243857f1cf9382e509c8c8a81b8709b476615b0c5233d62bc5445a1256f5be0e68c0bbbf1e180629011774202e553c1cd0e29decc1505453c65de6813a10a9ccf80b7709e061f9075860bfc3fc307404a68c6c3c02615455b98c04019b0f41)
(br 100
(k 7 11 0x872450e51177d6413ac731520cbf4eb20de9ffd065e288110539209461125005de138ffaef27f9e61b9ff53eadbd09de61b87ed7f22b2e1d5cc82087df0557cf801c31594cdc54fc75c397661273d)
(k 8 12 0x5416b30370f3938cad1701f203e7dc3dad39151901e733e032a373150fc832907e2bc61eb0c3f03f67a53461e360781409ce43ecc15005972131454e67c0b8a82b15004142beb054eb7b3af0c030155e52021e723204a721ebb414903ceb078bbeb05d761e4ff04a97ed3aa22a4a879d9ffc0281b170f1de722a7ff970649de5064a451950e6ec43f29840f950e6eef4875d8b30521d77efea4ace874bd3c0106ca4eb871385601bb3d11))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch190 : ClosedState 0 238 (0x1010020c000000000000000000000000000, 0x24c3490000000000000000000000000000) :=
(br 91
(br 99
(br 137
(k 7 13 0x33d561be5b34607fd8428988a376017d29e73d9b902c53d1cb8a2621a4e7461ffa50ab361292ebe314719e99250d88a7191407d9893e4718aaefbbb6c83fbde5f47c32f42a98e78314701f7c6730ffd28513128c3fec27604f5fbda33941db994b7a1ce94769f9a30ff8558318b95722786d836959bb0d)
(br 149
(br 169
(k 7 12 0x1860fb4b8bf54e64a5fb1d41c5722fe9ff7abb24a3a1888b991cc5f60eae7649466b9bad180c4870f65aaa306a57e819b21fe7556c4fdb997ec73cd5106c471bf794128d84b6bde17706b67fcd12431251f0f)
(k 8 12 0x17f4cf0fc5fad2a2144d2e26a8becbf60ea2517e87fe2c165a5d4165751c94740b9c86c0fe2c5c366cabfc3f65f82fb972b4c7bc7f1fd5fa568424a5fd05f6b517ed3878180fd1018aca7ec3d3f222e8c13fc3d3f6418ff943fa07dd86817ef54128bf4b2d21ca3fc97ef5404a722fd691a754df2a2b65e82faa012439a2cb4ba8e908565a474b4ae4b3aa4a3a34874455b092fe1d38c2483f24fd7f02e25e96967f9be4ad4093fc81076b42507e836538b8a2e97569bd0f2f))
(k 8 12 0x71179e1e164bc744fd81c5e96a079e1e0bdd41786908da6a07fc27ef3ef45e4a3a760356c13ed3f60683aa85e5a849751883eefb3fc8492fcef862aeb21e1784707d9ab720602f034706c7cb64ab22d2e45c8fa9f94fd812eaabe4aa5eb21a3b365c85a511d84a2c968e80fb2c8781807d9280fbbf04f5106f951a307ddc80bf64baa748ff2279be546e49f60ae2e6ad08bec5f9aa0ea36a20cea423a6e410f4ac8581fe41f951b907d928185a15c5cd5a117d81fe5cbaaa36a0ee640849faadd5b9252f5bd9)))
(br 134
(br 147
(br 175
(k 7 9 0x2b48492134244b4215a620eac9294a498594a4a859be5346c205bcbf64a9bc1290a8ad8692528a682156ba49421084e5243ed4348d8fe0db79d934ad24ad40b1735684e4285b49fa0bf48ef4fed6928d22482e69ad0621f9835108b5ae9250f19)
(k 8 13 0x1d14c656453ed066e44d22cc4b54fd84d17e89a45f6d187fc09ad8c93ec0f5c80422d3f61fd03f681db90be31190176a3a24951162f9010845a89a4ade781817c768c3fe0e8c80bec9b2a1ff0f7cf030e8c89fb07fc9905c363a330ff311466a458936a9fb0058ef681fd0103a6b9f467ab3e543fe3d48e3fb19e6fb2dc183e04a8f90ee79beccf533504a8f913f63a74fa91cc466f426a389a1d27ec3fa37d1c4989193f067f38d8c81719066d4e44933c643cb525073b))
(br 141
(k 7 10 0x25d6c3e269d499bf3b05e89e7ad85aaf8f96cee9407445d91b22d7c94251ca4ed401128811fd8062c49128e83fb0f19030de03f937cb493c74940f0c495344d1aa9a1d2524c514d08e92a1cd35474e47492878c84a04d1ca67293b52f)
(br 149
(k 7 11 0x2d8c9c2058f8df31470623e0c964beb786766797a27e57b9e1e3846c2fb3847f6a099edc232b61be3fb24efd3c108b92493b58305f64ff57d0e6a0645fd8b3147031029fd03c8421490169fd173344b42074be4a1284a1e3207e12b69a360bec34a686919378de423783ec3e943e248244a0134bc293395bb52f)
(k 7 13 0xa117c6c0981321e1299cda80c878244c0278c628e02637b21b53d4632b77225d6c1ff0a2b6334a0c51c0fa3e182fb8ef45583ecc51e94ec0b3d8f77204ae7851cf37caa83ec288d866f4289de4fdb54af6a39da2a83ee66942f84d3c55a5354a527d92e285ff2268a4a126d4a2190f026e11fda8a26d1b095b2f4d))))
(br 89
(br 96
(k 8 12 0x6276bfba4f905abe23c4a94037e004174d3b196993b8926c00bba3efbeac3a881ab31830639b9611f75605a02dfd04c2ff55c1ee89b17c997eaa62e0f905c310b8e847d9f80bdfa7f49744ee9df57374a419cbd20fc3fabe947d82e0c9137e27ce6a7f497228620f905e240702ff83cd27cee9d9d24fea9d6841b8ee83e2ad288a1f5320d5a7bd591fa2ff18c832d6f12e23ecbfdc066c610854c17bf808e9280c73412c22e32cef9a067342509173b32c188c8b49b067e00c3fe0b9d2ee25611d0b)
(br 102
(k 8 13 0x1d244a003d24a14cb5245357170abdd8308fb13642ffdbf0041d96d6eea4c992e22f795c0f90093b4b80193ab830651e0bec04a6ae1ba2f97aa98fc1f22e47a6c17d813f5445f68fb20c24ec1db88474bc7812762fb0108497a526cade54f0489b4f03f7a9928a61da6c0452ad83dbff64c0ff2f94bc2498980cb827cbbcec9301474939005d3fa9f96a61e94cee29e59ee720f914c5107fc217ec8404e5240e5567e02085ba4f9376ac21393b8311)
(br 97
(k 6 12 0x2487f49472b90817d81d010c4ec85264c530681ff0179a32c20ef3e7418c98c30ff8b39e0fd8253fa32e4c22194903e439084f462ae1d2424f39250117)
(k 8 13 0x69360e4863ffde1f073df5a1768e5783110779d804e6b524472b88e761251c83aba5176811114a5fd01f3d2085251cae72749d289839326c05d589917dab809bf7940ee42ae02005a674939b0029b0be765361ab01a2fb5747d8c2069266c49b08580b93a502d2605d5822ae02aff0fd816573a6ac0b03e44955f483b00a387aae427083f4907e927fd4709ee9c82d9dab8bec374ee0c83891d29fd3a43a17ecee0c2e4f345c0928e7642ad0cd3b83072775a134ec0e1097e2d3b9b499395))))
(br 79
(k 8 14 0x772a9d026575dd904a658ba387f2a0e73f512f1b4d02f953b097189be73c5e0c41ffcf19a0fb4a979da6d281eb4da831698b09d1605f73a7513f64c9792e2f7351022360460ed5bf34ec2789d74026ba162b82f5c1662cf7d72c25e2c9fa4f22f5c2f13b167bea4ad2268f45fa787d4f25174e79677463496b9ade2e06ced16a516a5eb60d8f9f80687fd771602c4a2e136b4279792a384525575d1d01)
(br 74
(br 149
(br 113
(k 6 8 0xb813eece45e2c22ac9ba420fe48e131709f26c8fe48aaeba0065fd0ff80ff8bf417f43fe3fbcb1a4323ea7ed6417b883e0f975114fa22a1c470fe5f7906315fd91b)
(k 8 13 0x14316085a47f348beed4274c839d0d1c58215113c9c278304372ff6a76007ca9d8b1745d1fde58ba2df28bad2b2749745f60680b2b869396c990a73ad317ae09d698b3d09a225e1683d2745ab86fa80b2d91c09899ab5707f2132885ae9bf79430af8f52f57364d9730bb902fb4fe82fbf56d0da4fda13b1702fd9513485bd5265444b97b4a68fa2d8b676362282ea2115a46951ad0a3b20636544ed753c198b9b))
(k 6 9 0x32c21189dd081c2ea395c2f0c419a31751f6c2363a26422321658c6c366ace92acd957990fda3ec2d8ae77b24de5186329d1aafabb4d0b63d57d9b95d17))
(k 7 11 0x126d42cb642c030fe55c2b93c3f93d15c0fd2ff50ab67ea792445a7ab9574bae2e0da94cb6c8f9f803fbbd6919065bf3434dea6a2e6c190bf7b20643fa3654432060b8c4592d5f8a25fbed57e99665d1f19b265d181799197f0bf6016362124ac80b1b99cd6f3b))))))
(br 97
(br 154
(br 42
(br 148
(k 4 5 0x88b86c3e01372c26b47)
(br 157
(k 6 9 0x2e21248d60b8c823c7b5bcf58c2309a8b41dc10905f2132b8561653a56f3ae18402261ace46b79478f1c65b1902fb130fb59d823acb581b11611d25)
(k 8 11 0x4d6cac5b27d8821a208034e0600d9fa49007ac2b09d869c82158047971b082761a30043b7605ee4175b34876021d6b25bd172095745f2df170042147490493b01104acffe11e746b1acec06020987cad3e5c2b33ec2b27d8111b0fef9420ac9f649ef8bdf94e5d138ba2729dcc5c792086349a29cd08420c9e7accd05f7421f2511bd03ad62b3ac3447898d7120449413dac268964570d01f606022f935)))
(br 185
(k 8 13 0x2b0f40f1e03ef5043a06fd43a0dd3807314980795838fed9260e81c6eac17d97407115709c18c08c813220c6ec3c5ddc0f888734229cac0febb58476b09d80992ac89d93276857c0c06674176193238be42b0afc40ec991c0efc170942e1e0b8888253a282e6742074842ebf49bd310b6d607865840cf8813f15b2047cac1c0e81813256b02e023584b7ec35ce87ec0981fa1f3b04e3c2872c4fd584f7144135c0c2b3ff84e1585f2226a05c9c2211efd24c40cb0882032b077f)
(br 55
(k 7 11 0x3ed840328c03928e80e03878cb0f68990fe841350d019353b1be767ac205f67b865584c6a0bed1c0c0427888940262ea69ebe76832b63b5d77a7a0fd6c07f4b4f5df6f20761fd01de88e2219d311c5ea39e98624470f449c5a117db5830f892850a7928c2a10f1709e2853c5c0e4bae3f00cb661a72b)
(br 81
(k 7 10 0x35cb9d39c64019589211ce685869c05d642fb6b07ad6f22498235ce8bd984876dd9e567720ba9c042772c0c23a863c767ad7d605c0cee02e79e5ed02f8a775fc9e8c21929cac479e8edac1c9da9c2e029e184ac2fd862a3ef8fb5ac1ca3159ac93193125)
(br 29
(k 8 12 0xe3e4707b315b308b61d8bfcbf2604a63260bec590becc68431171307e320d6b3420e3e3593ab207e076b5b00b3fc1eb580307f56405bf60681e320efb565851f1407a3ac2b208fe2060bec07595b074f5ac6b9e80c193b014f0363a3f08e7a0d3c47e0682e320e06a322e7ac3ca558c32601b97da2d1303e17c9886ba1077b032c2068fc4926188b87f433a008d66106f683d67e8ed651f1407a3ac2b211c0c7616812b2b60e9eb587a29e4c0656d7cb22fe25181f263d12b3acd705c3ab212029edf9)
(k 7 11 0x6cd4747e284fcf15e9d21d09242618b9d9e8fd879449d0926498b9e9427f8a0b9d20beb8749d045acecf41f3f044e91735770a111bb04856359da9c438d8e928135311cfce99304b5647db3566095d174f))))))
(br 147
(br 134
(k 7 11 0x16a0e270ea0617c8367f12074021e3a9a836623a9276a748b83928064bf20e31130b81f11fa41c709c9d4fed52425002da933508b260e0b91cfc239fa480f1c40704c12cc320628c04337a17c0c5f26a078388e1b3f27e8064708a7fbc106fd404c5f61f905f73617c531a1)
(br 149
(k 7 9 0x1dc16799e2f914675251d42fa38bee84ae762b871910c8be491074d2326fd099078c9bf4ecc457314ee424904f46810947fb6d87a78754106673113068cea4a6b7a14e842518ab82624a39562f1e019472511ce49f20781fc67301fde5ed573b0cd190f1d3d)
(k 7 9 0xf24fab4496a89490893de5006324d9591eb29f421eab83217ed4623f43f1e97ec67b451988320f9e13de4fe238212fdc4a481713fc1c62ae3a763d83abd4705f3120740cb6c15303a0612ad806cae86f7046089f251e7959afc6ac67b599e1e3a83c3f491d3b41)))
(br 140
(k 6 8 0x2eb29d023764a1666e841283caba12b00383e564ac3504595c87e1a68504aca103e4f450a08c15f06a0fb131047c1f21a0200eb60108f1e7a4a1ac0282228efb9478fa1eb)
(br 168
(br 70
(k 7 11 0x4496cae9c1ea2844ac8c873661bd65a96b2e5ad594e24d16fc7a17526072e53817d9987326b59727ca48b5272ac0f13da9297e0e4bf203fed65d27bc1707c806018069f7e0bec3e033500cc435fa8d6761d3d5701)
(k 8 13 0x75900c3ab99b22433c956eacad040751c0c12684c137e988060e13ed6cae9c4511c8a4a4491435a0a9d1227ca3a4f58b5471263d6aef53c6a315f0939d2d558ab031ea38be41707c86a4f08a9f262782fb35f3094253d24c276dbf1b4d49fa0fe4664531a11ace6129696aa10b86da10ba7df8a1a701fe1747310d6761d3d49010ec124640c492d95d381e12704490309fab601d6434ad0405ecc37ac59017bb4f1884e6a1a15c312527027e92cb8782e4bd7e40f94903017f))
(k 6 9 0xebb034e81f490ac424f5703aea0f52564242eed41f20f46376ae1e02449269c01448b33cc987d241105efc01350ecf46b0757eb)))))
(br 100
(br 79
(br 85
(k 6 9 0x5282ba89784c170b5b08202f94ad5103d90a2063bd604b6a01d6a883dad0f4958c05fe4a8e1b06b962e16d6016b62df6a88b61ffc73c5ad59db5822939561)
(br 96
(k 6 10 0xd43c858882539c4a79110bf517035a3731d43fbad1862a39a308a2738885bc9d84d0b3f061897d41)
(k 8 14 0x1b4ffe9205be835b092865e0be89e7d250bab03d8f23ec9402f691d27e93c9484ab52804178ea0d6892630cbc14f197bafa162e8e0ec980d0b02d5b2f410023d2d068e86127978c27a0bd86022fb0834d4ed5c3049bd65186a24e676e44f73743527e89e5be865be85b18276d1ee37dbe92645dc5e1c30928066c87494278fe72c30a7bc858094bc7a163a07f2167e01d1fe5be8580b3f0ea490849790c2926e87f213d3fa4217961a93c945d1c1e42c3c85fa8b87959184f417353b570a553516595c5149b511)))
(br 85
(br 129
(k 6 9 0x5c92da81a10434bdfc35c88640940f641d00e45ad3c4cab8992593c50b0ab5b6b1acb65e0b23ad67ac65285ca0ad9784c9bf5043405fab60dd91ae2206d0436e417d82fb256b0351)
(k 8 12 0x99730fca041d35a389947d84f23ec7f213eafdfa45c0d034ac1911c9c0eeafa45d864c0bfd840b20f7c11cb0c2928e2e04585d20445361db4557a916d8a15cac2c6b510642cd59c6513fe7c88f6b6c2229ac5b08ab7b217322b633360e7239e55adb0978a22b0a3a22b0acc1cf61912a8511301632c2146d7656c0c1916d372a6896cac3400c2b4ff2aa5f72a25a8991fd9647f17ef3c652ac2278a2b7b22d8b5ab616b3b41))
(br 73
(k 5 9 0x8f0d927dd18d4edcc87eb21c22398170e8e599cd0eaf522882b0d7341)
(k 8 12 0x2e321621c322e1deb03f2fea68740eefabd48e6821882783188590fd613f4623f1455ea40b083b51949410fc30b98111903ad6359789f6e6164a13e1fac3ddf42c2cc5c2d1c110babd49eea83227064744a06b0bb311438223bd60a3661d8c800a7d9c38bd4892821670e1643ed851e682e02e64a2cc5c731d02c171d57a914466daa482ee6821a0645c0bb980bb9e68592816032738961022b3170b470442e0882ee61d6157a910e348c8b849191deb3d35))))
(br 79
(br 154
(k 8 14 0xf91e03de71dd3470740a27ff350ffa1fc978f4772c7c846318cf73f472b8b81d97af94c109d8f83ec62387cfe86a4e9318c40331f2805f34c5ffbefa5e3a00df4fc847c1e98c74e7170d31d1fef81dd31fe58758ee99827e92428e14c5d5ecc3c988a279072cc0e0f7ac9af3ae2ac00a66acbc4ced97c4d14586af4cc4a62ac2ff03f46ef3e9dbfcdd1bece7e91fc8f9d9821323f92f4d3f1b)
(br 147
(k 7 11 0xfd1e7a07036a20fed42e298d83e4ec2f1e8530ae1e7bea2e01f9a36108428e0bf945eccec04cf2ccab0851ed63c0f3f039c5fe421747b31062ff157324533378d89f6a774a16e840fb5284079e486d42b908bc7807cda89b427e0a6ae423f8f3023c90da88e3f7b8f24342449130649173ba9)
(k 8 13 0x269681f2760348f6bd60b80f171fda82e3602108b3cb00e1f91087da8b62dd5802ae1fa38bd4875e19acec03f580ed61f8081803f28181be5354a868d60341c1d3f030fd8124e5b68f6614ca5f71f294a1f73f36c23f58d6350123c7f4a7207e022ff3ae954c86d40357e54739dbc821a13f39c1c6c1e55c84cb0f20f91e60c86d4071fd0d497a882dd2b581fc126895eb5b03b5e686d7ac9b4a30c7f65d9bc3c5a8eac8097847a103e4f4010d63)))
(br 85
(k 8 13 0x33cf41ff519a2b87d6ccc647492817d5b0c1912ae01803e47f620deccd332fdd58dd47dabb08b94a0f8a2a6ae006a232ccbf5207cc3f6ef615307cda844b0831d5b0d282e0c05ccfcb536107c8d87816570d4d62e375c42ba8a998ed413206a3b683508de33c740c796b0b1beb0d796319288a03f0606a208beea6c2ae0c68fb70ee83f93101f3ee470c55c5c3cb081ff7187a411f6c7bae95f830a23e30a9ab8ee51196a6c20f9b5314cf359bc27796119772d9513841f47e856790d77b977f963a1a9)
(br 73
(k 7 10 0x313b0e8d82b908cc0fc8bd985e53248c61c9d936a60f9b505c3a0b8753fa18f74513125075360f91b0f00d07ec5ea242630c63040c1e6f0b1d1beb021b57703bd69b510747e161f80c1f902e1f760b8fc591d350d0429e5abb816a1633d03cb5772881f210b3ba9)
(br 67
(k 8 11 0xc8611db3064945085c7e186cd3cec6e9d8a22e22584167e4e05a74020ef4d12c23b52058ec1ac2ecc5c5113236163bd60c8438e8d859b60ca8853128e464bc72d983a3217d67088457239d847a15a9f8fa128851d6a3a2495c109449cdfa1448684577b806422bf0d98bd486832279ca4e1bcef36cc0e8c80e8f8c81d4fda1c6c2c940f979421fa38a6ae1da84423e160747d8c3c939da7e067b401730bf6de760b8eb0d48aedf2858c07df5bc01204d3da1d190beb3d)
(k 7 11 0x51008c833d659805ab8b8c803e4e6940e93e42f1f8bfcec07ca9da84a7f095446c3c3b9380e83b063fe55120c62160620dde1e23a687611cec9c758451138aeef0fbba905e320c4642cb3eb10f8607fcaa20e83f7a16062889c2113e8466eea40746c641dd986436074649404378df596a0c45c3e1fa38533b570b08f420b63a93dd5))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch237 : ClosedState 0 238 (0x10020c000000000000000000000000000, 0x124c3490000000000000000000000000000) :=
(br 100
(br 142
(br 79
(br 131
(br 169
(k 7 10 0x2b41c05f58880dd6bcc9826598899b260844cb3113364ef78c609a8fc56b6838181601394eb514300b2737e8c47e759441c0dfc590b44c0616d299eb33d5516a22002dda7bfec2fe5430bd82f2ca36faca5ad071d)
(k 8 14 0x238ad1da505947c539c05ad11d7f62f9169850c011a41d036bfb17c80e4e6137fa1d2686058e5730ea1f8c588eb50a84767cb98ad437929417c8b50c1c613ac042d434115beeb53f05a8441157c93fd1d0c5aed8937324d94842191d96b69474bc110a9d656b685afe0e4580447433f16a223488e86ca5aab41c740c1b3680ce61cebc734714c16f2239b40608e87cae60f1e529f95e3699423d63b98e941fc88413570b1d3d))
(br 147
(k 7 13 0x8127a451600b652a488ad077928c04079547cde8d96536794b317e91a239035a0f2a0659ad99a3ca54f400d0d452a8e06a4e065bb31105495cd3c8a5152f4b6f22de69b8ade54894a57790dbada59507930a60e3b00fca59910bc0401a9ec8763f16cbe54459c80a7f66fe0e559098388e0fe9ebc833c5f67746021f83cace09e8beccb3d973)
(br 149
(br 163
(k 7 10 0xeb2f1b9c86e7e25caf67eddb644775978e9b23f209b23a0dcfc914157e86e1b9f85eb309ecbd63bca0fb075ec9bf3808f2d988f975a887e3522e35a4e475bf9d6d2821a6348d348fedb20d3769e863a2fd234b31d94a6e7211ad28e822785d8953d0cad0bf9576eeca110254fbb8d1d59)
(br 175
(k 7 10 0xe630e5f7ca468bf45e9aa3564cd3b0adafef3f19423be8422bbecbef942fd0ff660884a0ef95fd951d6409ed22fd395320fb0f4691295e7ba3f4a7acb2dd842af025e9214704a42af23d681b271a3a2443b7a0e9d82fbfab9249119aca3bd28e4888d471dad0d215e5074d22fdeb41)
(k 7 13 0x139b8743fa399c7661ca6a3f73a31a40ee8dcc3fa7b8607b1a410feb0c1d0861fdbd10421de8f51a41d735f0e5f7ca0fe35762ccfcd91d0d939371fcfc3b1de53507d83f9f8311f9dc693245e08d9133b350fe99a708bed3387461a5221eecd786e1b9666b7a1bcb83a7a1fd590d)))
(br 137
(k 7 12 0x25f040df32b2f9e5d84739147373d838676254b611cc47eefb910c47f763acdf64341505564b3438768e160fe1c027ce2b2b662d8ed1c141688659a456594cd335573c432f44bb3e55564e4dc3a619cb1a19f2ab2a774a33e543bcd08e22721deb2f)
(k 8 13 0x161c09aad9978d25b0e879955502c0cf400cdc59afa90a66e162192a59b30dcf40e93e41d4cc487e393753050d07f6529c87a04c5fa3d0304fb350130707d8186ec809c781808fb847f75aedb0e3cbc7a18cde9654b503fb00f663c0399652ec5103071d01c82618178e9a9058601e3c3a072fbe5186063100c5106ab838d99101d7ffeca895fa00f9c1aa88755d87ca5e0fb0691d0741d5b412f618a21d0317e99ecd14a2272419543eb)))))
(br 85
(br 129
(k 8 14 0x74869e0ac3f78a069b3b6fe0e8ac160adb50c2a06a88d90d0c832912b27d85607434566321e28546c83f21a2b7f59351521a06a8803fdb51cb62c9e8edd8e54896aa2860edfc861a033c635f106434ad045a8d41fe23f949c1a83fc353b5133c861fd94db225607e4b506e3fe7fb0dc17f50d5f6c2186d782a51799b41509a055fca6bb21ed0c43c52ed44740c054d415d0c176c2c17a198a5103470263fb0185e1fda3836174a10c0caa2d53c59c51d3d6b)
(br 99
(k 7 13 0x2547f91433447343a50c29b4f1442a5fb3b2a81b6d688dacd144da732fd9d80a4db9c2fb3705f36ae8626d3c01cde88a2814d9d81b8bec4ab50fd84df385f66e57ef095b50eb41db5aaa98516d3f82c8fed2a513b04ada86c20c323e28b21b5a38056978c430a9af8886151b3a2437f0300ab7e6441fee10d2b)
(br 104
(k 7 10 0x250272041fbe6ae65047e51ff6479a79fde4a20a920ff0185ff77ad5254739cc273bf82811550ad8a09dac569e861e8ac29ac8191fc9da3b0abed8b616fa4f45615f982be9439543f618764372bef15)
(br 84
(k 8 11 0x126498b65616498b6574a498574a15a949306b67b0a997ecec52d693b7ffcc93021a8cdc9f2bcc912a8919361358c644b595d29e6e709c40bc947ceb47f2d44ef2cb48a4856a3ed54954c272889448a050f8a1be517d1f6161fb034cf159b8433b2b46c8f39d0e05841285b5a4ade9fe491d511bb2431873f9e6c6c9b836c2161d839e7f3a197a4885e87cf36489239e192ba5ef)
(k 7 10 0x18a30a383b1e9480601de892fe066b6366c49076036dad00cf58417d99416234f46d5305f38da298f5955c3fe87a1fb66d69c8b5e92a86d30a79446d8d1d2614f0d42aecf4c68daa2ffd053074f6376423c5f2a6c20fdad2505)))))
(br 91
(br 99
(k 7 11 0xae529a0d2ca7217fdd2f715cc4945515ad3347334a695407ec947ff364d47e335b43b5531a3c310c55218575112954028bfcaf5a3b360ecd4128ed68993ba3010760280b5a86028ea8eca9805e3a6a0206a6dd84da3310942fd1368c0c4a534ec1d615147)
(br 84
(k 7 9 0x13401c30ec0ca697c99b213809e83d370c79c0bfa4e335a0e66e9b3d250d9050e66e027a1344d0507ab2026f266fdf3134ad3904d01371345680a7f2e589a1353da4d955650c4013d13c62278c78ca4559b250fd8154e595966e4d94619a50b4694d1380d68626a95a03364a04d8ff989b81892eca9812a7cd84e01a79b80827010bc55314da5e7ef)
(br 74
(k 7 13 0x7a2a8f46242ae1b05f6154ad6d2f0bd368e9e239a8733910c74109c84e3bb26acd9e828762ec74f41086d2f472ecf53cb535e906276073aed2730e9ed18798e9a83d1d13988e10373fe8a4c43797ef0dab2ef47031b447b6a38af391b2d336658ef797873390b4e66d1d3d4fad01)
(k 7 10 0x1b4ad65550fa09abb69399acb36dd8da2395b265e06b5b3f2e5691cfd44179ae553d29308291541f65e9a0a26e5e00d44518fdf3b566c063860fbe33f868939483693948376194b4eb9e8569fb49fc3451652d2458ceb9787e15faa29e1f8d205fa72a29e860cc58390143fa37ad27030181))))
(br 97
(k 8 14 0x146d79a42063464e409f442caae334d455111b1c63b98c38b34f043570b776500be73724ccfd1c8a53c423f2724493b30fd7a3da3490acd27f0ec7fd0c4e34fcd273355eb549250104477652cd243baba7c14f1a480849b36103d572702c531eabb29c87a0594fbd611ad1c13b09ed18296b55250500461c30c4f28e3c8da625657861a3211fc51c0b0daa4a0801159385606066d5640d598040d599acef3408466ec1ac084a1581bfb2825691acec6e4e7241eb)
(br 151
(br 67
(k 7 12 0x138dab31132827cd0e84e02d940be7370ca4e3bb609c44ad09dfca2ca73d61240da7ec44643353f6551115a721d5173252bcaf3f043131bab9c811f95949c2ba8b98ed49ee9b15a4e724d84e7e15a6c28d6a7ce4dfbe656bdca500cd847cf986ff147cc435a73de2a368a23f9446524669b5f4fe51653ac0dda7acdfa0a3f313cb09fbdb74847cb55a7cc941badef1541)
(br 73
(k 7 12 0xa52a410a4157590564ffe1b8739a39c5415196b53e73de54d98c654905453e4fd029370fd8e715b35fccb828ecce454a3a9759e857f94bdeb315056a4778aa09f8ca54c38514112bce28a0895e7145063ffde2b4e4a3e7b31531)
(br 61
(k 7 10 0x894492598a9ffc4f93822a213bac82a9005d675f7acc54fff2e072a96d1cc949c5dd49662a7ff21c43ec8c23a4eaff3d09cafa920847d7809660a186ef27013ff851012d9342b2757f8a9f8928709c271ce4f1ffef21c723fb31531)
(k 7 14 0x95449121d2576549d62aa27ff1244ebb0a54327db44df213aec275d80a9ccfa8abfcd7689be53f20a8a22715bdeb3153920de84e0649c94250e4affbd254ed449fa13ee7155104e15377712afe65ceb2484e1384eaffef09fcc09f9d5a725dcdd98a82a294dc398822272bea4827780b3e3710c219b80837b305f55a8a9f8eb8700425e5075842bbb39c3a39a3273d))))
(br 157
(k 8 14 0x1cc028cdd966548c9cd24758880a49f64b46e65490209984dcc630a8c9404649c2718ea5d70e3986b1ba6d4c16011cced3c30d9adbac0bfafff064810fff28af27dd1f38e49c54150448165b30af761b4940eb4f5b283a920ac769eeb15190c29fb248024f1573001ef151e6a43cd49670286eb8727c3ea05841411124472fd87f4c603fc23b0ed9bd48f2365e46cbc9bf7cc15bcf78a831794d6ca3bd64e6a13f66d90505727656d90e435205fa560e429792b09f67bc955182205393cd98a88f1cca8bb651deb55)
(br 163
(br 67
(k 7 13 0x560e71d652743f581d1911d262b03acbd64e35c39bf40050526ca0037a128be44161651847e4f7589c55bfe2b46415a0b29d62a0a939bf7cca907632021e717cb2939c803361d6ca4e3a13c77c9c5fd942a9282fe8dd68aa0f781deb21ea41253d9505b465195aa571957b362486507fc110fe864ed3ccf2704474060415858e413d0d9477ac57a9b3)
(k 7 10 0x6cca439793637971f8364dcb93e4da893f49b15a7936104c47e56aff0fd8415126dd69e209ffc75a8a7ca90ac54ffe0bed3e5c1d208162b94c7fcc7bc1fbb90ea2da4d9b7522ece49be315b3))
(k 6 12 0xbdcca49552f59673605fa09af81317e826bf7a6a2f98895cf9709fa0e6a21513350548e623fc30050ff87eca419605525d8ad986ae65e9a294262b859389b15b36b))))))))
(br 104
(br 132
(k 6 10 0x8606a8821c1fe0e86923bdcddc1ec48dc8f0df1405974900c896b03a5e433ff8129e1e8d6aa619f55603090067fd79946126bba0253fa49c5ad15)
(k 8 13 0x1be276ec060365c5b369205805e0e595bbe2b5611ffee11ff66c315cb84947d804836cf2c9b4947f9cf2e1dc4dcb4fe847feea484f9e721d66bff1ba92e73fe988a8092ac77389c8bb98c70e01a6c1206825de6a0181b3651057ba4f93fe8925a2b5a6e0629fd370dc0463f3ee07f859245c0486e2ee631c3d6a38fa43887153b859263c03a49ce40a48acb8fa6f9c62443a7f44d8ffbee2a77370f50e1549ad05))
(br 99
(br 66
(k 7 12 0x560b2e10c151c0516886614717c8ab23be88e924f90c4b524cd9364da3a985aa3cd8aeac0d0072486893aada3584a9827d85f686358377d1c1624238c2a60a086a2190513b2f054705e760e85fe61aa7360c2c3e30c28e0ae1989da68acdc244ad361456a199b2f0713634375286ea61a08d6de33f82f51559b3bef)
(k 8 12 0x23c68478d172bc058d0146dd46b0154c562a1b462a347021b69ffc1cac155536c07f3188050717d817de580fe6027142bb636ea15435160905dcc14fcdd44d178d134a62b157d370555fdaac4d37150572c26a38ac5c2caf2a89a8e2d46d4fd9551c4585958383b1b00d7f468df7bac195e0a9b8428e2382aaf47fe280a8ee5b163c21658050b32c557f602857ce5c4d8a91c21dfb742b15af3149))
(br 84
(br 154
(k 7 11 0xb3cb9d771679659f38b9961eb48560626cced82d3d318ac0fa22739f49ef45b021e8ec1155179dab0b9bd0aa2e0e9546f0674564b87217ccf8a69b837da3fc658566eab1fccb87ab59347f229764f40daa996ab0368fd1bfc8ff7d09b38f05)
(br 144
(k 8 13 0x29d5ef80d97af15b1e568862f907d5d849788606598acdf530d3fdcba483bad27f40d979f0347627fca62b06b094300ed62b00ed62b030fd8a65effb01a8d07d86b030fd8a65e7f9bd16c0306d981a565686d4f540d036cc564b86c1b77ea9efc48021d0043a1beddfa03fc72a6fa37c367c3fe8ea3f9224ee4d9d7cf7453609c956579cc7e409469863f75a598ac0be1d3fe2b3fe84d8752877363f99715af732c0ebbbe8a7ce6fb77e844a7feb46fbbf1b37)
(k 8 12 0x1fccba4a26d43144a7c2dadab01dbd9b23f606f99365b5a4d8564e0ba1f049b0d3101d2f4cce8c22d0c27f90d9b1b3715e364904f930fbebeb4b52b40d494ff0cb91a16d6a7eac3ac68319ff70cf456a7ce426eb84e5626a444e0fbbb0564d0fd8399ddfc304f5a14dd5f63434c32ce6c272b0337011363f909337c256926bc9b09befafad2496846cd95f5bde2acfd581a0f4376461630139cde9e9583b19088aa03a3464319e88de877d68d968a6010d9b37a5)))
(br 79
(k 8 12 0x2186d7855d6f7925acaf2bc55d7d6f792446868468defce82d618bf1b23fc377c0d30efd0ebcc66e025781d757d0d622369de3c779714c6c8d06ecc21b58ea01f9b0a9800c9f686d68f5b1201c23be17d8009ebb8d8771be70e76d0f5dc6df44347ec38e35b437e61fdd65c7343bbd69b817d9029d972156a482826be8889a921f4476c65a5c43bebb847970bed248414632ce744d1365cdc1eb5845820beec8fd54d471736c62738b859afe4fae687771b0b)
(k 8 12 0x10c439b3cebc01e18afc3353d06c039b02b971728c6a366e0667c713716d7c58619d88b313da34383d7b1c66e761451f6289cf7d6c681d0309cf45109caa8d03087e3551ea7e5dc8913fb602c0c30859e90c785e0040c865c0b418d888006cc0cd427551841c2acf93e8e56a9c69d9060087561f105f77362fb02d3e518612117da4c789b4683ec2b0ac043fa12449b33a8081cbc583ed6aac8f3e4f89fd3e9d45f63ecb8e625e367c8d77ad371664e110b3905))))))
(br 129
(br 143
(k 6 10 0x176b73e182025b41165866ec60df0c2c20e1882b7e211c4bd3808994f3e0622f95f09ef42c0c6891c2c618c8980fbb07194310b410d)
(k 8 12 0x20c279ac329c0c038181f923eec825e0071e5e7a1c9043920978fe0e1ab200f0fcac8be13c35b0b607e5fcbc070a30f7f3913176733e1a320ccf2bb590c45e2d44c3677861ca9c0c1797605fe627fbf9de689f8f39590db327c11f702066fea7803690064fd0f1761e6ff51908b2c300fb3903370657624ac813e08bccfd4f0c6cc310f03a700f2f6319492fe82026b9044f27c84837a0bc840273919698f1dde8d2aa7a2ca7c1387aeeb208cf9c877cf07036b))
(br 149
(br 163
(br 108
(k 6 8 0x87122925089e9ce4064c61c18bf8dc9c188620fb3749811fc1ca499811d3e84e6ec13fc9e7281489887807dd386e0d1d09)
(k 8 11 0x57c09c8fc57a4d38497f410422227042831cb28481bf3368421b09312d55e928e0696d650e286220a0adb4621088ab8a646a3ee84234947482360f902c1fd0c4dc728e8d862188e8781b3f0347424af1585f627f8ca421b682fb2187fe6c1dd1fe1e05a35648f17a18e9280bec6d07d8fc6ddc62508cd269e1c11ff4213976920a721b8626ff374276d064c53c053f0dd26041ff941f90feece4bb18f187831db248923305f6db6a1b09b3))
(br 175
(br 101
(k 6 12 0x1761e8100b6529c3c13e60ff97a0483e40f9f24c2dbfa04ce5361d0c41f4e0fb37f8329a985fc0b07f4c23a9e2d5427250b89f85d83ef8cb61d49)
(k 7 12 0xf11017de6d310397f650d8495e92065416915d423a0832165412847644240269e73420e8d8bbe532c7439911cda51f6488bb0c6368475ff64a50842223109462361e0f90314e43d3e848d2fc1630b89771a1e62409221e922347f390f2441b0fa706d4950c68e84c982516c3f8c0f3f03e6c235a4c42549a71640b07fc2549bb01fb0f290d24203fe352fd8229e69258d1d87))
(br 151
(k 8 13 0x112cc0f96503d5914e7e8d6692198c42bbb146660139fa1a33100fd02b5dfc5776720d1a331291d0f2442cbfdd82ca7fc4c1d0741ffa38d3182c8ec3acc17d86eb347ea1fd146bb0fe9ae73c3c1090e20a57234529b0d51a3b0e3f8634207fe1c4d87f4af290761fd14873820fb4f1940b46988a607c8c32c8998e7fe4683ece4840fe987820efb8d3d297305339055a93f5e93464a2484973c3092e160bf98caca1285b4360f941)
(br 157
(k 7 12 0x6346bb291d0cc8dbbcd0311fc924234c47f249a4f39b82983f41fb8d05948228d01524fe0407fc1fdc30fdac246b0e8a42b148761c0b0939a6e38d1ae65211a52b23b464a1464b7a731cf0c0663d2647d1de9cc0fe8eb08935784c352c886d7a26e56346342d68c3c7405732939)
(k 8 12 0x3e527ae3897fa4fe080b3041f7462fe4c0b3041f68da3e3d7027c22fd251c0bc15b0090fe81783cae78630c1ffa34682ca4470bed2618366e2017d9ca9d1acc5f26a2d8389bf68ca47f19316110c0fedd86eb2062cac68224d0c3b09208a611d0db48347d8174687256b06216491043bd0cdcdfe5601b71411be0849370162fb3b017dc79ce0a381d17ea3c4f894371e76a746248130638c3c3709319361bd)))))
(br 143
(k 7 11 0xc2788341f6043e6319f308c88661650a1f1291bb181a03efc40d6306be2c21420db0dee0bc406f98e40317e81a0ff1df7ac286a6822bb5c51a055c03167c51ca4310c55c319c8a347c9470e63421e4c46cdc61eb9860d3708e57f11e9487809acb0c34ef50e890c389085f615dc4fe63e282162d886c161185a217d87040c296086d415b007021b0646fd1361f1a7)
(br 131
(k 8 12 0x6227463190e6205fe7f91c70c2fb1b3705f605f67b4604cf5545ea182fb3d87571840dd641fe274317b1e1bb185f67a8e1b8ec13a3a18a10d85f66e7a39b08480e8ec2ca407ca184378a3b0a096610e0eb2390b40719acc08ee0b090302fb0b08e92879f30948160594966c2762f5645a14bb812aca38a67e6c0903fc2f91381217c8920ff4fd822169c4a6360f9007037287ecda01c0e041d098717e9225d24e41b09934305)
(br 147
(k 8 12 0x81050e832908c65333032a662261e0427218ed8621604a98785343148750417d8c41f9c8c54c431d83ab28219564321d0c4a42d3f68e11e72a7cf00a029b8ed4f9e3c4762f91e94f7ab2321e83da1310c48e0cc3cf5247411cc4c33f3b0140f1d3d29a3092090506c722726c191306b4346db3104d389205f6926614e47c5a12486c240de780d211d0ffa32621f263cb3c3f80d4c3fb373cec3c091bf43f96d64bc1d3d1f8289250937261b31a7b3)
(br 134
(k 5 7 0xb2b349ad81d0cacc0f935b03064198d0640c192f29)
(k 8 11 0x686113bf761268fd8d2f01c0d6417d806b201f92f5914826168e5f40dfc14d187f29018ccf81a4305e2ff1f77d64313d85aae531aa60becb23b03e412878ff9650355e33497f055290c5643c1786831a10c46d6476350402507dc6f88e8ca490e91a2cf848e723211c4c199f4687ac91a1fd81e1907fd199f17a8e26b22c8b20f0711e5fd0fea18180616e444917692736601f2aa0324c0317dad87ac86524882f2da2ed24ca32c08061f66865e28c3baa23cf67c8610db4320f2f2905))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed1 : ClosedState 0 238 (0x10020c000000000000000000000000000, 0x24c3010000000000000000000000000000) :=
(br 115
(br 125
branch4
(br 129
branch21
(br 149
branch40
branch76)))
(br 118
branch135
(br 136
branch190
branch237)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch286 : ClosedState 0 238 (0x428c000000000000000000000000000, 0x25c3010000000000000000000000000000) :=
(br 132
(br 118
(br 139
(k 6 9 0x19504296b26852958a45e82ee0348c40f68da5282b3511342902b99224d4b0a4028bfb225682148ef049683f44d134b44d050fd8d8a80a230293892837440ded410529965b363)
(br 144
(k 6 9 0x133d886130aded7c4d0f4ac1b85ab10cb917e84bb985090ea860250c2b720a94b988601f2207432b10e140c039bd6fa1bac5837cd97f6be962186fc98d07a6e2d151b9d)
(k 8 14 0x11a7310a6a362fc36564786e14640f50c7210c6232370aa62a238a61a468127e4e86a681b0643f62a430658cac3c189fa142f4071f0aa621c3fe2721424ec27012623600e56f69933ab01b360366cbc9b13cac1393fe7f909d3c130a8642a98d64d0129a26026cd0cedfc26cdc68722b42a6c23cdf67226c6cb41b09ccc7eac13b79ac3f0fc9d34ec1cc2a98aa58a52d0a434791954465b359244650d855c4152d0ccfe11b18662b56328330f1501e666563592b41)))
(br 93
(k 8 12 0xa5029f83f0ad28753f4b0fc8b60849151fd2c4f094303056b0c916829e88e1bc1f920a073a3f854b70ea4ae25b968647b0fec45bf8f4f6beb282258aadfb04e55156b0d4219f96886f50544c4b757191a50492dc9714331b866beee266300f5f3d1f8a838a5af8294b0312dec3a819fa18295805090a5034964803053f151d4050561fbc9150bea3296cc685f529580a7e86970a0333ad295875a329052d65eee3bb243a9f8553b290fd829412f5100a56259693212cdf3ea753f150052bc96367)
(br 138
(k 6 10 0x32bbc5b38660c69a030bf5b59423534ce7e15a340d0fb7754114419418b89b51b7a919c393880dfc369d81a0a40e6c688680cadfc4c4cbf832bed584d7f3b75364654d6d8d4b)
(br 143
(br 140
(k 4 5 0x632e5f8c5ec0503e1e360f8396d6541c9)
(br 84
(k 6 11 0x4f48891428152c9c13548146401c8a0841c9168fc5c0d835914b070732282da1980e36077df911921a662682aa244640a1e8cea42714a0685914b6f)
(k 8 12 0x2d2fc341fb70677f4a2585a37411962d9c232582819df8ca555f48a082e0f998331fd97c0f0cc36a56476878661fbe85dff2608f56f9f4a4584e1e87b78fa5f6d05770cc25babdc2e689a29a661947f619afaca08062585cfea40d0182bf8988203f247f525485da783a580e4901d3c2440c15dd05b4031242149c0e038d24e9ff3fc80e274f4b049d10d0b40d06ac3f06803a0b680e1fb03057f43)))
(br 148
(k 8 12 0x1d4ed2d52448290a018284bd14da16964412e45ac236e416142403e2c03fb71a9a82ea209674aa909a832220848aaa88ba5014ce20aa60e240501b5205830d92da510c16440c3b91843db4b2a496136342aa925ee9d8754b05b222b4a3e0150c4e5980a96d6112c556a182c285ace1f472760e4efb44b0f8c7a943bf4d096d0dc7143065174a6705ace0ebb6cea98389064765482a42428cd281885a919dc4672d07286104e4ec15674d0917)
(k 6 10 0x8f63d4867a9713da493a018ed0f9d0db70973a7b00b3a9bb700ad612f1c8e20c7b9207a582ce852dec89566c6492c54205a52c83058d85036f))))))
(br 136
(br 104
(br 147
(k 6 8 0x53d0a0f17cb90361e022eb60287cfc81134b632072749c1e5602e621ea102f22832281d8b8c83c0c1c1fa0e253a01ea6760226f848f1da6d4c9b3f031157)
(br 154
(k 6 8 0x34c7c7e08908280fbeb78d8aa04246eede1540ce10109e7446d45f86c8c08446d78483ab17)
(br 77
(k 7 12 0x803a982823b509107e88ca7ef562e5a5a9120a269b47cfc0fcd81f2d0d0033f0f0157041da888230104603562e5a0f9f87e0441e02a6418199b311f03f06112d57df004de086d4210504602de2ac045cb40081fe52f0da87c01038354a0ee266c14fc76b3807188fcd9421d88822cf0f01572f)
(k 7 10 0x2de08c0420c8414442e5a0f81dc4cd829f93206c242d07d92685a85c442420f356532de02b6002d616c2764214db7888119b19570021102321112d03ebe0f96ad89b893f05011975b14a1f903f32e7e0888c050ff88112116cbe2ebfd0443f25b6a01917005bc8cb47e08c7e5a0a2d4fc11da82383216f1fdf77))))
(br 99
(br 96
(k 6 10 0xda8302fa431928b961030240407d343cfa7f09e1ec6aab601c2ec20bb183507d55d46d0c806d191077f2b01c090641d851a3ff)
(br 92
(k 7 14 0x24492048adb453024cc6128d08ffc04cdb75211f14684ad0ee8ff0248b497f21057304d090b5ba2db4c2dded4034b60c0cd3ddc4fc50164057da5dc664fd0022fc12469776fc0c93f492a62d81a5e3f0664fd2460efc2c4c011342426c187ff1a49ab17)
(br 80
(k 7 10 0x4d5cc93b8023bf287ed722e0bd5c39abfb8144b959327b57e1e905c12899060ae6420986aae2d828017306626560fd11b562100542171311b5a0ae215f742b04c2fa57305e16d16adb1fc4cc2560044c019b570148321731f0340797df96a00ab82691004befc4f9dd0015b48899c8b91dd1a02a51fdb0045cefad873012f053f)
(k 6 10 0xe1fc515507b50912b16f64320e1343f20717e2113770f04fd1301ec23203d84a23684a422782e62e1581ee60bf25f1fc50268f958cbf83eee92155440b884da4a3900f25735361a1))))
(br 89
(br 96
(k 7 10 0x2b62e04d4c440880b98e61080ea622094045b01888118284b9a7b0825c90022226088c901175b0041280b983fb02e3fb39fa89a0e45c07256d3c20c956c0e2304a5e17d282ccf928fd63034250104a5a1d8465b3ade0622ecd3b20f2444051920a9a5682f02023ff8d)
(k 7 11 0x279dc20fd44d8c5c17319dcc41f9081f90b0ab872279dceccc6118c5ff18f96ac334bd3d06319f898b8880717029b0818b9886600e66c2060779ac2e6223218c5c1705c4d1aea0845c8c5711a570390fc8efba7e260218ce8b88c58ab1708441c69962f53d071b562e2236ddc185ceb473210523c9))
(br 79
(br 96
(k 7 12 0x1a23e0bfd6c8c335bd6cec041d9680c015b0505eb6334ec834b8d22db797918089864ad873a33b0116d35841309ace11813da564bf24056d8c4d5280607fed29a6488d3c64a1476df9a031a0476a4d079b53491968b81a56d6405bc1196b98632516dbc5b79110b)
(k 7 10 0x359442e0f82db5908299b980b3f04ccc7f00e266635b9813336f05230264a0f20a4234a0c6a050b60af26605862c23cb195c009a8012131978fc4c5c46cc1327e031a00a947e0094c790b5b077750142b7918c2168290b4a16d9c6ba5d10b6d6060ec06173a0fede513b0ef1fde58b732753f05b5969230111b5))
(br 74
(k 8 12 0x132d14e8d62b7309e0be7744c39e998c06a236605f74654c4d6a66003dd1109bddd302f99b59135308ab6c63616067d2fa1588411e936f28662f33a0c39c8923166bee45837ccd9a2c1b73cd1c4a62e76132236608c588d171031a34c3889bc6e6c0a757ca0f35f6d1333730dbaa3508a1cde27c68de4808ae378d8e61f6accc442def95c360086c441b0765e1db0a34454f7473299d40587961533311e910792751bc6c84198888d9b1b6d05)
(k 8 11 0x1421b4062c490611b35173ab9811b3016031611b16ea5a8ae1f900ea66605ce9661fc5808886d070b62d8982dfd1ade360061381c4dfcacc901c6dbc01006d4038c998891829c8ae8b5a8c23626c0fda44636d414e6d5ccb17b3234ea3b8eb6a729d5662e23162cd0e9e37bf866c1b7c68d8096a45ba8130c999060659ce8668302dbd3b3537cfc044407016229e01c44defe0e56d836f8d1b0581))))))
(br 138
(br 104
(br 147
(k 6 9 0x26530da26428d98f03531100307e806fea68a079fc01d2db4f14298c480fd1894d14310ef843b53037b2142dc2c49140782444b9049d88fb905033f)
(k 8 11 0xfc7b0029ff53392a8d95b00e97225503039d9070c809e76060fdf701c1a7b0023fb0dafa0fd3ff31105615804e53fe1ffa9220696012f6220487999ec83a58f61edb52f845fa58f803003ea037d11002234200dea220c8460c5cff144c6d1883b0133837bc1887d342a87ed9dec5303c0f550399a841931450520d03443c194b3fd540c644126e1360ca7d448922a6449dcd8110f01033f51))
(br 88
(br 144
(k 7 12 0x1ec51469f98c068980045fa6efae23f027e23f1ec0d136347fe280107f03664b7d0133fb30dac2964200626121ac0e06d440d992c4b215ae287e298961fd210258bf43faa66b8107625ce89602fa267d43f17c9089fb83f43c92fcc8d097e6a67993b16da59a2d8df40f2a63ff04dc4ec1cd4c7fe5242be18c7febf13a097d10b8821093f8f)
(k 7 10 0x258614b210425e004ec4dc466a59451a3392d84c433a6dfc011e89a341dbdb0a9812730062603c0d852c611852d4c0912dcd9c14424e49612fdc1fac522c09b52598809f83f0fc3cb307f86d203fc943f0f8b0fc3f09b50163))
(k 6 10 0x3711c51a3ff0e61f46c590213413f07d10afbf8bf1a003f5e93df08fd841fccdb4391f9089a58b50163)))
(br 131
(br 144
(br 148
(k 7 11 0x3b68de0ff4b08606259ccdc8b10d2e25d400e0c00de816b722096f2b43eda732302c4b418185e02730d307eb260c03f77c04e611cbfe0fe82381e4bf84908018861dc0826251ffe68fb51112c5508ee8de1cb695644393784bc56488954242d8078743037315)
(br 143
(k 6 7 0x2a2a88bbf132ec0fd83a18184600bf8114f00a1bd99e35fc6e4cf4d81912258fad8157313b728911430b)
(br 153
(k 6 8 0x1bc1dc4c901c4bf5012bee2228638b3811418d9120e4180903077f009030088a1bd811150460e06f4c2296061f02a9606c541c0923730b)
(k 8 12 0x6ce78a858c915450091b6d118331511826bcdcce867121622049d4463c49e0483a18a89b11336021b94be39f22556f02c1509896169e738769e3683aa8f65d84ddc11a585c580e510c903f0abe4243b2fd977164d936708d859368e18bc37e713dafa7a1888181d6440ef428bd82a167604f09431b11803bd01249034315730137e11e1b2fc80fd70afa1887921d8120106cbe96877e06086da36f6109ce39c1fadff1508df415b50b112d))))
(br 148
(k 8 12 0xeb6a124b009c580b9718da80c092c5a858b50b6709110066e1f19d1c00ecfc36a1f09a2e1f007376a5eee0c992220c8090111c506400e288bb872027d446841108c011177b51304da7fc3fe3902e32077a4d05dc50c2300177971111c63da81864889b808b85d48091fc802035284b26866466f84228332336261c4813a968320c8ffcaa9b2208855bb1ca68480667733702c0b0327a81bfc516a07fbb898034b751541977a91f15)
(k 7 11 0x2308f1424044c8613e51ed323da69e024442f8a072338b80eeb888ea6230b0132b5a8a8198ffc2d2c07fe16120560e169626c7fe02d791ffa983ff0b45151b1f04d019b1353a8e155a4ea04e6c10c3f2a69d47110304c97c70a7366381809113780936551f0b5b001230b026dfc674dde163e2a96c23270b61645190457fca7a045b5907132ba9)))
(br 135
(br 144
(br 118
(k 7 11 0x7526c563447b194c421b5dd1aeb163783c211b8e536ea03f5362a9601e1223c55bce48d0adbe6c0558d0fe9e10135a75710f86f0b024dc1bec6a6e03d64b6b41ab7be8ae483b5c90c243549fa35156f05415110f791b)
(br 143
(k 6 8 0x326fc6f458861e9626c5ff54b01ef5231bb880db9afe49e8de10c9cde1ebbff8c0f5bc8c078b46d362bb65c81b7343910b)
(k 8 12 0x1e5fc91724616450861e2f43c04bfb30f2865c804bca6324cc7ae4972430ec05c4857cf4b903459f108c2b1e5e16226481e46019f289eb2128621dc878663710e6ecc440a67a1f9e016761eb201fc927e92c542ae4c68761772de060150fc91b0770fc92302b362301e0685f502a7b92325362a8a0a91e4616de10fcc0f03428128065f9d3150432f2f9e82b0bea00da6423c8f3c610978a83f724c93688c9b1791e00ece6f8c56fc2ac3f68621bbfc17f82ff8f2f0b112d)))
(br 140
(k 6 8 0x37d43cf4118786e07fa9e80807888080887b3f6b98377122d6bea71972b225c6dc56a165600d0f15133382a1603c5c47163ff)
(k 8 12 0xb216de2585c225a106460f0b07a8a0d8542c476381b784b271143cac1790afc0ed1ff8ac9711c62f298b83c93f194c2162978a85888988e0cc7fe238cc271bd2c544c2c1ff92c731e47fea664b1c0409b982a0f2b10ce22ae08347fe163602c852d0421e85036fa91f038958c9152d0b6f025153386a2501c9730c91506c2a16df520984210f8c5e2a1301657aef204d4c621c92e26810240b79738d8a9b86880858ac0ab67c62a5b3603ce2311b04ede0f15c91199)))
(br 137
(br 148
(br 88
(k 6 10 0x1e4b16dda7f5d8160fd05acb97858f2cfa230cdcc3193866e2e18dadf82e470726e766703b7f2f0517e8483ad085c4c513245c59e583c54dc17e8281205634c40997b501)
(k 8 13 0x8211a291f6d4b7509cc9508ffc04e2404b56707c15b4b500b13774117230aa4b0ffc4c0b6131e1f5505192da04e5cc91f5587c8c94687feda0983e0aaa0fd00226c504b7f017511e268705bb1b4aa178080a8a0d12b410b919b11e1607a44040982a2831b509391502c8a0248d42288561db4c903cc43706ece2fd3243937bf09039c71301eee1dc3ce4dc045c871dc2a1ea155a9))
(br 144
(k 7 9 0x2a1f1662a19c546d14f11545fa08e242c02cbc24025a259e2f602c6d1ece015b1106d4304b1323890fbd972119222b121f0b2b09772054ec6ece1b46c3b7f2abd82a1e4546c1b33bf03a8db898dec04191921221b04262a368a3ff)
(k 8 12 0x3305667a210f2e0f11010b164490a95a2856184047fe19d6d145532856826701359078b80a382b652fc5cd3009142a844e40117dd7102d97848ffc0ffc245c8c2c11a5d1c17e8e12119c4045cb42c848234ff858040b455b0268a5752f608ab20ba90274b0b01555411b1244e2489232096e20bdd277f02a8205505921eab52563e01cbdb3827a18499c2f441cbd82c04106451b2f0b1ed9d5403d9f440222b6065098b91c46cc323ff63)))
(k 7 10 0xc2d6c01c5c2216451308a3601caea47c6f5480ada8588cc82285056198ac487c2c5b450512c3e259a94250f9d4825b244c3e2a2385c765b2ad48680a89808880ab6a082a62b68452c01fcdb4aa11a9053f)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch331 : ClosedState 0 238 (0x460c000000000000000000000000000, 0x25c3090000000000000000000000000000) :=
(br 132
(br 140
(br 139
(k 6 9 0x2e0145724017245526e603953266ac5c552965b3194663887a0a2a820298fc969039c9474d0d20f8f0d23)
(k 8 11 0x2989a2ba50658b2b08d4a22d0423092f017b2942fc4d941435528ca0a5607833652382ce916472e45f8fac9c7bc468058d67ea7916421181a82e48ab9af809e8d14da79bfa27d581e13530261e1f4a8391368a6d289d151561ccd97e41945ceb2828ca0aa080f50415962c931882527e9920a2b1a05e3fb2194a4d0f131a43d0f20bd91808684a8c9c8460d268322b4a11812e60a59447160223dbe498cead9419150585))
(br 91
(br 139
(k 7 11 0x668aa094bf6e676094aba2399da88a213392d2289da783a96b481a779a02054943682bcc15054953cec0682975053bcd0d43af99d8760e264345d5654df1659e01112b2cf2dcea020fd304c1593073cc10107db480bcaba928780a230a60a2a02e483d1d404d40a363a1cc39bae680175234b16e464786e0a2b920ea0fd470482d29730dc752d011b4d)
(br 149
(br 151
(k 7 12 0xf302e9e4a2549c3128f043dafc60943c0c0a4ec4e8ba324c119bfc6091a7de846965eb5dbe7e1efe12d3417ef9f8362c80a5e10d659fa9e22fd694f53f0521fb09a6abe44f33fc868b032dcf611a6c593947f69b67ea7882054dd28c1d137cbcfc2f07f47b594dbd05e9e13fc0ffaed3c9cb70d82fbaa589a68062facb0d3a19ffc7821e0bc244b160fb69)
(k 8 12 0x20b4db8fe94648a89a2d02849924b2083a4d09b72f4bd3ff80ef2b6a782dd13f0fc34bf91a5845b4b6a0bd978512f2f4bd5f4d06f4bc318607e84c9c530992ce827091d494bedc6f949122d2f3f3b30cc99d014a43ab982bc60aa980a93c4af8984e73094740ef352dbcbc1b8fda40fe8bc750cf401fb7787db811878ea3b6e5ad24582a3a6a1d55c0ebadb928476782b7fbdb10d4c5e3243c4f1d24c751b0bccf13148ab7fc07a0b243aafb5f0503))
(k 7 12 0xa4761484b1b43530d10c93086762975cd1bc292e4dc57241409ce87e0478dd1dece868139d1fa59d81b4a0757e6539bd8fc15349509931250349b4a1e03fee4a03c0cb49a2683c342686d283140a1c949a769605494148f968521a820a47bd2173922b7e06ca81a079ece81db91485a4b4303059b)))
(br 84
(br 96
(k 8 12 0xf0d338de0e9a83410c9fe01c8988cc28018510b4619c050a2fd350c80114b38551ab9826153477e94c03dbf20346134248c0083ec674d3b0d370df0a4d87a56853501c14f2cc614648500674347c090393a0704ed8fa245040fb6965a1e8525e216fd0c0d0021fb3d1b57252e20a40d0a012150d4c2586ef84f0310b5a65291ccf4411c80c34410d7242ce49042406ac03f6141a338f5bf20e451db0f24ffadc90870a122fd04307e8dfef137d8034f658aa09593fc9d9b80483f6749d3d0960fd032d05)
(br 94
(k 8 11 0x19606a1c880d9b950ca1f8f81f35cb07f898ce48cd88f7d9726c12410850d9b690958f9b350697d1bfc8c9c7ccc049181dd44acd904156568c434ac881edfafe5882732141acd97ee557f71e3a453c604a0b28281a03198550d028550d15414bf72a2a8fa4e212fcb805030faab059511f2a036440506caa9af81a4a9fcbafec8f12b0aa6620553b06afc78e95fd9d25ff0d3f50d37fd5813af9d80a1aa6749d25ff04c01b2aa7ea0a6ff376539)
(br 99
(k 6 13 0x7a0d0aa0ed7fac501ccd7c941a3e62807e87a35e98f332d07b7e561b889c501b1e665ace1920219bf1ac0d678f0344cfc67068bc00869d65e7fd195b44aaa82bc507b9004672f0905)
(k 8 14 0x1aad2012d31e04898680d8f1fa6843edf4cc0d4294ce49c1fb38ce33cffbdf19c2aa81d82c28eace0e04c0429c7c281d671351f8a133f00359ad3549e33acbb8c54905e7a7489fb0a4a09a1fb5ca14a40242a1d6d580203a1fb29672540343855f05c9730343bdf89a0d8f85217ac1e41795313bc3f913a86958f3985530e7aa1e8d5390d2e4430df7e6e21efc7c2bb8eed5070519))))
(br 77
(k 8 12 0x35936eb09af63f06c43412689b6e119f80849784deb079049b071ac210825e0a250101b016b4d093b1cc820166dd60e35a741b08d3f20287f4230b291bd27a1bacbc04240c268d8360a0c81a83ec6c140ce8836029bd60d8311b092a878299b092831f848d405043419869cd660145a6623410dc7e0126792e632d9865332ac1a46822a824275543403948b414ff226434048bfcb42d05f30340ec8cc9a8d87ec09398cb661983a9e390b3ca7904feed9fe423f375091b06c460d88cdf211c18232d1d412f67)
(br 70
(br 182
(k 7 12 0x5a08cb6dc07f88c0f1cc826a4d3ac6774208c5262099b288d1f77e006dc33b7e423bf3710a0108dbfa2f0c18b2b42dfa781dec750121a467e720f928f6388159bbebda08ce6639c98ce03fc7b1ffb83501ad8b7505)
(k 7 12 0x82338f105ec8c07c5ba81e8074f6fcafbd8dce44a19802478bbd84133005ed7d123ac838a119c9bdf8bd19c78dc752d0507e005a434240684c98460f2ea0b26257302985eb1918a393a8940439128290a0082f5c5809491ec0aca0340aca660bfc3210e44348d04bc0fc34dc75868057c4a08c06fc007ffbc5ba9b841335f0513))
(br 63
(br 175
(k 8 11 0x8b1bc6cce1930ae68b0ca938b011259c944aace141b4d24ce6358db383a7303adb161b1d45d83ecbb5937b49180848008484d09c923214230159c58856519eb07b6524fb8ca3a0dfca794901d94cc4d825944dc4838d91600834248d0403fc73761a4842445ce8390501edfddb40681a0947ddb8190d2578ce4068c9224e0ff310da1204b78d8671a9c6aaca490389559a081c6923093309c27352a81c3fc92bba0736c134fff6e31dd2309754b)
(k 8 12 0x229004019d1cd1607293b1ac059b0460fe84a2c040c8b01207f18120f5f48a59981e5f48ba8010049f27248a0d2f56531340f3480b8c1d405c6420799af94c3a80c8a5918684fb0d60e35849d8e603d221fd4e848561daacb42b050c8380507cd882052b027220be780c58188207e1fd6080806299d8b006f603c0e74240106674d434950183224c59164a0640e0406a1fd57cc789c76120a48864050c87e407eeac3be5292744fb0640cd409954b8543))
(br 56
(k 7 14 0x6473651546b01d950404a5e1202e6660148105ce46b0b4bc94062dd4eb0bb59349d62c0fecb2d27509012322c9a26c288b270357513c5c0809efdb4eb161b00ce56b730748c2404270d8758b006360f020760ee61ac59280081c58c9333ab98853500f220636120a00305071b5981a33d6329244585e760212158ec5a169984f051b074143)
(k 7 12 0x920f4389c4dac8e6d600293de06525ec0c018c90434d424828238714a552e141b0ad0bc600c143682959ac05eb7b0360b9200e6d0a6b3b070250507a481380df896f615a7dab1bb7d9415b40b9020ff130adec81139c918f2171b8b12246083b6464b0bb68633209641656d0501a4d165060a5e9d42998694d4e904d62743c0591031b09))))))))
(br 136
(br 96
(br 91
(k 7 10 0x28e803f40705344d3384d1703f2a26f018119cde0de779a8b010bd34241d005450418a6d3406988daea3a1b4146ade9603fba1547f90d02c1cd8a632c4432762782ce8ea310ea6fb050639618d6b4831cb1101183920bb87a462234d0f)
(br 147
(k 7 10 0x4401f293c1c298882ca2a9839c82872c0889cc0ece0560a1907410eae60ee14018e9ab7855b682b6d1f051b4441d2c28807595b428795f2c9d888346997a450a0f94d6c0393d6451752e5e4ec14232945fa52c485b2f014d09)
(k 7 10 0x1bc146f0441d2c3583a08116716d360e19fa5543c0d2c8024d052449ab319c3d6c0d046be033a1205fdc0045e0c3e1e4e4011753dd1d4410921134a641051eec18480918989b0081862269a8680a9d0340382ce0b612760081882049a879d1879886ef81a829080e46262999c0c7cc0ff8c4459c3c33aa81d04010b2023e104049716b3ad83696b39344f0105092f51)))
(br 72
(br 94
(k 7 11 0xf6050340d9b01c1246036e5320b2124203be968bfc7c1f0a334808481c8c01e6c03ee0386901268491e289839f2e680d1d898e942824d86773138e81283c2558817b07e85f5702f0b68e144ab9880d892241f940bd80e09132337c1289a953756138821248847eaf92838bfc718ac016927231f61)
(k 7 12 0x4279039c2014024a3e00424011323c919c2684b98c61e07ddd243119d8c33f0ab8c626708675130b682888ab18c9472ce0fa1b303e0e1b40d3db1d580d6313171b43b8dac20bc200f9b2f7f00a07eeafbb8004bd9ebe4a5282b08fa484a0425e1207510e44ac20aa1a722563a10d5510d0041d0d092341))
(br 92
(k 7 12 0x8b010905eee0902d2f09db22c12a682059c5090044dfc2704b0a5841082d24fd1071419ddbf03c324101244a4a090a98110f0c91600634121a1941ab1700f638b1447905d8e2c0d0941a103f0344ddc0f8d0103a2b1571202d2824084e7218802624741f018d691849f6c429d4241d5fc044c2993b090a5842411957)
(br 80
(k 7 9 0x1561e2504e2c66c6a2c1fb15843f0950dcd9b8d4ba119c8d8b00d013f11242137f0fd8a04c85fd8426e24c400869fc6a5ab85f1fd683fdb1b6b6540f01c95cc07f5bbeee0783fdb018d8b0748fd7bb6c7f6d01ff289b08169f9797209137f214b05)
(br 88
(k 8 12 0x1be7d0e5bee92fca984eaf9374c3d0492dc41c97e437fdf41c9d874bf3be19d443392ced857d4c4b298124bd32d21063c247825c09c9da98129b41dc46133b5d1e59b2c3caf928967276a6fa13302265852cf2259c9d8134b9b21570612fb314c3c374958c890bc7a1ea60204ae202078429dd980a9ab804f7494041baa6c200b1d9b38fe073e17fe97ffa4cd46916c97fdd144c6721f562e0f2e646ca9169501250483687242769b614ba1)
(k 6 9 0x96840f02591146559c1f4366468c83a13b149b7f6101a426f03a42120489d8403a1f90ddb8d5726d8a254fc959b8da14b))))))
(br 138
(br 108
(k 8 11 0x7a288460888d35371a7607eea118d2347988c5c0814a7889cc053e6229f164a1b81a7e1c60c530f978fc8c240443a362c038857d0ee646852409de69e43087e5020eca269fc291e439277d5f108130e215941e57cf674011c51f3b162147a536702220a004243584b9811095cc47beee1cc1366c207811550443e56359c45828520308c341a86efa881e770b2be14e89441100e9ecaee320342407f6d7c1f3de8bf9b67b0fbb9197803f28a3b1e838c811072343eb)
(br 92
(k 6 10 0x1ec22c33d6f6dfddb04d4c7b0cc5901fa7b89c51309d0c1383fe352c1d60c21094b33807d8e42962602062914b19533f0220200802d2194163)
(k 8 14 0x99010c80e1fc68816d23cfc1ff09eefec5214b1ee409fd68031b16ea12d9433d992d6432a59084a0426717d71db2a3dc421004cfee22ce43918774e1e9173acce42caa60d50cc2758c93608437352cc40a6cdf4f62062c87b337204da1480fd32cc90f08770fe84c673b03916f2217120481391163c102535637f71fcf78136b284ae98f0e5d259966cadabefa067df651e57cec33f9916ca1bcca96be5242a60a013b313e2c3439fa8a4f40406c782f8517cf47214cf604a43307056311)))
(br 129
(br 144
(br 96
(k 8 11 0x751d4790903c98245052c6a12122060f9bffc429790710e6a0e904521b60522060e1780c253d0c089964c3c6ad947c6533809430300ca53c2d4e9c41e4ece479659328c6f3b1f7d0b04f3510c67ea783818b20115fd908be4d434550489e7907087c200c24b4d4bc1fe554e1111d401807c25a1fb059085a3a97b6b3a88ce47e804e2bcea80d51013541bde40e8a23961e4243c84a3f409d50083d9d04b7ed9aa550868a0e3c90c26b43cb786f791a50425940ece4551d6f155040e084036941094b15)
(br 84
(k 7 12 0xea3f4d40e6f17ada01dc83a1238865e11c4ff65ff0aa37d4c713fda7ef5df400ebd680483f40c8a01a98456d5c98e12e21e8bc7d7c842a81ee4678025efa17908489a0801ea8364465b3c7424712771cca05ffc571091410eafe47d7c8491007221fd0e4048183f486bf0201c0e9386f28c51106dc86f41042c5031d09131220e01a6a09031d874b)
(k 7 11 0x217f0e26d778b2048e22d954c3292db4cc42a2821cd4ce3a076614c58721c57ca40b1d4b21110260344dfc092119e0444128feeec507274076511190022fa28293c8991e290b9d110795f77498b93)))
(br 108
(k 8 12 0x1a1501d0c22d3b2e7602f90bfce42a539d0d130a23609c5853cb4490c430646f1b1318eb24353392cc321ddae2de4ec0f38a86511b0866a2195877e304436098a9ae18c83a2807439902eca22a141b8a6059c4427078799d2288c58521493e1442c78dcd516053a3124505302560e3215917866f03d9c3ccccb41c004368c5c039989d113901d94311ced82f91368c5e3ca3114a2de760f29e221683948d8d5110022e8520cae2c670919c0b605ec83712b07230b)
(k 8 12 0x2288c2338853454f430258e178e1030862276da8aa203bdd17711154c1ad34240e46160ccac0c95c2809c5cea151c3d01fa0c85c2e398a0bd4d7ea206a140e8695858763d21febf05c2e38070240e9e863050d8a7d0b01c433b00e860b2981859530d5107a6a3b209966d9a838420d4af6f2455146c7c8501766ce50a282118b38a6262fc7c3da7a9a18423114c4c31ab022ce4fe10b1b99)))
(br 131
(k 8 12 0x48213e44661c701202348650514031143284eeb888ea604918582b330c88445a0a384b0302a96073d45e38820ec542661c703d7905af2a62a048320e8b41451368f92aa2c2088c7642e203e080ef6c541c642c6c7c10e2c6109011cd9c00c4b899d808499c230c8ae382a1262c12020d94d9d164c26b387509a3908322e20d088b3938823752d0240411bbb3c98a5e10b47c528f809a5137121e979b87eff14720c92da5e10e64b2d0e6ce9a6eea0bdcce24d0d439071913153f)
(br 135
(br 144
(br 96
(k 8 12 0xeb1628b78df1b0203a853514555bce40e95516ca0eba85511234aa76de96459264f19dfca2aa2b49e4d9b1d726343c7a8860fd6d0ce2202706673b593913c72a19a99de421b56b4ea1f0e2ea43921210a5f9530e13fd97fcd37d0b1b473853703c3d6f5500f4f26cdc68d21a99de42421c79463b309b8095903d3cb421c78e38e06b7af21ab785835790d5bcdf6c0f0cef2121ab7bee48e609122559b154e4851d6f4b15)
(br 108
(k 6 9 0xa4cd2043e6c46a04546a9e8d4446433af8c22619d24ea4a99c951c67290124203b67250488a3bcb985da78d49439a18e6ee8d7511a1e79498b)
(k 7 11 0x7f4b004bfa341fa96da258977e03f4843311c87a7848d36b6c1ac592c85c423895031e08fef1ea61e82d8c660c865530be2ff994f4328e9ac0c581bd4d8421a98ea26ca075c7157d2c844431c752c09ce4851d4b06a321c90a3a96af98112c3d2fc8975646f2824c9064965f92107a07794d464cb11fe10f8c1fb8a654b7d130769e2a9346f0fc912b1a01844553b6f4b9b15)))
(br 140
(k 7 11 0x1883fc233901b26224a8178d191504426e351622648240f8b132f04cbe7100f73130a51c44f40472f261182397299ff6ac448b25415c908d27160fb2689868085ff192222e0c4442b561371e2a331f11e2b2332407f98884451c11df8520bf152f7e4b85c8e4bf0bbf4443d08c3421886eff1788e993617ef07bb69126cbef63e4c2c088781ee608811178d950449747c967)
(br 108
(k 8 13 0x4fbd4b8430acba997a29cb8080fe5d76c2a30a9b391e154037f1321802fba220fd531344e34ec089d8133b3d428089507c680203c4634c2a6ce8e0f819e69e6fc2a639c8980c9c9d8722aa6234a4295367451ae8ff0d1db113ae2e2ff2251e3c815591cc523cc577ef191e5e3117110caf22308be55c87822122e3611f6c118fe4e47d11e2ff1723888609c8fe48e01e63b6338b8bfc6d4c9b0621e091b1f22c7300235118b25064c58d15004241bc6d540b8d906461241c68bb398b0f130b)
(k 6 10 0x9685238158f08e422604813274b330b034324b0c49605af28a2aa63783c12c70122c708a809232390b883a2a8846a2a648bfe1f820e8df59010d06e077aa3bb60f31190b1b))))
(br 144
(br 139
(k 7 11 0xb30da528a8d82585e36765a0a90a366e0a8e59f4a2fd0914a0a858d81b03e3e94258aa4cdcbf206c6d0aa59b8bf594077e28f11b30158fc111a522d3b1b450ec2fce08779310adff1504b268e0559427e5e64e944683c13c29312d5665151b8f1bf262d02a0ab8b2a4e94149a4ca2a0ac99baf81fb0473b9355968148aa4c6cdc71076f3274a2fd73)
(k 7 11 0x21aec370e66b92b21fb0832d9896e6520bf20161093b05f1e4983bdcb282456fc1b5f92649dfb29cc93324be5e02f61cc5473753f0ec24cbf276831f948365501e360fb055ccbd16343deccbc8f1d473d3b907e5e6a4fb0ca1b1c69e2f2588d9864218ab9948351fc245fa2f9562fd736185))
(br 140
(k 7 9 0x4c34ab85150228e10a2e23661204634398ad580923084451c0d1941f1b2616324241304e94350a0246811a508f05cc73088731136c8d1f2419d095611f4a971d471115639c7d28398feda4550fc193b367)
(k 8 11 0x5288f2f0b0903c2f09258238dcbc2497bae20b207e848092db4186948e468c23b835f91a5e161246011150785c682a02cbc3c3447036528a04ae6220094b020f1b0b670150785c6819152348d0171a2f98311a165e1e1a2615483116fc452f8d0f7b93047edb3a388d0c936960c9c9364da5ba9b804c4804093b4b1315234398a858c739c680802b302ac58f02baa77757367933f)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch376 : ClosedState 0 238 (0x420c400000000000000000000000000, 0x25c3490000000000000000000000000000) :=
(br 136
(br 96
(br 113
(br 119
(k 7 12 0x3301a2f8d010e129888340c02c206b44039990a0d918900e039a95891710d246140c8d1d62c0704169187111c185a0d3389025dd710cd4c831064183c4999190e420600e1c896f010505a1ff0b46ade3ac5ce91a0a3914b1ac584d358d752891a608bcd61c25468536d356f06606354298475187c635330d071f)
(k 8 12 0xa6277858c23f61cde3e2791643a79aa4d06a2e2cc3a7996d9738d250100389072780efe510f2de722895e2174cea11dd8d2505051257306a513ad18ea4b1a3083b38de37978de250b0943f902221b712667f356d07035e56d6f61034e1f74947c6f20dd5b6352c40838ce3381f958c12b38cec612b0a78172a868c20e8b1cd9dfc6119c3f2735103eea0c3135a37d828839b00b48aa220087f209bdd7f1f4f258d0f))
(br 143
(k 7 10 0xf85b0783b0839b69042305130de071f0b7f005aa9e81cfe1e3781d04cec62462cea20d22ea66a44cc1c48c588b35076d03c440781f74da4eb18b90a35214661aa141f0391076fb1)
(br 153
(k 8 13 0x67883b26b1bc822689b5241ab012de953b1341416a6b3978110701c4c104849eaa1a5b4952113f4414aa78481c4cf088d9cbd440bb381c4ab580fe9edaad5422174f07cd3db0bbf8465334c7df42c07b9811670388426bd9568fd09b6f080a03b786d25170dd17f80133f5ab10bba1fd8067674887d57c454c09029342f84815bc7d84037e6b54df2094453d6404240b12a9e8b010f1bd04533842c0e445ec0273c093911535f6763)
(br 158
(k 8 10 0x1087c0f9d097f0963417a691a0211a5e0ac167510cc3eab54fa4250cc4ab23af48f88d0510a12660380b1b5a461d6a4961fd2cd442a7edb2e5256d6f0949602de405511c65f2525b6e9883ab710140faa2420a5f9085b1a53a45121055f0a2fae7024fada7b84283f6377496ad4c44094b17d0999982096356357ba37441006c5ffb57d2a613da458ee8fb526a06beedde5256d17)
(br 163
(k 7 11 0x78550f7f0d544d900c680f090024b1a51711441e6c817288083ef94d9144045fa03955af040f0aa1efe8d01226a20a16554016096218203637b22553515706f71331b5e72b692807b12c439569a44a8fdd301e44c2c698485b18301e46260ade12c1cb1255459c6120ccf1a1b5c41fda9d8c291a04a8aa8a24c8aa43c212c3402e200414c201d84ec959b530f11)
(k 7 10 0x1f42c4a8bf6760f26b086725134243d3387b18184df25e12134d41bfcdf2c70967510da1207d34aa8b258d01ec2319b4043d528632501710da9630916024b820a25ff2947abe420a0e5448d250e43c1e828a21a048090f0d03cf54c84588691acd01f604b99d80b680fa501a1f624ab343d0f01631113))))))
(br 132
(k 8 12 0x90106a024d678d0349a8202612e633c685e0689a0a48008ec688d01208f80f73cad048d1ef565f730113250fc2b1303fdfdb0857ddc37819b6c73f8d4b00a266f0fe269612c0a4cbf978014bc2495442fb04041e95812020a26e66619dcc03096ee7fbe1f8008ba882693c5cfdddccbea437f6fbca9890fe265607e5e198982b79526fbb944004660a1226e623404ce1130607dc693a2b13051d23)
(br 144
(br 72
(br 92
(k 7 12 0x1ed88e9cc12c240e3a3cc1dbc37be8962f84f9a3f44c0a6ce07b101c4c747984b98094083b79681593601c3d593603c3c4d8984741a48425cc074b7ea12df0604f216e89e3d33b484f381794c04a3f4cfb29898be447e85fe02ffb147ea9bdaff99121844c04a89ef63a75706299a62600bd84d09098269784a883cafbd90a9d01e9d89682c011e54c03d3ab7d11)
(k 6 9 0x3a9841cd838fb78158751fa3e024ea0995aa809131d08fd5f3e8890a580fb3e4090563ecf903a50163f0e08909c5096231fc212c4404b089a98ee2ffdb61651d32173))
(br 88
(k 8 14 0xde0f39a543e8bf25e8f2d3545f92a4965ff893f08a16035ff6d58902cd32d017c899f807c20344f4e2429a28e601a9effb1ccff37ad504c1600c25852e24ff65ff0c5017100c26a60060c1fa9a940f42896120601d094b0d132ffc48c117ac4265ff2d2fc8ea0a3a65b521fc241646fa0072c670f05a009d544bc8900d4d8427b1a909e5e6a9e9185a06801cbc513007c7f08d20f5309614b5f21)
(k 8 13 0xe905603d30d32f692d21730aa1e1543c1fe920272261faee7e0ff0ac07bb82c096173214b05e0e88d0fea6dbe24fc234b47c0fe069621e0c7ba597fcff66581f9770bff06dd136fe8747e97e446b7d6c49f83fc3cef5162e43f2f7f4b5512c7485d4afd805fd47e4bf30e6fb89830871d3993d77127e04a0c13b78774ce401d882d831f9627a070fc2f03c0f37dd896c6b78010043f71a01d7d84439680cab0fe24053b623a30b9d68448584e2c8b22eeca22707d2db10fc2c9d13091d0a3520f069d57f09732123)))
(br 156
(k 8 14 0x7ae602c2fcb0b9a581e1fc588915876c40e9d92362fe96ea4580684ed92c56da6a97716288343d631764fb2cbf848e826bb98cfe12e64615467a266db4ac1039a0e4ade00d071d37d8828c1f90db11d092300e03bf8ee09f4c2c1a8389ec554ac02d17f8f36d5f210344c241a93df41c0903a161ec42244c1d84752c26918da82145043d288089a164a2681c12b09389177874b7333)
(br 168
(k 7 13 0x41109c8940054a8fd630a7960f12b98886f41197569601eaf8492b985ff02714ea00901362be8fd11cb5302404a3f72c15bfbae9a59082d0911f6049bccd07254118b5603affc0229e0fdab830440d0df623561bed7f2c06e38c20480803c2184240ea6bfe696da10e961a01683893fc8569e0893c17ec483ab2b894b070c2220272d97b088ac8025a2889ed21d0d092333)
(k 6 9 0x39c7e472110b68266468038d7516d635212801f092c680eaff5cccd4f744efbb8470818792a87b98882505b2561537333e9375c2007e16173a90e117d4d7fa5173336d))))))
(br 132
(br 148
(br 104
(k 7 10 0x1543c2689c3c351dc9c9ae62e155fc04bfb682737026e66f6fbe86d073789f6ddd2c138ee0ade216b5cc0d268a24eda460bb27096d025bc01068149a820c1551fdd01aab221e1540c2a9ae08857d18efaee1ed69398e42b4a68ad37057315)
(k 8 12 0x268490634df6026849bee35ef6c1041ff7e925d977b63783fd2c5fbb81e863ba598811a12dbb62343c1fe112f6cf8a4f91354a08d37dbd878c5db090101d8d4d67bf0da0ff4b012860bc5f9bf1fdf41ff4d33fd89f37f5a6e03a6f07ded84683ec3d035a025cc431d218905233051206a02e60fada6a4d417101b2a19f05cc6700e97163c270682b034dd2846b686846b68683fc179ab0446b686e280898022345caa1b3200f95721cc9f25e0093f30a10a014f4310da4469bcd81203a47aa014fc818eedbbb890515))
(br 151
(k 7 13 0x1e1b8b02b22b901f9504910410133c8c58828bbb138d1670294f2fe89f23d6a9076d04b330cea58a260bfa13356054b20a79643f60cc5282123d60fb19523e296262a635505f39388987112c1f69e20a6924495489282677e4c8cc6791d11d7164112442a90f0337cc606693d6a9131f7f)
(br 139
(k 7 10 0xc60a0ed47cfd40782f888b2f491324ca3f7bc476d2c8027b2a51f044183f4488a9443f679a2d0a5e0a06368e41b52f05ec134e6fc2599028a8e66d0e66ab21ee17040ac6561241200a6455cc158d06c01ef0adb41262d1a522346d1d649401238a2008670a1218e14942ae6215edde2951f4e35344491834e15cc3f62a0481fe6dc1c6823ed63051d)
(k 7 10 0x15f1b2366cd4b8928860540644128aca8288d010541b8d25024897707f22a41c682b78c10d9288d4d0060db8929129a2b4a235346c91a4f77e8d928085f9015033d0381ffa644aae0c14743df5879a9430461beb631524e54b992c251b152b))))
(br 129
(br 88
(k 8 13 0x511ce6216096db8a5145016ce3390a4ff0ac16674719c05b3adf08020712a0f393d131b6302d5f09805efe13a68a863e8590854d5354034299c470967d23e981858490885ab001caefc5fe1ac4d3a1081e9be85999184210aa8aa1d8b53c9416c2bc86602afa8af20e3183e909ce2a5a1a6556de424cd13c6619838cf2a1fb01a2612a2024510fc81a546379b346309670f1b0503fe27f8aa6293fc3f66d1147382f95338a28990a014e8ba388700a742d3344c037104d4d14840980193ff943f685451505a9)
(br 113
(k 7 10 0x4c870efd37f848350d33c88351333ba8a801828480a0e00c04e24a4910307050d0470b05672302a3187fd9c054b21b46035508aaa1147c1a898286c381f0d08ada228f98cd400c5f21a9d88c342881a28c60b6705071b)
(k 8 13 0x2c50a098957d4384d2c5415631720a8521c0a8f8782a828b5212a0a638503c0626a082a63954501fb9413584a098b416542c6c36968532d026532dc7a904a36c62e08f156203407857f01d0a15001e0a1514162aaa363e0684547b101c03956c61401faaa6d15061e999a5d8a28f81b6d01f5587c8dfa06054152fc7d5403a0b6a28689d48462f8468e118544c34ce0a8e21f1a63e2a1aaa0a06c2a8da2c58251b85037820567632b)))
(br 131
(br 148
(k 7 10 0x18a52ba969369a0aa2ee636a588821152a42d955cc54444c0094da91117154e21a5d40dfeda96225a02d9d3454dc269180588c842404c2716a4451c4b15404a0b7ba83a84aa812de2aa082d8189b98a82181a2dcc8c102b1b903551cd9c2384855513fb98aa05a24752f094b21124961cc8109c5a9151105)
(br 144
(k 8 11 0x108d8542a9782a02456a4ec441502a8a849793676225a0546c095481fb048ab9807ec1c6990854250caa220602a960a95aa836048a88dbc2104c5a3610c9e07092304c130706bcab9154240c55cc0d5524b3b5509f7a4b12c0c30a680c5a2a8ec4cbc2465f4846661c3ce4bc5128a83888582a02c6c0874c2c8ca502d34b62ae600cec3996a68230892117fcff647e10b5b1167)
(k 7 10 0x35884311158a6612d09a282e19c5c088beea988c4d39c44c42c15812b98de36da0e212e62988908557303f66d0abce12222a268a1cc622e2380c3723ada9822230557325024b65511150d473551cc45110921130ba9)))
(br 135
(br 144
(br 88
(k 8 12 0x7874250a3983d9c318d8e9318d89601fca1d130d3390b7ed7c031562b3d0123a06eff2543a1a0eb381a6f51b626f03136671e8a88cb6178c03e342f9181fb0a3e90c2cb437ac7c45c8a88e3c13ca8b22aca87868985509378aa670f032f00c00612dff43130121e5a03c0c07a584d097321e10861303c0c85c40f137a64df082ffc086cbf247b4df4b40f03c0f57f9f4432fc87ec6f09131545)
(k 7 11 0x1ec68a81a9d8f4542c1512c8e14079c43e362a83c541f096aa0f1501e964616418e3730a061ea2cacdb2f82f150862fc8aa289867234711a856f08a2602c9e42232d09154031bff4c451304a5f91b88f453a616b4b4546dcc026be4296204048689a6d2c54751548a2a869e6ce1e01a15bc6c090246f17cc29164587f59090d024df0a96078162d0967231d))
(br 140
(k 5 9 0x468489c1e0fb06c7404430680f1b8b03716561600f1b970010b11371d67)
(br 152
(k 7 12 0xde1e0f83517157302bb18504c2c098e10359388583ace6a0580b71731630a564a1543c340b339c400c28f97e05cd47d1f1bf48a968d82e01e5e16367bb84ab2afddc3d22f8f26fe91b710172fd88d98802c8adff2ff8352f338bf081ea285ff0b86f3c9cb15f4bc2c4c0312e020b850741d3fe8b59c0f0d370125e179e81e1a0eb38172b102bfd2d85ab1511)
(k 7 11 0x378d491046c20a8b4e2025e120e62a01fada398a9a9e87108908222a128a047d9272ec121e221a0311d1983fc3999898580f6f0d4099985424048985a15cea4b10b4058e0d074de398aa3a1e04d6d090244d35157306a2adf528a1bc0618856f47456094740343c356f1d07fe98310557fe3a2bef0550f1d0548ee61aa8fd256f130b1b1f))))
(br 137
(br 148
(k 8 14 0x43e0c682e16ce2dd8a6c19efd5246197ba65849cc440900986e69b0122363522e022e70e155d55211d1024677330c043450e6f928b383f5a42361c2485449d406c40680cd8a9b8b11365ff055f137770da02faea42d48a8f80b1108d23ed9c46b3eddf811210b230e75a20424e62f528e11a1f10aaba83ac68ce123a19da5cc8c1d4088d1d235ce1d362a23514e60fb0e9bc5150ce12229121296288ffe6973211105)
(br 144
(k 8 14 0xbc5ae60e86f92f090223a2d8d015550e9d8152d8d4508d2f258a802462aef4152f0552dcc1b118a51129f731b7a3081cd2e9c6a58ec2804842048aa281991c49c28be206c247d4517e96815454381617ebc4256c4405634164698e169f902a0f0543fec14fc93fd7a3d9df68be7ac7ad83603f48405e3918d26391a37562a5ae6214544705fb4a4605424ca458d0258f11118a58515731d67)
(k 8 10 0x188310b370da1196d68da3117470566e688238d670ce5aa985470442da88b612da2d98a283517118b62b310b1b03b0a11ba67b1d0b02caa85a14ace75211ba61623474348d158258d1d851b1f2340b0b2166f90549fece05841470f868048d8884fc85b9b3ad812428a833a1494dc676e8ceda2b1a58815376708ece33f2ac91808a159dcc33ac82f59bd19cb11fd38d1b1d63)))
(k 7 10 0x16b61100b9983858228a260aea42fca97d17e4b5141a363e178778a88858222d85000c68e8d84a8ad58665c8a898886cc83a81f080320a34d4dd52002ea990f89607406344c540fa90d2a4115bfe5ff0b92a262a47113f)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch411 : ClosedState 0 238 (0x420c000000000000000000000000000, 0x25c3490400000000000000000000000000) :=
(br 136
(br 88
(br 138
(br 119
(br 97
(k 6 8 0x348e3c853f0062d8506a281f93f61fd1fc1d9dcc3b0b88c01f8ccce84e299d44a2e14c1ff42e588503753f077dd172301)
(k 8 12 0x19c1c09df4fe340d4d80d99448c20d4f01c3cec01d4c7f60fc142050f0647565389851901cce0d19c170721c4e81a88128bb3b98737d0fc5c1d3cec9d178c20e228693801e647e06ce9b158121aaa112463f0320d42f605c8cb49d03f23fb44a9c2d48a6085c40790a99d90e09be803f711277c6427e1690aa73614ccc398bfca6099fbe83803bb825fd761c93803dfc240c852d09c34846e812d22fdc28d1074f02bdd34be938670d0f33234b))
(br 147
(br 164
(k 7 12 0x178796407b3a145b0652b0a0e3fb0b334a540e14cf2561407af81adc79da892cd7207f65614fc3d05e5c81b3c1c3c2fa592acf0b363843c4d8782632bfd37c157a44ac80a02bc97a1e598f0592103d2d122ff7bc3fa0fd0260f86079b559b3f7833d9aa48401b5f30397f2102321897d4b5f3b)
(k 7 11 0x26c5492e24ecb93d9880f2d838031e87cd8be316a45c999b36952174df4876c49e80c5999213be1003b98f0027a07818980cc28961e0603c4b9b07e9ec48e6030c40cc147f63b87f8967f0783f625ec8c89049ccce01327c81dc82f0389053f))
(br 91
(k 6 9 0x7f6a728d9031fdac08943f0652afa40da828512762c04429283f533995670959b5309b7f953f0053a191707f22ec2fd21c91a780a533fb50f)
(br 168
(k 7 9 0x118689b2d3b29a593a00decac2b12bb22bc53d0ac3414cf0fc3f7707e733b353d0941e1182f27cbd4fd2c343b03476cd03fe53d27c50340612cb40676fe12046965a1faed866b3d0463f0fe818bb037f8b01)
(br 175
(k 8 12 0x78c81d4fc04240114d9c010fc87200a9908a62e1f6a0027e539b033366604beea61393c338923344fdf429876850fe85344fbe89f80f2ff9f48c2a87cd90a5800e8da8033f29cd8418bfc8c893f3454df4894c883232d0054c8444f7bd40708c3e0c5ea42507205b50f027c80a3c26c04ffb127e1a5ba07e91998f1064df124600a3c3d893f7d04f9010fe3c009fb88061d9ec486f07919690a5bb80fe559c5f00744243d9c81468b380536a61f6a264013f033d8170ce2ff83232d1dace9b0d1679d0153a951)
(k 7 10 0x1363762c07fbb77161e250101e3903448b59c3d16829c2095cf675b095cf67015301bea0059f3cb42c92b9e3f67024b66cb3cec040c0c6659c54af80e6723095c4b4a6338d6d968a789d03b3aa80e1e061fb51))))))
(br 144
(br 102
(k 7 10 0x611b056018374b886ff17e5ba6ee583a7f7a99a98614087f536007d40183132311a3ba94bcfc04a343f607a94bc1065e120226465a07502132316f7426c2672a604ce4fe541ca980d4f2307a85179c91a518303d02ee7e03be0e4fc158ee16c1e99191e07f74cfc0c239d0b)
(br 60
(br 186
(k 8 11 0x13a0629963121a5dc58c30a0e5543b118482dc7818465a2c43412269e5e069122985f20220475840c4d818123913a526ca61fddf4cb4d41cea471df1161e11b4ce44ddc2315a3c4919fe6493b257d54d847922c8c959b066321b1db13d2c42f92cf9c9b493841d7116c2d80ced841db153f301ce999d983ae6eece2d87d092d0071e89168fbbeee005124629a266c6d3e823d337fbb85ff007c29b118be41dcbc51334c5b3e813d3393b113a61ef083eb499a98e81a0cc28de0f0923614b)
(br 42
(br 198
(k 7 10 0xb884b07f439d30326dce4b1353182e2117044c255852d4f7c298980e8252c8c0c8b0c2a63081a59fc481fdb380177df39cfe08dfc2377a9009237f4b2f116960465fea8325848983f03fa7fd37700278fd46c3223d383b12d)
(br 210
(k 7 10 0xda98364b2d1728fd301206c760f4cb40c259f896a65992d625b2a03aa659a2cfc9f214c7e1bbe08c3fb484a552c03024c152c293ec30819d83a3f0d83d3892240324b1d0389136811926ea4965ba6178f5ce4b5345)
(k 7 11 0x7f09f52d04f905affa7af1214ac1f52d14c52c287f73a71362298d32d03db119c5ea3e6a7ae14c3fa17fe0ef8893f026eb84c487ac19dd30b065166f914e41ed985ff8b811e76634cec6c24751bc8c4e85e9a58985a0eef25a20496f5891d025868ec48968b1fa60e4ec4b1d531525e67004b0e9c4a591837d13e613668b00209caef81857fba61fd01bea2712967edff)))
(br 198
(k 8 12 0xcf4589829b68979a2736298e81254a28235fd92a8104a7f524c11ebbef86ff036124ad8f38dd668774c733f11bb9681d5334ce753132a4255ff9d2c231baa67e920f44e0f7c1ffa8466a962027e9208c0c9e08c0dfc3fb183895ff87e1180489d8a04fd24231fc1806918462fc5130092303614b0095108ec52404cbc095158e9c1968360480a5458cd81a351e8fc4d2440b68461217812b6ffb3ac180fe81a26c297be16b8400c192dc425c7897cea68a5ff)
(br 30
(k 8 11 0x225be08d24234b8f0f3c247f85adfd30b41fa7612f4c05a5f0896a63a03f5a60b04c950feef8a6e122c961fd0124f900ca62f913893f00da9848bf45b07e924b53952c404cbc245fa03a49b1d3032d11fc20ad73a606164d88c7504a04fc531c4bce111b38ffcca90da7ffe30fdac0244f4c7e5f0634c7e160e982d2cf0740d852e2400e278452a689b03891522c46553ef06e72dd305a7609cd8963aa68a7fb)
(k 6 10 0x1e9f96c09ad8f449534fcca8263d1fd62a62fd03aa68a40963ba354fc1fe17806ce3ff30069e7f01ba6699fd8c1c482b03228673f86f84dd0f2a9f783d3890b)))))
(br 96
(br 68
(k 7 11 0x16d88a2b10b62651012b6c2b11fd8d62db0fa8385a1792c0e26668a6ab5b018be07eb4c5f5313610d4392f3cd9c0ea28d3b013e34396812cafaa0f4c8916eaf844581c4c8109f2a4aa2294963562a73606827839bd2c732500307e528c0b084b1a0072b298187a035601cf53a14fcc0c3d015fb11d)
(k 7 9 0x1e60c469d8458d1d250e3ba65817063cb8e9f49ce03cccdef3390bfe3d4b43ccaefbe937564a2ac3f87f9998067d1e4450713cb3046a1d9798452cd89e731d8d25dd013ea16807615ff30c266ab00c52b0aff99c80fdcbe953))
(br 72
(k 7 11 0x2041c6405e98612892c7d984a338244f4d87496cc408389bf77f4b6d21c589e99a85352c5ea4507191365e0065e9e675104f25f73c902761a8eb0d984489fb8d22504afb560eb6b0a5a9807dd01d07020560e06720fe26225f42c0707b097f47f6d18461184350a07b3c48320f03694b23)
(k 8 13 0x1589247b7fcbfe166f895df250df391297fcff602ccecbf2268b9626f7c97749b0e879d51296f4a988f9517687eb76577c49081dd1937c7f9a9838909bc5007024b13892048f70ea92c2c0ee5495bb9b408754b01fd67d903c2138387e8b175dddf0b4e637ce4972a40b7c81d51d475f74b893fd97fc02f2d12dbb13a627c87e40cf52a5bbbe022ed2e55f41e8994c6f9d8a5734ac780fea561d4a5e5a3b95242a5c19066bacd5203bb125f93f)))))
(br 102
(br 79
(k 8 12 0x2697a799e0e4f24206919a27e5ea21be04059fe5826429f9cc68022982cfd8c0113e401ab05a4352008984210e886c011312ae501047ae119d9527ece5ea207b4d67d14a8cf0333d9ce12f010b0ce07447e6f55f531860227f506cf5633aec01ab0b635b034c63845c63d10b152539901de1990b031451a558596ce8021d877c23600f536717e87602be14c42464283e3c9901ccea676060a71e009d9082e0763026b3e4bc048c4c0b2a417c21caa40e4f32a42a65f93f61)
(br 104
(k 6 9 0x3440b83ad8df0a2ed9c0e1e26d550a4d80ec21e1f904ddd87a153c3f4d96f5414694fcd40407818108b90a465e0b2d9d)
(br 89
(k 7 11 0xbb3bd9d5433ad8bb392998e6c1c9b14502c214c843ff18fe9ece03f27f2307330ec23ab3842bc31685c18181fb3ad8513f03b0833536780ec7372a288162f304bf7763488c7f173053777c61fc5d77160e4fc3f3d0135302c17392f3f690a2bb39375dc8e3404630b47f618d9d7c6701816ab2d2f061ef6704386061fc5c5f212d539d)
(k 7 12 0x3f6f8510fd842233ff4ee5e1fefcb84600b04fc2c03f2f5146807336153ef0a2c2046a202008fd4cbe5cbf20f2c2a6be0519b03144754c475603ac2060199c458990ac74a135ca1fd09a6f9cf610181))))
(br 96
(br 168
(br 140
(k 5 8 0x1fda781c347a04d2847efa8250d9b0594f251d0100eb4824bc047aaf9e81d010db1)
(k 8 12 0xb879e4ee0c06804ec9400c081fce13ec41e4b3312a79b1078de967222d2c8b354731a9e075a52a79352508af10d03584b10358401b0838fec0d00eb8be30a5837fd84ff6166f8bf28a760184b2a0d4640ec212c6cdeea98059fec5f9e114ab1390c27696048e72597fc4b7d3fd85e9804b086a06979627a4b393c9d85e3d738de963a1447b6237a5cda990805e6b361d25010741a3047404039d873071d611ea97c929a7560ea9cdd88071d0240e9e21c666f1d184560f621be6c6f077f4b6d))
(br 180
(br 113
(k 7 11 0x18445a7808515b09ec660c68082ca7ee8c4014eb1859285b67308422759d3c67e56309e2fe8c21f91cc3fecea218f2e343c00818b335038de205b41f95852c1a80a6c14f4c56071da1ff6773008560f43f27fd608214b2254d7c0d843c80b0ff87b39320b8b9db1)
(k 7 11 0x515597d840f0163bdd251703800c58b9325e858409fc3d841cec03e340414cffa1ec21654c17010b9b03019d54958c4ec5d8eb8feb19b2b02e1602c5c769b670992f05984ec679b1141c3c4d8da0efe9619c76f23a42cc62e1568fd1470c3fb5907095b))
(br 174
(k 8 13 0x58c1c2bd41c01fa02067604f631a634d4040165a0c3c960061f935002c796038c66d3583b11d01658958b1712c54cc62fae389dd28037a838ecbd159a66222489331124499c28fec0c12ee9b5cc0f4480a986701631d6106d71001d7717f2f0044b4ce980fec0c023aa6c21ff5a6160052bae00928011d0f0f68feeb96407f509635b1620fd25c1780a5664589981f2ba6623788b46de8377401b08e71db133214252d2dcaa980d01639b)
(k 8 14 0x2e02c5f950e9908259683f5b42525832ec40c5c2ca11fedc40042c5c5fe620f462a6063095b5318c5b04a9bff502f5072c4675b02b636758bc872253bd4c5f5c610c2f604b390bb7f512c2a606299685e002fa3901a9b0ad9d8ce6312e319c8629612c8462a733621966b1a298792c4be58849d009c84287e40c999d0de720fc809ad8e08009cd9d8d6c03373a583f5edb44b2645fe620f4058c4e879e4e6893b40fb448044b33ce8d2170079ccce63fb0969f94e8045fe03dcd3a01f553611d5f))))
(br 90
(br 168
(k 6 8 0x4a98c2cd3e6db4124686401114034a00cec5d884a3f1da0d352136866ba90936076dc50ea9b210c22b076db14b)
(k 8 12 0xa6090c24d9840cb6a626c05628a26fa4c72e4a66a9536b14b26d4a0fe94b6972f0054a9bb10fd2e004ee2586a4008025e4a0ce425a03137c270b68f217212fa91364b1a03b21a9d30429636886a7843b0045fb0094f21850309666048cc79024ecff242b6a6c214c332d6d1365614e3c2e061174c963c89666a65a43620ac015b25635f13a392ff84b61589984dd4f0839f713753c25ff05b6158a999f49c207e826fdec74c9b07e96861073846736a6da2c4ccc4589584a095b63ab))
(br 78
(br 174
(k 8 12 0xb12c5cc6718c161e0c42c17fccd8ce8dd0c73a3a017133ad3022772c08cbff3b021241797bb6218c2f905ee928cd0c60634fe1e020198c8b0536103070a73b1a1e0d4cc2154d840ce6206351614f9c666b3b6232298c7ca0198c590125061e1e931861e918f380bdd00c5b61e9e5090e57f03107cac21e23c2ca60eb193a796e83c613184f39ba30f483ac7cacf661cb741ee28d5f7832302c6100ad83f9055890be10331a9)
(k 7 11 0x9d0069d8d0a6060e1e0193a0fd807de6a4ec68e60f6207b3a1e4ed8831d8e587f8d0f128dd25350a6259d3d003c1b101a1f902f743cfc062c8b08b4f1a83dd30be7742c9429e587e26b098e942685e1a4216121dc8302cfdfc0c9d13c39e52f610fb3))
(k 8 12 0x384d07344b0838ed88896118774c61e320d41d9a8592863390f017cf3a998c4d0f54cec309dbc87426cc9b13a1b5632c1df46081a5e9ef1529c80be66c34257d07a07610bfe7d0d3fd87a0e8684a0f57ee32e3c1909b04d89bfc3d96a603ce4350781fba036c72c774c841d0240e9e1541ce1699e7ea03fb8ed880efeda0c24e26aecbb2701fb5cbe9de1f54341fc04b10d0fe1ec3ba01f9595b09b12016169090060fb0c10307da7815dde880e95a781f8807ddcd81e1d618907234b)))))))
(br 91
(br 96
(br 113
(br 93
(k 6 8 0x7502e0228a6d88356d015d52c7513f675831b2dd533182d01af0d5d347e800a3f6ae1f23e4fd25)
(br 58
(k 7 11 0x71885c4a06abc70818280a850ec04250969f21a3e0c9bfc4c818259b428f83197fc94053c1f60d45c4d81f18256f0bea93601b0a28fe40b9d404311870aea3e9a2a80523752c4190f3115e1f91789)
(k 7 12 0x19c0626b63824482c284b0fd8969e670e43d844d01db42fe52dd4131680d874b251b66d83fec4718df3a696622c6140f0152d842593eda21a1f91f21c973553512ea17e40ffb69888bab1687fc10b1706a0da6a97126aa6ba85c07b48d4c49fe0d44b8926ba8d2609a8b84f0d0fa4fd25ea928c103097bcc43f202188052fcbbc3692899c8da2f8bfe4a314b45)))
(k 8 11 0x2982779c3dfc536dc09189d0d3bc06bc348fe1f96e8080fa5090a69e338be9e0fb9de91565587e48105899184dab128d234d58943f35f06005375e013b62e461290a072566db52c078da6ff07d809854dd2f490a551b4dfe03c04b1851fc8da26d0a0a471208a7736012461f922c2d2c18098503852c18d2130bae10702aa2254b06950f9b204aa0f10a4a354dca8624b091025fb14b021e03aac19d81b78de339fe41be417a58986d4b2d754d1a812b10d457f292c1863579293f45cb10773))
(br 92
(br 138
(k 7 11 0x1d4144e0070b6200c130a1ece80b48048e97804af8008e849bedf4140eb64f4834582f2d05c347405a504831fc3a8289ce42c9fe4048eb4bbbe8091d0788137d82801850047f852d075060790a3a121ad21fcc4724fb69625805e26160d3b623210a59016901483b20fddc0fc8090183390fb5)
(k 7 13 0x3652f6c1400b4b66bc0782489dd2998e1626009046f98313bb7f5e09fa831fcbdc4180f00dfbbee882190b13053013bb48d28219af005a600ac8206ae0c17fbbee8ee161f6a5a2e168d91fc9f8697f13d7820e0796248569191b2020903f831fc25dc3ed5bc136fe874b00c035a0a106d2821900412262e012ee0a3b8fa83051ec3e9a8219af1d))
(br 80
(br 99
(k 7 10 0x57f480801af832bc96db154bcfc458080a7e589160312ae0280a9b26d789baf137123f0fc818069fab8e26d1703c179ae68ce5d819125ed35e021f81444b38d2024d1376ebc240fec5e0ff09b5fb63e3a00b04cd2a97c14d9146091d458092805b9528308fecdf64bafb6cecc1674d73)
(k 8 11 0x730e4e61f9d24a2ed20945c3c095cc5c07f4098be08082e1a02c29fd88b907ec6140500b5a1202b9b38d2bb095cc2d0fc155f5a449cc5c047450928149b2d0d5055883b98899b034ce890ce4ae60eae001afb12709d0e4485f283db053f9526cf73f0b48937d13ee7e0743f2dbb64d8bb9b8900fc97869f84e068143f29bdb09b89f701b9607c361fa09ddc1bee7efaae1b4aa7e004fc9c492b84d3b338722bfb809fbf8f71be4b4011305e77f73f19c1dcebc731c889579b0241a09dbcaa733b3fa14b))
(k 8 12 0x4497fe7fb558d97307fa0826390e8c72cee81a4eb0405a6c47300173dd353649426849cc268ea2c05a5045c17fc0045fa760d2d3fd80773ab2155c17fcff6092bff2d2fc8d10fca555c1fe1dd5c4aa177cff6d2c175a83e0645c0feda5d78ce3784da9f8007062c5c250cd78e89d6583c5c2745ec46407ca7364c9f80da80eac83f9d80938649fe064890d9b01e1a7e1d0fc827db094b5731))))
(br 97
(br 119
(br 96
(k 7 13 0x8dd2063220e01e443cc1f74798d41e447f606a0e3e9d48ebb68352bc9fa31914e8b95875230ed6705070945dcc2b0b4045f819cc4881c2844bac88682e123126aea03820961c0e098dff36d7505075cf039e835f1c1398c1039101c34751a81f9038512282023e0946a2e0d47c3599759d1d)
(br 92
(k 7 11 0x3753a36cc40309ddb6910b384ab8f23cab8adb47f4084e0215e21672d9d05a4286ab848b8311f0080187e42d67819d15e05671a402b390c08ee0d108b848e8ae1f0dbd51705c8704d302e025f8905cacb46b271dc093b8fe924252ed84e27624ea2b49ad0573)
(k 8 11 0xe1bfa2527e9dc722e034b3ba790a373872778c1f90c895a48448bd79426e9c63591172b3043e008199917af1d09c428ec38e20d36d080d0319c7e01531757311ec3e20868910717b22825615c0cc12b81404c11f3f104393c9055c48a089cfd5413f6440d512217103570390391009f8b84b1f03ee200504355c306453a5606b830e035e209020e00c3828e8e11f1ac9c07f849d0105e64943f3392c1052cad3f2972171007e483220602019595ea167c10f41d038187a014101dac3d67057375)))
(br 140
(k 6 8 0x96c351d1de2e2b1fd0807f92826d46d1dca60649fa31ab171de2e73a1230e6128c42539175b06b364883c0e008ba095802411cd3ace22862029d0f1d1b)
(br 154
(k 6 10 0x6d8274f0746fb5f8bfc09e11709ed43e898fc493e9365d8e9cf6c14e917e2ff313142177131723002b6730949d25988622e3a129cc87550bbe8084752d540e09189d231177f1b)
(br 168
(k 8 13 0x3c882569212c3f0501221f324d7a85b42e46104ac3917021056b00682561049405cc02f565682082e6560a258847e12b99240475d45f0e45c961cc04105b414730109ce75efa1f52c40e68da8236be8280aae0ff156d4bf104e45dd41760a3a731766d05577d1da0d09211ba19bf1723770412b490ad2c7705692798f22b393bbed78bb014b8927e091052b49138252c84411723025dd03a9642aa090384639171b7f)
(k 7 11 0x241db1c92c5ab3827078b809886d0101a762742ff2596b383f0d05c2ff259680d7809168bb0f0d01076ee8bfcb59d5c36ab52473071a6ae3681f940aec74e7b6399123a42120a4605c3c670f7120a3a1cd9c36c89cc14ac2bc490a57b481f94883fcfc04c389db48900ff57579f8b825f7730175)))))
(br 119
(br 138
(br 151
(k 7 13 0x13d103a120219dfdc81b6bccd7c03b6c896838d5f20e76c1874bb208672aab725483e03d79981e465a5e0f92a5b0a0413f07f885d4698f8692f09c7f64666033237d34c857ced1301c330f9b0124607d17f07eea3318aa8ee106e4411f75188621c7a772466988259231f331d8904c44de8661f1df10237d5f8504e3a0789c8c7f2ec67e62707d17b)
(k 7 11 0x10a4a80801429f818eb320042489851f0ac6f4398841f75dba87b551847499309dac9a83b082be07320ac01fddd5c49f21083b75074845fe5fcaf8f928610703ebdafb09d86f1f345ee149c06676c29b071ec891f0077f5f03851901d360948485158381f259ba910a671d0ac15fae9b690a2174fdd4c07e8f82b07077eb375e66008ac1fddc073f99c484e072b85232d))
(br 132
(k 7 8 0x9b009d8027a00818769b0240437c7dd554e105e1bbe34a54b5b4fc5507f63f031bc67a0aa9e8c13f3441d9c26bd80f8203b680999faaa86958ce3ddd43b7bb69f826baaaa08272b0773)
(br 96
(k 6 8 0xe03b680e2441c0c02484944dca8adb4b5bc0903b98910d398ce1e1ac384a03fab063540e44d5bc07c1f3fc998686d1f35071d)
(br 90
(k 5 7 0x34cc4231066fb9983b689d4d81cb4eade1848410999684c820773)
(br 72
(k 8 11 0xb4820726c0717f80e6d232b012be10b4c6990c48bffab830250eda0390a125a21eac42c3e98b7dc076be6ff2fc8db55876be8fd0860f4c06ac8b22b0793ecb45fe3a01c34aa2081db4612081dcc69078c20d488721fba304f40d16e984e9107a99098e2caf8015fe11841ba61e8121bea038075ff9fec8703d5fbb6807d504918421091fafa0241a8fdab035270d00c350d3083fb83083ea82f0d09231f1d13)
(k 6 11 0x16a6c17e409ff5fbcb6d81ffa63a113b63a7e624d9042ff8247d0d04def12049aabf95f1d0bf206ef89a17868f10d9b893f750fe0dd50857f1d0923))))))
(br 147
(br 138
(br 186
(k 6 10 0x270071a426048c1407fc12139c804bf82bb91be89e31027890d03804be9a414356241c65fc8c128c537fbcc4b029b076d3300f37c79c8df3614cc439eaba8e80d27112537f092321)
(k 7 12 0x854504483bf99eaa982601cd9d80618d58857f53bd1906fcd119d936f11d8399c0e87f48906a8aa7367ab22140c04919980131e4606049987f4847b298237b1fc8475617f847918fc0c4491bd8de1191266fe0e824defaa61fd810840911212424603c0c533d3313050740121e7712420ed5713361f80ee9b699819878ab331d8923130d))
(br 96
(k 6 10 0x74d81e76060481c530fbeadb7809ed09815b68283b98e61899c3c226141432c85f4205660a07ca6ade11fa3e1127f9330038981279e6fe0a224cc737f356d071d)
(k 8 13 0x9b0fe3a621a8731fdbcef5412ea03754124601c82e600e6d5f231a61a2ff1d01c04a081dcc09cd4f46e8c83c44be8849c34068f81aa63b071d13331026f139f8416d1f44081c49fba86d071127e40b6ba8690fc94a4e1580e3a00e24fe048f6c04801e3f9032dbf84b79186a37c8343fb783ae7aa3987db9449f84ba90840b683804a0d292a0b6d2128242e60426a0f39ba87d10869384184e248c71c0b6838e9982812be8127d756f3b40e3f105d4012264a82073373a1)))
(br 154
(k 7 11 0x7fb66201a3a124604657a608c342115aa8094103b989998773f10855105cf4c0bff4c7ccc6d868097709d6780f6c2484743e8480e09db6f23052ac0fdb3989d551561c0e3a02494620fed86356fe275bc09130427fb5320c128ee9821d30741207dd131f7d1b)
(br 168
(br 63
(k 8 11 0x16c2d88c26909f842021d52d41331d010900fe836335fef283756254df20ef2be80859099d3b0b63f9b33da2561189423051bc9e6a02060155e7e2245a120bd65d43f112ea420a105d46c53013464fb09b890fc80e085f424d564090852504cc741383c04038d80e5b2bc07235f33ab027011d2d829587d05a1242460e8fc07c75f62401048121e42ea01c0f2103d3c1f60f8411d238933570d)
(br 70
(k 7 10 0x1a0697e4742484141b4d4aa823987c13e404fdf481439bc04c38e8ed06849091ab8ae3983f2271cf75f5ee025bc8c104b55dee0ed5c411bced7c85b6bc2095874af7303e567300e09231d7d07c1f2b34c091f40947ef18dfe463a074824220d7b9af81a26cb4ec06e993a2774e0c8c1404918744173015733)
(k 7 12 0xf1448fc4e0257371dd7d5750835270481f53fa3a12e64a8742fc87d055484390250207cae12da4246105545b0560a013d1d10e6a15c141c690166fd40707a0ac700ea85b591b23a0a130f91a52a79a3f45ff1e68fdf51ab568301cbffee0fd6d00ee61f4ec179691fb563a15c1a938ab35871d0d03fb8f84e6a81c12da13b540d158380159014030dd9091d2333)))
(br 70
(br 175
(k 8 12 0x8c663681e4244802b6013b6465ade2081dcc20ba8846f7d1c7a62fc8ebbe3ac4ed9f8281ef6db57d2e4e804b44103b98719683fc1685f997757d2ec0296875011fdfdb3faf3d5a62d04e244d40fcaaa083fc1393fd9bb60f8e75e0293feed3f7d7500d3f0106f210967a6cecc4028ded2448cbe80084aec82d3b61a41f7642460f803f4348c0b2befe463f12578d27a8d3a70603f312217f232d3357)
(k 7 10 0x10a0d0100e5601330232d2fe4843a9f82274c748ccc378248cd333217d00eb6369f8cc1cfdcfcdaea01c09a30259c740704b791ed8282ddd0de5a16afe4843a86775552b10a75216a40dbc1fd480783168fdd5cdf417fa765a0f81a60b396958aa853fdbaf))
(br 138
(k 7 11 0x14ce4cb3a8e8b635cb6740d168f9190a012461fb1575dc2421fd23c4f0dfe3f908e24cc0e8f87233237d06b00849180216b38e90af84e1287e40700e3eea3309c8df4390e9aa002a6e20096849190e890a0485a20c8868ec06bc990de6ab2038c841b90d9b)
(k 7 12 0x1d08d7c1f94d84d8ea981217c823a1a02448b4d316a5c5fe2d8023abe9b3b210853f2f87e41241f7503eebb7127f3603cccea0852d2d9184b78eae607c0fec48b5d4fc8414128f8c4412101c0903ad83507036f16c0ee60781c076f1d1b024012d264751bfcb4014103b983e17e65c6d3440126aff41f9752d3faf))))))))))
(br 139
(br 94
(br 132
(br 93
(k 7 10 0x1d4b4753f4d07e9ad638ccceb2a3a9ee6e16af83db299826e6be92beeea5eee0cd95269bec4d09654bdd4371a0b57d320d9b42697c0734dc0e0b73425551d62ca426ba9fd88aa4d1fb9c2ac88aa522a8eb225e820715)
(k 7 9 0x774d910a4d6067991a620b61f61c9880d393acb8aca885df12af66dba98b687e33028973f7b01cda1dc0c979555151c68b0f0d41c0706e2db40dfb65403f08dc0da2ab62561edac339511616c88080ed6957f01fbfba80a56346d156ec5311e5bea7b331c4092d0047bd10d7fb157))
(br 144
(br 84
(k 7 10 0x2cce62a9cc81091d00497afca844077292ada565982f969084812e20b1deb027dc88b6e2629fb692a5b117ac445b7339c823285a3f07e8bdb41f96da4411fcad9aab5837d30231f121583ae61cca54a2fd19625c443849ccfc5b1138a8f3f454d)
(k 7 13 0x1ac1683f45765478753f0fe908da0890afa6c16888714d135adcc6c750ca5f211136c8c10b987eea03d5c8c07f8cc14b88fc8444bddc21024d316908d8a962f08fc3fd8657716be908882248424748f02594448c2c0ea36e60f1d01e66074ccfa6d5f0097f0f1d4bee6421123aea00c6781f183fe1e2302ae0fe2407e9b47ee69ac20fc1fe1fed81d572305a9a1d1b8d))
(k 8 11 0x284360464207a2b082d45b15728414999f4c26880e2387b1571848d30a2808aa94f7433e9044c42c6dec07984e9108c6c55c02417962a03155b1a1204048ee58ace838f98780f7f3db093674838e6c55c440e844542d3982a552c62c75731543c76746e642d88a840c56d3fe88825d8e7fdd1751021273114d153731c212c6a434833a92af73160c8f757f3090e23fc4383fdef1efa2241fa44a3fc758f21b111573f)))
(br 97
(br 132
(k 8 14 0x1d4796535068ca03051d403fc1bef740afaca36cb4390d02918010043f65a2bd881a5e1683400bccb41adfddb1c8068905757b770cafe2c8e91b260e8ac32962d25782009a2ae2b0d7b014edbdd8802656300c7a328088d1b25108e80f329c8f77775570ea0f8d937131074f224c14f312814b5dc1d8d0147f16817cc4a3aa5c86c5241d0021a0500aea015ac2401392f7705a051d1822645cad0e7ddd435a4063460924c40d125820a460192e420d00c1473c175b13f)
(br 138
(k 7 11 0xa7e46194bb011e42fdcf0f1103888a28281107ea3cfc2f8fc46085ac441401128e4010a5e5df6044e47f6d3932f7724c3ac980ff2cc43f759369011122200e0cb5093f0c47e1883fbb1193010f08c750521a63263b1a1c5dc8f3f1c4295b4291e21298be620b82eea250ede5c664229ce3c8321774c4fc447b00a127343ed5a313f23b1)
(br 131
(k 7 10 0x1cbc8ae4cfc0435a5f49930768a6539888281da134b26169b9f839111220673294264c14bc00c0865b520484143b5cc148c399a881653c8880953f8444146c2c0dc44fc6f9edcc060fc3623730036d29115b05b1)
(br 135
(k 8 12 0x61accd16ab0ec4445e8882870f488444178428a0b11052d2c4650b0d7014f0abc28500d888811cd8582802c45e70c2844407988df780b18e8452d4c8779e4c8e804ee4c89907d85a2fd264043e340e968230f011481d2d14828078d91c235a8fe4e414bc87fe71fc04b3dd137ce010fc8788a98014698829250b43c46642c23ecc3ba606d14165987412b079c25012911ef6393)
(k 6 9 0x24c3c08a4c1149ef82bb80636af62e363c83703990cb1e0a2203c0c8b2616329668a22c98363d988fe06ebfa24b8bf5e44441452b63)))))
(br 138
(k 7 9 0x3f7500a7e461f8ca31204140f4181247ff98c4fc46d41fba8176883fa487050a66d0905efe1e26dfd4223cbca62e727e232a0e8eb4608d8839029f81e22463280499099313fcbb1176221f6a0ea3f93922805753f072aa09119593)
(br 132
(k 7 11 0x9213525cc0148c0575134e5ec1d4b4bd240ecf60262363a3a8034e54e546fcacb98879bab9a484616b6c7305751d428f5c3654c41d3a9e6469201a02032300a3f90a69654e5ee4c750720f0e43907eba8091805474025a0d186029bb602a5a3a5e82068d10d10a626a2e1a90e0aea2a8e4351715953f)
(br 137
(k 7 11 0xea027311fb5a63a229683637445cb1b1d630cd20b99688a228d8e82823ed9186e1715062220285e3498888482e0b862226e036a7e3d86e7e1d5c4757b1b0fcb23d8fdd440abf4c769077bdede3bf879182e022b2d246ca4501d75d52a8cb490ee7eeb461b79ca51d157393)
(k 7 10 0x710fe1e2a336541414cc9624c878d818885a0445c6dccd776b44753b0356a66a15a4047300bcc88e5da805c2b491d893625fb4539a0585c390e77dce52aa264118f174dc288a1ae728aa60b51414ee540166fcc278b888029d9c831533b4166c66888bca8328b88da837f888811149230f93))))))
(br 142
(br 97
(br 108
(k 7 10 0x46cc809880a46878883a08966920a2ec063a01a366c0bf634ec3e740b6fcfc047150cee09010440db7e921b4f4317e92ee0ad61df0cd6022eed614ce4f366760d435f1790c8c67f0f07eb)
(k 8 16 0xeb047f76505e8fc53f00626163aa4b0646b5fd810fe8341e5644c329c81bf86d4b1625ff47f896132c481c53f0feb5832c79c85f2d2dbcf5908281084a2762639d085c263eba10c40ff14c5325bf85379b1210e51e01d9410e0595b400f0286da8f537d0e46b792c4a652420a086ee0ab12c496627eae22074fe0e87a987fb6d98c078e8f858791104a220866a76ca3a0a00712f08882853053983f8a86095cc2216d618cac1e415b43b711c4a6166311eb1b))
(br 96
(k 7 12 0x6cc8b61d05154110726c720860a220e060395b5803219023b550ace4a429a24141576c54858d2d0b31305119b0de161bcec0d17f8996f5fc8f8e60f0c30ade0a3b3a01dc4439a81c74038e82b070018faac38da0e3a278a03e06411d36f14fa16085030d4ee65bc1107122aa1f555bd0457ac0b6135f717b0225b0eb88b62a0a158258d1d1f4d)
(br 104
(k 8 13 0xa6589ec55035353a27421585207733ac4d294d908e61ac26e78a6100ede03b9d8d08f822045ac0c530f9689ab63589a1b41daf6cfc140f27fcd14d818aa0f8182b1f003127f8a26026da0fd26c8336838f91e07fc0903893f0344fb3589ff3901c358387fc08839cf88136d01d4c3d838f80a0d3f0303e0629854f012064ec5a0e06fe8602b4c6200e060b7de163c62a64794c0272e3c14fd848514806a241fe267e42cd8556f0849ce4531f827f10b40c83851f07b157)
(br 88
(k 8 11 0xd37d652117c6200fd78a262a09818afd8ce9621570f5d0936011958a6290898217129a182138e2a3c6362ae04e1ff2ab583b4d130c2d647a5c9a27420268601026c51fe308436203fdd237fb8aaf762909dc78ee62ae7e0a9127e024aa4212b6675b697fc3f7d1547f801396aa0eb8908d62b8abe04cbc530d0be42038af582d3505b0a529a7887d3b3f2cc1206d63882f9530425f9314268ff3f578f067d21bfdb4270e5360dfebe3789df474d41d09216505)
(k 6 9 0x257ac9a113366b0092141eb031043e10b37b7ee5ade439040ee601fa550d0341447e2817dfe28f80f9dc082b598a00886d93b130558f2f054d3f)))))
(br 129
(k 7 11 0x2f82abca40882828c6adaf6575e5788971052f7702e3602888d74c9324e8c88caf0c61eb804a64c2c99698f611570a56c8306f860209f7461b9ab295b1846570531131ab8c65627d9a81f5b014c6ae328e238e7b447caca4042ea25119902371110503b1)
(br 132
(k 7 10 0xe67e1d437108d271d4d5c4074eb866185fa06e2121d42b06cea3a62e24a0210e4c930899343037b086ad479185204a1ba9f82932245b4190fc8a41b35430d2020e41bbdd295ef8050307e4753543774b)
(k 8 12 0x1a602b1135251868612e2163a817261892c6c7c58a585a370b06217261691a2501258868d0b40ec44664023a62d0b1d2c5263a844743fa2c4165b1a1637e220e5811a8ea1a581828433f01fc98b1a4c1f1fba87e6311010274b7b03e320180444fc23452f6623288b1d89021cae286258121f900e05ec0307f4fc8c74a0cfc3f8d0e286226c407f47f286f64387cfdddd4211283f085fd0d2c04b5f037f4331a3604651943fa1fc68ca52042befe2997e04078703b1110557))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed2 : ClosedState 0 238 (0x420c000000000000000000000000000, 0x25c3010000000000000000000000000000) :=
(br 115
branch286
(br 118
branch331
(br 106
branch376
branch411)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch504 : ClosedState 0 238 (0x20060c000000000000000000000000000, 0x25c7010000000000000000000000000000) :=
(br 98
(br 132
(br 139
(k 7 10 0x3e6692068334b034c4198eaa8a82d330cc152504598bb46015779ca471bb836aaf22581f2d772303369a335544d52b3580a9b930e1dc0f9998b48664a1344d07e9887fc6083ec33ef05266251f550f)
(br 145
(k 7 10 0xfdd52adccc84b1f3a86c2ac34c4414b99013ee8c8d4e4e408cdf9582fe8cac9c07fdc64e0641049a70c48f04248182b7808990de025d5f1903f0e1a01819813780800d9fa9e21875d0529)
(k 7 10 0x1ac5e4e13b68bfa5338b1c64e17ec4bcf2b17e5613a2b5853c1998781801006e46f29d50043a8085d873ac794c58c3011821fb3044dac09c746f13b4b5aa813e480833870949dae2d14f44cae812cb44ca5aa02097ea3e11ba8aa00d4cc46c0640fbab31104469732561445f92905296060935625ef9480828494100f8bc9125aa82022b450d)))
(br 144
(br 100
(k 7 12 0x523aa21ff6781b32ec64441fe8a9921d3243bc6154340e868ac9f74601b8e4d3b11603921dbb2736c990bfeb48128954519997e26c709adaa381e32907d335107baa330aa5e27b3a89497233c881a67a32b0b9971fe83b51674dc987)
(br 84
(k 8 14 0xcc1e245f4337919d444e19e4434be99c3ea8c91c8080207b72a71fe84f0afa2614df4d52989922be4213c09aa45488251bedf4ce1d241d124fa07fb020ff6ec9fe020699d140f07fa026f9d1bc0fb06a041d03ec1d0d87331107fa1be06742086819a7208ff644810761ccd2c854083ac98701d37be90882d537ee85397e4bfe2edf61ccc7c4d452ec1fe94681330f03fd39172fa4be36f9d55)
(br 96
(k 7 10 0x1986d9099eac3803389b410999e47e1ceaee0ce1c330f07237df887fade03a670e0ec5b063d6f211b70edaaa03d549d0dace1f9510aa7ade06fab16ed82d296490e3bba3e6d1e473a79f5b70e6f213311)
(k 8 13 0x92029d124409925381c399b8ee813a38694b818b43b6852c90e99c38afb6c730600472520ff69c3a96421244f91bfb82edf46e2ffdd04bbb0e3e08feea625b68e211cbc813d53010dc09c2ff719e3d1cdc1fa658dd4e74ab06eda03fda7d9beec399613a6e3ada0b7c7757c7f6cc900d0fed590e04b07e87f6afde3db47d0525e4b33abe46d550a43b0e3e6609733991bc3fd3c969d88ff1f49dc50cc029df707e871014eaf9be3e52354340fc3aa99c743747c26a7a28fadb3387c92111))))
(br 152
(k 7 11 0x275d89a27067bb1f2147013ede38f99827471998856a78b21408d9c7c67210fc9428f0744a3e8a2212eb4664523c671f10fee25f0d68111d10a4e46428eba19c3f233a2867450447c0ec3906de42aa019837fed58cea6269c87905ff19410ea9861f0d0859e66f03c3342728aa7311b)
(br 156
(k 8 12 0x3fd013544212c9c4b15c51c438b3968677121083bf8b2733c73a462428980d5ddbfbb4921097aa20efe2c9f14673753c1f4b6ed2c5119eef6c451c1119854259184cc51505487212146b3d2733c709d42a78f4ce223144c5d8e9b4db2336f4c33c082347f97d3d4c44851d7419d4444cb0e34211bd6a9bd5411ee847560472c46a61585988ee3250f937be87ad2ab8e378fa1eb4822cf3b7901e1583f4d2aa00cacc5046719cc43387aa8e82b87054621f928aa71b)
(k 5 6 0xa8ea1c8ae38671fc81fe479d6b41193f472112147)))))
(br 84
(br 144
(br 96
(br 106
(k 6 8 0x89a456a893a457947e8567510fb603825f5e46751d505a4326a2bd8289bfc0369090223fd0f01)
(k 8 11 0x1d0825e7ff1d2ee55104253c068ea9cd4451ec0c1c3fe886a60185f201c0c035e5a008035f4e10e3c8f2d4504b0394ae81fea08e4045397a2efaf88ff4791e5ff0871fb61bf2c74b2c79818f37ce57c34fa45f271db5fd9960edc45adfc505f21cef9ff414a3fc2d0f06ade4b438f37c05214bffc3f60a5bf5f6e745f3a6fa1619e74ba0efd43b7b01b3a2f9e90cf3a0687d72bb9619f3c0086b4809790381203a1c3f75a2f4171e6d777d71c7))
(br 99
(br 132
(br 162
(k 8 12 0x1fc2f0750d76fa0e8920ff05eb23d0ebe819df475ea0fd17dd97e43ba7f4492ff98a4964bf8eee96282fe90ed2cbf20741fa2f47cbe9fec7716b249225b249225b24935ff12d924977f9e6c9249e6c924bbfc492fc97fc1fe16851f3c924a7ec228068c5a1beddc1ddc8aa3fda7d87707e90cbf21e874591e875bf621a7ec0bf41fea31d97e4591e875dfe5ff0b40137f85fd24b3fdbeeb853f305b8a9fd248920a4be7f65ff0b429f9e49253f632bcc9200e483fc353386a6ff12d3de222bc8a219490a47fafaafb)
(k 5 7 0x12e7989be89f232b14912e93f57c17cb7152e9217a5c7b04c912f01a7c9))
(br 168
(k 8 12 0x1beddd9632e28493fd8493fdad8920ff314c55b3258e9fb5ff97e4252484a49d706ff67d98ae2b61296c491256ce784c912812926489493ae9fb5f0cb8a249c83fd025253f66e63b24926484fd25025257c842ec7a5c790ff49ff2984fd47faf8095f4908610cb808c55f2d0e20219a2d3e485f290b05b8a390df6ee0e68c5a1beddebfe0b7147201fec3fd7cdf6ef4fb0045a47bb92c7137f9fec03fc09329bee1fe43ed1e97cb01e0272168dfe244252f155f66ec77d)
(k 8 16 0xf7a61da983fd13ceceee219f6064510d742c5d29845ad71628970169802a673be0df3ea0059f6d359004f4bc32f48d35a03928ad2d01a6b461b86f0ff56bb9bec45369466fb3905a065185e5a038a0fd192c73258f76bff31d93c21275c64b1dc4c70b5ff9fec0b02e5f234d8ee27fb03fcc734c2cc734c2d3f631dc407e968c70b01fa5a9fb3fdebbe8c707eb7c06e3b7c9143d7ad04b8b5f4bff3a48afffad24c3ec71c50ac2581d39bec24a5a1869012f1743d490457137d87d533907a02452ffd3f75bbe32c2b37d9ff40fafe71445d30b5f21)))
(br 95
(k 5 8 0x2053ca61418eda3a1a6a0a48a1b809c82f45790040097a2d38ff48707fa10c7faf68a5d07)
(k 8 11 0x18f1e1f435138123ebcdc2c84206025795e48aa084342b03351d0dc0233e380200605d400603ca6a87920d43406671d0935433a886751290ea3fd33a681a672bc9872441bfca54414e584c0a72d3e0429af1d071bc18afa6f223eab5bce4138081287006bc09378ab22fa6e02645258f4e0c7210d17c0cd4556f394de04cdc160616b1d9c242440cd4488184c38e81c702ba3384e58e8124b40d0c1249f8cce352b91074b))))
(br 132
(br 142
(k 7 10 0x70f804da427240403bd95807cf1254e0715a0e6fb7b0d42b1ecb41f1437b15e6fa0026f1e7bad1ec269272325f8329bbe86b9207ccc963c12206566a1b92465ec1ed0cb4169eb583dd5048a201c8912d26a0226820560e15b0d04d4539a8da0e320b41c1d9b51ef60396af8c1518ed4c690396f7d681ee0b48021b5650e0707f8412ba335c91b)
(k 8 13 0x259b833a2648ea131497af66eba05a5e9a1e6ba6e3244b1e1b1f29670d37a2f5ec3441041357b03a70107c8630c7dec1c722965d2703293bd9b8c9275d1120e361dc7c7b2d41350303a3e2d1742d41df0365a1986c7c1face3a86c24432b2105a6f4d4119ba583f2ef61a5603e09994695d5f1906434a43d8c8ccca1bba8c3066e419897b0825fd066047c1fa1bb2413ae904bfa1ec66041baebaef95864b483424de29d2cba4e209226a4f190185))
(br 142
(br 108
(k 5 9 0x380ff4026f53373ca9c0adec2bc3353154e3fd0719)
(k 8 12 0x314191a823edddb50419075f0cf137d0b0330a3dc707a827983b1c393680e178bfdc31ebf5a0446b8a026138a0b4d5b57c111bfc5184e2822da1d81fabfb62684f691aafd6828d543f143583825b7cf2403a9df4039a8d203e79957fe0641ec79abc81df71c08e798e2d43182cfa31682fe83b695e48f805b58af848f089b835038c83d049bfefa2fcb58c97d1b808987a15be8be159bd683d4f0c8566a8200c15819bf4d4012f1ee48d6510c7c5f319077b00e3231f2c25416b03682072b1f5d))
(k 8 12 0x810cbd8f61fe8090a0921404059a80c023e360383e01202fa269609d3e9cc2898cc987a17e525a270cc297e8f6709a1fcf4802e20f5a4324607f382058cefae2428e20adc42d9cd40719046323d691f1b196163245f21ce5f08178909ca539bf01fb1e6e1b81985cb1300e86a6f087d331301a9a226141fa449344cddec0fad38227331ecdc67711f5d03e270709c0eba038f74a10dee040d1be144d2c3506b0a96071993c7))))
(br 77
(br 175
(br 85
(k 6 10 0x1924c1445028578d8eb39681647d74351b45025c9bd470363e0b0b3ce8eced602d5c499273fb59418351b0d57475140300636412d054315ece1744432ae1946c4f5d0529)
(br 73
(k 5 8 0xd608ed62202c7fa091a4a61d746719d3c1e11cced612361156f420f41)
(br 49
(k 7 13 0x29aca701b301b4502a4565040e9483a6a1a13434a70113405431485d1957eeb86a57e821d159fa86118648383ca2750c7ff80abe401bd6910eba41031fe8ba023691f5d2900a83290b47504d70a40c1f5babc76cd9c1359c0ff4064c8c3c88d980a870a64702e58215fd8ed0c4408ab91ae80626b38265eb480dac6c691ac4c3591c18b7231d4109)
(br 169
(k 6 9 0x899822bb66ce207b59a0c905fc81209ffc7fa0753ace3959e045d0881fea3e47f9104413ff99f948dfc9d17a8f91fee68b317534d6ce1ff09)
(br 193
(k 8 12 0x6cbace0621f9190c426821fce5742ca08fe72813ff8ff43fb7ecd247c9a86b0fc86b0d5f5a406dc4fad21f967c88200ae8ff450b58361f90ff8237f03f211bfb7ec7520c3f20d9aa3e4232090eba2286a26751b69e5091922ea69ad9c10404d6060e841890126869a832062268301411a48f9729a8cd0f05d19046d2b202827ff1fe94e046eaa70fc800b7ec5fa6b6907fcdfe08e9c35b7ecafd690afd6967c857eb39ac3fefa07fc3529cead6cf93fc805671141f676b03792410101423af4d28401029346c474fca12aff)
(k 6 9 0x41ed0fc882fe074a40f670ff83608822ba0dc4f29d54e6a1379416d34230137f8d6cd0e9fe5d41e2d96e2301a709))))))
(br 139
(k 8 12 0x1b60d06c1a17eca5fae9b8365a535e0898e4394ae8520195ebec92d0e9e12dc71b052cc02b0c771c5963b581baf06c14a47c23438762907075040880ddaafd04476cca13a9ce89508e83f8e37322bc8c01d96bc2bdbabc8d04015b405211157d983e4d00ff564454c60936febc23ff2c075907faea0a5257a2402d79b871c30a47c3b0d57995ddf18f960bc4863e0b58f8575d31c6e6403eaa1688f489911211b0a403995d050b)
(br 151
(br 166
(k 4 6 0x1340ce884abb5ec71044980a48823fd05)
(br 193
(k 7 14 0x126af0cc6a0cc1db8b91308a4988c4d653c5d0d864d71c5b8ff41feea8c92dd047fad5831041920844eb80f24324147c85d890ff5a65fe3a96f12aff3511f25b837cb120ce5832d29e022288e6d84c178ef6165ec2cbdef8321cae89d78f60c8d507be59802451913b74d)
(k 8 12 0x324eb6eaf4989e2dd0424b749ea91808acf2836ea0dcc83641d5032220480c09690e8da79542dd674459c71823b321166441d506d3c040d8e95534dfa6a0ff44d0320f57290ff84a10a249a161a49fa148849a7f90fdea81fb14935549908c93cb032b2d169046af32262655429690fd8030a5a6bd0d3c498a11b459904c021ccc91408dfcdc029b5e26504208089db8be41b87c045214852b22bba95707320ae668fb2e4b701148195799390ba429325130af32166fd31)))
(br 115
(k 7 10 0x59076e024181f1c012bc0480db91e486200802edb91487e4114c64c008e6dc8e0c0791190c445014a6bca702103d50260659bdb72341324574126443c7270d29e0295c244405e3918862b8888c6413724621215fa6901a187b1d90d6455b94d04d02abe555ae03294f875d)
(br 163
(k 8 11 0xae7545eb54157f20024792b3182468306649043fc89fb104ff2e24a1bc045b80b5e086b3b11310374e1d2dc11572310d053c23b581b770103605cbfd14c94701be547c8825d1641ba72132483132ff01bd142d65086c8203aa126ca11b32080a11006846d3cd40664c9dae92807dae8b221a65753c455c0446c0947f2d12bad620889350c52622360fe72252788aea1a284f1b0579943011434f295d0507)
(k 6 10 0x174ab268ba52d66f2084fdb78879e0d9be74119060c432698e1843451371cc75b6b09083726b11f27f01b0527d8361206d170dbc456b43032ae2e85d0ff89f77e0b052907))))))
(br 70
(br 168
(br 132
(k 7 11 0xd2164c0d2481a056504aca62234106e1be2b284a62006148c6402969ac0182a14a403cd2ca66025a41ea7230aff3d418d5d4062c0691617e24f41aae0206909654581a5944f8b1232030a4517d921d4ffa8f37055d)
(br 144
(k 7 12 0x10524cc6e8886fb0df6be360db89082f011490e43a3ff2c06d3dba8f110dc8aca64c3ac91e864183a6aeaba009941d73595745194829cd124e4062c23cdc4f4e91eba4a220a41d94640b1b93)
(br 136
(k 7 11 0xa72306244812424602ae3a8e26235484244047fa32008278c80df8f62c8c5c1a4bc240e0c45c1e2b88d9821493045a03c04348d0402e93bae21f1ce1e6b238b3314e67d9becea6f8b59201203125fe3a7f47201f1e9c8c6c2506bdd498b01c2e11190d81a779240ceb81bc647fb7e3fb0de097da789012393)
(k 7 10 0x9a4190b7e07c704dbd5f8b84dbf332289a2693e58e638bcab3d5fc4abae94e0bf21a62df71ccca7570678e11abae8071c5f48f5f0b02d14c7a71b1f03fd018087986c648c004e464de14110d849393fe8a70b2f8a7e727f4df1424c5822325ddd4593))))
(br 154
(k 7 13 0x45e40f8a5722c461199d380dc677e4f921ab81aa2ae9c22fd7f1c8c6c81478226fca2c9bd98e0ffa56ae01923f9db713321c7034321588ab9194f26218ac34a1c84091a846d38208cfaca0719c731c334e363e2041d66194ac211164c3f6622835939d0f8c88819c3e3fa4e222865438f9311ee22b1f1b05f298704e3fd21c5fd0c9a81d355c84a1822650a467c9872b5d05)
(br 175
(br 144
(k 7 12 0x678f3d8197a46637563290259c3ae9b8ca3bed7493578f02fd033265f9650646e8ca3ec360dc98f86721d3ecc65195ddf2915e1bab0af69abc903657710c9711bab27c8320f042ca4941df0948a24cfabe81578f011d41d306bec91be10be37113d592363e0f2daca8b0f6ca32418dd791666812f3660520eca33265a00f038b750af8f5f12207af01ecfb1fc91ba7)
(k 8 14 0x68dd5c0753a2826ae813e53574355c20d7c36afc48d9b6359c966038cee8ca1b6d93457b06c370d96840df894642cdf8ffa895d36c8d5c45a71f0e202106bf1201202e138b681a46f636c8c36e0d9247565a361182d11b30228a33260331202ae06c64036adb6361e0360eb2d603d04078ff40f0923010ed0901a71fb721c2d410ba9a1a03e32530a118643d8b08322215940923690344185191f0476e5a0c823094d0ef690cc5d3bd80839124ae66ca35c58d6ba196b5de891b07ad624808b41ba71945af))
(br 161
(k 7 11 0xae3e060d01fea288a1b5e04f916818ff41b1d5c434008685a066a0a2f908220e48281b450494f4182818484105082368a3fdbf0410507c0fedf95f88af0464c64719d8ad333df88da28052bed0416a285f64bd828d818398e450448cdfa2d780e8c80d3a6a1480c1c8f169bc932eeb8de063fd053d)
(br 144
(k 7 12 0xd449b2852dd229946622ce0560f2614853ba126be7a024501d9444641e64d24011581f07291101c2b35758b06f5e821d40d17cf56404670ceb2ca8722d0eea5221d9cad743aaea4c07174f4213a812da00452e22ff835f1b)
(br 132
(k 8 15 0x2e92801c4808230d316caf65756008330b4e0f6038b2b0a56b01c5808291985bf03e0564d37dc3e5122083792235f7bab1ee9c2f91ecae3dc4dfc196e0081b030ea6ec97b2bab1d49401228f70b4e094b45f21ac041b0de141a648dcbef6563a9283abd83606020cc2d3de845018080d8c95c2df9a8298529452f8bd84e1296819827aa046614ac1c06e4875875d0a4232d4167)
(k 6 13 0x1141cc98474ef6168ac250b22095aedfab8374e3e38800d58b48a326adc5c2da008b48c6c08e24055c05b177a831e80822038da2c9956ef0957d9222b5803f26fc8c0401a71fb7)))))))
(br 63
(br 168
(br 108
(k 8 12 0x5c17096503842dbb1d2435808d69e079ae0c2485072301feb2a683148c04240f220a55412070f07fa12a7fabe1089fb22316f4b012ca00494cb73806160a53c6a4a0a1ba288d982e0b9a818a794c2818c294838022285b8ba780ac817012f31c0a0b8c614a431da45c4b1893868ff464c74282d59023bb1285d646417b30d0bc175184f37eddac817191fe8252707818082fa5e38224905298b)
(br 132
(k 8 12 0x901aca82068040d650d49414c283401c54919132ca4282757248680a58070ae7242049665e31f74b750038b0101fda480852178a4055c04a5a686844ccdc80d030114c2918276b808188c94852149bfc0fb010d0047529050178486b16ca028a00c040d29855d04dab2303f4e00a1485ab53bec48ba8b05afa5bd596e4f977a59281e0680a0b4867fb45d300fab539fed138a8207c5a488b0b229014b3fd89a4588c0480a583c375c71269162322c12960f0d0fdab91623c933)
(br 100
(k 7 12 0xa617428750399814c2c486e7b1fe8be38220e8f9660733450430fd80e0652c8f47946511841c501296461fb08f45a4066961b8e02c0dac0d297b08c194e4228a2321062e76507f82e07f89e119089444dd397d53091593881823064dfa6208d1f67d09c4642961b32ae19494723281fe9bba83fc0e848440e66328caa6138445765992105)
(br 136
(k 7 11 0xc412f2c7939237d5712c1d753244477a240400d2c055cc924b745fe39c91600874252d1c8c841080c93ef45e02a62215c0ff4052464c421031011fe8c89f16462e25802ae45802964a458ea3ab88412dd34b21116921100312574b1f0929662074d21200c58fa084355c5ff95f1d2c6bc92333)
(k 7 11 0xd38752c03464e318a5ab803825b3f707fa98f22ccbc9652c921051102c0b57ca158ea7021c116e39984b8b0cc3347d8092f044320e428663fb4b7d0bc854b210fd84b1122c67455c31038c73300c910d574b9923)))))
(br 154
(br 108
(k 8 12 0x1e46597c82eb811cccbe7043b5c9321aae089945d259fec3e10cec71044175c111fdb133ee17d3f6ac4b8063b3fd829ae006cbaf1eaeab00a72313717fc0982009b87148872a7838e2e0474ee22b98e3f1e1287f2bf3907d5308c4247bece85302ae220235fd9cabb1dec190e4ba4a1c8792d9d0768f2d8111314f26283b282af80e3b044dc8b10c6e3217c86e4c94f089a762686401d95f5ce04ed8891ab81f38df8971e14ccd383919c7852f60bb843f999c7d1)
(k 8 12 0x32f705fed18157038b3ed5c8fee2b81f7d064857c19479d375d21d8a59243020a0db4b0ce8ab85e2b0871cc51881fcce8880fe67444851c138663c337b023f6c7f28e6dafce8d70222ae3e46046648fe51e7211470563f908ab811192562e8e0125e088641d0c278b9928e56aef6032f086e8abcc98e17b8b1e7b1933a220890a38074bc240e860451da256ae3e07fd6d8857c8e869912302472b055d))
(br 175
(br 132
(k 7 12 0x4ed6ba1ac246b27244f26b0ea086b2084d9b280e00816b59a4064c358ce9a8e0dc9092091827038bf6d607fa4e069ac41010969005431fe824094103c8841350a6144109b34b01409138b2ca020a596ce2c2c9a882298508a8629164347fa1ec0402b294c5852850719)
(br 136
(k 7 12 0x2b816afc721242db4706b27a0c24064c0d7dcb2048d49446cc0d23a1246822b90a024055f3020095c06c495c7f4420c248c0a0463e02ae358021f26be019221184a682276c4246120203ec484909196a3a588e1ac4514851f00fec5c44923fd0119)
(br 144
(k 7 13 0x1920fab8c907f81124b275df4d7571347d1742d93a7eabecdc2924b255f30205a3e2b895b76cc9213a8411380ae80217e8a7010e4f20717e8b3ad57c93fc79039684a4903e740892ed849a7ea3ee042529efd0a3512407652d0a54e53938527624969fec00c5cebe94e971690c9af8214b13a7123d4cdd9206566a60ff1088841015d47)
(k 7 10 0xc911214c967db4701fe33035ec016d832a62063c3453c64d68ff4b1157062c78476cbd00a995af68e047943300445a4348fe42cb488829077553104520139183a1a3b5bdabae801108f612c71bfc50a4447d7c00a99ec1985223ea08b86047f455c11001d1115314fa22fc457c7c017b4593))))
(k 8 11 0x3584bc53a8822b817c4779e02ce8184847051ac4fb2b0820a6b03e4fb2b7b09f66b4500a13ededbc1f57d5e0a526b3b04e0788ab8ba8a08cba4e2d0895808afa5922ba0a060e0284fb014a45d31c64af4159bf00e3b2911c05af594b04493016bd2c8213865765c498c975149114e966b2700b220e0075f054b6f031fe9320cd780a066bcc40144464d45f207fa47051041e19af971c209e4cbafa105c484140a6655f448e2651fd8307fab20ff41e0975af4b0d))))
(br 56
(br 168
(br 108
(k 7 11 0xd5db8afab050036e6f8290a09c8ede9c1c8da280d0974e036e1c4231629dc52c14957c5b916fd4e006dd2c0974e036e53a2c1801b7258917e4502b28451117e8a05651969611015949ca7177d00aca194141fa32a2f39b9320ed34028a08ccd270107fa9b4e16329161903276a701a1247060c9ade823790782e320e0ccff63710227835f4bc7)
(br 132
(k 7 12 0x141c3565411ac8a0296a9c358b54e924f9004ca22a4c48d79316025940355d9504210ae1a2e3262025945f10669012f35c5ba802192141c0292f6fe9ec355c2909c06140092a2b2ae84d0d020c8882d25e120f6de2c04b91484e19018523)
(br 100
(k 7 9 0x65450978e662048c139184445657d03a9666ae2284b2102c96678e1952c4a25c48034b43045651d2080084a591b4ab8f80b12f1c6c663281c7a03fbe34893a581193a590827037d409234b335799)
(k 8 12 0x45a48925763a5863c592ccc24c582ba82bdb8b888050b05f1c6c05f7eea1142d92220a1252cea6488db80752dd4496488828494b03a96ea2b88dbb890882a7042558b3fd94e53c495d2c4b3e8844453858073306bba03a6bba6fd65c71b1f0171925ab849410022e3208e9242334bb73129c091ae0c19bf03e393a22c3fd0ba700efa12c857cf614c2e383203f3021399a5ab8f98e04e0e0184a5abcc80e25848496e902968e25ab909163e81f069629c2724cc1918f7e3d8b17b723))))
(br 161
(br 85
(k 7 10 0x15a642383a5eae2b1f24c1b1f0531c57df828d6f1178e80ab62243fa4115f7e57c4b595bd80a04ebaae051d3d07b47326bcac2bd75ac1e08e964f22ae01fcc0c9a58f605998d828180ad95b42218c98c83581094cc3697f44881f19226a2947d5ed64eba1ac3fd00c246b01c0ef80b2dc303581c093fc033b15b5e5af600c14761a9266df32d331b45)
(k 8 11 0x4e1685a822e83a964e044ba0ea9d2c9c0c2f02227fabe4492d190051d4b273d3500af205c932232258455bf10bdae7a0325fc627f83119f1910452ff11ebc8785d38cd52c4781f6d2228175cc7ed19271fe84503069e23246d148327bd84e4f229d83240466360a077e33fde253bd840bd8e9d8821a01e13c891ab85fa70e8281a580b572288a04e3aaebaf6538e2023b646beae2e94e368a3e0751482b30d803010691d78a74b0d23fd3240c6c1b41052f09))
(br 144
(k 6 8 0x47f108afac95f0333a45710f8ca03845c42b1f1b01e0b606cc2bc08c88800ca43c292b814b0452d1e4ec4407651b93)
(k 8 13 0x5af23b1b8022b570321360d12362e01e36fa08379eb91affc7f2678e639e207fa02b95fbf0063e9c0ed1f740b80ebf8e0ba39183604866462b93b4a2408a38114740ab95aebd98e458270f4ba718fa6890423a56ba01c754e2a83fc65a329cec6c6b1763a0e37f422ff2b004428dc446183bd95ab833c10c881331093e380480e080084a5903164f4e463e2448cba48832652fc6d14713041a05aafbdfc345a11358e2e61a9d8e3f993558dc71076320ce781a532605277a2ba339ec0d29235799))))
(br 154
(br 49
(br 108
(k 6 11 0x14e598675c050481366060b40e1279114647fa0ff56602709d5fbae5b2f1fe8ca685e29cbc7fa2b8c191a7030119ca7032b011795dc5976323c82b19430729)
(br 100
(k 8 12 0x430195f17c71b0943908ed88fd0af548501172447117658da38270c8fe4261a8ac455c349986c8a08c3672158ba385cf89583297848320e86aef6218ac00303962208d9622420c72c6d1c01a182256ae02b3fdb882369c133c71f000afef6dc2131b012269985c4f1c030cbc3e2af322e53419c3948525b0a4911feeb80d0c672e40cac48eb8826dc0852421fd0980704eb8660636067c65207879905)
(k 8 12 0xa1053660c594655c0663c4b3338f48dd4cf09961f57d974c842b1f051161fe808711af04cf1c2b470341883fc4cf6069985617ed16196b115702f8e032ca52010914b0d0357992308b1ed308bbae201ce4a7175317a07c71369c8c6b10d141546a6933c10ce38d6c7008669c7cc1709a22631f049b4e298fa26508ce9bc28b32194cc4d0900c8a17fcaa0921e114666e21f051b)))
(br 108
(k 8 13 0x1c6ccc992f9324233651d23371083711b3daf9120cce86a9a262e19c2427072309c2d0f21865812f95811192646de44d3b1ba285f388c1331fbf0e4671e018463fd1bcc800c049d2c190d8b8024057c014fc96ce4710053f25b330b9189d38721943e4781fe1363c8c3f3a266298bf6599210f6564d23dc408cac457e055c6f139a68f1b037a68f0a48444791e41c42ca09676292113a760973a5d5f29812505)
(br 100
(k 7 11 0x4d1c1109ab8862b042228e09ab8c117e464e678e3e2244c3e450562e8e02496074302251a44ca4fe24d2b577b02985002668a263701c244944c292165579900ff63e1ca42584a687147f80fddf07613ba06c74ffa04894671e8607f7c87039bf3ba6e8ca01939bed9f6439ff4ac110d837b60380313279104d1e8a067c65207879905)
(k 7 10 0x535717c09656484d4506675c469958f828cb1089906f66881ec09ff4840562ff3fe90ab88883c75388fbc900127a74b330ae9732461e4074fc91915561348303e39189826d39144e6421b583a5619809211ae08671c049098e6619a71f2e5be17c82d33031bc1237efce8121d9bb4666e2076678e2b1f051b))))
(br 115
(k 7 13 0x39784e1a21c4e5fbd80117c9c65d643cac9e8324389d64340ca2802d3324b414bc5902433872f1124587138683eda40480a0ef21748a4e0c9e5dfe9d01e478c00aba4e320c86de40506c8abf75c0503fcf6450bec94b828ba03c9a2978356ca7115ac015042405079103)
(br 85
(k 6 10 0x32820adec2d04a2b582dab83c94ad82bd8820eb5a29786bd70e9d832174d61ff1d3d027f109c3faf608a4eba1397f5ac050146c054b1d0455d25174362ea281b2d7b059103)
(k 7 12 0x7f4598194c389c2f6b820a2978e8362b138af13fcaf17c8b8746448865a40d8c8eac82baf410d023ca029781d074ac3fa0e94e1d592f870a72fb3270bc659141033505ad70e83a0fbe508a36f23243bca1a0368a0d82978228dc88743504690e8edac047c6bfd2f14e5e6b6900aba3a00a0fbe5014becc5d118af322082882a71b910309))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch580 : ClosedState 0 238 (0x20028c000000000000000000000000000, 0x25c7410000000000000000000000000000) :=
(br 138
(br 140
(br 154
(k 7 14 0x7194ef6a0f5be7c6b00f726894bc97683038527a1e40b440845f2f2334c8ed3fbce8b286e07948087c641e8491e5fd14e814afc9ccda8295ca782923c053c333ff979e6c90f9ecf888bf0a5eda40dfa3d5f299906617879f5d)
(br 160
(k 7 11 0x16c1359fe52aa062f2530a066bce40338f5237f427a905ed4c45a98889985b789c8b55b05a1fb295500fef5de6e408bc94c2b2df87aac9e8b50cdcc290a2ff867faa8b50cbcc2b294e880cd189cc427111f13432269ac272902f0fc8ed37ebbfca47f6d2288a207b46524eca10227693d017271be43d67cb4948c86508e480ff138bc3ac85f8c57c593d29995d)
(k 7 12 0x1f0097a05af2237e1b84fb8dfad98dc8533bd7cc413d193e3227c64de2d59405337911bf29033d32c8ba7cbd1483325f50f30a0dc043fea320de74cb521ca1452098338a2d44cc43feb7e0b93e19d71bb88893e04ef2788788d4e484e059ed87690132452d613835f960482affed2d8176502ecb0287017e9c948548bf4d7bf59172769195d3d)))
(br 98
(k 8 12 0x5206258f87e4059bce8f51f072963885c799810df8dee29623d92358da521f9030063721f25c404993694e74193bacfd0a592af9810e242cb5f1e4216ee4c38f8882828888c85fd07da4aa569dc19a781f33db29e7044288884d33db0453c7c355a5226633c0837ad0df6ee1ff40153334f05c90bc3ae814f8a23c3f2723371310f3990b0e5c437d864c4370e20203a7bb4b0f1ba7a10988210508f9105394b6f93)
(br 154
(br 100
(k 6 11 0xcad6268a5a400ccbdf724254444208f829277b6505e1f6421f156e6605fc54b27250645f511119cef290ec09fbd72be5272416599)
(k 8 13 0x3214243c20b9bfaa76a23ccc8fe938825c7b59347cd900d3a01533247edc43a580317f83fa5f43908e98f710023232bdc2921b553991102d0f1100e776500181198780a41d974403322232044a733e123d6e538cb33ae275e54e1fd2100222650791132f08cbaeaf90f222650fec08ca19764457c0a6643f94ec8387a4d14bc9434fa36a065764c8724efabe0cdc46f23dc4e414b6594320fa2538520a17e9e648429002298f01f143c03af8269cc89963f6462e68ca0f32214b90171a7814b93))
(br 168
(br 63
(k 8 12 0x1746f4b4584b0049903110500edc0a402621a148040ea40d0dc0341010f601938dfbe63b5edb42f93ee14a5755f63685abeb68694b211122c0119b7029753c564344100444014b03a9065b26b00682019b808348cc2834365f49c0ca57412c5d212985006521b5e1fb0321a06805176e034ca32149352ebc258181c0d19a922c329c85c657744850b2050301614a45b96a64688d2ba3268a89484ba94d0dd7)
(br 70
(k 6 9 0xfa208ea8fbbf1052c388899225e3ae82825ec85d2717484a61425865595d4d01f925d290d0b516bc18c791223c0c043464808f8b57507c32b5112db7)
(k 8 11 0x19d4887335b988648799506bc0fa32524e875d0c56a410cb0ebaaa20d926264d78336e2e0f6ca19af21c975209d6409deca5a420b2a1f6575b45b8087c109c6652d6a5a96a6d07e96bc21fa9192d21b8a49cc9870cae88865af03edcb70036e2232002636f6a148521a3d9140d5577e83ec93d917d42081d144187e4807fe0c1f929008881d4852ed34872036ed043dc18d44e2e5565013ccda4eb0792002d29e2f0e009ec832653c0c390d115d51)))
(br 77
(br 175
(k 7 9 0x49d466205b465034464c4703402236f6a364036e14996bd04390021ae2245644101b71907c0d3dbd4e43397e443bffdb55429192a60206034b4412844f11c901b7a90d4c90901a5201410523b7f1a9b21222148446429002d3926aa0c014f17875d)
(k 8 13 0x57aba4cc181c388caa4afc903e020f877337e009aae86854968697a0703450b92d0d011c9bd6a8d4874f01b71da5a6b1eb9213e1d74a59c16e7fb045fed64c93298223f525d0520ca3ed740cae828c95d1f1062219046d4bb26be01e1b72030f65203556e4410883cb507035f00f26190641f525dd10fc81a22a980664ae8f8320a07866dc840338ef6ba0685a5ea980db8b80e0d49d742ac18060345cfebaca1a8524a0e820ccba1a335e1fb))
(k 8 13 0x524eba2ea450401884be14a38349c442bd340364b58485786a68a7036b274b1e62c7b2d4034b6b16f641c2ead91414c5c06dc08db8e29a010f6695d290d19365122288abe088674401e452c693cc58070d19719303981048320e9607ce296ea0077e5a06e3f7e01b8c78886e1b9ff40ce690625741416a28752d0daf2e4d623d6c41030f80893b52db710fd27f6fc113aed8ba2eb8c98196323f7e220d252320c889cf0eba0a035742d45af01fb95b03eb6d60f808b5113dc3eaf752db7df77))))))
(br 108
(br 134
(br 142
(k 8 13 0x18c1e0a2d37a6f192dd8ed74a02d32861788113e624b216fc30104327192c886e25b93ed200f1de9540a8c92c999f6fa5ef1066203cc62cc731ed4288df9c289fd7e0cc47701c5f1b98f38a8c8fe0aa5ff1b988782ff8e46662df3e078a51903c1f7c6086bd19276910c02fe4288652809cb7a589812df40f21994d2642fd8502c0b4f78a184f78a19ac4293896afd086850fec9f8c1a4e52c62219ab78cd2eb84ca5b783c09cfb886f9f0b2de079bec6f214b0504ff3783cd6964e012a26fa1b503)
(br 136
(k 6 12 0x265350a31c4c160fb1d280582e42ed49fa04c076b077e122176a1a7040b065e12462f544976f04cc4640f8b01)
(k 8 10 0x1de5f1176a6e17dc404dc664952c17dc52c4ca592cb82701e4443043773e1e3c645bd2c1413002de339f033199f0cd160916f13011977970916f9f069d909007b219270241180c8b789a5c297e118c7c12699898332325c5fe2afd0cc813194f817808991bb86bc78cdc45f0cd1f9010cf1c4c50b89342ec8c842a003b3d24abf329631b1417e774cc72998f5c7f2004015f1bb898e3cbf0bc8fca58084b9dc713390b)))
(br 140
(br 154
(br 158
(k 6 10 0x2e3cda88c45947700790d7df48c240860e321e41ed499231165d117c9f022fa3617d707b7243239d0ee860bc1bd7430745)
(br 183
(k 7 15 0xbf689493e27c5da2bfdb5021da843061e81f720f4456a86fa463e87983b50f70646ca0baedf83203844eeca5d08c4a21da84e886193a1a28f11edc8ee0fa122246873abe047725dbf03d6f431bee674142905fe1799a18f1bfb94d)
(k 8 12 0x344a414cc82183ee0c4e0f79c7f8311230e71187e9ecdd7c5c9fc65344316b562e0cd323cda888b7e95d1742eaf8be466731e5c9b833d114a4eba53a632804c197808be1dc6c7c0fdc8455f430709b7e2fea0ee363e09f7724dbf00c78110063c2f7b5f375b03d0d6d63c8b34464a57fa0bfc6e675ca689fbf2ded4b519de4b903df5be731e0f22219e047a731e993717e220106499275d2904fd2f0520e6dd8a2ffbf832ec1f793d235fed)))
(br 142
(k 6 10 0x3c50c0857c04e68de1ad804fa8e50cf40a8cab21e35d64c309ad85b9aebf5ac759a51900a8cc6437ebe631c64e50c1c54bb8a63bd4b285d7b033d3522e9dc5f39131537)
(k 8 12 0xa49f07fde27a4fc290a2d8a4789b9e83d6f20c6617bc8503fe0cc2af8bd4fe9b85217c6fea267d43fe7a2646614965c442914ad71725cdc5b35e5ca464ce3586981037396927193d5d09c85ab01b33ab2a423ab83ef1b83701390beef638b8a3147026f933e4645f2afbd8e4e520a8722f913da6990f939baebd8017b0f8b2990f9320091bd85b071ed321f235f833bd4a00bdd69324a0f85c0f2e00fb63623276b4d14e92968ba01c7b7)))
(br 142
(br 162
(k 7 14 0x17d4a5307d5e299cdf82ac53b85b43390bc8616937447c0ce8a954c1fd0d2ebea40107ec5e0b7b002061fd242f8100c8a9796beaf825a496d7829520a93f407e91fe03f9d971409d379cc40270af381d1fe971ce32cbba4fd0c5bb525d843e727c5770869a12cbe313fe817eaf49f17c98862968ff01176274bc73913)
(k 7 11 0x78d635b396e287142c05d08dfb329b822689a5f211346d6c078e492b27a1dc4e9ff0193504be8e4050b249e89fb09f8fc50c510542d0502a5ab21e5682c1305ccb1c64c7788e45a96a48360696a07321e49fe0dbb8771bf32496fa826af02c4886d9403a914a4e33e7320586f1bf307f914b492dd74307))
(br 136
(br 154
(k 7 11 0x1324c81a740f17808d32d01e09b92d407648399bf18e44a6e998e99266e5b20e5cb1ced991721bb24d23f5133da27666e45d02f3389194dd703c024482e02324cb66d409004012f4f3380dd90723045763c4d6c99e0348f641c2ddccb89ad92f3b)
(k 8 11 0xf8b6019703b0fec15e46b13e4f591596c96805009189c0e0283402324487c192d1343419017f2f0065ac731c9d2d0d1064f23010b5321357c5f89274b4342301df13a5a268b43413c645c0796a248c04bd448b0340232419245a41c480f8e4600d124d168684923010ba320391e3a8802164048312ecd596a33ed7c233ca4968bf170380a41b48648e25dc4eaf8ba0160c8e2407c7c513))
(k 6 9 0x4b0a574144480c5a0a134340bbeee17434232e82b1d442e868290304a32ba0a12d771c12dbc1fc9d7464a44bd985130ba1a5fa243b8cb5d74970be4975f08e240c143dc743)))))
(br 98
(br 140
(br 142
(k 7 10 0x25c91b11e8e23d68cc1906455d7790321308672b662820956c5b92361e094489c8c86eb60667232b513316f38418a08f8dc1bc3a94411c8e39236b613554ba12872324d266d4c44c552d15)
(k 8 13 0x7c5208a74b41065e645da514f683e1361d756c18b24370dc19bc87fe5c47d41be74371f1103f27c44b8dfde19223ca2fed01710330eba7a0dc3f860237e662daedc8998317e97113310e32ba521bf3da2a51bee438b7e18de1eb88116fb90e2df87de030a07f2991b0ba7ae22e8c9320f99a683e325bfe0f9988c6e5e14b3837d70cdbcf444005b94ffbbe3811df829063d111f30cb92f01077c91185e1d756c0ce36aa33d130c5e8b3842f5f3d0103fe9ea0c447c054461c17195ded0ee36324448b239d2d0b))
(k 8 12 0x31efc471304c0c5a818026e2024206960b990df3a03e932e085bd2c5f0847c259761f7f922783aaf908cd2dc48c970032237cba58d571258032f922a060a6480c29c3c0e042a93f4f225d3879809ac0c91629224fd2dc98712fe60044fd1e83f52e923798b22006034f02961ae1c010fc9130821e4d1223235c65e491508e1195187a09891e4121ddc1ad561f241431019310f032622a824383f247c6c428726e2a0281996c06026b05c9875d45))
(br 88
(br 140
(br 158
(k 7 10 0xf0aafaf237899cd09592faf22fd1b36c08506f3a21637b506f921e6144c8d8de41bcda85e88198517e82302f7c5c108f3c20bfeac2ed6fd9414c2803c8c8726dc7c2f0bcb5430b1da1ece087ae6f0b3d9d)
(k 8 12 0x1fc3614add0a665b81fd80bd90a1b0a50ab733ef8312803dc724f51c99054cc290b5790beb95252bf060a7cc23efd43fe5d42adc9441884fbbe71c99717439150e3dabd175a8ba01851a4652fcb4497017b3702f907c8dec1fb704c331704c6c1304c5c1e53e646e0fbcb72505d8f3d05edcf781e5e036e8e1896ace079ac5d593d08decdc192196a2feccc0ca1ae823475ab2df80e0d83317f91c19727a3e618860f2f010b5b))
(k 8 12 0x7c1f97004bc137d47c6c83cbc042c004074751df1acc947809796ad711e025e97364d60e16060fa74165a53c0464c3828021f00e0609e46021f8304721b50951df16a46248f809b50cbf80aa109e023211cc9050fc83e0082c1d483cc191daa8978995ace86721531324ebcda9185968b52882d4c2ec19448e1785dc801dc85817f81a3b596ad10f808cbf642d753405a98668b5a825058ffeba2f1e03fb5324a0eac164604f1199d5a882f240403e2c373a29b245ac191809921b1f2d13))
(br 83
(br 163
(k 7 12 0x41898d5bf03858491db80199035bfa19186e53a28a828860a6140aee2449c11efa6e4e8a489226e0a2b5e960634e4657a5824d391876074b430036e57a282108ebc150c25c169c03efb4e960f45137708b42062f74eb723511dc622b524c91445151b)
(k 7 12 0xd80177a90040cbf898461b0bb708c4188f453125028d8074502c0b0916e6202460580e8acb6a2b483116b5a4c443376441c658c0caf61ece8d9dd8c4b5482495566a40d4aac70636f210c3d5928696a402cf7f583631b07451066a831bcdfc18481c8c231902fc191bb846c7522986993ab3ae4fd02e0491fa88a9dd783631bb72d))
(br 153
(br 78
(k 8 11 0x17f808b4008cbf9798e05e12461a57465fc5d2fd9f618e035633f1efdc423175dec71906791dfe3908bfddc4c136fc4ca60081a46c3ddd161a69a36b509bf230694d4f6cae858c97b32408d35047b5bda8480c89ad71c5bd58599df807f6d6136a10c241b8df32204b9433ac96e57d97a7b4c3a6813c8da5fc428f1430bbf91195d05ebe5e9b84a830bcbd59ef1654a03cbee51c5c8231359bfc7b7071432f0b0163)
(k 8 11 0x772a407dcc8a8084543ea4ba01c541e454b4bc0b25be6b507131bd915a155d05ef2360bdaef2c98708f79648d82b521e03c4c160f38618ac898aa0a68d643a681b1f2d0361f2eec90e9a7f2f08242335a8331b46dc427f46c7c875d773f8996a07d34076b1b2e85db97e1f1483e8b2eb587b22cc8594579054240fbcb24e7062d392bb0e9a2a6fc0582862674d1f0f31b2d05fd1b2519237a919cc92f1b4d450f63))
(k 7 12 0x18e33b1d243bf437e8bded3a360d82ddc2743ea4038fa13a29d1bc9630643b81d428204dde2d6aea156e2af7713a1a2f54c049d2751c71012f2bc8e2980efa898ea4324c9716d57bb93ac6361a40b18da46c41bcda8480bc53f945241a56a19ab18ea60c008fe4c60b2d2029e5586c893771c890b1383bf1129d0d016260fec6917fd5809793a89677723b7)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch616 : ClosedState 0 238 (0x20020c400000000000000000000000000, 0x25c7490000000000000000000000000000) :=
(br 136
(br 113
(br 89
(k 6 10 0x612c341b3d5507f0223ff9edded9064b314ee7a4246125d9625b03f21a060e00fc18277cbc230b2d0c3111f6367)
(br 87
(k 6 10 0xe0b6223b181fcb00313210f9981f55a94b0061eb5aa8b1031d4578a7e6060a116b0707d3d6303491037707547244040ec4d46c6b205220627dd9760f425ac6b030723)
(br 85
(k 7 10 0xb82d0cec47cad19b6a595e40aec4fb64480eb4036bf3e20280b7e338fa781b12664604a2ead4702c76036702ebe590c62e22055b1961623b18120b9a99777627a06b562ec70d6c43574670cd4446750065ab10061f93fc868448187fc01a887e433162061ff02c3f3e6339fe414cb0ce3e45791111c0b1d80d9c77166c4f4638eacb89b10d351b)
(k 8 13 0x507f76c4a26b5231919c60f81f08e584486d8ba909aa582e4f1ac7ff279e83d6b05ec4a232c84cb37f9d794d40b67196420c57d7f217503e5eb11d41abab2c8415dc7cdb44ccd2c40aec14bb270144d02bed78d606b380b768128d764fb631ac41da8fca061b28e06d653e44d15c8e5bcacf020c1472f6b05a761786b3bf89e6a89c0369354ffe34a79e8752d67bb2100d57579783d05b11dc11f6421a4fd259766b4f13332309))))
(br 138
(br 119
(k 7 12 0xbc25161381647b903cb4750460a47596b03009caa7b5c16cab3f484111b4229609c4f69952307da2c1aa425e463846aecb890a5a2c110477cd97135030117a09c1681f6d2125e4604a5ca90423fdd43548cbc0496a5ca8962d01c444b4a93ec81c2823345a401918780f553941d64b470998aba22edfcaa3e0917f2083ac81dc80375010d)
(br 154
(k 6 10 0x85427f14c5c175d0b90903b58665a462548c0f6553c04791740923956b003ec04b65e120707f211a58d40e060248c232ee285e29b585595b94f3dd911)
(k 8 15 0x470602375d434d59196811b887c044b021dd0852c1fd82c1919688201383ede2fa42908491ca8eaa911878088b57d6f645f16808e54240e068ed6fe5e044957981c22da9608ae81a0721c0533830093d790129fd21112301f7500b06465a06e384612db5bfa118469613b68722e0fb01770d606096119796ca807b30a164b435fc4c63b3972010d0b6d600d06221b41d0447232d1526a0d01df0020631ee4021a260a91f11ad841b90d2d02347036b0341422243aa4f09012f51)))
(br 88
(br 158
(br 96
(k 6 12 0x29812251c48a05fe10a982c25f5e412a3f43d8c353c8d94ab690af2126c9e41c090fb1059030704212010b48096c26553c6a13ccc1cbc816751)
(k 8 13 0x7d0a21a93be8f80618c9df51c8431a38b8163ee83ab6d330b11f5f1c4fa1347214b12a4ea542404e9b7fdf41e851d31e9784af8ce2a4bcce12a5e126797cbe90a2584af8f86a847df3847d8bfd2c0a12fe5e1331a385158be8205fcbc161ed8be8285f90ffefa26334ffce4084f0903bf92a4d01ccef3aafa02c1d59991822bcb18076d1150af3621aaa49533a7819fb8f98c0b210951a1))
(br 168
(k 7 11 0x1fed154c5305239084acb17094cb2c4bf229544ff6a603413ef65406c6ac07128954f364d60f9616660393dd5014251c27dda140209ea61a1967aa60a10b2a9e036201a9e3d0903859991833d904ad582d3ccc4721014b00401c0dac35438caa7849780a88df5329404530bb104a0be5e3d093945631b)
(k 7 10 0x1c1a6713401512f1862557dc46cc31f19c12c79ea3b18d9007dd5f62549e5e0fa58d60fea4ab64d67a1602ff2ca3b582cb4c0bfd677d1dac059452f35d5015103d47b912a6a02028a22e4172f4c47d94ab5859720d07b720a07a6aa6050100783dc8287a021614c59a905051e153a145b103)))
(k 8 12 0x5390a5a3e0341d440b4157c10ba9751c4d538332e46c7cb5dcab01a545903f565a82a25e0d2ba662e80eda03a88d87f4b2e89625be90e4b3fd9986c844c28d081f00c874ca6361340e2524e9ae859425d01c2561f25ed2079ca2c6d8c31d08d70e31878345eafc16262ea39085d674d0175601804ba8e4a3deac26094536d8b1124a74842e9d8b6c5820d8b6d0d5998530f0c61e8e418db6263a1a905158bff6ac2387ee9bae9532c4a2da0fa13a29d631b2d17))))
(br 142
(br 88
(br 140
(k 8 11 0xac276996c575223c2c7fb3e8aa6742d4826674fa390842b144a5a164ac5a3e0ab76353d4289d4826c36a92b0a1691e6ecf3e2a21fe2141bc9066e83e9e2149fe55157d6d19c708f426556c8501d9cac146947a126d9f41c3c9edd87909671da10790ac51cf0ffb3878558502bd5cf67871c25ec33387d15128e12f03d2a7a72260435f7911f70f97d0436b08654bda420e54bccf9e5a120c32d0fbc85a1f0d78a270f97d144cb19c3fe8579cf071b)
(br 144
(k 8 12 0x87099e833130d1953e017f8f8183d481204f1aec0d09c3e0903351d4305d09298f37b590300ff34ccd7b3b070037b3b09436b0ec387056d9d34298996c6b979ea14218980fbbb2c8684ab489e15aa09c3f66a3841f64904ff43146541e4212060201d4a8487f090fd3211a6863e1519abe5301fe19df4847c27f894677287ed0a533547c56a48712a7a0f81aa84397cac281e0fc3b3cf8cf13f0fd03e103e12a997fcbf2748218f1f0cc1321537d0fa5e0961fbc21f5f1b2d)
(br 104
(k 8 13 0x43d310c7f20bc86baae1c44edb421689c2b3715054158a1070343470591e83a1802a242d8aba9851871449c0a24e4213945f57423818f50a03a15f54d5c0aa3507f8ec2b0d7641f144aba0af8c36be9a8db764ff01c37ef98aa628387ed0a5ff151301ff67055542b07b760da5afff0dafa4fd7f5707d6db128d0825fbb206862d09fa562a0e04303cb3cd88339096a8c384315b0c7928ac9a8da13056b28e1e90dd9b22c41bfcfa2ff69212d2c4b1354305435b12b03271f)
(br 100
(k 8 14 0x1621ab8861b1c81b27cedb68366fc8661601895095b155109c018e8483a0e849e80da07940d6200f6c741c674d04a7fd1a3b615d32b1f0dbd323908b1d3330d8e11b34c19e587fdd3b103797b23e27c751c0c0e8f8dc1d472b0c30b3fd85e8e042392ffa88d8a20be5b4358481f2c1b212da4901f96d28c0be86b512ff9fec0d29edafae713f2c72252fc9980d034243ea225151301c137f1fc4209beb28dae79f0026621515753)
(k 7 11 0xc5150954fd803d9e5150f22a0eda1e4543c130392a7605b386df36d8dadb37fa940d449f0ac3c9b4553e5a1582a5b0f97d1aa2a0ea885b513ff81683bfe45127e82d5b097dcf30c851ecab48a26ca193ea12d1a40e0f2b031f)))))
(br 98
(br 132
(k 8 14 0x2533a32b015ac2a99a080d8140c42828021a26822a02507f8020a060941fe09f8a27e909fecd51fec0d17e41fe6ae297fc253713151542a03fe8e55251b0561a0353da4a37394e4b14c96304aefc4b133fd97fcae422153c1ff22c0d0ff8854f07fcbfe5f9569299c38389082a07fc1ff1e5d94eaa2ec862c4cc40ff8d903551b0f001d5031b4fa5192cfa25ab909aa2a0680695850da57160ff1300602150503fe158566797f40f8c06958aab215e1d183a0086856aa8bbb3327)
(k 8 12 0xfa2ad68d52fe81867bf07f4389380ff9387f40e043d4283ece338ceaf95b040b4a587fcb135aa8d7aa070e0060200c287fc106c61754f342a9d544c04d1d5a1e05695851304ce4558c55354a20b5aa0a0acbf26a97fc2b17fc847d55040f9881a1ff0b2df619e818f88f81aa87807c3fe8e4a19c5467aa0a92a6b213192a3eab0e360d60b16150421503fc4c0af47ce1ebe8997615d18f99807fc0c04149c1509837fe3df412207ba53214914cb65881d68280bf21fb428984e2b908fa991235c780601530533875d))
(br 113
(k 8 14 0x9c42af0b11f3303113c502f1f55b187010898063f626a4e1776263551549cf31383d082881aa9760e31b387d4851021590d7f35014fa3687b02a1abed8391302908481333026667f915efadb249b67f6d568c5a93335066da4a0ac369aacbf9380981b58ca254305075d0510ffb38b21443f206aa0ac0c0c5a434066a14f8a6a6b1440d561c288181333006667f9050a606050a2665be61b4f38a5135071b)
(br 138
(k 7 11 0x22c62035b41b44cadfd2c1b4f626af33144351e6060efeca188789a18856fe2601f7f0307430622604d5955871549c7ec52c15544474380fce21cb49ff623e13859b15553a1a9002b176cfaca1626a88036a4cc1c6b164ad95fc06a86f6136508ed9159a8862b27076d5d)
(br 143
(br 68
(k 7 10 0x6a1a8f86a0e2a038ca07b10c433128389ae81a8f8cc544e0d81fa4311ca613f40fd1fb10f309d75f4cc36260f5219801b2c5bf813018341d0c35258b201a15c41a822b5e0d84e07850ba0ece12995422bded0af1278b63)
(k 8 10 0x43525fd781f09ae858ca2c884074385f913331ce3f4353620d4bfa130274a04ea47c01cbfb525a0604ea40987eebc54fa8f868135d0967b2d1b28c83530a2a0366b220f065691c6621f7b1628f0c270dca80e830ac60270a2a0a84c0306a08651989c5d78af030cc1c338a83565074101c15550fa90542711c05566a47cdffa63447c07ea4f62b5e0ff00d47036bd94312165c540ab2cca6a2707135d7f))
(k 7 12 0x30c1796b49341b3226fb255b41a4be54b454953480d447cba134bd62269445e1661ec47c16906c41b0843f644ea44a97ac407b151b952f2d2682807e4bc7d424d0a12fc35d82a836204c544d5d05ed2391b9563))))))
(br 132
(br 151
(br 143
(k 8 13 0x393cbfa12d5564332e9971c0f8defc01789729af60b83691935ecdc577c2b988e27b0702e6ec703d5efc194cc33a9550e5522e1962c91416d771228203ae882da5f8ca54ae9b9532eaa2a7885d270781fab0a594a903152065ff070fd8d72901e0852208fec69311064745fc4c291a44e48a09a8039113cbfa0e860264e9e067460180938021e1ff01fab27c817ee1c1eeed913dcaa837029065d130014f87138a6c74933a38b9f)
(k 7 14 0x249980828dc010e2022f9067c200974a6ff1c016c8020a060031337012684593f44c362684f690133c7ef00751b921869130bb0f3e10aa43c0721d5544a447cf90ca93727c7c38a5872078da27ca7f4724b210a4b29edfd01e1228e7e2c234fa783ec51a9130103c4b439a8862f0937c5e9f554d57))
(br 145
(k 8 11 0x4e0a52089876948828088f27d9002952570400dc58202671e0030e4a37de458a501ca8e22f8294c3803d900c04832e8be07e828c73371290a51483f433ab4f952713001338706d12c844c9fa3b87f2363390c301cf99b889f71a8f643db28673e4185e9e472b7a4eae21c2a260aa2ca9872a401c3c18338700c3e0e264ae20aa06678703e083dc1af84b1fc1c0f9467b88465d4fe182a9f03e319ee245854139fc30ba37e97cc4b952de93ee8c6501397551503db1dea791831139f95272b)
(k 7 11 0x14a48e03f8207ec14a40dde5708e05230290fd98c141c1e3a07efc43a6bd9ea590e83e0fefcb8b203f652171ec1fb6d2fe874dc54a50f83e7b029b80a175645d0be44707828ec601e364a1b4368e1f4d224be47059f2b)))
(br 140
(br 145
(br 143
(k 6 9 0x2aa2c570232a62046565c1167870263e25011c18fbc88838131f008a997004c45d0f93ee8c27d9745f1f290231337e8aa52a793ec1b9895400246bf72f14fe39527)
(k 8 12 0x9505cdc1f07c44257443f0e3600aba5210ed25241010facf2795139f2c4a90886f9561c0ef29f1f2900a438dcf84f2f2a84fe306d694f2f270fa71368d88c244654b40bc7ca417c3906c410aa8f29100aba1b5587036d25505b9e02fd2d2f61b48884caad803ef0c0441b10057d439382102848fec307242872f2723055b93d15455270877d1091849788ca84fd04246726f80e4622255ba223cd49684aae80e3f939187923112f052957))
(br 139
(k 8 11 0x581f0f4a83fe6f858888e0e4ca9a2e929b92a4a8e4075d59023c14783069096b4a9e88ad815239c85123354541416e543f0e07c3fe1e360b69a952ec389d0ff8788cf98208c14e914c8d1c459c82cdd940bc38f11707fc3e544ffa8c32d4bf8822163e14d2e2cafd2f828e0281fcc5ac9bae95816177e2221ff4e81b06c4ff1be5a37f3f10442c7c25176b22225d6415741c31016bef882de444168143c8c08e581511d35d091d)
(k 8 11 0x28881be447d56c2305da18891c08218891ceab8623588974431ca87766b231d344435b0a486ae19622219184827435d1d03a86b91582b3527d8b62e87caf0c2301fe0891aeb5f883829574f8ae03fc722eba0b82e569f0037a084e5c55cc44e9585a2e37162546ce1d31695c251695c5c00aae2d2309005cb075d1d09c14b4c38711b550162e7c4a93857290f32bae5b8703c65cf89e796907caaa85d87139a8658eae8384ab885afa13e5d08e2366d80fbb212309113d)))
(br 138
(br 144
(br 154
(k 7 11 0x81e90121e431e3887e7c7121cca87eb3ec32bbee8211bb2808c3f59f6668ff10e66653feae8671f4e8338fa553c270530b0fab3e1395f61f0e75c0707f86b27978d6034b3390812074090a2f1952c0efa0249e5e138252c857c2f0a52c0307137f2ec674f10b0e27d51341ffcbc96676b1f4b4241f1620ff103071123)
(br 145
(k 7 10 0x414afbf80329042be11011305b2a1745f252001eb89909d61c694a80fb0f49642064e033e1170607750872f9f11009c4654bd3c01ea89cb9008485a712f0240857e549c5f3060723b1)
(k 8 12 0x21b7422088f974bb2ec1c2f0090c248c11948ba23bb0ba522e88eec82fa2e88eb47b0adc43fa1f90964883818ee233c5523ab880e46fa01ea4cd744c0cceeba262e4045e299f1760208c5f206870e045ea00f84462f98f1d42e93e4cc23f517eea006a44412efdd552660297dbf75d308309392317c898018f0acb92c80c049f24e88c235dc7712108c16b587f1f292f14c1ff41fb03230dca6ba0f81f875dbf066220fd9f67)))
(br 104
(k 7 10 0x3a8f87968751756444148196a8803af452221789c1f0701904b6c614046bfeaa2239a3ea37c84470720dfd880f0fc85c68948baa25e1a87f230be40d0c23938237d08d1c1ec5ec17444518707c621e1ff0445d41439a8ba171090e66aa6588c5d17011032337c463e245fca2bafa0f92c910af14a2ba233307130d)
(br 100
(k 7 10 0x426d113a8df04dbe9fd0dbf13f0e0da4f99f11db01ff5a73f0e0ffa268fe67c8ccc0fe49f201fe4211ed9ff4442c28a7c4401c444c278ccea11279f850cc04c8ce4664e738214fe9192aca0189f02a22216a60524e025ac376510d44442c10d7a0baf859382886fb650b4f111fc8218e2564e039b29565110b016432b0df10952f0915486118d42c092f0d4d7b)
(k 7 11 0x144441fa5a0d3745893e76c7acfb393fc3d9580ff1993934199941ce707de7cb331376c244413007f98bfbd90e2684dfccc364bc9612158399c46bfa0c434263b875ec2713426fe6612c7a12365941c449fe1604895092d071d541c385a71092136417dfca6c4d9090ac799f0f22d2901d8c38880481d882590ea92a9f3e2543daf94be8294b217f2785))))
(k 6 10 0x1169f074038ea7c7c6c0a409c7ca8a828ac388092eb623c0fd0022b2f7214805f2430ed2910171039f85))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch655 : ClosedState 0 238 (0x1020020c000000000000000000000000000, 0x25c7490400000000000000000000000000) :=
(br 88
(br 154
(br 113
(br 152
(k 7 10 0x1749d2770cce1897467ce8bb82be20c28f2f3aff0818d80d004f70c3798807de0c1836210860c217d5f1bf840ccf19612ba0330e759ed4068027b86119753ace06cc1d11fc88a17374df6a2ff05c59e2c08a26f210356f21183a78afa378d41ab790f38a223835f0393)
(k 8 16 0x6e8d88c2384c5c01f745fe36ba19d34023e0d62fdfc163063cb4e9146c6e9bec69d228d88a9db577dbc81a11acd9c026d404a7d9b58189a63012d78a190ceba032cc33d24524928678109b2776461241a818f485ac08ee416c4c6dfba275bcd66779134676300762f097d214b0d8fa7437c87b410a3dc81817071f41317095d6bcbd301b7233972065a1e96acec6010f1761200c840a1bc064d2c05c0cd612ba07fc790a2060e6a06b06069d6fb5d9))
(br 169
(k 7 12 0x5a254b532a21eacc45516b05b5135a992abd3796e3c072596ec86b4b0bb0db118206d6a2255aecc0303664b50bec95932dd907d85a0148a536b030b5334b9e17a94951ac7cf46b03ed16da26c8fa749d6f0d99d576b05a5b551b2b6132a1b29f7a0bec8b234b14440ae92d6bb20e07727180fb07dfeecd7045e307dc7bb4232d091ac7995554d)
(br 176
(br 85
(k 6 9 0x2d406d8b6572663582349a581f6a122e79c0f8b258d650ecda99818c33d364345a9881a2806191b7a617db589399b105a81f2e58090351d95d)
(br 71
(k 5 7 0x52ca93b161ae742d44dad1404daca9e92a9d67)
(br 92
(k 7 12 0x97768709c01dcc389387db79e92ace1a604fe1913a330fbb8b00134b5dda00819ffc0081833e765caa79786937c987d33950d26c819ffc034f5d3d2559c1f447e72187d802bdf6d5d26cfb1f4e5cb334b09)
(k 7 10 0xb552ca859ec83c844c33a9ab96635da8b5d92d6640550ad74c8414766d54c2fb03009b9d92558c9a13c35161792a67daf9e80c9835339980fb50d46b0fc85e1aec84d98181e2640ecc3231807320187c5808189087818848199ecc3d06bae07dec58c8a20fb59d026d14d00dac51d903d33afc9cc80613d66093513cb5d17))))
(br 183
(k 7 11 0x2e81e8089842aea6630cfa233ce80f4c19035866a396e40ccf3221c01006e5bf55160189ace043aa96009eb783499f293f60ccdf216f297ca8491803b900c7b62229a617d81b5838de67135866f35a28ce5c9ece94a157b4f43d679579)
(br 190
(k 7 12 0x1698c129e4d4cc5e9e836740d2998c0409b2f4c1eb581a6bb2995d01327bb09c958730cc358a7fc4fb6f3d000b483eeced6b0ae0209a1d6d4b2a5e01fd2d0056226de35ad800b4ca977b4f4243c8961f763cb5c59186f3330cd6ba06c9eb5abdc81edcadb18f94a0b694990db16c82d3d6b4507)
(k 7 12 0x9612eec9c39d2eec0672b062f91ac06d8dc8ae5a960601aec6b00f96d4ed018b90081a7ae80f2d0afcad69604d137d330ffcb6b2a5e12003ba33311333a334b8b2e4ae5b6887cb16c9ac58869b21b3e2faaed772060e1fc0303d3e41f64ebc81fda394265476ad8b53405caecfbf74080695b56b67))))))
(br 138
(br 119
(k 7 11 0x239905923056b0302395b90ec7c2f04bd1d75cb780c258872f4f23952d8505ea604d2d52060d463162e12f64419aa9642007dabe44e553cbd160125f2a6c8094f950385230100cf60ff95907838591f0191968071f2140ee4032a45cbb23010d)
(br 168
(k 6 9 0x7bb9851af727bb211c0c7ad6114ee7a378025fcbc8e56142593a0fb78ac869680d4d7ae9e29908b8968b12c4bc5288481a0945803ecbc090395854f2301)
(br 175
(k 7 10 0x6b0d41f2100d3c0407838f21e5141c6493b512a1e4f6a83e0307232d0b7b200c1fdb3878b23219c098523952d00e23d7c148e06d6018320c90aa45c11e5414c5a2f995210923017f08ed6038644a81f69e29bc8a6436a07e0c8a9da92d013aa35436a4094f0151)
(k 7 11 0x469301a0f6a038069e118060f52797d1769ea93c80e1f9d10ce4606932ce76422a4345c0702e6a2385d5aa7aa56c1c0c350d4b90707d85a01a90d0b55b6b01e641dcc8b51c0196807031dcce7b381f6b0077a3d012cc67cf04606678501b7a0347c1c4ac985f6233df52d77df))))
(br 90
(k 7 11 0x4e8b81c34b41aeb88a06eb838182aa29696c6716c211b09790cd3a2e048136aa9072f1ac05e66ac54cccb827b3ca87a07455b13a4a33a790619886d424094e8b88a0e5bae2665cb52551c8ab71ec6013322e00e7b32011be165c07452651e4b8b828cca28381842eb88a766a54c185ff049566654c18b8da258f824418d9986d4b09fe83a945072db1)
(br 82
(br 113
(k 6 10 0x1a93e51f742e2eda8ba07884bb6a9312eba33df0041a26ee2d816b3ef8096719d34b56b2f470d435440db1)
(k 8 11 0x4296ed416a2c98b60f47fb2fa9903265a0a14d525a2c40c516702e89e5809ad58b8675317c5fe12bae7fb05f24a9fedf49545af8284aa7898168e5fcbc0497898bfd1c338ce3fb0ba2683024bcce2ffab172e49a1787c3d2c45f3be178f49f202254288497a78f4ce5b264635934952d0142d0d034069adea5c4a96b3efa89660fbf81aa24aad88a0cee8cd2a08e5432fe4ea54b509512d2f08e0d4d05f65abc8122e04918a61082af83e23bc926464f92d1305c0d93b13b))
(br 74
(br 178
(k 7 10 0x630320e2e8e83cb7fcbfe0094c5b63ab1333265d22ff8e98123ed7c5880e3fb62a76d7cb4268b53276266042db1998382db1998ed5c985b630b40699f354562760d40cf10d53c34ce3a362991d2613c048e26749aa3517d802274b4364c1a86899f7075d510b42d0d25c049312f275733620b64c262d90a0219a4e66ac1d476317)
(br 186
(k 8 11 0x74511fc83a3e2a4b4114b6a41c36d497474146aef8df60e87e40fa3edfcb12658c6300a3ec2e83edc08318387604ff2e1e774dd37dba407db1e4070fcb74fefa5b260d68ac61682d02767354562761b4261f907f24f51036c42c83fc4f267631d1b0dd5fc8999df593002995d3a459ce932babf917c8995df50045a990b6e2996383ab01d832f31a39261326402a2008dd9399b105a01df388d79399639717)
(br 194
(k 7 10 0x4a8dbb836472da4d440d23898669308ab616e4cb75c130da4cede40f80f914b6a76c1416c0c9956193548a2596d88b15d1e4658ccc1c6303e32b30db525ddb0500303262cdf4b35108a965db1330ba6587e5dc3d06d886a338fe49a4f511b1d)
(k 7 11 0x238b926790060247064b307d934345c4c9335c5da78d434ce2e228ceb61740d1ca90d1d02d4cc1916a4529988e2eba0ea24586ebc83dbd97ca2beaacab0e8d800add5c983a8ec6068c6fa0500afa008bcb831be86c2e260505cd60297b6e4cb40ce4c1c1e80834741744c042d9917abb1))))
(br 178
(br 58
(k 7 10 0x16c3f4476a470361f2d18d1f6c9318e5c08ed544c68e0065c0077d44c68e2ff3936c235f004631f01e6417979301c076fbb85a17a2a8dad48021e48cb423130044f903e465a27f40127c89bb81a5f13e1c33cc8b8020093e44c01066461f2d2f510b40f968682d230101a3a214ff606a5dffb2733621272a460703f26b30746d9c0b5e46cd79905c9593238563ab)
(br 119
(k 6 10 0x1ddb8714c7fe82e97a781a0e8fbab130530d2ed8603014cd58b8721321a3b561b76cb46c2947ea45a0029e5e00a64c417350c6993307ab93)
(k 8 12 0x17c3f20f9087b29859a79996d58b8066d96a38010cc9f3560045cb545530476a93391324c3e228b55b0fcb8230cd3eac11d5ed969780105d9193e4053eac933913770063e3380e640201f65a1a36e4c530776c7c3947df11c010314c8e5c94eac344c0ea380e0ccb40d014f0026613560f85a1a015311ca66586636b511d5ed81a0116a1b0947392f510330bd986c0e5e3593a1e2d9cc5926254bc4ac9bff7d4ab2780272270a08d2ab29d0363e5b1d6763)))
(br 158
(k 7 11 0x118a9230502ff232898c0ee98958504918284b1d004bebfa5918671d11d48f9080ed4a880155898d321db54918ab132a48467428bfd8ed43c90876da770178bfc8fb0943ee87422ee83b18d863b50d93a23ab00f21b5a917)
(k 8 12 0x7a6a0f8380371011ec261bc6c260f5664c1c0b25ef67a3ac6163260e2c40c76641e898633d9318c632645fef539548b8b6f5036061349eb839722db59d89951002360095333276206cf40117f836720f64ea58c765c0ec062e8eefa8806b6a125e671da4f93d1d634702428ef8bcd7130061b6372197623a6a926121d6c4749f207495234f03a1b53be0201a361ebb485d793b199004c35b0c32f5b0735c3ace2675c5cfa89895f55b8563ab))))))))
(br 97
(br 108
(br 140
(k 7 10 0x4e4e8782db3ae403f2b666b216c5b59671fd878380b2d27464359980fc116848bfc608644f563fb2300e669d18f8217d80f6a1205bb832004644a1e1391863e084d09c86b2703aec7807b91ac4535a5a7)
(k 7 12 0x598b645192d049095b6b0b2892353808ba4b05aa75f12e24941ade81e0e4bc70016fdaf80e8a13b594fce2e81c013584928021db5a4bb8019d0689f6274042d2ec0435640c49453f1878081bf89806671874a29cbfa0600cb59c47a9c0dfc3c1ace84fb61d28c8ce0182d8f673f87867b40689f62583eeec6bcc9c6f27a89dc78f0fc311ea70f03b930c8f538a7e30f03010b))
(br 138
(k 8 11 0x274010d0040c5b0d47a020cc5c03bf81e2e463cba96861ce834b43d6b104417f03c2bd3fb7f122e0226ee174ee00dac029e2e14c2fb00c8cb40376ae664678180bf8580e310c48209d2c620703230d462274c46aea10b1e72414b552141a69658674201a76d309c7f79679231e4820183bab68d108cee318904869733a069ae4135de808ea4ea7800deba9a8273307132e20d310317b1)
(k 8 15 0x7fd76d60c782bb3920a9c3c1294e92048d6025dc7131745a8180858b5c7509665adf848b2023480fedad3c65758c0086c00a258e26165b6ac89129eb8f5e665091d887ae399b1877d599812230958e0bf92517c835e739497beaccc50b48dd884aab03f9ab230d85f48067771429eeabd57620b3300fbfc51e41e161ed891a49b66b25c042ec8c0774232c40c751a48c043f2226ac361127a676923092249203c4c13bf08d6203c7f6c7578e0b33772d17)))
(br 94
(br 119
(br 113
(k 8 11 0x2ef2b0c0424bc091046b094d3b043260ec125a8e1ab549309990be3e1384eaa228395a128ed61bc6c8947075214704f13261202062240445198f82600e8f907e746b436c7f21261b057c2643260b26a0e0101f1c6c1bd048404aed680e368e7a09c1ff07048322f84c24568cc240f8c60849643f200c1b16ac8383a8cc7d26fa1e322b249a472c849ce548849a8474905ed29108e5727e644afd5575410d)
(br 108
(k 8 11 0x57d56f8501e661a00b9d31e55bd5465a293826868d49c57e894240908bba093d0d42d09856fcd3b14a764c81803c1045356fa585a700109dad5f856fd5224014905a1a0bf5c042c00c34851be5ea07ce969080321275709230ed8e29c53f8c89aa28114b5af878e6b80e64f40276416e79a81809bd91644b90184b7c2816bbfc45f727e6f46697f4120fb1a8255f01e0fbafbb08f5fd9030d07)
(k 8 12 0x4800ebf1a088cf41b2088e140bef354a048d61404e6a67b41bd93b06d1e0b921a74729c6e141a4d64246121d8da6ba7353651e56a869c82aa354128e4182417dc8c29141c0c3b008272301647076b04e464101030777211808030cdcbd87c209983481c4a548cb61403e3ce40d2ff76428184918af3683ec11cb5fc91b901f73c60615644d40fbb070660e00bc4018975410d57)))
(br 154
(br 108
(k 7 12 0x11bec6f7d03ccc6f254324eb7e69d8de16ee4c101090bef70103a700087fd220635270420667172fa4a12339fc3c9d013867a0999d55122d521097d036f1d04e6fd50fe378df020b45f1d87d8671dd3917d210021a05ed32a5a6600875dc248c7f14f4a320784a7f3bb7dc881c32640c99671d035766f0767a2e86e1804d2cc813b90d03d907)
(br 113
(k 7 11 0x125374cd34704c14ae29c4c49d3025215f043321aae62024ee0fb78804a0f4c5a0a21c144eafb609f54d3098db34d7e0c6b04f645afa0a34e0d1c0b5ff4c0dcb34e0c61cc81b962e5af4df55c24848c18e5822775140c940e0f8940e1a64a3edefa771b)
(k 7 9 0x6ca54d929e541de9b5e594e17425040f225081c5c9780e9c3c01424ec7a0bec09232d36c11c8c2484990f85f600a124246fa05f60aee06de0f8991fe3ce482622081d7403825f40d0c972d6011ba42689996bf80693ea8d935dc8b41c0d02866212d09832357)))
(br 168
(br 63
(k 7 11 0x132a0f2131ccc854e842578d4118928242120206de060a380a08ec1d51d0434840680eb26a0697d012f31c921a82663a2e42d958500c9529c0e14044d13ec0701eec1935590186c985ddc868b9851042241ccc1d7511ac8696807d96a142320818063a972d789410d0157)
(br 70
(k 7 15 0xfa2d075275606a808b5054ede1d211b4751d1b007abdf578dda7cb1bb4eaf7d930823608c85bc2703c9c1af80a01a0a1343409015d7d1d046be558010eafe5928237b01a8f1d11e5bec9c48363337819b497d561a3b8e0d144dc86e383791c283a0f2ad77721a5a03d6fd50de426909231b4de8203f927c81a0ccfb0f9c3893d1d0157)
(k 7 12 0x1904842d1349f2106af1ccc00d7c92050060193e5258e8e422acb403e5a1a1a80d58fa7fb4963998e8f6016e4f40e6e4371c48be80dc303b7a6a413301b8641232d0093323025b4619e98630fd5bfa07d868e80ab8091384e21255f05c81808488112aafd7d092301bb212d583c489513ec244ad29d827350dc793)))
(br 70
(k 8 12 0x24c01d4e8b275a2bcb4005f65c03afe4fa5b2657922090641ca70f41402df275a08414411b00103af009232d056f0846d1b1d31423538481e4e0d7c0681a0a3a29c7a02074240e1b271201e0a1060c6d7c559286d835f036247401c465a01e4516b41d32e9c628e9381c08a5a0f2223ad1bb966ebe83a123e8392af852d38749c528069c46068e848c32d0e81bb20f1326224f4b6224f40ad60f89f28f087d504918353d1d890101c03c9b880f5e06482108eb88eb5e66439d4190703b129509232d572f)
(k 7 11 0x434e1e4d2042d009232d5f449082d41c481684a0982d6046125ace4201c4e475a8e3a0b44f92501d01ab4b81e5a924280309010041ba31212a768507514b42496a9c7c1d26868419187424057e4c5f238063e2247c4103010ce3a2bdd5046d3a8cc1cd509c320e1997fe0857ffb6199a695217d0d3dd218309232d57)))))
(br 113
(br 85
(k 7 10 0x7b05829a607e4d507dac9aa3077d7b0f9894718c636b026d6762f1b2a20b035b04492b58598632f4cbb596b6305fd6b1a64b760daef92279564d6c4f406c2c1bb1c3017d90b03f2a25cb8ec40c510db89b1531a362c3c7075198d85ec664d434014258e026d41b32a22d5ac65dacc858cb2c9282feb4f0c7b5bb56367)
(k 7 14 0x4d02fcd0d89b128a083b5103405d19467a4faa0371c470ba493c891d80c0d4109a16d600d1c4101069ffc00da9353cbc1384e26b50b0355cc4e52ef34b12bf5465882f97546d029336a9e178ae67e9082e571fc81b12d27a2655cc70d029120b4d6709231ba00a78b1dd0d3519))
(br 108
(k 6 9 0x2e1281aacb19873232318c7e559064035ddcc48326b80c9666c4512c70c2ddc973c63b0363c0c63b68250d5135d907)
(br 138
(k 8 11 0x9c9e3a80b6b3b37c3e8ceac4c17aeee5493d461c1eec9acd911dac6b16f64bdfcb902adcec92b59323216017def818bd6cce03f62a43f78f721aa20e364d5ad5110e0a216dbb804da8653c870c83d17d84bb9445c00c9c877733a780d871f5ba19d58b93d0b2728ea81651078309c2706ea99c35da97fe05f6d6ce017640581b58826b1ea7ff09d3e5404bc2401ec84711ed42fb036b077f23)
(k 7 13 0x18e514103f26b0410db935a88383dd580e3db3a3a88ab971451cbc5a84864208c83842e3df8be8f05ad1d29249f78f56ee10754aa0bec9e25075113047ddafa89407832380e42d5f78323dc76306babd71d8674d21d6a196bcb09b0e19d7e9a46d20d21287038984ab5abd90b17)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch701 : ClosedState 0 238 (0x20020c000000000000000000000000000, 0x125c7490400000000000000000000000000) :=
(br 100
(br 142
(br 113
(br 85
(br 139
(k 5 7 0xc70d665440df0996cf900c566a0dfeca07f865e517ced85897d316ba74a389585e715b63)
(br 163
(k 6 11 0x196253503d9bfcd44acb11db2d417c8edb3b602c456a5792a1a786e24e642c198983e4f915e4a4cd6af83e16878a1fed5e096b4d54470f180ff3501bce49077c64a66029320535adb1)
(k 8 13 0xfb1d293ec7a0d97f1fd8990c342b03b134c868f65e865100547c8cc36c41e979b219588680944cda1f7d0d2b27d8ef3945727f8f9784ff3188e33b13d04ac656218d123a18994b1c89bf8a9395101993fd5f219ab4edf6c43564d427d88e7a3195e7fd9ec663be44a2757432f10c129df26b82577600ff0245f28e2bc363e0da4e4ff09fe2709472f15c163bfcb22f978f9da196a07fcec0cdbf6629387fcbe940456a869e128bb5fcb63046c45716a352f2bcef4c4313c53d6b)))
(br 79
(k 8 14 0x94ffa6d4c926991b41610bb829bec1372e6400d3d0c160a4fd15cadcb1258ead6d057431f253318e26e989b9601a18f866f60680ccf338a47844de95c3e42016fa432612c845faf31e4f1472260035f439309ad6ae3e8afb78a6dad4e5ec4b92cce369bec0b5893f62401a58067a860a33803433642c6777df284b1312cce1633f283ee6594054981454c7ccd6a37e7002afad4859596e714421cb002af91cd4e581db1322f92ec49f29ae990b2be858930b0a286d953490ef1f332511)
(br 81
(k 7 11 0x27c6404fc57a561e25697ca060af8d462ec44967baa1f5b4593540d442b898470db316416770efaa0722960eeb3ca05fe93fcbf95ac10cbfa2b4840509bef287f4130278a8e10c27a615f96a4856434db05fb217739d442b17ec5fd2b797140d94d43327c4413128198fb5cfa586abb6555)
(k 7 11 0x9f1550417834d4642509f670ff998b272a18ac2b0566a0fb094a2a6cf0219a5e19869a8c888a20ed45043f8695a6ddda040c11d0d9ab2348039a5e2484bc23b015dc3464b10ad9c5af7826d21096bde6ff1ddb40c28f08ecee1a826a5565))))
(br 99
(k 7 11 0x1b5ab185f2144c56c49a01a6a8b650af69351507d33245b2bff131336a4703266266ff2441fe0e214ef09928ceef19c7ca3859115063e391075515409644d4258b6506c3e998983b6958da145b418c88d9315111c365f7cc4db5fc1c0284804d1f60afaee5a859057d1ed328e2cd786d7d1e2a90d5a87ecb503fc777dd7137f6557)
(br 85
(br 108
(k 7 9 0xd4bc065a8d544811a86a1fd80d13376d18203e338c1f9b518c1c93e2854d644ac65718237636b9c4ff1441fe289d9ad89c2569b425b6ccf34b109c56470c43264152be131c7f993b3519)
(br 88
(k 7 13 0x328511bcb03537f90237f8273540d2e2b281f158a626d619cb16a063654d3226a2003cb15b1377d07a131f2641419288a819db0bf22ff8985103155af79626fce1b2cb2d8ac7c25d1e2f97d13332ec4c80c56cf9e12c4136b3b07cd635d91525026b2128137b23b2a18c53521dac2504c86da1ae06fecbcbb2408cc6427a183543d90033b43995157)
(k 8 12 0xfc8056a764bfa5a8db0a8f8c70a6b2232ea45a81b5cc7248fec1ef145454ec99affc4c4cda91c150d7b266266ff39c893324b2c13f287bb52feb2803b59107fbf80fd2a71c36638c77d408f91cc71b1fd95a6eda566c86b0b91288d601834ac09f640c050991dac07e952131f0564e197bc54310c5bd9516d064196d4433503d91940307f61948868980686560f8ac8915b640c6b8188e5e1b41426af3b436b7f57)))
(br 64
(br 162
(k 7 11 0x368860968ff7d132a5a75eae00ca52bb30e3c38b1925c99395a2a9b4ac15aa80d2b00c05fd5d942b063c3a573814590c627df3e9bd98a6286a04f1e5be82887fc3427852af389c98bb40d98667c5401f68f3289a980d0140e5c068986789ac819a813caeb80cf40432b38a913972b0ec1a0aded9d3465b15ce47cf8a80ae5be8155fe7936311)
(k 8 14 0x12a364dfe2a120cef604815ce02be818332ff38355102a6b96fa2616154061a86a9fb2a898d92888fa03d17c89be8291cad03226fa2b3e0dff3212c324e365546b7f6557021f19fc649cc72181639c4f1e55962b260c819137d016b67c990d69e14484d44c36e3c551b498a2fa05654d7ce9e0284c0172ca206137d24f9cd42c7d0aa263e998d928051512e05f2271e0afa479f10c4ddf29835659957113b))
(br 57
(k 8 12 0x5ab28456c276b825015244ebd5b3e1340f75f0c044d5c17b3f5863d80200c082afabc2d9784fb385643424c08da4e25e28470c4e4c32d3c2c35e70d4dd6b49035e32a8d92809d908ad86b016ec4c2aa0484278f998888eaf1afc67f2a8993cf84d359382635bf9b2aaca10dac219aa686a679911570323313218f61b33c034d5941f60d49fa92278e6ba04511b04b07d86817862732033c66a672aa681363bd8263e3d6b933b)
(k 7 12 0x2cb1c8709b2a2ac604f5f5254ad42a261860ffd321ea4155a89aa9b4ac190ac5495bfb285609b6c3ab8789383fc03febc27e9e78a2a26018921513059f1027d270a82a3693b3e413a59aa5515c5054af27054df6f60082c987d1f42b0fce88099501fe49be9a89bf8b524df44c47da4e949cd12544d4a2a013c547f87d5c77158711))))))
(br 139
(br 140
(br 143
(k 7 10 0x71224b83fc1c0e839293e47100b0e11ab21e5e7c038bec10b9e5fd1ec741ed4ed0503a0ff075dc03b287c8c442c5968877a901e970c2ce087fda50222f93bd4cb96a051024fb3894b2e222fd37)
(k 8 12 0x204451605f62e230dcb337f8234a530e12a2e122d424540be4dc440e19452c082446cfb4029345412948d444088b811390d34a2f2a1207d79318e02e5a64241ed6ba60ff0b9c76632f1d2601747322e122a07fc6a4fa894a32cbfb3717e9960b23091100b11cb4c84a65da81b8be57f607f88e9838e8f6253d4ee05fd494114381e0d7c0bc3cf93e02306be9f7147133ea165343e0be40aca965dd7decdc27d844be6b1340f83fc472c5f5f87da407daf4c222fb02f0f3e0dc82be1f02213e28f950b5b))
(br 138
(br 154
(k 6 9 0x95d71ec0bef5d4dac0506553bf028beca4050454c618fe5ec7161b447cac344a455ed5106e7b2b3b41a03f7a2ed5f29651c24a91818a35f29cf1ec120d1d99)
(k 8 12 0x12a5214b580fe5ec45b587624a444ad8231f2b01bb2a1c141fa21c143f7e53beee09e071ffd6dac0706806918e848463b11990553b0d10e0aee4aa64530fdf88948d62d41c07f315a0a0457c1af6da21d54114f22408d4ba838f94978084ec7c911181def1c2a93fa4f309118be2207990229e0c66408d4ba839487ed440056bbb8b2300fddb5c58880a40dfa8c2983353054c83f4f537e705f62e0eef51f4f23879f))
(k 7 10 0xbc162b12423879f0a20a02f0f3e578e0a5dc05e768e9a288a255410141ca41ba681409df02f123715991d10617890f6ca930b9b80bbb83a268bbdc48072a80a3a0ff1dc5cdc54ac3dc87ad29054c8e21f21d1733120e88b23bf0a4561d07ea397e068963ced051d40a5602a680d1ff41faf599379faf)))
(br 138
(br 140
(k 7 10 0xca8213c1f6098fe43888f89bca805f6fe9e324109c0917f8ca820489c5e6f2b720e2626e231a86f2a412b154333daa4059ec7f2beaf09eb83f9789df526f86098bc0e15e4e077ff83ec2557dec8703bffc21f540eda059dd561f63f9548f60f828f604c7f6d209cf8115502f0bd9fafaaa4f2abe688c7efb90fb7e262fb4f29)
(br 98
(k 7 12 0x5fd2721d3d1608c5fd2743f181822c4cc49c870c48c9f74608927d510e4e9e6f2a3442707d89801b46620fb0be249d0e38e1c140ca78f4441fa21c5193c595484270631687e30645e2471938be17874fbf29)
(br 154
(k 6 8 0x8220afb0c4adc85fb9d95330c4117d85e4130cde5404314a80e0b8bfd04038c44cf7ae0fe49e6e5609f653130a76a17de18260cbd8fe55d91fc43b2aaca8b9051f56a262fb5f01f6210d29)
(br 168
(br 63
(k 7 11 0x18e6891746561b9ec1a1587ec7bd74105e125ca098e6f2a06d2317f8dcac370dd5f613f2beb9d7010301c965a8cfbc5f06d7dbf17da780e1381dffe17c9c1ddf45f6329e0fb003fd3c1fa2fb2f8fe409ded2c0b93dfc489619f78250baf97e2fb4f02fb27d80efff033bf778becbe9e0fb2ff827230c4552f07e822329c89fd17bf2129)
(k 7 10 0x71802120380d29655537c1483f51fe225f8525e3683a7f4871f4660e1488f98e23d9c5552cb51b20ebf91c8330fec7a8ff053123f907e82317d98e3ee2449738e09f2e21190434ac448697ca5ee0c1f6180c7897deee41f2e5ec1b8e21c8c0c87c1b2282372b12a460ba08dc0410c580dd58705fdd517d3c0ca7f193817da782fb1fc90e6589552977))
(k 6 9 0x1137e520a30c04bd5f958a47c1981624118bed5e051047c045fc4819890501fabf448f9481fd900995230eae23ac4a08082f8283f403eca548119bf297f2f)))))
(br 140
(br 143
(k 7 11 0x1ec07e85f24a118a67c1f208272307f44fb1fd8f7ae29ef01c254104fe7c7f4ffe07f7ae54a973f8ca65cb50f82e8230c7f200b46af5cab290b04f2a4107c2705ddca9bdc33507c27d8bf41fcaa445b897af74b86620bf491c3070c3131867fd30ef5ee94ad089862917a99737)
(k 8 13 0x2f837de0a429e7ef12cb8a9ef0a566952702b2aee6e11fe6e00ab7f4a53c0bbba2e971efc014a8e20b855bfa532e01ba793f19541ba797ca82e7183ede3860544c0fb02e2604c9c320fb1026ecfd4f29ef9f0443eabe549c0b09bbc5fb0e8cb135d71703962a306b6601c325c971302ecdc317f7ca9b80abf8c80a0bc0fb693fb5d7c9c20c1f64f1638d464eaa0c8394c99720ce1962821055406917b50b63c78a5b5089b84ca89e551561c0e16abee26e0e22e37e96a4fbbfc7295b))
(br 132
(br 98
(k 7 11 0xac9c324582fe93a1f8c0c1593954238b027439bec8465f9b9593ee8c0c48c9c1980103ad4f0ae8c09f5a6d99939185e1f54ab2a04a26be0d1248f124f4dc14118184231e8d24340305027e34f19bf05527130b8054df144c8f05e37129)
(k 8 11 0x779ec3a8caaa0ff2fc5cdcef6f88312608520fdc70497b07f9b8ea77e39de18f2e1a0ff07e8139b83ff7d54972049775373bc5e81c646a0fdc7171510f52c117f8e3718e52417725c543477e383727fcb9124b9b819910ce1f1ddc5c0709f603868299703f18fec551041e4424d5a240d37317f13089297f1ae526e448520a04f1e72753701c6e63b8aff140dd94332a15b640c0d0e43dabe51f625d5f2fabe6397fcc721297f1393))
(k 6 10 0x1624103833a305f0b290a40c9e7c1482d62aa0716d07b10464e1488d24248cdfcda0e13e447ddf94c5c4cac38c046677e264fba307c171329279fc7))))))
(br 97
(br 142
(br 108
(br 134
(k 6 8 0x560c8053a2bbb06a19070ac9d640049c4c0093d983c0c02606023187f20ce7c773113a5276b)
(br 85
(k 6 8 0x258998c738598cbb1af881605b1b3bc99e6281a2b7f2d0ce2b06e72b222c61e16c7235590632be3c319)
(k 8 12 0x1fd24b59cb216f0c6406a17877a672b0ac774fd2b58274c8fec61d2e793e9916c33adbc96d98797700579491e49e7dacec1393f43183fdec192583c4412414ffa3583f2a304bb877658882b7749dd790bc1177f82208ee8270c029682cc6be02d785b5935dac770c4978a12c9fe62ee88e189e68c631afabc9f03d96922609cfa09fe560180bf898560fccf85f4b88b19ff4124ffa0208b1bb98e12e92265609cc749130114b424b83da15f1163dd3937)))
(br 88
(k 8 13 0x1e5ddb5420a6f256161ad1ef235838f80616465660783962bb05b0fc978d564b367792d15cbb9f14cdc040123ccf07036b050641e2ef3566b13b2ccb12c4d4cfae0d8ce3103ee763de42bbf83219f5cac2c031ad883cc8358cc944c0b30cce4ab60b27ab6198ef07f8cc953e267204c3605dafa80e46d7e0c4a1e4ae847f60e298561623a1c2f929696c2ff90ea5dd2ba13763)
(k 8 13 0x106c40ce9c4c52add088e5b0987cf82847f6da8204c0f6a3dd0d384feed28b2f613372b0416517642a089a4bf8c6b101cc6329469226fe622c41c358a7bfa3c5105fd62922f80f621bb185fd701a0ff3713656d05626008da576202b07f8e5b466ee068069c95b68aa6762caae2969cf229d3dba77419381f628a7f312f1c9fa2605490dc07f80307f93c780683fd2437539389988d6271ae92f20187c25b884e620bfe62274b4e673f5e01c0720c071f77130ca074101e9d8c77063c10f410d30e0fa7552b1b)))
(br 139
(br 140
(k 8 12 0x5330d968a53332958b69300abf650dc7cac93040bca94bf2ca5672f60cc1e71ef1c56c389429f97330ff32778dded94acc40bad8293b43cc4168a5da1e473e274e41e42507a3dab303c17de881f3a53267a92fa20bec17de8b280a3e561602e4c1fd8a4aca10ab972924e3c2efc2900b4cde4ad67030a16dac372b0b1f1670a37ca42c2a879fc42f782de56c351de0b292d4dde4ad942902c17c2ca7be4c595981655292d9d11)
(br 132
(k 6 9 0xae0ae52d615ca402cb8898319912caf657beee0cc2e0b4cde5de9239ca40f0623e33f5234b9f)
(k 8 11 0x1e1ae4c7b07cad27beee0a4657f2b07e4c2c00ca41f249185cf92608c7c3c807dd18b4a524ce7f1c3488811290f0031f3c94803296b0791fbf00c2b1f71df7708c079a40c198bece433790ee66e22249807eedac1f0f23714b9f053ba0cdae3c2b05fcf27f094cc81a478282268b3cac7c8c599683e5601ebe060194e74a64ca123c2d2994b284207f50ef2660caa653a2358ac7c99053a237f83ec6b4f01e460e774ee5242062fb0b57)))
(br 140
(br 88
(k 6 11 0x568f0af62689593ec1f0080fb0ca2e329b959ae192e4b84c7c3cdf8106d25ef21f965009c82de33ffc94793443fe05b065e7f2a87e47925d4a01f79ef23e01e38129)
(k 8 10 0x8f0fd54e0d3c6a33315ca333d10094814dfad8071a8af7eca012b08cca05f726662c452ae3295e892603ed5cc32b010b3905636158f856022ba7d6a0b9180e0491c9df809f77e52b61a81c5795d96fcadec0a64c4c292d10e66652b977725c027466653de149c4ab0f85ad85f3919879191e57dec20dc81201c3715713f2e14c1809f74df0c82021c43e52350e2520c91d18f2826605f64fb209467735652b31))
(br 132
(k 7 12 0x2485185d9fe92f6064a41925ab80117ca52c1c744a64c6514706710a65cc413ee8d245f104c52cac4dfc0fe520313010a434a580ab912006be0b8ccca626a3ca0e78bf6d33e0c193303594a465039de89830dd2c6597df2b77033a3270332577f1967469215819010024e87e5294b9f)
(br 138
(k 7 11 0x162f60676c442b0b0138997f4ac04dfca4641394906c52c329dec496259180227ec40c4fdf88ca6178f94888282902252fe325383e7f06a22fa561625cfc9826774f8b60fe40ec4770bec4009a80dc436ddca1b11fcbc4027026652f37e22022f221650421fd022f2266600ff8f0c42226ca158561593ecd42bc31e4a4cf443e0dfe0fb026524202162fb)
(k 7 10 0x3492e3f912ee261485c9814c1858529614a8d267c0937e26258414bb1058f95811b170c01290b93026527704d2c099481333a3499fc7013008c74b89998becac0188c167c788dc4ca39f0060044ca5de5c0a46a265603f25232960ad464fb0cc09f9d7271301290b93a7))))))
(br 142
(br 108
(br 85
(br 95
(k 6 8 0x13fc579987fc21c09dc3f26387f0fc8764296be9985fd73843e515e2c0843f13142d0aee6a2c614770adfcb1ad396f)
(k 8 12 0xdab10da063a07e43c0f00c74204740d0c0f0e81d8b57c1616c481a19bec140c5810fc8eb2902b1195cefe03e1f981c50f1fc720adfdddbc443f815d7d8ddb28564305607c7224e00f3c8521b282a284551f2da1df2af6d06d17fbbe415fae8607cacb62538062fe53745fd20c08a193fc408185f2b29b47423e471955f48f9a5b100d0c7103a060ae0a7e42d972c95c8872153ba652b7f1ba860b42bb807fe8a94f732a855afaafb16f35))
(br 113
(k 7 13 0x6a02cce87e40d542acfb38782b037943fe10802cf87fd55ac4c883657bdd1c871a9c5034cb62818984c93ff2c04c0f959522420cbca07026a4e0865390ddc02c4c86c40cd416a9ddc086740c7b62aade2489f621847e80207f50c9ffca0fb0bf4270922643620603cb532ce028fe5eb1092f6056580527fb6a1b583e898160a42086c4df6116f09)
(br 134
(k 7 9 0x3542cf8c8b7878c8e7857522054a3ed64e17ec9a358356f910781aa9820500dac710e205212449c0c04242941ff91015326a2a5892a021200922b1352700a4202606024e5500b21010902656b1356f85)
(k 8 12 0xaade378649f1c194d0bb27b10ca9a10d942654329a8c93e10cb674cf21d8b7e69a21798ed334cffba352af05a43af0af2d2f5f052c49a2c95804b1c77b354bb3949cd42d550546396b78556f2785132a40a7b0eebff016b4272c8f67afa34c2e057c17d4d78de379381a1e8351f776088e75f0345fe8fb5b1bd2bae1ea14a917e4a937fd7fe3ba3ec7762be938237786279a01ab2cf2b0030bf5be1404860be945f0501aeb57d66c5ec42958278501133fe8860681327852bd3152e2216c5ec0656434278513c73937))))
(br 132
(br 98
(k 5 8 0x21c2a055054e620821ff0d0c61413988822b1e0ff2b40ac7b6828a542d3832494133)
(br 138
(k 6 8 0xccb4017f0e2332d01a2081808a9072b7f1300903b6c79521c82419076d4f034122782703a9077f4308f0d392086d00ea4ac78b688f03a94307b1)
(k 8 12 0x154b12a524f40731e6a0206b520e8639c4c1092b680253ef90ea5dc1289839256d54d8813294df9c39ad150304c136d548da03fcc46d7b0060fda9e7162f6428e1590d136380ac28996353a6720fff34b69a9c21a670657f130645615041a61db49160b786fe08faa8f61509c277f0dcbeee270b4e58854de0c832662380313c1a97f19c823dc9f91c5eeffd7fc9acc109b1f5cd432899286513196d072b)))
(br 104
(br 156
(k 7 10 0xc70b55c1e24e5e3a09c9e3a063583a061a8cc018efb86a249ffc06db8a0e861027b23818381a03130071d6b01e0e1d2d5397bf86ea703bb8556f015aac3d09b8aa0d40c9c019a955bc74cb3558a560ac2d430342fb83688d08068557dd07b1)
(k 7 11 0xae1b06f3515c4ff2491e060e860a0351dc5870f5bc12ab8cc360e262c6646593faae1b1989932198983f4c4b10142603826feb18ff70cc00c1d0c14249989e280fe5ed5c0263adfd0263abff5733312c40de6a3a860a0fa3b12378ca8f39154755c4c874c0abba6db1a10d8364799007431d0506d351d77b1c070e8d9dec7211371))
(br 96
(k 7 11 0xa8ff2aa13456aa23c55bc02c5a06aa3ad210444b6839598e18858e9a817ff14eee16d5088fe13758ae216221090c710be224fe10b1941c898b42d211ab7844566438858221bc3f6cd1d02d098ebb82f8484c5095ddb46f1beb4162a0a3786d379a8066f07888382b5537a08da019582adf4e6291ea72184afa21c948f55c50b1d1f)
(br 144
(k 7 12 0xb06cc7aba181d8f0b711bc0189a27a7ce571f67c42b79947102d3fa79a760cd33c25f74c2d3e3a420748465336d02ff2f968ae2d3701e5a10c0dac1c19d3403430b21e7c747c4394e03139502d2129e24410b05afa87099b81b7809bec78320e0990e6989f39b888950311ea729c3fa0702044b54f0e10a6e0186f85d5365561f71e21f2823fd91e6f2ec5139f15)
(k 6 9 0xa1e108fa673997848409e28a9d2329098a2a15e7c2389a0d572113cd3b066321f07c1fb105f48322a0e067339f1f0ab3e8e0c5c216b1a11d))))))
(br 132
(k 6 9 0x12a35ab92a14ab81206e9af657beee2f8232def01c65551bef6da6e2a1b852410790f2a3a434333a83f47cb416998ea0ee3eeaaa82e20b4cc4100c87d52399ef9f)
(k 8 12 0x3d8f82c038ac99333e0bdec13edac2c638a80e01aa85958295f3b8c781150aa09950b9300c3e979f05014f501b592605292a52638878472a08953ea0503c07aabbf406f652084be0a296b7f0b407e8347c0f930cc2243ea84399aecbbd52399082ea1aeec87d5230549b8cf8298f0be10e2f0cc847994b41b320d612ca1ac0e3c3e0a464a874952d03f910879480ff187899f1072b930b57)))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed3 : ClosedState 0 238 (0x20020c000000000000000000000000000, 0x25c7010000000000000000000000000000) :=
(br 118
branch504
(br 115
branch580
(br 106
branch616
(br 136
branch655
branch701))))

set_option maxHeartbeats 2000000 in
private theorem freeCell : ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 127 = false → c 112 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,false),(117,true),(133,false),(121,true),(134,true),(128,true),(137,true)],
      [(111,true),(120,false),(117,true),(133,false),(121,false),(130,false),(128,true)],
      [(111,true),(120,false),(117,true),(133,false),(121,false),(130,false),(128,false),(122,true)],
      [(111,true),(120,false),(117,true),(133,false),(121,false),(130,false),(128,false),(122,false),(129,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False := by
  intro c hr hb b0 b1 b2 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · refine use ([(110, true), (127, false), (112, false), (126, false)] ++ [(111, true), (120, false), (117, true), (133, false), (121, true), (134, true), (128, true), (137, true)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (126, false)] ++ [(111, true), (120, false), (117, true), (133, false), (121, false), (130, false), (128, true)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (126, false)] ++ [(111, true), (120, false), (117, true), (133, false), (121, false), (130, false), (128, false), (122, true)]) closed2 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm
  · refine use ([(110, true), (127, false), (112, false), (126, false)] ++ [(111, true), (120, false), (117, true), (133, false), (121, false), (130, false), (128, false), (122, false), (129, true)]) closed3 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b1, b2, b4]
    · exact hq q hm

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  exact freeCell c hr hb b0 b1 b2 b4 hc

end OMA.Board238

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H4 := OMA.Board238.result
