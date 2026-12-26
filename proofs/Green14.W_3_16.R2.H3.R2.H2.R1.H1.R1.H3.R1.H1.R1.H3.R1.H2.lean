import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @jmillertasirio
-- Credit: @bigdegenenergy
/-!
A stronger result. We leave cell 127 unassigned on every input board.
Even then, no extension avoids both progressions. The final theorem
specializes this stronger claim to the stated hypothesis. The same
initial lists occur under another reduction in PR #348690. The search
here starts with less information and certifies the larger cases.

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
def choices : Nat := 0xe4827e7d7c797873706f6e6a66640c060300e60205ede8e3e2e7ea0809e50a7f07e9ebec010be1dd040edce0da15dbd114d2df100fded80d1112d01613d9d6d717d4c91ad31d1ccc201ed526181bc62728ca6dc8c0c71f85812230ce19cf61cd21bec2cbc532c42eb77624bfb0bbc129c3bcb62bb86723b42f3668383325422d88a6376584b57bba832c862ab2a092bda7804bb95a98474044ae74603155af8734a43ab15c4eabad725e973d4c39b37563969f8b6c53699056aa418d3e715b57a289a84d5f8a77543ca1ac43914f35a550936b5299a3519b8f463f45a9595d3b589e499a9c627a488e4a949d8c95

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
private theorem branch0 : ClosedState 0 238 (0x8100c400000000000000000000000000, 0x2872010000000000000000000000000000) :=
(br 89
(br 137
(br 128
(k 7 13 0x237f7640087d18020a05922320eaaa01ad00527cc8d4d88331ff41dc0af5bfbb23b491a9b10530c1992353620b468f36146665105a3a581be96a414aff3ec91eea17c1f62fce9bc144c0b415e7ce014b402ad89ba82605770d95b0f05ab60a0206588ea1dcb4ff6ba00602fe19ba878de37007ba6f7516828331fe88671a0181d756f0527cde05ef43fef2d558f83)
(br 118
(k 6 10 0x1bdfac41602a386e9d0156c161bbca683a23f6ce0c0def494372eb0d945f1b82bb80611cb6332d1bbc808163cc18478d60ab77e008861fb794d0148f790375)
(br 138
(k 6 10 0x2e27cc05ed1633a0b8580577370055f3bd183f5f894b0dcf7928e2746b053dbf8476b4a8568b829bbb818f28f274b44e819545c6f1b83)
(k 7 11 0x4f8e8dc3293a757c8c02156cddc1d08e0a775f234ca8f00cb6246c6d8e74b12d5ff8626826963352328374dc30169a02c5fa414b07cbb86f26bb8047904f6dd46c2abb8046f8eec407cbcbac8998065f3d9a4034100e7419ba8f5057b0111))))
(br 158
(br 141
(br 60
(k 7 9 0x5f1c8bece04e34fe623648cdc227cf9c07899181e1bcdcca3fc225ac27f85d9c7fa03f36a10ed47fa4c8868fdbb5f244be6e662d7240ddbb5808ccc4b3be807aa4cf9574d016db2307c8ae00fb8984915039d)
(k 7 13 0xe5265120966fc4ec0b8285f2e858239b9df14d26c64a6fc44dca26d7c4dafd193a0a4ef8a686706120912fed03db06769e29fd02c05249fe746f469a2a0ffbda13013dc9b3fd886d1015e29fd0046f469b3233ae4b90ff892312711a2efa17f6e25aaf85fdb887f4cc2460c3c0b3bce7e09c24018a8b93fdb4664144e928ed221384f883249e0426249d831b))
(br 140
(k 6 11 0x1dc7727f8961505068adca91a273277431241322e5b2a3ca480b7747df98365a8b577c90b35a767c0e4fd3423c8a5ec87ff31fc4b996b11e2d159d057d)
(br 142
(k 7 10 0xae460b45ddccc079dd0c9412bb81396b7838c492a18cc8f4472812ed9b0a28e97120be63db64d88e964db57d0661e4d3c512107e2bb6a4187f68e220dc6245b2b871575db509bbe1edb4701)
(br 138
(k 7 12 0x893b7bf9e280515ed01502bc51252763ba242a0a9ff28911d9f8f1911b9b10cee219dc05a9892a4552d1c3c77cec36c43344151ca4ef24067727e761b9b0d6faf10671a1cbec4803ed05f4b533054b9910caa3cccc6b43d1033153f8d16dda126a4b915470583)
(k 7 12 0x3c4ed23c887f4042588e0a1251c261e037208e0a15431c49144da8419c935c425f127e443c370501b1001f13b1da13010fbf01b998151de416998f1f714899ca488a423ee12253933e574701db)))))
(br 88
(br 172
(k 7 9 0xaa16430622a9dccc2cb41320a720299a882ee47d06ea2862752c8321d78a83905219f45c8290cfbdeee060a88303f7e2f21cc4859e205bc3e2aa11db16c5698f755cdd7fe84a2dba4fb5a33774f15b3e84bb8f21bc28fa9def4b0301)
(br 179
(k 7 10 0x5c8b455750a2d6b9490831a3101d03b9f105062161ac16be11037d03a5fb2fc8c1d051d4efd0e744310d60f752723d70f2462e51f73e468fc099193ba85cee8bec157cdd35c4e9d1d0157c5d945b6d815b9374c43c1d0502f0b0318c4812221780655135c44d1d25f101)
(br 193
(br 149
(k 6 10 0x50061f065b8b69d1d37f81e258ea084d02d55e401c193a3119ba878ebb7ae04f14051284b8131ab81c49ae1d0035bc5172ea3a26b892f895a090075a4bb711)
(k 7 13 0x16928eab90823a2778af51a5aaa145ac030aaea77720570325890b490b999510942adceeba82d96cc817a8cc8552c23c763576ee060a17dd4db0a36b72bf05132a25b854b7230b0477204f3210666b4ecb5d554cc131ba744c8552c01ba86b5104c0e6744fc57854ee0603fa82374eee801d6e88ea18d053a2a967e0a358ee169d25431d457777d))
(br 186
(k 7 11 0x36c4151062461600993c49885be8379905a1968ea1da4813bacc93226cb721442dd157828ca2e7dc169604d0ebc542da19f5d45b10c1bf6b2ee80b577d770300a05f6b6ebba3cb6df4039d31624154794d25dd4e9ea712ff10f1393aaa8244bb71101)
(k 7 10 0x3bc68182816058180305b9490ee37f82a0ceafa0ea0b7e2da25e2098a85b057716dd40d0c0b04e6e893103775271d676fc370dc962a770304ee5949d0dc18db9bfc140f83135728d16cc5d416fba2f31038913409a3b3a4aea03e74718d5c9c8e2ef31f101)))))
(br 81
(br 179
(k 6 9 0x24811105447462f10508371510be422fa0145f21ec5f21131044fc291135a83e12b68dc41316d1fe2748c25f5daab86a0160c9d29eb03f5dec14a8d8c83eb71f101)
(br 193
(k 7 10 0x1eb7a394936c062aa88281ba886e07320a8d7324a06e069d15186061ba8cc82a18b90504bb9512e4b7230b553303a46390281d15037d1461498b88067bb904c9bfeb506f62f906a557b146c6e3e203107e8274c89034b1101)
(br 172
(k 7 9 0x51ad25c4843bd10c0601a8828a2fa2a00c31510500ca2fa289983756a8a1cc85a157c4e458dd8b4cc03fc4950cfa460afe2913c6e6b408bc47fa78e8a68e2b90be413fbd663292af8c1822175ea5a2e863d6720ceaeb9eb7bf14b01)
(k 6 10 0x18817e25a1ca49e20a20d4415030239d35a896be8a24c8ff4416f89282217dbc4150c037587fa00e75ec0ff4e12d384e4e17bf15701f60b6d988163c818be40b4e8ad9903b901))))
(br 74
(br 179
(k 7 9 0xb9f104412dcf882818aa0e74524b918903e20aea0882f97fc15290317cbe83a97fc460317c8b109b9fc3130f01dcb28710bb467e7bb90be47151831dbd71bee5d30ab4a0682222e8bb7a551c4d77b25f101)
(br 172
(k 6 10 0x46161dfc40af88281822018be5f4db2e42ccc12f888222863b8cc25bae742aa5bbe7c433071859df19105d393f28dc4f62d82c259df1b920c9df117c8448156cf206db1101)
(k 7 12 0x9a02328c50613ab8f691c90059c4895c0677c40aa340c0321a08073a3d82d97ec9f220828073b1a13e40a6201897a6ae02223c8867d0b07b05d3016f6f202056b506002eef6c326c9a2a52264279267f10317c81675007f7c18580c13aabaa48d33c40d6c04426eb3227c0caa1ef628c3e74041d4e49c139d65b9)))
(k 7 10 0xb02cb40068f6e448f10d12059912a829d155101c889e157d93c818088816059693a06268665fd4688333bd9063b9d57088db01f490b3b2203e2264e4510e48f050308c2dbc24a6544830b3303d8781456744eec93a1e060b01b9))))))
(br 97
(br 94
(k 7 11 0x1955e2d1ed640bc4e4a1ee1c25db876f632ce9221df419af2d11c17771248d654467004ec579d8ce3b3f3d174c94d95e963f3b1907a25af2ff10fa960fe5a21809f9643434cfc350434c527e1d012bc011d0d2f1368e06cc847514b3b11)
(br 99
(k 7 13 0x3a9facc3b6b02f516ddd806018d67e7a0a8c803b928c38665e92aa05f727a179282f515502fd917ca18ae3f0a5e9296b4ee150b3a85ea2aa666e1d4061d9fcc8ea030f1e45f216eaa5fe20219d54ee11c8f99700fcd06a21e9062e2f9d8491db58266aa50fb959)
(br 139
(k 6 9 0x552083a2200474bbe20023ad60dc943a6a0eaedc819968883a00dc8011d115d03901808ba410eb3fd5f72d67e0fd0401a0889822d0f562015b199868f13b959)
(k 7 10 0x372f0fc03993a43f9d1787dc80617bc8be435155ea5fe24b957e61bc38aa02eaa666e961b8f417cdc5f24a157e6a21155590fb4648c18a9b66d8c8593b072033f5d02b3a0fcbc0c3ee4df25cec5f203b565e0973fd30d5d110141))))
(br 105
(br 94
(k 7 14 0x3f1087e24a2882cf103006223af884a6551674912a7e0345c5e3fb03197b873de2318b8fec8c145077413438d0c62e518162e7e1044417f167f09e8db953d4c579b845d9e8267b584bdb69053c54667bc4bc4117034822082ee91a02ef4037f3d3f04151cf037c496bcb4111073c41a09ad441b08812d7875073ddccf7559)
(br 139
(k 7 11 0x8809d1328f57c068482d8297477723603bad1bb91152aa80a173e20a3601be2ba7a01445e27f1c23a19d28d2b9113d0824e332e42719a088813970680acd074f6e7c46d54b40173d023a1046c79058be40bcf5caa801d693554db268ba06822211ef27e3c9387e27b909a9b796f83cd5c29de78673f2d44d8487ecdbab85335f59)
(k 7 11 0x5f4911cb42c78ae86cbe066e806aa36dde00fa44554550abc5f304ac9dd28e112acaf80d2371b4aaa00dc27a00c44155e106374aaa5a2a8203ff2aa083341794aac8dd11358cf2a310306c675f157c42c18887111e6939f7e0be46b014750cb74c2aabd04d6124459c0e64155040c17c5f21b490b154d)))
(br 117
(br 83
(br 88
(k 6 10 0x4d0ec270901613e4a384e5e244ca880c9285cee0c8ac4859686e85d05dc0c8482e822a061b702ee36d55a566018884d0b8901)
(k 7 11 0x4e8220644969b689045a5ce0205db21b7368e13977b0a44ca8803b6764d8919136ce1decf9c511e84a331219cc418b39e9b61113624640413b1292a2226d4644d0886505a6c4b388965003dd32da8ebb533cabb8bbfa284e4d1993e0aa03b72e01c1bd845155f10b3e19302028a1a6f2032e2203f42e33088db3b1989091329a0105a6d8098841bf96a89924d19892f))
(k 7 11 0xdd9a080617d87a27873287b516d99875095f8ce3b8b818be9f0174b03d939e5c6635544483f455d0896b517b6702c9ae702c22517b55490441143044463fd46857cc881927231450c02c5f29a89175f13407fa7e088b8c64ea3125e0ff51a738b8bebc17178eabeaa5a0724d892a8d876b30929a1f829e5ec5f21a834d2d9d346b6e1aaa8d34d44978bfd30185f7a435d1101))
(br 137
(br 81
(k 6 10 0x1b088afbcf009f44651d2d06a2088471720c95447902e7918220893ec251701eb3f4fde43f05c954572fe20cab25515c8794b11a97b224f60ede496ab019126486689a9794d1101)
(br 77
(br 99
(k 6 10 0x3bb38beb335a881faf8b13d1d8f17c5c6b0f1ddc838dbf568219dcaf9566a06777bf08c32f200bba1919bc87f50479014d11)
(k 7 11 0xa3ce578fe025780dd46c58e78022f94da51d306031639e9b661386a6e8ee96ac0bdf8791feba876029a222683fe3aee83a81848cf014d11106cc025073c2e1459f2e17b3e75d0118d0b8186696088eeac110dfe917cae4fd1a1e6ace913cf04ccdd4b100c2eab5104f3c674b93eef3fb9e75f))
(k 7 11 0x33650b0144a6ebe12fba7a2519e7a430061137dd054111fea00d45159e014ee029dcb7d43acf411660a13259345108918ca25775f890c60633d9c26eea24fd743f33827621dfaccc359f8ed443fb95fe705f51bd02244b38df743b269fc68268cd886e268cbc9637254999e83500c32334d37057b)))
(br 81
(k 7 11 0xe238a4805144974cb4490922e6ef61b809ce23fb2d09ae2924b1246268227bbf0d989cf2d06b6196c4a8869889b8412d8900a6ef6073228b3ccf3702c924a0c88967bb0dd24f416d78a20337051504d08abd883dbca68584d110f2f62f9093124485b890fe8b65a239fa6175c42f906e0a0b6af97189570301)
(br 104
(k 6 7 0x782c3fb9598cff12957bba0d33ecd74cf1ba2e33ced9e34672cc8c1933bb0f4b319026d6388fc9fefb9cf495f)
(k 7 13 0xd9da0da4d281a06c681a9208a6c2683370ccba00d13e43fe5799712e88851b8f48ce940424cf0480ff6706c8c093333de20219ed42fdc84e224605f992fdda999b8b71b5299e1b037dbba07f4af82e7b7740fe933ccd7eb42ef8866be1292ea1986619f085851e786cccdca33c974331159c33568ede945a337110330537b301a020bf14d))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch41 : ClosedState 0 238 (0x800100c400000000000000000000000000, 0x28f2010000000000000000000000000000) :=
(br 117
(br 91
(br 119
(br 148
(k 7 13 0x2d0b42d3a90c7fa3a00aed908ed2e44360e85fbe17db894441297b8dd805913882f2cc882e251b210300b22128db4b91123ca26a452c5c8436d0c7fa177123c328b82888c807f8d83bbf3d091f512e48174d3705d92223216f0ca58f59ab)
(k 7 11 0x11c050315157926900c876c0b02c8c269fed0c5584a9a1608e7fb9b1aa198b8806248581343c95b4490b3108a8f0b054ab315342c3c00c24540845d9fa12c5e3c2c1409024fcd2049b8876c646c131622686098a8884a0ac8886448aa38320aa3a58160641f287560351))
(br 139
(k 5 8 0x3f07d4646007862217c97eb18d112da2249cf4b484db0f40c87b108c425a0f37)
(br 144
(br 141
(k 6 9 0x2f9591d0442517c9b84e0b8629f270ed6eaff57e9b60b99fa0a3f94490902216f80f1b2501c42174d71)
(br 69
(k 7 11 0x15a1bc906e6c050a20a6e08e0aa242594b08c03c4ac82285289b80e5101e24844503c6c894d7107d8112302312b21ac5f211370170533f47f20880a2f90383fc3582a882312420181e360be535c53fe18897120f09633b6afd)
(k 6 9 0x5f2433626c0f93b5b898030866c9c03df104420d4124228d680e77be0fbe3112db2100f12b211832b237225b60ff6320e420fb01189231b8db028d844844359cd4b)))
(br 154
(k 7 11 0x1211589a2232d06525c44d8c85c8f5d86c8b8cda8e9224da384c488ca6849b87a5f80c315353fa690752c66d40bec1fe1124e1f94f9e97e0f2300c250749f62fb1882dd803e18b80723892545a9f8bec253130c12d7fe322fd17052d00ff0bec942892cd83c71894921)
(k 7 12 0x3b0e1d83ac884437101c0b038a21f1d590b4430581c65c4bf2ff6c09a3f9649bfc17a31b0145f2710b0b4b2234c32759bb0e2168bf084e168be495247ad82e7c250ca2fd172449a894bf719072123)))))
(br 97
(k 7 12 0xe2f905f20f6b17928a5ab07817cf79da08110fc483a83ffd46b3f0f80b381e0194482014b495b4eb5e0b9044e00944010b84e227a960a80a26c03c7f2c88a9f813f7adc8c110eff4791154b191443b17c82d17116d211e7b612c8454190beac4b0db031aa59e8054b190ed1e1c8028bb65f220e188766b450851e896d8c9b444f784931452f510846d350453b072f114f)
(br 93
(br 139
(k 5 7 0x3db602044040f37230073d01430619e948eb5c0140e3409014121)
(br 79
(k 5 8 0x2bc2731228bb23c1484235905e0a233f8212321c7808e846448c446421a64e12014371)
(br 73
(k 7 9 0x700e0581c7f24e6e2680e9603ac8e84d570ce1d4dd311403f20e872d1d238900fc8288c7403f23a0a563144311d283b229a6e11896051d1b908a8315ea883a1b10f4946088e86c6a21cd6d)
(k 7 12 0x5704809b4dc074be24310b31e3a0ad34dd0f5c5a84d1d012f0023a46164ff215966f4372c9184d1d0122b4d710db6994849b80a1c2849710bc925600b6c3f811231d0102317df587566261c206d4ac01d34dc1d8111e3a372f010c402f99b13ed020fb013f57804c049f6124d37490545))))
(br 89
(br 79
(k 6 10 0x12c07173880ce2938d91223415be0f9138f383a170c5c42b4fc15b61791b306c2c8b9c48cea2788c4f7f38eecc405259641cdaa3c462581cc40a3205d2c03ad1bc5a5)
(k 7 12 0x918027fd00f5b0107f8d82d8bf4b13fec6b680e510145f34603313b63689e320e01c647f2d4b4f412a0e32562d6515031e30f34b190ddba781987e96e37b506c18b2b3464ac4700cf43345fab35ff8c968a8325b83fca20b52e25b414bf1364b67db84e200e2fd3152c3f23a371909a3ab21b454598a93c2c188dc8fc919072d2317))
(br 79
(k 7 11 0x9e861706c0317c8262b45f2078b9a0b8367113c5f14389d40c9f72a388673b1c4740422b882e369eae4185f922782b6c4f1791b30369e1c59c048f591c56238d781900a18438f593f01c2f938b385f1400b382f95945a50051d4f00e164d7a20652f349c1d174f510763197f78d9b617189b6418a85c8c2046eec0701437189)
(br 81
(k 7 11 0x4f2b3701d2b43d71a600a5a680e9e8a06e4a4b4d043b50292b68136553e6e03b8a1a78b8881721a781721a7857dd690a02e70e22e9e9fb573bc2ba305c83434f91b303b0e778748369b9c6713c041dc439a313c720ac44775d0c24b88fe5601517f9a4ad2d3c00874ac1413acc3a2859eb00fd454f0b511232c93c1521958e88d04a2b6a6243711789)
(k 7 12 0x71b4150e9a2eb309412a483f449225fc2252784224aef43b44bf83fd1fa36eccdba54f67022da5e894e341bf8a9122542c13dbb34f05a0fd2fc269fec65691902a625b6a36c6918b80041c569e278c8269413b9c26240ad3c034a0769f762b00c48d85603acc09894f174371)))))))
(br 97
(br 94
(br 93
(k 5 8 0x8a01a585702a596852b35e0f6975e5e1a64b496700c1a1d40c75294baf6b)
(k 7 11 0x10cec6b250856d3ad785ea60a3585ec6039d8084201d643ab5a4929385325688108a818284229967447b086945310ab9e89e590514cb72165330067f530153c109caa60a5a13d14f6b20e2e1b6a6008152edc0078c4bbe0d4101a0020f920041f858d2cbc12dd89612d780eb23204c8a4b67013b110943bd2d044d8bf48a05fa8ee508a59d8083b6d1044e254b21f1))
(br 119
(br 98
(k 6 7 0x1db6c962fc33b7560145db636cbcec4c3514c533f911220a96208a66a0076cbeac1e84ab356013b07)
(br 138
(k 5 7 0x2acec490ea937a4a2ac765e12564944324964ff440a82f078f3b0643b91db01)
(k 7 11 0x182ed85781828a8763a80991cfcf4022a1e20abcaf209f875abe475e32100d7e1414058167fa201fd37192c828b998a5051526bb62fc027a16fcd52b2761acec018f029908acd952153b0506407f91c045314cdf215f30a299fa582edc88b2251868f59d11a4150bea6197fcc88b15357051707)))
(br 99
(br 157
(k 7 10 0xd60bfc4ecab0f8032f839fac817c9a829173b02f94505f21f256b0e411978510167fd683529f30570729a9ab370e5560b4922a2e1ac643598968be43f5e1f88571c1f89ba2cd482d3d12c64543b6d1721)
(k 7 12 0x3963d2ad0ab35292f90635e503f0e07e7a1f12a48a83e876a2e0b2864a0a83f47e839e8b21492812d48541d727b8605475149e9f82a43251565205796e40a9ff880da9d8d6a51243f91e87ef1018706d49b9750966a5cbc4ec543c02e427a1f3306a6e6710839f13b01db))
(br 89
(br 144
(k 6 8 0x107db334ca3592828359b02f666b03ad07882e6f180eca05f240f9b05de28fd0e4a21c809f929d80789ee4d43f0bbc4ec17114b)
(br 149
(k 6 10 0xf0ead7252dc14edf6f8429db9283fc9f62443c7980ca723b66626cec85075ef71c2c88952fc437fc60c75028ea1e1c87aebb722128ebca290914b15393b3f)
(br 154
(k 7 10 0x26c151cec2461491290ec918325052948601c648348878beca57fd8208182969e9f807fb5ff9682838834882818168bbc407f4fc2d0b78e1644151caf05e94079a9395e168b8278f23f4fcbb85913d4b091333d05d940bd982e0657666175fc85f173f00f3611fb7a131725910553)
(k 7 13 0x7980a0a41c6db2817cc0141fb223b419be41b97d9405d7fcc1724644101c1edb273d4b0942fb03c9c139b83b1935896051ac1dbfa169bfd7c5d6405ea41d5a1a80a3283c8a5a0d4c270cd0b221103c9103f10ec221ddc8068f0b61644fc08b287e00cce44b711055375))))
(br 79
(k 7 10 0xf878ec0707c15b40fc9625a8cbc541f83edb414b41900c1e07abf4941d8be7356412dbfb63c4d43cf10948fbbf53b670e9efab0887c17acd8c79f787c453f63beac1d646ac7cd61e09514110447fa6fdbc78c5a0569439b3ef3b3f01)
(br 69
(k 7 11 0x1e2b9578b43b0386a3bb9373d1ca28d5c89720f6b5301a5e079a8568be72404fb07f9b8be40d17052e43dac08978038be4e5acedb4430fc54111a8453f1acd877847d40893edea2fb3702a7271969f9d829e21d99ceb721e0b4fc112f06e5e760be43e6735db01)
(k 6 9 0x14024d80d8b9a01b280f3483e4510ec2b728e9601eca762e4f6bc2e414f4b43b4ed9c0403199443bb937006961a888b10551374910fb95375)))))))
(br 93
(br 157
(br 107
(br 139
(k 5 8 0x13ec3fa07da4d7801a30da539b4910928032121c28bd2ffc0fb03fa4fb4945)
(k 7 12 0x137ac0b1d170163a03a2a1425e6807f728abd4bd824b291c324ffa562612026124d8363b230a0e8070fc874b5249bfd4c5c8400ff27c8eaf847090d8bc5c0b8480c2f1d454d15009572f0241ea965fb648839488e130941c542f03850244d15db60723a309a0eb22697a2808be11018d6350b28a35af95a09b58ba7fc941657c941902317daee8d24235945656d))
(br 137
(k 7 11 0x4d006cd528ec784d018be4b43688dea5a2680390a691832a687e5b474268e9b408e685311075374ea5ec5c03cf93466a94763cf62d410220239f140300d452f340be55a034a17bd60be475343f20443a4656f386a00c745f2020fb00b07da589407d37b451024640f39b40485753ce4db69f80b4d135920f9159a6115ae242283f3d488969159182b656d1d5f)
(br 122
(k 7 13 0xbe2697c8c24988654d196d2240139aae190136948118e95af81084e681ed85fb117e240e90b68050c00a680c2104fb2298d7a4ba8c30ca48ed03ee441b48d2807dc8a966c03eea52d1c1d0ac241143fa560ba4d782e0ac74f70a429a5d9a4b94911cac4c4d14a137221f25b093158c963629842eff1dff62043760ff1ebfe449ed910315)
(br 82
(k 7 12 0x1a61255a6a28ab8509a5e8af6055de6307e82585fb6a222e3696a2a5e3691a0bd7c69e6c3fc1507ddabd958227b01fa08857412d3ad19191e754307b45112f011d0450bd4bd822bd9d68d240762922005a4922b4ba315069bdc0a28d325bd8b88a988528d0441ef2d21482ea072f78094c285dec36948174b1100be28dcd97247152020e962a1b4a401429282db5174d1d21)
(k 7 11 0x14d245403a0fb17f537222a8e26c444c15b2a6817d1a485405dda362a75030f675490dad6a61785e692b8a88cad144d0d0b15a5f0b09a0e036c456f61680383e51c2d3d2b89a902c4203857cd0b2b230063d2129ba80bc1f68aae6d9623483bd8b4eb520be44101bd8b453755b01d3)))))
(br 137
(br 145
(k 6 11 0x7af832b515bd8668ccfa3c0463493ae417b04a8fb083023abf121084c2926c784f838b9b8810ec4af96a2b01c5dade9c4bd91801d34763c04112257c13cd102355f256d)
(k 7 13 0x17c2e3693e0ca7db57c026924e11465345c1b8c8ad7c8c2c8f0320c8d65a893da7ca46b0ac6e329a2adec445c8c0d7024589a9195b4899f0f6561ae04358ea2c491af8380b68a7e639fd88f9ca90d9a9bdd312e45bd01da8b8be2d07fa05f68afece0462fb45eb027c97e7f60ff11817b6352d79263171d8987))
(br 145
(br 107
(k 6 9 0x1cdb6200e470a02478071536d882a0be4db6a322e15226020a484f633b63a8da1e9b5d6341505296425d801a548cfb6534643c7b0640206454844b7b072b)
(k 7 11 0x4644a486bb3a48040b0928fa656f6011130db11c4922b0b05b018915e9824c6ba9c42b5f0f2c45f0b05e2b5f0f2fcc08d31d43e3411c0e2a8d05432463a561f9225364d1122a0ab185962076d8acd4449788cdb179ec074c10905ea620642a1f91d0da3694cf85417c290535c415b386db1715f0fbb))
(br 153
(k 7 10 0x112158e312ae0bb28e34a159a849c574912ca1a1617cebb66d82b2d51def2210d28a846577b17373c4f6105342b57230f6412300ed862084e37682f11500c030f41537fabf64437a506e365365750f)
(k 7 11 0x2b1d43413269b4420388a322d896d85843d4c4b9ceba608c546d439d76cdc4504923195f05f136d311b76c15a2833a4a298811a29589a6ebe2a0b5631a31750f021150f02ddbd30323897e48abb150f2300f237b36c7f63382b0705e1e2afe0543e3d17c40aeb7a712db8734c1b46879a63387a28460f377501)))))
(br 89
(br 137
(br 145
(k 7 12 0x9e94dcf60260f1a2241cf47fe0789c44eb90634f60b9b85617065020f3f5fbd23c6e0280b1a029585dce2044a4f12be00a322ef7520dc645f17c1d17bd251ae720e8391dd703d7c94390dc64270b1a0649c1917064acf48ce30f4198d02e0fb054b2245f050792b6823f5ddfb1a3f01)
(br 157
(k 6 10 0x15af8666d1448c5c2785fa361bb864491350d50401b18d44f4784cdc5c0da1fd098b9b84a6a2477c8d25815f0700c1d09566da2e0b9c2852b19403ee342e4adabe2f9)
(k 7 12 0x8523d8c6a0e0724fb2149c1cbf0b44a06534f4ca163d8ca9f268e8dc1c5c8c6ca246d9f05c5646161985c48c08566a2a49c2e7a385c66a13a460636144a224570a176502785819f19c2e158567a40c6c29124a1225637196523075f)))
(br 145
(br 107
(k 7 11 0x831b75ce50ec9e1471013221bd70132204b880e00f362b06091b850147a066148c5e942b0bd3fa02615c427b7634428c87414134678c3a7a2ef64fb64752ec6d19071d77419369d4fe341b05c1cea3a91e2b078503c567e7a09607859100e03c887e5fca68a9b45c14038c9c4091b655f)
(br 82
(k 7 10 0x4882b5f0b88803e2007c51c13698830452c4c17c8474f3478aba38489e279c8223a0ac03e2f6017c50a7892af9783fe838560280f8809dd13c072b5fc281e4abe360d8022605f2150fdb64079283ecca9a076d)
(k 7 13 0x15871bb4f004010066c010066d2cf40be404247b0ac8c11010ac0895b3634460880c097e98126d0da92bf1b10609dbe59f62fd188e26e288f124d9357c6ca30e44cd92ec03469a1361546eb40c1b88c852a379e4403ad7e2a687ec8f4a36024151ba5713308d0287e4747385f130aa37105f12055f2b072321fd9247a0d812f5a4a5893ce0a1b4a4be369cc68752901f10f)))
(br 141
(k 7 12 0x13e207e4b395028b8ea6d858be588fe40b894f7dc15af94c53e38505350264608ba9fc830b80a26bb085910ba58be1336177cab94b353d0b95f7553d30c40a87e4e205655d66218adc145c1906c2c02934648913414ac557c1b5cba878b32995815857500f0a02a4e13460676c17cec9b60a464ac1c8c2b123ee4a2447e2fb244ae141417c89153b9755f37)
(br 149
(k 7 11 0xcfb8d12237fafec489b9fe4ac1ec543c830da44dcfc06ce22a1e007718f6d9a871150f2309f63f05411b65e9b091a3258194648e284a09918720bd62a1e0380f9504a76722a27ce76c1b4b47bdd1d0445a39250535f10440a9cf88f10f1b9f822f109185e3209e8d317cbc7342485531b672051b866f10f1b75)
(k 7 11 0x1628e6a071bb410afc4543c11ed9d6341b528209cf8ab80a9cf89c230e14e5d43c041272357391d45abb15c25afc89cc281e07c886faf9781e96afc26a0ea0be18af857cdcf417428570307f82e01ab9e9b61882b177b3b4e4543d750f00ff5f02e8e2f978bb07f8df082b4705c36ae0dc8c29a89f0c8e3f73d03f20ff173705)))))
(br 81
(br 145
(br 149
(k 5 6 0x110447408e98f1890f710af466d84df52b11371c49e25b4d34d7117b)
(br 119
(k 7 10 0xd41e1b97c370ad2d230a0d5ecbe4ba21ed646e09867345f572cc07f84b37815f3f003a7ed7cdc7b2fa58b11a95702bf230a1ec3411039a92c687b590e4112548868be3d97e147be13502b3f057230a355f373d)
(k 7 11 0xe2214ac13cfac8ec48ae2fcdc07594b09a1586e5f9dd8d1d61d2b02256b20ba6068d40388ac92bd8be164d38ddd0be570a05d6495ec34caf0a561c8f41d8502e1a045ed8c9566248c03d8837230ddec7e561ecdcf43d9b8355f1fe4bb24ad5ecac14540117ba90517c2ff08abf411cd5900f71bb1c524449c822f65f59256d)))
(k 7 13 0x20cc7e0d57cf52c51250b02f1e22c49be0949e2408928257b1bc68a6a926a7cf45c8c09f0a91810570a6b1a0ad148f159a9e86e076f7a92327c28947fa2be0e1280bd4c49eef61122e2fb0be6b1a2fb44269ff25488015b08926888bfd3f53a60e17ca907d8be4ada2f9051fc5fe700c4d57e913a63fb9cfe349111ba7520b91828d34f9463fd1104c510507fa8dd9030187))
(br 99
(k 6 9 0x118298f774298897c948c1c24b3f4497f1247f3f8d870d4374d1359aa53dd7bc27a2792a184d128e80e2383ed9ada2f41c81e31285143cd01f4ea4cd4f05)
(k 7 11 0x1680e3a8201fd2cc741d140ec1c76057c70a1474a60256b07450eca702be460473405a4946111ac0c154c19094374d05024029b8be4a21606e3632514300507e6f4645619476046e0ebeda1940a511980a56be0154c911da9ff2500fcb282a2819c699454b282c8c0af8380a214dc128767f1a05815f434f)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch100 : ClosedState 0 238 (0x1000100c400000000000000000000000000, 0xa8f2010000000000000000000000000000) :=
(br 137
(br 148
(br 174
(br 119
(k 6 10 0xd2370082834c8bc8c832f33485fd1fa3404f41ff9a48e52857e8a79207ca5c880158d2c1f2365d804ec1dd2805ed1babf713)
(k 7 13 0x1760966a2605690f6d38f3a9e826050ea260507d88f13430f71e7555f7085120140576191f0cc1f3d0c938416d23c043d75559f05c351b4880f87f20f9729a8471a83e46c76da1a44c69199eba80f955acc6a04d935676f61dc4af801475063c23c7d2c7606a960f91d8db68451b89003ee1ab4869013d756f))
(br 144
(k 6 8 0xec050aa825a0fdd83e4478dd1f20d87bcc6489598d46307cafb729aa58220c8b9d8c63a9f994134f1b69)
(br 94
(k 6 8 0x3b1309e8e1077c77eef20987fb238410fbcfb919ee023213d1c0368ff57c9d8787a1ca3fc13d2c37d2b3136369)
(br 184
(br 80
(k 5 7 0x13fc69756f104f622349e53c4f09e22ba1fdec04c3dfd3d7cdf002fe339121c9)
(k 7 11 0x26279ff4131ec791e55f64ff279ff53f60064ff119081f1d1f8064127fba8138fe80c9fb09fe5f1a54f253e4415f6d37b1e53cbc69af8c5751f4103e821a47c4ff7517d3e4413fdd4f64f04ff4103ec52fc87a4ff753dd8a1b93fdec794f4fd9ad5834a08a40ccdc8887da08a49b9167cabec4b07c9221a5d4295f41aba5))
(k 7 11 0x6504f70c88e13dbfbee972218a9748a78c8d8194701e2619f73b06a17cfb84713190725a2be56626d255802751bc91ff83dab167562a909180a5286c4d3c1b0de3756619a644349e84d55d404504ab3793e44e5005ed03fc9ff56aad2021870f76619e8f226afd1046629472d25a2cc36d2263ffe9)))))
(br 118
(br 139
(k 5 7 0xed056d0abe900c3f66977bf0413fd9e9560f91367a0fd8183d271063c3d7dd379)
(k 7 12 0x23b4c13ffcc5f9f34c0b0305042fa0e8f8be17df67e8c0f8324f9430befa1f870fa2e1f57c8fcc034747e7e5c1f4541770f2a513fd04090764ff09fe82094b0844507c433e83928e27c7d1a1083fc6f1e6d222f3a61e43f62586d1c0c049f0341404858c953da1d8762220b78e40d8ede41f21ff8f227d7c2e6c3b0a935e51ff93e07d7ddc0a02482bef20f94b476d))
(br 143
(br 156
(k 7 9 0x79a246d27de84254bce7faca1f1943e6f3d8653ec4a7c382fa78de8f3d83ebf531286378429e0853fdc16166beee4f69021535f278bedf520a2f93c0e8f815bc0f8df563ff5a80d6f536975)
(k 7 11 0x13ddcdb523a80501476d41e9e1a83e16bed2047eebe01b5312de2245d22108da78c8568fe08304d47d7decc10341bc917c24653c0f752ef7e0f8bc9e75c117fd58ee27859b42fbb864696d4b2a4d213c6c2c771900b52696dc94700af63dc3aa187f6a46e17deca97569c1d3))
(br 153
(br 140
(k 6 10 0x7a2e0d81b41bf27c06d1f35a27fa3bc96a5f0de1cf327f8cbb8f723bc80ff27f8080ff23e8f004051f3df77975)
(br 156
(k 5 6 0xdeda161e64ff6d190ea3aaafb875f75f1131e756fa9)
(br 172
(k 6 9 0x6d0928c0a420145dec4487e5ee155dc033e0b86c2c0105f89b50de7ea46447f8f20f90f20f917016be36da961222f8db9706a46f4f8a60f9007dde45f17c6c2c7b13e3eee0119c9)
(k 7 10 0x449d46f078ea6d55411b02aa0e282d7c15505dc892fb6cf8b89f19155d4790cb685dfbbc89f055db687a06cf8cd48f837c3f981417d547f33e21c5dee0587d7c02bc9dc45ec1e7ef8a049abcbad580290df81ff8751fd9fcf737a9c10beee7bbfabed))))
(br 158
(br 140
(k 5 8 0x9848beabf304c6cf31120f979e28867fb04ff1f0b1e64ff4777)
(br 156
(k 6 9 0x1b09e36004447ff921184846da049ec7b450be36049b4468c1fe21e442e8681b2347e607fc07fc3444c501145876f07487454f1b89)
(k 7 10 0x890825f9f1ef521ff3dcff6120353c13222789f120589f0bc56d1b2a47b84845ec0d06f8a9101b23e7920886c253eac090033f5227ea43654c8a5851de93fc00c8a787d4327c06a72417df6443ec8f28ec046265c123627c84f64f9b2a45ff70067c5f4f4b7947)))
(k 7 11 0x9f6d021136f0192e01c482448505bc14763c6e23da4098927c4f8e9b8960f96d5f004e181bc8060a2fcd79f5501f2be3c81bb81ff83e43caae9e0ba84bb6b4cf307ff8356004a71226d21ef1eea033dd83a60ddb51c054489bc869d58ea12261a6efd37e1a6eacff00eb407d2ef60ff13e7c0fc8f62ac79bfdd42416827fa78f6ea7a77abf379c311))))))
(br 141
(br 119
(br 117
(k 7 10 0x81ba10d99064872b13002360e1461c1fd581bd1cc868c81faa827daa91d190c568682c5c6ecc8700455371b0dc437119a502c4337176260d9b8394416a1f9c93de7fa2608c4c2c10e95c4091b37195f)
(br 85
(k 6 11 0x720b00e5c6e078fe024fc436e371b00d130f0aba3b337711908703e6ec3356004e41b379951087b39504c3c721c8dc0d9bb3f4ee0a560ec361e670e42fa24ec3c4c023707)
(k 7 9 0x19c710d9b817a30dc37a3190eb32ab51b301c7e02d440ec6a603826673b09f0b173f0b446811c59cdd7ced069121e06856260a04c6d1216de2e8073b0f18c2b0fc900e1ece0c9442c09d6e09a51b3721)))
(br 89
(br 158
(k 7 10 0x2452c3ebb8184e12cdccc03ecc5f45d324274b27f831e30c59df55f7ee247243612392893b131be0ff92392760e0b82f32052441d2c3c0909859ee7bd0817e20881f7a150dc3727087762d33f7990317d36af81167bd01e0fb1ff455ee0e798ff6188a8371b99039b)
(br 144
(k 6 8 0x993105054dc12c1f22616046ec1602028be6e7d2b089170247d2c13056260f91bed20e760a954075f1b0f)
(br 95
(k 6 9 0x121700e2ece3700a225b8aa4a363487c0f1b0fff680db4dd4b4372b264260f8ac541b070f272442f6603c4c060c43e6409828261e00858a11b377f33)
(k 7 11 0x11047b475b9477920ea5af11597e52c9cfa38c5d421583c0f035f7f01e058283be3396301766ba0faa8aa07d541e2b8081e07da1203e441f00e1e8ff274b3d0dc1bdb9c6c925ed0dc1e4e00d7df40781e5f927016aa352ec3fb4f45f002fa0fc9284bb0586a26bfc609d7cddfc7d1bc3ebabc554043e8de6c3e8ab18185f13989220e1e7fd1b))))
(br 94
(k 7 13 0x175d5080da1091d85d6f174123e34c34123ba10105c3b2eb78133b27f82e86b78ba3e56378123e1d93fc047411175423e00fc9d9745d420c6847c3ca1d305c31a17d2b6704587130e416360c45aba2e011990d5db700d175d27f82b2886801b1e289c6e854c325177cc625c3c6c0f3b0255a3e024655a00e33ee0f3b0e4a1271b7d71)
(br 74
(k 7 11 0x5464dd7c0b9699a32030b45e898cb68f11996ba8714506622ea2e8cfc405540b03554555d0dc0f3b55af9da6d0ad02670d2441baa8699a9d08463340577fcc8680f99019986fda066366e0ebb486332d7514255942272b4609c0822eff0231a310c7a4e95487ffb407f9e232660206e6407cce483600f6a666c17c865320165b3e0f94b6d1f)
(k 7 10 0x1e21f378510d096aa3e4ff2d0361bd993222f155045e24ff03606d9f2aa1ff34e5c7c0414c9fe0d4747c028f8339937552d305dad31a6395307c67c8ed546e64040d61f2d2ed06cd20f996dad027f8a8381b539910c4ff2d01c550ec5464710b8224ff2d6d1d4ce1f4221f753a438aa86f8ca806fee1a3eea0dc7c3953a12312c554529822da4ff0125)))))
(br 117
(br 143
(br 99
(k 7 13 0x760760ff671091245b501f644daca82587aad5cf45c0ee05143f0d44fb3b52cc3d0f4dfebfb0dfd40c9493cc4845c14628d4762f0e1c61454ab80c714f174303e2a037504f675581487ea02eceab4f0a9884ca7d58274f670954fab054624a856a4954f6747ec38190655f6eeda559a22af46d407fc65560395674503b89952af565200ff77ab4f34c57abe509a1)
(br 94
(k 7 11 0xa903b13a91919f25483e47612e0ff899d887324e1752f955c0d7b806cc96b9236260d2dac60e2a02a84e45ae080d51190341900e4cc807c868170f3b0123b1b0ff80f3b0ba2e1a0bc0409191bc91301e76318d83843170ce8a5b85c6745870750cbc75214b4f)
(k 7 11 0x51b94841900d191c4066e640d18c2a318fe46c4c0c83fcc1e9016af5a179523f91301a67a117ccd59e6990a8ae16069e12a437125c872d4e923f655159e853c1482836d77506e8486940187a431d7508a22f2ab8ea060674732029d40c54241b8287ad775211f)))
(br 149
(br 97
(k 7 11 0xd417a79d8386a568073bf729018760ec1fe3a722f91a42f0af123a8ea0b18f81783b180e762789ef50fa2b38074705464844f0c4ea3fb3f83bc7f6823e09fbef412fab15a1e9b15a064fab03d5d17a0a5b184a7602864413d213f91)
(br 93
(k 7 12 0x758507aeb46062ce8a155048c038517eeb460bccf0e21b884faacc82acc8ff441ef006863a7aea5fd6306757e521c9511baaab480dbad6833357b02f2985228759f15d0e8c24dc2a8d81483d19e93e01cf68c313a918319f054121)
(k 7 13 0xfc40cb84a0b88aa9101c8e2117c8420ddd5544f0453fa3ab20428cde7cea66aa5690a08d8074f156ce8a1080e46430fc862193ec426f91f63b819f4171a500dc397eb82f314502f9457b1082f9228a30e1b75076360ec6caff1302f93886d542a0e06c5717c8581a0d98073b05e213910421c9f68a3b2f4f1b0bd6601d3d0cb30d8694fa5417189)))
(br 139
(k 7 11 0x1f19efc06ccd043e060f41c1f07c2fc69fd046e6491259b6fc9103f22960f85f2120f8d819080e015091f1566a095f1b9904aaa8fc389917c8edb6fc1b033411b990337010694e4866426694f403da4f64499218419901908d838393681a18d0c4282371b99514f)
(br 145
(k 7 11 0xbf3e031b58c0e47f7c6c94a86d1fd989d8060c8e4da1fd09f197b95af036060dd98b5175f04be424657db41c67c04d49480c65ecdc11eed322255332366206353320fec07c988366f76bf0700719c0e6e637615e1b821b86e620f32a20834ae27b1c4f6034bc914b01ae2120257c6f2406d2c3fd313f07c8be142a3ab1bb306c0971a537194f)
(br 147
(k 7 10 0x3490a624613fed47a06e2a21c8da41ca34218836076904ff3111a8cc8267b8383690922460ed20c5c43334813a09098805a5371b990f3b441084c417c9bccdf8379905f227f80e42ee4f03)
(k 7 10 0x18bf9a4286645c5e0fc1fe2300c5c030ec35ab5f4497ab84b3708c2e1205c5efe07f47666f56323613fc27f9a8774a2f834b19893fe4455a24bc6c234ed7c6727f833122e0e1560f91908c4b0d1b8ce6295bb51))))))
(br 143
(br 105
(br 94
(k 7 12 0x1422650b4809c746c5d6e0052cbc4709868585e0d0014b2f04c342c23a585798a597809b18082ea61a0aba12cbc0680858004bd8d2d5a4b86d4e981dafc2823eb40d087cb715e5e1a0b73f804bc344c0e016dc5b9fc4c42012f4b3bf10130d5d034bd420c4369883e52c6d072a4663d0bc1d4b05133b170f)
(k 6 10 0x1c83c9903474350ee9ba8723a439c9a1a54f0020a0bc296d055d0d42c2b4bc755335d31e2960181f0a9ea03e2972250d283683af8db422b4045d67f13b0f21))
(br 93
(br 157
(k 7 12 0x2628a381e7a198c81d214484b548480ed5d49abd8371566af7520bfe4b54bd84a27955c0d5eeac1d0261e9fb1a7520b0868e1e5fd0abeba121dd84af88e1781aad539906dbb2354e66fc0107b09d3b508405ddcd5ed4da4322205701097b878ae010b031b466e48420dc85936a7fd13034ba15d4cd664770315)
(k 7 12 0x192327cd09d455d09a70e1aa4424686ac7bd309e55708b0e07ad3a6ea221e8eb9a0625e09570b030873707898a8e22ad5cd41a07f9713d88e8403f13a8785ff310e134236ba9b99806a300e85e22fcf43203c0fc48421cd42fd084e9803a1377b13225ab817a5abd4e9806160c826025f0187c480f1b0035d0f3d7543))
(br 89
(k 7 12 0x63c43c4c270540c230ab18d42c8d16e531705037c60dab806ef426e0cc3da607b1ebd0f0f72a11fe1e7bc66202fa5dad4e985f4f0f130360d8b8240c5084af88c232851c03574f0b0238641ceb0ba2179d634376f46604bd8b82837426e860adf10f9106f320d8981ed6f89c80fad0bc6c0e8c04f89a723ca48948bad31101)
(br 85
(br 149
(k 7 10 0x1c86d1946e55d0cc06a30064f9e55306ff1f86655c0e29c80bab0305f233f88d30184d5f28670bcdeac6771297b076e20381b462881b3213390240c6e24408699c1bccd586fd24899ce20de66ae8c218bc6e2406b8839994a85fd0126e9fb57016124577ab7b1a2690fa54f)
(k 6 8 0x2ec0dd31d43c171205813a60c95c066ef6017c3fd7c4c3c231dd1c89570b1565e04bd81a0332b32e9abb3374f))
(k 6 7 0xbf5202e148c5d0e90aa37101890e26e2f8010d11d37b04b891311c26570b096ae25a8c1fe07374f)))))
(br 139
(br 105
(k 7 10 0x136630ffb4f10d3d0a2030e144431e98a7932510840dcd3b4f40d533107a2a66027205fb69105e4f4208fcc40d5a41cf50e0d47c35315301d32d431530aa7f53030726d019c77e369e0f5546917c86d0fcca886d212dd4cc4b4108f932a20a2aa362fb0dd4553310105)
(br 97
(k 7 12 0xcc4114f3686e8d00d2a453681aa636c68880a8c4f4116d2df11b40886a9837532d5105021911509642870dd4c0c950796998620ce44691f19c032100e6aabe203f2ad307451663e02a0e77e234c1c67220365406b4e9889f9e82a8d34c1c0551870960719c897a5b87fc660d115301)
(br 93
(k 7 12 0x314cda0333066a61b012c55f80cd716aa8da1e54040dea5ee3b48dee4adeaa809156adec19da41fe1a2203a61b4dc6d2d0071f8fec11aab48aa427a0207fd2e168bf2a6529e9b4cc3c030aa07f94cdb7e0300c7f66e1b42b7e079540e3406ebe0fd231b50c152995aaa03212d086f60d10c5f631468063611c380951811098521530105)
(k 7 10 0x6c1b83c6d3c131554433f88cc3c0a62f978b4aae992a23026fe6672209ec335337011ec8d3d0821e139b8d8668d878b5b4f70820a370312220e19c9222a24491c3990417f311b8a818799801878e7c408e983cfc19c89a63119889a62f9090e42f90e5a622a62a86a721ca3c41330f11a3355371b0121))))
(br 145
(br 97
(k 6 9 0x24532264beac9912c5e25446d2642712220c4f4a907b313fd8c83b1748a3a59220051cec009ed597876116d07)
(br 85
(k 6 10 0x7637368da7e0ddec24370318185c48ab37b3311b0ba3897c3c1f221156366e320366f761906e339206cde64266ccdead441cae8be1e3707)
(k 7 12 0xba37121b5747222005316d5d01bbd1bdb4c43c138d8588d07029b9086e1b844041b81e3717fd58364b4717c0c1bafacc228f9970041e0d9442c05701a3110ff6be7e2f57c64ae88c29bcf800ab8342c0e4346d741f1212804720f0ae0981f6bf1a0137072f)))
(br 149
(br 97
(k 7 10 0xbcdecc760bc2f373501ff87324bcec1c718fc6216932725fd631d86427e88bd25581fdd58ef24bc1e4406a08ec6d3508e0e11db4ec067251c2354eee64261aba6495f6470dad231a8c1ff992344c34074de8c0e45ab2f11)
(k 7 10 0x281fc957c23fb00a36d22ace444c51439078631b89157de18ae84711664c4e445040bceded4a9102c630bcece40beaeccdd44310587689114334a1e2aeccddc409b48ab3715663b37106e4fb0ddc48e8c892f04563896f1ba1))
(k 6 9 0x3146888374885c1c489f88c3845471c52a1e0b00c22950d20e1e7a01c5c5bb8c5c831a0a01d040331142e234c6821a12297f0a624601c231a084d236113105396f))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch157 : ClosedState 0 238 (0x100100c400000000000000000000000000, 0x1a8f2010000000000000000000000000000) :=
(br 139
(br 137
(br 93
(br 150
(k 7 11 0x491af88dd917d89a37828abe12ac12ef913af986061aeac8dadd900e03cffd7c3500b1fd1d3351f20fe9fe4ad17cbfad82fca8d98d4fff086a3baf87f4110ad7c8dec20bf817c81cb956048be4ab075f7d)
(br 122
(k 6 9 0x5c96af8be24c68c317f95a1ad807fa49ab5f2d21813848b61fd5f05f23a9492bc13044d5b086b7b27685f4d5b4907)
(br 143
(k 7 10 0x17c3fa3d1dec4bd2f4520ffc8d2435ee89a6f2f8e87f43587f5739b82028f6ee02a48981183ff0fe926a704049a97c4da4ad034d4298298c350ffc281a8bf64fd27c95a0d1a87fc3526bfeb85ffbf95a1ff1ad569a0e9a8c12ffae43527095f5b)
(br 157
(k 7 11 0x4da417cec8c3b109d49520a9bd552a5bec407bbda34849769877b536230d0c4c342990e35ec430de67ea3fc0e87ed0f3c0bec4907da1c695a249a807f80f90ff96afdc80da9126b43666c3f69a2f95b)
(k 7 11 0x10ea40fff680efa2c40ed25887a2606a1ec813039481a7d1d21fb6a409024e704c7f4bfe13fc25431d05fbda01ff1d64d48249a52b67f901d0d27eea42d88e1d6243090241bce438b61d11d8a6e18438d39c1c0450cadb18d06b4b26a197c1ea420a181493e44a871a0707b823364a871a1aca41cff2068061d4dc35b89)))))
(br 89
(br 118
(k 6 9 0x23c1c15be80bda30cd2cff2bf449a98fb110d861ac1d624680c78020a29883816b2b5b0fb2a3720d022da18095a950de3a3fd4179)
(k 7 11 0x35bdc931e7d0549f83b5abc6a093dc8f49912b10cd2024d22ad4a58994a82478895b2080feada1c6808882d8783fc058d0a4ac5b3f81e4a0996c47eebf81e4ba204e4448e4ba60c9f3ae4885627c82bb1d18103d045884e1d682b49da4e4226a16d1e0f23d0a57a203fc092b055fb9))
(br 97
(k 6 11 0xbe749281e03dad22be259ad580d5d175040d20c48885881413ad81283fd1a7f821ed75a2a8f64ff9f89d7c0f156b64fdf98a64bad35b9)
(br 77
(k 7 11 0xa65f17e44a52444e5d530f63da7fcfd7ee45d29874969faf8be45d027e72e6b4d54c5d2c4df0ffc787eb601c3dbfd2bf9e12cd404ec6a44d5b9b02f94d0257f7c0252d563f67af8126a20a6bc95241009cba5eb97c24414d5d11)
(k 6 9 0x26afa445d2b01bbc9387a2d3f5f17c81fc80c8d015d110451200c0222ba0481a836b33c56678aeb4d54c1fbc86b3f1ac9c5f209c26e409c786a7a052b02b67299a805816bcf5f6f)))))
(br 95
(br 141
(k 7 11 0x11266e413fc096fb9154444893fca1f5284ffa6f45c9466512038781e8ff2241f7a4e1bcc41ade86ad22203f5b62a22a99c5d27f8badf721a4c84e6207c3c1c99264b45fb15103527f83f48f79324e42722449fe0c49c857c217087e2fda89fe13909caa89905805ad69096fb9ed)
(br 149
(k 7 11 0xcf20ad9c2aadd1ca8563b68c152439056060ac0cab02a39501456094ffa673149a105db907f82dc1a223a6b1a023d20d253127f81caffc031c83fe645b050f4b7318f0062f907c4917cf79ff42d818e417c8ffa93025c85f206a9622562642176e42f9084115d311745bd48285fb0bb07c3ae2dd195833d69ae78aa451e41587fe8c4505351f6f)
(br 105
(k 7 11 0x3f8f20617e418a3e51f65a03784ba035751f2560be43e0d76b9e069fc7ec42dc84c43e0d3da636a0fbfdc817c8f81a8bf5570a625a01bc36e17fc270a068be263a560a3645f205f2262249425053130cba02514147ec41893fc17caf9680a34a3fa5ff2b49)
(k 6 9 0x2f8955655ac544254488803a30d406420b71fd2ff942450fe8a9b12a80c17cd1f6a482217cfc1c93e634850442fd2f928735a63724ff05))))
(br 123
(br 105
(k 6 11 0x2aaf4835341a557a5434a2a845231d083ba01f62dbfa3fc20ad8bec7414f23e508823b1202069461d05509ae1d1f137566b5f2b)
(k 7 12 0xcebe15695120208cac57eea48baaf0bb82288685f17c3fa492fe893c2b656860450c55491546baa8456baaeea4f68d6490431d411a888a33d469fd2a6ba4aaad8079ea868c088fe50c5d490a343111d16d3613e664490f6701f2a49550d011f))
(br 151
(br 105
(k 6 8 0x5899c02a081f4df12d16c9b00aaa2fb17c91e89070149202ada88085f70db80409a10ba023d3f05f5d3d2543e5d01672b)
(k 7 12 0xba2216af828c5fa4f9125c22d8b6a22fdd11a80d086e2d142921e8465a3a003e68ef48cb41568fd5f2d4955052642b02ca85b87ca7c8ced4b912fe0549011f0ba4c808882f93587c0c2a96804560aef417c8ac0d9e54010fe110116aa85f17c84405f33f323e6e46fa1b85b07dc944040994b0ff43ee5ac41015547eb4022b772022ae645fa1e44492966a2a9825114474b46ebe4ff))
(br 165
(br 53
(br 89
(k 6 10 0x136537856864c81c9903f780f8641ed026de099040401438f0023fd02f901158bfc110307fb4b91047c4e5215534031546f97ed75be0fc56c148be429ef0af0c26417d)
(k 7 11 0x81395afa1d09125f7d0ba0220874560be4040be4059e5401490990d0dc072fead852fa025e89a137d09b2a26e184c92b656863e00d17cae85df1552d01886f8ae8792ead8347c045f0beb72a0481d1f7886ae95b78033702686ad490f2be312d2e4b9ad01d0c5b07ed1e62024ff))
(br 60
(k 7 12 0x38568607b282b2d6f0d261d4cc88926e447cb927f8980115898d1699977f868134301f17c97cb40200b383eaade1882c89131241c9ff7a0059caa0fe3a024ff07fb915b790c7897ec218887fc04863c00838ac17c5f3320be456f26c83a3e41307f64a4038c4b43101237d)
(br 74
(k 7 12 0x28442b904296be85a2e95b7af8be42abe8821aaab78be26e15346080f29088860b5e688752183525f92702722a9153820861f82d77a1bc740b0be48ddfe1a264b43101ed02bcd0b2a664018065ff66a3e431237908cf226fa05fd292b0be5600cc4028bfde6560f96197fc43188aeac15d48211fe9888805adb95b1f)
(k 5 8 0x7d01d2408ab46b725287c5f23f8dcc40412b4656b3808f81f677d2b))))
(br 179
(br 67
(k 6 10 0xc5946f0ca624ff0ad27f8aadf6237554147d241f5e59c6f2e8df120de2fb3127f9f813ffbc1f62489ff3e2e82f92697474513caab7818bebcb38f8081f7d2b)
(k 7 12 0x2f9210105f2fa2a81431016f0dd11329080202723b100908be42e90dc84256dfae09b17cbe9082d17c8bb722b6f5f09362008021390b782d65008420a3f72175f4de37af80a3e9f89c84493c8aa7d10828fb323e2f9011ad808b60a074144dbc217d2ba3))
(br 93
(k 7 10 0x15b18ab47917c8022b214dd0cc32c4171208df5e4a12b97114890c43c86f60af9115ccc83101218786928862550cac6f06e56865a19dbc139ba1a4af8af0445ff2131132032d0433603fc74045f23d52443038d1a42604406a4af304bfa215b2b05)
(k 7 10 0x3d9bc052fd0d5820a180a024200242622e884adbc18ad9638604257873617c74012317f802951180243e6fa221583ceb1290942216529409faeb48413f3365d495f6fb909c01aaade9a035bc2d7d5d1088892430bfe0bffba9b012100c964d1366df5ec0b457ba276f0425afabe2f9))))))))
(br 145
(br 149
(br 123
(br 93
(k 7 12 0xe312525082b8eaed1849040887fc0248f9264a68c441fe0498a5204ee89587254b42ff8bec5d1b8177409014a5df346049242245f64a096f224442ea840a1289290ff97f56c6f0882d97f5bc89110ff8de4488b192a1d07a24051fc81d9507512224911ca4bfa0952fcad474446e0ffa30d35d0e15856ae49290051da320a24441b86e960da34d2f)
(k 6 11 0x3c221463a22825280d14934fe26843785fd16fdc3f0fedbd8c38d496c3f38fb9346b8ebadbcac870ff5d26241e57625561750412005e117f4fd6e2434374d112f))
(br 137
(k 6 9 0x3d8dc445b01405fed18d118fa9071e40ea080a431e2f911fee6f00a8e5b0300f520bfd6c7b471151)
(br 143
(br 81
(k 6 10 0x7d11d705df121f51745d67227adea623d45d31bd003e1890ff785d3ff119b7604f9bba90ff32a0fba3712844d11370a4ce06f880191f2fdcd5fd8110ff86e07ea31857b)
(k 7 10 0x3e867ef1b9ec7c0fcce018ef8c79ec841f0dd1e422e9bc89a10dc623e2449f257213f3d03f0aa11820b3ccb8140b23d6d5d1c21015463e3741f7b57a1cd091bc38a268de23e1c42471e71c624677ba187))
(k 6 10 0x3e110dc20b8a3c2e852e30a268a504c4fcf42ed482ff2388eb60b1f07c0fc2889881d7b00b9a3e2f9092241bcf8b4623e1886212892253444bc891891226ae8c4449917c8118f5187))))
(br 159
(k 7 13 0x30dec7c2d02e3e56fa08816ca45df4050168c7b5f1f0e21f571e457a99748d0958480df7486f42b17c826efa619ee160c4adf424f42fc92fa6f0e0ac3709a56490dbd1242b38f39056c7f3c1582fbb7a0444c141ec5e54264a1b85f22b7d0449a3641fd19c9fb9e37364b43733c3fa13ddbd089bd950cf2fdec48143fa1073c0a2fc493f56c2b7d2a44151014135f2b7b1f59)
(br 164
(br 123
(k 6 8 0xbc0f8ae541f37a317c3fb20ac050151db2923fce01f2c349104410223a1a5e152223a23b66bc7cb4618985d0ff4745fe71f08e1ff6b2b89)
(br 143
(br 151
(k 6 8 0x7d0f6263d8ff880608cc79c97c867c32b863568fb7ba1044131760ffe18fad86b5d8f84ce731a989)
(br 81
(k 7 12 0x3703747ccad6b0435ab4960886bd91ff7881a0a9a1ed2c1a358111d0da32ed8e273437034fd520149f2d601b872a1b86e5f93f54952621b86e7ea98ffa3ec44b58deb43da3fc3fd988df041fe1f89f20f8dd7c018f8b6516b0547)
(k 6 10 0x4f92fc4849a905042be370bf421f015e29a07faaff2bb0e245d1b909f9e80287f51f209e18a90fee080a56a3e40ed1a3fe01cdab70c028be70734a12f8925b054709)))
(k 6 10 0x31c31f0f1e85a378707c2f71047e894f662ce714913e17c846623e1103f0ef66e4484d44a3e4248e872d7d)))
(br 169
(br 89
(k 6 8 0x7b1f1e8a1cd2d4d6ae5f092341fcd0dcf4bcac3d17c82131bc2813a885f2d64a06e0e562d1f59)
(br 94
(k 7 11 0x2e1f04e5e0bd8c1f211cf338850f88efa5ae20e73116c2e14bc0917d9ce342678d61a19abf6a0b97d2424b53191b0e0fe8e85e081a32ffd684b887b09d7c245e02c7f224ddc3b38f95822678568ff6b0be0ea08bca849cf088999e5f35c139582b47dddafb38c6b10be1fd2b1d1f59)
(k 6 8 0xa1a52845ebe03cc6b201d64bf62678a2be714919e9a5f0bdc4071d2b1f21c288443ef20f8b51e2eb219b0a5e2f81c8717f88f8ae9707f340b8bfc5f26e6978375787a12b7b)))
(br 99
(k 7 11 0x1b8240d44c7c099485f1f14e684817c7625e23e2f52aae15ca426861c1fe44c3ae8524bb35fb94813b55d8891f0d07eac44355f0ff60b72a1a37a34d2f2b05c028b95912375100d016acbc4c441d03abf762d25c3fc82889955f2b1f59)
(br 94
(br 137
(k 6 9 0x13e2e2684ede3e28c78225db9c738ff78d91f1d0709382a25a1ac1c6b5102ed61f2b5f0bc2e8bb584d1d15f02636f0449f8139d8cbd0441104bcad5b1fcf)
(k 7 10 0x33d256210e3afa106bc20b1896ba5e2e8bc115b1fcf2d1bca117f7b3c1750b88710ff8272f6300e3e388bd8c111487fd1fb7a3582904d3fc7c034bc4c0d388bc7d8c2f978be6087f40d131f0ff8e86209d1d2c290907408c2b897cbc843ec385f67a49830e3e1697a3fcc3b36543fe8240b52c2d0dcd2f0bf7a73abc38b62fcf13a32b))
(k 6 8 0x5afa284c41fd33c5f469216484b50b25a0a1f55cac7ca4188fa834a35908b62f2ac342b388b25a1598be8fa6842164842bddbd0863c096780ff8facad812352f5f)))))))
(br 151
(br 137
(br 149
(k 7 11 0x225189154d11197c783c2f0e823a881bd93fc891c61d7f144b414b90f0b40628bd47fa0225aaa6f17d8df1b1e821f4446f122a217cd88dc222fb1bfd413fc158217444deb67e08ea3122ec1f6376d53e6f7f051f45)
(br 104
(k 7 11 0x5f0fccf2a134887e6b0b42fa0cf92654262e04cbc49172b0bcaa5f018a62aafcaa88a632af80a5e318be92ab7203afe2d9f11c9f248bb5103ad450ff201c4892f22bd70ac1465d8d54d93fac405639f364288ebf98cd9b1031fc2fb14c15245c47e87e4907fa241741feb7720be24ac6b515f1f)
(br 99
(br 174
(k 6 9 0x559b30c5c0f834bc9b121123e588b8380b6247d7cac6b05d55441763e5f1200aa76214e8cff862e237a0145c29e1888892249fa3e375103e052f2b49)
(k 7 12 0x11c7c03f35102eaa1fb90aa6ff588ce16aada83e0ac3a671f5f2d4440bd884556f47235dac1b83bcefc338faf815248c27f85c3c85c565e011d767e9ae4fd2f8d3f0282fb5a8845f427f8fc2e2d45c44f351552c444af85ed4b15a82db3a29583a0a358d6ce1d89bd2240a07ec5ef29219e348951031f7f))
(k 7 9 0x1103403e45f2b67d1f02faa93f75c7d671f40b88aa80d1d1f9f4105b1f511ac560922ed6a23e8883a075fd14eb0e85ecebe3e461ad7d3e1789232af8b9589ff30bc5f179551134530d1115a8a4f8e82f670ac24076b5f1fa989))))
(br 141
(k 7 12 0x182560451f333520b03798eccc82eb79f6a405340f942810110d5d6f3f07d9c04512845f1fb78bea1bd3ed495856111dc5ff0e8ba9942e3125082ba12a9f47150962aa47462a97cb1a1671c43ff6af54cbd0aac6c97f2d07d57510be7dbda92b17e7)
(br 117
(k 7 12 0x921d0dc3e5e0e9e403e0f96b290e95a08a697d4c4892125ad9d42508a9954ffc33bf94a68bbd83e1ec0b4747cf72aae07c740c5c254747cbc0f9ed15279c550f833988dd25741444624bc0e956a92b4497809b388ae8158be5ac674d7b07f9894c82541f65fda32b028fa28a217c87f1d1f41112d61100c223a2082312ce4ff01)
(br 143
(br 105
(k 6 8 0xbcbaa10c455ad99e1a3e2ea8471f1014d00ab628cf41f2982d49422f8f99c8c672dc5e3f96e4f918aeeb81f3fa10189)
(br 93
(k 7 10 0x5e232482f9788ed40bea5acfccf168ec482324ad8925e6797c2ff58fd142f186231fd81b6a2e3b7bce126845e17cb47424a284935022bff2f17537b026e697ab87b575105f461ecd5ae223d83da32c654465eae00a5fd014bf0526a40bfae8c01f6b57f451108e0bcff20fb0ffab127cca88d5ca11e64745a3495b01)
(k 5 7 0x39c9a3dca9127b23570e74aaba8895570b0325cb73d828147445fa357b5749)))
(k 6 10 0x1ce2fc2d24a8f3aa8ae5189b6a990b424ee8b5543a0a24846247c0424dfa24490f8441189016f)))))
(br 142
(br 141
(k 5 6 0x94487a169fd4f9c027b4f4a6ee789e27f91da7d578901)
(br 143
(br 149
(k 7 12 0x17a682fbb1f00bc255f347c1ca99085e076d4a63e8a0a37a3c3916d5f342f15d1d244d14cd466b48be41423a4a3c23c7fb8d237935bfe51cd310ae5e07f029244979cb140e5275e8c2984f299a4767a6e8d0842108de213f3d228de8f1bcab4dcd2ff1)
(k 6 9 0x15cd39a3d00c037b7f0be57cd2491867eede9ecb6ee285acce0123f9a3a17c2478829790b789204bb84d77310ae5e3d3f8213d77057d))
(k 6 10 0x22534450505f3e3141124064ff1bc550f25e9a2a81289391a46e9b420820a50c4823fd6c8957052feb185305696f01cf)))
(br 148
(br 137
(br 169
(br 91
(k 7 11 0x6b83ece0563e7dab7583e0a47dac74e9552d1f435bc83c9c6b3386b8f25968b85eb2b38b47a564203f76ce03e9ace3a25b5c481e97ec9c6b99c9cbcaa09dd2d62a4b4a4ce2e31534296b1fe7)
(k 7 11 0x2e93e3a358f61f354527c44938115517e8449396ebe89ee10b5a38f65ea7c7c5d11350845f28223d0407dad1cab357b0558f271d32248d2abec0893ec35274b210228f124ff23c6e0e84c825a1ad159e1493476242abf81410aa83e9a18c7e7c741f450d792a503a524d1fcfe719c560e84bae412d7b17))
(br 149
(k 6 10 0x8907a3c0f0ffa31e4ff0b48a411a45fa3491e2af7537a272aad2ea4d447d48be46f1a6f48f9f4705)
(br 104
(k 7 11 0xb9e8b42df3155fc248f68c2d084f6a4671686723f55fa33c49ebf96224f983e1e9f83eaaff3e158565a2e87a6b0fe8648b94aac4c3fb97f00fbb168ae8c35bc87eb6ffe7a2be0f81f9f411241d9f1707c7a2d0b63f3ebe0f4b6be2d82d415505b46bf7a318d15b7f9f017fadb0c5d27cc1f07fef07d8f45abe0f81f450b5055407fbc1f63d16afde86bcf1787c7f179fa905)
(k 6 9 0x1ae1706bd12d27f88e17050d6964d5f07c1561e5a7fa20d9bd2d07f8172dd127f8692d050172dd107c55d127f80b8897c5fe169df7653bd05a97b))))
(br 141
(k 5 9 0x6738c483ff38048bda7a083749ff43fef6bb908278389027311cd0827355fe753)
(br 143
(k 7 9 0x42f3889e72f39c0f79ca6256c4729bd8052f19e35c791c4b785e0a957e73d31049e74739cf415f42f0f8d20fa28299e17c99e67e08f6a4572f4570fe988920ab6047ca926f26b4d086f2f03cb6694706f7f5b3df101)
(k 6 10 0x6210535ce2687fe289ff52c1a44c933e249882da49ff63d151c2f0471e820463c9fe7a0bf9cde4482fec48672098913e21e54892bddd0b4bc20b7ad828f94a379285e9a89a101cf))))
(br 149
(k 7 10 0x1783927facbc8f604d457bddd1087c4ac0f9f5e4135ed9c5e10f887b27c82697bd8877421dfa12b3108421085e40d9e5e80c0becb4bd2127f81f09007fbf8fa6a2ac8de0a6f70a4200d9a490352fc97eebd8035321a12b05)
(k 6 10 0x5e627d2b0c42f053e835b780a5e567980fdbcec8be0ab2464201fb9f1c81fb790ab5f791cecac8ca1b2055f171e47d65340bef3b22f45cbe0ab242ee08a045a449a909052b7b)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch228 : ClosedState 0 238 (0x100c400000000000000000000000000, 0x1b8f2010000000000000000000000000000) :=
(br 128
(br 139
(br 105
(br 137
(k 7 11 0x9b493601c7f4daf35b01f1d8f158094fd8cf93f89ae83e2b004411f5d27ceb853694db7c208856cec0fc85775c5300a0ff00caa6643c3a25885310c18bfc154860c1f22c66fb4050011d8f04f907cbb4156c0eb43b0ed142b20a4415829dc0876410963e12babe14e0cb603bbda9ed6d2d4a607484a7076203154491fe574563cd6c81210b63a831e0e2f9)
(br 142
(k 6 10 0x84011d1a4b105b550921ed14c5307cc185b3fe8f4a6060a026f400d2426041e80a0ae81210c19064784ae853830d2b)
(br 97
(k 5 7 0x5d3f0105b3f2d054720f8fd6c04f401474b5b45d53)
(br 147
(k 6 8 0x35c6c17c848375a0e8991b02b9f4a0546fc5540436f8b5c3d010835a36882662b6a055ae1224b6ae9081f8da280a21550fc09315d53)
(k 7 12 0x10484562082a3a5a0a8124292054748203adfb151a2ffae12021154c3685f2152d069a7c83f46db52b026fe023a10424a6394a5b484198d9b40fea9841210f82be2530ec239e02208153d2f5b7c4b41f057c4087ac3b25f16d3c73d2554140080ae7808e8f8836b530ed650980a80cda0f3424496d0121a0244e0d4d7406cd83e0f80e78260f8427736da0488c5de15355b1)))))
(br 97
(br 122
(k 7 11 0x92010061ca61ac76bead5917b0e5886aaa5f53651235a0d4dca5294dd0453ad872b564cc00c8401a7fc52d627cd698207350b6066211e5b013fe883f112ca6f420fc45293862a7a2a52c0941d32966a0bd4915073b6d)
(br 87
(k 7 12 0x11536fd9c22a352f84b0f17f153f010cebeb2821c9366ca5888a60767e7a11e272ab10fd1e995b8729808a81f9dacaf8e835a5b6906a620ecc414b16706a66d15106a601774f16d4b3521)
(br 80
(k 7 11 0x8fc990381d01092aa013f00439550ea58a9e812e6555241f8a8081501410142d8a808e82dcc8a86599b1ad870744b6b04ca94c84e6c15071320a96aada03a116d351227e13feaa4fb0f6aa66bead59)
(br 157
(k 7 10 0x155b4b21f8d662a6152daaa0ab5a660898a9b28434a2457c6d3506d9935ad1064aa502b020a89c890cd9662db580d4b1ad672a6501a9635ace54ca4f9ad0963ef712c44726a2086d2d5505a3e6abe0b4f4da53151d)
(k 6 10 0x354a298a64255d6c88a66d14d6c53153500c962a97e940d61ca627dca87a150544d2d4a0235859d8d693e4be0346d4b693504a2a07b9ab64f901991d)))))
(br 93
(br 157
(br 140
(k 6 9 0x198293f3694c84dd5086b5b2d5f10a04cd8125f935a59ee0b6c8d8be47f248362a97e7140d908bfc910251bca48a5848908e8d9f8a8b26c9b8af2d2987459dd55ad)
(k 7 10 0x1245fa4f92fe0874b4858f3a96d07c8ad7b85abe162a924bf8205b4658fbaa833372c859bd2d5f0afcf16a85b5266fb436908cc0d4d97c5fe6884f92fe0ac7dc5b01fd07ed6e54662a1573dba3c46d5f5557968db4293320beb23a114066c2b0421fb73a486ab3ba738b2aa110a9e86f420d444690e8661fd155313))
(br 137
(k 7 10 0x4c84d201bf80604c46e127caa87fc09f7858f7decf852f7de8460fb675f17c2f96e184117c97c208be4095f27e97ec2d8387f91a81ff5f1307f80317c8d4bf0aba0e7d727ca484404c749fa03a2612ce60a14b57cac7f12494c10cf5c9f2039acd416c0cb45b075f0f)
(br 153
(k 5 7 0xff2a29fb9b9620b1224f92f9b9580ab3e43fe00cbf2529e9b49f20d49dae204268421417f0f)
(k 7 12 0x1d0461a0db5a09f35a1aab3762148675f0919c1b89a4868490b6d5d09209b0493e5243666c40a4867c36b9d7d241c3c991fcac0944cff2264349f2048093f03714bf20ac4ea454c5359aae80709a3d745619e2a230ce3fd490d99b123c032b0b04f9671da92ca33c37ae018aad807350ff949153d0f01))))
(br 89
(br 137
(br 140
(k 5 7 0x56ad9b21cad87a3b1e1b76456bba956c1436ec8d63f5b0be574d90125f93580f9ad5b0f)
(k 7 12 0x2a5b4550671ea601b10cca96d4b28c3f552cc4f9156b46b821cd8c180f3311e49955b18ad66a158aa5480c78be42156db22aa4853558f8d5f029aaafc78d606c4b4fdd49b554ec551acd41acbfe3f5bd75d158492db58be7e1fa20e16c41cd8aa762be1d10046c809fe41c873868f5d15e8eb81162906d6b15b6c9a856055f13))
(br 149
(k 7 10 0x8221507662aba1547b3fef785fa1e01c3c0a8181c2d2c2ff8bbe21105da31aad9da167a1a8a55b4fcb742a878966af79a1201fae1d55088468b60ff05550b6064c8a87d28d89115014e41c86626df992341554b3044d402a5ffb383855d53)
(br 141
(k 7 11 0xc102c1b89fb8270ac13f09d2cf4390dcec6b2a8280e1e3601e13fb91aa844d10a31a4603c9e844c9382fccc989631b0a724686c7e0787fc9901c3c9c66bea62643c2d05a5f9234dc7fa11264160f9f856d)
(k 7 11 0x2c783b552dc142843e95fc6c55214afd4b046aa09d085f81059104cda9caad290a2faa8038100ecc4b42898283fc8d027460a03cff909c8d0bfa98160eda43c5500c15ddb43b03c7671815137fc82c883b02aa80ff37a53d))))
(br 85
(k 7 11 0x78b10901eda2f84a4aa85584af9b82441c3da458aa97c245f25530f612127c4395779eccf67e438bb46788a8a41e8781b3806029ca986603c9f297029320793e52e118297f58c14e6d061362177c5247b3b5501)
(br 137
(k 7 12 0x152774a1a84f9028eb7c07369dd9812ebdac3c1f85fba2355691ead453b7b046e10506d5e1ea6162169fad866bd14cb1678d8fdf0b403a4fb07fb3d1a0fbef0506d8d67a482d4903e4fc3c0fc74f7520fdedb55a76be5981d17d8fe8c3b5284504110a6721dcf1663a7fae0763439cf0e4d716c9ff2d1d3f5f5d)
(k 7 12 0x469b8372c6357de21b8a4139b8eb3da8b58d0fd4c37009631ace35d742f9fbc4b43f37a39509c2297c368ff42fb4cc83fc9f61664f99927370087236d88a636af87c6918079181faea62c6640abe66599741d8d82f95df10961b6d0ccb1cf265b6b40f02db79c12edf63f91b41fec1095f49)))))))
(br 137
(br 151
(br 104
(k 6 8 0x5d030fce4be2080503450bc2d84aeaf8f9060147c07018bad7bd07cb1805450fd7d25540fc577abe0e9fc1f631fcf87e177658c0c0f97eb45f6b4917)
(k 7 11 0x1ba0a05ecc22778757d5405ffaf82b5e7c747c0060a3e8a0747c132d01f7f0319c449f0e8225aab1e82021247c0762f4b7a2949ce55439072761704cbc0bd2f5c03678d3f16a2e2b1f7f0be2f8ec5d54171f770743b410888e0f03017b))
(br 148
(br 104
(k 7 9 0x1d0bc783c0baa8e5741fc763c1e1293e497f172319e8e3505ba28217b8424f0a38d51407484a40fb183a42aa3f818b8282d8b91eabbe2a9485e55b30422be56b15432cd84a5ff21355f)
(br 99
(k 6 7 0x255282549088b84b1f0963e461b59c0fb0daaa5ba2be0d46d2d0f1b43501f61c9e9dabf42ff98bf534b1e4ff)
(br 144
(k 7 10 0x650a5bc47828b91eb305c354b1dae93fc3491e0507da580a2b6507652debe1267c6b1ae7c4ff1523443feb64ff3b3fd80ecb7449fe2f918786f1b06c47fb7fb46437cfad8d60b97c6c173ba9052507fb1fe45b055d0672fadaee885fcf37c78c6c907fc6c2fe783fd109ea3f27fae897a91be414ad87fc6ca397f15bcec1a8f82f91bcecd93527f8ba34b15be1dd4c78a99f055f4b41)
(k 7 11 0x740e4949f62727f80f63c2f91da54105af73a4197a4155465279f1d3a41ecf939b8b8e52466c05d54a53f75212e443623c641e7792be0280fc75eb1e4ff210b61e098289ff70fe37f68596fcc9f0be46bae85d2d3bd1a98f4101))))
(br 142
(br 157
(k 5 9 0x1ce3bc1836696c9cf060f90be77008b10fcf9bc095f6d9bed11eb60102e5fd97703)
(k 7 13 0x1eaabb8558f0103c0c81ae82dbd1e8ef38258e83d548311e42aa3d8b38307c80ff79a3a48b91819f9f383e5577013da0fa3b68662502dd1a5cb467e7ce04809479b1a48e96dba216337da26c8f7ba5f9a39181f10bb83e170c8cf9c11e6ff3537c240e84a3cd88e96db3ebe20c5c1e0b83dec10cf9746f01878082e9466a8e96da4ff))
(k 6 10 0x3418f0117c5f002223ba5a0a380db40155e08ca01806beee0109f2f49f213f6128f9a91bf67b4bd43e51e496c89b255b470ff6d9036d05))))
(br 141
(br 89
(k 7 13 0x8301989bac47706426036d050e9bd59c181fce078d81e1c85c0f06667df355f03c91990093fd4dfc3905fbd22446aa61a83c6fb5667a76acc993903c2efb83fb56662320ec37c3f276d21eda0e0461362048c8078db4a583119748cd6706368ff20ce0c25b68d879ce6d05070b)
(k 7 12 0x163a41c13fcff213fc3c2c9413627520a2c5a61c33796c496161526e0a174ff60d4764ff992ec320a248ecd21e0e2f92c62a58d42aa48d8385929b203d32d219b6333b30e0bad6d02e1e14d7448a987d09322f879760ca482aa8390dabe1f420021e7e0b4141ec6ab0e0380a09d4e0c0f42049ac0929d58710bfe94a7062483c490507550be7))
(br 143
(br 105
(k 7 11 0x2e82ea3f88583e0263bc925f8868a6508f8921301a6d7c3c77008024911cb6260aba2a1200e840184a0fc4419186ff88c4be7604d1d03060e0e44d4202af863259da0fc4543c1b4c44c214a4ec0183f15d21)
(br 93
(k 7 13 0x7b873707ba3870b047e7d107b0f1be88a87b3787a1045093d8a85e161ec548c350ff21604a847b4a9741345b515f100935025756c0715aae06170e026780b0114a00c268fd0edfe614534c80edad189868137f67808a84806c88a85f57a499e452f8bae803452f92457870be70b429370743687e4b42fd8f4135337171ba3a2df12105)
(k 7 12 0xc2c1cd18aae8d13900703caa35301a31b5c24fc00dfc2c724fe8a301f94fd76cc14a2d282a0305f9a153953e7060e888ce7bc35054e4070fe57b1e6be0910fd1150be9b418ae07a21742508e417372f83fa0a63727c8a89828dd299c8290f00fca6b424187116a97d65e1e33873baa13535cd7f51c472ffb5df10121)))
(k 7 11 0x284046f00a8e2841f732022a0495d8700ff038a82d0b5256cb550ecc3828f801f69b55051b044be761301b1d82aa83c1dbdb403b68aa1501e5a330365a0adade15414830d9474a1e0038297f58d62aa151f14a5297f58c05b16f010b)))))
(br 123
(br 137
(br 139
(br 93
(br 148
(k 6 8 0x12e37bfc783a2515534d45b13574f22f905bf724949bc0f4d432ac07d5886d67e03d359c5d555f)
(br 156
(k 6 9 0x358de8207414ed0e975055405c78ac1111e3a896f3fceb83a215bc22126a0c62b588eb79562286174fc2e84b38295d555f)
(br 84
(k 7 12 0x1bc67c83f67a0a771bcf34907704051240beef42ff05ed07704f443028aced0f77bf0ac9b08d744ae1886e9911d8fb130437c8bed607557a63de4c101fb1b088f22f917f80fd8d80a2f9ed1620503ebf31f90152c11bb8a9d703d15247fa0f96d)
(k 7 9 0x79e60b7e60982e18f007faff9adbc8051583efc47e63ce15b7900a47bbdf91ef21bc3f67705d079ad4a4b6a583e42f82873ee8282af4af87df83782b685f0f0a61d6f1fd7c16fc47e41bc9faee4f905b19bed))))
(br 77
(br 91
(k 6 9 0xe49fa23c1c095dbd0dfe94fc9dbc67a059049f61e52c3b3c82eac9b2e8ec4c8f6883f7f3d075fd83b3d04a9ffe10d20e1339174913bed5fc8073b0ece46d7684a0ebfd81)
(k 7 10 0x3511472e14d0ec4d1d8762fb45a500f578d8ee94b10ed340ec783d98369d8993445041325c08b3ed044bd18e767da097ef444d2ce8c3d4117c88308f3fc8e83d987223aeba2bc5d5fef68ba72e101e367099cd4bb0a708e41c8d87897395dd753))
(k 6 8 0x26817c8e8073b81a5204bf900e860fd0c6863b1242802009ab3802c2b5c6cd64aa60e1ab139eb383f90eead1444ad893d20ecff445305815f)))
(br 145
(br 93
(k 7 12 0x520757534415f0328e7927caf5d3183c49b22f875d60e26844be268ec49181aab26803b1e0f90b4dc109a168e2263c4ddc111348911d71bd6209aba89113f410105fe01e2ff05a90c811d9093ce0a1adbc228d1ba5837368e00a92be097525b8f6f1b29622263789f25490717c07ec140582a241f2071fc88f074485a8d4783f20bc2036bc6e0ff4d6d)
(br 81
(k 7 11 0x1f87f5057c239e463070fe80ed6083ee0e27122f882851743a35f592c491802c8e16f40dd6c260e0df04075b51d104c1960a89125f798d4f124b1d90280aa90c89205474b0d41af86243405374d01fd6b1b8384989025209fc4e885f5d01ca09fe8c4c69528f0bec144db423826c63b89027127782888de3688968894d37823c4eb84d3f41118f01)
(k 7 10 0x9b6654a7c9a688260a9f120d60e5212bac8dce09525b40260bbb12b34f5d03fa36a78273602f587eba758da7f02be1a93400c0d280e9d826221b65ebe041a02d1c4f13638903f6b6d5f6f)))
(br 148
(br 91
(k 7 11 0x25c0915ac53230d67603fad2338059f557f411ac1a525af94364a27c2e6f6b07c46ce9ada2080fe8acbfd9f9e94c0fcb38b8599f83d0fe93e1f9ebf9da0876d6aa338257f2f4f4140ba9b92ce461743fa029f9666b559f1fe714c653fecce5377c8a7d205b03eca64620cfc2de8a7a25e244fc549b5046b05e7f913e73b554f)
(br 157
(k 7 10 0x9a5e0e963534f73aa9ce9f3786a9a3e2a877a6d99c247892f0ab1e11a491fc203a6f014d3509ada2f91f4507c1f3fc86f7f13eaa2ab7c7a3873d2aa855a56fd14113492a90333e07e2525b46b0557ff3074aa4fd1f09f380fc8d73ee1534f17)
(k 7 11 0xda9934531347f9c31929d6ba758747ca71229af4ca9e6b85c5501fd173d0aa4e5a0f4fc6885c3faaafe1ff9f38b619198550de163c85129543e1fd2d6d05ed1852a8f53c0b58e2413cee144a2e1f2341)))
(br 142
(br 91
(k 6 9 0x53102672aa080a252c433a2958fa6bb82e914272406d57bc053f7f004cf83e52c37fcd3e329ad226d8b68ce530ce29e8c2894bc3f554f)
(k 7 11 0x6889a5a4f0c6aaee13e243e03b8fbffef4fe254d14c1bfd3ea6ca9e2e4602d8f4d010bb136f07d35b418d554d3c5506ade074abb7d9a8ee2f94d1f4507c55aa9bc6fad27c8de6d27e88d50457d59b41ebb81f59cfb6a69661953e77231621f9e1534f1705))
(k 7 11 0xdb3e8236af804535b4793691a084d6d5fd90451fbf0114d470107c32116b40947f8dfb467c8042497f52c019b4707c008881d3513e3a8fd06f3e6f9b1f4501bf6cf8f8b9366b5f4d6d05)))))
(br 139
(br 105
(k 7 12 0x113cac5327849bf1e4351a422f28ff2654405541400b393c0060eb54c0090534028083a563e358d54c3402a485fb23f854204f91f17d8280aad897e5306aa544a0a84aa9e13222893741a3a82116247f42134a20a2dbcaa809c802dad893c8908908ff054497f66fb58c7986d340ed23cd880853350131b530d2b0b)
(br 93
(br 149
(br 161
(k 6 8 0x995f84a0eba2994414912a814055db10a3ef4510d748f1e8cfdd7550959976df83fdb117e9a2507670f)
(k 7 12 0x566574790b01565690f0a62a01a3aba2b02c150f3d136845553a306a155d03b3203454ac4d0368d42bb62158586a136442b07150f679507a7bb3a68135759ec4448cb107a042695ae82a0a9343cba7e58807150f2c41eefb1622b022643c0a899a8280295ac454b1115d1d43))
(k 7 14 0x1ea619c53ed36ae86bf6b84d7a35504f905f9fd83fd477e7483873cfec1fea315ed2a4d273937b5b59c3d241bf6ab468d01d07e9427f4656299180a87aa8aaafdd0ab46a6920a2043cba0a5aef10faf02a3a2c40a3a6a05f8fe7b103fe6b2bf9d6d7402bef1e5b070f2b43))
(br 85
(br 149
(k 7 10 0xa998124304d0d7f550559d7407a682c4e4cd35542c65554b10ec36b6ba246c43d3e94670cd54672aa68ab950ba1614656c59cb1434fb3007159500e1e664302b0200ec6ba869f1207947fa556b0233390ce23f489d7819500e5fd01da491b1234f53)
(k 6 10 0x674d1fcd2bf08c974884d8a98be6717c06aad985102fa7b4530d8133ca833a9d891a782daf8785283e43e640c6943ec41aec6545d132b43))
(k 7 10 0x3da7a1e38d7ccf6a4c88ff015446be9ed06883b32f82c436dd74068c1d87899edb1679503c1ac283bed5f78d899826aedf85de10f10d5d186ba2601a3b11c2a635af8781a6b0549))))
(br 105
(k 6 8 0x225b227b454040120c76968ac470189630b01f2d3c49407c54b5041403fe24a41050155)
(br 141
(k 6 9 0x5de702e240e54c8c990e4045712256c443358ed23013910cdc1917eec2d3e844380aa4ca82f3802ece8f44be589e4c1b5874f55)
(br 145
(k 7 11 0xc491211b3312721a0db04011d9e2890d470b41dad808388d4f0585608a3404152c8973892290127c1ae8ab4113eccdc224ac2c12a31af194f0075b4f015d035ca5597f329e6f42004003472b321a00b682c054ac1501470031239c36666c0eb6ba371f)
(k 7 11 0x1279c6e0341712e72b1546217ca240c62e0eabce1246e20aa83855e720cc8a968ce17889495aa28296a672275e1c19c3574e755f102cba40aaa0837051554bbe3b167ca3b0ce2b922ac1ae8151f0e483155325054d1059cc4827f546ba4618e545fa2238c45597a27442c2e918394a89874fa101))))))
(br 148
(br 73
(br 119
(k 6 8 0x3749fe0949fe31a98e8bd5309fefe0949fe672983ed1412ced9c790b1127626f61961cc953218b6368bcfa3e83ede40b659f5f)
(k 7 10 0x5f0f49f2fc9bfc4faf9f8beca084328e8f82a1c651e8b57c054380a68a1d9fa01fef7790fc96bdbf93e0b63f3efe2d8833ebe0e97c09c3ec5fe0f97d979c4f8ca9a3a195249a8a3584c6b5b32afc484a4b13714791e4ac5fe27fbd91892050d1468bf4267abe0bad37a239e41369492d0b417bc9757c5f4090d2455629ac3fa659f6d))
(br 93
(k 7 11 0x27c3fc7ad84d7919ec840b5f0a4ba8479fcf8791fa086d0bf5ad141435c48da911042974b5c4a593fd1c0ea9fbabf32681347f82be49d1fed20fe494b69796d350368e97e63c5a30db27a79052d60bf217fe29ad356dd50c6b1343bc1f60b56135e48dec5e85ff8204ffed6b4912ad2c14787b4dd9792246718b567e148537ed69ab6ea2695416c3ffca4d6b6d052149f91e5bc54de75f)
(br 88
(k 6 8 0x128ea4220882252121c43ebe88b68e35a197c484a359385f964935d42505fe7924d4f1744e26a286b97256d5f)
(k 7 11 0x1a90ba90c65179bd7c13c27bb5ef5dac16c7fed6860cbbe027f77957df99be4d49fe0fc9fe550948ce926ba87635e4ba49a9e08d4f792fe75fab0862732f38eaa62089ee1042024f4721e484f4b7089e8e3aa1f493fc09cabe96b750abe96b0efe9ab134f5f91))))
(br 143
(k 7 12 0x3cc79bd8be9ef213c4c83794309ab6c1005bc517fd5af8fa6b05e477a6b6ba80a0141f2ee1e8c81e87ead7c17deeada5e45f0eaf22ff1d49e6f83c121c774307a1acd937cd12be8e012f35fe707b1f5f7708317474f130b)
(br 153
(k 6 9 0x7f5da0fc781b7f3441f47972d05c0f9bd063cf60a4485a12e254af62e4ff09fe225046c09e7fae6729bd8bc3806a9aa94a42910da0300c9f3ae152964d6d351f75)
(k 7 11 0x6d4f8da9f5f0d903012241d056d8f0043f0bff045497fb4ed27cbb813e7b6ac9ab626bc8490bfd2c2d8bfd35b46cbc8ee4f90fe61a4df87ef2be249b40bfca56d0c0dd41a59f6082befb46f23c8d8135f0be5e7d791b52a011b13f925490836bbe48ee92be2d1f431121a17caf947f87fbcd0907e8ff0becb9a3be2a685f4d09a3f91355f28ff1b4afd0be9aff9c51b0b19))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed0 : ClosedState 0 238 (0x100c400000000000000000000000000, 0x2872010000000000000000000000000000) :=
(br 127
branch0
(br 135
branch41
(br 136
branch100
(br 132
branch157
branch228))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch301 : ClosedState 0 238 (0x8100c000002000000000000000000000, 0x2072410482000000000000000000000000) :=
(br 101
(br 149
(br 123
(k 7 11 0xab280c2f2aecc36160a5be38ce4061a15c2c076b021ca8a270b2f8907f0b1de5fe059e80729062fe16ca02f8c02ccb7e524f6a3f81691e30a576559c272f4d12a161b8180d02fbce4ed5d805e8f79c81c080d869d252060e583361b0c14fec69761fecc57feb529652fcae5d9fc7fbf0d0b2721)
(br 83
(k 6 9 0x10c7f03865130220454062b82a1a6b55e076c429098814e0b28558110ed88e24e9858c8481b93ed0c03a284ac2ab83426041041c0d6927211b)
(br 63
(k 6 10 0x65c18a421db0d3490650dec6d994c597220e0a767ef310bce4248bf4dba77b7329d021c83917e9179c0647fa16f6921ee9c8422a097dc90221598cb2f1de7242d2084c443cb071b)
(br 163
(k 6 10 0x731fef7d394e7a012bbde450e7dfc6ca13ec05dc9ccf6d4bd1e4aebd0b06d4671a254e0922b3b2a494e91105ae364275816730dbc975221b86f96cfb0dcba2ad34f7d64fb2f)
(k 7 12 0x1b0e6521b65081292ab98597235cbdfcd396209ae36558c8d74d0bd041cdc6bca9dc2a85dc80edb0ce9a14b585b9bd94e2f5c9cc2f0c85e910beac1c0a4aa0e15036db99b85f9600cdd966599636320bded22134dd96360e3db2ee49f62fb0367b6b9081cb984a9d9cb91cc0c7b21884dc1bcb67d8a77b4894f723d871ed84ca8727b6721b9801ca8490c42364fb8d)))))
(br 141
(br 89
(k 7 11 0x248bf40a7b4fee427911953814834fd5e0a9fc2fd271909c0c868a8293f5789d3f23672052188622a61bb868d9fb5cdc76ef89cc105906521a1361a3212054070215f732068a93d381ddba4fc9f94868520d271b711723706c3426cd8361b5e27ed49e644abf80caffc9cc40d408d24eaf8d15cf)
(br 104
(k 7 11 0x3854a4490b7f1ccd2398abb8520b858fe77311fcee7240839b8bfd1b040721a8ff0921e5fd81fee6fe167e324a9de721fe8dc61c0681a05bf9dc65c4059c80b0d598ca88671c9c429e3157309)
(br 94
(k 7 10 0xc603c08091b6f13272cf33ef44ca880de3228d82f9efe8fd012a252b88279e00d459e56a95c4545119e719bc319e4e71291c61e668c0308a1ab3038b812465da1a57d9f180d3f00c5d146c1265c29dfed036260bb37177)
(k 7 11 0x488de361c68cef6651b3c03510de8fd00ddc6ef4579a51fa1b737234606f6bc6430b925ddcc0db78361b83a3f4190a7047307a306ee66f19e163381c73af3747e80b814f687cabfe7867b3ca82bbf8c85892620665427da49bb9d18a8171c85872cb037c767723985ced6f310e60ddf9f83f67e30cee61baf37774d))))
(br 145
(br 138
(k 6 9 0x21087ac0b320ddf8920dcc8360d8422a1a17a0f98877707f67e20d785b06b890ca8427b37030030ab882a732a0a82ae27bf3039a4a3bb858427b0e61fb153719)
(br 108
(k 6 10 0x5887b3d2b8c8a8573d85749e705c0ff4dcfd3465dc01e520e1b990b7b22d838b659ab80fcdd377d663216ee1edc63dca871bb77a702c7b13490773f4d371503)
(k 7 11 0xb6ee061341cadacc0ddc2c1506e771513215290260d12e20724332150544db32dbb8d81803fd6d66ee019667b151ce5b0d3d845c5b377710b19021911ec5c710fec8f8d1ed1fe60156c3fa820bc521beb1ecee8ad6108360d9f85e2e9a38bd9b818f611e0ff2f0e4644d037ad8f151b41cb07)))
(br 157
(br 138
(k 7 12 0x3f82ffa300ddcc40dcc9ccdc036ae5e2a820346c049bd3feb57989c85ff48346cdc8414a1c5c23a4803c31500dde5c1cb251c0e0a86273323b818dc485e17d5881053521527da49a65f2e0c5fce337177b1822e09072413583a261cc119e7)
(k 7 12 0x1bbf0eecf391ec7ba92fddc1f4c6582a321c988d9cc2f108b31b892ac29177b07db01c1ec422e01d345f66ecb084e4249c98cc9722d8383be341d6c6ddc1b5c8af37731dc24b9c79f8910d89f63f3717d9971a2e448c3f70e6c373d94821371b173a410f4c8972108dcbec778d03373ca0ca9ca7090ee8f9af73311503))
(br 161
(br 159
(br 142
(k 7 11 0x9ae6372e4e6f63f80cdbf5ec28f59c872c0c789ae60a79c57e8cbdbfa7fc1cf9d1426b9bd8ff4fc371ec7b1ba7fcbfe1cf8ca473112fe8a1cd34dc1febd8c8b873dce69cc7370a7fc25f9c344d84d9862c0848fdec6439bd949121de8b03ce10ffd13f213971)
(k 7 11 0x321e88958e18ccd8375b2fdee1c1c0702e44825c4643f26c832b9150337e152396c1ca40d1c65438bd9b82b730e03f207e5ff22a0aad8b615471b030f634c4a380649f2072a3ddc8a8e7950751))
(k 7 12 0x112e73f91fa39d446e73b8d185cab818321e8a8ae3ccabf858318906e2a27fcb6fe2fb0c42a2b8b14ff8a695fef545ec03f38e6719153fe02fd1f8c9155cb9a527388e60d61ee6b94ff868dca7fc9c0c9fb8bd858890846c0e061ac6c4789519939))
(br 147
(k 5 8 0x3735cb3d9ed4db2e40feddccf38bf8c8580eaf19ddc0e542372dfc57e780395ed776f)
(k 7 13 0x1503017dd8a85838c49ec3f6c398abace739c565c2a6ed1a0ff4aab81c381ec54f233b633eecb533dbec49f0a966cf1369ab3732b8cfcd15670db979f2b89f5ffbf82b6a2e6f190b0e34e67d7aec3fb0e6cf9758917359cb8cf25cdc7f68d0deec1fe056e40a9bb9b3ed59ce315f67d60496b66ae1c597ce06c4cb8b99e0aba6f415ed6f0377)))))))
(br 105
(br 89
(br 88
(k 7 11 0x1940fd8eaaa2883f628aacd828caf220d54d665067d63593ba9d99e10634ebb51056f760fd1d4db3306ea20a1bb2aa8273b6bbf0429ff5b5ce432c29b8930581acb12dbb7190873275087322489212eba21288f151ad6eb4652707136120146f9758a9449b5bad35d8cb7257703)
(k 6 9 0x8313816418df07b294dc821b0724a644fc1c9d4ca0591cccfd2212578fc2a58ba8150a40389998d43cf))
(br 131
(k 7 11 0xc40e01e6c53728a3592e6b31929729a374a0ccbc1d813f49da892e4df484e4af316372604cd60e2925d1645cd82be5eecc51652a200cc48622cd2a207144c52434848779712b18ec1fa0934dc5a88171d49dac1d247533eb02404b7edfc0d12f6e0d09035ac0ff9dba81a3b31833eb6b773f1b89)
(k 7 11 0x62cf33e4c3305f8606191380b0780e5f3e240ef73ce8a9301f90317f0fc305cb88a2f129201d8cf48d92fce4d931729ae7077cf418d1729a439728bce934aaa28922ab4d03dab4504ba92205eb5ac0be5ee522228b9dc589a02c0dbf1b8b9337)))
(br 149
(br 94
(br 83
(br 88
(k 6 10 0x15a108e6163f872922103ef067b60b094253fd816db6900ff8bfd95b60e2a3f92639491081e2842748060fd219d2424a52204812ffbbe2c05ff15796512f26730b6db48db332186ff210727)
(k 7 10 0xc64e82054070f2724f7ca40a49d042194858c8861cc2c4ab4ed8a8feb10302c06930e2cc9f66710c8714a483843270869252328a0589b73030648720b9e28ad73a30e3adb71cc94a424870e74c40bf8840c43094843494a3fd5721887743321893572137f8fe148fe4e399be4299557b50bcf))
(br 88
(k 7 12 0x16c1d0c071885e67d61890c66039483f401fb8a270d03c2a523141e062da2d5a0d270b6162d8394b58274b84ddd13f194838d3f6ae4e820d6303abcb6da46507273b08ab706e299252127e40894823bc975c06ba82c06d68188be90cc018bff3c7f02536e059df1618f3c4de4baedc14adba838b7db0a7c55fe85837cb143fe078bf407629d22abfd75692721)
(br 108
(k 7 10 0x11c2c341ca172e1a1fc54a4db027b5cf0bdf9305202c37156d2e0a30d7f0bdf6b087148a8182a4114ed84809031b20245fe2a0602a7efea7db291ec7b030d9030ad3baa08727b1ec1a413d1ecbc1a855d4df7ba70b67)
(k 7 11 0x58165213fa630df67fcfe724a48203fd39d11887297ec94af7637e4e5b516cc95737f9ca6f9325adfc2c9c2104e423300d9fe0380eead3018bfca426838125bd30c6c50a83c1c15970341043ef10c7fa070e7787fa19f223f281866732e4981e693949a5fd632dc855c15c0c2b93909266b2fb50d9b5411461a095d957f0b3f))))
(br 99
(br 108
(k 7 10 0x1e40a45734294709305b27913fa0715a703c14f38a90e6b070329c67976f94ef74d8486e6bb604ad64fb29ccc862f07eaa71218bf7419d581794b59f9023355389bfc53b38a767271fc296b3f01ed3b3938fc5f629c5ece62efb0b)
(k 7 10 0x65045201cc8ea2b8188b3d0d55c2c3c67198bf6c17d84fb430fd1b02134fcbc140b016660fd3380f0e1b6527632058a44205998835502db6523212e21d6d404b7eb4753599304060cdc23955138091ff7cfd342de47f1270412704f5d4065587e062966c0ca4d5aa8924e01c799b3f4d0b0fb9))
(br 96
(br 89
(k 7 10 0x750a41c14cdadc1575b917eea3a8284d139be40b8b7906377cdfa2f6c1b73203ad17ea4427155d6277538b1878d852b50c1bf291d82a5fb2b4e6e6448c182a65018d972198d9bead570b0fcf)
(br 83
(k 6 8 0x568781716568db33274103c27411262e1c27d8162483c090d14c1162661607e161e3b41cf1fcd2139281edb8b1b)
(k 7 11 0x1fc49b90820f4e0780f4940803a4c0f781fb5610dd69ac636017179e0f46593ec5f6270732c7205b2c5f622c7fa8127b949076ea135b6720543db79603ccf9eb751b02c0a9dbae799aa80b45817cf72cf22c0327e56ccfe91d39f472a2da2c6217f57ce8b072ac87a3016b61507f3a2ee52416f2c1c2081e7a199e188269c8d8739e1e160ded8bf3c8721edb1bcb333f)))
(k 7 13 0xdf2298a291b02c0b292ad34104bde40f3c2f06dc401e7b382a0a818334a68cd22ab31fc6ccbb487858291a714541a654371fe8acbacf6d040a8186e75353a417e87ffbeb30527e1e29d9c6e6a169ae60290b3f0f0520a982470a55c3c2cfdcc27d922b95d00e2fd0674507ab488570b04b887812e7661721ec165058722fd21e7))))
(br 145
(br 107
(k 7 12 0x73073c5150d1781a03f299971df210562cab0d437c645703770b734d244398cc0a40dccfc030c8bbba6877170d6ef231619833be19c8908094700cf4330529ae74eeabe0668d07ab00d1a0c99b994e8b1069a32014e583d39d83213c600c0e9a8a2e0d61603a7717b)
(br 131
(k 6 10 0x45815411e603990a82a82367b19037160cdf82a893dbc998a7a5152e31229dc437e6037133253ba81b890fe83629d83469203f36b014a9c6c328da48ac494ef6e71307)
(br 89
(k 7 11 0x2c0e105d4e236019061e019ac1602efd63176b9e058e4292f8b8132082e9dc49902a4e323b81882094542dc40f04d2406ea3602c64193cc16ee060c84e2be5504d679854c354e884b5e26071b9f120059486b89ff384929e343fd170340ba7717b)
(br 83
(k 7 12 0x44b9c06c4c0dccb5c4b9c9403f2a92bc540e2422714527fce820181303a77b0a715a500d92cc9ddac53873d103770b15c2a3b94e1f9034189032ee0ff5045f09e700c032900c174ef77601b2554a3fc1bf31ac32d30645b1b03130324a1bee606398457325598cbb85c480d13ee8c0b770730b770a4730b254503592c48c84f398a05948060ba77b49)
(k 7 11 0xf5d453120a5ac2ef60e0edec0394c48198908e32f7163b85a881d43faf38900eeb8212994750fe94b59ce1cf87120607fb86ea261ec647b150177b228fc642fc49ee9ddc2dcc2886d14172888a458dd28ea2902d444c9dce407751b8949af)))))
(br 141
(br 94
(br 131
(k 7 9 0x24a37100c5c270a7a349009a3491989b8cd81fcc525141237ddca7257114f860480f4e262e52388752759d78129d45714132907e80e0ffbc601a7fd2fd9f81faea66013b3037702907eabc546b0775171b)
(br 89
(k 7 10 0x1fc2c2e01327672904b88c833cd916521285b8d38938b0061a07879c3198b9b00d990f034640d358194976190bcf0340343c322a03c507e00c6f96b81b729034291fc34fcc619f632030c4df933d5fa750fc9271b)
(br 83
(br 179
(k 6 10 0x8a229f93813a485c085db98588b6602f7c19b58108b66ce1ad7cb31904c0c5ddc0a46c5ce94d863dd171deefb814909c37fb9b392813b38336a02c9452934e02ecc24273fa3)
(k 7 10 0x21ed45f87e94e59848138176e634f7a9219ddf63385e343e9cc24039482c1f9a700c0a839489c6d249400c534ece018b8d266bb16a07f8c803fc2c64290e64a174e02cdfe4081fecfb1b1fe816720c80ba3094a69c1483f415c1ff8b02361f94977))
(k 7 10 0x58c89c4501bc65f290a707750b172c4ee7500953f187e42fd19dceb873630c77f8a8194875a70b7319c5ea8f3ccc5993ec12058c89c04f18168a2e22824e36182c65cc47e8941ff42ddc22a3f44a0a8b33d07750f0279327d8620fd031b49af))))
(br 104
(k 6 11 0x1c59601ebe0e3a875675f73490420e15608730e6fe6fcafa48842c59f184abe2cd26bc392faa8720a49d7c845fa3205c01a1f2b46fee30e17554e20a8710f0bb309)
(br 96
(br 89
(k 6 9 0x13a7e4b975324d76e7104e9f92e5d463717f013a4b596772ea45b7cf21afac5edc0acdab5c69cb90b8ec1e1505c7604f76161b0f8b04dbb8b569725218c3c8b9b1b99cf)
(k 7 10 0x1b01b496b5514e1b49124493135d6e581b4906692aa6183ee53418a1e3692678be2e1639eea666799e67762e56f4e0141eeab71b49550a70dc0855450d8bbb8364a24d1b88a2c10150f491985509ebdd43377171bcb8b))
(k 6 9 0x32169255015291aa4b3a680da8c562c990a46ae69a6f80d6f94d38e39e36c346c8433902677f450ee7e244fc84419f85fb16323386647ea8e2e1ce928ccf6637cdb771933095f37))))
(br 117
(br 104
(k 7 10 0x5173e33dabc1dbdaa80b172138cf644a3f40bbd87b4947eaac391217018ce723387a2f961127b675780f964fb0e90b77528a20b897149451cc1606b33363b32c5dec736581639718909)
(br 99
(k 7 11 0x2644d818f21772198797f87512e50e330a2b567198663fc38bc68160182ee43b51495501fe331452436da5440b8adc848330b83ae69f2c195389c4d35c245a99d38b90849390db993901e289205b6ccd5403291b624aa816520377183b60b33a771)
(k 7 10 0xaf0315269d4330cc54056e72d3415e366796ea1dc2cea2d8062a36434a3b81619510322e072a232364205817621c9b606dfc314946d242ddc65c41b0cdd47209cc6360db883801c9e65240cc6da4e4013361b49311551cb89)))
(br 139
(k 6 8 0x2e910bf25294a7fd0f1b0d61fd14a4f6a2aa48f67e09c5f49a5122be6e5f9a7073625cc688d0f89cf)
(k 7 10 0x5f8d87bbfa70ee6e208dde4640bbda2489208478bf51fa2479cff04640e466245b83fc5501e93728f4a36a214e92448c8737e0cf989267d899f7f7b160734a3652d3b3c191ce336a67dd80cafcf8c5253fe6294a36cf17d7f4e4fd15064191fe96267b9efce519b5224e21bbb17e0ff032bee53f49770b))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch354 : ClosedState 0 238 (0x8100c000400000000000000000000000, 0x2072410482002000000000000000000000) :=
(br 101
(br 123
(br 142
(k 7 10 0xb3713785c1e8cb28e21a4355ede00c3403b3170a3831d1288f3f0dd780ca6a3f4b3f7098bacbb8d23b842a7651902a2e1288417affc424ede5a0ca26ae1684e4a174d59231ac6beb00cd64d59004cad1bf9a5c45af59a417f95a5fd34b1803792d9ba2d39a72f00d7f277ab840711fed1e4ab8bf76a068391d13bf82af5252d2101)
(br 140
(k 7 11 0xd84a9a17cb85b1b16c2b920dcb89812a4842cb320984f97984d247aee043cabffd5f24bf28af1b2549150d05c0ee2e523fb3f2a4ee652101b259905a4b5209bba4b585e17888361eb89ba092f4900d11291d6d60d0b6d7eae11b2101)
(k 7 10 0xe927ef4710d8af494ded0c647f93bc81edd1ee2be58a1e924e00d9838971306cee2691b5811470848c042db5814adb5d483609fab652020eb2008017930c64e74c1ca381c070ef8cc408d261c990c8b4e44c924b454341649fa23da896266041cb524171d24a09d245e04170968e3259eb6f6b51)))
(br 98
(br 79
(k 7 10 0xdf03a9c2f1b1ca3941fb8a4e760c5dbc90029fba7271b60228e59b74e09c042717e583f28b19d1e40fe4bc1d6408eae86075bd34d631c66f69938450700da6698cd3ef8590719c19df0305fba69b362680c031ff8b44ca88024ed48320093e40aee078a0bf181c9649f254cb862c905036f04301ade185a435103f62bd8763bedb19d30d)
(br 81
(k 7 11 0xb1596d806622880c11989c8450343671a6070f63fd34c9ce2af0203a4e715736cc58c538db4c2c49d6406d34b45010631b0a44d8718c6d3f6ae3ebdc38c08a9c343f5d886707634b0761954c3e9ce8060e40ca296d30d)
(br 83
(k 6 9 0x24d185c655185cdb69970a436e05ec4e12118076569aff44bdf45012b458934079b992b49b534e05481cd94d19be2e961b9d)
(k 7 10 0x810d04b1d9d00c03db0d170637618abec218c804015907e87733ec66bcb107ec06a774c2887ec07d94b190372c5cec67164361a7099cf5a39d0871d9d07f1d9deb0f61d870d868ba68011d077840363b3a4e0a4363a1a2e036bc06968e467f5270921))))
(br 88
(br 138
(br 140
(k 6 10 0x62095ae64ee1888732770b52a0b61fd43414eb3f40d2fed793a40829d1eb6b0958f433286908839b0b4776b02b5f3a8fd49)
(k 7 10 0x160b7240b230873b324e02c8c4705feed10d1c8c0387cc93a480d9901fa1d2701a7f01a979b338a18e58069099aff321d8a60c6454238c80e47770161fb0bfc2d4df691c8c02878e25a07854270acd8db0f4bcd2386664e43592d06323581ff250b906c604e3ff31a0cd968626bcb6f))
(br 148
(k 7 11 0x196d20188601cacead8290528ff4b6b0f02c6f971343c0e22ffe2a485ad98a4db3771061915fdc3c24b298ae13141fe03feecc5d1576915cf72918d3406b60226e5cf737b486f1be3d6441cd8538a1afad3a3f9035b083c9572bc0c9b6752026768614f3682010305a0fe967de0a079e85e03b60fbc6621ff2c4c2101650f4066d8c85a0521fde171019d15)
(br 158
(k 7 12 0x548021c51ce46961b2813f31bc9a8eb2f213a3480ab94e2a4e0043ca7152918ad2156fdb11c9aa7043a243628b60d2937906a74d7703fe24c1a9c32c1892264e6f269185987ee0c4d25fa44d47e2d38a858092103b66049ad4e8edb0354e25c344f0ea45b2becddcdb248b377a71503)
(br 163
(k 7 10 0x54f6b286323fc277d6579039f799006a4390024e6f5769023b48093bc800d3e484cb00bf80fed31665a42fa715db0921e7682e791bc4c8cb429f44d25e23a9c84042c775786f7707ca9c2f0af07f8a9280524270966c7782f5841ef0d2103)
(k 7 11 0x5fe0226675940749c4601597901c8a9e58cb469593244ccea587821629c83fd8a9480f4b03d640bc542f8707f80963d1692701db026ee11d6c04f7025668e0087d481804c749ceeb20796d660613475ea2d964d24e418c69a0371010b)))))
(br 83
(br 158
(br 52
(k 6 9 0x4b53d187fdf37e7424bf9ff09be1472f9294b28c278c251dc96252fd8060fd1baef458100fc2ddff4e5209a397005bfa9cf447462107f6a702b3a03b14341)
(k 7 10 0x9c269fa9ca4106752c0b04a9c2905d052df714290c4ed0610c27e1831bfc26b4d2f0770b3d052d63b85a19f897290d653461e85f2e9df54beb01f9385c198a37fbe0fd4031705f0604a5d1c08d3971672e7610c2cd641830a4272484fded6414b45))
(br 138
(k 6 10 0x136db993913b322a3581762920a52cbc2d01762ca2779cd602f9cd62f2d497f04672cb1ac0692434737403432d53a39dfc465a034987)
(br 148
(k 7 12 0x5a0b6545c03490e50cf4086838a2a0f32c9237e6d0f0c4987092d24d9372e10404078a2a21879ea5872873f832a4bfcf892018b9e87232d051d0d1410e745a3fd09cc30a94dd9665b548540e9c16a4801cef5914f400ea4a50c0b094a49d01a1c16aed3012f)
(k 7 10 0x1633a0b5967a1a68c3b2f0bc84076c11968b511d882a5a7a0f25a4604f0c552445134bc042c22a9c5e1dfac5cf44fa28259708f2b8736920629d1492210841f62ce8c538bbfee7ca70aa1e74228034646173d65))))
(br 138
(br 73
(k 7 10 0x277d4830b017ea5b1a0962070bc63414b41f2803d8d052ca49d3acc40b2d1af8c23138c413f75ccefe8a07bda485e470383af521cec9d2f196fa829601a330e394642e0c546718813a5b1a09d6324b605ac65b1914bdbc6b0bc6bf5c319ca4126a4eed70e2581d210d4103)
(br 63
(k 7 11 0x14bd6bc12cc59c1a2cce929d84508b06161252c434529256b0f54b293d4ec69858965235fa849083491b781c06115bda67609674490c48c2e0c0abe8456b234b2f2348a12dce1d632d0547f0cb2ce5f40308464178cd5fc8ffc8763f32d4305b520745ac647a2ab89da9035941)
(k 6 8 0x12c8a259492b58d673d79d896e510ce458a381c5406abd0c77036a5640cdd12fa5bd040d10e0e238540f94238a86ff5234b2f)))
(k 7 12 0x19bc3da499632ee32c14959d9913a1f90749a2f29314c6822a4e89b0e17934596b2920bf8b6b304ab22cb2c3d0f7b7f27664439040c22a485bb83e46f0183d5932c3d0f7b7f02db5a48840c692dcecc810e29498a65b1a08a83d18818453da485bbc3f4125fc4d775bd3194b234c7f2259be70c6b1bcbc9b0e12c9a2f1506beb4d5b291ca4b6341a9))))))
(br 117
(br 83
(br 131
(k 6 9 0x672708bc832c33909577008c8496705c2967a70db28d213390700ed2a71c80bc4c046c824e66854a76c06da42331209382a521151)
(br 149
(br 142
(k 6 10 0x3206c95cc2b99bce0fda38194739f79c821232fec19430bf84ef2180f028a19cc4339896afeae5a8f4e5049c22b39c24210a08e6865202d8ca193ecfc208c92c8ace2c4ff6b32f4d)
(k 7 10 0x90ca089503ed145e2d84c6c1c1feca4228c812f2460aed22a2041fe0e36ca03825c088919064d41082b51905e1797f41d6ca74c11b48338110247de72229c25fb01c45691b033091fdbf25fb708dd811091a0938120ce683197bf8c693211529db))
(br 155
(k 7 11 0x38cc449ac42f7fc36b51011a0f3455442f1083ce8cd2881fb310c8a82e0b83e43d070815fa7330433f2910c94131719770261904f0c492fd83f42709f25c2421cb84a75f81015a7049494e9a40896eb0953af8b83a1fc81f2099344e62408c927cd510241327192f230b)
(br 158
(br 179
(k 6 8 0x10e88cf2a30e7c57eaced5242cb102e7a0948dc292173a00ff4900fbc31ded7442ce42042ed4e10bce852270dfee19b6765)
(k 7 11 0x9d05d9c2f8e77d04253b85413a08ff4652187e44a962873a65c305fb581108bc8eec2641e740abbed8234a998e54421007fe1b3bb89d2fc91b2c6832e1d489d21086ca9d2515043291867e4f92cd86fa192f98860ffbbe8a2194ad852452f8485bb84ab52dd941160422b5b84942d0c07f42517d858130b319d2349))
(k 7 11 0x2fbb32b4c056ec1c73b64e93a0587ed5f60593b7611816876a0fd10279bb8c46616d69229c8b3a4ba748e32bf8222f0933a8e32d3fa83fa2824a9a79d9bc30263197145ac8c046fe72a20e484689cda90e75045f0622a234909c4951021e79d317f0bb1)))))
(br 89
(br 88
(k 7 10 0xdb06216921386531f5144ee468a9c822288d60d65a91e4164624aec56dc64d7778748aed93e167203453b61386662176e01646660bf482621041fe0eea0205417e19d069139292c34d6a262902176badca40906826a5c904bea176b270b2d)
(k 7 12 0x18ad611848bc6b324b56b093f96833410580a869aeec82463203f6a21ad442400fd35e6a88496962059681e9c29c545a1610415298d0734c414b5119173840a4010a97ee9c17196528962017567033a60f54ddd8c918a54434009448c099b04b1907299d11))
(br 131
(k 7 10 0x12111441907171cc463989f607ea4808e18a236927e0a292e6ce036c62a06888111b3f0a59c5d74e1718725fb51872264f2773973671345112ca7e5672d4667e2a2e820e6020083ed80e089cde4e424bc84e2339027493115512f)
(br 149
(k 7 12 0x6dab8cc86822f01649219f83f0b6703fed84ab92a331fc721621ba9f83fb7e5c2a3db07f394b0e69c2c391fc2fdd38abab3a08ce146aefe391d16c2fb2dd8c1cb18e86239670b2f730cfa62199d741d019871dd32f11)
(k 6 10 0xb7194770b731156e2212978870546545ec0450cfc11b58132e053022192b5b98440980f3a7602dcca2d62ebe1e70ea22882cfc02c3fd512327274162b93a0b1551172f2d)))))
(br 105
(br 88
(br 131
(k 6 10 0x18063a2e0684588916776e0fd650154b818685fb0ea13f5dcbf6ca034cc0733e476eba36e2f1fc18ba9e81aca2e7e0798b3b3adafa46b138345c05546f4313d2f25)
(br 137
(k 7 10 0x1c5b2dc5f2e260d07e4a1f8743f25b7034b701c940bd642d60484ac61458dc2dd1d0078f168290a087a8eee80b09069f9c23f12db84a1d41014ca069290bb86636d0774067eb6fa27e058b60e4aea4988a1d2f0ec139d8ea08ca359291ae1689fdb84e129680a651ea5a4a3a3289416fa8bf6e13fb7218b)
(k 7 12 0x28a08fc00c5f84f4f51ac5c06a0ee82fc20a00bea5e318b928516b46828e8b58a20d79e3fb0b23051d16b0a2d647ea67f09282343f7b651f505002a3b581ca3c681ca3c682c090726a21181ca492e8858278106b28c82fd827b70443744fc2db5834948d12a181aca11b02d6057d43417a5b840ddd41050321)))
(br 98
(br 141
(k 5 6 0x399c1a1095e211901abb966210e776e218b)
(k 7 13 0x6bbd413bd4348445d78b803090873cb2820b8eace59006d4f597e59e8411701901a096d781a06a090916b233d0441591361a018030917b3cb4b2835e0c42ff50d012990d4121dd082b20bc348243c20a124b2ba5197809458370c1929210776e00c8659c343ae8f50d218d1340d045fad787fc1b86875d24ccb2cfaa1c0d292f3d3f))
(br 123
(br 137
(k 7 11 0x2620838087d5af0c3b10a0f980a4bc4e5ce504225e4ebf0fd40fc4bd60e52d62bc94318eabc14076e8965c252741a900bba02ef40b5b2530c3d0b3f77023cff447b8626006f5c36b25d05e416daca44a3d070cc4a3d0b75)
(k 7 11 0x283f6b1d8b81fd91814bc5118cf4430394415041ead6a26181a4843410251efae19040c35e180a82a20f5dc2cb6bc030c305f5a19862894a48071a7e1c25a4600787ea01d44a4139482d0c2f0a25bea1a9391b587a9685806923ac4e6ff430d2521))
(br 73
(k 6 9 0x2f8fd441f9fc1cf47f1fc1c66ca02d16bc051e82f219285e0aa202cf4cc208820bba00b2fefac1cf4febcb43a9e9942ec6832caa2468c3196507cb)
(k 7 12 0x3bb72083bb720883bb7a658823287ed19c2f8ecfedcdd413300393252bcb20a5e024845916605368205eb346750a4750b2108443c5afc69f821919785a430f25b2d59d1166342d219641f6124b3a22cc68bec2d085242d432c48b03fcb566f49410f0716761db5801daea5657c0b2dd646309216527)))))
(br 89
(br 141
(br 88
(br 55
(k 5 8 0x1ee8cc0101cee286b2529000ba84dc6e4dbcfe47fa00e1e01757f27)
(k 7 11 0x697ee7c0d9d1d0321a06cf80206b480986e7852e24fddd076749c14f489cffd09c3b924080fd2720407e93dd87436dc0cd2d3a2a07018251d13a4f92c667807e87f6dc19018e868b84e14664cf030d0050d1d0111d0d1ac07e869397ee7c07fc0a1a26e2c053ffdd2f30d27eee86b64c099336026964f90543fe0becea31050db7f5))
(br 123
(k 7 12 0x701c2a4fd1e6f2460922a4fd05426c9c543c3f223130641dcde18190670cc347f938cde4f34cbb54401e925bdd87e7d463291eb0674acd936f360f1604e5302118a45c77835132fdcf80e5d053a22381b7f56b04c32077d227861c8642aa26182ff61cd8027f0991d2fd9fcfc4a52061a04eec15c8ed4640991ac82a571baaf6a0a9eaa357b7010b)
(br 98
(k 6 9 0x57016980d037f053260cd9cb75185e752ce5628e58fc948fc121a3201c473a14802ad070040edd640524e335767137bf16389364eb79da7)
(k 7 9 0x1bf87f1891823d349858c8235db381f65f2c5fd640d0be26b20ed38fe1fc2c64b2a203a6b4e0c7536e5f59071704edf6719f0c830b11af53305e752c1fc9b1967dce8517f26c67242402e6c9c6fb3a2ca400cff442923f50b829195d8ae9d4900c59e499c1cb3197fa3a771))))
(br 149
(br 88
(br 37
(k 6 9 0x52334a43c222dc44db059497fc2dc1c162a36c3c3883b6c162a5201d65b6221fd0a433eb7740b052b607d29db714e8322fafa53a4a0fd1a321dc0cc411c8fb5b03cf0def)
(br 69
(k 7 9 0x13a0e8e9d1ef0300b23eb0bf60a918e9481249b480596e7ac9360e4e18862f4c08032deb6b04e6216c0f3c3453a0c2c393cedc5fa8ea628e862af93144e07fc6207298b00f02007fc5f6b6520e31eb6bd7)
(br 53
(k 6 10 0x34740ccb40d77e83fc5fb1d7449c028e8bc01717d252178261a976fea12c536e2f26cc64fae1c80e570303444409a4b2121666fbc79752741)
(k 7 10 0x2040d1de3fd679d6dc7440948343a8ebbedc9c06a7c0def2702db675b5827eb4084f279200c9f21b6fea2de0401846dc743fbabbc9d04cf22d024d836b6dc26f26dc81090279e1a4e2de2c07fc7437d4752be4290c6de2c750e82d27b7c9d70749605fa960d01ff81092741dd))))
(br 98
(k 7 10 0x48c59e1a0181c9b2076c4dd481ec847d36d8c80e03ad857db1527e99e06bdccfba6d99c1a7e2360403eedce37601e7f08bfca4436799f4667fa82df3d65e4bbdb19f262d86434794bd3dd0e25e4086376cfb7e1230315b031d35b3ceeef800edf3cb77081ff3f2f630a7b70ff94c983c93ba83ca7ecba62319fedf28e593019775ddb1b39e06013e7773f7d6cdb19d30d41)
(br 123
(br 142
(k 7 11 0x54725ff11c2a11ed4e4645996c0c1ceb3886a4ef51cb07c2208fc149f89dea20d5f21c747268c4741ddb520c41fa95a66d1ee8ff24689fa08a516cffa520305b0fe94b19e786dcd1335665b774357)
(k 6 12 0x2ff13f56c2716c116c7a2b65fd16c3ca40b49c8de55c09d0409fab7ee12ab7c22a520eea15c9c7215c8e0bfcf527e8ff20eb653a66cb845d1749fa16c7ebaaff410358bfd6ca475410703))
(k 6 8 0xcd5c07a0838c9208163f335709053b60b0bfe36ca416ae625182d9fe58cba520e5e078726dbffd0411ca76c8c15d6e0c5e0910746414b0b19))))
(br 137
(br 157
(k 6 9 0x149e6474b4180ce522fd48b293745f01dea0838b72df85ba52663a8078b0eed603c59f86bd722fd4949d0980f17c252367aa34665bee846320311)
(br 69
(k 7 10 0x16de800ef4b4756e5f1a20bde96936be4ea204e741a01a3ad606bb9d714f53a80b96de8871a3a35a2edca47f34401a8de969d49c6c5b8c3032d06c0fe84ca50dac16e7c2de88b77a920e0d6f527d1798b05f234316cb409919dc032d1fd84377bd0bcf)
(k 7 11 0x23cb71700eae22c1ca413031b026079e2dc03dbcbe46445838fe406220d752be2d2dc5a3d4a62cea36116b60e548c92a062204429498b0531600751eb296b0037f2d41a912ab62d84e3c925b99bae78950eb2abd47a4838cf8b33ea45b754313fa25b97c5c5f6780eea4fd338d3f)))
(br 153
(k 7 9 0xee163228d896261a88ae19dc57c2d242becd67628af968414303962cf7529c33b603d1c77458ca88a7075882e27e904191bdb0c3b1470be27cb3fc6544fe342917e342757c723222176521e191b05)
(br 69
(k 7 11 0x136be175105f2a0c8591b3ae24cbbcea01d02d71a459acb4ef06b3967d8e8c59d71e10b4e22e36003d12fc89827290d82304e26526ffd1144077ad605f61f1609dac9f0d0a92747f816b7a20510d13b5de8b8759497801a3ed6f4401b582ef784b401898f35106c0dac198b8dcf)
(br 157
(k 6 8 0x5f11c32a24e9c23f2901a2e033a21a7e8222018249f85d44b4dd0a84999019f9c84751751b)
(k 7 11 0x9dba0179ebe4181179169b0c3cf13459486c710b4901c6781e18d639064359482f3c0c6b05bfffac28b59d83220b88457cb41719e1b361328ea20692a5fb034ec8b5fc309c1d938d6bf0204c0c0d2d9527e9481a4d81c9c6786ca8cf030b546f47101bce4bcf81410412706a88952fd95c0c6c064172d5103919510fea08be571539fa626065462c5881e9c39199ddd8d)))))))
(br 81
(br 137
(br 149
(br 123
(k 6 8 0x1f6464e4d11c7e222684e5b09cb67e16d8c3bf707e948389a1f8245b63570b0413f7f00b3f432d048633d467daf504ff44861fd03)
(k 7 13 0xc61d98faccb5b9f948669a22d5c0798d26ae5ff1fc5acb3d2705b57a7012ae2556c322df4546ae3fd3f27c0e192671fedb8125aae4e1489c1e63f2f6cb1380fb3d814867fae03fd3fb765d183f07d846f6cbf517d804ab9499b983fd32c22a1c7e427dee8bec667a82b918ff6dcdd08bba8fc8bec66f6ce2196f020b55e1c70db8d84719bc96e7b57413f11))
(br 69
(br 169
(k 6 9 0x1d83aae0ff43d17d809d8de85f17139e8e82c4d57c9d9dcc728a45f6418b82dbd2751124130b0746beb79cf)
(k 7 11 0x144670580e52e612d8c03feae07271b3945224b442dbd275135c20bc97a165a092f29a4fb447fe28dea1e7c5826b5e7858f2b5b9807bd5d8f44f96b447a2f99e9a0b87ea1251c359684c0c45b1839482d6881544430bd3fd12dcf4104beb319487a6896849cf43271ba9))
(br 157
(br 169
(k 5 7 0x4d08bc835bcafe43a9ff074b73f811eb8f5fc8bec16f166b2debcf)
(k 7 11 0x105e4cf0e867eba4844fc2df0836875fc8740bf28a4cb1107e80e039bfea27f7a01d34412dfac038c9f88f9c586588a08f7d633d06bc3a31852d63cd3fe3367d78cf2933d041fbc22747f23945f841d3d9637bea088cc1d15fac5e1c16a5f3c4d171960fd11410446d7f23585a1d2c6f417dbdfa80d35b985feb5b8b8461c3601e2ca42d1499e9a5f06407cb11413fa9))
(br 165
(k 7 9 0x2b9e51666209ec08a29168fdeb197175e2e039e49ff1e408f5a7fc8c3c8f246e6023168b5e3c8b1112332e2fac5c411ed5c20f9bc8cb1708c599f0807110c3030b7323c7b070d832cb118b05c07f501ca449ac4d9030388a08271d1ba93f)
(k 6 10 0x87124b71b07bf31911002f5dbf65afea30cc972d41cf8b06cbe17cb7d45f00329cf6fdbf96ef50b4a4f55b97e1e8c877b03fa3fc390c1e426072e5f2d41a9)))))
(br 149
(k 7 11 0xf96658f61d6593ec1d01f2c9ccb3f110fc27dbdb2dcc0b0b617460a5c22c41f746161147f0e29111522fb347846d5c58ce89201f6af621632548f40ecbfa4a8e07b3fc360ee24390e3a43b88689fa0a1c24490073f415b0fe8576353858c6112d82c08dc51416f44fd043fa08822b60b87d3cf)
(br 69
(k 6 10 0xb93199f2b8fedc40462e3a18c2dc47f638904058e8d6e37a7e5a0fec0a9f8d8e21b0715206e7960380713731cd9ccb06f3ebc144a429a91448dac199d1cc32150b7149)
(k 7 10 0x38de8be265c68c0d4ba0968e21c6f4f69210444e608c6467c20bb87c23989f20ccba09fe59e8360b9a666a89fa08cf4919ed667a096d791645b847e5201a7e2201803c79fad4545d0407411413f151bcb05))))
(br 79
(br 69
(k 4 5 0x36c74e18fa4f60d3f)
(br 157
(k 7 10 0x33f94223a8d5035e06816a7e56f7ac60eb7a966333e06bc7f0355e1440e0403b7bd2f8ef085a269d6bc3a8181a9a5f1d5fc81a18d5ccc01974110d6fcee82d5f8101e83af934bf267d3807a92d19fba7b57bd3f)
(k 7 10 0x7b0feb2c089a9759c269ad79d2038ff4be03b0f6e43bd03b6e3a97d0e047b2e96f020ddd07777cdb96fba2f97e42fe49347fe0ef6e7b1fea3d5cccfccf16b2cceaf0110d03574bfa2e8fe4fc03088b1df0c507e969fc9d5c030de13d)))
(br 91
(k 7 12 0x1c230cf92168a0d69bd20222ffe96f93ec3b35a3f40b3593f589d1d16ed7d64eb85ea1ade5ea46099ad3b0ebf9050ee3fd1cc8afe20724763aca29daca71d2501da91cdddac32b38660baaff238ba8fbb1736b37c80bfee702d652048b713973381da91cdddae1c450296b73bd0e6eeca01dfceb7505dc373773d0b3f)
(k 7 14 0xf40a088943a6a01a7ace9a04fc27a13a1ccb3d1283f4149341457251d0449a37ca1c07293f3b1967503fa7a65839b189cb803630d4582ee80d6335b3d96ca318349735b9928ca12ca416729ca7b17bb5e65adc3981dfd96453d04796cace549dc5ff4580d8bf51fc5b0e068d9ca0d1adcc071d5cd9e7a650b3f5d))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch433 : ClosedState 0 238 (0x8100c000000000000000000000000000, 0x2072410482402000000000000000000000) :=
(br 88
(br 101
(br 89
(br 76
(br 154
(k 7 11 0x246143f1881a218ffc11d7fa1fc869682c0fbc3706801b91695e7431848010fd99287db3e54e3f90b0071fc8e84aa918f783f9850481a688201eb816195c80a063ade10246051d1026fea18f246fae00ad462cf027f654153f27f0a2888638a486f1a3bc0c5fe124ff6070752ebf27e0058c710da92bc018531e129)
(k 7 10 0x3cc6b8ffca4de016c6290f57e80309a163f95b0060a430f1c3d214c784ab600fa43547bc63408480b6b17247516d81216522881681068c83a4e47546e5bc18c24190f0b4d2302c01be679d487827bc0c00cdf35209324121e5201c07050bfc7f2090cae11bfc74cf0e9c61437d70f4d01))
(br 148
(br 154
(k 7 11 0x478f3288654809fc3210d1fbc554a3ce820d4cd93fa0949fd4d3152c1de2d68bf40ba58c541ad1fc81e56abed8a0b51e4e7d4ecdc8bbf448cd93b7248a6c91c5c912c2752c92635e48d6f084293c889157d93b8a526f2fb06501c95c84d294896c5e6e0286e033a6ff)
(k 7 11 0x38525da0290e3c05a490d6c117d06298d5c9d0409f37e4f22123926b27031f9e4dfa6928910f2a42691bf10c9d0bfc7fe01d49356ca40456ad84bad17f8b74a23c3cb6d615c3c26cffa4d83feb56efc050fa0ff3b80ed92210fdd2252013c783fdbfa86821498a9613843f729c96b51086bd273eb283105214ca2bf842efa1c8b4165427e6d2fbbf238645ba7439d99))
(br 157
(br 13
(k 6 10 0x882d1512b1f3e3a269b857c7fa80d150b7bc74035c874dc1fe2155a6e2fb15e2555e37c2a09cf791fea4e877c8ca8966c1c9282def214e65434746f378d)
(k 7 10 0x23de4176508eb9159d0f3e603fcddcbf0c91c18d7e1cc82daf3b8a8185e274c448934dc5fac0ef4b03993f0310def1bc2a084fb15a4fb410025a8ff51ea6e2fb04a019d08e721c9dcfc36344e8221b3e16de8b8eb7f47592bd45a4f87af783fc698d2d1d01a3a2441a3b1a311af2a2e6e6ff))
(br 175
(br 31
(k 7 11 0x2c88137d701b97e404169d32b4802b24e09f62715cb4292b9b808ee2e435fc05434bf79eca014e7dff496c030d770640564744d8ae2ff3480825010740d2577030257d770faae02160e83f0d176571)
(k 7 11 0x9923ae4541524871f301bf01960b0d36fc0dc9c05e5641224773ea3d5c49d068e8bb280d0780697e70efd2c4ea3d78b207a38081a47770fa0d7727418f086d78a8181d0b869f41935c4e62019355c0432a691877192b8927e1dc64af6a6500c491331150b))
(k 7 10 0x12d5c043fda1df84b26bc88618d5c8efd64a7091bf570a9381ade01b877e9aca09a9c5726c26a7152701226de378ee32574d0b01319430bcb24b01025d20ec79f431016eff190d773ac199d0249b9110cca1b5e07435de09770349b19abfd0d2d4b1503)))))
(br 84
(br 154
(br 76
(k 6 9 0xb6478781831e10b1046e15c2c823727da18376baa8feba416f04a31a5ce81a060b2f03d029b8183ac92480ccd8ed78031d379d193664d8495e3f90b17)
(br 148
(k 6 9 0x5b2f379240c1765043cb99276e4292be49d995c87fc5fe10f2d722d8297fea381d29e60dd94439d3fe8439d9918a910f03bf)
(br 157
(k 6 9 0x10c0b86b282f3a0c5dc668822e328d18d78180b9ba186eca2bc7f2b99d1768d1d658ee0c83a0ffaf370377e81281b78bc4eb28ee062e6ff)
(k 7 11 0x1793a708654fe97eee1a7e32e58b8ca1fec49770b6f0dc3100b28ee5ff8957e065f8bc52818937e2f3a0745c07edffa7fb02e3a25771362e07ecae875e16017371d432741652885e906dfbff4ff601a7e320b86e863aee62a583ebb82c3d9d03b3aca2e2f15ca718a3a6e32875fe68fb))))
(br 149
(k 7 10 0x1540609c4a8fb0b04e8225011f30a41dc4bf615fcc370715c2d964fb43011cf8505f62717ec41f6837075b27da08f37f2533c8fb18e0c0e08a9dbfa53832222fd33cc6a70b55590b30b8320c1c02cbfa3cf9abe4110301c7a8ec1ad87f405ab80e2218e0c3d5fa0e8830f37f807ebf53d2f)
(br 159
(k 7 11 0x1b82cfc6782ac972052e26ff05ae3c21623fcc6e2bf84388cf981e572cc660c2d0c57f090682b24fb083b903a7e1bae0dff7e0b03ad711b91baa80486eb9284a23cb64fb1d416f00c06427354a165983f90dbf0066e0e7c61d17e8581fe6a942d7e6ff9f073597901afc145b0bfd4abf072cc7a098317)
(k 6 9 0xbf688f24edfa580cd7e19e4036bf0efc2185fa3201995e40650e74cb7fe68fb2fc55a08940f4b17fe610c3f0cefdaf030513a3f90bf4110498f2181add284365b0cdc439dbf07))))
(br 79
(br 154
(br 145
(k 7 15 0x7377578e94e3257978df065783d1903658370351450ae2f270e98ac63fd85f868ebb92c0ce2d7828c7a74019bb98e84e112f29c665c0be3ebc2fb05f1e3fd2bcee7e2701a5fb1dc1fae28a12c9cdf07e6065440641fe8daf03052742d87f43bc3fa7e17d786ea71d8f0301783fc5fead8fcb07)
(k 7 10 0x8a0ff234144e9e83f9088036fca3f38a06aa8280c8580c0e7a0354aa25792c2d95076d40c151f62e1220b5e18c0403b19e9381a03b1889781dc1a884b3ba883fc191a42c11033d0646696865443703056f))
(br 149
(k 6 9 0xe5a4070885b111b81a18018449f60ff0bec039e44403e285b52ae15c0e5a0fd09d579715e0c2d15aaefe0e4fb27590dc570c61eafd25cf49c0e916a45d31112f)
(k 7 14 0x2180a0583a19f31f4e60705a3fb3f1f47a09af25c7a6f8a0e827d83fcb407b989f63fbef43144af90453f1b8ff42b9fdee284fb3a4190d3fef590302d0b710283d051704a4fb0bacaa8432c85fa42ac9f611774fd65741fac83f591450c1fa170d110598f1d09f62fb2fca2038d0948a620340a071d176f)))
(br 74
(br 154
(br 71
(k 5 7 0x6b92e38b3d16041291e7f93b97ec629284bae00cff30a4fb431660bf722b345c50321d832717)
(k 7 12 0x1182eca8f911fa218ef983a03f514457984f06e2115cc10cdc9e0c5c2880a28a287fe6428a3c18c56501fb7f20c65443885dff6dcdffa7fb046736500a1a2298c45c58100a64a2e28bed83a4b34fdabf4660d4e16d225c1ade4199240c19ce5d7406b7a0494348dcefd8d13ec6f02d6ce64a35c1fa6f40ae9c4dfe124fccb2183f407f8159e77b8c0806de8a00c27920584f8c91371777))
(k 7 12 0x64860464ed2c16512eae111ad5564491247911470313ed20888309d140f7fee89dc992aa55a55c2a9b8446604552cc07eb999655275715c6e111959db0734e031242dc1a38c8c42380d1f669570b))
(br 42
(k 7 11 0x13bc676d70513ece20d2e2fa1c42dcc0e22ad32e348147d1a49e7cdfe16ced4e67b4a283f48c4eb8b3c052746471f327da4813bea5fb49711680e0a9de5a18b60333d54bf02fb07e81d6c05bb60eae9f692759)
(br 58
(k 6 10 0xfd2324871490300fd710e84886ff1fee4ab8558c9c24b8874c6522485477939c41fa1a2033455c9d6493e62c99e5fae2c99e272f4555)
(k 7 10 0x2fd31939c6aa0281c2d83ccaa4a4329bfc0a12ca51471491cd0c63114f4632903554bc54294d98c0393806c11241ca56c030c6d2178c6860e4e0ed6cc957d98ca454df23255c2a0abe66ff16515fc230bc9c0598cbca956acaab48cff3218436b45490f)))))))
(br 105
(br 89
(br 157
(br 153
(k 6 8 0xc46ecadb03fc46a65440fd82b6aeb7201dd70fe9b872a2db1903b520e9b81fdc78dddc3c87ec79f77559)
(br 163
(k 5 7 0x912d4bc0fe7745a9bb3ed0400d241fd097c2252df5b70dbbf0fd8db37190dcdd7f03d7)
(br 173
(k 7 12 0x23c3fe74a08eaa8411ddd3bdae2a61485d73701a6eeb80d35c79bfd546b1ace4943947c28e8165bfb530abecfb06e0d1d863e9068ec28a25b0e5166be9069285a6d80ce4034540e3f77d41566c12f484a2af4cdb77b435c0b7536b6a20e5040e60507740c7f117da8fb6efd)
(br 183
(k 7 11 0x778166a56b0a82157775cdc5ac2af9ae2c9fcbf63ab059b0a2080d6597d83382146fc7703cddd0b935ebbf928e83a076e46e25a0ee93ec51328be5cba81901eea14ded48f1ba491e429b86eee7559f5)
(k 6 9 0x47db852b70ff853d23a1dc5935c781ff74f09d2823aaa6b8e183208eee82880edc031d2d2f51e01bbac8569685a751c972ef6a3bba07f475590995b28dca2c1d6b2d25f5)))))
(br 139
(k 7 12 0x1da0d1b6262cbc938662e49c66461054572330ed24bf2487666b24fd552e40616d65e440874adf589c169656fd495ac350cc33b951553b0c41d83fccc0659dbd10343a0c49de476b965)
(br 76
(k 6 9 0x590ccb2aa0540e3459155260bf41de99b0668e5c90456d544ec118591d27eaa81fc88e1405c58bc8b5b25d10591d3365790ca324597a465a0791d338b59db)
(k 7 10 0xbf03034595500d4303991d026121558c742cd28cb7f36f212813b2bccd91e59328e866248cd44551692466164691aeeb2074767fd076e493596537fcf85fa89d855ad12bcb6c6dc69945415635649b74bc80ffcb5676e2c35bdd242acddf89206db17afe19659907))))
(br 139
(br 91
(k 6 10 0x147a024336903507e874ccee14cf252acd668dc809c29eb44ccfd6465014052d511946e8b82dc81ddd36c3a173f3337)
(br 98
(br 77
(k 7 10 0xdbad048d21a1e4a2461d999650409d44db33cb09cdb332d1b60eb31600a2a124545fe1ff0ec2d0509c5fe16e68bf41682d2dc8ca169e417bde9027d8bec2fd20b815356cbf5c8688b492e40e7a4e4b8ec5a0283f6a5b93337)
(k 7 10 0x1204e59f83d3f214b47403fd940333bbdefcb8505d65cb2c9fdb80507fb0ab20255655a6837740f4ec9e14dd040d1f81b0a037acdb0bf4fcc103b2e5809fac770a7a5a892297aed774bf9053717))
(k 7 12 0x12bad960144a81691d0d2428eac81ddd07614dd04016e58c0eb2e5874afe45a926af7414dc5c410cc332d36d6435dac823a20edaff5a4b96326c2e921e80aa20740e93ec5f6748b82dc8150533375504a3359075741ff48924ecf0edae1d335593)))
(br 114
(br 98
(k 7 11 0x1405db0bf178d03a5e0a014759455adc05412ddb3700f72017b532c103df8ee453344df9df828029feefc1d44038283ff183a2e0b1a4b81469072ddb5501aba5f8f45c17027235537fcf81a32db8bcdb5faacb8650fdb6c65bf45cb01c2e8389b070ff8bfc551dc820a155741efc4b916acb7155fcab4107db59)
(k 7 10 0x154416058055106594ecd6468140594b284d62bdc16ca3201596e474dc650cc334704f0d64077e632aa1db043bf3cb0748757154cd66fc373c9742c831b83a20cec3bd36e107d241cb9d80a3a5e5d00a3f7f00a2dc3691740541cda481d973b555193))
(br 84
(k 7 12 0x1721b8586e0a79550fc09371700657fd27e02ee8e9baf87e1972c5c01c0a066e00d6cf372aa220ca03818e9b80b5517e3a4fc82e6580c75dc23c0c741cde9402805b95500aee22ab41cdc0c1545cdc03aa80ee72c4454b906604ee8eadc4552aa9b80a0450416c1e96e55404df4a2aff4443f60ca0a237e19774e1194741c2d8bb741694dc0c0adc8bf5537cb99)
(k 7 9 0x514c8bfd0bf40c1dcd23aaa15465cb83018bd28d2329baf81281d5f0507eac8018e8b87bc203a4ba505dd37075de6ea0403e9370cc029bed964f303115523403c29e8060a348a203115507a051d0063a00fa55694050380fb61541405070311371541)))))
(br 98
(br 89
(br 157
(br 72
(k 6 10 0x15288771d0ee2a1fb1969c0c03f6dcb70caefd6ff8658525aff440db91ee8c5dd18b5e9f99b03f957500d9476fc0111e2cbb65db)
(k 7 11 0x1d6be1c297728b1d07516b901d17edc82d1d9d4b1700c2e2e69c5fc9dd09037f776b60504dd065b94e8eaa89d1d170a503b9af4d096258ad788bdd292f1f4036df099adb14a522956eb4934be19d38457db141d7087fc5fe3152e9401bff43f7721492e2cad41b7))
(br 139
(k 7 10 0x5b8aa002cfb991d004cbb60b5f4ca2f3a08d5403b28047419c6855076517b9033ad555b9ba3cac8b22d332fcbf1d6d8fe6e988cde4049d04150ca2b9a0ffa9c0130d96fc1997e020cd8dbfc365991d08601fb86cb7e2edb0d)
(br 148
(k 6 10 0x66433b8ab164e9dc9b8bc31727420c6a18048b19a75949d219f48b651722c3285fe2fd0ab3b7e9a32a76966e6459538828ba5791165a5932863e901db)
(k 7 10 0x1548601bf1e564bf01a863a218b9e40c01acb7e036fc0caf799b00cc122c54f2ca3a00ee4bf01a593417e81517edca2c9cbf0ca3b0a1a2e3280108c5594741970ee5e43e9945fa068bf654d01e18b84fc8fccc032cb28b78115c677603b66ff9f))))
(br 117
(k 5 8 0x6ea0b88a9b0bb887e175d150910c2e2f03417b95d4d)
(br 81
(k 7 10 0x32cf4b51f828ba1d010dc0225ce80a20cc8040d340083801a724eff2cd102a8c58db3cee8cb3f5d2685b0701c0041f60e2fd17f8ba11e5de69c55104142ac156c1efc793dc8eae07db8b59)
(br 77
(br 137
(k 7 11 0x815b00fda7d70100ffc2c58bfc30d4d5d17edb055c9ba172e8b5bf0d3748fb22d2f986e93ef8c2eb6c9f643f19684f90b47fb96608173c04795f8f28a6d9e4b5bf0505cbfd1166c1e2c3b0b6badb047ba33791fe8f25fc580769db177541)
(k 6 9 0xb5372fd85c274ccdeb45ce0b6c2048c67b602018a848ed3716e6e2fd9993a2e9a6d80e2e2dd024627405b737fa493a666e4dae56eb35f8b))
(k 6 9 0x5f86e46db05411dc32c14fc4565afe5742aefe347a0f433360e6581fa296acdc15062cbf1997e330df74bd2d8ccfe341f8ed04be7a2fed445ae9072c5b030575)))))
(br 96
(br 89
(br 157
(br 91
(k 6 9 0x1fb603102868b374dd3aa20b3ea17d8b31b764e82a6e060e7981cdd4eb284b037db91b77e07ed6b725933)
(br 77
(k 6 9 0x40dc8cc27ccc8fd11e0fe99eeeb9b83f07f8fe7517d89d5cf4c68ea9f4e82e5ab23f86e2fb0bb29ae0e49f73a1d505c3ba663a2b49f60dc74cc2fcdccf5c2cc68bf3733e1b7)
(br 70
(k 6 8 0x11cc63abd4d722e06dcb737dd03f60b6e46e066bb58b9eabd2f45c66358dfee1810558a70cf89a83bd3720c154d631d)
(k 7 11 0xad77578a83a9104f999af0485125cc8bf2dcc8381801bad6842d7cd84e81eb8ec88331d25ab6dc1448f742475194741fb097321e274bfe1d031715c5007598b01c19d780c0e2b3a02aefdbd0062a2fd3a5367dc3b9067d64b0b9860a82f877a3a4fdbadf91d374d))))
(br 139
(br 122
(k 6 8 0x255143037992fc82bda0aceb282a0556f3c0aad84123fd2c9cc4048533e4215ffe2bd6214e401151251c0ff9d33)
(k 7 12 0x1efc2fd1543f9c30020ff21bb45ff0040185219c8a8288e42aaa6602ac77eca01d6d7e4893a8e4e8ccff65b15012145c99aac78e82d2c8fe4a23e812139ff49b4101313ac595f33791544317cce3435df8a372ca1acb406fa2e0cca28e5f8566c09ce8650bfca433553763db))
(br 76
(k 7 11 0x540c2caa8a24323564763c0fe4121363a2fd0fe62d340fe52c3a3e92af8b9e90cc7f2090cd4555e445ac8313feb2404310a81ed8156500c5f514300c01ee988b7720202a9607fe05540b4d330f)
(br 148
(k 7 10 0x5559214d6030a266aa288019be55f62a8bc31713a0231a182af710f14c6ca19806863fb28b81cadd39442a9b8cf98b659b99006a2358b2823f92e43f9749729716f20087d0aa6ff630107f91c8b59db)
(br 175
(k 7 11 0x58b9799b2bc99551d0018ab1aa89daf192722327910aa4e26c289a034fd84878061f42ccc0b42c0625bd46a18330f3cac93659075fcbf5e8cc4f9eca2e235dc5a0feda2f2053166d854fe34478e8d36ed146aa99806fa0180fc90b056741fc8de6e42a848a62d94139f466f24e8cc3c3889c7f607e84e62138267e67b6026ff)
(k 6 7 0x33bf2fc01f22fd577959063bf170543c18bfbcb28a71715ca7152712c26a75502e0f094d0b))))))
(br 117
(k 6 11 0x5cea19622809f95424048581617b94d5d18c6f909e5c5d02c538591b6cba00d968a831715091742e9ae26e8bf6578050c9b154db71dd811d4e21d4f43fd7cb1741)
(br 77
(br 137
(k 7 10 0x4934858b0661629c741372be2582fd26e81f9e8a2bce13fafdc187a0a0382fd2fc1cfc0932c5bde01fdc09575feb489d05a7011bfa6d9def20b8308f97933c2d1455ab80a9d33cf40b2dbd078b375deaf1bb6a0385fa0b3da77541)
(k 7 10 0x15a1bfc24b98b1c44e115c41fa462de2dae6b83f401775366e3f934e3c215a1eea4d83e2d7c9f69215f28b8570892be0ea6ff2fd9c22fdceadc22c1facfd4eeb9b9989a1d71692be27534a78b7117))
(k 5 7 0x126e17e9a1baf82a081d8d0a57483160244daf5d2bc0703410b38512d583785095f75))))
(br 107
(br 91
(br 89
(k 7 12 0x2144ec88bc14266741cea289e41e0a4dd170703c9c03e3f24e0ccec8c69f8910cf99d4270199d278d078507e0bf7745c9d5e97b0b221481fe5e0a861d49c13bc8291d3745c1d0bc88864f1a7e6e8291d07644ad2f3f050747505d025384d7e3b3b22aa661480cc1774a47419a1847ec284fb1d9d9103c1221838490f752765)
(k 6 10 0x1cf8c9f93f4d1d20967a3a5b733f09e15d48b0eb3a660ea2e0554028e934176a20a3b16592f))
(k 6 11 0x354bb980877164e5fadc1a488976e02a0bba288e86819d2239d47428802faf4818662a3a1a0fc16dca4910e8030148bc817809bfe7c010022a4965752721))
(k 5 7 0x712a864cb9397809282701244552fd8e2862f7d41))))))
(br 82
(br 105
(k 7 11 0x4597c01fea5f852aac9085c0753be7591d4deac094aaea1bc5ac908389a2af388533acaf8b22c8b3a28d850ea039d70cec2768bc806bbac87928ed415521cf0c3d30a8485515bb756b2150dcdb1541d65d5046715ecbbf0d165042cee994dd3415fba0a652ee1434073974c599b412111)
(br 89
(br 98
(br 137
(k 5 6 0x7901bb776014f372415533c070524de4198fecadf3db01)
(k 7 12 0x8db0d0bfd154b004b9654d1cb82dbd3cd01c028df2411d9d01a0dfe4e3318c980ed978010bf4d0d655d0016cb3b2bce78013e9c801b106982d90adc99801070695d8edf9622a1a6081ee594411d70c171f57601990757619aae1df8022466e641e74a9014ca028051d016eefd0f0f4c9d068150d6501a15337641d27ea3ec417501dba7))
(br 99
(k 5 8 0x1562c6e07554cc33711820b01005fc5e4781303aa878039bff740112eb9389d551759b9)
(br 104
(br 123
(k 7 10 0x692804852a90c3659cc1390f19d7405d42fcb1d910441bd07850b5563cc115d837e009170fb568387827491629a1322c8bbd07850277eb109c1c940701e2cd616a0aae1ac8d9034544d869fed74b12e4b917c1b502313b1107222a34b649bbfe8d99b67070f65)
(k 6 8 0x9c2d1d074afb5fc8847ce8e81e4e09bba478b49fd416938e8b8389a0b36506261943c5bc31170a558f07b9))
(k 5 6 0x1c4010584e3cd1b2e78b23338813e6b289d1d59b95f))))
(br 117
(k 6 9 0x1d418c0ab3d3a080ed9960e21772fe8749f380e02d5597724285c106f2177212e2f60e6b9150919c3d4741d4b9d0774cbd3438972aba6cb7b11)
(br 81
(k 7 11 0x72ccf2f9b80e1e72dcdec0055f747b079cf038e80e983da9002daf9a089a0737150e7ea399380e58899e1e4169ae607fa37cee8b9736d84854eebc8f207734d1118630fd5e4179f1639b4411011529ab935c2926fab99ba6ebc92cddf5041dd79156f3b64fb1117d807e814445c2bdb80468814dfea355337b59)
(br 77
(br 137
(br 99
(k 7 11 0x2e2c9a4593476518be0fb4ef79164d170713446af8b70f3ca489a8f3cd8f780e4d632b516777254817ce0489d4939e8d7fa3b6b2e41178f7c45830b4d0a9078d1dc69277bea4cd7dcc5bc388127228dd37ff1809620292cae0f3a2685fb720dbc501d3f6ae4983fef24e1578a9fb04f1936174d4111)
(k 6 9 0x6e95f3c588766fd7f41f3c9c6788b17e83d88bd98f203ed8f2ea1e66c2e9a223a9722c63405bb99b98306e7bd2430dd41cec13b1cfe75f))
(k 5 7 0xa3015cb9a4c39808270921c8a19b3e8d34dc442e62cdc090cc17f80a52c149cfe75f))
(k 6 9 0x9bba820ee268289abd3ddd08db70a82ea221b85f91888cb113d2accb2fe4ab65828527a226fba257b))))))
(br 91
(br 105
(br 89
(br 123
(k 6 12 0x4f361643ef4942e66de47797fdea1e11eeab30a6080f296b007cd83a0c75294900eeab37223d64ee167fa2364a40fc3e043f9b838d)
(k 7 10 0x4a651968cea2c8388317e8768f10bbe66b212848bc0a4ee146b25025949c8d0649b0917e89827505998ea775905283192cb29fdc819c69f8070a214ca5241807b29b949f8c824e90fccc0299baac8052920e4c28abec5283372f91))
(br 107
(k 7 9 0x1c183a8e9f8161eba8b9980a0580c4b81ba9e80f3ba683d5975ab134b2650f5da329867a4e1e99bac883833050ec122a02c5a12ea01fb67603c8c5a88ea21425043a8e826448b00a3aab753b05356028b833653f4db9)
(br 137
(k 7 10 0xbf3582f3c2de082ee47492a08c517e87f3f20ca81e260160c1df98382d4407e08137f0d7be0f0830a77e60f9e1063a1e2e8ee3fb3f30425f302ddd240787eb60eff73ce6d8d61283b33850ec3b294d9fd5838b6330ce144a214cc16e4c11342c3d02cd90a01cf59c3302cf4359ebc87a19e8c79fef885073bcf75)
(k 6 9 0x5e7e235e8126d8cc69ea0c826340827633d22f1705016660fc5ce73ad5839e8a25cba887770fd4634751dcebc27a1d49c3f22f68cd949b4c9e4770f2567))))
(br 117
(k 7 13 0xa5b60843a85968b8150b7103ba7750019ea745d0554bb07e7a9ae20b8834e420e018832d0b1c5040938a682a05d39061243734a12c66d681dc83a999d0a7179d0473aaaea0a8520e136135a00a062a53724222144cc08ba866a31a28844b74fdca48166b02c6639b9217b)
(br 89
(br 141
(k 7 13 0xb026d0d9dc572527e00b07722d7ac6ec1cd8b8bf407dc81e2eb2588a5823b2b45cec81ca664458a88b9b117361f909ca41c3f3c4e81772b202a1e160581ee407d881e0ab33be0f3601efca507179f4a14adcd203dc853161b20729192cce888fe5909d1be2fd274db937c434d13476834b04b893a0cc999dd92741ca49d83911937)
(br 137
(br 104
(k 6 9 0x1c051860fbe0387dc801ec81ca4419f9563c2a8ab860e761b2537e2e483a2bd070fcf1720a2082d83efdc82e6c2d5517)
(k 7 10 0x2c740b19b924419c88380b72ea6d82e0a257715522516783303f660c550bb902c1385dc8179e464f8ab220702d1a55cf05bd9830382ee5d694911540f5a172ab5a106b70c5517007720a521d4557741db1109d028966caa2e0ed9d1a2507f6eab72156e4079d117b))
(br 153
(br 77
(k 6 9 0x163202a534b4e039d4c15137cf2167e5282f3c12e75ec0b4752d9e4ed3d28b89b00f3a526f2200aa6d2ca4cfad75b900729a79d11)
(k 7 13 0xb5b958a59063226a94db11a70e79bb9cf01c19186928ea20c8eb86790b17236cddce82c34b67807290a582ea458df6e9c836d8cc69f82f2d1b74f7a6d8ec4e94c98cf0abab6c0f371b0a20c0de763475b5b9472d5b601ee6769c28c193a37db1905))
(k 7 13 0x1da5822cfad33ccfd914b4e0e5245944e2cf8333c24e7f389b414588807c88380ea26e0c81d410ea829d9b1bd699e4160c1819070540c0751045d4a634fc0caec17c89b838cfa30b0b6f41953820e7ba875411b8a83ba707ad14e0e1bba94c6c288e190654e0e11e03866757a0c88e0ff2f373f910a4298b01d813f569bf3682220a52871193a4b68dcfe725))))
(br 137
(br 77
(br 104
(k 7 11 0x33c60c180f83070e6667509faee160383994b582cbf601c073d131cc2fbdfcfc0b6780e9d05b982db9146e6660a583739fde058660bef04c3fb9859e85cf783fa536e05ce9fa480b4925c05a8c1b98279e09bb30bafe8bd8805d043fa14899d4414181f2e9bf3073b)
(br 99
(k 7 13 0x1b603ec0a0e2e40773670e6ce870772e82efd144221d00fde1e023520ee64fb8d3bc733d04572ea1e9d76eee1e8d60edb0446b7329a93f2dd72105e444db2b9b74a19e0c1135d6bcd482d7ac3a4fd672e4176eee660cc3b93fe4fb1dcce359c0741816473a07e4771d13a03a0d487f4007d83ffa517f80fa7850605a7fc03fa44ce3418d077f3d17)
(k 6 9 0x77d1d58332d170e9f3db1102d22106ac41170702c839e54826e403ff5b720b82e8fd0a78d660181f7cb35d411175)))
(br 73
(br 104
(k 7 12 0x1e87f0b65670ca16efbb11acab195afac0fe60c8200f2fd9e8b41dfcbf398160f623a1fc83eb2eb2b3e4809c28cafe26fa40f17e8618987cbf9839d8665bdca0c146c57306134e7725382052ef91fc9632e35a0c1d87cb88337e61763424ad9eba87a16cf59dfc1c10c96f4736530c0e333d0b3f)
(k 7 12 0x1d3a4fc227493f26e5c85204c182cdd34411d336765c8480177a66b90985eb09b85330b6e474469865b3d0713e7a38c9f94d0b47b227e660f32f9a02d35be35cbe18d61726f9c105c18e33f0163f91492a6adb99b82904e6e1ecdeda0848949f8ce236dbac6f0b5a22ea01c7441a2906398187f0717fcdb38144a269822685a2877023381fdb79b3f7b))
(k 4 6 0xd1670ff468b3bf9f8933f33)))
(br 141
(k 7 10 0x1066e2e524b14eae45cd6a48886727d9727f091e9bba83315b362949cf04633bb00f62198d00f362949112ccfe3d20c64de2c67118463f170663b292c704f30980f97691502e3219c383c683389f6328d389190e67761ccf40711907825ca74a411b7e412079cfcc2c6403c580eb917f9721503948b7bd02e3fd75c1cf49e7)
(k 5 8 0x945a710a4209e97a28a0828a80b546f6140c8b9e80751058b37))))))
(br 101
(br 89
(br 76
(k 6 9 0x2ede8bc14a30068e1e00674540f0065e2a0e0e4de1e4e8a8c87e3a4ee15474b0062a5ea32202a1a3187406eea19f51d2c12a771)
(br 148
(k 6 9 0x1be3b3584e0566e744dcebec882206e529631d6c8978e51d8a9914b2909d4b919b1926cad044a694760455f6ad022019d9b91a7091247ce3cfe3a13968112d0159)
(k 7 11 0x31505817fa094b1991057310111db00066c344400c340a8ca598801319b91db0040103288515cd28583fe8c056e4235a09632e21221a06221c406e4a40c644173613722321c406e453cd8894d184b2906da5c88cb880081948ae17720e4342ca9c34a55a228fbd9044115cb040bee41786888194aa351152902d0a99b67f988cc880e4351f71a7486fef0d3111db05)))
(br 86
(k 7 11 0xdc15dd44018c80f903cb66ee601dcec949a6432c8433939dbd447316c1f73b2389cc5b07dc9d22510c735d1c555dd451e0c231469a831900397e7064194337cf5dc4b9786405cc2c9f89b63720e48c114960f9c41acbba8858372904303372a8862194cc8f7597f7b0063997165540fc0c72868bce1e8063d0ca1bb8762d9baf40f2a8595b29f702f5b37030107)
(br 87
(br 154
(k 7 10 0x7d8300c354a3b0de2f97b90d2b15c94643510d08c7a12e5d9c86fa4b8c997e518c3f9714a5863a309f6f51d1fc197c88b1831d94e062683f17e87f2f06160094e462f0323380bfc8edb99220381a072e00b2a430310c451782a894837868bc6325c37b4c49b08c3d2f0d73db11)
(br 149
(k 6 10 0x164ef144da91881d94a0d6c1e1dcbdc9b6b915229019783c88f529c5e6216348276dcc0c40f64432c8ed17d5b7e5c3d566a4a41c076282fb46b9837caffc3d2331db11)
(k 7 10 0x520eeac3b07392e5919707efe039cc5fa06cb858fa9102dcc0b28918e65143145bc3741c16a23fdcacc1f390653838e6162c8fa3a67d8bec4b81d9c06edb7c6846044110ff9f403ffbdccf59c28a4423dede623e8220e407dee67a196fa65b99eb380ec1dc81a22b21c8074d088e69ff2d433f77)))
(br 96
(k 7 12 0x6d88e2a14456e407f372e1649d176c449d12c14db3d21c7ade145147aa74305779a8f3ac83847d8a8a31502ff37fcc529ba30b01e0b5983b900b4060ff17219f9e82200cf403951737c387aa926f9c0893ec1116e6c5b37270159074d04c83cd9e81236d14f4b516816db3da323003bee29540b0541e6cf45c41a887d4508a067aa7074371)
(br 84
(k 7 11 0x5c29418c8259647f35a1e67a2fda337ce3077210e2b3a538fc29150337c021df7d0c2dcc0f56a0c0fc541fb283086afdbf290dc837f087561d8be282e2a628fa2f7e2fd0ec9d2cbf8ef63be0e0645fa0072a7a1dc650cfc015906feec8156447d8a86f4ec38b6573c86f9a90b64fb015907ad11)
(k 6 9 0x259382a4ba31069605e5d0613ce20c395383a19d8d9db123366d86d19b6e36f8061a2e0368c04914b8068183fc0681ec9220e5203b2c0703ad4311))))))
(br 105
(br 89
(k 7 10 0x364409dc180e08db74a01eb4ee14750a296196799835f3839d565549c06ed8b20382f3105dd14b52aa521d73c05155d566b444137d20d3119a388f3a99ac82e98d1978961641e6c571646217964cc16b423ef440cd8cbd5c0fe52c332f05838591)
(k 7 10 0x1246812aa5a1bbe7b611b57b6156ac1e2c55755911408a3fd558b59005150309b6fc583acd6a68af813844a12ba9b8ea03d68522eaa40b750a26cb6bc22a890ecf2d106a2db8d5510fb601d445428a383d274504ba9b828f983855db7736c3496fcdce0eeab2762456467822b33645af0b23de10220bba2537136ad1716459ad11554da5))
(br 117
(br 99
(k 7 11 0xcc05dcb39568719902138a3a2ce00f5a9a2f1a02ee40554db14e2e0e5100a9cb3c18660f739605e5c0ef8c5cf403ef8ae40802ce7215971b6432fd816db6732c5cf40acb8ca59b64085e5c81830908d1be524d9500ed59ddc0572d6ace7243a771)
(br 96
(k 7 10 0x1385c65b8802cb090e2020576f2cf50e6607faf960ab88028a02a6643013d02f1a018705c860082cea00ce90d383821030068f065aa6c009085e741710818a8a72119838b52114e3d79010bb9)
(k 7 11 0x3010fe2a512905e06cb12ed23a58ecc671472a7e05e7f2243cbb485e1d6559e9c54076c5d005cc0cefe2ae6528302e730031917e8028b2e2a228380217661222b720342c02a5817bf3f291921e7)))
(br 137
(br 77
(br 98
(k 7 10 0x45a36fcad032e4a701405b95f8f63d87f446f29b5b822689b3d4ed293617a90cb16ab82996ba022e9e5d4ad23c8f3fc93b1a02976f4bb168ff41fc5cf47b0517fcdc58383ca2f0e6c8b17e845cdd980fca97a64c45d9a4ebf76a035749bb349e2814d2f4842123741abb167eaddb)
(br 96
(k 7 10 0x568a428828050727eee8ae1762c1cf45100817165a3a4120fe7660c1fc85dbd8b0701e02177220d5c8f0722c0f4d85877077202e0c16c783a8938a75d36cec07e79368c0f2883f0ff833ee0c5fa9bdd5d2693eeac51173b2523aa745a5c9e858ab57db33c2f43fa0af69d16875df26ecc9d03affb6ede82fd578b3d0717)
(k 6 8 0x1639e2c45ccf01876af2e1385c2ecccf0760e4e007bdcf0e968b909364d03b4d170720cee6b02e4d4445906af2e1db59366f82c0f5a834db97b)))
(br 89
(k 7 12 0x1226781817dd0a316013f1ba0ec04fca4291186da3efcdb207012757005b97501f722701e44040e940bee80fb903c1cfc03d685b5d831035a4e05f74b701f3cfca55c053660c160287e0cc297a0b1e0e07ce5380b360041400df801dd1f81ec948ba1fc6a955a064025a00bacd838017503301ad014fcb4004a68c0175b7db11)
(k 7 11 0x80edb0a4b71fed808897206e0e9b56117b134338186f9eb380b3302fdc5073f4d7b117b2a30385d070ec9c5d295700ed6013baea3f5d03182521987b72160ddbec55b26efc378b074da509b0237705385d536b70407f4f40a07e067afe16ebb56198b08f5b8d00cf5d41c4de5aac01e2cee0fdb31d58ab73380a751db560d773f5ddb1117)))
(br 89
(br 149
(br 98
(k 7 11 0x5389d7509b15757909137c80f2b4e0b5a17eeb9e139274b4e364377c5493e43ae7a9efcd903cecd8a3cf03b4c5b755d0634e2f2a9261893e418d38be677406d389d819b055a277038df23b90c0707fccee9f8294831cd34c62794728c199f85d933147d9780e1dc728fb07e72eb1a69a4c770d1d4ee799b31a70573bd1a39e4389223b8696bffc628fb19db)
(k 6 11 0x5465c522059320e0260c4c8256c3b1529b902c0e058a6e49c4181c55be41ae42403cf7133e469403cba2b720a47ee201e74418785dc8c80560d740c0f176440f0775cfe7))
(br 153
(k 6 10 0x36da27e052e4dbc941807c2b88150f1701cea5105dca582b8b5542f3e940aba82e16058c8158dcfe72b47511c32a25205a7eb719db11)
(k 7 11 0x16d1e00e94dc5a08ea2cfa519e07ce110d941e79b80308807cf9e5b7b0a5394e8fd011cf7503d699e718310607a50320e2207fa3919014cabaa0c373f9cfc20f3e9414807079fce1481c477634290385e8d0b82f0a52b9cfe441d69eb40bee8072d3f291105)))
(k 6 8 0x144565d063a0ae2bcb8085b987332d740459f2834af931519ca4440bedcc67cb066e617377b)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch561 : ClosedState 0 238 (0x1000100c000080000000000000000000000, 0x20f2410482000000000000000000000000) :=
(br 137
(br 93
(br 139
(br 77
(k 6 8 0x1a8ef671c6aff0a55a8fd2d3b03607fa340ed34a148e9293b1362ff013378a709fd5803e6ac7fa00e5fd2ac1ffae1fd0da33d72dad11)
(br 80
(k 6 9 0x5ff695879478d0cc1ed495a3419bc82b27e86da59f3561dcdc2a4d764cc3f61583f7b070f06d692d11ef20a34cad35790de6a67b20d32f026289fda9351361)
(br 74
(k 6 10 0xd20ff13d589b1110c0a131683fc450bfe6a0f96118e6a0cf57826e6610c67560dea4d2da1a81135ab1851de4071a3483ff23d844c1fe952219a47ff561ab08f73d1dda61fd0fc12b)
(k 7 12 0xe68a259cca4d409cd7944425914d59c1b18f4a114103cde2e88c887bd481bad6f3d958f71301347ecd82513a3f53f7e627b6807ea7ec790739d68881be7dc1189c2803f6a41feffb1d01ffa93692854e0bb9b6b4dcad18acff1e5df28fd1e52c2bec1fa1ef1f6861a913c735ab))))
(br 119
(br 175
(k 7 13 0x90247f67ea71d8855d111a41c66ab35573a700f12760c984810bb0acfb2cc356d07ed58883b048b8943685ddcbd2cddc8cb3051d377fd835e505cec7902f0e3ebca3ec85890901e093f0fdcd54bf60e87e1dcd5674eaa8904a3a3b37082369ad588eb83b291f4f22fe946f520df2223b9bb688123208250ebb9a8ffeac1f5e63479570440ff1909ef)
(br 151
(k 6 9 0x20624291d86a41ab2cc6aaa5583ec03fe5d121a4f21f90527eeb86a0bb5727ea3e4d77a83fe5c1a86a0fbbb070c276358967)
(br 157
(k 4 7 0x55e18f13f75c01faf21f900fc83e6ec8e798f3d)
(br 187
(k 7 10 0x6a1ed2d0a1214b02abb21e4ec85098908c0c83ee3c1d13f5df5c8f17a039189fa266181c0fb366d45727ebcdd81b59766d4d907a83fddfb4f2e1a4ae249faeece15784f306af31233b850a0f766c9c24a03f4742b93f4792367773d)
(k 6 10 0x15601eac123a039223b0bde0336aca1e4447fa01c4c1f6ce02eca325635c1f61e6acf5da07fc787927e91e3393f427e9e41ff2e0cec82b3b07a3a67098977)))))
(br 134
(br 151
(k 6 9 0x238993f46605ffc67907f84693f5e413f635dc673799a3e65c3507fd140b04d1c30f2a9c674b3589)
(br 187
(k 7 12 0x26330449fed5b4e1227fb456cd5e0856d9130f4de671e11424893b11554332290b1215514eb892fd9e8a755e0a18133b05226c1551ab3dd833ab398d2c52381df53507f8160acd43fe48954ff68a06b4e67b215d9c15e9c966a0fd1cc09571d89770cc2ac44ab35f347d81d351b982ab2e01fa1d35892d)
(k 7 11 0xbb0f4a707b3507fd5c794eabbbc10350d476d576ae5a3383f6238164753ab9cc7405a2b66addc2be084c4689dd8ac529fec238ff72e0ff0166b8e6ce4fd1fec1fa3355c7624058ff6afb2ee0e67fb6ca3ec55889ce5c1d892d23)))
(br 144
(br 175
(k 6 10 0x74d44e0e9b82ffcbfb69773647769c126c55b99abcc68aabd3b94e1a824dc7411413302c96731903d661d837ab77f8371ffa59a855171107)
(br 187
(k 7 13 0x35f779105bc350bfc3b1e447dc891044fde1428f20a14f1212039d88aaa5fb3d0797beb0ec750c1e5ecec22cf763c98466398c879731a6b41cb4551a86a2ff2fc47792d764cc73197718277691bea41a9dc486735251d71222a259c692d092b)
(k 7 12 0x7b3b08dd87903d841f23cc68f20f1e0cbb8ca8905c64eb1e61fe1a89fa03bcaf59c877601352cd5d3cc7816349580ff41ff2e34c4c68e632ee0320ff970ba13123dd3fe0feaf41cb48c23468b5a90c9fe4190fe96a4683c8d0fdafec46b7c3fddc2fecf4088bfd0eec3d07917f83fd0c3b6f8f334163081de473192d05)))
(br 159
(k 7 10 0x13e478c8977d571981aebd5875bc748bfd5ab505b027e598ad47d9df2fd2aa221a60ccdd5aa8ab5515a0ccda284d9811424ac2ad682447042b08c79a87e0ff4dfe23d5c14a912d5fa19c788f4f2e76f606a0fde53382ffd685987fc4c060ed3f281fbeae807e8755cd52c2406f97d09148e86a0f64fd19c0a3b39d61d40826d30f173b89)
(br 99
(k 7 12 0x5047354b0d5e63c09fa768634a9c028bf67a0389fa3c83fd9c86761f9bb055abe294e8f6603a6c2b09fb768e09fb77a6762ecec566b0e0380e261121243950d4760fb79016ae039fec794d8f3e627d98f01db5d90588e2a8b838551115db27608f1ffbdeac44766af25a449a616ab87fc3cb085aae4fd8701a85e1ff7b5216ca811794244487fced1c67175701e8e173d2b23)
(k 7 10 0x6a12cd4744a06a1ff56a94972e08e1ffe5258c84843a381d845d838cc07ec397f37a2063d76851480535871d06421c7715f4187141e4e178103a7283f49cd504ec35027ec09785e737282b2f12a59ab38a7ad314c9130769f942b9a94efa9612348d41e43be81e03be86af3b2468ac139ab341eae4fd3b23)))))))
(br 107
(br 117
(k 6 10 0x3ad5838531320430c7f246423b8862617c3a7ab8da026d53eea6602484ab174253c646c25e4cbc6b8ee0fda18e98e05a1d58256f90a9c187725094c14fab1d4741dc7fe4a1d213573)
(br 73
(k 7 11 0x443688a3ec6d9705a56ea14a673e670e69e7536a191e06dc5ab11c111eda326c89c2c683ccd82c7f20249e943a9686d3a96de93e538d11250337a8d19823c6445b4b427d86d1915de8bd0c2509466ea6d5305)
(k 7 11 0x826a751d4129a80a02b4ba84b8f5656105b4ea36158564a11e82866c8333f0a0448c96340641f60ec7c68cc378954cac142b0e62b232507fe7308fbab118dc7094ef0ac873f438d4f2f19404c7f26a538d0ca1f9283283e42f7e0c1e49460952ee4a3ff1fc827e35fc9474d5cc2908283c31fc85e32939a87527091b21)))
(br 142
(br 108
(k 7 10 0x27843b4efe3c183ed6e3d980a2514f2e19efaa8250290866aa6af60289e213501be52fccda6a279b44f9ee3cb9781e93f67cc702a7fc017bdfc9ec23680af615e5f1ccd564c2f1c28b060d41fa58977cbe4c1ef987a8e3b817bd85328943f204c7b0a253291b380ffd6f2641c0ef8f21d08fe627bb352189)
(br 113
(k 7 13 0x12e1b195a53c32a981357a5c718eaa31d5694050fd564decdf12cd4df138fa5f061e9959c3e83e4337947d4b07ccb8e5c902605cd23e52c728bb939b0600a9664c1e6bbe4131f60cbfeae1a77c1341e68c84805df20834abefc18852b359389)
(k 6 10 0x509f7f3f10bb906874fe3d2a2404d2842ee4f042a6da024de217727ab8557f3794a4237b6998d82308c5e242302eef7a4a033e629c5e248cf44f558a57b1a413578917052b)))
(br 79
(br 98
(br 77
(br 173
(k 5 8 0x47e63a7ce7c47b482bb8df33598ad69e9750cc278e6c98a2387f45cdf1272eba3fd6d)
(k 7 11 0x3a8c75fd9d4f41eba95c9fa0f412d18f64fdc375064153fe3b84a96bdab85a0a03fa36bfee7cce2ac7e814ff96de92ec312eafb4dda8fd5a15f20f8a7a2e1b77c3cf485b021d40a5a3de37b6119cb5e3137563b56f48ad8115b8a9b2b4a7a6941b31c1337665aab4ad55e28e9ab0495aafb9bdf33))
(k 7 11 0x1022e025a436c08245fe6c237d842e3084e679304ec26a7bc21864c3a8bae88f43006532610e4cbcab006b79f21c08bc6819210030fec08b86d244a64c4f811b5758414fc0d5271a9e0cc75279b2109b1fcaea045c27179132610e5f947a7c08818f198292a9169deb0c28ab350724ba39e6364c037ff4cf9fc082d2f5d1725))
(br 94
(k 6 10 0xd30f3b070fc968300c0ce29744d060c87eba354b0901a4ff149df46a11e5c6a09f14de1f02761a55c08cda4e960f190868527979361)
(k 7 12 0x3c43bea780a1334bb81ff49f48411e7e0f934bb9d209211b19154faf307f43df650e9f17c711f20d8ffdd4cc46a797e2ab4ba8386d610c26a05e106a36c7042660d4ec0ac2eb0a3392b78599daa8aa03c4bb14b554ec5c1cab2a8fa02b25fcc147b4802bfc382907cba9fc98962aef83f7d0d5545567ea3f455014b419be815d7dc1f8287eaa7d8f3b617b)))
(br 156
(br 58
(br 94
(k 6 8 0x352984a5e24cbdcc354988803ff0a8a6a13fa8a7654807ca59a84b099a0a4ef141d8ce98872a4acd9073b0f17)
(br 99
(k 7 10 0x5c7e2d41e2e0b91ec15fc96e7ec20a0af049405ed59c30a3db807fa3ecea172d0fe750791107fdadb828663b088331130db8116383fc111fc8d911c12d27e83cb08ce6cf55423eac1c3502e8fd18736878f3b617d)
(k 7 9 0xace7260c8882212298617da50d27a056f154d3a514ac27911090fe14e15a41c1b5bda4ac95d4cd2445e2504a99bc4724c7fe6684824c7ff1a464a238e1780a19da7a404b0bed28912443c49d4b4e4b1d4c02b4edc1da3b4c5c5d0f74c25932f114f)))
(br 44
(k 7 11 0xee2403e4c1f763864ac89610375218624647fe09f34a8969091e42468fcc64230ef1c9f204e4323b213d14ea27cb646c309dc4893d905c64a4443da4421dfcee241c871be47b2910f52049d3063f8f64fd3b17892b0191be5b34a9e7b00cd4c382297abb140b97fe948cec87548077d238389610f)
(br 65
(k 7 10 0xca42439d5bc4f3d8256f2bab03c449dd98cc048a6944187c4958b83f905e0bfe4fd3b890f22424c70a9074b89356107f2b303f921449ab98763a8ec24309dc4817893371c49e6ec9482fab44894e5213511)
(k 7 12 0x7a9e129f5dc170550ccf4b5fceef60faf6766c8880935216d05607fa28e6c1830226be60673623b38e1f91f4071f7cd3c0ce8cca8d07f88fe78f0e0d5cc07f986612398addc1730d4bd80f69056ee15bf84bcc5ac3fc7b7fa94f2cc4688ec8c21eda0a2558466038ac7f60cdedf419bf85633b50509c520719982692b3d75))))
(br 170
(br 58
(br 151
(k 6 11 0x3edc5d0a63984ae0894e355403ec8cf61271ec2ea2347ee61730a787ba95715ce6ee0a07327d91f1a61534f3d8c312fa39b1c1a85caae6078df61937d4f65)
(br 88
(k 5 7 0xbf03804aa88856deea0ab8225c2a98abeb112b435256f6d)
(br 61
(k 7 12 0xe607176f215984e48cc103d3fc8e61901cb6f62453250fc8220901d4eb316c491b685673c71847a2ed3edb8212702bb0fc8c97a2a855f30fcb980e3083f2f31e0a9e02e5a0e1e80ade56118ab619ce08b479056175)
(k 7 12 0xda52e9a9c6148c997607f92649b7ec07f83f41f636c6b98794f24f1d3e08ba817bd469a69365126e655b0be97e391cdb67c6115ba8772b3282e087917468778d730c812bbed121974f045cac1ef0982fac2466f90e627b0e08ee0a31cac6d2f1821ffb2b08e62af0585f43f219c94c23996e2f617d23f5))))
(k 7 11 0x2141cb091a57823b86a468f49439bbb2fa8186ee24661430a35b436b09c88d025dd94af043f2038c2073d1131a46b991256ee4280268d6e577a32a7c48c81cc4b98721caab0872254682eca57824630584758d0229e896587))
(k 7 13 0x48c889184a166ca6187a92cc0ac7fed3191ec2894ca471205c8c7e25027e99bb82e3093f61c1e44584111723557b0f243d2a25849b44b988765114f022c21fd81483fcdac299ec8c22a99e0de8c3330a91febdd86678204555de348d399860e2b3d75)))))))
(br 141
(br 95
(br 89
(k 7 12 0x1e04e5a366e03f8c01c6c3e2c39e38b42e7c10a361fd609ce42d0fec72bbd3285f409379b24442849c7224e6a62044246a1577c11091a932bb2a4ac1b8fe4de1afb98cd8bfc69a962c6f821b95f60cd546f3648878d46c2d106e632160a1be2e16066740d8c85be8df730246cdc028dcacd44ec884a911b0f23)
(br 113
(k 7 11 0x639c88702a7be836832264c3c1cc3b380f33ba8ce128931005936983f2402a79a6ea3a41c481aa5c2872ce1226048097f6d083897f0ee38e62d20cbbdf8702e35df1fedc153c2cd31be09a50076db71b48878b76f89bdf5bdeee8ccc727358b)
(k 7 12 0x18e7e638711305816d47f1be27cbb8bbec388cda89f1a47021b87d272fd8378d08b87fb88268b1bc69195aab1c4e64a3522e46d604d30576a3f0f1711209df13837232567a104a08d69f9c40663494e2460089bfc949f67123671169d08b1eb44db4c44245c0dca50bc7ad0458e0c9b8499aa8c71566adb5a03e442d63867ad2b358b09c8317896f)))
(br 107
(br 144
(k 7 11 0x1261b24c9412a165c360fd9d5b88972ae6ecc9d066d4212d1b551420cfc7363f5611154421c737663e36120c843260ded20e0f828338fcbdd87822748380f1f258266c0541cebd20f848dfb9d846a1dd8264d8cf56627b82637d5b483878622ece38d07fa63563e0f88e391a332a956de155cc84b400e2fb236719ccc5d83d9e8455d6b78e61b212b35)
(br 88
(k 6 11 0xfe668c321238871953f51a79564593cec17ecaf9a305aea86123e13f5c438bece33a27859cca8ba9680653c5f73a46810ea5a66aa0d6ad16de148e69674a0c5209a50ea52092721)
(br 151
(k 7 10 0xaa5a23e44b3505839daaa8e9060d3bf27422cc339b47c82d57a71c6f06a523b1f8b10c1da89c43549b9ace847319dc5542a8ee04ce3e9e146e2167378e22aa08fb56b8d9d081df1ba59d3a55933360bb30ce1dc7331f09)
(k 7 10 0x8ce2ceaa11936ad67a131dbc0466ecc2b089184dd98fa18b31f671086616a885a22fe124c88321886234b29425c4e6421dd0ca52ce84b533aaa28e29341a5807d1f73a7da51375683b3094f19))))
(br 105
(k 7 12 0x1b62c3c0ec3e2dfcc72464c8b06da40f1f3b06d1f87c5b89681e7503c02cfe0e4c4390e19a901db43cee2400a766a5a0451d693b0f8b027da0bc76131c33a58ba873f8934c3b21cfc3e2cac49bacfc931901af19d87b680b931b21)
(br 94
(br 113
(k 7 11 0xd4933b0ec3b57db6802c640593c3c9c18099387c3d26767e1d975260cfbe19c9cee1cd52c3984f2706339a833c3a783d0bc716a3d4f8c42c67877f711164e768a3e94a3b04e17068a3387cd405899060fff69b4c70b8690b3f7d5d09)
(k 7 12 0x26310e52a871148d9c930ec5c67734f0190b01a28d414bf8940c8599f7e4c29528672bad1d87b880f3b17424204ec25d185c24741187b3958762e84a78270ad76199dd3012761ee23e3f8337fc70c57611bf8c8a2730246919714f7d0e64b02c14b8a58c8297139845b64c7304822736d3521))
(br 98
(k 6 10 0x369546d10d3d846110c980fa7b084e86644864c4f10984d415084643a8f9ef3a00d862cb55414099d58e139562d84718d909c85604a1d444ea5cab3509691d29d4f19d3)
(br 96
(br 88
(k 6 9 0xba16e12dded0f610244e84a789ee2fa039f4ea07d3c8c8b6105b167eaa0593afa1333722090f21)
(br 151
(k 5 6 0x2b0f0c25aea1c869610bc70c21f1625e4c1fd32ccaa098ead2c21e0936961977d4f)
(k 7 12 0x710b871e9673e9540542f1c134f0e41e0b8b6119c30cb9be4157bb4ca41c6af1c2c241845f6170f0c2178e02a79364ec9954849d4b083edeb2e8176155091c49e0b9581ec72798e4e0a8142fdac28a7a11f73203014933e98847dc993afa962a849083e87e584d34ab38239700e1f91c48e7fa261f154fa219d4f19)))
(k 6 9 0xfc0369eaa17661553c566a159d438d0842cb8992e16ab8e0fc2c1fc0aa82192899033afa2a84c00a5a7eaa16c29e03f94b2777d54190dc88361bfc65a2b6d352193)))))))
(br 145
(br 113
(br 93
(k 7 12 0x4484aff15f5a655878105762424fc3a8bb12016a4239185bd84958e61a858334b0d4db560068f9369984bee38565dae8122dd314414e2a6c258efa1b5bc0489c4879d86d106ed7409d311)
(br 114
(k 6 10 0xb4239a8588fa6378134a1e07672810f01d395d1bd4a1fbb1a2285d3ca282212ce07822ba2e13c91bd451b574fcf428d14bb4a1ecd484115bcf66a762e8882845a5a1)
(br 142
(k 6 9 0xae331242a24ac04d1a247aa121284570e6afbe3e8327e2b5d891f5ed3c3f10b6839a95146b4219be94a353dc7)
(br 156
(k 6 9 0x62dd91a6052ba900f91dbe8c84208abde90edf53e941479bc66f270d57483019c9a309a5890f)
(br 163
(k 7 13 0x134201febba14503da60cbe8b8da63de942ea36a79f98e2b0fa96911fc86d053e8e41fe1bf12464f3dddc28dac70ed26097501f83ec5f83ed5c7afb4a734f06ddf93211f5ef8c6983c1ae39c89e7e7a052bb123a51696859cdf0daba7e24c4b35058501f84aeb7e24bb7b7d41)
(k 6 8 0x5adaba0a079a77a11dd4da0b0a31c63a5c2a04c70c9fc4be840de8126d05851225d053f076f6078fc76c7897df3))))))
(br 117
(br 107
(br 119
(k 7 10 0x6b560beac313b0335766a201e51ab992ac2b98c2dd80bda80ff3fab0fc24646c352cc6b560d4bc5217efc9b992a01e640708c0ff1fe8ccf8c10a13fdda8cc2982558cc0dd84b2f0bc5c1905f76f2228bc1f61149f62f4ffc281fb0c9f98827dd985c0b8ff41fd989f8b319817771)
(k 7 11 0x37dc4090d8b8b3035f9b20fee7c64fc070361f321d827971b03bda8f8d848cb68a203b8fec1fe3651090f01c66064adfba83f4103f6ee025dc1ded6acc47c59d399877b3105bebf9373c7))
(k 6 10 0x31c3b63d28121028223193b166334e3987c1fd81fa638f121832ea7bb29c658e3980fe4c66440a0dd8b3a719718907e1f8cc883d310247e32e2064fc6e94517b4f))
(br 143
(br 93
(br 167
(k 6 9 0x174773704414e3a124fd1dc4fd468ffcde2c1ded4245a90ebf9091d115a60f7109612119782fb1ea2b3c48120e9a96a1d0ec4fd67d37b)
(k 7 15 0x24ddd40a6387aeb5622cdc0c04c5a243c798071ff87e416d302c5b1c05e3d588b37030bc3c408e8126e0e913d637b50de34476983d9e7f30ff033de9ae98ee1ae39d4dc3519f4c3f371fe8099dd142c02d4e98ae3be39bda816d30f5d42b85e3d588b0b2d52a6e06024dc09e68f62c1782796243cbfa228b52fca0557a61020fc9dc48783057b1e3b160986cbd47753727))
(br 85
(k 7 12 0x77d30780f17305d435049c44f44c9a38bbd313fa13c487b392609174fc6745e3312d4061913c3c4cab338a319a381f821989108321303312ae9e19e3855c9812ba7e08f2a3fd19eed15dc2c09012ef8e4a8ba2646a54abbd5708f66ee9e2137)
(br 105
(k 5 10 0x12e07c582c2104dd4dc0071b1d8b109bc680beb01fd65d3f3d2049410de8cc8b2f05)
(br 81
(k 7 12 0x19e25741d38a2867192af4c130f021270b8d6242c8b183164f970fc420ff24c2e0ca3f99b833c4ae92de8350f05f60d6251e4c27cb89e0e22c9f2e2783c288b2103d3cfcde34c734c445d2f462078ff6144b1206755c2a58964decf420c2d5d7a02e1f960c49eea4479905)
(k 6 11 0x160a0164cf45da880b1baee147325350c8bb352fc39dd9ac99ea581e2249c226a46814dc2439c984e83c6807e9f92917a505371b)))))
(br 119
(br 85
(k 6 8 0x1738828879f9668b4a7b24c1c6ec33120d6ee4c2dcc065b49b239563366e25d85f261d6aecd44df4182fbb3515ace2ed1f675abb37337)
(k 7 15 0x2242c4f8b80c9d65a3ff0b8fe4c4dc5d0228a2ec45747f64a1443c0948376e611930a4e2568e80757d8b88fb05757d83d263fd1fec6b2e15f636079d8d41e1441c9927ee01306328e1746c3cfcde341100cf34eddc983cf4094c414a50f082521c42f7c7338c4c160287fb258cce92c98710b80cceb88122f1b0d5ce141fc812df19079fc68df73053721))
(k 7 10 0x11b1208e2cdc0c9b6ec6e3e06f1a0882ec9441e03d47dc98dccefca508c1fef188dbb1ff81e8f260ba940363fd993f8d029b8c9080a028f85119828a273a104eb32d0ec8a0784a38144243cb5b4170187407c69d91a558316d0f2d091b1f37284310509531052d03c4ab387e829d938d0e72a1cee81b4b3f50819d28d806df7305372175)))))
(br 117
(br 139
(br 107
(k 6 11 0xa2399086d638779f4e83fd6a2e3986c86343b81fbf8718d18065a97ed3aa117952641b437031a3e0374e0f995f83827474d44193bf7323132470333)
(k 7 11 0x821db1c7c0f098e68200c41c73300c41bf73b52741a93a098f120dd2c690817048f83e07a502af2bf0432606e69e10e1ec77b2958ebf06d0f995fb1f8cc4c724c0c4c63c48f20cc251d0e6d7b4106caa34b1c24c73b1f61))
(br 135
(br 119
(k 7 11 0xfc8a515652aa8f87e4135fd8320fb072323c460a97e6953884642f108387e4f4a53682c260195fdca88e9f26915042178d1763fb46918398805c84645439e6b68108d8c8580caec8454bb690705)
(k 7 10 0xc9b806c948d4c1adf8321225376d03c3207ba5b682a0e3247760462f196953a9c481e8360a32da0bfb07fa540b762fcc407f817730519b515035071b0f67c6229c6c16641a83862510f06a0f7e03f36a468296a621a444b9a5b6922bf3dc7f2df07bb192321))
(br 147
(br 107
(k 6 8 0x18e5e06c3d8e638360ff509890873210531c5f8ab1d5cc7a53306c711ae8213908d8783573bf1be295984bc38373c723)
(k 7 11 0xa611b898ec229546c261aec14e6c3f229e1e390819e3a997e348f66b8ec32e6208969a56101811a999966e625c8d871c4c8d07369230af12a533710709eb886e9411b89ce2485048900d6a4219863b891823c7337f1078f6aa65f8c33d0316a5087f4c43515e254a4614d5c53a533c7610b))
(br 169
(k 7 13 0xc83083ec643d7e1049f661126e604e8d8725fc172082c0906a3fd551fa703ef23c83c4d32bf3b05c3e5d9447ac2155ccc2132ed45fc1dc1f24797225043e1e4ef2e410fd381f893b3cc0b07ce48ff4bb0ee9ff3fe4df91fd98b49461547c9fa06419571b398aa3f3e24dcc3b1fa137)
(k 7 11 0x3f0661fa07f857348d2761f904dfc9f06967eeb87e4bf22087c271ec21ccfc621f17e07aff241f23b12647e83fcdf22c49bf1ed2c27a3151f20f224a1375ff86913ec9626371043e375ff83e3707f9781e04f25fc5504b4869a53b618d0f6fe1f8dc1fe31176aa6ba86aca1091f07f260fc487ea1372f0ffb195b8e61fa11703fb3f3f8ec3b49826bb09696195)))))
(br 113
(br 139
(br 157
(k 7 11 0x48df88b2888560a2b4958f2812dd321c1fa50d79b23818f26d2d115516e0df79ff5562ae140df49eda65c00c6c542b691301bb7a306da45fb9a5a0c9804882e6f25a198154fe82a5f9132b35091538b14b16214c5172ffa31a887510f61544cba2ce5a46d1f0f)
(k 7 13 0x265513e842d8d0d95595468aa3061e54358dbf0a74255091530911fda99fd1684aa46348d6371ce4450f65a120f91412af6bd552d0923d30e497294c429b4c5d094aaa228f80f8486e94f72a43887a522d4ce4896d8d0f))
(br 143
(br 157
(br 114
(k 7 12 0x14dfc2fb01217d94c3c1b04ae885533502ff088bec48878d54fbc0f45ca68a04ae82fb34c854b533577ede8534514c535eeedbdd88304879744294c24d4449d844bd53451338c1b0cf8cd3173b34c44b74886e87e47487e5355381)
(br 93
(k 5 8 0x451ed5a76075c6c11b6153c357bab0baa510a6af7ba1b6acb41155cba1ffa109)
(k 7 13 0x931e8e624852dd45ec3d4f0a97fc9127bed17f82a4fd1b43f20badade394a817ab3de33109e07c4b481e3cc3f3262a01f5203d8becffa2ffbb15053158502625a4bf244a7f65c2240fee33fea43c5d0762ff0f12e4c548908eba0fed13dcc3d7b69e3130f56e39af5767b3b45373892308a17a9c486a42018cdbb2b89848a87b574f0b)))
(br 165
(k 7 11 0x17663858da2bbd8457b4f0f035c3c706b8e161793f4c27ae80ff4513ec3dc18f7c3d60be547242ff931da604e544f5d016268a1e0a347451ae39cf688a0db468aa61c93f455878baffcc40b02c7f6058165f945045748b05ea69fb639c86f109271216278396907c4b3d082e44b487231ce53fa1ecc55d9c530bc58fe169cc63ee449c85f082fb23b4c470f1f23)
(br 93
(k 5 8 0x2a279691207b4d3c677b3109e170e2261ccc11c4733350b156ae44b6878357bd323)
(k 7 11 0x1264582f895fc916424480f1ac59085a22dbbd98ca832150e4b4d33134c726994a72623dcab3853356980eef0f8b0641a97c485918210d53c8924cd2354f87951d6720482ac14ff81229827d4d31cc2deb48ebbd1765d1ca7fcd32edeb48bb8995670678e4f108661ab98522f93890b23a1))))
(k 7 9 0x1cda7151f225da51c29b488947b49e8258fbd822e6f26a1884c55411432a08c6845693dbb04c44cbb482c98570d4be843e3d8bb24cbe26843f2a15c1f26915e54142c27ed5c3b8b06b1e9107e7a5ea67184c4fe90a832ff5a63e949504c141ab4847693b3d7b0f)))
(br 105
(br 143
(br 157
(k 6 9 0x1907c5e1e93558da25459b81b8dbaa2c2581e3e76da3a1a835377544836918b5322c0b0a4dc0952c1fa53351b21)
(br 169
(k 7 13 0x22c3c0e85f997e8c4168b5fc88407d48c59cf45307bbc8bc30e71d560bf21e14e2ce40d5b41cde3444cb917a60bd9c538b0f1264b890b035a34bf98daea6f7b0a084ab670bc67bd9502c1885afe417c99566ace3fbe11b41be98107f6a50c5171a721c64c36d59a9b92835375386e5f4201b97094d6acdc3b0f1f)
(k 6 10 0xe40b9303b751f509b8ba31cbcdabd1747fb4605d2987d4c49b429879762cc4690538569d3753d)))
(k 6 8 0x2887ed7e030ced41c9e81a8d988cc154c109441451d32d03e0e05bda6d1b28828031f3337))
(br 153
(br 93
(k 6 12 0xaa3706d23968551b033775224ab07b761eda8e829460136618a134e6b47e65097a1ba6787f93f7cc761c8b31c3bb384d09180c8a84817b58b051ef560375372b)
(br 139
(k 5 8 0x638208a81828d4111e4b4560331ce40305930134a1b06bbee62737)
(k 7 11 0x2cb41ea14e6fc4723ec4291c681cc2b878c8e7a1fec6a0b260a2320a6e4188eefd02e8c73850b8bf8b0f57e19159f052a20a8187b87e4546414ad5b82e05a9df83767f8ff63211eb428ab5d296e65a46aa118a1230b044bfb0125fdf1dd922a60a4e81b0584c178cbb07e40a8f261a88c53a10dda51705372b)))
(br 143
(k 7 11 0xa1e303aad3b4700fd2aed4d5222d5d3da0fd6a6f66121d6ac0f5a9dc0ca85984917ac910548fb239a8e89d46ad476042eeb4ec0bed3c0f75ab00feb850d41e3a120fd230078e9e8fec2b96a740f3d07ea341b83f407e8c80fd0f2301fa8d9503ba6227ac3c374246c766f6a2e0ab2584f586e0fd1fd1804c2da81e7ef62acd47b4aa2c3547d8bec89025ed1c2243f33a2d171d2f)
(k 7 10 0x2a9b8b52a96834de6ac66568c7b14f566a14f7ff6fe8f25ff55810b53b0246cdca76e8b5545c1f87847233505e11c648eec2305c54da5aaa095b4dc05f64707231542adaa3f43707f8ba7ce82203e3451552d144464e9c65a2e6e4088c46ce86d8d2d174f75)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch661 : ClosedState 0 238 (0x1000100c000402000000000000000000000, 0x20f2410482080000000000000000000000) :=
(br 117
(br 119
(br 131
(k 5 7 0x510c482309e893610579013236139036c230e88140f1a65c3b412307)
(br 143
(k 7 12 0x348162615311dd0c34ba828161155f67a2fedaf1e06dc50c0a0f704690290c017365ff2a16621ec0fca83f424434ab3c38c805bd062a2864381a1ff10c7b1d8321a2e1fc9130ec360e0a497873b04c321ba606c364c3c33f5b5c2ee887a63ea390360913751740d037bcec1754b2e0de489b1802da7245d737f674561)
(br 151
(k 7 11 0xd130ca1b26328380d1b0f8df0d95f154ac332184c419fac30a3e504672731ef033b4b0c78612331f50ce4e338fbd8e60931dbdd8b793338367309024ce499ca13398499f25fc09024cfde3396f261e51c2725a467a719)
(k 7 11 0xfd233f8211bb719c0b4bcf812067242cb50b8456907ecb91b88e2c704eec61050241e06b082c5100f90d3ca9585a48c0846eec1b06eed8ea60d878930d1789945a561313900e36398130961c71854e108ec0f631b9975184c1185040f1b990e5e6951e4c753e098dd8f604b8871dfa71943))))
(br 147
(k 7 11 0x138685a9b986f98a64349189e48f2e6c20362a691dc263bb9858160a12ad45e2131531321505612b056621b4ec30cb8db486225c9413a886c25610d699306d3b49b894a6d01f252b491b0898063c61a423620b895a0d39bc6250d61990f051b518593321183b480a0358469b52313cb)
(br 154
(br 143
(br 151
(k 4 5 0x611985861d119dd80fd1d584936795)
(br 157
(k 6 11 0x28c1fa6103e12520f9849724c343e522ff24c130aff17f98b1806f5c981375068942ec619226d21f09c50d396308c22117f98d18d813310b)
(k 7 11 0x187146e544b8a4211b8d14e2ff05ea717f948bb62a8c5fe3603ec2e54c42ee04cf6a6129ca44a988573fc8c6ec18dd948bfc5d9884c619507fbb1306656dfe0a7036a1284b46296104ce30d2127e8d80ffd7f626669882631043d6c91b0cfbe082b8c81aa6e6a70bd1)))
(k 6 12 0x46620642c52fe094c56a0cbf9096a438e6161b7f530361e617503607130083d2c6372662126c63626fec700527e8f8170531a70c226a717662050769cb))
(k 7 11 0x3985bb859e098e38623d8c26382189ee1ea4ac532183553115840b431861c43312b10c4210a98e2756105e63973e4e0c5c4614315f63b83f423d498aa739e684952a20f2b10c421c471119d8cb1ceac207c1fa711441e0f973e0ca466d19064663ff026731902ccb13085c5c919cd090379206f253f6648ec6d2bc50936d19e90ff729))))
(br 141
(br 147
(k 7 12 0x114a624d4c870d21a64c8cd3671086a993a8822c08843f2295aa68ff2709c76a5ed11403adb37111422abec067a8709e1a034248c058c41fe0691b38a242a6e61581a01ff690dc90ac4c1086b98d20a7252e66868a853635193010241a4fd443427005cd510dc915e4090cfc364c0878cc4698b070f031d90f031b)
(br 157
(k 6 10 0x362a34b7959762b450423f172bc4236354a44f8a80cde37c6159bc279fb545d15fc0ba981bf8c846dfd76108424fd064de2103c5ca421378d959884f9975)
(br 167
(k 7 13 0x673e8713c677f45043b19593842376e228114a704211b93093194f2b85afec2b93c2c2785a2a18195fd8c68a01c3239afefd43fa881c693f8ca2a7918fe033b566734f8715da62b9446726288b31b07084871fe9fccc3e7dc42110c632101e7631bffb948e6398cca467218849d5cb3498217f0f0331)
(br 142
(k 6 8 0xdf7353c711462b52dc7743b8a780fc9538531b04dc64c5d1bea68ae6fe3224c376e31e4ce6e238a9c5d38b9bf8576737873675d3101)
(k 7 12 0x36e33e0aba80dcfa1dc407752fc83602b0d938747c8431bf70ff611807c91bf76fc80203046fe0e0d9dffee05c6c2b8747c97e5141527836020861a37ee05e1c368f95d0330a0494803172cdc61c0d132678a069493c7f0c6dce206372a1583e71011748ade5b9d421e07b5c53c190aca6014527d3)))))
(br 143
(br 157
(br 93
(k 7 11 0x2f010a8a40d82c35c6018fcc28a6230ba84529cb10e6a0d83fe3290f3b3ac61e307e31e300faf2c07e8fc0d8a80f8dd4eb1f803e514b0a282280877cc2daf5816b5178ccfdec240d8a70b0684a36c60c37a52173ba28360be331658030f75af)
(br 113
(k 7 9 0x3a514e90f0d439ab9a42f7c09a286213ece55c57bd4e5bcbc048d82bca24e5c7f00f1b68228082f94bcaf1486a2938c2515cd745e8f53c3d1a6f4e41cf787201a3f5165403095c900b49cf18314f0261672ba1a81b13696f0d)
(k 7 10 0x1c8dfa60fe04866f930521885a18188185ea8af0f0c465bc5c0d02d0c409920d5d1a8486a420ff7c17e4839e3810d0867e532602e61dc345380c2f540327a1818c98c8ee06de2b825324358c770a604cb18d184ae832690a96913150545bf5b7a8c98ae1e01ecffa300c0ff7d13b826cd1279ac653126738119a7f9c9476939011b)))
(br 145
(k 7 11 0x478c55c060e202315719607cb1e5c42d49a86266864de570151479315cde05287015751d31d4c12307ec111e5b783160c9926073d1c44d3c061e1eaec7b230989e1efbe082bd75c662de198191ffbb8186218898e27b08b667b67cbba7a38395150e6b0f90251f20664c03e515268ea218c6107ca3b4c1841f28ee6228bcdf7393cd570b)
(br 149
(br 151
(k 7 10 0x1bc0dc3fd3f60ebd6de4e718c2ae22a54c2030c2ae51155dbb13cae394c93b57130aed20e0bd5cb76f930af52061e3988f263d1cc699312a3fb03570b2544e409141f954f06a4e1f6fd3)
(br 169
(k 7 10 0xd2515dc98de40abaec3d0706cbb17d9d4bb47930f1bc60e8ab8ae2bb3e42bbfe4a28f263887b672f29b9a9c2c71081ed4f1f0b72fc9784997e4bd149f4c51145a44ab48a21a19a36d3933228e98572738823fc5fed32e1a51c66b4b18dc98f55d7339)
(br 163
(k 7 12 0x53d30d3ae4c39731bc39b49cbff41cb09a639d118453a4d5c731fbcd0c37a3d27e80ff34d6a2ee5c1fe5e1c908bd396117fc2804abb086dbb93132a21539032a3a60e4fc12035d6c28a1e520c22fbb9333447187ad32d237a89c8a5bd1281a0243fe0deb610f1b1841f8346c12720f585144517bd9da573b56a8ea268884239c87f76a334e4ed3d61eb0b)
(br 139
(k 4 5 0xdb7b48073d0f13252c1d3)
(br 142
(k 7 11 0x39e338a886619b88e7acf61efad02199c86675b89ec570cd1ce57f66ff0ee8e6906466ae15e3c19a39cbffc8f0b54757066ae5f98123eec3ba39cafefd44adb86673ae3894c47952559c5724c65825e6145)
(k 7 11 0x39690e41fd7287898cd391501c89c0da9841cab9993f469a883c0f34c1e53b7ecff25388e5fea0ffd2ce2f30a28bfc6984a9c9fa5202b277609a4c3da608b6ad27382228a2334ae5115bb9303ff1501381b54ab49c80e13c345326030f1b))))))
(br 153
(k 6 10 0x3903475018f98287130f1dc090e27b5fd9bfc39f50e4ffaeae3ffdae1ca4d4eb739fa918ae8116e467feb870b)
(br 113
(k 7 10 0xbb1ecb1821e0b450da09f68782c6d0e6178e72621fe49f0e3a8260a9c89fa054e4a4150343c6c07898cd13c719a262a1662279d47f3af187f3af7827d85a7a2c3ca828c38657726062ce0c86c98ea7498838783d27d8c42c150542951d9b7b82d21152673c10b35c34a387ac7d65307a2517f5fa8a62f5a51c076345313923)
(k 5 8 0x34569846723a895e11c807f6b1abd74c449db839f50f0c4390dcb236f))))))
(br 131
(br 147
(k 6 10 0x22c3c6c3484c6c1c6f349261a48e64054400d83ee6724341423e481c8c11a295e069d88a0d86e4cc80e2c1b218fe0a1d98d8e23b48d36a115fc69474f231361)
(k 7 13 0x6f8c26a1fc054401a18316193bb051236f032071f0bc6c070c95b32a2024983b190712662498c9e8e21f1343054eb6f330f0457b9483b514f0100e52861147dbf4c2f2181c0d87fb8c20f498c230a08c23083d2746363080e1e932927e8011b0f85c5d49b08bfc0130918a8131f24c5d131271ef2c29e02a36c2930305))
(br 139
(k 7 12 0x198780f1b032981e41f32a0601b78078dcc80f1b03434f0140d0181308cc5141a61f24521b8e720bd3925930541c1c92a9495095ef219cf1894366406a2d4a66061ec21a65c36730df32a2184357379288280e13d0ceb211b014caf58d999324c939329ea21e318ec9951d30120f21054cc21188cdcc1b2988e666691cc58434b4f34fe08c62996947513901)
(br 119
(br 149
(br 116
(k 4 6 0x1ec1158d7497931b16eba9373)
(br 170
(k 7 12 0x3901662ce0c54451392303c28919c8335448c627206836c61f9332478c2720ed843c4c036c776ba08a770fb10e1783fd5d8c3c1cc51a82deec732e12bae61751417c2939ea12e4fb2f37a2adc6c20434e4dfb773205c419b92721a0c65e4fb18d74136f456193)
(k 7 11 0x3cba184c4e41b0e58514289cd9dec2055e540f437103561eb4c8090f51144136139075a7f24fb2f1b04c05979882672c28a01e5c07cca4d5ca549b0b88a2615b9661b52b880623289c97f58c0480e1e3d82f1fd98e98f8979301c2f570f08c6a72c20a47b34f348cbc148fed1c238c61ffabe9c3a881e931b3b)))
(br 145
(k 7 14 0x2883083e54e321607a0f9190f09c459eb0dd8018587e1b0f47f8191b0f586f45d035bf26e606414538c822ef41f22677030b0f4a21e18eae7973bb453103c15f7dcc73b30b713d81a610361e23b0cc8e203878990d39b0dd83ff06d8c61470339)
(br 151
(k 7 11 0x81097b0a2c60352e3726de24eec67e82895bb7a98893bb711bc03ec627a1e079bb1fd83ec5f91cc1a00d8cbe542c0a8a2547f68d1a4697fc8bf40d01a644c349785e4fd27fc27fd165419cff2d27a8dbb03fd34a28d46f0dc73961)
(k 7 11 0x1b02c36069325f9a4701bae1c47fa06c36661634bd639e87f22ef40c4686cc8281a0714c4c298fec210a63fbefbd1161ffed37a1a2fd09cc803e5a724df2e835cf1c2f1fe5ea0bd1d9a623f81fe255cd3fe668d23147bd45bb2361))))
(k 7 10 0x15c03b695eec6f1cca40fec93bb0b279f2ec0a1d813a3cc80c1f21f1e15ca45d02b78549e87818ae01404e10f6f11616198781f18f72b9480fe8c805bc0042c1fe068a6209c4f9380c2c030f451146fc98c5f70f29bb71021e306c7ff3206c3c0b8b0321c730bc739)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch699 : ClosedState 0 238 (0x1000100c000400080000000000000000000, 0x20f2410482082000000000000000000000) :=
(br 137
(br 113
(br 168
(k 7 12 0x430bfd339f0fa9e34d4c38bbbd1790efa8a2f4046ff99a1cbd0793d235e9793e877d457f12c273f27c5fe04d0ed4235a80ade1a5f4f31182846033fea004055fe80f9239f31d0c763c3b41849866bfd9f2fc8858f17fa678a09c0f49e3e5bfe0521a1cfc04c55a91968b5bb168932d233156a0071553761d864b50c779aafecfd1fc0233f5f59c1962aa50c6a87f14933f2d877b)
(br 98
(k 7 13 0x1ef14c7caf20d8ec72b78778a1a007cbc9a875f763e50d4ec27b78950fce28687fc1de298c349ff227a3e286e4898c96311dee19e518b02353b0701887133698a009b737645d1b494642f748f6ce7283fc53b07fac64e257993)
(br 119
(k 7 11 0x339601038190322c1c04e5f969073b04ec63eefa2c3d02cb87a0e194b03abecb93c9bc87d43438bd853ea280afe438ce051be1fd63c1e83f287960691fe348d8638b22c6c1bc9c365c1f2077513)
(k 7 12 0x20c640e0c804168b22ccc00e6832038ee2ccc3b0ec1c31bdcfa0f918c3b35074b0351fe885c94b979379279f06d6aa906c320d25ada0f94b22c67060d296c60d01a0ff876960f9970d81386e15d6d40ffda31e03e5d6a44c0eda45fe5786dca0d5a41e778a458966b520ede06457834647fe12098780f40a96f2152cffe523d2c4d8ca9258365ca9078b03))))
(br 98
(br 158
(k 6 10 0xc5df071ecba62a2a398a091b04faa2d56e8f02760ec11e1f38a1ff10c1fc393e46f3bc91307fe0609846c12380e9868b72193)
(k 7 12 0x15e4c3506a0276930689812630121ff196c71a262bec5763a70f7c507fcd40fff2d8c1c09813e2e4a9fdd8c6c00c09ca6a760aec63fd00ff8fe4d4130014fd8ffd5d8cbe4de4c531835973b0f21ff04e9731bc800c69e58d3f65f261bc4c327344d26038d0dd90c79272d38012f931d4a71d53c217f0104d4f971a0138fc3ef14d4748084f96c6318d80fb97141ff353b0769))
(br 93
(br 168
(k 7 11 0x120f5784b290961208753770fca08e7c54a1c3938f2028393f0e9e3a0288cdeb515fc2279089e7c2757a281df857fa01fbc8e7c815a88b07cb1f14273f431d8f01d1feb18148ec081ff25b19f896078971e3329024098f19acf940143916c7432f4d32fc9193e2968c50910e4e762a4ee1206a760fd23114c5af430128e3587e57b)
(br 148
(k 6 10 0x1e7942507fd2d8c62a5accd20f3b032f70f2922c1e060e85f98f3a8afc52d6f04c7a2bc143d1d8f658263d754f)
(k 7 11 0x52fc80297e4763c0f75076f21300c172c130763c431b427799fcb09cd34f01bacb8a7793793c0f031b005018ec054b638b0060a1e239bc063611c26de08eeb52072e6627a5c0d0901dcfb6938784f0909e120f4b4713c4c3b0ec3c292784e9805c510c7feb30319)))
(br 88
(k 7 10 0x32d2c09a7a38bbc509ce49ec6d20f1e4de0300efa3489a78c803e43e94f28b05f9d9390348f9599521e066f3309c7d4b1f40a2149e1e5c63b30d5c949cb806c61dc4f877d05a4e46961e4bc5807fc9e042e22ea843dba787927397d0957)
(k 7 11 0xc8324f3e0ffc6a0f570120f570320c93cf81eae968e2b8984b570962bf2d7c09165715d2fcac645a5c321a0604a576315e1e5207ff1a1918c4c0a9e31a2c1e06960c60fd9f1481e9e761526a3ff06b531662a1f6190f063134f69e507)))))
(br 117
(br 119
(br 151
(k 7 10 0xd944576101e360d8d27a57619923418a1938866498cbc6c4690e0417e83b925ee60e8f8cef51ff8d86ec611881c185141f60f9863c430bd84c55c3b34a88087e015467efe069cc2609a3b48c2ce0fc9c1fa8b983fa32dcbc6c28a58fcfe69619319)
(br 145
(k 6 9 0x730fd8625703c1c4751990e41b539e582e219e5fa2f31bb07f61eba4ec51308673d7107d83d0728ba82a7355ccd3d1fd8f34e6202024c451710c4fc27a719)
(br 139
(k 6 7 0x1cc732300204cab9b383f90c631cc8d87908e6513c84653c6838b82a13012f2fe1e42402bca5a3802131b61)
(br 149
(k 7 12 0x11c328f718532c3f2a0496e46e5b1979de8f204326042615c5843bc3da35ff97828c1f79a791e8fec730255c7ad2c26223d84140624eaf9a0571309264bf34038a9e97f442a05c428cbf2e60f8e65fde1c4725f905e484851b986c1cc6944625f9a0c4bcc27ac6d2009c90268cbdcc3f4e0747c51813b23)
(k 7 10 0x460e0b946a73d05c7fa3957902e468e612c2f20a046ff76014642c1e80fb61310299619296ec8c1e74bb344df9210bc38e8b3da8148d0796947085fc9c6498cbc0793908d879bb65b98962d774999d81712339)))))
(br 147
(k 7 12 0x8f2c93011a43fa5cc88423176d26202cb270138480fea5b1cc9a43c062464e1e42198667e779464e420219e58d823bb0145e3308d790bd5c8c740f55cc59c050c52cee2352c7f277909c630957210108f2dcc10a96ae4331c2b9180c0e28d12118902471a18e860025fb9f21c099f169415cbf602689087e661098817ed8c8400e2c0918c7bb432771)
(br 154
(br 131
(k 6 10 0x29cc4660147c49b0988cdbfe26404d1bfa9cc43d04dfccc6ca7190236d69046c74e0e668518692e6427937f51)
(br 149
(br 49
(k 6 8 0x13827219f4383e06d5ca36e0fb0619d230ccc33e255442755c9cbac30efe0d32e34ab9847fa638854f761de423633b98734b617f31)
(k 7 12 0xe6399ffa7fb1cca296538384b211f01b9903a58733dc708cce0ae17dc3a581236c2d20d8e261930130267737fc50423fcb8094b039fb08753f3081a42670ff6c50fc3425cc12c36350e398af4e123fca0517f7507f3f611c415f8d7f6617f219f2fd8213097ed0e311eeaff3dc7fbe97527e866618504bef630e809817107ae21fe85e257f6124c36a52dc62e94b212327))
(k 5 8 0xd218da46cc4ae0e696c211f780ed2294a395312948c0a4232638d2c76175)))
(br 168
(br 149
(br 63
(k 7 12 0x2ec7f231dec20934fd908ff6dc305bf2a3211064b61451264b21b77f04b04e29267ec2f60fe4362071424613984a85c54b01e6603ed0cfdc67c518748c867780fb5498aa94571bf9767f7b618710c63314760fe58c6c7f51d50f463e6a1b8819a7a96e286ce5186687b5ff4b35232131)
(k 6 9 0x7084438787b4b093f6127c3a10213eb1e0498b981fbd8431e30aec4262123e07ce75212d843e7304b57d8747e5f34308c39a964983e778a1e13e324211e7d0e317f5129))
(k 5 9 0x1fc8c65861c6393812f14ed4e33aa038e2e483e47612c76143))
(br 175
(br 63
(k 7 12 0x119098464617510a0cc08fec0f8cda83152c6424630fd503b711c4c53b7b19614320466189d50c2f51843311bd502fb3f1983f0640e0fb07e7662864fb01b1fc97ee05c40cb7e46fcd18514b05fb1fcb88120fe4df91b75232124ce60f4279a960ffc06734bf226512503296130664ce6f2c20201d6a621ead4bc010047fe4661cb)
(k 6 10 0x25b882425b8839e282da6321265833aa710333ac32f9a10807cb0a18617f032964202065b40f96a21440f9628808e93b0687f2630b247e214b190f))
(k 5 6 0x10c02339a369523152f346424007a4da0e0052c4318407a449bf801e33bc5190f))))))
(br 139
(br 113
(k 6 10 0x3483c9380f44278d8509c3486ca808520311444947310ef6258a32a1b260a11d0f2e0540c6c0acca2c439490e1b039533055b49912c9c2d4f510f)
(k 7 13 0x513f1e82d3105062c102ca83139dd254bf6019e83d310e6972a7f1a00c0b2639002bf8d8187998018288e0a9e8ba1ac6d39cb981a729a61a1249d3888270f044145e4e49e4c6c0408e5899510109e460d9085a12c1f9477b9480d0c0300d1c4b6d330f02e33108a8210111c333dcb110841e0600c1f20f484c4cd23a1e353c147c511a8211b13c44e42d099455101d36f))
(br 131
(br 113
(k 7 9 0x3e18c73e511250d1e122c286a36889288d68c28289d8a8f21feda2da224b772617834963c8cc0d5fc8965e04436164ca301a7e120540c27a380307c9e8f80e15019fb185e04b8c46e60d115d05)
(k 7 10 0x3941c07b181f26360d64c0a31e54e5ccd303fd3193063275e22836ba0e25c0fff2bc9a8881e2f1982908e9801f2bf9279f0f431449e11065ee15278780e4f14fca226a1e81ff2d0b90d74147c016d54402a886802a89c8474c070640e18d0c9e7c7f1501c0551390fd5))
(br 135
(br 113
(k 7 11 0x6915cd42b80a884f851b4862d25114861448a9ff2301bb04c0fa789331152d03e9e1392c4a1f1ea287a69931902a628702a626611454f40c2c271de5fa20b49e3413a58bb276327c061baa00d5c139148c4ccfa1a58f92a1fcda2a4643250951531552ae1687f616b483e769e463144b40a56a55e1c1304c990c83ed2c7b9504e9fb08a4f8a4c88ca9134b579f010f)
(br 101
(k 6 8 0x3e975ec909043af4b1b066164181f5715d452c03ed2c6c3d8c1901b4c198d80622720afd33170647c198a95e72031b0f0d)
(k 7 12 0x880403f24e31451ca780f57e84e1b46c281687e57616393d0e43a8d5d8281ac68729e01544051b0f9903c7193194328dc224dc61486044cc39272a4e6e2460501210ae57d287819bb430cc424305747c9047098122a5918228ed5ea42319d301001eae5f923c55a968330c68a40bdda8782f206f6d4b6bc2d0745c779691a78d3779696aa91d21051f)))
(br 119
(br 145
(k 7 12 0xa0451ef405730f78c02ab9681b31097260d097263512c36149c03078470def1cf8cfce40fce6347ae208a1e4e1708816391b6f37c1697e5762f61402160082d01130f270028a26734b40b0643c4c053d0d004852edd85a0a0d55cd100a885b9b084983f24e8a5d9740b5dab87a0880a2988cd2301113a7e65c4c93572d09c6225cc40f138d392f)
(br 149
(k 7 13 0x14168285b472a0b6ec0358cb414ba0ae05632d38d1811e5fb9f09710a707e87927ed7fe07efa8c63a125b0246214e54fc968463a5e072360d8fb18367606d748d396988b782d2fe8ced21eb8444189e91f3e2d0b6ee4c17f58c0ed63872d510c55da42c190ec16919770ed2a2114bc1765f947e6c393ab878733c9683ff515c74de17425be792d8f0561)
(k 6 10 0x22468d91e102f53183f4d31d232d0730a1f0e4f40c8882b78bb8500fb451f811b1ca8f8584505b031b0a1e06914fe1e9687e0c8f474232d8f056187)))
(k 7 12 0x2b9a9441911e2de11149c04442b9484a2d1cd1444088c8ae228880c9dd8220b9be0d11e101a2206908f91e36969f8a211574cff1e6f7a223260228e026a0a368640ca2cf4a211cb4324f3e638e602ae10e8a2dc5004c5bc0f51caf16061601db4330191f008cc31a289a590f164f3e478194b02d194ca597e7140fca3ea4330340e46a5b698b788b33030f)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch737 : ClosedState 0 238 (0x1000100c000400000000000000000000000, 0x20f2410482082080000000000000000000) :=
(br 73
(br 157
(br 105
(k 7 10 0xf3b1d20d4f432d5aa5e81efec20c861451878dfd3c01a64db7a18bf8690c86a796b28612d7503ac62dd8cbc02d4c1a5fa67aadc2343f2c63a30abc69daf59ea179b43f23a761e018ea1fda354cf571b0ae8af0f3095ee553352b)
(br 119
(br 93
(k 6 9 0x2b4b0903a96c66a01fa5aba38e143a11a1e2fd32cb3f535c741fac62cd64b30f2ed78d8d32d10e8d1d0fd8790983e591a0911a96071b01d643cec597181b037521)
(k 7 12 0x2fd0f650d1a809868d8e766b200e76017e7c26ab204c250e12de4d585ec8f599960d2c792260b7304434430b594110b59434430b59597bac210c25f5744e835bf605b7a8b0bf453135d59832a98986fa8328696886626086dd78c2b0030d19652f5be18e2c1a2fd59b721))
(br 98
(k 7 10 0xd8c27604cec368a1786d8c648980c3289b486434191e407cae641f23193bd307ca7e5069a98a2919626c618cdf87d83809dd17e483f4e07f14524b87d8dcf943772424c6363a8b261d10069f92d31465e68a8b26165b4898ffb430d5d)
(br 140
(k 6 10 0x422b3a098f443de9dd5cac790581060f957770bb3023d8d9feae1716b205817660ac2e2c2b3082b2130b28aae8594e82a565e058a4591482d5fe4200d65f799264af903eeffc5151b0f)
(br 70
(k 7 11 0x5619058481fb34c665c07ed662c25b4c65443dabfc0deae48378a3d9dc10cecca58780d21196ba591cc64a70b0901b4b0ae9d662c18a5676260680e8f8de2e48af2f10a587fb839ac858167353b4c64cb8b32d446483754578f9d8afd318d5e965e5b9087cf85a2b0b72f04c84adf42f099aa13c90852c3c30b28ac13cb5d15)
(br 154
(br 49
(k 6 9 0xad960d72c07d8249d1a4b51f614d4eae4fd2b0fc8ca4c80fd070f004a2ebadcac6335c272df46c354c4b43996ce807d988d20bfcc51f6027b426a7d72b0b)
(k 7 10 0x5643f56a01cd41fa0fb1d6343507cbfe3984d2c24158ca761e039a85a6583ec2d65b7e51a4e87c27d48ccb0ad96ba01f2c0a6960fdbd2b350967603abd0fc959787c285a354b594ed5384cac2ccb056bac23a8ea3a05a0fd5a8c9587635176141d578de58f84e8ac07cb7d1bd5c5))
(k 6 11 0x1f68a313d9585634c382b87097477a250963e0d52cbc743f201f6852b310ac122c8ae1deea439ac8f656ee07c1f23c2f341e3dc5ac85a7b2b23)))))))
(br 117
(br 119
(br 151
(k 5 8 0x12350742b0f01e26c27612ace3a191f00fd6307fdca87e427ec790c74690ffc1e3bb72f)
(k 7 12 0x1096a261a44c1c190772e260b1ec7de56415c2c199706675c59446839e40e36a10ca8c858d38d079d14e38bf85d17fa28e20bbc67b090b9567084b3719d2b3102a1209ac8c63b1b0276e0933ae8f203c6c5406b08990ba92a4504b0fe4ac241f848188bec2d9d1409755d0edec0b4e992a715856992fe83f49912c67cc02ddcac2b19097143))
(br 154
(k 7 13 0x71084c33a4ee591a19d6e4fd02e7dfc1fc8466740763a9c277546dff2c1aa4a7f07ffb8d507f97fe4eb087e40dfb96a2ea95843f209a9c2f449712c694ee503346e50b0d813c95394ca9598819612f43ab703346350e3d1066568d759cae1c2e8d23f9616ec64ab3ae95807e7d4364e292175)
(br 70
(k 7 11 0x238c864d495b1cd3190871d2b34c665f348712da632a24388c3c118c866191ff839d489873a91906ce61888c673424046dfd194b0bfe070764633d21d4ac1bc91ece2778a1fee1c47143190176eb26a84c1307cb9f)
(k 7 11 0xa93b81f6549dc24ac7763a181d5e9fcf7520763eb2ef0e1aa76324b82c3c8d47fe218330f9a0f1f592308c0fac8ad3203ec8c9d2df55fc811a7140e959abdc38c7d516a3f907959883111e585ec202d8c65e4996c63643887699715f201fb8a6f9093bd50c41f3d4d4130d75219f27))))
(br 137
(br 139
(k 7 11 0x609fa14c16c868a70bb2e0e22d20e6221a08a5c3500d7616f411b647fe610d30d1288a980f446cb34d2227a26088111b531e4561e84c1d762c09ae8049484574425fb01316bfec1ffb38e5291cf06bd765c2e848bac618c6c749f0880c8494292783f627e5866070f3b1f)
(br 151
(br 93
(k 6 9 0x1dc7fa67758769e0ae9f9232d00d142f00fd0935064edec3181832d733a784316c082fd7218b58c10d2c9ca7e535571d)
(k 7 11 0x338a667b704f63b72e85717f4edec022fe276e0fe236ebb1a7e09f1e6a27db80dbd1d0269e13edc3b1a3ad9f62d13edc4f1dbd2f0b56e16adc8d76144b95c0fbb71681a7f16aeb28a757018192722d5c810643444ec3c8cc9c06068880fa92a4d32e0b16efe338b572f02c1d0d1bd5))
(br 169
(br 98
(k 6 9 0x1cdb40e3981c873f90130d3b034d5ec3cb1ab4363b19436dc0ec1a323e3bc58361af28ec3b328689fa839f2835742be794bc0380dcb13d53b18d160d1b45)
(k 7 13 0x115525e03a3e1205e6b986a0747c25ec3342c640e8647e3c07e481d9cc363a03cbf2bd4fc87e5ea3e5a038f58207cec423215c7d1e69de96cf93807958c83e5a54b7c1d0b424262e85e6a2c2d3d87ab8074247f34070f45cf949960277b1e178e8798db78505607b7650641db5c35670fc8e8ce3b7b1f4f))
(k 7 11 0x175b4ee13e7a4200cdfed71de7c7c4fb689f1f772d00d0a459289e252f1df5447a7c9c0f1099276523e1f91d0220d134587c1915ddc3d3b87e4578f0b23f05141d00c9f6d459282fed744d3f2c03e43ff130f80d3b2909e5e350b7b))))
(br 122
(br 145
(k 7 12 0x76260757f8331b17e4902108cb2f962aea58d51fd82d578fb54421f90179d89abfc108fa54138d8bf84bb922e885ca0ce68616310c6a594cf875389087165c697a78cb57ae88bcb2f032312b1b41f94381f1d232d09e520fec8f2cedbc1482cf43ba380f9a9870660d310eb2a3e0b1b03)
(br 169
(k 6 9 0xac2b1f6a9982d21c5fa07e44e74ea28d2d0675c2825dec28945fa56c218f542b148c60c8693851b1b893f32a27ae90b283b650eca204cec1f2c7594dea1ee581f3b1d17e8f52d812b6f)
(br 139
(k 5 7 0xbf53f2e1408f87659d793c42ca0d9ec152161)
(k 7 13 0x12a5d2b255d6cbd507a16098182fd0f70a260bf4267a56c21ff546fcb331abc6711bdaa71076dad53b81bd57f07f036300c34853f21f90856e710b31b71e11fc29214fcca8611b614362fd0321a2a52db44d66ba15815d51b05a2b28662347a56de428aff1798f543d2b2353d845d096c607e4ec0d5d6f0639d0063a1a3671d56587))))
(br 132
(k 6 11 0x579a110ac2b75064ea0c41f2c8721c64ac8dbc0df0f525621d44b4113786f3b2ec3902452e918cb285a0fe408d0fc8f93ab844de3a560a67c2223cf4232f6fcb43)
(br 145
(k 6 9 0x330fd8425d13d14646ccf9bc6d610421d654f2d22ce30eb790a9e1ef165a9451f245a984320f94b064b50cf2887611aa8a320f983572b0d50fd9bb8af166102d3fd14f03)
(k 7 10 0x16822bf819eb08cc3ddeb54ae16a146f250de5faa2606914c761379e958398ab08c2fe1087f15451fd74641858c354fc81fb1a8365430deae8a96b282d610cce6538cb281f14c1baa6601f29635451ed158361354199ff41f07ca597a17eac1b7959184531b093c7b0cf540fb548c233d6f12baa6388cf584ac34b98693f538c84f692d6587)))))))
(br 139
(br 61
(br 93
(br 82
(k 6 10 0xec36564126c8bf4eca93cc3ef4c048681207e50444fe301fa09273b0ff95a0a86b984f3984827073b4b)
(k 7 12 0x6f695904f5e10d972496002abe7249fdaf4b030f08f39e2a584b0f2929403e50db182fd6390caf10b7ecc71644c1fa164761c43098189ec70b222871a1aba01ee36304459270d2104c066900de427f19964efa1ef5f8a05667240ae295392061e3612318974b0d0a21ff09e03026c944374c0d0b20e27e48094f4b810f00d4b61658a2c9291640783724e34b614f7d3b))
(br 89
(k 7 10 0x7e40d590010f095103417fca21a72932749d43049b4a61ec213c140d0190609013909f52318d5e565cc0c76459c70c957ca980c4c3463965a61a1205ffe32500ff89a982434d444759c602007ad033a1e12a0e4c27878290f0521f4f98119a221ca88299309c9e1394cc80c3d0c649d3262209130d1b)
(k 7 11 0x2b39429dcc040dfb959483612e020fb734f5d12e0455e1208a2a3a1cd42502200f648d69099c868d9be4192c3409ac84683e5a4e5264e6aa6c22c8370630830b943516b24e6a2892602964ec44068280d4bb4a2d646edc49917061680c592b0d1b0692b0d115d6f)))
(br 43
(br 93
(br 82
(k 6 11 0x11730f41993ac87a3b8b5641fe3684a00fd4b273b59e103f446f278287e410878e61683ac9bc399856444590e6f2129e466981407ede55203b482246055987)
(k 7 10 0x4e2cd7813c08790807fac8840f4bf62d59af5d192033e8e61e41f206b23609e4efa5916459270d0d30ff93c09089e204a484c71e4260f946acae84837828685a01810cdc20a828291b810f0660e0b58e348993b184769ec81161130d0260f934e34660781593b))
(br 89
(k 7 14 0x221f5441be041584341ef083ec98bf46c03168d23083f0405049443902878d851c909c3dff22fd598738e1a329f59cc41ebe893c90ac121a36014ca622b111f43508acb9834868281a2784beb0898c206888e61a872c7098688e0809511bc12536101272e6318246a2c86889184e3edb8b79340f183925039692700fd277fc8bf419879460411130d1b01)
(k 6 10 0x16574029d808849a82d44d647246764a0346c2cb39aa9b082c939a8a24980a593b11051690101fa0a08ac8ddb86ec183f2b0d1b0052b0d115d6f)))
(br 67
(k 7 10 0x2b0fc14b9b3ae90e251a80e4944d021a36128158731c9981293b094d5ed846903f4620346e0c438026f96135001311100326a36e1443f311b0344575bc730b20630899c901878520359091b0b210c7fe3a15a5d9c24cb0e652b35eba72b041d87351f)
(br 88
(k 6 9 0x11869c929741f83f2b0d5d03f01718221b276ede03f459af0152513879d8f857d98df413b184ee30ce743f021e32894af90036f922dc14fa25e39321)
(k 7 11 0x1cc272503e4a762cdb87308908480440486dc10b089e0c0264eb23e7609c2242125fb05d2109023ca6a1f526423781a22ba5fbc100688aeb782fdae8b20982fea7acb4d9cec7e1c0124ac203db40387845647cec6f07459671f5d002a2026758404f864cba221f2129)))))
(br 145
(br 61
(br 81
(br 119
(k 7 11 0x31ef0474b93451144b47038620ec6c99262d1c84bc91da293a89262e8160177c9272ea24e9743c079dc58d83139062a2ba07fdd604cbbc89305ef8317d0902cd55dcc0d062bb7605f62b07d80179cb59176627222499f49fb192fa27417db7e5c2c1e8a12f9c9df934b04bc94bc980e027252e96faf20fe411c933815f79b923f4b975d71)
(br 131
(k 6 8 0x6c0f7108c71299f1cce4de116c693bd0321f6034ff27e4981a4a008658eba00bcb9812b884bd726d33111)
(k 7 13 0x19bb0e4bb0f1c4648413cf926d3570109c18b880931c9dc67c450e8a20918e624ee2ae02fa07c17d87ef4027e03f7a75809ff7826720f8111feb45234397304557e51f1d590243604b88e2452702d1a8718c24075641611405f47c0973e53bc8a1f4043f97127570633224d5f1c5d19113adde468eb79260f04757010b032b)))
(br 89
(br 83
(k 7 11 0x9523cbb4ea3dbf62ec1f61e9cd3ecff22764c0f23066c29d0b9f016121b29cda6a12c964cba27fc66951747e5fa0ae547215d2d74f41cb1a4cba7e620249c52018641f0902c6cac390116d1fbb65016e69e1f9)
(br 59
(k 6 8 0x68d82911abc7d6418ca423ae0a21a373e5a308c24ec6eb8c20b08b8d0d1b9f391b4e61101e76351f0441e361f9)
(br 51
(k 6 8 0x36de4f06b264e1766aae418240c36968ac0786b0b787a9e6231dcc6d04b083fca79b4335ee1e510d991b39)
(k 7 10 0x2c8b20353d1636ef92ec0609c28a5d786b0a398ef20443f20b0346d8c35068b28fb06c3207d5d647fe07d658c308995d2a6bc78cd1c3087e4c7019880d1baf14a3600e2d875c350bd67dcccea2c2c8ffcd345a386939ca7e41649e7c0faceb89307cd75d1c611384e918c2164f3e0d49c1b61d739024723506e4c1e004d5e41c869cc0fbd2ee741ad7835bdeb614731ef))))
(br 93
(k 7 13 0xc607715f417caae728183fc9f8de3243c0d8c03af2bc7d5700fc5c9399495206123611a1e511d00d9ccb1947444cb023977a2539464948d8de1a3b5eba2048a1200212faae04bcd7d090fa96a2f70452ea583e67ca40f0308b88a76318c510dd30a5f423046f70ff9480ff92db446de1e761c4ec3b04b3b017108a96a7e5571d676de2cb1c73791135)
(br 101
(k 6 9 0x3194f8a12369526d3fcd78d81b1862c39510344494ec05a28c61e0c9c50931ce4c5004c28b3e4e062ae0204bd84b9725297d71)
(br 105
(k 3 4 0x1b059190d11)
(br 113
(k 6 9 0xaf01157ca2a38230e6a1d8c63bbb06d45c713d8c2c2509e764e1e192133e0799251570667ca43b0c98e194506424369efa0788b8e3343c4c07ccce8da0fa8a0931c70b3971)
(k 7 11 0x6c7f645314f5d0ac5d83ec71b27340bed1c4be69e83f4c40415f24233b6380cf8c52584b0109cd12632a20cb34120ac043fdc0fed8e033e5239064228cce8322607e3fb1d8ff41e8fec073b1583ec04e32b8e3273b0336b3a0784be3b503cfddf6670fd8e1eaa4ae561e95cf34e0fd314f71)))))))
(br 67
(br 93
(k 7 13 0x39a9f955c0b03394a5290cec62ffa940b00ce6af90c61ff29e50902414a38886ae90e31938e5d533abca48722c2c0c0d39b4c44bc008595c087b357ad259842c0c22144f70187a594b88c6024c6c205f70e09e557185bcd9113501e2b3f00d8c1dc3c0ebccb2b8f75787fc57e281e1ffc92907fe0f03091b)
(br 81
(br 83
(k 7 11 0x230ac9e161d8063e93988075a07acd6327d9753c041580829011ff84f2b6a80b265f53c0544498088e483345ff014b12c949cd527c055212da949a64998888029300407ebea5a7cb89e03d3f744f7d023de2e887cd4b4f0167)
(br 63
(k 7 10 0x3e84b3d010223e988084a2c80e5f78634f03d9745e59289efa08a3c1118a78462b1646f2c041fa2c926632b116564a0ad8df42b007a5a3959e8625100ca9478c55cad8c24cac8d0e079646cec07ac18e5c940b0ae2c0b31230ac62cb01d5)
(k 6 10 0x379638404fa9e1659601e020fb4f1b0049e222fb07f67303b014f05163004ed3d5e4fb1b014e5a39e5dfa22621beb3e50193dcc22d5c1fa3ea780c6c60a395c9951025475d19112b)))
(br 101
(k 6 8 0x1b4977d091067e1a077fbb8186d78d80687e413c59186c9467f84e1cb091a1decec7d2cc2c185f49f240782c9c13ab8e5f439b39771)
(br 105
(k 4 7 0x1a22194c4018f3687e10e7e8e22af0d61)
(br 113
(br 83
(k 5 8 0x230ed8e02004955ec70b00451a3c9004036392cb802f74fa96ba10e9e030fa567)
(k 7 12 0x158021385a1c05f0814fb4608929a91649b3fc458a4948d0e761b7842382ee862bb1cc06cf51c3784090bfec631f783d391d062375fba0bfe561d31bed189e01a7a8fc228cc431ce42cf4089880ee8314f7d6725c06849598c0d112527d9639034278991e0212cff0340109c10043b0e0193c62390b3f5d))
(k 6 9 0x29016120246cc4ce9eba0944eae188173e01c94ce9f12e4aae52026082c2880e48172e0667c07e4729f929f7c8e0425b641faa5674f71))))))
(br 55
(br 88
(k 7 12 0xfa2d659f8683b8187d795e5796874763e01216c618cc463390f03d07264201e1fa0c0fd7fdb181c87845842b08b7c986800ac90671e4d1b084ae87d0f0680f470fa9e469f53f2726ae581a6a87d8c755fa14857d6659f8630d1d5d0291be4647d0131168e46317434445d8b0da5a390fef2f)
(br 142
(k 6 11 0x77978011597839169793a880313c643347f61ff989ec5a025ee61c6124202b4bef3100cb436969caeb085900c3a562d2f1f)
(br 70
(k 7 11 0x3184908c2d50c64e42439b4ef03c74117b591f3b06d2c92d8407fc747c3400b084ae9a61581fda880be81e4f0fd5a73590735907a38398088d658fbcb406b1c44a27216435ec73146590d11cb2f)
(br 151
(k 6 8 0x222c939d816b08722d2fd8681d1cb084ae813e489673970924d9c3ea783a565fb0e4f74fb2f)
(k 7 13 0x259281106a964e4a761389fc2d50f8118d139280173df2f01cb9b0ae9de42138440a91ffab80ac9f5ccbc24590bd8c4f4713d3f2187bce430ae8c2420e5cc39112f1d0e65f9603e764a1c97bd97ec1cf7cbc19e344fca6a3984839594691a0221aaf907c9d1ab2a73509e0c00a39f40fd32e3439272f01e2610b2cf602125fbc1)))))
(br 151
(k 7 11 0x1661207424ce6a0ca72ce07e5a3e3283e7d0fc8e5847574c70bbba1fdb1c04c76518f54d3174a47dc400b57ac3f6a9741feb0fc009ff5f79689ed5393d9aa13d8c222b0fc8025a6a9c8e812d441ed3632e9490212c2da6c65d09712f)
(br 187
(br 88
(k 7 11 0x3e4e12974049093842d5af0bd3f27218fac07e8259331f59783e4eafcb1740493909aa09f7486bf8c0d054ee82995857418c3d161a4202b54bc091f1d354d59709857291c9dcda4f0b71)
(br 142
(k 6 8 0x2bc565e0b4bcd52b2702d352103a464f2f73012424b8cd131465c2575840493b8cf61782b57091d1f3540bd1c32ae564f01f2912a598e6d096171)
(k 7 10 0x1c52c94d46309f7cbc710bc9e0c07c9d3f20447c741f71090e59653845ec30ae8fa5e3a3544c3ee25fb1ca6a22c9e0c2a57fe1c87ecc426120221a6f8341f65e03cc40f13097fe80d0e222123e0bc9e2c54958997ef040490896308ce258e8f84ae8ba390bb520fcb3d978735d498ce1f0f7129)))
(br 163
(br 142
(k 6 11 0xaf6103356ec108bb2139274fc84a0f9787d2b308610d07c259c5eba1aac6375fde0843ece251843190b546ebf8c2f7b07aae9d004bc2e9480c7c1cb1ea87201878d46d096171)
(br 88
(k 6 9 0x27512109c0d112897c987bd795e0f9d50f84cce93908785efa012712557cb92c6597abce2548a9610f67f8ef2523635d)
(k 7 11 0x354fc908485d09670f66a1cb89284e13ef8e2c715844947d25d7424bc6d388110d1f41f65e078482fdf394d41a93c18e53513c72ba126f9c108430f799d742589d4b092524c9dc400ae9f4bc5d09dc43e83f44e5e3957427042583e7d3984ae92638d2c3dc438ae9f4bd9fe12c67095d05107a3a5a9c5d097100883f72d74fa5e4fd29)))
(br 175
(k 7 9 0x28c99641f0f03e1f964ea2ce40780a75c43932c9c1c909aa5e1f1d03e5ef63559217f0808210f9d03c7dc48c1f085cca201f2ba11c7485845119846c761392bdec6c9685e9e9d094360961710b)
(br 199
(br 19
(k 6 10 0x1965e658041ee20e332388bf672c2f3927e86f978341f61c8483e38bd89f96309c97ec185745f96289c81ee2538225577964ea2ce46c570193c570193c1f638bd861bb390b)
(k 7 11 0x1781ee217b2cf61eb893f4a51c49c099c849761fe84ef612e58c271392fd871270e2c6125246006ec1649cadec5d03e12e396539ce08572b278e2f60e2c376721609c845e07f8cc2307edc6c201f09eb5797e595e0455f25ef638415f090984f45db089ee12f0106d390fd50a41e0b03c17763ee34fb))
(br 19
(k 7 11 0x1f1cae8592d1c9780f952eb88131cae873cb1c978ba9307b893f471034068c81ae60fb2f03c1a1213dc44fcb0bce25a309c97ec128e5740bef2c07a3968e4bc937129c102fb590f49e1e2c8332f0f8796801f0a743dc4134ea2ce46c012c2422f2d1446603706238490976bac2726683c25824a252ae0f9840c2f4f710b)
(k 7 12 0x7b2f096bae232d745e4983dc49fa0714b25351c473df2f1c4389793c18e2179c849aa2e9cb2c1597bd89ee25fb196ba3d979260f7129231ca6a13c180f01098480355f20fb2f03c7212ffd20c390d0342f38b7e41faa503f76392705e02cb175c472125fb0bae2a50bc9c0fae8494e0832b0908e65e179c9ec192b80c614f710b))))))))))
(br 151
(br 61
(br 117
(br 119
(k 6 10 0xc249bbcc66a048c21ab71b5306709350c230c78e9d8f8450ff872648579b6e9fb01f63d14c9f92ecd3de7245056af6e961188f610facbc8a21fd32f)
(br 147
(k 4 6 0xa7760d54c5ec21e59)
(k 7 12 0xbd761646aa608d64530ff406dcf64e1787c2b0d2560fb450acc4f62306a3e1ccbc3f1e308ed14c1fed25e621abd808590639a512ba901fb0c82c1997cd19a361e01f656a202520d54c5307d80b0bc041f908c023fdc9b70ac0d54cbc04c4f64eae0e74e0bd5c311b14dcc8317b0b48083963c05aed5d7fe07f8097829dd80b080bb733007dab8647fe03eeec16e0fba35769952b15)))
(br 113
(br 83
(k 6 10 0xc030b0ec3c720ae150b0780b29020aed20203ef8c7932cbdd85dab8080c95dcddb76ca16117bcc608ad22617dd9d878d204e4c1304f76d413538d394f)
(br 81
(k 7 11 0x1608a7663010f1c802f9454220a845ef446729877ddab83ec042d0a7ca0308bd82958455de8809968780d13398d01e268b03fb0f0580fb33ddab80a7813fbcde5719de41f68a0084601450ec78572301f613012d13c5a84fdcd13233959)
(k 6 10 0x159a81a0a29fbc906b7c9c09ed3ba810d1b0744b0121ff0d45106af912e5ce50d27355304f5909034ec379587363693c896160e896734559351f)))
(br 93
(k 7 10 0xac04a79a8285380b285e0d15cd53c12a06ae022ffcae660b58c2d09052b0b0a40880b285e27089bcac1c604ec38c09780da93c9aa7e99d61aa7857010ae460c95c07d4b4030d409b286a3d3c5d291d00d7a23009ca291d4559)
(br 101
(k 4 7 0x19b88e2d32b02293848346c11b759)
(k 7 10 0x16e8b11847b74f03c11c3e5d16760a65d8c6c04e48ba1a0eb740d31db83a31dba9cbb99160c8fe42e8cef3761fcf285d13004ae39692fe888a608ac88a831a80144c1726376e18c6c392356444bd3c8309cd40a7eb7a0a7eb7a221aba759d631ef00d53bd116b2238f18fa9782ee99659423278281dac939263604713c75911bdb72b6f)))))
(br 67
(br 117
(k 7 15 0x77b080832b20a63b17b0809649c17b980bfe3f091a89ae93a2308c0a025ec2166cc632f0acd47c0082c32008665f340c80a882f610bc6c3ca41db096464a5cec694b87d8cbc9d5c348fe32c23b54e1614e3a3e3fb0ca8080207b97fb386aa6c3a20ffc3201f6ae1369952b150f62f6105ec3325939046a200b0276c2204d436a60765cef1a44d2ec612cd17f61672f4f)
(br 113
(br 141
(k 6 9 0x7e1bf640affc346c06c0b74d431cff201351f0030602c246a1ff0138ee66d2ece54fafe4111e8677f6fe327c7f6f17d83f7f530d5d374205fc9e16efd0024f67d103c00725fcd2c70ba371)
(k 7 12 0x72d20305e1e021f003ef44bc3c1c6eda4ae1607702f60a1181cb8d19e8177468815ecfd3c5301b46ba00bef27b3e8978538100cef112f0503d0f7b0548f28c241a06ba7ed5046ba1767aae163e561bb0ff050331e0bf24cef613cce5e5323f747e260200fb5a9bc4c0083ec14eb15d9fa465faa1a86711378987335571f59))
(k 7 10 0x18cbf9275709c275fc8880808e9a740469823570b0100fb6b8e8295803eb00d9c02818eac8f8235703223a607cce0099d46d4a3950e2a6775b91b2803f5ec0d2f110241a2f1b15c3635c14bc7d67542ee982c05aeb3b54110e40a36a618a0c6a09d947f6e2f4f01c478c81e5d1608e2983ed1e0232221f596f)))
(br 81
(br 117
(k 6 10 0x15148010ac540fed4c0107da7f7988a3151851a11c7a78e852008ac9c0789813aba5b4c041a344ac5fd974fb7264695939)
(br 137
(k 7 12 0x4c7ed50f85b9fab8fe0ffc5f62615ead1839130191853c0bec642d6911138fc80863572dc47547b052cfd2d1f23093271ef944c73dd01a322b1ed9c090fe44e18c250627e5133f04d6e7bd5d100111b71167e09808fe43dab81e8b1b39c18162bb48df525fd05)
(k 6 11 0x12b1f90f010fb0831b087ea80241a26098748ce42d3f0fb0846812047f604d847e698fca80a796e6102dd102b09f8051d1f16ec6d3d52b)))
(k 7 11 0xde3546c2406b09a9aa1fbec1803465276193831f4d59c350232d3dac8d14f1ed642ffe9b39d8f82bf64dbc13844ef56dc074ac2d590d14c0d0443f1eb2046621a758fedcadbc1f94606afe78c620205fcc0f1bf8ae5a0a0732e121c86ac906059b4397309062de07818d24ce39c86b2b08674f94851b4808ce612b157d5d))))
(br 157
(br 61
(br 93
(br 74
(k 7 12 0xc6189def52deb7183a3e834cb01a58af90b29fb7902cabb7f7d52f97acbc0d14e7357e5b304b0f571484beb1024fd31cba7844ec0b078fa0adf7242673196fb4f8a1c6afc50ff800bef1e49487de306a781662b243c0c6ce51d6969e1e53dcc38cf6969ee55711c2a791135)
(k 7 12 0x5786212cb44bcb2fe8526f07d83f4598d0540c0ab4d8a52168ad96399a422b2c6084ac2d5932c5fa6589811591643a2cfa90dd86ae89645022421a6a0e503634508ac621292f00fe30e965bc16a398da67d1ca0e1135ad09e1f5e12d3c22074ac2d596f0d1f43183f428b1c68781d0dc9293b))
(br 113
(k 7 11 0x1a00792018e865c5090d1b37c9608869aa98a63b034d6bc4c898538bbd1bc6f3101b7a5a14c6d6f1308e96a5bd392b24c6a09fc612190c5b404664c54c3594840d20fb04809c8ae9f07e408a98a9ef451bc763c79045b4b564113786f08817ca0fb044bfaaf900df514a58488e05ab819587b4b3c826358bcb2f)
(br 88
(k 7 10 0x18c7a918cd4c098681d2b0237ab36e0fe436ac926576e18d94115900fd692b0d536f00feb3b022b31a032f0de1a1037b3a59af13a6287fc2465c68c4af04958692ea80485b1818c1d1894392f0f09d8d25419065f26718673e22d645915968031339f50a7ea0894c746fe30fc9de32fa89e0a819baef09e3310d21)
(k 7 11 0x5d6a9bce5149bcbc0308c8f1c8723f2b65978ba32f94725ea6fa39564ef197d4c41d3ca56027242e60354c2b2c9d80ad4c4c357459228b21baa5a874a61a4264606c58cb8d01592f01b6ec2986de9698b285ab2032c0b543f21a5a14da4e4178a6bb0986fa80d09e3312b2111))))
(br 113
(br 81
(k 6 10 0x1cf783ec1df7cf809de0055ca4b5110167a03ede67c73548df5b1eb203f5e64581e588b23f43a01571c8bf91ec7ed439002ae3ede8e41f7ae1c97affb07207e83ede603ef3d2b)
(br 87
(k 7 12 0x2580ff83f79405d18fd2601b5fcf1d18fd8e0c3f0367ee5470991b059fa99ba08d185167e9fc98688132d7a3e8fd034158fab9965f9058e8161945f6470da300d131f9e80ddd6f4faf0c51b0585fa04423e4e28d82c4cfc0d0f82c2fd01a99c941dd801b938ad203726a49f23246e642bb49be44e8c538109)
(k 6 11 0x1a7b0061a1020fb13c1fa030486a98dd019bb4607dc50fc929091f1b0d51f604a5ecec4bef83408e082c59384ae8dec091f35)))
(k 7 13 0x4411f5044041101fa0f632b0bc5373065a79f88c240e4ac2446a62f1b7d0bc15c0807e8bed645b95978882fb0bcc45ea8c02030bfbc1f62c8bcf459532b1bd504f653d564440113d9427d9162fb591b6f29c2a0300c008ae04b21236007d808aeb23a15b2c1101ac9f8481a63c7596b35eba022b3d61d35394222c822af907d8af2908f98ef0b032f1f)))
(br 141
(k 7 11 0x2b1f02f5403cf7540102f541fa4614ae20ff6a806574e8fb3811773fb54046dd741f6706d4daa02de013464a3b0010d350110182664346d4c0f1a8f8a5dd1f429df0f8094afe0e4078a31d19267d2ed8ec6524ae219d1fa1492809c177e803afc8a6df9e11fc0b5d8080b534f92e88e3290580485bf86e7c036f0361e0b3da35d61)
(br 149
(br 117
(k 7 11 0x1c41f1834ae20ff0e406cf58e8d0a13da8dfb0522fff304baa712707f97807d94dbf23bc6c07d85b041fe02b09d51b00957bd63aed18f2389abdf3e20c254c25a0d9c4f5301fbc1f70ac23546c6493895aadd193ded53d711aa361fa31c44ff33543241f6e21a6e20fb4ffb57bc9cbc1fff4a7a279da720fb6123)
(k 7 10 0xde1e02fd116fd320c6a08ae8bcbb01ff7a05bc82fd1743cf42f02f7fcfb8bf45303eeec29c2de9cb0a783d2b978ce2f39004b191b3806d32f1f06d6307d85180c0fbed39530e4f700fb42c07f81fded473d612b))
(br 117
(k 7 10 0xab085e9e32308c3321461603ec07d8ff56a46c38e72278b51fd8744a7039447fb7b918ae580ff04f85b52f09e1e0bd3c1fe13d768d842eb99c4573d93c717fb504f698949c7f25e2b85d091503d675d17a7b0e880e7b94861130e27e329e5a80fffb42cfc1fc96ac22ff15952b)
(k 7 9 0x3b818e4ac0d80e4796de1a4260fa54033d190b07abb93cb17a299287e74930540ffc1f626172a08eba530f059e9597ad505385bd6a91823c718e9e0617b54c1530178e690078e69ed472b3d3961)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch844 : ClosedState 0 238 (0x1000100c000000000000000000000000000, 0x20f2410482480000000000000000000000) :=
(br 139
(br 105
(br 137
(br 153
(k 6 9 0x7bd681ffd6ec8ab1f0ffc420ec8506a41056e6bee1b5055bb2221554c214ecd4549daa8fc5837e9568f7add9034413503e3a4197a9154a601fe85351f8bc3)
(k 7 11 0x955a0dde4d3d208f36f2138b00a0283e5b4c136882c101fe0b1ef2105923ff1a5b406cb836c9cbb48d6a42d769b40fa2c7c589b081adeb6803fb47f96cdbcec9ee54bdf645b957526ad20d3167fd106d3921a5b4ed1c4c530f8daba04fa28205f6d20ff4b615546d1a4daa927353d0704c459edf87a016fddc24ef65c30929aa2c4ea416c2813851f3b406d48982885533d692b))
(br 147
(k 7 10 0x14c553701ca2610a3420836a2a6905314f018d686ec818a214c6d4f3d01fb210fec36a794ed414c48b1824293f555432a22c1f210a84c41586fced104e9ed0bbae458f2ac821a624594410a0821a3a1153301)
(br 107
(br 157
(k 7 11 0xed1daaad25a2557a3e023c834035a804a94a85c3451e9bd00c5a01ed00fdc285cb57eda620544c27f44c748ba8de82e034544c006ac7d47b40430a1a17535ab695805cc4540ca92b33)
(br 177
(k 5 7 0x288084c80a89dfa45fde8aa463f8986802208017fd7555092e3b1f33)
(br 172
(k 6 11 0x345420fe5ccb3b1f01d7aa10ac7c0bf41d548c32dfc1396a0816bf8bf45d554215b96763e660412fc93bc800fd272120d48ffc222aa862ccc1d98d040ecbf24e33995101)
(k 7 10 0x289685a3e3c82fc93aa8692d1f0b43e56460ec9c2e0e8eccb01eb8272d4155331a5949f188f24603b272fcbc807c9cecc4062764f9b32a2023b4a228446fe62022890a625aca2645411b3e7ac2a968460276549329610a8c8217277f33f7))))
(br 157
(k 7 12 0xa79880d216ad4c9e0080c6d054341fa3a560054c16a98a6df907e863530028243363304283f5c6436a010854cac2fe8214b5583f4170ec22830e4585433999b613501b425300db7610763f360cc540c746d1b4c46d2b4f0046d19f19223e0aafc85110d21930b57e030f25abf0183e401898bec26504b41497bba43f48f80a885abdc1fb15033355)
(k 5 9 0x2a42a801d7138f909a831c51b5e4441ffa64dad2066563e0cc3327990151)))))
(br 98
(br 89
(k 7 10 0x1284a1a38d6e25551a81513219040fe50554852b69c0ad384b33366a1a0a71820809a882aa4e002aa35d77a928ca0044c864a0044c870a1ba03c6821a723a555920cf8c040020ff8011fdf1bfbc93a09d274f18e9c3250d59)
(br 113
(k 6 8 0x11400b2c2869c823f7516dc1a068c92feb692ac82547f21a0a1f8932fec29161a6081a266d255941)
(k 7 12 0xd25048d907a8fdd59cd836ae2d743703412cd836ae2d4c12898f402ec99803e5aada43304f36f3b31a3b8f40d3f4287e4b86821466e5a2765472021283446827875609eb41e2c23f0c25740f49da44bc5ab7644bbc8ee0389cf5a4694584f5bb31a2b764ccb3074c2cdd997f43f900fff4bc866138b27c3415955)))
(br 95
(br 137
(k 7 11 0x198085c2ffde4013d10b2e663e01a4f0aa304b46d7c2862b48992b09c812011b9920365c423b92d48a9bfad0050fe84de4247c0c8b0263ec60c60e3e09763024341f226c2d204c7c853c1bf6ef5a172b43e0097fa47d7c58395e213355)
(br 113
(k 7 10 0x694f13c335193cd4140147c21664ce740c6d015953c3c196bca145a509d3f4550c888b0477a8bba6d11674947793c94c53147410a5a2c8d25ef85014aff2ac278a00f7a2916c904ad28b0fa10d39)
(br 141
(k 6 11 0xa2108cdfd541a4b5549e0a01fd9390809c8335500755156048c071701c85a4390b52fca4433f7151c9383e9e0bf53a19824f7213704bae171f55990f)
(k 7 12 0x561c8139c98d19188b39330030f214e674770e40b221a014aa9602806ab4a6e15fe2a80c7f66e0135bde27074068fec6e4e049546a0def850271fd9beb802694dc7f7467202421ee426e01597e45477038108552aa1e0b804974eaa8549703373308c6619fb88d234aa5fb07f86a55210accc5401fb7b8aa32341fe2aa44124201fd0fd8a99818778d484c49d8d4f051f))))
(br 96
(br 122
(br 140
(k 5 7 0x3184f6321054ac1500952866200415219d6103f9990c420a3e41fce1ccd49da01fe7fda91533)
(k 7 11 0xca109882101512a459d9332fca2612adb2661ff44b07c819ece2bb42ffabbd5500f9d90c4a2d22a8478033aa22ff06e630f92113a42c3327208e07c98ec8ed23e488b8307c80bfb2f522ffabc1021393104602435127586653c3fe8210d243060ff117067fded192126343e4308bfc3ffc504121ed61841edc9919915))
(br 172
(k 6 9 0x199ff40469591f46c99ac88bd9289485980be88b07cacaacf86e266a43d09b4be8d20ada44d653ca90fb53660017da9c90903144063c867b2084c5a404695939)
(br 62
(k 7 11 0x4fdd1f274018a82b8a09288faa84f0c2d2034228e7484e421a78690a958ad978fa119212098a9095a1553da4124c8c32a008280669276651f23fd8a8fbe86f91588454df89ed23eb23e815091f0242e421f41c0132a880251335537)
(k 7 13 0x6c8a42ff06f560e02a617240e5c975e1f454308ae480c24348481c060d22fd5fe86e3f94b55072d2cd2889e3e81d4d5855d92a41cb4e088b11acec8396917fd58b21bec839fef140aafc7fdc917e5fabffb47917fd58aa329b89e2ab2455f4615f9ccc81ff82bdb92364578872457b4ffa056b37e5f9538a0e548bfeacff62654445f6873337ecf99b))))
(br 93
(br 107
(br 119
(k 6 9 0x282acc80a899450b280083b2d1918133b4e8cd2d09a74145ce338d2a0a0abaf322d652100fb1359)
(br 140
(k 4 5 0x11fa5786bb88633028e80dbf1558c4b2921)
(br 154
(k 6 8 0xb4143c808ee0a43f59484154b5941683fc1409949544228afc0b46032a1ee7fdcb284acf71fec0ff0133)
(k 7 11 0x4d0c4303ef8c5185c740bf4340f17214b1de3a4b8ec25e40ec050cb205d64ce2c1defc132d432c9321326544046c969160266078044a80a8916661999f21ff05bda511338a6545998018b133b11666458992aed238c90dcd5105f729234d7331ae4fd0cc21328ccec0a198168c05172df70a2020e83bae2d339f55))))
(k 6 9 0x74a49e288542131a4c175d4f02b26060a13f2c14b1884790a848095ec359847c987eef212108a81be80229166269e0315f2e11f21206f21527a064fbf59))
(k 7 10 0x18525c940a8282a1858c7e021a9472df5040af48a2520053e5e840d0b20648834e6fc06f498d4439279a848938080101fb84b410fd8289d0306a4e02fa2a4210e149f00ccc865910ca22198c28512781410534647e90421ae862996568c869e1b4206aca3e86a9fb05fa854b41271943bbbe6fc27f4832bbe474a544259968c823f90d2137))))))
(br 79
(br 98
(br 137
(br 157
(k 7 12 0x691a424698b18c79ab00ed200bc80fe9a5dc790167fd68421224efdb4ad04abf17d9e6ae2cdf23480e577499ff5a0ae02d2126c9db7f164f900fed6825dc176af141a6ccdc5819c906479f7ab6d17)
(br 175
(k 7 10 0x2b80ef2438f53c748661baa5f82fb1919ca8468691b4bb8062b83806123c88e23a3e4655fa1bfeae039368e32d91846615c93c1971fe8066f9791ff808ed05c1f3562e8df2179547fb26378d2f234c68f26e0eda2ac2ed5e28343d0cf666e1457969288e568231e7df141f217fd5a9c6ce291c479b07558b)
(k 7 10 0x3b9681ff9b516260ffd17372e008fc36ea8ff42fb01b1ec28a27832d9011b3eeda0e03ff57014586fa3116de8f94502ac4da47fe02184fe2c1e1c17d96ec212626108f203923ff29eb41349b683cd59fedef17b25687a570115d3c691a5747ba1f21fd34bcb682af65e4ff6478b0723)))
(br 131
(k 6 9 0x37d902d18796d070665d050bc6643390bc666d3b88e5d0cc344327156625e026faa1a2da21aedd81a1e5762c5d150561)
(k 7 13 0x6ec818c1db576ec37a2c340cb6ae8286e0364d84236148c01a8f9998d05390940d16e0fdbb9302d3f5d0511eba0da8e620500fee28a3abf44f8eae9b8250508e8a6272de024980d8528cbcdc17a385e8a1bd1ec836d1b79841436862392f5d0ae5e6e0e869e25c8ac20d485aa0a108e30dd5399d)))
(br 101
(br 137
(k 7 12 0x1523f907270c13309c4f9579f0b40a0664e6ff0ae6f533e8f9072571ffaa4570915c1e9383e2b495a1bfe9b9f0e48c7fe3fd4df82d3fab866721e02019f43fbd3b487018e5f55c9f02414cddc03bc8169981e7d54de396d)
(br 131
(k 7 11 0xe2f3f2a2319802d1ca8cc0c7210c799f3727df4348f84ea32319aa82309cbd5c349fc8d4466720205d6a237d00e6cfb91a7d540cd8ca37d23219cb685a979867c13a8cb530b4be8666e62518aabff28cbcc21321fd7f07b8a620af3213c5b5330504b8d050ffa0e06fda7d57b5067320667fd36e283d69eebb06f422d07312315)
(br 135
(k 6 8 0x14fc7d31a33903cfa550848672da1543cfa0855c660539010fb463e8c67d8347c81e7d31004330b006661e0f4bfa00b4802fefb3e008622f108e355172d0515)
(k 7 15 0xc8241e060c4542193f41fd1b4c43190b496a11cf80e7743990f0714377033916a349e8a286620df5c23ef01babd1805ab83ec632f9a0f439f07f2fdcf8fec21de465e212702b919b8696131090dc9f1fcf4c58e8c5415c3cdc0c2304fb9f11d1aa96a211981451908ce7c2f1084e31a32339017d))))
(br 96
(br 117
(br 119
(k 6 10 0x18c3837570106f56552307118808711907c9f8577115cfcdc1b8cd7a186907ab80f07c812d23719590540a072c93625896cd310f3921)
(k 7 11 0x50f390ad0f392300b19cfac8b304a382c430f0305937fab8c4e5dc34ee83c690fe662acdfeae1f3e19842627215f356606e219f02ab8781801f5cdcd246598662594756ae1f3eaa025d84b9939033a337011e28bf73f02e20ce7c4c9b91aa81bfe7c9c8404171548caf33cb15))
(k 7 11 0x720e4543901119c60aaa420cd54861992cba0cd5443270f1fcb042aa1a47c04715793a372143072aa0ffc2fb0011d9747376f4f00b1e8b0af8f00818ba9e3e0deadbcad0491a01e7c0403cfc585199cf88dffbc2d37465c59e8b4143d3b8e93301da4067cfc06717b23f9af5507f20922c13020fe412aa27d5c1c6abdeb79f330f2159))
(br 105
(k 7 9 0x3b05816b18588f05014f01dc5cf8e88a4292e8618efd160a3b1e459160e218da0b2e5ab20582d0b0645a17989b80de30d51ca163394f027371a83837f81efc539bfc55073503e3a0fe42fd558b9f0b48b330db7e8b8d055921)
(br 93
(k 7 10 0x3090c4f198a74f012180165aa828d39a4053d1e4c154c6029e18c8c66439d0b0ab3acb15c620255c6d87046aecd9d2d2b413969e0a0040c014f0841858c053cc48a01804da18cc401054fcb7d)
(br 108
(k 7 13 0x141bcbd08081ad19932e06f532fb29e2150a18bb151b491151a45fd18eec00b48acb80115354f6106134a58a94413b19a86351010c8e496e7e022a152c6026b4618cd418c04d68f64351460212c04fd5e2a0a327a684253195415030a2db962a837c92a938053f1501977d)
(k 7 10 0x2234973f9f0d7653c2b95fa4e6d035a9574f5928c230a35d972f4f00dcd175453d0e844184f7e35592128c06d1808c50d3930c2a063752c59b701fcaba7ecbc519796451144c50d753c1a8ae4b1fc8dfe6b8c46d4397d94188662837fb1a7ed5c0d5069fb1fe945e41aa7ed2e2c90a026ff4b9f277d)))))))
(br 85
(br 119
(br 95
(k 7 11 0x1161c06b49cbe8e23965072fa6e8bae62701a30057f03f4e2ca2e04fde62652115a8b0d4880b048bfac622825979315c2da404349e8d26b8963403eccd1fd926c9bd4cb4809881a1a4375c315a725148c06eb88b0d35e47bc0945053961)
(br 96
(k 6 8 0xcb8b18c639b2a9c897af08f9761ab3258d746910e2ccb1f057561c774712193b1808782a2398c2b0aeaca90ab1988e20e586bda65ccb1f7d)
(br 105
(k 7 11 0x21a171d8a28bab3701a7222c34bf630b17e8b0d37210e917d98e3c0d18401256305f6128261ac62b8a2384e1ff09f14005df23ff0bec0dc9fbbd0dd0c051fa4cb00fd435580b1a88a34711c0c9a4368c63256d00cb686d18945413897172405072ef91ff8150b028bec9b348019b5147e99793)
(k 7 11 0xc50542551e901b8a3250d44a457887de6221a280d7d3997034b7a3109465b87d056fb2a1b462b8a42800f586b18cbd2a203f421e28e6cb4601a863f57d1ae88628c0574be5cdc011755e77c9988d79505c5fa21dc8c0bebcac39461728c2ff8245e1c1400a2fb852b8bad795a3031a342d597808632365371f))))
(br 114
(k 6 10 0x6f0a66e5283903f5220999530f2640d3129c2c1e1bc7ca66e02ca08e02526f156ba55878749cb0aad28661a4ae0c47f74646330153cb)
(br 89
(br 143
(k 7 12 0xc03aa1c8dd4c379314c069c8dd8c8c6f5b801f53906f3fcc2adcdc141bb7927c653069e90b1bb18a6fa621bc53390d1b81bcc4e434498a858dddf37e058690139294a44980b78c90d748532737b186e07e8c60252ef91767d01a02724e6a9489324d8c05bd7faa2062721a530904ea6a50f)
(k 6 11 0x378568912731535287be837030c829b54c4e404370de623eaff4641c67c295d988581a1bcc78ce46f189b80a880d5309018d18a434326478c18cc90d8c9f554a2a8633127530f65))
(br 74
(br 101
(k 7 12 0x2a851cb159c840918ccac23198660b185a4accb8a04657d3461581902520ce7c692365aa80817064ef038a3b832d2aa0648c197f00c336a1c48c068c0d033c50d0b00a3191d1834dc02d18378123072dfb615d2b38d92204deccba0bb3246330dcb15)
(k 7 12 0x56114aeec11454adf4a32ace702649cc63578ca38cad96030217c5002ca21d9f60f2b0626797462a6e328662531584e41983332869232b8108ad2c38a15d19c996aa021b8660a0100cc7f16041b8fd1808ba079771584ac0e48c48cd99e5871e8a8d8491332b7d01fa40e48017dcaf244c060adf44095828e5cc3755651553))
(k 7 11 0xdc7c270d3321a1cd9807650fd50c5390d1924f2ea60ad2f26072052b65c9b784995b2c5423309c83095823c56515184e65d4c0a7ace32607228f5862e256205442b39cb936f0e2e903c9d8e9462872cba32325c39c561530125)))))
(br 145
(br 89
(br 49
(br 107
(k 7 10 0x2a53f66a830ca3f90d00f030c4e43403d2ca4bc090277431a5979949f5417067170601724638309a5017e85d2e7c060011d4b06a96af3a0173594a47c4f0d58c354717e6a00c5868018b836f)
(k 7 11 0x8bbb0143e569d00b7665265848b599f0041e003033e0adbc718698f557f603fcd59f0fc85b88008291e4c3682811a7c8b0fc86b7b08588b57592d0445711d44121177ede1a04e1ade6a164a91c0a73034464c13c06c74a1e6216406cd81f65a036f01ec74a14434310fd539))
(br 55
(k 6 9 0xb46e37bc9de548e8dc391bb3fc0f9a8deb51c37170441f350787601fa4e2e6e0b83c6f3597d838ef14d28a28b6f83)
(br 73
(k 5 9 0x79641f370220dca4233e3a3554a524f08b7f4140f13cd503c063e4e6e0e83)
(br 76
(k 4 4 0xa4374fa51441d8b6f)
(k 7 13 0xdc598f2651672264e69f619a3c4cc59c8332d4788b0b399ff91e459c9fe7d405969328b3902dc40c949bcf863994e9d6c2087cccdea34e53cc41bfa822f21bcdc2d4785afff67f83b3e8e1bc341b87e4126cff47ef07cdcc4044c49445a394827d7ac4cb185a7ffa7d1c74ef278bf4586b7f1b7f4148b4d8526e0f04e3e6a1bcd65f60786a4a1a88b371aa398ca522dfd07)))))
(br 119
(br 105
(k 7 9 0x8a6e1b8b86be5915640b9f95618a28087e22de8071d8d85372f052450bb68455905cdcbcc900b33461aba2228d921a06b68224506332010c88e0ffa2b6b8906419d61b8ecbc28e2174ff44133d1441d2ecf863b203464c81fa59044315101452f93)
(br 81
(k 7 10 0x64b0f5e5c4b928368cc94520c1450a02968a2e8a27e1a88aa20227ec515d7da33722c2e11c5d9f6cc2cb845d58ba4b0a170701fa008e92506a3c9802b2174fc2e86aac04de8cc94a807d80ae8013704d662c4b98c1fa27254511)
(k 7 9 0x1ba6e0a20c9472614dc8503f20327e12628b4afa618620c515f6941711bb2da0f4274608e5f90ffc1fa8a1a22c2145d26e4b96664ae8a931dd3f1532e26c7f386264c43e16944e8af857da56171)))
(br 114
(k 7 11 0x45ab0972c44012262bd16afdc6d4726464eca38688b08b2164a5bfa0776a009faca3899559b96434bc034dcbc172afdc294713346c90d5d6f056114072cdc06203966f3e2295eba004bf2332ac5c0165a381d0c41fe8a156af97b22382fb823abaccf9b948214a3e33735ab06105853b6f1f)
(br 144
(k 7 10 0xcd4b371486e0b1c80393cf8e43f541a8fb786f71110a45d228143268d740ff86f3a45279f0168a73aa0dd3e0522ea888480281cb405a28e6cd299f00e1e4c8b544e7543528b781937c8321a18b96b27b8c89976050b40c9be72d6404399d1125)
(br 69
(k 7 12 0x499aa3b9f29451164ba7d5702463bf9fd5290c40cd50c4bc441115cac11309680fd5cbd719a6afb9abea6af195811d5309685e088af540f1fcb0bbaa1fd9aa561171a302b29d537844048f8277d710563eab94ea99f290ac0f54de0bd64441f66a8440645f6b2df962947f60f9c428fbea9597605113145)
(k 7 12 0x371ddf5144e9bd1ea811610119707e81107ea288a73019662347aaba1b89c0618ca4ef279f1c6520a074a414a71e2ab9b83fd3e038529c00fb7d5298ab9b8cb379f27a305fd8bfcdc7dd50b357d59f01ffcc9b84737c91c66f565203451f))))))
(br 151
(br 119
(br 73
(k 6 9 0x5370bd644403415bc91014358405827c89b4e4aca98fa3e83bac9aefa6e6ff9f0d7377d04d641c6d068b2068ec78da5a09afcab0e9a9571616477b5dd0937051f)
(br 67
(k 6 8 0x146590c9a32ca9be8910361464869fa9b082cc588978749baa96e164050a5e22718012f630df2044bf24c3e947931645bb6d18720b1a566b43904c2c6959c9536f)
(k 7 14 0x591f126df6e0f809ff7d57329b84b95d5fac337951fa314d64c21b8618f9bd6839e3005971f37e96f550742ddf68d2f264b98dbc225e005a3936f126deaa7125c2ddf52cdc834bb78392cb788978b72de8c5b83fc4eb2fa611545902dbb7a9802f5b780e02968093f3186f0d04b48ee3fd46116f18bb02c980d530b0a6ae29c7ac8e80fd17807d7590c61a3b6f371f85)))
(br 114
(k 7 12 0x3406d5ae84606995dd4c44008fd1cbc01401004fd65744408a87f8e88da4fe720b28a1a22a6c202d594f9b948ca2a3e0092a00984a6350171fab00356a66e0a0b2b1147611edc44850eeab694553596f)
(br 74
(br 149
(k 7 11 0x8b08519198437595dd528c7d2314d65540de74c2e24a8a337653e965547d0dc2be4544e8f9970de7c03051f850fbaa0f4cbaa0de747c6aabbe83e0fa0fb2bd595a30a656158f81f577d81044532ab541ba98fabac8590f81816058ad18ddc90fa94a45d116145)
(k 7 11 0x30cc89d99d5044028bb2968d256158833315ea83e0583e75847f1c88a19a568cadf40f00c5a07e1429f542c5c1ff46177542d14c3e0ff1543e8f9859703c1653146ba09c2c5f560c1ccc80c174a82c0b07f8997f1ba3e4640f2b456515))
(k 5 8 0x2654c9f01005d52bf52c02eab8c0a8f80baa979b3a1a42c0b0115415d50f65005376f2b))))
(br 157
(br 67
(br 119
(k 6 10 0x2acfa1faa82dc341ca8cf7758444374fa7ec34aba05d64dd0087eca02435c632434bd913f3768ce5854cb55584c17d82fb155fd85642ad4cc404550c90d6153396f)
(br 114
(k 6 11 0x4785fc8b95b2d857406ad56eb25e2210213c955955642b1b41a47ac8884c86959cb0a980ae12b22f37290a58f590dc7a53cb551f01f0103a3e8f070a70203eeac018f61596f)
(br 74
(br 154
(k 7 11 0x2bd50563e0640c83ef5caf5414caf549d0081f92b1f23a30ac2995ea8d2a714cac7e041b8f851519547c00f15f7572c14f8b6a3e29ea9581887f4197fd507cad945c64d1813c9c508800e4e2800e48fa81e32ba3530e3a3133938afa099017dc90fb938a5591073e3007271400e487bc746bbaa32da4532b1f61)
(k 6 9 0x3540facaa82bd53918419ab110d3aa35f54cb1f057aa1f23a30532bd50fc088f07ecd5d641f1c8f239a3354a4073bb56d259116101))
(k 6 10 0x6a98f83e7d2c831f783eca657aa6f1bc6f2fe8112b059aa020fd0aaa61cea9be6c5195954d511379b82b530adfc5307d82c8882ea66482bc92900447541f60fd28caa6f9b256d))))
(br 73
(br 119
(k 7 11 0xb5c6cb35cb5749f4136d2fd807fe295e74771ded5ae3bcfac9b81d1b95b79562dc379f595d108ab5d1b4dccade2201b7add0847d64b53107c169d2d1648d03ec6b21f907d3a5a3a3293e0687e566dc4e94e2a771fcb53)
(br 114
(k 6 9 0x6501f53a3294a481558dc441b8883a068bf46ff536f2b02fd8aaa62a3f960e9dc05d5d284253550a65d06db8f233cb32ca6ab371159)
(br 89
(k 7 10 0x2de7cb771bf8fe62089557ad52d03caa11045b41b99952aeeeb21aa2b460066f4ad529089582d5508822da0dca4375508cc80fc8eadc6e00ed40fc8c46e562fecb45fa13074e337d5159d)
(k 7 9 0x2d1f03203b5132a25baa2746faa1dcdfe2be453463f963e86faa538dfe291454f463e563f83eeaf19880bd50f96b293a02ade6e5608ac8a60af5714d529378b2224a0ae8c6487f54a459550d45dc911096d))))
(br 119
(br 105
(k 6 9 0x11ada2b8bec6d1177aa917d87e445deaa46146b6c78313d3b43487e4637a2671952c6476d2b07c17ddb8213fc85d630fc8590fc8becdc07e6f4b5940ec69545538cffa7189908cfb30932ef315339)
(k 7 10 0x3b3ab5371685a3707e8f806a98a60354c763c04a9e59aeb54f9b8fac88bbd4f8045a1a6f43f2374243e84d281d7184a98fb081ca9f785a1ca38391363034caa7ea1cf194a15a74c6e31f3721))
(br 114
(k 7 10 0x38c8e520dc7c292103ae32155a50e416b2965554c2ab082d556511fae1187e48f05bb269bd0ac8fac15b497e462b8093e56444062a77a5a2f4dc21186f63c0beef4b564174445f607c436a61e32dcab0d532b6f)
(br 89
(k 7 12 0x391c6371fd9321fd0a73376623b6ec311bde831bd150c5b4b41f02aa9c6c78085fb7c78b5b5640b0685786b19c8058058ce45364863150b0dea61a63ea6a8220358c1a8f84d18dade625181b32518a826da73c6063c9d73901508b7b194c3f23a0961b466e94bda472920c695f8d435bcdcac1f039a30f1b866ab4a0a88fde38c568c0f0958ca754ef0268c3355539d)
(br 144
(k 6 8 0x4455d50df6e1baaa98299ab78f8612aa9b542b148f848378e87e42c94844de5a31057aa7d3925)
(k 7 10 0x2d71546fa0130fc8c4aedd854c19e5851deced780af8e568c2b8125d50cc1a87fca430e5830de87e4ac12e58b5e308d4cacdff8a16837b59d0cf2c0e96bc6530fc8c4ae8c7c658f93e32c8e8c5ae5c09675430a982fb4681cb4c0a8cb24baa7a9973e309bfccb32cff265cf8c68c3103074255f4e6ae51e3291f0901)))))))
(br 73
(br 169
(k 7 13 0x6aa2dbcdc095b755f41683c528f9b908458aa434a16c27d9d1aa37843aa0ff0b034a2db41dbcdcac03fdb2161548455531b42921d50f6506faa128f8a4aa098dc440d4dc1c4b354370f9bfdcc0f3e1bfc5f9beaa94a4aa06889088a29e7f6415ed63c4c55194aa22ef162fdb2073719444193b88b0713534f59)
(k 7 10 0x2a114552ac2459986f8322cf4ac1520cda5aca4586517e908ca2745fac2a608674453692aeb2165d50f04b75a98deee3ed53732ccb3728d060790d286593b6865b48ac9415e2a0ccb274ae8c242b2115d57d))
(br 119
(k 6 9 0xf5c42b2f04a0fb0020fb0e4f57444390044afa6e802fabb4a118f472368fca50e4db76d21101536107a7217f6162fece40bd8c0d5339ab016f)
(br 114
(k 5 8 0x5e56651f17412803de4ed19ca984c86974e44584cb6f)
(br 74
(k 7 10 0xf755942b7d056650ca2a015fdea8017d0ca1f55c2a020ff0ca2a194bf26d01f6fa02bfbd5a323354391102b25d504ccb1a4af57149d34864de88d4cae8c222a2654c11650a4a35308d587fa30d272560d22b46297dd50161)
(k 6 12 0x549dc547aa2f04584cb6f1aa7a18674561f49f2c8c6165053612b14df429822cac3760442908e4823e4b4844572ee2187243ee4c883e93e497b187dc93bd50125)))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch938 : ClosedState 0 238 (0x8000100c000400000000000000000000000, 0x120f2410482000000000000000000000000) :=
(br 123
(br 89
(br 137
(br 79
(k 7 11 0x7a1f5b0b7ce038f0cc3c0b0b68e2f91a3d270fdbc8433f012de3e13dfc35f73d1301603332043f90d4f4031f1357fe19b22d83c62ad83d5fe8e170ed0c6c1ae080dd3010293f33ec7faaf09c7efe062203fa4e0e56cfc431f068adb184e6afe693d0295b030b702356f0107)
(br 61
(k 7 10 0x20c12a6030b7ee693d00d5a091d83983e1010011fd9282ff9aaf8bff2fe483d473af442e27a6c5f5b35e10b00c05b4c1b03015b01fb5b11f64cc6980e0808c9f22553d1074067a00cff28f01130d034522783c075e4f836066f1d1f)
(br 73
(k 6 11 0x9c8c360994b593e4fbb8580dc305802fe9183ec1cc3136b4925d10a401858c3030de13d07fddaf27c3d031d1f)
(br 91
(k 5 10 0x835be8858033c32d8394e8c0b59f9c207e6ff816b25)
(k 7 11 0x38080e3e00844010f07c1fe20d6e4f907cec8c0f03f1a0107f84ab72317e96e008021f07c28e374030d6b02cf43e0182339cd0bec06b41f03eefd07f8010fc08024e1e929195e3792f09a80186898791eee8fc5b0d2b60e1ebc86f491e8992b584a1604786ee9386b023c92898636f01bba4e01c9f2379dc080b6f255b01d1)))))
(br 147
(br 79
(k 7 8 0x4f3d374de8d00cf4345fc3e84cc3d03e3413e53cd98d03430ecde509836a1fd1428e357f2d4151a8e862d9286343fa688d43f035cc55febfe3781fea387a2a3a23862962de887f41a6851c0f157fe901)
(br 85
(k 7 10 0x3b07061510d2bc12c0b584f9699442a1a1f3229804d3ff36730d61c715e18e884ccc18c684e9e861c72a1618a3495d90986b0818810d324250f0d1819b1cf0401868d9fe42502d821fd305fed78c27f4940de49487e6fd83151afd8a20f14725a46a11d32a29fd0d2701)
(br 61
(k 7 10 0x7a9e130c38e030b02198c69a6514f990654f531951ac38e308631a061a06c3dc21287425270d03fd0d0363fde30154fec18ec3b351d07fa951ff60fb0c44f91fdf59e9063536469c909c73ef810d5301)
(k 7 10 0x1260d1a650127e652701fd3ff1928254919807d8310ddd618d375c26f3d08c0266bc60dc7d1651bc1bc3fbc6145bfac9425027a22fdbaed47a4e01f71a03f60ff3d04707f9e88f6a09ed4bf21449f20fb231d01f5))))
(br 122
(k 7 10 0x4f0fc83e929507254544901c924acc8ab293e35af93c951502a3e560a9b28f0703053c21f07f475ae9897d250c65054074213e17ac01a08279f85c0f847f600dac161f9007c5278a90a07ee840e54cc0d686b60e40902ba3745f98127490d1853b4292fcc0a546c8f2ea541c5435948535a7ac19d62a63c075b811b0301)
(br 132
(k 6 9 0xac0331c061f916c0f2a7a49186110314201d6ca5ac23ea7447a260066f855b1f2b430860e144a524060ec9c821c36ea22dc0fab780693e50406a0ca8c12890adf09f21ff5b0d5d1101)
(br 142
(k 7 11 0x32984611843f62603fb850a70aca39d0b099803685dd841fc5cbe3fb062c30a385843456c7f6ff421fc7f67a66062847723612147a2f83f281a1332b08e2d8b6df9811c2c28240d0b78095998807fc3363fb2e83ad81825d1428eb8f1fd1edf9811063f86f4ca9d6255d1501)
(k 7 10 0x28463f1898a228d08688633411bc6f810236eba09dd22282145bc0742021ac3e0e1e87cac0fec6f950701005da8300411c51889e381b0304aa1e3130cc03a10d00c3bec0cccc282145bc030a25f96f81044435b81a08516f01d080c98923592417034f0270a560a63f20e93e43deb2dc9414c18361414838440a41c3fe4f907f6e1483a1ffdd7f41015d5b))))))
(br 113
(br 85
(br 122
(k 7 11 0x1d8d8a9440bfcc91ff7658c2da29d83803adb078411e081f235b453046d47052b144251ae31392786c98da9a3193412b1abcd75a09dacec1da41b004c139512bcd60e12b5f3669159902b5e1c8bfc390fd833af02b2aff3226d8d5e18d5e8ff39d90afc357f82ff61a7f463070249522bb45239631b5b03)
(br 92
(k 6 10 0x1ca8872c106cfe694706fcd8d246b68ea204aefb79028580823a2bc8ee5b02a8827f0a397c25350b2b005ef948564596c87de18fec34fc1b6303)
(k 7 13 0x12b8e0635f2a064a8c4040264f95b12b5fb20618895afd915fb2048993e495468051f1c34310289c2783b81ebbbee5447189c8560bda0af940ac0e56bc0995b5f085b2b0ac262d8184abd149b1a446056551cacad1c27fd0af251c0e022d96ae10c4e4ccd901f2ee08a1fd2b5b9503630b1cc160ed6c1c70838141be1ffe50712e07e59b3985958d925d1c27364dc735)))
(br 93
(br 122
(k 7 10 0x2a24838af0b6d68a0e0fb004166d08a920e0301549ed0183b22abd241c9fa05806020ed6c1c1f7ae0484935a283cf93226a644d6088a8e92da076928e991503be52feb642da2b58388210514b35e090343)
(k 7 10 0xeb605f6bd708dbcac2783ec076f010774195030b09ada0da229b823c89ada0a02e6c2080818fe4f87f4358bf68b1e0eb60116d4b02e6d1c6d4d10c0ddc356e84f0516c464fd15eb60d07deb8068620894354506a6be10d6f1359))
(br 79
(br 105
(k 5 8 0x251b28b180b1c2c2bfc23c201f84040fe87614772559)
(br 145
(k 7 9 0x50225101044089fad81c980fe83e403b1833d1af0ee1fd57928fc0c0187f6c63b010f205c207f49e5ff95246a7c0813ad839b6f6145ff84f02015b6f4fc110132fc888ff55e27c1c5b2d5b4f2221fd2559)
(k 7 10 0x19ac814fc07f654b24a80cb20061fd952ce8c280feca964054ec3c6899acc297ee7c850169501e1408140978401810f215643f16614149fa2c80f2ca7876144b3e0023fbe10fe0302214cc6c845fc056405b4426b2088fd02020acfdd7)))
(br 91
(k 6 13 0x3b0f65014c5a4878296b00b6b29066170727a27e1ac77020efbd94418873b14a38d61e09ac831830bd106b434d053f4500ab21341449650f170b245879d83493b7c132e8b3585)
(k 7 12 0xa1a9ac2caf00216090727f063506c6b3faf02c09fa42cb78e47f616d674926018de161a3fb1b25d720c018e4340883139030daf1b015af0f0d939033686a68ebd92d8ca26025a53c01078027903acc781a4daf358520c31858061a3609c3dac41e89948305351753)))))
(br 105
(br 137
(br 79
(k 6 9 0x6e809811f0721201b1c2872bf90814ff93f841f5a8043fd10d3ca41f10c043fa0fd18c01604c65f917e8e11ffa3897630071b5b3b431d)
(k 7 10 0xd147ee8080d059ac284d069052b6bd7250941dc28e8221d451f2b5ae3581fbc23851fe0283f4043ff08b67a998333fe1a4e89f86be906ad76b6d2506c86cab44cc688982c1616dc853043b1acb8986a2dcfe4c3d4ba9858060fe04a41295825c3409f85b58453f1f5f))
(br 119
(k 7 11 0x1ffe5691ac7fe51d9183ad813e42da8a380816dc350054407f64ed609f2a202b605a19300ddd42a080dd7076020a404fd1684e413158cc0a70a84d9768d9974711cbfac601684ac092dfac079702b4808583a0987ec1fdcc83e562150401a289e844107e52a3e7a1ac1f2b516e641402db80a2e1f4904af0c092a1de89fdb8761d88a08c60489d6e5604e8ea2073ba101d3)
(br 143
(k 7 10 0x170280205530940504bd6009febdb84abe0091e864c3d408bf2a1ac1401d72f8356b17eb2dc0fb18b8e8029e8687a268f530b0be7a61a48930250943ae40af8036f2a0040b6e408b8e87a09828054c23002920a08c043505d704c0992b58b86b055febd3)
(k 7 11 0xd4851e9a630c964d240c1ea77a635cbf66b9174407fc3faeb305ff864edc11fe1fd450061219f21ff4bb1858976301cef4c970feb6a327422284b34c9db870b18542c6300eb62fd0141f23047851c1143d3411d00597e40b036e00d1fdba64c6bd325d75301))))
(br 93
(br 137
(br 59
(k 7 11 0x2c13086823b07cabfc3600ff8ecbf286b60e0767f5b079f00a27d81f7ae3bcf8056083e50c028581cb31fc8d7c27a9a0d401ced6c8f13d707d8b6799f00e5fd10784f53cad0b81fe098267a77e10821ff06c941f2098f5fc0821ff8f00ad8c3431301f2ee5fd03)
(br 71
(k 7 11 0xd75bba08f49070f01c9a115027fd296b04c137704d240c10252d64f90071616daca4ff24fd06b138f0b60e920507deb8f200c9a2f1656842eeae9bac62e52018069a135141ad7c27a0883f60a7dc921e124a5ac8f04f98f130360f97701fdc3490343)
(k 7 12 0x83ae02307deb8f33e2ebf901bafde0b64907102bef33e2f85d5f850be562e7a278522e8681a2e0fb083c21cac62f16029743b8500a9e06958b94b3f75c1fa2f91a8201fb43410d6036db7fa7ec209e8824fd01e0a75c9fada2f858287609850ec29022cfb1fe863030fea0a197f40450d042ff848fe422a680e13e40ec61141e13f)))
(br 119
(k 6 10 0x1749ed150f1246b83ec5d35c1da8a0cad0c08094201fb4202c56ad8374e865604920341faa11705)
(k 7 12 0x1f93ded35c150b9e8382add0da53ae0a0bb2e1482a28e5609be4360295fe522e861e2f807e8bb3e4d3e709b9a6ba487803549ad6c14ade984749549ac3c87e85d02c2c68e8c15b052b7a6148060bf2920f86c10f3f432b028848ec568405490d60ed32082382861ea044106aef85208291eba018ac5b1145214114177d82a4181431d01)))
(br 85
(br 149
(br 95
(k 5 10 0x1c84a0dd235a9388d23ef3901666064f0d81)
(br 53
(k 7 11 0xd9031da2ff3045fa13d69c803ad817de1fe818410d390b7631da3a781a34848ec56544993ec0f2f64c9f99501606158105326138761fd026522720bf97ec60da9044f0272662289c0701d9fe82c143)
(k 7 12 0x2c0e69862174e2b04f95d02b484e5d0295a31a383f41d9388e27ca3fc2db18edbfe478288e355d2dc4bb580a97634713e41fa5685f901c3fa8e23fc0e6bde460bb1e04d8c761b2e73958114427c8ed6c0a07636b6510f43)))
(k 7 11 0x7f0150d330bb48782fc0998e71c27c80fd4698f2a026178f6b02078ba780fd1043c0d4983dacaf499b2152d878620efbaf27033f5df75f867e1ff2bc8dd99739030542d8189803c30d8470f296b2b43))
(k 7 11 0x23495e893a2248f29e0a2be165404a5c4c160ebb7e1050ac940bff6e16072e8adb9c0949fb5af86601d6c262f99e88ee1180feb6de8363fb49250d635e13d17c154c07e91e21e080fecf998c1233b8fc96f4af0271e13effb6eb3f56e667fa20177a9a5f12ef25a85a782801affb67ebf9fabc0d1d3d41))))))
(br 131
(br 117
(br 93
(br 73
(k 6 8 0x2cf082a4f2ff87613718c6ba520fd13ca12797fc09ac813f70a8494b39ea0fe414bfb7f427ca5c762fb7ab380a3b2d1d)
(k 7 10 0x125fb4b9143d85116540f614827e1e615420fd0244f94b8770aa167330821fd1480a3cbfa28794520879c304c573407f4411d79055451c243616882a18d05441773c99b6b088209a3b0a45ad15a522083fc1687f43aad85107851c13e824e45e100e9e03f48f90b48a1fd11853559))
(br 85
(k 6 9 0x31a728b380241fa362a660d84d278fec098a8a29f6bd60ec126272812524f1307e80a95da82915336717294f23cbf88ae326f345147091e46c34a684d69156d61)
(br 79
(k 7 12 0x279ae27854bf67e23ac84e153841ab6a680e3fbca7b9b382a09c5fa4b99f6239f2fd8799fef09f5ce56b84d07d80d9d838567fbc9447056d53e0cc7feb3d73f01c6d0d41d3411de4cd3c03b48ab3b08e633038073f9f0e6da074d0cc024fcce52620eb48a8a230875e48d059631db3ec3a460e5aa352a79334f17)
(k 7 11 0x44148558459001f55935112531cce088221a67690118a78444ec0883f4d44c5c0270ae605f70a22b215fe4d0630a9ee6ce01d9c23690522a110b53cc4150a4447303a7898224ff8074f2ff82203a79180ae3988c609036c60fd338994d7f46387a0dca88d6c4f13cdf2290dc6824c41b2d45429110c40e9e263f9175d))))
(br 93
(br 137
(br 148
(k 7 11 0x93ea760b914d44316a080fcb18ec4f1705d3fe5ff23c1b170b416f085c873e821bf04692d4ff827cc290c4d1709b820ff1bf84350d48682318b93c7f4748504d1d85250226a0db18b85b3b01143279b0224f3b35026866c96b1a085b0102286678f450fe809aed48d3a9c33643c70a38ce2e2e85c9f4112a3ff45435b29)
(k 7 11 0x76260f51d825484d08c282282b6871a6984c1a89b4f0c0470d14ba39444d70422b08117325044bf606c86c63530d16b420a69bc225a8ef2099dc5a269162614937168e662485214cda381b1d14a6c68c15d305e41745fe8ec15b736d0d7860470c5cd905a495b1cc2227868605a0f9411e634660b504ba6bc34703))
(br 122
(k 7 10 0x1860f4c347435b0121b820cd3c7f0d91d254407f46b2922a38331708fb286360e0b8cc3347133867a01fa174900e2fc9167eb665431da0a66362a24832f087e4cc652bf84095241d14039480e8d4d5d436d)
(br 132
(k 7 9 0x67005bc51005fc0510c4327886220b9b861201b2a5d43003c34305041015d2842fda18522e0a1219cc16f0107e4e618680ffe1ada1a2a385b4300fda182988b616c5fe8e08e09585b3cb78140d04ef429174fc0301f26211455b43c33d)
(k 7 11 0x1dbbecce861f91e52a1207fc7f0f3ca8ec28a2391473090500efe03fe623c959e8a14937808ce0751c7a3847417f45fae13f67c87fc136bc92da4f9074ce209f92a194207e8471e81a182d944a6bc14848c6360fd17055d))))
(br 105
(br 137
(k 5 9 0xb703806939a80de89f82fb250b4670b6e034fc0eba2261)
(br 132
(k 6 9 0xa63854c75928f24788bc35b133d172b024494716c5c651428a024ea203d133b1719418a280db88b01c063c00a6ad813c30d5d11)
(k 7 10 0x4e1b04a01112146edc03614457404d851433054a29f93b8dd086b92a146c0c4946d4c289fc516d6106b2506f58a28a37420d7d74270a998442db8891603918b9a8453f01ac74285114069ec28884621e8831110bf64593f20deb2b3d175d5b)))
(br 85
(k 7 10 0x3f2d2229883b4c0d9994414eb229a619846928e34d149d442881c0727da48cc6c043af4e9c1ae986beb2513ed1449278233d1980f6d53839be4a71981ca45c0a58d5eb60551c3ce2a2d6e4c3583878da1845a3ad824015e51c2d928d8498b04a2fcf583f2455b6d9361)
(k 7 10 0x8b5d033c88b6d0c35d8b798d00fe5770d6c5b0f44db41e89bcb98c13f00716a6368c6068266052bad6410466769046bad60cc3fa2911a0e881fe9265420b18826a5d698d070db260a5ea4a1a8bac88a0504aa28273b4b478508ada708bd43454725930f20385ada09d8de744fc3312c6d8bbd1e413198b40e56142d9684c2d46b69a28d790b495230725594161)))))
(br 132
(br 93
(br 137
(br 148
(k 7 12 0x111ffd4813a93645f60d63ffa9bd06ca59ad497e49c07b5bd8e7c307be86b4d09ac617fcec07fc3f6b3fc8d62e1ac3fa865200876d71ff2fd86b4d00401631a86b0fe82ff03e7643cecbf21ff83bc51ac7f235ad5b)
(br 143
(k 6 11 0x358bfd6ca913039c1e761ff17fadac40f45c3ff1d16f9c4f0c6b0a4294fe845860d652928747f8222191b0c3fab60ffcd6e7134705ff5b0263a3ff0788d23fcbfe976bc1)
(k 7 12 0x98198209f2aff07c963861113c2d93f49f27ceb87a2e0075fb20fea182e27e8b73e00f650e3fe5fb3640ba797fc3ca780e5c223ff06b86205ac6a5ff003796b97ad02ff5b60829c18736454dee0846293045c03855b4316c5bc116f6401ec83f787629fd8d)))
(br 151
(k 7 11 0x3a49bc04fba10549255bcac08222c602168be47021e8815f0440a8e5a2e3a1ff0c05fab60e514c8085eb5918f4fa09e85ae4ba28095b380d082de9f9950956b490a147f9581c4aada88081a28f6b2c08c306802b6568d051ac1607f82bd700a562f2a076340ec68b9620fd237d4f)
(br 74
(br 172
(k 6 9 0x4d2c0ff84e6c2d1bc796701274017d4f1e6344927ec1243fe07da1d9395cb9360744d2c07ec3fe0e89868880a43d0d240f0160f94cb5958de43266b42fd0151)
(k 7 11 0x235b04e5c1581402b60dff13cd973101fb5b5103f603f71fb970892e4b844ac0d52a8e68be3345fe2a7b63f72e1128bfe08923ca78f249099580179c1e561485dea936f913c927fb13c4f1bcaf9c1e4fdcd13641b1006622b131ba2e5f057fc3))
(br 67
(k 7 10 0x3d0b1dd06b7bf84d2382d7826f789a113587f51c6f7f0de0e3a044bff4ba751c357f670119c0111850d782a480a1d25403053f15a295b2fe89d0d1c0084c24add789a6b3f430344d7d673d2b)
(k 7 10 0x6b7826cd882c6b62086ca84f210506f9738444357415a1885f40506a5f92701f24be184434059d1b38a0ac4f34158bbcbe82b1311fe5a1ecb409869ecad0c0394604089443574040301f5ef6169251b3a2886828670115846814745c6b05cec8d3c11217d474b)))))
(br 98
(br 105
(k 7 10 0x24c4c049a8083d130348f13a91656c9f216c343fe8ec4c25eb80a38c10fd80d53133c80fd9ab456cc43b512a4df4d017ea0809d8388a034d614174f40a9e1fb134963f907a9e04958e81eae958ba41590261a42061ba9b166f8ca8b09ae88413350d53c3)
(k 7 11 0x134820d01b862314898268194f0e2c00fd13b55908e7e67011657c0aed44b1fc8563a262c85b4bc2b380aebe8253504812f20056460949e69e4c7d1f5c66201ea44dafa159c61bef1898462904fd50a020ca27533a9604d2cb204e154c590d4241353c1144c1cd16ca217f87fc5ff8b24f928802b7be13471639a14e65822cd8ef823d640ca627525bc30d21))
(br 138
(k 7 11 0x8028e8702e98b3a7be8d600684821061fa6f4090ae1fb5bc5301ff51c1d2404860728e1c95afeca01090627201532127c214f7d19453e1284531fd942508097e7ac010259a29f6b28a77b02082029e53456f2711c2781a92a613d4c85942382d95874f7d1945a739594250a4816ca9e17d946b05536f17)
(br 143
(br 73
(k 7 11 0x48c3033d0466f903412a729a10fc272505f5b85087075b6b052b61b2a17c7473ad94898b114c4f0c535489ab60f16b20a6924a21c8c4ac38a64a937a06aa61a14f9d6c147594cd4299a869ce2587ee35b4fc87e530d5d3d6f01ec357f8265ff038d61d4d02c5ff99cc4262c908a7b51146bb795a14f7d)
(k 6 10 0x166b2e2d83a487aa743024021291e429e89ac908d64d50812a16b9429e42fa2f494591086a0244c5f9eb0d6b6b2be7a7a8080e0041f9eb87a16f))
(k 6 9 0x6b29b78ca1e116caa762298de3ff0796824ad9280f4130cb64396c3d7c35ad83ca6547b84692b6263451a9e4d8b59)))))
(br 134
(br 113
(br 137
(k 7 12 0x5b16d8603e60f6408c9f20b770472ab603e4014aa6ecd88791e654d22f85bb83507c87202c1f67917f81a4d4fc326c3c918ffa9a22059f29ff4523e9ae6b68e17f408a0cda0c4fe80217f85b2fe85ffcad9114dc120c119a65c03fd1c44ec3353c690eb7cb81a228213e411c5588de37de8de4a7db53513)
(br 117
(br 172
(k 7 9 0x50f28444d0c531cdd909a3efece146849728a08208087f5ecec150417905efbb8119daf81d67417f0518320908a2761ff4b0b6e60e6f2b608bbb3ec3cad872ee728a9fec0e78e84be08de505fc228f93e4204de57c428ee5fb9f4e8f286821ff09)
(k 6 9 0x166a04ced7c31118a2028204c130c48d2bde7614a27dec6054ed13454c6559e8433873c74209fbbaa15f20815731067b9cab6e62bda1ceb41088cdcc9361109bed157313cd09))
(br 142
(k 7 10 0x2ee6830e50a9817134b848412541c9fa3d0c38328b90804d6dcf16854ca156827f6d0eb8486861a3a58b61203e465c30273609a5cba99a87365034aff0268e9629c19a90e00ad86f23134126c067308f362d819cce42b01b2a0f913a145)
(br 147
(k 7 10 0x14721017efaa38690bf55a4f923c3d0808a6c288e3349f228a3e2896854c5f284a156a384806d0cd82a00a3c2a98138699e861cd425008ca011064fec29aa984298b2af89b01b36139a61bf80d95870342618a544b7a0147a145)
(k 7 11 0x130cdf20f805043ce18451cc30451c24c507d3e1c0459d34113b9bc354c4dd09045104c4151454704ae89945c8400faa153428e2d0a9832ec9fe495d112426187db2aee0fb2892a24f9074462878cdfda8f0e1be4823c882634b470dfa226d099402a64a847f888bec5b07c88ffc38735b1)))))
(br 93
(br 137
(k 7 9 0x331b2676225f9c022b011cd773ca5a3811010295b4fe85f1a83e4cc3f69a256046a8f09f2d9609fe42386a3ff1d7395898172103f604c340986abfdbfe098bfc091e52c231486a3ae83956d1c041fb4d73)
(br 117
(k 6 9 0x23c29d84f21411ce14808a25f104ec510ff8ea3a58474309ace028a0b902172d066269e0a828a3a582ee69e1fb08547110ce2ff150109)
(k 7 10 0x622607515342b1452423959e8334ad14128e86048734767c84550b3bf8730925015d02ff5d00282457f10c23174248a028e01a9eca08e1aa2030f6211d245d3d0b4168eb9dcd9433a2803239e95896e6020181f93d067814f87330b)))
(br 108
(br 117
(k 7 12 0xb7930269e158c4028602d2c5c42da80405a5a7b385b670082c148222fb4713595d39c026d41fa9f4210cfc4b6702ebff4ff62bf52c753d044100262a20b8344439df05c0d41015468e8b45c0eefa0a59e8f507e82a3d0e40fd470fd811a5a3808480bf180b151d05c7f36a09f36ce410fd809390a80d3827c898045f0b5921)
(k 7 11 0x2e8341ea385807f2522fb5d1339d5e07ed3c130c4e40bfbf638616a617412934f43066a6329c8df530b024a618b3ae94e02b030e0a9e9f8df0d539301a11049605d9dc2a64d91c0132a9809259e865855339094960571465df530b0d0f4620942d9404ad81685eb01a9fd259280ae8410108e1a4b3d53c9824a3ad987620d0120d27c89804130045f135b0b5921))
(br 98
(k 7 11 0x11d2c9b2a148cc4c471954c720ca1aa60f48e72966a2d87a6501ff12a38086ae84b3d93026a6238cc05648419866820b9a20b9e9f83d472b0a6d185330d9511c4a3d08336c133130b65629904cc05bc590fcce022caf83a15b382187ed3cc40e958987e42b380ae83a14808174b3d05c1fb3d404240159217d)
(br 138
(k 6 8 0x23a6c47213937c421428e02df261079a120e8051df423cd853df933781200a3becb807ec4f1d477d17)
(br 143
(k 7 10 0x10826de109bc09b79aad92e00908133550b785823e144ef404cd57cf4238f44c85644b808122ceb90a85f46f03f3d6f5d087bd0266a5d3d6f0b061ca86ad8ee160f42f043443fa8ff016be0f91359084c10544ced17fcc1099483f6d43ae77d17)
(k 6 8 0x1bc418de1aa76206b2e5f6f07bd6421641816c1a71bfe05c18176226e083e4a5135902fa5909e89e02f8cce434e0bf064d07ca9c4f13597d)))))))
(br 135
(br 93
(br 117
(k 7 11 0xa20fe2aa3321304161451cc26c403a8362c258a780b8e9188429612d01c87b100f3230d880e031e0fb0172791884d70ee1584b402082c3c20290c76c7352c10a34c36205cb4410107a5)
(br 122
(k 7 10 0x668e12585b40546e94ca02ac2334702ac2dbc21f901ff18ac3364a368db32ca1240fb66a39622d198fec491254423abf4ccbf297020b804037da669498a4d7806f5d24a4528d81908470900c6d3c140fe8432928d7804011ac474db130ca51b156145)
(k 7 10 0x8414246145084211d0ec1451f1507852c00a18816d22b0928da045861d940ce04d64380872a0f08fe8a117461d86c4d46113cc3620e613650c297c21f91960401908296806c34a44702018286b6145490b)))
(br 89
(br 73
(k 6 10 0x708d6c41e1a83e5407e4ccf4b10176202ec53f32aca0684f73089a8661e0a04c2a0799046951e83857db3e44b07c8e607a75989e26165a075040ea9c132a050bb17d)
(br 61
(k 6 9 0x11c04e4024e5440e0e46aa69fd14cbfec22c46a9fd065b10fc8e49dcc010182c5100c022b261c8c22a010662b32030f1b)
(br 79
(k 6 10 0x38d4e004d4fa964a805b1018c515014b27db980219a96e608d2d45f49c53ca8880543e041539010021fba2782701157d1b)
(k 7 12 0x3e825351106b4b7d4194e2316296a70b357309612005f40937c80141825f4b1359b0352da70b731366a091100c9203c96342301015cd3fdbe8293b6d04e4c97fc3c237d0961000b3edc64b262fe413c1697740ece415c514b092878834c8781507017d1bd7))))
(br 113
(br 79
(k 7 13 0x259c24fb953443a4b2c734d12fe5c32b02385da77d91a3b9a058bf98f1a7812e32c52c745c291344fb95055261d4b677d0549513c4e13c9c9f68a3943b5fc99d3c3b0ee5c3e9d93f7abd2d1c036d13405b19b36206008ac38af1272bde064f268dc283b99057342608c779f65c4db193ec05fd142316b682205fbdec6af1b25)
(k 7 10 0x81351ef4010fea28db5f0a058d6351d86a12077caefb1afad151c469c81e393b6d2506a1ab3c08461ac089a24c0b28d61d7369fd4d027a2418a8d75a364a8a1290e0a87813490b65171944a1ca0ecc779c81cd7e28193c6c46d886181f7ec53c25b48a9a81f91cc589a83938150f1b4d8553))
(k 5 8 0x811b21573671cc4e11a3ae70212b62e6ce29c745d3c33ec07d907f3c28117007a7174f5f))))
(br 138
(br 119
(k 7 11 0x1d3221c9c491b01166125149d1d0c4a8d8958d33036929965210a533c0a7ccc32f68028e1205c9f9952e8d8f841d8915fc5d03e625b0908203ec7c7f5d31106652d1c239385d425f870cca14318c71e4b580e762e0380bdbca994cc846df452d09821200824d093a28491f4b472cc01305f5043493a4c0f430e3582506b312c99650d5361)
(br 91
(k 6 8 0x458ad0c42168ac7c1748db50e1390be8171079422b59d83845a39d80bb311c763e13361d8764f260486567b30534965278361)
(br 147
(k 7 11 0xce010c54e840c5f5b418b2a981b7178c77b175dead64a6189943c10d0055a208824600c299b4262096650c9c6c846b05986c193e54c36c28436bd7211a449c303825691b666b4728393e46d43a161)
(br 161
(br 63
(k 6 11 0x115ac32b5a9814d975e04846d02e370210d85147c087167f5e5315e2fd2987e4bd004499a40f177a5f9eb047013f109b4a614e2c7f60062cca5f981065013f298bd10c1f64aa56145a1)
(k 7 9 0x430b8d6095ad4c07097b49512c9d0b083b6d2bc24769a5b41c4dd78761fd114ce460ee6fb51c7c103ae4ad6008af1b4311436a7f43586846b8d8378601c8eef6b43211b4997fc8a1af00fb6b50a2de8991b01ffa147c32640e0c79425ee88a1ff6b47431f29))
(k 6 9 0x43308af1f309688e990114c011f194840f8a742e10fc883091954e04195ae6515846512ccac2668331b65217d27)))))
(br 148
(br 93
(k 7 11 0x330bf213f8a2ff0e917204a715ae5426f2852e56b8b5b0b43b2fc83f2fe8b69fca05cf45f728762fd5b17f857e8068ffc319846deb4b68148bfcbf21ffadb5a485f90bf227882292fc97f7943b0761d93e56f5cbe2ff304b610ca4bf20b6b8f1746957e83bc5b30ff7161a8b42945a4a3fc1d23fd2a1ac9f5f166607fd3dd66778bc201f29b4d8b5bd9)
(k 7 10 0x25862adeb92908d83b2516d1445c289a4aa65f04d95459993e2689b0a258b5b41611a5820d6d37a92365a46ca59b38b2a8b33053277487f43948da5746ce2974137876504256b951249f0a6924b7a184fe7e2492e886b230a64a2ff8d8b5b30cd21fe2d6c8b30d672a09d4cbfc2924599c5b95d93d17))
(k 7 10 0x1861245c491f774701f24711d7d840da0d5fa1069e4d57eecb041725c5227c58f9162901f8bd94f61473302ff35a388e0dbb83f16660b34d1f472b11d2603e4369ac2da05292860114a8e13e48b2492a269062c3f68e3e0af8bc35b0932a419ae2d1c5ccc03e3605aa41f2ee8e03e368e2be2f0d6c07c6c0f977d96103))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1039 : ClosedState 0 238 (0x8000100c000000000000000000000000000, 0x120f2410482400000000000000000000000) :=
(br 123
(br 105
(br 82
(k 7 11 0x7b6a49210f40aa60d7ca8fa10b633c707ec5e41ce383f627608336a15a882ff6222a482b08a604a1ff5b2149c0fd890a25219b79214b64289b858f2d87fc4fbe187deeb853b590145b82d087c85530170bd610ab27a4216e5424813b5f0918fec9427e654b23e4a80489a3c3fe27593d672b)
(br 92
(k 6 7 0xdf04f043f19c84e92583035a995928d82c928b336f21984aa66107a7e017a495677c212687a05252b0b)
(k 7 12 0x1eaf156c6710a88050170e3dd21e93906298b8b24eab5bdfa526851073b1422982d28a2d90ac1c029585b58a2610ac920e7616fa45b1d88fd90e56de7442b09ff073b1f3bc2b07ebaca60ab3020493b074182c433c8e4161fd0120bd6c23383f36df1d91e5b07c0b36df1df7802f447f67e1be124d8f85eb5945)))
(br 93
(br 98
(k 5 7 0x2e80560aad68375841554672aae949560bb8356ce0ed65545b6135)
(k 7 11 0x5d850b9e85d0901403f5df0a8159ab4f01f42228490276c20761e599b0ee0403fa53514024ad0c14a682565759c4903fa49535d24149b1d83d84090249f98f01612ad5b03fa565545b598ce9a157a407d58fece2fd3b0091daad88121e3590a20bf9d83cb876450ef4c050ec1d82ab5a1fefcd777a483b810ed55645bd30dae94d0f29e7))
(br 113
(br 96
(br 77
(k 6 12 0xa363480a77fbc293be7049620f0bd6cab38520906c52437260a0c37d260c0f3602948bf05078dc58334fe8ee2e1672aee1e050b)
(k 7 11 0x2c6f46e8ba1414671c8760a02cac07b195a100bab1d828268d02acc08766f8ef440bb38ee84ca016b607e816bf92b377ac15140efdb36760924433cda3c50b3dee0d680482ee994c1a18325d1621456e46c02a8906ca161e11743060b93))
(br 95
(k 7 12 0x11408162de146c18b2841cbab45d0a0bd62ddad230210b5a2141d34851bb706c24971629acf06056e41b8b919b0f05fa1b41c98790fece40a09e04304e41fee167650ab47eef847a7e77d9c3c83ce49e842c88be53742416dc13c5a5cceabdf8535)
(br 104
(k 7 10 0x9a140a6ca151a4182c0ac842e883e985b6fec8561fefc1c98672380c0f2e149720a4162e6edc2d8b99b2c63f660c4aa7ccf1e2d8cc924ddeb470c1f7d54139c882116de041402e0b2816e2d833629b72e52e2db74a48f8720efaa8262df1c5639dcad8aa3283d8826b90ed0564bf58963ee588ac54b74f058535)
(k 6 9 0x1022dc82167e2493442ca134d41742156b449db9172215083266faaec949562a8ab276e36216dc4e0470b6e276710b6e27413511))))
(br 137
(br 77
(br 95
(k 6 8 0x1282cd85c934286da40884f0d0a2c4232a0bb4e0b380f7fe86b0a1c8d82177c98e110ffcddc8bfd2cf84c7930b)
(br 104
(k 7 10 0x35e3d04599ac28b163cbe096619f7c6a8e37d0420ef9a833efa7e4a7648f0418f7f3d072544209e38b7b93fc15fd824de8927a0e1b77d666abf912e35471046a19f7ca7645be1838df2e93f4b905c181)
(k 7 12 0x2e8d8e91b08236ef915a367fd1735ab7295fd83b3504b2636bf902d4f49f7d2162082e0ce91b01ecf5a2088217fb145fb3d2e409e3b700e0be904ab59d7f62b41cab0bfe1255cd85ffad0b15a5fef68bfe36bf904177cf99d3f20787fc67e981a5)))
(k 7 12 0x8352ce0519c332b4f7ae140707e0e364415b0760dec2835f5f085ff149f9e9b209ae704179cb9085eb01b234775b49272405cd95879a205815300f60f394881e78301e30f660c5be183f3e88a5106056c260d54ccc95408826b1b0a088361dc161f3648c0a992829ad8984d52ca9ac2552858785385129a8736702cfc7325933d21))
(br 89
(k 7 11 0x1cf360fe0c9a3380dc6c2a0d28788242f39a9ce831ce844b2609c7f209f750bce09e850aa61cd9c83059fa864c5cef8df1fd888dfb95305d72410e3a1170ba5553306097fee4d6aa0465f940a559cd66a19e4c299383f9127adccd4e40f2af955530b02c26d251aceb9e709c0beda50e72a09d0236d658dc87a310b530f65)
(k 7 13 0xada50ce3387a4e953c0b03e94028b923022d49507262b6042767355315aab672c436674f2b572079622e1b8b49162ce2dc15244403fd9c66306fc690f1832b629e0a8b30f0701e2ff29015de1fee0a4f382483cd8b12c4ce26b90266a078b9bc3017b53302f1692249c82e0b8205fe87a4c5ae46c02bf8cc67014cc4b17b50b535565))))))
(br 128
(br 113
(br 82
(k 7 11 0x11492b116482ad3b014ab268724edf47e9422482a285bcda48498eb3ce078ec5526c24230e70c16968e0819f55ef16c383bd70b40fef55597b1429f923439651d00f0a163b207858f1a70a254e68407f966278565c3df072ee850e684108383f942d8b28781d815083fb559c23a21534126ea15023abfd6902a5ff20646c4df210553)
(br 77
(k 7 12 0x1204805499bb71370607df0172f661d987be37cab0917e8589609074130e59291be9611b638ee78739d64216384c18922d83c1242374a01083efd2815c53b9b2cc033e8b3f7bc1fd8f073b973746987b5862b7c8c1ceeb4d902d6386459ba468f34ed45c20a5a1cad593b837b)
(br 122
(k 7 10 0x134a421c1c1685d12050b1a1f7b0469b114130f065b84306090b08a22e48490a42374a52acc1b1093417fecc8b1badb72842a1b9108afe2b7acad9b210909dde048bf44ad082d952847f7a3bee8296201ecda597ac65458353)
(k 7 11 0x7605848dfd901d6d6437e0d3522a6479ec915339ce785166763e076de531d1a6b441adf382acc08c1b123c1c0724a54076e89ce6ca2945b834705bc34d48e08d22a0a725884d0e01e3e14731f06f1b5b14c1f42b7c782ac86514b4265c31739d06e61aeb441adf3800d256f0ca5ab09050b45))))
(br 137
(br 93
(br 82
(k 7 10 0x2c41d03ae66e0da3ae7df3e1dc4fb1d094851d156b61cd6e549f66e5591fa67d86d3e3d82bab7327e83f75c0f02807fad8e81fb0944fbab37056f63056c24b585b983f4b46d6182de693f4ac220591f66d7367)
(br 88
(k 6 7 0x4d048ef091d2a8174d00fbd730e7c7436cf817ab2d093701d6b1dad83b01474dc1d5d096f)
(br 70
(k 7 10 0x98883c47cf89b863381f647cf91833debf9261d6c08d483c06e1ff0fda680f7f1ccde56d6b7820480fda6823c7ef16942b1e6e692d6b6160dc6b5d1341755f7534a3f90ba374d1d8824da5c55b0ad1feaa8b606220fd9)
(k 6 12 0xf088b60ec786f5b2b1ec1db33982cc74bfbca6b6c99b4cb3269ad6f06b455955ac559ba689a120ce3f94d11cc558a684cd81fca682b5b6b02e8a37b3ad0b))))
(br 77
(br 173
(k 6 8 0x6f8efbc1716d7f6230fe8d9830d81e94492dc8433c7e71361fd23c4133ec7face23d9fa0ef36cfdb700f360fbef7b03d62568886d57fbcc818f2153)
(k 7 10 0x30c0fc123c875b248aff16e54b744e703fb6e2d968280fead8b65a5e80f03ce05b7a0ef616b1eb32de079c0705bda7fcfc2d04ca62d27d85a53811ee540a2e96a52b398ea69f903a3683b30cfb6716bdde8b9b216967027bbd1ec4704766d4ed1e529cebfb0533))
(br 73
(k 7 11 0x8f199033e21d9fa9519b38f65a1ded4336717414f3c0dbc68a68f0b6546619c686627369a62eb4ca704110af9ca60e528586e0244e946ef61411013235326c14cbf23fb5e9b96938052b63fb2dc11b4ee16e608bd929661107eb6b3e71b4b4b33844b06598d866250b5305)
(k 7 12 0x9ce43c7709b981e2715848ef8a66a670a73883e7811b83cff448103f66e1cc7777dfba9d824a2556c5b1ccd4ce163407b686a369285a7e0ff1b2db1a29a0403edc3faee54a357fe56299982803ad93ff863b06c04b6a7fd7413829070984d5dc12b8f198131683fc67a30a092b6271066e1ac3ff037a564a01fd03fa36b65633056f))))
(br 105
(br 107
(br 153
(k 6 9 0xab1b02e845ed40cb23835a539481d1f1b990263653d09582fedfc1fd2115653171fd83b06c24821fc7f62fbaa1b505)
(k 7 11 0x16a4e168263fb338db6b7a012b69127250db574206eac4bf4757f2368ed9c7c911b46d2b1b45e840b812ba1fb018fa487606c24761ddeee8764e1db6b28a609da81601613c64d1b02c172d4a4158e83f653091bdded14c0eae95a9a559247c6d6c4d156120277534961f1b6d05))
(k 6 8 0xb09538720b82a98928f0ac2b05116d6934e538107c250736aca5a85c154d14dd368b513ec5f61f0502fb17b6afe1b6d4744cac0497e54202684fc26cd8091f2967495d))
(br 141
(br 89
(k 7 12 0x1826e7f03c222a86a3a03879b8d816058440d9a9bfb83b37856d06c3130c1ed21605816ffb698361a7b42c7f61062e1a42cced441ef8d5fddf61546d0626c9cd55ffee106d216a20242c5503c246c2735850edb527398231fe93e5a37c6b036a5f9c153)
(br 77
(k 7 10 0x1c7203a96c463f3962d3112d06c01c2f9db5240b0cfdd74e8ad8107e8f34dd026cc660ff1b0998d9d1338f6a2d48cce3309374239d264ceb61c870d80791fb83836b30b6d3700e1e07f81bb53f01f1ace332b51a02c255a8bb51753)
(k 7 11 0x4d02d821204878122347f660587fa670e1242db6acdc0ccfc730bb3bf8950f0ccde3419e15866a05f4d0637e04d704173b4cc2ed54c7f02db40586d3ff952d06ace2e848730fd8fe48d0161b764166ace3fd1d1672a0dfb812922486a0b671fed58126d15609491b0f371f)))
(br 93
(k 7 11 0x12874088c2e0b41fa8d01e50f3a49f95895810b843adca83636de91968293686c3fa0a947e8dd2b9cb525547f0551b5b2d0b412b6a1c1fa460ff204bf97ff4609416c1f6128a1e3f87ec9f692026846d1b78cb4488dce8b9b85a671325a2741635540b2641d0a40aaa8e121a82db4568a56727ea84ac3f568281d77738701d27ecc8ac9d051b3733)
(k 7 10 0x1c9ce53254a71b0a14f745348c28289153a106c0653074a605c74a67f1a083227e074ffa4152ee8285326bb840e0a98534f23426e06cdc0d9b812df5882c5ed45301c53c1b114c2e3c0469c0e089ad881fd0fec478d39009a72911c091ad3c886bbe6f320beca1294a53fe84cad055ffb02a61fd2dd3a09fa22373f0467fd40a9c68151329e543729bb8a715a5b50555))))))
(br 132
(br 148
(br 137
(br 93
(k 6 10 0x3506af207f681591d497e4352be4261d8aea6f4133d270d25a03c2e2bbd2325525ec34cb8d4221687be86b0883ca44d355b)
(br 117
(k 4 6 0x99d8d34a1842314d58988811ab37)
(br 165
(k 6 7 0x16c7fa02786de56479be350d4adbc9c47959be34c7a7e485305242634c7f49821a5248f2be106e2ff852717)
(k 7 10 0x3f378922fd206e43298b97e49c15d58ce410444c5c9714a4626c7b39ce1141610a609f49ec5c947b0881e19facf1ec21cf1e9f93d85a3db3f48baade8d25b082b7362d948138f24e180ff479be1c6f2516c46c31862e07bdabf4132496c1fe0e76720b0ad9ee69138f55155d21a4b41fe2b16c09c7e194a95236185d1))))
(k 7 12 0x56491f6100fb76a4b2809b095807e6c8c4d2905b0a48136110c79232d1541f61494b4701e9223ca4738bfe14c34923c2ad763c927ede5604e7ede5a7a12416c1f2d60fd6eacf4ac4f650dc2305c3cb5f61c0dcacf4268d57b0a37cae8405d0a4b082e1862c8b17b11a4c3490f6553))
(br 142
(k 7 10 0x79370253c3c87f5b0fb9aa729b48296a885b28f399aa704f9a5a8704d7aa111d0e3e920f8121d298b828260123ff2709e3f72e1ce37e91721c3fb1b93e19eb79586e959a856159abd81749144af9c41a28a2ab4a1384951090a30663aa855c1092aaa2134afe098232b790d4d6961a8cd2b3ccb856a2128e6f84edf490b72ba2650d3da09357e68b5b055361)
(br 160
(br 82
(k 7 9 0x1f42fb0a6424e166ac7c7d3111264fe31e6c24e6bd81fe511090f22208e1ac8ca13b580b16a6c200ac2120fac80bf6ac7c1ba13ca3ec222015854c25daca64e12fca12c20256c0927ab6f2b)
(br 76
(k 6 11 0xa7a106e7706eaf929de8260a1b9e8bac8816b14c816b2705fa34cbb7c1356de52856de535103f619e95fc2ad28480a2b61ac80f6b5361)
(br 64
(k 7 10 0x1ac0b21ef6536b4881e22cb88a5509a5612dc1fa137c1862f0d3fa62d5a691675a04bfe0df21217970875b079be6adac0dd649e44ac2c61ca643cb84958c38dea62fd14b589217e855e555a294c329b914615509a551)
(k 7 10 0x31c0bd5ac81ba18b47cc47f04416828f8488f4316b0d6584558443dccd2848930ea224942118d68e249e8fa1830cf47fa3a26d5824974247dadbc0f84b085e816a46b5b130b67a6e139ec4d5b1f592b))))
(br 166
(k 6 11 0x4f05a7a52049432917f8df6f0676fc33514bf82c50a9b2fc90a3a215959f0cd54c3b11876558bf504168f948de2919c552c45fa821f35c35961)
(br 172
(k 7 10 0xa6848f0b6462eb2138072ede2080b8661ad8912309b091be5cef0c4d842b3c892051e46f37c91905a5443e89e3e29988884208ac90ec34bb787caca90f2b2075e59fe823491e051300a56b6488270931f9437c81387cc2a588bc918720c50d6c39c3fa56266887fa07ecd2b203f68239c779c36135)
(k 7 11 0x3e0f5ce53270264e0fad8a913bd16d26adbcac0f84dbc52015bc1324a673424b116282135bc7d6c20bdb9c4d6418c280fd91f3685b18b53612a58e153629907d96cc76ffabfc07ede4a7b114f1ff9947d83e8e976ac09bca5f9853d4d8812248ffd32539bff62262985ff095b04c1fb799b11))))))
(br 134
(br 142
(br 108
(k 7 12 0xb720cb8835a052cb43261645fe471be8e5214d140173d152d8fe7b48e6f5a1ce33175903d1d57ebecda6837c231fca990b28213f16c56c325593083d0f47fa0f45c1323b51d059b313ab7d83)
(k 7 12 0x7ca5c2aac869a57dab14aaa7d8f000cf5bd166e9a23cafd53aa8de6f4b862e662ae94ee03e5943b5969425aaaacde509dacaa605b85875515fe8b4bbf86c20dc7c286de4c330dcf4d41ea689aba2e1a8fb78771fd9158414a2e47b7dec28ee4a02985709ab7aace12e8ab4d37173d0134b559a956e74d1f592b))
(br 82
(br 98
(k 6 10 0x7d5d1e5b2962ac98b655986961fb14c1c8fb22a9c34bbf3cf66645b0ec2c9df9891339bd90fb362d966ad278226155641be18c5f43c87fd361caf2131f4b6147)
(br 113
(k 6 10 0xb11ce1a59ca97092c4730e1ae763eb203b238b4702661c59cc39679c470ee1c0908ba30eb639027a230cec7d65bc429c9642ce8a84619cb2b381db10854dc3398b53)
(k 7 10 0xaa258aa1da79912de4dc0866d5542a61e5224214d6c0f7044d643d3703d273791012aa44d64569494f526f8356de561d95415b3b78873312c0ee0d5bc812c3f6cf1aba0b23fd1d05913c1ab2b371f)))
(br 76
(k 7 12 0x479365b588b8b2013595583e63d6d62c21baccb3b107ddff747adb98309887ed263988ac2195ccdcfbee309daa21b9f5cd6c3eb9986c454a730d640ce44dfdc5993174519b0b25651308bf412b6059c3173718d8e080dc745ce6b2086823be18265b23737d02c9dbdaa8c33b7d6147)
(br 70
(br 160
(k 6 11 0x159756c1f5ebb445922de093d2469ccc5ea1a38660acf50d6cdc05cde44614553be8ba5f92786226137c77528b9991a3d17a4a489e898ab9114ab6bf4d1f2b59)
(k 7 11 0x6e3e966349130d2d0ea71e786b2663e83eb2c2308968e24c843e244fc79c8a5be9e8c30e0cfcc26b22209a866e1f3094e04c753c9304c663a6e617d730de5d5b045225124cdf277f86f3321ad83d30d6c0fda8a1a39b81121309c922488882208da8474b53e18b837175d0660fe51f29a48888061d93737d15))
(k 7 12 0x22a44129312286930e7669149bea38733704d84e44eb290cc3622a853a6c3fa41439991a85244138641431544dc88e9cd94dc399b94e1e93f6144e8dce42687b226e3b861ccdd05f4158c208aaa089126a29547d641f08be8a7091c5a747c94f3666294a5ed1bcb1a51d13667162f8628865f7339914e8648b78b66f094ab1f77592b37c1ad)))))
(br 135
(br 117
(br 107
(br 148
(k 6 10 0x1d24556fc558ffcb43d03023552d2c55604b1ff9691aae19d81e8ffc87b11d01b992214fb3235a539a87a1ee1a150e3fd0469f5614e17fcd85a372a5f936539a8ffc8d54950399)
(k 7 11 0x43ac40d8b81e1888bfd9043b20d79a5a461608c2c4aec891173d0308c913dbf20ec70c1f88e8c2508c9c84230f47407ea2815950852d229f91717d97eb18d73156214a89995c32d0142c2d1551))
(k 7 10 0x11838b8038e8b888230b888538b83881937308c618a8879511838b888e968251b14e1b1683d28bf58e180e0d9ff4bf58e1c68e62d57f62fd1cc4c7b855031fc9e8079b1ad3e19688908960d8564c2ad0c420f4a1154f3629efca41705c17ab991b114f))
(br 93
(k 7 10 0x2280a199a96832b98281ac95cc14d53c144b414510360b1a925899aa84605b0cb18d4902c049b4942893ed152401fe92e624a8a345c144916efc46c2d8a18177311e64990280ea3ccabf644ca03fc1b51a53337)
(br 89
(k 7 12 0x1cc02928885fc2b986e4c3686dcc3c512fc0e7a58892a24c83c69b80d9fc981ba52c4fcdc390d417a5489b9e83505d8817d9b818283d8b86e542900ba73d172640a374a4080a265394f4a5301ca72901c6a28a38d9be1c8aa998160f0d47a23148119bb9858310f1b2fc5fb985ac4150f57e80b7303b3f47f20dc6c234defd62e70a1e8c3b1038e616a60d4350b736df765)
(k 4 4 0xb12c70c3758838a68733))))
(br 137
(br 148
(k 7 10 0x5b24a682e1356ca5ac2d949d8b6609e9562347b82d64a344fa1aca41f6b623f449c13d9526c213508d0e2576504ec01f9bdc61d16b797b214aa0d614aaf291036162486d17816b25530858d05b98f223482b67985124792e859e8b87e1d8baa81714a68fe0fe97ed9953b1fe7)
(br 143
(k 7 10 0x6c06a7b56731fc107c0fa1cd41f1b47094351fc17906b29f98d8736b0d6522adccd47f05b419fab3174702f7f8211fe6d22f59a0fefba3d1c3d0f41fdf701fd170fdee0bb87a1eb48091f1ff51c3dc1790b)
(k 7 10 0x79352fcf236608363e06adb823b91f82f216042d6f20f836f28e24dac73cadf8216b0fbce0c681fbf092eebf0bc3731e41f2ff88302076462087c6de51c79c11a4793b8d1fd7e0bc3304d2148d5043c9cc6c7c07f26f6ee160f961)))
(br 113
(k 6 9 0x269487531aca633a2e9400aeed6f65222c8a09a519c916b5383c106b870558d6b6d7b20d4c1c36c9836d5b58056d937b24c2cda5960d4c299822ff83498b14947a50b)
(k 7 11 0x358092ff8356126d0b1cc22a485cdc6c6d0834a139b8d8da1ba3d082aca516254ac01fe0fb998d1d371b1f433b4370dc84219b8fcc966398f8733721f300b7b54e0da41662ea7076216086212a9b8da1cad48a0c0da4aa81b6b1ff4854c1d941db693c4210bd8210b1b41c048ad1795219686bad1aeacc309991b377d))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch1108 : ClosedState 0 238 (0x100c000000000000000000000000000, 0x920f2410482000000000000000000000000) :=
(br 135
(br 73
(br 117
(br 119
(k 7 11 0x19028b4b5312d40cc7ac94e0a3a34c313583f5142c8b48c74bc3100fd23b7210199f13e32b107da18199514e32b11583ec195b1679ad1098498b883a065c50c0a025c4c5040963f8a1210c1fa29c66d5c4024652c4be1215f)
(k 7 12 0x1f5442299f03c19a74d02dc5215f16a2bb08389497ed4577f21190e209b84857cb5308be43ee5a2f9ad4e01f9b5576306b27b7032ae3a09833c2be42b2461587315da8fe43a61186c4269897cb71c0dd68249658a685e338852c9a73e515c73b10576a3a0f03fab97f2b0c18617f0fe62052b1315))
(br 137
(br 169
(k 7 10 0x53b72f85a212fde815afa9821191244c412f96de92857130c82bf7cc8fee5a7a2b853df41a894e572b0842518d5d4dcc0421fd256b13d4c1c147f5b81949532fb28cd2b09e3a0752ce76a04d2c3d8c148e9080e098ead4456ba71f)
(k 7 10 0x2983f29f4540af832130af631e0fa288a815f0327a1146525ed0c26ea8ca09a3a8fdd58b1b2133330e3c381597ef54b721084c7e64f82fb7b1a43f200d5e3c7b07e51e7f901337fc86ae1f947f9a78cd45c78cd199f6d05))
(br 101
(k 7 12 0xa054260326a7e41501936540da6828832f0c4310fc8620a2a6deb2c48bc90b416043c07e49c53e3948a53140807da388fd33c3ca815240ac6c4cb10c362a21b8315630656fcc0853311961c098aa187e429988ce1a4751fb0f2a08bed01c1856262a6d050d)
(br 113
(k 7 11 0xc654052e245953112dd645231150c941ec8c3f2728a6540032b1595311c44945232192e8814c3f4c43da7e43f20c6dfa0bc54061f94503a46310e263d607e4867298a29281c68d14bf211845a50198ca8c70c91806d17f1687e784f44a90843457165)
(k 7 12 0x2d47a052b015240fc817f753f2e10fc9e8620a06418e6a3cae540639a572a4a3d074be0a86199fc5a0c58ce5351cc347f16a7e654311682b2908af8105f98107e55c10b1d289f913e04af45650321f915e5f949023c78a9a2461f92b430453dd7a496a29456bc150547484b4cd14f9a465633424af0e8d819d3a74f051f)))))
(br 91
(br 93
(k 7 12 0x3523256b0d44a3ec28481ac284a782514b58fa3ea7811e682958bf9315368e29c8df56424745d88b46332b0d42f81056bb43454904f850fc8da8614e9bb246b2ce0c427d91a48cc490194ff8330fd1462fbbd494503c53919a80653fe926d25054398bedb61fa1b4f317da491a2dda1814e0fd09232d06b2345497d71)
(br 117
(k 7 10 0x961254c4d91909384611ac93c16502251fcdb84f06a65b9366229cd49c85cc029232119b5042622c54e32869e0961263a9c945e41873a725810756a1921232d3844e06514bc21b44572889632468a83812c407c944624f8cb6b1c1929c69190ff8a7533586226d0c1f6327fb23254971)
(k 7 11 0x9fa30a0575a01fa972e8a4ae20232b25275905925046b27a561064c13ac8ca0bec9235a39185417db6a59ab9812a73844b353d0322fd81987f59b767b0a1c8f4c71fd92a1893190afb25ddb6835bb09657121)))
(br 79
(br 113
(br 151
(k 6 8 0x322383e968b27064461658c591f16446fafeae08adfb313575c0c2d2048a3e4aea87fb17d15)
(br 181
(k 6 10 0xfa0b3c2c60efe7a3899809acab8263316a785d9fdc71cc32d1523022a3e3dd81062b761f903ed16c50c1b1fc7fb11fd2a5a7fb1fc7a2eddf62fb2c5f70c4522caebb22b198eb17db531)
(k 7 10 0x1ab16661a9187d9500cf4c44f430470f619762a0f83ed2c21a280cc715251638611878555c4c239622a7a2785458a3e4f4c4bb0c89e5a18cb47dc7152301ef1d788464151e8c44b0566c15479fb143cd)))
(br 93
(k 7 11 0x31062427a1fc84190fed6a9e46fa11e2d4f23054af2d6a978632d23c5a3a420a03ff07ff5ffc57489821f38ac626ae04d2998191d1c4840a82aefb87ead45882aefb87e9636ae20aea811988151feb8e682b1e43768612819f08e9fd1e8718c3a47a791a384d077955cd452826ae3a1623aaf1e7b4359)
(k 7 11 0x278af278dac80a8d896e20c46f64cc1c6d464b28616471133311f76867a1989f6198d8290807fb38237101531197f210158e21d8838c86d4c4cd1c7656212dc69d0c653c439381921a78dacbe80e2c90c9c2683e410c9c3933b5064d20990988a8d8fa26a6c1b633303fb3e8c86d0fbb4371d5)))
(br 145
(br 67
(br 93
(k 6 10 0x56c42bd88555e12d1c157361bb0db3e11b1d5d6411ab817da3a3c73cd15d1e262a5612cd6e214d7871148bf1c47898a87309b0862ce0657f2bb712317d814510c7344a656d49)
(k 7 12 0x25350da4ad606b4b52d1ee8578cac6f614150e8921fdde858dd83ed3d94c7056c41b47f61adb68c2583e493472907d8476d39492518425a78974e32254629f620a93cac4f09cda1cefc080f904b07e9380f953949369a0fb08eda724a92fae20dfd2527c99262793a8824bea784f27590549e5636278f425918acdf0320fd1882a0fb6fa5a7be8391fd823570a9587f90ac1f6314925712f))
(br 55
(k 6 10 0x3a06cc4941c938458ca48e43a365e30a3c492783202a4f79883261af40a9272420152404d5d6456054ae3c747c1ad247c1f0d6960925617b)
(br 61
(k 7 12 0x27ef0e978368f09dc6620553e31bb17a8e32724208eec1355f154a0138a13398a8a4a73be5343f23a3e0f80935617b0cc1527d884210a3ecda0a49e420a47f6c32609f633e2798be8c87a08f34261eb7ecff209989582115278653331c543207b9a2b633e07f79a6531bb71)
(k 7 11 0xd53573461652106cbc58b0aec563e009491f2518c3e5e30d78360d9284e43c6620d8364a138d5bb248d97892056a909c8590d6964ac2338fbd85620c264211c86ec560ad887807cb08265613c7f695b10e43ff0e42fb04db5852408faba22a0cca2057355d1f66d9f354ca6376c602584bb1f3571))))
(br 67
(br 157
(k 5 8 0x81732046c0ad646cbc151189a1375cff2269aac846056d41f61355a7f91aac8e84915af1f)
(br 163
(br 113
(k 7 11 0x8327dd19aef90a1a3bc6c941295829256b2144a6af61da23e53512407296b1f1ac32d1d2b7c09827d91a4d180c31dbf66b4b291f29468a48196a1537c0f14031acdfb02647d6934618e1ffe1092cd150da9232dfb292571046fa3d214837d951f42977c382a06961ec5815e8818b60329124fad10ad6c490fe9fdd103e5252f)
(k 6 12 0x17638846ce9200ade9fe8d259c3f99cac39d8c4b6b274f2f0236b252141fa34c969e15ad877e80aa5abfc4ed439c9744b52349272f08fd7f3453d9dc413b881fa06d268c4f67537d))
(k 6 10 0x11f5874ff208fac2ba7cbfa3a8eb23e07d64f507f98127537d15a15831f4b185353d815a31ca140abfb2b8852850feae09ffd13457f2fe1d4b7d2f0159f1d3882a01d18d33e497f1f61)))
(k 7 12 0xd51ea69b3868f80eb0be8573462d87541d1f2f0537d2d05a1a8e8fac8673d0656a6659d503e2f389fe40b5f4bce2638f918031fdbdb081a90b980cebc575429c3f23fcd68662a7788315e331211b06ab210bd4c434c27ac21af0c45910ebf795fea5a62a94152d0fa3fcd689e6a09934543f23a7b1f0585))))))
(br 132
(br 123
(br 149
(br 145
(k 6 9 0x30fc2551fae5ea12b10b7906127422f3f1fd9067bb5992831ff5ef9a563ba3c8349e69061fb2157)
(k 7 12 0x11c6a421bcfe42453109e3e15b782806d1ca8a74f231ae2feb1b1c565e01937545763895238c95b7c3992a7192a72fe8295a03b5d5a468e15c240543b19a9ae530512f2b6b1081a4bd6848217719aae0a17fcaeb6c6378824595116b40d0ae07d9ca3c0286ca97893576fd73fd129ca6035263fb379f872572131a1))
(k 7 13 0xae86b401c38b85a8731c16b778e9f0e0850463638b968be6a97d431e1a8d57a968645c6b064857f3435eac39591b782dda8ae46560afa1b52b0d4175b2d4f02fda87734acbb02f7a232d0642d8bda95a7b780adbc5c8f54141f07c74420e83ea1b516dacac1f8943e478bed603a12b7743))
(br 143
(br 93
(br 116
(k 6 10 0x908626960bde42ecbfe0f95bad08b4325270253661a58b75a0618a1c025785c153c2d848357105ff1d01849ad0d7c458d53fa4b06b83e56d3fac64286a2e3f94d)
(br 156
(k 6 9 0x190c5764907c8b6061a1e8320642735167fd06fbb05219241f261a2c0d2c47092fa11f62e5f09cd25c7906734270c0d78a1fc97fca41a0bfe65ff095be7)
(k 7 11 0x2487a5fa207b8651470055ae7570135a0d5b8703ff190460f973a382383e4d4470ca8e888e67c80d0252d44ad18a0907c86ad9fe40135ab60f935876b0be122d8be123d25c5f09194916c4ba3f45c2d9f9482e5f0987a502408c1f28e005f4cf900a5fde70460a0f957ad35c62470d0344b12d5aafb67c82b82a78aff014095bad0b4868e460f900a07cab864c55be76b08fce7d05ff095ba5cd)))
(br 73
(br 117
(k 6 8 0x1ce26830c4ae52345dc1dc74d03213972b81fdb97a861c7ac78af0e16a2ff57032bff026d7acc744132d70c19619fcc41957054f)
(k 7 10 0x21c17ab8af0e094326bdf234908cf33b818d69a0a1885dbd189e85330cafce4ff3050be3213f2123597c786aa7e424d52fcd0d7d6672df561c8dbc0917c927a0e887bd1e9fb7873d198f1fd2ff8ee52116f5ce6b23a10068baa5a8ded604c7ff16018b74e0af7a07bf8e1bf7b6a6b232f43))
(br 63
(br 145
(k 6 9 0x5de891e3ff23caf7a5e508f582238a15f24e1ad99aaf8e6a8572fc9837a5e1241f28e6aa861cf73d23182cf90f723fcbfe97c11451c940308f2f2fec19eed61c60cdf41e48452f93cd5701)
(k 7 11 0x11811aba4c38be43d098e7a0430a255f0d65f4246de05745ad6b9be1c390d66a8a87093570fff7c4907fae32a219aae92c135d125ced5b057ed5b669a8473fea898d080845571e85749509883d03fcbc39c0f907d8027fd5749877d))
(k 7 11 0x43c123976017355c0fa96d6928e0f912417fab94a8e7fd0a10d0bd43bf9aa517cdff6091dac642b46a8a1ac387abd11494c6840928f5b0faa2489f42fa0bd5c9a004bc0c778a49a5e095ddce4d7d4525d8a14e4adf777394d087bd5001cd5719a3f9e1145ac49a4cb97d183d2f03fee9a15f4371))))
(br 141
(k 7 11 0x497727b0d163200824812421f91240921235f19064492f88449a1ef2181cabe387d2319c331712955a56832e114f36049add8e28a5f912e8b71114240fda9cd51fe4e6194209190d1f21c9217d4cb407fd3fc8bfb0eae020afafa228524c4115dfb7a3f9260449d517023c10ce1f93fea49022ec9cff205215f1951)
(br 119
(k 7 10 0x248920e0b8c8054904be8d0a4a88492d1f6f01c23511424e2f8fa4809124147c65f61c344bfac60c684a157490238c8621fba14997018aba4d0b899a1887ec15cbfb0e17f7358c03f6f65d98d0a480931a71f01)
(k 7 11 0xf98ee29211944b43f8964187ecc4228be1d244129cf939dec7057cd0fc3f6c73102be6a498a2a18869f10ca4434d41710c4eb18862fe8a1fe1c0fd82fe78757043093f105c67c9c35a97345b15f379c2bad8574b510fd948521fc80fd948ae8b8a354d1f01)))))
(br 134
(br 108
(br 145
(br 162
(k 7 12 0x11e0c2ba08060ffecb1847da085f4e1b5bfef31b48e1ff2915c67c87fe24804ffa8f066f919bca26d385212af817c4acf9ab2af063f9003e4ff68e1a135b430b843a1fd07fe2fe91a3e690e6d0c6c28bb23898c634da7c510ec20ad249468a49427d1fe89f7d308422bf30cf96303e51f149f07fdf323a492e68035ff8064b2a2cab83fd81f2da15c0459614777df)
(k 7 12 0x9239092563fdbba38b1185b764ad03e40d17c98822f634705ec6ae1b7649f248019f249e83abd4f925dd1c11ec41f216484012f6357dfcd0492949e687f216924060c292ee394712692ae1655ec77f0c17f40097e6ab90620f94bfa0c69bbe8305f614115cbf97351c49439b40055df4bc7100d3d1766cc62acd1c4759c1887cf9d3830aeddd1d6257cd15))
(br 151
(k 7 9 0x428d2ca42804bc2d958a67165a1164591d388ca5916a669ec63e328b65925c340d5de50bc5d83284354c650d39e0a87cdfc965457109e5e411249fbe62883bed21889fae175b04f1317b36361)
(br 91
(k 7 10 0x6f84195a2b084b83192c2e2248bca70b63f907cc1a9be829a11857426a0d4df45327aed6a0c9dfa153490cd628ab7dc58515943edb84a7d830b4c3b11f4ce7c1f2b80f96d07a8e5ab12cc4c8c17096a60b52d9e7e5e2b906268a0332d1fca9be8df2f93d159)
(br 163
(k 7 10 0xbc570aa582b80be9c8c39e308922d1f49d945c178c2e238a9be83e3944cbc2f16aceee2b8a92a2d8bfc4df4ac33a98e2c2ca8a5780d6fa2a782f61093b2a6fa0e4268a30b9c0d6fa9be958cc2e97a9d9e025d804da0a72f1ff131bea6455765a1)
(k 7 10 0xcf216516c5a043bf876204fd93b197accb626b20c7a2016108e15017d04f00be9c8c39e46821985c3914d4ecf014733c0d130028f4e678c28bca2a2380219b28acf8df6b8d2152b0137d9465450cc10e780813cf650d05fce388456738958df0d39537dd1a1)))))
(br 123
(br 151
(k 6 10 0x1ec9a4014711c831be40d355b0308698f344c0f77c7fe3087a039a8f2e8ff07f216c4c1f6aabfc832bfc8d845095fec2660f9126de65006972087d144b3504b083e56cb92e610dd5c3)
(br 91
(k 6 8 0x56284453d396104b21853968437f8c864ccc533b52642049861cabc196a26c2ca03e466d7707fecd0b67a23926a777a216c7fa5723131943d32cf92653d13359)
(br 163
(k 6 11 0x1745e2566c09cadad0b083d6115c830037fff59fc37545c14d8f54c342660b914610150fd87f4617f173fc86616f6866af86ca03faae47d08eb2f03fa4b614501)
(br 169
(k 7 12 0x1f2bff0c591bc35b55b80ab83e6f04d865c57127ca29d1f69b6314f2ec32b8a8612b2dc051f84610254c631516e028fae4d9349722d3d69264fe824570fa5d8c61e535a10fe2a3f8985ae696c5ae6ab89ac82da39daae1377d060f9772b0a6de03e49a9f592d08407fefe0fd898ae0f96304209ea8e87f13530d3317)
(k 6 10 0xc27e6659d10fcf47708ec27a0ab29aa309bf26a2b8a998379c9e8a6bb651aa0610a98030fc80d03e1613314e5ff166eff669bfe47fcb8064d1cadf8f935701d1a1)))))
(br 113
(br 168
(br 76
(k 7 10 0x5627c2bfd17456504279590407d81783edf4e45d52b2829beae8b65e568a622c87e593d0c91fd8968a22a7f45357f9cbe87a594fb44df3445feedc30f445533fcb2af86317fddcc330d5fa7a6199a5b07cac8b61ec45231497f745b208b93beb305fdc909cd4743)
(k 6 10 0x31ab4117456c0905b4307cefacf379463026940c4ac57944c0e5170ca55b0302ff03f6d258e683e40bff7c2a18c24b10bcf6c7bf9a8e79b94158b97f342b15134b))
(br 178
(k 7 11 0x1fd5b5dac4248ae1c2b2181ae7cd77031430fd80d73aff7340fdb977ce41a93fbcab68e5890e05624a1beefbb821beef9ca3a581f574963f9cd07f2b64088a25cbe4a387d8e896ce588fe433af9fef822abe7346f90fe40351d6cd53fb0611cb65616c5b5d11fe5b453d4303)
(br 188
(k 7 11 0x871ca139210fbed2134b0c50e2ca1c182cf973428734c50e726689e488f90ffc0c330661fb0ff83ba3e68668769df3344d2e5c2fc1886820ac4c354b1f06f5941d51dc774310ce456faaff)
(k 7 12 0x9abe47f209a0c728687fcd4a100682734acc44c2c5150e2ff2c507da0ac5c24959889a3fcbfe0639a2a334ac05e3ffcde53907fe0acf443158c4e7366d1c390300bcacc58f342bff34344c72d98284379e6c599dc496d43284e42b3b85ec5599ce4f2e6966071fb03de5472cd1f20e77c7fe02b3139082e12f90fb59e4f29ea38b3e50366c96279a8ff97))))
(br 143
(br 73
(k 7 11 0x20c9a3f920c9a6a608622609b7fcbfe04cada75b20c9a3f9134d40ea79bcbfe0997fe1f56dfcbeaff07c9be1537cee8e0fbda47830cf6a53a70ba8606b7862588ff618184703e53155ac119d383d063cadff03e7344e5c5909b43a22546689dabe9889a6ac1918494711fca00d251f065fd52847b5cd4357)
(br 93
(k 7 9 0xf4e77d0bc972955d9c040aaffc259acb8198e86eb89a131ea2c382bf2a394a9a179dfea50300c5e23854d407cb0d369d0c22f2833ed87d81aa7f7953472ab53fa0497fc45336b65e9e8412c257425849a90e2694a06a743455f)
(br 83
(k 6 9 0x530bcf49519ca692fa872f896090069512a2ea812a709e3ae70ae8e028afa00397473d1744ab64189301cd572f431bee71169724df73a966c00efc98a603a7a1)
(k 7 10 0x6f0bf561c25c4a8e7a3783fe5ff88e2ff92ad85e3d845478f2fea944924c17c1a380e6aba184a3453f64b10c95642ce88f4841a896f4df04cd4f5bd7c37a966c29d6c6f3507c86b869fd29ced017397fc13718023909928932f6f970868a1be422f2f597893df5357a1))))
(br 93
(k 6 9 0x2194e0d01f2c69e0980e8b9ad3b286a798b607c89c3ac8924b8092a9e0932e7f903f786ca62134c424805350c1fc559a26599667a9aca134746689918cd5d80f90fe46ab38f4d435957)
(k 7 11 0x29f547d4f430a70614e0fb4571303f250bfa5e9d944d25c137f8714c1fc87412fabeb25080ff119242484b4d1fc87edce86012ae8219c272f3fc807dabc7a280be87204be813c1aba5d14932efb41cbe87ef0d942114e6fc9d0b294e50bf942099e94d5c1ff8fe1fb1068165535f7d3371))))))
(br 137
(br 123
(br 145
(br 89
(k 7 10 0x3f1a31e17d827c1a3b7ee1427a3c7b0a1f90f40200cdfe2efff00c1d9f00c5c940c9e85fd8bec048f0bec230fca7e1483399dc1f9064473e2e1dcd603f707ec320fc5f68f01415727cda3d06a0f23851dc816b255f)
(br 93
(k 7 10 0x4b417715a9c1317e9dac4d15c265f900ff8ea0829268ebad16d42680fac26e68ed6802d722806a70770357f83e504fd8c01f9af4472691ededa15a9a01b5eb801f0a6806d68a01f3b21351fbbd3f003bdd9b54177af)
(br 81
(k 6 10 0x9e6300bf591a789ec65e816cfa0b693e9e7fa25ea7c0647f73eda27c7f61ac645b7a464a798f78f16e7db4145b11cb423968d9030065a8e5fd630b62fba701)
(k 7 14 0x27d3cfc01d708e029f16abc27f44940a0f915d183d15ddd3e3ba4c1f27e07e9eae11c36571fe92ca25fd17b0a0d9289e0a0f96305e8192bbd7a090a3b9faf85600e2c4602a7b188b5e1fa9c03095be961f8571347d89e8fca1b6307b461a91fb7a4faf411743f14b5af8b82f4fc95dc23f78a00a7b188597af416f))))
(br 91
(br 169
(k 6 10 0xf90981f0ff49e3f903f69c2404b4e3f901fb6e2e23cac07ed38fb588501fdc0532cfb4802abe68198512e895a982f532f56e532524c95533067d94274984127353d21)
(k 7 10 0x3f760b72133659f13e17db99821bb0a65e670a65d10fef2530f82bb7298b828bd53886ec428fccc2988614299092dde883c8dfe437642994ce7c24cfdfc09a7056d05c1cf842e424a048f8bd250fcf85ff0b88f914b594c61930577))
(br 157
(br 73
(k 7 10 0x38566ff919dc03c4d4fb203a9c8c15919dd5c7f29c767ca43f30c1d07c8685ddf01c3dad5e9a2fe5bab74f9ba0fd984d64fd15e53eedaa7cafd71f15d1e7f5b966b70f95fbb6a4788e7d0411b841f263534f)
(k 7 12 0x1d514cbc135b4025e8a27c5a7e6f07f5b63614113e4b1ccdf29a6f07d3c9f2693c4f6f450c29e27cf803e58c742163d3cef5ede821293c14934bc0427f080514269f9bc4f16a7cdec283a3ae29c6c5e1a58d34d514cbf447f91349e26b78de7f90da012fd145ad09a5e1f0b6c6af6f08cf50fa693cdf0a0f84f63614135))
(br 169
(k 7 11 0x5a087742dda8f96fc28e2787c0fcfb0eb83e0f8e8b527b1b0884d439e08e6320783863075385b073fc80e108d907636fc8427f9279f0340c8337bd6d69a355fc7900f9b51cf9420bf9389b183ddd1cc2da9eef28136312cd49c846adb8f59a8f0b54719d12b57063532f066f421650b609a701c26c6211f4f17)
(k 5 9 0x3b84f16c2de83858d1c2eee3e03fcb0a7b18841726d3cfc26cfdb4b744085e45fe773d)))))
(br 73
(br 91
(k 6 9 0x650b53fe0e729347c2cdde0c675127c6587073f1084709ab81f210eba263fab82359cfb283e48433d15c1c6b4d1dcb33d831caaff39f243d83132b)
(br 155
(k 5 6 0x2483a7b7f092963941d35b407c750ddc9f2684a7b4923)
(br 99
(k 4 5 0x1f4f04d4a0a26867b20bd2c4c4da587)
(k 7 11 0x28321fe41419437708c86561a58c532b8700ca1e2d78841987ed8e7c0521c9fa3d08d0e0cceedf9059f7f27c2577057497715e7c8c7700c9b3e0a29851d5218caa64fd33c387a2513d16252f12c4e15a68f80377d50fc8261347c5e0a3567c15f5f549fb0efe8a1fccc6ff8ee0fb01c0fb5280dfc140aef62c414f355dc774b8eeae3fd024afe62ef49e7707d8d697fb3463357f87b7))))
(br 113
(k 7 11 0x469f4383e860ee8f3e27a1a0847417f1af0e27daeba2b431bc770300dfc35b7b4a09681201826014f2f21cce2d417b13e46368327a131b582130fca181a8f9ec5ec63da985e1787c3f21abf89ef62fb0511c2fb328434f1309ef6005ecfa8eaf0e8a3b8128117bbdfc07499d233f788e07c81f260da42bc39b417c3a788e10c25f5dcfc830ffc573ba983e3d472b5f)
(br 93
(k 7 10 0x8f01cd442cb8fe70c7ab80f906514192d2fda38b5471a9186326c789e77d7874f682178bfe26f7a284f41229a828d68f2bc560bf27e6bd72096849772d4921f90928ea20993492568a86528123f8921ff0c8ee5626031ac1f9408c642377674d5f)
(k 7 11 0x4a2308e5e11d5df61cc109a181fb26c6b4b470bc2ff05fcad60e0bfa17f61cbe4c0067d1c24eb85e3fa0ab47dd747871fcda329f48d7c833064c17a297d1d0c9d44b723c7f9d75682b2f45354575689e332beb97c38b7331fcae0fa0ff1fcce7f851c3563c743ec38fb3e8e018af3e10db8b7475d043ba28b45649849454751431b)))))
(br 123
(br 149
(br 92
(k 6 10 0x21310c343ae01197ebc390d84690c7b40321ac2568f429e15841d721b081fb0c48682420bfc4fd7084c4860ac5fecd47a1572dc8617a2821d107ec1290b7e4252ff9a24361a16f)
(br 148
(k 6 8 0x21c232fef6b18c22ff4465ed250a1c8ade0dffad05f605fca7fd63d12fe822b5e1cff20142ff63397b744ed316957)
(k 7 11 0xc6109887eccd0125fd0a867942ecb6c621d11887ec10e8854d70a82feb1e882857d7007ed5d8f5f442b0e3183ed07f192181fd6698e4872f08c94a2a4786b19d1431ad060ffa2a1ff55f261caca51af94690fd8190fff941fb832d42b1c8547fe1cb482a5a8c872d33fd19a21e8f086963d767ce49180a685bd8ca17f033a2064ffb0e432b041d156d08821543219b47)))
(br 143
(k 7 13 0x5e1f0d28b429f0e17c774da4e8734b51697c0649e15c94735cbf2743a26a87c18cd7928e93a187354be519a4932fcd2843ed5876f2315c5715e4c5fe1be4c1dd5d84df060f919a4615ed0515c35ab98231abc183e416b42479a1ff43230906d60f957930330e1501f228e843e0fe8afa232466887fd1917a4a1fd774743)
(br 155
(k 6 10 0x3ac682318b9a20ac3827c2e89a2824a9745c8d84ca37854140fdb04230c983060f9007ce6e089e1fb9343)
(k 7 12 0x2f439840a6505697c8e1d840a650d30e003e6b4bf42470ec243b2a7dd803e4d2238761185a287053042853c3f657930874f930fec22183ed651432a68927420f9142af1fd86b13cef0600b460fb2fc99f8cd573451c47920f9611dc9311c3e7c0ff68e418ff2419fec1f3a2654f14250abf64c4fe883e4d147b5214319))))
(br 141
(k 7 9 0x10e648a4645f12446321fb21ccd5f0d2bfcb6221da45fe0c4645f1183127690c4660fb4530d976311908cbd3f88c643f6004c45f21cbe4f7aed579320cbd20fb5ac0c5a5ac6c5f1892420cfe47876217dfc9e4191b4a98bbc30bfaae1ac5c6f0bed2a3383698707)
(br 143
(k 7 11 0x43abb580cd0f2f695a048a55ad62853c5d17e68ba2f6be5124df4a0254507c2687946fa59b0c47d870123b83e5ad0d2d1c50b08539a1781b43ca09d0ec217c866f2300d0b5c984f4708e86420053c722385e0abec2395242e98a7be8865f0049c05176f83)
(br 119
(k 7 10 0xd1a1032fa620c4270ba4d082fca9f82747a1611ac4b27ec3327473941c491052e0df61c2f64c3f6689f41907c81b0c87ec61cd93c1284d11081f23217f35251d0c688c64c05fa30eae43b4838e150e88c7b4cd0c4fc0fa84c524cdb11ec8331694701)
(k 6 9 0x1fb1903f60736a3f198307c84d87edb64c4f8c8bf761dd7d251c490074909496d2461a52c69076d3911ead18838434947017d)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed1 : ClosedState 0 238 (0x100c000000000000000000000000000, 0x2072410482000000000000000000000000) :=
(br 127
(br 85
branch301
(br 94
branch354
branch433))
(br 136
(br 91
branch561
(br 94
(br 85
branch661
(br 79
branch699
branch737))
branch844))
(br 139
(br 94
branch938
branch1039)
branch1108)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed2 : ClosedState 0 238 (0x40184000010000000000000000000000, 0x10000431018012000000000000000000000000) :=
(br 127
(br 101
(br 154
(k 7 9 0x21b042b86df9782f1c98d98549e69a039e5f97966452fd660a726fd01482195d8b301cf16602007b4260a725608ecc010a1cd4f80d98497e37e8c40d189781a0b95f27a3940d99ffc1666fdb10d1820fda4988036cfcd1f6a1014d65)
(br 184
(k 7 10 0x74d4bc0c9d013352f034119435034d772749d0272e352f030b395488c8c137ed8afd94ffe1e86fda95f862898e3454bc092c88a937c89f254a7c949d3ffd988fb0df2136302427414dfe47d9a928a13951f763669a0204d3b7e1e9299e9db310ccfbf2fc7)
(k 7 11 0x5f8199f04c1404565493407ec657e7ff650972f3ff835255f80818065f97f22af8e0193a3881bb85fa3ec0b3a1c8bc114d033ff92216d342429157a408a727fb099be646fc315f86227678e8e1dc3272bf1524dcf2cc9a72021ffc317704da1cf0103035489359cffe048b109b32b4132206685340594b31280531869972ff8080213bf26acf3c04f3efc35032fc7c1)))
(br 95
(br 184
(br 129
(k 7 10 0x94689bfc1f647e8ce07f4978cdfa0975791034ed01a537edf8e948df8040c0c8a922d60b6af7e1bf6c4342478c74dfaeab8b38719016515ca5bf16c63c31761fd15253a4aa6700605c64792a285dad92afc5727cc18915523c8f07e91f5e307342a72d288f3f91e3259743)
(k 6 10 0x10c2fc0aa6809bf4564a66718840137ee784a3ffae881a12cd42508aa6831a5f0e853cb31e97a4be1a3f4129999d34bf0046467027ff65))
(br 154
(k 7 10 0x6fd1bec94069becaa209544a7ffb3084653ffd28ca1bf465250986fd0137d8ca32804df68f9450ca4a068cb634a12ae934650ad8c254959704e200976fd7f60ac37db29280d255d01a12b5b2d286337e9946f94d47cd0801c7158170cebcffe2e86fb250c66f94da1659f)
(br 160
(k 6 9 0x2c40494172e8892e5dbf1676220ecc04355996762ca0df63ffae81d492a3108a8f90104137d92956cc03208c47f01110e35510a29aa682ce54045b1aab9bec13404dfb9e1ffc6fb5dc7)
(k 7 9 0x337db1c4399a866fb451941d171949403211745d128bf52e7ff9f006c62688a5ca963dfd086fd1bec339be43927c9ffc37d806bf3ffa3ec5984cdf68a31e44314d246fc37d888c73ffd9c1806c508952c7bfa147))))
(br 96
(br 154
(k 6 10 0x5e0a798cc85962b0ffe097714f1ffc34bc13b19632e58b5807e9286d0b281c86a0a5462004848f94508441358012fe90a285e179ffc0097f4865fcc1bedc45e588bfa420a1586603426fd)
(br 160
(k 6 10 0xa10129a17210137e802ca04da10165790c43fdba404651befcefc95358549ffc6fba13130cff9336c4a15b0103)
(k 7 11 0xc65b2b89718c46b49a1fb15efc56cb8c626aa4df2b60095a1b7e061586fb9d0ffe37dbc838889bec253ff8187ff1becd2310df61bed1676fd1c330cc848621842033a0cd6c4f00d9b2819d08095821815b8df61bf4162426fd414e9beeec9d3289d332b9bec7406908b663ed01bff3)))
(k 7 11 0x6a19837db2b88a80220c0c6fd210e2aa278c101090df683424e99465b1275e57e7ffb301540d1e0cdf62060c6571014792778e0d54ffe06806023cbce748437d8c618c0e559c82018719bf6c407e60184f965c101a14d04d65a12740638a397e1c59f607e66fb5d11))))
(br 92
(br 98
(k 4 7 0x6fd2100b83f41737cf282ec66fb5d)
(br 108
(k 7 12 0x654f3649101becbfcec58ec66f95b06fb3309e029bed95c435a3942e935f98ad10869acad290fdba9d22937c8e210cdf66610bae28a80a197b40a5758865ed0abda0a22abac7a45407fe1537e909d4408c63e861d2839e9137ee381fe9318c79a57489bed1efc2feb4e26fb0bc631f4f0df6318fa082fad2135)
(k 7 9 0x6a638b620fcefcdf62e550ea157a454df6ba1d776c610cdf66618c8222f4e38244df3d28a10e468cdf77e3e2e8639c73a86037cc0f9df9bf486445f97e1537e9093c353181557fbd29147bfc71ff1)))
(br 87
(br 93
(br 62
(k 7 12 0xbf5337d8bf533ff80fdad878c8a84cd1c78e3ac400e39956fcc0301fbbbc7d9310728f902606b11c9a98f7e024229aa6818038e3c78c35e531c639be51f2356183f44d17eb2ade0837da041da0352335ba1512ef1c810354a326a7b4e5269d625a5c15b09b9f62ca2a274a3021b27352bfc702fda1a50669e7ff32c67c7f105)
(k 7 11 0x6a0903285448161ac40aca2c4558e789a84f650ce0b8fd20b95437d93d9c00b8e1ff3511fa6acdf37e31c4df15507583fe7202654d1ffcf511644df6a7ae2840d8e0d4643533c26c4e902fd4d3c85c256d940ce0433a1510071cc10b476f98098681237046796b61ff404ab866059f62ca2a5f8e54d6509e1255f539472b38bf6840119402c7cb810525))
(br 109
(k 6 9 0xe59406b28c7429e2fcdf22041fa122740cb92d276ed8ebc0302915b97505fc39bed440d65b1051135c9bec18cc4a1150d655b244c7718983381010c747910d3953)
(br 129
(k 7 11 0x12d81009670512d78250d12a31056765006c62e6bc636705a12e4bfa117e2e020aaa2bff3e90477f514d3a8262b8640475b9c12844f95f8228b957a55c65004d1b9810662fd58d09720bf436bc94554c752850eb602637cd598ea4753286395034d05014250b8aa635e0df3cb43e61554262018b612d7a854414094e6bd42ea8e03105af9d284bb050302f5ea175d911)
(k 7 12 0x1fa810959c28929358c04b37c3a231588a2b6221344ab6a60ee9a6205325e10109a22cf820941ac6f100d25635315008a680e08cef10cf67255315b10344d08b382867250556233ada689a1352a038222f15501a2af12f65))))
(br 82
(br 157
(br 101
(br 78
(k 7 11 0x35a1be5d427d8ab1a0278f7e335b6308137fd697e19972bcade3064fe349d08b5b8eb6136b40c94131026f97538d8a0ee492949920643fd81ff3edbfad37c8134bfd37ff1abed2e0dffc61d1df237c81e4928c7e30095460809556d8d9c1d4947fff30aa4a1dc7b3)
(br 84
(k 7 12 0x2f40806751d4d75b1d5678e0fb0c7a919b195f672bc60b5d40c7ea67c7d92b4b9c72107d801034e82b37fe3ca928ea2b01806b6408564a5880c3f60cd8206b75a0967c7512b3e3bb85657ba83af1b5d9c138f9e0c963e601f6f319588950d0cc7c3f62ac165)
(k 6 10 0x5f835026fd09466ca2a05bc65c92d693af533c08097e239297e1b8e4e84a7ff18f7ed70735a4a1a0075a420cf8cffeaf92f04305b3702ea01fb2e9bc7251953a7ffb3)))
(br 103
(k 7 9 0xb9af4d1344d655509d81250af33e32746fd38c0daf43254d1d472375d674af7192c89085f8a9bf4653ba695a250ca65cab1a6e38030a95a4dc743212f27465c08bf37ed68552509425945456833e3910332a784a17b958c7ab2d8c4a9a11efc55a3ecce4a1ffc71f)
(k 7 10 0x4f37d9280fd8a88beaca4e8542b93a4a4603021370422eb84245251911efc0fd8ad684a12b390e2fd9d3f8cbf1283421e06ac4b6618ebec7223a07fc2581096b46391413ff825411dc4eeb8d707eebc5aebc61c66f9ad252111)))
(br 162
(br 103
(k 7 12 0x13a0559d25ad09bafca5f857df192a758cbc2509a742a0943fe31c8e38fa184ea693cbc63204e6122983a251fdb2f1c318a85fa60e3a78fb2821a6bb831c89350f1c046252fe8fb28aea89d5cbb92ab9c70ad722a6fd)
(k 7 12 0x29886f56384a63811f14c244df37e0a928f87ff1223f65c119457545319eca3e8fb9f14c251f00d3a31c54af54e5388e657b1cc7770afd59d2ff1a68035391636fe8a60940d8e1298e047d1f7b2067e3ad37d8422231a44d7318fa98c50d0cac31504b5a0dc71f00463c791d545))
(br 152
(k 7 12 0xa62b0c41beeed53b2c10303e6fd1bec21b040c08a2813b2054bfa0a8ac7213e26fd238102290a68893a0547e5c0a8fa2ea8061bf4b42681847212a454dfa47e35a26837db8d9e9aa60065e86128ce2a6fdf109d2f3ff8cf1c9bf45756bcb30ffe863589e3e1147c4dd501c11aa4f8f868076cc34eb4d53059aba3ec2fb9f79ea8d6205347fc4bfa731565)
(br 166
(k 6 11 0x278206001cf4d4d9cc0c04f040cb6041bf7c44d531d756bc18c4d923ff0ff66bf298d36440ffcafd1fed1c3ff8987fb13f60ff8ff61597167aa1a1fbc7)
(k 7 12 0x54c3e463ba8ffccd3bfc7512a9d754d8ff8187503ffd6baa3e43f61dcdfa5a324e93a6fd188c71375bf0ca1fb22a7c815304a2f5987edda451678e659f1d6254d75d5103aa1884d725e04a1fb95098d510f4496e47c1373f11502523ec1f4578a68186acf8242b2e29813aa8a0af89bf42d0084dd529a3ec298033e2b2e0047d144ff1651344890f88eb4d48a98eb172464a9a91d575c1)))))
(br 77
(br 157
(br 101
(br 81
(k 6 9 0x5986563598a8469c8726fd1735baeee0bff5a1c5dfa43925f1075524bb88c7673b8e2ed673a7ff)
(k 7 11 0x862766f1c9d3ff9ae2071e74242331d0c71812509dc71fff8c63837c88c75d6b47ff811e35a4e9ffc8d78a192c8867c719c9f607ff9db32744fb490eaca86195d59f8c0aba95ef1390359465678ca91b54acec0886650cb66b12bd8f9421d78138fb233c88af8d275c5e32a4a9a328822a56e7404218862fb41087820edf8724be221aa41db39dc71f))
(br 103
(k 7 10 0xaf25122423188454255ca74257b82ff92b1cbe39797ec10e57e4f905e20c0df8e51c3a8e534bf2f1537e8694ee39d40a919d52417e4fb0d1221a4a869eca081d737ea76b42fcdfa462ed7e6fd65d6996ca2a2440c95654f1832ebf097dc48eb817ea892a3823848d737cabef45820bf6fd6c410bf425205041fa2f63c71f)
(k 7 11 0x242a1057c0110eb9189eca2ffa403496ed7f2e6b841e12fb7f45f6bfab1e382a31d1efc12305e65c3065f5c8a63afb1d684e9be4ffeaf3284137dd0837dd6982ca6babc9d12d690837c9284b5e1dc0e48d049f60ff0bee04ffe1d4df665a14d11)))
(br 152
(br 141
(k 6 9 0x33d670e1bed0c09a3ea66fb07d3c299670e3229e780e080091440b9f9929429aa6049429baa10cf5232fe84d4373f115)
(k 7 12 0x1dc0fcec38e927ca183c5358cdf25daa42764030e4770137ee08f137e9445407787515337d85337da198a5705f39bb25145dcdfa46088869d0ee0ff137ccdfbaa09a4728bb8432fe8a9bf7c6b43ff90c10f3c722a3ff9bf42104b660c6237621d9a6a99beebc3073c046fb06fb87511dc37ddf853cf15b82ee026fda1))
(br 160
(k 7 10 0x19530257e1105f67898ad818430229b5a10f55e3221fb08f7246ea015bbb91dc056c0109b721fb1aa8a2eee7c56eb4d541846bcbf9137e89e07d3fc40fa47a43100802cf934a6a980275d565)
(br 172
(k 7 12 0x423ff80c4fff678e18f066fd1341bf496ccdf75e31c2ffe33386fd452cf64b97591530eb022534451bb2f2bcaf532fd8f1a5cdd9bf7c4bf0bf37dc888a59ece3a991a0a98f9b765d9bf7c47c2fd8c4be231ecf64230271caf10f1ecc12a186f9ad9175d5)
(k 7 10 0xc035b09a37d81d78b6b3268d503099125c399ff424b31311f23fd89139b1ad81a18a3e4255b090cf47c98d987ef1c1d635775e16fc71c234071c4c650f80401632df687557a9966598c7b39747cb644375d51d4695c9bf4cbe21fb15)))))
(br 72
(br 152
(br 154
(br 141
(k 6 10 0x1a447f99a5140ed294dab2a10c7ca6178c74a40a9b8e88120484d09251344d6292a125fd2b58a9fd63d5a95f8a1a509caf2bc3fe3a2b8468f912a9a0fb0fd85603aa22abcf38153b3)
(br 138
(k 7 11 0x1bec1ac7d4a4ba20b43f605747cc0cb93e6cc07ede61ff49f23fbbb3a41f52b1d49aa0df6e2b3a59b3541bee9431d2b5497440fb19ab8a00ac74a135225dd3021bf5ab5e27c3f6f378d6dd815f6af2e4f90a52d37d8043f7665fd1020df702afbb17fa09a92501fba57173)
(k 6 11 0x57a98af8d2bd5e94508090cac10dd8c6463c49401a91362dcd1ffeec24d5354b6ccf32fc14f32a417544d3153fa5f97f7c6b41c810d3fce734a56c9ffeec10e699efebc3bd48057f426fd)))
(br 166
(k 6 9 0x57d9e4837eea94c37f4afb6307ffaf06fbe10b82537e9ffe053fa229a018067ff01ffebd1f34a10889bec679bf437e8fc82b6a10109)
(br 184
(k 7 11 0x1fe443450124f90124f9872183ffc387ff0521b2856d71ffc1f10c38ca862be4097308494dfa47020666fd43278435337d80908a68c93354d29ffebc59a692e6af08ffe13423144f972f07ff9726ea8e919e2527ca7f5344432894ffe25c07547cbf010a88283f46b0ed3fd1f22ff41c4dfa9fd110493e431e2948bfd17fb7e0dfabfd2be58cbb2ec3b7e5f88d42c6ffd97a5ad)
(k 7 11 0x2fc5608818ee01444df63a49a2214d36cc0ff9664f93c45fa1247025f8421f0900327cd288823e40c44a21fb0bf37f9e42ba9050951425f123ad20c17e874949e049524d113ff8125311f227c889beebc1374aa35a28a68560309a1))))
(br 172
(br 101
(k 6 9 0x12231efcc77507e82f81106b45391075431daf6308c639e95a662a0ccffe578bf42fe3466075a0a1d6bcc591046b50c9445056338148928eac7afb3)
(k 7 11 0x13c8206fdeb3aafc1fa2b57fa2284929082e41fa5692d29d29a4222278dfa40a0c032521f118f222cc56bc19843af8d02b5e6fd2537d88107ea0c08a6a4494845994644ffea618d6c911298c8c4f48b1c78d68a863ad63a46fd7fa488435b8a054cf902d280507eb184f8f2447ff78e892848c753b31f))
(br 154
(k 7 12 0xc70a72f0214e5ebc6ad78a659eae38984a969ab8e6ca7de3764a28999e2536aba87ff0f8338131ebf56cc63014cc35aff4568fe283e124ab60c65be2134944bd6abd8c28d3f75f67aa09e5cb34b896bd4d9f215a3ed50105a129709f22daf37e9aa085ab735eea54829cd8fd98631f2980b28c64fd9cca62d6cf571d1f21fb)
(k 6 11 0x1d4241d7542418ead9e389ac731cffa05b669ac73fd89812750afd1104d483e13f6af4891b1c24225b3fe80ffe9fd4d11094d1218ffeea121fb03))))
(br 154
(k 6 9 0x5b0dfa47cd89e437eb98421bf4ca5fe2108435ea6135947896fa8e941084bcb31284c08f29b087c4e75a3e10694c72fd5)
(br 172
(k 6 11 0x122a65f9724a6fb1783d694950c15a478a5e11298d69d5cd29bf48404c084b5a2fce60a59a1e384248a99bec7c20bb92209d9e38439175d5)
(k 7 11 0x212509b626fd013e4dfb0242488feb8692de38821f0332408a7a689846299beec50c4916e045b912e4214d13644dfa29b28ca14c011bf48604299bee474437d8212d24404dfa0fb293e75c910881bf69485aa1bec7c242f0448437d8fa6a187504d3fd809bf6942797887c41bf4047c18cdfa0275d5adc1)))))))))

set_option maxHeartbeats 2000000 in
private theorem freeCell : ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,true),(121,false),(124,false),(106,true),(133,false),(131,false)],
      [(111,true),(120,true),(121,false),(124,false),(106,false),(118,false),(103,false),(133,false),(97,false)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,false),(148,false),(88,true),(97,false)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False := by
  intro c hr hb b0 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · refine use ([(110, true), (112, false), (125, false), (126, false)] ++ [(111, true), (120, true), (121, false), (124, false), (106, true), (133, false), (131, false)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (112, false), (125, false), (126, false)] ++ [(111, true), (120, true), (121, false), (124, false), (106, false), (118, false), (103, false), (133, false), (97, false)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, true), (97, false)]) closed2 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b2, b3, b4]
    · exact hq q hm

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  exact freeCell c hr hb b0 b2 b3 b4 hc

end OMA.Board238

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H2 := OMA.Board238.result
