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
def choices : Nat := 0xedece7e6827e7d7c797873706f6e6a640501db03e4e500e8ebdf0be30602dc0709ddeae9e1d10408de0ada66850ce2c910d7d915d8e00f0dd50e111b13d0d617cbd3cf6dd27614cdc7c6d412c5191dbb81162826c0cc2bb51ececa671cb7c4bf3d251fbdc8c1c221af1861b0be5827b42f30201ac3b9bc6b22377b32a9579ca0b6929b247f29597ab86568758d2d31ad60ae5eba3869462353b1a55b39b284a8974b562aab2c54a3994c5f8f369155a7984a52405c71623380b34ea49f2e4786a16349835d3ca241875a8e3442a6883f6c9e358c938a3a3e513b968b747772aaac4d9d90454f4843508944949a95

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
private theorem closed0 : ClosedState 0 238 (0x80100c400000000000000000000000000, 0x2072010000000000000000000000000000) :=
(br 105
(br 139
(br 137
(k 6 9 0x3643cd90ee0e4ea61361c1f93ed4c508bfe0d5d49f24e3f198b00ff99d34741997007fe4cbf29e0cc5808ce7704cfd4c1414ca64c16e16b)
(br 132
(k 6 9 0xb75b050dc27530105ea66e8029e276f06b4f01697900f6f0810f372fef080ceb89cf4dd0f384320c8ffc2f20d4f53a7063ae2149e9c055b1c31a70c281abf530187)
(k 7 11 0x198b8704e15ef08b451e6154d9407e63c0fc898286e534380b2fea05c62a1ff00b0503e3dbc791943c2369d85031ea65b81f1e5ba3c546f3a5ade4bfa06a2429984a5e44ab7f4b4810f0fcf0a782fe9ac27697904c138fec371fce1987c20fc3d2e45b58c87e46b5d8d6de06ad68d6f1acdfd1af541e5fde1a7d3)))
(br 154
(br 149
(k 6 8 0x2e614e4d217f50245a043fe3617f44387fcc4e166816053c479bf40b46e6fde7b728c3fb0ff813568fec288da3d85ce5fd33)
(k 7 12 0x23cbfa0ff8ab0c1517f42fe87fda65bb0d0a329fb6415d3ff1e1b150f1d0d59ad31a70c07fda62c5bb845b0d17f73418dbe985fd3387fd3437a7fcc247ab944c3650f8d05fd5b4082fec78f240c7f0a780f3fdb87fc079fedc9122836a2f216c34130e5e5fd031f9aa66680ff8dba90a709fc70d397f4ccd335796b))
(br 127
(k 4 5 0x196f2ed944d07863278d026c33197b7)
(br 145
(br 149
(k 6 10 0x17f41bd3c240b150ff84fa251e792fe9480bfa2a9f0fb70bfaf3d3c20f33ede07e5c25fdab079e14f14e6e79738720515cd0e153799f7f)
(k 7 12 0x1f3e00fbe71bf796f3429e1530a19f0f03f266a7d5e5c2f86f7e2987e93e1fb27c4d4c0ff40ff89c6873cfabcb8f203e7e5c07cfc7853c2a7727083c7082cbf1db80f70abe41ff0a45b149c2be8fd0a5f45f0781e5f8f384122de6bc81fe83fe121bf4bd47e9f7344d5f2024a4091327ea984e38d3f8407fb8c57751f44c3fe02fb91fe83fdc60bfa1ff13cd8d151c23387fe5ce16682a1ff8d21))
(br 136
(k 7 10 0xca623fe08fe0fcc191a390f0de02cd0653101330485fd1dc3feea2a4699afe18c2402b3805e16f010ff90800c9857847f3342c0ff8a60fcbfb3e6b42f82c9c05bbd440a3a36c9c77a8814759f209e34cd63334e47f6c209f308097f784026025fd0ff8593efe3fdb7)
(br 94
(k 7 11 0xe703ec5fd00e8a89cb87a16ff9a30f8cfe2fef08012fe857c93c71858eb0f343780cfc6868a62feba4378bfa386bd4cbf602cbfa5327c8d8be7f0542c04c542c27858feeb45f3f82c992f8a6dfb04d324f977e81b0bad1fe817f42c55f6345302d2f42ae1ff)
(k 7 11 0x510ff81ff650570b0ffe684b8587fc3f83fe51971ac2f356c0b0902a1ff2340dc18162a1ffcd011c237802a61b1a1c28b5f537f13e024fa997f63c3343634fe178ce072bcb8384dc7fa49d681cdfa02004a236390272e7787016de2b1a1ff21)))))))
(br 117
(br 127
(k 7 11 0x13784351881998db8abb76f0d1b1bc6f0d0b73f8b0d5bcde9c8b12e6abf90d5bde40bc6e4ba88887fc1c21e55a28d994115131b711e09e2cdca3b24b9a86565cb88b2dcb9b98ac9c91e2bdb8b771e895f845715eec28a7e4af6e221f9)
(br 139
(br 137
(k 7 12 0x1d209865bd6407fa1bd0f485ef18eb0b7813f6b7afe7841a8fc3f222e1fe459bf47e0a09c5f602a4afe44408e081117d80e9f88a2c275fcd389a0d08abf53f26d85f607ecbd79937658c7f2029bc113527c9ae0504f4ed75fc86b164fb53)
(br 144
(k 5 9 0x8b593747a620fc81849f7c31abf458ee46f087fdbca71bc31a7ec9f5e1ff18c35278b53)
(k 7 12 0x53093c253854d027538d0ff8bf942a8c8d04ea6bf909c070a9ae300153089fd3445a99c6df7ed2f2027530dc089b84ed719535fc8799493f2a70b537e00c794fc8071a3f90fc35d913859f1035fc83c939ac2a68033f006cebb350d47e4f174e0228f0ca9d4801311bc3f905e3087c88f4a64990327abf51bfb486a1a40cfc4f4f161f9)))
(br 154
(br 97
(k 5 7 0x5316cbe6f17c016f511b0d4675b01474675f01fc2de723b85a77530a60fe16f15)
(br 85
(k 7 12 0x45817635f349170a1a62c5b054035a614c4dfa07e45c3c2f9a406f8c296cdfa0457c35791753cb01f9112cc9a0abca988f1511ea6577959ed15cb628c9be219c596cdfa03f2be0143f25a79172f4bb19187161eede31d08f531516eac2b868b73d1087e4b447a9bc82a028231e1a794d8d)
(br 79
(k 7 11 0x2b96e5b8fe41bf4dbbd1fcbc55c03f5a62e3434982be295316e1f93c54e2c4b266f42f9f86253e2014741a87e44b0503f2623f9789e25de0a662cdd5c5c07e4048d00b4855d18159157bd03f2ab0100b72323a03f37649ede3)
(k 7 11 0x7953718f1538b02979017ddfa5ada995655898a63844f456cab0dfa348fe4b6a69b1a1a1bb843a4b0c31ebb039618f59ed12da26bde83c9a83f55e3f14f8a982a37a58156f2cf6f18378694db7611be8493c224a3d0a50b7d5807d935a4f163538d57))))
(br 136
(br 97
(k 5 6 0x425f0842c5f17f216690d0053a350bece427215)
(br 85
(k 6 11 0x845cb72c8b78d211564204396c68d37ea68fe4084342fb630863421170ed6337e8422f460558c158d4df109d7959194597907e42a22165e45d1b161562111bb0543379591161e11b7e3)
(k 7 11 0x2996451a98126ac85363434d902a2c218d06eb22eae5b8435210aba2c0d54e8c3510ab8a75931c58b8009ba98c6330085e8c108b98c0d8c6e539a9053c4555c0098c3f2495b8051500a9848bec22ccc55d195632020b9f70b1b05bb0120a925584c2157b7e311)))
(br 148
(br 144
(k 6 9 0xb726844a614d6c222fb3b40fc888b717d9dadeafc60ae0b26c789a09bfaddb80eb0abb7c68de1bddd440a2276ede161ff)
(br 137
(k 4 7 0xed09e57ef48574f4b0efbd212df8c022fb11)
(br 158
(k 7 12 0x530ff844110fc8b77f0d037a41096dc6fe11610b6e37f215c65b17042ce1ff1b01ff008882e28f1c7876cabf82e6e51595fc8fe0070d6c18c0fd0e8ff63c4247d496d3437db8843ff1a1b2c71e7184b6fdb0beedc635904d911bf78744b6f2157)
(k 7 10 0x57a9042feb62aedf8c1d0af576e3f95c842dfa62ce357111fc9c60a55e2e76f1ab9762bdb94c440b17c022205ac84698f09dc843785db87fc532b80bb77f0176e221f909a3f90a6571746d484217d8a62e0c47f607ec6ad8b9bb0af576e4cb7f1857213a4af6e1ff0d1b))))
(k 6 9 0xd903fe6a1a8a7b20a62e6ad9658f0a62e46888ee0163f9288d8e4443fe020220ffa8a086a0dd5e9c25d94d4e435791759))))))
(br 97
(br 137
(br 139
(k 7 12 0x35204b91f81117c8a372ee0e0a0542dd3e067ebcf30bec64271fa04d413a881fa358b052323f037ca7d78d604154c13838d41f93cf851ef064226a0229f022793cfde86b1670816223f04426ee0ade27854cb01455dc8bd313e9e15756b)
(br 119
(k 6 8 0x4b055bc03b79f80b04785bc970962f95cbb8388604707840565d6c2e26ae22e440bc5dc85797836705)
(br 99
(k 6 9 0xca98273135e986a398112e77530ae1347e89713e95b0446b9baf44ccc0b889a87e7733e43315d34bbd71107e574d2eca3ae8fd1905)
(k 7 14 0x299047e0986fcb19d32e40507e82e961f81637f0c89d43c97830dca6298bec2fe474d201613d737298ff42fb190fccc53017aa0a637221fc2de220237a040b0cd4466cb8cd9709ddd44570b1305150d40882c6c1404416bc6aae014b6114bd78d54c2067c3c0f0b02670a78282c9f0f116fb7))))
(br 144
(br 145
(k 7 10 0xd4772bc42165e92eb7660a1dd6c7f5f0e41303666d989adc68b602165fd013055b12e2684f856ebc410d93c9297355303cb713a98a21604d45dc037eb7aaf90086a09c9f2364f8de16f)
(br 148
(k 7 10 0x426f270439a020045f2270af6fc215e5c4d6c13be8b71dcdc3002afe10a6b60108db84f966a345cb594c6e5c2988832b21f44fb13c3032b2135b1723602eea22198c2127384248c9fd6497b705f6c10bfb0f95b91a6226b60e86fd46a781fe8998c11e11b0119a26b7c30b)
(k 6 9 0x163ade3637c580bfa26d63614edcd58606fb1d3189c6cb7358b0304f160b7dea202d6cbfa1956daf34354f25)))
(br 95
(k 6 10 0x33b852e00ef435599be34674b8d66f77752504695c4e5c140fc1cc41f9887e0ace6f01096064b81c4b670503ceede2e33864af16420152e1aa4ab8a20f6fb7)
(br 158
(br 60
(k 7 10 0xca1e1f80b17458183f1b01605d68da583c04440187a5c8401ab9aca60585f21a8160b232eb20031fd988784b03c53ad170d47f98b5f1105c86ebc154e5c02e222fe81ca802de97f6cc056f0bb7)
(br 53
(k 7 11 0x4b02d124b249121e2e1aa262c02c083372c0b280586fcb0f17314581db80a030537f3f0187e6fd69c586ab70fc0b720d4fc0aca05818bac86f12cde7e0892c145c5717d9cdf024225d761f8786fd0e858d867031fcce0999f6099bf42c6c00cdfa7fc85b2a281ff6b28383103890bf174b0501)
(k 7 9 0x3f0061e6225c3c16ca16e1606058176e360796e16ca8a1796f666a0790c07c8e580f97066b216ca0e1fe44974b097228912c0e890a6972202221bc0425c695c5c84228d51206224165fd29986495705b70d)))
(br 172
(br 60
(br 149
(k 6 9 0x37c0938c4385accc05b5a596e49ad9bcc40c5be687572007263fb312760417f44fb00c9fa2e960a3b8046b42ccc325fd0654c21673f)
(k 7 11 0x188181fea4edc0c99ac82817f54c0c5d829092e535900311530a6062982d089f76f16033268b0502d5a0593f40be10304b05673790876bb8280a5fd194051acbafe40c8280b2ea6b20d6846f310c4fc17f4442fec69c20dcbfa53112fd811533f04fd115705b7170a66f901a8897f4af5365029ed82d79bee44b03b70ed770517f42e6be5d4d644b45916ce6f2181))
(k 7 14 0x57b7050636e060ce6e1897f46753031082d9881825c6b7ec0b3f2cd5c16dc5c02b39bc2983f47f832583f2fc92c4493e0c1e4b67c83f8d03d4c7fb5a358167e05fdd50b03610dc9753a31323437819880b3f2eeb416dc9f12c05c8a24c40c7e01726bf91660fd3f051101))
(k 7 10 0x35234575305b70a6064a15c146f07fad8d5325c30a65087e0a6e06234ae0a420fe346f3f8a6063f2b82db8d6186fea71a4a2e20c4c5fc83f115b896260a6e7084c0882db97f49f00cbf9055301))))))
(br 93
(br 145
(br 107
(br 139
(k 6 10 0xfcb287946f22be3c2f671e40ae689e3ddd346685e3c5e47ba817e948fc3f2be27e14149e87e42b7e025dcce1f80f651a9487e401b2a7de49f60541f98f27c4d8f797f)
(k 7 11 0xae379941fea440fc89d940c1c26fd0beefcb301ebe8dfc1f80eccdeaf27d80bc817d8a8174fe45f6067f04d57391e44d3cb2806bca90f206157d15c5f6537f1e2be3cee27d80e1f9e479650aa88f22fee4e40ab094ea279298f5712e156113f668f797f59))
(br 137
(br 139
(k 7 10 0xd45c7e4793afe4270deef3e0b9a84ecd8fbd0be1f919b1e97af09a26ee0a36c3537caf877af19cd44f6e85cbf902c7f795a70afb793ec350d50f95f03527e85f77a6e8a9934f05ef07e1e2d2f81ee1376f11)
(k 7 12 0x163fbcb61be3c1314ab8144b4151fb6168bec0f6f11b70bf1e378b76f5f115905f657e8723fd11fde521497d4e1c8ff44c17c5f7de09ad9bd5c1af782770fa80a0ff6f111500a2201e4fb2dc5a1fd1877fa8c9fad7e137116f01))
(br 132
(br 123
(k 5 9 0x367840423ea5943c016bcdf6e1436f5eca16efc2d805db4e96d796ede6f9014f)
(k 7 10 0x6f1bec4b02eaf95089f6b3e6478ca8fd164afd7d3db909e024685e4b16c5e153b72375642fe63d6eca708bc2642af427d7ad8b928de13c7fc4b3293cb46513e7437a74df30b7e036af22e7842e3d003b22db28792c37db89eca0ff437ca7928bfe101790b95ff808226fe89f29e07faca2e088de5b0f1bc4f94fe137a7))
(br 122
(k 7 14 0x95460abe837caf82bde329ce0bb75e0aa2c709b8286e155c9c813ca5c21376c1f6ca0a1504a4e01f627cab2829c22abe13ecdfd0145c170f03ec39e137ef42c78912443f25a1b8371b2d0509e0a27fc13f53c5c2fea58dc28180211eaf9e71289e020a17ebc2683ec4f3f84f4d2fef08082fe8e46d2c0c3bed4e173a7d791e720f20fb5ff857d89be8f3c25fd155b)
(k 7 12 0xe70506f8f792709c541e5649f6130887903214b6020fb2bce7006fcf157851e5cede522e0786a0197ade9ff3bcbd6f2d898a8f2a71e4148bf4aedfd02d82dbb1f9c3579c19314f1e3f0f17054af650b62a0b6262afa038f15e0dfa02852d81f3873eaa3c4c54142d07e44289fa06f25e8398fb515354fe1)))))
(br 157
(br 139
(k 7 10 0x1a43777f80e8fe43f26dd3eb86a2cbd45fc9d41fa330f7e13c4faf17f20fd9f2fda417f75c317f0fc827cf83e47f0c68c31bf07ec3ad813bcb486a194fc661c1ae883376778d49e9e2cd91170e1ab643f6ea07fa5b9f7721c278b3f03f28f09d4e5089e3fdd71311ede1391e826a4fb09c9f1ac39b34e1abf909)
(br 154
(br 153
(k 5 6 0x1a50a0d9be42d438caf2ee23d7ca157ed0bb35a700ff598719)
(br 161
(k 7 10 0x1ae3212c4f44167ceb497462f8f287130270e1abcd1bf896258981931258083507eccaf34602fb4f25d78967230da40c465159a2fb07edf868968705ffd0a786a9613d8546afbbf0c586d20786a96260d5e439875957)
(k 7 12 0x13b0a361e53f84657710aee0885f610a8fdbf0bee7f3a20bec112fa7e45987bd0142965688b2be014b47428ac835398f6f19097da11fa226312a5a3bb7bb67f3a22c90efff0f27f43f9a4c87637fede8a76bc794e03cb43a6fd7110c43cba9aac8c8fe42d2fa1431215829e4387f091eee3ca848f61edf157)))
(br 148
(k 7 10 0x329f9438b206a7e43b8bec5911d743df8b20c8bedae07e4c7877f11e0221d84368dc70d5b044960fca1e2c1be3c040bed6e0bee3c058e1a2e404c7004dc49ed87fa17ddc8d8fc4424af0263c0497ff2a27f85b0d04a1f1da437f0832390661c12b24eb84138f72145640c93f5c31eca0d7040fcb9dfcc7876357)
(k 7 10 0x45ec860853de121a578a55d8c31328973e4fbc809d98f01116323b93ecfe0ea326a4381ffb2aeb21dc42bbd782bbc93a2c6564351dc6a458cacb286f770c8f2fe1adb809d90262c458c0445f69f907223ae1e4850dd7887776ff1a30237a3909013f))))
(br 137
(br 139
(br 61
(k 6 8 0x3740fd84fb29e2a44fba479bd3c04878b0745e2787e27afe53f617f29e3fd13d709cee3787ec275fc8de353fa7)
(k 7 10 0x5f11f4e5b4d14f8217f25fae223658cd9a70d19b2e8f04ebf90d0fcbd2fe45f6223b5e49a03e5d1ebe0d17f217d8c9f1ad39f88abf53f22d88f632da6827751faf817dc996c0757f3b2c61a2f58c13b18becdd0eeb888fe466d799c14d784ddc2dc384f4e1a319161a93d39aa0fdbfe27ae224f9))
(k 5 7 0x3f90de82ae013356e0aeb80414028a8a7bd1c89f60200874afd05e0fd57633f))
(br 153
(k 7 10 0xc63c8cb4e1b2711ec61140c058f11fab215e3e35fc271f81f8cc391e1fbba6df89ac11b615fc97b44e9f86ff2bec050457ff46478dffda185351fa06004ae4e88828221a59415057f038d27415051b2ca0510a4b1b02a88197f40547827a7015a76c155b09ffd51943f643805a37f690325cd)
(br 149
(k 7 12 0x13a0d8183b6bcfc06fe2fb00c019bf4bfa4793efff70c682fe894742505fd191d34cf8fe5345f9fb3427c64fc028b46534bfa05a328f4d0c4cd830cb3e1e5390e1fe8c94f1e42b7a7df92d499a9f1bf49a0189f1cabd5f65b85faa30d05334cded17d826cd4f8bff1be893e9b1afe00efc6fd12c7f05cd2fe8a7cd057d8dfa70cbb482a789e53d791a0fd9f255b)
(k 6 10 0x2aef1e9a21f355c632b81f4544e356dfc5fd0511a47ebf85b5711a26ff9a064f9b6197b43a079a0289d3ecda90153fdff0887059f014a103cd5b25))))))
(br 85
(br 145
(br 107
(k 5 7 0xfcca9cf6603c7801e552e72c209d3ebf97959)
(br 149
(k 6 10 0x2909b8ca3cc79ce0a5fd00a5a1f9e100fc8586d82f3969e7845c015055b04d931b03e12fe8328782a261f90179edc0fcb9eef340a3778559792dd3a8fe79f)
(k 7 9 0x66865154f878f2ee00fc829e83edc70f383f2709b81f900bc29203f20b6e5a03f39a09a37032fef0858893f41cebffb79f11e21bb00fcc78aa7ce739e3c0fcb9c4c16df340aad96f5e13c94d426ddadc078597f63c24f38921f921e18d)))
(br 149
(br 153
(k 6 9 0xb30e5984a3249025db0709db62168dc636bf959ed2740fc8288f0fc84f4e4a2ec1f9db3b46c0f343c43f2788fe5c600fdcd3701fa1bf137e8186fd3f33)
(br 161
(k 6 9 0xc419c3cf853c2cf8694f31253343606e1407e784c53c07f236622e062176c877682d0fc8265fde14f013e1311703f2278ae696e2176c3a27df82e0fd879f05)
(br 169
(br 57
(k 6 12 0xbf98bf9330744f0b0cfb407e7840fce68b2163cc14bf91d00b0fda2fd03f20070fe62e57f6b3f6f4910fcb4330bab0059d01c98ca13ff1cb2670a02c442187e7)
(k 7 12 0xbc202e68e7f3170bfae7332345fd73a7ec1641734f31731ccc2c330cf049f19e181b4f0a167c2178f05c84ab17f4641fb0de2bf9331d167b409e2fdbbcd4f99a32014bfa9f0065fd4fe14d05d4e07e4b757c8782fe87e4ab870cd697681f383f417f43f242c38850304c179d3c0515bf))
(k 7 10 0x9ccf7466a7e7442ee999f8ca10f2245331b030c60cc7f2ca7e0d818bec3c9986243de85979853f063e631cdccc1dbd066370a062e10f6b7a852504b9a12cf83f37e80a8ea1786346e9bf51b3e3f94d))))
(k 7 12 0x24838e17b63c0575bcd97872109a19b582f1b0f8e0dfb9a13eae1b2e0ba7c2d89e6c6db82845b496c5f87e522ca89478b847ef18b7cd0f1d03c8b01fa23f5378c5b13cd8d112f249ed030d62dd6c14158bcd08d315b458b8b6059f25)))
(br 77
(br 137
(br 79
(k 7 10 0x285b5857058f1061f90f44187e476b405109060beda404dc3a8395c1f95f017ccadc81b82b0c785dd8370be6ccbb830a97615350150712028bf902c98ae2f1e9201f929e83bb8860a8583f84708a95fe12854d401128387e415c83b9e30bec142e4e49f4c0b13f4bde3258f6f)
(k 6 8 0xd32b8529207e6fd212bc8570f8f6f0422e027d37a359e80ff51fc592c38de1ac142eae005bc626bd359))
(k 6 8 0x79a109ce1a43ab8b9c6790bfed6f8fd301f909a529253b7f687a1da1f97527d8e1db4f9179bd30e4a3ba3c358074c0f170fc801d323ccc57d72a4af4fc25fd))
(br 79
(k 7 12 0xb71b8bef5dc6086a604084260bc638ea4a93702a6e27026fd34c63e3025dba4c153c1082952dfba5492ce606f40545f67e1ae982fb0e78c2b034e02a3c636f1a860a048b05afdb38c4ff18f6dbc6335bf29dae6b9fbffc1303fdc6c7318bec19d6e960a812117)
(k 7 11 0x4b85bc34d0529dae042d2d705c11702d89fb820b6e10d4bb6040d4c6dd8fa603f2c71bedc03f49786420a6381463b232e33a582908bc384b098294fa63ba3c1305811961e143720a962e5bc016e5bddc058fed1759))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch76 : ClosedState 0 238 (0x200100c080000020000000000000000000, 0x72410400000000000000000000000000) :=
(br 88
(br 114
(br 136
(k 6 7 0x6be9168ff17a663609c5c8b1399aa83e99c59b6271f46cac25a4c3411c9856d3320975a36661ff01)
(br 80
(k 6 9 0x4e1504e31d109caf4c2304662270a8d80715411d2b611055f40c5c2308c0c82054f62c137133)
(br 150
(k 6 11 0x15b4aa80417279156c0bde804228daa80a455b017690eaa804455b27fb097a5ee0a3c470de57fbbd446f543fa05dac22c945c71335504f27fc799436028207fc3900e086b5b4589)
(k 7 11 0x4016100332fa1ff34c00b089fffa9abb6fa1ff0cc0466636c26202db093fd3c6c822a3b84ff610cd045c93ddc8c1515945684a4fd04a6ee20abeb5926739580946518375ad202b780507015948904a2a82d6b62381a13ed9c4b1305234515455a3023457d0ff86b1ae7fb4611712917))))
(br 84
(k 7 10 0x8aca3b05ac24e208ec008a9ba378472a06d7922fc443781b593998556b458d62adcf9227012bd305b012716ce7013b09f60a5847411968182d3c48c0f942d0048de7251c2a968996b6f1185345004ec17d9fd322fd5b09f9290a5f453558b09c550683fc35bb8980d27e80958a71109395030039361776b7117)
(br 79
(k 6 10 0x609e85599e08981e2543c0cc96107626ee198d264819c95417d9fc9603537e60bbc00f89eb4418cfc3efe2c358660b92f8aa6f4c137f452ab7d2ad1829630ab4e4b1371)
(br 74
(k 7 11 0x298b835b88b91ca435998a62e47150d4a92314c8e2f922453379a84cd1a2df4aa46522585f1218d6cd4518791e486a76060e94c531d8a6739db245fab6298260fc3c275266648fd1efc07e8f325e0fc8f7e1e538b01)
(br 69
(br 149
(k 7 10 0x3b89c7d1be4fc761d82d704cfc40aa282c5f7a3c625a64271ddf933a2b6264ec96890964baa1bdb7aa178ffc1c997d053e203d57a49604e5b47f93e665843fe19b9c6101f3cfd22adf4c277fba45f64b2b)
(k 7 10 0x6b06b0b0319b28aa2382d6c5c4e1ac3fe07fd54470fccdc432a28a6554c85ad833710c28a3b5b0b69617cccff68dce016c29e2f3b896de0e1dc7e9f90fc1487fcb69f9a703fe712bf7046b997d15))
(k 7 13 0x3610ffb581e3283fb1707b5b894ee9550f1478b15a61990ff808274100a162702c4e9e1384e3b88c5f20589d847f6361ff04e02662983602231389e03c5a3fb033503fb036b1701602b51ad043f1386b0eca9bf24c9318a64e9e01682f30d33601b5510a70c00ccb1be87fc1442c04b56b330b541082a2965335006c25e9dd05ac39c5fab62987fce72b01171575))))))
(br 92
(br 82
(br 134
(k 7 11 0x568433753fb1609eaa6809de9980ffde96c6c4d94be9822213652304cc4ef4b60fc55f53474275044f1bf109a8204ff1294d1b9306d1209a1a511b27f938fc045b0533326219fa38553f007cea89859d228a689b4db32953)
(br 149
(k 7 10 0x1449f9b0fa263d88918765b0861a2df3bde3822c6c7413e46fb5b417b138235b478f1657a3d13c13a7b4868ca3f9b04c09a6889181932059d8365106c4c4fc60828a261de39cfbab61fd8c3be7082f64f1612d32b203e486261ff15)
(k 7 11 0xdd1f8822a03bdd154791ad8275488809d5fa1ff15535513623292c8a222047b55106ac84a22061c52c08e856d1e3c2683fc112591c344d08f3e397a1051e1be31ce8316fa1055f24b0137d3b475b157b)))
(br 76
(k 7 11 0x59614180f030ba361f9180ff889ce0194802033f0f97c98e11079653fb06622c83fe8981f28520891823ce6387964d5738063f23132f1641843feb3060fc4f90106c7e8e30874269aba139a7ba285ec4d271bc743)
(br 70
(br 154
(k 7 11 0x8cffe01ff27e88859112ffb1c6c1a928112ffb1c6c23ee8ffe376d4513ff97e43397ec4111e5b74941197654676f1b93036dd6f18b29485988cc4015d1b0b3742944c8cffe2cf1dba04c8cffe5f902278ae808d817daa554a0dc75b3b)
(k 6 8 0x2532854c4435d18e2a29ae86fd52928ca24c7602ba1780ff80b78a8da085d7d0c404a51705d188d80862d30265f4ab6761660ca5150a1a52f5d4347))
(br 136
(k 7 10 0xb20099472a88a988cede6e80ff8089896b28609a368637c1872a89e83c44138880ea587fc04019a8e5c5658400ac8590451fe5f90049c0c08c5872e22a3e81b951d867e29a002c637523ec5ae97849a2d9465418081797fd440c4401b895402b226c072a6f026a90cfc535165eba7ff)
(br 142
(k 7 10 0xaa3f94188689f22863f4c5d2c826ad899658e950c270522703e52845d29027f9bed6d645d0096e3d0d84130a4e73b0f32c8a00454117d43fb064e0dad41b4101aa51308919da884a590137ba5150b74a0b63a16d8ddf6a76a11b5d432f)
(k 6 9 0x78260f1b0025dc1271485b9b1199c591643fa06c3fab5f503fa2e8638e4ffd50448d44ec308ce6583e574a45d09fec2b21860c26b0ca9c6aff110b))))))
(br 98
(br 82
(k 7 11 0x6b8f04ca21475446ea7a823c71e0e882d610454b92b0a23632a0ea8093e08338be48c2b0f22667158be41cfc358269041bb5bd65615117e71618f290054b35a899c6aa79640091a5899d2111ed2cd71e8a07f406e8a082f59145d6646b11425a8d7ef6c6092d844bd507f84de71ce9ac2d101130b)
(br 84
(k 7 11 0x2850cd34129c3886a6d3c1f410f6ffb209cb0860d0a18d646054ff65fa79166b0883ded04370745b07cdf29ec21ff69e2787ec7ba1430d6f6820a2d84be3325ec0da088c7bb9304b45f44c93ddf83e4b710375)
(k 7 10 0x37e0d1f05eaa058689807f4ebd4407f247e5e69d78783f1f1e5644b09f71656d187e9a662188c0a01f479206f6eb560b917230b272863e059780e839783e8a7e25826d60989f6500c822ea20b1faf0035b4b2644cade8a8dac3301b7135147d2b62e3e08216f6134d75a5)))
(br 91
(br 82
(br 161
(k 7 12 0x5d0716427120153c2be41ffc96852c07c945adec0508e2a51ac93fc9c7104f440a8a6d20ff1d45951ada317451148922d18ada3097460ffc715a56b7ec2b4bf63e0ffa35905fa07d84bada37517f60d134304b07fa644cad0bdef1c4b2987b156b593b0862cdd3a332ea345442f0d590b)
(k 7 12 0xc1755492c02a28fde802a28fbe83b7d26dc43aa6936e2160add4f21d8984cf18abe91b589a2a5e3462b258f117d182a592b6b04a318ef184be204f1c4b25a94dbd0798b0d6ea1d89f18a88f8efa136d6b2e2f6268564d09a663e26dec66d77a24cbc1b30c633327cdb58288d998f91dc47b0869a0d8f8098da1b59981b3f477d5d))
(br 80
(k 7 10 0x5103e0ff2bc5e1387f0564ac434c8ad3400f8dac7514ae8218ea68f6a78e0aa247e35818fbe8b20c40c7c252c81f62c8698e592b07c4ba22e448bcb21ac142f03757b5b0f712639d5529a02a86ea17acb5844819f45c0a236bad27d331f71)
(k 7 12 0x8a28818354547023b8a8a8c260f958b8171f2d8471f833c9385b1702ba10ea692ded0c144bdec35adac8f108f8d1609a4c4d635b475d3b8900c96532bc352eba85b4b052465b8b451f67)))
(br 93
(br 82
(k 7 11 0x761a0f7045d4d2b40ffe08f65d4d612914ee98f39c1e685ed651428ba84dce1eac8583e8a91ef7aa258ac1fd89742f6b276b6129260d1e49427e70a42749f3893e7259fda68e74fc81a49f3a6f881a308d13dad5917d8113ca6c941eed544d1131ec0b4f9d0ae7d652c040abe81545798d8e70f8a9ce0a304765661274f00be6028045f6a71755)
(br 80
(k 7 11 0x7c73e89d256187d52af60ec47ea11ca87fc3baf3cc5d0f6afbf50fe8f65d41164ec0da6ca42e465e0611abc26b088caf0020ff7388dd53c235781ca875610445507fdd48cc41407fe4c0207fd6407c6c2b2717553f)
(k 7 10 0x1446d1cbc1a4b75e0d68cbc5c3b47030761697896ea060ecc975037b23bc982608684e5b64f482fb0b953c3e74a3a285091f2801612782ab0a7f287c1473e88e9e52b325ec0dd63c1f0d4bc1f7480ebc64bd9922594d9825e4faa089f010291ba81a553f67)))
(br 97
(br 82
(br 116
(k 7 9 0x4a16732877e008a2aa25134d61f02c9a4585fa8a0332ea60954252aa180eeb5f59f2253d110d63fb029824a749bf62f550154567e8765f32262184c4fda4cf435ae87e64aa1e80bf656ccc332130129)
(br 81
(k 5 9 0x15f67d2adf83ed20edb73202ea0d6bfb55131ac75218ed6caa0159)
(br 60
(k 7 13 0xd6601c4b58226b47f61eaf44565ec0284b1d2d81b584aaa10c445a818ff20ff007425e88edbd83e0aa828abd15ab29fda2c267a3fb3e8961ea688808d80ba1306b46b29094d601113046b00d7f425bd805a452b33608876025b154035a089ac13010b004227d7b15)
(k 6 9 0x88a95d590ea08aea186b59002d2227a0ff1743aeaaccf46d8057f60b1304c523d8881c075d4301fd5755984c552ea183fc0da28c1111e83f0b13076115))))
(k 6 9 0x60855114305e43079bac8599c1301f6c1591124e00ba80200aa8344c4b0c2026207a182581f997ac858aa17ae801751f672b))
(br 99
(br 84
(k 7 10 0x4e5b0b60685b087b1143021bfb0ada3a29ca4300117eb08820bb08e94211430502d056118654b330f281ba83b030bf4430bb88430d03ec43c12b891825600a389f0110469b3f685ed2c14ecfdbf0ec5fab60a66dc438e74e38228a19ca7656d65fa9c96c11177)
(k 7 10 0x51bc8171d879a6750ebba51819dbce382fd68858ad6b28caa010062c0ed1cbcd611c1d32751f5b1507603fc1fad45a3797710c699490de43d93c486ba3075a34301fdc544494613d145793040517a28e21fd1c498233f41b2f45d105d7b7126c37a23d8f62a9ba3435177ab))
(k 7 11 0x738c23c8a3036fe8548083ed2375a28de6ac3f1c3f01fe186b4aa22862ab9cf42cc703c06079fbc851f38b9ce663ece1c872dfd3466407fa2f9c1f01f0fdb0917ce8e8a2ab9e245507e648be7758f))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch113 : ClosedState 0 238 (0x200100c080000000000000000000000000, 0x72410400000020000000000000000000) :=
(br 97
(br 131
(br 79
(br 145
(k 7 9 0x279ffc032d13866004146d09aea791827bfedb43f17f8024e720e3264ef31980b3885bb8affc4f2df45400d7c43050b0bece6f2b001030b531bc892f0270b2f03731740185a88be5615771b)
(k 7 12 0x55426602c6c043b828361fe81b3106c9ea404448df30fd35aa47704ed12b37caf404cc0949c23148272b37031702b3735818da01b58a99f9d687f95a866128b9380dc2d446c47e38213c54189dc7fa4f0e42767c9dff52021c84e2b160262aee2884edc496b549ba0300dffe3fcab404cd340fc041b0361000b08989c2c540985918c9672b7f))
(br 149
(br 69
(k 7 11 0x11b7e5b4038786fc81feda161f91020ff0fc17d2561a405b4a78168315f657536216c08c2ca60f94f2fcc0805a7b487fa3497e5fc1f61ce245e8d85c9e0d93cbf22781e0ff13d16a42c17e605dca4770c21618879c84f7715262079993c2c8c1984e9e1617e49e3377154d)
(k 7 10 0x58aba9641feac4dc3b88c235d2900f28bb89e162aea2c413b09444752176e9a058750b5d0dc26d4ac62426a483c2edc34891f876070b107f9b859d392058aba80503fc2c09fa41fe6eb206a040db1b72b))
(br 93
(k 7 10 0x62773fc93c7705be826c0be8ee03ec9a16b6263b80b3b8d8a85f7f0fc9280185ad81485918ae2d74511dc274f1501c1656b22b57c0aa6bb8be5605b4f8114899ea0f278134aa78c5157c234d0bb7)
(k 7 11 0x4a12938772302303332b5d03b773304e16362a124a22d89bb877335d06c940544c2c0999876511577b71161677031130b6508c943b91aed4a6865692c84a621993c6487e4a2362a094c6a418b281731030c56405819280b032d8b69e16e1f92dc2d45f4572c3c09da56c0333076047e69e7d0b5b1989829036185494055dc150b5b0beee194147f030b33596b))))
(br 101
(br 94
(br 81
(k 6 9 0x11ca3911349f4259e8099808cdf995a56b2c3f6006b5d45f66885f93ff5a203021a02c3d2d0199)
(k 7 11 0x5472c20d035d40356ce49907c366e241b4dc3c204e46a1ebe1f90da0f4d004010f0d12cd20729b52224e4758c1504d23a967d856ba8bf29ad203321626c51232d05326338908c26a882d14a887ed849304d77fbe82fd5f3381430e4521b4e4cc60b686878460342c5a4d0026fd02c9fe0542f2c2d450fdb0816b0c48232d178586ff3095a37fa68d24f951030510b3fc8a99bad3f9911))
(br 79
(k 5 7 0x1f8cdb46d430b338599e8084c8f8787e0ede0e4ba2b4f404cc810d672b)
(k 7 11 0x2c267cdb5860e8619901634912c34868cdac2b010fc8677519c0342c05d4ac3f036245226c5e3a3940dac630ac1ad2159980baa4ae800803335e05f6810d672b039330f0353f0d6700eea18cad6880ba8688a01b6f037535619901c1a8680332ea5601fe660be368ec24ccd8acd50b8533a2e8067201690d89491f)))
(br 113
(br 88
(k 7 10 0x1f0521e0a43edc2dce4cc523e255f035948fc7c5fafdb878680163003262e2297c010b7d17cc10b0c3176b00949287e02804a41fb7827611fd6838274514af8fcc8ee0fbff4de03dbca40072a2ad609fe0a12dbc543365010b07c0112a784a2a4e0fe66027e0b4be290f04f6d4b0bb713)
(br 82
(k 6 10 0x5687a529a05d451b2528d6444111a44a3994a683fc0fa68f62203d643e319d416808fa68259283fc290f0f4044c0e8b41602009641fd0a6d5ec446c250f4a4ad2b5649329119b51)
(br 85
(k 5 9 0x498887d84e413416d2da018c1059bba802c446e2406c24b360b9cc36a183f61130b15)
(br 90
(k 7 11 0x26bab48880c6f76eda3194c487b1b5b84d0b5b818896e018beb21f0d6de24e58475186dcbe075696db729d7e242fac84d0193002b4d48589b6e299b0532605acd3889b800b1a68175b9b6d4451f04a9ac62205c06ea619915)
(br 92
(k 7 10 0x189d7801593f01a276e161b96e00a441eb21b12278670327ecb413d093c67036900c7eb76f11c2520566ddec03007260fd2da43426d4cd8694b4087f322a02498068104cc98ffd44fc5fe02b267e4e18e44ca031b3911)
(k 7 10 0x2c9a826a70d4d9680d054301ffd857c6f4d969a87872079b89a1b122197a24e9cd46304e6da76909e4ce57c05015ec9b539a96a882f368683751204694b6d110f6a21f8c5943c0a2def74e18515121bda544e4511f4414f0515130b))))))
(br 149
(br 65
(br 179
(br 67
(k 5 7 0x26516a524fc0fd75d42216089326d0b03cda9989b7)
(br 59
(k 7 10 0xfea66c2ac20c23a1fb1918c2931244895614910ca36e399e8896e5b8a636a2208fc5403228b7934f230c73214666a4f1539b0b13fabd1e90f978cd8ad2fc84f43e4afd1febffd162a24d3c27a3fd53360151fe17e47f224d3ea5170f92bf41ecea2c7b4ff12377)
(br 75
(k 7 8 0x9224d15dc49106dc0da2bb89fb739036a93f2c4ada9b79b611b45697ec7a225bb997a08adcf4f149cdbba889e2b58409bffd524f91107e0959f247fdb93e5ccad0cfd27cab59f25f89f29fb16f368ff7723)
(k 6 10 0x26cb7231628b47f9fc9b2dc8c96b49b338063aa489f11b08deeb6e1613e51b79b0763ffc2c4c96b1150f4038589ac400edd843d5d04c1fc48ddc0b03e2a238b5480b23137f6d))))
(br 139
(k 6 9 0x7305ffa08fec3fd17aca41117717a4fd4b088254dbf8994b707fa27eea4a64e6c2c46c31037302616fe24ccc1267b6f907d8b65e0b8b7723)
(br 147
(k 6 10 0x37eaf4776d0493f218fadc275ff67d83ba0c4c1b0eada82162afa0ff4b133ecdfa1fd5f6124456ecfba91440b157dad)
(k 7 12 0x7e130342a9225851119b09e3b632313c1058d363fd29157707ec616d8c3b89be8a80b34cee26c6461e217623e9ec7fb376e19c1510c8ddc7c1185db8fa27e888b10fd92c07faa9d113e4a3362c42c55f6641f124162209fa2207a642edc34774880fd94665bc1107a0fb179324f9ecebb918a206d367f91100f999b70b2993))))
(br 59
(br 75
(br 88
(k 7 10 0xde0b0f8da0ff51ff6e208980f8bf51fe046afd47f89c20c3f63fd0c21fb13a3e5ffe0f9fe49f32607fa8b27c85fa2b5bcad17e95a4f9b7152de17e8f87e3e97e4b137a3fc4da46933e4912fc82fd68bbf434df85fa8ff1065f91325)
(k 7 9 0x45bbf4b71cddf6c3b85a281fb1b48163996e164f9930cfb7d36c1345631624f9931504f9950f8ee45a99b610626f0b02fd11731648abd1e87a2a0545fa459b775102f950b22c89045dfadf922b980bf66c3d77eb7e475173364f6f13c2fd473457723))
(k 6 10 0xbed8c542cf10afd0bec2fa4006c28ff0bb16901f9b1251302184e441ee7121245fa0789a4ce904e05642c344d87a4611bffc2494c2cff205fa464fd8102a23fc7e0369b7b111))
(k 7 10 0xe71203edc1fe88b52b216068696d06a243f21659fa1bf21cedb6db8259280ed2da1f90b130459b2d0459b06d48582fb40db8590fda52d02e6222c8ad3307c944d85ac8ff40b0da4a1e03a480f21807fb4cd85acd481762fe02c9fa0dfecfb00efed23a8456f5a6613e620fcc4af43db13f5e0ff0b592b)))
(br 161
(br 71
(k 7 12 0x57d80fc8545f67d1301f904c555f6c60743e260d53f20f93f2afb630dff630d47e839b79301f935014b7351f2e96e15faa66b0b01ddc357f15007e40d1edc5b828564e3e2dd1c7509b596e09abed263e2b322e82b35b70d690e4059ced8ee8a0dc0ed10b3b807cd7d439dbb72b17d82b3442ce42b359359144351516e6a1f925)
(k 7 11 0x3e1c889391f27e96ec61f40eee05ba82a9b5d09c7c309c84b47f8580abefb913caef6eda1a57431a482edc34353684b12db6de2c3b07515493bdbd182345abecb716f168ff69bf2dc390abe823d1db9463ed2c6184e4e60abb89cc8ea77047b77713753a3e216e5fb0307ba12efbbb87f47584ddc0527ba83889b73525))
(br 147
(k 6 10 0x45771f2dcd11d7b08954858887c40bbe418445df21eaf6bfada07e04062ffb7391dc7609fe2a16d63f87eee0b344346ff958810303e4b1ad235d)
(br 171
(k 6 9 0x3447d8c26b182fd2074444340e47d8c10c8dfd024d1137f8d60a66b0268d888814444ffe2d352c42ff39b73444fd86be22fd1f29)
(k 7 11 0xf9c83947f87e522a0fe45d136dd3f2c60d17bb72e8e9ac3e2c40b4d630d1868b04e9c0fc5f8a7e40bb1074d6318fcc94a3f423847fdb87f62c4d6311cb75104735b70fc96245a3fc459a91fc48cb122d1fe076cfd1ab0a68ab680a150763f471341794a7350d00a15a727f28ff16e1f99056c53f622cd4a753e4a7f547f12969))))))))
(br 92
(br 113
(br 79
(br 136
(k 6 9 0x31f42eaa0a3911b9b3285406724d9363faffc7fe498137dab2cca9265937034149a64c5c150764cbf697d9901)
(k 7 11 0x1dc470541f9448d9dc5c6f238f6ee4e498c61bcd64c8149a7ee8ca30d004036513c9ea403f2616913ec0db096a066f322e524483f214426caee05c9fa3901f927010a25e124dcc312f60616102261b9386aa4019b8b895157d0dc1ab4819dd1c77164dc18d9a8854cd92b083d478bf4409bec4cb3510d7bb7))
(br 99
(k 6 8 0xd77448f7564c9326e0cd44810d13011ec3d86c487b51ab2147f328e01d13469914752514f86877510ef021a269602e7d5657a266489130f)
(k 7 11 0x2edc0f6dd8f122196e3aee9a5b85886dbc4a380ff1544a1f904c239d22f821f8e07c7bf8663d8681ffaffc4ff0fc84e00655867e2a07c7891291dd0c4f8e0974628a6a18020b55f823dc0a39343b8ff45ba30ce052c4edeac770a81e1f903f7d51c89344c778f99)))
(br 93
(br 131
(k 7 10 0x8b5d07fba3b0ee83862a047e25203f3260b429167f96060065a0193f8806b651847a3162e02b028203006260180302221f91ce235d0abba780224f2a1f90302a8aaf00226458887e4c4a117ec5d3f0543f2136545d42f8827f1cb05c040cbc30ae8275d08f6127185769f7e20a29ff2744e5ebb2a00d6127153b771b)
(k 7 12 0x2258881951d947e326692923ca3110d1ec4f911d879c0fc9a28a479fcec07e7442c1363a6ad9ce0d1349337f43ba6b7fea43bac5020fb7d39ce7b1172c4ba77d92cb111ec34fbf11ddec34a4043b91e47bbc08ce77bf0d23c4a595f26801d89342c3f6747851bf518ba9ab3772985))
(br 105
(br 149
(k 7 10 0x1544c1f62be3cdc28c89221a16f26d210c9fba98527c86e7d04c5c44be81f93eb3e407e5d21fb2246d3f64f9290eeb727c869b70d4d990861a0bcfe0c48d7c788519f24f9a9214a24287e5f40abb82a7e66174f7aa0fda40fd74fb82831b430d13ab)
(k 7 10 0xab01c0a8994c280fca43f83ab5d2651683b72dd560544c83b7851d4d00642afdb807e4544c158f00c0a8e6157edf2cab0951e0fe66de14743c8f1dd26ba3bdb8ba14c9d58395f10ca439370e446061c83f36e1480393352504f7d235d8547))
(br 85
(k 7 11 0x39c064405fe361d23a1978c6318ab9d345508e46ba1785e01ddd34740bada38a807e5541f63e8cc1fdf87e6ac33118773308e271fce9f3a6808989a5789a0ff15134921d87b0854a05470a1e6f8e1b80c370f152b6811026f0a11b9c81850e425375b5f478f01f9331ce7d185ce669a020580fcc092a2f3f1305e7e9356079258e0fdf478c58be589a17015511)
(br 65
(k 7 12 0x5e0bcef1ff951d821db9ddf66428c672a0dbdd583fc00a04cc69d5d3932638a543a319903a756726e088e55b55844113f450fca50182a7f565e12eac10d2eac22722ae947e2b6e3d84b1d819746c1b00c661b8ffa644537bd85ba3295f4ec55dd445b044079c1b02a73ee0fccf441b06673ee29693c4730a0a8e431d5e883b77114a3b799e55b06752aa2a8ccd3990123)
(br 145
(k 7 10 0x3f1156077a5592a07e5bc5ebf9609e157dab0bff53be89fa03746a5544478d581f454b36f56b62c8fa78d4d5c2a38f61f9c8b70d69ad837a9854b0d303ed44224eef6521ab26a8d313c37540d0961a7215434fc817d868f7a67dd1ab01)
(k 7 10 0xfb565501fe2079bc2932020efe201ab1a73211df417d81696035660aae8f184bab6884babbd10a6e2152ef6a4ab2ac52d5a38ab6fd8fc3d3f2990cc596380e152fc68c2e804dc4ca3af8475f34d33577e5589f974878995f13f299ab470f3851eedead2e8c00d585e2ad1cab0117da7e4ab00cc807ab4bd15b)))))))
(br 82
(br 113
(br 88
(k 6 9 0x104141f3f0ac9c0f8468c8f08958b801b281c0b46c2d411fdc79383e47853320887c9fec2498d64e820a9e3c83f851f47)
(br 81
(k 7 10 0x378b20fa94de03dbd661431cb20f4a6f273fe8038b8fa9425c7b78014b5ac971e25b7ace08a20ea2f99d49136950c02a78024b33014512727dc8be13474024b3375002661353c7ad201ae44d4f9b0beb22790536b5334fdb4416c485b1e344224d2d510d7bb7)
(br 74
(k 5 6 0x7e7fe88e33131fc059ea6d289e2793813333f6f03c8a23995444d89b7)
(br 67
(k 7 10 0xf2152c1993b5802692f94607858889f4b0a68c28e889acb7863a398e596b09b5dab1fa326d288e099451e165ecdf7e6169e816e0c78017b892ccb38ffae4417b054f027128f0b26fbf30b4f43dc78137b89152f60a9f4e045577e4d0449a2687e8d1fe13496f601c19bb7)
(k 7 13 0x2e85ba35ff92a9fb023464da900522d1a7eca326d4bd8222e135fc6aa481f5bb480eb34756660b74f952dded344d7f3c45d950b854a798c95ec4584b70f655af47a6626b2a5068998989517ed755a77c8b68eac014cb781e94a6d28d826bddb832d18865d10deccd66ac4da59b51)))))
(br 93
(br 131
(k 7 12 0x1723b0ede406c282a760e0b2fd6213814341849cede40ae17048a0a9d83801b10f45480d8898583ec119e8478d87e405232d03f20291893b12d8a83815451dbce88ada929e2c14646bbe2018129046da01c0b720ff0554fd7d085075d0ba8fd27028ea3b1507d80ff3a876f2228ec4c54a2dceefd29a30ea4614838ec353478d184f2d16e8c0d07d958262bd117)
(br 143
(br 59
(k 6 9 0x96a909e796151b478c3c53c342fc0da34ff1a924cf1a57d811261a15fb26fa30a8c49a79e4378c1f9841f611a968cc103944c227d3ecc37c4296ce8c920f0460da33ba94d)
(k 7 10 0x518261fd7e0e56b2a5127025ff29caf25f847e0dc8ecac1c3429c0151936fbe226d3c92119dd4b4b680fb1e4768ef11e41c790f2c6136d03edf694511d87bf8b480813a78a9e45993fedf944f11c09ffaa9f823e79070d4d))
(k 7 10 0x3fa2a228fa161f454edac0385ae803fa472b6e3b472dda21d8253b79096dc3fa0a2f70d144774b6efaf6127c7a254df8267d01d7eb30d810d2da738d37e5249b9c4fa7ebe80b47c8fada1e53cfa3094c984f0280c2c4fce0fb011ba946dda42ddffe794f930d4d01)))
(br 85
(k 7 11 0x168560e1f807f9991476eac74d31dce05e1f7dbf2b5f31c0383fc56ac791e51cd60af1cea7911486119d8987d0389c2a680704fdc54055144c8cf3574a2d8359dd1bc82dc70ec1cac07e54cc03ecb407e8eb40fb06e41f60e560f82c0b63f5b468af2aa13e0f463541ca36d0cfdc540b13f2d10d16bada34579ab59)
(br 81
(br 71
(k 7 10 0x1324d644704ca759070b34f8f0a1f81f2db46fc3311492143f216da37e130a97b3311b77d1ac3e24e080f1d0fdb80f9ff43f23044524178e87eddd402db89202db8e87ee4270142a3a6b3b55)
(br 65
(k 7 10 0x1fec730476ea5988826116f1d4863b42876395f5d30a274a4981fe1327c99a923826fb0a0293c1783fdd408939daa816a5998f67285b82ea1a09f4c66aa396240be795d4027ccbf5a5ed8479e5519901b7)
(k 7 11 0x6f16e59012d01f051f8e8cc9e0e79a94795912de600cdcf83e2c80a7dc847b763819964b6dc05ec59039e4ec0507e4110fdb9e40e5cb780a3b1aef417d809982d278685a79e9171bd8207cb6dc0f8f2036f725b9d83ec03e0adc07c1d24de2881b676f7201d241f907eddd40288101272d3bd155)))
(br 69
(br 91
(k 7 11 0x5d2e8c7d810253b2302aa90ed2dec1d91855dfebfb34cfb0278e887d30e8833bd5104ba347e8da29a919918d13379854d0ba8e1f07d3c8158937044d0f9ac7d4715065817b19f206ffe35ff99c2946f35b4bab)
(br 88
(k 7 10 0x40aa8a42d8a87d69c0808163f0700c0b1f2302c0e008857db10030219f8f1e0e88058faa840e8ac42c0403eaa4ff4f23c2ead5932689e21de8dfd490a0faac084a6b29dd281555b5f)
(br 98
(k 7 10 0x1c0a8153359d155034586a6148101592939c7528cca680a87918591b104662a25914a247a2115e41b016f64ff04d0b7b415116f524b23d5ab01c9ee71d5aa35e0837de09149f90f231acd50f795f)
(k 7 10 0x16d025f90c331472a37a2a268bc8f2bf2a881014c948aa21402460b68a517d15994d07dce1dbc8817d205548d7c272d8b7464d0553e0a8285b152591ca8d54725845f5057571c2591ba879d551bfabb7))))
(k 7 11 0x4f3c808794d5f91e3abe0085101153cd580b5f28c010fab11099bf03f0b4607e1e51bf03f0b46da18c2347a3561f9034abf49fb9313e40f0d0106905511123c7906bd889798511fe47dfaaafdb828baadc99794d0857d1faba5))))))
(br 127
(br 101
(br 94
(k 6 9 0x518781f947a38169a25afc4fc802e3d11128e4ba34305e1a93562a8aa1fe81a556907f8b62ac0df89a408791f8c154f4b4b93d83ec1341f21393f5d44f93f6e4337b0d012b)
(k 7 9 0x6a5e1e28d02be1f922447259aa48aa112928f462f9863a0d68d8d7e1efe01e1fa4df8aeacbf1358ce9125b4b415f397e663a6fc9ac61efe023c807ba8bc36ac28cbc3c06c3ccd841151d24030da8a8e1ef2ff8e2a6fd025fd586347008330079ea6fc55817f00ad6729540c2a9eba4043f91c96060107d8e9e70f2b8f))
(br 85
(k 7 11 0x31c79ab18ebee703e5a561d86a1f0745a027ef2920ed7c1ac1e06635f8f114b651d5833691567fd2057c4d547c6d5683a0ac4cb4f2098ac2c1f60ac163e40bc9b9a356021f905a0b2b0dc07d9598ef2aa31cd10b79ab59)
(br 81
(br 149
(k 7 11 0x7a81fe4d0feace91641f95b9b96e9a03f24e379f803e4bf69a57e09026e2892c4fdac0dfdbd59696e1df63e8fbc681c1b74d05f66917f96efb16f727bc1ab0d016eb479563e1f90aa1eed6ae043d86902aa9b6e0fb)
(k 7 10 0xb2d67b1e4e40383ec9a0be5526f4e0988b1f07c9b6f56fa0d36f7e1307c930d21a0ff09dba686a2ca1813030f80fb590b03e4b67d9468fd29c9a3da5b4dbd5ad802c0dae3c0981b529a5881b819a8c44c3edcb7358ab1b8987ac82da700c07e5d62cc407e55f659811f55))
(k 7 13 0x1add406b9c39c18fb707c2947dbaa823881392a845395b1f5f16409d147c550c5143d7c2c81114e44d12ce5442a8b67269d502f44341aa5bc881c100a3e47832f4b69647576e204e70d606138faaa656d7cc12d8522ddb8972b463289c0dd3d1c976f03561f907612edd16245b0b6970211a6834b7a3aba513))))
(br 132
(br 94
(br 101
(k 7 14 0x17f521984c9353cb404ac5488a8c0688a68058693a3c7b01404b4ac002a780cc94d342c00d69a3c6004b534448f0f601665a29e025a561fb6102ca3ab04f460d0029e1f2d2b7504ba9a300d990108a687209c3417329680959f801b510a930d198c11580d5cd9561996856ab0d2381)
(br 143
(k 7 10 0x4b8f13c2c4192c341c91c3f0628a591d58371caf82c41a6d2d884f0b531d43a9ffc5fe26939720049fe4327103565f8f0d06abe0d57e3c3c0027e26cfd949b051fb91bcca4e0080ae5750b36a93814f2d2b)
(k 7 10 0x23ca223a940822a61cd88720cea5ecac40918a34091be875a3066469ad228ce46a1a903477a0fbe95d5956e340811234d102220b26a981843f63f990b0e5ce144353446c44d2040464c9d34341fb29269e2b45f699172d47e13ed53703562e4317b7d0fd94ab0df2d2934f4d2d2b01)))
(br 98
(k 6 10 0x3e04598fd2806ebe131c436cc4da7808b0b89ca1c7a28289b0881e5e0e402225945ab3f)
(br 91
(k 6 8 0xc702d8e0f9163df42304e049a47d8826269586a8e144783e428da898e058f9ca281c858f83f1ec70d71)
(k 7 11 0xf04602ce0fc8c163e23e390275448e7013a8e3125a04987ec15c58536e7458f056160570a16fe214ac37e8ac72e20340086d7875c6541695f2c7ac82b4705a022cc14728614f95b547850e761471ce0aeb931e0fc3c0fc1f75c90d2b67031750c51414593f0b53))))
(br 142
(br 72
(br 88
(br 101
(k 6 9 0x3466372a02118fc0c2a6fc6371950fa1a406a6fc63716d1130cab27e6040300f94b520a48466179bf15c780fd1a86b023fb7)
(k 7 10 0x1b40e5bbc8b1532913cf10307de20e0ffca6f23c8560e6e5a827dbd6d4033f5329852dc0f9f8390ab70737e1d3f797116e7200cd4b71c4367e72fa206dd6c3e8d6d4662500fd4f1f2fd461ba65c58e157c40858b19181c282d030a87c0383f46a1a43fa351b013fab))
(br 90
(k 7 10 0x9a3c89f98f5f17c1b40a1845013f18ea73700e8a22b6bcc2bf807011a88289392af1c89b7073020a953cf7f1e5b9d21a9fa288a07c86a8f396179c9079179901c3f61ac08c73cc283e79c91b71)
(k 7 12 0x677e2b61033bf15b08d819b0df8ac0d031e0546c390e40d02660be06af1c0319bb0c2e3bfa3d64c9215fc566485f614f05ac2062fb24c9a11934302327a55e07ca32585e63d4cb100b243517e4352d0a1351f1426aa2b6564ac79de3b04ce26a3d8c7ef891ecd44d3b2b0b6bec98f810726a168080119965ff62fc801992d2b3fb7)))
(br 62
(br 88
(k 7 11 0x4ec28d47f6e248c2f31ec60c70a364a1181fd03fa461b6b22478c483f411ec3e36a47c48d80fd3192607e86d3c8e14170b6be2dd594ee229dc47fe429baffc2c64e14a77124cfb57e26a060add2afd1e5fc3ed5d888f1b028fe4604dfce208e48428ffec6ad7ff2a11e66fe2b2d40a159190a0fec9c6e3fe23dfc56bff371562611636660983edfc13ec22792953f104481133b01)
(br 90
(k 6 8 0x22c90d0fe0217667279c1a916cd1ef208f9301990be7647cc8760087ec00d4cc8be6740383f7323e133924d01e72b)
(br 94
(k 7 10 0xbc009ec0fd89310d50a2222b2fd93fe241593fe3e74c9389ce0244a9c47561f4d5ce0991c789ac9005ce333716b56597b214ecae0445ae8713cb488c05560189d03852e82a53665572633012b3f)
(k 7 10 0x192227f0b2ff1231e248a159324600605cdf23fc603cec2214ab89027c701027ccc9bc2b095ac8296487f4823ca281a409276227a4c0db585290ec8a5b1636a58c9825935b855f0a42be7c961538f))))
(br 88
(k 6 9 0x158851f710a45385265c5e431a1604b62b38af8f10089c7f622b0370dfd6d614230de06dc3ee086aa27e275606f130215888815379c9)
(br 90
(k 6 9 0x2f8bf1e102023d861b51fcac294bc8765f559596eab15840a9b1d140ef216edc1b1f89c9)
(k 7 14 0x192ab0729b8ace38f4b122f8af15827eca64ec6ae9479049bec0c2949028505fab6bea71e162beda09ab67656ab3c96271558135b2b1c5561456cacbf71214457571e03fa3e8fe5b4861d8763f91c6845fb452086e3897ee245616c8d13564284313ab8f812acf2649c5562b893f0f24d8509b12e228c51144be044c8f2baba5b7)))))
(br 72
(br 152
(br 94
(br 154
(k 6 9 0x9912d4856960bd33a97d5f11ebe47898298f5306a5a8f2b850d42b54cc80d9b1ca3f46d28b4844a3ed6a4cf244d0ac720c49ff3752b10c940dfac4451e26866a2b12bb501)
(k 7 12 0x16232a0a9c114c9c9b94438b680b718f0a6d2b61a17ac40d132b0e24da78e51439890630d6957e84a7ff0ec26a4a289a49894105fb8f1d8315105fb718f27f81883f42c5f8f04ae2228a1fb612651210dbe3c512b75035c938dc8be04d2dc5644b3381))
(k 7 13 0x5a898b579c96f00b79066778f92fe491e278c296d7ce7c95303f6228d84320a48865aa0a2b5594d52850c32af801b138b7a0c7800a994837ea93fc4914c26a99bcffa29f5b511c28ce810ced20d73a98ce9247b7e481ba82f56aaf1c8f59134e7c94989))
(br 128
(k 6 10 0x6107f49e07c3f2723607e40f87e424c48ca1f0fc97ec6c4287e7a489093123a18d5e86894f75dd0010fc8567f3fe8b1ab3f826b12b1ffc282c763f81f7fa90fe3f461123efe9a2bc903)
(br 136
(k 7 10 0x55b243f20e2ca1fdc774740b6a5f40e145bb29ba1532962063a2087fa3388b8691b16f224565dd04607e446ffb6d16818faa8db1b06d94559fdb4b72d01f91f379246d046508c3fa6ac5ff6da328ca0fd2d031c42b08dff67ff1fc3fd4a68d2e2b16d0ca9fb0060fd692d1e415e4bf87f2b325c43f2491b1d01)
(k 7 10 0x7e423329ba3e81b680607e47c6ce408957dee8dfb6e3a1940dba07e46c7d541d9c60fd2fc7f4d0965a56ca063f893120f3937e2b0fc8d80871479c8070a11817dc0b2882afd128fe0fc8d8f88fb72dcdc0180fce48daaba8e91e1c47f57eb68490fd8dfb1e821955fa3ac7ee85937d78f2077250b561f91b0115))))
(br 101
(k 6 8 0x102862b20440df888f42d0f63a01272bb71e56e408ad512b110fc8f20faa475e340d5801e72b49)
(br 113
(k 7 9 0x514b00dacde03e26b28f02dd513102961f8fab0bc4781bd81d00938b5d4aedc5bc784f91fb440bd5132f91e01ba9587e43c87e1655a881c9a3a3e96426ca9126ed21fae8d2e32cc28f8ab3ef18c18f1123a0503a0605930b696ba5)
(k 7 13 0x8168aa8eaa52defc78803e3854ba340d5849d4db9ca1c816d61f901e940b008e8a08595e75436f02c3f2fb565b81f0fcd5aa81fa180bd56887e6ac06c44fd80ff4d1a24f111aeadf4072ac9be626a78a9f338d2f461408934740fcb5aa8965b93eacab75224abb77b012b))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed1 : ClosedState 0 238 (0x200100c080000000000000000000000000, 0x72410400000000000000000000000000) :=
(br 77
branch76
branch113)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch207 : ClosedState 0 238 (0x200100c000010000000000000000000000, 0x72410480400000000000000000000000) :=
(br 114
(br 97
(br 136
(br 137
(k 7 12 0x3aa081a6e02813d3b4d681d3304102d38fec92d26e6f18c3d8b23191274e14c584145635f1dc8e4091fa0064c34674f909c05b903c53ab415dc77cc00269050ff6463fb4145033418b00d2fc815f36d7d052ae279317db07)
(k 7 11 0x6878260cc3df4644d8320a3603a6c6f151700d290f0a40297e4340d6d070145382918cbe9084c949187f3727e83a3f9bb88521dfcc611ff817f3291d05c468bfc0bb897e41fa2082b49aa4fe81d314e97e4996d23ad00f91526613c9d68e806a3fc0fed146e4c6646034da6e3fa648c0cdfc97523fc5d6b48c8526886c376d0d0345256258c80e1900e2e0529996f01))
(br 150
(br 137
(k 7 11 0xa441ef0e969190bd7c6c0a209a7123bb98ee0a22841d55da8882e61bf5a7123fbad029cb7302973cb27f85f5139f78f3730d232229b88abe3fb1b610261a33126be53023bc3fa1dc9feef03a4ff77dbfc8a820be24450b707127f905f1237e5e6c3de0133729f36d84f1fd85fedb4527fe58520955c53e61789f7609ed22ff41450507)
(k 7 9 0x330bc1b613924c0539114cb029cafad80283b48266e27af85fbb3917c262341cde5f995b710fe269900f5a3214464dc6f06cb66f1907a326e8a0d836d2098640ec9959b82b416f2901))
(br 157
(br 59
(k 7 11 0x490523014129b851156f6bbd03c196b71019230982891ef0030fe87b78a9084f470548eafb0548e0648c7d97050fd836d05a4540a36120e824f487ec0615c989e662523344261844c645606ddfa25107ce65bc15056f5360d854234703f69b054f6901)
(br 73
(k 5 7 0x711c79402b88865c2511c4a4203d048e057107294cf92480d830719)
(k 7 11 0x970fd82387ec1f6c3109769411523b7e4e90d61e1a03ccb8801d2e2a1e1a294140387a5c544c841843f6036d1280d7d11c1c77afd447d13f56fc8e907023750d7ddb0757d0d07f8232899f2c249021af06c1805237512fdcb5daf44df694641b8693231730542658455040a0e0c226de01ad836460820eb62a5d80753098030d49230509425039f56cde0354c260f236b1945)))
(br 164
(k 7 11 0x3fc641502b891a28d2811cbc0869081e7306e0a610eebb050aa083833010331fd9f40cc45b150eef54106e0f7623051907f03331847f033103657d81d8454070e59c19a6505dc157d142f46417db89982081b78080197c8df48b40908131b013104f5f8fe40fe8bec6c24c0401ad388da08a84500f2a453fd88aaf1b3ba092a22bb9184f7709eef4e2fc08efeaa5970529)
(br 171
(br 59
(k 7 10 0x7880c9582d388e0a8be0a0a8bfcffe13f2e9215711c0a367203ac61b037ca2b9a08a80becf62c728e40a5c464b84b3fff517cd22084f4ffbe91a28815ea7f98284839a08a84f264f5a41b234713c3644a7fc81bd05646ee0a020ccfa3202a6c4a2f83ccdc4393d453b4a289fe60a120281c050140c8c056f016b)
(k 5 8 0x517c95c4213908105a50c206052480a0e4ab61a437db186871052509))
(k 5 7 0x2a46a39082fb128251b1504a3212afa3ad88b1504b168e1226c2ae2096b))))))
(br 98
(br 92
(k 7 11 0xd4586d41b0b62917042a21303e5aa16061fd294a55b03c6c008d8722e652904c3eb6ccbeaa22f0b410462e018598817898d82b2f072ef2f01ea87f40983e4a228cab942b01bbd2b002361513d52f4127)
(br 127
(k 7 10 0x2eaa2206816ac2700b16a33f0155c051c84e2d82b5d28330fd84e8f9068bc53a4c241444640355d56c4276580ba2db26c069787f5fee57a3e46c270a44ff1182a785731003a29b3f0f2b)
(br 137
(k 6 10 0x46260d0780b1307e4609ac5168c20ab845413f0f01b31c10155c1623c26824e0cd044e7e3222038dc27e71847f323a4dc27e700093e60ef6646417428fc3c1084d04273f0d2b)
(k 7 11 0x135c8683f47809837f326a9069e521a5267223c9d54443e9c89305144541182855f5ac119287dc1135ba50fb621f87f62223043f119468eace21f43ea7ec3fa3d1abb10d345460fd55162a8824535b28143f23a3110e21b139c80b7d6ba51933))))
(br 96
(br 77
(br 136
(k 5 8 0x22c2fd09e9c240ce2cbf51d580813de0cd548b01027dba7096937066aa095f)
(k 7 11 0xb60a188460a6614695ea03422d23596e94dc3a8449447e71d5162d98c757dd151d29180ef514ac249373d5ca11f2c0fd828391a28b8db0914ba669d6ad8c6388264cdcbe0d8c29e473fe8d617cb6d60a65418125284ffad5b0096911376145271d22e471540482f788ebf2958d6c01d1ce4aa09693704e12475f08b17310240d21fb4f5b1705146075b472357))
(k 6 9 0x15c11bc87e575f532148a03f7907d897c15f5309214be14e1471c12bbc8fe42ab83a38694aab29428d6dac2755ab5700eaa0ffb46009f906af5615c1f6455f7fd3))
(br 92
(k 7 10 0x14a42cc8162ff214941945fe5220858d81b01948122e2a85e17918062f891b0b310242e296245594a5313264c9cb123ff9325f9b58547045264a55412d22ac2aa046ca6264403856994fd8228fec6da404126e2085f1216309972e28c67ba00706614fcb898527)
(k 6 9 0xe0593aabb8058d929544bb544c2252098224a13ed55dc09de41f6290d090167205be91cee0e4cceee20fc2d2eab85a5)))))
(br 119
(br 97
(br 136
(br 51
(k 7 10 0x987c38160098c0823fc0df52c0ea4815630285d4c0061632fa174ba5031f4899021a02aa0e83543bcd8d1c03f9030d7d4b6915c5fbf1dcae0081c355fbf170be2d72819d63e97fc0167c989262411fe71034b0872ff988382367cc082bb3e4bfa20d5d4dc0051f2fff104ff28ff490d8d)
(br 67
(k 7 11 0x54e4020d5244508fd052d7d0303a5a24ba863318305afa068e018c40197e4c60de262b2fc8623fd8d0543d870ce2fd0544c565f9f301004de469882e168ca5f97d034b9100c963103a031721f558c538b8523ff0a57ed4e55117d9c6f2b5026e29130f)
(k 7 10 0xdf85c004c4067a5f89122ea6102b2a062fa483d7d1c8160262fe23863170f1d22e3b82a982e40d4863154d81da7055347e948151315818c18544ce92b910fe2a09988785f7f53552243e82875932b84c5d2c030492319170647d0b0553a5)))
(br 157
(br 144
(k 6 8 0x300c3fa10524234d40c1f2a763026fe19025136d25c343c36b08de0e30a4ab8251311fa1e094b4255f5329b5)
(k 7 10 0x20a48ca9e3184aa612c7f64943e57c3197c3ca6d218c3c0f05a2f9531fd8c6fa15cb45e3187a4918189e338e877da76b45513e4c7fa0ebe8d8bb4f19c743f6276b425d2835f40c1407868ea295f40c6463046072a2958cbc4c27a344ada0d3940749a5571f4cf91282fb932947))
(br 164
(br 148
(k 6 7 0x1b427c9b42c4104c8ca422bd5043e8cdda59ca771dcc6820170626460cdda980b3115e6228bb8d92a07c8a6c6bb4f97)
(k 7 11 0x15a92d04014f02567dd4afc255312d0f95f061a9456903374a546e5857da1c9425dd0a57e15e1fda925cb8b032c22901fda92787f227918585ff0658413290341fc92858d80846b69aa1e1a2982dfc788d8b54ba9176363fb08ccebb492503311f4634096afa82188453103fd1d18a89fe425004a6d44925cc4491d538491d71631b15))
(br 171
(k 7 10 0x2b230d80fe8d8be927d031d3e6631517c97673a419a52b053042da5b7ece955304974aae238f42f0f18262a60d506920045f65615d5ae90f95a90049147304f4488bec2f4b8be4ac4af487519c1539d244192f05717dbbfc3c0480b17ca3fc07caff4a9b183b95cb84be59ffc03d53887802be8e87ffe913b1603ad535129)
(br 80
(k 7 11 0x13c4680a6d163613c042a8dad8a6fa062881a46808fa06262a09e024603fa250ff5a0fe263fb1feaa808d836890303a030fe8310c5446e5c0044fcc0053c4d8d04542da54c49e09a58019d5f44c208d874f989a7aa84f13250113c7d13d3fedff01497e4ab2a9e26105149eeea60a7fb)
(k 6 8 0x4b160e43604250326d16234b45325af819a8290f00f6ada1058544072d85b3ff92e1b02262a0896d17c34e634a9296762c232940725af1e61aa5395b47))))))
(br 95
(br 136
(k 7 10 0x518c23394701d1912f141402264a2629d31a3df8aa14ca4aaee1243224869ca3ab80a8e81e2e3b80c03cbc5475f5cc7330df4150f01d0f158d1040a3e81a5e287dc3079919903af2273a0380fd0261a077043c132db57d15477100db923968c6de26c79aa80ce80f9b03b13f301631f4dd3ea9fcc0f63151d09)
(br 108
(k 7 10 0x6460a2b9a8064c8645408c0df48b0ff42de8be8d98b984ba7874540a25c1fd1d14d6cc4242947424528ca662c5b030e22303350123fd0daa5132946532fa2a1694c960b8a318ae4e905c45c4f13f62c0ec58971d27e8482fb469164a18c679c044181eea27b09322d398be47f62ba4ad809ad8bf40348c651605ee626b7a20c89e6fd2d8489927d82d2f13717d47)
(br 157
(k 7 11 0x16b9602525049e2a81ed215c648c0c03dc6d4e709feb962d8b7ea061fd1225b3ba7cb8e2572348fd6312f0c73004279d04541d074b58a0a6c29e2b818c819531492eaeee0a266fc8d0e6277eb6294662c4f2bec1fb090288ab0c343c7552ccb881a8df2825a5f932e2d25b01fd03234503c278e89932e2524c81323295323fb611dc1dce0d5040d89495747)
(k 5 5 0x26c2a124596c23394702a3894b982a05c565))))
(br 98
(k 7 11 0x17e0fc9f20d8173205a220806052357c53146284c74bc39c095c4085c4c029cabe2a5d28daa905c12ae07ee21fc0b982e1df62a7e12262239cfa03d9416851b036ca0b310042f1682a36267ee605a1400a9c4cfc240b01a260585c52b)
(br 96
(k 7 10 0x2bec6fb033898222dd54bca04fd358b388cacb450305003a9bf389f8536082a14493f092143048a03f5e5a99021742a58a632a152c0c143901c6b72236741b39791045f039ca4834d4df87d4b71033fc5)
(br 93
(br 142
(k 6 9 0x12e2d8a80c0896982e91917e5b1ada104b4be41cb928044c17d752319a507d2319012c68fd02494090245f618c63f3090652423d24b9329)
(br 137
(k 6 9 0x1504ca57d057705e7e92429373a05f6c62a07f3b2a1d67426ee0a3a2b42abb8982fb9d054f08c07eca407ec460b291ff8bec4bee9bacfb2f1d2adf30531)
(k 7 9 0x2b94eaa6895e9432a080c9b050ea465c968daf27e0b6011d477cc153ddc459a8b62a5485c94772782fb315509fb0c8ca4662018d42a9e15be94b982a54a1474d49a9282a0bec1554028583e91ba8cd281974bc42fb8b1e2ca05c8c255f35576dc5)))
(k 7 12 0x27db885217c18c92e0a8977d47d1031159705d1c242393c632f0226408bf353722c640100e044c77054740f4f0dc1fc18e82c0dc4445f5fa049712f8a1712b9c0fdf64434bc4c4bd7cc86216f4461bf030f7f0ee1d05bce9e2a0b60d772d4bc551c2d12e2dda8a995440113310bd3a00f9a51f4c4bc4c5f9ddca04434bed5443f67032b))))))
(br 84
(br 98
(br 128
(br 154
(k 6 12 0xae222b04e561481edf90a514571d25257e6047e6930d4c9578c645c2307fe1fd0289408d88ac34ccb10a4ac27d8ffccb13fc4516dd8282b7d0886e9819a28ba14852bd5855572bc5)
(k 7 10 0x4f152ec9c216d53c0ee2e029e46001191ffa7b0ee87fb1dcb14f61069c3fc1fb3fd809452ffdc85a0fd85ac29f760a139926fc83f615c44272b771704eee139bf437ea28025889c55bf21222eac2e57c541))
(br 150
(k 6 8 0x699a67705a4f96aaec0c334880d0905c64077727ca08085a0c8b4ee3b8b61f682069063376104644577d511)
(br 148
(k 7 11 0x2ee1c5c19c934d948b00e06665849fe410cb97769e4f9488ee8513c13d94049fec262a0883030ff672628ea6496c3ed3eed2c1d0753c048c9dc32954129ec24ff019b2affc0607eee4779972d3c66ec094111)
(k 7 10 0xe418c024600dddc81e8d009176105cbfe029e3618c04010912f15040d2aa0c9218c3ed4bb0697cc69e17c3c2bc9976ca1a0ac8d764f044036a2fa62aea42b4bc5030049e031dc48a7fc6a076a0ee9e366486a2e061fd0c51d3153cdf208dab086a3b8378d8a198770117290322e09157038aae0ca661e39c5c753319c94115))))
(br 101
(br 77
(br 154
(k 6 10 0x25959d208fa49652014b5541380f38b80d46f96106a5313cabe27fcd65a418b418fa4a5cfca0a45f2f2468e3484112482c2892d7a8e8176b2333)
(k 7 12 0x47232fa0c22cbfe3322f8c9f6712d0361da09388233151ea7196b0828ea074181fd00584b51c7417e3693e4dfad32d1a602fff47c9c46d2f88c9f7ca138f516b08a8012d02969f88091a3bc80a3314c0a0b585ac8ec61a85a0a16a38081fb02eca07413d4be2d53c8e412d611549))
(br 72
(k 7 10 0x27801616d61a4ee807f49e13fcff62e660613c6c319197c0c126a308928213c061fd0222e01bf83917f5b519432a48ea0998a9ce6b124795af79c95608ca6c4b5458491d332ac797f4f6d0f23bce020b8391b7f1fda274aba482907ec8969493fc84f2379630e5893507f9893c9ab2a1fd03fa1f4df39604fb170fe89e3b214df3972a79230347)
(k 7 12 0x360201c741403ec9f6110714f11bf1507f076101483abc049f69e1febcbe060442a7ffa3e4558093ec15fe9ff11c481f2924850495636bf80bca388f93949f60dc9fa55ad8c64631b957c0c891e80a55c0da4dcab5b03957035f451766300a7844b081795d6792723881588ae241e5b7dc69557f032dd3)))
(br 95
(br 108
(k 6 8 0x155a203525cf7e00464cc309683c7509c6d4c2401e0fd03350ae282d7d03c06c200fd2303e531489194947)
(br 143
(k 6 12 0x3144a1304cb512a9f1826003e323be898684fb35435dc0183f4721cade2df80577033034bc571009b0a387932ef6209c8e4a1509)
(br 150
(k 5 8 0x4aa60279c0e8e3c868614f03337eb086607ca79190644106584b4195f77)
(br 157
(br 59
(k 5 7 0xbea61347092d617fc4941091251c346b036821217f44263ed8a38785f6b0464fb5377)
(k 7 11 0x38c6400eec649446808320611da469150cc05bf2da17c9f73200c3b8a80dbf20540cd3c6fa4a9e42377070d7c65362a4868ee38e2d2838b49b86a471626a3880b4835530240473808d51cdf25a738037f1ddea694fc8db7f16278484f13d8a06c3e40dadc57c035257f606bea2b6a129c49607f4540c1a87f6c2494f5b45))
(k 5 8 0x969261350e2bed78a1053f600dada4cc03dc40fb13329)))))
(br 96
(br 154
(k 6 9 0x5a0074c68ac4b4abc585034c55f0da0d7f2d01a0ff718c8be081ae5055b5e2f2af85fe57a8c853190d6fed30cad78bd62985f656bf52d450be199531485477957)
(k 7 11 0x6ce417fc6c9c006d414f45636b0a27c104e2ff0ded44aae8e0b4bed300fd9bb5998294a3888e32d214c1c1f612af8472d451706e5f0506e0e1c7820f06af9511de55c0954f1457968532d0a782570d79478501cc2199681119e5123c63379274f))
(k 7 9 0x18a138480d07d80a01f6028e0684949690a29d571406b180fea79284af9d204948495b04868248ad3aa8c8ee23bc8657d23d58aa034b4298547011252d01a5a7907d8094b6553ca579290953b1)))))
(br 79
(br 101
(br 154
(br 127
(k 6 11 0x1a318347f217145a217e92627e8e463d10bf72c551564c160481258140f258bab834c99980593079c8d6c433948277a5549fa5a304ffd3785b624fd0d2b)
(k 7 11 0x1263faa82efc45fb16408ce561a4fa27f8b58e44f0a4ac1d6fd80d8868b165112d63a158d762d21947f62461e6608cf47ab94e589830ec6a5891978b1532c4f5e434e50d6541accc8ec46902e6663236d0f05323012d47))
(br 149
(br 77
(k 6 10 0xccc129a2f44027ad17dba55469470790f1d1e5a4cea6fc0bed5417d999837e0f6b46d19867e3822fd09)
(br 72
(k 6 10 0x1bc5213c5462d20e8c554242d482de208e8a8fe6202f75293c8b47904ac5b474fccc4a83cd4dfb6b484fb13691962168bcf2da951d47)
(k 7 11 0x4827e9589e278b127c9bedb4319305f627abec1f83f44f0537daa80d949b6c4cc242fda5b4ad149584e2f1e674f51cb40aaa4c62fb1d427c0b7fcb113dd44f8137dc987e6ff92602ba83a7e6fb2b427cd88c783bad21827ba21bc9caf4c37d8adbf15b488d31232c4b13d158ea385693e41d3fbf144ac37c184f967075446f05b5a9e7f2bb1330d)))
(br 144
(k 6 8 0x12622c563a02962054f6b1021a0f39331f43a17c1c0a728e189ba1becb440c9869383bfc5f6810f630cc330f18c37a0c981dd5330db109)
(k 7 9 0x62ce0ab5ace470cc24b4c113c3b67d12048e4099c26fc5111c09dd19c1d886862351160e510eadf077622eb4f3470f22fb09531926cdd330e40915412663a7e1c9021262204bc5509105162e6a07f908c9fa3f1d83075d42d46e54356d79470f))))
(br 98
(br 149
(br 77
(k 6 9 0x75451a2a375c10164fb11430df94bc85cb6a296a49ce5f8122e8a3568ca40cb52eff60ca817a96d3f0f304128baa6fce9a304be200b06162fb0913)
(k 7 13 0x2f44452fd46e67885f6a333ab102e66e05863199f8228d815d441a2cbf40e17a212a821605554667e6e122281f868ee8a3606b299805f6a7eea1e52739ce8a2293841333f00a27ed18584d886e0135ba21cc9cdcfc139bae417e9cc949582082a780589868a40b85ccb98498a89c2c273f0971))
(br 154
(k 6 10 0x662b0cd4609425c117570338bd10cb1769bf51be8c85d8174d5d6229c647235bd0fc3f0589ac5f6ac399ab88e61cc2c4c292b06e51baf48e34e3200aee2e0288de917d35755)
(br 144
(k 6 9 0x7104d43c26322e01e8252390fd55cc065b4e40e9faa998050b2b805d527f9c60d8b962130b06ac627574117a822708202de9e7ac05571d3f09)
(k 7 10 0xd133ab13346e3550fd0220938481383a7eea2309b100555d31143f071a84ab94632c1c2775830fc0a4f13013361f998780a048131ff370240a4ff016e52464170829e4e05710e6e20e64e2eaa1a9260a04d0419bb270925))))
(br 96
(k 7 11 0x869631284837092f94a094248c255f19170c55fa317c0937192441b239b8ffc470d28e722484e08239ad5916ad1906b16475f0301a3fb047f93c97e09ad1969013f0be122f8793701d5e2892791440cbe23195706e1218aa872818e45899b4c05a4475601efc12007ca4969371caea46327298a312f024940642fc5397d35457c555035f45)
(br 105
(k 7 11 0xb002bee88a42e8c0a42e8d8c1dc2e8c94243a968ee2289de45a062ea7937d84c5a01495dc2c0bb480febcc980bb4f384f05ff3fb6ff8751d05c0a9eafb930102e0ffe4d4aafb631bfedd25290953)
(k 7 10 0x64d4a32394623948c80882152041445804645ca70aeb7155428c0c3205103693716b89a818d6a2ce24e05ff8dbb939281b20bb85a18da46dba62146825a9e2aaa0589199710264a758c664dc13ee8ce95528f9c640172a7b462668dc4770f4bcaca319290173)))))
(br 74
(br 154
(br 142
(br 116
(k 6 10 0x449a9c28320be6148557bb01917cdd8521904fd541a28fc354c0bc645f2459f9e8362996c3fa13c63b529350a6b52937c88b6d3f0fc9)
(k 7 11 0x83fb0e43fb611fc299264bd6d48564b2c4b76216d5aa13ff6a2561451b0358a0c9e8329206922939206d890a429be406c29fdd90a216ec39c93707d1324c38af760f4bd2393e2360fc3a0241924ff901b1a1fc88fee141fb121c61c0fc92d44e3f09c4983f4feeda42bdd95e319ce4ad9921c592b145f52c6247e558ae5a0dbb8535))
(br 127
(k 6 8 0xdab08957abbb5884a869fc3c1abfb2c578d630762ff8b411d1879f8e865449c8a30f355fc9)
(br 117
(k 7 10 0xd2fc28ae710bc0f15c4c36adbc8906b0dab2154f0406a26ac00fb0df168c2a9abdd86a8907eca2d9c4d48516c4e080f3501fa079a87f4079ac28537f612fc9312259fa2806b49a85bbf2545e4b71853b87)
(k 7 12 0x14a98461a1d9283b8712f242dc38550125e4cfec351bdad8c13e48e843d6b48745d9a8ed6cf15391a98f503f4ca8a231dbb8b813b108c3f9c614716d8d1fc5e326fc649f8ec88090e0267f0ee2962261c32bea8ec5ac34518de5e0221cfc729608dbdac6410bc7a2b18721c0d2ff8be0d170543b0a9696d653f7fc90f33))))
(br 144
(br 101
(k 6 9 0x18c695312c7a2c52202970d194360e9f879980c834f65c74b697c36b9c64be1fb0f39c1b58dce2fb571cf2e3f0d530903d5893fe1a020907e1fd03fa368a1b8395bef0747)
(br 95
(k 7 11 0x2da140477531635a7d1b1146a228d614776a1dbd46b3e8d80e8e1fd01fb278fa3603a3868748a47fa0785238785307779730cc6013ece4bfefb8a2b42f913025f46e4407f46cca8a62817d8e849d90a1870b72234c65ff1d07e87fc50e45d94628e891470903c914739ef073f)
(k 6 9 0xaf6ea7bb87e63185c61b1f93e282506c9e1d0d63184552b43a1a7e4e1238824ee2381487f49f60d0953b10d43046664048c9dc4e9499b16f)))
(br 149
(br 142
(k 7 13 0x5205886b1afeac1953c1bb11382451a8168fec6c6a4e3884c84d3c920f7158da96e1418a741fa0938a2cfe1c0d0c9e28d1df28a03c740d850707e81fd0327a9789033c10d12a1efe07f2a3b5722365789d0b86c29a84a86817956d0f13c3df103dd46427d84f950d5323c9)
(br 136
(k 7 10 0x156fc53a33b807ee4864ca1d9387f02fbd11901f2a1b920680f0d71871d33116de0497f632ac078764995a97f1da3c9d300e8ff4344c3200e1a3a0680f518eaa8cc67240bed541d0d5309)
(br 160
(k 5 7 0xbb1dc8de854f13c1b198c81b69378480d0ce4e980bdf9d80f0e6f7727)
(k 7 11 0x8cc46a5f86a1fbe90235308c3f662ea08d7e37ea0421c5c1aa6ea00fd878ce4f4988720e4dfbd21dbaa049c24009193d27c9d32ec024a442e4d7a79a8a60eeffa453229958464868c9bf190668c648ebf998a674e484988c90969812d3e3091554984b4ce4a301b0e3fb0b50d911fc5f28921c2fb3dc933271b))))
(k 7 11 0x310184ed554dc78a13e5c1daba954c249c09278c429b8c66c2198fec9c6c21ca4cd7226c5d0a9e0762cc41d876a6124fba15cd41c61434334a09c242789fa07dab186a4f0b6200fd35170d49c0d53c4938d3c9907eb18e34f27b5858747))))
(br 69
(br 144
(br 98
(br 136
(k 7 11 0x5e4b154042f46833ab011be74404abfc028084107e814cc028e8483807d879565ee62ac074402c04141ddb45c1d05070340d2b52b99befcc2f0be34960e63ff17d89575b99950431170aa1ff0501bd)
(k 7 11 0x628ca170ff89628818969e09eca362792cd60baa4ff019010ee02522e0d4e63fd0d46581b9bec290a064045d86d403c5cd44b730e62e06452277387de582e730d7d637dbd5440b8084ea205c04d6cbaa361fd01c6a36a44b90d7aa9e2881e54ff6160667fb2be572b5bd1ccfac5356515d1a07a59220da881feca93cd5ac0cc382c52022e01c5f1a0d53c360202414d5a36b2741))
(br 97
(br 82
(k 7 9 0x16fa320fb32161042ca4041f83a644a02c1c0b7d191a43f1d36c02165219827bbfd7f68167e816dabe120028216059bec2ffad4050316c6b1285a0a2858939dfebfb40802177a6e81b39938ed0403250d68297054f55)
(br 58
(k 6 9 0x17d5a72310d30e5f2d8190211c07cb9cbda80a611ce8c208491c1c749c0fe8d4411d0fe0ff6e8290d91d9f60ca880da81afada8037d102b6361fd313b)
(br 138
(k 6 10 0x551958407e1afa320ff512c5537caf80206c04fc1b970fdff200b2a026f90b0630fe849d60fd8dd65615501fd0b1d80a7e023a0c28a2e43ab81fd4b858af0187f45f613b5b)
(br 42
(k 7 11 0x966b1acdf212cd4aa0b82e6a056b690366a25d1897021dbead8024b5a85a0eebfd400236175faa1fd02c6673002762441476175e8202cca8a169a80b6d3b15a3ff148ca6639076101252948b8079cabe455c1c83938ca3a6bcaff1e6b1af91050a41c2e5d3c32a08fbea069f9ea1dea80a1b6b46d717f3f8304707272c4e9010b9702c0b0ffbccaa2138fc3f6507611d)
(k 6 9 0x64160b8fcb43b1fc18171b1a8ed8483017068a7306fb07f83f55b12d0b6c23d4b43b0058ebc3fa058051d85d784b0d5ac5f237d96a080589dbffb62b55e16021bf4821d01f6290bb1974feb)))))
(br 95
(br 58
(k 7 10 0x470db9cb812c50dfae70a07f401973b3146609314123fd1d60e7bd4655f43fafecef95073f0ec588bfa876277aa0885d1589c4c51fe9f4fc0c1ce5cec3968ac4fcc455b9864170aae6cf97390afba2005a239c297e2efab6267141fbeca8857d1f51c6625cec7f8b5ae20fdcc1701c07513f0fb1b5)
(k 7 11 0xfb5852d0e65a104b441b9cba7f581a8efd433009f968837aa3cb988f50fe81a81c28ec01abfc575109f2e61dfa87f43b2b86a061d410fe3a3f812fa1a7e5a06b8a2143f6e60710a4f97495c3d3c1de287f0fdb981aa207009cb850f1d9795))
(br 105
(k 6 10 0x12e122385e3107e0e03ec4f90b7709530370a1382f371dca617aa05ca617ea1fd02f27690e8ee3ba985a082f270cc8e092d10bba4cb18aa0ada4047fa18c08d9f85a874bc9c1b859773)
(k 7 10 0x312f5b4280eee8c65c2497034be5efe1dd44912d01febbecc440a883cf44beb6fa0f9b52f2b013d6155cc0bed8c24c4733f94a52be8c9794e451f48e093d08a6187e82ac097e4414bc3f41f20bed02c62290a0f9b54f7753)))))
(br 149
(br 98
(br 97
(k 7 10 0x32199480d3a5b46430988ee1281a7948b8292b270bd99831591a0ffd8c36c188a1a661e3484145334b3f00a62208153c1ff84f99904f9d530948550bec0a3ff18495b60c292b0667e1f9a4640d374b0b)
(k 6 10 0x1cc0d39c187104878a913c97c77e1f848cc380a0fc0f17d9889c13df8821a9e1fbeb99620bec1b46675604f7ee6291cee619755ce33d213df47d738730357f93fcab8d0132fdb90d2b))
(br 97
(br 80
(br 138
(k 7 11 0x1b6bc1fd8181b2b6bd541f600c1f230d69ab5e52748830357883af67cd681afa2260d84640fd8895508c9fa2be0c3fa3fad8d8962376e0cfc118280a37daf40fea7c3ec0e5f21b60c2b6bd541f6077eeda6e4188ffad356bca7ac0b92805ad03fa4a016b41b25d54f04a6e9604fcb0daa9184a1fd3b95)
(k 7 11 0x1fa585b1bf43706224ca3bcb0d93813fe0cff6118ab2eca17050611de59382ff9187fb4120c2e659705954f04f83ad2b5d20d0963fb40b69b93236d78775ae22bd3c2556abe0ca4658652c6520c5a0a9fea08c32b595e0baa9e2784a4e76368fa354147f63227b8a5ca8180a208153c36a0811a7b6829d899194b77))
(br 108
(k 7 9 0x2f22452079bb0e584e032245237318303107daaa64159194b98314c918eed234da4179385e62aa05f91d550bceed2cf9ad106da1785f0732fa321282b07daa83ff15948fa611debc154c43cce77ad6d2d)
(br 136
(k 6 10 0x2a866461f52c338b43507d612c340583956905e8b8c636aa1960c630d3323313b88325faa54ee168f34bf50346641aa9886679a5ca8ffc05113077a3d291d)
(k 7 11 0x1dc94030953c398d98ad8308c989184f13c14031146cc48c311d2903b83e4146a9e258180c81ad89e0f233104f57dd695a1a27928b557d85f6188d855156b55f62503610cc3a69e93b948b816affc527a01ce70606c74b7d6774f0640fb0682f69292b27))))
(br 95
(k 7 12 0x3981a7e47024e6194826a024e7964e41877968f2a9e25808e14b53d1c4f7321433869f9990625b39cfac08c34cc6108cb51ce72a060348cad8b8967e39864eefc3e91c3401948fdcec41d9547424c4450bf2b64cf181e58869983d7f01fa67c87efa1a1ce777e325887a3831748fe44318303b1ffbe81b98189d89c3b3cc5feb93f1d092f)
(k 7 11 0x27e71c5fc3701b1b220a5f5ce3ff0069e3ad3c1493e4c60e6405a086365c29783a85bf027d5690fc4e3a1b562644f5507d84a9907435c48103cfeadfec401a4f7304aa83ec0f06948e91914a3404949284f091cefd54ed4cd30abd32d0337f0668b565a1f8cfa8183d47699a65596819780c8ba2819693f31bb))))
(br 154
(k 7 13 0x6619b4af44b27e8bc38cae2d632c3fe18c5c07fe9c4f176906f538797f607e587fef61c1db1b89a81703fe766a07fce92581ffc117058c88e3289e2e6b0e13c3fe25d18ae0b1fdb8ad85b3289d3c8dc506b4f5b0d69e18c1b14ad0f0ff8baa8170b68fd16c740e8ff6a51d8ac65883b77b508e3fb5b4f85)
(k 7 12 0x3a2f3ba389e0ee18aa32ee988d4294bd2a3a074bc0ffbbba8872327831abec74bc63968e2e239accc1b238caeb4f3780f901ff62c69784f6287fc7773970654d54730bcee8ec585006c7797d69e0dbbcb820e59dc719ef5a7a983565a78bcee8e124e13a5425d5d4a1ff0575309628270dab87ffad3c06c3feaa620829ed61c5952dbc19588553b530ec552709f2eca1ff7705))))
(br 64
(br 139
(br 97
(br 59
(k 7 12 0x28b0827eaf45cf15e81e49a922c9facb0e0182e3a2d52595c5ac9700f47fa7ec07d49b81e97bd03c9fb0e3081e82e26a188143b459384fcac532c64cc58d8062714d8d169e06a1e27b5cc8baa84e31a481502ca92407271d08ec649d88531fd93a78485887868640f08c34a088ddfada1bc9fe2a53c4e83aa5181b4fd86227cbbf619901)
(br 70
(k 6 9 0x29b0d28c8ce160128e4b29af9d8c22ec240555eb154325dafca9460b655840c58a6554c40f6f57)
(br 147
(k 4 6 0x2e0b6b0647a09206161a021d81b972709)
(br 180
(k 6 10 0x1a998701c6107c8c8821a81821d24d5041aad818ba2861e50b42fd8f57d255c0f15f0cce2d0aab56d092060523b18ab86be7613262460ef263b05410b)
(br 191
(k 7 10 0x752184648a2e23874621a85c8e06ae0245a819aaf9d88b1912fb192fb0a8c473b8fec9c55438160906d0b375543868493504e3a12ae0ec3c6314c9c257ddfe0d40c5f14c65941aaf9d81b310640d93050bf5)
(k 6 10 0x8e26465568dec2322f821b45f530c2be1eca8a17c0c622fa4ab83ba080d7cec350064f3513e082785c0cd44e8a25fac23e524ab81e2d354019ab080646be76ff9))))))
(br 95
(k 7 12 0x1c76260827e81a28e3c10061e5345d10068a71e0df813f1b0ab86bdd027e81fa6545411181bb8b80300d95ac0646cc4192701330462e05f8d6c0d13827e81fa062e6a2c41fa3b0d49c046317eee0fa901d6301fa9f6a2e01fa0e490d85472649927d83a3b93a16c427d89f91df04354c27e085e4e3201e3a05f8c6f7fca7b082a379389e1d17415709)
(k 6 8 0xd63332012ae0e16d2c64c50042d1c57e151dfeec23824a4095f18a095f0b4575f19bb530cc8547007a794a981a05a792e0b77a509b1)))
(br 166
(br 140
(k 6 11 0x126f17acb03f45c0cb50041293b60b85cac56ad64b0ff818b53187fd240f578491713c382e6b00dab78d8492b578b5af0a65a56df9092564ff4f)
(br 128
(k 5 8 0x502eee0fd05c6f0596b26171fe84a87fed7246c5eb781ff7765)
(k 7 12 0x1dc937803f25258c0fe78706fc901b51b0928e55009d81ff0c553468bfc1b0365e663aaa06c1b051d090369e27ed8588d9983fd93c1422d88d87fc5fe1d9b6363a021609293db3fc84fdb08e121f808bfcff603fb501db002923a0fd13c0049c241980a78bfc2484a5c31a7ad4076c9fe0e628a64903fc87998eaa8de5a96adb229fe499711b0b838cf57a3a6fb5330165)))
(br 136
(k 7 10 0x3fed30f8b1a032b18705f61e663a0870d028e99b1614470143b58ee80fd1e61a266c4bc7f217db18e84807fcc49ff912c41d0507f0ffb6cc4631d1b0b1ba0bfee49fe1321fff33183b620fd070170587fcc4331d6501)
(br 86
(k 6 8 0xee068a6ee1948e62770f870563d0accc3491e5c90564e6315e0b622f02e7ab29495c166232816a21597c160eee1ff)
(br 186
(k 7 14 0x36c8bfe486401f25ac24e480a3b14350df32020df32028f903b5f49265befc5f0b6545f497f09c520d57cecbc3fe648ecc900236473243f69f901ff99713252c1911cec5f6648ef2efc8506a1ff3b2f144033532a1447c90d11c0385244198db28083657a781ff1f54c5b4b033517f5)
(k 7 10 0xd84f1b170772c1d378284b1473e4a39324d94877960ac6c0b1de597829d2c989f362e06b47eafcc80b57d8168fd557f0ff83b83a78c407ec0b774f3acc46c37dc8c44b1dc053c1429859ac0c03fe6a65311ceb12b0025309e3004cd3c0b358468b83b7d0ac5f2c3fe6a06c24ff))))))
(br 97
(br 154
(k 6 10 0x17a2e1f0e7135089a94904928d49e3622f0e4cb8b5835f894e2d26299ad3c35cc8baa848c49621e1a04e5f91251ff5a3258927523102ede0828a0a169e02c7f62f279901)
(k 7 14 0x9f2a009884b8be5d69e6f0231701311fd84b8ffa47954f378c47fa14c92be0c54c139e8fec17ca9b524641528ff8317a44041d0a8ca9ed732c201e9787389a809e4969a913f45e1c49716b2a427f11ae642713f6c613d8447f93c1e2ec55409e0c2ac214c9d3c9212ae25c144b80416e402c049c4bf592e360aca2a81fd09d042455dc0f5ae1c49710f40ed3ac54c634909a5))
(k 7 10 0x1bc0100436e64702a4eb92481fd488c263154f09532941a4cdf8c30f27d877e34580f1b3b84a9801b58b9161704fd03249a849a9854725c1e25c749fa1df454c255e1c1ce1f0e8e5294b2a017474a9e1201606a62381e6113ec8500b77a46c0f03990128597a573b1)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch333 : ClosedState 0 238 (0x200100c002000400000000000000000000, 0x72410480410000000000000000000000) :=
(br 114
(br 137
(br 136
(k 7 10 0x3e98c69a6c1687f337724585b368fd9d8903a8b7d0d24f4e0a0f54469ad2e88c631a6b4ba1e91a68ba1267b16460e4481c45630933d9d8b5f4108c93022dad204db456f9949183836e5f6528fd3488999932d17)
(br 150
(br 148
(k 6 9 0x5fe6f929c588bfd057c9d2cdc429d3fe71935f1120e2780e822ff099b39371ad69166895f126535a14acc3d51110a5ee51071d25c9900fa6b22ff5b)
(k 7 11 0x7db07f65b0fe8d33a02ff1841c9b8927fce8192fd84ff0703fb27fb9829158520ff67f83d932b80f9291fd832a3121fda10bf3a07f53ae609d7ffb4d68e6075f27f80e4ec4f7a081d16a893a0b6755c1694926325f12274b42d53104899d3d0526f90a4328fd18c823fb2f731b))
(br 157
(k 6 9 0x2d80407f4b60df9db07095ac8d04542df99deaf2da7a3815d9a26b4113682bf329232b45315ca48c6413db4072923970029e11927df722ccdf2431d2d05)
(k 7 12 0x11aea091e2c894e81fa04a7b168e0d247160474e4ab60a08e6c8b0d3169b4f5d04f258b4717c0a5a62c03b4a79182abd084eada389d37c8b7424107d3d8b2d8e8282a45a38221fea6407f92832b20aae07a4736010d6822a2248b77da7f425af4726ca78b26487e85fb305f7123fd3d0bf660ff01c5fb32b0d28a811e6d30fd234f052993))))
(br 116
(br 119
(k 6 11 0x28381905014f594010141597856a6269e80c985282a28f594a4054f805934708e05a12f1420a0e860c934168fb673a7a0dfe6d14be82b8d01073f1144b9bfc976d5b1b452255d57)
(k 7 9 0x1acca1160e7e6b03ff94878132945650fc050bb5802a8914f59465f45f8bc0e8603fd5c250a62e8a4c81c7a8657195b0a6651fa280e8624d0c5f8153a7a19839fa6817d999d214fceb45c029e81cfc07f605032f0ad4c07d8bce6358151f206c56afd135df66ff3d932901))
(br 81
(k 6 9 0x6b00e86575b0544e3eae8c9320141945f67a4fd2d145125312617f307ad290101c0701cffa7ea508e1fc8382e8be41cfc2fa381d0caeb201d94075f15c7401c5f69b595d2921)
(br 60
(k 7 9 0x228930313b589a0ca288217290110c053e83f05013594844b880565210140e02535a3a019f40d81b89261f8933f0565210ce360280515291d0ce36d2025a0b49a2fd946514070c8074d21027590523b8a18320368e05712d575b)
(br 144
(k 7 11 0x6cca086425fbef025dd2907c9e8365ee6074fc1fa68ba8a13fdac5f2eb7e5041c0828ab601d95746420a288a1fe50c56839fa6803d6b480a3a5d29010437357c81db3050b4ba0e43ee0020b89cbf7660a2cc643eb5afa28260864e6ef79ff44507c9e8133750c84025ee60ff)
(k 6 7 0x17e1f9322ea6948088903b583f8903aeb8849969f81e449cf75748429218e25a15c4e4a2bb68ba529a0ff))))))
(br 64
(br 116
(br 108
(k 7 12 0x2393c052a913f415558c5100b5a9e2e49e0ac60222044020a01424330147250036b05abfec0c82d632fa0cad83e828e83def00fe62ff014749e8e122789f1a6b037deeaf49f5a208134d057ff8eaa84f63106d48f909e026d2db73e60fdb52a51b5ad074827f90115)
(br 58
(k 6 9 0x7e81928822a2647b2a078b948a60e906542c1504a159307f925a105375740021543f474164c0cad85b2505a14743)
(br 68
(k 7 11 0xa8ff046d0144c2c9e0fcffa1e82a2e0051cfd043f0a60905c04153fe97b90562e0b4f17c856a502b82291701713050b01d0915108b927f809f9bec298b82a298285803ec04f44700898415d533f95)
(k 7 10 0x2a2e520b1768455528a4ffa1fc2c5d30c54a5ac19608328a04554629093f408822cfd054dfeaa7e16288c642318da6fb2888948284ab5af86b510067c358be4b95110ed72aca522399436aed085da13fe830e5c8e4b420a860521f0e00829f9e822095ec0a2e4145d149512a0b26304454c7b0a87948298b9040aa087da82a41953f6f))))
(br 95
(br 134
(k 5 7 0x14c486e93fc1e978dc4938fe1b11c827f0700f3def893f007c69ad05140fd565)
(k 7 13 0xad038d528979bc0e2e1bc1b6b41d3f6027e25cbe7a248383f996f653bc0a415edff24faf850eaa08be87da5ca486ca13eff906bd15fa280f9c107ecc81bf45043c86be2f8c10f17cc948b972050b517ccc820bd806b4f47f611c3a127ba10f41c9c944719cb4de1e81ece0ffd13e6b4f41ed695939ff44d1ea2966598e80fb0cbda187a15d284d27cde1e3a8fd2921))
(br 81
(br 71
(k 6 11 0x4b088380abaa5e0a9f084b24bb7e421c507273fe92e0aa7cbd0c17ce92e552bfc9c048bf41c219f2903593aaac85527153b)
(k 7 10 0x7264b43a4ffac105e2a765a044ed2e0883d6aa84bd68384717c9745a7e4321144017b5680200b484eba0e07653012245f33a0381f2004ec0e44df8bf62f9272d290a4009dad97e2910d082a3b14be8b299224a4fa072d007ca886b3b1fd81c54359dacd6827895d19))
(br 60
(br 80
(k 7 13 0xa504940646d27e8a4150447e9fa2803ec165c03ec2907fa9c9fa82049ff984d014a65c4301624ecde5fb1ac03ec649729050a125416f089290101424ec1112a241f88a5c15c45fa1492e1a282434bbbec9f22900236154026fb533f05067aa972192859bd8937f8999b135a226de93f44d332f)
(k 7 12 0x3d290a417de96ced343b3e86559a112cb27d0887a52329f422763a0f4a4a1437b190a47e6a8ce7fee339a25fea0ec823ff50b2f5411fe883b33033113d17a08ff541aca476b31232138193d2997ad04ea10942532948d676076a065143580835be8a8c9d9a2a529416f))
(br 137
(br 32
(k 7 13 0xba6b4104e4a09c026b25331b0528e208a86f27dd11c2c8e8b9f8496aa083a410023a2e7e0fd0711c2a0aea90c0e8b9f9d86d93803730ff0b6058fec9c05939fe5720f5a47f92104f0ff082d25b3fcae496849d1384993ea87fa42139287e02058840221a4c4e4a7f900b0759b90fc3f27151d03a7e2cc9c533f2d02a4ede2ff05)
(br 25
(k 6 11 0xed34292b4640a402d732130b1d2d217b1afac825cf49c3d47892867c1fe875423fc85fe0bfc6c09ac8527a3fb052103d3f13c9e25740fec44985f23fb40938283f0e89e8fde6b3b15)
(k 7 13 0x155f86b41252fc2729804d64a360035a3210c523a6b5f14c5e173e1287e1d012d7da8ffd43f2d47150584a156b3b064208e9fe41fe8ff217f9082ff010df205a0929e6211049493010fc5fe299660372360ee743d270aa1fe85ffaa421067449bfe53c0413a0928fec1f89ac4348bfc7e4e2a0a0a4bc5d4d0327a8e03229ad252eb58674d0189)))
(br 144
(k 7 10 0x2c864229aaea828d6105ac058bfc154d146f23816b34b829a214b6a5c0cc4c2f55042e99484aa0282609b6d6809f8383315a7e9a4c869416d21948088221948cc413f553b186a607cbbc3f6f10c36be9540b01d5050b35f3d09415754142d4d1401f2fa61d7a08336d0c8865202005c3fc14750c7e32817f808742cd682aa760ff)
(k 6 8 0x15bd216d188b887a7f2107fd3f0daa6164494a685912ad94a0f92243593ae87629f53d2959c114319)))))))
(br 99
(br 144
(br 60
(k 7 10 0x723e5042e2083b2ff0526499ad027e601e4cf41f605e4c4163290915a820ad6f446306d6fcc2b104a4030776af301c9d06b6f5547783e45705a5c140b2f08e5a004142c1c84470181da0da8d653a3939dec21e97e7600a4cbeb47f65e83d0902fb3d01ad03da70901341ad016930554440e8286b932b404bfdb4115be63d470719)
(br 150
(k 6 9 0xd68a0a12e12074bca6aa0b66014b4184a4b4be8a7605fb1b6e978498db74bfbc5306cb422a0979db980b2e9f8dadd0051cdd730f447298fe4fd8447027fa092e0a6fb6b2b07)
(br 159
(k 5 8 0x8e0e050b76a1d019dfb84f0087e3a1fa383a470fd3fe0107e8384f013b61)
(br 69
(k 6 10 0xa405143b3985e5e94839582383908760c9f9e9728a174fd2e238750cff23982e2e874fc1c0fe8fc8677e6064ec2da383dafb88a2a8a4ec05cdffdb0782db501fbe60282dd0761)
(k 7 9 0x2e43f07e82e0a0e2b4640917e9d8171f8385276c20ae168a0ca8cec1fe1785b1bb304117328be7ec20e1697c2d07c82da0b0839d807af39877ea3987e1eb083d681dd18d78ac239946760ff5f95b5)))))
(br 137
(k 7 12 0x12e2380149e9de6d20f5a2386905272d07a9f90941febe00b749b02c04fc448ec3c6e8bcfbd807f660ff9d0f67d3fa07e173bee14e7e3a7b03a3f94485a88280a1d0760a0b038087e00f663a0aa64481e5faee4631ac6c1f89ffee107747e0fd0c1fa1384e5e4127fb083822530011b6e9397b9843a111cfc6b27895d)
(br 81
(k 7 12 0x66d60ec27d10fea5c0e2885f201d09acba32b60645e8bec199bad29010be065d066bfb408984ede8b7e60aa201800d48ce745d2f0140529818b8fe40e81912ba3602f5be610ebf6038be53cc13a7cc2fbbd00fb077f6927550a444977542f91490cbc5d05d17c939ff45383ed0c2d2e94838525f5721)
(br 60
(k 7 11 0x7b1ed6c031520ab601bdb880565205ec8403f55410b05238f60b001297b77cdc8d627014821d93de8977b04a335a2d3d651ec23d0876690ed6eb4117b1916ad609d0414b4191ac0a2f4504fd55f30024f7a16063609f332089acb63495a525300ea4046419032070f9148ca02896f772064bc4b1fc81b4b881d0150594070ca0a3f77c8a7d7720db133a2f03219b)
(k 6 10 0x5b0ec7e020c84ee21f90b2854f89086b2702936eef8806a4646301c9dc5742bab41395cb416d2297110c7aad0da5a43004f5a4176f5ac02523215e3405531fc3202420ff)))))
(br 79
(br 144
(br 131
(k 7 11 0xec4c1682098a2160a01c0b3b47c8d1a318dba031a3465ff023451fda0d3ecbdffe0bed41d9983b02a780f981b0113e349eb42bde80ede81d41f3050b0453b03a081dbd05133fc88d455e893dd093cc46b4a2af46c13c9926498ff57a0ff4f25)
(br 119
(k 7 9 0x10c1c1fd98ae430701446f11ff9b683d05038165e238820e2fb50020e0597f9a880e2302c1707f70020f1a2180e8b4a0b92898451301cf4054303d1fd83b080e5617814006bfe5a0b075127)
(br 137
(k 6 11 0x14a0e49928dd075064cbc0bc04d6822709449a097bffd1402f5ad205b79725e0220b5827051dbd0256358c9962631707f605274f0fc2527254ddb55885aad27933d)
(k 7 11 0xf6032e8f69e0be36f43d8e95e0982b58f61eda4a417a18f47b5102c4ccc051b42617b0826463da897e44d47fd2be8c9164b0410fe7cc5fb5a3310403fd045682c99bfc63330ec3b37a09260a2fc6fff703f4be65343d9e61fcd68b81fd998c7265e1e69fb47c91fe51a697e179fe40ed3f7ba0547ccc87641144148ffad692901))))
(br 134
(k 7 12 0x3d731904a8ae20faf1a913909c43d218cb09423f1ec4e13809ac6c33083423f07e80f7bc12a183f5df69fd57b08384e3f7309014df8bf74273ff9debf3f072b02c17859720e1e1145fa1f82db5242855e7ff178bec33254323)
(br 154
(br 116
(k 6 9 0x5e095ec058eccdac051986619f8e082e3582d3be8c88a0b74816289da68da330da160f45f366014f54674a4046f0285105a70160a3f9d210172f331f85eb318d14b9510555)
(k 7 13 0x4a3212c95c41cc9fe2f0d915040f465ec95847b388ca3d829084e0834ff4d0c84a5a157cc27bd0b690427a0024e837a3a2e40ca2daa58014d2d464edec6c3d8c82c3f91ac0221410f68a1c43fb2587f55e364b36a25f94c39e88a252aa144a484bd5f2b))
(br 164
(k 7 11 0x8c8633492b88e2208093e27216102105bd1a4f6270f6051d002764f7a074044982909e8d8e21ec74043f1384e821f91693051d219b510a4432b94a5242560841b019f064422080bd86f413f01ecbfd5f26b45032eb1d0ed7a3db9510523)
(br 174
(br 24
(k 7 9 0x1181349fa460aaa1049fa122a84e0d80b16dd09d8c9fa124a0149fa0fc1cac22bd84fd05231ec7e0fc9fa4b05512105645dd00fd4505814a8a09dbd82bdd0d93816136f676820a45c16052c68a513b230501cbf2d02f3a05233f01)
(k 7 10 0x3cda48c155427e874243d81d9305092501c560d9b69305511ec9d0523211ec1b0a276f6820462e5226c5c51930b09a46760a056d2234105fe1d053f0100408c0504fc0de0e0bf7090043a25c7f207405f42d4413da58c1328908163b032293b17f87e4f1d01230508c1205a94842933ec1d94b4808170906544464af6ef9))
(k 6 8 0x2304e3f41091269f27116aa0a420bec3b1387a0488cffe7e8208cec413f050103b1b470241542d054463230525))))))
(br 69
(br 144
(br 119
(k 6 8 0x587e0b2303c0f9178012305451aaa607c85ade2292e4e5ee6178a607c8bd142fbd0a4f5443f8b8b60f4b376345b09f2aa021f87f6a3d3f8c22b4f4707)
(br 80
(k 7 10 0x728a3e5041fd4c0f906fb47fd841c8d3f8464ad6828a4683fd250edfc6c1bc045c2a83bf9f9aa1fa283a550aa8203ee0048697f325ef5441d003aa4ff004fc6b14cd6aa2a80a083fc3681c040b83b584f55532305)
(br 93
(k 6 9 0x3b0fd542340534251904a5f9093d00f9079486107c9da78da04fee614d294656c0a5343282f60a5a54a552345)
(br 145
(k 5 7 0x46b28beb62b5fc3b01db43f759bfd0404010902fb05f64f9010fe364f8d55)
(k 7 12 0x195b0a4238fe40b92b5b3f4471f89c9f21203c7413adb5a35546b11fa1047e6658c6afbe8073b01d7c32b60837a4f1d04e82d63e84a9e8e1207e0e3b1d06cfe4f8d0edad545e90c3d03a2a0801293f80129bd0d6061781d05145c005048e3fd0368e23405045b03b50028a0029a193bed17548d00a8dc9d85683fc020f93988e050708fb60c9541fe1a4c63df9a086c05449ebf2bfb)))))
(br 134
(k 5 6 0xce84013f13c9c73004275b0701e7e0a4bc9e24ac1fca8ab0232998073f0123)
(br 119
(k 7 10 0x82badd08fc1401d1d2e564e0522ef60f48c140a41cac3d510a61d008291f58020024e0e5600918961f9ea88be6e43d12c05970a43cac00bd88a0a46ca6294a9606ff52a2a5d3855294ffa7e570bca4ac0507e1ec56331674474f2303)
(k 7 13 0x6431adb89546c018656c05552300a4e508144f721212c0c1d81bffd7a094668a3b1a4a4f43b05c763f07e77d61e80a3f3b17cdc84863279d8760a216533b054f8c67f721e904252adc93d943b198169e06460c8815507d802def4a7c6f81292b01))))
(br 59
(br 134
(br 76
(k 6 9 0x124bdb420526755c17c83c1605f369a1d23a1d081e07b89867a07c80247073f05602179bad60f905e3a014327)
(br 116
(k 6 9 0x274a6073f0ca7ff17d84e839f81e1f83a3e41dec69d073f3ffa08c33d0dd458b1570d5c9413a9282032bf88dd43a12f)
(k 7 11 0x921621db43c6b058c643b6878d8d6ca6e8fc65410fc3d2493fc240da7a827e26c7a17c3fd3fa1369a3a8fd438702f17cce85e4e56298653d950411d2382fdd87fa7f407f29a3a8fd43610707a0208225430710c82253d4d1844a15a0a98b349138dda13761fe07f23a8fd432f73)))
(br 119
(br 144
(k 6 9 0xa207f9415102ea751270469a1ec9d147aafd533bc2898e4c8cfa7b47017cad987e1e4610d8c4ee63bc1f20db784e0aa23a208c6364f064054d9301)
(k 7 12 0xfd420a44a7c0a4e31804fa8e004fc1d007952328a982942177b05602970fc072701c0901c8e543d15a882a9f587d0140557e84851257b5301427250fc2305930117cdc81b0110e4af60946c814127004fc26808a32e118c59b1ea8a982b2800aa27a9a0f1d0dea23f0ac53a69182a98f68e158a94d2509a462b930103))
(br 144
(k 6 7 0x28b58477b0a3e2d70e2f4746322cc63fd1b01fe9eaa09c4157ea99ac18f764c1041c149c7413a0ad46309cf49e2b49f24df3934709)
(k 7 12 0x20938020d84a38013b02684348493828008d84595faa6126e808be49c0e84926020a4b84199010044f83fc250e2843c8c078050545df221ea4dd2085c045f2f77200802c20020b36359843da08fed4236a2104048c0f029eca90113cc345a0b5c3b280238805847b0d6aa26a64046d4ea200918477b1165fb012a48b516b8703))))
(br 39
(br 73
(k 6 8 0xe244c684da6f29d23201e47cb1ada258da9a07a261c94271441e4d1d2042b2714456344d5355)
(k 7 10 0xb99f0ae240bc94f5cc23028be3d7319d45122bf547f13416cc7f0f1347b127fd3f04483e361cf44b0da5aa6320fc12150f5f4517cce27c0a4a7a4399c07929eb280ec98e64e5e2a0fe6c4e1f8be44a6d0c6863a1470fe7e21cbc1e156253685df62253439d097f8aea185e268bd0c4d2f8786d4d530b))
(k 7 11 0xe1ebbec1f221c33c3929eb980e17d5f6aa564d9367a19dfc119e9bfc3d6d8d0df6f303dfd54002467a26802575a1eb6c6856aa2f93f12c535508c5f1714c9c9429b697c9f1f803b6c3939ec6a28be3f82d26bfc39e8c54d2f896320398a9a5f8d6d0548b13ae84626c3b29280e8289d941361c9d7407155543))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch397 : ClosedState 0 238 (0x200100c002000010000000000000000000, 0x72410480410400000000000000000000) :=
(br 114
(br 92
(br 150
(k 7 10 0x6ce5841a004a4ac5b0c20f9411429e0a586747236123084d09470705f17c6ce584206741fd59205041ec998204ca6b5646c2419218a4acbc131e8a52d8c8358d52909263309c104c9b012c32e7a34a4caca406c180ff3d0a4421fda40414c9848ffc0d80d184da55b4337)
(k 7 9 0x49e8d8012303311f402178f5a681094711617af8b4390ffc391fd9b8d8d21baf819a86a0e30217fdf46cc45b084dfa16ce58c2dce8b672128e29502ba4f9777404988099b16e2cd46c630262c1b390245952c0812230c74a6e72b68f428626ca4713ea850c169486e86284dd84d418d1d8634712286935290300cc61da517))
(br 86
(br 101
(k 6 8 0x349e8a20f4e444118dad0a23739049bfcad488dca4690143d1b048e47478863ef813907b821235370d)
(k 7 11 0x17ed1a078710d77e86bb6ea38d28121b2714a465f038051aa481b190f370149f17f8096fca949427b7e409d352b58910f07212019f1b3d01a196fc8a709008da945c1b272927c9f3916c4ad6138099b40cfa08235b12426129f05037eb7506fb9f9102709eb0126f4306048c70227086940f4d611b57))
(br 90
(br 101
(k 7 10 0x23019337f8020c83fccc03fc39ad331bfd7c2334811e0d9b18831cd181c0d91a680cc837350c87a37b30c6bf3700ff6957e511c1c34370dc1b2f2301cac3703868052fc9ac330beb44f3d1beb09e121bb49c4811152277c8d97b3ec358793c2f0beb47a37361182377c8099b913d5729)
(br 136
(k 6 9 0x6f3be68e06e6c0dcd88c0411d8c1b8b691168f3a129a07834c584a3af81a3d0388b095719)
(k 7 12 0x2f998040c4f1146cd41286c38b3edd647c9fec3923e6853c036b46ed20091a28288b09488dc7584afa38db14ba80ac1148c8b8e201bb68e4210842255b1048e121c8dc2307a100293ff948c6e1b884370148d6c290991934d07a9e3ff4da3d1b4097adffa6e0ddb03d3921126ffd0907fa3af827c8dac2520370414c993e60c610234fc94c195fe45a4c2fca0ff1957)))
(k 7 9 0x6a0f50c013f0e724dd4a034b43d06a6e22499bfc4e9686e49589e0f4c65a3480eb672c21c5b46d9b0bf61b58d7ec2726e1b83f91710726e515b01f25710615ff4286722e80ff5ba73719a5bb))))
(br 134
(br 136
(br 90
(k 6 9 0x3ee5818ce416e97fc451b2749a3388b980e83e4a5aa1ff5861cc0d9da43cdd0d3de0f93741cc321c1b37c9fd8cec03df9d7665af287d0345812c63ff06c574600ed21a09bb9d47)
(k 7 10 0x3fe8ddce8441bfa94ec0f0350ee6ce0ee0c08b9b3f585603c2d672b03e52bc00b986d041da08af9dd470021651d8e744e3193a39b180a0da822731cc3c012c33b168f422083c8e4d89c3d01731d43))
(br 108
(br 172
(br 90
(k 6 8 0x2710862f6d1910ece43806471963830b36333c7e400d9a3ba86205e8e2f99d11c43d2bbfc068891c5fac60664f918e961c0123114017b9b6d29)
(k 7 11 0x192198860ff199b025a90c60fd750980918330c66e5f61086f61b4bc3cbf70619bac3bf83da1b8813291b5c53423a18c9ea268dc4c2f18d1e0c1d18c4c86530f4a308ce0051c229fd61384cc414a3844ce134319c26008026fd04ce88d7b272f2b))
(br 142
(k 7 10 0x9fca268de9c46318487a1e948c7061387a50666fb2785e1bef941ffabd0c2f99d0029e265630c03274df2cb67f8822ff8747f66fb1d73ac33d03194f2daa7a482f87118864f6132c8317997eac206817f)
(k 7 11 0x236178a9fe3d87572275eed4bc00ed8ef615aa7942275df76af6861176c01114453c117b4920dca0883f437e8772c8d598fa13b5849a93e91e583191d287f5147d0ac8c098bdfc560fd0ac3fa1e1ac37e83ccb6b2be5046f1a916adb969d493941bf5e2020fd2fc0b37e84feae5cb614f01faa70020fd9b0c59fe0ac4c00a49482b2f1eb1f96111b57b03)))
(br 150
(k 7 12 0x294bdcd9fe18bbce6c236d148715ace56352d278cbf50dd4ff8564ffa92f730310c2b2f3d4867a90cf42b0ac4c3d02927e908030227aa1e85618c389c180127f95f2a1236d43a865ee610e5e00a1d7fe7a1361f1403088e62d2f2b671b)
(br 101
(k 7 10 0xcd320eb0efe0d85507f805d42f0aa5b3a2256ce05e0706110b0632f1b1ac0c13e4ae3fb0da390e43c68666ff2a818ddf64f98715cc8674d079ac35d49b08e2f99d003360caccdf20bc6c8eafb6321cafbc32949)
(br 178
(k 6 11 0xac26d299c198d86f1a09a683c118878d10fb74ac31606f6c1ef60a426051dcd0c110369e188e24d2ec44d69ec21ac0e0fac730dc6d0c39a18563dc181831c18188d317b1b2f0b)
(k 7 11 0x3384612c382f20c5952338d89e83361881810c3c686336eff07e85ff1ecbc12bff4195910a08425f164650e0622c251c1f2548558b9d29490a96d09a74c404a958413af1789e861b6a57600cea4a082208cc46b83eb1785dcd9b8da1a149b4739d2349030b))))))
(br 119
(br 154
(k 7 11 0x268464cdd4a5289c078761cbe2b4acb4fcaece2ec3560daa0cce2e0e4dc7a0dfa035f4ffa1e0565b5a22ce7e19c4460959430e5e4ee60b88d1285ded5c233f03dd0b68f6ceae0636d23351534ef62e01fa3a233f9fd85b16d1cf6ae1f48cfcff292164340be47b6d495713fa006ec57d6285ec7b3149370454e9b14aa2b20364662921380fb512b2f0b)
(br 90
(k 7 10 0x26d16ae0b0bf6810af420ec9cdee84887ab85c31a2817ce5b9a09a825ab8b82bd492ee685ec5715d227f90dc6fd2fe590e1fe5962f96303937cb32c39f1570d5962eda8e1f7741b2f93a46720c29a08a28d9cc1bb19d43e6c0ddc904460b19c74040be58c1bba8c639cb6d473f)
(br 138
(k 7 11 0x39d0a181eae25e0c7b75270b612230f61625a5d5e84752b823cb419d6964c0e8493828252453faae0249dcd1c144f65c234e4239308e865d5c3db08a27fd0ad5caf49907426e146ec565e1605a0c3387b1397c8630fe97c19fe4073de5e2f905e17d796779eee49c6c165fc1d2381d1fe8dc680846dd3180a16ce8766df40d84677c89fe41d02623062ff73393f)
(br 66
(k 7 12 0x204fc824710439470728f23967504f1a470e66e2767f816ea3991c730dd1fac0b75cba102c073428ee628c9f617367fc184fa3b9827dc40f9013f028393f4791cb00a02bd85ba8e8e6228bc9c354fa091c9f09cfc1d050466fb478305a6a2b828e67e0a5cba16347eb02c8eea2ff)
(k 7 12 0x563392e4e15cdf622b3e587b67b9eb1ec3f3925c9c8f064bba823cbab88e23baae45c6706c2b6e822362f9b90f63515a0b7436ea4e0a45cae1467c8704a3836e6672709c511582858e80557c99c472727c0a4704e8e2f9cb19c13e54a3f9069271b0167e4fac2704e363f900a271b936e8be6e47b0ff24e07f92fd93ee92e4b07f91b1d0510e733fca3c1982292b8292b0b75a12f)))))
(br 99
(br 137
(br 174
(k 6 7 0x1ac5e56358c41d2f0b30429812880b3bf68405e5c0a7e65c0053f2c60aebe9f96d016026bbb49)
(br 184
(k 6 9 0x3995a3a093eb054f10236621625c1479c9a383b2709cd3474fe509ca5a137474bcc10160fb14cc9760893b4e9d0da47329d3209d6d2928267cd85ccf3972642981a563)
(br 194
(k 5 8 0xae56d28a547630bed6014bc6d491d05fe69c9e4c5293b1a3b49222d01)
(br 64
(k 7 10 0x21976923591c5a9790c53b6a48eb483f1d204974fc94ac28ec60c8575a05cc86214a7c080841b55092e4314eda923a11ed542248e9289b1d630c4991d013fc847b51ae84a52188b6d491d264996127e58c15d68933202cff)
(k 6 10 0xc40a410b08f6a23a4c98fc13a7c742b95b4a3a4a26c748ec61f83b5a09cc8094245a9c74a101343a52b8e928178d8e9768ec6189a63a027f983)))))
(br 113
(k 6 10 0x101d0b036b00cd4473187e020fcff3062591cc61f80e581673033902fad030037b3b0bc2e940b97512446ba50441fa383c230608e727b6905c1d3f019101b98f60b970d)
(br 131
(k 6 9 0x312f1b0fd227f904e3f01cb15c0c97513905a1bb90142d27693983f83ec3117d95a6ff010b2b)
(k 7 15 0x1444c1a02c1c6b079d84cac4705f6c603288761dd186d49570d5f0d63a1a83503396107b2f97511acac08e5ed272184e40a5a1432ba39cb48960c07d80f92534ba882179246ee40b0510b2f1fd83be5144565f42308576d0d49035b01bf47e3b060881829a99b612889f92586896ad0bc7f6072b0119))))
(br 139
(br 64
(br 90
(k 6 10 0x580583f4526e0202dec078d816f66ee3361d82c01f2ffd575f0a404aa1a5a99c6a0d8ce82f619d76360a1eaecbb31bfe51c24269b97c7b77f836576715c2e3bc387)
(k 7 11 0xc1218710434723875b013ad87013b7f0642bc3b3827a384847875b3ba516c4f0908dfc2c139e81e15c4c570fa1e506c1b06d6c0d93f4ff97ba1053ea8e6209f740f6d77413daa0a85ec0249cf51c049398209c9f2ae0b27e83d9eb04167f9330122f9291b2f97))
(br 59
(br 154
(k 5 7 0x1bc3bdd282ca10f70641d09780262e63d90ed60100336236d0e2f65563017877bc349)
(k 7 11 0x4305fe625697b98059b9887a5f2e4ca1c091ec5f2c61db6a480b988627f965b983d3129cbe5cbf60637b13978e802624984d978e8c60cff20c4832f97399272d840f5ff250f28bc632e6185e17c8c34fcc18ca4ab8f66b11d2e03acff830ae3d97b97b125ae1c491a80eb3fe0d72f6e21b84c1d88ecb4f13e520c76047424f93d2f1d63b474309aa76d4909a5))
(br 79
(k 7 13 0x430ed227f90c43127c3fc3b47046fe5e0ed3ebf2c3db187b0b07e8175f72154c4861da493e418aa85e322a85e32913fc89235a781d0131cb6108c6e7108c289cc9c6d5634371ec4d9b7109c370b1350c26942888cbc0b370ec4dbd85b882e3b0645171124dc2c04235503)
(k 7 10 0x97058620c60cff213e5b085ee09cc770e09e5c658d85b0c683b870bc4ee6419842c0c13f4092bff0e0f997570b63208e6f0611e0c768ff09097a1571e267c9b80f9c1171ec9c6b0378307e8064fd7b3b87a5))))
(br 79
(br 154
(br 131
(k 5 7 0xa20d0ac1705919780bc6c2eec0b9c84d6323493700d694517e4082fd7f372bc967)
(br 149
(k 6 9 0xda0d370166e266fc3b360bcec8dfc2708cfc990b264a5cc3f1d82fd369481a9d5d81ada16922fc5267c92b)
(k 7 13 0xa216671d89b1acccf4c12886b3302c7fec25e1a8a43b06cda7224b59981ad3d6813d3c1a53712426da53a927a0581245fbe61245fb4f5ac1232897be8c806ddf2725e1a8c203ccc6ff373911bf80d9b8d5cace5792124e4349a91af6295ee6c49498ce4969393702d44670d71)))
(br 149
(br 90
(k 6 10 0x3202317cce98c6ca4148da345c9d3389a45149b9f8ec072461d312e5ec6c453f0348337050b)
(br 138
(k 6 10 0x1267537e847020726fd468e91af61d84c2e468e15a2ff931766eaa03fa0bad1cc830b3fc8e8e64bd68767f92302904fdc9913a9fe4cc649fe635ec6c1d00e379b20ce42c0b233f)
(k 7 11 0x1a49c3b471ec3dee8f6362f9b905793220af2476ea118ac2b058bfd0c14ab429489fe4472b49f2c6c0dc1b081ebf8af2477a615ba818534ff2717f431d324860dfa8e03a08d67120816171635a719305b9014974e84c1bf4142eb4e22ff0768e6485d260a7ff8165d9b8f413959dd68476171cbeb4f)))
(br 137
(k 6 10 0xd8934e1384fba124fd047b138da68a54d14d88493307fb27021ecc40dbd89ef49e134a43f699b1d0552f7319e5c13a790306265362e972c17b4c7ed2304dc292f93102b129a547)
(k 7 9 0x418c25e199834a6e5cbe92f9228b88ea17f2df592324dca2e26a2e4a514c19b87e218c25e32fa3fa5f240db09926ee2721f81b98868d86605f164f1b2712412514fc9fa279272c14e45083f49a9134fe4fd052355))))
(k 7 10 0x398a4c27506c1d18806bff3d006e632fae5d3c87205ccac9c03b5b0e564880c3d2310c43711d733f00fb235b61c72c68874f552b3b076c21dc18271b20c2e0a13d84711b4de0c0fac0d1d8393f01a81371b2442b833081cbe4ad0e236c236d7f59886d3701c646daf430b)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch443 : ClosedState 0 238 (0x200100c002000000000000000000000000, 0x72410480410410000000000000000000) :=
(br 70
(br 86
(br 142
(k 7 11 0xc9021933943188054f0150c00222591b9364c88bfc0acbc1c4373059374351017edcd0e844f83886e69fd6648950707a7872013116417c9b9926a28723960b2560d436122c95f5a7809292b9886af7159443502494026e6e91a1ba891c93ccc72616c2bee9cf78289cf7a1da836219d40e0a21b9a782ec903fda8da89e3963933115)
(br 148
(br 162
(k 7 9 0x4375043b3916915d6c14db42772150b1aa9104cffa160f81702a5070d03eb69110dd41f07084b216562d96675931662b86dd4d63f21956427f6cc7c6d03e486ea5fb10cc921ba84311f2272a172201f3d60567ff1641f29fd1f0f4a559950737)
(br 138
(k 7 10 0x267ff3add82af794b2544150a4ae468f902ff5b2948c4fd96c32dd8ea1646360242c17329180f95bdbf7028cbefbd940a94a46ca7fb065ef51059de24c7c26467fbb9052ef2f8ca463e1de36a20485c897fc0dc7aa2008488e4432a88b2130b15db950b726179f)
(k 7 10 0x2bb6ca648a2cb2a08d9406f22167fb1459654e42f21d0831a894852a894b29e64a9de4db4cfb7e47da5171a72477a18ef51290434acac9411a4465b035373ff9d42fd8ffaa2119d45b51f71ba11f)))
(k 7 10 0xf8b50940a7cf81bb9658ea65431ce8400dca79a8e603e41b2fb50c66a9e118f8a8231f0e61cce50ed421b981d3c3e2a2e4e48607a74d607a08f8029f3e054e4730733e7387caf8328aaa845c890854e7bc1cc544c4a210377343595b31dd)))
(br 92
(br 79
(br 136
(k 6 8 0x32c6533a083ff86ce41303c2f9b501a079b9ffd9d05bc0072faccb17f9ba119042317ebc51bcb40c3c5f45fe00994ffe3296815ef0f48dfc551e2ca0327e97e51711731)
(br 154
(k 7 12 0xa52106a36aa168deba1bc347223310c46f0aa36be378de4a32232ff8b45d14514e83545faa61a379281e5f2637a6451531729023453105e6f5d88cc46c65c18531b8d89f58625a160d86a197d1446e19da495c412cd81b3123013b)
(k 6 10 0xa82e98b2a286232cf94862761a80057451153bb52f02f907da8bacede01a76ba3781ecada83713633b154f410a5cb0bc233193291f431013b47)))
(br 80
(k 7 11 0x1d86c319da782610c4c6dbc540dfef961fec013b50f5a181b06dff6de03c01290044c6ced3d7429046628acb18c9e1501b0fb37aec46623616dbf233aec46098ae581ff44c04134b1854c6fac09aec0f179198968184b13e4dc0fa1018efd3f85a1a62015411ff8130f0d1b6f3f)
(br 77
(k 7 12 0x86019d86f1b3f00c2ff1ffc00a19aa17ca8784f634da98d8dea510d2a4cb19446c0f4c8192948be25068ce5307f88a3f0950e0c1b8794ca4845d0016f7d054012fc8660177fae8d8294edf454dd5d5b0961714818974a4a2601cdc02509a7430092cdc9f2239787614978520ffeb4dc3c03fc61ad5b006763f5d00d03835f5359)
(k 6 9 0x33f07e55005c4341b80848982f4300406c7fe1a1e533f216705e863b1f81781e7fd0d71130fc46a1929543d218bc130f0d217f))))
(br 80
(br 154
(br 116
(k 4 6 0xf09bf96207899582602f11930583bb)
(br 108
(k 6 8 0x1baebfca8360282bea2f37cd98044346d743fa0081b253cc55ac4dca8078065401eb1b4f5d41)
(k 7 11 0x13d766c72152cc04dd6d69eb933a08b2671ac6b3fd97ccb54b1bf837cb0a984f5c888221304d6cc6ed146c411f8fe07f8bb710d1bcaf545d82e2cbfb09c8a7362c8265f7f19c1337e822bf761a8aca4996c2b2db580419fd6440d13caf55042d0045739db3f11411044268ad50dbb05)))
(br 148
(k 7 12 0xa80c8ca8f73fd8fc4672086c1419c8224a10577724220ac97d0802451f833c8fb91505bc010053fe6b01a2b014307fb17f81d8bfc04112ca7f6e4649be4931fd8c604daec4ff62a8204437839506e2217ec6faeed3c18c6d94298daa809a98a8b2560216443363bee426ec5b0c6fa1db288811551289f27d012331)
(k 7 11 0x5ca7cf8cb3b00f21c88ec6dbc0fec298fef2d8c319d8da78a80d9da850c358d8530fe41fe158081b65b0a1f72a433b4f012a62b6f5d06c9fa1065db0216791228da0b782a0118c01531ff822910a8686301164e4165b4e44614df4011fc8db28be631549fd53157f313f)))
(br 78
(br 81
(k 6 9 0xaa6e59b7e4966be3783764b788808bea5218be27c3c0ede7e420d724070d066947c3b2440fee326446f3b0f5d)
(k 7 12 0x1b3f0c83b07cba7e9a0fc7c1c3403e366d913f1d8da320f8380d1f1741c82b488e49b86f192f8be1b464be82bb650555f511542ec5b684ab83e06af81ade7ea60883e1d88b881c82d9908220fc44240dc44fc841c5d108ba1aba8344b12c1fe83511f19a5))
(br 96
(br 85
(k 7 11 0xc81f67d84d1b4fad89eba006ea7e5a00d6ce58408b6824cd47c656420d54da22593909a7ec91993eda04465666cdc0704cb41f0140c1681806c2ca8a2cd7d0c03b4a0c070c7826e239201432d176d946a06044dc5a20c5fe2d071f3f0d064028f85e06304dc5f3d654508ebe0fa6a1834b68c61a4cbaafc7c930df04073d11c923)
(k 7 12 0xd452baf8752d00a5a00c457c6100d447a8186b2a280925045555c0d2a9f8c82b9b884370fc253444312081f6b030dcb623051bfe259b88c07c94c4607e841f6109fa0e4148444df045c394443e6e1ffd74fc089883505288b6463eae0429606b425da71f374319a5))
(br 81
(k 7 10 0x1ec43301e322a0ed541a0226168c9e51553e6e1e0fcbf629fb319202b14f83889ba0500f4aae0041c26014e67cfc8428e4827f41c1e7e43017f31503d3f2434070c97c09bf00507c91110691c9019907db321a51f)
(k 7 11 0x2f826da0f81ff83e4a2261a2e851c10bed545d30809480de8ed82404ced54120ff076aa1f876827ff01efc9b0492b0807190042ff0c9486888c20558411a28990c8443091ac3088b8cc82e9da281c609f454120fcc8220a8fa18150510c944dd42984fdc2588baa26752508a06411f5119a5)))))))
(br 64
(br 148
(br 86
(br 114
(k 7 13 0x3741bd687bcbf615cdf617c5b37a1eb352445fbf71b325060009e8acdf66f99313a081a7a95893353711d0806cae4ca42bc906a0937578fc80ae4ca45083e55c8d1f29e2895c1d4303a1fb170049e07ec740941c99f)
(br 138
(k 7 9 0xb7e45ca4155703a4e0efb80b848ecf9ec0d46d5f24e8bfc1ec25642b727fb2f024025736c09118ea185c4e8e4d8aa46154ac12b208dec3dd3fc3f9027e8fed94bf6db1b25004abffdf6ccb4f0aeb68e19cac520bfcbc65f51b21a1)
(br 162
(k 7 12 0xa137430b26e09c38fec2190918068bf4da92118dd0c4990f3636438a8c6b123eb10c518f43dd503e7ac43b690ec6923fb10c4246ff929009375902494b115330a4261380436435915c9f11c364fd643211d64e13a0c29d5b1152b)
(k 7 12 0x36c0b3fda7c4e4711c32a086c5fe9206d54f608ed24e0d9eee40b491ec04b4a3a1ac88e5cbd85b47b7d816cff2868e1fb2e492431b2511c47e50468e86434219c5fb0b2b84f1f90151e8493a38250900cf802f60b9ec06d5c968400987aaf6ca9215ff4269f586d17ecbc4650bfec2317efac6c24c448493019f0b2022a59495ec13928122a24df484930147431d))))
(br 80
(br 166
(k 7 10 0x676f07b7d38fa9793e7b8892d0c519781ace0546c1ec34bc4427abfc050dfc2d75a540954654149544a37d6de06cec9f37d97a98ce12ca629a796f590c0cac84e011bec84bcac38bd824a927aa81537f8da49869bec0688855bc2b4e86eda67ad01fe0d950149)
(br 116
(k 5 8 0x2781fb31033ea00dc85553eb03057d6298a61fb3114c0cb486042621bed0695031b2f)
(br 136
(k 6 7 0xaa7fc151b0741d150909b01bea98551706db6fa3a420c4171d02e3b0ffeb02e3a4f92636621fb0ad2d2b0301)
(k 7 11 0x7b278ca17ec3f6150ac2b1fd8d62a065a0e80e540324f9834aa9b787b0c64a9e15818fec2d0b5659fe921d69e228bfc125a43456063fb055691080474004b4f65606cff03eedb5818569e2a19cac039514dbc33bd8672fd856671d2d4a979be6cc02494111790827c87ec0474528887b4f87ec04df20aa7cf64b1ef4237f8ecde1ec74bc440fd92617248ac749e030ff43))))
(br 90
(br 144
(k 5 8 0x55111544d068dd3202c6c313c4f7fd85c06cce4926823f1f)
(br 172
(k 6 8 0x879921d9c940072504353f1f0521a598ddc403f67e6e2690c37ca94868ac041f808353f1f0911)
(k 7 11 0x126f025644710d664ff21c2267415d9287e004240169c91f0350e80a5a404ac0cb48e3e06b6c8e328ed6631994ae3b41024fcb4459fe21e6456114dcef9114765a2207d3c2e00e48ec15a7845031705a5792129d93fecc21e649404e48f82d068acca520ae1f6ae009d88a08018ff6d26f450043e5a7e3fb)))
(br 78
(k 7 9 0xac34d215aa8b8a11b29853258c8966b87a5251262b010334e4585e1c7b0fc34ad2c0fcc4de8a575321114ae003366e0d3927a1afe03f511b04ba135a719a50322d0d52958f81d959682d37083ee8a0e4d166372bc911)
(k 7 10 0x4381c2587d0c0991a98c8571301fe860fc241a60b54c1832353110aebe2881123553d45ae56095c34644d0353704a68883e2286e23c1e50dd0c669408a6cdc434d806d2168d3924367f85f4332417fa1d988a5a361a018622f2183e4264bf2419431f237fbb)))))
(br 154
(br 80
(br 116
(k 5 7 0x27a547d3f8557f53311ac7647c8960c5314cc4b437da5437da0c53951b2f)
(br 108
(k 6 10 0x3784a9202bb72a0fe372a4feb1ad2400fba540092a49be58419d2401249be41bec5fb5d7fd8d91f20a8521b2b665385449db2780eb5525742b011b41)
(k 7 12 0xce3d86d38f736151243d806e41492a48ceffbb32542f490adeace82029005854e6c2a4a198546efe358cefe31a486a28256f0bd84211724fd530025e5682a236358372892b7813eab5892de24a443137ea9be58406b38b4a7db3f09cde3a4ac8a51674165)))
(br 90
(br 108
(k 6 7 0x21e64ce0acd454069a81b9a94b880444253dc43edc8a088e27ffdcfc159783406998adfc0d25b35d)
(br 140
(k 7 11 0x1bc87264bf2fd96b382b2d438ff04035bc4421c4b0be8969facd9d141507e0f917c3817c9a6d846e0b8bc3444565215863675d1bc5724509f8a1b516cdf25e1bd8cbe319be46fb55d8fc5c214caec9408b785a3f674157)
(k 7 9 0x18cc86206b7888012a8687b9b539b8030ece4382b17291268238a1c955c20ae8309be5ac572430aecc42d59b3a28d857615d8622451f210e9ff3f5d96b3a28119b0dc34290b42f99d2bd565)))
(br 78
(k 7 11 0x438344a1667a0f7f2ccaf2426a1d5c11c9651347e6f327d40ad5fb5764a08da88191fcde6c0f8c8687e6f871d643b79f86f76ca0fa1f616ddacc6d142d056affc91bdea821ba1cc92bb3326ec8710f2a26f5ae81ede0ac342b17ec7fd22bf969f9a8255281fb0e2b0ac0db58d6e41beb4109ff255d722ba0ff7d66a7e07fbf70dfa9bc0dc56ba36ffbb33b)
(k 6 10 0x290881a0b4ae08cc51434641106e8a577283da295d843de0f283e466940ce080f90465a628a06a5f112fc97fbb))))
(br 142
(br 86
(br 66
(k 6 9 0x3de885e779b927223602b9d91019f0420486ca24b42105424e006772c7b16487255f0033b220b65fb5928494ddff36a6a03bde0e988b85bef13e3a63261085b7b25a123)
(k 7 12 0x13e05ffca2f5119035f5011095835255d82a06bea56b2b6be0c8cc561288407c8cc566e4f821184901a3116120880c882a24e586fc98927442f19fe926a02a461211809ca6a9e2e3bc10896849e6a511fd803464e5205e462a1a893221a807cb6ad9190846139df64f90dc2f189183e408d22da12524aae074acc615c9))
(br 90
(k 7 10 0x178494c98d62fc903d0f49fe1264868c907e882523f879903f219d02efa327cc047cac1c0d0b2b30b2c76a128799029010d274d607d5cbc244401002148be484bb3a15e7400584bc6c7cacd4150c61206da987015d002f3319f8acc83491a020047f65b17cceae958ba7118c9a2b01113b)
(k 5 7 0xe3e120f83eae1a320bd34226095d061ba18cd28c92450c3401cdd2f1fc9237f)))
(br 136
(br 90
(k 7 10 0x19474c24e9943f607ec07ec1c763a9ff2d0ba6f0dec6c3d5650ce826a1e2083a008541faef0701701048a841015d3b2e5426a7fb0c40bb1b7841670ca004342d05bc0131451660200ae9d972a119c6f0141351b)
(br 98
(k 6 8 0x4a879ffc3086954640906b3847c8b85a980ed9c6c676da3e504150f84e422e4c82c1f670da5)
(k 7 11 0x1901f3707d7466940c5866c0d7248a3e430d7f0241dbfa94341dbfc380e90802bb0e860863a11011945a00a6c7484c49b0ac240b434ac6481c3f6417f0106c0eba6d8b4eb168d9a8fb380869d4c8f9170682d0733bf86e0eb3a1802158680e8daa93e0e8d808ad070aa7f95338b089b21a17f310b)))
(br 96
(k 7 9 0x330229a298c8317b13d758433379b04b98c88d86218b0838250c49fa61164666f2f3e1210cc4ca0c594311b45174620e09e120169194270093f40fd5b13d42317b9f0d13c12d0bd83e4f5d23)
(br 86
(k 7 12 0x5e3fc8e8c5eca12482a308d9881528666822184387ed0d9c75ec6131916504ff316d93c1c170d93cdb278a821d092bd9182116c3a12bd99584c41d085050c40ad819c35a724047c0015b275c8be4876a2d809b97b3104af6011d2f9f)
(k 7 13 0x2f98403ccd28260ca1823b94883d4c443b0bca56f0fa088a0707e7ecc15e481f5b190bb230e86ce6497a5218b18bb86254df2b50316d0f3da18c9b305fa865e1923a6f90c50d841490c3f618b08677b416591174a17b3d522b330a846c4da0854ba3165451942ad5176cc1c12b5802113bec662b153b49)))))))
(br 58
(br 148
(br 80
(br 99
(k 7 9 0xedc82a3db682b2a060e81a2b0337c8721b0741da5950ff2f686077e645032847b03f51ed0d0416e4e05a64fffd49f1ec11954306f9817486f98f74324436965c2d939d796002f7d772146860c1edc43411fee21a8a05fe7b1b06c7fb395103bb)
(br 79
(k 7 12 0x2907ed4eae29c26947d08da4f624d24bb11c18463fcae45d83fc462ff27e942119fef2ce58cbb0a58b498488cbbf527e8a6524207473961be6e5020469201fe2f061fb073e63dfa9bf42a83fc554d1be90493fd9c8774c040e6950c8a409686fd2b87302105f45ea09cd29fec434b82ff0ea08d8a828faa087b0d01be46df41b390d45154c920ee4e546ec50a48925ff16906491b2303)
(k 6 10 0x1494127c80ea0a4ab8134a118189a0d33f4e209f2268195d4d540d0b837ff4c980806189fec4106c3b2e43939100d724bd093e23218ec183fd85f2274f9584611a289a579b532921)))
(br 86
(k 7 12 0x17342118bffac0f61a5fba1830d31d270dc099b942f7d772010a1cfae64c2e3b220bfc3a2b6624434252c9b88c10d08b6622e4461531953fd80931126023b3e04aae9a1bf5a6108955fcc26abd2a383832c644e940364759a18309aa5830ae093b24294764c1d154351)
(br 90
(k 7 11 0xae598c832572cd77260063366bb1759046bb06a8ca29185619b3299314b660a5453909ff450319235d8b84ca29181a2b024564ff13a06476603fd3377923e18c3f265282d2b8c818baec4a90e4c21f4a945ecc031055fe0a96837004ad049d1058c8e442bb33b11)
(k 7 10 0x11a50150f89a88126ffb399f1fb32b14a32218174991a9889a6a51681f439f2b070575283889a61c81c4607c8c1f2fd8d8231f810df4d0dfeec2764bd47a889d81f514305703212e4649581888563f6610c845f11bb67))))
(br 154
(br 92
(br 80
(k 7 11 0x196764614c040ac9ff6624a089d7d235d290521e2a8a57c670964947f954e20ff14869081e09dc413ce8c40434bb7a976a72583fcbb28a2afac8f34908e0c4e0be46922fd2cc2a9be449174df23627fb0ca8494d1557eec22af8bfd606ce4025ff5111)
(k 7 11 0xf2b412d68231f4d35515246401baa2fd0d47d2a9207d2be61e221580f2111011e589d28c8262492a1e220781587f99a8c948318bf692223545fb49192ed9d145c1b608c2a11908817ca7542e9483e4acd53551444b40fe90f6606ddb39385f130c87b1f57cd41908d340444290be2fd1765445242b2b429011104c28acfa8ad59f3190f052c3faacc4c01a96a77b7111673b))
(br 80
(br 172
(br 79
(k 7 9 0x104079b836cc3eae8e2f601611256624a08726b10696497bbb911360ff0bf766e17eec49126ee5f21a8a3d46419a5005ea39002556b690314bf77bbb510926641925743e93f4be1549fac6533123)
(k 7 10 0x2f998c4c6461e20292209142b2085766613b1540246ba5214ca42593f4297d43fabb8351126624619ecc5d415dc89082b0fe802c217c1fea5b303fa6101a5f6bbb5110406b68732b66132a25f6bbb4559))
(k 7 10 0x57176b25d889b8492ecbf6221edb401bb590d0a8157b015597b0fe90fb1fec1e4ff0012ffb083f2cec27435f44507c180c72df57407be90948a60a72d242a4c72c3c18ef439a90bf6a57d3100f7d310fe8cb7d15451123))
(br 90
(k 7 11 0x17b35d8be1764993766a85b760bd9a28d8220349ffaa08b080fa285fa9291764d9993766a0d8328a4a845191f0f114552ff86c1107c3c5345f101d0f25a15704519212cc2bb687c3c0a5b43ea62ab1a2888b8332905ff0fb961e1b351fc9230c608e64b3195d29046322fc88022b12a6d1b29b3113b)
(k 6 9 0x2f868883b1302ec9351f07626a25612aec08a0a882b1112aecd4144ac47240787f40fd21ecc1b8ddda28b3132cc9a5f113b67))))
(br 86
(br 144
(k 5 9 0x8b19a2a25701d0900b18f4a64c73188227fb517127de16d6a4ff071df6a1d7327)
(k 7 12 0x1387f49fe218d84a2d41b49290022200ac8850e4d9224d93ba0022326c91b17fc89ba1b06cc49300e7fd21f98df27f1e8e8048af7469eebf838a14306d4203fa7b27f86c749dcd767f90274f8e93fc5d9fc1ce7ba2194576362ff830e43d50e4c240a5a4299311013142b93f4e6220081ca494090b8a40717dd6917343590be86911242195c8c5f20bc883891435121cb))
(br 90
(k 6 10 0x1922bb26ec1f04ff1fb30ae3f766a3249fe648a6cd761066e91212c9750c1c0f3a4067cc5fa158647e4ca4053e62fd618ca1b9803fdca408094ae82a71091631501113b)
(br 92
(br 79
(k 5 8 0x144b2124e06fb6083958f440f987948ba055edc42088c7459b5013b)
(k 7 12 0x850c0f84306863b0f1824e06a181a762606d7445e5908b22102402459094c98cb590247c5c11a4ff6ea1908004df6b2469deb6436a1d1516c14c981fd59091a4b6023e4e001b5135d00564ecac41836a25281f049c522c8547487ae9d8ba0946c9f204b42363ff99358459d330441ad974df635a54319))
(k 4 6 0x113242fc881c008889a5f1f23437f))))))
(br 52
(br 148
(br 80
(k 7 12 0x13bb02209a991c18472a04aa2a601353bb51032aa89a991c1813bb1454c5da882a89a991c199fac0af76a223839503003362a8045a2a0aa31908035513538323084098688c0ccf766202aa7e4842409dc8292109a0a8a9b7803010349653590342d0681ada06cad484d370fc6e1a23630061a57bb1149)
(br 78
(k 6 9 0x5314c043d9bd2c37849454c8412434fca21b826cc7c03e1fbb304d4bee1201cfc345f510ec7a0960e434a493711)
(k 7 11 0x10ca603e7e0d3042f93c5d270646a6431101a3e115281187ec7c2f8fc1bf8371900e221b83d390f6848c7dfd0eec0230fda780c0e3f3212ca6b20ca461fb0170cd948c3f69e07f6350cd948c0c6f1b88c1c7c64b3268de20c2a1fb23192a40aa0b183eb901d9853630247c0edb6a4832080d8c3faa032c61f0fd86f6d0317232d1149)))
(br 85
(k 7 10 0x6102d0d651f0be1a37430118898968264d4373046a6950be088ca0ec60b20242055f436aaa6c262160882c0586a1d748605a1a426203ff2086838fb380f5d01eba1fb0b41d8891ea83e110441137c9682d1123171067fd0defc0021a06660f8a9fec07164551137636949)
(br 157
(k 7 10 0x5d8be03a9b98c6590de5201968820e3e923204ede008d26a0642068254a37a98fb3813f404c406004c409495905415413782a064216025dfa10827c4272bf5e7d2b101732e20078086b7a980d0c88c0dcc0f19c346d0259cb526b41c8c86ae21f64c5f692103e4e1509a711)
(br 166
(k 7 14 0x3c071f2ca48a6bb0024b437300242038f8079bb497565246407c241ea603dd86f0716b9811b7878b524440de96e6024089c6f012100d0312cbedee621812f45cc04bade0681affcda16a4888923ece1c99c09848428f906b781a0058cba520381e3ff00435646f081636f0d11490b)
(br 67
(br 202
(k 7 11 0xb29214dcc175946f032d49190e5510ca620a2fa62065ae60ce9c311dea839214b49111cc0f09ae8014b07908923e0ad6f728ffcbe188027d035ffb9924459c67194ce08aecb4c4de048b21c803696f1163490b)
(br 184
(k 7 11 0x866c4901671242c09d759c492689202169f91246f24b382e04328c862163882e05841084302720443f4e1c976349e8432cd98ca70047f2c33e9c87ec0e59cff61c91ad22e84b6705908053f25387eea421cd45f939b394e161cd8c029b09246621fb7d03)
(k 7 10 0x1f670583e0b81031b965138676f398d02a72126d44ff6509223bac23286f055257463ba3e9c87ec0497483390433ecb3641822ba1f27a1000cb5247c49531900242248fb38590f2585949096fa0602163f9)))
(k 7 11 0x129b980f4fc84643d549190843ece09a53730b2962ca7e52464996718d4ea1046fa060ce06e61c92d243f622248de1ca487ec27a11cc92328de49390fd811b79766c63391cc9e8444379087c5f368734bd61c87ec9b1c8224f42ce7ffcb))))))
(br 46
(br 136
(br 80
(br 85
(k 6 10 0x701d74071541821651cd745902d55112c838157d04c7f2e23a8608d4c239503036aa3895404390c6ef0f0c62a5aaa1c474a6022227cdc3187aaac81b0101df406d5fa2d01652131)
(k 7 10 0x84495914c0121086ba33592ec4fa403378e692222481c81ca927a51f22c80f07c898211d04c0d1f21556442379251f2ae298a61fb0269ce2222e04b01bb131c4525d898436f018c644840547442710f01d4b370380ac803c8ce66e92bb110d))
(k 7 12 0x1301517cb007cc44208022d4f9bf7cc130c81a6fddb2b0704f9b8c8b42eda8c4a74d8f83bfdd8de2194886b203ca743bf1bc348432efc1b06298a41a4201c3ca60d591900c87936850c27c3d0c85fc6500e322ece8e8170292ff9edf84e1aa25aa54b40c4c97e4952d6f11730325973054730300c0f6740dcc443e5a5f87c73592541b91b685fb1f110f49))
(br 86
(k 6 10 0x192248aec9310013fd9c81c09f741cc4927f98309129510b22704e0f94feb070c4721a4a42602004a5640094812ae4b07960380e0e44627f83caa78e69205d4427f839efdd073115)
(br 90
(k 6 7 0x599a803e4a45dcc0c6022a22761d8b20c8ac85cd0cc901157030379248ab8f9a83e43730f)
(br 92
(k 7 11 0x1107cf40f67444b40e03c0c03ad8b47c0bf6225a0ac7c1ca45ce506b422df782b9d2d00449b49ab2c1c7c9c1960fd69e08822e50f033b1740a4dc210bd28ffc3d0d07c2e0f97684777e560dd64520f8b8593725030684bf7066e304dc7c34370385b1f170363e5d65d0df8c80db4d08dd8d210641937133960e3d1f7f43)
(k 5 6 0x1ff2fac6232c642765bf8f89a0f9746419388dc39077f43)))))
(br 78
(br 114
(k 5 8 0x13e0023b06a50011a869695a880687ecb42b9f07048a681c35fc2f9bfc5f0d2b0f)
(k 7 12 0x3ff0ee54863a06c7f395503b7252e584873e51cc0e83dc80eca05a560e73eb2ff8620ad935a3a1fb074731cf2c73656f4101112841d8e8563b431303b960e6cbd65ff1cc5ff3f93797420258c028b0ece6668222ba468e40d5287352398e9d603c349fcba115cfe0d2ffc6cd8c549a982be51899726224e194c437c9685620888e61ade4f944e63a02378c4b31d0521))
(br 90
(k 6 10 0x16837590700e3ebe0520e42001bf0701c5f2433a0a729f3071f2b0b41187948368791852e6072101d6464470ba761f20c00ceaeb996800b187cdc95731bc5f37b68096f1f230f11)
(k 7 11 0x5ff1507f71b406ca87a98882d07e7ecc1f0450c09fac843f3e08504b41c19ae8934d90cf8010851fa00b4948e507f853e61a3e1e560be1aff760860c21e513e27216f01f06320ca2d21317f07306194b4c40b47fe5ff0ba8794159682e1920e7c41950f6f1173))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch536 : ClosedState 0 238 (0x200100c000080000000000000000000000, 0x72410482410000000000000000000000) :=
(br 82
(br 95
(br 59
(k 6 10 0x10cc10bd0c92e20ba6b8fc12152423c28331d2251d74f534750baeb12428428e3ab59bec7528819a8b28fcffe638de420a4281c1bfdecf625343389d7427212f2b)
(br 84
(k 6 10 0x26ad87f6b5d0ac711d3aa0353c4f03f496cc1d361439626143a6b1ee0803ecf5fc4fb0ba85714d450ac2b07d836c293ec1c09086843fae8ff0a0e6e9e84fb714d43)
(br 104
(k 6 9 0xb803ec9e2c9a11e16c4f44735a158256174bc3d2ea683681fe2fd8b048ba47fa68c82e83fdac214d2b43)
(k 7 14 0x158567fd22838320c81c9f6860761412fab0a0a15a882b2f1e91e09a27f4502456860f6144c8ba17046b26535147158a19288e38934563a13664567fd1fd143da7e427dd6a19087fd0ffa4318c82118fed56665e3f8bc2b4d8d07f63851a221a09fcbcfd1c852ad0dad75d42f1e8212f0be348917a392cac9f0f6241387f236890b9624aa38217813ed440fd2f994579))))
(br 105
(br 137
(k 7 11 0x31c1bfc8ffb31111c09fb264a224fb1584525c2c551e796383ec0723d8e7fd0f207114512e4a29bcb1c254c9ab463d110bd100b116904c4d9788ae822044bd140288858a91e0451247a0a7f62c138fff260d09d1f121f89cbf542282cbc558c3d1991f0a2e9ec49a389f530a8a00eba2203ec0f1e2ee3a18f20745453d575061691d07a824fd110b254d)
(br 143
(k 7 11 0x795305c7c789e8a61f47fb482e27ec144fd9462993efc5bf601c8c29bfbca3ff8ca34cb1875c71e51cc71f053e8affc9fb3d97251d4861e70479e3007dba919e51fe7a07c9f97528d19823d0a87a151fc8f25191bf8144eac3aa3d44072b1143e9ee0bcb8803999cc4c4f84e66263f90e23f12118ac23198a84c5115c782893471c47c233ca7ec1305ea2eb4627c9f1ff5bfb264fa9254d)
(k 7 10 0xccd2028228afa00a7f45651e42236e38582a0571da49dec19838678e00c5ff2099874c71fbd12a75328a3428607c341f7f043331d0fa085beae8278f0569b8e288ac440ea4a2f331d11e4e47a6c9e663e475d71)))
(br 98
(br 93
(br 119
(k 7 11 0x57140393848ba1507636a17b0197fc0566c3bd1750e8ffe09c247d7b2f410245b0fe8a34b7d344294bf11702ff29195ba41070b7a24d0fe928ca01c24654b0e8bfc056523a9a09eea3b4e0a88c292b4b7d05)
(k 7 12 0xfa06a7876267900c0584f413b6b09e82f62a28ae89e5d104943b1307ff5122bc80bf4970450bda5acad8c89a3cad806b2948fc050b7dab017075909f60d791e6ac128984af29a095ec230076acf9028953cd13ebc45ca614153c964250544cf29a1d84a2f0ec5fe0144bb61d8ea7fc1c5d0774e2afa026fa8515f1d104eea3fe8a75912a28b20141fe51750b04c3f593b1909))
(br 69
(k 7 11 0x3960744563042ba3562adecab850a484070c848e9788a114760e423a916aca3048c8882a0462eb6f6ab428563d8cb8b0201ad90a58018948d14995583b2319752ac25a2841153b190aca545ac07023034500cec033f077ba030a2564e3f90564e825e01896420648c2907288a82811a5a289d0a3b254d)
(k 7 9 0x480a90a59ae8c01d668c220a2f3329ae21792cd66712cd65d0a2164a7999007dcc84812a311142b6962d904344121a16c2d6b23212c28a6949087e148fe429018bbc80be49dc4c174833323a42852429607632a2d6b20a6cc2907112b)))
(br 104
(br 81
(k 7 11 0x42b67b0f9ac1310a6821b30b59d6ea383c286b10aea3ee38207a1a1082d98420e258c88fe9518141310c4a6a18ea429e835f98484eba3592e141c175d5ace953889365d4d174a7851f712901c071122fd9d10b124e6fb088fe4294865ac21b95ec2d8262493d106147217fad4d3b)
(br 69
(k 7 10 0x102a323c1dadd3e88854b0f6965204eb6d655c2e0bc810a17c68c3de8885340a4ed56f70207f213b470ec3b417b03fda9d908bad8a88d7b0caac218a881bd3b21e70238393a1454089e41c11f7614bd6414c29e87b97085e597005e59735b493844b4938d117b5473b09)
(br 77
(k 7 11 0x1a038345fab653848c209a300b07c83fc0b22b0861209fc4a7397a2a680b051d8680bd55983a4809024a304d6b7efcc7b2e8221fe704413aeb584a280bf4bcc29a5183b7b4de70ba9a137a3d89c26ab504075d6b258210153f3161ccbc0e9a2adeca705711d9b43)
(k 7 11 0x7a7904e2e7b9b1ac8e12479260285d9317e84a181604ae9ea6893d112ed1c13d34827dd0440293cb93a8faa74ab4634d69102b24902f3a27bd09cf504268c1eb893407cf5c41fe10aac6107268a87a254bcda97852af0425dc4f42c4b909c49a761a797f))))
(br 99
(br 113
(br 81
(k 5 7 0x221f3048e4cb582d82c98f8c82208d383844977a4a40fc48ba852fc179)
(k 7 11 0xb9907ca4217465c19b587c2cc174bcc333d12e1f47f982529ed21a25cf41f0883fc0f94a88d63acb83483fc2c7c366c8512eef9b90636b0b4bba8896b03ae8481a3d8220f360bd36ba264be15e49f61298c47090a451a39b0cd2e1ff125c27998f936d6136d61603ed2669b5d57ee082e86a187907d823ae97e0a8d38ada303ec1a2d975e44983ec2fa3099919))
(br 119
(k 7 13 0xca580b190a24e0517aa22d8241f22a272e013a4dfc5feb685205b51c854b005850130bba272e0e09814b94244c13ee6407d848c8bf42e8c8049dee87b3be513d125c071301dfc33460a5cc23c28383b14bd97464acbc791ba120e048fe40b0241c19136120e5e1ec640e7ff41013a70912e8c5c05a14854ff8380929971ec96320a28e5cd15185ba32b077f53)
(br 137
(br 77
(k 6 12 0x530863bdd1d4da18c9c2e28dd64cbc768e24cbc76d36b014176312a9d692e36974220e1741f66d068ac07de8847d349b46b4bc410b894519353a701a761e41f6126a9ad51a32f99)
(k 7 10 0x970b204a41ffa5e5235a9c4781072b1e43da14ee5c1dd68383458e9c638147358890fe86b5137fdec8185972913005933d068789e859e42144c853da724fa41f4405da58c13b498c3db181737e7d209b4434eec28d15693c9d388f0d0299fa06abf49341812953))
(k 7 11 0x9b308150b2e89b3b3c4bded468c6b2b01b2e5093213e085d1cd34b2f29c87ca5a98c50f91cbca6ba0165e3b1b2b40fd9b0416545218074f0b08e0f93b1530407431d95b5ad87a25e043417bc8d10d070038bf56d021b2efe027d9dbf839584ba34080da3047fbc4df21aa981531a4cfb0960e2ff2b2985))))
(br 92
(k 7 12 0x3890a09037fd19185e068bdec650a1ba5e3a06c951c24544c158182a3a218ad1c458ca584fb0bc645652066645b33f52c16d2d04410da38742d9157bca065e1b63604fdd503e68ca35bdd1597132100197a89c5ec04cbc544b06455ec5192b290888850ff0a2a22bda68e525158854d7f478f)
(br 119
(k 7 10 0xb67f278a85b1579a88982c131f451a08584b7d014248dd46416c5d04dd209382a853f045278b9fc8c11ba8ff1f0a8e0e144742b5b0ae1413958c62a9e13c8a52f6138bfe37454940b68a2a268f02ff237505094d)
(k 7 8 0x8c4a0a3462a26069ca471e2d88a4f1149eb62651888c96a1709826d494928b511a6c7c28290d01d34070fc27b191ba8524d2e49efa2293d8c4c54130afde9214174e520292e7ff036ddb5154d2509))))))))
(br 76
(br 92
(br 104
(k 7 11 0x58d18f41b8fa0dca561c43346438dc4c2b03e6e2f1329034371789e08b8833107ac20ac5357063e01cac0713e52708e0d5ba09ac51e0e856a5e034272b471f0bc2f91381c9eb08bc7c0e141166e5e5d0375b1f39350454da17b07ac21f2707ba106e8da1274d0e4ba1c988fee83a039d50be5ee844e9a1f4143)
(br 99
(k 6 10 0xc68e1239611cb229704b0a3e1ae2130445e10d84830d7119034864092c220e0646fe8fa185219132f2b)
(br 105
(k 6 9 0x1ec270942826bdc38470a13e5c75831abecde0e851c24a40da182c4e086366e6a02c5fe1b1ab883a27018236347851f)
(k 7 11 0x1c290a9a4184898561307f17e8ae0c1395898e8269a759065e0be84526e89a1a3ae809f144c24e211cbc9b3f0ffa1d0251c9cac840261c21a3ae8989642024dc37130c5ca32222ac9a1c8c9c50c4309dbfa7fb04a1a4d1b81c872dfd43831910a6e266fd1561908e6ee2864d631fbb))))
(br 77
(br 96
(k 7 13 0x38a1baa39a810c9e9c4421baa384863f8b0d1cc700f9c1796b10cae3e3a87547a103f560727ad1c557eab60978f56388b8c7ab271e441bccbf55dec04e8a120e1f3580e1eeac0f423cbc526ae039fa3ae8b63caeb1cc727c842963c88626d605157935b0b7460f2b782aed22baf42ba3ad8349a8bb8b18b626211f28c12226e0852c436b0dc4420cdc5c37331f0b)
(br 104
(br 142
(k 6 9 0x833100d9608a29783b6d0245e1f01caef3063c8c1932f515916496270a25e762632cc4291f0613729792b)
(k 7 12 0x3080c3e18bc850c18aec23e790265e13bc81ba4cb60a3517198fa3e46c0440cbc0fad8ba6612d6c5c12b20962eb6261a82403fdacc11ab49b80a09182ad1f175b04ed6335d434501d89b765cc4048acdcaef2418622228ac8318320c4b453b132f01da2f18968461184719b2f1d08a76ab304c25e224b437b))
(br 99
(k 7 12 0x10dc45e05c7eda0e01a067937fdec471f83fe2baae1edc4c12714cb83a1464bad2f0ba8a25bdcd872bdb8d3a88475d0d0b68e6b2b12e2fa7005e8e4cc68fe75a12760bd441cb09455c03e4a42fc12b1083d82d6826ccd47c7045d3dd3b884a12c1d319b1b1ec0c6b055b2b42fa7090b)
(k 6 8 0x23a18632b90d1e0c3940d1c4c056fa8fca4184cbc3d9d4ba8e864206e8e0ae768ebb060fc1c4d577949))))
(br 67
(br 105
(k 7 10 0x46532607ccc2c2847c47a78f143f4a64daccda46b4f87a1283f412b0f89f51e1c19b59ec13c7cf60a36993036b332909e3a350cc8ef64ae2063936b126c68f8e126669e1ba380b4f4d2509)
(br 95
(k 7 14 0x23b48a5741d99a5c8e4a217111f0a479da683b470e53b97314e53b6b09131243a1ec965c24b1b58794bb08867c148f7c6395d4f36fb25109078e3c95fa0b64ff252bf42efac9f297dd97d81bec633fcba9e49427ce384f957ed0b081cc10a494c1214913c9250bd93a6b08fde53b035d4757)
(br 104
(k 6 10 0xc11f0163f1f91b03d1f37451352ef6e266189e47918cb8f2436b0902cced1c286d04989d885049b89876352acf4ac429389a373109ac23e1143761c17913fa3cc182b3551e55747)
(k 7 10 0xd4122137012e537130dc12025e5345d03f22830dde58eac1e51d741d5c07d9341baf28eba1e51c7d1fe1e55ce5305e534941f2690b88571d2d69709290560e12ca55c8407c2c05a3fe5e8c0fa3fc1f29577159))))
(br 57
(k 7 12 0x6ff17a68480c850077294cb84f430b092507208c0b0b2f3e3e316ac2103ff750884c2534109b83dd807024a415cf8431840a92d612e216388e2389c82605b884b08e2a32eb239c4d560ae3b1ad4bd8762b9aa383b27358443b4d4515c26a2dca0c2b98d1ed4bc09ea4275a84f42d69a02f4da1a97b431ec9716f9411453d828b626bd8c69337473109c7)
(k 7 12 0xe2084dc1d5659042560ecac5d108489c382049b8eae1205d7971572c8e21ebf81accca57442570f8a0fb0ab790941ca7b1a1c78024f2e22594ab85ac8797110cf31e1e4170a3f621641d1e03c1837a12f09a878f01c94075090a19d66376187c663571ec4c08fe2af8f5608f6a2398e384e980907558ae1e51c8405bcb8ac814b8c78843d7f17447091387c545)))))
(br 70
(br 77
(br 98
(br 148
(k 6 8 0x4f6b75194522594c096b752512d64710d666258bde813157d134833a817734e12222e59c2e5148eec1702fee360ba2a7d441b08df46a5b751f)
(k 7 12 0x17650e62a7204ab62e894262c092c9745d3592cd83e6b330ec0e7315dd1368a199f80d9cd666cd4358486b099b194cd74289181f2307d1f3b6355d40262e5d6bf7511b0d6769e25b98aa080ba89a803e4ed1f3b61045ffd50d552530d47e3f25d88c2bb5a8fb8d85702f1f9753500f90fe904ed3c0fa08a635ab8ef145d35998a608cd4bfeb91745026224b7303))
(br 96
(br 80
(k 5 10 0x7d741f3f1462265c185fb430ca22620a028ba6b18eca1b023966b051769a2822467303)
(br 136
(k 5 8 0x38822720901f93351c821110ff78c129cffe221f693714c3e475d)
(k 7 11 0x624106b5bd3050ba660609965ea3883ed2259656cdc831d62c054b2301f716ff88c07cd62c6b1264fd348fad82db48fb89be08b83e6711dc41f07cffa286b41f2675b19d746b0952382a88b68a3e6e862c8daf2048fe9fb00a3e0fb18961f595b0b2da11053c98b9a8fb49b823bc9282e2851d6c7c8c4d8481203475d57)))
(br 104
(k 7 12 0x51b505e16ed4ed442d9d8bd2a26064310c1f3506b6a1f069f7414337374ae239d8a25711cee84152b8f813391cd050d6e5c290499a8ba39b8a201f45fa962660b454c0c5d1453575b7907c0a030b)
(k 7 12 0x90b0dd971b9ba5eb620cbd741b047169609cb908c61826e2fa338a888b9812849b80b8496cdc5bc153978b696024dc4403b4fcd3a6424dc24cdcd4289b8e68c5102b886e144e66f42860a84c07f62a6e2f93b5b9703eba0f8a842093f20c864b876869e31051741f5b030b59))))
(br 92
(br 142
(k 7 12 0x4c8429e83b5b42d1accb83b371111e6e132126eb217e389109088851b05121d1214dc9ab72e72881212681a12871e762611e9ac6109bfa4785e42c67620cbf1dfc7125c378f090fe368f00c4fd2585b1)
(br 154
(k 6 8 0x216704dfcb1ab04c85199f63c8fa94d102a3099086fa30de72628775254b79a9bb8888b62d88f1585134b)
(k 7 11 0x37812854f12e63a1da9bc854f152e89a0b8881a04d6c565cc4590de5e17111967f8d5d0e2721790989f8ce3f1740a8b8b6352e9d8ba153fb52f2ac8f4d2582fd9a83b5b15971748f23e35352f421fdc55604e3534962dcb8bfd0c1d8a8d4ba9e25867117102b5611136f41)))
(br 117
(k 7 10 0x47816520a65c16421c4524788e6a872e014e4423a4dd2e53090b5902c790140e1642179e46b0b71bb039572102abae22e8bae20a909781d818561724726720a42962e8bb56d63c85242ab536f)
(br 67
(br 137
(k 6 10 0x162798f1582a11e0a6eb21d824414ecdd644e5c851622a820ab1c15ac3cc78b21d9644e5d1c1dc78798f015dd85972953)
(br 142
(k 6 8 0x8a2e5ac28b121d598e4216a0eb2158576b8f0b1e1487f8538ac804d44bcf36b8f2e23c4d7f85bb)
(k 7 11 0x7c436bb10578e08ad71e06cbc67290bb17d0b32e8d31cc71f8fae8dd02c782d76006d26e5dc76b7128c2cd1935fc2cc695863d3ef8c5207f044b87cde9d65c614cc26c859426dbc84e437b8884815b04f079705766076f1c45e4d29ddc2ee98eb531cc7b54327821651f4124ce2379084b213905d6c6f18e6f90a7c797b91f03f2ebb4f85059f)))
(br 127
(k 5 7 0x771e268b8e2287f10d5d171eac37ac5462209ac8a105014972f47c709)
(br 132
(k 7 11 0x27c287c1f0b0074f0fc281f3f0c4142d640bc705e0e08858860b08a6dd80463f66071717ee8b95902f9cb211447c15bc13c2443858f009293f809295707dc42d6426a087c163196a72f38e1fc224198f6a5e1642442620e278c42c63d087247d0a18228f23d0d3c11314dbb0e44088ee8e232c843efa39056f45)
(k 6 9 0xb2c7052f17643054f2ecc42c014942915b104c3a82b8ac8778f2e3cce9d126a980bd106327ec09b816454d116f)))))))
(br 64
(br 77
(br 98
(br 148
(k 6 10 0x1209efa86d610409436b29ac8122906ba17b13427ea99ac278c4b10daccc9410dac3185ea5ee6c2a0e365452bdd9189a5d90c4313a709110431b6b06c4fef351f)
(k 7 11 0x358b83e1a1ac43a11ad84946c110954c436b6510cec61070cc1ae2c95ec0fca93c548c0b9a974152682f3c8aa982e21a088849f9067fd914762e505441829e0f91ed454c6ae0ccbc84553670d41992822531787d847961fbb03))
(br 96
(k 7 10 0x4ef63cd688c7b1f8f6069608c14451e4fcdc2ede8255c0e22015ec029081721452b9187ebaa60ef1b119a86e0291ad8b8f8f6c13d43e4e4a8235b1f570465d29c46b63f0660b2c4a08f045de42ed980f92d80b815a47cdcba6a7b4347)
(k 7 11 0x22a18b5510314cc12b47037210070fb6b08c570ef446cf65f0ece1484c4f82a1886290435b2f38d68317b4f8129f05251a193f466a28e538123f9009a1436b053759970622b0bc178ed392d0c6103c702f1d0906b611d024b67b025a63a5e17b1c1d57fa18971fc92e993f9be4c4147b1ad847b2f03590b)))
(br 67
(br 142
(k 7 12 0x37357959156fe571343e578e2555e1d2424949348559589a2b126c3c78292104c4957250e25717138a88514d59e4af8e12486f2b32e124248920fd078501dc42178c94bb0eae03c7817ab83803e8f91ff91feaec2122ae4a5e9b3200f907574cbc90a24a29062f3cab8633543abbb)
(br 154
(k 6 12 0xaf8f561af1c58b5934523f0ff6216fa099348f33d8c391a2342dec02d84df20142c9fe47dab5b8956a328c9afe2b0b31a1f71853312c6b7108c57bbab096b67187c5)
(br 148
(k 7 10 0x6398f5619484b78a2c5acf63d8c7a16b7d11f630e0e80ba109b691d657b7128ca91378dfc36c742dc4570a665d8e263beb5834ac9424ae2215b00b2f1ad0e85ec5d874bcc7430fc2cf892670b2e216264944905a3c75346f2c4940b4cacb1dac33949354c24ab96457879709)
(br 160
(k 7 11 0x6398f56299a47110b286f7143bd89737e87b2f65a5cff6535bc5058c39c4741f7d6b09c26c38621d71657b1fd464d158150b8eb8c2998ce950dfee367b04b322b4791e3a9a0ed244119836235d6713e3dac6723d348f3394a9885188ae2bee47bdcb8482147fa4a30429e0eabcaccb9564aac8870f1e2b80e871e5345f1a53bb9f)
(k 5 9 0x1a9771417138b1153bd2a4e3631a6852a6120488220c68363eba663382721bb9f)))))
(br 57
(k 7 11 0x31eac26dac7e16bb37897595d81485a9b7908460ab7d5e281c5658e0a1613e143ec72ccb821e711ddcf822bb13456149144524ce3d81c469f971bc37888b8de37a98376f11410dfee268b27d38858d8173e5e7e0880e1712a4a5d1c13c2ec4274c845bc0eb79089325f749f624a02fa4978102c0f32b210e8421a5c2cc41054c2cae2b49c70509)
(br 52
(k 7 10 0x208d6670c26243bbdd06d768f470f60b339887cc723e1d0c1424e387fc7ab0928e1ff85c05e38284e988f0c4923f0b59022420908eaeec128a6716755819566b2582b786e09156261ff86731a3e45c3789828ceffa2238068f6b7187c5)
(k 7 10 0x29d5d4c3442c0285abac9481605acaec056f2115cdf562b87947bb37b882e048988eff0e15eac12338ce062e9f8717f2b9791c8710e0927d95dbdad2e0f3a257213a4571f9ffc0b410fa160a12a78a0fb)))))
(br 58
(br 142
(br 92
(br 86
(k 5 9 0x1bba233b210ec1d8e8ac3885c7ab04c44088cbd1131515b06b214831133bc719)
(br 68
(k 6 9 0x87131443b131110e26fe037ad8328ac85d3f1304d87830135ab286320a8b6ba22dbabb0e12d026fb592b)
(k 7 11 0x10e5b1630e7e2713010e8ac868cb85042b22ec39f811be8a8c487273b132b026a284898880a9382a7e26c708aa760938427eb20ba7e23833044401e987e621ee1c658aad91899d8c89a38ac418d76c44eac852e85b213b106ba142b665c59be48b22e847efa430e6582fd9b9bed64ac0dc84bb0604c5409bfed74ec38e081271ad591943)))
(br 86
(k 7 11 0x644a0c90809131081dbe89851132504c3ab30394484361d6204827222d9c4128507077ca19746d1199332c1909d35159004c8abd1879691b8576127de41f21da88c826490af06b5910ad3b19510dc7)
(k 7 11 0x35407ccf81c34511495c640d6d7d5aab345038868fd580d26f321237666156455c2885ab0e5fd5f1c1cc53040fc3f2ffeae0d586bcdd8088560e134610e4259075741f1441a68b3322b003ddabe3d58680d0fcdd64113b00ac201c5c43a09dea8ba37b3c71949)))
(br 136
(br 92
(k 7 12 0xe315c3be8061d8504851130c632b1064272b0ce570e19d89484e04d881f6ad4745970e263aba0ce270233b880d3fe8de7fb289587d030567fb394b0ac09c4cacce1f4ac2b094387086560fa2a863213603eb9d0065ff19673b1d211c4850495809a7258cac8271ff83ff13012277638801a88981c84ec01c7fe0b095911)
(br 132
(k 6 10 0x126de121f00eeeb2dbc13b7bc92616120e42e15640380e0b0d0e515bc85015f4089df720e7939bb21)
(br 172
(k 6 11 0x1d5d0d4663216426fbb44e222161e54c792499c590b1d0d059b3491642c6424588487c190eace981d2ec396692388e44d83fd261216559647921bbc5)
(br 52
(k 7 10 0x4903351c8cc8d29e2873a6027ebcb110e54c24379a854e5829c803f40e1432660ae16175bc6444058458c2a2153090390b590e6ef14bfe174641741c650c1083dd9a655e281f6f2c8ca490ece7fb)
(k 7 11 0x34d6604b4c08a18bb06320e0841eec118caec62909641d24bb0c8430ece1bce4660741c670d0237a49e599c92321204e98233902c3a02c75743266038591d0b19c15d64742c342ca48152e83b78c8480147564274c2c8399c390485843778a5ff95)))))
(br 148
(br 132
(k 7 10 0xe9283a423deccef3cdff615856ffbb3391f43013fe86af1c13ae45f208c187fa1c707bb338292509febb21177065ddcac80eca87a4ff430c6ec074dfe2199d0a0e38588303fb17c731005d18161b22288fe190b83590570d910f50c2c8c87326850bc71d97)
(br 152
(k 7 11 0x84ec742ed64434205988590b1d0213b1d3fcc18320c929765d85908160ccbacdc97606444b292164642c0c0684115fe2bfcffe4bf5150e84024c44fbd518d0c5c65240ee8f4c57488682fdd08ec2fd81886a18bf62e1a47409313b3ff8ccb816fcda4c4330d03aafa60c50c43228bf7420c65c31433b190bc7)
(br 172
(k 7 12 0x1d03ee27263c283a0fb1ce45133823b34931c6b37c88c2c5924f1e5c5c64027415971105438e161642c91c797016b210c18160c6ce5c558e1a12f32b24b899590b1502c4149c719090178e18f36ae22f1df424e39656c6421e3d5849c709d30151d6f21d9c5949176421c56cbb39590bc5)
(br 52
(k 7 10 0x259f46a119c8a1850e27232660899c39119428216058683711a482c596f19091ac3790be8166f39c50a91703edebb933900cbb39cb2ec09c7046920b031241933698fd084289fe926705d98c709bbb94ff85b11a482c236f0e2720fc280fb79c8c998de109642c150d0b2922cb78c8483e04ace98636b0de42fa059bce4b78a7fb)
(br 42
(k 7 9 0x6b12eb2c7390e30a05474713919332ac57559ce980b6f1f5ac21016e2b217139ce284e216e524411761772de0976937dd3100b6f210640e492665ce96994e1cccc985ac8e848b21cb782c9cc2864cc378df96421c42c99975912f06150d132b232121c80c3e0af7212b3a67fb)
(k 6 8 0x713900e144b9bc5b0b17190946f2102c319759043064b8a8681621b78c8485da18f812b3a60e50d7643b3872b90bc5))))))
(br 92
(k 7 12 0x62858e0da88c4bbb85130764259268351ff49c1ada88e148d1749c6276265606a6e713b110fad115898a313451bcb24e41815138e8317d4b1315a4fb09587d87fff52ffa6889d8c9763d21c4c09dda28a404d15ec1580eade88ae1c4fd41589d99db38113b1e8339d908e2b2428f8683e114d0b)
(k 7 13 0x8af21db398e02b6236fa638ae140f8a23a36e2160ed9c2e9da48591d88c6c59450b08c0b02fdcff6358c7493519c119aa482d3fe1666a920b3fda283e87f54451c733823b318e6a8a9259882a2359d88c2c6c5c0be3876ce08c5c11639da4876310b7b190178e0761608d45e5bc16cd5271c640d55eec0bc7abd304619455d932084ec34bb57490770ebb67c5)))))
(br 52
(br 148
(br 78
(k 5 8 0x8f1038a4200e3dac8f01cc56f21530de1262d588812c6612c3f6a11723196f1f)
(br 80
(k 7 11 0x119761fb018c48f096cb8347dd81914ab83415075934c531934c08dd8ae0d5919950312c0953118110326c138f7662c20c809535918447f857191125dd8ca04aa444a6838e9200ea6420720983190254c018ca4888a60d204214b57596f)
(br 84
(k 6 10 0x37a1439f0681a520e4e2b106f438e8650826b7a60d4d1242df284d37431387394920dfdd0e2163b4d8a239ac4f910d43ab)
(k 7 11 0x13444027ffbd0cfb4f1eac470498e2b8fad825d0e38614f657b1658e349a6475b1f37191425904d333912c260baca88f8c8320cb09661222de0895b061944543ca19584c46541832c239064fe63b7fd6c59639b8c79f854312cb2069cb099f2e4ca4aae60c6445bc1c190f6324bc7012de0576119c77b1105b19592ac5b19c70749))))
(br 142
(br 84
(k 7 12 0x10a640ed34a286261435fbe51ec76928f916226572c4263ff1710b426b6283b1373251e41cbc9ce1473211e61dfc12487ee731eeb349218a6f29fd1ff68413fcfa2b89fbabaf243b0b58d21b849c7498c737a1570dc5d6ca114c5dec14caec243b510eee14e4614a92487433b0d)
(br 74
(k 6 10 0xfd0e09fe147d4d6248f7ea0f906d490d39b53510a1a498349472216d5ac6c0fe86c17399fc7)
(br 90
(k 5 7 0xb22e86eec71108b33263d5859639b98eb62cb7459415d1907)
(k 7 10 0x44ba08c185d839531cc42c87c64ab110b85d0f8c868b22c87cff62c87d8dfc04838f65d192543064191f157d616c94c4191f830b2b104d033b139903937591d8cf283d4c84f941c10922261a00e9a260ee44344d588094d024dc4c96641d89812b2164543e2e2e87c3404c184d07871c412b24a32284424890e9a261f637f4373))))
(br 67
(k 5 7 0xbae38a3caa5340b06f39213fda58f2a6175c442851f)
(br 85
(k 3 5 0x10f8a54a68323e53)
(br 157
(k 7 10 0x1e4260fcc812221c9cd8a092ff8de1f411463209abf40c18c6413960de327fb4b0a2323e0488b7d048ca987ec190a6421f6718c6f7d388a2532112420e5b784889ffc0486f09195306a323e8f9)
(k 7 9 0x28b2dda18116f24838d34fb7bc84e31484e4390fd8c62e938c52139a134c0d9c379241c04b7a18912105d6f09110fb386f24838096f0b00c3ece8f90de0e176ece60cb7a18de1614c84731bc24443ece3ff41))))))
(br 46
(br 92
(k 7 12 0x3940ec3e1b671e0f47796064942b0c868180e72c5dc47d44290acec47a7f2838590f83f621c645fe640b6b2e287270dfa513b012b20fbbf45c2782107d93e42938c89d8683afe5606f063e872b40e1285b1fa105f20d129382a1f1737591943)
(br 84
(k 7 13 0x1d9282bc985d64840981cee1f141bec1c0ee54f22fd531598eae3f98e5957370aeb21595f1ca4570760e95219e41f62c49f2319c9b8289dff4e81591271d6252120aef20e1b8feaf8e423fb4412b1870d)
(k 7 11 0x3e40d0e833964e86ece7c429be4428ae299f37ce58524ff07099572ef582dabe39881935437041184a26e5838cabbc80e1e43664221660c077903fca4d6cd47c075d1943bb0b376177aa5d90c34d5e524054a347621444c077907659ab8690c38a21fcf21a0eb20ca442bd1834491b8cd9831195100f99f79c797)))
(k 7 11 0xb2320e3cdd804a983a4811071db380ca18383e35bb0ba3b07490443ece288222ca4811196f07953fd80fa56ed0c065452376f218a425db321d459c6c113c80959070a3ab2107242f37609b65bb21679f011eb031882b6f072443b116773))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch638 : ClosedState 0 238 (0x200100c000000000000000000000000000, 0x72410482490000000000000000000000) :=
(br 85
(br 95
(br 82
(br 73
(k 6 8 0x158f4890382e1e0ff00e56f20be42d358f6172f890bc07cacc56a60e4aa7c3d640be5353e59a251c56268bd9c3d99d3e8ff13ec20ff0fc7)
(br 66
(br 84
(k 7 10 0x169e81c0ce2cf48b676d0e2be50d991a37d83b587a1e84737f9ff6cc0e1e01c7436be81d0419c746dbaba0387ddd028e8cedd5d01d1e14236fc1c9c3a5bfa4a0e38b1a6ff0455f9e8fa6ff7be70d2ba636da14d)
(k 7 11 0xa879d2b34d0153feacc0f2e0ea3552c54dbf0db56b305aab5d89019ae9790b2f7e0eb21782fd8285e467fd0567a09fe5b471ba0a97ec463a0a5f661e80d2fd10460a8297df8c87d73c58ac235d05f7e2d705c4957c0665fb6d5fd87a27db883be57445596dd1ab75))
(br 52
(br 157
(k 5 7 0xb25ff10c82f0f1d59c27da9e88ce1b5e54efc17dd4f21e8f71)
(k 7 15 0x5d0750f07c83d87c6d09acce82067d1e375230f42fd68934e2c24f8f74205d5003ef1d341755f20fb0eaaf919038085a10ad9ed1c596b3d338676d142053d4d142f619aeb5c78d23c9788f03e5e45b0707da9938469edf8a6136ac843387aeba84aae87bc8bab27e2ac3cb226ab5561ed3f5f447a68632c87ed6ce38a5f91e9a713385))
(br 45
(k 7 11 0x689c5d407790f1ce46593ca981a0713ed6e31e2a8cc7b590ccb33e13e02f3ce561548cba15bc964fc0d0673a63bf14c0bf21ab22fd0b38a17bf5b0f21e8f710552c8b96a662f90ccb33e570a3c8e235e39e98e44802bf07792b14cd171ad82fdc48569bec9f60e56b2039b4599e81dac0d538f27)
(br 38
(br 143
(k 6 8 0x1f312179187a2b1501e2e4a08eb67a0f03caf1c03df86ff5f95ac8299e936fc5303537a4336d17cda269b53f6d11c49a1a0b82fd0d53b38f)
(k 7 11 0x1588ec53d0f4556295df8ce01dc433bf3d01c425d2b750d78a269584d3301b2d012da39ee380bf57fc67a0b45f20df64fb072b5902fdb59991c19df9b4590b8cc1fe1afa5bfe3f90d6be5ddd06613a4ff3296a0827e968d8fec475b018f2ac15d682eaaabbf01cc3231540aab210ac17e29181f12baea0e856075d593f))
(k 5 9 0xf5aab04d89039e8aefc389e8665655a9ba8270ce7cade405e4fb072b59))))))
(br 76
(br 92
(k 6 9 0x631b2f1865f0a10c565e4e2b4bc3109d825e26a1f48fc4c133148d5b1f9e8c58d1fa182e3f7105e4e3f2b2109c628e913bf2f85c7)
(br 77
(k 6 11 0x5e061f9acc373878b2078f71cbc2f05e4ec9610ec0c7e2fd8b043016d358066d0fd0cbefc79178c23f434d0f6b25580ff078f5671c174b28e6b43bb57)
(br 72
(k 7 10 0x7399ce702666ce56021677547b484d34590af866dc70fcc7c913586133bf50ec578365943723f039a9570397c989067530cda0fb026e2beb30751d4cdc6b4571983fd9c1b9db2407d9868eaf8e5e0cdd49a0ac368db89b836e94d8f43)
(k 7 11 0x3d8b0ba8f9278b68e7fd270c61e908135d6d8d199d8552ec691cfc1363d0cf2076c230818fd1c79748187d4bff9671c181b587b2f10fa41340c87ba2361214635d3f8dc54502b1b1f87eda021063d343f085031fc6978ba8511a427e9b8a00c57313d0ccb2563a86203c73a45bbf2bacdd86e3d8f472d))))
(br 136
(k 7 10 0xc5132f0322d31314bdd4c50d50a03aea384d19014303c032d28432c681e288d0cc5e3b8a0ea633e02261987629a2e283b1d0bc8b8aba13f60d331d4452ffcf80bc800c6cf80f08c765e3a5305e4f1b8a42ce55818c3a86c21f220390efc019884d4345086ba218a81e19ca8198bec1b22861fb00c07034f1ab7d15312f1373)
(br 64
(br 142
(k 7 12 0x776a310c6540b5f571ade895cecbc17878ade42301ac20396a780f2a03d7c5faf8c8567a03f4662b37438f10cc52f28407ea0150c2b868b4bc1fa1524e03e480a14cc2b82e265a10eac3d570d15c9a33c776087ea005c4cc43038135b10dbf20a23e30d04fd6a1b588657310f97)
(br 154
(k 7 9 0x35976e233a688222b0882ce8f08a368f077ea8234514313b0d7eb1ec2661e05e0fd156c7c7925dab82309744ae1e2e078a90f35e8afc451da6998c8761d8ac8201f28a36834ed843c530a70a3bf54ac785f8ffe14760335d3bf5411ac3b0ec9ff1b66ce19c8507eb8d4c678dbbc5)
(k 7 12 0x23cce10c9fa07e8d6128151d017112b1e9a661a10c9ed6310c410e5f55948a21c7bd8319733cf8781ffc79e43d8ed9cbc27a850c2503af7c612ade895c3c1dfaa68c83bb913877424bad447aed0a18a629c7a5d3c21cb98e286127f81a2d415da5c7b0367b191d2f097712b868650c430343376973105)))
(br 58
(br 154
(k 6 10 0x15ecc0fd22cae6a618b32e80ff09b0ade895cec59a288a2d56661d10f3b7904e01f382dfb1304d0a618268fd0c306135b3b0f730320cc82b5d115879daec79198f232c5b367)
(k 7 12 0x12e360ed678e323a59f14128797610c95cee62ce5c437387d8dd4d375c4565b27f9761e4365c1d10b1dcd843087aec1597570fd81ebb0f21b2e508858ee62ce5c272d61476e7d25da5d5c6c13344b3570f18e0f76375760702a2679b30d9716b0a09e080d134306d2247e9d98ec20544cb5852170441898260e63879d85b59afc4c4286dfb738d47))
(br 142
(br 46
(br 154
(k 5 10 0x3137c876e315dafa803fc269a772b8e1e7905b27faf85b451689829d99c81e772a798f)
(br 163
(k 6 10 0x17e0f1e38dd71e9e13fd7641cb98834d081e42e616b8c7b1c81f421d5b017d10f8b0b41e571e8601e0f6a1bb6a1593fc1e3c0f9779)
(k 7 11 0x176320fe325006adc1bc85943bb01dc183f8c965dbf20380e8564c792eb5072b6958f4f0ecc7bb3104c21732fc15b980e5a0d9130c37d11587c7a18648783b1c53324860f1ef21fb0bf1e4793e540ff3072e623987b3d0561e2d828c6726e16c4a5d5f3b8f4310aa657791b)))
(k 5 7 0x23de49501809a6c7a19e7a417401fe6fb195943bb57))
(k 5 6 0xb65f618f314c50cfa99c0c35dd84de98f43)))))))
(br 96
(br 67
(br 136
(k 7 11 0x5f0b56349682c62a183381d38923381b4c18022989ad38a03a3baae8869f20d3e42e28c69f012f001c1a2a371534842ea151c1bd1a0405642f02cd10dda352244ff653f1aba320c920ccdfd3fd97fc4348be0c17a2a4d4a6877c8da8be8600988be930208e0356004bf26c444570074c1b18d9401cb59574188d80998070d8093a2840e9c631b35471f)
(br 142
(br 52
(k 7 14 0x1754fc8bc1907dc6843d8e42ea1d0b89c625086f70383e426afff8c8f39a10e64d6d5c31806d2b600dcc3d988d8093801ad8c831d845faa337011078ee22e1ada4ea23006d32f110047201d5da5641781c040df6ae0e723e0c41472248de3e480db0ad91e0795178abf70bf445d71431658e92179ac63390385)
(br 64
(k 7 13 0x38d2a0324c980f6a16c64027107169012738c0695248be17045d175c449284126d4ff935691183e423e35b0489be6541f205e6f96105e0fb2697e42fc70aae1183e9f03e366a232f03ec64ee3838921f05c915fe0d57e442317d3b225e3da7c7b233123cf52300413da44602df90443f6aff0543)
(br 46
(k 7 12 0xe4c49b506380c5fab632711c49cc723cde1704418c802b483b885beb018bc930aae1691ed123d5ce2328601c0a03b1889aa910c6b6033908307576959005f7af0141c7c054f80fd82b493e911bc7c9)
(k 7 11 0x3792648180c9ffc0c1ff80e148601f371b6a9a8224607c96fd8c7c9d31c40fd593956590911b81c785044b28320401d39117c7d0cd333ec0a10e4506c603345642301ce423351f13e721bc7c931c0700e4ff351f572f))))
(br 148
(br 52
(k 7 10 0x4900844d6088ae3e2e128aa2231e145b555310c9e4281b5e28d60c75b572fa10d68629936d7d69e3d804c67c1f5b6070247824bebd88d4871691f1840f9b9ec6c06d6662a87c2ad882f035b6b02e6ec913d6c658101d3)
(br 64
(k 6 10 0x97eb2480c2d4284f4f83a5c712d17c1124b21ec065e221fc9314a6970fab93e0f8d8324657facc13cbf6f69f9743)
(k 7 11 0x18a64998173e23d3c62198f98a4290e7c6b0f9997ec6c24c050b3f02628cc0c0c97d0c08aa8374ba780858975908e4e983e0b072065906f1c3f922152463bdd080f143ea0c02058188802b20587b690de4e387f4c0bfcf67b81e0c3ddc836738f4216c5fec7319f2f)))
(br 154
(k 7 14 0xf524a74279aa853a0f900099b2a295cc4451bec2695c8b8b22ce3d68472398c72c2282cc47c228d40047d146d3c2dc2e2b5d7801005146c46649a816022f610ba255632fb1cbf62a8074d146ccc1aab8671b45c50638e851384e8a0b732f)
(k 6 10 0x11e864f9f11e866a0ce3433815d31442a782297439f0c2d39b1999302621943e8a42a789eba199881197da8974317d093c62f6509428621b8d3c7b319f75dd)))))
(br 116
(k 7 14 0x9f13c4f7b13e7dd774189683ec503616e65e0f845a635e285ee75e0625c22ea088b8222f8ae32ab1fd30aa421368c40d5955144714141f17c32fa09aac0fd9a4656c3196c024fc87ec00aea7a324d55b483e5f261d47c24c94656d5c24c64045c2180c9427ae8860325132542d438f850322221c782ba19d40ec203d78028c81d6c74f3875b599012d1fc947)
(br 123
(br 77
(k 7 10 0x3e8e1b698220b8fba87549a18ebaa07fa423060ea022e279250c2f8fe4dfd48d2436480a161928e1b613af880369219d3927485d4a68475d47817c92a8fab80fda384d5d751b4071e0f60a174505956862202830b49c8aeba01471f8b)
(k 7 9 0x95ec31278089a4202d56c901d3017561f0028580888752502c6c867e8c1f104278082cf95601146749be51e024eaee4a396821312e886821b97c284d4ba3e8607cc42e24ab1560326174773))
(br 151
(br 46
(k 7 11 0x1121c82a78f66201fa00d7a7968da2789a62eb461953cb1088ccad12e0a016959c9d311e1340f1dc41c9f85b8d37f894b2438a13ccb03af07a37f90934022fc8444271f890ad8d4c909fb98da1b886109bd48895f2e03d6d17ead93402ac8f68c044791e9e0a496b19)
(br 53
(k 7 11 0x88564757b1acccc704347420089a4286318423a8082a78015963893a921319f05d10d04065fbaf0cc1c9384e831a05818220c6866a3e362a6346699e98908401006fc44fdcc152aed21e9643eb7560b20a036bc918c1fb901805174f01d3)
(k 7 11 0x44b21f80b1b1f8094c8405908b3922187e5f568a28d674c2d94c84e2088252f07d885af1fcaa6e28113f0639e9790eac434d891344d07d846bdcc36d79d4a33c4aba94d0104daba9110d389436b19)))
(br 158
(br 46
(k 7 10 0x26a198e626392eb263a3837596da31252e0be141c1602cb78e1f8858d37f8b6aa429b8a108445b4285b2131e1634dfe044276fe9ba148f7133049113f55044471f997331c9f9045340e7108e3e0bed656c8f4c84389337b31c2203ac8581e99e388f1e1f95f62487c4767c83eafb1ff8d69716d1c5f6b201b36cad7d1866558b113719)
(k 6 9 0x164ae2c9f8620fe4437fc7a18b217f8b372c72f450222f81978116fd8065fbaf006088863e365fb10fa6241531a5e11213f73022471fa281f8307d0e244bac8623f09569a30311af19))
(k 7 9 0x11aab1989e55866e21258cb30a8e5a1a4b756019163e18c0cb41940c9c7e8aaba61c41f6330ccdfe448fda756e611c072a1d4daba2cb5a5d0c2ca3845246d15d642bac8d2dfb67c866afb0888b55d31f19))))))
(br 99
(br 81
(br 101
(k 6 8 0x11e0d01c3c4483ec1681f62f99d28c0b0d02f690707d93e980797478fc4b8292e3e63bcba80fd185c48335c8e80b661d68c830d972f9f)
(br 119
(k 6 9 0x7601f9da3ad0ec1f60e448f22d777b0b65d42bb85777790850716ceddc2f0bf44365c03676140041ddc078f272d4701a1d5e47ff0a3f28c1aae0280417808d9460d9b0b9f)
(k 7 11 0x175e5480ba969070af07d8592e0b9fa30871e4f859693e1e3c8b41e2a4cc0d31cb51c29bc8165f3e0bcecb38d16b1cb3970b752374ecdfe758760ff0d09f63fe89fc1dd09f68e3f8d077707dc2809eb68c974283ec4b939a226661f8009383d68bbb82d371e60ec11f86e160fbd355)))
(br 74
(br 82
(br 83
(k 7 10 0x2740f92847e1fda80bd51b9f1ab465710b4617e88a3c127d9f83835968c11bfc5f200c2d826fb15b83aa5e03ec0bad07cd1c486b650d6ca0d742cb6bea00e1e2fd10bdb4fc56b1cbf546d8945)
(br 77
(k 6 10 0x275b0e3ada389c10b6d16d0d589ada3452f03fada30704f4600809cbe8c06b4742b68cbdec00e8c056cec6d57)
(k 7 11 0x4cd9a3c070a952971b0761ba2b623b440d1b0b6d60417c48b534e08384bcaf8aa4175b3ba3042e083d181aa5e368a8904e45dd1f83d1d686b0bc6d14199f833dd214fc9fe0e03c7e8aa8a3890bb460e006242c07c816c5eb68c1c133443546c7c4f5b465e8a09e8c9e22404810febd9d946519bfc0ff0a78a0dd15721)))
(br 142
(br 104
(k 7 11 0xc92627e4e8c856c5180885142268c050240ad85ab581c041f5b452704ff6144aac0b56d851242ae036025ae8f180baa434dc0dd101b37613ad1ada0406e88dd12af0a1a4040d2a68e140e4cc89e3a32262c895727e85a1b9c912f61fd2146fd98416808eb0bc74642a255ed40c8bf41b6d46f96144ab8b5350e4373e07007f97e985a97bda5c5f21f89a35bc9)
(k 7 10 0x6ec6534502993ac60f9b5357510a451ffcfc1c2b8cc48a6c900f03e6d67dd44328c8d40b18ea3b0a1a63f9630ee483869e4d1c4cb84e15c468bf4ae0ec23a03717eb0838e9074487286aec6538f))
(br 136
(k 6 9 0x11901cc51753fe8a448d83e350388534b1a287a480faa8074c55c503f9399f13e75558009ccf97d193eae3a08b551b9115514219f530b)
(br 154
(k 6 10 0x225314c07c93fc01fb8e6231d95ad14116d71cd40074f1cedd42b86f1c0f34c22dab55ef1cecbc28cbf24a3ab2af141d86d2f5b17e85e06cf63a7746571989)
(k 7 11 0x3ec322fd02755ad0aa163b07d9a79234eb4668cbc245d5a7475669967462d1b4655c196990a8f9f08a1ed309d220703b4603b0b4782c99f9701e6635e99ef1dd42170475c9a30af92ab02701c9a303ef4c007cd08beb68dd47896e8f4c5d571989dd)))))
(br 67
(br 119
(k 6 9 0xb2f062c69e83ee5c079781c239dc1c178fe65d6f443bc688e0fbba3fc7b23b7fc9707e394707d18103b770702cde8c1903a4406775dc165e3b82c7c1b8bc1c770b0f57)
(br 101
(k 6 10 0x4ab08afa337598e3d101e8c1903aba4817f1e8869b7eebe8e5c03e360fe382f1b63450da5e76064095c1d5a74c4b97cfd1828ae0318abc07c6ccc399f2f3f0b)
(br 77
(k 6 11 0x492f038dae31c82f6d07d8da3683fc2f6fd9d49fa02ea1985a4db1e8e1b49fad6ae1becda2f1c9263192f26363907d80397da8492248bce4471de5f607248a93f42f1845e47b6a38eb2ed22fd5b)
(k 7 9 0x27ed498245058bf410e5c1f0663606164fd0872e0cdd42da68c179dc1c0b08ec32e0dbb92e0391d3eefa2b60fcbf23900c4b8dbbb7fda30200c7e664b81f8db7ec2ea425c6c14072be5d1d6c47573785))))
(br 53
(br 165
(k 6 8 0x10a095a9854701b558b330f25cd10b0d5574c25c174cd347254972716caa3e69957462ca90eb524769addf97a058d51edaab5719)
(br 158
(k 7 10 0x7e17462be8c15f25163c01c865e00c06be8c2f4c10e3d1c0fa4a28074906da3430385978a3110bf72f5e320da871e15ed71c03e4cb8167e2543e923f4506c0e018581b1fc836078e5e5f95c47df95e5447aba8db4319faf0f)
(k 7 11 0x3f5d4a922da5566605fa571701fbf0fa9031050ba39f16d5a1520ad6d2063690ba30115d2e0085d5e980583f4661d819788f05e0a160fd19ba80168c042c3597af124fc64074780aa011b32998fc580bf637e2471fa30f07b03bd0fc0487eab83a8bec5fa05f62fd87e8af0f8b91e8d6c07e028ec61a40193331f8b1915)))
(br 46
(br 158
(k 7 10 0x2f9f02d2f8a3143f0fd7ff2a1634c1f72eaa0381ec5972102c0ba3057b303ad857a30bd327c0e1ecb87e161f9225e2c4bd68e834c5fb927a28d5c34a7e248e7adff07a921ecbd6ad80e570b19)
(br 151
(k 7 10 0xa316eb50b3e0596c5bad12e0a18e8c05a74c2bde8044fb29df60bf4779f07eabd6c5f8da4f85ddf6afafeadd68ba0be8c05a4644bd1864a32b8645c067c68c85570ae2e06da32f46b73e54a04c75bc521)
(k 7 10 0x4085e0fb01f4554038fe4801c071cb40b5175bc72d21470275ff89e7fde32d80707d807954b99aa81f07d83f460ee5c0e8e2155c070989c3eb62e42ee25d6c8b25c310b07d8772d1dc1c0f0bd15503c8f2d08eee0e298586307cabe5c8714653142389d3f3160cc7e8cf417ec2cbc0b1defc8f17e8383e239e87fd6d5719)))
(br 144
(br 39
(k 6 10 0x770eeb657190c577ab0eeb63247832920c90a0eef2b6a22c075700ed500f46875619e3004fddc9c0b124640b8382da386ba33307ab0433d4502c4fb6a88e17430719771f)
(k 7 11 0xfccc0747a3878475711c6c1acb6cc0c19859f8c83f0b4be28b625c1f601efc03b5e8e281f83e899aa80eb307a0f2e4bdf827a20bab80b239ec1f623e2c0908810515f26b02a283582e28cc5b4707ab03eaa015f8634d85f70fd05efcb34b8bf56c6d003c63f2710c2e471f8b0da8e6b571977))
(k 7 10 0xfc503f46172167c850794f141c5713e0210c1c9f0167ed185801e242f0ba3d302c3f2451858518f99a7c3c2f0bcdb522a6b44f87e893e0f4601e8ccddeac15ea4da9f0f1123aa945888ee16ddeb477ab6b19)))))))
(br 101
(br 142
(br 84
(br 62
(k 5 8 0x205fac22373932f763959e82ea14cf1cdc4c81584e77507)
(k 7 12 0x1fbe90c726ae72368d21cb18079c034a83ef4c2f838f4699c9b80fb3a8fa0be1fb03ecdce585bf62b8c66e1b9986e2cce55da5b40077d610fd83ed2dfd184619507d80e01da4c66e2f32548be9f908a861b81d845f4fc80ffce4dc0faa1fb1f45c0fabcdc37570083767dfb8dd390769e70f0aec22e998c3323a53417e98c031622da45f6357e719))
(br 90
(k 7 11 0x20a072d0769f90ec0e2e1a59a24a30632f350d755d0ea6a0700406202cfb6dbf01b0f3903b1a283312f20285d350d0fc1d1201c04ba449c9ce5d02e9e1cb1da9a878f826d9b54d51a8edb43e1a07c5acace83b690ec6d8c35d4152cde41f1042fb3630d4534c6ff0ac3b5f3334c390099876d2da2848a0a0e58cd46d3b0d61c7)
(br 86
(k 6 10 0xd1430d05e0705e86ea1a03d6c55d183efc1781e641ec60da7c75e40401d8434077900bfc3a1a0a86ea2a032c21513e5e1a7a2b11262790fc7)
(k 7 14 0xc844309e87a332b05e1aab15bc9d23d169ac9501f63e366985d208d9ad8403e0fb371e8bc6eb43b4f87636dfb3308a2a1b866354f97bcb689f2c624bc2a3a89ff56a97bcd58356ac1b3703bca2abc01ca80ef21c8d47c3b4f98b093e4f9c819b69db49a63b1668a3b630e4b3639f1b2f0d0fc7))))
(br 127
(br 104
(k 7 12 0xaf035030f2f0b61e124155e03c7a6e5f6fe81e3dad332bdb5845b2a4b66e069a93d9acdc1f60d752d35a661d45fb7f4bc3eae6c3d8c7740d892d6661d807e8e58cd4bd5e062c4f40f4be5d9c4b978331b15da5d52414340e4491d99bd8b67b350379)
(br 84
(k 6 10 0x19b585622860a578aae7890e74da912536d60ac67382d4324abd04e708dd55fba738280805a5679695503f9e246d0d42b01e77500fb063f5370f350b433f56baf03)
(k 7 11 0x2f5586744bdee84e09da4477e0e6a58cab28d341b59c3cab19a7526a4563a7e0232f0f0b15d56923aacc451a8ecfd9c0c034142c1e0477f5254c0ac59c07ef2d266ab268ab022fcb41a56021627a160ac042b552cc2b897b1665e034add5123a1c9356217eaa5a0d2b69670311)))
(br 132
(k 7 12 0xcde4046b1f0044dad88c7d9c438f02cce010f8cf8e6399c1c8f93e3d14008680d2b1b13c5b008fcdb9dd414198da04e78f0118eabedd50205047263347956f236021d4ae1ac140237324d80046c3557dd1cdba95eac39331f8902f0f1d07a02221f1d41ca297fcb91881e3a5e1c80f0bc347404441184772046ea1fb1d011f673f)
(br 77
(br 147
(k 7 10 0x23c14110f8bc11af1741fe78923c2fd1cf127a0f43d11892f611b0d67bdd07c147b39c155f611ef7ba0f854143f61acf7ba1779cf31205554146dd46739e3c67af3c45fb0045fb07e98e0a739e4ecbc0f2cd9ce78f750bc7b3d07aad619b3cb9e240c1503b16b48ab49338ebc808821b32a240d044021d793b5d3f)
(k 7 10 0x73c784434e398e33bc819788f4319de406b4b9c140558f8c0f3c8ce5e0fd037505da902beda6a7a4079e24478a91e4608ace7ef22b80fb4abe18e21a47d5ea4348f1d47b63799923c1a07ec65a1f8ebcaa80781bca3c28da4e4aa011fe717))
(br 72
(br 147
(br 136
(k 6 8 0x54741b06de42a3eaa0163e362b12454031d4921db68ebc8081b67194a12499c6d1476895d)
(br 154
(k 6 10 0x5d0442c6b06e368a3bc70f56fd844f56d371ec7863cbe4112d5678e5fb1b0daf24de39d97845c74791faa31c766e3fe8bd840d9159c7682ea1c9ceaa05ef6ab06f535b362bc789)
(k 7 10 0x799b9847da41f5d07cc4b10dc56cee77b07c1f05b1c1f8f5d31c38c6a042b738daec4a081f6b188d60dc7cf6311b0720fd6b583e7b188db0a06243283e449279128f1d7b0563498e6c741f4f6b75dd)))
(k 6 9 0x39c234db9ea4792d71e3463c28639cd49ab18c7a9c3124631b1aa92ca8f1258e20b381ba811611bac4116708c8f3758b0e640bf1cdc475600139498fe789))
(k 7 12 0x3e2442216ba0f861971535832fbcb802ce24b581bc77b00e922aebba0cf1a5ff17ec20858ce49124bf68a36339e4ec1e8599ebc1e858c73b491059dd40c97033b48ce365e3a6b092372f8e25da4723e2c502860ac6c2b1ec0cb8452fd856eace220a15876039687636ce135e4071f493f))))))
(br 93
(br 108
(br 119
(k 6 10 0xb6462b7304d5b04e0e560fb7703f74a6d4b8cb78a4d82f97919e67457315358c0fde7149c04d6dcc7d7704fe25bc58d37f952026e6b62a7925)
(br 71
(k 7 11 0x639305615d6b9c680ff08e3f9631586847b18952e1a06f88ae14c50065e31cbd8456e60ea61819a84f8e0ff0da63978bf5bf631c0c0191ff8ec2750368e31c6c3e8fe42fc7036917e95d8c5705ee62fd250d5b)
(k 7 13 0x1022b06979776d00e971ce4d8c1cd8c77136ffc098e561a2b6344a098dfe0fb1e43cb4e2b68071d4d4c50e6c28f8e0ff05fa11c1c1ffc601e3c2fc71f49707da3f43ca0cd58f17e88f2b261d4368e3a9ab8e06776963054471e5ecbc01a3952c37b69250d07b27ecfb1a2577095cc043bbc8942bd3de4018fde715b401ddde4770ee8e0e358f0d854d)))
(br 104
(br 142
(k 7 11 0x696c5b45094790aa290807f5660096d85e5149c0c28a0759a3da4341586af8b64f9e42b1a25215704abeab2ac3195c0307d8bf4a3950d930575f03ec343a878c38206ab9ea07b140fb614579b585)
(k 7 10 0x57b50f818a282b49c575dd2ac5a98868bc670ad2403e515e40f3c86c3386966f26a5e0d8bf1e208cf666b5f8a16a1b0a0c36b0b5ee6062151faab128160aa621617d24164ff61126cc4941c505))
(k 7 10 0x2600bc8f14281a47b9a28e616fabe00e2a06938f8099ebb81f9183ec3f0d1b007d8abbbeb9aa93e0233febd8a84f0467fd7b15130fc234f858f86d4528c750028a1fd11b685bcbb8d10083f45758bc0fcb437aaee2a261f73ab)))
(br 92
(br 104
(br 108
(k 6 10 0x4acd8344d0c81abe9201d2461acc06ecd7e3d25842f8be2fd6184c54065245fa130d2f4701b6a03c1fd952341b6a075e1ed352e04d1c13152f77)
(br 52
(k 6 8 0x1127a0becc2f4105e0617bb83fc5407e84071507ce4f5848f0c312af3d249b81f59a4abc0a81a141f27470d)
(k 7 11 0x2f81097819dc0f8aa9cc6d20d5c43bb88dc064c3406b883a0acdc370d6901332a8019886e2b1f89006d3efc5863e977703e59cbbb9ff49c132c674924480c3a1e227742f030104eef2e0cd4e6e2b05f6a17b08492f970d472bd123ff3748e239130742490568eee124bcaf4496a5e1e067fd85)))
(br 108
(br 82
(k 6 9 0x3ec3d5b158be065e0078d152f099dd1597bf0546502fd51b02f5b21dd1597055ce11c8c95344c4510a0e007a50ce7454d8f)
(br 136
(k 6 9 0x4881a9a01878153306978158d13116195d0fb26331c664044426fc68c0f712a42a231582e4ebe9bfe340198df410c5fa1371690272f17e85e271a1a10d8431af9921)
(br 142
(br 46
(k 6 10 0x615801dabdb882499f6d37e24b1808884963099bf2058cde141aad9f435495f8f18c5d03ed4bc036a45fae7036040fa9f222fd1f46bce1fb43056860d0b72e355f4917d5e0f0321)
(k 7 10 0x2fcc71e920269bd2d34300a89ad9880858c3605a6860c48c0ebc1d0465988dbf6062443604c31ec9101e7e9210230f630f4108e97cac5fa4081e4934c74079c4434c0443ce18e05d21ed9fe1d710d132f))
(k 7 10 0x6c7484227a17c841ed842fbe8048c5fa0aca88a484211ca84386130f0044090988408bfd0c0d80a788f4311a2a9e6a0018d2ffbad3c8146a1aea08462f0460d8f09a68c3256fcc65ff6e8784cb497cc66e108681331231103af))))
(k 7 11 0xfd5e1e1428e860ab42367e5e2b436e20bc3c8eba0c6bcee1388e7e3881fe55c2e0914bc5407d85e07f8ac813e86b890a1783fc77e705e4e218bc1e7e1b56022610a6e1e214dd1e3c1be49c230b2ace21380a39565f016e209cbf756725584e6e0211aac4847eaad74058fec0dab010011b4302c5436c4c34db2b2755771f)))
(br 82
(k 6 9 0x1ef540c935ed05660cc7a6d19610770fb7bacc451db08a89a59934f41345f33a1f5f2b2cc5f42e095c17af87b214d3b0d)
(br 142
(k 7 11 0x363d840601c35d40b584ea6e0d5c7a45b00c64421a8a01e368a5b18e4c0da288a12ad80d37936137c8911b4e9263ff9711ec20391ec23ff06d16d614072284217cb0e1f69707c716fe98a2507243266ff064e2856d114798f0d61570662a2b0a95b4d1a45ba71d442f197ce807fad833c6064bc1f2c62fd0c29a214b7665e17cbd672f2a0a81f2336d0d3b)
(k 7 11 0x34360f1897403f515ec1141f3aa0c2628a0c514761a660aac2ae2f9de98c23084d07ca28be06a69dd48ca3b8d0d476d78a13fc0d429a81a760c50a8dca81a5d0ca29dd9848ab9a85f0d3b612f03314169852e85c12b8ec340e9d8321d86bd82e852d2f017691104d690d0222f660b4440440cb465849fe064ecc565414505)))))))))
(br 79
(br 99
(br 101
(k 6 9 0x34604ae01604252e788ae2b06e565a0155d17a426d5c1b9695b4a582d55818f0810e6a6fc8157511a3025779ab)
(br 77
(br 135
(k 4 4 0x2b80557bd1b5c68b01)
(br 165
(k 7 12 0x17e8b1b41ed4416f4aaae01a4345c101a5fb6d0e7825e0474107f6bbcb27017ea07e8fc15a4f447a280a166e0bf2172afd2727ee080a2793d10ad87c97e41702f478305f28fcb2769bf057b4b693e46d03fc3737b3f7041de3c9fa5d83b93f4148f1ed2eff5709)
(k 6 11 0x795f84f4d8d22e00433f5149da58c243300f81d199de81bf64e4fd04ecfd6943f4ab33a30119f6016a3e3270093f43d8bf50fd6909f1c1)))
(k 7 12 0x39a64ed8256398fc8609fa810705ee7822671a6cc61784d5ff67d83a8ffe822f1dc169c9faae08f4ee62b06f458f57370918402a4ab83b732b017eafd444eb42f0281bd5d14163c0b973755089f140d18bf511312c34bbfc1787b6d386a0510cc16d6906d41a7555107f2a2f7957ab)))
(br 96
(br 101
(k 6 9 0x1820153c622b8af36230326c131e1137e575111d5a2802bf6086e2f5583d6ff824c6c16bf442e0409b10d)
(br 77
(k 6 9 0x22406ac3186a8c22d5dff1878f3809d2a7558b02fd09c3463557390fd21fa930d0079fc704931258c0289cdcde3f4e120c74e1211c0b4fce028757b69ab06d1753e083f17e95557)
(k 7 10 0x40d1d5946aa0dd5402a30d10dabe3023bd00d580a2755810271f0d2a983321226304161a00d9301faafe75f6309b112c3da2d386a00cbdeef46097c2642e4f45142400b026f4609cfc271702c460905455557)))
(br 98
(br 154
(k 7 11 0x1e0b03cbc06b4f7af16d690dcf22355588521cc292bcfe7446eaa0fc39979da6817f88ddca404ac1b4fcaf5603fe23b3f09a1a3191b9cbd248b15c5a4577134aeeb1e32204ce2595db43c758fc9)
(k 7 12 0x1a06985141419770243caa8927709571367e3b8928f056b00fab249f8ab1fca2c172c648105c58cd82c7e4b187e11424348d28a131eab051f12c8f035df69a04ed255bf0cc21cfec7f213b9fc5340fd8c3f673b3ec2704e78b1268cbf05c04a282c7e481485e7f9733f02f3b4d2e44fa7918762ff29772b01))
(k 7 10 0x7b568bf4bf1ec372f0f42e042b4d0d0f2aaab0459d82a280aab1ec0276ee1829a1a45f3805f38284978c9565508e8239c5c6993050957490e72f190321317450dc4d048c94856035f4642755077e74d22c2305e8fce9a321f8412926bb8061351c2903912f2b013b73))))
(br 99
(br 137
(k 7 10 0x10c7b3b07dcc276f01d2e35b783ec74afcb4a41f0050b1ebba5c829d83ec0efd5ec16532e260fc1cb96f02d1e52ae0f8da13f8e08520f83fcdb4e11cec2e799e2f377fafec6b29ca7f3472fd8a72e62fc746fc2389c7b13f8e0847b083ee64349b4c213f41c9cf603e9e3d6905a70d19)
(k 7 11 0xaae00d1c25d969c143c5a52c06b4a3bdad80a9b15da4192b829579b7b16c2f44bdbcd58ab791ec5a04fc7826913c17a7e5e6d49f9b6f2b132569b01a45f045fab64c81cac3464043f0d6a11a7749c6f3f7900a6ffad8b402804696b276f2b55))
(k 6 9 0x15ce1363c65c7026c5cc13e2e52139d8fcac1705cec289591818190656c0cad9540c3ca6c9f4f29012b8f6f))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed2 : ClosedState 0 238 (0x200100c000000000000000000000000000, 0x72410480400000000000000000000000) :=
(br 88
branch207
(br 97
(br 82
branch333
(br 76
branch397
branch443))
(br 91
branch536
branch638)))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch753 : ClosedState 0 238 (0x1000100c002010000000000000000000000, 0x2072410480000000000000000000000000) :=
(br 114
(br 137
(br 168
(br 68
(k 7 11 0x79815b60ff441930efe3414914eae0ae0fd8ea4f997fc05e4d17de24c5c83bfb72a0b81d014583f5de7982e689fb38c82d26df69da69df1167a57f6f7a3837f82923768ffc5c17f8dadf1d3b40ef9918ffc07d9b422c5ff2a52efd0503d6d2305f92bedbf77)
(k 6 9 0x48b3872f78175423ef83319e2fbc6e4450ae46c14fbbb917b6475e19e1c526daf8d94ff8a14ffabfc2b19c5f77e8ff5027d91057524429e50d8ef610d507e87f4edefe533c8b5f914789))
(br 148
(k 7 12 0x23f499d329e4c0eef81d01a72524cef4107aee3bae4c8ce77871ae1160da6b40feda5de6e1164c8c64953b41df33b77ddc994184123774507b10d220c94069c093371fdae43b2237be421f47d1fd8b177efa1037eeba2b7cbd348fec1b3bf7a08517ba546c49dbe4dfbd38bb8e998a11b124418832a7a324a86e65d483057f31d20ca883a112a7fb4145076f)
(br 153
(k 7 12 0x41d7104946be79ca915f04a17df24dae2541070a77d34a4ca441d708237ca28837a209e928ced8ae0c9e8ac08c0fb6821ede1da0e292b07a4a12c187abd2919b13645fd80225934133)
(k 7 12 0x1c6d83ef80f0703d1504498ffc19175b8424a036c64a138b827231146dbe82df7a1b97c03fbc1cbe6604d22539b8382abe426f899bd05c0b93b5f6c66d35a0a514d724c5eecdc0aefaf8c8320341f846f827ef6fca83cc841070f6f71))))
(br 149
(br 89
(k 6 11 0x1bc19855ca458cb69170ee3033613ed7f44e878dc307bc64c8f47f23b6df23ff02e6244cea2d5f60cc6fa52c0f224748b270b9af7f2bc3b12051bd3)
(br 98
(k 7 11 0x37043e66fed838db0d846ea522778c9df36d8698ef980b8e93fc0a7fb0f76e541e6420c8c1410415141c1baf192441893fe51a04de446c12e54dcaf292ff9417fc34631712d05148751a04d95f98ca31d29034c617e6ff9645941d0bfe0fd99764171281916824603ff1d950ca5fb4a87ec9541070f)
(br 77
(k 7 11 0x1a7ae12e2c1b2a504149445f1b4c0197e4db2e6c62c94d30360da082929bb4828bb8286b82e986686c7fa0a4b5a184c48903ce99a0a6e3a128fe06c847f2170362e4a624481da603a5ce83f925b4c03259bad24b1606907fe9ce8ca698fec0c37c6cdfa2c434bf2420bda21ccc01e74c7da06a74cc8405f903ed05d322ca7052523)
(k 7 11 0xd136425669cc86606d880601a1e6e6696235176219cddbe079199928310f19c1c594dc3c7418879190c384a6fb484bda0ff5ba612ced4fe97e44b6daf9d11a45d485c96c41c6b40f371d1ffb40e904948ccc2503c5c5794a38579a1497e29ad13ec0d0369fa06a9fa4fb2fc9b44125ed2e4054101741779d232107))))
(br 155
(br 141
(k 7 11 0x5f0c8e29fd0a4e20e8cb689c1fe81fadf0dfa148fe4cf8d6505f98d538cd2fc8fe6fc631c57f6d11ffa08074a47f2ca32977dee24394b9e67dfc68b8cf8d19e5f650fb706fedb494206da2f88fd192fc89e241e8c90e348ced81d190647fe6e8326f1d29a9099878d0dfdee22e104060fdcd25)
(br 145
(k 6 10 0x3fd528171bafcf2ddbc23836cf919b6a1b41891f42a1b050bf2388e26e6fd276f6dc1517210820e3781513215f25)
(k 7 11 0x49d0d394e0277b0e8fd0678dc45db88cf9bd170ace2179b3a53221f3c260d8cf18bb13a70645f903d8d0fe47fa6f166790e6e06413371fe97e4bb8d174b0334e066c463375b86337898bd310e191fe88711464151b4e5e89752e214b7a6e2f93eca60d29fbb114edf6ed09047fa2083742076fed8cc581be6455c44cc39b60f1a1b63a0fd311725)))
(br 146
(k 7 10 0x53b885c0fe1ecae2173317a76b3dfe2f4c8d4d833c65da6e9c4100fd27fd14162d2c76823878d00f33870cc230393fc66f45c2352ea41d1c60fde07e8bb8928016e497b46f7113a5f90cb1a9da93bcca05b92181)
(br 164
(br 119
(k 7 11 0x5d828b81b7110f7203ca4745e6c192869c0cf181303c361c374e0280c8219c9f60f1dbd7112482388e838e78e8d80f714680f1dbd87173319a0a2344c5c0cc156e4fb01dfcb73fa3fc5fe0381f9e19afb68b702e6827522d6345d5c2904c2eb701f1aff9e6e98ccd055f1b81)
(k 6 8 0x3b9e83c7d00cd082a2bb819c386832fe0c91b0e2e1f861fc0305d322ccf0c7b45d2c76c59dadb1919ece67d7d28be4688d5fdb4e7932afed03c3cd))
(k 6 8 0x9425170197544d28a30503c334c678ba5802e7d2e18130c99a6c0982a6c5c76882460ecf81217d))))))
(br 94
(br 98
(br 72
(br 92
(k 7 10 0xbd018af906d27ddeda86db518d78df722055bd4101da8da2b912d0df6d711b5d227dde9368b30c2e13bd030177d6d619ee2662035b41f5b6451f21b4dfdc6d2fd9cc185230caa0129990291737fafc81e95f95)
(br 140
(k 4 7 0x4682d2bfcffa27f6455f20304b659539)
(k 7 13 0x2be4ffa17f63a0bfc5ff319520c5a1c83e5aa26e5414ca92a38de968e804954e32a3babdfbe02e62720058c6218998e8bfb0e89b83392d412b88e8e7bc2ade82be8a0e3f24aa3e46fb1d2037a3a30e0c011c4a654e53ffbe38a6c873d15a1df2ae3be3a312117b6a5a819462d01093eef6d654bd1635a9947cc18e82e62020295736a3e6d48118ca6546383396591)))
(k 7 9 0x55bd0b19f8732398b4730b0831d570ab32160b40f9b50e673075f23be0b5235e149b4d5911cc3614b683641b9c8d7cc829055b44c1d745547513e5225332160206b320b9505f99af7313a132b2d4b))
(br 154
(br 72
(k 7 13 0x1cc5f65cf04bb5650c2ca3e8c2ca6f95f051b565cf4fe862086a46d4b0d4426f95f000b9efb24dc8345968c3b50d6e57da439c18e9161e885b41a9c8995e23744727b879fea071daebb29884b558b187521aa58628b37caf81c9946abec246a2df439c90aa358d0d62f7da43ea6c4ff32c698a7d39004ec7654225a5926e4a807f4d6555fe1520bf98bf72a6a7fd5f0df8b352d49)
(br 142
(k 7 11 0x1cce52be7835e50d6557c17e44027607f71a8b2301fa6aea008312986959ae355f11a6aae5a398fadd5f1aeaf9e0d76c6208f5c036a5b5e2f9065a24986014d8d795b41b83a023f946aec418b404f4e53527c8e5b5265cb06319139413cf06bcabe6fb89)
(br 93
(k 6 10 0xbc8ed8557f7515c3aa20754734a904be62e230024bb612a0f905cd0b0624ff86ff07f77a350af2acb2200494bd55df37c807f72adb2fdef9220a3a1087f8b55232d)
(br 135
(k 6 9 0x5f0f3515f0597fe544ca273c751726aa25cc4af82f34003227b32af3541d838905b980d004f6240e9bfc1a9bfd9fa1ec8ab80d15a2f99d01bcacd51912b4aacfd2b2d)
(br 149
(k 6 9 0x144b4ff5e15abc2b130b0263d730acb62467e299fa7320b6bccf991cae6628f4b62416a485b683d2d0342c0b4f5fc189695d787a7296b3624cf314c327e8aa4fb0747fb25739991)
(k 7 11 0x491859212b0e7fb9e187166a17cc316aa02e488b557d0b525a42d19f8b324a9e85a92463a8b59a02dd40b2d950b5247434af82c6522cd4b4459a88b6955731544ff8be315555e54b4557391df))))))
(br 122
(br 140
(k 6 10 0x8b0ca32c8a8a999e020092c894930c5104a2e5aa64b0518915f980abe5041c52e6cc3298e697164ca2406e40063516363195e2d019d47)
(k 7 10 0xbf2a050bf2acb2215c3b225a2581a020a64426e45958592ae00646654404a38a64be313696ca03e4a29505fe62289ced4044ec881f21964477c8bbe5446502c048e05a9caedd782be2cd80bc5811125a0b010e43986e044ff8098857519d4715c02d785809055f5300bafb3ce605ae275125a0b014b21))
(br 138
(k 7 10 0x9544b5c28cc8512d890111c4bd70a6164893fb9e035e2392c4b551ff24e95e1fd0a21ecb9e0791a2a4ada84bf52378d8a363a02662a82d0a42c94e31986d5406c40ab1a0a329986d7d9bc51aa1e1ca5839730da3c089d7303c7d731d224969d224df2078e7123a5a0a4ac2b0d0b0121)
(br 90
(k 7 10 0x572fd9680b6d0052c1e225b41e3a4733172477505cfa872aff955f0f00bc6c7e4013b4122c03722a813722ff2d350b482008e81e078ea2ebe0b1726a1b5048cb634890586a5c9196ce80b9b878950f5f3921)
(k 7 11 0x17e4462c895d445a1543c162ac6815010d8280277dcc3c930a859cd8823a8af838855b49626161f5c40b4be8fd09f322e37a8d0f3314400b23be5aae0c2ae02afa98587d4708fde0ccefd1fe9f6446c6111a663fd65194e2397306539de871da99a6fbdc49b39df0f21))))))
(br 119
(br 149
(br 107
(k 7 13 0x369442c17288784edf8383cf458bff44fb0f4dc36a4858a94b2a4c51a1e1a2485395366c43dfce905fa536d031253d750c6a6a925863620c47fd2fc8dc35d201494b1453d83137620d0344a7a4df483fce90cc2e25b129190621a204a42d469e8ea4fe8ea1d52434bf21b0bfad0701db507c84bbf37d86968bf674074484e968ffcf481290cd2d17e8f43544468683ff3db12b)
(br 98
(k 7 10 0x7086fb038a44c0da520e0de10348337c803f5b60c968a10454290144adb077a26161f51a260cb7a262e09f7c237c74060e9889928a92586e26622447472e20bfe039157c686878525507a4f902d17cdac8a08620a44e0c14047ff997e6445fa3d0d2b)
(br 80
(br 51
(k 7 11 0x150971429e109449290c49505831906ffd70c4944682a24836292c97cc128dfe5f92982fc8294cc4e20a82aff98d4519ac25cbb8df37fac0c0283f4c60c0eb34620a2a74e2de8981c52cdf626af01bb7efcc71454b672343775490d)
(k 7 10 0x94df26ff2fc8981880cb44c34df646af43ff09283298906ff2a80fb8d137082841d68ccaa26fe4f9112566a88d07d9bec4c27d829bd1315d78732284529f50523ff9513830ade9131158a1a74834ad9e44131e613edfe341337f80a8d1fc5d541f6026ff1a37ff497a5e8b809c1a283f9bd4d828d731092afbda7252953))
(br 116
(k 6 9 0x1297e4141b8d364cc05124e47f12436358c1dc4c325a5c83893133a01a2924784b4ac195f553b20b5fc2df51fc4b2a261e1e849e107d84c1e96cec48328daa81a66251931)
(br 170
(k 7 12 0x8900dc51ec8b38912487912ce6e079491a6f984dc4ac18fadf6791730947232988671fd828896110712926e3224414054151fe9f4155fe274151fe806fa0a054072bbf229ff225ee11a1a561bf2a3ff6744c88fec2fd8ce0f03d85bea2034ac310f0ffa034ada23fd0fed9cc2df916513a388ffc52fadf732d)
(br 62
(br 206
(k 7 11 0x9d0fa06961a862ca896d0c43f989e9c64418829040ca9c292b09828ffc0185c833a310c66fd17e416fc3101c4eb8d901828ca334ae46744880e74ca62aa38800cf44db34e4b05053a9653125)
(k 7 10 0x37cbf25cb34b9d90533489930ebb3ae01dd55674057cc7a825687adb7205d3a820bdca48151319e773417e674170d736e766340db193bae09b6407f63fd131b1122f99d8d1157614c94af053d19a3fb7983453257f6531))
(k 6 7 0x1a0b839733a1141f646719e353a0533a560e338db3a339a27436c60d81a6fd651122f9398f3c5078d31)))))))
(br 137
(k 6 10 0x5dc4720e4631ffec82a2e0a9294e0aa60b8cc3aee91272179d14d8fb40834907399c8a8170ff39a15c8bacea39720bfd72128e40a2a3a054a50692073062ff0e47341156fdf)
(br 145
(br 107
(k 6 10 0x2b9e8a2571a8235e34941ea087a0a0681439893737e82d2b2ba2458a74ac14336b92de97a6781ebe4486c68390f57170b10598b34ac5f497f)
(k 7 13 0x7f12988b9a70c60ca70ba4805cd5383325bd0b8a85a0b1c826fb8a44827ed8cbe62a7fbf862d9253645c3e340f03d24651cb7ef81cc4989b213fa1c9fe624fe6306275042e19bfba8cf1ffbdf4551c7d6c82e04c7aee1b0565005e341fe09f79b22bfde0bb7857a5cf394b))
(br 157
(br 135
(k 5 8 0xda1e2a350fa061d1146ace01dd8287d0300cd40d2fb3d13771a76aec65359d)
(k 7 12 0x1be060db9103df006fea60a24dc31bb2299bee22e7641fd9240c0d20fd3502fb4abec1faca07be2e59465d9158d2503b3a27475beca0a77d1d537683bbf72028acd8030fe674092cbdadf0300f8765007220f551dbd00c036d23832d4bbf643a1ee20746d0feec90e0743dfc1dbd03c92248df3b47f60fd25032a4a96dd9f1658d33))
(br 117
(k 7 11 0xa17fc0d03dfc74bfde8a90e0b1a19b4e039b63414bd2369c0ce353ef9281a01c3447adf306fd5e9e8940f0d7f11b72030f4163e968ed39126701b221f0f361e24a2604ef5f437e81d0391df11a711d0f2399823f40df4031983a0b1a234fa0752018721ebe8281a1f73cf4cf8c1a8940c661f40cbb1d05a74b)
(k 7 12 0x3272361681a328f360777c9419033db7a660748da92503cce9c0943c7fa00337ddda583c644707bf896a66fa347f9b03c6be6a992826019b77c250f33bd07f9b24c1e4bbe09a4c478304abd130c9fc3ccc01b5c648d35c3c4d2ea417faeda321b43c34244743ccc1bfc8d6d13089358d5f0fa8fd36409a3f4df28a0b44cd41bb38066d19bb0d4ba771))))))
(br 89
(br 72
(br 98
(k 6 9 0x6d15f2002da961942afa20594cf0ed50411aca354b6d00646b2a28066b862e3a95e2609b0e842f89c0809abe56a8203df25)
(br 154
(k 6 11 0xccdfe49abed1a0236904011448de535890e5161ac68ba5916008fe48b7fd339408d97db0b24bffeafe1ca08bf8d17c3083011afa800c589301319fed188b35df30c358ba125)
(k 7 13 0xcb861459494c4251ae4a623f8c425a899d87ca3fd1908e04c8d042a17f6af4165771042e7f0548bb88a95ab285eb2daaa6b6359f2a125d91e22e1e2cf917d905f5c17618afb4b0296567c928098998ea653943395fea1285f959644450fe2565f575d935)))
(br 107
(k 7 10 0x2fcb4aae1d3c7161de2f0c640045cdcc3bd20d5e3a45cb62c1af5b355c00f973626ec13ed443992e184a27d8e505c9571a6698090f860a1aed21ba5c5928c9e87f0107a020c9455e2e96090ea06830647bcaafc399)
(br 135
(br 30
(k 6 9 0x3347206ce3b813a51ffafd04d70663f9010de262a0ae4fba52947fe33df818b801310be1aa897fc5a1aa381c4803d700716310133450a34bf693033525)
(br 51
(k 7 11 0x61d2b399a27f825d933264265f9d75a5fc8b7d9c0c576f4506765a5032026637e440083f47f666b281dd8814135c690105365ae014640494f4006a275b5610b5cd51e516873d91424a17cd0bf639036735)
(k 7 11 0x5f4c86a4c8ffc289cdfa084591fa53c697fca54c8fe40e240114a260ca959d142a517640227fc5a066a4ca9467760a098f4011a9985d818d41f651af9e269009e9283d4083f917f10f5f6940e7970c35173a44a0332cfd0660081b3809d2b3a28018bcc82d0305c07e81e6b39a9323304b9a33819a81367a5bb014c5250942560e18cdc3c5990dc034106c14d725673d91)))
(br 142
(k 6 9 0x5504038931401d37f2950641808662a05f0c0db4009894a024678c1901751dc5435c5f0da6066fb33472d28b8e557a086a2f3209a645a4cd7bf8cdbb8991)
(br 149
(br 51
(k 6 10 0x6b97a661e8fe66378ce7afb1b863e9a44cb7eb8411fc99848d2449988909998b802b39ec6e291645b2a0c41cc8647a061159ceef1539bed918bf9982ed922f34d4996f25)
(k 7 10 0x1bc02de933163a4cc13d720dd3323f90900b063fc5e9846d7cce28129ed78bdaf0b04e240983ec09d6f481dad1cc02e887fe3a6ff07fe4a7ace3784a1aabf145c03378e8673d19c629d07b8a075e6f739991))
(k 7 11 0x22c2b021a8de2a1337ec23fe4818ce6f19cf499bf2fc5c229dcf4339ea3e499bf050d4621227acf9afecb8606765a5cd20415294ec5f6450953034a6fd702e761a69c03178b3525112e61169fef89a4940c451eb780644c7a2a12ee08bb62d0304c25996f91df))))))
(br 139
(br 64
(br 107
(br 72
(k 7 10 0x37a08db65310625222c0d3ffaa08d0301c31242fed940e2da424a08ca1fe9240c3107fa07220c4a6bc0180dc8b8c3190ec048b354b06531174086aa20bb684b0140d48438ff4922e8163d9)
(k 7 11 0x9535495f0f427d86193ee94b1533d070d7c33d5f770be304a4c327dd2a4962a5530b0240ff42b022ef062ef460dd8b862458c6554d5c8b12c6214c5dd8014b6b83129b1530620212c05af86195a4329a4362fd4b8b3d19))
(br 93
(k 6 9 0xba7ec670be4c3ea6e320e2feda0338203d78b9496837b12c4325209253ae124a426942c2575c31db19155ae060b4b59549355f)
(br 72
(k 7 9 0xe3a2069b827dd4abc8191291bc02e51bc8b07404cc6f1737870dfead149b4b437852461892d5f5a3fd0de3a4ba1047323d61190a2a76194818b0c8c68cfd2f62ce201c8ae6a4389a83517d74b5f)
(k 7 10 0x2619b87ae0aec9166ae20162e06459aac4176f550763d7f3146f059886f9305c5cc813125fcb41a9be641caf2c60d16c52485b6809b23500cdda6ea7648d459ab8835170622f0e083166fb191523fd3370dc75c0d1be646e19c387a1df60acfd19014b))))
(br 59
(br 93
(k 7 13 0xc041700c077c4e17a2fda71064270413f6a9d90744c190b010646d81fa174a143b3726a134e4aae4627682ada17fe69da7682c26944935810179a32989063d5e8c2318a8ff46419041b6a289f60e57255075e174a329a82a47fb22126a53fe6f9014740f5c0185abc018b15e2d19116022d6a75c63ed0b31b1)
(br 107
(k 6 10 0x1c636604a509bd0634917c3c0f57310dd83162e02c621a0243b34038600bf4bf20316c1f10020a0b98869551a86903018bb119)
(br 72
(k 7 11 0x1942484dc80c0b988dee23a0262ff3660cbd655504fb0c44c5fe0745fe18837a28fe7659ff0618b280edeb470c0f5ea4310335ad21d22c8ce53bae431118741357b7bbe594d90df7a3a0e97fcd9af83075b237988b9bf0ea5f25ff1bd16822fdbebe4437de8c4698b0301)
(k 7 10 0x6b8de3a0300ff6f60c4ce113ec83138906f81d688bad1fe93ee640422c5d54c322e9f5c8b27ec2ea7090ec7716306162605fa5f906f31adbd0df063b7102e2e640588b4fd8be5948b22c92160617a4fb00d14143102dbaa7038b8319016d))))
(br 93
(k 6 9 0xecb416da00db5c49533962166e1b801faa560db425a0eb434d73d190e32a75b340667350bd0361195f)
(br 72
(k 6 11 0x8f55e190d42a650195e35c3fd4fd8c98fa91a30af46a3f91e91a3a0303fd19004cc06632a2fbb8825a9fe4371ea5fe075c6459437d83b7a049e8a856deb0db60c2ada8c41a83036f)
(k 7 13 0x3d01875bc1980f14033b21cf43703a060bf52bc0b039537c18087a3b03aa7092055414d7710d40ac080331175518b5219deb0dc63418858de02c5aeb030640e620fd830dcad193d03aad409b806e38a1b8b4ec05b438c1a8fe6341fe1a93edc4074c45ce3ae0019b8fe45f91ff83a0377d828ca03312a41d718fe45f971014b)))))
(br 144
(br 69
(br 85
(k 4 5 0xaf58aa80200a35565403cd)
(br 148
(k 7 11 0xc32a8450b1bc5c84955dc1c4a86c5adf23be6dac4076f1e655017e7afb6da588311fe8abb6df2202578065a04955dd4c0196802711bfe37388059fa40805b401969dcdf7e6009e83903454b)
(k 7 11 0x37831bce46fbf30da5a8a1b97cf4330aae25f913f71a379c833d905219bd7723472330e4f57ade8f901d95379c8aa0042ccef47fe82378c40b078712d1cdbcdf7e619a325a8a66a1c33193d0d1de7237c800cdf296621a6ff71a8abd17)))
(br 148
(k 6 8 0x3480b2484832b1555303a03f62d02aa0e84f69ae9630c31456d8c86de18e8c5bc0c46d541d09b101)
(br 85
(k 4 7 0x5d8aa803cc891650f5595248dac3cd)
(k 7 12 0x1bc62363346d3ff2266832a2155dc33d93bef19a31553370d943b62c1d3766e37bc4907e8dac362b28383662d1a0e0fd11aaa4595f619c680b28de24838018d0f5db16cb7e8235cdf26babe46cac4de13da04a392c1901032c6ebe18ca967684df89ff1d818edb641c1fa11f746cd2dcf79320f00bb496ca8f91700e2d03dbdc4066ca02961c6ca02aa621bc046f558d0d))))
(br 98
(k 6 9 0x560dc1828160ffc0a57cc18f5b404507e82c1858bd552b91081b5410033155170dc343cc90153acf90680fe47feda11417a4370da902d9d1886998871fc9e65f9174b)
(br 82
(k 6 12 0x399becb4173a05dea348d1554efc12c2e747fe82469140b29de8b8531907a4f936a04a65a5cb14194b0b05)
(br 122
(k 6 9 0x12c65d71d348c82c0b114659c1ce45a4032be4c53fc885d78031887d0d9d4b0520d9d2b00bae8d3d2d)
(br 138
(k 7 12 0x1140b58864fe8961112171d1e8376203554660c1d1fcf562068c968912d2f4fe160051b55bd23af2c483579983ac5075576c1152c2c552303f52c45a06ec4730150f9bdaf0b02e66b11d01733c515f7aaa47d6198331fca347fa3b06c018b95e3fd0f1daa81d8d2a83a678a02e1606334b95)
(br 146
(k 6 7 0xd433650d6e41c47f26982a5818ce02d9d14af7312256058775ace5bd6198f40ff58c661e2a9d8333d0d23f9354b95)
(k 7 12 0x3380d6b9e80b7a322ad8805e2c6998df1d0cd1a5a122dac5af234b6d4079b58ad24696dc80b91079cc732d67032014651fe5f906ee60b81464452585b6b1439c68320a5b06016cf223fd86e2305a298a22b397b06e60681e86c8827e64435a59c165bd62a8aa12cb43472028f57a16bfc18e86619aa91823c91fc2e058321c3248992da5a1ad201402b7efcc6d454b0b9503))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch835 : ClosedState 0 238 (0x1000100c006000000000000000000000000, 0x2072410480010000000000000000000000) :=
(br 94
(br 80
(br 72
(br 132
(k 4 6 0x688137a27c813361941fd9bc339)
(k 7 12 0xdf6036bc1f23a40f9b52f436721b834765427f41f213fa6f2a0c41f29565d514e09db1557a619bec092343656d4c33e825b6723e8716d1b4a4d39b1c9b871f3688e3361a2b650441a08ba41b2a044dc318086b683a39b11b9106e368886d370d1bee4438acc355e7fd1947b8986fabfdeeafd27dba4740549f6aff0313fa0dcbf28f906ccfd044dfdce60c293dc0ff15a911b37e99573))
(br 81
(k 4 7 0x4c873b14f81a032239a7d2c9f53)
(k 7 12 0x8412c364461d500d953bef8733e0f913409f71cc0e80cd8249f15fef773396183990e76618c18961b7de0c388246f06e61c5bec20060c0bee09d520c3befea9ccdf7e63de0c0aa2a09f78373cb06e15f23a13062ce546fb68f71b3b88ea808fbc1b98ade898d5024141284a0a132a04fbed9dc0daebef062fd87595913dcea4aaf820c74637a2a27aa369f53)))
(br 82
(k 7 10 0x6d2d01229ed93b944c030ac9c0ac9c5f20e52b1127d52d7303b2a0f49d2ae60fec014ff8535795230024e21c744ebfab6610e4e65d53dcec0040ed453658263b2a46ea2f92b662fb2a7c093b0f)
(br 81
(br 72
(k 7 12 0x69df17bbe3a03189bec1b996446a8621ad411218776a3a0318968911d1540cdf354cc69551be6f909bd00cbb160de44868339b10c418908312191651a8f81fcaf4219b399f0cc54c69662b96a3f437af5506ff5f4b13)
(k 7 10 0xf95d1f3b620ce46ecc11023b63b027d1110f91d9896e686298aa7080c887603e43e83df04ce1430347c1423154012317c827061f032b41a0ae237aaa4f6616203220867426962a8053a13e46e4e1311732d))
(br 79
(br 72
(br 53
(k 7 9 0x3549fd09fd0fff56b41f3ff8aa0ffef5a21b53fa408ffeb43687c74727ff8307a72034df23d77d87a14f4c8ca88ddf6e8af937ed46c621ffd46098247fe6b9663d9537f864474e109819bec910c65fba30393ff97ec27e58c176d9177f8266d73af)
(k 6 10 0x38b54e6254a49bb3f7150dfbd458e57fe099037a39458bfc2d59fb8be122d5e9412d02a13732543a39dfb34fc8484ab894837f86fb2fdef9cc553bb30d))
(k 7 11 0x12a86001b523410e9682e011b4839127f54f426048127fe8124a0236812118093e417c80927d5373d08c6e265ae67b9cc5eed982133b36c012be4e42b8b804748c0d03a13e41a72aff0501fe0d3b95430f43e04eb60c570240200f9e8837eb1555ef46af59e8df099b2702682be84954029289b4e20cdfed5ad011d2db3))
(br 87
(br 72
(br 70
(k 4 5 0x7f9be412cce42426c88d13bb30d)
(br 30
(k 5 9 0x1ba0bd9117f8d87191b5df1887648acc91b5df1d2ccb59103)
(k 7 11 0x205be40a7f42446f7c7404fbdf879110f86413bb50f8c49b0ddd37a3e975025e8bb36cb2240cf817f82ffd51b0137a01fa371a82489c9aa184fe9b83a3907473de2f4df577c2bfd04726a4088717f8082adaefae882269c8730ff4fe837d75c4350e8fd21d664d1ff9d837439be14c6fbe3f909e906e8f911fe2e1bea93ec6f8c46fda8e86fcd8d70c537d3947c83137c89b868ff0d9195)))
(k 5 6 0x26831010755e455e10f7a5a0550c3b2d57b3))
(k 6 10 0x10ecc437504a6d370482ddf870f1225a30825e1817e93e405850c0909522475ee6008edee1f70c010ba5c386986c07dc8c12ea1067216fb848c375870f99))))))
(br 40
(br 79
(br 139
(br 137
(k 7 10 0x9c0fdbbf66f4361de37160f81c1f750506901a723fe1f8b00fd64f7a82138bf203935e200d3de801a7051d22c13ee98f043a8e8138be5dc860fcb1922d62816ba98659e838ebcb0f9a83acb19a7a1)
(k 7 12 0x35e2c216b8b8af670791b7e2f4df2a61d1041404468085c17124df220404f46c07414069c34ed38952020c94c341cf64bbba05f659418808eb091603b4edda90122c0231728b9bcd8661d9b2ca2e0e83dae29aa8d8a84fe0a9e0404e6fca1ae7c6832371279f837a2e19467b24f8e89c07f080fa949310123))
(br 157
(k 7 9 0x1c839e1138a839d705f9d70bf2035a9609ceacb7091807e59d4df202aa1164fd6318c637567f874c980916c7962080a3a3e0e47faeb150912c02330a8024ecd8ea0a3a0abbc0a8dd908c07152700fc20782a0ea612f2c07e59bf280fcbcf3921)
(br 166
(br 92
(k 6 11 0x16a3181b3901670036a24f58bfc6d18c3fc8ec059c1f4059fac0910812c60f57fe3fd9f4a7a90ac7a12022f9cb0a70222db24b3fc9c4059403ed44567095d)
(k 7 10 0x35e1071d4952199c1cb443077c204d283a285d0aaa815004cc39a9654b0236501d30f174338123e0e0a1c855de008541cecff629c1c328141c54120021e4feabe4008be400b487da91bb85791a285def328013d0064cd446ea003a61fb3481f81710f1b))
(br 184
(br 137
(k 6 9 0x4e6a0e91ba8c61b0e86a721e3b8c7b25d0bb3a31ec80be7acf49e8402eb85402631d02a0a35390708b39670573a27318ffc07284390fd87e08639d138ce722f973)
(k 7 12 0x14e9d9b0abe8275d1c8d807a9b886b9bf5526e3ed3c08499e83c2ae2169d41c9583ce89b9f102ffd7dd9012135c158b056045eb94e4239f22c9d37c8d80aa8010d0a72d07399586d07150c49bd91c602735226f667d2c4d8e62c46d389c70cd93a47b225873079d3901d3))
(br 148
(k 7 12 0x3610d3fe6509c6c1fa123451dc339cc8827ce6bc84c60e80c183a2a0e811bea2a7e847ecca11c8740e80c882bd90bfe0fd8e93f423e1dc74540e53fe8a2d068ad941c276c994360d9de8407ecb41db381292360127b2a67771d75)
(k 6 11 0x7237ea6c052c370c74226c7fb3a6f90dfe7129be848394da3404057751fa58cd8480918c726fd370759d316c8d45a02078af245517472e2a7025ff))))))
(br 89
(br 72
(k 7 12 0x8bd325824008e84609d9087d76720429630af0812da739632812d911abd87651d21c148ff442ae722e08ddc07eef5254221d9c9204c094f43b204ae92840c8b284b4e17a0ff48b28a83991398d42433a3e5aa0675f9430cf9514ee3b1a8ce22848dc388b09092dae1252341)
(k 7 10 0x578434b190f4921033ef7b33a81f234543571669a30432da0244600bff70d829a7aee0092c1b404946d0b81d3d334fa5d380de44f474b48ba4ada021f09007a3fd9f1d051f0360d8ec8ba83abff5d6024b3b8767))
(br 114
(br 81
(k 7 9 0xbfe3a5a0a6c83aa1430023a4eecb3cf80bce8480967050123a768378cce5a50821f997ece023a35e7429a7c86ff06f189d4feb3eccf8380d011db1601d322c24350026ff287b4010d654b0f)
(k 7 10 0x24d9895f322902520e24acc1525418c247f383d60eae0c4042dc117a0352106f4d98d2be869c312f4e28fd1c6bca40928496fc656c8863a0da0c887838f087acc0943f854a528910fe1a7370d4002ca43c21e32524ebe1070d037160386a1fc2490900da1fb1d20c887f086507498767))
(br 119
(br 81
(k 6 8 0x76837e80e73bded1b3961f0213673da124f93e1a19c74140bf4ce1ae63e83411ece5878208e72c6703f61e9f65910833a13ec9d53e3290701)
(k 7 11 0x532b8094041feef900e5ff578a9b21d1021fb729cb5e73221e0e43c06f08911be5ca1a8ff0100f0907f81e1a4fb123c249001910d73372940092a6c7080a6c5fa71fc9b8920ec984a9b384b3d2556a1e1703c208393e429e11c51a07a3fc4392ab4daffd4d0101e0ff118253d3a8482707155377))
(k 7 10 0x7531863a32986af908ed5043b0393bb85e81d03221e054921e57b98c87a5314c3d298be72c8703c8d9419838abb80f0c32a0ea62ba946d06a9b3876013de760ff0ce0f0e17c3c8dddd49414c942a370f03cac3287853dd0083c1ce6ee00947eb98785373af1595e365cc29928dd0b3c1807a0ebd4c950ec6c1ece07a67870777755d)))))
(br 64
(br 67
(k 7 10 0x961c11133a980966a8a3e8607d2a873204922861610842965303571370d4647d9e940f8945c020741c352d07e180063655da1891a02da8a162981e024028a3fa2038ec2340744c307da2b689a1a86e123f92ce5394c3502848127d2a8558d351701b0545011149)
(br 139
(br 95
(k 6 10 0x28d47c07ff6a1a6405cd43d1b1f67002121709b66ce922692c136187ace1f9e25bb44d993388a230f77)
(br 116
(k 6 8 0x8a26229904c010622e2230445150c21d08232209d787e78e557878549d898227a7287a3fed787da8016501f6a822681c05ad1d9577)
(br 137
(k 6 10 0xc7bb7a13d085a05b0f7824c582d040b1551fa0f8fec9c07e2d06446c0ff64f4e138d827bd4135033c8eeec89cec09c775c0d72c350c9247e84011da70013fceb83f160f8ff677274105)
(k 7 11 0x1af33802162a75ca9bd1935c434a005a91101490ca0201406a409808d86a2f9e09f6c30c99aa45d008d8dd27fc5a0454c3ea41d1714ea620d4c926f90a6227a366e0375e220b06a5ff0046d25866c0ba0874328bec865170746f5c8b6d881531b5515))))
(br 49
(k 7 10 0x548643916129234c8d27c80847879e07d0c0fcf14a9a4b2aa98c94a5284b1eeba969cdca51ae039e12108974a06e2e979f0ece11484154efdc540082802451da7e40f0776bdbee1200901073d3566425a2b3c381ec680161c687da81d15952377)
(br 148
(br 22
(k 7 12 0x1420597fd1487770ce5a9b0a71d2080800b39087cdc1f07f84892248961f450139fb6cf0ecff02ca5670ee43360cea642010f8480f9e8027622df41d174b6787f71dc8c24cc8a61062f9530719107b61608c7453277715)
(br 4
(k 6 9 0x33ec97f627a108212118255c6787074230aa0ca97fc4397fc19e1d2c21a088fba576c1f0e8491fa101f096707c0897ffdd0c4995411b026e51129842098f45654876777)
(k 7 12 0xc6bceb648ed9c670421557a50273c6767c38010915c4e2a001cf674b87db2bc114306e220e8090e3ece37ee0052405a9857dc08474bfe0f848541fe239500366008429f90ce3fee122301b371149086479e0ad4b67cf87451aa2a0368fe4018dad13ec609ed38e8aca802876777)))
(br 157
(k 7 11 0x766509f90fd81f61223044c23711b68c20488d14230f33c232136457dd5c08857dc6e232706e23212a867c89168a820fec9c246c99339244b30cce1f9e33830cffb9eca1eef0e13a750e038121611bb9080335118f83503acf0e961188fd2b836c6dab2896630e1f9e1041fa0276db2763b918a7fdab6462ca2a8f9)
(k 6 10 0x4b1b4cda61d96a496515016248383f46a12338122283fc9f52ced9f3c04cc86d4567493bc399e529b52a0f7723))))))
(br 52
(br 139
(br 116
(k 7 11 0x2043c14e123eae0fa3477ed081c72e78a4e5032847d243f84117979e1e03f3c04364091ff87a48f8c88d4d1b27a1301364b5030f7706ea70ee425513811041fa118d96539247ef4246b98886659d983277a07843cfc11bc68b8a741049bda9198189c3fd9537e05310111)
(br 137
(k 7 11 0xd7051b60fbe459c61bdf5d0bacb630c63fcc197777641b36c6de5f5916baee03d5ffebf186493531b7bb7a0472c3f4f424e19c2c350f01107df0df0722c3c46445fe6f9cc931e82317d645c8e59beba116ffb04e7fb05071f41)
(br 95
(k 5 7 0xf41713671dc033647d9ecc6717f842977070a40fdea37840b87fe52ee0042e065dcf0f)
(br 67
(k 6 9 0x38c42376a42ee2376a404f11546571e31543fd29c08ca2e138ca6202366191a2e0280b48ca33ec410501a7)
(k 7 11 0x1a5b25dcf01c650fe9081f0dc58358d17d733c59e7b38a40dfdd7910fe13848bbf1947a0353049a90305110120c0080b014d02f5d4dc2520327aee36831d7295311163da12ea5c4421c57b521b0107f83d67002ce3e002d75314c3c2ca46522e9ccfb12414c61e8a9d7295311379b)))))
(br 67
(br 79
(k 6 10 0x5c1c17823b047f90c69026e40b8878262f9ca4b5697cdfa6d677301f370900bb2235042c2fca58080340c68425f917491f43e4b032fa631c4c6388fc984802035553)
(k 7 10 0x37910c836a5b9b382c066e3c21e37c2c7a339d846caf087898e63a5b41ecf06ba024a1490700983285241d9c0f07f2208280f7da109e11f03e0f490972200a9dd24b6d7312438a34cc1b810732229efc0c8d1f010fe1024b6d386d0407e081fe13690b21))
(br 148
(k 7 12 0x19dc20b3b80587241f709024aae13ad24dca71891808174b539a64606220040f40d9d2e1c01090673991003f52d9e1c0ecc199b50cee479e025a3e59c3673220307b96418bfc0254c440dfe2383c26e3bc3838369b2450612161dc33111fe8ee10f8401b11193232113625c392613b219c268411708124930493c26e12613c30e0e012afc204893a63240b4c270911231f)
(br 157
(k 7 10 0x1e064b048123088c230e4272cca02024e59891aa81888ca6f90e1f861c8132359c0e1d2c00e584e78721191a02276c84e73966c94e72ca1be1f0e23032137c9b104250e0e06a22cf02784dc4595ccb9f0e1e046f58609231f)
(br 166
(br 49
(k 5 8 0x31eb8d808010fe9d3a1c45e9919ae6f8fe4df07c9e8417f8c7967267822ba1f8b09)
(k 7 11 0x1636b380bb55d130df090b01fe1ec8b390811f0878f8ce0261c3c2ba1c3cdce79e06c44110453fa2fc86381063d767011b370ee0e0cf0c3e1c11698848c2118c8b011104422c04c623222ff11645b1888934580916c79e0064c872c6583f48bdf5d011df0118b2ff917b60fd07116461e3e123ff))
(k 7 10 0x19112588409e34041080cd8962941fb11d3a7370ee0f0e00517a600aa919be2e8e422d1fb424f4e09e84df39e31d67236121d9ae2fc95e3611b6878a51f1ae139e32065b4014d94b4e6e35f7dc60087c6c2400848fa970ece0273c2708c0c8437df43612baee3f9))))))
(br 82
(br 49
(k 7 12 0x98a968eb0cf9607ca00f9755cc4d148532a1483e403e50f09c17c14741d39938a808c0447440521031cd76cc0104c94272119c6704e76260219cf452132512c5629210462b098090e4a5381fa4b04e0256422f9cb0f456004861d941283d8b09111ee5f902855ed8d1302f1a422a4382a8747e8aac37d549821af96263ff095d07)
(br 139
(k 7 11 0x26a987a11a7c3c9f60f5cc00534f6cc4fc3966461f9e061190706794f429b680df7b62ada0e5a298df095d0187a5753932c117084aaa62b66221b20ec201f5cabee0583c01c549f639807dd6b041cf7dc0a83b0849ca0a838956d7287918989a27cf476c2367dc3d039b276c22a09ac10049f27a04fb47e87ff2a1e0f0e32c2a0eb3054b5030f2329)
(br 148
(k 6 10 0x13a542b0082d0dbef2a3a36fdc9c544c23057d7966512a3a36fdc9c54441c0090a5421270acce060452a3a6d811d51d2715b3)
(k 7 10 0x3a41f295398274072c1c84a425808ba12002faed8d5e8a8986773cf02a161d826461e03d17cf2fb82a9513eab982b010a60f94aae8ba6111802c12b0677a2a263088c56368488838ffc0f11a00826f4544c3287e79caa317a2b6622078ed3b6357a2a26258ca1f9e8f91967982b01cb9d0011521bd1312c1f9e00715bd210a6b4e2223ff17))))
(br 70
(br 139
(br 92
(br 78
(k 6 10 0x91cb6c8a16dfb86a7fb6f819521231ff41508dae842108011ff889bcd84210cd86e00cff7ee01b3fda450ae8d86848a0e58cba15d09)
(k 7 10 0x21223cf35409ea83cc40f0985d0f294301eba308da6e2f93dd7a3554e6ca60c6403722621e098825f1dacac36329430077a29cd806d91504c185807b687626d957c93603d948c13153114c53a985fb5203ff77f9ba64d753634f809f706922bf37138311))
(k 7 13 0x6b388204813b636db4b53e0e048dd090ade93f37662cd9c29d50f1103c910c7546d3e16264ce0e08f5c1205447ae09f7db2cc6759fb8da7e940f918a62f41c7c24005223e1114838076726599b60887cb41c54246d4625a760a6aa356cdca43a20a60ff214d01aa6521fc2007446088de8226f99454675086b7a1250a049f11230fcf))
(br 67
(br 62
(k 4 6 0x708ac1c7d3fa07f84560f9)
(br 172
(k 6 8 0xffa1e261f0e6c2911120c2a0a88902015d55015911c88886671cc4506ba1f091cc0f5379167730f21)
(k 7 12 0x11f707db07822e60260f90334a2b8302c11d11efbed8421f9f0ac11530f19c420c99c4c3ea582445cc03d9c570603c9f6372103c9f071f27cd10f072120134e6e53184072c2fcdd83062ee6229fd2fc867a5708421f9f00884aff45c43c1919c321ff42c4c25b390802258bf22e4895f2150911736d)))
(br 49
(k 7 12 0x1c6401fae53366ba5954444ce885a048d87e781505744119bb3016b884fb91a0ff1aa77ea7f43567e9187f082641fdf6c370f1da0fbccce9fd0701c074fe8991743e9fd07f7db0797e4b31b0260910eb842038ff680bf6442a031111a0242aa5a561aa366d190dc36e584b382f9338155504d82008be4272c5500fcb3909171173)
(br 148
(k 6 10 0xcf7a20d5d3e419d7b69f168ffc442fc8b42b9f1f073ac8f907322eb1b20e7c2c36d5c37ee4187e7cf707e7c5a3ff13e67edc19b23e8f9b3)
(br 157
(k 7 11 0x6c83c3acdc4622e61fec0841d67b33e7b891f71ff53f21ff5225fb0f570bfb1507fbc73eb1c80155311b041f5e584896cb5e8a8534b05425c204b88885a01889ccad0fcf05403bd054e484d9013c22b07264092b70878f8ffc658481ecb5e8a96a0b0ae6ece422643c1487abe79b202784561e3e8f9)
(k 7 11 0x497e4460afbe0fb601ed4b419d1f9910b1b0442a8984784112b0732223cf0f02baa0a87922368b45f233cffa08c887da804e442db4cf1b431b40f2e84b3b980e02b0f911d8320b731308ce79f6a1cc859ece19e12463e8f9))))))
(br 80
(k 7 9 0x4a9cc00f9b507db39a3e42991f3d211f3b61b1508f927d8aa49572101ce221f0888b81bee444c7304da4ed412112a9f3997e415218d888689a32838150701c2a1077c254f6c914a8da7c02a3a0d29431340766cc3152901316ba4fb837325)
(br 68
(k 7 10 0x10613532b42e25956fcc10d0ec2a0927cdf60f42704941515adb06012fa5f9c102ac11707fe033212b977e3686894f5cc4424424340d5f01595488f87626ae4a82a5a056cc9f37054b45c95305b43b2d0d0123e08c9f2e5931d84f9152511e10432d1123e4048f8b9320078c47f82a8f9db2c5ccbf20123f3f0e244ca42150f96df81523e76ce627e0d5c1f2d0d2b)
(k 6 10 0x448c0ecc00c822f90658be40d24941a38af438cc8dc5c1c51fe7fecc808ffc45cc10411dbcf1582b412d91001bfcf17e004bf21a42560080252cf197343)))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem branch906 : ClosedState 0 238 (0x1000100c002000000000000000000000000, 0x2072410484010000000000000000000000) :=
(br 108
(br 94
(br 154
(k 7 11 0x870e8fa715f2673d2c67b482e7100fad8dcf1fe9270c67a1c5c5f1473d2da61531b9f866a2261c71250690f44c3e1ae99e10f1a6a4a33d2dc4871dd7c4b2351c870fcfc3d700f545dc8ca41a43c23af11370ee3a0fed24a6e0dda4e41ebb8ef521de74ccd347234d056ea1a7843c0f23c4c3805252898a72629ccbf1ebb918478907fb310f87cf01)
(br 140
(k 5 7 0x43a081163390b425897ee8e0bfe5b72417549)
(br 147
(k 7 11 0x1860046d1c0f47f30e06b48a273277bc6d0433c562317f846bfb411debfb0245fe4eee0091c204b44512ba92089d477a3c481a6fda6cfe15846cc01005b5867a8671838df8027b5f95fd8023d93771bef72fec3c0f00bf8934d2fbb80f535446e02232a3a0a82be60ede81d15d70379e4685636151d0131)
(k 7 13 0x1cc1fd1d7ce76a0b4445d1c811fbe45df22397eed415a545a73011d43248e35c8482d51061d511f217ca896b983a28dc9180bb88e731cc5ff5e0025a220490201390112ff80802ba15802227f47b5004c327e85611a71d4305a472b04d012d1103d39eb004366fb8949b39d))))
(br 82
(br 154
(k 6 8 0x773c054b3c42eed389282a253885f149280787f48f3f0f5c0973dcc1d76cd829ed2b04d860f73f142901f7e3dcf0f552334d252301)
(br 144
(k 7 10 0x49bfab721041c466bafafec175c906d4052a81d63678a626126be18026be1954138285c276c6403bb6f7c3d70f5756d8e85cbaa991c8c47cf026522e5d431a8af44c1fb42694628e83492c050400a0877cd4411e103a46208774441816333)
(br 64
(k 7 10 0x193b412ece7a8819552b0640cb1a88be298cac84e51250904e9fffb5641c19008074073e9c5f83666023fb5103202562b5dab2004173c4a13ee5294a289994ac79e1e8d9cf33011ae33ef6694d9332523)
(br 174
(k 7 11 0xa212b2658b42b04c8c1c09bbe42087f44107eb510109428f68085f2046e61ffc118145ffd6220201fb4be76f5acced78095919c4b1333c5651db3942b1183829a5ac955467404d33b76ced9d046259554404459e2f9190cfb251da5229ac89aedcf09a5)
(k 7 9 0x11808b20e89c2341013d057ae2c8942694090045600918896417f682022304e79980141012b21584ea202afdb33c5601c948c679384d283184e7856d71de8e12b208d045136c5ff0245fe7a4e033a2c8208bfc231d0701578ed67a888c09f941329cf09a5ebcb)))))
(br 76
(br 154
(k 7 12 0x459e0e4dc1b06124f584cf33c64131c976979467f290e33e1c049b43ae81167a5b0ce51443fa8262b67f28787f44749a0c67f283c07ea380dff0f9f8a2593418090629f0c35740104445cf4b0ae0791e1f3f0ce6cc107ebb66d8014913449ede50fe8af41fa89a24f6f2e5a7fd140960c1370d7fa82ef505d2505f0f3c13e14fff28780bfc3a0fd65808720980e98cbcfc34723)
(br 90
(k 6 8 0x5d174323fd05fe5d330df5da5174cd140c8093a33cf007fb959f74a61998120258c7fea39d5d47)
(k 7 12 0x2284d28ed0908e95649d5d05dc311c2464ed2580247fa73d65d453b4094fe43781cb47a5024ba679e0591d47a519e6633ce4cf47a517f8048ce785947a583096678488d1dd4332946307107e8fef0ccc74a503fb470746ccc17f63a660bfe2f6d04cf07401b5479d5d431659e044055fb66784bcf830468a47d7a50470603a2ea523753331)))
(br 90
(br 64
(k 7 11 0x1c04ba2a8fe02438273c7f5db30122a1da7fbd92530c25095da50ac8712801415d671df22d055a60e809ba9d7fc8aa20808fefdc9d6983a036622661fd1c176c8560212aea7fc41b38232a3b53fe4a8899d140d0b9fd1ecc0c9b0185a02002cf0e0084e78a1d921c634a97fc19da69cff60643a09285392b0c0d3a03f5de47415d35)
(k 7 9 0x88a968b919032ba523b70c33d9ce8ce679e1685d709685a5f67b3113ff81fb06694660c818ed19039493221f0c643d4c887ed258ca18096d0e43d874b67cf33c0bf58c2e8cb6a18208a802ba665c841695d352d1145))
(br 78
(br 64
(k 7 13 0x5ff20ae8ba096848d5cc89a81ac3e7a290e0741fadd2891a4b00c384a510061cff7ee6786a1a8fedb9f0e1fea068bb0f2a06438b406bdea39e43bf8783fb0ad4befd6094354a8795d90030e488091df7cf43)
(br 52
(k 7 10 0xcf03fca0c8800daa0aea1833110273c5f75c18cfa504b00a7f45ff812dbd79e6b7203fa08d0904cd77645f324be226190e4aba39494729aa8875e2a89c81287d981ea7fd2fac0f1220a2501fd39174be587cf03)
(k 6 10 0xbaa100dfadcc0d47339379195691103dd6ba062e85d03f3f96841057654747abac4451048e73ca1830820201c5a73eb11012d3a8825cf3ee40669a117304fe9feccc3e8482bbb27ff)))
(k 7 13 0x6b94a50a133d90bf9606221900233caa20c444b4176966401258ca19b20e99864188d90fdca998784eec8c444b4590cf29ffc0677e27574f6850c59ae99e2b12a82a14e88998d7644b08c945607a4b9e5f110236a830be232a1e06c21068610c54ba26658ba860326cc564647689bf96add046037212ca8821735c230125eb02a031702bae01253111af))))))
(br 113
(br 82
(br 95
(br 119
(k 6 10 0x31401e747c37f47e4c961992c37fa6e2a1896ce0cd1c073f8f84fb62a58b3039be433c48e809e852ad2e83d33cf0f)
(k 7 10 0x1048f8d7c31af6e0a41c7c24b767a59e92646b5f0c4a12a644edb8a23ecf3d4b031345d1770c7e944d0781eba03b27b216809a2baea03c00674f6bf2bfb01f2129ec9db83d4b19d6623f401253d0fcf19e9304a3b3e0237c957403d683d1d2d01d74255f091f33))
(br 137
(br 134
(k 6 8 0x5983e4270678b4107eb7d144ea187c13e4f59c9d0fb0c484ec584a128ffc9fbc2081e3a1f33df37445e5866822507e88225dff707)
(br 80
(k 6 10 0x210264a210e9519b592bd4a21ebb908a37f81c44145c64e0a21144954c02ea852b202ea03ccc0f21b7)
(br 71
(k 5 7 0x220bde26d98421e13b161260f3bbe3ec206621a727c83e329f9)
(br 62
(k 6 9 0x26ea1f385332600f3a2ce7467264e93bae0cef8ff47f041392819531f8b1be4a128872c2529c87ac33022e62685222a33b6e0cc0744ceeb84481d7ff3a33df1f3d)
(k 7 12 0x131132c131f01e3ec20881e85f2224f96b90fa88381eac8883d931f1903c0f0703d9c0f99a64bd253d4d0778f9980fef214d025ef051deb2ea4481ef782a88f8c8751be7aa20f4d26d4a01536251f3307164039476c25931f19ad1d)))))
(br 60
(br 151
(k 6 9 0x4108382233ae19d340304484640299d345919022b21f07ad1d0222fd038224d01f29f903fa5a51616045c20644a227b5a2bf141133adffafc8a77fd14c231f93d292d)
(br 165
(k 7 12 0x2fc89c01c507a674d12c645ea6866c3b7d9860ca583eb7333ffd68e80f47fe07bc69623ae2fc4636b402818cc089080503016dcf475de6ff35c089e8094968330106ff4d027c80abf4a4842cd70ae4f90f44427c96e229fd9d0264f915c59131f07c87a08dfb384b27c8c53d1105cf)
(k 6 11 0x1ae4a0bfd7200b5fded85fe036e09f2c1e80dc8036e9fd9d37c678fd08084ca16a6aa43e40b8101b91540ff7eb939be2f4dfe3d331d05064191d0843e5a408041f3300fb6525cf67)))
(k 6 9 0x3d04b463d4fed081f01c3d74cc1f07e9c07272100744b49e807292d2dc11590b9d2cc3a822863a1603e40b650b56603e42c17542b6ccb4a10285a287a299ff4cee60ff))))
(br 94
(br 80
(k 7 10 0x1397efbc2ccdce86f84ed9be271b0501e135441f3de4dce8090aed84d511b05330e40eb2855ae0d8099802044010d7d9b2131004be12c044c0680b4425cacdac80a26d6676bc068087d6d2b9366c0953145121369a008683e49b9ddfbb21cd072f7014b4e7ea0c4725ff2777c1d0a93fe1c8576c1413739504b61d39bf373a0a82805c339cd03)
(br 79
(br 168
(k 7 10 0x24f44a8c4f4b4376a99a025efaa3e5a0146a1287660c53d0496b08134b0b45fa169e8683dd537890ad9bf35385a2ffcd79301a7b8b36420727a6302027c9eb9c8b3ccb1aaf8020d7346c03a7005af365a96354e67a2f8b50c719e8b37359cd0951)
(k 7 14 0x546c516507aa24d87862a88ea19122389d447c44efe6908dfb91449c6fa8e69a99a5cb342a8a819690c3340ebc669bea71bfcc51ede8e908b91f669a8551507fb4ba7032d5101d1f01968289e90a2f3624144487aa39a350becf430a6979a423981eb4875cd444b89033907a5a67a8a243986f1206c3def3fda89c8004775c0d7d2d9b2131))
(br 85
(k 7 10 0x10ea9684743b307a6625645946a438861a0aea59857f81bab66732d10e6aea261cc175b43dad4d9b07f83e5982a44e66e03e5baa21d9886e61b5e4db7c37d225fbef3307448f783e43539430ef216508b1bb9779a8f83900594a97321310f)
(br 87
(k 7 10 0x16abc1aa183e5b6610abcc518a1a9a5aa208707eea856cc198aa8af81a8707c0b406443fab261b94447871b4091f2dc10da5a10c3e2c48390101f266238740f90d4e50c3303e47c8121c813921310f)
(k 7 10 0x11dbe0d6cd5f1a0863431d78130c1ad3b6a586a1503e1c9410b6a4c21570846c14d39b9661303e6abe0d4cca41f668c46c4b0786a216d3951042865989c381e06a2fd0d430862f93cc4ec8a1b35b466b4862df1dc33d21c629ff49a0f37137389)))))
(br 78
(br 64
(br 95
(k 5 7 0x10e44cc848b1e83c941e8fd281e1890c0435208037e00cd62401254bcf)
(k 7 12 0x2c0e90abc6cd90d816ca8a2fdfc2d533500fb62c68cc08c6a5829b6c68cc11a581066548cc841d257f0954c07a59b3702c45a0c7c174a0445d1215e33eb01314968612e2c039a379ea20861f330cc3d81a707b020e87a3e661e808d94ec5004cff3fe8426fd01c766dfca60382e943401a253fe917640de4dbfa831f5309))
(br 76
(br 95
(k 6 8 0x2584dc51374e013707a4aff220027a4a1981e4b2507a3a02e6266f98a020f32c35b919aa22d034bcf)
(k 7 13 0xe6174cc24f6c7c335d812041d1b59f66283ee340407495c2a51f294840bf6b54a5288474466c258081d732fb3c84e411708234a126e0019ab6af86d01112e4173160f8129d2cd47c6c1ab68daae1b39cf5105a22a5024489e808350112c0c44088ff4913d07802019bf4011d4b21730d))
(br 40
(br 114
(k 6 9 0x6c8d4a1df0362fa2b299f3e01fdd99f33d0eca423288bb9508d9a8784b14e6c126e0843ca67f0d1fe1c1c5302e6a33cf0f4c3cfa551)
(br 119
(k 7 10 0x4b4527c024dc45cc679c87f28e628a18e85d13fbde0e106a59629cff7726a29c9ff450674e1eca1969cef3912772cb099fd921c3bcb43afb3626d03de658e9c988df779c807a1072cff578393d2587ee472c4f9cb7c9f4be4bfe6fd082e1fbb9001110ff4f4259301d9d9b03f61d01c521c4a0d4b65cd)
(k 6 9 0x963d235b26a331a436b99eacc6a22399a4199e94c250e66b64371e81e944494038e80fb2ba07a9fdd9668e425a9f646d12e6a884fa5ecb35660f87cf)))
(br 52
(br 114
(k 6 9 0x5c87250ca09539b8837f0d1fe1c1c5f86d910de10ddfc3fc3e787816b3f6f7ccf0b4347f605c0c12d08d9a8be6187f217cf6551)
(k 7 11 0x1b2438dc2d0586974652e8fed20784a1c944c5f00974d90e7962fb292974d4094dc1e94129b8bea20344b376973031104401ce66e23ca6f99465efd08e73439310b4be13aeec8224183f469930e62253c501b4e3943a58190866a50176feeba94e44b13216b6a5e598a11078b895446d00eccd90f87cf))
(k 7 12 0x24425730e6221f1041fad05977dc0f17cd4250fcf8d9257307f848cdb307c3cb39f1b33e668599e310f87c894ac536a6c830907142d901a08628ffc445c6c8492b99b81e9f1c29a0b910cd912114dc22227d3fa6d128f8380b6d006d24a2447fe222583c85cc3405dccbe062cdccbe4a18ae72229812b2e68c406e66e5f212947c00a5b14008de583608e28b8cd6525cf51)))))
(br 80
(br 66
(br 70
(k 6 9 0x8406b6808be96245ee3648a2734099f11034be090039a0a0f9034216d2f8249105370e4245cd049d39b512c1f4201ae696085b41a02627fd)
(k 7 10 0x511b8210108bf80a0513125064145fa234a2e8234a0a71d9f01fb9a0a05ff3e2e96ce90201068250486245d194c4098a974ea3a2c852591d07844bb4b19054624fd08ea5d9d1cd3e8216a2415734f8e800bf8a80f1d9b652161))
(br 122
(k 7 10 0xeb3a9080a06508a3b60a84a134a36d420a42015440c52a84060aea04def90dd9b946260c41a540c0a84936019cb5d2cd735f6c064a320c4759d012853a932ccd94e9b0303bbe07188a90b092a6d0160c06808240a26257540a8083e7842c808b2720904ac3831553af)
(br 138
(k 7 9 0x15eca10842c2a2036a4611d0435217d700c2c835f484066cdb014b4289fe465f30fa065a8a0846cdb004cc42cac20a76ada0fe02ca260094f86bc548900355258cb080d132c8220137e97c20565dfa7f53af39)
(k 7 11 0xff2882c182a0241f6d3a04a2bde2ece9982fdf789b659d21610028bf47fd51451cebc6f86d39654539b08a70a8296827450e5cd5e2ecdca2f72b439a54502e72e70653a6c15052deb1be4db9ce8d20bb99c82a4508a9ffaf059503))))
(br 92
(br 76
(k 7 11 0x1de66b4821431d3342ec7f921cd8319e8667886439b960bf27206c26680c12c1907ea3a10844b43e8e7bc109cb3406d21980cbb304f49f3fe908ec88681dc3098914317e3050e45b53e7a13218712c189e84b69130873a39cf01012a96d0267c09132527c53e6b68621e0c45f2e514f9b062601bcb22628831d4b6dbb04f9610db97d60ff217f9cc18349fe596721d91432137)
(br 79
(br 70
(k 7 11 0x1216a2f9354eec836838e45f24e8e65432838e60f3437c9684ee68c6442502e72624eec8210aca8ca15194c417b517c81205c84e60f34dfbc3704a6e122a56a729d030e4393d0e47a2883d686d092584c09129e9be6b48bf079b8312551cf)
(k 6 9 0x1e9b83c10a8c18625a0d26ecfe50266e0e1896a28cb0953d9b039d01ee5a7f6741edf85c910d39510781541e68323a0a843066e2d0761))
(k 7 12 0x12c611505c1a8d92a8e79225310c31950f07a12ccd7e782d4504a0ff0a669911686d789bf8238480d9ab216451f5611d0470ec1ae42a4da5ac853d712d64264a01f067ff1079a0f12c8a86c212da44de68c7bebc84dc370396143578a82e2551cf19)))
(br 85
(k 6 9 0x2aa690b3c2a9083d330651f3381a7370b46d4d084dc0b47c3d4dad1745adb5e199b01f6183042be194303d1f1305d4df703c1d780e07cbe0f06108650c2283e419072d750d)
(br 87
(k 6 9 0x6b848fc48df0fc4821892d03e135e07e240dc8624b40187c34135faa0fd136224d55e123e07e24864c40af801a789c5)
(k 7 11 0x2e87d849b01a3e122eb085207f0434b5d41284b2bb212c84c416b5d16123f5e2446e0dd0c37e54d8903e4a12bd47d431d084dc618688f362184ae8cd28834992d5c1314c48196109f35e086da964180d8624e44b0155c66f79721bec0c72b695c5a3e6b1209f225b6c49c8253107e245a06a963f5e0d6243252894194b57431b51cf))))))))
(br 93
(br 82
(br 168
(br 116
(k 7 9 0x24908142c572dd340a6dd5cffa2e4841db704d1d091f05b307a13316fc842226db819110127a26e29084d01b705510f4b92e40444255d7b39629e6c554680dc908027f20835cffe529245cae5ae88b11fa458ffd04db0eae45c17f936d71d05091f07)
(br 137
(br 148
(k 6 8 0x1aa038b8215ba88b751b30843a51072d002a200d981fd7004740045feb2a20fda2c8511d0a2b3d772108a7d90e80ba8cd51b70b)
(k 7 14 0x731643db13b41f2d930565a020e499e2c61cc0feffb946bf5cd735dcc272fcf195f020580fda39aea3f4b10088407f7dde0fda047eebef839aee6ba7ff02b59072e851590b2c7725d0b1ffa080e10968211deb02dd4213b566e476838f8b80b51b7))
(k 7 12 0x75adc21ed021b77582859864b2344bd72d0b202259085d386b9094859012dc9f3989baa0ff28908584251ed9b055010703f9075d00ec6809080f40737c9d23f94deb80909482129166bf1b11552d05f20ca8857a8acaa8a208dbf2de30a47f29b0721ed2b)))
(br 148
(br 116
(k 6 8 0xaadb1ae134a0323e2e4bf2021255b10b78b55030058a00505ae013ab661f4054474547d0481b8d01a721)
(br 80
(br 60
(k 6 9 0x12601b91722715db0942a06320975c07455f4269408e08557500fb37d89ead88138ed980115538250415538255fa01ee414e4ff01b91d03a2a14e020927fdc9bec008a99b4eaf9d521)
(k 7 10 0x8fa42758bd5537d81d37d88d1d57c80255087858773aa042262907c8da1383e51441186af91d086e757dc54590b3aa2a58808a7d5210eaaff06fb751f5b62a8a07454550cdcea83fc7502995b93a8db0b3b63a0f915070540270f9db1507ca28410e8a94a21b9d5f709))
(br 62
(k 6 8 0x2a80ff28929722e4d7271519db35c011d158540c15048ac2b00fd07fa28b91fd5b336dda538484e560e29d2c551729c246b8a9b34e2e45f2b74b015121)
(k 7 10 0x1f4544c1e89fb9ee0969c498ffc25df232b302907ced94ab1091b62a0262baa1f0951158381641fe7a75054522c8b27a3ff0f7054467d41f4545632290849a3d46c219b1df20fefd45465444d26c5123e45466cc1551fb62210276221090842cdc87c24210a4b25f89ed8aa89b6212b07ed))))
(br 173
(br 68
(k 6 9 0x110583e2e044941ff8133d29c44976c6418c2454415d1da2a650a5b6655125a50528884c24ffe7fb10ca4101175bb36628ac9c413f89413da87cb9cd171521)
(k 7 12 0x220a24a165210842fe0841fe1084928132509694b72a96e13620085c0580a6dfd6e048e62a4a42af9013621cc541914cd90f79ff4510baea5682fdaa232228291704fde26a25a22a7ca214494a41513086dc2c1f2399740ac85cc11512d67))
(br 153
(k 7 12 0x5ded06347ea089424318486335cd747ea08b22e122c84554096b80494647fa1493405c7c27b4d709a4a134a2281f02c97bd44097bc9d86128f8399c676c01c469b1fed00494230aadd544d03fc410b8a24aeab70944426c408fb4ab426703)
(k 6 10 0x702e2a118063ad88ae1f68010358aa86bcdd386354aa82a4a3641cfb378a129545c610263f91e8ff49207c8a2288eb380ad693fc1607a614515ed104bfb923070121)))))
(br 94
(br 80
(br 154
(k 5 8 0x408ca75f0c1880908722910842021683d545c1588c04961192b16aafa0e4551505cd)
(k 7 11 0xb40459090be462d4911605090379128a680e680237c3983072050995910120baa0b32a133b9b5e0e43c0284c99ae55310bfae008e40d8297aa22aaa498bff5502a37ae139b620ab7bde00ce9b61f77c4e360a2766c26ce80a489d012f54e2b03bbe120b9a008ad012b1ae25019b3121))
(br 62
(k 7 11 0xa8488401a041462aa0a20a9d930aaf806310f00425210c4031500c8d55fc491883e1b5aa36a497ee745c8f8423acd08c0c16cc17baa523e5ea2f349566ce85f210186a3e04e682936157bc6cc544444e93a420203c8407a23673a13ae0b307dce84868350908fd090090948cd51552b)
(k 6 10 0x18c43c0843f6130f7f0cdb319b22b3708aa66ac884ad46bc1241462aa0f95ba8061a92a2292310f5f)))
(br 90
(br 64
(k 6 8 0x6bd2856420580c0b286f462428a0345b664a816fb4a0a818288e3d037450ba50ce6e0041fa2d0033a8e56420e014be2200cb59c1b00f3aeb470299d0d2d2b35)
(k 7 12 0x96333804ac83d280132a32b20f3a19cb44e96d99d216bf8732a670f0feb2290322e15815b28be4526e079180df839084608b980100e54843c1cc940c5ea745c4a4216c207842ce07cd4675e8c484030151721bd189be4b40543c0d0719ed254420f818dc8085c846401806625a22464a99cd718c242202a0e02a684acd29521713564251103001a3e6f45c6725210b45))
(br 78
(br 64
(k 6 8 0x4aae9b60fa29b80d3fe8355d574d08a0707dde2f9372e8c80615c881a0e17c83e07cd4bf607cd4ab22ae0f8df28a5a0ac0c09254bfe9fd904b362b310b)
(br 70
(k 7 12 0x210841c07c241fe0d4d01e03889293e311060f9a422881c7c4b03c94008139a0e220281212d3a3764624220c94044941c247d3f66e3649412c14ffe05c249484048b83e7ff1143466a8a9c8b0925115f0cd254d8ac1242163989507025cf64071f5d)
(k 7 12 0x5280f09210e42226f1437c8b439f58721fb1d01213100296288e483091104a008fe69ca2418490e68be2f8b6cc2b071f03e629af4e0921070c81b41487ac6202487343e108c40490e6803831f37c9684a04b16123e14e3f9513642484250247ca70490a7ec0424aa20da73343e126f95f02419a4a0137a718a633609210b45)))
(br 80
(br 70
(k 7 12 0xa872c220dcfac394dca8a100ce43fcaceb98d5b9059091bcac892aeb3fb20095425ab565362b0abbf410cd8542b09bbf4140b40484628229fd1515aabf9b26b9545494c400fd1315310840a82ac8262cc8da83e41c9265909cb0b2132203950848f911f20a1af7a2a4a038c4f7228093715c882abf4032c444b3160b20a122c484311315d583cd)
(br 46
(k 7 11 0x66839039502362210aa72063ff01bd5064544c2a92c65640133674840cac962156b464440300e74847fe087641cc185734234e8e40d1f22e4a84a8baa81801f60226ab6205d54cd01e34cd9d0cbaa3a96988090bf9160a98815cd1ae2a63b6054c6c466d38557a009890942310325)
(br 64
(k 6 10 0x1b21ae0315253100c620c497af546d12ca8a12503810a3e48ca229463212ffec8551505aaa46228b7ac155dfa472a060a00fd328a80a468a951622a23db2956200fd0105211b3183)
(k 7 12 0x10e68c4253646243d6334a23e8a88c140c25528028b84d880e01fa5ff0521085621c83fc391289317fdd7b610d08284858d082a8e6815256d8d725a50d71525b111a9bc5007ef583f60a0242620fa0a2a3342a39050fa66d3829be544310b9175505230383))))
(br 92
(br 79
(k 7 10 0x38427ff0c431452d0845d9d07f959dd90013d1d2757c094641577909b8091905c857c1f3439036104a758b4395f3501801b91fe56776409108020904a13de6e055b4a21cca81739835fcd02ea20b9c8a22a0422a4a17ef31af)
(k 6 9 0xc0f17ebc840c4b5147686d789801f348584ac037354439094c446074505910afe683c20d67341d84054c494210c497bc18eb84a421284b1620f3425657c955daf19))
(k 7 10 0x68325a00412b117484442e888c4084e60f3425274247c658408584215f11025a7034247c146f416549501c7c77cd98b0812028c434b465d40247c0d295f0dc9a069697dfc0fca8021f4fd974090d951290dd17d451075f11014721c8184a5d01ca8ef1c86fd41110ca98825a71de5a04bdf26be5d091f19af)))))))
(br 78
(br 158
(br 89
(br 137
(k 6 8 0x2248008dc9e6810d0ef804ff30631893e647ea94010b86a9952c4c9dc8c60dc469443d7cb)
(k 7 11 0x11a2a75c1fec6c08d78b04fae03a608715ae05c8421896d1ae060145c86952c108646d47c8b8d7110972ff6d051b46d4b1cc3f636a7e6fc4b132637e12c5c8f95712d4a244066716bc7327fd473eb13eca8610e69ffcd3135060fc3006da718046ca559aba5c4a880f03d141a87c4e1866a8df8be3be5caa21720a07668a0872c21b906a2ecd03894b87))
(br 119
(k 7 12 0x32c3c44c08882e96258127a0491b02107b21e5385d2c7f26e1890c67f83f79b220897200fb23f9830445f26e03f6481311cf3646bc4935d72102239b066e26d039b2313de6285c53eca5826d4a37166da405015de3f900b2396668bfef1fc80a5ff75dc8cfd6697c4d8e603239617fdd77203891d)
(k 7 11 0x9daf06b98072b21e4455035ccdda401c48e8c5314cddb01b6d78584d912946a6e24af86b9ea255f3a0df344d06fdb9370e66e4d919d58b4912b11d0115428828d4c57317d1512d21d0311)))
(br 153
(br 114
(br 137
(k 7 9 0x14e6f426a92274ac07da74679edfd10536208d26fdd706a920bbb92d6807d8c947eceeb86fd1dfbc284ffe50c49ae7c98ccdfe01ebc82538013dd79d069a149679a87d1b27a829d5fd9b2cf83336d)
(k 7 11 0x6d5280535cf007dbf809294ba60c86f4a02eca8acb014a157cae4d73c6bd294a6b86602236e4d52f3c6d453606fd71d6eba942febe995819dfa946ba7ecd2ea67a9514dc0b415d45792295d433d1fadaa54519019a57d1a45f0c012e80cd29fd141b75352587))
(br 79
(k 7 10 0x5d35c0292007176435095a602060a135cfcd1344e80e7bb8129ad08cf010300497b34ea29b2b4a7d32fb242d1fc5fbfd6b4aa9581764e580d6872c9f2529259a6e4a3e9b26ec95d0dd691448ff24b3674dfa3349f969250109)
(br 89
(k 7 11 0x35e35be2247ad20b00c1f6024a6680612e6b3ec255288a7b7e1982a58469e808509ac6b7c024a01b6425cd4b0324e97f602ee3136d3a5c9ae68da89b2125777c3d13a7abfb04b72921284b739ad901091b26a2e894669e8d70e34d704877db05c3f0f7c0909d3d8dc501f64a02469a41747f8d7250085cdc289ffc3d10cd5d436a3f43d2545194b87)
(k 6 10 0x4802a50d524dc348086e970e0079a49014d824a51694ad30fee0c9dc16a23266c566c84862bfc39361ac3aa53401b4bdc3c7700fb874500e24033501755d))))
(br 148
(br 114
(br 60
(k 7 11 0x10fea3aee14f7a139e01326048ff73e0c03ff8ff41fbdf09cf00eef80812668ee1b4bba94f4a50b53e0ca5ff4fa2c3835331bcf00602ee964089fb3647405a60775c58efa9c342417037ae0d014b2b)
(br 76
(k 6 10 0x168e1010251dcd097426a3f892dae101a7370426a010d15a06d1a020d2d2164959de3533406cdf5cd4539b83d08028207f2077d2c44202269bea721cd1d09)
(br 64
(k 7 11 0xd97ec070bf6073feb247a88bee326493e87c9877b0f661583b4d694a0395c88a11b1273415d9bdcef286ce5ff3e21fdcb9b314bee43d9b4a280151894970f226699a3fb06ff2bf7073706635493a51a0d2b2d)
(k 7 11 0x35b90cd7ba3e4bfe13ff3e66b3fc3f63a3367e8415e68015c89fd9dd99faf2e443a7f41ec3cbfc75dc12a6c4b8704ec8c38733c7a33cf524268401048873fdbdf6443824ff66b728a16b34049e8cc20ec909439a9fd0877f3d2587fb1695fb8b9693867c2bcdaf0be3fb4868fe49371fc930e8a168be00dfc380853fbae8dad2b7707))))
(br 79
(br 137
(k 5 7 0x562633794a7933721035a73709928db24dc93adfcd007eee4969f64387ac1fb9d1d01)
(k 7 13 0x550105c16aa8095822404dd34be2d0625a15b125a025600474013105ab301770ff265cd511b1b24224c85f4af208394df3d1684509b8b47fb03350df24127c4fdc83823714853f65a6967ec84a0dd53a6d2628df3c0cd3588ee061f4365a423a034e1686991004dc2b315dcb48413a6e9fb13bb2d24e8e80a683501c99b))
(br 89
(k 7 12 0x36966a628064a0233604cdc536d3a3501002454987fb0604b9ada3ba69e84a01c50076601998456d774ba75109a35c312607f2071b8a0246b8d8600723ae351703f91ff894052e1c669b523be2bf6c1d644f67449350109)
(br 119
(k 7 12 0x9afdb01e685607ec31218ec385505fa069ea7ec1d7ad9b5a3a565a158368215abf42c0446d28f4a71561ce10580e2b691a3fc182501005dcf440a7ecd9ef26c9ba71d03f99d3b82c071534288d8070cd289aef4e0b98aef0e4689fb235f78c653ed3a041fc9543d0d012b4b)
(k 6 11 0x12872b4aa2a9bec2f635549f21bfc1a3faf55644ac3ba0c250e2348d932ba690ec306e7b4e91125341ebb86a92efb264ad1b9ea443fe82d364c041e8032fcc990eefb014b7525)))))
(br 95
(k 6 9 0x1e039cc04c50b4731d0121084a20867c1c7cd70740401cf31448ce8b43ec88e8090c4812afd940465004df25a1b22e3fde6182ad69590c0474258bb0c4301cf75)
(k 7 12 0x102425504cea096422fd1e82c9d1cc3f965374fd80b39b3fc1fb1d010cc4e314840e90b98664b12e780a8807550061d011108d33c535e0403ba82d653ff8032d8901210069690808d721811f005c6a7ec1707ec74046c6ba584bc535c02dfe5f21e0585567e91ad7ad2d9101210047c7f25600c044d00f24444d648f83a3fc08fb8a0181f235ae0fd96cea7ec161cfac1fb1d01219b)))))
(br 73
(br 148
(br 82
(k 7 11 0xaa2a2adc8879a0be7a5204ac84311096879e05c5412b3b6321641ccf5105ce7b2a89e865cf025643e322c99e1554566e4052a222136e14ed24d8e848fd9ce81f4521d4421f0c773425d96b827bd0c88d23c502366191755033b56e1f09446c435c542a8d89c097a124086581112682a978a048238a207b564874b1721)
(br 94
(br 79
(k 6 10 0x19a4312a43552db317c10c897c1afbe7a183d0077acfb2913a439a32c2bbd215512cd4b544019c9545504859ce8493f42125cd0b)
(k 7 12 0x2f8aacd0b06b8610c0e799e006aff95154439a160189d106d35ea227f5071201abd624d8812b09210bcd91df22421d998a62a1a8f095e210937a34c69ae78033900d540e849637b9a169a2f864a884d54b4160d544254cc3e782d449aa4a584ac319acf51652cc5eef85c8424128d99a06009372d1bb9351f))
(k 7 12 0x12320f80911afed07f84390d4351b1ca88861a8f84e78322101d2a012b299a5084af3401dd92a04e6d2a28aa3100cda15f6e6c4c1801f3ae9ff156f4c403c1aefac0180311bdbb952442a314a99e09bb4ae0f36bc2c890eb2a060385fb890365f21f3c5a5fb4aba9a85d8887c6a04a3e4612c5c25a90b034533c091f891921c110903f12466b9be11090ba549)))
(br 138
(k 7 11 0x35e6c57a273ce4b10b20f9af162c22c97cc75eefd068d79b0873c28a2abe949410a5c48593a0189d4b17618c823d7a50a937bd095029bc521490e425a8eb891396b9e84aa8b2a240c08eb956c4449443937e872cd0ddec09029bc521b7)
(br 94
(k 7 10 0x65124d435f7ec45eaa8181a6f556c55f20f93345eaad88cf2e734b9492fd9af78991ae780bb1cd03d2424c3e42fed4594cf3511819c833d330f1ad7c335f4c349c99e6ad74b0d45ce6ef8c68e0ac7a52591f099d)
(br 82
(k 7 11 0x2ec48655107c81c2503e40e07d0f121973c15590fa88a2185b5641c676c55023af25a103069255d01c46c40ce79622c8c838cf02d65441f2c83a08a2232a83e122e02564191f012323d5d899d)
(br 90
(k 7 11 0x1751e24231e818094507e240898c3e12b21123e124a0942e8a1cc4818163ff85d47899d1909419d707e1c4709a503e1e1c80d14cf23e5d40717e84940311d745f2eba825091f012465f59001f6cfb07cbbe5ca5fbcf8935)
(k 6 10 0xf8cf68326e04534322eec8484b1c9b81a9bed2ccd2503e6a094d7346c4339510d435d906734a71f09cf08a72554a80317d9012b0888611959bb0c376afcfcd0b))))))
(br 68
(br 138
(br 80
(k 7 11 0x65612c8ca420056435c158a02f180908fe40083bae4a35c033a335920446bee286acfce80fd0501219b05fdb194654ab272084af011255f72268b221ed3154a2397d62c814118912c186fb75a55d48ccd2481d0fd9685a24f5839230fda28b11d0fe03f4bfe6606fd7f012165610176d591580511e1af15)
(k 7 11 0x87bc3fb0b282137708ef0eb08ddfe6c2b0014ffcec48dd0ecd80276909c81d9b004ed213967fc185a26c731306084e6bee42bd7c08d7f69ca1d941ba7fc4fdbbebc55cc06632a5635d8473ab20dfa6e3abf8158bf6a4899d70e289b9d21d949d194df25a0c8afb44523012149))
(br 82
(br 116
(k 7 11 0x4e9043a35e743b9603adb108055f26fb4aba857c8fec1bec619ecaba84cdb2fec4474540913a2ff0113412ec889b2034e03deb119d1634e4a468a8edc8108fec041fdbbc241089ff9dd7a1046ce8bfc054f7204d0ca48f6740453d88cc9b9d091d1f)
(br 60
(br 107
(k 7 11 0x9251083a020422f927cb10e9b01059dff30e93a1d0b3be8bdbeb0845f213720847f2872e66d942e45f2c1b105213ec7ff72423e1a504108bfee4b11d19a2e09de8b2131fc82e09de9bfc112cc583209deb0c81013ddb15)
(k 7 11 0x7acb328555f2658549cf33cf7ceb1b7a4df7720864c020ffe22ebb11f2fdd6024443e6ff044b11fe91647488c983fa604ceb119d013ff8e80a4843d130127c852da0643d21b917e53d60097fb62a2210abc7cb4089b424ca0dfe43d61096427c86ff4d1300769f3b77a4f911150b))
(br 95
(k 6 9 0xed3d124c33d3b6c455d42743d6d012596909624b1db72096c474040ed89620fb0b801ed0ac013d07b7e1e94a7f47674240129fdb92d211f)
(br 81
(k 7 10 0x1088858d9848f92c4b0889d58848f8e87a03ed2c22148f9684239484b11511084b1091f5f0279d592e44e4200117f84ce801bf03ec847c1d07cb41f271fd8272109d64210020fb0023f904df812dfc19d1f4fe801f30fac4212715ed)
(k 7 11 0x1d16810939ef681ea683bdb2a4304e5aed17ce58591304e221d769eba816bb494ed213d02ddab3721047f6588bfc595e8661bf674f4740ece9687a35cf44fb05d83aa27da3e15f2048fa0ae4db270a511e113f658e589962193d1d2e55e1a45fe1ddb2d06411e106427214300bfee482024236d889858c3009e82127d804719ea3455bdb113ed15)))))
(k 7 11 0x1d768e5113708407f94de241fafe110c3e05a8aaf1f0d7f13e2dd908495af06f4a00843da57079a05ff3e108af350c2c66858cc2942d14cd8918c319a8cc350e15752500b752ff9da3718c8d1409064df35647f3a8b4834e875a135cd14299350dc412319451f49)))
(br 92
(k 7 10 0x2212c183286089fcb4137424a220f084217f01d0121112d3ff80092e78c50ca46024a220e73c10bea3821236780bfd78079c88437017f2446be69becb10353fa5a2c6450cacaf0759ea2009688db84da0485f443db80c05fe47024272108464a03d72dc39087233a6e0841f613246748c0dc193a1bb71d0189)
(k 7 14 0x67a892230b28ff5e89390af4d0c9225aff36169d427f54843c3706e421d4d0cd00cdc48002dff2fd93fbaa52cd512d11008404b78c04484025b8aa213f230e6b8e3ad012d892b002390f0011b1ca8888a230d4676673edc44ce889392266eec233aadc23cfc349))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed3 : ClosedState 0 238 (0x1000100c002000000000000000000000000, 0x2072410480000000000000000000000000) :=
(br 88
branch753
(br 98
branch835
branch906))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed4 : ClosedState 0 238 (0x40184002010000000000000000000000, 0x10000431018010000000000000000000000000) :=
(br 154
(br 93
(br 134
(k 7 13 0x7f453e5b741fd03fa7f917c82a97f43fa0f903fa97def8417d1c229f115d48e141068b878cb13a2f9412f16cbfa277545ddca913a75cc750134d0fe8783fefabae0c07b7fd5d65a07bb93a61a044e1fd30c557fca3fca52a85501e1f1794f0ae4202e664285d10cd0a520cd368fb0fa1a2d97f60464274bfb022fc9368fb551b)
(k 7 11 0x190dfaa50044d94f184eea7f798500a46e2dfde4068bfa17f5d53ce702aa4282febca782fe8d9ec0bd4b045fd196021a9e0bec5e05f6021a2fe87f5d48512a1aa9011520242fe627093b0a42e583a5517d80beca404aa8fb04da9012aaff455156140bec0417f5553c0bec05eccb17f5ff28ff017d948089d298505fd67eacc1a17559579c3))
(br 81
(k 7 11 0x3fa39c905d570c10b52be7f31210be631917c0bb582ff59fb560bf245f997afe5c0be814fa65f97024237fac1a2085e0417c35547d81687f4779d0310fe83e49d772f8d017315505ccc3342c88ee5fbe428cc47d8cc8519bfec5f210a2e67bed63aa0c7f2d3b8662a467de54e5ef8196d13ce9523105e058611be7a247d8bf7a661fd2f0f5d)
(br 87
(k 7 11 0xaa0680803c62ff455175f002f22a8aa028fb1520242fe620e57fa1ad7fa1c9ac5c3fa00809968a9610f0fe8b82a878f2d69fb09a26790fe8dbf9285517fb0e1e02eaaf29a11f69e59c396674bca680e18172104a26e1ad86642f70fe8be1990be8bf12aff4a9c3870622e02fbe628fb13f0d54a904fd3743a3ec107a5e21fd33015d)
(br 96
(br 141
(k 6 8 0x7f6343301004a90bdbf4a9748036fd0fe878f21d2683fd971541fd0f2ff84caabc996029e1341e1fd134e52e3a72c2fb017b)
(k 7 11 0x1a6f65e4103c1a0bcbf2be2e0baa8278178b5f6b69bcc280d878b8f29e3d801658bfe5e008687f5d44e8661fd2f0368fb1557fa2fb04f6b1b3d8b80d1ecbd1f645a79161fdcb5f0847b10954028fb7f3108fb2ff85c0f4b8d9921f6543fc95faa36bfd01cba89a531647d8dbf97e4578785c57878d88a2d0843dd464ca92e05f25ad636be1fd25))
(br 90
(br 72
(k 6 9 0xd7b0a4e919d50f42d6d1e420978ceaae86a9497e9852099681a1379a3064f2fe1864a61ae84ec347d948c3950be41eca93bc88541135f)
(k 7 13 0x618f2fe2ba6422df895e42f84ddf7e441b3b809a28581a61914f6276606a2cb4045d3fc6b68252e948f6df130ba521777c4cb41fe45f24aeabcb583696830bf83ff37f949e8c8f61e9741f7cc5f99503fc7a8fb290f48fb215f01551f65fec68c8f6be53320a47b5f7f1a7ee2d1b8d337f97cf44516986f77a3277132f))
(k 7 11 0x2752bcafeb17ae8c34d00bc85715e1c051f60bc9c46a3ec5d1280b6cc812de90f0a621d2177c34db51f637ea9413f3cc44b2654acf0c044c12c08cd320c61fd5dc3005ee51c19866ff47d92a1ce5425098322feb06770a45dcf1fc64bdb44a8251311f79eaff10be2d93fe978faf2be11f73a0f2bb861fd0abf70fe826fa28f3c5f1387a910e262ee7ef8a721d1f73a2a5359e1fd01610f))))))
(br 184
(br 96
(k 7 11 0x13c9216abe8fb428945feaa70cbce4494281d01c37b1a68fb12992851c8070f647b0bc1fd3da3fc17278cf2f3acb4911ecbde78e8c2aaff445c0908235ee44bc910f47d8364abe17ec8d27cbf839813ac6c42a6e8c177d7b7531)
(br 108
(k 7 12 0xffeee69f5d490427cad9986350bd12a93179678082b36bb9d60b81e7ff774f618df2d5a8175f05f0c3ff8bf4ddcd42f1865fe906dd45c398105aab2fabec5fa98d3147d83ba09a8e42f988135f77df2500436df0afdf2d31274a9df2f3844fc3795d)
(br 90
(k 7 14 0x520944fac18aff4895989c8862f2188e1099880c94d48079fe4ffe3e9783fa27028fb152521ca043fa04ddc1381e3255f11f63c97ec4f97f00f44922319484cbd1f70209856458734e26430ba617fa47d85f641fe51403f51f65fe979c802299ba020fd00322790f7bc305c8d42a080fddcec9526b1fef74dd6c853851570c5c771043c067429b68020a69e144c01e1df5d)
(br 87
(k 7 11 0x17fa2f89bb8de0982ff6353e84c45fe86a26ee5a189ec25410d4352d77790b45f6f114e991770026ff3f88abef21e0c6343baf894b3011306a2e00bfb4c8469856d9bbabd7e457fa0055e62009abcca825e36983fd03fd254f25ff01a3c30559b2a404c457fa95687ebd95d83)
(br 93
(k 7 10 0x5a00fda12d310265a757704c1317c9d4db16ae9785d131770de4770ea325e4e83da9c3d11e4ef2e1e27b0cf2004ab86bfd0c33d192aa3ec187362ff8cf59860c82cc4f21fb1badbf70797aec1885170c5e4555fe87d30e6ca461cd9f4649b5547d8357d234eafe732195)
(k 7 11 0x1303e76040bc29bb0352276340625e1aa9170fc3077a9551d4ba1522f92f0da5e1e17e6557e04264bd6caa2551a5e1a87e4e1aff46fc28d43ac09890a6fa5c750eb7cbe04df62174c17ef82f7531810f2105a6235b0c6a7577142318d28463be5e1e846f4c0be897c3ab0c5560cc3075b577278fa630231ecca8352f0099ffe0586beee05f033bb2087041a621e8fb))))))
(br 160
(br 134
(k 7 12 0x6cc183a0f92f1dcc33593a02f3c230db23eaa6846a8819d6afbd0ed80ff7520f9a12d2f02707c969aa41204f101614f7910201e330cbfaeea610842aa0bdb7ee004bddc016d8e8772fd99d03ad91fc8ee69aa4bc5f608a4e0f92ffc69aadf6b49)
(k 7 13 0xc337801c3d91ac0fd03e40851f65e17f5dd4c8d33c04ecc30ff7ee0d51f65a618d6d41d978bfaee6f0d401c3d967fba825553d84ad60854cd41ac5335da93d1f702009ac9417fc0409fb7a02f78646866020829e5aa66b3ff0931ff06a820070c9cbfe0be1720a3ee046b250bfe7bc3061a3ed5f2a60135b567fbc8013935892305d5dc017bc31bc453abb8768d2ec7602970844101537935b9))
(br 166
(br 134
(k 7 11 0x2b7086d29099d96800b6c850f179d03fa2f4cf7c743503e76d4bc010bd4c5f708c2a61eee0eff3d4cb1837e80898108ab0a2e26a6021d10fe91a6a6609f1a1fd0ff6d69d01e1790263201409be008cc3fb1a0551713df850262e18c5c04a9819d49)
(k 7 12 0x4e85a4e0be735581428924bbe14cbeee2ecb53cd4df1a90a354f04bbe1a83512bbeff188fb4f5f398f6275dcd40dfa6b029e0957fa0e90225dfe31026a9ebe733fcc8877250beee07f53cd6e4252153c12aaaf9fc5f42bd8019d429de174f08fb0f11f71abe2349f223ec0fe1617f3579))
(br 172
(br 134
(k 7 11 0x33d948ef9ae0caf6c9dc3c19de866b64d8bfd449fe351f60ab061df7e9f3662a9be5fb0d0d40c5351feab522fc2188d947d9b22fbe364cc2e814d04ccf176c84f61790f3b1662ddf07717f8b77dacf51ff4ee1e92064ccfe2fe8fe2fecd841a7c3fc5b0fd8ee13d85e4bfb0212464f20a5e40f10a522af0bca685fd19a903f6064acb492790d1753)
(br 139
(k 6 12 0x39913fc897bb7537c277906376ea1fd03d320bf0813bcb0872df77130551feb24e1174d0f2921e0e44d76d74625eedd78cb909de4796112f76eafe73)
(k 7 11 0x2040c58ea4d42274cd4299a82f02aabfd12e565500687bab8417bb331d54cd49b0bfa7581312107d6c9ec5c01bc61e6b5f155fe6cc4532eca63bd52be3cbf9d43e34d43cba8f35e29f581e67cc48ea1add59fe2f9cc5fe2f028fb)))
(br 134
(k 6 9 0x1384e7fb0040140a78159becb43594cff6db2f270fe9b60fec3c0f001eb2d3b8fed3cd4d903cc55e07bb9b66c99fee57f8782e408e81f1a5609b520d17532f9d)
(br 64
(k 6 12 0x25a9e04f019b11f62517c309614e407f65a5e4e29ec83f44f047d8b896044fc3390078ff67fc8bc0894bc9c3fa2a4bc4247d89707f43d4c46a3ecd905d3c04ec7a8bc3c7fc9d69ed92dbb35)
(k 7 11 0x731fce6c203e6bc1fda67fbf7399decc0041fbb2188ac77be5a11f68112d48770fd97fa2e2ff42ff45c1cbb8c6a78d7c12ecb986ba6137b64f9d04a0fd39047de193da73a6a0097ce626c5f69ed3df3fcc886adf37ddf2af0c49e0f90d5b2df0d5b21deff59699e1a9089d31234d51f62591b9))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed5 : ClosedState 0 238 (0x10000000140184000000400000000000000000000, 0x10000431018010010000000000000000000000) :=
(br 139
(k 7 10 0x478338f81cf01f667a485ff5ab38d25183ec4fb4f8c7c387f1711e5ac5e799b788b1980fdb537b381bd9e784d246728c690bf38ce27e27385fd3799ba868b799ccc7e48fe2eca8cf2f176244c8ba7a5366921321fd750750fec585d7c47d9c316fe761ff)
(k 7 12 0x1243fe8fb38c631705a9481fb1ec647d8fae3534f8fd8cf2fe94c92318052267f9e4ca0fd0f29e033b03f627bbf41da9a1c3437dac48130335d8cbfb1e1d4f36a6531cf9985fe87fc5a98c4797f40cce3f6438923ea1cbfc61ff47d817e72c825ff1e417f43faeb6a630b5cb71a999d7fb3e126746347a745c0bda43f62997fc53224af98fa19f5d81))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed6 : ClosedState 0 238 (0x10000000040184000000400000100000000000000, 0x10000531018010010000000000000000000000) :=
(br 93
(br 134
(br 58
(k 7 11 0x5eecbae1a3f7b4293a8b80117187da0d233033e4d852cb27587da5f917bff9bfc4ea3ec658b8433f860063f64ea3ec2910e1bff407fdd59e1b25f94930c3fe53ee9fb1863507f9db9e1591fb4097f5d44dab84df683fea94f85fc4bf2529a205873e16f685254b0cbfa1ff55)
(k 7 11 0x37c062d24b642137e5b627ddfe4fd148020fd30c0fd02f860bc09581ff4f9489f810a70cbfa9fda106ff293cb54009f7650c43490218bc8b2d3c1be72c0db32fd9d0eb1fd042bfd493677c493f8bfaaf907022e9f161892748b8ffce17f204aff0a5c24de91d4225a5fd67))
(br 141
(br 119
(k 6 10 0x3add2379685a4e8e65f6c227ce465cfced1800e3fa178bd103f60ab46d67c17e90719fe26a3fb960305c0e394fc7d08994594a44078f49)
(k 7 11 0x5514b8c071cc785a6a9423907d83f71e0216dc601d50e4ce1cc7f40becbf2521dbd22feadf1805d41ccf839e3178f150a4550ff8525b02f1e29e970f6996036f4731f0e8fb13eaa1ffb66ced1da2aaf9155db967a76f08071347fe2fb1ed3efe3b5253e1b0ebfd))
(br 140
(k 6 10 0x33847d8cf1617999fed3faa5a8006d4bf567fef213f033a7513b2a437f33e589f7f27cea7f6f8393ed7719c80247db3c780e390e5d4db1ceb9cefe03f667b205ce43cbfea9962d67b515)
(k 7 10 0x9dd7338a9397847d72ceeb91fd092722efe0e3edb5e90e5259c544f13a67ed155538d0202f93fd9c88b4e9c67fb392ff8fe3f9cda8acf88fb01823ed5f3ae6623ec17f75cfe07b23fe4f23f81817398f013648fb05fd5b6cf682e47d85be9ed0fd90e0ba7d3f611f6b65f97f1d2ce3b59e651a2d5b6b65a9c85bb2ebc62b1fb))))
(br 98
(k 6 8 0x3cb3f84210fe02ea798fe82532f65d41733fa45fe968ab387b0882b1a344cc7fe7018fd8728d1131fd01c30cf6705fc47f99df258f)
(br 103
(k 6 10 0x6704bdb1e088c32b3f9be11c98f8706637e7f9d9c4f9982217c9a6bbf028fd95e78f210a187917485be5e10a6c7f43fe07fcedc3e1)
(k 7 12 0x2f2187fc21872749d0fff0a3c1ec382a1ff3b5e423ef863e3fa05524632fc5835910bfded209b65ff05e676a2a38cdfee98f18617ce982ffcf8a91a30e853fe23ec01f146b4c79cc3b382b235da017f0bc990105f33da93921fcac254918692089588fb4f82b2f3367150edc330d3fe0e3b70d9e3e1e3f604433c080406248ae78011e9c8fe0e3fb3d9e3e1c23d2634cfdf33d0e4901c9e7))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem closed7 : ClosedState 0 238 (0x10000000040184000000500000000000000000000, 0x10000531018010010000000100000000000000) :=
(br 93
(br 85
(k 6 8 0x175b21543feed0e51fb8fe8a84daff4e447d842ae3c842eab61097e4ff60f5d4f201dd4f2b7aa3680faa432dc3)
(br 58
(k 6 9 0x793b71d180f4bf26ff10949e70c0833a521ff5d05ada688c35b36fb9b6a13ffa19864f90cdc0ae1a7cdfe61811d116ebb69beccf9575)
(k 7 10 0x3c93aba219b4435b0ecb4dfe1098610b697e4795b0ecb68c2e968ba2e97fa113aad83ba32d1747c85d678725d151702b862eb3c2a2e2ea097e44fba952415d2a42b86b63ff1145a0aa18159f0542f1fba30cccb8106fb10f8ce455d421ce82e0eba16a2a4fd05242e1a907614c7e6a43a9c8ae58330301c545f7867ff)))
(k 6 8 0xe743cf09a4e48699497aac54ba9e41fc95044c3f92e79d87fc046ad929247ec1d92bfcb88fbe11155609404ec3ff1fd))

set_option maxHeartbeats 2000000 in
private theorem freeCell : ∀ c : ℕ → Bool,
    (∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true) →
    (∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) →
    c 110 = true → c 112 = false → c 125 = false → c 126 = !(c 111) →
    (∃ F ∈ ([
      [(111,true),(120,true),(121,false),(124,false),(106,true),(133,false),(131,true)],
      [(111,true),(120,true),(121,false),(124,false),(106,false),(118,false),(103,true),(133,true)],
      [(111,true),(120,true),(121,false),(124,false),(106,false),(118,false),(103,false),(133,true),(94,false)],
      [(111,true),(120,true),(121,false),(124,false),(106,false),(118,false),(103,false),(133,false),(97,true),(136,true)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,false),(148,false),(88,true),(97,true)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,false),(148,false),(88,false),(82,true),(160,true),(128,true)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,false),(148,false),(88,false),(82,true),(160,true),(128,false),(56,true)],
      [(111,false),(120,false),(116,true),(130,false),(124,false),(115,true),(100,false),(148,false),(88,false),(82,true),(160,true),(128,false),(56,false),(80,true)]] : List (List (ℕ × Bool))), ∀ q ∈ F, c q.1 = q.2) → False := by
  intro c hr hb b0 b2 b3 b4 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine use ([(110, true), (112, false), (125, false), (126, false)] ++ [(111, true), (120, true), (121, false), (124, false), (106, true), (133, false), (131, true)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (112, false), (125, false), (126, false)] ++ [(111, true), (120, true), (121, false), (124, false), (106, false), (118, false), (103, true), (133, true)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (112, false), (125, false), (126, false)] ++ [(111, true), (120, true), (121, false), (124, false), (106, false), (118, false), (103, false), (133, true), (94, false)]) closed2 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (112, false), (125, false), (126, false)] ++ [(111, true), (120, true), (121, false), (124, false), (106, false), (118, false), (103, false), (133, false), (97, true), (136, true)]) closed3 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = true := hq (111, true) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, true), (97, true)]) closed4 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, false), (82, true), (160, true), (128, true)]) closed5 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, false), (82, true), (160, true), (128, false), (56, true)]) closed6 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b2, b3, b4]
    · exact hq q hm
  · refine use ([(110, true), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, true), (130, false), (124, false), (115, true), (100, false), (148, false), (88, false), (82, true), (160, true), (128, false), (56, false), (80, true)]) closed7 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · have e : c 111 = false := hq (111, false) (by decide)
      rw [e] at b4
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl
      exacts [b0, b2, b3, b4]
    · exact hq q hm

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H4 := by
  intro c hr hb b0 b1 b2 b3 b4 hc
  exact freeCell c hr hb b0 b2 b3 b4 hc

end OMA.Board238

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1.H4 := OMA.Board238.result
