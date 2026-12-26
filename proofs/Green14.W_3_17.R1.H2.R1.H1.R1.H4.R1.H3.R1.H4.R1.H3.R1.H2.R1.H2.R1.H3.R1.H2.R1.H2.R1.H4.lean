import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @wholien. New branching certificates using @bigdegenenergy's
-- 279-cell checker, based on Michael Siebert's bit-parallel propagation.
namespace Mirror279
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


private theorem pk (g h code : Nat) {e : Nat} {s : Nat × Nat}
    (hok : rejectFast e g h code s = true := by decide +kernel) :
    ClosedState e 279 s := rejectFast_sound hok

set_option maxHeartbeats 0 in
private theorem part1 : ClosedState 135 279 (0x40004500000000000000000000000000000000, 0x10101010101010000001101000101011000010101010101000000000000000000000) :=
  br 196 (br 76 (br 112 (br 168 (br 114 (pk 6 12 0x9198e39a428bb048cef21e658da1233bc1de9398653c6d8659ce47cad1611ce47c6f8d72241de0223ad2724647c1d69392323e298635272465599624e43c919ae0ff4cc49ceb2466394a0fe18ea78a7ac237d85) (br 99 (pk 7 12 0x4cca10d58fa2ec51a4647c1d652a4e0fa2ec2952723e21e999962464cd571652d68d853d3313742c9391316b2ae14246d4f48c3bc2944cd6b42c5bc42d6b0b755d234c4850ff0989be8591f0192be55c37c8fad69985b8878b75ac2dd5748c9d) (pk 8 15 0x598770612fc568989773ec2ca7da6e0bbad630d270691962acff50c2ec5f8c316b28c4c5771570988fe5f8a329428caba868586290b077ace1f6bb97d1fe9895f10b5ac2ec10a5fa163bc5594a2cd33099aae14a2142953337d1b133236282236a9809c55aa66d9be2bc2ed2343c3bc59c5cc77a6653d250bb0a33fd431932869b85d9ce36615f3fd371b34ccdf23629e55ca18999be39c26cbba6e11615f7c448dcd6346157749cad1871372666f89993724e9291b07fb2646c6f98a2ae17e6f9431365d8578918ff13b49d8732ca50a79de2a69b8b5a4e24649d572361de1b69b92324e24eab9432ec48c2fc4fa4e13b294ff0b5a4e739962c21425ad270014dc73986368538ff1774dc39c2ac7385ba6e24629eb5a4e1deaea862a642c998a9a6e6f9860ef37c55d370a516b4c43bcbb3265754304348c3bc91ac262814ac3a864cc1de00a4602e0ee7fa626146ccb5923584cb274eb))) (br 48 (pk 8 15 0x87887a821b650c55d4129c37c9b09b4f45d4ae93a30a4ac57d4302da5e25c4bcab54c3c2a9837d2f25646d85504ba9650715744bcbe8c2aa648cb295d4f4cb0999d62ae7f92323e0a19d624e98aca25ea083bce516549c91a7a6595a1de4fca7957055bc20d754d3f15f13f54d2f12f53cdf0a9a5e8d86c55327e878928858d8a6629e979be29e8d8d8a1ea08be8c9a369e80929f8a9a5e7d8db14142c9990f095aee31a2566daca7595a5f8988a79413ac5d4ae93a618ab87f95f0a19feab850c9753c50d3f5b42aebb877b0aae89f95714339c36cef59435d1b003a5e2d68595f17350c61497aa630a25e52a9e30a4fc98aea0197843ac28d2f226c2a8217629ec293f13f4c56537c294294df43cc5) (br 204 (pk 8 14 0x1331255713b2d642c8d8c70a137c5ac32d930c75bc294df1b450c13f004df10b31dd107318e27e6fb6a16b32c35ca19be1be6390aafada1be16d1b4186369d6a189b89bb0e1be50d3f55c1beabb0ab286b9671de1fe9585fd6b42c2cc24a9197e314eb21e13a0112aceb0b59462aec9a166f8368c52ae46d3b01127e1f664ce71fe04e2d661a4e0897c461d5f1dd59449cbb8c34bcdf0df46c48d0f50d6116b1136142144ac18e42a461231b5334942ce558b3a164ccdf4fc2da65859d271854dc0449b90a9285ddcd5848da760ff4ac6289b2360ab734ce9be38a002e6ac2a1aba12b30ab6961095942ae861895aae002127635cd1ad31aea9c5584284de96d16b734b0aba0ab3ad6550ce50ff1734bc8989792b236af8d29ad21e60c1d658b1a13f044c6bfa3060b15bc87a7e2de25ec1913615ed00449d754635dd805610a1b621bd2159d075a5646d8557541) (br 216 (pk 8 17 0x6d85292f42c8987f8a1898aa69380ca6644c064a9a5e658899ae2262665698609fa1649cdf236043124c30a1832032a08a1aca5740faaea4e659d613642aa9825a822369e812c6daca2ca9e95a5d861853d6d0b3b0aa094a6382a6248c3aae6580c82aca10194bd5301925eab850a8613306497a9e1f635c6d96e6f8508a99be8780c92f12f53c4fc97aae638988878db50c3ac6f8c753c32c744df54d750a994332c32c5b8db37c878958958db53cc759400cb6649ceb32ca183f824a166faba428638df063a9e97853d235d40642664aceb32c0654300ca6e18aa18628ef4cc50d0b37d5d2741424bc8d8df15d2ccc71230eb2dc4bcb332c574c313d282286504c32b4e5) (pk 7 13 0xcb2c46f86fa1e18e1d6226639863e86d8df0a105329e928b6b3a50404e5094132ceb089a9e1d642d3f0b10b7adaa7a461d6a098e428284c715332c1ccc30a794235c3ac59996ae82cca112f4fd6528272825ceb11f37c18645941394ad18a18532c022a79be29e6384aceb5049d))))) (br 114 (br 168 (pk 7 13 0x2861d66587794f2b46f885ac21ae48c37d2729e1535dc1ae93a7a15748d4f73463c6354323e53d6114f0df4cc91b0a528ae9230bb1ce5680b90b24602e7f89b2948f82ecf709b3fcdb05510f48c48ceb1630ef3ac9191f294cb1ad1b61fe43ca53041445a88914f266c28a18a9a6643c8598229e2e67f87fa861ae8591f294df1650b32ba2a83fd4321647ca5585a9) (br 96 (br 82 (pk 8 13 0x2ae226a995f0df2a657da915309b42c958be98d34aa1857d272269e804c2911b4bd4f00710b05422636c758a316e0a8b22fa29ec68ba4a853d8527a78458c64d4f0ff7158d097a8653da50d43c429c044ef0723687f89790b3c2c697d1740663f8d2a8618e35d0b0ff05bb3ef09ed38a2e86ad4ac214f6c4de8a78a202185436ca78523686f8979536f4f0826cd0b7a7846d16432c5fc8587729c0e61dca709f91e12730c7735c18ca1996308658c721e157714ef0572dca184ed8d42c590b193f0a34ec8d90b35c690d56d) (pk 8 15 0x3220eb0eb53db53bad08ae85d913144228115fd2265740cded0d5d11131d62ec074878c2011634b586d8c21abc216e32c4fd0b099b4216e3bc65bc22aee8b0a2ba4fc4fcc721e2c225ea7887aa6356aeba229e1be9f863b0af08a1899aa6ee844c43d53276f0b8a28644c8788998edec2a29e44c785dd0c723f0a854d9129e18e43c31d2f745ed654650228c25a87154f2861be9f89993f29eb789f98e1de11acaaae09b30c48c97a9e06370d431332ae9d8daad6de835c4d8db2d642c95b6a06a428e28cac683ec85a7e4ec3c431d2f2365ad4f7b43bcb394f25650c1fe9990b37c37c6ba26286286caad6ae82245d042b1a6d56d0df1420d5a95945940555d0652465adbd4f469)) (br 52 (pk 5 7 0x458249412b406ab694a1be31aa186f9855042364496278844c53d3f5942c56d0eb50442c5052f3c4c7) (br 82 (pk 7 14 0x858df23623637c4d97625e42c13699aa66589989b11b1bea798621646c27e449762662a68d85382aca72254323e28646c9b30c26ca994332db10b71530d746c5dc49d8d50cc30df31cf118537a1738554366437ab98308f157c06478aa60fb4bd4f25637a09b30c54ccb0cb28458c356c4176a19e2b6a8211b25ee887d8eb4fc1ae9d84d9b64ac4ed0b0d744c0a2d48cebc26356d3c4ccac2282266af96114f00130ae89a96c53d) (pk 8 14 0x1120a637ca10b53c2de9d10b71be32ea191f1e2ce85a9436441428d832ca150da915d4f41be2be53d2f6146c478b52a0814c8d09396e36c75b5244d650d71be32cbeac215e3fc37c9785b8f153ca098e1ee4bc2cd530879363ac89a866585852f13625e6385b92335c2cc9994325e6585088937c0d44d81a9ae32c53cc711b19635d5d0d737db103f0af1b137c8d9ae0e2658c22de3fc44c65aae13632cdea86cc96a33a4bc898589ae057284cb0898eb32c42c9191b1965a8c21131b4638b13c444cae8ab99636c3a265a86cc832b68298df2364bc2cc5aceb2266580ac6f91b07f32c4978436c36a65aca176654745cd574638009bd4f44f54166424e574cb18e7880ae63832c63b52d899959431c9f86d9e2745612b47d))))) (br 96 (br 152 (br 111 (br 178 (pk 6 9 0x2fa2dc55d6b16b0db54c26d3f3ec1bc7d8c749c5aca993f0b718d59c5aca750d0b059c19d3f42c93b1e14327e8596e3264dc50d0b1f50ab735275ac8509316e5f45f5531575ac09b3ad4342cc5) (pk 8 19 0x49c75463c6d9018d797e194c8985294c3a161de3ad270db19661cff59c11e77836d574dc1ed0b24eb18ab83ccff1d69b868ceb49c1d693a16b996f09b15329453cff065ace31e5dcbf9e61ad5dcbf9fe998b9a4e0b198e5298f0619931d567d67193356b98e2afe99a16af829d9f3565bc6bd0b063b5e6446bce2ae61e66d55f2ae286166b99fe998214c71d606198e858fb1d62d5c509516adea4eb589b96f1731ab36ecb97f19334a9babe15f4cd6b0eb1f15ac3ad5f49c0e4b796b2be49d3d5f43bc6341b4ef0bf3ac61ace08b23c1f6bb81394e3fc6bb269f864c8f075b26cba4e1bb24e5bd5350c1f165d932ce1533ed3f28608f54d2755c6dc3ac798778c9ace85a7e49d5f5b44cc3fc4dcfb0c349d4f02dcfb24ea796750c04e9e63bc758618ef6ad3353c1ad4ccf319709d654b78d48c36acff50c5ac5acf301f3ad3f24eaf813663cb58a757d4342d75)) (pk 7 14 0x1430bb55c5ac5ad5728659d511573bc6386ad531532be17e3464dad6a8a4e09a54c31ca51534fc64d6b16b16b4ecfb1fe1d61feb58788b5875b2e32e7daa2ab82099319355c528758c7b26b5a9e16b3ad5327a1d65da460cb3ac16e75ad62d6af8b5aa6938a889b9e65d50b35c29e2be99a6e0a8936999de26e858619371631975b4baaae06126ecb9ad53c1ae79864d513fd6b3ac3ac5ad2b09d3ec7f90b16b2163ed3731cdb)) (br 52 (br 182 (pk 7 14 0x12f13f15d31caba462ae9d891a4e2ae1de639f642c8d90f14f266276ab865d5735c8d8b2862a465ac898a7a6a6390f36c2ae7d88f986024d5f36c3c4ab4cc55c24c26c5594a999e612f4ccfb05736a89889ad6a78e1897b7a43c49c8508f314b59130bbba26544bcb5b7a52a8624e43c42d5712753ca1a6a1f62ea85858cfb0a526aa7a661532ea7d90b55c3fd8d4fcdf) (br 202 (pk 6 9 0x9e55cb58ab9be1ae4dcdb23e1d61e231c879b65e836d6510f6a47b5915d43cc75850d0b36c24e7593d286b59230ef1be32ea186ba261ae9196b2355d) (br 222 (pk 7 11 0x1a96b1be13337dd50b386da86b5848d6b53db508fad636c6fb9a26e4ed8512307d9b6e689db0a08f6d4614b9b9a6fba22ce4dc6390f12335c11a99819533294df6a45ac938939be9e8378599fe35c6d8758db4ec35d232010d759ca193d5ac3fc6b86d8ff37c35d270ff24eb58b5a464684dcf300a9feb587f98e24642cd721529e50c35d6b14342cdf3155d) (pk 8 15 0xbe9a519321e21e6fb1a0eb3ec798ce8c9b56634df4fc6741367fb1a1be69448d8d36d43091a9e286c680a9770df50cb094f091c2ad2b9a34a46c9989b91b49c4dd53615510c70859be6b91312f19f10b55cdf49d3d18d12709d9ab6352321ea783cd8718d3ac64c3fc49b4a25eb79f69f824d3f0fb09f3ac7990f53d652ea24e32e295232163fc8783ad3714f48cf3236a88919271e646d3d0eb04f53f48cf312342c584ff236ae84ec999de26e6b85754315d15d50c999de1fea782954f35c574b2847a869b9d613308f18a91a9e3fc9b98e0c68d90f36c58cb79a52fa25ec68674eb34a5f4878144ff356c6a862de3ea42d8d4fc3cc3fc65d4f2ce9985d5534fc3fc3ad5350c286d5a4e2a68591357431ab0a7a31a08d65d3721616359d3314349c87913075bde1e65dc3bc469d62e64dcbf8873fd3316342c42d2709994a89abea883acdb10f234628499274fd6537da9)))) (br 82 (br 182 (br 111 (br 161 (pk 6 9 0x70ca996115365464c5dcb3aa625e2bd9574454c14f634650ba1053515311f7441365fd53775956c429e136e88b21962082c80a4a153c1649b1b443ca9826d5314f80535195bd) (pk 8 18 0x8789390b21e1b5b1019cbf14e23c3bace14e32c4dabe14e7f84d986998c995f0770ae5f9851fe10b17437e4cc41185805bd042a016f41042fc657f5b14d557046d5f25ed482859312f61dd116b0b54bc9ab421633426acc18c70c74ccb790f12f55c4d0092ae2c843957105e10899d643c614d09934ccab8508ef12f55c4d07b5334d40aec9aa6266978ba24e47c9989789a5fcd09c52142d6e28dad888792f1d63ec4d5a10cabc2d88a98a9863da13ed2f21e655d110f7158d1d13c20720570e4a118443cb39271de11643c9b1043cc02c558c30ae998758f35ac4cd2f0eb043a6a9990f54c650d09f516f804391131b6148dadea9e0521e6af8c9aa653cbf8045dd0217458d3c21d1634f08999423082c8c70ee32622c9b1044bca98c18bb3cc99863a162687f8f31f617f1dea9817d5353cafa6618e59c93a163283ad3308313649d0b1741367f92f24e1de59d0b1b53f)) (pk 7 13 0xab8c9a860ee2ec439de31c4ecc3a4e1533ac23e805bd093aa647db13429a8798a99f69f822cf30b3a4675a9e2ae31a3ec0656b54c3c479859c573ad4f63c71c46cf12de2de46c8f2be53c871bd09b6c49a846d3b54d0b35c1ec25675aa61d646c61a762d646c35c3c4c723643c2466390f5bc7b0f12d646cc353c3c453d331762a6b78ff50cdb)) (br 176 (pk 8 12 0x27e136a7a4615749cfb2160c27982b95f2a608548c48d270c98aea9a9e18649ccb3ac3ec226d0afa694c68d099d0fb0fb53cb1b1a2bed2a8654450caf893a1633a635534fc27e55c7d94349c89a7a6f88983d9fe4f446c878df98321e23e61a4631aa9a9e6d8798429f62a28591b21e0f643cdb0859de0ca4bc7991b35cf10214cb50c0f67da7e1ae3c406a42b5a38abe820b4aa79d61fe44c13aa78eb2263fc1367f89a428a195127a5f44fca7b1a43c6516f10f6343fcbe8d5b4aa193f1134f46d37da9) (pk 8 12 0xbb0a99be5ec8505acdf7b4650bb24e36848d4f17b5ac26ebd9d60da216b59b62861d642d3537e010bb09aa4e47d6b1351e29987f90b16b2163288537c0d5ed64424e9d82e6a99be29e5ccf37b429e6b8b190b37e016142e6fa8dba9e2862e60c2d1abed28185ed0df46c3ac8da4e0758ba6f830d370df3fd3354d8574442c8d848c8506d54cf30bb0ef17e26c6d0ba32ceb0eb29e29e9191b35c0ee61432d7f4cc8583ba261de3fc87875a662c63ac4ccff3aac684cc2ea6ec2aa66fb520b746c31cdb1233bc1b61514dcf32d62d6978a99a93ed4f15144cdf12f15106357cdf49d3d))) (br 182 (br 32 (pk 8 17 0x2a650cab8bb15d16b61c21cc6aae2ae9a8b5a867f8c71612ae4d43fd4349c2ae4d87796715f0872cea99574cc64caba6a0bb63c9a96b50c27d4f3ac29e9a9272bc1564d89a953286599fe44c59c7f82e8479fe2ceb5a8607f54d351351fe5ad4f0ff17724e2ca57cb5b0e59ceb4fc27c9792703914332cff55c30d0f2342ce54d0b16b50c2d655a4e0fb64c62cb31772ae59ccb3fc2ceb589992754cc30ab1933fc64d6b53c8983cd330cb3fc5cca9a4e24e30d0b4d4b50451762cc31c134cb04927c598bb3fc8998a6f859d3b1de13b3bd570bb15d3fd4316b53c8d8479572d619353c075570c31f6b3a6610a858a1a266f90f07f09f1d644cc531cdb) (br 98 (pk 7 12 0xd48791311b21e6b87d864d431f64d8cb1760ee2686d8fb1962d6a18ca25e27e7d8bb19643c859ae2a6899be0771ec8581aaa65fc09cf695f2a66f854c7b64c9a86d8cb14327e3d8832ec2ae5d83b8ef32c6b86d8d88ee194df184eb) (pk 8 17 0x918a19fe31c3fd272261feb587f9274d40c2858fb0b99d6938af8939f67f88595f24e01157cff0cebc26c4de8d8b6ab5a860ba4fcb589fa4e09b29c59859a667faa6142193195532c22a60ca7f8b39433ade14d43cc1427f9f609b57c9389a853aa69f9d602213631cfb1d6b5a9e28654d1337c4fc8d88d8fe157574b5806a6a0f31953f12727e276b5a9e44ceb0069f62d6798aba6a53cc721e6b8f083bc9190b2562cc6b9d6a989590f1fe2567589190f26ca98d753c53ca99574ec3ad43050ceb3fc638d721eb58a195344c44c6b8508d755ca19766d850cff0354d40ca5083fc6521e4d8b30b32ecdb09fb2654c276b5abe21e2d6afa9e6b97a0c73bc16222864c451271848586a0d624e1a996758898570571ac3cca190b2264487590b2262487d8939d632c8596b22610a448c22160fb53caf0fb35c02e4d8d716632cff06b44c4d37cb5))) (pk 6 9 0x26e46c778898a78cb0b3abea19fe18649c50cff226b59be09b2867f90b0d746c639b61de21e6d87990b1275ac43cdb37d6504ea4629e7984dda91532869a864c59d914d4b537d75))))) (br 120 (br 88 (pk 6 12 0x1bc27cafa4e758c709a8f30c74952324e46c5bc48d2529e236a084953f29eaeb7a1ee4dc9791b7442dab593513aca9ae3e83cc7591b35c69) (pk 8 14 0xa30573cc9785b49ba160fe29e58caba561613ac53d333bc4cd3709d8a9ada528b33dd431330a9a664ec4b8b33dc6ccc397502a9d6b2a6e798bb8c2aca8d810c4da162c655d2b1331330c7594baa6e79a626d850ceb0eb49c8982cce71951572a250d273ac550971d644c3ac6f55149c7d0af8b5aae958999de2a62a6b58a994316e738ef21693a624bccb0c3ad62162d6639ce2764cc9190b2d66d82ed0b26618e61d5f18d5acdf05b8c337c31c5d9b60cb4ec639ee26e2de57cdf27e858758af04db5e61831845ad6658b989fa1663a4e24e91aca1d737c37d2713755c1be938afa5648d4f06f87a9faea0ceabe9992b29e55d410f724e4fc57d5715f1b6a79232820a19d60a2ab9de2d62ecf714f26e638b5a4e16b4cc30d2737d510a89262166d97d5847d10b04ecef2ec1dcc736c4ac9793150437d61061ac64eca7855b0a1ee989412c226649c2ac1747f266618999762a2a096137c61294ad)) (br 94 (br 109 (pk 8 14 0x10f1673acde8b28a7824acad49bd1a11d6b68a094f2a650ca56c46f44ec1ce0080c9fe46c7da86b6b320d75dc4ccb32361768789991331d5115f2ae53c32a2aaea58450c10450d0b6a43cc9998e43d5127465429e1fea1937544a09612942ec4ac5d92eb68a99432c2099a9e798b5a8619354d2513306950ca7a82de8c2b2a1e64ac61c6ba9e193294b587b976a1ada7586ba362da878c21573fc778d721627457ca0b322864cc50d0b13717355c56976a882ed5131d31) (br 117 (pk 8 14 0x695612ca0a2a09bd09d6540fedb8c72ae4fc93855cb51274d4a0893a7e6bada2d65846156507f1333bc0f55707f50ca08a1a4e0cb55caf9352824fcd75b46109a9961e624e9a9ae15732d430628c226631aa193f236d987991b35d5329e32655c3dc9f94f5b54100c8aa6541765a94f24eb685d9274c575073832143064cb0d716b32c27665b2a0d732d6d185656c44c40a66589390b2266bada24e1274fca1adaaf84c55f5040615b55706150d65113585991a524e26e5f4c293354c3e89d853ca52366b86b99632612e54c5d92735cb56f43fc3cd370ff50c4dcbb05549c1e6c688db0a0cb17628455294b56a43263bc3fd43266658ab85ccf34dc5ad0b35c638b997d0935942fcbfad657c2a6928abad66b832c9d31d274c551) (pk 7 15 0xccada1e654d2f29416aa196613b2955104b8b6274c50af12e2d41f6a997608914a5a986126928ab95f1b1326a985aaa249c49c54d2f25ccb03925e16a2744284e8854bca50bf0a510a5bcb54fc4d432e9d8fe4b9370a50974dd513cc57c9b832c4954c49d512ccd70fb019097a4ea7b620855b5990b190a2aecca6226e042a62b5a4ea8817725c5ad313cd3724e2824f44f4529e69783325ad6f3cd3f35cc70cb1ae8785b852aa231d1b))) (br 90 (pk 8 15 0x1570c70aba7653ceb1b330c979ce0aa4ec154eb15d48c4ed0b2366b87589f8c34bc1547590b35c899be16b3cc6746b9d646c42c898eb0d70071ae7fa7e6f8c22563fc61c61cff37c37caf8d58bb48cd71570154193acd701939c8da762ae1bedea6a0b30193ace701137d4366461c4fc858a99430b330d2f12f44cdf0551e60194fcb18f34bc53c638bb48c8591b35c72ca987fa8225637d4f00cb42a182494f286979ced883bce71be123044d709d9ce12e48cd71be2a8858c310b35c9188d06b8922baa086ba462ab62d483ad330d744c91aa20eb50c35c73aae2aea0865854ce750c55c504eb4ac54d0b0ef48db10b589550c3ad370a1adaa98ab9414cc50435d5f16d54d0b37c2ae9d8d716b26e758c72661362ce9b87fa660954cd5f16f266b59be1ae3bd2354531) (br 78 (pk 7 10 0x12f24643c3ac5cca7b9a58450c99b4a1534cd85544276348b08aea764d4eb0a7aba295b10f30933666f814a6f9fea18574ff4ec87aa2d489f94f13355c1aeabb3210b37c2ed2312b24657d995d41e6b987faa62c69186b8cb57c32c6bad61332ec9b98e2e61b62ee7fa6e0fe3fd3302aa66af82fd335acdf54531) (br 152 (pk 8 14 0x5045d4b2a9e2ca9b96f14324a4b8ab9432565d89f865a766b8ba9ce1962866645ad5727e57d6d0abaa650c39d4f27eb283ccdb2461e63fc65d2328c48c7f8a78de4b83cd3b2663fc919761160cb3fcbb5ad513ac54cb5828b563ac7ed510eb25c5bcb59461fe36c759630eb59c2ed770eb57c0ee9e6d8afa1bf55d6b59458c665435d53705d9e69f8ba96d03aabe2e6b5aa20ff5443fd6b16d505b31532ce5cc518d20ea3ac518bb2824aa662da57c50d750b59674fd6542cdf) (pk 8 15 0x758df12353c26e53dcd21e37c48d7d137236c2aa22864946954f1a54dc1ce55c9b967804f6b226144ec9b94f24a2ee999853dc8d8b98bba6a2e650d91113614df0e713728c64c519ee14654cbb85aca3191295430a51462ceb5a666f8d21fe15128cf32ee0f328c9f9773dd5d6f40d728c494a18d725c176518ab9e69f9ee14a54ca19131430a51567b91628c1dea19761ee4fc48d4f1e646cd715f15f35c294ef0a09767f99675854d4311f266a783ad8707da9e3aded4d450c978998bba5e29ea1a6ade8979750b9a9eb182952f55d850a51d612f294879130ef1ae75a9e38a2ce759855042ed4378403225c57cb094aa1b320f335c1427d8bb3fc42c798ff3ad3f37d6d))))))))) (br 96 (br 152 (br 111 (br 133 (pk 6 10 0xb3ad6a88064b896b2eeb385a98f0a72ceb5abea18af85f41927c10eb39562be49aa616b17d1a35aceb16aa88b38cf0d727d5349c19eaf9530b75953f) (pk 8 14 0x1860c98b7186a78d1aa23f6abad639a5446ad7357c24cbe96b09b1ed215651bd5c473d6d54ceb13731a55c2daa9a7e1562dc9fa9e1372cea996b54469827c5b8214392aceb01930c2a6758bb9652cec6875aaeb8854d8d2deb684d875aca59cb79770c31d6b5aa2a19fe16b4dc5953f14f2a20ff49c5ad3708f4fd652ac17f6d55129e4dc15d4315701950c9baca5b80fe7fa864dc6353f27c0829b93f16a1371fc4fceb27c11e7593f2ad533ec5acbb94f16b2eea89571ab33e2d6af9631970b759426d6b55c16eb5a9e31a072b28594c35ac57d7d54c5ccb295f1262dcbe856976a8a6e31e07257cff18d2aeb58af96e0320fb6356b16b57d751435b53f3cc2cea8832ec69feb8877ada31e2dc24cbe82296e798a196d0eb2fea89feaf8af94317119754d3715717f544ff5ad33)) (br 114 (pk 7 12 0x2ca13e30d2349c1bc9982beb8986919de12330cbb9631652de58c999de4fcfb0cf039266b8861ada0eb30c99aa27f86b8cf14f49c7f8679de19a7daae1ae16532ea994f2ae29eaf8595b135aa8a4e4cc4ccaf95702bb8205730db159424ea9ae20ae36249cc3544ff0d89861aec6971020cc349d513ed6b) (br 120 (pk 6 10 0x192dc6189f0b705b87230c85a4e6984a8850390b5872a7a464ac1161c832e1ca9e9180ca567981743914330c53829db12144aa16678174cd29e4cc03299aae7780656b00caae918c301905ac3953d233ccd7) (br 121 (pk 8 12 0x2665f84b9a51571574ec5c5331574fcfb1570bb2ae9997e17e5acbd8abacaa79fe2ca2caa78c31712da9984ccbd5f44cd233bc34cab8c7a5642c2dd3f09b12629d3713f25c134545ad27ed284589b9865d99e03216b3fc8512e1573ac064b18c9b2e09eb5a9e9190b09d9935ad370699162ea7da7e6b85e8b5850cb74cd5f0919f616e99aae2ae1629185ba66a7824c6c4b765c16e779761ae3262dd4f2be1aeab9335ad3710b2662d6af8c7830ad6b296d4fccd) (br 119 (pk 7 12 0x5768d272de1865d8939235d4af8af8aface2dabb862c952662d57d0b51512be618af97553d2334c1bc1bc519f62a29994f2da1536a4a79335f414e1c8c348c3ecb70bb0c35ec54cfb29ebb99a1711ae7f83353327c50c3fcfb33c2767d9332dd57) (pk 8 14 0x15725648c48cb72162e659ca795f14f346a8868c8350c26c6dc8f25657d5705f8d1a6e2e6c7a9e3f6a1823c6f55d7549c03250c3eca7aea5c48511ad281dd5716e28654d3701ca6e49cc32ec27eb582f96e27e55cff0371fe1fe9f85b80c9fe48d576941ccb38af96b55d9315314f50c5953f033c5bb7616e4ea9e14f5ad435d40e448d971755ad5716b16b68d5149cd3055d272a2b582b93f06f2a2082aba4ea985456b57c64d3b05d4b753c49d5106357c49ca8849b261716dcaf97565c5daae9184dd531a35450b35c14e1c87bc3953c4fc0e5373ec53caf8afaae50c3ec57d0b35c28450ca717526e7d84d8a194e8599e5e8a88e7aae1ef5ac9d96553c9f893abe5b8ab82f419276a793327c072a784fa860191bccf01c99e9b8b730c0821c8ad1d501d5d4652c4cd)))))) (br 182 (br 114 (pk 7 11 0x1bd32a2662681395f0eb0eb5753f0eb53c2bc3ac8994e14e6b96207f1d642c8990f29c1be329366187211355c99899b2a162114ca8b2348785571d643c3f6859130651149f0652ac334229952c42e25587591311335cb12d419) (br 102 (pk 8 12 0x10e2cb6a216e28678978ba29e5eb8226617af6815bfa1e6e29b55d427c3ac3ac79a66266e097af086b855c193bca787996b1a5bd167079aa61d66fa7e2660722c675b52a18165332d6072e2899c021330e5a953c24c918b78a9a66e089989796b53c5cd53037c3953ded7157500c8ef4cc2d6af82fd333cd3f1be50c174758b153de16540bb32e778f34cc54c58cff1e20c354c0648fac6778c39e6a18539430858b73bd3355c0ff2f450c89b761623fc61ac67586dc392a62aeb59133cc0e44ec872c677a9e0cf54cab94f10b2d644c5ac7591353c4cc53aa61c9bed8850c1914f286678a195f2dc618898d195f50c1dcb71861c86b84109b194b10190191741d69fa1644cf109f9d62ec4f8c316e0321a561009cb742d573bc06444cb596150c24d4f1570393ad3f37d5d) (br 111 (pk 8 12 0x7f89b12e0d23fca715e44c14e168af16649854cbb90b1674cceb1332bc27e7593329e7f9560ff50c2bcf30b3a7e1fea19d613f1650b0509fe9991327c2ba7f8169d621eb5875abe44c36243d6b226a787990b1d60eb57d334fcb707798603918c54ceb21602d0e40b50b23c1fe228bba4e5856b03944d4307b02d30c1869386193634c9300cb1e1dcb708724e5585b9dea784d8ef0394cc2a65586bad67983bcb395624c18c4996e758558559262dd0b4fcb504504128644c126618a9956ae8a180b59354cb38ef6c46d0ee0ff3ac3acf315d0777b5334fc8d) (pk 8 16 0x15d2d644c5d8ab9a10bb5d52716724e2e64ad572869a84285096a2a612b57cc3a4e53855d2b01950c6c4cbace2355d4fc3620c826d232d61974adb70b744c851b7226398065d712b65c89aba2be0f6ba8fabc205ac7a4ea78b08dd89b48c5745754315728693850d270852c2aea467582ed43091aba9fa1677849c2d0ef1e6a787791a7881142d09f2145e855d3f22624e598ab94f0baa465acaba7e44ca707b1564d81cc378b129c4d96a29e4cc49cb32f4190eb2ae0192ac4fa9e2341fe9f97a1272ac3fc4fc9d9365e96a16355d331867787f94f16a05955c0649726c032ab8064974cc439de14f3aca7186798f134c2ec9d82dc8b0192c56b0f10d8a7679864c19016832939d643d4f13b12329e0329d9d646d5d079a9e46c8782ecb5a764fc0b54f3acbd14f10f30c8d1230194ec8589190b3cc8d80c95314f5744ed0b0af99753c9da4e44c6ac065274fceb2d4d7)))) (br 102 (br 176 (pk 7 12 0x3cc53c58cff3acbd0ba15a17413a1897a12723ea188fa9e02ab186f94f5bc2f53f735e105d0ef1673ac69460dcd50c4ed5311353c3ad3f7840329d8f09de37c62d3f7755d03700c82aaeb4229e54406e246544eb6b48793f1a47541759729e44c3ad3f575a9) (br 168 (pk 7 14 0x2ae5ec66d5d0bd68c3ada51e6059175230196b450cb59a56f42d6428b39632ca53c49c859335ac7982d8ef48c54d1309997a44c2861c81ca66b5b7ad8b6a06f17444cf3079832f6844d332bb00b0a082063104b5b9a1632d659ceb16b4ccbd7c40e444dc53fa0bb62c0e5b70f34cd5303934a46c79a4607f0e42865dbbab28064ff0b7a8653d232be10ad2850ddd12748ca7aca286d6b9a28648c899fd0eb1854cdf1575a9) (br 184 (pk 7 14 0x5ac186362cb9be1de7996b4dc54ce680656b2263fcb980c9736f5c100d5bd614ce973804675fd0592ce695f155c0e42ca7593307facad88ae9576f5c11c137a2ea1273ac7faca32e32e7fac6d881ca66d482dda905d2de2d6998bab6202aaeb9a362d68e6b4a065735bd1bd676011652666c4ce9c117535a032ca865d5348c6c5bd6a5ed1ab1754cc48d570ff266575a97c543) (br 174 (pk 7 15 0x498779f642c8980e55705d4ec4ed132dc46c6f98603237c9f0df30a039675f10396c4d4ace1d63fc54c61a6615e7d8778fb4ec91830d8f02f24c37cb744d4f0168721beb59130970eb49c3ad4f2ae44c518174a129c0e4af33c37c9319727c0f61c83490b2265386f95e0324f8930390fb3bcb721448c7d8b1a1644c3ac6f96e0df0e4c301927c9b50c1648d8ab90b59c9b826c3950c53c44ccf1433fc7889a03228653ce5214b1) (pk 8 15 0x16e1d62eaea0c255db51cd695f114f3465ec9fb42614184a7830aeae084fcc294f7041f60c8df27e6140330ea9ee6bc228658c3cd3b16755c176abb0a05b29c4d8b71be43c79a9ed88ab8858a79f628653c9f9be17a7996e38230c29e9393f27624ea19d627e50d0b075a861d6a793f2ae6f8ab93f05e8b74dd4f27635e4fcbda8679ad628653c0b2158a1b3ef8853cabb0a1b754c61458d4f316ab9437c5d534a3264fca78a994f615e115729e1e62c53f13f785c100ca6e03264d4f0ef50c3cca195ed89fe1cf346a783bda350c0f4a196755c0f4f348d9508f1e634639430c678b7136758b19e67d88590f09f1862dc799d66f85ec390eb2f679b2a0c350c8f89b9e626e3acfb01919326e7590f37d530799f616e6fa7e03208f0e44dcf33ac9f90f53da9))))) (br 202 (pk 8 14 0x50cff34c5c4286b8a462e29a89a879a466b849d230d34d4cf3bc49c898619ae032679e21ae2ae939130a198610b30cf326644d6b16b2ce2bea794314318d53c9f80caae6156519731a55c55d3315717763464cbbb62a1ae27f9be0eb2b4326758ad17b3c2c28bdb6a70415a2e9c15d40655d1930eb1c123437c9395b0084dceb7b5715ac3da3b8e093a24e2e26995a919351a40bace8a7b826a419e918c29b518d7056b59431a5ac065ed50c065575c4e5) (pk 8 15 0x5699e5941d6318af9237b44eddd226a886baea1e624e7587d9ca3c46f8378f3049b260c6939d631a788cf90f37d6107d9333fc0e52723e24626e7f81ca4e43ccf01935c064e510f1d61d64ccff37d510cebda2a2d2ae20935c5757340395c4032a19fe14eb399e2366b8cb867a86778a180c4ff3ac0650b2266f83fcdf1de99850ceb0eb2666f91a2664fc4fc65cdf1ae7f93a01933c33c6ba362866f9caae870c26c5e87595ab58428df6a5511511376348f847d532ae395330854f406493849c3955dc106331ed4ae213337ca1861ad60eb24c064678b13fc34d3b01a99e39402a759be4cd6b2141d61c8b89be0721563fcdf5ac6d1970ff5ac8d575bd))))) (br 120 (br 86 (pk 8 15 0x5d1ce1be394a5049d535c40723e9a9545bd137256594a784bcdf505950729ee16b0e4df0859beb286f95f019246a7aea5053112706194f1514dc97861a1610a939be061174e52940fe758a0a6618654d27153133544a0a160df30c859c618672a625f8998579764fc73842c93aa25c5bd0eb2ca50595095a9e0fea195712306f94330d2759442c286f896b49c5ad23352a8839c3929e55d414c4d30065532a255c0fe0ca9e1860a25ba8693875a1621624c214b72ae2c5370a526610a2a25057750c42d571cd584ef10b1434ccab877a7e2c4e30b713330c518b09772ec2829995738d2f05ba160ee1510e4ab96e9b8aba5e79850d711532d649c5ad3b2aea89613dccd) (br 88 (pk 7 13 0xc8065330d746c18c6533414ea18b707d53ca083e93334c49c19e1c9e62dca099a0a7664a09ae46c8500c99a1a619a9993b3dc4ece71b149d2516d0b3a5ea08a0a7e2da1ae4bc8d90aa982864291b5b54f11b5742764cc66ada49c3355d495bd0498b71ca6685c43914a0f70e4cd49595) (pk 8 16 0xe32161ae8d85185199ea18f09a958407233d435c4804d4aa204da665588592f33c5d9422ae4dc30d2709f03f91e28cc319e4fc1861c93f2ee998afa6e1a60fe9d8b58a52762a614e499861265989f3ad2712709f1862ed3b0c34ccf749427628c999862ee5d90b019276266a79c635c5845d9ee9781a8072999ee6187195727e578b586795ea7830ce313e0320329f8a8a9e9983093342c55ca7a5e5f81dcbb17e9b83092f26e13e579ae1234fc7b8545994dcb33cc38c27ceb1a612f27cd746c3bc8583b9d644c46cb312f14655c42ccf1ae05718c4948b12527c499d64d8c393312f53c266ab869a9ed88b6a820723ad2521426c8d90b0fe24e14129d1b3ac2cc9f92f1ee9989385d9ee1ee778b6a2642d575dc49444d4114359424a9baa226203299aae0ee22c4fa9e79812475875adaa080c85b41942c7b9135743520c92f495612dccd))) (br 94 (br 102 (br 168 (pk 7 11 0xb5aae0eb884ff1613dc1d67f8759eea1825c5d9de55c33c75a868587b8c3976176ab8c998729e75a6e2ee29ec28af9374c5330759f63dc61c75a861d64ed0b0251e61f657ceb4dc57c15caf9ae9385dd5709b3cc5c4ef4ccb7075aee1d6858b18858b75ec5c4b29d69b82fe53d6b18b2dceb49c1fea989896b804f881fc59785334941ec136b896e3cc4dcd70d738d1b) (br 204 (pk 7 14 0x1a31e62f67183fa7e1b31fc9f9713ac8783bcb89ee34c2dcc39713ac8d90f01fcf35b4b292f4fd5f14330a1d661442d3f0e350d6d1772dab887d8b89e698aae1ab2ca2ca929d661c7183dcb52d67983ce214bc4ec1252f2ca7d8e6a161f649c3ada530e2d6b296d50c2d4c3aaeb08e688f91b12f11326223ebbad6abb0a39a0eb125ad58541) (pk 8 14 0x18724e47c4cd6712f236032dd87191b1d6c381cac6a78d987b9630391ee9990f4bc3fc7b8b1a5e4ccf3236a987980caa607242d2f0978e225eb18b5a16ee8125ab15e09299c0232e4c46ad4f14f2a64bd3323efeaae01953c29e1ca5e0930e5535d41e69d91b1251c625e79a8624ea783cd851274c55721e24e55c16e93a9e46c1bc7f91b16e2ae79a8675aca2fe4bc5b4805854944bd672ee2c659420cba8caaae32ab2b820721e60323fceb595a90395dc0e4ab9651658056d50d711c139a7f41eeab91b24a16e5acf36142a70aadaa083bc1907b8324cc87a5e3623ac3dd333cc8d868c1923e16e798e31630b757c899273ad431b31d6366798b716b35c2760c8bb01942cb5879a669790f4fc4dc35c9b9e61e67591b0bd9c62d65ecf301916e26e799d6a180644912f3ec494eb4fc87aca23e1ee4bc8d90f5b43ac8daa624a50d6712f236b1a8217b884216978249e62dd3f0490494bd43585e1))) (br 78 (pk 6 10 0x3621d643d510b58a1810a6a698bb3cc505250eb1ae528696542a25b87f84d8bb544f31752a27785b9511e671855c9f90b13f3acf335d31) (br 90 (pk 8 18 0x19e1fc38cab25e16b55c0c27fa7e032978b72366b80c89f9ae46c9782091b25e55d855046a53d0c785eb0827eb69e64941ae0ca36528ba862cb8aa6032abada0d306403269a564f45b54f034c195b49ea7ec983dceb0d755c970eb0193fcbb0190191ae1ae93ada1930645b52753cb703e8320325d4a79575b52f12f01954ca08b6ae29282dccf0f335c064678b68c27b81c85b9ae5d82dcd749ca506787219e6980c8bb38d1b6c40eb5d4b8b2a2fa5c4a5085a8616e9985ba764bc8dada13d5c4ba92f2362ae42c55d3b0b750c35d2f236b6abe1d70414bc50d1b775616641de6985799e49c8d88d8a79e61e65d9273ac4dc0921ca9e19ea18a9a36e687593329e4dc93a4a29e46c92879925236c294a0eb3cc38cafa4a28616e9d8289d65291b6a5510a19a6143665510ff16e6643ad5149531) (br 48 (pk 8 17 0x24a13b1f4858a7a664dc33cbb1733ac1e67595a0eb2b4a507599e92892b0a07d33c124d346d5111b12f2262aebf98b6644d5c130ab880b9352823dc4cc9d9272164ac0647f93550cd31432ea7188593326e4f4d88a796b1ae0d21ae7f9a61a65daca5d4f31994bc614ba87990b03483275aca928678bb1a68db2a1c60fe4fc4ad5716353c2ad3334c2fc53ccf27e35ceb0f719e38cbb07990a4ac858699ee49c27e3f893bfa0324fc93bc213f50d993ac2ecb7a6692867a5e43c24e35ceb46d6d0ff01939c634594853ac6dc4dcd719909b17e2166bad629ebe825c4513f64c544713fcd33cc42c9399912754415a7f89f9e60fe7390b19949cd349531) (pk 8 14 0xfa8eb50492ada13510f1e64bd4f5d42ea9281fc3953c53d0f59450499b7a286092958a1a16072938779531667b90f1411774cc64d4f14f2dc54c2acd08b77752534c42c3fc859e64bc879aeb68d493310b1ee25e3ccd7266b690f295b11132fe1571e675829ceb4ec3ad4314346c22c1f54334c2e2afa6613f33d255b5990fb2860329580ca163fa143064b380c8af53d6514f5d40e4b1aae6983ac192166b854c191252ae6980c9ae9389b838d3334c938678b8a6eabb329886988d9ae19e71853cd324e46c99b6a4941f4929e11a435c53c7d8065774ec859a60b65d80ca4e46c5dd0f6a41ae5d94a14353c1fe2d9f649c8582da4a1c63bd334c551))))) (br 112 (br 168 (br 78 (pk 7 11 0x3fd3321e6f87f80653337cb30e30fb4ec574b595f49c38d2307faee3ac91a6647cb70b71ce0329b85ba4e0192dd610191ce6990f0afa4e1769991f00ca665b80652723eb59be61848d5721e0193ec859be6b827dfb0a194e2ae7796e2863324ccb718642c3fc664b7214df1990daa4eb580c96e48c16e0cb0a568778c595f1de5b8df584cd) (br 102 (pk 8 13 0x5183f9f63bc5aceb17b0bb54c5ec51a161fe20c3bd8b3ad3712753c59c16e75a9e9187d80c9713bc2dc3ec5d8b35dcff4cc3162bc4d82cb465185d8a309f2b4246778ff16ec59d60ff0653350c2be2d6a79d60ff54c3fcfb4dc3fc62c7f9d6a18cf8eb2868583fc191676cc352ae9f15c459d6b4ccdf091b4a0af37c4ecb595f2465b8759232b450ca7aeeda80c8b71be1a44dcf8ae2c2aae12633c4f8bb0a330c064b30bb9855c4b746c494f68cc8518eb2f6d9b9a0d255ddd13b3e2e28a1b0e6a561) (pk 8 16 0x49c5786194643c8d88581750b2fc19e5da1e46c850859be1f65f9ca165216a18a18ef4ec3bd3323e28639af083217d54caf8634eb0e75dc50ccf5ac064a1a160e750c55cef4ec5dc2fc619be9b83ecdf2d612677a66362176678ef48c4942ed2347c611571570679d6a194f1de938938ef48c9993719943c6d0b59f616b33c85a8653c2ed3b26e0fb2fc77a661273ec3bd332dc8782ed0f48c852b417e49d252862162164ccbf37c0650f0bf46c6b88593313343c17e6fa36428998559be0ae2bd43394a5))) (br 204 (br 160 (pk 7 11 0x38cbbb3a0ff4ec1beb9a5e2ce8591f226c287b4850bba664bc8d90f734064cd10b23e0a2978df236c2abe16e1be998064ff0cf6742ccb7b9aa192b236ae85cd8b39a63402a4e9cd5dc5dc9590f30639ac6bea30a0b16ad3f0854ac879137b425e5ac50d1f31aee836885913335d580561) (br 176 (pk 7 12 0x33457cfa9d56b4125c508a2de5ec8785bca316b67cbd90f6b4c6b9a1fe5bcb38e2aae38acfaba24e19a34cfb1c55acab92511b3ba2ce7145ddcd334286e68619ce1d6778d72755d4ec054695cd38a0d34ecb58859be3685b9621250041447590b37ca510f0512163ec3ec859be574d32740d49196b21e0eb7c5dd09d892ea9c50df24a34ae28f8baa3ec7d1871ab7155d028b0e3e2978bdade47dcd3353f) (pk 8 13 0xb58998a732a3c23e8979421ca5289796b33442cdf08d9ca1a64bc8d90a18446ca516b10b4fc529be0b74fcf090f3355f5b418699875b3a32a6758d21e5b4668ce96d3e2abae214e27644c6cc4ad9559cc589f8df5b40d45683f99a0494fcdf6155703e9be3943fc8998d2143623e98633e1a17c58d18b47cad06195a15a29c2b56b1f67285b4cf214b103d13f7040f4abada27e3acabb6a13f28d2f3345cd7150d651430c328c50c999be1be8d89294326e091a7e4dd252fc8d8758fb2261f64cc859132fcdf21444ce50d30a300134d4304918634c6d06790a8d821543394b111312709baee59ceb13728c63c9baae46d3b0a31231d6ce85bda12bec387599d2da092f8ae21fe30ecbaaea1814ce6a86028a762ce918fe1437c4b6b0e9287c58737d3f3344ac4dcdf0308ba21457c91875a4e4eccfb9a0a21462ed23675432755d))) (br 216 (br 86 (pk 7 13 0x48cab8a183094e1b52152516e0173ac7d90b1666f90f0bb0ff53c42c9594f14f6cd571271d63267fa8629e8f9a609604b34c6f8da6184dcdf13130a38d5716b53ca191f335650678da29e54cdf0b11be18630aca9e87f46f8c294a5ad370fb55c3acb28ca8caacae09ed50c63437d654f571) (br 78 (pk 6 11 0x3265baae23ea988f852aee6147b59531a10a978978c6a86b18ca815cb7615575c44c4215535d41cf214bb96e1be6b8c314326e53c59ca789bb0a48cb73355d) (pk 8 14 0x7f9231a10ab48c2acff2fc0ca31867857a8655c4513e5b83ec5307d96e5f9be24687817e7f90f49428255c6f0533fcdf1572dcbb0711416d4b6853a8617e1ce53a4a0bb4950f063116759622163ec3ec7190f33c5b5230bb15e29c38c539621270c63289189a05a2cc318b129c48c9b1ed2504b0de30c1fca087fa860fe9996610b1bc7f95e6f8b58878eb5b41d6a1aca18565cb58c997614e6983a9333ac19e4da4647d5703fa764cc7ed432460fe26d6b574b70bb05d2cc5886f93e29e574ab96e8d99a2261ae5d8af0df07f54c37c8f91b55ccd125286266286c6aa632a635c12ae0c2236a084dc5d54d855c4be82e91302082ea666f899a365d842cdf2bc1761ae859be2163ba928b73ac851430e31873ac8da9e12f4cc8791b54c42c5b91b1beab99ab6846cbf4f4a5))) (pk 7 13 0x32b288dada0eaae9ca0d325c3ad6d24a4280c8af08d11b1be4297e0325b8c32840e26998527a5680640652f14f23e3fb9a6a40594bc8fb9a655850b3b2a14f654b75b42760c875a9e1d69f8518b31862f657a861363bcb700ca6629e3f9be0328daba1622cc4f91b0b307126c8f96ea099a23e4f430d5d2740324f87f9462bc0645d85199a0bb1654127a528ad0c327461)))) (br 114 (br 168 (pk 7 12 0x1231a630c34c3ac3ece713b3dc67a8631a7156b2b42d67d84198b0a15942d42d4619fe3ed6b50c58c3bd670c357cb5a666f80326189199e3dc8f8758c79ce3dd310cf1863495a03221e2d4cf2941f45d83f80ca6698824c39284124b50bb3fc01930d330d747c8594a6fb521fe19e49c7b84f9d64cc3dc7d90b266bb848c852eeab8a19a9584ad0ff21629e5dc6cd311315ad3337ccd) (pk 8 15 0x322499508d8b2032b08fa17e50835d1b2c4124ad00c9620fab083eada0d746d5d0c266846cb7887a7eb0853c8507137c0651b5b4a50a503114342c54d712ca6685f85747d0cf4f43882a861a16b696a16a0e32fc8529430ccd37c19e248588cf33430ca546c176286618618fa16266aca0312caa18c2aae1be9eae256b622de2e6c68cd1bd10b6555718b37ace842c8999a6555d0ad0918c20327583adfb226da99ab28938b59653ad61026d5d28c8d88589b2266f96111b2c40926f91328444cb582cc7537ccd15f2c252ada11b21451830ccd594b086191b5742c2a195a9d81865dd3357cb3855dcd7c43baafada4ed311314f599)) (br 168 (br 176 (pk 7 12 0x48c7597b05967c89868e155740658500cb160b261d5f0eb70c11619ed7985784295f167c48d5769416b48d4f1571ee0326ba761ae89b8a1d60b76153b0eb50c064064b19d65ed236b44ece289383ad274edad66437c44d5d0528d2d28a79dd595a9) (br 212 (pk 8 17 0x17742c3fc42d770ff62c5dcb73ac3dc5d86b96a28c064af9d67983fc5b9d616e7d9be10b1d63ed6726e2169280c8eb57c2626f96e17337cff00caa61fe2e67589b0af8ee858fb37d770b8a4a4c438a1cabe0fb49437d375dcf34cc3cc7d8c3a66a780650b1e6032b88c5aa60ef42c0647ba66bb8678759e61333acbdaee7f83fc195954301ca4a1d6d980c80c9be7f80e5252dc0327785b9d6a1a4e0ff4cc3bd770679c60325dceb53c24ed180caee15a2eec59d61fe53ce350c0729980c8eb50c1d60ca9e79a461e61be4dcb394a10a2ee266d99d63ccb715335d1b) (br 240 (pk 6 10 0x3462c83f96b1c70194dc595276cdaf01901949d230aea4ade8a791b35dcd07da6e42c9986ba360a52d41fdb12827989996329e29e9192749585) (br 248 (pk 7 13 0x1632ae11b49cb7957266b989395762c39a75a6e1be0ba5b8b52baa78998df236b389ba4a19955c3cd6f24e06aa796724ac281c9431633ac2b4e30cf3cc3ac71aae1330e43ad430a555c10499a4a2fa79aa626e58cb78ef4ec1d65b85ba4a37c48cf359448c2666face1bea783f86198b3ad275ac16553cb59e624e42cdf35d31) (br 194 (pk 7 11 0x26e2114f24e24e53c9b2ee9284c45d2166f852a360b713413b1092526652853e211d4f314110b37c8d8a09e60fe92b322be504918389a304d83242c54c54da34cc7f9be2a68d8c58b1a6648c898a096553cf36c5ed07f16e29438dbd13726626e5d83fdbd294f310b1a61de999231713cd5715346c6c435dbd66601) (pk 8 14 0x29e0c81cae65fc072389ae2ca5ac91b0e1310640e45b8bfaae3cdb72e22fe53c9196b14f236495775740eb5cc4cd6b0e5ad7d40397ec064a7a4646c4dcf31feb29bd7b42217ec9181caee0df4c492b5afa842bdacc8c58ae9371d426e42925664246d88a98cc9e62be6fb5a12737d6b06fae61aeee98b5f5317f444c62d6b2be1433acab879abe9887d4eb4ec226b998b2ce495230ad15e30c1f45796e10a49c8854f2761fe30d630ef5dc5d1372ce2625ad2727601965d4f2c65dd870752ee0754c40e21ca9e4dcf30852164dcdf2366bb62da833e3b8fda66db85ad7f5745fd530cf14a35a5b8d18bd96b2eed69536cc3cc6b4b735d3108f2fa16e495ad14f1b75cc24eb5a62debfa13629c5785396e15e2dddf0319362b457b662ae0e26f91b35db5165093a86b589da462d6bb95f66601)))))) (br 204 (br 160 (pk 7 15 0x5ec3567fb161573bd2f0eb3420ff3ad8b50c8f8bd897ade60c38ebd8b99d6fea0116f0ceb8ad5abe61cab8c1851a86ae87dace9d8879571872be55d5d15d2be55d8544c27644c8fb0a2d623e5bcb8a8659d5d6f4226c28c2abe5744bd6765465ca1865cfb55d31) (br 174 (pk 7 14 0xe30dd90a778679be3dc68c778df49c2c4ff23e3162ce49c87ad65c56118b65c57d130778eb50c899774dc33c3fce31de246584594859de2867b96e1c6594919770192dc4fa4a1f616e8588593e6fa7e2ce584584d703ed57584ef16d2864dc719460f60a65b83f9670535dceb1c61c6c3a4a46d3b) (pk 8 14 0x5ac1fc42ce397750d5f17530e5bc8d8ddb3e30e758babc212f2d43bd0b18f2165acf31433ac42c759be9f90f0b59e638ca189792314e2bec396b42c65cc3b1e2d62d68594337d575b46544dd9d0d9a469896d13739aafae21a33bc28ce31e65ec3bd0f0d9ace0a69b8cbabe759710bd9fe36e7587590f5b461d5f4fc3beb383fa8662c655c108513f5ac2d69f9beb68b391f0a718b5ad370f316d4fcdf615575943cebd9570d73ac1d67f90b67c3ac77897a4a15f3acdf49c5ad6504bd6b216eeada16b6743acabb161d637c1545ae157343ec6fbc29391306159425eeeadaa1821cf307f13e38c38d2f4940565b8f71c61ae79ad62e65bcb38cf97f2def096538a2dee69f616d5ac7da861c53ed574ed61))) (br 216 (br 174 (pk 7 11 0x153276032a1957091872758e30e346c3ac59ca191f50447ccb93354c85867a266f82cc1909187237ccf09b2164f87d8a1a160727596e2c47f07583248c0ea4f9be0324ed1b35c6ec62dcd32e39b00865c194dcbb92509bb9a5dcdeb5232efe8065fd5b571) (br 178 (pk 8 13 0x1965c4bd6b2260ba1e6bd9061c626e6f80c9e64bdb721e032ba85ec4dcbb68c8f84f8c316e28c5ad1f37c0e4e31632f679863d3724e64cb181c8b3aead987f80c9637d4b380cb82382ca820bda5b5713ad430589f62867993b0b116e16e2c479b0e1e66b9d601938c37c6b9d616e35c9b9e6b591321ea78568bb15e17609e5699e03226e50cdf0428327780e4eb73c5b4a781ca6e44c1d5433cc8f96e21637c718f31d644c5d93e1230640e43fd4338c50c0626791627ceb2c557) (br 184 (pk 7 11 0x3924a25eb380cada2360193fcfe8fe97f5b45b5770fea4a30a6f86faeeb3a66a981c8ca80caee998e7ace03237d009fd5b5571a903965c3bc9390b60c6542d6cb983615574dc65c0657501cbeab18ab8cbac6e680c9952ea32aabb82072246aba015b543) (pk 8 14 0xe4b18f309383226e79ad6a782ec9f02ba6eb5aae34e61c61c93b6e266b38b19330f348c032799d601937d1b0388321b73ad874ec46c284df01908b6dd63018b6a01977dfd5d56b53c2664d8b19d646c0e30e57536eb581c80c9ee0727580c96713e13edb9c612f58cef4ec2461ca86ab84d90b0e34948d86b9e630a48c3ccd71976cd8b07f093a4a29e7991b1934bd970cf60c8fb6e03213e6f81fc191ee2ae58cef03937c64cf34bd330391337f4266feb66baaa6b680c88face5ec47cb381caf6a980e4192162ce6b80e5770395cc73d674bc8faae236376d18cbb6e59c4f84cc191ae29e79aa615ec38c388da9e4bc24c758ff59d635b541)))) (pk 8 13 0xeb1660df09c09a77a5e4b8ad1bd24616e4b8af15a61800b25cf335c1ee7992f2367184286b8b33cc8d89f3ac5847595a588188b282e8fa6540626f8f709b2c275aba0317340c5613ecb708dada1de518a7818818a16ae84fcdf584b72d43ac04d5b4f32366b8138ff25e2366b8979ee719622c81a8ad0ad17425e46c79a9e5bc0625a90f4fc0c442cdf1e61e65d91b1251e646ceb04d8e23cd3321eb682c6858fb13f3ac9991f37c1c47d86fa163ac87a4a46d412941dea7877ade16a1de42d6f21e9f8518eb10b0313ac2fca34fc3ad4f21e1462ec758df4cd6d16461)))))))))) (br 204 (br 76 (br 152 (br 112 (pk 8 14 0xcb13f55c654ad82fc99b8a65557013aae918a18cb14330c10d9557c2fc32c7905f9964287155b1f152da102486e2145fb5a0cb275955ad750a5a8e296b58a3893a96af8a396b56d7d00498a0fa368be8c20b1124855b42ce5b5471574ecd695f1ad5ac186b98618e75ad7d5443ac674ad93f4cc4cd5700928634230ae2a9632aabad60ad0246a4c51572fd470090c318430c9d019215450193a2142caada09f286bb8e70bf42c5b5d12be0a5634125ad5ad510cea961434cc93abe18aa38a1ada0ae39c1843d8249864cd6b16b57d515f455c28eb5861abe85a826f8b98afa6656c5450b28201252ca094506f89242d515ac5ac5ad3309b2e61de99a965140127593315f42cdf5d41fe248db0ef4cc39d2b0b148ca0aae0c51e46556d091adabe8e28d6ad6a8941494c7) (br 120 (pk 6 9 0x1ce4946f865aae1b637c93afa2b668cca8ca89390b37d472d6ba83accb0b78da63837d7f57c36d3b2d65f5510ab8125f42ae2aa821b62d665839c2955ca1ada1e61ce0126dad60f35b4c35d4bd) (br 94 (pk 7 12 0x5507f32c0ee3f9570ef56cdb0628321e69f8e899555cd70550859e645251d2535c51ca19570c26d8cb5b43524885acd72d44ecafba22765acafb5a0125ad7d54439caf9575042b62fcf315b42c55cdb1ae1250a48a55b2be24eca8afba216a6c57d5b49e8064295045f451cd6a4a55c49d6b544c7) (br 160 (pk 5 8 0x99899abe0735fc5fcdf3cc39c27ed180a4f34eceb0292666fad601239c3bcb39732d6758c39be35d57) (pk 8 14 0x55c266bb92536c57c9d9ce28e186b9893abe7589b89b9b61e64f8e731c1cec6ad62663cc738a593357c4cc185275acdf0c285239c938308bb3cc28eab9be50c92ba227638a4ed4324a15f1433fcdf18d49d6b6b456cb9861c99bcabf89197350c3cc91b621ce79448c93be2b5afa05d9d649d6b10b37c57c998f30afaae6fba213f2446f80485aaeee881254b5f5b11972e61ee246b793f24ead8738f71d61365cd4b0a356d7d0b5745255b41b67b87f9e62ce858ad9573ac3dc32cab9d69987784cd473ad2307f9ee31c938b98d693a25c1fe7998e0e652ceb4cd5f1772162ec12455ca5a4e7387c5470e750c49d9317655c35c6d5b30915b54b3ad6b07f8522b652d270db1ae8583f95b4cc50c49c859ae56c52dad1276856b0090568123f8799ae56d4706b812be83c8d703fc791fc52cd757da937d75))))) (br 176 (br 112 (br 212 (pk 7 15 0xaf8394a5236a08b795f5949a90f1270ef0b749c7fa862ca9795d12b0ff4bd410db46c2ea369be0e7236a098e2a287aee30e1b6b28afa6a1fe19d31a7fa5646d411272caa58bb852a1633a24ad685ba6a574b2a4e16e738b68cbae659cbf9833fd3b3ac31ec6862a86146858af81aa6a16e5753b0b759416e6b53b2be5949a97e7587f87f95f2ca95828ca542cc721e9f850ca523607b4fcc721e28627e6390f4d523) (br 68 (pk 7 11 0x21e09342c8981c945126618518b30fa24cd137c1fe44cad01c9de24e6f98675851824d0b10b1265d9a20bba8a2eea19f65b897868a7e42cbf0a31be8d86f8859460fe919133ac851431ce2867785b9be1de6b90f27428a9780052f13b35c17750d2f14342c899be17b2ae28d431274bce721e68846cd71ce2266f90f0ad38a2e86f91b21e4ec9330ce5) (pk 8 17 0xd085b9652be4d402a614b75ad270ad16615a939de020906428ad3fc306578a59272c523056a760ad2dc9f0ad0a315a939de00c93a939ce6183289396627e5185753b16b50c7785753b4fcb70139872ccff0192ca5ac2bad0a767398a0b7574ab94127e1b420c9190a5f85f81b5771ab3ac5154b0c51451465fa7e8582fd0b13f166af84e830c9d2b430a61966b587d96e1ae2d6658a29869aa4e18a7f82b4d109d06b514689661665b85997e21661a5e6f8368eb46c5ac32caf875ad693865a563fc1747fa5e25e25e93a4644c48cb2aa23863fc57c2fd6b1fe75826ca3166858bb87596e21697a469f830d2725e2469f92b4d44ac16685a5e3fc4bd13504c715b27e0da91a1e0d118e588ad16e01939c51856ce74bc68422cfb1465b8939ae126778db1fe0d12b4df0d746c46ca095131cb303296e2d6658c73ace5))) (br 162 (pk 8 14 0x5505525e8597b31a2be1f69d91f06b8df2248d6b40ba0bb3ad5111207258baab28af94113b23611a7fad613e0df49da302950446c93ad602949d3b56c1fe5d8248a518e14a65a4e1fe14a9391f37d777147940046f90896ae69d51ad0df714074b52341256d6845dc5981769d94b15a7b8c73cc56c5982cc494fc568bb93f05b92616e9f9664284298e286879ce11256c2cc73ad64fc2d67da862d62eec184fcfb12e2cd434bc49d4b15b44c57c46943079a5e2d69390f2ac6d37c6844ed5b1be46c879b612f0a452c3281494b24e368658a316635c6d90a7b81ed6b2ee504978d09411b4df29463cb582dc4968437c7389d96e0f74ed6b56c5ac63c2dcb33dc6b8149ce43c16e97844a866faee1be5b437d511a1154a5394d1) (br 182 (pk 8 14 0xd4996033774144eeb521d6449ae15f6a4c29b61e25886b832d431ae9383e8f331c12e4ed772b62d63da9d8799ae9f9853dc2dc85842d3f0b590aa1a4e6f9a218e09139ceb1be36212250c48d4b775a93140926882c5ed6c4d49ca3fa1be4bc10a3ad654fc1962493f4eded0fb2d60eb4ec22c9792332644d6b1652764bdb11270f74bd2552c4bc25eb2837d935ddb117724e1a26f90f5ad437945dcaf92f0d12be24a97a7e1be2fe9f8ff19357c97a96eeb4228655c2dc9d81790b362ab80c9a9314d721e3c4166148aba16314879b61a11436a4c537d35) (br 212 (br 114 (pk 6 10 0xe729435cff04daf60ce95aee14a7595d31a2761fe544545bf5dc35ceb0fe94a3ad416b450c69435d6f2ba0ad2dd272369d850da507b94a9591f504177544aea7652ca09d6e286889d9b135abb89d9413ad65) (pk 8 16 0x13b2266d8978fa2765289297716613a7988593f042a7e2caa5a4627e27692a4e75875a3627e4bc1222ed3f2969192712f46c1fe289ce638599230c3bea504eb03327448c104eb0eb2742a94a658659e22963fc57c2829e8fb5dc28ceb4ec35d232266d97a06a0516b4a50aa50450d352d425c8587d9e61e643d230af94349c064ff0fb1fe9d9ce42243cdb09db5606ac1892b5a27e9a8f2aca26a24aa581a98d2ca9f8af89aa7e3fc1443509aa0bea7583c83c98e43c24efa9be27613f6cceb504550ff1412ee9d8a0832a7673821c2f2161943a9ae0db31c48ceb14b35c122a08bb4ec7917714b1ee6353b07927e1de4fc194f74ec150ef27e2767b8c71349d17f18e2a82757719f0f32863ac51a7e7f9be5298a2461e6a085dd0b1412ca9f9230d5aee18a9f9ee9d8af93b078a8631e9daee1f61e2858df4fc27648b8a19691a4e2824ec43d9344cd1)) (pk 8 15 0x9392f2824ec3ac3ac899b624644cd712322663816429065a86ee814a6a4e87382fc850ca758aa1e646c610db3c4bd0892d43ec2d53b01101c852a1814a96b5814b620291f5510891b14ec52ca18b5a76a8b8a0a58aa6180096a27a6fb422ae3dcc28d29d630a7f8c2859875a86d2aeea09ca0d0a5e0015ac6152f52c64ca5aa23421770a56b50c91a4e1be4bca0a260aa0aa544e51513dd3b344628858f31fe1f62b635cc749c0a52304d8799aea59413aca180a5430eb48cdb1271b6898958899b62826b9e2049504a583ed41296978149c535aa191339455c48c2b5271fea5849ce750cc5078a4647c5446144bca552c25e148fb21ea192349c4f4ae98515f5451334491))))) (br 160 (br 162 (pk 6 10 0x52b1a5ad330f74ecb38c8879a66ad91f236177124385733221a2f29a91771d631c9590f0490894bd731e56444bce56c565) (br 178 (pk 7 12 0x1e64893f21e12536c494d702091a7b4a89a2314352489e2014b0aca84bb5272a76029614215e50e51f41242a87d1be50c0a4e56541f63dd4314727e92b52052286495a91b33952b3ac36c7586b9e237c244c544c3ac50c37c8d9662764aca19d60df5cd3f6d431a24877601009795b1422c889f94323623650ceb0bf4948791215637c8782b4df18e43c9fa5e1663ad1b13f21e92b5209255c124ad8b98bbad62dcdf18e97897a3613b07525614e1) (br 174 (pk 7 11 0x4882165b8ff23eab87f9be1b14ec5acff50ce503e8e515f2a250cf74ec899a20f33aca191b1131853ade512b0aa37c8db52628ad84fd8b0c356c012ad9968585ba762762ae999fe1fe95875862ab63bc9d92b0b33fd4315b46ce1) (pk 8 18 0x17c3bd250e53ec56cf31571e69f8a3848aee57cb593f1be3cc57da906baae1caada161e235c56cf319637c72b2a2169283155f24a959d61b62d636c9114a0af9224686d14a688e8957157294c51251b632c2be2ceabba26a4c53ac42cb99671a156c4bcafad61a235cb58db55ce54ec0db0a5571730093cc528df352629fe1be34a315572be898728eb15b18e9283ec490c742d570778b756c7f851cb5a1663a5e2ae56c62c4fd6b42c55c32eb5861aeead8bbace978ab92f3fcdf0bb2be8d9c21009220faf69250ada7621e898df345bd14324a32646cb31430df5cc77d673ac6f4f6ab6708a509db8a46c50d672de1fe46ded24ad486883fd775ac3dc7f8e2ad61d6bf875aaeb989dabe0ad2953d10b0bb1e29dab647c47d2507fa86495a96345dc7990b1c23fc3fc7b8488b7ab6aba762be8d92561551)))) (br 146 (pk 7 12 0x6bb5214a628939e234430ab98a5ace5742e69398e43ce1014ada0bf6a43acc298e43ce11e2e8831cbd1a93ac3ad271e2345ad0bd28e07598aa39ae2da314db21e1de55c2ba5fa8e06a2167154731c879c23c4384d148c6f45e86b52734449cf11771fe6b4124c70c743ce12dab5848cd70c2009246614d72445b475c9b9d63ea9198a3c41ee488a19852169387390b246b69a20bf42c32c51cc517e5ad27075a4e6390f38565) (br 246 (pk 7 16 0x6952714b2164ccadabe2669a8c28c71733ac3ad5b0a50bf9d69d93324617f4ed5b3144ccdf17f27678856cf7344f31852be27a56d3b06b922385353ba14762c9dba2ab8ae93b46c57424ec99672b647dad5ac3cc8d804861429315475b46c446dd1042cb724e1473ad2355c25c918a39d6798759be43c4ed1b5b446c4dcb69d610b1258538565) (br 226 (br 162 (pk 6 7 0x56c49d732be1bea387f8df14342c37db55ac49ca191f0859be3adb5009147276ab824a86c89c21573dc3ccadabe2eea38395cd5acd1) (br 212 (pk 6 10 0x24e4cc3450b26a2964cd5f15f0f71e29d83acbd177345372661d69185ea7a7986ccc3a761fe43d23091b6649cc3ace21eb783153b575430db07f57d1b) (pk 8 15 0xc889b093b1a568890df10b2ae9d8ff2469e85dc6d24e1fe6fb0a15a276ab861a86052b39e20149e23dd3b0152d62d6a18df49c1b51334461449cc71330eb286938ff37c3080547b00aa4e739ad1e4c511f1ce1fe799430db44c2b41b5433941ee79927226689220298048791311b35c7387394a16b35c8981b91a1ae46c8501a9b61ae428fa5e82453b22649c528df3447886b848ab62948d9231e29e8148f10bd0e71ae3455723648b0ade855c291432761beaf95d734052db9271e20bd64c789e61ca2b6939be1ae8db0ae8842d7f13b28e1feb5a862be8d8b58024151be3fc87a86c684ec4921e2e62b557068892a191b057a464022fe46c7f3ac1846886f95aadb7a29508b2219655c2846fa8646c0926f9d609246cb5b2616e59cb5887a8646d236d42b67d9871372ae24ead90b37c4ed1b614e1))) (pk 8 16 0xad9f637a799332361275bd470eb1be46c70abe286b58b5a6a0ab1d6708eaa8a6156511b74449c294e521e55c1cab9a7611b352b993d5741c2048a19ca1ca9d8a18a19ca1be62a8eb6835d2717337c1ae2488906d009294e11473456d27abe8c894717d1e6c991b0deb22b58b5ace4f5ad26a1f651cb5804aae31c1f51b09398615aab96b39408f3dd432ae18e799a21a917a1ee68a8617a8d9570eb2cec19870f7062b52758759e646d732d6fa85acad23643c428d49ca1ce10a42cdf1373cc879a22f48908918a344142659ca91aca3062e6052bb98355c8d88d89dafe55c46c37d577c446cabbaa28e30eab91b7457d09d92724659c49d3755c6a45ea36b2935615b1))))))) (br 112 (br 146 (br 102 (br 135 (pk 2 2 0xa1923) (br 168 (pk 6 10 0x2ae594295772d62cea58598af17e14a6fa8e10b51c42c6158b595370678eb17124c5baca1653ac316b2a16a38104c5aca5c56b49c5942ca75a6e1d6166bba867f81fd771773fcab85c50b51d23) (br 160 (pk 7 13 0x3fcbba5e52c5dd3b18b42c3ecbb94b59c104f69e139a62d6b17709d9f65b88597737d5b0a19975dc4ecbbab61be56d8b0a19fe0ff4ad7717762da901d3c27b44ec074ff755855941de9d85b9570b762c55d7715727e27e9d94b3bc30cdf18b2ae71a5e12f4ed0b0fb3169583f96b30e1462cab98e34bc63c758ea9cd614c9a760fe366b296f30e959feb08ab8308bf15ea38ad877aee9787183ada90af55d433fc16162cff4ad71) (pk 8 14 0xb5ab610b56dad17728e37cad93f5b45cc124a307f1f695856ca342c918e30b75ec2dc5dc9f17318b7941e5ed59417e4fa165aceb0d330e2ca938939656c430c42d5b17559c124d68a38b77945cded594eb0978599fe7b5655ed4317709742c51c51d0b25e48c256a1aee17751df50a190b5b442d9d7b4055fd26ed88ca87d8eb21650d77715575c46cc2ee3fa4e2caab92f0b756c2cc56c9f02ccef4ec719234bc25e9d87f8ef1d691aee05617e38d2f5ac1fe2b8b70cf80aaee4edd56841fe958bba76578679775d5654fc49c1bd0b1b305d0579ded9a4e9d830cfb1be38c1bc5d0ef1c6614b694a9783bd2f48c20d6b52d61)))) (br 104 (pk 4 6 0x2567382cce70e737c34d0f2344cca5) (pk 8 17 0x2ce4284293755d711772aea085b9335442d69fac207f96b2154304f8e72d615b79565215470a190a988ad94315b4ac85a8206105d510369412d69fac26781c93714b39c5c5270b0a4e5049130c5945053f2c206d4fc3ac59cab50cff0b70a751ca89611762cd2725e17d50d0b075a4e4bc51d0b17d2ae545332fc2eca596112f504c337c1432ae52d2b39c4ccdf0b595b58450cb5aa216b50d7149c2767384886d59439cc58679f6a0a7e14359449c99ae216631e2ce5cd412d62f65cd654fd613fcd30d343c2345780095a2da49c1254726e2169884fc49504851231461412ac4f89992256838642c4fa8eb88d0aca504852fc2a23e2b8a6e2e29398609e27e0eb1b459a867f8a1a4e4bc0da42a160eb2149793306d42cbf131282619be26648d0f2842da428b8a8228224e9fac239a35a999275440c27d8979514cc5450b37c48c939370bb37c5dca0ac20df5c56d2a20ad15c37cb69512bc6133ca5))) (br 176 (br 111 (br 78 (pk 6 10 0x3ec42d4312f21ead8939d64fc49d5f0cd2be28a97b420960964bcb319a2161669398643d6b0ef16b43c7585152f3ecb710b12704128a9790b334a5) (br 82 (pk 7 14 0x33ceb12f63442c66a965441feaf85fa160b70647285999a97a8a18d1d65156b2be1d6bba7e12f33c06450d0b0fb1ca33485a5ea2885aa255c1e44bccd52c286008794fdb1000a5e52ca193f09394655d0b226688759132a215f4fc44cd71e47d15b2ee5143353f18d2b67583acc69fea18518eb2ce5150b18d44d41) (pk 8 16 0x1454fcaf8b3a5e06a858b5a1e23649c3ed2f17e31e4bc938b3186578054eb2be4bc8787791f226a08af812ebb9f69791f51444d510eb4fcb715f1451862fd0b22643c9310f0b703524cb307f2163ac8794e27e286216c588590693946b58bb93f0353ac1d69f83da5e13ea19667f99a25e1fe0b63ad1357c6340f402a1fb62f28d8bda156ea9dd59449cb29775ac5ac42db12ea3ca754eeaca6680de5ad2722661824c491fe44ccd52c0b7075430eb0bb3fd7316524e8591f0b352c7156b0d8bca2289380c8b5a4e858bb9a14bc8fb9aa287582ad7706d5149796b3ec0de36a160da19e5acfb042b9a859a61d61268597e10a3ac3ac7d3353f07da8652caf822a1647c898c9ad628ae2aa227e44c8789f91f226498008c5ace156bbad60cf124ff0a292f1730ab50cff33c16e24a262164bc8997e4289f861a5e27e5ad0b23e44ccd504ad))) (br 141 (pk 5 7 0xfb19e2d64eca09ae1771570b333ccd5052f05d8c7987335412d6878eb) (br 135 (pk 5 10 0x48c6980bc0bd4114e698c32465accd061943504b593a0cf50433d430c79a62ed5b1435acad) (br 151 (pk 8 14 0x14e2b45188f01a8de48cc317b0598bb5dd4508f1469f9572465f8ad848aee15ea093b2ae14e0ee5d89717b2bc59a8a5b83c8a194e30ca08ab85285996ea29f667853821d4b6146795b05296b29d3f13f59c2828597115b63d5715748ce30a29764ec4ed5718552c9185292316e2861c6a2842b06c3b9a0de48c56cb72ce6185d8b31462eec780655727e5ba82778bb85acb35142cd3f1850fb4fc4fd574ec5144fd5738c6154b0b350c1669f94b2ae919fe24e0fb28d5716b18635c344c295b39c334529dea58528619de35c23d771a22d667a8a176186778e710b33d430d72ee55ca59433fce5) (br 91 (pk 8 12 0x27e1f64590a162256a094a25649cad04913e0e645855cfb073504a5012445214ad2fc09d8de9393a24e568919de6180bcae895a822ae4ac56d272867d90a03e27e50c42a4e48c05e429f6688a092b0c79229386780ca4e7d8504771f65995a141157574e70eb48c02a738b8aba93855c7353b2d6939f64e9a630e276ae89daae19eaf84ecc318b2beb589daba93831a462461715945dc2feadb5a5953b0bbb42342b58c5ae20d15dd65515273ec166a28a29654ec14657d43083177734afa8ab587d92b61c14e3ea7e25650c9d971574032c98bfb0a4fc15c418af2be5bd2b1931d6166bba86a09fe15d0c9aae2ce684eb3ed3b13b4fc30c05e75a764fd233bccd) (pk 7 11 0x7588592355c55c7d9ce27e48cef0a70b33ac5ace71653bd270e50871666987d9650b15ac55d41334ff0eb19a1861935dcd339c1868585d99e4fc335413bc1ce1b31bcfb5941ceb2ad6938b58a09661f61d6a099e07b5ac3ed65165504cd3fc1a69d8b89651fe66864d7733e2ca6699e19a33c7d08a0cf4d47fb0e0ff34c2fc4eca19fe6682494333c124698cf42d4155cad)))))) (br 186 (pk 8 14 0xef0eb49c5ec75a6e43c42d5d62c4d449c759335ac49d2315b31a16e99abeca834d3524631a4cd5f5dc4bcbb8cb96b17733ceb09b9d642c999be43d47097b1644c34c3354724646d7752c216a191f0b3286b5a8a26652c57459d4b16767c50cb3b16d8851d43068ab64bc51cdf21ebb8c99772460eb1bea3831a46ad8919475ac87b16e6b3a1ab3ac8784dceb366b28939650859beb390f51c5dc2cc19aa39d628e91a86ae8998bdaee28675893a462ee48c8dacea5b520ad49c49c5acaf93a61829c678599ce9392334c1772dcfb0c798648ca386793f3ec7190b5accd0b58fa2b45f84e92334c2d6e299aab8064a59860fa52cab9ce17313f56ceb15b52d5f0cd51c55c5dca58f639c4dc5f8cd51cfb2661675142ce61a9651c27c5dcb3986ad82ed6b2745c45cd470fe2b651850d5f00c95aadb9a16751db13350b37d31) (br 206 (pk 8 17 0xbb8989fe19e8582bcbbaae57c2aebbab618355d674bc87857d4716b1575dcb3a5e2ae59cff23e6f87f80927d96b4dc5ad27266ad8db93359c16ea08bbb1a2d699abe2ce52c64c51a861a22ee67d672d656d330c6abe2be999fe2ce2be56d47286938ad8a5ad6286afa6e6f8cf89b9271271c6c6815ccd5ec7c59f266ad819d3359c296668df266afa5e09d37d0f0eb21604949c6fd772467d8dbad62ee34d330612d64cc450d316b0df34d330ff67c1fd715735dd410df21e34a939a21c733edb9330d123e4ac75d735ddb155d710e295a344d8afa19a1332146f90f0851bea58124cd12f26668b7a6a44cc858978a39bea582ae0aa8e31aa5bca10a25ea5bfad8ae2b6856d3b0ef19e14633cff50c50c2753309d5dc4ccff37c48c95895a4e4dc33428c99ada29634c4dceb0d34cd8b0e70af30d2750c39433c851a22962b69389390b186a1861a6e668004d31771271748599a09249cc3274df5c55d) (br 86 (br 184 (pk 7 12 0xb5aae286f286f434d2b55da502490a0b61f66f81bc6d1475150b1841fe28e858c2ca839c610fb5044dc5dc73a56abbfae28ca9371332a21ceafa860e750cff0df0e765437d8b1433fd6b09997757c4ccc5ab69785dd5f2864dca894b46c4cc9893517b26657c8454115b51d957b437c51c19ea1a4e62d6b236d8b9a0020eb1255f1335445449b97d52c4cca88be93357c6dd6550c061a66a1abe504504afa968d80055f4bda9) (pk 8 15 0x2b62be8591f0bbab6122b385dd5b2be59cdf21e9786698718b56c4c4c395b4ec7b4778ff1c60a26fa5e0d362c9da1647d570b5a3e0a2122668eb1beaf94b0cd176aba3640215b2d64ec9895f73455caf9676d5c5093abe11f5051b09d91371557614715355443165cceb27e2ae46c9790f18b6cc46c8796e51c1856b56c4fcab9431434bc55d1b6d40025585cc914bc5cd1b6a44bc8d9b11b11b466b0a16749cab837c77aee3ac62c5ad7742d4306faee9b8b5a361b72ac8db526155159455c8d88d8c3aaed887d9430fa0df5cdb14c57d)) (pk 8 15 0x6988587fa826689398628a5f44cc5b57d5443fcbeaba2ba5f447c28466a161fe47ded5b430c50d0b7357106b8c32742165f94a3348fa826f843cd10df29437c34c878df54411f30dcd2aeb885dcd35749d0ff1de37c37cc312b5048f99a5b82955127623ea0a3616755c735710858c202a7b4cd5b52f1b12ba0fab88b3aca1625956d1651a92daae850a822da528e50ef0ff5041fea08fb2bc0547f8a09de2ca7d96e6682dd8f0a0b1e6684fcb724e39c9d34c28ca08e31ce42cd150c2667f9272be14228234c6b8cd3fc9384c56b0d150cab95b42d71099aee2b6266bb8669fea0849dcd12750cadae2ae866899850a16b8ada0ab176a18b9a1614120cfb0732fc5ccb6885a864dccd1a2b29be2462eead838d5f6a433c669711c6b28a189199a19e6fada978d29a91410bf37d5d05f9be4dd5146c85)))))) (br 88 (br 152 (pk 7 11 0x918e30ad82a3ec5d43ed713baab89d9ee5b89b8ab9f630c1e47d87d90a3e9e61e66154107d0fb216e08b5b426140fa7dae20727057d1572e2a095a28e4dc19aba90a0390040727393d2824895a5e8248698cd2ae11ab59852b4e5) (br 160 (pk 7 11 0x2f442c38c3fc4d69428a1fe519c6143694eb674cd06bac21f446ca519e2c25e8529a214646c44d712ca22615f35c42d3f3ac4bc6953b3dc34a599feb099a11b1eeb08799a2a290a05f9a64890f04fd3b34cf10699d60c697871842d3f3ac8999e13e2c25984f8b350c3acd31c67f90f334ad) (br 176 (pk 8 14 0x10a2d4468429e2085064d10d298607249d3f0d34f430cf11a53949a92202a5ac9796515f44c57c2cd6b2cac585ade51a1734e28799a2bb8b5897b160f3685770f324e6885baba9f8248aba5e0f31f497b162d689a9604d3ac5fdbf075bca02af0ad668c4bc754fb0d70fb56dad734aea7603a52c195b11a21a57144ed775745abba6686895d07b871a5e2165dcf34fc2f6668bda4ea1bca1e500abca9d8794b75dc38d2f4fc02ab588599b35ebb97550c4bcbaa96d88758799a619b08438c2cd4b2aed899a286788166a1b6272835c8500a9e6668e53456510b34224e02ad080a92f634858c3bdad8897a96b8822c3e9e29aada2b612f5ac2c91f29c618f0810b5a10ab889f95b16b785c51f16847d03d34a362b8838cd8bcad08598bbb42eeada31e362f28a1ae25a84bd1b0979c628cf704914b3dc124d309d9ee2ca9f92f334f3344124a58a5a161a15b51b0d0892518ad39545) (pk 7 13 0xb58d151414a7281c9e25142b69b87594349c89829d575dca299a568429352bad88c794709b9f6bb85a80211e4eb1c63e99a28e78b2a19aa2aea0e50e53d0f11a21a266b3a26a12759442d450eb2462cc938b3a16a3933143575e509789a94326685aae286b295d1432164bd4b7b44bdfd0cd0a38f7334b70429ca0d138c50db13352f0d899a798f16756d)))) (br 160 (br 94 (pk 7 14 0xbb8c297111b595a91c165446ca50e0aca5c446d513345c44bd651653348508999e2014ec1050b2266990f2b41654fcef21e0bf51ca5855a7e75855ccd352234235654ed2512f07b869b4a48a7642c42c63c8583ea7e4d5a93ac16e9d94a25e8981e62dc2dcf709f9de97af620163cb2aae2fe16e7d9d69d83ac5acf34eca182ccef1e697aee0b74bd1301d2861e50bf9d6b5b4a5953b05ba76594a18b2a5ebb859a26ee99ab08568aba4a5c531) (br 104 (pk 8 14 0x7987ba7644c35c1ce3dd3b17744da92d43ec1f53b2343c446cb502137ca510f0b755cc282a8a71ae3dd3b0f711b37c0ee5b9e62ae7daee23601d2dcbb9e61867190f1ee2e85dda5294cd0450f71d737c07e37cb73cc3cc6f9561ee37ccf2d414671827cf71a527e5b9e611b0c44f85b96a6f99a21e23e6f91a16e2ee4fcdf2954501547bac29d8b0a260df17446c7b8df584cd151113584a502dd130d73dd615148510f10f1f616e7999a0aa0d3244b50f123438c2dcf71613cccd0cd1ee19ac294a9d835cb70f723e6f825c353cd4567450c06a5b9e60a74bc2d4529ce30a234f74ed25) (br 120 (pk 7 11 0x9991309d96e13b244e71861f430cef2266982c285897a26529be1a615f42cdf2ae9885b9510f328e1613ccf74ac1d69f84f93b0a72dd57157262a184fcbf3cc67a161c656c705650ef14b0633dcc31e6bba5e0a72dc2dd2f44ccd) (br 176 (br 82 (pk 7 13 0x2562f6a18ab9430b705156ceb62c2dc3ed970c58e36ad2f2964ac42c95ab6a282ae5684d946718c29de1462dcad9d69d8aba2625e1863ad3b1934ac898758ef1bead86fade422cbaee2ee18b5ecbb9cd7f444ded3ca13aeab422762b6759130eb5dcb89a10eb25646d0082e9130ef5dda161442c062f29fe25e4ad7167455) (br 46 (pk 7 10 0x27e0327b8ef13f2867f82dd7f4bc878a312b16b16e9789f96b3fc8790e14e2fe3422fead93f2dcef1ae8588d82890b4fc6aca19fe0930eb2dd3b1435dc52ca19fe7780a285a7e4bc7789f81f9665dca19fe7986b8aba5e44c27cff38c55) (pk 8 16 0x28c29c931de6843cc6b88f9131de6f96e1be28c0847796e2683bc6313e13f2dc6ba1612f27c2dca317729cdf1945687b8df21e27c1be1f8d725e47cb72742dccb80ae5baf69f8b586f8678b70b761d3f42c38ca58f34bc3dc7fa5647d4510b1672867592b13f13f55c759fe43d8b0b70b735c3fc619c627e2dead89b1a1614ef1572ce3bc6b86b8ff5fceb0c30ef2dcf74ec21e6f8eb2ae35c0ee43cdf1573acb744c50c3dd3b1d619e95833ceb44c44cf31433fc1ee758899be13a26cf30df43d6b5dda513f2561ae27c6182d4ef0d73acb74ec21e55ddd1577351311b0773cc2ec879de226758c992b3ec3ac87ad6bb828c4996a286538bb0138eb4ec978b5a8647c9596e14e61879453a7652c9594321e4f9fe2a85c5cd12b7548985ed776a475))) (br 174 (pk 6 9 0x10b1248f842c5d23e6f847ccf1b109b2dc1fec5ad62eceb0ef4ed430ff1f65cc85828c679d6a185ad432166f90a23e2151b) (br 194 (pk 8 15 0x7f91f59442c8991f55c23e2aace23659d511311d60eb4fcdf236226ab889a5e2ae3acef0abae67f91f0d323e1d6778718ef21c4c42fc679c625e55cef14b3ad0b0e443c758aba622ae8985dd5b21f00b4a2162ae8daa2568319973061fe6f92f23e1315dc8faae2e628e2957756c3dc52caba622f6bb83dd3b0b762c80d7723e2488f9feb588f92f11f55c5ddc559d9d0ad94a15e685d50bb95b655cd0adb2af087f97712f5945dd5b0513c2b5c020ef6ec1557b0ef2dc3bc978cf0b755d0b0e460cb585dd5b087b16b5c022d6d0b4a54525) (pk 8 13 0x5ac4c45acf357cb39570bb1573ec79a5e2be65cff0af9fe9584bcadb9a6c5951fd11314750ccb815ae2a8651497aced484c5a9195089b2aad931844fe844cad262f6b9a2ce2562f6af9574c43fc57d7b2aebbb3a2625dc5dd671312eead92b495a50eb0d33fc5151b0eb2ee92aa22ee65c5dc1fceb59c4ac1453b0df5dc87ab62b65dc7590f62c6c4d08eeb161c87f9775443ac775772e60bd9fea1879a5647c17452cbdaee9791b6c42865989f9d60eb50c9590f5dc2cc3ad7762d256a437c9791b0ff1d6a1889aae47c3adb170565))))))) (br 208 (br 152 (pk 7 12 0x5682e6af9be3ec66c619775ac0de2ee5ba1630c145232d5750f31be1beb5b621f113e48cb597756c51cbb8df0773dc3ad270f716b49cbbab6b687b9275c5250f3079986ba83dc93ada24eada4a0df32a27eb594726eba95a78849c7d9a609f9a6ba9b13cc4f4ad034d275b4b8a4a2da6c41771fc52d275b4b8a4a6697a2d66c4e5) (br 176 (br 162 (pk 7 12 0xca248f88ba2d6d881896a16b0545fcc38188e35ac850054df1440545929438c24ec5895aee61df10e379437dd51f5a502dc7d0f36c5e50cd8a204297857d9b17f4bc4bd7768c5fc42c024df5ddb17756d046c51b9a7544694a0c32eee6843cc32eef2857d2f234b519a010ad6335e55b4e50f30af3dc0aa9f8558cf0cf2dd2f0f31bebb90f2d4794ea9dd0f33bab699a0215b4e509796a0233ec10ab696a6f814d6d334ea8e52941f66f90f234d1) (br 102 (pk 8 14 0xc9aee0bab5bca1a2ea8f6aea574594b592f22630e57449d6b62c5ac33cb5b9a345776945dcbd8bdad62f6d695d7741be376bd897ad6f2897bbab68a190b2be4bc366c585ccdf57c3bc124df4bd2715f2d6cf85ac929d63bc6f8494313fc6b5a55941f632e2b47d9d632ebd90f6941de5b80496b1a22d4f30d142c6f85aa5e2aaee2f65dc56d2f071a5e42d6b1c31c32f69790b7756d4fc35c3fd651434bc48cb58b5a4a13e3bc1667798697830ca30c33acdf49c57c1869396b1feb295d67c8989282aaca1863cc858df4bcfe8b282ea5e3169289f9271be1ae7f8f707194a97ad6f289f8ff0df4bcafbbab6a9603e82a1ee61871a5e1d67d82dc938b793e42db31271eead871a5e9280aabad283460d16a4945dc9784d96b495a50bd9b11ab24eb5bcab28c2aba2a86cc2d52f2b6127594bb92f5ac49c1752f00950db179415b4957733612526d0b0ef346286d896b4bddd5b53b) (pk 8 14 0x24a06235c859252140049a96a46c10a189a206210b49c9d9a2788938eb16a34a9e86891b4ece516b13d5dc9391b17707592ab5b4a12752d251434d444cf111b39416e9f824885a4a3952704944cd12445d40baa186b92752c9f87d54b1f54ecf71be5281745502d1b46f91a2960770a528cf74ec38d232265a82ee918f33fc34a929d642c16a56c3fc7bad6f2834dd72fe42db14ec3ac15b3ad3f4952716f08549c3dcf352c2d66985b9d62d63ad2750c8d97a25e44c46d3b3956d))) (pk 7 16 0x845451432962ee51ca599a4d4a295a28a02ea8666abad882aa7a5d417b51c154a1a4e6680ff5ec65ceb50cad8adbe266aca31651d5d4943ca6694704280a83fa5e0aa51cdf14724e85895aee66837ccd2d42cc8591b2f5e50f70cd51c938a38b9a4e6f91b0b50772163166f9733352f7b449cbbbfaa595d05d5143ca66866a8e286ad95d4956d))) (br 94 (pk 8 15 0x5ac34cad0799253ac3fca38baa6e2c29296a43da909395a26651c938a3a6e7591b0209a69293d08f0e34949d0d49d65ab2a19e2ee3ecd705b90a0cf2bc5ac852b416e9194b584545253ac15a274929d693842a365282294325e51c51d0b23628e1d69984ccb750c50d2718d2669790a35212f50c50de531a7f47948da96d8ac20c20eb215471652155443ad330eb51c594a3bcad8842b5292ada0fa4cc6992515715a4696d4c46a42dc51cabaee0423ac845373e20f33ad4765450c51ca59d6d4aea2ee44c5dd5707d8925aceb1572263ad4b5845dc24e75ab658479450d272eeaba4a25e65c26c8597b16b3ad473526f425e3cd652963c63ad470ab9e638c759970cb9d61e6a596b1c742d477945dc85b7a085a4aa3bfad8ada1e646c5dc899b10bae696d042dad5dc1849bb161a934a7595749cb2868db15b525544cd) (br 104 (pk 8 13 0xa382a92f52cde9950df1f648ca517b15b52c52c3954742c1a679a4608d3dc2352f12f494c35b437c1556d0df21ece86f90f0ad9bea593d5845b42161695b37c4acf1494146619230e53eca549c28e2969b9e60c30e4529f60b61e6ab92b3dc1ec4f8b71a60727d90b37c2a27b80e4529f642cdf49c38c7997732e54452ca89476a43cc6f9971275443cc3cc6f90b5dd4712f06b9c625e79a46f680e5477f5b110b296545bd5b4cd061ab60b755d771a514b6c44f561295131511930a55ddc51b112721ee68b5b260b724e7d92b12b3cd7758419e578555d545) (br 120 (pk 7 12 0x6c52711321444d6111328452cae9cd1a92d64285ad8b15d5dcca86194b2bad4aea0c31545ad4b2ae5759d14b05d794de9fd33ab682e8eb19761cb595d0b2bcab68ba8f2aca5acae8f2adaa5ac22ee02f3ad472ae07f51d2b1ad32e5ac0a327c5f8b73ad4749c5ac7b833d773cd370cf24e97a4a668698af8d32261be39c6556b1a6939471f444c2c293846a96544c32945ec92875ad626e5dd5710b16b3acbba8e12749551334ad) (br 102 (br 182 (pk 7 12 0x5ac6186f977186ae8b599758451c0e4a1b6e2bd2515f29651c48d516a41676cd0b2ee05ba4685895aeea386cc7fa862869782aa962969183ad251bea3aca28e5dd97091aca1232ec8996b544246b2a9619748d477b5b114b2160614bc859be0492d56b18610b2eea3aba0392140e5516c5bd) (br 168 (pk 7 12 0x1432d628619ebba162ee918bba261e55740722e82e91b59d650f32d624e28ebba16146918859372360febb83fd432164dca3885aeea28bae6b622161f61f5a90b510b5dcf28b5bfa0b542c4dc8dbfa7941d577715452fa594ad18f28e1d6918759233fc3fc859672b65dc1fea1aba0ff50d6562c51c3bc62ceb2f6bba6e21603951da517317e3ec8596b6b41f662c85bca7b56549d25) (br 42 (pk 8 17 0x57c9f14b3fc9790b05ba1605a79ad62ee7d8af95b30c294b586f8ba30c61067aee1be618bba5e5a842c9593e286918ff075a866189baeeae85ad4b08533e256bbaae1be13728e65d8b50c8daba12b55c59d4b05d296286a3abaf29951470392f610aa5859c5d51de5595b111328e16aa582150b02e85b9be85a8e52c7d8a39e62ae978a58eb0fb3cd232262163cc50d9514362d6b05d30dcd1271670eb5dc59d4b16724e52d476a42baa196b03944dcd6c5751230b5b4a0baae96579417444d652ead8828c5acdf49c1d691aee44c5dcff73442c978c9ad6146918f32262ca7fa96b08b587595d6a465cae841aca2caf6b620ff57448d577345dc9190b085aee6f8958c595b32e7c43fc91b9abb865c9f42c6c4f6aca7586c5653cd4707586fab655dcd4dd25) (pk 8 17 0x2dc27c44cb757c3bd232d63fc585651c31fe518989270bb246bb8ff226ab84bd252d65957b11b0cf2ca758b2af61653ac79931226aba6e24e1e6bd86f837d5b49442cf33ac59427d7712f38c38d2b0eb42c24cf32d6568494792d62d6af8759573bc1bc57d731932ce859be1d67b837d773ccb751c37e759770eb2cc8986f95761c46d5d2d65ed4b0bb2d62ee56cb2af60491263fc9196b3ac28c5acf35ed4b30c33c7f9131435dc16ebba6216e38d250570e2b5214e56dcd5d455c7997e1e65d8ab95b0e696ea1a4a15728e57d0b0b75dcb295a758af93115f2b6e68fe87db9a5ad7533a2b692af615ea58798928ad04952ceb30c390a1a5e30caf837d572f6bb8428a32f6988899775846a49884dc7f9d63ecb5b3a17737ca5ac2e68d4b2a528af9109ab2865fc71d9773413e4bd5f39a655a90bbbe20fae69e558545)))) (pk 8 13 0x28e0aaab8a3aa20022622be7f85da4e6f846946ce88d8a30a333c30cab9be2b657d3d1ad03da3628c6fb9a1bee2a8a2362daad8eb52d610679761768d84f51b2fc5dc89a6642816b30cdf0c329697ada18637d310a2abe5b45dc5dd6d4bc8fac25a81bcb5085a862169791b0559be46cbf214a10b2a8618697869a6654455cad94712f4f5bd2261d65947b40055b7347155728eca849cb59d627a8980e4df2fc032a581847d075832a5b4a618a59610c32c29391a0c349d512941be21875a9619e57c9e885aa2635e50cf18621617ea396b545cd3e214b71561514266a186fa8e1a633c8d07199e1ce69aae1f62356b4c4ad)))))))))) (br 152 (br 112 (pk 7 11 0x42c4cd7d0850a11e5650492663ac1e4afa9610b59c1fe7581fcc54cc4cd0b57c3ec85aca6faea1ce30ca0965034aca6f8a986f842d5f3145daea12703d37cc55947950c2b4216d68938c759479494216c2965163062a4eb29d616735ac681bd27595431472be0855fd6537d51) (br 111 (pk 8 13 0x26628614303529da542c186a1a4eb2829d275f41ce9381aa16275751470798f27458531a595510bfae62a6b78bbb5a0ff5cd8d1ad17303bd3368d7f2de52b0a24ebe87d8ff1670ff14749c85abe0f3216afb8a28ecab4a5f575061a861432dcfb1b62a630c06e5bdaf14ea1a161a351c2dc5fd474fc36ea193f0bb54d373cc51c3ecc7833afe858bfaa62a69b814ea196e2e664ca197f51c5fc26d4363da503d26e28a938c754485594c1023d5f14a644a1aa25a876cbe885ace5bc790bbb5649cc1075a4e16a85879a6613613e7785094327e0c74cd4b3fc2ced5a1621693982af87395304ab6235d0b14705b50c16d5310b28654d27305650b383278459c9facaa085d8bb97349c50c998a1b5ac88a1b1a0e750d65544c5) (br 96 (pk 7 11 0x57c9384fa8e5140796b54724e57d510ef04f97a30d2759449c91878ade57c18e2fe758bb48c51c49ceb42c3bca993b27e7daca15f49451c8593a21662aea2a6326a392319357ca28afafa19329c3ad4f1c34dc9faca03a59442c9d0c729662aea799ae2a25f4b28594f107daca5f5371fea181f6c2a8e4dc48d4f0bb3fcaf84dceb5952506514f32a4e89294f14f594c55d4db) (pk 8 15 0x519330e749c50d670e70d73dd6f0f31473ac31cbb48c50c738d724e1ce286d592719675827442c733cc6598e1223c2758489ae5a8778db0f339c1227386ba160e653dab24e758f2af83c89709749415aa197524a7b875875953216928859ae32d2706d922b78758a18245431e5252ec0f224ea793f494c75941ae48818e73a4a2163c8958488bf9eea1b62b2a8207357c6352505ab8a13a6b58d50c1e49385cc5cd533ac63923495655445945957518e1ce59442d410a78aa29e6293d28210ab298e1b65d824e3aac99aeb286baea2825947398e928af893aca14177cdb50c9115f0af922759650639222d45bc91b220eb144738918e7215654941fec696550d512f41767b89b9e626e5f89b89b9b654439c9992324e9298e24642c2ec639ce2667b8af95328e2a673a4e658658db0ef1960aabe95150c32a6d851d8732d752f4f1)))) (br 168 (br 178 (br 146 (pk 7 12 0x31c7b82a8a19ee93856a1643c31d2334443c0fa9198e1ae43c6392324424e6b9d65e83c8c7b26176918fa86acc9b1e939d66282f5470a348c43cdb1e20a1aba64c52caea163ed4718f2baa786da6e21654c65a4e759820ab49c488c518e43ce1) (pk 8 13 0x17b1de18632c77a4e24e12a599453dc8781de61a4e43d230489861b6708a29962f463c9198a7584484490b0618fea1aee166628154c53ac4dd8537c25c514df0b331c918638c29d65e84898a798758a98b3843a9ec298a1d65ea361f63dc2dc37c7db1e9391b09129e46c6390f0df11b53db310b0df46c879b629ec7aee1b61f618ec78db29e728a79e236636cbd0358f24ecc53ac1de3ac7897a24e1f6638bb21e628879a291ac21f61f6758658919ca778369450cb3ac13cef49c3ac3ad4526e2da1f6a2a4e6f86fa1e18f1433ad271de36285865a3e4ec2da514df51d7f0c9a1650c28abfa6e48cf30b6a865141b67da761453ec216a294329654cdf13b2a63620d27d94f63ceb05d3bd2721e0d731c87877a4e1f61ae49d4f3ad23584c1)) (br 194 (pk 8 14 0x3ed4f14f26eb789b93558c1fe7589ba6a5044dc85abe28211a5edad51c91ae61ee60c53d412a6b68a38758ff4cc3fd3b1411270ff4cc858b537c78a6a16f31c4dc1cd0b3ac31cbb18a18e2765d9a21a235cf10fb1d61d6296afa4e14b5b45b4eb24e85853c691e2394688ff4ccdf7143ac998afa6e2969d8bb0a79e2688688cd94a0c359c3fd3754c61d5f0eb09351cafa160d257d2737cc15fc2fe9b893aa63ae54cbf853ceb49d5f06d8df5dc1fd5f5051b16f2e636c49d5310b24eaf849cd72be1de18e7f8fb36cc10c124e78851d3321649cd114b2be708638938c704d294d10939d6608529e214a304b51c2d6854c31ca99fe3ec51c9ba161ae9395f3043ac42c93abe5e8939c2e882963cada2e675a8212229e51c5bcc7384788d148d25) (br 198 (pk 8 13 0x19354c1fe75872a4e43d230529b624e628a992738428454ca51fe7283fc4f305770eb060b1e9d8c9aa67983fc93aee1e6c99be0c9ae61feeeafe14a384728395430df3dd330f74ed770bf9fea791f0bd3cd4107d87da66bb90b1e69a854d2715f4ec24ea986fabe2bea7b261fe276af8af98353c9380a8a794a31ce121e918b98c1a7617368d5f23e0f74ed4f6b56110f0ff21e49caf85aa462962ee7f8bba9e49c294c721e7082e9e21b66dc32d830eb1fe4dc87aa61e2af982e883fceb0c549c8784ccf124eaf9416b525) (br 182 (br 160 (pk 7 13 0x778ff16a1767085d8529221965a98a1ee6890f1ab21e0b53fd430c526642d930e13acdf1331f5314f317b23e8d8528528ff1bd37c87a860d72451b18a14a1aede97a14234a528df395b10851d646c3fc314eb3cded075a1643d25) (br 232 (pk 7 15 0x3959328646c9990f24e2964cc87927236ae96714b5ec59ca78ff24ec1843d2514f3cc1fe7590f50d8f17713328659c93b261be236b38f71fe1be3fd2760c21e23887a4a3cd8f54c60cc78758c7a4e3dd770eb1eea78cb8c7a9e1eebb8e73cc1967283dcdb2f43fcd99871ee62893982a191b4ec3fc878639ae14a7586b96a1ee49c8783d9d662831ca53843ac8783c98a1d637cc150d47) (pk 8 15 0x23e0f63c46396f21ea7877a960fb53cf30eb2de43d610789ca1ca7f8728d149d432361d631ea78708e53fc93b062f62de6ac7daee0d5b46322bdaeeb082bd772f6a1842d7b5fc5858309398229ebd83acaf3cc2ac7f875a4ea1b1e46d3b17714b49c878758ff24e43d250999ee798518e71673ac7b8758e53fc1ed2721ea1887a3611b47cb08314b503fa96d890f266bb89389991b2945145296a0fe304c53ac0c359c77a661fea192764cdf54c5ec528858139273ac7b9ae1d62f4db0b50eb21e629ce34408f0f252a1618a574eb21e708609e218e3c442ceb0f11d6919e60a54cca9868d3319f6d442d535dcdf0c51b61a27890f13337c31e49cae8c39be628938f12f4eb50d47))) (pk 8 15 0x53c9391b1e2356346939d61d6296858a78ff24e216708939e22ee75a461d68dabe09175c11d9f049caf5dd8f0c7aeebf86095f0919d631e9386287597a7b91b5ddd14ec5dcaf8bbac610a15a708d10d13c523075a4e8585e97f1773853b4d45bcc986f87fae6759130d72269e88d8939d604359d935142ce7f8d290f38409f50d673ac5cca1a4e32626e79a8aa3861c708d150c2eea1ade46c3043ed775853b0eb24e1ca7f90f1432de7989d875a4e54c87ac21de1c27fa4a46d230e1236143385bd055a86528a987fa861bec98289a53ac9d9451733cc8db8a0df3ac8dbda1d647d255045dcb98f3091b4a16e9dac29a89d8779375cc214b38a0893a8eb9864d733ac61c3956f5dd4316f46c4f4276579375cc5051b7b42ec7892721e28e3ac24e60b26b98688c12a63856f0eb5052509eaee21ebd8eb3262de1a21d67daee9d89391f4d5616b591))))) (br 160 (br 120 (pk 7 13 0x1542ec8d0b71769f86d9432940f7235650a56152f07ba869980aa9d88d49453d430cb0c301f2bd4339c26c619e69582949f92f4ed0b19f1ae2c297a2613627e858529be32c3dc5b4584f726637c858ef2954313f085b4a216c294a979ca2762be759450eb28a9f8799774bc8985993f25e44c3cc97a8ab2848b0a568084db13b42c2ee1ce598c33446d9e612e28e7599612e3dc25ccb0689ee5290b0b33bc54c659d6a191b0bb985344659134bcbd) (br 60 (pk 8 15 0x8f94f1fe085a7e47ca510b37c3bc8f996b08a28c290b31c614cb4bc37c2ca75996a186b86b86a05d0dc368a5842ca531c87a5e14b2945da8629654d1b6c426c3ac879961362ccc7065b4a43c7d13f38a6346505398e1a832ca51b5610c759446d5d10b05da9621663a5e46d8538442c9f87bb2643c4fd2f1c550c8d846ded11b3db069d1167236e2b621661f6bb91f0b725e3fc0657321ec6842ceb60c43c8589f90b1ac195a3295610758a221e12e6b80c94f0b74fc859d60db064a5a26d8aca574074859331651ae4ec1d648a9e798858f314b3843cd4f0e74ed2f0979be8db0a6289294318e3948d856aca0f33dc7291b614d1) (br 216 (pk 8 15 0xbc5988598e43c3acf32366b80c8eb32c6f47991b36c5dc7591b17731a06a5298e32c14a489b6b084890f18e216196a191b3ac16e6ba7e21e44aca1ae296a79650bd8355946583cc9131d2f236c282055d08dbea2a86b8eb0f325e44d852741b67b90f1d618636c798eb236b2836d2b2662ca59d2f236c29220f71fe43d430b09ee39d2f0d72cec291b12f00c89a10b3ac550cab093a5298a09d4bc9990b0bf4fc1ce3687f92b26651ccb17e4fceb12f46c8789798e14a0bb3bc7fa860b3a169798e286878528eb46c9106fa5e1224bd1b614e1024a862c6092a7a5e0356941b4b519313d694208ad295610508da06a9faca57442c1252f614e5) (br 72 (pk 8 19 0xa55b4c305da7e1862eca54ec30cff1e10fb584db05394a2ec3ed251e66b8a386752b39c3dcd719353c1b65b85baca1b6c1ac202f4fca996329e3c2a39610859ceb2a4a1c539c59d610515946855d50ceb06753f35c4fd6105128e53c4acff0ff2166ba4a1ce9798e43c8d830d250b313b4944bcf335c53c3ec859ae6390f05698a35c54ca78a39ae6141fc6baca929d61ee6d87b90f50c3ad1b11b0af9ce2966b9133ac3ac638398b711a6ba7eb097a1362c26b843c8d9ae1a8fa8eb13b18624a5b8959e650d6d2ba29ec283ade135c8d98a5a89582ccd717357cb284ba9e9787994f0f09e69d92b4942763cd3f5842cabb897966a1861831452a56738a79613ec8598e28687879a36688314a521651cc29652c23c2a18a38599ce3fc8596125e63875a3614a879c214a3dc9590b21e1ae4aceb10b0eb31c6ba7e14e35c8f858cd12cc12ea79670ad57d852ca21631d614bc0e73acad14a0f7784d150ce5) (pk 7 14 0xb30db3acc2837c8db0a4e89f8d704d9f642cdf21e31c898e106d21e31c7d1611676146395a6883446bac22161f52dd6103f4bc37c2c27f98e56a7e0e6759ca2165843ad432d435c6390f2260428a2022c1ac20c631c51cd70c79ae9f9135b4eb09d614bd))))) (br 96 (br 162 (pk 8 13 0x773561667286fa7e37e13ec19730cb3fd2723e03b684d2a260eb326d19670cb0e529c29d6750c8d8618df49c1caa1a7e85849cff0cb1ae6187f87f9d64fcfb12734435cdb4ec35c14b744ff2be17642ca5b1e10b63d3f19f1b7634b797507db06b6b426f835da11a142cf10c19630ff5ec8d13f31a176d0ada72a5e061a1e16749c3069392a13d2dc8d42cdf04a9be7984f4498cf89b2dcdf3ec04d1430a759d8f3429397f37c214fb0fb53ceb0858ba18637c952da0ba2dc8d39435ca791f36d65) (br 82 (pk 8 14 0x27e3aa6f89db8a5f4004978438db0b3b5664cb19be7f90f06da561de58c35cff48c8580086f9fe9791352c2a67584d8ef0014bcaf90b37c68a7e1630053d77439475877875abe42cdf097b0621e2be6fb1aa189298311f306fa8c19be12f7d58d53c1fe9f837c72b1aaf82d92f1bec1a9612f7749d8a78a5abe1861ae85a76f6b4217b52c9f8b797b4ec35c0d57b54c48c9d8a998352db17145dca786fa5e27627653d237857d5b425e6b877a7e1f6a78a79b643c2be4ec7d87daa642d4b13f2765d9d610e0be4fd530d70a19d6a9a163561fd2f21e6f98a29616e9f8b68619fe2968984ea9e4f55f0eb1ca37c2f47fa8653c35d3d5dc42c42d3f27a53c24642d3f16f53d7771432c46c7daee42c35cc34ec25e7f8af97737c6bcbd98d53c1de97a9618644d3d0c325e5dd3b5f5a5) (br 52 (pk 7 14 0x32e0fb3ad3f2261f63cc53ceb21e3780c81a96d2f426c65ceb21e4688596d63427ca598a14f2f42156d0eb2348787998ab2a4615d3149312325e0c357d4b21e7f8d28eb18abe818a91a9e0771361acc19d60eb50d0b3bc10e9d8b3a9631cff21e6d88987889193f31cf334452c9390f165306758858859d60824e86b98a4986190f15344cdb1770539d69f865ceb27e08550d8d54c6352f3fc24e7f92f5f4df) (br 72 (pk 8 16 0x7591327e53c2287590b0f40dc598bb041a7e759132140d64d842c9f1662eceb1e63fc8d057075872428878eb234b505d27417420ceb0cf86b3ac5d91a1e63688990a06b3acb50d426c0048996e3fc2167586b1764684693a3281f8bb216176758f305124cc5035ceb1f644d4f04794f1ac1347f177296859de2be50c9d9fe43cdb0639e6688af8c7861a1652d6510a86a68416e1ab8a34440a5b8db13f6842bb0a86daa6e297d194368498b72fa68424c5bb8a5aada0a20373fc411b627642dc52ca1f6688238d11b5a503788794b3fcd71b609b15c6506b96e43cd1234e5) (pk 8 17 0x57d4b0654ecb2893aa613b2964fc53cb714b42c899d62266390f35c58c49d4314353c27d4b22654c50c7d95f09b38a1fd533fcdf0b7226688919132ca0eea59431772ca9d8fb14f1fe43d5336c08a7589798e06a06a638ca0852dc85b1a1b68781991368431a1aaca5f40d444d5f21e06a5ec87aa6e29ca07b3ac54cdf21e0df635652fa0f61dc4fcc721e1b637c87aca5f43d06d8ff3ac54c9790b37c35075aea17525e43ded684ee97d2ca13f0d40d54f0db4ec87b8a3281766f9fe0ca37c52cc716e7589a6283acc50b721444c891962260893fcbeaa66f8449ca5a87f8a1b0e30eaf8a1891a9657c1ed5312359527077aca63849cff0af42c8982d94f2964fd2f06f14f2961fc17cb512f634ff09f9fee2aa612631e9390f594df14329e46c42c899be11353cc721e6d863860c9b3fc06a7f90f36c1ff0a81aa964fdc510b684855652fa13b3fce29a11e15f4b539441))))) (br 120 (pk 8 14 0x3065b839cb332c196166a99ce958599b616e54ca5873a7685865a4644c2767b837cb349c49c6fa1629e9782ed53057ada4bda110b4d53f12748c7d09f9ce31e12e32cb749c37c49cb30f31be9fa161e635d232340d44ec95a8a3dab6861891a9e4fc6c53b28ae2891891a862869d94b5f4d688597d35a635530bf05b37e21d3b0f74ac155232169a94a226186a19531274ec39d450b708596e5f54313b54c4ac8da9ebb89586f93b42d3f028b8a236d080a8da27e2369d97d694256a296d2fa2a94a7289189194349c36d4f2261b632d3b10b276a289189198d53c1f53d5f442c074eb1b618e1b636922b28a594f127226688899b613f3ac1a291a9e25e8994aee82486d8739273449113f0d11969392f5148d2b44bc4ac246a19de3dc9d9130972561de9191353cdb10b29e17e9f9230bf1ce97897854d7709b4fd3b3dc0de5990b2469391334434475859859a4e4bc918c70513ac7d32cbd) (br 240 (pk 8 17 0x30c9124e102a593b048a5650c57404d4f2da29ec18c68a7b06d68bd95d15d6ac0d58d5f53b12507f53d6515f0df53d353ac16e6d87585d8db52cc721e10f35cb548c57c9d8a7aca0a33cc7b9ae43c6b4af93514f594eb16d35a0923ad5f26a5a8af9be9f89186d86b9d6a786385d9ae3ad3f21e35a4d49d2941247f8249b61653acd707d32c24414465a4e24e7baa61d68d92f0bb48c2441d648a466383ac912d4245350eb19606a3ecdb50c4ecaf8faaca16548c7d8f70fb124d7079abe12335d6526a638758b735a4d44d4c72d53f2f45b4124a1abe54c9d8a1a6a21e4d4a50b2a562be7987d8f30d71e650d2f2be0da0b6b2a76286a99ee43c54c42c36aca28a249be0c73cc42cdf4d53f035c913cd23344122368af95329466c4bd8f11b12f6355f5b41d648b0615a52c694eb0b317642c4bcfb14537c4acc71ae9faca6b450ca595d5f4e5) (br 216 (br 178 (pk 8 16 0x1a8a79e628629ebb81a93b13b3cc6ba7e7b87ba1e1770fb15342d3f49c1e4859ae0194fd4537c1a2bb88590f10b31d3f07f18636c9f81a922759c209304937c26cd718e9f9771a50d9a7efa96e0d164c1c2738f717737c638eb1ae9f86891b53c4fd4563c29e1a9b631abe9ca0550d406a0c96d35c1fc53c9598e43ce10a186a1ce37d3f1a3246a79d61ce1e6a780ca1e06a36c6b9ee3467592262853da50c33ac33e428859ae09246cdb7d415489bba224bd) (br 190 (pk 6 11 0x6299f2fe53c4adaf26a31a9d8a985d98646c6380d46b18353c53cc73140d45d8db2f46890f0892d52314f13b6ad77) (br 154 (pk 7 13 0x12f10f50c9f86f90f54c28652b3a3364bda50df18e336c397f1435d45d51f0df10f50cbab06fa86f94327ee289f83e9be51465c50da528a032ba8bb92360df50f72243cc276489ee1b6878df294d10eb80f59f5d4e280659d245f510f1d635c43c6f89f9d63c8358068df1e59d13a5298a2d417631e93848b4a6b8d104936cbd) (pk 8 14 0x19710f24ec188788f92729ec1b1a57453d6d12719d63c3145e9fe0f2a58e196d2eaa79d61ee1fe7587b9a20c5674b697537c17a7f9e69f86187098a2f4064cb23643c3fc87868a961a243d4f60d2306b9a23847283954363c29ec18d123643d234bc53c9f8d7aa61d637c9f86fa9e306a9aea14a1fe758c996365cbd85b4df0913943ea1a86f94a68a7ece86f87d8eb10b3946fa7e246a7b4a27eaeaee0351e42fc8d9c23ea6343691b0972da7b9a234a5ea761d61a2798d2a9e24ea18b68a511b24e5e87b83e8a537cd11caa993d0ab0bb12752d2360c1f6d28b6aba2daa59ab27a2f6c1a76515c5)))) (br 60 (br 104 (pk 6 12 0xa58a1abe54c9d93511b0b3236bd8c721ebb83cd5f17b54c5ed3b21e1e654d8d1b309310b2dc79b1a3264ec0640653b635cd13b0f353dd521eb288593b17554dc50e11e69aa7e0f331d23) (br 114 (pk 6 10 0x27ef6857d876942dc97832c4154d8d1ed1d6635ad0b714b3ac89813a9e16e32d3b2a6e2875afa27614f6bd6511a568bb93b04127eb68b693b634ae846b5a2da575c518d5f4b5) (pk 8 14 0xb76cc7fa7e0aa12e9f8b71fe5989d89daee5f4a513b14f5dcdb04baee13a10e7fa7e6b84b8144db48c5946da962ca24657c3cd6535d3f31c49c6b8db43c43c2867f96621e5287f8fb2161fe518a99352d43fcafb1a24eb2a7e6f86d8ff1be09537d5f1a315f6353f0db246a786587f93f3eca7a762be54c57d4312753ca58d28cb97f6ad3b0a594f246bab06e283ed9d14f0ff17f6cd5314f57d8d6b437c54c93a9e246a58c694f4ed7d06b1be1b637d431874fc37d4f2fa4ed3513f1270db2fad2a9e24e5f4df594eb0c693f37c50c9fa1e1de3fc2965299675875842a4604b48d4b27a21648c48d352ca9f98e0d64ec2dd3f29e06a53dad13b7142940d54f5f49a96518d035a4e4fc859d66f8be8529654fc9a81aa9e6390f314e1))) (br 114 (pk 6 11 0x14308d9ae858979de25ed2861d0b236638538d72765b8088eb11a2fa59497b4a31cad0192ba24e3dca785291b57cb295364c695771a515363442d6510b1f6d09c54fcd111b1362b424e1a9ae31cb5) (br 112 (pk 7 13 0xa52b425d4f27e27e52ca78450aea764fcb286a29e0229f87a6286292330c0fb68c4ed2713f14a738ae9fe6285d891a4e39cc350c314a781aaba2141949f2dc4bd1b15f15f52c0452315f42c4f49f84f57748cb716f1d542c9e891a9653d2f236638919430bb4fd0f) (br 104 (pk 6 9 0x14517753c31452a7e638db13f12549c8592f39c8785bd4324e4eca9852b2625e342a587d8148aa4d5452cc3cc9795f26a1ce2de634874ec5d5534fcf7) (pk 8 16 0x2360b09f9436cc52c6cdab71452d7d54c256928a593f3eca78a79775744957d4ec4fca7aca1531fea187fa962ba9d8a19ab16e28d4f36c29449d0b24627e798ae96e6b8a1893aca29e1dc938bb93f3ed3b14327e9789faa60ff53c53cbb8fb4ecdb1272a61d6a5852a7e6b9ee1e62ba52d2324e29e97891a162be2caa792f39c48ca59b66386b8db43c4fca785d9fe30c9d8691a5714205ed1532765944eda12fa2a87f87a0f352c61d3f16e186a185ba9e7589f92f31c1044d891819a9642cf31251e62ccf704ba9615348d4f1530272ca91a7e18752ca79e630e246a796e7591b35c2ee9d8a19d631c5dc4d8d59533ac6381fcc748d4f2366d97a0468aa4d48d9ae16e46c6386a2961d6a189f850db306b5f4eb54c0bb14ceb13f1fe59a761e626a2dceb04548cd7314b5)))))))))))))

end Mirror279

open Mirror279

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl
  · exact close_prescribed hq (not_goal hs ha) part1
