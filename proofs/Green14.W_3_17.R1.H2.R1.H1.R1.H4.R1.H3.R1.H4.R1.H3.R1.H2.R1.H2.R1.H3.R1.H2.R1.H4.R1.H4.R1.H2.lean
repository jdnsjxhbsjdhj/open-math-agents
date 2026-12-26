import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1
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
private theorem part1 : ClosedState 135 279 (0x10000000040004100000000000000000000000000000000, 0x400010411000410011010400400000000000000000000) :=
  br 92 (br 127 (br 114 (br 146 (pk 7 11 0xd312726c064368bb5cc5b4aa93b0c721ea1a4602a5f4d69950ea11e39c4ba8ec28a186990a2a69395d4c42245dc9181fb0a2e81f8ad1421664a8b997708748c49d8521449093afa26e55cbb2aa368ae8ead88448629795cc1b4428938ea2b425d795dc724aa8aea7618ea1a460ad1766d8a398e315311e4634b790f17758c2fa9daba55581) (pk 8 15 0x2da5741b5890530cd1f627a42cc33ac30d230d34c45d18913d14607e4b8999a612e4cc7d98e266668ba5b845863a4601a34d310b700d4c5330892620a6b98715894f55d2143ac43d2301922c0ac759460ee1b49707f0aa83251c4b95d65c20c3383ac19296b5ae62de5dd3d31c2ba4d8519666d84a84d833b92296ec8ea0ee4298a4c831c8912e48c225b10c72647256303f01d4dc625635746c439d991b148d7d0c71320a27387390219a3c844aee0eb334970191021e531654ad08b03c8ba7d898a663326241e46c4fb1741d45f90a5b81b40910a25cbb92310e26e177262caaf23c8458fb0890f2175312eecc95a16632e5554309b15a6d8429ae0756644298a4caae0a721425c31c655332deaa836cd70995ccb38c9a6eab84b92352d0b05ec9730c1863f96621691a861761432ccc707501926448cad30d2709d8ba26442814cd709730d531530b34ec9baae5b80b40b4a7214214993152f)) (pk 8 16 0x3b22243ac2ae7596e1ee97b0a1f60b74aceb5d42567595a28634c678d712b1332e64f5550b755c1d420d5d32ceb2141663b87b87db0a34c3dccf36d250659d635c6983d0db08f3accd0b71a44a881075010a561d632cdb1ae18e73aea3c87d8574eb36c3ec30ca10e727c186d290b26ccb1b42566d83782cc6f3accb0d72dc29ce72143dc758950eb0f44b8958879b635c50c52cc715d1dc4b9ce0db3ad09214990519b618e73a5e262262638d30b32146b88789592331c4c4429a6738cd494c5)) (br 114 (br 141 (pk 0 0 0x0) (br 151 (pk 8 13 0xa3852cbf40c8783a83a98a1165684c89395a688bb0b308125c2cc1749729cc30bb1262c62ee9b8618b750c9714527a13250c972cc19a58d2506d0392da4b9863455b12518650c186a394b1814f430d432cd2331c24c4a85791e0e62bcb70492641cc9283a95e0ba5d85cd4b2aa998418a71e42aa51d332ac8503b8299231b44aa4a2644292e6ba161ae43c42c6d0c54ec42d6d0ad58c614a594327a072aa89e94b60451ca58bf5b42fd6348c23c3f8539462ec4cc2ec9914e30cf709d8a67d90f27a599b61ae3ec264448d113b08190a5b84c98a10a7eb0a598604c30c509730c5d8b30b336d3b0618fb1a259a4e58d5b04f57d0c31f63aa4e10a18abe88194309952c755b45f56348ce7) (br 126 (pk 7 10 0x758a39f6047a8e7d98e1f651cbf21e1633ec1fc4b8bf30c8f84b8fb13209b1b4c340c0b4c08a38c53ec2fa439860c7124628852652313d17d2b42043c80a90a0771b57d31430c5384da4669a7673859d431633ec296598a70208ad52cfb05994e16629cc71472967d98a15a28e538c70bb15a1b4579f66885b85b92e12e539869382dcb30b349414cfb09709729c614770a715e4d98a14b29cd339d0b) (br 133 (pk 8 17 0x2ce3ab121164a835d3b0a749c7589d92e2e82bd270d23c43ac510ba25c990d726e4ec850991b9214d11272765145ac2dcfb2c615b0553b5f431c51417ceb4dd952b469459db90e760cd68dcb1a163654d683ab72fc8148be8f21d42faab8b197d35aa396d2aabcb6209228e49d5305d0daaab1205b9660792dc6b85b9cead95f4ec5bd551530d764c6156f51c31c11e2bd4756d6313b4cc51c31d6348dc90eeb622e6163175857254506996e16e938e703f35caa8afa8ac0a4a0eb61c14e66aae5bc62475ac616e1869d8bba8a16e097264af3ad3702cc4929c7d9250eb2b41dc568fb24a6382147731449451c9d9632142fa759232b4d139d43) (pk 8 15 0x2da55c065430752bc6b87d8f7147034b020f257c5d1a6254b74941363caae1430792dcf72b53117e2cc2b4eb13d0c71865188787d8eb31c3acdb27a314990db2142640b48534440c988c4ac61d69395a28615a7daae21e21e6d81b456a4e7da4a13625427c2cc9549426c448c48da02a34c5b41dc4da62224598ea929461d60494946d0b31d62247518a4c84c8890f74c44b8379661664c444893a7a05a68a8655c851431793446d8129a62be5fc36d570d315f50ceb30abe95a9d9ce0fb36c1a242ada1362fc68a4e09b39c22cbf1a29d81e4db4c439cad0c30bf55c18a6386396e0e65fa8e0d35bc61cb7aa62de31d4700a84d8bf1d53b02d4c55739c87a4a0323ac15e4484d88f05b3ec62c25d3b265970994f41bc429a2276569ce18f16c16cd104c8ad1fcb788f30c264689669390f50d23))))) (br 126 (br 104 (pk 5 8 0x57ca989daae2e655ca39795540bf52c1aca5aaa93854c1ed4b2c62e6c985fd67554bf51d0b) (br 151 (pk 6 11 0x1272ae58cad9430bf14e5b9230c55f416ea2892a862fd031553ec2460a8af0152460da5d95a1f42faa19471f648c950919764ec850ada866149e8bf31c05a4d9852c630a9d945314e7) (br 123 (pk 6 10 0x1f66287d8c71969585d80a8b734c9580a8369a65689d0bb16b1366992b2546b43accb0b591a6790a0152dc055472d60f26157d3153b) (br 117 (pk 7 13 0x17e1329585fa161435f52310b34c5149e89eab650c49d3b14351c032a19550bf5e5231632a65549d9f644ccf051ca72125e585157053a8e8497955414ea293b0a7554a995b22614eab8d342c0c72465f93201520427a919a62cc5f94e30a2fd090994ace72141f616e30c538994ac1bc579530a752ca1a461816153b14328e4d9ce0a739c4da1614705414ca190b5cc50c2a64b92751c9b33cc5) (br 115 (pk 8 16 0x14c04c9b0152ec26caf0f132c2dc2dca9a460928591f15728a959a60152124c5472762f234850cc71e42ec8132a10b246698bb234ad048c1531c47cd312332c654ad0b34ac7d0c727447c4acfb0bb13d2cd0b12514b2865d492afa918a389da7a2fc5f4408c715e25d0b1472860eeb38bf1635d4aa8989574952323e2ae58c25d5328e1369d9f66783e859a4a1862aa55c55d314942dd0948c2dc2cd2542c8f9a64a80a85f90f49443d090150812d6a184248d4ec2344ed551432a6212aba4a91846a8e47ccf14529648c11a53a7614b5157916b09891a91891a8611a5152b49450c0b58515a8491f34c0190b5851235545ad45015494c7214276ec893a62147764850770772cc1e94e18e254fb0972644ec619250b31f66387d95e16830d4730258c09709460456c56d237246d10215e3ca4a9d8bc9254c44c8a5931276265855f4c5) (pk 5 10 0x2a14e4ecc524a0bf59c5e4b5ae64ec6e53d0b9a8a4ed5742c4ec5cd473ec69913)))))) (br 98 (pk 8 14 0x4244dc6799a19e24a50d2331c6984d92b15d13230ccb16354ca5861a862ae4aca18c294336d3b04d96e859d6092214334cb2860d30f2335310a30f236a4a7b821575075a8eab861a8620635d250cd02895733d43196859e212e0eaba8758a7186788918fb1a66581dc7521e4ec204af94e428598b708f48c2764b869a462bc8d1231d42dc5785998e3c84692318e3680549712329c18e5982492e11a368d6a469590a928a395d2625e44b8858afa8e6386585f19e25c7724a4c9ce0a29667b828c490493dc9281690a668c70db0533ecd70cb1731635149d94340c514214a71868586693b3ec2e6679ae7885b89913b21440c619e21f6578c739d2f) (br 102 (pk 8 17 0x3d81acc71431a65b9d635c31c7595713128c31cad19635c3ad3b36c1363ed0b0759b65699e0cb4c43026792750c57c65a7a24e35dc11571530999b62c678aae196b593d62436c125895b432d0961450c34c7d8a319675aaa9184c45d0eb554a28c295a32cf704250348c5148599e20622c50ca30b326c48caf14e2b42bccf3ec42cd707d91e29c22c2dca19f62b4cf3dd2f12f46c32c2fe5b9d635c29c758ad33c26e7582b4cf0ad48c4ad3b55c659b646c33cf7091a1604929c50d0333c174558a107511650ccf3dd2f2142045683c45d21415a0a8d68fa988679660fb1746b80a83ec7d15a214cf09b13a2864280a89b3ecb336d2f00552f02e82a678d73ed230d70154bc578cf42d25) (br 104 (pk 7 13 0x49ceb30a03a49c8496312b32dad0758f243c8d046aaa02955d854ec0a3614e70c29ceab8698af19e31c2bc679d643d4348c28e1694311a11e19e5cc106578c751c5688d50ceb42c2762dc8788d36c18c9388191a73a5e46c24624669b92604a28919474240e4ad036a4646842836a126549d1030cb0b34ad4708d13a9d84288491a147234b336c36c39c9790a234cf3dd25) (br 146 (pk 8 12 0x12b13627c6355f1ae16e3b24685d8da0da42834c950252bcfb2066789b96608b5ac5b85da860252dca19f60b75145ad4340c20c8196328615a5cc7d8bdaaead9b6978b587b95f12b5fd7d0018de2dc890b725c1a6959661761564283f865aae2cc4aafa6786d85fa760b34ec2cccb49c2cc30c9715e24e63a56a3851ccf06da7618693ab6979ce16351c15eab8c720667851d8535c69832c958c70155ed6d0d318e196ab96d50c32e60d6f0cfab6b386985bda52b4e68aea5619d59d6d55d3b39d23) (br 74 (pk 7 13 0x2fce70c713b3ec99a16312214baa4624e0fb4ecb194542c19e4c87da765145147da6e6d8a29ee17627a9192b1270b742c9192b31c246d299e7386d92334d430fb0ae9a67389d84cc8f116759b6176212698639b69195a246276554235450db3dc54caa9f66785b9ae19e212919ce9791b) (pk 8 14 0x13d12b51c15a85842ceb5dc196a3ac61962b64dce749c84aae2ae051a466585b98e738d707f33d2f19505d6e443273a122464e865893a562ae9b84ac57d232167588919ea1b12ba832cdb09939c8d92f55442cbc8eb0bca5ec28758118eb22c3d10b2867147b8da22424ea18cb11256a8a09392b31c67a860a64f454cbf19e27a3e8ba846a8a959961b61b6a18ad11235a1b67b9335553b07395a36c1dccf16b06d15b31c5b8af36c0ee5b93d1555cc2656b33d431850c72cc49cadad60ee6793332d0b14b0150755e4538b6a964cc52d0955c4f5751270895ac84a86918658458e708728a5e45cd6327650d0333c4dc4ed03286286b195b36c58c73873aea91829d231270730775e45cd6b5149d99e85a5e46c85))))))))) (br 132 (br 115 (br 104 (br 86 (pk 6 14 0x2fa369850eb11a42879806407469b422dd9511a31abe8beaba9d834da118d25c36a8612e28c63836a4ea385755728e50d234944bc3ad3704519e2864b8819d6ca8215bd23545) (br 186 (pk 5 8 0x4dc654928819e61f65ba8e04d9e6ca97d30a24e67a5e2be08aa18818db10f3ac56ca18b73cd470cb4bc85) (br 146 (pk 8 13 0x57af61a6a2833d5f1f55541464baa62a691857851a4643c93a8ed687b881a5e2869190f0b32769381b55b19e48c47c4eccf1cc1b48721436c40c938da3c89d8818cfa4e51881a8a43c48d5725c0b32153b13b48cd32340cb4bc6753b2faad88f93708d24e9d99e25e0b72342dd7d4ec970d32f60e615e4089750d2310f1236b464d7d0972fac78c7ade49c5bd3751cb50cb15d1036748d061a4e43c55d2f1e640c234575034ecb30850db10aa38a99473cc194654db2ae9d92e13615728c8d48c9d) (pk 8 14 0x3623680daaa91a32832c450f723e51c97a8a0f34ec2254716d4bd95091aae2fa48cf325ec289b82b6819e62dd470f3079a8ea1a4611228e518518c73cc6598524697b8a5a82d5370b32b610357d3710f15b1d65aa8655d470f328651c43c36c972ba05128c554f308f55c23d6d51dc514714721ea1b4a9184b848cd324e2fea1b5a2862dc8d0b70b392ea1a8a9d881881a8632c16eb6843a8608a67a8a978b5840d2f7158521448c2be388a1aae2eeb784d8b711f1c59551c26c5b8009a609e25c978e29d94b1572be52d8510f081ab6a39852159d)))) (pk 8 15 0x7f14b0cbabe7595b15f35c67a6e11a17e5b875a861453cd0351c1dc2b45187b9e61c6554c31b62be65ab62cc1ee7999e3ac15f38c56cb317e2be2fccf49416669a8681a7617518e19eabab652c8182b4c350c24a518b595a15a5b8719862fc2aaad99608f2ae718cb33d3b49c1ae30a658a198ead8938448a29364699e9785d8a194934c63832d6f0ad31c32d5718b28656c50d6709f08d2cc4d8cb19eaba7616f30c678c751d2506582254331c124d33123a863831d4324a59dad2542dc54d4329642aea2b62fa9396d61523)) (br 127 (br 98 (br 117 (pk 7 14 0x16a09e2f8ad12b20c48c79943106538a194528e2aea5821c5b05b55ca18679434dd5326c54c7983caae49812c212a60271bc5686b10629c7521450c9712b21e04154c4d8ab92e6996628e55c17e959e616751c4ad5315326d4336c19e5749912616e4b98e02085a166389822565fca99e62dc4b87988a1d495) (pk 8 15 0x9d89db2e1062a67d8cb2b420cbf17f48c50c9b857cc12ae9d865a464981b44f24651848d251254eca985b5571812ba9bafa6b49b0a30156b48517307326c02c4297e27654cc104da869192a0fe334134918919062ac4c479015214a31a62920d6a595d0d313665d5327c1829992309b1469782284c5855f45f57352c6d1532461f62fcc11232d4950c125e48cc70f32a632c4b8cf3dcd707113116f51c28d430c152c6d0a31a643c6090a14602d31c3d0c719a1a6608698c71821e82692e388054690c71a660897254054878d30d333c2ac6998225c850f309750c988f2d683995d0a333469831c4933c1c4baa6225c18e798a59471565187f12e1e61a60f49311e2ae4b8e227651c5d4b5a96369821322ba6046d0b31e41b4974957d13b1770974c47da8619a1ee50c9718e97820cb30f725c3dcd30cf31c4ec50c974c5251d4db)) (br 102 (pk 8 11 0x18221461525085246a18a99f62ae13e9199630a48c18e38abe0773cc2252334c4ccb735c326928ab90a2ae59850d751432d52308b2762f2a5b0a19652409754d251532aa18291aae9984b9670c10b34943055555d3b1672ae25c55cb30cbaae25d2350cd30248ba946a181d58516730aba8a18c1166aaaae2ba1a6a99550b35ec6155749433c9196a939c612f4943ed8525610a1ae1fd2518e08f38d570770478e24b98233d5f038c7112e6081c4f714659a8634cdb) (br 109 (pk 7 13 0x4bb2a43c9b0fb1fc55c26d9550c09e328a192e2ed250711532ae2963f88b1572bc2bc7588b2fc87857d3324a4bca5857d9355c9726c31ca585782d8fe15f4ccab9364ba8604b95555d3b2ce04d1664ba8647cd32540d725c878e20e20fe4ba8634c85) (br 117 (pk 7 12 0x16e34a0baa58bb2b428655838c6d23e2ccd30e315aa98458b733c8509b11214e388538da27c26c5389f18e38c29c4dc9b286368798aaa8644b020bf34c2fcb713e42821ca39362fc5389f52cb50fb1372cc2ae9d97e1164d91f0af15713b071214b502d10a5f96e012d6b21457d5d2dc2145f887296ab9a616e21c9b38c95) (br 113 (br 74 (pk 8 13 0x286326ab8ababa29250da51a551434c91892aae1a6a58a595750c34c316c9b126c53355455d2705796a08a50c9717607305450ca592e2ec9b0bf0851f65782287b25c2ea4b9765b867d5314948c57d4b153153045554b74ec57d431552860b74ed4525c5156734c153494b549dad1670919e6a194729212e12e5b8999a649c31291aaeaa87994319334c34cbf5145d0c9a4a326af82ddaf0b70b75acd32ae59d3b0972662bcab857acea18af85a8af13325c9b51c2ce5a95749d95) (pk 8 14 0x2be524c2aae09a6c43e8b74cc5e46d02092e12e5ba8a1460e24b9271271b4650971760da938b71271331c59549449ca18d31471121563e91615757449d4704554ca18da17d32c6504b9a62ce5da8a568478a192e0b6276ab802abf92e55d3334c09a3b80a92e5b82e821c2522c4ecb349c774e283b8e224e2a649c9334c6d21415e1cc5f54b13b16d51ca9a4e4785f4131475b454d2714b50c52c3daae4b849c9b13b1c49d0af13b49c4b8a72141cc698b704b87e38849c8f12e22812d272ac8904d83a0526244d093a4a262baafa3e8698a19571a6b181142d1a6428ab8a3a4e3cc6545110a147286288f31272ac451c44cc9d0d30d324ebe8288e23e91631a1436255502d7140ac13c55cbaa964d8ab9a62a655c4c57549d7d1b4b5)) (pk 7 10 0x9f12e2ec55c52d37176a28a984f81d8ee5f84593b32c8503989e13627cbf2d402c5ad371912ea32eaa9730972ae9d9f610e32654c99a6e09aab93603b8bb4dcaba760ee5b97e4a84b84dd7d1fc4dc919a62464bc25d4715526e17e9883ba8e2a64ba665f49b07308548c3ed372dcd7)))))) (br 151 (br 120 (pk 7 11 0x6d19515f51492854d9709511465c8d06d11abe98a08d524a29367985b8f305b90a1033043cc852ea62a922063ec3ec3ed973143ecbf51c2ae928258b72ae62a761734ec2dc538bf40c51cf3514cf1450578fe2dccb06512350ca706b9824a8a294316e10a6b8798a182996e7d92ab98ad8adaae0eaba82dcfb2543054526c1361825b92a19e2dc852fc26ca5945614db) (br 109 (br 102 (pk 7 15 0x60a8659ca49850c102d07b12e7b8c756cb183dd5b4ec2665ecfb54c31c678b31f62f67ba8e05d5b4bd8599eeab8ba8fa9281e8268a73ec7b8970712ea3c98a1433dc0151ed6d0d15d42dd851748504b8e22b6266b69890492967db0a2b60ba7db2a0f726c52d855d475) (pk 8 16 0x2061fa4b8bb0f717640c9d12504703882a3691a328514a30e2b0a5d45d0ad9ee0a39ee929ae4690a1e634a0eae687b8f62c67e8e61572342e6ad83a83991a599ee43c8507b0d13ec918a752c29d0310315b52c52c9daae28e50cb795f27654ca58a1a8a32e27652d850b3514750a9bce1eca5afa7b855ca58da14b26c7503b9455cc51c1dd4b27629d7d026a964d9ee7e92e28a40c4b9430f32fcc731423417e2e8fa91a4285ccd718e2c640c6397e62825ca5ae6302ad92a17e5d9430a9823c9755d2506504d1c451ca59431b440c11d570b697ea591a628a984d9252eaab94b254fb04baae2fc1f6368713143ec56c9b14b2fc953f4c1)) (pk 8 15 0x1570cd51c265533ec54c4ed570fd52c1024b82354358c224baa962c6a38b9aaebb80548d16d2f6a394301156d514c29752faa587b864cf751d531371c521462aae5984e84e97f1751949714631450c234c52cc5ec7e84096a5d84185aafa6581471dd2550c7e8a196a28e6298ead854d3b1375143f4175532aebe8bd89b8478b19364bab63ed4733c5f4c58b6aae18ead82ecbf52ca1a462fa0cb8c65a865d7b2546ecb9a8a468a38074975f49b09b0b1a8e08aa2846aae4b82f92517b514850f757c1c54b18e68852d230a3851a465a8b19534949b33407e368af19e29660858ca30da65c3345799e15e10acb982a38668ad9450c152caf03691a304a324c5cc99866aae2bc5cd49068b0aa5a4628e182be9252461471eccd31cc535cf3))) (br 121 (br 145 (br 171 (pk 7 13 0xb695b15b60cc894928652c56c3356d29250c35d4b2d41c656d4b61451c9d867867b2e66cdb1c564467cc885f9bd51c38cb99cd31e67b260a1bba11ae29cd62451ca1b22ae8bbade0d72fd4b0b509997e57ca59ae31c7144ecfd33cd11890651c428e328cf174cd55471452cc50e29ae668e295b0aea8eaab3e0d73145755514b3f405d16ccf0cb35c4acbf7444aca1955625b30cd5dcb18105495f575) (pk 8 15 0x1891991933059f17b18e5fccd1ad16a2f6aaa920c57145b4adb0a2b6baa9615d4acb187eab619a0516757d038b4ad698e2c656c28c3f82495e3349b1ad5cc1d6e28c7344d713306880a99e5fc853ac574a595e2ba6397e15e10a6786385785f98e6b86783698e6d98a0cf28c2becf96f31cd116305d35a57cb798e2bc58c1fcc733ccd4945cc3f4e31ad2ba58ca595b35c67cb198e15e0ba63a4a4a84e8b6b3e2fe33ccd06399aad86ba960b199e31cd119335c2c6d699a9296a18238c9582599a50c22d7f05fb162eebf94357419a7d9490d762d630c71c65f4304fd56d75043a6613b234af13308512a579b612a758ae8ae9d64cc1365fd7b0392dc33e468b72fc31657abec98c9a966b8bd96f31c1ccae8a701f3ac63863ade678518368b52fc33ceb143574a596f09d16f3f4c73445fc5fd5f15e52c23caf871ade638b78c733ccd55547)) (br 157 (br 155 (pk 8 13 0x3eae887d96e2aa3acbf039157654c28b51572d6a28c78aead6aa8554a707715d2ae5bc4392a2de4697e5b98204b17c634ab8be88d3040e4eb2fcc507ba8a0ab92e698b7166428aa81c90a10a5b9822d43dc5148d0c124abe8a9b5a6299e09727c179554852fc32ecf96e50c2fc678c6a862b66985d85d89719e5a96e928c6867b2a5141c467d5f614ad05a8d3494c534415a6985aade55c25cab8b509730c5d88f18a02a989ee2a61a6518aaaae2d455cc533ccd) (pk 8 14 0x33e1a25a89598a3826454509901d91ac48fd554304aa92515524a688aa99a125344b51fa2566285544ccb73042cc3ec959826d87899e2567585b8cf2d41826d98a2963acd12fd470aba562bec28a38b99faaa84495f2ba256678b5b0a92847847a8e55c2ec4284b96ab78bb84fade6982749708d34c664c0aaa21426cb557d5b0ad8658a73ad5f0caab6b7a862565546d8cb0c31a501c95a5bd2510a554659a6ad85148d33cf10418ba2b62f6ae8ad99e928928478cb5dcab98915733d5509f12525c38ca991233cb53341536152b0bf62c2145f55d29654d731250a715e75a8615e55c13eafad60e26d83ada551d5b314f7)) (br 169 (pk 8 15 0x17cd319629c758b31771c62b640c33462a56cf84acd11b67591e0b516e688cd18a2fead86296616e7184ea864f813a4b9971972d4ad9a2286668c51a640d6f15b09f15b30ce3286af81157d1b655cb784795517d56c1145b8469b6dd892989262262b695708d2dc9d16d2fab1abe0d123c52c47a065bd4735c5ccad8988574eb2dea38cb809862b1265dd10f119a59aae57d2b33c2561d64aca713112e12a7595a6985d8958bb9a655c97166688408b5afa30a27c23cc51a150c3acadabe68857cd1334f70cf89e2d64f899b122fe494ba95716eaf9ae16a16aca9770850a72d45d4c53ac62429ceb61c57c51cc53dc3143159731257d631952ea60d5733d37) (br 129 (pk 7 14 0x16d10a9d6ae8668f718ead9632de1ae33e638c12b6af84d87b0c72cc8f15f2963acaf0689ae1322cd7300a9322be47ab610657d2b33c36c2dcd714316e68834543136328ad8639d62b66b8af19e62aea19a34595060ae62be4486095b26c5b818c5b9ae29ccf0891366685ecca84daea2ea63ab63ac4acad99e6896a17358cb684dceb57d45) (pk 8 15 0x28a608214eb1ee12a6398a05b98e1fa52cb6a8a609c610a10a2eaa298212e2fc5396a2ae10a56d930c9925234beaba2f2b798a678514ba88555c3f433cc50cf56d9317b09d31cba87597d314caaba17b2ccafade2daa59a232a2ba57c5bccf4940e2a196d16d33c850b719e5a831cd1314cd00728a65457d7518e2ea6d8cd14535c0f6398af1b634617e57d7b29636cd70db4ad930bf0451b62966ba8a15712e52cd725435c850c985f982214a59ae628638718b69ae9287190a1ae6299a9883c46297e29665cd75dc55cd10c50c7046ada554bf344314314c735ceb4cc2be6085bcb32dc5bc5f858c635cc5fcb998e628234b70853045a83dcf104f18e5cc31d632b64aceb314cf1432c664c16e6396333c58d7715f33e31c33d6356c3dc4accf90a2b41fd7515f08d5741fc678bf214c52867585fa9668858cad95f18a6385996e262136599ae18a26ccf33537))))) (br 145 (br 120 (pk 6 10 0x1c60772dc9518a0e32ae2aec2abe524a5818615e5b9c692a8e6b82dc574d338c2e63ed570c55d5490fb2ea16e2daab816e4baae31ce34954733c19462838d7533d27) (br 113 (pk 8 17 0xee28623cfb0fb25c554b5125344668468148ca0a64a85b90a5f89298504291a1fa5a8ae87e9b61c925c6255d554c10609a666a761fb554ba8aa99aa48b78b78d8aae46822c57aae08d55c7d0fd1b4568c749404baaaab91a3283984692e5a82bd571d64280ba4283b91a7e8b69550af2dcb50af16a31d25344554568b6a4a66a8e678a494b15f03aca4aaa4699eab8214aeaae344b716d1862dc36c69aa60cd4cd5705f8d119a33c5b95e16d55c9707731d47494d708d0ca28e52c2bc53aaa2fe55543254ba846855aea5a85a99a1673f4d106449d98232d5513b6140fa609851472765a9fa13610e608fd14932d7533d27) (pk 8 14 0x194d70750b333c33d253344a8d10a499e6289997b0971466284799a24a2ea4a8195750cf494cd04b99e1322dcbf315571a2a38b78c350c25c6286783442fcc555c9706297eb7a8e7e8234fd1860892e61129d94733ca98104b597e468ad2142e65f8469ae43c950ab8d31552347e99e5a8ae84ba923129d85f81cd732ce214cf1752ba0bf4acdb55ca1a8e067b8aab8214aeaae5b8cb35c50d1f31429c12e6284590a69422cb3842b2652cd2aaaa3887a8632c51cad344eb))) (pk 7 12 0x2a62cc234d30656241d4fd0fd31425c25cfd0ab96e24a6297ea38314cf3ac8184d8b715f32c32ccf0a72d611aab85795f50c50caba8a0bac286517d11a30a2749719e929a219616e4b8cf33410a296be83ed7d6940bd453f42dcbe875a8aab8d6875a8aa1895836ab62b61fa3355f2ae9884789b2561a6ab8cd33d25314f7)))))) (br 164 (br 102 (br 127 (pk 8 14 0x1a11ba015694c116334a604ad058c7f16efa8ba182286e4961302be84bc5bb6216e3c8ea16e4cc3ac518af9822be65d81075a8e14ecb8cbaeebd82b47f4cd4319708b2dc1e4ad1331f660aae1335dc0fc559820792dcdd4bd950679b6182718b99890b70e21c6329820c1654304710d8912c48ba7283cc3cd3328649dad214224b68d690a2ee112759811c475554224bb95715749c99844a5e2da32a4bcb737408afa9a112f69457c9b9270db1e638d2f0bb9a609aa1a66ca86189716b4cc93b5a60857c5d1b11c1304072a1b424bd9512f694ad1a134a6b56151438c9386ba5e15a1a6116939c635c7e4f348c38c38c650938d338c5685b9271e48530433c5b8719a65843a9baba854d770329b632c918eb29c35afa97d0ea5157312f1d61ba9198905b9d637408aba982998375ad3ec5d4c35841e4694ba88a246514752b4c5) (pk 8 15 0x2d416720ca70a730c28a539e20c529cdd40c14729c618bc96a939c616d55438cb50c1314fb0e344c3ec29c61853a0612e7daee44c1c43aada2865b4175890998ca609131432da302c48eaaa856c4cd570712063127d8eabbaea0ba34a5683945d37446cc15147d46f475214514585752fa629b60cb1c6999132de226ab95f183133654aaa6e2ae4cc2b461a8a31eba8b69751141148516a3145b57d4bc266fc9972620fb31d63099adaaa85b96d071aead690a01d2141e4aa8e25f45f56d2d440c9996d0c14c41144c57d5d45698aa39e61472beb1861a6202a93836ccb1e609b315630e31630fb5dc752faab80ba314fb1e6bba5e1d62c20ea719861c67da4eba8a385b96133c6e8e317d3ccb5189018b621e450d811d435c89875a4ed6aaa2ae58c50c2849e8e34bcfb12f4cc0b4348891a655424e9791b1d4c339523)) (br 120 (br 162 (pk 7 12 0x13308516f0eb31c578cf50c655750b789b27a618ad05b98617e33ceb64d6b056a6e18eb5aae0753acca875af273a160b75842dc0deb3b2aaba4e0b764c658ab9b61ae36cf30a702894e6d8abad620634a5d4c530ccf06398633c26c304c336c6baee0ca04a618718c30a71867998221607271885ace0725bac232a5ac38cca986ba8c53752f) (pk 8 14 0x2e70289392a24e728d2aaa1ce49c998898999ae97849cc302e8fb14e979ae46ce5143034b8a7987d8d74bcc512f08da5e2e89793321436c714f330555061a1649c1f693a4630e3ec31c629ae97aeac08b99610d22ae2169b94725e3026b8c38fb49d750a3a1639c39c979ae49c89aaa3e829c6087d15a15e93aae1866591b061ab618231ce50618826785ecdb01691a7b92735c235134bc32c19e93a5e73816e28e998bba5e4a9ae1370fa21651d33254eb07192a899e6ca86e8c105f9272268590a0da182938e70fb0fb35c124c348c8d9ca01549c584d71ee14b35c619e602a584e73156d)) (br 98 (br 162 (pk 7 13 0x25e68465c286dea161973940dce74bdb10834eb42c9795a1b637a39d0b1bd23ed0ac26043eafe9315d416a40c579ce0f2394db00f2d89326844ccd0ac224e569813950b0f716a2c2699e612f6f47998246850c852ea136858e71733cc02a49d0b1ce3cd610679e65a824e0a9fe47c3fcf3305ad) (br 152 (pk 7 15 0x7f8cb8bf3cc3acad30e5e4b58634e72d4214569ca1573cc7f8b3b0e5ac5aaea1864cc1e4f317955c42cb5085b5a2d5757242eab58bc96b09b16b2fc990bf2d45689510a42ccf14716b4dcab9b603c8a62fc992660f2254369ba7f8c69571571935ad4b15f1fe52cab8a5a6e35ac3b4a0296b469557022ad617e3fdad265753cc50cb58b59fe7298230e2169989b8999fe18e4ccf31ce40d6b16b3940a4798699ce49d751371ce0493ad752d581) (pk 8 14 0x1fe5cc56856a5e1b4429ad07524e1737254325e3ccce8d690a18e02a75ac2179394316be9d62f29395a3c85dd0b0eb3cc9780556b14b23cff1a50b3a8e7f90f6b4179054e5062d4b3fceb5f43ec4bd7935a9398232e1d6394164b558405a729320f30b4264ff0313ac850490de8927285ac4903165c2d5613ac37a3a875b2e0ff394992cc1e6e2812415585e50316946eb620e49461c95f4c7264428f215f0b4a392f1a5097ae6a59e61c50b4429fe32e9387984d8bf51c938ff1731c42d4990b5214eb3056d1892e615e1e65f8389ce8582486e9822141d6698dd4cc1b42fceb1ba394fb3fc4bd2705f9d617e738dd1752d4729860da3cc388ba850c2942c0a52f1733ccc112f06b3cc851a408a758799862164bd332b581))) (br 114 (br 152 (pk 7 11 0x9186743f3fc0e27f92350c2dc8514708d48cad0ad0c68927f85a8fb48dc90a9ad61865ad951f60e75ac5a8939f691b021f633c3ed431575ac48c7d85d94b4cc1141155f05d2dca296d32ab58ee8afa9659cd2855b2aa19fe6091b) (br 162 (pk 8 14 0x2f6306c994b0ad5bd370db30667c304cb87197359cc1a4e1c65ad4b05e4a749ca595aab8aa84ccc32deb3857a962deb58b3aaea191b09398232646c5bb625ac99ac20492cc2dc64caf05b982619c60a70b72cc7198644c304af31c5dc305932da0c320c59d3324c46c9e8b7ac216f304e36845bc4cd93176b58998268f22645996e6b87182e9611322dcd73742de85829d6740c3dcd72261c62bc5cc719ae5b99e1ae1131e5611b12640d261855c8d2642356d30430cad36d2f0b395a50c584678dd1272b52f39c1cc9993713332a18d49db10710b391256b0218d174ca982a18568458b717e43c2fc2ace315ad098228652c99aee2de1c6a59ba978b58ad0bb0923049955c2162e84cb420bb6c4391335b468475584ff) (br 192 (pk 7 14 0x2467f8758ff4dc878e58a70b7195304c316f3ec3fc39c6d9f62d449c7391f30d231730a705118e7d9fe1462dcc342c65432a61a1604130d232b5430c10690c716e206b395a0cf31ce305d1ce52c7197e2d4538609f69385687d8e321e6085ac878e317e2b4c30e317e7da460fb59d773fc1ec7f90f07221428c174c106d1467d8d26ba5e0ad30c598a717d33d1b) (pk 8 15 0x5ac5cccb95f21e978818e30e30e365c69856ace18232e4c8ad4bd0b49c1326da262ae15a979ce039932112d089209549c3eca196b2664484d89724e127195a5264c13fc1f693830c410e749c05a249fea182dcff15349d6100b5031244c87382096102d38cc319e9389992301885a618bb1b6374ff0388926ba5e14b10435c8504119e4c8e287f90a1731049950c0827f81896e2ee33c6ea5eb0b920ff2cc7582dc7135c4bcbf1ba166375611e410455cb3a8e32665c65d732ce2f2a5846ac29387d84d9432d66782d6152966b8a396b30d23053a163ec1f61681254b1b949c5d9c6618134e335d2f0991863acdb09b0c729614e9390a94b24e4c85a32e3681690a7f98213233d1b5b42641b442ada216ca8ca8851952b52f0cf46c17418e508679131ba3293d26442893875913654ad1e4214194990c349c2f20aafa1fe0522267d899714beada26e35c1f6bca4e44c1ae2e838cc349c49cad4bd9530469)))) (br 110 (pk 8 14 0x454bc87875a161fe4bc6d1530b74bc4bd030ff3ac879323621324cc4bd031d63c89d5841141741959550c1a6a5a662666b8b38b38a342d3725e43cc10858209feca81b4ff6043f216843c79182caa8a19e3cc4dcc10f307d48cd31ee98aea0cb1e41763c9ee43cc485f90f264296a193313314b4dcf328e0b3a967f9473029192f21e60aaa1811b434c10434d450d32de2c84d9327f81f4410d29d6988af95700154d4542ca382ea7fb020b29894748c9790f30495032c5d6045cc7b92f21e0730b49901d0bf00532ceb21eba8f23a81690b10b5b43ac5f83794716e6b899875a6e1d6a39e61d60e6ab94748c9790f3041ae1e44bcc15b43dd45584b5) (br 90 (pk 8 12 0x5f464d6b2861430e0afabaa62286b6a8e0cf49c59ca5ada37aa2aae26209b6040b4852969b83789f17ea39430a72e62964d8a59c65d433c2e63ea4eca94555ceb043dad15f5f5810abaea988a58b9aae49ca3ada2daaa89382d0a585a28e6183ca4e5556d04529611aab83185ad7d33d754c4e348c15b2bd95025aae18ec09ae0790b40b59508935d6d0d733c0491059519511232a63ada618578c315f6845b8c70b733d454bc16340d9504b2464bd8104385ab6897871a8e4dc5b98615f35c09b14e81b2a5b54709eb2a9b9d62662d69b92f514f3) (br 66 (pk 8 13 0x43d6b604174b5a625e45e56d08d9ae05d4f53728e2ae5153313111b5157942c16e538ad16b32c1a49b9a608b1a5333fc20c5f8cb17505f12eb98b684a94542c42d332fc4cd3d09e8f211b264bf2dcd710b02d4dc1a49193335c16e449fe699e611614e919131311e6a3889a5e0e255c5b8b395734cff12308b3cc19624697a4e2dcff61c3ea3cd455e40952dc1a4d33fd3338c302aa86b4695d41f47992f0d33fc1e6978009fe43c69a66a281687f9554cc3eada2da5157915507597605ad2a8a2261ae2fceb5b49936c4cc7986b9312648d) (br 162 (pk 7 11 0x8a08a46cbaa4e08b33d5706b8b718e6185694e12a6d86399e97822cd309988a08a9893a1436845f8bc93334c953fc09331d2f26e21608a8d8b735c7f822c55cb74dc9984a9fe699e61c62ac5f867927061abe33cd31272fc950c7a4e5682fcd3133186718678ca9a626622cbf2b41cc9b9330e352c30d27057a622b4bf21e4a9fe2ae17e9b8ff1370453fcad3cceb) (pk 8 15 0x3fc32a938938ff4c4186348918ff4c4ad38c3fc34d313cc25c6043eb4a5d45b8ab95f1753fc34a7fa466984c85f8459a61fe7da6221e0cf224ff6043ec1f4939a623e17e5f4ff605750d712734c5f82a6a193321ec08a1a4e2ecff18105f9fe698bb3cd953ac44c7f82cb020eb264618ab9f69888d83d9d63fc55c8d9a61d65d822cff07d9e6989131864bb2a0b22ec3ac6187d6041248587d1a5265315d4db1332262ae08f55cfb10b30d271fe25e1127f8168f31273fd950c3a4649c49d2f5d58138c950ca9fe1953027f9d621e44cdb04507f9c61a679b2a2461a6624ff24e0ff654991f495034c413cc49ce323555))))))))) (br 188 (br 52 (br 96 (br 202 (pk 7 12 0x274334e306392e12f3ec7199a79827434c75a6e0e6a383998f4bc44d6f3cc450b5856aae858ab9ba2ce7584bd5526e25e8985b99a2aa55cd33cc46c699b6a28818668bda5e51c819b643c2b455c25cbd8329462b5470ab8faa29c628a36cfd42d251370d755c265032362b41ae67c1e56755c8984ccb387595a13eb991355d370fb1d649c28cbd866a66928fd1932de4ec758cfa4e1c666aae1d656a8e16659c1bab3a6e44d4542ce5) (pk 8 17 0x6f1fe26e7992f10b1573fc93a6215f33424efaa96276ae96d00393355cb6a167289b9310aea7634a719fe43c97a4a17e38c054cd1ba02a728495f51572c26e8e53fc38c67a5e26e3fc3f52f3cd450aea7652c938d2a8a1c633d2f13325e374a289790a79aaa06d95f0f31c67f871a5e49c38df511324e4287f9ba3f56d19aaa833d5725e2667f826ddd10b2ae3fcd33cc214db07f88a46c879ba2167ea8a3da52c8995d07f8cf08b49d576146155501c91b574c68abb0a9887d4ff0dd1dd132aba1646c7ea8a728ba067a8e7982666b8998669f64acdb51c1ae98a4649c5acbf8cd2620155ac93a8e7f98a2de2de7d90317349c8795b0d71f53fc3ad2752c52d231fa46ce503ea8e3fc054054ff3352514713b0728ba7f927334136a390f16149dbd555ad0b0a960cf20d570d319a7f8ab93148c52c054fb0ecb7a5b557066a76b09b64bc2626d9fa1a624e718fd49405452cab8939fade96d3957d)) (br 60 (pk 8 15 0x7e2682fd950bf0bf39c918269fe49d3128a9291b09197e7e8a297d09724e18e85b2a2fa514fd24a5689d87eaaa056a16ca8939fa46ce5072b2aa29a228a12e328751952367285b875674515610f31ce42c42c898eb554728898ea7e9ba2aa1b61d442b3a28ab089d8851950eaa28418859f67295a0ba1f640d2f036cad3950b0b71612cc958ad3fc584568b33cc276ad9c62eea28adb5a0ba2166d8939c6392a28a39e6c2a4a6684eded0cd6742fc8517d2621fe6695a1032dc7f8f7185335610453cc5f45f5854bc3dc5f43aa8e1f602aa3a4e147695311315b4fd14709395e1ce0fe7f92328e72a6228e66a4a1b61fa728568ab9473f4eb514c5) (pk 7 13 0x5b4a28ad0a5b5a1b497898a4a0623ad453146e88581895a0e31252f2c21e638c6784bc492363a83aac2aa8b091b25e1ad1258521402a2481895a4bcc500c8925854505d2b62b6ec89790b0193cca2b2a03228eadb5a28a14725e718189e6ca8a3b5ac2a4a668d698504d9ce276aa83d90f51d952da0e756c39c7d96d24ea3a6232a0bac29315148d9ca0bfa96554e50e5654b691314b4c4246d298a1ca51c3152f514fd))) (br 102 (br 127 (pk 7 12 0xe52aa0dd514728ba02a1941949393365436c71aaa32e5cc194b98af9c6ab9ca0ee2ae4cd732ba4aca298a608be8694c13942dc2dce56559d1bd1ca16a52c1c5330eaaa83aa8ab08758216758cf2eeab9613942aeca875514ad06d8e342c938c514504f14738c515af16eca9ad30418a6d8af9e628e4dc5ccb08ad4cce55dd25) (br 121 (pk 7 11 0xb089989996e27cc10258ba33c2eed6aaa42808acab3a2aa429612d45ac5ec9785aa16ee825e22982caa8a1ae2d43dc9baba30a077166b1b5a2c6caa8e1665dd550b330aa280a97b085ac65ed4728a98a4a15a5849b8a59163444dca392f3ec6744ec5a8cf262beb0a1ae10698a4a514c5) (pk 8 16 0xad9ee33a314fb0679ee3ecad032872ada314fb3043eccb0f71f65141c5550fb1d5611370c140c30aa297b32635a989ee928be86153b2aa2e8418f11d6428b985f4c500a892b5b4a0495ad850a38c9a6e5cc678679c6abb2a3ba65427cb792b1c610667ad6a29822ae33c3e86515d1576145d0cf1d40c751c4cd3755c3ab2a0750cf1d6caaaea295a1c6658395a50ad52c1d5450cb555611311372bc55c5d8cb96115728ac28c994725cd713326e6d8ad8cab0a639ca0af51c6549d82295eab8b7853abe35a57a4e1665b4a293131ce34950b0cf46c31c59820d4530429cf10b518a1d4dd05d0afaee5148190b1971c6b6a4a04b42c850718963a8c50b6b2a24a1336556d5543a8c53ecdb15b0c2a76628ab96a1c63ed4716d0e33041d48516aaa8718dd2c207d38cc10a72b54533d2f))) (br 162 (br 127 (pk 7 11 0x1d61d6052938f21d643c5fc8798221643c9910b584dd0d89820b72d49910b132929ca1320c11e4dd06091623e5b860a664940e28594b0858e2939322ae0e24c898a4aee9ca2e83c83c8ad3ac24e4c842c79584929ca3a82b4991c14942dc859ba1d625e5b81e43ad3755d0b1a61d625e71a4e1d62ecb789d8e32dc1ca4ca4e34d6730595) (br 163 (pk 8 14 0x1068db2163627b8cc84c96a7992f24a30a43c00433c75b0a7e9a20fd6f4e50d29322d6216b392b1fade892ada78815e5f9069c635c5aceb1ca8585ac490fd6142649bb4a5b4f321e6083c84ac791b67e849c85aae2064acb390b3f4eb07e83c96742cab9d61326789987595a2164cb0a494f10abb7a728ea1c60c5234e71b61e239475a1618a79893833ceb314688859ca56842c5d304314788e50728eb42c52ce749c4ac124c50eb2b4756f449c858569ee3c442c93982d2897ada05d42c60c85a4e5b4305a5495f50fc8ca2d4728468538dd4bc194469e6216ab92b3c41d67895a05d1e413c9d12a1853ccd111f16742ce507907909597e6d9d612a67875895374f13f43924c4790b319e78a4a21e09e5cc18e4c83cade0f275ace1fa13225ec98f15cd5742c4bc8584c9733f4f330595) (br 151 (pk 8 15 0x1e60f267821425c5b93230c569ee43c1e4fd16a4681147916aca83c840c7939c52cf71e66284d8c31ce2ee6b85cd0b2062160924d8fd36c25cb98f70af40cb70d709b1ae468fd03a96e628468fa3c99e78826db12163c47247102287b96e788950012d59510b132132788ba0022747889518a2262bc628f27e846cb70bb42c0e42dcf71e22eac26e85f96722633e30c29cb715715e30cdb3c444c67844cfd18a5b4db3cc1fa4c9130f12da3141e4fd3cc879ba14e31c5791b16e236b588d86391b2dccf05d3cc194db38cc1) (br 133 (pk 8 15 0xe352c5ad732361c61c6b38132579e29599e09b584ab83cace0bf3f54b0578f233cb3a567384adb316f614c69a504cb1e09f1e57355c38c958d9ae65559101e5736ccc7833d7355d830990a72e6ab8b99fa0f21967e9e21863265ccd73943665cd570b7584e359c132c78b98e355c264fd52c8d8a585ccd759c898c194b39c1e435c33cc167c5cd4b0c10c364c29ceb19561469ace44ce5095ac20795859f2960fd12a678eb59cf15ac394c8873b0644c44d4b685270791ca195264d2ace1ca132788299d60eb264dd0791b613232ac28c9ae67286b9ba0795cceb30418e938679d6304ad55c10a788678d71d6ab82fceb0c760d6b3cc8d80da608609851e4e549537) (pk 7 14 0x9904caae5845dc67a4a7b89ba0646c2648982b489aae1bab79ee1573c41e4eb20607a628d34dcf324e2fe5bc3ad670cb0cf9664c84687598a1b15ac6d93256aae0e51e4132d98c5ad6306d08a5b4a132c2878a5646893bbab08ca8628971e52508d16124a6281c8f1264265953cc2d41c595374e7))))) (br 152 (pk 8 16 0x63a8e1d69b94b176246ab9270d746c36cfd0ff0ff6b4dd3042fc2b65680ab263c817e4ca8e3fc2653730449c918f713b1ee31c2dc8526413300982ab8abb120f208a15abfa961e6ab9fa628052b5836c8d55c51cfd1e44dc939472763fc31413262a963fc28e4cabe798629fa05d04c8f2629e63fd57305850b50389d62167e8f20eb55c55cb7a8e49c37a7254715f3fc5bc4b92755cb5305950798ae9b61ce8187baae0e71b6d287b8e716336dad51c7910b03c92ea38ff07d92351cab8ff17d32a644235ad1fe939c660a4a1033f49288184dc6b96d304568eb55c2b4e71571ee40c40ce74953b0490ba1c64282e87199e608758cf0ba56867ad618539cfd0c9a8e0c555c5bd4739d2548c8d836d250bb0fe26caf98216e1c6af95a31425d3724e01533a2be60d574ed5d03059555c3b2ca893b5a92a8e00617457d6b1272b54b3fce5) (br 202 (pk 8 13 0x491fa2260324e9ba28e5a849c7f95a30a928105993f48d9ca16a46c2d49714740c1e6208fd04127644c7f8bb254db0b792a0fd1f5553741643fc24e4d92a3e9d62365b42262269daae1ae2cc5ccddaaea3826d475b50b1272aa082ab8dd8ba7f9ca6083749d1133f449c07a5799e35c738c70cf4ac950c14941f43283ea4a11a72ada788674e518246c55d2512f12542c1820c9feaa89782d42d3040641ca60a4e7e99d04698292a8e1e21e26e83749b93325e7980f90f3fc329822267e833d4713b3fc6e849d571273fceb1033cc2168184bcc149cfd2d449c1af49c55d3b1b6858ff305251f479) (pk 8 13 0xea2e8688a590f3048d8f16b43fc87878a4e0ca4c81286d8793048d0eade83048502e69d841a8e75835c8d3cc7f8dd3043acaa9473c4956946b5250010971bb1e6a59821e47e875825e4cbbad880281d4eb264dd3123f43ba4c8fd3c40647f844c990ca24e428ba0db0fa758228f246982aa8176738f72aa2faa3895a4e7887e8a39e23dc3eaa38cfab664d270c53fc5fcaf95d17e3143ea78a8e738f2928aa88580caaa6087257d0ff774182168e71fe49c305471e5251252967e91b3956d)))))) (br 196 (br 76 (br 152 (pk 7 13 0x2162de286858a3a4640cb503dd9357c4cc2155f5d4d28678afaea694fd03aaea6955731433ca187faae02a33ca995761446854dc50d719551ca1a163fcb5067aea6949503d07f8824288d31431c58c055571575d4d288d2142ea428bb2542062a6419ae10a40cd291a629e6055cfb69495069103234c536c2ae7599534a46c2d503374c1) (br 62 (pk 7 14 0x1e675843c9d1fa0da3f49b92f23643cc13741ba6b8cf0dd42cf11750db0d724eba98232a6e8ca12b3ac7e8228c70e71ae4e9e23a8a38ca8dd3c4374644b091a0b73ac08a679e20af3ac26cff37451c3ac9b36c9eb2a28e11aab95d39a585bd3043692a10b20c2acf321e0eb10b22649d6d554ba9e2428739950fb0c739d6d0fb49d25) (br 182 (pk 8 18 0x7b9932663ec93a863f48d836a4a0eaca8654895546547eb0a0a6d88758e51fa1fac28b98a3b0ad898a0ea196e2822aaa614dd0c504101935c25cdd15d31493a8e0ff54c3f5470ff49d8507d9fe15d2d54708d614e50dd13b09985aae94311a49ceb016a8e4ec7f85d93605a7d94306949c898ae9271125a88d3959511b08d16a24e104853ac214db0eb0fd2d4dd032b2a234e5554c100ca8e002aa87746eb2a728c56641ae9984cc651272261ae9990a1e66eaaa14735c738ae9473dc93a4a24614348ce712732a85913394f1) (pk 8 12 0x35a2767e8d69852ba72823d6b16b6b43686d8759330e550cff23e0733fdc52ba6283cc15079b5a49d8505327a0ff055ad3948530450c58c979ca13359d853c416e0bf13c8b05fa164bc6b98e4a89d0750ca25e2163a92b0ca4e9ba14237a329851477144ec978a3933494899e272835c9d10b0c336c30cdd194074878279132241f68594313b26c26d2723e44c65394c119909d3f41eecc89d9fa5a85ac7f96a2344a89b94321644c7f90f3741136949536cc110595)))) (br 152 (pk 8 13 0x569330739d648c3dd3357c3fc3dd9554cb187d859c190d324ea99fe032276af80ca8e7398149424ea38c199f4cc286568fb4ec91aae46c1c6a18ab9ca26e38d0b23624e3947ba4a1ad0b4c28169530d3605253cccd1ad1e916b3cc38c0b4f355c50c9b9472ae2ae79aea428a1862c999fe1434cc9eabe79879a8e1fe59d57089aaed2885aea4a8939471951f628ca99c650c55cbaa4609b71450cabb2a32654c0654318f55ce31ae7f96a2a651c2d55712707f24ea985bd6750c8a4c196755cff394c1) (br 102 (br 58 (pk 7 11 0x2ea4dccf1270491164d87d9ba0b32e650c9f09b1ae679d65b850c788a19c6ba83ad372c2c295a19e2ccb083ecb724ea1855dc513b614ad48c286818859362ae4ecfb0f735c33c4cc614aaa4e919c60af3ec818f737449c50cab94742c33c718d748c7d9ca9791b) (br 90 (pk 7 14 0x7b8dd1552a63fc859ae38c3cc2dcff0b742ceb054cf35dc1247f9d69b8638f725e1973ad376042f65bcaf87f9eea185b8724c09e6a9a6e02d3cd470eb2461530b4f35d426ed8b0a10a5d450c9bb32aa9251c5332b0b5a0dd2dc3ac6781dcdd2dd0b0cc9ba04933ce34bc4f4074b584796e1a608f26cb59ae28e678b718c0c67198e1c6408922be4bc7b86b96e1ba4586b98e204713cd95) (br 146 (pk 7 13 0xfb24e05d6c45d9fe2ce49cd31b110b14748cfb31c42c06251a7640c9192f28e6789787fabe574aab020d34cca184cd8551c978a192f28e6789798e0921668581894733cbd8b694331d2738c266a193b18538c6989d99e7b8938b70fb51c51d233c4194a3850cff19e31c7b9c60ff54ca192334cf3) (br 114 (pk 7 13 0x28c3f2666c5433fc54d2f03f51c8843169187b8c13fd5d7d43ec99824aba236ccaaa2aa72455caab62c28a99470cf1f52aa7f95f266a1860ac2d682bc999fe216678b383ed475ac679430fb06f2ceab875a864ccff30450c8f157029d5f266dd9670bb9fe2ae67a16a195a0fb49c38c28cb326631d430998c750caa83b86e9c62cc7d8579aea3a160fe2de57d4328e67a5e46d95) (pk 8 15 0x14646c33cc10fb02e946859e215f3042f6318c73ec64c305232da998318c730cf30a399e48c40c85a861e22c6979ba1634bc99893a4671850d332aa55c31ca1ac679aea059a66c09132ee1463048d85aca7236718459ee21678854ceb0eb42c91a662e8a18f310b3c4054c11c918299b5a2ae51c33d4327a26e4f4d714348c4f53314738c05a71a5e3dc0b426616a6e2669e9e6ba8d882e92702d4dc678ff30471899a5e36233cf71333c44dc2848b3cd8518f0d733c2c2599fe0ff3048d9c63dc0b4a18e314348d7557485))))) (br 114 (pk 7 11 0x759870d33ec3dd5d2266943043fc7da5e46d550aea865552513b25e6b5bd12516724aa3842d2727608f42cd70cf55c89a5e25e04a9280c4d32b4e76544ec0652f23618e9280a851d0b25e6091b71406439c938e2a8e6c4715814948d8ea28e1435ac59c9792551d0b12f39c24e4ec42d2f12750c999827fb2a2356d) (br 110 (pk 7 10 0x5b4115951741e6c083aaea36858cd713725e3fc30c34cff5b448c7fb0243d550932164bca38229553fc35c34c59da5195554ff604953041f4b68574ff10b4dca1851cf340c1fe28e75b2a3e8ca8aaa8632aa392f14714735d035b4c101a6169fe60850cff3cc3067981b44150dc507ba860454dca18a1a4660aaa02142d75604b5) (pk 8 13 0x1833cd3725e0f34cc43d4327aba8af99d6943fc714e30d70412466987d06990a999e61864bc4bcaf897a667991aaa89794734a35ac2b7a2d624ea38b393b22650d0b04a85b88d40cd705b9860b74dcab95535cd308d44cf3030d9f34c2ae209c6143104aa8209e65a8116939c63e8ad3fc1a63cc5aca386b9e62ba7f9271f4b50ff254eb6541d66b86b95719e2d67f84b9033cd4725e27638a99899a5e28e798c996a12f0b48d61440c4bd2713312f286939fe2ae50c49c639fe7584bd473cd95067a4e46c1a65a9333fc50cb580c9475740e4c30998ba50c50c9996a654ff3ac6c42660c96a1862d49991a16aca9e6aaada16316754caeaea13b575250b71ae216999250f30eb39c9555454dbd00c87d90b4bc8d82480f449554a39e639c9507d2b44bc739272aa24e27673a8e92b2a1ce49c24e67a8e1275ac99985127494855b4f1)))))) (br 68 (br 114 (br 141 (pk 2 2 0x9397d) (br 152 (pk 5 8 0x13b0c30753ed23147099abe2ce39cc316731c57cae99e08a50c3ba9d9a633d573fcad) (pk 8 13 0x92ce8249fe1ee4c88508d08f1ba3881e9322152f075036bcabe83225eb087f823d276c4e287b8e69fe11e93a862660012641c624a5e2fdb15b59510f21615d714ff27607a2e88509d850c7152cafb3a5b442a5ec086389b99e19e91831c124eb29c7d8579867f8d899d0e29461feca96d1d47344ec55cff674aa8ba0eab089d8ff16b29c6890a9799a19511a16693aaa3bab687f838ada25e35a654b69feaaa862161370015cc51d6d42d2f55c00457c65d5727a85811e38a161fe9ea5ee2861830dad0e4b683264c9fe8580e4190d09fe3a847b8a2341ae49d0b33d2f585450a5859aba7f8438ff4bc7142ee7faaeca89b8af99e08357418675abe7f831ceb2ee14329ccf09b9d61d67d9773fd572c224e14e63855d773fc29ccf4bccd0390c68713fc0e20ca16b08af8bbaae33c50cff0668e233d2f71450c57d0b65449c8d514ad))) (br 120 (pk 5 9 0x568a392f0ea072c0aaa072ba84280aaaa668899556546556d) (br 102 (pk 8 13 0x4956cf31c4b08554f30155854507112f38c7b8bb818986096514d13cd750899ba14675885ada28615a38d0b25e0193fc97b6214342c38d2f5b414671ac2a2820d2f1ba3ac3ad235d47506996e2b468835cb748c7191b09194e344174a399e978f70b715a12f5ace30ad34c6b85b8e3574ff0b71c633c6982845d1f43021689796d5146957505192f5d45d344f321442c7f92f0a30269167f82dc7548c0ff064dd1c69780fc4925e2bc4f4c704938abe9e638850cb70cf38c7b85b4e34bc38ad69e64282dc710191ee38d2f0a383a1aea594515f26ed6816b2a79aea05b8e225e5dd237141c5ad584b5) (pk 7 13 0x3022da1f4ba96a246096aa96d1c512f6947d2ea4281fc19e7b957584b51432da428108af8e216e429a50b5234b6a8e08d38c1664286b91a51cf34bd4507590b1a651c8d8bf8979ee43c9951428ea28ca236264c092a1d42da1ae34471067a163fd6151428e42d451943a8f20d33fc42c7f891891aaa79b021f41d66c5955b416e8582290306d554f3045216d88a58f700140c87800aaa4c96d1955d5450714ff515612d4dd)))) (br 152 (pk 8 15 0x774ac2fc5f0a1a162fa918f321c39cdb04f35c4dc4da060cf39c52cff0a59fe658af94b3ccab8af9571574cda528a01b9169394b10b2b452cbf17f4cd753ac31c55c3cd3351c55d3b3dc0ee17d432ae21c6b8196248249162cdc50491e65f83cdfd2ba959d60e71249b8bf0f335d030658924ec51c9d9ce1fe6b9ee428659430493fc8589183189b32c11a24a86092296958bf31c26d0339c2546b8658c3206739ee5a83a92312351c9d84d84da461d6af82085fad617e4acc30cf26d4709b28eab875a7624e256b38b3a8ea29ce0921464d87b9866d9fa0da0da42d4512a28651c286a5a4642cb50a304b114c50b9a860ff1e5470a38f2799ee0b539c064f30f348d0300c99e2be5bcbf1ee0fb48d57147206a29fa46cdd) (br 162 (br 110 (pk 7 11 0x1c50b14b0b542d6d0790793fc85ac215742cfd04b9033cc554fd0eb0ca1d65a8a30d73942dccf42c16a2dd7f14608a2dcf721e394ff7141e428e3c9d640c55ca599100c87216e97ac2554e507717e55cc88e2aaa5b4fd1745d47e94325e43c8d8898a390b3f4baaae12e0e64e8950733940e4b555595) (br 98 (pk 7 14 0x154ecff1ad2e62fd0b12b51c2fc2885189a17342ca391a28e4cc751e41441e53b042996a39ee10a51c7b8429ce8190f0009ce28e28e1d4793ac6b98e0753ac12e618cf39c17e75a165a81455703d0b3b7a55d0b0753fd613946442d561161234f31732ae47c41adeb225b4fd) (pk 8 16 0x5b8619952d6a19330569d6a5835d6726605692e26e5d90333c12e7f8af31c2bc2b44b9fe17667986a1857849cb72866785694315e638419aeaba161ce35c5989719e2162da7f8f70af40c2ecdb0679ee42cc350c7e4b68db1aeaba7610b2dc8fa8e24e32eaa830d735b49e8fa8bb86b8ea5b446966b0830d612b40042355527a2e6b68ad05b91a5b56133d2f093a5e8d856893ae628644d5728e47c40c999674f439cab8e6a5ec887587598e09b104cf554b69fa0db33c2dc2dcc70972742746508d16e44c853cc25c5985b9470852cc51ccf40c49c9798e43ce704b0fd24c32c1b4f351c2e6468679fa24e5b4468aa96d3f547214eb06f16e51c2aaca8618d72352f394d1))) (pk 8 14 0x328174cf1ee15e26cdb0aa9ce1474bcb3a169380092735c8985552f028aae569fe72855cff21e21eaa8fd0e544cdd03cdf502e9e6229d6143214fd08d9b11d433cd29fa6e8f100aa5e05aa19dd036b4a18e939131febe8752aa7280c8329730dd26c555431fa584e52d42740ea7582fceb274dd0193c451c574a3b4205a26c6e8ca3da469ca1ae26c50c3cc7ea8e12e979ba5ab2a0d150cb087eb4a143105f53156d08d063bea798e701f16d274878898eb3f4dd0fd13b39c978cf09d374f10011273c46e8ca00213a7e84e9e23a8938c706d3749516d1273f4ba8585a538a5d4f12147d))))))))

set_option maxHeartbeats 0 in
private theorem part2 : ClosedState 135 279 (0x100000000000c0004100000000400000000000000000000000, 0x10400010411000410010010000000000000000000000000) :=
  br 180 (br 132 (br 194 (pk 8 15 0x17d04b9767f84b8cb3a465c5b8479975b43bc12e7d96e3ddb32c61de3ed6723e6d85c88784793a2dc5a9821de599ae2a63ec3349396f0f71b7051334ef4cc55c65d531ba7d9fe1ab54c819ce2a657cb19732ae19a6385cc8131e748349ce0d224cd73cd3f0f721e40c374335530d719a79aae9b839c5acdb62c39d9f081b3e62d5f4f433c65cdd0812a6738274f72f65cc3dcc7aa66d8778e758c3746d86d9ce3a50305397608f25c5f8af0b70c125c284bb3bc25cff08f3dc1458f19b58cdb0c10ef2066d9d217213a3ec5a9826ba6607b29c3bccd19e39c2ec294cd19e508679d219e36c63826c8535cc13cd4f) (br 202 (pk 8 16 0x32b66cbada1f6b387f86cd975b41967f8f35cc5b440d6757d3f167066a7eb6aae0fd36c36c6b56f6440a46b8dd0799663bc7d9b6da825d631734cc39d031031032dcb78fd3ed671030cbb6e1ae999733ec58c7557332ebaadaa385980a5471473cd731471e6cb828e799d21ee2e6a38db9672a63fc7bb2e6d87b8619fe6c8928db28e1b2cb9ce14725423ca5375bb07f9b256836d971970313cdbb2daaf843ce70d92b40294ccef0cb0a53026d9fe35651cf323eb9ac6a18738818669fe32eb5aa620632e798cb9f6a395f0b7b2232e644fb55d37) (br 186 (pk 8 14 0x1031e6d986d9030d73cc7eac61031fab98cc98f65d6d16326640c7dacea38798fb0ad2e6a995f079b6eaba6e33e306c582ecd92b459c6d8f30f32ecb5ae61e6cba860f70bb0c110a4b95f0dd3fc094e758cdb1532e61ab64cb985daa6c78a9a6e7d87b8dd1633bc12ea18cf0cf2e4e740c39a062ec8e5b2e12e5d96336c17e7d8ef17658cd90db35d3302eca108158cdb1ae39c26e4099e09b0af18e4a88536c024cf1ae609e6a78508348c19de6c8738a79b681832e6da9e9986b8e70a3bde779e60db2cd4308757d3d) (pk 8 13 0x16325c1849d36c254dd15a0a786a6d81a9ae5c851cdb28635aa78fb2c24fc5d8ad3642866584e8c73cc3ec08d51c853ccd703e9de678208208fa6e818e3a9d233c3fcdd2842cc3cccb0ff2ec2ec20cfb196678578cb39c6e9020bb0d430d3306e9fe1140fa7f9827d9b209b2742749703d93a7e831c4933c3ecdd0779ae1de33c3dcb336cb90bb14336c5f84ba9e1767d8fd0692b4d9315b50f31b609fb22c589f89fb16cb86c95a0f30a57354c104b1825d333dc58ccf0ef40c36cff1ce10279a9e13637acb83fcc18cbadea995f2c69f8738db16f5cd4307b0972061d27f8f32ecc0864cff2a60ba8186d99ecba9eb6865d370d95840db0c5031e609711465cc0b1e58c6b8d94cd4f5f525)))) (br 192 (br 202 (pk 8 11 0xcb86d5ad0c731ab3ac60e758cb9a7e4e43fc9b8418f31373fc6dae626618d58cdb1feb3aa613335eec9cd14307bb96a98a9b5666d9703480398200a5c82c8b9494db0254f71f66d84e96338c73ad61c630473471a4a7fb6aa78639870ff53cbb8a79bb58c58c50d271733fc5cc3dd8317358ce317735c60cb19ce9f832d031f626e858dca66b38668e71ab30c7d9330d70591e61dedc99a7faa631a5dc4dca79bb58c3cc0456d5976e5531630c74cd6736d55) (br 170 (pk 8 15 0x1045798b0e70c753c6b96e1ce58c85b1e0d73dc50cc73fc3fc1e6619d20ff3dcd74cc30c5c89998e266428fd063a66609b60719bf32ec7b164fc1b6c987f9273724fd9750c3cd7318f1fe082c387985d9fe7d83dccd1872ecdb54cb180e5530d98ff54db907184b9b6a78d707f9e632e3bcdb366a9b261af53c316a7aa658d8f4cc4fc2a699899a7e1967b8c73fcb1b06e6840d532c65cc6dcb1b361b936dab1973566cc3dd8f1fe0af40cdb3ec2dc6587b9c60c163ca99732c66d87187f9ee6b885ace99b1a2ce1ae49cfb2662063ec858d99ce5b854cb183a5b74cc58cb998b15632c71cfb2169f99a0053346b8a99967b84fd33216639fe1253342bc228998c7214c10d724a748778c72063dcb936db5) (pk 7 13 0x3796b0669122d6719fe39c5ad5f0b59122d62dce71973cc38c35c659ee08526e50c79912284cd3fd530b71ae38c38c6b9e604a7384cc851ae2dc0d4971ee1e6638c13fd4f07119e3fc06a4e90314f31c7e972628cb862ce306da66cbafa73431c2243dcdb4cc3f5031ce38c142449e6da838c8914f2dc39d6b10b36c3fd971ab0ef0f36ad635ec3ec3fce91ceb3831d675f4b6a862c21e657db54fd25))) (br 202 (br 167 (br 216 (pk 7 13 0xb99930bf0ef25c31d730f59b62e6bb9f61c73bc3ccd3b0a326da9772e6e5a6634e1ee40c36db324ea9b2e2a640cba8c99034cdab06d9365d465d5718e49c81ad61b63ec1fa6da061b6798a9ada0c702540cdb6d40f76dc93aa6206c5b2e206206a998b6ac6e401cc700714a31cef0dc9b67b8dc9f6182818a38528c136c2946098e35cf34cdbb0db0618de1de639fe24e31ce70db1ce818dd004bd662c16422439d7b51db53cd63) (br 256 (pk 8 15 0x54c64c93ad62e6bd8738ef0dd18e6d8bd877b6e49cfb1730f764cf30668b6136608609ba0b6748e705b3bd036ec6ecbb90321c5cc40cb9af65ad371ad047a06b383fcf31b736c6dd6b336c28eaadab187b8a980495315358d8b7641369b836d3740cb1b0ad586e5bb35e2c6206b5bb21b74dc4dd6b2c6e68a195319b58d6d634416c99772e6012d597b0dc99a3642ecc707b1673645d8a50aaaa6608c736c35cbd83bcc70a535d8b3cdbb02ac6d98e634ff19b34e62cf358d33) (pk 8 15 0x2f67785c9ee1521ce36cfd0e71b65b8a315e00e0023bccf0d739c224dd0609fe6c976326939f62be3ec49c639ce18e7f87b8cd18e1d25d9b6a18d5849b1a31c6ac3dcbb24e5cde70db93a13aa98c75ace3049ce339c30cc69b60e337459d8d0db31cff58c1765a85599a36c1820398e3ce71825cd909731c6186c9c6007334db3bc28c6ec609b238c6ec4e8b90c112e6c9b67d8558e309736cf74cc6ecb18e30a53746346e98b1532f662cb394a0a537463a8e2c6b59ce0fd29466826c6394a6082bc553a401c678a52e4db40c6ec738998b1b6ecd8999f6266c586baf607bb66718d99ae36ecb844b1a5287e89b99a35c638e936c35c1ae4482aca9374f7003976639fe36e54c0128182ad33334638e936c61cfb0b9ac66ec23c7e8e76d57b51cf3))) (br 147 (pk 7 13 0x3ec9cae60ff4fd8b085aceb196b16757c32e5cd0b2d6ab82d5970aaa7ec686684e4bb6e44d84fcb51366598d0c137427ec59b27f840d735ad531b70cd32eb5838d9754c65c6ec81b0633632d6321630a7dada15332cbd9032d60bf31c6ea163ed7351c3a4778e31061475b454d8b0599c64959739c3746c8fb1c633c554639ce16d51d830ff0491ceb5b1a1b139c2bccf65c1cecbb16dd85296d1ad1fe5ad8d58d43) (br 127 (br 146 (pk 6 9 0x1770e931c878b19330e34fc4fc3354326e7b90f0cd0cd50cb393f31d55197196196748e30a336c4dc3bcd73cc4fcc385fb2e59c9bb7243d53) (pk 8 16 0x36e66ccc9772de60c65c62d0b55c294c5ac617661464daf0fb0e31363ed331b6cb852866a7e16a7b87bb3e64dbb0dbb16b1aa605206e6d4c8b5a10b335850998e31e636ccd294cb866ad60cb33438c99ac69f83dd3f54d730e31733ec36c1460485bd7331d0b1732de7da8e54d6723e0ca0e228e7b9e628e7d90b0db2163ed574dc2ce5dd6309b9e66686e98e43c42c38c59d8d0ef5dd630e33dc25cb78e731c28e7787d8ab09758c9b9e60ef194c7334b51371b61526390f07bb762dab18cbaee31c8f99a52a861de50c5cc1f64d943216458b73641b6a99733dc87813a4498e43c0fb54dbb18e47cb989981a9c69f8b9ac606a859b25d800edca662e650c50d373dc87b262161de5a83ed530abb2e1b6d791f4ccb58a190f0f34fdbb06d9de60c8fac61f636d37059112858ca21632c4cc539b606a71889294cd0cd1ee09b38d6b2c60d938d0b4e555)) (br 182 (pk 8 14 0x2c60db365670da986cc8c2963163555391bb066aaab9879b0662c55cafa16366b1a7e06cb2e85830ccd6ec61cb7b3630e19acd88196f42c3dc819336ec2070d8d7a6614a7eb0a0ab3353f5cc33c3bcf30f72ea4ccfb60c19a5a9331b627eb986e86ea16b391f58d470d72c630669c35d9b35e59c69cd799b5cc4fc3cd33206cb8db8418619b6818db9ee1f61aecb99b4cdbb16758c8fa8e18d5d46d8dca6618d39e3dd336ecb1b66a98638c99ee2c65d83b8509ee36a1428598e668da8149c351c5bd5327eb98df9830e199aa38a3b6218e60c59c3dd5351ddd31a3e20b53dcc3172da9b96ed43) (pk 8 14 0x50c32d471ab05951cc69b61b66346ea061b62e69c8c5a7e18e14a718dd0db3f438c7e83f57331c6eacea383565094738c59d8d1baa1a1615540c60c3754759c2e54339c1ab104af8db2aa186c8a6e2aa05f8d75ec2d50b2bc645751b6a3ae61b6c58a38d5b163565ccc599aa19e647c40c8799705296a326858b5a7e6647c43cd3f6d44fd915cc2c66d8b19932e6859331832667dace10b60c36266ae61aeb588fac6272db866ace173334859633169faaa0295cc4cd97032b5a60ccbaaa001d0351cef13331a79ac6a195f1631b1322b991f55d77))))) (br 222 (br 194 (pk 8 14 0x36ccd58c8786da065ec9387f96d24e47d5308b2c254c3348fac621693ad60b651c42d3f07e9b660c9f82caa6b681894749cfb17f18f1b365cb9983336a3957035ccd37272d973660ff3359b0f363d53085ac20c363c294cd8f721e7faa6c58ab90b17f3cc3cd4718b2cea990f58d330e32061c6998f30f358c1feff8b3ac61e6b7836d6340c7e90f0cf1ce93aa6928b996309bb32bd881ad666c1c67b8db8c531636d030f72f65cc4dc6da067db561c624ea98f30571b662cb5a06cb86ac712e6206bd87d81a9762e421429cbb206718bf99b0cd3cce91d335672cb9838b362ecdb63c18636cef0db38c62c0259b3cd634cd4f) (pk 8 15 0x53cb68b90b69862da40cfb29e548b68ad2721522c69ca9e6c8b691f0819e620610279a6643c1e6b6ac61974cc879fe32e93aa6081144818d918b2a61e6999634fd6112718b40c40d6b2861763a4176b69c635c25c638f719a1d25d9b60f66ca666ad4f49414f21453d570815ec62d670571972d6c5aa66681de999370ff1dea18a1a160ff53cf3335c116d3042c69b812a8600aa780280299ad89b22d63fc1ce939631c15b4b3a8e4dc5cd573a426ec18abaee0052d66cac6c8838db11e647cc88645631b149d530e307b9022e4db0973fc738449e6a7a4a1fe3642daa984dac61b68184b90353cb9315b5)) (br 182 (br 218 (pk 8 17 0xdb50c3a43a85f90318e1b6608669e6112718e92140ba2c8e9115330e90e31d2229861fa11e0a626cdb1c66681f49b0d238cc10310db41266972364229f6326382718f8ae62aacb8a98858b951c54c60d47704fb13f286336a39c161c5ccb187da7e3aacc8719d566c62c9998365db15d451c6bccb9990668b29f8b98619c637473a86c387f8d7081334fb09b1c12243342ecff38c7c4609ae998a189faa66c832d470ab3364fc6c54361c999d25a835c719fe36c6ec334e7b2ea38d8a7e1a7266a398626666c4cd832ae13605965c36da76c5533ed850718f34cc5cc738a19fe1e63647393a7d8428114593046c8348d917208a6093a6d82eb361760c73fc738639e6cdac60d93ec114f70fd40c174819ce3cc1f6668799ae1f66e8a99ce2666c96adda9e14f1646b833cef1b61c96c4e72e40614cd4f28614e3ed3f364c5) (br 194 (pk 7 12 0x1732a61cf39227ed88165b160d470cd172a99f635e3eed9910b720f364c6cd976c463c20652b3266c36266b2ea3835daf1563ec32eb784eafe60cb187db1e7990b4fd331f536240c878c5899aa65ccc19634fd251b90c56c4a38275530d893ac98cbb1e9986c5335cc4cd9b14758d4f) (br 186 (pk 7 11 0x306a386e54361c4fd251b30db1473fdaf4cc3fc51cccbe25f88fbbe15369c63c495536bc28ec7b82266495995cc4cc50cdb0b197e24e6649fae666d471472664fc4cc7d97e2ce11ea393f36439cb9755b118718b4cc27e7faae57c27e7d8d7a66a3899b3227e3aa9987db06d8b2e28633263d732c60dcb82cc8dc8c9b82d79b14cc2e46ccdc8feb827db1a65d4f) (br 98 (pk 6 10 0x678b90a935c878a393f3642be308618d751de92720c72065c93919128e1c49c9b2d882eccb8c213ad88308519b639d0318e2666ca9e1b20a935c6ca7e1b1645430bb1ae36454d9753d25) (br 146 (pk 7 12 0xc785f8e9112b38d8ae61d232e7184b9e61720c2cb9611c66d879a0636487aa61b3584c58cc87d8f36bcd8ae636631e998d99a75bd530f31fe54d830a557c4cd634fc57c3fd831d55bc58c382aab065bce31995cd430beb62176d7838b8207b93a6d83a4db19335c6cb76cc86bd5563c36c798d70ff1ae14a718db31c6c8db8ddb267bb363261b2dd8ddb621fe3cc26625cdb40c93aa62a649d9b65d4f) (pk 8 15 0xf760c60d432a6286b981150336cc5838db718b1bb32e645b310b0d91c642cff1b61fd0c58d6bdc905f9f63666bcbf9c635eb9b823ba376cd87f88599a43c81b2edc836c5d1d2cca6632e67cd384cc47da7755910b9a8e36699b820db334335c1665870f88ca65c9981160128632e206cca66dc8304db0c9ba666b8236e36c69d7315358c6ec0e2e0b5e0036ed974cdc953c62cb98d98819b6a9861db72e61b6a9a8e0ca42c284372329826d82e97219a7483724b8209827f90b3653323e2a653c50c24edbaa6a391f0639721b63fce900536533775b1)))))) (br 92 (pk 7 13 0x592ee7d83ec3f27d9fa0a93ecf709731ccf3bc3ec30c32cc58c749d431f92a650c63a9e1250439522bccf0b5a4a63a9e8188786196b40d6339c1fe658c71fa43c53d030cb33ce918b09d53c2bd770f719e638578c714a33cb1a0643cdb03a943266a795512729e929b21de1466d8e918b26619674833d4f36c8509b13329e24e19ea789faee7d9deba82dc67a9e0ea7b87f8b1a661b6a79de19e74b0a0b314332c7d9fe42c3ecdb494cd) (br 82 (br 252 (pk 7 14 0xfb28619ab58c38b998750ca9840c664cda8665ce75ad270d69f63221b6c699750c1ee40ad6bb867d3d3aa32eee9ab07f9ee1ae939995ad8b087ad6b18724cd0ef21eb1a6609d734c505128e7a44f4a3a4e19935a939635ac01c392039de00e718a39671c636c87ac699b0a1fe49c2a42745dca9645d51272ee2ee47d9f7343fd9907121e58c938c58cba4e58d3f61525) (pk 8 14 0x2c9822ec09ccb03733c5dcb1a16779068692c210642c891422a42d67f982718a184cc59133304a1a9e266b19773cc037204fb14e0a231cbb96318f2c69991f1a4db0e30cb0409fe7d90b3bc2bcf30ef0ef3ccb1a662c2382266b08b3b62a78cbaee58c9c9b6d68bb8a1a4e106a787d9614cc304d707d8d22c2999b6ea89f9530a9c1a99854ad62aa54db1038c512f651c9f9f654d9f0f704d9b67d8af9c63ce3ce63cdb4cc26d0306baf61614ccd893a31640299b1e3169b9e6a782167f9f653c3ecd70a39f677a4e3366acb585cdad4cc1e6a791f6c56361428420469085be254842c89152718879ae02c9029991f36c72453dc1754266b19270679c636c65cf353c8353f61525)) (br 194 (pk 8 13 0x14438d6b0e34cc3ec7190b5844cc12e99b2e152b58458cb2d63ed3f54c1ae1f67790b4cc2dd6b362aa89f8bd93f3ec51d0b67c20692881ad642c27a859471ae2ae51cef3ed270cd9733bc2dc16a428b72ec618a33ec31e549c62d63ec1ae28a6e6784e8999ee38c7782149b0693bc8198209b164639426d8ab95318b40c54c36c7db2657cbf99b3162ae0ab1c59b316c7a660d72740c638a8ebd9e6a78d892529e51c998a7abe1122ae998cb13f42c42d473bc49c32cef20647ce90bf98b28e9989ba4a0c71aecd94753cf302c9e657c8584b84ba66494ef36d63) (br 146 (pk 8 13 0x7b90318f3cc3dcff20d49cbb8784ff4fc144e49970891e663c2e663c9736d4f15331eb1a661ee4fc61d632eec191f0ef0ef1ae798418a136c598725f13723e2cd8d99b923ecc8bbb56fcbaa11f3061431c4e362c4fc93814ac6b988face27e5dcafb2e1b640c998999de38c7f8c58fcb2e79a9eba8c59771670f31c6a1ac657c2ec38d2711f31659d6354c3fc6ad771732ceb1a7e0810a3284db0db08f142999ee40c21ce305b91238cff1330ff224f353db5) (br 186 (pk 8 13 0xe32660ca18299aaa30647d5311f50c50c9e99767c60c216a3ae6186a99433161861527d9de0ca6ba4e0653ec508284ef25c1a4164af1333bc819821b61527d9430509de1b66b8e3304ff0d89f61c6b583dd534dccf53c6bcb598b32e1477e54314759c9983ed932064cd4f063d572d6c58c5a864cc62c818c5a66a7c020ef266a78a7a86d8aee0ff2861de4fd730db59d332d61b61b6778719fea791f58c33e2c899a862a47c577032aaa5cd631390d208a6784d88346528408af89392546b8690a1c0e429822fa51c4cd8f2244cca953cf3) (br 170 (pk 8 14 0x6584d8cb36c63cf30f708f3bc6d8f61f62d4cf0f31b69c89983cd3938c1644a9b65087987d9b61e69c9821c63cca9040c1a1fe1566d90f1c4289b235a31e3fcb53a450c006609de32c3041c4d93ec73ce30e31033eccf0bb9633bc71a1631e2867f9632ee798ab8db98f4cc4dd030ff67c64c81b160d2bb96336c14438c60cfb3fc58d0b1cd3cc42c7983ecff53d3320d18e3cc818cf9fe5dc4cd6336dad0ef1771ae798e90d936c1843fce91b660baa3287f8db90333e49cfb0f317e26d4f14f62c27eb1a661fe53c165270bf1f6679c612e2ee40cfb26643cdb02ca6632c266559c61c66787d87da6640c58c58d33206349b61de36d3921e0373ec165333ccc116b1273fc58cc5a160932c64d90b18f62cf322432ca184b8a794e156a1a6607f98f58d3318f3326b54f3cc38ccf3a485) (pk 7 12 0x15322459ccb844b62bb8449572a662d2714317e382b98b9936b185d87d831c932ec8516e0892149704097667a9e2e650cab9532be112c58c397313359d6307b1633fc67a9e7181c8019f61f68587f9c62663fcf335c2ee1a90b36454c9986597750c5dc30d633cce9)))))))))))) (br 110 (br 132 (pk 8 15 0xa9694c28818a396b17b33c26cb19b63fd4f0cf0a38db53cb39ce0ee176a79ee1967faa6ba85bce71972de7f858d4736c54c59d4740c166b985a8c554c32e5a87b90324e5dd750d9315473ec64cb1833cbb04799eb58519b6818e48b995331e5e5751976141b65198a7da9e0992d436c4fd635cc31eba8ff0c536d4f50d6d0599cd0b362c4187babe10453dc918b2be20ce4a064089d8853043ec4ec4102f194819521b21ee36e329032643fca9017952e298a0a32940e6659fe3dc2a449c54946146629f614633d031632063dc0fab58599fe1023c47b94a9381f45b18a7d82e64aa4e35a364fb5bc364196df8b72767f8659ee1467d8b5a06d5a8634631aa185d89318a356a19f658c204b58d59b613262a06a7b4a3162ce7f8f70811522d6518b7af67d8738b3ad681863c6d8b34ec5e43ecb360cb1aae2ae1aed5aa635a35abc8e8b06306ab840cdb58d4f61561) (br 176 (br 170 (pk 6 8 0x8599926444832eab89db1a7d8b193b5e4a91c92d431c8988d8a79ee5288d8c68fa5a84fcf711b1f461099305d1) (pk 8 18 0x38c3fd430874ec799130ff1e6a787490610e53ce4b160b657862dad18e24e06a7f9b23884096629e3cd490c713b4fdd11ad0d6b1a388c723618d3dc89292528c696f0b996b2064ed8d0fb5bd3f0d1b1aa98548c6b4661d570a999b13b6bd8d2aea7858a92b684fca31530ff50c2bd0314f31ca91e21760ff264fb2166c814652952365c53141e67f9130f307d50c9d9862763fc1a5ab18d744184608f14fc1a5495ac3c436cc11131fe6c878b1aa78d187b8789e640d4f079b523c53f5e40693cca92062062165498e0aa7882a8fb2166c98a0b707da7644cf11a905b3ec8987993b0f353ca19ee3093229ea481767b8c24486b9492861fe0b755c7b9f61eeb5a7644c3ec719432c635a7991b53ca9295a50c107f3c440c71871a7e638a787983cc518e31f654a761c6a785daa67b88998e29e7894a1ee68c2de7da7e54cb594f5b585)) (br 164 (pk 8 14 0x10b18e43c5b425d0b0d4ada54c5b4f33dc6390f35c5bc2a6738a996f25428cc52aa7d84b93f42c1529f95538c136b58b797e306538bd98627e59cb7a86638b59530a716eaa84a885152719ee43cff061d553fc7b85284d96a16a2ecc338c2ec31ce30b6aaa73865818caa9822ce554d930cff50c39c60c01cd959c38c4fd73554fb0e30b501a9e25286c9fe2ce11e7197332eab95f65431c28cd917630438c5daae57c304850c7295a505dae665c5cc71aae18e2ed6d5d42fc5b4e30619e216e6cae61672e678b26aaa169386c8af0f1306ab86b9533dc5b5271fe09b3c4a99b60f754cb586394a1ee7f9c614a2f67b87399714a5b5573cd4f) (br 170 (br 182 (pk 8 18 0x4fcb5829cf318b32c32d7316b31e4fce30e36dd3b0cab1a5d4b585db26a98938e332616a5d8a31272a5430278e368c2bc9db1e6dc362c9aa6a782ea738b9aae316519527d8db0b50a55ac2d4baa8e0b67d85289397619e7da9e24e17ec98a98fb26c7482d5b76353b0a908128e4d82058b294a3055a9e19e2ee7496a28c66d472bc6d8348e904510b28e5a91261a060f3224748db0cf60d1b0a1085216448990e321610a5a8a39d216a4cb320850c340c8d91214321499124206c68990819ce5aa720cf38c38cf70379ce818d72265498e32e5cc28e5a97938c1a4fb0e330c6381bca3a06798719030c7214db30487829d390a93a4204750679f630c7183ece31867f91b21628e10b124ff18657cba91320446c859121ce16e858e221630c89828cfb10f30c970c5a8e939390b53a475714d9) (br 82 (pk 8 15 0x128c61cc721e4c83edb1224204388898ff66426450c85081832cc9122e657cb1881af2236e89914e4b5026cbf264448afa360fe46caf0af2364e4a31761127b90f1842fc104e31f61461ce33c27ce3041132184448852fcb54ec26428c5d0a30bb33c79ba2a7879879b068d81b8ca8c79c65a85aa4e1e66b816eaf98b2d426ca32aea79ee0412260b539d4f38cc721e5480fa4286d8e228433c614e4276799131f6079b2a679462bc2dcab85ba9e0ba3ed27226428c726412742c799320e355c38d273ec89855cfb1953cd4f2a4f1) (br 202 (br 84 (pk 6 9 0xe70f732c49ce30f11467d867a0600549d0b0e93cc5ad13089113204226388899022a82ddc51637e4cc98d1f4b5) (pk 8 15 0x3dc4514643c04155d270cb31c31d0321e20631c18ed28fa4a98224e14631d0b0c726c2266d88996e24e638c68c72546915708231ce93c4126898b70992d61aea38b742c38c26c990fb09f16e85849cc138c7d3fc5ac01426c3fad67380096b42c38c38d0b51c27e49cfb13f16349c4780294671828c26cc71ae2fc9942cff254d90e90e29ce19e28d6b0e30a33ed470718d751d0b07d2dcd91d42ae3dc3c4bb07f8c25787b98e7481a8fb002ad673867a8e1ce5b8b58518d751c5ba160af124618519f616e859fe6c8aa08a50c07230a4e08a40c9b1731fe176b596313f3263fcb1a860e3115270fb18e3cd0b22464c3056b06cb260c3115273fc64ccca8e4a8a3842cff64c5d8e21e61c41ce4d9d23a8388ff2043fc2a62290323630822b32071114d91547242cee4b8a1f1724891f4b5)) (pk 5 7 0xa358c2dc54a360d20fe549ee13944c1dcff31c18e1e6899525a90f)))) (br 182 (br 98 (pk 6 12 0x3cc58a7219643c1fe1e82490a05a53ca528c2160c91331c990539e654c13651a9e3ec53d4304d9468191b11331c879521f62a41f67390b22614f0f5b50738c33ec4fca1a1644d75264d9) (br 82 (pk 7 13 0x46d4f0016640bac28a7b3242838cb5079b927b857a363162e90f184890f70016641e65a84d9461fca18a7a3643c6109daa653c8d80c91331c852645ac32eb5aae17628cab8c70252d54f061103236644b57153914f16355c58d4713f20f53c4fd4772453c55ccb0e331c53cbb1f646c818ba13231c81b2211b6546dc8191b54c1755f0cabaa306c988db3e20631c1c4af2bec695753dc515f2a6206a384cad628e7d8af9632aea7b0a43ca9) (br 66 (pk 8 15 0x2720d72ec7d91b53c40d470d19472ae2aec5952c8864d530e71fea78b3a8e7484ec4128e15ea782dc7fa9e206a3b9214f7249913f2a62e6a18b3a8e74b6a16b55c5cc49d6b21e59cb1a8e12768c264fb362a98264ff21ea187d8bb2361272646d96b2c61e68db1a2d646cc71ed38acf9570d75e463444b62a7aea2ae27ea98b1903216a384e557071ac640d4721eb585a90b23e16b4fd536c427e5489daa6206a39f62361fec980cac628e638cb963226cf85cd932c6d895753d85) (pk 8 19 0x4e422444ca940c54c7d95721640cc11032261433fcc131c2a65395729e30c5bca394f13f29eab9f61f631c5f8c31ae85913364878598bb1e63dc8987d9132a4216dbb222fc6bc6bca938c38c8d8f70f72a58509d9c61b27d90b4fc1fe71a720e32063cc85a7eaf8408930f72dc2767184c8a932cb78fb3fc40c5cce35ad530fb0a924c46c7d90226438cb70bb10324c409e615f0fb2656b10227654cb739c58c36e719ee31cff53c3fc38d270b79933fcf716b40caf8d984497318e7f96b58c31c939031272067396b1752ed4f50c14f39d4309b0d949c49caf18e71828d530a908949c579c67b8ab8b78c328c938f73ec53cf30970b19b293838d2731d0b0ba9861c666caf40d472d41ee5080c8c309b40c8580c8f73cc54d1b081b6244c40c613a415e818a39e646d392d436224873a9e3e2a3833dc56449c8619d21c608f1f4fb21644d7536475)))) (pk 6 10 0x3ccab89b887ace2763cc49ce355c6c4628d894aa795f69478416ae48389e2528548996a5851531972f2a7861c89aa658caf8b395f5e43cc3dc7391336c284548d91543cc7d0c73fd4f6a575)))))) (br 159 (br 133 (br 108 (pk 7 12 0x1490652c60e3194ff5d41362e44c9de2ce2e4b685c96d204679473ec26c28c584449767d9fe09f1572bc23cff3ece35545549d8578aa8b749c2da5f99a71858c4d85d89b2dccd3bc2ce5b43b9de50c448aa9362ce50c2255538cff2d44ec2642ecfb3fcc5) (pk 8 15 0x59c658e294e102b196b13b3eca18cc82a5670b95b42a462ca198ebbaaa18b5d4b38e8997272bc862d931974cd6d55c3fcb68b3af251c6ccbf58c4e45b53305a952112b693d2955f0611631fe5483fca50bf6145494e0ff1a579065952266266c29127dac201a96a28ca50b52dc2ce5a8b3aae57cb0a7658ccf3bc14a608284c70c7554a38e8aae9c819831cf357c304a115716a4181897e448d998f0892cea39610bf28ebc8638bf2865856b58c664bf86685a9d7525670fd0b694a604b530e346c185ab16af8225471ab36663cc5aaa5fcb38b39475e5632c218b5542fd613ed270cd18f58c6055f0890a733461d570c694eafada31ebc8b38e2aae7d834866878aae7dac29d858d611630a32f23ce44aaa1062f27daae1573ec2a4ab584cd3fce3)) (br 127 (br 108 (pk 8 15 0x72d624e719330e350d4904dade1125492719a19a558c39731bb16b2667197354c5cd632ec12e4783e98226454ccd3ec2ce71a724f44cc1f6668f3b7e2e6b5b7a0fb16440a122660dec38dfb3e5bd6d0e30e33a457b1ab096a12738c3469dace5dc38c4cd830e35cd790ab055a4e06a5d93938d630b98ef4cc0644ccc105a982c88938bb3a4e30e350c17611a719821972d471b227dada0e92d4224459c61c650cab177173286584a33eccd172aa82a65a9632ec266d19552ce5ac555432e60a725c6a4bb2e6a98c795a1de352554b6976609f61d955caa96316b0613ec274ab06f2ecc138d7504b8a33ec1ce2f8a48b6ac254cfb2ecc5) (br 113 (pk 8 12 0xa32f2069554b09f628e0892ad6317354c3a4b6ac25a85096b1632ac49c7785295235e276c384aad65083f9431c32a4ab28c306aa8aaaa628649ce90bb22408e458584a52aca92d42a4524a18584a52a4a33ec052c3862c8b0a73ec584ab2a42ecef286998c381fcb532c5cc3bc832ec20c8b052946106579f6ab99a0e926c1fccb0cb1122d8b59422a65e4266b9aaa5248d0bb153292658de05a858a66b9aaa0a94cc5cd6b584ab0410a958411d572aa2a6ba94939cf7) (br 115 (pk 6 8 0x2ae27a05ab6aa62f25b56305aac2a185485a93d2c27d9ae05e39a555531492aa16a5556150cf705aac258cc7) (br 116 (pk 7 13 0xb39732f655c29c5b89727a052b9a665d82ae52499976779e62ac26655a8612e1365a8c119a19a19a6bc4baa65d8334c2ac228eaa9632ac1065d8aa9569d854cb993619a5cd3b095292bd8b9899aaa58cab3ccd70d58ee2c2538d70ef2ec1dc9e80d5612aa1569ea867998e32e162b98598c15849e855cb7aa61e616aa9ac24f58534a2a6928638c58b533460aaa524cb) (pk 8 15 0x1044f53911252416eb093d0c15242e6b0830ada58c894cc4ccab8a3805aa65ec0ad571cc29ca3161053a66a4899957292449767d855cb31391122c2bd844a662c2ab9769d8928a10bb0fe4e4508499525a81dc9310e17b51c2863b926518bb3eccb0bd95317358cbb0b512e6684e4bb4ec1522d56d2ae59c2ed6106709325c5d99a13619a5d85850954cc13ec176a99962ac26658d6d0c116ab093d0548e618c14a5492610615299a760b525c8b1962accd3cc1332ac2ad7b0ab5cc9e9e6639ae12e0852e6b09552ac0ab12eb0af61522ea5aae6798cd89995616ab985caaa55d3b01bae60bb5ccb508b1662ec9754cf7))))) (br 121 (br 107 (pk 8 13 0x478b697b1492da7e9f61815ed2509299a304604b6aaa30219ab08ddada4f55f17709d366b6aae9985cc5cd5f5b45b4ab84caee0c12a57b2e6b0a1226625c3348497e212c7ac62f21125a8498ab03725c274bf9792924584b849906608459129984cc4ed5f1332dea99635b4a49fa2be4cc26c4595211e4f49905a9524b8bd8bb97b2aa32eafa6654cab3dc2ac22c99065ac62652504c8359524b8bf0a92ad3331ca51330fb5cc19ac9aaa4242eeab876c1518f55cba96f54c5d41fa458cd3ed735b432c6957b18a5d42ad6d58d47) (pk 8 16 0xfe16a12e998c72ae5d8cf85fc9717f3dd3318e2e6ab95317f30633ea997351ccb05f95250c50cb99532ae2a65cd473bcfb07f1760cb2d4c72ae50c524b09435ec15eab833d615eca19f628e99aee1523c431d331ab0e91c6998bf6cc28699b1e2ea196b6a8eb1812e5dda516658c1ec6589b2c6548c10af1361363145a9855ec2cd530f158ccf0c718f6145a9d233e14a31db331e196a996328673ac21de39cc7af21f62be55cb19260de39d8f5b46941ce7dadaa3a1216f39c1c699abe19aab899865c9732c598bb0b333c3ecf10789ee7180bc598cb424789ceb08778f11776ac3bc3dccb4cd550971331331e2cb99a5b419e4baaa3dc5dc3356d55c55ce324c33c7b83a88496a4945bcfb1e2314e70ef04bae6c38b69ceaa8102998c55b5576cc5cc32e2fd5706f3dce363d3b)) (br 115 (pk 8 13 0x6396e2aa928b68c3ac22c2b5996a18ba81f4d9176b6961092aa6a19c6286818b0851ad62d62d6a19967d863cb08a3af2718c7afe5ac5accb0a52d6a18b58b59965cac60b52fc598136a9ada18d54c2a44dad6b09f616b5842ecb0aa61f65854336416ab098e0b35ac16b614c6ac2316b6aa60b718b2d5612daa18b5ac665a121de2122d651c5acd9084a8e7eaa67d8b196b16d2c66c9c66b86456f1c518ac695705bb1a1c6b5abe2aebc8a98bc9c615e818b79670779665287dad62f22cca996332d091e21096b42dc6f56b2da928b598a6cac216d224c284c8a31ee3c4a518d2be206b39611935e4b75553b) (br 125 (pk 8 14 0x214b516d55c5ccbd9e22ae718b58b5a860f624a4d8af5b4d9066ad62d6c98a48c50b51fa5283354951c3656b5cc64c3646681494a5ac2d5472deb9ada093584aab0216b3f4e30b50549fa2d4668bb21c5d4d9302a99ae0c507331a55d530b518abd8d72d609255cf10b5a4a6cac22ae0c565c3648154c264bf96f2e6a384c8c50bb3656b5b5091672e63dc3f4e31e21b36ec184b33640d97156d2dea98528366498cd087294599de5a8c696d18d54cb78b3365610718d95b43c56755cbc8365615ad3b) (pk 8 13 0x18115f5b4938f128e1091ac1363f99a36431ae28f132c4941665a925584b68c99735e4bb4ec0e6b08b5a4e0a52d4d71c516a5ac16ab997628d3b3dc3c424c0a49294a24a6685aac6172659dea18408a115251c4f45194a28e5c8a996308f334bb0651062fc5b55316d2f2af83f84248716e5a8cd5853b15516b5845acfd3c5031432c6106082548a38a9963146529823c4cb0831572bc2bd5f2c20a224e3349316d05b4e457ca91965285496d2dc40d612d43065cd550b757c3356149430478af29d84eccd5ace3)))))) (br 194 (br 176 (br 170 (pk 6 12 0x2f24cc18e54ac62364ccc11133c4356ea8735797e47883ccd1af24cda50831fe42c2666b9e62667488586798f2a466ce93bc6d8f158ccd04ed9f13b7e4cd09998e49c346e499ab18abb4ae882e82a58333599) (br 169 (pk 6 9 0x63c2d4cfb0615671cbf9674cc184d18d1b06212d5858d7d1763921f6cf871b567f858c971766d8f14cd570d71091a74ccb58cd9af372a78a7a26d58998389d11fea791360d7b) (br 167 (pk 8 16 0x2da152849ae112718d296d042a12529b62da5e466cbc9c66acd182eccd060b36718718578bf34666ccd0cd69478866976798d29a30f737266c295a56acdb4cc68d1305b9f619e738499e61c6334ff60d5703485299a19a6090935c3a27f9d20a5264136314609f6849b60ef3fc6d861878a661b6819136f43bc1c4608f16f4a50f71f61ad6953320684b561b637a334c30f71869d8425b71ee1a535c0259b1ee7fa661520313348494a09b334c11e2798424db40d7919937a42466dd160d7b1030533cc74c214e31096b58b0f304b9b673b3e1de0cd1bcf30cd38d9b0a51eb3fc2fcdb0049b60127f8d766d330db10939c38dd706b26638d9b6ac67c38d9b60d63) (pk 7 12 0x46c33ccd1ab030b567787f9c63a46d8f74cc38c2a45a899867952718d5854a6660cef1b6668678529b67b9f602e9c6528549ee01a9f62fce31ab3067783a9e6346b18d395f0311f6d295218233ce93357904b9e6082598bc8b32c6678679d214668c144cd0af31edb8679335bc5ecb32c66d85996312716651858d7d33c58cdb39d09)))) (br 170 (br 92 (pk 7 13 0xea3a43dcd709d8af2667d8f736c3f4e710b0a33ec58d331d231e21631cff1ee6b89d96318e7392e27627639d0300336c859632361b63ec132858a79f67882dd4f2767baae1ee39c42c42d633c43a27d90b22621646d63214fd10b10b2c66d91331ccf0ff06390a7391205b9466d873826c9d2ee6d9ee16739cc709b2ee31c26c77ac644c2c6819ce12e31c8192710b58ccf3c4a5) (br 82 (pk 8 18 0x388938939461e636c22c7d9c6ab8c70f31f640c392cab269998205aac646c5ccbb9ee1331d4c73cc23c4d8b19961334ec55d7742c1e6999f60754cc938bb1ee216639ae10a2ec6585aa9e30c7d99e77867868c591d1214b51864cc1630d4d728e3dcf311313358c0d48501a96a5f98e7183043535a64426c6181b9f6679e22d617e3c563071ac66390f39ca9064cb5146818c70c735c13a0091b18e1f6609b629e36c639ce063b2a4cc0d4679f6a792713344cf126419e2c8b1a1626c8d85199f15e5485186796a6089d8ff216ab858ccd206508858bf10b284c711b18e2e658c8d8c738cf30159427b87990b0f35e4284f736c19a4d9630ab99a8588585e50b38d270db44cf10abad60fe24e788c758cb39ce43d39163099a166391b0ab1f64ccf721e32651c215670f7236b595f33e306b18af87d91e3dc8d853ccd3cd5713935651cc7031d633cd3338c64c60d632ae2c66390f39c89) (br 102 (pk 8 15 0xd73cc0bcef1c633c30879849c8538c36c7d9333bcc10ef0ef204194b10ef2845ac3dc79942678588a12cc0fe93853aae2ae4298243c162284284b338c3cc5085096633cef2d5390a384cc6524cf3009ac60ea3ec2fe24a66799de12651c408409472fc2dc8589b3bc24ca39e63dc1c63cd573ec26c639471de3dc51cf32848799e1c628e799825485a8c10de204a384ed270854cc3cc97157266214c13fc4ec7991b33ce90fb1470c753c51c7f91b3ec58d333cc4ec58d1b1f618e46d6b0c7aae57cb19e62364ed0b10b3fc42c5ad5751c3cd3338c57cbb8c7ac618e1e6ab99e0b52dcff3a489) (pk 8 14 0xd72a626ee193321e26e29e4ddab26647df9085b5643c2cce75ac40c25c899e218e18e59d333041e2229fa6d89390f3fc5ac6dd3b1630779b6dba9e0c136d1308792e7f8858ff16339d271270db44cf155c0d2bc871ad65cc0d4e08d1bc23f439234b06392d5ac60db6ac0ef1a563306bc8e49c55dd9f4e45ac2f26d881ad69d82c53b216216718fb2ce9386da2608243cff0cf0b3b664987191304335c7391f2dca388997909959cb19b62e6304879fee4b2606e44c3bd331fa13a63846cd72d449cb1832a6655c3bc6798e4c849cf71633f442cc70e92c66783a96339c890cf12e12eb183096349c265930e918e39c3a4cf3c45516b2c60ba65d7723e9cb620553cc4ece71d11ee4dc5cd3b2266d8ff1571e63c464c410551473bc51cdb1e24c89d9133a4cf1031762265a8fd0410555ac154db264b302ccf335c1d4308a396a678b59ce4486d96b4e599)))) (br 158 (pk 8 13 0x7f9272261de1c6548e92726683a9723c26c5a905ad3b64c62d731774cc5cc779e6848b38c5ad6a38898e48e8b623a2d29135cc2e6ab8cca660db2667786d9f639d7b59c326e884ed096956b53c62cd487f94f64ccf85ad4f5ec2f66d8cfa66b7aa639224ecc8d1893ad653ccd0752e465ce387793767c64c81b162de0451ae99b26e485bd7315764c19ee89775ec16c6ba66cc831c991de39da54241d41378357b2ae6950929ed4abe14f3cc65c2d47997649cbb9de1c617765cef2a438d391130db2a657da30450c20c7264a90f33054f1270d7225b16a41ae4283a9de29e0cf53d0339cb90fb1fe39c33c81ad60a7af667ccf0ef35c3fc6b9e61ee08f25d8f04f2ccdb0612de2d6678b796673aa60a999e77854ccb39c1325b8e70cd182779b609b18c739e6ab8798e719332e10ad29b65ad5f42575) (br 182 (br 163 (pk 7 13 0x2d62cebaa0649c66c81aa619b316a9b3e43c3f4cb96b1676653313330619f4cd535bc1f6d18cb9276c47bc7eae631e1f67f8b99b666d330e31f64cc65d9b0fb2660124ccfd5cd0b0db1273ec136669c636e99871a16b5aae19e11e799030cb3bc6d8224a508f3cc5ccef42c3fc334f30f336c68cef62c68ca793366c878798448d742c19e9c96f20666cdb3f432c7e8d194f66c3bcdb1c9362c590f39c49c6550b1ce29e8191f5ad63) (br 156 (pk 5 7 0x14e1ced1862ce342c38d6b0a72e64256f23e20646ccd8cd93b60d4f) (br 167 (pk 8 15 0x36e6d88d95f68cbf87f9a35cc68d57177346ba8528048f725c0247f8f72bee58528c11fe3cd3b09d0d73ccfb236c986ccd19730db6bd930fb236bab1e0a525cc78c79f646d9f0e8b6e01231e5490964c3cd9f09702db6e13a529b6ccb361b646c36edab36b18d19530f3b269d91b2d62d6be9d70db6e44ecb58449576e4ebb6217236e7d91b13318a1c94cc1f6cc9fa6d89391b33c3ec11699b5e2d646d5f30459db164c72c2c53b346346b591b55c3048191b0c14cd7574455d8f1f324ecdb2e12766c9987d96b266ba8cdb3e58d83) (pk 8 14 0x5a8898668b170ccdb2e0ff2d4af8c9b2266da30d70b139c718309b61b638cc11c31b61c65499a3dcfb1a322617e3ed935ac5f4668f71631ee3463cccd3bc3fce9058ca53cce30af1ee2ec668970a5304db4cc62c36cc5b260f370d9506d9fa38d33226b79099a330658c654182334db6c557079b2ab78c981ccfb05306f224bb3342c65bcab90f2ec619d21ae7b835d932ae3dce31571d22ae718719ee1c63f4644224cd294d73cc1ee3083dc610ef334064bb2cc0323a4d718640c7b8cd25c59c6ecd9b2e5d4275570cd5bc66cbb2c60c20ef64c6b9fa2ec43d6f2cd0907e93208b35c5b84b9de40c8790a05935ca5304db4cd53)))) (pk 8 16 0x2d49b9672d62ce1722dedead62e6d1aa61ce38c7b8789723348faae0a51fa2cc62d3732e798cf97332e2ceb7aa6848a98b18529e6c599b1631c540c2c6669e6bd83dce3206b599753c4249d877a161b626e6b86b997176668ff1ce7989d82d5635cce313710318e3f4e30553c41666d9ce3bc3bcb9079ae6668718f11ee2167e96b55c8f82e5031fe5dd6751c2124b84b9823f47f8ab8e70e73dd3b0fd0629b6678bd97d0fd36c4ec6cd7b59c2e431ca5212b59ce13b33cef40c204334f118e1b6608818c733ce305f94a2ec2fc73a763ae3fd7b0a70092fc36c639c618a7380f9ae14e35cc10db1735ec2bd9b33d633cd4f5e46b473881ace2c6b583cd632262c62ce738aa1b63cc8d99a18e33c6d91b2e54f1ad0f76ac5ec39dab6a433cb90c11fec185191b16a60da30f7172b5aa630659c39c33e04808af26d8c19973cd4f42575))))) (br 187 (br 108 (br 127 (pk 7 12 0x2c232618a5d82ecfb55c315614cc584065575cc5ccb0a160c558418d9750cb18b98c98f750cb1aaa1332ae7d824eb38d4aeaa48a1ac24a8ab9612725a8a18938ca9767daaa60859d4914f584286b69612d442c60c5d967172334fb55489) (pk 8 14 0xab96304ca4e59812e93976a186b8b33dc8781a96d005334a79611870f12e4b683bc8f33424d93166aa8d18b51665ec2aab992eab8a79570fd2aeaa95e05a9aea485ed7d0095ad4f173306ab85ad87554bb3ec43c204498c3a9e7da2623643c43cbf09da661eeb084d95e1eeaa9f61732862ccf704d9262cca18ab8b32e65eca195e7d90f0bb44ccf057ace584266ba88498a5cd572aa18a3a2af8a7831a86b08166478b750c2dd73554f707ba760cd2ed433bc3356325c4cc848114fb21e44d550ab96f2bc9990913d13677913254c136c2fc16135d4914951c49cb69732c2ab8c78b097355c2045f94749d553ec09755cb189298e6b81ed253345c9de2c219a2e55509915530ccf3c50b)) (br 120 (pk 8 18 0x1571bb2365eca3a9ed29910b38b3a9ed2af22ae2d6a7b2a05799e7d85cd5f3cc8587da4e066aae49cfb0a7aae79879a66528c55243467d9332260b744cbc874a66a782549718733c7d8424a54cd4314f0fb29eab9493156109d89d8f7216619631631f43a5810b744cdb079b3e29eab87998e66853c7781aa062767d91336c1f63cd57334c10a72c646c104f70ef01f40c7b9130f72e47f077a761f6a791355c26ca18f32c663877939334a50f31de40c14a4297219642d270658fe0811fd0b2c60feb39372860ef5cc4998e17e7e94730c31c5b8db1e640ca194e17331c20c5f8cb40c32cf75ac1867b9430ef0db2fc53a062ae79a9e0852e47b82e53b3f460cd19612e653d573eccf554136aa877a9228644d4f1670ef52436d551432061f631cf353cc11670cd16b58d552ae157334b5a922aa65d4316b28628e7985ad5540d4f33d75) (br 116 (pk 7 12 0x44c36d331872d618e3353350c4cd5714319e36c2ecf35249514f2ae236b08284cd52457ccaa7a2daa3899899a7a19a26d4316127a659fe5a84cd4f2be92832c2853b3dc1fc5acc746c35c8981845496a1529299a1ee3343355720432cd585590364c3355751cf315732658c32cb199350cff04eb622065c88185096d30cc136c3cc33d1b09296a31d8f16e0b350cff02aa262864e93d0c3304db60555) (br 109 (br 96 (pk 7 14 0x77a126053d0b9aae18e4cc8d979206a78a7a72b687795729e2ae7dac21f655c998c721ea48c08848cd13d6053910958453c55cfb18e0c73cdb552495179095584da90a0d243c09eab8ab9de43ccd0850650f31f69990353d6d0ef4e41944cd4f4245bcab9331572be798ab9de9eaea0c726430cef0b309d1563487991b2062856d3027e8b986695e0b6819f643d55) (br 92 (pk 5 9 0xa19032361ee9990f05b1552ccaf0aa8a11f67b90f274638aa8f721e31ca5) (pk 8 15 0x55d6101899a40c63aaa43c7e8528c23020c2605750b592aca8c0aaa2f60b15ec5ad571814cd751570fb4cca50278feaa99a19e638204a50815d4aa9fa43d4915514929421eaa887aea42820843d5529431c87ada4e8ca8a500090a001274b794a32e51c87a4ab6852a7a125215616642063f5951616f44912513a2ae5d89e8411764b83147f1425291b20603e4cc5d91b05355ca39493f4878c24c8fa89d85dae65acaa9ee43c7e8255951a40a26544ec81af247c132fa99eaa80c91331440c8d8c721ebaada14965416c638fd555810550552ec63825579302d28a4b2ade81854f23631c102a795727a186aa9ee43c2e6ab8a386296b28eb684baf2a79493f4a50bc92a19e6ac9eaaa18eba90f3353918f17d55c8f9672ea0f3694baa9e17355c1ee3ed3353ca1ada1f6266b3850cbd8ef5d55f04796b5d5574f40a56953307d9321f6b799750c1025287b9761e63ed3318e9e95758509))) (br 119 (pk 8 17 0xbe816dc557d3b2f629e14a9daaa2aa2e54310316d30c5ed3b1032f6849761f61f69d97307e8b54ed5f0fb0b74ed5514f52412e3f8a78c32d5433dc5ec5ed0317b50c8598e0fd3ec53c2ecf74ec12e7d82da7684aae0beaae9d860d6113d5554349c286aaac620626c16a819962aa16a7b9573ed4709b27219625c23ccf2725a851cb559c2aa7b8214b540d4f0fb1553cd49143292b085b8cb0c33dd5f07f28618350d612be5259f13914352440d5f0afb0650ca486795f16a9eac2bd84f4bb0449760f63064f5615ecf31430cf554a3a062aa5850b31c6ac7f94328eb18d18678a4976b98a48524892ed831552f631c2ea2d53d18353cbc83ea725d9e616ab18c18b31762c24f45d9e69d89c8a3ae62e69e87d9795850b55ccd085aaa294479091730b34ecfd15558c2e642c9daae58cbb13d09e94f2c2bd9e600942d7314758cc71552ae2c2bd82d8bb1862d53b3dcd7) (pk 8 14 0x2deb0af628eb182d885aaa294578588a503a94a5496a19ea7aae13d28ebd8a3ac68484b8a497d28eb994f14f4ec27257af614955d6f14758cfd0fd07f98219a52a9e51c55cb68da975335490bd99a9ea661ab5cc5544dd4758c51ca7a6634658451d4f5ec5ccaa8669814cd3d31c5551b0638a48a92d5551095842ad4f0b5196ab8ca94f0894f44f5615ec5843cc6acb69565cd4f2be11aaba663562344b8469572f614a5a99e9d89e94f16b524a3827aae2925857b3ecf7)))))) (br 222 (br 176 (pk 8 14 0x40c9394f2ae5240b62b88d8d92cc54c8315e1e62067788d9c6276418af53c2bd4314f2d61f64386c966a499e0a225c28c57a0631c58cf105490e8498a1673ec1f61b6819135ec6c881ac62c6ab8294f32060f3206bda76206b58bd8e30cd36c818d958d7953c39cc38fb17b0778f7206bda9e3ec49d8716b365ab50c53c5ec6c96f44d491871f60cf29433d876ac19e5290330e14ab18d6833c8f08f2957b1b2d5a9e17b5e41c6b18fb1e644d4f55c44c2364aad617b33d8714f55c49c89adea4982d28c196316354d25) (br 164 (pk 8 14 0xfb49d6716753c33d6b6b444c249810f3304b11d229e1e25898a2d659c678ff09505292aaba4e53c2366796f266c0b4a22614f6ac99b021e62d61763ecb599a10a2c4334f30c738d4f0890cb38c85a4e2d6898b58b1604cf0e31273bc748639133cc3cd81304b51131811e26798ada84cca50fb49c7f9131131473cc35c6ed272267158d1fea983cd4f1fe32699af218e1eea784688f99e898ff5ac42c939131fe1b66d4bc8a5127226c691f64c35c50c85a4e43ccf59d95) (pk 8 15 0x9d99e2ceb19a90b3aae1e612a67a9ebc859d7909d860b6ebcaae53cc0b4a2e610b255570a50e3206b58b1b5aa7b2a27614a30435d090e33653328e1664244241c67f9b260aae1126c42c4848c99d260a9e0fb55c5ad470208b6a788490629e5799e0254ec54d430c7042b2654c0e55738c51ce91b2608a396b13b28edb8589472bc2d6a79572a6848849b21ae4248993267b6a1ce1763643650954c39d43153201184185c50a7baa38a6b9525289c8a38924023089d8f716340c6391b21e548a9a120fe5bcab8a318e43c8d8b3216e28a980cb620117246130229e84b6a6798a23e1274ecb18718d909964d6f0d71c665d3354c24e43d6351c67c2e5330a933416cc19471b66045acc1b261e660d6333d4f4956d))) (br 201 (br 82 (br 158 (pk 7 13 0x1130cf1de2be79b2a66885a4e14914f2ae24e4cd5f74436d096957d0db29254c5ec36da331a4256760426430463d4f2263fcc59c60cd3cc999ae1861824c9b61ae5c844c7f9c60f768cdb5ac1c6938db59c35c6d8d1a661eec686d8d1b2a6356760555) (br 170 (br 135 (pk 0 0 0x0) (br 102 (pk 7 12 0x1c430871879aae39a999822265b45b5815243fc26cf70c33cc0fe4590b0a13cd571272162cc4d8c328c3cc2c87994235cb54e468c0c4f31363dc316798678c34ec33cfb0bf42cef0310e20e2ab85e56d4ccd72a449c8d89b1761ec33c8f093b563f84287da16ab8a1a6621646c9987d9ee6b846cd714f55c55cfb00c8d75b5333cc89) (pk 8 13 0x9991b15f3dc0ee7887d9fe6084d857d0b40c16cb1a361274ec5d9de2da5ccaf9ee0fb5ac28d731790fb206b5a9e10b5cc40d6b49c2e56716726e06eab8a358c6342e4c6ae60feb3885946366b1b027899e0a71665a8778fe28c71879828c9b166679ee1575e440c71ad62c6b3867967604f139c1a42fc7993216e2fcb91390a32e4850c082144739c55972284f718d1e632a9d84cd7329ebc8178d1a9eb58c6ace1e6634b38b958c05d57cb39632e5813c46ac99a362260b744ce314f3ec58cef1812c640c9b304db0b193346c0c2098fb2ae1724b808242ae65ac2660cada0c7ae65e4f32a4b53dcd7))) (br 164 (pk 6 9 0x679823cc49cef1ce5a8c1879aae0f33c5331836c42bea78c1a4ec08ab9330c349c4dd1b63487b2a31a3cc3cd330788e35ac61d5f16b59d130668c110b3c4cf0c135c778e749da5) (pk 8 16 0x2a658c29e319632ce04a59c36cb3a12d282f6b98e355c5acbda9ecaaf20d74ec63d1b0713343ed3304d9b60cd6dcf31d11996ec8db4660c1e6cdaf235e3ec9d82eb360f717473ad646d8d6540411849917204a9c85cb8a1b628c3eca933c0e2999ae2c67398a3622e45196b30633238c174d717299a4a19119e3353b13942c99859cfd1271c6d183d9e613b68cf707ba9e9984ccf33359523e0fb36c7984c9ce1ce7b90f315570224f73cc878206af85198a778e29e667844853ccf3065bcc591f6540652513b24a629ce0629327b90f097163494ca8cab627e9811826d80c95f05d4ccc889991271826ce30f719555cf323e09b38c778999e60353cd950939c63cd2521e4499aa98cc8928a360c36d3314f68c1ee2e8c5182c691f50d6d)))) (br 96 (br 90 (pk 7 16 0x448fa2be33d492d62dc8981050b3642f267859d0b51cd70b73bc74838c933cc53c1f661893820ac65ac999c6157104b19aeaa9fe0ff1f5d105250b2bc6196b1de2dc55cff0e30939c654ca79573fc26c939132dc2ac42cb724e779b2027aae5b8ff35c2267187d9032265b87d8f324ccf5b42bc5b8aa9533fc3f4d716b33d810b994f2da2ea9e9e63ec30cd90ef33d09) (br 170 (br 192 (pk 5 9 0x3cc7198f10326e5b87e98d2721f415e749130fd35d330b306738c59cef11b35cc31f66d8224b9a6649cff) (br 182 (pk 7 11 0x5d8cf04e9f61fe40c9b14247cdb0284cf13935cdb07d2dc156136469b22d69c8c6933224ff38c3347189989936c60d630db63cef0ef0e32bc8987e91b2666b8ff3cc32e2064d87794243cdb04c8893f4879ae00ca6644949081b1a9c9c6206072509d22282ec38d272363f836ccd55c1ae798778e91326da6643c85) (pk 8 15 0xfb21e38a798c391303935c8f8b994f5e43bcb190322647d6736c1e6a7a8e20644c9384d9ae43d6b0972e65acb196724e43cff055c971ae21e4989391f2dc1954712723e382d19feb987d8b191336c49cff59c36c364b19c624e78ad608238c78871a4e43d790fb1e2167634364a48dcacef8b4a1a55cc695670d958db12547d0652ce20644c7d90f5ac50d4700915e0ef1153b04558c30c4da060ca8991f36c44c8197928e798d220644c7d8f30ef1361f4509b62721427487d9127f8328718f306555c999d20f325c3ccfb2249520d1b63cc36c7f8a79e62e65acb39f6ab8898ff2ea9990a43ccd))) (pk 8 13 0x2162c616e206a399e778a98818999dea7851cef58c33c58c16d333bc87a126d8292679f609733cef21e6c86695f2a653c50ca3ac615f42d2738c4cc858e31332a67d90f35c2a68496313353c12e999ae2de58d473cc4dc2847d855a66a7879a8e2ce49d4321e7f838d7916b654165750390e321629e79aea668ba816c5ba9e1deb395736c3ccd74246558107d00919a1c693aea1de2be79a122a659c42479aeac0a7a1b21f6938048b3867ad6898859131573ed276543ec8985b91336c55c899e6668af86dace5ac3cd75605492541e66a54921214f1febd8578ff24e3f87f884825d093bc7f9b61093ec7990b2d62a67f94735c35c7f9c69990f5d485))) (br 68 (br 103 (pk 8 18 0x127524e2838c79a92d28718d2a9e58d750e32c62d658d9f0f32160627daae0623ecd921eaa8f08b58fb67c3ecd921e9284dc6b9ee1767d90b20644c7183a47bad62dca3ae626e1ceb5ac602b2dd671732d628e798e310b49c57cb5a26a48b59371672d642d270e344cb1aeaca84a88590a4942ae6c82a56b2ce43cb19ceaa97229e19a3659510321634a3654f22658d7524ad48a79272720955ad950d996a9e835c9396a34659cb59faba96324a1b335c59c7496eaab021b22fa4980c90b2dc38c85ad627608a5d91b1532cc4eca1a16e28c394f071b8a498a796e1ce38c6c88fac620685ad6aa8779032360f72cc818aa9e64980c8b32dc8585558331ab5b2a0b366c8d871ad60f355438d4342d750e72862062de599634ec8596b4956d) (pk 7 12 0xc224e5a8998b59fa2665d8b6893a8e5a90f35c49caf9572c624e1767f8a10a3a165f8fb38c42c3fcb535c5543460cada748308b6aa651ca493d1c51fe51cc30e33ec51d253cc8799a11352449d551a35b40b949d5529216a04aa18b7a4a47d6d39cd9)) (br 89 (br 236 (pk 6 11 0x17657d7507faea0aaaf96a2eac08858b516b44c6282d55f1135ad815241d22a871b3228e2269e893913634d905537638ca4af20e32ea276bc96323e6c8679793a4cd0b5a4a5c8a18c693316aaf96360555) (pk 8 14 0x42b4abc8c08e719524ab185d9333521b271aa62e6315575b45b42548985ab02ca9a518aa48094b50856953d1730191b258cb9b9a1d2365a533223e60c136e2973754c69b5332b68208155393e2d286c838d332e65b5f166595149172c0aaa2ea2aebc8e2874b2a1b262873927352019315971331b25f86d9c6a984d86348f9b21b658d0939ccc9730d938d435b419a5a85ada331657d754f42ae8586556b44c114e2854c4911b4e44cd990752266caea16acaada13244cc55240325e5390db23643c990311e1664e904b8fa0db4ccc191f494d91490ef0999fa6d83ea4a4c8274450db3f4e905ac454ec7256d0db58c8991f36595042a7217e25c10cfb2260b62ac4b8bf4948f9b22da5e4b595702d10a998d93a4cd06690f36c58c3ed8b36458cef03bc1acb8428e919e1fa3dcd70429ee6d90f07d9b66cae64f4b9555f5)) (br 236 (pk 8 14 0x15f3cc176baaa61f6b587d8af9e6668334e30e342d270d92de19a2a56b44c1fabab0214f0d424e4988996e668334b72d6c096a2266281d50913212719446ce32a450c7d91336408a2d67d9133649507d8b22160e32dc49b2a424a91621750ca849325aa7a0d911457ca9078a6ed2842d371f638c8f91378424e2a91323ecc8b596321eb3835cdb28e5257911321622653d752ce11f5ad6313b29ebc99a29e1ee42c818db21e92854a7a5c88586bace0e936d6360555) (br 250 (pk 8 13 0xb591b05d92e46da92e65f4424c690f59c5ac23cdb0cd38d790519091b2ba8ca8899321753bd092d53d0d492a2169386ca261e649c89889aea66808a0c99a5a85cc4516754c3ed6b0c3216938b5a26ca8c552413242822a123642a43762da724246c89ca16e28208a1162ca88d8d92c65e43f46c90b18d5e487a9254c58d435d40bacb8db05b2765acc1a9e16f175434943dcab87395e28c8786d8fb2a6848bc95262ada1fa3825e4d921e2ae2d69d82d90b49ccf90f22608121442d6721e22638c87ad61b26dac666807a288972640824c8a11842843e8af3c4072b584ecaf2266d94716e6c8e09471df0db5cc71bc223e5ccb3b3223e59db14959509321e714b58b398d2f29c8cb91f6642ec5ad631495e4a911f0fb21612e6d91f494d95b555) (pk 6 11 0x2f2d2995057d391b2264b515329e9285198ab68c087888996aca8c507d32a315a552412ac09a54f41842e59906536a6e43c5f11c33e2d2843cd9665951c5332b68588b960555))))))) (br 96 (br 186 (pk 7 14 0x1c61366c84d9b61b62d636cbb0d94cc81ada1b640e7985194f0f3216ab86d8549c699851a06b699a153524b5879a9e0a93f4152798ef216668b395f2d6c0a661062ae7d8e32ec5ec5b50b1473bcc735c32c4f4bb13d4cc2ed4306504baa69984f4ef19eab9f618e55c36cbb3cc28e678db40d090a39de196718a3a16938778e30a79f6554d91392cebd826ca9834aaa6d8a99ae2aa12e5d9b21b22a4e34cc3ccc70bb0b51f671a4e7f90f) (br 170 (pk 8 15 0x46d6b0a79c6b683c53b16744c38d2706d9e616e5acb3a264ec7f92774424ed88ff0db07f6c5672c20feb587fa6643ccd07f9496c4d286d8ff5ac2c4638639b63fd6765414a1b27f9476dc68ce09b619516a7185a9fa1c6c8bf2276376a78a4ae650ca3881881b6eb5b62b6b0e16735c2f299871ace9d90f0c723e4f513077a76678b098f29e1ae4ec63d4f5b4b98b6a2679aae2ae3bc8191313b11375caf89daf2226b3b2a32a43cff0d70679c65288d96e0d725cdb850a362369c89d913186819b61e640d8f1333fc87adac684ece30b50653c5030b746c35c2a4a494a79861d6d63c40c30d1b16708d167524d711331d3336c2c299826d3331c61d273fd81) (pk 8 13 0xbc87da7a0a533c2950b236a494709c9c65e453d470c70a546c87a92b58a7825484a7a8188189ea169391b57c5ccc3889ad63a29c86d92708f53d490a513949c2953b5e55704aa861f63cd4f09529ec387f8bda12106a798e0a550c85a4e0db425030b39a31673ed3b079a76a7aaeb0836c57cf31fea48898cd744236a4893abec09096d43cc2dcb596744c938b59673fc61c53d572be24e3fd671135aca511b133236a484cc8da92b395f6042d65284ed3955c12aabb1abc8a788f8f33520693ece329e3c2cf8778f31c6d8aae0db53c1754961c46c8790327229e55e016356d65408938c7487193354ca384b9090fb3643cd3924eabada0f34cc4250324e36449d575845b47483ccc760549187089a7649c51d3955c3a49cb1a28e12e49d575e444c9c92752424ea4b02ca853c50c46d4f63425c8992755d6d1132da49d4915f0d7525816d4b5))) (br 176 (pk 7 14 0x3ec8190e1de31c335031875b4ab9122ae598ab8a90a953d090b31f650cd906b9ee365490f120631c2a5093142be5ac7d9ee40c19ad18fb55c30c7d8295793cc7180bdab50c8187d9035ad4f09b2064ec8588584c9e252a4e30e01240d4f2762763ec1e640d7b35635ad1a9ec68a18e91529eb020fb20617b1f4f353d096944ec5b5832a69287b878a4e21653c5cd5733453c5e55774430e9e881b8a1464f5a50a794ac68db60555) (br 182 (pk 8 15 0x524c686c9093f2166cc98d65461c5259931ada867de1332635550a11b5555811b531451d2514f28628653d030a3aa650c85a4e46c878b396b18353ca18b5a8e1b22267e90f525870a7b6e022a9b3e14219726430aaa2365a82d6cbaaa1432d6a3aea4283cd9729e1ee43c93a8e92b321973ec38d6b17342c23eba8b996a3155319729e5e41159514f15f714b518a9daae07daea4290096a0a262b1afa8204f30cd40c30c81887a865d887861a0638d6b04195f40c264aa95f3dc1c6c6aae9d8a79532be1d259a3613938ca19491732d6aba164484395f29e33668c38d6b0e35cc2a4654cd23ea9aae28e53c2646d8c8bf223e2d673b62aa8d89676546c54961c1ce1b6818449ee43db11392d4308a90eb9496c49c8a965443c53dc914f4e454b8ac68e49971b163416b00821c271c16ec79a8ecab323665ac6d9470bb1b6a7a4a306634a18b3828b1aaa949604a5) (br 170 (pk 8 12 0x3cc39e68d6b07887e9b6c386db1ab3a060a361c1dccb16b5e4196c3ae67b8b5871aceab82ec8b1b630e2ec6da861162ec36d7533e1b6ab9e630e2d650c2fca92945ac5ace70e731c31cdb2e42a4cd40d4f0f70cb40c26c2a4cb38c1eec3877b1a9d8408c716e0a278a160e342c2dcaba76bc83bd430a3b56a990b5d44ec18631a5aa76718d98b71e23650b59d2704cb0e1325a95f0e95ac0b671aea898718f716740c5cd1b0b3a163bc4ecf713b40c8d96e1ee206418549e252440c4ed2718eaf8818c1b46206c68c759ca51430a55cc50c8191b57c40d6736d81) (pk 8 15 0xb38b504a95728eb395f12728e5ac6a5570952d6af857c554253d69406a264b5099425b524a07d9ee40c7191b0e959c294db4f5810c305d9b27d8e317b2ae7982e53d40c40c4e57326e43c3b29e97b59c40ca9abe1ce5ecb996b0fb36c79aae1b6272798ec8c540d4f4244f4a38b3aa650c85a4e09c912b595f6043eca995f44d75052a9e29e28e52a4e29e57d0915f2aeca8b5aeabc83dd6b05284d9b22f67b866aae7d8b987babe14a5cd573cd4f059cbb50c60cb9a169380486daea1fa2a44d8db1d2b58548cd1b22d55f44d49)))))))))))

set_option maxHeartbeats 0 in
private theorem part3 : ClosedState 135 279 (0x10000000000040004100000000400000000000000000000000, 0x10400010491000410010010000000000000000000000000) :=
  br 157 (br 158 (br 194 (br 170 (pk 7 14 0xa90a42155100d6643462cc659fe3087d9a1199744b5015d5717b5ccf32360ff5cce91b2d8846d730ff5ac3a4609731ab2f664d6b68c304b10704e89f16646b5f91f93057b15f0eb51c2ec7baf6b9855ccd15f1576c5935acf30e191333e6adc91b71ff6acd6af6bbb2a2a25ac36cc12361ce2d633c3925a96b1864cc5cdb11333eccd3cc8d9121ce5494a10a34cbb86986b8cf3dc39ceb32c4cc7b87f8678cb1b6429d6346819d246cb9) (pk 8 15 0xd49093cc3042947d9031ee1eebdb62b591b0f32ce34ab5a8e0cd2d40a64085696214a4c877937305090a91092d4e91a11ad64c6b56f0c16956b57c266c98ed86ba66b780d460a122de74b922ced891b54c7441d5990f36c46080d489362528309b114a5c8d8b520ca1ce408668611d45485494a1b609765c529e610e4dce71fc1b6528d214a36cc1425570d291353c36e694f31b614a7ba662161b26d8759ce7d8798be96a0eb3a43a469903066b76744745a535c294f73cc304112799ae8581aebf9e67fa661ee40c3dc758cf99a0eb33e5ec7499a5a9e6a7abe0d3097176758224cd3dc7d9e646d730ff2360a5834215a93cc3340352d4cd3ccfb5bd51)) (br 170 (br 96 (pk 6 11 0x3bc12e4ccef36409b105033a428e2a69b8348d36944b8209762f6082b5a06ca84cc7d9ae1aea38b5a6e1864cc509d26685ad032945dc22537604f3) (br 108 (pk 6 11 0x6b8e30f733c5989387fb2616e36c7f893b4675a861673fc6d8b31a31b6759d21273ec3dcb70db3a57705a9d22c25b85b8749763eccf0b736ccd07f8aa5c91b) (pk 8 17 0xb08164b099a7f8b08b099a3024299e14e7b83fcb30c326653cbf0b5a0617b02c7d99a2fe0b53ad730cd5ad953022a22a67597b0eb2f6c0aee6b85f8c31f619a14ac08b098140cb505a99a5ac7d8b5a066048533c5acb997b1532f6bb85cceb0cf5ecbbb2a1d62f6bbb02699e61f62eeca837b021e640c6996e7389b95746c29eab8759ee092668224f734c818a19030669d67f8bb9ceb58758db4cc2dc3dc819b60b736ce728c10a758759864cccb2365c8166529e6172167064b533c33cdb2364c86b827cbf0b535c9b99a17b51c5ad372ae5989bb021462d42dd332ae2662d65384e8892fc5589994205714c498a113e2acb518705a94e668b0b022e4cb3acff0bb1812142e4c0a066d8e703105a9ee6685bb0239c6daee0a73ac24cb901bcbf22428c810690a19fe329426699e7484cd5711b1f67187486586b8cb34d7739ca9))) (br 202 (pk 6 10 0x15c5f8d31032de5ecd70c13a43cc749ceb58519b61ee5bc64cb79e63a4ff16f0a52de14a7991b1d26d8989933fd53) (br 90 (pk 7 14 0xf31d22d659db1334d485bca995712e2cc759e62de10eab9963a5091b14c42160851fc23cd73cc8d8d9152166748448799d27599a2de30e63d770552ee75b5210a2244c8b59d646d315443fc146429521ce8482a4ff32c3fc1ae7b8759fea984ccc7aeeb786b9030d75456b14f424f30b30ff3ac30e7f96f54c5dd673a581) (pk 8 16 0x10a2ce1662ec990fb3048d9b22be17753cc3aae46c264c10c16c4326a182dc9931ebb91b5440d26dac2d48b59672a21a3734b5ac21fe6c99a1b22d6d88b587baee3ad5113305123c3dd6b07d39c4caae46cb90eb0eb5dc4dcc58bbade7991b16f3043ac4491b182a883fd43585810b39d60b66085dcb30afa8616b3fcd93ac60ac28480d4eb0ef3042ee7b9520abb46bb8bb9d6a8854ac219e10a4c88d952305f915116b266b08fb00caa25b91b0999de5499a19e16e6687b9722a460850ccf18d5dc5aceb266a88758bb99a0c254ac2c083ac738678cd0eb3055f3cc3accb0a9182c087984c8ff146304db067abe304eb075a8673ac28494a1126a4d0830b920ad76415abbb5246cd905cad65cc1725b99a05ba86bbb5246d510b90f72de7991b08954581143425b5))))) (br 168 (br 170 (br 192 (pk 7 14 0x1b731a1126dc6dcfb7341eed7b8a694334749135fc9386d8dd9fe0eb33cc799f2f6799030b91fe42c79875afe9984ccff08d3ccda879b2e396bfb0e44d5f1131cb0b91ba6d9ee30e3ecbd9fe49d7306db7660d630e708da9e6d86099f0c13f47db46346bd86d879b6a63436d9f63d77) (br 232 (pk 7 10 0x3282d5770eb19e7f9d218620444cc14e42f67995219f304bd83ecf30f333c609521e674b0a0bb0f3216182779e21e2899321fe3753903cc975dc608dd2a47d1132e60a2bd828aae3f444c5ace70cb20646cdb5dc76429eecb4a758bb81a4db334758759ee1b63fce92360e7214fd614b9) (br 102 (pk 8 14 0x931792c69b8f70c7af229e44d6b16330c834b513728c5e5ab64c4cc6954f1a557c2d4a7af66c419ecf849b4a6c4d5af21eeb996361424c2aea797b1f40b6bd87b9d66187b8498b728ee482a4a535cc396abb8a38e33222ae2a4b50a928c35ca3a667d84cceb1e638c7788d85a9333cc2e4ef0f33ac3cc3ad795dc930e31473cc2ee5a9ded8855d8f58c2dc58cef15733cfb42c272778890e31f6608608cf3a457c29e0a25a8a793e758cf3a43accb0e31d653d39051a662ac4b8759f660b9e1820f77e43acc1224224d906918225453c5a91274ac21421825197f07599e2f253d851a45fc9f0fc9127d9e67f8294f30cf0e32667d86194a60822c5714e6ac518c34e428c5b91b3641962b91b139236678eb2e4db) (pk 8 14 0x264789031036149b849c990d74e41e64ea060972646e9333c4bf0c12722667882fc3514633d0336c4dd131393dc2bc3dc8996a2064e9121a60b65cc6196b29e0b6ab9e23f43c49c92736439c818bc9ee3a489850cf723640c529b6bb8ec8659393b2e28890f1196529d610a13a818b99573dc24e759d246c3229c9b20aa7eb0a16631e2cd6b1f55cc695790e71b61b65194a0cb164748858db68ceb0fb1961965f8819d242c2cc2ccaf1d60fe1f4d936d770e91575e446c75ae61574e48d8e95dd85834b9)))) (br 194 (br 102 (pk 8 16 0xbb2ae0c15e4658d95845dcab844ac27588d842ac2718d69f60eb57c7b87bac22ae3ac58cd71636cc54a6e1ad35c7b8e91372d57905b2ae3ac55cbd99b33e44ccf1135fc22c9b9461d615266ccf1465aa9e19e17e40d4726e0fe1c4819ee61854cbfabe1121523a425cb55843a4afaf27785f95f51c2f6f68a353c0e2a99ee9982a4d314f2bc51cc8aae3225dc3bd4729e998a33ecf314f1d22e60ae5cc28d6f53c214b99f67983a5c90973045ed5f0f30e33042d4a91b218274afe1022a425c6c8e92d5790799de14a758429d23dc5e58353c16e448ab8b7214fb584ff0a513301d25c6784194a60829d4f1869c87b91b3641d49c91b2e4db) (br 92 (pk 6 9 0xfd3ac1a6ab8cb0cb0c3364bf0fb28c53ce939c5dc6c8bb9d60c640d391961d640ce92366d89894f2723a4ff) (pk 8 15 0xfd0d71916cce70850629fa7d9031b26d8dd8a93cc2066d8a79ce748264db44c2a42665f9b22666d8738db19136475aae3041fea7a720a32142a5031d630425c609b679833c1024b90a6d9fa1d63641b68190a748b797329e2eeab87d8eb14f40cc88608a7a063acdb3cc19e14625c8536cfd07520649c7f9d2d48aba26348568cb1033747183f53729e7384e8ad196179274f30f32243fc35cb54e418653cf32668197e0279ae5a8a98d721453c205794e42665a9121ae5484ccd73fc53c1fc81af21fa9b9ce7b86194f44c6ac0eb304cf15c4e48191b1a41dce709928c0d2799390993dc4dd030eb305790eb0fd40c1fa4c9ee46cc30f729e44c46d731562065f8a14ccdb2942de7389b9e62ae326085034a927230cf313740c7597e0f32645bd030e71d61e68183096f206348739034e4c51031d4db0db44d31))) (br 90 (br 218 (pk 7 16 0x374898659430cf1a926e449e610ac880945d9d604a2fa3cc5e4b59ba759fe7486b937166898fa1ae33c958a9ae619e5bd370a985099e798ff50c34c679fa1ee5f8298105373dca908906babe7585aceb3fc374e73a58118b1930d71763dd775cc33d7f1872fe33d4f0d73ac4dd5703f9e63ad4323603512e6b84b9de0fa46ccf2a43fc8d9b20e21de35cb30d73ac21415c799d67f9d26682a4a319a44d31) (pk 8 15 0x1c67f89c9d63cc3ac38c6b937152799ee26e898c68585c90b735c938892725f86b835cf333c1c4e706b9329b9ee16689864d7d09b9ae7b8a9272c894a14f3cc3cd611b30cf61d430b72fc3dca9272c087b82fac09ae2eceb1270bb24e7589383ac2d32c6bb027f8e73a43bc42c5ccfb0b990aa99e629e9c8d90ff3a42aecb8d91d20835f54309b97f1333ecf323607b0e27991b2a474a9eec86f4999521d674b220b30530f726655cd75dc759e646c1c47787999e548759b21fe74ac26685f4ff0eb2fc898a191b33531)) (br 218 (pk 8 14 0x3460db5dc8f0b9604374758759feb588182cdbd1ba7f9d237a3343fc998e73a5c90cf44c72cbb8b783fcabad64cd8f1576ddbd16b36e66b220db33c5aceb0eb2d64cc3cd796443dc264eb724364fd0550d91d6a18364553f45cc598ec8f13ac3ad431fad6850c551733ac1546cb0e375916a46b5810970cb3ac16e759b604c8973acff28c4acfd2e410a7982fc6103b8c2c889597617e28d0306b8cf1de25c959b639cfd264061264db2e440c4ccd309b1fe519529880f4dd1ae172364db44cc5) (br 210 (br 98 (pk 7 14 0x40c788739b20f167c63cdbaae6780e65ccf31b23c5ad19163ceb039c6126439cd908f1769c8818f71a33ac7f8c79a3584b9b2244da90398973dc3dcbb0db1e6518164f74e42bc518d246c40c9d1913c419e7b9131a928c9995252854b021ee4ac27543075a56658fa9914e41ee75815c4b9d67f94644cb9) (br 82 (pk 8 17 0xf30cf60c3fc1791a4973ccdb03b9e62b465850c990cf3cc6592e7b8a79430db2b436cf308119e7b9272bc1963cc1de678d755cf70739326d9760859ba32c26c5f8cb3dc990e31b61b64c8d20eb36cb928c0d725c7f0bb55c5c837499172518c685c9468190a1d612e3dc6a4a305f8aa1cede92a1860ee738739466d8309ba4c83f8eb29e12a5cc7b84a97336c4e54f186d49811a400316e518679166d9727886b8eb0c332c1dc2dc50d032e4db0ff1c65193a2ae0cf2fcf31c6146738ef0770c31ae38c7f0559ba519ee0bf1c651a065484c8e30eb1c65189b8ef0a13fc4dd0336cc10dd0b936d130eb23638c65853dab1462365c9b69983cc0d5a3304116ab8a30309de1e6bba665482857f08317f4cd6102b3625b91b224cd) (pk 8 16 0x3dc4cc50cd93ec33d1b069aae2ae28c4b9ee4cc8181b9610f75aceb1a42d63e8c5aae1a333d9f2261a353cc58a7a26ec844c7d585d11d91d255cc186b9431de3dc8191e07d4ac0fa4c9ee5d82a8c344da911b067a5675877a664e58108d9b2668698f71431f6b59032266043ec8d96615753ca18a1b025aceb2e40a13a4a30b3112584d30379d22d6a1844ac26683ed4313703d36c5d9d26c8af9572d64e416b53dad17f664e89a90b70ab3a4cd302b08dd9ad302c69d604936c25c4106d91a4c9391271427498104f912669821d616b3ace914f09f5acbc9b20ae5ccb0ba21b20ae47b52112c09ba7f8c18abaf24ccb0823ca30552ec5dcd1b06d484e4ab96360dd11572865c85dcd1a86182b099a44d0b1570a30a7a8675b5a1f6db8154ad1915844acd18db96f60d430b71fe74b521837446b45dcb7b22a18e92e42e467ce9604e7))) (pk 8 14 0xe71764c8739b21d933c12a67b1a44c764778f1272758568990819d65184c9fa2726c8f107b9e61ceab8ff0f128ca96f4690eb0e72ec28d0327214634830c53ce7264fd0fd2062065f8a32747880d49ca060376f4f719619e3fca32364cca92944e4788308b7a061de39cfd2264c8818999a655c9c8678ff28c899529885dcf70a7a061469c8d936c898ff2e4352678518fd1bd40ceb13a1161a936c9717e17e5183f8bf0a33f48193a5282eceb16f28c5bd030e72153127212b21c50d371fe0a65185182dceb274429b644cb904c9e629439c710d32064e43fd5712e2064e4a52fc438699462061fe698a34c4899521b63ac7f8b9365c5)))))) (br 176 (br 170 (br 192 (pk 7 13 0xdb87d9ee16e5dd831b307b9e6082609fe24e39c7fc7d9ee60c89b9ac682d4798c13fc68cc1b9aee83ed9f2ce44cd58798ff4cda50e70cf19a1fea785a9f61ee9996e50c0a60eb02cd71975dccd1ab1534ccf73cc59cc1226e283eccd1ab3dc16ea79ce42c89873b060c13347b90b4cc0443ec99b8aee8e49b305d63d8d07ba66d295205953c67c6d85a9833fc8db8a6945ddcd0b71821827f8db4cce9) (pk 8 15 0x35c8d9121d62d42745a912cc8659430c6b2e7991b2a410a1f633c739b63749904b8a32ce3dccf179374a93c41f6b39130990973bc7f8999f66d9822661decb8bc8890a92f6499ae0d74ccb70d7199326cbabe1de5ec02cbd9aea7875889af6bb85886953f4cc15ce907dc1ac891355c50c898bf19e33264cabb2e54cf70f30af1c62f67587896e32d270b396e9f860c1962dd3f2ce999520152dcd93bc5fcbc81a4ef19e2ce6b9f6aba160317e414e35ca53040fe758bdbf223c29c5f8fb2dc64cbd9631f955cf30b735c4cca78971570a73acfb3048909988939230844b32304e91a1081031224e90bb1062fc4b8ab2dcd93fc1243ec718fc9de608685250f72dc8d9b26d99a1331f646c60d793041467991b0d29ce7b9521826147e5cd0bcb920ca2acc13a457c5ec3eda54fc24cf71d50cf6144cda555c3bc5eccf17b0556953f42ca9335d1)) (br 146 (br 109 (pk 6 13 0x59c0e4de8d58cf694be852af6a78b10bb10910939c5b873b321f4b685b92e1ce27435e0890a5281fcbf33d4f10357c9915f2ce1ce9585b84b94605e679ee3ecd9) (br 108 (pk 6 16 0x2fc3667d90929eb78408f75ec425990891a16f4f0b260d22fc53cf76143dda516f59c49ca785d8b329e8489f9a51f4b3ad61461c628cf72dcbe8174f716f6456d0cd18b2f658d272be59d0b) (pk 8 16 0x189810a79fe4fc42d272fc53d8309f9d67b8309810fab38738e330c53c2d421c529ce12a60ceb59c03120c429d627e5b45296a5f814a308af3ac7e82d96a7b81eeb69fa05a1c6b687d2d4b133c27c5d8b30b694e49ceb0331062fc939c63dc12e349f60a61fc4fcb39de3ec8f0b31f65b83fd3f19e3ac19cb72ee1c67b9e60b264c1257b42ccd22417e7f86b8a79633ad6d10b1ee3e87f8c99270d73dc49c9f94f13f3ddc929460c33cb79eeb68c20e73dc3dcb510b214fc8008fa1ae33c53ce75b59926414a6b833cd72c44fc19cb70a995f294d729e1ae6799a28c1c6518cf3dc16228c9719e13335c1066b9c607f194558479ae4b83f8e32241fc6b8a333ccd0559c627e6b8cf3dcff0bd9c63bd0b2a417e5a84b8528b312e7f87999e12e2dc3ccff0b533ca933412e779a619328c2fcf707b9e64084099634ceb02f14f3dcc19670eb1460872fcb526428cb31972ce60cb78a9932658d339d09))) (br 90 (br 194 (pk 8 14 0xcf2a62645486e8f71d6748b1820ade55d9115744c06a4b87b0590379ae4b8ea2043887b82a56d55c1de2586b8f754c710d72ae598bb95758c89025854aa6449d26684cccd2262a67b89907d87d9ae669131ee5494a07585a7491314a608758d31461d67b83a82fc531664099a3a43a4c142432655cb7a9e33264cb7b7608a29ecc9572de7b8cdb0632e163755931335bc6ac304fb1b7356d1aaec886b8328713644fc938a93a41fc6b8938b6aa67484396e4499a1961c632c5599a0cd08435cf32241fc3ccd726428cc12941d6428659d236416428c9b0e917e7795f06590e608658fe4c8559520b754c6995f0b31fc55902849fe13f2a4724b7a9e1d2645570599d26c8ddb320d707f10e7b9521f959c89294206148658820fe2fc374e919421c7509b0653bc5b837a0601d32c7f26416e4c9b21f616e5f85f8a73dc14e7b87997e3f832cf72ac81424e7) (pk 8 15 0x1d60dd605030659d634d0915728c2ae6b8c304912e2ec81aa617e35ccf09717640c9904f94a54869a127b86b8bb1333bc1335dcd71ee388b30f755c35c35d0326655c14a6b8f71c4a90409de8499a1ae8988191b1de0cb19a5b8b59ae9f85b8a313a7b9d21ba112758d90759321ba848e88a19f6182998c8ada0b6849b2518424dd0971d62acd919e07154ccb0a913232cd73dc25c2dc991b216e6b97e07199e548204b70e26c87b8d72ae1f621cb7224cd044b5a2da334c09ae32c604334ab3ac146b78438e349cc1084b5a604dd0850c226435c892cce93fc0a53dc7110e2060e25f4f716e448124f72064c81054336450c5385b94616e5f8c88ab96f07f264cb21c2646c93a2cd090849ba3020be9f8189124382093a2da5997d3a4e7)) (br 194 (br 132 (pk 8 14 0x32c2ec698209661525b8cb33417e5b8599a62a61fccb182758658d33dc3dc5785ec852043ec5595218a34c549963922aca31826e82dc993642cc759571571d66e8bf0dd2ace9064cb1aa629ed58599a62fcef1770609dea787e82994a1321b27e8cb33c2940592949b19667982ab9f640c53cb38a99d232c1362bcc10608d24c88104b95f304a555cff1570bd996a98c3075364114993dcdb0d309719634cbf0a317629425c5290212e066659826d855c750328d21d4a920609d32cc133433ce90d33dcf304d92728cab8a98bf1461465996e0f72ae7d90333c49c54cf70f71fc1f69f94655c2dc3dcb18fe759961363bc2a4cb1666985bcfd0408d2ab8519ba2a65985b9d66d8184a303d2ae15649ca3051a4e3f9021d228c28cd30f70f728ccb2a427459cad364750f71660aa6e87b9e632c0446d9fa1663cc1ee5b9b632c6eb5a0a60a62ec9b1de49c2b47f26428c2ecdd13f32ca9294e7) (br 82 (pk 7 11 0xc26685f91b1fa1863cc9d0cf236308cc8fb0312dc8d8613348911b0db27414c5691b184990e704c9ae7991b0c19ce0c2518f72267e85e4f303097e3ec559c61e653c5e46b87d96e32c30a6618625c7f3bccd2a41ae7783ed5738c3aca304b8ab8613eccd0fb38ca9034af21335e44d9f628cf30a32648987d89936cc1) (pk 8 14 0x16e21636c990c21fe748fd0e71fa548854ff01a85ba9e758a79fe6d96b3041b6248611fa1332165b85b94615a6d8fd3641a628cf31fa5498a0d72d65487496b1332dc3ecdb364750b5a7e186af89987487e9ee1f6dfb5e0eabe82d913336dea9e1fa3dc42c7fa6638aa7ade0f31fe39cdb87fa665ac74a7e30693ac60d91044ccd19ab3dc0ea3fd333a43ac6c8c107b9b619b214ff4cd91226ab87f87d8dead6dd86ecff3a46d9136656d06504514e3ecb7236049326062b18b5af6062ab9123a4034a787d94f226ab83eccf0cf55d792a430c7d96b664f308d9b26d8ab86781a9de6d83fc3510b2dc8d9122662ace9214cd))) (br 210 (br 98 (pk 7 13 0xad05f1f650c991fa0db26461030a8629e4ccb70b7374599b20f75ec3cc7baae28c6c8fd2a4788104082348c24c8f10518d20d2568a796e3f4d91bd1ba2de1467fb2254b520bf14336c4a85f8cf28c2744b87d94612e999ee1fe3dcbb2647883cce71e21ee7e9525284ccf71fac087b8d58970f728cdd1521a61e234cf73cc0d27f83ec453dc25c5199e6d85b8a19ee286374ff36509) (br 82 (pk 8 15 0xeb07133438c10628a16106798669461f66d9821ae04155c3ddc9075a66cc9430f76a48d8c22743225f8519660a63287d1672540d2254f706933c28ce736c26c7b9270f7214dd3c428c3ecdb226609321fa4cc3c4a305b9325f82acdd1ae1fa1fccf3dc898308f71333ec156998305793ec6187d99e7186787f09faf2999de669520af2667b826cf72ec2fc850619ee4e8309521ce1f6679fa152898619331062ee55cfb0999f65b91b3348901fc569ee7985b9461027e8738ff07eb265599613217e3dc2dc991525187b85f8fb1323c4b73acdd04b9e63c4cd0a30bf1f69981a4451f6798738fb3f43ac7d859cf728d4336c3cc3fcdb30509) (br 132 (pk 6 9 0x8d0eb3044fc6099a1021d6609a617e2cc15f6ad433ac304d33742ee778f70f734cf306c9d62cc9f851849ce916728d430b31765b9ba7385b850da71462deb39fe0be40ce70539433ac28cdd3dcdb) (pk 8 15 0xe71b61a6364ff20d07d3fdab0749e22866cb4207387b9b64c9e23765fcb7b322260fa7b8366b7a867f834a4e59cd95ac55c1a4f321629e7f86ba7e9987484c87b9d2308a79e20d20db59c2b57b55cd95e449c1feb3aae2261d634c4b9fea79820b3ad60db67cb38fd226a79b207337453cd91d260ba23761fa39c9face226bf8898699feb785bcff6ac29ebe83e8c136cc302a8be8db3a4f10db1fe374d90ff0ff36c11a7f9d260af2d489f8610ff2661e6309990613c430cc13a449c7491b3640c2a787fad60613cd33224cd0c12861ee08ab39ad1135fd4f0309162263fd4f5bc1846b54f226d58d599a1ae3dc739862be35a9f8898229fe39d4f051a861ce36c7fa9eb79d20b708d35d3f2ee27e7f8db4cd81)))) (pk 8 15 0x1d64c81cd4f0b35bcd91e21ee28c7e820aae1f67f824957374a90c68c20b753c3dc5536478828dad3221ba7f952d48308db9c90d6ade7b84b8f72ec991e21e628c998f10ef0e73dc519fa5494a1e612e1b64e803e32ce1b924fc611c9664eb0f72ec25c738519ba548c89b24cada0f703325c5d90336c1166d8298db25ccf04a94625c819ba11a7885b8c99ee0b764c5d9fe6c8678699fe374a942412e4e84d90a191294322b690a758738d71ee5d84ea060ab9a613281867d572661a6be9ee798299912b4274cb0819ba519522de5b4d90971462ec374a90699521d634ca30a91d6152699ee7989996f07f2ec33d0336c234b78bb0f736cd9425c5)))))) (br 170 (br 109 (br 92 (pk 7 14 0x4d87495e1251fc2dd572366689c8cb1f60fe819e224a2dc7491b364196494fb0929a67f91b2cc5b4b594307fa72206a19321fe3bc14d6b0f155ca19d231a518c696e2ee077064a10ff3bd970a19fe1d277851a72b989b8ff051d33214ef0ef4e45b469a4a2065b97e2ee0d89fe4280ca067487f8ef4e5853ac12c30c9d0850418ab1ee3bc8550c9c9d61362dca193314316e758428b728d030fb05b50c1367ba721f61864d8e71d6519e246ca5) (br 108 (pk 7 12 0x26c7307e9367b84d9393fc8984d8614fd3ec8d96604124a50cfb028c7d26c209853dc7f92e1433fc50cef1d22cc5f9d612e2ce5791307e92e2bc2ec57d934ccef0a192a11e38c1cc9b1f4ff30433c8d8a38cf1d6928d08e364446c759d21f615725c9b1c660ada1362cc67838da328c1367b96e46ccd) (br 116 (pk 7 11 0x1130af19e0aa2fc779d67880e26b8ff0f11a4eb27453c4d9ba057a06468778ff27446c3c53304d8ca818d26088d8818b9823a9e2fcff3ac2648d8f133c3c4dd0ff1330416c59316758c38c16d4f55c1bcab877a6642982b688d8af8af9634dc57cef1fe1e229e428a3764eb05f9fe46ccf0ff0af40c8d80e4d715f3bc40c77ace9988d98660840c7f83790a758a337581) (br 76 (pk 8 15 0x3f8678ca2723ac7893a0652dc6788d0fe13340c9b079a667798209b304fd0af1464a8a184689b1de60835cc10512cc4188193649408a40c5d9824a9fa208bb8b989b95f2cc26c9c99e7e82ecf301150353cb99fa7585f8e710333c4d9e22a8664010fb1de78878a362661662846e9fe1de7d91b3047d0a7a6e16e5f8e71360024e42fd032360832fc2fcdd1367890a36226e3ec50cef3c453c2dcd703f96e5fa064e844c7f1131ae3ecb71de2664d982528a184cdc919350c779676649c83bcfb3c44ccfd0599fe1de7d84d86b8ab9633ec653f4c10cf46d6d) (pk 7 13 0x1030c42dccd06689258867a4a29e3669b8669fe1a67d8579330450cd4cc34c579f6ab9de38c2bd033041a48d8229fa2365987d46933c0a2349d609d155850471ab3f4ab88d966162284cf0a1162758dd5b414426cb111b2cc284cf1a13ac6eb022361c67b86c4f72741ee5087b9867894a0971fc6991b0c306908f284a50a133cf71872ce518d598355c1627f9d666853c8b0ab8eb53c719fe2ae778c330539))))) (br 115 (br 192 (pk 7 14 0x33e928c18f73f465853cf7206748e48f727e27ea79835b4b183740a6e4ada2863ec4fd4f5dcbd9ee196374b6b06196375670cb166374e92dc2be798af9d63c424a50cb531a3ac6582e8eb1c96356d0cf28632d772f67b89c87599631ab696360c28c6353959ca508927235c174dd075972659430dd3a4ff) (br 82 (pk 7 15 0x7f494494659d61e61fc49c5b8264d7494104b68cf912798939961e61326593a75849ceb2d4494798449d65797e2ce0c20a6678a19961fc26d0326438c758d22865c94617624a518759e64a83084d8cb4e423c316b597b0415b4f316e448478cb2e4f708f0c316a5f8b394605e28cf328608f17e2d69b9e60a333d431f616a7186798634257c559967b9521c653c2ae5189b9ee798c18f750c136518e330cf1) (br 182 (pk 7 14 0x4fc3f450cff64c34242b1a37ec389f95314f24ad08aba8e1a654cff7246ecbb8ddabe2becb96b0ff53c10a53d3f66451c7f833c876ed871a1187206b58ff58cab9d21ba36ebb93f1a33aa4fd8718727eb18bf858b6e54c2a4819f658d8d60c1c69f87f8bbad6c683fd3f0b590e758d89bac387f8d31c63ec85aae0eb3fd6359c38c1437143fd391d26c81a9320aa5487590a6e8e496368591) (br 92 (pk 7 15 0x4bb7624a3ed3f1630f74dc778578f73eccf0b599e28ebb8eb65c59c3ec3f50333c40c5ed470fb2dceb27e1a61a6759fea787d9030b727255c764cb3ac51c16ca91251d26c99e5f8cc87584aa0630c698b5b1a4e4ab96306990ecbace1fa206678bb9a630cf70ff0312dc08f0c4d9494bf0d30851a67e96244859d031fe3dc40cb702c5271f630ceb32c7482dc851672eea387b82a99659d6b1627e8538c309b28c29cb70f73f42cce936585) (pk 8 16 0xc985aa7e26ec284dd855e46156713918d33e1f6c187b9031f66c54f64c33c62d971912ec69874a0636e7b8cbacebb8364bf1ee64440d8315759d8507b96a16a54865d27364dd02a8ba53c49cbf1621967887d8f73644e46c91275ad621610638ca1a4e13614333cc31c6136659ee1771ba749431fa8182a9251fa32ca19d6206b38bc8104f70553ac81aee59cfb19f30661d971b70f34fcbd879b0a40c55c224f71d640d6b1cf59db151c35c3649b12e1b2448b305194f364eb17765c1b23286c9d2c28fb1ba1966445ad8310359c3ac549ee2061b26e9d22a96e1851272fc9909517e4fcd90389466e86e9d21d2494413fc2a458d9109b19638cf72ce152177365257d41672dcd91832642dc00aa39ee549ba12516e3cc9b87996a7b9121ee1a44e4a79320d20aa4c9e205f2c434ca31ba0cb33c6e93f3dca97447d))))) (br 127 (br 108 (pk 7 12 0xbf0dd59c6159118d04155c1c646871882518c398d04130aabace6087183e9461d65f8b595f3dd390950953dcc8a860ef2ce678718830532fceb1ba748b38195674e418d1956730426c1ba9c9c62fd911931932ece95b42865184d96e24e7497212e14e16a758bf12e519430a70a30ef29c4f96a2ac3bcbf08b14e39e28cb51569f8cf3a420c5f8ab2dccd) (br 110 (pk 8 13 0x2540920c8a521432ca18c216e3cc890d23a2162b6a721e629e9cb023260329389382545715595061c573065a830b2a16ea7b027482d5930852dc348d88d8b0e55c12a51835c4a8c25ab2a7481c4b50b550c3ac18444895127214b53a5810a72d65e5393dc142162c0a7212a16d3cc9c87d2d43ec5ad6d2148934c69438d271323a449c59c890698b22724cba23e8698e318d16a588a3044a4e0eb49c853a56d0b118d5b4691832ce1629c8690449d653ce9604c1) (br 116 (br 96 (pk 6 10 0x2d4eb0b565455c284bb187266c0865b2606132c58cc38c390a29ce300c9c6bca4eb6853ceb1a40deaf877a660ef3cc950852accd) (pk 8 17 0x8d0f361c27ef0893abe5e46dcafb26332d0ada0aa0ee1465f90a5c861c2d172c08c38db9a15b45b5811720322e4bc8b51569f9ee13229c798939430355b4c094611a57841861c8d18753cab8539de30ec98c3a4eb685184694e11aa7b02428508d089528c26caf3dc106309766782e58135c1fc2fcef0ab50c65d5f15f53c17e77a661272745c83f946106538108a314ea98538d20a720c29d7927c27c538a10a31069397e2ada305d93a28c5b85b97e0421465f84a96ea98558b71a449c2fcef16e2d40a54f27dcf0cb1062fcf30b504311e4485a9c61c6558bf16d2be2e6c082ba665ec6f2ae1272d585028c611a449cab93e4285a877b222aea19e65980acbb12738c494cb1662be7985b97920c224cc844b025a8349560c24cc538539422ac15cb5153605634fc28c4584494e05b29c5197e1161dec89430a329ca133ccd)) (br 123 (pk 7 13 0x538224b72fc2e41165b8a32fccf0f30a31621466787993925c1e64a9125f88f09719e4d83f8eb50cd305f9d613a5c9961420d27584094a0853342145a96e3cc8938c16a1812d48d14e4484498d2ae9c92508f2e40491dcb932cd7) (br 107 (pk 5 11 0xb68b9055cf314a6084b8c14e411eb585a8b196b4ccbd9e655c890cb2e4cd0d32fc34d67) (br 113 (pk 7 13 0x17b33c164c39674fc59ca7b0a14aab8af8a519e0a33ccb3284614634a134c2dc519d615734c34ccf0952cc04ceb2c424e9c83fa7e24abd9572661254e4d30b13ac6912707d93a294cd09514f334518438b11465585b95701553cd302942928c5896a9c9820e627c5396b16350c255831621a65f81fccd0d34941fd4323c10e6996e3cc49c55d6713f10430634b022ae5ac2c5835b42ec7d8e78b134ccd30489) (pk 8 17 0x53c14cbf043ace04190a859270e65fa4a16a2841ccbf2dca18428309572725f85a939284a303e96d50c50cb50a128cb10a30b729c7d98216d29c2cd430ab10b29c105432e429c53d390b950ca30bf1673ec3edcf0fb0bf156429725b8224a70598de50982668224851794dc60d4f04490a5f9670851332fca796755c215390b950c4e4398a3286c685996213328410c5887f15760c55d332ccc134c0262b8b116757c2c585037b2e30eb98c28c6ae6272aface0ca5893230a2dc13a668ee5c849cb682994a4c8428831160352748d2e42645c9625f996143644604224b72fc4dc28ea18b72cc5f99a0ca2725f9961124dc162449f60a36449b15732c1d69c87597b2ae44875a665f9a6798428c105b9d6b38b39a6139194cb12516e0a62e4cb0691726997e17f17e102c294f2ce29e60a7217e32cb9334ef))))))) (br 133 (pk 8 17 0x49a661e61252fceb206a382fc5dccf3ac4e4a316e32d270418f13ac6c875abe9b8af875aee1d6678b70e314e9ca7e0cd5dc33ce31630cf09916e5faee7583d8bb9520222ee548209b25f9de28e01a95226e449ae0612a4dd0b513a0b242825912284eb0853c4a504ba8e5dc9b8778e316e9f85197b33c1aeaf87da7e30e9b912669e619a19a758f31b306697eaf8b738c19a3ad5f0935dcd71630b557c4fc758b70c32e4bf3bd39075a6e3bd436b42d4655970eb1391b23ac7eb260eb2fd87079a8ebd9575dc19a798cb0e30679f62ee778e33cc658fd4fc63cc2aaeb186e84c9f662c718334bf3bc50d47052946146374e355d6d6442dc7d8ef04a96a71899b0a1b238c38c9b9330d32dceb04396e6b86ba8e7e82a46c9de1122fc3bd9726651ceb495670f10b73ac1c65b9fa1a638c59c59d8733c294fb55c1b2bb9430fb55cef0ef1fa1baaba6ec1913) (br 137 (pk 5 9 0x2ee61c2dad096b05a9babb95f3dc635570dd4dc5ac635371b155cd7) (br 123 (br 192 (pk 7 12 0xd099726667c33d030cb94a0998a677d976855314f26661ccf99763c2a6658999c69f81a6c9a9e13354c4953f57cc583f4c6a9ec78a7b0eb697b05fb465ec54c5ed431ae32ca51431bb53cb709315e3c4cfb1ebb8af9a318754c28c494eb0d72d4c6a7e5ed73) (pk 8 13 0x16242a721bb5ccbb97b16e19eb59520d76acbd9730cf1a632cb98c8af61521a5792dc24c4fc6157b326bc8bd8058eb4fc78ae61cd2bc5ed8b1e2bb83e8819d2d8a8e1ae0a91032d55f1731967899e1e235cdd0c98c22ec57d393ad6b654272498c794755c33c758bcb0a6c57b005b2619ec38c2af60b22d53f5cc2d47e54f28635c5e40554765435dab18f16ea9aee3160fa162d89571435ec5a99e13e13e6b85b8a113e5f8cb3ad6b3340bf1ba38cf10e30cf334a14e42fc5384d81689b2d4d71732d6718308b53748908f12e19727cb51e207b28c5a9ba1e23740febc96a719525289990313305953cb9a7e07262ccb8c597378453ccbb322ee2ddb164c5dc9fb1a04572c2dcb5b62c38998bb93f2a653c9995730ee2862da31772e69fa8e032266266a7b320e65dd8d685c909fb562a655cb5b2628e63d876456d)) (br 116 (pk 7 12 0x33451c5b97e16e65a7e0b74fc5b45b9d66b8609de0c12dc4fd4717b2c61525f8418bf6aca98cb8ef16b53c61cafa8eca84d99717e27e28ec3a9eb69ae2be4fc2d5473750302d55f075abe999ae065a665b85a9ae9f83053310367cef6040aa2ec6099e28e6181a4eb35c1d6bb8054b75ac57cb5aae2d6b199a1d612609353ceb57c3ad6360537) (pk 8 16 0xf104ba066e8e31960816ccd30d31967582dca90179f6788eb054a6e6e8999c632ca50a9a06704d39870dd4dc3bc9baeec0820853cd726eb594709b8d27886187896e51ceb0b50891362dc2a6fc9971ab4cca935c022549ba1392dceb06e9322a4f1295ad1372d60d2788eb0b599e19ea3820a6e6059f2c432e5f86792e5dc5b83acbdaee2dd4f0692d62dc63c5ba66ab82fceb0139c67da8e1d65ec016cb8afb5651c4fcb19525a89f9473ec2a6c0853dbf31651d6d15f5e4bd8304970934fd6315f5ad332ae6b8bd8fb1634cc2becb84996e2be31eb1aae1f6bbb3e778cf85b9d607f22475abe30ebc8759875ac3c41a6afad6b18c7aae9b99a19e69c14ac79ae0d758d6d06b97e3ed7705fcfb38c714d99af16d64d9713361557075a660d266833587206b6a8e0d0aeecf8d799355c7187db0a4e41472a5330cd40c126c29a65f9de1bb28c194eb1ae2fc2ae5f8759ae528bc99a157265854dd91)))))))) (br 182 (br 146 (br 167 (pk 8 13 0x50c518519324b8518fd33c33cd90970b933d030a72063024cc264fd1b2be9730e91b2c39d63324ccc09de16260c748db06db0e4fd2b0db05330c4fcd31c67b8af8e92563dc33cd32d430c2fc8199e34ca30db2ce4fc959b21ee61c225033ace705d8e335c28cdb06d9466785d8ef18338c2e4db3341623f86d94627e999a60b65f4cd9730db4cc5cc4cd7d1cf1d2deb023761eeb999b1ce60d930db19a14e748d59462dcb3833b0638d873acff09cae637666d330fd1bb6bc3dd5f1c90896c5a10bf1c957ccda66c98759bd0cf2bec993f0be9121c96eceb684326e4a66c080a62eceb724a387587e8eb74436dbb65d87066a6637635cfd5bcf3) (pk 8 17 0xf727e21699873ade0ae1c651838d3f4ccd890b0e185f9ae25cc3a6637a615b13cc3bcdb0db3f433c859b21cf2346696705936c8582fd733cceb58c5bc3fc31e75a8e49c4ad6758d430b121649c2a461dc93dc79ce49d21ae27e7181fcb730e3766b9773cc27e799ee34c8190b06136d330d70e339c6d8e93f42867b90b0f736cd92ceaf865c758c79a660cbf9fe0e94cc6d8d91fa40d5f05f9b63fd6724e1e63a46d86d9fa27e5ddb107999a5486d9b20fd1b2afa662061961d26ba660ff3353f0ff49dc90cf0d33fc364e709f9debbb221ce1fe938365c35dd8364c2a459d0b2ee3f442ce30d314634e2dcbb8999ae669e626628c818fd3a41a6188b39fa738e790b0e95dcd95bd53)) (br 98 (br 200 (pk 8 14 0xd1a7230ea18264fb16727e1d67fa66a9859c870f11f65189f83bb7a7b8189b644c1d6cb8799a61f67891b2fc30e30b52ab81842647d946062364db0fb26661cc987da7e326d19ee44c3ec99857b0e30e4cdb313968cbf0d999361c5dcc9b46d4aae0613f4264abb460db3f4798bf0616ed3354dc51773261ee999a30a93cc8d881a8e0ef2163fc610ff2a436c7f9b20f72643f4a90f69f96bc265ab0fd68dc9053364fb06b932386d187d9136ad6b55d85) (pk 8 17 0x9982dcf70518c233c6c9b61426346c9030b73ac2dcef17d0c33dc698be9d640ce74e4284c28234d70a3374738bb26428c39cfd2665f4a90cf1ba3acdb3cc8da9e1461862ecf70cf1333bc5bcf70b3364db04c8f61d66d9e61b28daa658c30e7f8e8a1626634c1de998089f67e8759b26d86d9a3043326be8529f619733d870ff1b6999ee44d570e08d1ace0c24c4db55c374d5a9e0678989b695aae1b62fa79a9edaaf20993dc28cdb0519322fa548349b67980956f0f311ab999b16f615390a927206d8827e9335bd470518823ac5bd6750c3cc1ee6d8759e63084c8739fa548f154c53c4ad7d17d39c7f899b0a2f242c3758559c1fae484c8fd1a4184b90f71c37553936d570209e655d138041c93ac9901e8fe1e6518132e49eeab91b2a478830ca90549ce36c993f437489859d5739c3dcff0993f478baa1670493dc664fd26410aa7a7226610aab8348853f4a9614b1)) (br 82 (br 194 (pk 8 16 0x850dd5bc1b6d18bead6146322112d899a36cf31832ce7eac61333f436c6b8c11fa0e342c16a1f632d333bc7195266b222d64cc6eace1e61c636c738fe7b825cf344d570d719a3dc264db167304346518f713332658c3dc99ade6d9fa1521636ec6456f1a169cbb8eb2ae6c4cd0c89826d8ab9ee7991b54c0ba758958eb304818448eb1934ccb59573344cc798e4b265bcab9ee44cb3abe1ee5acab91b0608e27f8c19ce0fd2726d8724fd16755ce72747989989997d55c8996763d4f) (br 202 (pk 8 15 0x1c63c49987399610b21cc10eb067a065bcb19ce1c6519fa087174609470dd5bd431630e754c3f54f0c39d6a1b061522569c84d9fa2be264cb09d50c2be658678d74e4a19fe02a25c718cb1c90413747389fabe54dbb12b29e57d793ccf70f70fb2ce78857dbb2a60dd9327b9031a4f309d32c6ec132309d614681a8605b15f55cf71b114681857c612c675a720d2164509630550ef18426c308820aa509327e81642667786b95e7d8789e63ac7f9324e4c136c19e6da2629e60c284f72260a35e464d332ee34826d0b01c5b12c60e299b767991b22438c14640299b7644cf32a4cd07e8ef0d193ad78718fb2562cc4ace74fc4fcd7af210e13666a1635230e95aeeab89f90b1b7356d797704cc2650c608d79fab7aa62861393fc28c51cbf2e6798789ce3f53f58d91) (pk 7 11 0x7b81c4613cc35cfd23630644cc10f70a98f633cf30e70cf3dcfd0d746c890439fa01954cf315746ca902b8819ceb39134e442c1c4604c394f042a66a9b767991b10b1e69c81a8389e65499a0dd1ae42c0647bb621fa1c666a720b621ca9182ab83f87b9ae374608d19332a455db154d91))) (br 66 (br 194 (pk 8 16 0x42db72de1036c47d879a663f465d6b58c58c6087dad6216998b18db0533dc35e39c7d9ee1826db461c642c7f8758c13866da66e483f863cff724608184991631bf6ac3fcc79c568dc91636c4609f61322c6d886db7a51c58c3edbd0fb705ab5ac36c68cff1a37a4265f90ff2a437a1a982426d8a66c883dd6b44d5707b8db3f475885aae0ff7242d47e92758c16ac887db92c9b460d71bc7b8c196742c1d6748f73fc25c7f8f7099304db4cc49c2d49992764c2d43dc7fa6636d576c55312710b64c51d990f755c68c8983a4cd06136c7eac632e1e6705bb226b78758f70f71fa6d89fb7644d931bb1a11fe7483a55736cb3913665331c332e55c2cea3b3264d6b57c36e17699b261d21ee1827d9b639d570db2723cc5bcfd5cc32ec9abe2deb39130db26666cb7b060cb9b61fe99b2659cc19736c54f) (pk 8 14 0x2163f433d3914f0e754d830f308733c54cab8fd2240326e8d71964c9ee29e898c996f06e8921e6a3b9228ed884094720644d3900c887266ab952304264342c9b464ccd8aa6c8842c9c8a98499536ecf32364499a28e334659b11661462ac57d8718732ceb01909332c32d2730454c53ca99d66e8c08229814fc8986eceb362a789987bb026c5533cc1ba3888190e2cce73a454c0f66b8e32863f4659622e62ecaf835ceb54c15257ccf1b137463c8955c224fd7242645482a56b32c21cb190b3f42654359c28e10ea790b3f4a1b0615335d1310b1990c3bf2c08a79536c455c24d4f724f3236668818c0abe54c3bca395372435d130658a23326684f9660ae2d661ccb3ac7e454d813922a4dd3fc7b4d89993025dc598a9903374e73a5b5)) (br 90 (br 116 (pk 8 13 0x57cc385ba66a78b1860a662667587597ea3859841982778af94f1536453f19155c57ca986584f99a286c08bb3ac376ca8c0abe55ca99ba2be9f9ee0af37454cd744c1124d8ab1760a254ccb061153224cd15f2a655cb18ab9532c65d8469566c8a98448a72ec29e2c8b164cc086697329e2fc57ccb61c559d630e0a60863cc71053224cd2cc1ee308539b22be9386cade1e62aca915f2a60e2225c5604dd07595736455ccb1ae042b78538b318709357ccb1870b158cab9c69386589fa4ec09827f8939030c8a0624e58ccb0a91532c65d9273653f021ca91562ecf70bb49c29eb594740cdd04498736457d032cce7) (br 200 (pk 8 14 0xea8c130e6c41fee880a539724d8a623523a2db8dbb62d7868d2b5dd571b3392182b7aa60a34e46edb31335ac6cdcb58c1a630e326dbb7a0b22a44ca623923dc66a8e13228e44cdd42c1ae7dade1b24c471a6606c89c9c67f87999e519133055711337a346998e48c10d796e6a5950609e699ade27e55c3047e9a168c6ecbba66c982fc89889b6eab93f6c5537144cc1b365d950ff206d196f4e465d6b1973564c459814d6332644c58cc9b626bc1f629b5619a3dc89832c533fc51ce768dc90bf1ee44c1c65b91b36458c3cd332a42a442d392c4d70eb0873647553922660aae1e61321ee7eade46c2647d8d5b4635e68c725ab4cd570cbb4635e3669f96f4cd9313f08355db154d85) (pk 8 18 0xbb81397e3927d84e48740c1ae44821cdd55ca1a160dd34c725a304150c1bae28a90cb26455cd928c61c6b97e7f8265430e716340d39069b2a2164c93930419e7184c80b425224e73f4b11390a33f464c3ac81a723f54f1c554c5bc61cda962a1b0630a12e5e432e6e8e2799431fa04a16204a284184b781ab0215ed888aa786baa627e19ea7818aae18629e6baa6c780c8a99ae4e80824d9a630c6b8e27984d80c9ae7e91217e36661ccb1de15f2ae54ca199673825c549e650c08a79b0e6e812451c1bc7faa6308a915325c589e66b932364f70718ae1d6518549962725b8518cb2c460d0b13327e604c383bd4702550d63133362a785997716e2664b881b62a986b9770f606a67835c492c64b95219557ca7a720e22a635654d8f15306a389127b9e66682a4dd2a61baab82a55735d13))) (pk 7 11 0x3347b82986c9b6266c8aee29e6e83bc7b9b639c3dca932c29cb38b1ad61ee1b6b5aae2d639d4f4e42064e822ca78c33dc819ce7491b14f0a99634cca79572240c4758619331bb20ccd3a464c518e91931467b833cf755ca90eb19a2ae9c84cd9502934c55cf72a59115744cf3)))))) (br 188 (br 167 (pk 8 15 0x57c5bcf72ce2be6d852852b664c4255bd342be87383f8e73dc5ed030f735a3d2cf9e632614abd9fe0b12aecf8b5ade362c9afa1573dcd6839d5767dcd0e766cb9b0a05dace11e848d8972212c286f4956b42dc1d628cab5acaf878aae529ee1461a6b595f40c778ef8519570a32dcaf8a929414ae48b1314e70cfbda30e5ed5f1b155cf30c1a7e5ec6c55718759caf8c697b2ae59caf94a7fb4a1622d673833d5736c1527395f40c5ac2eeb7b5a4fc1566d85b9ce2a4af94a7b8c997b09fb06ab831ad7b5ab795f3fd95) (pk 8 12 0x719310cd1b67783acaf30e654334cdb0acb885ae61d60af4fda530a1e2186cf8e30d98e367d851855bcf7071b4a1b60a66b8dd1c63bd8540d670cd33e5ec6c9c117b4c4be98d07186c8a52fc3ccb999a24a7ba7e5dc27e7596f1475ed316541671eecfa7e0514fc609622565cc52b42d2abe2be59c6f46cd675f43ac392799ee1326d836ca56441a66d8e30a51b6958ef24e0a52fc719feb3b4a31660c5fd7b0d71c6d18658d9b2219e294f70950a53dc29ce736d2b6541d639d2b0a50db0d939d2b67c0a639dc914a7b871b061bd69c375a934a0e767ccbac61ee49d830b538d6761557)) (pk 8 15 0x14f6a45bca3957644206a790938a44cd482ce61b465ad913145fc2d6818bd9a62d6758d953c1c65f8d72c44c47e8d93561d6a39b63021463656f0e71c63e27e8d9392af9ee1770ff4c5971315bd671671a914a4c484ade2deb1858ceb51d914945cc3fd673a2604d08e89bb09558c53d570ff18a1b136c6ed873965dc951091fe1864aa8eb39136a5a51312e61861b62f6b5a063fd6712b2e63b6b38588f321258cb9875aee36c1ceb7ace928b1b6224e5cda354c40c5ed6b34265c3cd6f53c36c39ccbace2ceb594f55d85))))))) (br 133 (br 163 (br 158 (pk 8 14 0x4e44c5431e6186262799ae097214b493136c4fcb489c8b998519f285692ce989c6093a720a92ac2ad3f18e659c618e1f618e65aee27254ca18fb4c4ef07f1ae1127d96b1861533ec31cc34c4f33345a4b396b0164b538c6da622ee55c3bd3f3342d29c95749cc10a19de39c2d5531852ea2ea7789c9ce1ce7986b98636d6906596a2d673a4e818a48bf97557cb385dd431e6aa86d8cd0ff15736c6b9061fe04f162799ae136639ce0a7334308f32fc0fe6b873cd727c1c65294260ad614e1432e4a30c72b4156ba982c386b9430895a42fc2ea5acbf27e669693cc5186b898aea2a6caa7205b9aecaa92071ad630a9ca62292ca824ed8b2a529825a81c6b59820a32fcf330ceb) (br 102 (br 96 (pk 8 13 0x4194e09735cf30a707f94e559c60d27889f8ff3ec1d6618b9a663c4152519f677838d6d025c6565c5ad730fb38c38c6904fc593ec3ed6b615690b39ae3cc22ce30a73bc3bc5b9f625c891971315acbc841979615392141464fcfb0832d63ed730fb38c22c2bc939860ef35cfb12e448538390a75e45acbcaea9c92a2a213638c3ad7306109b29c1ecfb5b429c4fc7f9f6c2822835c650af38d951a5690419de15120ce32a41aeca84d8f10af38ca70a71c626cc34e4a5) (br 121 (pk 8 13 0x89035a6e6385a830d691a4554928aa96a0a526e62c6704925cc322429415cb54e4bf1691634fc9889282856d0a94c4a312516a6397e718d28b69062d64587d1370975b4aa81fd3300931c0921a92e2da58caf62c05ccfaae5a8554bf2627d815e5a9120cb92e9285796a9c9620fe1f6b182dc7f2942bcb192e14a5d41c5254c4a935c2aabd95702bc499125a8bf142638cb84dae6554284c340c31c31cfb4fc2d41f46913f4e450881861a66266cb89994a0834cd3f2256d0632865b42845a953146286b496d2949fac630a4e44e55f15315f4e56d035cfb615691690af906448a91633ed754c4ef) (pk 8 16 0x2fe5f9d62d661c55855a62718db1751851875b4b50bf30cef0b516b3ad370d91e216631ce30e33bc2c4eb50c1f44fcab12e11629cbf0a710324c5189c93613f2245393320c5f9de1161de10a348b917e539e21de1553bd433ecb7089146146598599b614a10a59cb7a6218ebb834ac614a51831863abe58d390319672be988af966ba82956f30e262b1ada2eeaa9de07b2d46c8af05f952554b685f96615698946262639c617232e3fc778a358c25c558bf2e6a9898ad60bf4e5791530a32862866396b58d6d1a713634ee78d797f0853fc2d4ef0891725f96d6e42fcc70ff17e1363fc5f9721842fcd95dd5516b13617e17e77aee31c2fd6309f1de2fcb705913651aa275a4a1f62841f6146418bf29440d3f03aa7e10652a62548638c3a7e9c87d9721063ec4b9b60bf2e4f11691274c49f87f8bf0b54fc2a4a32ac2d50338ccb))) (br 109 (br 129 (pk 6 11 0x59cb9943073aea186b4856ad61ae30d6d0639ae50d6323c1fa9b8d714339d6f0d713650c31d630d71ceb6abe2d2554264d71375cc3c4264e750caf0a70d72bce3) (br 108 (pk 6 8 0x12eb68338b32fc2ccb913909707d254c13fc26c50d5f09b1554dcaf0b5861a869c8c13fc55c6b5390b7266789de0c21ce116b58b90995b5392fceb) (br 96 (pk 7 12 0x4e435c35c579d6ca83acf12d23e87d8970993f4778f11d60329cada0561fabc83c4c716e35d6b2660567d8ef4c41cc26d490eb3263c5952ea0b78579e24caea9887e8eb5a430cb596909b5d5392542642c85ac996941a431c971d61de78ada3261863fc26ceb695490d7ae664c3f4970c712e20c12e7d8b2c2ad210618e7881426198e71a725287f8af0b31793743bc833ac85) (br 120 (pk 7 10 0x992aa2f24cd4913330e5cd6d0b99deab85dc990995b5430a9a6e0aa5ad732863bc14d6d4e42c6ba8374bf5b40d2b694907198e4dd3914950ca51430c7266b6aaa618568b58b5ae69c8295512aaa186389c9433ad6d0ad28627218ea194ab197216f54416f2e6639634e4a194a1496549504a9722c64c8579635dc264dd5d531) (pk 8 17 0x3bc39c30e1fc9915a4b8bb96d2d242a8602c82e4b8b39732d613a25d772da3085dcb91870b97256d2152500b8bf26412e4c8a19ce5788b0971ce5acad14328c2e6ba89b97330a5d57905caea92835d6b5b4854e44c45282dc32d4311e30c9925c2e5390539f617e4b86b8a8a866e8b695727250ceb0eb2c41fe1ce5f94a2c62725f9d65c90a638ab8b998e32a578bb8a8ad655c295531a52a2b395f2ea55412aaab2a758529732921d6b397558c54c55d3309730cb184b8bb8c24e4eb5b44e4308b689c93a1ae30a4a31432a1e92a0c2baa6216e3ac39caf20428c4e43ed6f39263858c7253131cc30bb8c72fceb2841954e41056d3ac0f5312c4fd))))) (br 108 (pk 8 13 0xb5544c28b1a4a6544ad6914324aaa8b789f9694e41d585099314aa9255b47dc4dc654789de7589c9251632a6d49ae0c750cb986e9c629250da93fc58cb90b192535c1826b8ef3ac25c9c9fe2c630c3749c9fe186494eb6a45545993f0ad3acb49724a89c8ca87798e608a19a93746a438c494ef654eb0ef286b19461fe1fa6b86e8ef27e3f56f09b2ee31c9fa721de7887184d9ce2de778f113f18238cc716f1e26e946b6aea27e39c7783756d1c661858c999fa2dc929ae0dd2de1525bcc750cff1931972d639d430d70073bd253ad670eb1fe5b40aa292ca82aaea4a82a98a18ab69321773acc31950eb16e26444ada5a8548af12e12e9986b9722aa2aa4ca4e2da619fa0b93ec49c5dd6325c2be93893ada598be8b9ac60d259d5117755449c9c9635b4eb494bf) (br 110 (pk 8 14 0x95878ada2daaa875ad21fe548428a9067163286638429c6608ab8c71c618e132b1a6230cf11271ae8188193708538c5b8264ff50ceb0650609d6788ab8349e2d483c4eb0f131c5a82f8938c757c5acb7859524c1095973305694c49502647d3c48187d8e3256254c1063ac60a921d694c43ec7185484a9824ac5bd4331cff0639326183fd4314938ceb28d751bd17b0e32e6baa625441d640d755b438c1f4b7885262518619e240ccb0fb0ca812b18b19e216a818b98e30a32a2b59d6a1ace1e63328183ac2b20605635d3106b8ca24e35c890fa1c635d492d42924c92a608609520a932cf12c418679832cc328c0d4294990528c2518d2853aea2eab69550815a4851b71a932ac984d8a5214b53ac3fc29c214a31261fc9931cbf) (br 107 (br 95 (pk 8 12 0x9895268c1c620c3b96a0ee24c991a34cc4595e16d4cc971632a61522bc459c6938928b1a9207724c4cc4b9521332948954414a4baaa0b125c44ada0a93ec224b52dab482ac725330854944c952163495394c469458858c590b53cca90a90892d527044a629c88b01f952929c66385c85455319358c9903188349c4b825d93264b509708564c4d8d2aee9985ad6316654c5ac8b1732a658c63829463224b54e455464d672da2a2638eb96758c264ba86397716e998b3ac620cb94941ec4c4850b318e54d3906b1662be418359531ec9704f18e61c4b84ba660724e44b96a449e616d2d42a6c98988852d5392c4eb) (pk 8 11 0xc10c1524b489c8c16a41d69c8bb9fa494b917916365d311030b50cb24a304c73bc4e4928419821633f45cd3957c5e4929de7590e10332c40ce70c738c5cca996317f4cc214bbb260e769457d935ac929d6b38b68de8349555b49704b952156655394c40a9494b538c54c27425cb55b43cc29d6d2ce2cce715338d0307d98e2a618e5a8855b42ae49c8f1fe08512c9895e1032d48316d17b49cfb38cc104bada54c20c9d1032d42febc96d1c60924c4b54e45f438c8512a206b3864cb393e2fe55caf2d4c13acb1)) (br 101 (pk 6 10 0x31c438638872fc14258823cb12d49285297e93828cb53fc10e6098616a0c6294991e638c12e5c83a8fa49425c4e9325187f8b90b1a720ea548b54c4b104d97e0bf2ea5185fac65c89f9627e8588a30a32623e8a73c4e7) (pk 8 15 0x1670eb1994c45bd672d23c54308f1361de5aa061d6798988ad1d61d65c9621631512b4b928613e9b84e9de2c649c5791e1f650c9b28c59c3ed6b05295213a4c88b131494a30928b53acf32fc2644c478a922ceb487f83f41915298853842932759621e231c7f85788b1932642ac4ca72102929d65f98a16a156758950c39462543ac654952d4ef05796216228cab1427f84a84e55f09b524b50b10872144a8338a32ae2a62545195729c5b48f0952dcb50fd3ed7549c2c6788ba8b19e20b6494e70a2284a30872c422d6715709894e12a7d925182157304b55d5270b115f5ac1a4094b129c14eb394224e4e440c182b682ca629c89fa4e5896a494eb31c0b63ecc706098e4a89382bcb55b43ec54863a4e988b30af98e758759fe58877802d5f31d6730c3f414a7ea4e16275858c870a529c2848b16a0872a5250458d229c29d3916a495270539e249c10a2548b16a9c9253acc72fce3)))))))) (br 175 (br 146 (pk 8 15 0x19a639031033cc698639ce364364638d30a540cdb0ef3fc2625a8c5ad20f6638d918339d2709b9ce9586b8cb2c6262718db0e71de316718db40c3fcb68b4a62262718f30ff36cd30f3052a629399a0e349cd954c16633c6599a39c38d750335931bb5ed770d33fc31c31d7549d3755409212ea89ae1512aa2aa35a4c84c98e06514c348418b21c4cd294d73cc65435d6d16d5840d7615310896045fcb9ac6a89550d740c6145f963302554c70cd364ef4cc15e40c5cd3308931c61d693346d8558c738c26c7f8db2ce40ce70e736543) (br 137 (pk 0 0 0x0) (br 153 (pk 8 16 0x89031ca50c75ad372fc6087585c8be96b27e758c30452bcfd02d65f9d62d624ccd4dcf30eb304d319617e6c82bd432ae0d215e989fa6d86184498e18e50d631871752553108310a25420c6194a60818e989522e414a98b0e40c25cc132c26432cf119a0d21f4584f1095284c136c2b4609b2778b49512ae12a1264298134c5acb517d1b6778ba852aae4f46d9961515ac55ca9aea14a5545ad512fc2fcaa816497544194c136cfd16d2c20725f8b12ea0cd585570669d6326b5802ccd2955505f5312fec285fd8558458d550932c62fec08bfa625faa22d62febb8348668b1169305971855fc4ca629e9e66b89e89b8598a7334334b09de608508284c136c304d950cff) (br 161 (pk 8 15 0x678db0db31c548cd0dd1c63344a816d6727a0e33fccd294c10529ce12a6e8e320618e37416d2c4d19fe294c1131182204529327586e8eb0aab2a4a96736438c18e819de32ccd2d44dcd589e8db0a733419a7face32a9b8972942b4528db60458479aaa1c63646685dca73bd630ad1c613d60cc0b3e19ad58668669de2ea36d9558cc70a50c736c6cade618bb96d2a663c2aa7583199a0a515a758274a531cc308114a38c31ccb0a5304b50aa9d64c8d90759326d9de12a12a4f4eb07596a668408cd1556043ad316843ac6693d63d3f0589d62da58c3ad312641b6039b20eb264b539d870ad056906b385d4f11721c60ceb39d61e61965a99a638788668335ab33ceb4dc2ea19a9b8279b719acb89e839b4a334c0ace7585a84a967374c73fc5d4b38db12a2645a86dac62ce7f82e44c98e788d90850cf27c5b4b316a1b2be8ca96d302b39d67382d4e740d6b) (br 159 (br 181 (pk 7 14 0xe72d21bf4c5790c719567c2e57517eb69610f34f46c8ff063b064f47acbf62c2547f8c997e0c1614ca9815d43ac608f34f53703f97e12a4f422c5089c96a2541829ca7a6385a422d3931cbf3ac12a608d93fce308303e9a67884acc73743acd90349d61d6678ff38c58410a698529c664d310ad1b2939fa0d339c788e320665ace1673ac2ce679c60b694261cc70b93c4cb05b5af31c2fd373cccd) (pk 8 16 0x60a4e11e294c738c738ef0552da6c8cd0c11a6364668758e712b36436449c4a982718b699a7f87382fcb538c6694aca8819631a619e758d913114a63c14cff39c2f64a8bf3bc1f4988a50e73fce307594e66af21fe64c3652b0ff38d8708f0ee33c294bf0b10508fe6694e0a63042fca531c294699ce175334819de0b118e7f9ba139204668b93c4cb049bc21826685d4c13fc3345557509b9fec1af22dac3aae14a314aa8b3862c69335795841e2b3805e5f94a2a658cc9b1e59ce70eb34c2d4cb0810cf55c23cab8812bc1ec6b45096a32a4a94a718d93f422c588788af18e5f93d0cf3ac12632eb18638ef30eb6832d395e45dd3d0eb4dcb5334f3)) (br 149 (pk 6 9 0x17e9886bca569417e98b0a13949c4c4d354c4dc5a4db55c32c2d4d320634661c32c69a623fce30b530e4c4c11b63cd3d) (br 155 (pk 8 15 0x758a518a5d43344f5752d408f5ed7732662d551310cd1ce528608cd1ce3bcff18105394aa49692aa6db2a17b5245ed555e424c40ca505a94a17d4f5a90c32d2cf85aaea33e5d57904a8678c14f4a5654eb0eb32e18e40ca518b5542959505f94a618529555e4cd0cd60430c5e4ca9d633e63a6279830ad689399e24eb394a3062c4baa6214eca8d2834cbf13136c5eceb36aa89555e4fd0a71ba5d439c669832946d8ff1852f62eab986eb06bcaae1572ea5a46099a27a5d5932ce15a292609fe079a7a59d932dec58ba820ca719e1a66386095a39d3d1931faaaa4e2f632a59cc1b262fab7a620fd4c47f8798ca9b659ceb6056b) (pk 7 11 0x1d65a8305b55445ccca9a50c71e23ac62cb919aaa838d550bcaaab9aea9c8608fd095294bc9b507f182182588d1b6a5a8b3aaa18329438cff2aecaa920b317335c35cd3142b585acd72d416a6b94a14e2d66995a1392ea6084c4cb1825a832ca52ea15a7fb2a0a5206304cb61ce30d71c62b45accb39d3d)))))))) (br 181 (br 159 (br 176 (pk 6 11 0x2ce348cc8b39e2528529820a32a433ceb1a614a609fe2ce0c23c46094a9383c4c16041c617e798fb2245499a402316605670eb1a6364ff3141d6c88798e30c73eccd17959d85) (pk 8 14 0x33420c7f8c75d431ce30c75b46fc3fce339c62c4cc6bd6f1632864ddb564449c9bb0a3421d627266a86ba87d87f9c61fe73862d8128616e719d69e8d08ddb6a17e3357f0f31cea18d99f619a364e35b55304dad232aba8b4a5659c19ab48b48e32ce75a7a19a62cb3852b2232ada8304cd5d43ecc58c5acec292b5b5570e70c71ce112bfb061ce36e605375d420c738d31bd0f11b2ca9812b56705b844966698508b518329c4d99e9e89c97509bc5a62cb70f159cbf15718e12a5b88307e94e5f9c616a1932545887884a9d65f85285f9d64ccbcaceca8448c597e0fd2fd676d42dc374629ce1794dccf1a6182658439f61d639d6718b1933ecb38b39d65faea18e2dc5f89b0bf294e34c42243742b469ace7586e8cb18a34ce70ad12a314d91671f61a67584a9b271855ceb0d338d3d3fd49)) (br 171 (pk 6 11 0x27a182b38cb841a7acf88f2de12a16a609fe36e1b22d273859db3087304614ba8b9aceca9d616e5d4dd3fd3725632a59c654c2b063069c8bb8b3859c832e6678b39fe75a7a93913) (br 147 (pk 7 13 0x185041195334cfad20cd4dc5a5732ceba8928698dd1e2b38cd226b69611bb2ce026cb8bd96932e31cbf0e8aea7387585b99a6c8738d72ce654fd2361023ac788788eb3165c851835cd31063165fb5a17e32cf13346e4678ff1972fc4dce70cd17363cdf9e2ba9134e5550b991369459c89b6a17f16735c2646397e7589898339d251ad555510a318b5fc8d86797f11b2fc33e60b5a59d5108daaab089b8cb9ae32ca896139d3d) (br 155 (pk 8 16 0x24a37ac898513307fb020fd36c6d4cd654c2b5a36a2661d63cd87655915a42725c8d599a2e61d6c693365436edab16605750c285aaea0d316a67982758bd9ce1d6272668304891aec09e69e8ba8db18303049517e6d8609ba39d755bc34d932f62665cc19c2d47e9a63643ccc72fc2fcdb0bf59c3cc6086098e9e9ae0f32d45ec6b5930f3605b51930b1605a50bf9822fd951a51f965402b2d4cf17e0a110a678bf694215b56053d13130232627230478a6216a16a6bb026786ad391e2654215812fd753ac8986086553909890aba8cab020399baba982759331b27fa9230a6446dd972ce4f46149eafe0cd7644e56913d2cec997e1b62f65a4c3822b26758cb8fb3346e9fe2f265c9e8ba9691993cc78a6632e24a7fb26c585f93d2ea0fa9285f99a1423fc669250cf3f57b07999e3764f4eb17e3fd870b3875a7aca83ac5f98f3cc7899ac9aee44d55) (pk 7 11 0xb72ce2de163304d90d79970fb5856f374c71672c24f43b8cf93614e6bc2c23face4186386693d5dc525675cceb0bb0cbac60fb50d512724f4c74ac2fe928bf95361c5fcc1173106a1a6613e32a5b44953161c2546d93d2fe59c31d633fc544a4863aea58c2dca89610c7364ff5bc32c2ed430b194331cff4ace7))))) (br 146 (br 147 (pk 7 12 0xa713e14e2ccff1372fc30aba89bace0992fcbaae66785d4cf09f2cc172ba97e6982dcbf35c5a463d752561d64acd300f97e16a589ae32ce70c1a6e26e60c33d670992fceb3642d44a8b10cb3342a43f82a4d3156518549fa3ac6c90e7641d6106669fec58438438ff5545558b5d4e3) (pk 8 14 0x5f5dd6f0f30b72e6bba06668d90cd0ad5d4c199f2ce758b499318f58c364d7169326326b684bb0a16eb082dccd19336cbf3ac2dacb821b0a2a46b8cb0cd36c36cbf4c465cb18d70d73656f4cc1b62d5311d6738166bf8519b6998d30428d35fc5cc5a4da95132e4b84e87f12e59c5a4c539d433acff18b1fe1a63ad9f36e61c3342fc61ccf3ac30e759de1d67fae62ee1527f82fcff1ae0d240cdb4c41fecb99a3664e4c98b38db306c583cc62d933ac81b3ec283acd319a2060b6758cd0cd2e4db0d31d67fb2ab483fc59d771bb2ce98ad2be8644eb1c90db1d67fb2a17eb386689c9932ce7581527799a36d035dd55077a06206668e68d0b0a19a0032e6669dec581a5a16a4ca9d61b61ce6985c9a932a1722fccd3acff5d537)) (br 153 (pk 8 13 0x5485f9e60ea0f3334bf3ac2dcd909f85b9552ea16e7997e75826c5a4ba97e7999a07b1494c4bf36c6ca6e0062da58cf30c78f316e2fa63cd9b2eb6aae2aab0855c590cd2e4989b60ad55c62cb099a2ae609d619a19ac2961364ef06db3e2eebf8bb9e61b60d33ac9f0799a63ed7f55c1b65b847aeeb780182dccd1b64f55716d1815556104d85492e4f4a50cd2dcf33bcd70592da2feb08b696130455c6b8669612dc5f9b20ad26eab9b62ae698bf8c10b734c2b4c386d9754dcbf8034b334d573acff) (br 125 (pk 7 11 0xff05845950c5a4b79e63c46c99a58c36c254971762e46b8fd1e21765b42ea5b4bb3bc25cff0ef16e9b99aab827a798e6aae9b9a61a61e234c6c97216a29412e408409767786997e1c63bcc105492e2e44386997e29ccb1b26686e8538b308732c29ce333421cd93fd3f) (br 90 (br 195 (pk 7 11 0x59dad098a6eda97d1432fa0e350c79b6a66aa20ff5ccb38bba861025f438c758d73f5310b396e14a375910572727fb2ab484495713246c4e5954f435c6c828ce333426e759e614a335430813f489aaa27a0cf2dc79855cb702d3cceb1c6668e597d35c4dd2709faae27a9c9fe44d75) (pk 8 14 0x139177294294cd175604102bb99e9b85d4cd1ae50cef0cd0952ce0a64ca86272609fe03f9e6669310eb39c3ccd70eb3fcd32c612617eb489caea2ea2ed6d30235232ca18baa7a5b4ff0890955a49ea6217e26eba94309732c204f33353f0c105192a1421fe5f97338c6b8e74e425426ce31d63b2254d73f5272362ae39c3bc67a6e2da366ba9814fc2fc375670bf132b694927a9884a93d0a92fcd70b3b660125b5750e317ea4a4e44c0269f85f9b2143224549de12e2a4f333450c7e84c5b31d651849db31393acbf2262ae086b3a7a05b86a46c890712a43cc71a726694a17526e758cd22627e13f2dce349c334bf01445496e668cb3bc93066a6e1a60fa6c89b8778d92dccd0d335d390e705332e518e312a33425425425cd928c5b4ba93275a8616634ccb04ba862862864dca35a426cb99375d415c4dd754e4c13fd95)) (pk 7 13 0xd71433349391b5544f4aaace24e0eaab93f0a539d6d0e71ae0ca66832a4e44c3049387799a9f8718eb1ae3046e926ba82ae9b99e2365f84b8cd3bcdb07f12a2dc658bf82999a12a335433ac26e50897304ff0759432ceb496109b27e2fc958ff6d41feb4b2a27a4dc27e9e8caa6e59ceb1ae3fc939135d449c146939772c69c8ba9952eea183c5271fe658ba9e646d5501b69b85b9aebb8ff2c649c89aaa1fa1d67f89ca4e44d7526587)))))))) (br 163 (br 121 (br 129 (br 170 (pk 8 13 0x33c579b615e3dc264db16915f1b55dc3a5695ec37415e20982266528609375a4db1cf1863266bad6a7859852a7a28c1a429c20cd71364dc9936c64c4c8691822dc2dcaf14316e639d275b2a10633c6b89f9361b61d66384e87b2a61a4548758a51525a9ae1821526b99e3bd4f0af1561ae31c5b8cf15e0427796a1963bc4d986bb99a1ae3344d866a8619f2a66b96b0651363bccd146cb8668c30dd9d237eba9ae30677833d755ad730c7074ae654cc19d6332b5a9e0ca33e0e2cc850b0ea797336d6d) (br 168 (pk 7 12 0x508b996b53c4dc19e2bd7309b58c4dc105796a4d72071851856b5a90c708333cb494aa785089994f29435c31d4f06133cc54c4db06b5a9050af60c6638319464ccb494aa79ee2de58c29e34b527481de60c60ceb0eb22d4f04d94a6185594f17b57cbba66c2854889694cd) (br 182 (pk 8 16 0x748a19ba29e66830ce90c33746784d8058833bccd04796a1fc1d57d16e13a0ea5a96216a668af9ee4ccd76ac53c2c67394e2124d8b314f084b2eb185aae6112a99ae1ae33e31d97058d090834ccd74fce914f28c33c0e4d7334eb0af97335c3acc70a90591534cc619de668619ee1634fc3bccd1d605335c4fceb4cc538c33a4cb057ca99ae0ca668e9146cb865d6361454c6bae640219e42433ceb19a30a54cb99aeba8afac6a7ad60b21536ecb986bac6a78724654c2ac62c6c18b1ad632a5897553d390a78d2bc85381847512e6b8af3a420c50ca71360ea6b8b9b2a0cf5d4214b13150936c1d6af8ba9ce2e6374a30dd3dd2b) (br 158 (pk 7 11 0x2e616acb8d28d4895a6e63d754241d6baaa62f619ab996b17b5bc35c65c29c6bad6758b58bda86678ef0eb39d7553c36ebaa621022846c4508b599aa78dd98f33e1ae3bc738c308f27eb5a622e636abd8ef1ce4dcc7a9eba8b581154f0cd30d3161569) (br 180 (pk 8 15 0x5486da62173125090549636442a5312121de16650c9b26e26e0421ae9fae6b1877a9e19e28440a125ab6a14331c33d2b0ef18f35c33c77ac6b983a4a11de1066b836c6333c73a9e08a35c6e8a79ce1ce8486e8ef28c0c2408638d74242840e48492a609b698850d97084b2e9b898861ac6b98478cf1ee3a44d8849ae3bd4f33575056b7621257c77b2e1b63ac644cd06598e33d9750c166df8424d74fc0a56f17b15614a659deb98678a31d219e84a561ae1664dd9725619eb98598ef28c32c6b93736d310dd0db1d2638cf1ae3bc1ae6da620de08a418ab7647386d8d899ada85cceb1532e66d863a569b901831ca136c092d1bb21de14e6db6ab1a9eca86d87b8509b63a54f0a71733a56303bcb50ef4dd6306b9521ee4d8ef53ccd0418a10893bccd0cd0cf304db4c585) (pk 7 12 0x18cb98d7af2678848dd35c2a4638a339c53cb98d726e28653c84825962738739deb183bcd705f5851ab5d5310b999e848bc985654b10d709b1fab9863a6e6d858d4f075b2a0eb53d095d5531971755cc54d430f734a1ceca83dd855f433c07cd732a19e39c39cd74257553d6b1972d64dc5ac84a8614230418c5899e326d499553c9f853c778a7af62d62e6bda12ba8a7b4a0f75cd955e46a57d57d39)))))) (br 149 (br 182 (pk 7 12 0x38c264a78c30dd2bcf109742429e7198e21230e4c83f91225c424529e27589f833cc30854c47f9c62ae738dd0e719e10a314f10ba9ce3f4973acb10e307f3745bccf14f0b35a4719fe42425ceb3dc2ae8483c5311fe7182a4f13743c4679d65183ad8710955c2ea759095a463c2be7e9d661c072349095a43f4614a555c970578509d6ba985187294f10e494a18e7f831cbbaea655095bcdb) (pk 8 13 0x973043084b8a19791794ccdb4245ecca9870db5e414e6da127889f9330e731c1fa719625481fc5e4a913a639335ac12e188fd0853042fc67a122f20c52fd093c439c1c65797e28ca955c31c2144fcc705dd7555c55cc736d090c74c44245d55317517334acaabe75a7a15218f53d8506394f614a50a91fa14a5bcc709b96a31cff0e71853a4348a51b50db1d2c297364ceb65425c53cc290a10a6285184e9b67e83049d09517e28c8531c1ce638a32a5310a78ff14f3dc2dc0dc9709b64ccf18eba83a49d0cf4dcc996f654274c5425690af1ba19e36c6e99330e52861ad657c295690c99b6374c296919714a1d267852ad2639fe1ce1936a478ae635230a6d8e957cb49d62ae3f42a4c70c53ac152718dd1d65181a4b494a314db4c551)) (br 155 (br 117 (br 170 (pk 6 8 0x993c41dcb4853cb70b126d6b16b2ee5a5431491755ac0e56954ccd0c7066bfe5dd8713d0bf2eea9b26142664c2953153724285935a595) (br 168 (pk 7 11 0xc62942949d09c94a5a89c98e1ce2a667867ae65a4a30529e21855e45dcc28a52e692a726d863d932be5a4f71a90a9b26929d20371d417ecba4a2c64cc1a57938a1b614222563494a53342fc1e2d69b652435a644a55ccd4858d4f2f20e299925335a5) (br 180 (pk 7 12 0x1b6e6b0a27214e30c99b0a1732d64cdcd5d4314a30b5a726da6229e32e19726d4f0a794213658c98b6e6656b5d42661b8598b70db2a64dad6c299a0db19a2c6a7866a66c294a2d658c35adaaa62624e41426d8e919adb8e499f2723355365c64c5d5535cc54c638f71b61422665b99ac2866826d6b266c287faa605326db7645950e9060aea1166299564d09) (pk 8 16 0x5e42628487ea9e01264d955d4262caa86326998af9790a7a7264c0d40ee988cd53cc58a7b2adbaea61d6b0c8b4a37a10262d250bf29ed2b5a0bf6b46b4db19ac28c88d4b4a13136d25191262335855f40fad69971ce14219e2fc588a34e433cc10348ca50c629e29884e4cf0e704da722fccf6dd091776542d63f85f93666aeab18d48cf98b352a79730b1bc2b58318b7286614e188499539c62cc2ad6baaa614a4c428478b2a3346ec255a561c32adbb2632a61d531951a91736559357c09b6f43c5f9654654c98c59b66a43c46099ad2ac6316356bb86ddc732662d310cd0cd09b6dcc11e2ca87e8bc99533c36e9899353c334ff58c5cc6b54f39a29ed4822cc11e2182dbb2aa9aeaa48615950c742461432aafb6e19a0bf335b764d6b19533e13639c4e4db8cd5ad7554d3d)))) (pk 8 14 0x2d21fa3c56b33c2fcdd0f136c36c36ccf0ba9493ec284db3bccd0b49ae0a535c7d85ab1666826d6936c7892e0fe06936c6183bcdb0db1deb199a51ade0ab2fc5b83d83049b2de2dd8b1f6778588e929e09e5f95f2aa21209e7dad21366145dcb4a9e5fc5dc5597e326b5aa60cd26cef35c294988a79e20aa1626b8b794f1494c4b70a30b7946509de669b699862c30d632241127d8f62de53c5a5430524ef335630c312a14f284cd5accf16b1694243c433ca31622d25fac6738848b796362c0b658ccf212112b484a9093056b3a4156b496f0cd1fa1ded58cab160448d2668a49627dac61096ac58d8b5cc6942fd391391855a56f27ab59ae0d22e6c386096958c3d8609694cc304304f14c42645887e982272989ae07150c5b99a6d98e2e654c57d550db16a4cd6b0dd13336d691691ba0a35cc999b62663758b1990a55a46e84a8cd1aeb78668baad23f5935ad4f0b999e2cc5d5530e71ae31569424f7)) (br 153 (br 113 (pk 8 11 0x7faaa03133407e668f732254ada29e29eaa94964c28c1c4ab15e0af3342bcdb35c5b828ccd08d36cef0851e22a4c73042ac5f8c715e3bc2fcb59ae1f6292558559ee7f8b586b86697e31cfb05fb2a2f2d28ddaeaa4ac69f81de1b8a99ae08b5ec2fcdb31c3342acdb3dd4f0c70bf18e17e6b9f61ae3a4db1eeb68638349f61d26d85481cc8f33431ca553c2be63a86b1ad235a2c430c608579aeba8a49b60fb5d40d2548af0fb35cbf1b6638638af1f62fc146419822ac30a5d4890572a4d73346446d8cd3c531) (br 107 (pk 8 16 0x11426d3f1855d45b55513f54ca896916d0758a6aa8d1aae62c495515e41fc31ceb175424c5ac611217b5d4e4a6229412e3585731c25d090752ae17e4489296d0194c49702092e848c12c45b4849d20bcb92528bc94925cf72a41a41bc5faa610616e1d64d9562fd3f12e08b27e4d826c570dd8ae4e8af14a1a48303488a4b9821961160fe20c69294294c118508f29462d5524a524972a42dc6ec4e90611e274bf0b196a3bc2fd8b09d2ee13f26d633ec5706f1061de7d8971a4890fb1a306554c1945ab0ab682bc9713f30475884a624d8428eb53c5b48907d9120fb304a9554555492c4cd15f0cd17e9894f0cbb76ba8ba98517565c5f85f8ab1bb3ac294f70c14254f5a45acc58a9a9e0d8a9e3bd692d6caaaa185544a7af21de5e4a78a7aeaa4b261ef1fa36d852ee30a5dd5309b17e2a665a7e1d20b60b636cfb53d691b516d5d5495bc334a785aceb65453c06a4b8aa91266aa20bf58ca7a92425a5) (br 101 (pk 6 10 0x2de0cabb98b31c7b8b18971772c69f97e03d1ec1ccc10c158cef0bf05299a779861420f6548c114a07f3bcdb4c41bc0cacb8a1ac64c456abe1162dd3f13f3dc2642c44c98e0f62dc3c466b2e58d3f18713f58d532fceb) (br 109 (pk 7 13 0x57c5dcf71561fe4c4ad025c77136668f165c1ee3086399a1ee4686541f1ee7883b8b614e50c335550cd1693dc848c71e2528518f14c426cc12ad4f16f02f96e554c29510a53154f1090852de6084a99a7f9f62d25b4424b69311092949d16d2d24240e61da621931dca52bc2956f0aa9d6424989e2262012ca96931c2124b8849e231cfb2fc2da7e83995f4c41fa7d8a316e2bcc10a307f07728ca1334ef) (pk 8 12 0xab0c720c65c970ab26c2241eca10a157c225510c59020e62d4892dc54c2c6a9b164d97e16e20b1ec1ed312c657cc3af62da58c5b4ba9634c58b04a89893f224348ae1520f623c8931c224b73ec28c2548316e13657982778bd89f9561532dceb0212d65242a675aaac58224f731630415626cbf05f9365b9d6a784b84d9ee2dd430b709b2c6bd841b167786683a9693ac2aa75b1619aa887f9092a462c5583f8b19512fceb53c58ca88b6ad25bc5683183b98f2ac62c7b65c5ed4f50c2fcef31ce9))))) (br 159 (pk 8 15 0x31d5f2d21521ae8482d4d7335631631de1ae4d88488b5a49e9496ac2c42d5531572d254cf70b9962639960e935c326aa9ee2aa5242a5731533bccd212bd8b49490a906f35e7b9c61932d4548c10f728c66ae60892e66b98eb58668748b10713342c466b2e659d60971c61d410d2503492e2245597e6b8ff09e9ae7782c4d731412e38d750449521561ecc71752aa5a4a98baada4b8a4931254d73f4136c88ab97e28cb493d4245242fd093c40d23b85a85a91624ccf03d9465f82756331c162248a49121f4658104b129229425ca48a51a48f08f2ac2d4639060ca4985cc6922cd71691575eca99631635241ec12c3a909292588b19124b82285722c5a41aeecaae2f64b8589166782d4732fc519362ea13ab495508f17ea980385a91eb18418a4ac66387f96328cef334fb) (pk 8 16 0xfe5a4cd36c156668558b558caf0fb0af09714a65cdb425570669f60d62d255842996748988cf0a73ec4c4830a71552545692e0cb4c4ab0579563ec4b9826d98e1735ac5282956d4944f49716b0a55549e95169454caf9572c63745d4b4a7a15f26c538a510a106638af17b14a4b8214812ac2ac654a5304db0469822da5a8ba97d65cb14e430c1a46189d14a2c48316a04930c97175125294aa8c3061254164308e920cab03f8ee112928b50b5155494972cc20ccb334eb0c708b1367583784588f334b799e13a08e2be9c8fe598a90e92d20eb4e4db1c615e214cf15246838cb31d65a8548b78a92d43ad4f374166758bd99e3743acdb25cf7)))))) (br 115 (br 129 (br 116 (pk 7 11 0x2f229e2562f657d4f545a90b5a9e39264c2cdb15dc9e8b38b38dd95e4dd4f1bf1de9381558514f5acd75a5950d718e18627a6b92e2cc9f9721721de6b8638a785a9de4d9861b12d4548b908916661ad61436fc1d4c336d6d15f16753c2dc6a5430cc9772d2baa9eb685d5694f509) (br 126 (pk 7 11 0xfb2d64ac5298306908160c60cb9031d6359d955a460c112b3972aa8ca9a912b0c70c73ec3c57958c32eb19795ad315d416709b5b4a512e2d2544b396b4c426c4e9326384c8b594a2bc5ad3124e5b47599e51826cb505caf2628b5833cc52a57500f9121c626cb50eb2143eca784ba5623c4d98ab696235230657d7916b4c4ca8de834a6214f6b4a517b2c6072c195f6155102d9632657516b137655690b48d2aa8408b15b4db) (br 161 (pk 8 17 0xc753c53ceb26214a5185c9311672d6759b60c76945ad273dc1ee62a7257c9e853db55a45a4265272c627a27275b522de6acb48d59463acc3859ad63ed315d40c29886d8a3152b4b2a1f926419e5ca4e132bb8bb802ad2caaaa16e37e59c6c57528c77ada1552642bc33ceb136518f70ca9d61d6b696204c98e98898b2a9e96a31e53cbb93108558c59cb184a8b116e264eb1315dcc70cb93627228d4f37429e5c8dd18eb4858dbb023c5b5d54f5b509) (pk 8 15 0x3bca786fd5158c1844f46da9eb487586dac6bc8bd8bea9e29eb49635ac53c6ecb1ad63bd6d1632d626e136a78e316b3dc5194a4f5a515f0db58c2956d03094ab4b2a1b631c264eb0dd28c155870f7146bc8b39870891d628c1364c98e5a54f1370cf53d792e41b6b18c1ad69889896965457ca98bd8b59462f658cb598ea78fa8dd59d090195095ac2c5635b57513729e31c53c9d14f3dc53c03a4297237a5d426ca94c431d6d2c4c51672d616b4c42cd095d44c5950ef1c62cc4d84d899374a30a913618635c4d816946b69092c4b5)))) (br 149 (pk 8 12 0x50c32cfd05b18730c38ccb12750cc7143183286af9d60db3c4a1aae0ff4fca986caae4c457c29d5719675a7a2f619ec98ff0971e21fac98c9a86758c382e4e949c60ceb57c57c3a52755c31c31d4f18332e1b2c98dd49d6b18315f0eb18e6daae50cb58c9ace98aa210a3fc9384287eb26a78c50c329ec28748a798a0f71d29394f615bd03dd27614a506116a32c12a36d4331c764718db0db63cfd4c412e2980fb2649cdf824e0f9fa03e6585a9d24e95706116e32c30ce92cc9bb2ab487e8c199612e1537246c8a19e27593f15324a31ea1b16ba9870c7b7e24ea1ad21fa0f16cca19d61435d52755d6d) (br 125 (pk 8 14 0x30a0cb30d772de17e5d49ead255c6e4695510a5262375a30492fa0ee658bba4a17ea898627a0bf494d92cd6b1690bf96b3652509527aabb0616960c588bbaea15a35d571312ea65ac614655459c71ad634a5b433d7516d2c46cc4a863ade28d6758c0c52c47bada5d4aaaa62a658c1d69895a28d5707587e8b92ac6bac61623dc75aa665828d551311b2425534953f10916734a2c46dac614a2ea36cb1a62518849ee3ac654bb9512625bd254dc292544951511ba5a57b0dd2623524aaae2a25a5630b101fadeb1a6e27a5b4b4a121fe36c5a53d3641bd364b69ba4242a484a62518f70730ff55459d5127a2aa18eb393d1960e64f98f6dceb0ab169254544b48d2946c18989622aa14ab4a7a2d22ea6ea1214f6540e4abb064f4eb05192a5b45553d36430c2d4548d19466e8cb0dd27cf749d43) (br 113 (pk 7 11 0x1463765581c91629214a3754f5ec2accb092aeac59571692da29e62d750bf17b5d5390c5aeaab8cb04da9e29ec58cb3a5630dd14f31c0d2a78b4afe19ed48b4b0ebd8638364953758b0f132c27a6c956a1854ccb0b32d23754314304da866e85185b56b3a53f364ff) (br 161 (pk 8 17 0x16f0418b636e4d96707712e374b4af66382949b12e7b8254519b21ba5a4c758c2f64e8bd98e55c3156910958c0a31fc25c953dc214c729458c7b8c737431d3136c77c5a816db364c4b8b385d45b4948506110a568bd95700facec99462be2ee64d672ae0c2be83095752464d550a3545a516d13217564ca32741b6568214ad59c1dcbd83face51ac675816c971092bc3144a8aa9514949e84b8852b4eb0c992a5bc6e9462d4b30b31251a513a58c2e53d1fceb03d09d4945a98e16a559962c60e61ba518b10ad352b39d61252146c9b61b62d25aceb169424f74dc28c5885a9d22da5a5090cf3c42aa4249b0a8b4ac19b20cf26c599ee07553d3d04aad610a2d6638d299eba84e88516a5883b89b29e29e6e8cf3dc53c6785698e30d3d3ac6cc4f8cf1b93c4638cb96216a3c4e90679362d6569ee16e55c3ac63ad29e99693831c9b18f3ac59858d7532c214849623a50f) (pk 7 12 0x2ccdd051a722ccf70c50a790918a7e9eea986cac69b87e861892966bf8a8855b261ba31cc353c5f42dc929666b85d4589ae1750e4c5a9ea9a4e13658c214b147c31627acb827c272cc2cccbb2636661a4e27e10a58a3e0b147d630b90b95d4654b69d22da4c4b11550991f42ccc33c413ec59d603d0bf65d273fc49cf754ccb073029aa658d391b218654cf70a30a364c6195343cdb)))))) (br 116 (br 170 (pk 8 13 0x13715e13a05fa4a7590a6584b9ae3f24dcdb1b224e2864cc8531c0e64d89baee2866e8b9137286286399ee0e34ccd91333045a46c8c71692e67584daa61936ed4325c64c64d7319350c0455308216633cc39690b5304e349d9517f18765c30d3705aa4e2ee6194f5cc49ce30e30c132c2fcbf814b2627e659dea983494f0a70eb30c6dc5795632d770cb68c0e21464a8ab30cc750c54cb493f0dc8b631d6b05a8de29c4b8bf05a82e619430c317e50ca798e758af94913f31c1bc6398655a666685d5431ee31c2ac63a6615636c5fceb2a60bea192e2a62d62ad330eb26655d4333461c30c929a350c29c6186954c61d6b49d6d) (br 146 (pk 7 12 0x6350c43d6304b99a5dd331631532c6cb8215b724eb59d61ae2c6758a99961563ace34fcb78c2977034a566784d86daee2d42e49d12e49c2e56b3ac878758678939d65c98e0598d6b586183b966558679c632c4cc6399702158cb38bb8c75aceb33551) (br 74 (pk 5 12 0x60d430a10a11c69381fcc314629c6383599e25c5981c5b112e6099aca8718eb0eb6a44cc7188933551) (br 66 (pk 7 15 0x1c627c38ccd1830cb156669095a4212b5a7a0cd3aca18b18eb2d67183ace30ab3353316b30e5bdc55b403ac9841ace43c21eb69a9374172b398e13e199734a716a0ab182b5a9e6681563054333454d6732643c5cd8732c16b50ceb1092bc608c721e6d8b49a910959d2b06d8be1496b4bd9533353307124e1d653c3dd6b5b4d49c6ba8a793309592e234b91270cd16349c87ad653c2d6718b58ab335335b4376baa7a0b917b3353354585) (pk 8 17 0x1490c1256146b38e33646fc958678c1284b398e2f225c938939827590f15713f31c30ceb6a43042844f9d638c1bc5f8e353c0867597728631cc30ab12e4fc2fca19d69999a09750c27a93a5619a99854c973ad090a112738c284c9a5603a38c38d6b16b68c28471b2e6454305598e2d6718eb055882c2a9e286b3875a6e1d64cc9596716338c6bc4dd9736a26e4ac1f4b794215271b2259d950531aec2b7a05b2cc75825ca92accd0eb1cd36a4e8329428482ad7d2126a419471822a8654cd484ba12ba8308389d6ca854ccd6153d0eb05713e639c50eb1ba5dc0e4c70eb2eee2b520a12cc4b8890c70cb5ddc50ab614cd54413f32d531273ac284718db8cd2ac75a661d6a18658e30710e34fc75875912668af8b995f32c3f98749d6b5b4b5))))) (br 146 (br 113 (pk 6 10 0x3483496633c1a53f038a722cc679621f64cc2aca30a316330aa889f8cb5b4a50a333ca90851854cc49c9faaa5b48904496a1124e4518b52cc5553f3dc2a658d39069544b68b68ad224eb) (br 107 (pk 4 6 0x3346d86d98e1552da5293f0992ccf7) (pk 8 14 0x2cea99631631724c426d0916aba9790b5b6e16350d3924e0c34e4a35b44fcc99431462e63f25c8ddada428b555447c95953034b9e47ca316aa88b19872ea6649385285297eaa931127262a887b8bf09f1ee24e5f8c21062fcb195305faaa4690a5c858c8321e2ce20c870d62ce7b8bf4e4cb05ca8616654ca182cc312e5550b307f2e56d0319432e46e53928c2fc0f45b4a117e9c99617224edc85c996a899a0c726c0feb3863abea185f54358c5d5530758c2266cc84ccf709719a75b9203f9d6a19634e56d0599722ac5083492e1365dc14a4c93a7590f18e1f60ee9c87597266aa23920bf2ee7590f17731cb932a332b6818cb93355504d96d0972745b5093ac4e4c74c4db09b043ada5546384384c91a30cb515113754ca1865d3958ca33ac2cc4fc638619467d85e4a33accd0baaaa59cb19511632ce2fd390bf31c27e508bf152669963262da4284296d4e4214518af4241a475834a662bccd36cef))) (br 101 (pk 8 14 0x17c4ac7d16d2c428c870438ae5a8b6aaa2142a65a95710e28ce31de0fb3043054307d8429f8559b60a33043040e2519569f9c66685482d4b5ae632a07a51936a18498549469584197e1ba304989b60ae50cef31c36c49cdd17e2ea36d2b01e92b16b5ccdd50c1524285aa7e156529c67b85f809cbf1ee938cab261533ec538b53342be66857d6b50d630d286199a2c55501c99a528c50571270fe314989624283344906519aaa8a510a60a922925d4aa8329620f750d930c1058ada544b50bf1755b555155295270af83259c6a4032baa622954913f1675acc38c3a4eb68b3aaa429320a549c1932c4b385891a2a65fad61462fcfb2143ec1fc85334b90b59420cd284bc8bcabe608cd88d19b20c15d5f2141166694a15328628c286b69312c4c12d45fa727590f) (br 156 (br 109 (pk 7 11 0x1431630e35ad6d0c133421e4786ead68488486098e9886a54317216323c7056b42426e75a6209b4dcd4828c6118e5c8dc9cd425a5045097304988bb8cd0614c5490eb5e5952542e46687b91e43cc388782299a21eb6ad61d65ec87963424524d48b90eb2c684b4a4284284290f5ad850848c231c6688509b304718388cd58c26d530f7182352a894905513a334718719822ad9550ca5) (pk 8 15 0x9b17525431cb50b5294dd0cf3bc1164c8a307d14f284c10f712a2fc184ad10928c254c129413753c4dcb389397e43d6b5d413659c87ad6c290a17e2546ec418b128c1324aa860a33bc5d543304b51431cd29e136bc8309792948489fb52d285f94f2ce21eb6863a120e2b1884aa60c62d6a7828d0965d435d45e45e5a91635b5853745e4155950a31862fd6d17728609f1a4b38b95ac1a45caea16b50d9525450c9e8bf028982d48b384d9462fd6d2d4d90bf08117e2cdb9038bf65891f06191f2842ac8514304523e5094a254c1334eb1952ea376156c5ada0ab334254d90572d53f0ef3ac2eaa489ea7e3dc75aa618b304524d90ab3dc19a418b196a1ee3645a956548478d90713ac7babeb582954f04ab7a3dd6b0ab1d63dc2ac6bcaf8ab3ac7bad6ba812a58956ca8558cd12a1952543acb1304b550ce3)) (br 161 (br 170 (pk 7 13 0x17b07798e47d6908f9d6ed88f8ef19e19e6c87d9c6938248d9374654654d9172d28d183286e9b2ca86d972c9855c36d770c1912c986c8db5a59508521e49d6d11f1bb0b35cd6b1976549985590f53c32e539f61f66d8348b138c142b49de669820c15ec2c5273261d63ecef10f32624eb69b2049b26ca893ada6e8608b90c1654b699336c99) (br 98 (pk 6 10 0x294a88a7b261d677815a4b8b690a758b788507f25cf709d04baa25a48531cdb0a90429d61a51a431d315244c5510a92deb693223cdd0308c62da4b823d6d374d9) (br 82 (pk 6 11 0x5b40d4548b91092b433425cb785099a6d8dc9c6608b1858ccd3056d27a0c1334374a9525950dd17209736c6e9321d6608334ef0cd0691f6609b6146684e30611526ea924f5a5) (pk 8 14 0x8496f19a12e07328cc136449c28c4b9b20a7304cd3ac3ec334db1561f636c5591e7782c4fb0cf3346e4eb0c1364e30eb1675dc2a4644c15a423cb5ada16b3ac1f45498e9885389714623c24e518db26418481152849ba2de33c2de49c4c9826e866875a1215625cbe8cf364212ba95a1ee3648f0449b24ca7a0cd36c3341f6669d6608088c11d61ee3ac59d7765431d7536428ce30e08c1654dd06e98298a921320cf1f41d63e8dd264d90dd23c1446d813d6716b6444b9b2524c119a2ce2ee47b52a892a049264cc8c119a6a428c6eaa234a1f6304cd09912e2ac334fb0eb304db0c715677866866816c69266608a92ace3071ad653c0c1264eb18e988349b90eb64cb390f424dd5d4850cf19a2a41866ea120c649c66897084aea5b4dd12b33cd91310c71d65441fd6d3740feb693d3649907d9de2da16f5b5753640fab48ca8095d538298aea02528d6d3740ae234a338c374b1304b5)))) (pk 8 13 0x1cc1cc9b1460a621e4db2623e938544938a98a362ca70ab3ec214b333426e4d8429372cc28cfb21e6d85d4fb0a72d44386f47d2124a83ec9536cd91ae21e4ac3267590f2142ea95ade2e647c284fb0c74ad270d72a4dd13f0db4cc64ca31bd5bc1512ad331466684e88b14a549c61660731467d99a09b5d4254a336435cdd0b199e0fb49cb30679467781dcb3334eb0c59735ac3349384296608f15c294a911a519f624e2c4b507d99a999c62aa2143aca10cd18e7d85444dae64b9b647c47c7d88f8fb3641829891f36c3ec284c11523dc0864fc95364e32b557)))))))) (br 127 (br 175 (br 153 (br 96 (pk 8 14 0xa98a9952718a193721232a5b4b79810d718e4b96a2fe2a243cc716d10e55ce321414e30825d7f31c18e42897326b68c086392ecaaaa7484b90f0759366985549b1d243cd701c90a10a439571a62a4e32c455c54c5dd4364cb79810b0a121c643d75214264b68c9b2a10ac0aaa6d853cdb132544b084b822b02aa92a0c71ae2c277830863b0a554a10848d25590f36ca514f0c33a436cef16928615eab9c614329ceb14f15329eb08b694f5a41ac53cdb0e92ad5116d2865cc2ac75a9e1d271aea428758e30509e63ac890970a12ace90971c63ac2ace9215550f30478d27182c9d61371a4145952125094a0973a4a8961254cd) (br 117 (pk 8 16 0xcaaa54427425cb52a2c08e48aab0242822c4294e2fc63812a5d49754c2853d1815452b09710a605370b910a5685554f1422aa15514d4f0675cc5555764ca89d212a12ac98aa96160422c4690a12e2b422c852ad4336c18126c9710a54412a4b8852fc0c23198110a5689e827a4490a5982149706922cbf2dcd315716d3025b85a9d2718b08b685596a2aa4a84d85a95512ac995125ce913d17d2c24a8c52b417ec385a8c509b2c2aa92e5b9b229e09521c4f42ee9ea6e27abf82ac8b53ca708331c7105992e13a63824d932fe538c3157254ef0c72c22ee18c29cc712e55a8610628429c611550ae30ce31512547f17703192a12a5a9de0465384e85a9122141a48b08b254bf1561de2fd730e90c2afeb09661b75dcb0a865b84b84b855a6e0e2a79061a630e254b71062acbf3cccd) (br 108 (pk 6 10 0x2d2479572860ab18cb518a254335550b5ada334a18ab0e95544a91212e3345849506931c4dcf71a62aa58c55d6d15a1ee5bcb738d3f) (br 116 (pk 8 12 0x30c18c5495626c2ad0921e0690dc6b4c31696044a95531c5ec6ac619566689e8a198e6d85a4d717f2c224ab48604b565450caaada6390f0c30718ae16a61ad25dccd2242a455825c9b0c9b2e5ccab3dc1ae458c0a56045b02428a92acc70b71435acbd8af022a6e26eb982296150cab33426c604ab0a1156669c69f85a8604850852ac136c98c090a5a80ad7f25cd70e31ae30ca18b096e0d22d2c39775ec2d2dc8852c2b5811406a4f4710e31fc851612546907f30cab334b3) (pk 8 15 0x2d2cb89eb7627a4c56b0cd0989124a8b08b09624f466956a18928cd13d4c54f04f2f65acbf05ecd30ab31cbf1252fa27e84853cab31cb10589a613a2acc74f425c25ca914f5ec15c9fad62c420c5fcb12accd0cd17b5dc24c1449b0512ad3f0429362fc07254956528d185544910a4d8cd9565ec97031aa25542e4544992945984aa7e929ee6b8638cd85fa4a2b44957b34c214224b7334ef08f0bba127989baae50c3343352518a061143494f32856915a28631c99143062943264568568b92ac264569427b84e88531c8781de799426694a0b91a42844b90f264b30f30f315a2122b5812de6988498e989b60a52745b82796a13a4285295211e3dc10a7b95a06b2145ec1a4ab2a4b734c1a434cbd82146b5ac8913f13f2aca918717e36c5a43f8a92acf3334e3))))) (br 161 (br 96 (br 170 (pk 6 12 0xa52da21e66838d9f0e333e4fcab86edff64d830b1302cb90f0619d666b2a3ce38c36d970d398e19a6059731ab1834c9719730675b2643d4f1832ea02f6dc698c70c5a72cbb3e0a565d6319f0cfb2eb199a43d6b) (br 82 (pk 5 7 0xb3812a9c9d6668758c72ae32e4b96f36c59c42460ceb2ae6d8a499a43da5) (pk 8 18 0x2b8479621d6668639372ce618538cd2da18698b460d22844c86d866ade1b6ab8399d631859cc707f32659ceb60436c8f42465c2c429ccd021264eb21ea78b383997d1b738c65d673ac38cb6ac602b60cd0a7e0fe1862c4eb3344c56f21eb5815dd1326284c08cd0eb424c696f07599a0eb34d096a46340b417450a12758d918ee083bc6d98e55c186d58c099360cda9d698853d395f41832ce758c719ab586ac18675b5e5dc38d3f6044dd316554910918163431c66b562d6b7957584950690db9d6719670693340fa4ab4a43c0b6ba866ad21562dc585a53ac34ab198e43d4f0d32d21a636d570a70b732655d830b76aceb21e272d2a12428ca81962b8cf3ac53c21450a12264dd0eb365750e09a9604375090eb1c1375311315f4b092a14e2727985d4eb374272759c65848496210a29e5ad6d1690b718ec0b6a0e3604638972de5b5953a4b5))) (br 85 (pk 8 14 0x2a47f0e729e30c59d250854242d23e871a9e30c36d250dd4247f34c37439c8485b9092541ce4690e1c63cc6e9626996a0e34fc2d24b834a7e7486989736ccd0971ba1d22b4448dd58c19aca8458b6a723356b2129f9b21313cc5d4cb8748cd5a4214659bab183b8ef034ad6162929d208a6e8849b235673a7e638b58a799559c3ce9caea1623ce6d8605553a5a10ca9552d66d8aa9b264d3d0b58e21b25b99a10e0b73653d0852c45d45a86390a7485399ad58538d490a59c10c638dd2ce14e6ca7229e59d810538e72cea790964c14e5b99acb8d4909039b3242410cd96945d4b59950b753c4fd6760429c10aba95a29e29cb70b7365390b71951612dca729e6680bcb702f59c53d971ce2bd9360c10a6685390e10a5b9c67590f) (br 74 (br 146 (pk 5 8 0x3bcb50db31c1e639c6d98e2d5310b518ebe8b58459812d4334528bfb021ce36d9731d55) (pk 8 15 0x33e124ba830ac63066ad3904c9b2356554eb64c58c584e911e6681d27599a5a875865ceb5d41ee9c8dd2c2d5832e9c9d61ce554479b22d436c7599a1ee334a564c2ea65d3958d4f0010c71c69c8748c21366c870539085554b9069075a72cf8b0ade0d231d6317518e3653f334334a55ac1322293901143527e6cb5273464dc10997646e85acb1a7216e38c6cb4a334c9aaa3f2356cc89f9774e4e089cb1aa4b2a17219e31c990992d42b4612fa0f34e5494c482cba8db9970ef60d551676346dcd598e36e3b2d59632de3565bd6136a5d56b061b3e3dc3a44e9d61d263853ceb17731ccd6542c459d6b0a131aaa99505b85bb2aaa91218e58c3ad952c27496ac086d86a4db39a758e09ba02f8a7326cb8618a76ac39d833ac34cd598e55c36d6f4c40db39d310e73ad3d0970d59ba1a6c9866a7e0814f45adab3ada558509)) (br 52 (pk 8 16 0x3addf06e9d6718cd21e3be33418c739973022c6b49d61c67b877ceb2c66390f53c1ac578b39a636c66a122620973ac6acc72c643d4f1ab2c66042656d0429d69890f5ac5a45a4eb16d3743acb39934c509194212604eb1093023cc2b4d31df30c599ee10a2648484e88531c6c9b607f2645b5092c4c501fda5584b496d1c607f694db0a92129e854909334a51df0668fec990f03f9d632e63563066bbec990f53c3bedb86687b8c74e59f0668feb190f5ac6dcb18c7605550db1a62ce3066d90903faea7b83dcdb1c666ad243d25) (pk 8 14 0x58cd590f04e9d643d4f13f1b22a46858119a43d6b0e702d15e758409ba4c5090f71df1d6b38549c6334878638f70a70dd264eb21ea784c477cd59d6d4875ace43c66a1242832ce31671ce3648717d0b3996738dd2c400ab5854996196c98c58cb604f708b169167374c313f38c6045d50932a6586596b2cce913f1665ac084588b332ccd2d43be6e8619ce0ba718654eb59c39c71a7a09927425c6110a6d82dceb0f32126d99a528758d9175424a7834cb4975424a78baad67b85c8665752642c64c8852de848d936c53c186739522da849626284d9611934f45a8b98b69736348f99765416e65c719d61ff32e75b2643c3cc74ac6a78665b70e31eec683967ba7232e66b3e0cd7d56321eb58c69956055509b27e33e9896901dcf732c2c6ef9861693cc6198e43ce906196a34ce309fad62d6618749c62ce4c4cb25643ce70cf2d21c634c3359767cc996336d25))))) (br 149 (pk 8 19 0xcb37432c2d4e31d260a4e2726c8309311954e4eb21e1b21d208a186748559cebd8738d59d236d630e93ccc70d0873b56b19532ce65c1c5831c65fc0fe7184a8c760cb705f9c660d610cb92e06e59c7190a748d1852b361d2bd8c0b0e1b6cb8c0b06799d643d4f0b598e0aa6c90f05a9d23cc7342dd7916a9c9d61d26d41c675a9e5adaf2d218a3ac254b54c42f658c87a9ec2873a4aa886096116632c798b11091973066784a96e162658b3ac22c20b54e4b13cceb079a4a18e425850eb1562cc5a985584e91392c2196639ce1d216a588658b71d2759c6095584d94fc32c12e1529f96a2d64298e19613a619ce0ca9e6639b638c4fc3a4b512a16e719b212a1b2ba84a96a0a52fad298507f5d50907492e1c69c9276540e66585a9953a5873ad3d) (br 143 (pk 0 0 0x0) (br 147 (pk 8 12 0x1a459cc124a1ba61c59c2d4e9304cb0a715160c272418749861d23769c9a32fc18261996b387b853a7a31ea88b495160d7f0990d31b25695703f90627a599d235660a6e1822ac16a5b8aaaaebc85f8669661512ccc15ac2cc6098613230c33cc132d7309c8ce4c42d4cb09555c52462d392ae2ce65b2a61d533ac2ac304c313919b23c6ac3f99655c2aa9c957654584aa821cc999619675acec3aa61695ec5ecb4afe16a2b58b1552ea6586c865a7e7495758c1969f8478cb09534d53494e3) (br 159 (br 169 (pk 7 11 0x71823c799a64d84387199a1ae7b99619638c5d53919a75845823c8b38c5ec4d9e60e32dc799d605934c3dcd7182658668f718b3ac3dc9e9310655d4cb29d9513d0eb0eb65d55155585870b489e9366b97b074ada34616a66ac24f4cb0e2b024e4eb4243a45ec1cc3f996668bd8cb38c326c58c1af61ce35ccb34d25) (br 121 (pk 7 13 0x70c27ae195610970c424d718234ccb0d30f76ad8d09b1ab5e433c65a12ab8778335992626598e109604669d61661d2638d59ae1ba1bb65cb78a4b566b91638c3a455c638e32c44699611623459859a6e75ac616219ad58d59692927b84d8e919a7786b8cb1562f235e35da33dce31091093a4ab8ab8d5909604f72eab9af63562ae3dce307bb1a1667584c57555c35cc75cc5e43dc66a925a42653d4dd6b) (pk 8 15 0x18216e335370cb08318532d8359c6a459c2dccd2d4c0832d613028482ccb707d196668304cb59d6b5cc2b4d5877b2e60c2f2338c2a127489c8cd55c0ad4e4b10533a408a3299a5cccb1375ad630c10851572c452458581254304254e913d4e410a7493959cab84a8e92dceb0ab14a2546b9ee3420aebc9ab2f60e24f4c383f8cf59c7b9d62c2b484f48b55ccd0cd03eaea334953645b455d730e762c5e4c6ace1567b8988089692845b58b1b54f5cb2d42c2bd82f96a2c262d694956b0cd0cd2c46b8e70eb32c3a2458cbb06ab8185692aa19abc9d22da55c35cabb16b585582accd35d2558ce3))) (br 117 (pk 8 17 0x1821ce356d1aea554554d593d6542d4ba9690bf334988c0866ad25d59516905f936c9a9e2d230aba84aa7a849e61955a46057518d2ea18b53d81554a89d22ce4f4cb89eb5627a3a50913d2ea3a4025ab53cb70c0b6ebf85d5691754255717f1555d4704a497f6ac69d7917f2f2a88654532eacb855459aea34629c598ab2fc65410a53a9e6d8508bf334f314f195524695510c0a9e32eca83cccd5e5553a4544d48a51554e4668498c119e5a8baa12abac618234a5d5a10b532a54c654b72fed59512f232a5445e5550aa982a99d21555d5575ec2d4428cd13d179544a508519a64d9710960416aa888497932acb8ca951604e913132a64c52aaeb98b38c9a7a27a3657532a2fa2aac98bcace4c81ccf71a5302be8b48679975d4aa85f8cf4f5930419422fccd3cc14e79859a7a59cb70cf167214524c594f0d958cb499a342c09d2316ab8ab82dc9b19add9673056b) (pk 7 11 0x17532a62c1de39d752aa31660d955ec7b822c9b1955ed5709b2f62f677a4a2c64944e4cd163304748a99b25ac19ab5aae3dcdb03f95636c2c4b48a8b3e346d58bc8448589825a8a9ad2c5853d6936c79c4f58d0cf5a56b34c22c34c5e4cd62c4259b1b61933346d85d56934c5d5315ad570c5aae346d58db0b507f64c64d575cc4f429e3f98163468c6559327ab4862d9355d6b3dcf3)))))))) (br 135 (pk 0 0 0x0) (br 153 (br 146 (pk 8 14 0x4b95230e30c2fe39815cf32fc5b8b49612ccfb0478970712dc9b9125d9de2d253c6b84b97e12e61861c9b8b722430a1992e2ee615512ec2dcc287797e599d230e1063f85d9de0d72943ed3f2a4e307d8d21424b8b936c30e5096d1875843bcba8b335c2cc2ccd70bb1862cd6d3a464cc39771772cc136b494a4c4db42465c3ccb692e12e5d85f8c9b0e2ec26c9753c2ea585873bc2ed372d638c2da748c3afe1fc5ad511e62da584a883f8dbb0e01ad9ad25b99a758c18b11b61d61d611e28c3cc7f5a5370759125b99a2ea19a63c3fad22da0d20fe47ad2cb8b70b0b0a5ed7f25c2d25089b8b7306449761624fc98898ad25d44ddb313138ca90ef16d3cd6f0b49e62ea9f9311092c45c8b335cd3) (br 116 (pk 8 18 0x9b90612e0a72d40a6428b517b61c554b092a4b9de03d12a7785a96e9b82555730e1129b9065d816c9b9821524b98609525c61861cef29c112298b496106b4dc972dceb18501696a2c24a9de1065b96630a30e2ae759de1553ac5988916a5b8a92fc6cc7594f2564dc5f895808aa25858712b13730cc107789b2ec618690cd2da9f817e32b66758c98ef0972dcc15d42dac98ca97610625c1c4b52c212e7799aaa875819976334334b09de5449536416a5b8449061525ec9717e16d2749b16d06f3044dc9730c424609511de17e5b89b2cc0cc4f53f0cd2cc1142dc5f1122ae599061de2124d92e5d9ae16e5fcb7866aae16e7b85a8b48870875bd976bc5d4554bab020eb16d950a93358709b0872decb84d9ae1b2c389f9ee3782993f20c2cc544eb2fce312b26e30e55cef2a218225cd91751422ea7788d424db) (br 121 (pk 8 14 0x31aa2262629752aa15525c2c4bb0616042c5311751eea78b793d3bc7f04b8c22aa654891494c45d5092542dcaa9612ea07f26c2545d4aa9364b9620974dca33042244b84492a2aa1f64a9820953ec58415c4b9422d2479490b709525c892ecef0a930e1de4a97e04b9a61125b97e7599a0ee0c25389b97610a5f861c6107f6143355512a4b85d89b8ef25c7d84297e5284b8eb0c534d310a496155cc384a8ad0a52aa4d9f653c2543345692e08225c9b4dc3ad2b304db04d96209b36cc10b52a45240ce5d57d2c45a410a4d92e4c4bf0bbb024c42d4b14f4d305488f34c294bf0a911e1ccfb0a90132c4274294a91ac9709504a8d61064f897224224710b5069112184a52a48b1b66682a48b17727e6985297e17f5ec971b67b9ae17e17e3b8d706694a14a5493f3dce3) (pk 8 13 0x334615750cd30abf8b793f1850cd55462d7534c36aa49550335d58738c4c4bb852b0a18a0cd36d950a502d7bc644c1ac6c28518c28c536d315a4294c285a852b0abea7a18a2c6316bbb2aa48c29a31f51aec58ec8c5ad22c6c2a6e2eea4aea0bf65c6b9751ee2d63ac7b8d938c2c46447199a0c238cdb0611c6ba982b6aae0eb17e6c8d31c635c608be86c96e628dc86d9933062dd4f1631b95ed7f060b060c13342cd9367cd19b91e76ad570cd0cd3646b8db5dc2fc698d73dd85023cb49a62d235c778759b25b99a7445a4cf9872fe1ee112714cd2dd8155561)))) (br 149 (br 123 (pk 7 13 0xbf14336c2cc759ce35229eb68a9374374e30dd29e5b4b096f2a2c282dcdd1b232c32c5994f26e39c6c8e31fc3ccb09750b732c6cb0e5a83a5510db65412e9e8cf0852d66e8d95d4950a1079b9a6e8e70e736c718cab0e1a44a94a0db1840e6c99ba5bc50cb095121411a6d8e72740fea7884ac24b8bb0cb1765483ad43364c5) (pk 8 18 0x16e2d228ccf1b618732c4a8e915209549c4e58728cdd0bb0a33742540aca18849461623a44e57532cdd061b3661ce349cc11630c3b060cb495670f31a1494bf10910949462d9530a748ca8739370854e52512550cdb5a43ec3a58716917f30eb1a4aa88a790909b494c2ac228630650c79a9e1e6ca8a19274956d0b3b6a2ceca9854f426e8489b9720cf18cbb84b97632c32ce709726e6541464b8dd1cea796e59d391391ba32d271c330235673a8629eb68738fb0db16e9b83face196c3a7a16729e9c9c6ba8398950992fc2fcc39460c23f830b020630b94956914f24ab696121449467d43073ad2ba92e1b658465976629d60613ac20c609c63665bc584b4b0e316609d22fc2864b8caa721c60e925d871825d854ac60c2374374e35bd750e932a09b4e57525412e5bd43314d9)) (br 147 (br 101 (pk 8 11 0x195750b9554334c317517e146698cd494262a1a120f738c24ad782d8b1234eb00f80fa12b99ba0e3334830215753ac1445243b8e3374214eb3dce71fc65c4e4e31695cc375670e95841d6335550c09d6335755245cca4a62c38c397307d19aaa807ccd2944e44c859c470cf28cef0518b27184393f13f5ccc39d25a8778e309f96a7491a3565bc59d971c62c2554bab0e1322de38c871671fc07c5990a27d73374214758164a31625a8438a31673750934cc1) (br 113 (pk 7 14 0x6c8749824c45d46096707f4c5390a18fe3165b4589672ea3a43a57330450c11c5d98219a3a4b69672de272bab5e20c5f94eca85bc64c75ace9c82d99506b15a3ad730a11ee16d9b1cea19860b75243365ed550ba976b3a7216ab0b0e31608f1fcbb03f976418bf09b09b5a44a9a60cd2245f8a19d21a62fd753ad25) (br 105 (pk 7 11 0x5553916f0499362cceb09b3643acef30466c6ac77982584182518194a30612b5433ac5d9860778e75d45889526c5d961424334b385b8eb0856acd9aea0cd1a44dcb7286aa8b5151139554ba92a2ce1625d4b39d660ad631612a5d851858aea2eab49ce1ad1a4b08b0b06366b38d097e326584a892a2722e5753ad25) (pk 8 15 0x16c678ef1ce1d228c0fe5a895095224b09732aa609ba16b2d4aa9b20cd554ba8baa7228628c104b304494e679822d25245ccb396d2d2a18cb9694e45b5570b51ba14e66aeaca82fcb9a6e64c346c9a725841dcc0860d8d5ccb08ad0ad39d4330c334615752ce30ae189bb361862ea4d8544dd2cd7319f2ea7386b5370c592a316b3a721df255752fd6b0cba6e2aaa48d48cd2a22dd732ce1973a4b3ad616ab0b0e14322c4dca30970ad59c4dd750871692ea9b97e4285f96a316554ba85cc9525c1a45ccd19465096117e66a4a7582b4a32ae1731944e4d92c21b2569573bc3649b16726e16e224b099a538209572ccbb)))) (br 161 (br 96 (pk 8 14 0x7581290928c64c4b96f3027481f5673023a5510b7ace1d674ada2f633e604b5a6e31a302c1aee1c6b38718a718d0d360d7716b2e6b383f83ead660466a6e75872ccd1e616e718d4871adac68a7b069f85193f1395ad6f0b6b6e3566696f55d751b72ce19e9b9570c093f5dc9b95760c4dcabb565bc1f45dc9bb06322d596f09b94265cb38ba9d655d4925432e699670eb1ba3a5372d5950cb1c62de6d8644b3a6e7594a1c7654334fb0a70b7634c1a9e1732dd7f0c09390b164ceb0c999e3021bb53d9316ec19a61731f6c199abb83ec9b14a334376c1b2a5ad370bba7226e1a63ed9f0fb4fccd03ed9f3ac3ec3eccd4fd8114f1693ec3ecdb0fb3359365d55) (br 217 (pk 7 13 0x21436cd916b0e33ed3f0cd1932de6d8e355c2d46c82d9ce29e0a51ad6b38c28c6686299e374326a796f26e4b8a5193654db02a43d1ce628678b32d4529967b8bb871866b2e4fcc9b5e13f6042dcbb97f31e32eb3b6e32aabae633e36cb3833def167655810f707f30db71b764c4945a8b7335370b3aea554928ab87b8db5a4b387b9ab5d53910916ac081463b89f3dc30c7f64ce700732e4dcdb866a7e7d8298bf9862d25b455d754247d99525ceb) (br 183 (pk 6 8 0x718cb09736c7d89f8cb1b6848b58e31f636cd908492532c4f4baad610a6d8b5892aa25249534c5ec848baad6654f7) (br 74 (br 171 (pk 4 6 0xcd346425b532a10a33575) (br 159 (pk 6 11 0x1736d42641e6c182d5a933c7d4e31ba9c83753912e6c89c8458eb1d2d08d91f666aea1731835ec224b524a6984e4b9173604eb0b91d67d85ccba9d65ec224fb33465438ccd3655506358155561) (pk 8 15 0x1835544f459d9500d1d209ec1aaac084b9671ce63c9b8ca94f3526849e94e16e718aa98160d7506eb2e3863ecbb9975acb08c693d1af60d750cbad62a27dace0fe302cba6e167292ca8c0aaa494634d08d4b06ba9a6cf8758baad609cb42ba866ae65854f6ac356758758e753c23c7d8fa8cf30613ecb9d6bb8495510dd1d6baace12e4246055558593075b6e1a67397f075ad69b863ccf09b166c18634cf2a22aac19a6bbaf62e632eb58bd9513025cd7f0b5b6e5ec55561073a7a37467aeaa781dcd31b739c9b86d93937467ace2d63ac16a75b021a62aa6d973634a882d86687f14e758ef9b6e18538758599a6b5b3e16e25ca88a899a6057b5dc36eba82b4e714e0e723cdb5dc31423cdb33613a73ace16722d3764cf7))) (br 63 (pk 8 15 0x1966e8db59c334658db5dc4f44586e8b324a65867892b2e6db261375a42146556763438d750bbaaa1c6baa7a1f572c0b4cd1952d62ea494d359c65d3767c77c5cd750b753dab1df0b724a698bb892b2e4b8588cbace7383352532a9bb26758738d30d336c2cccb1d60db77dc31973761a6b5b3e1b632d930d1a122eab59952e632671ace1ba25cb98cb871ae6d583acd364d4f18b18a5d4655672e632eb5a6e7b8698cb16b38c5b5952aa2c49e877d694e434c758d91c61a96346a5a14e57508b0892ea3dcb50e74258113d00d9967b8719b2c9838d6b0ef1c6658699250e35d4eb3353f0cd1a11b62ea544cd5dc654588cd4dc36ce719526e09775cb9a9e7baf60f305919a65b4619a4f43757542557) (pk 7 14 0x67c6508f29ec184286ea9ed58a79c629e0855dd8301310e4dc11c9733c59ce33ac62c33ceb0cd5ac7189e9f69f8c190955c5ec75859a127b8ba8b103995a6989d09d0db214f70619d60db604f728c28ca90611526c98a1462a4a50eb32626e7b83ad8131a35ebd834d831c63dd930e36dd4f0d319a364fb0db9d633e65cbd99ab5aaa2ce67c53cb3ad214f60d7b18332e33484a7e0bda72aa8144cd5a410a9c8e35d46b5513ad25)))))) (br 155 (br 146 (pk 8 14 0x349a633e18a7597e0611767980a9d6668759d236661c668b59a66d8628db82b9a65f83f85d98b3bc62ceb3343ace904799a30e5d84b9a66db2e18b334748e71b61857249c99334d8334217b34c2fcb39d61a66d82fceb2ce3a43a5095a57d0749761835a4cd0a91693cc3cda109560c4e45d9ce69860ccd36c3ce335852d213942472da9684eb5d45dc645692ce5d4214db19506db2e5c9a631617662cef0349915a4d30d336c3a45b8b49a6c199aaa861cbb02c9767d85d9b62d20fa5d8b38e964c2d46da721e65cc224b98bb8a765d8b1b6669d607f5a45a5b917326c3ac19ae6ad25ccf334d51) (br 116 (pk 6 13 0x16e3025556905499a3dd6b0a919a2144a866aaa16e254b52ec33425cd92122120a714ccd2d4212c09ba0a117eba830aaa1b24c84aa12095334b50bf30cef1951815548d099544eb0aa8852ae77951155364db) (br 171 (pk 7 11 0x2a29c8d484c58754459c5f8f70169e666ad2da82dcfb167424c51ab2d233e18367d69193425cd1092c6d184e5635ad850d71821a62fc35cf716b334f31911ee59c15ccd3ac294fb1b61822c69c8a5525950cda7a6ac6ad63061d3f60cd5b3e0cd4f45a58309eb22d5b2a13d2ec4f5b76a575) (br 121 (pk 8 15 0xb497527a1752d40c25088f5a4449490bb3eccd0cd09e99a9f9ae374544db05a912396302655ab3163ed750c10b570c3469e9976356b0168fe142608d7175316654a317eb486d8bf06908f3345f8d75a42c413a3299a3f83f84a91e2fcb50bfad651ac609b2d416cb49f62d26342d53d5ad3f07dad265c6d80bcb56ad9f34c34c0d66b84e4cf30264c6053f2d2698b499ab58bb04a94614a3156936cf704b92a4f461cbf08505fad2c885faea2129e9362d267c30253aea1815d4b737453c6ad6b18161cdb1732d258cba86449e8caaea2eac09362fd6b155182618328ba93613d5d4954245a9a61862fc2d4b73343020b2429095a4a498a0cd6d4604c5544eb) (pk 8 14 0x1670cd2aa193654c08cd5d4b39d6326604b39ba197176698c09366d89893f0bb2122d4b309b0bf2b43565d8b1a1230c8f17528cb38ca8d59a153d7b3bc116c5862d7553c6accbad630a634c1a126e8ca95516b28c254d90a35a4f716709934216a62cd5ad2545850c11321934f4b496353c6447b96727a2cec6ad6aa82eda91ab62c182e598168c18269a1216a372848c59632f612ac9a9e734a30cf1ba19363464da12011ced5a9e5b822834da3322615ab31a1af72da15ad7519731a64c6346353d322b582d9ab58c28cc59ab31ab484c9690c9b5660aeaca9d61ee58c2ec5eceb1ee11eb1a9e14f34c7bb2a1ba3dd871551ab26c116d59a63dd6b36d39))))) (br 125 (pk 7 13 0x34cb51913ac3acc50e71a6928758c524ab0869aaa1693ac6c838c43ada5558d2deba8478f30493042eccb04916a698e31d616a32ca91b207191e9287799608b35c01c9705712e5a9e62daabb2e30a12ea7879ada5d46cade668655750cd1a63accb0849de155254d33cd3d) (br 101 (pk 7 14 0x1429e8b11723be9285d4a31621729e9d61ce4f5090e31754f434d612aa10a605733dc1de5082dd3934c38c8333438c738298469d616e698e749418a0fe41ada1d2b085283fa4a73a12e482ccb68a913a29cb50a92c42a53d0a907f20ccd0928b52c42a53d34c5cc11c8d05496a699ee6b8b982c5090995ac66838cb53a56d0d32121c6b5ac2132aa86356b1c61aeb99555d4c10b4a622e69e96119530202b3bccd55587) (pk 8 13 0x972c624a748b127a0d60ae5a8239621629e9ae08f3a42f64b9ae7b84197306b53c77815c04d7730e2dcab9de53cbb33428cb48e90e95cc9e8c2ac25543042eca785dad674ada08b61c1fcd71872e6ab99a1ba16ea78a78218a3176b5ae67b9c613d35c39ca309b3cc5b84c5390d73cc62d613045a458cb4b161af306bd98b5d4b085d85b8f71aebd9e6a786093916d5d458498b0a2ea5b4b99616340fe9c9812c2112798718f335d3d09e8d7aeaa7ade3156b14f16e0f32c45c9ae11215ab78aa96d2d2c19ce929a62ea16ec08929a616e668698c78d9183374b70c1a72738b196b0c19ba335af0dd18a73882cb761ca753c0ee538bab0e10e0e26c8baa72334b713900d3355712534cef0539461d216a36eb592534c1f492ae65b816a5d5735ad570dd2ea5ac056608852c2374b717555d8738ceb)))))))))) (br 137 (pk 6 10 0x294c119a2a45d8114851822a4a70731872ec1145d8fe5b8628a108563c524e916616b1c45b8a93346045d8cb9525bc5ad392a26e9ee16aab8aa9490b331e9e867c9f2fe152c796f55cd7) (br 149 (pk 8 15 0x10a3a42c2dbb5a342ba98333e0ce3262a4b732e67cd30d35bc33e1a6bba7a1513c469a622ea2d416a8497563ceb55c2d2604c88999b60e67493d12532a294c08a7852a4a9c95127a5f8538baa4a35a5d54f33ceb15119e19e699862ea1829e89e89caea1d6c9874ad21d65ad5733d094dc2d25d424a5d4b690a26e5a9390fe5f84497d2c42253d3ac0967584492a1129e9a673832ab49ba13a6d84a99e1665a42cc4e818525c8f5dd8f06f1691fa4bade14aa79b62fe30ac793734c25c698698be4dc1fcb48b4b364dd4f33d09073d330a52fa9b97e2d2212605371815458f1612a26057f0caa6e6786e8db1a636a5846056d18442a9e1375d4ca8c297553d393acf7) (br 153 (br 123 (pk 8 12 0x559860895b4748a92fc08112a758ab2fcb709704b5a43ad3f13e5ac53c8f07b07b30c1fc4b89d1950de2dc953acbf34c3ac17d5f075afe0729fad6175132614b4a6ebe8458359522fe3acbf1612da2a49701c9521c4ab294d70a709d155214eb04594e5284c816466ad2a7a6e12e6b9b609714abb89e96d4241bc4b8e48fe2bec39d62be2d69f9ae2aec58bb8848d74fc2a4a51d6bf99617e316558524294a917e66a9e0cd15215252a9e6182ac5494a2d69f8db35ce3) (br 107 (br 109 (pk 7 11 0x1550058de2dc950951fcc106f26e58c40c2f87f57ceb01f86f11607a5b9820e62c4cd3ec2be749561512942643f9d65f86149b16f4f43347eb7608f115a301cada5556316127a5d4b1aae0cd4242de4c9fa7784d93d0992fc3f4ef4dc97) (pk 8 14 0x328e92ea1c6136669824c4274335633ac4f4758cb2f62d2dd86141cd553345fac6af8b6ade2ea17eb4a6e0a90070b5225852ea668dd9372c40969b9773024c53d0eb2fd7d0bf1635fc2c65f93f2deab89e8c2a7e5fd375ac20c4e8609521162d63ed370831f629e4fd370714c49b13e1552149d2240652d453d5522452462cdda9eba92a0d31f4ca9030bfb021f64e99a4c41a64290916a2124a822d934dcc10c12624ca7a0a212a668a909d1371066691208340c9b9822fe19a4dd4f0952feaf9d67489b84e8cd26c34cfb0cd2ac2ae0cd2624d8429569b912264eb2fcb709704d8fe22c2ae379f60fb2745f53720c55819823c131a43a93725ca92920420de7588b26e0328fe4d88b20c7d9120fb2242a24c93a24a2eeb19372925484c92e08926d0309707f224cd07f10a2c62ae4e9127597e06a2d42fc9b99a09d2fc559d632a608994f4a5)) (br 119 (pk 8 15 0x4fc2aac78c2afa29e5f5752c69b8c79312c6ab84a892a6217563d8b1a72fa32ec7ac64b8a78830c3ad258d3730c6ac25d870c5b1e58d570b1b169b97e0a51121126084a87d1025b497073044b0ab4860ada5253126c65c5a5372de5fcfb08490a2121dc95085224478528199125a8b693109562c972ecb7053163294be858c9761c58c61438963295570973a44fc62ccd2625b9961860528ee58d57334e30aaac612a4097d15f4245f5311691315f53714909eafa8493155cd309905b8cbaaeb68698b1aaeb08c0a7a09514a5b8a753d09028cfd42412e8489e92a608b498134c5da621f60a32945daae18716461c8f1315253716e27a58426caa81cb0a585631975b458d490c14c497334db) (pk 8 12 0x1125545d4b4a9e0835dc5dc62d6953ce91510a52d6102a48be8c3ad62948926c1e2a483589b224b716b0892dce92fc53c61460a7a29e6686053d19a758aa8bb93126c184ba8b53ac12a4484d9d6b582841ac8916a7596e5f9a617757c5253119b33e61d4f1bd0b76045a4c08a52742d2af83ad694c4970349366997e6d822406e9b9367586045a5973acbb8c28759360ea5f8830456ed4f1371bb2fd7f2dc0ee75865d0907e97e30ebf9d65b9960952044d8cb0955ac55c9b9d61373ac6596e698668b738d3f)))) (br 159 (pk 8 13 0x2da262169495772c63dccd0a50ef2dc2d4f719e39d090cd19e39c274bf8cbb1e58cbf3ac0864e8711361365cceb19624a0723acbf1ee4f4a535c14a7385f9ee0c539ceb0cf35d4f0eb0669963565f96e29e1d65f9ce2da1d28482fdcb0bf53ccd3dc1144246053d6ac11c53c9e9a63625f9ee29eb781cac66bad63420fd35c0ae5a99a0bf294669813ac3acc0abe1d635c35da158d5514f06349467c6ed4f2dc53c8492531a2aa615ab63c2aaa79250d7425a15a42dc1bc2b4b731e678ca9ee27a63ccd0eb35d751eb19a19a645950e9494c284e4eb5d435c5dccd066bfe5d5814f56b4dc2fcb493d0fd29434c529ae1ae2c29ea12069892b4863d9755c14cb505dc6934cbf01b8b6977494baad22c65a8d094a7785a56f08b294d7334fb) (br 161 (pk 6 11 0x1d62622ea759ce1ce32c5285d99a778478a7a121b632ccd3dc16a6682dd0934c36c3bccd40c1fcaf857d7539c6547cd6b1512d22e6c09912eac399e7583583f9515fccf8caabe19f5a5093dc30eca90955d37) (br 123 (pk 7 15 0x17f18519ab49750b52aa5d58106db02ca835d810db5cd871b72fe07733d951870d763c4f57f6056b09c93d32ac08c0aea2eacf8be8ca9815ad9317361c2720b6b59a61d61a65d84aad667986020b022a57d0eb326b58db35c34c32667ad636c5499a27a2d6aa94a0b52aac099518132a618d70dd19e32ac68aab4236ca50d31b666ad2a782858505acd313d35ceb16632a6a4c289c98753c6b99eba82541dca134c628d75a509) (br 171 (pk 6 9 0xbe96b07e9b66b85282ed750bb5a5951952eac38654a70d5aea58ccf5aceb052ad261c5a5951b55ad31052b0a07f5ad750951d214a5accd5a509) (br 181 (pk 8 12 0xe46ad8f29e65c5dc98898b2e5f83f8cbad231a1829e8b499aa789c93d424cf0e71ae14ec784d862dcf262cb97e2ea64453cd7a7a27a4259704f27a29c6b8e797ed199e2ea30a5ccc8975302678c78cd17565463d313025fb5629260465ccd1b618a32ecaad23a431aa7995316ba83346997e39c212ba995173604cf4f5b73ac61419ac2b566dc6ec6db2e31a30ad58c5b6e13173c5a4cd65cbf07497632667867b6e39e64d8d19319a35a678e765d4f18d5fd6317f1695cc2d216eca9093ac4c4668db58d9718f197555910eb18f5cc604bf5d587) (br 177 (pk 7 11 0x51861853a9e494bf1ae3562be6b99a06f292da8c08518d58c09d63c4bf295550a36144246046f0739760de69ccf9d6a7aead08cf9912122d217e62b6a16235253cbf19ac28af8cf49462c4e54f5d57d05198a0fd33d2505f9e240ca51a105714f62d97053a4ad583089c8bb49466d4f0bebf6c399e758758a303926c24a4b86794f28cef3343ac40d4f19e30453ccd1de0993acfd35cdb) (br 195 (pk 7 11 0x9b1ba3525ccd733614a334db1730c35d46e8849d216a31eb499a29e6d9761b62fca782fda10cf0fdb92a79b663c65465d5567c36cc7b22b4812cc7aa25257305ba9e31e684524d4afa2aa604554c0936314604fd36ccf195302334bf5d4eb) (pk 8 15 0x53c7f0d724a1de39d096ac346c98b489719e848685751315f4335690e762c60d9f53c1a4fb2044246b8335bb0ab67d4f13d1693346b9f65b89894f36c29416e4099a0d31ae335694c429498b2a2fa1aeba8738c78b73346bad284865cc18bf34c17e619ba2d23066e94a1833bccd08b35d4f0b4a62334a79b68185298d13d1a36ad8103fb560fecb8db67c54425c754e4b26bb8beb3e4c4392be8aab1a2aac08cbb3ea78e28a4b02ca86153d4255f0a4a9e6545249e99560429433d255457306696a6046159f0bb99e19a5f4c2b3e928989b719a2066d8e90cb8cd554c2b3ea784960d29e356cfb2a19e84ad21ce3346047e8bb31e62db7035b526046698b64c1fcc6b3e0f133c5d86d99f60433ccd68c2fa2dcd707f3525dc378b733d091931096a46a5770a767d2508107f19e848bb8bf495ab13d1cb6accf8c08bb36d955d4eb))))))))))))))

set_option maxHeartbeats 0 in
private theorem part4 : ClosedState 135 279 (0x10000000000040004100000000400000000000000000000000, 0x10400010411000410010010000000000000000000000000) :=
  br 151 part2 part3

end Mirror279

open Mirror279

set_option maxHeartbeats 3000000 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro c hc hs ha
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · exact close_prescribed hq (not_goal hs ha) part1
  · exact close_prescribed hq (not_goal hs ha) part4
