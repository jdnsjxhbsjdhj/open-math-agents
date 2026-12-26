import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @wholien. Verifier adapted from @GusEllerm #357525, based on
-- @bigdegenenergy / Michael Siebert. No mirror assumptions in this central case.
namespace Central238
def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b)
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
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
        exfalso; apply hn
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
        exfalso; apply hn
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
      exfalso; apply hn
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (15 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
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
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 15)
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
def step (_g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let r0 := Nat.land s.1 M
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance g M n (step g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let r0 := Nat.land s.1 M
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
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step g (tiles g (low N)) s) (step_sound hN hj hn hs)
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
      let p := Nat.land (Nat.shiftRight code 1) 255
      let bit := Nat.shiftLeft 1 p
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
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
      let p := Nat.land (Nat.shiftRight code 1) 255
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
      let l := collect h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (Nat.shiftRight code 9) (Nat.lor s.1 bit, s.2) fr' fb with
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
def reject (N g r0 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance g M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let clashes := Nat.land (Nat.land s0.1 s0.2) M0
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 560 z.size))
    Nat.beq (Nat.land (diffuse 9 clashes) active0) active0
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma reject_sound {N : Nat} (hN : N ≤ 279) {g r0 height code : Nat}
    {s : Nat × Nat} (hchk : reject N g r0 height code s = true) :
    ClosedState N s := by
  intro c hn fr fb
  unfold reject at hchk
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
  have hM0lt : M0 < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance g M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s0.1 s0.2) (tiles g (low N))
  let active0 := Nat.land (tiles g 1) (low (560 * z.size))
  have ha0 : Bit active0 (560 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have heq : Nat.land (diffuse 9 clashes) active0 = active0 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (560 * j0) := by
    have := ha0
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (560 * j0)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 560 := lt_of_lt_of_le (by simpa using hx512 : x < 512) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj0g hxpow).mp hxm)
  have hct : c x = true := fr0' x hxN hxr
  have hcf : c x = false := fb0' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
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

lemma k (g rounds h c : Nat) {s : Nat × Nat}
    (hk : reject 238 g rounds h c s = true := by decide +kernel) : ClosedState 238 s :=
  reject_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 238 s :=
  branch p h1 h2
private lemma single_fact {f : ℕ → Bool} {v : Bool} {p : ℕ} (hp : f p = v) :
    Fact 238 f v 0 (Nat.shiftLeft 1 p) := by
  intro x _ h
  have h' : Bit (Nat.shiftLeft 1 p) x := by simpa [AtBit] using h
  obtain ⟨hle, hb1⟩ := bit_up.mp h'
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  rw [show x = p by omega]
  exact hp


private lemma fact_lor0 {f : ℕ → Bool} {v : Bool} {a b : ℕ}
    (ha : Fact 238 f v 0 a) (hb : Fact 238 f v 0 b) :
    Fact 238 f v 0 (Nat.lor a b) := by
  intro x hx h
  have h' : Bit (Nat.lor a b) x := by simpa [AtBit] using h
  rcases bit_or.mp h' with h1 | h2
  · exact ha x hx (by simpa [AtBit] using h1)
  · exact hb x hx (by simpa [AtBit] using h2)
set_option maxHeartbeats 0 in
private theorem parta1 : ClosedState 238 (0xb0008000010004400000000000000000, 0x48074000000000000000000000000000) :=
  br 90 (br 122 (k 7 7 12 0x67c85194546589b853d46667b12e9b9ccaf679474652145421d975188899abc931d05f3d87b24cab2bd965457a5912546e664867e0ba95cfd272228eccea233d5317423e8ea9a4699968934b467c95112a654c92a0f33679cc4b4e691a1c91a64febb) (k 8 8 14 0x17d561759688b451924e9595e88a43012f2c88bda88cb908bcd462232cbd33d474d6324e48f0932aea22ac8f9cb2cbd17a5589baae731168a031d1124463a80a331506d3d87b20e1fd21929d27d2bd96699255e96433cb6cdd3390839c1d2b14e69ced2351ca3a6e7214f3b14e90a36cb236e712173a6eb21cc43a36a707739a6e2a544a8ce42d89b9cd1e1b53911f2543b2c8da2a908879c919a8c463ac916e14c8aa4a8ca0e499cd1e34c73d4cadccca9a36345076cb3c8ca64fe267114e42031d88cd49f925474d1699394b51924b2f46c96c1c688998ca2a96a4b3f39b2c5e91d4952d46d964b5b24b52526865b44d930a3d0e1b28734c931cd36bb)) (br 122 (k 8 7 15 0x13349caccf491a666b194a19599ea931d26696a7aa4c3ca1a5a92a32ad12ed725a4461e5d5278e9af5121e30b513a8b34b95e611514dd3d8789722d334fd5a124739c4929d457891cfd3343aecc3211439189725e998bb49d442b68649a2c479769a92f1974312727a49494ceb222ccf0ab21ce2bba8cb61e0e2bb1d439a66ad14e56a4ca3947439574311e87887264ab5655a1c49aaa691a64ab2a699a4687296a3a47271165590e2ed45772d8d9332b50f0ee528389250e24cfe4d5074dce622e1ecb04dccc9348e0e46d3d29e96a7b3326a9fa5a9ec8d0e93aee4251c9faecd71169fa672121e48d331170f35eb33d2be659166b8cf27e7124e99a7e4926577498ab642cc938e951878bb26a8781ad0ebb90a65b2a9) (br 94 (br 146 (k 7 8 13 0x27ed70ee444a4c9eea27e57aecd72b62a23c7d5642bab257aec4b97649b5cb3873acab65a41c958ca35a0ebb25a7515939ab46b9f51d99b045988f456b21267a29cab04969a5dae4553f5d8b31564996624cca4956c244ceb24cc3e986aa9e92d455334f57613745533aca12c12e55b21) (br 158 (k 8 10 13 0x5d8b3112648cab44c8d62bc972c88abac3bc3d5af124e35869a5dae564a8a65113ac6b5dc248e92f212229092121e771955a2c911474ea1d445ab469a4e91aecd72a2545272a8936995134d2e24693aed171d8a8ab24cad2a2b79d690aec2b9d46b977158492443d96249212bce223a91a1c8ea466b10f2110f095d8972c899a5c25e2a49265ae610a8d650e498a72ed160d6ad35d2e5792707d24d2d4ccc242492185325262ad725aac92d9390990a2a454e2ad3989692e398bb2aab46b9f646d9) (br 138 (k 8 8 14 0x55d2339acc93073388ea43aec43a363a9768b11635ce6972869092155e6e1a72164666124af2c921364999b290b0443924b93a93f42d210e7335d94c6c89224d3325dae772243b9b21552e5644bae42a9833317239cde42ad044d5d2349f0a49f1a265751c4898786b2bcb21a6730d63ba5dae266532248e9c4449ad774916638aaa1d46b24e9195e715d85da644b976c18782cbc478cb460d555a5f551554458e687cee4319) (k 8 8 16 0x3642bd2b566361f642c10ae45aae6c93b4ad671f6a232e17111a655516b90e63eba48895e1f5b25919e498ab2cd2e365160fa8b25d830f0838ee93609331acd34bb5c6c92b48c6b444aa0b69324299a227322caf609092126b266848ca35b0471a4aec1c4b990a4630509a191b176d9938b5a8f2b4844c8d63ba435585ab41653256816ceab324caa8ea56ab226642732bc7d60c64578924dd5a3a5275d5828484992e45a565daaf4721e95d665a5659515996b06322bc4934412f2f49d4360c66a2166479762ee1e93d1c878b32ee5e4bd438ca4f514269243d2b21e43eea2b52b50c3ec3c4b9166988b1cd264996d1c1de1e75877919235cd4759c459664bb030f2ceeb968eb95d46aa10e4b967a597351908a714e9929e9ba865d52d26e3bc86aa24c7325d2b1dea2c13c6671d)))) (br 86 (br 108 (k 7 9 14 0x1245d956710e667974398909cd320d63341d2343956678a3c2d2310e23a66919ac858a4998e4499233596576552463a95615d321cd3b26d83090ee37927608735da9422d3348cd622cde4b4439dc459b699cf4e632cbb11b39a66cf266ab1487326653d7c4f4e6cf2e8ca15cea4c88b19e5d1824f5213052e458b4237354f5275d8490b45d4592f093891b17649816a1c6f4595445a94b315) (k 8 8 14 0x4fc35c8d2107320a433b4659639d6e8b2462426f45956b907326c4d95416f254f5164db9d9268c2424a8c9539690b97921494acc567e8da1d964982bf1b14d235d93d4e52d46d66cb2b287a4cfe4dd39464879d61dc9290cf44867b152a69793d9d9261dc933fc942b26b1cc39c650e3fa420ea7f5dcb5164bbc49991624f334d88b48c73498b322c9da1624e367f2724dd3bac94b21659ce4cc8b0e649e669b0a26ba4c24c7156519484e61dd1622d4acb39e2a22c9287f9ca32485398ab2c938e84dc55214649094a85b2c8592ed707713d36510bb2b3333ac195793fa8685b2c5991b41d434750b65924e6752168c86f11c8e8cc774794754d3f42d335d839a5c998e6774db3e5ac1)) (br 138 (br 96 (k 8 8 17 0x5b9ae99a6c8da7e1fe66bb26e73accaf15e739440ee930f635a5c4fe669b6b9933b0ac916d911ecb6491b51c90cfd335db3c1945ba6d76991ae35d3f5d933738d9124a622c3d8d6970b6af3b93748d3b4e509329d423cb74c99e32c93878cf264679c46b19e5299424c38ccd6e2bc999cc9393a6d762871d4ec49db24ecb61de669b6487748c998d34b9373b6bd2445949445362669cd6442d3f65b3d764cc4d9dc659264dcedae4ed554fd332a65b70b394846b8249ae939dd3396d64eb251ce578e7a984b936d79d8b31dc9b144af33c99a66fa59cbb9689b2bd3b528af4eca79372d444fa9084cc45218e87733d5f4ec6b98d3e94b2d12655ebe8da8693c76924cd3f1367739c38abc57b3ca78d74dcec75acc049096d9d93b26d012462664ebb43e92a188b4fc73a4e8dacc59d65010998da4e9faec4ec93acc3e5b19) (br 108 (k 8 7 15 0xbb3244fd9321126a1ce46b891a2d92092875da9457a6633e1e6b9f449d770913349c6790e9b5d8bb6b93f22d3964d649cab29194e6b8733a90e10e1f4ee7545816c573b9d55e21d3b23c84a3621d16a72429b64849cfd1b28e9f9754f53facb129ccb438a5a9ec8c35e7226ce25667a96ccd761760fa5b5679d94c3ecccb33915e3ea3627e99d664271678238fa1f596849d490a36919214e5334daed335507f22cfa13545d3d961f4a192645b2e1e6b86511eab0e64786524a1c478874da6493a7a9fa5a2ad23ba9330910ea55d891a2c4da7a22cbb2ea949d8875d8bb276734d9559349) (br 100 (k 7 7 12 0xbacb08b4267a4ce9311109554539fc539554f4ee8b9d925659374ed254f5ce4853949439cdc8489b29d173b2033f46d33889241cc6b439232b91d2b3254850f27687d24ee50c21c779dc8e3224a21d25a4a84526671139c8b5b83bd2449d3743e7621e2273a2d3624e999fc8b13f48d968727e4e53350b3d7655232a4a7a464bad27624f5498885bd253d9c9114ed594e4accf6126d) (k 8 8 18 0x2bd11196478998c94322cab33e9252c3c23b5188911426ea26632929d455d0fa8921ba8994fc9fa1e2233c4cf1a4919e55dd511a4875246998c93f24291a133d246afa122dd4b4992aec5b9764eda64ecab16e774fe46999672ae5a4ed231273f26e9f93f4993f99c467a2ad3b26c49a669fcf44f6464febe9dd264ad7196475251259e3a83a8d6cb47880a85115b9ae465111332d495332669195d2735c678533aa3cab26c96a223291135a1c2648da7e4fe4a4fe46cb4450e225252365349d3348cfe54d366d5d89d94c29a1c3a932358be59b3c298d6d3222b7196265232ccea243235dc643688e444ea5da6d164452e4047516e4ca92465962227510ebb4749910e8ed25122329949537919b55eb9)))) (k 7 9 11 0x1fc3faa45913653b241dd363db5c6487348457ce5830119632e4234ccb182930eeaf8da9b6b88b2669b29ca964cec658cb5da0232d230f64d95348d76f12a5ae4247d404a964a1c6b9361769b22d6e5396635cee1dc45b0521658cb34d5e2ecf11a3392a41c53969cb4cb0d364976548a990cf44e454cf6225795596ccc90c050f1d)))))

set_option maxHeartbeats 0 in
private theorem parta2 : ClosedState 238 (0xb0008000000004400000000000000000, 0x48074000010000000000000000000000) :=
  br 128 (br 102 (br 90 (k 7 7 13 0xd955c6c957371a73b464456ab1d093365572d12769ac649d2b165636c8b31dc3bc9ca5a172b5794357db9166362362ae669babca8a9f3b0b2d98a88dcad6716e2aca7d9c55dbd0f9795153d0f9da175552e5b3909355ba4bdaa2a78ab21cc2ce53f53e368c94f4dd3b545398a94b45495b3b51232345599bd163a2ac559b240d165b11) (br 85 (k 7 8 15 0xe90e74d19e6d8d699a7e1adaf4f2f228d33c28493892d46d1d74d244b8ce39cec298d611946458ce748da592a293a8a6162a9d93f24ea1c3ca342e5b3916e28c6d1e4b219c731163c966593088ccb539514ea1e54f113646c9194ad9e4bd3f49e164ad2724e95a1c3aa5c95a0e669c9214ace6af06b3c9163986319c6d1e4a916fa350e7293) (br 89 (k 8 9 17 0x95a324652b1e4ea7325739272a5272b71723c912528e260a7257e1e515399093d5152d355399390f273279588f25a354c1a2991a6d1d5749c93d9c448f2389aaa78ccec33ce646c7122b4d448c295fa2c6c33f0b1549e723c889116cf106378e61cc9744d345b99e43e7a95a4f39968749cc892a293ce4ea25c4792b1c52e45964449be766927a1c5121c567958711d48f11e9712ea78a8a74ad2f8c8a2a7b210ae53ce53346c9ea732b28a4e62a538711e64f3b5287320d3d454399069e8e31d13d1cc8b908a78ccec41cad1b67abc3094d644f21e44ee8a96c6746266c4aa33d23697a7719379190ae631027f04b677194ad82544f275398b3ad6a89e4c2cae73110c63ca8e938791c46f15e831d51293) (k 8 8 19 0x51c444191645539518d31e4455273fa2c34d5234cf22a517573b8a990645946a4a56e91c487a3739146a4a247912e699061076751dde5a1dd2b0f2d19ec8b0c2295163fa0ca38886728c8b0f2879778db3d26b71514463a33e5a55d459c91d515394994a12d3f99e770f645c44935bb045b97799ab6858c22052b4759e20d161068951841a25265dc47a8c0a2671a5129353abc679128e88b4ac41ddc895b81ee668ea2a4cd2b54e5ab78888aa252b12e379b6d322c2433f19e99a172b44a0d5eb9)))) (br 106 (k 8 8 15 0xc68698dd2467a4d110a6d9ccf46d2626d3d88aec4da562932b46e9a4467a23693c6acc34ab44ee564ad4926e4e2d6b1983b3a4eafd26362ccb72b34951c5b937272cf3b8c91914459926224ec5babe24ecf1b2be5cc44a8aae0fa93c68b39dc66aa1dcb3a932b15b59e931b2ae51d579d8b32dca3acf3ba2c669a284a51364f8b72949baf99f451665baae9d89f2dcd718451508a11df034d1365d8bb56cb94f92e4ee6624e378d0cf2578d50a77399295f4cc499434d16e49966889433918193d243ea4f5186b0495834d461e1fc6d29469194a2cae3693a1a4ad0d29232a571b999461b50d0e24f91636c6c3693320cac8e26d8da1c9c90e516beb5a7a86c9d36434711a43ca7aa50d31b5689329a9f26d1143582d9) (br 90 (br 142 (k 7 7 15 0xad18256adc90a96971764bc7b1129b338f29295a2eca726d0e2dc9b2b5a22dcb360b9c4095a27c9b609a6485152b51b679569312b4dd9e27c39a6ccf24d82af2be57e96aa95f14660937378a84996e2cc9bafb04b59263babc9b95f60d6519a28b3aaac114baf956a2ccc978e7a5caea29ac44598af26da60fe992cf9533c24ea6b389ba895190d14599362cc36a6d3267d55832d) (br 150 (k 6 7 11 0x13921cad0614c92f88d147d3a43b8da26e8e4b87f0e61c8c24c83ba4cda9ba289b3e95ac10834487b0f636a1d3627cb3608558f659a6419d0659abd9eb9) (k 8 7 13 0x41b449c932d31a25794515b594e5b32b1679c95a498ad151b3ce44ad539c89f2ac9b56d65b30f1364c9d233c995c9592e57d56c84a2c645387d514a2944b968c444e499448b24cc9bc45921329b6084db04fa4cd3526b115c91b4cc60d149da662af3360d646c933350934d8afd644da7e51cd5b339c693b4846ccd424c9b60ce55b1509b226421664dd06cf2669f8ee4fe324ed5f4db0702464cf0f255c305cf472af43bec542bcc90cf4995e4d92b26c72c1bec86b22561695a24d36c19c8bccec90b9d110fe0ccb70e49d9855f4db068b252224c95f33e4a24b818a9272b434d47928d99ac56b21564393615f2b67d647d136c19c9274acaf58ca7c4443a4e991ce88b24d30771675f33f020616c9269bbcb068a1069b2ac872649ab3c699ce88ae42655fa5b06a30d))) (br 104 (k 3 7 5 0x9327c711375f19ead) (br 108 (br 96 (k 6 7 10 0x1271264593e57879529dc5093349d2d5d9944ce4e499275d921276afd246152a6c9fa722669083bd65214d9269a96ab418d274d92f4ad3749c95d7d5e49d151272d19e2bebf45509154e55b0d) (br 100 (k 6 7 11 0xa11069ba6cfc30aa6b133d538a2cf54d21d37331371b2924fca59ea8327093d6585a08519a499d6521a684d8d245d65859eab497a566792b8593d09b43d164e2f31522b3d568bcd15530d) (k 8 8 18 0x1e443a2490a7a690a7448f2a511622e422965a4f555139528ad5594629a9ccf47928ca553853d4d0f632be26d3eaf4b6662aa992ae24c5cef34db393354eb22c759ad8a9d667b352c65349cb133da995b28a64eb33d99d7e7e266a72a7678d95727b450b1cfd5b592b24fd044c94b4993c542249ba4a9a13e4fd5353edeb1cb52b292adc9e722b497a574d15a87c0809c2d4ad3214f6b09c388b5377910e28d6b4455781030a6ef2a8d368a15643c3d395155321e9ca6aa2945a5cac4386d558afa2c9cb9aa626d5b58d539f8ad93c56b30d1399fa564e4bcd1457cad760ee8324d1b13687a36bb8a89ecfc2ace49ccd4565413c93f2bce24f4d250e3715152448f224c7346ef24857934cb55acf))) (br 100 (k 8 8 13 0xa10d68b136a326627d422de221ad1128516b913f9394da4a2250aec3f81a66ea3c08a322e42104891a6b222ca3a0ab4286b24467a9389da85115c869a6634e76b92a699a9ca6c76426d16e538b7c8a36a091d11ba6e0622294afa66a6aae9dd664a22c4594649d36e729b3b63434d05815689d88153c54aaab32515992a3a9eab642791112ed360bba2c4488a7e1a2ed4a27ca6a6c52b9d5a2ec5d94b1522a2ecb757ccfa2915a4c3542c10e725e958a160e0511868ad21b459e90da0aa2a9) (br 116 (k 5 10 7 0x1435045caa51b484acc744584dabe9dd564a4b5212be90d55595263ac1) (br 92 (br 84 (k 4 6 6 0x444868af44b1b2510f6dab495a2351) (br 96 (k 8 6 14 0x27c4fb6cbb22c4b8bb33a6caf2424b54b1d1361d5434cc9b4f89b5353b13e136b7a6cce2225cb72ec5bacc9b4cc5dd3c4d87f59a665da7e5a26e93a36751273accd5e27c6f0b34fd65431512e578af8c8bb33d362f63fc5497e0521a68b74bd3716f1139eb24cc999fc99a42456b2aa9ac6324ebb0d69b0c63aacd3f251664f99e4c8992eccf1326d4d92d888cf57933256a12bc4f942579b49994315a68358bb4ac5da6d3267cb437abea30d) (k 7 8 15 0xbb33c6da32459769913e27ecf4d0feb3d04225664f9164bcec6793f591b7110fe4196e4f8ca4ca8433d065348344abc2ec9729f3b106af679af51116534b39d8835794d2dc9729a9da25a72113f1a725c0a32a684dc96822bd3b4d457b6c5d92e4f8bb19e4babd3615edb44c945592e4f9b71105f44936990970ea9b2eca6c64d2498a869a7e99d5412ed39fa6612eb3b4e774d296426d))) (br 86 (k 7 8 11 0xeb4cd5e495270d30f1512639cb499aae4665a50e2b1d25a8ac848aa5b390af8da662bd7d2769b9c97b4cd5f5f64226c208e219d369339c399264d9219fa36938e749e66af8a95f19ea6c95214563b59) (k 8 9 14 0x6fafccc8da672d06f7392e4facf3b2432715e24caf9390f55c87d365a25a751fc5d0ae579269f9dc641ad6ed7099398cf264de0e667a4c6f3ea844992724a65e67115b8cf24c93abf3357893a4c9ba9b3b908932bf33126d70e69fa6649a9296c9d769b1214d976938af24e9fa72a4aec88a6ebe26c6d93693cb67654c771369344435cbb4868a2ecaf9c9375f13656c9b4f95f9c8afa6eab3b9289b24226d21a289ba4d7e3aa509327caf99a7e28ecf96a4ea584f96f2d0732653ea13289f15e47b3c398fa52a4c6f126d70a54f92e57d2cee28a6bcb51d28a2dd4396cbc515328eabf4ba789fd355129a5accf50d16564cc57d4a534994f984a9aaa9696e93aeccf27e16e9ba66aaaf99eaf147339536b96e93a4d370d)))))))))) (br 108 (br 104 (k 8 8 17 0xdb20c56c8d554ad75102bade49186995aab512c658e569195b5b503391764f8ce4089f34869a89431dcbaab2998ae1ca7c9710e26c634cd3e42ca7ccd5667266795692b54d434cd552aab6a06730f09349d565d93e1552faacbba68932ec9f2e839a7ccf13f27e5f27c8f4cd5650d9eaace4c257d33544f22b2ad34c6c4ad1b34a8b1121e1c6aa26a719ca46479234392746c1265f25c6755913391569588343ca6cad399a8ab4e68b115ab340f2ad113279ea8a2d4959849916b452124fcf622bd06d57e7227267878932b29aa4f0f1275593e49a964cc99a7d360aa630c69f05556d32544e29caac4f8ae932bf599ac6c27d2b9ca7b235d8632ac50d37272561571ba189fbac3c50e36b1c8d6af5) (br 96 (br 86 (k 7 7 12 0x50d3313e5d9545d93f092948da66485333ba6c6797649eb24fc4da7f59536436d0ba32aaaa0e732aaaf26e1227c57a0e7313e247794cce690d554b2d1239fa666469aac93348d432968220f41969e4579369f85da664d9249ba7709aa8a18b67217a731743993622c934ec7357c265a7121257c93e5493c5497c269a96a730d) (br 134 (k 7 9 15 0x8492f48caa83b5c3ba5e91a0eb50ee9787757e46af0fa3c9263087719c7d555451e439648731b4612642d0e53e42c8590b1f90c5324c4c907859269f5792f4acaaccd275444cd278388e9f0a2a8e36a666735e56272679793393d3413447a982398d539986a11d3e16a64a2a564ce0ecf5da6c938ee42e562bebe2bc958550f4e6bb0e63ba7d3227224e1e5dcb499cad9ea1) (k 8 8 16 0xe64f89f85a99484ac8e25369333339ae4cc9308e4ca7e4e9b2869ba429ca46998a9ccd3646c651dd234cd2726693a724fad6a9a6e9222c9f1bc339166b9944e4ce4b9336b8998b4394fa6e7635c671af491274cca49e536bbafa941ccee85893aec4ca7d36af0ae2aa0ebd1075d86f133074f8ee1b4a3cb4a6c264e4e499a0e5154d4e64ebb3261609236aec9f88b54578da83a429192d879921b5150c63983330877498729f32536b505d1c53e2eccf09f4c88f679dc67916264cf5d9962aa1))) (br 80 (k 8 9 16 0x4e4710739c8e2650b24267a29c532473d9c86514ce2ab0e609d53409099ed347508a990e61cca699c8f1c4ea1cc835289f10657a3c9988348cb3a4cb26710648cced729c3994e6b9c55635c672bc5520c578ce4191532f51274ace623ca7168af2b68f13f9392639a666729c93a56498532bcce4794e71558b387323c8341d5f393a94928c1e9cc1547e834cc344f6662a73915d3386a1e8588342d4795a368384d4bb8a8bb273331379acae1a531394ccf5272774de2a4f5371dc3bcad0786a0d5ecf0cf5d93f4dca5558acce4bb2ac1c6b24ed4b3550e7a33c39a64ab3293f4bd2327a33aec438ceab30265057cfc994e6164f6470786b2cd529a67909294cf9e9091d41548328e72a986851c35aac9) (br 120 (k 8 9 15 0x2bca289fc86dabb0f244936baa94999574fd3348e7ac92d64d43c8a727c799aa96362264654d334bd3520e9b2724dd7c97a664da1c9ca670f48e7a2daa293387a4654cf592d527ea2a1e8aa4293a5e2ca862f2acaa2bb2eac92a2599188a8b2691842c9e4934f88b48c91aec5da7c27cef15a4af4b5296a7a6e1e5535663642c909e4559c485965762bc9f176559e4399c4595e8ab90e714fca196b9fa9e50c932c9761e4bbaccb62a484659215e9545d99290c546a97a8787f22d3f8a9153c893cb49b43c5d97a2bd9953c5a379371538d667aad) (br 64 (k 8 7 13 0x194534b49ca5b491534cce74d84f94e9ba4b2436c9c94d87d24a69191e14639a24771568357b3488a0e4b443448ca4f9414b46541cfe349111ac9f4d87367b548da4648c9790f9da4739968accb5399098758d390ee66d44bcc866a2465f2bc57a262a4fd072acbcd45154d622b525e918bb9593924e99c3c8327cee6455f0b2cf838bb4484bcee83b2e2213e1254e9b6a87393353a6c99a4e958672c9129cad5930d2363c9462ac19d564989341b343992641b3d5e12729e724fc6d2308354d331076da8a364cc8327e5b0f29628a96adb512c8ab4bc2bece96b3e730d2b222419d564994648d5e599c93f1521e4f82c85957a374513e28cb36d9cc856af5) (br 56 (br 136 (k 7 7 13 0x9f2ac97a725183da2aec4f8a7559790ce1688a9b5dc5499843d161ac92be4ce0e3693e4cc999b50e4fd2b4bd3525658d519695987cf497a7f0d151625124fa1b3353b542254e519532acaf176a3146a5aea54e6f5115e559461ed661a5b67a4ed3d8a85d9930d0c62d95649a249f116d7a2841d26a728c6493e6bd149ec54fabd13529c8f8787328cab4cc931472b578595e992cd) (br 144 (k 8 7 15 0x12f42d234d485a6a690d24386953aac43b2c659762ee1e13e26d777d1469ba736d1f6aa55c3d28c93147392733d2a69bd545daaa2ec9357e9f5956c54139ada9f2354cbeccc338ae5394614e33915376f4b57618d3e28cea27f1515f2ed47390b217445acdd499a7e9bdf53526a65cb55af51ea9e8e651a1e2acaa91e9327a7a964b69d4518518e76d297597acad5ecd11283a6654e7a2a73d9593d878694f86553d552db3d27e9ec555abd) (k 8 9 15 0x11c4315e27d363509b21c86518b4218d7146a71a85ab6a46969e4398c618d0e3d176cf10e54d5e559072ac3ca7cd72ee46cb10e25a97a0e87538aca7ca9a5e9aa7a0c643266a98fe5a0634cc6b2d8699c29886499331f9094fc9c9993e24a9c2793349c92874db54438738d8cb2ac7324c519965920e8d9d424e36f557b34c91764f91695a922ac9f1a44f9167d5661e1129f85829ca3a3aa76d0f49ed6449d2b28caf57ece2575357e7aacd14a28ea1c8b23c8d70e4595647991dd61abd))) (br 48 (k 8 8 19 0x9ec9c9ea9a132a6d4d3396a4f0f132296929e95e1eaaf67c540e6675783aabeea107554ac959339ea12aba6b3483a662250941d0e2670f48e7a26b2d49d0748dead513633a56b68999a853e7291aac44a654d15ecf1124d932b58a895a9c28d4e890af44a659a4cc7d41c43994895e822e5687b349183499c9344834924994faf67a2d4cf2be564afdd576678c1aecb533eda9ece45fd331cd2b53d7610e39aee1e2bca326cea2ed064f84395e518e64d8679ea5abb1768327d12997ac84449794c8992ac55a7b2f658a521caf21eb1aa73d8a87f224449a44be7a8390d99a1daa1265793e519f45d68e17753a294f01cd1e5aa5a7d5f4553313e27eeb2b9e945aa945457025913e29ca366439a9f5f84de4895e85665b452564d9f5352569a92d4d49bbc89b44c356a25f0f12653946bd256af15ea79659b11) (k 8 10 13 0x12d25b3f1364fccc4e67e9993e990f24c93b2ac792666acb2a69fa66c913f4d48755855a0d5ecd133319264f90ed508924cf22da792653ebd27a398d7518894f4995793f1132d27a51a65766a59146d921b489063419261b54e4fa6c3692f248491b512876a87d0923ea6435c8aa7cfa790ca5912e398f2895e86265b4506727c9b3c9f5355ad54538449b5362243383f12512a943a9a5592f4e4a3113454c8bb15ea910e33aad9621c44d144189983b2d6a5147d216a5a7a1f53d998ab2ee5a790f21ea24518aa544fa2bc9728c496a581a29657a1f54d5556d12b2ec9bb6913392665ed15930d)))))))) (br 138 (br 96 (br 77 (k 7 8 12 0xb787d0c3393f65d274f96f330e60cd3e05138ab43f0861fa94733386b1dc675b83796c671cdae9312e9993b48496cccee498730ee9bccd5e1cd3352592cf19e6b96e2b2566a66715919ea6b79989f8a6c955f9999cd709f52666b78891b4ccd727e534739999d261273f32e496bf33578b70e657e66af11d534ce39a4e4ebb) (br 132 (k 7 7 16 0x126672469d9ce9392648d414749349d5e753249fa3693aec9b84cd2646123afd263642d5f9d9836859b16f5f64575435552ab37bd86b8f649adc4dd393aa76b3ab949a2d3c4b53b4f91b48d3b2765554d96a72a09d5661c4a294491a4ee74b5766514a2944c9cd1b49c751ac48cfe8da4d3e46c8b2645ea36935b95e7716624d5e176a51dc9d94a9339cfead) (br 55 (k 8 7 13 0x142930823c90f1d526b31b673a669393367926af0b6498813384139a7c971420ce39a851e4b8971844f0725294c4c8e2631424c9cd3e14c4b92d3999a22d7275599945086591675578974f89f22d267721e90a46508918e6a14789f9d56743d264b9430c691ae53e173230e69f24d5e55d6725d2346ca29ce4ed2db39334724ea396d4ed2349cfe49a7ca68a1939274b53b3f9264ed2f0f59c6422e421e66622dae4742d24241398af22d7225c8b358cb11e730e6af67820acc298c64586322dae39b2ce73f8730e65739c39916d71c526ad) (br 187 (k 8 8 13 0x39a84a52d433833b2d721cd5a1dd42cf0671dc73568a143c671dd9e8b0ee5c9a6295ae9708f46d96399234dd274ce3a1cd5a1dcad45abc4b86735d16b724644666319ae4cd5e399a69f0735094a1c5570e6b58e8a54de1e197192bcea4ccaf2953e246a512339a7cb76b8cb33c3a8e638abcab8ced70e245a955a9315e0b990cfd1b4cd274f89f4791b23c9f3986b96e2dea645c3ca2c8c19c8b5cc841ce921ac9f5ccce9e48c632944c9cc67a426ba3c6ba4e286428b3293f48cd711ea0c9c4991e93c3c579592952624e832117a398338ae8e8e2734992757ccc57b9d5abb) (br 33 (k 8 8 15 0xb5294b72cc5996e2927752a4ca18cb2bd7217249c3e931d12e4cd5e5b92632e46671b619639dcd1b2b92e444cb328659294d28e571b69725b1b127278c9671dc65a47195794346d3748c65a3c32e3245acc45abd72750ce52b2422d725295e48cce5b8b723c93126398ceaf93aec6584b8ae99a4e8eaf56615c8e8aa389dc8f4992349c93c85761d49719c8f59c7748c1cd9e4989390cdd2712724d6733578bb116cb12e45abd720e23b95e9315e49aed4aad) (k 7 8 12 0x24a96acf790af57e4345097ab95fa3d056d0e667d2465a5a2a69fa7759b68b327ccb9095fa08b727c31a46b31374f966cb13e6b16ecfa4d3c5a92e1cd3e2e5765796e1cc92a4221e9746d4796945485ce7528243e5abb5987f3247527ea0aee47192822b228a46671fd165984dcc6919fc919ad3e116791194bace9b9cc3997667579597389da46731ad7aad)))))) (br 102 (br 64 (k 7 7 16 0x2a3491642ca241699e6902d2cabc1e61e52672578e244a4c578af498b724caf44a0c3b92655b5c3b95910f3ca4d6657c441a649a0e9a6156d96a4628c99a8647906cf07a418ceab2b69b867b3a4c899c8ab8892d2ac2bb3c9c92f0f49c15d9e4994193a0d661fd274b4738ab9199c5199e835b8670cecf24c4986767a0d5e6bbd44b96e4b521598d719d565785b9fe22b9) (br 136 (k 7 6 12 0xb316e55ce51d1565bb5ca38b7a9ada2ccb7a08a72ceb30f21e54e726b8b34feb235f13330a714eaf27ab39996af514e2acb71fcce6b8932dc53aac9add61e237898ed2428d4e558a75796e15e33a9e922ac46eda53abcb52ddea9916e0fe3cccca35396ac91069989925cb3166b7266f53f86d22c46d337a916ab116b32bceab9) (br 144 (k 7 6 13 0x4653d2e69aa7a28cb75053d69a6469d34a7aa62fa99a889922d51ab93326791a6c7420e469b8af4dd33bf93f22cafab94111241cfc1d483579a62bd3333a6d54a28a0d6d674eca0d3d59c2867b6865aaf7d09755d5334e7e5be674d2faa6853abccb91db67a2bcd357c2ac7357a6471aace45b9165793b4fc57ccc9d996eba6ae422d4ec9) (br 56 (k 7 6 16 0x1435ae8a2aca72dc51acea3a9eabcb6aa63d531d7751d6b5912b3ac72718f2257a2ad974355e7b1d16648d555797a750eb55d2d9e82cadb5728e9339272a28bd51b245b95622546d728e9cbd45b89cbd68a4dca726ab725ab3878b351c4caeb1955455bd4ea0ee7aaddae5259341) (k 8 8 16 0x32c31a4cb70d27a85322c931cd5e7535c24d063a88357849a0d6e8914da4b243aa9a458d74b8cf1d55eb912d6587f4593722c53a8d5e20d6e990fe59d9951e3258d1d1d6799e91911d20d5eb9ba93524e9ac7428cab2bca7918b72bcce14689418833bd54558a3246af2ae3b3d29a93a469f8a728e8f194c9374fd3b15f092133d1565abd6720ea43d39339ae790f22665a265eab7196559267a8791127ace4ea41abc4592e11267a0c6757919224f50fe87b2caf4cae682510ea2cd19a8832d4f3d1d45aa0c518ce28cb241a242ad06a3c645b84157d045bbd5322dc5ba649261))))) (br 90 (br 136 (k 7 8 14 0x1dc792647d21c20a6e8ea36c91454cd3f51c814193e5d88927e4869a691e5932510e339923f8814952d4cd76b927e9d8a3977896a68a27ea3c953b21ea3cde9a2bf378e937a88bb9cbd44fd1b2769bae43cc95929b17735) (br 120 (k 6 7 10 0xbb2248c9195d93b44ae4475121fccf2ed472469dadb510cea1a7e57a37358ca641fd7227ecb4ed92ad19e33e8e4f9334fc9b5d89b27f3b27e9dc859325) (k 8 8 15 0xc4b3256d37c8b4af51376d555191767a9558e91d20c93b6c9dd6c87cdc5da8f0d4669a56d37695859ca24448ee48e1a8ca645591d6793e5d8891769b4c83d12e4f9fcad9353faee9ab932449906338ab24c6720ce62cc931cc83578a1aa6b3d35374fd39a887723c5f18d3b0932dd0623ccecf13e2f9fc4fa6e54567939643385317c835ba25a612e3389734833a0d5ecf15aa68b6bb0833395e464fe44977515c8b70774f99e1466953cec56aa2e764a044fd5a26e7243d39272d3408bb4e5324de3a1a699be857b3ccb23aa68fe991126593f5d93f2527e25cd24fd0665834a0c9b57ab5721dc538e64d89da674d0fe53a7299d664aaa9e4a68874dd96d309f28c51a9e7673a05922ecc91122669dae759649732e733aa8c91e6334d2324cd37aaa657b21))) (br 94 (br 80 (k 7 8 16 0x731dd111c519116a493288d14b91330927a5197628d6351d3b4b6b229f490bb1669e86d34459dc39946a9a4e9bbd7028c8a32ec8697651d35454f61227abb7893d09351a7b4d908f54649ebc44fc853224c64a8c9e9eabb88954598d74850f4986b2169f9a6c0d1d0f518eb19e8343c38b5d1661) (br 144 (k 8 7 17 0x69ced3f53c9da6f5112353cbb4cb53452aec48d3c68afaa6abccd27ba88916644e4527a68a715729d46459c4890ead494dc69e4978791d6348e95749cb7499d643ea24cd27a69a9349e57626691a4e6469b1d568692a249515933d0cf29d5a449922b4893267ebe8c921e5da6455efa2ef1271a297da897d634ad277893267a624c6b1243eb2793269b191512a2afdd6462bf112bf750ab4d25c33ca7226bea9889a6ab2ad9f8a712f1115eabab66e5cd9123a890f230dd45d94e3b8fa44a64afaa6bfae6ab8fa5cd4fac9c426489a68af1466f8e86f5e4891c6b2ad99d544f94d1819fd54f254d5964c944592e358750ea49465e2b9) (br 120 (k 7 8 15 0x8b28747116b7ad6abc7487943b3aaea9b72c882083a359c6f284dd4a8a3a645514cca89e5931106b4f9069914e518bfde54521f3d21ea7a7b753893388899aec9f324418a7649df13491d62ce2224a1e1ad2e5255e4cae41cc5d99c8b1470915428ebe9393353e87599eab4579465da1ea4a7aa289f2ec4f976715171259c91d1448d3bbccf5324b43ccf55b19) (k 8 7 14 0x2bc1ac5f19caf6797684a643a8bb4f51222ca34c924476aa322f53233d42519a6949246bab13552ae87cf5194c9e493a6e9e8599cc9220ca715e894c9844f93d8e89f35d1d448af7a9594748ecf4f527a9914746dea14f5513ea7a46a9b233d8edd4f27128e9f951a790b53e7653e6e2dd0f42487c742deb3339e8acccc9bc76924ec498ef090d73be064a4fc9da6f517a8730733caecaf448a32ec8ecf50b4c8a726f5554451d249be0453a3709146556483a9ea8b2bd7311)))) (br 100 (br 80 (k 7 6 17 0x52453d04a0cf48d90d5c88b27cb716e2b87e39a1a93aeca7c0d34105765397471444359739fa6e5048322e3229c571169dc454d504a59ec853909f505730919e4f9231dc875b9464247327299a46834fc8b0ca670a9a0d45496669cb3d7655) (k 8 8 14 0x12736e9a634cf2374d3cd243ca7246e9acb13e45cec3c88b1fd96ad1194392354d4e1e5ce13348cf22ab9d6e155255357226ea322c45a469fa1ca713348d4e6956c8454d233c95346d235064a21d894cc57e7b25a48929253c8791a513495b949136bb26e9d924a4c95724ec8b2b2792249fa7614645a7f792af1d5667a60445ae682cb56bc4568759fccf26d6e538890f2b70ae24a9c5b5185ba6ca0a72929e57613ebb146435333ca9d3b0fe3cab5ce81079738a533c876583689b3cd24e75b95a710f2a8a9254e42928af99ca68799ea929b99933224bd9255564299a6c536434f9f9338d90f4cc9b8bb28c7b0f29b99d3499c6c8da66875b89ba7699a7cb72428d9219f92552666bb1761acbb4da2d7311)) (br 54 (k 8 9 17 0x15e831fc41e34bda6c4d9d49f136c689baaa3218c65b4ece2bc7f6d8af1fd3e1ea64aaa9a2671a4921b090ea5d8fe27d57968cb27f1a59e9a32ca7a0c5b9967f2369f09b579d453e5a93a4627d1ebb426ea410ea20d235d88314cfe2b87b02bd3e66bb2bc8b1ea4ce9e836796e59c8b435254dca521eb7698bb1d4a6995ae0ca5bb4d322dc3d916d784a844face55e76a9a46177571124ddf43fe36821fd4754c93a778da48bb1769b2471913e4b6cf414cbc44ca1692a7e54caf2a68b9d9674fcb3d6cbad266a2be6e1d4969fcbb56496a6e9fa0c4b53f41a25ae5652522549999354fc44cddb7111575064643e760cebb9f9359b93f4dd3b1eaa7ccd9e2844cbd433a6ecb1ea4ca25a721) (br 36 (k 7 8 15 0xb3cb48ce344fc954d1ea658cb4f94444a3a6b98d21d094ed3e46c9f8c89f2a291c653259cb3d057d5b4d72ce9da46a0ada9f92bc44f8f616735659b71123a4fc84106f148596ad1517a9966354d208992b256cfd4127f4928325789334fe2234e42bb0cf4d95a33c8219e832ec9b07f96ab5e22dc9b888ab3c420c874cb2d112b5b619c8790a2c35c89698ad104f123a87c859e97) (br 120 (k 8 9 14 0x1214d4abcb48da7e91a1f4925a4867e91c649b1d65590f5b90f1d4bb8c9368b23a2469f99d7625b193aabc54d434ee8e8e8a15b8554b51b48c3aa8459ced3e8c9fc4ec87266d73f88b2bcea35d764d9334743fcb54944c444b97659d533f855a26fa2271a2ed3635cbb2aea9a467f4cc5d8cb4ecaf27cbb8c9138da49734646955c349af3b54c4ecfe9f48edb2510f2ed361fcbb4752136d122865d8bbab94f50cff2d2469da5b518ca645d9166d8a0923277595053e7f1d6a0ab28b6587522cbb20d5ead) (k 8 9 16 0x33c67a2c67abc2d95e0ce83b38af56aec8c9ea7f12e5b89f2dcad6b8974488b25c4dab4a3a6e5b91683678cf2649b27cd725a6b99576579049d9432adae5d95b0917657aea43cd72ed2da684faeccf1fd3b26caaabc16e8319d9e424fe26acb0ce3fcb57657a6425d124b57684d34a351119679196d93e27d2e15c4f99cd75d9190cebb0ce895787f2bcbb35e4a810534f9165789f2657613e7f09f3fa0cbb225ae2ee671113e2bd6e5593b20ceb1070f21b3315c57add37678af11e5296e7f11b4fd3367956bb27e4a2664fa46a0bd46546532888652ecab1568b6b87f2dc4f956d784a84449968887aa76d332c8b25e1e1519b9fd3e2bc5351657b2d5b21))))))))) (br 158 (br 102 (br 104 (k 6 7 8 0x1274cd0f2ae55e7287b2c1e6669c9336ba4ca509987a32419274cd0f5e92f4ad3325f398886722d26b7) (br 136 (k 7 8 13 0x21e99aac29506b712d485394fc875595ecb27e8787927e3caa2c92be663ad210f29bccc90937b187999c7475a8b470f25bc3d6616e57a8c64875957753c8a357ccc3a952b39c8a922c794fd1d21f3523a9ca424d4a98799c9a946d765a9c85a662ce8e2dcb3216a5aa73916653ccc51d4e59c654929299d661e1919acce3a2ac45a66b76b8af1ae2be66ab2dabaa666ba8f9113552e1e8ec655293) (br 144 (k 7 8 14 0x17a5b9672b093578ce84c745b96652c3c53857a9c5192357c1e561962f4672be4632ea699a9e3a33e1e9911d1472b43c975392b43c97598ab2bc95a1ea323a87b2d334d19e2f5234dd33538698a724d5eb7cce9b89146498a9a4eae57d3f48c24ca755c2d9634ca72a52324deb392129c916c9) (k 8 8 15 0x13525b391065992b449263d50b9cc9c99883b5585b19893aeaa9c9334ad639ac8c55e720bd2bd12994e657090a724d5e29d1228caf2ad3228d579c92f54d6765c742cc795d499aa855946998ec64518d616c6b10d965595514e51af4af1aeaaa7ecb8592b4769a112a741cb3167196a984ccace75a7eba9994fe469aa122c70942d239c93533c4ce6b0b0af44c265639caf32cbd2934511273996eb0795e95f331563a8a9bacce931d62f4af55e66cf8e9c462692998bd51b24aba4e52e5a52454c93a4dd4cb0a714ecf598cf5bcb61e5254712759aae5d69229cb365c3e321132d146a721eaaa4c4ee1e44927a6acc146a795abc53b261341)))) (br 104 (k 7 8 14 0xa9957998acaa70f9589f2669b43c9393a46bb21e2669b88a4643d115bb5467a3a65ab4419264592e28e91a4d7624d5a27c4fa64ad15a555157a43ca8a7c8790f4f95157d4b22e8a711a61ce1e99a3219ea20e647c3d333c88b67a64a5aae99aea0fe9965926ad8ebc4535112b455aa24fa221cd515643c942eb27e5654d0f978ad93aec8ea4e56a4c891731ad4927c8997d157b09) (br 94 (br 60 (k 8 9 14 0x2a68cad6aaa646b8d222471acb55892cea9aae29ca9aeec6959758785d926596b999645252e6c1aa6ab96f95a1f6d694b1aa62ee3287d56b3113224484fc3ca3ba87349d1d4acc22c6abdb49fe246baa2c8893a4dd623091094750f21f191553243d19568cf22287aec4b63285ab5aa0d633d331d2769f859a3a5e14f534fd4b958aa13f2ba8a3b1124693a1287839a1f2b88d26eaf10a75d9928e8398d6bb475574c87d24c87b2c4fa5c510cb499569a388557a96d4b64a19c8f27d0911e339cc4fabc3246711ebb27d970b13e43d96a70734c8cb11eb31cd3356b3c8e8771561e930a724d5e28cb3246af5d86f4f8cf29c51569c6ea42d4d4445399cc9126552220ce7315799a56cf24ca7bac76ab21) (k 8 8 17 0x123969cc6720c398d26b0678e9c50b29c958a71a6a6aee1ea129634835e35ea8ea2488a42358a349d0f445211063593f0b3094e1ae579765144488a4a6144851a9c22d4e51c459214c57121929330b12169a7c87a1690d3d0d21688a425550c24918bb22e1e9588755ca32bcd322c59153658cbd88b3598e85191669c7511a392b0eb47969574845191649d655a10ccf2bea894645a9c5b68b1114ead6489f0e634aec28cfa59116578e6ad4c8bb0cf0b0d351916d52a297a1e91a4221cd322daa24693a5622c95a5ebb8786f2ae93a1f49a3906ea19c872bd4b29ca8943bcd163a7120e27c872be3a34a122ec7327c4fb2e1610d091a4a32bd4e9930911069aa2aba671d43ca141c43a0e21eae87c6576464398de338d68cc759e25f5722283ccd0f19eaf2ca645dab4aaf1)) (br 100 (k 7 9 12 0x8b54c19d41928db2110f539464f92543a83092845daa45d94a3e952655595084650f11a28bb2af4184c34ab83d88a760a388aeca53c853cec53c45524ec75116a750b5429ca914e54a3acb908a72248eb2de2ad) (br 80 (k 5 7 8 0x8b34c3491669aa4b5a226ba1e518870c287b4ca5883b1a7233ed6675494ab7) (br 136 (k 7 9 11 0x28a96a7e99a9c9f26c58d2d5453f0a72cc9fb1aa385a2a24a886b20d334d4a2a66babd50e23c6728d2d2969ac64d21fc4499c6952aa48790f95ab25656da88a526d479c899a6cc4adaa5969e4418d63f92e458a9aec8baf8891ec3b8f544a0c4cc4194644cad775f0c234a1644a955209b51cacaccccf2b7) (k 8 9 14 0x1350a24be5a91b5c1451e6912d7a8e29b29296adcb312b20e5a7a926678611535cd0e4120e67a1ea59a44493349d2d8695f54d3525ab6ce61ef50d2935d89333c9aaed66a9195a88a9c3eda5b92b50d331765bc3d9e35cbb1853b19e5ddb421d76308a1c3edb2d25b75176a554d045168e4bd478c94726e1635e4614785d64c8a735128f19047a8cf34955cd28794743c839ae9b49845cac99a46bb0d2a2d1c97067dad45127235dc643c9164de770f59897a4a91aec91ce49f35c49c3d6e1e4208f3591dc339161055244a4d5af1))))))) (br 133 (br 134 (k 8 7 14 0x7914aa9152b728455cea4c9124cd7326c6baaa898894219e65ab467c94a126635d4144c4552b9112bd152449025b942444a12228964ce450a225ed14a28895c9454e592b52662bd3f95a4e58d4749d4f2a69ba48ab89ba5de49289fbcd244cd9eabd04ad9694124693a5e26d3e6bd248c88cd1cce51d3e2bc9325b474d8a9abe564b54f4ac49a6dae2f59379a289f26c579375f33d759cb0491a669391151d33222b5968772268a35c4cd36bb2f44e52d88aa5aa33c83a5acb2bc5dc445d99e5596a4fd96578a58b595cb457eeb3388aa5722872b09b27cb72ecaf2f657330934dc9c5dcb44cd5e4ce4e4acb596ce46b8bb444934dd158351) (br 146 (br 68 (k 6 6 9 0x2e54d13b6ad64419374116a54d14958d35d8b9528a9b2c27d06af569454ec796494d176bbd157b2119226ca52b643391535d94d485724857b09) (br 58 (k 6 7 10 0x2e52d1265cb0447952a11833917232642388db27c998a6931264fa72cb06d924e645926af13e22d5eb960ab450a9aa29455564250d475344793e57d1582bd) (br 48 (k 7 7 10 0x48c9311ecb27d0919649ce44b8ce57e7260d3e9b2424ad3927c9b60ad4a9a8a4b5458496e5086f23ca516e49a76d721296aed82182a19cb545aa8a509451f58227c791765154995946a18489db2d7742642bd) (k 8 9 17 0x4445695e5e8bd998b72ecbd13355e76a531eb392327d590e6cf534fe99ab456a6e5ac1019c7356cb49b60ad460891b0460d065aa909f2eca519e23c9f5eb24529764f89f4995e9b60865b055226d6b451552a57225a69ae56a2b69f2ed820e7592db411579dd4d3356895d15555ec8457c9b276a56094d1365dc45215c99215e4ee5aa6b055a4b52113e57a424995a2849f2b4d6c15ec24484a1648a9204cb285721ec31a7cb70fe40aec4f8e4b385b839aeaba4d822a454c85092e4b1ace59e8ea99532e682a694d84883ab6afd054d909219990965465d7d570e75b2b6a3aaf6d9cb055a35cbb1cccf48d3b1766ba46934e45b99e9c9392e552a16a9790cecf1734d4ccbc8a24f99345306a2ce56b8d)))) (br 154 (k 8 8 15 0x14fa8ce5472762a55188cac9592f4e6a25ccb9abccb909795345ceaf514e65b552aab3955aba8e32e1e43c95abc958f2b7888af4b4cb16f0f90c6487845a4c87a67115bb44959a290921204aad465a27f510da459d622658aaa0d2b57ae45490f2a54220da2212d15469a43c43eab5134487952a167957515630e75924c43d2484aab511369ca12d1272aa92dbc955a8c4576276a9246418d2cd0834ce5a66936336a2548a91b57711344a15cb546d99e65a1232e42409aa68ab47484f976b90fead15ae91d24c8d332d87b98b9a6456dfe5b55bc8e95544cd3f4b521668bb5cde62224e5589f9d9843cc4469aae56e4695ce5a231a9944457ae4206b29cb45e225c9f21e95b3c65a22bb1024c89f2bc9b25c57b3d3b0f641a645dc45735514e3b877498774ad554194765ba467923658ab27e762732349b46a2b5) (br 106 (k 8 7 15 0x344369472b1834d0894ad763c57a1772b6093f4ad3baad1456a9e306562eca1306922eca115395b0489a292b48cbb334919265d95ad1aace43c9324ac2ee57592565dc8c45952a10b725c8b2ee564d9074ac478febb26ccdb6d45721e45390ea3a2428d953cd443c8a55e5124e4bb1e6a2b71e2bd2e4a114a3985bcadae1fca55d8d733c398da56666bb24d36c1a489b2f4b71464ad6ecd256b9aacb45b97b2ceafa8ea384842576648bb60d4555a293b19b5116e4d976a8db452d3f448da3c9535b97a25c7f16e4dab26d545735596c444d89b5d8a1878b93059a28eaa78839a843c57a60cec60d242ee922dcbd3054323a289b2ecad2af4314619ca35d95a730da308ad549421cc9b608ad20d725d14628d4e146a2aed0f13651cad6e5e99a5686d222a95ca265b19) (br 102 (k 8 7 13 0xc10b72ada327282609a32b24f090611e46bd66664ccb529ca39fa72a8c44b3a222acafb9a76b68c12261e2b6899c895a9e5cdcccb2669f9965e933b9a26ab2131a65aae2e4b56892b608a3888a750ea255ccb4445bb061e3049dcad3f095d06e75590c645e95ea88ea2bccb4c9575acabc8d2b197219c94148c95a76ab92ba69932115ec144633450ea29cab1d5324ce9a48d2b4ed471b79d4e6a24ac22d56579d4a39ae2bd969196a95d44a8d545492e57841abc9715f51aaa257255c2e6574d2af3f52c5caae55cb9a6e1430ad4d0d1422ca32d4b9a3a5634385aad4495a9655d4b4fd554c93f5469b211964995e5bb06332d) (k 8 8 16 0xcf36ccb42465c84810af2ec91aa6a19fd9644bc44986da43534e427d73590e6a9a66af5365635d5759d83144498e66d8931ce827519639936cf53539a185d9cc4fa86b98cb0413e732bc35ab5823c43995e908a38afa5db43993e57d1632c123279554ea28a711961952b3983ec8d6e4b95e1acaf1cd3ec12134d297a1132a697988d54c226432a56c11321c495acf4d3c983192564acc259d2b4854b5e58588d544b916b9a8888c247944af4aa9555d49990879225198887f27cbb13e5dd5495847b3d065587f2ad764faaa81132569679592b13355a88bb25c990aa4b8d2ad44c842b8fe4fd535d93f115c8af26c9f2e433d19399365cab582b5)))))) (br 103 (br 134 (k 8 7 18 0x12b4944feb32d4e5351e44b5753a8a4a672d5b896a6d762bd595e8bb176558f641a24bd106af1329cc75192724ccb41734fbaa6e106398ee9996ddc8395f355a8932ea339a48c8b54ce5ab954d442c695a1eb33024dab4b74ce5a2673925ab736844c1c414cc7724d5226cabc94992f244d1d332662bd335692b92aa5722a593410752e43db2552a12929ca3295a1e515398e895a66af5d899c1d362a4bb2bcb94dd3326664a6c4dab42669b22d5f2b4644cd724d95a55d0f4acad4ce832dbc88b2e5391730f2cf1928699c752b10f96aec39a6641d2696a6ea2c1) (br 146 (k 8 8 12 0x2dc9f99646d4344ae4a11665c93908f319267f569334e542a92569f87f1cca494196aaebb83bc43b89b56933578bb5e89b25a4ce0e4b6368e959124eaad398a0a325c92d8da7e1546f1cd5ead6588ea5a54d33c69334dab672c11475665a4cd2b2bc9f93f5da568ec648dcd4c6a368e839abd13397891b1924b68e9fa3695c645699295a7e28f2d8dde4464ce4660e6160ad42f4b52e5a6555164d67e29d572ccc99d83065b412b3391664e582515395a97b5b2aa2e4c6b1f6da98a7adcfe362ec893d5452d45a9eb394ec5e96a5388b5bace562b4adabf3917a64a6eabaeeafa6b5920eac8bdaf8b99ad54af936c6d366721) (br 142 (br 168 (k 8 8 15 0x182b521e11f435aa43790bb5797b2b17a57ccc5a997351264d8c1093ba982a5af68e15ecd2d45eae6ae52c830675aae4c108b20cb3304b5a3af6563345d112959772256ab913659c6f26d2b5cb065a126ab9c44b8ce66ae66b550be3496e554ee556ae58ca5d9d5350d579c91b19c3e984799aa562f7751734b172a2d0d5516e23c835acad7ad1167a398f30460b6c13639b072b67a1967a59732d4bb30460d342d50659af459abe5719182a5a562bea79c4c10ff3966d2455e661fc8f1cc67464249642987a5d8c24cd4b0b224e976750e72895a89b077bbaae24e869588324d5343cabccd439cad5a252d5311f432873312e578d32b0ced148572f5) (k 8 7 15 0x1792f34317a30d547acac30cd449d14891369995a24ca7d4d3746d3309999c832cf4b50dea659268da256b3916a5794b9b8b599a5a9a9372d68a28e2be8b2b4b63222672f12962b49ba38c6d4e9e55545b395528b6726c8b43e322dcabacf47a191b50c4dd1e922b4b516e5aaf4af09b2dcbb96a8a1772da3d26563034b16a69ac72d1a2b1d15499b8b52aead2bd499c8b51dcb716a24d6e5daf426eab2d2ee0e75f9babcafa86634bba796b57286af95f3999b048d955a594f9c8f5554bdd1656564afab2bd0ab4bbd4a6aeabcd5ca5a9b2b15f5e6b33717a26d4e2cc9326efebaa9e2974f69a6a2ac53af6be9b8bcab535abd566721)) (br 144 (k 8 8 14 0xaf06757ce449a9e8ccfc2ce333b4ac53d07aaa573317a9d88b20c8cadabd4ee57510e6609322670243eae265578c887ace77452a2bcada22537879760e687b04a796795d342ce1f3b8c875264b90f2895644ccc34d15ec1aa9592674d29aa996699cac95a76a98b339c3d9a52d534fc9dc3d2b29a8caab51151aaccd6b2d2969f9579d85bc6d2b4ed661822ed7274cacb5224d096f55a9a66ad20e4ce5ac083a9dc93ab8abd567287899033a0e815caed0f4e56a554b556cd45c97a5a8cd22c3aabc792d566334bd2969fad5065466634c9d92ebd09996ab6cd12e4093b52d32b5878a8d2c794fd3327e34d07a0a5a9aa66b912b4fd334cad5762cc57966892dab59c8b31cd3325a752244c91944ad55af5) (br 140 (k 8 7 15 0x1425b936549e226d494ee8a4193b1164ed5345599492f54717a57a0c5aa1eb366caca1a1e10620e86bad456af51721a4af1cd471e55a749472dcb36a85d95aa7c6c569773f15756cec6696a56937472d68da762b4b5a39cc5b8a926cad2d4a496a56d5e8f436084588b43d2643c3aacd52d5116bd508b3136bb1165391b5ac892cf4555d67470a1a2af5e220c459836f53d672ce5b906599fc4195eeb2fe1fcb33560e5b6af55093548d5598cd1e2bd2a4c1a28a90e645aceaf471322ddaa2655232d830f1739da86a38b39585719d074193260ad4958b324c7326c990e64db068e654bd28e95b069a51cb3cac995a8933ac83932b5a5aeea32d1422cc59a84ad5494728f3f43d9a0f230b456a1674727e4fd1ba3ad5e335) (br 141 (k 8 8 16 0xaf97659a9a50982a2d2440a8a54692cd0da758a91b6563060e1834f9994d43d4754e862a512a892b2ccb93045c9364396ebb2562dcf226cb75d9833318345546920da25d722e56ec1546aa16699d54a3d24a4bc45bb04459763aa857a16751305492a6398a7a3bac536a251d591534ae8f512574115ea8d54eb331565992b526822dc9360c3d9a1ed072ed553056a0e61fdd22cc9343d5299d0424d5ea38932d60e41e86c156cb4a489b96a5620e935d947555790f283a4d66548772cc8b2a542285720b3aac1c839672b1d2a4a1e3a9dc3ba4d9a2648395eb93c424c731dc5daab512ab7965b456a266399d32d0cb5c89320aa49cad55b35) (k 8 8 15 0xa152445abea98b52dc8ba1bd4a489b4ddeb330b31a24ee9a50cb3b6ad5eb51142335ea2d46abd6a33507f1ec6725cb3bd56a24cab26649906b72cc5c966890e6598b344ba45b96739668b31662cdea796a8a935444ae45cb344e6da2e4cda194399cac448b94cc7316e539668966d26822dc5d4e4cb172b512ead0923ca6d822a4bd3d5420c15c8c12e6aad50774add244995a4982bd1821a5722a6bbcdd677aad6a32d))))))) (br 93 (br 168 (br 90 (k 7 7 13 0x5390f5510e53c65392325caa72d25a9cbd441d32a5a729fa470d2aa41e1b350798e889868b72ce9f9132743486a0e2ea9b2d0f31d485ea4748f26a7f19d72d304f9a4634ad024bd2b8883ccac31a06aa8cb244d8ab348a59a57a21d9649d3332c31a4cba24cbd8c883adacb0675596e4d893156319134f8e89b939272dcb6c3c55adf0795bd67214d4d91d34a4e6ad1) (br 122 (k 7 7 12 0x2ea88927998afa5a327913649d3587a2227c9b8d8a9a3c38a669f26cb38d24d8616ba8e5ad510f21e9b1553e55b44b923a8687f88899c6c59e9f0f23646e5b3914b4cca396c34afa7e51a8a5168e4fd4b51e4e52cb3d1e5b191574e61e4e6364b61a46cc33521e5194b99a729ac45aaa9) (br 134 (k 7 6 12 0x48d1926ca927299c4428f061055221f0226eb32d15e43d3325a5ce671139c88aad52b909f5c9ae4ad4513f3320f272672d4d92d25a6524f0725693a5a99d2c4ae729fa8a9994543d339687357a6d324cd2727e999ae5b87357cac57a4e24e7f1924e959278cd169ac1133888a5c46daac9234b5271ae57d2d8249d2b2241cd3291d1612bd) (k 8 8 13 0x8724d572461cd2375caca7ccc1553284d14688a79094f1af332672b48697551a293a5643e9625f45446134921e78aaa3068b192561e64246f124ad2152e2248433cbd234ad3335c95abc57d2d8228ca9a5f0f3c459d73a2a568da6687a96c1a48a69e4b3a8eab8b39795ea5b06332d25ea397a26cb71af2f4fc6ba5eb98891b48c6b983119c8a4a7f230f29cc461226491b04931269b04db065e26eaa8cc445e8baaa72b2ce53cd11ecbe9253d5388c268a1523490720f274da4c54973119a93917b0909b49c669a35c87d9c878d799cacabc1c91a36889779988722c43cac8987aa483912408c24395751d2f25ea95c8a9a58b719ca696797a4e7928d37190ae8390f445ae444a34cd3659cd752c265d699a6d8235d1b25f0f21f2b25f3348d73552321fc8b20e93a6c41cd73f8e6992f582134d726c693cd265ad5)))) (br 153 (br 144 (k 5 8 8 0x83ad48eb04c9296bd1425a9112374d1438d648afa72a56094d5ec94a09324e56a474b54957af5) (k 8 7 14 0xacaeaf5524bac445351d88b248895924e26e374d23683a4f757a8a5a6af555e3ad121a435252e4c988895911a2c3682a91ce5e59117b2b16eab97b55514aaa3683cd452ca5d6c83cadeb396894b2965bd652523a86a4b451ea86ce4bccd622b516e52d591123cd2682504a98a9acc9622534ab2252b2a64ca5f0d285111258896356682a95c96a0f3252857b2d222524b59a8aca6a9197b4996856e1535515398e97958d5b57d392c634eae64972439574992bc48891b2b50714983e364a1725293ed315e52ade5a27d11322934e5454ac56a8ac6a73255563a35c4f9674f2b575869114b418c93a78b7aac743196e838b735d076992b5154993c36960c31129a4954d88a3a83a4c355258891d4352683a7caf06d1ac6786932b724a8ec9c8e8612de4a57d7d36c1)) (br 173 (br 144 (k 7 9 12 0x305412a7392ce53cfc9cc9c449115ca1cab12760ab48d89f2ac939f95f54e72a6ad45a8b3609098da5e54cafc267ebd15a222b95acd42224cab26d9a90f48e821124cb4caccfcb6ce56a09969a36b515e438992ea79c6cfc9fd2d7af5) (k 8 8 15 0xa6d2427da2548ab27ca5c456af52e65cc9339cbd84957565630a55b5e260e0c9f24e7224cb92f424e3283ab257e72c12da2ae92f1506362f55f5045e8a93c4c14e6be304f11eb111eb39a9dd67f250738c9119c94928268a93094669a16e24dae9fb04ba96a5691144ce435d8250a72a0a9309868b56350992cbc689522e4af97a465071675fa2a7e23283af6922b69b2528e52e8a2b69b0d608b5284af8b5a69266ab445995ec19c8895245698211f4968d344495a9c8ab2f575a4a7e1ab49c68a13069b2584c9c5a9a2608c10c95abc64a2a45eb061a304bd525592261249ca4c265e24aa2c6c86a8b09a08c12b478ad4a4b545a89f2d5a2f59cc8c7a90951622152a11ab115c82a8fef529288c25a213f88932d57891b1e465ce45ca72a2c442e636928cb2663288bc56b35)) (br 68 (k 7 7 11 0x25a49b5453ad49fa5e355522e426cf2d5043b56b2a9968d52f6124346ad2673110daaf9262a496c257264d04888d5474b59c94d49ca2af612d125a4e63a445094e4b3d04a2a235f9289696752e569f926d58c98d24c43b546acb692f1) (br 58 (k 8 8 17 0x86a4ab92844d89f4ac6735d195ea827928a136519e65a3257a19c9f4354228b111732d0b1b565b0da08c8c755523a88d153568c24699464997264843ca34665a4668ad53262232542a9145888bcc448da0f594265a9392b2b31b2a65cc57a291baca9aafc2507928e731b5916b5b6cec88bdaccb6322372d4655a46d2528b2b49c93b4496ab4aaa8b198e92d17a568ad49c945e9262b65b1d6b8532a61fc57a785b4f89f4bd252a72d88b5572c125a0e78d16752d7318d96d66569fd16322232b4b51911130633458ea6a163c698dafd053592bc44b5aa136d17a8b6c44a7a4ec9868969ea78b5450b064b39) (br 156 (k 7 9 10 0x1a31d12650a82f51832d236475a216aa9b442861f2d13ea99431b7ad3c26d821b50f54dea3d4d11a3276ad243d5116a92d59d82a4c342b449c1c83a7c93927a4a6d826487f26c50936a4b247ab56be324f11c50f25) (br 120 (k 7 9 12 0x11910e4c9722f6920d243b54ad2e6332d2326151b446562aeb94665a4ac3065719a2c740e6888d249c6452d25aa24d115acd458ef24f8b9c24b544519a291b55e6a2ceb1c6d2da48b90e2a0a92634eb526c6ab97ba9b5464a6ab52b50e354b6a36c6d044271b492ce9fd16bf25) (br 90 (k 6 6 10 0x4b51d49464c64a2945928b92a65a9a9931117a8da9621e8a17b1b516562f64e4ad4d5162249e32464b1c466ad1) (br 84 (k 6 7 11 0x14a87ab249d2b4b5110cb254668ac11118e9ea1eb45223091828898e4b5f1114b541465829909a34daa3d62287) (k 8 10 15 0x14643e9a79222b90e6bd13f46d2753e9253e5a2888724e824ac87889411ab11285721aa9fa9b1121aa1648d50f32521a27c339d67392a857a09f5162249d26d529a4ae8abd68c24938731669b8c87f1d69b35c734c89ba9a2226cd74994546d2704da2c64d712b88a3659e326bcb57a43cbd49c5cc655a1363fcb4abc1c3888f090ff1b2c7272369384196ab447a4e8d8a123cad849375f1726b9270fd364989356d349588f2cca9cae1256a328d8712b5aebd92884c9496a134924e6baf468a324ac6ba332da48afd264b8d8e90f42465aae88d151949c3c8da838abac779529575ccb49695793d245c936598e61cc6735c4b4ce9b978732cc96c44a19589b2e439d16328e8a15264e9912b35e5a8e92d1672bbc9575164e8c92d4250fa4af484a8a2e7459294b29745958569369393d361ac1)))))))))) (br 83 (br 153 (k 8 7 16 0xbd07b4495a3c546444a8c355228d7ad50a34ee42508a2d362222325222a96a97a2ab215449ca8aa8c44a8af63a4449ca8a40ad450aa61ac926a51c89a492b2b73526b553aa4e4d6466b9924d48dd546bd241c55b8dbd6726252f5d43bcd63a5552d3243d66a96c3e822bc4ccd417b538d83babebe2bef69a95fa89599bc749b8a31dc93aace48db24a8abe4fcafa6a732b272f590858d5b9c9d41661e64a3ae928a64a725d57da8d2622cd) (k 8 8 13 0x8ea325ece23d67247555848894e5096a919524f5a08a588b34ad24a9d9418491d7887894288c951d2230d5499ac91d24592f1472b147498e88b28e32264c9889074646bd44498995263a8c88cc3e22cd3c844c3475a8a4f913118494228c8cc744b87545d15e2bd10f7aa3a86a324386720f354e51d4659a224f50cee94351921d7a6489f2aaa2a723348cc3d454e48ed4546c9888ad1fc6724a338fa9d95173b25022b48710f1908792a22c92f5e2b5)) (br 102 (k 7 7 10 0xc10df512a2892a29c94a1e5375543c8e75155b44525395ba4e1dd37505ea3d4a1cb5130f16a578ee3d4af409391dcf55491d16f114e5a22f468adc37acc1f8d237abd128315249d56578af738ee7515251956204a4b061e28c3bade22d7) (br 94 (k 7 7 16 0x4352510fa4a1a35d47476ab510772bca396e83a7e3627e1e5252d888730e630b5c59aa25515e338e63b86152daf451f507868b30eea5d441dd4b2974fa8c3457ba4aa8c2544e6d18e84fadc6ba3a7724f079290d2a639c952d56b043b9121f5073a58219c9f0673c8c2aad44895e43ec45a2b514741e5a2b4b526ea9d15518ebc48e89bc75ea9289f19c83225371a6a8d5cad41eab21) (k 8 9 16 0x4dd0749c83cb4a6c343bc744fc893ba0e8126eadc84d716623b0d4453624a5461a838ee9b4f85563a92a6dae485814e55947452cb55a2dc7d46d21474e903ba6d3e8ec942dd369392787a8e43d47a28770ce9b6b97326ea30d1250ff0dbcab69a34caba0f5124f259d896c9496a429cc74eac10509f4a527c6735c5993f0703f6b90d4452733a6c41d39929d5820ce1b45f6bb04795bb548e89b49d2324651cad4e4acd5637351799ac444d98f64543a687398479aa911a293749e727882fadd1234c9f2eb55536a255441a2473a4eabaab5155c756a1d51116a5cce755d43baa8aa6aaa53d55a88733ac7582d1))))))))))

set_option maxHeartbeats 0 in
private theorem parta3 : ClosedState 238 (0xb0008000000004400000000000000000, 0x48074000000000000000000000000000) :=
  br 88 parta1 parta2

set_option maxHeartbeats 0 in
private theorem partb1 : ClosedState 238 (0xb0008000000040400000000000000000, 0x48074000000004000000000000000000) :=
  br 92 (br 102 (br 122 (k 8 6 14 0x16669cbd374ad3f4cc19d4f97a7629c7f2be5e952a7cce56b6d44bab021627f276c716691a8c64a3895cce2233d3387d046892222cb34ce22548cf1231b22333c085268e9587148c6c3d8e23a90673a7e9d8ce54c46a335059cce36918758c85994eb998f1b059ac4fe63c66a2a08b31674187cb45993b1063d8c6c0924991c5224ce221670f968ba8e288d1c419670f0925b93291a087f14320d8e714456324e4ed375396e59a46a315) (br 138 (k 7 6 12 0x492646388ed44ca710ce4b96e4747559916c116e45ada2dd830112e25c31a9c96accca26aa4ccc832dc5bace9f112769fa662774fa8912474e214cb348887ac459a4448906479c489a493f4b54908348d363212459a449da4e2453351c2af444a32474b3919011c438a2666af) (k 8 7 15 0x544689514ad3b8094343c832bc57b3eeb191495b50b958d13234f16ea89d32b526671142487a16465321a4ea1d5622cd0f2830b163198087519ec114f639494ae67412922cd8253e830f0b7a7a5653edb111830b18255cc743c8385c66eb2d24e2a66629dce9695e4bc59953334ae222be3216319429475360215273a5f4f0d1998a77395f9115f19a888f306931d1ce42d3356e222dc87a9d5b00c657111c4915396ee718195abef234511a48911ce67d752d52485e063223aaf39c8ea1e8c92b4655e73ac45396e910ce3a966879ced1c28189d7111d6e71ceb110721f2b8895f0b33edb35))) (br 116 (k 7 8 11 0x59a5622e1eb124694a851109f2023aacc599a49b60ad4809ce9186339d3e5a94754c4fa4749504a0adb11968b113ec14045889f60a032916e48a0224496d1d014dc46bb2508358d474cc95ac4ada8667a44a7a5646edb11a888dd445ba84b10ea5094958c3c5061ecf96bd451dea2f4a5aea5226c47cb523a48b9a9f334b622549114884d89b7393e57c96024aca7a4eb316d3acb423d9e5292992d25831d) (br 88 (br 146 (k 7 8 13 0xbb24e8f11ebd4a45ed249d87521d369fc447395e5ec6c8da8719142474754295ef115e5cd3f4ee222f4af949438c8bd2bc57b24bb35d1917b43a4c544d9764a45ea531d1ce912ed66215292f687090752ecd7999733d6ae34cbd1772fa4cb463883a3ac74591d5989fdbd764ed2b18e3aaee5b23) (br 122 (k 7 7 13 0x4748ea6a978378f7294bd358d87b1d4bd93acc8d92f8785dc6e5236c7f4be3b3307f4bd164bd3631c911229b9489fa2cc78cd0c87966b693749d2350e3a276b30e23aa7e6d93743a8c540fe8b26c55cfeb32a3338e8b322c993a8758c8a8ccc42acc389d58e31c31c871c6a3335d9434cd2f1165d9675187a472d) (k 8 7 14 0x524cad4494a9432896c050e34d334054a3ac44598b3a8a524652980865166478949965a36c8b23cbb24e1692850de38a3236a024dd3348cea5250aaf1165991e2ce5242a9215ed323232933464eab30491c4ea8b96af46d8bb24922358d7244513d8e22ecda48d1d4d4599162f4c7358a13de169e4b53b4dc3f8da3da524a4e22ce22a124675abeda2531d324bb0bba490a38a84968c99da6ea4c44ca524710e2af1d7114d8a78a7ceedb111665da9e32a1499808c71294eea2a4aba8b1929b0d72ed8e22c5db1d425797b231761c5291d5015090f5eace3315))) (br 109 (br 138 (k 8 7 16 0x266672669d8dac94742b91d43d1e37acc4ce8e43a7c24ab59d8aba9b412ba60467a6c0666af1338e8c15061e4cc878085054987887a4f498e93380b0487867a830f869c496a82a496b25348834cc60a83251830d1333390e3054186c3c3390e87c050a4fd33494879225a94e99cde2249480c3488a3ab52455e9b0631fc598e50a23a85264d20924c9a4a21d4673884ccc6a72669b2ce2213659c3c75608c18089b21c88a931d10a88b24831369b9669110e4ed4f011883481893666530ea84acc834f99452532928a75dcaed251d23b37496221a51d1928e88726541809b55e890d3ba8e218e719695b2b63fa0c41a7e824ed338890d2674928751489115463af5) (br 122 (k 6 7 12 0xaf85551d579ac9ea250e830d302938b9b6a58c9fcec36a22a3333890d50cb4a0c9496855d43b1ae7330b595a861fd5799b3ea22e638cb6931d12b476a311) (br 146 (k 7 7 11 0xa1256968f15a9578eb3c5ce929593e50a3b3325654d364749f13f3bae864d752d6069a27cc1a4c448884fb0511a4c2c58d9e4ad4715e9f49e174109f13e6514d18d7388a2443a76579829baea7e51d5355ca3d754d96a8301) (k 8 8 15 0x23c9b1c453c9c858714465a97a0c978cf5454196c3c4ca2213760ccd0fa09110cec143e9b2b25e21c9996c0473a22848e72bc57cad11a89115465a7528e879492bce79394125699c44a79369bc046392b998a7a6f2b67a038118e31e0e101b9d3ca7ddc67d8eaf519685065acf84cd49aa569692d809414050ea50671655e15f0d42d0f9a83d936b5c3c4cc343f8a8c3d0b4db065a5444ae1b351369ba564ad5185cb622b51ce166d12bb352bd2d3c49a9356893586a569bc44c8b045a95d57a5a7894f4dc6987f5ade6234d12b53c595aa6a2cda218f4f55caf86d4666136a194f4de5a655574bea335296021a4c1544a8a149babd9e25a33d2fa8a2335296931d)))) (br 151 (br 122 (k 5 6 9 0x12e888872dd4917b438ea1e16b6d4ad351066996699c75a35121e8eaa32d) (br 94 (k 6 5 10 0x1a2888689674fa8cccb692b389232930a851e288a523c51142cb488a130d1ae959222930b13b2cee6a4cce2325) (br 146 (k 7 8 13 0x27cd3232305ce4f9d4969062152da191169942871e242a5a508c173d3421d4d305765cd194ee7e2ecb3226135b18212359d73a0d5c4f977495365a84c2c2e75754d415365b011e2608c1324b727d5b5ce229d8b9a86579af5d9a8509830d1a65750e9dc4692285013c69b331ae69826d835d99860d761329) (k 8 8 14 0x444c114e1bd664db9caf05daccf1c28bba48b9c660285222ab92da49a2738889a37950e666351139c73a232b55c1a353b3d26a22ecbdaaf5180cd48ea324d9ce889119692d1835d16622cbb2cd325254247547133498892968dd50a54d232a73321ed32b6489a3099ac3468a56808e710b014450e1c44db05499495d5e5752eb330febccb45d92f5740480a15491a650de2688f11127895296c466680a1c26d8230693298ea948887f25c9b608d1304a8c44af1ce57c0457c6439c9726d8268db63a42d29264e7345013051109b60cb61a2bc4dc443d92e88b466ab5)))) (br 165 (br 53 (k 7 8 14 0x12b39ca11a650cb4999ae9590173899976446a294dd549176bacb5094ca14a0a0242cd34ce224c9114b4e7a895735e13351358ca564ac86cd6a24ac35c999687f35ea3358090d1a295a1b3511139e02a18b9dd61b5199901544baa86e7948d721e63ca6931d25618f518e8f1968eb4ac659492b475193443893368c350abd16e58c59e3b436397639c3fb1c87d6e66266a3d0420d8e99d465af5) (k 8 9 15 0x5b48350d35232a88b1ae7198890b470d75743fd466b0115fa786bc06a33312268a032919e94d2431e22579ce545111af01968d128612122af39ca125a29f33aec44ea34c4cb444cc0469a850b0d26622e1a43499c465a284d194887a66f13444cda30d42af499a9294a0240418f6d5765b1186a94698d34055e4cc9b2ed0173a2226cbb202af1519595199abb11869292025da66e715195a664cc8da8e4fa32b3d4603118e8c727cbb4344da32419a7114065ab510d2671d1362991641c3c298af41a4434d358da1e29f755cd678ea3225d47869442f55b99c46a208ed9e5233d0fa0d46864ccd32ec835490d23aa39764ccbb31ee75125299a865af5)) (k 8 7 14 0x739ea648d624b01545154254e631ce88942688c7085689d44652b68a530f678b53451139ca164a6c63899124c72d4d23450a2d53546dce0c7a892280c6ea6bb13f929a26393f44492a45010b1cd4a59fa56d173848a231518e48c957a26c4db1c33d47639754212580a2a67cfd1b54c678cf5acad5e830d65a86b348d14290f245ea11564923272031b5b8b533c33d01928cf96a6a5aa2a2f5152d64ea9a3683579110d2889b450a2268c3d36d3))))))) (br 116 (br 90 (k 8 7 14 0x2cc64a6c8cac43ba524a63230616910ee488774d9930107918d4a348c726d223244da45474067e8cc4464919608692453f88d343b93626c4da443bac59226d8f3906918f518889b58a0209a3fa1e3aa02b326c9b89a929366960cb495a86ad89b2cc8313e499664793623c7726ea3a0c9b4fcb2d12c6da2cc8350e324cd2b88a5a5b44d94e41a8692a44a1aa6af95646d53ada764ae5223c4f96629e8f49883559649bb6b4672f5) (br 146 (k 7 7 12 0x15e524af9cc74399194e566912a451d539ca7a889474463a4a5194b53928562c709dabc4da44419473f8887739d112448f588b12bc57c9d1b8081dd36b11362bd631d9cb241dd2675895ccc49ce4c9405360d2b32ac9b465292be47a4e4dd3433eae4dce423d9e59c59d7cafd0e53498eb046054d8c9628889795e558e6b9c7459ac6ba5b499c2c59c64a6a3231d27a4c7582bd) (br 122 (k 8 8 14 0xe699a7e2aca995cf429ca314f54ccd9a63d4453aa36d26651c9129ec7a8c6c638835e9622cc8367859d1e831916251d5b225332b691256b12661568659962c78d85388941b1d7a31cbd8cca51d1434ce3655d434ce3a2a72f4cc99d7c97a666392f0f0ea5586f26ebf1b27b232360f74f8e95b9987548a4d6628f0f1571b48ca394e9115f50556d119f6d12f68cf59a46c810ab8da8553391562dcab46542524a4c3c9e9d487a856223c9b50d4b4dc1cd1e4da874927ea8c6426e92a8c3d9e2dc9993b51d445b8af2acb7a89c4a088967a059b2d) (k 8 9 15 0xa320cb329c919933d1ce95a7b390b395a37110ce9ea3694af487a469488f43d622536d60a2224e539841674f54e1e1cc59d3d07a3a331119e8cb059b2d1228894e12654c4499a9e7a5b467ac65a94859b4438ac67239d3346459ca4948914ce727160c74a491e5256220ca7a88b18ca2249d1146447906538b32ad83514059a1a4baa5a464e23252b1c6a22bc96a56b30e683266a78888cacda22ccc980b367a46511252465824656280e14648c9808c733c6119267a3d62405290fe3bd7c96a4e87a6c4a61e8f60d2495a663994e80cf63a85079164912244b8d2558ab4995f39808912a5012669f916a7344a48b32dd4bbccae222be54aae9ba7333222a48939ccf493a7b013249996e54922123498089b589a2872864469e4dda215f5f9c8a7272d19e93d80aac4da6626d0155b0424c87a6c8f60ca63aa5)))) (br 104 (br 102 (br 94 (k 7 7 11 0x50ce248ccc41d34a7895ccf23513220e333a8cf442e564ae660c21c723338e92f4ac2ace251d0669c3c3b90e4bcce7b1114921e95cf62243e32851325cce21c67a524a7a928ecf62221459a22592449906e48aa224d0a718cd149982ce570f257339e947302a4cce8af5) (br 96 (k 5 6 7 0x2030f203114244de02a48e31d0811d461498931cf1d38aac49a028890155899aae3aa5) (br 89 (k 8 8 13 0x1c49da5e9b94929f2f293374e67a4054999d14418388b34580a944d49aa9b4929b37998891918ea32719e90f26711475d64451d2725b539a2a228d893d263aa5809dc4dca225d562ace22ad4a328811c4ab145060c22e97c2ea0c77236559c4654888dce4388c28da3aa5808973aa4c8ca92a890fc29494468aa6899c4493c25230e61850941a6ea0a930f29254612292974ce232b9e91b445192565ce4e8c830d268aa8cf54d80a144e6462148398eafce63620cadabe57e7b39878831073d13341a4e22f5) (k 7 7 15 0x512728ec049303884b4c9de3a4d63649b4c474f63d51b4651d4588b91b1cbc90f9e8b6cd4ea46d0b1cc5258e4bcce2250d452873d4ac911cc9a9399eccd1d7391122333474ca39c67529264cca8a731b26a9e8afcd6670f27249a67117a9274748ece42663b3309ccd61e849354f646d913f9e935515494f6671123688bd506ab)))) (br 88 (k 7 7 11 0x13d27b395449ecdd012868092952d244e44b9c5569310e80a6624e129c901528934cc69abe49a67391a6a3ace639273dbac44b6a1254450c45baea29e9c63abd1264d97626c7724d0f12e85a1e164ee4d21f019ca222ac771a697927392f49cc463ab51ae0ea2d4c75dc6ea24ac6bd466a9e9795461e27a978e62ad26a18a1ccca4c3ce3518ea22f5) (br 94 (br 60 (k 5 7 9 0x2a31d0f15461e759224be12d521a4463ab5048a666baec399ae2faac99a4c8ea56a5c36a2f5) (br 67 (k 7 8 16 0x19c6b5d84f18c9f19e219a68f1063197caa1d65f36821a0c5d88318cce48914b252c6c9145d8e647164ca990bb27cd39ea66a49334f5498ea331123a849a62acd31a91d51622750891a8aec7497a334588ad456ea2a490d4c94588bd423c89958919393d28f45888a8cf4188da508bb2cd1632d50d32c8c285) (k 8 7 17 0x515510d321a8eccd0645b5c85853ada446a8d322c770ef332f87720d22b310621287a1a99a9691d1487a32d521e515a68b6baec2f8f51b4891a89999e2217d821ae912a2f538aac52d4528b3d4ccd38e8a4bd49b9d41b4be3bb04d548a4c246a2123330be488e2b6ca44193355ce24345f48d463a0e2306671d88891364a3cad3b29a88abe8eccc26471a4ca495929a4838b653386cbe8a083a8c742acbe710d324c3138a442ec8b19d57419a627ce62f9224bd1d25e99d2622244e3459e8971a65d96449984714285265f452671128b19151a29334ae2248cf5aa4bc4b9274b0630d09f97c4495a96059559c45f20d5713d52ce244cce3a4752b2d74b86d45ea6b))) (br 90 (br 122 (k 7 8 16 0x1334bc8320eb6a6e21ccf5bd434dea69d81dcb3addd56d13699cec4dd1e4e54c86a9f3397841adb2f8da4659c49db46da5e83107378ece49596d8e95b47441859598936989b90669d45376d9c8830ef5b2860c244c36b75113997db50f2928e95a5e4ad230adcce4edb2672f9c92f94d141deb624d064be8b11) (k 8 8 16 0x2172748d1b236930f2a2c648cc443aa323b89b6c9ce5b45f4dd012ae409dce7364512e880a6ce70f677438d912f3bce44d9263ba44f210620d264da570b1063b8d99bc3db6204a588cd4959474652b3652fa292736443d447390e9110ea2c669a08748dd5513665231d2f2962ce5e2ac9b2452f2ce52e728a5293647a52931064488928aaecdc31db4b7a5c774d89bada9b2265e26c97a250ed99c849a6c770934d89133ceedb6096f144c8ace80cd55d2029ba3345101a2abaa588c34286a5ce537b687921e020a5a5a5f6d4041760373498a6a533705959936a190f6d1515b583017386d9128315fa6a8b3726aa2c06231d)) (br 96 (k 8 8 15 0x2646ca22405335583bacd332f0d9285479393726ea195a221569b4ae02db02ed332f2564d92b80b6ccfa292f84a149ca8a4e6164e6028895694a9450d854dca887724d53c2d265e40467d25b61b7334bd394ac97c65014dc3b901359b785075a4ce74a53938db49ba02b6c44ea1dc9b202db10138aad2952c745d89dc3d119993316649c05090bb4eedb11978b328507425116d8c72ed2b0eb4cc6d4d9223b942286971b1764be370914297c669ad5) (br 93 (br 122 (k 8 7 16 0x1274acb3ce495a8a55e93331a631c679a90d93d6c478cf2928e9aa1e9395b99d449998e6b95649a92948d79594721e55d6c8e9574924e4e127274ac93a570fb696354e4651d0d48d294468a156d72da8695649c9ca5aa631cce4cd271da8cf4679499991e244d7499492932b29219eb655927270672ac939390f95db4b19af239e84f98c3aa4c638e648b3c33926aba89e4a4b0a83a1a88a5254e3a474d54d91e56d3d13288d146bab6a999cd541a4687) (k 8 8 12 0xae43d1455a529c8ea41e12a2a4c378ae2accf3391e2e90aa12ae55eda4e6ba0b6c050f2fa2c4426ce2264832ae575d67125f334f66a4f692809012033d0d39e88797d268a26c6797459936478ea7949c74438a8c3e7a49d2f48c18d3349051a4a1e8a21e121cc9112784a6c338ba8310675232cf498aba0f6d20eadc249990941a1c2668343cbc9c90e9988710f0113343d265f450abcbe7210f2fa2cf622d5)) (br 89 (br 122 (k 7 6 12 0x133127274ac9596357e4f4948c87a5691db493a3a49d448eae6ad8853546a97cfe525395453356e1e489755b487aae3b8de994ec48a672912687a762453394d44bb2f2a21a72f1272721e99a5691a5c6a927519e9e42a29393a0e20ca9ac7494bd274ce3a2568ecce22db) (br 106 (k 6 7 11 0x36c9aa3697c3c4d52f87a37012848dc443b86f1dd3615b93c3d116dd145090f2847721f3b21f332765d9795b1432b41db6550c2223399e93b4e5076da9509) (k 8 9 14 0x4044052240666e713626e03110913d8de930eb24ce7a891124d29528770eb3ba64498fe3ba52a59797499a925460226f454045167a544e29bccdce102531743b8d47107199994808e2750ee93a669b0863f956a5499574e5452729ea6f3328b0188b6c67a6e8c855a4ea224e9280901b69893c5755467a4dca8c04ea7919e4c92224511223395290f28e87cdc3b92e544bfa7335aba6f3320e9b9cf2b266515ce1373351d424286f49c9c26f454d66695c45b654d4f15499ab73515b9aa4455a52a52662a89ca4ce748848a4ce74454a4458142d74a9aae938ab53471266da24ce74e5114067a406674526aa6a53099796d2029ed44739269112695a7b092a29c9228489b245265b55d889d483a14f30d))) (k 6 10 9 0x1ce7128b394cd1128294a22f522293a66a1c74849498e93350c9cc9dea791ea8e91d9987b4cc516671d27e99c44444cef541a4687)))))))) (br 80 (br 88 (k 6 8 9 0xbb43c750ee4d8998fecfbe93944692c91296b9761849ccf5930911e4f5114262a0733ac264abd0d746c9ec3db2f5) (br 94 (br 81 (k 8 7 15 0x43d2343448c444351921a39994e257d331cd3721b6d14e879774946623452beaba1642d224f50b399194f6468690b4652bc08afcccbb42c910c2329ce2251c86a46c796893524734a50b0a61a89f3d84c9448873959454b4a388fb69232525b2b88a1e49523246830e6316049690f9ebc632d514d51c7186a462cd0d0c9a4a8b239e9492473d1c491a7b255363315232464b1c96522c69bcce224951121e88cf62af5) (k 8 9 16 0x18921a8c9d469a5725119a3a56d50c4a264a99c449285b985aa0bb2acb730a57112a8b731cd32d232638a751cc2648ab1434668ec748c54958ab2dd474acaa2dcd235522f1256a688f2264b092664589141838a0d8e5b92631c834ac916a899c45eb4b09188a1a436520ca51e1a3bb04859c48696b9ba660e6418eea7c2d33a4c468a51c599ae2261f3d21f196a8a2a12c935c2251942d33419a6245662cc5f1ccd349d1e4a4345bc45ea10648d339288314cdebb25249adc91a664251b95aac9993334a9cd72f21a4367a8aa529193d6394e25a4b5291aa46e2a92c6492a12892524967af533a46c70b2358c2a74192d455094946ba463d50620cd6c755863c8d163c52d45494c3c8a9ac8f698e687)) (br 96 (k 7 7 13 0x48d2b46c99c452d2be36e561de374d1b649d2b446762ccea16e59cac59a971ba6c044992d97c64598774cd36638b72cc6da4e85a669b97c94cf24a599094965243c92c24850ce9b2472b4cc8b202b35590f2ed2b21329a5880accc71368f063ccd013faac18f250ef334d91626c9bcae1ecf6dc3515) (br 100 (k 8 9 12 0x29c91941444a9a234999a8e446025516fc0a828cb3c39e56b68af13629aeca7ba85b4a72db2b9cdd62275152a092f54ccfa4867dd46dd4d470c785a8f6d2db419c8bb1b6cf5361325075418836d8831ad19519194e4a312b31cd6538a31de72875b88348c88d149da46459a448d071926641a4642d3d9cc9552d518e919061a4915390910691679231dc699064888375abc41916a74384f4042aa0319434a08859ec8ca1ce41a4d6418be1acca4db1c9f8ae5398e45a1d4715) (k 8 8 15 0x4f52599a0c20cd63d4836da9d230d23a8be3d51935a8c99a1e4049bc3c53244776983bd34913d813cc79e9014e65f334d92624c9b1ed2b26a3dc3c3da459e24b3343c87885c04d63bb4c4acd63b9ec63a6d0e0dc8c97c8523285a1e43d19809fc2aa04928be48a1ec714e3da1d46b70a39992d3c51b14697ccd0644499bd5254f6721ccdb073226222e9e2a0a724d879794449ec658146c9a9114da4a4467b3980a2a3a89cc55192730f67acc9c9534d4c0c24839593d9489acb49eca5ea8d93946d0f14e21c9ec3d06d50db5386d9c487a15570d10e55c8c1d4652144f4be715589985f94aadea6aa8d8ed9))))) (br 89 (br 102 (br 128 (k 8 8 13 0x25c418df3d514d51aaa29d423c5d52893c6daa4f54d514a53545a4e4ea7714a2a9561693d489a41e62a52abc525336a91d40a149d9264b9494653d429734451b4ac54d579ccb455adac4945626229ccf49ec754a4cd3752493ced2b10a49a92959799dc6487a673d6a8a39519da5a9cdb455e8a62692a0951505496267696c6457a22b68772bf122c4e651cab4ce733d8a9c44bc9cceca8897a2a9b1946daa55d51604a8e244dea2c4b034d2ce59eae54545283499394999a36638a941257494551d46ca4b129ca5a8aced4a2762925467745606328db549ea9a388a4aa33d5344ce7b391c4c71513d2ca94d20b2408e3152955e89) (br 122 (k 7 8 10 0xa714e8c944464a24cc9e94622591069c9354e6368c94746d1988aa455896a148dce6a254429a4614cab96ce62a354ada9345456228110a9e8a4c9d11276a324ea4cce564f4af9269691f4987ac497a32918b78d88b1fd4e22c99af51917a8326a4450f9ea32a72892346c7718c8349a448d893a5697a0e32106c74f6728a89d88367c3d154e68208e67a0c9cc3c41c550289) (k 8 8 18 0xa4aba6a94796cf48ed45150ee1a66a1dcbd8aa445e93588ac41cd4f4ed4924d4129e7587829e1f3d8e90f4ec759690f6793d33e8a4b53d6a87535446d2657b3c9da9249949a7973aecf66a26a910911d52624448cf57b472925252d60949a0c3e2a71126418c243d474ed2b889824ec7113ba2c44679dc934894711f0f474a4cb5621633b48c58cb458a4e2a650a53550225a63c54d5388d529a6161f15a08d514d8ea73151aa29b0f51e2b419e8712f541038af50633e82d517a87c563289))) (br 96 (k 8 8 15 0x13325651692852d493aa295936133578692b55cabd14a296793d25511575268b0d42896a8b0d5a91b4ac9b4eca4c4487d35ab0125259d3b2aea3a9b2d80c948690d8092d25b0192892c05aa464ba71292215761774556e66246322ee4a6514588aae42a5a5169255d49244a4a6d2724e9ba8f2d8a91124f494b449d474de5b150fe3ba44ca64484923153893351c9cc74afcacaf893a73334f8ea651494e51d999c64a1a53b0d23553277147a29535354757e4a515ab2b28e1bd2e3ba6c4de3a8aa4451eda4d9226aa3a25739929c602db1763a922136bb272752724e6671d3885dc549124b1d8c91115638a53334dd2d5248ec5602b1) (br 88 (k 5 7 10 0x94c743ba44bb0b248b3c46c398ef338ea1248af44963a123255ec650122a4752b4661ef5) (br 94 (k 7 7 11 0x1254750d24a6aa241e30f8c9158e9c44ad1da8bd4928ea7aa449e93d6a8d53c91d7a8f58c83b95e8921a355122665f29cb57a9e622435250d292a32d51516a9e4e24342cbd5232f2327a8f5196227885920d2224448c34e2a3) (br 90 (k 7 8 14 0x14f2650f47494c35112232504dce493d461a29c6793283969334e52d8a848a0c894e63a92a22db10288a8c20d458892f1463cd44a2c4632d52228ea7220cbb518898cbc49dada888792666a929515754701) (br 122 (k 6 9 11 0x974ad4736d4525e2776d9eab70f4644f9763a8539469792f28d068987a3628e33512766d94667a042053d5f6928c89f43d124ed3d3035f51d1928f2fa297552499caca3db444a8f3d9ca3711) (k 8 9 14 0x9d98f2d55d15b68bbae9e427e66db28e95947516672f0d23b869a68bb849b65186928e2a276a8cbd158886941c9ba671113e5d88f18c81444bb34a8c106a75d93b99cbccf9287721e8ad145765aa522a878cfa89a44d90f4e547af94913f519d8aed7d3b544d21a53943d2f1898793f3b52c467a890b2164d2448aa2764ee1f51a28bb51d510bba8e065e2044095497a76919a4164d28951c64528d229d3b2763bd365e1375253934ccc4d9451375d88c95b65343bc551b15793a4a8dd749b13ba8925537026910f1fe2a46f02a53c88ca76892ba348732766916ea544c44308f285518ea1373bb6c4e51b4553d349e49591242a8d3301))))))) (br 83 (br 102 (k 8 10 15 0x2f4791d44c95e610fe4186b145463ca14a89d618e87a0ca39e93b1d49eb55923cc443ba44518ab428a38634ee1f3d9a8832f5aa35d4721ea3d062a4552271083889235493d22a9d9cf23489945795628d3358e7218c752ac38a0d2d31b398da2a20ca38c87722ca331c99933559065b9470f10651a4719a08c71fd2b1570f22a9ece4579565e9533328a8c8ce54a0ca38889ca1e8ac9c18d0655c6d19146b748bd4958c29ca82a485ea0ca38c8710fe1ec83638837594621e772be833d07f3ac91b1d0631c63518772be8238c662a0e26312ca0b64e72f4ca1dc8a8c943e7a6320d4a43d2311b4658e4661e632328aa726c8fe4b53d455196388aa4e8cb1e82830c6a37aa24998790ee7b22c6a8d588916a35b91122d56429151c48a8ea4494a8310a4e62a41a8d5f01) (br 94 (k 8 8 13 0x42c8cb1d7c95c249988530c746ba3a63c645161a23a95cccbf113c486a46514a2d1cbe13e95d44d28e90d4665e7126646d1d46511a8bd49e90a194b535512225ea1b30d27a5589941a24106896a8831356b191069988344bd6221aa831b4652d5e28711d9e8ee888f14463221cc62ac6b454e23ad112132524ab54484385f19c7121d5627a88cccd7517a9e49e8d2308a495fc495f5b60f45888792dac0a4a6ac44b6a7af18c8750ea5f185190ea3250f113c4ca47491a8e88a3b0d0854546586a4a692bce2355eaa3) (br 90 (k 8 8 13 0x5d8631b4614194564c447894547622db1e21b46918c5f88a8c2b94631a9a791764954d14a34a25b61a54621ea2324a5514648a6c74f242db663a245da8e2221d230d122276892bc5151d44c448ebc491438f2204630f4a8964f106334c442cabd4719115a88778e90e4192249c99aa72d49499c74830c641a3a9124b116397651bd4649b2514e721ad91dc47a3a6d4388ed44d93c831a6c4ee4aaf0db1135488b654701) (br 100 (br 128 (k 7 8 14 0x145224a29129b1dcd928ac89b24654dc08bb18cdb06d43a4a6d8ae31a8d126922226d123c9b6518494cca18925753b526669b0ba4f8d68b36c3286d204db15c6344a8cd21ec9b20c2b8d2a357c5436581a68b6a1e228a9411522c9135d1369590e21ea688d164b0d26697a6e4469a4f44f666e710e7718999a6f1113d9992751abe2a28ce74442c8a332d764b1d10e1ec83578db27a4da1e2a5b5253c9b2a5) (k 8 9 14 0x4389b28cd34908f28cd252bc484a8a9f8d69996e97946339531128a46e221845453ba286152c467a354999471153435682889e33d8a93d5146529a813c44de2a4bd37a29155167b118e8c728d3914642e77450db349155186957bc425e7907f3cc54f121d4a1b697d763a1868b1192a24a399e9ea229282ca0451d1ba2c45aa39c36abc812c691a7643a44409ce5784939d22a38ac6433d4d8a8691dc49246d90ba7385d52a4a4d21c754893d4bc4da7a97ccd2349484a8c4f5198aa4b49a089eccd191229f93336e8b252baa2a94872f22c9d6230d)) (k 8 8 14 0x71184cf0c641a4488843cc641bd5226b14a0ce9e9a51127c8344927245117ab6c349320c66944889445197aa8c4893348cd297899a5e58d3395c44ea20ca2c8c41a1e3225f3317448a1c27d2b35951978694bd0f11106858089e98c690da0da9698cd2874494524533267112bea0a8eada730f1232304748cc65d1128388988889a0ace48a1dea20499a570127e95a33111026055d1ac6180a14f50f51a4c68951aec888a922d23349ea48a9a26c8b2459e27a548da3d8ee892450e10e9104334a24f551adc4d887418837aa361a44fb6c41a8c4f52224506519395061e8dbd44f5ea9f859518f54d65a948a3918318654ca8c51ca4a28ab6b947234889acfd3388c358ed9))))) (br 77 (br 96 (k 8 9 16 0x8516e651c45591d42929529295a93318ca527248a1e85a66ab328949392461699aac94a94e32f23a475262edaa3acb53565f191276a8b72143690aab1d6a4a8a38c745254594a76a52d49da2224d0b4cd19a6b565f01065a689118ca52ecb5859435145acee5251d1d35431aee6651496d4e03250915a94a28a2892688a5ab525b15192a5bc9154cd0f47485a8e97a664cd9287a3a4cd56a5a4887c54a4ccc55a94ca4748e85385a94e233cc92a664a3aa3a6749099ce5566527642cafcce7257e565263a71928348ca6725c7721e218da3b92e7124a8a9254b51d4eebab58651c4734baae02db2223b9220da9323a77388b5123158c854d262965a2ae232524a5ac743b87738c5602b1) (br 88 (k 6 7 12 0x49aec48b3c5792688a4a35cbb8ac64245ce8887733d1d246929c84889192c56321251122b1d1332962b2580b248e8594551d8cad4d916af5) (br 90 (k 7 7 15 0x51c51b251d2df4d51431a9a49e762962a949762be72f10c92954528aa688ea8f4d515514b66e92a262248c348e8355255150618d4689889e232523190be34ca29b86334c834dd126c9334ed3726ebace52526e4197745888d3106db48bd4435456491b44449c65aa5449da44a8a24d90ea4391da8b265e2dcaf08731b9c438e72cb654701) (br 108 (k 5 8 7 0x4f4afccd1b26650e1e27b339c838c9d2288c348083aa8a71678949c5eaaf) (br 100 (k 8 8 14 0x19c8a90792b3c4ccce28daa8710f4cc8ea2aa343c048e902153a2a66518a38ea5e8780a14106d551414643a0e7b15031a1d4663a5ea2c951229497c954586a031121a514e6409229791141875222635190d08e31ea64455331a0c31a8d0e4fd2b257532a695ad74552c43cbc18d0ea380b9c39d119ea3224f3d929451498acf6024f52522a92d26662025f5194322a5da8c88a2a868a9abea2c464b3328647545998a2db65e50c8b51c050e2668722a7967adc51933514a2b3c75c551228acf869252a3451d613c5316547151b65195f44451c54a6d7479869d602af) (k 8 9 17 0x2042143493cce379452886f19cea23cc7679c42070242d254f66618c31a1dd61e487638a33c437a049e8879794628d03250673198e713483890683a573d2571918ea2c952f28c4b1bc8aa8a4cd455752f28a97d4e4a18d068788a24afa82514838d8838c84cd3fa49479ea2525889274cc99cb54528e516233d38838c6d2728e9cc94a348bd48a92634d3328d2f24e4e54ca9ccc44a8d1109a8543c04499469ea8a4cc6931c6d19e812164950e2fa8c97a4a18f3d9c899c953d9585f51c45124f51128c6d204cf7a9332132b35c9ebd44ce56cf38867bd5224f43c903330e2888ee9124c8ca2a5748b1ed0e88a8e02b7)))))) (br 68 (k 7 8 13 0x8ca1c3694628d0e1b48728c2e8638ad0e831c65a2a32d25b1948deabb13d404f548cf6455194f48cc04f551adc204a5115699dc8abd56ecd21a8590d548cd9194ad922a3d92b21d46c91153c8d65d8bb398f51cc6b558ab0d69f4181ad063999a99212d53094523af511d7ad2c5bb34e2bd) (br 65 (k 7 10 11 0x15f99bd4919299e93d2670f7ab64439ea40925465aa232f566aa4389011bca9429262452327b0f2a251a47197aaec6cb2496a3a8a94543d3f19a63c8c87cbe324651d7a92d214f5309232330d1519ea331525e91a524cbd4d528e979230d691cfd2f516324bdeb2548848c64a2bd446525435232f12248d197ab34e2bd) (k 8 10 15 0x1266a99ac10e63588ea327a9e52624d193358228a7ab4ccd38af4b11265451948dea5064a24ce24648524e021ac7a8d6715e886b4d8243c4ce5a4253f4a527252324f52b879518aa4af540562bb0877a9261ea80b5576a308b24ca5132cd60894a7b1d4552524647515495a67b0498aa4d6228b2f25e91a668ca4a653347aa4a3d4571e4cd0b23cc9526911ea929a6b10f545525334b149916715e83ca529ec741e50f1522a608915ec347125aa492d2f67a23ab14d687253d48489a669e2608cd324c1808e2244f10e34b335a68b0c92c47185858a530f698c918329919eca5919589ea334c1115494f2715ea4d6e2328722d8e77)))))))))

set_option maxHeartbeats 0 in
private theorem partc1 : ClosedState 238 (0xb0008000000400400000000000000000, 0x48074000000044000000000000000000) :=
  br 85 (br 93 (k 6 8 12 0x19ca310e890b21cd2221d0628c8780ab448a024052d185121846d194f54cc36a0d0ea72849687f3c90eb508333ae4568b7508f2c1) (br 108 (k 8 7 15 0x1395ad430f2d721c438f242a9c3995e418f250c83439b68915e42a841652296a423c8851e54e0f2339650ead0593c912518a336d0243d1b48bd44888787a364ce4243c3f8e6871e43cb5d121fc3f9ea851ccdb508851e29099c8aa5a99a4e731961fcca4b48939a1c7a92d244b2795692d25a88b5cad51b1c6db444b54e4390f273217a93323cf536da2b515a0e64ba6c404d225d3749c9bccc93404e6ad8a88b3cb048da5aa19264b616439ae35d1e25b2b0b224d22655392726b1b2229accc7f0fe930871cc8b9aa46859263f833a83354ad0b4cc8724c7f88a0da2cd) (br 73 (k 8 7 14 0x1110823ca443c9294054e4e50f4450112547602a9339012a636e90a61f8676b87135d064751b47885236969e48b538691fc791c5662729099c1e54eb314e8b266909212ab338ec05d2cd27e809294f50b0911cc6722672253399aa1688ad5d212f1b2824b93946e2222c59a9245c9e3b011094e527338ff0b66b448a9294750d3a4db33a0e4349492780c75a2404e932cfa39c6711d809016db440cc8dca63a46e02e9478e9202db5088b202e921a8e88b8a9154352d476027499c7f080ba4c619db68f5688e90d4764e4e53b47424ab62a80b6c8eba41f86756c1d36c1) (k 8 8 14 0x10b25a8eb5c871ae8f0f64cc8b2f8e61cce246d1eb30cb9c8cb4451d5a91d25e999454ce3a25f454fc9fcce7b1166b446592d4cc4dc54a289b4b6671d43c8e93b4d91e976d8d111199a3d9ac10479069cc456a2b433ad60224496ab48ea5aaac04509224ec85286028eba47912e8ab6d820d217c34a2c794b56701097d1460ccd398890185b459a2cc46cbe33a84438f2ad639fc3ca5a9290e6d9214551165a0223b0142c87748db24a6daa48735d721fc39ad4db3a5a28908a906db1113e882790f2890ce4184131a45ea80880a24f57488b5c93f46d154ec9dce459b2c369154e44e533c2cf4418c69ed14b3110ce4451b41a149c90f6593932e2a8e939273499690f2ceaa4b53d27a67429e448d394fca0a227921e909219f99c9c8e74ee428b9e8cb4e49dc8490a671d80ba59aa7)))) (br 148 (br 108 (k 8 8 16 0x28c9f2444894643a0c1de2a46d22b127e28c874888735c43a0d36194adcfd2d1849153aec439ae4d8969633353b1c4f52d9c9628a91b45427b39555eb211eab1639e27d087a2caf1ae998e64db1c32aeec256d4f4f54b106a72c439b1deaa112314d1615c9f9bc83a2d460de8b1dc854988714c773988724c43a0e29a2d764550b4e4adc8c96aec3ea8c3b89a736393550d4b10e3790715106af2148a9cc48d16428e641d06bb2b622acb39936c75086b98e398ca41a8cb1266938a18d9558abd53d488bb285e2ad10721e722050626ca75dad499865174a18ba8b31d625b65a50c9345542c109343d6221c6bac5ead1) (br 104 (k 6 6 11 0x9b1f4b9244cb2729d8913fba46993943d96b115d126b121c4990f395a897a72a1a969360a8a4bd4b49d45a4c7443c34245d224d434ad6224e7e28f8d08f245d2b510e86a2672f5) (br 116 (k 6 7 8 0x11b2871d484539218088d9dd621269123646d2f3bac64a2c5eab509b5b95d998932bc49a7c4fcac9b8d9430b68792747a4c49abca19372374f51d4349b2e3ac1) (br 96 (k 8 8 15 0x524772ec5d87749c044cc99d261ad72861de1acb1a61c433a6d76b91a632caf28f0fb6a5aa4a66a1126399768794f9994f50d018e8a7a8699cb465d761a43d43aaab421b4b4984993e638c7ae94b3ba0e8a9c5964bc45a4c4352d4594b49b2cfa2672d25b4b4947d2969293396aec8ea4aaaa965b45dd554b96c05362bc91a2c5d9fd5a791762735b2734f4982ee7e9bb2ec25c8bb24cb94ceaa24d0114f49a02cb8e85d9434f069d3d4b5dae45dc974ed3f26edb0126e5c9674ce035596c843693324ca1a66d711658d433bb2e3a34cbb2463ba4c998ee49a025da6c48976276a1a8f394fe02cb9292526ca186f0df1591b2c2987324a8aa44ee9313632cee4850f45891a2d8e1cc7750d3380cb55ab1) (k 8 8 14 0x2247d0a16b8892858e224af2924e56d49a85772514e1dcb31cd1d35c9a4986b935422873b92ab418e9b067659f4f22ccc72ec5db2c9da7ea70faa922642196a72aa89408772ec90acc4393f63a9d222bc8729c77244bb17653b1d622c5e2b514214ea143aaa21e021ea3d54240e050136843c056a494811664391301548852045864aa1848a1a14638bb369c453a862a2ec569768ed843d97596d555b16b5d6ab231123d499cb5768eacc5053f1174f2cd8e1eb414fe0e504834fd2f438b52a512cb0f53f93b2252d8791528253d4b8d952f529ea5aab2d5d8bb32d2d4dcb0d2e3ad3908f5605012b46d2665d8bb368e24945dbd50a1955b150999971d0a6bb404ad1768ea5a599c50a3692d69c848e976568aec752569c2562b9))))) (br 157 (br 138 (br 102 (k 7 9 10 0x51d430774cd2651b5c4b521b6877aaa9c90a5a4b587aaacc2a665b6921554488916594f89389ab3d1629988f22cb52aec150d974f09358a8228c7f80943267014e6aa48415e33e26022c592711ae80b567a89) (br 158 (k 8 8 17 0x10115780ab456a8456ac4589115260229d6724d5750cd429ca324cdb48885509634315a50949589751430f9093321eaaab74349e8288b1c9988948c4d94f33568496a635e669b312cab22908bcb226336e66a70ee53abcbcc8ca30af888538fead286436d1aed3b7899c9c4595e519132118eb113322d3e57a841428b58b2dd614638ab4c8ae6a2a9c29d43791ae53ab6112a79383c8c753dd64b41a194934256c8436516518ad28ca757933a4e255580b244cd4226cf25241428b53a4487a5a54d5f99c44928d756e8693d058e27ca113e44a8279282ad40566d5) (br 144 (k 8 8 13 0xe649a8557142c70a78797956ae42b6adab973011a6ab8b398ec116a6396669bd6b62ccd3a7899996f519259d0ba98a7afc96eb390cb568cb27cd31264dd5b57f1ac10fec9928a7dd5eb4109f2458229ca1648852dac92da57d36c180d144f957459465782c946d9638790e6af22ca3116519fcb129d921fcb11c4936097534c47ac459a46a7196ad30572bc865ae458926c10b3e25125388b28c8975b264b5d) (br 88 (k 7 8 13 0x11651982ad1464db24d7172608eb6492224c698b96bcb6235518e64db46b94f3688f2bc8b35cad26d821163fc94a7a1533266c919645936c1aac042ccad80cd4539921c582126c11924d926a732eaa0caad09b24d5a7113650b264a22c6ba669b136ad80ce4225261af11494c1183393e8c18095f2eb27ae863b5c4db2431daeb90fe60c06db491275d4b95b692f5) (k 8 8 17 0xc72d4b91122e61639b2caf1ea8085c8f3014d4f55a891112b565a9c3d56a2d5722e4b553a6c5a8fed318e5a99626d821fd922ceaf24ca721ea29539b92e3b87349a669b2ce022d4850b34fd0442c047f5c8b32bc5997257a0432cb931d3e27c92a6caf64a1f5d1aa648c72d4c992d14c687f5ca4b4128355283394051224c8114ec73046c9823071a304d980cb4266aba4d8248d54ad8a7928abcb496b1e864964f412ea60a0250d2daa8c9304c7182d9b6ce41e5798098e5ccd55a2b49cad49689f2247f5cd05eadb16a639666b8b5272a4aaab31670135d121e280ad53613eb57a8d926a57b2c3c512c9085789fc64c055aa3))))) (br 128 (br 144 (k 7 8 13 0x8b137ad93fa995b54ca755edac916f55eda2e5674df1ac118d5b583392ae539b256b1a15a8b5ccd4184a329ca95b59255ca126ea9a6d83450795697224d4b2cf5321657d5d822e6a99374db068b2d1b229ca313656a14184a72a6e74564cf4b996d59ec254d4e06b614e438ae76d598e92db4531229cc4acd161ff2a4dc970b3c1e656da2d867a4f4146b13898255d6653db65acd) (k 8 8 15 0x2be6dacc95ac6cd1b64ad9ac12c6608c149d2b66c2c2bec214eb32bcb3897c3b06db1115bb6a8226cb917235cb926d836d88d54538a728cb366832db36dab8b3112a7366c6a590b998b329c6aa2466b664e16d57daa88acc95a22afa2cf428c5ab467259cd1a28a726d6116658b44b993cd4659335392b9c8d7165398789328c878a39eb2c99a9e22126a7077b394f11578a29674ae8e51eae24d4729e1f6d273275994f272a1a8a8928a16653966da1dc24d0a24e72a785a22cd5a96d116aaa8acb2849b0a135c9bb6c3c32d9b4349c959370b608c15c8792e4a58db87af2c156cb44d8b199aaa204910b0cbc4da8d6a28c32946cb54b24c1a28d74cc44d0432cdab136c55cd726cad555626db065a30460ba67325)) (br 133 (k 8 7 16 0x14290962d929c50962cb296c10f14851622c855891265ae4569461f54358545123332ba57667215382c35d909e5125883bac52116290b25d22b493136659e45753e65936e925a63922b16094148464c24c12a4d332c6988f65ac469952895cc9458aaa306722c64214e6995e51c84b1448c9031a25924fc44910ee64ac49593e4db0490cd5d232cd35542ccb4895c89326cb94ada2b51a22d54e4d8e669949514568895ccb69624c5cb4c4296a45926a797844aa4549432d9e848ab546d516124d4e6592b908890c6a192645a9dd232c6ba4da2cd) (br 108 (k 7 7 13 0x34453a46f527aa182854ec733453ab44d926c14e64f2d15a554c19693d4b4d166c242d4cb7a8d19e829ec33d18f4919b2b9a85b672a1142c127a4bcdb6599a60a674196c3c8795e499965095729cc7305355695b55ca727ab094e5d6b6c77ac842a512335a311) (br 153 (k 8 6 14 0x6896229ccd2c6fe586af350932cd625c85993f6bac53d9ac9426cc72ccad588ad9a8d1304c758d571d2689835d33672a094b3368a514cd9ec9c598d7929754e5ea7497249468ad4cd4f44889b137536ba5a19a4db5e7a4e54759ac5a62d4e9344d73347499aa7049a9d222e52d6bac46bcf66a4f4f52e428d7f51cc764860a6ca36bc94908c9354d7aea72a299a15e4899ac935e7aa7afc44668d330692aa85a9a269ce5ea3366a18e6b88953b34a99e9414f65b0f) (k 8 9 14 0x2d54332c24d6a5c9920712164a9aa5a50ae450aaaa2b2612db26a49672e91d2cd21e958b92b4569830f9692d7a8f11a644aa4789829309b4adaf2d1527888b2a4932ce722c6d71aec10d760ce65b070b33055a50c4598e54d7454abb3964c264ab112748d211272cd4324e125852b90a259a4b4cd24e8795a916a90f2c2939222868666c24baac2b699a91c85923349b952a1cac66c9d234944499231d91065d0d747d2a64b090e32d2c2958459ccc72a4cd64c85633d)))))) (br 67 (br 93 (br 92 (k 8 7 15 0x15242cb42d65a84953112127112b09b33953338e9332db1d48d0b1a6ab98e85a462b6664d96bc450473d4d4f8da7e698b52a553969062155385891906f513f65c94a9adc844bd1d889256a92f52c97c9485cb5e21fc919213c4979e2493199d6a4fd2f5050d24ab0a431d39c9292588a42a09072d3d5528915f9f92749492a5b5325a83a09252b5e24cd3f49e431508b0ca4d9b44d9c438a165ab114b54d575562254e4aa089b5050a54c8890b35505338a92d25a895a889548ad25f1b15a42cb64301) (br 86 (k 7 8 11 0x32c53a5a4b48e7925e2c8ce96a248325a134593787f3292d194e6b10fe7aa444589e98c31cb4f21fd414b513010e620c3ccb5b2f110678879023c9e7a97a248da5e8b80844bc4a09c65a1c441a45ead5) (br 77 (k 8 7 16 0x42483338df1125a8a92f929464cd256393ef1097a7a8aa4b11449e2790248866327de213e31a25153c8da7122a8510d4948d985123892127c8b978634288354dcec92222369798c54cc72d39d12b5116368e2b108a8c3490c267319460c44fcce6341b64389216c96a1c562f5085a2a5e9ca4296897a15b2365ae15f9faa7454e49fd244289388a6731b652d9985aa42c90ce368c6d9418c3a5a6b9b2630d96bcfd4701) (k 8 9 15 0x3c54545485cb52f28c18cf14492244419c5b96a24f554a0cb10da19cc67a8c722a9698ca32228340512d906d24259243016493d122f56c88da46f5031aa6a0c6d2f90a3a8ab24909ea5151d42e0263ad463a5a378e6b14490d4048da471538b2c364b23286cbac555536ccb64636516224242f56ccb41c52222553979272669e8da71969276c88db652d7ab548896a9088dadb2f6a84fd1b4bd22650ba896cc04c6404d548444cbc9ecb44b512d93d43d5b323218d925a6c96c7125a7a96a22a90c05923d5b26d21a4251216c918086d2d65a3552d0ca44c05b20e32d7a98d06a7)))) (br 83 (br 65 (k 6 8 10 0xda6c9154b4f55c8631dcf50ef2d44ad4285012b4f55b8e9404f55a9922de12910ee45521364da224858892dc059aaf) (k 8 8 17 0xa9cb53f20264abc2c8ca389927713e3081f50154cb616ceec93c8b942a6c66972516be3f886a56af9393f4b49fa2a968b280ae686164af272389dce9061809154764e3c8fe891d26aad42ca36968eeb72e48a921243614e64a9ea1a24a88c050d1dcb52c29ea1a6da28fe404d90da7793b24f62d4b90795ab2536334c925a809e2b925e66b65164308ab250d3a4b2859ae57cee4f8d93351d4ac84a42369093bb242e67ed73d8a2a424f62ac93344893e6499a1f45d1947f4b55a7ab65164b52b22cd90da364ee515414851536516c9115909b25cab487232422673d486024bd011154f53f4be42486028b22a91658a2ccd152aa26e8b0127c3c92748512d94b488a868ea1a8a94580a421847acb3d474a027aa456a36d2140484a2a80a4258667111e28a8f14562290a028b3d48a8fe4fa5a7aad57263)) (br 88 (k 8 8 15 0xd106d9c8852023bc5542af0abcb6461b4fe34485c8d2ed7246165721f53f11252616a7cb5aec719a5c868c8c8a9ea92884c964677639014555e8b08b648571ea4d639cc759b23b88ecf50197a0e6b87922a88b6491a390129f2d237472032f3992fa18c7272d714cab915a791bad95ba1a2c908d950ceb4867aadd7e4631c3b8799ca5ad72453f18eb1a5a9f9214febe7b14c4552d569227385b2c369161b25931d5a133639f47aab4476227a952891ea7127f016b92f4fc8a9172322a2b65a20256cb52157e7ea18892b4af95b3f9193f2b65f0b65a8c4b512454cd22b2d24596509720b665ae4da444cb2d5271971d68889549213442f86d45596b92428aa8516d30b568901365151b22fa028b6488b2d4a14b5a6404d91b4d11dc68c2dae9b) (br 108 (k 7 8 14 0x2669b22a4d906a13c45062b010d1246b66b83c65a8da42674db1c8d880c6c53d5796a7a8088b28e5f210a1a8647152b8a110a3c8e651c8497a7ea994280cb616cb1eaa911b4465e55e4625a9aa8c3b8a356c8d2f858b6a72a10831cc8b5b5427894180ab5924bc8590b80a259aaf0ee45485cb512242969e4894d923273217a84cc3923e6a88a7d2332c7aa25a2b5) (k 8 8 17 0xcb142659cc73996a3196419274cd3e75abc518eeb715e90b34a19473193f39d9218d0627296c452165ad491ab66b9964449fc852d5aae4284d326c8328d6e749a21e4c74b59a65874b355e41c8332ce93c4ae8ee65b456a09f20e5aa95c851b1cb932d5b0b08895aa4a82af15a26755909e5926a8d55b9a20e242ce6155064748328d0b2cabd9a5c89793fafa16cb15f42d96770ce65888d15278eb456a174d72e5521114f911475a29b1122868942d1e369a2cb2a497899c5499c85424bd0b66abc5191646d424d9454749b10a66a2da2b730c04648b7449d216a89688c75087aadcd1324239cc73a8d5a25cb3a2250912d711650a7c78ab43186735d8e2b5164f93318c7aa7db7155c824516318e69f10a548b9172d745adc738896b92156a8e027f))))) (br 49 (br 175 (br 108 (k 8 7 16 0x568f54254e224c229e2222449d338a927a2a9c99b5e02bb1ea49d33a0a22c732cd11161f50f10f53a2d8e404895d92b5a982224c77ac84638891212d73d4d9af015d891a67555b4f1283012662e8b5a673d56aec489334f49eaeca0a7a89908faf51eab55385393d90bd5967926e419e227b158090122ad56089ab456a22cb55394352490a2c7f1552733d999154264e90a9d8e3d596db1215696aa49351123e91f2144596a313d65893a664ce833d21e9ca67215389ca435511b99a4f4532e024d5a2cd) (br 83 (k 8 9 15 0x4cd0121a38a4438a8a3ec242263a3e87d84a2a79166458831c522d50f23e93731b3f2eaaecce4a5a8bac755d4950b267155cc844856ae91339e93d9ca8a4e56a0f33d74b348090d488a9c752349491d85153c93f4adaa4946492278c9cb36d972749152129fcf48a9279ed04e91639393947656246370166d24494f22d5b60ca56cf4a2a7b0190888a429a9212433580ad5d22250b0cea19224593f3a4919193f22e433d23a4fd3d90c059acb0894548e9554493f8ac849cba56a23a36c846dc55724f5aaf5) (k 8 7 15 0x166c71a64e4776dad41dd667902cd256641b34349ea569ae63a8c31c36d0656b548e9b6b914941b35661aa6690a7aaccad519fc2d5363349b2b5470b0e92d52192b2c9f9d29ea3a4fe42287478d91d49521458cb27a4f63a4f5390fe8593a56cd2563fb6c449498eaaa9cba45551d28e8ecac3b83b8ff498aa3a42c9d9a659e4938894ae8e9992574a431b5993d166db484894dc0430a026a90a2a566094852a495a25ae56844a032548d967a8b9185b0a6a8a895ac3334fc83a6cb392a7b1111b809124fd0b5c8c75a982cb18e8aa7a2248aae4ad3fbd6423546aa6c9ea2a425154864a2d5ea6ba247aab4889ea839ae609667113645485599256bc0445b2cf244444c54b526c44b5cad1c45ab2d46bb))) (br 108 (k 8 7 15 0xdb28c79454cd2128a95d5552d54e4288cf46d9525a9f42227914344a3c4851544a8c4468a908f21b65a9aa9c9aa429692d51a6d6a19ca594bb5a6cd70ca449353ca9d77010459e65a4b64297896a16db4d9aec1196137a5cbc8da5ebad4eda1e5379a9274cc3c993378a85dc551b4b48a8a732e7a969e48a8a396a248ab26024b5e228c7920c6dc548acf49ec052216d9bc846dce4485014e4d2555013ccb582ad1b629c8f9aa2a28d4b15b534d4a90833f82265b5353aeca5aae1fea6c79090f35c4790651ad50220c6a91b9ca9c8aa72ad48bd47aa7a26cf56d849cd52f48d9ad1) (br 128 (br 150 (k 6 9 11 0xabc84db13e478db52d571dc672a6ab91e42ab5261e44ba66db1b6934d90b2e43ca66ad26d76c114650d6d4788b23d0b6083ca563bdb41e6929cc9c85599332d54ecd) (k 8 9 17 0x1574786da3eab1d1274d9965688f26dd26dc9429d226496a35c9722d46214d5325b626c6555c33aeccb29285996db60d1428f1b928a72b449d365995a7929e8d91ba283b9e6aeb56a8b3236b56887d1dc12f114d9e4db15a17c6749cad498cb2b53e52cee2aa9ba8f114d91e6dc3426db72560ce449d8229e162daa1b2e362ccc11164794f1b23660cce2255cc114365c6eaa28eb6947b189ccad3388ace7a46c8b25ca329cb316653cac60ac6aaccca1cf452545599455254f278eb341e6669384daed9232428eaaccd36c12e5b626cb514993a6eb32b48b1365d95ac95182268f1b4ccb32aea2963a4c9d9b150892cd9a52d824d460cbca296da9c6ca2945a9a6a9ea9d964753d2e445976c93345db06af21)) (br 138 (k 7 8 13 0x9ecd55349c489b64b51151b1c0d73ca26222b522494f1444892b49b51aeca3a462ed366585da8c9b2461a32c9398e812ab1112769c848da45eab51e288899947110cecb5d89bc9642484cb56b2447922338ee23a9c9c5364dd3311f474e55a3f8cb2da919554966655e6ead90b04938cb20e7a90b34609d69aa6e19c33b1c3394999a8655e6a969217a9fdb6b9) (br 133 (k 8 7 13 0x2d4cb15ac125a4b582636122b5e2b9344958a5de4a5b055a26ccb3264b211a22e4868ad5c96b2d32d4edb1a2444cb92982e9136539965864649cb0c8e1a4855a1c485176a91762228b5395a916a9d2669a33d0fa388c118e6b9c4814d8db266a4b2488a1ab553925484c16599a23da261097abb0d15284a433d16a90d14b1a7a28cc9a2c962244469bc45392763c24d11e2b9a496148596514a70794d946c70f251ab451ad420d6aa4ae65a4852d13d65a8d9a89) (k 8 7 17 0xf13a420c8f22289698e98db44889a21226166accad1ae6895a4b44fc964223a9b2b5b67491d28b0d19a8f1f44f8ce6da6cc2c117228648a4e92975245eb393c5451270917278cb5b6445351133974884a8a89668b9139355eaa4b6c88ba4aa9932111d6da432d1d2cd99a9c6b883182ad3394e14e71308a924aa49aef1448f51e2969ea712929286aa134929d25889961fdea9692525b4978a24f2474a7bd47acb45cd5420e7f5cb4caa95792b245565a26e4ac1908a4c9cc71c49b112d72b492b2d46bb049d254e658a7908a724e88a45aa1113ca9dd23a55a48c48c74cb4851164925224a724a419254d88334d1253c443c9c41954e56a44a2a2290911425215390f225254849ca432365b2576335a33d)))))) (br 81 (k 6 7 11 0x334b731c41b5c56888a24f52b5667f0cd598b74d95a4cd8e0fa56a4a7a9fc3e9edaeb12668a8de638c7598835687f20daebb1761fc836b88b20d5ad923a35e1e4fe4251cd74fd235d9b2cb) (br 116 (k 7 8 13 0x7722c99a4b2111691222b50b35ab2c9093f4cc4fcb34ce4339242cb243239e94127a338ff2144b3429c538a79fc864a8e8a715f332669ec95922cccb1162255e29d972144415f33539964acaa95557ccca3a931b59c759b0107729d962bc77548d10eecb0f63ba6d6ab115e65936c1) (br 102 (k 8 10 14 0x4553d9faa69cd147f1392c8ba2456a57a0c8895ea1a2c54899c754ed714e29e428eb2c9e8af58e8a1fc53abe428794555488cf44467b3914eaf9990f2233948490c76562c33951caaccd2b8dacc27b23266c71dc2be021fcee835391d46ca70c79ec8d964cd3d27b3921f2b48c4e523a4c5451d23a4c6c5ed3313d516671d2432b80830c06361399ea46a72fac0cde2aaf59a2459a6e95a4e4ad1b2148ba3859c3d273f9ae0f69fcde6646c93a368b2564ce36b323acb809b2d1) (br 88 (k 7 9 14 0x13f26c5ab445d936d72425d95ecb18e45501538a76c8d74d86ca2d97430590eec9538b53053610156901509fc60880b5cde9b5dccc508911b490c750f3b88ea2a93ab4d12854763901284808a614d428b5d88b4d91b4ad374cc8eb2d5e730cb4588b5b86588139a855e41d36d3236999962ed1526f1d24287a2a4866eb9699a2b3) (br 60 (k 7 8 11 0x40516af2dc4591d49481354a6bb202698f6d71ea5a98235cc73891d4d4266bb64cf521808d7266c744860d24999af016ca6c4591b0eea9a6a9ec860226b1b1769ac8db2cb27a22e4648d124f47b1023b8f7230cb909f5ea32cd94543dccc6c92215b1590c8d923d51d4056aa7) (k 8 9 15 0xc707f40566699166108b30a14538ad285161cd8e91112a9116638c74d9964484ae224ad22834cd4e2a6022bca0a3abb28648a9c54c0484caed631c852a646c91234195a1b5421cd01285161426d25699a46c91dc8a8a191a2d4e2a48b1cc54c8b8ad0511579231fc730a191a228b63996d91b2d11ea8e8a95d8f52cc9b34e2a26ccb44844a46b9a66a72b49595746d2b5da663dc944fc8b495766384298e45a4abb4d89b2bd5a4cc449432353c55925549fd04226832527e93a46a5cd493a6a9b8539f9a7155c845cfc44a8a2be6e8d925958e60aa5aa3b611375599b2602284cb4e4ad15b3326d1d172569771515a5088b5b95e4d92565c0582116ad22499ada80916a70b22b5422b54e4e5125b54522e02bb15ec10ad458bb4cd4ec714eb5107418fe5390f6587363bd5b321))))))))))

end Central238

open Central238

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro c hc h70 hd ha
  obtain ⟨h114, h123, hne, hw⟩ := hc
  have h110 : c 110 = false := hw 0 (by decide)
  have h127 : c 127 = true := by
    have h : c 110 ≠ c 127 := hne 0 (by decide)
    rw [h110] at h
    cases hx : c 127 <;> simp_all only
  have h111 : c 111 = true := hw 1 (by decide)
  have h126 : c 126 = false := by
    have h : c 111 ≠ c 126 := hne 1 (by decide)
    rw [h111] at h
    cases hx : c 126 <;> simp_all only
  have h112 : c 112 = false := hw 2 (by decide)
  have h125 : c 125 = true := by
    have h : c 112 ≠ c 125 := hne 2 (by decide)
    rw [h112] at h
    cases hx : c 125 <;> simp_all only
  have h113 : c 113 = false := hw 3 (by decide)
  have h124 : c 124 = true := by
    have h : c 113 ≠ c 124 := hne 3 (by decide)
    rw [h113] at h
    cases hx : c 124 <;> simp_all only
  rcases hd with h74 | ⟨h74, h78⟩ | ⟨h74, h78, h82⟩
  · apply parta3 c
    · rintro ⟨b, a, d, hd, hlt, h⟩
      have had : a < 238 ∧ d < 238 := by split at hlt <;> omega
      apply ha b ⟨a, had.1⟩ ⟨d, had.2⟩ hd hlt
      intro t ht
      exact h ⟨t, by split at ht <;> omega⟩ ht
    · exact (fact_lor0 (single_fact h111) (fact_lor0 (single_fact h124) (fact_lor0 (single_fact h125) (fact_lor0 (single_fact h127) (fact_lor0 (single_fact h70) (single_fact h74))))))
    · exact (fact_lor0 (single_fact h110) (fact_lor0 (single_fact h112) (fact_lor0 (single_fact h113) (fact_lor0 (single_fact h114) (fact_lor0 (single_fact h123) (single_fact h126))))))
  · apply partb1 c
    · rintro ⟨b, a, d, hd, hlt, h⟩
      have had : a < 238 ∧ d < 238 := by split at hlt <;> omega
      apply ha b ⟨a, had.1⟩ ⟨d, had.2⟩ hd hlt
      intro t ht
      exact h ⟨t, by split at ht <;> omega⟩ ht
    · exact (fact_lor0 (single_fact h111) (fact_lor0 (single_fact h124) (fact_lor0 (single_fact h125) (fact_lor0 (single_fact h127) (fact_lor0 (single_fact h70) (single_fact h78))))))
    · exact (fact_lor0 (single_fact h110) (fact_lor0 (single_fact h112) (fact_lor0 (single_fact h113) (fact_lor0 (single_fact h114) (fact_lor0 (single_fact h123) (fact_lor0 (single_fact h126) (single_fact h74)))))))
  · apply partc1 c
    · rintro ⟨b, a, d, hd, hlt, h⟩
      have had : a < 238 ∧ d < 238 := by split at hlt <;> omega
      apply ha b ⟨a, had.1⟩ ⟨d, had.2⟩ hd hlt
      intro t ht
      exact h ⟨t, by split at ht <;> omega⟩ ht
    · exact (fact_lor0 (single_fact h111) (fact_lor0 (single_fact h124) (fact_lor0 (single_fact h125) (fact_lor0 (single_fact h127) (fact_lor0 (single_fact h70) (single_fact h82))))))
    · exact (fact_lor0 (single_fact h110) (fact_lor0 (single_fact h112) (fact_lor0 (single_fact h113) (fact_lor0 (single_fact h114) (fact_lor0 (single_fact h123) (fact_lor0 (single_fact h126) (fact_lor0 (single_fact h74) (single_fact h78))))))))
