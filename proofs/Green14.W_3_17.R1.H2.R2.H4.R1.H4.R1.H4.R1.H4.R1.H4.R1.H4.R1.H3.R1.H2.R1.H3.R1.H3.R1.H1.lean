import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1

namespace Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1

private def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b
private def Bit (m i : Nat) : Prop := m.testBit i = true
private theorem bit_or {a b i} : Bit (Nat.lor a b) i ↔ Bit a i ∨ Bit b i := by
  change (a ||| b).testBit i = true ↔ _; simp only [Bit, Nat.testBit_or, Bool.or_eq_true]
private theorem bit_and {a b i} : Bit (Nat.land a b) i ↔ Bit a i ∧ Bit b i := by
  change (a &&& b).testBit i = true ↔ _; simp only [Bit, Nat.testBit_and, Bool.and_eq_true]
private theorem bit_down {a k i} : Bit (Nat.shiftRight a k) i ↔ Bit a (i + k) := by
  change (a >>> k).testBit i = true ↔ _; simp only [Bit, Nat.testBit_shiftRight, Nat.add_comm]
private theorem bit_up {a k i} : Bit (Nat.shiftLeft a k) i ↔ k ≤ i ∧ Bit a (i - k) := by
  change (a <<< k).testBit i = true ↔ _
  simp only [Bit, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
private theorem shl_eq (a b : Nat) : Nat.shiftLeft a b = a * 2 ^ b := Nat.shiftLeft_eq a b
private theorem shr_eq (a b : Nat) : Nat.shiftRight a b = a / 2 ^ b := Nat.shiftRight_eq_div_pow a b
private theorem shr_shr_eq (v a b : Nat) : Nat.shiftRight (Nat.shiftRight v a) b = Nat.shiftRight v (a + b) := by
  rw [shr_eq, shr_eq, shr_eq, Nat.div_div_eq_div_mul, ← Nat.pow_add]
private theorem testBit_xor' (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i != b.testBit i) := by
  change (a ^^^ b).testBit i = _; rw [Nat.testBit_xor]
private theorem bit_zero_false {i : Nat} : ¬ Bit 0 i := by
  simp only [Bit, Nat.zero_testBit, Bool.false_eq_true, not_false_eq_true]
private def low (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
private theorem low_mul_eq (k m : Nat) : low k * m = m * 2 ^ k - m := by
  change ((1 <<< k) - 1) * m = _; rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.sub_mul, Nat.one_mul, Nat.mul_comm]
private theorem low_lt_pow2 (k : Nat) : low k < 2 ^ k := by
  change (1 <<< k) - 1 < 2 ^ k; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.sub_lt (Nat.two_pow_pos k) (by decide)
private theorem bit_low {n i} : Bit (low n) i ↔ i < n := by
  change ((1 <<< n) - 1).testBit i = true ↔ _
  simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
private def joinBits (k a b : Nat) : Nat :=
  Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)
private theorem join_lo {k a b i} (hi : i < k) : Bit (joinBits k a b) i ↔ Bit a i := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit a i
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
  simp only [hi, hnot, and_true, false_and, or_false]
private theorem join_hi {k a b i} (hi : k ≤ i) : Bit (joinBits k a b) i ↔ Bit b (i - k) := by
  change Bit (Nat.lor (Nat.land a (low k)) (Nat.shiftLeft b k)) i ↔ Bit b (i - k)
  rw [bit_or, bit_and, bit_low, bit_up]
  have hnot : ¬ i < k := Nat.not_lt_of_ge hi
  simp only [hi, hnot, and_false, true_and, false_or]
private def tiles : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := tiles n m
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 280 n))
private theorem tiles_shift_eq (n : Nat) : Nat.shiftLeft 280 n = 280 * 2 ^ n := by
  change 280 <<< n = 280 * 2 ^ n; rw [Nat.shiftLeft_eq]
private theorem tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 280) : tiles n m < 2 ^ (280 * 2 ^ n) := by
  induction n with
  | zero => simpa only [tiles, Nat.pow_zero, Nat.mul_one] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (280 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact Nat.lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by rw [Nat.pow_succ]; omega))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 280 * (2 ^ n * 2) = 280 * 2 ^ n + 280 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
private theorem tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 280) (hj : j < 2 ^ n) (hx : x < 280) :
    Bit (tiles n m) (280 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by rw [Nat.pow_zero] at hj; omega
    subst this; simp only [tiles, Nat.mul_zero, Nat.zero_add]
  | succ n ih =>
    rw [tiles, tiles_shift_eq, bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 280 * j + x < 280 * 2 ^ n := by omega
      simp only [Nat.not_le_of_gt hlt, false_and, or_false, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 280 * 2 ^ n ≤ 280 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (280 * j + x) := by
        have hbound := Nat.lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp only [Bit, Nat.testBit_lt_two_pow hbound, Bool.false_eq_true, not_false_eq_true]
      simp only [hzero, false_or, hle, true_and]
      rw [show 280 * j + x - 280 * 2 ^ n = 280 * (j - 2 ^ n) + x by omega]
      exact ih hh
private theorem pow2_le_pow2 (a b : Nat) (h : a ≤ b) : 2 ^ a ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) h
private theorem pow2_lt_pow2 (a b : Nat) (h : a < b) : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by decide) h
private theorem one_lt_pow2 (n : Nat) (h : n ≠ 0) : 1 < 2 ^ n := Nat.one_lt_two_pow h
private theorem low_lt_280 {N : Nat} (hN : N ≤ 279) : low N < 2 ^ 280 := by
  change (1 <<< N) - 1 < 2 ^ 280
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.lt_of_le_of_lt (pow2_le_pow2 N 279 hN) (pow2_lt_pow2 279 280 (by decide)))
private theorem one_lt_280 : (1 : Nat) < 2 ^ 280 := one_lt_pow2 280 (by decide)
private theorem shl1_lt_280 {k : Nat} (hk : k < 280) : Nat.shiftLeft 1 k < 2 ^ 280 := by
  rw [shl_eq, Nat.one_mul]; exact pow2_lt_pow2 k 280 hk
private theorem or_eq_add_of_lt {a b k : Nat} (ha : a < 2 ^ k) : (a ||| (b * 2 ^ k)) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_or, Nat.add_comm a (b * 2 ^ k), Nat.mul_comm b (2 ^ k), Nat.testBit_two_pow_mul_add b ha i]
  by_cases hi : i < k
  · have hnot : ¬ k ≤ i := Nat.not_le_of_gt hi
    rw [if_pos hi, Nat.mul_comm (2 ^ k) b, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    simp only [hnot, decide_false, Bool.false_and, Bool.or_false]
  · have hle : k ≤ i := Nat.le_of_not_lt hi
    have haf : a.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide : 0 < 2) hle))
    rw [if_neg hi, haf, Bool.false_or, Nat.mul_comm (2 ^ k) b, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
    simp only [hle, decide_true, Bool.true_and]
private theorem tiles_lor_add (n : Nat) {m : Nat} (hm : m < 2 ^ 280) :
    tiles (n + 1) m = tiles n m + tiles n m * 2 ^ (280 * 2 ^ n) := by
  rw [tiles, tiles_shift_eq]
  change (tiles n m ||| (tiles n m <<< (280 * 2 ^ n))) = _
  rw [Nat.shiftLeft_eq]
  exact or_eq_add_of_lt (tiles_bound n hm)
private theorem tiles_shl_eq (n k : Nat) (hk : k < 280) :
    Nat.shiftLeft (tiles n 1) k = tiles n (Nat.shiftLeft 1 k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tiles_lor_add n one_lt_280, tiles_lor_add n (shl1_lt_280 hk), shl_eq, Nat.add_mul]
    rw [← shl_eq (tiles n 1) k, ih, Nat.mul_assoc, Nat.mul_comm (2 ^ (280 * 2 ^ n)) (2 ^ k),
        ← Nat.mul_assoc, ← shl_eq (tiles n 1) k, ih]
private theorem tiles_le_tiles (n : Nat) {a b : Nat} (ha : a < 2 ^ 280) (hb : b < 2 ^ 280) (hab : a ≤ b) :
    tiles n a ≤ tiles n b := by
  induction n with
  | zero => exact hab
  | succ n ih =>
    rw [tiles_lor_add n ha, tiles_lor_add n hb]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
private theorem tiles_sub_eq (n k : Nat) (hk : k ≤ 279) :
    Nat.sub (Nat.shiftLeft (tiles n 1) k) (tiles n 1) = tiles n (low k) := by
  have hk280 : k < 280 := by omega
  rw [tiles_shl_eq n k hk280]
  induction n with
  | zero => rfl
  | succ n ih =>
    change tiles (n + 1) (Nat.shiftLeft 1 k) - tiles (n + 1) 1 = tiles (n + 1) (low k)
    rw [tiles_lor_add n (shl1_lt_280 hk280), tiles_lor_add n one_lt_280, tiles_lor_add n (low_lt_280 hk)]
    have h1le : 1 ≤ Nat.shiftLeft 1 k := by rw [shl_eq, Nat.one_mul]; exact Nat.one_le_two_pow
    have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 k) := tiles_le_tiles n one_lt_280 (shl1_lt_280 hk280) h1le
    have hmul : tiles n (Nat.shiftLeft 1 k) * 2 ^ (280 * 2 ^ n) - tiles n 1 * 2 ^ (280 * 2 ^ n) =
        (tiles n (Nat.shiftLeft 1 k) - tiles n 1) * 2 ^ (280 * 2 ^ n) := (Nat.sub_mul _ _ _).symm
    have hadd : (tiles n (Nat.shiftLeft 1 k) + tiles n (Nat.shiftLeft 1 k) * 2 ^ (280 * 2 ^ n)) -
        (tiles n 1 + tiles n 1 * 2 ^ (280 * 2 ^ n)) =
        (tiles n (Nat.shiftLeft 1 k) - tiles n 1) +
        (tiles n (Nat.shiftLeft 1 k) * 2 ^ (280 * 2 ^ n) - tiles n 1 * 2 ^ (280 * 2 ^ n)) := by
      have hle2 : tiles n 1 * 2 ^ (280 * 2 ^ n) ≤ tiles n (Nat.shiftLeft 1 k) * 2 ^ (280 * 2 ^ n) :=
        Nat.mul_le_mul_right _ hle
      omega
    rw [hadd, hmul]; change (Nat.sub _ _) + (Nat.sub _ _) * _ = _; rw [ih]
private theorem le_of_sub_bits {a b : Nat} (h : ∀ i, Bit a i → Bit b i) : a ≤ b := by
  have heq : (a ||| b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_or]
    cases ha : a.testBit i with
    | false => rfl
    | true => rw [h i ha]; rfl
  rw [← heq]; exact Nat.le_trans Nat.right_le_or (Nat.le_of_eq (Nat.or_comm b a))
private theorem testBit_ge_false {m k i : Nat} (hm : m < 2 ^ k) (hi : k ≤ i) : ¬ Bit m i := by
  have hb := Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by decide : 0 < 2) hi)
  simp only [Bit, Nat.testBit_lt_two_pow hb, Bool.false_eq_true, not_false_eq_true]
private def AtBit (j m x : Nat) : Prop := Bit m (280 * j + x)
private def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
private theorem fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
private theorem fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
private theorem fact_zero {N c b j} : Fact N c b j 0 :=
  fun _ _ h => False.elim (bit_zero_false h)
private theorem fact_bit {N c b m x} (fm : Fact N c b 0 m) (hx : c x = b) :
    Fact N c b 0 (Nat.lor m (Nat.shiftLeft 1 x)) := by
  intro y hy h
  rcases bit_or.mp h with h1 | h2
  · exact fm y hy h1
  · have ⟨hle, hbit⟩ := bit_up.mp h2
    have h0 : 280 * 0 + y - x = 0 := by
      apply Decidable.byContradiction; intro hne
      have : (1 : Nat).testBit (280 * 0 + y - x) = false := by
        cases hq : 280 * 0 + y - x with
        | zero => exact absurd hq hne
        | succ k => simp only [Nat.testBit_succ, Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_testBit]
      rw [Bit, this] at hbit; exact Bool.noConfusion hbit
    have hyx : y = x := by omega
    rw [hyx]; exact hx
private def StateOk (g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact 279 c true j s.1 ∧ Fact 279 c false j s.2 ∧
  (∀ i, Bit s.1 i → Bit (tiles g (low 279)) i) ∧
  (∀ i, Bit s.2 i → Bit (tiles g (low 279)) i)
private theorem stateOk_lt_fst {g j c s} (hs : StateOk g j c s) : s.1 < 2 ^ (280 * 2 ^ g) :=
  Nat.lt_of_le_of_lt (le_of_sub_bits hs.2.2.1) (tiles_bound g (low_lt_280 (Nat.le_refl 279)))
private theorem stateOk_lt_snd {g j c s} (hs : StateOk g j c s) : s.2 < 2 ^ (280 * 2 ^ g) :=
  Nat.lt_of_le_of_lt (le_of_sub_bits hs.2.2.2) (tiles_bound g (low_lt_280 (Nat.le_refl 279)))
private theorem clip_sound {g j c r b} (fr : Fact 279 c true j r) (fb : Fact 279 c false j b) :
    let M := tiles g (low 279)
    StateOk g j c (Nat.land r M, Nat.land b M) :=
  ⟨fact_and_left fr, fact_and_left fb, fun _ h => (bit_and.mp h).2, fun _ h => (bit_and.mp h).2⟩
private theorem no_ap3 {c : Nat → Bool} (hn : ¬ Goal 279 c) {a d : Nat}
    (hd : 0 < d) (hbd : a + 2 * d < 279)
    (h0 : c a = true) (h1 : c (a + d) = true) (h2 : c (a + 2 * d) = true) : False := by
  apply hn
  refine ⟨true, a, d, hd, hbd, fun t ht => ?_⟩
  have ht2 : t.val ≤ 2 := ht
  have : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
  rcases this with h | h | h <;> rw [h]
  · simpa only [Nat.zero_mul, Nat.add_zero] using h0
  · simpa only [Nat.one_mul] using h1
  · exact h2
private theorem no_ap17 {c : Nat → Bool} (hn : ¬ Goal 279 c) {a d : Nat}
    (hd : 0 < d) (hbd : a + 16 * d < 279)
    (hall : ∀ t, t ≤ 16 → c (a + t * d) = false) : False := by
  apply hn
  exact ⟨false, a, d, hd, hbd, fun t ht => hall t.val ht⟩
private theorem force_false_of_ap3 {c : Nat → Bool} (hn : ¬ Goal 279 c) {a d x : Nat}
    (hd : 0 < d) (hbd : a + 2 * d < 279)
    (h0 : x = a ∨ c a = true) (h1 : x = a + d ∨ c (a + d) = true) (h2 : x = a + 2 * d ∨ c (a + 2 * d) = true) :
    c x = false := by
  cases hx : c x with
  | false => rfl
  | true =>
    exfalso
    exact no_ap3 hn hd hbd
      (h0.elim (fun e => e ▸ hx) id)
      (h1.elim (fun e => e ▸ hx) id)
      (h2.elim (fun e => e ▸ hx) id)
private theorem force_true_of_ap17 {c : Nat → Bool} (hn : ¬ Goal 279 c) {a d x : Nat}
    (hd : 0 < d) (hbd : a + 16 * d < 279)
    (hall : ∀ t, t ≤ 16 → a + t * d = x ∨ c (a + t * d) = false) : c x = true := by
  cases hx : c x with
  | true => rfl
  | false =>
    exfalso
    exact no_ap17 hn hd hbd (fun t ht => (hall t ht).elim (fun e => e ▸ hx) id)
private def force3_md (md d r : Nat) : Nat :=
  let d2 := Nat.add d d
  let rd := Nat.shiftRight r d
  let rd2 := Nat.shiftRight r d2
  let rm := Nat.land r md
  Nat.lor (Nat.lor (Nat.land (Nat.land rd rd2) md)
                   (Nat.shiftLeft (Nat.land rm rd2) d))
          (Nat.shiftLeft (Nat.land rm rd) d2)
private theorem force3_md_sound {g j d : Nat} {c : Nat → Bool} {md r : Nat}
    (hn : ¬ Goal 279 c) (hj : j < 2 ^ g) (hd : 0 < d) (hd2 : 2 * d ≤ 279)
    (hmd : md = tiles g (low (279 - 2 * d)))
    (fr : Fact 279 c true j r) :
    Fact 279 c false j (force3_md md d r) := by
  intro x hx h
  unfold force3_md at h
  have hmd_bit : ∀ a, a < 280 → Bit md (280 * j + a) → a + 2 * d < 279 := by
    intro a ha hm
    rw [hmd, tile_bit g (low_lt_280 (by omega)) hj ha, bit_low] at hm
    omega
  rcases bit_or.mp h with h01 | h2
  · rcases bit_or.mp h01 with h0 | h1
    · have ⟨hrr, hm⟩ := bit_and.mp h0
      have ⟨hr1, hr2⟩ := bit_and.mp hrr
      have hbd : x + 2 * d < 279 := hmd_bit x (by omega) hm
      have hc1 : c (x + d) = true := fr (x + d) (by omega)
        (by rw [bit_down] at hr1; simpa only [AtBit, Nat.add_assoc] using hr1)
      have hc2 : c (x + 2 * d) = true := fr (x + 2 * d) (by omega)
        (by rw [bit_down] at hr2; simpa only [AtBit, show 280 * j + x + Nat.add d d = 280 * j + (x + 2 * d) by change 280 * j + x + (d + d) = _; omega] using hr2)
      exact force_false_of_ap3 hn hd hbd (Or.inl rfl) (Or.inr hc1) (Or.inr hc2)
    · have ⟨hle, hsub⟩ := bit_up.mp h1
      have ⟨hrm, hr2⟩ := bit_and.mp hsub
      have ⟨hr0, hm⟩ := bit_and.mp hrm
      have hxd : d ≤ x := by
        apply Decidable.byContradiction; intro hlt
        have hlt' : x < d := Nat.lt_of_not_le hlt
        have hjpos : 0 < j := by omega
        have hprev : 280 * j + x - d = 280 * (j - 1) + (280 + x - d) := by omega
        rw [hprev, hmd, tile_bit g (low_lt_280 (by omega)) (by omega) (by omega), bit_low] at hm
        omega
      have ha_eq : 280 * j + x - d = 280 * j + (x - d) := by omega
      rw [ha_eq] at hr0 hr2 hm
      have hbd : (x - d) + 2 * d < 279 := hmd_bit (x - d) (by omega) hm
      have hc0 : c (x - d) = true := fr (x - d) (by omega) hr0
      have hc2 : c ((x - d) + 2 * d) = true := fr ((x - d) + 2 * d) (by omega)
        (by rw [bit_down] at hr2; simpa only [AtBit, show 280 * j + (x - d) + Nat.add d d = 280 * j + ((x - d) + 2 * d) by change 280 * j + (x - d) + (d + d) = _; omega] using hr2)
      exact force_false_of_ap3 hn hd hbd (Or.inr hc0) (Or.inl (by omega)) (Or.inr hc2)
  · have ⟨hle, hsub⟩ := bit_up.mp h2
    have ⟨hrm, hr1⟩ := bit_and.mp hsub
    have ⟨hr0, hm⟩ := bit_and.mp hrm
    have hxd2 : 2 * d ≤ x := by
      apply Decidable.byContradiction; intro hlt
      have hlt' : x < 2 * d := Nat.lt_of_not_le hlt
      have hle' : 2 * d ≤ 280 * j + x := by change d + d ≤ 280 * j + x at hle; omega
      have hjpos : 0 < j := by omega
      have hprev : 280 * j + x - Nat.add d d = 280 * (j - 1) + (280 + x - 2 * d) := by change 280 * j + x - (d + d) = _; omega
      rw [hprev, hmd, tile_bit g (low_lt_280 (by omega)) (by omega) (by omega), bit_low] at hm
      omega
    have ha_eq : 280 * j + x - Nat.add d d = 280 * j + (x - 2 * d) := by change 280 * j + x - (d + d) = _; omega
    rw [ha_eq] at hr0 hr1 hm
    have hbd : (x - 2 * d) + 2 * d < 279 := hmd_bit (x - 2 * d) (by omega) hm
    have hc0 : c (x - 2 * d) = true := fr (x - 2 * d) (by omega) hr0
    have hc1 : c ((x - 2 * d) + d) = true := fr ((x - 2 * d) + d) (by omega)
      (by rw [bit_down] at hr1; simpa only [AtBit, show 280 * j + (x - 2 * d) + d = 280 * j + ((x - 2 * d) + d) by omega] using hr1)
    exact force_false_of_ap3 hn hd hbd (Or.inr hc0) (Or.inr hc1) (Or.inl (by omega))
private theorem md_shrink (g K : Nat) (hK : 2 ≤ K) (hK278 : K ≤ 278) :
    Nat.land (tiles g (low K)) (Nat.shiftRight (tiles g (low K)) 2) = tiles g (low (K - 2)) := by
  apply Nat.eq_of_testBit_eq; intro i
  have h1 := tiles_bound g (low_lt_280 (show K ≤ 279 by omega))
  have h2 := tiles_bound g (low_lt_280 (show K - 2 ≤ 279 by omega))
  by_cases hi : i < 280 * 2 ^ g
  · let q := i / 280
    let r := i % 280
    have hq : q < 2 ^ g := by omega
    have hr : r < 280 := Nat.mod_lt i (by decide)
    have hi_eq : i = 280 * q + r := by omega
    rw [hi_eq]
    apply Bool.eq_iff_iff.mpr
    change Bit (Nat.land (tiles g (low K)) (Nat.shiftRight (tiles g (low K)) 2)) (280 * q + r) ↔
           Bit (tiles g (low (K - 2))) (280 * q + r)
    rw [bit_and, bit_down, tile_bit g (low_lt_280 (show K ≤ 279 by omega)) hq hr, bit_low,
        tile_bit g (low_lt_280 (by omega)) hq hr, bit_low]
    by_cases hr2 : r + 2 < 280
    · rw [show 280 * q + r + 2 = 280 * q + (r + 2) by omega,
          tile_bit g (low_lt_280 (show K ≤ 279 by omega)) hq hr2, bit_low]
      omega
    · have hnr : ¬ r < K := by omega
      have hnr2 : ¬ r < K - 2 := by omega
      simp only [hnr, hnr2, false_and]
  · have hge : 280 * 2 ^ g ≤ i := Nat.le_of_not_lt hi
    have hf1 : (tiles g (low K)).testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    have hf2 : (tiles g (low (K - 2))).testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide : 0 < 2) hge))
    change ((tiles g (low K)) &&& ((tiles g (low K)) >>> 2)).testBit i = _
    rw [Nat.testBit_and, hf1, hf2]; rfl
private def gatherF3_up (r : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | k + 1, d, md, acc =>
    let acc' := Nat.lor acc (force3_md md d r)
    let md' := Nat.land md (Nat.shiftRight md 2)
    gatherF3_up r k (Nat.add d 1) md' acc'
private theorem gatherF3_up_sound {g j : Nat} {c : Nat → Bool} {r : Nat}
    (hn : ¬ Goal 279 c) (hj : j < 2 ^ g) (fr : Fact 279 c true j r) :
    ∀ k d md acc, 0 < d → 2 * (d + k) ≤ 281 → md = tiles g (low (279 - 2 * d)) →
      Fact 279 c false j acc → Fact 279 c false j (gatherF3_up r k d md acc)
  | 0, _, _, _, _, _, _, facc => facc
  | k + 1, d, md, acc, hd, hbd, hmd, facc => by
    rw [gatherF3_up]
    have hd2 : 2 * d ≤ 279 := by omega
    have facc' : Fact 279 c false j (Nat.lor acc (force3_md md d r)) :=
      fact_or facc (force3_md_sound hn hj hd hd2 hmd fr)
    cases k with
    | zero => exact facc'
    | succ k' =>
      have hK2 : 2 ≤ 279 - 2 * d := by omega
      have hmd' : Nat.land md (Nat.shiftRight md 2) = tiles g (low (279 - 2 * (d + 1))) := by
        rw [hmd, md_shrink g (279 - 2 * d) hK2 (by omega)]
        rw [show 279 - 2 * d - 2 = 279 - 2 * (d + 1) by omega]
      exact gatherF3_up_sound hn hj fr (k' + 1) (d + 1) _ _ (by omega) (by omega) hmd' facc'
private def force15_280 (t1 d b : Nat) : Nat :=
  let d2 := Nat.add d d
  let d4 := Nat.add d2 d2
  let d8 := Nat.add d4 d4
  let d16 := Nat.add d8 d8
  let b2 := Nat.land b (Nat.shiftRight b d)
  match Nat.beq b2 0 with
  | true => 0
  | false =>
    let b4 := Nat.land b2 (Nat.shiftRight b2 d2)
    match Nat.beq b4 0 with
    | true => 0
    | false =>
      let b8 := Nat.land b4 (Nat.shiftRight b4 d4)
      match Nat.beq b8 0 with
      | true => 0
      | false =>
        let b16 := Nat.land b8 (Nat.shiftRight b8 d8)
        let st17 := Nat.sub (Nat.shiftLeft t1 (Nat.sub 279 d16)) t1
        let f1 := Nat.shiftLeft (Nat.land st17 b16) d16
        let st16 := Nat.land st17 (Nat.shiftRight b d16)
        let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 d8)) (Nat.shiftLeft (Nat.land st16 b8) d8)
        let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 d4)) (Nat.shiftLeft (Nat.land st8 b4) d4)
        let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 d2)) (Nat.shiftLeft (Nat.land st4 b2) d2)
        Nat.lor f1 (Nat.lor (Nat.land st2 (Nat.shiftRight b d)) (Nat.shiftLeft (Nat.land st2 b) d))
private theorem bit_run2 {b d i} :
    Bit (Nat.land b (Nat.shiftRight b d)) i ↔ Bit b i ∧ Bit b (i + d) := by
  rw [bit_and, bit_down]
private theorem force15_280_sound {g j d : Nat} {c : Nat → Bool} {b : Nat}
    (hn : ¬ Goal 279 c) (_hj : j < 2 ^ g) (hd : 0 < d) (hd16 : 16 * d ≤ 279)
    (fb : Fact 279 c false j b) :
    Fact 279 c true j (force15_280 (tiles g 1) d b) := by
  unfold force15_280
  have hd2_eq : Nat.add d d = 2 * d := by change d + d = 2 * d; omega
  have hd4_eq : Nat.add (Nat.add d d) (Nat.add d d) = 4 * d := by rw [hd2_eq]; change 2 * d + 2 * d = 4 * d; omega
  have hd8_eq : Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d)) = 8 * d := by rw [hd4_eq]; change 4 * d + 4 * d = 8 * d; omega
  have hd16_eq : Nat.add (Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d)))
      (Nat.add (Nat.add (Nat.add d d) (Nat.add d d)) (Nat.add (Nat.add d d) (Nat.add d d))) = 16 * d := by rw [hd8_eq]; change 8 * d + 8 * d = 16 * d; omega
  dsimp only; rw [hd16_eq, hd8_eq, hd4_eq, hd2_eq]
  split
  · exact fact_zero
  · split
    · exact fact_zero
    · split
      · exact fact_zero
      · let b2 := Nat.land b (Nat.shiftRight b d)
        let b4 := Nat.land b2 (Nat.shiftRight b2 (2 * d))
        let b8 := Nat.land b4 (Nat.shiftRight b4 (4 * d))
        let b16 := Nat.land b8 (Nat.shiftRight b8 (8 * d))
        let st17 := Nat.sub (Nat.shiftLeft (tiles g 1) (Nat.sub 279 (16 * d))) (tiles g 1)
        have hst17_eq : st17 = tiles g (low (279 - 16 * d)) := tiles_sub_eq g (279 - 16 * d) (by omega)
        have hb2 : ∀ i, Bit b2 i → ∀ t, t < 2 → Bit b (i + t * d) := by
          intro i h t ht; have ⟨h0, h1⟩ := bit_run2.mp h
          have : t = 0 ∨ t = 1 := by omega
          rcases this with rfl | rfl
          · simpa only [Nat.zero_mul, Nat.add_zero] using h0
          · simpa only [Nat.one_mul] using h1
        have hb4 : ∀ i, Bit b4 i → ∀ t, t < 4 → Bit b (i + t * d) := by
          intro i h t ht; have ⟨h0, h1⟩ := bit_run2.mp h
          by_cases hlt : t < 2
          · exact hb2 i h0 t hlt
          · have := hb2 (i + 2 * d) h1 (t - 2) (by omega)
            have heq : i + 2 * d + (t - 2) * d = i + t * d := by rw [Nat.sub_mul]; have : 2 * d ≤ t * d := Nat.mul_le_mul_right d (by omega); omega
            rw [heq] at this; exact this
        have hb8 : ∀ i, Bit b8 i → ∀ t, t < 8 → Bit b (i + t * d) := by
          intro i h t ht; have ⟨h0, h1⟩ := bit_run2.mp h
          by_cases hlt : t < 4
          · exact hb4 i h0 t hlt
          · have := hb4 (i + 4 * d) h1 (t - 4) (by omega)
            have heq : i + 4 * d + (t - 4) * d = i + t * d := by rw [Nat.sub_mul]; have : 4 * d ≤ t * d := Nat.mul_le_mul_right d (by omega); omega
            rw [heq] at this; exact this
        have hb16 : ∀ i, Bit b16 i → ∀ t, t < 16 → Bit b (i + t * d) := by
          intro i h t ht; have ⟨h0, h1⟩ := bit_run2.mp h
          by_cases hlt : t < 8
          · exact hb8 i h0 t hlt
          · have := hb8 (i + 8 * d) h1 (t - 8) (by omega)
            have heq : i + 8 * d + (t - 8) * d = i + t * d := by rw [Nat.sub_mul]; have : 8 * d ≤ t * d := Nat.mul_le_mul_right d (by omega); omega
            rw [heq] at this; exact this
        have hst17_lane : ∀ i, Bit st17 i → ∃ q a, q < 2 ^ g ∧ a + 16 * d < 279 ∧ i = 280 * q + a := by
          intro i hi
          have hlt : i < 280 * 2 ^ g := by
            apply Decidable.byContradiction; intro hge
            have := testBit_ge_false (tiles_bound g (low_lt_280 (show 279 - 16 * d ≤ 279 by omega))) (Nat.le_of_not_lt hge)
            rw [hst17_eq] at hi; exact this hi
          refine ⟨i / 280, i % 280, by omega, ?_, by omega⟩
          rw [hst17_eq, show i = 280 * (i / 280) + (i % 280) by omega,
              tile_bit g (low_lt_280 (by omega)) (by omega) (Nat.mod_lt i (by decide)), bit_low] at hi
          omega
        let f1 := Nat.shiftLeft (Nat.land st17 b16) (16 * d)
        let st16 := Nat.land st17 (Nat.shiftRight b (16 * d))
        let st8 := Nat.lor (Nat.land st16 (Nat.shiftRight b8 (8 * d))) (Nat.shiftLeft (Nat.land st16 b8) (8 * d))
        let st4 := Nat.lor (Nat.land st8 (Nat.shiftRight b4 (4 * d))) (Nat.shiftLeft (Nat.land st8 b4) (4 * d))
        let st2 := Nat.lor (Nat.land st4 (Nat.shiftRight b2 (2 * d))) (Nat.shiftLeft (Nat.land st4 b2) (2 * d))
        have hst16_inv : ∀ i, Bit st16 i →
            ∃ q a, q < 2 ^ g ∧ a + 16 * d < 279 ∧ i = 280 * q + a ∧ Bit b (280 * q + (a + 16 * d)) := by
          intro i hi
          have ⟨h1, h2⟩ := bit_and.mp hi
          have ⟨q, a, hq, ha, heq⟩ := hst17_lane i h1
          refine ⟨q, a, hq, ha, heq, ?_⟩
          have h2' := bit_down.mp h2
          rw [heq, Nat.add_assoc] at h2'; exact h2'
        have hst8_inv : ∀ i, Bit st8 i →
            ∃ q a off, q < 2 ^ g ∧ a + 16 * d < 279 ∧ off + 8 ≤ 16 ∧ i = 280 * q + (a + off * d) ∧
              (∀ t, t ≤ 16 → (off ≤ t ∧ t < off + 8) ∨ Bit b (280 * q + (a + t * d))) := by
          intro i hi
          rcases bit_or.mp hi with hL | hR
          · have ⟨h1, h2⟩ := bit_and.mp hL
            have ⟨q, a, hq, ha, heq, hb16bit⟩ := hst16_inv i h1
            have hb8hi := hb8 (i + 8 * d) (bit_down.mp h2)
            refine ⟨q, a, 0, hq, ha, by decide, by simpa only [Nat.zero_mul, Nat.add_zero] using heq, fun t ht => ?_⟩
            by_cases hlt : t < 8
            · exact Or.inl ⟨Nat.zero_le _, hlt⟩
            · by_cases he16 : t = 16
              · subst he16; exact Or.inr hb16bit
              · right; have hbt := hb8hi (t - 8) (by omega)
                have hidx : i + 8 * d + (t - 8) * d = 280 * q + (a + t * d) := by
                  rw [heq, Nat.sub_mul]; have : 8 * d ≤ t * d := Nat.mul_le_mul_right d (by omega); omega
                rw [hidx] at hbt; exact hbt
          · have ⟨hle, hsub⟩ := bit_up.mp hR
            have ⟨h1, h2⟩ := bit_and.mp hsub
            have ⟨q, a, hq, ha, heq, hb16bit⟩ := hst16_inv (i - 8 * d) h1
            have hb8lo := hb8 (i - 8 * d) h2
            refine ⟨q, a, 8, hq, ha, by decide, by omega, fun t ht => ?_⟩
            by_cases hlt : t < 8
            · right; have hbt := hb8lo t hlt
              rw [heq, Nat.add_assoc] at hbt; exact hbt
            · by_cases he16 : t = 16
              · subst he16; exact Or.inr hb16bit
              · exact Or.inl ⟨by omega, by omega⟩
        have hst4_inv : ∀ i, Bit st4 i →
            ∃ q a off, q < 2 ^ g ∧ a + 16 * d < 279 ∧ off + 4 ≤ 16 ∧ i = 280 * q + (a + off * d) ∧
              (∀ t, t ≤ 16 → (off ≤ t ∧ t < off + 4) ∨ Bit b (280 * q + (a + t * d))) := by
          intro i hi
          rcases bit_or.mp hi with hL | hR
          · have ⟨h1, h2⟩ := bit_and.mp hL
            have ⟨q, a, off, hq, ha, hoff, heq, hall⟩ := hst8_inv i h1
            have hb4hi := hb4 (i + 4 * d) (bit_down.mp h2)
            refine ⟨q, a, off, hq, ha, by omega, heq, fun t ht => ?_⟩
            rcases hall t ht with ⟨hlo, hhi⟩ | hb_ok
            · by_cases hlt : t < off + 4
              · exact Or.inl ⟨hlo, hlt⟩
              · right; have hbt := hb4hi (t - (off + 4)) (by omega)
                have hidx : i + 4 * d + (t - (off + 4)) * d = 280 * q + (a + t * d) := by
                  rw [heq, Nat.sub_mul, Nat.add_mul]; have : (off + 4) * d ≤ t * d := Nat.mul_le_mul_right d (by omega); rw [Nat.add_mul] at this; omega
                rw [hidx] at hbt; exact hbt
            · exact Or.inr hb_ok
          · have ⟨hle, hsub⟩ := bit_up.mp hR
            have ⟨h1, h2⟩ := bit_and.mp hsub
            have ⟨q, a, off, hq, ha, hoff, heq, hall⟩ := hst8_inv (i - 4 * d) h1
            have hb4lo := hb4 (i - 4 * d) h2
            refine ⟨q, a, off + 4, hq, ha, by omega, by rw [Nat.add_mul]; omega, fun t ht => ?_⟩
            rcases hall t ht with ⟨hlo, hhi⟩ | hb_ok
            · by_cases hlt : t < off + 4
              · right; have hbt := hb4lo (t - off) (by omega)
                have hidx : i - 4 * d + (t - off) * d = 280 * q + (a + t * d) := by
                  rw [heq, Nat.sub_mul]; have : off * d ≤ t * d := Nat.mul_le_mul_right d hlo; omega
                rw [hidx] at hbt; exact hbt
              · exact Or.inl ⟨by omega, hhi⟩
            · exact Or.inr hb_ok
        have hst2_inv : ∀ i, Bit st2 i →
            ∃ q a off, q < 2 ^ g ∧ a + 16 * d < 279 ∧ off + 2 ≤ 16 ∧ i = 280 * q + (a + off * d) ∧
              (∀ t, t ≤ 16 → (off ≤ t ∧ t < off + 2) ∨ Bit b (280 * q + (a + t * d))) := by
          intro i hi
          rcases bit_or.mp hi with hL | hR
          · have ⟨h1, h2⟩ := bit_and.mp hL
            have ⟨q, a, off, hq, ha, hoff, heq, hall⟩ := hst4_inv i h1
            have hb2hi := hb2 (i + 2 * d) (bit_down.mp h2)
            refine ⟨q, a, off, hq, ha, by omega, heq, fun t ht => ?_⟩
            rcases hall t ht with ⟨hlo, hhi⟩ | hb_ok
            · by_cases hlt : t < off + 2
              · exact Or.inl ⟨hlo, hlt⟩
              · right; have hbt := hb2hi (t - (off + 2)) (by omega)
                have hidx : i + 2 * d + (t - (off + 2)) * d = 280 * q + (a + t * d) := by
                  rw [heq, Nat.sub_mul, Nat.add_mul]; have : (off + 2) * d ≤ t * d := Nat.mul_le_mul_right d (by omega); rw [Nat.add_mul] at this; omega
                rw [hidx] at hbt; exact hbt
            · exact Or.inr hb_ok
          · have ⟨hle, hsub⟩ := bit_up.mp hR
            have ⟨h1, h2⟩ := bit_and.mp hsub
            have ⟨q, a, off, hq, ha, hoff, heq, hall⟩ := hst4_inv (i - 2 * d) h1
            have hb2lo := hb2 (i - 2 * d) h2
            refine ⟨q, a, off + 2, hq, ha, by omega, by rw [Nat.add_mul]; omega, fun t ht => ?_⟩
            rcases hall t ht with ⟨hlo, hhi⟩ | hb_ok
            · by_cases hlt : t < off + 2
              · right; have hbt := hb2lo (t - off) (by omega)
                have hidx : i - 2 * d + (t - off) * d = 280 * q + (a + t * d) := by
                  rw [heq, Nat.sub_mul]; have : off * d ≤ t * d := Nat.mul_le_mul_right d hlo; omega
                rw [hidx] at hbt; exact hbt
              · exact Or.inl ⟨by omega, hhi⟩
            · exact Or.inr hb_ok
        intro x hx h
        rcases bit_or.mp h with hf1 | hf2
        · have ⟨hle, hsub⟩ := bit_up.mp hf1
          have ⟨h1, h2⟩ := bit_and.mp hsub
          have ⟨q, a, _, ha, heq⟩ := hst17_lane (280 * j + x - 16 * d) h1
          have hqj : q = j ∧ x = a + 16 * d := by omega
          rcases hqj with ⟨hqe, hxe⟩; subst q
          exact force_true_of_ap17 hn hd ha (fun t ht => by
            by_cases h16 : t = 16
            · left; rw [h16]; exact hxe.symm
            · right; have hbt := hb16 (280 * j + x - 16 * d) h2 t (by omega)
              rw [heq, Nat.add_assoc] at hbt
              exact fb (a + t * d) (by have : t * d ≤ 16 * d := Nat.mul_le_mul_right d ht; omega) hbt)
        · rcases bit_or.mp hf2 with hL | hR
          · have ⟨h1, h2⟩ := bit_and.mp hL
            have ⟨q, a, off, _, ha, hoff, heq, hall⟩ := hst2_inv (280 * j + x) h1
            have hoff_le : off * d ≤ 16 * d := Nat.mul_le_mul_right d (by omega)
            have hqj : q = j ∧ x = a + off * d := by omega
            rcases hqj with ⟨hqe, hxe⟩; subst q
            exact force_true_of_ap17 hn hd ha (fun t ht => by
              have htd : t * d ≤ 16 * d := Nat.mul_le_mul_right d ht
              rcases hall t ht with ⟨hlo, hhi⟩ | hb_ok
              · by_cases ht0 : t = off
                · left; rw [ht0]; exact hxe.symm
                · right; have h2' := bit_down.mp h2
                  have ht1 : t = off + 1 := by omega
                  have hidx : 280 * j + x + d = 280 * j + (a + t * d) := by rw [ht1, Nat.add_mul, Nat.one_mul]; omega
                  rw [hidx] at h2'
                  exact fb (a + t * d) (by omega) h2'
              · exact Or.inr (fb (a + t * d) (by omega) hb_ok))
          · have ⟨hle, hsub⟩ := bit_up.mp hR
            have ⟨h1, h2⟩ := bit_and.mp hsub
            have ⟨q, a, off, _, ha, hoff, heq, hall⟩ := hst2_inv (280 * j + x - d) h1
            have hoff_le : (off + 1) * d ≤ 16 * d := Nat.mul_le_mul_right d (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hoff_le
            have hqj : q = j ∧ x = a + (off + 1) * d := by rw [Nat.add_mul, Nat.one_mul]; omega
            rcases hqj with ⟨hqe, hxe⟩; subst q
            exact force_true_of_ap17 hn hd ha (fun t ht => by
              have htd : t * d ≤ 16 * d := Nat.mul_le_mul_right d ht
              rcases hall t ht with ⟨hlo, hhi⟩ | hb_ok
              · by_cases ht1 : t = off + 1
                · left; rw [ht1]; exact hxe.symm
                · right; have ht0 : t = off := by omega
                  have hidx : 280 * j + x - d = 280 * j + (a + t * d) := by rw [ht0]; omega
                  rw [hidx] at h2
                  exact fb (a + t * d) (by omega) h2
              · exact Or.inr (fb (a + t * d) (by omega) hb_ok))
private def gatherF15_280 (t1 b : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc =>
    let v := force15_280 t1 (Nat.add n 1) b
    match Nat.beq v 0 with
    | true => gatherF15_280 t1 b n acc
    | false => gatherF15_280 t1 b n (Nat.lor acc v)
private theorem gatherF15_280_sound {g j : Nat} {c : Nat → Bool} {b : Nat}
    (hn : ¬ Goal 279 c) (hj : j < 2 ^ g) (fb : Fact 279 c false j b) :
    ∀ n acc, n ≤ 17 → Fact 279 c true j acc → Fact 279 c true j (gatherF15_280 (tiles g 1) b n acc)
  | 0, _, _, facc => facc
  | n + 1, acc, hn17, facc => by
    rw [gatherF15_280]
    have hnd : 0 < Nat.add n 1 := Nat.zero_lt_succ n
    have hn16 : 16 * Nat.add n 1 ≤ 279 := by change 16 * (n + 1) ≤ 279; omega
    cases Nat.beq (force15_280 (tiles g 1) (Nat.add n 1) b) 0 with
    | true => exact gatherF15_280_sound hn hj fb n acc (by omega) facc
    | false =>
      exact gatherF15_280_sound hn hj fb n _ (by omega)
        (fact_or facc (force15_280_sound hn hj hnd hn16 fb))
private def step280 (t1 M md1 : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherF3_up s.1 139 1 md1 s.2) M
  let r := Nat.land (gatherF15_280 t1 b 17 s.1) M
  (r, b)
private theorem step280_sound {g j : Nat} {c : Nat → Bool} {s : Nat × Nat}
    (hn : ¬ Goal 279 c) (hj : j < 2 ^ g) (hs : StateOk g j c s) :
    let t1 := tiles g 1
    let M := tiles g (low 279)
    let md1 := Nat.sub (Nat.shiftLeft t1 277) t1
    StateOk g j c (step280 t1 M md1 s) := by
  dsimp only [step280]
  have hmd1 : Nat.sub (Nat.shiftLeft (tiles g 1) 277) (tiles g 1) = tiles g (low (279 - 2 * 1)) :=
    tiles_sub_eq g 277 (by decide)
  have fb1 : Fact 279 c false j (Nat.land (gatherF3_up s.1 139 1 _ s.2) (tiles g (low 279))) :=
    fact_and_left (gatherF3_up_sound hn hj hs.1 139 1 _ s.2 (by decide) (by decide) hmd1 hs.2.1)
  have fr1 : Fact 279 c true j (Nat.land (gatherF15_280 (tiles g 1) _ 17 s.1) (tiles g (low 279))) :=
    fact_and_left (gatherF15_280_sound hn hj fb1 17 s.1 (Nat.le_refl 17) hs.1)
  exact ⟨fr1, fb1, fun _ h => (bit_and.mp h).2, fun _ h => (bit_and.mp h).2⟩
private def advLoop (t1 M md1 : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s =>
    let t := step280 t1 M md1 s
    match Nat.beq t.1 s.1 with
    | true => t
    | false => advLoop t1 M md1 n t
private theorem advLoop_sound {g j : Nat} {c : Nat → Bool}
    (hn : ¬ Goal 279 c) (hj : j < 2 ^ g) :
    ∀ n s, StateOk g j c s →
      StateOk g j c (advLoop (tiles g 1) (tiles g (low 279)) (Nat.sub (Nat.shiftLeft (tiles g 1) 277) (tiles g 1)) n s)
  | 0, _, hs => hs
  | n + 1, s, hs => by
    rw [advLoop]
    have ht := step280_sound hn hj hs
    cases Nat.beq (step280 (tiles g 1) (tiles g (low 279)) (Nat.sub (Nat.shiftLeft (tiles g 1) 277) (tiles g 1)) s).1 s.1 with
    | true => exact ht
    | false => exact advLoop_sound hn hj n _ ht
private def adv15315 (t1 M : Nat) (fuel : Nat) (s : Nat × Nat) : Nat × Nat :=
  let r0 := Nat.land (gatherF15_280 t1 s.2 17 s.1) M
  let md1 := Nat.sub (Nat.shiftLeft t1 277) t1
  advLoop t1 M md1 fuel (r0, s.2)
private theorem adv15315_sound {g j : Nat} {c : Nat → Bool} {s : Nat × Nat}
    (hn : ¬ Goal 279 c) (hj : j < 2 ^ g) (fuel : Nat) (hs : StateOk g j c s) :
    StateOk g j c (adv15315 (tiles g 1) (tiles g (low 279)) fuel s) := by
  unfold adv15315
  have fr0 : Fact 279 c true j (Nat.land (gatherF15_280 (tiles g 1) s.2 17 s.1) (tiles g (low 279))) :=
    fact_and_left (gatherF15_280_sound hn hj hs.2.1 17 s.1 (Nat.le_refl 17) hs.1)
  have hs0 : StateOk g j c (Nat.land (gatherF15_280 (tiles g 1) s.2 17 s.1) (tiles g (low 279)), s.2) :=
    ⟨fr0, hs.2.1, fun _ h => (bit_and.mp h).2, hs.2.2.2⟩
  exact advLoop_sound hn hj fuel _ hs0
private def diffuseFast : Nat → Nat → Nat
  | 0, m => m
  | n + 1, m =>
    let v := diffuseFast n m
    Nat.lor v (Nat.shiftRight v (Nat.shiftLeft 1 n))
private theorem diffuse_bit (n m i : Nat) : Bit (diffuseFast n m) i ↔ ∃ w < 2 ^ n, Bit m (i + w) := by
  induction n generalizing i with
  | zero =>
    simp only [diffuseFast, Nat.pow_zero]
    constructor
    · intro h; exact ⟨0, by decide, by simpa only [Nat.add_zero] using h⟩
    · rintro ⟨w, hw, h⟩
      have hw0 : w = 0 := by omega
      subst hw0
      exact Nat.add_zero i ▸ h
  | succ n ih =>
    rw [diffuseFast, bit_or, bit_down, ih, ih, shl_eq, Nat.one_mul]
    constructor
    · rintro (⟨w, hw, h⟩ | ⟨w, hw, h⟩)
      · exact ⟨w, by rw [Nat.pow_succ]; omega, h⟩
      · exact ⟨2 ^ n + w, by rw [Nat.pow_succ]; omega, by simpa only [Nat.add_assoc, Nat.add_comm w (2 ^ n)] using h⟩
    · rintro ⟨w, hw, h⟩
      by_cases hlt : w < 2 ^ n
      · exact Or.inl ⟨w, hlt, h⟩
      · exact Or.inr ⟨w - 2 ^ n, by rw [Nat.pow_succ] at hw; omega,
          by simpa only [show i + 2 ^ n + (w - 2 ^ n) = i + w by omega] using h⟩
private def hasAny280 (t1 m : Nat) : Nat :=
  let m8 := diffuseFast 8 m
  Nat.land (Nat.lor m8 (Nat.shiftRight m8 23)) t1
private theorem hasAny280_bit {g j : Nat} (hj : j < 2 ^ g) (m : Nat) :
    Bit (hasAny280 (tiles g 1) m) (280 * j) ↔ ∃ w < 279, Bit m (280 * j + w) := by
  unfold hasAny280
  rw [bit_and, bit_or, bit_down, diffuse_bit, diffuse_bit]
  have ht1b : Bit (tiles g 1) (280 * j) := by
    have h0 : Bit (tiles g 1) (280 * j + 0) := (tile_bit g one_lt_280 hj (by decide : 0 < 280)).mpr rfl
    exact Nat.add_zero (280 * j) ▸ h0
  simp only [ht1b, and_true]
  constructor
  · rintro (⟨w, hw, h⟩ | ⟨w, hw, h⟩)
    · exact ⟨w, by omega, h⟩
    · exact ⟨23 + w, by omega, by simpa only [Nat.add_assoc] using h⟩
  · rintro ⟨w, hw, h⟩
    by_cases hlt : w < 256
    · exact Or.inl ⟨w, hlt, h⟩
    · exact Or.inr ⟨w - 23, by omega, by simpa only [show 280 * j + 23 + (w - 23) = 280 * j + w by omega] using h⟩
private theorem hasAny280_sub (g m : Nat) : ∀ i, Bit (hasAny280 (tiles g 1) m) i → Bit (tiles g 1) i :=
  fun _ h => (bit_and.mp h).2
private theorem bit_shl_sub_self_aux : ∀ (n m : Nat)
    (_ : ∀ k, Bit m k → k % 280 = 0 ∧ k / 280 < n)
    (j' y' : Nat) (_ : j' < n) (_ : y' < 279),
    Bit (Nat.sub (Nat.shiftLeft m 279) m) (280 * j' + y') ↔ Bit m (280 * j')
  | 0, _, _, _, _, hj0, _ => by omega
  | n + 1, m, hm, j', y', hj', hy' => by
    let lo := Nat.land m (low (280 * n))
    let top := m.testBit (280 * n)
    have hlt_lo : lo < 2 ^ (280 * n) := by
      have : lo ≤ low (280 * n) := Nat.and_le_right
      have hlow : low (280 * n) < 2 ^ (280 * n) := by
        change (1 <<< (280 * n)) - 1 < 2 ^ (280 * n)
        rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)
      exact Nat.lt_of_le_of_lt this hlow
    have hm_eq : m = lo + (if top then 1 else 0) * 2 ^ (280 * n) := by
      rw [← or_eq_add_of_lt hlt_lo]
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      by_cases hi : i < 280 * n
      · have hlo_i : lo.testBit i = m.testBit i := by
          change (m &&& low (280 * n)).testBit i = _; rw [Nat.testBit_and]
          rw [show (low (280 * n)).testBit i = true from bit_low.mpr hi, Bool.and_true]
        simp only [hlo_i, Nat.not_le_of_gt hi, decide_false, Bool.false_and, Bool.or_false]
      · have hlo_i : lo.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_lo (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hi)))
        rw [hlo_i, Bool.false_or]
        have hle : 280 * n ≤ i := Nat.le_of_not_lt hi
        simp only [hle, decide_true, Bool.true_and]
        by_cases heq : i = 280 * n
        · subst heq; rw [Nat.sub_self]; dsimp only [top]
          have : ∀ b : Bool, b = (if b = true then (1 : Nat) else 0).testBit 0 := fun b => by cases b <;> rfl
          exact this (m.testBit (280 * n))
        · have hm_i : m.testBit i = false := by
            cases hb : m.testBit i with
            | false => rfl
            | true => have ⟨hmod, hlt⟩ := hm i hb; omega
          have htop_i : (if top then (1 : Nat) else 0).testBit (i - 280 * n) = false := by
            have hlt2 : (if top then (1 : Nat) else 0) < 2 ^ (i - 280 * n) := by
              cases top with
              | false => exact Nat.two_pow_pos _
              | true => exact Nat.one_lt_two_pow (by omega)
            exact Nat.testBit_lt_two_pow hlt2
          rw [hm_i, htop_i]
    have hlo_inv : ∀ k, Bit lo k → k % 280 = 0 ∧ k / 280 < n := by
      intro k hk
      have ⟨h1, h2⟩ := bit_and.mp hk
      have hlt := bit_low.mp h2
      have ⟨hmod, _⟩ := hm k h1
      exact ⟨hmod, by omega⟩
    have hlo_bound : Nat.sub (Nat.shiftLeft lo 279) lo < 2 ^ (280 * n) := by
      cases n with
      | zero =>
        have hlo0 : lo = 0 := by
          apply Nat.eq_of_testBit_eq; intro k; rw [Nat.zero_testBit]
          cases hb : lo.testBit k with
          | false => rfl
          | true => have := (hlo_inv k hb).2; omega
        rw [hlo0]; decide
      | succ n' =>
        have hlo_small : lo < 2 ^ (280 * n' + 1) := by
          apply Decidable.byContradiction; intro hge
          have hle : 2 ^ (280 * n' + 1) ≤ lo := Nat.le_of_not_lt hge
          have hne : lo ≠ 0 := by have := Nat.two_pow_pos (280 * n' + 1); omega
          have hlog : 280 * n' + 1 ≤ Nat.log2 lo := by rw [Nat.le_log2 hne]; exact hle
          have htb : Bit lo (Nat.log2 lo) := Nat.testBit_log2 hne
          have ⟨hmod, hlt⟩ := hlo_inv (Nat.log2 lo) htb
          omega
        change (lo <<< 279) - lo < 2 ^ (280 * (n' + 1))
        rw [Nat.shiftLeft_eq]
        have hmul : lo * 2 ^ 279 < 2 ^ (280 * (n' + 1)) := by
          have hgen : ∀ a k x, x < 2 ^ a → x * 2 ^ k < 2 ^ (a + k) := fun a k x hx => by
            rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos k)
          have heq : 280 * (n' + 1) = (280 * n' + 1) + 279 := by omega
          rw [heq]; exact hgen (280 * n' + 1) 279 lo hlo_small
        exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hmul
    have hsub_eq : Nat.sub (Nat.shiftLeft m 279) m =
        Nat.sub (Nat.shiftLeft lo 279) lo + (if top then low 279 else 0) * 2 ^ (280 * n) := by
      change (m <<< 279) - m = (lo <<< 279) - lo + _
      rw [hm_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.add_mul]
      cases top with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
      | true =>
        simp only [↓reduceIte, Nat.one_mul]
        have hlow279 : low 279 * 2 ^ (280 * n) = 2 ^ (280 * n) * 2 ^ 279 - 2 ^ (280 * n) := low_mul_eq 279 (2 ^ (280 * n))
        have hlo_le : lo ≤ lo * 2 ^ 279 := Nat.le_mul_of_pos_right lo (Nat.two_pow_pos 279)
        have htop_le : 2 ^ (280 * n) ≤ 2 ^ (280 * n) * 2 ^ 279 :=
          Nat.le_mul_of_pos_right _ (Nat.two_pow_pos 279)
        rw [hlow279]; generalize 2 ^ 279 = P at hlo_le htop_le ⊢; omega
    rw [hsub_eq, ← or_eq_add_of_lt hlo_bound]
    change Bit (Nat.lor (Nat.sub (Nat.shiftLeft lo 279) lo) ((if top then low 279 else 0) * 2 ^ (280 * n))) (280 * j' + y') ↔ _
    rw [bit_or]
    by_cases hjlt : j' < n
    · have hhi_f : ¬ Bit ((if top then low 279 else 0) * 2 ^ (280 * n)) (280 * j' + y') := by
        rw [← shl_eq, bit_up]; intro ⟨hle, _⟩; omega
      have hm_lo : Bit lo (280 * j') ↔ Bit m (280 * j') := by
        rw [bit_and, bit_low]
        have hlt : 280 * j' < 280 * n := by omega
        simp only [hlt, and_true]
      simp only [hhi_f, or_false, bit_shl_sub_self_aux n lo hlo_inv j' y' hjlt hy', hm_lo]
    · have hjeq : j' = n := by omega
      subst j'
      have hlo_f : ¬ Bit (Nat.sub (Nat.shiftLeft lo 279) lo) (280 * n + y') :=
        testBit_ge_false hlo_bound (by omega)
      simp only [hlo_f, false_or]
      cases htop : top with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul]
        exact ⟨fun h => False.elim (bit_zero_false h), fun h => by rw [Bit] at h; dsimp only [top] at htop; rw [htop] at h; exact Bool.noConfusion h⟩
      | true =>
        simp only [↓reduceIte]
        rw [← shl_eq, bit_up, show 280 * n + y' - 280 * n = y' by omega, bit_low]
        exact ⟨fun _ => htop, fun _ => ⟨by omega, hy'⟩⟩
private theorem bit_shl_sub_self (g h j y : Nat) (hh : ∀ i, Bit h i → Bit (tiles g 1) i)
    (hj : j < 2 ^ g) (hy : y < 279) :
    Bit (Nat.sub (Nat.shiftLeft h 279) h) (280 * j + y) ↔ Bit h (280 * j) := by
  have hdiv : ∀ k, (h.testBit k = true) → k % 280 = 0 ∧ k / 280 < 2 ^ g := by
    intro k hk
    have ht := hh k hk
    have hlt : k < 280 * 2 ^ g := by
      apply Decidable.byContradiction; intro hge
      exact testBit_ge_false (tiles_bound g one_lt_280) (Nat.le_of_not_lt hge) ht
    have hmod : k % 280 = 0 := by
      rw [show k = 280 * (k / 280) + k % 280 by omega,
          tile_bit g one_lt_280 (by omega) (Nat.mod_lt k (by decide))] at ht
      apply Decidable.byContradiction; intro hne
      cases hm : k % 280 with
      | zero => exact hne hm
      | succ r =>
        rw [hm] at ht
        have : (1 : Nat).testBit (r + 1) = false := by
          simp only [Nat.testBit_succ, Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_testBit]
        rw [Bit, this] at ht; exact Bool.noConfusion ht
    exact ⟨hmod, by omega⟩
  exact bit_shl_sub_self_aux (2 ^ g) h hdiv j y hj hy
private theorem firstPerLane_uniq {g : Nat} {p : Nat}
    (hp : ∀ i, Bit p i → Bit (tiles g (low 279)) i) :
    let t1 := tiles g 1
    let guard := Nat.shiftLeft t1 279
    let pg := Nat.lor p guard
    let m := Nat.land p (Nat.xor pg (Nat.sub pg t1))
    (∀ i, Bit m i → Bit p i) ∧
    (∀ j y z, j < 2 ^ g → y < 279 → z < 279 → AtBit j m y → AtBit j m z → y = z) := by
  dsimp only
  let t1 := tiles g 1
  let guard := Nat.shiftLeft t1 279
  let pg := Nat.lor p guard
  let m := Nat.land p (Nat.xor pg (Nat.sub pg t1))
  refine ⟨fun _ h => (bit_and.mp h).1, fun j y z hj hy hz hby hbz => ?_⟩
  have hsub_bit : ∀ j' x', j' < 2 ^ g → x' < 279 → Bit p (280 * j' + x') →
      (∀ w < x', ¬ Bit p (280 * j' + w)) →
      ∀ u, x' < u → u < 279 → ¬ Bit (Nat.xor pg (Nat.sub pg t1)) (280 * j' + u) := by
    intro j' x' hj' hx' hpx' hmin u hu1 hu2
    let lo_pg := Nat.land pg (low (280 * j'))
    let lo_t1 := Nat.land t1 (low (280 * j'))
    let rest_pg := Nat.shiftRight pg (280 * j')
    let rest_t1 := Nat.shiftRight t1 (280 * j')
    let lane_pg := Nat.land rest_pg (low 280)
    let hi_pg := Nat.shiftRight rest_pg 280
    let hi_t1 := Nat.shiftRight rest_t1 280
    have hsplit : ∀ v k, v = Nat.land v (low k) + Nat.shiftRight v k * 2 ^ k := by
      intro v k
      have h1 : Nat.land v (low k) = v % 2 ^ k := by
        change (v &&& ((1 <<< k) - 1)) = v % 2 ^ k
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
      have h2 : Nat.shiftRight v k = v / 2 ^ k := shr_eq v k
      rw [h1, h2, Nat.mul_comm]; exact (Nat.mod_add_div v (2 ^ k)).symm
    have hpg_de : pg = lo_pg + (lane_pg + hi_pg * 2 ^ 280) * 2 ^ (280 * j') := by
      rw [← hsplit rest_pg 280]; exact hsplit pg (280 * j')
    have ht1_lane : Nat.land rest_t1 (low 280) = 1 := by
      apply Nat.eq_of_testBit_eq; intro k
      change (rest_t1 &&& low 280).testBit k = (1 : Nat).testBit k
      rw [Nat.testBit_and]
      by_cases hk : k < 280
      · rw [show (low 280).testBit k = true from bit_low.mpr hk, Bool.and_true]
        change (t1 >>> (280 * j')).testBit k = _
        rw [Nat.testBit_shiftRight]
        exact Bool.eq_iff_iff.mpr (tile_bit g one_lt_280 hj' hk)
      · have hf : (low 280).testBit k = false := by
          cases hb : (low 280).testBit k with
          | false => rfl
          | true => exact absurd (bit_low.mp hb) hk
        have h1f : (1 : Nat).testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le one_lt_280 (pow2_le_pow2 280 k (Nat.le_of_not_lt hk)))
        rw [hf, Bool.and_false, h1f]
    have ht1_de : t1 = lo_t1 + (1 + hi_t1 * 2 ^ 280) * 2 ^ (280 * j') := by
      rw [← ht1_lane, ← hsplit rest_t1 280]; exact hsplit t1 (280 * j')
    have hlane_le : ∀ q, q < 2 ^ g → Nat.land (Nat.shiftRight t1 (280 * q)) (low 280) ≤
        Nat.land (Nat.shiftRight pg (280 * q)) (low 280) := by
      intro q hq
      have h1 : Nat.land (Nat.shiftRight t1 (280 * q)) (low 280) = 1 := by
        apply Nat.eq_of_testBit_eq; intro k
        change ((t1 >>> (280 * q)) &&& low 280).testBit k = (1 : Nat).testBit k
        rw [Nat.testBit_and]
        by_cases hk : k < 280
        · rw [show (low 280).testBit k = true from bit_low.mpr hk, Bool.and_true, Nat.testBit_shiftRight]
          exact Bool.eq_iff_iff.mpr (tile_bit g one_lt_280 hq hk)
        · have hf : (low 280).testBit k = false := by
            cases hb : (low 280).testBit k with
            | false => rfl
            | true => exact absurd (bit_low.mp hb) hk
          have h1f : (1 : Nat).testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le one_lt_280 (pow2_le_pow2 280 k (Nat.le_of_not_lt hk)))
          rw [hf, Bool.and_false, h1f]
      rw [h1]
      have hg279 : Bit (Nat.land (Nat.shiftRight pg (280 * q)) (low 280)) 279 := by
        rw [bit_and, bit_down, bit_low]
        refine ⟨?_, by decide⟩
        apply bit_or.mpr; right; dsimp only [guard, t1]
        rw [tiles_shl_eq g 279 (by decide), show 279 + 280 * q = 280 * q + 279 by omega,
            tile_bit g (shl1_lt_280 (by decide)) hq (by decide), bit_up]
        exact ⟨Nat.le_refl 279, rfl⟩
      apply Decidable.byContradiction; intro hlt
      have hz : Nat.land (Nat.shiftRight pg (280 * q)) (low 280) = 0 := by omega
      rw [hz] at hg279; exact bit_zero_false hg279
    have hprefix_le : ∀ k, k ≤ 2 ^ g → Nat.land t1 (low (280 * k)) ≤ Nat.land pg (low (280 * k)) := by
      intro k hk
      induction k with
      | zero =>
        have h0 : low 0 = 0 := rfl
        rw [Nat.mul_zero, h0]; change (t1 &&& 0) ≤ (pg &&& 0); simp only [Nat.and_zero, Nat.le_refl]
      | succ k ih =>
        have hstep : ∀ v, Nat.land v (low (280 * (k + 1))) =
            Nat.land v (low (280 * k)) + Nat.land (Nat.shiftRight v (280 * k)) (low 280) * 2 ^ (280 * k) := by
          intro v
          have h1 := hsplit (Nat.land v (low (280 * (k + 1)))) (280 * k)
          have hl : Nat.land (Nat.land v (low (280 * (k + 1)))) (low (280 * k)) = Nat.land v (low (280 * k)) := by
            apply Nat.eq_of_testBit_eq; intro i
            change ((v &&& low (280 * (k + 1))) &&& low (280 * k)).testBit i = (v &&& low (280 * k)).testBit i
            rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and]
            by_cases hi : i < 280 * k
            · have h1' : (low (280 * k)).testBit i = true := bit_low.mpr hi
              have h2' : (low (280 * (k + 1))).testBit i = true := bit_low.mpr (by omega)
              rw [h1', h2', Bool.and_true, Bool.and_true]
            · have h1' : (low (280 * k)).testBit i = false := by
                cases hb : (low (280 * k)).testBit i with
                | false => rfl
                | true => exact absurd (bit_low.mp hb) hi
              rw [h1', Bool.and_false, Bool.and_false]
          have hr : Nat.shiftRight (Nat.land v (low (280 * (k + 1)))) (280 * k) =
              Nat.land (Nat.shiftRight v (280 * k)) (low 280) := by
            apply Nat.eq_of_testBit_eq; intro i
            change ((v &&& low (280 * (k + 1))) >>> (280 * k)).testBit i = ((v >>> (280 * k)) &&& low 280).testBit i
            rw [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_and, Nat.testBit_shiftRight]
            have hlo : (low (280 * (k + 1))).testBit (280 * k + i) = (low 280).testBit i := by
              apply Bool.eq_iff_iff.mpr
              change Bit (low (280 * (k + 1))) (280 * k + i) ↔ Bit (low 280) i
              rw [bit_low, bit_low]; omega
            rw [hlo]
          rw [hl, hr] at h1; exact h1
        rw [hstep t1, hstep pg]
        exact Nat.add_le_add (ih (by omega)) (Nat.mul_le_mul_right _ (hlane_le k (by omega)))
    have hlo_le : lo_t1 ≤ lo_pg := hprefix_le j' (by omega)
    have hhi_le : hi_t1 ≤ hi_pg := by
      have htot := hprefix_le (2 ^ g) (Nat.le_refl _)
      have hpg_lt : pg < 2 ^ (280 * 2 ^ g) := by
        change (p ||| guard) < _
        apply Nat.or_lt_two_pow
        · exact Nat.lt_of_le_of_lt (le_of_sub_bits hp) (tiles_bound g (low_lt_280 (Nat.le_refl 279)))
        · dsimp only [guard, t1]; rw [tiles_shl_eq g 279 (by decide)]; exact tiles_bound g (shl1_lt_280 (by decide))
      have ht1_lt : t1 < 2 ^ (280 * 2 ^ g) := tiles_bound g one_lt_280
      have hhi_step : ∀ k, k ≤ 2 ^ g → Nat.shiftRight t1 (280 * k) ≤ Nat.shiftRight pg (280 * k) := by
        intro k hk
        have hdown : ∀ m, m ≤ 2 ^ g → Nat.shiftRight t1 (280 * (2 ^ g - m)) ≤ Nat.shiftRight pg (280 * (2 ^ g - m)) := by
          intro m
          induction m with
          | zero =>
            intro _; rw [Nat.sub_zero]
            have hz1 : Nat.shiftRight t1 (280 * 2 ^ g) = 0 := by rw [shr_eq]; exact Nat.div_eq_of_lt ht1_lt
            rw [hz1]; exact Nat.zero_le _
          | succ m ih =>
            intro hm
            have hq : 2 ^ g - (m + 1) < 2 ^ g := by omega
            have hsh : ∀ v, Nat.shiftRight v (280 * (2 ^ g - (m + 1))) =
                Nat.land (Nat.shiftRight v (280 * (2 ^ g - (m + 1)))) (low 280) +
                Nat.shiftRight v (280 * (2 ^ g - m)) * 2 ^ 280 := by
              intro v
              have h1 := hsplit (Nat.shiftRight v (280 * (2 ^ g - (m + 1)))) 280
              have h2 : Nat.shiftRight (Nat.shiftRight v (280 * (2 ^ g - (m + 1)))) 280 =
                  Nat.shiftRight v (280 * (2 ^ g - m)) := by
                rw [shr_shr_eq, show 280 * (2 ^ g - (m + 1)) + 280 = 280 * (2 ^ g - m) by omega]
              rw [h2] at h1; exact h1
            rw [hsh t1, hsh pg]
            exact Nat.add_le_add (hlane_le _ hq) (Nat.mul_le_mul_right _ (ih (by omega)))
        have := hdown (2 ^ g - k) (Nat.sub_le _ _)
        rw [show 2 ^ g - (2 ^ g - k) = k by omega] at this; exact this
      have := hhi_step (j' + 1) (by omega)
      have hsh1 : hi_t1 = Nat.shiftRight t1 (280 * (j' + 1)) := by
        dsimp only [hi_t1, rest_t1]
        rw [shr_shr_eq, show 280 * j' + 280 = 280 * (j' + 1) by omega]
      have hsh2 : hi_pg = Nat.shiftRight pg (280 * (j' + 1)) := by
        dsimp only [hi_pg, rest_pg]
        rw [shr_shr_eq, show 280 * j' + 280 = 280 * (j' + 1) by omega]
      rw [hsh1, hsh2]; exact this
    have hlane_ge1 : 1 ≤ lane_pg := by
      have := hlane_le j' hj'
      rw [ht1_lane] at this; exact this
    have hlo_lt : lo_pg - lo_t1 < 2 ^ (280 * j') := by
      have hlo_lt' : lo_pg < 2 ^ (280 * j') := by
        have : lo_pg ≤ low (280 * j') := Nat.and_le_right
        have hlow : low (280 * j') < 2 ^ (280 * j') := by
          change (1 <<< (280 * j')) - 1 < 2 ^ (280 * j')
          rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)
        exact Nat.lt_of_le_of_lt this hlow
      exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlo_lt'
    have hlane_lt : lane_pg - 1 < 2 ^ 280 := by
      have hll : lane_pg < 2 ^ 280 := by
        have : lane_pg ≤ low 280 := Nat.and_le_right
        have hlow : low 280 < 2 ^ 280 := low_lt_pow2 280
        exact Nat.lt_of_le_of_lt this hlow
      exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hll
    have hsub_de : pg - t1 = (lo_pg - lo_t1) + ((lane_pg - 1) + (hi_pg - hi_t1) * 2 ^ 280) * 2 ^ (280 * j') := by
      rw [hpg_de, ht1_de]
      have h2 : 1 + hi_t1 * 2 ^ 280 ≤ lane_pg + hi_pg * 2 ^ 280 :=
        Nat.add_le_add hlane_ge1 (Nat.mul_le_mul_right _ hhi_le)
      have h3 : (1 + hi_t1 * 2 ^ 280) * 2 ^ (280 * j') ≤ (lane_pg + hi_pg * 2 ^ 280) * 2 ^ (280 * j') :=
        Nat.mul_le_mul_right _ h2
      have h4 : (lane_pg + hi_pg * 2 ^ 280) - (1 + hi_t1 * 2 ^ 280) = (lane_pg - 1) + (hi_pg - hi_t1) * 2 ^ 280 := by
        have hm := Nat.mul_le_mul_right (2 ^ 280) hhi_le
        rw [Nat.sub_mul]; omega
      rw [← h4, Nat.sub_mul]; omega
    have hbit_lane : ∀ (A B C : Nat), A < 2 ^ (280 * j') → B < 2 ^ 280 →
        (A + (B + C * 2 ^ 280) * 2 ^ (280 * j')).testBit (280 * j' + u) = B.testBit u := by
      intro A B C hA hB
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_add, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt hA, Nat.zero_add]
      have hmod : (B + C * 2 ^ 280) / 2 ^ u % 2 = B / 2 ^ u % 2 := by
        have h280 : 2 ^ 280 = 2 ^ (280 - u) * 2 ^ u := by rw [← Nat.pow_add, show (280 - u) + u = 280 by omega]
        rw [h280, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos u)]
        have h2 : 2 ∣ 2 ^ (280 - u) := by
          have : 280 - u = (279 - u) + 1 := by omega
          rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
        rcases h2 with ⟨q, hq⟩
        rw [hq, Nat.mul_comm 2 q, ← Nat.mul_assoc, Nat.add_mul_mod_self_right]
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, hmod]
    have hbit_pg_u : pg.testBit (280 * j' + u) = lane_pg.testBit u := by
      have hlo_lt' : lo_pg < 2 ^ (280 * j') := by
        have : lo_pg ≤ low (280 * j') := Nat.and_le_right
        have hlow : low (280 * j') < 2 ^ (280 * j') := by
          change (1 <<< (280 * j')) - 1 < 2 ^ (280 * j')
          rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.sub_lt (Nat.two_pow_pos _) (by decide)
        exact Nat.lt_of_le_of_lt this hlow
      have hll : lane_pg < 2 ^ 280 := by
        have : lane_pg ≤ low 280 := Nat.and_le_right
        have hlow : low 280 < 2 ^ 280 := low_lt_pow2 280
        exact Nat.lt_of_le_of_lt this hlow
      rw [hpg_de]; exact hbit_lane lo_pg lane_pg hi_pg hlo_lt' hll
    have hbit_sub_u : (pg - t1).testBit (280 * j' + u) = (lane_pg - 1).testBit u := by
      rw [hsub_de]; exact hbit_lane (lo_pg - lo_t1) (lane_pg - 1) (hi_pg - hi_t1) hlo_lt hlane_lt
    have hlane_mod : lane_pg % 2 ^ (x' + 1) = 2 ^ x' := by
      have hdiv_ge : 2 ^ x' ∣ lane_pg := by
        apply Nat.dvd_of_mod_eq_zero
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
        by_cases hk : k < x'
        · simp only [hk, decide_true, Bool.true_and]
          cases htb : lane_pg.testBit k with
          | false => rfl
          | true =>
            exfalso; apply hmin k hk
            have h1 := bit_down.mp (bit_and.mp htb).1
            rw [show k + 280 * j' = 280 * j' + k by omega] at h1
            rcases bit_or.mp h1 with hpk | hgk
            · exact hpk
            · dsimp only [guard, t1] at hgk; rw [tiles_shl_eq g 279 (by decide), tile_bit g (shl1_lt_280 (by decide)) hj' (by omega), bit_up] at hgk
              omega
        · simp only [hk, decide_false, Bool.false_and]
      have hbit_x : lane_pg.testBit x' = true := by
        apply bit_and.mpr
        refine ⟨bit_down.mpr ?_, bit_low.mpr (by omega)⟩
        rw [show x' + 280 * j' = 280 * j' + x' by omega]
        exact bit_or.mpr (Or.inl hpx')
      rcases hdiv_ge with ⟨q, hq⟩
      have hq_odd : q % 2 = 1 := by
        rw [hq, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos x'),
            Nat.and_comm, Nat.and_one_is_mod] at hbit_x
        cases hqm : q % 2 with
        | zero => rw [hqm] at hbit_x; exact Bool.noConfusion hbit_x
        | succ r =>
          have : q % 2 < 2 := Nat.mod_lt q (by decide)
          omega
      rw [hq, Nat.pow_succ, Nat.mul_mod_mul_left, hq_odd, Nat.mul_one]
    have hsame_u : (lane_pg - 1).testBit u = lane_pg.testBit u := by
      have hpos : 0 < 2 ^ x' := Nat.two_pow_pos x'
      have hde : lane_pg = 2 ^ x' + (lane_pg / 2 ^ (x' + 1)) * 2 ^ (x' + 1) := by
        have := (Nat.mod_add_div lane_pg (2 ^ (x' + 1))).symm
        rw [hlane_mod, Nat.mul_comm] at this; exact this
      have hde1 : lane_pg - 1 = (2 ^ x' - 1) + (lane_pg / 2 ^ (x' + 1)) * 2 ^ (x' + 1) := by
        have hsub : ∀ a b, 0 < a → a + b - 1 = (a - 1) + b := fun a b ha => by omega
        exact (congrArg (· - 1) hde).trans (hsub (2 ^ x') _ hpos)
      have hdiv_eq : (lane_pg - 1) / 2 ^ u = lane_pg / 2 ^ u := by
        have hpow : 2 ^ u = 2 ^ (x' + 1) * 2 ^ (u - (x' + 1)) := by
          rw [← Nat.pow_add, show x' + 1 + (u - (x' + 1)) = u by omega]
        have hlt1 : 2 ^ x' < 2 ^ (x' + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
        have hlt2 : 2 ^ x' - 1 < 2 ^ (x' + 1) := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hlt1
        have hL : (lane_pg - 1) / 2 ^ u = lane_pg / 2 ^ (x' + 1) / 2 ^ (u - (x' + 1)) := by
          rw [hde1, hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
              Nat.div_eq_of_lt hlt2, Nat.zero_add]
        have hR : lane_pg / 2 ^ u = lane_pg / 2 ^ (x' + 1) / 2 ^ (u - (x' + 1)) := by
          rw [hde, hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
              Nat.div_eq_of_lt hlt1, Nat.zero_add]
        rw [hL, hR]
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv_eq]
    rw [Bit, testBit_xor', hbit_pg_u]; change ¬ (lane_pg.testBit u != (pg - t1).testBit (280 * j' + u)) = true
    rw [hbit_sub_u, hsame_u]; cases lane_pg.testBit u <;> decide
  have hpy : AtBit j p y := (bit_and.mp hby).1
  have hpz : AtBit j p z := (bit_and.mp hbz).1
  have hmin_ex : ∀ k, (∃ v ≤ k, Bit p (280 * j + v)) →
      ∃ w ≤ k, Bit p (280 * j + w) ∧ ∀ v < w, ¬ Bit p (280 * j + v) := by
    intro k
    induction k with
    | zero =>
      rintro ⟨v, hv, hpv⟩
      have hv0 : v = 0 := by omega
      subst hv0
      exact ⟨0, Nat.le_refl 0, hpv, fun u hu => by omega⟩
    | succ k ih =>
      intro hex
      by_cases hlo : ∃ v ≤ k, Bit p (280 * j + v)
      · rcases ih hlo with ⟨w, hwk, hpw, hmin⟩
        exact ⟨w, by omega, hpw, hmin⟩
      · rcases hex with ⟨v, hv, hpv⟩
        have hvk : v = k + 1 := by
          apply Decidable.byContradiction; intro hne
          exact hlo ⟨v, by omega, hpv⟩
        subst hvk
        exact ⟨k + 1, Nat.le_refl _, hpv, fun u hu h => hlo ⟨u, by omega, h⟩⟩
  rcases hmin_ex y ⟨y, Nat.le_refl y, hpy⟩ with ⟨w, hwy, hpw, hmin⟩
  have hy_eq : y = w := by
    apply Decidable.byContradiction; intro hne
    exact hsub_bit j w hj (by omega) hpw hmin y (by omega) hy (bit_and.mp hby).2
  have hz_eq : z = w := by
    apply Decidable.byContradiction; intro hne
    by_cases hlt : z < w
    · exact hmin z hlt hpz
    · exact hsub_bit j w hj (by omega) hpw hmin z (by omega) hz (bit_and.mp hbz).2
  rw [hy_eq, hz_eq]
private def pickOr280 (t1 M m1 m2 : Nat) : Nat :=
  let has1 := hasAny280 t1 m1
  let full1 := Nat.sub (Nat.shiftLeft has1 279) has1
  Nat.lor m1 (Nat.land m2 (Nat.xor M full1))
private theorem pickOr280_props {g : Nat} {m1 m2 : Nat}
    (h1sub : ∀ i, Bit m1 i → Bit (tiles g (low 279)) i)
    (h2sub : ∀ i, Bit m2 i → Bit (tiles g (low 279)) i)
    (h1u : ∀ j y z, j < 2 ^ g → y < 279 → z < 279 → AtBit j m1 y → AtBit j m1 z → y = z)
    (h2u : ∀ j y z, j < 2 ^ g → y < 279 → z < 279 → AtBit j m2 y → AtBit j m2 z → y = z) :
    let m := pickOr280 (tiles g 1) (tiles g (low 279)) m1 m2
    (∀ i, Bit m i → Bit (tiles g (low 279)) i) ∧
    (∀ j y z, j < 2 ^ g → y < 279 → z < 279 → AtBit j m y → AtBit j m z → y = z) := by
  dsimp only [pickOr280]
  let t1 := tiles g 1
  let M := tiles g (low 279)
  let has1 := hasAny280 t1 m1
  let full1 := Nat.sub (Nat.shiftLeft has1 279) has1
  refine ⟨fun i hi => (bit_or.mp hi).elim (h1sub i) (fun h => h2sub i (bit_and.mp h).1), ?_⟩
  intro j y z hj hy hz hby hbz
  by_cases hhas : Bit has1 (280 * j)
  · have hfy : Bit full1 (280 * j + y) := (bit_shl_sub_self g has1 j y (hasAny280_sub g m1) hj hy).mpr hhas
    have hfz : Bit full1 (280 * j + z) := (bit_shl_sub_self g has1 j z (hasAny280_sub g m1) hj hz).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_280 (Nat.le_refl 279)) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_280 (Nat.le_refl 279)) hj (by omega)).mpr (bit_low.mpr hz)
    have hxy : ¬ Bit (Nat.xor M full1) (280 * j + y) := by
      rw [Bit, testBit_xor', show M.testBit (280 * j + y) = true from hmy,
          show full1.testBit (280 * j + y) = true from hfy]; decide
    have hxz : ¬ Bit (Nat.xor M full1) (280 * j + z) := by
      rw [Bit, testBit_xor', show M.testBit (280 * j + z) = true from hmz,
          show full1.testBit (280 * j + z) = true from hfz]; decide
    exact h1u j y z hj hy hz
      ((bit_or.mp hby).elim id (fun h => False.elim (hxy (bit_and.mp h).2)))
      ((bit_or.mp hbz).elim id (fun h => False.elim (hxz (bit_and.mp h).2)))
  · have hno : ∀ w < 279, ¬ AtBit j m1 w := fun w hw hm1 =>
      hhas ((hasAny280_bit hj m1).mpr ⟨w, hw, hm1⟩)
    exact h2u j y z hj hy hz
      ((bit_or.mp hby).elim (fun h => False.elim (hno y hy h)) (fun h => (bit_and.mp h).1))
      ((bit_or.mp hbz).elim (fun h => False.elim (hno z hz h)) (fun h => (bit_and.mp h).1))
private def spread16_280 (u d d2 d4 d8 d16 r : Nat) : Nat :=
  match Nat.beq r 0 with
  | true => 0
  | false =>
    let m1 := Nat.lor r (Nat.shiftLeft r d)
    let m2 := Nat.lor m1 (Nat.shiftLeft m1 d2)
    let m4 := Nat.lor m2 (Nat.shiftLeft m2 d4)
    let m8 := Nat.lor m4 (Nat.shiftLeft m4 d8)
    Nat.land u (Nat.lor m8 (Nat.shiftLeft r d16))
private theorem spread16_280_sub {u d d2 d4 d8 d16 r i} (h : Bit (spread16_280 u d d2 d4 d8 d16 r) i) : Bit u i := by
  unfold spread16_280 at h
  split at h
  · exact False.elim (bit_zero_false h)
  · exact (bit_and.mp h).1
private def two15_280 (t1 u b d : Nat) : Nat :=
  let d2 := Nat.add d d
  let d4 := Nat.add d2 d2
  let d8 := Nat.add d4 d4
  let d16 := Nat.add d8 d8
  let bd := Nat.shiftRight b d
  let ud := Nat.shiftRight u d
  let b2 := Nat.land b bd
  let u2 := Nat.lor (Nat.land u bd) (Nat.land b ud)
  let t2 := Nat.land u ud
  let b2d := Nat.shiftRight b2 d2
  let u2d := Nat.shiftRight u2 d2
  let b4 := Nat.land b2 b2d
  let u4 := Nat.lor (Nat.land u2 b2d) (Nat.land b2 u2d)
  let t4 := Nat.lor (Nat.lor (Nat.land t2 b2d) (Nat.land b2 (Nat.shiftRight t2 d2))) (Nat.land u2 u2d)
  let b4d := Nat.shiftRight b4 d4
  let u4d := Nat.shiftRight u4 d4
  let b8 := Nat.land b4 b4d
  let u8 := Nat.lor (Nat.land u4 b4d) (Nat.land b4 u4d)
  let t8 := Nat.lor (Nat.lor (Nat.land t4 b4d) (Nat.land b4 (Nat.shiftRight t4 d4))) (Nat.land u4 u4d)
  let b8d := Nat.shiftRight b8 d8
  let u8d := Nat.shiftRight u8 d8
  let u16 := Nat.lor (Nat.land u8 b8d) (Nat.land b8 u8d)
  let t16 := Nat.lor (Nat.lor (Nat.land t8 b8d) (Nat.land b8 (Nat.shiftRight t8 d8))) (Nat.land u8 u8d)
  let st17 := Nat.sub (Nat.shiftLeft t1 (Nat.sub 279 d16)) t1
  let r2 := Nat.land st17 (Nat.lor (Nat.land t16 (Nat.shiftRight b d16)) (Nat.land u16 (Nat.shiftRight u d16)))
  spread16_280 u d d2 d4 d8 d16 r2
private def twoAndThree280 (t1 u b d : Nat) : Nat × Nat :=
  let d2 := Nat.add d d
  let d4 := Nat.add d2 d2
  let d8 := Nat.add d4 d4
  let d16 := Nat.add d8 d8
  let bd := Nat.shiftRight b d
  let ud := Nat.shiftRight u d
  let b2 := Nat.land b bd
  let u2 := Nat.lor (Nat.land u bd) (Nat.land b ud)
  let t2 := Nat.land u ud
  let b2d := Nat.shiftRight b2 d2
  let u2d := Nat.shiftRight u2 d2
  let t2d := Nat.shiftRight t2 d2
  let b4 := Nat.land b2 b2d
  let u4 := Nat.lor (Nat.land u2 b2d) (Nat.land b2 u2d)
  let t4 := Nat.lor (Nat.lor (Nat.land t2 b2d) (Nat.land b2 t2d)) (Nat.land u2 u2d)
  let h4 := Nat.lor (Nat.land t2 u2d) (Nat.land u2 t2d)
  let b4d := Nat.shiftRight b4 d4
  let u4d := Nat.shiftRight u4 d4
  let t4d := Nat.shiftRight t4 d4
  let h4d := Nat.shiftRight h4 d4
  let b8 := Nat.land b4 b4d
  let u8 := Nat.lor (Nat.land u4 b4d) (Nat.land b4 u4d)
  let t8 := Nat.lor (Nat.lor (Nat.land t4 b4d) (Nat.land b4 t4d)) (Nat.land u4 u4d)
  let h8 := Nat.lor (Nat.lor (Nat.land h4 b4d) (Nat.land b4 h4d)) (Nat.lor (Nat.land t4 u4d) (Nat.land u4 t4d))
  let b8d := Nat.shiftRight b8 d8
  let u8d := Nat.shiftRight u8 d8
  let t8d := Nat.shiftRight t8 d8
  let h8d := Nat.shiftRight h8 d8
  let u16 := Nat.lor (Nat.land u8 b8d) (Nat.land b8 u8d)
  let t16 := Nat.lor (Nat.lor (Nat.land t8 b8d) (Nat.land b8 t8d)) (Nat.land u8 u8d)
  let h16 := Nat.lor (Nat.lor (Nat.land h8 b8d) (Nat.land b8 h8d)) (Nat.lor (Nat.land t8 u8d) (Nat.land u8 t8d))
  let bd16 := Nat.shiftRight b d16
  let ud16 := Nat.shiftRight u d16
  let st17 := Nat.sub (Nat.shiftLeft t1 (Nat.sub 279 d16)) t1
  let r2 := Nat.land st17 (Nat.lor (Nat.land t16 bd16) (Nat.land u16 ud16))
  let r3 := Nat.land st17 (Nat.lor (Nat.land h16 bd16) (Nat.land t16 ud16))
  (spread16_280 u d d2 d4 d8 d16 r2, spread16_280 u d d2 d4 d8 d16 r3)
private def gatherP2_ov (t1 u b : Nat) : Nat → Nat → Nat → (Nat × Nat)
  | 0, acc2, ov2 => (acc2, ov2)
  | n + 1, acc2, ov2 =>
    let v2 := two15_280 t1 u b (Nat.add n 1)
    match Nat.beq v2 0 with
    | true => gatherP2_ov t1 u b n acc2 ov2
    | false => gatherP2_ov t1 u b n (Nat.lor acc2 v2) (Nat.lor ov2 (Nat.land acc2 v2))
private theorem gatherP2_ov_sub {t1 u b : Nat} : ∀ n acc2 ov2,
    (∀ i, Bit acc2 i → Bit u i) → (∀ i, Bit ov2 i → Bit u i) →
    (∀ i, Bit (gatherP2_ov t1 u b n acc2 ov2).1 i → Bit u i) ∧
    (∀ i, Bit (gatherP2_ov t1 u b n acc2 ov2).2 i → Bit u i)
  | 0, _, _, h2, ho => ⟨h2, ho⟩
  | n + 1, acc2, ov2, h2, ho => by
    rw [gatherP2_ov]
    split
    · exact gatherP2_ov_sub n acc2 ov2 h2 ho
    · exact gatherP2_ov_sub n _ _
        (fun i h => (bit_or.mp h).elim (h2 i) spread16_280_sub)
        (fun i h => (bit_or.mp h).elim (ho i) (fun h' => h2 i (bit_and.mp h').1))
private def gatherP23_ov (t1 u b : Nat) : Nat → Nat → Nat → Nat → Nat → (Nat × Nat × Nat × Nat)
  | 0, acc2, ov2, acc3, ov3 => (acc2, ov2, acc3, ov3)
  | n + 1, acc2, ov2, acc3, ov3 =>
    let (v2, v3) := twoAndThree280 t1 u b (Nat.add n 1)
    let p2 := match Nat.beq v2 0 with | true => (acc2, ov2) | false => (Nat.lor acc2 v2, Nat.lor ov2 (Nat.land acc2 v2))
    let p3 := match Nat.beq v3 0 with | true => (acc3, ov3) | false => (Nat.lor acc3 v3, Nat.lor ov3 (Nat.land acc3 v3))
    gatherP23_ov t1 u b n p2.1 p2.2 p3.1 p3.2
private theorem gatherP23_ov_sub {t1 u b : Nat} : ∀ n acc2 ov2 acc3 ov3,
    (∀ i, Bit acc2 i → Bit u i) → (∀ i, Bit ov2 i → Bit u i) →
    (∀ i, Bit acc3 i → Bit u i) → (∀ i, Bit ov3 i → Bit u i) →
    let res := gatherP23_ov t1 u b n acc2 ov2 acc3 ov3
    (∀ i, Bit res.1 i → Bit u i) ∧ (∀ i, Bit res.2.1 i → Bit u i) ∧
    (∀ i, Bit res.2.2.1 i → Bit u i) ∧ (∀ i, Bit res.2.2.2 i → Bit u i)
  | 0, _, _, _, _, h2, ho2, h3, ho3 => ⟨h2, ho2, h3, ho3⟩
  | n + 1, acc2, ov2, acc3, ov3, h2, ho2, h3, ho3 => by
    rw [gatherP23_ov]
    have hv2 : ∀ i, Bit (twoAndThree280 t1 u b (Nat.add n 1)).1 i → Bit u i := fun _ => spread16_280_sub
    have hv3 : ∀ i, Bit (twoAndThree280 t1 u b (Nat.add n 1)).2 i → Bit u i := fun _ => spread16_280_sub
    let p2 := match Nat.beq (twoAndThree280 t1 u b (Nat.add n 1)).1 0 with
      | true => (acc2, ov2)
      | false => (Nat.lor acc2 (twoAndThree280 t1 u b (Nat.add n 1)).1, Nat.lor ov2 (Nat.land acc2 (twoAndThree280 t1 u b (Nat.add n 1)).1))
    let p3 := match Nat.beq (twoAndThree280 t1 u b (Nat.add n 1)).2 0 with
      | true => (acc3, ov3)
      | false => (Nat.lor acc3 (twoAndThree280 t1 u b (Nat.add n 1)).2, Nat.lor ov3 (Nat.land acc3 (twoAndThree280 t1 u b (Nat.add n 1)).2))
    have hp2_1 : ∀ i, Bit p2.1 i → Bit u i := by
      dsimp only [p2]; cases Nat.beq (twoAndThree280 t1 u b (Nat.add n 1)).1 0 with
      | true => exact h2
      | false => exact fun i h => (bit_or.mp h).elim (h2 i) (hv2 i)
    have hp2_2 : ∀ i, Bit p2.2 i → Bit u i := by
      dsimp only [p2]; cases Nat.beq (twoAndThree280 t1 u b (Nat.add n 1)).1 0 with
      | true => exact ho2
      | false => exact fun i h => (bit_or.mp h).elim (ho2 i) (fun h' => h2 i (bit_and.mp h').1)
    have hp3_1 : ∀ i, Bit p3.1 i → Bit u i := by
      dsimp only [p3]; cases Nat.beq (twoAndThree280 t1 u b (Nat.add n 1)).2 0 with
      | true => exact h3
      | false => exact fun i h => (bit_or.mp h).elim (h3 i) (hv3 i)
    have hp3_2 : ∀ i, Bit p3.2 i → Bit u i := by
      dsimp only [p3]; cases Nat.beq (twoAndThree280 t1 u b (Nat.add n 1)).2 0 with
      | true => exact ho3
      | false => exact fun i h => (bit_or.mp h).elim (ho3 i) (fun h' => h3 i (bit_and.mp h').1)
    exact gatherP23_ov_sub n p2.1 p2.2 p3.1 p3.2 hp2_1 hp2_2 hp3_1 hp3_2
private def first1 (t1 guard p : Nat) : Nat :=
  let pg := Nat.lor p guard
  Nat.land p (Nat.xor pg (Nat.sub pg t1))
private theorem first1_props {g p : Nat} (hp : ∀ i, Bit p i → Bit (tiles g (low 279)) i) :
    let m := first1 (tiles g 1) (Nat.shiftLeft (tiles g 1) 279) p
    (∀ i, Bit m i → Bit (tiles g (low 279)) i) ∧
    (∀ j y z, j < 2 ^ g → y < 279 → z < 279 → AtBit j m y → AtBit j m z → y = z) := by
  have h := firstPerLane_uniq hp
  exact ⟨fun i hi => hp i (h.1 i hi), h.2⟩
private def pickMaskP2 (t1 M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let (pool2, ov2) := gatherP2_ov t1 u s.2 14 0 0
  let mid := Nat.sub (Nat.shiftLeft t1 190) (Nat.shiftLeft t1 90)
  let guard := Nat.shiftLeft t1 279
  let m_o2m := first1 t1 guard (Nat.land ov2 mid)
  let m_o2  := first1 t1 guard ov2
  let m_p2m := first1 t1 guard (Nat.land pool2 mid)
  let m_p2  := first1 t1 guard pool2
  let m_um  := first1 t1 guard (Nat.land u mid)
  let m_u   := first1 t1 guard u
  let r1 := pickOr280 t1 M m_um m_u
  let r2 := pickOr280 t1 M m_p2 r1
  let r3 := pickOr280 t1 M m_p2m r2
  let r4 := pickOr280 t1 M m_o2 r3
  pickOr280 t1 M m_o2m r4
private def pickMaskP23 (t1 M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let v14 := two15_280 t1 u s.2 14
  let v13 := two15_280 t1 u s.2 13
  let a2_0 := Nat.lor v14 v13
  let o2_0 := Nat.land v14 v13
  let (pool2, ov2, pool3, ov3) := gatherP23_ov t1 u s.2 12 a2_0 o2_0 0 0
  let mid := Nat.sub (Nat.shiftLeft t1 190) (Nat.shiftLeft t1 90)
  let guard := Nat.shiftLeft t1 279
  let p23 := Nat.land pool2 pool3
  let m_o2m := first1 t1 guard (Nat.land ov2 mid)
  let m_o2  := first1 t1 guard ov2
  let m_23m := first1 t1 guard (Nat.land p23 mid)
  let m_23  := first1 t1 guard p23
  let m_p2m := first1 t1 guard (Nat.land pool2 mid)
  let m_p2  := first1 t1 guard pool2
  let m_o3m := first1 t1 guard (Nat.land ov3 mid)
  let m_o3  := first1 t1 guard ov3
  let m_p3m := first1 t1 guard (Nat.land pool3 mid)
  let m_p3  := first1 t1 guard pool3
  let m_um  := first1 t1 guard (Nat.land u mid)
  let m_u   := first1 t1 guard u
  let r1 := pickOr280 t1 M m_um m_u
  let r2 := pickOr280 t1 M m_p3 r1
  let r3 := pickOr280 t1 M m_p3m r2
  let r4 := pickOr280 t1 M m_o3 r3
  let r5 := pickOr280 t1 M m_o3m r4
  let r6 := pickOr280 t1 M m_p2 r5
  let r7 := pickOr280 t1 M m_p2m r6
  let r8 := pickOr280 t1 M m_23 r7
  let r9 := pickOr280 t1 M m_23m r8
  let r10 := pickOr280 t1 M m_o2 r9
  pickOr280 t1 M m_o2m r10
private theorem pickMask_props (usep3 : Bool) (g : Nat) (s : Nat × Nat) :
    let t1 := tiles g 1
    let M := tiles g (low 279)
    let mask := if usep3 then pickMaskP23 t1 M s else pickMaskP2 t1 M s
    (∀ i, Bit mask i → Bit M i) ∧
    (∀ j y z, j < 2 ^ g → y < 279 → z < 279 → AtBit j mask y → AtBit j mask z → y = z) := by
  dsimp only
  let t1 := tiles g 1
  let M := tiles g (low 279)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let mid := Nat.sub (Nat.shiftLeft t1 190) (Nat.shiftLeft t1 90)
  have hu : ∀ i, Bit u i → Bit M i := fun _ h => (bit_and.mp h).1
  have subM : ∀ p, (∀ i, Bit p i → Bit u i) → ∀ i, Bit p i → Bit M i := fun _ hp i h => hu i (hp i h)
  have subMid : ∀ p, (∀ i, Bit p i → Bit M i) → ∀ i, Bit (Nat.land p mid) i → Bit M i :=
    fun _ hp i h => hp i (bit_and.mp h).1
  have hmu := first1_props hu
  have hmum := first1_props (subMid u hu)
  have hr1 := pickOr280_props hmum.1 hmu.1 hmum.2 hmu.2
  cases usep3 with
  | false =>
    dsimp only [pickMaskP2]
    have hg2 := gatherP2_ov_sub (t1 := t1) (u := u) (b := s.2) 14 0 0
      (fun _ h => False.elim (bit_zero_false h)) (fun _ h => False.elim (bit_zero_false h))
    have hp2 := subM _ hg2.1
    have ho2 := subM _ hg2.2
    have hm_p2 := first1_props hp2
    have hm_p2m := first1_props (subMid _ hp2)
    have hm_o2 := first1_props ho2
    have hm_o2m := first1_props (subMid _ ho2)
    have hr2 := pickOr280_props hm_p2.1 hr1.1 hm_p2.2 hr1.2
    have hr3 := pickOr280_props hm_p2m.1 hr2.1 hm_p2m.2 hr2.2
    have hr4 := pickOr280_props hm_o2.1 hr3.1 hm_o2.2 hr3.2
    exact pickOr280_props hm_o2m.1 hr4.1 hm_o2m.2 hr4.2
  | true =>
    dsimp only [pickMaskP23]
    have hv14 : ∀ i, Bit (two15_280 t1 u s.2 14) i → Bit u i := fun _ => spread16_280_sub
    have hv13 : ∀ i, Bit (two15_280 t1 u s.2 13) i → Bit u i := fun _ => spread16_280_sub
    have ha20 : ∀ i, Bit (Nat.lor (two15_280 t1 u s.2 14) (two15_280 t1 u s.2 13)) i → Bit u i :=
      fun i h => (bit_or.mp h).elim (hv14 i) (hv13 i)
    have ho20 : ∀ i, Bit (Nat.land (two15_280 t1 u s.2 14) (two15_280 t1 u s.2 13)) i → Bit u i :=
      fun i h => hv14 i (bit_and.mp h).1
    have hg23 := gatherP23_ov_sub (t1 := t1) (u := u) (b := s.2) 12 _ _ 0 0 ha20 ho20
      (fun _ h => False.elim (bit_zero_false h)) (fun _ h => False.elim (bit_zero_false h))
    have hp2 := subM _ hg23.1
    have ho2 := subM _ hg23.2.1
    have hp3 := subM _ hg23.2.2.1
    have ho3 := subM _ hg23.2.2.2
    let res23 := gatherP23_ov t1 u s.2 12 (Nat.lor (two15_280 t1 u s.2 14) (two15_280 t1 u s.2 13)) (Nat.land (two15_280 t1 u s.2 14) (two15_280 t1 u s.2 13)) 0 0
    have hp23 : ∀ i, Bit (Nat.land res23.1 res23.2.2.1) i → Bit M i := fun i h => hp2 i (bit_and.mp h).1
    have hm_p3 := first1_props hp3
    have hm_p3m := first1_props (subMid _ hp3)
    have hm_o3 := first1_props ho3
    have hm_o3m := first1_props (subMid _ ho3)
    have hm_p2 := first1_props hp2
    have hm_p2m := first1_props (subMid _ hp2)
    have hm_23 := first1_props hp23
    have hm_23m := first1_props (subMid _ hp23)
    have hm_o2 := first1_props ho2
    have hm_o2m := first1_props (subMid _ ho2)
    have hr2 := pickOr280_props hm_p3.1 hr1.1 hm_p3.2 hr1.2
    have hr3 := pickOr280_props hm_p3m.1 hr2.1 hm_p3m.2 hr2.2
    have hr4 := pickOr280_props hm_o3.1 hr3.1 hm_o3.2 hr3.2
    have hr5 := pickOr280_props hm_o3m.1 hr4.1 hm_o3m.2 hr4.2
    have hr6 := pickOr280_props hm_p2.1 hr5.1 hm_p2.2 hr5.2
    have hr7 := pickOr280_props hm_p2m.1 hr6.1 hm_p2m.2 hr6.2
    have hr8 := pickOr280_props hm_23.1 hr7.1 hm_23.2 hr7.2
    have hr9 := pickOr280_props hm_23m.1 hr8.1 hm_23m.2 hr8.2
    have hr10 := pickOr280_props hm_o2.1 hr9.1 hm_o2.2 hr9.2
    exact pickOr280_props hm_o2m.1 hr10.1 hm_o2m.2 hr10.2
private def unres280 (t1 a : Nat) (s : Nat × Nat) : Nat :=
  Nat.land a (Nat.xor a (hasAny280 t1 (Nat.land s.1 s.2)))
private theorem unres280_bit {g j a : Nat} {c : Nat → Bool} {s : Nat × Nat}
    (hj : j < 2 ^ g) (hs : StateOk g j c s) (ha : Bit a (280 * j)) :
    Bit (unres280 (tiles g 1) a s) (280 * j) := by
  unfold unres280
  apply bit_and.mpr; refine ⟨ha, ?_⟩
  have hno : ¬ Bit (hasAny280 (tiles g 1) (Nat.land s.1 s.2)) (280 * j) := by
    intro h
    rcases (hasAny280_bit hj (Nat.land s.1 s.2)).mp h with ⟨w, hw, hwbit⟩
    have ⟨hr, hb⟩ := bit_and.mp hwbit
    have h1 := hs.1 w hw hr
    have h2 := hs.2.1 w hw hb
    rw [h1] at h2; exact Bool.noConfusion h2
  rw [Bit, testBit_xor', show a.testBit (280 * j) = true from ha]
  cases hd : (hasAny280 (tiles g 1) (Nat.land s.1 s.2)).testBit (280 * j) with
  | false => rfl
  | true => exact absurd hd hno
private theorem nonzero_mask {a i : Nat} (ha : Bit a i) : Nat.beq a 0 = false := by
  cases h : Nat.beq a 0 with
  | false => rfl
  | true =>
    have ha0 : a = 0 := Nat.beq_eq.mp h
    rw [ha0] at ha; exact absurd ha bit_zero_false
private def active280 (t1 n : Nat) : Nat := Nat.land t1 (low (Nat.mul 280 n))
private theorem active280_bit {g n j : Nat} (hj : j < 2 ^ g) (hjn : j < n) :
    Bit (active280 (tiles g 1) n) (280 * j) := by
  unfold active280
  apply bit_and.mpr
  have h0 : Bit (tiles g 1) (280 * j + 0) := (tile_bit g one_lt_280 hj (by decide : 0 < 280)).mpr rfl
  refine ⟨Nat.add_zero (280 * j) ▸ h0, bit_low.mpr (by change 280 * j < 280 * n; omega)⟩
private theorem active280_step {g a j k : Nat} (hk : k = j ∨ k = j + 2 ^ g) (ha : Bit a (280 * j)) :
    Bit (Nat.lor a (Nat.shiftLeft a (Nat.shiftLeft 280 g))) (280 * k) := by
  rw [tiles_shift_eq, bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl ha
  · exact Or.inr ⟨by omega, by simpa only [show 280 * (j + 2 ^ g) - 280 * 2 ^ g = 280 * j by omega] using ha⟩
private theorem unres280_sub {g a : Nat} {s : Nat × Nat} (ha : ∀ i, Bit a i → Bit (tiles g 1) i) :
    ∀ i, Bit (unres280 (tiles g 1) a s) i → Bit (tiles g 1) i :=
  fun i h => ha i (bit_and.mp h).1
private theorem active280_sub {g n : Nat} : ∀ i, Bit (active280 (tiles g 1) n) i → Bit (tiles g 1) i :=
  fun _ h => (bit_and.mp h).1
private structure Lanes where
  count : Nat
  red : Nat
  blue : Nat
private def K0 : Nat := low 280
private def K1 : Nat := low 560
private def K2 : Nat := low 1120
private def K3 : Nat := low 2240
private def K4 : Nat := low 4480
private def K5 : Nat := low 8960
private def K6 : Nat := low 17920
private def K7 : Nat := low 35840
private def K8 : Nat := low 71680
private def K9 : Nat := low 143360
private def K10 : Nat := low 286720
private def K11 : Nat := low 573440
private def K12 : Nat := low 1146880
private def K13 : Nat := low 2293760
private def K14 : Nat := low 4587520
private def lowTab : Nat → Nat
  | 0 => K0 | 1 => K1 | 2 => K2 | 3 => K3 | 4 => K4 | 5 => K5 | 6 => K6
  | 7 => K7 | 8 => K8 | 9 => K9 | 10 => K10 | 11 => K11 | 12 => K12 | 13 => K13 | 14 => K14
  | k => low (Nat.shiftLeft 280 k)
private theorem lowTab_eq (g : Nat) : lowTab g = low (280 * 2 ^ g) := by
  match g with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl
  | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl | 13 => rfl | 14 => rfl
  | k + 15 => exact congrArg low (tiles_shift_eq (k + 15))
private def T0 : Nat := tiles 0 1
private def T1 : Nat := tiles 1 1
private def T2 : Nat := tiles 2 1
private def T3 : Nat := tiles 3 1
private def T4 : Nat := tiles 4 1
private def T5 : Nat := tiles 5 1
private def T6 : Nat := tiles 6 1
private def T7 : Nat := tiles 7 1
private def T8 : Nat := tiles 8 1
private def T9 : Nat := tiles 9 1
private def T10 : Nat := tiles 10 1
private def T11 : Nat := tiles 11 1
private def T12 : Nat := tiles 12 1
private def T13 : Nat := tiles 13 1
private def T14 : Nat := tiles 14 1
private def t1Tab : Nat → Nat
  | 0 => T0 | 1 => T1 | 2 => T2 | 3 => T3 | 4 => T4 | 5 => T5 | 6 => T6
  | 7 => T7 | 8 => T8 | 9 => T9 | 10 => T10 | 11 => T11 | 12 => T12 | 13 => T13 | 14 => T14
  | k => tiles k 1
private theorem t1Tab_eq (g : Nat) : t1Tab g = tiles g 1 := by
  match g with
  | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl | 5 => rfl | 6 => rfl
  | 7 => rfl | 8 => rfl | 9 => rfl | 10 => rfl | 11 => rfl | 12 => rfl | 13 => rfl | 14 => rfl
  | _ + 15 => rfl
private def prefixSumAux (maskAll : Nat) : Nat → Nat → Nat → Nat
  | 0, _, v => v
  | k + 1, step, v =>
    let v' := Nat.land (Nat.add v (Nat.shiftLeft v step)) maskAll
    prefixSumAux maskAll k (Nat.add step step) v'
private def routeStage (t1 : Nat) : Nat → Nat → Nat → Nat → Nat → Nat → (Nat × Nat)
  | 0, _, _, r, bl, _ => (r, bl)
  | rem + 1, bbit, sh, r, bl, exc =>
    let mb := Nat.land (Nat.shiftRight exc bbit) t1
    match Nat.beq mb 0 with
    | true => routeStage t1 rem (Nat.add bbit 1) (Nat.add sh sh) r bl exc
    | false =>
      let M := Nat.sub (Nat.shiftLeft mb 279) mb
      let Me := Nat.sub (Nat.shiftLeft mb 16) mb
      let rMove := Nat.land r M
      let rStay := Nat.xor r rMove
      let r' := Nat.lor rStay (Nat.shiftRight rMove sh)
      let bMove := Nat.land bl M
      let bStay := Nat.xor bl bMove
      let bl' := Nat.lor bStay (Nat.shiftRight bMove sh)
      let eMove := Nat.land exc Me
      let eStay := Nat.xor exc eMove
      let exc' := Nat.lor eStay (Nat.shiftRight eMove sh)
      routeStage t1 rem (Nat.add bbit 1) (Nat.add sh sh) r' bl' exc'
private def compactSWAR (g t1 a : Nat) (s : Nat × Nat) : Lanes :=
  match Nat.beq a 0 with
  | true => ⟨0, 0, 0⟩
  | false =>
    match Nat.beq a t1 with
    | true => ⟨Nat.shiftLeft 1 g, s.1, s.2⟩
    | false =>
      let dead := Nat.xor t1 a
      let maskAll := lowTab g
      let inc := prefixSumAux maskAll g 280 dead
      let lastOff := Nat.mul 280 (Nat.sub (Nat.shiftLeft 1 g) 1)
      let totDead := Nat.shiftRight inc lastOff
      let liveCnt := Nat.sub (Nat.shiftLeft 1 g) totDead
      let actM := Nat.sub (Nat.shiftLeft a 279) a
      let actE := Nat.sub (Nat.shiftLeft a 16) a
      let exc := Nat.land (Nat.sub inc dead) actE
      let (r', b') := routeStage t1 g 0 280 (Nat.land s.1 actM) (Nat.land s.2 actM) exc
      ⟨liveCnt, r', b'⟩
private def laneVal (v q : Nat) : Nat := Nat.land (Nat.shiftRight v (280 * q)) (low 280)
private theorem laneVal_lt (v q : Nat) : laneVal v q < 2 ^ 280 :=
  Nat.lt_of_le_of_lt Nat.and_le_right (low_lt_pow2 280)
private theorem laneVal_testBit (v q x : Nat) (hx : x < 280) :
    (laneVal v q).testBit x = v.testBit (280 * q + x) := by
  unfold laneVal
  change ((v >>> (280 * q)) &&& low 280).testBit x = _
  rw [Nat.testBit_and, show (low 280).testBit x = true from bit_low.mpr hx, Bool.and_true, Nat.testBit_shiftRight]
private theorem laneVal_eq_of_ge {v n q : Nat} (hv : v < 2 ^ (280 * n)) (hq : n ≤ q) : laneVal v q = 0 := by
  apply Nat.eq_of_testBit_eq; intro x; rw [Nat.zero_testBit]
  by_cases hx : x < 280
  · rw [laneVal_testBit v q x hx]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hv (pow2_le_pow2 (280 * n) (280 * q + x) (by omega)))
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt v q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))
private theorem laneVal_land_low (v n q : Nat) :
    laneVal (Nat.land v (low (280 * n))) q = if q < n then laneVal v q else 0 := by
  apply Nat.eq_of_testBit_eq; intro x
  by_cases hx : x < 280
  · rw [laneVal_testBit _ q x hx]
    change (v &&& low (280 * n)).testBit (280 * q + x) = _
    rw [Nat.testBit_and]
    by_cases hq : q < n
    · rw [if_pos hq, show (low (280 * n)).testBit (280 * q + x) = true from bit_low.mpr (by omega),
          Bool.and_true, laneVal_testBit v q x hx]
    · rw [if_neg hq, Nat.zero_testBit]
      have hf : (low (280 * n)).testBit (280 * q + x) = false := by
        cases hb : (low (280 * n)).testBit (280 * q + x) with
        | false => rfl
        | true => have := bit_low.mp hb; omega
      rw [hf, Bool.and_false]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt _ q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))]
    split
    · exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt v q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))).symm
    · rw [Nat.zero_testBit]
private theorem laneVal_shl (v s q : Nat) :
    laneVal (Nat.shiftLeft v (280 * s)) q = if q < s then 0 else laneVal v (q - s) := by
  apply Nat.eq_of_testBit_eq; intro x
  by_cases hx : x < 280
  · rw [laneVal_testBit _ q x hx]
    change (v <<< (280 * s)).testBit (280 * q + x) = _
    rw [Nat.testBit_shiftLeft]
    by_cases hq : q < s
    · rw [if_pos hq, Nat.zero_testBit]
      have hnot : ¬ 280 * s ≤ 280 * q + x := by omega
      simp only [hnot, decide_false, Bool.false_and]
    · rw [if_neg hq, laneVal_testBit v (q - s) x hx]
      have hle : 280 * s ≤ 280 * q + x := by omega
      simp only [hle, decide_true, Bool.true_and, show 280 * q + x - 280 * s = 280 * (q - s) + x by omega]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt _ q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))]
    split
    · rw [Nat.zero_testBit]
    · exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt v (q - s)) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))).symm
private theorem laneVal_shr (v s q : Nat) :
    laneVal (Nat.shiftRight v (280 * s)) q = laneVal v (q + s) := by
  apply Nat.eq_of_testBit_eq; intro x
  by_cases hx : x < 280
  · rw [laneVal_testBit _ q x hx, laneVal_testBit v (q + s) x hx]
    change (v >>> (280 * s)).testBit (280 * q + x) = _
    rw [Nat.testBit_shiftRight, show 280 * s + (280 * q + x) = 280 * (q + s) + x by omega]
  · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt _ q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt v (q + s)) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))]
private theorem laneVal_lor (a b q : Nat) : laneVal (Nat.lor a b) q = Nat.lor (laneVal a q) (laneVal b q) := by
  apply Nat.eq_of_testBit_eq; intro x
  by_cases hx : x < 280
  · change _ = (laneVal a q ||| laneVal b q).testBit x
    rw [laneVal_testBit _ q x hx, Nat.testBit_or, laneVal_testBit a q x hx, laneVal_testBit b q x hx]
    change (a ||| b).testBit _ = _; rw [Nat.testBit_or]
  · change _ = (laneVal a q ||| laneVal b q).testBit x
    rw [Nat.testBit_or,
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt _ q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt a q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt b q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))]; rfl
private theorem laneVal_land (a b q : Nat) : laneVal (Nat.land a b) q = Nat.land (laneVal a q) (laneVal b q) := by
  apply Nat.eq_of_testBit_eq; intro x
  by_cases hx : x < 280
  · change _ = (laneVal a q &&& laneVal b q).testBit x
    rw [laneVal_testBit _ q x hx, Nat.testBit_and, laneVal_testBit a q x hx, laneVal_testBit b q x hx]
    change (a &&& b).testBit _ = _; rw [Nat.testBit_and]
  · change _ = (laneVal a q &&& laneVal b q).testBit x
    rw [Nat.testBit_and,
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt _ q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt a q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))]; rfl
private theorem laneVal_xor (a b q : Nat) : laneVal (Nat.xor a b) q = Nat.xor (laneVal a q) (laneVal b q) := by
  apply Nat.eq_of_testBit_eq; intro x
  by_cases hx : x < 280
  · change _ = (laneVal a q ^^^ laneVal b q).testBit x
    rw [laneVal_testBit _ q x hx, Nat.testBit_xor, laneVal_testBit a q x hx, laneVal_testBit b q x hx]
    change (a ^^^ b).testBit _ = _; rw [Nat.testBit_xor]
  · change _ = (laneVal a q ^^^ laneVal b q).testBit x
    rw [Nat.testBit_xor,
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt _ q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt a q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt b q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))]; rfl
private theorem and_low_eq_mod (v k : Nat) : Nat.land v (low k) = v % 2 ^ k := by
  change (v &&& ((1 <<< k) - 1)) = v % 2 ^ k
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]
private theorem laneVal_zero_eq_mod (v : Nat) : laneVal v 0 = v % 2 ^ 280 := by
  unfold laneVal; rw [Nat.mul_zero]
  have hz : Nat.shiftRight v 0 = v := Nat.shiftRight_zero
  rw [hz]; exact and_low_eq_mod v 280
private theorem decomp_pow2 (v k : Nat) : v = v % 2 ^ k + Nat.shiftRight v k * 2 ^ k := by
  rw [shr_eq, Nat.mul_comm]; exact (Nat.mod_add_div v (2 ^ k)).symm
private theorem decomp_lane (v : Nat) : v = laneVal v 0 + Nat.shiftRight v 280 * 2 ^ 280 := by
  rw [laneVal_zero_eq_mod]; exact decomp_pow2 v 280
private theorem shr_add_mul_pow2 (k : Nat) {x y q : Nat} (hx : x = y + q * 2 ^ k) (hy : y < 2 ^ k) :
    Nat.shiftRight x k = q := by
  rw [shr_eq, hx, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hy, Nat.zero_add]
private theorem shr_lt_pow2_mul (k m : Nat) {v : Nat} (hv : v < 2 ^ (k + m)) :
    Nat.shiftRight v k < 2 ^ m := by
  rw [Nat.pow_add] at hv; rw [shr_eq]; exact Nat.div_lt_of_lt_mul hv
private theorem laneVal_add_all : ∀ (q a b : Nat),
    (∀ i ≤ q, laneVal a i + laneVal b i < 2 ^ 280) →
    laneVal (a + b) q = laneVal a q + laneVal b q
  | 0, a, b, h => by
    have h0 := h 0 (Nat.le_refl 0)
    have ha := decomp_lane a; have hb := decomp_lane b
    have hab : a + b = (laneVal a 0 + laneVal b 0) + (Nat.shiftRight a 280 + Nat.shiftRight b 280) * 2 ^ 280 := by
      rw [Nat.add_mul]; generalize 2 ^ 280 = P at ha hb ⊢; omega
    rw [laneVal_zero_eq_mod, hab, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h0]
  | q + 1, a, b, h => by
    have h0 := h 0 (Nat.zero_le _)
    have ha := decomp_lane a; have hb := decomp_lane b
    have hab : a + b = (laneVal a 0 + laneVal b 0) + (Nat.shiftRight a 280 + Nat.shiftRight b 280) * 2 ^ 280 := by
      rw [Nat.add_mul]; generalize 2 ^ 280 = P at ha hb ⊢; omega
    have hdiv : Nat.shiftRight (a + b) 280 = Nat.shiftRight a 280 + Nat.shiftRight b 280 :=
      shr_add_mul_pow2 280 hab h0
    have hstep : ∀ v i, laneVal v (i + 1) = laneVal (Nat.shiftRight v 280) i := fun v i => by
      have := laneVal_shr v 1 i; rw [Nat.mul_one] at this; exact this.symm
    rw [hstep (a + b) q, hdiv, hstep a q, hstep b q]
    exact laneVal_add_all q (Nat.shiftRight a 280) (Nat.shiftRight b 280) (fun i hi => by
      rw [← hstep a i, ← hstep b i]; exact h (i + 1) (by omega))
private theorem le_of_laneVal_le : ∀ (n a b : Nat),
    a < 2 ^ (280 * n) → b < 2 ^ (280 * n) →
    (∀ i, i < n → laneVal b i ≤ laneVal a i) → b ≤ a
  | 0, a, b, ha, hb, _ => by rw [Nat.mul_zero, Nat.pow_zero] at ha hb; omega
  | n + 1, a, b, ha, hb, h => by
    have h0 := h 0 (Nat.zero_lt_succ n)
    have hsh_lt : ∀ v, v < 2 ^ (280 * (n + 1)) → Nat.shiftRight v 280 < 2 ^ (280 * n) := fun v hv => by
      have h280 : 280 * (n + 1) = 280 + 280 * n := by omega
      rw [h280] at hv; exact shr_lt_pow2_mul 280 (280 * n) hv
    have hstep : ∀ v i, laneVal (Nat.shiftRight v 280) i = laneVal v (i + 1) := fun v i => by
      have := laneVal_shr v 1 i; rw [Nat.mul_one] at this; exact this
    have ih := le_of_laneVal_le n (Nat.shiftRight a 280) (Nat.shiftRight b 280) (hsh_lt a ha) (hsh_lt b hb)
      (fun i hi => by rw [hstep a i, hstep b i]; exact h (i + 1) (by omega))
    have ha_d := decomp_lane a; have hb_d := decomp_lane b
    have hm := Nat.mul_le_mul_right (2 ^ 280) ih
    generalize 2 ^ 280 = P at ha_d hb_d hm; omega
private theorem laneVal_sub_all : ∀ (n a b : Nat),
    a < 2 ^ (280 * n) → b < 2 ^ (280 * n) →
    (∀ i, i < n → laneVal b i ≤ laneVal a i) →
    ∀ q, q < n → laneVal (a - b) q = laneVal a q - laneVal b q
  | 0, _, _, _, _, _, _, hq => by omega
  | n + 1, a, b, ha, hb, h, q, hq => by
    have h0 := h 0 (Nat.zero_lt_succ n)
    have hsh_lt : ∀ v, v < 2 ^ (280 * (n + 1)) → Nat.shiftRight v 280 < 2 ^ (280 * n) := fun v hv => by
      have h280 : 280 * (n + 1) = 280 + 280 * n := by omega
      rw [h280] at hv; exact shr_lt_pow2_mul 280 (280 * n) hv
    have hstep : ∀ v i, laneVal (Nat.shiftRight v 280) i = laneVal v (i + 1) := fun v i => by
      have := laneVal_shr v 1 i; rw [Nat.mul_one] at this; exact this
    have hge : Nat.shiftRight b 280 ≤ Nat.shiftRight a 280 :=
      le_of_laneVal_le n _ _ (hsh_lt a ha) (hsh_lt b hb) (fun i hi => by rw [hstep a i, hstep b i]; exact h (i + 1) (by omega))
    have ha_d := decomp_lane a; have hb_d := decomp_lane b
    have hab : a - b = (laneVal a 0 - laneVal b 0) + (Nat.shiftRight a 280 - Nat.shiftRight b 280) * 2 ^ 280 := by
      have hm := Nat.mul_le_mul_right (2 ^ 280) hge
      rw [Nat.sub_mul]; generalize 2 ^ 280 = P at ha_d hb_d hm ⊢; omega
    have hlt0 : laneVal a 0 - laneVal b 0 < 2 ^ 280 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (laneVal_lt a 0)
    cases q with
    | zero =>
      rw [laneVal_zero_eq_mod, hab, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt0]
    | succ q' =>
      have hdiv : Nat.shiftRight (a - b) 280 = Nat.shiftRight a 280 - Nat.shiftRight b 280 :=
        shr_add_mul_pow2 280 hab hlt0
      rw [← hstep (a - b) q', hdiv, ← hstep a q', ← hstep b q']
      exact laneVal_sub_all n _ _ (hsh_lt a ha) (hsh_lt b hb)
        (fun i hi => by rw [hstep a i, hstep b i]; exact h (i + 1) (by omega)) q' (by omega)
private def deadPrefix (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => deadPrefix a n + (if a.testBit (280 * n) then 0 else 1)
private theorem deadPrefix_le (a : Nat) : ∀ n, deadPrefix a n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by rw [deadPrefix]; have := deadPrefix_le a n; split <;> omega
private theorem deadPrefix_mono (a : Nat) : ∀ {m n}, m ≤ n → deadPrefix a m ≤ deadPrefix a n := by
  intro m n h
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    exact hm ▸ Nat.le_refl (deadPrefix a 0)
  | succ n ih =>
    by_cases hmn : m ≤ n
    · rw [deadPrefix]; have := ih hmn; split <;> omega
    · have hme : m = n + 1 := by omega
      exact hme ▸ Nat.le_refl (deadPrefix a (n + 1))
private theorem deadPrefix_diff_le (a : Nat) : ∀ {m n}, m ≤ n → deadPrefix a n - deadPrefix a m ≤ n - m := by
  intro m n h
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    rw [hm]; exact Nat.le_refl 0
  | succ n ih =>
    by_cases hmn : m ≤ n
    · rw [deadPrefix]; have := ih hmn; have := deadPrefix_mono a hmn; split <;> omega
    · have hme : m = n + 1 := by omega
      rw [hme]; omega
private theorem deadPrefix_diff_lt {a m n : Nat} (hmn : m < n) (hm : Bit a (280 * m)) :
    deadPrefix a n - deadPrefix a m < n - m := by
  have h1 : deadPrefix a (m + 1) = deadPrefix a m := by
    rw [deadPrefix, show a.testBit (280 * m) = true from hm]; simp only [↓reduceIte, Nat.add_zero]
  have h2 := deadPrefix_diff_le a (show m + 1 ≤ n by omega)
  have h3 := deadPrefix_mono a (show m + 1 ≤ n by omega)
  omega
private theorem pos_strict_mono {a q1 q2 bbit : Nat} (hq : q1 < q2) (h1 : Bit a (280 * q1)) :
    q1 - deadPrefix a q1 % 2 ^ bbit < q2 - deadPrefix a q2 % 2 ^ bbit := by
  have hle1 : deadPrefix a q1 ≤ q1 := deadPrefix_le a q1
  have hle2 : deadPrefix a q2 ≤ q2 := deadPrefix_le a q2
  have hmono : deadPrefix a q1 ≤ deadPrefix a q2 := deadPrefix_mono a (by omega)
  have hlt : deadPrefix a q2 - deadPrefix a q1 < q2 - q1 := deadPrefix_diff_lt hq h1
  have hdiv : deadPrefix a q1 / 2 ^ bbit ≤ deadPrefix a q2 / 2 ^ bbit := Nat.div_le_div_right hmono
  have hde1 := Nat.div_add_mod (deadPrefix a q1) (2 ^ bbit)
  have hde2 := Nat.div_add_mod (deadPrefix a q2) (2 ^ bbit)
  have hmul : 2 ^ bbit * (deadPrefix a q1 / 2 ^ bbit) ≤ 2 ^ bbit * (deadPrefix a q2 / 2 ^ bbit) :=
    Nat.mul_le_mul_left _ hdiv
  have hmod1 : deadPrefix a q1 % 2 ^ bbit ≤ deadPrefix a q1 := Nat.mod_le _ _
  have hmod2 : deadPrefix a q2 % 2 ^ bbit ≤ deadPrefix a q2 := Nat.mod_le _ _
  omega
private theorem laneVal_broadcast {g h K q : Nat} (hh : ∀ i, Bit h i → Bit (tiles g 1) i)
    (hK : K ≤ 279) (hq : q < 2 ^ g) :
    laneVal (Nat.sub (Nat.shiftLeft h K) h) q = if h.testBit (280 * q) then low K else 0 := by
  have hlt_h : h < 2 ^ (280 * 2 ^ g) := Nat.lt_of_le_of_lt (le_of_sub_bits hh) (tiles_bound g one_lt_280)
  have hlane_h : ∀ i, i < 2 ^ g → laneVal h i = if h.testBit (280 * i) then 1 else 0 := by
    intro i hi
    apply Nat.eq_of_testBit_eq; intro x
    by_cases hx : x < 280
    · rw [laneVal_testBit h i x hx]
      cases x with
      | zero =>
        rw [Nat.add_zero]; cases h.testBit (280 * i) <;> rfl
      | succ x' =>
        have hfalse : h.testBit (280 * i + (x' + 1)) = false := by
          cases hb : h.testBit (280 * i + (x' + 1)) with
          | false => rfl
          | true =>
            have ht := hh _ hb
            rw [tile_bit g one_lt_280 hi (by omega)] at ht
            have : (1 : Nat).testBit (x' + 1) = false := by
              simp only [Nat.testBit_succ, Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_testBit]
            rw [Bit, this] at ht; exact Bool.noConfusion ht
        rw [hfalse]
        cases h.testBit (280 * i) with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
        | true => simp only [↓reduceIte, Nat.testBit_succ, Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_testBit]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt h i) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))]
      cases h.testBit (280 * i) with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
      | true => exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le one_lt_280 (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))).symm
  have hsh_lane : ∀ i, i < 2 ^ g → laneVal (Nat.shiftLeft h K) i = if h.testBit (280 * i) then 2 ^ K else 0 := by
    intro i hi
    apply Nat.eq_of_testBit_eq; intro x
    by_cases hx : x < 280
    · rw [laneVal_testBit _ i x hx]
      change (h <<< K).testBit (280 * i + x) = _
      rw [Nat.testBit_shiftLeft]
      by_cases hKx : K ≤ x
      · have hle : K ≤ 280 * i + x := by omega
        simp only [hle, decide_true, Bool.true_and, show 280 * i + x - K = 280 * i + (x - K) by omega]
        rw [← laneVal_testBit h i (x - K) (by omega), hlane_h i hi]
        cases h.testBit (280 * i) with
        | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
        | true =>
          simp only [↓reduceIte]
          by_cases hxeq : x = K
          · subst hxeq; rw [Nat.sub_self, Nat.testBit_two_pow_self]; rfl
          · have hgt : 0 < x - K := by omega
            have h1 : (1 : Nat).testBit (x - K) = false := by
              cases hq' : x - K with
              | zero => omega
              | succ r => simp only [Nat.testBit_succ, Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_testBit]
            have h2 : (2 ^ K).testBit x = false := by
              rw [Nat.testBit_two_pow, decide_eq_false (by omega)]
            rw [h1, h2]
      · have hxlt : x < K := Nat.lt_of_not_le hKx
        have h2f : (if h.testBit (280 * i) = true then 2 ^ K else 0).testBit x = false := by
          cases h.testBit (280 * i) with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
          | true => simp only [↓reduceIte, Nat.testBit_two_pow]; exact decide_eq_false (by omega)
        rw [h2f]
        by_cases hle : K ≤ 280 * i + x
        · simp only [hle, decide_true, Bool.true_and]
          have hipos : 0 < i := by omega
          have hprev : 280 * i + x - K = 280 * (i - 1) + (280 + x - K) := by omega
          rw [hprev, ← laneVal_testBit h (i - 1) (280 + x - K) (by omega), hlane_h (i - 1) (by omega)]
          have hnz : 0 < 280 + x - K := by omega
          cases h.testBit (280 * (i - 1)) with
          | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
          | true =>
            simp only [↓reduceIte]
            cases hq' : 280 + x - K with
            | zero => omega
            | succ r => simp only [Nat.testBit_succ, Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_testBit]
        · simp only [hle, decide_false, Bool.false_and]
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt _ i) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))]
      cases h.testBit (280 * i) with
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit]
      | true =>
        simp only [↓reduceIte]
        have hlt280 : 2 ^ K < 2 ^ 280 := pow2_lt_pow2 K 280 (by omega)
        exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt280 (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))).symm
  have hsh_lt : Nat.shiftLeft h K < 2 ^ (280 * 2 ^ g) := by
    have hsub : ∀ i, Bit (Nat.shiftLeft h K) i → i < 280 * 2 ^ g := by
      intro i hi
      have ⟨hle, hbit⟩ := bit_up.mp hi
      have ht := hh _ hbit
      have hlt : i - K < 280 * 2 ^ g := by
        apply Decidable.byContradiction; intro hge
        exact testBit_ge_false (tiles_bound g one_lt_280) (Nat.le_of_not_lt hge) ht
      have hmod : (i - K) % 280 = 0 := by
        rw [show i - K = 280 * ((i - K) / 280) + (i - K) % 280 by omega,
            tile_bit g one_lt_280 (by omega) (Nat.mod_lt _ (by decide))] at ht
        apply Decidable.byContradiction; intro hne
        cases hm : (i - K) % 280 with
        | zero => exact hne hm
        | succ r =>
          rw [hm] at ht
          have : (1 : Nat).testBit (r + 1) = false := by
            simp only [Nat.testBit_succ, Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_testBit]
          rw [Bit, this] at ht; exact Bool.noConfusion ht
      omega
    have hle_low : Nat.shiftLeft h K ≤ low (280 * 2 ^ g) := le_of_sub_bits (fun i hi => bit_low.mpr (hsub i hi))
    exact Nat.lt_of_le_of_lt hle_low (low_lt_pow2 _)
  have hsub := laneVal_sub_all (2 ^ g) (Nat.shiftLeft h K) h hsh_lt hlt_h (fun i hi => by
    rw [hsh_lane i hi, hlane_h i hi]
    cases h.testBit (280 * i) with
    | false => exact Nat.le_refl 0
    | true => exact Nat.one_le_two_pow) q hq
  change laneVal (Nat.shiftLeft h K - h) q = _
  rw [hsub, hsh_lane q hq, hlane_h q hq]
  cases h.testBit (280 * q) with
  | false => rfl
  | true => simp only [↓reduceIte]; change 2 ^ K - 1 = (1 <<< K) - 1; rw [Nat.shiftLeft_eq, Nat.one_mul]
private theorem prefixSumAux_spec (g a : Nat) (hg : g ≤ 14) (ha : ∀ i, Bit a i → Bit (tiles g 1) i) :
    ∀ k s v, k + s = g → v < 2 ^ (280 * 2 ^ g) →
      (∀ q, q < 2 ^ g → laneVal v q = deadPrefix a (q + 1) - deadPrefix a (q + 1 - 2 ^ s)) →
      let res := prefixSumAux (low (280 * 2 ^ g)) k (280 * 2 ^ s) v
      res < 2 ^ (280 * 2 ^ g) ∧ ∀ q, q < 2 ^ g → laneVal res q = deadPrefix a (q + 1)
  | 0, s, v, hks, hv, hlv => by
    have hs : s = g := by omega
    subst hs
    rw [prefixSumAux]; refine ⟨hv, fun q hq => ?_⟩
    rw [hlv q hq, show q + 1 - 2 ^ s = 0 by omega, deadPrefix, Nat.sub_zero]
  | k + 1, s, v, hks, hv, hlv => by
    rw [prefixSumAux]
    have hstep_eq : Nat.add (280 * 2 ^ s) (280 * 2 ^ s) = 280 * 2 ^ (s + 1) := by
      rw [Nat.pow_succ]; change 280 * 2 ^ s + 280 * 2 ^ s = _; omega
    rw [hstep_eq]
    let v' := Nat.land (Nat.add v (Nat.shiftLeft v (280 * 2 ^ s))) (low (280 * 2 ^ g))
    have hv'_lt : v' < 2 ^ (280 * 2 ^ g) := Nat.lt_of_le_of_lt Nat.and_le_right (low_lt_pow2 _)
    have h2s_lt : 2 ^ s + 2 ^ s < 2 ^ 280 := by
      have h1 : 2 ^ (s + 1) ≤ 2 ^ 14 := pow2_le_pow2 (s + 1) 14 (by omega)
      have h2 : 2 ^ 14 < 2 ^ 280 := pow2_lt_pow2 14 280 (by decide)
      rw [Nat.pow_succ] at h1; omega
    have hlv' : ∀ q, q < 2 ^ g → laneVal v' q = deadPrefix a (q + 1) - deadPrefix a (q + 1 - 2 ^ (s + 1)) := by
      intro q hq
      dsimp only [v']
      rw [laneVal_land_low, if_pos hq]
      change laneVal (v + Nat.shiftLeft v (280 * 2 ^ s)) q = _
      have hno_ov : ∀ i ≤ q, laneVal v i + laneVal (Nat.shiftLeft v (280 * 2 ^ s)) i < 2 ^ 280 := by
        intro i hi
        have h1 : laneVal v i ≤ 2 ^ s := by
          rw [hlv i (by omega)]
          have hd := deadPrefix_diff_le a (show i + 1 - 2 ^ s ≤ i + 1 by omega)
          omega
        rw [laneVal_shl]
        by_cases his : i < 2 ^ s
        · rw [if_pos his]; omega
        · rw [if_neg his]
          have h2 : laneVal v (i - 2 ^ s) ≤ 2 ^ s := by
            rw [hlv (i - 2 ^ s) (by omega)]
            have hd := deadPrefix_diff_le a (show i - 2 ^ s + 1 - 2 ^ s ≤ i - 2 ^ s + 1 by omega)
            omega
          omega
      rw [laneVal_add_all q v _ hno_ov, hlv q hq, laneVal_shl]
      by_cases hqs : q < 2 ^ s
      · rw [if_pos hqs, Nat.add_zero, show q + 1 - 2 ^ s = 0 by omega,
            show q + 1 - 2 ^ (s + 1) = 0 by rw [Nat.pow_succ]; omega]
      · rw [if_neg hqs, hlv (q - 2 ^ s) (by omega)]
        have heq1 : q - 2 ^ s + 1 = q + 1 - 2 ^ s := by omega
        have heq2 : q + 1 - 2 ^ s - 2 ^ s = q + 1 - 2 ^ (s + 1) := by rw [Nat.pow_succ]; omega
        rw [heq1, heq2]
        have hm1 := deadPrefix_mono a (show q + 1 - 2 ^ s ≤ q + 1 by omega)
        have hm2 := deadPrefix_mono a (show q + 1 - 2 ^ (s + 1) ≤ q + 1 - 2 ^ s by rw [Nat.pow_succ]; omega)
        omega
    exact prefixSumAux_spec g a hg ha k (s + 1) v' (by omega) hv'_lt hlv'
private def RouteInv (g a : Nat) (s : Nat × Nat) (r bl exc bbit : Nat) : Prop :=
  r < 2 ^ (280 * 2 ^ g) ∧ bl < 2 ^ (280 * 2 ^ g) ∧ exc < 2 ^ (280 * 2 ^ g) ∧
  (∀ p, p < 2 ^ g →
    (∀ q, q < 2 ^ g → Bit a (280 * q) → q - deadPrefix a q % 2 ^ bbit = p →
      laneVal r p = laneVal s.1 q ∧ laneVal bl p = laneVal s.2 q ∧ laneVal exc p = deadPrefix a q) ∧
    ((∀ q, q < 2 ^ g → Bit a (280 * q) → q - deadPrefix a q % 2 ^ bbit ≠ p) →
      laneVal r p = 0 ∧ laneVal bl p = 0 ∧ laneVal exc p = 0))
private theorem routeStage_spec {g a : Nat} {s : Nat × Nat}
    (hg : g ≤ 14) (hs1 : ∀ i, Bit s.1 i → Bit (tiles g (low 279)) i) (hs2 : ∀ i, Bit s.2 i → Bit (tiles g (low 279)) i) :
    ∀ rem bbit r bl exc, rem + bbit = g →
      RouteInv g a s r bl exc bbit →
      let res := routeStage (tiles g 1) rem bbit (280 * 2 ^ bbit) r bl exc
      ∀ q, q < 2 ^ g → Bit a (280 * q) →
        laneVal res.1 (q - deadPrefix a q) = laneVal s.1 q ∧
        laneVal res.2 (q - deadPrefix a q) = laneVal s.2 q
  | 0, bbit, r, bl, exc, hrb, hinv => by
    have hb : bbit = g := by omega
    rw [hb] at hinv ⊢
    dsimp only [routeStage]
    intro q hq haq
    have hdp_lt : deadPrefix a q < 2 ^ g := Nat.lt_of_le_of_lt (deadPrefix_le a q) hq
    have hmod : deadPrefix a q % 2 ^ g = deadPrefix a q := Nat.mod_eq_of_lt hdp_lt
    have hpos_lt : q - deadPrefix a q < 2 ^ g := by omega
    have hres := (hinv.2.2.2 (q - deadPrefix a q) hpos_lt).1 q hq haq (by rw [hmod])
    exact ⟨hres.1, hres.2.1⟩
  | rem + 1, bbit, r, bl, exc, hrb, hinv => by
    rw [routeStage]
    have hsh_eq : Nat.add (280 * 2 ^ bbit) (280 * 2 ^ bbit) = 280 * 2 ^ (bbit + 1) := by
      rw [Nat.pow_succ]; change 280 * 2 ^ bbit + 280 * 2 ^ bbit = _; omega
    rw [hsh_eq]
    let mb := Nat.land (Nat.shiftRight exc bbit) (tiles g 1)
    have hmb_sub : ∀ i, Bit mb i → Bit (tiles g 1) i := fun _ h => (bit_and.mp h).2
    have hmb_bit : ∀ p, p < 2 ^ g → mb.testBit (280 * p) = (laneVal exc p).testBit bbit := by
      intro p hp
      dsimp only [mb]
      change ((exc >>> bbit) &&& tiles g 1).testBit (280 * p) = _
      rw [Nat.testBit_and, Nat.testBit_shiftRight]
      have ht1 : (tiles g 1).testBit (280 * p) = true := by
        have := (tile_bit g one_lt_280 hp (by decide : 0 < 280)).mpr rfl
        exact Nat.add_zero (280 * p) ▸ this
      rw [ht1, Bool.and_true, show bbit + 280 * p = 280 * p + bbit by omega, ← laneVal_testBit exc p bbit (by omega)]
    have hmod_step : ∀ n, n % 2 ^ (bbit + 1) = n % 2 ^ bbit + (if n.testBit bbit then 2 ^ bbit else 0) := by
      intro n
      have h1 : n % 2 ^ (bbit + 1) = n % 2 ^ bbit + 2 ^ bbit * ((n / 2 ^ bbit) % 2) := by
        have hpos : 0 < 2 ^ bbit := Nat.two_pow_pos bbit
        have hm1 : n % 2 ^ bbit < 2 ^ bbit := Nat.mod_lt n hpos
        have hm2 : (n / 2 ^ bbit) % 2 < 2 := Nat.mod_lt _ (by decide)
        have hlt : n % 2 ^ bbit + 2 ^ bbit * ((n / 2 ^ bbit) % 2) < 2 ^ (bbit + 1) := by
          rw [Nat.pow_succ]
          cases hq : (n / 2 ^ bbit) % 2 with
          | zero => rw [Nat.mul_zero]; omega
          | succ r =>
            have hr0 : r = 0 := by omega
            rw [hr0, Nat.mul_one]; omega
        have hde : n = (n % 2 ^ bbit + 2 ^ bbit * ((n / 2 ^ bbit) % 2)) + ((n / 2 ^ bbit) / 2) * 2 ^ (bbit + 1) := by
          have hd1 : 2 ^ bbit * (n / 2 ^ bbit) + n % 2 ^ bbit = n := Nat.div_add_mod n (2 ^ bbit)
          have hd2 : 2 * ((n / 2 ^ bbit) / 2) + (n / 2 ^ bbit) % 2 = n / 2 ^ bbit := Nat.div_add_mod (n / 2 ^ bbit) 2
          have hmul : 2 ^ bbit * (n / 2 ^ bbit) = ((n / 2 ^ bbit) / 2) * 2 ^ (bbit + 1) + 2 ^ bbit * ((n / 2 ^ bbit) % 2) := by
            calc 2 ^ bbit * (n / 2 ^ bbit)
                = 2 ^ bbit * (2 * ((n / 2 ^ bbit) / 2) + (n / 2 ^ bbit) % 2) := congrArg (2 ^ bbit * ·) hd2.symm
              _ = 2 ^ bbit * (2 * ((n / 2 ^ bbit) / 2)) + 2 ^ bbit * ((n / 2 ^ bbit) % 2) := Nat.mul_add _ _ _
              _ = ((n / 2 ^ bbit) / 2) * 2 ^ (bbit + 1) + 2 ^ bbit * ((n / 2 ^ bbit) % 2) := by
                rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (2 ^ bbit * 2)]
          omega
        exact (congrArg (· % 2 ^ (bbit + 1)) hde).trans (by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt])
      rw [h1, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
      cases h : (n / 2 ^ bbit) % 2 with
      | zero => simp only [Nat.mul_zero, Nat.add_zero]; rfl
      | succ k =>
        have hlt2 : (n / 2 ^ bbit) % 2 < 2 := Nat.mod_lt _ (by decide)
        have hk0 : k = 0 := by omega
        rw [hk0, Nat.mul_one]; rfl
    cases hmb0 : Nat.beq mb 0 with
    | true =>
      have hzero : mb = 0 := Nat.beq_eq.mp hmb0
      have hinv' : RouteInv g a s r bl exc (bbit + 1) := by
        refine ⟨hinv.1, hinv.2.1, hinv.2.2.1, fun p hp => ?_⟩
        have hno_bit : ∀ q, q < 2 ^ g → Bit a (280 * q) → (deadPrefix a q).testBit bbit = false := by
          intro q hq haq
          let p0 := q - deadPrefix a q % 2 ^ bbit
          have hp0 : p0 < 2 ^ g := by omega
          have he := (hinv.2.2.2 p0 hp0).1 q hq haq rfl
          have hmbp := hmb_bit p0 hp0
          rw [hzero, Nat.zero_testBit, he.2.2] at hmbp; exact hmbp.symm
        constructor
        · intro q hq haq hpos
          rw [hmod_step, hno_bit q hq haq] at hpos; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hpos
          exact (hinv.2.2.2 p hp).1 q hq haq hpos
        · intro hnone
          exact (hinv.2.2.2 p hp).2 (fun q hq haq hpos => hnone q hq haq (by
            rw [hmod_step, hno_bit q hq haq]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact hpos))
      exact routeStage_spec hg hs1 hs2 rem (bbit + 1) r bl exc (by omega) hinv'
    | false =>
      dsimp only
      let M := Nat.sub (Nat.shiftLeft mb 279) mb
      let Me := Nat.sub (Nat.shiftLeft mb 16) mb
      let rMove := Nat.land r M
      let rStay := Nat.xor r rMove
      let r' := Nat.lor rStay (Nat.shiftRight rMove (280 * 2 ^ bbit))
      let bMove := Nat.land bl M
      let bStay := Nat.xor bl bMove
      let bl' := Nat.lor bStay (Nat.shiftRight bMove (280 * 2 ^ bbit))
      let eMove := Nat.land exc Me
      let eStay := Nat.xor exc eMove
      let exc' := Nat.lor eStay (Nat.shiftRight eMove (280 * 2 ^ bbit))
      have hs1_lane : ∀ q, q < 2 ^ g → Nat.land (laneVal s.1 q) (low 279) = laneVal s.1 q := by
        intro q hq; apply Nat.eq_of_testBit_eq; intro x
        change (laneVal s.1 q &&& low 279).testBit x = _
        rw [Nat.testBit_and]
        by_cases hx : x < 279
        · rw [show (low 279).testBit x = true from bit_low.mpr hx, Bool.and_true]
        · have hf : (laneVal s.1 q).testBit x = false := by
            by_cases hx280 : x < 280
            · rw [laneVal_testBit s.1 q x hx280]
              cases hb : s.1.testBit (280 * q + x) with
              | false => rfl
              | true =>
                have ht := hs1 _ hb
                rw [tile_bit g (low_lt_280 (Nat.le_refl 279)) hq hx280, bit_low] at ht; omega
            · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt s.1 q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx280)))
          rw [hf, Bool.false_and]
      have hs2_lane : ∀ q, q < 2 ^ g → Nat.land (laneVal s.2 q) (low 279) = laneVal s.2 q := by
        intro q hq; apply Nat.eq_of_testBit_eq; intro x
        change (laneVal s.2 q &&& low 279).testBit x = _
        rw [Nat.testBit_and]
        by_cases hx : x < 279
        · rw [show (low 279).testBit x = true from bit_low.mpr hx, Bool.and_true]
        · have hf : (laneVal s.2 q).testBit x = false := by
            by_cases hx280 : x < 280
            · rw [laneVal_testBit s.2 q x hx280]
              cases hb : s.2.testBit (280 * q + x) with
              | false => rfl
              | true =>
                have ht := hs2 _ hb
                rw [tile_bit g (low_lt_280 (Nat.le_refl 279)) hq hx280, bit_low] at ht; omega
            · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt s.2 q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx280)))
          rw [hf, Bool.false_and]
      have he_lane : ∀ q, q < 2 ^ g → Nat.land (deadPrefix a q) (low 16) = deadPrefix a q := by
        intro q hq
        have hlt16 : deadPrefix a q < 2 ^ 16 := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (deadPrefix_le a q) hq) (pow2_le_pow2 g 16 (by omega))
        change (deadPrefix a q &&& ((1 <<< 16) - 1)) = _
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt16]
      have hmask_lane : ∀ (v K p : Nat), p < 2 ^ g → (Nat.land (laneVal v p) (low K) = laneVal v p) → K ≤ 279 →
          let mv := Nat.land v (Nat.sub (Nat.shiftLeft mb K) mb)
          laneVal mv p = (if (laneVal exc p).testBit bbit then laneVal v p else 0) ∧
          laneVal (Nat.xor v mv) p = (if (laneVal exc p).testBit bbit then 0 else laneVal v p) := by
        intro v K p hp hvk hK
        dsimp only
        rw [laneVal_land, laneVal_xor, laneVal_land, laneVal_broadcast hmb_sub hK hp, hmb_bit p hp]
        cases (laneVal exc p).testBit bbit with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have h0 : Nat.land (laneVal v p) 0 = 0 := Nat.and_zero _
          exact ⟨h0, by rw [h0]; exact Nat.xor_zero _⟩
        | true =>
          simp only [↓reduceIte]
          exact ⟨hvk, by rw [hvk]; exact Nat.xor_self _⟩
      have hlt_step : ∀ v mv, v < 2 ^ (280 * 2 ^ g) → mv = Nat.land v (Nat.sub (Nat.shiftLeft mb 279) mb) ∨ mv = Nat.land v (Nat.sub (Nat.shiftLeft mb 16) mb) →
          Nat.lor (Nat.xor v mv) (Nat.shiftRight mv (280 * 2 ^ bbit)) < 2 ^ (280 * 2 ^ g) := by
        intro v mv hv hmv
        have hmv_lt : mv < 2 ^ (280 * 2 ^ g) := by
          rcases hmv with rfl | rfl <;> exact Nat.lt_of_le_of_lt Nat.and_le_left hv
        change ((v ^^^ mv) ||| (mv >>> (280 * 2 ^ bbit))) < _
        apply Nat.or_lt_two_pow
        · exact Nat.xor_lt_two_pow hv hmv_lt
        · rw [Nat.shiftRight_eq_div_pow]; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hmv_lt
      have hr_lt' := hlt_step r rMove hinv.1 (Or.inl rfl)
      have hb_lt' := hlt_step bl bMove hinv.2.1 (Or.inl rfl)
      have he_lt' := hlt_step exc eMove hinv.2.2.1 (Or.inr rfl)
      have hv_ok : ∀ p, p < 2 ^ g →
          Nat.land (laneVal r p) (low 279) = laneVal r p ∧
          Nat.land (laneVal bl p) (low 279) = laneVal bl p ∧
          Nat.land (laneVal exc p) (low 16) = laneVal exc p := by
        intro p hp
        by_cases hex : ∃ q, q < 2 ^ g ∧ Bit a (280 * q) ∧ q - deadPrefix a q % 2 ^ bbit = p
        · rcases hex with ⟨q, hq, haq, hpos⟩
          have ⟨h1, h2, h3⟩ := (hinv.2.2.2 p hp).1 q hq haq hpos
          rw [h1, h2, h3]; exact ⟨hs1_lane q hq, hs2_lane q hq, he_lane q hq⟩
        · have ⟨h1, h2, h3⟩ := (hinv.2.2.2 p hp).2 (fun q hq haq hpos => hex ⟨q, hq, haq, hpos⟩)
          rw [h1, h2, h3]; exact ⟨Nat.zero_and _, Nat.zero_and _, Nat.zero_and _⟩
      have hinv' : RouteInv g a s r' bl' exc' (bbit + 1) := by
        refine ⟨hr_lt', hb_lt', he_lt', fun p hp => ?_⟩
        have hmr := hmask_lane r 279 p hp (hv_ok p hp).1 (Nat.le_refl 279)
        have hmb' := hmask_lane bl 279 p hp (hv_ok p hp).2.1 (Nat.le_refl 279)
        have hme := hmask_lane exc 16 p hp (hv_ok p hp).2.2 (by decide)
        have hmove_hi : ∀ v K, (∀ p', p' < 2 ^ g → Nat.land (laneVal v p') (low K) = laneVal v p') → K ≤ 279 →
            v < 2 ^ (280 * 2 ^ g) →
            laneVal (Nat.shiftRight (Nat.land v (Nat.sub (Nat.shiftLeft mb K) mb)) (280 * 2 ^ bbit)) p =
            if hp2 : p + 2 ^ bbit < 2 ^ g then
              (if (laneVal exc (p + 2 ^ bbit)).testBit bbit then laneVal v (p + 2 ^ bbit) else 0)
            else 0 := by
          intro v K hvk hK hvlt
          rw [laneVal_shr]
          by_cases hp2 : p + 2 ^ bbit < 2 ^ g
          · rw [dif_pos hp2]; exact (hmask_lane v K (p + 2 ^ bbit) hp2 (hvk _ hp2) hK).1
          · rw [dif_neg hp2]
            exact laneVal_eq_of_ge (Nat.lt_of_le_of_lt Nat.and_le_left hvlt) (Nat.le_of_not_lt hp2)
        have hmr_hi := hmove_hi r 279 (fun p' hp' => (hv_ok p' hp').1) (Nat.le_refl 279) hinv.1
        have hmb_hi := hmove_hi bl 279 (fun p' hp' => (hv_ok p' hp').2.1) (Nat.le_refl 279) hinv.2.1
        have hme_hi := hmove_hi exc 16 (fun p' hp' => (hv_ok p' hp').2.2) (by decide) hinv.2.2.1
        have hstay_zero_of_move : ∀ q, q < 2 ^ g → Bit a (280 * q) →
            q - deadPrefix a q % 2 ^ (bbit + 1) = p → (deadPrefix a q).testBit bbit = true →
            laneVal rStay p = 0 ∧ laneVal bStay p = 0 ∧ laneVal eStay p = 0 := by
          intro q hq haq hpos htb
          by_cases hex : ∃ q1, q1 < 2 ^ g ∧ Bit a (280 * q1) ∧ q1 - deadPrefix a q1 % 2 ^ bbit = p
          · rcases hex with ⟨q1, hq1, haq1, hpos1⟩
            have h1 := (hinv.2.2.2 p hp).1 q1 hq1 haq1 hpos1
            cases htb1 : (deadPrefix a q1).testBit bbit with
            | true =>
              rw [hmr.2, hmb'.2, hme.2, h1.2.2, htb1]; simp only [↓reduceIte, and_self]
            | false =>
              exfalso
              have hpos1' : q1 - deadPrefix a q1 % 2 ^ (bbit + 1) = p := by
                rw [hmod_step, htb1]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact hpos1
              by_cases hlt : q1 < q
              · have := pos_strict_mono (bbit := bbit + 1) hlt haq1; omega
              · by_cases hgt : q < q1
                · have := pos_strict_mono (bbit := bbit + 1) hgt haq; omega
                · have heq : q1 = q := by omega
                  rw [heq, htb] at htb1; exact Bool.noConfusion htb1
          · have h0 := (hinv.2.2.2 p hp).2 (fun q1 hq1 haq1 hpos1 => hex ⟨q1, hq1, haq1, hpos1⟩)
            rw [hmr.2, hmb'.2, hme.2, h0.1, h0.2.1, h0.2.2]; split <;> exact ⟨rfl, rfl, rfl⟩
        have hmove_zero_of_stay : ∀ q, q < 2 ^ g → Bit a (280 * q) →
            q - deadPrefix a q % 2 ^ (bbit + 1) = p → (deadPrefix a q).testBit bbit = false →
            laneVal (Nat.shiftRight rMove (280 * 2 ^ bbit)) p = 0 ∧
            laneVal (Nat.shiftRight bMove (280 * 2 ^ bbit)) p = 0 ∧
            laneVal (Nat.shiftRight eMove (280 * 2 ^ bbit)) p = 0 := by
          intro q hq haq hpos htb
          rw [hmr_hi, hmb_hi, hme_hi]
          by_cases hp2 : p + 2 ^ bbit < 2 ^ g
          · rw [dif_pos hp2, dif_pos hp2, dif_pos hp2]
            by_cases hex : ∃ q2, q2 < 2 ^ g ∧ Bit a (280 * q2) ∧ q2 - deadPrefix a q2 % 2 ^ bbit = p + 2 ^ bbit
            · rcases hex with ⟨q2, hq2, haq2, hpos2⟩
              have h2 := (hinv.2.2.2 (p + 2 ^ bbit) hp2).1 q2 hq2 haq2 hpos2
              cases htb2 : (deadPrefix a q2).testBit bbit with
              | false => rw [h2.2.2, htb2]; simp only [Bool.false_eq_true, ↓reduceIte, and_self]
              | true =>
                exfalso
                have hpos2' : q2 - deadPrefix a q2 % 2 ^ (bbit + 1) = p := by
                  rw [hmod_step, htb2]; simp only [↓reduceIte]; omega
                by_cases hlt : q2 < q
                · have := pos_strict_mono (bbit := bbit + 1) hlt haq2; omega
                · by_cases hgt : q < q2
                  · have := pos_strict_mono (bbit := bbit + 1) hgt haq; omega
                  · have heq : q2 = q := by omega
                    rw [heq, htb] at htb2; exact Bool.noConfusion htb2
            · have h0 := (hinv.2.2.2 (p + 2 ^ bbit) hp2).2 (fun q2 hq2 haq2 hpos2 => hex ⟨q2, hq2, haq2, hpos2⟩)
              rw [h0.1, h0.2.1, h0.2.2]; split <;> exact ⟨rfl, rfl, rfl⟩
          · rw [dif_neg hp2, dif_neg hp2, dif_neg hp2]; exact ⟨rfl, rfl, rfl⟩
        constructor
        · intro q hq haq hpos
          dsimp only [r', bl', exc']
          rw [laneVal_lor, laneVal_lor, laneVal_lor]
          cases htb : (deadPrefix a q).testBit bbit with
          | false =>
            have hpos0 : q - deadPrefix a q % 2 ^ bbit = p := by
              rw [hmod_step, htb] at hpos; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hpos; exact hpos
            have h1 := (hinv.2.2.2 p hp).1 q hq haq hpos0
            have ⟨hz1, hz2, hz3⟩ := hmove_zero_of_stay q hq haq hpos htb
            rw [hmr.2, hmb'.2, hme.2, h1.1, h1.2.1, h1.2.2, htb, hz1, hz2, hz3]
            simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨Nat.or_zero _, Nat.or_zero _, Nat.or_zero _⟩
          | true =>
            have hge2b : 2 ^ bbit ≤ deadPrefix a q % 2 ^ (bbit + 1) := by
              rw [hmod_step, htb]; simp only [↓reduceIte]; omega
            have hdp_le : deadPrefix a q % 2 ^ (bbit + 1) ≤ q :=
              Nat.le_trans (Nat.mod_le _ _) (deadPrefix_le a q)
            have hpos0 : q - deadPrefix a q % 2 ^ bbit = p + 2 ^ bbit := by
              rw [hmod_step, htb] at hpos hdp_le; simp only [↓reduceIte] at hpos hdp_le; omega
            have hp2 : p + 2 ^ bbit < 2 ^ g := hpos0 ▸ Nat.lt_of_le_of_lt (Nat.sub_le _ _) hq
            have h2 := (hinv.2.2.2 (p + 2 ^ bbit) hp2).1 q hq haq hpos0
            have ⟨hz1, hz2, hz3⟩ := hstay_zero_of_move q hq haq hpos htb
            rw [hz1, hz2, hz3, hmr_hi, hmb_hi, hme_hi, dif_pos hp2, dif_pos hp2, dif_pos hp2, h2.1, h2.2.1, h2.2.2, htb]
            simp only [↓reduceIte]; exact ⟨Nat.zero_or _, Nat.zero_or _, Nat.zero_or _⟩
        · intro hnone
          dsimp only [r', bl', exc']
          rw [laneVal_lor, laneVal_lor, laneVal_lor]
          have hst0 : laneVal rStay p = 0 ∧ laneVal bStay p = 0 ∧ laneVal eStay p = 0 := by
            by_cases hex : ∃ q, q < 2 ^ g ∧ Bit a (280 * q) ∧ q - deadPrefix a q % 2 ^ bbit = p
            · rcases hex with ⟨q, hq, haq, hpos0⟩
              have h1 := (hinv.2.2.2 p hp).1 q hq haq hpos0
              cases htb : (deadPrefix a q).testBit bbit with
              | true => rw [hmr.2, hmb'.2, hme.2, h1.2.2, htb]; simp only [↓reduceIte, and_self]
              | false =>
                exfalso; exact hnone q hq haq (by rw [hmod_step, htb]; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]; exact hpos0)
            · have h0 := (hinv.2.2.2 p hp).2 (fun q hq haq hpos0 => hex ⟨q, hq, haq, hpos0⟩)
              rw [hmr.2, hmb'.2, hme.2, h0.1, h0.2.1, h0.2.2]; split <;> exact ⟨rfl, rfl, rfl⟩
          have hmv0 : laneVal (Nat.shiftRight rMove (280 * 2 ^ bbit)) p = 0 ∧
              laneVal (Nat.shiftRight bMove (280 * 2 ^ bbit)) p = 0 ∧
              laneVal (Nat.shiftRight eMove (280 * 2 ^ bbit)) p = 0 := by
            rw [hmr_hi, hmb_hi, hme_hi]
            by_cases hp2 : p + 2 ^ bbit < 2 ^ g
            · rw [dif_pos hp2, dif_pos hp2, dif_pos hp2]
              by_cases hex : ∃ q, q < 2 ^ g ∧ Bit a (280 * q) ∧ q - deadPrefix a q % 2 ^ bbit = p + 2 ^ bbit
              · rcases hex with ⟨q, hq, haq, hpos0⟩
                have h2 := (hinv.2.2.2 (p + 2 ^ bbit) hp2).1 q hq haq hpos0
                cases htb : (deadPrefix a q).testBit bbit with
                | false => rw [h2.2.2, htb]; simp only [Bool.false_eq_true, ↓reduceIte, and_self]
                | true =>
                  exfalso; exact hnone q hq haq (by rw [hmod_step, htb]; simp only [↓reduceIte]; omega)
              · have h0 := (hinv.2.2.2 (p + 2 ^ bbit) hp2).2 (fun q hq haq hpos0 => hex ⟨q, hq, haq, hpos0⟩)
                rw [h0.1, h0.2.1, h0.2.2]; split <;> exact ⟨rfl, rfl, rfl⟩
            · rw [dif_neg hp2, dif_neg hp2, dif_neg hp2]; exact ⟨rfl, rfl, rfl⟩
          rw [hst0.1, hst0.2.1, hst0.2.2, hmv0.1, hmv0.2.1, hmv0.2.2]
          exact ⟨Nat.or_zero _, Nat.or_zero _, Nat.or_zero _⟩
      exact routeStage_spec hg hs1 hs2 rem (bbit + 1) r' bl' exc' (by omega) hinv'
private theorem compactSWAR_cover {g a j : Nat} {c : Nat → Bool} {s : Nat × Nat}
    (hg : g ≤ 14) (hj : j < 2 ^ g) (ha_sub : ∀ i, Bit a i → Bit (tiles g 1) i)
    (ha : Bit a (280 * j)) (hs : StateOk g j c s) :
    let z := compactSWAR g (tiles g 1) a s
    z.count ≤ 2 ^ g ∧
    ∃ k, k < z.count ∧ Fact 279 c true k z.red ∧ Fact 279 c false k z.blue := by
  dsimp only [compactSWAR]
  rw [nonzero_mask ha]
  dsimp only
  cases hat1 : Nat.beq a (tiles g 1) with
  | true =>
    refine ⟨Nat.le_of_eq ((shl_eq 1 g).trans (Nat.one_mul (2 ^ g))), j, by rw [shl_eq, Nat.one_mul]; exact hj, hs.1, hs.2.1⟩
  | false =>
    dsimp only
    let t1 := tiles g 1
    let dead := Nat.xor t1 a
    have ha_lt : a < 2 ^ (280 * 2 ^ g) := Nat.lt_of_le_of_lt (le_of_sub_bits ha_sub) (tiles_bound g one_lt_280)
    have ht1_lt : t1 < 2 ^ (280 * 2 ^ g) := tiles_bound g one_lt_280
    have hdead_lt : dead < 2 ^ (280 * 2 ^ g) := Nat.xor_lt_two_pow ht1_lt ha_lt
    have hdead_lane : ∀ q, q < 2 ^ g → laneVal dead q = if a.testBit (280 * q) then 0 else 1 := by
      intro q hq
      apply Nat.eq_of_testBit_eq; intro x
      by_cases hx : x < 280
      · rw [laneVal_testBit dead q x hx]
        dsimp only [dead]
        change (t1 ^^^ a).testBit (280 * q + x) = _
        rw [Nat.testBit_xor]
        cases x with
        | zero =>
          rw [Nat.add_zero]
          have ht1b : t1.testBit (280 * q) = true := by
            have := (tile_bit g one_lt_280 hq (by decide : 0 < 280)).mpr rfl
            exact Nat.add_zero (280 * q) ▸ this
          rw [ht1b]; cases a.testBit (280 * q) <;> rfl
        | succ x' =>
          have ht1f : t1.testBit (280 * q + (x' + 1)) = false := by
            cases hb : t1.testBit (280 * q + (x' + 1)) with
            | false => rfl
            | true =>
              have := (tile_bit g one_lt_280 hq (by omega)).mp hb
              have h1f : (1 : Nat).testBit (x' + 1) = false := by
                simp only [Nat.testBit_succ, Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_testBit]
              rw [Bit, h1f] at this; exact Bool.noConfusion this
          have haf : a.testBit (280 * q + (x' + 1)) = false := by
            cases hb : a.testBit (280 * q + (x' + 1)) with
            | false => rfl
            | true => have := ha_sub _ hb; rw [Bit, ht1f] at this; exact Bool.noConfusion this
          rw [ht1f, haf]; cases a.testBit (280 * q) with
          | true => simp only [↓reduceIte, Nat.zero_testBit]; rfl
          | false => simp only [Bool.false_eq_true, ↓reduceIte, Nat.testBit_succ, Nat.div_eq_of_lt (by decide : 1 < 2), Nat.zero_testBit]; rfl
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt dead q) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))]
        cases a.testBit (280 * q) with
        | true => simp only [↓reduceIte, Nat.zero_testBit]
        | false => exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le one_lt_280 (pow2_le_pow2 280 x (Nat.le_of_not_lt hx)))).symm
    have hlow_eq : lowTab g = low (280 * 2 ^ g) := lowTab_eq g
    rw [hlow_eq]
    have hinc := prefixSumAux_spec g a hg ha_sub g 0 dead (by omega) hdead_lt (fun q hq => by
      rw [Nat.pow_zero, show q + 1 - 1 = q by omega, deadPrefix, Nat.add_sub_cancel_left, hdead_lane q hq])
    rw [Nat.pow_zero, Nat.mul_one] at hinc
    let inc := prefixSumAux (low (280 * 2 ^ g)) g 280 dead
    have htot : Nat.shiftRight inc (Nat.mul 280 (Nat.sub (Nat.shiftLeft 1 g) 1)) = deadPrefix a (2 ^ g) := by
      have hpos : 0 < 2 ^ g := Nat.two_pow_pos g
      have hlast : Nat.mul 280 (Nat.sub (Nat.shiftLeft 1 g) 1) = 280 * (2 ^ g - 1) := by
        change 280 * ((1 <<< g) - 1) = _; rw [Nat.shiftLeft_eq, Nat.one_mul]
      rw [hlast]
      have hsh_lt : Nat.shiftRight inc (280 * (2 ^ g - 1)) < 2 ^ 280 := by
        have h1 : inc < 2 ^ (280 * (2 ^ g - 1) + 280) := by
          rw [show 280 * (2 ^ g - 1) + 280 = 280 * 2 ^ g by omega]; exact hinc.1
        exact shr_lt_pow2_mul (280 * (2 ^ g - 1)) 280 h1
      have hl : laneVal inc (2 ^ g - 1) = Nat.shiftRight inc (280 * (2 ^ g - 1)) := by
        unfold laneVal; rw [and_low_eq_mod, Nat.mod_eq_of_lt hsh_lt]
      rw [← hl, hinc.2 (2 ^ g - 1) (by omega), show 2 ^ g - 1 + 1 = 2 ^ g by omega]
    rw [htot]
    have hcnt_le : Nat.sub (Nat.shiftLeft 1 g) (deadPrefix a (2 ^ g)) ≤ 2 ^ g := by
      change (1 <<< g) - deadPrefix a (2 ^ g) ≤ 2 ^ g
      rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.sub_le _ _
    refine ⟨hcnt_le, ?_⟩
    let actM := Nat.sub (Nat.shiftLeft a 279) a
    let actE := Nat.sub (Nat.shiftLeft a 16) a
    let exc0 := Nat.land (Nat.sub inc dead) actE
    let r0 := Nat.land s.1 actM
    let b0 := Nat.land s.2 actM
    have hsub_lane : ∀ q, q < 2 ^ g → laneVal (Nat.sub inc dead) q = deadPrefix a q := by
      intro q hq
      have hle : ∀ i, i < 2 ^ g → laneVal dead i ≤ laneVal inc i := by
        intro i hi; rw [hdead_lane i hi, hinc.2 i hi, deadPrefix]; omega
      change laneVal (inc - dead) q = _
      rw [laneVal_sub_all (2 ^ g) inc dead hinc.1 hdead_lt hle q hq, hinc.2 q hq, hdead_lane q hq, deadPrefix]
      omega
    have hinv0 : RouteInv g a s r0 b0 exc0 0 := by
      have hr0_lt : r0 < 2 ^ (280 * 2 ^ g) := Nat.lt_of_le_of_lt Nat.and_le_left (stateOk_lt_fst hs)
      have hb0_lt : b0 < 2 ^ (280 * 2 ^ g) := Nat.lt_of_le_of_lt Nat.and_le_left (stateOk_lt_snd hs)
      have he0_lt : exc0 < 2 ^ (280 * 2 ^ g) := Nat.lt_of_le_of_lt Nat.and_le_left (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hinc.1)
      refine ⟨hr0_lt, hb0_lt, he0_lt, fun p hp => ?_⟩
      have hactM_p := laneVal_broadcast ha_sub (Nat.le_refl 279) hp
      have hactE_p := laneVal_broadcast ha_sub (by decide : 16 ≤ 279) hp
      have hs1_p : Nat.land (laneVal s.1 p) (low 279) = laneVal s.1 p := by
        apply Nat.eq_of_testBit_eq; intro x
        change (laneVal s.1 p &&& low 279).testBit x = _; rw [Nat.testBit_and]
        by_cases hx : x < 279
        · rw [show (low 279).testBit x = true from bit_low.mpr hx, Bool.and_true]
        · have hf : (laneVal s.1 p).testBit x = false := by
            by_cases hx280 : x < 280
            · rw [laneVal_testBit s.1 p x hx280]
              cases hb : s.1.testBit (280 * p + x) with
              | false => rfl
              | true =>
                have ht := hs.2.2.1 _ hb
                rw [tile_bit g (low_lt_280 (Nat.le_refl 279)) hp hx280, bit_low] at ht; omega
            · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt s.1 p) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx280)))
          rw [hf, Bool.false_and]
      have hs2_p : Nat.land (laneVal s.2 p) (low 279) = laneVal s.2 p := by
        apply Nat.eq_of_testBit_eq; intro x
        change (laneVal s.2 p &&& low 279).testBit x = _; rw [Nat.testBit_and]
        by_cases hx : x < 279
        · rw [show (low 279).testBit x = true from bit_low.mpr hx, Bool.and_true]
        · have hf : (laneVal s.2 p).testBit x = false := by
            by_cases hx280 : x < 280
            · rw [laneVal_testBit s.2 p x hx280]
              cases hb : s.2.testBit (280 * p + x) with
              | false => rfl
              | true =>
                have ht := hs.2.2.2 _ hb
                rw [tile_bit g (low_lt_280 (Nat.le_refl 279)) hp hx280, bit_low] at ht; omega
            · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (laneVal_lt s.2 p) (pow2_le_pow2 280 x (Nat.le_of_not_lt hx280)))
          rw [hf, Bool.false_and]
      have he_p : Nat.land (deadPrefix a p) (low 16) = deadPrefix a p := by
        have hlt16 : deadPrefix a p < 2 ^ 16 := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (deadPrefix_le a p) hp) (pow2_le_pow2 g 16 (by omega))
        change (deadPrefix a p &&& ((1 <<< 16) - 1)) = _
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt16]
      constructor
      · intro q hq haq hpos
        rw [Nat.pow_zero, Nat.mod_one, Nat.sub_zero] at hpos; subst hpos
        dsimp only [r0, b0, exc0]
        rw [laneVal_land, laneVal_land, laneVal_land, hactM_p, hactE_p, hsub_lane q hq, show a.testBit (280 * q) = true from haq]
        simp only [↓reduceIte]; exact ⟨hs1_p, hs2_p, he_p⟩
      · intro hnone
        have haf : a.testBit (280 * p) = false := by
          cases hb : a.testBit (280 * p) with
          | false => rfl
          | true => exact absurd (by rw [Nat.pow_zero, Nat.mod_one, Nat.sub_zero]) (hnone p hp hb)
        dsimp only [r0, b0, exc0]
        rw [laneVal_land, laneVal_land, laneVal_land, hactM_p, hactE_p, haf]
        simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨Nat.and_zero _, Nat.and_zero _, Nat.and_zero _⟩
    have hrt := routeStage_spec hg hs.2.2.1 hs.2.2.2 g 0 r0 b0 exc0 (by omega) hinv0
    rw [Nat.pow_zero, Nat.mul_one] at hrt
    have ⟨hrj, hbj⟩ := hrt j hj ha
    have hk_lt : j - deadPrefix a j < Nat.sub (Nat.shiftLeft 1 g) (deadPrefix a (2 ^ g)) := by
      change j - deadPrefix a j < (1 <<< g) - deadPrefix a (2 ^ g)
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      have hlt := deadPrefix_diff_lt hj ha
      have hmono := deadPrefix_mono a (show j ≤ 2 ^ g by omega)
      have hle := deadPrefix_le a j
      omega
    refine ⟨j - deadPrefix a j, hk_lt, ?_, ?_⟩
    · intro x hx h
      have h1 : (laneVal (routeStage t1 g 0 280 r0 b0 exc0).1 (j - deadPrefix a j)).testBit x = true := by
        rw [laneVal_testBit _ _ x (by omega)]; exact h
      rw [hrj, laneVal_testBit s.1 j x (by omega)] at h1
      exact hs.1 x hx h1
    · intro x hx h
      have h1 : (laneVal (routeStage t1 g 0 280 r0 b0 exc0).2 (j - deadPrefix a j)).testBit x = true := by
        rw [laneVal_testBit _ _ x (by omega)]; exact h
      rw [hbj, laneVal_testBit s.2 j x (by omega)] at h1
      exact hs.2.1 x hx h1
private def widthAux : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, n => if Nat.ble n 1 then 0 else Nat.add 1 (widthAux fuel (Nat.div (Nat.add n 1) 2))
private def width (n : Nat) : Nat := widthAux 24 n
private theorem widthAux_ge : ∀ fuel n, n ≤ 2 ^ fuel → n ≤ 2 ^ widthAux fuel n
  | 0, n, h => by rw [widthAux]; exact h
  | fuel + 1, n, h => by
    rw [widthAux]
    by_cases h1 : n ≤ 1
    · have hb : Nat.ble n 1 = true := Nat.ble_eq.mpr h1
      rw [if_pos hb]; exact h1
    · have hb : Nat.ble n 1 = false := by
        cases hq : Nat.ble n 1 with
        | false => rfl
        | true => exact absurd (Nat.ble_eq.mp hq) h1
      rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]; change n ≤ 2 ^ (1 + widthAux fuel ((n + 1) / 2)); rw [Nat.pow_add, Nat.pow_one]
      have hhalf : (n + 1) / 2 ≤ 2 ^ fuel := by rw [Nat.pow_succ] at h; omega
      have ih := widthAux_ge fuel ((n + 1) / 2) hhalf
      omega
private theorem width_ge {n : Nat} (hn : n ≤ 2 ^ 24) : n ≤ 2 ^ width n := widthAux_ge 24 n hn
private theorem width_le {n m : Nat} (h : n ≤ 2 ^ m) : width n ≤ m := by
  have hwle : ∀ f n m, n ≤ 2 ^ m → widthAux f n ≤ m := by
    intro f; induction f with
    | zero => intro _ _ _; exact Nat.zero_le _
    | succ f ihf =>
      intro n m hnm; rw [widthAux]
      by_cases h1 : n ≤ 1
      · rw [if_pos (Nat.ble_eq.mpr h1)]; exact Nat.zero_le _
      · have hb : Nat.ble n 1 = false := by
          cases hq : Nat.ble n 1 with | false => rfl | true => exact absurd (Nat.ble_eq.mp hq) h1
        rw [hb]; simp only [Bool.false_eq_true, ↓reduceIte]
        cases m with
        | zero => rw [Nat.pow_zero] at hnm; omega
        | succ m' =>
          have ih1 := ihf ((n + 1) / 2) m' (by rw [Nat.pow_succ] at hnm; omega)
          change 1 + widthAux f ((n + 1) / 2) ≤ m' + 1; omega
  exact hwle 24 n m h
private def trailSplit : List (Bool × Nat) → Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], _, _, a, _ => Nat.beq a 0
  | (usep3, fuelNext) :: tail, g, t1, a, s =>
    if !(Nat.ble g 13) then false else
    let M := Nat.sub (Nat.shiftLeft t1 279) t1
    let md1 := Nat.sub (Nat.shiftLeft t1 277) t1
    let mask := if usep3 then pickMaskP23 t1 M s else pickMaskP2 t1 M s
    let tL := advLoop t1 M md1 fuelNext (Nat.lor s.1 mask, s.2)
    let aL := unres280 t1 a tL
    let tR := adv15315 t1 M fuelNext (s.1, Nat.lor s.2 mask)
    let aR := unres280 t1 a tR
    match Nat.beq aL 0 with
    | true =>
      match Nat.beq aR 0 with
      | true => true
      | false =>
        match tail with
        | [] => false
        | _ =>
          let zR := compactSWAR g t1 aR tR
          let g' := width zR.count
          let t1' := t1Tab g'
          let M' := Nat.sub (Nat.shiftLeft t1' 279) t1'
          trailSplit tail g' t1' (active280 t1' zR.count) (Nat.land zR.red M', Nat.land zR.blue M')
    | false =>
      match Nat.beq aR 0 with
      | true =>
        match tail with
        | [] => false
        | _ =>
          let zL := compactSWAR g t1 aL tL
          let g' := width zL.count
          let t1' := t1Tab g'
          let M' := Nat.sub (Nat.shiftLeft t1' 279) t1'
          trailSplit tail g' t1' (active280 t1' zL.count) (Nat.land zL.red M', Nat.land zL.blue M')
      | false =>
        match tail with
        | [] => false
        | _ =>
          let zL := compactSWAR g t1 aL tL
          let zR := compactSWAR g t1 aR tR
          let tot := Nat.add zL.count zR.count
          let off := Nat.mul 280 zL.count
          let rM := Nat.lor (Nat.land zL.red (low off)) (Nat.shiftLeft zR.red off)
          let bM := Nat.lor (Nat.land zL.blue (low off)) (Nat.shiftLeft zR.blue off)
          let g' := width tot
          let t1' := t1Tab g'
          let M' := Nat.sub (Nat.shiftLeft t1' 279) t1'
          trailSplit tail g' t1' (active280 t1' tot) (Nat.land rM M', Nat.land bM M')
private theorem trailSplit_sound {c : Nat → Bool} (hn : ¬ Goal 279 c) :
    ∀ (rounds : List (Bool × Nat)) (g a : Nat) (s : Nat × Nat) (j : Nat),
      j < 2 ^ g →
      (∀ i, Bit a i → Bit (tiles g 1) i) → Bit a (280 * j) → StateOk g j c s →
      trailSplit rounds g (tiles g 1) a s = true → False
  | [], g, a, _, j, _, _, ha, _, h => by
    rw [trailSplit, nonzero_mask ha] at h; exact Bool.noConfusion h
  | (usep3, fuelNext) :: tail, g, a, s, j, hj, ha_sub, ha, hs, h => by
    unfold trailSplit at h
    cases hg13 : Nat.ble g 13 with
    | false => rw [hg13] at h; exact Bool.noConfusion h
    | true =>
    have hg14 : g ≤ 14 := by have := Nat.ble_eq.mp hg13; omega
    rw [hg13] at h; dsimp only at h
    have hM : Nat.sub (Nat.shiftLeft (tiles g 1) 279) (tiles g 1) = tiles g (low 279) := tiles_sub_eq g 279 (Nat.le_refl 279)
    rw [hM] at h
    let t1 := tiles g 1
    let M := tiles g (low 279)
    let md1 := Nat.sub (Nat.shiftLeft t1 277) t1
    let mask := if usep3 then pickMaskP23 t1 M s else pickMaskP2 t1 M s
    have ⟨hmsub, hmuniq⟩ := pickMask_props usep3 g s
    let tL := advLoop t1 M md1 fuelNext (Nat.lor s.1 mask, s.2)
    let aL := unres280 t1 a tL
    let tR := adv15315 t1 M fuelNext (s.1, Nat.lor s.2 mask)
    let aR := unres280 t1 a tR
    by_cases hred : ∀ y, y < 279 → AtBit j mask y → c y = true
    · -- Witness goes to L!
      have hsL0 : StateOk g j c (Nat.lor s.1 mask, s.2) :=
        ⟨fun x hx hi => (bit_or.mp hi).elim (hs.1 x hx) (hred x hx), hs.2.1,
         fun i hi => (bit_or.mp hi).elim (hs.2.2.1 i) (hmsub i), hs.2.2.2⟩
      have htL : StateOk g j c tL := advLoop_sound hn hj fuelNext _ hsL0
      have haL : Bit aL (280 * j) := unres280_bit hj htL ha
      rw [nonzero_mask haL] at h; dsimp only at h
      cases hR0 : Nat.beq aR 0 with
      | true =>
        rw [hR0] at h; dsimp only at h
        cases tail with
        | nil => exact Bool.noConfusion h
        | cons hd tl =>
          dsimp only at h
          have ⟨hcnt, k, hk, hfr, hfb⟩ := compactSWAR_cover hg14 hj (unres280_sub ha_sub) haL htL
          let zL := compactSWAR g t1 aL tL
          let g' := width zL.count
          have hg'_le : g' ≤ g := width_le hcnt
          have hk' : k < 2 ^ g' := Nat.lt_of_lt_of_le hk (width_ge (Nat.le_trans hcnt (pow2_le_pow2 g 24 (by omega))))
          rw [t1Tab_eq g', tiles_sub_eq g' 279 (Nat.le_refl 279)] at h
          exact trailSplit_sound hn (hd :: tl) g' (active280 (tiles g' 1) zL.count) _ k
            hk' active280_sub (active280_bit hk' hk) (clip_sound hfr hfb) h
      | false =>
        rw [hR0] at h; dsimp only at h
        cases tail with
        | nil => exact Bool.noConfusion h
        | cons hd tl =>
          dsimp only at h
          let zL := compactSWAR g t1 aL tL
          let zR := compactSWAR g t1 aR tR
          have ⟨hcntL, k, hk, hfr, hfb⟩ := compactSWAR_cover hg14 hj (unres280_sub ha_sub) haL htL
          change zL.count ≤ 2 ^ g at hcntL; change k < zL.count at hk
          have hcntR : zR.count ≤ 2 ^ g := by
            dsimp only [zR, compactSWAR]
            split
            · exact Nat.zero_le _
            · split
              · exact Nat.le_of_eq ((shl_eq 1 g).trans (Nat.one_mul (2 ^ g)))
              · change (1 <<< g) - _ ≤ 2 ^ g; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.sub_le _ _
          let tot := Nat.add zL.count zR.count
          have htot_le : tot ≤ 2 ^ (g + 1) := by change zL.count + zR.count ≤ _; rw [Nat.pow_succ]; omega
          let g' := width tot
          have hg'_le : g' ≤ g + 1 := width_le htot_le
          have hk_tot : k < tot := by change k < zL.count + zR.count; omega
          have hk' : k < 2 ^ g' := Nat.lt_of_lt_of_le hk_tot (width_ge (Nat.le_trans htot_le (pow2_le_pow2 (g + 1) 24 (by omega))))
          rw [t1Tab_eq g', tiles_sub_eq g' 279 (Nat.le_refl 279)] at h
          have hfr' : Fact 279 c true k (Nat.lor (Nat.land zL.red (low (Nat.mul 280 zL.count))) (Nat.shiftLeft zR.red (Nat.mul 280 zL.count))) :=
            fun x hx hb => hfr x hx ((join_lo (by change 280 * k + x < 280 * zL.count; omega)).mp hb)
          have hfb' : Fact 279 c false k (Nat.lor (Nat.land zL.blue (low (Nat.mul 280 zL.count))) (Nat.shiftLeft zR.blue (Nat.mul 280 zL.count))) :=
            fun x hx hb => hfb x hx ((join_lo (by change 280 * k + x < 280 * zL.count; omega)).mp hb)
          exact trailSplit_sound hn (hd :: tl) g' (active280 (tiles g' 1) tot) _ k
            hk' active280_sub (active280_bit hk' hk_tot) (clip_sound hfr' hfb') h
    · -- Witness goes to R!
      have hblue : ∀ y, y < 279 → AtBit j mask y → c y = false := by
        intro y hy hmy
        cases hcy : c y with
        | false => rfl
        | true =>
          exfalso; apply hred; intro z hz hmz
          rw [← hmuniq j y z hj hy hz hmy hmz]; exact hcy
      have hsR0 : StateOk g j c (s.1, Nat.lor s.2 mask) :=
        ⟨hs.1, fun x hx hi => (bit_or.mp hi).elim (hs.2.1 x hx) (hblue x hx),
         hs.2.2.1, fun i hi => (bit_or.mp hi).elim (hs.2.2.2 i) (hmsub i)⟩
      have htR : StateOk g j c tR := adv15315_sound hn hj fuelNext hsR0
      have haR : Bit aR (280 * j) := unres280_bit hj htR ha
      cases hL0 : Nat.beq aL 0 with
      | true =>
        rw [hL0] at h; dsimp only at h
        rw [nonzero_mask haR] at h; dsimp only at h
        cases tail with
        | nil => exact Bool.noConfusion h
        | cons hd tl =>
          dsimp only at h
          have ⟨hcnt, k, hk, hfr, hfb⟩ := compactSWAR_cover hg14 hj (unres280_sub ha_sub) haR htR
          let zR := compactSWAR g t1 aR tR
          let g' := width zR.count
          have hg'_le : g' ≤ g := width_le hcnt
          have hk' : k < 2 ^ g' := Nat.lt_of_lt_of_le hk (width_ge (Nat.le_trans hcnt (pow2_le_pow2 g 24 (by omega))))
          rw [t1Tab_eq g', tiles_sub_eq g' 279 (Nat.le_refl 279)] at h
          exact trailSplit_sound hn (hd :: tl) g' (active280 (tiles g' 1) zR.count) _ k
            hk' active280_sub (active280_bit hk' hk) (clip_sound hfr hfb) h
      | false =>
        rw [hL0] at h; dsimp only at h
        rw [nonzero_mask haR] at h; dsimp only at h
        cases tail with
        | nil => exact Bool.noConfusion h
        | cons hd tl =>
          dsimp only at h
          let zL := compactSWAR g t1 aL tL
          let zR := compactSWAR g t1 aR tR
          have ⟨hcntR, k, hk, hfr, hfb⟩ := compactSWAR_cover hg14 hj (unres280_sub ha_sub) haR htR
          change zR.count ≤ 2 ^ g at hcntR; change k < zR.count at hk
          have hcntL : zL.count ≤ 2 ^ g := by
            dsimp only [zL, compactSWAR]
            split
            · exact Nat.zero_le _
            · split
              · exact Nat.le_of_eq ((shl_eq 1 g).trans (Nat.one_mul (2 ^ g)))
              · change (1 <<< g) - _ ≤ 2 ^ g; rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.sub_le _ _
          let tot := Nat.add zL.count zR.count
          have htot_le : tot ≤ 2 ^ (g + 1) := by change zL.count + zR.count ≤ _; rw [Nat.pow_succ]; omega
          let g' := width tot
          have hg'_le : g' ≤ g + 1 := width_le htot_le
          have hk_tot : zL.count + k < tot := by change zL.count + k < zL.count + zR.count; omega
          have hk' : zL.count + k < 2 ^ g' := Nat.lt_of_lt_of_le hk_tot (width_ge (Nat.le_trans htot_le (pow2_le_pow2 (g + 1) 24 (by omega))))
          rw [t1Tab_eq g', tiles_sub_eq g' 279 (Nat.le_refl 279)] at h
          have hfr' : Fact 279 c true (zL.count + k) (Nat.lor (Nat.land zL.red (low (Nat.mul 280 zL.count))) (Nat.shiftLeft zR.red (Nat.mul 280 zL.count))) := by
            intro x hx hb
            have h' := (join_hi (by change 280 * zL.count ≤ 280 * (zL.count + k) + x; omega)).mp hb
            have heq : 280 * (zL.count + k) + x - Nat.mul 280 zL.count = 280 * k + x := by change 280 * (zL.count + k) + x - 280 * zL.count = _; omega
            rw [heq] at h'; exact hfr x hx h'
          have hfb' : Fact 279 c false (zL.count + k) (Nat.lor (Nat.land zL.blue (low (Nat.mul 280 zL.count))) (Nat.shiftLeft zR.blue (Nat.mul 280 zL.count))) := by
            intro x hx hb
            have h' := (join_hi (by change 280 * zL.count ≤ 280 * (zL.count + k) + x; omega)).mp hb
            have heq : 280 * (zL.count + k) + x - Nat.mul 280 zL.count = 280 * k + x := by change 280 * (zL.count + k) + x - 280 * zL.count = _; omega
            rw [heq] at h'; exact hfb x hx h'
          exact trailSplit_sound hn (hd :: tl) g' (active280 (tiles g' 1) tot) _ (zL.count + k)
            hk' active280_sub (active280_bit hk' hk_tot) (clip_sound hfr' hfb') h
private structure Block where
  size : Nat
  red : Nat
  blue : Nat
  rest : Nat
private def collect280 : Nat → Nat → (Nat × Nat) → Block
  | 0, code, s => ⟨1, s.1, s.2, code⟩
  | fuel + 1, code, s =>
    if Nat.beq (Nat.land code 1) 0 then
      ⟨1, s.1, s.2, Nat.shiftRight code 1⟩
    else
      let pv := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 pv
      let l := collect280 fuel (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect280 fuel l.rest (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 280 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red, joinBits off l.blue r.blue, r.rest⟩
private theorem collect280_cover {c : Nat → Bool} :
    ∀ (fuel code : Nat) (s : Nat × Nat),
      Fact 279 c true 0 s.1 → Fact 279 c false 0 s.2 →
      ∃ j, j < (collect280 fuel code s).size ∧
        Fact 279 c true j (collect280 fuel code s).red ∧
        Fact 279 c false j (collect280 fuel code s).blue
  | 0, _, _, fr, fb => ⟨0, Nat.zero_lt_one, fr, fb⟩
  | fuel + 1, code, s, fr, fb => by
    rw [collect280]
    by_cases h0 : Nat.beq (Nat.land code 1) 0 = true
    · rw [if_pos h0]; exact ⟨0, Nat.zero_lt_one, fr, fb⟩
    · rw [if_neg h0]; dsimp only
      let pv := Nat.land (Nat.shiftRight code 1) 511
      let bit := Nat.shiftLeft 1 pv
      let l := collect280 fuel (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2)
      let r := collect280 fuel l.rest (s.1, Nat.lor s.2 bit)
      cases hpv : c pv with
      | true =>
        rcases collect280_cover fuel (Nat.shiftRight code 10) (Nat.lor s.1 bit, s.2) (fact_bit fr hpv) fb with ⟨j, hj, hfr, hfb⟩
        change j < l.size at hj
        refine ⟨j, by change j < l.size + r.size; omega, ?_, ?_⟩
        · intro x hx h; exact hfr x hx ((join_lo (by change 280 * j + x < 280 * l.size; omega)).mp h)
        · intro x hx h; exact hfb x hx ((join_lo (by change 280 * j + x < 280 * l.size; omega)).mp h)
      | false =>
        rcases collect280_cover fuel l.rest (s.1, Nat.lor s.2 bit) fr (fact_bit fb hpv) with ⟨j, hj, hfr, hfb⟩
        change j < r.size at hj
        refine ⟨l.size + j, by change l.size + j < l.size + r.size; omega, ?_, ?_⟩
        · intro x hx h
          have h' := (join_hi (by change 280 * l.size ≤ 280 * (l.size + j) + x; omega)).mp h
          have heq : 280 * (l.size + j) + x - Nat.mul 280 l.size = 280 * j + x := by change 280 * (l.size + j) + x - 280 * l.size = _; omega
          change Bit r.red (280 * (l.size + j) + x - Nat.mul 280 l.size) at h'
          rw [heq] at h'; exact hfr x hx h'
        · intro x hx h
          have h' := (join_hi (by change 280 * l.size ≤ 280 * (l.size + j) + x; omega)).mp h
          have heq : 280 * (l.size + j) + x - Nat.mul 280 l.size = 280 * j + x := by change 280 * (l.size + j) + x - 280 * l.size = _; omega
          change Bit r.blue (280 * (l.size + j) + x - Nat.mul 280 l.size) at h'
          rw [heq] at h'; exact hfb x hx h'
private def ClosedState (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal 279 c → Fact 279 c true 0 s.1 → Fact 279 c false 0 s.2 → False
private def collectList280 : List (Nat × Nat × Nat × Nat) → Lanes
  | [] => ⟨0, 0, 0⟩
  | (h, code, r, b) :: rest =>
    let z := collect280 (Nat.add h 1) code (r, b)
    match rest with
    | [] => ⟨z.size, z.red, z.blue⟩
    | _ =>
      let tl := collectList280 rest
      let off := Nat.mul 280 z.size
      ⟨Nat.add z.size tl.count,
       Nat.lor (Nat.land z.red (low off)) (Nat.shiftLeft tl.red off),
       Nat.lor (Nat.land z.blue (low off)) (Nat.shiftLeft tl.blue off)⟩
private def ClosedList : List (Nat × Nat) → Prop
  | [] => True
  | s :: rest => ClosedState s ∧ ClosedList rest
private def itemsStates : List (Nat × Nat × Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (_, _, r, b) :: rest => (r, b) :: itemsStates rest
private theorem collectList280_cover {c : Nat → Bool} :
    ∀ (items : List (Nat × Nat × Nat × Nat)) (h code r b : Nat),
      (h, code, r, b) ∈ items →
      Fact 279 c true 0 r → Fact 279 c false 0 b →
      ∃ j, j < (collectList280 items).count ∧
        Fact 279 c true j (collectList280 items).red ∧
        Fact 279 c false j (collectList280 items).blue
  | [], _, _, _, _, hmem, _, _ => by cases hmem
  | (h0, code0, r0, b0) :: [], h, code, r, b, hmem, fr, fb => by
    cases hmem with
    | head => unfold collectList280; dsimp only; exact collect280_cover (h0 + 1) code0 (r0, b0) fr fb
    | tail _ h' => cases h'
  | (h0, code0, r0, b0) :: hd2 :: tl2, h, code, r, b, hmem, fr, fb => by
    unfold collectList280; dsimp only
    let z := collect280 (Nat.add h0 1) code0 (r0, b0)
    let rest := collectList280 (hd2 :: tl2)
    cases hmem with
    | head =>
      rcases collect280_cover (h0 + 1) code0 (r0, b0) fr fb with ⟨j, hj, hfr, hfb⟩
      change j < z.size at hj
      refine ⟨j, by change j < z.size + rest.count; omega, ?_, ?_⟩
      · intro x hx hb; exact hfr x hx ((join_lo (by change 280 * j + x < 280 * z.size; omega)).mp hb)
      · intro x hx hb; exact hfb x hx ((join_lo (by change 280 * j + x < 280 * z.size; omega)).mp hb)
    | tail _ hmem' =>
      rcases collectList280_cover (hd2 :: tl2) h code r b hmem' fr fb with ⟨j, hj, hfr, hfb⟩
      change j < rest.count at hj
      refine ⟨z.size + j, by change z.size + j < z.size + rest.count; omega, ?_, ?_⟩
      · intro x hx hb
        have h' := (join_hi (by change 280 * z.size ≤ 280 * (z.size + j) + x; omega)).mp hb
        have heq : 280 * (z.size + j) + x - Nat.mul 280 z.size = 280 * j + x := by change 280 * (z.size + j) + x - 280 * z.size = _; omega
        rw [heq] at h'; exact hfr x hx h'
      · intro x hx hb
        have h' := (join_hi (by change 280 * z.size ≤ 280 * (z.size + j) + x; omega)).mp hb
        have heq : 280 * (z.size + j) + x - Nat.mul 280 z.size = 280 * j + x := by change 280 * (z.size + j) + x - 280 * z.size = _; omega
        rw [heq] at h'; exact hfb x hx h'
private def rejectSplit (g : Nat) (items : List (Nat × Nat × Nat × Nat)) : Bool :=
  let z := collectList280 items
  let t1 := t1Tab g
  let M := Nat.sub (Nat.shiftLeft t1 279) t1
  if !(Nat.ble g 12 && Nat.ble z.count (Nat.shiftLeft 1 g)) then false
  else
    let t0 := adv15315 t1 M 2 (Nat.land z.red M, Nat.land z.blue M)
    let a0 := unres280 t1 (active280 t1 z.count) t0
    if Nat.beq a0 0 then true
    else
      let z0 := compactSWAR g t1 a0 t0
      let g0 := width z0.count
      let t10 := t1Tab g0
      let M0 := Nat.sub (Nat.shiftLeft t10 279) t10
      trailSplit
        [(true,1),(true,1),(true,1),(true,1),(true,1),(true,1),(true,1),(true,1),(true,1),(true,1),
         (false,1),(false,1),(false,4)]
        g0 t10 (active280 t10 z0.count) (Nat.land z0.red M0, Nat.land z0.blue M0)
private theorem rejectSplit_closed_one {g : Nat} {items : List (Nat × Nat × Nat × Nat)}
    (hchk : rejectSplit g items = true) {h code r b : Nat} (hmem : (h, code, r, b) ∈ items) :
    ClosedState (r, b) := by
  intro c hn fr fb
  unfold rejectSplit at hchk
  dsimp only at hchk
  cases hgd : (Nat.ble g 12 && Nat.ble (collectList280 items).count (Nat.shiftLeft 1 g)) with
  | false => rw [hgd] at hchk; exact Bool.noConfusion hchk
  | true =>
    rw [hgd] at hchk; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
    rcases Bool.and_eq_true_iff.mp hgd with ⟨hg12, hsz⟩
    have hg14 : g ≤ 14 := by have := Nat.ble_eq.mp hg12; omega
    have hsize : (collectList280 items).count ≤ 2 ^ g := by
      have hs := Nat.ble_eq.mp hsz; rw [shl_eq, Nat.one_mul] at hs; exact hs
    rcases collectList280_cover items h code r b hmem fr fb with ⟨j, hj, hfr, hfb⟩
    have hj' : j < 2 ^ g := Nat.lt_of_lt_of_le hj hsize
    rw [t1Tab_eq g, tiles_sub_eq g 279 (Nat.le_refl 279)] at hchk
    let t1 := tiles g 1
    let M := tiles g (low 279)
    let z := collectList280 items
    let t0 := adv15315 t1 M 2 (Nat.land z.red M, Nat.land z.blue M)
    have ht0 : StateOk g j c t0 := adv15315_sound hn hj' 2 (clip_sound hfr hfb)
    let a0 := unres280 t1 (active280 t1 z.count) t0
    have ha0 : Bit a0 (280 * j) := unres280_bit hj' ht0 (active280_bit hj' hj)
    rw [nonzero_mask ha0] at hchk; simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    have ⟨hcnt0, k, hk, hfr0, hfb0⟩ := compactSWAR_cover hg14 hj' (unres280_sub active280_sub) ha0 ht0
    let z0 := compactSWAR g t1 a0 t0
    let g0 := width z0.count
    have hk' : k < 2 ^ g0 := Nat.lt_of_lt_of_le hk (width_ge (Nat.le_trans hcnt0 (pow2_le_pow2 g 24 (by omega))))
    rw [t1Tab_eq g0, tiles_sub_eq g0 279 (Nat.le_refl 279)] at hchk
    exact trailSplit_sound hn _ g0 (active280 (tiles g0 1) z0.count) _ k hk' active280_sub (active280_bit hk' hk) (clip_sound hfr0 hfb0) hchk
private theorem rejectSplit_sound {g : Nat} {items : List (Nat × Nat × Nat × Nat)}
    (hchk : rejectSplit g items = true) : ClosedList (itemsStates items) := by
  have haux : ∀ l, (∀ x, x ∈ l → x ∈ items) → ClosedList (itemsStates l) := by
    intro l
    induction l with
    | nil => intro _; exact trivial
    | cons hd tl ih =>
      rcases hd with ⟨h, code, r, b⟩
      intro hsub
      exact ⟨rejectSplit_closed_one hchk (hsub _ (List.Mem.head _)),
             ih (fun x hx => hsub x (List.Mem.tail _ hx))⟩
  exact haux items (fun _ h => h)

private theorem br2 {p r b : Nat} (h1 : ClosedState (Nat.lor r (Nat.shiftLeft 1 p), b))
    (h2 : ClosedState (r, Nat.lor b (Nat.shiftLeft 1 p))) : ClosedState (r, b) := by
  intro c hn fr fb
  cases hc : c p with
  | true => exact h1 c hn (fact_bit fr hc) fb
  | false => exact h2 c hn fr (fact_bit fb hc)

private theorem not_goal {c : Nat → Bool}
    (hav : ∀ (b : Bool) (a d : Nat), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : Nat, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hall⟩
  refine hav b a d hd hbd (fun t ht => hall ⟨t, ?_⟩ ht)
  cases b
  · change t ≤ 16 at ht; omega
  · change t ≤ 2 at ht; omega

private def B278 : Nat := Nat.shiftLeft 1 278
private def T (h c sr r sb b : Nat) : Nat × Nat × Nat × Nat :=
  (h, c, Nat.shiftLeft r sr, Nat.lor B278 (Nat.shiftLeft b sb))
private def R (g : Nat) (l : List (Nat × Nat × Nat × Nat)) (h : rejectSplit g l = true) :=
  PLift.up (rejectSplit_sound h)

private theorem mk_cube_fact {c : Nat → Bool} :
    ∀ (lits : List (Nat × Bool)) (r b : Nat),
      (∀ x, x < 279 → AtBit 0 r x → c x = true) →
      (∀ x, x < 279 → AtBit 0 b x → c x = false) →
      (∀ p ∈ lits, c p.1 = p.2) →
      let st := lits.foldl (fun (st : Nat × Nat) (p : Nat × Bool) =>
        if p.2 then (Nat.lor st.1 (Nat.shiftLeft 1 p.1), st.2)
        else (st.1, Nat.lor st.2 (Nat.shiftLeft 1 p.1))) (r, b)
      Fact 279 c true 0 st.1 ∧ Fact 279 c false 0 st.2
  | [], _, _, fr, fb, _ => ⟨fr, fb⟩
  | (v, col) :: rest, r, b, fr, fb, hall => by
    dsimp only [List.foldl]
    have h0 : c v = col := hall (v, col) (List.Mem.head _)
    have hrest : ∀ p ∈ rest, c p.1 = p.2 := fun p hp => hall p (List.Mem.tail _ hp)
    cases col with
    | true => exact mk_cube_fact rest _ b (fact_bit fr h0) fb hrest
    | false => exact mk_cube_fact rest r _ fr (fact_bit fb h0) hrest

private def s0 := R 7 [T 19 0x1791415745e54f16f1890b5654615870d71c6bcaa21ce1763ad6330e31d4f4bc2fc2dc364cb1952ea2dec29652b54107d9b24257104cb523e55105f8e32dc19e2e4b28b716a3949f96f21e38cd91ba314ad0b19b208f264589ba658c1625571790e10bd5e4c38fb544594b6aae57d39 127 0x10000008840803 126 0x409c8a0006801,T 4 0x12f0a315e3dd43 109 0x2000000004000000200200c0011 54 0x40100401084310006901421000010040100401] (by decide +kernel)
private def s1 := R 8 [T 17 0xbf23634d9d3122e91129a4946245b51124a5348d1252f47a8369050e10d26ccc38d72345549293d2f47106f8e32140d319638c46c0517e4eb3a3d54d165494b90a933a38a624ce8e2282474850a1acea6925314624998710c721e42863a226e850c9e8310ba1cda713e2867b8cb1411a44dc4dd4314359c2caa18c50f459c696cc2e4718cb17e3143ac63a865585484dabe315870a3871b922867b96765459d4d674ad 100 0x104000004004018000201 76 0x1100001084001a505084100000001,T 8 0x1835a44ed7957c4f49db2e2769389d93d6244ed51 69 0x420000000000200200c00000002000001 89 0x1004010842000d202842100401] (by decide +kernel)
private def s2 := R 7 [T 11 0x912543a21945d0a21ea1041e4912341226d8738cf17631cf709159c990c09228286a4c08ca105306618d3744692b41cd5e4ca8f236436cb39321321685b8bb15a1766d8fe85b8df675830c759c2dcbf5841e4448693c4a5 114 0x14001001006001 80 0x1a00400000554011,T 4 0x1991632cabe8f1 109 0x11060020080101 114 0x10042008003000680b421] (by decide +kernel)
private def s3 := R 7 [T 13 0x8f14a4fc3c86d92f7344bcbabbe3d433c6584b9b6cb832c609b64bcbab7219a14e5189525e14e6d832c5599a1565185592a4bc33c658c91826d886bb85189525e141324608cb36c9b0cb0831566da3e15659c2accd0fb24608b594a6956518a68651921691a4a98a527e4b832cb9a7e4184189b0e2559b64bcc7 86 0x8010010064000400001 113 0x5822000d002001,T 3 0x8932d1f 99 0x40008008030010001 109 0x84010842000d2028421] (by decide +kernel)
private def s4 := R 7 [T 11 0x1025a43ac36c738cb2ec578574db1ce3ac57ad23c81b440b5a14f6b4950a79a631c5797a3a211ac4941574b90a31b632c5742ce3084913abc84a9712bad484a95d1025c9a62a21e4bb0c095134c738cb31c99 98 0x100010010060200001 84 0x1004001a4050051041001,T 4 0x15347c91927 95 0x200000880080340002001 126 0x4008006801] (by decide +kernel)
private def s5 := R 7 [T 13 0xb38bf19e49d5f28e54c59d3b15f16eab842856b460c3266fd9a32c42daaf9530ad48cc7296a185694714354c59cb7a7665835c8d13a091744ca97a3645b4c94441722b46485c8c91c218b9215a15a248196c4085234b91ea395990f5364df 124 0x1000004000404004019 126 0x440144450006801,T 3 0xd929436c99 96 0x400040040180800001 74 0x411004010006d014010000100401] (by decide +kernel)
private def s6 := R 7 [T 11 0x5282649c94a0df31c9d38425437d890639be32cab8638db4bc850728c750c31cdf2ae4bc9906f8d31ae468950d7295112e418524452ba22d6222fc8b5ba25c858c9b95d39c718619232726bb2a1727097a17d17718e52dc533a296c48e214f4bcafa721854eca1937444cd 124 0x100404004019 100 0x100001004001a004000001,T 8 0x508b92ae39c679ea29e29c9d07d24a29cbd 99 0x208008030102001 87 0x20080034a0a008208209] (by decide +kernel)
private def s7 := R 7 [T 13 0x15a588a896d1552340d42086989a4e9050718710aaa18d32b4c906995a6c831c9c91f5044dc6b91f474f50b11326e858543141544a3884a9670817643d41234276a094a5f48298a2e646c7d8af8c485f8d9324b2aaa9d8a091d20a0410a6b99070d91f69ea8e1625055f2ca16567c8498123ab0a860a61dc5f86ea0e2be62c8491d5849e88e9eaa58a192f38c59 109 0x8000004000000200200c0001 34 0x10040108421000690142100001004010040000001,T 3 0x30a6a4534d1 117 0xc010000600208801 126 0x404020800006803] (by decide +kernel)
private def s8 := R 7 [T 15 0x2a96d11a4c82549962432d09073996095264d32b42668498a2ae534658528535890c54c4b894121450c9712709750ca31767582868d93b196518bb33c59c27a468c515a9284a8828fea185689932c4154d34cc90bb0cb3ac2c46784a93212a5b9a60a55048e96529a6f972171352282c4932424dd 120 0x2000040040181 84 0x1084001a4050842009401,T 2 0x9d94b 124 0x2000500004004019 95 0x1001249800340080040001] (by decide +kernel)
private def s9 := R 7 [T 10 0x851be28d550ab8a368c4f4d19d330ca98a9b2e0b4aaae98aa906b99962a632eb98434d199328c5bd731864d864c43462b465182e48696d16e68aa647ab62be1062d65eda328c264518df17121a2bebdb462f6e99861be3d4af95b296b98468a90df38437cc554d37 109 0x1060020084001 107 0x40000351584441,T 2 0x4745b505 117 0x20000000001600200805 114 0x42008001000680b401] (by decide +kernel)
private def s10 := R 7 [T 13 0x28e52cae8638dd16e37c7146a5b133a584a508531452ca397a0816c4ce93a8485753b26e1bea386389d1331be6689997a44b122ae51ca595d147296e486f95d296fc8490c2544124309516241465f8c70df18e628dd13a8489d94b66499 112 0x1000000004004418001 88 0x14001104001a005000101001] (by decide +kernel)
private def s11 := R 7 [T 13 0x47c3147a99132e988718fb4dc5a4ce8b19575e415ab2b52a18296bcaca37e2ed692a2b984147b90f51c5e54b2a2b683082385d8cd0b453461734535b31731f6a58608cd1bab2ac22760ad5943d56150c5845856552c3b26fd6951c4c4a19615042669b866ac21ae424838c51863d543535a31410a513a3745d0f1282588bc8390fb55c8499a26e4c4b6a0a222504a6b222c83ec69aa226ea6898a8220e4dcaba862864dc7643edc332eb996d51cb3 84 0x10000000000000000000000040040180002000001 74 0x1000000040100401004210842100069014210000100001] (by decide +kernel)
private def s12 := R 7 [T 13 0x17b30a23618e9c9913065f863cbdaee47c48cc70afa721ae888c16b4305910c760ccd0bba8648c31d1b23eb385ac9c9574ec36e31d992ba5ecb3a861be3851b3dc3043056b2722864dd110e146d4b063ad65b4b48758e363c3b2919831c632ab1b0a1d646d671435ed2f 124 0x180004004019 126 0x4110006801] (by decide +kernel)
private def s13 := R 7 [T 12 0x2ea22c6690f1c6352334878e32ee5cdb11371ad2aa5d5430b746c50cab8c143d6b034b662aa1b28d8b71e64a8a58db1622c22dccd304fb032c8b0c730c7d8a63ea77c7d47d0d918e4c8fa94e18e3bc989df13d7d4c31fc6ec9b87dac660b2a019b523345b85396b1f6b3a3616e9b90f61c2dc304cd1c643d33 127 0x42000800803 100 0x100804104005a045000001] (by decide +kernel)
private def s14 := R 7 [T 12 0xa51c25b41ea27ac089eada0c31822156d654b10a918a708544c715528e4fc8799e2c26184a982528aa93d2c25e83d5552c2a6b1225e47c3ec918ef59c54ca895d49441d6d0b11072945ea7a08398e33c6194a2f5550a58bbbca296de94a3d47096d58599 76 0x1000000004004018004000000001 108 0x1000001000001004001a4050001] (by decide +kernel)
private def s15 := R 7 [T 14 0x4d11e5ad850c1674aa84949eb16182ce843c82b526749eace5560913d2ab1283484a8a195a8e8e127427a7089d9953d4554b6a3a408d48f53c41eac2afa0c32663d471b52614aa8c299d2aae4830c5f90221e4f4659051c45888f9b31ae1eace96d39ae88b6a225486a4690aa3d48eaa20951622346d0b6b9a4f48511f2663d47189eba289449038c1d08a2f5a30b11dc4f4950df59c9d6047341a48eb5233ac28f53c5f9 100 0x1000004000004004018000201 12 0x1000000010001110001084001a5050841000100010000000000010001,T 3 0x18699923 94 0x100100602000001 96 0x1004001a4054073ae5] (by decide +kernel)
private def s16 := R 7 [T 12 0x33a61457d79061b3218ad48d69b95e4be82ed7b33259d9513b615510774be99559c59d4f664374d4b022ce9c83758f2f659d795b41f4b695114a1bd14ae4877b726c8a194b38a6859917d0a1af66649f9675dc5f44898114a5b5536a42fabb95f5e56103bc16855604ca8caadacc8bb93b5e55d 76 0x4005018004000000001 112 0x100045104001a405001] (by decide +kernel)
private def s17 := R 7 [T 13 0x591ba4e83886d294c92121ea294991b226616147c8388391f4bc99a9616720eab9532ba9d8a994b4f4186fa875107654be87a9621865296520aa39522663dc7a89790752c9e8274569923747a8d951c51c3ed574ec9b0c9222189332a382ed891ce4bd3b13b266a994a12f52c99a3a414c5 109 0xa0000000200200c0001 105 0x408842000d20284281] (by decide +kernel)
private def s18 := R 7 [T 18 0x39c5cca78b9907644c19462469e83e93d18a8287d93b2fc474734d4b1226e305772ca39d4b0e32e67b87d90f0bb19e46c8890f29e2e641d91306518568891c61c64385d0ad28d4b13b2469e83e93d18a8287d888a964ecbf13b2367bbbe20a2aa495ad0e111a1a58914d20abb892aca18a8e8e716453c4749db2260c4ec7185d09395a51a9618a82857d891ce9e88d9ee2964ecbf68c54448d3d11b52c11a1a5894ed85 49 0x400000000000200200c0000000200000000001 59 0x4010042108003480a1084010040108401,T 4 0x7d87d9822dc6e4df 124 0x900084004019 126 0x34952006801] (by decide +kernel)
private def s19 := R 7 [T 11 0x5ad5d2c62fa5ad4f1332862d6aa8be98f2d6a7a5e067b3268cb3a86286ab8429750e52b492ac6286aea820cb1a630c6da86286b1860ccd17a7da8e0b3aae574a3a4e0b937c2bac49967086f8b1a4a6986255d17f68cb3a863422ae575895b53b 124 0x100000404004019 126 0x402044010006801] (by decide +kernel)
private def s20 := R 7 [T 12 0xca91a1a58913e19359cb1aee15ab286da3a18a444758b92126548ebb21b632c36cf30ab1ae7d8f706396f36c7b9ca35219657c4a9722beca91d38d3f0729fd3ca7347d0d91b6568c511d25439a7f4f28fa20a4bcad0e31ee4a8af963314630719b63953f65c306c4841def3b26191d0fe9cd1f438c950d917256aca3864fccb87d8f31ca5694f1c6b18778f70b538d6711d57c8f 94 0x400000081100100600000001 82 0x4000400400000680100010000001,T 4 0x5e8c58e93854f 117 0x8000000000000601200805 114 0x10042088801800680b401] (by decide +kernel)
private def s21 := R 7 [T 15 0x6145545457113b2f6c28b21a640834ca33b61bc9286f88a2055d0b528651c61923254255a901241eb3a14c3cc92ae261c590679232625a88a20a4087392acc834cb10f70d32c4488e11a56905d97116a3dc2c4cb37c7385754d2ea584e1037c4510225599264791410f75345887b83c9762d4e10e1196758d32e41626f82ecb796d2c64cc8d16a1764b9c234d09 98 0x800010010060000001 84 0x1084001a4051846059401] (by decide +kernel)
private def s22 := R 7 [T 14 0x19a47c5e8c101e2d48d20fe34ccd302176534f5254116ae85ea4a1ea1a5411be4282fd8132a27638c5d8d318a4f56d19a4e8594a08b21344a87f136061494538df1c46294a6486284a8dd0fe0df294710951ba4d8c532479054d2f49443d6714b2a63ed1f1112a64eca58fb4dc7546390f4f4a90cd0d213d334628dd2a423a628dd1e40e2314a519a3d44ed9532569 109 0x80008000200200c0001 76 0x1084001a405085000000001,T 6 0x1a2b4961384a0905 117 0x8000000000001600200805 114 0x10042088001000680b401] (by decide +kernel)
private def s23 := R 7 [T 11 0x6d91120a38433c4448e9b218a4748299a29650ce10db105334314d9189385c12045449e89eabe1115e55b1372365f5691255945343855b13d57cb28da20a2ca70911165ad14d2224748281326d8cf5343348f92719e8e91120af4888905704474829116b495 117 0x1000000000600200805 94 0x4010042008001000680b40100401] (by decide +kernel)
private def s24 := R 7 [T 12 0xc324a294568a5825234c1122102284244508d2b4834cef026d433ecdb0c48fa214dd05e4c8ba26e4390dd1443492224a1ba9786696e408928c1285090668d33bc25e2fca59e63dcd714f1160ab1f42fc8b4947d8a7186718624608712c21a898909214dd16112721e6252f39ca9 94 0x1000000100110600000001 68 0x1104001a00500110101100001] (by decide +kernel)
private def s25 := R 7 [T 14 0x892122a4d4ac24c44bd692a212f5a461d3903915284aca2aa5d44c5993aa2c24f55d195614b48d49951992c2c09121a63eca91a32d661d391432625844bd3d425891692722725a83f9a6305112091312c2c489e9616a4664890d69976a4a91995a44dc9896142571 94 0x8000100100600010001 99 0x10002108003480a11e603] (by decide +kernel)
private def s26 := R 7 [T 12 0x27635c53ae63ec5d5070b995f2aebc8afb0a928bb95729657c2bed6aea20e55c88aba35ac2ace0a934a1c6c298d0c519b0682a5a531a575dd234774468ba15d774fa8ea0e3664635d52956109ca0d2345cdad139222bc879ac235a1743a8a55d54f 74 0x6010010060000000000001 94 0x41001401001691142100001] (by decide +kernel)
private def s27 := R 7 [T 11 0xb78eeaee6a4c5aa652c286a994725eab85aca5b3e30ebb8a9957296c5abe1851676a459d770bd30626670b163921be97987655530a190f266a9899a5e286a3aae286a58c28705a31d9382b3b2a49c6157757d750c69f50d88fe362364536cc31a3f8c98a6e486f96b4bd5313b0e337c888c993f2dea1abe1732866f8c30e35ac35c6c8e53ed570fb52d6d 124 0x1000000000404004019 126 0x441144450006801] (by decide +kernel)
private def s28 := R 7 [T 11 0x2d657d7d18b33a615750d4b1665c1a93858b615651632d61de5ad8117f1debaa7a0cab8217638c6397f6a47041bedcb163a5855946046c9650f916e43c82af6a68ca8df85c8e31c2ca9a23166f8b2a125ad7556c17d6049d9b118168cdf07a8c52fac08beb466c4d114d2ca5f50918b5ad67 117 0x10008600200801 126 0x444160000006803] (by decide +kernel)
private def s29 := R 7 [T 13 0xb293520a0b3206374c7b1658d890c7aca4d411a36c36d4361c6886294353c92b522c616a50d8b0bf16ac0b124c8598b387ba86c084cc6197ec58c097517531ae48a69376a4cca9e19e2fc5bac65c85f90523a5f4c48be9891a4534c48b2312414b95a41ce1c2778bf62c634334798d1286bea9e0b55f4c698958cd9 94 0x408000300100400800001 126 0x400000040006843] (by decide +kernel)
private def s30 := R 7 [T 12 0x5c5e521a3d4da87ab123025a4495c118169460597033cb52fc66b127080826458932a468e1152b68c58990b519e7087b9521c63faf60bf574a9a4e18237d5f0c91ea15736c6bb2e0b9694d98a39656246059738432ec499515d28e54ca91c21ea38c7f5b45cc71867952384b6af61ee54d270df57c6f 124 0x2000000080000204004019 33 0x200000005926000d00200000000080000200000801] (by decide +kernel)
private def s31 := R 7 [T 13 0x1e616b34c8b0f31ac3746f8f746c2845c8c514e18a49ca39572cceb13d2ea7d82e4be992504888759ee0c9594be91d0d9535830dd1b23accd11d16529ac4939282585757d40450bad68a52fa648d68a550436511175474a6b3a1f634c1362ccc918a758a09e229a6cb920fb1d6ba85e99a3ddb3 74 0x808010010060000002000001 96 0x108001084801a4050842001] (by decide +kernel)
private def s32 := R 7 [T 14 0x1864ccbf86658b32c718ef05fafe176778e314b31a64d97494192595991ca29651cf95542129e9472664d428e654d19be0aa7d4554638f57042d46391234635ee9b1a998c68c7494bf1350c71ea999962667783d53338d670df1355ac84859ddb27672cb5b1a1f24d5750f764d43 117 0x80020010000600200801 126 0x444040040006803] (by decide +kernel)
private def s33 := R 8 [T 16 0x13723ec489d9375443748795536a1c6bf8a5af25cd5f1071c69388d93b26638d9707f182186558d750c4ec879231b23246785cc83aca48c9d9ba2c25cc878e120e628709721971ceb89870e72acbf0a5a62554a19c612e6b87611220e628758cf2e4234b291d1ce7185d9ae0e130265c3710923a479551ce5f8b213b27a296698c51c2c4835c8311e1fd971892f2af89da4e18a3845a91115635d4368c23e424788fe32e624a88e111f1fc34b92222222ef884b925598718213b624a899735d85 39 0x10000000000008008030000000080000000000001 49 0x1004010842000d2028421004010042100401,T 3 0x142628bd 108 0x10000000040044180011 88 0x4001104001a005000001001] (by decide +kernel)
private def s34 := R 7 [T 13 0x195282444a6869a0a17632d870d9172176d985d90567420a62b0e298414d91ba1763ecd30d91a638c7085b937375c9195282444a690567438db30b71ce374708e361c7f0709963245d84c8c91b26986e8e7314ab03ec849762dcc51923743ecd31a413728e1c4d91925a8244d9212324c51622e4d7 127 0x800100800803 74 0x4000040100069014210802508401] (by decide +kernel)
private def s35 := R 7 [T 20 0x5449d8cd20e3dc738c71bf008a18e32a241c9d8f11ee37c6d8f537a6743dc638df23e36c7a99d804810aab5a39c545776e457da10b2a86554b0b123024ec39c5ccc34dc1866256f26e5fd43066b166056109f081342618e753d7b13329e37c50cfb4fc37c33ee88d22ca2eee890227629c7d8df62567 82 0x400001000100100600100000001 76 0x100001104001b405000000040001] (by decide +kernel)
private def s36 := R 7 [T 13 0x234728eb0712942fe27ae882a4216e4c486287d37a7f60d0dd9675ec57d7f7748d059d7b0ad5fcc3bba3a85c4ad06fb0e62c5c5896f45c5fd0df1961c456a7a5288d90f27e316a1a0ad282c45d0d31d437c61a1505d83216e35c7937302858bca8e833caf9de112758e31be5285dd4321e46c9fa0ace82aedd99f2968e855d1d29667c8d13f41585 102 0x4004401001006000001 126 0x1000010010006801,T 5 0x5855f2d663907 113 0x6002018011 126 0x10042108420080030006803] (by decide +kernel)
private def s37 := R 7 [T 12 0x3857b2ce54c17630ca713e2ac5b91a22420e4d84d88d0e2af86e96e0b71f64f4919861ea67a861b932a88892afab68b09c2588888ce9116645357d1020cd16ef484539a1f4a0ac25284453314e5040fa5b8528b12ecd711129a6789299a374a1 60 0x1000000040040180040000000000001 76 0x1000001014001a405000100410501] (by decide +kernel)
private def s38 := R 7 [T 14 0x2824086d1251145488297d254282368451521057f42f47734659c7f14120a4abea0f20f24083153321e2287a8da32a5e850ce11ea5587583d54367c9990f1fc3d49572431c8793311f2864dc408450e726e368398f71965e8a6282444ab0b92623d49516723e3fb660ea714282709116b43850567413767c54de713770ceb18e43d87 76 0x100000004000004004018000200000001 108 0x1000001100001084001a5050841,T 5 0x9e90f2364cc37d37 44 0x10080000020000400401800020000000000000001 34 0x10040100421200690142100001004010040000001] (by decide +kernel)
private def s39 := R 7 [T 13 0x2f4818c726c2ec7b91e32c534ef0c5a4e57c7796d18a2c83d2649a1222af8afaf65b4778c50df26e2ca6494d1cc3427c9050bd444b294d0fdf907199e39c14c5d923082082d098b2662da6155f3e462c629de057082c593318557c534c52f463c9b94d3948d 117 0x8014000600200801 126 0x20010008000000404000800006803,T 7 0x29646d5f0d9a96b58c49910b13dc8294b4ec54547 69 0x10000000020000000000200200c00000002000001 79 0x401004010042108003480a10840100401] (by decide +kernel)
private def s40 := R 7 [T 13 0x5b4bb85c8c79d231e6ca9e918429a305b8b51ac4dc71b7a68cd91cd37e68c53cd191e38d39068b3a1511e2c3afa352ba8be939372c2972176748a0873b0ec4ac617e314429a31773069c877cb897b6f44f9a3364282708db2e468ce956c1c25b45b5b9352764d90b69b2c485d9d20b54446d8e12e533 117 0x840002600200801 126 0x90000006803] (by decide +kernel)
private def s41 := R 7 [T 16 0xd890f2d24ccab8648c336e2a2554b295f6643dd5d0db54c9f8db95d2a62f2504a8b1e4fc591410d7604b4951215cf175041b225d4b39461ae668f71b624e9798e0c3322186d69bb334c196705597229c658d736c97aee2363ac234648ab36d1f035c678c35b5893021aeb49620eb2e4508cb14135d4b 124 0x2000002004004019 32 0x9044001a00440200000040201000040201,T 7 0x2722723894316e29e2d49f8e52726982c2799ae394a9 88 0x1004004418000004001 98 0x40100068014005005] (by decide +kernel)
private def s42 := R 7 [T 15 0xc91661b243c9c8cd2945d8708c519a3642945987197617643cb11fdc90b120a2cc5d8bf0bf0df2cc5d8a61762cc7f6cc1b24cc7d8c323a528850e12743249c9621324e46c87a0991b2628929333845309910a2cc5d8be962186364a51fd9d0758e71f63c5552ce4f48791b2661be9bb0e1925948e85d9331b29d9950b318e2c45d8bf3852f 34 0x4000000008000100100600008000000000000000001 74 0x1004010042100069014210000100401] (by decide +kernel)
private def s43 := R 7 [T 11 0xbaaa69f8708d34ec55d1b24612f54c4fd5d13325ea695f13955ce31832ea2c46d9f625e14d28eb8981272608b51c2778608e11ea2be4d89d9332464bce335c2ea3ec5fa8e1eea0858d4148c54ca6a660594bf46c7da8e9385a4b19ad2fc2c59116960d3b1534bd7f 124 0x4404019 126 0x104920124930026801] (by decide +kernel)
private def s44 := R 7 [T 16 0x3846193b06c8c316ee38a714765c37caeafe6583856323a266c0a3e1b652c999ae14734c52d5116e7d861897ac66048e9de1ae1f64e4b714b3bc2967d95d1bea885babe3847705c85d0ea055ad1110b9834d691a296b291d1944ec9994b27218231c4ccbd16a979361be38465c30d8b32c2d51f0df2666b86694b3ec89 124 0x400000400004004019 95 0x41001249800340088040001] (by decide +kernel)
private def s45 := R 7 [T 12 0x14357c32aa194b5b45546054f5ac2aa534bab125e4a08af86dac6a88b68a1ac6c08af93329650c5455b31da70ad94329ea894d27a2a24f56d0930d718c35c5f9de126598db2e435656c999ae39c3bcf72ac2ee3955b2be2b6b68a186d8df3aecf8a7a4e282554a78db23adb9575acc762c5b4a68a889cada5354f1514f461c7b95716b31d550a6af260424c55b160bf31c6b92770c5e5a756ce3 117 0x600200881 126 0x4211842008003000e80b,T 4 0x2aa2d6c59631350c55f54f 94 0x408004300100400800001 126 0x400000000006843] (by decide +kernel)
private def s46 := R 7 [T 11 0x25e5f9461232a65f92f09297e2865394614e29a43ca997e8885389d97e5b9d623e16e508dd1ae1b314c6b9712fcd30a18d32461a639c5fa765185591e1a648c9d96e5982dc599d60b52cc8f94f34c22c61cb8a4a57423c5296a5f8698b335d1b 94 0x2000000100100600040001 93 0x842000d20284310141,T 4 0x2649c96911129a594b9 94 0x2010000100100600000801 99 0x2108003480a31ef1b] (by decide +kernel)
private def s47 := R 7 [T 12 0x12f146254d91c21f62acdf15736c2e46091d24612a6c8db05caae41c790c4aae41c8f7bc6a4bb98b05cb5236437d8955c2ac638df53c3ec6daa617b26c4099f535970fb0e11b6ab830a6c8a9794868fb16362c37c6990d1cabca9e12a09af689b102a69761726a4c49791992f2a788f8b921a1bacc98954c3124d99f53581 127 0x4000200000c800803 126 0x4000006801] (by decide +kernel)
private def s48 := R 6 [T 12 0xc49020791d4408638d2568348812842043495207b96e698e186db2e6b45843689113ac098e08f78452c1485b82611e6b4c08d6c494714b5cc52c5b91d2b4cb0c194652c6d9860195b40b4a88416048e8912fc99 110 0x40110010060001 88 0x4000001a004004100541] (by decide +kernel)
private def s49 := R 7 [T 12 0x197384b685e91b17e302cb9611ea4c8af9272da0c519e3d5816e457c93bb218157c938c0adacc9921c22f4124e889eb32302818c096d31c5e8db324224302cb9df2fcb09851ea4cb120921e4308c496d66461c66533604f916d02d0922d6cc8f164c5ad4b1c93d2664c4b0e5d4d9 117 0x80030000600200801 126 0x40000000006803,T 5 0x568f22242b4d909990216569 80 0x100000000400401808000400005 94 0x401000691140140005] (by decide +kernel)
private def s50 := R 7 [T 13 0x35a114724262e288a2864245c9311712f21684888ad680f2d49221be848664c4a869881345ab5a254b95f49904535a5f4b1030951264265311792d248837d5d2fa2ba2d46997d5850909193f4942dc992e48d1531724ec9f973171634d685cafa2e653c710712fab084bcdb1ce25e6f9322c24c4a993b29e52c8f9a504c8aa1b59d2b4a5 98 0x4010011060000001 100 0x1004001a005001401,T 6 0x2a25face2a25ecaf96d47c2dcd7 109 0x8000000060120080101 99 0x40018003405a108001] (by decide +kernel)
private def s51 := R 7 [T 11 0x1660da1f40f43e906414879720598a7164208652c40fa235393525099e1392cc2cca503d0fa0fa8290f12e5c85b49e9511b45447d284c708f81b5892c24e4b32c419423e328b08ea1e89c8fa1b4b9046a72544a134c4f4b69553326242ec638b7584d9 76 0x4004018005000000001 98 0x4000144100069014000001,T 4 0x425a90d167462d25 117 0x84012000600200801 126 0x4100120006803] (by decide +kernel)
private def s52 := R 7 [T 14 0x1b23840fe1a5c936635cc90c924a594a698209924a18e3ac4d01d0da5c9922ce52cb19c21862e4a995f24a4c4c12740451722358923a18ea68cc9a9594c91b216f2a631d1d24a4c4a68a5aca6092a32a384132caa82594dd046a8235a70855a3a62858460b12594a691d14729a57c51cafb5a23ae1874c3049b102b291d65c630c896951caf91e1823c49e98f2ce57d8109b20e4f4b99615acbd 109 0x200100200208c0001 114 0x400004210026901421,T 6 0xa6976999230d73cc4e4d3 94 0x2020100100600040001 101 0x802000d203847001] (by decide +kernel)
private def s53 := R 7 [T 11 0xf708b0f61be559c617b22c37c9b1567985e4c504f96e2ba5c9b22723645c99e2f2639d63a22e47086c8e11e22f5a915d2825e58b2ee4746248297558ccb0cb18a2e46389b9635742ae5c8af90d1c26c9be12274437c63b521d65c91d5e4db 127 0x10000002000408800803 125 0x8000000841000d003] (by decide +kernel)
private def s54 := R 8 [T 16 0x2a2bd8938cf19631487b0e32ab48b282b4db22251c070da2c5890b1ac24dd7912721e424caafa169352c68b2b22141584d4b122c24f4c8afae185f4c4ac26445f5790bdac254465569189322be8695612fabc8c60e348c8189ea7656c9986ecb8f285c91121e22243cc8c2a1724cc87bca4a8595612b42c243cc8afa629252942826c850448c070525f56126e849391922c24c9760dd139694cb899b125b89eabe282628e11632b6a89ce13362555 94 0x100000000000002000000300100400800001 104 0x1004010040100020004001a00d00401,T 5 0x613245c849ca31b64bcd9 94 0x400000020101100600080001 114 0x404004010006901c21] (by decide +kernel)
private def s55 := R 7 [T 11 0x554c15e41552945898224a5e8dd4241963dcbd1ea21e6e8c126410f3ac71ad626e47c87aa621e9d83d51f2aa4c49ea961555cc8fa66648c28ce9850b5af2444ad1ea9b8674a51eab08a59694f43d48eaaa6c883925073a9654d1f04cd7930455c879333645cceb1ee9b83dd3721e4ec3cd335541e41f44dca51ea6c9095857b 109 0x80000000200200c0001 84 0x40811084001a4050850204001] (by decide +kernel)
private def s56 := R 7 [T 14 0x14a274674929613345c4724b8855d852ca5c5b11c45745745d092ce8b295d0752cac290a0b71be528cd585090dcb0a574b882dca51bab081091e430ae219e2dca793f1beb0951294724d694b2ce24653cb39632ba52cbf25e628b09ba30a4eb5216136c50c9dace52c5f92f66499 112 0x1004004418001 84 0x100010001004001a0050000010101] (by decide +kernel)
private def s57 := R 7 [T 14 0x2d478992314eb0c53646e82fea196d27ac49790e14449883d432cf31f66c8648cb3ac594dd14329e708c6e18474af9114c44454f27a18a3d4708dd50c2be98870a861c2a793d18c3125e488a8653c9e931135ad0798f51f66c8e11ae5d8608be8b91072244cb322c222c44491b7e5f4d9131332544c908e977544df97d6256b0989612a28e86ca2238555 99 0x40008008030000001 109 0x84010842000d2028461] (by decide +kernel)
private def s58 := R 7 [T 15 0x2ca2f2b6a962da2f2b096950c5e5510b9aca1ce3dc788d319e36487ada5a5471431975842e4849892d2b9a822c22ee51d430c11a643c9c8e14dd4d026c56aca1c23d56150c2f2b2a962d2a38a185dac2a08304638cd5843d543535a31b906c8cd58498b4219d50c1ea7646314a2ed730f5172335616241cea68b0aca50579111282c88b216550c594b4a8e0cb50c14af799717639d61504304699112c228ea1937534b3 84 0x40040180002000001 74 0x1004000040100401004210842100069014210000100001] (by decide +kernel)
private def s59 := R 7 [T 15 0x91aba5a42964dca1a5e1527547255d30aa995f584a88b193726224aaa86cad254408ede8d99875ec4f86d996a986b8b723627ed2839c95392c697d3d2614aa9692a2978a59473a608ed3855cdb17e52d7b57d8908d9a639c5f4a38a18f3236236678d90a932d8328c46c35ca30d71e44aace1b25f89b859d4326e4fca8b065f42b465aa651cdb0a7ad21ceb09514bd1d 98 0x10010060200001 96 0x100005104001b4450050041,T 7 0x1ba3259905a8dd3245cb121eebc909 64 0x4000804004018000000002000001 74 0x40100069014210802100401] (by decide +kernel)
private def s60 := R 7 [T 11 0x2ce55caf85b838d8f16e51ce117941488828c59b4664c619b6ad8d097d0bf36c5e4b488fb12a8846cdb2faa085f5672b61b2b0a9a1c2414c597d1e2a386ca7ab188f96129a5543ce5954129ab195f0f151d23 117 0x80000000600200805 99 0x4400c003405a008001,T 7 0x28c65a4636c18ec69752f22c232472b128d8c691d2ee58d43 98 0x200140010010061000001 80 0x1000000000000000001a00400000400001] (by decide +kernel)
private def s61 := R 7 [T 15 0x46c888478a14bcbb04da7a1369796e2e452c918a592f46c28639d2f27a52d330a32665d9ae05a454b326ccbf8ba1042e43f90e978236bf8ba2fe97a7a52c8298e08f1422e4eb1c62ec52c51a36678a582c97128c6b446a5e414c5 90 0x1001006020400001 95 0x2008003480a0080083,T 7 0xb71be384ba84ab0618e6d92f 77 0x100000000000010100200200c800000000001 86 0x40200008000241100068011008000001] (by decide +kernel)
private def s62 := R 7 [T 16 0x6c8390a192f07c1cb7e0dd754db8c721c35c97a122124bc6c91d23e282304a89690d4014878356742f2a09512d262866a4a312544b4aaa2984283533a2a25a4c524a5546e8823125e46c9691942cc538698bb1b243c978c93141e25954325e51c9d8a61c236418aec8a625e18e1c8536fc35c888e7276438b496523e4ec97a123b8265891b25e4b48cacb8132629d62866f8dd41c5e44ed412123ecbf 109 0x2000000004000000200200c0001 54 0x40100401084310006901521800010040100401] (by decide +kernel)
private def s63 := R 7 [T 15 0x1250569622da29ab098523482b120ad47482b521572e65b4a89631ee2fd1d20abc850cc715e12a69858c9ea0e24a4448390a13650cad1632aa54cb095721e4f4a33ac7182bc5491a146558a19a67b8534a318929a56850d89162659e25e8838a324a24a32cf71f6102474a08b137cc51891d35e4091624511512f240833d891a51d1692c63dc348bf102a08928bf2c4f5 92 0x400000400401800020001 60 0x100001084001a5050851011000010001] (by decide +kernel)
private def s64 := R 7 [T 10 0x32e754fe97a66468ac216962cb68d19975849e9ae14b28eb693d1635850714d28e14624cb186fd612ccd11471b28485b90708f18a3a4bf1666187dcd791e2c2598619472fc67ca39aea08638cab6e18efb9571df3c429adb957584cc9a75e55b 109 0x60020080101 114 0x10042008083002680b421,T 4 0x6042aca50b92f24e56b 83 0x1000040080080300400010001 109 0x80000842000d2038421] (by decide +kernel)
private def s65 := R 7 [T 12 0x4785d9ae1763cc5e8d912e33c638d70fc35c19a494c099216e33cab66419a324b911e19e55afa332186688bd58420c4b85b8e12225598e16e35cf11dc3dc5b8c71ae1df23c2dc6fca38927b43388541ccb8d701c156838d70fde3 109 0x10060020080101 114 0x21004200800b002680b421,T 6 0x6649faaa534a8953 77 0x4000000000100600200c800000000001 86 0x40000008000241100068011008000001] (by decide +kernel)
private def s66 := R 7 [T 19 0x38c7587191f3cc4f53306298638c9286e9951724c4b198b1d624a6d8b5bbe3f89e9312c22c2fa9df2542d46e9552c21ba38e0b0dd1c710862bbe558b0982a18698db0fb1b6ab86da4a3043cc4a8c10fe64cbd83389706712e12f0589b9b73266adf52547d47f3667596f07f12a6ccf72aea1836471a8693836d370e350c9ea1e13d5d4aa87bac29f83754347c36c6c8e34cd53 94 0x40000000000100110600000001 100 0x104001924801a005001001,T 6 0x589be16329aa1a822f24c925 109 0x2000000004000000200200c2001 54 0x40100401084310006901421800010040100401] (by decide +kernel)
private def s67 := R 7 [T 13 0x6e96632c718629950b131a29858916184bf0cb39c38cc718d18e778598ef19638c814308be9810c23321486e96d115e90fadf8a6b0e10a24e638b11bad887c985654df18536216d65cc28e34cc61587185654b5 117 0xc010000600200801 104 0x101008200041a10c00001,T 8 0x1710f889bb9a5f8ad137614b0b1231e4dd69 88 0x20000000004004018000000041 89 0x4010842000d222842100401] (by decide +kernel)
private def s68 := R 7 [T 14 0x18a6581bd5d186648ce98915a6687b8af1821673ec658bc95753c5f98e06691e65ccb0a72fca916317a15ab38bf2ccdd16b1ea3acd30b393e31c3165f9732ce53cf904c9522f4dd1d66c85c4f70bd1666e8fb35c51ca99b61b631430e4c8a729e6c835cc397929c7d94f334ef 127 0x200080c803 111 0x20086080034108401,T 9 0xbb07508a4fca696627c1d4ab14a2ee374b7 60 0x100000000040050180040000000100001 76 0x1004001a405000000040001] (by decide +kernel)
private def s69 := R 7 [T 11 0x5dc50c9e93751c3847786f9790ab1c631cc950d4f05fce2aa250462c6f9795a54f0c6af22f22e4718c597f31cbead2a18b485eafa9e8a893d3161c2a1a6eaf82ecc08d150c50c4750723ea58a5aa218f2ee889a10f91c2ca83a4c91f2bea9e14f50ccd94b51d6d 117 0x8000000000000600201801 126 0x84b4180010006803,T 7 0xe31e65dc3645c98955c5dca9b0e2a6cc981 117 0x800003200200c01 109 0x40810200000800000d0020001] (by decide +kernel)
private def s70 := R 7 [T 12 0x679ae11a1664b8d336c31c52cd7097156414db1a679836dbb0b573432c32c770a62b5730d353c36d073bc1a47c841c999b62124bc5c96d52c5191a26628c8793a1f22e4c090925458cb797b0cf18d52c7f14b27e2bcd91462be9994a11a29459cf92d4e3 96 0x100000020440040180000001 94 0x400400000680100130011,T 4 0x9c9550e1286c0951 109 0x2000000000010020200200c0001 54 0x40100401004210006901421000010040100401] (by decide +kernel)
private def s71 := R 7 [T 11 0x6d8304649b63846cb6e147296b58ba8db296af8db8b318e36d6f09515667497b06cc8a384757d2f25d55f17560c24e3b8c713736d770708df1a57dc771ae1c2694a75bda316d16f534a58b6979594306b7831c679f65ac92aeeaa87d93721ea3af63060b716aaa96d57ca585a8e116e36d650fb5353f 77 0x100000000000000100200200c800000000001 86 0x40200008000a41100068011008000001,T 4 0x2ae979270e319b53d3f 127 0x2000008800803 125 0x101010901010d003] (by decide +kernel)
private def s72 := R 7 [T 9 0x18e3dc2247d0d92b46e86e86b8eb3928388499565d910608db212718b7a0e2fe65484b2ece8b18910d21f2e88568cb93f2f509183475cd14b08f3866b57b06f99d6fc3145699d65d670950ec9976f4f69ad3157d05e86f8cf1de4c98a1b23e4ad5d5a9 127 0x200000800408800803 126 0x44114004440006801,T 5 0x61b02615390d69b652d79 76 0x400004005018004000000001 112 0x100005104001a405001] (by decide +kernel)
private def s73 := R 7 [T 13 0x13a2f45084e8a50a51472f56904297a2759922453ca08a78fa17a17e52a4a0e71f4379254cc539521a906d6642dcaf93f29e534a19472a4a50ae94727e489a9332628575893322a49d26428c28ca11232668287a8bd2fcb9 99 0x8008030102001 87 0x20280034a0a008208209,T 4 0x15a528f90650fa5548d 96 0x500040040180800041 84 0x1a0040000204001] (by decide +kernel)
private def s74 := R 7 [T 12 0xb498117503aee8c08828e52d2605f93ba1c862ccaaea6042acce8d75a5c107c9415d45ad812c2d28189d119d2aa2b47a9226c5891810810d93241cbf22ea3020e839774654c0b821955d45ad812c2d28e88639226c5891fc1e432c890f5204414408bd28427438cb192334ada88132455 102 0x14801001006000001 56 0x800000001a00408002040810004001] (by decide +kernel)
private def s75 := R 7 [T 12 0x1072ec638549962dc41d891376c427a5b8c712f27a228a909797631c952641962dc638ba152254995d42da674be93d1341e831c6587a18e32c4d0341645485d92a2e8228a912a4cac21731d65b4fb0a91025aa220db2ec5e4cb16e31c1f65d8c7254ad 82 0x40000000100100602004000001 94 0x1401000690140140115] (by decide +kernel)
private def s76 := R 7 [T 11 0x41a44a7d6012341d4304a58cb27a46bba6781d5dd1393ba7d48d14ac18c096931a5e8c08604c133ac18a88450ea234cf0bf1c62dc679c91b33923489994f1fc5d4c12f5c50619b22c459cba94b30472d0087d8457745ac775872343ba2e88d714cf05b8f723efa86f8fb26660899b3a266c3b063623ec1fc4a8c13de8056b11b24ec39332f589 124 0x210004004019 126 0x400010000402012410016801,T 6 0x990f53254d0568dd16a64aca16a36d1d 84 0x100040008040040180000000001 74 0x4000040100069014210000100001] (by decide +kernel)
private def s77 := R 7 [T 12 0x2e69f835d7753447d530bc8d7186695772bea18dc85e8c3364c48b955c23e5cd4d1734fc1bf1dc4b8a75dc6ba861c6a986c8709726255767c5cc1763ad635341ae38d734fc35c638299a55dd4317355ca9a5e2be0e65ecd38e14fc58cc09a95345ec18e37d895bcafa8618ea98d48b955dbb 109 0x800003200200c0001 126 0x4081000004000006801,T 6 0x2c25d91a33c272ea9ad3826d8b7 64 0x40804004018080004000000001 82 0x40000401000691140140005001] (by decide +kernel)
private def s78 := R 8 [T 15 0xa698332658cbf94726e16353ca397f26ee088f93713b26e4d8b59632fe5b88f9a6c489b89d9472a44ecb70f734d970b599b4cc4147ba7648c53d4b236af8a686ea3648c58cb5a3e43c9baa216b3ac738e349c2fe6b8bf99732c4cce31b32be5454f3844f4182bf9836b43045a90f24621247c91b263ecbfb861823c4be8ab95f64cb18788d927abf98323c384828f727a332c1815c34b121c2b291d18c1eeb291d16247b2e2be3267b887b064f58111d554414c194b5ad43 69 0x200200c00000002000001 79 0x40100401004010042108003480a10840100401,T 5 0x1a62fc34d1116b30e70941 110 0x800410010060001 84 0x1084001a4051842019401] (by decide +kernel)
private def s79 := R 8 [T 15 0x2ec9b8d715f2ae4dc7199e2dc8daba3340d49289530ab0854dfd1472ae36cfe92a1b6928a3b0a9c9510638b72362ce31c5b91b754c2ac2544aa804a115b55849c9553822aad6842466ac25d4aab0a3062aaa59755755316710e0b3b4e74c731335ec9c9b6262a58cd57c574aaa8ec48ae9830ae9a63357715d6241432a444b1216152c9b94f286bc8b393f4e55f02fa544b39b634d892644c4b91511752eca91434e5530bd1ce35d2f1511852fa5d53951d05 96 0x40040180800001 114 0x410014010006d01401,T 9 0x212b289caae1394dcb09435341ee30c8d8e75a49ca8e0cb1862fc9954459555 89 0x200200c000100021 74 0x1004010040100401004210842100069014210000000001] (by decide +kernel)
private def s80 := R 7 [T 12 0x5791d31619e779431c249c3a55f0ef1c257c9387795f1c249c2d0ef1c257c938b2d18a795527a4e4a6853d692aa4e4a6b9e19523ab4955272535e53464281f54f0b591123a6c8af9272da648b937c554b5266c68ca9270b59063e8df1a219e50c7784496e26e2cce114349cb51554ccc7 113 0x40000006002008811 126 0x400080010006803,T 6 0xc318a8d856a8628292961 84 0x10000000400401a0040000001 76 0x1000001014001a405000100010001] (by decide +kernel)
private def s81 := R 7 [T 12 0x15727251ca18a5b0a152cf95104e8bb3ac878821762dc22c3ead60faae848a4a17128c274eb1228481dc7f12209d424a785dad67590f6dc2442e4a321ef19062ba22c3e9250eb1468484e892850a12698a90890a65db6e24a424878bb78c6d13d05847f21e698eb06d2ec20ccd22434c4e4bb2122986b88714e208539092fd8b 94 0x2000000100100600040081 98 0x10000042100069014218803] (by decide +kernel)
private def s82 := R 7 [T 17 0xf552c54ca3b0a326b983ed5711b20ea587b9075043d54d0630f51fc3edeb51d6705ea762cea5899a8e266a9a622ba0996141862fcae8852f4828992b55714b2a6978a98d72ae888a993353483a6e0c7266a99410c919a2f54d2ba92835d2f20e47c55ca9a6e50458ca993753433454cbd4cd610658cd236a994b2ba5853d 84 0x10000000040040180002000001 98 0x200081020442100069014214081,T 4 0x414d308b0ea59cdb 127 0xa000800803 94 0x680100104155] (by decide +kernel)
private def s83 := R 7 [T 13 0x11b594072764e154453429aae8c309f8c555cfb0315ed1246146298b262e897d494bd0a8847cbf166a9a4a70861836c9faae7d94ab88b293109296754ca694b5c42ec9d8c529ea8a220327e43c8711852ca888918dd18a568a194f06f11629d675340e43c9111852345ec7549541 84 0x40040180040000001 76 0x100010101011001014001a405000100010001,T 11 0x11d31431c5d8bf21e5e8e217450d4d14d17232c638bf1764f47d8f514d474ad 108 0x1040000040040180003 114 0x4404004610006d41421] (by decide +kernel)
private def s84 := R 7 [T 12 0x1075ccc183d50729e35cd30bb27a33459c930bcace41ca787094d68ce99a61c25357314f60ccb0519c23c46e87094e1821c243c608dd2cc29c9b5cc3745b4a689e96159cb9997384cb0659c23c46e9ae0b0996534e153d230e119e1a636d0705d8f71ea2d469ae60995cd9732c18ab582ad7b2d6d199710916ab99ae10635c384cb53cf3 99 0x1008008030000001 74 0x84818006901c210000100401,T 5 0x31a2c6cf8a316d5ec4dc2f472aa65f569 75 0x4418008060000400000001 117 0xd44611] (by decide +kernel)
private def s85 := R 7 [T 10 0x5e9ce26e584e120a33a296b689b91b18eaa9610a598e5848d9376a4991992c2099b16664c72365849962446c59c9e9552ac534385411114cd611c61a29b9b209219a24aca8e1204be88d97d1254dc718f20e1664384812fa448658c536569 114 0x400000003001004009 124 0x20004001a00d,T 6 0x66b126556d0d919aba941 122 0x8410010065 86 0x400641100068010008000001] (by decide +kernel)
private def s86 := R 7 [T 13 0x414a78bf8bfa8e1be33d4f5a44143456d27a2eaa0abe0ad0b519a68b760f77acfd868af662cc1b5220a83870a9e38d650e11d236436c888b239e2ec52902254474888e134470c5284c976212c089e9a25eac218359555 117 0x8000000000100600200805 114 0x10042088801800e80b401,T 11 0xc183ad4f26e585052ea15f624b28e116521c2e8bf20aa587389bb129e8649d12f24dcf7 94 0x10000000000100100600000001 59 0x401004010042108003480a1084010040108401] (by decide +kernel)
private def s87 := R 7 [T 12 0x2a22da5447f05550c93992414534b29c22d218a50cab9512f6d3925091212c68f11051c213450c998c4939212e18678e18148f0cf2ec1c6f78bb3865289992339dc1204544a18828cf49c62877cbf29e38c9e9c21721ae3895128649c534b29c23146d16531a27ac38c49395d42e4829395446543147397b53d69205ad 99 0x100000018008020040001 74 0x401004000800100068034210840100001,T 9 0x1722d4709f214a384d9704425cd109644385a9 127 0x8000608800803 126 0x44004004040006801] (by decide +kernel)
private def s88 := R 7 [T 13 0x38c77b1605c8ef4cc3454d62c266534cb0b6a66778e365d5518b23a1beca86f829887142424b30e732c654bf1093bd470df2d662ccaa720af9ce598cb1c62fd3b0afb6e36e2bee398e2be7385e8f321239e5b8971cecb9a74cd5b 117 0x8010000600200801 126 0x424020820006803,T 5 0x28c5f8da98515aa593d 94 0x100104602000201 84 0x1004001a4054073845101] (by decide +kernel)
private def s89 := R 7 [T 10 0x5b455122474849321b66b4a908e891264549ba1712c2f29cd0b0bca7344d1890995d45d561272b68b0844ada2725844d674a5023cc318ea1850c9398626649c8f97631cf304ccbb18e5290937c95 108 0x100440040180001 86 0x100000068010010001501,T 5 0x838b759c55c97a6e0795e561 102 0x400000001001016020001 94 0x401000690140140005] (by decide +kernel)
private def s90 := R 7 [T 10 0xb395ace9cd0f72c65dc3dd815844fcb3aaa28617231454a4a59c385556b42b447cb3b3a0a52b47aac249430555174734d491f0c509218454a4a17b4bcc194b1eeb08c0aaa0c12e47aace4a8a1856ac259d05 76 0x1000000040004004018004000000001 124 0x1100011114001a405,T 6 0xef56c33d6126e2b659c9ba8e09d3854d 99 0x2000000018008220040001 114 0x80010006803401] (by decide +kernel)
private def s91 := R 7 [T 13 0x2ee2d6674de97d04916e5f5771db0de69c69db734663c32c6c8f319e6a5995b46658b61c6a45f58b17d2cebb8679a95b57b0cf16e36cc596d0cf172bbaea18f61c9988f98726668c61db9187266d49720b52e46a487932cc82f4729321ca2d4b96246945e8c55e581 117 0x800002600200801 126 0x8af0400006803] (by decide +kernel)
private def s92 := R 8 [T 17 0x719791515cc6444e46b8c12ae52ca8af21ba3c5734dc5451f1572961c65cd514c455c838ad1c614a65cc0ae6a185954311d52ca8850d09535611655544e415ab29570beacab0a862caa59470738c12661f4da8c55e4645250ad50c36abcac2a68b2aaad18b98e323e0ad47470856aca5f4690bf1f639c6c9392121723649c90977c426212ac374568e3304304668f735c2a2a18889391ba3345f8e12cab08a69655e4384838dd3864745a4a532e605734bc77098b7216550ca89472aab49390a6ac24c5091a111d6546e5655e459 94 0x100100600008001 74 0x1004010040100401004210842100069014210000008001,T 6 0xa085d93e28220c698fb36c424425e9312504b7 64 0x80040004004018080004000000001 82 0x40008421000691140140005001] (by decide +kernel)
private def s93 := R 7 [T 14 0x29a50429a415891890e4625dd16529ad286b91119e1d6494cd165282648c118c1923d54d0c9594c08aa172334504c91393048d50c43c52c8d07f0c62354357c0ad3256520a19a3254d14323e4ec87a8269817ebca9a21255434c608bf5344254b5845f541314099624c8b6a1822fc5d8fb1c6645a52aa59551 74 0x200000010010060000800000001 84 0x401004010040100421084001a4050840000401] (by decide +kernel)
private def s94 := R 7 [T 15 0x5e4aa8aaa0e1762fc9d8b73126b899a3e1b2b3815a51c6cb261b27989e91d2122fc6cb46ad9230a3b2668d6b16727ab18aaa960cb93615a47ab61ee8f8648d135c4446f9632965f93ac58a399f1b22b6494b393d10723e6199f16719e5b49e9b2478b3864a8e67c11ead91f30c9d5f416e385a52f61ae615892be2cea688f8b1a0e35d4b2aa4f561 109 0x8000000060020080101 99 0x40018007405a308001] (by decide +kernel)
private def s95 := R 7 [T 13 0x598a31a628eb18b182bcc52cc1633125eccb2a45b94614f32c929390c5534d34ec29a758a8862a7647ccb0ad18a32cd354c28c5d8658d714f694b70b78b727a658d734c6282fd4d5ec584a793d29a4e55148c48c544a308f8b5a0e53cad1ae29e5bc5d9612c654ca8891a12659a6a58315372464ecfb 94 0x2000000100100600200001 99 0x2108003480a10e401,T 9 0x28252c7195a4141a65c8ad334788dd0c3192334d9 64 0x400040000004004018000200000000001 74 0x4010042100069014214000100401] (by decide +kernel)
private def s96 := R 7 [T 12 0x2ad932c617964cb1bf631e644c4b767585e5bb0c321a38c978f37acdb0af95626c65b562ea5dc57d7962c1c2518891ae69d7b05c8b1bf66ecd59d62ae3dd8b1eb1d662cdb0cb1e635c878f75edef03ac6db7662d7d18b5d46a45c8e15ec2c65c91d5e5d9 71 0x200040880080300000000000001 82 0x2004000000420800680180000000001,T 7 0x16e4d8bf56cb383255147c2dcd7 109 0x8000000060020080901 99 0x40018007405a108001] (by decide +kernel)
private def s97 := R 7 [T 13 0xcd17635c5b9632a62ce53c544c4a969186254b1b638d3f0d72be2dc6d8b18b898952d2305dd8952d370cd0cd2c65bc9ba9636c2546d9c69f98212315349ceb11f27e6d8b1877aa62da5443358948c335270cd1b69f99617f2ce53d231f61f6a996e09b48ca58fb1b60d948c34e52ca999630c7d8db8244907d8db39c7ab6a1ce36c9d30557 127 0x2000808803 111 0x20086080074108401] (by decide +kernel)
private def s98 := R 7 [T 15 0x224664d49892e438651957122849790c10a359c588a18f33dc4447a8c496a3753d0f310a3150532413321e4c8896641ba4c8b9624374e48a0b320851bacc8b9624c90f727a8487baf22c855c8786791d18a2ec9d933182414b5324324709725e48486203dc8d1ea5c8b538427a5a84c9ea2b4829920c96b4b29ba3146d 89 0x200040200200c000000001 34 0x401000690142108021004010040000001] (by decide +kernel)
private def s99 := R 7 [T 12 0x9927c5e8a913d1ce38c9990f10a6d86d8cd16b59c9e8939435d5f51431431fc46c4c93329e1eb660ad2ea3f8990990cb14c5d47f30c3cca709f0f317632cdb18e6fb3a19629e59d1b1e61b66fb0e1be1435ac5f9331be6d85f8cd67c19a2a26dad6d6839cc31be4cca7b061be53d670668bd3da1687193a19a868f15d4c1 100 0x40000000210004004018000001 124 0x100004104005a045,T 7 0x1be0cd1bace9751e42ec728d31be44909 112 0x1100000004004418001 88 0x4001104001a005000101001] (by decide +kernel)
private def s100 := R 7 [T 17 0x31c5d8f11ce364a9b2a38459d0523ac493918932220a445395d414b59d8918921298854ca5a6e59d3959406933a35d572a6c49a91b207f0d2a995f4946a46d4cbb1251c32c83a9657d671571b21aedc9090dd4e54f5042be2eaa7a8247424a6491d595790669097143348d1a11c5624e10cd11a715110d924a3c4468dd1022c4888e159561 84 0x4000000008040040180000000001 74 0x400004010040100069014210000100001,T 4 0x1233243ecc51c933a2acd3 64 0x400000000804004018000000000000001 74 0x4010040100069014210802108401] (by decide +kernel)
private def s101 := R 8 [T 17 0x134bf11226c6253d0b726641c57d3d05ba7a2e67bb92298878b91864cc9e89eb661eee48d21472fc5c8f71622be9eb0e0bb16e3c49995f4f47f13d4144cc9290911122c5d84744d06f1a4a30b110959449d1d2149508f10924a1848502113d21e5a4b193729a2864dca686e29a10b0216e1dd6b11e458af09da12504a32b42ecaa8cb1432a23187109e9632aa2e5b330e2548d1365a88d93d2c655c7a9050a3254cf 100 0x4004018000001 94 0x84210006901423da835,T 7 0x2464ec9992a1522d4f50b53cc236a19231433ccf7 100 0x4004018000081 94 0x84210006901423d8035] (by decide +kernel)
private def s102 := R 7 [T 19 0x8d744249820d719a5d4af97319e59ca78d316e608d22be48c5b85d21e2be2ecb18b72625695519a304ba9b215a2ba2dcc115f494a90d599550c4c55f34a9c834cad272494b959426e548d31671676b434c6593e302b286c8a939d7b0cd0b916e32dad1ad27c29cd494f32a605651674bd430e757d4d0a195f296b2892a9a5542cea684c4a716a495650648b974555754555ad155614364648b957589 94 0x400000020100100600080001 114 0x404004010016901c21,T 5 0x1890d73842a470af62d29395f 66 0x800000020000081001006400000000000001 88 0x40000000b24c001a004000000001] (by decide +kernel)
private def s103 := R 7 [T 12 0x1ce2dcb306c9a237c9297e18a658e30738d496e31cb30b71c25b4cb189125384206ce98557c6646c8d48d975c3655f2fab697e30a34436cbf3bc384af96d38d331693121892fc778e318916416b461853e45b4c92d2638c49baa88738c721e1623746397e2d2658639093bd47 117 0x84010000600200801 126 0x4110120006803,T 10 0x52875965002294c095a618d718e181264c5 114 0x4000000811001006201 94 0x400400000680100010001] (by decide +kernel)
private def s104 := R 7 [T 12 0x425810b91b229a84b124e4a083d4b922243c6c8dd0ad32462af20b3925624c09915344c57502e4c922213638c9e9c247589322aa8172274c9132a6898a22474a0af214a1764dc5c8d33346eaca312272ba85cb0211d6249caaa1b21ea648dd18abc9651b5ad 109 0x40200200c0001 64 0x10040100401004001a405084000840100401] (by decide +kernel)
private def s105 := R 7 [T 13 0x2d254427650d6d2aa575d50c8ada615ed1e11c616c478a96f4545a505c85c931804410ba1b55b4ae9a5724574b09624f60d14327a30ea985c93d1e6a393b16d24e5a4b09554bddd2010d19e930eb69a52bae485d15d2c25893d7d44f4a395f2764bdc5 70 0x40000000000100110600040000000001 82 0x1001001041000441000680140000041001,T 5 0x161272b28c0b122d62651d 94 0x4000002010000300100400800001 104 0x100020004001a00d00401] (by decide +kernel)
private def s106 := R 7 [T 13 0xda5c86910729a8485c8e986617926454d0967c53c849022d4a885191b17132c5b9070dd97084942212448b29532e42d49391113e54c991091532e44448909db1254c99764424424a11122e45449892722227ca9932cb854cb90b72a648c690cb20e84b5a318a99632a2584af94f1622842a6c49112e24c8928b09272465453d1372b46284216228451ca997227654c990dc2a6444b914f2a64c8a118d81 94 0x2000000100100600000801 99 0x40082108003480a31ef1b,T 6 0x47c584b6ae64dc14e3c88f38665d43 64 0xc004018000200000000001 74 0x40100401004210842100069014210000100401] (by decide +kernel)
private def s107 := R 7 [T 15 0x27638c644c09611810b78144506993762cc093b0e31ba4456d6c455c6110288a0cf1b22dd431c6d886129c5f4585652223ead60cd2628d86ea7638c2c4828e150cdf071a222d2828385b515f4f4b6afa2faa6a9e276312828b129a7d8c485b55f0b92f44ece15f525 114 0x20000041001006001 76 0x41000021184001a405000000000001] (by decide +kernel)
private def s108 := R 7 [T 11 0x5d4364548b91b6415650458a716a495650d4a864f44f567574494b3a9a24a57454c890b9a6661cae9b22e555624574574979271845748b0c129c4f4b50aeb1244854cd315e334b9604342654829895d4aa8ca89898732a5a8a1ad62aa92aca53539 94 0x20100100600080001 114 0x4404004010006901c21] (by decide +kernel)
private def s109 := R 7 [T 15 0x155272424448709722da59c5b49eabe05c9372665d5893848eaaa1ce3342bcaf9753846e8f159416a7087099a3c462ac22c8286678d3196708658d71a66e89e8798cf26e2ec878dd27ac49112f2504c918a368272b697927aaf8b6aa61c2475551251c23c4668dd5944244c88958445 89 0x8000000000040200200c000000001 64 0x100401004001a405084200840100401] (by decide +kernel)
private def s110 := R 7 [T 11 0x4e4928b70f56dc188c718917314649579272306b4baa0bb554928b4b6e4221c45a5b17542248b18ed689c96907f6dc4583118ee08a59522c25e465c3c89794b2ec52d5575450c61d550d353c92b5a18919777c9509b92a1fdb303fad2ce92f70465c3c88f2a57b 64 0x40004004018080004000000001 82 0x42008421000691140140005001,T 5 0x584a693d0db1c2aa947 117 0x80000001600200805 99 0x44008003405a008001] (by decide +kernel)
private def s111 := R 7 [T 12 0x16d0536cc6cce48d20d314c1e8696746092f0690cd16ace92f182538ae86d92f1bc3051f11f21425eb49812c45ac7598e5986743d0d93045352f32c1823e8b90bd06a1f5b50a56743046faaa6b8cc9810c917a30cc0a9a2f2b28b58df54430c535a950495 32 0x200000200400401900000000000000000000001 50 0x241100068011008000001008040001] (by decide +kernel)
private def s112 := R 7 [T 13 0x7532a2be528ca9272c438d0514b47406d8f732c6b9e615332d575ccc58ab854c5b94a609c60ad36c738e31b2374fb0d91ce3d4414e341d31062ada5e4c58698698e132c53ae61363d4c59ae1a636d0709799230455ca08cf21e274534811c23165cca5334e30668c536c788e33ed25 84 0x10000008040040180000000001 74 0x240041300069014210000100001,T 5 0x4b9d611b1fcd3093186638a9 92 0x400401808000805 96 0x1004001a4054073845] (by decide +kernel)
private def s113 := R 6 [T 11 0xca8a79432ce888488e1584a687447d11b3a2794911ea4c49502dc5d5843d47349553425511294444234e1314392c89421a510e58c7a94d23429a36c9f9612ec638b7294ad 108 0x10040040180041 76 0x1000001014001a405000000010001,T 5 0x2ce262654b10b727a528a1 111 0x22008008030009 98 0x100100068010001015] (by decide +kernel)
private def s114 := R 7 [T 13 0x88886aa64bc6d55f0c70cd1c2758afa1eba830d390bf18e609250979472be5e8a55d42769c9250f719233470aead0859d4717554c9d8bba5ee2877871abe2cebda22aa8cb8cbb822ead49550c11c22c619a324aaabe5acb90668d757cb196b27457d7d63c3bc2d66692f50da31751ee3353f1f92722fc7b8af9912aa6692f5ed4d 124 0x100000080004004019 126 0x4151044510006801,T 9 0x1721e2274568dd2622cabc941324364c5 64 0x4000804004018000200000000001 74 0x4000040100069014210002100401] (by decide +kernel)
private def s115 := R 7 [T 11 0xb68b6a3e16e39438c798a88e148c9993b5a41762dd515ac3bc1aec29915456319333634664d1b2c619a3245d8b75ac9dadaa785e46148d0c71ce3f8b754466c36cbf2962acef0cc9a7316b495129a708bc8d12d61c6a793b28e19531d395b55b 117 0x400000000000600200881 126 0x842018083000680b,T 9 0x107494aeb125c8a92120d71b6849393042a4dd 74 0x100002010010060000000004001 94 0x40001401001691142100041] (by decide +kernel)
private def s116 := R 7 [T 12 0xb16b468ce78b1624b49792e29daba0d31c2b196717d35a2663ed892e2ae875963595470db0ca276276cb8b4b9a4d8dd9972243dc6d9c61a658cbf5541a6b89690eb2fc1462fd712d2c1860c37c69b76b896936c5c4aa96959d53 124 0x84404019 126 0x234952006801,T 7 0x25e66c9b10510566cdd9564ec414cb0d918e4ccdb 96 0x100000020440040180008001 94 0x400400000680100110011] (by decide +kernel)
private def s117 := R 7 [T 13 0x2be24a5e8a88af9622f5651511de57d050b3b52674aaa9a1a68886d86f9a67084f5a12be2fc1421f5af2625554f14b27a7788294d3ec62477892abeb3a362aa0b71a6c499714157d67060abea7a760fb59c18e2dd7d3029e95548c1b65acca94e2aa618df17b53d2f 114 0x80041001006001 76 0x1000001284001a405000000000001,T 8 0x1692f2a782fc67a0e3dc60a6e5841e5254628c65ad43 94 0x800000000100101600000001 89 0x4010842000d202842100401] (by decide +kernel)
private def s118 := R 6 [T 9 0x1862fd612e24c427247ca19a611623c6083a88b28cc337416e2b5370a753c4c429e5baaa5f84d8a750ceb098a3e2be34d4f15750cf30d30e21164c8388990d323d1111129a568699e6296414c10c4931254d98c150cfb 94 0x8000100100600004001 99 0x10002108003480a11e401] (by decide +kernel)
private def s119 := R 7 [T 12 0xbd23e43c8891b1ba1092ae35c9d24a364628bd3841825fc53cb0c025b97d24a17a3ec8e856acad490f16b16e29a595a92fa494879461a94741e664aca3226254d16b504955d40c60dc544be90f604aa83d48fa4e51d6b16565ca303711d0eb1b2268888d90dd971110f118a624210c923a4444d604474b29895ac4755525583 99 0x4008008030000001 88 0x1080230c4001a405884200001] (by decide +kernel)
private def s120 := R 8 [T 15 0x4e9922c488852d6726e494b084c8c124ad685855328252d8d0fb1ae4cc658bf182ba8b492f13354c3053b554a50aaa762ce5d4ae95530aa38de8ae9613dc65aa65e83bab09b220e2a4b49021632ba5bcaa96921e2fcd92f4254d69752643d440992a68608a69372a42ae9b9b28e84dca91673250510914d17324a2ec60aae29aa9a3e43c0cd1eac3957554294d695530a60c55d790f76acb7ace9d82a6df875ba649839854b2269ccf14b60c8f8a994b3dd370c2a3e30a2fd374cdb3 98 0x4000000010010060000801 105 0x204001020408842000d20284281] (by decide +kernel)
private def s121 := R 7 [T 17 0x172414928f3212172425810999923645c9096249c94114123a5357910f24a3d49e88eb3a23a414d988293d61cce8a62ea3d439c718e152cb38f720a23a38482b926cc41c9c9371764947a93d61c5048eb3a3f8364709962ec5c870992314ab0718e132c5da5e2ca4448e90535d99175189534172c4aaa29abc8708d3595ad 54 0x201001006000000000000000001 64 0x40100401004001a405084200842100401] (by decide +kernel)
private def s122 := R 7 [T 14 0x2a255c8f887a9e51c29aa78614cb16614d2da394c397660ca397e2a25e54f4bc4e45c54d2ae8f82f2a786e8e1504a6a5e2ae938a095d18355ca6a7e7185c5410bf1c6a886d4b7b125c4a8a9a17330a328ae95a38d3f06fa5e43d4736d63 127 0x10000008800803 125 0x811914010d003] (by decide +kernel)
private def s123 := R 7 [T 12 0x6d9e63c46fa6648c4f5631792aa4c53b1612aa4f58b0db1ba13b314af92737c69857cdb29c52c314af8d355441458ac24f4d75cc27a27a6c8dd3cc3144d8b74cc2a44d8c536c2d67994b14d4ccd341c2ec314af9b61ae9186b90734d67 74 0x4000002010010060000000000001 94 0x4030006901c2180001] (by decide +kernel)
private def s124 := R 7 [T 12 0x668bd8bb23e574a92720ca7b46457d27e574bd87a88f99a286d4c0219728657ca8ace20eae8388d95edd11a41be3155f15f4fc33c628f716e136a79252c2bd8c0abad081c8690390d2bd93f6e43042442a8f53649c8928b397b21e7a84edbd3aa654ad2a589 114 0x4000000001001006001 64 0x1104001b445000000040041001,T 7 0xc2ba210e63c59aca1fd634c0a9a2ca374a5850d8f754c2b121663157d 94 0x408000300104400800001 126 0x400000000006803] (by decide +kernel)
private def s125 := R 7 [T 10 0x2c617b594fb2661895b4425654ec5b49b92f23e9c824ab488eac29b838c8d8dd585330d4aca33ab4a6226e59c9289baf634c4dce14e55310532e25ec48b49c21936249896d2eaa9883abe9e85e8b08c5161272588bc992be8b6a0a0a7132b590938416b624b697b5851d1792ce16b625370bd162385615954b 84 0x4000000000040040180002000001 114 0x401046610006901421,T 5 0x12a122295670a52fc60505 80 0x5000400401800400000001 94 0x680100000155] (by decide +kernel)
private def s126 := R 7 [T 11 0x1bc1bc2385b61c26c478e357c29c6fa6e1462ec65c7b87f1765b85e9531972cee18bca6e08e6658729c57cc399e418cf8678a71be4085e8d618a3046f95a5585d85194e33c26cdf09b2bcc90a715e33cdd 109 0x11060020180001 75 0x35118440000000001,T 5 0x7959c978719ee0e31e48486e8d3324cd 89 0x880000040200200c000000001 74 0x10040100069014210802100401] (by decide +kernel)
private def s127 := R 7 [T 15 0xb51b20c125e118470fa1a62ac2ace49b325e118350851f4830679068f86f8e503b08e20cdb3ecb90950c71b6365c925e304a70c11b21823ec479a65082c4fb1a631219ecf8638b125c6c95d2ac31c2ba4b9826d9ae0b91b21b26091a182528534d70fe4bc608da91b1b25599a2d4cb 50 0x200000000008010010064000000000000000001 68 0x200009044001a00440200000040201,T 5 0x59102d68a9062b5a5355d 52 0x400000000202004004018000000800000000001 74 0x800000004200042120069014210800400001] (by decide +kernel)
private def s128 := R 7 [T 16 0xcf167163316b294d6245d463d7b0b52f6b185a9a71ee58cbaabe2f658d6516b0bd16ab1a960b71ba5d42e56b64c5ace30628c316a458ba8b2909176374630eedb9df1de336bdac640d4f02dd8d1955d453cc599564c6557b56cb3a9abc85e5650b5acaa385e56b0bcaeab1a9e53581 117 0x6600200801 126 0x4040c0000006803,T 11 0x1251522c455cb29632da4dcb494717e6e84ec9194d32c9d05fa7651cc5 112 0x4004118001 94 0x8421000690142108021] (by decide +kernel)
private def s129 := R 7 [T 16 0x1750868bd24643c97afa21eba9656a424643c97afa30ab2b6233a3e21bee8852cbd182315b13820bd6d4394698c716e37c8295a315a91956754d06e91f1ca36d2f2220db4bc9d9beb6841ad496d634a396f5d433c9d98359589097ada0b71ba38c6d996212978df5d433abe9754e581 127 0x10040008800803 126 0x4044c20006801,T 7 0x324e31cebc8a0b220bb17233cd919a30561 74 0x102010010060000000000001 94 0x100401000000040100401000690142100001] (by decide +kernel)
private def s130 := R 7 [T 20 0x29e8d85dc2f5972fe62d6f2f6a18ce96b2ae99835cf31971a617a59c69a867186b8c13bc7aaea17e51c6994321e3d46b8b719631c6c8bd36a192504710cb26e3d44092207d684dc8c9045690a08bfb7a6d5a10a567433aa0b4ab087187d07d7941cad295a11b504849796747aae227241c4ccbcb6a06a2543eb3a2f636c6595a0c72be408c93d589 84 0x500040040180000040001 98 0x68010000001,T 6 0xfe9e51d13322ea5c95a31458db5 94 0x4400000081100100600000001 110 0x40040000068010001] (by decide +kernel)
private def s131 := R 7 [T 13 0x5b9d12c663c5a84c8d91726f86ca12296998b98e33ec0df264408a9314788568ba9473145a9b23944d1cd09b15a225a91c631edd86f95741c15ae686c8b51362b444b52136225bb1c629683b8616e58c4247db4e16a3dc5b9a733cca86f9e64ee0523c60c3ed530db316ab9650cb1b6b187d90952d3f 127 0x200080000408800803 82 0x4400400444000680100000000001,T 5 0x9718712e5b8a39ae2b651cc7 109 0x40000000010060020080101 114 0x1004200800b002680b421] (by decide +kernel)
private def s132 := R 7 [T 11 0x4f46ece98a62464d8b312f296d189eb160a69b648ca30ab93128c7996635d7306d94e2cd6714b0bb1ae998a693936d370d72660a59ee6b8c715e2ccf313313313382cfa899bbe5585894b35cd30d70a62ca554ae93625e9e8a696b2665756136d43 94 0x20100100600040001 101 0x4802000d203847001,T 7 0xbe89da9a29a5f5bf0bea76544a6b0e2fa998a685a92738595 104 0x18020000c00401002001 126 0x404020800106843] (by decide +kernel)
private def s133 := R 7 [T 12 0x23a146a68719821c6838b18f12be304df4dc20ea58a5a76b387a8708e0b1665dcd1b318211e65c956a420e628ad6444159d50c4147091d5b408d744e09920fa708a197a9e8708bd08d4755517d1531832faa1a3a3841763eda959531 108 0x40000040040180003 114 0x4444004610006d41421] (by decide +kernel)
private def s134 := R 7 [T 15 0x5e8cd1e20951ee648a59e2334ad1512c2534ab91b1be334578b72e46284c81b8648e119a2f56b0c65c8264bd3742ae5a45349c89a0dc31b2e12a2f5810bd5acad0b92125a4c520c6543143f85765c65dab06295710c2b86b60d0702b87f65c2be5693d2e6a38698833dc2d6475b71ad6acbd95760cb31b311b3a63dca38fe4bccb 99 0x100004008008030040001 83 0x200002108003480e1084000001,T 6 0x2968389390726650cdf09d161234cb 127 0x2008800803 94 0x1000000680100114015] (by decide +kernel)
private def s135 := R 7 [T 15 0x4a9871821563049f15d2c42cc698d22d63ec3050951c1968487886f1bd0661bddd19e664c2ad61d6c38fb54c4255f0eb4bc584bc89bba2312d485e5bd352348e89e535248864b0205a3c440a6210717e698eb0c932c598fb425650913522ee54d3109c96227cbb95360511 94 0x2000000100100600010001 99 0x800020000210800b480a11e501,T 5 0x5d1375844dcaaa9a528628a90fa294bd 108 0x10000000040040180013 76 0x1084001a405084000000001] (by decide +kernel)
private def s136 := R 7 [T 11 0x282c882dc7a9251ba535390d9272a0aea1674e41e2d4a62212c8aca272b68af8694ba8ea34a6348d0d9295410f31b2385110e69ae50cc58d49b96442659d0d96354d04d14d162468ad1e233e5cce11ba1ba5d4d959561 84 0x4000000000000000000000008040040180000000001 74 0x100401044010040100069014210000100001,T 7 0x1c23dccb1a638d11065b125c557 127 0x10004008900803 126 0x4084820006821] (by decide +kernel)
private def s137 := R 7 [T 18 0x1a90bb5cc65cb9a6260418249543296bc81f639c928c117e35cc6af2644c0a6e2f2a1a9a14b16550ca6af29c84bcb9a6e51c1c63485e5df177884ab1ae186444bca5ea1ad213165cc88caaf22fab9aa2071ad6634be8668c719646cc0acaa195117952c3b21b4b90c123a334a913228684a9ab0858d89133604bc836a4a8cd625831793dc2eec49a52f2a58bc8d964555 94 0x40000000000000000000000100100600008001 114 0x1004010040100421084210006901421,T 6 0xd32654123a0b729a474d32e437cb1 127 0x40000800803 84 0x1084001a405185605d401] (by decide +kernel)
private def s138 := R 7 [T 17 0xd2254b883dce499d1a45ccb596317652c669612be544a6ae2254c50ad13612aa18cb29e6485193330425465c27d6b1716346d19735a2d6c681341bb2e196b5b3e12a5c5c328c17251c659711b42d8e19ad03765cb5946bd84f92329e999e2095182c499513723eb88349892a25c45c49c93220446a9a262544b4971474f5 84 0x2000040040180000200001 94 0x4210006901423dc021,T 8 0x9996629e5f8cb3ac57ca3933424548c1 94 0x8000100100600010041 99 0x10002108003480a11e601] (by decide +kernel)
private def s139 := R 7 [T 12 0x16e254494b685baf659c9f91a3642543e85b44d12a2ca3e91a608b08a18ef1742cad29c12da4087456529a34838cc114d30c8d2b40cd2342a87150cb6841cad0a69864d8998e735c598bf5ec52cbd9993bc52ca69555c49f8758b359ca5 60 0x100000000040050180040000000000001 76 0x1004001a405000000040011,T 6 0x17d1435e55b2ae276b496b 117 0x400000000004600200881 126 0x842008001000680b] (by decide +kernel)
private def s140 := R 7 [T 12 0xa516a1462b45f8c316e6c82ce568c155c2ceb89692a2978539331868884ed6729ea69920bb16664828cbb2fce103246c95a2dd4d2224e438cc134c3ec5692f189304c50c3ace4f4a783ec628e359c9c8a7a9a9d8425610a359ca7a5e18a32428cbd9823851f16149ccb 84 0x2000040040180080000001 94 0x421000690142118021,T 8 0x1ba2e447c32c6392f5acca94e1612e455ca9a7292909 94 0x10000000000100100600048001 74 0x4010442100069014210000000401] (by decide +kernel)
private def s141 := R 7 [T 12 0x6f8eb12a0d719e3ac6f94625575061ae62b44fc9bac21d6a7a0a30253cf71332464dcbf0952ea1be8286b8e71be7b8bf12429e4a84aaea13f584a7a0a0df3025dd4329e7b8598fb2fc53c53c950955d4584a7a0a2867b89191f2664dcbf6fc324758c30f22542cc63a0a3065f8919433ddeb0f50f567c8e94f804b7 98 0x140010010060000001 80 0x1000000008000000001a80400000400001,T 6 0xb5aa2aa8a896d53c2f2a88e12da49d5b 117 0x601200881 126 0x4211842008003000680b] (by decide +kernel)
private def s142 := R 7 [T 13 0x609371e24956717b50d891395f41f6ce97d1432cecaaa21a92e659cc1b1a1416a49cb3a0a5534888529c2c481eacf963316c484cb724e484afab084249c9516a4352c49514942e6d49a14c41f6d497d585650e13923dc829671c91ee414b38fe0b923aa08fb2664946913761c4cd2f5a4212b09311955a424a4ccc92ca266709116256d 84 0x2000040040180002000001 94 0x40000401004010040100421000690142100001,T 8 0x59c2aeaa8418dd1a62fd674ec9991f 109 0x80000000200208c0009 76 0x1084001a405084100000001] (by decide +kernel)
private def s143 := R 7 [T 15 0x7991e2cc4cca72348289993a2944e4bd08d91a2acb91532ae39c5b820c5094a3d446a8211a28473a4a574a7996051a9e5051b2961462dd3335c3ac6d846a366782648d0978ab234a909991a5c8b195514e2ce8d92726e2e22a533294bf0245893324c8518db20a15d534428f2b48ae9332e4c5 93 0x200200c04080001 87 0x20080034a0a008209209,T 6 0xd33747a8c90a111e59c6b9c211a414c5 54 0x100000000201001006000000000000000001 64 0x100401004001a405084200842100401] (by decide +kernel)
private def s144 := R 7 [T 11 0xaf8c0a7a069a9e50d3b19715750d470c2af665c3cc7b8e350d531f11436e4cc9812f2afa721751750e428b7224a34892b42b48a18a78779272f6a59434bc2f69791f1694cc9385b8db2ae3154354c29466909302afac20608b90e428b721823486d8e726551 94 0x100110600000001 100 0x100104001104001a005001001,T 7 0x1912623226c853c9faee19eb294d5e45b589 96 0x40000040050180800001 114 0x400004010006901401] (by decide +kernel)
private def s145 := R 7 [T 18 0x6590f18a39c17638da92f261c33c8db32684584aab1226e6cc709516446248e9651ce4385d52c11a1a5892ee39d3d04dcbcb9a2f24dde51f49e8a798a828919330490ea38ca8a965f8192265e73625a85c9433acb490f3dc3acc491d1ce1ce384448e318923a5947390e1754b0cf10e1753d0bc86bb9a7947d0e74f462a0a1a62964b8af2fc2d6b490f1d67b8760b28e721c2ea960ba9e89ea0a1d643cf70cb2fc59 94 0x100100600000001 59 0x2000401084010042108003480a1084010040108401,T 5 0x35a2823848d091162be905 54 0x100000000001001006000080100000000001 34 0x40100421000690142100001004010040000001] (by decide +kernel)
private def s146 := R 8 [T 14 0x19643c5d91128e53c374569550da8fa2b4aa8ba2aa2b48752c0d2c48e74f44ec9186ba867b82c24ddcd1617947d27a828b19372c44f4ab86b8f752c4dd4711b57cbf0dd1ae384878e71570e717438c5c8fb30e43a9606962473a7a1235a44dcb51d643cf70bc9e539a3e8348e74f5050c31ce5f89b9621d855d612aa5e45ad7f0c31e2a88bfa4e11b5fca797957c4cc798e365c1c67d47f0c31f646cab1822765acd750c77 69 0x40000000000000000200200c00000002000001 74 0x840008021080200842100069014210802008021,T 6 0xc3444334468a528c18c4cc8d1a6608df 41 0x100000100200200c800040000000000000001 32 0x9044001a00440200000040201000040001] (by decide +kernel)
private def s147 := R 7 [T 12 0x3341766c89c99a4686e8f11b240827237ae09ad332718549b637ccd0ea8a95842a539189382664ad36457c28842454872145b90a96847346c93917270589304a503045d9b27986e9b60f30cd1826da8619a304a93ed11 74 0x100002010010060000000000001 88 0x100005004005a445084001041,T 5 0x5854d0cf1cea08558c72c288827a5c961624e1 114 0x20000003101004009 104 0x100020006001a00d00001] (by decide +kernel)
private def s148 := R 7 [T 11 0x32a664c88cbb12332624ca9915fc356624ca9a16a4c8af6382734c8ade15d66426456b7262468432a5dcd91f2e48568e320edc9996740751f2294ad12a6c8e11bae08708dd64575 127 0x608800803 126 0x54014004040006801,T 6 0x17d5055b14b5e42cc79ac23327056d 109 0x60420080101 114 0x10042008083000680b421] (by decide +kernel)
private def s149 := R 7 [T 12 0x5e4a098113908d2222657914311d59d893042be4bca18a938c50cdb13923a504409a637ccd09b866aaa1beb3b120c6ae61e6cfa86316af83d59f0f35cd7b1676257902757950ca7b02648265890d49361be3cd7329ebc98a0e35e4c88bc8a918a57c69ace2f29b85e57b53cd9 74 0x100000000000102010010060000000000001 94 0x100400000000040100401000690142100001,T 6 0xbc9390fa0955847894a1328e8624a311e2dcb9 94 0x11000100100602004001 96 0x100001004001a4050050045] (by decide +kernel)
private def s150 := R 7 [T 13 0x5d8a1122151474be8a594726223aa8ae22a2a68b89110bf475991bd2f632c1042c8952d42d463a8e57c2fd1d14b17ea6b120a359c6257517e29a48d4b5e4990695a44c4ca8be91129a4c8988692843ac5a8bb24539 94 0x100100602000201 84 0x1004001a5054073845101,T 6 0x15d33216d575891651d1535792722ca57541 86 0x88010010064000400001 113 0x4822000d002001] (by decide +kernel)
private def s151 := R 8 [T 13 0xa59392c20e31cec491123aaa86ca82282584aa8cb9ad0e199755cb08c611f55c47d4b13754cb0ad61c6584e71095558926c1f6b2955161272a98ba8b2b126049ca8e2a65854134c3d45c85c90f19e6c909132222594a09362fa414b2882965504d30c09922646c9091c4364668b28f72e441a6b5413d4c091aaf8445552c212f59c5f561504c5 74 0x1000000000010010060000800000001 84 0x100411084001a4050840000001,T 12 0x28e5fc9b8ba9117044dc8f8a393b26c51c9d9a62dd890b10f71c643c6e9a62dc4f44d8d316ec4b2e1ba38d2713b29646d5f0e196a6c487aa223648ce1 69 0x40000020000000000200200c00000002000001 74 0x800008020080200842100069014210802008021] (by decide +kernel)
private def s152 := R 7 [T 14 0x1412a2146635691691943845549291a1b22ec494b918171cc598a0b91b2c49090d91a6b48823923ec1825cb12262848d908498a375691dc6248e8d92d232ae626e26edd8a896965c0f2628a50d92344eae64d8989812d24e4f50b91512ec609c619d59caa85ca624dcbf 109 0x2000000000010000200200c0001 54 0x40100401004310006901421000010040100401,T 8 0xc91be36c9d86d8f7296c49692820c759d81 124 0x4002004004019 68 0x8000200009044001a00440200000040201] (by decide +kernel)
private def s153 := R 7 [T 14 0x182324db1c22d2505b71550598db6cc57d9d14c52cab0df35c5549525ecc87b8b116f26e6d8bca96ae8cb8d699718c3c8a894a29ac08999792baaaaf60b112ac197517b36c97aa610f1c2534aa96d624324ae96d0e5196a6b020cb534ae9655e53f 77 0x100000100200200c800000000001 86 0x40000000000241100068011008000001,T 9 0xa30fecf83746b4cbb3e79ce1a86638a19252229990f 84 0x1000000040000040040180002000001 60 0x1110001084001a5050841010100010001] (by decide +kernel)
private def s154 := R 7 [T 11 0x5349b932d48658c72ea6c93912f0bb1a6879271af4dc62c4d8979d62ec2c69793f32cb568c60c47858d2f21e4fd8b10f332332548b912f364c512f4343dd1f12f21eb3a9e2fa5d43cc36ccb1752a45d4b96a42d45d5a93b26c85998f26ecc86d84dc991127b9836255d 127 0x2040008800803 111 0x100000002604003400c001,T 5 0xf326628254460c999635e4b9 117 0x100002600200801 113 0x8102024810104000d006081] (by decide +kernel)
private def s155 := R 7 [T 12 0x594a691d0e123a444829de0a6b12d386f1096349298e0c4b0657cdca2231a28c929c2474829660df24ac59632125b48e9b623a0f16ac2c9431ea6388e9052227788e843899444829660c324ac596323a424db0e326e1363147e4730b250c7a98e222414b3061a3a33c829113bc212a68b123a444db7a495 117 0x810000600200801 94 0x4010040000001000680300100401,T 5 0x6ba962ca9790519d15a25567 90 0x4000000811001006000040001 94 0x400400000680100110015] (by decide +kernel)
private def s156 := R 7 [T 10 0x2dd532be0d31f6a983ad9557d430e11a652caf96348c246afa1e2a653d2f0b796b54c65466abe16b54ca395f4dc54d0f16f2d652caf96348c97afa13f21e50d5316b2c697858d6b1f6918c499957d55 124 0x504004019 126 0x540044410006801,T 7 0x28628c4dc19e69a7615e475434445846e96e1b22a4c1 94 0x2000000100100680080001 99 0x2108003480a108401] (by decide +kernel)
private def s157 := R 7 [T 10 0x718c32c63cc66c73977186ab8a897b5ac27c588c346c35227c58b3616e32c609ce30c615775845d4c28c28c298230a1b638d952b55702fd752d68f8baa4e65858d1f24e798b38c489961c47d6b17f30c3bcbfa6615155c545673ed1b0669b91276a4c2aea14a4258d58553 94 0x40000400100100600000001 100 0x804904005a045000001,T 9 0x12f26e23e0b54bc93996a994b026d6d4bcf30df1c29993b 100 0x1000008004004418000001 88 0x4001104001a005000000001] (by decide +kernel)
private def s158 := R 7 [T 12 0x698e1704c88698f73226d49b0a6971704da95a13926c56b9a1632a67d8a6a66cb8a993315158da920e16351c1b29193305a9b2b887d941266c493955c48cb1aa21653ccab92f54d8507dac63523641669987dac6c48b1a72ab833eab8f31334bd8954d6d 127 0x8810803 126 0x4824024820006801,T 7 0xf72ea59c3cc364709968f8385751ee918b99754fc3850f 127 0x2040208800803 111 0x100000002404003400c001] (by decide +kernel)
private def s159 := R 7 [T 11 0x9995f13754423eb6883ac22ca276b5a6ea585b56b0caade32eb596d2e6a8860d9716d5acc0ac217726e26eef92a2ee4dc41c9bc1626eef9561ee1867584b8dd31d2f05199a3c4639aeb2a8616b2da20eb9aa209b20e2b5431435b432ea19075cc9bad21376a420ec5973494b6aca57d47 109 0x8000000000000200200c0001 114 0x100421184210006901421,T 6 0xd35acc119624e34cdf1272a234d1b 124 0x1000018004004019 126 0x2010410016801] (by decide +kernel)
private def s160 := R 7 [T 13 0xf727a59c24ac49a90c718646c77a726e4690dc9723d4d492a052124314778c3624d487b93d12359c7f1893524e4dc8d21b92e420a5cb526543d0dc97214f2665cb523d4956cc584b38a7891aced9848d67884ab054b322ced49b912527e9cb0e1b63747a8599863152f 76 0x400000001004004018004000000001 124 0x1100001004001a405,T 7 0x5a992312664891321923c4718d72e427a938c52be2caa19b2165364ab8af9433ad09 49 0x400000000000200200c0000000200002000001 59 0x4010042108003480a1084010040100401] (by decide +kernel)
private def s161 := R 7 [T 13 0x20c9983643c9c93663499d1821be3649560c1b25e8a513a14a5186f8d9255751650b75742ad690df60cc886faea588708e51be35cf702744a9a613f25483095234559721be3ac639923646442d6c4979554625651812f2ae951304db 77 0x4000000000100200200c800000000001 86 0x40000008000241120068011008000001,T 7 0x3bd331974dd8b24e4ec394678718f91ca33d8709d4cd81 117 0x88030000600200801 126 0x6803] (by decide +kernel)
private def s162 := R 7 [T 12 0x29e9c817e84889624c889994f5a4494a7a72109112c499114f5a5c118932254453d696b481050a4a272a788d96a2121121e5251a132a51c9f96553c81664142275392120a14e46c90911453c9290920585 102 0x1001006020401 84 0x100001004001a4050040001401,T 7 0x18732a538ca93213b2c69b9be19a92909 64 0x400000000004004018001200000000001 74 0x4010042100069014210000100401] (by decide +kernel)
private def s163 := R 7 [T 12 0x5a54358c50d6510757c0b9266a794327aaf88eaaa27a5545ad4f5a450c50d5f143595a731c2f26055f155286b2857d0723e53d6b13d14127aaf96b088af2aa93a17f27aaf8a194b5944f56b31c1924b850c9eabe5acc720e2865b972c588e9792fe2d22f2af8ef18aa782dcb5aa2352b484aacaa192515f4f57d 117 0x2000000000000000600201801 113 0x8001084010006000d006001,T 5 0x12329c46ca59ae31428cb3 93 0x4000000200200c00080003 99 0x2108003480a10c405] (by decide +kernel)
private def s164 := R 7 [T 12 0x648d91360e226c46abe23a4156d0d91ea374d308d10a374669c219e43c7d96d2c2504c50f11ba3645b4699921621413fa0749e91a274b9384414c51b41829c90906d16d27a554a091a2f25049d18928242992222504709052642444c9b2228ab8a72ce29658d0716326652d371c63ec81 109 0x20000000040200200c0001 74 0x4010040100069014210002100401,T 5 0x16b62c61cb5ac612a3bc4fa9e2ea5ed6d 108 0x1020004c0040100201 94 0x40000000000680300100401] (by decide +kernel)
private def s165 := R 7 [T 15 0xec8d92122cad4999070b3288838460a22c888291d0f71a95d4674c8ad633ac188291d5b54308932e1822246d865614374cb98514d6a4ad20e20a71ace0b396a70a4a06095a41cdb14b34c998a690538c7da6e0b53846ea7ac48798cb22216a838a68628b918e4147daae1c68391159d4106e8c55043851118953561 84 0x40008040040180000000001 74 0x44000040100069014210000100001,T 6 0x105162352474bd07d3846e8f5 84 0x1040000040040180002000001 60 0x1100001084001a5050841010100010001] (by decide +kernel)
private def s166 := R 7 [T 15 0x5445d06688a1c6364978bad68678398f73cc8d08d95711b2ce2e4878d92aea3ad25e454c9daa2ca8a88c508a0d31361c55f2a22e8628849390b43346288a19a2eb5a069156ef98725e3662ac97c1a1b24e5c51316b48d059d7b1eeaf9516554108d8c3272668d908d1316b4c54441b22645c98a3c4544c94140c9172c49362a651cd30a3ad2584a098a5b51d 64 0x400000000004004018000200000000001 74 0x4110042100069014214000100401,T 10 0x16129a698588a31322dc6482c47f32ceb1c635c1a6324a316e32ce1 89 0x200200c000000029 99 0x100421080034a0a108401] (by decide +kernel)
private def s167 := R 7 [T 14 0xa91423041d436962728638e50db2ca4349b93f276648d905b8e523ab28c0979554a898252828cc716e16e4ec8d9921b637cc12741427b94b25e1d632c7b94b25e20835cf725ec88708d95d435cb12f41b66084ec9191b6045299219235cbd0a517a304649b24a849c5290d37c6c85592f384b5 77 0x100200200c800000000001 86 0x8040200008000241100068011008000001,T 6 0xc58b6afa558b58ab102b0848d392d263937 114 0x200000000000300100400b 112 0x42108020004001a02d001] (by decide +kernel)
private def s168 := R 7 [T 13 0x554bd18a30435cbb0b097a33c638bb22c4fca38c71ae4c4b689896d5acca94e1315c46a5612da99854cfe90e296296458a7266c78c78b08e22c243ba22c2b1aba16d6445b59912f2ceb48d496d5854f0db0cf2a454ca38cf11e3045197a1565c4c5171254c3 108 0x40050180041 76 0x1000005114001a445001000010041,T 6 0x32a1be4e488b0a19637c9c9115f41fcc389530a67575 127 0x10040208800803 126 0x4004820006801] (by decide +kernel)
private def s169 := R 7 [T 13 0x15f0af9516548e8a5b4e63852d0723e3bc39d4f062a9e29ea894b31c504a893a2aa18e41d4f2e58b1510b4abe3bd4f088a9eb68b595f4f492afa16b31c2ca6491d41c504b738c17a5948e8e152c5942f57d53c625411655456115f0f91923ee6a438975385630b2aa22caaa870a9e9d83bd6552d37 117 0x20000000000600201801 126 0x10040008420080010006803,T 8 0x6d87c95618e394a505847b92ada883aaa1f4bd13314e504c9 56 0x5200400401800000400000000001 70 0x200000000680102000810204001] (by decide +kernel)
private def s170 := R 7 [T 12 0x6c41a41c9220bf21a296191955e46549ebf254846d5f2ce5ad990115ad23a152ca9024143d457d8527a468999ad0df33247846ad64fcb1124112828448d9152468a993327e43c5b8eb3243509121a3d41626e8f565438c5fb3a2ae37d8517433a614811921743324086c99932458b2a0d22c5050d920a3245f999294ad 102 0x400000004401001006000001 126 0x1004010010006801,T 8 0xa58f314b1e62b45baae34e224bda0e58461c2c4c4ad630d1b 94 0x40200400100100600000001 100 0x4104005a045000001] (by decide +kernel)
private def s171 := R 7 [T 12 0x11d2223842c48e9111646b44bd852e2574695a42da8883160912f2463d5e90528e8988f518aa087584bcbf19e5a8d33843844f49788a2824a95d6a41ea4c5410b51a670b124c84f499099474b2834ccb38509 110 0x800010010060001 84 0x1094001a4051842019401,T 9 0x173624504a6af220eb49091072362c8a6947282d185b5692122cabcbfa0fb29abc9892d2424b3 64 0x800000000004004018000200000000001 74 0x40100401004210842120069014210000100401] (by decide +kernel)
private def s172 := R 7 [T 12 0x10eba89c975306588758c91f63d4528ad4f429cf707d9021645499a17d23a2fa4745911d2045f48e88acc82c8b4902d681ba64b2a6b4a6aba1e89e85885295532e40b821ee1315048e9021755048897d23a228758b2cc82c46d1752d2408758b2d68365950f75046b4e12225355d14c2c43c46ca7a1d6668758dd3dc7f 99 0x800000000404008008030000001 52 0x20000000108001084801a405084200100000400001,T 6 0x36c4c8b51f625e6f87c9890b96a595 127 0x10060008800803 126 0x4004c20006801] (by decide +kernel)
private def s173 := R 7 [T 15 0xbdb2e2d6d19c65cd2514b59c1be5287199a182848b950c52d3714b1724dc738d353d7913707b8d36a4e69d92ba19ae099950c332615095544ec615090b71ce445a959d890e09ad2baa18a1ace2d69b83cd4353d81091ace53d4102ba5690736d432761753c46e4c48497b453dd13cd31 74 0x100002010010060000004000001 94 0x40001401001691142100001,T 9 0x1790a716a64899030cd3192758e31ae5c87595742420a6088f9e618a839110c350cd9 74 0x10010060000000100001 59 0x401004010042108003480a1084010040100401] (by decide +kernel)
private def s174 := R 7 [T 14 0x7e4f48d2b92b084bd9d0bb2a653c698cf1910623c8391d12656112f165335256a42644bd9d1674940c4588ee9656456166430ab09512cadc8cc89eaa210e6ecc79a56140b74bc6696727af88cf9632c4394a18dd3f2c8ac257589 84 0x10040044180010000001 92 0x10001004001a00500000101,T 9 0xe5614b89c533a109614b893230a2348515a0b5a62828dfa0129575 80 0x1100400401800000040001 102 0x20010010006a01000001] (by decide +kernel)
private def s175 := R 7 [T 13 0x16106a5a558442a821f64cc5846098614d1ec4389994b1ee4f4988db2ac1f4b713d30d890569a6364668a68cb96b27eb096e15a6d856986a087226e4c42c2f484ec7d624585412dc2be43cab93d584c09311317442b43eb120d95354130c0aaa18d336c51 92 0x400405800400001 52 0x1000001014001a405001000041041001001,T 7 0xf735c5cc7a96120e6d85190f20e304659c61ea554e5 102 0x14001001006000001 84 0x800200001a0040800204081] (by decide +kernel)
private def s176 := R 7 [T 12 0x6384285532c6197217516259c979d609b3ac999561ee61859c7f14d4bc559966481fcf712a4bcb51691ee57c9c9533162ce54c9f862d6929ad18605a333254c9fb9e3786593f1f62ac2dad29f33162186f5dc0fe408711126382ad651992a659d692c4cd08e93f16ab295d29a087594a695d624575791754e4c1 86 0x8010010064002000001 108 0x9044001a0040863,T 5 0xb8a122e2cc96904a99a4bd89 68 0x4000000400441800000004000001 88 0x1104001a005001101011] (by decide +kernel)
private def s177 := R 7 [T 13 0x3942c4cd1b20cb2f47887199a3642a4c916d2e6604babea17a1752c4cd1b2e48fe0fb46ca188d9431fc53c7d9330f5b30a31121de34ccd1e21be648699b213650c778a61c634c4485d9671a632c7199a3c4648d91fc3665fc7199a3c4648d90f59d12321e4cc624bd95f46d87 127 0x800000004200080080b 124 0x100004104005a005,T 8 0x23c7396b624cc9692722ea584e1 84 0x402000040040180004000001 94 0x421001690142108061] (by decide +kernel)
private def s178 := R 7 [T 10 0x8f9273cc49c919963a22a6988a546c4147ba861ee6f8b89c533a18d46ca193216352c23637d1d3dc50d055842c68e8ab95f4c47ab12ea834c8d14a36c1be8e88d3dc37ca1b5a0f226454a0a07115a6488d14a0f22a5050cda90992be1bf40252aea2ea6b4bf07a9dd35a22875a3a234f70d9414b7 98 0x44010010060000001 80 0x8004004001a80400000400001,T 5 0xb495a0aa5b4d2ac219d5a54d 64 0x4004058004000010000001 76 0x1000001014001a405001000041041] (by decide +kernel)
private def s179 := R 7 [T 13 0x2c4a08224349021622c9715a42c43cca193328e3482354106f2c482912c4862cbaa4a2d42ec9d95f2c6a093332432c5b9722a212aa195f4e423ab88b8a8230a2c235a348ea99911644902332266315ad30a2c87b8f320a555715a42045343ecb120a44b122be162a1a7223a3dc5b8cf1625c8b48a3424df 102 0x80001001006000001 84 0x1084001a4051876209401,T 7 0x2aa57c444a08694bcaca5f4bd1553854f 117 0x8000000000000600200805 114 0x10042088881800e80b401] (by decide +kernel)
private def s180 := R 7 [T 12 0x2d617e758dd1ce35c1927585bd1d1926e8e717d12f236d69c2a78aa95106eaba554979250ae9c2414cb624495692c29e8714528a8b5a708a99575f41765e8b159482a722d655c1c2518c293297867ce11b29c8ad11f1d649c2acb32dc69c2959515610e18a599a51771a643cae94f274e132d41 99 0x100000008408030000001 109 0x80003942000d2038421,T 6 0x1be1be628574bc9d62ba6997a1522f4d9 127 0x240080880b 102 0x4010410006801000001] (by decide +kernel)
private def s181 := R 7 [T 13 0x1b612a3dc6daca2665ed4d18b36658d5562436c4cd550eb2f6b289997b535811754e425ed897b2aea88978db5a41ad57442a1c9c10aa385651372fe57c97a9ac09390df2d6a88b392f1b6b4bca1652aa19232d5d60436d692a24e5cf 66 0x801001006400800000000001 77 0x80000000000005822000d002000000000001,T 10 0x23659c6cce48ab3220fe2ad752ce5185e5554bc1ce724378a75742b5332126d84d8db15646cbf 94 0x101100602004001 96 0x100005004001a4050050045] (by decide +kernel)
private def s182 := R 7 [T 15 0xbf1b64957b0aa966b582d55118353caa94748c2eaa794729a302afa862aa998604f097f23aa18092ba9855049c8a1ad25b54f18317b48c2be448bd1aeb584c8db50d5111d1ae414b593351c2bea193356c5b55566460c60d6b05f8cb544aa94d29e81861d5115153caa94748c29e708ef4cd8b0db97b2ae9195b0ef4cc57c40cab50da7 99 0x100000018008022040001 113 0x2080010006001d006001,T 8 0x19b13e2c51b1e619a7d8aba662ea57543 127 0x20000000000000000300080080b 124 0x4000000100024104005a005] (by decide +kernel)
private def s183 := R 7 [T 13 0xbc817246911132bc9390e706fa122e44491a47482899624c10a195f16e34d790608892345291d624cd0aab123124d8aa9372ceaf87e438af21f6c4a86172699b20bba8659c9ba127344c8f0a4a14b70cef9373522ce9d8abb161e6bbaf2504c9 74 0x10000000000000000102010010060000000000001 94 0x40100401000690142100001,T 10 0x29417e2c45e8c5624c29694c42365e84c992315810b499d1c4604b4a72624cd 127 0x800000000100200080080b 124 0x4000100024904005a005] (by decide +kernel)
private def s184 := R 7 [T 14 0x167125222b18b3aae1c2b58264a512a14a17e74424999654ad0af94a1272947ab2a648a58af8a795f724ec9b968c65452dc109198e34cd194b6c5671672becc8afaa6668eca0914f346266a9b7264457d992e43922a4a513a152274cd3857509daae32e3bc70aa61574ec99abe52d85 124 0x1404004019 126 0x441044010006801,T 7 0xb58658ef54457d4d1911b6b29691812d24e575 66 0x400000000000000801001006400800000000001 77 0x5822000d002000000000001] (by decide +kernel)
private def s185 := R 7 [T 12 0x588bd20a0678cb334709be5ac998d88af8ef2dacc951344f904958b11b36c78aa224a61cb5af61eaaf8c692533a5d4e10a8a4ab69922665d44dc7ab16112384589f20cca4a4ccb5b165b4675813258905e8e1654b18bd8e1312c58c48ad5b4d9 117 0x80010020600200801 126 0x4100000006803,T 10 0x664c89a91d47742a8a96542445491a5c8d91ca13a234e1 124 0x4001404004019 126 0x440044010006801] (by decide +kernel)
private def s186 := R 8 [T 13 0x19e2dc625bb0b72365e45dc770cacb837c6cb3a694c4ac253c19e2dc6095a3ec625730409b2b094f0e19dd4222b85694f1c431ab999729ec78d2de835c608cb1cac48568bf1351f635c5e8cb584a7ba234a634a78bf7949106f8b71f46b8a9aee1bec5963037c75b3a634d2ac234aa7bca2e21be408c49e22ee625616f419e568bf0b1b3a694c4ac253dd1294194182c68608ee195730608f2724ad02987715ace98931ab08bf1a553d1d 98 0x200140010010060000001 80 0x1000000000000000001a00440000400001,T 7 0x1792722f6f48d0b5a704424a79252a46255d 96 0x400000040040180800001 82 0x400004010006d1140100001001] (by decide +kernel)
private def s187 := R 7 [T 13 0x196548a111d2c20911be4749899626c5f9322848d0f913e36cf502d02ddc1152155753123a23c59d1741b6d28553122a4990658f50842a4990c4b3a2eac252839c4f8db1f2618828918e7294c70c4932584ba9762fc95 108 0x110040040180001 86 0x100100068010011015005,T 7 0x2f2584ce9cd0c728e7a8a79d53fa5c47d0bb18e2e495 82 0x1000100100602004000005 94 0x401000690140140115] (by decide +kernel)
private def s188 := R 8 [T 15 0x8e9711c2624304848e123a41c6b87d8d702c625556041c6af9572ec47c828f11ae304839512be738619052fe2b44dd3d13758450d0717f38d6b0e30f71ae3888e9053244ed372f2182a6b2e3025ac30478a7617638d5f15124e20e414789556b457d9b18b2d653452d5f6248d19b13b2be535891a435cf285d85c8d7236b59971f438cad0bf1eeaaa3a28657c9398618648c99883a96738389d113a58c9b962ef86b8fb17f2be108af89db12aa8af9ce1955fc49d615ac47457c9d8422364ed551ce1624756b65c77 69 0x10000000000000000000200200c00000002000001 74 0x40008021080200842100069014210802008021,T 8 0x475892f217e33c6e93226213647ca5a3a648718d72e435d0918314d34caf8c48c350cd9 69 0x10000000000000000000200200c00000002000021 79 0x401084010042108003480a10840100401] (by decide +kernel)
private def s189 := R 7 [T 16 0x1b224a7089990f3143d44c8d92123249c89b8761924dda31661c2b3859c671ba346704b398e3dc7393714db30709722640ee105731c63d4c916127a26c7a8e36cc47c879337247f0b11c21be6491d01f4e1294628ad0f4314494e114c3d46e85298a3fb3a21e46c9993761c1ea4e53b0c93cc2fc5d9653852f 109 0x8000000010000200200c0001 34 0x10040100421000690142100001004010040000401,T 8 0x2faa893d0d0aee5d55505a94f186648c49c2b28a887caf2af961 117 0x4600201801 126 0x10042108420080010006803] (by decide +kernel)
private def s190 := R 7 [T 16 0x1890a6b12504c90b6965624a086eac2848384cd4e42c2a08648dd1e2b28788df1a6a6af21f63148e8f11ba424ce8bcb920cf13e3cccd1923c46985d9c23747f08499a324629561e620e39c628a61ba3f8ab61c37462a5ee081f6b3866af6c4991066b124e4c8a9a0cd4e57515f0d35357906eaf2b2b5a0b2b12504c912519e3c43c4c95e4335090e14e585 64 0x804004018000000002000001 74 0x400004010040100069014210802100401,T 6 0xc4979594595692da1ee5e561 109 0x10060420080101 114 0x1004200800b000680b421] (by decide +kernel)
private def s191 := R 7 [T 11 0x3141e81d2541bed89cd28236b120b495d65450cb69552bac49c21535a4aea0a262664b484487717ec4aca1c5312b485db0a595412143625757d312594664e4836b1224825505169092a081a20a14a1d5410b727e2ed6521561 88 0x4004018004000011 76 0x1000001014041a405000000000401,T 7 0x3a2ab861a96535710b718a132c29655043a551 117 0x100002600200809 113 0x2024810104000d006001] (by decide +kernel)
private def s192 := R 7 [T 10 0x4eca3870aca15f66446d8f30a30ea985289297a2b47a962ba8e293929a16247cad0cb444286569391434445ed4d64429a658439be445ad06fa6615a2ae65a860c31a6658ad48d7533444448c34c55a36ba834c6b8e3534a3869a76c886cc5585bb0e8d9116b4bf 124 0x100080004004019 123 0x20100222890034009,T 10 0xbac121a4648d96e4824414b29922ca34af22a2d48646090d26a5390a3aca53509 74 0x10010060000800100001 114 0x100401004010040100421084210006901421] (by decide +kernel)
private def s193 := R 8 [T 13 0x15317641451cb19312a6a588f9231236cc5314b2d24f4848b911f14c1e85c822c388d85556324652d850238bf58ca59435ec5a4b0aa62a648ca1ace9784c85190623430d051092847f14b2626a452d992f25a458c8e9532c22c630d6933226489212b884c88927242422448db314c544798bb27a52c52c51d3d77c48db310514f52dc91fc53c5a925212558c49792d20be41ca9181262449095c4d3 94 0x100100602000081 96 0x1004001a40540f38c5,T 10 0x2222c42c4f332a26417247c5d8cb17e468f519a374e1 44 0x10000000020000c00401800020000000000000001 34 0x10040100421000690142100001004010040000001] (by decide +kernel)
private def s194 := R 7 [T 12 0x5f96714a2f46e85546194338c50cf70a51432b4df1ba2e8388389522041be929121e65699a1ce2ae4fc4954338c18e668db0bf67c979833cc1b630d430d71765ccf314338cdf2541ae34cf312539c6e9620cb9a32e6e68b9b82764d4a861e6a3830d434dd75 100 0x1000040000004004418000001 124 0x1104001a005,T 8 0x1632864ccdb0b71612863bc9897a7183196b46c2da3d4db1ae384bb 83 0x2000000080080300080000003 76 0x1000001014041a407000100210001] (by decide +kernel)
private def s195 := R 7 [T 12 0x2c4b294129a2da4f44454f0d156c1a2375430af9865055b27a1c2a7b320c356c919430950f65956362cab06d8cf2ca2cad49892642ca889d21a756d391430e263c5994d5a4c70a094d36c58c5994d3840bcb18a0966535052e456c9e86185a4cf1c24456353d1b 114 0x8000000003001004009 124 0x4010902000c001a02d,T 7 0xa686b8d32148b13327a30842899ac23e8a7 91 0x800803000a00003 76 0x1000001014041a405000800001001] (by decide +kernel)
private def s196 := R 7 [T 12 0x5cd2526e24ab3b122d6312b3b2210728e4bc57c979c244453d4d4e4312725671b953d410a3ace3124e55f4c575041c92ac657ca7a824741b638d4329e1094eca18bba96b38788e30c133abdad60e31b6a1871ace4dd5f5357906a5432ce9c8375a93429886cb220afa4a5294d5e565 84 0x400000000000008040040180000000001 74 0x401004010040100069014210000100001,T 9 0x1c53ba65475131414469a637c0e4408b391a294db 127 0x2200800803 88 0x4004001a004004505401] (by decide +kernel)
private def s197 := R 7 [T 16 0xa19230a318e3ad4b08f89bad67585f4b6a9e4f430c6097d5351b1f60b117abe989222414bb96b0699552c2352d899530c36cdf1615ac2c4829f6b286a5652c25f54150c282b195f2ae2be55d4348c554a78beada9d8aa94d16f2bebe8a0ac21a95856552d8f 114 0x41001006001 76 0x43008021084001a405000000000001,T 9 0x49cc119a2f4fb1d62a234d1b2661812ba608cd0d72f543 124 0x40000000000018004004019 126 0x402010410016801] (by decide +kernel)
private def s198 := R 7 [T 15 0x99274628a506d8e32e438d3911214f16ab28718bb18eaa97536462438c2d1222e4528a9a62d684c8bd95324ade9a91792441d44c9722945553175415f5e453cbd9672a66c889272b28a1a9a312a8bd24a8828652fa5d414b2ce4fd6529a5d5a9372c88ba96d4e46555115318629d892a44e4104638a553453c4bd7b2ce54d512aa5e8798b294727e7d86992725e4fd5314f46d85 96 0x40050180800001 114 0x401004010006901401,T 6 0x58c7d14ade83e8a50bd7c4d8b2a1ca2256d 108 0x10002000100040040580001 102 0x402092410016801400001] (by decide +kernel)
private def s199 := R 7 [T 13 0x5049c833a495670f520a30461a86c49395341bad4925272352685315940b96753705c92f675430bb8690fece92f30eb987daceb484f5892fa655510684daafa17e43c888dd62439cb5997634444a6b3acf83354d13330e70b522223843354d5dc53470ac61433cc6794d47561 84 0x10000000000000000002000040040180002000001 94 0x401004010050100421000690142100001,T 11 0x1463165ecb19572ed2f24e27a9faa62a651c5552f29aa581fcc70a934d23 94 0x100100602200081 96 0x1004001a40540738c5] (by decide +kernel)
private def s200 := R 7 [T 11 0x9191b31cc691f08da9a504294698bd59448c8691b57d750bda9a5046649f98f59431eb294d60c2ee47d4d282b392a1114fc9b91f0c71861de37ccb1a6a1832cbba8647c9b9d60c763ccc8b9af659d1b034d8f2f6a6a663729d99a0ef55ca69110918c336459ce50ab3ac304d346cbf 124 0x10000080004004019 123 0x260890034009,T 8 0x16b38c5ccf3057ce31e692a764dc2ae7993b53c15f3ccc115a5d54b 100 0x10040000004004418000001 124 0x100010001104001a005] (by decide +kernel)
private def s201 := R 7 [T 12 0x4cc53c7654124a2824946914123a2cad20cb504a885a933604c914116b2665048b1611845a5252e4102284691513240c222c631370dcb5972bc8504a8af2172474cab12282d49320b5b164ed4117d53d390a796e282628ef16138509 94 0x10002000000300100400800001 104 0x10000100020004001a00d00401,T 9 0x654c91c24744956527a0d95b459d752ca988be870aca5b5390c32663ed69 84 0x4000000080040040180002000001 114 0x401044610006901421] (by decide +kernel)
private def s202 := R 7 [T 10 0x838ae8c30469b66fa860f55743dd6b30e37d1b0992ba61c2ac4c98637ceb06f9a93aa2f87b97527a458618df33437c63aa27985d45f9161be3accd21e9982e88d18131658d6b0a55e433c7994e2363cd330eb0e721a1eafa8ba714468a526432c7b8545cb37269c9930d23 100 0x10004004018000001 124 0x4000100824104005a045,T 10 0x8f9631c60bb2da2d5672c649caaa4630624a9e8548b71a6b3a761522dd33 100 0x4004018008001 94 0x8421000690142158035] (by decide +kernel)
private def s203 := R 7 [T 11 0x1321322e4548ea1523e85c83d40d47a9021b4b9132d68724d69913d45e4d49913aa322fe8fa5481f4990da86a5caba4685e4c8995234c488e81296538a4691107452c311891b4264ea8e485d322f4834aba5484c9115c4ad 108 0x400040040180801 74 0x40100069014014011500101,T 5 0x3ca529bd2620c569432462af654581 127 0x800000000004000200080080b 124 0x4004100100824904005a005] (by decide +kernel)
private def s204 := R 7 [T 12 0x38d79212a1947092b020dd19af293b5e54f14717d53d6916b070a464ecb5a9e10714a2ecb5a9ea18bdab636a2d6c2abea0888884abe212a38b498153d3d1472be53d391a92ee30ac58b5a4e2d6266bb91d0e1424c0a862221c2b2a9e4f561 94 0x4000002000000300100400800001 104 0x100070004001a00d00401,T 9 0x709be3121c6938ef0b916a3d4618e357cad0ef4443ecb7 124 0x100800084004019 126 0x74952006801] (by decide +kernel)
private def s205 := R 7 [T 14 0x88a9eb48384848c639cb5a82132a885d54f1755044254d2a20e8a88c89a914f5e5fd169794534a8b6a4a84256904cb52a09513142d4999091326e86249cad2312c09514f406e62cbe97234e62cbe98e27a9ba4a1330da705892725a555 94 0x1000000002000000300100400800001 104 0x10040100020004001a00d00401,T 8 0x54c39220ed49726647cb0254417530675ac63ed39 127 0x10008810803 126 0x4824004820006801] (by decide +kernel)
private def s206 := R 7 [T 11 0xc71c6db8b5afea18634cbb125e4624bca862f28fa96056ad68f8e990f2fea1aa219a2dcee82356b6e48285e5b31b64442863e89d5ad9514b5f55b1dd17708d5adb91812f2d085d51127213abcb2a16b6dcafafaa7850c7992331c48c5997246d47 117 0x8000020000000600200881 126 0x210842018001000680b,T 10 0x6a5894ec50d650c141430c7390521e744314913523d54d07b9852f51d 84 0x100040000040040180002000001 60 0x100001084001a5050841010100010001] (by decide +kernel)
private def s207 := R 7 [T 12 0x5091b37c46cbb14328e46cb50469422c42d26648917216247c992724e8584af9232aa47c849695c43f96a6985289d09c91a0f228ca517228455ca68eb1ce2c49d37c2347a83694a09e91a368792e45089d2ec2750909d34ccb 112 0x200004004018001 84 0x1084001a405184605dc01,T 7 0x1e4284608d232e5cc8395d2c653c99 110 0x440000008110010060001 126 0x4004000006801] (by decide +kernel)
private def s208 := R 7 [T 13 0x1611250c718a97892861a5e4784bc4bc055ec7b89f28c4ec9796e2ba8389e95d2b5891b13b210ac486a4bd95327e7f4e68fa554c2ac208216b1e23dc9198130d05069312c895ab2825e518478a341c0842496eb08b49614957d 92 0x400401800400005 76 0x1000005014001a405001000001001,T 11 0x18527a5b4e12347a97210a3747a9920b91f6a195a1925882ec8d1ba414c5 54 0x1000201001006000080000000000001 24 0x100001004001a4050840008401004010000000401] (by decide +kernel)
private def s209 := R 7 [T 13 0x7d8bda3e2bea7831cabb1e5ed4311f0ab8dd314af8eb19e4e4bda866d850d7b30a4fcf70b094f63c53cb0af6615051050a524a414fa9896943a2864c4b7aa68de9a91eabe8de8911722947ab5a35ac2814db3392172414ab65567 76 0x10000001004004018004000000001 124 0x100001004001a405,T 6 0xab0df2ec1825495f18a6d837cb5aa652cd3 74 0x4000002210010060000000000001 94 0x4010006901c2180001] (by decide +kernel)
private def s210 := R 7 [T 14 0x18233c838c724651ca894b081342a78b0830ccd172be8538c359414eb58c324ac497a091aae53ca5afa32a735051630c31beab955296b29621ae2769289d94e276a78df3845ac5f8aaa3629e9da220d723641c6994b47c5bcb5a9e27648d670e158541 114 0x100000000041001006001 76 0x1000021084001a405000000000001,T 6 0x18e3cc78aae17b57cb1aa217b18b5acb1aa253579 117 0x2600200801 126 0x1248a0820006803] (by decide +kernel)
private def s211 := R 7 [T 14 0x1b2c49512f25a45948e91182c5dc9bb660e142499b3a23a38488b0e2ca4448e9823125e44dc5d8e721eb485f8e320f058298bb3164259d10f1c64ddb31691657f446da30e321ee0846ccd1ee3c4b361c810365792d24e54d2ca2f28e9111b4212624c8939534b283ccc88f7424bca3a4449506b8cb19a3745c9316245e4b4aca4445e51d133384bd 109 0x2000000000020000200200c0001 114 0x40100421084210006901421,T 9 0xbf2ac5b9b1312428c2862ad2928b49652b419a37c3ab8a59561 64 0x4004018004000010000001 76 0x1000005014001a445001000041041] (by decide +kernel)
private def s212 := R 7 [T 13 0x5c84ccad8db2e49c94a3321325c93a27249c5c96a0d668c42837d4f4e432c638b50429327345ab924e430da92e4196c08b9624c5050ccf1b630cb918a78817e4cb324e4c49ba0bf132468469620df1bcd38f131436c6f95a17e6e8d38892d4e9 117 0x810002600200801 94 0x40000000000680300104401,T 9 0x624992125e438c7a9070e30dacf9570d71c69990f324314d9 34 0x100020100100600008000000000000000001 64 0x100001004001a405084000840100401] (by decide +kernel)
private def s213 := R 7 [T 11 0x2d6798618df3ac2d6538938d330c6fa3610f2a45d4d318a99836d1b1e6236236d888db2a61861887932c388d8c2a3e43d6b11f1e618aab91b4cc2747885110e2644dc99a1a13632cdb18e6faa616723e38d6b0ba9963cc59d1b29c55c38cf32369983acab97532c6084fa361d633c5e9e64c86591b30d23 100 0x1000010004004018000001 124 0x804104005a045,T 7 0x12a1d6828a99233dc3d4bf03eca5122bb963091604db 98 0x140010012060000001 80 0x1000000008000000001a00400000400001] (by decide +kernel)
private def s214 := R 7 [T 15 0x1550668b9584988a1aaa4f4baaa64ec6cc4a8ab052cd931c29cdb15d16a3345c95529e7194629e0d9744f68f150c424f78c48b169cdcac26082c466a8614633458ac2554a79e60b09526d8e31ce928ba8baa865ec59cbab12ab81dc568b09ae29ec38ab2a45c88932d65061565624c082a6798c13644c8b958505 94 0x20100100680000001 114 0x400014010006d01421,T 10 0xbbb5e2864f43253126ecb858d9726ec2833de718628652cc92c65349bafe1652ee6494d26eb98e896329a4dd61 59 0x4000000080080300000000800000001 69 0x10000100401004010842000d20284210040100401] (by decide +kernel)
private def s215 := R 7 [T 14 0x4f4172d49811a91b22dc5ca5e57d610c0a7a615391d13026555115f5e4286b09552721df3923485b9331fcc3a7a0b921e54ca593357421ec0aaa5443be724690fe61d3d4ec1eee486d8f72962e85858132a5893d57c544ae95527aa38a195527230aa893d4bd89 76 0x4004018004000040001 112 0x100005104001b445001,T 11 0x57d3d5fc4ed730af9552d6674d99ee1ee4a92f50c2144bc774dc794ab98d34642567 90 0x80001001006000000401 84 0x1084001a40518f6249401] (by decide +kernel)
private def s216 := R 7 [T 15 0x5e4c486a4879320ad194f908d0b58119f39228635ca9ace0619f25689b6542a65bc798d70ca624ae961235a91f415326633c659367c84e5892f426a51c2ed793e4d08aa8c31cac491a2649102ec590f22a439c991941762f49a8b22a44c93a18154cbb9895847894a0d72e638d3323e2ee54d434241be2ac4b8fb50c5487d8e734d1d 96 0x500040040180002001 98 0x68010000015,T 7 0xad3245b8b103f90f266589be125324679c614d324f5 102 0x80001001006000009 84 0x1084001a4051856009401] (by decide +kernel)
private def s217 := R 7 [T 21 0x534b8b521ee2d5890695a42b45b9724245545f94f2869c83522aa5dcba93316e58caf8b9296534c5b124c8891754e4474b294d4249508497f2e65987ba6e3eca782144eb5a5744249cbbe1f70592a1f6e49b31a41df12aa18ee26c2bea19372cc7f03cca89231eecc9a9264b49095c4d3 94 0x8000100100600800001 99 0x10002108003480a31ee0f,T 12 0x38d892f223a4c4c903cc9b17e698cf1ba4c82c25549e8b134c649d635c719720dd192759574244ec534d32be11e5546856b50cd9 69 0x40000000000000000200200c00000002000021 79 0x40000401004010042108003480a10840100401] (by decide +kernel)
private def s218 := R 7 [T 13 0x1232c61935ecb18d78c533aa999635644448c29adf99731aa9996c586d9331a61622ccd7884b3a62cbc9961b64cca70b12226bae61a61ba798db0dd4cd070cd07550462ce10739823346c94a71832c52cb99232a66094a2642d4595890f3664b102b4329b6364cd444fb 84 0x10100008040040180000000001 74 0x200041300069014210000100001,T 6 0x34cc15ac1f6b3a360bf1f65b92711b54557 124 0x1000010004004019 126 0x2092410016801] (by decide +kernel)
private def s219 := R 8 [T 13 0xa994b27223e51d692c21f66248e9115544ec262b58e7302a98b4a8e0e72d6b0a96222aa84cd372724ec595471652c2a584dc87ad623d53099972aab124d89d91f26652c4e465cd99c91a43f89c982a98619a50fe16914c34b922ac60a8e6982aca71ae2cc162538b31c62c8dd08f2e449484888882374568b926c3a669c5d1371cc7b96534c584bd8568e63dc2ec878e31aeb291a0b10991cc38c4769c5a57b1ee5947157c222aa84754b584c5 94 0x10000000000100100600008001 74 0x4010442100069014214000000401,T 7 0xab94719514734462cbb963504bcab61e658d4f 117 0x1000000000601200881 126 0x42008003000680b] (by decide +kernel)
private def s220 := R 7 [T 12 0x8e95f375430bdaca5c4989272c6a584ed1129a2469c89d99629a5452f0478a550c50cafa965457915f05d95aa6951654a70c8a7217d23ae89115e41722c254b121822e4584a95e49c816ea6af2644d97a42eaa59532aa545990c49525e457cd95c454c52d431434744bca1b2a62c54d8122c1825353b21e0af23af49ad332a192f29d6b 94 0x2000000100100600080001 90 0x1024210006901c21080201,T 7 0x534aba761672f6758e31a6a18b69671ca37d1b 123 0x20000100008008033 126 0x4c112006801] (by decide +kernel)
private def s221 := R 7 [T 14 0xc70831a64b89309517e578b33ec53caaa961666d84b8c70ba142338712ec4f4a78a58eb1b6978ba89e8e36242556150c4fc6394b28e30c12835051c81142848b925453c7d07d9b22e5555345a420450a122a5250919d652c5d8db4e4a3 94 0x100100602000101 71 0x2008007490a0080042100001,T 10 0x8704420f0a9e530a4945693d5c427e474a32ce4149e8d227a21c7f 84 0x40040180800080401 92 0x1004001a40540738451] (by decide +kernel)
private def s222 := R 7 [T 14 0x708f103f89b90f2bc45845892708f12e41e22824cc889322a829ca311625c4909e95e2fc6132427a888a0a72282b08c93648d02a28891d2e41d4c90d93848d07113327a3ec70939234b11511c24899a0750ca4c9ba2824745c84c8c13743927084f5e9306474c923485 109 0x20000000000200200c0001 34 0x40100421000690142100011004110040100001,T 9 0x1710e72647c83651b24614a9990f6b446c2653367c3e44cace1323e575 95 0xa00080080300000003 98 0x68010000815] (by decide +kernel)
private def s223 := R 7 [T 11 0x2224bc9286f8eb1dc3ac24c679b61566f9061be7d89992f3bc1d63b86f9062ee52c589f615630cef2543946c8e10fb37ca105446f10ae78b496247c384778df1d66396619a2d410a5c8a10e2e48668db2ac36d2f12a304a7 41 0x100000100200200c800000000000000000001 32 0x9044001a00440208000040201000040001,T 9 0x2c43245da0a0bb44452cc90b94141d1812c20dd28ca5905162c4812162414310dd18a41459 96 0x40008040040180000001 74 0x4000040100069014210802108401] (by decide +kernel)
private def s224 := R 7 [T 12 0x5c56324654c4fc9c89c98165ce09a534c19e435952cab68699231c6708a995749c2baa09812d21b6bcaf60fe2d4bd96957c1572d2c497b2a438c55cd7384938608d757c18165c505c134c708aba4e2d2bd848cb31ae38d5f79485 124 0x80000204004019 88 0x20040000000b24c001a004000000001,T 7 0x1692faa792502b5a9594b497d50c23e50c97b4a5f561 114 0x8000000441001006001 76 0x41008021084001a405000000000001] (by decide +kernel)
private def s225 := R 7 [T 11 0x34c758608df3ec30434cdf20e998125bf11628441ccd3cc32e5489b24e19a69a361972a44d8b70c334c2c27d8bf4cc1a6788c51613942fcdd47c5ecab9611be9b85b8df43c1966f90949d53 88 0x1000010004004018000000001 94 0x201041009681140000041,T 11 0x17e609110a0a664eca994b3a639855ca39554cca5b4e2e655c638eb21e52d7b0879bb35a9d94b5942f4f7 77 0x80400000200200c000100000001 98 0x442100069014214081] (by decide +kernel)
private def s226 := R 7 [T 14 0x6e8911820f7204588064e11a56911f2862624a85d8e11ae444214409462624aaea1162bc7897e26e29c5a9ee414604349311c29e9921962dc5d8e31c22c639c584739a635c718659573858913321e20447589162385990e71c63dc70992448368919464cc2c2c497935213e474c9098ae2659d607d12a7899e0cb17e41d3b26648ce70a195f276c491137499 89 0x200200c000000021 92 0x8021084001a50508420081,T 8 0xa0aca0cf13257d41584a88b2882a82bc83d54326e4954d 74 0x10010060000800000401 94 0x10040000401004010042108421000690142100001] (by decide +kernel)
private def s227 := R 7 [T 10 0xd333470837ccd1c2cc9120b2204368374591021b59906d6a49907996a0f32d58715324619a718f3494176af89baa655ca6ad62ce4c54115f16e384738f11ba9999224e2dc5549b9672c27084dce131509 89 0x80000040200200c000000001 74 0x40010040100069014210802100401,T 10 0x2d2d89d9050c85645890a79891436049890aba86b95f0bb96f18e5b5a9372c09310410c69cd2157562525 92 0x4000000400441800100001 88 0x1104001a005000001001] (by decide +kernel)
private def s228 := R 7 [T 12 0x2b4790c30df1856643ad692725b89f2245844e4a307d9de5b8b09961de569521531964ecad2e40df424c48b3a72c28ee87c5251672e6ceb2a197176cab0a11f4e5ad5a45a484ae21256b458ca7b2abc817422b8a1d561068525362b490959481 102 0x401001106000001 82 0x401000680140050050041,T 7 0x31204a91a1a58947408d624fb4145e438c8d8df62511 92 0x400000400401800020011 60 0x100001084001a5050841010000010001] (by decide +kernel)
private def s229 := R 7 [T 14 0x1ac7d8ef724531b3392348ab0df304978bc9412843341a455b924bc6094e3025942e4618c153437d512824a83345c8d928c428df0d318636cc135c2a4608759621562a26094a14b3048d10a2d4cb 50 0x8000008010010064000000000000000001 68 0x9044001a00440200000040201,T 6 0x1732624f46f4d4865a12b089194b59c36d37 94 0x40000020100100600010001 112 0x1004001a40708f] (by decide +kernel)
private def s230 := R 7 [T 11 0x18b18b3460e92f2d58bc8e961d4f18759d230cf23a32c918f35ec346c098b083932cc84cb1220a674be9a55e4748678c099d384b95ac674d289398b614beab61762d616a48cab18520471a7216b6747257d30a5c8e90d2a0b1ac5f5a317d2e5790df16723ec396b62563 117 0x808002600200801 126 0x290000006803,T 9 0x6a49909e90f1ba4cb120b51ba9e8f70c5414589924243dd79 34 0x100020100100600000000080000000000001 64 0x1004001a405084200840100401] (by decide +kernel)
private def s231 := R 7 [T 10 0x9724643c634b1abe61c36c41cc91ae37436c6e907344352ad96b2be58c9d06da0e16636c6c8cb2dc58ca695b1de344d72e58b06dcc6abe17a375652b655835c749b731aaf9652b65cb3218a324688595a923a1a2b69952ac29a648649a22f49d0c9a9e62c344c594f2c6e88b2b526542956d2e57d 117 0x800000102600200801 99 0x20400100034018004001,T 7 0x18b1323225c4c09c218932a468e15b4574a0a4e2f65a55f 44 0x200000008000020400401900000000000000000001 66 0x100000002c930006801000000000400001] (by decide +kernel)
private def s232 := R 7 [T 12 0xb8b322e2d48989732e253589264848554b196612722ccb14f2fc5d99214e17166450c9e94f276d485ecde8f72558926439a7947d0a16146293d2a453c4c87b96e11647c488a932cb90c527a8499e2e22fa5c5a909b17e2b58913d3124c4b0971424264535092d6262a793332427ab88c12a4262624a88aa93d7d4d99c91fc312312ef9f550cb092a29a2dc692e4d3 94 0x8000100100604000001 99 0x10002108003480a11ee01,T 11 0x4dc98a7651c19232ceb1ba3846ba862d658c9b8e718633c5f8fb1e24ed3d 89 0x200208c000000021 99 0x10042108003480a108401] (by decide +kernel)
private def s233 := R 7 [T 11 0xc38cc8998998e337d9d5b446c878e72c24e5810ceaae13236561614674c38a1aee1de50d8f17b286cd88d9436cd75062b3a1311c63259d5a46a42659d0891e2d8ada0cb1c643cceaf619a4c5971333bcb6b0a17a0996a4c50638bf39ab69921a63bccd5d5b9 127 0x4200080080b 124 0x4004004100100004104005a005,T 7 0x5f48e94d0feaf88e94d09918c3faa20beac64ed410c72ae39458a9a474c5 104 0x8000000c00401002801 100 0x100020004001b00d001001] (by decide +kernel)
private def s234 := R 7 [T 14 0x349951c23d48e86eada0e707c5ec488a198e43d8b0f52da3686390f21c2663ed971675ac73aae4f419068cb38fa30ade99523a5e88e98a3745849e9c23d5f907893d18a3747d0584bd1624447d7444f5952da0ad3045e8c54747a87221e4445847d10f1864f4838c7176176b18910b09852ce5e90522234b7a27aca8b0a3a3d5d9 84 0x40000040040180002000001 60 0x1010001110001084001a5050841010100010001,T 9 0x5e55f2a60ba967624d09c2475551411be324644e11e2375650e11ba31561 64 0x100000000000804004018000000002000001 74 0x4010040100069014210802100401] (by decide +kernel)
private def s235 := R 7 [T 11 0x33ac4838d8b212bc9815bd4d071b126449c94158c6547d87190758c41c71ad62f2b9aa22125e43525e49582c31c7890935c5e52f09517a1c654982b28988e32224dcbb86990982c3dc6390935c764369096741863742f0c332ef4a0b4bd69 109 0x2000000000000100200200c0001 114 0x40100421184210006901421,T 9 0x1ba2c5390b142431499083b125e4a087890559420ec49795549e992155314d9 34 0x4000000000020100100600008000000000000000001 74 0x1004010040100069014210002100401] (by decide +kernel)
private def s236 := R 7 [T 12 0xb49792a20866347ec50d6b29e4291f22c4c4545871812a24c55d15153c544c0af24c82185915529a33c5d8b29551764c5a33ca4286292747c624b49795dd250bb1712ee5a4b190734c5b8b898a57c5743663fb2a4745a54d2caa1a121510ab1dc5789f2ccb5 94 0x2000000100100600000041 99 0x2108003480a31ef01,T 11 0x774e2a222962d2a395f5f43ec4246b907182468451094bc24a1c8a8932324e7534424e29d11691826454d4746a4694c89a95e565 94 0x2000000100100600008001 114 0x401004010040100401084210006901421] (by decide +kernel)
private def s237 := R 7 [T 12 0x2be988cd35214f6c45ed9d5b45acb195f6041923dd9d5a45b4c09a95742666488d162082162e395f152cd81aee388f1eed899d0c95d458d395dc73b2a1b31c93ea3f8ab1811a46b97a23650ce50ab89f66c2657716239cc5175365c5 127 0x300080080b 124 0x100104000000100024104005a005,T 11 0x30661cc58999af3866e4d28d2b0616f4cd971672a6c3aea1220a55d4d9152c495d 98 0x4000040000000000140010010060000001 102 0x4000000006801000001] (by decide +kernel)
private def s238 := R 7 [T 14 0x7927e54835a754690a24a86c8895c41d4349528e8d09b90849b22242fc918e31123657b2ce23a2e45b97b54c6249c86c8b95e5d50b9112e083c8d91122e5ad25465c4cc790b723c2dd3f2a48d 102 0x10001001006020001 64 0x1004001a445005000140040001,T 9 0x1373ec6192513725e36c996a430cae8896241f62d4ae9951942497d3641321e434bda124be87189927579 96 0x10000000040050180800001 114 0x4010006911401] (by decide +kernel)
private def s239 := R 7 [T 13 0x15f4949c8f292512aa69612a43a2625673320fa0f459dbd262d2898b1a2626a5650245d1312b398d2caa689c8a9654ad07a9954e4594ca95a2962fd4d284584c69a52fa6b4a698a1252a43c83c8a14e4cd 70 0x400000040100100600100000000001 58 0x4010006d1140000001001040001,T 8 0x286a68d499713723e49579179352b9aca2faa8852ca8a3a59457d4129a44561 74 0x4000000000000000000000010010060000800000401 94 0x10000000401004010042108421000690142100001] (by decide +kernel)
private def s240 := R 7 [T 11 0x7cc6d1de2ec39d8b18b30635268cc599b1a96ad8706e49d31e5c9992f2c0a460d9384798cf0f31b93525c9992f2c0859d832ee356c78d4afac3a861725e45e5990b95d42e42f579605330be9b90e34e4cc9796056b 117 0x804002600200801 126 0x8008ad0400006803,T 14 0x177604b89652d2a380c32c6e18e71164358934c5b8b1abe3855527e1ee59d53 111 0x400000108008032001 126 0x234952106801] (by decide +kernel)
private def s241 := R 7 [T 13 0x638f71ce28643c8face4dc2aab488797d59c604beae6352475750c31724756d7241c25c8619923649c84d86c98a384536742ec1e436487bca5d4b91731364f4b10444792ea5c8b16cc2946286393921e3645d972fa830d4323e43c99b920a52e458b3a3f8998f51e618aa68e14bc2a2b393d26e55587 109 0x10000200200c0001 64 0x4010040100401084001a405084000040100401,T 8 0x38c6b8718d7075b5060575153724d319e568698e70a91223e4d71f44fd55 94 0x1400100100620000001 74 0x68010000815600001] (by decide +kernel)
private def s242 := R 8 [T 14 0x27624aee8ba15a4687194a1af5ac48cfcb7621e9db2a19550c724c69bd59ce10c51ce2dca59574141eee49054758932212f1722969eb129c80b923a244e899a4154326e36a282ce92559d890b3a826259153424a375a934210573418e2c5435b43e2668f1495890b716a2ec658c71721962dc5a92718e2ec6cb520bb3249c8d96853108294d6242c5090d94459105a8dd6a4c89b950565 84 0x8040040180000000001 74 0x1000000040100401044050040100069014210000100001,T 11 0x1ce43c724ba86cb2214f724ba99121c2ea962465d451d832965f8b490f3dc8284dc46b1239d3d 94 0x400000000000000000100100600000001 59 0x401084010042108003480a1084010040108401] (by decide +kernel)
private def s243 := R 7 [T 17 0xe8f2820a01392fe8fa08231c678cb2b4aa8e8869aa66247c8e75d43ca6b4d318e33c7942e8719396b424658c5b93f26a698e51c63485687ad98554697247942bc71b92174d69562aab880d5b5071ba26d4408f12b432c6c85b8bb39c7d181555751b31561c60e8da85dbfa3e8bf8af1c65695559ca3 94 0x1400100100600000001 74 0x68012000815600001,T 8 0x254468a52142545d08492a2344919514a5684ccdf14336cf5 88 0x11004004018000000001 98 0x100100068010011015] (by decide +kernel)
private def s244 := R 7 [T 15 0x1329b871ace2ea98835ca38fb3229b883ace2ea98c2a0e34dcb3bca14d59c4453706396f2be2fcd2a12b093111117959c8f83cd0958498c2a22259c8f8348a515342561262f292a1910b717e17ea5af29b855cfb212b384ccd48d213252897a12b095a1614fca59476146a45f87d93329457c5285565454d314f42643e8719231ae4f43e85929420478a3a4c555 94 0x40000000100100602004001 96 0x1004001a4050050045,T 9 0xa594a5f451d0517a2764ddd314b14b0c452c7369c494798f55ec4dcf7 98 0x4020000010010060000801 105 0x8842000d20284281] (by decide +kernel)
private def s245 := R 7 [T 15 0x4f5750928dd18a215891c24148eada5e423413638d893848eaaa1a66248894120ab085890514a1b22945c8b13346eaca1b23d46e84cc8eaaa15ab2941324594b09c211a2948298a368a983746690f3247d8f55b4bc8624e123aaa87090558414c3747d95661c3f92f59481 109 0x8000000000040200200c0001 34 0x10040100401000690142100021004010000000001,T 8 0x39a38c554411cd137614e11ad2fa7a9951cd2aa8e843c8d10f0c4474828da266548ca91d2056d 100 0x101000004000004004018000201 76 0x1000000000001110001084001a505084100010001] (by decide +kernel)
private def s246 := R 7 [T 11 0x2c417ea894326484850d0910923e458569326484ecb30a6a7648ca1996286758bb1f66782aa5c8c9152c482e5895ac6a4548b93ec132c09512c2a78658a5a0e584a18b8a9a8489d8a691a29a1142baee29a4f811a5c95a615655e4d3 94 0x2000000100100604000001 99 0x2108003480a11ef01,T 9 0xbb1e21ae3c55f29a29a66cd68a595f29ac491a0bb32e3e8a195a5551d1ad3866045d95530c2768394d24a738b1 69 0x10800000000000000000200200c00000002000001 74 0x8021080200842100069014210802008021] (by decide +kernel)
private def s247 := R 7 [T 10 0x17323a2da9795f0bcaae57c57d310df25e1b2baac2a0866870a3e2d65cd5512f19ab0a9a2be55c574afa4a3165cc7daaaa38c3879aaa4c42eab08929612fd7f066aaa584fb08d9c23751f54c28248cb796b2e6ae85f8c39f6a99550d757d3d 99 0x2000000048008030000001 109 0x1842000d2028421,T 5 0x888c4a9a272ba864869a9abc82e4ab30e4bd65 64 0x40000000000000804004018000000000000001 74 0x1004010040100069014210802108401] (by decide +kernel)
private def s248 := R 7 [T 11 0x143504a6846d652fa5e849ce323631c0fea883f88d50c236639de2d6585272ac1a24ec66a86588a79251862649996e236132b097a888998a19272da6c84584586153ca09ae29653cad871a864dcc30b71235449396d31d05 114 0x2000000000003001004009 109 0x21084010002000d0168049,T 8 0x608cb29aa58a6aa617a132494eb06297a7b85ecbc96d2aa8397337543 109 0x200000204208c0001 114 0x400004210006901421] (by decide +kernel)
private def s249 := R 7 [T 16 0x6a46833dd12fa50853dd105a5f47d05d2b40d6ba2349a15e4dc856b125486d8a704aafa584c316a9c86249c8fa6544881c8694c4d9018e2edfd09b854e69a13721c8510b3953754ae9cd6249505b94f7f4f29a51521a9754ae9cd6247d1434943a26e4950821b9255f915213925589615090be96162489 94 0x1000000100100602000005 82 0x400004010006d1140100000001,T 8 0xbb1be414314e1016b5a534b914a36a734928651baca97d 76 0x101004004018004000000001 124 0x41100401004001a405] (by decide +kernel)
private def s250 := R 7 [T 9 0x9b8f521427e4c47590ac4899ac2282282378ce95522c53a9a29a1332ec7585393336c850a729e47a5e165584a685056129a478248b595d266b094d1ec2c2a785d9232c2998c78872c6535412151b 92 0x400401800500001 76 0x1000001014041a405000800009001,T 9 0x1823cc8dad620e1b21626da365383acbb95315c20ebc96b1ec7393220e46cc30839b6434df 100 0x1008010004004018000001 124 0x4104005a045] (by decide +kernel)
private def s251 := R 7 [T 13 0xc71632ae2a4ad0890892942dcb390f2c4236618cf1a6549ca21e1e2544614910fa295bd06586b86a1f44ab6a15635d854c406a1f5b50cf07a1fcc38ab2b4c293d654c097a27a15a295bd05e94aca8549514c4c08568a55b4c9087839ca91f452873922de8bd8cb4c42a56d133604c5 127 0x20004000200080080b 102 0x402092410016801400041,T 7 0x28e5055b17d4ec51d6b16d2c25554b04eafa58563 109 0x2000000000060020480101 114 0x42008003002680b421] (by decide +kernel)
private def s252 := R 7 [T 12 0x53438d8711f26e1b6a18e30570da684af8fa16158ca18e329d6b0b594b4dc8d9230c1aca51c9182ad6528ed88b2b2a0da36d6b50cc31512da55434ce11692c28282c470b6a5b57d1912aaa6a9e0db8db60cca8b1594594a3923414a69f60b6962be84dd5f38525 114 0x8000000041001006001 76 0x41008021184001a405000000000001,T 9 0x1e46f8db1c6568954742342f42095aca8718d3095364f5 64 0x50004004018000001000000001 78 0x6801040001100001] (by decide +kernel)
private def s253 := R 7 [T 10 0x2be49c2366d8cb16e3e5430a911d2544c49d0f115252b3a09514ad888e8a5674710c70bb5a42dc5f8bb5c4c284f56915f614c687aae2e28838b498d50db108e92a1526e8a5674850df1a650c2fc6db3e0ea2348e8a552c286ca99d1b55a4286caaf25c5670a54f4ad 100 0x11004004018000001 76 0x100400004004001a004000004400001,T 8 0x14d39e29ad988d8a91decb8b491d2aa63cb3a8613b6645f5670e3286c7ada2e6276b48c1ada5357b 124 0x1000008000c004019 126 0x44110006801] (by decide +kernel)
private def s254 := R 7 [T 12 0x3d4384dd023e54ccb264849c24e8092c48c49c51c48882c8711ea4c91a2a23846993a1413d44690a648264e104c992222504d91252821965cc9b9be26e4c9c2468a08b6a3a7a9720991e23248d1ba5884d88296534cad 54 0x100000000001001006000080000000000001 34 0x40100421000690142100011004010040000001,T 13 0x24a20ad9882b921ba3d43d5f510f77c495c91fc2e4ab87f0d2ce8a1982296444628b918639c9da5ec4830c3f86967497ad2286b0951 84 0x10000000000000004002000040040180002000001 94 0x401004010040100421000690142100001] (by decide +kernel)
private def s255 := R 7 [T 11 0x9a40a4787bd02986494a52d61be49461a9a16a17568cdf9be16a998e89a15ad550b394636c6b4ca97d2c4534afa96ae8af9671752ce36d5d05ab461869995d5541b65d45acdf1ca31cb912f304648cd53581 122 0x8010010065 86 0x40400645500068010008000001,T 10 0x1ead08c3b2a0aace8655d90dd3ea61c55bda32aceaf2362c68a58db27ac287a8868c21e4204f69b209d4c42a8a52a571 76 0x11004004018000001000001 98 0x4010000100100068010000011] (by decide +kernel)
private def s256 := R 7 [T 16 0x11a2a4448094d6991234548891321ab6a2223c4d09651764cc33c8897527e5ec445675e4b4939133644179804f288232a4245d17911e47c5a4fb725d514b2664e48497b1612729f9538445ec645677a41f6518db17e52d5d2b432259ce486cce4b2259c690fe51850c8f9675e49c879b22a58b39c930e1fcdb19113f25c788e74bc7d 94 0x1000100100602004001 74 0x4001040100069014014011400001,T 8 0x5ccd714b199312b98a996365ccb0a520a6bcb99c6266838fb 84 0x1000000c040040180000000001 74 0x200040300069014210000100001] (by decide +kernel)
private def s257 := R 7 [T 14 0x2fc7180c8a92123886f8923626f45fda52b437c2861ac0ebae1e65acd33463885d8fb37665c3b8bf17429432c6d8f91be3246c93d7d42ec698cf1be3746cb2a56ad20b3a3a1964fc7c8dd19eca85ed436ec3928e88f93f19e3e46eb2ae68699d765cad0a58cb1a6b191d24e7182dc6e8e319643d571e65faf214b744cc82a4ad1d11c505071152ca86f8c56b585 102 0x100000000004401001006000001 126 0x401004010010006801,T 7 0xa31329c8ba8aba4647c33c7da766587795f24e56911 124 0x80021004004019 126 0x24930006801] (by decide +kernel)
private def s258 := R 8 [T 19 0x18a8e832c57d732ea5dd1115320e34c5e8bb23eca91d68429a5557316d41c3847a96d6149e82f48f9472623743484115f1260910f1c64f5d106d6d4286b3875a7638c9d7e418a4e8b114d2b44a83211a11a2a83488d2745346d0691be0d245933214b919f26643c79604534ce96d32a614674b68b6b2a614bec322da65419037d9f3865190f1e42868888e93b53492972a88ce8549517e423aba9952fa0c8b39431e541 100 0x4000004004018000201 76 0x1000001010101110001084001a505084100000001,T 10 0x214708dc8aeb120e08ea3142d0da2f5691535857d0ca8755a541 88 0x4404018004000011 76 0x1000001014001a405000000000401] (by decide +kernel)
private def s259 := R 7 [T 12 0x58c52d6114b5541e2554e388e17c3b9970998d63c24b8496233c2568c328e5f86399934e23ab08f10811f725c61afa4785c99905b91e2e57d151584b356c584929550a8ac2555a31512aa494b0b2e16557c5446286393b18afb862bc24b83589707ecf94756cd7 109 0x2000000000060020080101 114 0x42008003002682b421,T 10 0x554988bf075a5e1c28d94d47c16d3cc8d9b23ac284d31ba8389896d27a6b967 99 0x2000040008008030000003 109 0x800000842000d2028421] (by decide +kernel)
private def s260 := R 7 [T 11 0x62a4a29a58c9ba121eea084493226e99826c5f92a132468428a10ee32cad08d0fe529160a3a7a4957f12f4dc4f4cba8612a31456ae64b84583789957429462a4a26e84852a825184cc791331b45049990a424bb 100 0x200004004018000001 84 0x1084001a40518f6249441,T 9 0xa6986888b38f326626e3ccb3ae22bea8931324131734445252dab294d1922c24dc989675c4a5 84 0x2000040040180020001001 94 0x421000690142358021] (by decide +kernel)
private def s261 := R 7 [T 12 0x9193b0a9923554b093d32c1ba3846f8a39a66589e96135d7306b8dd3cc99a0e17649ca5834ccb1ae91ace1a69b8624bd9361967086e8c91965b8d338c3646e8699821053644c909314fb 127 0x200000100800803 74 0x40100069014210802108401,T 9 0x4cc628c71370a995d06959d431532c69b90643cdb04d9b64f4d3 92 0x400401800580001 76 0x1000001014001a405000000001001] (by decide +kernel)
private def s262 := R 7 [T 14 0x2a643c5b8c11b25a87097a0df2d57f0f725e598998a5b46296bf9ae26623623699b1629ad18a5afe7782d46c9816d4bc96d16f28e4fd8b175296d18a5afe7d8cc95d1335eca9a3e05f14e928758db186bc8b7ad661c2dc6186c8df2d57f19913b68cbd9532cc4cc4cd8b14b276bf9ae28e4fc53533276266a59f637a2964cca9b3e60454d7747dbb 77 0x20000200200c800000000001 68 0x804020800924c001a00440200008000001,T 7 0x15f2a6708b59534443c47aa3a1ea3154d0c116a37565 99 0x8005008008030000001 74 0x4010006901c210000100401] (by decide +kernel)
private def s263 := R 7 [T 14 0x324918cf1cea894f14d5a42a2a793d57cb6853d6914f28eb686a5432f2b295f16d0cf2f2b295f2e453c0c31ce6498f2f2a7ad219553ca588fa8eb685e5435942eea793d57cc76642f2b29692be17959451d632be5c82f2b296d50caf98ed385451f2da4f4314e08325b533e30daf0c947c3bce953c29e6a4cbad25945a56d50d7d 117 0x1000000000600201801 126 0x800424080030006803,T 6 0x5fc9d9633160657f42f5e50bd2b5a918b2fe6a5cd 127 0x8000428800803 126 0x44104004000006801] (by decide +kernel)
private def s264 := R 7 [T 10 0xb398b083ace5bd4f16f5dcb183046906397a204a90f215a65c838658f719ea7922e881e5651671b6b195f4740f2b386dac61b6afb2a1b63dc64441def386478f79c31e477c594dd8dd8ad77c9b1c641c5954f4fd6d 110 0x40000008110010060001 126 0x40004004000006801,T 11 0x1390ae8f61a5890bf14ea9866a821025452f3842fc538cb3ac32c6b9e217e32ce7 99 0x100080008408030000001 109 0x80001942000d2038421] (by decide +kernel)
private def s265 := R 7 [T 11 0x604c49792722ea5e46254d2ca0b519ec48b2a725e46d6b45846491123a1bab28625552c22f26491d222594450e1222474b28dacc8709331e634c41c539b60aab12654e123a444b2b321c914c3f85b8b521e5592f704444ba97910f1eaa69656b481 99 0x5008008030000001 74 0x1004010006901c210000100401,T 8 0x1ae3344dcb39312da0db7a4ca95d6a4dc95229a0ad13aa595129a348a894d1e579 96 0x10000000040040580800001 114 0x4010006901401] (by decide +kernel)
private def s266 := R 7 [T 11 0x5da822f22e51d2221654ecca8ab324325051a12ea314e10cb97b382624d30bb19a585271055b4584c50d31e638ce11645acb69651231c6ab9471752daa98bd93b1f6aa8a09392f2a587090558445 127 0x80000000100800803 54 0x401004010006901421080210840100401,T 7 0x1b23dc14b2b54325e32cef05b89b9632b5432ae32ceb 92 0x4000000400441800000005 88 0x1104001a005001001001] (by decide +kernel)
private def s267 := R 7 [T 12 0x1635d4222ab8c0aa628eb194b5b40ca5f4cca7239a1b63245cada49431c70a1ac486f8fb0db4958105a8ca2ea5c97d175665795945bcb19652ce444192b39655e410f1be38465b46b789fac654d8153415736cd0afa2fe5f5651675e541 124 0x2004004019 68 0x8000210409044001a00440200000040201,T 9 0x3520e356ca79614e436c2cce12e4c483846dab65acaf99527653d69 114 0x100000000403001004009 124 0x108020004001a02d] (by decide +kernel)
private def s268 := R 7 [T 13 0x4e8813da584335990c5a4a4f4494aeaaa4c4b399219a33c2ec938cd19eec89da0907d6bc988b0b1659d891252c2cc84c5250bb1b6aeb52316dc95214e2764146d9314cc59c98ad62aa1643b895574ca9b2262056b12608d224e2be388335612aac49b21ba6145944f92f4944c4ad2a579 94 0x40000020100100600080001 114 0x4010006901c21,T 7 0x1de21d870a1abe151204c4ad66382f511151325070b91023bcb7 113 0x20000000000000006002018011 126 0x40008420080030006803] (by decide +kernel)
private def s269 := R 7 [T 11 0x1f6c4860ae217630ca791f17e3ecd90b31760b32aa4c53717e53ceb3242a249c87a5e2dc9298a07b93d2cc4e49b18a9b8a692547c26c62a9e6989289e95513d2aacb8315612aabf94f4bc545230f715152c584d347c4948f99749ccb 94 0x8000100100600200001 99 0x10002108003480a10e401,T 10 0x1f6bbb121e536a6b4eaade32abdaf234a625611551eac087c8f71be32d69 70 0x1480100100600000100000001 84 0x800000001a0040800204081] (by decide +kernel)
private def s270 := R 7 [T 11 0x2a44c82248d14a1121e4810b393d34c11a6254b33c9950419e4c8548992944dd1d5c436c699e21a633c34cdb0518af0992ecdb054c8111a618a78f119618654cb794f5749934c34c5d8c733d4d0bb1c6047a864e4990d68a391ea19566985d84c88d34cdb504b9 119 0x80080309 96 0x1004001a4050051045,T 7 0xcd31265c5849baa20b15f4a098a2fa604b596550c5956d 109 0x40000000000060020080121 112 0x42108020004001a02d009] (by decide +kernel)
private def s271 := R 7 [T 10 0xb91823126457d2ca189336b18d31c6bc83ecc3b12644b88b98e35e54d0dd8cd9965fd792e288853c53ca368c624b89c6ab8c4979070a8235261471af2424c3a721c6312658c1272ab838d7953523 127 0x10004008800803 126 0x4084a20206821,T 7 0x2a25296d0329992944a9b23ca2be545953525e8366051512be3087d32a6c4cd 124 0x1000000404005019 126 0x4010006801] (by decide +kernel)
private def s272 := R 7 [T 11 0x1f658c3ec1ae79a969f8829830e55b438d5f2c615638d6f0cdafe1c6ba9933cc41428c82aea6f8c89ad306306af96f5353304fdbb13f69cc9a221be4457f17b2da57d390d4b5a3e47396f5353b 127 0x2000010008800803 126 0x240048220a6821,T 6 0x162385690a1ad2888c297d50438561 114 0x2000000b001004009 104 0x100020004001a00d00001] (by decide +kernel)
private def s273 := R 7 [T 10 0xa103caf224a2b5891411797a44dca7b5a6c92a2f21894244243c8d95e4b4b5a0891b2c485562711eb482548d0c717ec48b48e2bcbaa18914b5e50912f5a5c120423632d2517b29646c6d92a314a9 82 0x1000100100602000100001 94 0x40000401000691140140005,T 6 0x16d179322a68d48b6b322b6bcaa2186374cc9091435e561 117 0x602200801 109 0x84010002000d8168429] (by decide +kernel)
private def s274 := R 7 [T 12 0x839923644c8668c10b31fd5f01885910257cb697b3241924246c8621612944e8b26093608e8f2bc85e459262204990999be2ecc903694a4750903685929440899364c504091113a214c91552c259d091671964c8d93842642969b96720e64841cad364d3 109 0x80000040200200c0001 74 0x40100069014210002100401,T 9 0x2fa594c19a7324324e714333c828718b2a9e584e1 64 0x10000008000000c004010020000800000001 74 0x1004000800100068034210840100001] (by decide +kernel)
private def s275 := R 7 [T 10 0x16513b2be12a1c6e68c895a43418638cc11aec2aca16eaab1216b296718a59861be2dceb0cb952182334ef1c26d85697b0cf19acb8609112a6474ef24e23e5b9f6b888e89d91d2beb88afaba1833ecb58afa761824454b59579 124 0x800084004019 126 0x40074952006801,T 7 0x6b46332e39c04ec388db922f2b88ab2b447555 94 0x1400100100600000003 74 0x68010000815400001] (by decide +kernel)
private def s276 := R 7 [T 13 0xb08364cb1d6b3947075ace2fd310a68b718a4243124155128eb397317b5fccb0619c55fc2fd673ad2f1551550a90d32ae64966152364cb5fc264b486c94e12f29a4c9960993846e8d31b25fae61ba34c6586094e24a5face8d82825ace11512826e8d946c534b08c114d16e628fc9ab14e708f11413746c9968f90f 99 0x2000400008008030000001 109 0x1843010d2038421,T 8 0x3241ae32d75744a51d12445d4828bf6043ad1d 80 0x5000400401800000040001 102 0x4000000000000000006801000001] (by decide +kernel)
private def s277 := R 7 [T 13 0xae8f53846986e8c39c299825ce11ba39d2f21e12f3cc3751b0dd48c7584c461d3d46c9190f25e59ae61d61611a64146295d3846ca361d69790f0264e11b28d8f31a614146c919d6b989192f0f31a63143cc6b0d31e659ac24c41823cd3330e5755562cbf 99 0x400008008030000001 101 0x84004942004d203842101,T 12 0x16534621ecc8b283dc738e55a54d29657c595515ecc78738e51eac2817a619733dd71 109 0x1460020480001 113 0xd006011] (by decide +kernel)
private def s278 := R 7 [T 10 0x3ba2345b4a51dd11a16652b4214a2c41643683e967204e159462cb698120631c778db4442245ace90a198e3bc599324251d0cd0888b52d62e46199a364b30cd3bd05 117 0x8000000810000600200801 94 0x10040000001000680300100401,T 7 0x34a7942ca6f92a19647c8d14a15231c594df2b4196758509be38cb5 127 0x2000000408800803 94 0x400400000680100114015] (by decide +kernel)
private def s279 := R 7 [T 14 0x2f2794624d2b921043c84cc3ed8928216523635ca0b12bc9762f25c87391128e5e4c70b28d72be5d8b915f31cbd85d8c759ca9bd24a84dc5b9ea1023122caaa1531ae57cbc9762f2638b9255ad01f428d5515a0397d1ea5d8445610a15544247a94720eb398e08a2ea444b79631d654c678bb28e4745932c1e426e979671141e4812dd71 82 0x1000100100602004000001 84 0x1004001a4050050045401,T 8 0xb09310871bec49991435a56509b98634d0516532a29541 86 0x10010060010000045 76 0x1000001014001a405000000000001] (by decide +kernel)
private def s280 := R 7 [T 10 0x529a932a195204bead20bd33a6a45a59150c3ed670f5555890c48c4b7a372f29a924455426c4d1b10c24a83095a528409eab081f62c6999de2dc5494a3d571 108 0x400040040180041 76 0x1000001114001a405001000010001,T 8 0x1c2a385e8e157d8905c8d92f458832d0918626e9299224a70aca26e26ec196510751d1d 109 0x8000000020000200200c0001 114 0x100421084210006901421] (by decide +kernel)
private def s281 := R 7 [T 14 0x5acb387d8c293d5acc3933033d7b574b78a8ad659cb30ef27243ca193327450c9990ef3830a6690f5aca8833cfb59da5066ad614321eb5aa259dbb04c8c11672b54327241d371a91b530a66843cbf0eb335ad0bf67c6a48786c8bf335751a9316c18ae8fb59d63 127 0x2000800803 100 0x100824104005a045000001,T 7 0x2646b4a69714cc132b3961286a084098553c196468468452655d 98 0x10010060204401 90 0x4010006941401001051] (by decide +kernel)
private def s282 := R 7 [T 12 0x1764dc3ed2727e4cc27e2dc63871a66af9471672e63ec71aa6c489d9335fc49d750a596317f2ce9d93f5ac54ca59631534fc87aea658c48b99c132e624e12da3bc2dc64a8251c2dc67c9d97738477aaa2d637c2f4995452f 124 0x1000000404004019 126 0x4010106c01,T 8 0x272a095a53460853469152342505391b25584e4cd1763046393e1b24e4b7 80 0x1000000000400405800400000001 76 0x1004001b405000000050041] (by decide +kernel)
private def s283 := R 7 [T 14 0x4cc34ad24e403303ac98b894d1d450c9e94d49420c7dace518a19a6266578929672ed091390cb06789328c578bb5948e97d424910518cb424f10ad0ad2bc11eb88ab34c0d41a427ac49b94bcb888227a3ea120a32665384cc8e8d24bcad2eca9 94 0x100100602008001 76 0x1004001a405405184510001,T 6 0x29461485185137655110b91952947a8cd67421461ca519a3d589 100 0x100404004019000001 126 0x400004010006801] (by decide +kernel)
private def s284 := R 7 [T 12 0xc5b125c56303046ca664ed891891b2b893955caf855c698f35c44fd39071a5e4e479af2a5830697834cc11ba798df6255313b27e37c282b18bc9652daa59534bc33c618bf17a3045d9535d40df5d5892820bd182848d9312b895155d73 127 0x8800883 126 0x24024820026801,T 8 0x52ca19960991923656b2125e4eb0cb16e33cfb 94 0x2000000101100600010001 99 0x8000200002108003480a11e501,T 1 0x109 94 0x2000000100100600040091 99 0x2108003480a10c401] (by decide +kernel)
private def s285 := R 7 [T 11 0x2fae08a8b5206eb0e6f8b524a5ad9d09b35e16a212475c135e598a10b30d62859d189315850598ef0bb26c5fb9a1c2d4867d5b3563dc3bdbf6143e464861951172709a2c585acd99c1384494ef18562555 117 0x8010004600200801 126 0x20000424020800006803,T 9 0x34663cccabe332a38a3a7e43c3946694b2c69192f 124 0x400000504004019 126 0x440044410006801] (by decide +kernel)
private def s286 := R 7 [T 11 0x248894e4bc8588309c25c9091128922e4789921792122489c9092f2da8718629372227097227478882ac22c8624990f68926d44e87096d585391412ca475092f2179282e88f69d1124789922286e8f51391652e4849c23a22e4789923146d 89 0x20000000040200200c000000001 64 0x10000100401004001a405084200840100401,T 5 0x654b29830c3b262ca505753cc6b47395f1055bd4d 127 0x2000010008840803 126 0x24004822026821] (by decide +kernel)
private def s287 := R 7 [T 13 0x14326e2dc0cb744d688a27d7716254c978b19530c3aa6658a99a63026a4989e64ed89050d89575950638cf1ae9185754326253cf3139098b126e458952224649962c24e4349812626986493909b152849b6b28b78988c4af2b28265795551d 94 0x20100100600010001 112 0x100001004001a40708f,T 7 0xa596705ca9abc834cb91923642e4cd5d45d55d 122 0xc010010065 86 0x400641500068010008000001] (by decide +kernel)
private def s288 := R 7 [T 16 0x2f4788cd0e3152236728c71b615a2f42b4cd1b23c5f50b1132e48fe0c930c588e705998639c7f0b11ce1eb661b234c9e90f1be1322d637d8935a3d97716239c6b4c49771ce2c43d05899a3c41866d9922985ecae8df2ee34cc31e239c30cb315231c46cdb1fd9d1230c33128db0e28636cd7 127 0x800000100200080080b 124 0x100024904005a005,T 5 0x1391535f454cafb124446a46a4891525a571 94 0x10100100602000801 95 0x2008003480a80e71cb] (by decide +kernel)
private def s289 := R 7 [T 12 0xb723c5f98d0c560457d691991250cdb3adc85ad9d24acc8714d11bed499224a655690df2d67caa20e118acb8315c133aaf8cb8e718eb68d39de998688c71af1c25b4bd9972cc658d892532a5f8ef51c3e4848a8b521b2ce87c9094954d 117 0x80110000600200801 126 0x24100120006803,T 8 0x1696541a23d45c962be853d612a2828af9612d2a68584c31a25ad65 114 0x8000000023001004009 124 0x40108020004001a02d] (by decide +kernel)
private def s290 := R 7 [T 12 0x17b1d61ee878759be3125a82d46b97537216ae497221e5ec5aa7212f2645cb32a7859c5cb521b62e444b323062245cb12ae8628bd16a17a39470a72d88ba8f49f53a2ce9b51b969579 127 0x20002000408800803 125 0x801000d003,T 9 0x1e632c584b491129e474d90c31966e86b4cb37c2d21bdaf12e48ceb 99 0x404018008030000001 109 0x84000842000d2028421] (by decide +kernel)
private def s291 := R 7 [T 9 0x1c2b594e35c22cb30a59ba296709561ba0a737435cdf1c2558708dd24c3846f9668d8504628a695a2f4f1111088ad6a09ba10616b2745a96635ce10e129a0d75ad413d4d3 99 0x100004008008030000001 101 0x80000842000d203852101,T 8 0x1be5d88295d2ac57caa9b60a33846f8dd2cc55c4bda31615cc4f58b35c554a6a0e0cd5354f 99 0x1048008030000001 74 0x84810006901c210000100401] (by decide +kernel)
private def s292 := R 7 [T 14 0xe33848891d624c8833456b124e54d189272425611091b24e565052c6990f1ce3c45c995624c90c95948eada28219250c69a9a1b23c4738d32623246eacabc85049e8f1364849c933a1892f2504c91b2282849392ac2cc4d8a712520e5c8c51fc14c558838fec3836473979282648c54bdc1 64 0x804004018000200000000001 74 0x100401004010040100069014210002100401,T 7 0xcaad20df29e568995b41be5685ea72265851a909f33575 127 0x20000000000000300080080b 124 0x100004000000100024104005a005] (by decide +kernel)
private def s293 := R 7 [T 10 0x5549884f5255cc4f4cb13324a5f84f5250bb16e2fd2f4dc21216626db31a4424425df1096cc7f0772362d44d8848b513d82c315b315177cb325432d2f50c2be50d810b52be50d691374c54f 94 0x8000100100600800041 99 0x10002108003480a31ee01,T 7 0x4cc628334d318ad28548d318acb8ba95d2d2a184c8c918a33551 127 0x800000004000200080080b 124 0x100100824904005a005] (by decide +kernel)
private def s294 := R 7 [T 10 0x1413d4d314d25e1f66084bcbd0a931460996738534fb1ea6c86496517a55c608a58bd32c979ba0b748c2a4166fc8b212f26c59b561667aa3624a6982a41c45994d164424737e467453d2f6ac2fca732ce1 99 0x400008108030000001 109 0x84000942000d2028421,T 8 0x3d4d30598ad324eb08d9923145e9ae1a63247a8bd18a2d4e1165195504dd 99 0x4008008031000001 109 0x84011862000d2028421] (by decide +kernel)
private def s295 := R 7 [T 14 0xc1a765940b54cc9db124e5572be0cf3bc4cce7047af217b2bebc91611a548db38c5744cc4caf2728ae933069132bc9ba212788c49090798cf64c17257c609936ecc597f17c2481e4070661257d0e74ed793154b 127 0x8800803 126 0x24024820026901,T 9 0x654c71725f54f05c8c750d651071ceb18a78bba3eaf96d 117 0x101000000000600201801 126 0x424080030006803] (by decide +kernel)
private def s296 := R 7 [T 12 0x37c52c798f71bea78639091362ee56907097875bbe1d64bcc0bfa638698eb3bd4f5b41ee5f5a90df1ee3ad4f0db1f63dc31c659093ad4b59c62416ed08a7ba235241ccbb12349050348916a4b68b93024c84ca3a1be40aba0db3bc6f86d9d615a53cf757c36c679770599965ec69c770ca14d730db2b436d970a953d63 98 0x40000008110010060000001 94 0x400400000680100110001,T 7 0x62c4fd790fb4dcb386e4a90ad4246c862af2b083649518a28555 64 0x1000040004004018080004000000001 82 0x401000691140140005001] (by decide +kernel)
private def s297 := R 7 [T 13 0xc499e1ac4992e5dc83ac62f2b285ad072ee39c2f26a4d116b2f47c93a12e41cb962c5dc838af92e39c30e65c9720e39c8f13d2d657cb693a16526648cb695f15f61ccb92e1513246da0e0f521ea8aee5cafa1955b42e4659091091ce5ead62da23eaf96b62c37e4cd5f69c52ca889cabe286b296b5f4c7 117 0x600201801 113 0x2008421084810006000d006001,T 7 0x30a4f5951390de29c25c738faa784f4f316eae850ca316e46d33 94 0x100100602044001 90 0x4010006941401001041] (by decide +kernel)
private def s298 := R 7 [T 10 0x51c9b86d8638db37477a362be176424a3ae658c51c9bad6758b183356b4fc939e60ca9ab5ad3f24e718bb95f0eb2641a6b89772be8481c660b0657d5d1832eea78c48f691a6ac31d7f5ad4b 127 0x2000808813 111 0x20086080034008001,T 6 0x13929a2225353f0b59a62d64456d4ec19a34cef1ca8d927 124 0x8002000400401b 126 0x24d30006801] (by decide +kernel)
private def s299 := R 7 [T 11 0x32c6b857d3b2467185f8b88678eb1eec495132c24665ad62da5446a54d5e49908d94d1472b5891575e42fc5e8e74441eac49792223e8a39110cb5e4a8932ae8544cb0ef1c28d85bd892f2ab8b2871b0e5ad390ef444b5 124 0x80020004004019 125 0x49a6000d003,T 8 0x1671532ceba9814f4266a38a193354cabad2099b1a6153f1534f44cd435843f2669d13022e555 94 0x40000000000300110600000001 100 0x104001124001a005001001] (by decide +kernel)
private def s300 := R 7 [T 11 0xe0aea594c88c2a8214729a848d95c42f4738c92e2a88a894d0ef0dc288d4b461b63bd0708e99242af2175324848ca8658c953c5d54b282535792741d20d59524e2e27298e35264418a2dd855042d6ca9915444142b45341d13a2f4c91f22ee31cdb5e4b9 117 0x100000100002600200801 113 0x8002024810104000d006081,T 9 0x1920eb2c438c91192598488893941f4c297a31c18ece8718fe18a43c638d22aca9 102 0x400080004001001016000001 124 0x100824904005a005] (by decide +kernel)
private def s301 := R 7 [T 10 0x1a9316a1967062d7550c928634c199737c65d251971ea84acea68c584958b0bdb16c2a6e32e24a37c84b52a18d498559d6505f90519e3bd5f2d61331b662d676041c284859d09302649990b5b167c9855d53d 117 0x80000010000600200801 126 0x544140040006803,T 8 0x30631c5044249d1412e463b162f2be8a89e20e1344b58a68dd1c2ca9272da474e3 117 0x4100002600200801 126 0xc080828006803] (by decide +kernel)
private def s302 := R 7 [T 11 0x1963bc6508e17a395af05a90f70cd79412fc504a694f1793025c8a094d08d53cab14129a53c9d5f414f2bc4a8c3992558b89813124e8c09892825cb162a230ab8861cbf1126158930278816a3748eb8617a3c46e91d75cab0ab66cd782c9df0bd23a4697e43ce3 117 0x5000002600200801 126 0x4080828006803,T 11 0x17e34c428ae95128665c7b95724e5187b8d32b434c7b96e1ee34ccb 92 0x20000400401800200005 99 0x10002128003480a108401] (by decide +kernel)
private def s303 := R 7 [T 12 0x17b286bc84ab1a1822fc5d8e31862dc38c619371ae2dc8d6251d01a5750ba1e4ad06c8c1094286bc9a1794950f71c636c6b90a0a1af2f2885234f505b9531865048295a2548e8a19893d5a90bc8991122845d0b3a863c8b482085509431a5e47c9ea305e5234154bd0a931a5a4c485521595 100 0x400000000000050004004018000001 64 0x400000000000000000000000001a004100004400004001,T 8 0x2b4ba873a222beae9551cf0cf0c160cdca8634cafaca2ca4456d 124 0x100000a0004004019 126 0x44112006801] (by decide +kernel)
private def s304 := R 7 [T 16 0x1311114e454c98852d89272b38dca9ea084cc50484ace4dc2ec5b8f3495892722cec8a9a0678bb18a2350916a494998999253844cc7da0a475893221762e4879954e56d03046bb52645311870f32d42c4829f62ea92b121872d4414fb24a9c8dc93950565 84 0x100000000000000008040040180000000001 74 0x1000000000100401044010040100069014210000100001,T 9 0x234c35342aed8995195414605652e25881c5072f437ce1 68 0x10000000400401800400400000001 44 0x1000001014001a40500010001014100010001] (by decide +kernel)
private def s305 := R 7 [T 14 0x1a43ba228338cf2a208a2664bca90b22544d1990b42543d5f40b2be8450a89521644a85a2ba1eb5a14359d1d26411411416b5a4748102f84cafa2854b17e1a917c2657d24a6d8254cf0b717e47c9295612a4c95f59c2ac798994bc8d 98 0x4010010060200001 82 0x14010006d1140140104001,T 11 0x415a93925c8c39b23a4bc8998df1fb3765ed876244dcc3ad60b55f45b9675dc61d8f 117 0x1800002600200801 126 0xaf0400006803] (by decide +kernel)
private def s306 := R 8 [T 15 0x47c9bbd674c6b08fbd629ee99062964eca79f624e3857314b38c374718d750c246358839061061ae031371aee98698d73ec34c70ae61e652ce30ab0d31fc608d750c3b0298837ac14c4186b74c30470ae63ec1ae708d338c38c6ba862c89991b32e31453ccb98934c3129d9c249c43c8d8e11aea1b462c246c62838cd365c3144ecd36244dd270fb1c6a886e8649c6a192a2223142dc6289d9a6c489db2e1ce938e111154585 79 0x1000000000000800803000000008001 59 0x4010042108003480a1084010040000401,T 9 0xdc8cbba2884848ea1622ebba0c71862fc5d9222c5050cb1be1ae32d710a96e4a5 102 0x1004004401001006000001 126 0x10010006801] (by decide +kernel)
private def s307 := R 7 [T 12 0x2f2504504b485e5c912a645e92a42be4fcbd87dacebc9691a92fa2de1103ed675e4b4bd25e87d853d675e4c8829c37a9e4cc7dad211d59d416b448c32c992f20db17eb0a665046a4fb5c43a23e8b91a90fa2e48d0bf4742e23e91d2655d 98 0x100010010060200401 96 0x1004001a4050050041,T 6 0xba0f4ce8d98ab33abd86da7e3a262567 64 0x40010000000004004018004000000000001 76 0x1104001b445000000040041] (by decide +kernel)
private def s308 := R 7 [T 12 0x14f2a229e5457b2ce151296c797b2ceaf8a7a4613763cb3a760f4a011a44098950c60cafa9609db066ed570db19a3dd430cf1c12c2c193b2bea5af614e53c4ecfb1be9f8364bd8ef204d0b320afba2348585d1402408788ad0d95b58959d65 82 0x400000000100100600100000001 76 0x100005104001b405000000040001,T 7 0x50cbc8af9814f4334e88b90608dd2245cb02aa84d8eb19a73c61cf318137551 94 0x40000000008100110600000001 100 0x104001104001a005001001] (by decide +kernel)
private def s309 := R 7 [T 14 0x468718c7282474f507a87a8c61c446a8657c505511a66484241697d099194a50df1252345a4f52e45048493a7087a8a53641c24c9ba30e28e554df17d2d25e5411f61072e43ca4a424c50e1141314b1 54 0x10000000020000001001006000080000000000001 64 0x10040100421084001a405084000040100401,T 10 0x31456856b8a1a91c6a195527aba99d04285d6c49299d54432a0f559d732d614631c99ade5f54350420e52c61a7a3849282c53b296b3838d6716557c4756f50d11 100 0x100000004000004004018000201 76 0x101110001084001a505084100000001] (by decide +kernel)
private def s310 := R 7 [T 13 0x1b93925c93967419717639db51437344959d534aab1224a5049c88eac25558d0719550c950d4d27a5458112530217e38c928cd21e9e87994d5041c62fcb9082972c4ac24e4a8afa2be5443f8719612e61b2468568e32e62aa861090f2608a19732aa648d926c15a648d934d65 74 0x800010010060000800000001 84 0x401004010040100401084001a4050840000401,T 12 0x2dc26c5baf61be734594335cf32e2d6d99061043358b13270837d3b24646cd31de2ce52d5f 124 0x400000081004004019 126 0x5000044110006801] (by decide +kernel)
private def s311 := R 7 [T 16 0x2d49b9330999a62ec5abf20642662d4a31e632c590c516a3741549288a18a4085a89d1ba36859cd319e32c5f9524c89986f16e28208d34c65a7ad189b06d2c4505612e424a73c4d8f32d446cb28d72ae32ca094d24673c32cb294d3cc4d91a3146e9920a92347a83dda316e26c6b8cb27489 112 0x1000000000004004018001 94 0x404000004008421000694142108021,T 11 0x5546e93d2762665b8c50a795527a4ecd318acb8839371c6af89da4e132a886e8d91c63124246cbea30477cfa95635d43 39 0x10000000000008008030000000080000800000001 49 0x1004010842000d2028421004010040100401] (by decide +kernel)
private def s312 := R 7 [T 16 0x992b4312504a50ea20413e6d9325c8a91992725885d42d4a092328c828bf1b616a2eca88618bf16e3cc5d9056058911d14acc81cab397528c828bf1b6bc9321fb16c544a0b2630ccc8359a35e4790eb1be39434cdb2e417931c699b639473952628294469723125885c8a9314f1 125 0x800002200200d 94 0x400800680100014001,T 11 0x7a9111862da4c820e31c8285e7a4a7186ca89794712f21e47d531e646d250af93b2f482af2172444fb 84 0x4000001000040040180002000001 114 0x401004610006901421] (by decide +kernel)
private def s313 := R 7 [T 11 0x655632da18762c3c4e32feb58c5830ae69be655812f65fc2ec7a97f32a32ac2874afa0df68cca987625630625cd352c58638bb16abf8e08c4b16c2aca9b865581039cc319d345955ec332d188eb6217236c74b2abe86c4ca9861ce6f8be9a2b6865d6d5ad5b 117 0x18000600200801 126 0x464000800106803,T 9 0x13a1e25685d8bd1b23c4a51ea17a2647c90e1e46243d4f90e726495 96 0x40000500040040180000001 95 0x3400800040a9] (by decide +kernel)
private def s314 := R 7 [T 14 0xb196b644444664c797b4bc3845c9ee1a9654d6ace39a39ad694d33569017e39475b52bb91f1116b42b59133446ca19ee15a4454b0c5b226a56759434c659532ce1c236838ce10d32223bccb9062222086d6dc4bcb394b62c495a11b50cf14b385a92657d 124 0x81004004019 126 0x105000044110006801,T 11 0x1750b97f43045cbca7340ab1f66cba26644082a9725682de58caf92e20c559b21826b8e325458cc5 82 0x400000081100100600000001001 110 0x400040040000068010001] (by decide +kernel)
private def s315 := R 7 [T 11 0x30614d58c5d5732f6a38c68df14f444ab8cda725342ba888594cb1beba8659793225c54d1cb336abae61961e2ab8bca9abda7e1834e460cb9aae2e62e2b1a9a8f85ccbd98355d27 125 0x4000002200200d 126 0x408c8a0086801,T 12 0x6b9771bacd9bb1d6998bb98352c32c5c8f916ebd83ccc1a965cd652a20c3c4a358db97b75c1c66b9872e563 127 0x2000010009800803 126 0x24004820026801] (by decide +kernel)
private def s316 := R 7 [T 11 0x14d0992128e826458aca1022c54d0bf1724e45b4b58b53653523a6783649ca6a1322c54d23a6d8b294d26a738ee8a523a39a3726a4b91854e53513935242565169212a69c20beb926a4b9143172cc8554ab1ce36cd91435a511 104 0x1020000c00401002001 94 0x40000000000680300000001,T 8 0x55cad8bbabea083855b54448c61a8e0a362c3856d23aa5933 109 0x2000000000060420080101 114 0x42008003000680b421] (by decide +kernel)
private def s317 := R 7 [T 10 0x32d5706286529424e4f8c71cab689c8cb2e50505c89f2945e81342e8ad29439cbd28c82aea1bd1a4488628678e31be5694a15a37c659720d2176488568c52942f4b928c294488b94145e42e5a91e567 108 0x1000004400401a0001 95 0x200400340080004001,T 11 0x13b2962a21523659505da96bc94e0c93ac708e74942a4b48d93ec2be9e93900a6b98bf20eda925624b493953509 94 0x400000000002000000100100600008001 114 0x40100401084210006901421] (by decide +kernel)
private def s318 := R 7 [T 11 0x56c6acc1b165b45ac8482d484b16674b6b9a568ca8ca98626e928829be316b59c60beb16e0955195316ce8ca97d5b470432488b3a5546556d7c4594a68cec0638e150bd98b674aa8619091ca3256d77c302ce823cf71af26e638ef1bec596d734d1 117 0x8010100600200801 126 0x4020000404020000006803,T 7 0x92a22504b90a0b1224ae48a0b52276505793242f4829112fa50499 74 0x1000000400010010060000800000001 84 0x100401084001a4050840000001] (by decide +kernel)
private def s319 := R 7 [T 13 0xb69811373a6302bd8b0a9e4e59b0a1b6227a43c729b5674b09395dc7384c8df2ba53c23650ccf1ca4f46914f2ba4686f8d3042144302569392c23485e93215a264c930c286ce961272bb8b686fb026143c55d2c473ba207d7445293106911a0fe35cc30f32c4bb8e7605c5 127 0x100200080080b 124 0x4004100100024904005a005,T 7 0x5faa225e9eb121372be448d94442246c8a3a12b283f987156304c9 94 0x1000002000000100100600010001 99 0x200002108003480a11e501] (by decide +kernel)
private def s320 := R 7 [T 12 0x3841a66285f9bad485e8c51ba384cc9a92a41acb789f1777e41de5d8eb182e88910dd12a2b42b49106b13e68ca56a457d6d04098a2f4e136414a2b4d91821c65e8628bd384b913f28257d79 127 0x80200000c800803 126 0x4080000004000006801,T 8 0x11121260c829754cc2cac19054ec59438c34ce730433cc51ca3754b 127 0x2000010008800813 126 0x24004822026801] (by decide +kernel)
private def s321 := R 7 [T 12 0xc394727e52d8924a444494abaf62965d45dc5c8d998b2ee8e8bb9ea25e5d5816243129f94b5b49b0b31ae0db29c8f8d726c494bc866b026648d57c1be5c8a38f72cc364cb14b35cd312f0db4fca386d86099a9985b58918b2dab899952cef 124 0x2000400004004019 95 0x1003249800340080060001,T 11 0xf316227a1a87115a37429ac48c4b52664890dd32452c5f90527a6c8364ad112375090ad24a554b9 69 0x840000000000000000200200c00000002000001 74 0x800008021080200842100069014210802008021] (by decide +kernel)
private def s322 := R 7 [T 9 0x4fc504a693715729a32c6fa7e6d85352f199312364bca7e798ae9792a2186a68bd8cb1e6a08a0870b0e5755748c5e46f85c8d9312ab862461a6e48d4d123504eb 127 0x402000008800803 125 0x10901000d003,T 13 0x6d8d797330eb3869aea15760c5ccc3ace5d4410658bf201302705cd0bf70c49daf30eba96723c55cb5b8e11a604b69510ad5d4750b119a36cc3 96 0x400000002100040040190000001 126 0x402012410016801] (by decide +kernel)
private def s323 := R 7 [T 14 0x6284c8b1374314b78c716e54caf8b930a674d299a16659c34c5b9331ba188ee8a5644588af9536842d4669f11c904458b12708294c50d29e66683b89b29e70a221b638c6c8f11ba2963cca994338565 84 0x1000000100008040040180000000001 74 0x4010040100069014210000100001,T 8 0x5acad877b162da384a88b68e116ec58c4b325c8a58329d1172c59b515b2d6cc98e1de18e708ad96b2dce3 117 0x400000020000600200881 126 0x842008083000680b] (by decide +kernel)
private def s324 := R 7 [T 12 0x5c8a10ea1f41b4ae899828d412ba53ccb19e2fca90bf28415253cae99623cb923429c1744c8fe971332b094d50429ab49312825854f0a318e1525b8b94cca5 108 0x40040180811 90 0x4010006941401001151,T 7 0x678df0d116b2dc6fb161bec08344df6541b65b8598cb37d09 117 0x4000008010100600200801 126 0x404020000006803] (by decide +kernel)
private def s325 := R 7 [T 10 0x1d638c2345299520a568162e290a6c47b4d89c5264414529952b42c452b128d84ccb70913522be2dc6398d27a52a36b08639331d61a711c3994f34c7182ec5fb1257c4d8d336d07 114 0x4401001006001 98 0x108100068010003015,T 8 0xb594b29a57c2d6888b932ac585358131a61da70a785b91d274c916b2f46eb3231a6657d 99 0x20000004098008020040001 113 0x810004000d006001] (by decide +kernel)
private def s326 := R 7 [T 13 0xbb1c20b6a868486d975765b107b8568c136d430c154c4953b6a42b49286f982dc82aa51caba4a5753b26e2eaa5ae215d1c6cc9090a19b73f2418fc8da2866d8716c42d64bce31ba18e6f9820cd17e2e4638bd714d882a66fb62d499912f764ad0568568bd38d431674fc5ad4f5d581 100 0x40000004004418000001 124 0x101010001104001a005,T 12 0x3ec7b8e718258c2f69c9991f21e6af95d2e65953b0c296552d072460f9614c097d2ee5952f 127 0x30008800803 126 0x4024004820026801] (by decide +kernel)
private def s327 := R 7 [T 17 0x61aa22dcaf817d3d4d5aa2384bd95f0e10d4384095fc1be35c92aa29e8aaa22c5833238aa2123544bd9362dc4dce15dc1c22dd5516b544a6b021b12d6ad8b58cf1e6928b5aaa123544a0ace9382b6cc97d316a382668391f2b6cc9c952c9e82dcb395b17441ccd20a4f430a92b9215adc9a95456d 99 0x2000000018008020040003 76 0x1010020004001a10d004000000001,T 6 0xc38c123423a648b9254324608b92940fa82881192294c5 84 0x2000040040180000000001 94 0x4210006901423dc821] (by decide +kernel)
private def s328 := R 7 [T 10 0x4ec6c45459d326a993302b4db1c6b18575632be59d3b15127eb9857d554cc146c18dd99f3066d83858b1bb1b660d71334364718fb1b6b38f754d890544fb54c554a99514ed7f 111 0x108008032001 126 0x80234952106801,T 10 0x54ccb1f665c52caa8b5aa66981463dd891a6a98b59231ee58460aae5b82dc7b8ee2fcb090731446d5f0fb2f25ad51 94 0x42000000100100600010001 99 0x2108003480a11e501] (by decide +kernel)
private def s329 := R 7 [T 15 0x918e32664587193337c51ca091f1ce3d4678c92d4929090b591b60c60cb5a0617e32c6ba4638c5b462a6622850438abe544938594b520a1722d49d384628da1410e2af95124e11b2c237cad95724e38cc696a414669c226e3d48191d3145916b11b20e5985f91f48c718b68c54cc81 99 0x800100000018008020040001 74 0x4000800100068034210840100001,T 11 0xae9671d906d674e68d2ac2c48c48c4af618a2ec9d9071a637c8291163db916132a32aa995d19559da9 76 0x140004004018004000000001 124 0x1100001114001a405] (by decide +kernel)
private def s330 := R 7 [T 12 0x8d06925c5585348317929649497156638c33940de6386f83498e27e4d8638c62a4830df2343ac6f9565c829c7114b18c778a90588438a220c5346f28c29c8b26612229a38855152639f60911bc6394b1624b8408910f223a146b294b13f534712accd 86 0x8010010064000800001 96 0x9044001a0040021011,T 10 0x639f5154e08a317a758488d39c127e3c8c139429c599be1b246cba96733e414d7 91 0xa000800803000000801 84 0x1a0040800204001] (by decide +kernel)
private def s331 := R 7 [T 17 0xc1186a19470e32ce1674ed570334e34fc9d8718df4cd5309daae1e64ec6dac6196a996751c2245d44489b6a454cb19575cc5acb195f2ae71a86b689b89ba6619e59c658bd1722d4928799836dc32c618db1e6f78b399766c32c6db1a2ceb1830c5c99a15a38cdb1eeafa8612350d5701be47cad50cdb2661752da2d4b9a8647cf3056a863cccb51d69 100 0x1000000000004004418000001 124 0x104441144001a005,T 10 0x13d65cbf97329e29e9d92315515565cbf94f4bc494cb97349c14f77cd98fe4bd43 94 0x8000100100600800081 99 0x10002108003480a31ee0b] (by decide +kernel)
private def s332 := R 7 [T 11 0x999252121d646c2fcb317632c4942cc5399a1726c8c513d18a494bf11f32dc914c1464445ba6e47c3dd4f11f29e65851865a7a196668f7296fa82cd3723e53c47ca7996d98598eb2e619a3dd4f23e23e53ccb7247f 94 0x8000100100600040001 52 0x80108001084801a405086200800000000001,T 9 0x352348550dd5b42551d1eae889e9a91d16042a8556093a27b51d1ea248f1 28 0x1000004000004004018000201000000000000000001 76 0x1000000010001110001084001a505084100010001] (by decide +kernel)
private def s333 := R 7 [T 13 0x2b46ea864ec58d4b0b912a37432cad13d0b0b125c834af23647d5ac52ca895f1890bb324549391b2b5823d43296545791472865449eb2a538a898115161c5f439d4d5e4ca9322761432e4648993ac738548c927270a4a14d4ecb18b494d50c5954b4241a69b93b0ab94b31c698af50cfb 94 0x40000000000000002000000100100600008001 114 0x1004010040100401084210006901421,T 9 0x2ca1be30c30cb5aca39aae89dadac48468c4aba594b6b020fb25e59c77a9a18e58caf8329ed25d655e459539 86 0x8010010064000800401 108 0x9044001a0040021] (by decide +kernel)
private def s334 := R 7 [T 11 0xb7212b596d0e714f41c5b49d0b72e41cea78a8a8652cc762c2e450cb496d31da714f2d23fa49565088a9e1a2a1adabe8a693928219760c67d8b2c6a78a7ad61dea58888db1c23cd4358429650cc720e1553245f96e718c49752ca0ef53c9dad258537 117 0x400000000000600201801 126 0x10040108420080010006803,T 7 0x2546ecc199a33e6ecc19b64bc272bd95d52c36d67 122 0x408010010065 86 0x241100068010008000001] (by decide +kernel)
private def s335 := R 7 [T 12 0xbe8684f51c2e48ce9a52e43645cb720e16cc674c697d65c634bea862ced2b520c11f64a9ad20a27e63cae8e118ae48b196f27e17a17a44482bea71450cd9ac25bcb1aa61b64155d6a581 76 0x40004004018004000000001 124 0x101100011114001a405,T 11 0x3cc728d31b632c1966288f166cc8b38cb624990db1965c88793f4e432c4790d0cb59cd9 111 0x20400088008030001 125 0x901000d003] (by decide +kernel)
private def s336 := R 7 [T 10 0x1720d23845ecba972d4859d8931eb18d48629723858b1751b68e8444e49721c29c82e47298ad489b9c90df6a4d91d11d12e4395a923abc864ccf95d5f42e57518f5bc5043054f2babd97976479 127 0x2000408800803 71 0x10020000002104003400c0000000000801,T 9 0x5ec3645eca360c3524d8e309b1c65c87295a364db0ad59c22433c618b72b4cd 124 0x4008400401b 126 0x2c952006801] (by decide +kernel)
private def s337 := R 7 [T 13 0x88889664372764ad324748889c12ce3a4424e09671d23e81f432a9e425fd0748df50cb395b1031e636c668e970cdc874a6ef2858ce19b926ea795ad4870474a9e1d29b8728729d2425437341c5222c58e953c62ce0a6e3323a4d490959d85 117 0x8002010000600200801 126 0x400544150140006803,T 12 0x29a838505072668d8ad34c236698ef35c6c8c118929a3045693e0356244289b95a304db0254a311ea689b95a304c3 52 0x4004058004000010000000001 64 0x1000001014001a405001000041041001] (by decide +kernel)
private def s338 := R 7 [T 12 0x2a657c61d57624ca85ec1be70bf61ead18708609a6c6b121116249cb5aaa892869a8e57caa8938e155d710abbf228eec99917b1251befd85ab46182c6b122d6c08c2a72b2832469b125c4ca85eaaa55ca3ad20fb2da32e2b47abf619565c7ab46c48b599d312c08c49ad5a55d 88 0x80000204004019000000001 126 0x2c930006801,T 8 0x1b52fa5848d102a08ce8852c2708335610652c25f4e10cd2054d 60 0x1000000040040180040004000000001 76 0x1000001014001a405000100010101] (by decide +kernel)
private def s339 := R 7 [T 12 0x979611092d216e48cbc9691e46c4309812a229657d9907115a4956921244849569284cd0b09790ad5a4791420a89be3c8610e71be4e9326282bea585f8cb19eaa9510fb1ca55c4dd552a234af21ca37c37d7904a9be395892642a6718df424c1 127 0x200000000800883 88 0x4001104001a005001001041,T 10 0x6c4708e51e24c8729f23525c9990b90878f71bed498a39589062895674d9 127 0x8000000608800803 126 0x44014004040006801] (by decide +kernel)
private def s340 := R 7 [T 12 0x64c4dcd198332651817e8f8cf14c418738cf28d6308f0d6314c319529a13e1eed18c332615b276d98ad96168df90fc47c4ed37139212ef8c09617e4590658518cb09432c3f56c4dd6b276e289db22599230b90b496531c5cb3216931d8b169212b08b49614dd43 112 0xc004010021 109 0x84010002000d0168421,T 8 0xbe887b2e2b47a961141312585750df1c2c8843cd69970dc5847aad655583 88 0x2004004018000000801 109 0x84011862000d202c421] (by decide +kernel)
private def s341 := R 8 [T 16 0x2be644a786090f5e446d7f0c8ae6236bf8c4af21aea18af9bf1835945fc4689baca1a5891895dc52cc370c64c46d7f76463050cc9196758cf1ba35c66c9d8a19d632c8d8fb0845ccbb8a3b06318bc8fb1ae1bb020719b24ccab8618e36b4f79c352c60cfb19646c644a194f4ec8f15f13b2be888afae21d12e43dd1d302c48e155457cdf87d8cb236c1815c34b1259458a760e3196108370f75559b65c2fea68a399641ce7 59 0x80080300000000800000001 69 0x10000100401014010842000d20284210040100401,T 6 0x425750a7212575890a3a124c4334bab12928a79512960ab25eb594f50d61 84 0x400000040044180010000001 88 0x1104001a005000001011] (by decide +kernel)
private def s342 := R 7 [T 13 0x1e61336246259106d8cf6257918114f5e42dcb9112167624c8979425c1099b12c281e6848df30e4cd89109645d50b3b125e599554604c89790d4909604c8bba3225e5d11796841c6a19372cec4aba1ba1432ce555892621b6bc9113240922b5892ea444cd02ce84baa614aeb1260aca29e59d41 74 0x2010110060000000000001 94 0x40001401000690142100001,T 8 0xbc289e908f932c382c69793227657ca75e425ec485c9c259488a4a172618fb 94 0x10000004000100100600008001 74 0x4010042100069014210000000401] (by decide +kernel)
private def s343 := R 7 [T 14 0x668b5186584eb06f97641839cbb1d65f87593627a0fe61c4a8c11992d2d789c98174ca11613326043dc5fad2628cb8f727a9885b8f524a304a6aaa8d85d8d343c1c239d691755045d482ac29182e45a8dd1ee7e4d58a71ea27231429d69704d99c20bf222324c5ad25857b1815b52f 99 0x500008008030000001 109 0x84000942004d2038421,T 9 0x91859cc9274364264ab0992757d0494bcaf6648cf23a9b884ac200d8475ecc916748cf1 98 0x4000000030010040080041 99 0x40008003405a10a401] (by decide +kernel)
private def s344 := R 7 [T 11 0x30c928ad1be1c63165ec14cc3ad25c4a886fb026d8cf8f72ce75aa621e5ec385571be2ae37cb30df38c7584d98d2f25746f9a69d826cd30b71865cceb2a616728c7b8db38d6b 124 0x40084004019 125 0x592b400d003,T 10 0x6297902c4c51826f8bb0dd3ac718ab9b69d816a5ed5d29e594d3067af271833d7936d4b 127 0x18800813 126 0x4004800006801] (by decide +kernel)
private def s345 := R 7 [T 12 0xd130ec58f10c738c3c4be8e355c5e55f1095342eaa0862d852ca6455117560464d7953c504c18939c3306598a78764c92126249d1890b7644b918ec58a79472bebe86058533a644f11ab1931716ad512822da62d5738d6b 117 0x4000002600200801 126 0xc880828006803,T 8 0x5726444909169172424e48a626626c7d94b13946c951893525e4b488915242571 94 0x100100602000803 96 0x1004001a40540738e5] (by decide +kernel)
private def s346 := R 7 [T 11 0x14b1512da385870db57c1895b4bd91a54470aae9d8182468e11369d94d0c79715ad51045ad62ae3dcb552d2f0979825d4a68a68b9a5e55c3ecdf62433c6f9791f61f6cf89796a5ed81069a7630ea994b1f6b886f8fb4e53f 113 0x20000200200c801 126 0x20024938006801,T 13 0x2ba0b18b72be4bc7892a32caeb125c850c538c32bac48c4a62548a18b509bb0a7d98732a9c81b64a8592e42eca90ad1a579 96 0x400000040040580800001 82 0x400004010006d0140100000001] (by decide +kernel)
private def s347 := R 7 [T 10 0x54c4f454c3cc99a8e1c6a1ada1532746e8e55758912325ec882e55329e575810d31091c451c50c5d15328e38b3a07151d891e51222a42e49d1ba172424bd5d569 112 0x40000000000004004418001 100 0x104001104001a005000001,T 11 0xaea8616b2ca5d4e119aaab120f3554555435a429a665555c44cc9388f14f25e48c93b1624649d551f6182a1ac21572fd31 94 0x8000100100600084001 92 0x8001094001a40508420081] (by decide +kernel)
private def s348 := R 7 [T 12 0x2aa47c778a3ace2962fc52d1f04ccc9625671de14d59c52d5527a4eb1624a59c9e89e93a19a47afa18a1326d82fa67563544544a3af665caf99213d4ecbd89eac652ce14dc59cb595f024b525f466a962f2a695527ab08708554a5b1267c52cad324e3 117 0x80000000600201801 99 0x40008003401a008001,T 10 0x8484a8ad3e4c4815a384db25e3dcf9212ce837c678cb1c6ba84a8db1eeae8978db58da90568c13e591 127 0x20000008408800803 126 0x4004004000006801] (by decide +kernel)
private def s349 := R 7 [T 12 0xd68648c15d4b886c8e716eb486b4aeb125d41f48eae25a44904cb025a41ee4cb1a171265bd2ba099634aebca0f717e2dd8d35a9a8608bf1762dda507d85c5ed1717947d3fa574990d2ba8ca2ce60c575e906d8e60c5a70e727c264648a932c3ad4f1433dc9d 98 0x40000000000140010010060000001 102 0x400100000000004000000006801000001,T 8 0x191097b22a68374d4b5a6d56914336ab082b46eb52b28385b50b94957d 114 0x20000441001006001 76 0x41000021084001a405000000000001] (by decide +kernel)
private def s350 := R 7 [T 11 0xdf24a50c8d93909b1c2ce86f8638629eea191b2722c25b4aab9213620a474c51c2ce8a628646c879330b3136d98b69557244ec8d93323ece8fe1b24247089b11b2664dc530d923a3d47087a1c63fb0e32a08d91f234b919a31c5d8bf3852f 64 0x100000000200004004018000200000000001 34 0x10040100421000690142100001004010000000001,T 8 0x1f22f4728638f330c2ac3c831d2514761cdf9926887c8d137c2f509 117 0x800000008010100600200801 126 0x20000404020000006803] (by decide +kernel)
private def s351 := R 7 [T 13 0xe31ee5bc6d9470b10db30d6329e35649c8faa61c60dd1c69199623a1666187b8ef53c65452a66424ad55c52c176c298d2e2ab88f93362458ca79535d4f30999e629e20a2fcfb2665b861c61a4649ccb58458c424ca8b3af291853d5343d390bca964cd07 94 0x401100100600000001 96 0x4200001a0040000005,T 10 0xd31511a6a985babe53d1b15706598a15a668c12cc54c9f15331d2706096627c314699b69b93f 111 0x20008088030001 126 0x4010c10006801] (by decide +kernel)
private def s352 := R 7 [T 11 0x1671df1ea32acb8e3794654b1be20ad91e21453492be22ceef9a21be1b23c4679a229a8492565c59ce318b2fe65cf57045ec7057f0b3142cb87786245b0f739c499661a2478929091ac2ec788e52858b10959da9 117 0x80010004600200801 126 0x100100004100100006803,T 10 0x1b53226a439c928d28ef28649dfb0ef28649e1516c49c50c9384e24e2db8e30e5a57916136a5e55f 94 0x40000000000001002000000300100400800001 104 0x401004010040100020004001a00d00401] (by decide +kernel)
private def s353 := R 7 [T 9 0x1761744c8ad1ad1522ea5a4bc8ba0955e49900d13219d2a44abaa0b921cbc8f56656117913328e4fd9912a56a8215f18e1f4f296d1741531c62e495754ccac23322f2504952b565 82 0x100100602004000001 94 0x400014010006d0140140115,T 8 0x32c348b89690f3196c49121962fd3905acb1957584b714632cb9 94 0x8000100100600800101 99 0x10002108003480a31ee03] (by decide +kernel)
private def s354 := R 6 [T 12 0x63b2a61c18eca9792d429c5aad60e132c6d9322366f81652fd251f65ad2311b57c5ad2f0fb5443125f4b2a46ab85e8e12be306384afa3643c3852f54d39 124 0x80000004004019 126 0x3efb0006801,T 9 0x1ad0dc9ad324cc86d8b735a74a222222f57d32a1d232505 117 0x8000010020600200801 126 0x400444140040006803] (by decide +kernel)
private def s355 := R 7 [T 12 0x3497915729651d090c68fa2745687988f96718e6d8dd424c11420dd54c4f4739254eca3899a5e296494979616644bd691574248913109b1de2dca88c518e7384c4eb33c314af95136c2dc629513749909b9ce2fc1c6ab9613041c6ab9612dc3746684ccdb246778e34bcd9 94 0x40000000100110600000001 88 0x4001104001a005001001001,T 7 0x27ab88a1aa628e54d330e120a4455d1892222b42ec6eac2a08569110dd5854f 62 0x400000010010060010000000400001 76 0x1000001014041a407000100210081] (by decide +kernel)
private def s356 := R 7 [T 12 0x16105fb12665252241841843490a234286b092220466498989224425690b7364bd0848d95d42968490a1914252528429e286c89711912e24287105b96f2aea1ac2848669910b71ae44b125a4a5 112 0x40000004004418001 84 0x1104001a0050000010111,T 8 0x3bd751757243926cd851815d47f0d49c9366c28dab025d4691611311c6325690c96059d 127 0x800000000000004200080080b 124 0x4004100100004104005a005] (by decide +kernel)
private def s357 := R 7 [T 12 0x1710b09522cec29711a41e657ca92e22e847853d7b2e2664bb27e12e6d82ccf310e4f84782fd533ccb895f30c1ec4e49291e28c5c42fc5d94f594ad33c1765a85994325c1ec28d1b176418bf14f14f46c8f9431614ccfb2dc81 102 0x401001006020001 58 0x1401000691140140005001001001,T 6 0xe31143682c87188a2ca4746d61438cc29996b4634d69c114f66481 112 0x8000000c004010021 94 0x40008001000680342108421] (by decide +kernel)
private def s358 := R 7 [T 13 0x2dc5d8c12aa3ec6f8548548d21521ca0a0793bc4cca78c33cc36c639d60f26f94a0c16941862dc878bf13e6c8c162462453db535abc82ece88d216ed09896045046991d1cab491a13f5dcc596329e1ad33abc8a7aea5851b07d8bb3bc7596e1d636cad16918e554b397f2864dc7d94f37c81 98 0x140010010060000011 126 0x6801,T 7 0x56c49b2615b68cc99462f65a44189314d28d7306709728cc3 107 0x4180080210005 113 0x100000d456111] (by decide +kernel)
private def s359 := R 7 [T 13 0x314608cb23a5449b884a8e5ac132bc89ea4a1ba38d4114d4245ed6b50c2aeb696529a6a4c8868cc6a9abc8be965504505694ec132bc870a4a61c544b0ad68d8b6965322544b09870c11a6324829655e427aa190750450d0952c38c5691f21e27a9b86e9414ecfb 84 0x800000040040180002000001 94 0x10000100401004010040108421000690142100001,T 10 0x11132260cbf0d3182182384b117eba82d48f8c116e5ecb10f22365face2360c71fc348d750cf7 124 0x100004080004004019 126 0x4150044510006801] (by decide +kernel)
private def s360 := R 7 [T 13 0xa11620ea1424283a8ab1c23899201f85157c558753241c649c9d384890c91e213a3c4dd2640ab1fc9399239c679050999bb3e25f94f1c6584e11642aa46ca882ec4fabe2ac7f17d0fe155430a0abe60d273247389199e4142d45849d1611c6529053846d 99 0x200000100000018008020040001 64 0x40100020004001a00d084210040000401,T 7 0x16b54ca58a59a61b639c6e8e14cc2947094d20a7183146c8e7444fb 84 0x10000008840040180000000001 74 0x40100069014210000100001] (by decide +kernel)
private def s361 := R 7 [T 13 0x1532d648c8d86591b2a45d4a990d30a0e363ca395329ae084d8e3196d98a6b2e708869551ae21a35dcf17d28e535c10cb236d988db2e778a99732362e69dada1bf36a65cbd29a3842d4ab0a99732ed3b23632c58ceb5ec18e37ceb0df32c918a996738d43 124 0x10008000c004019 126 0x4000044510006801,T 11 0x6e9711370a1b9a568a19c6614b0b12143624645812e2585a914d28e4dc35d435a44dc8f86ba86848a79370b28950d2ef8d750d79 94 0x800000000100100620000001 88 0x8021084001a445084200883] (by decide +kernel)
private def s362 := R 7 [T 13 0x13a0c424b6223ea88c11e22361f67988fa5e41d991070e113320e2fb7e2462d4539411f6b395119a2663ec534248652c23c5f90e71ba0c8708dd0e4414888a51c2ecb520e146c5852f2223cc83b320c592717c3a8cd584b693d6e4a9 99 0x2000040008008030000001 76 0x1000001084001a405084301000001,T 10 0x29615f2ae32c64982624baaaa2be4ed5d16b2be13e69d8f27e5ecae8bb94b59d4d 122 0x40000008010010065 86 0x400645500068010008000001] (by decide +kernel)
private def s363 := R 7 [T 12 0x692f20a220c4b8518c72fc5aa120014cc3f8b5099a9a12a56af20ad2042cad23c82c8a595120c3629293d33a7d8b504fc9b91d2d43112a1659916726e1533ed254244ccaf8bb1e64f42cad24484cca08a720c2b4971612aa4f49b9f62d4d9 82 0x40000000100100602000100001 80 0x1004001a44500500014011,T 9 0x2ce4f427446b2a2aa59cca8aa27658c4458b0a93c21862ecc11e2d48b395527ac08d22ce50caaa3a13d2544946590a2b4f5 100 0x10000000001000004000004004018000201 76 0x1110001084001a505084100010001] (by decide +kernel)
private def s364 := R 7 [T 11 0xc50b6c68ca99f362634910618d154459d4d1d31872f2c59a316c29c6d16527a534915ec594bb96715129ab79460bc9a22fd7b0e118b30abdaa65540b717ce59e75bc384618d15ecb18c59552f2bbaa22f21bea993d57d69 109 0x1460020180001 117 0x100000d44611,T 8 0xc13cc7d96e14f46c7d99e2363045445aa8669853d1b2fc2e254499162324cb 84 0x2000040440180004000001 94 0x421000690142108021] (by decide +kernel)
private def s365 := R 7 [T 9 0x9c8adb0a2dab88b69435ecb385ad0316d4fc5b57b2ce1462b6c28a1af659d7d27414a728b28c93a47a89e8931465ccf70649ee3d4294e51d2cc8818f729643d7d2ac5f4cc85b8a1af62968193f3dc66428d7d3d45f417652d7d20c5f90f394b9 109 0x1060020480001 113 0x4000d006011,T 7 0x2c6a885d4f31632e697907272a785bd331733065bd4f17357d4d 127 0x2000000008810803 126 0x24004820006801] (by decide +kernel)
private def s366 := R 7 [T 14 0x27e2a64fc7f08da4a5047d8a18fb1fc30c7d922bd8a097114154c3ed3f0718c5236b590711b49417ed29855047daf629a4f4a09251f6ea9460e3286a09251f6ab8a99431f68782954d28229a505710ea9c93c2be8f0b3a5b5531a92829f8b68f561533 84 0x10000000000100000040040180040000001 76 0x10101010001014001a405000100010001,T 11 0x4247e43888d0aacb89e93b624d30711812345e58957c7e43647191a1c42a8c89752964f58950c39c71a4e1ba58551 69 0x400000000000200200c00000002000021 89 0x21004010842000d202842100401] (by decide +kernel)
private def s367 := R 7 [T 11 0xc5b065184a8a35d43845a9ee36c4fd2f04aaea28c30c659ee36c97b9e18328c21c51aea16a57cf71b62a697bf636e2aa594afb322fe4dc93af6183594a695f4fc4bc6daa6dc8af8c194610e28d750bd16a7b8db1534bde5 77 0x100200200c801000000001 126 0x2c110006801,T 7 0x7d1f620e98868d3b21eb38cb9910cb1cec29670f35cd1f08d12a1922e42accb18e5685197331543 108 0x40010040040180003 114 0x404004210006941421] (by decide +kernel)
private def s368 := R 7 [T 14 0x1561565d8b717e5484f8ab16e5c811a5f43eb7a2be54c911531221f5a91712be5f5312ec3eca198e1224c4bf0cf2e49514104a2e2f29dd1dd41a7147515d0b92548d15d654ad0e89a932a3e8a585baa650d3109f2e4b5 108 0x40050180801 82 0x1001401001690140140115001,T 9 0x4c91a2acb917a2962e47390531c2ae574a0a362369997e0a5152a084eaba1522852532c2e4c5 87 0x8008030102000001 90 0x4010006941401041041] (by decide +kernel)
private def s369 := R 7 [T 13 0x6245c9090b14e44249c8648992124e48b109272ea871af61927542e48b2f62c89c862c284c9051ea1ea4e45c84d8f5264849be1926e8849ce1927192a0cb2c26f8d32221ce8282c5892643a20b4be9c639c6e9921322c5095c431216284b062fc624b0aea4155d 96 0x2000040040180000001 84 0x1084001a4050842008401,T 8 0x6b8e70a91de719821ce1466598a13e3bc549b21b2196718619de6682b55702d46ce5 127 0x200002000800803 88 0x824904005a045000001041] (by decide +kernel)
private def s370 := R 8 [T 15 0x1371c227a4ec5bcd31372dc70b121552fc4948da9e4f4838e357c1c643ca90f32dc4ecd31c2cb89da4e1d52d4d88eb21ea8830c838cb9797d50595619ed98c11aea189b8e11b52fe181734ecb1655452d7957c4dc8fb1226e2c69db2e27643c9baa220e38d270c321e2e4568e31aea1bbe14b2766987d96e38446ca795514b5e55f1d31063ec71b2e1c643c9baa21c6385270e31aea18ee13b27ac489b8b5b2e624d31892f2af9270bf1ae7086e8d750da3 69 0x400000000000200200c00000002000001 74 0x1080200842100069014210802008001,T 8 0xc48d91524e4614cc85a9b229e9c8a91c48389c8999722a4a3 94 0x100900602000101 71 0x2008003480a0080042100001] (by decide +kernel)
private def s371 := R 7 [T 14 0xbb86657b5ada1089152c49810f49b1212528698cb17e8288485498918923c5c4797bc5d857c69a12cbbaa212da8b586fc1e171104d485db162d65c46f042ed8149cd2124487d9ae3d26c48494702834c4a8d21524085d162f2b3a15f31218638cc4c0a7648f1092ec37ca7b2e1d15ecb4ad660585 102 0x4004001011006000001 126 0x10410006801,T 10 0x62883a8e594385612bea18a3a7622222c35ca71321ae38c5d90750464d8713b3ec848be9655e54b 84 0x1000000800000040040180002000001 94 0x10040108421000690142100001] (by decide +kernel)
private def s372 := R 7 [T 13 0x254a58db17e2962fc451692ba468a193ebb9471312d2575530a71322d52f0b49f629cae8a194b2aa978615612d230a4f55d2aaa988499557c555476241235749c9fd36a3e8b093115d2724c6150d76d49513125e48caf87195f246b38afb322724c5534f4095724d98a58f11ce55c638e361d5313d57c919476157d 94 0x100100602004001 96 0x104005004005a4050050045,T 10 0x2ec739052ce6a4690bf09930c91075132ca82b4993d4674e68f5161254a5 84 0x500040040180040000001 80 0x1a00400000554001] (by decide +kernel)
private def s373 := R 7 [T 12 0xa5244508184ad0bd97130c6394a29a628598c316e3145944695a294910b317635a234b29560b3334628c71764f84094a1ee5b9420ba1363a20b44d0ca3148d03abea2a2be846aca3e8b28cf16e27ca114d0ca6d4ad18f27e59ca530469 114 0x4000000001001406001 60 0x1014001a4050001000400010001,T 9 0x2fa0838d239cbd2fa31239d054ec88841d4b0c117a445330e74ec27c6a4c350d4d 76 0x10004000004004018000200000001 108 0x100001084001a5050841] (by decide +kernel)
private def s374 := R 7 [T 18 0xb0b1224a5e57b12554cb3817e2dcaf8b9624d0a124e5c10288215e42f25dcb98c316e2fc5684fb6a2e630c5b8bf5550915325e5c8896249cbaa1894245cb5a0e70e446caa8f514438c6d9721c62ce2fcb79812f2584db18e8483ed8935a2f2f49b25281f630c999b633cb90b929505 74 0x100010010060200000400001 76 0x104401004001b405004000040101,T 10 0xa18e11fc9785d8f326ec386c8a930c2a4989392a25a5251693ec9984d9731814f509 94 0x400000000000008000100100600008001 114 0x40100401004210006901421] (by decide +kernel)
private def s375 := R 7 [T 13 0x4e4e51b22ea668a897a0bd55cbf9370c35ac7d94f2661323eca79330f5b30e688e184648e3143236d987290d1de364668bd7243645e8cd7d47f0b114a14a6c814c3f98621c3647519e6686c8cb17e30cc96741f659d1b1be32d87 124 0x40000000210004004019 96 0x100804904005a0040000001,T 15 0x1c209e89eb4603218a414397044f5671f44889e8d25e89b8f517a8e8fc9c2c48d097d23a3853114d58437541 84 0x100000000040000040040180002000001 60 0x10001110001084001a5050841010100010001] (by decide +kernel)
private def s376 := R 7 [T 15 0x12f23a305e510f1d6c6897b463741a6a192358457d4b15320e182334b19572a2474a58dd50c9192f22c2c2a68a5afa5945846e8b2a96ea84186d20e57c8ebd20b2634428b2a96e08be91d6647d15f21e48c3054320e4bc6f0b193d2f65450f14d4ec1d6b5a864bca7 94 0x2002000100100600080001 90 0x1004210006901c21080201,T 8 0xf7296698c90678fa82833cbb0d32cc5c91a1a64e8284c916e24a4249996629ccd 52 0x200004004018001000000100000001 94 0x421200690142318021] (by decide +kernel)
private def s377 := R 7 [T 12 0xa08a59635445a418eca8e297d37c6543d57d5e418ebe9a2a88316bbaa22ee778bb98b57c70a820f331c71a72ad852d6d2d2928714d697d2225049cab62faab8a08c5ad26255f04a9a24ec91aa258d3d 117 0x20000000000600200881 126 0x20084201a003000680b,T 8 0x1463024aaea1972fe5b8e11de97826c779826d94b 113 0x20001200200c801 126 0x20024930006801] (by decide +kernel)
private def s378 := R 7 [T 11 0x1ee23662cbf0bb9474cc2ca535474ecfb037cb317e9d91b59c2ce8d8a99334941f6a39e62de6cce09970f752c999475351f0588c923ab582a64c8a92f4588738f53252505196b54c2fcb5a96555110444408fa4747a9b21822ecc91a91ea4ca9a09995a314c937d37 105 0x80000000200200c00011 112 0x11084001a485085,T 13 0x28235c5d95519e235792e25d4f508b14359ca519d0ad33a208469ea15a674a56541762fc8b16e6fd81 100 0x50004004018100001 98 0x68010000011] (by decide +kernel)
private def s379 := R 7 [T 10 0x30c2a450d0914e30c4153336c27e36c71ac612738d53083b765ec54d8b4ccbb1791792d412e6d8d342467cc5a6611261a9616a1654e5252668d8aa93d1462ae5545ca362e2112b294d494fb 71 0x80080301000080800001 91 0x2008003480a00800421,T 9 0x6d624584585991252bac49b92a41429294f4e45c81fcb892f2ecc90ab19228509 94 0x20100100600040081 113 0x802000d203847] (by decide +kernel)
private def s380 := R 7 [T 11 0x52ca99730a9ae662c718d74941c65cca708194e265790bf1ae928718af9ae998ab97337d550cb1555cc718929ae9e818a4d8e31967b8bf1be0974ccd756c1bea98a0a1a1533dc538d75ed43 109 0x1060020081001 117 0xd44601,T 9 0x2f234830c5f8d95e4aab423425e4aa9752045d5411df14e5dd71 80 0x5000400401808000400001 84 0x1a0040000205001] (by decide +kernel)
private def s381 := R 7 [T 10 0x2ec5b8ef19e2c23d4939890b724eb2962272132b29892f42a2ad87499927231eb4a9e29eb09554440e91bc30a9e14b2cc2e4e930c5acaf95724631c659324cd050b58b1a9e345391392a2584b90889a2b48b5925624e1 114 0x100000000003001004009 124 0x108020104001a02d,T 9 0x16746c8794354c5ec778e151c36ad49915341ae7797b4bc175684d8b6a4955f 124 0x40000080104004019 126 0x44140044510006801] (by decide +kernel)
private def s382 := R 7 [T 13 0x1a924a28e2ecaba624e432e70d4314352d795942c61ae33c658c71863ed6550d691912f2594be8928dd65551057ce71092ed4b0848cb1c23148db2ea1ac219f5e425ebca4a2d22debca8612f23c295d90bf1c234c758f165c4dcbb13739d615342866c4c389ca4a3ec67d336246e58d08f90f276b2af264555 94 0x100000000000000000000100100600008001 114 0x4010040100421084210006901421,T 7 0xb99432667584fcf30b0a9a9997624a30c539b61792d42ed0929e4cd4b 94 0x100102602000101 71 0x2008007480a0080042100001] (by decide +kernel)
private def s383 := R 7 [T 11 0x2c87136406a1ca7a9550fa468aa94a0ea0ca584a50d2568f21612cc7187a94119d294bf05d9061e45f95a4082fc618bd0d69b27849cbe26c5890bdb627c5691e50fa1f23959d15a3d5710f560489 102 0x14001001006020001 80 0x1a00400002050011,T 11 0x152c48c524e3842866c88e932e88b48b92121c2f3884ba24e84f56914360447ca1b1227ab88a5a62648a1a6e0828eb55d3b06baae5bd435e438cba9910609115d450d8325434cbf14352d4d 79 0x400000000000000800803000000008001 89 0x401004010842000d202842100401] (by decide +kernel)
private def s384 := R 7 [T 11 0xa938c2d69b90f2366d86d9be6086d89e8bb35a778a93641b28d8878b75846f9ca16b304798cb17537cc50b71b6394388629092b4608388c115ace8388c115ac484dcef1be62438d7b24eba86256d1b167467575584cd 127 0x200042000800803 88 0x804904005a045000001041,T 11 0x16d2347a9c2368bd2a2182b085f5d114d2fad88711434442e4709952daa89410a18a184517aca9052fa535810658c518643c5db6272541764c9 76 0x4000004004018000200000001 108 0x1010101100001084001a5050841] (by decide +kernel)
private def s385 := R 7 [T 14 0x1070db444978b70529312da4ec2ec6e852f48375e9114535cd1436547a4229cd3164ec2ed31137286caad61432dc838b0a222b55d189222534569615043b242911032bca7347aa9a25eb08ad53c8b 84 0x1000000040040180040000001 55 0x2000002028083480e00020042010200081,T 9 0xf75ccbc883a6214d52c878739534ec5cd3355414d41d4b1734cd610abae6296b095547c13b2ece718d32e24aa389791d5e4eb0b5aa67b8f51573ed37 98 0x84000000010010060000801 105 0x20408842000d20284281] (by decide +kernel)
private def s386 := R 7 [T 14 0x19a444c09550cf20a3345a95f1955e4544aa85a9271ae374a1ad2da98e2aa644d48635793224f4aaba21515e4c0b4e1555a4a8b6a718a08cb1ba4ccaa93d13d282ef89e94169c4f5c31552a2da9e2189554da9913528d8494b7146212568425a9265370b4b6a714de8b1b1a212c88b293d60400e1b49ca12505a916b14d634de9655e561 94 0x40000000000000002000000300100400800001 104 0x401004010044100020004001a00d00401,T 7 0xa115a728528578c73d42dcaeada64834d531a917eae95f2f4152284e51532be51ca50a92f4e1 124 0x1000000404404019 126 0x4010006c01] (by decide +kernel)
private def s387 := R 7 [T 13 0x163266b095527a27652c99b8e2aa4f5bb099ac24f5d3088aaa26658d612624f5970bd9332d658d610cf55498b4615d6a452cb5a0e105285009d519749455da926c448574b52662ca625095849ea8616127a848425612aa4f4b55cc23ab593b06599a3dd4d0ca8cf50cd29975954f 94 0x20100100608002001 110 0x4010006901c63d,T 8 0x2fe60d6b5b460cafaba2ba11a28cbf9ab5ac5dc8d9f6c498d 127 0x6400808803 102 0x4010410006811000001] (by decide +kernel)
private def s388 := R 7 [T 13 0x29cbb05b95a33c53cb934c5f8518b71d90990c60dd9708320e47d6b14a2ecad09929e62826447c3765c2d44c8c6554bf055883146b58a51762222dd5529ceb0af10912a2b45c9a62ec304cf1112fcfb 94 0x2000000100100600004001 99 0x2108003480a11ed01,T 10 0x708b195b544af9431872f24c82f4a3aa2554b5155494099655510d91de33d5f2866896b 117 0x4000004600200881 113 0x80010002000d006001] (by decide +kernel)
private def s389 := R 7 [T 12 0x6d8738a1156658cf055a5e4f45198e15f28e50533133296979272fc1672a4db1ae25e49cbf19e46823e3ad53296658f31670971569f91f36c2dd330db196a197a0bd36c638978a1a9a6593a08d142a98a1a82286a38615692da5842fd714bcc5 112 0x4004118081 90 0x4010006901401001041,T 8 0x498a31668d824c5991218e5486b8b31465c9f62ee112b08c73ac1129984cc893ecbb 91 0x800803010000809 96 0x1004001a4050040021] (by decide +kernel)
private def s390 := R 7 [T 12 0xdc9a50722a40a75ec9f9536e4d4b0218e2ec8286917b0a215f16ebd8d2f482dd7b6e56900a4ca89a2b44a8f550c0a40f4deb9a1856109fb926b4c8aaa59d890a998637d51 82 0x1000100100600100000401 76 0x1000001114001a405001000041001,T 9 0x1511b92d2424c51973121ca478a1163315af08f142315c10e79c224aa895f0853aecb8628c71e24258962c704779512be62567 117 0x20080010004600200801 126 0x100000004100100006803] (by decide +kernel)
private def s391 := R 7 [T 11 0xba2e46785b8528e21759d0da9951c42dc6386a1758912f1e638d251951e638cad0c796737c334e117327a26cdb12538d7d0e333a1c23882dc9893a2545d11f16a374990b58db2ce6f8e32b55d0b486d8bad88798e11c6928798e32b565 100 0x3004004418000001 124 0x1004001a005,T 9 0x2ca58d812ea1de31458cb51861de57c629a2d181a2c0aca59db10af9f214a708b19852ea88a9e1c2314196c58f56256b 117 0x30008600200801 126 0x444040000006803] (by decide +kernel)
private def s392 := R 7 [T 11 0xdd93d69c2dac1bea272ee8ea13213f60c4cb627649c91a132528ae97a0a5394294d91c90cf27e4346910d27e3f8d72f417e39477b02614ba982e281743066091a10e264a55b4834e28bd61414a608c90a5334334bd5d5b9 124 0x18004004019 126 0x10000400402010410016801,T 11 0x37e342d885a8d917a6898724a5ac1f2614df17b16a33c719553458116b47438467a123e2214384b918b62595 117 0x4000008010004600200801 126 0x424020800006803] (by decide +kernel)
private def s393 := R 7 [T 12 0x59c92869d672a6a784bce120a0ab1aea7a8229e28e4447a8b759cafa624f5750a994b16738452ca9a0a2ce33c5ba3ac4939322b6853cafa82475790bc9752724454b2be2f2222ef9b30b74bc2dc879561ba6ba86272445370f128e54d2511153d65 84 0x1000000000008040040180000000001 74 0x4050040100069014210000100001,T 9 0x2fe61cb383655527a2d2b3a8e1b2ab88d94d0dd55c3646eaa68f8a9a1e2ce173555472a24f527 99 0x2000000008008034000001 109 0x1843010d2028421] (by decide +kernel)
private def s394 := R 7 [T 10 0x3ec2d25751b0eb58c36d531913065d46d9f6a385ad2f1634e5510c115d46c9787a9735ac19239d5d0f5165614b9ad62c67db121834bcaf9655e4a88b595f185624be9654e54b 124 0x400000004084019 126 0x20124930006801,T 13 0x1671f45289191131211629c61aca534811850ad594be89db12534a90374638a70fabd93f2cee882d2fa584c109287224a4c469102444a1 94 0x400000004100100600100001 76 0x1004001a405000000010001] (by decide +kernel)
private def s395 := R 7 [T 10 0x53d6f0fb29eb38d48e329eb18ceabe382644182e09cd33a095364708619092f5a954c54c6454f59c674655c157c38c7054f0e117ad486c99f2f63ad9758d75 127 0x428800803 126 0x44114004000006801,T 12 0xbb1824f4709333642d6a1a121653926a4b919229a84b022ca9882ec7f17e61c978849ee32c424e10fb30eb2ad20e14dcb389290950d3908d8bb60551 94 0x10000000000000000000008000100100600008001 114 0x4010040100401004210006901421] (by decide +kernel)
private def s396 := R 7 [T 10 0x53c9c8a698d584e685ec9f86cacea688d8b71beb08de8bdbfa795392542ca5f5612723e837c5ba9a4e4b09ea161634b28938cd2d2ca8b48691723649caf61decc93f05fc0207ac486f8c7594a699559cad 82 0x400000040100100600100000001 76 0x100001004001b405000000040001,T 11 0x50c9e8b38b3a7a2ce98aea13d15aa19391963cd69035c73b5a614d2a4a1e67d9870d2ae6b5aa20cb2e555 94 0x40000000200100110600000001 100 0x104001124801a005001001] (by decide +kernel)
private def s397 := R 7 [T 11 0x17243d8932a5e850d61414674c39c2312545471812a21b320e304c397a385894ec39cd08a1afa28659d892a226e50d8153450c2ec3b0a90a912aed8ce9c983c6f0a1b662f6ce9c928c2b46e9e22a22f65459d061a86d99875cd41 76 0x10000000004000004004018000200000001 108 0x1100001084001a5050841,T 7 0x1852e6282b38a08e699d575431712ca5453114b16b50d6d15125e30d3d 84 0x10000000000040040580040000001 76 0x1010005014001a405001100050041] (by decide +kernel)
private def s398 := R 7 [T 12 0x46d730f547c2c6538dd41c294d70a08c3324b30d72ae4ec878b9a66718624ec9925e4848d90c71b22e86f9892ee1922947b1ce1331745a4848e658b4e0d95ccaa9612f2bd843cc91373346e8bd3dc3b2664c90a59921e5792d21be848d959471 109 0x80400000200200c0001 77 0x8842000d202842810200081,T 11 0xb19675ec510de2aca33c41324cc8513a28ceb1111111f441cc31f64244c93334c32269c472ca4e4af 92 0x400401808020005 96 0x1004001a4054051845] (by decide +kernel)
private def s399 := R 7 [T 13 0xf50c70ad30ce50ef33c4fc9c8424ef1e23cc8d13a2b47a9a62ae54c2ed331f6738a19c60bb3643ecdf1ca1f62dce713f24650ce32542d6918e32861a68d8739ad23a624a994323616e34cfb14321e719461792647c87db121a64d5712542647c9711e567 96 0x500040040180000001 95 0x800000000003400800040a9,T 6 0x53ca186eace29e50c2556753433459cb95842e525 58 0x400000040100100600100000000000001 76 0x1004001b445000000040041] (by decide +kernel)
private def s400 := R 7 [T 13 0x3747a85b90737c2deaa9570e35744dd6b0c69ba2aa33c6e8c918a758449be38c950dd1be58b061832d6658e30c9156758fb0ad1ba13e2cc638a93242b4c50b72f4374719825183e4598a9324628719823c8758e325431a6e8d72c567 127 0x2400808803 102 0x4018410006811000081,T 8 0xdb17e29c650ea09b1663491a07223428653dd1171194da8d256895 96 0x100000000040040580040001 76 0x1004001b405000000050051] (by decide +kernel)
private def s401 := R 7 [T 13 0x133262174978cd09d16431c3349d2fa188315330b215f18646caa8fb1e24c533254795e44fc8394718e30c48cfb071aa61cea6a661233ec28e41d9d1475b53362424646d251233ec4dc5356120e99b720f330c7d8518fb4cd792a417e57c5d99e17e66812e4a8fe097254a30bf0b22a458c619612553336c5342d55338d09 96 0x10000000040040180800001 76 0x1004001b445004100040001,T 9 0xbe8b2254a513a30453425454881294c51413741362fc9ea5e352738aa93d30c25ed49791a4bd 76 0x1000100004004018000200000001 112 0x1084001a405085] (by decide +kernel)
private def s402 := R 7 [T 14 0x30c67b52735890d3b3268459dbd0469056646a4b1b12da8c4a9a16b0f55fcb7b1e14a38417236c69a863ec7d0fb7f436c708fb6f57b27e0d350c7daced2858d890a518a2e470b322e65eda963561 76 0x1004004018004000000001 124 0x45100411004001a405,T 7 0x16f2cea6898aea1670dd5ccbbb12aa8aa8c4943535790651723c565 127 0x100800803 54 0x40100401004010006901421080210840100401] (by decide +kernel)
private def s403 := R 7 [T 14 0x2ce57cb187041321a4c51092f47c8e16a4ceaa61a953d67099b8267472cdcb52b183e5c133aafaea1b10e142459cfb54c5d4b3ac6266af83e46e8cda12d89110f74e460d7553d6d 127 0x20000000408800803 126 0x4015014000006801,T 10 0x3642aa494c11e2bd88889193d1e6495892f65488294d34c335271673520b15549b85d94120acb9a926c17649d670a529a92ae6614c5 74 0x4000002010010068000000000001 94 0x401000690142100001] (by decide +kernel)
private def s404 := R 7 [T 17 0x266839430ba1852865ac83ba27b4b897d20a6082aab59822ba4c4879332a24145b8a350c57499a0ec4818257ca58c318eab8d319120aa19075945758909daae41d712b45c4bea4a0638c517639c619c96f4529a93020e8a9e5ddbd14a605912ce5187444095aa58409ee0e33aa6f5253354d 52 0x10000000004004018004000040000000001 76 0x1014001a405000000010001,T 9 0xb385fda95941de56cb3b16312b18f561413236ce10992f595074aca6556d 117 0x18000620200801 126 0x444000000006803] (by decide +kernel)
private def s405 := R 7 [T 12 0xaa93d2845ac9b18a26620c8385591e156568c50ef8c166cbd96b26d4313d32e2c658464ae6182a19961053244c9312c229a59579272a7826c62a0e12526c628b350c50ccb36c27a4d8c508f1061162dc9b18aa184d8c553cd9 94 0x20100100608000001 107 0x2008003480e31e9,T 10 0x34c7591b12f1b6a992318123a5b49d96626654d1f06da6677836d331252d64cd2335c266a393f2a64ecfb 77 0x4000000020000200200c800000000001 68 0x4020800924c001a00440200008000001] (by decide +kernel)
private def s406 := R 7 [T 10 0xcd0b396d41ca199d0b74e43354d2a40a41710e44c48d30c4c4b699e072668f20fa25429ab88951744088d2a43345d8c70cf17629e50cb898654828cc31763343357b2ce5c4791a4ad 114 0x4000000001001016001 76 0x1004001b405000000150051,T 11 0x2044ca9a6d91d2224141232362fd4d36c8e91120aea8236a69b6474889056b429a6d91d222415c1 74 0x30010040280000000001 94 0x4010842008001000680b40100401] (by decide +kernel)
private def s407 := R 7 [T 15 0x9b8e713b3145c46156914b5e45558157c4f49d838d4b2c64ecb79a62766289d96e2aa4f55f6241c65487196e3144f43dd4f1891629d9a6cb847c71a960696253b49c3aa5a9b113767c2e4eb21ea882acbf26e2366b835c8d2ca39ce338438c534b29462f21c2d6879bb2146cb91e1c635c2c49e84223d811895540e31fc6bb32197734aa961322c49095ad43 94 0x200000000000100100600000001 39 0x4010042108003480a108401004010040100401,T 7 0x176348450df16d30c66a0a29a46850c7f0e20ba2549b11a588334492fa584bd 96 0x10000000000040040180040001 76 0x1010001014001a405000100010101] (by decide +kernel)
private def s408 := R 7 [T 10 0x16f6e45bda107ab7268585167061b5aaf96f664c881c28d90f1b938a6554354c50c8da8e1d638d2f0cca361d6a190f57d7503045e8c31c2e09a95d41c2e09a96342eabd8ef6454d 124 0x80104004019 126 0x54140044510006801,T 10 0x57d3d272be827a64905624beaa22ce4f49caea14a4448e9055840c5295895542ecaa96124a6a565 74 0x400000000800010010060000800000001 84 0x40100401084001a4050840000401] (by decide +kernel)
private def s409 := R 7 [T 9 0x41c5acb98baaf6798618f51e63dc31c6d9bea18b98ae8df186a19d62c62aeba8a8ad61516b4cd8c35a460c69ace8d86d8236a19b62fdad33e17b6c4c4b0610d50c5485090f26c334d35d533 100 0x40000000010004004018000001 124 0x100824104025a045,T 8 0x9985ccd35acc11572d66589393f266798938d32a28d8548659a63bd07 94 0x40000600100100600000001 100 0x804104005a045000001] (by decide +kernel)
private def s410 := R 7 [T 12 0xcf1962662cc508cb32429c6599a156162598a10530d22acc719e334659c219a304638cf3943ac7d8979966f8658a112a6c82c4fb0bd11a27e52996266558979674ecd7 124 0x80000000002004004019 50 0x8000241100068011008800001008040001,T 13 0xe123a26e16430c929091e22ddf917d6ac445c51ea63882870912266c68a324a598828b291d384889de23a384db 117 0x20000810000600200801 94 0x40000001000680300100401] (by decide +kernel)
private def s411 := R 7 [T 10 0xa994b2764c51109886930c5fa0a0ab10e384c71951811a41a40cada4c42be47c739ae709a60d34947d97e0a22fa2ba2ed65222558b0a0a619620ab94730c8d06b54330d051651255c4585052c413d4946f9332cc538bf384cd 114 0x400000000001001006001 76 0x1010001014001a405000100150141,T 10 0xc2981195342c584157518ae084ccb718acb844482b161a162dcf0d0aea315c132e77839c5d92518e4246e98a342c5af6316342e08919116d55f 117 0x1000000008014000600200801 126 0x10000000000404000800006803] (by decide +kernel)
private def s412 := R 7 [T 14 0x2ca5d4a78c58c556c324748f950c316af9632ca1c9372648f91d21c284ab610965c0c353c7b8e157c4257b56cba9654dc65cad9752caa1b821c12b64dc60cd0a86ba8384b90cab29636a40d157cbdab658d9d 117 0x8000012000600200801 126 0x400444140140006803,T 10 0xc48728db13724e4fca1b1203d6ccc3971664990a19b614336db9153286c48b8b3254834c728db26454af21967243498715635cb9 94 0x400001100100680000001 108 0x1002001a0040005] (by decide +kernel)
private def s413 := R 7 [T 15 0x53c2ccc31331c6266b096e05298130c638d32642c47b96e18e2c223c5e4a58e31f22dc9194a604c31a656a860b19863ecbca461811816c4ca9863ecbca869c8a193341c2ec7b93920e1ee3ec6da864ccdf 114 0x4011001006001 94 0x1000000680100000015,T 8 0x60866bba3ea3ba7d4750c121e6148d15f295b90c1a76372664d8abe1c697b2a25e57d7d 124 0x400080104004019 126 0x44040044510006801] (by decide +kernel)
private def s414 := R 7 [T 13 0x48cafb5ac482a8bdabe48c2c53b654c90c91331c63ec6b8b51622283d4991ae3245885f8f513a2545a85a1322c4456b4212265c5071382545ad1d4143624a893215a264549922c5955040ea115c501508ad6864b2a88810298869212649111992c565 110 0x10010060001 94 0x8421000690142148021,T 10 0xe12ea1f20deb12a89922ea70ac61816ac6059333e0e15449eac64eca1abe1f236c385630d58e33847ca76b48af94316e39c604c913938565 117 0x2000000000000004600201801 126 0x40008420080010006803] (by decide +kernel)
private def s415 := R 7 [T 10 0x9992f15d41c19aa995d147385255c4495511072864bc3884695a2fa5c52550424a53c494a78b61fd7b14b0c367c46c7394b75430ca7af65189da1e296c6854cafae25043855d4cd11 84 0x1000000000000040040180040000001 76 0x101011001014001a405000100010001,T 15 0x53c0b52ea32467a862fc79a9eb683cd4f5a460cc794756c53d5f0599431e6ad8a3ada55cafb16079a9eb485a4828cd16e3254f5acafb6a12527a918f32b650da7 99 0x40000000018008022040001 126 0x1042008003000e80b] (by decide +kernel)
private def s416 := R 7 [T 14 0x6e470898ae20b31f69b92518119aaa943262c484f4222415d335e9b8aea86199384304cd555890aeaaa4f453cb589eabaa1b0208f316928afa7a16f1ee4446e8bf164538c12baaaae218b28692aa22964149e8bf4c4c9 94 0x8000100100600080001 84 0x18001094001a4050843008101,T 11 0x13f32a5e4a72d653ca09090f311f3ac918fe1e648c37d1b2342f25ac84b023126056f2c618e35c5e9075a543 102 0x2014001001006000001 84 0x1a0040800204081] (by decide +kernel)
private def s417 := R 7 [T 14 0x478c5204196414699462bc4d90a0c21e418a724dc9ed0b4be851ca8a4a5b4aab322c89797a1be3694a092444a689986a1346e8b99851366293a648668c71623145e81a8dd18a29a274629022aa4286294a6484453723e59c575551e569 109 0x80000000200200c0009 76 0x1084001a505084100000101,T 9 0x2e4c114329e6c814ed88b54c4c95949e859c9eb12312c09415742ba614d9182185364c48b931561 74 0x2010010160000000000001 94 0x40001401001690142100001] (by decide +kernel)
private def s418 := R 7 [T 8 0x17155c5fca68b8aae9d8a698914d2ae29eba9d6b98a894f10538c5753b1753ac624ba95736d6302e484aea535811732ba5d4b2b121f215736cb954553 111 0x188008030001 126 0x4004802006821,T 9 0xb48b896955c68c58aba9d82f4beb126046057111b595471574e42463ed572a657d41 124 0x400000000004404019 126 0x4920124930026801] (by decide +kernel)
private def s419 := R 7 [T 12 0x28cab2f4584af8f727204b9025e8995941020e4bd14a2654d0c597a2654136c132a68528995045f4bd33c264534a8af23651d0c30b514a274ab1692f51105cad242431c618cb4e4e1 104 0x2000000000c0040100a001 114 0x4010042008001000680b401,T 14 0xd95348eac2212c895108e9f6b4839d4d0c95945351d5e416b4022d6f799e384a69052bea18698fb47c8792f0a58dd5e4b29694ed41 84 0x4000000000000000000800000040040180002000001 94 0x401004010040108421000690142100001] (by decide +kernel)
private def s420 := R 7 [T 14 0x30a5f4b68b3937286c0888b224c4535610468f52143d8a694626650d111431ae2fd1b19611a32c4ed672866fb121254ec8d93316f28ea185952508d13a6fa6ecc90585108511ac484287509e9632f62fc6b96d4946591ac089ea82282b0b521472caa68598d717e8d89b96715718e4c4b2a866f89d90f32d69 92 0x400000400401800120001 60 0x100001084001a5050841011000010001,T 10 0x2b4528b390a1413ac8494625c276979111965a826451a4a444264a6a5e2d659cba9632aa534b290932cbb 100 0x200004004018008001 84 0x1084001a4051856249401] (by decide +kernel)
private def s421 := R 7 [T 11 0x3124e4b096a1ad174950a78da1ad1315f4bb13131c5f92a0af9570e4c49ea312849312d4774ca95a4c84c8b90c717e2e49515d0f5714575dd32a5683e9312d475 108 0x40040180801 70 0x10014010016d0140140115001001,T 11 0x33a694ba94a36a46831c2dc4d0da334a515f0f11b2de98d2342ec5b8c73244ca9a01c6348fa608d929439c638dd16e34cba992b28ba8b3a9a5951d 84 0x4000000000000000100000008040040180000000001 74 0x100401004010040100069014210000100001] (by decide +kernel)
private def s422 := R 7 [T 10 0xf31c61ba384b30e317130c79871b364586e8e31c20df30c71b561c6cd9360e730c384b308b3cd7b17f2e672c1e66c8d70bd38c53ce50a93858b0b1a9e4fc3645caae106a9b361ca3cc314e15ecbb 127 0x200000c800803 85 0x40810200000800000d0020101000001,T 12 0x5ca864dc92a9a222aa93d6240bd992c4aaa5953106a5435349893d6045eca1a720cd3242948888d2e43ecc3b021412e49cafa59551 74 0x100000000000800010010060000800000001 84 0x1000010040100401084001a4050840000401] (by decide +kernel)
private def s423 := R 7 [T 11 0x57c1b68d90f54c2ae57d1b21ea6826c36c8d16518257c6d92534d1b51c544918778d346d4b0608b51732658715729abc85b4e11a632c385731ae9285c92523655d5d0d33ed3b0e10708d926446c9d96ac3819a5aa964eca6af24952f 95 0x8000080080320000001 113 0x4004926000d002001,T 11 0xb3b1264418b5ccb39632eec49915542e49caea167534445552c61baafaf219a37565 64 0x40000000000000804004018000200000000001 74 0x401004010040100069014210002100401] (by decide +kernel)
private def s424 := R 7 [T 11 0x16356c1aeb195b2d2a18286b696953caf8429a356c19550ca7aa25b4b489e9511775055b14f57cb966429aad8bcac62a2ab89197f2c6af864ada09356ca183bcd716e51d632465c8429431a72ee63d5b0bf16a3bc70ac623eaf96d2ad8b 117 0x1000000000600200881 99 0x82100400180074058000001,T 10 0x27a3ec988c50e118a3483c589392155624a0911664234208711ba31569324222cc93218a8483846999a37539 34 0x10000000000100100600008000040000000000001 64 0x100401084001a405084000040100401] (by decide +kernel)
private def s425 := R 7 [T 13 0x97afa614b2870aeaa086d8eb1be0609b64bc7d14ad48a9b2a1856bc6659d3167a817a38cb36bc51c678cb674c590d3857116519d3163ed4d62405fa4e61cafa76ae89f92f5358113b26653569 124 0x2000000004404019 126 0x4120124930026801,T 11 0xcb898ae61ee1fcd992f50caaad21b550c9893d2aac082e5a91b21723dc658e15a450d095842aa9b8e31b3182a1a7214365551 94 0x8000100100600008001 114 0x100001004010040100401004210006901421] (by decide +kernel)
private def s426 := R 7 [T 12 0x57c468b1923266778a09c244a0bd1cafc8af2646d95f5442be394a89ae33c87a8628219a17a39c5f8e55a4b6a9e2725b55b03bcc488605c16aee2468faa2312aa86154114156c2ea615411ad185655692daa78c0a8e16b0e9312008c485abb8ada3ea89552e599 117 0x4000000600200881 99 0x4082000400180074018004001,T 9 0x1870c533a724c38a63363ec3edb333a724c38fe2de59cb69652ac38d2f 64 0x10000000000000000804004018000000000000001 74 0x100001004010040100069014210802108401] (by decide +kernel)
private def s427 := R 7 [T 11 0x2962366d850cdb2961be24b7e152d48624c08bf6d4b684c9b1675511890bf29e35db50df67439c6fb1ab387b96e628628c4952302588286638b3264588a96740df31c599322a458b1a33e60ca58db614dd 127 0x2002000808803 94 0x1041000680100000105,T 8 0x97a6e59cc28de85694a3d41e42e9c2b08794de94a3d41f4e15540db46c31d0716e528e14f43921e49e94a4456d 76 0x1000000004004018004100000001 124 0x1000001000001004001a405] (by decide +kernel)
private def s428 := R 7 [T 13 0x222414604be83d5952fa6047f77c30c678bd1b231c604be98b14c5f4c08d22fa604c58fed98b095517d2c25545317d1fc5f4697245f4c092a32a41470911674352735652aa584c1 114 0x80841001006001 76 0x1000001084001a405000000000001,T 12 0x7bade58c1926f9871f6b384a8b7a0a3f2d6b120d89e11f42ec5b8c31de2fc9d2641a4bd192ba95d08d17a32569 98 0x1040000000000140010010060000001 102 0x400000000000004000000006801000001] (by decide +kernel)
private def s429 := R 7 [T 15 0x156255c930e6746087aabe2fa39c46a761eaa9992107182a38658caa86a989e9854ecbd14327a57c50d531674ed050be9ea655410b3b3a0f550dcd0f55854d087ace4dc6cc5599d50ce1 76 0x1000004000004004018000200000001 108 0x1010001100001084001a5050841,T 9 0xafb1218a55caf8a5ace53d410789bd29437473992b2853d6f069a7650ca5ace57c2b565534312b68baaca5351d 84 0x100000000100000008040040180000000001 74 0x1000000000100401004010040100069014210000100001] (by decide +kernel)
private def s430 := R 7 [T 11 0x165444b88a18e72667085285353329e4951107514aa08a78e71ea2e29995d385f91009e51042942dce11742949527a1c8175110c32823eca5064504a689994338479 84 0x100000040040180040000001 76 0x100010101010001014001a405000100010001,T 8 0x3121dec58778b746c3a27b5a731623acc98e2a2624604a8b161895e5a73325c85455f2d6624e3 117 0x20000020000600200881 126 0x200842008003000680b] (by decide +kernel)
private def s431 := R 7 [T 14 0x2863ec7190718d2aa3125e5652da348bc9bb1ee414a599113921232ebcbfa34a3e629829b7e4247714b282535a30e317e3dcb30c93121f65056927228253579212ef8b48a6af22e6a0c425585891d1475044246ecc89055a45057914c0e2385690f42746e8bc98a3f88e9051a59d 64 0x4004018000200000000001 74 0x40900403004210842120069014210000100401,T 8 0x15318513d5c4a9a6614d46c838ad0b329a88aba1072ccfe8b0ac6535410ab17634d4f 55 0x20000000800803000800000020000001 62 0x4000004050106901c000400840204001] (by decide +kernel)
private def s432 := R 7 [T 12 0x20a2ca708b68c496d294306b096514f5a45456d70c4144cce12ec52c99b2e16970c384bb0db88b0da31e1b3862eca515b65dc120456caa9650beab624ab28938b91b64249bad2408594e1165ad 117 0x600200805 74 0x4010842008001000680b4010040100001,T 7 0x1332142b48b3ac5047b84fa125182151113d49479899a5e5d8928f30f34bcb5 100 0x200004004018002001 84 0x1084001a40518d6249401] (by decide +kernel)
private def s433 := R 7 [T 11 0x5ac6fb0217abc85eaba36239a6f85ead65e42f55d6242d6b69792d2dc837d810cd5e4ae9696b460c2e6758d335a17acf9833343ad6710d2726d8668bd3dd95 124 0x8012004004019 126 0x10410016801,T 8 0x2fa312187675810db0e97349e99d6556b0688df6a5650c32d637c3624c8ad3456d 117 0x18100600200801 126 0x464000000106803] (by decide +kernel)
private def s434 := R 7 [T 10 0x264608e51c233a5d467499112cc859cba9322e5a90468e515a5c8e107f1565a85b4ceb92764c13e42ea628bd9821a636c6b97a385090838cf1c6ce96d1756a589 127 0x20000800408800803 126 0x4014014000006801,T 9 0x2be594a8ae62a2bc852d732f28f832e5cd652d2a3951296988b485e56b2ca1f62ed69534a5838d6329624ab98fb54537 109 0x2000000000000000200200c0001 114 0x40100421184a10006901421] (by decide +kernel)
private def s435 := R 7 [T 10 0x5a5550b6a4a1ee39cd1853b162be31ab5b2eaa85b8c121a2bec59a34f4e30b4a7a504b1886aaa2f6a686f87a8974cd530cd26633c8683758932e34e62d6d54ca08bda9a538624578cf3845b95f38d67 109 0x1060020180001 117 0x104000d44611,T 8 0xb715633c2054d06d8cd234334810eaa081059512229a5c4cd15316e2eca79514c4bd062ad623c3c8468bd2ecb1 84 0x1000000044040180040000001 76 0x1000001014001a407000100210001] (by decide +kernel)
private def s436 := R 7 [T 12 0xbb82fc8d13a11f17e248f92124a86d8b716611e5ac9f27e569022d2604388b49816c41887c8bd5c4890e30e31962fc5d9892348e84a87d3e4c10e8941234684b897a1095dc8f902508184bab620ea608da8569022756909d604c9 102 0x14001001006000009 84 0x1a0040000004001,T 7 0x474264b294123a6d82d44e8a52ad111692124e4e1 104 0xc0040100a001 94 0x4010842008001000680b40100001] (by decide +kernel)
private def s437 := R 7 [T 15 0xc599550c3ca5c8cd4f42fea193d26ea885458b1834ec3345f8f31b6364689256555b15b1432fe4dd7723aa38ba85f4e915a5d46b5f92e42faa18ef24ed482f45d9751b232c728a5276a19231e66686f85a8d91963bcc398d2fadd85f8d11ce5d57926eca831c6893a1e66f9373854f 117 0x8000008000000600200881 126 0x210852018001000680b,T 9 0x98961057ceb1ae36d392c2668c089d92f2a657d392c27282726b89c9a679850d39394c1 127 0x800883 94 0x41000441000680140040041] (by decide +kernel)
private def s438 := R 7 [T 12 0x1791b24241c47792716950c628a1afa24eb28aaa3a1de3154d48c264588b08ef0f15446295f5040c57a4e89412041447a4e8902504bd1322c54d03f85550ca88ef5941a4848d9474db 104 0x8000000c00401002001 100 0x100020004001b00d009009,T 10 0xf51e62964dce309ba6631c3cc6e8e3175d313310723e4cd4b27a18647c838bf4dda70618cd26eb989bac2bd88f9373dc2ec6190923e4dd65 84 0x10080000040040180002000001 77 0x8842000d202842810200001] (by decide +kernel)
private def s439 := R 7 [T 15 0xb19412aa1634dd531672aa9d858cbd51c2d69785ad3330e58d37276e983ed331e626ea993b13728e324838f52a621e9dbfe1e626ea993b7a454c9dba64f851caaa6658c9d8554a6a6658c2c488a763984bd692f23d45490906c29a5553327626eb186228e4dc838f52764fb2229a4dc62cb1a8ed389d8f332c26ea98ab9534ecf7 98 0x200004000000010010060000801 105 0x1020408842000d20284281,T 9 0x9911f14e2da3e83a932b58c396b30c17e6b9734cc32c608f33ec33509 88 0x1000010004204018000000001 94 0x201041001681140000041] (by decide +kernel)
private def s440 := R 7 [T 14 0x5684ec91a7a27eb987b8afae65fcbca3e36226456a9e7989f95328e52cb1851cb293f1ae2a4e11ba1b671aae27e47cf332c0e11c6ab871ac6b993d071ac651d671b11322b54f4bc14a314669c239c36ce34944ccdf 100 0x1004004418000001 124 0x1204001a005,T 15 0xe31b6428aa8f317e30c5b8c1234828bc9bd23a6a4950aa84a1ee33ca38b721e37c5d8f3182f29a50ba9893d48290a1750d4bd07aaea11d79579255b5 100 0x4000000000000000000050004004018000001 64 0x1a004100004400004001] (by decide +kernel)
private def s441 := R 7 [T 14 0xc4b025d40c26641762dc7288d4946f9720c2664991531434ed091b2c4aaa0b5a9e97837d432622ea2e54f266a9853cf314f37d5f5a44940cb50c799be495532be4ed51 112 0x40000000000000004004418001 100 0x4000104001104001a005000001,T 9 0x16b0d95ec34c2d6698c315651b060ab0a31be444d32e45dc888aa9775e4c097130415abc955324db1970c11beb98891ea2b4cd 124 0x400a4004019 125 0x592a400d003] (by decide +kernel)
private def s442 := R 7 [T 11 0x50d532c655c58d4b5b447c6a4b6a86ae89e95d6042ce4f4ce8b7b526157d4e453c55ca7a7227648d5d5e436c779230fb31c2be31cc117a2da5298634d51 76 0x4004058004000000001 112 0x101005104001b405001,T 10 0x14f2f2ad8d68752f2b195f5440779a253d812a25e55b2bea6816e3648792628d9313b32670cb315b29eb1862cd150d69 117 0x1000000004600200881 126 0x42008001000680b] (by decide +kernel)
private def s443 := R 7 [T 11 0x2547a832c638b7734c894a1952947a9921be2b41befca0d254744ca94a1a67a9723ca2543bc6f95a3d40d9725950ad12acc8cbb621a6dcb9a0cf794ca8f56446b58533424a3d4a50d327432232985334e1 124 0x4000081004004019 126 0x4000044110006801,T 10 0x302678bd1e607e3443cc8d77c33c79a8636a684d5b1e0b21c6469df356cd8679e716e39c9bad618559d83 117 0x1804002600200801 126 0xad0400006803] (by decide +kernel)
private def s444 := R 7 [T 13 0x15328e53425c5fa5e0ad20e5d8cc9d642439c4252f6f439da70d31d615a5d9095ec5d0a68fb1a62bc9512f20a5989b15a39851c9e87f34c578ab976238a392f20a444614928955f4a6a72146424cb 76 0x4004018080200040001 92 0x1004001a40540518451,T 8 0x109099624c115f3126c8475793025044ec92975624c50c5a8609d50ca7b020db296a18a5a6e1c6b3b12504c9 74 0x10102010010060000000000001 94 0x40000401000690142100001] (by decide +kernel)
private def s445 := R 7 [T 11 0xc7142364548a598a0f2364508a918a7a82a4ad1d13ca3d4c5244594594b70c527c27c3d96536c36c16875156312bb838d8962ca78e898933e53d7b062ba26255d30cb9 64 0x10000000004004018004000000000001 76 0x4000000001104001b445000004040041,T 9 0x1895f4bc97558caf8c28c89895d4b6831d7d1e238d7155c2da3e58132631669d7551c1c26446e8d95d431c7197d5e54f 117 0x4000003600200801 126 0x4080820006803] (by decide +kernel)
private def s446 := R 8 [T 14 0x3ec8d8cb0b14ec29a51cafaee30c51caf8c30c5474384ca9935dc236bfb12d6857d1d1932c65fd897646fcc487ba3a2e6bbb2e3183ec678f334c6b8dd1c20e350c989791ae3ec210c323a1f6bb8bfb1231b021860e360cbb95f4743246cae21b27089db12aa8a590517f2aa645ad15f10523434b121c68e8a5aee1c258838d6329a4dcc35ac2463ed250fb304838a394f32ce7 59 0x4000000000000000000080080300000000800000001 69 0x100401004010842000d20284210040100401,T 9 0x1690cd392c4a4a0aa1b429657c9d957624853146042dcc8b12aa8b486d95327e4ed81191624ad 92 0x4000400401800400005 76 0x1000001014001a405001000001001] (by decide +kernel)
private def s447 := R 7 [T 10 0x7128626c494e117713b59caf90f3144944d81789b5842c48e9ea4f4718bf0af91a17e7094313611f5cc7a96117e628a6d983d4b90a316129cc509d2cc38cbb05189b2e4588bb166d98544c92822724c4669c24744e4b17247f 44 0x10000000020000400401800020000000000000001 34 0x10030040100421200690142100001004010040000001,T 9 0xb3892aca1ca35d6d2bac482d48f8cd594b685f4a69eeaeb020b724ab296d4e4316be866aca57541 68 0x1000000000000200400401900000000000001 77 0x4822000d002201000000201] (by decide +kernel)
private def s448 := R 7 [T 13 0x528574918c72a2e882d2fa3e8b095a1672630a9e530a1614fca894d10728ed4866b729284fc799331f4ca95a548a984106a082c282624b8fb36c54cd32542668389b9363e8ad4246a43350918515ac49120b3c2a7945689892a615d11671e648d7d0a5584d9 94 0x40000000100100602000005 76 0x1004001b445004000000001,T 9 0x99813e6f8c72e4db0af9be60c6d96219654ccc97b33457ccc85baa619abdaea24a16e43c659be2d567 122 0x400008010010065 86 0x641100068010008000001] (by decide +kernel)
private def s449 := R 7 [T 11 0x1ce4a8328ad4143ecde8e99bd1744f9b62767b81744fb7a48c7ba961811723d49520a2864ecf714336c4dca1a96ae84ec9514336c7b8c495f52d3f0c318e29e4a8d69b627648ca19ee18e2e4699234144dccf93b52d7b 76 0x10000040004004018004000000001 124 0x108001114001a405,T 8 0xb8932196265890951567242bc5bb125c851d892ca5c4a6a12057264594b9212bc84ecb31b332d39 94 0xa000000100100600000801 99 0x82108003480a31ef1b] (by decide +kernel)
private def s450 := R 7 [T 13 0x29a57c57d4110726ed98f79550d9212cb8bb1ce13347c8795f26eef8aa94b28e18a3d47d8f153450d41884474a0b3a26ed995617351c8f95f20e3be884ab14129ace883b663f8aa93711b20e558aa90726e298838fec388f93719750d2f 64 0x10000000000000000004004018000200000000001 74 0x100401004210842100069014210000100401,T 10 0x19d2ca569612f23c8af8a19512beb48b895f276c491212f3bc6d8df42419d654be96150caf9514e4196718e50cb3bca9 82 0x40100110600000100001 88 0x1004001a005001401401] (by decide +kernel)
private def s451 := R 7 [T 14 0x2a2534a39370848b2a82ab8165a30839111bc2cb1a4254d28e57d3b1790f11ba38d410f5494594a6a12a182fc6b8c718a34d7930e2ca92a361321ba29c4caf227627aa190750450d0952c5948e91f21e1c69b8889414ecfb 84 0x40000000000000800000040040180002000001 94 0x10000000401004010040108421000690142100001,T 10 0x888aaa9a03d062064c318e334ad0cd3126744287115acc8a6afa20a1b31c6a98ceaf659d4d16d5f561 68 0x10000000400401800400000004001 44 0x1000001014001a40500010001010100010001] (by decide +kernel)
private def s452 := R 7 [T 15 0xb09912f2504494888d719e3346089e9922ca5347f0b90793344e4c11924686389e9923047150c5945e49ca9a08f50c9d90f504d30c3b125e4a0abe282554c50494c96245357932259551 74 0x10000000000000200000010010060000800000001 84 0x1004010040100421084001a4050840000401,T 8 0x306a894f3ec1f6a894f4ec5cc16abcac62f2b38bcaca53d4b0c4aea59553 127 0x18800803 111 0x210a4010034108001] (by decide +kernel)
private def s453 := R 7 [T 15 0x1611622dccd1ba888a697d0d397d1ec498b72e4316a8943040b322a25b58b2fa3f8c516e558b294d4dc2fc5b9c66481c600465b32704d68918b21b4b91620b12e4cd14316e69cbe8ab1c664823d7d2c26299e14d314e7 117 0x4000000600200801 94 0x40008001000680342148421,T 10 0x444608414c118a385892e43b26a58133215a38c9e907624a0992222475790c51ba848608c51922963ccbb9612b4d9 24 0x40008040040180002000000000000000000001 34 0x40000401000690142100021004010040000001] (by decide +kernel)
private def s454 := R 7 [T 12 0xa88b0aa648c6552f151075a5e46c6faa648c9d94a2764bce1151296888928beac21f69e88392f59d410f72e63165fd251532ba545372c20f561c6f8fb59d4d 76 0x10000001000000004004018004000000001 124 0x1000001004001a405,T 11 0x5cc16a33d7b1a6a38c1aae54c34cab94f0d91baa9a362ca4149e93912529e4f4629510e72dd4107398a2dd4d48c51ca9a1e10550527 99 0x100000008008034000001 109 0x80001942000d2028421] (by decide +kernel)
private def s455 := R 7 [T 11 0x2ce5d4e70bf0b52ae53d6714f4bcc19ba282574e10b50bb9832ea4bccb364ef07095129a16aa78a78df55d2f15749c9b8ba92f4fce30aba3e30e55d2f24e4fcf3 127 0x6000008800803 109 0x100010901000d0030101,T 14 0x5c4b796b23657ca98d30d31f24d454b061f638cdb14326a34c54aea6189a8f9107236b38d4a0a36c34d752ec1a67d8a19be39c7a98e15f24423c6b9ea424bf 74 0x140010010060000400000001 86 0x68010010015501] (by decide +kernel)
private def s456 := R 7 [T 14 0x98852d9f186548495810dd1ca608458a702e895374738e53ec61850ce1494ae9520e519ac0972c4830252d432c2448ae853c7d584a9172cc86248511a25e50c6597a1893846b8ab9b666834cf330509 88 0x40000004004418000000001 100 0x1104001a005000001,T 11 0x3eca78698e31de18e32ca198229e438510eac18ee87538a0fa6c48d33c0cb17ed4872ada3d4c126419638d8531a12229466aea5a4bd 124 0x1000000000000210004004019 126 0x10000402012410016801] (by decide +kernel)
private def s457 := R 7 [T 12 0x14b1630c31675ad232a652d390a59231c6568a59822dd570b996f33c668c30e519215a669d63bc29c758b99562964d8c33643bcb99b629e69a3614f46c1832cc5399a7586194f38cdf 124 0x8010004004019 126 0x10c10016801,T 9 0x4f44f4a889961c2969d9630478a550ca70a1a9a4caf20993ac708e749427a9d96329623a13d70c6313d23c52a868489b93b0a550cfb 94 0x100000000000002000000100100600008001 114 0x4010040100401084210006901421] (by decide +kernel)
private def s458 := R 7 [T 11 0x1990a99276041941547a91a16626c6d5b4aeb1204a9256d4ce93d604615950b3142b683284a8650f4369729c8dc8302dc8cf6243121e86d2e49caa61816245c93957d61 76 0x4004018004000000001 94 0x400014410006d1140040001,T 9 0x2fc5c85f4c931e5e8718bf3e4654d10829924dcc794d5ec0e562db517d7044dd8557c15633cf920a444ef 117 0x2000000000008014000600200801 126 0x404000800006803] (by decide +kernel)
private def s459 := R 7 [T 12 0xa78c4a861435e484b061824448e8608e7594172bc93764433c73b06518d497d27638c20e758e71c64a8998e11741476a4490e11d451d7d14f4eca352c4eca78a793b60c2d470b2226eba8d487527638d4b2fc53cb086ba8682857d771861927449bb1239d3d0e893a23e50cc92f24dcf7 49 0x100000000000000200200c0000000200000000001 59 0x1004010042108003480a1084010040100401,T 7 0x50ca796717d2d2928d395f13e14b694364a92ac34aa695f30d6104d09d93f296698bf2ac85 92 0x400401800400001 64 0x1000001014001a445001000041041001] (by decide +kernel)
private def s460 := R 7 [T 12 0x1512720b08cf28e84b12212b48519254e45a5c1045ad24e5ad2045849c8c92121924e45850920417e9c8c9161224848b2cc834c490d23248481a5391924244514727a3148490206fb124485a8baa4a9c90916585 102 0x80001001006000401 84 0x100001084001a4051846009401,T 7 0x264a51225686b9372ee618489090a1294c701694623c2944695a1772de4254f37cb9 74 0x40000008110010060000400000001 90 0x4004000006801001100151] (by decide +kernel)
private def s461 := R 7 [T 11 0x11d584584b49795944dca193b55c2be445611655e54b1393220da0e56951c38cc897954413618e30d731c62d256a862be5a53117549416b3cc6795f3346e86e9c2b0a822d64cc1b4c59d9212a18334ceb725a462c8eaf2425611794954d 84 0x4000000000000000000000000040040180002000001 94 0x401004010042108421000690142100001,T 11 0x5e41f46e87d95a4956516b57d4312506ba8684862ad63ed4709ea8638c7daa21615ac585091f62cabca961251f6c487daca47555 94 0x4000002000000100100600008001 114 0x100401084210006901421] (by decide +kernel)
private def s462 := R 7 [T 11 0x1c332e6b5992f668c12ac18f70955d43944a9b6b28b48978cb5bc18e5e4c0ade9fa9a060b3e60ce49b61b62557525ea9868c9f90d594b6a960e513a6d8234b916a2f4f72ea52d5d 77 0x800000000000100200200c800000000001 86 0x241100068011008000001,T 11 0x1124e42b4a92ec2a4af0296979232a49c85f9125a8a59272eccb0b533c13f2e46f06f53c4e4b524a4ccd3 94 0x100100602080001 96 0x1004001a4054053845] (by decide +kernel)
private def s463 := R 7 [T 16 0x649572721aea39410db54c7948699124a3826449297114b5eca99360cf12f505c10cf494605b52b45345ecae870aa64d84bca59de2d25486c96e49cad73429a668f725e2baa5816a48ccd25e2baa59de2343dcb724e568a58ee2ca3125055326da90c91b235c734cb0fb1d632c650a9a8e534a09332b43b89195326d971512464cc3851b3d57f 124 0x4084019 126 0x104920124930006801,T 10 0x14729a16d344bc96b28e4eca6ace1a25e4b58b1977504a68b5a8ead8c39792d64cd55 117 0x80000000601200881 113 0x10006000d006001] (by decide +kernel)
private def s464 := R 7 [T 14 0x6c4d493b2beae81bae4b620c154cafb72b697516b1d950c9e8a9aeac086b459d7750c1c450cad06e8cd1b659d4326ece8a78f30cd37c73a4a19d392a1937266baaa648c67439cad0cb1e6baa8eb4979 100 0x40000000000004004418000001 124 0x100104001104001a005,T 10 0x32a2a8b18fa29e26c9123a1563c4578df30c1f44899e2fc1a48e96e10f2ce0dc47421604d3 88 0x10044004018000400001 94 0x1000000680100104015] (by decide +kernel)
private def s465 := R 7 [T 11 0x16718b2ce645651772f6aa8b794b5b5890c92de12a35d6509298e68d6d0d7535811551255943356d4e41a6b58c31f618e6faa22fa64541 68 0x200400401900000000000001 77 0x804000100004822000d002201000000201,T 8 0x2a62d6bd95f1c229a69a761c28d838c38ddf1fc1a429b926cc34c618e335d43 123 0x200100008008033 126 0x4020044512006801] (by decide +kernel)
private def s466 := R 7 [T 14 0x1374ec1ce2fc7dace0d9644d2a620bd19a9d91f23a166b19331a31116249d9f69baae12555cb096350417a305793160e71ea9d92f59cb091f26ea68ab90f18e46c99a8e26e31c18e7d89b8c774c730bb42a7fce993e25e46d650c732c47c5ad373dd53 84 0x800010000000040040180002000001 98 0x81020442100069014214081,T 13 0x6b8b596328e59cae8d31430c5286c48ae18a34ca193e2ba5ac9d94723434d5336454c4c89d9532e45c4a936c13e624a99b2224dd 94 0x20100140680000001 114 0x14010006901421] (by decide +kernel)
private def s467 := R 7 [T 10 0x474634ba8ba98d005dd0d48be0616c4cc8911b2458654d359c092185b10f56646c96ec48d485f85fbaa6a45f0bf22c2c265907286b389e8bf2dca9 76 0x11004004018000400000001 88 0x4004001a004000005401,T 10 0x6e8950bb21e54cb084d8bb156438528d3302424955d42ac37d753065885597e0c1ade47c54d872eeb08b79531ce17e3a88b1f22ea69ce355cdb 96 0x100640040180000001 126 0x18000006801] (by decide +kernel)
private def s468 := R 7 [T 15 0xcb604b1877b163d42fac587aada49c62cbfb0258c17f19ce791b60436c7391b58c7a84d5051c2c5b0e0e162c938384b35b5b130c4d44d4e718f26a5f50518f2c68884c9c2a788287096620a658e35ac39c6d8e14cc38525 114 0x4080003001004009 94 0x40000000000680300000401,T 14 0x52ca98ae9672f2334ab8c7196324414ae95719a25c2b49ec164a9df1256cc5544b8c94bd430534cb50c34cb9a7648cd7 94 0x20100100600000001 110 0x4010006901ce3d] (by decide +kernel)
private def s469 := R 7 [T 12 0xb91d2365b10c2114ca8625052223847d04445b0e23d4a6b62332222d8a051145a5951652223847d070a7230a9e272554a896109baa2535871392a22ca5356153c99 114 0x20000003001004009 104 0x100020106041a00d00001,T 11 0x1791a444420c698b517ec48c4977143475790a5176d493227647c2dd374242b4658a717e9c832c5b9162bcb9 94 0x2000000100100600000201 99 0x2108003480a31ef0b] (by decide +kernel)
private def s470 := R 7 [T 12 0x1893022c6b496149465431ea19162ca534ca932bc868ca313b08eab646c9db4670cb311d1c2b187b91f1ae2c267a86688ab9475ac2fc738c708112a5b8a197624c18a3b86b1667b86394351cc3 109 0x460020080101 114 0x10042008001000680b421,T 11 0x17a2861763dc81b0e6542ec81ad6538ad94d189222a5a4a2be544a19a20dd2ec7b8e51b2a08c3 109 0x1060020480011 117 0xd00601] (by decide +kernel)
private def s471 := R 7 [T 12 0x1732fe5f4b287b8aeb86b68804c133a2b41965dd572ba59d75034cbd1c2ba8588d8bd27645d5b9305650ba98a0df4fc37c8f30470ada1f26640ad13a608e516a7c999574b294d44591 127 0x408800803 126 0x444004004440006801,T 12 0xa89550e9132bc82ee5ecb98c568cc38b9b62709a209b3dcc30528c31763a45caa22dc5c4c509b17e709be1975556b 109 0x1460024080001 117 0xd04601] (by decide +kernel)
private def s472 := R 7 [T 10 0x3626896b212a39330c507283f0b2fc872bbe1f23948d3a54f13b31e1eab59a72ca1a92129a96570c4cca7abe2d66c57d59c1a24c85d0e21f2394e90a398353cb5a2226aba8d196b67543 117 0x8020010000600200801 126 0x400444150140006803,T 12 0x938551225d8f71a64684e4758f71a64696216720a39c9b9110f325ecc8978f3624992d22c234ccc9ad0da205392d4139494a09332ec7b8102c4999264b49392d4a5 95 0x4000080080300020001 84 0x1084001a405184605d401] (by decide +kernel)
private def s473 := R 8 [T 15 0xb393d0beac24f5ef0c3ac250cb393d764e189b965133584a887d9255a45a49ea622ca266304828e358498951125266b491e13d42499842cb8254928ad624b48b0884b5216f67ca5b42b28608cb21e254568c56341f456b2a12a4c462afa528424828f721ec59671335849e9ce02996129c62ae62d2568999c64f4bb0b49396845ccd8866a4a3ecc393362555 94 0x100000000000000008000100100600008001 114 0x100000004010040100401004210006901421,T 10 0x15d0229255b4aeafa0cd38a229ad0c31763dc5f8f11742a633d256557106926227a6699550425565 84 0x10000000000040040180040000011 76 0x1010005014001a445001100050041] (by decide +kernel)
private def s474 := R 7 [T 11 0xa78b926e50c2c49e99617b18e4c87d0cf8fe31d5d0872962557917918e5ed4f13d4ccd31371611a926c4ccad27aa18a19966d84cd4329e29e312a195a1892b45b9072e453cc50db29cd9 94 0x20100100604000001 110 0x4010006901c23d,T 10 0x17d1416d4e68bd9412eac28c58c18e352c18ecc9a72fa38d3318b40cbdaf21915d557 117 0x4002600200801 126 0x1bc880820006803] (by decide +kernel)
private def s475 := R 7 [T 18 0x3cdc13ba624938425c1312a18dc8f32c2a88409715b42e46796d2a249c35a6648111d2554318c2be5b47f19912aa1864a4e2a8449390f242412a73c6f3464247999224c7112514126648c7a8b927a33c888fb20a5b45b5c11696b48105f9924748291118b34257c8e90221222b320ae474af9332541e6648b96148d 102 0x80001001006000801 84 0x1084001a4051856209401,T 10 0xab90f2662aa5e8c96253b041c911729b91f189186a1a9a26e4c42f464a86b2860cb297d50d1d 108 0x100040000040040180003 114 0x404004610006d41421] (by decide +kernel)
private def s476 := R 7 [T 11 0x6e4468b10851672c24f872962e882989511a29e588dc9c51a59b0b16b427250ce50cf21e4cc698d73142a4538ab9864cccd0a716330c99899324179655570b759cb0963365890c70f31e2698d70f31d63ecd90a799a778a790f39577 127 0x200080080b 124 0x120824904005a005,T 10 0x1bd2da29abd95304e62b05a5c8cb58d3f17b1975dc67cb1ace55d4323e122294594788df2e537 108 0x1000004400401a0003 95 0x200400340080000001] (by decide +kernel)
private def s477 := R 7 [T 15 0x16128226643d990e13221c2b095119f1114cc87b32161384385416a4b90534b09722c4e102ce4dca383a33e1546d28c414a912e7b83d93107f26e24a1e8928d2d98d999961c4159d37c474a08e120a5d98a3756906848d102a68414228a192a60a220a69be3dcc547579 60 0x40000040040180002000000000001 76 0x100001084001a505084101000001,T 9 0xb79b10e51b2a08b51751bf342bd96f53c19631c72afa5ccc4865ade6f8608cb18e474d296529a5f579 82 0x400000000000000400081100100600000000001 125 0x4008000000841000d003] (by decide +kernel)
private def s478 := R 7 [T 10 0x14b46c5a85d9ae2967382a4a313f4142a54b17e69846c41d75296438548bd2e25187d92a4bc5f9b21522e43eca09b214e30ca09252ecdb 98 0x10014060200001 96 0x5004001a4050050041,T 9 0x1990a726637c534fb31c6640a4e6861584cd028ce119a35d331f65f89891f05d58458451ca5aca5c4ad07198f2a6a18268950bb2b5612aaa684cd61444c3 82 0x40000000000100100600100000001 76 0x1010001014001a405000100150101] (by decide +kernel)
private def s479 := R 7 [T 11 0x27a59d9505d1328e84c85d3e42eca585d8b71be51c69ace2fc4253d23419ea58849315d42dcbf1d42e2658c713d12a31c6d99e2dca5 86 0x44010010060000400001 88 0x4004001a004004405401,T 11 0xe35a45c870a121b22aac48918e321c3847193af384ed3119720e38d5515132ea78a8a3e0d71ee3188f2aa23a3047bad6a199215153c5ad437445cc789610bf8c623c4256b50c60d4f5342e47d8a59c650d37 79 0x4000000000000000000000000800803000000008001 89 0x10000100401004010842000d202842100401] (by decide +kernel)
private def s480 := R 7 [T 10 0x11b2761b61d636cb31428f86d9ae1b677834d3b2c648ca99960cd3bc4eca99a62dca89f63462e41b65c9f60c12345289c97529a6683dcd316e5a9960a31a69d87da461c2999ae24629a9992f3bc65 124 0x400004004019 68 0x4020800924c001a00440200008000201,T 10 0x922ba5484a9b22ba5e8cd15f15f5f429e2e452ccd1b29d92f286b68714ee9ad2e4ca96d57599 124 0x404004019 126 0x400440044450006801] (by decide +kernel)
private def s481 := R 7 [T 11 0x5685b8c519635c6caaa54433a5d4a919d2aaccac22f2584388ad3822127a4e092a102d684246c902cc8e68952da28e53c8d86910e33cafa4a54aca0d912570457c3c9091b2cc9ad20433caf92a1b921caf8cf2a541 82 0x100100602000100001 94 0x40001401000691140140005,T 9 0xfb54c54cb1a4e0a7b061baa99f615754c2ecafac66d8a79631755cceb4dc30c2be34cdb4344f85e4af9b67b8cb50c55c60d6105b8d92da7daa653d33 98 0x40110010060002001 96 0x4000001a0040000001] (by decide +kernel)
private def s482 := R 7 [T 11 0x2ce53c30cad02dd7b2e6ae8bd98759ca7a7618a3c45b93b3067d87d9090e35e417e2ed792e2624624ad1093055d03e55d1f65e4a30b93055152c16e16eb39752e6c48ce9a960553 127 0x8018800803 111 0x21024010034108001,T 11 0x50423a698e32e437c739620d212a4c8b084485f9572aa4dc9906d2e589212588264d32b4f1 127 0x800803 94 0x8421000690142158075] (by decide +kernel)
private def s483 := R 7 [T 12 0xb3965134bb494bf10932c19233c4ecbf4942ce59a36166888f32d453465a0a1a632a0da9297e32cf50cb2745b438c5cccb494b08a3a7a4dccd 84 0x10002000040040180010000001 52 0x80000001084801a40508c600840000000001,T 11 0x1ce38c38ca317e2c42fd9f05c5a937e544a913e1ce63a96312374b88738df1c6ce8b8989635670b18c31c6d09b93125dc47c9bad6372a986f91b5c4db 96 0x100100040440180000001 102 0x10410006801000001] (by decide +kernel)
private def s484 := R 7 [T 11 0x6a43758516d13518a614b298961c57c4c91d654b51950b68b20b5a31813466c457d9518b61cc70c4b0e6c4caa6a374df0cf19661cd19651b130ec2831cf93326a5952da688ce93d1815b56b 117 0x4018000600200801 126 0x444000000106803,T 13 0x3347a859cdf30e4cd811654c4a88ba951504c90f7125594aa83ed4d60498951151504b91652aa4c4a09b217e4447a8d320a534a0a72079b12604668c153509 74 0x40000000000000800010010060000800000001 84 0x10040100401084001a4050840000401] (by decide +kernel)
private def s485 := R 7 [T 15 0xb192339c4dc9e9924444f4cf1631be2fcc09091ea474738cf22217a26658ce71811ea424c91c44f49b936af838d552b65043023d4aa95f3253d06cac20f53255b52c196c5a8e9385549e9471fc1c6a593d28e9389e94726d6d 104 0x100000000c00401002001 98 0xc001000680b4214803,T 9 0x17d2ea11643c5ab462de196df8b7b46734df0a9272182504979752ce6ca9e1a93649cb621ae2d46286f98239579 82 0x100000000000000000000400081100100600000000001 125 0x800000004008000000841000d003] (by decide +kernel)
private def s486 := R 7 [T 17 0x47c9b8e1a8652c4e484b3a21e3c47d884a9a4744ed417240bb23a3149b8e321e648e76243257908e992b48d90d91c29c95623a2ec7d8f121e3242827a8e32e438c8f0c929c6e88398a3f86295114b2a2298879512ac52c8d8fec38384a6ac646c3153b19750d2f 64 0x10000000000080000004004018000200000000001 74 0x100401004010842100069014210000100401,T 10 0x16750c1c442838d6b286ce821543266c48a196b5d4df10f1be312a195a2465ad390c917d2e45e8b6b1e5742e477b0a59d25 124 0x108000404004019 126 0x400044010006801] (by decide +kernel)
private def s487 := R 7 [T 10 0x9b89b9b613723e6d817e39c71aea93996a98b194f2a62a659d3917514f59ccfaae5852314712a20e1c6518955d45f8db3cc1b61b6d886db2a61836cf317538d0904c90959d790ab0b12ce60ccb15715758cdb37d43 96 0x100440040180000001 126 0x18008006801,T 10 0x5fc3ad672dea085aa461d6af96550c2c45f8d18b159d3b09b8a09362259730a2fd47 112 0x100000000000004004018001 94 0x400000000008421000694142108021] (by decide +kernel)
private def s488 := R 7 [T 10 0x5909d10a0c8ca859d1d32a188295b10620cb321ce38c79952152294de86c454882295950f7474611d50db17e3dc2fb522962fc8b16e19637d673c43d436d1d0ad294d9 100 0x1000000011004004018000001 98 0x10000100100068010000011,T 13 0x24450a7232e4fc4947d91e294a909e939072145b90a50a52d458c9c90728e5352514b29a61b1238429a9296127ab89120a52a46e47097122450a121613ecb9 94 0x100100602000181 96 0x1004001a4050040001] (by decide +kernel)
private def s489 := R 7 [T 11 0x346598c34bc60c61a3e13d49c8fae61734bc0932e6708dd5043854d55c2fc60cb4a7a1aeaa8d198347c60d6751c1a61eeb9a8251d5f46c0afad69ea4e13d14eb98cb236a384f5734bcf3 99 0x2000000008008030000001 109 0x11843010d2038421,T 9 0xb2962162a58f725e6387e4e690662caf93333452ca08cd2ae28c494a08a7132758b333c43c2c47b8cca964185194b3ec1fc4d9272acc3 86 0x8010010064010000001 108 0x9044001a0040823] (by decide +kernel)
private def s490 := R 7 [T 13 0x3ec5584c93936c554b0a9646c0d2265790b795f19ebc947364286b0a122c255589272bd8d68468695dc69452d7b2be738b0a5e155754d6b129f8aa9ad38219a7f508ac2544c093954c1443aa6b5d10f17a469056a12c48b088926567 94 0x1000100100602000005 114 0x411004010006d01401,T 11 0x22433d690390aa05d6749294d17719e58c658df2b47f12529a2da5693629a52ccc85694d46c58d371c65f4713242f46797935209d294c096d32499 104 0x100010000c00401002001 98 0x8001000680b4214803] (by decide +kernel)
private def s491 := R 7 [T 11 0x13f3bc1de7596e2d653c2eddf0bb3be29efc8e61b23bdab14f29c6da3632a12436cad0b724e2e85dd3327e8285f9df0e66acbb8ea2c42dc69927324f30548ea0ba58836c9f8e31c454ca79471b64fcad2947c99621229e212cb98931446cd316349cdf 102 0x1000004401001006000001 126 0x4010810006801,T 9 0x6b8db21482838cdfb021e641c5b8850cf2a6f29ea4a8414b3a8657c5494a1813d4aa8529a52548d 100 0x50004004018000001 64 0x400000040000000000000000001a004100004400004001] (by decide +kernel)
private def s492 := R 7 [T 10 0xaf94f1551792aa2f2b296d18f2f2b4a9e19353c9eabe9185f4d0a6e20a38488aa20c51d2829110cd3854f13929eaa888a7a31262cbe8f151d63 117 0x20000000000600200805 114 0x42088801800680b401,T 9 0xa714314368cc39861ca7940bb22c4ca0eb6af21b95d441d711b92e2bc9854241c68393753c212ab879ada54d33 96 0x300440040180000001 126 0x10000006801] (by decide +kernel)
private def s493 := R 7 [T 10 0x13d38a36a6a4555d1125715111a93a27151d0a7af22c2849255342d2da89c9512f2d28bc8b4b6a16b62cc398f6c4425915d54109cba236a694cd0db19e39d8104ca9e5e439c62a82d48778c52be84afa27224a32c6e86591f694c8af214f5e4a09096a565 94 0x2000000300100400800001 104 0x100401004010040100020004001a00d00401,T 11 0x25e2e87396121c3ecdb04dc7a8fa26e3d43d0ba328b6afa26e3d4168cf09a175611642661e42ea964bc1f48711448c7387914224654caa8653ec95 96 0x10000000040040180801001 76 0x1004001b445004000040001] (by decide +kernel)
private def s494 := R 8 [T 13 0x97ac21f62c2848c0a4a0eb4dcc792f5e5650888cd1c6315432762fa9caae11d5842e64bcaf9372862122ecb5ac2bcacaa58352989815945f49b9312e6b4a8e1ae334608f111d17537a6e56525ebc8718cb1c2645431792d217e3ecaf8cf29684ac21c632c738c1176384649794954d0719395f4b2aa22d657c9d8324e75345e51d17959555 94 0x10000000000000000000000000100100600008001 114 0x401004010040100421084210006901421,T 10 0xf5b30d21fc2c4ad20a1312142a8a6a124a87b96a0d21fc41c9513d1ee569e212a5d4b38a0a7a3dcf5 100 0x4004018000021 94 0x84210006901423da035] (by decide +kernel)
private def s495 := R 7 [T 13 0x3d4594d287d07d6a47a909109167116284250a17945c5a52641f484902444bb09f9a90fa15484932444c70f5099424bf02b5651e935ad291a11a888478b39537a431dad204b9 74 0x100010010060200400000001 82 0x401000690140140115001,T 9 0x2ea2f2bd9630cc8d92f2ba8c18f35ec60d6353c60cc59772662fab1a822ea2ea3846d8f362c1e6cf9752f6b697717758d39 117 0x900002600200801 126 0x2d0000006803] (by decide +kernel)
private def s496 := R 7 [T 12 0x544b284e93919e3346ea224743646ea822c2708bb98b2da69c5449eb2a2866793b1c2408265a7111282af8cf1554ec2fcb09c2368384788b31ae5287093a1922c4f5099374364818dd33445 109 0x800000400000060020080101 74 0x1004000800100068034010040100001,T 12 0xce833c988d729482aea246b5834c6eaea67449da5584cb0cb2dc33c6a4cb8f52645b86d8b70ca3d4cb08d14a414ad50c1dd33c8295f50cdf 98 0x200044010010060000001 102 0x10010006801000001] (by decide +kernel)
private def s497 := R 7 [T 14 0x14d282b59660c724a39c70aae32e69493ac21eaa699629a2ec5596b35c504bc8b0a126d8af8c68d95342c63123658332c7b4e8966aba760bc987624d28b59112ea9396d32c3125b4cb1826b869a0ea58b18afa762c25356b14d182a59c61824945b4cbaae444fb 84 0x10800008040040180000000001 74 0x40300069014210000100001,T 9 0x2b4588da15a09a2b45d0d7182308568d24e8315d10df1242b49d2141ea208dd18a152314ad2046ac554555ed3826ac771672aa678d4aa64f495 12 0x10000040000040040180002010000000000000000000001 28 0x1000000010001110001084001a505084100010001000000000001] (by decide +kernel)
private def s498 := R 7 [T 11 0x53c9e94b2a22c232c674ae94f50c50cf30b3951314669be26292aa61432dc54cf31531ce6f92557c49449caf8e71ae6f8b499623e79a8e0b3b12b6862aba5453b 112 0x40000000004004418001 100 0x4004000104001104001a005000001,T 12 0x5d8c717a37450ca6b2a23a24a5caca15309b10a9b8b2a3e63d4314359cb693d6040c1655530e71c25f53b0ba92a2a63c4beb6635c2eae897d305654c4186b98cea6259c7653d1952de32abd97d50d41 100 0x10000000004000004004018000201 76 0x10101110001084001a505084100000001] (by decide +kernel)
private def s499 := R 7 [T 13 0x598c946c978bd95aab8192ca98b2ee8d92557c58c978a91c257c2bec496963cae870ae2a685d51b24a1b22ae3dcdb1f6a6aa61d6a388d92f29a0bb3bcbd8e15c4534b2b12a58534a5a3630551 124 0x2000000004084019 126 0x4120124930006801,T 10 0x3895111a24459c7d654445a917d2c2c08639511866d4cca620bf444e1 68 0x10000000400401800400004000001 44 0x1000001014001a40500010401014100010001] (by decide +kernel)
private def s500 := R 7 [T 10 0x2f21d614d32c6d8eb28da306787592620ccb0a31066db260dd36c2eca39d6b98274d2a82574a785c96d5e439c75a126982e28495d14f5e45a9822f4e3 127 0x10004008800813 126 0x4084820006801,T 13 0xbb87b18639ca9887b3e3a669c86b921b23adad36c5dca986f9772a6038a991e7042366f90967c58451dbb1b6e485b8d921e1c460b5a6688dace1823cc8d871a0ea593d 127 0x201002000800803 88 0x4104005a045000001041] (by decide +kernel)
private def s501 := R 7 [T 11 0xb68e111d2825946316d1c234c9f0d32be5b4709161ba57cb68d30198494748298a3843b05897210f60488979282648d9212e086996d1ea32c708c5614314708d305d8f752cbb9092c2374630e11a6458a18d327d67 109 0x200040200200c0001 14 0x4000040100069014210002100401004010000100401,T 8 0x5aceb1f638d270544cb55c2a270a722a658d2548c48c36c679f654d1f0e317b2d6a88d197758d2f 124 0x80001004004019 126 0x3ebb0006801] (by decide +kernel)
private def s502 := R 7 [T 15 0x16b29618156c9d94b2d62ee33c668e52762f6ad8669051ae3954b2d651877926d189d94b2d62964ecb59460c621c558b72cc5449364c4ecb594b38c5eca5a060545d113aec8a8bda568991792d6ce8a3b1249563 117 0x80000004600200881 126 0x80010006803,T 7 0x2f433c608fa0bd5849ea66161304fb11107a92a609861a51f4e68428714f541 82 0x40000000000100100600100000005 76 0x1010005014001a405001100010001] (by decide +kernel)
private def s503 := R 7 [T 11 0x334528dd0a50c51e4348891c42485f90ace846834c7110a174a112214a334896c4294468610cd22433469152c486284497d31a5286ea112a561 112 0x100001004004418001 92 0x1004001a00500000101,T 10 0x50c54dc53428884cd530bb27a3347b8fb236a5ae21bd1f466846875384266d298d2954105e8e11f4308d48e150565 84 0x1000000100000040040180040000001 76 0x101010001014001a405000100010001] (by decide +kernel)
private def s504 := R 7 [T 11 0x49450caba622869c84bd43296bc8718bb1ce5cd4159423aa594311f1c617d65d435056119d2fa595510bca6e2f2a1850cd919a3056153451c2a2648b15948881c5790c919ac49395341e6c499147555 74 0x10000000000000000000010010060000800000001 84 0x1004010040108421084001a4050840000401,T 13 0x2544e8b1132698708cf18e27c8311a2acb916328231c559ae0a33246394e0d31922ac5305899a2e4648c1694439572cc234cb 109 0x4000000000100200200c8001 50 0x8000241100068011008000001008040001] (by decide +kernel)
private def s505 := R 7 [T 13 0x7d1654c42fccd2f431c668df294628374aa90f17e3d49e9560454cc1c47d24a3ecbd0bd314444a52444c431c6f94a334891110cd0c51763bc7a8fb534a0956294125335112f4a1 44 0x10000000400401800400000000000000001 60 0x1000001014001a4050001000111010001,T 10 0x3658d392a9838cdf1e6af861dc93c26955704c9cd1c930ecaaa651c3cd5f5d42d47048d14a2e4708cd5541c21284514a2ce5d5556043ccab95f28e48d69 100 0x1000000000404004418000001 124 0x104401104001a005] (by decide +kernel)
private def s506 := R 7 [T 13 0xa7a7210929488af206face469056243cc50c549c61526d8d31be668504b93d415526e1beb3a1250459d2562452c6791121e21e4ec929bd0f5125ed0f520452ca097219a4eca09252757914f14f1ce3d5b106fa8653c9ba1217227579604c90b9152324c5 74 0x40000000000000102010010060000000000001 94 0x100000000000040100401000690142100001,T 13 0xb928648c6591a2b45a93e30c2d4b70b7196528414a693e2d6618a690533c14633c4f96a2fc61849c8f2866594a668364b50a5534f5 84 0x2000040040180020000001 94 0x421000690142358065] (by decide +kernel)
private def s507 := R 7 [T 14 0x1fc55884ae21f62ad6708d87513a23635853c6b0ea275b3392348a19251ce29846ca9212b88ab0530eb2363f8ab0a9132425715d41d446c6b13a1fc0811ac4e8d20f43fb66236e48508ad2ac425716441fc5597159ca3 94 0x100100602000801 74 0xc110006911501ce39600001,T 10 0x16d58c262bd95f2daa5839260cc95e4b98b58df20e1c2ab870a9ab38a09654c4312648bd1c29e8234c95553b 109 0x200000200208c0001 114 0x400004a10026901421] (by decide +kernel)
private def s508 := R 7 [T 13 0x264254b916a0a616e31c5591614b28c458c730c5a99214e0ab30c7d8b514e10d770559f62cc418a731c2ae57da316363c57d992f68f85a4b287e0c4b105a956a599a07a1923347f1534bccb 86 0x8010010064000000001 108 0x9044001a004086b,T 11 0x12e27261cd398e222838e7061a9a5056318b2fe47d5f15127a5056b05a90f19e478b5a223742d4878cf5e54305ea221cea0873afa5354f 117 0x1000800000600201801 126 0x420080030006803] (by decide +kernel)
private def s509 := R 7 [T 11 0x37217a444a68e08e130a2f5d911129a5d4b19652dadc992165614729d2175474b2b3214d53c535870e74cc246a18ef1c2ba861cef58c7156714f5b4f9 117 0x8000030000600200801 126 0x400444040040006803,T 11 0x152dc9a10ef23e7e47ab1213e2e2bb98916b2f65c4c36f47e4de83d0ba59c53d7b27e152b8b5a1a64fc37cb393f2e2bb89c8b74ed9d0095bd2b565 64 0x10000000004004018004004000000001 76 0x4000000001104001b445000000040041] (by decide +kernel)
private def s510 := R 7 [T 12 0x29e5acb495b14f2b6888b5b261927b8adabe14f5acab95f0b51962fd5b23c282668db14124a648358513ae2a2d18af93e6893a1d2534368991810415a5b708292756cb196d1635a58b0cf29a6d8705695d453d5f2e429eb48a7ad655c4155b14f57cc7 117 0x3000000000600200881 126 0x42008003000e80b,T 9 0xc512264452862cbb9632e5e506394a1825947d8c729a5cba22ba58cb2b52205294e18bb8f24fd6d 114 0x4000008811001006001 94 0x400400000680120010001] (by decide +kernel)
private def s511 := R 7 [T 15 0x30e306ab86ba9619a304a5abe2be55c6b96b53c3dc5f8cd2c655ca78a78e352d2304156b16b60d5716b54c3345fac653d1f07192a2c405e8d3236d588d182619091f6c199a3dc38d4b49c36c29684899674c48a78e35ad3f 121 0x800202200c1 111 0x20086080034108001,T 12 0x35c2c88e8e20536ccc38ab1ae1ab6a2ea10759c265a921eda850da921ef282eda921ee68fa2ce38d5511d07a26e4fc7190f2ea23e46c9997514c3cc8f93319646c3d61c1322983d72432c8eae22acad 94 0x1400100100600008001 74 0x68010000015400001] (by decide +kernel)
private def s512 := R 7 [T 10 0x3487511a4f83488d1d12223a9b613e3bc28cdb2943a67b48eace5dc5399626e574b78f31f21412acdb152678b38b2a5e5b86d8630750d22653f0af9b6cb8558a1294c7 86 0x40000008110010060000400001 74 0x40040000068010011001510001,T 10 0x46b2a474be96517d2cad88889b332e5ec2aaa98608b91c630d6557c534c5088aa62ce8e96550d810610f11e415a789e168447c6554313132ab3b6218b50c6295f72541 100 0x10000000000000004000004004018000201 76 0x1010101110001084001a505084100000001] (by decide +kernel)
private def s513 := R 7 [T 13 0x384585512be1863ec9293321211630c928fb2124cc536cc65c4d86c90f0a626d731c6266b08929336cc43c99b923f8b28c90f72646c9392120e66f47b965272fa88d9396cc39c9cb924a89e8aaad62866192513d2c2849334bc59c5ad37137137634b2ac22be9e87091d55587 94 0x4000000008000100100600008001 114 0x100401004210006901421,T 9 0xbc9770e30d11c6a885f5812a2a7ada2fa5b55b0b71552acc58e31550f56d456c5a8b717ac58e331d6b17d34e38d63 117 0x400000000100600200881 126 0x842008003000680b] (by decide +kernel)
private def s514 := R 7 [T 11 0x62b521823159d07d97a15a6c8c56d5890d3a7e6acae8e197367c70cb9ade3865cd7b0d8b52424e8b0ebc89c8e89955e467cbdb12c88364e719d62571 127 0x10008048800803 126 0x428c820006801,T 9 0x1895b4b484fca7ad6312a995f584624364255893041be108c15845849196908239a4a8b48f215621d912b565 82 0x100100600100000401 76 0x1000005114001a405001000041001] (by decide +kernel)
private def s515 := R 7 [T 13 0x5f4ca89d899ad646cb09be41c9788d9071be52833487a4a4bc8397ab8815f50d612942946697ab2837d712a2143335614144bc5751b0d318e334df0aa97e0ca97e34c8511e5e8cd494e1 114 0x1001006001 76 0x101010001014001a405000100010101,T 11 0x32ce154c888a1858d896f4d48c48608bb6f4f29a9244624b91ea3854d0cba864cc878a190f62cbb84cd8958d41 108 0x140000040040180003 114 0x400004210006941421] (by decide +kernel)
private def s516 := R 7 [T 14 0xb317e708dd0709666f8312c38d19bb0b717a47caab366ad6f16b18a2ec5a8b71e22f5574bc30e70a3617e0fea092f49ccb12721e46cd303f35630e658bf14e17e17ea0a4e30e39c598bf4bceb 99 0x100400008008030000001 109 0x80001942010d2038421,T 11 0x2662ce5d5d91792c21615d4b39797642a6ba9798144cdc323c4cc1089991ecb8f28c69bd39a37af292a196474b095a434a507d97959cb1884abe58581 94 0x481100100600000001 96 0x4000001a0040000005] (by decide +kernel)
private def s517 := R 7 [T 10 0x52c588db1ee312296c8c0a0b12d436c7b8c61b226b86372644d4860b86323028f21be31ea78fb4fc1231ee638558518db86c52e0530ce51c229636cd914f304a5 127 0x80000428800803 126 0x44004004000006801,T 10 0x19d2720916f4d48de86f8cb39ad499a26698b120df196c4877b3a4e5811395a46cc61d891de50d75 127 0x800000000004200080080b 124 0x4000100004104005a005] (by decide +kernel)
private def s518 := R 7 [T 15 0xf32a61c60b523e4d8e34bc2ee6f8f754c31c5c8b719e2d45e9252d6afa861c619a7092305f9e60db16a5d45f9824945b9c637d5f0e31bea9a660df54c97a6e0cb50c50c9f9e64cd471571ee1ba36c7bb760f75ad9f05b8d95b438d6b18558cb9a5e2da704d08ccba26058312559d3b 100 0x1000000400004004418000001 124 0x104401144001a005,T 11 0x7093109d99e0d2708f35049c8282b393717b50d895342fc71887ae64f44f59516b28261d7d54459c9c9415d44c5650b9a6e0fe67497a8659d69 84 0x400000000002000040040180002000001 94 0x4010040100421000690142100001] (by decide +kernel)
private def s519 := R 7 [T 12 0xc09651532beb888d92f5a436cc09690db5c533061aa65745d55f0cea362b55715f4941c2ab95332c55d2f504236ae8af8e15c432c97a82a5848c7daae58c5ad4b4e455c738b1a7206696aca9414bd51 124 0x400000000004084019 126 0x4920124930006801,T 8 0x1c6838d09ad1ad27c4f4aa85e54b59d892a69d9330ab9e62aea58ab93631d43 108 0x40000040050180003 114 0x404004610006941421] (by decide +kernel)
private def s520 := R 7 [T 12 0x266182314a38bd5cc4cc618a9a82296aea8605b8cd5ecb893f4cc61862a82575610e110f22c43ca7282b38e08aeb226a4b08669020b72762e88d07797e328cd384244584cd2f525 84 0x10000000400040040180040000001 76 0x1010001014001a405000100010001,T 15 0x24a4cc18e58c878c31ba7d92559450cb38cf24ab686592f2da25ebaa7a05cb12b69654c463427a3f87992abe84cc7f12abaa821923dc7a8c324a1ea3f98725eb4826e4f5b90c925e2e482b92caaa212f212b387aa864f539 84 0x100000000000002000040040180002000001 94 0x1004010040100421000690142100001] (by decide +kernel)
private def s521 := R 7 [T 11 0x5aca58654991b20c51c264989132364a315b2d652c9368c56cb594b08eaf646c9d96b74c234302648d931470b466181b2ab9475ecc48674c9132a8830cc93125a46c9c257d63 109 0x8000000460020080101 99 0x40008003405a108001,T 9 0xb28999a643c5f8569f60fb59c929612aa5582ad771554ecca93e12a11e5549f99a5b8e49911556b4c3 64 0x1000000040004004018004000010000001 76 0x1000001014001a445001000041041] (by decide +kernel)
private def s522 := R 7 [T 14 0x11b19e31c5d895078b92094208558bb19e31ca31532d258c678bb1ce1be5b8f225567087ba2132da9610df26a54c7991d171744b08f12ec14ae485d12a6385590f3a2584789966d8744990c716e3c4a50a98e3744249f2ba86787a91f2348e89b9f20ea4747c88d74418e54c87c1211ae88921de2343aac23c4bf 86 0x140010010060000400001 94 0x680100100155,T 10 0x19630456aae2da266a9957189182265554bc2fc5d98d2aa55cae8ab95d384554ae9ce9283d834c450f61a5531574bcf3 100 0x1000000204004418000001 88 0x4001904001a005000000001] (by decide +kernel)
private def s523 := R 7 [T 11 0x18b2a25342f662cb727216f62ccd85489f21ac999630e2f6bcaa2316a6ace0ba99132d772f618b50462d872ba17b6a4bb9815e5674fcaf81c2d49775043525a832da92da5dc9961c59c8faba30d57 127 0x2000008840803 125 0x101014901000d003,T 10 0x1722dc5e8db04491a137234b905a571214488a32941465c9392f4bf0b933c0812bac49992641e5690a32e4c5 112 0x4004018081 87 0x20080034a0a008209249] (by decide +kernel)
private def s524 := R 7 [T 10 0x285392f22e4228c48b219115370453dad30ab48b983caf659ce09ad30abc81c87111a704d68a7b0a9c9020b91124e48118732a29c7d97916599 102 0x1001016020001 84 0x100001004001a4050050001401,T 11 0xf32462643cc6588b12329c5cc83932b583d4cb1a648c79a821e648d5d0d72e641d3306984cada8d869a66282595273ec24e7d87aa3e35cc3 99 0x2000040008008030000201 100 0x1000001084001a405084201] (by decide +kernel)
private def s525 := R 7 [T 11 0x82aa2504a68a0a8ead8a894729ab382b4d12669e92509dab627aa889d93327aaa94b15f2822b647d51133554a694b62cab14b29a23e4943bd3d2ce4e83bd5f282544a694b2ad7d 117 0x80000000600200881 99 0x400180074018004001,T 9 0x27c5349890516129ab289d8ef29a27e4c478acac49460d229ac491e0ae27c3496e1860691e26e5915944ed89069414ad 92 0x1000000000400401800400005 76 0x1004001a405000000000001] (by decide +kernel)
private def s526 := R 7 [T 12 0x38c32482b3a192384828c69331b2e49b30d91ce38471b0e2764159d1fc2646c88914c32443c9b93d334629561b23746f8e34bc1c25a8b1192314d7 127 0x20000000000100800803 44 0x40100401004001a40508420084210040100401,T 8 0x504a69570c39793bc71a5e30643c314365672f297a9e30e574bca3e2ae53d37 117 0x1800002200200c01 109 0x100010901000d0030001] (by decide +kernel)
private def s527 := R 7 [T 11 0x53c1d230d270c362cb694f52c5346d8e120a29e88ab61ea18633c7aaa24f4a094f5ac1c24785b8e730c888dd58c2ac3dc6697a0b930d0516b16e7084189918a678a08c336d43 114 0x8004000003001004009 124 0x4010802000c001a02d,T 8 0x336bc864d796545f54f0bd986bb9031771775954b179179764595009d92b41322b4b937ace8b297d3a437cc397962563 117 0x8006600200801 126 0x404080000006803] (by decide +kernel)
private def s528 := R 7 [T 13 0xc91812124ed6522234e4ec67a3a2c647484a9a12515b276849795344ed652221be5e499afa475d50b193b23a6f888a4a4cc84b82125212a6864aca47488b5a2a213232458aca2768889dafa47599 74 0x200000030010040080800000001 94 0x10040008001000680340100401,T 9 0x53c2cabc9391892723eb7a30a1e24a8ad08f1ce2ec7d6a44453106311e4fc445552e41e6318a69ef35a478a69ce2ed09 94 0x800100100602000801 95 0x2088003480a80e71cb] (by decide +kernel)
private def s529 := R 7 [T 9 0x31617eb389289796b2a6b085ad5119b2e65ad5716f585675042c2a99570d19736a43acd19732d6cf8334a32a61ceb48fb62d675341b26592f09291b2d6a896159c2fc2de548d932c7daa657d3d 99 0x2000000008408030000001 109 0x1843000d2028421,T 8 0x1328d89b94309515a2648b141266264853ac5ac5389914350457450d413ac50c97a12518508ad165254cd 100 0x200004004018000401 84 0x1084001a4051842009401] (by decide +kernel)
private def s530 := R 7 [T 16 0x13d186b195b2463365344b8a789b9c13aa7a5cd0b51c22dc659077f4f28fa0cb1ae754939e9584c50db1b256870a4a1ae9e94a2c216630d5b169109109754425fd3d2b0a8613a4dc788ab58cbb13d28e2122655b09b8ab29433c838cd1565da8648c8db022b648d97 94 0x800000000300100402800001 104 0x10040108020004001a02d00401,T 10 0x20a236798f519f2de28c28c7f14720e5acb0a663d4d30648d34ec325331f6738828585332ae264849626f8618ba967324e3 96 0x40040180000001 94 0x8421000690142158031] (by decide +kernel)
private def s531 := R 7 [T 11 0x11a64889037b4626cb09720b51ba4c8890dd3241bc4d9612e46d0dd13a2d445079192624584b90c438c73835de534626c6e96134c50cf71251e65a8658f32eca9 112 0x10000000000000004004018001 94 0x8421000694142108021,T 15 0x6b91f15d50c4245682fcbd8c72de5d4ab8d7425b5322b3b1217b2ce84850d4f266425fd4225756116f2ae2c253d3f0710b91aec4aba29e50d7b0ad11e26488acebc939 74 0x100010010060200400100001 96 0x100041004001a4050050045] (by decide +kernel)
private def s532 := R 7 [T 8 0x811760fa1792fc752641e639ca941459c2ecdb0f52aa5f9050bf20a5083e8e49ea5491a19638c28c3cace07d28c3caea0c71342dc758fa828638cb36ca5 108 0x500040040180001 74 0x68010010015501001,T 11 0x1064e89b2145688d04d90a2b43107190a2b44697a10a2c4568da062544309021a72f6176b289f3ac2b4f71c615a7888394337c95 92 0x100000400000400401800020101 76 0x1110001084001a505084100000001] (by decide +kernel)
private def s533 := R 7 [T 16 0x3dc5d8d727e2f45f8eb222385711715e4b48c49810d31c2b896912532a3ed6d54c2f44958917938269435c60b12698548d35ec3945e9c2a682356d1812d27086b8c11b64947d96b34d55061d893326055517f54d5f 124 0x4000080000204004019 88 0xb24c001a004000000001,T 12 0xb5982724979990e696d2aaae8a69f64ccb5b122aa37260cafaca1f6a6af216529aae9791f65ad5127224e62d41 113 0x1100200200c801 126 0x24110006801] (by decide +kernel)
private def s534 := R 7 [T 10 0x24a16e234ad18a0c52b45e99a15326c234ad294b681c46e97a36a29a3295a17a10237541222628a524433c444928ad504528bd12f0cf17a2ec7193b1ea5f4cd534a1 114 0x40000001001006001 44 0x1000001014001a40500110001110101010001,T 12 0x53c9b94d098877a868891b1ec0a750c8d92362c2fc5389b4cc535a11b6314a30a717e236598e32dc53453ca6a0a2f4ad 84 0x1000000040040180040002001 76 0x1000001014001a407000100010001] (by decide +kernel)
private def s535 := R 7 [T 13 0x24e41855d2f24e598d305ad4127a939475cc17e7092714d1be494c38a394d5ec24aa393d66c4f4a6ad60418ab17e70a8e55c93b465982ec4986357c9e85954f544312af92f5357305f926196418a360c3246284e8b53846e8f534d1b 99 0x100000008008030000001 109 0x80011942010d2038421,T 10 0xfa2be5b49e9512c2928584b3032a4a5f89b5044f4b09435741572fc851461662fcb74cc2eca7 84 0x10000000000040040180050000001 76 0x1010005014001a405000100010001] (by decide +kernel)
private def s536 := R 7 [T 10 0x74453cb690e2cca682ece518a16a708dd6a45dca687094d6a410e37d9b2fa535b92e42ee5483945d8db66c5f9772e5990c10694a53165ddd13525b4a909fb4e1be30c888bf2ac5e94d2e589 127 0x200000200000c800803 126 0x80000004000006801,T 10 0xe123a448a08b524a648a7a721412f2318a52d65c89191b2861ce33c6d90f5ac2363589f19568c5cc4e2865ac6d27256c99 94 0x4000002004000300100400800001 104 0x100060004001a00d00401] (by decide +kernel)
private def s537 := R 7 [T 10 0x17d53c9baa2286a0848d754f42be50cd297d5049c8654ceaf21b6beaa2ad82f4bc97d5041956d4bc99117f28ecea86111654654be9ad5e4c888db3aad86d4bcb2a5f54f5456b 117 0x8000000000000600200881 126 0x210856018001000680b,T 12 0x53c9b84dd652eecb8a3891b2260c47d4b088b22ec8989256b428e235ad2ca1eebbb2e3189891f1ad13e30cbba9e5849b91e2c229ed68f730664453c370a7b5a60cc88c62c24dc8f604494b09ce18162555 94 0x800000000100100600000003 88 0x8021084001a445084200803] (by decide +kernel)
private def s538 := R 7 [T 12 0x23a1565e8658cd31433c6b9e223a3c4534c51826f8a0867a3a23a19518cb5a824c8b297a6e8a98ab95313d2e654c5c92732a52a820ad2da52aca1d5254aea9a1ae304678630692a65296b2f4d9 99 0x100004008008034000001 109 0x80000842000d2028421,T 8 0x664bf9671335ac1a650d6b0c938e6cd730d359d3b0abad633210af0991222bab161e13f2488610a536577 124 0x1000000400404004019 126 0x440044450006801] (by decide +kernel)
private def s539 := R 7 [T 13 0x6281b24b83f99a2eca713e26c0c2929112bcc91820e13343648498a48833a248e718933a2e8a0aea151654be941494c91223041a49c9093849d0998a09ea15e468578bb17e4e99230485 34 0x10000000000100100600008000000000000000001 64 0x100401084001a405084000041101401,T 10 0x1070d2b48508811629c82fd892721b7316475892726590716e448b09632ae41c27c5f99631641ca30170fb0b421857d89102445612dcb9 94 0x2000000100100600000101 99 0x2108003480a31ef03] (by decide +kernel)
private def s540 := R 7 [T 11 0x2b4baaf20ad50ca393f624c083645cb12aa82b54f5a42a69983b24795266543199152a7ac22c26255115506daae54d3727e54571 102 0x1001006020001 82 0x1441000691140140005001,T 11 0x31667435218e30c788f31dec2b1630a0bf325a93154f03cc71b5668461c878e31be315836a438d9d50c424ce9851a76a567 117 0x8000010000600200801 126 0x400554150140006803] (by decide +kernel)
private def s541 := R 7 [T 13 0x1a507262597169322e18a52a2286544710718b93341be5c9b23c40d261c6318733cc923411a294b909d29c324b31ba3f87d8234b91ba2fd412126986f9251892d2585093844148e84759d504c5 64 0x80000004004018000200000000001 74 0x40100401004010842100069014210000100401,T 11 0x17d28216d544b09816a45b42a6ca94d544989617242a2ca97d1615059902e659d4d2145487d724084348b191b1ea5749f90222454b5a4f589 92 0x440401800500001 76 0x1000001014001a405000800001001] (by decide +kernel)
private def s542 := R 7 [T 14 0xa910a0b7504829891412145748291d26415d195b50faa691a0995349d0490422141d446a8241417e2ed412362824dd0719e36c992542ecb695f2c64fc999612ae4c4678d70cf1b6548b0899254a5 119 0x80080301 86 0x40100069015014411501,T 10 0x6084c8c78a9112cc8d91572a6c49e60c12c65bca9b12544b8a9a28229e9985d9e636d2f0c49d64cd07 127 0x400000008810803 126 0x4024004820006801] (by decide +kernel)
private def s543 := R 7 [T 13 0x998290ad1841055ac998fb6747d14d2fe6151f1075b49e82faa99573848885d8f718a5e94d4957117d2da2ca5b5530fb24a1f6495ed125814495d55ec4947dae2a886152527a50d41 84 0x10000000000000000040040180040000001 76 0x10101011001014001a405000100010001,T 13 0x29a50450ca793720e2f22ce53d416cc27e4cd4326e59cb6bea196e4838d432ce4dc83b3a3f86d8cb14f20e3f89c822c38534ad12727e839391a422ca58518c732d2f 84 0x40040580800040001 94 0x40000401000690140140005] (by decide +kernel)
private def s544 := R 7 [T 12 0x334188dd049062d89811823623049908513a071132be9ad14a628799470f352c3146b8c755cbd0d71b66687998284827aaa94b3cc132aa94b4bcb0b3204cd4727652c9e9ae34cf30b195f1a631c7124a2b4e70c1374c9 88 0x1000000004004418000000001 124 0x4001104001a005,T 11 0x5ac50c5f9955a42e2ab96b6140f550d950f51b62ec719051ca6b5711572365ad8517415746d95167362d28829ed1673b2805955e4362a1ad21be16f57d1b1872e2ab96b614ad 102 0x4401001006000001 126 0x100401004010010006801] (by decide +kernel)
private def s545 := R 7 [T 10 0x3dc9895527a29ab08c59ae2962aa9d869a6683829a698ab4cc58c999b69b82cc518d34ec28d4b1b32f691ace1336944e5b31535ed4f 94 0x20100100600200001 113 0x802000d203843,T 10 0x28213b20eb795f1b530ab1afa18d3061c63ac7da1e1d697aa65bc3ac9fac6ba84bc8393f52c7d87593f58d6d 127 0x10028800803 126 0x4024044820026801] (by decide +kernel)
private def s546 := R 7 [T 11 0x14f3ac619331b60bf21e60cfb1054cc1ce2f4a7a460b630c6e9f64cd612dc20a9190f24e1a91422dcb3a4649c36d0f5d458c59d2321e49d6132c16e57d7b2a658c282ab94b17553cafa462963dd2714b1ba34c6b8db4ccf3 98 0x40110010060000001 96 0x4200001a0040008001,T 8 0x1361372dc2d4a7877986979d63cc4bc9f8979574dcdb0b120a5d4186758f74bc744b1a4e4fccb 127 0x100002040008800803 111 0x2404003400c001] (by decide +kernel)
private def s547 := R 7 [T 10 0x15f2aa68c15561d8919f31ac08b6aa20971ba688c31be4256954c3e45b5892125050d0bcade1375bcb596d5445cc65cb6b6e6343c43c48692e2da64b52b282e6688c3212b496d54d7b 109 0x11060020084001 117 0xd45611,T 11 0xe71ae928f319624a32d5317b57c32c6ca5e48c41c39d2519610952c555334bc39c6c873996a995f14b2a29194a1574dca98aba7e5451d 98 0x4000000010010060200001 96 0x5104001b4450050041] (by decide +kernel)
private def s548 := R 7 [T 10 0x1762dcd90e31be2dc5d99a2f26985358914d5e4a09922da5e4c51050cd1e6c385d8c539261cce8a61763d4d99c933a61c7f0cd192314ab0bb4bd99 64 0x804004018000000000000001 74 0x40100001004010040100069014210802108401,T 8 0x2662ec52ca3a3e17f545250b494157c32ee297f544644b685eaf2b28b2a8ea18a1867aee1862da64a0e1af31c55a8e39d4f 117 0x8000010000000600201801 126 0x8424180010006803] (by decide +kernel)
private def s549 := R 7 [T 11 0xf09c16249c95112f6042ec6f8e116b30e2f668c6f89db0ebf9961925c4c09392a28f8999ae17b26c5b85d8d934ca89f6dd8708df0cd47c3225886c88d16a2f52f1ee334cb0b119a7d89193335d97 68 0x40000400401900000000000001 95 0x8041001249800340088040001,T 11 0x12318ac48a596b2de1ce4bd7b16765c1c6b39576245dc7392357d4d14d2ae57c6956726253d410a7ada2cea6a3a0c153429e6699224a6f43e85d29425e5694d47565 84 0x100000008040040180000000001 74 0x1000000040100401004050040100069014210000100001] (by decide +kernel)
private def s550 := R 7 [T 13 0xf51c6aa82c46db2259c2e54b574554ae91d28e27ea995f5c4c097904ccb5b3a634c2aa651c59cb5a962a61f65e4b5a96b282d47baa6b482dc36d971c67d8a5af261c34cafad6aa89d9530cd3ec5e54b54511 124 0x84004019 111 0x11a4a90834008001,T 8 0x1940eb6a794b685d458c44565794e68ca2be1359d06397553c4d8e35b4a5 108 0x100000020440040180001 74 0x40040000068010011001511001] (by decide +kernel)
private def s551 := R 7 [T 11 0x2de2fc708cb54c54ca88b73ec2f2494ae8fb2d6ab8cb9c12725a44946f8fb624a8aa61872bac49512d2306bcabe8d90f0779511d638d6306f99638c75aa61952f2538df46d2f 124 0x80040004004019 126 0x2ebb0006801,T 14 0x799432362ee18235cd69773363d8539620ad3349e98639cc70568b393d5acbc9162645387b93d30cb308d2ee39cbd09f9e686879835cf750c14e588c346cdb 100 0x40000008010004004018000001 124 0x100024104005a045] (by decide +kernel)
private def s552 := R 7 [T 10 0x4349287091d55458d4d0b11eeaeb12266494495650a32ce27657cf757438472a9ac08638e11ca19a31cdf0fb35d511552ca5f5390d71c236541 68 0x8000000000200400401900000000000001 77 0x800000000004822000d002201000000201,T 11 0x9b1de6d8bf1275d4b398215215ae88f11026c8869ca312312389751822b4cd07d9be35a5d4f310f32cc5 127 0x200003000800803 88 0x804104005a045000001041] (by decide +kernel)
private def s553 := R 7 [T 12 0x14310f17ec58b49650320bc598a78bf62c58da72e453c5f8b2969664d39b531c16e49cb2a9e2ca5355b46c2d6b4a6e0c3166ad94b09b966b58558b958c2e4628d150d61 112 0x800000000000c004010025 124 0x42108020004001a02d,T 10 0xdc96911608b0fa5281a87d2f466a4a25e43c8d91f5042ec6790526eae89d93723e538988d716647d33 84 0x10000000040040180012000001 76 0x1084001a505084100000001] (by decide +kernel)
private def s554 := R 7 [T 12 0x2463dc972ba46c2d43ea4a8fa956758e51c635d4311b1f93ba1554306d2eae09a61cd35a5c90d1852cef48b3bb26e4ccabe12a2fc669de24a1c633c66aea534e1 124 0x100040080004004019 126 0x4140044510006801,T 8 0xf52343d57d32a11a2c262a0a18a375110dd1b22ce584c550424a32d3b1ad32a978494f329654d1f1254dce1 34 0x10000000000100100600008000000040000000001 64 0x100401084001a405084000041100401] (by decide +kernel)
private def s555 := R 7 [T 12 0x26e13a2ce57cb58cf16a8d8e31c93529b9922d62964ccb394a48c4dd471552da648214dd137274996640e369c378aa9464e8378889465a8c50cd1c610a9b91218655ca68c51ce38c9b99218a33c695a458425ca38c34dd09 104 0x100000000c00401002101 99 0x40008003405a108401,T 10 0x6db620a535a6189961c08a175dd19d2aa694a5181714d6ad614e2366188dad6ca83ccc118a3350915317346cdf 88 0x1008010004004018000000001 94 0x1041001681140000041] (by decide +kernel)
private def s556 := R 7 [T 11 0x1952e41865489c9723a830c679522848d1890ad2e4548d697d32a9c94a1852c29c9621432e42dcaf93f0972e4568b595727e4e4a11626389783ec95082528ad0ab1f625cb9162618a18db33c99 127 0x200800883 98 0x40100068014005015,T 10 0x4c84c8a9624bc9390f11ce38c54aea05aace60c99272518790a91836642d4a0a7258854d3f2864dcdb 110 0x40000110010068001 108 0x1002001a0040001] (by decide +kernel)
private def s557 := R 7 [T 10 0xbc8a90699026e44c91a0396e44c89b91f32450ca8bea1323259b30c1ca2f4638a978c71c618a966cb113317b65c6c56d286545770bd1ca364e7 127 0x800004000200080080b 124 0x4000100100824904005a005,T 9 0x4db1210eb08710c31b61c651a5e1313ecb594f0559f653cb5a861692e249ce34bcad0618d33745c4989c61315ac1b6c493150cb09f6608b588b14e424b7 94 0x1000000100110600004001 88 0x1104001a005001001011] (by decide +kernel)
private def s558 := R 7 [T 14 0x58830ce99bd1cc2ec534b190abd8a09ee11e6588296a6482c4a333c2e2534829332c6554c91022c420a6484a9322c4eb0993d4d31891022643dd1d0f75043b262c5d9328288e9052c4df1331f629a918589054ece7 98 0x10010060000001 94 0x8421000690142158021,T 11 0x9c8a5a821e1382505891256454d14d189392a0aea0e353435c658c71f63754b14b505790878d35e5650bf20e1ba7193d5442f2538a1a823ed69 84 0x400000000800000040040180002000001 94 0x4010040108421000690142100001] (by decide +kernel)
private def s559 := R 7 [T 9 0x4f571099a7aa08b2a6214ab08b497119d3522e2575615348e86594a7a8534a093147c65897a9e25e53ca693150cf311103196b17661a0a282414990cb294fb 84 0x2000040040180001000001 94 0x4210006901423d8021,T 8 0x3342484e831092d884e849544275811e217a14a2c45e9ce3cc8e85b55128e52c49d5538599 99 0x2000000018008020040001 76 0x1010020004001a10d004001000001] (by decide +kernel)
private def s560 := R 7 [T 11 0xbea8616e4147b8bf60d87070a8640c79af618750cb595f2cec58be90f1336a49c8d490f664ba8c1af6bb859d232d69385e8cf1b5306306558c590238d3909c9d9294709b214a16ed4af26243aa6f4f0b3a19e2dc5a8bf624be9752e563 117 0x800082600200801 126 0xad0000006803,T 9 0xa89e5294c096d1b92fa624b90c12a2272e88c296d6e4be86a4b6a86c4aa62362fa6254357c29e43c9e8b594f50cc31be21e39c8393f3652f 76 0x10000004004058004000000001 112 0x100005104001b405001] (by decide +kernel)
private def s561 := R 7 [T 12 0xd72e69e81a28699932e62cd7070a1a3325c9535cd550b317217732a5ad8531e0bf2d2999932c6b8ade18a272b68e14340d768cc994634659b160d91822ec5fae20cd2ca394fb90225cb9b0a4357d0f754d5b 109 0x1060024080001 117 0x4000d04601,T 7 0x6d431456b52a18445991952fa625a959c3645c9a11c539ac4870905665610b91ea2fe5dcb3b126853d 76 0x4001004004018004000000001 124 0x41100001004001a405] (by decide +kernel)
private def s562 := R 7 [T 15 0x50cb195149437c618e74e5ad0df18e6449c8668b9585650f71bd244314f513b2ae4e4a78df1763dc6297b27e59cb914f1436f453dd52ca66a9a07f07ad989c8ad2ace48548d95c595 114 0x4000000401001006001 58 0x4010006d1140000001001041001,T 11 0x6582d4888f36447b9671655d54f19b16f2cec4aba1b6312659be1e638c32d671a92c65dcc59b614a2f4728dd3dc66cc795f5d579 127 0x2000508800803 125 0x8000000801000d003] (by decide +kernel)
private def s563 := R 7 [T 10 0xd321e374bea8226e1795bc6456350d4d0e19816a44c5972e615750ca594d5e5650998b2af24254310952c634b297d50426484a9ab08b297d5441793254d05e5bb30652cc9162b291117947555 74 0x10010060000800000001 84 0x401004010040108421084001a4050840000401,T 10 0x3c59d57cb183328897553c38d63187266424889b12eaafada0c30fa346425fd1b179456b52212c88d89895b5650d38e36a4ce84259d57d4d 117 0x8000000102600200801 126 0x4004080020006803] (by decide +kernel)
private def s564 := R 7 [T 14 0x17d2ce5e44cd7717962d870b91965dca7af606b0d71962dc5f8e319ede9a33642658917b1ae2fc5b9511c62b4e90e49b967430d892e5631630993526e4b93125e581 117 0x802002600200801 126 0x80000006803,T 11 0x14d1117e4ec9b92344086f87d214c50e28e22668894d2840ca388488ba214b115d29e4ccbd 112 0x100000004004018005 44 0x1000001014001a40500010001010101010001] (by decide +kernel)
private def s565 := R 7 [T 12 0x529b531a36a28635cb3b12504e10cd18d385110624a5132608658f1182264c508d1ea7085b881222384de9c50f5182ce99aa682c42e9dd2945682be34c6094f3ccd71b638ccd1e237565 84 0x100008040040180000000001 74 0x1000000040100401004010040100069014210000100001,T 10 0x48c999f13be65c504f520e1c29e8928708d929431c7393a2864ec638e71ae7a8dd1413146d15115177cf885f86565c8389c9ea4f481 109 0x200000000400000060020080101 74 0x401004000800100068034010040100001] (by decide +kernel)
private def s566 := R 7 [T 10 0xe30e32dc4fc9991f3cc2dacb9851895cc59cad46c4fc9993737c0d2cd83d8696246fcd685bb12588e713723e61a0e0d947c31d2321e658f28cd0e55b561 127 0x24000200080080b 124 0x4104005a005,T 8 0x9d19a0851643094a1851c4248852c42a2584a51511ad184c50c299631c6293a15e31cdd264274928ef14a2c46c4cc95133489 112 0x1000000001004004418001 84 0x10001004001a0050000010101] (by decide +kernel)
private def s567 := R 7 [T 8 0xd29854c46b4cd167286ca83e83eb5265466931234334d685457d2ca348c89ad13f1866688a2a22cab096728628250d3117421caf89296d2ac5453b23511 84 0x10000000000040040180040000001 76 0x1010005014001a445001100051041,T 9 0x13953c50c9e94b127286a7ad609761c2a25c8e335c4f5771ceb185dcd29932c66ad51302ad856d512f24e55f 117 0x2000000000600200881 126 0x4210842008003000680b] (by decide +kernel)
private def s568 := R 7 [T 12 0x5d40f926c6592e31a6baf22a2352614dab025e4544614dab020bb2122fca59aebc9721724cc5d91116a5e49d62c2f4478c29792e44e836a5e4d72ac4785b8ab11e2748d0cf18640ca387eefafa2a20e717eba94d604f10c788b35ce3 117 0x1004002600200801 126 0x124880820006803,T 9 0x445550c716e2f4a7a9a0c737c294589f65ad65052d67614b2a8216b2be4bd051a519a615411812eeb2ac232a0d93ec588e15956d 114 0x241001006001 76 0x1000001004001a405000000000001] (by decide +kernel)
private def s569 := R 7 [T 9 0x2ca111165ad1a719163451925169272e0853d692ea594a8b5a4085292328e444444919471b44e4a394f205990e313a1b44943112320585 112 0x8000000c0040100a1 94 0x40008001000680340108401,T 12 0xd4862ad22e48484496914b3644c8708e327438c8779c50c53c8713a1433647174420e38d5513b4c452d4f12347c156758e31eea199214b50ca7a9a1652225354b07baca23ac187ba9aa1af215a30465c93a0e50d37 79 0x100000000000000000800803000000008001 89 0x1000010000100401004010842000d202842100401] (by decide +kernel)
private def s570 := R 7 [T 13 0x1652045086cc608ab2e229ac88b8ace518568870ba14a4c4a352c41c888c108d2b4db0889226549897e1112863e8a5414d90c497130413b5c4b4aae41ca195a2cab09250cd1222b4e68c5534a9 94 0x400000000100100600100001 52 0x1014001a405000000010001000001,T 8 0x4f4659ad0d6b4e6e4ab0a50a73243a8668f72ad950510ea2ad8302c4c71a6728c11b24c86997b0cb1ae38d43195544bd 124 0x200010004004019 126 0x402092410016801] (by decide +kernel)
private def s571 := R 7 [T 13 0x36230aa898112520e7889b8ada4a5b42fc6ec33ca5bbe68907554b0b321c230ac086ec83b322f637c5b95f1ee56c6d91f62cbeada6486286e8da13a3746286e8c504aef862aee6acd10c525461c928c32f5a9 76 0x100000000c004010020000800001 114 0x4040080010006843401,T 12 0xb090910929a51d9706b8dd0a4e0b122c22c2c489db2e628764c4999352649691b2424e113d282af89e94149c324b49790c526551 117 0x80000000600200801 99 0x40008003405a108421] (by decide +kernel)
private def s572 := R 7 [T 10 0x2823ac2950928c08b2367b91a4b81323c8978aa4682a909294504998da5d8518a39272e64c89793d2ce92897a860b63d48fa361368889793d3ccb5 100 0x200004004018001001 84 0x1084001a4051846249401,T 12 0xa794d0db98b2ea4cd4f14357cad8a1a9a55851d6927a19e2d45ba82534b90d71de10c504a685a2c60b8a68a685a2dabbb4629a5891f2742d23d4c4a7a28649d4129a4e4c7 117 0x2004000000600200881 113 0x80010006001d006001] (by decide +kernel)
private def s573 := R 7 [T 11 0x1a7624b8aae0070ea1245f4c595627436c8297234e6bc5ddbb3166385a8cb1765d45c93938d4b41c58c2fa38c63ae21775f471af2a5818ebe8e35c5571933322e4638e34e55b 117 0x20000002600200801 126 0x240a0820006803,T 9 0x1311124242a46c98b2fc2665d85b9d60bf494a696134d370519662fd730d347c664648a92d2424cb 94 0x40008000100100600040001 99 0x10002108003480a10c401] (by decide +kernel)
private def s574 := R 7 [T 12 0x5bcaf82c62d48d152b686796b49cbd95f55c5943dc6daba1b6afa7e1723242dc6496a1ca2d56311b57d4105dcdb4cc4cc7da7e3125ec69a764bd4d 124 0x10000000004404019 126 0x20124930026801,T 10 0xa516723658cb4bba0ea2c6d69e60a567cb197733c5dd050cf0cf704dd834c82b861b233ca57346745686565c156568dd5cc374e30b13d595 102 0x1000004c01001006000001 126 0x4010010006801] (by decide +kernel)
private def s575 := R 7 [T 12 0x4bcb28eb18e5f89d04d94a2347a84e8594df234e12e41c2528698bf2743029e9552347a992192588589ba1ea294d903cad2162282494e12e465c2823b8aa882b98f517e648989b2424c5 54 0x10000000000080001001006000080000000000001 64 0x10040100401084001a405084000040100401,T 11 0x38d6917242432ed489db1226638c870e11c64ebce28653c2aea18b62124e8717441c2625552621ee6b891a3e1d63742e4e31eea199224629e55d3b5e4584a7865c63302212b5a86a68a393b14d5ad37 79 0x40000000000000000000800803000000008001 89 0x100401004010842000d202842100401] (by decide +kernel)
private def s576 := R 7 [T 9 0xc296914a1a51776160d16133af299a2f2de9310ec93933abdb02064932215b11ed0db1ced895a336ce8668d95856d 127 0x4000200080080b 124 0x4104004100100824904005a005,T 12 0x99098932a083b86c8f15849e8f51366f9330e1494474df9b139a0fa2656b11b27643d412662229287a2d627643d412664945316b10f1c62754124a4cc7f 44 0x50000000020000400401800020000000000000001 34 0x30040100421200690142100001004010040000001] (by decide +kernel)
private def s577 := R 7 [T 10 0x1612b658c8d9330d74143442acd91ae888b19752ca18a5556915b286b09c21a318664d5b1612aab1825cd120e2b456d6150c8d93336c2d48d9391475a453c60543584b18638e355523 94 0x300100402800001 114 0x4010842008001000680b401,T 9 0x7aa8255420e3ed410b94153d11f23648d5f091a3e53417e2dc659251ea8da7aab85e48e870aca3465ccbda9a2eaafa3643c5d4535911ad3028285bd4d2aec193d48d4f 99 0x8008030000001 109 0x84011d43000d2028421] (by decide +kernel)
private def s578 := R 7 [T 15 0x5ac5db125eccb8e155ca88ce9b354caf83847893a2543dcc50952b5310b98e132eab9532d21863ec87905544afa7a2ae47c8790725eb3838ccd0cd3852505d0e2b1667c8d0e15f443d6513347561 84 0x4000000010040040180002000001 114 0x401004210006901421,T 11 0x27c7391d1e53465842866ca963748b0c13ca24e0b42c88568c155624d952c5ad611653747d060b462863054b1ba182b094e0d194b34c608bb3245c9691073646f 94 0x2100000100100600080001 90 0x4210006901c21080201] (by decide +kernel)
private def s579 := R 7 [T 11 0x33c7893718a2ecc9058b12504b91414242e4838fb20a9c82ecc95e4167624c8a9a1434e498aea0da8b93848eb12645550668c5535790b91e2b28a689caea554b282ec78992315791b5ad 89 0x40200200c000000001 64 0x10040100401004001a405084200840100401,T 8 0xc29790d71661f4544b89c21c23a464a12558418930e930c6f4429664cc7998e272424a08c8985594a8853cf910513a674c91b21b252cbd5e4b9 117 0x8000000100002600200801 113 0x2024810104000d006081] (by decide +kernel)
private def s580 := R 7 [T 11 0x8882fce15341654c415498b2a2fab6850ca99be46ce134c10a174b31ae29cc70d31c25f82e9252c2444c32c4102585110a7986828b08f5534ad 68 0x10000000400401800400000000001 44 0x1000001014001a40500010405014100010001,T 11 0x15a728cf96336421e618b568c4e5b10bd9362ac38ccb1833ad4f02e5c93526c9390b916f3658937c163196758af1be31cd917d31437cc10db39579 82 0x400081100100600000000001 125 0x100200000800000004008000000841000d003] (by decide +kernel)
private def s581 := R 7 [T 9 0x1733bc9386caf616e3d46b8e757c2beb895d0afaae5ad6552c2c697aa22be33e6a54b14b2bec78cb860d572964bcef2bed18779515c54d 124 0x10000000004084019 126 0x120124930006801,T 11 0x2ce49cb29763cc29c5989e89b29e5d8b732429c11e5189f2d43ccb316e66812e1843a9661164eca59c65a8d921e14f24a5a892933234529765f8a7855d2529e66853976424cb 84 0x20000c0040180010000001 94 0x421000690142318021] (by decide +kernel)
private def s582 := R 7 [T 10 0x7d0b12142be48c9d93218a27466bba2284bc728dd2a4588cd0852741ca374a913a2da66bba0b12246c8a895213a374997145d 112 0x1000000000004004418001 70 0x1001001041000441000680140000041001001,T 12 0x7c9bf10951ccb87c97d20afe818a32cb71ee33cbd1a240c5acb389b16738c4798e648bd97d1a1326d487bb161eecb967534196638f91a23bcdf 117 0x8014100600200801 126 0x404000000006803] (by decide +kernel)
private def s583 := R 7 [T 11 0xe69c55a44e484ac25041c2b485d91d1e2b2b420712a223a628e15a59d05f8fb1c62e88d14a0f11f6e485d07f3354d0f8aaa15ae6961595891890519736742e48791d1a6e69255a449498aca5459502fce16248891d1515956d 64 0x200004004018000200000000001 74 0x40100401004010042100069014210000100401,T 9 0x4936254417aa894234430aa88a89a23146e86e9e24c84cc5f8df1a2c5826d512be2dd77030d5b2d648d512969382fc6d8d719a33d4b0752fa415515b4c9 99 0x22000000018008020040001 114 0x40080010006843401] (by decide +kernel)
private def s584 := R 7 [T 11 0x6392719a43c1f58907d142a082b4d31ae3646083e8ad27c092c4939182282569b612a1f44dcbd9852b4c31a4402744691616e4585411d414336d390c7584154e08a953481 92 0x1000000000400405800400001 76 0x1004001b405000000040041,T 13 0x16b5a16e2e87505f8ba34cad0a93741dd2ac4c9716b43a93a0e317e53c6c8e71e20a9744cc8f11543e4412b43642e2e29e510a2a84137595022b8a132d681e4ad0f1215953d41c69380b4cc89d65467a862a4a5 100 0x4000011004004018000001 98 0x100100068010000011] (by decide +kernel)
private def s585 := R 7 [T 11 0x778cb1c20d21656906d94720eb48f236436cb91690f23643846d972458b48791b21c25c8fa1b2624384b91841b6374628f52fad498516358499 114 0x20000403001004009 104 0x100020006041a00d00001,T 10 0x364788dd0a35ecb693616724aa08888b15c4264678b9414364102d695d2e44ca9a6286d8cf14d264589a60b9504b290549c0c129458aca53543 99 0x1008008034000001 74 0x40100069014210000100401] (by decide +kernel)
private def s586 := R 7 [T 11 0x3e8c4a122963481a45caf20cf1862e45faf2849810678bf1b2568c56248d18105c91a0fa62af217b4dcb384a85d14b7256162414631da92f2a893205d5a9624b917960505 96 0x40400040040180800001 114 0x410004010006d01401,T 13 0xe49511423041ea939a92aa1ea8f8aface4c4b69b220a2f43647394a534a908da3e59c29c5aa0e6483e9a90fb18a3047b8cb2362fc5a88f96739ca52625b499 99 0x22000040008008030000001 109 0x842000d2028421] (by decide +kernel)
private def s587 := R 7 [T 13 0x32a0ba1c460819634c62ba216e54c778e3196da999674ad071ad6554afb62c0838ccb87594eb5831c628cb2e638d6b30c57c6e9771e631cdf1731c67db120e36745cc71b121b534a6556b2ee3a669d5f2b579 102 0x4801011006000001 126 0x4010410006801,T 12 0x1613521c64f470b125c867c9990f10f764d4b021c641c9eb12504c906091a37462a121653248891d5e4424698c11921a657cb695a0c613c2449f314d9 14 0x10002010010060000800000000000000000000001 24 0x100001004001a4050840008401004010040000401] (by decide +kernel)
private def s588 := R 7 [T 11 0x71b62644cc8cc89cb9a316c8aea36a272c0874b22a88c29915f435c73835c6589d17a5c86b8e731d990b918ec58c69d12126557d0919ae3dc6acc738d79 117 0x10004002600200801 126 0x13c880820006803,T 11 0x28e2faa7883ce99766aca3a9a0f9544a394f58c1797ecf397614f2edab23eaf87382dc6e94d544c49812f2648d4985385650db14d38561 117 0x1000000004600201801 126 0x420080010006803] (by decide +kernel)
private def s589 := R 7 [T 15 0x20e14a2cc264db6c42dc798234f32ae2ce52cc1236458234c130c6047a932b585b466c1a6b42642b48b2945eaf21e60f3236b591620e6187b95327a3d45b92327e3147590f2ce4cb0e20e1621685510f104b68d69eaae854c628b71ce868c70a736cdf 100 0x8010004004018000001 124 0x4000100004104005a045,T 11 0x18a13e2f46199a3a4504db0b18e31512042eb1e1022f4b71b6282a39c215a384264bd1a28891d 117 0x20000100000600200805 114 0x42008801800680b401] (by decide +kernel)
private def s590 := R 7 [T 9 0xbd8ef28628e4ed5d1430ba9823657b5541aea18ef59446ca190f0d94ed6d1430d499124aa18ef2beb2850cc90ad364728299bf10e2eccd5b599 124 0x80004004019 126 0x44040044550006801,T 9 0x1349f864aca23aaa8a5adac489987b9675744756d0cb5358115d0d75ac7d8639bea887099514d33541 68 0x200000200400401900000000000001 77 0x804000000004822000d002201000000201] (by decide +kernel)
private def s591 := R 7 [T 11 0xd9272272d081726c84c982212648cd53429a64911555890b0941272a68a6aaac6876428684b9a585891736843ec9284e543425a95941822fc7d8e32e46c8718cd33a58498b124e57d 74 0x10000000000000000800010010060000800000001 84 0x1004010040100401084001a4050840000401,T 12 0x1723a4415c124e26ebd871abe5b4554c59de0c22be4a8e30bd3248d04711129ae68e30fc32c6e9091ca5349b8e62da3bc59 117 0x4000000000000008014000600200801 126 0x10008000000404000800006803] (by decide +kernel)
private def s592 := R 7 [T 9 0x30497b125a48903896141c5b84a9826c8c48711d9312428c13242e2764851431ae2fc4ecafa0e20e97b122e2b0952081594be86156b2f2c48b297d38539 90 0x20000001001006000800011 99 0x2108003480e108401,T 10 0x1791772be5043ed751855941c6615893365dcafaf29c82b48495d30ec49713222e638d795342c65cccb1b634d11 127 0x10004108800803 126 0x4084820206821] (by decide +kernel)
private def s593 := R 7 [T 12 0x3165ecb982ae5be1516f7fc9f0470bad3838d5d5ec30455996c1832cdf2123ed7705eded4065188d17b6547dad62de5ed53 109 0x900202200c0001 102 0x4018410006811000001,T 10 0x3ed31272ba86b5395e4624bc8c482d49b29ebcbaa13b5e5ad08d35ac2aaa0e7324774d69b23755d0bb9533cd61 74 0x2010014060000000000001 94 0x41001441001691142100001] (by decide +kernel)
private def s594 := R 7 [T 10 0x50482862b0e18a7243358733a298718e136623a415c90e361c44482b3a3f8a79472aa594335612ac1be658bb1c6978a3965105584d7 44 0x10000000000080400401800000000000000000001 54 0x100401004010006901421080210840100401,T 11 0x304c38d796630a509310c15545552314f4ec384c49514bc4f457d4f15f5550f0ef8fe16a555b312a30543 94 0x8004100100600080001 99 0x10002108003480a108401] (by decide +kernel)
private def s595 := R 7 [T 13 0x9991d0a990e255750d71967b84ccc136c4dd2f0c790d1965ec9f98328c255750cb4bc7b8db07baf610d26ea894129ac78baaa62ca5353f6e459 113 0x100200200c801 55 0x16088003400800000000000400801,T 11 0xdd1ca035d71302a39572a2b18618df54cdb0a58ce989544a7ac61b2a99d614f58ca983057952ce3 127 0x19800803 126 0x4004800006821] (by decide +kernel)
private def s596 := R 7 [T 11 0xa53242947a9721c2628ad1332c432e3d4b09be2d29289c9614249984ed4d2cabc878a820f537c544b4a4a32aa088fa6614a3750970481 109 0x400000060020080101 74 0x100401004000800100068034010040100001,T 10 0x529dd02285d14ace9751471471142e8bd615411cf3ca3748f8c72eed6846d8b0bd1ce51c5cac65dc9da9a16226e38ca30aa0a22144f9121a4214ba94d2e595 104 0x18000000c00401002101 124 0x100020004001a10d] (by decide +kernel)
private def s597 := R 7 [T 13 0x4127a4504aab12092625793521ce55457caa892064554f117919e609812a2648504dc8bab526484456528241450d4d5e479098aca504aa9b21ba4bc6992523e3d4a69414e453509 74 0x40000000000000000010010060000800000001 84 0x4010040108421084001a4050840000401,T 13 0x414888a6aa222233c738a6bf21ccbb8f514d19e39c82aa23f8598e32dc1721c45347f0aa648474b70aa678668dd4454312316b53c9e867a869385a49ca0a534c5 74 0x200000030010040080002000001 94 0x40008001000680342108401] (by decide +kernel)
private def s598 := R 7 [T 9 0xf72ce758c29552ce6d857ceb1c61be6dac61912ce758e35ac60c594b496754c60d471535aca69f60c3b16b29632ee5ad4b 124 0x184004019 126 0x24912006801,T 11 0x14323623473846c7f15635c19f21c4c93ecd831c8f93e235ad1ce30d6b0bf27a5e459c9ead61af574b5987264236b396329c998c36240c35d4cb2ae50d77 100 0x40000000010004204018000001 124 0x100824104005a045] (by decide +kernel)
private def s599 := R 6 [T 7 0x3344a99930a1d216a6285299a828534a0a4629a16a8e8ca97750543084a9a414a0ac66785a8ad0cf36511 117 0x4000000600200805 94 0x40008001000680340148401,T 8 0x62cc29631395944e5750c91b2b88ca9272c64743e46491d62c53c939956643e46491d69d79 113 0x1000026002008011 126 0x10124080820006803] (by decide +kernel)
private def s600 := R 7 [T 8 0xc514d15d60c2bc4c85fc993156728c53c8445ddd1282b195f2ba82862d5d17b272b195f0ad594db 114 0x4000000811001006001 94 0x400c00000680120010001,T 13 0x8d90f0bb1ce38c87ad630c7d92526624a26c718f52c223643c99b662fa5b4ba87aac2e488f93b23643c99b3a3f838c73afa424ba9611b35949513d2c22c24dc271612544f47f61c4cc6e91f23a3cc494849333852f 84 0x1000000002000040040180002000001 94 0x10040100421000690142100001] (by decide +kernel)
private def s601 := R 7 [T 9 0x1513cc8d87d8c355cb08618cb0758e34ccf30fb46c30e8d93326e6faa611b4cc34ca89be33a5d4fb51c0b146d95083b6268c46d9530c46c46cc311b29d7911b37d5f 127 0x20000200080080b 124 0x20004104005a005,T 8 0x5d432cf725e1333047b9b624e5d457cf71b64bc57cbf8afb025d45357b59de512f16f2be7b84ccc136db9 55 0x400800803200400000000000001 66 0x2c110006801000000000000801] (by decide +kernel)
private def s602 := R 7 [T 12 0x2864bcb085c9be0bf1ae2dd693125e431ca91891c429eb49993122a4624710a90fb1d636d250e2b0839465ad2624ad7745857d0b490915f624891092f23c8a9174cd 127 0x8000000800883 88 0x1104001a005001001141,T 11 0x19a3045f8d92961b211c08eb09556bc52ca717e978c3a4633a55417e70b0e55c51ca094b49c918a6a5eb989e8aaa3649d971831ee4f4b09551554bd7f 99 0x400008008030000005 109 0x84004942004d2038421] (by decide +kernel)
private def s603 := R 7 [T 9 0x849111852e66f90751c34e322be8c1af29c8315792da88a9e15a38c6442dc6b9b133abc87199762511073af217b5e5a7362067946d18e30df60d8941d5d 127 0x10000048800803 126 0x429c820006801,T 10 0x5e8cd14a0a5424cc93214f4bc424dcaa657ca915308d4bcaf9b2b093130215d584ce832cbd5d569 112 0x4004418001 100 0x4004104104001104001a005000001] (by decide +kernel)
private def s604 := R 7 [T 10 0x3ec6291f33a645b919d31a695c95846c49299519d1ad32abd8caaa641aaebd22a632abdb72505692011611615eca9b7272551 64 0x40004004018004000010000001 76 0x101000001014001a445001000041041,T 13 0x1511515e455ca88a6af29288388f0a511ef78b292f0f21344247d94a2ae47b862d2544b2bb2179594a896965d430afaea0b951d652d25453117924a3ec99a6e1334ec70c73a8e17970c5d8e75956d 84 0x100000000000000000040040180002000001 94 0x1004010042108421000690142100001] (by decide +kernel)
private def s605 := R 7 [T 9 0x3642c64590f68c15a728b19b2a08b517b0f616a3cc9b15632c43caf9d6a78664b92720b560cd90d9624df027ceb1be6c8ba97d31437cc10db39579 82 0x80000000000000000000000400081100100600000000001 125 0x200000800000004008000000841000d003,T 10 0xba9690a195f5a4a08b69b92d2a8afa19643c2f2605432a25b47f1431814dc9b15b24a5b52759419e2ec6592550c5a4bc9362f2388bc9693154d 100 0xc004010020001 109 0x84010002002d8168429] (by decide +kernel)
private def s606 := R 7 [T 9 0xb69391791f6a183dd9555c3bc5b8d316746c2dc9395155c5747da864e5831631674e42bab394b46c5b452c7b8b1575430870870a2c189955d89 124 0x10004004019 126 0x482092410016801,T 10 0x2a45889890f1371ec4dc368a9102978368a9504a512f1e644423e5790f18e659ba08f996368a90b32049d0848b2204c5 76 0x1000000004004018001200000001 114 0x4210006901421] (by decide +kernel)
private def s607 := R 7 [T 10 0x2d0ea1b43e9051252d64cca513a2c25343e96b24a29c9999a11f34c47c4da36236598f31c65a85b85d8b316e64811e718f32cc5b99a236678a68f316e11a15d1f5052ec8482c2a093b49c5188496b52ccd32c7f 84 0x2000040040180010000001 52 0x80100001084801a40508c600840000000001,T 10 0x9506512af2854c4d12ace8c558451c998a39e621c6794d4949b8928a5ac2b68639750e24953d 82 0x40000000100100602000100005 80 0x1004001a44500500014001] (by decide +kernel)
private def s608 := R 7 [T 12 0x5288d0e519aee85a9f51dd3ea3a87b83248898e43c75aea5284186d13257c8d6e44948883ec608e329575684132d88afa4a4e488afa18244565 124 0x100400080004004019 126 0x4040044510006801,T 13 0xd0ad660cc485f8db16e38c6b858b8a6e42c454b421dd38a4c8b16045ac7db12da88048b0490ea22dbf16e38d850738e360caf85bae26258d 94 0x400400101100600000001 96 0x4104001a0040000041] (by decide +kernel)
private def s609 := R 7 [T 16 0x5885d933262628890f31ba648a69520a69a63749d14d314444b095213a4487a8738f52d4998cf26e4145b8c51ba204c97e42a4448c906409216a4145d6748894d2c23c82494d14d584b9 112 0x100000004004018001 94 0x404000000008421000694142108021,T 12 0xa893b28e52c6693929e24e51ca58cd272e48a1866a3e23eef9c91fc324849391472664748493977c3248493982c51c93b924a8584618cb3ec4cd1f0a92d25fae215a32cc1 94 0x8000100100600000001 99 0x10002108003480a35ee01] (by decide +kernel)
private def s610 := R 7 [T 13 0xb48c11726a43850907090f6a4b48a3b121c238c9d0e321de70a5a6220e38d5515153c52c828f747c3ac6e8e31eea199228629e50c871092742866c8e217250cc97442869183dd43296b28a79434ed791611751ee52d430c120e35d4f53441c9993b2e617249d6b16b50d37 79 0x800803000000008001 89 0x1000010040100401004010842000d202842100401,T 13 0x28208335ebc98b06b5cc5953718119aaa8938b759c9e992152152648648b3952608938a9364a51552ce8e905 74 0x4000002010010060008000000001 94 0x4010006901c2100001] (by decide +kernel)
private def s611 := R 7 [T 12 0xd728630c584af95118a2d25886389915649c4ecc50995442149dabea0852c8793649ca8aca09d2f44c8b1534e71430992f42f2a78d723e2d2a1a8217950c162a1a6eb285e543534cf 117 0x600200801 100 0x108020004005b02d085201,T 8 0x1412e22821324ccbaae2282fa8ba1392fc658678bf1962e85f8cb115ad01e65aa365f8cf1a632d95 84 0x2000040040180014000001 94 0x1000421001690142108061] (by decide +kernel)
private def s612 := R 7 [T 10 0x51cb58c61a22d435c570c691849cd724c6d84298d1625b8a782d54f2aa918578c958c2d49294156c35c8fad64ccab049d4129eb48c48c299147c4f5a31855dd5103a595222a89475b4312b19035349d 117 0x100004000000600200881 99 0x82000400180074018004001,T 11 0xb99d654cb185aceb2a60c116a6996d2a22a4fb43c3ad2f016269aba2d46f96633634ccb15f29c2c69295d2fc3946c8df3ed1b 124 0x80008004004019 126 0x2cbb0006801] (by decide +kernel)
private def s613 := R 7 [T 12 0x2665988f1832ea4bd8b1571964bd3d08892f2cc544a14dc0d362d69282a781167b93d20a3347f0a8bd26b4690ae96b624a095125497a8605a6344294b212b386195119e34c5a9252764dc9983f86950d31 84 0x2000040040180020010001 94 0x421000690142358025,T 10 0xe49df1fc348afb0e2be55a362a6326654c8a9a57d430e11255f443d772be9181b42bb6e36e78c8331657d3b 124 0x180080004004019 126 0x4000044512006801] (by decide +kernel)
private def s614 := R 7 [T 13 0x38cd598327a13d1e21a45fbbe6cc4ab623024f4b69750e51971fddf0788d330c4c88d916d989510f1c6cead615746ca19373ec2eaa191b21e6f8674f323637d33059da93024c5b513321ece8779815d587 127 0x20000004200080080b 124 0x4004000100004104005a005,T 10 0xf10c120e29a2fb7e1e2458788e159c4f4c2aa212f2be738c516d2626e8f1161385990788e166454b720c5182738a893d20e34c679ad3747885495d385a9 76 0x1000020004004018000000800001 100 0x1000001084001a405084301] (by decide +kernel)
private def s615 := R 7 [T 10 0x11d5e46a4345791f45444247d1a9255fd19511d2126a5ab03e94a254729b65dc395916741745e4415ed3624c9110b567474b0a0ab947425712a229653ca6af2504c5 117 0x2000100002600200801 126 0x124080820006803,T 9 0x14b15f1324946f966296618a587094613237c929661c261b461462b652cc316b29659b86092b125e856c99162b2826d653248e84c92538563 109 0x2000000000460020080101 114 0x42008001000680b421] (by decide +kernel)
private def s616 := R 7 [T 12 0x5354f28e4dc2e49293d1551334dc9b14b28e698848dd28e62b1226651c4cc7195228e53cd3147315970b5a964dc4dd3b28e9385f94f26e276838aa93138d5f0bf26e35c49ccb3842d4998678d925430c6786e8479b24a8658feef8ab0dd3041ee4dc6091e55441d6b35d43 94 0x80000000000000100100600000001 49 0x401004010842000d2028421004010040100401,T 9 0x1c65caf225e18e09abcb8240821d7926e2045e49b8b2cc81655527ad684dca310e4bc9e9521272a638cbb17231c95 82 0x100140602004000001 94 0x40001401000690140140115] (by decide +kernel)
private def s617 := R 7 [T 10 0x5354f28e4dc38c4cc8d9a629a4ecc565c4949e89e93726c6447b8cb3144dca59a6c485ad4b26e51c2e53b49c17d34cf10c919e32ceb0f31553acd90f735d4317527a3dc5886b97e7083dcab33614326c55ad61829d89d8e352d5f 59 0x40000000000000080080300000000800000001 69 0x401004010842000d20284210040100401,T 7 0xe69c11cd30a1ba39da95d452c97ada20eb2836260ada182ae85dd23266ba8664dc95218a304b90c11ca2d4f944591 127 0x10008800803 126 0x44024044c60026801] (by decide +kernel)
private def s618 := R 7 [T 10 0x5d8a0a362360b73142dd317244c47394b236ce8a60b346c16954ca085caca8d8221412ca8d8a6c387989893d2ce8dae20f55849b85e92526e5084ccb19d624a5daaa236b384c9663152f 90 0x1001006020400021 96 0x1004001a4050040041,T 10 0x11a1b63e83e8de9e5244d48b2a624a8609553227d4be9ad29a6283a2b294d1a41a44891a5682558317b2e24fd4b20a59ca5 108 0x100000000040050180041 60 0x1004001a4050000000400010001,T 5 0x14f20e4449c943 94 0x100101602000801 95 0x6088003480a80e71cb] (by decide +kernel)
private def s619 := R 7 [T 10 0x774468aa94b2a2c48bb97a17953c5acbba864f511137070b165ad4f18b2125b54b2aa1c236c798cf50d650afb1642450d4f16b286bba8216b5445ad4310952d1d 117 0x8000000800000600201801 126 0x8420080010006803,T 9 0x1ce3ac152c4854af22aab4a3a05d2ea2a85e4c49b62f454882ca8658db0e31b62a85f8bb17a18639c954741767b8d29895d4828d23526fc41604554a5 78 0x14001001006000000400001 98 0x68010400011] (by decide +kernel)
private def s620 := R 7 [T 14 0x1875ccb78ceace58d890334718b93242e4529c24458955455459d41272ba84e45cb12a886794718e39c5c8d925e194384262628dd14c724ce92f1dc32ae617230c9b17e26250ce35a4176415692724c565 64 0x40000000000200004004018000200000000001 74 0x401004010042100069014210000100401,T 11 0x3520d96a4c892a0712226c8c11d11f42945a8ca135cd1cd0ae8b53647c8e56a4c895a0df3045c8d94346f4dd 127 0x200008000408800803 126 0x44104004440006801] (by decide +kernel)
private def s621 := R 7 [T 9 0xa19b63dca58c4a7a3525845ccb78ce296678d48528e75859f63c1eac48b914b246445390670d318ecf8cf6a5670629251ead4af63524f599 76 0x40000001004004018004000000001 124 0x41100411004001a405,T 12 0xb72aa664ea98514354c62cc0abec486c8bd95f5e4754aeb12a689285a925034de9332df9a55ad9f0bd8a716abc9256a4c094f5942ba6c8ae9122e505 94 0x400020100100600080001 114 0x400004010006901c21] (by decide +kernel)
private def s622 := R 7 [T 10 0xca9b25690d1bae08c594d2a634665d6373432c868bbaf61f21063ec879b23c5570fb2126546faa620a37c8499559da91092ce53591 127 0x200800000408800803 126 0x44115004440006801,T 10 0x23e1f6c482e4669de5ed792a22a28882666997b5c42e66195d6243345f9891ca34cbdaf21cea89822f25ec19a2fcef15d2ca4d8a9624ad 124 0x60084004019 126 0x24952006801] (by decide +kernel)
private def s623 := R 7 [T 12 0xb10544b91b24e4a517a28649c629322c5410810d22f4a083f8ef26458aca1511fc2f44c9de2d262a9a1e91a45e4991b24251d 103 0x10000001800802004003 100 0x100020004001b00d009001,T 17 0x27a408b10b110a0c4408bd384314838d710a6885a8850bf26e4e8cd0c32ae2ecb28bf2b64dc6b9071c6334d11ba13a3745e8669a227a409c2448f28c59773348e9810cf6545914d17e444998a535210a554e10b5aa2504a3a4e1026657709b8e31b64e97d604c9 99 0x2200000018008020040001 114 0x80010006843401] (by decide +kernel)
private def s624 := R 7 [T 13 0x16d0f554cb885bace35a23c7395516d1ea2da3d5532ce5c60912416e2ec62482c320e4155b94c41764145e9257e4f299a294b69020ba2623d54117a415b5088b5a1d4828ca19d27ac08f50699258640c9b95b57d 88 0x100000004004018004000001 44 0x1000001014001a40500110001010101010001,T 9 0x1243d9e611b2cc5a8b892f2fca308d9662bc8f05fa365b83f83f8de1844fc7d0529062845f88d4942845fa1253ccb 84 0x40040180810040001 94 0x401000690140100005] (by decide +kernel)
private def s625 := R 7 [T 11 0x1532e62ee62c65cbbae614e2e2ab8b738c6145a57135d5505c8b71ea3c5570df2e25ed512aa54d3d05b8e15c49e9690b4af6a683c4729111d2548c552c3155515557c1bec28519572d2b897b54537 109 0x1060020080001 117 0x4000000000d45651,T 10 0x2a4699275842e6b29531534c45e55527a798bc8d70ae952314db1c639d2517b1a649c629961731e62b58909b9612cec495231557 94 0x40000020100100680000001 114 0x14010006d01421] (by decide +kernel)
private def s626 := R 7 [T 12 0x2f4d09ad38a169684d69c20cb19e39c8f9810f95b4c91810e35b4e10c31de33c6e91f2f5891432d60e9544bca9e4ec51d812dab282fc779561a2264c70b738d1d 117 0x8000000020000600201801 126 0x8424080010006803,T 11 0xbd16241488ac2222b38b38475794dc59c9b9254ed571612c6a0818e318b18fb1fcf5acea389785f8dd17a9d91d222aa8554b09a9364548d49323254d 98 0x10000004000000010010060000801 105 0x4001020408842000d20284281] (by decide +kernel)
private def s627 := R 7 [T 11 0x2da2cad49c11391654259107da9a30e3f236cc89f6b688485a9beb2838dc333661cb2871b2e5bcc1abac48c482fc869823842b4c54243ec5f8e336571 127 0x10100048800803 126 0x408c820006801,T 10 0xfa2b4aa97ab285ea821271966c8619a21b2264bd4441ae5e8cd41414ac794722236c51c6d8da32a594810b53442ca3e9552f4e1 117 0x8000000100000600200805 114 0x10042008001000680b401] (by decide +kernel)
private def s628 := R 7 [T 10 0xc5ad6382708ef1831e6afa822be2bf0988f9be2be3bd7919258d6927217d56c64c4edef3365fd5f15b276b48d1ac6a88469053a2684445951395f56d 117 0x20000004000600200881 126 0x200842018003000680b,T 10 0x30233a5d56902e84cd532beba99d5a4c0b5a27a5d429eb693d153276aeb022a64bc4bc710b521219a2e849674ba83cd532be92ad25e57d 100 0x4004418000001 124 0x4100104001104001a005] (by decide +kernel)
private def s629 := R 7 [T 13 0x9d14b1243da169d113a13a188496c459cadaa232ab48e889d6045ac998b48568b5544c904915105a125ed1032664eafe2d2544af296c58ad8778cf2b69e94713d54456d4b0d117e3d49eaaacc8ad96724a1331b6af9514f57d 99 0x2000000018008022040001 113 0x10006001d006001,T 11 0x5cceb29646c5cd230c497b6345eda32969d8d698d0c523e2b450cf57d420ac49ad1ceea8d68e7795a90d693e39d4f0eb1f646ca5aee15a3d595 76 0x10080040004004018004000000001 124 0x100001114001a405] (by decide +kernel)
private def s630 := R 7 [T 11 0x176314988b09251ea3345841b446a4ab68ce9256557d14f14f5ecc79671435745eca7aa68887a4ca95d4443896141417b444c49254c47a99514aa0965 44 0x10000000400401800400000100000000001 60 0x1000001014001a4050001000101010001,T 12 0x719791512d24e53715147c55ca59514c44244bc5cc838e37644bd9718c2f270cec9975945455712f5a48f09524a2b4a51692124e58150c5e4999251892e423a6485f972b48889b24e555 94 0x400000000000000000100100600008001 114 0x10040100421084210006901421] (by decide +kernel)
private def s631 := R 7 [T 14 0x6c4b59790394e32a243cc31321c62dc758cfaf6ae8bb8ef2c63e8a57442ce2e8c284114ad68b127aca838db535a61421ed89a330cca8d6af221e655874c417e41c61b2a35a6d4caad6236c38cf9675758116b16b32a5e4a70c130ccd 127 0x1002000800803 100 0x100004104005a045000001,T 9 0x2d23482b4baaf23c841ca18cb34c738db2a42a4085750920791021086581a125612e431c53cae9d636c12450d671072c250d5134c99 98 0x10010160200001 96 0x5004001b4050050041] (by decide +kernel)
private def s632 := R 7 [T 10 0xe69b137c99b0213324ac59815d4634c58c39a360493ace24e62c665815940cb734bf1c63d4c2ac631658d6b 117 0x80000030000600200801 126 0x544040040006803,T 9 0x15b29e2ca51ca08c1a9e4ed270c18c1956ad8c196353c9b047493966ad94f57c2ca2cab48b29721964f4c766418e558bd62c6a4dc9695f42645a4b18d72ac678bd58543 117 0x600280801 109 0x84010002000d0168429] (by decide +kernel)
private def s633 := R 7 [T 12 0xc10b70719822dd6b1694bc6f852cc14e48d0c91721b62ae718df304a50658a98eecb98517e224cd1571be29651d2f12f4e4b5057c5d9ae2cc7189f996b58a08cb1513055713f2824ccdf0a9ae25a458d414bd73 124 0x4004019 126 0x20124930126801,T 9 0x504212c48c499d2eaa082e8455c5ad03f86950459d717146ccfa81387f61c1b243c270fece89bae229e60b2a171262545d110266565 84 0x2000040040180004010001 94 0x421001690142108021] (by decide +kernel)
private def s634 := R 7 [T 16 0xb119a4bc68cf89850d6164598b59f139a6144705b8c30bc51c476bc51c8f12317b54ca7153246cb82c53b25ebf99624652c48c99b16246cb8a5afe6b88d89c9b68f852cb530e29abc95d12f4ccef 122 0x1000010010065 95 0x41001249800340080040001,T 12 0x2fe5f41965f5252d639aa7af624a5ad8d08ebf216e39c8d16736d330db52d6d0b394f5b45b53d5d459ca18c397553d65 117 0x10000600200801 126 0x440444040040006803] (by decide +kernel)
private def s635 := R 7 [T 12 0xc697b2ae3f854cc324a518c70c4af64fca9a660dc9a10e434af229e9c8349a15841f455ca98bf28e46c99b6a2b5892345e50503e9d53fa2a2d69a633c2728487d36c99 84 0x400040040180800001001 94 0x411004010006d0140100001,T 10 0x11a1743297614623cbf16e04d8e28888f16e14e5197a29e29ca508105393329e574a323446c913141c55a4b88e2534a1 108 0x40040180051 76 0x1000001114001a405000000010001] (by decide +kernel)
private def s636 := R 7 [T 11 0x60a5e36c3dcc395f2deae8c8aae0db3063dd3b1813128d92f51c2c42747a8e515a6d85d8b74bc7b82dc7daa6574afb122bec0a7e12355d39 124 0x400000004404019 126 0x4020124930026801,T 11 0x92941624e488e9652a2505790545b137c37d791792a292857d43276a09920c120a3ec6288fa82bc8f22f22caa09b22be2948294d04699a375414e4474a082be55d892f2648c153509 74 0x40000000000200000010010060000800000001 84 0x10040100421084001a4050840000401] (by decide +kernel)
private def s637 := R 7 [T 9 0xaf85d96b53d992ca2ea5b50919138233231671aea33a3157d50431660cb5ada59c38ca086597b5d5630e32cea686f90959589 117 0x102600200801 126 0x44004080020006803,T 12 0x59c6e9b6cb8e339aa18a192726e2fc99a7a06e9961ba6da860dd50c9f9e64cd4705a8b924a37b069f523426e848c1b022e5c507b8db724c184e8ad16a9e85c8bb5d5951755f553071a7e1c6a193d48c35c878f70734db162a193767c32ea1b061c668c588dd59c55ca18f34f53b 100 0x1000004000004004418000001 124 0x104001104001a005] (by decide +kernel)
private def s638 := R 7 [T 9 0x1142eb8a6b44dcb499965461c3f8692e205d08ae29dd1316b45c5952641ce17422b8a262d69952c541 84 0x2000040040180004000001 94 0x1000421001690142148061,T 10 0x53caa8b495b0bd5049e9551931c64cc7f57c58c25cbd0c72ac6d9de0cf48cb58ab96b5049da4e1c92e41ba558c766471858afa33a5f4b29a558543 104 0x8000000c00501002001 100 0x100020004001a00d001001] (by decide +kernel)
private def s639 := R 7 [T 10 0x544a09610ce96d2945e972d485d5412c22663942cca517a2224e9720ba2c25549d1812a2528879372aa6e932cc8555811a9332a88b2a82648ee8bab5a2ea61541071ab65ac9daca53539 104 0x8000000c00401002101 124 0x110020004001a10d,T 10 0x6920a314568b512529a4a8568b729a444929c627a0bb494b5ace286534f73d459c9e91117132c59d4d39c0fe468b887f2d4e1 100 0x200004004018000021 84 0x1084001a4051846049401] (by decide +kernel)
private def s640 := R 7 [T 10 0x1a932a4ecfb19337c2f50959c5cc7186fa0a2e65dcbd9b61be4256710952d631cd38237c18648c699cd3045e8d942441c679cd6556f 127 0x200000000408800803 126 0x45115004440006801,T 11 0xbb9630b1aba61c91037ce519ece93d295d10bf1777e461c6fba266861db530a6753105b8e73ea3f8b58ef2ba5e59d1ae11b6c448d9961d6d0cead6236c38df0c557581 127 0x20000100200080080b 124 0x4004000100024904005a005] (by decide +kernel)
private def s641 := R 7 [T 9 0x2885d048b2a40a6156d2124c8ca820ada42475091212468a1a3a18e2f2658b70db29615332c9b8cf5d5d1332584a5 86 0x40110010060000400001 94 0x1000000680100100015,T 11 0x6e90f624408c9067b124c4a897930e5383852f028c6f55cafa761574ec83a960a57bc2b5c30ad20e38d9750d4107ba761c28d87a8ad50d250a6a7652c535434242a2b285953b23e43d4123a51cfb 84 0x100000000000800000040040180002000001 94 0x1004010040108421000690142100001] (by decide +kernel)
private def s642 := R 7 [T 12 0x8e94d28223a535511693022caa88beada3f87dcf09cb25c5a48113751c3525e56529a568a697d1c4276b297d155430aaa3a504764d4979595270b4afa17d5e4b4a9a504c5 100 0x8000000c004010020011 112 0x100020004001a00d001,T 8 0x19903eaba5942956d62414a9b9672da4f57116d17a29569048ba26a44a8b698215330c7d94f29561 108 0x40040580041 76 0x1000005114001a405001000010001] (by decide +kernel)
private def s643 := R 7 [T 15 0x3121994256127205f80d092848b55849cbfa2ea1434245aac24e5e513729e27eb0b9a4a85d5792624e44e5fd1397941c49cb9a3e8b0939614aa8655432ba1435e4b4a9e0f3624b49613ecad 94 0x1000000100100602004001 96 0x100005004005a4050050045,T 10 0x1572ce2a651d1f24a28628692aa2262186a1aca195352b392514b1de30c628f7352a1aba18d3222a23edc91f44fc928916f42862445d6a44fc3ed333356118f376884fc8a9b524c53d 84 0x10000000000040040180040000401 76 0x1010005014001a405001100010041] (by decide +kernel)
private def s644 := R 7 [T 9 0x36cb394b14b16124ac49361893226c8f109b2c2182569b62ce71a8617137a2e22ce34b52654d90d70d2234a99726983cc59cb195728e519b22e4c5 94 0x1020100100680000001 114 0x4010006901421,T 11 0x48c8d16e33a20aa989eabaa18289a32deaf89e9de5b4c303f88d57c5b8ae9532cea18ef2da678a98a6af60e2af8bd86eacea18ef1111ea4f56d334234bf 60 0x1000000040040180040000004000001 76 0x1000001014001a405000100410101] (by decide +kernel)
private def s645 := R 7 [T 10 0x69a121f44e8c098a29654c8d9ea0a932c10e2fc450b2254cf12f12a6c82c89536ca503e99615552cd314b2ce678aa9b212a2cc4d8cb36cbd 76 0x1000000004004018080000100001 114 0x4010006d11401,T 10 0xcc97d1c618e39d8b1a90ad54416e38da930ac08c7b2219362cbeaf291862c6ba82352a88c7b222fa38d7952c1d2c88c597d5e56b 117 0x2004002600200801 126 0x12c880820006803] (by decide +kernel)
private def s646 := R 7 [T 12 0x1892d2364849390d9272ce862d6911d5d45456d724172c49512d24e41ea598b913624a62b66312654b69757d43649cb3a2ea5b5c91fc424385692a24e52f1392a21375a49c95114c4f47f0c34bd87 64 0x10000000000000200004004018000200000000001 74 0x100401004010042100069014210000100401,T 11 0x83825e848f96c488ada1074247caca2ba184ca83163ed532c6d48d4ada4c899a1225e38432cc13e5751091f218a30eb987cac61eeaeb526454d 127 0x20000010008800803 126 0x4024044c60026801] (by decide +kernel)
private def s647 := R 7 [T 10 0xa69410c8a9a276a09a628e2f2a58bc9a95941a63d5792826454d50c29ac49792826055f1410b98bf5e54d08eb12645553145049293911d2825c8990298415cc5f8e35e44758132259551 74 0x100000000200000010010060000800000001 84 0x1000010040100421084001a4050840000401,T 9 0xa15341eaa692a23e4dcdb1410609256254d2a2b388883985d2f648ca506914a3d54d1a914a5ea9623e4dcf7 76 0x11000000004004018004000000001 124 0x1004001a405] (by decide +kernel)
private def s648 := R 7 [T 11 0x13208223c7b852932d38668c90a312a3345f9821f6438e288d14414a60932c18115dd1b9306373069f53ba469c533c6a4304cd09d604bd 124 0x1000000018004004019 126 0x10000000402010410016801,T 14 0x5c93921214d1261ac5d932189604989122de3cc789312ca574939472868482b54320e46cb960c142494be93228641c8d9722fa9caea0d220454d891535f42e484a9a1ce2ecaf9555c567 74 0x10010060200080100001 95 0x6088003488a80e71cb] (by decide +kernel)
private def s649 := R 7 [T 12 0x2bc539050412741342087129452cf53243244e89e94a6684c9ba16d334788e11ba3d4b101626f8bb5a4bc8f21a631c5d932424c504c98a294d9 34 0x4000002000000100100600008000000000000000001 74 0x1004010842100069014210000100401,T 10 0x8f97550c212a188492523ebc93709b99e44470a9eb28d096531212e32ccdb161c2a79091eab08888408591a2709055b438555 117 0x8000000001000600200805 114 0x10042088001800680b401] (by decide +kernel)
private def s650 := R 7 [T 10 0x4444dc31dc10c55ec39ec596718a778d78c52ceaf8b38d098a3a2356b18df6a437cb3b0a18ae6a6aba8c08c79a136a6a4e6aeaa6862d5f2f63bc77ce28b391ada8b3b526157d 117 0x14008600200801 126 0x444140000006803,T 10 0x49487b126491118916270a8e3129182f5891312d27091157c654c59a93b23363cc558ca84235231b2e06bafe41cb79690dc5fc636b47ac5b9515ad41 99 0x4808008030000001 109 0x84011842000d2028421] (by decide +kernel)
private def s651 := R 7 [T 15 0x29e9f83ec759021140d709a0dd6f172cb9ad0f24fca90a99092867d933254b71752c217e9c84083c9525699e17b33254cf334e152ca8b0ae24f84e4811ad2a4c3 58 0x40100100602000100000000001 70 0x1401000691140140005001001,T 11 0xc387f156aa969071102b0a1219a2fc8913315137c1b4309552a2929722661535b4a8a4a424a92010b0a5e2e8549612a2e485f9314f499 82 0x40000000000100110600040000001 94 0x1001001041000441000680140000041] (by decide +kernel)
private def s652 := R 7 [T 8 0x5d8d70fa1d42225c8a912f2648d13328e2e2c8843ace2d25c52f0a0a36444bf2d40ea2cacc9851b4594b49412a428cb38559b62fd5d1375c4ad 108 0x40440180801 82 0x1401000690140140115001,T 10 0xa78ae8519391e6848af97b286a78698cd4945753377c47ca1892966d98495372e635a5f4a6a9e47dc9 52 0x200004004018001000040000000001 99 0x100210002109003480a10c401] (by decide +kernel)
private def s653 := R 7 [T 14 0x33c718db0c737268431c334718c7854e6b12144312684db1c631de90639b93421cb5a8483ece09e9624d925436c9884a9553641b64a87d424bd09517e10924abd898b1a14724e7d8e755c7f0dc8721a4d082f5cd2dac494631ca9 82 0x1000000100100602000004001 114 0x400004010006d01401,T 9 0xae8d728e5c83ecbb18e2fc31c939724a850cfb29e574ad0d49951f45c9312d411a2042ed11254614b50de9951d42548d2b541 108 0x400000040040180801 82 0x1401001690140140115001] (by decide +kernel)
private def s654 := R 7 [T 10 0xd93ecc39095d415a2dcfb186b28a593b0db5ed5d624132d485489962415a7d9b218284ae222216a47c7196e30551 127 0x100018800803 111 0x20024010034108001,T 9 0x584a1b12176384a1a122ca44579107286d486f45cb1229a4457916528ed48c496129a8492a15562459488af22cad48ba131424614aa91f10750cb0b122ca33c5c92328ed48a69115e4a3 94 0x800000800100100600000001 88 0x8021084001a445884200883] (by decide +kernel)
private def s655 := R 7 [T 14 0x17d57c2a238c7bb065dd1d06a5ad312266bb9722867a83ac71a868e8738cb6054d032c8791ac48e74ec15718658c6091b1c64a8bd0e33ea12a1a5b3156304ad1baa18c1843c957943046f943086d189b1e63753b0b952d65 100 0x10004000004004018000201 76 0x100001084001a505084100000001,T 12 0xb88c91322c44949e852d6b28e4db1230629aa592313321248c9bb662d6c48b5b2e6983ad3327648c53d4b57c3ac71a4e03f8ab3acd308e8fb29a7599e1d63ecd9054871594dd0f735d4309e8bf3244e8c4ac6534e1 69 0x100000000000000200200c00000002000001 79 0x1004010042108003480a10840100401] (by decide +kernel)
private def s656 := R 7 [T 11 0x50856a15155624388828df5b4a897d3040f155cad15727e554c11412cab0830cef2f6a68f217d3044fcad2c2312a69b2098aae4fca898258433a4a8f5534a9 82 0x440000000100100600100000001 76 0x1004001b405000000040001,T 10 0x1ab2ca356595f11652f3018b288916d2f649cad0eed48658d70d71942cc7d95a2da384bd9272be718af8eecb8918e316617261ccb1ae7a87097b24e57d73 33 0x100000004000010200200c80000000000000000000001 44 0x40000000b24c001a00400000000100000400001] (by decide +kernel)
private def s657 := R 7 [T 12 0x2fc5b8d98a605c90909c088537bc8794f61c50c4385a8ee2dc5fa5e0839430ee2b499112468588992842d6a18a5aa2418fe2964c4879472a25a42dca891242571 94 0x2000000100100600000001 99 0x2108003480a31ef5b,T 10 0xb113a3d46e8ad18a16b236c985f8ef48c3c4a8ac62829990209d324588dd19a23a504c51140e22355f141544708a098a2c8325652fa47495 109 0x2000400000060020080101 94 0x40008001000680340100401] (by decide +kernel)
private def s658 := R 7 [T 11 0x13908ac28392b497906cb0ab09e616eaf8cf20416e474f48b2b32615610cf2bec48be96530a9c83ca4a4a832e4787927eb0859d854e4614b09792d221c6795f494a9 70 0x40100100602000100000001 82 0x1401000691140140005001,T 11 0xb1af24e4c088f8d711123e394c09390c3272365792e599139322272444749562725c89d5f4664c085e4c0bbe3997711114b69cccb22638444ba9b11d2bc8999b12eac08708ef4e4e3 117 0x20004002600200801 126 0x24080820006803] (by decide +kernel)
private def s659 := R 7 [T 12 0x46d9f0508890f93acd30fb1f26c8e70c338d831090e362473441de515a9a8b70e350c424d35d4212698d91ce35c71ace1ce38c6b9ee0e226a50c9110f204286d490f264db 74 0x140010010060000000100001 96 0x1a0040000055,T 11 0x72b125b4c086185b96d1ae849335d44cc5e46565c264429973524d85e5892ea3125d4991e617a30ccb5cc36c5e4999d616e798e51ee568605b128214a604fb1834cd61 98 0x48110010060000001 96 0x4000001a0040008001] (by decide +kernel)
private def s660 := R 7 [T 16 0x35c738c55e42e5891236a453ca6a1214323ebc88f94362484b06155624bc87186c8b92124a89182d201184f39311c626e5588492a29a3846977c4dc4dd476cc584919311525e48498213724aa69475c5910a39431717e42e470c12865090c8a86c48286ef9566ccb8ad223e53d7960ca3 94 0x800000000100100600000001 88 0x8023084001a445884200883,T 10 0x2485d6245e455d851575749909530a574ad047cbb8b71aeb3af25a4c2a72095152ea835c5b94327a5c909664ae87a8b961561 70 0x100100602004000000001 82 0x10014010016d0140140115001] (by decide +kernel)
private def s661 := R 7 [T 12 0x196dc9d103ac7ba9e4cd69302545ad0c6aaa5d44f4aab822aa4f5ad155754c2b122120bf624b0a4a53d650daa122d2584c0a9e2c299925534286b49812a24e595 94 0x8000300100600040001 99 0x210002108003480a10c401,T 13 0x1765bc71b125e45b470ae25949e96918916e1522dd6d18aaa86f9795341c2998d116e29c5b4df54c4cc2cc61ca754d5f 109 0x400001060020080001 117 0xd45651] (by decide +kernel)
private def s662 := R 7 [T 12 0x79a964f40b9ada9993755418e5dc4dada3145ace124ea5a5e0c51c21be304d34dc12f65cc59c65fc8f8698b54dd330991962b4608f352c3853d54c2d62d4bf9534cc54caba6e2a649c79a7a52d5f 100 0x1000000004004418000001 88 0x4001924001a005000000001,T 10 0x5b86397a33c7987994e2ce544879320cb1e64cb0e1876e4c18c39e6618868c32ae46c79a661323cc266c18dc9832649f1009b933cc18f336c30c7393331cdf 100 0x210004004018000001 124 0x4000100804104005a045] (by decide +kernel)
private def s663 := R 7 [T 12 0x52ca18699511c2ce88289da8247450ca5b661c63c47a8fb282475c914c1c44686f9a624a3ecc508d2ca709561652bea18628d951c46d4b0b31413153b1fc236a5b0e1c24ed2f 64 0x100000080000004004018000200000000001 34 0x10040108421000690142100001004010000000001,T 11 0xe350c5959b0e32862862d8a89432ad6b1892a249c1863cd7505a92a2ad8320aa19d626e624a89270d91aea19f61ae30450dd10d76b41c2df9ad2341a59b050cd31f62b86962435cb14ec23ec4888a4e57c1c64786bad65554352c34c314dd1c235d1b 59 0x100000000000080080300000000800000001 69 0x1004010842000d20284210040100001] (by decide +kernel)
private def s664 := R 7 [T 13 0x22bba0ba52859cb9bba4682e8bc9d919a2e48d0b9295d5332153424668b91534c5ad30aaa8ba9814f419e3045b9371b22d422bba2122e4c29bd3ea276ee91a2122e459d816b55d 74 0x2010010060000000000001 94 0x410014410016d1142100001,T 8 0x1766b8ef1552ba658658e514e35cdb0d314729ab18aba465ac2ae7797b14d34c93ae67d85342d4a0abeb58a0ac63ece3 124 0x80000804004019 126 0x2c9b0006801] (by decide +kernel)
private def s665 := R 7 [T 9 0x1ba21e10e63ca6b72548628d70eb1c6e4870b525c85c8dd25e14a2e5c917525e60db917518760da9364644c192f664414b38c3b064bd79 127 0x2010008840803 125 0x101010901000d003,T 10 0xd78fb15362cbc8a59534c415d5e4b9a9654d1f0998f751ca58b5aa623a3d54d19107db52364dcb2e1c63ed792e6aba6e11d25e4454b059a6ea986ea822664dc2f55353561 84 0x210000000040040180002000001 98 0x1020442100069014214081] (by decide +kernel)
private def s666 := R 7 [T 9 0x31444421cc90f12f53d0dd1d67b85e85e9d66688d87d9be3c43347b9d63641021b5ad0b92a42b462aba3485d4b104386b32488a7a1d67b8cd1fdc9 99 0x404008008030000001 74 0x801000004200042120069014210800400001,T 13 0x2aa4149895112f5a59713732e2dea18dd9975549b1651962aa4c4c085caa21f6b48a624a3c4aa931302544b48ee1695acc095526d73052ae662c49567139554bf13726650ce30849a9624988c48d8b2aa8955065b126c450d396053d 94 0x1000000000008000100100600008001 114 0x4000040100401004210006901421] (by decide +kernel)
private def s667 := R 7 [T 13 0x4cc8f0bb14e2be4cc8f070b321248546c1632be4f4bf29a2ec7190a17e47a4a2662ec988a59332624782d81934a21c670dd1c5110669a6374374710d319c47a0e1f6157262598a1ac6534c31ba34cad 94 0x40000000000100100600100001 76 0x1010001014001a405000100110101,T 9 0x1865b99a4489c942161424674b0ad2152c497920465430ccab0a2ceb88caaf217e2dc2eac2544991993124e4b1 110 0x4010011060001 100 0x1004001a005001001] (by decide +kernel)
private def s668 := R 7 [T 11 0xdb2eaab9652ce52c4cc64d9558c37cd19952662c652cfb7bc0b718e5c9be2e638cfb266e182ea6c9be16e7d8ab96365499c0a1f64cd3f 82 0x40010000081100100600000000001 126 0x44004004440006801,T 14 0x3148f8f1474bb8888f523ac188298357c073b2e57c39d7b5e481c4db025a54f24a322b0a9a1914c4b0a8231219b1f6b79735049186bad61aeafa7a15f47555 99 0x48008030000001 109 0x84011d42000d2028421] (by decide +kernel)
private def s669 := R 7 [T 15 0x16351c4954327614b4247db52322594a89692aa097a9a544351b5254424c51514941f6c49512d2aa8a612f424392758fb494775cc1ce46c658d718e57d250fb51c3ed512aa52cbf0929d637507181195544b4a7a0dd5e44bca194e3ece3 94 0x1000000002000000100100600008001 114 0x4000040100401084210006901421,T 10 0x3ca3341527285699a1326484c8d72c262ada33ab485dccd1974c46c4b0adac28334ad132bc830c5897733575 127 0x20000000004000200080080b 124 0x4004004100100824904005a005] (by decide +kernel)
private def s670 := R 7 [T 12 0x16d26ea594109b08d614bc8c29913a611162da938aa896d18318562ce11791d277a9e19353c62c68d792daaf86690716e17633cab18e4dd7750c39676d7724652d47 117 0x8000002000000600201801 126 0x84a4180010006803,T 10 0x14b14f2ac52cfb14b23412255c2bca338c15625d4323e6d8639be848f49a90928df16e4dc7d15a348f231657c778e51b90fb186c48a5af2719520db37cb9 96 0x400000040044180000001 88 0x1104001a005001001041] (by decide +kernel)
private def s671 := R 7 [T 10 0xbf14e38c7984c8f316e5989b0cd32c2cc4d8e31e623649ccb09c324668cf0469052ec848cd32c7f11116e46c798ba98b32d71 84 0x8000002000040040180010000001 52 0x1084801a40508c600840000000001,T 17 0x4246c94a15f23e51c678bf26e2ec7a94e09a528849372364146f90a1a61346e93a64834cc91c21c25287091a175504f52e437c58d4124a3ec8498a0ce92f18c38a8634c6295a0c521e2ec6b992424b1 109 0x4000000200200c0001 64 0x4010040100421084001a405084000040100401] (by decide +kernel)
private def s672 := R 7 [T 11 0xb497d05d1892d2568618fb29eb0aca2c20db4dcb383e84d5b41697d0bd584c104795f744cc87dac256ae213f1f453852cbb53c9985189530d11 82 0x100100600104000001 76 0x1000005114001a445001000010001,T 13 0x17625e4889996324655c5d92716a33ca69420b54bc6b4f720a1e66691239261c2aa7b8aa99a4147f0f719a1e8aaae229e50d2f3241865d8d30939463cccd0c33dc69 94 0x4008000100100600080001 84 0x8001094001a4050843008101] (by decide +kernel)
private def s673 := R 7 [T 12 0xc9884a9a2f25dccaaa232aab82fcba8c72ca17e31c72aa2c582cc61ab68497752c818d4884b0a212ce8849872f2a58c497954461d4758c52d6b 117 0x80000006600200801 126 0x4080000006803,T 9 0x1c214d34ca9996034d6b384cb1f6938568c10f11ce3741c44389d29a709969182465e8c937432ce11ae1f63d4d346c32c758aa8b59393ac6e8f534d07 99 0x100040008008030000001 109 0x80000942000d2028421] (by decide +kernel)
private def s674 := R 7 [T 10 0x2dca91421a42882fc9e96e254175654c71862fc9d0c71865084f59523a5690208504397931c59aea5089d09e98e2364a8b32b475 110 0x44010010060001 76 0x4004001a004000005401001,T 12 0x5685a93352ca094d2762823461925a45e8cf22263aa25356707b8e157c345512c69e8a6a4a0498245b4168497b41c2c497524acc87798974555 113 0x800000006002008811 126 0x80030006803] (by decide +kernel)
private def s675 := R 7 [T 9 0x1310f71512c2668fe151263089ad30a3482fd252c21969e9315c40fa1ad8b14f14f6bce091e284a1a5e1316a4dc8a1931624c1 84 0x2000040040180020000401 92 0x8001094001a40508430081,T 10 0x1562e653c7a8788f51b5ad0364ab38469cc18979c23682254f0e165cb08f5165990dd04c95629e979c2548ce87f1ae14621c9e8b12ac60aba179179624b28bca3a6e8f39d10e2274a69c23c4bd 99 0x100004008008030000005 109 0x80000842000d2038521] (by decide +kernel)
private def s676 := R 7 [T 10 0xcea6661ca7b0218b30ea88cf8c993362d895ac312c591d29eb48c0892b12ba85c8d90b916e1b26856b6256d0f517a6f43351d17568579 117 0x8000000020000600200881 126 0x210842008001000680b,T 11 0x36c5fba298961010ac2be84f4585bd3526547d0d215f2d259c8d93f2ae568c14c57115d27a14b27eb0857cb1ac25754312f4f47d1610d22c23eb7a15d1f447c978b71a5a914365589 108 0x40040180041 76 0x1000005114001b445001000010041,T 4 0x9c98e23a9b961 104 0x8000000c00411002101 124 0x100020004001a00d] (by decide +kernel)
private def s677 := R 7 [T 11 0x26627242425ca591b266448a114b2ce4f4a92d420a52c891422e4d309e9520ee26ca113d296448b931c594af91113d2a4508a5933224bb 94 0x100100602002001 96 0x1004001a4054051045,T 10 0x8d57c18c3888d50c3d45f8dd34c3c49c9111ce43c6eaa2092a9a296aab124c4a89912d270832e3d483972265891b223a5d4a6897a82bc8286b990737ca08fb5a4c5 64 0x40000000080000004004018000200000000001 74 0x401004010842100069014210000100401,T 4 0x15530254450569 109 0x2000000004000020200200c0001 54 0x40100401084210006901421000010040100401] (by decide +kernel)
private def s678 := R 7 [T 10 0x12e29655c8b0bc94128c59465ad24ccab9be12e14c1624f9be2ae458c33ac1862a88d1527b84183b8830ab29c630f72962965047727e20c538e213a2de429362a4c7 86 0x8010010064000804001 96 0x9044001a0040021001,T 13 0x5042f22fa30a9e4cca084a96a494c9169133282c491217d5a4a095536459438462ad21c2a69510cd23e53c9992570c2663183765c18aa0925294c09552e42d46e8db2829c8c59b52fa2fa5c8f114d4dd09 94 0x400000000002000000300100400800001 104 0x4010040100020004001a00d00401,T 4 0xb70db37c48ccb17520a3dd43 98 0x44010012060000001 102 0x20010010006801000001] (by decide +kernel)
private def s679 := R 7 [T 13 0x64cb1a9e51c2c6a79475b49c853cb714f57d550aa8e916a37cbf19653c58d7723e32a624168432ee32a8fb462462ccc75441724ecdf151276384af9a253d4d 117 0x4000000601200881 113 0x80010006000d006001,T 9 0xcd1e61764f4989be1a6314b69b21322f4dd0f119a17a294d91ce37c6ea661b23752314f2c24f45b4a89be3750f 99 0x400008008034000001 109 0x84000942004d2028421,T 7 0x46c7d8a30c49392c24a8a35d437cb1 96 0x2020040040180000009 109 0x84000842400d2028421] (by decide +kernel)
private def s680 := R 7 [T 10 0x161161844289b12a22c253d7b14f28613c4957b18ea98bc95159c59c4256109fb1223579272545d513924a29ec085baf2545ad 74 0x100010010060200000400005 84 0x104401004001b4050040000401,T 10 0x1572a61872f2538a695f16e688c355455ca595f4942aac28f90c35c4a9a6e1a22d292941186ad90d 109 0x1060020084011 117 0x100000d45611,T 7 0x46cb5364164408d9125282cc91212e2fc52cb542420569 102 0x400000001001006020401 84 0x1004001a4050040001401] (by decide +kernel)
private def s681 := R 7 [T 9 0xc31f64cc5687d96e19e61c619330d93ed1b069a3647ccb069a3618e5b4c1196b5843465852c2a2d886889196478659863dcdf 124 0x1000210004004019 126 0x2012410016801,T 8 0x8498a1162741e4f291a214c90a53ca139504888f21eaba97212f50c989251055b4ad169143504b1 109 0x200200c0001 64 0x4010040108421084001a405084000040100401,T 9 0xbd14ad6852bca3346dc6d8ba1721a62dc5c99a76417ef28cd6c4ad0334df12f1b671a8653d2502e54328e668dd0b91311742fc5b8b919e1e9fd2b575 100 0x140000004004418000001 124 0x100000001104001a005] (by decide +kernel)
private def s682 := R 7 [T 12 0xaf8b99232c6b297d0af9b23e433c8397f16331ec59a36e4d89990569b23e5c11732de57ca9b0a64575 127 0x10208800803 126 0x4024044860026801,T 10 0xa787d9b129e575c106b8b72e4434bd1e238472b520c13e421a60a12c88d88fb29e4256d 127 0x20008000408800803 126 0x4004014000006801,T 10 0x428992725d4bd0992ea6483249fb621221c4108495d4244991632bece98a2d230a9c99d083a863bd7533434cd9 127 0x800000000000300080080b 124 0x100024104005a005] (by decide +kernel)
private def s683 := R 7 [T 11 0x24a648dd1b2b2866ac2a18b289da82414d315531433c475a7306415511a32d661cbc9091435055f 74 0x400000200000010010060000800000001 84 0x40100421084001a4050840000401,T 10 0x28c918798d32cc61c17c23b8e18a554989616bc538624992122e46cae624a5849eb2e6584d8c38c132d4f 99 0x401008008030000001 74 0x4810006901c210000100401,T 10 0x1e85d8a61f63487d8fe23e4dc2ecaa8a62d21e87d8d21fddf02987f0d2bcbfa05db0667d5515f52ca694168c4dcb3 64 0x200000000000000004004018000200000000001 74 0x40100403004210842120069014210000100401] (by decide +kernel)
private def s684 := R 7 [T 11 0x57ccf1b6a08272b294148c57c5f84912e24abe9892826d97a33238c9b8b2ac2708b08d0a9e5b505 117 0x20000001000600200805 114 0x42008001800680b401,T 10 0x17e2cc334cb05da9e4dc5f8b31962985d8cd1ee3643d0cb1fc2cc69 94 0x20000008000100100600040001 99 0x210002109003480a10c401,T 15 0x17233cb19572aa1d64a8f513d2ce55cb195a1ee5a90550c918415432c61570fc428775ad3704fa7a60cb39054ec2ae4dd3d17e41533 100 0x4004018002001 94 0x8421000690142358035] (by decide +kernel)
private def s685 := R 7 [T 11 0x59c34e5f56775cf587ec67b1a5d408e0a4f59922d5812c6af8db99f326918af94d2c6878c586bada58d4b 113 0x8000001026002008011 126 0x4080020006803,T 7 0xd11e57911217a19ebc9893324c85a8719a2504999b22c25b4584e10b533d09 117 0x80001000600200805 99 0x40008003405a008001,T 10 0xa43495a0b2528b29770391511765b4692ac18e3483927c5b8a52840fa294690c71ce30c390a5164c1 114 0x4000000041001406001 60 0x1004001a4050001000400010001] (by decide +kernel)
private def s686 := R 7 [T 9 0x2f627dbf35a4bc73af215a304788e50fb315891091f65e571 127 0x10008008840803 126 0x408c8a0006801,T 7 0x16752c264eb32c5348e8a6932414d30bb17e32c414a914d2645342a5412e4db 86 0x10010060200000001 94 0x401000690150144115,T 10 0x2dc684ca82ddb533a584aab12ea8314af96e474aa99d24ad689c95112f33ab4b8211e1e4a9 64 0x240004004018080004000000001 82 0x40000421000691140140005001] (by decide +kernel)
private def s687 := R 7 [T 9 0x2e61bea98aa95158ca59b605fae259d532c652c2dd6b3ac554a994d2a252ce3 124 0x8c004019 126 0x24910006801,T 9 0x1365ec2f6a194d0e34fcab0c50b530c5e9d60bcaf662c75a9a55c3ec75aa65f82cc6fb32624b1 127 0x10000000200000c800803 109 0x810200000800000d0020001,T 10 0x888c10608d946ca590f0cc961594b891134cdd09c9a32e69d9232360208576dcba8c532c8d8b350cf7 94 0x2000000100100600002001 99 0x2108003480a11e401] (by decide +kernel)
private def s688 := R 7 [T 8 0x1b6b49650df03d09a1f42110ab08585e50d91516a4c492a2a27aa9a1895841e4c8aca5a4ad 82 0x40100100600100000401 76 0x1000001014001a405001000041001,T 10 0x29a4dc2659906d90f346c585a8dd1e6b196d24e6c89b8789322d66cb122ce52c59d4d1674dd09 117 0x80810000600200801 126 0x100000006803,T 8 0x162c49692f22f662c41458b125e5a518957415ab49790b1625950a538665d8d 114 0x4c01001006001 98 0x100100068010003015] (by decide +kernel)
private def s689 := R 7 [T 9 0x26565282678b496d2ca584e10a598650499a0a0e88b61c459a862c2a591b0c356d11 114 0x3001004009 124 0x842108020004001a02d,T 11 0xa116e0c717e2f9670d48b76748e97d0856115f1c42a5250b39b236c659322e2204ad 82 0x40100100602000010001 96 0x5004001b4450050041,T 9 0x37c5c8e71e658c5cc71a7e17762cd58638c35ed430bb0c31722558b1815ed4d0e517237ca68c0aee5f54f 85 0x800003200200c0000000001 109 0x40810200000800000d0020101,T 3 0x214c68c7 117 0xc010000620200801 126 0x404020800006843] (by decide +kernel)
private def s690 := R 7 [T 11 0x2c23024449195d2c2544228a8b5a1e8724208795f47d1611616a46c8c28a8b926b4244b16248d 76 0x4004018005000400001 124 0x100005104001a405,T 9 0x3bc7bce19971ce1624abaa14d5e4849393442e4e50aa99725c638b5a0e39cbd 117 0x800000600201801 113 0x2008421084010006000d006001,T 9 0x316b59772fa53589031c72b22bb8b195f5f55115b2fa2a2555632d6c08688afa9a13215f17a31cad77c7199754579 117 0x4600200881 126 0x4210842008001000680b] (by decide +kernel)
private def s691 := R 7 [T 13 0x11b1ab23636663dfb1b37845b0950f2479c7152b3854c731961824fc4fc4921ecf8bb83309243dc911f59cdb18d38a30eceb061223650509f943264f7 98 0x40000000040140010010060000001 102 0x6801000001,T 8 0x8298a2f4488624bd18a3d4b10638fc9764e850cdf2363ccc517a708286b297a3144885e90530579 109 0x200000200200c0001 60 0x100001084001a5050841010101010001,T 7 0x1250b31ae6f8929961256657109d93337c6594d5a44bc2e5252ea53581 112 0x2000400004004019001 95 0x1003249800340080040001,T 5 0x5545f54f1632d68f833a568f55e567 76 0x40104004018004000000001 124 0x100001104001a405] (by decide +kernel)
private def s692 := R 7 [T 8 0x1b222c3cca75ac5d4615692c28482a4f30b0a5e50ca313b2dd331751624c4a888915242525 94 0x40000000000100110600040001 100 0x4004004104001104001a005000001,T 12 0x31260468c24ac499962cc1a7a2d2a788eaaa8d88da3e43c0fb604b4a9e55533 99 0x10008008030000001 109 0x84011942000d2028421,T 9 0x3121632d66594325e1b66f90a1be5f4ae86faa24c8b295108d61525 92 0x100400441800100001 100 0x1004001a005000001] (by decide +kernel)
private def s693 := R 7 [T 9 0xb498d30a32ac48195951eaba8548c317e2dc5d11d58416e2fc9889224434ca9264474ad 88 0x11004004018000400001 98 0x100100068010000015,T 10 0x1610f68925845910212516440b324480b5a33723ccc91252c2848b38a688155569 102 0x400080001001006000401 84 0x1084001a4051846009401,T 9 0x1de3844edb10e368c6259513b36268cca96a1c22ec679b1346654c30f91c29296b 117 0x20000080010004600200801 126 0x4100100006803,T 7 0xa596a31c6099e19e52c20c5346f3ec4b8b48f22d4cd 86 0x8010010064200000001 108 0x9044001a0040023] (by decide +kernel)
private def s694 := R 7 [T 9 0x6b41962accd1ee2de55cdb68c70cd69656641a43f99d25ea982ddb71b65d567 124 0x100002004004019 68 0x8000200409044001a00440200000040201,T 8 0xb59d646d470c127a5b462d6758c9b8548c9132132bc873a121365cd6b0b15054b 105 0x80000000200204c00011 112 0x11084001a405085,T 9 0x3c41695b4a8afa27a276a8b2a648658e31ce828648dd5045b51d 78 0x100000000001001006000080000001 34 0x40100421000690142100011004010040100001,T 7 0x1a315f60c60c828e119ea190312714633cf3 117 0x1000804002600200801 126 0x8ad0400006803] (by decide +kernel)
private def s695 := R 7 [T 7 0x1ae38ca895729a17238c29d792ba37d3f0df27e55d37 109 0x1800002200200c0001 125 0x100010901000d003,T 8 0x6297d08d1122d5812625c459d410188590dac0951262584b9 112 0x4004018001 94 0x404040004008421000694142108021,T 10 0x16d0f114d2ca3c4b71be31c4cca39de18e544a69c6c5818a7386298e43cb317e38d7f 117 0x80010000600200801 126 0x24900120006803,T 8 0x18243c8896d1475a423aa593358437cbc8fb5445f4a888391125eb384c8b158541 98 0x1000000000010010060000801 34 0x40100421000690142100001004010040100001] (by decide +kernel)
private def s696 := R 7 [T 7 0xeb0eb1f619651875962ba8548bd0bd5d43adad3766683acb310632cf7 99 0x400000000000404008008030000001 74 0x4200042120069014210800400001,T 9 0xa58d2266b888289290e55847499254d311135c738b88ab12a15359c9b9252ecdb 84 0x400040040180800004001 96 0x1004001a4050051041,T 6 0x2f2c4aaa4e43bcaf9895a45dc5f55b27652c5f4ca98958d51 117 0x20000000004600200881 126 0x200842008001000680b,T 8 0xcc4244e484c0e74c6710967c5c5850b92124e56b 94 0x102000000100100600040081 98 0x42100069014218803] (by decide +kernel)

private theorem cube_0 : ClosedState (0x40040180000000000000000000000000000000, 0x40000000000000000000000000000000001a0040000000000000000000000000000000) := (@br2 164 _ _ (@br2 166 _ _ (@br2 102 _ _ (@br2 98 _ _ s358.down.1 (@br2 84 _ _ s130.down.1 (@br2 105 _ _ s436.down.1 (@br2 119 _ _ (@br2 96 _ _ s73.down.2.1 (@br2 80 _ _ s380.down.2.1 s383.down.1)) (@br2 91 _ _ s330.down.2.1 (@br2 175 _ _ s416.down.2.1 (@br2 161 _ _ (@br2 70 _ _ s269.down.2.1 (@br2 56 _ _ s169.down.2.1 s74.down.1)) s175.down.2.1))))))) (@br2 98 _ _ (@br2 212 _ _ (@br2 176 _ _ s691.down.1 (@br2 232 _ _ s237.down.2.1 (@br2 218 _ _ s428.down.2.1 s349.down.1))) (@br2 80 _ _ s276.down.2.1 (@br2 179 _ _ (@br2 122 _ _ s60.down.2.1 s186.down.1) (@br2 135 _ _ s213.down.2.1 s141.down.1)))) (@br2 100 _ _ (@br2 120 _ _ s378.down.2.1 (@br2 78 _ _ s619.down.2.1 (@br2 64 _ _ s252.down.2.1 (@br2 246 _ _ s440.down.2.1 (@br2 218 _ _ s303.down.1 s491.down.2.1))))) (@br2 96 _ _ (@br2 109 _ _ s216.down.1 (@br2 95 _ _ s222.down.2.1 (@br2 186 _ _ s313.down.2.1 s399.down.1))) (@br2 94 _ _ (@br2 74 _ _ s659.down.1 (@br2 109 _ _ s511.down.2.1 (@br2 95 _ _ s275.down.2.1 (@br2 123 _ _ s241.down.2.1 s243.down.1)))) (@br2 114 _ _ (@br2 80 _ _ s125.down.2.1 (@br2 84 _ _ s372.down.2.1 s2.down.1)) (@br2 108 _ _ (@br2 86 _ _ s522.down.1 (@br2 74 _ _ s455.down.2.1 s532.down.1)) s82.down.2.1))))))) (@br2 154 _ _ (@br2 96 _ _ (@br2 165 _ _ s492.down.2.1 (@br2 153 _ _ s467.down.2.1 s487.down.1)) (@br2 98 _ _ (@br2 111 _ _ s481.down.2.1 (@br2 161 _ _ s659.down.2.1 s546.down.1)) (@br2 94 _ _ (@br2 161 _ _ s516.down.2.1 s351.down.1) (@br2 114 _ _ s413.down.1 (@br2 108 _ _ (@br2 86 _ _ s641.down.1 s89.down.1) (@br2 110 _ _ (@br2 88 _ _ s464.down.2.1 s48.down.1) s134.down.2.1)))))) (@br2 160 _ _ (@br2 102 _ _ (@br2 176 _ _ (@br2 186 _ _ s306.down.2.1 s36.down.1) (@br2 186 _ _ (@br2 161 _ _ s574.down.2.1 s491.down.1) (@br2 196 _ _ s170.down.1 (@br2 206 _ _ s257.down.1 s544.down.2.1)))) (@br2 98 _ _ (@br2 179 _ _ s496.down.2.1 (@br2 135 _ _ s678.down.2.2.1 (@br2 80 _ _ s174.down.2.1 s178.down.1))) (@br2 100 _ _ (@br2 186 _ _ s584.down.2.1 (@br2 196 _ _ s488.down.1 (@br2 76 _ _ s255.down.2.1 s253.down.1))) (@br2 110 _ _ (@br2 88 _ _ s693.down.1 (@br2 76 _ _ s467.down.1 s674.down.1)) (@br2 114 _ _ (@br2 111 _ _ s113.down.2.1 (@br2 161 _ _ s688.down.2.2.1 s325.down.1)) (@br2 88 _ _ s243.down.2.1 (@br2 108 _ _ (@br2 86 _ _ s479.down.1 s187.down.1) s196.down.2.1))))))) (@br2 142 _ _ (@br2 176 _ _ (@br2 102 _ _ s371.down.1 (@br2 96 _ _ s483.down.2.1 (@br2 94 _ _ s608.down.2.1 s427.down.1))) (@br2 161 _ _ (@br2 102 _ _ s587.down.1 (@br2 130 _ _ s180.down.2.1 (@br2 165 _ _ s387.down.2.1 (@br2 109 _ _ s593.down.1 s400.down.1)))) (@br2 111 _ _ s351.down.2.1 (@br2 131 _ _ s298.down.1 (@br2 121 _ _ s511.down.1 (@br2 141 _ _ s68.down.1 s97.down.1)))))) (@br2 124 _ _ (@br2 175 _ _ (@br2 161 _ _ s433.down.1 s457.down.1) (@br2 163 _ _ (@br2 184 _ _ s159.down.2.1 (@br2 214 _ _ s197.down.2.1 (@br2 196 _ _ s648.down.1 s392.down.1))) (@br2 169 _ _ (@br2 184 _ _ s681.down.1 (@br2 202 _ _ (@br2 96 _ _ s322.down.2.1 s375.down.1) (@br2 220 _ _ s456.down.2.1 s76.down.1))) (@br2 184 _ _ s218.down.2.1 (@br2 181 _ _ s570.down.2.1 s606.down.1))))) (@br2 184 _ _ (@br2 130 _ _ (@br2 181 _ _ s566.down.1 s601.down.1) (@br2 100 _ _ (@br2 175 _ _ s250.down.2.1 s213.down.1) (@br2 94 _ _ (@br2 175 _ _ s170.down.2.1 (@br2 163 _ _ s409.down.2.1 s157.down.1)) (@br2 88 _ _ (@br2 175 _ _ s555.down.2.1 (@br2 145 _ _ s439.down.2.1 s225.down.1)) (@br2 175 _ _ s500.down.2.1 (@br2 163 _ _ s552.down.2.1 (@br2 169 _ _ s384.down.1 s369.down.2.1))))))) (@br2 130 _ _ (@br2 169 _ _ (@br2 202 _ _ s177.down.1 (@br2 214 _ _ s517.down.2.1 (@br2 196 _ _ s614.down.1 (@br2 226 _ _ s356.down.2.1 s233.down.1)))) (@br2 163 _ _ (@br2 214 _ _ s682.down.2.2.1 (@br2 232 _ _ s182.down.2.1 (@br2 220 _ _ s292.down.2.1 s237.down.1))) (@br2 175 _ _ (@br2 202 _ _ s288.down.1 (@br2 214 _ _ s183.down.2.1 (@br2 196 _ _ s640.down.2.1 s319.down.1))) (@br2 181 _ _ (@br2 196 _ _ (@br2 102 _ _ s300.down.2.1 (@br2 108 _ _ s198.down.2.1 s251.down.1)) (@br2 214 _ _ s293.down.2.1 (@br2 202 _ _ s557.down.1 (@br2 226 _ _ s203.down.2.1 (@br2 220 _ _ s669.down.2.1 s576.down.1))))) s476.down.1)))) (@br2 100 _ _ (@br2 202 _ _ (@br2 169 _ _ s99.down.1 (@br2 175 _ _ s551.down.2.1 (@br2 145 _ _ s598.down.2.1 s409.down.1))) (@br2 175 _ _ s589.down.1 (@br2 169 _ _ s662.down.2.1 s202.down.1))) (@br2 175 _ _ s631.down.1 (@br2 169 _ _ s13.down.1 s281.down.1)))))))))) (@br2 154 _ _ (@br2 176 _ _ (@br2 153 _ _ (@br2 193 _ _ s47.down.1 (@br2 200 _ _ s536.down.1 (@br2 186 _ _ s320.down.1 (@br2 109 _ _ s77.down.1 (@br2 207 _ _ s687.down.2.1 (@br2 117 _ _ s69.down.2.1 (@br2 85 _ _ s689.down.2.2.1 s422.down.1))))))) (@br2 125 _ _ (@br2 108 _ _ (@br2 95 _ _ s4.down.2.1 (@br2 109 _ _ s476.down.2.1 s317.down.1)) (@br2 110 _ _ s556.down.2.1 (@br2 94 _ _ s412.down.2.1 s312.down.1))) (@br2 161 _ _ (@br2 192 _ _ s290.down.1 (@br2 159 _ _ s562.down.2.1 (@br2 203 _ _ s53.down.1 (@br2 82 _ _ (@br2 236 _ _ s477.down.2.1 (@br2 258 _ _ s485.down.2.1 (@br2 269 _ _ s605.down.1 s580.down.2.1))) (@br2 71 _ _ s96.down.1 s336.down.1))))) (@br2 169 _ _ (@br2 111 _ _ s335.down.2.1 (@br2 195 _ _ s546.down.2.1 (@br2 160 _ _ s158.down.2.1 s154.down.1))) (@br2 185 _ _ s322.down.1 (@br2 177 _ _ (@br2 109 _ _ s695.down.1 (@br2 117 _ _ s526.down.2.1 s455.down.1)) (@br2 145 _ _ (@br2 167 _ _ s665.down.1 s523.down.1) s71.down.2.1))))))) (@br2 161 _ _ (@br2 188 _ _ (@br2 110 _ _ (@br2 192 _ _ s207.down.2.1 s264.down.1) (@br2 94 _ _ (@br2 192 _ _ s130.down.2.1 (@br2 82 _ _ s314.down.2.1 s20.down.1)) (@br2 114 _ _ (@br2 123 _ _ s103.down.2.1 (@br2 165 _ _ s510.down.2.1 s600.down.1)) (@br2 98 _ _ s296.down.1 (@br2 96 _ _ (@br2 111 _ _ s116.down.2.1 s70.down.1) (@br2 108 _ _ (@br2 90 _ _ s155.down.2.1 (@br2 74 _ _ s460.down.2.1 (@br2 86 _ _ s512.down.1 s550.down.2.1))) s278.down.2.1)))))) (@br2 192 _ _ (@br2 166 _ _ s348.down.2.1 (@br2 178 _ _ s682.down.2.1 (@br2 174 _ _ s434.down.1 s403.down.1))) (@br2 156 _ _ (@br2 182 _ _ s517.down.1 (@br2 178 _ _ s263.down.2.1 s395.down.1)) (@br2 160 _ _ (@br2 178 _ _ s87.down.2.1 (@br2 190 _ _ s339.down.2.1 s148.down.1)) (@br2 196 _ _ (@br2 182 _ _ (@br2 82 _ _ s668.down.1 s131.down.1) (@br2 178 _ _ s620.down.2.1 (@br2 174 _ _ s72.down.1 (@br2 186 _ _ s622.down.1 s640.down.1)))) s471.down.1))))) (@br2 155 _ _ (@br2 131 _ _ s344.down.2.1 (@br2 151 _ _ s595.down.2.1 (@br2 111 _ _ s418.down.1 (@br2 171 _ _ s654.down.1 (@br2 166 _ _ s482.down.1 s452.down.2.1))))) (@br2 179 _ _ (@br2 169 _ _ (@br2 160 _ _ s168.down.2.1 (@br2 168 _ _ s172.down.2.1 s129.down.1)) (@br2 165 _ _ (@br2 131 _ _ s500.down.1 (@br2 147 _ _ s136.down.2.1 (@br2 159 _ _ s592.down.2.1 s271.down.1))) (@br2 157 _ _ (@br2 171 _ _ s627.down.1 (@br2 166 _ _ s514.down.1 s603.down.1)) (@br2 145 _ _ (@br2 166 _ _ s686.down.1 s0.down.1) (@br2 125 _ _ s315.down.1 s122.down.1))))) (@br2 143 _ _ (@br2 188 _ _ s365.down.2.1 (@br2 185 _ _ s542.down.2.1 (@br2 167 _ _ s205.down.2.1 s158.down.1))) (@br2 167 _ _ (@br2 188 _ _ (@br2 151 _ _ s315.down.2.1 (@br2 131 _ _ s320.down.2.1 (@br2 145 _ _ s286.down.2.1 s272.down.1))) (@br2 168 _ _ s326.down.2.1 (@br2 156 _ _ s545.down.2.1 (@br2 160 _ _ s682.down.1 (@br2 192 _ _ s646.down.2.1 s617.down.2.1))))) (@br2 134 _ _ s284.down.1 s295.down.1))))))) (@br2 124 _ _ (@br2 158 _ _ (@br2 184 _ _ (@br2 136 _ _ s271.down.2.1 (@br2 146 _ _ s386.down.2.1 s282.down.1)) (@br2 168 _ _ (@br2 100 _ _ s283.down.2.1 s6.down.1) (@br2 180 _ _ (@br2 175 _ _ s486.down.2.1 s19.down.1) (@br2 160 _ _ (@br2 174 _ _ s185.down.2.1 s184.down.1) (@br2 156 _ _ (@br2 182 _ _ s285.down.2.1 s156.down.1) (@br2 196 _ _ (@br2 170 _ _ s538.down.2.1 (@br2 174 _ _ s5.down.1 s27.down.1)) s480.down.2.1)))))) (@br2 167 _ _ (@br2 168 _ _ s12.down.1 (@br2 188 _ _ (@br2 151 _ _ s253.down.2.1 (@br2 165 _ _ s303.down.2.1 (@br2 123 _ _ s220.down.2.1 s200.down.1))) (@br2 160 _ _ (@br2 186 _ _ s443.down.1 (@br2 194 _ _ s310.down.2.1 s314.down.1)) (@br2 180 _ _ (@br2 151 _ _ s361.down.1 (@br2 179 _ _ s613.down.2.1 (@br2 123 _ _ s465.down.2.1 s192.down.1))) (@br2 192 _ _ (@br2 182 _ _ s608.down.1 (@br2 178 _ _ s554.down.1 (@br2 174 _ _ s359.down.2.1 s114.down.1))) (@br2 156 _ _ (@br2 182 _ _ s413.down.2.1 (@br2 190 _ _ s381.down.2.1 s408.down.1)) s590.down.1)))))) (@br2 161 _ _ (@br2 113 _ _ (@br2 165 _ _ s533.down.2.1 (@br2 77 _ _ s367.down.1 (@br2 66 _ _ (@br2 220 _ _ s184.down.2.1 s181.down.1) (@br2 55 _ _ s601.down.2.1 s595.down.1)))) (@br2 86 _ _ (@br2 108 _ _ (@br2 165 _ _ s150.down.2.1 s3.down.1) (@br2 109 _ _ (@br2 96 _ _ s333.down.2.1 (@br2 100 _ _ s678.down.1 s330.down.1)) (@br2 119 _ _ s693.down.2.2.2.1 (@br2 114 _ _ s489.down.2.1 (@br2 111 _ _ s176.down.1 s508.down.1))))) (@br2 122 _ _ (@br2 168 _ _ s334.down.2.1 (@br2 180 _ _ s448.down.2.1 (@br2 156 _ _ s85.down.2.1 (@br2 160 _ _ s287.down.2.1 (@br2 188 _ _ s362.down.2.1 s255.down.1))))) (@br2 77 _ _ (@br2 212 _ _ s462.down.1 (@br2 185 _ _ s153.down.1 (@br2 203 _ _ (@br2 151 _ _ s65.down.2.1 s161.down.1) (@br2 221 _ _ (@br2 169 _ _ s61.down.2.1 s71.down.1) s167.down.1)))) (@br2 68 _ _ (@br2 212 _ _ s447.down.2.1 (@br2 203 _ _ s552.down.1 (@br2 185 _ _ s590.down.2.1 s465.down.1))) (@br2 185 _ _ (@br2 50 _ _ s229.down.1 (@br2 32 _ _ s111.down.1 (@br2 41 _ _ (@br2 107 _ _ s146.down.2.1 s223.down.1) s41.down.1))) (@br2 203 _ _ (@br2 50 _ _ s127.down.1 (@br2 109 _ _ s504.down.2.1 s410.down.1)) (@br2 174 _ _ s152.down.2.1 (@br2 180 _ _ s694.down.1 s267.down.1))))))))) (@br2 155 _ _ (@br2 151 _ _ s687.down.1 (@br2 156 _ _ s598.down.1 (@br2 166 _ _ (@br2 165 _ _ s622.down.2.1 (@br2 125 _ _ s336.down.2.1 (@br2 153 _ _ s441.down.2.1 s344.down.1))) (@br2 171 _ _ (@br2 168 _ _ s18.down.2.1 (@br2 180 _ _ s204.down.2.1 s275.down.1)) (@br2 146 _ _ s116.down.1 (@br2 111 _ _ (@br2 181 _ _ s240.down.2.1 s328.down.1) s550.down.1)))))) (@br2 179 _ _ (@br2 165 _ _ (@br2 160 _ _ s257.down.2.1 (@br2 125 _ _ s298.down.2.1 s299.down.1)) (@br2 157 _ _ (@br2 88 _ _ s338.down.1 (@br2 198 _ _ s533.down.1 (@br2 209 _ _ (@br2 66 _ _ s102.down.2.1 (@br2 44 _ _ s231.down.2.1 (@br2 33 _ _ s656.down.2.1 s30.down.1))) s224.down.1))) (@br2 159 _ _ s664.down.2.1 (@br2 163 _ _ s612.down.2.1 (@br2 166 _ _ s551.down.1 (@br2 160 _ _ s501.down.2.1 s354.down.1)))))) (@br2 170 _ _ (@br2 113 _ _ (@br2 153 _ _ s377.down.2.1 s346.down.1) (@br2 95 _ _ s423.down.1 (@br2 185 _ _ (@br2 168 _ _ s8.down.2.1 (@br2 112 _ _ s691.down.2.2.1 s321.down.1)) (@br2 122 _ _ s634.down.1 (@br2 194 _ _ s44.down.1 (@br2 68 _ _ s549.down.1 (@br2 77 _ _ (@br2 203 _ _ s405.down.2.1 s262.down.1) s480.down.1))))))) (@br2 143 _ _ (@br2 182 _ _ s394.down.1 (@br2 188 _ _ s581.down.1 (@br2 185 _ _ s499.down.1 (@br2 194 _ _ s519.down.1 s463.down.1)))) (@br2 146 _ _ (@br2 188 _ _ s574.down.1 (@br2 182 _ _ s636.down.1 (@br2 185 _ _ s425.down.1 (@br2 194 _ _ s418.down.2.1 s43.down.1)))) s633.down.1)))))))) (@br2 134 _ _ (@br2 160 _ _ (@br2 100 _ _ (@br2 161 _ _ s391.down.1 s440.down.1) (@br2 112 _ _ (@br2 92 _ _ s692.down.2.2.1 (@br2 180 _ _ s503.down.1 (@br2 84 _ _ s174.down.1 (@br2 196 _ _ s566.down.2.1 s56.down.1)))) (@br2 110 _ _ s667.down.2.1 (@br2 98 _ _ s50.down.1 (@br2 102 _ _ (@br2 88 _ _ s41.down.2.1 (@br2 82 _ _ s450.down.2.1 s228.down.1)) s556.down.1))))) (@br2 178 _ _ (@br2 100 _ _ (@br2 196 _ _ s194.down.1 (@br2 180 _ _ s681.down.2.2.1 (@br2 188 _ _ s200.down.2.1 s326.down.1))) (@br2 88 _ _ s456.down.1 (@br2 112 _ _ (@br2 92 _ _ s227.down.2.1 (@br2 84 _ _ s341.down.2.1 s356.down.1)) (@br2 94 _ _ (@br2 92 _ _ s266.down.2.1 (@br2 108 _ _ s557.down.2.1 (@br2 68 _ _ s176.down.2.1 s24.down.1))) (@br2 96 _ _ s670.down.2.1 s602.down.1))))) (@br2 184 _ _ (@br2 88 _ _ s544.down.1 (@br2 100 _ _ (@br2 163 _ _ s157.down.2.1 (@br2 157 _ _ s522.down.2.1 s662.down.1)) (@br2 112 _ _ (@br2 108 _ _ s33.down.2.1 (@br2 180 _ _ s99.down.2.1 s10.down.1)) (@br2 94 _ _ s355.down.1 s339.down.1)))) (@br2 100 _ _ (@br2 196 _ _ (@br2 174 _ _ s637.down.2.1 (@br2 158 _ _ s505.down.2.1 (@br2 170 _ _ s518.down.1 s331.down.1))) (@br2 202 _ _ s464.down.1 s628.down.2.1)) (@br2 112 _ _ (@br2 202 _ _ s347.down.1 (@br2 214 _ _ s441.down.1 (@br2 190 _ _ s498.down.1 (@br2 196 _ _ (@br2 94 _ _ s692.down.1 (@br2 82 _ _ s651.down.2.1 (@br2 70 _ _ s105.down.1 s582.down.1))) s603.down.2.1)))) (@br2 94 _ _ (@br2 196 _ _ (@br2 157 _ _ s308.down.2.1 (@br2 151 _ _ s299.down.2.1 (@br2 163 _ _ s396.down.2.1 s66.down.1))) s144.down.1) s437.down.2.1)))))) (@br2 114 _ _ (@br2 76 _ _ (@br2 184 _ _ (@br2 188 _ _ s647.down.2.1 (@br2 212 _ _ s454.down.1 (@br2 108 _ _ s427.down.2.1 s14.down.1))) (@br2 160 _ _ (@br2 188 _ _ s209.down.1 (@br2 194 _ _ s160.down.1 (@br2 174 _ _ s561.down.2.1 (@br2 168 _ _ s249.down.2.1 (@br2 190 _ _ s621.down.1 s402.down.1))))) (@br2 166 _ _ (@br2 156 _ _ s691.down.2.2.2.1 (@br2 188 _ _ (@br2 179 _ _ s629.down.2.1 s449.down.1) (@br2 168 _ _ s329.down.2.1 (@br2 196 _ _ s90.down.1 s335.down.1)))) (@br2 112 _ _ (@br2 98 _ _ s690.down.1 s51.down.1) (@br2 136 _ _ (@br2 170 _ _ s72.down.2.1 s16.down.1) (@br2 130 _ _ (@br2 176 _ _ s560.down.2.1 s442.down.1) (@br2 94 _ _ s215.down.1 s458.down.1))))))) (@br2 188 _ _ (@br2 94 _ _ (@br2 92 _ _ s525.down.2.1 (@br2 156 _ _ s394.down.2.1 (@br2 52 _ _ s404.down.1 s570.down.1))) (@br2 136 _ _ (@br2 60 _ _ (@br2 80 _ _ s68.down.2.1 s139.down.1) (@br2 108 _ _ s618.down.2.1 (@br2 156 _ _ s685.down.2.2.1 s373.down.1))) (@br2 82 _ _ (@br2 184 _ _ s656.down.1 (@br2 160 _ _ s396.down.1 (@br2 166 _ _ s35.down.1 s308.down.1))) (@br2 130 _ _ (@br2 92 _ _ s584.down.1 (@br2 80 _ _ s282.down.2.1 (@br2 96 _ _ s400.down.2.1 s406.down.1))) (@br2 160 _ _ (@br2 58 _ _ s399.down.2.1 (@br2 70 _ _ s239.down.1 s562.down.1)) (@br2 64 _ _ (@br2 202 _ _ s307.down.2.1 (@br2 102 _ _ s509.down.2.1 s445.down.1)) s124.down.1)))))) (@br2 156 _ _ (@br2 159 _ _ s568.down.2.1 (@br2 169 _ _ (@br2 161 _ _ s428.down.1 s117.down.1) (@br2 194 _ _ s210.down.1 (@br2 179 _ _ (@br2 160 _ _ s349.down.2.1 s107.down.1) (@br2 189 _ _ (@br2 160 _ _ s224.down.2.1 s252.down.1) s197.down.1))))) (@br2 92 _ _ (@br2 88 _ _ (@br2 86 _ _ s279.down.2.1 (@br2 146 _ _ s258.down.2.1 s191.down.1)) (@br2 112 _ _ (@br2 111 _ _ s261.down.2.1 (@br2 146 _ _ s541.down.2.1 (@br2 91 _ _ s195.down.2.1 s250.down.1))) (@br2 94 _ _ (@br2 166 _ _ s446.down.2.1 s208.down.1) (@br2 82 _ _ (@br2 160 _ _ s688.down.1 (@br2 166 _ _ s390.down.1 s514.down.2.1)) (@br2 130 _ _ (@br2 64 _ _ s178.down.2.1 (@br2 52 _ _ s337.down.2.1 s175.down.1)) (@br2 64 _ _ (@br2 166 _ _ (@br2 196 _ _ s521.down.2.1 s604.down.1) s211.down.2.1) s459.down.2.1)))))) (@br2 108 _ _ (@br2 160 _ _ s113.down.1 (@br2 112 _ _ s635.down.2.1 (@br2 166 _ _ s280.down.1 (@br2 130 _ _ s642.down.2.1 (@br2 82 _ _ s672.down.1 (@br2 136 _ _ s168.down.1 s676.down.2.1)))))) (@br2 180 _ _ (@br2 84 _ _ (@br2 125 _ _ s80.down.2.1 (@br2 97 _ _ s534.down.2.1 (@br2 146 _ _ s435.down.2.1 (@br2 83 _ _ s194.down.2.1 (@br2 62 _ _ s355.down.2.1 (@br2 55 _ _ s431.down.2.1 s385.down.1)))))) (@br2 60 _ _ (@br2 98 _ _ s338.down.2.1 (@br2 86 _ _ s644.down.2.1 s37.down.1)) (@br2 44 _ _ (@br2 88 _ _ s630.down.1 s505.down.1) (@br2 68 _ _ (@br2 82 _ _ s451.down.2.1 (@br2 102 _ _ s304.down.2.1 (@br2 94 _ _ s499.down.2.1 s580.down.1))) (@br2 112 _ _ s564.down.2.1 (@br2 88 _ _ s624.down.1 s534.down.1)))))) (@br2 196 _ _ (@br2 84 _ _ (@br2 166 _ _ s520.down.1 (@br2 112 _ _ s535.down.2.1 (@br2 82 _ _ s502.down.2.1 (@br2 94 _ _ s643.down.2.1 (@br2 130 _ _ s397.down.2.1 (@br2 88 _ _ s473.down.2.1 s567.down.1)))))) (@br2 96 _ _ s407.down.2.1 (@br2 94 _ _ s667.down.1 (@br2 82 _ _ s478.down.2.1 s411.down.1)))) (@br2 84 _ _ (@br2 204 _ _ (@br2 176 _ _ s503.down.2.1 s415.down.1) (@br2 220 _ _ (@br2 176 _ _ s366.down.1 s543.down.1) (@br2 176 _ _ s430.down.1 s83.down.1))) s515.down.1)))))))) (@br2 119 _ _ (@br2 96 _ _ (@br2 184 _ _ (@br2 130 _ _ s265.down.2.1 (@br2 136 _ _ s238.down.2.1 (@br2 76 _ _ s645.down.1 (@br2 94 _ _ s448.down.1 (@br2 108 _ _ s493.down.2.1 s401.down.1))))) (@br2 136 _ _ (@br2 174 _ _ s144.down.2.1 s198.down.1) (@br2 178 _ _ (@br2 82 _ _ s653.down.1 (@br2 130 _ _ s346.down.2.1 (@br2 94 _ _ s249.down.1 s186.down.2.1))) (@br2 166 _ _ (@br2 174 _ _ s586.down.1 (@br2 94 _ _ s490.down.1 (@br2 84 _ _ s635.down.1 (@br2 74 _ _ (@br2 76 _ _ s680.down.1 s374.down.1) s5.down.2.1)))) s79.down.1)))) (@br2 102 _ _ (@br2 94 _ _ (@br2 101 _ _ s488.down.2.1 (@br2 91 _ _ s389.down.2.1 (@br2 71 _ _ s379.down.1 (@br2 141 _ _ s370.down.2.1 (@br2 131 _ _ s382.down.2.1 s221.down.1))))) (@br2 112 _ _ (@br2 84 _ _ s624.down.2.1 (@br2 184 _ _ s680.down.2.2.1 s162.down.1)) (@br2 130 _ _ (@br2 184 _ _ s89.down.2.1 (@br2 84 _ _ s543.down.2.1 s524.down.1)) (@br2 82 _ _ (@br2 184 _ _ (@br2 80 _ _ s49.down.2.1 (@br2 84 _ _ s607.down.2.1 s363.down.1)) (@br2 166 _ _ s273.down.1 s481.down.1)) (@br2 166 _ _ (@br2 64 _ _ (@br2 184 _ _ s296.down.2.1 (@br2 159 _ _ s77.down.2.1 (@br2 169 _ _ s686.down.2.2.1 (@br2 179 _ _ s92.down.2.1 s110.down.1)))) s238.down.1) (@br2 160 _ _ (@br2 70 _ _ s658.down.1 (@br2 58 _ _ s651.down.1 s357.down.1)) s540.down.1)))))) (@br2 112 _ _ (@br2 90 _ _ (@br2 95 _ _ s618.down.1 s61.down.1) (@br2 132 _ _ s389.down.1 (@br2 108 _ _ (@br2 94 _ _ s297.down.2.1 (@br2 98 _ _ s281.down.2.1 s324.down.1)) (@br2 87 _ _ s368.down.2.1 (@br2 99 _ _ (@br2 156 _ _ s6.down.2.1 s73.down.1) (@br2 93 _ _ s143.down.1 s523.down.2.1)))))) (@br2 98 _ _ (@br2 166 _ _ (@br2 108 _ _ s307.down.1 (@br2 84 _ _ s696.down.2.1 s4.down.1)) (@br2 136 _ _ s478.down.1 (@br2 130 _ _ s631.down.2.1 (@br2 160 _ _ (@br2 82 _ _ s689.down.2.1 s305.down.1) (@br2 184 _ _ s547.down.2.1 s59.down.1))))) (@br2 108 _ _ (@br2 94 _ _ (@br2 184 _ _ s244.down.1 (@br2 166 _ _ (@br2 170 _ _ s149.down.2.1 (@br2 74 _ _ s531.down.2.1 s256.down.1)) (@br2 142 _ _ s181.down.2.1 (@br2 178 _ _ s643.down.1 s372.down.1)))) (@br2 82 _ _ (@br2 166 _ _ (@br2 84 _ _ s187.down.2.1 s279.down.1) (@br2 184 _ _ s75.down.1 (@br2 136 _ _ s616.down.2.1 s353.down.1))) (@br2 166 _ _ (@br2 74 _ _ s495.down.1 s203.down.1) (@br2 142 _ _ s652.down.1 (@br2 178 _ _ s653.down.2.1 (@br2 136 _ _ s368.down.1 (@br2 70 _ _ s660.down.2.1 s421.down.1))))))) (@br2 122 _ _ s270.down.1 (@br2 94 _ _ (@br2 107 _ _ s677.down.1 (@br2 109 _ _ (@br2 92 _ _ s398.down.2.1 (@br2 76 _ _ s444.down.1 s283.down.1)) (@br2 113 _ _ s462.down.2.1 (@br2 103 _ _ (@br2 92 _ _ s112.down.2.1 (@br2 84 _ _ s221.down.2.1 (@br2 132 _ _ s88.down.2.1 s150.down.1))) (@br2 101 _ _ (@br2 115 _ _ s199.down.2.1 s193.down.1) (@br2 105 _ _ (@br2 95 _ _ s345.down.2.1 (@br2 158 _ _ s288.down.2.1 (@br2 165 _ _ s528.down.2.1 (@br2 130 _ _ s618.down.2.2.1 (@br2 74 _ _ s648.down.2.1 s507.down.1))))) s15.down.2.1)))))) (@br2 86 _ _ s686.down.2.1 s542.down.1)))))))) (@br2 159 _ _ (@br2 94 _ _ (@br2 125 _ _ (@br2 166 _ _ s644.down.1 (@br2 136 _ _ s466.down.2.1 (@br2 184 _ _ s625.down.2.1 s214.down.1))) (@br2 113 _ _ (@br2 184 _ _ s268.down.1 (@br2 176 _ _ s621.down.2.1 (@br2 188 _ _ (@br2 142 _ _ s54.down.2.1 s102.down.1) s108.down.1))) (@br2 115 _ _ s545.down.1 (@br2 112 _ _ (@br2 101 _ _ s379.down.2.1 (@br2 167 _ _ s52.down.2.1 s132.down.1)) (@br2 110 _ _ (@br2 184 _ _ s229.down.2.1 s287.down.1) (@br2 120 _ _ s474.down.1 (@br2 121 _ _ (@br2 107 _ _ s387.down.1 s405.down.1) s468.down.2.1))))))) (@br2 74 _ _ (@br2 184 _ _ (@br2 125 _ _ s403.down.2.1 (@br2 113 _ _ s610.down.2.1 (@br2 155 _ _ s209.down.2.1 s123.down.1))) (@br2 166 _ _ (@br2 174 _ _ s444.down.2.1 (@br2 234 _ _ s183.down.1 (@br2 224 _ _ s506.down.1 (@br2 214 _ _ s149.down.1 s129.down.2.1)))) (@br2 142 _ _ s342.down.1 (@br2 130 _ _ s417.down.2.1 (@br2 178 _ _ (@br2 100 _ _ s173.down.1 (@br2 88 _ _ s115.down.2.1 s147.down.1)) (@br2 160 _ _ s26.down.1 (@br2 136 _ _ s593.down.2.1 s664.down.1))))))) (@br2 84 _ _ (@br2 184 _ _ (@br2 155 _ _ s360.down.2.1 (@br2 179 _ _ s497.down.1 (@br2 158 _ _ s256.down.2.1 (@br2 176 _ _ s218.down.1 s112.down.1)))) (@br2 174 _ _ (@br2 188 _ _ s76.down.2.1 s165.down.1) (@br2 204 _ _ (@br2 176 _ _ s323.down.1 s393.down.1) (@br2 194 _ _ s100.down.1 (@br2 214 _ _ s196.down.1 (@br2 254 _ _ (@br2 188 _ _ s421.down.2.1 s136.down.1) (@br2 224 _ _ (@br2 188 _ _ s429.down.2.1 s304.down.1) (@br2 176 _ _ s565.down.1 (@br2 188 _ _ s549.down.2.1 s242.down.1))))))))) (@br2 99 _ _ (@br2 125 _ _ s585.down.2.1 (@br2 161 _ _ (@br2 174 _ _ s262.down.2.1 s265.down.1) (@br2 169 _ _ s683.down.2.1 (@br2 153 _ _ s291.down.2.1 s84.down.1)))) (@br2 109 _ _ (@br2 184 _ _ s274.down.1 (@br2 174 _ _ (@br2 64 _ _ s114.down.2.1 (@br2 34 _ _ s212.down.2.1 (@br2 24 _ _ s453.down.2.1 (@br2 54 _ _ s208.down.2.1 (@br2 14 _ _ s587.down.2.1 s501.down.1))))) (@br2 194 _ _ s164.down.1 (@br2 204 _ _ (@br2 34 _ _ s235.down.2.1 s245.down.1) (@br2 64 _ _ (@br2 214 _ _ s423.down.2.1 s292.down.1) s104.down.1))))) (@br2 89 _ _ (@br2 174 _ _ (@br2 64 _ _ s59.down.2.1 (@br2 34 _ _ s230.down.2.1 s98.down.1)) (@br2 184 _ _ (@br2 188 _ _ s126.down.2.1 s227.down.1) (@br2 64 _ _ (@br2 204 _ _ s234.down.2.1 s190.down.1) (@br2 204 _ _ s109.down.1 (@br2 194 _ _ s286.down.1 s579.down.1))))) (@br2 184 _ _ s261.down.1 (@br2 174 _ _ (@br2 96 _ _ s223.down.2.1 s34.down.1) (@br2 64 _ _ (@br2 194 _ _ s100.down.2.1 (@br2 214 _ _ s247.down.2.1 (@br2 224 _ _ s426.down.2.1 s548.down.1))) (@br2 194 _ _ (@br2 54 _ _ s143.down.2.1 s266.down.1) (@br2 54 _ _ s121.down.1 (@br2 204 _ _ (@br2 44 _ _ s594.down.1 s526.down.1) s402.down.2.1)))))))))))) (@br2 109 _ _ (@br2 184 _ _ (@br2 112 _ _ (@br2 76 _ _ s606.down.2.1 (@br2 108 _ _ s135.down.2.1 (@br2 132 _ _ s142.down.2.1 (@br2 84 _ _ s553.down.2.1 s417.down.1)))) (@br2 168 _ _ (@br2 76 _ _ s401.down.2.1 s22.down.1) (@br2 105 _ _ (@br2 131 _ _ s694.down.2.1 s378.down.1) (@br2 175 _ _ (@br2 98 _ _ s244.down.2.1 (@br2 77 _ _ s225.down.2.1 (@br2 84 _ _ s438.down.2.1 s398.down.1))) (@br2 182 _ _ s17.down.1 (@br2 98 _ _ (@br2 189 _ _ s385.down.2.1 (@br2 203 _ _ s439.down.1 (@br2 210 _ _ s626.down.2.1 s120.down.1))) (@br2 84 _ _ (@br2 189 _ _ s665.down.2.1 (@br2 203 _ _ s466.down.1 s82.down.1)) s55.down.1))))))) (@br2 174 _ _ (@br2 132 _ _ (@br2 143 _ _ s248.down.2.1 (@br2 161 _ _ s52.down.1 s507.down.2.1)) (@br2 108 _ _ (@br2 176 _ _ s515.down.2.1 (@br2 160 _ _ s367.down.2.1 (@br2 136 _ _ s519.down.2.1 (@br2 188 _ _ s475.down.2.1 (@br2 180 _ _ s83.down.2.1 s133.down.1))))) (@br2 76 _ _ (@br2 188 _ _ s373.down.2.1 (@br2 212 _ _ s397.down.1 (@br2 204 _ _ s38.down.1 (@br2 196 _ _ s429.down.1 s384.down.2.1)))) (@br2 100 _ _ (@br2 188 _ _ s655.down.1 (@br2 180 _ _ s1.down.1 (@br2 196 _ _ (@br2 92 _ _ s532.down.2.1 (@br2 236 _ _ s363.down.2.1 (@br2 204 _ _ s245.down.2.1 (@br2 28 _ _ s332.down.2.1 (@br2 12 _ _ s497.down.2.1 s15.down.1))))) (@br2 204 _ _ s309.down.2.1 (@br2 212 _ _ s498.down.2.1 (@br2 236 _ _ s512.down.2.1 s258.down.1)))))) (@br2 60 _ _ s477.down.1 (@br2 92 _ _ (@br2 96 _ _ s228.down.2.1 (@br2 112 _ _ s420.down.1 s63.down.1)) (@br2 84 _ _ (@br2 188 _ _ s206.down.2.1 (@br2 180 _ _ s165.down.2.1 (@br2 204 _ _ s153.down.2.1 (@br2 212 _ _ s375.down.2.1 s234.down.1)))) s691.down.2.1))))))) (@br2 194 _ _ (@br2 84 _ _ (@br2 160 _ _ s578.down.1 (@br2 168 _ _ s312.down.2.1 (@br2 163 _ _ s201.down.2.1 s125.down.1))) (@br2 74 _ _ (@br2 168 _ _ s318.down.2.1 s151.down.1) (@br2 94 _ _ (@br2 168 _ _ s342.down.2.1 (@br2 112 _ _ s140.down.2.1 s219.down.1)) (@br2 64 _ _ (@br2 112 _ _ s162.down.2.1 (@br2 178 _ _ s95.down.2.1 s166.down.1)) (@br2 34 _ _ (@br2 88 _ _ s424.down.2.1 (@br2 76 _ _ s554.down.2.1 s539.down.1)) (@br2 54 _ _ (@br2 98 _ _ s145.down.2.1 s254.down.1) (@br2 98 _ _ s695.down.2.2.2.1 (@br2 78 _ _ s694.down.2.2.1 s222.down.1)))))))) (@br2 169 _ _ (@br2 94 _ _ (@br2 204 _ _ s513.down.1 (@br2 224 _ _ s374.down.2.1 (@br2 214 _ _ s666.down.2.1 (@br2 254 _ _ s395.down.2.1 (@br2 234 _ _ s473.down.1 s425.down.2.1))))) (@br2 84 _ _ (@br2 204 _ _ s600.down.2.1 (@br2 214 _ _ s518.down.2.1 (@br2 224 _ _ s520.down.2.1 (@br2 244 _ _ (@br2 182 _ _ s254.down.2.1 s199.down.1) s142.down.1)))) (@br2 74 _ _ (@br2 204 _ _ s408.down.2.1 (@br2 224 _ _ s484.down.2.1 (@br2 214 _ _ s422.down.2.1 (@br2 234 _ _ s591.down.1 s310.down.1)))) (@br2 204 _ _ (@br2 34 _ _ s42.down.1 (@br2 64 _ _ s350.down.1 (@br2 44 _ _ (@br2 151 _ _ s193.down.2.1 (@br2 195 _ _ s38.down.2.1 (@br2 206 _ _ s576.down.2.1 s447.down.1))) s189.down.1))) (@br2 64 _ _ (@br2 214 _ _ s620.down.1 (@br2 224 _ _ s646.down.1 s583.down.1)) (@br2 214 _ _ (@br2 54 _ _ s575.down.1 (@br2 158 _ _ s70.down.2.1 s152.down.1)) s241.down.1)))))) (@br2 179 _ _ (@br2 94 _ _ (@br2 204 _ _ s461.down.2.1 (@br2 224 _ _ s317.down.2.1 (@br2 214 _ _ s669.down.1 (@br2 234 _ _ s457.down.2.1 (@br2 244 _ _ s333.down.1 s236.down.2.1))))) (@br2 204 _ _ (@br2 84 _ _ s371.down.2.1 (@br2 74 _ _ s683.down.1 (@br2 34 _ _ s649.down.1 (@br2 64 _ _ s663.down.1 s7.down.1)))) (@br2 84 _ _ (@br2 214 _ _ s558.down.2.1 (@br2 224 _ _ s641.down.2.1 (@br2 254 _ _ s419.down.2.1 (@br2 234 _ _ s451.down.1 s359.down.1)))) (@br2 74 _ _ (@br2 224 _ _ s636.down.2.1 (@br2 214 _ _ s647.down.1 (@br2 234 _ _ s452.down.1 s93.down.1))) (@br2 64 _ _ (@br2 214 _ _ s677.down.2.1 (@br2 224 _ _ s486.down.1 s541.down.1)) (@br2 214 _ _ (@br2 54 _ _ s309.down.1 (@br2 158 _ _ s677.down.2.2.1 (@br2 113 _ _ s0.down.2.1 (@br2 122 _ _ s66.down.2.1 s62.down.1)))) s671.down.2.1)))))) (@br2 204 _ _ (@br2 170 _ _ s280.down.2.1 s159.down.1) (@br2 214 _ _ (@br2 170 _ _ s211.down.1 (@br2 161 _ _ s235.down.1 s434.down.2.1)) (@br2 94 _ _ (@br2 224 _ _ s630.down.2.1 (@br2 234 _ _ s382.down.1 (@br2 244 _ _ s137.down.1 (@br2 254 _ _ s494.down.1 (@br2 74 _ _ s192.down.2.1 (@br2 89 _ _ s79.down.2.1 s92.down.1)))))) (@br2 84 _ _ (@br2 224 _ _ s604.down.2.1 (@br2 254 _ _ s461.down.1 (@br2 244 _ _ (@br2 74 _ _ s239.down.2.1 s11.down.1) (@br2 74 _ _ s226.down.2.1 s58.down.1)))) (@br2 74 _ _ (@br2 224 _ _ s597.down.1 (@br2 234 _ _ s504.down.1 s563.down.1)) (@br2 64 _ _ (@br2 224 _ _ s450.down.1 (@br2 151 _ _ s106.down.2.1 (@br2 195 _ _ s171.down.2.1 (@br2 217 _ _ s683.down.2.2.1 s431.down.1)))) s681.down.2.1))))))))))) (@br2 99 _ _ (@br2 184 _ _ (@br2 165 _ _ (@br2 188 _ _ s586.down.2.1 (@br2 100 _ _ s259.down.2.1 (@br2 108 _ _ s524.down.2.1 (@br2 76 _ _ s614.down.2.1 s362.down.1)))) (@br2 153 _ _ s247.down.1 (@br2 145 _ _ s529.down.1 (@br2 125 _ _ s393.down.2.1 (@br2 169 _ _ s276.down.1 s489.down.1))))) (@br2 179 _ _ (@br2 161 _ _ (@br2 125 _ _ s538.down.1 (@br2 117 _ _ (@br2 83 _ _ s64.down.2.1 s134.down.1) (@br2 101 _ _ s675.down.2.1 s291.down.1))) (@br2 165 _ _ s673.down.2.1 (@br2 125 _ _ s454.down.2.1 (@br2 145 _ _ (@br2 166 _ _ s264.down.2.1 s180.down.1) (@br2 169 _ _ s516.down.1 s535.down.1))))) (@br2 169 _ _ (@br2 161 _ _ (@br2 151 _ _ s290.down.2.1 (@br2 96 _ _ s679.down.2.2.1 (@br2 74 _ _ s31.down.1 (@br2 217 _ _ s696.down.1 (@br2 206 _ _ (@br2 52 _ _ s127.down.2.1 s172.down.1) s666.down.1))))) (@br2 143 _ _ s294.down.1 (@br2 125 _ _ s679.down.2.1 (@br2 167 _ _ s343.down.1 (@br2 101 _ _ s602.down.2.1 s277.down.1))))) (@br2 165 _ _ (@br2 115 _ _ s3.down.2.1 s57.down.1) (@br2 161 _ _ (@br2 158 _ _ s650.down.2.1 (@br2 123 _ _ s294.down.2.1 (@br2 88 _ _ s340.down.2.1 s119.down.1))) (@br2 163 _ _ s692.down.2.1 (@br2 153 _ _ s668.down.2.1 s577.down.2.1))))))) (@br2 94 _ _ (@br2 179 _ _ (@br2 113 _ _ (@br2 125 _ _ s156.down.2.1 (@br2 90 _ _ s592.down.1 (@br2 174 _ _ s578.down.2.1 (@br2 167 _ _ s376.down.1 s220.down.1)))) (@br2 112 _ _ (@br2 101 _ _ (@br2 98 _ _ s284.down.2.2.1 (@br2 186 _ _ s696.down.2.2.2.1 s81.down.1)) (@br2 93 _ _ s163.down.2.1 s46.down.1)) (@br2 115 _ _ s95.down.1 (@br2 107 _ _ s687.down.2.2.1 (@br2 110 _ _ (@br2 184 _ _ s328.down.2.1 (@br2 202 _ _ s319.down.2.1 (@br2 142 _ _ s284.down.2.1 s135.down.1))) (@br2 108 _ _ s388.down.1 (@br2 120 _ _ s246.down.1 (@br2 100 _ _ s236.down.1 (@br2 102 _ _ s539.down.2.1 (@br2 103 _ _ s469.down.2.1 (@br2 105 _ _ (@br2 170 _ _ s46.down.2.1 (@br2 181 _ _ s449.down.2.1 s106.down.1)) s657.down.1))))))))))) (@br2 169 _ _ (@br2 113 _ _ (@br2 156 _ _ s594.down.2.1 (@br2 92 _ _ s302.down.2.1 (@br2 108 _ _ s347.down.2.1 (@br2 84 _ _ s675.down.1 (@br2 180 _ _ s672.down.2.1 s416.down.1))))) (@br2 112 _ _ (@br2 184 _ _ s573.down.2.1 (@br2 151 _ _ s661.down.1 (@br2 195 _ _ s684.down.2.1 (@br2 52 _ _ s652.down.2.1 s332.down.1)))) (@br2 115 _ _ s269.down.1 (@br2 108 _ _ s118.down.1 (@br2 110 _ _ (@br2 100 _ _ s138.down.2.1 s25.down.1) (@br2 120 _ _ s232.down.1 (@br2 117 _ _ (@br2 100 _ _ s293.down.1 (@br2 102 _ _ s353.down.2.1 (@br2 101 _ _ s331.down.2.1 s217.down.1))) s609.down.2.1))))))) (@br2 89 _ _ (@br2 132 _ _ s232.down.2.1 (@br2 92 _ _ s166.down.2.1 s226.down.1)) (@br2 189 _ _ (@br2 130 _ _ s117.down.2.1 (@br2 88 _ _ s67.down.2.1 (@br2 95 _ _ s537.down.2.1 (@br2 123 _ _ s361.down.2.1 (@br2 165 _ _ s654.down.2.1 s660.down.1))))) (@br2 199 _ _ (@br2 69 _ _ (@br2 194 _ _ s1.down.2.1 (@br2 74 _ _ s366.down.2.1 s370.down.1)) (@br2 59 _ _ s663.down.2.1 (@br2 79 _ _ s306.down.1 (@br2 49 _ _ (@br2 74 _ _ s160.down.2.1 s18.down.1) (@br2 39 _ _ (@br2 74 _ _ s311.down.2.1 s33.down.1) s407.down.1))))) (@br2 79 _ _ (@br2 209 _ _ s383.down.2.1 (@br2 229 _ _ s575.down.2.1 (@br2 249 _ _ s479.down.2.1 (@br2 219 _ _ s569.down.2.1 s610.down.1)))) (@br2 69 _ _ (@br2 209 _ _ s655.down.2.1 (@br2 229 _ _ (@br2 194 _ _ s39.down.2.1 (@br2 74 _ _ s188.down.2.1 (@br2 224 _ _ s246.down.2.1 s188.down.1))) (@br2 219 _ _ (@br2 74 _ _ s217.down.2.1 (@br2 194 _ _ s151.down.2.1 (@br2 224 _ _ s321.down.2.1 s146.down.1))) s78.down.1))) (@br2 209 _ _ (@br2 59 _ _ s617.down.1 (@br2 49 _ _ s459.down.1 s616.down.1)) (@br2 59 _ _ (@br2 229 _ _ s446.down.1 (@br2 181 _ _ s214.down.2.1 s341.down.1)) (@br2 74 _ _ s173.down.2.1 (@br2 194 _ _ s86.down.2.1 (@br2 224 _ _ s242.down.2.1 s145.down.1)))))))))))) (@br2 169 _ _ (@br2 84 _ _ (@br2 110 _ _ (@br2 142 _ _ s364.down.2.1 (@br2 100 _ _ s633.down.2.1 (@br2 178 _ _ s177.down.2.1 (@br2 112 _ _ s611.down.2.1 s638.down.1)))) (@br2 115 _ _ s140.down.1 (@br2 112 _ _ (@br2 151 _ _ s581.down.2.1 (@br2 52 _ _ s376.down.2.1 (@br2 195 _ _ s671.down.1 (@br2 184 _ _ s483.down.1 s607.down.1)))) (@br2 113 _ _ (@br2 96 _ _ s260.down.2.1 (@br2 100 _ _ s613.down.1 s506.down.2.1)) (@br2 108 _ _ s559.down.1 (@br2 105 _ _ s138.down.1 s327.down.2.1)))))) (@br2 96 _ _ s369.down.1 (@br2 120 _ _ s8.down.1 (@br2 110 _ _ (@br2 100 _ _ s529.down.2.1 (@br2 156 _ _ s78.down.2.1 s171.down.1)) (@br2 102 _ _ (@br2 112 _ _ (@br2 184 _ _ s693.down.2.1 s460.down.1) (@br2 105 _ _ s216.down.2.1 (@br2 113 _ _ s475.down.1 s179.down.1))) (@br2 100 _ _ (@br2 105 _ _ s639.down.2.1 (@br2 112 _ _ s572.down.1 (@br2 115 _ _ s420.down.2.1 (@br2 113 _ _ s432.down.2.1 (@br2 90 _ _ s215.down.2.1 s260.down.1))))) (@br2 98 _ _ s21.down.1 (@br2 112 _ _ (@br2 95 _ _ s472.down.2.1 s207.down.1) s137.down.2.1)))))))) (@br2 112 _ _ (@br2 132 _ _ s128.down.2.1 (@br2 212 _ _ s531.down.1 (@br2 204 _ _ s487.down.2.1 (@br2 180 _ _ s609.down.1 (@br2 196 _ _ s311.down.1 s695.down.2.1))))) (@br2 110 _ _ s414.down.1 (@br2 98 _ _ s558.down.1 (@br2 96 _ _ s530.down.2.1 (@br2 100 _ _ (@br2 115 _ _ s202.down.2.1 (@br2 113 _ _ s684.down.2.2.1 (@br2 107 _ _ s101.down.2.1 (@br2 105 _ _ s494.down.2.1 s101.down.1)))) s482.down.2.1))))))))))))))))
private theorem cube_1 : ClosedState (0xc0040100200000000000000000000000000000, 0x40000000000000000000000000000000001a00c0000000000000000000000000000000) := (@br2 169 _ _ (@br2 184 _ _ (@br2 170 _ _ (@br2 180 _ _ s161.down.2.1 s49.down.1) (@br2 176 _ _ s688.down.2.1 (@br2 158 _ _ s185.down.1 (@br2 155 _ _ (@br2 206 _ _ s693.down.2.2.1 (@br2 194 _ _ s390.down.2.1 s352.down.1)) (@br2 179 _ _ (@br2 166 _ _ s51.down.2.1 s103.down.1) (@br2 173 _ _ s289.down.1 s695.down.2.2.1)))))) (@br2 176 _ _ (@br2 94 _ _ (@br2 132 _ _ s124.down.2.1 (@br2 156 _ _ s45.down.2.1 s29.down.1)) (@br2 104 _ _ s316.down.1 (@br2 114 _ _ s468.down.1 (@br2 154 _ _ (@br2 108 _ _ s164.down.2.1 s212.down.1) (@br2 194 _ _ s410.down.2.1 (@br2 204 _ _ s278.down.1 s155.down.1)))))) (@br2 180 _ _ (@br2 167 _ _ (@br2 161 _ _ s582.down.2.1 (@br2 226 _ _ s458.down.2.1 (@br2 213 _ _ s411.down.2.1 (@br2 239 _ _ s591.down.2.1 s39.down.1)))) (@br2 161 _ _ (@br2 203 _ _ s324.down.2.1 (@br2 212 _ _ s350.down.2.1 s318.down.1)) (@br2 179 _ _ (@br2 132 _ _ s7.down.2.1 (@br2 146 _ _ s689.down.2.2.2.1 (@br2 104 _ _ s132.down.2.1 s67.down.1))) (@br2 155 _ _ (@br2 203 _ _ s392.down.2.1 s285.down.1) s88.down.1)))) (@br2 168 _ _ (@br2 146 _ _ s404.down.2.1 (@br2 179 _ _ s484.down.1 (@br2 161 _ _ s433.down.2.1 s313.down.1))) (@br2 156 _ _ (@br2 170 _ _ s391.down.2.1 (@br2 167 _ _ s650.down.1 s28.down.1)) (@br2 196 _ _ (@br2 182 _ _ s32.down.1 (@br2 170 _ _ s632.down.1 s301.down.1)) (@br2 192 _ _ (@br2 170 _ _ s509.down.1 (@br2 158 _ _ s354.down.2.1 (@br2 166 _ _ s412.down.1 (@br2 182 _ _ s472.down.1 (@br2 178 _ _ s337.down.1 s540.down.2.1))))) s634.down.2.1))))))) (@br2 154 _ _ (@br2 176 _ _ (@br2 166 _ _ s564.down.1 (@br2 171 _ _ s40.down.1 (@br2 168 _ _ s230.down.1 (@br2 173 _ _ s495.down.2.1 (@br2 160 _ _ s560.down.1 (@br2 167 _ _ (@br2 177 _ _ s443.down.2.1 (@br2 189 _ _ s694.down.2.2.2.1 s240.down.1)) (@br2 177 _ _ s305.down.2.1 s91.down.1))))))) (@br2 155 _ _ (@br2 184 _ _ s673.down.1 (@br2 168 _ _ s527.down.2.1 s128.down.1)) (@br2 161 _ _ (@br2 188 _ _ (@br2 113 _ _ s685.down.1 (@br2 99 _ _ s325.down.2.1 s231.down.1)) (@br2 192 _ _ s563.down.2.1 s637.down.1)) (@br2 179 _ _ (@br2 153 _ _ s445.down.2.1 (@br2 177 _ _ s302.down.1 (@br2 173 _ _ s301.down.2.1 s345.down.1))) (@br2 182 _ _ (@br2 167 _ _ s658.down.2.1 s573.down.1) (@br2 173 _ _ (@br2 190 _ _ s615.down.1 (@br2 113 _ _ s599.down.2.1 (@br2 120 _ _ s191.down.2.1 (@br2 204 _ _ s579.down.2.1 (@br2 197 _ _ s300.down.1 s154.down.2.1))))) (@br2 167 _ _ (@br2 177 _ _ s568.down.1 (@br2 178 _ _ s645.down.2.1 (@br2 181 _ _ s588.down.1 s474.down.2.1))) s210.down.2.1))))))) (@br2 184 _ _ (@br2 124 _ _ (@br2 155 _ _ s502.down.1 (@br2 113 _ _ s674.down.2.1 (@br2 141 _ _ s463.down.2.1 (@br2 99 _ _ s629.down.1 s525.down.1)))) (@br2 114 _ _ s85.down.1 (@br2 99 _ _ (@br2 132 _ _ s90.down.2.1 (@br2 180 _ _ s623.down.2.1 (@br2 188 _ _ s583.down.2.1 (@br2 76 _ _ s571.down.1 (@br2 100 _ _ s327.down.1 s559.down.2.1))))) (@br2 129 _ _ s348.down.1 (@br2 119 _ _ (@br2 165 _ _ s685.down.2.1 (@br2 153 _ _ s110.down.2.1 s60.down.1)) (@br2 109 _ _ (@br2 155 _ _ s521.down.1 (@br2 141 _ _ s50.down.2.1 (@br2 120 _ _ s96.down.2.1 s94.down.1))) (@br2 104 _ _ (@br2 112 _ _ s555.down.1 (@br2 98 _ _ s343.down.2.1 (@br2 168 _ _ s490.down.2.1 s485.down.1))) s571.down.2.1))))))) (@br2 179 _ _ (@br2 124 _ _ (@br2 113 _ _ s80.down.1 (@br2 155 _ _ s388.down.2.1 (@br2 141 _ _ s679.down.1 (@br2 190 _ _ s572.down.2.1 (@br2 99 _ _ s182.down.1 (@br2 197 _ _ s612.down.1 s426.down.1)))))) (@br2 104 _ _ (@br2 112 _ _ (@br2 132 _ _ s676.down.2.2.1 (@br2 180 _ _ s596.down.2.1 s639.down.1)) (@br2 100 _ _ s642.down.1 (@br2 136 _ _ s638.down.2.1 (@br2 115 _ _ s233.down.2.1 (@br2 103 _ _ s623.down.1 s438.down.1))))) (@br2 114 _ _ (@br2 153 _ _ s272.down.2.1 (@br2 146 _ _ s147.down.2.1 (@br2 160 _ _ s585.down.1 s469.down.1))) (@br2 94 _ _ (@br2 204 _ _ (@br2 170 _ _ s105.down.2.1 (@br2 168 _ _ s536.down.2.1 s204.down.1)) (@br2 194 _ _ s201.down.1 (@br2 214 _ _ s205.down.1 (@br2 224 _ _ s678.down.2.1 (@br2 234 _ _ s54.down.1 (@br2 244 _ _ (@br2 190 _ _ s352.down.2.1 s386.down.1) s493.down.1)))))) (@br2 109 _ _ (@br2 194 _ _ s657.down.2.1 (@br2 74 _ _ s528.down.1 (@br2 204 _ _ s496.down.1 (@br2 214 _ _ s565.down.2.1 s596.down.1)))) (@br2 119 _ _ (@br2 112 _ _ s569.down.1 s599.down.1) (@br2 99 _ _ (@br2 74 _ _ s597.down.2.1 (@br2 194 _ _ s329.down.1 (@br2 204 _ _ (@br2 64 _ _ s274.down.2.1 s360.down.1) s87.down.1))) (@br2 112 _ _ s357.down.2.1 s453.down.1)))))))) (@br2 129 _ _ (@br2 189 _ _ (@br2 155 _ _ s588.down.2.1 (@br2 176 _ _ s508.down.2.1 (@br2 197 _ _ s295.down.2.1 s263.down.1))) (@br2 204 _ _ (@br2 176 _ _ s619.down.1 (@br2 170 _ _ s626.down.1 (@br2 181 _ _ s548.down.2.1 (@br2 178 _ _ s670.down.1 s69.down.1)))) (@br2 214 _ _ (@br2 155 _ _ s414.down.2.1 (@br2 113 _ _ s268.down.2.1 s163.down.1)) (@br2 194 _ _ s169.down.1 (@br2 199 _ _ s334.down.1 (@br2 155 _ _ s189.down.2.1 (@br2 113 _ _ s36.down.2.1 (@br2 176 _ _ s690.down.2.1 s297.down.1)))))))) (@br2 124 _ _ (@br2 189 _ _ (@br2 155 _ _ s442.down.2.1 (@br2 141 _ _ s219.down.2.1 (@br2 190 _ _ s510.down.1 (@br2 99 _ _ s415.down.2.1 s424.down.1)))) (@br2 199 _ _ (@br2 155 _ _ s139.down.2.1 (@br2 161 _ _ s513.down.2.1 (@br2 170 _ _ s323.down.2.1 s115.down.1))) (@br2 194 _ _ (@br2 155 _ _ s696.down.2.2.1 (@br2 170 _ _ s430.down.2.1 (@br2 167 _ _ s628.down.1 s377.down.1))) (@br2 204 _ _ (@br2 170 _ _ s676.down.1 (@br2 182 _ _ s206.down.1 (@br2 180 _ _ s437.down.1 s537.down.1))) (@br2 155 _ _ s690.down.2.2.1 (@br2 190 _ _ s567.down.2.1 (@br2 141 _ _ s141.down.2.1 s45.down.1))))))) (@br2 114 _ _ (@br2 194 _ _ (@br2 160 _ _ s267.down.2.1 s381.down.1) (@br2 189 _ _ (@br2 155 _ _ s289.down.2.1 (@br2 176 _ _ s527.down.1 s195.down.1)) (@br2 199 _ _ (@br2 112 _ _ s553.down.1 (@br2 115 _ _ s167.down.2.1 (@br2 109 _ _ s270.down.2.1 s248.down.1))) s689.down.1))) (@br2 119 _ _ (@br2 194 _ _ (@br2 153 _ _ s9.down.2.1 (@br2 165 _ _ s684.down.1 (@br2 173 _ _ s589.down.2.1 s492.down.1))) (@br2 204 _ _ (@br2 173 _ _ s627.down.2.1 (@br2 153 _ _ s22.down.2.1 (@br2 165 _ _ s649.down.2.1 (@br2 141 _ _ s20.down.2.1 (@br2 161 _ _ s86.down.1 s179.down.2.1))))) (@br2 189 _ _ (@br2 104 _ _ s419.down.1 (@br2 94 _ _ s530.down.1 s23.down.1)) (@br2 94 _ _ s577.down.1 (@br2 104 _ _ s436.down.2.1 (@br2 74 _ _ s406.down.2.1 s432.down.1)))))) (@br2 109 _ _ (@br2 194 _ _ (@br2 155 _ _ s615.down.2.1 (@br2 143 _ _ s316.down.2.1 (@br2 131 _ _ s251.down.2.1 s259.down.1))) (@br2 155 _ _ s470.down.1 (@br2 161 _ _ (@br2 157 _ _ s2.down.2.1 (@br2 143 _ _ s190.down.2.1 (@br2 199 _ _ s131.down.2.1 s65.down.1))) (@br2 143 _ _ s148.down.2.1 s64.down.1)))) (@br2 112 _ _ s340.down.1 (@br2 136 _ _ s632.down.2.1 (@br2 142 _ _ s273.down.2.1 (@br2 100 _ _ s605.down.2.1 s611.down.1)))))))))))))
private theorem cube_2 : ClosedState (0x20c0040100002000000000000000000000000000, 0x40000000000000000000000000000000001a00c0200000000000000000000000000000) := (@br2 131 _ _ (@br2 113 _ _ s470.down.2.1 (@br2 155 _ _ s277.down.2.1 s365.down.1)) (@br2 135 _ _ (@br2 155 _ _ s471.down.2.1 s561.down.1) (@br2 121 _ _ s380.down.1 (@br2 129 _ _ (@br2 161 _ _ (@br2 75 _ _ s84.down.2.1 s126.down.1) (@br2 155 _ _ s364.down.1 s435.down.1)) (@br2 123 _ _ (@br2 161 _ _ s547.down.1 (@br2 113 _ _ s680.down.2.1 (@br2 107 _ _ s358.down.2.1 s9.down.1))) (@br2 179 _ _ s661.down.2.1 s625.down.1))))))

end Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1

theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro c hc hav
  have hn : ¬ Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.Goal 279 c := Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.not_goal hav
  rcases hc with ⟨F, hF, hq⟩
  rcases List.mem_cons.mp hF with rfl | hF
  · have h0 : c 126 = false := hq (126, false) (by decide)
    have h1 : c 128 = true := hq (128, true) (by decide)
    have h2 : c 137 = false := hq (137, false) (by decide)
    have h3 : c 138 = true := hq (138, true) (by decide)
    have h4 : c 139 = false := hq (139, false) (by decide)
    have h5 : c 140 = false := hq (140, false) (by decide)
    have h6 : c 150 = true := hq (150, true) (by decide)
    have h7 : c 278 = false := hq (278, false) (by decide)
    have h8 : c 127 = true := hq (127, true) (by decide)
    exact Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.cube_0 c hn (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_zero h1) h3) h6) h8) (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_zero h0) h2) h4) h5) h7)
  rcases List.mem_cons.mp hF with rfl | hF
  · have h0 : c 126 = false := hq (126, false) (by decide)
    have h1 : c 128 = true := hq (128, true) (by decide)
    have h2 : c 137 = false := hq (137, false) (by decide)
    have h3 : c 138 = true := hq (138, true) (by decide)
    have h4 : c 139 = false := hq (139, false) (by decide)
    have h5 : c 140 = false := hq (140, false) (by decide)
    have h6 : c 150 = true := hq (150, true) (by decide)
    have h7 : c 278 = false := hq (278, false) (by decide)
    have h8 : c 127 = false := hq (127, false) (by decide)
    have h9 : c 151 = true := hq (151, true) (by decide)
    have h10 : c 117 = true := hq (117, true) (by decide)
    exact Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.cube_1 c hn (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_zero h1) h3) h6) h9) h10) (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_zero h0) h2) h4) h5) h7) h8)
  rcases List.mem_cons.mp hF with rfl | hF
  · have h0 : c 126 = false := hq (126, false) (by decide)
    have h1 : c 128 = true := hq (128, true) (by decide)
    have h2 : c 137 = false := hq (137, false) (by decide)
    have h3 : c 138 = true := hq (138, true) (by decide)
    have h4 : c 139 = false := hq (139, false) (by decide)
    have h5 : c 140 = false := hq (140, false) (by decide)
    have h6 : c 150 = true := hq (150, true) (by decide)
    have h7 : c 278 = false := hq (278, false) (by decide)
    have h8 : c 127 = false := hq (127, false) (by decide)
    have h9 : c 151 = true := hq (151, true) (by decide)
    have h10 : c 117 = false := hq (117, false) (by decide)
    have h11 : c 109 = true := hq (109, true) (by decide)
    have h12 : c 157 = true := hq (157, true) (by decide)
    exact Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.cube_2 c hn (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_zero h1) h3) h6) h9) h11) h12) (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit (Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_bit Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3.R1.H1.fact_zero h0) h2) h4) h5) h7) h8) h10)
  exact False.elim ((List.not_mem_nil hF))
