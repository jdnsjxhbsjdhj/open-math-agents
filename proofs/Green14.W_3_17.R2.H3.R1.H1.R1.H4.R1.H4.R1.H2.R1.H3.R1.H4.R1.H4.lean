import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1
namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4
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
private def cr0 : Nat := 0x22000308000000000000000000000000000000
private def cb0 : Nat := 0x40000004000040000000000000000000000000
private def M0 (sr r sb b : Nat) : Nat × Nat := (Nat.lor cr0 (Nat.shiftLeft r sr), Nat.lor cb0 (Nat.shiftLeft b sb))
private def cr1 : Nat := 0x22000300000080000000000000000000000000
private def cb1 : Nat := 0x40000008000000000000000000000000000000
private def M1 (sr r sb b : Nat) : Nat × Nat := (Nat.lor cr1 (Nat.shiftLeft r sr), Nat.lor cb1 (Nat.shiftLeft b sb))
private def cr2 : Nat := 0x22000300080000000000000000000000000000
private def cb2 : Nat := 0x40000008000080000000000000000000000000
private def M2 (sr r sb b : Nat) : Nat × Nat := (Nat.lor cr2 (Nat.shiftLeft r sr), Nat.lor cb2 (Nat.shiftLeft b sb))
private def cr3 : Nat := 0x22000300800000000000000000000000000000
private def cb3 : Nat := 0x40000008080080000000000000000000000000
private def M3 (sr r sb b : Nat) : Nat × Nat := (Nat.lor cr3 (Nat.shiftLeft r sr), Nat.lor cb3 (Nat.shiftLeft b sb))
private def cr4 : Nat := 0x22000300000000000000000000000000000000
private def cb4 : Nat := 0x40008008880080000000000000000000000000
private def M4 (sr r sb b : Nat) : Nat × Nat := (Nat.lor cr4 (Nat.shiftLeft r sr), Nat.lor cb4 (Nat.shiftLeft b sb))
private def cr5 : Nat := 0xa0000300000000000000000000000000000000
private def cb5 : Nat := 0x2042002002080000000000000000000000000000
private def M5 (sr r sb b : Nat) : Nat × Nat := (Nat.lor cr5 (Nat.shiftLeft r sr), Nat.lor cb5 (Nat.shiftLeft b sb))
private def a0 := M0 152 0x1 0 0x0
private def a1 := M0 132 0x1 152 0x1
private def a2 := M0 112 0x1 132 0x100001
private def a3 := M0 0 0x0 112 0x10000100001
private def a4 := M1 99 0x1 0 0x0
private def a5 := M1 85 0x1 99 0x1
private def a6 := M1 71 0x100000000001 85 0x4001
private def a7 := M1 71 0x100000000000000000000001 85 0x40004001
private def a8 := M1 71 0x1 85 0x40000000000040004001
private def a9 := M1 106 0x1 71 0x10004001
private def a10 := M1 92 0x1 71 0x810004001
private def a11 := M1 134 0x1 71 0x810204001
private def a12 := M1 0 0x0 71 0x8000000810204001
private def a13 := M2 152 0x1 0 0x0
private def a14 := M2 112 0x1 152 0x1
private def a15 := M2 117 0x1 112 0x10000000001
private def a16 := M2 157 0x1 112 0x10000000021
private def a17 := M2 142 0x1 112 0x210000000021
private def a18 := M2 0 0x0 112 0x210040000021
private def a19 := M3 99 0x1 0 0x0
private def a20 := M3 83 0x1 99 0x1
private def a21 := M3 91 0x1 83 0x10001
private def a22 := M3 95 0x1 83 0x10101
private def a23 := M3 87 0x1 83 0x11101
private def a24 := M3 101 0x1 83 0x11111
private def a25 := M3 0 0x0 83 0x51111
private def a26 := M4 99 0x100000000000000001 0 0x0
private def a27 := M4 99 0x100000000000001 167 0x1
private def a28 := M4 99 0x10000000000000001 155 0x1001
private def a29 := M4 99 0x100000000001 155 0x1101
private def a30 := M4 99 0x10000000000001 143 0x1101001
private def a31 := M4 99 0x1 143 0x1101101
private def a32 := M4 95 0x1000000001 99 0x1
private def a33 := M4 95 0x1000000000000001 99 0x100000001
private def a34 := M4 95 0x10000000000000001 99 0x100000100000001
private def a35 := M4 95 0x1 99 0x1100000100000001
private def a36 := M4 101 0x40000001 95 0x11
private def a37 := M4 131 0x1 95 0x51
private def a38 := M4 155 0x1 95 0x1000000011
private def a39 := M4 0 0x0 95 0x1000001000000011
private def a40 := M5 97 0x41 0 0x0
private def a41 := M5 97 0x8001 103 0x1
private def a42 := M5 97 0x200000000001 103 0x201
private def a43 := M5 97 0x8000000001 103 0x8000000201
private def a44 := M5 97 0x8000000000001 103 0x8200000201
private def a45 := M5 97 0x9 103 0x208200000201
private def a46 := M5 97 0x201 100 0x1041000001009
private def a47 := M5 97 0x1 100 0x1041000001049
private def a48 := M5 103 0x1000004000000000000001 97 0x1
private def a49 := M5 103 0x4000000000000001 97 0x40000000000000000000001
private def a50 := M5 103 0x100000001 97 0x100000000000000001
private def a51 := M5 103 0x400001 97 0x100000004000000001
private def a52 := M5 103 0x20001 97 0x100000004010000001
private def a53 := M5 103 0x1 97 0x100000004010800001
private def a54 := M5 85 0x8000001 97 0x41
private def a55 := M5 91 0x200001 85 0x41001
private def a56 := M5 49 0x8000000000000001 85 0x41041
private def a57 := M5 79 0x200000001 49 0x41041000000001
private def a58 := M5 112 0x1 49 0x41041040000001
private def a59 := M5 85 0x8001 97 0x8041
private def a60 := M5 73 0x400008000001 85 0x8041001
private def a61 := M5 73 0x8000001 85 0x408041001
private def a62 := M5 91 0x40000000000000000000201 73 0x8041001001
private def a63 := M5 91 0x201 73 0x1000000000000000008041001001
private def a64 := M5 61 0x1000000000000000000008000000001 73 0x8041041001
private def a65 := M5 61 0x1000000000000000000000008000000001 73 0x1000000000000000008041041001
private def a66 := M5 61 0x1000000000000000000000000008000000001 73 0x1001000000000000000008041041001
private def a67 := M5 61 0x1000000000000000000000000000008000000001 73 0x1001001000000000000000008041041001
private def a68 := M5 61 0x1000000000000000000000000000000008000000001 73 0x1001001001000000000000000008041041001
private def a69 := M5 61 0x1000000000000000000000000000000000000000008000000001 73 0x1001001001001000000000000000008041041001
private def a70 := M5 61 0x8000000001 73 0x1000000001001001001001000000000000000008041041001
private def a71 := M5 79 0x200001 61 0x8041041001001
private def a72 := M5 67 0x40000000000000000000200000001 61 0x8041041041001
private def a73 := M5 67 0x200000001 61 0x1000000000000000008041041041001
private def a74 := M5 100 0x1 61 0x8041041041041
private def a75 := M5 91 0x8000001 97 0x8049
private def a76 := M5 73 0x200000000001 91 0x201241
private def a77 := M5 61 0x200000000000001 73 0x8049040001
private def a78 := M5 49 0x200000000000000001 61 0x8049040001001
private def a79 := M5 55 0x8000000000000001 49 0x8049040001001001
private def a80 := M5 118 0x1 49 0x8049040001001041
private def a81 := M5 124 0x1 97 0x208049
private def a82 := M5 136 0x1 97 0x8208049
private def a83 := M5 91 0x8001 97 0x8008208049
private def a84 := M5 73 0x200000001 91 0x200208201241
private def a85 := M5 49 0x200000000000001 73 0x8008208049040001
private def a86 := M5 85 0x200001 49 0x8008208049040001000001
private def a87 := M5 106 0x1 49 0x8008208049041001000001
private def a88 := M5 0 0x0 97 0x8008208249
private def ap : Nat → Nat → Nat × Nat → Nat × Nat
  | 0, _, s => s
  | k + 1, n, s =>
    match Nat.beq n 0 with
    | true => s
    | false =>
      let bit := Nat.shiftLeft 1 (Nat.sub (Nat.land (Nat.shiftRight n 1) 511) 1)
      ap k (Nat.shiftRight n 10) (match Nat.beq (Nat.land n 1) 1 with | true => (Nat.lor s.1 bit, s.2) | false => (s.1, Nat.lor s.2 bit))
private def U (a : Nat × Nat) (p h c : Nat) : Nat × Nat × Nat × Nat :=
  let s := ap 10 p a
  (h, c, s.1, s.2)
private def R (g : Nat) (l : List (Nat × Nat × Nat × Nat)) (hk : rejectSplit g l = true := by decide +kernel) := PLift.up (rejectSplit_sound hk)
private def R7 (l : List (Nat × Nat × Nat × Nat)) (hk : rejectSplit 7 l = true := by decide +kernel) := PLift.up (rejectSplit_sound hk)
private def R8 (l : List (Nat × Nat × Nat × Nat)) (hk : rejectSplit 8 l = true := by decide +kernel) := PLift.up (rejectSplit_sound hk)
private theorem e0 {p0 p1 : Prop} (h : PLift (p0 ∧ p1)) : p0 := h.down.1
private theorem e1 {p0 p1 p2 : Prop} (h : PLift (p0 ∧ p1 ∧ p2)) : p1 := h.down.2.1
private theorem e2 {p0 p1 p2 p3 : Prop} (h : PLift (p0 ∧ p1 ∧ p2 ∧ p3)) : p2 := h.down.2.2.1
private theorem e3 {p0 p1 p2 p3 p4 : Prop} (h : PLift (p0 ∧ p1 ∧ p2 ∧ p3 ∧ p4)) : p3 := h.down.2.2.2.1
private theorem e4 {p0 p1 p2 p3 p4 p5 : Prop} (h : PLift (p0 ∧ p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5)) : p4 := h.down.2.2.2.2.1
private theorem e5 {p0 p1 p2 p3 p4 p5 p6 : Prop} (h : PLift (p0 ∧ p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6)) : p5 := h.down.2.2.2.2.2.1
private theorem e6 {p0 p1 p2 p3 p4 p5 p6 p7 : Prop} (h : PLift (p0 ∧ p1 ∧ p2 ∧ p3 ∧ p4 ∧ p5 ∧ p6 ∧ p7)) : p6 := h.down.2.2.2.2.2.2.1
private theorem B (p : Nat) {r b : Nat}
    (h1 : ClosedState (Nat.lor r (Nat.shiftLeft 1 p), b))
    (h2 : ClosedState (r, Nat.lor b (Nat.shiftLeft 1 p))) :
    ClosedState (r, b) := by
  intro c hn fr fb
  cases hp : c p with
  | true => exact h1 c hn (fact_bit fr hp) fb
  | false => exact h2 c hn fr (fact_bit fb hp)
private def mask (v0 : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | (pos, v) :: rest => if v = v0 then Nat.lor (mask v0 rest) (Nat.shiftLeft 1 pos) else mask v0 rest
private theorem fact_mask {c : Nat → Bool} {l : List (Nat × Bool)} (hl : ∀ q ∈ l, c q.1 = q.2) (v0 : Bool) :
    Fact 279 c v0 0 (mask v0 l) := by
  induction l with
  | nil => exact fact_zero
  | cons head tail ih =>
    rcases head with ⟨pos, v⟩
    have hTail : ∀ q ∈ tail, c q.1 = q.2 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    by_cases he : v = v0
    · have hp : c pos = v0 := (hl (pos, v) (List.mem_cons_self ..)).trans he
      simp only [mask, if_pos he]; exact fact_bit (ih hTail) hp
    · simp only [mask, if_neg he]; exact ih hTail
private theorem not_goal {c : Nat → Bool}
    (hav : ∀ (v0 : Bool) (a d : Nat), 0 < d → a + (if v0 then 2 else 16) * d < 279 →
      ¬ ∀ t : Nat, t ≤ (if v0 then 2 else 16) → c (a + t * d) = v0) :
    ¬ Goal 279 c := by
  rintro ⟨v0, a, d, hd, hbd, hall⟩
  refine hav v0 a d hd hbd (fun t ht => hall ⟨t, ?_⟩ ht)
  cases v0
  · change t ≤ 16 at ht; omega
  · change t ≤ 2 at ht; omega
private theorem right_blue {c : Nat → Bool} (h0 : c 128 = true)
    (hne : ∀ j : Nat, j < 1 → c (128 + j) ≠ c (150 - j)) : c 150 = false := by
  have h := hne 0 (by decide)
  simp only [Nat.add_zero, Nat.sub_zero, h0] at h
  cases hc : c 150 with
  | false => rfl
  | true => exact absurd hc.symm h
private def rootR : Nat :=
  Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 (128 + 1))) (Nat.shiftLeft 1 (150 - 1))
private def rootB : Nat :=
  Nat.lor 0 (Nat.shiftLeft 1 150)
private theorem close_cube {l : List (Nat × Bool)} {r b : Nat}
    (hcl : ClosedState (r, b)) {c : Nat → Bool}
    (hl : c (128 + 1) = true) (hr : c (150 - 1) = true) (h0 : c 128 = true)
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hne : ∀ j : Nat, j < 1 → c (128 + j) ≠ c (150 - j))
    (hav : ∀ (v0 : Bool) (a d : Nat), 0 < d → a + (if v0 then 2 else 16) * d < 279 →
      ¬ ∀ t : Nat, t ≤ (if v0 then 2 else 16) → c (a + t * d) = v0)
    (hbits : (Nat.lor (mask true l) rootR, Nat.lor (mask false l) rootB) = (r, b) := by decide +kernel) : False := by
  have f1r : Fact 279 c true 0 rootR :=
    fact_bit (fact_bit (fact_bit fact_zero h0) hl) hr
  have f2r : Fact 279 c false 0 rootB :=
    fact_bit fact_zero (right_blue h0 hne)
  have f1 : Fact 279 c true 0 r := by
    have h1 : Nat.lor (mask true l) rootR = r := congrArg Prod.fst hbits
    rw [← h1]; exact fact_or (fact_mask hq true) f1r
  have f2 : Fact 279 c false 0 b := by
    have h2 : Nat.lor (mask false l) rootB = b := congrArg Prod.snd hbits
    rw [← h2]; exact fact_or (fact_mask hq false) f2r
  exact hcl c (not_goal hav) f1 f2
private def s0 := R7 [U a53 0x1684216a5d0c137942 12 0x2e466ac644c16c459d61a373cdb8b5bce16b6dce79e719c1fc372dee38548ef1f2087424899ca13d2e4949d61d65b92e11f2362f4648d958c58ccd0cb0870c5236b18b1b16728ef42462cd99631b23bd1d16f11e2129489e97238ceb55c1ca498e31b33365ec4fc377dc4949a8929795344854968c4949a9390ab525db0c523a44c718cb53d77]
private def s1 := R7 [U a52 0xac3019d5d160 13 0x7b95e3ac316258a695e3acc50b3aea5ec59d451315a49fa861da4f48e91f24aa8829d572d6778a882923dd77314a8ab25841debb82a5092a27588755c2c2779514fc1253ac5798a15ea897b59c242bc9a32824954325c424758a391f1b2525970b398336676c8708709617d8b1d6a8849453aae51c4956b3bc0be182548ef5dc3bd9f5ec5b]
private def s2 := R8 [U a18 0x5392a2215b31550 17 0x22a4f4434a51bf3421a4684df8f60ba1eddd2342ba8a93d21a228ab8efc06764ad86eb7e5dc9789e90d71443431a2896221a4f5dd13d21ae291a22a4357d10d295e90450dd5f4434a52043946e89e8dd21a2289e8dd21a4089e8dd21af4b2a1ba435b908693222a26e47a722725442547b15b14e47a4a1e231cc10dd41c544e90992724943c4c120e18274b7209b91e1ed2507793214e47a5e3047490769c2642653909e89526447a4a1ba838e9654bd0dd35a7744948d1252944f492b2a21a4f49293222a292629250fc41c494e92f571]
private def s3 := R7 [U a26 0xba3390a3acec3d0e2 14 0xd345428d352821352820782f0af9fa2be9a8d313c28c6f05a95724c5d9474bc2ec558fe3b8928b194b55c2c69a94d3825a488ad62ee73cb58f61fa2a4a317c3f42d6a89632ae9a9f6034a82494fd0afb2e61caba6a0766991e24277c1e4478c09fac885917530e34d771353049b1351513b46491114d14d3b46491126c282534fd1da1ab58ca8a6a6187691124531]
private def s4 := R7 [U a81 0xb8394f8 15 0x19616721c9b9561ba3ec3f81a22ec6311a1fcdd040a6e558fb5441f64393757c32ca926a578a68bb86e94159cab8a91772ae3fada2263ac8e81d6c390e59c9b95723455c7f152af818c5490e2821f65048714115c33ace1f6ab8a6a6ea883388726e55d352fc2225a450c318a961cdd125236a08609f64dca7]
private def s5 := R7 [U a43 0x196225722f89a2b12a 14 0x334688cb06390d3f4769ba1391644d4791122a4e506393521a10d6f0fe1ac52d4737c564a79632627786e8d10d10791cd6111e31ceb0ef26a7481be8789758c4e42ee9c872a62b6875aca0df4949c9315a4b0a960af16762cdb887a0eb185c8b72de59d6d226a88a893d51c5a420eb69135454905f9ba52c9b8fb53d830539070e51fc4dada1ca1cab69972a437c374eb1d221e72aa213961c5254b0c71be29d411491da3946fa1e3ecfd0fb3bda7]
private def s6 := R7 [U a40 0x2d8de2b09853510300fc 16 0x16960c3ad5f213166b78b4ae62d21cf36622acf8eb5b437d6960c1727fc6733e2bd7f2e60eb5fc47adea38b78b788e1da3d4758ef21c17c598ce1de3baee23606312623c370ef22c278ee0eb3048d8ce1be3ac7090eab846c9499a304708d91de5386f8778df1c2d98438a70ccb980cc8f15e258a316624cc70ed0bd4d4a28bb8a718e29aaba4a2ae29c639474742bcb188b48428ea691d46cf1]
private def s7 := R7 [U a3 0x2689d2e8d7340da3791f 13 0x2ba5043ecbc94124a39669cc18ab0ea3cca6892ac8a08ae8fb2822c8698bb2965044089f94b28458872a48ae9210504b557490951524146ae921564304908ca8f32d5691e43c4b486f15d22c5a42ed493ec274608bb1e2928d21822747883788b57492878a8215d5642feaea922c663d692d489]
private def s8 := R7 [U a18 0x46942488bb31151 17 0x6293217d31ced1aa27e51ca5a1a2b23a473d5115955c5645faba17629c5f8d34fc2bc5f8c70f334e2f4d352c364638d59975a431d4b0bf18eaba5e9285887487490e1d47992632e2b84dab62ec0bb1022f4fd1823cc8705e9fa494aba965645e4b59591f22d4e9162698b285eac643ca583ec9d5443f55d0e93c45b44e96a648798a8a5e3a4c507517a3ccd90bd35535]
private def s9 := R8 [U a44 0xfe580b839cea380f0 13 0x2d25352513744c8685650d14d26e929132bc24aa08539875a42ae92a9629a9b97e292494868d08abafa5654d43c1f6538434cb0b32b45197e29644c758a694b58d0f05244ba6e10959c989e23ec8794e16b494879132bc26e518988b32b4434cb2fd7b1371f62bc29d0f23ecb95226e3c47d861c8d90924a7884b94d1669b8a29093eca70af0a5a62538768a308132c4c92e8791f09b89709323ed984bb4a292c491e1573ac4b9310975ecc49460670675ecc49664c4ad2fcc5]
private def s10 := R7 [U a73 0x9d3c185 13 0xb30d38fb91f5bc8db0e2e657c8fb2e2e671c5bc2e5c717c8f85c8e965ca7a8e6f82783f1be18736e51cdf07e2d837d4b07723e53d5f07c4441785aa9e14251d1f25c3b4788f54dcc704b96f27ebb87d874ad22d23eceb61c10c2582184b6ac425690d14445c98e4dcbf06a8f91da374cb0fd2d25fa0e0dd29e534a493531616c5cc471f66f8bb1452fca7]
private def s11 := R8 [U a22 0x6c3a8a231939 15 0x1463cc28c79bb221660dbb20e25e3cc4bc79bb241d911bb3eea48518f30a31e6ec88589db06dd8978f33767dd4913434e5192f3263cc28c79bee2b23347110b1595dcc19632f6dd9070a33263cc28c79bee2ee60cb197b6ec838cae68518f30a31e6fb8c095919a388668eb6ec28c798518f37dc3adbb1944bc518f30d5b51bb0a31e61c42baa79772c65edbb20ee68a08ed2ba74cd19c70ed186f28bb97b2c613230c76b9add9076443cc28c79bee1c43adbb6d4950cd14d4ec75b3a25e3cc3cdf71812b23882fb3a2c64ec7595912f1e629afb8649111b221630c8895b734efac241de505f6744d0eb13b2b23ac4d33a1a8978f325579]
private def s12 := R7 [U a66 0xec320f02d0e4 16 0x3dc494d10a09ee3d4dd1253a441ced09705c90d55ccb94e4dc0ae70cc79672e6538cb0fd28c65c5b47eae60cb1fd672be398399371375ccaf98f26dc701583dca71fc2395f21c2f6538cb1cc0d15b4bd90f1824d4a71962f829ae999351c9b936cf84385293119a4754d09b4a4afb662f626caf859d4d1672969495f6cc26eb79732bef78a595f71c3dd9f2bc16159ca71371611a23145c91d59d6f44cdf]
private def s13 := R7 [U a36 0xb82a0802c0a0 13 0x5e8cf9c72c64596b0e130c2ac3841b0c351c6f02c8475e45bcab94259c2c24e9291e22786f57c55cc488d14d3f4af9351a2374708789ca8f8374688b19ca3856f0afadecf867c9d1e227a5e18f12116423af236630d6705728430c4f15b15b5fc6f05705e0c310d9735651c5da5e0d91ca9886ca3a424364c347c97]
private def s14 := R7 [U a1 0xf2368ea49cde 15 0x4e4a589c94b2f44a4ac9a22c65a4ae8b485e42485b5ec518b78cf5a55d1690b498ab38b1a6eaca761775645b4e69b956d39067a7632256494a6a09f34d3755c2ca5652f0abb2269535272a886285baba55c2ed514fc1515a4bd8b52ae5f85f89f34c2bccf52cd5]
private def s15 := R7 [U a1 0xd7388da3c91f498de 15 0xc705fc8f0d63ec38855e0739e6cc470c69a89d8cf17a2acb713b0d21cc2f9a65f8524b714734c3223c8c88ca3245aa6a568564790a492207a1e4991822c57d09aafae685f549079574a8b4a292544ac8528951e4294c10b5aba58ad22422dc5d8d3324c50505891415b4a88b7a6a5f8254ab17a4ecb70772d25fcd314116f51cc712f2ec9b14b2c20c92dc69aa20a32dc4d8d3504b9]
private def s16 := R7 [U a73 0xd59d13184 13 0xa95b4a88ab9734d40e2a88b69512a45cd351fa2385391f33e3ac32c759135bca39730ac4d47e89a8a91faa68a594d13f6e4ee97a1fa94b6611f1c6538b30b31165f8c71fc37c598ab98f2e676cd991303f8b606c7d9c62cca71511514d4cb65c1cc61ced99f28c172539c62cc47c539961062cc7198ea18b98a718e2fcef]
private def s17 := R7 [U a58 0x346119d1316c2247c 13 0x6f83264188b37c7595e0218eb112648d11aa6f9360cd1a27b8839d6598a58599921662bc5e9ba1363ac354b32d48798e1ca2e44d5410af374274c932c37c1ccaf026a51992344df1de5380fb29c51cb916a648568b116a668d537c9b03ecc91ba22a689ee3acb30b31460de4246f9421a2424769ba1372964d8732d48798e1be29241d410a7374296578a720e3bcc932c03]
private def s18 := R7 [U a53 0x2b0983016a5d16037d42 14 0x18311b11b65cc495228e58d510b51be9a88682386314d226bd898b66624cb98a0e231431aa21222947aa6a28a354868c750c44c55dfb14f78c272f18c60cd18a48453aae50c0a23b54f59db31430be12c4e54f15eb5b8618928e628b1a8616a37d350cd0c56d4c493128ea8b5e4185854715150c15aa2975272b38a8ade1572f64688998a2ae5bd510b5a8a5454320c2725bcbd91a2725bcbd99731254862d5728e5bd5116d9b]
private def s19 := R7 [U a55 0xca3f110 13 0x3b45e88d84f10d1e4e50535454347a98e37c1fa4f51b22647c8687e8e51f444cdf0a66a83f472a3647c849b21d60992128a86f909282868f531c22a8497a1be31c7598a0a337cd54dc524364668d54245dc9887b27e3e51b0eb44c4d51f10704da0e454c71be04d85e06d6f1767583446ca2a27e5a51d14146ce357c3e441cc71de236454e3109226454eb4dcb5]
private def s20 := R7 [U a17 0x3c941 12 0x2d60fc2cd2f0ce1365b86985a9922ce52cac98a30629ea89592824f5a70bf09794e2dcc519234452cd362cb9024a5aaba13a2a551314688564b5152648dd12f1512445c87d3650d0af0b922262dd319921a62de709506716e5f93d42cd584d82b89313d42cb305712642c278e197e2d6374609592924f4952bd830a696e0e613c1cc952bd470bd21a132cc8b194f13d26da72ecd5]
private def s21 := R7 [U a37 0x20520240b0354f4 12 0x19a1f226a649ea2ee6542225aaf2574b59c2192385090f51b23751d0b71bf356c585b99934e62cb90d9afa664296dfb16558cf9774dc5dcc5ac23c57f1291e21bc55826eae95121c5446b15159c37e558b314ea5b162ae2f2a5aee2ce3a43f53d26e544a5ac61f22e45a8b11661925d8588b31762b8ae90910952cab67d6f]
private def s22 := R7 [U a58 0x4416d2247c 13 0x5c93932c4c4c70a8b366bcc38d78a2b361495944558561d690df16931c658ef5cc31c6f8ef20eaf9920688bb0d12624198e3bc6fa8257cb50af20e0de16947ca396f20c65832c9d0852a4bb0bb28e4e4a331c2ceaf8a095e282539c607d0ee36650c6b14e5d8e31667b9ba11d3745293f0b92cc474a18d138c14513a6e8cd2ec334689c65783f46688f9ba5d8869c6538539be3bcfb]
private def s23 := R7 [U a9 0xb03a4b8 12 0x629161e2364830b53160ec930b397e2b46e97610b2d42ecc10b19823645a8bb29434e70c2ba9e2ce53c4fc3762c62c5f18b0aeb19228e818a458b30573865d94a12e2ec2fc570bb00c20c69b1648a7616606b34c5d92e13b34e0ecbb1824181141792153cb192627cb90d314729e4e46e8d12d4628ab8264529166c83b9a61571bc3b96a59852cb524c17c9d94f2ece1]
private def s24 := R7 [U a19 0x33d1e54132388ec 11 0xb78af96f61c57cb7b4e27acb8c58c541c4648a93d51c4a42be9b94115f52d2512124aa6852cbd1e68a87d8e94f55914d05c5514bc57d4d296928674d791e186748fb4f442d19050b2e074b4e4384796e6fd6f0efa131cc71cdbb5629d2f0ad96e4bd3750563050a523b40c5575292420a15743ed63504a59fa45458c5854107f0ae29d4b49577]
private def s25 := R8 [U a71 0x5816d 16 0x84b0e1fa3bd690ef1527889a8ef5cc7d90f06f8d95cc44c578f543c7d8848f537424a454388a90fea8887a863f4628ef72c990c717e0e612d9f0f718e41d8b0df2bc8982fd691ba3ed4f07310762c579130831763ec5fa9e1f874835ecb90622c518cb37c1fca19c63bc87078a122e44553117b44c3bcf52657111329e2d23ec5cc8787108e9a8c51fa3bc510899ef13a61d51113524b094f2647ac71c585876cc41c4732e3bc8760c0a90fea896d28622a9a9c624a4d4e90e3374334849b21c67797a1da1fa7483f5691f643cdf16d2363a4a19c60e35dcc58873bd29]
private def s26 := R7 [U a73 0x330356d59c13184 12 0x14f5447e87f6ac2945c8b38e60fe4d4778b61e22e44e9067191f0f710f1ee719661572cea39bf23e1cc26e3581dca90fe3bc5b38c1c41843b969222548a391f3f4779060de37e47ceb07f06c6fc2b2ccc7072cc984320c2262e4c9aea0494fcc98ae459be0c116c419c62cca70a70fe0a71c42647f5442c23e5634d41c642899182548a79633f4bb]
private def s27 := R7 [U a1 0xdf 11 0x3a53f2964ec28c4c8ad0c72ae6a8e95441a66a86399e2b25ea72063342564d552435452c9dac227eac8484b19aaa4834cd55051d018d49242504d509f9c22ae67a7217631c698bd19260aba1022726382ae63a726786099218f2c69c86996d50458d4935565]
private def s28 := R7 [U a46 0xfc484bc 14 0x2a2534e51da0ef22a9c96a20e6bc2ced98b395765c3192e0aba72524fd1d23b4bf0fd2ac3149a95115158c5256d1213d484b0e1da3d42da9c9493f55f0ac9714d4af84b9073147eae66e831d351362dc7785b9351dea291b2de12e2cc6e90729aa8a820ed72c599af16d1de65c8707aabe29aa88fd2da14157cac95165c9711517e2d46eaae136314778fd2a2a382d4ef31d4b]
private def s29 := R7 [U a1 0x45d1e498de 14 0x4d49c97a304648ab95b29617a234ae8204b91572fc68afa1632fc4d8d159457589544544ab8a595726c52ca895a2a262a6a13a574235a126a59549067ada634be95d17a0bd2442f89a9512bc5297e34a1c4b186293a0f2bc936ac9aa29656c4bc9c8d55645b5510b6aae56ca59514d418e798d5574e115918e0698c75f46d1bd2b42dc8d13a6a84e88d384e9]
private def s30 := R7 [U a19 0xc63f0ea54532388ec 13 0x928d91aa3352f14d5ac2e4669e614e518354668d94bc354670b93cc24c539463e830c484b90d31b23541d6d4186f289a115344698d55b414a6a8d925415e32c534ae95a29a4d9aa1e6534d10b9186698d91f425e3986a8d330c15a6a8d12be5788ebc85a87312226c29251ca092625c4d94a1465ac979860ae30caf0b91866983247994a2e4d906a8c25a4518b9061a5e5ac518f362c3cdd3334a1]
private def s31 := R8 [U a45 0x6a1cc26cac5814e 14 0x9289d0ef2422fc5d8d11f11ea285250f50da275155f43d42752522ace83ad4522a484929413f421e3147aa8a4c4544628b98c13f4970e932c4c47d0629371eaa293159cdd07e8609423644559d37c7d8e91e28687886f8e91a21f436afa24a594c49351255f43d59d2b41d61d6bc875b02a29512927e82a23c9151b2a28a2a62262849ba1823ec788dd1d286b7218e37c4e8a28f522a1ea4948d0a2a4a4549d67447ca28f514f4941ea4689d4557d0b28b3ae222ac0a8a22aa894911b504fd1ab1f622a424a314907628dc11675cc449ba11537c788e943583]
private def s32 := R7 [U a30 0x428eb3d0ec 13 0x5e911141324ac8a895716779c36486b7e11ed58b38bd11e3f8af88f0e38364d9072ec2a46c8f12be17a2e4d3aa252d6f05eaa23055930c2de2df168e61615bcc1bbe282d5850551564bb99a1da1b29a89a9fa2a29e858cb29673b4304c3282a6a622a22743f21547358c2c6664a89fa1e447ba61df322b19772ec504455515bc2ec2d47685e1bc47b0614b5bcc18bb6ace1]
private def s33 := R7 [U a42 0x5acde3c8fc 18 0x524a781986f2e657c5584a4b995f11c3785a9612be564989493124b8849452c2564a39564d8514b514a658a89452e430ea69292be6299228e2ae51c6399218351c63956a58a786710e25c5bd870438775bd571d335617306c5cc2f5bc8f96e5f825211c37b0e2524b95f3242854b040ac21b2479290b7514bf3ac53c5cc5595f1d6334334d53243546f8eb2fcef]
private def s34 := R7 [U a3 0x348e63413c2e91e 16 0xb08a5a4a11a2f426cb15344dd35314648494a086b0b19392b65445db824785a95d62c574a6af247c9b11f11f5ec164bd96d26c4dc8fa6a13d5bc9baa23bcbf09a8fa24a4e89291a2c64dd3d2842721bc4e48b5741354e4a69491f45bc8b5ac5449ca4a629aa14d13229c45ad60fe6341bc53a421aabd87398eae86a96a1395749ea823ecdd]
private def s35 := R7 [U a30 0x1706b0ed 11 0x23cb387708f74c23c4dbce1b705faf662ccdacedf8a596774c7f0bf0c8b4e19ac3aa25646454d17717758c2fc2f60f0bd6fd7b1873b6c9aae1872eed985e833126bd99359c2fcb3abe5d884c5907e5dcc88c39a754461d4d0930aea5847abe18723c658bf59d83]
private def s36 := R8 [U a87 0x29d36521851316c28488 15 0x1e90dd744588468fd1dea088994f5342d25b60128229ef48b16547451d2011517a4375d116229e5457114f65474458a3ae28a597309b2f6b78e88b157c3d54f5f4226af96f2da53da10971ee41d8f15129e29e544c78a7afa68571089ad2544c79a12faa68475d12822c441da108eba22c4d0b8a26e61c83afaaf87e0cb36663c63dd1162b28c7a826842341998f34229e544c79a11457115134263d4d0e7a8229a588838c7684594589a17155f0b457cb68a5b8a63d29]
private def s37 := R7 [U a16 0x4893e300b1 13 0x56c729fa304838b70b31366a8d11ba1921726a8d11ba0fe1155a55b1762baa3b3e11e11e2dc839363ec5db065880d6bfa7e0f15a449479aba54449479bee2a2eba9e2a25753711551d590bf94f29c4554716956c124369762ee324698fe053d6922c6a8d123c538fb2c418adf99f29e1875fca7ad24fc2e47cac62d28a92a0b521a3e57b08aad24fd5912a20e588454c91aa37441cb1115254fd1394640f25645898a3247f1ac67c9f94f21d67]
private def s38 := R7 [U a46 0x611d46b1c0255985c148480bc 18 0x1de7dce394f11355c1de344898c51723ed5f26e55d7733e63cb3869d3715f17e2dd0f1370fd35e2f2ef94f2ce1d91b136d98b38bfabe2dc7789b76c14d61cd39776cce78b71dedd8eb99f2fe63deb58c2262388d9370e64b89b8e512e5784b98e3bc2d4608e51af57c1696ebd8172454728b743c2dc5ea6e25d6313721e2dc77aae1ba5054f68c2fc5c45ea1e16e4947a8c51a22e4d799f57c7dad626e26e87846c689495fcb48a331d4b]
private def s39 := R7 [U a61 0x2a8804d8c92e0ed3f0c03e0e4 14 0x14f1da4942842bddd1257dc3d1a94227dc571471821ec2cc995d42cca504dd6328a5a51324a445410e918233e204a39fa182b688a89d624264748c154451c66d890c1544b68b6147504ba85720c6bcc395729e238608a79473f43055117129ac4a6e03f0d6205b51fb33660d8933eaf93618244413250823966374689fa15e13e2d88326e4d88a90957c71]
private def s40 := R7 [U a17 0x5395952140 14 0x58435463829c2f8736cc619635e431c6aace0d11babe8f11aa31d4f0be9653a653893176b0aa20bd06ea9e63c8715b2fd75063ae2604a88b2ac2978358bf0bf5c4438f3565350bf8a7926f3853c9794e1fdd31676fc2e2ae9352c2ad8b4b2ea584e8799a712f5f4cc98e25eb082d23752125eca8f335549]
private def s41 := R7 [U a37 0xde3c8b1354f4 13 0x156264334bb84391a28e7c83f49510ea091d2f423c568909a213223c508ad2d4628a494d334c318f1562d2484c30fd24c379aa04706c5d8439565b84389899a648438790a68f221cf51aa0b5152b482548d1aaae9512729e84e4f527a4d46aa9626a354b10f55642d4cd3840d2234589c21327c82cc87162334bd0cd354e5]
private def s42 := R7 [U a51 0x488ed 14 0x9915a335451514d4182ab9da182334948f111e09719a6d438cad59c38c78a8e28eb7a8a11ea880aecd97d51478aae8e8b29751294f49a871a3a888d29691452a25251d05b8ad2d45ea7a11e9aa121432d2545671650f1172b397f4fc2a25b9775bc5446494d18a37c534a8b3632212620d9b68c66d9355d25]
private def s43 := R7 [U a19 0x13e38cec 16 0x889395742d6a09112726a852824cada724a4d518510a294ed04e8af4e4889293154d0850d52741632c256cb694f3546293a2c248aba13a354574c51da9c82bd3914b574b51b29a853456539274272cc89cb0e3382f4b1146334af0329692ac3ccd485720c30c6a8b694b4bca1545150f309d1b2544b49150a3aa25a48ab22518b114928229ea69473342be5aca3aa218953d6906ca9e535634bd1d]
private def s44 := R7 [U a12 0x20820781a8631703cc3c1612b 13 0xcf828cf52621e66690e14632c6098620e51caf0f526a1f64a8d10c314662a762be7581467a9311213348716720e51c7395e10724a5189918232cc3057a0e3cd3b15f3ac4919f0a09ea4c46690e13220e5185398232cc310728e578578bb05f28d3b15f3ac03025b3e11927e6690e1ea4246695e32a182b68a3a124c4c309a98a3bd3b15f3ac2d0ef16b2ae6088795d2ae485071671a25e47da4a3cc3d4848eb32c65]
private def s45 := R7 [U a12 0x348c630ccc3cd2a 14 0x14a3b45a8232ac94d2e25e8a512f474f50bd29a3b4e50468c341c4b8e70bebf60eee196f34eaba6a12f27a3587690e28c3b4cd494a10cd1da17b42c4e5191a67a8c788b06b33a4c45091f2f43ac4c4c33b5350771da33525031a6a46477861a165282a8578c63bc8c90b2d4a707a93d56429c7a8fb474c48528a71de29e494f54d495]
private def s46 := R7 [U a74 0x1b50d44c6116c 17 0xa783e873474898eb1ea29e474898598cb176758459ea168898599ea0d87d87d1750365ecb28cb3ac29c731ea1d73563097f0ee3ec294209d61762cc7d1ea1cda70538e63d5b90eb073424898f572c990f50b317ee587a9130b319675a9a16629da71d41fc32ca712e22c5988e8eb1ea44d4d0f5226dc8eb9ab11a23ebf8fb69c29c3f897166e597a071a3a4c4a521218e1c65f8cb176758659ea44d29]
private def s47 := R8 [U a18 0x2212a5bd5a31550 15 0x12121a292588c91071974bd411f21354bcb393d242ca89e94129222a3f42e486aa2574908ea176242cb9ab2b61fae21ca31451c5255716e4e98b0b12427883c5472ae638a3ac228e8688395712e2dcc58779e21e2b082dd2f28e868c706c27a484f118b31cb0864a1a288728c50e5274c596118e0b3947324728dd3f45b925434750a5a5e14e2ecadace18eab87ea68778778d60af2feb390728e11e1fd572c42c435a7a1ba1a2374b10821ad2f1074841fcad8a72fcbd]
private def s48 := R7 [U a24 0x1b43b1505257826108 13 0xac93115952c9783b94623a6bc5091f1d2e3823c777bc61c3f93f064919474748e11ea565db098adee390e0870eec389eade0f5262c38b0ade1b852c9b15b2e652ca319c5ccb78fe0870ce6dcd59cf474594b7a6216f5a490ab30b87a8c531e0de13e238558ee1164386761c545732beed852d6f71c1563b86f10e6dc3f9cf7bcc3]
private def s49 := R7 [U a28 0xb1 14 0x23e2de57c8f96e23e6583555d22a22a9ea222824f42ce8e94127aae915098ace60d513f42da564c09a222a4c86a91530c47ca75341494747e93d29ab49150b90b3b2a694b6a3a30a7e94d544a5a5e7082328e96d2ee424d50d517a6e8d33c45447e8ac9514549e94d062ab23343150935429c479a67986189b09b23a454c919325e6e8c992f34410e708b732ceb]
private def s50 := R7 [U a87 0x451856704c0d16c28088 11 0x1632ee2a231447cfd26a5787b9372ee51c9b0bf0ef26a78826cdf16a344dd1773ed1d11f1321161683f0a50fa1cd1d051b9617cbb8972bc2427b85e9963bc5f936a78af8788fb3141767b8df0a39be2ecfb17e4d81ccb315e3043ecbf1763dc8d0afb5a70c528639769aa120dd32c6f8c71c614737c638e32ccf5]
private def s51 := R8 [U a22 0x5e86d3a8a231939 17 0x19325e3cc4bc79bee1463cc7112f1e6dd90712f1e625e3cdcd29225e3cc4bc79b5225e3cd497646a41bdc1292dd90779428c798ae9411863b59112f1e6d49490ed37e1bc61b761e628ca4bee41c4bc798518f37043b59129206f704a4b761463cca4bee41de512f1e61464bc79bee25e3cdbb20ee68ca12f1e625e3cdf70cd6ec8388225e3cc3cc97bee19add8b20ba724bd8ab1c44bc798978f37dc4bc79b7641c656d43246c8cd0c91b2335e515d1863b43b5e56442947588a99ada84d0d458c57c839392525ddbf3061d6b790b6141415dcb199a1ca58c669860f333472a763ad9d]
private def s52 := R7 [U a53 0x5a1584216137d42 11 0x11f1be2d27185987b11c198830ed21236ea782bd4f1dc35646d4f2123b4675dc236898f50f91da3d5770ab11346c86b2e4b8598418b33847686f89a95a354f51152367181dd6333e1c6a7b4e27a08c1b8af10e0ee344418e353db70472fe47c1b83b89e89608c1ac3b8e30dd6304b0ee6bd9f0e11c657bae0ee10638d4f5dcc7]
private def s53 := R7 [U a51 0x1b4631a077178225502c0ec 14 0xcd16a37c7b8e28a7322b48ca9f724aba8539915c42ea5c59b68c5c4b4b261853825c55736e68cc988d95128e565970e36bd6b03d8abb364586e8d52cc5dae603f8df6dcab93f66cd385698964cb98cdb56b386dcf39ab51c70cd5ae636eb3b0627e27eb38d591b2dc4262c88d3225acb99a355d5f]
private def s54 := R7 [U a17 0x610be52540 12 0x584838fd0fd52c3f4889072c2a88c799f55c5851519f31e18126c5794f5944f57d72c16e41c7ea42242b38a8862ac25252f27a0b720e3f5212ce0c5584a4a5e4f4990c915e2dc698c6ca8a785e4af38e2964d94f0f7a032bccf9c729eda9aa18e2a44e8d94342ba7bcaf0c11ba1fa465ef42e619c729eb08608d53c54d]
private def s55 := R7 [U a82 0x221602692a2f8ac358b8 13 0x6f8dd18a1ba6587d99a0cd52c9f866a921f64dd471392c6a7b061a2314658cd0c519631c7b0cd27c38cf186311d1d612c55c1b0c6cd96b1bc3147788e88d336505cb1b92fa372234be84e11ae5c0e1c63bd8f26a37266c53ca4afa5046311d1d637b0626e72c12c0db3660c3ac658e318c3c63180d86366c9f69c75]
private def s56 := R7 [U a42 0xf03ccfc 16 0xa895f26a6e87e9aa2be2a47e9a208f5441a24785c8ee44cfd26a1a2548ab823abe0a379c6ccc19bf05e5bc3fb961bf24c5a4ab94f1ac3fb5e2de3da9629e4d43f95625c9b31c4d4528544a528a4954d1255a47687a8a51313124d852945544264518c14d4dd0c49511faa68dd344a7025cab9d637498aa20d1534989fa05f1dc19c3bace25c5bd5757c2deab8a74d4bf]
private def s57 := R7 [U a81 0xd2330ed390f8 12 0x578bb17e1374948a96e0a29374d48888e8de28a4f8bd2fc11eb78a0ac224a9b9452dcd9043d4114d28a28a8e9212227d88a96a5b91f05e83f96e7d88b16a5f99a0a29f62d4b710f27c16205e15cb72d42c45b9720a69022b49896e6697e1372dc2dcbf3641f657c8793a4a45c937304df]
private def s58 := R7 [U a78 0xbc3b0e0390cc 13 0x20e10c28c28dbf08726e1ddab1ac26c3ee409cb1cb5cc2f086b7826c51ade2b84d87c9468f9aa23e1dc146b78afa3e60d070a30a361c43d0729c3a66fca71cb3268f8c59135bd5715f13122c51ace668d596f05ca263348b11328c4dc514898cd53429cc11f24d9a214f2944391309726e41c5393614a14e3989b28cdd]
private def s59 := R7 [U a87 0x67034131845b089 12 0x372744a08a09d10246846e5d12822288497a17ad68af9512861c44d8ef0ef17559032d51286388638b32be544b69363f43345c8f53bc810d395f50444d4d32a09b57ca18fd1ded08469431363bd5914d34e6543bc811132f4d6afa378a289b1723d4849134d41d15dcaca5234256494bea504378b997723547,U a53 0x3056b5d16037d42 2 0x728e3]
private def s60 := R7 [U a38 0xb8354fc3b0b1 13 0xd629c62c86a9e0eed7831e9e95938430cf10633947a83547e99a33e635592421f87e9210ac356a38a6bf85bcc794716f28e2b8358a721c4f8a60ae21c4d85f14e1f85a4bd9492723c4489aa2b4888cec98234a090b2f46182b98f28e6a8f905a92a326438cd3941e42165a89e25443843ace1fa669593843544e4c33c48f]
private def s61 := R7 [U a45 0x4c936439264594f 16 0xcd2542a22fc658e92366e86d4b28c26694a13a1022ac4eac22b2788ac96346cc50335c135618361d6958c57d4f0ef564d50564b09813144c8af5cc55d4b15115e7d8688b98bb314668dd5a411a28cd5ae63c46ad4b0dd3ed210abae62a29b86fad28986a87e9ba3ac6fa1e1ea3b46fa36a28a29630b9937514375691672bea8a261e237d1b16947d41,U a48 0x183544fc 5 0xc1a4a4848891b]
private def s62 := R7 [U a3 0x3e8f43a09d2c13d2e91e 13 0x8397e2dcd91a237423cd308f20e0ab8be23d6f16f28e7785348d1ca5a451a7e5b8df8fb9a30dc0c6518b73440c6519320b29210ddf70f1aae41dbf04f0d6d196a1615bcbb83189316eab9f613e2dc8b2fc33e5bcc791e4fc1165f93f18c4984786720e4f858d3f2de5849e93520e5b9760ce0b096a2fc5715624c8f0b693e24d5734cd5]
private def s63 := R7 [U a15 0x300c9 14 0x65d670cb9bf24d571412b251c9b96320f38ea5859c7f20c51c51c1f07e1fc9b0b91e64f4b384c8f36fcf39ab3062ce52c7f23d2f0c1ace4dca395e1471bc5789786f1dc7d8a592117c15d3145083a9724984982f60c8f057a5e17c47936a7820d4714f55c9f]
private def s64 := R7 [U a17 0x13e5094c5a5085e15852140 11 0x3364983cc930d6df8c39bf29c5ac64dd337e7ecbb03985f6cc2bc43b8e34eb198b60c355970635c3183316c3993544ba96916158d4f0d919234e62cc716918f5450d0910fa1cc2ec2edb521a579aa0c718a89c47b062ec5a5d3216b08538d13c54d]
private def s65 := R7 [U a79 0x1e513584 13 0x6f8e30eb1365f8c71961be38c5f8c70f132db90598c71c69b8f121e3ed9514b21e3edcb1cb1026b426cd511a1ad1024d5a717772c9908d0f9355951d43f4a88ef2861fa5447794369c1de50da7132e5865b2a4386ac8f97e38c51cc70f128265a9a0658fedf9ab0cb18eb789b9c647d5f]
private def s66 := R7 [U a7 0x884f150 11 0x3f841aae18a4647988e909262768e50b92821ca839c21662f45c8a908b41c32c378fb11c5f67c25e8e862a9a4349e855ca69a61a6304669aa7a83d484aba1464bd571bb1a290868aa27688890d2de5647a8a8a621514bd093944f4454a31ca1726983b8aba0e5a9c20a5a035fc3fbce17b19dcf1210d185d6f3bcc3]
private def s67 := R7 [U a76 0xd2338c93f0e43b0f0 16 0x13684878a3a3d416a7a91d2124c457cb3bb228621e4d84c8fe132628524992a450c1d4a890f26c264c50991fc6247a45e9321a4a97bc50c3a8990990eaca88484ca3a53d5f149534424bd814286b295708708a2f56709957dd92944c41b87915121e1c42647f18a52b5a1b92f4ca8f3abe152c1ad610e57ca68bd2ecdd0598c12e44dca0a124c4e9]
private def s68 := R8 [U a74 0x1e46d04d6116c 17 0x9b35618e3edbf1fc1dc9b9671be2bc2bd0707a8ed1d2598a331d6f0cb0772fc6f8ef47c0fe638ef38c2a25045a8cb2bc639ee1660a33ac8997e1664d8d591f0fd5bc718639ee23e3dc7187e0fe21ab791f1c63dc515c43448989d09d67418a50d6526a2b28a831c629315447a935286a29ba18e46ced0a522662462943434514a79131ea7e93207f6fcd591f1c615e7ba9a1731f6b694309b3bc58ca28f53f52905787f6fc1fdab0c71fa43c888f55bc8f8e357dcb]
private def s69 := R7 [U a15 0xd3378c8 13 0x50432eab9375fc8f0a5a4a444798c153c55d0f0e78f607ebf8928ed292aba7e0822545897b0bd0821e458ada15a304c510d10d5b4bd8c52a429e78c8f32613f37e6ac6b08f26e4985728e97aa2162485192bc1ca14ebd8a7aa2468478990a72b4c50a72a42c490a326184188b2ce1824454f0b94bc59c3cd3f0b94bd833560b52921821f81755c26cf329cbf]
private def s70 := R7 [U a73 0x6d19c13184 14 0xdf05511a9a846aa229a6043e9521d637cfd0bf19623871846aa21f61c446a6a1d65485c8c385314e5983ac83b265ccbb17328c6585619623bd61be14a6043c8bb4d458c62d6f54437c3ece35b43ac6f9fa3f87187194e2cc1527b89720e5d8cb65c1ee6f82a47e90628c43ce331c38c7b9660fb38c5994e2e665a861473ac718a717e32cef]
private def s71 := R8 [U a47 0x1426898a1dd85659602f94e 16 0x5e4b086eafa4d43c46e89c94918b32e6946314f2a2c78c28f12e64944514f2c24fafa348394f11f620e9b90f1ba26e43c6e8d22a252453ca4bf629e5257d28e21eb58838c09616cc5b4cec3e51c53ca48a294987cbe9476b60713721e3744531e2a2525cb1445dc989071ba40b720fd3c46e86e8721ba1bafd8d2b661ba288331a40cc379021423c46e89b90f1ba1c853ca49472d6d68a594f3665adcb31e288b69792c240b722725244c4838c620e4c44514529ec78a796127c3441d8a32e63c4928d598732e6946314529ec789288a27c691731e24944c4838c635e6144514f28ac78a796127c18c2298f13e34b7220e4c441c9888a28a53d8f144374815f5d1,U a45 0xf1615726a089268ac5814e 3 0x21247c37d25]
private def s72 := R7 [U a49 0x1a82a4c8420f856148 15 0xb9887037ce99c35b4b7b362de37c8786f9fb3366fc372ac0908ed1dee9be670c61457b9eb68728e11c63b4c2aca1f342ee98d0b866fd6960d8b02f8af60c559cb08eb06b48b797b1260be559cb5659f17d2d25940e170c8d95e0ae46c5f5cc0c65789316620d8b6cc62c5057b16d60d4f,U a69 0x645784ad60 6 0x26c578ab9d6182444a597358c5cd13]
private def s73 := R7 [U a38 0x3b0fc3d0d42e4b0 12 0x55c4b82765d87355c4b91e11e11a25cb30cd1927487c9b20f22d4379c23f84d8b314e2ce1c23d4a30ce2ec5f0bb116478444468b53946c8e11fd6f04b8be0b518a3e55712e47841e198872ce728379c23647f57c176b18a68d53d457ca68b18f225c5a9ca29a29a6485d9422d4e14bc1167484d8d53d49f]
private def s74 := R7 [U a56 0xb0380cc 15 0xb395926e6e8c389d3343747c9a24391f0dd19a19a2f8bb85f0dc3348729c5846693f1091a25ad731612625bc8db0e2d60dd21c3789f46c1ba3154527a4d5090a89ba53498a3a7d837468a3619a84a821354248aa6e7b83067d8ed3746889f23e7583acc50a7334689410c187b31468a6e7797621e3bc2de5b4b08ad1a21513ec688ed3746690e2823749b91523a7b8ef2ec2e45d8a090f334444568cd17a6e8d129ce3,U a53 0x4256137d42 3 0x31c6a8ab]
private def s75 := R7 [U a53 0x2c150591142b49830143 15 0x1435a4b095951c4e5070bda8e20e538be21a2e4948d11de47c339c70b759c59cc716f41c29c3750718e1b857c6740e2dee39b72ce29c3950717d8b0648f542457d1b0539c23dc71a1a4942364fc3719f13f66cc59932f6ed81c65b8a91de50d9b19f2724fcb4ae6286d7ad62ded189611a11b65cb716d29a434e11de50c38e3b90723eff8cf8a6a725a49fae6236d78d1abe118212b4939236ed8929af2e6b58a717d77]
private def s76 := R7 [U a86 0xb43009d318f0 13 0x47d971411ba27ea5a8e06e11d3705913e5eca89353dc23e5c8cb91f3442e49525c1eeb487727a1fa25837d6f1ee47c5bc7b91f1745ccb695112d5908f9e23745b4f71be528a788fa824dca5a8e1ba1dc15e3b84b03ebf93d4d4c70b494929a5ccb6892aa24d44245357b2a24d5411ba7b812c2eab21bc9a9e235e5e4a188f3d4cb]
private def s77 := R7 [U a14 0xba439314f8ea 12 0x1634d44d4a4a3a4445e46193516d17aac94d454564a88a8864ad28e94d0e99fb29cd58bb4d5611673061aca381663584360cd59472bc60ca396e1362bc55d4f1bd10ab19766a89c8a7939282a688a9112727e83454d0b5584a4a3a1769a98e19d14f5349ca2a15958c65d574d537]
private def s78 := R7 [U a49 0x541a92a4c8420f856148 13 0x6708f22c60ccd94638c18cab0cb0cb0ac5b4548c5aa22fe5ccc5a6a384630a8b226043658b306e782786712ea189a9912da584a1b6607b11c314508b9a6262c6307b50c3843848b06332c49b661bac63661ea4d4688b922a3848f99f62c32c238c58c66cca1ac636662c2fad998367d731430bd2524845c8e119a2fd635bc87,U a1 0xd6388da3c91f498de 3 0x282296628c1]
private def s79 := R7 [U a85 0xe5 13 0x21c44c3b857c870cebb87e8a517244d570fd2a257d671134dcbf03f4bf21e10246c770cebb81fa5f8dd21e4387761c46c2be50d773264384091b1dc236a88fd19d670f514f3f4af892a6a9b95e16721c4581dd872ce4dcaf13e2acdf07d8ab5449a9433dc2d46588e97e2acef,U a45 0x14b5854e 5 0xb68ed5952115123e44d35]
private def s80 := R7 [U a8 0x1e0a8220ef398e256508 13 0xbf99f19f83c8f96f17512533490c0e2c619a7594f186d382cca309c4bc90bce18a234549511a6b3819a4bc2301e0dc25ac62a22a49a8d353c4d4699860a94846eccd0a959d3b1353ac67057d910c35d4cf97e0c632c458bb18697859cc895b53c9d83f986518a78c348497,U a80 0x2fc346d59c131845b0a1 2 0x38c3c4cb]
private def s81 := R8 [U a63 0x160075b40d04c1f184 16 0x77a3aa3892b1256422626c459be32c7b8ef5cc9b90f1f62ae1fa4353715743c2ccfb14326e13620cfb0a2aae5857372c9909faa259c26c75aae226b083ed51292584ab83ed510eb55cb09497bc2cea89492c255c0f8341f6a89612aee88b99372d23ed5909b90f1f6a895713f5843d549151149584abba22da2da2e83a9a16b4be9355645113722a544ab9611610b421244d512ae585ef161744435592641c6b384dceb5bc2d2e39db1d6ab877ae643ae209b9d62bd6f0fb59ca193f1512864dc9f89fb7227e27e2b89fb7eb89cb5644948691d26ab083f56926e3ec26ab0bba1f6e5a8e0d128e4fd6921e4dc7daae5e8a291b27e55c354515b11491c63bc63907182bc88690761c928d15a429c71a6e1ab23ef78719432e643a8243c14e4d8b33ed4d]
private def s82 := R7 [U a88 0xde3f0b8 13 0x1c618e075aa25a49098e13529c638f7304e315f0b53bc7599a0c394e718bb0a68a6b6a694a532a4d4c71d66c82ecef14e17b16a7595e689e21353ac31ce30b58328755d49a8b53646685a8a5344f10d90d907f1fa639c631e294ac9d6b497e07b8c753c51d8724a718eb0e33454b,U a59 0xeb3c4e4 5 0x4d45a4a55145c931]
private def s83 := R7 [U a35 0x70170564b82a131 13 0x30c69cef91e0d94743943b89730c848cd3545f4324d52e4474769355845350d0be972434b08869610d92e5d31fc0ee15c4b9aa19a5c90d2c213169c3988f09907e2041cc518d6364988ae2c630c970b921a5848779c76412e6a90d3f425c519a2e992606691e5845c90d3b47c8c90cd354bb]
private def s84 := R7 [U a82 0x1502e91e450ad358b8 12 0xe51f638c304688bf37c3ec45459d7b2be6f8438bf1be728e310d24a4546e87d9b216762c57886b3e718a88a8ad22a42fc6fa9272ada07188e15c4396714e6f8a88bb17a63ac6668718ac9be21a18731cb3ac646c9fa821632b2524e318e37d0f107135524bf043877a8214738d790e537d6d06fb0e31d631155654b1473ed31,U a47 0x8314c2e191612f94e 4 0xbb8849d619a838dd]
private def s85 := R8 [U a70 0x5f5a45d164 15 0x1b86f1be758669115dc5354f0b9236444878f508f98f37caf0eb9cf67cd59a729c130a71cc344879111fa598cf8b4bd612929acf87b8ef6dc1a2444769574a59752c29ea5b5e28a67cbb863d7117a5354f4dc3ac638df43c53c658ef1beafba614f12eeb831caf29ea58a7b5e43d430c721e0f121edfbde18e2ec658534df37ee989b9970af1de5d857dab34e6fcc7196298733ac59c52c9b88a93218e3aae21d2364cb98f2f4644c7a9a57d4f70c1824445c8d919a75843ca737d13]
private def s86 := R7 [U a9 0x158265483a0b8 13 0x2bd4d28252c2bd3f07a95e0ae62d6312116a61a5e30664c18c85946282658c19934bd4f0859ea3b472a1e2c64ec6182fa436173f6a787d9863f69d8761637ec1d861bbe0f828d4f11f1f66193b70c27653c8312f1e628cef12f3ed8b65c27e3bc8799f12c4bc7790f58c3ec3e8b18aca7e544a594a1963b4788fb4245c8518d92427aa9e1f61f69790f30da7]
private def s87 := R8 [U a63 0x75b50d04c1f184 17 0x28e58c4947aae64dc878b99f628a28a4553721e3ec1cc878aba6e3edcb2641a24948d0356ac3bc772fe08b1d638c4d9be29c928d15a444c8d90d23ea090f0a71c69b84dc9b1667da9a04bace51d4523630eb185388b13628e758ef0d51be7b8e35a41963447497e1d27b84589b1962ecef5cc51cb99673ec37d0f0e32ae484b1a6e9486584dc63a8e1963f82d976758398bb1d632c689de21a494e90f73643ec9b9c65e86f8fb0eb1d237ccb9ab3a63f80b6669093bc26c2d9d65d82d4638e63ac7a913172718a194147d5f]
private def s88 := R7 [U a80 0x5c1855b0a1 13 0x868b92fe3ed4b27e2823ed4f1f706e1664fc7712e10e25d970970cebb88786582e0dc3ad872ee63832d870a668d0711b4dd5f1411f60c761c535770ef41d5f14f4dc545470d689a60494a96b087d94b1135844e55f5cc1723ed4b29e5cc9f85ccdd21e3ec9b93226e20e4dc871370b44dc9957c32c6e97a10f1f6a08dd53565,U a21 0x10d5c55c48148 7 0x1252223a4b0a824dc4753f]
private def s89 := R8 [U a71 0x14e675e4135b46116c 15 0x31d6f23e3dc7183ac89aa255cb087223e65ddd0a193727eac94b2c255cb108a9be2c2848fb24ad08b791f1ee38c65c8fbba27e52cab889ac2524b11491614d42c2168a53ae445ad1572c2be8720a535aac961292d08a218e3a4544ac9615bcb985aaae1d65dc3358118132e1b8495711614d4ac9771e450d3f1fa44db90b7ac254465d5769c870df1823bc15cd0ae21badc9cb1132b2316b7aa23ba7a45257d312564888be8dd21a3f57110d3b270ccb93f3023f5b911f1eee5aae17227e759131255c444db912572d612643dc3bd5917d24a515572da585290af1591415b4cd1f33a61cd090e33d41cc599d644d5f,U a29 0x388ea3f0ee3c8ec 6 0x12f2ea52c4e56d19a13530d31]
private def s90 := R7 [U a58 0x330ec381113f07d 14 0x1411db099cb1cb3f65adbf0a310ec18d615c5446c8b58d61360d8435bc17259c868b517a26428a444a6b3e5fcdf86e14367cdf81eb18455432624349b0b5c2e7dcf39d738e4dcbf869429bbe5fd6737e5794e2ec21c0aed085893220ca494e03701eb19770b5b6650caf90e23c5d816a3d43701eb194e638438c728ce3]
private def s91 := R7 [U a25 0x1304e508314d4 11 0x3ad6f0218eb5bd9f1471fc51ccf87f17b2c6338bd9771edbb07f07f0c5242304470ae4782b6eb91e11e1fdbb19dcf09b0749ca324668fe2b607c2b651ce519a3f8adb0e4784e47f1ec574584cd121344708909aa33b4e1513ee73d6f0508c553c485591395dc7aab605cb2a758f51475dd7b1872161ac314908fe5ecbb84846890b78ce7adec581fdcf5cca3]
private def s92 := R7 [U a12 0x294f4308cc3cd2a 13 0x52aa23bd1d0970a755d351514f42c49881fc54ada54477a8215b2c2578c32769a8a8a7a4850702ba9893d242878aea9eb384856725e838b495d2a2a38339511caaba9a2ce2b618a54567296838ada3e2ce978ef06e8ed42430ce52a2aba7214f25eb38a894b2b6cb8648bb1b23b49da0e1354247295155d25,U a17 0x5d5315a1085e15852140 6 0x2ca454b18b0ad2a6949]
private def s93 := R7 [U a10 0x480c63dcee 14 0x23a28eae97d0d32f41de0ed07106c5822ccb08711624c5f0459a62dc858e129c0ec7ac329af13d2fa575c30ae162b78ee3d66bcb98be05d0cab691d2ba2f4cb165671390ba0a734c758ef3cc3ac14e698831d67990725e4285e91d2644d4c10932dca10a72ae51c19a60b826bc14ed395728ebc88592f1322b429e699e6305670f309794ed3842d2f59d8b1ac4942349aa0e0850ba2650716e698d91c23ccb3,U a77 0xfd 6 0x2ee3046e94e718ef]
private def s94 := R7 [U a53 0x16b5d0c137942 15 0xbd58cbb94f09fac65dca792221c4a45f4242be545091452d45394a24a22c5399a14e89822d6338e18a3045e9391725ad7714e14d62cb599b326ab827adbad657d073bc7c82dcb524a10d55cb394e131172ab96722ce30b527a48422c51a12494e3822cdfb3613d76cdfb662de6fd8359c66cc996f55c1a2494370d124aed94f5dceb,U a14 0x2255b531304f8ea 4 0x22a4e479907]
private def s95 := R7 [U a8 0xe356508 15 0x28c5889519a29ea59aa14652d11041946146ac8b396252d390b132c434b096f4bc16228d672b215a668a78eb52c5bd2f19c19b00a1b13966459c978cd6cc4bc952621a6a590e1462a45a8d32b2644a58cd25e538439591624bc7705888759c354b3991334355591634bcb7,U a79 0x44585 4 0x1511ea44c41ceb]
private def s96 := R8 [U a55 0x5d1604e0cb3f110 13 0x47dbf39a6f87ead621a848b58d107f37c848b58d113f37c848b6d786c4bc9be3445156b14521a848688b79435e45156b145424470bc9be344b58a2a122db361b52ce32d45286524a6851486ad6425af0d12120b362c57ad6e18a69490f66c4688a1af228ab590966c830fd21a454a6b0e0eb60c3d8a1b662d241d6b16b31621a4c90729227e58c5b6bc23ea294d26a0f5514a69351bc4345b66c58c58dfb3c65ac58db305c8cb176b5b5e366e183f48916641d9b20c5341ea77494aca614a686612c4d59b10d2da5349ab0616641d6b61d41,U a69 0x5e49b6a1722f94e4a960 6 0x3bd592622f6315451455845d549]
private def s97 := R7 [U a56 0xcd 12 0x15713229d7915720e848ed0b91d23ad4f1472ce132539075040a5b2e59c53c9ab0e4388494f1dc26446d4129ea395e11f514b08d541c16c4c4a3a963865046f0e361cb994e6e837cb39771dc37d5712916b6cc8980dd630430f64fc9b13f44da70a1ade38c5050d61c3ce1623d95e2642ecc559c1366294955ca709494e14e5789f41d0f,U a58 0xed381113f07d 6 0x8f2ec838e51961a2374af]
private def s98 := R7 [U a10 0x49d163d8ee 14 0x12f2ae8e93d19a4289912f21a314cb0ab8b547443d353043446c8362788d31b2b399716e9f92f0578d31a23656714ea79e60ae11a5b48c8ce1974bc9708c8ce34e4baae0d62fc6694e2dceb09f8a5aae8e897957564282b393f25e55ceb0628b14fca0862a9618a97a9e2ae4fd3b39c25e758d913f39cfb,U a4 0x111520e93d0ec 5 0x1dd6b326b392f]
private def s99 := R7 [U a9 0x7842158261483a0b8 14 0xdb96f234e284b62c28c4998658c234e196f2bc2fc458930e12165185a4b598362ce1bce276b78444608b927657c6b3865bcaf53c14624d4f07095f62cb79c34ecb18af4fc62ca796314127e4a4a58c117270caf47c0bf284528a316624cc308b1262cd63051b1657a1e25e34c8793f0bb17e41820c37a7e4bcb319f0be53c6189fa76518598314cb28c32c5991614143ca785da5e25e788979ea3946b2bc57,U a10 0xc73dcee 7 0x608cd0bd2ba334eb0c134c788e1]
private def s100 := R7 [U a57 0x32cb637938440fc 14 0x37c6d46587d29a2125adc320c1bc41b5e2d64259b086aca614628a894d4558706594e22c30653b0e1fa768658f71de8487784d98b29cdf0c087d31d4f52c16d2d62ecaca8a3347ea1a26a8491320ea085d80ccb590628c4d87b37c0661259319a284c714532c77ae61de2d23f5872ee0e361cbb8ee55c3347198e41d5f]
private def s101 := R7 [U a49 0x18c3b15056548 16 0x989da1e2bc9251be3ae2f2c48ccafa382a6ae62ea1be3745eb2e6ecd7b365ec65c65870859abecd97313534e6bc22a445351523859716d346af8b695f1c2cdb66438638c11723c4688e517a334af86bd5f6cce589307f66c7dcd78779af57c6cd732de0e51c23646a8dd6cce5b2e2587a8c129a4d4928e51c632c8a91117206fb6672d9721c21c3bc2715c65c3445e8b924a3ecd9ae666ca717d9f]
private def s102 := R7 [U a81 0x2b4a0358b8384ec390f8 11 0xa1a3e13620c2f8d111f32c60b2e10f58c47cc1a9e0d657847c8d1521963f90eb388f82b817b061fc8f99611f32cb919723e6092e151294b591126a2fa5cc5eca893550419ab1a1e3eda708a93f564a894f65c234bd888aa250d6729c1a25c8ac91133537]
private def s103 := R7 [U a53 0x5a10830543 13 0x10928a5a43ac668bb58c7f088b8e2bed3a7e3ee5acd1ade066ac63f8c48ef4fc3245c8d12d6b790e06a8a34246892539428ced1c62be758ce1da3bc10e84931394252b195f3ac10d53d450ef4fcb1aee4b8c59632263ac0b358db70868fe19d5f0872c63ad6f71c27e2be58e130dc57cb1bb610d4fcb796368c3b4779252264348fad6bb96e27e5bc2a4425351debb819d772dca7]
private def s104 := R7 [U a8 0x545204c16956108 11 0x6cc35478b0637ec5877d8364c5659716316152c9fbce31664c64cc598350469ccb98b52c9d9315bc1e62160f93f2de0b99713b28252c9f879ade2b8f39a131a4543c46aa7e5bc7767c534659110ed19614632d4d2222b85ad25196444771fc2969287890d2faa6875ac244497]
private def s105 := R7 [U a38 0xd52e4b0 15 0x2247c87c8f329c30cf996717c598c58749d72ceb1879a764787a8f30c31dc5983cc70a760d159c439861eab191e020857565a115962c30d7517d6f13517613c334609571765243989a98658c4391e2ce3e659dbf05776c2eca68b52ce618be2cd5f1091e63e423cc59ea4f81aac588aac60cd575773843345dc873d53f]
private def s106 := R7 [U a31 0x801c1615c0a0300b0 15 0x1361ec4b8830dd60c1623522b8f314a364e113d2924d44f4a49a313926a3258b74cf39ab30c849260a124c418c19362184d880ce3aa2484b49865dd5b03b89b30cbb1830b92962e70789e93529603d8315c26c5bab61093a42aced2ec5f07b1e660c344768388a53841c4ba9d23cc9319f0ed99f10c49986ad8424d5159212748ed2ec8f]
private def s107 := R7 [U a8 0x1a1d0201585c109 15 0xa583847291616c5d8d357c58cb594b4bc24247c699165ad67052c948d122238458972af8adb1e47dd716b13b296af8a5a3e4bd970c3276fb8235891aa2723145c95b1a22fc768e130c33460a3a14b3ce65d6347c11630d632d697870935163534a08d3ab6c786e15f14b75cb38be2d6282b395b30c22c5dac61393ae7dd5f1392ba58d674ec07,U a74 0x161071b40d04c6116c 6 0xc73a605e1fd6f3561de8f8e3]
private def s108 := R7 [U a18 0xc82c0ba31151 17 0xf62b44b8913c404f23d371e26083c92f2424e8608b53443cc59cbc9e21213f49f8011a21ec5684fcfd25c4e8b54349b9923742429b8f1364132868b195b4dc1e23144ca1a0aa1ad373242923153721a6e8789b224210f182ba8f118a13e2884d8362423043f53419c4b9326a97605d98a37468a6e132344648c543413a39460a9a264799aa1e6316688c523cbf,U a82 0x12b2f8ac358b8 5 0xcd1fa3949290d]
private def s109 := R7 [U a74 0x16d 17 0x434a294f0fd2bc375092263d456489878a123d5b914f2264242ce6f95e3825fcf514f1312bc275092263d45114f2121be578f517b44c3f09895e1ba8481597b44c7a932b88b39070388474d4628fd1de288e884b23a1ea1f5eb44610f0eee08f69c128c888fb73c1583b825877704bf8fb6cc3ec87af63bc990719661662fc8b0a7b9e5eca31d5830dd1b229e17e60d1d1ea44ce31d25e83bcd50fd37c44ce91c694817e2bace55c2cc5d98e41d5f]
private def s110 := R7 [U a43 0xf02b52a 15 0x176524989130c715eb18a39491495f43f5692e62722347e9352a2a0853c3987b65ce783f5a50da62c6352c24a4555126a9b8a094b0d14dcaf167141296b19312b287853c4387759c9b8658fd29cbf39428252d4712e31cb38b28b922a2fcb393d4c460c5a54753c32c178b38d62a253c7f37e5bd631971375bc54547564df18b2921ba5a4989152bc4d4c717e41ce909889a9312b2539ba3a4fb]
private def s111 := R7 [U a20 0xd5 15 0x18a2c423c51d071772d652ca7b7629e51e1b1472eebd88391f2ee4ec4f56f28e53c3b06709eade8383611e41c41c6b0761ccab17f20e4d986040afe5ac3f0a619c479da1115fc15cbf9a714c5649085691105c4c4535ac58ca396f08752d07324276bb94709e9ea4749dade17e5642325c93115ea5a9e47cf3]
private def s112 := R7 [U a46 0x1b01c5c548480bc 16 0xe62cc2f46891632c37c5f8632ac10e398a310722c6585c4510ea2586f8bf24273cab7ec4dc16a9b9be156638508b51da3a47a96e4d91b1f618e18c43d9739e20e458e78632ac658839872ae18255c5e8e52d23885588913a3b5352da1be6285242b1567ebf615e27c2bc4b0f118e558cb5ec4dc439570872fc2fd070ab31c9b2363ec43,U a48 0xd366182544fc 10 0xc1ba624cd98708fa2fa2cb1628abc82ad8b31260cc514106e8eb1c2c5aca5e543]
private def s113 := R7 [U a4 0xa42b0d43c4e83d0ec 16 0x1a720e5acb78a694927252c9aa5e47c73c97a8e2c651c544a0af624a4461b15f2de51cfb2160ac4315f25e51cb78762be4bca396f14c4f49a93116b11e4bc3b09514c8703b0a6538a384b0863f824443a3a16216a508a733435658cb514e709062c604b0b6b1a5e0962dc43883986af9470850c5444928d553c93]
private def s114 := R7 [U a21 0x4f1405b0951610c5c15c48148 13 0xc197f1bf14160cbf99743c3246294129a5652f0cb961504a4aee15e58cbd9b721e0bdb1658cac8eb4bc9caa22525ecc18c3b1619a3ac87ac6a48668bf21e316df8c5ba62c6c1a9a35e484478e91593ed3d57c3d4574116f398713c3389715eb1815eb19392baa0873caf565770f195e15eb197b57d37,U a3 0x3ecf43a09d2c13d2e91e 3 0x8f0dd2ec23cd3]
private def s115 := R7 [U a23 0x29139 14 0xa3b5e0a6bceaf88767cc78ad9391c23ac3eca798f35e4fc35462b3ebb8d79c728ebd81ad8b0d5186384a11f6338cf91edd82b89713912e3d86ed8f19dcf0eb19a19a238668ae21c1e45888727a1aa15c4399a3d826c6b1595e47d8a617b354858ce1d651c8f64c4449293d13d574a89390ac9aa3252108758d07,U a12 0xe91652b 6 0xf324a4d4c51da222494e5]
private def s116 := R7 [U a14 0xb22215b531304f8ea 19 0x2bc5d8b3534574465695fc11e598c755cb084657f075a7e43d4d13f55cb096e29a2f65c45c9792ee5ccad96b1925850d14d27e8a9353cc22a9f94d26e8883946eaba15727e628dd1caa693522a9c8728dd41c232a68364d51512dc79a1a1b25453515727e2ae584b72228a92a21a3146e91509911e9c88a9392a234c53c879761372bcb335429e538b33cc5747293541c6b,U a18 0x46d42488bb31151 5 0x72aba2ba5653f28e2ba58d35]
private def s117 := R7 [U a25 0x26488310d4 12 0x27653c7e842d4f1ea5197213f474a793b2d41f65c85c8861721799721647cc10b91ea4747298a16a2e48591111d2f469c7b0bd28c799b225e3cc838b197730e41c6b10711d28c7985e15c1e62185765c41c7992647cd10f508fa3a2e47a9aa1723d4d11d21a232e6c8e91ec4c4f30e941cc9,U a52 0xc150d9c5d160 6 0x29a14ebd88faa21635dc539074d441cef]
private def s118 := R7 [U a39 0x1985e148284b04c0b8 11 0xf31aa3246989f8a329665828ca5986326698f31d63b8c18b10a6a9e5bcb599a11ea594e0a31393f4cb07e9963ec799ba212748a595f3ac8706a96f53c5d4748dd21c4d8534cd1093a47a8d916f374c305e8b927e658bb07311e5bcc33ac27e5bccb166798618330668b15d4748d196f336acbae1c71cc6194f6ec3ae5fced1ba3c54b34d57]
private def s119 := R7 [U a12 0x420e81652b 13 0x4e43d466a9a1395742dd4d3941e23cc7098a3d472a6a0cb3c44ec669ca2f275a4a09291acd8759316244f829ca3196619da1ca3ac4c83ad4d24a51875a223cc2fc798eb15e5ba7e0cb39432cf11c2067444518993b50f07294d28c2ba728ed32c7982bce51e6384b747c12ecb8a705f2dcef]
private def s120 := R8 [U a71 0x671e4135b46116c 17 0xa19be1c6a7850d6f1c6928fb0a19be1c6a78789374247d8b78e34945116f16622643cc717e1de50ce317332c296b68a5aa21ee41d431de1735b452d512863bc7909a4fc3bc5f9fa44d710e30f560428a53d6d14b2dea89431de3c84548d9be32c5fa7e2a2494fd226dc90e26e5145054314552cac877ac211d5bd510c726e1fab89591255854f16f23e3dd572643bc7e8b9ada20ea1a520c51965cca1ade1f32264189b1963ac77b2e2e68f8638bf1ea3bc22a638ef17e4d8eb196d584383898e4dce357c14f31c658ef47c37c3f91f6ac4dce30df3dd4d,U a8 0x43cd639ce256508 4 0x3349892f0b28b13ad4d]
private def s121 := R7 [U a3 0xd02c53d2e91e 15 0xb097728e4dce70798e71762de5b9361762dcad07796a2dca10ef16b2c62edf718f81c8397726e59cbf09caba1395748b0b4aba534aca4a629aa0a392610625c7b3bc5d87796f2dc5e85b97726e51ce71f2688284d5115344c91211672fc738264a08b53544e8f13ccdd,U a1 0xeb49cde 6 0x2fa17e2dc8d13a6a85d8d915131cbd]
private def s122 := R7 [U a2 0xda2d95f458e6 13 0x2549a93d1ba11a2f2664a4a3a4d49e89fa826a8be8c92322325653531417f26e6a93d26a578bb96318a4d4bb0dd31c11a284a09aa3749e935274142504d50cf3749a90a2d231cab8588565a52d25f4d526a628578cf27e6e8f29c83551d26a0dd26a428794e551]
private def s123 := R7 [U a37 0x3e8b8388e63a8f2244b0354f4 13 0x15715751c2929495923a5349aabe26ac78ac8cd47c564b596323e5049aade14730c498870a394d30c62d6523aaf8a69412ae51d8f0cd47c14b2ce43b3e2ae619635bcbd1571366ccb18a593729ac58504a497610ca385715624d9f157242c78618a5ac6b78a093547cd5]
private def s124 := R 6 [U a81 0x4e0f9 12 0x1aa3645988f9be38c0de4d4d51ca24a6c8b30608d919a8e91b23e6f88e9c65583a4cb1c623647cdf2842a23154511b28a5845d8e316619a6fa3a23a8f8a6945484dd0668dd1ca1baa6a3626a8f85b54549541]
private def s125 := R7 [U a37 0xb1350f4 15 0xb68909fa2dc534c526a16e3447a8a896931411d654951393d44e5350f523a628669aa5086a88e98a28e7a91a324544b787aa8e2d28f95623e292478978cd0ea2745894206f26a9e92f19a568a3966314b53840951a24e89aa6e2ac424d53843849a9ea1322fa2acb0a727e9ba2da1422ccfd2a2242629351352a23f4424c5374494a88929fa25e484a9344f1,U a63 0x52d85 7 0xc51aa2267e8ed26a23ea28f5]
private def s126 := R7 [U a12 0x108290f4308cc3cd2a 12 0x6721e53d6714e34e19c1f92e39c2c55706b0588af28442c4d4bd1622bca71353146891615e15e539060a71cec5853b4e49a5e14229c688eb1a703e0ec9309a9421ea4a8d122c2d4588a720c1ce508d12ec157534f509714e9a8a697d4f476a721923444a8e514a1665a8ed49499,U a52 0x3056b5099c5d160 7 0x12135ebb9073bc5348698a12523eb38a6aae41d51]
private def s127 := R8 [U a52 0x992b0c06496a5099c5d160 15 0x7b16316318c4a4928e518268c4b78c2363047b8d524a2e493096fd83dd6319329aab9676cc59d830c99f123e6ad632c255c1570dd631d62bc9308d890be247cd5ac65843245c94f55c50d676cc3ac638b934629e3ac330eb18c116b19612ae59c4b046c37096b18af1d649bc635667cd18a19260ed2423748d8e5172b18a7af655c7b7edd701ff6ccf1bce74cc1b4e3dcbbac628651d610b911e126ed82ec65b667ec6cde353d5717b1b753c45aced78a89612b22f662d5718359dc3,U a4 0x524e93d0ec 4 0x2f89798625ea78af]
private def s128 := R7 [U a85 0x2b0c03c0cc2f0e4 12 0x418730ad1622e43dc4b9573043045c8fb0f70d64ba6e1723354114b28212eaf9372d4149474a29132d4629ba4d83ec6e90f13f1ba4dc87c4226e43dff31444cb5047d4126e4b825d6927e7d972334a30f70d647c1ba7b835a6e4d89b94622caf,U a49 0x660892a0c8420f856148 5 0x418fb02f08ed78418cb1f6a78548e51ba3acbf]
private def s129 := R7 [U a28 0x6c0905a0a84c5605c0b0 14 0x8a87096a2963ac9e9861863adbf0868f5973764d69c31e4304bb9fa6041f0bbbfe6fc6f1870e13b4294c0a125043f17737e1366dc55d77061b0e69cbbbfe2e6df85e1872e66185c9d65dc1f0f58ea6fc2e460aa21f82dd771fdf70d1b261612cad99ab1029d9294e18d11fae98d9b7668d8719f0e13ad7b3065cd1f,U a47 0x18b1dd85659602f94e 8 0x98ada5854b28e24a5d551125226a7949]
private def s130 := R7 [U a48 0x1f9770a8540fc 14 0x28a4d41e2a69322f26888892950426a608e50f11c65793f494252344870549263ac7189617e119da27e7eceb9b328e4444748d88d93f6c4ed0cd3562bc514a68ed46c9faf20dda0e3565f99735e8791115f46d410771f2314218e50f11c65793f4944c4c586293f1b269c839471692ae5b5d51571ad32e4fd6d804a1033142d48778f14943bccd42437,U a53 0x52ccb584c037942 10 0x116265791be344a794d1da3d454535]
private def s131 := R8 [U a41 0x2a4df 16 0x1094547a98e204454628f5274274ab13715640679c5149ab961ec5350743c2ad1f23a15a8489c85789d4544e51f0cd47426456a12e18c393709d19a3f50f09d47c8e856a12ee87a26a26a88827ab796127441c4c98e2ac4e53745426465a3e47432c4ca12d48668bb0af19a17632a6e1394d44f8951a229661c9ba2a0d1454629354448f9092745143f4a290927462c8e8c52ec8110919a2ecab63c32e6b45da12a08564425610ba624a69462124c9111693f50d,U a48 0x2c4a9540fc 6 0xb19e20b3424929ca172708e3]
private def s132 := R7 [U a49 0x2c164540f956148 13 0x688bd172c197b09297976c37472b7e37c41c4791626a49437d1d0b51724751520c3ec648dd30666c37cab2cc11eed83fb7e3ec459263665cc598830e524c5f025b6660ccd82f8bf88e498478ef2ac3762c236b688dad258412970c8db2e69cd7ae61723444d49c9062cc3949362c36672d7376c87,U a69 0x1a9641784ad60 6 0x2ce1cc3bce39362de758c899358c5cd13]
private def s133 := R7 [U a50 0x18488681645e1142c0ec 14 0x2ed9702733664cb59c60ec22c6702717e2b8e183b0591ba0ec7708e1162fc5759c17938c2b9c313585c2ea71bde73ceb9c755c2146eace53850caf91629d070e7c2e156cb9d708b0e128c5705f8aeab866d6f0e325264cd9ad65cc28c59aae1c2b394e0e122c558a341d8b,U a60 0xa9 4 0xe30e35a4788fb]
private def s134 := R7 [U a16 0x274ba2991e310b0 12 0xa398a34428ecf91e27c9f90f1390ae1d25649eab627e21c7f0d526e4a4eba8e6984dc1fafe17f2d274aae13e4fc6720e5d83cc83ab260c3f479a424f4a70bf93f60c3bc4793f75cb703957f2ec5395b0ad916664b18e567c1372ed5716ee784e8bb1392822dcad9b2374670d90f33247f0a74fcbf,U a25 0xcb525784e108314d4 4 0xbf83d47717321d2f]
private def s135 := R7 [U a0 0xe6 11 0x2fa5b44e8ababa0d91c2979071d25a8708d92b42dc608544e10b297231cd941c5e42755d28279814ebc99516a6c8e14bd1d1b53163c49a839cca94e14e2657917d1e2ae98aa688e8708e925e5aa7a19e1e6c58aeb323164e862cc912f33c7098e1c255c74ade3c4dd,U a37 0xb9388e63a8f2244b0354f4 6 0xd998b2c621cb791f]
private def s136 := R7 [U a41 0x3b0b43f4de 11 0x668e51daa28a29294349a89b823c7f23e5b8a491d15e538a290d43c7786a90d27a19aa28869ca44ad20e5514768a8a6a1fa5149aa1e4445451d21a0c3aae5b8af46d3103d94e27c0dcb70a716e5782bc4c8c55146aa1e0af5151d072a8a5a50d04487b2625b8af46d4d]
private def s137 := R7 [U a63 0x5014852985 12 0x46c4d43ac7a9fab189aac22be5ccb396d2c631658cb39d62c61c6b4a2622a7a93153416d585730bb1b22e437c748e35a42b48d9f64dc2bd7359c4dc5ed670870ea5ec9aac2b789b90f58d4505784387a9362bdc713716617c83b161f641c10eb696161ceb5bc0fa25cc0a6e43d630c718278c44484a821c69b8849f6b38758178bb1c6898f505705e2ed0957d51]
private def s138 := R7 [U a80 0x4d8fe270f06144c5b0a0 12 0x26e3ecf58b29632ce585b308e65c32c5d832c9c9d62ce4dcb52fc2cc3b9ab27a444c757c3ec878f58878df6cc2399754413d3acbf57c8d0c71f629643c7db6606e1dc4b82b1076cdeb0e31be238728df0c71be0adeb0c71bed986f88ec486f8c70a716631c4fcbb6cc594a782b16529ed9bd61c637c475441393ac5a97e0e33ac5998e20e5dabe65ca9]
private def s139 := R7 [U a65 0x3b0c83e0fc390f0 13 0x1a237428e5790f3a429c839da13658ca78472e643c58ca792e29e21c52ca794ecb9b706b2de10c0ae1ddc709779caf0b4a8a58c8494f29c544a290929e4f8a79469b823eb4a8a2e6734d19794745850929ea3857c3045a9214dcaf11d16144ce396329e538a359cdf]
private def s140 := R8 [U a45 0x2e0f0615726a089268ac5814e 17 0x8387d8711452353515229e7e83c4491351f4c08cb5445bca38c720e29251c838c785c31c370cd1729bbd61d63d41be878eb1475143ec715446ac7d8a291a1c5350b38a4b826ac8d1c11e2495691723ecfd0eb1e237ca96cc544988f11d23ec8990f053b8677cb7a8e15170cb7ace2928381c454aa24d53709aac61633f49aa8a26e5acb196754446d4917753e0710f1f628e3825a41b0f646c7d8a29251c55115216751437c748fb544a394f2927ec46163152b68a38a70e22a5510fb4d5b311c53ca493514f3f437c7aada20ea893613525c3a47595e2e610c5cd4737c26a6e94e41d97]
private def s141 := R7 [U a47 0x1482e191612f94e 12 0x18525c17c4b878b4219a32d7735e608658c70cb18ec2889aee6bcb30df21247c909d609b31c5f90f374344668cb41c1964697d1421423c4d79821ca31c3946598239627ca50e525d850e51d232c66aee21e47c909d62364346391f21e2fcdd08f9ba34447ccb19a838ea0cb1ba5f84b88d90d3745f9be08f25d0f03f89b26a6e8f121e638ef08f9ba344658cd41c3f]
private def s142 := R7 [U a1 0x4d95f4591e498de 13 0x34ad08d2969654695590698e16cc52da51375eca8afa08d694a8aca2ce55c6bc798c719e34d4726e16e3853f296948564678b72ca16c36b1a09b28c36b3e2ee638b68e155d3903ec5f15e5f8358fb23e4d8b48d92e5411770d319eab8a8a6e2fe3cc638cf1a6a386295152521,U a22 0x5ec6d3a8a231939 10 0xc315e2e54f2b21e69d9aa34c6c8eb]
private def s143 := R7 [U a3 0x344da3791f 15 0x31c5c8bd1922ae314609e605a8fb3045e8c92e4296ab92f28e639ce0fb45458ca59672b65849e8bb2d4314c11150a082577cc8aa2304909221f6494a094a0a3aba5e4d196a494a085b41a96a7786305f2dc494c52e42e4494c52bcd50851e64bc4bcb1192304504a517a15d15d2e4508ef1060d48f14627a4fc508b93cc978c12d4122294ef354f1]
private def s144 := R8 [U a41 0x1382b0ca2d9103f0de 19 0x83ace53c3ad4708fa0e525af0f526a1314d4331351ea37b0e0d55a49c96309cab2524a696307c41ca48de06d62c4c90729219ae61ea4d55f0a30af65c2b2544888d526a3d43ad9708f19c1b8872bc5341b86710e6f8ef51c3bd770871be3bd571111110aca2a47488b566fc6b1512ae37c77a8e04745488ade2b211ea3a3e6382f90911217a5445ca2a2cc2240dd151351daa68b37ec265bb0cd2523bcb48b92a2524768fd5ec0a298828a2a222264b31ac3f44c83621a4a4cb1692ee29253c33b4e55c7b29d4b,U a53 0x3056a5d16037d42 4 0x334e51c616a2a4ed]
private def s145 := R7 [U a54 0x58142531103e0fc380cc390f0 15 0x146a294d2921a229c84ad20a18f514e08dc30358816d4c49311611d2535476a4226a391126a2b88494aa88a494f4e4434254529a22de50c1dc8fa8e58d0905644964c669672d4424a714723629ac485393ea7ad227a2cea288fa861095154729213934453a9ab99ba1473f4a690d30e1455bc2cd4717668822652aa22c6bc8d115161ca714522a4d486a1229227a5149aab25a829cdd19a43446d4d53d37]
private def s146 := R7 [U a82 0x4791435cb8 14 0x60c9b8872cec386712e55cbf09f1566f86e8df31c3a472818d512867188a8dd1d21a226e8a8c1149374e31be32c63a9e5788391524a4342de558e91de38d6307e9de182454df15ea797217e31c116494bf21e718b696329e6f8bd96d0e2544a19ca0d91d25f8df3eccd,U a1 0x3cd1f498de 4 0x2cccf0639362b4d5]
private def s147 := R7 [U a69 0x6a5722f94e4a960 14 0x1ea3463ec38c370e6bb84f88f97631ceb07db261f6d59430c752d4f07194e31c5dac618e0a78925448794e4dcdf1962cc9b04fca70d65bcdf1d638d130df1d611c23438cb90eb28c7d8fe2e63aca79137ac4dcd19ab0b352cb9b2e1d65dca796350c1f665c4b9be23e638cb26c7790e17b58c4dd4f22629e44ca302389918a20ca712e4dc9b06f91f52c4197321e658eb0fb14328c659c612e2f65dd4b1775cc5dd0f31c5dc4d9132cc75]
private def s148 := R7 [U a49 0x63488590b0424f856148 14 0x74cb9bb60fe74cb9b7e3e60cee9b46192494788b50c917e3c45a92121eed85fb465182fceb9f33a650ddb34617edf92610f0ec5f91608f6fc6cc8b2cc5ccd98338728ef0cc395d30c75ccab0648ed19a3649891d424d58538661a72acc1ae6518584e511611edb87f0ce31c930dc3a65cc394199736fc539562e66cc8b0e524c5f]
private def s149 := R7 [U a78 0x358c2338e1390cc 12 0x274399292ae59c4b857c1648f93166d671fc2e429c8f94a14e46847d872ce29c8720c25c5395706b4dc9b05c91a26457ca590f26e5891621e2345294602594a5f85293910f374a693126c4581525289b9625f9d610d28a6e83d6213fe4450f28cc5,U a73 0x3f4040d19d13184 7 0x7194e2bc3dcb30af1664182bed38ab95f62cdf17e2cc9b]
private def s150 := R7 [U a18 0x56cbb31150 12 0x252264798bd15d2d248443d510f12a2a0a1a17a2724a48caba2724656d21a7285fccface1b25fccf8bf55c39e67cbf15d2aebf8af4dc55d4b16726ea085b5514bd250a71f61e2e69ad1294344e478ada26e55d5d4d42d47290d1670b562c869a22d243c264b53545c4799b216a434574bd31d3d,U a45 0x137439264594f 7 0x1631452c6a88b1b5628abc8302af8fb54415e7da8a8f913]
private def s151 := R8 [U a87 0x5219c0d1841316c28488 15 0x32a34e72cca9320bb2c42b88d08d2641f87557c654e199706e44c9f8bb2f457c1f88d0ae1d458a9a1a7396654990e30e326438c2d0e31d55f29a3722342ec89afa5e8721c629a264afb421ee38d591bc47c7b8e30f71c6d387188f8e30fc47c718eaaf855ca8b722b25dca0b961fa3bd950e357c990f75348100a8391021bc46900a82ac9612a2212ab844d65282565b90e311f17638c991092262887185aaf82b8b104e0e437844d652ee505dd372003594a09597bcbd11353535]
private def s152 := R8 [U a71 0x581e5135b46116c 15 0xa7b2e6ac8f89b8f75bc65cd591f7741c6cb9ab23e2c2b79620f75e45259714f6ac4956f0e4314a18ef1fad089294b26e43c7daca17b2de52cdf11626e9289ba9e3ec3f0a593759447c7baae584b78bd89f94b594b088f8f755c43c9badedc838cf98330a6a58f121e2a23bd371f6b8814d4b21e3ec3bd3772c990a5aca5dc26eb794b19334652d5715753d7114f10f55ca596f69c27ebb99319755c43c9badedc90e28618a14d4b0fd4dd290bb8c726e719ab23e3dd4d,U a53 0x4256a5d0c137942 10 0x3357b16a36416518a47d512725250919a728ef]
private def s153 := R7 [U a41 0x2b4ca2d9103f0de 13 0x1450f6b48a394f13528e28eee98f544afa2a25219c538c72cc26a8a91b226a681dea384e846ee8534a8a2a44489b1e1ea4d5a90e28382cd4726e06717c47843996578889de1aa5946288747c0350c2bf88d2224e8489ca2226694e0df51c9a91131d4b0af20e20e2e8e293913111241d651aa2ca1ca5e8d51bc41c5d096b586a8868ba26241c6f096ac85dcb326241d471074d541,U a8 0xb96616856108 6 0x16310e17624c459d69f91f]
private def s154 := R7 [U a18 0x140520ba31150 15 0xa595b2d62b683852ca09de0e662d075dc1c333edf8bb306ae8bf99f21eb48ae8fb58c21a3c5bf21ea886995116e9e84a4c527a3946e860d7d2c231d250bb0b760d5d1615ac7da721956fc8799f50567077ce7aee778b18a6b9e0f614d9311e2c683b3e3661075749c9215dcb38c1ac6bfa6e29658cb58b196b5fc58cb5b6e4dc2ec0d65cd4d6fc4e5d359d2f]
private def s155 := R7 [U a82 0x190a02fcac358b8 14 0x6e8e905c91d2265386e95e2fce31761d23f4c70af18e758639de0d91823f4668c73ac7d8106668b923a44ca718e718ef1ec1ba638718dd1d21ba4889b4c41d2a79312bc18e06c19b3618ec187b0c11a2499d61ba898718ef1f68e8de09e99a878a089924a3346597e16128e669f60c7334659d60aca2a3049c9c63ecdd09a9ba32c669ca26a748638cb3bc87]
private def s156 := R7 [U a31 0x5c4a0300b0 14 0x33eb88609654a490ac65a45b43045c9252ce2dd63262ae8b1ab62c6ac83c4d58b92224a8989594f41bc4794616e1fc4784f4ae8d93846e8f11bd630b14242b2708f11d2b4a8212a28c7483358b16d3de2bec59860dee386a8ed1ba3a478ac69e828d8b38e14661a6a2ca98aa20e916228d3555c29c2cc571772ac7983cd773de57c5f09e1e647858ce11bd4b,U a14 0xbb439314f8ea 5 0x2da9a82c6a8a6a7e8354b6aa24d51d]
private def s157 := R7 [U a54 0xfd380cc390f0 14 0x438214748fd1dc43aee1392be8d91d59c46d3708743c0ce21caf47c544e789aa1229a8f89aa3a7b82e49c92917c3746490e5382e5692a2514ed83dc950f93446483d8a5314af03705299a274ed8ce1ee5793604dad2534a51f24c4136528f964c0ce2589b6bc4c45f62c5348e856857a1a4248f90f5145342d7098332e664d450c918ab498146c40a0a51d5bd772dc2ee8d91f23a10e13c4587f2dcb3,U a78 0x35cc2338e1390cc 5 0x22c2fc5c8b526c43ca3]
private def s158 := R7 [U a21 0x57d5250149 14 0x15f17f2eed59931ab5ec18a2848f8e62fe4793715f1d62f422c29b06e1871cd98eb5fc4dd7764c276e18519834a4be9375ecaf17b3262fe60dff0a1106578ce1c73b64d87aaee2f69d8c309baf62f627814c45a52664b0b061425195e13b5ecbf98319dcf075b0219a4f56d17511217c75a3a2ea48466aeec3823a508c51f6e38ba87090b4dcc29612f2bb87e9613ac2f2b08f34ed6f]
private def s159 := R7 [U a32 0xef378ea368e6 13 0x2744191f125234424a909e94d1fc5249e91a2a56d14d2c616aa596f175296ababe29a628a59fa376634214bd98d1fc5bca316755c7eaa217b0c324a53466b3e3685d8a899aab85b4bd98926c469352d42828e8cd3f4d5151222534238c495f1fa4d51f15159c2a2849420a893ab78b797d34e5c89aa522ad3132c18a5441b8490daab97b0c52a25185c8cd3f4d1]
private def s160 := R7 [U a39 0x5a5482c4a84c4b8 13 0x4848f8bb0fe5bc28258c570fe1ca5d96f1dc2de708e51e2438970629c27d815ce1862b165f43243b8875bc9d0648ae19c3b9721c247818a2e4570cb21cc93c4eb08f0e11521fdbf07311e498bb0bd9635456f0bb1735bc870d995f17b2e63fb7e2ec5451f2de3b89730c3ee6d44b973354758dd0862d24e51f1265bcf3]
private def s161 := R8 [U a53 0x6c0ad670983016b5d16037d42 13 0x2070df316318c98b799f62d9714f14f74c0f765cdba9e32e6dd7784c5ad931b733eb1af60c727a4fccd14a27e4f47c9c2a1829c5f0df0e3306e399f3b657829d973a678cb58b3b2650d4f11b24238c5646693f3dd630c730689bd60e5236c19932fe2d6e39db07186e17c444a88d51c63349f95ec583554729acf8718830ee1855ecc599359c538c71eea791370c4345a8a71133626fcd10b5889a8e4fcb19c2395090c72423647c8f714ea78638a737dff]
private def s162 := R7 [U a24 0x5217926108 12 0x7d1d24c416c1b89794b1fc69956156618b78eb1864649f16f0c31fc4e50b2b65182846697d2e49496109f8fe60c8f88f983216efa170ec74c8598323e558a094f11f2169fb4e07f79c52d9f0376dc571690acb4661cb5a7e262a7850892af24c54b5bc87,U a10 0x33cef 5 0x2a41de33a0e0ba1242cc673cc2a4c1]
private def s163 := R7 [U a75 0x143440fc 14 0x1490eac19292be5346a87299628a222988ef33468847c5283947c90d4a4b917a6587a8b93546888f8c71aa6f92e11e4346f8cd1aa31c5d483949107292438630eac18b09494a413f32c63a123ac7a8cd57c1d2658cd2f4b509709726e08241ca48a21d58307557c28a524bf12e4dd29234292848aca8a5446a84d8d537ca1,U a55 0x32511 6 0x9b19613617ade2ee60c5709d113544bb]
private def s164 := R7 [U a87 0x7029936521851316c28488 15 0x1073425c438cb12821fa31477ba21c632db314f6548e8b794f1d123ab895f0fc3f4778ea2f425c7b90763c6e4f49d10fd1dea08a7b2a4027451d11d1cf19625c5157c3a22c56528232a7451d1d453c7d9e93a22c4a08a087e1443aa9a0c51deb29512c24c8bb91d2be2be584a78a21d4744ca91d16d29e2883f0eaa68b0932d08e891d2be1ba41c510b320e3a8599072646cce89955357d10763c81,U a32 0x36ce6 4 0x4945bd1d1fa29a3f4e9]
private def s165 := R8 [U a62 0 16 0x2ae0f54c47ca8a46c524b0a7e0fd37c284e91de38c494a48869251a45244b2b21fa3dc748e31d44349290eb889f94729227e524870e31d58305c9c63a4bd0a39be1fa778e34a56906f2e62fc2cc8390e2642bc4fc838961a441dd113120e43898932b88ee9832e25e8988b49121ec599074a5410df43c2120dc25b165dc1c63a531166438af3ec1af3ce838909f223a495690e3455511612d2a187ca8220e5a5490e34fd5f,U a71 0x14f675e4135b46116c 6 0x55ca19c66ac22c7da3e1be3ecf7]
private def s166 := R8 [U a45 0x6a4525c888268ac5814e 20 0x524e29b334276829d4b21e3ec9bab2125125834495b334276b061491faba94524aa08a89492c229e52c4dd512922a2525c5151292be87e8ef75c484a4a8eb28a8949131292fd8a2949714514a4afa262525471495dced14962434a628a594929eb68a593754477ab21d61de988a8a0ea0b5a0fd544b09491310dd54492949594544a48d58b91f62925460d151292e28a89496cc544a4afa2a2524fd898949714544a4afad68a4b42c18a2931292bb848486afa6b5473b4544929496245dcdc97d3426a85144daf65b4344c52a23bd5911426c25d970970ef6b4cb89a18a2a4778f2152315131a2282544a29493f481022cbf25c1fa6e8f11de5383bd4126e51d0763c1dc1fcc70ef29c4dd070a725dcb,U a22 0x31d39 8 0x79c370ee09c335070cd1d651866a5e129334f3]
private def s167 := R7 [U a19 0xed 11 0x7e4986f09d1ece91250f61bccb2f43f49292f0930fe1261fc8f3a41e4d130c2227487d8b5334b714d26a16a9e8b7a3a7089284757730612529ea892169ce78f61471ec1fb2616d242444fd1634749a8499ab4952f01d4b2985544fd29a4d45bd252dcc9,U a63 0x2fd60071b40d04c1f184 10 0x58431c2f5bc505470bda6e3f9d61373ac7b9b226244ce90cb3bc44ce3]
private def s168 := R7 [U a87 0x67434131845b089 12 0xf21ca1b8fd22617a1ded392929aa385448d28626c7783c8371fa44d350df18e3bd4709c08e9a8a18e226c7e88e8f53bc8109b07796a2fc5c996136638719662e83bd1f09b5bc2bc639ee166718de05a93628c579be13726c5198e2cc26c26c45ade6acbf05f91632c2d8a338c3348e8f53bc03,U a33 0x44cc439cfa3b8f43f8ec 5 0xa8a9e578a8a7629e344cd]
private def s169 := R7 [U a51 0x68578221502c0ec 11 0x11cf714e25c5cc9f96f0e123ab088ea9213d16f2f68ead23065bd612b2a3822c49b8a1c2c88c108f3dc28e4587b9261baae28e5a4b095725c4b1732de58450d490548e1286b495951c3bc4789e88b1e224c5d8ee2d6a3aae2d20e173d5729c5f,U a71 0x5856d 9 0x4fd1d2123d427e8e9091ea3bb0e0f55244253527eab8658bf41c2ecc7]
private def s170 := R7 [U a57 0x444fc 14 0x14e2f428c4e8b532426e5d8b916a6a8768cf9310522b4a733429c9b9b21462965142de585452d2d58f20ce1e58717710e44c9d18b10e26c89aa22bcc71071571075ac5458726431c83a8222c2828983d9365399618e1ec518cb0672a24d8439166f84385daae41ceb,U a76 0xd3338c93f0e43b0f0 6 0xbf0909ea5148e9ba23a2e4f1]
private def s171 := R8 [U a73 0x2694e5819c791b413584 16 0x9fc0e2389b1dec387e96d55c83937077b16196a78eb226cb8c08a7949151714769113447e91327ec48759151ee55c5cd9726e41d8f1432da474768f916162447476c1a143594768f97a46258f222bb8a896d2863bd590f73d61512da3f6073d6238718a31963f8748bf1962ae6f9361d638d9710750c31c5f8cb3bd710fb2361de638c389732e29620c4b90f31c44c3f97e4d8718f72cc44c598e318e518c397332da7,U a82 0x454ad358b8 7 0xb296f17e14720e6e8a797e728a093714e2fce309a98e38ce9]
private def s172 := R7 [U a58 0x16d2207c 15 0x13f23618e3dd4511528a3f437d0d5a431c658bd1761fa4248991f20e5a87e86fa1a64a820c720e5a85d91320e64abe10d29c8385bc539061131ac5388995160ca38a495728a474afade5985eca1a8e29ca3176638598a095e30e504a738c15e29cbb1c67b9ba20e16729ce306b0af32c29c831cb2ee518bb31c6fa1e06713f3dc878a72ec598ef0af37cfb,U a74 0x12b2f960071b40d04c6116c 10 0x31cdf1d638d6d06090f2366f8c71eebd8638e350c2ae758f53f429cef]
private def s173 := R7 [U a20 0xcf3b0e2368d4 12 0xb791e2745c87d8b52f42e50b03e91f262948b9121274c90c908714f28ea68bd3c4564a49191924e8b783b47906723450876232358b78f64789e890a8e282b793b2969498618a2fa5bc9d14b27e948649725f8478c114628e5dc7b10706c7d85dca39fa304928c5a0e5e856856a0e2526099242caf,U a13 0xf543cf23212a 7 0x5faa2574c50c53846e8c9]
private def s174 := R8 [U a63 0x19d0d44c1f184 16 0x3a557038d472ee8e9892b2355690eb16622c419f60fd64486a6e43c5dc3a2564178575bc3f8e33ac898c78a4bf66fc584a4b4231e292fd9a18345247ecc7b7e686251fb31e685dd1511510b4469a108d565ad1732debe8899aa1d22d47e8c71723bd3521d711572ce5843f486a6e1d67d853a1e0ad0fa2757d115674868fd5c42eeab96111343c9b8419f6e59321773347a8719d61c689838ceb0e344c1b18b1ea1c6759131441c67591326447c3988f8a70e306c47c470a71cd911124343d4f719643a9a26e4fc1f6b39430639d6b793f5444948691d26ab08688fb21e4d43ad3727eab83dd5122a1eed591f534bd,U a49 0x171664892a0c8420f856148 7 0x1661ca3345e9a33accf98b]
private def s175 := R7 [U a49 0x5d170664892a0c8420f856148 15 0x23c758f611b386cf8eb19f29e6ac937ec2fa69cb90b51ba3ecd51254a44d4f111546db30eb1c62cdcb16d16d6cc75b362be1e22e48fba650c3843c4479060be4987785f22c59b66159282b68b6abecdb16316342cf8908c916a3ed812a228a46db118b674c49a72ea1410cd2223049116acf9211d6af8515b31e753c37d8b1d6b283057d366444d89891410b2305755a583,U a73 0xfd290050d19d13184 6 0xef29c5f83dcaf17e3987b96616623e5f8a193729c9b]
private def s176 := R7 [U a81 0xda304fc380ec390f8 13 0x29429cab1311725b84dd4f28a0b553ca517244cd50690a59262acaf31428a4f54111626e5399a14559cab9370d51841664c51323647c47c6f5042b447ccb146538a28b791f4d4b509b89114f2755127211d5449a8c55149911d0b38b3544b6a8a689ba17a13514a2e54f15126aa29aa15e2947298a37428a458b5334e9,U a77 0x3c4fc 4 0x37c50a8214223537]
private def s177 := R7 [U a4 0xef388fc3c0e83d0ec 14 0x53cc316530a9890919a2c653c848cd57c2945a8cd0cd58c2965252f23e55ca3a3a0cd28c5d8ab53c20e5aa125482d4609720b34bc51a121ba534a9043a624247111d262424474d40bb2964349298620c5595a1262c6324831865c8a39072cc7f09aa1247441c8f90f10f0dd8b0b31062ad630b510628c55a9e62823ca79632b45391d262424d3,U a11 0x1682a198561483a0b8 7 0x58d4d26a50458c90a5e43c2953f]
private def s178 := R7 [U a5 0x992a148420b8 14 0xb50979e225e4fce51da4784bd4f32c28cef12f3ec1ea3b48f0ee146658fb04c4bfac653cb99e22c61dc544cb0d6728fb4bc58caf8b19212a232c51a9e7783b4b90fb4253f21ed3827a4786b2e46588f8358cb3546c8d33d40a553c9f91e14b53ccb39411e1dc65a9e4fc879da3ed67,U a52 0x42561 7 0x26a1de9e9250a89262ac659ea2425c8a687b1162accd]
private def s179 := R7 [U a52 0x1365d560 12 0x2bc1ec55ac621215e29a505635ec59cab94965ca91572c623a55ca69636742545c88e8b2c588e925125164474475e4474a69252848f9de2ae4c49c94929a0c9514a694914d0f722c524ab0dd8b14729a29a7798936611b28c46cab1961b85589294611aee21a5349295e0ed0cb6ccbd8ef5144954d27eb198a2ee564b096b2de14d27a9290723eb1858d2520e47d6911d4fd43,U a19 0x3f4ea54532388ec 7 0xa6828c7b14a30cd51b229a354cd]
private def s180 := R7 [U a18 0x568bb31150 13 0x4e4a892105fa722ae4e48ca7e56ca58ae8b294e3ed513f42f45b4aea82464949ca05e98a3446aa72296948574b298e3246aa82768a5888a82484a8a1a15e2fc5b8bb1412d6698b393f21e2a2979a226e4bcc70bd3653d0a8a6e43c354a894b4bc3a4cf92f55d35,U a47 0x68d8a1dd85659602f94e 8 0x2da1deb087d93713758cb0a8a2da5854b125226a7949]
private def s181 := R7 [U a11 0x4c1692a198561483a0b8 13 0x2d63cc518658a31e6db842ccb1f60b8d39832e66cdd70cb15f216db89dbee2163345f9a775c67075c2e1d6d389db8634e5fcc9ade3b8534929463cc570af25c5ac5a4a30a33265ad111091e22da758ed4941dc64c970e51e2439820af15c438773cd4f0bf15a1861d6385612ea5accb0cd3045643354127e92a1e1293cc25ccb05b4a3182758f31da3854d0f35051f,U a4 0xd53c4e83d0ec 7 0x23e564b194f0874745c931]
private def s182 := R8 [U a18 0xa86b198570bc5b95a31550 13 0x84c21cb8b225dc2650f25230e1ba4658f0c1192d3aa219111a3052f21e3d634c5bacea68d8897b0e5e5571575244bc5e4c5bfe296cf8ab8ab8af4bcbf157296bfbce2ae574a487cb4e2a25245259511917e3e5a73964c83984791a304544c693d59c5250f2aea6b7e25e5dc879571490f969c2e47c8a4b2a1723e5a73724c8ae97a2ae948478c70ed4bcab90f535bf19126e59cbb90f05ba5e43cb3aa226aab94908f10f4354d74c7f,U a0 0xe7 5 0x14133c2526785a98a708f9]
private def s183 := R7 [U a8 0x541204c16956108 12 0x51bee65c3d45712e1e616c3b8ac92ecf8489690a319b386f39a732ec58ed8c599314c384868b91e2b5b3e1061bc53b66438798a696138457cb094d3b467c5a82b1261e4d89973c53b0584628f52d4e119f0c52d45fd693c4424669ca1963145e9dab189e87ab4e62c3cc929751515350d0cb1e6788a59112ea3cd6f0b715f14c459db584eb,U a39 0x3f4f43b0a8280b04c0b8 5 0x8e9aa252354688ab8a3364c3]
private def s184 := R8 [U a67 0x9b538be4a960 16 0x13726c3bc7b88b13627c439961f6226ea87db3a6041faea99d3020a8d91421dc5cc87996538b98b997b2eea590f31c1f65389f18e718b31412e643cbb1632b22aebe8689811fa18169ccfac62aec785394f5dccba962b26e84fcdf0bb1fa638ef5cc3dc758e31de9b83447e8df5e43ad2543c584b99673edb90879375dc475790748b922aa58879375dcc997f5941be3ad4b177504878c297f2ee9bac613758cbb97f584ab874855d452c24dcdf0fd31c778fb5cdcb,U a60 0x394a8 8 0x2be4dc3d8710ed2643dc9f1372dc294bf]
private def s185 := R7 [U a82 0xfc4e0b9 12 0x19a364eb07f37c46c364931763acef1ca0ef1c68e8cd0669be2645a9d644c5641be759135449c9495a4bf0ef13f272758989130df3ac9709f9d644c9897e18e37c6a94218e2e426a728e91be31c4d4d94c44c4748e533489956a0819a4c4cb394504ac8cd1634c4df0e517a08f13ab79611726c850d25282668df3ad0f,U a66 0x2d4e4 8 0xb51824d4ed1b23a4658528b79f65046887d9b23a4f7]
private def s186 := R7 [U a39 0xd43f1404c0b9 13 0x2d21e43f49714609721c25c5a96217251aea2822d64344b87953567079334e50cd36419a5045cab2272524a6ac6172334648d94c4849d20a68f22c5670795642d2a69472823245a99a3a4e115913118a588418b7956668a69351fa748d916314d28e5d487131212748a086a91a20ccd394cb0cd0a4aba55c9c870aa26884c4a3115334d91313a4f3,U a69 0x1794ad60 9 0x3bc3dc7d9d208f8a5b6a3588112e578c73ac4dce3]
private def s187 := R8 [U a63 0x2f960071b40d04c1f184 21 0x475472b262416c5fae61367d8238890e64353721e14526e4fd590c51a232c7baa25245dc75aae21ab083ed512ae28ab087aa9226e26ea89612ae524691511495843ad57744584ab9495dc4355914411326cdf1d23bc758e321d7106f0b62fc55c38dbf2f261c928d15a438d3709b3ec878759130eb227008b48759136e45a5bf87c3edfb11334622709845bba1f6fd8c3c02be889bae23e1a24947db423565448f9155f44c5d77bc44cc5889bba6e43ac898759136e444cc5c02168e79b93ba079ef1677ec44c98bae2aebec1a24a345591793ae5657711311313122607c1a26244c5edfb11375cbebde226345590d15dc811131d62ce2cefd898baef789b969564bbb5a0e674c868cb1eee58b98fb4d4751a51771bc5f85b1255a429c71a6e43c2bc759f62887d81ccdf1de5387f23e3dc44ce321d4d,U a25 0x38cca525784e108314d4 6 0xa596113d4444a46aa9a3a452d2f]
private def s188 := R8 [U a67 0x1a8538bf4a960 14 0xb087890d2c246c3ece326eac8868779c646c3bd3763c4545cc989692c28e8ed18550458cb69612ae9aaee2e643cb0877a6e4348d8878ef38d650b196150c3ac63a9653c4d5571372aea8afa2a25844347191b2c24dd6505c8f520e9a95124a4c58f15724a48498876aa2be8929315dc604688a797644c9fab2dc8b98658e329c356262b4aee23e63cb1b3e5ccbf8de17f31c758cb1c6d18b48b1a824dca5a9e1de7db962822eaa896109bb5626ecb91f22aac8868b9ac246c718718ef4dd650b3a862aea594f17f2aea8afa2c22c2c488aab214b2e6638cb1662bd6551def,U a37 0x3ecb8388e63a8f2244b0354f4 8 0xab851d2129655c9cabe63c55d6f]
private def s189 := R8 [U a26 0x1645316a578e3 16 0x2b2c88a70628d52ce17a34c6492a3351d0a38c34bd150b8a5e3a4aca6a186b6b2a1312b25382f9df6440e982c5104da3a4d48a90a3b4c4b2a16d15982c511613b4c4c3280ca309a9852da978869d25c8b686e91534a614b6a5e4dc19a8ea92888b095f12f5c4b6b561614d49b88e87e96b5049b93118323e34c749594d551212b784bd510b561c848d30a8a6a2a29894929ab5829d8732665cbbb66262524a6b461316445259f56d57,U a12 0x34cc630ccc3cd2a 9 0x29a694a516a4f43bcf51ca3b42320d423ace16525]
private def s190 := R7 [U a77 0xcd3c0fc 11 0x20e16d9b0a735e70c6f10720c21c5e92e11131c83ae609737c614bb93f29c8383a9bf19a63851cdf14e41ca10753062f4a69baa584d95105b3361caa586f12e5385450924a4a50719b2968f9e20b35445cc3754b0de25ca709747c59cdf09b31d41,U a87 0x455856704c0d16c28088 8 0x8f1c626e41cbf057cb313638d372ce6f8c7]
private def s191 := R7 [U a49 0x1b8760c9420f856148 17 0x2622e48a9251e24d4dfaa26ac6091b0ab0dc3563048d896cf820cab0a737e37c7b0ab1b368cdf8df12c23c230ab1c61bac61663d617859a3e1dc4790e0c11c62f447d7568c2363d87095624c71ac61e2354988d91262acd9b160f62ad7f1150567acd9b06a785049a8b524a72c4b36660c23c9307711e3d87094f20ceb,U a69 0x1915e09b6a1722f94e4a960 8 0xa89611313b4c48b19574d437c8996121c3eca59734745eca894318a3bd59]
private def s192 := R7 [U a84 0xc83f0f8390f0 14 0x14b29225c4d80ae9b8972bc42471136af85c9572923346c8848e22344daa20ad2d46ca6a09720e578a51366288e8848af96930e55d1d0c3957474848e2a8841c9c90923eaf97b26c494c51094d4f10d923a514668a2913374fd08aa1244c4954f18d2965048784baf60ee55c4b90757c8d0a2a0e55c2eca48d919a468848e2a8857d0915e2e489a6a3f4e5,U a80 0xf16144c5b0a0 6 0x1422fc25c5fa8257c9b8fb]
private def s193 := R7 [U a12 0x1633c92a 15 0x3bc768574b515124a4549a97a34464845490a9a0fa9a98a27e5d4ae951242769d618a15a738569f618a344ef0a93b4c30629d63ec71ca39073bc2a4ed33427a3b4b518a09fa7a5a8c56d416a9eb2a1462dd150b518a2dd3538459c5b94711526a708759e624a4f49a9ce5785a9652ba5d46e870a2a49509,U a86 0x1451cc8e3f89c318f0 5 0x1ea6389e9be21e718fb]
private def s194 := R7 [U a33 0x1716b0a82f0ed 13 0x4bc0fcf306cc0e71c6f17f07f4942e45a8ed2c6979861da3e45fcc90de0a3324589e625e6184e0dd19a7985195724a3cc5052f1d2648479da19a58c648ed1d2618ae21a37466857d571a33cc38280c8d2d29799230c870318873247683f9863b84bcab98607f05e5e8c336418a3a52522a3f4c901b0fe03b30c57334b7,U a45 0x4cd36439264594f 7 0x3a47787498a0c54848d9133b42eaa898918a6e8f5]
private def s195 := R7 [U a4 0x1585215038cfc3c0e83d0ec 13 0xc917267c474af14b1b24c45c8d317c618ed86f1861722d461836b186c8b19aa62458855986af82c5411634f458d4b5bc0c55347691521ab3886b2e5bd0f08f09a9154e4d50a5a3a3b49aa0e2be69c4e5672dd1f04b15e0b264487043c2996b58c4b10e0965790614e23c4387f30c15e3b8830fe5584188f10e518b18c32ed2f,U a15 0x304c9 7 0x9b0e66ace98fe60c10eab8671674bcbb]
private def s196 := R7 [U a11 0x6a1e05c1493a0b8 14 0x29c8f9462ba889570ad4bc29cf311d1c24c4619963262fe53c2f91f0e129c599460a728c3c4768d9584c1070ad2574166519935451106e83308ab28b291a2f6589413cc314b68e12ea5ec9fa5e33e3464393b55dc3059dcf376444b0946162504f317b4bc28d5706599f366438c19ab2f675853a7653c32cc30edfb,U a86 0x1c88e3f89c318f0 6 0x1ea65c2bc7aad613447913]
private def s197 := R7 [U a51 0x77578225502c0ec 14 0x17612c212f1a2b24c31649bf6356644b497d6cc2fc8f8bd12638c59b360b723e3dc648f178c2cdcb1cb64cd18598930e138d9b55c33618c498bb166cb89face55d5f15112638caba8e0c90bd2dc2586366c51db304b3966ccb30632ed73,U a63 0x161071b40d04c1f184 7 0x22c2f41445eade2b8458b31fc32c458b347c2cce3]
private def s198 := R7 [U a73 0xab3f89c3c185 17 0x3ac6f8758df6241f4a69815449a851875966f58888fb1ba3b4718df087b826acb48fb222a88584789d629e3d4e31bec48718df4d5b30df1c61c6f58538af166d986fc461c61a73d268476a9a504a494f81d119b36242cc1d638c6face58c9f94f81c3ae230a715e2cdb354428c37e073669a88e0b29d65f8c70fb222494719661c65dabe1c637d97,U a73 0x2ecfc290050d19d13184 7 0xbf14717e31c9b0bf0fe26c779962cc3bce3]
private def s199 := R8 [U a74 0xbe4a960075b50d04c6116c 19 0x898eb0df1662fc539360e621a5847885f8a7514989360f737c3045d8c721e4947dab21be37478a3a53caf12521e4548f89086ca4a4548791f77413a9290f22a47e210c71c6ff8ef3ac29d130cb15e2cc639eaa686e8b08398e3594ac85cd652b2a38a48d106d1a22925457d1496242e6b2a8f1284e3b26047e9131769a8212c38b3af6604c2aca66de915163c8d15113f7b4564a4b822fa624acbae6ac610af1363b83594717647c71afe1d67d84d89a95923a53caf1592c655ceb22615e7aa9a1d63d441c539361cda70c387a909704d58c218a44c878bf176344b991a1c1356b19731dc43c9b9735fc3dcfb72c99,U a87 0x137521851316c28488 10 0x38c1683f29447cb928a0bd1c6a8a3a21e47c8e9ea2de57d0917718e41d13]
private def s200 := R7 [U a40 0x2dcde2b09853510300fc 15 0x1d611eb696911b11eaf847b1617269d7315f0ee23c658b35bc32c6bcb31de0fe5bc8d8eebb869cb78d632c7783bd6d23e478754750479dd386389412eabe8b49421de6688e2e669c22abfade23c8d8ee11b5b4b09732ee1963d4788c11aa2e490ade43a8e2de1ac658bc97b2de4783f88b08b70c1d6cbade13523e57c9c91122a1b87f1164791b1dc35e2343fabe31623d3515211e7090eab83b8b311e3bcc7,U a40 0xf1304fc 5 0x39e838a595f0eeab8a7]
private def s201 := R7 [U a45 0x5094a5854e 12 0x6394b1650c75a4b085a5594dc5a4b1a9e9285b4c088aab222a8496155c55c3b8c192e1de63a9622a58d4f4d41d61dc4b8c7594ac875ac207712e2ce334c75944956116d5654f1594dd2118520e15961483a1e1b2898294eb20e8487e8cd0b72d655cac9d22de1fc359be3747aa2a1fa455210b29593347e8ed49551,U a28 0xa94c5605c0b0 8 0x42c5e8cb1823640fd385771cc22a709860c33849b]
private def s202 := R7 [U a3 0x2989c2e8db3791f 12 0x58c9094b62c2765b8c91e6b78f10bf2f4274638f12b42d6664ab1471562756f18e6281bcb708b314448ad0b4925282378ab9165f9aa0b70b7166b793a1ce2745e8c531c494f104ec6796e304a108b1de5445b95a314d51f42fc2ac7895a26a4e8494bf1422b4d509288b1326a89d31491,U a17 0x13f5094c5a5085e15852140 8 0x2d218e2bc73c3cdc32c65f98f5445a55b1512d258d59]
private def s203 := R7 [U a81 0xb9384ec390f8 13 0x9e9592c64745c9450558830960dd8b0b517e3446a90e2de50c5154726c579f60cd23a5f8fb57c2b2928b4a3e46d410370a738e6cc730a730661cabac615730e5387f21c65c5f8b185e29c9b43c26c578509673d4316b7947564514668af58d37,U a87 0x525851316c28488 9 0x37c658af0e60fb5b470d616cc19641d6929a5859f1615dc4546b5612daa7913]
private def s204 := R8 [U a55 0xca318d63f510 15 0x10d15923a4354507c9362b51b1115444c47c8eb6e423e47486a8a222a890908e90d514849516e4545cd1e43ac2a23cb722882cd7b14715946c4c50d514a89095045849b88688f26e204444651472ee418758b6b784185151d222434650b11e4851451f257c4c50d212444515a447c8d9092d43f446c8f91121a22569019a84a7a13686ad25dca5094a3e4348ea9a0872ee728a52cc46c8e93d3e4d10b5086ad22a2a08b5334bd,U a53 0x10930543 6 0x9c96a28ced1de0b7aee1aab1a124c4e5]
private def s205 := R7 [U a58 0x1383f1106159c1316c2247c 13 0x14e41c454cd1aa2f46383b4cb17a1da668a393531d411af30e1de6bcc3ad21be32c32deb0cb6cc29c9b32e3bd4b0519be1767b8c71deb9852cc71be3bc83abe64852573057b0e5cd410df18ea582825998e3bc6fabe5a81983b85a91b59ca78de23647c5b14f52c23e53c6f08e29ea595e1732ec599ee2e63dc7194e41cdd,U a64 0x161 13 0x5a54f169504a48608d11763bc5c91554453c57b6e15eeb89faae1de55d970a898eb3907]
private def s206 := R8 [U a36 0x2c4a0 13 0xc197351c978cface16ec386e8e51b733e61d6b0a8a3e1fc5dace52c47c3f85a8c31821fd6b0bb59c3148fab612f6b468a960fbbe0e558c28d5d1592d2484aea7a27a27a4a55d242a387e8a3242a88379b92e23cc70a96b78a49512ba48447d670b710ead8ae93d0619317bc4c6035456f06f10ea5b8619a0bc30c6094b14b0bc21ade0a330668d5d19f52c47551131485470a39ba212708e51fc272798f147cab,U a11 0x4c5692a198561483a0b8 7 0x13f06c9c24c54d0a6ad24fc42c788ed1c2b1a8214158c70cb19935a54f]
private def s207 := R7 [U a19 0x133388ec 13 0x1910290a2be87915d2964e4b52821352f42962fcbd162304fd09a97a2e46496a14b2d4649da1da629a62ca2222ca5e96a151594a69da16a9a84e4a88a09362e4bd09511e2e4c33f4629d218642c7984a4850e23a4ed07990a5d51d0949863b45d4c28b52f4504f33f428e53ca327a3ed4d3341692945ea3a31414a2e4bd16e3ccfd13d334d9,U a10 0x484c63dcee 6 0x15d28215a2f4aea722729482f55925e2c535]
private def s208 := R7 [U a58 0x1e4611b41356c2247c 12 0x10628cdf1d6578af8ef0ef20c758a331c35465cc907b91321e5287b88794a3749896a2e4c726c3dc26caf98e41cb30dd1926587182d49a9391466f8eb2bc19a344f72cc2d49c9131664d82cd5f1361fc7785994215f2725996a2be4e47191b0fe6e90f31c31c648dd32d9b,U a58 0x1116159c1316c2247c 8 0x7ad452a27d9763ac6f8af8a897628cc7]
private def s209 := R7 [U a25 0x1e50826088310d4 14 0x5051d29e5a8d9069cc994b28c3547090b4bc79a9e216b198a0cc961364748e14bcb58f332409e1cc519bf1acb791f3040729465c8b53546c83c93f13a2d4549920c91e61e6325bf1ac35464ade47cc15dc2d43947098a3643a4c90464f5354648d9305470b5282324324ac9632e42de608a31b2394f507298a324e108f4ed37,U a8 0x2e4a86656856108 8 0x2f460931216b78b198b27624a75a7e2de9791f]
private def s210 := R7 [U a42 0xee3b0df3c8fc 14 0x5395646c1fc9a98e2426a823ed79c33ae4b85bd4712e31cb39562fc29a514d79c33ae4b84d9562fd690558b08e2235510a38d64349b09731455d3561c23621d870c1b2e61c970b4b06535472ae0fe4d4c752c28e30e4daf610d26c3fada12e51cc51454d57310d09a83575426aea9ef13cb68fe2ce0bd831671ac31d6f57cdf,U a49 0x545a92a4c8420f856148 5 0x7a8989da4b8df1eb2866cd9f]
private def s211 := R7 [U a12 0x9a21909290f4308cc3cd2a 14 0x15e1da5289a9ea2825b43b5311ea6187a8dd0dd26a62ab22b29d85648725e1e5090df91a4bc22cc33344d42953b2622de24a5759935624ab1854aea1e4a88d330c13e628d11ba84898925242668ba13b22c498d31761ce5988493b2c42da5448d1de34c9a85e952618e196f2bc67,U a53 0x36cf03b975580c037942 11 0x2b2584ab8b55e4585090ab5ac196b191337c7b8f908495631cf5]
private def s212 := R7 [U a6 0xd45646820098 10 0x92975151244428394632a41e4384b505c91918ca907c59cbd8589d306f6cc630a90eb304930cf83f17e27cc120c24a454ba96a232609862185fdb339e18c2d418ce797b304930588cf89f21cc120c394b316c42c30ce507d14a30cc10e12a43ced986332e4a4b090d3ac8b,U a37 0xdf3c8b1354f4 8 0x3f433885132559370f92743f4d5]
private def s213 := R7 [U a83 0x428fd 13 0x28e4b8a5394a88c10a8a4a43429a9290d5b42b22fcb88b52d65bcaba4a4357733421c3bd770ad2e42cccd13612e2cc59cb79572942cccd0b32e51f09d09d1222d49b19a2e52521ea2847d8b055a8e4d8870a48cd16ab4855d4d514a89ee1475a42742fa9a25c564b491b2ae529de28a2be524b0b165dc2cc8738d1d,U a73 0x334356d59c13184 5 0x1c55108d0e2a19351872ee5ccef]
private def s214 := R7 [U a73 0xb0331b513584 13 0xdf82be758d6d58c390f0a6aa257c9aaae7187892909720d1f0afb566fc8f8730a90fe3bc2a49a8ef1ac3bc5b38c0ef7ed0d81b37e3583044c9521c4779c63567045ca3e3dc8331c1fc8f81fdab37e47cc707f15f1a707646c7f65c52c7da3e6f93603b5c117263a3e65c1828785493531ce30e93dcb3,U a86 0xb53009d318f0 6 0x4d49292106751c9b852c6e9ea1475a49e9be3a4c7]
private def s215 := R7 [U a26 0xd2350ef378da3a8ec3d0e2 11 0x504989fa534314534a9151525110c94941c4624b68d985357c9b05e50907f2e48f14d4c48fa6a17a15c2946f0cd2ac4f98a2f257cb08bd19a2ec2624395f17a5c9fa658a88535890ab5441dc888fb57c9b1091869a8504a519a30cfd14914929428d09314d5,U a53 0x515365d56037d42 8 0x8eac63d45388e8f53620662adbf3445143347aa2a4748f9be27e27e4189f956b58ed]
private def s216 := R7 [U a61 0xc82e0ed3f0c03e0e4 15 0x25c4f89b89700db225947f13e838106c592e27d1f0970b095f2923053709f2e50701f26e13e408b943cb30871972ce2ce438b399710eef83e09d172b38a5b2e2ce438a5a0ec58cb8a5a8e21e57d6710e2b87e87e90e0fd2a292884a6a4848a8909156e4565ef2f4292c49353ce2eca38a7b2eb88878a2a4a4554d0fd4a44555f4dcaf,U a26 0x3acd43d4e2 7 0x8a9521fd5114d3142e55f1091d62e535]
private def s217 := R7 [U a23 0xe0781a0582214942138 12 0x2424549f9462b25b498a96146358688cd1c23ac1aa588852c23cca30a30c62ac79a9605664c518d6fb81f90b085afe78c8f14f3ee5fcf194611ec98609311566586a8e119a79bae0ab73cf19931e632db70f30f3196559fb0f31cd77,U a87 0x5259c0d1841316c28488 9 0xd095928269c6549914119738644c9f9a732aac97a1e23ed4d]
private def s218 := R8 [U a18 0x53d2a2215b31550 19 0x2c23c431c7890d2944dc6390d2c2888396070ef2da4644535a5c4b11920868f1234648b14bc4dcef0728d92dc838e92fc59d0f06c59c9b9570e518ad0878b7e51c494c48adb4e5ac59dfb1251cad0878b7e51c5d0bf1de1981086910f1de0d8f615c314d289790f5444dcef232228628e51ba1ca3743bcc581c1a6628789ca3762509c26e628e51ba435e906c98a3757126417656d672ae2b69b87e26e6ac3a468dd33563f86c94e2fe2bc8797656c304838e951cbd,U a4 0x5255038cfc3c0e83d0ec 4 0x10e1466199f1110a74bcaf]
private def s219 := R7 [U a28 0x681785c4b0 13 0x1f70be23c5385ed5716737e75d2f16e0fe4bc5045b91523da711516a6145f61315725eca84348f69ce10e94a4374698d11822f4bdae217b23d5f01fd2f0defb852ce11d24783f88f29c2f8a5acef79861963ccab83f82f1512ae6049891d2122fb5e07f7dcd78ee0bd1f63789f0fe53830cb70cb1fc32d2f59ceb,U a39 0xf53b0a8280b04c0b8 7 0x13123a3d409b474234f53542827a9a2598cb]
private def s220 := R7 [U a35 0x88560a8261782e130 14 0x5440af73ccf99357473cc99b7544b49635341e6ae87597b544b4a821ba3547c8ed1e69c84185f4b894d69cdf98f28c1d26a8f923d4b0d50e51da69853cdf9d715c67c3f0de519932d60de3b4f31dc3065ec579b715c1822ec858cb73cdb87e0731d621634db70fe5bc570858e56dcb787ed38df9a71bc1e634c5c8d91caf39cf2dec78a593957c67,U a73 0xb1331b513584 8 0x3dc5f8c720c47c2bed591f37e359d61ee5988b]
private def s221 := R7 [U a39 0xba240ed4c4b9 12 0x1363ed8b0cd0ee27e5046c8c519a4d8a39571ab2c629833026658a394127a7d8648cd09f0a60cc099961c711c2f9972fe4d865ce3967544a39412ae3b8af8b527a7d93ab78658771360c5334fb0628e932c3a47714726c3a4668e13ec9d060cad17c51c9b1cd61,U a31 0x811c1615c0a0300b0 8 0x589da14b274b196a708789720ab3b4928b533452509]
private def s222 := R8 [U a53 0x584b7378ca2b09830143 16 0x3d4cb11e166bb88f8df1de0df5a5c70e12864d49e9091decb877aee5b81be5b8575a56711b2d2638b4a0e2da4e46891f2ee1be1d6db99710d5dcb70baa7eb39019b533659cc716941c330b48658bb126bb90e0eb71ccb8f3aee5b8759b71631d6eb97731c27ab4ace2d2838b61ea2cc3d89311f12921d770b78f624c3adb7113316cb838c930ee1ed772dc2ccc716959c44d0711c4448390d17720eb18435095bc49486ad21762e45dcb74fc83,U a35 0x89560a8261782e130 5 0xa88c9a9a5043753907299623d4b]
private def s223 := R7 [U a77 0xe0390cc3c0fc 13 0x14105c91d294f121e0f507e21e60cca94d1d4a5054a121525285a93521e4d91d26426a50c710a526a3d48e9521fc43c9b21c2824f50916b3d4265312f4dd0b5062a1226cdd21e74850c629513c458c4d8a92868799a18a3345b4ab94912e13e6e8cd43c10e294f101bdfb36660ccdafa5044454b26e6e8cd31ceb,U a53 0x44d1c4389930143 9 0x529da548b09b22627285c91315e3ad510e54e4b493f]
private def s224 := R8 [U a12 0x1a86317019c823c83c1612b 13 0x14b07d1472be358475e4276ab8d5a8e4fcaf98a0ed1eaab9474c43d49aa3e2c64ec798ed14d38473ace3ec29c59cb70ed1c28387a92119f574a593f51c41ce70fb17607090e58c9da7e43d670e11de83872a8e39c1f77c3843844247a8e167c55cb395f71c55ca595f6cc8710938e1c2cf9b317c3cc7395e28e1ceae90f0f51c22ea9a94755c1de51a966184947a89a9caab872a7e4853b06698f52c4447990f23ebd95f3adc3,U a74 0x161075b50d04c6116c 8 0x15e31c3fb7e18e1fdab0c72ec0ee5f8ef1f68f8e3]
private def s225 := R7 [U a5 0x691e0982a148420b8 15 0x258585390bb544909861461ac7d8832bcb18574c98a693125eb194b79c58ca68b4a824eca5b6e1461ea38452c988c3276728d620c394cb1f657832d4b2624ed6f53c304cb86691d1723854f12917e4e45c8cb1822ed631f736e1c2c196f2fe65d3b0cb1063ecaf4fc79c9f825ac617c6dd4f07a9221b45195e8f82f9630b915a172152508d61ea658b317e618658832bd0f,U a74 0x3c49c6156c 7 0x17e14a3d4758c725c3ac3ac971165d8a7]
private def s226 := R7 [U a58 0x330f83b0e437d103f07d 12 0xa788496b14f70c830518ded788488fad6cd846c8f9af20ce188db36a083f8b1a3e16c26a579061a23f45d8531b30dcb583e2c614e0e619b522c6b38deb982f48309e8ee1ac4195e26c504b30a52ed5f06b17626a88866a1a28a4350917729e8aa6e2a23f684cd9c0666c544668fa5354b,U a1 0xf3368ea49cde 7 0x9f9512ec2b4d318e6a85a82453531411a574c5354cf]
private def s227 := R7 [U a73 0x19d791b413584 17 0xa30af18edf89a8af1de1de4185ccc714337c9b10d2862e4b315f2ce65a3e1962bc6f8c709b11632d1f6ac15f3ac788e92fc57c3a49b0fe638579961312361dc2f91f61c62d572ce6fade19613122a4d4f9813226218b78fe47c578cb1466f8ef65c28c26a2c4548b928cdf07f2fc1fcc71de7185dccb15e26e38c7496631cf7,U a18 0xbd5b95a31550 9 0x2643155101d9a74344e8c7534aba5e26e15caf]
private def s228 := R8 [U a53 0x175580b7378ca2b09830143 16 0xbd1723d8bb14722c5f0a317622c6b0a495965c1cab587b1fca197b2cc67cb19963bc226292fd8f622658dcb0c5ab22f650d6118b59d9b0bd2cec186621a2c7078b1aea28e58d071592c6c588da922d89c9431b23d4434a39251a24f45e8f72de2d85e91f27250c888d646c08715e0d84b66c1fccb9435acc196621244c37caf1ea65844d7529218e838f6238036299bf34625870870bf61c2e58f61471eee58c627e56451d690e1286b3b3633e4e4b493f5ac83,U a42 0xf13ccfc 7 0x5cc4f55f3340a3b0e44ad217351d4d3542c2c39732be3acd1]
private def s229 := R7 [U a42 0x14c5a8de3c8fc 14 0xc1a8e5244554516128aa68f50bfa9a41cef1293067681de8382c6bf98e20ef382389772ceb0f5455511570eb5448da920bf98e584eb1632ea778c19bea6877a9e2ae32cac94f1723b45bc3064e9292de0da1b3b6758ef2fc0d54553d0eb20ea494f2d55f,U a8 0xa9220ef398e256508 7 0x25430ca359cba88894d24a6689d8c348430d2f]
private def s230 := R7 [U a78 0x3c8cd 13 0x4fa0e29c41c4f8a752c1d64848711f41c538d9aae1f73ac908771b32d61d62b8470eeab88f8bd59c1fd0757c21c61ca713123e838a8acea097e1e321c778bf0d3a624fca709faea20ca4a8230a1dc1dd572ce37c77abe5a851c54451ace6f821d672fc50451d7329621253d8729c5149c8c141cdd,U a61 0x4dcc92e0ed3f0c03e0e4 10 0xaf9663a46e877096e086e8e96ac37474a2215f3f4b9]
private def s231 := R7 [U a84 0xf1 15 0x16a28253c6294a2823ecb91070b496a2f4f11f68e8f50909072e40fb25d870fb55c83a3a26c4dccd03ecb923a4b84749708eab93f79c26e41d8711d25c9fb0627e23ac3b566fcbf021d370bf26d4511517e0d116a528973c51d1413d4454cd31c2fce3,U a80 0x14f2f8346d59c131845b0a1 7 0x9b3a65d9ab1c651c3f51f]
private def s232 := R7 [U a8 0x260a8220f33b0ee398e256508 13 0x254bb1a60c32fe734b112a52d250b517634d3925e1526583c95128c14634c354cb53c396358813124c56307a9352f46a8a50b11ea2cccd30c376669672b24853b19c172b185d8d353c2c490a7616a3045d8d330c77,U a47 0x1436898a1dd85659602f94e 7 0x16625c2242dca55dc47ceb26241c544dd]
private def s233 := R7 [U a44 0x160384f0 11 0xa28ba96519a61d4d05b4acace55d4d08facea297e0fd514b096f2d60430d6c187f2deb18b4961292a3a8214928ab78a294d60c25cabb2e8784d8c38972ae51cfd0a689761c5bd5728e628a3af62ca5659752c2de29ac194703fb7e60ca3b666283d46b09b05e1ad6f0fe2d2535475ec60c5a56f0fe51d8915965d37,U a43 0xf12b52a 7 0x1152d2a588aab20c726e5a51553c9882ed3718e29d63]
private def s234 := R7 [U a87 0x3f9603c1855b089 13 0x5d5f45f46f1b33d665ca50fb51c52c6e8f70bf3ec7a93616a79cd193d163056f58b1b6665c1630adeb1636cccb91a1f61162cc6582b7ac585b332e388638bf1be3ec9b1612de23a6a0f50992042eb1e29ebe85994a29ea382e47894a51c8d0d99971c4468474d40fb11a304bb3dc3c4c71be1be3ecbf26d51,U a64 0x4ad60 8 0x35e2c2e18f10e31de1bed7871b86b49730b31c63bcfb16d2f63f50f]
private def s235 := R7 [U a14 0x1484c1404fcea 16 0xaf1632e67798f15d5fc6bc34c618ae9392bd9f1de1de9b85998b35ebf89b95b63d070d31861a6638ad8bb1e30c31d63ec278951622d635af622aca8f96fc574a8963272d795e15e11e5ac7f63c61c1b99f0bb306386ad95e30667cc391e17642c7f5fd67,U a58 0xe537d103f07d 6 0x53d6926e236a089b94129c474f7]
private def s236 := R7 [U a46 0x1d56b1c0255985c148480bc 14 0x5457b08491361c26eb49751874e5771212825249e95160c4e4908b92a2d183bc728b95a4a8b1610f3d4899092b2bdabe1871bc1dc5b97e06b41c5f85f43c0ef544a0b6a18e2bc7d0929b85b48d18a2dc9758c3447e85ca261453f489a1e1e24dcc70d12dc77aae30e55c3149707aa6e578c71dea78878c5abe20e4688398a2dd67,U a58 0x445851316c2207c 8 0x41ccb1d623c514a59071c63eca70a3176638df]
private def s237 := R7 [U a37 0x354b82c0f5 13 0x74ccb97f2de47d8b2ee15b1ac57c8fb3e13c9b0bb89b57c8f92609e1bc8f87f25c136b798f23e538b39370ab1163f60ec6b57cc791f16f31e17a1265c8b567cd98be08b0d6af96f09967cd98e633e75c2d44f26c8f0b791e1fc87,U a53 0x6c4ad670983016b5d16037d42 7 0xe11670ec31c7b90728c37dc10e12864498d]
private def s238 := R7 [U a48 0x180882c0a9540fc 17 0xc113c3388d92e33e0fcc71973766ac65cdd9ab84c2de31dd319716f2daef9e7377098928d123af994366c4946692112519a39488bce74d830e51c2d9858cab9e23d446ce524c3bc709560c977ceb9db183126cf8bd94369c60d9711b6aca30f51c26585586338c37,U a73 0x12b580346d59c13184 9 0xe30fb2e61be5487a9361fd6d07194e31c83a8614b28e758b91ea7e861d4b28e5ccef]
private def s239 := R7 [U a37 0xa1240b0350f4 14 0x6693d25e4843f4ab89e949484f515d25e55c908408d54dc4e8ac9720c92827a93b26227aac9e223a7c9b227a4d4e90524a693755c13cabaa2668ab951354ed16d13b4e44f55d12f35e908534ae951242789611aa2a25749cbce2b64ed8713c6bc9795f18b1d2285390fd48462cbf9af574671490f11da3f55d15b276274559374e59f09c909242788d51094dc3156155cdd,U a51 0x585512c0ec 5 0x9ab3e6dc1c6d582baf6b385a4d997b6dd77]
private def s240 := R7 [U a9 0x7942159261483a0b8 14 0x30c11620ca595b65cb59a353c9d8218d309e14a5ac9f91620c346a78c32ee17072916142294b313e1222544f9762b8528b51621864f86193b2ec3842f85a98659b8605f89603c2fc3758c12a12a569760f32945c8e124d4f08b1662ecc369c2fc908868b12ea2fd3525e52d6f,U a17 0x14d5a5085e15852140 8 0x5998a31c6a91e15b2fc29cad95e79865d4f1ec56d7f]
private def s241 := R7 [U a4 0xee388fc3c0e83d0ec 17 0xa784185194d2d618628c698518be1dc41aae508ab94721e598d118a6a829c5c8c52f420c518d537451d0d14f5344c53d0479521fd1d4bc3545a8a71a22e46298214d2822aea5a9e15153c8e9094bc87a4a2122e49892f21e26a8fa7219a2a23242f4c3172335590b919ab186ea124c507,U a69 0x1a92fd4e4a960 11 0x14e47c7b9961de5d87d90f1ee3bce31661733926bcbd8a5b562c6eb8c22e453ca314f5fcc7]
private def s242 := R7 [U a29 0x328ed 12 0xc125e1ab21c4f99610e24cd119a1351fa438a593e29a3f4e903f90e27c499ba13e24ccd2f452ca49411722d24e4848f23743f4b50831421fa5a90e15e20c2bcdd0fd2d4570a59fa499c22826ec78c59dbb23c2ce574dd1c20ad4d46e9153a466aae0a623c5349c94b55da70ad11e1ba384774bcc3,U a2 0xdb2d95f458e6 6 0x51cb73bc3bd6f0d527a9f8cf]
private def s243 := R7 [U a41 0x2dd103f0de 11 0x5245148a8fd5a4272838b1b5e20e2c6238838dec3847d07226b9883956a089e8b49772cc7582c69aaae4f4a7a2a2d202f60ccb96f4f45a49ca9283abe0a2ad25dcb31632ca4d4a2a0e0a3a7a4d5093ac2be9e939455370759de37c5788ab0e5dc1d6578df1de1723f46f90e1d61ba8e1deab9370751152840fe598ef136284cd31d4b,U a28 0x6c4905a0a84c5605c0b0 7 0x14d157296b08d594b2ee64cb9aca1610eb594b8b0e60d51]
private def s244 := R7 [U a35 0x1e0481a088564a8261782e130 18 0x64dd72be3260e6cf9b3074a9252c4c53929a6185356b326a784188f3ada71392624a45c8fb1865ec274d28c929a4d89316620c1963cc9b1262cc5eca36fc5acb7bae2a24246993e2f6afb8e19f1cc1fc698730b7b3e5cca330c424729361f23cc649d62dea7c0e29a0c31d6d39d74e429ad39bf52d67,U a3 0xa72c09c2e8d7340da3791f 8 0x2a200e80f2aca698e7786089d242628a394d1694ecb7]
private def s245 := R7 [U a79 0xf24e0fc44185 14 0x758772ee41c424c72ce27e53cb50b314626cea9bf1315f441c6f8be22c718758772ee29c355070eb31cbf083996354718df2854b0839aa32c6f88498e18e37c9714920e31c6a8df2d420e658d5285410df17e3ac3145493531c718549355042c26ccd298a29e51d511495b57d0b098a4d5730db97731cb390757cdd,U a53 0x1375d56037d42 9 0x68c156ca94e27258cab8ab96365458cabb466fcdf1575ac5d4ed]
private def s246 := R7 [U a1 0x2b95e4591e498de 13 0x132698d90d93846485b4f11c267858d2f1622cc62852d071821412846289b3ccd313938403f67c2a88131ce9137364bd0708d955cb184b8d952cb51cf0c6146da8970af1632a2e084eb5e478a88a591e1658b0a593a2a25e96d5e47d85255729617aa898a13b5bca884a4bf16e31d572964d8314bd11a274950c70bb18e2dcbe8fa1762dcbd1631a62dc8d3a4d5,U a22 0x3aca231939 9 0x1212b54f2b25c84554f2b258ccd0728c94bc838a330c29ab49214ec324eb]
private def s247 := R7 [U a73 0x795b413584 13 0x5488e1fc37c659362de38c2bc638cb1fc1587a8bf16f15731c4b9be32c9b5b42cc658658af23431c578b32a40a66588b1fc3a45f8cb1be4dabe13657c3f8768e91ba5f8598218772bceb0a338e25c2de4d8c755cb39be7e8af96f0a78b52224195e28c758b319638d9707b99626d4304dd7711f57cb198e1823ec7197e32cef,U a18 0x48cbb31151 10 0x28e6aaba1aa000b7661c4193221c5eaca5c4fd]
private def s248 := R7 [U a37 0x982e0a0240b0350f4 11 0x6ac849513846883f5eb1361462d4e11a237822c5dade19c3a5570b39ba3a46884e9c2278b79571bd5f09c9633746880bc0dade1aca39c29783d4548b519a708e91ba8f89e9473561ba364334e11a21c2364688deb783d4d90f51473f4dd0cd3b434a6149518a3d44e5353852f0dd47ca7,U a87 0x3fd603c1855b089 8 0x8b0e63946e97e21e23611cf597e71859c4b97e2bcdf0dd1ea37cc7]
private def s249 := R7 [U a76 0x338c83f0e43b0f0 14 0x694248e857c9d16a528a8838abe4d4870c126c1e289878a3a4245c88491d1721f81b85b11d27a5a83993a22c5185cb6a3584e8b51467dcda9021763e48f91116a2745195a15f07e26443a9e18a4d50909eabe52c78a3a2e497354252848b9226314e508691d21c44ca294a11a5c81acc126cd1,U a26 0x5356a578e3 12 0x6243f44b1151b25c82c2324b39973f46cb0e25ea88af28c584c4853a5ed5911]
private def s250 := R7 [U a80 0x346d59c6104c5b0a0 13 0x38c0d6d5868a3e0b92626084e99a374e32fc27eb39870f12beab8718b38dd1c6334eb43c2be5fa0e5d85147e9511a2374bf10f38c7794e0e9a0f2ecd591f1c65f8cf9b741c52ca715f3bccb08f97e1672fc6094e296374af9966f8889371412965f8af94b26e5a8ca8770c21c65c9e21521fc4d9ba43cc7,U a73 0xbb3f0040d19d13184 9 0x50caf8458b31fc11209c4b9be2fc6393617e7e8ef]
private def s251 := R7 [U a21 0x580c10c5c55c48148 13 0x62525232b49211210fd2d6584306d78c1bee74da72ee2429baba9d8d78fb1633a43ed590eb35e4c45d4fb5753d0e10e54ec1aa7da7a1d636535262a880fac58a12623ed5d0e90b24d479aa209e0cc2c49b8ab1724398358c3ed61504544ac8b193b6bc60c2e47d62c1f5790bf1625088a93d3a53f,U a73 0x14f5819c791b413584 10 0x7f1732ee69cab85198e41d1f0758d6d587d8b33dc50ce3]
private def s252 := R7 [U a50 0x168501152c0ec 16 0x395451755041452dd970ab36e5ed0717f31d5104716138e74cc58c673cbd8346539af17ee78632f64b8bf99f41c37c7098e2dcbbac627a34e5642dd612c6a2829c63b4e41cbba9a18e585495cc1734d49493d5245b4cb9a55141725ec4d4d1b2e5385c8ab41c384c75456f14d2825242e4558e35455f,U a87 0x4adb56104d0d16c28088 7 0x1952ee504114d69cb56438c229cb29438c7bb1e1e23ed47]
private def s253 := R7 [U a10 0x4d93e499163d8ee 15 0xc596f34e2824ec9f9a616a2944a9a216a31452c9f94169c4bd8b0528b530462afa17642d6139c2d46c8cd3bc4bc779f62321e62652f0cd12a2d4c10ba90e4bc908bd32cf1052d5d2d46c9c216a2764fca09a60bf975312a394f27e799111312a2ab9d60ba5d44c8cb25e304f11b20b5152484f3222282979ce3850d,U a52 0xc164d6a5099c5d160 8 0x27a62447441c7f152a8814ed39774749e9de064a1243492aae2aeb78bb9075ad35]
private def s254 := R7 [U a30 0x3bce23c8ea3d0ec 11 0xb183255124218a9ca620a9544ba9214742ea594b6aa22bea494142409b484a8a62157524a09514243151d32c52457c3aaa250426c52cc51fa8e8af94d30cd50dd1922beb683f5632e40a52a462aa25249ea3a68828898a820a22a2a090629a5f4d28a6a823c89e96a1092ccb3931324cd,U a4 0x2f4ed 7 0x1632ea19aa8aae53c8f83f87714f20d2f]
private def s255 := R7 [U a4 0x56110520e93d0ec 12 0x10608312c1590b0a5b3e6fcd7bc66ec30dcf23c5441a6578c3564545311c2b599301d91e1633bc9308f10e598b18af20c5da5e3d665c238f599708e478929de33e2b6d596320c3764786725e5acc308f2d669820d2f2ed4f,U a8 0xd739ce256508 10 0x1f5630ad53c2fa121661db366b694f2b23385712e618cd]
private def s256 := R8 [U a48 0x1f8770a8540fc 13 0x1ac629430aca2a2daa293513528a2aea693229a68af233a2726289aa6250c46db11991e22f4b193f236bc9da27216d5d49c98974c19a4e4a10d6ce8b699d3a66293106b0f71aa2fcd48cd31446c9485259d3124e5c119d3124e5d32844e5317a43a6674c514914974c4e59d2845a5316c4402508ee8bf5f4d48cd5e5091970b6a1243c88ba63225cc5cccb9422e635b3a1975b4b496329a9888daf250d41,U a3 0xe73413c2e91e 7 0xc11625f8a104897a3e4c505b9aa688dd]
private def s257 := R7 [U a87 0x5b489 17 0x56f59b332e22a41d5f0bf1962cc4705e93d23a41c6f8e3374a08f121e3ec2cc9a88ea187293d1f60e63047a90f5445a49e8e51f6af8258771095a49e8fb50c710599f643c2b4166d98471ac8d9475443747d90f1e29a8a08f121e3ed430fb1c637d5f23437c718fb11d11372c72c6b1872ce31d1b2fcfd0f117e3ecef,U a74 0x1613c09c6156c 6 0x1d657841ccb1664b8639762ce4dc8b]
private def s258 := R7 [U a3 0x13d2ed1e 14 0x284d32d42ee59d6b2c255d21068aee59c5e5574e4a0818a30454ad24e478afa1e2b69ad0e7026cd32d4d51b23c55d4941f29286ca824a4e50574be8bd564909510bd2fa9c9aa39474a2a10710728e3e8a3942d787996b20e585670c3aba5458b0bb3a53d,U a52 0xc16496a5099c5d160 8 0x8d98902caae77828ca51223347598a14d5dc5385bd7716b30453aae41d350b5aae41d51]
private def s259 := R7 [U a25 0x34909314d4 13 0x24a5849e8ad1632442f443c6f0ce27c9d0a894928e4f5592da58c9d9822c65b49d96a27227a2b24f55d2a24e84f539098a7ab495d2d4549c228e2a261dd73e613c97826c589422348b10f28c544b78d596f1ac31e3584356c2de508a516a2b8b7a8e478a899f09e35658cf38a3b6e3389e9472a2b790f21c6acff9cf01f67c2eeadb0e43c9f33421e668e90ee27cc9,U a66 0xf12d0e4 6 0x4d8a391f1ee6583a49b12e638a7]
private def s260 := R7 [U a3 0xd02989c2c13d2e91e 14 0x18a478239b32f61a22355108d08e9a8c52fc23c2f8bf34c10662c3148f13e2fd6f1251415353f2dc2ee4fca396e27a5f8d33bc13e24c5597e1b25b8479a62ecbd0d10dd34c11a6a8dd2ecf90a70d12fc5b9e60d34fc2ed9f0731062c25b4688b51f24a4b393f26e458bb2fce7,U a48 0x184882c0a9540fc 7 0x1c65ec3c4768e34d43c4719521caa18339ab212394e1]
private def s261 := R7 [U a38 0x3b4b1 13 0x17a28e618504a69fa1f63c5512be314464c31253e4d112f14d2724bcd10ac96716e2b54d2724bcc53842ec6289c8869826184852f29a2ce315390a88c54e44914d2727890d2f4dd05b85e9b9252282c89462c4505670c4aa253d213f42824d4fd1ea1655449aa2a9789f9d30438d61fdab17651d4d05bcd5aea59ca30a11a2438a6a5e2ba53559494c9,U a82 0x11535cb8 8 0x18c31c9f10e6f82ae7e88d26a5f9c626e728e9]
private def s262 := R7 [U a73 0x1ac2e8fc290050d19d13184 17 0x32c5981964a43f8570867598b226b788496730e41d1f1c65f87e90729c32caf0459c62cc50caf85508e3bccb0539be31c599363b838c7b9661cc14ccb0b61be3bc9b0638b326c658a70cb2bc6109b1961162cc659c63bb8230e51c1de2d94b21e6383f91f2fc28a6f94e1cc17e43c788ef29c8b0a70b614c29c8b0c126ccb05a9973ac748f72cc2fc5388b16611614ccb38d69,U a8 0x171438d639ce256508 8 0x19f0d08b52da618eb4d4a885653516552d4f]
private def s263 := R7 [U a83 0x14330138440fc 14 0x4e43dc718ef5dc1e45c8e961446d930e08b95dcb49121ee3bc3bc5f10d1fa528894fc3d489a9a16337c658e32cc3bd0704d8af5145c8f50448a538c6fa2650889909109144514848899094fc38d772240ab38c6fa262beac9092948396a0b196749458d1b5142bca2ab21ca21a6fa120c74248f9253d497,U a12 0x635703cc3c1612b 10 0xa71822be43c778e7132305251460628d159cafa9a2be9e93b282838f3]
private def s264 := R7 [U a46 0x1995c148480bc 13 0x53c972ce2dc1ea4b88f16e878ef20e14b25c57d370dd296ab89a90e1154d4a88408ea10e4e82cd37314af05654b07ab167bd572be4b9370fb5dd0f0a5182454909de10f5ac52573040ad2484a8abe8388612e23c25caf0a8abe838525771360b44396e3bc93,U a31 0x1605c0a0300b0 5 0xc38eb87e1261fc1f8618f361da7]
private def s265 := R7 [U a81 0x9a2b0a0358b8384ec390f8 11 0x23e3ec4d97e2bc4dc9293926a2bca314732c53c5c4ca8c634e60cca8ea196af9291ec33457ccb09b2fc6090e15e0ae6589b97e3046f05f93622c096669460a73745f90f32c17e43cc11161cc518608b922a2fccb21c57ca494f29a2da57ccd18221e658f610f32c5f8c11bcb1,U a58 0x584cb288b6379103f07d 8 0x4189b1761a25982648498e32caf1be3bc2cd07]
private def s266 := R7 [U a19 0x1484f91f54132388ec 13 0x15917e28c698cb1b218b32660db718369cc3817ed59d362c8f857306af853ad6978bb91f25e196364cb8c196b2f64985723e42d5f17756c2d234cd520e58488ac6a483ec16e21d8b38ea89690ab37e21c364b758d6f0bc8a11f6b1aee47d410b198b1e279c3cc2189360c3446c8cd42cadabe2b658d1f1634bd4d,U a82 0x195612692a2f8ac358b8 8 0xdf1ca374bf0eb2bc5d8374bf38c41ccb]
private def s267 := R7 [U a73 0x16a6b0ba3f0040d19d13184 14 0x15e5085a8af25c1965e8b316a4d85a95216a11c65caf9520aa2a5431fa0a737c638cb26c7789091f16a3dc779072be286b39737047708b0a620c4d8689251fa44c839661c62cc6594e04d95f3ac57d8b226b783fa3e262474779c629cbf0e593f32622c659be3acaf157286296b695f1512ae4fd672e60fd4d4be91524ab7b8223e1cc418af14e1c65983ac8b10665837d6f28e29c9b80c8d,U a41 0xbd2a1113f0de 7 0x11e3445c89b9364384d96e17226cc7]
private def s268 := R7 [U a25 0x525085e138260d5 12 0x9b12124c2987495924213b5bc9fbc62173b6619b32761f330c9d88e2762bb9e478c396f27e16930c9d94f05c2ac4f05313b23c4f8608d11b22f46775c16f5a4c30ab53c6b015a173de619c752d7f06b09e2de5fd3b10e53d931d710e29e21c93027a7621c8f1312acf3,U a82 0x4e4b9 9 0x1512ae50438c5cab20af9bec290709490f1592ac5a9beb19773345249e90d26a1824f49a9c63a513]
private def s269 := R7 [U a3 0x5913c2ed1e 13 0x1a65aa5215715716c22b4a2ae9ba722ce1de9b9394842ba2fe9c937282544e71d21822d4d50a097a274d949408d5b4484bd2ba6a8908cf1a6778e94541142d894af24dc39c7c98a3446c9ca05a9423bdd3069ade5fc9f93762c5ac5a9413a434c5b88d59d3d,U a76 0x3f4e43b0f0 7 0x4d9aa344474908445570fc474da9e120454531334bf]
private def s270 := R8 [U a45 0x6a1cc610ad5814e 14 0x52cb9a8a5b4898a0ac62fe28c6a8d93d4374fb0d51b2788578b195117f4d44d98e2fc839d204bbae308e09d728c3f5691726f890909163494ef08da8a282b191303b97f1466e88f9aa7a86e9f620e3546c9e20fd2bc4d4c717e41ce904d8a91fab485646094932eb4835bae3085f9462e4df1210df494849deee8a486c8dd3d4374fb1e20b1a8a52ca49fa74826c548fd5a414f455c10fd5a4611462e4df0fd3bdb9,U a39 0xbb240ed4c4b9 8 0x2c2648d919a1475842856f32c264a09361992c2648ee24a4d4fb]
private def s271 := R7 [U a45 0x104525cc88268ac5814e 14 0x16937c7781fcdf0eb2fc778448ad302124b386e06b0fe578899be3bc474dc3ac2ecaf0430fe6f8bf11b47c9703f454aea1834dcb998a524df1a12ea314788ab849b9e239eb0935ecbf11f3bc770b911b12628c8902495119aa584726e43c9b0eb1de4e84987f0e64f84d8b325cc70c11ea10d2427e8f5374788ef29c0b9176b196b2ce5bd512b252507,U a53 0x1694216a5d0c137942 8 0x1212a21d6338728478b93ac970668c929a3447290e3ad3f]
private def s272 := R7 [U a8 0x3d8ce3b4ee398e256508 15 0x35e6757d2de584ad14d16a1755f4b79612b52516147426aba96733e8681283f252574468318a69491964fc2b0c30dc4585b1dc234ae92925c204535670b1186ba94b29c584ba96725e5b98a16a2b4544b096f4745451529a27e5350d34425e6292509f96a2951d04b87714e62a9a135304a6925434f1,U a60 0xc1390a8 6 0x16e1727485289b1726a8d90a527e4c4cd]
private def s273 := R7 [U a13 0xbb438f23212a 14 0x909592968e8ed1ca4d4c511d27a394d311d27a2227e9b216d3f49a91d3842f4474474fd0b74d4729b226a1ca618b316e628598c318a7082d53513939453c77a3a698c969c52c34d51276504544aea6a1a638438459cd352c9d89aaa27e8978fd182728b390f25e9e8628c93b58b11d10f4d42c4888a895d4747693531426a698c53857d,U a31 0x1c5615c0a0300b0 8 0x4360c3f8932b613d162708ed1ba8e85a8bd16e4846ca1212656cc3]
private def s274 := R7 [U a48 0xfd 14 0x2042b9291725bc3185a8dd1822f46296f12e4266ccc185f10e5387095e3d8768811721572144c89298278876a523542a4af8ab8c93151b24c18c19c5792614e2d9c60d119a2bdb302626a57c2bc469352bed994324c831830e11ec258278f721c3dc6c8462bcb3,U a65 0x3e4fc390f0 9 0x14b282344a78a294f23a334df1e20a599b29c4b99631c599b2262334e9]
private def s275 := R7 [U a29 0x13638cea3f0ee3c8ec 14 0xd54bc98aa252c2c4b59615046046c85e4b896d17a34d1d282a884a8b11ba1a262a725a54d04bcb38b14e4b4a9a1aaa5898939544fd0b18d92d25454d0c352ca0a1a195564ab85b4b896917218b3758918697aa21a625ea8869ad255d4d0978d562cb695952d15,U a29 0x3f4ee3c8ec 12 0xfe4d47e8c9038a126a8bd0cd0b09752f262535172335631351412f464a62424e90cd17219ab1864a62424d9]
private def s276 := R7 [U a23 0xe4781a0582214942138 12 0x1864ec5a9151a63cc584f186aafe0f627c85b2632c79ade0d626cc98688e51ec2966a8e51c2518519961a6799560508c51ecd514b27a888699e6e184ecd517a3841aceb94b115296bf8fb97f28c16a2846b156dd8519966183d4d51c23950b14b06a8f2688e519a3d8668d33cc8f,U a79 0xf34e0fc44185 7 0xb394e41c41cb397e176758658b3946638e3]
private def s277 := R7 [U a53 0x214ac26174580c037942 14 0x8d0b914a628408ad2625b84c50d147474a69c218e7585b9c614f4948e94d3bc2d6579130a29434348e94d38427e6f863b7e22ceb15138c77b36197326b39573165ec4959b0ef17a3045d8f972c38431ceb1c63bc7b0a39572f6d9892b361ec424a79c238c1b0e11c63ac778960e1434a29255adc308924a112708628bd116758e308b3bdaf,U a86 0x3049d318f0 8 0x1be3ec03718e6fa6e41d830838d62fa63d836fc41d1f]
private def s278 := R7 [U a47 0x14f 15 0xb994928c9e8e91be32c7282dce54dc274b090d10d5044354b10d4dcbf13714126e6f8a09965089e8bf18e41c26a5390732c6685495126a2fce53c421a9c95929217e3bcd1121236669f62b25245486a4c4952564a49ca06b086c189b9bf3563f9be878908ec84e94a2ec3c84d9513453904e95128c544df20e305591d2524dd,U a12 0x1713cc3c1612b 7 0x1472d655ccb157494798ac95728e50507]
private def s279 := R7 [U a33 0x398fa3b8f43f8ec 12 0x242699992a216a36454ac60f2192c088f53c3026cab2618618dd1925285e8c30b535427a6a8b7162698c92e45dcd19b10b72c64ecbba4a24a5a8b197750473c42c69b022aea6a9e668668d90a897a204d50a89aa30d0d0858c317a6c8264d521669a6a125272544d545509,U a26 0xd3350ef378da3a8ec3d0e2 8 0x305892be24aa89361863345c9fa10d11e928852a4334c5]
private def s280 := R7 [U a58 0x4e174580cb288b6379103f07d 13 0xdda9e424376b19437ec3a4a1b963ce8ac38b66196b58a78df14f1be5ac5150920dc3065322107644328b615737cb590920c20ebc96b21223b361061bdaf1070624c71c632d0d22646c44c8db864189a94516f20c5bca18b6143734db94920e23b360b61bc3dc836bd410c09310fa3a8df8922de5855119a13a41c5799608315e639d626265cab8c737c778778df3dd4b,U a12 0xc730ccc3cd2a 6 0xe524a2345349294a0af2c44688494a9a85a8d31ca334ed]
private def s281 := R7 [U a32 0xe7 12 0x668ab0ab5f41b29890919ab784d509276335370a09a63646697219a494f91311310ab96b21c52ac65c8c51a224a669da1622f4524ac9773342ac9ba764c511024ad21b44889e9632e42a2a59370b52ae9a83a55f0bb2ad490ab5050915f0b75a457d6309ab1e57d5109355d3b0558b749476909334d5,U a12 0x20c20781a8631703cc3c1612b 8 0x29a5184384c9862bc9da0e1469288395732c494f3]
private def s282 := R7 [U a74 0x1e56d04d6116c 16 0x16614632c598c73ac2ccf50fa26c2f2594a887f6fc37c63ade6ac41d1f1c615e3d4f70838c75bc8f8e30c73dc3f063ade47c718f7145710f70f771c3dc472ce41c2ccc70b30a31962cc639d61f47a89b69c16631ceb0fd2bc7a87d136dc87b8c138e0fa239070b32a23f47798ee59320ef2ca5e4a887f6fc1fdab10747c718f75342a21fdbf35618e32d6f23e38d5f,U a8 0xa9220f33b0ee398e256508 8 0x2f89786eb1842d2f24a28c4c4cb1a6a78628a517a334c3]
private def s283 := R7 [U a59 0x1383209d2a8b83f8e13c0e4 14 0x4845a90f0b499f1fc254b528acb8306e38be33ecb8c9a9e12912a3456909f3ec8888e19f1fc5a92128a43a8e08a8f22365a8c15a4888b91f608aaea20ca491d5a47d911172a384fcfb172d38eb85eca88f23045aad223a7d8b961ca703c87611411d292b484b1725a89d164408cb8a711d51c888b925497,U a11 0x171565483a0b8 9 0x12919b2f6b395933e4853b1754d467d2f]
private def s284 := R7 [U a50 0xe52c4ec 13 0xb193f2d619c4382548b0d5222358459460c66cca183edb3286ef8458fb1fc304d59c357c871430cb1fc6ad5f2fe3b83443e9415ac7d8ceb38286b5ace638262458608b91f63385c9512423bacecb82d2a495905cbb6a8ad660c2a4444e10932d69f84098915abface31ca7,U a59 0x1393209d2a8b83f8e13c0e4 10 0x28e754f789e2de419a11a20fb2a24d54511c64c3d85c96129a025513124d4a71c117244497]
private def s285 := R8 [U a63 0x2f92a539607f1b47319c1f584 16 0x2c644c44c1dc5cac6e887b8d21d644d590a49d644c58c89bae3622c292afa24aac9117bc44cb18ab9672c6e88a48718ef5f488bde26e3ed596fc2262bc69163226acb1e1d638d770fb09285d88ad697d26a1ee3a8be9352c46910d56438ca48b1ba219a5b486ab2df8b990f1f6f783a8a8afa4d4174ee97d26aacb1e18f2223a8038f50ba31e564757745241d42bab2445ad0754d577144524494090e31de2ceee8a49622e676bd23e459dad092afa4445f488b5a3e5891670ea292139ad56458cb398902735a4d5596fc58cb9b1e2b2444524ac91109c1daac9116b47748e8a49da445e931ebb8b98b38718ef744dc8b3b5abe95918944455c41ca4afa3123bce285d2faf49110e459ddd1492b2312714ac91a2ce292dc9d13babe96215e52483b7e0ef5d45790763c38d775c487,U a82 0x2ed1e450ad358b8 8 0x6c8d11153347e9be17e7487e9de1374549a8a7a4a3f4e3]
private def s286 := R7 [U a80 0x5814e2f8346d59c131845b0a1 13 0x5ecb689baae226b0865ae61e24dc878fb654444b28ab9737d418e49486a964dc7dafa2ca584b69732345b4ac9612e6a08b28a7ab2584b99576e443c9b8fb6548710f26e2f6234beab221e4dd570fb26eb0865ae626e2ee5ed5910f26eab8ac9575ccb0b7221e52c5dcbc975564b089baae5cdcb157137594b097365499,U a4 0x2b4d43c4e83d0ec 9 0x7693d0c30a5a5ea7aa2186ba84d4539c736e9783f16eb18c1]
private def s287 := R7 [U a14 0x310c8535304f8ea 14 0x41c9b18f2fe53c5fca797a14153cb923c30e55c5e4d18fe23d7f1072ae878ab8fd222a78ef27e5382d24557f2c26a94d2721aa585070688b51726a91120e4e4791071aa4a8799072c441c872bc24ca398f1472ae23d7f0a728e41caf07b18328e79d7f0ce2ee21cf34fcb3,U a17 0x50d4c5a5085e15852140 7 0xd953c5f98f0d516eb18c7ad217e67d5d]
private def s288 := R7 [U a80 0x5b4a0 16 0x31c6f8f58ef10760c5e8a4a525f841ccb1be508608b327e41c6149f877a0e5a859942af89a87105a8e921a345673365487f15f26a5f8658a337c2fca720e6e81fab39772fc2ec8f88319628cc720e788538bb17e37c5dcc743c15f3346897e3bcfb,U a3 0x3a49d2c13d2e91e 12 0x176176cf93e2da2d4b18b739e5f4b0929161252bb9372fc5dcb08f125262d3f]
private def s289 := R7 [U a57 0x37d38440fc 13 0x2ee21ca395e41c10e53c9d29c1068494f11350426c518518bb1bc2388f99b0a75ac25906c384e98715eb98508cd2a2af85e93929a50476a9663832c4d86b106639071452bceb14b28230e504a594e2bce309b14617a598a097638cf7,U a63 0x161075b40d04c1f184 9 0x137236168a49d12b228899045b5674c7f1812da62c5789a9153ad6f0e393662c57a3e1d644ce3]
private def s290 := R7 [U a12 0x4291e2c0cd3cd2a 11 0x4855720e3bca385a89a98a3955917916b314b3a9e141242d38572deb189a9af07d5e451c2f84b18658cb307f2be27a85ace26a4e49098a7a8b18b19222ae6b4c096b0ed1ca3c9861574d45a5511de42c874c426a5a89a97a26a7684fc3787729c1e497314eb,U a83 0x14230138440fc 10 0x63826c9323e1594fc9e94938c6fa3a23e3a46f99a13538c6fa2619639509]
private def s291 := R7 [U a85 0x1206b0c13c0cc2f0e4 13 0x9a97d14a4d8ab1160d397725c9b90726c5188b1ac2ac5189b09b0df28c7da6a0fb26c812d62b8439671452269b9070bc41c41c570871cb4dc3b857a0e35b7e15627a4d89a91628c22a9b85ad8b226ab96737c3146f8fd37443423c509563166748691628ce51673ed6f,U a64 0x1854a960 8 0x23e46c7e8c716907893229e5eb863786f8c71deb985789f14e2cc718ef3ec58d0f]
private def s292 := R7 [U a21 0x590c10c5c55c48148 13 0xb49211211c71611721e6e99f73d6d38c5a6eaea761c223a9d9310e94d55116322a1cab48988fb54423c7d8e957c3ac478fb262aea7a0e515e1d6baaba19a164429351e6a89610cd26e60c5fac6a08759612a258c2388e93d79c33875a6e3ae2c2f38470c92d703aee2c65dc75b4e65d3f,U a8 0xcf3b4ee398e256508 6 0x8b494464671191525448711918a2a44694e0c62ecb7]
private def s293 := R7 [U a12 0x52158421623c92a 11 0x28498879a9e1e69f8a58c5aa29786291124232c7992f1251e64bda70c318a29e888cb14f3cdb729c1da928cb1e624a24a5d4cb13b3cd4f070a2229692a1e16316319c3b8870af29d514bd6713d2760e54943ac778e144479a7e24a878b18a895f3ac6c8e14bcb7,U a35 0x1a488564a8261782e130 7 0x326e39b326c3cceb0f30f937e2b86f13ea7963]
private def s294 := R7 [U a30 0x610bc6b10c5c0e33c8ea3d0ec 13 0x4d47711e55cdb81cd63186b38a5a0e08e1577dc7713d41c5049eace23dd30bcac65cc29a525732d652d8718713d624b595910d34e62d4d282b384d8c355c5acbb9a72ae59c23a3a8a12cebc86293568452ca6a2a16359d3d7ec32c58cd39771ec26cbb9562ee6949a91530de70c3aa2564a5973151282b395774ca7,U a18 0x12b5bd5a31550 8 0xbb2ba5056717756c4945d4b29255349a94955c14d2c49ead255d47]
private def s295 := R7 [U a67 0x1489a1d88853cbe4a960 14 0x69c71853d6911f50429eb4bd64b9af0638af37c41ccb1deb987b9732c63825a4d5b1e5dd4b11b10d83459c46c6d03eec9bf2ae3bd3721e15e7d8789371c62ce5cdd70b0af658cb39730a3af621eb19672e6f6871b823b8718f10d111f5049294f7b4454a597380c2ec878cb1b259c3bd7375c8d0eb0c71763086f9731dc46b561361371ee6f95e26e759135a426ebc92529ebf8b99673ec1b,U a12 0x5c4833c83c1612b 8 0x1763ec689da1da9284fd092427a93512514755ce5]
private def s296 := R7 [U a39 0x1692a178520b14c0b8 11 0x658d31e61a63cc770ce1964b8618789963ac7990e18619a28ccb0f334c3d62386336643bae1e625c1ba618eb0b59c25447e9963cc877bc1dc3946e87e9c21e2658659a63ac534a894f3cc570cb1a61e4668670b11dc276fc1964a55d2a25a419c4b9872f66dd390cb52d5f,U a54 0x58542531103e0fc380cc390f0 11 0x1872d64c8d129e424544544d106897321a50d6b2641244347d3368494f37421a8485bc7f1766894f4dc324b193711b334294b714359cb5]
private def s297 := R7 [U a47 0x65d602f94e 13 0x1071f61fa788dd21e0eb20e4689716a284394f10eb1ca1d66f8cd43c5dc988d119a7d8a88568e926c6288d26a6e8ea1ca19a395370669d641d0f0eb262334689f61514d4dd21c32c3f46f92e16743c484728d14dc789d621e4dd072620a8aea674b0ab223ea48e937463,U a15 0xbd2e0c031cda328d2378c8 7 0x15e12a4847b07e55c132275611634dc788909572e52f]
private def s298 := R7 [U a4 0xb43d4ec 13 0x1090d39c72ce978e762c424464b919aa78a78be0b612c1590e1ce578304848af96762c4b14b1672963c85c92a3354f10e2bc9301b07624c21c4b0b66985783bd4f15ead8abbb65ec62c65c238ef53c4387615e17c838ef0ac1dea788716ca3,U a14 0x225692c95a531304f8ea 11 0x1a530a4a8a522a3942d25aca895d3f4838f35049b872a721a234d3f]
private def s299 := R8 [U a71 0x58952581506156c 12 0x4d4a48f587eb2e6cc4d8ef21c24aa28628ef4c4a48a226a5e84a5b10bd25228af4883c2692898af21fa5d4ec9895040ef21c28a8a1de314a286f9fa43529282a3861c28a3aa4ad21774245dcc5a3a18e7582daa593f2e6bb84397714e5cc9fb2e3dc4553751461c61d6f0839d6a587191320e46d3f1134dd495941f667c3ed7730e5fd4b28e181234e08a32fe9f83ad4b1894fc51489a6eb28bd89b8c726c5783ed4727e52d1d17b334759135a54d,U a87 0x7129936521851316c28488 10 0xa687513208d136848f529ed082ed091ea44c1669b9871ee41dd10b7a6e61c7b9076542651d5f441d8f]
private def s300 := R7 [U a22 0x5e538 12 0xa313b2746087995e3242bc62897986728799a609a5b4238e9262658d91632721ab306ae8a09392c6ada760930fed58b0ab660d4913119aa5a0e1832de8382ad6f216b583b45a925334648d13cc2522aca10eb1a674857a626583f93f4bc870d505732c5189d9313cc97,U a2 0x2dd5e45ce6 8 0xc696d27652ca391d15b16b346ac94b4f455d35]
private def s301 := R7 [U a21 0x1225795250149 13 0x1993866a97d13d4a44f4a6ac20ab664be860ac24a41f14d23a23a3c8618eb22c608628d9395871ab1163946084d977186c389e35670cc98949616dc30cbd99379c30c75b0e338988b0b466542c4278871466188fa8223e689792bc3f43ed3d1594756f0a116a3447d8a69492b2bd9751595bd15,U a26 0x354ef378da3a8ec3d0e2 9 0x988c310916b262424618ee2d625b821864c484b561864c595]
private def s302 := R7 [U a39 0x3b5414c0b9 12 0x728ae8bd0a74341e4748b127ab79611472e4cb1820e909b62cb093a4345c9b211d49453847a8221a3847c91d08f61c2a28891d49429c47a823c894838a1a5a99a25213c5785dafe6bccb84e87aa525843d4b91dc316df9873b62f8588e932cc9,U a16 0x13f300b1 9 0x5fc3cc5ecb1b5e67cbface1de574b19511ba30d070c3ad24545855d51c5fd0f]
private def s303 := R7 [U a28 0x3b1615c0b0 12 0x771da3841fc379e63ec474708be1952da56484b4659cb9870b66438474859c24242ae8e8c39c24245f0f1a0b32cd395721c55cd38f31cd9f0ed10b384749361f619c76ccf8a61da384748708e969c8f07491e1d23db9e0b6b2e32ec3b662dad18b6ae65ed5700d83b136708fb2dcc3,U a87 0x67435131845b089 7 0xcb8472862861c6af8e2089abe5f91a17e7e8ef]
private def s304 := R7 [U a40 0xf23b0f0304fc 14 0x9e9672ca53c8887755c4b9071410a752ca315f334514b792921a20e5c9522de47c2cc6706b0764446a8cb21c2a45186aaee4b83f88b08f08a11ea686a9663385490e05aabe5a48f25d5702a4a8b6e1fc4b9572deb48a8a1e2a2a095f59c2a4a88518dd21e629772ce25246d5729ce5,U a4 0xfd3c0e83d0ec 7 0x628c1272494182a79471351762cd573b44e46a9ba05353ca386194f55cd9]
private def s305 := R7 [U a38 0xde350fc3b0b1 15 0x5191e1dc11e85851a3229a629351ac2c653c7c9191ea454455613544d4545154bc19a4555d13b2b2a8858ad2a688aa2215d3d468c58a9a1634f497a2a9c9c21210f228c669420ee56847877314598858908be29c599a27884249794d272478788438b72d428c8d2b412a2c4668a323c15a788ab16a3598a18a3c44b8518be68825d2f2cce5,U a43 0x12b 8 0x3bd3727a55c3f4ba83950f26eab91b524a38759632b24c54b]
private def s306 := R7 [U a58 0x34675841316c2207c 16 0x72c2f90622c718eb01b8771ee6f9361072bccb04d9963bca705bca388e1dcdf14e41cb306e90629c08eade3b4991aa6e8b5095324b331c21e57855cfd9ab2de87851992374a711e38c2bc479d63bc55c9b8518af0dc55c9b8ae1dcdf1ee1091ee3bc8394616a598eb31c03,U a63 0x5054852985 11 0x265670f710e2f44caa22daa69630b3965514b1866a9ab490f16729ab983ac5717638d5f]
private def s307 := R7 [U a47 0x22584659602f94e 14 0x1668791f14e1fa23cbf1de26e2367d831d6d1fa878f13343ac839a23a43c4cb0eb1422fca090f37c4247a96d1134d428460aa26e89c8728e91be65ca905c841684c5847a9241c43c7d9361ba43c2fcfb1fc2928794b1f654ada16630431ceb13d1466e93114741d5116f1d647c909471e23ec43ce519a3a46f9fa3bda7,U a49 0x5d570664892a0c8420f856148 7 0x62d832fa62479ccfab2316624a0888b06b485b5b33b662d65]
private def s308 := R7 [U a8 0x5c509 13 0x28255ca589e884a82258a58be2ba4844849e876a624d5510d12b2584a8a8217e7bc7dd0bb7e1bc2fda30a7346438458a30e52cc370bea5b1617e56cb49212822da345512ae618708e5242574ad95905f8fe17a5945f95b3aa32ef396a162cf8f39a732ec6a820d117e08c2f9161161b8a752c3943f92154563,U a50 0xb942168561655e1142c0ec 10 0x3d86e21c68c770cb11c5f8c5b5e0ee11d5f0ed5fdc7]
private def s309 := R7 [U a59 0xe5 13 0x1ea1ee1ee43d970f773c29c4707ab9e21ecb8474d410e53a8657c710871372fc2a22beb390e4dcdf14f14f65cb39770a7b2e59cbba8632e4dcbba6a2ce4dc1c965544a7121115282485511154d4f71fc21c334bf13137c7b9521375147a829443ad257d1d242444ef0af8af90e8e9131ea2e4b7,U a73 0x335b513584 9 0x35a344d59bf32e3f8a0a3e30e5b4a89351de7b8e3]
private def s310 := R7 [U a50 0xe25e5142c0ec 12 0xfb4d4628b70ab11a2ce1563f88d57cbd8b58b1a8249476a6a1b2394b70e5314f504cad61e25a9411f60b7176a08fb2941ca9a96d16e438f54c44a4ac93116d18a2dd450b99da2d47da9216e31467cb99da3ed4d0cf8ad0fe2355f0d92a43b4b7504cd1292b24c49c858d574d4564b089aac6a08cb96d514b9,U a85 0x1216b0c13c0cc2f0e4 7 0x3c46e8df0579ba518788fd1be5589b17711d534fb]
private def s311 := R7 [U a2 0x1364795e458e6 10 0x11a689792d63ec58cb6a821594e52905a4d50a493abe88c8992d629cc726e9c98a062c9114655cd514131c9ba726e81b529539374754f29850fb0551e5391b2274d51811611d215a3a5a512f1d2c28614dab5630a46929355692d53d,U a14 0xb32215b531304f8ea 9 0x8aa9a584282ae8b58b529e8a9693543ec454b71672ae4dc8f1152653911521a79907]
private def s312 := R7 [U a80 0x119d131845b0a1 12 0x2e8810aeaf847c71abe1baa68ea2c2544ab99511f1c6af94d21c3bc6a8df18e38c3c4cb4a432c718c72641de658e32f40733049b09b2265988b1d63bc3c447cdd32c07755d1f03b8fb5dcab9375bc5397e13632c7598e19620c458b338c1b,U a74 0x4ad60075b50d04c6116c 9 0x2a428e6f9362422a43f86f8f526d6d0eb1eaa18758fb17e0e626cdf3143ac7a9de16d2ae296b19d63d4fd]
private def s313 := R7 [U a14 0x221692c95a531304f8ea 10 0x28e5851d0e79614548ca9a21a4748aaa221a3f472a820b55742d46a9fa60472a5227637431c619fa39418eb693b5345f4b0a2a9c86a8dd1512827e8a09514342d25450d222464394c5a52a682445aaba232b49812a28e8b095145495,U a13 0x525583252a 10 0x3a54f2f2ba987070afa614b68978f34348e93d5a460cb39735444bd4b]
private def s314 := R8 [U a63 0x7f5b47319c1f584 19 0x1de20c4bae62f65ccb1a6e14e878b99f61c320c4b87bcdf1d22ee71cef5cc2eed19732c69b90f1733ec51044cdf1d23bd731b758c43cb9ae24384dc87af668c5a5432e62e6b1a522ae58c2ae9b90d814504a8b823d426aa39572a2be83d5512c255c1ee3bd512864fc605bf15771443c6c8fd2aec4aca2a255d7d17b3462f6d68908b9b5a2a2eeafa26edfa8e27e55d777bc43c7d8929d226a778d908338d71098a8e2d243c7daa250c9fb7228e55d292f455c2ead198f0df6ad73087aee44d7b10f58d4d1130b9a3ae38b789fb5629abd9735dc2eed59732f6c085bda32e6b686f8e358d5f,U a58 0x35675841316c2207c 8 0x7596a418a331c65865871a261962f94e2260e331c6f9d617cb3]
private def s315 := R7 [U a2 0xd22d95e45ce6 13 0xa69512ae23a534296c58aba7645af216d27e4f49dab218ea889dab655ca686c4bd8c7544ab8c693d564a693214634c1fdb113f2dec689dad255c8b5ac4fcab863a9a1675449f94d2aeb589c94d29655d870a6b7e29a565a112f31c648d35e4a7,U a61 0x814d8c92e0ed3f0c03e0e4 10 0x15ea584726e4d9890e9544296b28a7ad258cfd03da96b684d8471062cd5f]
private def s316 := R8 [U a71 0x135b56116c 13 0x19723e3dc55ca794338c21eab88fa9e50c37d4b2e6d38a594327e137594bc97555c44c9fab22aeb98475d93de6049f91358452c9b9590f723eab8c093f226b097369c52c9b95911f584585730f755dcb2641fc55ca794327e718718af16631cf714f1f68fa9a06f9d61ea3fb5613210c2d4a08cb1d63fb2e2ae4dc1d23588331ce30eb18e236658ef47d5f,U a53 0xc7511365d56037d42 12 0x769570b511337c5dc5f8f923a584ed0539062fd6b5145853f0971562aebb91351c325490899be3b54d]
private def s317 := R8 [U a67 0x9a538be4a960 12 0x25c37c9b0629361cc4dd4f2261da374cb1c653852c8793628e4b877906638639662da2d25b4a5887aaec78b295764c4dc87aee21e4dd630c71f63bd7312124a4c4a8ace23638c9b8f10960ef5cc4ddc11dc58cb39733822a30191a1760d61cc6111a1be22c4b1371ddab0879be32c718ef2e42ccfb69c87,U a63 0x12b539607f1b47319c1f584 12 0xab8ab949774525b91496b455ca48b0b8a1495f488b5a7457112556443c9b874874afa13f584b19573b42f42345eae2acbba26e525ad0c10d12370f8abbd226eac9117457714126ec78524524525ef834524875f4c789f937565bf]
private def s318 := R7 [U a36 0x5c0812c0a0 17 0xe508767c0beabb662b64d80ec2baaebb807ddf0aeb183c5972e66ccbb827a7fc4bb465addb366e18bbaae58c242a494d28e4f59f1291e22781b2d397d2e42eebe9992ac7896152c67c28ecf94b21c2597759d5f0bb0cd176394b38d5a96bb8d188b2d6cf8b3b66252b1afe0d912169cbe972172b08ab0ed3c52f,U a76 0x33cc93f0e43b0f0 6 0x2cc528a5a6210211d52d312fc212989e20b31542cc1f8528b31559f0b32050f]
private def s319 := R7 [U a72 0x2f9844a960 13 0x1be34646ce315128af48475511fa50c77b6a1f432261cfb21e5cd811912a250c7799635e2fc26ad9997286c38a88a91fa3bd6919b0bb6bcc38bf3c41be31d430f12a49a8ef5cc166669092622bcfb05f8bb38c6f8c743db9038c0f7ac51c4732e1fc3d44948d0fea88454df10f38c748dd4d432ea29351ea495430e092538c788df2a43d6159430fe3ec5f86e91527e6f9fa3bd71,U a41 0x139530cb2d9103f0de 6 0x14d1094d446c84a8a1d219aa884e8ab95f5454d14d4d515]
private def s320 := R7 [U a39 0x1785a1482c4a84c4b8 13 0xdd0a33847287a842d6121a5bce10f1156728b79ba618394c33ec13e648c33ac1aa3747584360c8f9e635642c5056f176394788599ba15610d244519c23c46e9961867d82ec7d8c147c3b87091e758f321c3cc32ce51a21862c23c452cb9324728cb3ac97,U a30 0x10d5c0e33c8ea3d0ec 7 0x50a722c64e53153457c5645cac64e4b4a7a2d255d0d]
private def s321 := R7 [U a41 0x5c198200bc2a1113f0de 11 0x15f17244d772072beb390e2625a48a98e18a2d4b89112f6282b197311557d0710726edf82beb397721c112508b91a2638a69694dc03d70cd498f1b2a88b4a82838b19392d22725a5411670d131c9baa226e17c478cb5144dd4b10c5a4284628cb53457c478df1372dc5a4b098ea884785f196a294b0bd83,U a1 0x36cea49cde 9 0x6382e49b97e34c6397a26a34c639aa2b24fca89352dc4d4cf]
private def s322 := R7 [U a40 0x1422656053110300fc 12 0x172125314549352a26584349298a4d4a891e0abb9a2ce238a175c59cb1bd61573145495170ca711b08d91a1fd510cb2a49ab22125314549515a42c22f4a4a6a18a3b8a75cc4342266f8e51e2628f59c35b414ea79572c6a885e9394d407f5b4a89355f59106295137c624e55a45ec3b47898a1fc2c6ca878b463b5355ccdd,U a50 0x42568561655e1142c0ec 9 0xf11aa18a639453d418a788d92e43953108b1967083945f9312cccd]
private def s323 := R7 [U a8 0x3c970438d639ce256508 13 0x46444434d6b2b652c6442f4b15b44d5632b261814a589594e4a5853d9115b575350ed5250905884a0fc4645bb2216e608a594d26a468a5935574eb1252321894bca5a6a7a88a91933459cac8564c30870becf8b3ac67a8ae8c8a6a0ad30c4399f52c9fa120ed534a494b4c45d4a5959322758438b733529,U a4 0xb53d4ec 7 0x2bc2bd7b2b676c2bc2bdbf2d60dc2b18b0be0dc5783605f67c5b]
private def s324 := R7 [U a30 0x5c4e33c8ea3d0ec 16 0x5e59534a189654cea2a61434a4a9151aa9e96d0e39ef2bc4d4f79c730c29d8b0859c73de578d19ef38e61853b16d48c5846e186059b3462625a45d8c5172e3898853bee27ad488390b70d8b131079142325f7352b18ae0a14f44253522a5b4a5062d792c29a9b2a88bc96d19a3644d5092d21910ed316565794d4c296d5454105a8cb15e1ec378ab13530ca713541c47a962a252d57,U a50 0x37ce42c4ec 7 0x1453460c7654a709a9e235463ad61aa31c7890d3443c4fb]
private def s325 := R7 [U a13 0x5a130521583252a 16 0x86ad656ca58748a4ad656d870a59fa4d4868a59debb89a830e5dc4787b6ece7aea1b22fc136ad91e2423db4e2ba5a5932091696ec41ad67e8588ae93214426c5490e385110a894b4d4769653a43647897508f0f6ae921534574a89693cd4f,U a52 0x16942161 9 0x8494f36e29abd8da8d96ac2d28e9090628d12d46ca1a9f8424a78ed47453d2523ea884250d4e453521]
private def s326 := R8 [U a54 0x358da328c8384cc390f0 17 0x84bc26e48d0f22845a8a893f69432e8d90927eb98a8b0e21a584de8588a72144456f5a430e5388491d3dc67c57a8ea588a88aa1a4253704289f5149e94d0a398315c3f8a74345351f09fa1a4f50950421c5b96757c5bccb9830b49114c45694e87830e438b714d27ea39f61151f29e88a90921aa296529a9b84fd4726ea594111543cd1,U a69 0x62d905e09b6a1722f94e4a960 13 0x2a22a2be88d1496b4408b79634d45cc7d8a4b5a3029a87d8e327d1d0b1aca292d693513e4385bc9f07e9251a27697d205d10f522643c608a7a6a13558ce394f4744341d4b2afa3b421ab287da3a1be3747bafa228a793e2fa3b481745d708d10d774435650fb474525ad16f27c6b4810c717621aee8a7aca1f68e8b0b5a29e4f8d6902eb85860d14f75cd68ba925205039da2a25257d7bc525bf]
private def s327 := R7 [U a78 0xbc3b4e0390cc 16 0x2966fc1adab0a947c47c1075bcd591f154304296244083f91f25d9b16f20e25c9bbc635626eb791f72c59c8388391f25d8308711f41c4b83147f1455bc8f8d59bf23ed9887b06b38359674dcdd0b110e29426e588bd314e508f9b51024c4870da8aa23e4093141c60cda93159c72c4c51f55ccd,U a12 0x6343d1612b 8 0x21e47c5bcb713f16e25da714929657d9713f21eb38a094d41c4fce7]
private def s328 := R7 [U a5 0x540b04f149420b8 11 0x1961a23ec196bf99325e1b85352f1963b8970fb08e1dc5f67c1b2888b496f296bf9bb16f2ea15aa69610ef1da8891e2de434b387bc6b03b086098b35ecb9a5e02352cb984109714e0ec258f22c4cb0b527a4a4908d937632c2173de1b8671ac258135ec25d7328cc3,U a4 0xc52f0ed 6 0xad0ced388f8e723c1c452d351c2ab81fc8f0ee3bd2f]
private def s329 := R7 [U a2 0x340e7 12 0x1462dc28d390e755c454a6a5e41c2bc20c5a4519562ae3c8a08fb2844f49a96a5b85789d95a2ae5fc9b1725d8978488b717a2e45a95e1362e4bb39cd503ec68ada26ea68ababa9c85087916a9a91931427a534b716639cd9,U a21 0x50549 12 0x22a4f4d525218247c799562763ac8b0d51bd5d15d2f24c8248911fa28c6c9a227a2b24f4d52de27ab096a1ea47541]
private def s330 := R7 [U a79 0x357319c13184 17 0x38c8f8bb0f5226438688fd24a3a46391b1763bc878fb13721e3ec7510f26e3ec876543a4a793111f21e759131eaa68b195713221c468d54a43d447db90691323e4a09590e363c6ac8faeeee87db2a4a4bd0c70fe10f1de31dfb0ef6fcbb0bb6ac1d66396726e718658bf47d5f,U a53 0x5a5584216137d42 11 0x4f4a6a7e27ab485e8bb29a584628bf21a425390c59612ac53cc71aa29e71aa20418cb53cdf1da3d521]
private def s331 := R7 [U a18 0x35cca348de350c82c4ba31151 13 0x9798a2fc5a85f8b51d4254484911e224259cac8f235624ab496211e242358a11de60856c8b0931849297e17e2b44d976a6853434af215d4854919317527ea6ab2c1826cbf1822ec990c11210b2b482cab22b24c890a325e8a89d33ce1fac18a8a8e56cf3,U a28 0x3b5615c0b0 7 0x17b30661cd782789f65c55c65a3e0be47d67]
private def s332 := R7 [U a15 0x32cd2378c8 12 0x358b112f1e66284948e9e210e9b95a2525084c8b524a4d4b912f0873f4888c12ec2bc438fb09b95a2e4508be29e3b98625e2bc4f85447d98a2b49b9291723b8568b917c60c979365b89f8408735841161fdbf3562ed3704d4fd214909724a4bf,U a41 0x199200bc2a1113f0de 9 0x2dc32c9f0b3a0e55c9b89b93e1512ce5cd0726e578df10c1515bcc1a0e4dc6f826d6f2dc2f]
private def s333 := R7 [U a41 0xc9441082a0df 13 0x10e1ec1125588715e22a434e915144416a8f91521a7e859d7b08e28ae79463583f8db9a123a3584744c137264af095112558a11762b253cab94d2723b4a31dc44c3c8910910ea5088893a0ea274992cc1564ddbf19a1d4222338870ee508c89ab1ea046ee9415449b,U a32 0x37cea368e6 9 0xa0aa24851d1572a24e53b19a27a1568e9f21412928491d04d93a2d4c33b430cfd]
private def s334 := R7 [U a63 0x675b47904d1f184 15 0x868758c58af08b3ac1b18b2ee3ac2f5bc3ac7f0fb47c3ecf71c63162bc7587585e1fc8f8f71c6288c49731f64dc8787582f0fe1de7b877a3e1f671ae24382b44eafa22ace871a1a3f43447d871a6e43db91370ef2ae5857372c990751321d61d44c87a98b15e3ac1b0eb0bd6f08b1fc8f87591338d5f0d59d31fc2626b44d30244c689c627e7b8b495747d4d,U a3 0x34ce63413c2e91e 10 0x4e43bc5ba5214b2b65ac59c97a4216e949aaa68544d51de92877a7a136464dd]
private def s335 := R7 [U a34 0xb92a158 12 0x2945c847cd5424669ca2767489d8e91a6798458731630a35bce98fe2de60c573ac27674866832cd5424e51e608b0c59161cc1b0aeb79833ad671630494d539479a1247457c57c57d6f3a63f8573adb701265bc8f9aa8493b19a72866885a124ece90fd1d234cf30628731463f8573ad77,U a58 0x334f83b0e437d103f07d 8 0x4e97626cc702b88759c20ca598e65c8395e05b066b98578c752ca7]
private def s336 := R7 [U a51 0x17e5a942581512c0ec 13 0x5ecc08b3884aea29ac0a421ee51cb686ad832f65dd712c22eeb58cc9ab212b3a8a1353dca388eacea88b39091c24c5391d309378ce59931099e324d7b09310638c524cd0bb3856b55c5444e51b1451ba8492122217151459d5147591,U a80 0xff270f06144c5b0a0 7 0x6697e1822fc879c619a41c4b9d60b36cc2cd5f31c28cdf]
private def s337 := R8 [U a45 0x100525cc88268ac5814e 14 0x8a8c137c2e44d97e3bc32c26cdf1dea386f8ef1872e637c77a8e1aa37c77a6e2385488b2133f26ac468c137c374af1de3b82a4779262244e83b9361362747f31c3d443ceb1f63a447cef2dc1fc2751f0a5a3e51dd70929fa1d2868c191f6f418e3045fa3eeb86e0a11126587710f26c47cbf68c504a8931292495890468a37b447dd71255a52125c2424549a8688d5495512b212e3bd4729283826aa79632da7e8f51e23bca7,U a34 0x22569260b82a158 9 0xd11a60fd334648d33a432ce507e8ce1566592f37423ceb16d0b51a632c75ade1963e475b0624cf3]
private def s338 := R7 [U a88 0x3f4b9 13 0xb491229a3d8a512115f17ab788f13a514eb03d8a52622d2a682349b2cc7599a29a2cc5288d92e62c5784e92928a7598a0ab1572bee3855bb62bed9936292544a6b162bc759826f829a5256924224aa89827188f8b3182534514a89c609714abb94d3bcd1,U a58 0x385113f07d 11 0x10e02bb42264a49922c43b4ab96a538688cd28c162539962133966fcb78d660c2b85340787358c5249b29cc7]
private def s339 := R8 [U a40 0xa95609832111300fc 15 0x4e59f2070dd82b7ac3197b85cfbade3062b23645c9b362c1e238476952244608670c110c27ac60c10dcfb81ec3711c19c6587b7ac364a49412522f4628c60cebdade0c50dc0bae6d385446c9412222e43b3162ac2b25442e54519c1b2c596b2f6318a897b2d63dade0be366318b299f3663d89352c5641ed4b5cd970a69c229a628548e10a91c2eb99717c42e7dd4d5fc2825f6173ae10c278a387d67,U a41 0x1092a5113f0de 13 0x9a93a31c548d9544a49452b2b78595452b25257311522218e9a9492822a2a2ad60cb17a5b56f14531e5bddf14d5fc514a694167d63]
private def s340 := R8 [U a26 0x37cda3a8ec3d0e2 15 0x6089a95d18b534d504b0c2232ca8a32f42b4314cb14b4bc65c9a8264c51530c86293580ca313529230c52897a62ca8262a8a5e535ab2227682a24d8c5444608519aa7d85acad9152be4d4b39631a6282cc8a0b124c8c591f46469c104b694614d15455cb19352825449d0f25284bc893b62c256ca089b28caf151242534a099a6484c88c8992bc534a5354fd,U a40 0xa9260fd 11 0x60aae182b790f0778e13346c8444ed1e23846c952304670498568f21de368913346c856952304370c113c384af]
private def s341 := R7 [U a25 0x139260d5 12 0xd38fa2844793608f0ce6a8bd19227a9d87293d564a79721411e63247690e5643b52108f0c16753d3d420e4385706724c3548f0628b622c4d81589b64c479bb27ccd02b07617b1224846769c5a469ce7ac63d473cb7ab2478c58b7ab210eb197741cc3,U a63 0x14952985 13 0x1071d45e899544b08a08a08898de16d9b0e323e484748848de16daf14d25c535875a429ab49675cc37d371312123acfb]
private def s342 := R7 [U a19 0x15b3391e54132388ec 16 0x9e97a324788274518b71264a83e91f1f64d8254931362ac224a328429a3a85a8a1264948bd23cd514b20e4a46485a97a7489e92534410e5e8f119217520e4e457d6b1291b45ac9d17aae915137494132494db9c757c9b94753451c6589b14733a47a7a6a847c62a9a4f431525344af0e922a4f4b9,U a8 0x3cd70438d639ce256508 8 0x5f2c653c618598cb21c30c770598cb30c671630b130c97]
private def s343 := R7 [U a85 0xfc2f4e4 12 0x879d239423e26d5f10910f1ac8faa223e9a88498a14d121644d590f5444253509b314e90cd1ba7e87491f21a7297e27a23447d5113d3c65ad4326a26a6289a89f96a1a22e4e59e33064b8ab50412153ca504b8ab53caf13914351454515139435090b5474dd16332e5ec18a468c1544425354dcf7,U a45 0x50d4a5854e 8 0x1fa1da86aca1ea3f5750fd21244c8691f4d420eb19511595a5251630ef1724248f8eb5a56d]
private def s344 := R8 [U a74 0x1d16d0485f1603c09c6156c 14 0x8691d06fada2c69a9512a43aca798a14e3dc29c7bc1a12952cb98f14742cc5f89607e4a4a523429c458538f723411a9a9511523147706595e2cc45896e08848b39517eccd8bb23614f294848f518b2ee67c75bf616a5859b17646e19057b1667ca785d9d6f694614b15217a2ec7491aa885e8b524a3a45d8518bb1c43dc8391a2a53514b2e643cc51fad58748e344429cfb,U a16 0x304b1 9 0x2b60e662d075dc2c68396b0ad98a3548f1e6b38b397f4dc1e6488b51ab5a49095153c3cd3f]
private def s345 := R8 [U a69 0x1737c1a82fd4e4a960 16 0x6bc44ca7b2e2a24942bdf50af774584928ae1d47142a2585f53d2fd8b0bba15cb290e242494495e913526248492bba1de1c6ee85791371475089b8a236585dd594690ab9637ec4945711322ab2887907262344908bcaa2495dd12512515cee8718b9595e9125714a511524a22a4947512515c4d48691524aeeab2c78578c716329efd87516124a2b898913092b1e61458d9132efd87516359469071ac61ee2bd4f26244ca516317228c7d8578ea29e58d651132c62bba215e31c2bc63bf61d449457565d70af17b31c1e2639071a42ae9a892aa21f6a09317442bc63ab215e16afc877b9a3c48390edf852db52364dcb085bccba6a45438c77a4a5b5fb0ee9d74d48a9252da3a8b092515c3ba75cc7a6a4949892159577,U a19 0xeb54532388ec 9 0x5188912f2844d88a93529a568a68b49ab1469292122a6683245e8c32c652c909fa454b9]
private def s346 := R7 [U a24 0x1895217826108 10 0x2be5adc334e2ac3b4628eb1c2076cb8860b5232a78c3366106b1a1607d18a4c54f56c69ceb87593e57d6f0a11d24c457c53da714f64cb587497916b4c42f5bc13ab08a59722ac788a5ade8f82d5c334e0b60dc5195627eb7a1623e1a72e4b0a9e29e58d6f56c87,U a67 0x1dc8853cbe4a960 10 0x44c718cb29c1472a4588ab93729cdf1964d8418a70a514e4d98e18e59859c9b9be3c43047d93f3acaf]
private def s347 := R7 [U a24 0x17826508 12 0x909630b18595e4478c53d44f51d17d0b22f2508cc97d1e26285c9d2a78eb085ac615b326a886ad2f1d2b1885a425754f1411a20deb1a1e21656d5f0f50d153d3f69c156a795f27e0de27c79886086cb858cae92153caf93f42c10b10ed381f53d5b0eb47d87,U a3 0xf53a09d2c13d2e91e 10 0xbb93e1fc3148f27e0168b6aca6ccb51326a86292527a688749ba5f8b7]
private def s348 := R7 [U a41 0xc8441082a0df 13 0x1dca3957088ace0fb47ca78d596f08aa6a3251f29ec382c4fb1962cd9715917a53c5a8cd2deb390e0af8be2363d8b31d6b385bcfb2be5cd770889aa2ee5590d61c770598eb5a416ab495604eaa23ac4717b2ad8703b2de07c1dc43956b98b09111aa534d185345f1d61b86710ea5a8e2224340c959c5095151486a120b1aa2335b50c62c5154dcaf,U a54 0x535103e0fc380cc390f0 8 0x1ea29c5041fcbdb7e24846cb528253c274a733429ca10a71a22d21ecd7a9e50551]
private def s349 := R7 [U a15 0x310bc2e0c031cda328d2378c8 13 0xed27252cb28f959c9b91e2722ce3f89b91ebf84b86f0f313c1fa9e34e1591fc178f60fc565574fc64c4795743c2e44188f139564a5849460ab211ea58d60a51823f48f0833cc9505318223c4fcf32c411e7e8c148422a4d54f0a591e26c41a4a1365a8fb4bcaf,U a12 0x2c4cd3cd2a 12 0x11f020cb51ba3948d08d57c54951046a9a2c46498ab3859cfd83e15159ca58bfab6e189e9515bd0714b2a25bd47]
private def s350 := R7 [U a54 0x394f0 13 0x13e2a252ca49391a24385e86e8d11925d8454a513721e8888891351c6499a2ee32e1fc8729e44c9d11d22643cb529c2725444386728e4dcd109b9b53963599f28e6a84599f13720498947334504cb2bc57c9b8a896927e435411f65b87d94b137454f7,U a14 0x314c8535304f8ea 11 0x55c18b534b690d3942542e98a2d428eb0a2a888bf8cb8a743c4d54f3f459c4792917258539]
private def s351 := R7 [U a74 0x1d24786a075b40d04c6116c 14 0xf51d644c44c75b4e226af83ad612ae59caf9321d63d498913534424988f52265e884889bba5f444d351aa1d63d4898ea1d6145a7075ac21eaab96726444cbd1572ce5852911357c3ac7a91309b1d6d383ad612ae59c990eb1ea4c489a9a18e44cbd109226afc1a168398f50df17e2cc9b0c73ac2cc37dc731618ecf8639d65784d95f44d59,U a54 0xdb328c8384cc390f0 9 0x2cc504a5888a6e3dcb381058b3425248e94e668539371ee5c8b19412be43cb7]
private def s352 := R7 [U a23 0x5e54842138 13 0x6b0a620c53c8f90b2b6b583d85364c106688cd1c251852d6f0ae2accb03d99a384f306583591f34c728eb1c22b80ae1ad8321647cd51c234cab1210d51c2518a5996276c9ade0bf9aa384a31e6398ee1d664c1cf484d51d63947b1e632c97,U a38 0xfd3b0b1 10 0x294e992629cb78b79c23445bce502b4e14bc3846711e5d8294668c34f48689ca9a4d43847c8c3394b7]
private def s353 := R7 [U a46 0x1c06b06d251985c148480bc 15 0x2e6878ef0b517e2bc778ee2261bc2f8770ce0dc5446295e2be2a2b194529e5f8bda1e22a484ef4dc39e9290f0fd2bc77aee1092fc1dc439be1e25dcaf59c2130d97b2a2113212238714d42043b49510e23cfd0e917a4f41d24f45e8fa2c6a69cf284a89363bcc70b19131eaa69411151ea424b6aa252507,U a23 0x2254942138 8 0x9db26b79294445f54d0d791e47cbcac219a384f3]
private def s354 := R7 [U a61 0x2e4ed3f0c03e0e4 13 0x13f49461cb511528a8489489f8a388e16d873362ce51c975041cc3f49912122a125544a39596e4136a895928ef797a2f668cb18bdbf624a6fcd1bc62aecdae2534484484485b53ee4089728e94a6e19a5ec1da4d877166ab8ef894a6e08e2bac61669fa1e2261022b46c93615a44c838a62524dc5f1412cd5f,U a18 0x354c82c4ba31151 9 0x5ac4c88f0c899f2c4909673f41423bc4da9a26411e4d8ef2f4d515a16221cf3]
private def s355 := R7 [U a70 0x165 14 0x3c47486c91109b3a5c90f11da36474af623e2ec6c8dd1dc11f26c4198e1d725243ca5b4e2e64a4b490f55c25c87ace1324a53729c579be089a0e59c0a6d5a6e57825dd708f8a67cd5f16728a6fc59c5c8bd5bc3fa6e52cc7083a6e1ab3d6299f357cbb3ac1292bcdf3dc29c6388326e57ce3,U a57 0x328b637938440fc 9 0x14ec3860cc71de3ad4f10d2226f9091da26a5345151b20e26a8990905653114a534c743541]
private def s356 := R7 [U a16 0xbb2991e310b0 13 0x2b8630e616756c3f94716c15c2b1390ae2ae67c43ab61fca39361de27e3187309606c4d92e1624849e94e09e8f620c69b7610f1dead8a775c25c3389b1f6c19672dc51ccf86993520e29d0f0398973146493e14e51d3f2cc77c2b86c8be43c3f82b65ad4f70c9b93e16d69c2ba7e5d82ecd51a2324bf,U a18 0xdf350c82c4ba31151 7 0x2fa62c9d07b25e3cc88a1a17e18a4345093620cd509115d2b67e8b50fd48537]
private def s357 := R8 [U a73 0x6a0be5392a580346d59c13184 17 0x316564b089b98758cab8a18ef5cc5cc5a4a797329658d871936dc61cc597365c5a5570c39372e6f482712126240ace1de544344a490d0a8baa262e09a329259c0981c2a2cc9a3382524b39021521eaa89f212e6d4659814d57d10d2922a2526250b0a4a48498949204544a4b9624a7c8c0a6ac48495512622e69a892ac23565a54563c3f45b4778fd16129204c0e292584811f221a49490931292b2852565222a3b421f622a49551131292b68cb9812269a8ef565b9,U a87 0x3c5855b089 9 0x1e213628cdf0a331c26a218570d627e458731965f8e3]
private def s358 := R8 [U a41 0x1082a5113f0de 13 0x2e4f384e28ae58868869e709ce58a20af77c3f89f0ab0abbbe1d89b176f38a286398706c4d8bb72c43173296132564a8ace61c056c5949132ab8be1390ac5054910d264578f604e72c72c430992924484dcaf1325247b1672ae2fa9a0e588617d310a28e52bca48f628a434895a461c7284116128a17c10c61c5f0542ecb49612c6334ac882c583c88d192284990a2b9614572c511452a228a545cb09c444e5a1f10cc51872bd15,U a14 0x1494c1404fcea 7 0x67cc78c3afe3bd6918735e10723d9f1592dabf8ef5744754b]
private def s359 := R7 [U a37 0xe2244b0350f4 13 0xb695f2a24d8a495f2da5448d18a2b67e84854d0b74f42a2989fa7483049b1fa314b68b3a7626a4f5592120c10c51b56908e9415a4fd16755c2b25954716928e5753d292909ea0fd3349e92f3b44f4a69353a4d50fd08d1fa314ed0242b694d3d44bd2523410cb0909314484fd3c4d1,U a24 0x1b53b1505257826108 8 0x23c4f8ab15926236ec192f18752c9b02ad870dc2c2b492119c3f98630e1fc87]
private def s360 := R7 [U a38 0x3d4d42e4b0 13 0xf5324688cd0cd1a2298908c91a25387a8eb21214a3d4849a23846f0cd18a3ac7f0d123c6fc424688e11bc2126c8e119a3f88f5fc1fc3e63f8976ac59cebb9e121364748e11d6b785caaeaf82eeb798315c1b2385771a33567592610e3fa7e1ea424314598e93349f,U a15 0x2e4c031cda328d2378c8 8 0x15726e2ce3f88f1472bc2c53f21e0fb11eb098b09b0ee564c59634dd2f]
private def s361 := R8 [U a71 0x2696007434131b56116c 15 0xc7a9616161d4718b1971763f58753c3823b8b691a1d644c849315a488aae1f626c598bb1962fc77ae618753c61cc7a961ed1dc5b4b091a26288aae296382445575cda71652e617647c718f775c51c8f8c397329eeb8a7b823b8b08a7925594455b514f51c494a7bda2f6564b0892ae6eb8a092529ee091a0df30e196a7a8e286718f75a432c5ed6118729eb48a7ab222622c4d8cb1762fd736ac53c92afe1ee4dcfb534374718850eb1c4608989133a42fc7491332cbd,U a51 0x48ced 8 0x252ba96529a29a524a8a3a1da2ce5dc5b8b3b36628cd51450d25]
private def s362 := R7 [U a52 0xc95616842161 12 0x23a2e43704616b2ec558e353c24c5d90e1c65788e9d605590a156608d51ac2acef0931763b8e371c12e27c7b12124c5d866956d382ac25b1611e38c2e4370ab12c11ac61434748f9213ac2acaf75c1ec5d89c9de38d77,U a36 0x2a4802c0a0 10 0xab0bb9c726cb18559862c62c6674e99421a6365312f22fade16f27421cab2523c51f03cd6f2fa4e8689e22ad2f]
private def s363 := R7 [U a50 0x220982e0ed 11 0x18a9f95f0c51b258cb78ee15e2fc3140b91676c3f6498a637c2c2e18e32de3b813232c8b1462fd9b0589162ec5fb6603336645b062bace17e27c51862cd18bb13e28d972ce16a3146c8fb2fc570bf13e15cb783b1dd57,U a19 0x13f38cec 11 0xa51e45a9af05794b1631e628e4989b674d796a2c62c6ce9af20c8f1633a451d31]
private def s364 := R8 [U a47 0x531d985659602f94e 23 0xa394b13153ca889ba9220e4c46e8878f11ba3484dd5113152ca7945137525d115129e52453ca4bf629ec78a7ad628a4f5476e42a22a20a84162c628f120e525e96b441c9888393110778c41da70cd1e246c898fd1ca59c59c72b4e2ce395c589432cb38e56b44c46e8c630a4c44517963c690f11ba4c483ba21af3ac6e98520e4c5b90988a882a1058b1e23145854920ef4859d4529653c5b5492c57d083a6e3ec6e90f5945244d96d0d12f6694cb96e1baa88fd1dea087a96109cac61deb0a8a52c5b54f16d525a1,U a44 0x584b839cea380f0 8 0x137086c18598a51d6b784b92614b4248995e0848eb21c3b97e2122d4a092e8f859c8715925d0f]
private def s365 := R7 [U a33 0x338f53f8ec 11 0x354688dd00d92612c484dd1a21a66a85395b15b344304649aa18a6e9361aa374a54ec3546482d4609aa34464ab21aa34464a9e5c85050d09f2829a82c44f98a2f5250a316a5d42d460a1a0c5274608a35745bcab9514d4d50c13240a31a62a45a98a2ce478b34945450d34509,U a81 0x9b2b0a0358b8384ec390f8 10 0xa29ba43ccb1b21365f8c10dd28213622cbf1a2304870d11823d8a28d117e3046f]
private def s366 := R7 [U a53 0x5d16037cca2b09830143 15 0x292624bd8b198b5443b4a39c22c69a8b789c8f729a3646885791314d5a4e1af6468b785994d5ec3649f93d2722f47bb2e624a908895e62c89aa20f512cac9471da7094305bca916f1fd6d0d127235488af627e7095116d9b04686354447c869c24d4a189c8a88e14245ad1f13944489b862a23849a9436bc1ee5ec8d1c2226a894366c83,U a28 0x915a0a84c5605c0b0 11 0xe630db31362dd870ed0ef87916a708f11da6199f136bd983]
private def s367 := R7 [U a16 0x29d1e310b0 12 0xd11470c573c4da7e28e3245a93927c8786291e06c8ae70c55da743c18aab9512d2a78ab9071574dc9f1a70dd15d3f2ec192344b911e16a868a7a6e538a38bb09d176628484d51724dcd913f344b706b30656c26cbb05d93a2a46098a06e1062cc4f344484dd0c1324bf,U a21 0x5b4951610c5c15c48148 8 0x839632ee2f84798615623caf05a8fb2bc4fd8b13f1f69db061b757c978b1a1e5dd97]
private def s368 := R7 [U a80 0x159d131845b0a1 11 0xa59572c218ea88ab9512c2ca8ac9612a255c3bc7d8cb18ed38ab951654871431de26eab96d10f1f6b0a5220e1c6638658df18e38c8711f1c61685f8df19631c71a52af847c7185a1c60d85f8fb21c2fc788fb4a54d0ef236374374cb1c631cbd,U a73 0x6b4ba3f0040d19d13184 11 0xaf8a737c5bcc717e2524fc7e9132de2d25f8c726c29c5787e97e3bc8b13522a3d4d98b79362de4184b8a66584d8779961cceb]
private def s369 := R7 [U a71 0x9a2f835131b56116c 17 0xfd2262e65db6a1be4b8718bb1f431c3988b16638d9b0df1c63a5811960dd53ca3943296296b68a7ab22eeb086e90f26eab8549431deb9b4e29e4746685d9d63d4898d591f0e32a2454d591f0fc47c6f15123447c570eb17b564b69612aed08a78fb51c3347a9da168398a799a3d48988f9d60d86f8fb24a2887b453dc12343b8a8b561d6b48fb21d4d,U a53 0x993016b5d16037d42 9 0x2122362861fc830633065185a8f62acdf0a39be2426254f3dc44cf9]
private def s370 := R7 [U a47 0x7308214c2e191612f94e 12 0x18520e2ee6144f4a4c3e2a2525d72d6dc8a493d2ee3ac525075645249eb420b3614759071baa089e8fb0f524a608dd0c11bad78a88a8a7a52585086a722b29094924abb8485652da4f4eb13941de913d13d292608dd1d66bc5d4869255dc525070dd1d66bc525070a4ab2bbb5a1253046e9af090ada43492aee3ac345077a6070d097720e9c9252a2272a48838dd4f445,U a30 0x42ceb3d0ec 10 0xb79632d69a861a2a2e292aa2272ab8b196526aa0949]
private def s371 := R8 [U a71 0x7034131b46116c 19 0x51c454639ab29c8f8f70c738c5bc3f91f1c6af826e4fcb10ef2dad0ab235a44c9fac20eb0ae7ed6f27e50d510df52c5dc75aae0e31ee6f8a71515047d92553441c23e4d8e331d5f0fc1daa38a18ef5645b444c7abba2344947a8898722aeee8b116d17446b8a11aa38929dac48c08cb86e2de55cb98f23f489a6a2865cc3b8a315915728652d5170461c92ad21c65c8bb9736ac7dae218b2deac9612a255da719f2ee62c5a58712555d4d08b1962cc71abe438768e905c91127e4d88b19628cdf1de1fa3d4929d616628ce34a43ac29c8f97e08f9d6374748d926c5198e3dc778598a338cbd,U a87 0x12b1356c28488 10 0xcb87a9fa5b4779430ab9d738a5298f11351c50c77ab2cd85a4c79a138a528779435643ed4778c684c78b696151d83]
private def s372 := R7 [U a74 0x1b40d44c6116c 12 0x730be0e6a285d8c717e32d4f0a59631fc58c65bd61bea188f8cb3bceb0a70fe7ac32c6fa863bd090c714e32c32cb33d4898bb8b794723e75853a2605998e758fe15710712e2ae20cc780c55de33e675871a26f5839859aee62d430a73bd9b,U a11 0x5c5493a0b8 9 0x28c788ed1b20e128cc997f44424256890982ab830d6d262658588a7aca504f30b6a030c51822f5c72bc68cc315767d2f]
private def s373 := R7 [U a9 0x1647842159261483a0b8 13 0x14f059ccfb2e9d8c32cc2e45d83585d19a5a8be32c7d9160952ec4ec12a5d8be598bf20c3845349a8be0c665cad866ad652d4f066a324d42cce10830d662a7619612a2f8bf30ca30b30be20c6581ad3b05f1962ccc329e7a89c9da3cc9f,U a35 0x2e530 11 0x29ab18b919a4c4849d21a71494a45d4c594921caf8ab963262a69862125e8669f27285051d1d234cf3]
private def s374 := R8 [U a63 0x19d1f584 16 0x1d23ac719572ee5bc5dcfb0df1d23bd731913d274c86a6e43c2ee4d8b787f1c6758af2262d24dc3ac898ba2a2524226f788998f744bb8ba292292038f5115dd16900e0a47a8b48b4bae684ac8ea2d22d2eb9a12b22e8b482ad68759135f4585351442266f8eb14938c7790eb889b93f16951c13f1fa304639d62bd6f54426a6e4e5a8e47c4dc0713f0a45c57d5844fc9baae5e8578eb0eb226b88495672e6d6843d772ae15eb9b961f69a84dc7dace1be32c77ae61d6ab83622a344e689890d5e4d19251443eca09251a25e849438d411f64dd670eb55c3bd7321d4d06f8fe1153ac6f8e95bc3d4899c647d5f,U a39 0x1682a178520b14c0b8 9 0x60c3ec6196228c3ac788c9172a58384728f132c7d86595f3ac384759e64383ccb110e52c97]
private def s375 := R7 [U a53 0x215605d0b6378ca2b09830143 14 0xb796339613f3343bd092a24e421a5b96720e72ad619678c330ad1de2c668dfb0e321ab58a18ef72c7b0a38ef78ce58778cb0a644d6b18c31c930a4ad620e3dcbbac65c431cb5a0d26251cc4aced7851d672de42664c631672de3d9fb39631667c51d4f5adc30544ad3124c5670aca8a5454727e28e524a8ade50d9b,U a81 0xfd380ec390f8 8 0x6c91f08d9453747295e1b2538314e513119a6c97e19a145172628cd394b7]
private def s376 := R7 [U a53 0x501365114a540ca584c037942 14 0x1ea4345ac848f51da39486ab2084a2a18b4248890d6bc384728bb1b2445074e45c4e99e722a3ac1835d475d652e2d798531c6bc758c5b8e0c1aea5f5af0beb5e3e894942db96e1393b4708ef1ca83ac61074243048990d58d6f0304bd8cd424625752ca212b0b5e4544258555c071394778e1424395250ef5ac59cdf5a53d,U a12 0x17119c823c83c1612b 8 0x2ce29c3d4b70a713b2dcef0c52168787aa8e1ca2ea9a9019ef1d667d4b28eab87095728e50507]
private def s377 := R7 [U a25 0x189521784e108314d4 13 0x9c8338a369cdd8b7ad623e978544b194f2965cd2f13d5ac21e5bcf528cd10e910b4bce107eb4e6ec43cb7ad613a9799a0934bcb59920f14bcaf94f16b5bc4f44bc8f96f58c8e85a8a353c29e609ea6a85192f3841c29796b32477,U a53 0x1274491c4389930143 7 0xeb36472875ad22da2dc53cef5141da3dcb915e3ad51057a8a3d53f]
private def s378 := R7 [U a75 0x4e542440fc 15 0x7a9a23a4c714737c758b98971de2b406c399392ca4343ac290c1ae62b4778a2be8be9a519425c568ef0c511e3a486b9a2123ada50ad1debe8f20fe5bc539831aa38c68b225f8758778e360c57cc18ea1d6438728e31a24c8a4a524683e4cd1ea3aca296a18325253426cbf37c3ac7298a354a1,U a48 0x892c0a9540fc 11 0x1630dc1c23d8e316611b1c23d8e30dc2d8c1946b7851a7e3ce286b789e0e10e116c46c376cd57]
private def s379 := R7 [U a53 0x481264491c4389930143 13 0x16d57ca79671771a72ee59d7309e9de4d5af3ae2eeafac61352dab194716d53cb3a8a1bab483556728e1676bcebac657d51077951514b2a7e13d3d45449a93d17a7589a93d37c3d46f9ba13516ea29513b513,U a73 0x26d4e5819c791b413584 13 0xd11ee3d48d8e32863bc5447e8a8b4a614ce9457a444c65d510c73f44d9431deda838d4b1f643cb9b021664b8598fa2825cccb]
private def s380 := R7 [U a17 0x531305a1085e15852140 16 0xa88544b1b0667cbf24256439e64cd58bcb5a644cf97e56490890b0e1b24848aaea2421191b26a8b08c73045697e3ae69d7558c3546086397e5d43c5595a54d0318c124a3cc870adaba58ca897e2baaca6a2b205acfd2a2364d529a5fac65a541,U a67 0x8953cbe4a960 10 0xb988d90d1e213738c8f89626e3bb8221a3c458cb39737b45460323450c9a8fd2a2d5838d6d2865447e8ef5a4344fb]
private def s381 := R7 [U a83 0x30538440fc 12 0x56437ccd0e34744d45249f9ca37d092260df0b39be3a47785ec184348a949424668ef1d2498599c71360a2b167bc9b0bc2b8bb9ca3a56f1452264940e62951d0a544cb538d6911f13628a5c87791b21a47ccd0570b324cd5817ade1668f8a29d210d2de1785723e6fa1244d41,U a58 0x1393f1106159c1316c2247c 10 0x361ac2845a9361362924a47b9922d4bb146638578f714e718ef]
private def s382 := R7 [U a58 0x35671841316c2207c 11 0x4936a604b520c29e638df28c0e620c5198e5383f8ef2be1eeb187591b23e3947bb565ccbb11314e37c8396621e14e6e99609d1522f48304188f31c23c459ee5d81cce329c28429c6f992374cb02322629c6f9072cdb3,U a76 0x33cc83f0e43b0f0 9 0x14b0872ceaf8629e24dc2227e96d18a14d3f678cb5aaeaf87e1664fc27eaf96d18ada89bbc2408be8aba9650531]
private def s383 := R7 [U a14 0x2cd5a531304f8ea 11 0xb49151291574d4a09fa17f2ae6a8ab90f23d3909d1762cc6995a15e34c599e615e34c59a0e15d29a9c8868c596d5352910d14757541232b38116578bb1666a8dd08695e29c5998a16663b0622a41c8c872a522c65754115d4d591,U a67 0x14c9a1d88853cbe4a960 11 0x6f82bcdf6fc3443b9c104b0eed597f10d5a5790772fed186e93753c29cd58e34942bcfb]
private def s384 := R7 [U a25 0x1095e138260d5 11 0x4945a97a3cc870de28e19c3785c9f30ee1bc9b0a8ade51c8730c31eb18adad61ea4745cabe51c930b90cd2d451cad0a8986186334ad1722d4d50d799d2629e95919a52cbd09b10e7991e19757c5456f0b79ea4c54b16f51cab,U a19 0x4fd1f54132388ec 9 0xb4abe2d69796f28e1b2d7858d5f25e5bca388a9512c6d7842d5f25e51dc123c51cfb]
private def s385 := R7 [U a52 0x5e0c85616842161 13 0x3b4528759264d40e322c6589328446c7d13f23c8691f16c2ec2844f8af32c5bc8f1432927183e1961ec7588e14d78c535812e670ce797b0b923658c2c6c69792a2a78eb7ec1726856333e3ac396b194353de7075bb622c3ad4f6ac2f4609752724fdd30d994334660d4f3162bc484eb65c97,U a84 0x3f4f8390f0 8 0x8784d50919a2e41fa4d51d28a788515091363345c9d212e3345c89b364bf]
private def s386 := R7 [U a86 0xf1 14 0x8fa820e31f4e78971ca5a87d98a107504cb17e11524247c565252d4504c71962fc9b0b489b8bf454535210908f13dccba3652a9e2364848f84696d2fa2f49eab223eb182729b95f17e8a92153cb912523e29a5dc83a9624241c92a6e504f509294a4d44fca688f8430621e45a94a7885349eb0638cbf1513ed1d,U a21 0x4f5405b0951610c5c15c48148 7 0x1972f643c41ce99e732eaf85f9191f6bf86692918319a15e90aba16360cc88e950577]
private def s387 := R8 [U a69 0x17814c88269732f94e4a960 15 0x24a28a2297d1974d42c6c98a7b2e3a865d7d26a588b19bd5942ded18a7b2efd828cc71ee41dbf14f2c644da70368f57745b4ee8ea24a5857d06f5d77ec55c83bba2c4dfa6a1d644d6563c28a494750a49622e8524988ea15c524b15f4494ce89282a5f43f4750aed688994f5941fa44c751572c43f5654d46bc53d977ec136b28a48a488a2da2e889acae28c28c288a17422d6575c52498afa26e3dc83a6adf89299d02a1d42b889aca1d653c89b8a2c644d350b11491497141c8ba115e969dd107e8ef5143ed310df2123ed5129228a53cb6a4af784b86f8fb5cc6c9312363bd59,U a73 0x5859c791b413584 10 0x47c8988f9133ac7d8e316f06b10616ce305b0e67598e0e931c65cdf26c38c8f9961d632caf11f32e38cb3]
private def s388 := R8 [U a52 0xad3016b5099c5d160 14 0x13d29a1611caa292529a628bd95231658ca7aa227e77853ccd2622e5430b58c712541c7b95e28612c57b161b731c47c9896b51c5acc59eea787bac60fe624bd9435ddff08e9bb0e2324908a1b8e286cf8b5bb6578a294d14d74cf18526133de72cf1b265aca1a9e2d631c538c1aceb1bd61675dcc5850e133a6312654b5b26a78b397758daf16137623a79cdd8e23249085c91f19231dc73b62ce29af98333a6c58a6b3e21a2a264cc5a3a28e6354d53dc3,U a61 0xc12e0e5 10 0x222668a522647431d5f0bb8c75b42e55f1fc29ca895f23434e5dc3887f08e638a726e55d35]
private def s389 := R7 [U a87 0x764a9b56104d0d16c28088 13 0x28e47c7b8e30e888131e8e8f5226288564a795e1026b51d1ea44c1b1131ea3424d5b91a13a26e45107215e23e59ab231ea085a151294ac94707194a564a3bd217e408578cb1392cd8f1134d41c6d095928e1de408a3b5a15e32c59b1eca838d3511f1ee38de931ed383bd1f1ee22671b7223e1f67b8e372c99,U a53 0x1152b49830143 8 0x3249e94d21a4d4e10a29393646a8e13d42a24fd472ee29ce3]
private def s390 := R8 [U a87 0x53876795b46104d0d16c28088 14 0x8792529e4743ed091ea44c7cc298130e32cc8987e28626c32c71ba604c298878fb2cc898848599363d489b4e08f1a23f4898c2ae235ed68815f4204f4b4235a23c7e9134d5b918f0812e2be8c79716843bd596544248988395118a50c77ab21a53147e9431ded0889b1e2963ed4772c99,U a74 0x47c6a075b40d04c6116c 14 0x20eb09572ce136d38a897938a1ee38dd70eb226a39590a49a23f48990231661cb3b5a15e3ad8f0e33e54d14b0df1aa38d692e63ed2907197e44c7b97a2de38d5f]
private def s391 := R7 [U a61 0xc13e0e4 11 0x1131362e43f4494551024c4cd1a213615e136a28598c544c669fa19a7c9ba11f11d57c4d8a29fa3149a9aa1fa314d13c42b2514af07da9e514a514b28214a4547ca9e5642947ca8a5c8458550f0abe2dc8115a1f68d99a28a4d48aa627488e8fd0cd3c429c8489b3ecd9,U a25 0x1314e508314d4 14 0x15f043b6e67cc395f2eec597b2e6b48aca7248430e57d8b2f6a8819c23c7f74c3244987f6fd63]
private def s392 := R7 [U a26 0xd63a8d43d4e2 14 0x5c85f98a2226542627e8c52e4cb07917e68cc194b08309f23c2f8bf3342fcc93ac2b4508b90ab1422b45c8ee2622845c8be04e574a494d12620c518ae9491825341b1091723d884956538978cd32cd90478c499f2fca915123a2e4669fa18b4951912f06f25e538294932fc2648f314d1,U a71 0x58d52581506156c 10 0x62aee16d1dea2ae629a2265b4628ef5149091b51c504c497b26ab787788e88eb86268bd8ef1e442486b024a54b]
private def s393 := R7 [U a11 0xb9 14 0xab855c874c438e6cc873164ed091472624249d95e17e6685749f9570cd03e19440b8e6cc8705f62c23aaba762224bcaf38427e848d33cc29c22c5197e08b126538cb51c4ecafa1e16207769c2b96f56415c58b2229ab38cd55ceb0a685f8631262ed573acfb,U a34 0x2a558 8 0xb51466686699634c6e87c9b209f32c2f47c85728c59c6c8cb2dceb]
private def s394 := R7 [U a39 0x1492c4a84c4b8 11 0x3d4d506297a2a2a69ca1615a45854b1615445dc1dc598360eebdade70852dc30d55bc1dc2f9566e829e518cd10e7286c4a309e9a25e4a094f5a452c9f96f67ce132c544628fd1c31094344f56133227ab79c2374f30d118a32cb082b9c30bd27abe8438775bc9d16f2fa584b90cb3c4eb,U a80 0x5c5855b0a1 7 0x438bd18926a5ed6109917a08e26c875444dc26c8717ab283b97718e4dd5f]
private def s395 := R7 [U a21 0x5c15d48148 11 0x2c64ec3b67bcaf16d1823a4c098619a3045eac6c387bd0189b10e58d8732e8784d86058736e618c18c0b0e578b4a76af86a9292c21aa1c2949614e457430d634ec5849c95d505771cf0ce1ea4b80d8932162f2bb95f2bc3027a97709b11630d6361d37,U a27 0xb14c0e3 8 0x316a8883aba4e460d6314d1774e458d1120ecf8ac8b715128e7e81fcb72ee839115bc2c473c8f13913978c59dcf2dd5f]
private def s396 := R7 [U a12 0x711a863170198823c83c1612b 14 0x1c2334262728e771c59cafb6619a3859f21c38466a761ca39d631472be57839c70aae47c2d47d97b51cc30185972f6ab9632be7582ca9f90f59c4fccb96729c2ce9f91f1de5b8668c91a63cc708ef41c1eab495d2964fd4703f0a664c4c5071e67383049892117e5b8e11f62ec52c1c2439632769f90f59c574698e11e63bd070f51caa38e707ddf,U a41 0x3b4b43f4de 8 0x13527a26a5786296e056ade5b8af47488859c8716e55d0f0bb13e2bd1f]
private def s397 := R7 [U a88 0x3f0b9 11 0x9e8cd1b27786c9d60c11a2ac8b4a7a0d94fc8aa860d94fcb4a92718364638d138c2b87f37c2de758ef0c12ce5845c85c9be494524b538c55ce98ab855ace539ab1452928f861d8b09b71d6f0933bc1b2b79d61be2d4e35a4bf,U a48 0x66582544fc 10 0x1263e67188311b1963247716d07e5fca70cb0cb7dc870b90cb3543bcab2364b81dc4395e3f8608bd1aa3ac718538f90c532c4192e0874248d8fef38628bd14332cf7]
private def s398 := R7 [U a53 0x150528cb584c037942 12 0x1150c742437c848d10eb16b38c70a2a21237d3511d3d423679ce5a3a484ed07ab166cc454b498558c57a4aa8892915161484b4a860eb2ae5b437d690cd1824246cab28e8848d94948a8929155453f1812ea5441d6ab96722c3d254921344226d78d8ace6f8909da0e33347a8af4954d,U a50 0x2e4ed 9 0x3ed6f04995a4c44b8ab9632864085f8aea286584597e9483b88b19624cb9]
private def s399 := R7 [U a49 0x664882a0c8420f856148 12 0x5f4c4ada564af834e5c8d50ef2ac23d1b57c3443491f0baa8a5f56d2bec197b53c1be4188f1f61de3ec371b315660d4f62c1ba4185c8470f213ccb1f657862cb91652d25654515f4a4eb,U a61 0x2e4e5 10 0x29a11c2db0e20c5f816d9b30e20c5fa822263d4758b957c31c454eb1723d5370909d62e4fb]
private def s400 := R7 [U a52 0x260c050d9c5d160 14 0x1634d4a88a8a863165ecef15114d2a2a18ef18b23e4357b70c2eea78a8a8e58cb3877935286544836bc4344084b12619a435e12d2192295cd17d0a9734734b4c12148578cd11c46cdd0a88a926a50caf08d0da374668a1a1a5354f17918e29cb3ac6f5846d7714367cc586396758daf08dc2664c59dc740676c236a38c714e59d4f14367c41d8b70cab,U a29 0x13738cea3f0ee3c8ec 9 0xfd0a716b30d510a7534a49413063822e4ca979282ac8b1]
private def s401 := R7 [U a9 0xb9 14 0x778fb16b11614c2fc669ca10624c459c23bc7d8418b311625c708e51de3ec2309716624c3758c28e4187720e1162ec2943ea1220e488cd39427a3b8b320e7086289f9bb17e418933bc3bcfb4ec3eca39071de1f6b187790762cd98be14606c458bb19627e47ce396714941ca39ea1062b4508cb394af,U a40 0x32511300fc 8 0x12e768f11be20e2cd5f0df0df1543b4788df11d350f12a414ea896315e14e338538f621ce1]
private def s402 := R7 [U a35 0x491a088564a8261782e130 12 0x9b0c624c7988e9312123ac6f0a30eb23c498394c31923cc9b15c3e43185712614634cd989b30c3f1292c2354318931e61461a6478930fb26c57079a3a252989091d637c0e1860d530c318f30fc28c5775c2e66189b1d658d5f10919b35e6ccc313653c9f,U a69 0x89269732f94e4a960 11 0x29ecb9670abb262e6cbb7e17365cd7bf616771c7591329e286b1b4e1c63bc3dc7789a8fd1b45ccb18aee68f589bba62de65dc75d47889b95e41d8f0eb1c63bd77]
private def s403 := R7 [U a60 0x2f0c0390a8 13 0xa2811c2db0e25c41ad21b23a44fccd1d6af8e78a6b0e2124b8cb9d355d3704e8b513c7588b3ec14abb8eb20e2fe1dd4d0e08ee1610d43b84b6ac26c398df896eb8b92229b83b861172788614a6aa246c47d455044a4928a7a3a5143454d5a4c7,U a50 0xe35e5142c0ec 7 0x8703710e06ed58f214616e1b8874fc28c558370be21ce50118372ad63]
private def s404 := R7 [U a77 0xe1390cc3c0fc 12 0xa59372d4136529ba43c28e27c598a728452cdd15126a23537086a263d475a1e6085a846a6e1fa8799a1512924fc728a72842944f84f9421292cc5391a2d53714d07529a4b86e4ca9321d4a69061325346f1131d69b8b19135cc72c3a888b065354b374c5,U a88 0x3f4b8 9 0x1767787b8538f7304e305f9d63bc719a209713e1825391f0ad2bcbb0a738c2ce38caf3acdd]
private def s405 := R8 [U a49 0x18d3b15056548 13 0x1f622c518930d3b361be47c8db662b8499b319c4948d8fb1823c4499ee1be6383199b0669153ae65ccf94e3dc931d31265cca31c61b87790f1b22fc5c89a8f11a23045c8bd3dc3389a8f117249471849b9e65ccf94e2f8624a911d1eaaf8d99c24d487,U a69 0x17914c88269732f94e4a960 15 0x56443c689897ec1c8c79592223a85259723e5e43f4cb91f2f23a85d774524928929490542285d0bb18e1b47a8bcbba15c5e4494a4bf62f21c8570547741c8ba2924947575cac9116b452492aca1c637535]
private def s406 := R7 [U a81 0xde300fc380ec390f8 12 0x19a28c0b70f64b85c94223655a8217a68c17a3fa82306b598719f03758c2f855a262bca743c43d4b3942dc8388d89291b2dc8391f504a5866844c668b713e5588f5bc6a96143cd905b91f50414d25ca395ea58a693d43ce9,U a73 0x16b6b0ba3f0040d19d13184 10 0xa58f9084a3aa3892b125644c4e59b93de5e83acfd1de948928b7a8ab884951d1d6564a291353447c31d6f11338d5f]
private def s407 := R7 [U a9 0x181502c1493a0b8 12 0x8c87898a11624c519c20933bc344e115d27a1ba7d8499de146708e556416628c4bb8616628c4bb4e05cb3e1b90712eef851adeb68788e51c2848608cd3d4c304b87d8a37ec3b0c18ee19c4f897146e18574a8a0eef8418a306e106238775bd3b,U a47 0x195612f94e 9 0x13712e35e6089086fa1e47ceb13d2b25244b84b97e43c8f9ba19633507]
private def s408 := R7 [U a8 0x264b86616856108 12 0x3ac54442d7b62ccf84954d10b033326c59bb3a6a08759bb0758a60cd8b545630b52223542d45e91118230c6a9ca3cd4b0978b158c909511211aa34cf515114d484ed0a52123c46a90d39452cc99d33f66ac3949294d222318a5bd61962ecf39ab57ceb53c32c27a75abe7782e5630f553d3f,U a21 0x10d5c15c48148 8 0xa0b0eb19730cbac6878cb9831a75acb1a7e094ad658d49066aba5853f5dc56537]
private def s409 := R7 [U a73 0xbf5392a580346d59c13184 14 0xa79571875445849ab1e1d638c77aca2caa38a896d26a3bd5915123e4546ac5b4b4aa2be880ce091a6ac5c8fb2d2b28b99572ceac8d69652b2a3bde1134d424aa89616242969a9212625457d0718e94d4585252621fa90aca2a25b49a8ef565b90c3ac662cb995715763c6bcb091359455cb9ab21736b4aca8ee58d58e0a03356469111723eda7,U a17 0x5e55852140 7 0x2b2ae841c77ac6a085fcc50f362c5fd670b90af3550752c242a786a96141d49]
private def s410 := R7 [U a80 0x1b56104d5b0a0 12 0x688df0e67583f9351de26e3986b38c37e358e323e4188b0d51373446e85f9be4d8d59bf28e47c6fca3906106758434909e2374879c66385f86e8bf18e719661c62d42a247c8897ea086f83f98e23e5f9073742fc639073c4cb,U a55 0x5d5604e0cb3f110 8 0x26212a334b320e0f60f6a68a3a7e4c4df088a7e534839de28a424212628bd5a4cb14529a3d4f7]
private def s411 := R7 [U a30 0x3d4ec 15 0x10395f15f2ce55db30930c916ac183388f5bc3f8668c91722d43f95f0a7306b387094b2824f56f1cc14ebd8c196f57cd986ec58a596f2ae0961b8ab8e6cf89893928223aa4aee3661fc870570fe0f632ca7093354af,U a82 0x47d1435cb8 12 0x6149f85c55129253d692965f89f94b2d25a8b48c719637c55c6fcc1ad25f9de13d21a4d4bf38c166304df1de7d82d4a89be3ecdd]
private def s412 := R7 [U a51 0x1804c09179221502c0ec 15 0xce1dc3345c8e129c2ae47c5c8b5384b71091724b82e44099a10a3546091b3c47b86a9ba1524d4d924c46c57c3746c8bf26a3448d85ed288693510d26a0c86d4f48c66040313f0bd790933244fd4d14d484ab0670b724c55c55da738e2ae338ee27c50cab92e5d84fcb515230424c558bf334e3,U a87 0x1e5135845b089 11 0x5a8f519a2e4838cb1360cb11ccb88d0c71962cc9b5441160ac2389b2fc26cc73f432c59a8608b58cef]
private def s413 := R7 [U a59 0x380ea3c4e4 11 0x7e935514988989362c6332b48f12be1255a4988e62d24da3a26a51428ab4a3a8483b8b994b2bebf9ea0fb10e26d1d07da3a514a50fb143494a2a122e42e4f53441974949091f0fb26d451592c22c258d730770b72c2bf91157c22c25d4f16a495691f68e853c8394b5fc494773d426a3f4b52e4d5,U a14 0x4c5404fcea 8 0x6ac2e4e55a45aca494d4e41caa0853ab2b1870c65d7b36e61d670c314e345630c75ad51]
private def s414 := R7 [U a10 0x2a8c2338ef 13 0xf20f24f44a81e42ea964bc9e8954e4ae92212f24445a122ba4e441d092ec4242ae39d39222212839320634d4778c53cc5b4204af97b2345d4b19094d4708ef2b4142b688d0974d4778c532cb505d1352a20ba629e614b27a2e8870f265846935264f1,U a37 0x992e0a0240b0350f4 8 0x4bc7883791f25e3b41bc979e26a83792f23e13d24a979e223e7c9b209791f58c849aa324e9]
private def s415 := R7 [U a39 0xa02c0a84c4b8 14 0xe91e227258ced1092627286485d8b52926a8624d189d5f458cd50bd2be264b921a72852c425572c66a8e53d4346ab8afa9658ced30c1b23b4c33ec5845c8f106898b23c11ec5972584c31df1fb3be1d9c311e5d9d61963acf3,U a78 0xbd3b4e0390cc 10 0x889a226e4848e91137466860d0922210e25cd11ca3350709736672cc182bed99cb3064387f09d25cd10813350f]
private def s416 := R7 [U a5 0xb9 12 0x4bcf51313bc7d83381b0ef0064587d8ef20c394778b623e25e7089f90f39413cef1f61189f87785fb6e9786eb1851c8394a424668a390731227e41d1d282708f513d2422fcef1f69d8728fb1de1de9d88f8ef6cc3bd6317c28c668d314731219aa08518cd47443466a5e7084fc9c8b52624d48c90617c3b8cb394af,U a13 0x5a530521583252a 9 0x15b0fd1ba4f486a1e19f56ce99832bc4348e8dd0ae3a649849b062ed4f08f07e3ccbf]
private def s417 := R7 [U a10 0x4dd3e499163d8ee 14 0x1de1c24a8424c11e23843ec9d9750bca9656cab9823857d0e720eae89d96d0c11c23e895474b508d0c11b45d484ada2b252c58aba474c508d1923c4ec8b78739e62dc838cb5d4574a8ac20e73cc838b71969c82946957d23a574f117d2ba758ef264bd0e71e63bc3ac779823243ecd90b1384ad0cb25e3050d,U a73 0x294050d19d13184 9 0x118a90a95447e87d9511574d437c838f72a47eb2e0c705eb787e8cb29c71bd614b37c758fe07d94e0de3f9be31c9b]
private def s418 := R7 [U a84 0xc93f0f8390f0 11 0x29e29e51cab93944c1fa26c57a8a1364d51d17d24a4749aa1229a66855cfd18a899e221249442492a6e11f212a884da8a4e5410d128253d4b14f282424dd1bf3061393f4a187150492a1e7a84a4a294f2bc31423c9b26a848544a18e226ccd0a69b32f66293544ce9,U a5 0x13d424b8 14 0xa69e229251caf9ca3bc494a494d2829c83349e8bf57c19c73cbd95e2f63faceae85c42e4b897918a304648d12123bd6b63c60d4710f57d51]
private def s419 := R7 [U a49 0xec660882a0c8420f856148 11 0xe51f637c2fc478fb0dc2fe23c4b67c1da79ce9b4676c6f83b8459962fc4786e1be1185f8df12d6305b58d312605630fb0df2ac7ccd9b561f637cd9bf674d8b18d3422e2f39ab5fc5842385b61b0f63ec6316d2c6585b360d4f,U a65 0xfd390f0 13 0x2e626c28c544a68c11d257caf14714e4dc9b71c2e657caf13e2da4db662becf8a595153c172a39670872bceb1611b23a4b3]
private def s420 := R7 [U a80 0x356d59c6104c5b0a0 13 0x1ba1fc3f43fb5626a1fc7786b1371cc59c8338c8f86f8e329c38cb307306b23e51c830f11ba43ce30e32ccc710d2ee61c57d571770dd59d0f14e17e83823cf11353748798e5d8a588fabe2a24689e85508e235352863bccb,U a54 0x1113e0fc380cc390f0 9 0x5a81f54116a22a6884e932b783587760c5d83985456f28652c9b0c59fa26488ac62ce5245a96144ca7]
private def s421 := R7 [U a58 0x3f47d 14 0x52cbb96f1354248f864a3a0fd99b55c7b9360534c519a3bace2d25347ca6e3dcaf0fd23a2d426e578b5162668d914d1732d6d999f14d2bc4fc9b314a707bc162ce534a4b7a75c67d6f07b95e26c4d59f3145c87b9a2599be3bc26c1a23145c8670eeb384a4c917a439372bceb11d21e08743c8691d29ce3,U a24 0x17926508 9 0x3790b77c42e1709884360c3f8a793f42c8f95629e0f53554b15c58c60c3f90b4fda7]
private def s422 := R7 [U a38 0x3b4fc3d0d42e4b0 13 0x2b4d91b91db214b090926a6485c99a3ce7fc378708c30bb16a3f45f0deb78534c91c2978534c94fc770bd1c20a3ade25cab8ab85e29a27a5e17c5341f85f4fcc926c176618e108d3348f0d91fa334a7,U a52 0xad3019d5d160 8 0x29c5f0ef2861de50c3714308c76cb58a717d770a186e17d8b0a698a212548a28bcad24fd4311b544af]
private def s423 := R8 [U a57 0x139440fc 17 0x2522ec2ae5641984964c3d476aa233421a3149b1830f65d8a33741241725146293620c7519a5a85a91127a2f4628b925246c9c8b9b0606612c83064b065d9426385c883145172354b30f6089909334b31153145c91a226454b51932d253454515324df02bd4f14e8a9110a71f23551338c2ecef,U a71 0x7034131b56116c 10 0xab8abae65dc51c5391f1ee38c2cc6588b1c61f8b98773822b2b49ab1f643a9a2f655c47c571611515f49a8723b4262be8b0a6a2e6a0bba28e2c29a89fab2dc82b9471daa697a1c623e38c8711f1c61f88f8e32f55f]
private def s424 := R7 [U a5 0x2a548420b8 13 0x1de4fc5ac65a9e1de17c6194f4bc1c2978e19932964fc4b96f53c2f86989788609e359864ed6708f8a793f5acc987e29e47c67196db83852f1de21e21ec586e19a386488779b225e5a897a42a786684b88619a3046b30da7,U a9 0x185502c1493a0b8 7 0xad91624c212339462de146e1a760b9234424e1232cf877cb313e20db3]
private def s425 := R7 [U a61 0x2a0c02e0e5 11 0x6f0ee5189f07726e0fe2865190e878b188715f53c282529812d644c3d4474d4294608b314b4d43d466a861d6af8e20ae1dc4386085e43c3443f13e54852c9b85278c2647487b6bcb08771fcc7,U a30 0x6b4ed 10 0x17e5d983126a081dc5fb4ea683b8bf35ea88478bf57c3442e4988c117ad385d8b91a230dc730e2be5653d05b8cd58cac9615056f]
private def s426 := R7 [U a53 0x505365114a540ca584c037942 13 0x59c278d186a654c287799530a418668bd21a654c296e3462c2d996b5b4384848ed1ca4347aa721763acab89719d1424344359718b55cb718b1d6b3a7a05488117a768b3a7a595090b919a8691b4a41d68496916714a24d651792ce2f2644b3b4a2f2ce8559a3366b697556402710e79d972dc5a5570eb59d3d4741c68e8cd2123d525,U a86 0x3fc9c318f0 8 0x788bd0d13d41ac4dcb337c33e51caf1be7182e452a8a1c68991d19a5f8fb]
private def s427 := R7 [U a43 0x1732f89a2b12a 13 0x1ba3acfd0ef29e3acb6a2a28e9895907daa251d3d14f494a48a485653714752c60d0f37c2fc6e9f617e41ce908f2c22e4eb0fb3bc6315127a52443c44ca79594dc304449ba2fcdf09e90f17e6c9f61527482ce6e98e758ef0fc16d524fd0c1a1e26aa59be2c223c639d61527489b8fb3bc87,U a49 0x3b549 11 0x38ccd84848a90215e5c9291e231d7b1973ee37c7db0618e24cfb8fb5fc3ed6f]
private def s428 := R7 [U a87 0x9b5392a1356c28488 12 0x1511de9b8fb21e1361f643cb91ead384dc87ab216225c3e8cb5f429eb29594d5b90b7afa565951132b21ee38d572c254465c7b8e36e4584b9957655b306e93d6e4b8995113584ab95166c1576cc44c84b4240832cc52863bd470ef565cb09096553c3bd6111d54583,U a53 0x485264491c4389930143 7 0x17222d5f15f53c0af2dd670eba6a15654a9ea28c58cdace57d510a29ca37569]
private def s429 := R7 [U a25 0x1794e108314d4 11 0x1e247c8a9610b78f6d38c384f06e2b2324708cd1fd6b02f95a2e44d8a59a2296668e128c53ca5a5e14b28cb58b78f64bc156519aa32428ce11dc73c1fc1dc43b7617b5bde339e5188aa5e5fd47,U a65 0x394f0 12 0x1be31caf8d987d88a85611e070fb73c1f67ac4736673d512da21ecb83d4c71beaf9523d62c6d9887b9e65caf8d9887b9e65caf8e218e29c7b9521ea44c474d443c6f83d46590e26e8994f29c8d]
private def s430 := R7 [U a16 0xc0270ba2991e310b0 14 0xae18c3983f8b622c8f12e08b1f665c5713f1dea383d8d3106ad87f2dc3164f8cf89f1a63448f21e5981844696955cbb82b9a706e8d922c4b8770be3787f5fc25c438830ee17d4f15729e0b355c3fa6e4f82cda70ae9f9761da13f564b38a78ef484c51ba3440f2ac895364a7,U a67 0x9b1d88853cbe4a960 13 0x29e5295923a3d44747a871896e08604eb06a1c625b562264fc4fc89c562e6d180b0e22823148e94f24af687bb826ac770579be468879375fc3acfb]
private def s431 := R7 [U a52 0x982b0c064d6a5099c5d160 10 0x14a43418d510eb17223431a861923d4a68b591a2de238a68c69a832453aae58453d6b3bc3ac18c474928fea88ab96f1075ad3512127ea18b59dee185483187f152a88ab9472d67785dcb8aae5844e56b4d45443bd6306353cdf88b14f2865456b20daf,U a37 0x121240b0354f4 10 0x5048485597a1e23a4c90792b25d4a58f11d23949707a8e130ca71351d23945d4ac8cd3d4b7]
private def s432 := R8 [U a34 0x6822169260b82a158 13 0x8f9832161223ac2705594632c79aee16a5bc295a72ee378b790b4bc2168491d276af8bb97f0eb4261da42d4f183216b58fb0bb17242ca7bae3ee5ac42d4f1f6bb884885aee212d38de51858ccd0ed2168491d15e3ad2f1092223e425e668b9212768699d219a7591e13d1f22e464ba60de8f8a78eb60c4ec698b919353d6f3cc57,U a47 0x7348214c2e191612f94e 11 0x2a2524272ba90d10d4f492ab229227a5261f1495ac2ec668e927a4955913d2922924f5c50dd87cb58a496b6e6016b42da9e94968427a494a4bd212edc8929492c4494a4b42b2825c5d91a21e4d87f1fa3bd41]
private def s433 := R7 [U a54 0xf1 13 0x13f20e159262545151ea15aa2884a6a5354b05ca8a52caf8a2ad26484d50923e4444c51d3ec5149e837d4d11a2f49ea2a11520e9ea1227a889294dc28a4f51b20e42541,U a82 0x194a02fcac358b8 13 0x334688dd1760fe2ce4c4ab9391726c8d11ba2eceb10f1d63a4779961f64dc6e84c4cd196374bf0cd1d6878ef38c139374e30dd3acaf]
private def s434 := R8 [U a52 0x2b4c06496a5099c5d160 13 0x2de59c59cb7aee236564b096f67cc58a8a9e0c633e69c6396750c5d48688dbe20ae774bab72bdac615153c545472865bc42414a778633dc538495452725357758dff1252f66dcc98b3c06326e39db0b095e14e2fb3e2a246d4f14d2a231c5396758deb0a79515acb08f39833a62a27b8c72eeb19676bc5845adc716780ced99f3162a24348d93953dc3,U a51 0x394f22c4ec 8 0x2646087093519c3e49495f1215dc871452421262951d222b384fd512b25dc2b440ace5382596b1262acb7]
private def s435 := R7 [U a51 0x610e18d68178221502c0ec 12 0x7f10624c5242ad6f6dc126b59733dc08373c3fb8e3bc47832670c83126e38fd89381cb70f19fb24c23d6b3963386c90d17e374e38aeab8234548e119c2b8418ab1c23b4b759c2deb384988b55ca7,U a29 0x3ccec 10 0x2922945888e8d91353a46997a0d94d47e9921414248e8cd3b4068a5ea88a8a965051d141334167254518b11832bea49415744bd1d424d5]
private def s436 := R7 [U a28 0x1204c1605c0b0 11 0x5c9e321a73ca319655c46455c831573264d8cb1f6cb83ad570eb64c5b8830d316e4646a99617230c7d85e15726c658fb65c1f68e8a8a621d2848b99573ac5f6bc115354274699fa44434d4d0629aa34cf111129a2eaab9213b41da989093a43849888aa121cc34c8717517cf367c8f,U a37 0xb92c0f5 10 0x13773c4f0e925c1bd870fe0fe0fe9095d5fc4d51f08712538e4d89a8a89694f58b2eeb789f]
private def s437 := R7 [U a68 0x5316465174 12 0x4dc4dc5a5c33a6cb8ef1373a64d83a680d694dc9faee21ebf8515370eb2ee8783dcdf1c67dade3024fc3bc4b93720ecb8c093f5dc292b497513720ea8afe20e31d6f57c3227d831d6f19731eaba6e2ee5bd4111f16f16f27c659be2bc55cb798e38d5f68c09735e3ed6921ebf887ade5dc2de6390757d43,U a4 0x56510520e93d0ec 9 0x232454b19260960acc30c31762f85d9f60de25e438932cc38483]
private def s438 := R7 [U a53 0x67174580b7378ca2b09830143 13 0x5b97710d3dc444b08ef2263850758c3dd4f16951c2d665cc496e5ed671250c5a9e59d45070a12b784c4bd9892dc4948890d50c9a8e158c53d3911331265c77a7e21a49459c41d6b5142c2848c58eb5a56f16b4e45ac3f8b71de9fb862ce0852dc778e15a429e4987b3962ee41d6b58c53d396bc83,U a53 0x151528cb584c037942 12 0x5444946bce99422d6bc871a1a0ed5ed1f1812c65a4a8b8e185545a731c1da2ac8691b25d97092ad21daa8ace2f646d77]
private def s439 := R7 [U a12 0xf5308cc3cd2a 13 0xa95d439d350d591623a8493f2d4588af04ecb517a9a93d11d2627692507115f234cd2cc2f4588b510728e579ba29e29efd8a7bb666c53c1b0871ac1d85a8b13aca70a51663244fc8496a6882ba53d3114f4654d09da72768838e714e9284ed0713b55c4bce74d4c5,U a53 0x5154a540ca584c037942 11 0xd78971af31c22ad199f2ca17a32c5b9a34d57720eb182eaac93d4748a90d24a9f892ad22c25a521]
private def s440 := R7 [U a44 0x3b0d6398ea380f0 11 0x4489294abb82fc8f1461ec2426496ea685349bac61e2a2a0e4c420e2dd2514a608314b694e2da57cbf0af96a334b732c334524658bb14525d770fb5345150718218209741c8791a2a44955f31229a11b15e2fd4d1472b283af603117ea690769c2b2a68f54e4c53c4d1,U a19 0xc73f0ea54532388ec 10 0x2c4798ed17a25e48858cd51a234c7305187b354688cb29428c1e46124a34c6895e2e43b4cd]
private def s441 := R7 [U a80 0x1e5671b4135845b0a1 12 0x1652ae584b784dd652c226eab96f69c296b29472eee59950a1aee5bcc999717d3ea235a71f511a6e428efab4ee58b7b2a438838c70c72362cc3f1320e32fc638cb21d5f15f13755c4dd610c752d290c128e47d4d,U a8 0x1e4a8220ef398e256508 9 0x9559c81c3ac61ace6443ac61aea5f82a2be9612de758bd9a32d6618c996b53d2f09c94d30c3549ca7653d21]
private def s442 := R7 [U a39 0xcd3f0f43b0a8280b04c0b8 10 0x3b4788f92b21ca1f23ca962925344fcb92b253c4a478a6222a849d20ae16a3446f14f21221211e70ce51daad81989b52cc31565183f57514652c53c989093a46884a478bbe85c2722ec7cbbe7ec1f1951f2e18344c314a3e45739487,U a53 0x5a50830543 10 0xc1843ad6849311f715a4c4b999a0be28a438a51724c4669da3e471827a8492523ecd84594f60ceb]
private def s443 := R7 [U a87 0x6d1e4135845b089 11 0xfd3f616d0385cdeb4462383c88f22617e2cc65aa21f6b68639fa4d8899151c62cc65b2e196a185f8e33bc1fa11deb07dada28ea88fd26c38c598cb65c38c598cb50c5648e8f53bd9b,U a74 0x6b075b40d04c6116c 13 0x24a4684589d5f444d351aa2fa37e77458a6a3545109893638e67cc587dab24749895e3d438ceb226a685f8a716631c5797a18e1fc8f8e3063ade6ac8f8e30b41f6b79ab23e38c510e35355f]
private def s444 := R7 [U a40 0x220a85609832111300fc 11 0x2e41d8ab14d71c3757f1636bc11c178b1b5e156bf8d62fe898b307d112156568499720b210ca10933742ac458a694585c51462bae28abb8d628275cbb86e8be1be238578a68986e966b386c82355f06354432c6e8b94d454857cb1a9a544c53c422c584a495924c4f8b987aade519da15e2922a2b595f27c558a338507,U a2 0x344e7 8 0x55cb788a8ef1422b4d504b12f58c5353b15e5589e82ae419a222ca0a9a4d529]
private def s445 := R7 [U a20 0xce3b0e2368d4 14 0x23a2e44f427e5a8f113a8e94f0b513a3053b17255820eb798721e06214a1f8f513c2f4730c58d623cbc8ce4e85249e90f2743c55128c4647883c48f6742de4785962cbc91f304164bc8c523e5498622a22a3599d1b72ee6746dcbb99d0d441d6d03517720eb68d611d790a5314bf03590b1361ecbd1620f23c45f9860ad314c591f324af,U a51 0x18c68178221502c0ec 9 0xf70b59b735e5fd6917b5454714e1cf0e16dc670fe14e2a25988b37d67]
private def s446 := R8 [U a58 0x378fc441851316c2207c 16 0x1662f453c6f98e31e51c9a8ed5044d47687b8c752c1666390757cb50a720e16a524948df1de638f707735611b864d5946705410df0e31de3148396f27e59d9b08b14264431c838f77ad4b35e61d690bb22620e29ccb0c737c7b8ef5cc41d5f324146638639762f46286f91a18e3dc6f8ef3241c6599072d537,U a12 0x63570198823c83c1612b 14 0xaeace2dcd3a9a504a494b0e134e19252c5f86714eb399709d909394708eb2dc4ba7e1d639470a1e27e57cef04ec9090b5fcc98f359c3ac9d8e14fce703b5632bea693d27650507]
private def s447 := R8 [U a69 0x629905e09b6a1722f94e4a960 15 0xa89611492c2d68b19022c65bd351c7352604b1a3a2de59c3c49288a32e408b793ee88b796721c58cd4859dc72c62c2d4a3a1ea3bc869071822e4a8961745d7151292585ef1511a23bca4b7e13158c5fd4f1156042ce519c12e64946043448684e1c646c8a90224a22b7e0fb4c4a796375c27c2044fafa1026b453c9f75c205bf3b45ccb18212eb9ab1845c8fb1142f65e5973321fac89022e64fbf6e885cc9287784e6b44fafa2fa604c29737a45ccb1bf62123d4838ef17646c89b7e4385cd7d09f3b444c5d97375c5cdfb4756511329e21a375dd1ad1ad44a1388115c374751353b407e8e86e90d5943a8be886aca1d47684e18a3bdad0dd21a1deb28570ea228817bc21ebd9737ec3b4868dd6fd59,U a10 0x2acc2338ef 8 0xb0aa24e4a38d105d8b31750709510e1262cc5d11d29e4ec490ce79858c9fa7216a1e5751d906a61551135424ad]
private def s448 := R8 [U a48 0x6b8d266182544fc 14 0x242d78ccaca5e46eda1306196d58304629251ee74c32db318972c631cb366258758e33ba2cad3871abe5c49311b22a5e4d08b89153425e5e3292594ab8141ca3146c8e1196d08a1aca60cd58334628c124a364708cb68450d650bd1b238465b5660ca57bc5ecd986b18d35660ca11834c44d57911150c23a358c1942306989432f23184c50923648450d1d1e5d9,U a51 0x9579221502c0ec 11 0x25c4f8831562cc7189a8914c44d4a29312e43043047d17218248a3a1353c42ac3d8b33646ea1209f3821b448859d452924fd092ec46c9f96a364e1]
private def s449 := R7 [U a23 0x14842538 12 0x15b0ad94b6dc56dd70fc4eca58cd27c3160a6218558d61fd4b2765ac18a39ab6bb80fd8303f13e5dd5b1832b6a596361c282242545bf5ac60d630c3894bee25ceb91eadb1e2a24f485d4b0d12970383d83f81b2ac6183f6fcc784954b5dd6f,U a51 0x143581512c0ec 10 0xf70ef2da5ed1b0e147c3750951415242478a1a1dea294d5a459c7ba7226a3b551]
private def s450 := R7 [U a13 0xf33212a 13 0x292484548b59491d2468bd0b5a5e16674a6a1e62b50d0a90951d2534bd3f44bc5d8909862cced0a726a4747682bc599e686992242314648b90ad1353a48397627a3a44c90730c26a8789f2ccd90838e930a694950fd10d25442aea0c917aa68fd1da628ab97715741d3534c1412b46098634ce5,U a12 0x424e81652b 9 0x1092d4628cd1632ea424ed0f534c58c848d33843b4688d33cc34cef]
private def s451 := R7 [U a69 0x161 18 0x65c9b08a9d634637ca793620c43c9f16721cdf83a49b20e136e99bf1fc2b83bade2c6346a7a3e63865d372ce09b10647d7b0ee638b39be578b98838df15e3f84b89f15e3bd1f32c2de364668b90af5eca19633ac3acc71de5d85d8cb34650c32c5dac6718b3,U a58 0x37cfc441851316c2207c 12 0x3b94720e658eb051ca49111aa474992cc2ccbb14f28cc70c71c653826c5397638cf7]
private def s452 := R7 [U a48 0x428ee774a8540fc 14 0x18e3ad592624e5150cd1d6a28879114d46b4c697d17a2ae5954d2643e42e4888bf5f4444ba9c628a878a6af2688bc8a11923bc394c526a0f150c628ef5a43bc9aac631624c598cb57c5e5571ad27e35a4fd7914565cc6ada1d63dd6549432e9a8b6a8a53450c7789fada57c9aa4a0f1394b187a8af17292a0e18b5951b13544541,U a53 0x11d4389930143 11 0xb0a8a898b2a1228a5c9313b46a84c4ed1f23dcdd27a16553c2bea796310e848b194f4c4e5]
private def s453 := R7 [U a79 0x6d1e413584 10 0x23e3946a84dceb2266897e0a3314608bf37c304689c6262424374eb31c2d46e9411e26588f83556f35647cbf0eb1be47ca396611f374a08f132c2ce5f90f1de7188e9090b318a23ceb31d9b,U a18 0xa96b198570bc5b95a31550 12 0xef08612f7fcbf8bf0ec2fe9794b1ec7d82e49b8b74bcb386e93550434e9783dacea68c78bf55ca4ba60a0b4e978ef7ec0f969c4bc4db964c8bd0979674354d1574a5bf]
private def s454 := R7 [U a51 0xde390f22c4ec 12 0x2a253c9f95f3361ee2dc4b2d60b714e3dcc50c52be2dc9a96a3347b0af94f60c14e628cd1ec31466896458b396616e25c7b95615a2ce53c2dd1b3349e88d8cd5340f622c418bb2dc88a3a27254535021c5390a2ce54a8a2ce29c5ba1206710ebb96716e29ccd434e1,U a69 0x26d732f94e4a960 8 0x1d722227424a46b3a0e3494235151eabe8988bea8a4d4345151ea6e838c6ca6a50c4d8c543453c638eb1763bcfd]
private def s455 := R7 [U a9 0xb13a4b8 13 0x498d314c1c331615ca11a213c4a91624c5f0b5a9e29ec581f0ae2a246485841c6339e42cc51072846e9162ec296a781f24c6b04fd5923a3789f05056727eac85a9c24ed8b04a84f22c4bc6b13e47470b8631e4bc1f12f27e2b96616b326b392f27e0da25e4892153c83,U a9 0x1512c1493a0b8 10 0x973f677c2d48a89f12e28dc3077ad2485751b70fb25d510d10ce1a64baba0cb1dc3389f10628d6f]
private def s456 := R7 [U a40 0xac2616053110300fc 11 0x20e31c384384b31963d47788e0ef41c6383e2d2252b18b496729a58c3316929258ca683e50886841d7b32e5488e92521a9a8509de24a628b59672de18ab488490d4e4b188e0b91969a88e9de28e55cc507cf10d118a4346a8f10e10fe6384f8670e121c3c5070439c21fcc707cdd,U a21 0x941610c5c15c48148 10 0x2ee41cb987a9351c730e41d4d0eb5449eabe0ab58cc5ad6075aba525772fe9d83389715e61d37]
private def s457 := R7 [U a46 0x1106c251985c148480bc 12 0x52452de73923d2744a0aa22a2136af8a496d2be544b706e9154e4a49fa3bc750468b75b41c55f0e92129a854472a721ea5c9fa3bc6104dabe31e5ad511074d43b4748f52dc454ef22444c3ec6910f22645490a725242cc7da124e82e4a3109274c5,U a65 0xf1 11 0xf713726c27e53c9711621c4f99626e2964dc9b04323e4b98e18e4fce304d87329e6f8e329c3acbb]
private def s458 := R7 [U a41 0x58138530cb2d9103f0de 15 0x23628ad788d8471511bd871560c54541f4fd11518ad784a91518a5587e98518a1075351561d69015ea693147c8e915212a287e85788b212a28c3a9a504a4ad214e2eea294158c524a6aae0af21a157534b4a3aa29090578c7515151bc11217d4d1664c431d1520e198b48438a718ea28b1a9a2d2a09492ad73,U a15 0x314bc2e0c031cda328d2378c8 10 0x16713215e296a79472ae7e82ee3cace0b38d62548f132ac84a48f0eea5a4a03fa9a4783b93297823c3ba5e2c4ad]
private def s459 := R8 [U a50 0x169561655e1142c0ec 13 0xca9252f219a385df17e16a4a45c98b0b916a3b4c5bae1dc2b8be21c1da38cb907b4366ecb695118a7a9311c2458a28e30f66ec545b10ac9723347aa4a5e42ac38583504df213063926f182f449af2fd8638bd18a444beb06298196258336cc3182585f10e498668c99af12c1185f2addb,U a3 0x3453c2e91e 13 0x59a0e17c3bad652ccf852c9e95b18270cf125218a6a86e956bf89a859a7a1f6a094b5bc3ba2acc516637437e5b4c49b3314a88b74e42345ba7a1baa0ace1a22cd47]
private def s460 := R7 [U a41 0x5c598200bc2a1113f0de 13 0xac3195f17c0f68388e26c28a8388aa6e1d6b391e11e32c4d96e37c26cc701da0e16a2f84449d16a4d8a09a921a22c8f09b1966f89f09b31c430bf9361511a22b4470a919a2d49b09b2dc63a0e15a3445c85c8b526c6f89f17c658361772ce43875a6e145454c71451fa111274758b521c26cc741c6b,U a6 0x5606820098 9 0xe530c1aa4a45c982418244831662d8464a51c230c8b08b29e4bceb05b14734c458a792f3ac1f]
private def s461 := R7 [U a33 0x1706b0a82f0ed 9 0x6c8c611e10c259862e65dc64d4f28c2dc8b05188f15c14626d5708311628db70dc3b8524c31e6338a896309292f30ce519a12f30c5e8ed1e66e84c8bd1f2324d91fdbf,U a54 0x444cd390f0 11 0x19f1b24c45705e65c1be2b82f086b78345070991a25b8771fc2646290716128a31c9c93f0becf89f9362de8987345709d18e4c8c558ca7]
private def s462 := R8 [U a52 0x6c0982b0c06496a5099c5d160 16 0x16f29e55c2bc931252423445c8533e664c0aa20435b6a4c4a38ef18c6fc539a324de30648c51a23545d88b58ca78868e31ba3445e8cb1922e4908eb55c314a1aced98b196f2ae1a22e4929210a67cde314324dfb0c719a38c77890a622de58dbd16364c54507086a6a24a628ef2865440905f1ea294668af1344249292135431c9291f24248ad60989724a49c859c533e664c4b78c2af098f62ced98b09515adc3,U a37 0xe73a8f2244b0354f4 10 0x23ea085a8cd234e105b9392ae57cb290e334bd16f15767cf90b914b2b225509109334d5]
private def s463 := R7 [U a2 0x47d5e458e6 11 0x568e29d5314315a50ad4d45ac7d941354264cc9892923e49119526a5481f56b13529ca09b21572964fd812d40926a8a393b296b086aa824f42826a8c55443545a9b22a569,U a45 0x1cd610ad5814e 16 0xb321e26cc714e41d6f0f5386a782124946c8c51a2b29611721be2e48aab2b788fa9ed18226a8b0e1dc6386e8ef29c83ad621e5c44958926a26ea283bd375644dc78a9e5056304dd633865bd45292b9815ecb9375a45c8a30ee1de6389705a4fd374788ef29d4b]
private def s464 := R7 [U a39 0xc53f0ec4c4b9 13 0x434d91923346a85255f0d521aa68438a4abe2642b230474afa4c4c5a9a3c84c89d17235429ab4a1a4b84c95f2d4e502756f1726c8af94d354f50644a093ab7862ac223e2ecd51473725a4a097209d11eb78b91aa434a116f2c24345c9921415bcc58d52d4e1,U a9 0x13d42558261483a0b8 8 0x314c78534e118ab3887abe03e18a20c3b8aeb185f8cd03388b384af8c559d5d03b53d17e3358f1cf57d51]
private def s465 := R7 [U a17 0x5916c5d1315a1085e15852140 12 0x2dab09651611592c290aea35663c29c5f8c762c1b2324970fb73d8316564d5105e9651f22e4ac8b518ed58538bf18ec58c399764d6915129a2da18b53d515c42fa5c90d18eb285fd6d18b33a2cd892f6b08d19bf1bf5fcbdab217e31c6194f5a54b,U a8 0xa96656856108 8 0xf13ce1e644465ade2224b8a59112d63ccef0ed14b494444cb2729f84b861ade4fd2f]
private def s466 := R8 [U a63 0x7319c0d44c1f184 14 0x2b24697d11520e1c6f48275946a8658bb5cc50cfb26e43c18e3f5452921169b90f0eb3ec990ef1d22e62b25853f0df28a4347ea8e50d691692c2236b1a821fa50c5d8bf2e659cfb21e2ae9ba5208b1662eccd2623d489837ccd1d644d6907aa5221c4ca8243c3ad370eb3ed4d0cb8d150c5a4b990f4fc38d371572c227e4dd650fb27e4dd591435f5ef1430e320e9f9376e45049ba5223a4c47a913534bd,U a2 0xd32d95e45ce6 8 0x5f55727e2c6a584c92f079192518b70793554d0d52fa5b45e8dd5444bc738791a63753d]
private def s467 := R7 [U a86 0x8f3f89c318f0 16 0x449722d46893721e37411cfb14723e4186b0972cc43c3d50723e6581dd7b2a24d46f9ee14321c6f8af1ee7184d4f71f65d85c92123e13557c870e30fb1dc43aee2f6544aface13557c5bc5daf69b8358e941cbf,U a26 0x16b578e3 9 0x97862a2232c58cd5058d852fa989413f44bc475ab1411b232a98aee8684bd512b28a8c39ab2c630ed19890d534d4d]
private def s468 := R7 [U a52 0x5e4c85616842161 15 0xc503517534a2deeaa231a4d085c8e34e48fc0e0a676cd194f71c1aa2d49c91f29e558bf69c29e5589317e1c65788e1760f615e6588e23e2ec5b03e2de5f90e26a26a198d48ea149424769791351823546c88785c5e5a9109804a1143292be890a4a4b84985f0a62fc67,U a39 0x179520b14c0b8 11 0x2d60ae1cd5b075a3a4e48c8384cb1a63cc7dab21e63ad614fc2ba9aa9e272354334f352432c7d83ad5d2d2798ad9614e541]
private def s469 := R7 [U a69 0x14888269732f94e4a960 14 0x16619638d770df4065dcaf17729655cb39d624a42426c579beb185c8c5242454888a1ad21763acf592e52c9b9af1f6a786096f1d632c71a260cd58c4dd4f22629e44ca30fd9ef4dcaf13726c37c7498e1372bc25cc73ac29c7b99614e32cef1661ee37c638ef38c75,U a38 0xdf350fc3b0b1 10 0x17c6714e14e1dc33b760bb3947a86a9c29797f05eaf61fc2debd9cf15c338ad88e28e5bc5f12f27a4e47706b29ca3]
private def s470 := R7 [U a15 0xc131cda328d2378c8 12 0x16323c7982a24eafa1162ee4da6e1fa3cd0d2522ce4bc7f6fc55c1fc4187313679855c8b18626cb729c3cc4789f92f1fc53b5608f1e6a7879a7e4bd8304c83f5fc2ca57483136ab85c5374bcbb,U a50 0x565655e1142c0ec 11 0x5f85f90e25c334888e13660dc4394ed380dc4385f29cb38bf15c14ed9893346126c985e8d11c2b59c616638d8b]
private def s471 := R8 [U a43 0x196221722f89a2b12a 15 0x9e97b3125b4b71363f4779611692c21dea0939072ada5a53152c16949443d150dd4f47eac61c11b45a4e0902394c2ada2d289aa218522aa89252622da9ca9e072adaa893127aa384c4fd27aa481be8785d8a725d6316714109737487ac62ce759135442ee538971512729ba9617752cb59375241be6e94b0ef3ec9ba8e0a73749b8fb53c63,U a87 0x53c76795b46104d0d16c28088 9 0xa38e31ee47c2bc4854f1ea4748993229e3d48e91314453c4d8af23a3d48985a15929e578f523a44c1b]
private def s472 := R7 [U a8 0x4c56956108 12 0x2c62c6338a79972fe2b8b18b707a8eb5ec2ecc9ac633bce0cd8a676ceb29e1822d4d998664c2a261af61da3947a8eb1db14e30dbb14f6cc3ad9358c9716318b1e22ca2dc5dac275a7e0f109621d512c22a2584eb2c630d6f,U a35 0x8926178560b82a131 9 0x63e173ce3f8af1511fa57c85b6e0af47c5d8b493960dc30d397262d931f70e522c378c31632c2a08a890b5656f]
private def s473 := R7 [U a34 0x159 12 0xb08768e51b25c866884b4e1e6cc8545a72e439476a1a1dab09290dd10e2dc3cc6e8d956466d911634bcb3bce4988e90909cb4e664b914d0d516ea8a1a0ed33466cb19d6425290cd2123ad6147c2522e4ed1293e415cc913b09313e5c83b4570ce6691d354bb1291721a232ceb1b2374a7,U a26 0xbb3390a3acec3d0e2 9 0x2c4fd026535242494fd324888315250a08c3544b1a6a5e82a551302296544929313f4ed]
private def s474 := R8 [U a64 0x1732f9844a960 16 0x3dc258730a3b3e80caf1671f66bd4f2c644c29c578579962cc3dce308931c778ea21e226b98fb16d2ea151774df9a1714514928ba925115ad17524a6b45a5c51d42757d1134d46910f1f62262e8878fb17321e3ec451632262ebba29e44c5a4750bae285089d146bebde1ee41c4b1732d23ed5914467c5787da9e58c8987b90712c10d7747510d29445437439115774a38929151144547512522a52b5a1c63757d7443747e90d7bc4355926421a3f4df1353a4788879c63bc87,U a18 0xc92c4ba31151 9 0x1ec4d877ba629a26479b7e1ded592612626d830d990617c7789b51c5ad5b]
private def s475 := R7 [U a80 0x1d0d19d6104c5b0a0 13 0x3bc44c7338c6ac8f96f22c3447890609e8b95bc5bdab23e5f9361a2374374e30bf1826f94e1572d426cbf047d071be3bcb50d11065fabe09fa0e29c7796a1065f8a392ea088384d97e17e539e210626cdd32c08b5bc8f97e17e718cb2cc1523f55f11f26ca18598fe3bcc7,U a53 0x43c9930143 8 0x163424c91393446a8424dd1aa7b820c36a8a1729c9da0a5424438369452bce5]
private def s476 := R7 [U a58 0xb7379103f07d 14 0x169296504a711b4dc524b485996922a41d371070e270c70c528c2bd627adf8ea3344f56757c28a848a2a3647d4111511523a17a50ca28b17ac455bf1d466a966386bccda821be31d4b09e9354244f5154dcf70648c517a5781d4b38cd57ca094b26e638bb3ac15f46c8e98e29ce3,U a12 0x1e16a1706303d1612b 12 0x438a765c4fc87ace0bd2424246993b2c446941186a3887887a033de618b394767cd98aea7683830c70a0e3cce7]
private def s477 := R7 [U a46 0x1146c251985c148480bc 14 0xaf1de15e3bc770424bf21ed392e1353c4728ed0f11ca3d4af09a8f218a318a895f26ad686cca898a57c9abde44cdf0f5226878909de9b87688a88743c504d08a526a5788a9debb83b49b09b11e7e85e8ed4d47798e1372c6a69411151ea424b6aa252507,U a1 0x4dd5f4591e498de 9 0x1a63846c8708d93143846c95a18b1ac4786caf22fe55c9b1790a323cad1f61795f4788c9314d5]
private def s478 := R8 [U a53 0x67574580b7378ca2b09830143 13 0x9e90d09f86f8a965c70cc996f5b42bd7b1c2a2ace28a51cb3884ade1c29f9435843ac3ac570da3f26dcaf1322de1fc779435d459d8b5643d49fa9217b4f4868a29472de4fd6117b0ae1b44c975316ac89fa9218b32e624b70b7a8a5656d2f6b38b61255a42de65cbd96e07f59cb0ada3854527224a65cc48ef4fc83,U a33 0x3fcec 13 0x1410d51a21765e44e8d91a6748ed1ca1d239455c909ba528768dd1d2668314dd2bd4f07697209315725e6d487156768dd33563]
private def s479 := R7 [U a50 0xe2378e42c4ec 11 0x9e94d3d40fb3154d27aa28b496b4c42d44d50d0b91a25eab210750c6295f3345ac4e466a823449283455919a789aa19a3d432c59a8217a4fcb19452d428a334898e21e27a8872c6b58b1887166564898f53442cc314654929411e75ad3f0a1b2a494b5afe2862face28a5850729ce5,U a21 0x5c55d48148 11 0xc3a7a5049b85740d8574f4a093785cc30b8a7a4dca0ac65dc13c438bf1373e6674bc8a12623a41b0aebae13c5f8ae1aa2fc5e8f30bd3b]
private def s480 := R7 [U a39 0x3b4a8280b04c0b8 14 0x21a3f49c847a9a1fa688d919210e1bc21c378c37ec1f252c5a90e1bc6182c25e90e30c37bbe10e1be170ec28c648ed1f23cc570afacee185c8a10f252c518f91da3cc8f32c30c28dfb051bf685c3b38623cbb,U a33 0xfb3b8f43f8ec 10 0xcd04f4c35642ae618d318a9d89296553c669ca2ca5244d89e986334d913927a4d4dd]
private def s481 := R7 [U a42 0xfd 14 0x1ec52ad228aa69313bc21cab9471292dc57c5f84796e669d60ab97e2bceb1e21d6779a21e2157222324b6ad2344628b916a4d4769de6a81ad18c3c96b28c5d8a88c53346094e26a2e64b85148d18ab386293561c61ca72bcdd,U a53 0x16137cca2b09830143 9 0x16a27ab488e16a5a41f1060832d4b482381f106438868d519d770db88fbaeb58d114a2ecc709ead2b3907]
private def s482 := R8 [U a5 0x634c42c13c424b8 12 0x1a352cc98a59937fc59caf97373c79cfba1732e3f81de47c8f0d627c1f0af92f7dd0b9971fd9f0b096a4844853d1095045b50b85732ea8ade17e878768989e226216a848cd394778be0c921e3bd7f0cd4bc79c2d47f14d67c87abe16a3246e8c529ab5973006dd352ca093d5bc37,U a55 0xcb318d63f510 10 0x5343a82a4650cd1da4287559410d33454909594c292a166166668ed0b30b333476a3629a28e758b347453459a1a42545086859a3a4254514d545350889d64c4b5]
private def s483 := R7 [U a88 0xdf3f0b8 11 0xa897113e26a53844c7f0a52a44d86ca6a6385d44a8a554428d352fc47c869612362d22d6c394b31c12e2ad6910961cb99762d65cca59667b8f503654f1a2a586391b61caf853d512beb49c62ce55cb19611b232a68cb50f12c228e63a12344eb,U a20 0x3b4e2368d4 9 0xb7182b088ea4a61827e949fa252a69252f42de62cbc89c98a47c479862de0b2bc8358bf9930fc33b1647c4e4c52f4d1]
private def s484 := R8 [U a41 0x1092a0df 17 0xc4902254a11622ac9d0ab334274b196a0bd51ca3066aa25247e9151d62f45a94117326ecb89b94d292504d59bf1ac61cb98a09d30e65cc6b11106d6f14547c5a45bc2741f17b2ad731094dd472bc5445cc4305e6ac1d621b2e2a2a391f27c58c26dbf0b5aa258c2ac4f89b10c27c2f60c13a1785cc6b2bc5189b5bc13a5589f47cc7,U a12 0x171198823c83c1612b 13 0x3246686718a1dd6714e2dc29c5b9de1c2878728f551c3b45d5350d142e7bc7599f52c3954755c1c29e884a824d507]
private def s485 := R7 [U a78 0x394cc 13 0x3ad4b2722d69090f21c14b2be4388b3046a87799aab84389088eb3660ceb12153d670b92269b89b821ca7a964dc7d90f3043c47d90f3346e8d129c2fc878dd1be3549f15726e19a53826e2226e89b9824389f3ac66a1e3bcbb,U a35 0x171564b82a131 8 0x988c338e5dc5dc584eb050b4663cbd9869a8b384387768c2e447b2608e1dd7b0b8b465adc716d38e3acbd96b30d51]
private def s486 := R7 [U a52 0x264ac3016b5099c5d160 12 0x9298a32ea885454f2f2bd85354f27e77892a861d672c75c55dfb3960eb5fccbb663d8b38b395765cbd8c6172364759263566cc4b16360deb109125212ed9f716322c1ec2944094718d4f6bc0ef474a2875a9aa78abb2a1de848528c9495c3,U a26 0x33d0a3acec3d0e2 8 0x484b181297726c3882844e8e230e2748f936a887695f2a254858ca897a3b45443c9927e8c5]
private def s487 := R8 [U a69 0x9a6a1722f94e4a960 17 0x3bd211a2434a48d18b3b2e64c091ab2a232e59ddd1492c2588a89613b465c577a45ccb3b5a2867c8b993e2e62e6048b79671c124a5cc095f459c59d8130a5bcb9bd21737a43bcb9afad68ab93eb28869752da454928a89495f48885460d14f24abe9116b45f4888ed3e45bc9f6241d43bc2735aac8b19671732c6b28b79676243bcd6935565fb1511de28a524544a4813038a89256b4544f926a08d22224abec4a24ad68f926ac48b197316f2e6be8ed0c0bf624abeb5a382494b98659131d23bc92973024495ad81c6bc89a6ab287787784e6b460535565bf1670bb53c578eb0e358c89b1e1de564888779592221385d486afa56488b5a2da3bde90af23a162774b2afa3b48893e392584d791363d77,U a52 0x1375d560 10 0x5c8af0a296f56417c518cb1b32ee3daae2aeb1a122ae584b1a3e064a12ab9632c28e925]
private def s488 := R7 [U a74 0x6d44d6116c 13 0xfe6ac8f8f71c63562823ed1f1c63dc7507f23e3dc7187e23e38c7b8a20fe6ac41d1f1c63dc2d07f35620e8f8e30c73dc3dc71b7223e3dc71b964c8878e31ee23e3dd4d11f1ee4cb4e0b33563587f0b347c7b8e34a415e1fdbf06b6ac32c77a3e38d5f,U a61 0x3e4e4 10 0x4243643a46c8e2a187487108e9a87f1520ae31c4d4e90528be12cd92cc1d235468878a864d47111a2a4bb0fb1d2364b7]
private def s489 := R7 [U a80 0x1b5135845b0a1 12 0x6f8c71961477d4be88d1612e6a0b4e10f31c65b2a26e564ab9612e621e4dc5f55910f26eab9612e6d38a590f2b2584ab97372c31c65b2a4c8cb8e311f32e38c871971c61f8638e32655f0e328e47d4d,U a8 0x224f33b0ee398e256508 14 0x8589796a0a694b2da3449c93f2f4369827a8ac96d262584b392f0b532c51a3a1965350d0a51a22e44bcb5162928535251464bccd]
private def s490 := R7 [U a21 0x1981650c5c15c48148 13 0xbba7618669d37097aee17eb1a7e57c15eaf93f1772be9bb7e0a4a7e292b1aee316afba61961ca364ac84dd592bc11e3ed632da1f6bb99a13a334f50629b74fc39eae93f5dc9ba766a8af97725e0e969cbba7e4dce112f2ee34e5dd3f0af4dcc913f3cd83,U a49 0xed660882a0c8420f856148 8 0x10215d45063306514b091e183544ba857d4f34637d630cb10624d092e458c50e0f3ce74d29]
private def s491 := R8 [U a44 0xd7398ea380f0 13 0xb794714d24a51486b4a2aecb96e1250c66b4b71091c446abe1f630a41c8d13657d6d09cac620ea28c29495b4fd18a15e20e4d87d9090971692124850713d31c9b11aaf828a8390f5349298a0c196f2844d8c558c18a26d07514fd3c457c4e5410af95e31cf126e52cf5,U a63 0x71b50d04c1f184 13 0x816243b5590b30a71ee38d690e34dc878fb10d1a221e3ecf9092ad243c9b8fb2045cc879691f6d68a22e61f67c8e08fb20459cb9b5a43832c9893616c3988b0539362cc31c730f722dad1d54d13713f544b095702b8f1a8e3b5596e42cc45a9a774bd0a48a22f42cc7f23e38d5f]
private def s492 := R7 [U a17 0x5956c5d1315a1085e15852140 13 0x1830a7306c58d2bee71c3125f4c1af2db8d89bf63c2f2fb9c7316c382dcc31a2d78868538bb544544b8a6a1266ac31d8306398a434bb5854f06d4ceb1630ec896d5445d4789895842f53552c32a5385a5950b727ac39860f1624b496153c3246c9a2a6959,U a74 0x495f1603c09c6156c 12 0x37c9d1422822d4928a1132658fb14f0f51d6fd8fb23633e3accd91b1f6e786f8eb88c3adeb28c0e937c5e8eb2bc3a4949ee2fc8b07eccd89606c7598e598658b31f638ca7]
private def s493 := R7 [U a80 0x19c791b46104d5b0a0 16 0x1d606b5dc9b9c60863442d8970563bc8307f1de2be3bc83071abe1fceb31c0fe668d11ba19a21e6e98e2be374879be4d83bcc728c0cd1a24d56f23e4c49c8fb22244cbf17238c57cc72cc38cb19ab2e62d42d44b8b997ea08c39733742fc639073c4cb,U a41 0x445082a0df 10 0x1371633566fc0bd8304e8cd16a4dade08895a2c49d16a3584e4af93a5443c9764381ad370b38d64395e13928c5bc5d93644cc7]
private def s494 := R7 [U a39 0xe2330f43f0a94c4b8 12 0x4f42a2a08c929a928a894a24a6281eca518a14a4c8a324a0f113a4c84f4991fa304ab04c92514678a9a7a9b20cba6a2949915a3042c653c990a79312645cca3956534d91572da5dc2425ad0d53cc91352ca9c9fa26a42c40852935274304ab3d4dd19510e1eaa68bd0ca90e5345e9ba32a1d4a68bd334ed,U a37 0x3ccb1354f4 10 0x6b425466b7e4684689c88abb83f49510ea08b10669fa24426e62a426183f9691fa484c901bad212a2c4911fa484d5]
private def s495 := R8 [U a63 0x1b57319c1f584 14 0xa08ab8cb1deb990f1134dc7d865892ad221a9b90f0eb3ec5118132609c4349b8e363c5cc7d90f26ed68ea0ef5cc9b8fb21e35664cbb9572c61deb9a9a43855c419af12eb48ab9634dc7d90f0e95cd29125163504b98fb21e24a4553716121a3bcab89f94126eb28a093f26eac8b08b0b5a26e3ed6511d22aaca8e16750d7d7bc494b990f1f62a29bb721d61a2768e31d2948768d11f6a697a0ea2f43a5290d91be3f87a8b938c3ac7197647d5f,U a55 0xed32111 9 0x28a2be3f8a28ed07b06384c32c330bc3ec658361f63fade1455bd831451da454bb]
private def s496 := R7 [U a39 0x334f43f0a94c4b8 11 0x792d6344c317a788f93742a24e89a828d57544f110919ab084f4f111eb786189fa12869da04c986788f93641e46e8c910218a1e48f14b2c60aeb4819a4d963315574344549e851caf18a8689e90223d6f07919a1b22449d2ace1,U a1 0xdb3c91f498de 12 0x14a2ba5c45e96724251cc593a25e3ccab147282638a09721691a631c9b0c58d647cb397e1a628e6398a2e4d5]
private def s497 := R8 [U a87 0x759d0d1841316c28488 15 0x44cb107189957ca6b421ee38d290f71c63a8cb8e315c3bc3f0e32345bc7b8e30e41d40fd5f1325343edd12ee0ef2be69cca8ea264a6ab213269c0fc4c9d1161654265595c4a6afa0f71c6265950e357ca6b66408579131d12b25dda1071ab2685b31135f46f0f528a1ee84871a269a8a09a71322f43c47d8bb95909c37a5253547,U a87 0xd5841316c28488 9 0x458bb53c2cc658bb17c2fc638e628e8983edb331614632c718bb53c38c638bf1cc89b960bf18e3985f8be44d9b]
private def s498 := R7 [U a12 0x715a863170198823c83c1612b 14 0x6687a8c099a26a849310e50e5424708cd76c63c212c999731eb394b2bed990e1ea424708cd0e119a2f8908cd12d9f0548c11ca4582d84b34c3b4708e528c55c838e72ed3b0848f52764c4ed05987717521d5728e7287a93538451cef0c12fe19c839ce618908e11ca3cc4d4729ce578a38c7a961e643c8faf657ceb,U a40 0x9953510300fc 10 0x12128e55cd391b18e2ac1ec518ab32c142374ed1ca538534d906316a504e50a13ac8f]
private def s499 := R7 [U a80 0x1c0d19d6104c5b0a0 13 0x1511a23546e87309b1f65988b0409310b31166885989b374bf3ac29c1fc458b32fce309fabe0b622c4d97e17e539960368730a65a8bf32c4d8a71466f838cbf3bc1c61cc658a316c38c5997e2964dc5f9ba1362cc7596a43cc7,U a17 0xbf52540 11 0x23ca78868f14bc2a242c779191fab084489d2c26d4d51b53be584f121a4a8628d11a637423c26c458d31c30e623db5069b8623c39ac2578399666a8699e24346b]
private def s500 := R7 [U a73 0x8f4d8aa3f89c3c185 15 0x1be3ac17e32c519be3adeb18717e43cb98fb0a09962cc71bd61962fc51ceb88c4711117a1f66f8a29d628e71b660eb1c6a594729253d9718926246cf585f8eb0d11e232c344fb89726eb396327e53e070a3166f588e2d220e758988fb1e22ed0f6cc20eb3875a7e53c5a54b65d5107595e2ec0dc4a4eb2fd5f,U a50 0x224982e0ed 9 0x62cc996318d0381996333664db32be161162718a1a8a2be78ace08d0feb68e126a57d77]
private def s501 := R7 [U a53 0x388c6511365d56037d42 11 0x839470af2c6e786a90d6cc5dca38c62ca564a494765c424344f71ea2125149c9da37c7f089c260ed0942cb8a20ec88f50f72ce55ca38728b19ee8485799521253817c1bac644cd11da46af614737c728f911d3b421a2ad1d226425891070ed534a495728ebd819a5bcdf1f23b56713955c3e4838bd51c4754965ca9,U a35 0x1e48826178560b82a131 10 0xfd875b4e70c398ab03e1aa36461861bfe33842da735e5fc30c75b6e29eff8fe0c3394798eb2bc58c618b1a824f56f]
private def s502 := R7 [U a87 0x1cc791b46104d0d16c28088 13 0x5645648135a08135abe8d6a8ed382a2be9597a4565ad1612a29a8ac9a11574d5b915128e294ac8811596b5952640c106c21ade47c31cf71c61ee47c7187e0c73dc8f8e314438c749130e35645bc71afa63c755c42bc3ed1d1ea44d4d1e938a35a114b894129ad087a91363c3bd5909b8fb7a4d698f51d29,U a49 0x63088590b0424f856148 9 0x32e6dc6fcd19ab0f14245bc8b0e1262334e511d30428c558930559ca304a70535732ac49bb62e624c8b17d9f]
private def s503 := R7 [U a53 0x21174580cb2b09830143 13 0x2d651cb38b3ad218e62c71ac631612531d4517238d5114d46c10727c284b70c729c7b1131d620e88c5459716e50c871672862f8838fe5182a45a8c73b4534e11b238cb315128e59c9f94324c54467cc19772f6a38a295159c49486a7e29228ac58bdb3e3ad6f16d9b,U a39 0xf53f0a94c4b8 8 0x78aae5bc9b10e34660d4f17736621cb309a93143451cb39773246583249d374af]
private def s504 := R7 [U a37 0xe3244b0350f4 14 0x368fd784445c312f162c383687e89e1cc338f21fa468628f50aea824e4a3ace04c8b9312b78a4abeae9690b1abe63d394f42729e9353a451d2f2d42341fa6a8c5284558b19572ba424b53344e4ab8a3884ad24e4abb3e147574ab9515bc5bcc59ab4bca3,U a4 0xa52b0d43c4e83d0ec 8 0x10e5088312e29e0de25c5503ea88a79991211b23b4a7aea338ba8355ab2ea1d85b2163c85b4a79864c4c1]
private def s505 := R7 [U a17 0x1095e15852140 12 0x59d4d2824f45fcc396752c18a4eafa29627a316a5afe2c652d2f1632b6c787e8c516eb39aa0d529a564a596b2e69782c6a598a62cd79795fc56ca0b1e176b3ac205910a584b396b4bc3442cce098b5fcc396752c2b66ca7a504b9,U a13 0xba438f23212a 12 0x28e4e4b117a4442da5442917532a5087911aa68a59632a25751d26a3b453c8396728e6989c89a9a6314e1]
private def s506 := R7 [U a49 0x3b55056548 14 0x23a19c10e81c6395222a628ef1254d44748a8f210e218675d423c66ccb92e32e5bc7716f21c62c6742437c278c58ce2be2a49a90e31cc1094a124449290f0928d918a2f45a8c612c0d97e284e5,U a7 0x151 12 0x6e11d930c1b56242c98545931fde708b14634c3d5ab0e51eac992e14d1a25244c4e51c23d41dc439e6b48888f357490b3e2223cd6f]
private def s507 := R7 [U a79 0x1c0d19d13184 10 0x4f88d1aa2a259c4f88d69c1e2658c707899631da70c765487157113584b3a522623d489a9a0cb05e15c3fade6ac71865a3eaf8778c70dd1c6988f50bf21e27c639d644cbd,U a35 0x70570564b82a131 9 0xbe97223e2d6498bb35458d0d0f30729aa2e4798d621a2e47f0632ec670f316d30a4d5a70f31721893b47c91ebe8b18518d624c53cbb35453c9a94d43457]
private def s508 := R7 [U a35 0x691e08826178560b82a131 12 0xc99c3075b7e6bcbfaf632658de70f32bc2c6a89415bc1e61bc55a3e32647c7f1762a258cb4a161a7544acadf0b86a96f0d91bc474a795623e60cb79e607f6fcb798614f3a4768f942db70bb0f942c2c6a89415bdd705855122a4e4849ba1566688586b07307e2164086b6d4b99aa36457,U a45 0x45d4f 10 0x26e2b2bc92529e61c29e1ac21b061fc8f8b993751cdf145059abe52cc71471769b9d628a3acf5]
private def s509 := R7 [U a39 0x334d43d0a9280b04c0b8 13 0x3340903ebf99511a2de434a309488d0de2844b9861422d44b97a3e4eb08703c93a2a54b07910eac8508ab3342a4b13841da1dab793a1fa868ab3743e4d90518b119a7684d4eb1a23b43aca3162334bd0d1324f1,U a51 0xf32c4ec 12 0xac90929e4756716b2e67b8b394e15f62c0f8e30f626a2e4ab106bb90a12e272544f70a92a2b38b793f5dc5393229a4749ea362d22d4c1]
private def s510 := R7 [U a25 0x35cd2388ca525784e108314d4 14 0xb68f561c4ed6f0a58f561c6f0a32de4f8a594112f04da033de51a3a53c7ab0e30edb851ade3b84bc8e8f561c1bdb70a35bc3704f08f13eb79b715c17250427c4305ad1828c7909d146508b491a4d8d1894b9e378a793b2da5656116d52c67,U a23 0x29539 9 0x4e4c312112556430cf51d6688494c316142ccd0c986198a2844fd8b53c5dc4f98f3d40eebb89f28eac9aa2224e4e1]
private def s511 := R7 [U a58 0xd1b56119c1316c2247c 12 0xd622c22ceb2bc19a7b8eb2cc2ce0dd106b39f625275a1e16743c7d94e11b374648fb3dcbb18b07622a3346894e1d6579be2be5a4a589b94b28426c578b317a1365d9ba28a3d42bd152623ac4c47a9131d24d8bb0992ccb51ab43cc714529620e6e877907324cb,U a53 0x2c550591142b49830143 11 0x9c8f7057d093d4dd09c9512d28f91b21a1ba32d093843d4a69ca06e19cb384196e3dcdf13924a444e3]
private def s512 := R7 [U a42 0x14d5a8de3c8fc 13 0xa926a2ac6498e18e2bcd50588ad1963154d0ad19660894a6214d51c639562ae5f858cb6a625a9be15e31c1666399215e1251526498e5085bd572fceb0d398321c9495f06f8c73ac9896a284262ab8a72fced,U a53 0x14b540ca584c037942 15 0xb710e25cab91b1951be5c4b28c718a305690e14245646fa422de3147c8c11c637ca1921121474485653b4424b69ca2121c6b291d2fa7a8ab9392d29e875884aae4e535]
private def s513 := R7 [U a40 0x379422d96153110300fc 13 0x8f2ee2ae5dc870ef31c49490a0e0c127ab39770ee14227c5490e0ce292cf96f41c26a434a79491525098e19858d572ce1de6389292141c0b1772ce31c2c454a0e23853c7707759c838c72ac2e42c49091e2b22047693532c97,U a58 0x615b41356c2247c 7 0x7595e1d641c11ccb9ee5987d8c91664d8f595f09896a3749b1de6382bc839ba324cb]
private def s514 := R7 [U a87 0x6744c0d16c28088 12 0x6386385e10d6f12929a32c638ef51c32c77a3e0b51ba658df18e7b85791338c08b2fc658c74242ccf50fd0fd26ad988e9092b2e788fabe5ecaf11f2de32c778b317e4d831d6f28e38d1306c5dccf98b0bd95e1ba4fc788fd27a2fc9b51462ccf862aee7a841c9b0c762c31d9f2ee8484d8e344d83,U a85 0xfd2f4e4 12 0x55ace55c9704748f9356ccc1936286438378975dc17c26c6f14321c16a46db315660c9753cf71090b59594748f9093c4748d92fc3350f]
private def s515 := R8 [U a34 0x22168260b82a158 14 0x658d22e4488608fb19642caf0cb1ca7580ad6b0b68c642ca30d33cc65bce0ab2ecd58658eb5bc3e50b71c14224439a12474394af1d6238364398914248e89d94a1a6364b90b93ada70dbb065bc8f8a90ed31e1c42287690d1723ac9d1362a43fada1d669c658c69e6af84a4cd1d653c8e9fa2d26c47e8dd1b23ad190ed42c67,U a71 0x67435131b46116c 10 0x13f3ac89831d9f0be3ac2b0df1d63f8758f70a71ee718438949d644cdf65c18ebb8a39d644d7b0cb1bea18658a717e38cef]
private def s516 := R7 [U a80 0x6d19c6104c5b0a0 13 0x1eb08e1fc47c7db2e50c77837c65c0e11c31c7f0df65ca18ef6e432e11c77a6e3ec50d0f65438c3048f8ef31c6597a08797629c8fc0e11c3f9431dea687ec0d90638c38c7598e1c6598d5973286658b98a788f31c8390f2ed5f,U a60 0x2f4c0390a8 11 0x26e4fc88813f2544496e668d91a22f8b18aba6e2a24749a94d57c9f9d62c60ee41d5f27e0fa3ec50a6e4d89b89717b2c2638f714d1dd4f]
private def s517 := R7 [U a2 0x2dd5f458e6 14 0x28232a9e93509f9a6364638504d31a231d3d1ba4d4f31ad195604b583da7a4d46ea0e0fa26c508b915a29251c9f94b4741a2839611675ad410b91ba1ba2285d8b91f62b222baa2c22dc7d96b18e2ec5e95b65441cb597f6153d0a115a375353544fcb791926a4a557,U a40 0x3b4f0304fc 10 0x28232d4b29e196af8af9b73ae14632c4c91125c23c870f12823bace14627c4b8870eebb85188b0b90ce32c2592e36618caf90e1dd57]
private def s518 := R7 [U a39 0xc43f0ec4c4b9 14 0x1aa2f458cb910910e13caf08f0f22ee5588d334989ca19a10d354434bd424989d221a644dc8a6ad250428ec393f2de0dc2787f15e5584e4988b92eeb495720c4545a4b7957434cc8d5284454c93845f4274668af354f5,U a45 0x6a5cc26cac5814e 11 0x4549d09d6b41de3a52522a3d57d07d90f10f5e4c0a8a544a4883a827e81d26295151428a6f8e94547a88d9492a25048a9fa6e8262628a91fa6f8fb1e23a50d]
private def s519 := R7 [U a3 0x1d0a62c09c2e8d7340da3791f 14 0x15d1e4b517a558c716e1692d4ad91213a4a9de0bd2dc558c7146508bc93d2d2524ad03ca2a2ba5ad2113a2d26098a1a618a3bd151821de7882dcb548427627612bbe276c88c154491,U a50 0xe3378e42c4ec 10 0x1ca688b52823ec2043256d33a468539411f6a68329612523545c95a2821065382b5453eccd05e485152a29151ca3350d]
private def s520 := R7 [U a37 0x7020120240b0354f4 10 0x152274c31761922d4729560873245589e98653830c870d929cb709b0a62cc2de3b83b1665b83a4c3212474970672de366ab8509671e23e4728e925c1cc4b9cf0875bcb717d5f,U a44 0xff580b839cea380f0 11 0x7d82d25251f24a4c4fb29c514b191f21a494bf11f24a578a68524a69d33d2398b4b222ae5bda72caa2828ab398729c4f55758d0f]
private def s521 := R7 [U a71 0x67035131b46116c 13 0x14f32668cb9841c54ada0e22a5511fa316071712522f421c4c8bd0e2a883e8971965486f9fa0e662b2e0388a95447e8c581c32c75b2e23838c870bb1c6a78731933ac7f0758a331c5ccdf06b146718b310f32d4309b8830d6718bf1962ecef,U a66 0xe5 13 0x1de668b91ea5fcb395f0948fe11ccb9672be438af831d672be438af8bed987797f2de57d9f14314329c878cb9ee24277aee09f31c519d60b929d13]
private def s522 := R8 [U a39 0x330f43b1414c0b9 12 0x22a21a4549510e1ad2ce5388a9666686696222aac86a86a96a9e87c9591624f458cac9722bc9d8ab99a72870cd53165bc62d752b216f59cac90e1923e4494d533457c5bd8715d59ccb9474f4f50b1a7a6c85c8cd13d384e9,U a63 0x2fd2a539607f1b47319c1f584 15 0x2c21a44555923a1571a4545595f42f65cd596b44948a8b6b122aebeb7e2864fd8f13f2c6584abaee13715c3a8ed1512ae585891435f458c89b1e0af545bf2eedc86c9691ea59c659131de58cb095713f26e27e4ddad1376e4455bf56422aa8afa27e58cb09575ddef0988d232e4fd591572c2f78348872b2c78abaee38a444ac83dd7518a41c57bae0d221c75d5963c55d771d458c58dd113f56450c9fbde2c23ba75d5963c55d7715c1b2a89576fd71]
private def s523 := R7 [U a23 0x592214942138 12 0x15d38229662890af247c2d57513d5845a453d2153429e908cd27a11e5fcc31927e85748a962254a593d44437652cb110b162105210e1334cb13b29e384698a094f334f3,U a18 0x2fd4e31551 10 0x2ae67c5785799f30ed58908eba6a50497b2e16121a3c53526e5055b0578d63ec4d9761253146c8dd29c5fd47]
private def s524 := R7 [U a9 0x18c2c13c42558261483a0b8 14 0x70a3a2825250914917d9f04d4778e11ea474a114a2d48b1660b51823155f2e656c9f0ae95169c9330c06f0eed396f0ae5086294a1d53de5096a18a08cb10570ce2fc2de1b88789630c6f0a5ade15c772cc08c2f8b317e418a88771065d81b90f24d63,U a25 0xd3388ca525784e108314d4 11 0x7ab0e5bc1b8570544a0bee85cdbb0e1466dc370ae3788e9af079674bc88a9f633828d8736e5bc87]
private def s525 := R7 [U a11 0x3a4b8 11 0x949690b5ad2549152a236421c5f875aea2c55717f2d61c22bc75a7e2625054f28e29a4c4a3aae88853caf13529470865cbd952314709321b2568a0a2297825e578eb14a4289d95a26525029c5f98a7585a94a0eb29c598832bcf3,U a7 0x894f150 7 0x146ab834d5703b336b79861694fc20c69aaed98658f30f310c2d8a305b34d9f]
private def s526 := R7 [U a29 0xef3c8ec 9 0x2ea9a94d0a0a3a38433460a62a58668a49352828e826ccb1ba34d315745d43354d14d252a5898a92b18e08fb32a5b458cb90e91ba34d31062a9a5b42c535385390ae96556c2eaab8da98b2c2b186eabaa4834d5d50509,U a85 0x6b4c13c0cc2f0e4 9 0x13622c17821ade025ab21745292e1fa438771ac25cbb87314626d1f]
private def s527 := R7 [U a75 0xfd 13 0x51c8f26e46c504505d31745145caca3066cced860c9b08312d7731628e75af61590f2d28dc8510ea46887a82448a2898a365a99a0b31f22944da8a28a668654dc93221caf929474d110d23a23a689c61ca30447c8792512526c28cb951429aac97710f514cd151474d5,U a80 0x4dcfe270f06144c5b0a0 10 0xdf06f856f587a9136ccaf9970611466ac9e8e51f6388658df23431c6f95219637c47]
private def s528 := R7 [U a27 0x3b4e2 12 0x1fd2f17e7485f99a16f2be4bce91a225e6e98617e2be2e226c628fd6544bd8b2ee688cd3b42b251cb72ae1fc2dcababe29a20c454c587d08e2849b4bc2b2b7947126578bf324334648668a3992418478f608f4bc23d5f24cf3,U a51 0x17f5a942581512c0ec 9 0x5ec5f837477a1247c644bba36a287b9674e424cbd821c93326126bdbc67ecb5aae10e3dc5ed4716b55d51]
private def s529 := R7 [U a59 0x3a8de348e03c0e4 11 0xb49361fa3144d97e26a53ca894932c7d8848425c13ae3b97f14632cf50b49652924fc6598a1f65b9ee0a731c6584d8529967c8212e09d71dc4257f14632cf50a7073096598529962825b9ee3ecd9,U a5 0xc52c13c424b8 9 0x9e9350cd18aac90926218a3546e8b78b78da1322346716f22cd33d44e46dd512de2de3d50f3b4334518a91092d4e100396b2e6cf9cf0a35bcef]
private def s530 := R7 [U a87 0x6109a5392a1356c28488 13 0x3f659458858bae14a1bda10a51021bd8f0fb21e9a88d8ef5f452c7da8e2ae54432d653ba2c4774b28b175c38c408a50de594ee8b163c29437b4221244d4772c3343dd091ea44d9b0f11ba2fc878fb0a0aca2c4ee838ddd162eb8594589022958f08114ad08d08b1564a3b962de3dc7191f66c3f,U a18 0x6b598570bc5b95a31550 9 0x33e2a252ca6b4e1de41c87b1e5fcbb8bf97718f2fe5dc3b0f63eca71a71b73ce69d4d1a752c69d5121e5dc7f]
private def s531 := R7 [U a55 0xec32111 12 0x2de5ac176988d9312a0899115115434d11b30c38e60dd6313644ca70d791607f02b0b65396f72c58d9335e4186c8d11ec3b41ec2f1cb0f6539366f829c3f90e1f264cd787b26c1fc5d95e16b514b79575dcfb,U a59 0x384ea3c4e4 14 0x13f28e2f24c54f1c10d78fa5e48fad22e488ae60a7ad264ca526229ea69f657d1d26a0a55140d6b48fb4742750949428eb495f1f65142be8e9632e4fd]
private def s532 := R7 [U a19 0x15a3391e54132388ec 13 0x15ccb3b49e81d8ab17529a2827e8b58b74d416221c4c8ab2d45ea7a12a3b45a8bd494e911f0b517a498979362be534b715e2acd504792f2964f4d50a591e929a224252c9e851cb7aea23e51d2f29629a3ed3d35414a8a8979aa494d15b4c3,U a30 0xbd6b10c5c0e33c8ea3d0ec 10 0x2be5645a8b90a711e078c88461356442c84787e438c30c9aae14eb995f26c52577]
private def s533 := R7 [U a28 0x1214c1605c0b0 13 0x1bb11e1ec3a55716e0b725455ccd2963a45f0e11d21c2d990e1d2384384628c116a3446994b6cc29670bde4d8768fb1c21daba8fd29a21274b3e1d223a52cae9da1aa2dce130c4c4a88ad18229a324708ab87b30ce90e132ceb,U a37 0x7120120240b0354f4 7 0x1864248e92e2dc2dc53afe15626c5982c4e113d30ca716327a54430d472dd6f]
private def s534 := R7 [U a11 0x7f1a871170565483a0b8 9 0x14f24c5f8bb1b30fb4ec5342d9d6538d193b13b3ac670e136626acf8cb99f3467589a95f4ec8705d8b13ac1da51a4a2a22a29d93129a8885193f29a17622c51a9e9788488705398a758cd3cc5d49a95132c57,U a26 0x1655316a578e3 10 0x5446cb2a1b25c91114d0a8b2a14d65511172ef9f9164196668e91b726e97b562ce0c24445c8e79b3136df91f0c32ce55c9b8fe978cd29c5b4604668d953591]
private def s535 := R8 [U a74 0x71b50d04c6116c 16 0x3dc7187bbba1ee38da10f71c6df853a8e2264087797908b7ec38c7bb4218e3ac6e8e31d23ed476b43dc3dddd37e1eea38ed3e46fca38ed4d43ac898659d32f64347bb5a1965ec7b9f22da544ab9614d47509b11614e3ec92b5a15e2cc539021367c8a89612ae9a8a21ee29c718719132043dc7187b91f77429dfb0f71c6d0853a8ed68928fb4d43f1612ce2ae59cb0a9a1c6be877ab21575f43bcb6ab2166a394111422c598e32045ec38d692c25b4b3b5a1452daa39417a5290e322631c44db93ba1c69497a23e38d5f,U a12 0x159421623c92a 11 0x4843b5251514c41ca5f8b10e116e49479ab267c3ad754d430ccf8eb0eb5452f0a51a285cf789093153c4c4eb0870eecfa9626248547]
private def s536 := R7 [U a22 0x5e138 11 0xad90b08e9aa978cb05c93124ca31e614d2729d94b05c9211925ada758c58cb98dfad61d715cd3ab6c7860d632e65ad2f18318313c11c2188b15b0dc4a44f67c27a8e93b25d5f0dfa822629e94b5bd07,U a67 0x4ad60 10 0x14933441ccb1f6768538d11962ecef0fd1963bc7b8fb3a443c51c9b95e2964dcc71c32eceb07b89baf6a58b490f26eab8b6ac621e4dc4dcaf19631d6737c3bce3]
private def s537 := R7 [U a49 0x764c9420f856148 10 0x17b36615657cbf9de08f24c5586e096cf8498478f616a5583b49315638c370ab08c30aaf8d188e2e6d9896b1827c478d612e27c7b1a337e418933ac5fc8f87709329caf,U a19 0x1494f91f54132388ec 9 0xd95d4534cd2b20b16cc64d7760d5d15f3025745e5752de908534af99a36469ad22be2f62be57bde2de57d0b9ef30d51]
private def s538 := R7 [U a12 0x711e06a1706303d1612b 14 0xa090b1ce6cc394778e8877b36624d691a3123490b1ce1f60e53d4708cd2c4384691ceed84fd7319f59cafb66438c48458f31ab28c6996250473a760538a36fc65dcf0a12f23159f0e16bd570a68b6a76ab870a1e39d67070aae56cb3a3e24219aaba8e618d194b0d7aae47ca3af657ceb,U a40 0xdf2b09853510300fc 8 0x5986a8f1236a382cc3590e1dd7705986b21c3383c5c32de46c7755c3c48d94e0fe2cc14a3f8ee29cc7]
private def s539 := R8 [U a73 0x4dcaa3f89c3c185 14 0xf79d9294e18f38f92ec6ac88a266042ec598cb146f58b69612e67042d4848f52e6d59111f6d98d59111f6af83ed4565c356519111f62223ec51bd609616a4946fb563ec88b662223ed5f0bd23e3c5971c45bcb1875aa2296544b1bd618158ca8b6657c545972345441e41b9135141e48998158c47,U a31 0xb1 10 0x13e296df9af0fd1e6bb81fdbf03fb7e379770499af384b759c3cc6186e8ab18613837541131544a5851c0e2963c4798dd6fc6f0dd296bb84f4e12dd6f]
private def s540 := R8 [U a41 0x1392b0ca2d9103f0de 12 0x4e3423b96621a8a8a3a9a3ac0f6b494d08889962c6290d4545994e14543410d59ca8a8a4f50922a21a8895e222778b291528a14745494a9a8387a83b50951442488a6a2722f4111544a29712759d0b7963544ab95f28e9e89e99a8a815e29c5b8f6b491543413a2bea8a2a434545130b3a8e2ed1b534a1,U a52 0x264c050d9c5d160 11 0x5d8a31d61de25bc60ef78c50c77c562c7099262f62c7098931ec58dcb0bdac62c65454328e59daf1a72ee51c58ca19472ced795630651ca193f14359dc3]
private def s541 := R7 [U a53 0x175580cb2b09830143 11 0x5a57704b16f1ed9b19b72c2cea28b3a7e5a56b0b7b9e2dd831632ee44c44dfb19f2ee28644477b1644d9b13f2c6e589a9971dec186605b29c638424ed1c22366c9461b26585a4e11b25988e28a2c6848b4bf60f612dcb14566c67cb493f5ac83,U a55 0x31cd63f510 11 0x10d13623a525771ef36617347c7b95e2aebba9a09b5142bd1d13547cf916914252846c9a8ed1927142c92926cbb96626a19b2d2a2929474eb]
private def s542 := R7 [U a18 0xc92c0ba31151 12 0x4f9972b651c2b8f60a118a81c2b32e04c8aa0a4a398a3448f067c2b7ac0aa0a58933ee797e07b3143cc33942779260d979cdf821b2e11115ac99a725ec195b0c551c9b04d8fb55c1dd6b25e1ecbb,U a8 0x205585c109 8 0x33e2585f14b1724a56327633e21767cd98be0a6b18e78ed1e29dace33e58d2f]
private def s543 := R7 [U a37 0x38ce63a8f2244b0354f4 10 0x254438a687910e7a8d515d07f58cc7826d5d2a258d6f13102d136b496367d3d0bd0872e45984398b34e6659f23e33e58d6f52c4749e8fd29a6685e8d119a3d559,U a45 0x1cd26cac5814e 12 0x1be2744d48a8f51451ea4948d12528a4549d674226a881243e8975c4c095151448549107504fd08f9152269a89b1453142e65bcb58d1514a09fa6e88f91b1f64dc5854b1371f661d4f0fd5050d]
private def s544 := R7 [U a85 0xcd2f0e4 10 0x77907057a0e218838b390715c1ea3bc72a0e21b066ac4d441ce51eab783bc872ae41d1f08a93f2d42bcab06f11e2bc5084256930a2249f96aa082ac5ea0e4fcf107710e2e646caf374f7,U a16 0x11f310b0 9 0x2d45c8ef1a219f51c778304bb14ea7a421762544388f2fe30e2ed4f59c5dc3ccb495153cb385fd6733eab86aa7e5f93d]
private def s545 := R8 [U a26 0x328ed3d0e2 12 0x3a44441bc528b10990ea4f9960de294498b134427ccd3b42966e8e919a1d213a668a58ab94d0fef985fb262625043332c9f03f95f32c748de24cbd1412ae4bc504549511951322f4a6a6a26aaf9d21f623ccd1250e22be8c8a9344c3,U a74 0x1d34786a075b40d04c6116c 15 0x578c71591f22b24a47c8ba125564bd0dd4d4be8120553ac7a9092261823bc8691f1c6bf871875b4e4a5d70c76ac610eb2261d644c5107e1ea44c604e09ab1da624acb722aee593269c3ae7a571282565292be3b8579f62264c511]
private def s546 := R7 [U a54 0xde440cd390f0 11 0x4d4a2a1244c14d5dcb18df3951b14526a8f829d690b929a59d450a74fcb1a1a1be2bcc397704c45f27e2ccdf51c4242bcd12828381848893a122214e51be03951c454a694a444cd29c2d2504cd107284a898ea58538d928a42429d4b0ad17ab487aa8257cc9,U a39 0x5e548284b04c0b8 9 0x1df2de15715c558abade658539d62ec5644c4849623a4669a616b61c21c2e4570eb1cd571415bcc3]
private def s547 := R7 [U a52 0x992b0c064d6a5099c5d160 13 0x55c438eb2c672c65cd39fb1636cce58f63461ec4846c9a36cce589616378c58db3396318b396324c59cb1b061ca4f460831aa232e548a792511a2a431a860bc97562cbdaae584ef0bdaae50d3575c5842f6ed9a30c953d570ef2a250d630c1a9e22d676bc27eb095918b55c24aa894359dc3,U a79 0x6d5e413584 8 0x38c6ac3ed1f1c65f86f8b326c17e6e9411e2658658b30a538cc709914d57c9f]
private def s548 := R7 [U a4 0x250c42f0ed 12 0xa691124a4e44449c92569c39cc99bb19c47ca78e723c51c739e606096223a3c94b19a628e155c1724b8991421622d48f08f04f0ee1fc578961de138330aedf8b795768c34eb18a68d11de3058b2ce19a3bdbb18b16c59c3b53d2f,U a50 0x685645e1142c0ec 8 0x12e1c23565d46098e25c4b18314d2be8389703047705ee39a731c870b98b52be182b5a0e0a1973564a765c5f]
private def s549 := R7 [U a87 0xd56c28088 12 0x14107e4a44c83749907ea785d85d8fa15f6ccc182fb360fc9494a30639a3a0f131437c7b8bb23460ce58304995c4af8bd4d4a1a1214632c58c2f9667a855cbf18e1832de598c737d13,U a73 0x3c585 9 0x27e3ac3984b0a612e30e69ca39be4d8b193f0bb9074756908b3f4a297e1c6538a587314f2e62364454b1112fc9b93638cc7]
private def s550 := R7 [U a80 0x6144d5b0a0 11 0x1cceb06b38c61cb393722c334688dd26c2a2668d11ba21e3446e9d638cb3022c4db0e59cbf37c1d4a88cd0ef38c7586e9666386e8b520e37ca305f8a392ea08dd1353c4cb,U a27 0x4c4e3 13 0x34a282c292a142528d554457caca7236261d694f40c3654ac9811592e260d631615ecafaa255d350c29355049ea1a0625a914ab7829d89102b395f544ab94745421629cc1b1622a2949ab025654d]
private def s551 := R7 [U a46 0x149480bc 13 0x2bc2ccdf1de1de1ded19730e51debd9560b337c728ed1ea4b87a8ed1de508b504d4e91fa5787e98e26a26c4246b15118a4d4b337cdd1512d216e8d8b4a262d286a8221244c48489a0e31c779e21ea26a63865cb30d66f8ef52c3bcfb,U a3 0x26c9d2e8d7340da3791f 11 0x12116329a48458cb09572bb049ef13c6a428cbfaf22fe3bc97a92c38ae9251f612261d04af23485f94b20c27eb187131e5351f]
private def s552 := R7 [U a61 0x3a8ec3f0c03e0e4 12 0xa715e51428ea094f44c29ccd0a71a25048484a4fd28a304669093541d414571141534494a094f212af9b27a81b53ee4099f236599313345ac5d9ba172689da29a5a43b50719a06b1024d9aa364f1,U a13 0x4c4f443cf23212a 11 0xb4872a962aea38bc8ed2ea3954d26a62865c535a53147e9350d9aae5b9b21fa4444c9ba0e53146e9c21812d25a85b9b2484c9]
private def s553 := R8 [U a87 0x1b467035131845b089 15 0x31e2e2282af9950ef684c794a0e250c778a88af91a50c7794a0cb16a44c711ca2e477902ac83bdbf3ba6845c8f521244c4248982a2264245c90221244c0310f22618e2cc658e22347e8ef295350f506f91a849131bc3bd47,U a71 0x9b2f835131b56116c 13 0x12118a52c6e90f26e137594ba97955c5fcbc9752ee5ed590cb2b2262abae61d644c5cac22862427d8dd21e52c9b8ba9772f25ed590dd26eab8899590df1baabae62262e56169c504c390f26e52c3bd5914b1130a43699f5844dd571a921e494ac9572c2b9b962263d54d]
private def s554 := R7 [U a45 0x1736a089268ac5814e 15 0x11a3ec5b5db0fb83c1f6fa9db0ec3ec6acb1c5283ced8de1675146687dada519c13f423e1fca314b1963b83bb822263f5ab0a29fa2ea52551312b48b937c1495a47d9413f4c488a925544515353a41f6a29610e611a28c7d93a1811769a98932e9b85d9612ae5646894931ceb0e089ab566e8eb3d421a688d53c4494ef,U a34 0x22568260b82a158 10 0x1ba345bb32607621a2e4b0b4e15968ca7ade1ca559962e61a2c4875ada3f485a5e1da3a472ad60d15b4374fd16f34cf3]
private def s555 := R7 [U a50 0x320b842168561655e1142c0ec 10 0x14c37c670cd09c37c6489e0ce13c4582e1ea334570430a61162b8270632f627bae17b17a4a45f9b32e4314e10dc0f637c1b88b6cc3190e0a510e988539ea2fe24a538bf2e497,U a35 0x2a531 11 0x1726685bc9d21a6582a28e90929e689e62e6156584868ce0dc58ca594127ab78434ed14f3cc2acfd59c5bc798f91fabb88696155cdd1091ba3e4d9]
private def s556 := R7 [U a63 0x7944d1f184 14 0x1672c609b37c7b8eb1c6b48689131de38d3721e2ce7d86890924a4dc7d90f144424928b7963504494779f64dc878748eb1c64dc7d90f6e4870fd21a1c69b8fb21e0e34dc87b721f6e593214359cb096309f88b14626cdf1d638d6921e3ec38d374a4236168992520eb72c568d92362362b82f5bc3a44188b1fc8f8658b338d5f,U a8 0xf23b0ee398e256508 9 0x9a8ad16e4957d0b72729484d4c115a2dd6f1210b72925d8a58c30ee25c5b98212e19ca30d32322342b8b7334d5]
private def s557 := R7 [U a43 0x2fc9a2b12a 15 0x17e31c778ab93713743c3947d8dd29c778c704395726e5f87d8ed1ba538ef18e0a84dcbf14e3bc63882c584789718e1ba1cae686eb16538ef1b423c24cd58bb93760c55c9bade5f8878fb1da374a718e3bd751370fb29c32cef21e62822454939394758e92bc51d07,U a10 0x13f499163d8ee 11 0x11d16a6086c8d13cc25e4e46597a2825a90d0c1334f11bb1bb16c17873ac6484eb0b52727082a25e8cd4c4ef]
private def s558 := R7 [U a30 0x1716b0ed 13 0x3363ee23c2f4bf69cc384d82f0d12fc2e4608eee3821c831962fd6700d85705ed18dfb2666c9aaae17e24a178570fea587e85d4648c30ee7e8cd1e2b18b68b69fa3747693554484969504334c89690d1186a88b3ab257d3d,U a53 0x544ca584c037942 11 0x77ad26043169c9811b331650d690c5a7226a4e56369c970af11b0cb21a3b475bce69c9710ebb8b598522a5a475852583346e38b1b4e17b46d7731c5a4db89cb565ed67]
private def s559 := R7 [U a40 0x5a148560a8260fd 10 0xbb1820a952cb58759e73fea79262bc2bc598f61ba384ab02bd4f46c53cab34e2965256f1dc2d2c18a59412a24f55f057b1660d4f0a8b6e67d6b2e60b50ef334548af52c52cb4ae65ac2bd4f5dc87,U a46 0x6b46d251985c148480bc 8 0x14f2965cc44c770770ef21d770af0ee21d6708f1095441c423a6a1a27e89b1de6386282bcbf11543d630875cc16ab190957d07]
private def s560 := R8 [U a69 0x701a8641784ad60 15 0xdf1de2ae758e30ef1c6d6889b8a4445cc525572ce1d626c89b8a13152c59d43292dc858543296525ad5f465cb385789b1d644dc514b2ce32e59d7d222d68a58868fd594494bd1612cee2ba2b88d19cd143495591ab1ab7746adc52b222624a24af4b72b28b38db9677a4acb5aa68899630b793e2f5d10ef1857a45e89f21c5cd1d11371458c58cb3bde2c659dd10ef21dad1132c6262408bd14b29255def0a18ef7a44f8bd21c5245244513e8e8ab9671672ae528a5a3a2ae43b8a2ce58c55cbd1632cef78b395729455c8777458cb38b19677bc5251d0ef21dad5f41144fcbd1022e659dad0811252f444c408bd59459dad714734bc9a35f55917b16765c5ecb996771458cb3b5a2ce32e68c52ca51a321c59d5971465dad5f571167535fb,U a80 0x5854e2f8346d59c131845b0a1 10 0x2ec7186911f15c32c810bb35665c8f8e30fc41c639370c71a456410863962504450cb18e4087191f15c2d063a0f3a65d9ab32e47c7190e32e38c75]
private def s561 := R7 [U a3 0x29c9c2c13d2e91e 13 0x18a544d51a2374728cb9b32f65443f8a926a0a312e6a8f11ba6299e1aa3c424a504832fc539ce0748aa18d3511a2a439c6e98a5d824a9f9aa2de6885588b1462ec2fce51e6678838a7364b70b70fb2fc5e88399e324ef,U a65 0x3b4c83e0fc390f0 11 0x13513e28e21c4fa0e43c1728397728e09b0d62b92e38638666ca5a8e5dc6f2be43caf065d4b51cb39be0e943cbb]
private def s562 := R7 [U a70 0x5d564 11 0x1da3746c90721e1d25787a8a28cd1a2768848cd3c46c8989d2638578aba2667c4384c5c70fd222cf9135c41321d49b16f0ea5c5130cf9134d48769c2f64d54523a4c42ca53a26a688491d226af9be0a2b8e4d99f15e7d87482b94732c23ae39be2ecef,U a23 0x791a0582214942138 12 0x5745a94107b474504f511d177564c32761423863f4c553c32c30d4b09e1acd3065986354859ca27a708eb]
private def s563 := R8 [U a47 0x521d985659602f94e 12 0xb715143c778664a92f25248499a1823ac839a23a43c4cb1be2a22269a89b37432c584b194724a37c970cb35e684c114b1f63c425d0f3ac1e2668cb4c428ce09ab27a2c251ca793521a5391f1132fc879ba19a504a494741c63,U a71 0x1ac8807434131b46116c 15 0x425450ef5b4928a298524a5b45b5a11612aeee88a22a3d492afa17250c8f9071de764c09971fa44d351752da10924afd8b09d7222ee8a4b422da494525a13ba228b49d73425642d6b43f4899dd0ae6843f4b15f41fa44dfb1622c2eea6a288495592da24ab489aac255cbd03985f33455ceb15e44d4d16d16d684588b8941774d688d1154d441c6385a11105ae29ad1154d4511ab5355f]
private def s564 := R8 [U a40 0x3ccad2616053110300fc 14 0x53cb59a331658c59c53cb7b4660c14e09ad658deb1592e22e4b79637fc5acb796770c11e0988dba67cdaf16b03a124929512ce30658c58dff16375c59dc30cc59cb09a33062b2b1c2628e2a47793574d9116f084b86a38bc9672dec198b1f35ac31d635a419ab59832f658c51c28ee99f34264084b107295ff17b3a684cf9b5e1bb1c47a94d70d411672de1256945c97929ab49390c758d73,U a4 0x254c42f0ed 10 0x1c25c8c51a2418528b70950f2334b90cd2842d4d123c16a2dcc50790ba484b91dc65ce784f84732ea794723e5382dd5f28e53cef]
private def s565 := R7 [U a38 0xfd3d0d42e4b0 11 0x15757c2829293d1fab792f3342de4bccd172648276618fe2aeaf84ecd51f22c62d46895730d6f1774bce510d29a23c568b90bd3145bc7c8bd33453429a3f95757c4543f48a8fe57d6f12526a5352f324eb0668fe1bc13c58c7f2aeaf89e89aaa24e4aba5e1512ba58d3d5bce1,U a47 0x2fd4e 11 0x849132fc8f8aca1e3bc50492921262668af8839e2658495771d641cd1052cb53a4c701484928c9e8a8ab22a2315091123a4dd]
private def s566 := R7 [U a27 0x5955a3b0e2 12 0x5a8fb2f4648d512f1512be438978f62aced0d112621cf11b23742be5bc4d52f3c44bced16f08f0b517a3fabe2ae979d26184d4f10af95a3545e90d24a74857d752ba4d44e44e44b7044359535676a1217a3246183d8c304d90e1eccd1a2768579e2364b9,U a6 0x20498 10 0x2968885ca724944ec908bd32ee788888aa7249617085c2bb4eb19674bc1e261963276ab8ab92f41c4ed47]
private def s567 := R7 [U a51 0x1844c09179221502c0ec 10 0x676dc7b99f1b706773ccf83d9eea283dd4329a908b59472be8d84f8831562bee38558b329c5fade21216a3e46e91b1c6498599060e32dc498f63362dcbd86329d57,U a21 0x1991650c5c15c48148 8 0x26e4fc454b29692d6a48b5aa238608f18a689254fc3ec758c36dd5f05593713c1980e6669aa1d68889e9c2c189f89ba9227ea09516ed63]
private def s568 := R7 [U a49 0x594b0424f856148 12 0x1960330c6f187b1a72e6d98d39264586398b11e0bd1722fc6386e2863349090ed38c1ade5fca705d4c0b4e5fc9316632ddb11191632c11e3dc2608f6cc3545f80f10f0992672da3,U a12 0x1a9631703cc3c1612b 12 0x848cd19f38e6cc4949a99f0fb26a41dc7366848928f5212564cd2624388493119ab18df8690f52c4739413ac1de658728b530455c7794639e6dc3150f41cc3]
private def s569 := R7 [U a12 0x715e06a1706303d1612b 12 0x39c3d4708cd16729657db321c26a334870e119a25b3e14159caf94719b2d6ed85fcbd93926aab9477bc28e458870e51c23bca30e725d9f16712517f35ea693555ca3b666181ceab95f22c16c259a612e618538c7a0e43c9f94728d3b14b2f657ceb,U a30 0x614bc6b10c5c0e33c8ea3d0ec 10 0xef858c6f41c3b8a689c951505671072a2534a58a4ad6156b39730bc2e64d8cb156218545670b95dca7]
private def s570 := R7 [U a54 0x3e4fc380cc390f0 15 0x365372823742d46c8a932414a0fb87a6a438ad62956916b5ccdd053ca54548d9294dc5348490716b47d4117f2d2a598e0a79061ac53853b0e2b22f47c93129a29d733744248fa821632e68a91b4dcbb14d2d20b346c8491f504b7,U a77 0x394cc3c0fc 11 0xa18cd1462cc4789f10f1370b90f50a456a1e608d11ba5382945c8cd23a484869e20a95f4a09373742867a8b919a8798e0b3304df]
private def s571 := R7 [U a40 0x2b49853510300fc 18 0x9e1fc578708ce0a12f22f86b11e3bc3c46a8cd182484949733462fe32eb9bb635f0186c8b367cbb88e1ca3bc771af17f2e6ed8cbc2e1e246c8a9215dc6751c5cc5987706b0f61fcef31c3c45c91f1b20ce0dccd18231ca7,U a74 0x1d06d0485f1603c09c6156c 11 0x6387b9963ec38c6f8b69511fafd85b1f6518579761462ec7d87d9291a24848d9c65385f91614e20e14c258bb2bc3aca30bf22deb]
private def s572 := R7 [U a16 0x314b0 12 0x22c61c9c96a25c4e98a28e698ad9ab28e15b59c55d471fc2d44b89d14734c2c4d123d7f17717f51cef19f2b24849ea1e0a72b6ab8ab9ab30eb48b3aba16b3a4acaa2a78728479d31fc67d5b35629cbf,U a83 0x42cfd 10 0x47c2f83700dade47ca39366cc438515691572944b8c13dc5149a9d20b2a8a46cabaee1412728693529417c2ac2f84b5dcd98872cce5]
private def s573 := R7 [U a53 0x3bd75580c037942 14 0x11b10a1763c8594b18c547489952a281f434a263d45caea0b18b611c41a8a6681321b5cd23a5d4c58e599b306198658b311c2cce19060f672ccd98325d451132ae5bd471614fd09,U a39 0x2a578520b14c0b8 9 0xcd0d31e61963cdbf15c60cd98688eb75c3ec6e8d11d6f790e1a61a6f7869b7e3783ac34cf30eb1963cdbf15c2c4358a314b6fc6f0eb0f381c52e1f21d8703c4cb14f3cc3cdbf15c32c79879b7e27e5bdef1bdb7]
private def s574 := R7 [U a33 0xc539cfa3b8f43f8ec 10 0x5691155c978a796323c518b70ab22217719cad14f09b58c8f15128c5b8b18aeb66366698aea322c69a85cd653326cd511adbf17b3762c64789a8b527a26ca313b2c653d571bf2be5bab616e5d4888a893b165564a7aae1574d46997b5fc564bb9634bd6f,U a12 0x21d09290f4308cc3cd2a 15 0x26a2c45e8c51352bc57ccc9611972beef8bd8b5959296bf98f32e57d8b08490e2bdc304f1161fda719b2822c56f2cc15e58d6f0ae69c8303f8912bcd310927669c93]
private def s575 := R7 [U a13 0x4c0f443cf23212a 15 0x1923656729e51c2c45faae27a52c1b25a4a895d2fc5d4ae9622eaa592153c29a628dd1b211e5face26a385570a8986a39fa2965a4574b494b53c535570c92d255d474442fc8785faae51cb7,U a12 0x11f2c0cd3cd2a 12 0x19725c2a485ace2964fd5712f27e5389fa8e2622ccf50a708d1eaab9473741192961b9a310a27c8704714e588b395728c9097a1574d4ed]
private def s576 := R7 [U a48 0xef774a8540fc 14 0x6c1d8eb62c29ab68a49ff57cabba650cb18dd9ab2c65ede31a70eb6ecd58afb2f0989a9632f7159260871dc31d070be2fc12cb31d632db310723613e59846cb30cc0db9616612c0d8930b30b312c0d8bc99731a49ada16632d5f14755d9b,U a49 0x89590b0424f856148 8 0x19b0b9116af8848e5182c197310f0675ccc1b663662e6518930b924259b161660b366cf1b165cddb]
private def s577 := R8 [U a25 0x5e538260d5 10 0x79cd382b5fc0fc15ad60e92ac4d89f3cc298c996b0ab3cc8717f07710e79a8e0de262474ab14724c1563b88730d07,U a69 0x7c5a82fd4e4a960 16 0x125163814368f55445b5412c22a25845ecc2bf626253dd71313b4544989252c22424c5fb13129eeb8ed6241b248498bd214f65cc0bf622653dd76b4296a79137146bc8997b131715bf59430a5b45d4c2bae1d1594b6bd2a08a796d495710a791350441cb3a6248453c84a4abe85387f0869962ec9709b9d65786c90f1de63ab22c61f6a18d596f4fca79371ab52d77]
private def s578 := R8 [U a45 0x6a0525c888268ac5814e 15 0x5a4212e09ab0fd5a45cac626e11b314578f159c59cbb93758c5a5615144d4748df39e604658db98758c302585875bc60537092a821ea3a46092108a332c7aca6256754405e24c8f92e2f63448d8b91363bcc707e9ba3c47794ea588a951078a8a4c4d0941312b48a8ace28a4d56151c13663831c2f28e47c970ef29d4f16522628a8f8638b546d49,U a24 0x5257926108 7 0x30dfb0a5b0e4fcab03f89f0dc0ec4fcab21ddf0a58fe2b82b88c91521c326438a32963f88a9191dd6f]
private def s579 := R7 [U a32 0xee378ea368e6 12 0xc1474495092623342649289a96a28226e504a4aba1222d4aba6a2a292a1212118234d0915d2925dcaf172ac82452516a66857c9116a5ecb49572a29d9aa2a22e46693b03155d2b22cea8a964eca49414742745a9aa534d1,U a8 0x1d1201585c109 10 0x60ce198d2f628c908c68949615ec90abe2c64858f23e2ce30c9d9631d73ee47cb398f07d9f]
private def s580 := R7 [U a40 0x149560a8260fd 10 0x2de13c2d6db9971fc758278478fe3b82cccd10d364444a9182338da8631b50c6dd8da8e89e7604318e236a26ac08635e43047688f0bca686e0b133446ca911b2d487,U a53 0x5d56037cca2b09830143 9 0x1830c71ec4fc6c9632ec4448d996197286b59832cc316868c71aa46c3307f18932e548ac947384bd93516c21a5ec8d11f226434e126a50c83]
private def s581 := R7 [U a53 0xac670983016b5d16037d42 11 0x5486f8d1544344848b5384434164d588d0c6a8855c639be29e7b8f931437e29d0913d28a4356b0b513ea79c214aa18538a19be2266884f4e11ca848c58abbae2622b4a390a1c69089f53c28aa383e98e55c83ad6e1828d4f37e1f238d6b15118a50cdf6bc83,U a80 0x5b4a1 11 0xc70c720e5f831cb51072fd41113173654c18751872e64c8638e32f431c83abe6e86586698e15131ce33c438c6f8bb98e878fb]
private def s582 := R8 [U a74 0x6d4485f1603c09c6156c 14 0xf21646c86c87e0b43a890a522f43d41f82d0ea2c24c8bd1ab2fe0ea5345ead23ec71544102a68228ea2f42643a8bd5440fc1687517a4a56d2a41d63ecaf17e29c7b85f9be6283a94d15231422a47c6e91d17a2ed632340aa23462ac65cdc10758c71c61da1b176d597f1f69a851ceb1f637cfd,U a9 0x159265483a0b8 10 0xc30fb1674ec32c7d99f346a787627653c618ae10b0ee32c5f8fb53c1ac5f8fb4ec1dc5f8fb30dc3059cf558c10632cf506b196788e51f6a785f8fb30da7]
private def s583 := R7 [U a3 0x37d1f 12 0x119324c71a639c3c4638d508faa24543c55727e4c8ab8d522d6b0c70c71cec38b08ab18e3c59529c31c6a8a493d61c5dcd58a76545249d93f27ab596a0c7324738cf0cf354fb10715135541,U a39 0x1795a1482c4a84c4b8 10 0x3ac658f30cb1e642ddf23e242a7853ce51c22162acb79961867d8f30572de758ee10b0e62acb79863cc758ce0fd3cc728d10573ac97]
private def s584 := R7 [U a45 0x1274594f 12 0x59c9b8931ab1ac31c7f14e28a15a335697643563f8a707f135c31d335617e3d46b0c71fc41d8314e528668c11211515147914529426b5a1aa3a4758d92ec2a43d4f10f1274d1,U a51 0x1b5631a077178225502c0ec 8 0x51cd799706e8f142447ce159c1115a54715159d831452d22d2d591b1674fd730acb2e59d5f]
private def s585 := R7 [U a86 0x581441cc8e3f89c318f0 11 0xe31ea2b2308b79631631dc5646170417ebd84732ebf93d1f615e3b612ef78bf8fb53c5bc7bb161822ec8fac6bd8564af16b62ca78848f581c2bca7bd6316bd88e15e62ca7b2e26e43c3c4878c229e3b8374610eeeb8fb73d51,U a43 0x197221722f89a2b12a 11 0x1131d6a894713953ca489c949097142a0841c27c4761c58c971512fcb99ba14e3bcfb157159272be8ab8a88ed2756f0df1492a24e8735843b48f1393550f06eaa255c3754f0ed44c41d594dc63]
private def s586 := R7 [U a51 0x600e18d68178221502c0ec 9 0x116b797316f15f65c5bcb99ee5b89a83f96e126182458c896633811e1280b714c88aeab84fcab0fe24c624569732dc19c470b999a2bace2120df22d572e64fc97,U a45 0x6a489268ac5814e 13 0x1150a720e2922386fb6628af59970b914121e6f8f51f64d8374df1d63fada22a494454928561a311c3c42b7ac3c5b332e2923c4839361463f8518e2a88a2852d15242495511071d6a09493f418e758759e237ca91452c6544ef]
private def s587 := R7 [U a37 0x2c4f5 13 0x172298731260e624c2b0960be1dcab13629a26a698c9109334e10a493b5747c94b2a22a2634cf8da12a2c4668608da0dd69024cc51823c84f12a2c49114b2ba5a84d8d32a2909aa1412ac4e8d50cd3c4dd,U a27 0x5915a3b0e2 14 0x8aa922baa08282524d524a4349a9e226a79817162cd9aa25246cd574d4e905c98676c2e4648a48a4bde85cc33b6ca99f2ee62c17e2c4d51ba3355d21a2ae1b3544ab9d234d353b509]
private def s588 := R7 [U a65 0xc93e0fc390f0 15 0x21243c8a91106b20e1dc59abe04a8d61dceb1be5483446e8e917235823a0e15e538749667e86e8838773ac6f8239d29a8c0929083b7e14f3ac6e8e91be1257d0d103e37c578ea3346b47e9811a2a8a961072eeaf97311c41cc98490df1d4336a39b720ea892e29a2f47a8f14dc9b,U a58 0x356119d1316c2247c 9 0x5c9be10d0e6718688f7172418a331c33461c2986a8363acc720e598324e30a30b79922d4cd1a26f94e0bd14e41cdd107324cb]
private def s589 := R7 [U a53 0x674983016b5d16037d42 11 0x6f86c91f14718e6f859cbb90e538709a2ca89c94521a4f56b0df0b30f632ce11ca8485ecdf1133443850916c37c5385e9950bd7dd090a76c4316b39572dedf8a293d21ab590624229c29d6b1133443dc72a1237cab,U a71 0x153581506156c 9 0x898758b6981424302b096947498a962124848a89896d1c3302b0b661415a4b696171c38d1351c44c61d651875b462c8dad29f8c393715e3d611c2e4c093673dc708728e31ceb22662d6f]
private def s590 := R7 [U a21 0xc50c5c55c48148 12 0x3cd5d129232b49210e11251869a9315444844749aaa2316306e3862d835dc7ada75753b02842cb165e47d8e95442d488887306b185d43e8a162c988fb5743a5615045745a5592a22a2504e92620bf4ecb18eb3ed3d,U a82 0x11f450ad358b8 12 0x5456937465cc38cb98721c4b8bd87f31c2cd4752c29e638972ceaf9be15e14e6e8bf38c2a26f8e33ec3ecef]
private def s591 := R7 [U a25 0x1e10826088310d4 11 0x978f3146c393f0fe27c4ec8f0f30fe27c3446291e2b8628c10fe27c4788e28e15c28cf50c517a2d4e12762c61aa7a8e10e14ec8f0d91923f87a93b27d37,U a87 0x6149a5392a1356c28488 11 0x21229223aa5ad213f514a5aca0cd0f20ddad38623c89ac213f6cce398b544454b09652daa7852ca3ad25946b4479135846ccc5aa253c5dc8994f5c43f]
private def s592 := R7 [U a76 0xe53b0f0 11 0x14623c3349f13721e3ec0a41f91b1436d49899a3746894e0da8ad44c8e9313046e87e96d15f0fc40931334bf12107ea364349096a0e21fc9a97e1213d48e9ba1351527a8b905536a204cd43cc7,U a80 0xd59d6104c5b0a0 11 0x21a1de399c60e357cf58ef20c4583343988338c6f94e28c17e719660e620c7585c96628cc7071abe2345ccf59972be9a863a863bccb]
private def s593 := R7 [U a39 0x524b14c0b8 13 0x67354c988f09f951564a78f50b119a6982f6ac8f519aae95127e6e8a89c2798438cd1460d53345a4b118733e52c871462b83f4e123c384ab32c3f46e8e10b522a424ac8f9182504f530c32c798a68f370c32c7e8f315ceb,U a8 0x224ef398e256508 10 0x14902b0c66cc18cd9b12272cb952197366548cb9b323424c658a318d5105995223431abe16f4bc18d754d41ac5d91124a4e4d3]
private def s594 := R7 [U a30 0x3ccea3d0ec 13 0x4c44d486a124742625c8c9212524cd03f8fd07705e11c9b051a6a5390730c42459c9ea3a7689c9092f4dd12526a18619a4d9072f48584d8ad324d908e9da109494c31926882849b19a26aac90915f17911e285511fa11e28535474d5,U a8 0x1a5d0201585c109 9 0x6ac6aca5b7e1224859716315b2c6eb8adb2e7dd8f23e4bc31e1b8c59b321c5ecb596730c1213c4708ed57c8f8bf58de7]
private def s595 := R7 [U a35 0x26578560b82a131 9 0x1d62ecbd862cc9aa24854f0649d236430ce508b18675ac63a62c25c4b1b061fa1acc187f6ad4b1635cc32c688649d23645344988705058b2e68f9867286486310e30ceb1f73cd67,U a20 0xe3368d4 16 0x15e3ac27a5a95629a07b2bc75a962a2c192f3141792ee5ccb591f1ea2c64f52f4544bcac93d4e4564a593d5749d09ca2a5788a952618c904a4b7146a6861a0e4bccd]
private def s596 := R7 [U a8 0x892e0a86656856108 11 0xa5a5e2968f852d2f14b47c3711f16b4bc3bc3cd1f7fc671112d632c7983b52519644479a9e1822ec7690b2a297ade31669c19664d252724bc799e229e58d0d14b4a41e6a79a35bd3f,U a70 0x1a55d164 11 0xd79061164b84b8d786f12e6eafa10625d410a78c71d63bd7b31e1c6bb82a2b892937c63ade9b82a26fade55cfb0ef23e32e5bc4dc9f1966f8af1ab23e1b2b798e38d5f]
private def s597 := R8 [U a43 0x9b2b12a 15 0x838b092527a4e5570e50e92ce41cc397d37420e6ea8243d510e51d237c77a96097182be8bd21a52ca08fb0bf0a728ed187e8a227cdd53c2a26e92527a45486ab214b37c19514a4d443d995d4be9493f4dd1d2988544df1d23951307e8e552c4d48a8e543c7d8b08c7374eb,U a58 0x334ec381113f07d 12 0xb12f23445e4416841e4589322528388989b524a70948948f23345882854521acb94e12910c53a0e57829c3bace1ca2f45c94b136ab91e09d2f25aca713222a434d10cd504c7]
private def s598 := R7 [U a44 0x3b4d6398ea380f0 12 0x58cb295728a20e304ed14b29a928839ea0fb14957d1f16341c929fa022cb7182648b52cc3f4a118a0fe47cbf3342de178430fe29a5151f28e65865ca908d0feb68768f557c12e2fd070f621e47899314d1,U a18 0xcb348de350c82c4ba31151 11 0x3ccb390e07e5ac7997e1e65892f0f11822a22485d95d2b6544fd5a4304434609371aa7e9691b41161ec8594e25e568ca8f3314504b195b2164dc889365a8438b143c29add97f2d61653f44ca5e2fe4bcb59aa30521]
private def s599 := R7 [U a39 0x350cc3f0f43b0a8280b04c0b8 15 0x4e4304748ab94b27228cf52c614684a5209a9314a4fd1823a4b90fd2748687e88494614d28ced1ca1462d4e935464828c589ca146769a217656c8e8c91f214c3d8848e51ea3e4a316155cd9,U a39 0x1995e148284b04c0b8 9 0x5194b30c798eb0c30b30cc278618f328c1a62bb762be2f494a96ab828cc31d629e3ac571561ccc592e1e63ec29e658f33b432ce90bd19a2ec32cc33ac87]
private def s600 := R7 [U a50 0x18088681645e1142c0ec 10 0x5f8458ae1160d62fcab1668385f86755c364238b79732bee385faae41cb70ab13e3ae59c8331c2e47a92e14e2fc2fc3332674c3d48b0ab94e31ce30cd2ec37,U a58 0x1cd611b41356c2207c 11 0x2646a8c915210928487962418e98e31f32e6418732bc31c718df28c0a5314649be4d8314689be0c95bca398e38cb30dd21e324cb]
private def s601 := R7 [U a46 0x1b41c5c548480bc 12 0x5b411a9a8c51fa5b4124544b68fa394b388f038a094b1514ddcf07aa6e5dc2d46891359c6382b2579e23d474a0ebd88393710718c1dc9b90718ee7b761e20ec9ef1e4319134dcdf1372fc3a47ea0e4d8fb,U a12 0x1c56a18c5c0833c83c1612b 13 0xbecf89a870ada654ac8848e119a3d59f0f5262e38cb873ace52cafb66438669211c23bc73832ce54c4ac89c9213d43b4688fb24a39470a12618708e51e639caf15d2d24844d4928bc97b31272aae1ca9fa762f657ceb]
private def s602 := R7 [U a49 0xb03b149 15 0x19708ab8677d731b75ecc1865ca90f11ca6286f91f08e41c639c21be4448e9152ae535350839151f655c4556f2fe1a22e45e97f2a43fada16160c22d6f2ae70872af622a55ca6a6a2fb3e2d25844d4d79975cc26acb99b55c36628acb8689072423c4639155a4b0b0605985611deb0feb7b3e76c87,U a79 0xd59d13184 9 0x14d3961be32cf50c716f32c778df4244a4ca841cc757d1d0bf1de38c6fa620e36cc47d7b065ade47c71abe1fceb0cb1be38d13]
private def s603 := R7 [U a50 0x18d77089681645e1142c0ec 12 0x6bcaf8c70a704a4b71ba53bde17a6cc1782cdb329c5fb8e1ea385af55c3661fd5730657da702cdbf0b3176fb8c1b8eb79ab3268382e45ea0e31c41c63ad61ba6cd5727edb82ec6a8c75b42e498aa20c611cd99c257d67,U a7 0x4f550 9 0x19a27a5a8a91a62ae41ca69da29a27a839e20c116eab94d20e7a8b29891aa2c4f3079ade4fcef]
private def s604 := R7 [U a24 0x109 16 0x5ccad8c30d93844a4cd23a28e5245bd7f6bc30c708e69af1864747093623a384830b99af3d45644e4f57341462c490b9a6456d2e438826c43b3e6cc4a49caee58c5c8c30a91b2708bea3a3e8568771061567091d14730c475e4384b191d2843c4b196b14b2a2b79474c414627d7718658cc5,U a8 0x1595c109 9 0x1aa1393d492828cc32769a94d3c433e5f8cf99a1521529c94d2a2b39753b43d4948b92c2354e102f84b67cb18589e2354e5]
private def s605 := R7 [U a35 0x1792e130 10 0x30a5b43559f1d2644ac89884d5910d567d571155653903989d58430c4e46712e176ab9aa2ac57455d634a5490ab16f2ba2e2aba6a1572e42e440ade2ad3153c16b3cd5d2725a541,U a57 0xb737938440fc 10 0x29e454a28fd0470920cc3bccd0be22d730df1eb28a28e564a799a20e20c759426388e9c6a587693d1fa1ea8f90922641d410870719d61722ec9ea2a1c65298e41d5f]
private def s606 := R7 [U a3 0x350d6340da3791f 9 0x1210f324a2757d07d15e15e26c8f13a35e73c5a52f1cd61048885152a89212e451c978978bf3041ec5d97a25e7898e062932978b70f1304c9,U a3 0x1d4a62c09c2e8d7340da3791f 9 0x11e628ef0c92b4d30928fb314698ef31c5a4a089a8ef3ec2444b89d22c9297e39c0deae88b24a504b7]
private def s607 := R8 [U a74 0x5392a2f960071b40d04c6116c 16 0x1ba123d437c5993644c55ceb0f52623ac8987a8eb2261ea3ac8985b0683dd512d255cb394a1d61dc434748e31a2e09ab1f62ce5857d16175c5853574415e26dc70af67c59d8b2263ad590a316638d7717d1aa6fc47ddd0452fa355a107baa25a4ab9672944c47a8eb2263483dd512c21d6ab96774455cb3aee2da435591445dc41d8b17367c759130fd71,U a33 0x6b4a82f0ed 9 0xe9494768e519a3746c90382710e16e1781b17f1e621ade0c91f25188f0ed1ba334f30de15f3246693921c6b]
private def s608 := R7 [U a15 0xdb328d2378c8 10 0x12515a3cc1e64a9212f45c8c1097a6e3c44450d1725d84c9111826184fc2e84f4f49084da5e5b826a4e8735843a63f9ab0b729c5da6e1572b4888ab96e868609112e4bf,U a75 0x444fc 9 0x11313d24a484e584d8a3166b999a18a354608a6850d63226e58a69835cccd37c3d45c8cd31c55c60cc51822527289492524227a535cb334eb]
private def s609 := R7 [U a82 0x1dc2e191612692a2f8ac358b8 13 0xb938c3f96f16f12517222868c2708b0383f96f72c40bc617219641c5c896d98658c760c32d6b08108a4d444dcb0eb23a44d8313509660d9b2d6378b78e30e36ccc18718718210d3099832d62d613c0e18ee59351ec38ccd8718f65ac9f,U a73 0x3fc9c3c185 11 0xed1d21666e97e129097514bf06697e5d82d5c905ab9278c4322651caf3ac076a9a5449094929c8b1d632e11ca337c53cf58b387317629659b661be43c8d90d57cc7]
private def s610 := R7 [U a53 0x210ac26174580c037942 13 0x4755108eaa25ec70a9e2d6a38708ef534a489891f21a14d29212d9f0e11c63bc870e344c47ceb7ac434515256441de848869be5ac3bd2528451daf0e31a21de3048a84f9be17a4fc628ef29c68af228a5449fa125ac4252511d9b,U a25 0x264d5 11 0xaed38d599723ebf823e5c84a97a7a91d2764c4f314f0b91ea9b91f19c13d2f4649ea47498a0e0ab2e4608358952f48f]
private def s611 := R7 [U a21 0x48548 10 0x58d3f1d7306af861ade2c6978ac8b1a920cd574a49614fc584b78b7ad656c97a82bb85754929a544272bf97725eb18e7ad65bdc709c92f544a493f282cb8438c316f1cc5bc9f9461361c232c8719da7,U a53 0x584cb2b09830143 11 0x71c138872dcb38b18c296929aa898e41c3d4a692526a4345b0c725238c8d90d11c2a23648498e1c63ac4988b2dc5456720e0581023bd692c6668b4a1254483]
private def s612 := R7 [U a49 0x544f956148 11 0x36650dd71896dc72c2acf1afa15672d89143322614c09d73eeb8afe01b09628631c0d83320db30a926a50c9306e9970cc49956c585b45b58d07d1f637da132e8e8324ea9b956424d714557b0b1bce7dc22c558b0bce2e2585f76bc584fbafe1451cab28f165d83,U a63 0x1b57904d1f184 11 0x3961490b44cabe1d63ec778df4a41b23a4cb10632e458fe0eb1ea44c5cabe5049b8fb38c5343546c8e95cca08fb3dc3ec5048316632d1f]
private def s613 := R7 [U a82 0x2f191612692a2f8ac358b8 12 0x32c5988a1a30245244581c32de91021c61acb787f72c32c5c9071071720db6627e4f4a494f60c3967a5dd32a5f48ead60c76cc31d830af21e41c778c77a43ed0987294960cb58b693d42660cb5bd23065ac2781c2bc878ef20e31dcb0af18e408f617e31c93,U a82 0x1512e91e450ad358b8 8 0x4d4ef1be16b5a4bd97e31c26e59ca39c61962fcdf2bc1be8691526a9888692511521a494e310d24a74818cdf16726e5f81e569292539ca3eccd]
private def s614 := R8 [U a45 0x535c888268ac5814e 17 0x26e51ca48a4b125b49b07f0e2a884b90714e628a49fa26e7782ec688f15a48a8dd0cd1be53c779810bb45490aa221a9886e8d117e37c608cb524b0925131131524514a8931292dc8a4874a62be9da1691ba6289b1fa3bc3ec495375444849295152c52c9b8fb53ca4aca169242a296129216729ea29312925857d0b1a8a584a49dad089894f28e24aa894962583,U a85 0x3c4cc2f0e4 13 0x47cfb2824dc9b14620e14a4e4948bd1ea2425c91d3dc3ddbf0479ee10c2bb2e47cab09291d20ec181dc6b6acbf]
private def s615 := R8 [U a71 0x569d21a88807434131b46116c 13 0x1612ae0eb584ab9323023f49f9131312263789f91315c2aed08ed2054d0c720eaf84d8af15f3ac212398b79362bc5bceb60457c3ac3ac2115f1e43ac376042bc75a521ea3347589ae18759fa2de3dd3f0e32be89c561435444fd6129655c1c6a889fac252c4255714444c62d6f1135843ac30877222ab9321c63bca194b135584ab97a2c22c2be9414a43dc71a9a0e33d432c7da1220e7591357def,U a16 0x48d3e300b1 15 0x11e5fcb598a2a22d4b89631722c6dd97f2d66489b9ba08f73cdd8b19875fcb59aa29a172b59822fe28e4dcef21e5b8879774e42eea386fca759cf3]
private def s616 := R8 [U a53 0x38cc6511365d56037d42 9 0xa728c58cb319630623e3e56b2ec51c688889472d44e4ed14e198292ac9474245149c95727eb58ed07c15c4088496b35412c3d96b31c869061393445842cc64ab258d091452723169fad629cab,U a71 0x585506156c 15 0x16a3bc7d822ab69d61151bafd97d26a8e9091eac388fb2e0c526a4848fa3a4247a88f8ef5dc14972c5993f61cbbb2e3b83ad870df1d6cb92e0b496561c909760ae70ccb1de0f11d22e462b0e5fa0e06fb661cc6b0dd26a364748bf34641c6acb48b961cbb9362ec7198e2123d537]
private def s617 := R8 [U a68 0x5356465174 13 0x2be50cd18bbc260c129ebbba67cc614d59a70d1302cf821ec496d26a4d85ea86bf84d9430febb86fc6b0fe5bc8fabe63824abb95f31cef12905799f264b89295bc1d62983307ba9e3ae1307ba9e67dc30ef1a255c7b90f80d8f0c715eaf9be1d23dcb3,U a58 0x28cb6379103f07d 12 0xfa53428a84b36212e19af0b39be3bd732be0ef1ee6488999a2f441ccb504072a8a4349494e172839963bc32e5395737c7ba960ef3242bc5398a15e13629a538a33141ee578a694e28cc937d37]
private def s618 := R7 [U a53 0x595142b49830143 12 0x7a86c9721c6578cd0cd2de57c335b71751c77ac585af1895ccf71af2e657cc701b81bae6d394e17d5ccb0aee848778b7bd66bcb98335b72dc6397714e8d8b38a718e26a7ba1a2ce31d11,U a10 0xc3338ef 10 0x12509f09f10e31a6a36a14a1956513d10d5b4bd96a20e20ea593d25e9a8a5a4a46823450a6a294b2875a4a5484f4b51225ecef14b0eb4bcc5]
private def s619 := R7 [U a54 0x143531103e0fc380cc390f0 13 0xcd1ea5298514526a6e93120e53421ab191b212167514848c22c65bc4b70415c41c392521ea6fc1cae272c5b886a6a16f12c3081f564544b7a8eca8424668a943446c8490751428a7a4c938aa6ad22de212b19510bb1a25451b4f446c41c3e899212508839a23d4a3,U a12 0x425623c92a 10 0x1410cd1c21c22582a48b17e2ec5f67c4849e951282c587a8ef1c261830cb28b14f43d4768ef50408c4385f0de0dc53a96b1858ca894b28e4f4e51c23ccaf]
private def s620 := R7 [U a79 0x7359c13184 11 0x43c8f9d61d626d310e31967a832cd48ea284a8a1244c17c398718c7196a78688e51c637c659d614b1f6438911d6988a08a09873c49b85dabe52d090b314e38c659ea17e38c658df44c33,U a78 0xbd3b0e0390cc 12 0x87334a710d28a2e44dd0923a11153c8484350923a4c4871b33c660c9b374728d10e58aa10eb983e5572ce41c812626697e19a344ef]
private def s621 := R7 [U a51 0x179225502c0ec 11 0x7b8dd1353c416c278973bc2864d4dd0cd3b42b4688b93847897616a2443bc970ef2dc01c9f8b72ae538f633e1a22e56924255c42488a7e4184d4dd08121a2e4e11aa598708ab99a244e3,U a71 0x1516156c 12 0xfb26ea2892aa217f4dd1512123e4354b04558732e5dd4b2823ec544455ab29622ac3a6eb2861d5118152d61029c5110e2f54b2823ed6d17b0c752c8a872d875455f]
private def s622 := R7 [U a12 0x1c46a18c5c0833c83c1612b 13 0xcb86689089f6fc52c90b1218acd90b1ceab8768e11ceb38ab97b2ce5cd470cd2c64ec75a7e16227cdf90b57c0be2c4a090b2dc4fc8f8ef29c504698f31c23bd070f51caa38799ce19a3ec5d8a58384872c64ed3f21eb38698e11e63bd070f51caa38e707ddf,U a49 0x165540f956148 14 0x28a1de1de5089a9e22ad250dd1a28a91b17f24a8eb7e047b4e5fc931a72ac2accb76c13584c18e46c7c89769cdf9af6cc7b0668b91b3098d7b664981ee1332c36e77956d18df]
private def s623 := R7 [U a46 0x1d5c548480bc 13 0x3a50722a1be31c5d11520e2582347e902d088389b05d10226c38abe0fb2344dada20e455515643425dcb322a2926e9071071ba308a49092f24e872912365350df17e0b52fd0718e768344b88c187dae23a816abe21cb318241c43c748e5454b7,U a87 0x1b567035131845b089 15 0x3d4a18848f50898f52944086f57c9a859a863881cb564a092957ca89432943d46f26a51c8d0b311c37c638810de2269a9473f42fcef]
private def s624 := R7 [U a80 0x1e4671b4135845b0a1 13 0x889ad1ad5dcb298928223423c7e93f226dc8879073720cc46b2a18e32c7185bc8f8dd1c65f87598e32c870bf1f646c788c719638c3f57c18a304df17e38c374c71964c838c65abe18e32d572c25b5290e328e47d4d,U a26 0xee378da3a8ec3d0e2 11 0x1bc304871563242b45e9861a63f45255d05093257c28cb096b25e558bd4d42ba4c87549461cae9632d255d4d354494294849aa0cd4943f4d530cd1]
private def s625 := R7 [U a13 0x131521583252a 13 0x5989b09b0bc26c430d3995264a68f30a095158cb38a8a9e2d2a5b0617e1dea78c3a9659dd309aac65aca5bce4983745c83b4ef53ca5926d58426b1b7e05ba82545632ce52dd31512965cdab1fc17eb196b0c359c39e5f89b53cbb,U a47 0x22184659602f94e 13 0x26ebb93129c5f91f1de13729c778bf21e41ccd0bf23e17ebb8c11d624a47d073443347498e0c743c65ca3a6e6f8a58f132c3125b49b11a0bf0febaaa2314dd]
private def s626 := R7 [U a80 0x675b4135845b0a1 12 0x296584a89571612a255db90c71be3f48d91320e3bd950ef28626eab96d1371f6b0a523724a4e599513755c3048d9135845bd512641dc9b90718e1961be6390e1be31c658e34a44cabe1c647d4d,U a3 0x2ecd7340da3791f 13 0x519570991f68a83688509909477c2162d1cc5b4ab95b2d652c5dbf234ac887da2a48834c4d8c52647d9822ba22c4f49948417e39c5dada1f651d8909713b2bc5f9de13d06a5b48f91e0ee5f85f34cb5]
private def s627 := R7 [U a39 0x334f43b1414c0b9 11 0x19a7085652921a728e91b730e69c55c4f11d75c4382d55728e444afbb64d8334ac93d384334709093a4424708cd3942c4f558c07e95634ccd384334e50cd212384e90b13d5770910fe27a7e8f50cd394af,U a5 0x2c53c424b8 11 0x9a93d56484866a6218a4d46a8dd0508c51ac484770be699ea04aa3a4d49eaa20cd59c5049eade19aa3aba2ce52d3938428e254588a319a508dd1a206b2145198a32ce5]
private def s628 := R7 [U a58 0x1cc611b41356c2207c 14 0x7b8e30eb1c65784c4648f51ee43c8390616c5198e26c1f6344629be1635bca398e38cb314732c3dc718af07590720c2d8a331c099324c70c751c8f8e32cc2cc9b07799220e6e90f32d9b,U a40 0x1432d96153110300fc 12 0x6133225431c8388e18e41c0b03e0639070f4e196911c31c8381607cdd03308e7889a89a8ce1de6396720e5582e4770b99a365cd396732c65cb391e44c97]
private def s629 := R7 [U a40 0x2dd6153110300fc 12 0x3b4ac94f11b524a083b53d169524a089e1572d29e8458d95245a54106c5a458d3d16353c5a54909755d6d15710d0be28453d7d2cebb96904bab24f4aba2a052a124553d29283a722d212e4d5570c753c46d491695051f07786f88e0ccc72ae11e37c474cb25ceb,U a50 0x992e0ed 10 0xa89572c650c50c810a8ace58ca18aea284289919628cf10548c559c314cb97f57c2fc2b83b316ab86cd6750cb9062aae57d29,U a79 0xfd44185 1 0xa7]
private def s630 := R7 [U a84 0x394f0 11 0x13e06759c52c878bb956439470fd26a9b95e10e4dcab8928a515e474374a494b26e31aa22342ee439571791422cd373f42e4a491d4d4bf1512864d4f7,U a8 0x882e0a86656856108 10 0x2c662c28d3b4fc3d44857f17532c28ca58b149488a9e15f4e479a3e1496accf88a9111962ec8596953c1ea758f31de3545ca964fd2f]
private def s631 := R7 [U a39 0xf53b1414c0b9 11 0x19a32c1eaa099228e24c8f9db02fa8e47db316f09e2de2f87ea3ebb851d6719a5653b34440676caf0cb0be1dd7705f6cc9d9a62525044e51524a5349e9d212676c24a2e5992de585773661d2274b08b94ecd9,U a35 0x1e4481a088564a8261782e130 13 0xb7a9e2be6ccc30c32f675b4e1a63047987d90d16f53c75869b7e1a6eb8ae1863789f2bf038479d70f307ed386193e2c6afbce13915c30c3f14f07e69dbf3ae2625ecd3a071bd67]
private def s632 := R7 [U a83 0x139440fc 10 0x284f509b0be44c0a144d9715c2cc2b8c59630bd6f04195e15926c2fb66a39be05760cb78459d20ae7297e1630aec189328e7782bd452b20a337c68a263d4e3,U a25 0x358d2388ca525784e108314d4 9 0x2a27e94d1294443c52f06710e252518548a59214a4fd0f12527482842383723c19c5bc3727c3c48730423c52cf11872fe5cd614bccd]
private def s633 := R8 [U a39 0x354cc3f0f43b0a8280b04c0b8 11 0x344618570c61d21f85dc6b0be2cc18c2b8c314c5647487eab8768a397755c5dcc7b763383c4728e93542965642e8953d47298612a1ac788e52f47691e1d22c593,U a71 0x26d6007434131b56116c 12 0x50ca58c9a9e1ba52c879376e453ca58a5b4e21e3bc9bb7229ef797a09ba8ec398b13753ca5b9628243c9b94b5345fc5fd7514f5e4bdab21ee53c53d8b14f61c61ca793f5fcbdac2172354778f52262f6604a2ab228a44d615cc3ac8487a8eb75c69ce594d13f34e1c6a69cb75c69ce594d7047709baca3da75d611475cc8d13144557]
private def s634 := R7 [U a27 0x580b04c0e3 13 0x18315b2c62c63783f6fc4384383f75ca38146c4885b3a28ec99576fc55c8398620ec388394e0ab9fa4447990e1865b94723c3cc2a261d3d22ac4888b6211577c5661f0eb17d6115955c6f16127a2c630d5115d564a39571fd6f,U a87 0x6144d0d16c28088 10 0x16625c4587e9352bc3ec598bf26c3c46e8fb47459ce398b2c65dcf509b97e31d4f0dd1f609b1444c9292fc7b8cb18e84838cbf16737c2cc7891b31d13]
private def s635 := R8 [U a68 0x16565174 18 0x14e7a8d11ba141334ed0cd3a418244d370a79312225345c95f0fed589287f0aedf8bf8772c2b785fd4b2d257d1f31c2bc2be29a0e5d9d621e29ccb02c44729e47cc705b54b21ed394e55c4a44a59f0c15bcd3a6e6f8d78628bd22a4a49f8f152c9b9ee26e3dc878df13729ce3,U a74 0xbf4a960075b50d04c6116c 15 0xeb0e92bc988f52261ee75c32c32c616ac47ca391515122b019d73826ac8d1375fc22a759092621c68ead23eddd0d10f72ec9f8fd226dc81362cc5d9d6578f5226e5875cd58c21764688fafe3eda7]
private def s636 := R7 [U a13 0x12b 11 0xc752cfd14b534748ae95928217558c42d5d53415e628e11a6a593b59c7789d8768ae93b3156341c2ba6290d1da1da728618a71752b2ae8ed4d467cc89591d29d8a68638d35d54b0ed525571752ce56452c9e90d1cab48a696d55d47,U a5 0x544b04f149420b8 12 0x698ce16a34c9786edb8978fe1ea4b8aeb3e21267d6f03f91e19c6592f68c3264b99f0cb5bd830338ef192e1865b3e6ddb3]
private def s637 := R7 [U a15 0x37cc8 11 0x8c9590bf18629d8b18b0fa59c7d8c50889761fa618bf20439ac214f3f4568c114f29c4bc2b49c92f1244e8572bc1425689a9826185dcbd897b163587998a59cbf4dc5440ce55cbf0a92ec619fa1ab0fe5f8af3cd0d,U a39 0x149284b04c0b8 9 0x60ac29aae0ab374a30d523c3b43b45714b27e5587691e658a58e91ba29e788ac9ea69855cc305732ceb]
private def s638 := R8 [U a87 0x1846704c0d16c28088 11 0x1ba1c4d18751324a426c3c4c526a1be3964c995252a28658e318ea795e0fa1cc2ec5f9361ee38caf4742ecdc8a1b2a72c31cbd0579be32c638ea176af83955928e94a120639ba43cb33d431d13,U a71 0x8907434131b46116c 14 0x1092262ae296b6877ac2302af87b9972beb785f8ef5cc50c52d6d16d57c3ac89ade5cdc10c3b426d4a38afadf0191a0bf5bc839730bf55caf8b995f7042fc7795f09b1def686f91313646c063b8ab8a6a8220ebc87593161c848849454956904dc9b0fe65d6f2e61d6afb560fe26c7e8ef2e45ccfb]
private def s639 := R7 [U a35 0xb92a131 10 0x2a2668c30c3141335632ee21a848a6a627482f5631632ee6693114930605aaf8ab15128255cbd4245bc2deca90e0fe47cb7abe13d1fd4d30ce5059d512ae2ae2ae408b911e17ade14127ab78ae1d32deb39771fceb,U a51 0xe58d68178221502c0ec 11 0x3bccb9b703f88f2ac458933dc16e3dc930bb23c24c3199b22d5704d46f8c91ba718ef116ab8abb4e53814e498bb55c97]
private def s640 := R7 [U a84 0xf9390f0 9 0x2a250c50d3513f16a2ac4ba8215727ea8884a864d4f11090ab2bc8e89b37428a4d8b1aa22129aa6e282374a596d0a10ab26d5104717f27a4da6a08e5046e94b50cc7,U a86 0x31cf0 13 0x424899e2226748849ea1133c47a99628e274788a49ba16b14a6e852a6e2d2594b19512923d4a3a966385c8f11ba5d9ee09b2267885789b14a7497e1662fcfb]
private def s641 := R7 [U a11 0x2a598561483a0b8 10 0xeb534a093d13b0b519a75a7e0ed534a0a3e1755349f870a829789f8972dea785bceb1da3849791f0f58384170aee79b33ad3f16f27e25d4f69c3847584d47ad1188e758699b33cd4f0cb1e68f86e8cb43db7,U a53 0x151591142b49830143 12 0xf7434444e529a494316ff9eb35e18e29c5edaf17b7fce1a1a47c92a8a31647c2e50d2229c88f91124aa88a6909ad62eed18538449597fce19af64d1b]
private def s642 := R7 [U a21 0x1415b0951610c5c15c48148 11 0x1ab12f62c1c2c593b0b93ad831390cd165306baaba5240fa2655d282344bcab25857705e8b518a14c292c1b7ed39b70c51922fcdfaee3767cc43b2eb18459870b525e324c3b562c65dcdbb0665d7f,U a73 0x53d2a580346d59c13184 12 0x585872c659c44d7316d2c259cb9861cdf0fd5046892529ef691a19a44c578a092529e468b98eee08458eb17632c3087591a2c65cc776ac24a668929d62a289ad21d62bcfb]
private def s643 := R7 [U a14 0xeb 11 0x18a12a294c2852a9a7e8654dd31a5f431c54a9a29e30d510c34e51502954d2527e86aaa2186564a8a2a86812f58c4596a6182dc9f96a27e8a9a616a6a858d2f1de63a7a2ae52c55d151071de4bd390ef54535,U a51 0x5ad42581512c0ec 12 0x55cb39972eec58b3b561572cea894964c28e5dcab17624d7b47448438531272868868f7a093aa20cd0a3a1c28fa8a19a3854d]
private def s644 := R7 [U a12 0x1a963170198823c83c1612b 13 0x19a1c2334272484f513f2428493171c394908cd0e54243949a9c2ed8728e11612be1e6ab94b78c2c58921639db321c384728e758c6246b44fd9b0a76fc8d0f51ca5886bd571574fce7163504eb17518a2543154d0a3aba0c14c4ac963534e514d3d4534a5941494c3,U a40 0x9932111300fc 9 0xb388e1521fc3d88b1570f62ce3f88b70c5045c9210ec2ce3f9566586297329665c514ef855c3eb382e5ff55ca7]
private def s645 := R7 [U a18 0x2209a2f94e31551 12 0x7690d1413f492861c1ede73565382b8a765cad8bb0fc2ae5683781d86f7d4315c11353c4fd1a914a6045c9d20b94d4909821574bd250a09fa2b44d49090d151504e9157495951490ba9512967e8e91514954169c75,U a79 0x1d0d19d13184 12 0x4d92e13e25d0704d96a304589be3bccb0cb2cc262212bb8659d62a289ade6ac21c838772ce8f97e09b226658ef29c2ce5f8a71de7188e9090e33acc7]
private def s646 := R7 [U a53 0x211605d0b6378ca2b09830143 14 0x1251b25ac45b225e441d8b58c5dd4f28e16e5ec4255159c434514a385146c96e3856f27e50d5913f28e086a8e21afb95a4c46ca8ab3875913544a4836498ace50d4d1452a252421ab49592a2a38b5a7e2a2b78b69511135ed6716d9b,U a87 0x53d2a1356c28488 12 0xcb51c8f8639ee38c53c928fb78c1f6a391f1ee38dcb0af19a3d489b361be53c7d8234d098f294be93528e1f8544d098f2943ed4726a168d097d28e4d41b16526583]
private def s647 := R7 [U a80 0x795b46104d5b0a0 13 0xd120e4246eada1c6af8ef0b7883ada1a2af8ef2fc9b06e90f5b447ce985357c77887aa207e86614d5f1de418e31d66386390916a41ca30bf18e59868cb197e16325c5fa822be6e8a89433c4cb,U a45 0x535cc88268ac5814e 15 0x434d2874b2e6285cd7b34a5b8628af1634343751323643cfd0d95b477a8a0d51d2a295945417e2dc5c8bb2d2a28568df1aa37474a2aa881d2629751e2a285f8b91d23f46596954421a9ba9e92886874a8a52ca7a6211b51549]
private def s648 := R7 [U a53 0x5d4b6378ca2b09830143 12 0x9faee44c578a28bb947292b496729a2deafb3601f08e2d24189610622c1b16316720e51c1f08e1ca3bc831edfb139089a8e5256904b0f6b195f72c20e524a6ad259cafb062925a56b,U a5 0x630c42c13c424b8 10 0x87898ace51ca58768459091a6708665593024c4848cd3941ca2d4e123a778334e52ea0fe848d30e514b42469b7e2966ccc991627a5356b17d9f]
private def s649 := R7 [U a46 0xbd 15 0x8f13e25c20e628d115a57866a1e26a639e211e25c2d6585512924f48686e98a578628b52828f854471136638b73a42124950716e172879da027cdd1d24ba3e2923a4b73ec2dce5,U a25 0x521085e138260d5 10 0x2a252c3c455a9e1e69f85bd6b57c09b2c49093d4747a869c9315623cb90b1abe53cb78b7b4e6ec5bd6b30c2de478533761635bd6b0a7adec98f321d87]
private def s650 := R7 [U a80 0x356d59c131845b0a1 12 0x6d44b9810fa32c43c7d89b8fb21d950973021f4658b09571575cdcb10f1f6ca9320990c721cf3863c1e6acbb32e38c2cd1f57c2ecd58e328e47d4d0e313d242494668ef32cbd,U a64 0x2fd844a960 13 0x7d90f0f727c44c878f728c658b30f72ec2e643c870e653cc715e0ef38c5d88396629e638af7bc0dee18b4b5e3ec31d0f2e6e58518cb1660e653cc71762bdb90fb0fb21e31c7b9c63bd71]
private def s651 := R7 [U a59 0x2049c2a8b83f8e13c0e4 12 0x59c5aca58a5bb6438a494d296c585c96b2de51ca5b3e2125acc99a3296a783dd69172445630529ba29a668374668a55a4a58fb47492aa20b48b91f65389765cb384854f51c63a8623a4242145a9729a87d9bf2de65d5f,U a81 0xdb304fc380ec390f8 11 0x12513d28a27a4d8728d21562dc9144c5043489b14524531055c608bb242b791b57c5156909b52d1d0a091616e688a294e2d4cd]
private def s652 := R7 [U a35 0x681e08826178560b82a131 12 0x1462c6498ab0a319a4243983edb88890b31e5fc43455b6e21612c399b329e58c75b9e1963ade71fc1ba798649d65783b58b15e1e6262769d658c564b0963504262a89594f56f,U a51 0xdf390f22c4ec 11 0x49a3a47c908598bb15c1262948509326488a1a17624c4b8152498bb53cb996f3dc5345d8b30c524d7714e8d82144caee0ee25c4c8df222b384c8df3dcab]
private def s653 := R7 [U a3 0x5953c2ed1e 11 0x5049c92101b5391822d4d50bd1aa6c8f1494272494949aa3146c9ca13926e4fca59aa394324e945431c678e71673ca086dc8a88ef58462c74936252a59aa3e53d,U a68 0x175 11 0xdd20e43c5786e8d90afb7e68c379d2638cb93709929a18e438af8e6e3857d5726eb1865d372bc14ecba266f8e38af3ec5dcef]
private def s654 := R7 [U a44 0xf1 11 0x1aa2da7e8ed0eb5147a83acc29313d47689c9574f43c42b4c51ea3b54542453426ebb8c714ea585654b2d6a289b8c92962fd574942be5a54b1452d2648ab1451923446a9f68f8a692127251507,U a56 0x384cc 10 0x11f22246c46d4107583ab9a21ab49b93146883e8d91aa314b54dc2e46283151d0c543411a628cd424a30c529c14a6293e7d81dc4d82c51508b294a708b27cc51a23550f]
private def s655 := R7 [U a9 0x2c5493a0b8 13 0x1a64ec888e515f0dc2389707116663cbc88e93d3c4276598cb39438422d7f25e5d4f508390622c519e6b78598a30b31462581bcb306c464464c31072fe6988c8c528c6b0f51724a49f9111ca4bc6087997f1b34bc771cf3668389722dc3,U a37 0xf3244b0354f4 10 0x6fc8d09510ea08929350c23f4cc855c9b2124d59f14126ac789e92526ab79860992f45d8c118a15f2deac96d30c494cd125424d5]
private def s656 := R7 [U a63 0x671b47904d1f184 14 0x21cdf17e31c5987309b9be3d48310f32c1d45cc8da521d6af8af90e1783ec991312e646d292be09fab255ca4a521f64c8a1abecb8ae1061da658a31fc50c1cc438f51d644c5cabe3ec9b9c62e63ed1f14d2e63ecf7,U a59 0x2acb83f8e13c0e4 11 0x2544d428d451a7146a78b2a126e85146526a13632c5f94a1462948513a1464aa3a0d92952508e9362546896a0c73745080dc43a8e31c9b9362fccd]
private def s657 := R7 [U a58 0x1b51356c2247c 10 0x37c0d622cc93ac16c35843d1526221e2bc549ba418294579ba2845a9d66382643a4c91422d4c71ee41cb30ab9920da21e5286e8aca2a4c4b5172638b326c14f1ea5249a8b32bc839ba324cb,U a59 0x3fce13c0e4 11 0x6e91529a4fc4fc146458c71525284fd6926c5449f9721474348f9252bd4514d05fa923163555129ab483d8a529a7d8a1a9617eafa3a29a544259d70a75a488888a3a0b726e29d695144545293f2e563]
private def s658 := R8 [U a69 0x6e9727c1a82fd4e4a960 14 0xcb9a51ab32eba8e3b3a29e26229e5288a90d5645cd1d6256511329e29e44c691572a25282ec9715e31d595f42c28e8a50c51deac8a7877ab2242544a5595ad1572a20ef85c3bc2eb923e46297b226ac89296d6242e4879152f644d656fc20e6bd7b2e659ccb8b1973173715650879111ee44d7b2ce5ccb1afa2e62e6ac8b1acad6bf61d6176b18af226c787b8b69c627e23ab4957296bc89f94b6ac8a8a5b2e47d77,U a33 0xbf448c439cfa3b8f43f8ec 9 0x16628c1165b8876ac19a5bb7e06f10ed581b8676fc6b15725e1d255c9785e06e19c438d625e0dade06f10e3586e8c50bd8315710e2dd5b]
private def s659 := R7 [U a82 0x1d82e191612692a2f8ac358b8 13 0x1ba3ec474898de17e31c930bf1f64f82e4e30d65bc3f8608cd18e32de306b0851727187588399a2e489836d989e94927e2e4304cd1494748994f60c65cd18f489f26afd9cb1cb13e4d5b33063d8748e51deb58638cd24c87,U a23 0x1a4582214942138 14 0x234788a11a633a5e498ade0acaf274c988358a380c12c85bb66cc9d9860a385ceb92618c7991e060ac2444799461867e8618f348473]
private def s660 := R7 [U a6 0x6920098 12 0x2d23ac9082a5632d69790728e35e05c3adf73ae65c75cd3a5e41dff0789222766fc5f8eb08724c6198222c548909a6ab8484a5aae51dcf,U a12 0x6a58c5c0833c83c1612b 11 0x19a162212a090b1ce19a3d4505092b2ed8ab8c4a7ee38624b121639db321c394708e758c37e66c8d0e526a589411ce7584257529a2ea9e8669ea15728e25d4d27a728738ef494c3]
private def s661 := R8 [U a35 0x179560b82a131 12 0x759fab1a8235660c74ce3ade1f70de30d6f0eb2bc3f90e0de30ced8ce07f74cd598325d4b1ab0eb30290847d930eb6ad691d3165262c186ab56a5a9e2965a549,U a45 0x614ad5814e 15 0x14e29271c8994f61c37c8f9371490f63edc7226b78a7b3e58c167544b19fa1be5482930c9c128cbf8fb4d6071250e9314548b19fb1184950b96329e4d4710e9314514b68f52c67e8a95ec4d429c7d84583a14e388a888e7e8578a731454b2e24212c41c41e1914b704a30ee2e429cfb73c1e2638a720e2fc2ea104a4ad22e4df26c494ef]
private def s662 := R7 [U a9 0x2c53c42558261483a0b8 10 0x16731e1ac52c8b13e26a4f423e69935504a8859a96c5810646899116b38a093563c18a6dd2f04188b2344cacefd83e282544242a6870a7a2a25d54159c11d4f4a0ace5fd5b08b0d6a5b86163574ac89e92152c34c9aa822f623ab49215456f,U a71 0x56dd21a88807434131b46116c 12 0x9fbf651c769b939611327efd86ab422c444c9f8573424c80b5fb0456842c57d26a28ae21c332e268268376048993f2f449486a521da3ec92a9a18e41d5f]
private def s663 := R7 [U a17 0x614be52540 12 0x2ba5247d92e61cdb823cc51ba24c4583988f26c3147e8ef0b927a374931161a24d8d612622c4f09b254af10725e3044bc990730ae23c7529a598b38cf91e6ec26d931694bcc7,U a18 0x141520ba31150 12 0x2162ecd50859aa3c42dc698f34a4b08e60b521e1e686999354788bfa52584571670f30f36cccfb06e185acd51824bc1fcb762c1aabf886b262dd37]
private def s664 := R7 [U a67 0x161 12 0x29e6fc6b1bf1fc6fcd194f47c31c53cef2ec4dc2c210c9b1061dcc71765784b8bb9672bc8786ea0e3bccb0b38b38fed584f8af1961fc2bb2e6f8b305a8b929e68cc71be3bce3,U a61 0x2a4c02e0e5 11 0x5e8f5a9a5c44c8870cd14a2e44747150c37269cf797a2dac194d0f11b2388474d41da364a389294750c43d972a26686686910e898988b33d4a90ad0e228c8d]
private def s665 := R7 [U a59 0xdf348e03c0e4 11 0x9905487f424539ea15119a5147aa827e8538539ea1412bce932c3a429c4c9fa5f8a087f04194a2bcc50a51ea5488aa6a14d2925849b95214a9a98e2d661ca09661824d429cc51092a4bb3dc10a3a46095e18a2a4f714e2ccfb,U a87 0x1cd791b46104d0d16c28088 14 0x5790913644c3d48491314470c70c4d14a23c8983dda53147e858d0929ea89431de4c85794f1ea44d4d1431de15e42489ab221244d8f0f521244d471d4434b69431fa3bd29]
private def s666 := R7 [U a82 0x225602692a2f8ac358b8 12 0x1150fe2a44dada2824f4fd1de50c38c6f85f9ba31c3f4cd0dd32d950eb19a2e48987d93711a1bc32d410e36cc65c7794378c4b10f26e5f4469b90cd196a088793710f26e4686f0cb505cb1431def18c618e3349369c3ac7d8a91361ca3a53514b0dd53ca39fa3bd83,U a40 0x5649832111300fc 11 0x933661fcbd824ca165c62c98b8e126b3817daf09359c6b1660d995f62c5245cade316b98b9ace3863863f8636bc5f166438514b08bd29a408c10a918a78870a522e4a7]
private def s667 := R7 [U a86 0x585441cc8e3f89c318f0 12 0x334849131ea0f531c83ad62263d444c7aafa5ac5d16f23e2ec718849131eabe96b34237837c7dab275cd096b074ad25fc9e8fb11437eac9292ca2b24a445099253038121bf56500899342d6871ae25283b97f27a3ed35,U a54 0x32cc8384cc390f0 11 0x2956947c87a8a27e12aa6931474514172a292a0ae29ca5434534529fa1462e4888335452a2564a6ad229a878a88b4a9a9b95f4542be8a9311c153535]
private def s668 := R7 [U a58 0x34671841316c2207c 11 0x16a4f4718338a08c91f67b8ef2ec3dc1b25d8d1192718ef29c41c0ae38c430b626ca71de658628c90c51a2354af1966f832cdf14e41cb30b328252c1664c8d517a6e81dc991d22146f99210720c598bb14e5a8d58bb43cc7,U a39 0xa12c0a84c4b8 12 0x5e8f511e0dd470b92ae5bc3f8ee1ba4389705716f1ba3a4870ed51c2aee18ab25ccb0b33cc33455c4b94732ceb0eb0ce1d6438ab8ab25cbb]
private def s669 := R7 [U a87 0x16d28088 11 0x1732649495f0990ea4a54529e1290c5265450992bea794a13f3c41c4629ba3ed1d02cc519be3dcdd0e511f37cbf0bf3c47da120b33747890f3d426ab798328e38d13,U a25 0x188521784e108314d4 11 0x5196b34e2161a2384f1946242455a70e90d114c199f35ad6f0458b189e0dc339b72deb59a757c4e47ea3e049abe5acb9b3e2e6f38af94b6dd2f]
private def s670 := R8 [U a74 0x53d2a2f960071b40d04c6116c 16 0x41c638ef51c8f87794e38c18e579ee1ea44c3ac89ab21d644c3ac898b3b422ceeb845afa182acae22a215c59cebbba2ced0b5a2ae15c589a12b22aeebb961823f4aba6a528759130bc9517ec5e45a5d777459da118751dad0ef20438cf94742d2bc91f356bb8a22ee18e38d9f0e362c47c719d644c3f0eb22626244c2d0eb226ac8759135dc3ac899d7167684be860ab22ce545ad15734275c4955972c5453529475,U a5 0x1e4982a148420b8 9 0x296296db8658fe326b78af1691b20fc478579969f8b588f47c22c5bcc306d1731fc5a9212bc2bd4f4bc4bc608bb0cb2bd0f]
private def s671 := R7 [U a50 0x6d58c77089681645e1142c0ec 12 0x5d4c98a895727e70c544ab9c327ecd8c09511c2d58708bb18e41d9359c1bf70c2baae2ced593f5cc326538bf0b522ad78ab93f326b390705456766cd1b6eb58a684c4d59c359c9faa2c184fcac99a32a5b4c09ea3855f,U a53 0x2b4983016a5d16037d42 12 0x33e5d49c9512032265dccfade17751ca796776c59d019db3165dc898a88a91925248480ee08d79eb3363d666de13fe2865a889b86d385454715150cb796728c534548c52a250d8d16d1635441c431a8631559]
private def s672 := R7 [U a44 0xb939cea380f0 12 0x514b18b514d28a21a624d28fd50458cac9091d6af97e0afab28d8a3a124e446c315090a39fa65d1f514fb0aba4a2b23350d4dc4dc55d97356292564a289b9451fc28a1723c8fb2cc5f8cb06d6f0a69450bd830bf24c58cac94529d0f,U a66 0xed320f02d0e4 9 0x15c9709710e4fc4fa0e13e87855cc7843ade57c9b1470ae1fca314727cdf0b7a0e2ce15c1ddc32dea380d80281b5ec448b54dcaf]
private def s673 := R8 [U a39 0x330d43d0a9280b04c0b8 15 0x18a3746c82527e8c121ccd0d119a768f90fd3841fa6683c8972322324a4a08a3162c884bace56421a7e8c115a669d60fd3165bc9d21a2acdd08c935304d907a8545151156147aa962c4454cd3f452c6695a709861860cd30c7c8e13acbb,U a49 0x2c564540f956148 10 0x1c2344a08e51b360c5ec8385f62c2dad988d9690ab564394c18ab5958b03edc3416d99db5cc76c7298b5ed970df07d8bd11ddf0b341c2e47d91b17a2cd97064a0f018c1b16b782ae131262cc126238b0a0e31ddb16180c286498b362d7f]
private def s674 := R7 [U a48 0x6bcd266182544fc 12 0x92baa52462d65342236bc8c5b562dac183d8bd87b84c286d788db7669cab3060b51ba3d8cb6cc371a734230ab28b4af2316d58b6b063c85ee130cb6cce58c69a12f2286b29492ac594b6b065285ec930c5b766bcd3956356e58c5b6660c63,U a36 0xa1 11 0x7c28c573862d6558a893d0fd27452c9c9512ad7d0a4941424315313c42ae8e9092eeb08ab9394a4424798a59da07d5e4598c53d4d51351fa6bc628558d51e28f8a13743d4798b91e2584d9]
private def s675 := R7 [U a53 0x993016a5d16037d42 11 0x17b0bda2a2da5853917b2ca5b5451832b25c4b69615454f057aa2a182a2d986314f5eca1bae30629e7b8c72eed78638a77ad63121362424425db14e3ae3b4c4a9eb3853ca52123d557,U a80 0x274f06144c5b0a0 9 0x29c1b4334b528a19a7e97e0a5b0e5dcbf20e7582fc344dd1d405e6e8bf1e2a887899a638a08dd03598e65d5f37c29cfb]
private def s676 := R7 [U a51 0x635a077178225502c0ec 14 0x65c17a2d6106cd9692fa12b8a16b66cbe91a13565cd394e19269ca29591c2c8aae151474624e159c0f116adb9ab59d831831b330617c178bf2ec55c9f966b988d9513564fd5f,U a87 0x6d5e4135845b089 10 0x598cb0f526c2642bc598cb23432c59936a88468471360bf26c23b4e226a69b94d42823c4cb166a185f846cbf13e2cce30b331cfd0cb17e38cef]
private def s677 := R7 [U a53 0xe3368f03b975580c037942 12 0x5e4454d10a337c18aa294726a84862c4c91d51444d4715728e9a94929a2d83451515215a5a8cd13f424ab0770f605f14ea296f27e46ca31092cc6588e16b4541774754522a5a86f8b52d6668a293542483,U a18 0x12b2215b31550 13 0x3141574e47896924262a9a1392741725b49d0bb2ea3a469a725a4c51372965aa4a1de23c4c847a724446084c8b71825887790f1e4494a692a16723c5b97e72872a7a2223a50d]
private def s678 := R7 [U a12 0x785a8631703cc3c1612b 13 0x9d94d2828389710729c739470af93b41c4b8a713f39ca38921672b657c9da0e25c538e728e40857c9da0e20e538e728e16851d5d10723e51d692424fc32d4b19408d162505672be8389f94e25c738838f351c1f,U a41 0x58538530cb2d9103f0de 12 0xef2ee55c37c870a094d71c0ec1b90e61cb707f0d62ecc714d282525070a09495a41fa3bcc7544524a8ade29aab88e2a25a4848a894f4546f0b79572dc27cc720e058454c709d41cab]
private def s679 := R7 [U a73 0x6a4be5392a580346d59c13184 14 0x292548a596d2e659c594d0ac630e604b19732ce5b5c116d2ce5ce0323458cb397314b26e5cdc11731737b446c063b85d8cb0bb196468b39731dc30b560c726c7e8ef2e43ac899314441be4d8bf1762ccfb,U a9 0x18d2c13c42558261483a0b8 11 0x5642cc5a8995744d5510e516aa085f83383b1de2fc4b06ea585e8b314a2c54d22c33e79c4f06098617c67072ac652caf86e4989f]
private def s680 := R8 [U a59 0xb93f8e13c0e4 12 0x17e2925388304123a57ddb0970962123345c8be19a22a988b921d8b053b1671c730731370bc4dd4718726e5391f30614523a0bd6f18726e5391f62c2c25656f2e651cafb8e0c9af623ab9a8e47ddb26c3dce08454cd2124c48ead221e3544a88799a5c91158c26caf,U a39 0xe3330f43f0a94c4b8 14 0x511da6f61716b75d8732e59cbb82bcfd1322b4888b59691764f456535204176468a123d6f0c90dd1cc4548111eb083327e93a2ec6695612a3445d91516b2ee65d3514729a62a1a0a3082c591d132314b9]
private def s681 := R7 [U a10 0x1173d8ee 13 0x4eca786254734c32c26aa7b4e13229e4b8670eeb3827c5712e1dd570c529c484ac93d51c5b9d628e364fb053da725c27e4f5a732e5394713d2dcef0868994bc888439962dce1,U a6 0x99 11 0x2761167586092530c30c9d9630c31d6bf8618d367c58c75b1eab81f45c9823946982a4a522c5349291130c75a9e1d63cc4583144b0a61fcc34bc30d47]
private def s682 := R8 [U a87 0x719d0d1841316c28488 13 0x8f8fb0e357c654c78811572949a858ab25346cc504d09b32949a95957c3f04086f5f4ac94706f0270ba1bd591d132a204205590debe98f5c451d4d14129a684ac86f57c75084913089abee29d72940e41141c83f11a528928f517437ab21eec788987d8720e644c5d0dea3a521ea44cbd,U a66 0x324f02d0e4 11 0x1d621c4f8af050d6751cb784d4eb15e8f8f720c15ca382bc750921d237d5147c9b021857836b7857a3e51c7b8ee10947c1d24d8af146b78f741c4a459dc733e2862aed98a1b3e71c9b2ee2bca7]
private def s683 := R7 [U a29 0xeb3f0ee3c8ec 16 0x14b2825242d58102f5511a6304c31352e42d4cd5640a6bf284c7309b11eef8c13569a87e8d54a48682729a8d530c4c8b53842ae5453521a5c8cd58c0ca94d2ae9a8b530cfd4c42b6544a4a2a43509,U a26 0xdb3a8ec3d0e2 11 0xea2824c94d2be6186e8cd0cd1866a89a86a8aa10c19c2ab0e1fa35497aa258c6997a14e2b4c93c427c5584f97a0cd3f433511182618ab84d98629457ccd354fb]
private def s684 := R7 [U a52 0x260ac3016b5099c5d160 10 0x1a253cb584fd2529a6285352523e4755109294d27ad98abc2664cef14f14a2e4988eb50c494a294d1255445ad4316b3bc1d612de30f66ccb5af6e18a294931223a5355116b3bc53d7b0abb7e2865454f10d5ac5ac8b20daf,U a44 0xeb380f0 13 0x1132362365f90711b17e41c9b0fb1411f6d28a0b2e5b88d83c54d2724f446d4158c495591d644d5f3121e2296668928eb2c6514c910d394fd06490724244d4d14b514354578b7494c5]
private def s685 := R7 [U a70 0x1ad5f1a45d164 11 0x77a9643c65d5f0c2b8e67cbbade32e57d670fb2de57cb3832d772de59c3348d8ef1f6af8261771fcf586701832e3bc53026a7871cf795e0c714c399d667d6f0638c51fa65ceb38e53d6716757dc307dcdf8fb3ace394f59c18e75ade63d43,U a2 0x1374795e458e6 11 0x2822da63452d7d29a628bd0d319e568a09ba0da1023bc5692217a2b4850ad2a5510d50fb2b4d90ab94b604b5]
private def s686 := R8 [U a69 0x6ed727c1a82fd4e4a960 14 0x6d1eaa896114f2c61f6e887791321c5cd1d594584a88ab9252424c4a8ba22ae53c6915729e43afa33a226cbab22d2584494691617447ec585dd0f715d1d14f11329ee88a5a3ab28b095114f7ec3a8b08ae26244c691512c2e8afa15e31d5975c5b45457d0af2262263487790eb28e497b18a44d596fc25c5789892124a3489a96121c4848a92556438c38dfb0e37745cca58ae8eb1e1692b2928b6a6258577,U a54 0xc9384cc390f0 11 0x22a508d104f569326528a3a9a2be43d1510f4c49b16f23e51c831093ae6544348a91d5a4888b19414f4a70b78731db12cb1a6e236a0847c4b52cb3]
private def s687 := R7 [U a27 0x584b04c0e3 12 0x3db3e7ccb385b8b90f328e5a8a676c2aecf88768c61826c5996e41c2ccf32ae2782d4769061dc60d071bc67c51c5be0b1f373cb71773cc1fd072ae2f82d2848aeac6588b189b35470cad90d30c212e795742c8f,U a50 0x324b842168561655e1142c0ec 10 0x1c2364668bd0e11ba364171af11cbf82ac3729c29c0f60784b10e0b8a09251dc2ac3771c15112c1b8230ab71d078ee18a2f470afe3661561ec0f29dd7]
private def s688 := R8 [U a39 0x3f4ec4c4b9 11 0x14d434b08de8853545c8cc8d50d55ac3556728ea883547e93d5456f0b938e76c438c31495dd570c54e41c2868619aa2e459ca3aa21aa9c8bbaae2be62c579775bce5047ca89573345c8e1564989091215dce9,U a49 0xb13b149 13 0x5e9651db346db99f1db33ecb85ecb4b2e6cc1c23448ab2e39288c2194e41cb496167d830ab0ab03b95672ddb366cbae60c117a3345aa0e37c5382cd077bc29d9f5bc1592c25ab4626a5447b91b2422424a61316680c485db33e8488d9115e57f]
private def s689 := R7 [U a53 0x1615d0b6378ca2b09830143 11 0x7f12224ab48578bb0ad31246c6c8ce0fe244b48eb21d770af1d615e3ac6cb8e1ca365770912d2365972dc58ca78af1d61263adc709375c364a4943336d397731c0ed834fb95a272c48d959c39507,U a18 0x358ca348de350c82c4ba31151 11 0x1fa11e1ec51d2f18c4d47505d94a27c3f10f1591f23187e8a22923ab061faca8978ad16b1824bc9296239e3bca526a10d5a4b1a22a68464fd0f94945697a1352a28687e93a3c4f3]
private def s690 := R7 [U a55 0xd73f510 13 0x13a2845251d23e434096c585c8ef21a212b490e2be64c4356929a4d866cd98c62dec196b5dca505d825b161fa5149b10eb488e91f21aa686688493abb91209b28c28ccd09c945282584669492364d8ab85f136bb93a22cb303354546cf9,U a12 0x1a96317019c823c83c1612b 11 0x10919a3841a6848e1072a12385db0c490b55cae92171c624858e76cc870e11ceb186b4df89fb364689a93d2c4739413ac1d639d5d10758c47c73a960ae88a2f4f4a9a1eaa494755cc3]
private def s691 := R8 [U a52 0x2b4c064d6a5099c5d160 11 0x14f2a250c8d14d28611c534634d44245c95216b2c2bb98b29e778a196129a5445ad4f0f714e5dd637fc584ac99f08d1674746e94d53c544638a72ceb1bd62ce2a2b1b5e2d632674def16780ced859d933a6c599f16b1670cc59cc19a32d60999353dc3,U a46 0x615d46b1c0255985c148480bc 10 0x26ec39cf11524a46c970870fd25d0f13710e25caf04baa21da1e2238714d4434479fa2964d98e0c122a3a8af9631372c60d8b885aa687a90e5b85e8b916a504a48fb3bc4d4a093d1151ea424b6aa252507]
private def s692 := R7 [U a58 0x1b46119c1316c2247c 13 0xe30508b61ac0dd2a45a8b91ac830358732d4eb1466386680aca187f324508da98105e5a98e41cb302d8fb38c6f94e1eb1933565cd973dc3245a98e2be8797617314e41cdd107324cb,U a18 0x14f31551 12 0x31a3f46c8c721e1bf356498788c72ec1b29797517e59ca70639d25d45fab6b18bf99f0875d45f9592ceae82cac596b3f4748c148462c29c5dac66acb5ad218e4dd57]
private def s693 := R7 [U a39 0xd53f1404c0b9 12 0x10d10d22a4a95916229a57cac91521a668588cd3cc0e1204d69752542ccb114d334e509711e2ce2f877346262d8851c51db130cd196a1153845caf2504849d23ae6ec534a394159c50575141334f5,U a40 0x37d422d96153110300fc 11 0x9f1c47087f31c8688683b8875dc21d670b331c8388e2de176b385987f26a384c708f8eeab90702c31c8383e14919cb38c720e55837c3b51b1dc3445299644c97]
private def s694 := R7 [U a33 0x3bcf43f8ec 11 0xd11953523485514a1a2324b91250558ce6a8c11214bccd0690d11ca5289099a2e54f14f5dc5445949ea4229aaea762525043549c89c94955d5d21a2ae354728c94d509,U a24 0x1885217826108 12 0xa58bd1c22e4698ce1e313d9f57c5042526e470bee3cd4b0759d223d3d5bc5ccb7a7e1562e6be8f134e978134c287d2e4558f10e52164846985c8833d45bc858fa1ca50af21722ac4e8f13a54f]
private def s695 := R7 [U a48 0x42cee774a8540fc 13 0x8e8dd16d0f13745e8be13f664195452362e47892909fb325148d8b91e24a5d516935651cbc92985ca104f99b3c6318778e52ac3c455cef28c394788f724c2e4789d62cd7d0eb1293bc78a4a17e1de518930e12cccd,U a74 0x9d6156c 12 0x13f29666d0728e758fb032caf3ac9714e28e2ec539de31644c3b48e931212358518ae47c2bca726e5f827eb79a711f25d8702f2de42417e25c6b2dea2a6e23e0dc4b93751cdf]
private def s696 := R7 [U a63 0x7359c0d44c1f184 14 0x3047e85258717e1575d4d098b292b890e28a1fa64cd5a8e50d290b0a7e50cbd0a71be3454d0f718e10e58dfb0df17e0f71cc4b9de0d8b30bbbf61be2d94610e44ccb0ef2ed730dd9fb0df12e0d805a36418494eb1c6598849769b8658bb43c046bb85990e2ae16c598bb3acfb,U a13 0x1593252a 11 0x6fc4355b1691f6a38478cb8be2423a458b5e4f8609910e11e613c5704189b65ce99260f627c4b8831f626cbb16910e3a4a58b156d4f0bb28e978664bb19956cbf]
private def s697 := R7 [U a33 0xbe448c439cfa3b8f43f8ec 12 0x1d422855d3b2be4a5090a325e5a8611512326881d45897226c1d4468b12bc184a518c5ec31919136558af85585f14a2444da1229e578de0cd27611634c1b5bc276b78ae56cb7,U a49 0x1b9760c9420f856148 13 0x5583bda33b631676cd18461561bac60b526a2f5af11e0f67790e024df70dc20da33b61e433aea0c529a385bf0e11c63bda358c609d61665fc8f8772bc5f4b698533e18568cd3ac61262ad7f11d2224557b1b362d4f]
private def s698 := R7 [U a23 0x5e14842138 13 0x3347084956f32c5d4c190b2b62824fc9eadeb587dcb194b3ae27d1f27e1c23254f6ec5bca7b2614f334699e623e15615618d6b1963cd5f0d321c18a2854f1a63ac9f1dc1963cd5f31e21c97,U a61 0x3acec3f0c03e0e4 11 0x4ca9e3b451466a4a26226a5c9131256a4494c389d0b32bc8dbba19a44df715c22a5c8cd2268684c9251da388a89451453f541]
private def s699 := R7 [U a40 0x564a8260fd 12 0x8f0fe1320d62cc9306094a264568b323c3d8ce1822f22fa57d1d2424445f4c895f46d7b03391e1fda311b28ab59731dc2a4708dd1e23ac87,U a8 0x1214c16956108 9 0xd999314f52cbd8cbac61d6296b1b9e0b52d2a785a96958c584eb4fc3ccb18a69d60eb5354f0ed30c9714b29a4fc1529c8f325c3cc3ad3f00e3b8d990b10d1e22e53f05d0866541f21d9f]
private def s700 := R7 [U a49 0x15156548 10 0x68c93078b1223e5e57d6cc1791ec49afa1be74d897ec625cb1b31975f4b88bcb12bd869cb28d3afa6244d4930f72222fc8b6cc31249bf678d8b,U a18 0x524ba31150 13 0x1a62d268cb50c98adbb671ccfa9a2fe41cbd25221ad18a8b2a6881de948bd5fc59c5fcc116738e76cb753411e67c435b32eebf93f1de7991106a9714a48893d41d5d11121a53472af21ca4f541]
private def s701 := R7 [U a9 0x1607842159261483a0b8 12 0x7c4f88304cb4e5bc5f8588a522c65c3185bd6b42ca31c32de4f89353c14929a6586b17e518b793e2cc499861932b2484b3ade0a37ec3b0a313ee1a760cb0a79762fc8308b1065989369d63,U a17 0x535305a1085e15852140 12 0xf30c90c723dc109d08113a30647ac2354638578bf7dc69c79ba617231dc131460c545111aa2d279a1a11e19723c33b4e306bf85f8c73cd8b]
private def s702 := R8 [U a55 0x1614e0cb3f110 14 0x5bc3f91f1c60fe47c71bc60cb1fc5d877a3e22a7183f88a9c647c4b6cc44c71832c7f23e5bc7183623e196b78e300d9b16d22a22a6b43a9bf4d4a685ddab2f658c71c839671bc38c470e320dfb16f1c6cd831cb51be26a84b9623e2ec71b663d8b48b4a9a4fca48849155458316d26a4556b,U a75 0x4e142440fc 11 0x628cb2428e8658df42438d1312112172c4fd731de668908598c572c15409b122b44b9d624216d4a53f05d8e91c6ab88e9112129f9215245d47a8eb4e42c69f9851093ac355074f4424759134d4b5]
private def s703 := R7 [U a26 0x57ce3 10 0x354c486a8cb5844d46ad3114764cb09893f4167474a891951ca48c28b54c5110c09711712bdcf0cd2cec38579876ac445631a6a68474790ce73c56d871a642557,U a18 0x2249a2f94e31551 14 0x15b2b22e4688ef0ce23dbb13529252d570dd1a231d2f15b5ac2ecad82ec53a5e5acab99234c688dd6e40ce23dbb0c74bcb585653525e1d2a4aaeca8ac92125e33e9b85d472ac652d410e5525a7]
private def s704 := R7 [U a26 0x32ced3d0e2 12 0x1a718313228e5e8a3a9a167544b190973c1d24c8bb8ea2f5bb34e3d827c2b9061935449096307b13e5c892a2228eb49360ea264a68ee2fd2f0cb9322f4a68a693168c2f54b0c158d57,U a59 0x2009c2a8b83f8e13c0e4 16 0x870fa8e8a295e06e5ad0903647496137466a8a0cd5a49b90f4549281835ac9f88e5eccbad252c7da3a21e19aeb833a5696d1ba848a515e14e66ad219617c3594612c29cfb50c0a575c6114644443cfb4d465c31d6f57c71]
private def s705 := R8 [U a71 0x2fc35131b56116c 14 0x13555cb98495692da5cd8f1575dc3ac4fca19c6b282ec89b6a25cc087d196ac8abb361ea02c1b81bb2e3f4898bb27edc8b096d1572e6be8a594329eb28abb3629e55c9fab2f787589f94338c77b4e2d2584544b0b122424c492aca262494b0aee18a3bd5914b505cb071af26ac47c570e91ba3ad650fb3b54d,U a61 0x3f4c03e0e4 10 0x4086b12521e4244848488e32e2ba6e0fe3f4872bc3ac5c93113e47c1ba15d3710e5797608ea364c4cd1a22522c22e55714559c15a6252514548484a6e51ceb056947514ac9313a4b7]
private def s706 := R7 [U a87 0x16d28488 14 0x33e62c5791329e28e31c7b90760c234628fd1de3a2654ac88114f2262e8579131bd711b51962042e86f60c750378a331a504c39733747890f1f64c86e8f117e43c7d97a1253c47d90f4a40e644d5720e31d5f,U a9 0x7942158261483a0b8 10 0x2deb18e196f4ec162255c32de57815ce1a7e27ecf96f1930ae5bcaf53c176e185734e8f85cc485c32bc9f890ade9783d42b95e58d0f]
private def s707 := R7 [U a5 0x681e0982a148420b8 10 0x6585fb3e1f632c7f0cb5bc1ac28ccb1f6578279b715e8f8b58579460fe28c419968783847291e1c251a7e1f617c1724c4908d63ec6595e0f56fc23c8b58c22c3f8af53d2f,U a46 0x1c16b06d251985c148480bc 11 0x8985782e6dc1b8898ee0ce0dcc38af9be43c494ef4dc29e1669286ea125f8688b916a87aae26e14f48492859a125f8af59c4f4425510714d4434fd0f12be52c9b8ab26c7798e1375444dd451095a507]
private def s708 := R7 [U a53 0x21574580cb2b09830143 10 0x58c9f99a27e8489a8b71dea286685ca122155110910d22647c92a8a24a2d4a29095a4212638b91c6a8b5e2f65bc5bdfb1672f65bde318b72c19aa89455adc305b8e1514214515095459b,U a3 0x9d2e8db3791f 11 0xa385e8ac92f3cc5293ab78978f30b725e3cd6f33255847c1dcb518a304d30c596f5a49e96e2fe5a49e97e27615d2d23797e519aa0ad34c558b51667885e8a096e39cc7]
private def s709 := R8 [U a53 0xe2368f03b975580c037942 13 0x11f18e5254517215ecd83583b0cc2bd6b09fac629a525130be14924a47cb394725caf1ec15e27d0d10228a424b9236658e18091ee15e70c048f715c44c57a1a19a408c728c16c4b85f15e58c8b09fac62bcab,U a63 0x53d607f1b47319c1f584 14 0x7d871871bba21a3ddf5113714750ed2f43ec3ade93ba715291252f2ac88f8b11da1ee1c6dc889b8a6b4750cd1da5e8d24743348d91521e44c226c79351d45e8898b11da1ee3a8bd1a45e55923aeb838c9b8ea2f49489487517abe83ab121f64dd590eb2262e643c7d9371442bcbd1a5bf19302c46389b6fcda9d35f4d6a524548f838d636adef0ed1ab22a47c750b0b5647c5117d2b226e768f489f7747a4eeb1e31e565ad4a577]
private def s710 := R8 [U a45 0x611726a089268ac5814e 14 0x37446c909fa3d48a84846f8e9514b0a4a4341d63754526252424ac796b2faa89da107334688a59be1523f43287318e758425511fa6e85c92534a1f67e9d224a77aca2d65dc514b0951292be83d5511deb29a13543ecd288a9255444c4a4ada3bd5915124a5258908f8fb22a6a86b4cb86e22a47c791fa2eceb10f37c3ece90fd37535,U a52 0x5656842161 11 0xcf96323c3244392e26a4f432421d632b25c8348d123e8e8cd24c25c5c91d1ea6583448fa3a334bb1c61af3169e83b53d26a5351d14947ceb]
private def s711 := R7 [U a70 0x1ac5f1a45d164 11 0x5dcb78af96f70c3dc6c9772de50c0de29ca7aee5bdf306394714e3dccbaee1715dc1fccbb3eb78778df57dd30758758a604c59b1e0c132e78484b3eb795f70d4b,U a11 0x1e15c1493a0b8 11 0x598bdbc673d4d0a716688888afe162594a09e627e5ed2f14d1112c2186ba99619a798bda5e0f8cf9b727e16627c4712f21c538061cf574a884399f4fda7]
private def s712 := R7 [U a27 0x15b3b0e2 11 0xaf8d9055d5f3543753506a9863354d05bcd516a618b919a9e90d3c42de67c9798616e314cd05b8c52f486855cbd4d5093a41a65e89d0d3434ae8b7a6a2e41fc628b7334f3,U a3 0x354d6340da3791f 12 0x2fe4fcc124a2dc2e413ab7855c9b15ab08c597231cbd14b2d213a2d55d09b544c508f93f574c389fad6609e613228430a4a9722c410aa695a304929e213f4948382e507324ef]
private def s713 := R7 [U a87 0x77795b46104d0d16c28088 12 0x15e4247aae229a69c45109226e58494908e922643d710f5535ad1cb0af1363d57109b69c31477b2a1363d489a9aac8ca87ab4e5341ead3889a9a2283f489b6a46ccf8ef5c420e59d7134ed6afa0e374c298b3226c78b894d11369d47,U a45 0x43d264594f 14 0x638431793066ac6b17937e6ac7f1692965051f0fd51c05558c898274c530a354b2ada2d2529453f4dd0d93ec2a4609da0a528a688d93c458c908f1113304e9]
private def s714 := R7 [U a87 0x1613c1855b089 11 0xa094d12938a528d68bd107204528408babe9a10a53421021bc2eafa7e841c288696e4d08d097d2041624a5c53425f4a50de4d84f9a10de2824a4a52345dccb93718e41d35,U a79 0x347319c13184 10 0x1be32c638658df18e0eb2fc638d6d5859cc751c28a5f8df47c31ca716714e43c7783b98e13f2fc878ef07731dd30c721f0785390f1de10663b565d88e8f51d644ce3]
private def s715 := R7 [U a40 0x3c8ad2616053110300fc 9 0x26a6c8539ca1ca778595470d514532aac881cd551c390390969a9c21730ce0dd4718e6f8166b59631092c6b99413842d2504b9a8e59c539ca0ce0dcb38c737cdd,U a50 0x6d18c77089681645e1142c0ec 13 0x17e1a22f4630bd7ac5b8609712d2c9831c608a0b86cd8648bd18e3045d9e364cd5ace0f627ee5863b36b9864da737e18e12c64c7b0c6e59fb3c6b78c08d18f51c2b68b78cdae6acabe2625845b5672e657d83]
private def s716 := R7 [U a69 0x14f4a960 16 0x1bf0d11825249b8c71963bca71762c67b8779c60df2bc758e993644d510d113737ca7a2a2d252c578eb1932f6a79135e431c4dc3b4a798e37c6b0d12924d48a89b9be29e41cb397732ca70d12365d89a9ee38dab0419af5a4a08fb2965cd1f,U a80 0x19d791b46104d5b0a0 11 0xfe3bc399c62de45847d5f1de4186a8d11ba17e6f93628c26247cbf17238cb3059abe23e4d87f1de6388f8e309eade5a847ca392e27e5fa8215f37c47cbf09b31c839ba09b2fc639073c4cb]
private def s717 := R7 [U a58 0xd5b56119c1316c2247c 10 0x7596a2f45c90608343c6e8a138c3343245087b96a639072cc1166f94e0dd17327e7d9ee09d374c706eace5dc57ce31293ac63a1e5d82cc53907374cb,U a63 0x7359c1f584 10 0x35e0a61bc6f92e1a3326b78d9aae252b1a6e18e0a75dc2e488b6671cef10d1131d443844c750a221d4d37d7304dd290af2f56f16f5ccab9f61d636458cdf43c38c38da324a1c67d8b78cd1b2848d102b82f5bc7187f37d5f]
private def s718 := R7 [U a20 0x36cd4 17 0x27a0979364ed8b2741c23c88d1425c96108d079b4e5dc6b0a785058738eb193f62c2347eb323c4b0a5e2541c29787b0aea9e79a964843ed3d2ac2dc2623ecb92f4334c92fc24c3789f16e384eb,U a57 0xfd 15 0x3645a9922e423a4d4c90b335426e51c8d90d21ea293510f5348e98a6f8538f715e718ef08728e2f45c9d60f726c3dc5b0a7b2e3bcaf87bb6619846c8690f5cc5456f2be53d830b786710e29d770a765c474f75acbb]
private def s719 := R7 [U a44 0x161384f0 10 0xb6ad26147587594d1634f4a494b0c90f618e4d91b10d830b31d62d23ad973563f868d372ce2cec185258374cd58d6182614564b6ad23ad6f,U a50 0x77489681645e1142c0ec 12 0x60ada64c18c5bb160bb1c674db3015db720eb6b363c6c9870b561722ec63b16b3841d672ae62cc98c5872a8a3167ab5eb587aabe0c155c8387095f59d73,U a43 0x197225722f89a2b12a 8 0x1512725242365f87492ea0877a6e292544768df0d13ad0f1f6115136b685390f0fe26d5126a3f4dd]
private def s720 := R8 [U a68 0x65574 13 0x14114d17a3bd6916f2aee1855ceb9c35a4a092e34653c1d2c498e0cbae25a5572c61324a56f37c37ce31633dc55cef4dc1debb97f29e55cfb0c716337d0f,U a71 0x1d31a88807434131b46116c 13 0xf718a44ceeaa226aac892ac255c0c77ec1c9dd5442c559113584ab87e1135c45f559125584ab9320fb5644d5612ae5e85b559125584aba522b21a15043f16d4a4564a085a1070b40ab5a35aee8899aa35e35e4543f08fb0a6bc2d4d55f,U a12 0x18d5c0833c83c1612b 11 0x5b8f305f86759c384a712e1ca3ac7096e9f90f1de1413b4708ef41c3cce7]
private def s721 := R7 [U a12 0x6a5706303d1612b 10 0xe119a147394798ef1ce1c23d43bccd76c78cc490b1ced990e0afb5a6fc8d13f0f555cb115727e739413ac4f49288fa7243c51d211751a63044947aa721eaa494755cc3,U a73 0x8e4d8aa3f89c3c185 12 0x1961d237deb0cb1d61961d632d6727e58ca7c0e13f28deb11c43ce088a9255a4888fb6cc5a4a28eb65c284258773561d6425692223ed5f,U a55 0x4e4cb3f110 10 0x2cc17ade1fc2cd47176068a8a4d45154d454df115115424eb11538c444ef]
private def s722 := R7 [U a59 0x3acde348e03c0e4 11 0x1160b75152513210e4dd4f18122a53c5a457a8a26a898599073349898e17e147514ac9312dcfb05e96a2fe4449d182658454b718a4d4f7,U a46 0x6b5c0255985c148480bc 9 0x5b8a4aeeac8909ea2828482dd0f17e1a24bac635a57c54441d5f23441cc516eb384b8af1de31d4f10f15e1456bcbb89731d4b,U a18 0x574bc5b95a31550 11 0x34e2dc324608b717e3646eafeb38df99f4dc63cbfa0e31e5fd57]
private def s723 := R7 [U a11 0x7f5a871170565483a0b8 10 0x1c267cd985f0d9870ba26fcc496232e8ea7609767cd1a9e14d5eceb0a6a22222978438eb19a7989d94632c57,U a51 0x1a177178225502c0ec 11 0xcb8a48bab2e29d6b30651c33603deb1cb26a38472c8d65c1e24e4908bb24a38d971af17c7f55c4848d84699155d5f,U a1 0x2bd5e4591e498de 8 0x364365752721aab695b06aaae58d4916d52c26e6c8e91c22de62cd996335551]
private def s724 := R7 [U a81 0x35cb8384ec390f8 9 0x28c4d84d8af1464382cc5ca8a2367a94f19a4f84d487943272a2843cb31827a8de12e2be4d53707159cab,U a39 0xd53d0a9280b04c0b8 15 0xb3aae12a1571662e45a9c232476a960c9252708f11ba3b4cd2ea0dd05c298672c4fd0e121611e61a720773b4c104d962334cb,U a39 0x3f5404c0b9 11 0x4d4a69aa0b198b274948b92de618bd0a4a1230c534cd354e506aa9a2727e8b79bb2ce6451d1594d4e1]
private def s725 := R7 [U a37 0x350b82c0f5 12 0x9b4bc8f86a8179312220dd8b0cd26c9d91e0bb93b3b47499a3246c8fe0d919a55c9b9364ec9f14e1511d2668e111f34487,U a53 0x26574580c037942 13 0xb09094342345ba2a16127e3d84b3061f45c8a531455c2ad6330692850ca8a4a28a31d151295348e9d61d66c8156a7a3a5343ac2aca5494ef,U a31 0x304b0 8 0x989671aa3443246a8ab13e668314cd1a23544245c93134cf303b46a8bd4d5093a43f4dd]
private def s726 := R7 [U a58 0x6159d1316c2247c 10 0x1be32c31c6585988b1961586f8e319623bd61962e6639362921ca5a54b2a259d9702ccc916a638df21e41d5f0c926e3ecef,U a78 0x3cccd 9 0xa8ade6dc9f87f18727e4fa0e2e61365cc5b1cb2e623844d9b386378d99e3306a594e07f136af88491d24aa88539074d4bf,U a24 0x3b5505257826108 10 0x68ade66cd98b09cf5cca598612921c3397a384474c9]
private def s727 := R7 [U a11 0x1a971170565483a0b8 9 0x534535db10b6cc534a893558c53421cb1a6acf83854d1894c468d2f53c1bf3124691d1152c54d1a336666d3f0b14d4eb,U a35 0xa9261782e130 11 0xa894127231e66cc18ae93973cb1993534a58a796b06752c504a5aded383b4a594f2de519930b79da3accb0eb29e5bcf36dc33432c669d61a6798869ba36557,U a31 0xa1300b0 9 0x2ee296535570dd1e60b72d23346c921424e957c0fe24c5daae52daf]
private def s728 := R7 [U a1 0x38cda3c91f498de 10 0xa493a2cc5245b8b32bc5d8598bb324584d30ab33c41c798a3a5e6381125b8d318e2ec9b0fb1351e4c50b52b4d5,U a87 0x774a9b56104d0d16c28088 9 0x1c6c78d095972c3f4778628ef1141c6598bf63c3d48491372c264acb5aca853caf08108a63d1d10f3d489a9a282684ac865a8e17e40889b9663da7,U a78 0xc3338e1390cc 8 0x7585a8c99510be6e90f26c72c43dbf30626e10c17ade5f86e90f13622ca7]
private def s729 := R7 [U a40 0x5a548560a8260fd 10 0x1111fc3d8709560d9b6e73c57b1628ad392609e1763c47f1c31565785d5452825456f1dc1111724743b15162cd3b6e2be38462d516ac264888d570c87,U a3 0xd12989c2c13d2e91e 13 0x2c639e1b733eb497b2c6a69412b6b38b29152ce332b1878b069f856cc11e64943749aac2b7827c51b865bc408534d523c7892955c4a547,U a58 0x4456d2247c 10 0x578a70a8b0e59cab9770a8aae21a50d870a8b6650caface2ce1fd7738cbb1af1af61cbb96731c31cdf]
private def s730 := R7 [U a81 0xdf300fc380ec390f8 14 0x2f9772ac3d86f15d6707f176438236cb8ae2ec9728e23a484d7843ace28462a0e23a8f8394be96f2acb0890a8a0de21c55a365382646546894b18ca6a8a3550f,U a3 0x2ecdb3791f 9 0x13b5ac574b59160cf52c544b2a7e4f45a53b49427a5b8e71e653806c1a88333c6a96a0b53cc2848f96735541,U a5 0x4f549420b8 7 0x5bd7f16f3266ec6716f2c25348891e1922d43f85f11e20ca3]
private def s731 := R7 [U a41 0x204bc2a1113f0de 12 0x479771970b49be23d6f0ceab85348f13e2bd370b18cd1922e475b8e6bcab83ad6f4dc386d596f59c8703c8b523cb7,U a18 0x34cde350c82c4ba31151 10 0x15d31a10d1b44bc375a42969285347912a6a8c11514bc9114943c3bcb504357f534b592f1592da5ac5a90f30521,U a12 0x42d1e2c0cd3cd2a 7 0x16d3d4728ae9da1592964bd5720e9a925]
private def s732 := R7 [U a26 0x10b3acec3d0e2 8 0x2e56521a1515bcaba6a1253142ac9b1a615657d3535443464cb59632de55d35135494bd,U a33 0x33cf53f8ec 10 0x62ca482b98b2ea525c136629e424424a78ae21253c6709db46346fb94f09d5f092a121a29d8a09611da3e54f5445346e8558e393e2b85589f09cc50849a234cb7,U a29 0x32ced 11 0xa5aae3be6ac3ae308773562e4991152152f135304454e912f12f12955d4d12f52cfd]
private def s733 := R7 [U a71 0x16107434131b56116c 11 0xc718710c5988b0b30b6e98849131f618ebc9a183cbb0af18e26e3f8bb6ac32c5983acdf1962cc430fe2ed9709720e1766395747c21c3d55718e4dce3,U a35 0x265782e130 13 0xf305198642c498f363c5049c8a693963c5708599619c7990e57c3cc16a32cb3b9e83c4794f15c30ca790e0e64f8bdabeab81e6c7ace55ca7,U a50 0x169501152c0ec 9 0x729b334a628baada2f23b42f6b597945437cbca62a893905659537cbc8ed5341b2b19750ed54541]
private def s734 := R7 [U a47 0x2f191612f94e 11 0x8f8ab91f17e43c544c73744843c4c10a12cc424909bad0831c8f8bf375af0cb1cb1511144f94a1ea5988f9d62123a4a49bac28a088fa92bb89e9490dd54507,U a54 0xdf440cd390f0 11 0x419a243865cb78ae1fc770439a22654709a8ae1a25ac431d31fc28a84911226b7875d6b14a3451f15151cc70c710e2bd0706f0814249f0c70cd274a7,U a25 0x10926088310d4 11 0x3f867c4b23ce513a2d4e10b913b2d4d504d49293d3d49d9aa608c919f3664ec60ca38931bcd1]
private def s735 := R7 [U a58 0x1b51356c2207c 10 0x718264284879622a441caf20cc70628d137c37c37464b0651cc71c6598314649be2cc9b0dd19243ccb,U a53 0xf13b975580c037942 12 0x31c8384b89f1962ec46cab07b1063465acab12c1ec5d88308d770458961161bb162362f89f91b21c72c2ec608b934269c7b9c72ad63,U a14 0x1414fcea 12 0x15a5a8af14e2dc6c8b585796e3ccd31ba2b23745c8b48bd1fa58c51c5f11d1dcb51a62dc16626c7796a5784d8af2ecd5]
private def s736 := R8 [U a34 0x264b82a158 10 0x79885a5e57c3cc87076a122bc8e86c8ce1f65182b9e632d7703cc936ac68c18c4389374cd59760f33543cc6c9724a5830f942da7,U a56 0xb1380cc 10 0x2e66e9370a09760f726e5a8bb1726a8a593716a21a2948aa1e688a594121e669c609b9ba22a879a20b54dc6e90f314eb,U a69 0x705a8641784ad60 14 0x2ae59c524ab8811496b45e8ab967102292d68bd7be0d1492ae2ae5244514914909c5244581c5e94a1de2921de13c0e6b45e90e30a5b4615c51572ce29255ca51971de43afa445711132c62c644c44c44dad10224a5cc40892b5af7c1a29250c524a184e24a228bd2941431de04c0e6b45e90ebe889b8a4456516d1deac90388117a19b069038bd2942f440ab23de2f440840bf6b28e29596b54d]
private def s737 := R7 [U a58 0x175580cb288b6379103f07d 12 0x41e4c898b4241ca487e20e5247f0492ce3789b86f296578a28b92c229a9b8a305caae4dc9b18e26e579be145252538af20e658ef,U a52 0x6c4982b0c06496a5099c5d160 9 0x46cc4841ca95ec2d6ab9392c69a8ab9473bc51c8e91f236a88b383d86353c366b1b4613921a3384954f10e1deb198e41d6b0f722c83,U a12 0x1716303d1612b 8 0x18a51c51def0c892155c1daabace51d3b14714b55ceb15720e51d9f]
private def s738 := R8 [U a72 0x1854a960 14 0x599f65ccf720e0b79ee41c6397617e598a37ac48443c38aa20f71ea3c4888df54437d892a4172a2a6a3f5b31c73ce27ec39472ce41c3dc4fd871c759c83c0e0f523e41ca926ad987d8f588c470fb2e6cb8ef,U a40 0x224a85609832111300fc 11 0x1660bc504688b917dc70f11d633490b5e1721badb8172ee1c25b424d510b5b6e302e1abe358375b702e5dc57c6b08e14d13166b386a8b90d5172708f50a92a2374688b93c507,U a39 0x3d4a9280b04c0b8 10 0x1822f428eb39912b26882545898a7084a9b21470d62555909559c589a60e1564438345692fe6acb132c21cb3]
private def s739 := R7 [U a26 0xd73a8d43d4e2 10 0x1f45349a9222ee2a252d832de232a385f92657855dc132a2323147ead228ca504997e2c4978611c11dc26e629195a44649a946848cd,U a51 0x4d09179221502c0ec 10 0x548d91351229884b8a918215225c608fa2451d07b8b324232545262474b908e9e23646ea120ce11c7b8a18c5152558b317e2dccd,U a58 0x4e574580cb288b6379103f07d 14 0x2cea296919a86907222454345091ee13545444d4d37c2bc638bb3ac718ef]
private def s740 := R7 [U a8 0x260b86616856108 9 0x52cdf97f25e47cff834c6590e53c3bcd99d69f830c698698761d648423c36a78b19de4bd6f00b8574fdcf,U a58 0x1e5611b41356c2247c 10 0xdf0c93acaf05b0f517244c831466386482846e90f2945c88792923a4c4b531c9b0688c93dc57c7a9311c663966192374cb,U a28 0x685785c4b0 12 0x30469874bd60ee0dcabb461a230c669150cb74c799a383c8f07986e05cab8378c31f62fbbe6bc5ec0cd17a34c8f69c65b3664d67]
private def s741 := R7 [U a81 0xb9394f8 12 0x45559252494a19350b4a3a4d54927224a2d423a5a92557cbf08d9473046a8899b23453709e9b23445152512544458c5d95f1724451b5040b5474c11a2354fb,U a74 0x5f5603c09c6156c 8 0x44c37caf14e14e2bcbb1f61da3ecb3084b3e53ca3053caf5dc4b8b796341c166578df51c2cc398bb31ceb,U a37 0x2e4a0240b0350f4 8 0x12115f25e2beb791f0993e4d913d26a7486c8a914604f274548a328464813cc3abe5bc9791f2d4e1]
private def s742 := R8 [U a16 0xc1270ba2991e310b0 12 0x27e4583705b86a41c798731063f84c9760bb4dcb090d3644dc869ba0a71cc459a20d98ef22c5edab1acc1841ab605720c4f8772ecd5,U a59 0x3249d2a8b83f8e13c0e4 12 0x3348491d06ea125148ebae14f71cc393728e2124c44a51d7040ecac9255f453c53cc9b6e106eb93778c5348a94567d6913129225cc39c726e14f61c9bad275c4b086a3a4c511,U a53 0x5d4c137942 11 0x84ada314bd9ca2224e48d93d2ae778425572de58c9c8d90b590622c5d8ab16b334899ca0a118aab9deaf8668b91de364c9]
private def s743 := R7 [U a3 0x2c49c2e8d7340da3791f 8 0x31e5bcbf0bf18c08e18cbf15a9a85a8c917a2fcef09515a284b70c91691922965346f5745acae916494c5,U a36 0x5c4812c0a0 12 0x66c47d4b2b6156c9816b09626da737eaea82242a382d49290ea5b3e2ba55ca3898a96bb8a082c5411672629e86c92152cb9097a8252c9e93a4a563,U a81 0x334ed390f8 10 0x55c5b872abe5f85a8ab97ea58898478b94448fa820991775045649c93f17a5a96e55c1fc5d92e59d0f]
private def s744 := R7 [U a18 0x9b2f94e31551 10 0x24a10d5652f28e524435410b29413f45450d0c52b26eae22b24849793710d504a4b4e21a3f46eb7221a14b504fd1ba575cb,U a64 0x1722f9844a960 8 0x2d2e18b4b361deb98578b31c63bcfb0c743c66cbe8dd0c71deb9863a1e3ec386a0877877b22504fb0bb18e8787787338631d7372c99,U a72 0x2fd844a960 14 0x7d94e31c5f90f38c344f11da26a748ef0f11da3a40fe538c721e2fce31def78768e90bf21e718ef72c21e718f11d23bdb903f94332e718f11d23bd71]
private def s745 := R7 [U a2 0x15f45ce6 8 0x26a4f4ab86486396ea68bc9692c227eb59570b498a3454d3542ee57857afe192464a3ade4fcf3,U a40 0xf33b0f0304fc 8 0x27a47455cbb8fe296524bd95f2a428c55c8f1253542bea6a0e6286889291b1a4dd9395446845bdbb27224a4357714e41d35,U a76 0x3b4f0 10 0x668dd23e41c10e27cdd1ca10e25c4f84399a879760a51727884c8c123a1a28f9212226e8cd31c474908dd16a43ce3]
private def s746 := R7 [U a5 0xb14f149420b8 10 0x5183c99627a978418cb05f1961b80d9fb0be20c6588e1dce112f0be1dc659ca1964bcf5,U a81 0xd3330ed390f8 12 0x9726e2c44c8bd2fc264af17619b2c44c8bd1bc2fc598af1622645e90e1763d893,U a11 0x199561483a0b8 8 0x1f632c196458a315c1e6458bb1a724c770f329e47c242a7a5e438314770eb32c7d92e1e624a32d3f21e4bca7]
private def s747 := R7 [U a23 0x14942538 11 0x13d68cca8b52f2504688949411af4f55d0a116a34c1e4d11593544c4c91e6908b79832e6a88889412624f54b,U a80 0x6d19c131845b0a1 10 0x57c2397e3bc47c7a9ba354374518bb1d6638878dd1aa2be4748d87f286639c60e321ca78eb2266f8899ab2e650ccb,U a73 0x584346d59c13184 10 0x31c598af0fedf82bc2d48d98e35b560fe10d970eb1ab172638ef1968f8768dd12918e7597618e3bce3,U a81 0x4e4f9 4 0x1211452b2598e3]
private def s748 := R7 [U a54 0x35cda328c8384cc390f0 10 0x9fa8e59c7b8b713d29a47c869095044548890921a9b8438b72ceaf84186b166a590f,U a41 0xb53f4de 9 0x9ab065bc431671fc11e43a3e5788688f11d2648894e28e0561eca70ed93a278274668a21bc648fe3acb7,U a41 0x534cb2d9103f0de 9 0x2126f8af1de1be2bc7790e4dc0fe2621b95222a4c49d151212518a499a2d228caf29c1ea7a4490eb6043b466a9a1f4c7,U a45 0x2e4f0615726a089268ac5814e 8 0xfb334688cb1452c6748f510f3ac51cdf]
private def s749 := R7 [U a34 0x6922169260b82a158 11 0x1563cc3785588f10c3587c8f315c15c378fe06f69c4657747c1466a8ed2ec16315c4ec6f69ceb8b1a5eb783b4cd23a4250b,U a26 0xd53d4e2 10 0x4741e71fcb797e17c4b0af0af7b4771410bf10e578a594929a8e9315a42bc10e5fa3aca829cbf0be23cb9,U a58 0x615b41356c2207c 9 0xaf0a331c1a2314df0991421326e84c992638324c741cb30b326c20e31cdd19243ccb]
private def s750 := R7 [U a11 0x71570565483a0b8 7 0x1350cd76c4d5b321c21c4b94d08e90e9fb3e0e122c518438970ee5d83b4c124a69a9e14e1824948b0a728c2fcd30cd2ed3b,U a40 0x1432656053110300fc 7 0x46c2c6b987f5b458cbd96d0f165ca914729e4e4b1a6a28e23e75cd7ace58d51,U a11 0x6a5e05c1493a0b8 9 0x9711d0f32ae468294a712e589413ac5743f8ab93f2a4af8ae9c25448715130c5454f,U a73 0x1ad2e8fc290050d19d13184 7 0x16730e5f8a722c29c2fc8b047296299961be29c638638cb14e3086f91a1dc9b]
private def s751 := R7 [U a39 0x3f4a94c4b8 13 0x558ed10d19a324629c21366c859ca3aa21093c4b796155c9093915118226a989772126c86e9da1672ae5cc9e94d21a694c292a21a62935384c3,U a14 0x43d314f8ea 11 0x3125e45e4fd0bb18e3f454ad23026c8b49ca14f2d68aab22ae3645ac7d8dd1aa7ea6a2965a430c689caa091d,U a24 0x1515257826108 9 0x670ae1c2438c99b72de3265bc7d16f285791413a4069956c387f2de3b8573145a531,U a40 0x264fd 11 0x2ae1c51b222548b51821254d4a89e2132444dd084a6a544549b222223ceb]
private def s752 := R7 [U a21 0x15350149 9 0x2622fa5bc5d5614744dd4d0b69a28a88c9ca1863765796d05198325e4d86f23eac8c19bb4ecd5,U a46 0xfd484bc 11 0xe9314a88b69594e4a08ab9392a29a90925c21c2a2a39872ee4b93e1827783b47294625cb7,U a8 0x264a8220f33b0ee398e256508 10 0x1e723e65c2ec698cb6ccd1813ab6a785d8cb1a6b18588bb1092a2518d34ec1e4304b104b28cc3,U a21 0x1235795250149 9 0x6ab461aac396a13b354648ca9b130e2d46499a618182ce9af23c629a223a3f579]
private def s753 := R7 [U a35 0x89564a8261782e130 8 0x3b46487699a1e63b4d10cb19a25226a5c96f30c5e8f9394434dd,U a49 0xb1424f856148 8 0x504544a6956284344849413842ace514d24a4d4f114914314368cd89a21e28488f911504dd,U a3 0x29c9c2e8db3791f 11 0x56c598778ac8598cf534a5b1618acc9560ef5bcc593a0ef494a08a731c2c62f4cf3c4314d5,U a50 0x505152c0ec 8 0x7717725c438504d897914c3b5db59c18ab18708c559c60cb9b2e5383b5970ed5dcb7]
private def s754 := R7 [U a46 0x1c1255985c148480bc 10 0x2dc1de9b8b715780c2707e89b31c5f8b71ded7843c5a98e2dc5f8af2cc3bc578be2be59d07,U a12 0x52558421623c92a 7 0xcf92127a4c43747691527a8884f4eb1092da618af33e978468b125e2ba3b46e93d504f3,U a61 0x2ac804d8c92e0ed3f0c03e0e4 12 0x2be674c58d611c5a51f26210a304b309b1666e82d5e909911451d7134431257de908a4a8a1,U a28 0x1795c4b0 9 0xcb0de1fc6acc9a5e18234c6192f0fe3b81fca719b2f6ef8be0eb2dce790b13e1fc3b8c199b17daf]
private def s755 := R7 [U a17 0x16d5d1315a1085e15852140 8 0x774bd197654b88e7b0607db9ea89752d2a79591712425a549,U a18 0x143488bb31151 9 0x34c31aa242c8c8a8a6a0a95a434c688d55450d1511e27689a96b05e9a63446ca4a4bce5,U a25 0x89310d4 8 0x2b25c8858ed17a7a83cc8596a2f51d0bd4ec1ea689920839ca454b115929641cb517a324e1,U a83 0x444fc 10 0x9765c571765bc638bf00dade15c498b79967a815cb79967282c617ade15cdf,U a53 0x1594216137d42 3 0x1c233438cf5]
private def s756 := R8 [U a38 0x2e0b0 11 0x27a3446c86e83f89f146304d93d47d8ed1350d90a311e4441562c4d4c50d915717c3f88f264a49c2618f3,U a45 0x6a5cc610ad5814e 12 0x1e243ca0aa2564b0ade20e59c3ed4726ebd8262a8ace1dea7b161775148aae61d212e6fa9614e1be494bbade2ed63,U a67 0x1a9538bf4a960 9 0x4d4a089baa212e31dd70eb13738c38c5d86ad58b993710f26e1a8879371840fafe18132c5d8b32345c8fb,U a82 0xa12fcac358b8 11 0x14b14b2d20eb31d5f2fc27a66a1e4dce31f60d938c7d9ba29e4f4869353a42d4ef,U a28 0x5a4a84c5605c0b0 7 0x2e2ba884ad245470cc98730bd99320c659d607f16623d7b30d51]
private def s757 := R7 [U a18 0x2252a5bd5a31550 8 0x1570c3ace55d8f1d31766ad0f1de14b0ef1f6e992629c31cbb10d65d2f,U a14 0x1682c95a531304f8ea 9 0x8a9a220e6285ac368a4b3e9f88f2cc4342bcd51a2324b70d927e3e44794e29e43cc7,U a81 0xa1358b8384ec390f8 8 0x26e5a8dd04d966878539560ab4747a8cd304474669721ba43ccb,U a17 0x53d5952140 8 0x216da858d652f256ca8a1a0e653c4d8d390d58cd512f296484f1,U a14 0xc9535304f8ea 8 0x1a6a38af07e95b3064789b53c878ef]
private def s758 := R7 [U a82 0xfd4e0b9 8 0x5451d1695649885a51d09c982989c63bc748272719822de23c4e8b9334eb,U a76 0xf1 8 0x11d1724244fccd2fc0e32d4c75042d4334bf17638d370e50c52ecfb,U a36 0xb92a0802c0a0 8 0xa38c386f09eaf8a382d88b1a63789e89eb78728a39c29780ddb712e5bd1f,U a58 0xf93b0e437d103f07d 6 0x832824dca58a094b26e59870c830830b6d79411594dcbb,U a39 0x244ed4c4b9 6 0x2de618b096f32c2de55cfb16a66855d6f2c22e4e1]
private def s759 := R7 [U a42 0xef3b0df3c8fc 9 0x2a28488929217e31c511351872e6dc9a721c17369db914960c7517d2e6ca88f8c70c717e47daf30a41d5f,U a17 0x3cd41 9 0x13230455cb315e2ec6c89e8af1766a8579a22964f4d3,U a8 0x3dcce3b4ee398e256508 7 0x3a269ccc8a69490c12ba9aafa2fa574b90aea6ab7929,U a32 0xeb368e6 10 0xdd09aa124ecd505453d29a3f4c31632ee2a2989da1fa5a90933430cc9,U a53 0xad26174580c037942 10 0x949314348a8539090cb53d1d29a7085b86b0be32c539be14e2dce30a7a3a494ef]
private def s760 := R7 [U a58 0x3f5106159c1316c2247c 10 0x668444dd19a324bb1d611d29e4dcbb11d23e599ee29c1ee518af14e6f8ef,U a22 0xa331939 8 0x30c6c9bb3262b21b29d8929213350706712e1fd2f0eb28c2a250494921334f3,U a12 0x9b21909290f4308cc3cd2a 9 0xd326a7a8578c35642be32476ac655ca8a7617a5445a8ed4c42c42d4a114e37509,U a12 0x6357019c823c83c1612b 9 0x163292504a587a8e14fc4fcaf9de43c3cc87870a7e7384854d27650507,U a42 0x3b4df3c8fc 7 0x2be6f8bf20e35a41c5f8ab8bf20e39ac22d252d450568991fcc7]
private def s761 := R7 [U a30 0x3b8e23c8ea3d0ec 15 0x1112ce5ccab94d2f641c44460b322226c98907d3249c8534c9272b68b1977334182664544d91516249c98644531,U a72 0x161 10 0xbb1512cc38c878bb166db8a495127ec38638df21eab8a893f59ccb907,U a18 0x199570bc5b95a31550 9 0x52c4985731e5fc3f89e907222544a494b2ae878839412a252cef,U a67 0x53cbf4a960 9 0xe31de1b233477bae13738c38c616ac468879375fc494a08d15a43bcfb,U a12 0x21781a8631703cc3c1612b 9 0x3d4988cd21c3353b073ace51caf95e20eb18b19d615751cc3,U a79 0x4e4fc44185 7 0x31c778599be8494f0df1c6898f5]
private def s762 := R7 [U a85 0x2b4c03c0cc2f0e4 6 0xd615d3706b0ae65c8f92e11a0dd26d6d2a24d4f7,U a52 0x3059d5d160 9 0x1492f61db1572ced990e62c23eb388a4158c6ab9d6a887598a2ae5acef,U a37 0x3acf2244b0354f4 8 0x14d30d6326209c96a3553d29a4d4e106a8e14d509,U a59 0x34ce03c0e4 10 0x1070bb969294a690731c2a4cb1f61453f47d9ba14632cf5,U a25 0x34d09314d4 8 0xb08b110f1bc22c4987887921e518ce16f664d58c112a5941c44786b49487,U a15 0x318da328d2378c8 9 0xfb3162fa47853cbb32e51d37169434ad0992524ec5e9720fe6acbf]
private def s763 := R7 [U a58 0xfd441851316c2207c 9 0x2cd6711b4dcbb1d61511ca46d472ce6f8f71de15e26ca7,U a6 0xd55646820098 6 0x8759c30c43aea08b30ca788752c35521,U a33 0xa92f0ed 11 0x39e1fc3989b146798bd1862f21860d5670f31da30d0d0f3186629a21f2668d9,U a4 0x1595215038cfc3c0e83d0ec 6 0x10e6989a9494243226cc870539ba34cc35441b2a69492724d563,U a38 0xb9354fc3b0b1 6 0x5f10b0cd2422f8908ee7a8558bb0ee17ce1,U a71 0x585e5135b46116c 9 0xdf65cb78638bf1de22ce30ef13632c7188b14c38c41ccb74c898b3]
private def s764 := R7 [U a4 0x15138cfc3c0e83d0ec 7 0x2d655c564a59492628888a8c31762ac29ca34bc34d4d,U a53 0x1375114a540ca584c037942 8 0x5dc316b191d1153ac7084396342557060aae58d3d,U a63 0x1617f1b47319c1f584 8 0x1b237c7f07f1d21f6758d95bc5d91f1513563465bcbfac650ce3,U a33 0x2f4ed 9 0x2e4d11ba334282524a793f28c2de6ac9d97b28cab8c621cc9,U a18 0x2255b31550 7 0x1572ce478af1772ce8784d9354bc4dc20ecfaee43cef,U a78 0x33ce1390cc 6 0x4d8a30a352caf8a595f2fc2050f,U a30 0x6b50c5c0e33c8ea3d0ec 7 0x2ee60c23cbb17729d630bb57c29d4b]
private def s765 := R7 [U a82 0x26d2a2f8ac358b8 7 0x1ba56438c74a621fa75872a261ba8e8b9,U a9 0x42559261483a0b8 6 0x18658c38462a761629a830c57076a494b,U a58 0x3b4e437d103f07d 7 0x6589b06f1522f483176638a589d28a4dcaf,U a3 0xd12c53d2e91e 6 0x56c2a43ccc516eb38b582f9e6b7947,U a72 0x4ad60 6 0xb48fb50c3556d0df3f432cef,U a58 0xca288b6379103f07d 8 0x1a2314222424b30e92bc454868a6b9a6e45356931429a3e4b3344df,U a74 0x2fd60071b40d04c6116c 6 0x1c733e62c2fc578ef18e75913]
private theorem cube_0 : ClosedState (cr0, cb0) :=
(B 152 (B 114 (e1 s182) (e0 s135)) (B 132 (B 110 (e0 s27) (B 146 (B 116 (e1 s121) (B 108 (e1 s321) (B 120 (e1 s226) (e0 s14)))) (B 142 (B 120 (e1 s146) (B 108 (e1 s496) (B 112 (e0 s728) (B 106 (e0 s15) (e1 s78))))) (B 138 (e0 s29) (B 174 (B 154 (e1 s477) (e0 s142)) (B 86 (e2 s723) (e0 s246))))))) (B 112 (B 114 (B 103 (e1 s444) (e0 s329)) (B 138 (B 174 (e0 s745) (B 90 (e1 s300) (B 104 (e1 s466) (e0 s315)))) (B 174 (B 90 (e0 s517) (B 108 (e1 s242) (e0 s122))) (B 142 (e0 s463) (B 154 (e1 s685) (e0 s311)))))) (B 142 (B 110 (e0 s583) (B 108 (B 92 (e1 s730) (B 77 (e1 s708) (B 82 (e2 s753) (e0 s202)))) (B 103 (e0 s143) (B 106 (B 92 (e1 s626) (B 77 (B 76 (e1 s551) (e0 s7)) (B 87 (e0 s743) (B 82 (e1 s244) (B 57 (e1 s606) (e0 s519)))))) (B 105 (e1 s712) (e0 s606)))))) (B 92 (B 157 (e0 s258) (B 177 (e0 s653) (e0 s269))) (B 157 (B 87 (B 103 (e3 s765) (e0 s121)) (B 77 (B 115 (e1 s288) (B 121 (e1 s347) (B 124 (e1 s114) (e0 s62)))) (B 82 (e0 s561) (B 103 (e1 s729) (e0 s260))))) (B 103 (e1 s459) (B 114 (e1 s256) (B 104 (e1 s334) (e0 s34))))))))))
private theorem cube_1 : ClosedState (cr1, cb1) :=
(B 99 (B 117 (B 93 (e1 s254) (B 97 (e1 s328) (B 73 (e1 s564) (e0 s548)))) (B 121 (B 89 (e1 s323) (e0 s298)) (B 115 (B 163 (e1 s127) (B 135 (e1 s98) (B 171 (e1 s437) (e0 s255)))) (B 119 (B 105 (e1 s181) (B 85 (e1 s286) (B 81 (e1 s504) (e0 s113)))) (B 125 (e1 s304) (B 112 (B 167 (e0 s764) (B 163 (e1 s218) (B 171 (e3 s763) (e0 s195)))) (B 118 (e0 s177) (e0 s241)))))))) (B 85 (B 91 (e0 s416) (B 131 (B 157 (e1 s418) (B 87 (e1 s627) (B 97 (e1 s529) (B 197 (e0 s482) (e1 s648))))) (B 163 (B 157 (e2 s730) (B 87 (e0 s746) (B 167 (e1 s636) (e0 s328)))) (B 83 (e0 s424) (B 75 (e0 s178) (B 59 (e1 s670) (B 51 (e0 s225) (e0 s707)))))))) (B 71 (B 115 (B 75 (e1 s681) (B 63 (e1 s566) (B 51 (e0 s660) (B 171 (B 105 (e1 s763) (e0 s212)) (e1 s460))))) (B 163 (B 167 (e1 s506) (B 157 (e1 s603) (B 67 (e1 s525) (e0 s66)))) (B 131 (B 183 (e0 s308) (B 171 (e1 s604) (B 63 (e1 s542) (B 231 (e1 s579) (B 51 (e1 s594) (e0 s107)))))) (B 171 (B 112 (e0 s95) (B 114 (B 106 (e1 s255) (B 134 (e1 s120) (B 183 (e1 s262) (B 120 (e1 s342) (e0 s323))))) (B 118 (B 67 (e1 s593) (B 83 (e1 s229) (B 59 (e1 s441) (e0 s80)))) (B 117 (B 102 (e1 s292) (B 122 (e2 s759) (e0 s272))) (B 120 (B 67 (e1 s489) (B 83 (e1 s282) (B 75 (e2 s752) (e0 s232)))) (e1 s556)))))) (B 179 (B 151 (e0 s472) (B 143 (e1 s699) (B 167 (e0 s104) (e0 s183)))) (B 203 (B 83 (e1 s465) (B 91 (e1 s209) (B 67 (e0 s596) (e1 s630)))) (B 91 (e1 s153) (B 75 (e0 s408) (e0 s740))))))))) (B 106 (B 91 (e0 s401) (B 115 (B 87 (e0 s455) (e0 s23)) (B 163 (B 87 (e0 s655) (B 167 (e1 s455) (B 47 (e1 s424) (e0 s407)))) (B 75 (B 171 (e1 s582) (e0 s86)) (B 171 (B 131 (e1 s765) (B 59 (e0 s240) (B 43 (e0 s373) (e0 s701)))) (B 131 (B 157 (e1 s464) (B 87 (e0 s662) (B 197 (e1 s679) (e0 s524)))) (B 59 (e1 s706) (e0 s99)))))))) (B 92 (B 118 (B 102 (e1 s162) (B 96 (e1 s618) (B 84 (e1 s447) (e0 s414)))) (B 122 (B 98 (e1 s99) (B 143 (e1 s207) (e0 s93))) (B 138 (e0 s681) (B 146 (e0 s98) (B 158 (e1 s557) (B 154 (e0 s417) (e0 s253))))))) (B 134 (B 91 (e0 s393) (B 115 (e0 s525) (B 163 (B 183 (e1 s372) (B 239 (e1 s711) (B 211 (e2 s750) (e0 s196)))) (B 171 (B 183 (e1 s283) (B 225 (e0 s750) (B 211 (e0 s727) (B 253 (e0 s723) (e0 s534))))) (B 203 (e2 s746) (B 83 (e0 s641) (B 179 (B 151 (e1 s206) (e0 s181)) (e1 s177)))))))) (B 148 (B 43 (B 115 (e1 s115) (B 131 (e1 s450) (e0 s119))) (B 29 (B 197 (e1 s327) (B 183 (e2 s737) (B 211 (e0 s721) (B 239 (e1 s476) (B 225 (e0 s569) (e0 s538)))))) (B 120 (B 183 (e1 s278) (B 197 (e1 s263) (B 211 (e1 s568) (B 239 (e0 s678) (B 15 (e4 s761) (B 64 (e1 s281) (e0 s44))))))) (B 64 (B 183 (e1 s295) (B 197 (e2 s720) (B 211 (e1 s660) (B 225 (e1 s601) (e0 s622))))) (B 50 (B 183 (e1 s376) (B 197 (e3 s760) (B 211 (e1 s690) (e0 s224)))) (B 183 (e1 s484) (B 197 (e1 s446) (B 211 (e0 s644) (B 225 (e0 s498) (e0 s396)))))))))) (B 120 (B 101 (B 87 (e1 s349) (B 142 (e1 s575) (B 132 (e2 s731) (e0 s290)))) (B 96 (B 98 (e1 s280) (B 104 (e1 s189) (e0 s45))) (B 121 (e0 s439) (B 81 (e0 s92) (B 131 (B 66 (e1 s574) (B 76 (e2 s760) (e0 s211))) (e0 s126)))))) (B 176 (e0 s193) (B 131 (e1 s619) (B 171 (e1 s535) (B 163 (e1 s754) (e0 s293)))))))))))))
private theorem cube_2 : ClosedState (cr2, cb2) :=
(B 152 (B 148 (e0 s636) (B 99 (B 171 (e1 s696) (B 163 (e1 s313) (B 151 (e0 s625) (B 179 (e1 s416) (e0 s325))))) (B 120 (e0 s450) (B 134 (B 121 (e1 s173) (B 151 (e1 s552) (e0 s575))) (B 92 (e0 s273) (e1 s505)))))) (B 112 (B 116 (e0 s643) (B 158 (B 159 (e2 s735) (B 151 (e1 s413) (B 163 (e1 s358) (e0 s235)))) (B 151 (B 134 (e1 s751) (B 92 (e1 s156) (e0 s77))) (B 165 (B 99 (e4 s757) (B 97 (e1 s350) (e0 s287))) (B 172 (B 67 (e1 s94) (B 88 (e1 s311) (e0 s116))) (B 88 (e0 s383) (B 179 (B 67 (e1 s298) (e0 s313)) (e1 s757)))))))) (B 117 (B 99 (B 95 (e1 s195) (e0 s63)) (B 110 (e0 s637) (B 104 (e0 s69) (B 100 (e0 s332) (B 108 (e0 s608) (B 98 (B 95 (e0 s470) (B 91 (e1 s360) (B 93 (e1 s297) (B 97 (e1 s458) (e0 s349))))) (e5 s762))))))) (B 157 (B 87 (B 95 (e1 s344) (B 158 (e1 s302) (B 144 (e1 s615) (e0 s37)))) (B 97 (e0 s572) (B 142 (e1 s544) (B 82 (e0 s367) (B 92 (e0 s356) (B 77 (e0 s134) (B 95 (e0 s742) (e0 s430)))))))) (B 142 (B 159 (B 120 (e1 s759) (e0 s20)) (B 163 (B 94 (e1 s499) (B 193 (e0 s663) (e0 s54))) (B 171 (B 166 (e3 s757) (e0 s40)) (B 187 (e1 s409) (B 131 (e0 s505) (B 179 (B 165 (e1 s240) (B 160 (e1 s287) (B 158 (e1 s202) (e0 s64)))) (B 151 (B 185 (e1 s92) (B 181 (e0 s755) (B 177 (e0 s492) (e0 s465)))) (B 165 (e1 s701) (e0 s380))))))))) (B 167 (B 97 (B 166 (e1 s692) (B 94 (e1 s523) (B 76 (e0 s744) (B 67 (e1 s703) (e0 s645))))) (B 92 (B 144 (e1 s247) (B 160 (e1 s755) (B 140 (e1 s116) (e0 s8)))) (B 87 (B 99 (e1 s474) (B 105 (e1 s354) (B 110 (e1 s356) (B 104 (e1 s731) (B 100 (e1 s598) (B 106 (e0 s331) (e1 s689))))))) (B 99 (e0 s542) (e0 s108))))) (B 97 (B 172 (B 67 (e4 s764) (B 148 (e1 s677) (B 166 (e0 s218) (e0 s2)))) (B 182 (B 148 (e1 s294) (B 67 (e0 s757) (e0 s47))) (B 93 (e1 s227) (B 173 (e2 s722) (B 203 (e2 s761) (B 213 (e1 s530) (B 83 (e1 s453) (e0 s182)))))))) (B 92 (B 172 (e0 s150) (e0 s180)) (B 163 (e1 s700) (B 159 (e1 s663) (e0 s154)))))))))))
private theorem cube_3 : ClosedState (cr3, cb3) :=
(B 99 (B 117 (e0 s167) (B 112 (B 158 (e1 s363) (e0 s43)) (B 152 (e0 s207) (B 167 (B 116 (e1 s345) (B 125 (e1 s179) (B 98 (e1 s440) (e0 s30)))) (B 142 (B 158 (e1 s384) (B 163 (e1 s537) (e0 s266))) (B 102 (e0 s24) (B 172 (e0 s342) (e0 s532)))))))) (B 83 (B 105 (e0 s111) (B 108 (e0 s718) (B 112 (e1 s595) (B 117 (e1 s483) (B 102 (e0 s173) (e0 s445)))))) (B 91 (B 163 (B 159 (e1 s329) (B 168 (e0 s752) (B 174 (e0 s158) (B 144 (e3 s752) (e0 s301))))) (B 143 (e0 s611) (B 173 (B 183 (e1 s479) (e0 s395)) (B 183 (B 133 (e1 s88) (B 23 (e0 s590) (B 43 (e0 s292) (e0 s251)))) (B 133 (e1 s408) (B 43 (B 203 (e1 s567) (e0 s490)) (B 73 (B 181 (e1 s367) (B 159 (e0 s642) (B 157 (e1 s386) (e0 s114)))) (e1 s456)))))))) (B 95 (B 155 (B 98 (e1 s166) (B 80 (e1 s760) (B 116 (e1 s246) (B 53 (B 188 (e1 s142) (e0 s51)) (e0 s11))))) (B 187 (e0 s300) (e0 s536))) (B 87 (B 155 (B 81 (e1 s510) (e0 s115)) (B 131 (B 163 (e0 s747) (e0 s449)) (B 163 (B 67 (e1 s353) (B 43 (e0 s523) (B 51 (e1 s659) (B 59 (e1 s562) (B 27 (e0 s276) (e0 s217)))))) (B 187 (e0 s352) (e0 s698))))) (B 101 (B 131 (e0 s604) (B 75 (B 187 (e1 s421) (e0 s347)) (B 187 (B 163 (e1 s578) (e0 s162)) (B 163 (B 167 (e2 s751) (B 117 (e2 s726) (B 217 (e1 s359) (e0 s48)))) (B 195 (e0 s346) (e1 s694)))))) (B 105 (B 75 (e1 s610) (B 155 (e0 s341) (B 187 (e0 s577) (B 131 (e0 s384) (B 163 (e0 s268) (e1 s649)))))) (B 97 (B 131 (B 104 (e4 s762) (e0 s259)) (B 155 (B 151 (e1 s391) (e0 s91)) (B 187 (e0 s429) (B 163 (B 100 (e1 s134) (B 112 (e1 s187) (B 104 (e1 s524) (B 106 (e0 s510) (e1 s632))))) (B 195 (e0 s377) (e1 s669)))))) (B 67 (e2 s755) (B 75 (e0 s117) (B 131 (e2 s734) (B 59 (e0 s209) (e0 s591)))))))))))))
private theorem cube_4 : ClosedState (cr4, cb4) :=
(B 99 (B 167 (B 112 (B 174 (e0 s703) (B 180 (e1 s467) (B 165 (e1 s249) (B 177 (e1 s534) (e0 s189))))) (B 121 (B 105 (e1 s749) (B 116 (e1 s216) (B 106 (e0 s739) (e0 s392)))) (B 117 (B 100 (e0 s704) (e0 s545)) (B 116 (B 132 (e0 s732) (B 102 (e1 s486) (B 92 (e1 s473) (e0 s3)))) (B 108 (e1 s683) (B 110 (e0 s340) (B 118 (B 105 (e1 s301) (B 104 (e1 s279) (e0 s215))) (e1 s624)))))))) (B 155 (B 112 (B 151 (e1 s550) (B 87 (e1 s395) (B 175 (e0 s687) (e0 s634)))) (B 117 (e0 s528) (B 172 (e0 s712) (B 177 (e0 s566) (e1 s587))))) (B 163 (B 87 (e0 s49) (B 183 (B 187 (e3 s754) (B 207 (e2 s740) (e0 s219))) (B 175 (B 117 (e1 s331) (e0 s303)) (B 151 (B 83 (e1 s201) (B 179 (e4 s756) (B 71 (e1 s366) (B 215 (e1 s243) (e0 s129))))) (B 143 (e0 s533) (e0 s436)))))) (B 143 (B 117 (B 100 (e2 s732) (e0 s242)) (B 120 (e1 s435) (B 118 (e0 s526) (B 125 (e1 s275) (B 116 (e0 s683) (B 112 (B 154 (e1 s400) (e0 s275)) (e1 s89))))))) (B 151 (B 117 (B 213 (e1 s425) (B 183 (e0 s558) (e0 s35))) (B 121 (e0 s411) (B 116 (B 132 (e1 s370) (e0 s32)) (B 120 (e0 s594) (B 112 (B 183 (e0 s324) (B 133 (e1 s320) (B 213 (e6 s764) (B 93 (e1 s532) (B 193 (e1 s569) (e0 s294)))))) (B 118 (e0 s254) (e0 s761))))))) (B 87 (e1 s539) (B 95 (e2 s725) (B 79 (e2 s727) (B 183 (e0 s156) (B 175 (B 55 (e1 s273) (B 63 (e1 s221) (e0 s106))) (e1 s264))))))))))) (B 95 (B 131 (B 114 (e0 s281) (B 108 (e1 s164) (B 116 (e3 s759) (B 110 (e1 s333) (B 118 (e0 s159) (e0 s579)))))) (B 155 (B 117 (B 93 (e3 s764) (B 83 (e2 s763) (B 213 (e1 s607) (B 183 (e0 s194) (e0 s461))))) (B 126 (e1 s478) (B 121 (B 102 (e1 s732) (e0 s365)) (B 118 (e0 s694) (B 124 (e1 s480) (B 114 (B 97 (e0 s574) (B 136 (e1 s168) (B 94 (e1 s658) (e0 s697)))) (e0 s279))))))) (B 159 (B 171 (e0 s473) (B 83 (e1 s393) (B 91 (e0 s335) (B 75 (e0 s736) (B 179 (B 67 (e1 s337) (B 51 (e0 s749) (e0 s432))) (B 67 (e1 s554) (e0 s515))))))) (B 151 (B 83 (e1 s555) (B 91 (e0 s639) (B 171 (B 183 (e1 s485) (B 223 (e1 s507) (e0 s83))) (B 187 (e0 s661) (B 75 (e0 s595) (B 67 (e1 s472) (B 59 (e1 s501) (B 51 (e0 s508) (e0 s652))))))))) (B 91 (e1 s373) (B 187 (e0 s605) (B 75 (e1 s733) (B 83 (e1 s727) (B 171 (B 67 (e0 s753) (B 51 (e1 s293) (B 35 (e0 s402) (B 59 (e1 s631) (e0 s244))))) (B 67 (e1 s222) (e0 s220))))))))))) (B 131 (B 101 (B 79 (e1 s674) (B 87 (e0 s206) (B 63 (B 183 (e1 s743) (e0 s318)) (B 83 (e1 s362) (B 91 (e2 s758) (e0 s13)))))) (B 121 (B 87 (e0 s587) (B 91 (e1 s436) (B 105 (e0 s237) (e0 s725)))) (B 105 (B 87 (B 120 (e1 s494) (B 110 (e1 s212) (e0 s41))) (B 71 (B 120 (e1 s655) (B 116 (e2 s762) (B 114 (e1 s462) (B 112 (e0 s543) (B 91 (e1 s135) (B 124 (e1 s188) (e0 s123))))))) (B 143 (e1 s431) (B 63 (e0 s21) (B 55 (e1 s533) (e0 s520)))))) (B 87 (e0 s125) (B 71 (B 112 (e0 s504) (e0 s359)) (B 79 (e0 s239) (B 91 (e2 s741) (B 75 (e1 s414) (e0 s248))))))))) (B 155 (B 87 (B 117 (e0 s261) (B 125 (e1 s352) (B 105 (B 91 (e4 s763) (e0 s60)) (B 110 (e1 s469) (e0 s305))))) (B 91 (B 105 (e0 s105) (B 121 (e0 s360) (B 125 (e0 s565) (B 117 (e0 s422) (e0 s73))))) (e0 s756))) (B 91 (B 151 (B 117 (B 71 (e4 s758) (B 92 (e1 s270) (e0 s221))) (B 125 (e0 s688) (B 97 (e0 s464) (e0 s518)))) (B 159 (B 117 (e0 s302) (B 121 (e0 s631) (B 101 (e0 s627) (e0 s522)))) (B 125 (e2 s724) (B 105 (e0 s693) (e0 s186))))) (B 151 (B 83 (B 125 (e0 s751) (B 121 (e1 s503) (B 101 (e0 s496) (B 112 (e1 s680) (e0 s494))))) (B 87 (B 163 (e0 s394) (B 179 (e0 s160) (B 187 (e1 s583) (e0 s320)))) (B 79 (e1 s668) (e0 s415)))) (B 87 (B 163 (e0 s593) (B 187 (e1 s468) (B 83 (e1 s573) (B 179 (e0 s296) (e1 s374))))) (B 79 (B 163 (e1 s637) (B 187 (e1 s546) (B 203 (e1 s599) (e0 s118)))) (B 83 (B 121 (e2 s738) (B 105 (e1 s724) (B 101 (e0 s509) (e0 s673)))) (B 117 (e0 s480) (B 121 (e1 s219) (B 125 (e1 s183) (B 101 (e0 s442) (B 105 (e0 s633) (e0 s599)))))))))))))))
private theorem cube_5 : ClosedState (cr5, cb5) :=
(B 97 (B 103 (B 125 (B 75 (e3 s751) (B 83 (e1 s340) (B 171 (e0 s699) (B 163 (e0 s580) (B 179 (e0 s729) (e0 s559)))))) (B 95 (B 119 (e1 s200) (B 117 (e1 s517) (B 120 (e1 s745) (e0 s304)))) (B 135 (B 99 (e1 s401) (B 75 (e1 s644) (B 171 (e1 s666) (B 83 (e0 s339) (B 67 (e1 s738) (e0 s444)))))) (B 165 (B 75 (e1 s498) (B 85 (e0 s571) (B 110 (e1 s538) (B 90 (e0 s200) (e0 s6))))) (B 175 (B 90 (e0 s629) (B 160 (e1 s628) (B 110 (e1 s693) (e0 s513)))) (B 75 (B 160 (e1 s750) (e0 s322)) (B 85 (B 120 (e0 s564) (e0 s715)) (e0 s456)))))))) (B 112 (B 110 (B 83 (e0 s131) (B 131 (e0 s484) (B 135 (e1 s493) (B 99 (e0 s333) (e0 s348))))) (B 125 (B 89 (e1 s748) (B 117 (e1 s396) (e0 s136))) (B 135 (B 83 (B 131 (e1 s339) (e0 s358)) (B 93 (e1 s267) (B 63 (e0 s731) (B 203 (e1 s332) (B 183 (e0 s460) (e0 s321)))))) (B 90 (e0 s243) (B 100 (B 165 (e2 s748) (B 155 (e1 s319) (B 175 (e1 s678) (e0 s458)))) (B 85 (e0 s153) (B 155 (e0 s540) (e0 s144)))))))) (B 142 (B 125 (e0 s481) (B 120 (B 119 (e1 s228) (e0 s56)) (B 110 (B 117 (e4 s760) (B 118 (e0 s759) (e0 s210))) (B 180 (e0 s33) (B 165 (e0 s512) (e0 s229)))))) (B 136 (B 148 (e1 s305) (B 85 (B 119 (e1 s233) (e0 s110)) (B 76 (e0 s597) (B 94 (e0 s557) (B 184 (e0 s427) (B 67 (B 202 (e2 s719) (e0 s5)) (B 202 (e1 s585) (e0 s471)))))))) (B 148 (B 119 (e0 s654) (B 111 (B 175 (e0 s719) (e0 s233)) (B 116 (e1 s684) (B 114 (B 91 (e0 s672) (B 175 (e1 s364) (B 126 (e1 s520) (e0 s9)))) (B 106 (e0 s491) (B 117 (e0 s598) (e0 s440))))))) (B 100 (B 166 (B 138 (e1 s508) (B 146 (e0 s584) (B 134 (e1 s713) (B 154 (e1 s150) (B 152 (e1 s194) (e0 s61)))))) (B 175 (B 164 (e1 s79) (B 160 (e1 s343) (e0 s201))) (B 85 (B 193 (e1 s661) (B 229 (e1 s463) (B 211 (e1 s756) (e0 s270)))) (B 76 (B 229 (e1 s543) (B 211 (e1 s518) (e0 s31))) (B 67 (B 211 (e1 s586) (B 184 (e0 s554) (B 193 (B 119 (e1 s71) (B 91 (e3 s748) (e0 s140))) (e0 s710)))) (B 184 (B 40 (e1 s647) (B 31 (e0 s271) (e0 s337))) (B 40 (e0 s614) (B 211 (e0 s166) (e0 s578))))))))) (B 106 (B 93 (e0 s649) (B 143 (B 125 (e1 s752) (e0 s28)) (B 163 (e0 s551) (B 183 (B 13 (e0 s623) (B 53 (e0 s601) (e0 s112))) (B 203 (e0 s264) (B 73 (B 223 (e0 s754) (B 213 (e1 s722) (B 233 (e0 s236) (B 193 (e1 s691) (e0 s38))))) (B 53 (B 213 (e1 s559) (B 223 (e1 s707) (e0 s353))) (B 33 (e0 s477) (e0 s457))))))))) (B 166 (e0 s278) (B 94 (e1 s565) (B 175 (B 49 (e1 s407) (B 22 (e0 s734) (B 40 (B 64 (e1 s84) (B 229 (e1 s432) (e0 s370))) (e0 s141)))) (B 202 (e0 s297) (B 193 (B 58 (B 196 (e1 s129) (B 208 (e1 s180) (B 160 (e1 s232) (e0 s71)))) (B 40 (e0 s364) (e0 s563))) (B 67 (e0 s307) (e1 s625)))))))))))))) (B 103 (B 165 (B 187 (B 125 (e0 s274) (B 167 (B 192 (e1 s61) (B 203 (e1 s397) (B 104 (e1 s112) (B 214 (e0 s674) (e0 s448))))) (B 83 (B 87 (e1 s131) (B 67 (e1 s378) (B 47 (e1 s260) (e0 s238)))) (B 237 (B 118 (e0 s576) (B 132 (e0 s695) (e0 s452))) (B 251 (e0 s130) (e0 s256)))))) (B 163 (B 117 (e1 s427) (B 87 (e1 s688) (e0 s602))) (B 171 (B 167 (e0 s700) (B 117 (e0 s506) (B 197 (e0 s405) (e0 s101)))) (B 123 (B 167 (e0 s612) (B 177 (e1 s622) (B 87 (e1 s673) (e0 s132)))) (B 131 (B 87 (e1 s753) (B 177 (e0 s568) (B 67 (e1 s576) (B 197 (e0 s148) (e1 s502))))) (B 99 (B 235 (e0 s537) (B 219 (e1 s697) (e0 s191))) (B 83 (B 211 (B 167 (e1 s210) (e0 s78)) (e0 s72)) (B 67 (B 203 (B 183 (e1 s174) (B 185 (e1 s307) (e0 s175))) (e1 s128)) (B 203 (e0 s399) (B 117 (e1 s490) (e0 s419))))))))))) (B 135 (B 117 (B 91 (e1 s398) (B 75 (e1 s629) (B 67 (e1 s500) (e0 s363)))) (B 87 (B 113 (e0 s284) (B 110 (e1 s324) (B 112 (e1 s519) (e0 s479)))) (B 137 (B 159 (e3 s753) (B 179 (e2 s733) (e0 s252))) (B 187 (B 112 (e1 s403) (e0 s310)) (B 177 (B 171 (e1 s470) (B 179 (e0 s459) (B 131 (e1 s322) (B 91 (e1 s308) (B 99 (e1 s687) (e0 s555)))))) (B 207 (e1 s548) (B 67 (B 237 (e1 s719) (B 197 (e0 s603) (B 217 (e0 s671) (e1 s715)))) (B 47 (e0 s133) (e0 s600))))))))) (B 125 (B 117 (B 144 (e1 s361) (e0 s42)) (B 87 (B 120 (e1 s509) (B 113 (e1 s434) (B 110 (e1 s652) (e0 s454)))) (B 167 (B 175 (e1 s239) (B 160 (e1 s449) (B 180 (e1 s643) (B 190 (e1 s528) (e0 s336))))) (B 67 (B 187 (e0 s621) (B 237 (e0 s197) (B 207 (e1 s723) (B 197 (e0 s676) (B 217 (e1 s584) (e0 s53)))))) (B 187 (B 17 (e1 s448) (B 37 (e1 s739) (B 47 (e0 s567) (e0 s412)))) (B 207 (e0 s169) (B 197 (B 27 (e1 s639) (B 47 (e0 s435) (e0 s586))) (e1 s445)))))))) (B 120 (B 175 (B 131 (e1 s178) (B 179 (e1 s325) (B 171 (e1 s710) (B 99 (e0 s362) (B 187 (e0 s468) (e0 s385)))))) (B 185 (B 154 (e1 s487) (e0 s179)) (B 205 (B 95 (e1 s762) (B 85 (e1 s422) (e0 s1))) (B 160 (B 95 (e1 s117) (B 75 (e1 s540) (e0 s400))) (B 180 (B 95 (e1 s126) (B 85 (e0 s388) (B 75 (e0 s486) (e0 s684)))) (B 200 (B 95 (e1 s253) (B 85 (e0 s691) (B 75 (e0 s547) (e0 s431)))) (B 95 (e1 s258) (B 85 (e0 s434) (B 75 (e0 s127) (B 215 (e1 s737) (e0 s462))))))))))) (B 160 (B 95 (B 131 (e1 s204) (B 179 (e1 s442) (e0 s103))) (B 75 (B 134 (e1 s475) (B 141 (e1 s452) (B 136 (e1 s223) (B 146 (e1 s377) (B 143 (e1 s428) (e0 s379)))))) (B 85 (B 137 (e1 s389) (B 177 (e0 s618) (B 167 (e1 s641) (B 87 (e1 s511) (e0 s75))))) (B 100 (B 175 (e1 s611) (B 185 (e0 s541) (B 65 (e0 s708) (e0 s503)))) (B 110 (B 175 (e1 s481) (B 185 (e1 s580) (e0 s366))) (B 90 (B 175 (e0 s222) (B 185 (e0 s228) (B 205 (e0 s478) (e0 s438)))) (B 185 (e0 s648) (B 175 (e0 s689) (B 65 (e0 s375) (e0 s646)))))))))) (B 110 (B 175 (B 131 (e1 s74) (B 171 (e4 s755) (B 179 (e1 s330) (e0 s52)))) (B 185 (B 154 (e1 s245) (B 161 (e1 s215) (B 98 (e1 s316) (B 112 (e0 s616) (e0 s501))))) (B 180 (B 95 (e1 s59) (B 75 (e1 s369) (B 205 (e0 s589) (B 85 (B 215 (e1 s237) (e0 s161)) (e0 s581))))) (B 95 (e1 s144) (B 75 (e0 s675) (B 85 (e1 s671) (e0 s18))))))) (B 95 (B 185 (e2 s742) (B 180 (e0 s94) (B 131 (e1 s152) (B 179 (e1 s271) (e0 s0))))) (B 175 (B 100 (B 164 (e1 s130) (B 167 (e1 s438) (e0 s398))) (B 167 (e1 s558) (B 164 (e1 s512) (B 161 (e1 s439) (B 154 (e1 s764) (B 159 (e0 s426) (e0 s376))))))) (B 185 (B 118 (e0 s573) (B 119 (e1 s735) (B 108 (e1 s211) (B 112 (e0 s677) (e0 s709))))) (B 75 (e1 s725) (B 85 (e4 s759) (B 65 (e0 s277) (e0 s610))))))))))))) (B 112 (B 85 (B 119 (e0 s433) (B 113 (e0 s350) (B 101 (B 135 (e1 s461) (B 110 (e1 s734) (e0 s546))) (B 111 (B 99 (e1 s686) (B 100 (e1 s667) (B 108 (e1 s351) (B 106 (e0 s748) (e0 s326))))) (B 125 (e0 s157) (B 123 (e0 s570) (B 135 (e1 s420) (B 165 (e1 s348) (B 160 (e0 s619) (B 175 (e1 s296) (e0 s145))))))))))) (B 91 (B 135 (B 99 (e1 s163) (B 117 (e1 s495) (e0 s531))) (B 125 (B 106 (e0 s690) (B 98 (e1 s541) (B 100 (e1 s482) (e0 s204)))) (B 100 (B 155 (e2 s721) (B 175 (e0 s702) (B 185 (e1 s410) (e0 s96)))) (e0 s19)))) (B 49 (B 101 (e0 s97) (B 111 (e1 s654) (B 87 (e1 s736) (e0 s74)))) (B 79 (B 125 (e1 s718) (B 135 (e0 s170) (B 155 (e0 s423) (B 110 (e0 s289) (B 90 (e1 s605) (B 100 (e0 s100) (e1 s355))))))) (B 61 (B 125 (e0 s421) (B 135 (B 111 (e1 s338) (B 117 (e1 s97) (B 101 (e1 s597) (e0 s90)))) (B 110 (B 113 (e1 s235) (B 117 (e2 s765) (B 123 (e3 s758) (B 101 (e1 s335) (e0 s226))))) (B 90 (e0 s476) (B 80 (e1 s617) (B 100 (B 175 (e1 s265) (B 185 (e0 s737) (B 155 (e2 s739) (e0 s280)))) (e5 s765))))))) (B 67 (B 181 (B 135 (e2 s729) (e0 s22)) (B 37 (B 217 (e0 s657) (B 193 (e1 s513) (B 241 (e1 s740) (e0 s208)))) (B 205 (B 193 (e0 s726) (B 25 (e1 s588) (e0 s17))) (B 193 (B 135 (e1 s208) (B 125 (e0 s760) (B 155 (e1 s381) (e0 s205)))) (B 217 (B 25 (e0 s717) (e0 s511)) (e0 s692)))))) (B 181 (e0 s172) (B 37 (B 217 (e0 s735) (B 193 (e2 s749) (B 229 (e1 s600) (e0 s628)))) (B 193 (B 135 (e1 s236) (B 125 (e0 s763) (B 110 (e1 s451) (e0 s446)))) (B 205 (B 25 (e1 s314) (e0 s306)) (B 25 (e0 s382) (e0 s668)))))))))))) (B 100 (B 85 (B 113 (e0 s309) (B 119 (B 116 (e1 s82) (B 111 (e1 s531) (e0 s413))) (B 111 (B 126 (e1 s657) (B 91 (e0 s680) (B 84 (e1 s656) (B 77 (B 99 (e1 s742) (B 155 (e1 s284) (e0 s283))) (B 63 (e0 s651) (e1 s704)))))) (B 104 (e3 s762) (B 110 (e0 s665) (B 116 (e0 s722) (e0 s529))))))) (B 73 (B 119 (B 83 (e1 s133) (B 113 (e1 s184) (B 95 (e1 s272) (B 93 (e1 s516) (e0 s403))))) (B 113 (B 91 (e1 s399) (B 95 (e1 s388) (B 83 (e1 s664) (e0 s425)))) (B 123 (e1 s488) (B 95 (e0 s391) (B 125 (e1 s705) (B 117 (B 91 (e0 s354) (B 99 (B 154 (e1 s230) (B 63 (e1 s315) (B 84 (e2 s754) (e0 s39)))) (e0 s216))) (B 116 (e1 s698) (e0 s552)))))))) (B 91 (B 181 (e0 s165) (B 193 (B 164 (e1 s125) (B 163 (e1 s341) (B 159 (e1 s306) (e0 s137)))) (B 61 (B 205 (e0 s374) (B 229 (e1 s717) (B 217 (e0 s495) (B 253 (e0 s314) (B 175 (e2 s764) (B 166 (e1 s709) (B 148 (e1 s317) (B 94 (e1 s522) (e0 s285))))))))) (B 37 (B 241 (e0 s556) (B 217 (e1 s612) (B 205 (e0 s334) (e0 s656)))) (B 25 (B 205 (e0 s174) (B 229 (e0 s696) (e0 s466))) (B 217 (B 13 (e0 s87) (e1 s491)) (B 13 (B 175 (e1 s289) (e0 s81)) (B 175 (e1 s197) (B 94 (e1 s167) (e0 s187)))))))))) (B 61 (B 181 (B 175 (e1 s205) (B 148 (e1 s234) (B 193 (e1 s291) (B 94 (e1 s650) (B 184 (e0 s474) (e1 s744)))))) (B 193 (B 119 (e1 s457) (B 113 (e1 s429) (B 125 (e1 s419) (B 123 (e1 s274) (B 99 (e0 s588) (B 117 (e1 s561) (e0 s139))))))) (B 205 (B 113 (e1 s521) (B 89 (e1 s185) (B 119 (e1 s259) (B 99 (e1 s682) (B 117 (e1 s672) (e0 s12)))))) (B 217 (B 175 (e0 s664) (B 148 (e1 s536) (B 94 (B 166 (e3 s761) (B 211 (e2 s756) (e0 s188))) (B 166 (B 67 (e1 s380) (B 58 (e1 s346) (B 76 (e1 s430) (B 40 (e1 s383) (e0 s295))))) (B 76 (e0 s184) (e0 s317)))))) (B 229 (B 185 (e1 s653) (B 201 (e0 s720) (B 177 (e0 s635) (B 165 (e0 s617) (e0 s437))))) (B 265 (B 175 (e0 s451) (B 148 (B 187 (e1 s186) (B 199 (e1 s72) (B 211 (e1 s132) (B 223 (e2 s736) (e0 s560))))) (B 166 (e0 s716) (B 94 (B 211 (e1 s241) (B 247 (e1 s577) (B 184 (e0 s345) (B 220 (e0 s686) (e0 s658))))) (B 184 (B 76 (e1 s454) (B 67 (e1 s402) (B 40 (B 187 (e1 s405) (e0 s387)) (e0 s469)))) (B 211 (e0 s147) (B 76 (B 187 (e1 s96) (B 199 (e1 s191) (B 196 (e1 s326) (e0 s447)))) (e0 s487)))))))) (B 177 (e0 s355) (B 185 (e0 s562) (B 209 (e1 s596) (B 189 (e0 s85) (B 213 (e0 s685) (e0 s711)))))))))))) (B 79 (B 181 (B 175 (e1 s169) (e0 s25)) (B 193 (B 167 (e1 s621) (B 175 (e1 s616) (B 168 (e1 s589) (B 176 (e1 s392) (e0 s299))))) (B 217 (B 37 (e0 s316) (B 25 (B 94 (e0 s705) (B 76 (e1 s553) (e0 s369))) (B 13 (B 175 (e0 s733) (B 76 (e1 s633) (e0 s361))) (e1 s423)))) (B 37 (B 241 (B 175 (e5 s763) (e0 s152)) (B 205 (B 166 (e1 s165) (e0 s89)) (e0 s120))) (B 25 (B 205 (e1 s515) (e0 s521)) (B 13 (B 67 (e1 s638) (B 52 (e1 s563) (B 232 (e1 s720) (B 172 (e1 s662) (e0 s615))))) (e0 s371))))))) (B 67 (B 181 (B 175 (e1 s761) (B 148 (e4 s765) (B 193 (e0 s738) (B 94 (e2 s744) (e0 s319))))) (B 193 (B 119 (e1 s549) (B 77 (e0 s10) (B 126 (e1 s609) (B 84 (e0 s198) (B 154 (e0 s539) (B 70 (e0 s500) (e1 s721))))))) (B 37 (B 217 (B 101 (e1 s309) (B 87 (e1 s220) (e0 s214))) (B 241 (e0 s247) (B 205 (e0 s227) (B 175 (e1 s387) (B 166 (e1 s251) (B 76 (e1 s379) (e0 s171))))))) (B 205 (B 25 (e0 s16) (B 1 (B 81 (e1 s417) (B 125 (e1 s175) (B 92 (e1 s198) (B 213 (e3 s750) (e0 s262))))) (B 125 (e1 s149) (B 92 (e1 s250) (B 213 (e1 s368) (B 180 (e1 s406) (e0 s267))))))) (B 217 (B 25 (B 101 (e1 s213) (e0 s26)) (B 175 (e2 s747) (B 148 (e1 s238) (B 166 (e1 s642) (B 94 (e0 s409) (B 211 (e0 s679) (e0 s357))))))) (e0 s70)))))) (B 181 (e0 s109) (B 193 (B 77 (e1 s695) (B 119 (e1 s225) (B 175 (e1 s257) (B 189 (e1 s741) (B 35 (e1 s492) (B 217 (e0 s582) (B 231 (e0 s344) (e1 s571)))))))) (B 37 (B 217 (e0 s488) (B 241 (e0 s282) (e0 s68))) (B 25 (B 217 (e0 s46) (e0 s372)) (B 217 (B 13 (B 175 (e1 s224) (B 148 (e1 s312) (B 94 (e1 s635) (e0 s199)))) (e0 s535)) (B 13 (B 52 (e1 s443) (B 142 (e1 s390) (B 232 (e1 s545) (e0 s351)))) (B 175 (e1 s107) (B 94 (e6 s765) (B 148 (e1 s172) (B 166 (e0 s670) (e0 s607))))))))))))))))) (B 118 (B 91 (B 125 (e0 s527) (B 135 (e1 s608) (B 160 (e0 s163) (B 155 (e0 s378) (e1 s702))))) (B 73 (B 119 (e1 s758) (B 117 (e2 s745) (B 113 (e0 s592) (B 125 (e1 s269) (B 99 (B 102 (e1 s318) (B 104 (e1 s170) (e0 s67))) (B 102 (e1 s382) (e0 s249))))))) (B 61 (B 125 (e1 s93) (B 119 (e1 s176) (B 101 (e0 s190) (B 113 (e1 s570) (B 111 (e0 s404) (e0 s223)))))) (B 49 (B 101 (B 120 (e1 s726) (e0 s230)) (B 113 (e0 s485) (B 111 (B 102 (e5 s764) (B 96 (e2 s728) (B 106 (e1 s157) (e0 s149)))) (B 117 (B 93 (e1 s415) (e0 s327)) (B 93 (e1 s620) (e0 s58)))))) (B 55 (B 193 (B 135 (e1 s95) (B 125 (e2 s629) (B 155 (e5 s761) (B 120 (e1 s276) (e0 s245))))) (B 37 (B 241 (e0 s65) (B 217 (e1 s547) (e0 s453))) (B 205 (B 25 (e1 s602) (B 13 (e1 s645) (e0 s507))) (B 229 (e0 s620) (B 25 (e0 s330) (e1 s714)))))) (B 79 (B 181 (e1 s581) (B 193 (B 183 (e1 s394) (e0 s88)) (B 37 (B 217 (e0 s489) (B 205 (e0 s626) (B 241 (e0 s441) (e0 s624)))) (B 205 (B 1 (e0 s368) (e0 s312)) (B 217 (B 25 (e0 s650) (B 94 (e1 s80) (B 166 (e1 s231) (B 175 (e1 s560) (e0 s286))))) (e1 s747)))))) (B 181 (e0 s288) (B 37 (B 193 (e0 s550) (B 217 (e0 s410) (B 241 (e0 s647) (B 205 (e1 s716) (e0 s493))))) (B 193 (B 119 (e1 s192) (B 77 (e1 s675) (B 126 (e1 s336) (B 154 (e1 s527) (e0 s138))))) (B 205 (B 25 (e1 s592) (B 13 (e0 s475) (e0 s499))) (B 217 (B 25 (e0 s420) (e0 s250)) (e0 s516)))))))))))) (B 124 (B 123 (B 155 (e3 s747) (e0 s124)) (B 113 (B 91 (e0 s741) (e0 s4)) (B 117 (B 101 (e2 s743) (B 104 (e1 s746) (e0 s57))) (B 111 (B 91 (e0 s203) (B 106 (e0 s724) (B 79 (e2 s757) (B 85 (e0 s102) (B 76 (e1 s365) (e0 s265)))))) (B 125 (e1 s375) (B 95 (B 108 (e1 s651) (e0 s176)) (B 110 (e0 s730) (e0 s406)))))))) (B 136 (B 91 (B 155 (e1 s268) (B 125 (e0 s758) (e0 s185))) (B 106 (B 137 (e1 s261) (B 142 (e1 s411) (e0 s146))) (B 85 (B 137 (e1 s171) (B 142 (e1 s590) (B 92 (e1 s285) (B 167 (e1 s613) (e0 s84))))) (B 94 (B 79 (e3 s756) (B 49 (e1 s433) (e0 s155))) (B 148 (e1 s108) (B 76 (e0 s765) (B 175 (B 49 (e1 s266) (B 22 (e0 s613) (B 58 (e0 s609) (e0 s659)))) (B 67 (e0 s666) (e0 s55))))))))) (B 106 (B 91 (B 125 (B 132 (e1 s572) (e0 s213)) (B 135 (e3 s755) (B 155 (e0 s632) (B 95 (e0 s381) (B 160 (e0 s263) (e1 s290)))))) (B 73 (B 119 (e0 s231) (B 113 (e0 s630) (B 123 (e0 s640) (B 125 (e1 s385) (B 99 (e0 s418) (e0 s192)))))) (B 49 (B 113 (e0 s79) (B 93 (B 125 (e1 s514) (e0 s343)) (B 101 (e0 s544) (B 119 (e1 s614) (B 95 (B 213 (e1 s526) (B 143 (e1 s310) (e0 s291))) (B 85 (e0 s762) (e0 s128))))))) (B 85 (B 119 (e0 s386) (B 98 (e1 s640) (B 77 (B 95 (e1 s277) (B 89 (e1 s214) (e0 s76))) (B 126 (e1 s426) (B 70 (e0 s467) (B 56 (B 161 (e1 s193) (B 175 (e0 s667) (e0 s585))) (e1 s196))))))) (B 67 (B 181 (e0 s257) (B 193 (B 119 (e1 s357) (B 175 (e0 s714) (B 126 (e1 s248) (e0 s234)))) (B 37 (B 241 (e1 s412) (B 217 (e1 s676) (e0 s443))) (B 25 (B 205 (e1 s303) (B 217 (e1 s623) (e0 s553))) (B 205 (e0 s168) (e0 s59)))))) (B 79 (B 181 (e0 s706) (B 37 (B 148 (e1 s371) (B 166 (e1 s646) (B 76 (e0 s428) (B 193 (e1 s591) (e0 s530))))) (B 193 (B 163 (e1 s203) (B 154 (e1 s199) (B 82 (e0 s36) (B 55 (e1 s299) (e0 s164))))) (B 25 (e1 s497) (B 205 (B 13 (e0 s497) (e0 s682)) (B 163 (e1 s217) (e0 s151))))))) (B 181 (e0 s669) (B 25 (e0 s549) (B 37 (B 193 (e1 s634) (B 217 (B 148 (e1 s252) (B 58 (e1 s728) (e0 s389))) (B 241 (B 58 (e0 s713) (B 166 (e1 s471) (e0 s390))) (B 229 (e1 s665) (e0 s502))))) (B 205 (e0 s514) (B 193 (B 137 (e1 s190) (e0 s50)) (e0 s638)))))))))))) (B 91 (B 125 (e0 s338) (e0 s397)) (B 125 (e1 s404) (B 110 (e0 s483) (e0 s82))))))))))))
end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1.H4 := by
  intro c hl hr h0 hF hne hav
  rcases hF with ⟨F, hmem, hq⟩
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4.close_cube OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4.cube_0 hl hr h0 hq hne hav
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4.close_cube OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4.cube_1 hl hr h0 hq hne hav
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4.close_cube OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4.cube_2 hl hr h0 hq hne hav
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4.close_cube OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4.cube_3 hl hr h0 hq hne hav
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4.close_cube OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4.cube_4 hl hr h0 hq hne hav
  rcases List.mem_cons.mp hmem with rfl | hmem
  · exact OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4.close_cube OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4.cube_5 hl hr h0 hq hne hav
  exact False.elim (List.not_mem_nil hmem)
