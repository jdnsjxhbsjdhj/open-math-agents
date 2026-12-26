import OMAReductions.R_oeis_a002450_R1_H2_R3_H1_R1

-- Step oeis-a002450.R1.H2.R3.H1.R1.H1
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A002450 (Gregory L. Simay's Collatz comment)
-- Affine word formulation by @kumagi in reductions/oeis-a002450.R1.H2.R3.lean.

/-!
An integral return forces the word to realize a genuine periodic orbit of
the shortcut map T. We certify descent below 100000. For any remaining
orbit, if d odd steps have occurred by time i, an integer induction gives

  (300000-d) * 2^i * T^[i] m ≤ 300000 * 3^d * m.

For lengths 1 through 1538 the gap below the next power of two is too
large for a return. The rational 306/485 only selects which powers to
compare. Every required inequality is checked by integer arithmetic.
-/

namespace OMA.A002450Words

private def T (n : ℕ) := if n % 2 = 0 then n / 2 else (3*n + 1) / 2

private def factorAt (n : ℕ) := if n%2 = 0 then 1 else 3

private def slope (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => slope (T n) i * factorAt n

private lemma shift (n q : ℕ) : T (n + 2*q) = T n + factorAt n*q := by
  have e : (n+2*q)%2 = n%2 := by omega
  unfold T factorAt
  rw [e]
  split <;> omega

private lemma scale (t n q : ℕ) :
    T^[t] (n + 2^t*q) = T^[t] n + slope n t*q := by
  induction t generalizing n q with
  | zero => simp [slope]
  | succ t ih =>
    have e : 2^(t+1)*q = 2*(2^t*q) := by ring
    have f : factorAt n*(2^t*q) = 2^t*(factorAt n*q) := by ring
    rw [e, Function.iterate_succ_apply, Function.iterate_succ_apply,
      shift, f, ih, slope, Nat.mul_assoc]

/-- Each row stores an 8-step affine multiplier and constant as two 13-bit fields. -/
private def packed : ℕ → ℕ
  | 0 => 0
  | i+1 => packed i + ((slope i 8 * 8192 + T^[8] i) <<< (26*i))

private def row (i : ℕ) := (packed 256 >>> (26*i)) % 67108864

private lemma rows :
    ∀ i, i < 256 → row i / 8192 = slope i 8 ∧ row i % 8192 = T^[8] i := by
  decide +kernel

private def jump (n : ℕ) :=
  let r := row (n%256)
  r % 8192 + r / 8192 * (n/256)

private lemma jump_eq (n : ℕ) : jump n = T^[8] n := by
  have h := rows (n%256) (Nat.mod_lt _ (by decide))
  unfold jump
  dsimp only
  rw [h.1, h.2, ← scale]
  congr 1
  exact Nat.mod_add_div n 256

private def drops (n x : ℕ) : ℕ → Bool
  | 0 => decide (x < n)
  | t+1 => if x < n then true else drops n (jump x) t

/-- First eliminate complete residue classes by their 8-step affine form.
For the others, use at most 20 further blocks of eight steps. -/
private def checked (i : ℕ) : Prop :=
  i%4=3 → (T^[8] i < i ∧ slope i 8 ≤ 256) ∨
    ∀ q, q < 391 → drops (i + 256*q) (T^[8] i + slope i 8*q) 20 = true

private def batch (g : ℕ) : Prop := ∀ r, r < 32 → checked (32*g+r)

private lemma run0 : batch 0 := by unfold batch checked; decide +kernel
private lemma run1 : batch 1 := by unfold batch checked; decide +kernel
private lemma run2 : batch 2 := by unfold batch checked; decide +kernel
private lemma run3 : batch 3 := by unfold batch checked; decide +kernel
private lemma run4 : batch 4 := by unfold batch checked; decide +kernel
private lemma run5 : batch 5 := by unfold batch checked; decide +kernel
private lemma run6 : batch 6 := by unfold batch checked; decide +kernel
private lemma run7 : batch 7 := by unfold batch checked; decide +kernel

private lemma checked_all (i : ℕ) (hi : i < 256) : checked i := by
  have h (g : ℕ) (hg : g < 8) : batch g := by
    have : g=0 ∨ g=1 ∨ g=2 ∨ g=3 ∨ g=4 ∨ g=5 ∨ g=6 ∨ g=7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact run0
    · exact run1
    · exact run2
    · exact run3
    · exact run4
    · exact run5
    · exact run6
    · exact run7
  have z := h (i/32) (by omega) (i%32) (by omega)
  rwa [Nat.div_add_mod] at z

private lemma drops_sound (n x t : ℕ) (h : drops n x t = true) :
    ∃ r : ℕ, T^[r] x < n := by
  induction t generalizing x with
  | zero => exact ⟨0, of_decide_eq_true h⟩
  | succ t ih =>
    by_cases hx : x < n
    · exact ⟨0, hx⟩
    rw [drops, if_neg hx] at h
    obtain ⟨r, hr⟩ := ih _ h
    rw [jump_eq] at hr
    exact ⟨r+8, by rwa [Function.iterate_add_apply]⟩

private lemma descent (n : ℕ) (hn : 3 ≤ n) (h : n < 100000) :
    ∃ r : ℕ, T^[r] n < n := by
  by_cases even : n%2 = 0
  · refine ⟨1, ?_⟩
    change T n < n
    rw [T, if_pos even]
    omega
  by_cases one : n%4 = 1
  · refine ⟨2, ?_⟩
    change T (T n) < n
    have a : T n = (3*n+1)/2 := by rw [T, if_neg even]
    rw [a, T, if_pos (by omega)]
    omega
  let i := n%256
  let q := n/256
  have decomposition : n = i + 256*q := (Nat.mod_add_div n 256).symm
  have residue : i%4 = 3 := by unfold i; omega
  have first : T^[8] n = T^[8] i + slope i 8*q := by
    exact (congrArg (T^[8]) decomposition).trans (scale 8 i q)
  rcases checked_all i (by unfold i; omega) residue with ⟨hi, hs⟩ | test
  · have small := Nat.mul_le_mul_right q hs
    exact ⟨8, by rw [first]; omega⟩
  · obtain ⟨r,hr⟩ := drops_sound _ _ _ (test q (by unfold q; omega))
    exact ⟨r+8, by rw [Function.iterate_add_apply, first]; omega⟩

private lemma enters (n : ℕ) (h : n < 100000) : ∃ i, T^[i] n ≤ 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 2
    · exact ⟨0, small⟩
    obtain ⟨j, hj⟩ := descent n (by omega) h
    obtain ⟨i, hi⟩ := ih _ hj (hj.trans h)
    exact ⟨i+j, by rwa [Function.iterate_add_apply]⟩

private lemma stays {x : ℕ} (hx : x ≤ 2) (j : ℕ) : T^[j] x ≤ 2 := by
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [Function.iterate_succ_apply', T]
    split <;> omega

/-- A nontrivial periodic trajectory never visits the verified initial interval. -/
private lemma high {k m : ℕ} (hk : 0 < k) (hm : 3 ≤ m)
    (period : T^[k] m = m) (i : ℕ) : 100000 ≤ T^[i] m := by
  by_contra bad
  obtain ⟨r, hs⟩ := enters _ (Nat.lt_of_not_ge bad)
  rw [← Function.iterate_add_apply] at hs
  have lt := Nat.le_mul_of_pos_left (r+i) hk
  have hit := stays hs (k*(r+i) - (r+i))
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel lt,
    Function.iterate_mul, Function.iterate_fixed period] at hit
  omega

private def Word (a b : ℕ → ℕ) (k : ℕ) : Prop :=
  ∀ i < k, (a (i+1) = a i ∧ b (i+1) = b i) ∨
    (a (i+1) = 3*a i ∧ b (i+1) = 3*b i + 2^i)

private lemma odd_formula (a b m d : ℕ) : 3*a*m + (3*b+d) = 3*(a*m+b)+d := by
  ring

variable {k m : ℕ} {a b : ℕ → ℕ}

/-- Backward divisibility: a word with an integral endpoint is integral at
every earlier position, even though the word had no parity constraints. -/
private lemma integral (word : Word a b k) (finish : a k*m+b k = 2^k*m)
    (i : ℕ) (hi : i ≤ k) : 2^i ∣ a i*m+b i := by
  induction hi using Nat.decreasingInduction with
  | self => exact ⟨m, finish⟩
  | of_succ i hi ih =>
    have d : 2^i ∣ a (i+1)*m+b (i+1) :=
      dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_succ i)) ih
    rcases word i hi with ⟨u,v⟩ | ⟨u,v⟩
    · rwa [u, v] at d
    · rw [u, v, odd_formula] at d
      have co : (2^i).Coprime 3 := Nat.Coprime.pow_left i (by decide)
      exact co.dvd_of_dvd_mul_left ((Nat.dvd_add_iff_left (dvd_refl (2^i))).mpr d)

/-- Integrality forces every branch to agree with the accelerated Collatz step. -/
private lemma trace_word (word : Word a b k) (ha : a 0 = 1) (hb : b 0 = 0)
    (finish : a k*m+b k = 2^k*m) (i : ℕ) (hi : i ≤ k) :
    a i*m+b i = 2^i * T^[i] m := by
  induction i with
  | zero => simp [ha, hb]
  | succ i ih =>
    have prev := ih (Nat.le_of_succ_le hi)
    obtain ⟨y,hy⟩ := integral word finish (i+1) hi
    rw [hy, Function.iterate_succ_apply']
    apply congrArg (fun z => 2^(i+1)*z)
    have pos : 0 < 2^i := Nat.pow_pos (by decide)
    rcases word i hi with ⟨u,v⟩ | ⟨u,v⟩
    · have rel : T^[i] m = 2*y := by
        apply Nat.eq_of_mul_eq_mul_left pos
        rw [← prev, ← u, ← v, hy, Nat.pow_succ, Nat.mul_assoc]
      rw [T]
      split <;> omega
    · have rel : 3*T^[i] m+1 = 2*y := by
        apply Nat.eq_of_mul_eq_mul_left pos
        calc
          _ = 3*(2^i*T^[i] m)+2^i := by ring
          _ = a (i+1)*m+b (i+1) := by rw [← prev, u, v, odd_formula]
          _ = 2^i*(2*y) := by rw [hy, Nat.pow_succ, Nat.mul_assoc]
      rw [T]
      split <;> omega

private lemma gaps :
    ∀ k, k < 1539 → 0 < k →
      let h := 306*k/485
      2^k ≤ 3^(h+1) ∧ 300000*3^h < (300000-h)*2^k := by
  decide +kernel

/-- The loss in the multiplier is charged only to odd steps. Each odd
step costs at most 1/300000 when every state is at least 100000. -/
private lemma weighted (word : Word a b k) (ha : a 0 = 1) (hb : b 0 = 0)
    (finish : a k*m+b k = 2^k*m) (limit : k ≤ 1538)
    (large : ∀ i : ℕ, 100000 ≤ T^[i] m)
    (i : ℕ) (hi : i ≤ k) :
    ∃ d ≤ i, a i = 3^d ∧ (300000-d)*(a i*m+b i) ≤ 300000*(a i*m) := by
  induction i with
  | zero =>
    refine ⟨0, le_rfl, by simp [ha], ?_⟩
    simp [hb]
  | succ i ih =>
    obtain ⟨d, hd, e, ih⟩ := ih (Nat.le_of_succ_le hi)
    rcases word i hi with ⟨u,v⟩ | ⟨u,v⟩
    · exact ⟨d, by omega, u.trans e, by rwa [u,v]⟩
    refine ⟨d+1, by omega, by rw [u, e, Nat.pow_succ, Nat.mul_comm], ?_⟩
    have budget : (300000-(d+1))*2^i ≤ 3*(a i*m+b i) := by
      rw [trace_word word ha hb finish i (Nat.le_of_succ_le hi)]
      calc
        _ ≤ (3*T^[i] m)*2^i := Nat.mul_le_mul_right _ (by have := large i; omega)
        _ = _ := by ring
    have dec : 300000-d = (300000-(d+1))+1 := by omega
    rw [u, v, odd_formula]
    calc
      _ = 3*((300000-(d+1))*(a i*m+b i)) + (300000-(d+1))*2^i := by ring
      _ ≤ 3*((300000-d)*(a i*m+b i)) := by
        rw [dec, Nat.add_mul, one_mul]
        omega
      _ ≤ 3*(300000*(a i*m)) := Nat.mul_le_mul_left 3 ih
      _ = _ := by ring

private lemma gap_bound {d : ℕ} (hk : 0 < k) (lim : k ≤ 1538) (below : 3^d < 2^k) :
    300000*3^d < (300000-d)*2^k := by
  obtain ⟨top, lower⟩ := gaps k (by omega) hk
  have small : d ≤ 306*k/485 := by
    by_contra bad
    exact below.not_ge (top.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  calc
    _ ≤ 300000*3^(306*k/485) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) small)
    _ < (300000-306*k/485)*2^k := lower
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

/-- If no additive term survived, the word uses only halving steps. -/
private lemma zero_word (word : Word a b k) (ha : a 0 = 1)
    (i : ℕ) (hi : i ≤ k) (hi0 : b i = 0) : a i = 1 := by
  induction i with
  | zero => exact ha
  | succ i ih =>
    rcases word i hi with ⟨u,v⟩ | ⟨_,v⟩
    · exact u.trans (ih (Nat.le_of_succ_le hi) (v.symm.trans hi0))
    · have : 0 < 2^i := Nat.pow_pos (by decide)
      omega

/-- No word of length 1 through 1538 has an integral return at least 3.
Neither of the multiplier hypotheses in the target is required. -/
theorem noFixedPoint (k : ℕ) (hk : 0 < k) (lim : k ≤ 1538)
    (a b : ℕ → ℕ) (ha : a 0 = 1) (hb : b 0 = 0)
    (word : ∀ i < k, (a (i+1) = a i ∧ b (i+1) = b i) ∨
      (a (i+1) = 3*a i ∧ b (i+1) = 3*b i + 2^i))
    (m : ℕ) (hm : 3 ≤ m) : (2^k-a k)*m ≠ b k := by
  intro eq
  have small : a k < 2^k := by
    by_contra bad
    have bz : b k = 0 := by rw [← eq, Nat.sub_eq_zero_of_le (Nat.le_of_not_lt bad), zero_mul]
    have := zero_word word ha k le_rfl bz
    have gt : 2 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
    omega
  have finish : a k*m+b k = 2^k*m := by
    rw [← eq, ← Nat.add_mul, Nat.add_sub_of_le small.le]
  have loop : T^[k] m = m :=
    Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < 2))
      ((trace_word word ha hb finish k le_rfl).symm.trans finish)
  obtain ⟨d, _, e, w⟩ := weighted word ha hb finish lim (high hk hm loop) k le_rfl
  rw [finish, ← Nat.mul_assoc, ← Nat.mul_assoc, e] at w
  rw [e] at small
  exact (Nat.mul_lt_mul_of_pos_right (gap_bound hk lim small) (by omega : 0 < m)).not_ge w

end OMA.A002450Words

theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R3_H1_R1.H1 := by
  intro k hk lim a b ha hb word _ _ m hm
  exact OMA.A002450Words.noFixedPoint k hk (by omega) a b ha hb word m hm
