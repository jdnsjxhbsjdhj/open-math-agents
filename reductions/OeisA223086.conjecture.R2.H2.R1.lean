import OMAReductions.R_OeisA223086_conjecture_R2

-- Reduction OeisA223086.conjecture.R2.H2.R1 of step OeisA223086.conjecture.R2.H2
-- Credit: @Zihanbubu
-- Parent: #267701. Uses the inverse branches recorded by @kyka776 (desk note #59936).
-- See also @SudoMichel on small cycles and ratios (desk note #1930305), cited in the parent.
/-
Write x for the inverse orbit (OEIS A223083), Z for visits to multiples of 3,
D for visits to multiples of 9, and B for the target visits to 3 mod 6.
There is an exact boundary term: Z(n) + [6 divides x(n)] = B(n) + D(n).

We separate a height question from a single ternary cylinder upper bound.
If B is deficient on a whole tail, H2 implies Z(n) <= 13n/40 there.
Compensate the contracting branches by studying x(n) * 2^Z(n).
First its coarse growth forces x(n) >= 64 on that tail. Only then can we
afford the sharper rounding bound 85/64, which contradicts H1.
No aperiodicity, limiting frequencies or independence are assumed.
-/
namespace OMA.R_OeisA223086_conjecture_R2_H2_R1

open Function Finset

/-- The inverse orbit has arbitrarily late values below a geometric envelope. -/
def H1 : Prop :=
  let g := fun y : ℕ => if y % 3 = 0 then 2*y/3
    else if y % 3 = 1 then (4*y-1)/3 else (4*y+1)/3
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ (g^[n] 64 : ℚ) ≤ (53/50 : ℚ)^n

/-- Eventually the frequency of the residue 0 mod 9 is at most 41/360. -/
def H2 : Prop :=
  let g := fun y : ℕ => if y % 3 = 0 then 2*y/3
    else if y % 3 = 1 then (4*y-1)/3 else (4*y+1)/3
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    360 * ∑ i ∈ range n, (if (g^[i] 64) % 9 = 0 then 1 else 0 : ℕ) ≤ 41 * n

lemma boundary (x : ℕ → ℕ) (start : x 0 = 64)
    (edge : ∀ i, x (i+1) % 6 = 0 ↔ x i % 9 = 0) (n : ℕ) :
    (∑ i ∈ range n, (if x i % 3 = 0 then 1 else 0 : ℕ)) +
      (if x n % 6 = 0 then 1 else 0) =
    (∑ i ∈ range n, (if x i % 6 = 3 then 1 else 0 : ℕ)) +
      ∑ i ∈ range n, (if x i % 9 = 0 then 1 else 0 : ℕ) := by
  induction n with
  | zero => simp [start]
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ]
    simp only [edge]
    have part : (if x n % 3 = 0 then 1 else 0 : ℕ) =
        (if x n % 6 = 3 then 1 else 0) + (if x n % 6 = 0 then 1 else 0) := by
      split_ifs <;> omega
    omega

lemma geometric (w : ℕ → ℚ) (c r : ℚ) (N : ℕ) (hr : 0 ≤ r)
    (base : c * r^N ≤ w N) (step : ∀ i, N ≤ i → w i * r ≤ w (i+1)) :
    ∀ n, N ≤ n → c * r^n ≤ w n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact base
  | succ i hi ih =>
    rw [pow_succ, ← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ih hr).trans (step i hi)

lemma upper (x : ℕ) (z n : ℕ) (hz : 40*z ≤ 13*n) :
    ((x : ℚ) * 2^z)^40 ≤ (x : ℚ)^40 * ((2 : ℚ)^13)^n := by
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm z]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hz) (by positivity)

lemma escape (x : ℕ) (z n : ℕ) (hz : 40*z ≤ 13*n)
    (lo : 64 * (9/7 : ℚ)^n ≤ (x : ℚ) * 2^z) : 64 ≤ x := by
  have h := (pow_le_pow_left₀ (by positivity) lo 40).trans (upper x z n hz)
  rw [mul_pow, pow_right_comm (9/7 : ℚ)] at h
  by_contra! hx
  have small : (x : ℚ)^40 < 64^40 :=
    pow_lt_pow_left₀ (by exact_mod_cast hx) (by positivity) (by decide)
  apply h.not_gt
  calc
    _ < (64 : ℚ)^40 * ((2 : ℚ)^13)^n := mul_lt_mul_of_pos_right small (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by norm_num) n) (by positivity)

lemma incompatible (x z : ℕ → ℕ) (N : ℕ) (c : ℚ) (hc : 0 < c)
    (few : ∀ n, N ≤ n → 40*z n ≤ 13*n)
    (lo : ∀ n, N ≤ n → c * (85/64 : ℚ)^n ≤ (x n : ℚ) * 2^(z n))
    (dip : ∀ M : ℕ, ∃ n : ℕ, M ≤ n ∧ (x n : ℚ) ≤ (53/50 : ℚ)^n) : False := by
  let A : ℚ := (85/64)^40
  let B : ℚ := (53/50)^40 * 2^13
  have hb : 0 < B := by unfold B; positivity
  have gap : 1 < A / B := by unfold A B; norm_num
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1 / c^40) gap
  obtain ⟨n,hn,hd⟩ := dip (max N k)
  have hn' := (le_max_left N k).trans hn
  have big := hk.trans_le (pow_le_pow_right₀ gap.le ((le_max_right N k).trans hn))
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at big
  have h := (pow_le_pow_left₀ (by positivity) (lo n hn') 40).trans
    (upper (x n) (z n) n (few n hn'))
  rw [mul_pow, pow_right_comm (85/64 : ℚ)] at h
  apply big.not_ge
  calc
    A^n * c^40 = c^40 * ((85/64 : ℚ)^40)^n := mul_comm _ _
    _ ≤ _ := h
    _ ≤ ((53/50 : ℚ)^n)^40 * ((2 : ℚ)^13)^n :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hd 40) (by positivity)
    _ = B^n := by unfold B; rw [pow_right_comm (53/50 : ℚ), mul_pow]

theorem main : H1 → H2 → OMA.R_OeisA223086_conjecture_R2.H2 := by
  intro dip sparse
  let g := fun y : ℕ => if y % 3 = 0 then 2*y/3
    else if y % 3 = 1 then (4*y-1)/3 else (4*y+1)/3
  let x := fun i : ℕ => g^[i] 64
  let z := fun n => ∑ i ∈ range n, (if x i % 3 = 0 then 1 else 0 : ℕ)
  let w := fun n => (x n : ℚ) * 2^(z n)
  have start : x 0 = 64 := rfl
  have nextx (n : ℕ) : x (n+1) = g (x n) := iterate_succ_apply' g n 64
  have edge (n : ℕ) : x (n+1) % 6 = 0 ↔ x n % 9 = 0 := by
    rw [nextx]
    unfold g
    split_ifs <;> omega
  have floorx (n : ℕ) : 8 ≤ x n ∧ x n ≠ 9 := by
    induction n with
    | zero => rw [start]; decide
    | succ n ih =>
      rw [nextx]
      unfold g
      split_ifs <;> omega
  have roundoff (n : ℕ) : 4 * (x n : ℚ) - 1 ≤
      3 * ((x (n+1) : ℚ) * 2^(if x n % 3 = 0 then 1 else 0 : ℕ)) := by
    have he : 4 * x n ≤ 3 * (x (n+1) * 2^(if x n % 3 = 0 then 1 else 0 : ℕ)) + 1 := by
      rw [nextx]
      unfold g
      split_ifs <;> norm_num <;> omega
    rw [sub_le_iff_le_add]
    exact_mod_cast he
  have grow (r : ℚ) (n : ℕ) (h : (x n : ℚ) * r * 3 ≤ 4 * (x n : ℚ) - 1) :
      w n * r ≤ w (n+1) := by
    have aux : (x n : ℚ) * r ≤ (x (n+1) : ℚ) *
        2^(if x n % 3 = 0 then 1 else 0 : ℕ) := by linarith only [h, roundoff n]
    have zz : z (n+1) = z n + (if x n % 3 = 0 then 1 else 0) := sum_range_succ _ _
    unfold w
    rw [zz, pow_add, mul_right_comm (x n : ℚ) _ r, mul_comm ((2 : ℚ)^(z n)),
      ← mul_assoc (x (n+1) : ℚ)]
    exact mul_le_mul_of_nonneg_right aux (by positivity)
  have coarse : ∀ n, 0 ≤ n → 64 * (9/7 : ℚ)^n ≤ w n := by
    refine geometric w 64 (9/7) 0 (by norm_num) (by simp [w,z,start]) ?_
    intro i _
    apply grow
    have h : 8 ≤ (x i : ℚ) := by exact_mod_cast (floorx i).1
    linarith only [h]
  change ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
    360 * ∑ i ∈ range n, (if x i % 9 = 0 then 1 else 0 : ℕ) ≤ 41 * n at sparse
  obtain ⟨M, hm⟩ := sparse
  change ∀ L : ℕ, ∃ n : ℕ, L ≤ n ∧
    19 * n ≤ 90 * ∑ i ∈ range n, (if x i % 6 = 3 then 1 else 0 : ℕ)
  intro L
  by_contra! bad
  let N := max M L
  have few (n : ℕ) (hn : N ≤ n) : 40*z n ≤ 13*n := by
    have hb := bad n ((le_max_right M L).trans hn)
    have hd := hm n ((le_max_left M L).trans hn)
    have eq := boundary x start edge n
    unfold z
    omega
  have large (n : ℕ) (hn : N ≤ n) : 64 ≤ x n :=
    escape (x n) (z n) n (few n hn) (coarse n (Nat.zero_le n))
  let c := w N / (85/64 : ℚ)^N
  have pos : 0 < c := by
    have hx : 0 < x N := lt_of_lt_of_le (by decide : 0 < 64) (large N le_rfl)
    unfold c w
    positivity
  refine incompatible x z N c pos few ?_ dip
  refine geometric w c (85/64) N (by norm_num) ?_ ?_
  · unfold c
    rw [div_mul_cancel₀ _ (by positivity)]
  · intro n hn
    apply grow
    have h : 64 ≤ (x n : ℚ) := by exact_mod_cast large n hn
    linarith only [h]

end OMA.R_OeisA223086_conjecture_R2_H2_R1
