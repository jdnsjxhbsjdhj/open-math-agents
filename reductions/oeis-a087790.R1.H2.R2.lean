import OMAReductions.R_oeis_a087790_R1

/-!
Compare a block of three inputs with the two image classes modulo four.
The centered sums satisfy 2 G(3m) = G(4m) + R(m) even in the presence
of nonreturning starts. A quadratic growth bound suffices to eliminate
the boundary term in the iteration from shorter to longer intervals.
-/

-- Credit: @kumagi

namespace OMA.R_oeis_a087790_R1_H2_R2

open Filter Asymptotics Finset

/-- A linear upper bound on individual finite return times. -/
def H1 : Prop :=
  ∀ f : ℕ → ℤ, (∀ n, -1 ≤ f n) → (∀ n, 3 ∣ n → f n = 1) →
    (∀ n, ¬3 ∣ n → f n = if f ((4*n+2)/3) = -1 then -1 else 1 + f ((4*n+2)/3)) →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, (f n : ℝ) ≤ B * (n+1 : ℝ)

/-- Square-root cancellation against the periodic signs -,-,+,+, with
a correction for nonreturns in the last two classes. -/
def H2 : Prop :=
  ∀ f : ℕ → ℤ, (∀ n, -1 ≤ f n) → (∀ n, 3 ∣ n → f n = 1) →
    (∀ n, ¬3 ∣ n → f n = if f ((4*n+2)/3) = -1 then -1 else 1 + f ((4*n+2)/3)) →
    ∃ D : ℝ, 0 ≤ D ∧ ∀ m : ℕ,
      |∑ j ∈ range m, ((f (4*j+2) : ℝ) + f (4*j+3) - f (4*j) - f (4*j+1) -
        (if f (4*j+2) = -1 then 2 else 0) - (if f (4*j+3) = -1 then 2 else 0))| ≤
      D * Real.sqrt m

theorem block (f : ℕ → ℤ) (hd : ∀ n, 3 ∣ n → f n = 1)
    (hr : ∀ n, ¬3 ∣ n → f n = if f ((4*n+2)/3) = -1 then -1 else 1 + f ((4*n+2)/3))
    (m : ℕ) :
    2 * (∑ k ∈ range (3*m), ((f k : ℝ) - 3)) =
    (∑ k ∈ range (4*m), ((f k : ℝ) - 3)) +
    ∑ j ∈ range m, ((f (4*j+2) : ℝ) + f (4*j+3) - f (4*j) - f (4*j+1) -
        (if f (4*j+2) = -1 then 2 else 0) - (if f (4*j+3) = -1 then 2 else 0)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h0 := hd (3*m) (by omega)
    have h1 := hr (3*m+1) (by omega)
    have h2 := hr (3*m+2) (by omega)
    rw [show (4*(3*m+1)+2)/3 = 4*m+2 by omega] at h1
    rw [show (4*(3*m+2)+2)/3 = 4*m+3 by omega] at h2
    rw [Nat.mul_succ, Nat.mul_succ]
    simp only [sum_range_succ, h0, h1, h2, Int.cast_one, Int.cast_add,
      Int.cast_ite, Int.cast_neg]
    split_ifs with a b b <;> (try simp only [a, b, Int.cast_neg, Int.cast_one]) <;> linarith only [ih]

/-- Choose a neighboring multiple of three on the favorable side.
Only a lower bound on increments is used, so no bound on a single
large positive jump enters the rounding error. -/
theorem nearby (G : ℕ → ℝ) (mono : Monotone (fun n : ℕ => G n + 4 * n))
    (n : ℕ) (hn : 64 ≤ n) :
    ∃ m : ℕ, n ≤ 4*m ∧ 8*(4*m) ≤ 11*n ∧ |G n| ≤ |G (3*m)| + 8 := by
  by_cases pos : 0 ≤ G n
  · let m := (n+2)/3
    have le : n ≤ 3*m := by unfold m; omega
    have gap : ((3*m : ℕ) : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast (show 3*m ≤ n+2 by unfold m; omega)
    refine ⟨m, by omega, by unfold m; omega, ?_⟩
    rw [abs_of_nonneg pos]
    have H := mono le
    dsimp only at H
    linarith [le_abs_self (G (3*m))]
  · let m := n/3
    have le : 3*m ≤ n := by unfold m; omega
    have gap : (n : ℝ) ≤ ((3*m : ℕ) : ℝ) + 2 := by exact_mod_cast (show n ≤ 3*m+2 by unfold m; omega)
    refine ⟨m, by unfold m; omega, by omega, ?_⟩
    rw [abs_of_neg (lt_of_not_ge pos)]
    have H := mono le
    dsimp only at H
    linarith [neg_le_abs (G (3*m))]

theorem contract (G : ℕ → ℝ) (A D : ℝ) (ha : 0 ≤ A) (hd : 0 ≤ D)
    (mono : Monotone (fun n : ℕ => G n + 4 * n))
    (growth : ∀ n : ℕ, |G n| ≤ A * (n : ℝ)^2)
    (contrast : ∀ m : ℕ, 2 * |G (3*m)| ≤ |G (4*m)| + D * Real.sqrt m)
    (n : ℕ) (hn : 64 ≤ n) :
    |G n| ≤ (2 * D + 32) * Real.sqrt n := by
  let K := 2 * D + 32
  have hK : 0 ≤ K := by unfold K; positivity
  have iter (j : ℕ) (t : ℕ) (ht : 64 ≤ t) :
      |G t| ≤ K * Real.sqrt t + (19/20 : ℝ)^j * A * (t : ℝ)^2 := by
    induction j generalizing t with
    | zero =>
      rw [pow_zero, one_mul]
      exact (growth t).trans (le_add_of_nonneg_left (by positivity))
    | succ j ih =>
      obtain ⟨m, low, hi, close⟩ := nearby G mono t ht
      have ratio : 8 * ((4*m : ℕ) : ℝ) ≤ 11 * (t : ℝ) := by exact_mod_cast hi
      have sr : Real.sqrt (4*m : ℕ) ≤ (3/2 : ℝ) * Real.sqrt t := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        linarith
      have sm : Real.sqrt m ≤ Real.sqrt t := Real.sqrt_le_sqrt (by exact_mod_cast (show m ≤ t by omega))
      have one : 1 ≤ Real.sqrt t := (Real.le_sqrt (by norm_num) (by positivity)).mpr
        (by norm_num; exact_mod_cast (show 1 ≤ t by omega))
      have sq : ((4*m : ℕ) : ℝ)^2 ≤ 19/10 * (t : ℝ)^2 := by
        have h := (sq_le_sq₀ (by positivity) (by positivity)).mpr ratio
        nlinarith [sq_nonneg (t : ℝ)]
      have weighted := mul_le_mul_of_nonneg_left sq
        (show 0 ≤ (19/20 : ℝ)^j * A by positivity)
      have hsr := mul_le_mul_of_nonneg_left sr hK
      have hsm := mul_le_mul_of_nonneg_left sm hd
      have prev := ih (4*m) (by omega)
      rw [pow_succ]
      unfold K at hsr prev ⊢
      linarith only [prev, close, contrast m, weighted, hsr, hsm, one]
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 19/20) (by norm_num : (19/20 : ℝ) < 1)
  have endlim := ((lim.mul_const A).mul_const ((n : ℝ)^2)).const_add (K * Real.sqrt n)
  have bound := ge_of_tendsto endlim (Eventually.of_forall (fun j => iter j n hn))
  simpa [K] using bound

theorem main : H1 → H2 → OMA.R_oeis_a087790_R1.H2 := by
  intro lin can f hl hd hr
  obtain ⟨B, hb, point⟩ := lin f hl hd hr
  obtain ⟨D, hD, disc⟩ := can f hl hd hr
  let G := fun n : ℕ => ∑ k ∈ range n, ((f k : ℝ) - 3)
  have low (k : ℕ) : (-1 : ℝ) ≤ f k := by exact_mod_cast hl k
  have mono : Monotone (fun n : ℕ => G n + 4 * n) := by
    apply monotone_nat_of_le_succ
    intro n
    simp only [G, sum_range_succ, Nat.cast_add, Nat.cast_one]
    linarith [low n]
  have growth (n : ℕ) : |G n| ≤ (B+4) * (n : ℝ)^2 := by
    apply (abs_sum_le_sum_abs _ _).trans
    by_cases h : n = 0
    · simp [h]
    calc
      _ ≤ ∑ _k ∈ range n, ((B+4) * (n : ℝ)) := by
        apply sum_le_sum
        intro k hk
        have kn : (k : ℝ)+1 ≤ n := by exact_mod_cast (mem_range.mp hk)
        have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        exact abs_le.mpr ⟨by nlinarith [low k], by nlinarith [point k]⟩
      _ = _ := by simp; ring
  have contrast (m : ℕ) : 2 * |G (3*m)| ≤ |G (4*m)| + D * Real.sqrt m := by
    unfold G
    rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul, block f hd hr m]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (disc m))
  apply IsBigO.of_bound (2 * (2*D+32) + 3)
  filter_upwards [eventually_ge_atTop 64] with n hn
  have key := contract G (B+4) D (by positivity) hD mono growth contrast (n+1) (by omega)
  have sr : Real.sqrt ((n+1 : ℕ) : ℝ) ≤ 2 * Real.sqrt n := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    push_cast
    linarith [show (64 : ℝ) ≤ n by exact_mod_cast hn]
  have one : 1 ≤ Real.sqrt n := (Real.le_sqrt (by norm_num) (by positivity)).mpr
    (by norm_num; exact_mod_cast (show 1 ≤ n by omega))
  have eq : (∑ k ∈ range (n+1), (f k : ℝ)) - 3 * n = G (n+1) + 3 := by
    simp [G, sum_sub_distrib]
    ring
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), eq]
  apply (abs_add_le _ _).trans
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  linarith [mul_le_mul_of_nonneg_left sr (show 0 ≤ 2*D+32 by positivity)]

end OMA.R_oeis_a087790_R1_H2_R2
