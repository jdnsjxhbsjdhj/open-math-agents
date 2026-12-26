import OMAReductions.R_oeis_a372700_R1

-- Reduction oeis-a372700.R1.H2.R1 of step oeis-a372700.R1.H2
-- Credit: @erubboli

/-!
A first-order frequency test for sign changes. Use the triangular rows
of the Möbius array, divided by their index. The two proposed estimates
concern only linear sums, without second or third moments. They ask for
cancellation at zero frequency and a surviving logarithmic frequency.
Neither estimate is asserted here.

If the square sums were eventually nonnegative, summation by parts would
bound any fixed logarithmic twist by the untwisted sum times 1 + |t|,
up to a bounded term from the initial segment. The proof retains the
boundary term, so no separate growth bound for the square sums is needed.
-/

namespace OMA.R_oeis_a372700_R1_H2_R1

open Filter Finset ArithmeticFunction Asymptotics OMA.S_oeis_a372700

/-- Cancellation on the logarithmic scale at frequency zero. -/
def H1 : Prop :=
  let b (k : ℕ) := ((∑ j ∈ Icc 1 (k+1), moebius (j * (k+2))) : ℤ)
  (fun N : ℕ => ∑ k ∈ range N, (b k : ℝ) * (1 / (k+2 : ℝ))) =o[atTop]
    (fun N : ℕ => Real.log N)

/-- A nonvanishing frequency in the triangular rows. -/
def H2 : Prop :=
  let b (k : ℕ) := ((∑ j ∈ Icc 1 (k+1), moebius (j * (k+2))) : ℤ)
  ∃ t θ : ℝ, t ≠ 0 ∧ ¬ (fun N : ℕ => ∑ k ∈ range N,
    (b k : ℝ) * (Real.cos (t * Real.log (k+2 : ℝ) + θ) / (k+2 : ℝ))) =o[atTop]
      (fun N : ℕ => Real.log N)

lemma row_step (n : ℕ) : a (n+2) = a (n+1) + 2 * ∑ j ∈ Icc 1 (n+1), moebius (j * (n+2)) := by
  have hz : moebius ((n+2) * (n+2)) = 0 := by
    apply moebius_eq_zero_of_not_squarefree
    intro hs
    have := Nat.isUnit_iff.mp (hs (n+2) (dvd_refl _))
    omega
  have he : ∑ j ∈ Icc 1 (n+1), moebius ((n+2) * j) = ∑ j ∈ Icc 1 (n+1), moebius (j * (n+2)) :=
    sum_congr rfl fun j _ => by rw [Nat.mul_comm]
  unfold a
  simp only [sum_Icc_succ_top (show 1 ≤ n+1+1 by omega), sum_add_distrib, he, hz]
  ring

lemma twist_bound (x t θ : ℝ) (hx : 0 < x) :
    |Real.cos (t * Real.log x + θ) / x - Real.cos (t * Real.log (x+1) + θ) / (x+1)| ≤
      (1 + |t|) * (1/x - 1/(x+1)) := by
  have hp : 0 < x+1 := by positivity
  have hd : 1/x - 1/(x+1) = 1/x/(x+1) := by field_simp; ring
  have hl : Real.log (x+1) - Real.log x ≤ 1/x := by
    rw [← Real.log_div hp.ne' hx.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hp hx)).trans ?_
    field_simp
    linarith
  let u := Real.cos (t * Real.log x + θ)
  let v := Real.cos (t * Real.log (x+1) + θ)
  have huv : |u-v| ≤ |t| * (1/x) := by
    apply (Real.abs_cos_sub_cos_le _ _).trans
    rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hx (by linarith : x ≤ x+1)))]
    exact mul_le_mul_of_nonneg_left hl (abs_nonneg _)
  change |u/x - v/(x+1)| ≤ _
  rw [show u/x - v/(x+1) = u * (1/x - 1/(x+1)) + (u-v)/(x+1) by ring, hd]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_div (u-v), abs_of_pos hp, abs_of_pos (by positivity : 0 < 1/x/(x+1))]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_right (show |u| ≤ 1 from Real.abs_cos_le_one _)
    (by positivity : 0 ≤ 1/x/(x+1))) (div_le_div_of_nonneg_right huv hp.le))
  exact le_of_eq (by ring)

lemma abel_bound (f b w v : ℕ → ℝ) (L : ℝ) (K : ℕ)
    (hf : ∀ n ≥ K, 0 ≤ f n) (hd : ∀ n, f (n+1) - f n = b n)
    (hv : ∀ n, |v n| ≤ L * w n) (hs : ∀ n, |v n - v (n+1)| ≤ L * (w n - w (n+1))) :
    ∃ C : ℝ, ∀ n ≥ K, |∑ k ∈ range n, b k * v (k+1)| ≤
      C + L * ∑ k ∈ range n, b k * w (k+1) := by
  let partialSum (g : ℕ → ℝ) (n : ℕ) := (∑ k ∈ range n, b k * g (k+1)) - f n * g n
  have step (g : ℕ → ℝ) (n : ℕ) :
      partialSum g (n+1) = partialSum g n + f n * (g n - g (n+1)) := by
    simp only [partialSum, sum_range_succ, ← hd]
    ring
  let C := |partialSum v K| - L * partialSum w K
  have h (n : ℕ) (hn : K ≤ n) : |partialSum v n| ≤ C + L * partialSum w n := by
    induction n, hn using Nat.le_induction with
    | base => unfold C; linarith
    | succ n hn ih =>
      rw [step, step]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg (hf n hn)]
      linarith [mul_le_mul_of_nonneg_left (hs n) (hf n hn)]
  refine ⟨C, fun n hn => ?_⟩
  rw [show (∑ k ∈ range n, b k * v (k+1)) = partialSum v n + f n * v n by
    exact (sub_add_cancel _ _).symm]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (hf n hn)]
  have hb := h n hn
  dsimp only [partialSum] at hb ⊢
  linarith [mul_le_mul_of_nonneg_left (hv n) (hf n hn)]

theorem main : H1 → H2 → OMA.R_oeis_a372700_R1.H2 := by
  intro h1 h2
  obtain ⟨t, θ, _, htwist⟩ := h2
  by_contra hfinite
  have hfinite : Set.Finite {n : ℕ | a n < 0} := Set.not_infinite.mp hfinite
  obtain ⟨K, hK⟩ := hfinite.bddAbove
  let f := fun k : ℕ => (a (k+1) : ℝ) / 2
  let b := fun k : ℕ => ((∑ j ∈ Icc 1 (k+1), moebius (j * (k+2)) : ℤ) : ℝ)
  let w := fun k : ℕ => 1 / (k+1 : ℝ)
  let v := fun k : ℕ => Real.cos (t * Real.log (k+1 : ℝ) + θ) / (k+1 : ℝ)
  let L := 1 + |t|
  have hf (n : ℕ) (hn : K ≤ n) : 0 ≤ f n := by
    have ha : 0 ≤ a (n+1) := le_of_not_gt fun h => (Nat.lt_succ_of_le hn).not_ge (hK h)
    exact div_nonneg (by exact_mod_cast ha) (by norm_num)
  have hd (n : ℕ) : f (n+1) - f n = b n := by
    dsimp only [f, b]
    rw [row_step, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
    ring
  have hv (n : ℕ) : |v n| ≤ L * w n := by
    unfold v L w
    rw [abs_div, abs_of_pos (by positivity : 0 < (n:ℝ)+1), mul_one_div]
    exact div_le_div_of_nonneg_right ((Real.abs_cos_le_one _).trans
      (le_add_of_nonneg_right (abs_nonneg _))) (by positivity)
  have hs (n : ℕ) : |v n - v (n+1)| ≤ L * (w n - w (n+1)) := by
    simpa [v, L, w] using twist_bound ((n : ℝ)+1) t θ (by positivity)
  obtain ⟨C,hC⟩ := abel_bound f b w v L K hf hd hv hs
  let B := fun N : ℕ => ∑ k ∈ range N, b k * w (k+1)
  let D := fun N : ℕ => ∑ k ∈ range N, b k * v (k+1)
  have hb : B =o[atTop] (fun N : ℕ => Real.log N) := by
    simpa only [H1, B, w, b, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using h1
  have hconst : (fun _ : ℕ => C) =o[atTop] (fun N : ℕ => Real.log N) := by
    apply isLittleO_const_left.mpr
    right
    exact tendsto_atTop_mono (fun n : ℕ => show Real.log n ≤ ‖Real.log (n : ℝ)‖ by
      rw [Real.norm_eq_abs]; exact le_abs_self _) (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hbound : D =O[atTop] (fun n => C + L * B n) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop K] with n hn
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (hC n hn).trans (le_abs_self _)
  have hD := hbound.trans_isLittleO (hconst.add (hb.const_mul_left L))
  apply htwist
  simpa only [D, v, b, Nat.cast_add, Nat.cast_one, add_assoc, one_add_one_eq_two] using hD

end OMA.R_oeis_a372700_R1_H2_R1
