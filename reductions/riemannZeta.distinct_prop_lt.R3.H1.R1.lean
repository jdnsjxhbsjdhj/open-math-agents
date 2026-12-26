import OMAReductions.R_riemannZeta_distinct_prop_lt_R3

/-!
# A pair correlation criterion for the dyadic three-point bound

Use the normalized ordinates of all zeros in the window, with multiplicity.
Each row of the pair sum pays the clipped cost of its zero. A simple zero off
the line uses the entry for its reflection as well as the diagonal. At a simple
zero on the line the rest of the row is free. Orient each selected triangle
cyclically so each edge can be charged to a different free row.

The analytic estimate below concerns one fixed, damped test function, with
no choice of blocks. It is a sufficient pair correlation hypothesis.
-/

namespace OMA.R_riemannZeta_distinct_prop_lt_R3_H1_R1

open ZetaZeros Filter Classical
noncomputable section

private def K (x : ℝ) : ℝ :=
  (Real.sinc (Real.pi * x - 1 / Real.sqrt 2) + Real.sinc (Real.pi * x + 1 / Real.sqrt 2)) /
    (2 * Real.sinc (1 / Real.sqrt 2))

private def weight (x : ℝ) : ℝ := K x ^ 2 / (1 + (x / 100) ^ 2)

private def height (T : ℝ) (z : ℂ) := z.im * (Real.log T / (2 * Real.pi))

private def mult (z : ℂ) := analyticOrderNatAt riemannZeta z

private def entry (T : ℝ) (z w : ℂ) : ℝ :=
  (mult z : ℝ) * mult w * weight (height T z - height T w)

private lemma weight_zero : weight 0 = 1 := by
  have hp : 0 < 1 / Real.sqrt 2 := by positivity
  have hs : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hl : 1 / Real.sqrt 2 < Real.pi :=
    lt_trans ((div_lt_one (by positivity : 0 < Real.sqrt 2)).mpr hs)
      (by linarith [Real.pi_gt_three])
  have h : 0 < Real.sinc (1 / Real.sqrt 2) := by
    rw [Real.sinc_of_ne_zero hp.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi hp hl) hp
  have hK : K 0 = 1 := by
    simp only [K, mul_zero, zero_sub, Real.sinc_neg, zero_add, ← two_mul]
    exact div_self (by positivity)
  simp [weight, hK]

private lemma reverse_edge (x y : ℝ) : K (y - x) = K (x - y) := by
  unfold K
  rw [show Real.pi * (y - x) - 1 / Real.sqrt 2 =
        -(Real.pi * (x - y) + 1 / Real.sqrt 2) by ring,
      show Real.pi * (y - x) + 1 / Real.sqrt 2 =
        -(Real.pi * (x - y) - 1 / Real.sqrt 2) by ring,
      Real.sinc_neg, Real.sinc_neg, add_comm]

private lemma local_weight {d : ℝ} (hd : |d| ≤ 100) : K d ^ 2 / 4 ≤ weight d := by
  have ⟨h₁, h₂⟩ := abs_le.mp hd
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  nlinarith [mul_nonneg (show 0 ≤ 100 - d by linarith) (show 0 ≤ d + 100 by linarith)]

private def cost (z : ℂ) : ℝ :=
  max (2 * (mult z : ℝ)) (4 * mult z - 4) -
    if z.re = 1 / 2 ∧ mult z = 1 then 1 else 0

private def spare (T : ℝ) (Z : Finset ℂ) (z : ℂ) :=
  (∑ w ∈ Z, entry T z w) - cost z

private lemma entry_nonneg (T : ℝ) (z w : ℂ) : 0 ≤ entry T z w := by
  unfold entry weight
  positivity

private lemma row_bound (hr :
  ∀ (a b : ℝ) (z : ℂ), z ∈ nontrivialZeros riemannZeta a b →
    analyticOrderNatAt riemannZeta z = 1 →
    1 - star z ∈ nontrivialZeros riemannZeta a b ∧
      analyticOrderNatAt riemannZeta (1 - star z) = 1) {T : ℝ} {Z : Finset ℂ}
    (hZ : (Z : Set ℂ) = nontrivialZeros riemannZeta T (2 * T))
    (z : ℂ) (hz : z ∈ Z) : 0 ≤ spare T Z z := by
  apply sub_nonneg.mpr
  have diag : entry T z z = (mult z : ℝ) ^ 2 := by
    simp [entry, weight_zero, pow_two]
  have base := Finset.single_le_sum (f := entry T z)
    (fun w _ => entry_nonneg T z w) hz
  rw [diag] at base
  by_cases hm : mult z = 1
  · by_cases hl : z.re = 1 / 2
    · norm_num [cost, hm, hl] at base ⊢
      exact base
    have he : z ∈ nontrivialZeros riemannZeta T (2 * T) := by rw [← hZ]; exact hz
    obtain ⟨hw, heq⟩ := hr T (2 * T) z he hm
    rw [← hZ] at hw
    have hne : 1 - star z ≠ z := by
      intro he'
      have h := congrArg Complex.re he'
      simp at h
      exact hl (by linarith)
    have hoff := Finset.single_le_sum (f := entry T z)
      (fun w _ => entry_nonneg T z w) (Finset.mem_erase.mpr ⟨hne, show 1 - star z ∈ Z from hw⟩)
    have he' : mult (1 - star z) = 1 := heq
    have hh : height T (1 - star z) = height T z := by simp [height]
    rw [← Finset.add_sum_erase Z (entry T z) hz, diag]
    have hunit : entry T z (1 - star z) = 1 := by
      rw [entry, hh, sub_self, weight_zero, hm, he']
      norm_num
    rw [hunit] at hoff
    norm_num [cost, hl, hm]
    linarith
  · refine le_trans ?_ base
    simp only [cost, hm, and_false, if_false, sub_zero]
    apply max_le
    · by_cases h : mult z = 0
      · simp [h]
      have h₂ : (2 : ℝ) ≤ mult z := by exact_mod_cast (show 2 ≤ mult z by omega)
      nlinarith
    · nlinarith [sq_nonneg ((mult z : ℝ) - 2)]

private lemma edge_bound {T : ℝ} {Z : Finset ℂ} {z w : ℂ}
    (hz : z ∈ Z) (hl : z.re = 1 / 2) (hm : mult z = 1)
    (hw : w ∈ Z) (hw' : mult w = 1) (hne : w ≠ z)
    (hd : |height T z - height T w| ≤ 100) :
    K (height T z - height T w) ^ 2 / 4 ≤ spare T Z z := by
  have hoff := Finset.single_le_sum (f := entry T z)
    (fun u _ => entry_nonneg T z u) (Finset.mem_erase.mpr ⟨hne, hw⟩)
  have hc : cost z = 1 := by norm_num [cost, hl, hm]
  have hzz : entry T z z = 1 := by simp [entry, weight_zero, hm]
  have hzw : entry T z w = weight (height T z - height T w) := by simp [entry, hm, hw']
  unfold spare
  rw [← Finset.add_sum_erase Z (entry T z) hz, hc, hzz, add_sub_cancel_left]
  exact (local_weight hd).trans (hzw ▸ hoff : weight (height T z - height T w) ≤ _)

/-- Reflection preserves simple zeros inside a horizontal window. -/
def H1 : Prop :=
  ∀ (a b : ℝ) (z : ℂ), z ∈ nontrivialZeros riemannZeta a b →
    analyticOrderNatAt riemannZeta z = 1 →
    1 - star z ∈ nontrivialZeros riemannZeta a b ∧
      analyticOrderNatAt riemannZeta (1 - star z) = 1

/-- Upper estimate for the damped pair sum over all ordered pairs, diagonal included. -/
def H2 : Prop :=
  let kernel := fun x : ℝ =>
    (Real.sinc (Real.pi * x - 1 / Real.sqrt 2) + Real.sinc (Real.pi * x + 1 / Real.sqrt 2)) /
      (2 * Real.sinc (1 / Real.sqrt 2))
  let test := fun x : ℝ => kernel x ^ 2 / (1 + (x / 100) ^ 2)
  let m := analyticOrderNatAt riemannZeta
  ∀ ε : ℝ, 0 < ε → ∀ᶠ T : ℝ in atTop,
    ∀ Z : Finset ℂ, (Z : Set ℂ) = nontrivialZeros riemannZeta T (2 * T) →
      let y := fun z : ℂ => z.im * (Real.log T / (2 * Real.pi))
      (∑ z ∈ Z, ∑ w ∈ Z, (m z : ℝ) * m w * test (y z - y w)) ≤
        (montgomeryTaylorConst⁻¹ + ε) * N riemannZeta T (2 * T)

theorem main : H1 → H2 → OMA.R_riemannZeta_distinct_prop_lt_R3.H1 := by
  intro hr hpair ε hε
  filter_upwards [hpair ε hε] with T hT
  intro Z hZ
  let S := Z.filter fun z => z.re = 1 / 2 ∧ mult z = 1
  intro _ _ _ n x hx hinj hd
  have liftX : ∀ p : Fin n × Fin 3, ∃ z ∈ S, height T z = x p.1 p.2 := by
    intro p
    exact Finset.mem_image.mp (show x p.1 p.2 ∈ S.image (height T) from hx p.1 p.2)
  choose f hf hfx using liftX
  have hfi : Function.Injective f := by
    intro p q he
    apply hinj
    exact (hfx p).symm.trans ((congrArg (height T) he).trans (hfx q))
  have edge (i : Fin n) (j k : Fin 3) (hne : k ≠ j) :
      K (x i j - x i k) ^ 2 / 4 ≤ spare T Z (f (i, j)) := by
    obtain ⟨hz, hl, hm⟩ := Finset.mem_filter.mp (hf (i, j))
    obtain ⟨hw, _, hw'⟩ := Finset.mem_filter.mp (hf (i, k))
    have he : f (i, k) ≠ f (i, j) := fun h => hne (congrArg Prod.snd (hfi h))
    have h := edge_bound (T := T) hz hl hm hw hw' he
      (by rw [hfx, hfx]; exact hd i j k)
    rw [hfx, hfx] at h
    exact h
  have blocks :
      (∑ i, (K (x i 0 - x i 1) ^ 2 + K (x i 1 - x i 2) ^ 2 +
        K (x i 0 - x i 2) ^ 2)) / 4 ≤ ∑ z ∈ Z, spare T Z z := by
    have sub : Finset.univ.image f ⊆ Z := by
      intro z hz
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hz
      exact (Finset.mem_filter.mp (hf p)).1
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (f := spare T Z)
      sub (fun z hz _ => row_bound hr hZ z hz))
    rw [Finset.sum_image hfi.injOn, Fintype.sum_prod_type, Finset.sum_div]
    apply Finset.sum_le_sum
    intro i _
    rw [Fin.sum_univ_three, add_div, add_div, reverse_edge (x i 2) (x i 0)]
    exact add_le_add (add_le_add (edge i 0 1 (by decide)) (edge i 1 2 (by decide)))
      (edge i 2 0 (by decide))
  have account : (∑ z ∈ Z, spare T Z z) =
      (∑ z ∈ Z, ∑ w ∈ Z, entry T z w) -
        ((∑ z ∈ Z, max (2 * (mult z : ℝ)) (4 * mult z - 4)) - S.card) := by
    simp only [spare, cost, Finset.sum_sub_distrib, Finset.sum_boole, S]
  rw [account] at blocks
  exact (le_sub_iff_add_le'.mp blocks).trans (hT Z hZ)

end
end OMA.R_riemannZeta_distinct_prop_lt_R3_H1_R1
