import FormalConjectures.Wikipedia.BatemanHornConjecture

-- Reduction BatemanHornConjecture.bateman_horn_conjecture.R2
-- Credit: @TheBeems

/-!
Recover the pointwise prime count from one integrated asymptotic.
Multiplying the count by the log power before integration gives a
nondecreasing function with a quadratic primitive asymptotic. Two
secant bounds then suffice, with no uniform error term in the dilation.
-/

namespace OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R2

open Polynomial Asymptotics Filter Topology BatemanHornConjecture MeasureTheory

lemma secant_bound (F : ℝ → ℝ) (hF : Monotone F) (x y : ℝ) :
    (y - x) * F x ≤ (∫ t in (1 : ℝ)..y, F t) - ∫ t in (1 : ℝ)..x, F t := by
  rw [intervalIntegral.integral_interval_sub_left
    (hF.intervalIntegrable (μ := volume) (a := 1) (b := y))
    (hF.intervalIntegrable (μ := volume) (a := 1) (b := x))]
  rcases le_total x y with h | h
  · have hle : (∫ _t in x..y, F x) ≤ ∫ t in x..y, F t :=
      intervalIntegral.integral_mono_on h intervalIntegrable_const hF.intervalIntegrable
        (fun t ht => hF ht.1)
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hle
  · have hle : (∫ t in y..x, F t) ≤ ∫ _t in y..x, F x :=
      intervalIntegral.integral_mono_on h hF.intervalIntegrable intervalIntegrable_const
        (fun t ht => hF ht.2)
    rw [intervalIntegral.integral_symm y x]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    linarith

/-- A monotone density lemma for a quadratic primitive. -/
lemma density_of_mean (F : ℝ → ℝ) (hF : Monotone F) (a : ℝ) (ha : 0 < a)
    (hm : Tendsto (fun x : ℝ => (∫ t in (1 : ℝ)..x, F t) / x ^ 2)
      atTop (𝓝 (a / 2))) :
    Tendsto (fun x : ℝ => F x / x) atTop (𝓝 a) := by
  let T := fun x : ℝ => ∫ t in (1 : ℝ)..x, F t
  have bound (s : ℝ) (hs : 0 < s) (b : ℝ)
      (hb : a / 2 * s ^ 2 - a / 2 < b * (s - 1)) :
      ∀ᶠ x : ℝ in atTop, F x / x * (s - 1) < b * (s - 1) := by
    have hsx : Tendsto (fun x : ℝ => s * x) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos hs).2 tendsto_id
    have hlim : Tendsto (fun x : ℝ => T (s * x) / (s * x) ^ 2 * s ^ 2 - T x / x ^ 2)
        atTop (𝓝 (a / 2 * s ^ 2 - a / 2)) :=
      ((hm.comp hsx).mul_const (s ^ 2)).sub hm
    filter_upwards [eventually_gt_atTop (0 : ℝ), hlim.eventually (gt_mem_nhds hb)]
      with x hx hlt
    change T (s * x) / (s * x) ^ 2 * s ^ 2 - T x / x ^ 2 < b * (s - 1) at hlt
    calc
      F x / x * (s - 1) = (s * x - x) * F x / x ^ 2 := by field_simp [hx.ne'] <;> ring
      _ ≤ (T (s * x) - T x) / x ^ 2 :=
        div_le_div_of_nonneg_right (secant_bound F hF x (s * x)) (sq_nonneg x)
      _ = T (s * x) / (s * x) ^ 2 * s ^ 2 - T x / x ^ 2 := by field_simp [hx.ne', hs.ne'] <;> ring
      _ < b * (s - 1) := hlt
  apply tendsto_order.2
  constructor
  · intro b hb
    have hl : max 0 (2 * b / a - 1) < 1 := by
      refine max_lt (by norm_num) ?_
      have h : 2 * b / a < 2 := (div_lt_iff₀ ha).2 (by linarith)
      linarith
    obtain ⟨s, hs, hs1⟩ := exists_between hl
    have hspos : 0 < s := lt_of_le_of_lt (le_max_left _ _) hs
    have hba : 2 * b / a - 1 < s := lt_of_le_of_lt (le_max_right _ _) hs
    have hmul := (div_lt_iff₀ ha).1 (show 2 * b / a < s + 1 by linarith)
    have hprod := mul_pos (sub_pos.mpr hs1) (sub_pos.mpr hmul)
    filter_upwards [bound s hspos b (by nlinarith only [hprod])] with x hx
    change b < F x / x
    by_contra! h
    exact (not_le.mpr hx) (mul_le_mul_of_nonpos_right h (by linarith))
  · intro b hb
    have hl : 1 < 2 * b / a - 1 := by
      have h : 2 < 2 * b / a := (lt_div_iff₀ ha).2 (by linarith)
      linarith
    obtain ⟨s, hs1, hs⟩ := exists_between hl
    have hmul := (lt_div_iff₀ ha).1 (show s + 1 < 2 * b / a by linarith)
    have hprod := mul_pos (sub_pos.mpr hs1) (sub_pos.mpr hmul)
    filter_upwards [bound s (by linarith) b (by nlinarith only [hprod])] with x hx
    change F x / x < b
    by_contra! h
    exact (not_le.mpr hx) (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hs1.le))

/-- Convergence of the ordered singular product to a positive constant. -/
def H1 : Prop :=
  ∀ S : Finset ℤ[X], S.Nonempty → (∀ f ∈ S, BunyakovskyCondition f) →
    SchinzelCondition S →
    ∃ C : ℝ, 0 < C ∧ Tendsto (BatemanHornPartialProduct S) atTop (𝓝 C)

/-- A first integral mean of the log-weighted counting function. -/
def H2 : Prop :=
  ∀ S : Finset ℤ[X], S.Nonempty → (∀ f ∈ S, BunyakovskyCondition f) →
    SchinzelCondition S →
    ∀ C : ℝ, 0 < C → Tendsto (BatemanHornPartialProduct S) atTop (𝓝 C) →
      Tendsto (fun x : ℝ =>
        (∫ t in (1 : ℝ)..x, (CountSimultaneousPrimes S t : ℝ) *
          (Real.log (max 1 t)) ^ S.card) / x ^ 2)
        atTop (𝓝 ((C / (DegreesProduct S : ℝ)) / 2))

theorem main : H1 → H2 → type_of% @BatemanHornConjecture.bateman_horn_conjecture := by
  intro h1 h2 S hn hf hs
  obtain ⟨C, hC, hlim⟩ := h1 S hn hf hs
  refine ⟨C, hC, hlim, ?_⟩
  let a : ℝ := C / (DegreesProduct S : ℝ)
  have hD : 0 < DegreesProduct S := by
    unfold DegreesProduct
    exact Finset.prod_pos fun f hmem =>
      natDegree_pos_iff_degree_pos.2 (lt_of_lt_of_le (by norm_num) (hf f hmem).1)
  have ha : 0 < a := div_pos hC (by exact_mod_cast hD)
  let F := fun t : ℝ => (CountSimultaneousPrimes S t : ℝ) * (Real.log (max 1 t)) ^ S.card
  have mono : Monotone F := by
    intro x y hxy
    have hc : CountSimultaneousPrimes S x ≤ CountSimultaneousPrimes S y := by
      unfold CountSimultaneousPrimes
      apply Finset.card_le_card
      intro n hn'
      obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hn'
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (lt_of_lt_of_le (Finset.mem_range.mp hr) (Nat.add_le_add_right (Nat.floor_mono hxy) 1)), hp⟩
    have hx : 0 ≤ Real.log (max 1 x) := Real.log_nonneg (le_max_left _ _)
    have hlog := Real.log_le_log (show 0 < max 1 x from lt_of_lt_of_le zero_lt_one
      (le_max_left _ _)) (max_le_max le_rfl hxy)
    exact mul_le_mul (Nat.cast_le.mpr hc) (pow_le_pow_left₀ hx hlog S.card)
      (pow_nonneg hx _) (Nat.cast_nonneg _)
  have h := density_of_mean F mono a ha (h2 S hn hf hs C hC hlim)
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hr : Tendsto (fun x : ℝ => F x / x / a) atTop (𝓝 1) := by
    simpa only [div_self ha.ne'] using h.div_const a
  apply hr.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  change F x / x / a = (CountSimultaneousPrimes S x : ℝ) / (a * x / (Real.log x) ^ S.card)
  dsimp only [F]
  rw [max_eq_right hx.le]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end OMA.R_BatemanHornConjecture_bateman_horn_conjecture_R2
