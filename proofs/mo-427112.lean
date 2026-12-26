import OMAStatements.S_mo_427112
import Mathlib

namespace OMA.P_mo_427112

open MeasureTheory Set Finset Real

/-- the summand of `L_n(-r)` -/
noncomputable def term (n m : ℕ) (r : ℝ) : ℝ :=
  (Nat.factorial n : ℝ) / ((Nat.factorial m : ℝ) ^ 2 * (Nat.factorial (n - m) : ℝ)) * r ^ m

/-- Cauchy-Schwarz weights -/
noncomputable def w (n j m : ℕ) : ℝ := (n.choose m : ℝ) * (j.choose m : ℝ)

/-- coefficients of the majorant -/
noncomputable def c (n j m : ℕ) : ℝ :=
  w n j m ^ 2 * ((Nat.factorial m : ℝ) ^ 2 * (Nat.factorial (n - m) : ℝ)) / (Nat.factorial n : ℝ)

/-- the majorant -/
noncomputable def G (n j : ℕ) (r : ℝ) : ℝ :=
  ∑ m ∈ range (n + 1), c n j m * (Real.exp (-r) * r ^ (j - m))

lemma lagNeg_eq (n : ℕ) (r : ℝ) : OMA.S_mo_427112.lagNeg n r = ∑ m ∈ range (n + 1), term n m r := rfl

lemma term_pos (n m : ℕ) {r : ℝ} (hr : 0 < r) : 0 < term n m r := by
  unfold term; positivity

lemma lag_ge_one (n : ℕ) {r : ℝ} (hr : 0 < r) : 1 ≤ OMA.S_mo_427112.lagNeg n r := by
  rw [lagNeg_eq, sum_range_succ']
  have h0 : term n 0 r = 1 := by
    unfold term; simp [Nat.factorial_ne_zero]
  rw [h0]
  have := sum_nonneg (fun m (_ : m ∈ range n) => (term_pos n (m + 1) hr).le)
  linarith

lemma lag_pos (n : ℕ) {r : ℝ} (hr : 0 < r) : 0 < OMA.S_mo_427112.lagNeg n r :=
  lt_of_lt_of_le one_pos (lag_ge_one n hr)

lemma vander (n j : ℕ) : ∑ m ∈ range (n + 1), w n j m = ((n + j).choose n : ℝ) := by
  unfold w
  rw [Nat.add_choose_eq, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  rw [← sum_range_reflect]
  refine sum_congr rfl (fun m hm => ?_)
  have hm' : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
  rw [show n + 1 - 1 - m = n - m by omega, Nat.choose_symm hm']

lemma pointwise (n j : ℕ) {r : ℝ} (hr : 0 < r) :
    (∑ m ∈ range (n + 1), w n j m) ^ 2 *
      (Real.exp (-r) * r ^ j / OMA.S_mo_427112.lagNeg n r) ≤ G n j r := by
  have T := sq_sum_div_le_sum_sq_div (range (n + 1)) (w n j) (g := fun m => term n m r)
    (fun m _ => term_pos n m hr)
  rw [← lagNeg_eq] at T
  have he : 0 ≤ Real.exp (-r) * r ^ j := by positivity
  have hL := lag_pos n hr
  calc (∑ m ∈ range (n + 1), w n j m) ^ 2 * (Real.exp (-r) * r ^ j / OMA.S_mo_427112.lagNeg n r)
      = (∑ m ∈ range (n + 1), w n j m) ^ 2 / OMA.S_mo_427112.lagNeg n r *
          (Real.exp (-r) * r ^ j) := by ring
    _ ≤ (∑ m ∈ range (n + 1), w n j m ^ 2 / term n m r) * (Real.exp (-r) * r ^ j) :=
        mul_le_mul_of_nonneg_right T he
    _ = G n j r := by
        unfold G
        rw [sum_mul]
        refine sum_congr rfl (fun m _ => ?_)
        by_cases hmj : m ≤ j
        · obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hmj
          rw [Nat.add_sub_cancel_left]
          unfold c term
          have : (0 : ℝ) < Nat.factorial n := by positivity
          have : (0 : ℝ) < Nat.factorial m := by positivity
          have : (0 : ℝ) < Nat.factorial (n - m) := by positivity
          have : (0 : ℝ) < r ^ m := by positivity
          field_simp
          ring
        · have : w n j m = 0 := by
            unfold w; rw [Nat.choose_eq_zero_of_lt (n := j) (k := m) (by omega)]; simp
          unfold c; rw [this]; simp

lemma gamma_int (p : ℕ) :
    IntegrableOn (fun r : ℝ => Real.exp (-r) * r ^ p) (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), Real.exp (-r) * r ^ p = (Nat.factorial p : ℝ) := by
  have hs : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have e : ∀ r : ℝ, Real.exp (-r) * r ^ ((p : ℝ) + 1 - 1) = Real.exp (-r) * r ^ p := by
    intro r; rw [add_sub_cancel_right, Real.rpow_natCast]
  constructor
  · have := Real.GammaIntegral_convergent hs
    simpa only [e] using this
  · have := Real.Gamma_eq_integral hs
    simp only [e] at this
    rw [← this, Real.Gamma_nat_eq_factorial]

lemma G_int (n j : ℕ) : IntegrableOn (G n j) (Ioi 0) ∧
    ∫ r in Ioi (0 : ℝ), G n j r = (Nat.factorial j : ℝ) * ∑ m ∈ range (n + 1), w n j m := by
  constructor
  · unfold G
    exact integrable_finsetSum _ (fun m _ => ((gamma_int (j - m)).1.const_mul _))
  · unfold G
    rw [integral_finsetSum _ (fun m _ => ((gamma_int (j - m)).1.const_mul _)), mul_sum]
    refine sum_congr rfl (fun m _ => ?_)
    rw [integral_const_mul, (gamma_int (j - m)).2]
    by_cases hmj : m ≤ j
    · unfold c w
      have h1 := Nat.choose_mul_factorial_mul_factorial hmj
      have hmn : m ≤ n ∨ n < m := le_or_gt m n
      rcases hmn with hmn | hmn
      · have h2 := Nat.choose_mul_factorial_mul_factorial hmn
        have h1' : (j.choose m : ℝ) * (Nat.factorial m) * (Nat.factorial (j - m)) =
            Nat.factorial j := by exact_mod_cast h1
        have h2' : (n.choose m : ℝ) * (Nat.factorial m) * (Nat.factorial (n - m)) =
            Nat.factorial n := by exact_mod_cast h2
        have : (0 : ℝ) < Nat.factorial n := by positivity
        rw [← h1']
        field_simp
        rw [← h2']
        ring
      · rw [Nat.choose_eq_zero_of_lt hmn]; simp
    · have : w n j m = 0 := by
        unfold w; rw [Nat.choose_eq_zero_of_lt (n := j) (k := m) (by omega)]; simp
      unfold c; rw [this]; simp

lemma lag_gt_one {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) : 1 < OMA.S_mo_427112.lagNeg n r := by
  rw [lagNeg_eq]
  have hsub : ({0, 1} : Finset ℕ) ⊆ range (n + 1) := by
    intro x hx; simp at hx; simp; omega
  have := sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => (term_pos n m hr).le)
  have h0 : term n 0 r = 1 := by
    unfold term; simp [Nat.factorial_ne_zero]
  rw [sum_pair (by norm_num), h0] at this
  have := term_pos n 1 hr
  linarith

lemma G_ge (n j m : ℕ) (hm : m ∈ range (n + 1)) {r : ℝ} (hr : 0 < r) :
    c n j m * (Real.exp (-r) * r ^ (j - m)) ≤ G n j r := by
  unfold G
  refine single_le_sum (f := fun m => c n j m * (Real.exp (-r) * r ^ (j - m))) (fun i _ => ?_) hm
  unfold c; positivity

lemma c_pos {n j m : ℕ} (hmn : m ≤ n) (hmj : m ≤ j) : 0 < c n j m := by
  unfold c w
  have : 0 < n.choose m := Nat.choose_pos hmn
  have : 0 < j.choose m := Nat.choose_pos hmj
  positivity

lemma c_zero (n j : ℕ) : c n j 0 = 1 := by
  unfold c w; simp [Nat.factorial_ne_zero]

theorem main_thm : ∀ k n : ℕ, 1 ≤ n → n ≤ k → OMA.S_mo_427112.A k n < 1 := by
  intro k n hn hnk
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hnk
  unfold OMA.S_mo_427112.A
  rw [Nat.add_sub_cancel_left]
  set f : ℝ → ℝ := fun r => Real.exp (-r) * r ^ j / OMA.S_mo_427112.lagNeg n r with hfdef
  set W : ℝ := ∑ m ∈ range (n + 1), w n j m with hW
  have hWv : W = ((n + j).choose n : ℝ) := vander n j
  have hWpos : 0 < W := by rw [hWv]; exact_mod_cast Nat.choose_pos (by omega)
  have hfle : ∀ r, 0 < r → f r ≤ G n j r / W ^ 2 := by
    intro r hr
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact pointwise n j hr
  have hfnn : ∀ r, 0 < r → 0 ≤ f r := by
    intro r hr; have := lag_pos n hr; simp only [hfdef]; positivity
  have hmeas : Measurable f := by
    simp only [hfdef]; unfold OMA.S_mo_427112.lagNeg; fun_prop
  obtain ⟨hGi, hGv⟩ := G_int n j
  have hGWi : IntegrableOn (fun r => G n j r / W ^ 2) (Ioi 0) := hGi.div_const _
  have hfi : IntegrableOn f (Ioi 0) := by
    refine Integrable.mono' hGWi hmeas.aestronglyMeasurable ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hfnn r hr)]
    exact hfle r hr
  -- strictness on a short interval
  obtain ⟨δ, hδ, hstrict⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo 0 δ, f r < G n j r / W ^ 2 := by
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      refine ⟨1, one_pos, fun r hr => ?_⟩
      have hr0 : 0 < r := hr.1
      have hW1 : W = 1 := by rw [hWv]; simp
      have hG := G_ge n 0 0 (by simp) hr0
      rw [c_zero] at hG
      have hL := lag_gt_one hn hr0
      rw [hW1]
      simp only [hfdef, pow_zero, mul_one, one_pow, div_one, Nat.zero_sub] at hG ⊢
      have he := Real.exp_pos (-r)
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    · have hc := c_pos (n := n) (j := j) (m := 1) hn hj
      refine ⟨c n j 1 / W ^ 2, by positivity, fun r hr => ?_⟩
      have hr0 : 0 < r := hr.1
      have hrδ : r * W ^ 2 < c n j 1 := by
        have := hr.2; rwa [lt_div_iff₀ (by positivity)] at this
      have hG := G_ge n j 1 (by simp; omega) hr0
      have hL := lag_ge_one n hr0
      have he := Real.exp_pos (-r)
      have hfle1 : f r ≤ Real.exp (-r) * r ^ j := by
        simp only [hfdef]
        rw [div_le_iff₀ (by linarith)]
        have : 0 ≤ Real.exp (-r) * r ^ j := by positivity
        nlinarith
      have hpow : r ^ j = r * r ^ (j - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hp : 0 < r ^ (j - 1) := by positivity
      rw [lt_div_iff₀ (by positivity)]
      calc f r * W ^ 2 ≤ Real.exp (-r) * r ^ j * W ^ 2 :=
            mul_le_mul_of_nonneg_right hfle1 (by positivity)
        _ = (r * W ^ 2) * (Real.exp (-r) * r ^ (j - 1)) := by rw [hpow]; ring
        _ < c n j 1 * (Real.exp (-r) * r ^ (j - 1)) :=
            mul_lt_mul_of_pos_right hrδ (by positivity)
        _ ≤ G n j r := hG
  have hpos : 0 < ∫ r in Ioi (0 : ℝ), (G n j r / W ^ 2 - f r) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae]
    · have hsub : Ioo 0 δ ⊆ Function.support (fun r => G n j r / W ^ 2 - f r) ∩ Ioi 0 := by
        intro r hr
        refine ⟨?_, hr.1⟩
        have := hstrict r hr
        simp only [Function.mem_support]; linarith
      refine lt_of_lt_of_le ?_ (measure_mono hsub)
      rw [Real.volume_Ioo]; simp [hδ]
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun r hr => ?_)
      have := hfle r hr
      simp only [Pi.zero_apply]; linarith
    · exact hGWi.sub hfi
  rw [integral_sub hGWi hfi, integral_div, hGv] at hpos
  have hint : ∫ r in Ioi (0 : ℝ), f r < (Nat.factorial j : ℝ) / W := by
    have : (Nat.factorial j : ℝ) * W / W ^ 2 = (Nat.factorial j : ℝ) / W := by
      field_simp
    linarith
  have hk : ((n + j).choose n : ℝ) * (Nat.factorial n) * (Nat.factorial j) =
      Nat.factorial (n + j) := by
    have := Nat.choose_mul_factorial_mul_factorial (n := n + j) (k := n) (by omega)
    rw [Nat.add_sub_cancel_left] at this
    exact_mod_cast this
  have hnf : (0 : ℝ) < Nat.factorial n := by positivity
  have hjf : (0 : ℝ) < Nat.factorial j := by positivity
  have hcoef : 0 < (Nat.factorial (n + j) : ℝ) / ((Nat.factorial n : ℝ) * (Nat.factorial j : ℝ) ^ 2) := by
    positivity
  calc (Nat.factorial (n + j) : ℝ) / ((Nat.factorial n : ℝ) * (Nat.factorial j : ℝ) ^ 2) *
        ∫ r in Ioi (0 : ℝ), f r
      < (Nat.factorial (n + j) : ℝ) / ((Nat.factorial n : ℝ) * (Nat.factorial j : ℝ) ^ 2) *
        ((Nat.factorial j : ℝ) / W) := mul_lt_mul_of_pos_left hint hcoef
    _ = 1 := by
        rw [← hk, hWv]
        have : (0 : ℝ) < ((n + j).choose n : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
        field_simp

end OMA.P_mo_427112

theorem OMA.solution : type_of% @OMA.S_mo_427112.main := OMA.P_mo_427112.main_thm
