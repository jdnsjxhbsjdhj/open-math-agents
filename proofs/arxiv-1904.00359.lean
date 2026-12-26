import OMAStatements.S_arxiv_1904_00359

namespace Proof_arxiv_1904_00359

open MeasureTheory
open scoped ENNReal
open OMA.S_arxiv_1904_00359

private lemma R {κ : Type*} (f : κ → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    (⨆ k, f k) ^ r = ⨆ k, f k ^ r :=
  (ENNReal.orderIsoRpow r hr).map_iSup f

private lemma I {s : ℝ} (hs : 0 < s) (x : ℝ≥0∞) (c : Prop) [Decidable c] :
    (if c then x else 0) ^ s = if c then x ^ s else 0 := by
  split_ifs <;> simp [hs]

open Classical in
private lemma D {κ : Type*} {a a₁ a₂ : ℝ} (ha : 0 < a) (hlt : a < a₁)
    (heq : 1 / a = 1 / a₁ + 1 / a₂) (S : Set κ) (α β : κ → ℂ) (w : κ → ℝ≥0∞) (c : ℝ≥0∞) :
    ((∑' k, if k ∈ S then ‖α k * β k‖ₑ ^ a * w k else 0) / c) ^ (1 / a) ≤
      ((∑' k, if k ∈ S then ‖α k‖ₑ ^ a₁ * w k else 0) / c) ^ (1 / a₁) *
      ((∑' k, if k ∈ S then ‖β k‖ₑ ^ a₂ * w k else 0) / c) ^ (1 / a₂) := by
  let _ : MeasurableSpace κ := ⊤
  have _ : DiscreteMeasurableSpace κ := ⟨fun _ => trivial⟩
  let μ := Measure.count.withDensity fun k => if k ∈ S then w k / c else 0
  have hint : ∀ h : κ → ℝ≥0∞, ∫⁻ k, h k ∂μ = (∑' k, if k ∈ S then h k * w k else 0) / c :=
    fun h => by
      rw [lintegral_withDensity_eq_lintegral_mul _ .of_discrete .of_discrete, lintegral_count,
        div_eq_mul_inv, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun k => by
        by_cases hk : k ∈ S <;> simp [hk, div_eq_mul_inv, mul_comm, mul_assoc, mul_left_comm]
  simpa only [hint, Pi.mul_apply, enorm_mul] using
    ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr ha hlt heq μ (f := (‖α ·‖ₑ)) (g := (‖β ·‖ₑ))
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable

private lemma G {κ : Type*} (N : ℝ → (κ → ℂ) → ℝ≥0∞) {a a₁ a₂ : ℝ} (ha : 0 < a)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (heq : 1 / a₁ + 1 / a₂ = 1 / a)
    (hN : ∀ r > 0, ∀ γ lam : κ → ℂ, (∀ k, ‖γ k‖ₑ ^ r = ‖lam k‖ₑ ^ a) → N r γ ^ r = N a lam ^ a)
    (H : ∀ α β : κ → ℂ, N a (fun k => α k * β k) ≤ N a₁ α * N a₂ β) (lam : κ → ℂ) :
    N a lam < ⊤ ↔ ∃ α β : κ → ℂ, (∀ k, lam k = α k * β k) ∧ N a₁ α < ⊤ ∧ N a₂ β < ⊤ := by
  refine ⟨fun h => ?_, fun ⟨α, β, e, hα, hβ⟩ =>
    funext e ▸ (H α β).trans_lt (ENNReal.mul_lt_top hα hβ)⟩
  have hs : a / a₁ + a / a₂ = 1 := by rw [← mul_one_div_cancel ha.ne', ← heq]; ring
  have F : ∀ z : ℂ, ∃ x y : ℂ, z = x * y ∧ ‖x‖ₑ ^ a₁ = ‖z‖ₑ ^ a ∧ ‖y‖ₑ ^ a₂ = ‖z‖ₑ ^ a := by
    intro z
    have e : ∀ r > 0, ‖((‖z‖ ^ (a / r) : ℝ) : ℂ)‖ₑ ^ r = ‖z‖ₑ ^ a := fun r hr => by
      rw [← ofReal_norm, ← ofReal_norm,
        Complex.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) _),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) (div_pos ha hr).le, ← ENNReal.rpow_mul,
        div_mul_cancel₀ _ hr.ne']
    refine ⟨(‖z‖ ^ (a / a₁) : ℝ) * Complex.exp (Complex.arg z * Complex.I),
      (‖z‖ ^ (a / a₂) : ℝ), ?_, by rw [enorm_mul, Complex.enorm_exp_ofReal_mul_I, mul_one, e _ ha₁],
      e _ ha₂⟩
    rw [mul_right_comm, ← Complex.ofReal_mul,
      ← Real.rpow_of_add_eq (norm_nonneg z) one_ne_zero hs, Real.rpow_one,
      Complex.norm_mul_exp_arg_mul_I]
  choose α β e hα hβ using fun k => F (lam k)
  have t : ∀ r > 0, ∀ γ, (∀ k, ‖γ k‖ₑ ^ r = ‖lam k‖ₑ ^ a) → N r γ < ⊤ := fun r hr γ hγ =>
    (ENNReal.rpow_lt_top_iff_of_pos hr).1
      ((hN r hr γ lam hγ).trans_lt (ENNReal.rpow_lt_top_of_nonneg ha.le h.ne))
  exact ⟨α, β, e, t _ ha₁ _ hα, t _ ha₂ _ hβ⟩

theorem solution : type_of% @OMA.S_arxiv_1904_00359.main := by
  classical
  intro Ω κ ι _ _ σ Γ hΓ T w σB _ p p₁ p₂ q q₁ q₂ hp hp₁ hp₂ hq hq₁ hq₂ hpeq hqeq
  have hp' : p < p₁ := lt_of_one_div_lt_one_div hp₁ (by linarith [one_div_pos.2 hp₂])
  have hq' : q < q₁ := lt_of_one_div_lt_one_div hq₁ (by linarith [one_div_pos.2 hq₂])
  have hi : ∀ (c : κ → ℝ≥0∞) k, Measurable fun ξ => if k ∈ Γ ξ then c k else 0 :=
    fun c k => Measurable.ite (hΓ k) measurable_const measurable_const
  have hm : ∀ (c : κ → ℝ≥0∞) (r : ℝ),
      AEMeasurable (fun ξ => (∑' k, if k ∈ Γ ξ then c k else 0) ^ r) σ :=
    fun c r => ((Measurable.tsum (hi c)).pow_const r).aemeasurable
  refine ⟨?pinf, G (tentPInfQuasinorm σ Γ) hp hp₁ hp₂ hpeq (fun r hr γ lam hγ => by
    simp_rw [tentPInfQuasinorm, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne',
      one_div_mul_cancel hp.ne', R _ hr, R _ hp, I hr, I hp, hγ]) ?pinf, ?infq, G (tentInfQQuasinorm T w σB) hq hq₁ hq₂ hqeq
    (fun r hr γ lam hγ => by
      simp_rw [tentInfQQuasinorm, hγ, ← ENNReal.rpow_mul, one_div_mul_cancel hr.ne',
        one_div_mul_cancel hq.ne']) ?infq,
    ?_⟩
  · intro α β
    refine le_trans ?_ (ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hp hp' hpeq.symm σ
      (Measurable.iSup (hi _)).aemeasurable (Measurable.iSup (hi _)).aemeasurable)
    simp only [tentPInfQuasinorm, Pi.mul_apply]
    gcongr with ξ
    exact iSup_le fun k =>
      le_trans (by split_ifs <;> simp) (mul_le_mul' (le_iSup _ k) (le_iSup _ k))
  · intro α β
    unfold tentInfQQuasinorm
    rw [R _ (by positivity : 0 < 1 / q)]
    refine iSup_le fun i => le_trans ?_ (mul_le_mul'
      (ENNReal.rpow_le_rpow (le_iSup _ i) (by positivity))
      (ENNReal.rpow_le_rpow (le_iSup _ i) (by positivity)))
    exact D hq hq' hqeq.symm (T i) α β w (σB i)
  · intro α β
    have := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr hp hp' hpeq.symm σ
      (hm (‖α ·‖ₑ ^ q₁) (1 / q₁)) (hm (‖β ·‖ₑ ^ q₂) (1 / q₂))
    simp only [Pi.mul_apply, ← ENNReal.rpow_mul, one_div_mul_eq_div] at this
    unfold tentQuasinorm
    refine le_trans ?_ this
    gcongr with ξ
    rw [← one_div_mul_eq_div, ENNReal.rpow_mul]
    exact ENNReal.rpow_le_rpow (by simpa using D hq hq' hqeq.symm (Γ ξ) α β 1 1) hp.le

end Proof_arxiv_1904_00359

theorem OMA.solution : type_of% @OMA.S_arxiv_1904_00359.main :=
  Proof_arxiv_1904_00359.solution
