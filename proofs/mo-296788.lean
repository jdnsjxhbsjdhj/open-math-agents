import OMAStatements.S_mo_296788
import Mathlib

namespace OMA_Helpers
open Complex OMA.S_mo_296788

lemma lin (G : ℂ → ℂ) (k : ℂ) (h : ∀ w, HasDerivAt G k w) (w : ℂ) : G w = G 0 + k * w := by
  have h1 : ∀ w, HasDerivAt (fun w => G w - k * w) 0 w := fun w =>
    ((h w).sub ((hasDerivAt_id w).const_mul k)).congr_deriv (by simp)
  have h2 := is_const_of_deriv_eq_zero (fun w => (h1 w).differentiableAt)
    (fun w => (h1 w).deriv) w 0
  simp only [mul_zero, sub_zero] at h2
  linear_combination h2

lemma compExp {F f : ℂ → ℂ} (h : ∀ z : ℂ, z ≠ 0 → HasDerivAt F (f z) z) (w : ℂ) :
    HasDerivAt (fun w => F (exp w)) (f (exp w) * exp w) w :=
  (h _ (exp_ne_zero w)).comp w (Complex.hasDerivAt_exp w)

lemma uniq {k : ℂ} (h : HolExact (fun z => k / z)) : k = 0 := by
  obtain ⟨F, hF⟩ := h
  have h1 := lin (fun w => F (exp w)) k (fun w => by
    have := compExp hF w
    simpa [div_mul_cancel₀ _ (exp_ne_zero w)] using this) (2 * Real.pi * I)
  simp only [exp_two_pi_mul_I, exp_zero] at h1
  have h2 : k * (2 * Real.pi * I) = 0 := by linear_combination -h1
  exact (mul_eq_zero.1 h2).resolve_right two_pi_I_ne_zero

lemma uniq2 {f : ℂ → ℂ} {c d : ℂ} (h : HolExact (fun z => f z - c / z))
    (h' : HolExact (fun z => f z - d / z)) : c = d := by
  obtain ⟨F, hF⟩ := h
  obtain ⟨G, hG⟩ := h'
  have : HolExact (fun z => (c - d) / z) := ⟨fun z => G z - F z, fun z hz => by
    refine ((hG z hz).sub (hF z hz)).congr_deriv ?_
    ring⟩
  exact sub_eq_zero.1 (uniq this)

lemma exist (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f {0}ᶜ) :
    ∃ c : ℂ, HolExact (fun z => f z - c / z) := by
  have hg : Differentiable ℂ (fun w => f (exp w) * exp w) := fun w =>
    (((hf.differentiableAt (isOpen_compl_singleton.mem_nhds (exp_ne_zero w))).comp w
      Complex.differentiable_exp.differentiableAt)).mul Complex.differentiable_exp.differentiableAt
  obtain ⟨G, hG⟩ := hg.isExactOn_univ
  replace hG := fun w => hG w (Set.mem_univ w)
  have h1 : ∀ w, HasDerivAt (fun w => G (w + 2 * Real.pi * I) - G w) 0 w := fun w =>
    (((hG (w + 2 * Real.pi * I)).comp_add_const w (2 * Real.pi * I)).sub (hG w)).congr_deriv
      (by simp [exp_periodic w])
  have h2 := lin _ 0 h1
  set K := G (0 + 2 * Real.pi * I) - G 0 with hK
  have hpi := two_pi_I_ne_zero
  refine ⟨K / (2 * Real.pi * I), ?_⟩
  set c := K / (2 * Real.pi * I) with hc
  have hcK : c * (2 * Real.pi * I) = K := div_mul_cancel₀ _ hpi
  let H : ℂ → ℂ := fun w => G w - c * w
  have hper : Function.Periodic H (2 * Real.pi * I) := fun w => by
    have := h2 w
    simp only [H]
    linear_combination this - hcK
  have hH : ∀ w, HasDerivAt H (f (exp w) * exp w - c) w := fun w =>
    ((hG w).sub ((hasDerivAt_id w).const_mul c)).congr_deriv (by simp)
  refine ⟨fun z => H (log z), fun z hz => ?_⟩
  have hL : HasDerivAt (fun u => log (u / z) + log z) z⁻¹ z := by
    have h3 : HasDerivAt (fun u : ℂ => u / z) (1 / z) z := (hasDerivAt_id z).div_const z
    have h4 := (h3.clog (by simp [div_self hz])).add_const (log z)
    simpa [div_self hz] using h4
  have h5 : HasDerivAt (fun u => H (log (u / z) + log z)) (f z - c / z) z := by
    have h6 := (hH (log (z / z) + log z)).comp z hL
    refine h6.congr_deriv ?_
    simp only [div_self hz, log_one, zero_add, exp_log hz]
    field_simp
  refine h5.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hz] with u hu
  have h7 : exp (log u) = exp (log (u / z) + log z) := by
    rw [exp_add, exp_log hu, exp_log hz, exp_log (div_ne_zero hu hz), div_mul_cancel₀ _ hz]
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h7
  rw [hn]
  exact hper.int_mul n _

lemma four (a : ℤ →₀ ℂ) : HolExact (fun z => ev a z - a (-1) / z) := by
  induction a using Finsupp.induction_linear with
  | zero => exact ⟨fun _ => 0, fun z _ => by simpa [ev] using hasDerivAt_const z (0 : ℂ)⟩
  | add a b ha hb =>
    obtain ⟨F, hF⟩ := ha
    obtain ⟨G, hG⟩ := hb
    refine ⟨fun z => F z + G z, fun z hz => ((hF z hz).add (hG z hz)).congr_deriv ?_⟩
    have : ev (a + b) z = ev a z + ev b z := by
      unfold ev
      exact Finsupp.sum_add_index' (by simp) (by intros; ring)
    dsimp only
    rw [this, Finsupp.add_apply]
    ring
  | single n c =>
    have he : ∀ z, ev (Finsupp.single n c) z = c * z ^ n := fun z => by
      unfold ev
      exact Finsupp.sum_single_index (by simp)
    by_cases hn : n = -1
    · subst hn
      refine ⟨fun _ => 0, fun z _ => (hasDerivAt_const z (0 : ℂ)).congr_deriv ?_⟩
      simp [he, div_eq_mul_inv]
    · have hn' : (n : ℂ) + 1 ≠ 0 := by
        intro h
        apply hn
        have : n + 1 = 0 := by exact_mod_cast h
        omega
      refine ⟨fun z => c / (n + 1) * z ^ (n + 1), fun z hz =>
        ((hasDerivAt_zpow (n + 1) z (Or.inl hz)).const_mul _).congr_deriv ?_⟩
      simp only [he, Finsupp.single_eq_of_ne' hn, add_sub_cancel_right]
      push_cast
      field_simp
      simp

lemma alg (a : ℤ →₀ ℂ) : AlgExact a ↔ a (-1) = 0 := by
  constructor
  · rintro ⟨b, hb⟩
    simpa using hb (-1)
  · intro h
    refine ⟨Finsupp.onFinset (a.support.image (· + 1)) (fun n => a (n - 1) / n) ?_, ?_⟩
    · intro n hn
      refine Finset.mem_image.2 ⟨n - 1, ?_, by ring⟩
      rw [Finsupp.mem_support_iff]
      intro h0
      simp [h0] at hn
    · intro n
      simp only [Finsupp.onFinset_apply, add_sub_cancel_right]
      by_cases hn : n = -1
      · subst hn; simp [h]
      · have hn' : (n : ℂ) + 1 ≠ 0 := by
          intro h
          apply hn
          have : n + 1 = 0 := by exact_mod_cast h
          omega
        push_cast
        field_simp

end OMA_Helpers

open OMA_Helpers OMA.S_mo_296788 in
theorem OMA.solution : type_of% @OMA.S_mo_296788.main := by
  refine ⟨fun f hf => ?_, fun F hF z w hz hw => ?_, fun a => ⟨alg a, ?_, ?_⟩, four⟩
  · obtain ⟨c, hc⟩ := exist f hf
    exact ⟨c, hc, fun d hd => uniq2 hd hc⟩
  · have h := lin (fun w => F (Complex.exp w)) 0 (fun w => by
      simpa using compExp (f := fun _ => 0) hF w)
    have h1 := h (Complex.log z)
    have h2 := h (Complex.log w)
    simp only [Complex.exp_log hz, Complex.exp_log hw] at h1 h2
    rw [h1, h2]; ring
  · intro h
    exact uniq2 (four a) (by simpa using h)
  · intro h
    simpa [h] using four a
