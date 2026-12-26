import OMAStatements.S_mo_33670
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

open OMA.S_mo_33670
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_33670.main := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro f S h K hKS hK
    refine ⟨fun z hz => h z (hKS hz), ?_⟩
    apply ((MeromorphicOn.divisor f K).finiteSupport hK).subset
    intro z hz
    exact ne_of_lt hz
  · have hm : MeromorphicOn (Complex.sin)⁻¹ Set.univ :=
      fun _ _ => Complex.analyticAt_sin.meromorphicAt.inv
    refine ⟨hm, ?_⟩
    intro h
    let a : ℕ → ℂ := fun n => (n : ℂ) * (Real.pi : ℂ)
    have ha : Function.Injective a := by
      intro j k he
      have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      exact Nat.cast_injective (R := ℂ) (mul_right_cancel₀ hp he)
    apply Set.infinite_range_of_injective ha
    apply h.2.subset
    rintro _ ⟨n,rfl⟩
    have hs : Complex.sin (a n) = 0 := Complex.sin_nat_mul_pi n
    have hd : deriv Complex.sin (a n) ≠ 0 := by
      rw [Complex.deriv_sin]
      intro hz
      have hsc := Complex.sin_sq_add_cos_sq (a n)
      simp [hs,hz] at hsc
    have ho := Complex.analyticAt_sin.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hs hd
    change MeromorphicOn.divisor (Complex.sin)⁻¹ Set.univ (a n) < 0
    rw [hm.divisor_apply (Set.mem_univ _), meromorphicOrderAt_inv,
      Complex.analyticAt_sin.meromorphicOrderAt_eq, ho]
    simp
  · intro c
    have hw : Window c = {c} := by
      ext d
      by_cases h : d = c
      · subst d
        simp [Window, meromorphicOrderAt_const]
      · simp [Window, meromorphicOrderAt_const, sub_ne_zero.mpr h, h]
    refine ⟨⟨fun z _ => MeromorphicAt.const c z, ?_⟩, hw, ?_⟩
    · simp [MeromorphicOn.divisor_const]
    · rw [hw, isOpen_singleton_iff_punctured_nhds]
      exact Filter.NeBot.ne (by infer_instance)
