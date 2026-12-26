import OMAStatements.S_mo_265511
import Mathlib

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_265511.main := by
  constructor
  · intro X _ n μ H V A h D I hfin hint hV hA hV0
    have key : ∀ t ≥ 0, HasDerivAt V 0 t ∧ HasDerivAt A (-D t) t ∧
        -D t = (∫ x, H t x ∂μ t) ^ 2 / A t - ∫ x, H t x ^ 2 ∂μ t ∧
        0 ≤ D t ∧ (D t = 0 ↔ H t =ᵐ[μ t] fun _ => h t) := fun t ht => by
      cases hfin t ht
      cases hint t ht
      have hc : ∀ c : ℝ, ∫ _x, c ∂μ t = A t * c := integral_const
      refine ⟨(hV t ht).congr_deriv ?_, (hA t ht).congr_deriv ?_, ?_, integral_nonneg fun x => sq_nonneg _,
        (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg _) (by simp only [sub_sq]; fun_prop)).trans
          (by simp [Filter.EventuallyEq, sub_eq_zero])⟩ <;>
      simp (disch := fun_prop) only [D, h, sub_sq, mul_sub, ← sq, integral_add, integral_sub,
        integral_const_mul, integral_mul_const, hc] <;> field_simp <;> ring
    have hVc : ∀ t ≥ 0, V t = V 0 := fun t ht =>
      constant_of_has_deriv_right_zero (HasDerivAt.continuousOn fun x hx => (key x hx.1).1)
        (fun x hx => (key x hx.1).1.hasDerivWithinAt) t ⟨ht, le_rfl⟩
    have anti : ∀ a (f f' : ℝ → ℝ), (∀ t ≥ a, HasDerivAt f (f' t) t) → (∀ t ≥ a, f' t ≤ 0) →
        AntitoneOn f (Set.Ici a) := fun a f f' hf hle =>
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a) (HasDerivAt.continuousOn hf)
        (fun x hx => (hf x (interior_subset hx)).hasDerivWithinAt) fun x hx => hle x (interior_subset hx)
    have hI : ∀ t ≥ 0, HasDerivAt I (-(((n + 1 : ℝ) * A t ^ n / V 0 ^ n) * D t)) t := fun t ht => by
      refine (((key t ht).2.1.pow _).div ((key t ht).1.pow n)
        (by simp [hVc t ht, hV0.ne'])).congr_deriv ?_
      simp [hVc t ht]
      field_simp
    refine ⟨fun t ht => ⟨(key t ht).1, hVc t ht⟩, fun t ht => (key t ht).2,
      anti 0 A _ (fun t ht => (key t ht).2.1) (fun t ht => neg_nonpos.2 (key t ht).2.2.2.1),
      fun t ht => ⟨hI t ht, by
        have := (hfin t ht).2; exact (mul_eq_zero_iff_left (by positivity)).trans (key t ht).2.2.2.2⟩,
      anti 0 I _ hI fun t ht => by
        have := (hfin t ht).2; have := (key t ht).2.2.2.1; exact neg_nonpos.2 (by positivity),
      fun hDi => ⟨fun T hT => ?_, fun ε hε T hT => ?_⟩⟩
    · have := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => (key x ((le_min le_rfl hT).trans hx.1)).2.1) (hDi T hT).neg
      simp at this
      have := (hfin T hT).2
      constructor <;> linarith
    · by_contra! hc
      obtain ⟨L, hL, hL'⟩ := exists_pos_lt_mul hε (A T)
      have : A (T + L) + (T + L) * ε ≤ A T + T * ε := anti T (fun s => A s + s * ε) _
        (fun s hs => (key s (hT.trans hs)).2.1.add (hasDerivAt_mul_const ε))
        (fun s hs => by linarith [hc s hs]) Set.self_mem_Ici (by simp [hL.le]) (by linarith)
      linarith [(hfin (T + L) (by linarith)).2]
  · intro n ω r v hω hr Vs As Hs
    have hl := (hasDerivAt_const_mul (x := (0:ℝ)) v).const_add r
    refine ⟨((hl.pow _).const_mul _).congr_deriv ?_,
      ((hl.pow _).const_mul _).congr_deriv ?_, ?_⟩
    · simp [As]; ring
    · cases n <;> simp [As, Hs, pow_succ]
      field_simp
    · simp only [As, Vs, mul_pow, ← pow_mul]
      rw [div_eq_iff (by positivity)]
      ring
