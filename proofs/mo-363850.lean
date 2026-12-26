import OMAStatements.S_mo_363850
import Mathlib

open OMA.S_mo_363850 MvPolynomial

private lemma originIdeal_not_principal :
    ¬ ∃ f : MvPolynomial (Fin 2) ℚ, originIdeal = Ideal.span {f} := by
  rintro ⟨f, hf⟩
  have hx0 : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ Ideal.span {f} := by
    rw [← hf]; exact Ideal.subset_span (by simp)
  have hx1 : (X 1 : MvPolynomial (Fin 2) ℚ) ∈ Ideal.span {f} := by
    rw [← hf]; exact Ideal.subset_span (by simp)
  rw [Ideal.mem_span_singleton] at hx0 hx1
  obtain ⟨g0, hg0⟩ := hx0
  obtain ⟨g1, hg1⟩ := hx1
  have hf_mem : f ∈ originIdeal := by
    rw [hf]; exact Ideal.subset_span (Set.mem_singleton f)
  have hev0 : ∀ p ∈ originIdeal, MvPolynomial.eval (0 : Fin 2 → ℚ) p = 0 := by
    intro p hp
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · intro q hq
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
      rcases hq with rfl | rfl <;> simp
    · exact map_zero _
    · intro a b _ _ ha hb
      rw [map_add, ha, hb, add_zero]
    · intro r a _ ha
      rw [smul_eq_mul, map_mul, ha, mul_zero]
  have hfev : MvPolynomial.eval (0 : Fin 2 → ℚ) f = 0 := hev0 f hf_mem
  have hf_ne : f ≠ 0 := by
    intro h0; rw [h0, zero_mul] at hg0
    have h := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (1 : ℚ) else 0)) hg0
    simp at h
  have hg0_ne : g0 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hg0
    have h := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (1 : ℚ) else 0)) hg0
    simp at h
  have hg1_ne : g1 ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hg1
    have h := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i = 1 then (1 : ℚ) else 0)) hg1
    simp at h
  have hdeg_f0 : totalDegree f + totalDegree g0 = 1 := by
    have h := congrArg totalDegree hg0
    rw [totalDegree_mul_of_isDomain hf_ne hg0_ne, totalDegree_X] at h
    exact h.symm
  have hdeg_f_pos : 1 ≤ totalDegree f := by
    by_contra h0
    have htd : totalDegree f = 0 := by omega
    have hfc : f = C (coeff 0 f) := totalDegree_eq_zero_iff_eq_C.mp htd
    have h1 : coeff 0 f = 0 := by rw [hfc, eval_C] at hfev; exact hfev
    exact hf_ne (by rw [hfc, h1, map_zero])
  have hg0_td : totalDegree g0 = 0 := by omega
  have hg0c : g0 = C (coeff 0 g0) := totalDegree_eq_zero_iff_eq_C.mp hg0_td
  have hdeg_f1 : totalDegree f + totalDegree g1 = 1 := by
    have h := congrArg totalDegree hg1
    rw [totalDegree_mul_of_isDomain hf_ne hg1_ne, totalDegree_X] at h
    exact h.symm
  have hg1_td : totalDegree g1 = 0 := by omega
  have hg1c : g1 = C (coeff 0 g1) := totalDegree_eq_zero_iff_eq_C.mp hg1_td
  have h1 := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (1 : ℚ) else 0)) hg0
  have h2 := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (1 : ℚ) else 0)) hg1
  rw [hg0c] at h1
  rw [hg1c] at h2
  simp only [map_mul, eval_X, eval_C, ite_true, one_ne_zero, ite_false] at h1 h2
  have hfe : MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (1 : ℚ) else 0) f ≠ 0 := by
    intro h0; rw [h0, zero_mul] at h1; exact one_ne_zero h1
  have hc1_0 : coeff 0 g1 = 0 := (mul_eq_zero.mp h2.symm).resolve_left hfe
  exact hg1_ne (by rw [hg1c, hc1_0, map_zero])

theorem OMA.solution : type_of% @OMA.S_mo_363850.main := by
  refine ⟨?_, ?_, ?_, ?_, originIdeal_not_principal, ?_⟩
  · intro R _ _ _ I hI
    obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal I).principal
    have ha_ne : a ≠ 0 := by
      intro h0
      apply hI
      rw [ha, h0, Ideal.span_singleton_eq_bot]
    have hmem : ∀ r : R, r * a ∈ I := by
      intro r
      rw [ha, Ideal.mem_span_singleton]
      exact ⟨r, mul_comm r a⟩
    let φ : R →ₗ[R] I :=
      { toFun := fun r => ⟨r * a, hmem r⟩
        map_add' := fun r s => Subtype.ext (add_mul r s a)
        map_smul' := fun r s => Subtype.ext (by simp [mul_assoc]) }
    refine ⟨LinearEquiv.ofBijective φ ⟨?_, ?_⟩⟩
    · intro r s hrs
      have h : r * a = s * a := congrArg Subtype.val hrs
      exact mul_right_cancel₀ ha_ne h
    · intro ⟨x, hx⟩
      rw [ha, Ideal.mem_span_singleton] at hx
      obtain ⟨r, rfl⟩ := hx
      exact ⟨r, Subtype.ext (mul_comm r a)⟩
  · intro hbot
    have hx : (X 0 : MvPolynomial (Fin 2) ℚ) ∈ originIdeal :=
      Ideal.subset_span (by simp)
    rw [hbot, Ideal.mem_bot] at hx
    have h := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i = 0 then (1 : ℚ) else 0)) hx
    simp at h
  · intro r x hr hrx
    have h : r * x.val = 0 := congrArg Subtype.val hrx
    exact Subtype.ext ((mul_eq_zero.mp h).resolve_left hr)
  · intro x y
    by_cases hx : x.val = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, Subtype.ext ?_⟩
      simp [hx]
    · refine ⟨y.val, -x.val, Or.inr (neg_ne_zero.mpr hx), Subtype.ext ?_⟩
      simp [mul_comm]
  · rintro ⟨e⟩
    apply originIdeal_not_principal
    refine ⟨(e 1).val, ?_⟩
    ext x
    rw [Ideal.mem_span_singleton]
    constructor
    · intro hx
      let r : MvPolynomial (Fin 2) ℚ := e.symm ⟨x, hx⟩
      have h : e r = ⟨x, hx⟩ := e.apply_symm_apply ⟨x, hx⟩
      have hr : r • e 1 = e r := by rw [← map_smul, smul_eq_mul, mul_one]
      have hv : r * (e 1).val = x := congrArg Subtype.val (hr.trans h)
      exact ⟨r, by rw [mul_comm]; exact hv.symm⟩
    · rintro ⟨r, rfl⟩
      rw [mul_comm]
      exact originIdeal.mul_mem_left r (e 1).property
