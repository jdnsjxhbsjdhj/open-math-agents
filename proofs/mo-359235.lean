import OMAStatements.S_mo_359235

-- Credit: @pankajarm

open OMA.S_mo_359235

namespace OMA.P_mo_359235

noncomputable def logRadius : Set.Ioi (0 : ℝ) ≃ₜ ℝ where
  toFun r := Real.log r.val
  invFun x := ⟨Real.exp x, Real.exp_pos x⟩
  left_inv r := Subtype.ext (Real.exp_log r.property)
  right_inv := Real.log_exp
  continuous_toFun :=
    (Real.continuousOn_log.mono (fun _ hx => by simpa using (ne_of_gt hx))).domRestrict
  continuous_invFun := Real.continuous_exp.subtype_mk _

lemma log_class_eq (r s : Set.Ioi (0 : ℝ)) :
    (logRadius r : AddCircle (1 : ℝ)) = (logRadius s : AddCircle (1 : ℝ)) ↔
      ∃ n : ℤ, r.val = Real.exp (n : ℝ) * s.val := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  simp only [zsmul_one]
  change (∃ n : ℤ, (n : ℝ) = Real.log r.val - Real.log s.val) ↔ _
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h : Real.log r.val = (n : ℝ) + Real.log s.val := by linarith
    simpa only [Real.exp_add, Real.exp_log r.property, Real.exp_log s.property] using
      congrArg Real.exp h
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [hn, Real.log_mul (Real.exp_ne_zero _) (ne_of_gt s.property), Real.log_exp]
    ring

lemma radial_quotient :
    ∃ F : Punctured → Sphere3 × AddCircle (1 : ℝ), IsOpenQuotientMap F ∧
      ∀ p q, F p = F q ↔ ∃ n : ℤ, p.val = Real.exp (n : ℝ) • q.val := by
  let e := homeomorphUnitSphereProd Plane
  let c : ℝ → AddCircle (1 : ℝ) := fun x => x
  have hc : IsOpenQuotientMap c := QuotientAddGroup.isOpenQuotientMap_mk
  refine ⟨(Prod.map id (c ∘ logRadius)) ∘ e,
    (IsOpenQuotientMap.id.prodMap (hc.comp logRadius.isOpenQuotientMap)).comp
      e.isOpenQuotientMap, ?_⟩
  intro p q
  change ((e p).1, (logRadius (e p).2 : AddCircle (1 : ℝ))) =
    ((e q).1, (logRadius (e q).2 : AddCircle (1 : ℝ))) ↔ _
  rw [Prod.ext_iff, log_class_eq]
  have reconstruct (x : Punctured) : (e x).2.val • (e x).1.val = x.val :=
    congrArg Subtype.val (e.symm_apply_apply x)
  constructor
  · rintro ⟨hd, n, hr⟩
    refine ⟨n, ?_⟩
    rw [← reconstruct p, ← reconstruct q, hd, hr, mul_smul]
  · rintro ⟨n, hn⟩
    let r : Set.Ioi (0 : ℝ) :=
      ⟨Real.exp (n : ℝ) * (e q).2.val, mul_pos (Real.exp_pos _) (e q).2.property⟩
    have he : e p = ((e q).1, r) := by
      apply e.symm.injective
      apply Subtype.ext
      change (e p).2.val • (e p).1.val = r.val • (e q).1.val
      rw [reconstruct p, hn, ← reconstruct q]
      exact (mul_smul _ _ _).symm
    have hd := congrArg Prod.fst he
    have hr := congrArg (fun t : Sphere3 × Set.Ioi (0 : ℝ) => t.2.val) he
    exact ⟨hd, n, hr⟩

lemma rank_hom : Module.finrank ℚ (ℤ →+ ℚ) = 1 := by
  refine finrank_eq_one (Int.castAddHom ℚ) ?_ ?_
  · intro h
    have h1 := congrArg (fun f : ℤ →+ ℚ => f 1) h
    simpa using h1
  · intro f
    refine ⟨f 1, ?_⟩
    apply AddMonoidHom.ext_int
    change f 1 * (↑(1 : ℤ) : ℚ) = f 1
    simp

end OMA.P_mo_359235

open OMA.P_mo_359235

theorem OMA.solution : type_of% @OMA.S_mo_359235.main := by
  refine ⟨?_, ?_, ?_, radial_quotient, ?_⟩
  · intro p
    by_contra! h
    exact p.property (Set.mem_singleton_iff.mpr (Prod.ext h.1 h.2))
  · intro p hp
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold chartX
      fun_prop (disch := exact hp)
    · simp [undoX, chartX, hp]
    · intro a ha
      change (a • p.2 / (a • p.1), a • p.1) = (p.2 / p.1, a • p.1)
      have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha
      simp only [Complex.real_smul, Prod.mk.injEq, and_true]
      field_simp
    · intro hq
      constructor
      · simp [chartX, switchChart, hp, inv_div]
      · have hn : (chartX p).1 ≠ 0 := div_ne_zero hq hp
        unfold switchChart
        fun_prop (disch := exact hn)
  · intro p hp
    constructor
    · unfold undoX
      fun_prop
    · simp [chartX, undoX, hp]
  · rw [rank_hom]
    omega
