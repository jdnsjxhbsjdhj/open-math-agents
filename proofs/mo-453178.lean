import OMAStatements.S_mo_453178

open OMA.S_mo_453178

namespace OMA.P_mo_453178

lemma abs_eq_one_of_bound (S : Subgroup ℝˣ) (B : ℝ)
    (hB : ∀ x : S, |((x : ℝˣ) : ℝ)| ≤ B) (x : S) :
    |((x : ℝˣ) : ℝ)| = 1 := by
  have upper (y : S) : |((y : ℝˣ) : ℝ)| ≤ 1 := by
    by_contra! hy
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt B hy
    exact (not_lt_of_ge (by simpa only [Subgroup.coe_pow, Units.val_pow_eq_pow_val,
      abs_pow] using (hB (y ^ n)))) hn
  have hi := upper x⁻¹
  change |(((x : ℝˣ)⁻¹ : ℝˣ) : ℝ)| ≤ 1 at hi
  rw [Units.val_inv_eq_inv_val, abs_inv] at hi
  exact le_antisymm (upper x) ((inv_le_one₀ (abs_pos.mpr (x : ℝˣ).ne_zero)).mp hi)

lemma algebraic_of_abs_eq_one (S : Subgroup ℝˣ)
    (h : ∀ x : S, |((x : ℝˣ) : ℝ)| = 1) : IsRealAlgebraic S := by
  classical
  let m : ℝˣ := Units.mk0 (-1 : ℝ) (by norm_num)
  have hmval : (m : ℝ) = -1 := rfl
  have signs (x : ℝˣ) (hx : x ∈ S) : (x : ℝ) = 1 ∨ (x : ℝ) = -1 := by
    apply sq_eq_one_iff.mp
    have he : |(x : ℝ)| = |(1 : ℝ)| := by simpa using (h ⟨x, hx⟩)
    simpa [pow_two] using abs_eq_iff_mul_self_eq.mp he
  by_cases hm : m ∈ S
  · refine ⟨Polynomial.X ^ 2 - 1, fun x => ?_⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, sub_eq_zero, sq_eq_one_iff]
    refine ⟨signs x, ?_⟩
    rintro (hx | hx)
    · have e : x = 1 := Units.ext (by simpa using hx)
      simpa [e] using S.one_mem
    · have e : x = m := Units.ext (hx.trans hmval.symm)
      simpa [e] using hm
  · refine ⟨Polynomial.X - 1, fun x => ?_⟩
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_eq_zero]
    constructor
    · intro hx
      rcases signs x hx with he | he
      · exact he
      · exact (hm ((Units.ext (he.trans hmval.symm) : x = m) ▸ hx)).elim
    · intro hx
      have e : x = 1 := Units.ext (by simpa using hx)
      simpa [e] using S.one_mem

end OMA.P_mo_453178

open OMA.P_mo_453178

theorem OMA.solution : type_of% @OMA.S_mo_453178.main := by
  classical
  rintro G ⟨H, ⟨p, hp⟩, hHG, hcompact⟩
  by_cases hz : p = 0
  · refine ⟨0, fun x => ⟨fun _ => by simp, fun _ => hHG ((hp x).mpr ?_)⟩⟩
    simp [hz]
  obtain ⟨A, hA⟩ := ((Polynomial.finite_setOfPred_isRoot hz).image
    (fun a : ℝ => |a|)).bddAbove
  have hH (x : H) : |((x : ℝˣ) : ℝ)| ≤ A :=
    hA ⟨(x : ℝˣ), (hp x).mp x.property, rfl⟩
  let f : G →* ℝ :=
    absHom.toMonoidHom.comp ((Units.coeHom ℝ).comp G.subtype)
  let N := H.subgroupOf G
  have hN : N ≤ f.ker := by
    intro x hx
    exact abs_eq_one_of_bound H A hH ⟨x, hx⟩
  let q : G ⧸ N →* ℝ := QuotientGroup.lift N f hN
  have hq : Continuous q := by
    apply (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
    change Continuous (fun x : G => |((x : ℝˣ) : ℝ)|)
    exact continuous_abs.comp (Units.continuous_val.comp continuous_subtype_val)
  letI : CompactSpace (G ⧸ N) := hcompact
  obtain ⟨B, hB⟩ := (isCompact_range hq).bddAbove
  apply algebraic_of_abs_eq_one G
  apply abs_eq_one_of_bound G B
  intro x
  exact hB ⟨QuotientGroup.mk x, rfl⟩
