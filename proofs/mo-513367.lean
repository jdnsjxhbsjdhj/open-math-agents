import OMAStatements.S_mo_513367

open OMA.S_mo_513367 Polynomial UniqueFactorizationMonoid FreeAbelianGroup

namespace OMA.S_mo_513367

variable {K : Type} [Field K]

open Classical in
private lemma factors_val (p : K[X]) :
    (finiteFactors p).map Subtype.val = normalizedFactors p := by
  rw [finiteFactors, Multiset.map_pmap]
  exact (Multiset.pmap_eq_map _ (fun q => q) _ _).trans (Multiset.map_id' _)

private lemma degree_point (v : Point K) :
    divisorDegree (of v) = (pointDegree v : ℤ) :=
  lift_apply_of _ _

private lemma degree_finiteZeros {p : K[X]} (hp : p ≠ 0) :
    divisorDegree (finiteZeros p) = (p.natDegree : ℤ) := by
  classical
  have h := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (prod_normalizedFactors hp))
  rw [natDegree_multiset_prod _ (zero_notMem_normalizedFactors _), ← factors_val p] at h
  rw [finiteZeros, map_multiset_sum, ← h, Nat.cast_multiset_sum]
  simp only [Multiset.map_map, Function.comp_def, degree_point, pointDegree]

private lemma degree_principal {f : RatFunc K} (hf : f ≠ 0) :
    divisorDegree (principalDivisor f) = 0 := by
  rw [principalDivisor, map_sub, map_sub, degree_finiteZeros (RatFunc.num_ne_zero hf),
    degree_finiteZeros f.denom_ne_zero, map_zsmul, degree_point]
  simp [pointDegree, RatFunc.intDegree]

private lemma principal_point (p : FinitePoint K) :
    principalDivisor (algebraMap K[X] (RatFunc K) p.val) =
      of (some p) - p.val.natDegree • of (none : Point K) := by
  classical
  have hp : finiteFactors p.val = {p} := by
    apply Multiset.map_injective Subtype.val_injective
    rw [factors_val, normalizedFactors_irreducible p.property.1, p.property.2.normalize_eq_self,
      Multiset.map_singleton]
  have h1 : finiteFactors (1 : K[X]) = 0 := by
    apply Multiset.map_injective Subtype.val_injective
    rw [factors_val, normalizedFactors_one, Multiset.map_zero]
  rw [principalDivisor, RatFunc.num_algebraMap, RatFunc.denom_algebraMap,
    RatFunc.intDegree_polynomial]
  simp [finiteZeros, hp, h1]

-- 平移公式从闭点延拓到任意整数系数的除子，包括负重数。
private lemma translate (F : Divisor K → ℂ) {c : ℂ} (hc : c ≠ 0)
    (ht : ∀ (D : Divisor K) (v : Point K), F (D + of v) = F D * c ^ pointDegree v)
    (E : Divisor K) : ∀ D : Divisor K, F (D + E) = F D * c ^ divisorDegree E := by
  induction E using FreeAbelianGroup.induction_on with
  | zero => intro D; simp
  | of v =>
    intro D
    rw [ht, degree_point, zpow_natCast]
  | neg v ih =>
    intro D
    have hn := zpow_ne_zero (divisorDegree (of v)) hc
    apply mul_right_cancel₀ hn
    rw [← ih (D + -of v), add_assoc, neg_add_cancel, add_zero, map_neg, zpow_neg,
      mul_assoc, inv_mul_cancel₀ hn, mul_one]
  | add E₁ E₂ ih₁ ih₂ =>
    intro D
    rw [← add_assoc, ih₂, ih₁, map_add, zpow_add₀ hc, mul_assoc]

end OMA.S_mo_513367

theorem OMA.solution : type_of% @OMA.S_mo_513367.main := by
  intro K _ _ a F
  constructor
  · rintro ⟨h0, hprincipal, ht⟩
    have ha : a none ≠ 0 := by
      intro h
      have e := ht (-of none) none
      rw [neg_add_cancel, h0, h, mul_zero] at e
      exact one_ne_zero e
    have hinf (n : ℕ) : F (n • of none) = a none ^ n := by
      induction n with
      | zero => simpa using h0
      | succ n ih => rw [succ_nsmul, ht, ih, pow_succ]
    -- 对首一不可约多项式 p，主除子关系把 [p] 化为 deg(p) 个无穷远点。
    have hev (v : Point K) : a v = a none ^ pointDegree v := by
      cases v with
      | none => simp [pointDegree]
      | some p =>
        have e := hprincipal (p.val.natDegree • of none)
          (algebraMap K[X] (RatFunc K) p.val) (RatFunc.algebraMap_ne_zero p.property.1.ne_zero)
        rw [principal_point, add_comm, sub_add_cancel, hinf] at e
        have h := ht 0 (some p)
        rw [zero_add, h0, one_mul] at h
        exact h.symm.trans e
    refine ⟨ha, hev, fun D => ?_⟩
    have h := translate F ha (fun E v => by rw [ht, hev v]) D 0
    rwa [zero_add, h0, one_mul] at h
  · rintro ⟨ha, hev, hF⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hF, map_zero, zpow_zero]
    · intro D f hf
      rw [hF, hF D, map_add, degree_principal hf, add_zero]
    · intro D v
      rw [hF, hF D, map_add, degree_point, zpow_add₀ ha, zpow_natCast, hev v]
