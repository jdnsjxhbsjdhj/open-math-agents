import OMAStatements.S_mo_16813

-- Credit: @pankajarm

open OMA.S_mo_16813
open InnerProductSpace
open scoped InnerProductSpace

namespace OMA.P_mo_16813

noncomputable def basis : HilbertBasis ℕ ℂ H :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H)

lemma basis_inner (i j : ℕ) :
    inner ℂ (basis i) (basis j) = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp basis.orthonormal i j

lemma rankOne_mem (x y : H) : rankOne ℂ x y ∈ finiteRank :=
  Submodule.subset_span ⟨x, y, rfl⟩

lemma mul_mem_finiteRank (a b : Operator) (hb : b ∈ finiteRank) :
    a * b ∈ finiteRank := by
  induction hb using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x, y, rfl⟩ := ht
    rw [ContinuousLinearMap.mul_def, comp_rankOne]
    exact rankOne_mem _ _
  | zero => simp [finiteRank.zero_mem]
  | add x y hx hy ihx ihy =>
    rw [mul_add]
    exact finiteRank.add_mem ihx ihy
  | smul c x hx ih =>
    rw [mul_smul_comm]
    exact finiteRank.smul_mem c ih

lemma star_mem_finiteRank (a : Operator) (ha : a ∈ finiteRank) :
    star a ∈ finiteRank := by
  induction ha using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨x, y, rfl⟩ := ht
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne]
    exact rankOne_mem _ _
  | zero => simp [finiteRank.zero_mem]
  | add x y hx hy ihx ihy =>
    rw [star_add]
    exact finiteRank.add_mem ihx ihy
  | smul c x hx ih =>
    rw [star_smul]
    exact finiteRank.smul_mem (star c) ih

noncomputable def smooth : NonUnitalStarSubalgebra ℂ Operator where
  carrier := finiteRank
  zero_mem' := finiteRank.zero_mem
  add_mem' := finiteRank.add_mem
  mul_mem' := fun {_ _} _ hb => mul_mem_finiteRank _ _ hb
  smul_mem' := fun c _ h => finiteRank.smul_mem c h
  star_mem' := fun {_} h => star_mem_finiteRank _ h

noncomputable def compactAlgebra : NonUnitalStarSubalgebra ℂ Operator :=
  smooth.topologicalClosure

lemma smooth_subset : smooth ≤ compactAlgebra :=
  smooth.le_topologicalClosure

lemma finiteRank_compact {a : Operator} (ha : a ∈ finiteRank) :
    IsCompactOperator (⇑a) := by
  have hle : finiteRank ≤ compactOperator (RingHom.id ℂ) H H := by
    apply Submodule.span_le.mpr
    rintro a ⟨x, y, rfl⟩
    change IsCompactOperator (⇑(rankOne ℂ x y))
    rw [rankOne_def']
    exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ y)).clm_comp
      (ContinuousLinearMap.toSpanSingleton ℂ x)
  exact hle ha

lemma compact_of_mem {a : Operator} (ha : a ∈ compactAlgebra) :
    IsCompactOperator (⇑a) :=
  closure_minimal (fun _ ha => finiteRank_compact ha)
    isClosed_setOfPred_isCompactOperator ha

lemma acts_onto (x : H) : ∃ a ∈ smooth, ∃ y : H, a y = x := by
  refine ⟨rankOne ℂ x (basis 0), rankOne_mem _ _, basis 0, ?_⟩
  simp only [rankOne_apply, basis_inner, if_true, one_smul]

lemma no_left_identity :
    ¬ ∃ e ∈ compactAlgebra, ∀ a ∈ compactAlgebra, e * a = a := by
  rintro ⟨e, he, hleft⟩
  have heq : e = 1 := by
    apply ContinuousLinearMap.ext
    intro x
    obtain ⟨a, ha, y, rfl⟩ := acts_onto x
    exact congrArg (fun T : Operator => T y) (hleft a (smooth_subset ha))
  have hid : IsCompactOperator (id : H → H) := by
    change IsCompactOperator (⇑(1 : Operator))
    rw [← heq]
    exact compact_of_mem he
  let : FiniteDimensional ℂ H := isCompactOperator_id_iff_finiteDimensional.mp hid
  exact Module.Finite.not_linearIndependent_of_infinite basis basis.orthonormal.linearIndependent

noncomputable def rankInAlgebra (x y : H) : compactAlgebra :=
  ⟨rankOne ℂ x y, smooth_subset (rankOne_mem _ _)⟩

lemma rankInAlgebra_mul (x y z w : H) :
    rankInAlgebra x y * rankInAlgebra z w =
      inner ℂ y z • rankInAlgebra x w := by
  apply Subtype.ext
  exact rankOne_comp_rankOne x y z w

lemma projection_sum_norm (s : Finset ℕ) :
    ‖∑ i ∈ s, rankInAlgebra (basis i) (basis i)‖ ≤ 1 := by
  let p (i : ℕ) : Operator := rankOne ℂ (basis i) (basis i)
  have hp (i : ℕ) : IsStarProjection (p i) :=
    isStarProjection_rankOne_self (basis.orthonormal.norm_eq_one i)
  have ho : OrthogonalIdempotents p := by
    refine ⟨fun i => (hp i).isIdempotentElem, ?_⟩
    intro i j hij
    simp [p, ContinuousLinearMap.mul_def, rankOne_comp_rankOne, basis_inner, hij]
  have hproj : IsStarProjection (∑ i ∈ s, p i) :=
    ⟨ho.isIdempotentElem_sum, isSelfAdjoint_sum s (fun i _ => (hp i).isSelfAdjoint)⟩
  change ‖NonUnitalStarSubalgebraClass.subtype compactAlgebra
    (∑ i ∈ s, rankInAlgebra (basis i) (basis i))‖ ≤ 1
  rw [map_sum]
  simpa only [NonUnitalStarSubalgebraClass.subtype_apply, rankInAlgebra, p] using hproj.norm_le _

lemma trace_vanishes (τ : compactAlgebra →L[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) : τ = 0 := by
  let : NormedSpace ℂ compactAlgebra :=
    { norm_smul_le := fun r a => norm_smul_le r (a : Operator) }
  let v := basis 0
  let c := τ (rankInAlgebra v v)
  have hv : inner ℂ v v = 1 := by simpa only [if_true] using basis_inner 0 0
  have cyclic (x y : H) :
      τ (rankInAlgebra x y) = inner ℂ y x * c := by
    simpa only [rankInAlgebra_mul, hv, one_smul, map_smul, c, smul_eq_mul] using
      hτ (rankInAlgebra x v) (rankInAlgebra v y)
  have hc : c = 0 := by
    by_contra hne
    have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hne
    obtain ⟨n, hn⟩ := exists_nat_gt (‖τ‖ / ‖c‖)
    let p := ∑ i ∈ Finset.range n, rankInAlgebra (basis i) (basis i)
    have hp : ‖p‖ ≤ 1 := projection_sum_norm _
    have heq : τ p = (n : ℂ) * c := by
      rw [map_sum]
      simp only [cyclic, basis_inner, if_true, one_mul, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
    have hb := τ.unit_le_opNorm p hp
    rw [heq, norm_mul, Complex.norm_natCast] at hb
    exact (not_lt_of_ge hb) ((div_lt_iff₀ hpos).mp hn)
  let f : smooth → compactAlgebra := Set.inclusion smooth_subset
  have hf : DenseRange f := (denseRange_inclusion_iff smooth_subset).mpr subset_rfl
  have hz (a : smooth) : τ (f a) = 0 := by
    obtain ⟨a, ha⟩ := a
    change a ∈ finiteRank at ha
    change τ ⟨a, smooth_subset ha⟩ = 0
    induction ha using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨x, y, rfl⟩ := ht
      change τ (rankInAlgebra x y) = 0
      simp [cyclic, hc]
    | zero => exact map_zero τ
    | add x y hx hy ihx ihy =>
      change τ (⟨x, smooth_subset hx⟩ + ⟨y, smooth_subset hy⟩) = 0
      rw [map_add, ihx, ihy, add_zero]
    | smul k x hx ih =>
      change τ (k • ⟨x, smooth_subset hx⟩) = 0
      rw [map_smul, ih, smul_zero]
  have hEq : Set.EqOn τ (0 : compactAlgebra →L[ℂ] ℂ) (Set.range f) := by
    rintro _ ⟨a, rfl⟩
    exact hz a
  apply ContinuousLinearMap.ext
  intro a
  exact hEq.closure τ.continuous (continuous_zero : Continuous
    (⇑(0 : compactAlgebra →L[ℂ] ℂ))) (hf a)

lemma resolvent (z : ℂ) (hz : z.im ≠ 0) :
    ∃ R : Operator,
      (0 - z • 1) * R = 1 ∧ R * (0 - z • 1) = 1 ∧
      (∀ a ∈ compactAlgebra, IsCompactOperator (⇑(a * R))) ∧
      (∀ a ∈ smooth, a * R ∈ finiteRank) := by
  have hz' : z ≠ 0 := fun h => hz (by simp [h])
  have hn : -z ≠ 0 := neg_ne_zero.mpr hz'
  let R : Operator := (-z)⁻¹ • 1
  have hsub : (0 : Operator) - z • 1 = (-z) • 1 := by simp
  refine ⟨R, ?_, ?_, ?_, ?_⟩
  · rw [hsub, show R = (-z)⁻¹ • 1 by rfl, smul_mul_smul_comm,
      mul_inv_cancel₀ hn, one_mul, one_smul]
  · rw [hsub, show R = (-z)⁻¹ • 1 by rfl, smul_mul_smul_comm,
      inv_mul_cancel₀ hn, one_mul, one_smul]
  · intro a ha
    rw [show a * R = (-z)⁻¹ • a by simp [R]]
    change IsCompactOperator ((-z)⁻¹ • (⇑a : H → H))
    exact (compact_of_mem ha).smul (-z)⁻¹
  · intro a ha
    rw [show a * R = (-z)⁻¹ • a by simp [R]]
    exact finiteRank.smul_mem _ ha

end OMA.P_mo_16813

open OMA.P_mo_16813

theorem OMA.solution : type_of% @OMA.S_mo_16813.main :=
  ⟨smooth, compactAlgebra, 0, rfl, acts_onto, no_left_identity,
    IsSelfAdjoint.zero _, resolvent, trace_vanishes⟩
