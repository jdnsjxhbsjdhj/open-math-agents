import OMAStatements.S_mo_419011

open scoped TensorProduct

namespace LaurentComparison

noncomputable section

-- 让张量积采用由 Laurent 级数的代数结构给出的标量作用。
local instance (k : Type) [Field k] : Module k (LaurentSeries k) := Algebra.toModule

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]

private theorem constant_map (a : k) :
    algebraMap k (LaurentSeries A) a = HahnSeries.C (algebraMap k A a) := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]

private def extendCoeffs (k A : Type) [Field k] [CommRing A] [Algebra k A] :
    LaurentSeries k →ₐ[k] LaurentSeries A where
  toFun f := f.map (algebraMap k A)
  map_zero' := by ext; simp
  map_one' := HahnSeries.map_one (algebraMap k A).toMonoidWithZeroHom
  map_add' _ _ := HahnSeries.map_add (algebraMap k A).toAddMonoidHom
  map_mul' _ _ := HahnSeries.map_mul (algebraMap k A).toNonUnitalRingHom
  commutes' a := by
    rw [LaurentSeries.algebraMap_apply, constant_map, HahnSeries.map_C]

private def liftMaps {B C : Type} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]
    (i : A →ₐ[k] C) (j : B →ₐ[k] C) : A ⊗[k] B →ₐ[k] C :=
  Algebra.TensorProduct.lift i j (fun _ _ => Commute.all _ _)

private def comparison (k A : Type) [Field k] [CommRing A] [Algebra k A] :
    A ⊗[k] LaurentSeries k →ₐ[k] LaurentSeries A :=
  liftMaps
    ({ HahnSeries.C with commutes' := fun a => (constant_map (A := A) a).symm } :
      A →ₐ[k] LaurentSeries A)
    (extendCoeffs k A)

private theorem coeff_comparison (a : A) (f : LaurentSeries k) (n : ℤ) :
    (comparison k A (a ⊗ₜ[k] f)).coeff n = f.coeff n • a := by
  change (HahnSeries.single 0 a * f.map (algebraMap k A)).coeff n = _
  rw [HahnSeries.coeff_single_zero_mul, HahnSeries.map_coeff, Algebra.smul_def, mul_comm]

-- 按 A 的一组基展开张量，再逐次比较 Laurent 系数。
private theorem comparison_injective : Function.Injective (comparison k A) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  let b := Module.Free.chooseBasis k A
  obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left b x
  unfold Finsupp.sum
  apply Finset.sum_eq_zero
  intro i hi
  have hci : c i = 0 := by
    ext n
    have h := congrArg (fun f : LaurentSeries A => f.coeff n) hx
    simp only [Finsupp.sum, map_sum, HahnSeries.coeff_sum, coeff_comparison,
      HahnSeries.coeff_zero] at h
    exact linearIndependent_iff'.mp b.linearIndependent c.support
      (fun j => (c j).coeff n) h i hi
  rw [hci]
  exact TensorProduct.tmul_zero _ _

private theorem in_range_iff (f : LaurentSeries A) :
    f ∈ Set.range (comparison k A) ↔
      FiniteDimensional k (Submodule.span k (Set.range f.coeff)) := by
  classical
  constructor
  · rintro ⟨x, rfl⟩
    let b := Module.Free.chooseBasis k A
    obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_left b x
    let S := b '' (c.support : Set _)
    have : FiniteDimensional k (Submodule.span k S) :=
      FiniteDimensional.span_of_finite k (c.support.finite_toSet.image b)
    apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span k S)
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    simp only [Finsupp.sum, map_sum, HahnSeries.coeff_sum, coeff_comparison]
    exact Submodule.sum_mem _ fun i hi =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
  · intro h
    -- 将各坐标泛函延拓到 A，逐项作用于 f，得到有限个标量 Laurent 级数。
    let V := Submodule.span k (Set.range f.coeff)
    have : FiniteDimensional k V := h
    let b := Module.finBasis k V
    obtain ⟨p, hp⟩ := V.subtype.exists_leftInverse_of_injective V.ker_subtype
    refine ⟨∑ i, (b i : A) ⊗ₜ[k] f.map ((b.coord i).comp p), ?_⟩
    ext n
    simp only [map_sum, HahnSeries.coeff_sum, coeff_comparison, HahnSeries.map_coeff,
      LinearMap.comp_apply, Module.Basis.coord_apply]
    let v : V := ⟨f.coeff n, Submodule.subset_span (Set.mem_range_self n)⟩
    have hv : p (f.coeff n) = v := DFunLike.congr_fun hp v
    rw [hv]
    simpa only [map_sum, map_smul, Submodule.subtype_apply] using
      congrArg V.subtype (b.sum_repr v)

private theorem trunc_in_range (f : LaurentSeries A) (N : ℤ) :
    HahnSeries.truncLT N f ∈ Set.range (comparison k A) := by
  apply (in_range_iff _).mpr
  apply FiniteDimensional.span_of_finite
  refine (((Set.finite_Ico f.order N).image f.coeff).insert 0).subset ?_
  rintro _ ⟨n, rfl⟩
  by_cases hn : n < N
  · rw [HahnSeries.coeff_truncLT_of_lt hn]
    rcases lt_or_ge n f.order with h | h
    · rw [HahnSeries.coeff_eq_zero_of_lt_order h]
      exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ ⟨n, ⟨h, hn⟩, rfl⟩
  · rw [HahnSeries.coeff_truncLT_of_le (le_of_not_gt hn)]
    exact Set.mem_insert _ _

private theorem surjective_iff :
    Function.Surjective (comparison k A) ↔ FiniteDimensional k A := by
  constructor
  · intro hs
    by_contra hinf
    -- 无限维时，选取可数多个不同的基向量作为一个幂级数的系数。
    let b := Module.Free.chooseBasis k A
    have : Infinite (Module.Free.ChooseBasisIndex k A) :=
      not_finite_iff_infinite.mp fun _ => hinf b.finiteDimensional_of_finite
    let e := Infinite.natEmbedding (Module.Free.ChooseBasisIndex k A)
    let v : ℕ → A := b ∘ e
    have hv : LinearIndependent k v := b.linearIndependent.comp e e.injective
    let f : LaurentSeries A := (PowerSeries.mk v : PowerSeries A)
    have : FiniteDimensional k (Submodule.span k (Set.range f.coeff)) :=
      (in_range_iff f).mp (hs f)
    have hsub : Set.range v ⊆ Set.range f.coeff := by
      rintro _ ⟨n, rfl⟩
      exact ⟨n, by simp only [f, LaurentSeries.coeff_coe_powerSeries, PowerSeries.coeff_mk]⟩
    have : FiniteDimensional k (Submodule.span k (Set.range v)) :=
      Submodule.finiteDimensional_of_le (Submodule.span_mono hsub)
    exact (Infinite.not_finite (α := ℕ)) (linearIndependent_span hv).finite
  · intro h f
    exact (in_range_iff f).mpr (by infer_instance)

end

end LaurentComparison

open LaurentComparison

theorem OMA.solution : type_of% @OMA.S_mo_419011.main := by
  intro k A _ _ _
  exact ⟨comparison k A, coeff_comparison, comparison_injective,
    in_range_iff, trunc_in_range, surjective_iff⟩
