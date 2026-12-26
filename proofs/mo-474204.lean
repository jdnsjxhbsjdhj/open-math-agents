import OMAStatements.S_mo_474204
import Mathlib

namespace OMA_H_S
open OMA.S_mo_474204 TensorProduct

lemma p2l_mono (R : Type) [CommRing R] (n : ℕ) (a : R) :
    polyToLaurent R (Polynomial.monomial n a) = HahnSeries.single (-(n:ℤ)) a := by
  rw [polyToLaurent, Polynomial.aeval_monomial, HahnSeries.single_pow, one_pow]
  have e : n • (-1 : ℤ) = -(n:ℤ) := by simp
  have h : algebraMap R (LaurentSeries R) a = HahnSeries.single 0 a := by
    show HahnSeries.ofPowerSeries ℤ R (algebraMap R (PowerSeries R) a) = HahnSeries.single 0 a
    rw [← PowerSeries.C_eq_algebraMap, HahnSeries.ofPowerSeries_C]
    rfl
  rw [e, h, HahnSeries.single_mul_single, zero_add, mul_one]

lemma res_mono (R : Type) [CommRing R] (n : ℕ) (a : R) (f : LaurentSeries R) :
    residue (polyToLaurent R (Polynomial.monomial n a) * f) = a * f.coeff (n+1) := by
  rw [p2l_mono, residue]
  have h := HahnSeries.coeff_single_mul_add (r := a) (x := f) (a := (n:ℤ)+1) (b := -(n:ℤ))
  have e : (n:ℤ) + 1 + -(n:ℤ) = 1 := by ring
  rw [e] at h
  exact h

lemma res_sum (R : Type) [CommRing R] (s : Finset ℕ) (c : ℕ → R) (f : LaurentSeries R) :
    residue (polyToLaurent R (∑ n ∈ s, Polynomial.monomial n (c n)) * f)
      = ∑ n ∈ s, c n * f.coeff (n+1) := by
  classical
  induction s using Finset.induction with
  | empty => simp [residue]
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, map_add, add_mul, ← ih, ← res_mono]
    simp [residue]

lemma jz : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases h : P = ⊥
  · subst h
    rw [eq_bot_iff]
    intro x hx
    have := Int.isUnit_iff.mp (Ideal.mem_jacobson_bot.mp hx x)
    rw [Ideal.mem_bot]
    rcases this with h1 | h1
    · exact mul_self_eq_zero.mp (by omega)
    · have := mul_self_nonneg x
      omega
  · have := hP.isMaximal h
    exact Ideal.jacobson_eq_self_of_isMaximal

lemma nofg (K : Type) [Field K] [CharZero K] (A : Subalgebra ℤ K) (hA : A.FG)
    (h : ∀ n : ℕ, ((n:K)+1)⁻¹ ∈ A) : False := by
  have : Algebra.FiniteType ℤ A := (Subalgebra.fg_iff_finiteType A).mp hA
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  letI := Ideal.Quotient.field m
  have : Algebra.FiniteType ℤ (A ⧸ m) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ m) Ideal.Quotient.mk_surjective
  have := jz
  have := finite_of_finite_type_of_isJacobsonRing ℤ (A ⧸ m)
  have hne : ∀ n : ℕ, ((n+1 : ℕ) : A ⧸ m) ≠ 0 := by
    intro n h0
    have hu : ((n+1 : ℕ) : A) * ⟨_, h n⟩ = 1 := by
      apply Subtype.ext
      have : ((n:K)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      push_cast
      exact mul_inv_cancel₀ this
    have := congrArg (Ideal.Quotient.mk m) hu
    rw [map_mul, map_natCast, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have : CharZero (A ⧸ m) := by
    apply charZero_of_inj_zero
    intro n hn
    cases n with
    | zero => rfl
    | succ k => exact absurd hn (hne k)
  have hint : Algebra.IsIntegral ℤ (A ⧸ m) := Algebra.IsIntegral.of_finite ℤ _
  have := isField_of_isIntegral_of_isField (R := ℤ) (S := A ⧸ m)
    (algebraMap ℤ (A ⧸ m)).injective_int (Field.toIsField _)
  exact Int.not_isField this

end OMA_H_S

open OMA.S_mo_474204 OMA_H_S TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_474204.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro R S _ _ _
    rw [Set.eq_univ_iff_forall]
    intro μ
    exact ⟨⊤, Algebra.FiniteType.out, fun _ => Algebra.mem_top⟩
  · intro K S _ _ _ _ _ _
    classical
    constructor
    · intro h
      by_contra hinf
      rw [not_finite_iff_infinite] at hinf
      have : Module.Free ℤ (LocallyConstant S ℤ) :=
        LocallyConstant.freeOfProfinite (Profinite.of S)
      let b := Module.Free.chooseBasis ℤ (LocallyConstant S ℤ)
      have : Infinite (Module.Free.ChooseBasisIndex ℤ (LocallyConstant S ℤ)) := by
        rw [← not_finite_iff_infinite]
        intro hfin
        have : Module.Finite ℤ (LocallyConstant S ℤ) := Module.Finite.of_basis b
        obtain ⟨t, ht⟩ := this.fg_top
        let F : S → (t → ℤ) := fun s g => (g : LocallyConstant S ℤ) s
        have hF : Function.Injective F := by
          intro x y hxy
          by_contra hne
          obtain ⟨U, hU, hx, hy⟩ := exists_isClopen_of_totally_separated hne
          have key : ∀ f ∈ Submodule.span ℤ (t : Set (LocallyConstant S ℤ)), f x = f y := by
            intro f hf
            induction hf using Submodule.span_induction with
            | mem g hg => exact congrFun hxy ⟨g, hg⟩
            | zero => rfl
            | add a c _ _ ha hc => simp [ha, hc]
            | smul r a _ ha => exact congrArg (r • ·) ha
          have := key (LocallyConstant.charFn ℤ hU) (ht ▸ Submodule.mem_top)
          have hy' : y ∉ U := hy
          simp [LocallyConstant.coe_charFn, hx, hy'] at this
        have hr : (Set.range F).Finite := by
          apply Set.Finite.subset (Set.Finite.pi (t := fun g : t => Set.range (g : LocallyConstant S ℤ))
            (fun g => (g : LocallyConstant S ℤ).range_finite))
          rintro _ ⟨s, rfl⟩ g _
          exact ⟨s, rfl⟩
        have : Finite (Set.range F) := hr.to_subtype
        have : Finite S := Finite.of_injective (Set.rangeFactorization F)
          (fun x y hxy => hF (congrArg Subtype.val hxy))
        exact not_finite S
      let e := Infinite.natEmbedding (Module.Free.ChooseBasisIndex ℤ (LocallyConstant S ℤ))
      let μ : LocallyConstant S ℤ →+ K :=
        (b.constr ℤ (fun i => (((Function.invFun (⇑e) i : ℕ) : K) + 1)⁻¹)).toAddMonoidHom
      have hμ : μ ∈ solidMeasures K S := h ▸ Set.mem_univ _
      obtain ⟨A, hA, hmem⟩ := hμ
      refine nofg K A hA (fun n => ?_)
      have := hmem (b (e n))
      simpa [μ, Function.leftInverse_invFun e.injective n] using this
    · intro _
      rw [Set.eq_univ_iff_forall]
      intro μ
      have : Module.Finite ℤ (LocallyConstant S ℤ) :=
        Module.Finite.of_injective
          ({ toFun := fun f => (f : S → ℤ), map_add' := fun _ _ => rfl,
             map_smul' := fun _ _ => rfl } : LocallyConstant S ℤ →ₗ[ℤ] (S → ℤ))
          (fun _ _ h => DFunLike.coe_injective h)
      obtain ⟨t, ht⟩ := this.fg_top
      refine ⟨Algebra.adjoin ℤ (μ '' (t : Set (LocallyConstant S ℤ))),
        Subalgebra.fg_def.mpr ⟨_, t.finite_toSet.image μ, rfl⟩, fun f => ?_⟩
      have hf : f ∈ Submodule.span ℤ (t : Set (LocallyConstant S ℤ)) := ht ▸ Submodule.mem_top
      induction hf using Submodule.span_induction with
      | mem g hg => exact Algebra.subset_adjoin ⟨g, hg, rfl⟩
      | zero => simp
      | add a c _ _ ha hc => rw [map_add]; exact add_mem ha hc
      | smul r a _ ha => rw [map_zsmul]; exact zsmul_mem ha r
  · intro R A _ _ _ hfp
    let P := Algebra.Presentation.ofFinitePresentation R A
    let A₀ := Algebra.adjoin ℤ P.coeffs
    have : P.HasCoeffs A₀ := ⟨by simp [A₀]⟩
    exact ⟨A₀, P.ModelOfHasCoeffs A₀, inferInstance, inferInstance,
      Subalgebra.fg_def.mpr ⟨_, P.finite_coeffs, rfl⟩, inferInstance,
      ⟨(P.tensorModelOfHasCoeffsEquiv A₀).symm⟩⟩
  · intro R A _ _ _ hs
    exact Algebra.Smooth.exists_subalgebra_fg ℤ R A
  · intro R _
    refine ⟨fun P => ?_, fun φ hφ => ?_⟩
    · have hP : ∀ f, residue (polyToLaurent R P * f)
          = ∑ n ∈ Finset.range (P.natDegree+1), P.coeff n * f.coeff (n+1) := by
        intro f
        rw [← res_sum, ← Polynomial.as_sum_range]
      let φ : LaurentSeries R →ₗ[R] R :=
        { toFun := fun f => ∑ n ∈ Finset.range (P.natDegree+1), P.coeff n * f.coeff (n+1)
          map_add' := fun f g => by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun r f => by
            simp [Finset.mul_sum, mul_left_comm] }
      refine ⟨φ, ⟨fun Q => ?_, (P.natDegree:ℤ)+2, fun f hf => ?_⟩, fun f => (hP f).symm⟩
      · show ∑ n ∈ Finset.range (P.natDegree+1), P.coeff n * (polyToLaurent R Q).coeff (n+1) = 0
        rw [← hP, ← map_mul, residue]
        conv_lhs => rw [(P * Q).as_sum_range]
        rw [map_sum, HahnSeries.coeff_sum]
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [p2l_mono, HahnSeries.coeff_single_of_ne]
        omega
      · show ∑ n ∈ Finset.range (P.natDegree+1), P.coeff n * f.coeff (n+1) = 0
        refine Finset.sum_eq_zero fun n hn => ?_
        rw [Finset.mem_range] at hn
        rw [hf _ (by omega), mul_zero]
    · obtain ⟨hpoly, N, hN⟩ := hφ
      let M := N.toNat
      let P : Polynomial R := ∑ n ∈ Finset.range M,
        Polynomial.monomial n (φ (HahnSeries.single ((n:ℤ)+1) 1))
      have main : ∀ f, φ f = residue (polyToLaurent R P * f) := by
        intro f
        rw [res_sum]
        let g := f - ∑ n ∈ Finset.range M, f.coeff (n+1) • HahnSeries.single ((n:ℤ)+1) (1:R)
        have hg : ∀ m : ℤ, g.coeff m = f.coeff m - (if 0 < m ∧ m ≤ M then f.coeff m else 0) := by
          intro m
          simp only [g, HahnSeries.coeff_sub, HahnSeries.coeff_sum, HahnSeries.coeff_smul]
          congr 1
          split
          · rename_i h
            rw [Finset.sum_eq_single (m-1).toNat]
            · have : (((m-1).toNat : ℕ) : ℤ) + 1 = m := by omega
              rw [this]
              simp
            · intro k _ hk
              rw [HahnSeries.coeff_single_of_ne (by omega), smul_zero]
            · intro hk
              exact absurd (Finset.mem_range.mpr (by omega)) hk
          · refine Finset.sum_eq_zero fun k hk => ?_
            rw [Finset.mem_range] at hk
            rw [HahnSeries.coeff_single_of_ne (by omega), smul_zero]
        let K := (-g.order).toNat + 1
        let Q : Polynomial R := ∑ k ∈ Finset.range K, Polynomial.monomial k (g.coeff (-(k:ℤ)))
        have hQ : ∀ m : ℤ, (polyToLaurent R Q).coeff m
            = if m ≤ 0 ∧ -m < K then g.coeff m else 0 := by
          intro m
          simp only [Q, map_sum, p2l_mono, HahnSeries.coeff_sum]
          split
          · rename_i h
            rw [Finset.sum_eq_single (-m).toNat]
            · have : -(((-m).toNat : ℕ) : ℤ) = m := by omega
              rw [this]
              simp
            · intro k _ hk
              rw [HahnSeries.coeff_single_of_ne (by omega)]
            · intro hk
              exact absurd (Finset.mem_range.mpr (by omega)) hk
          · refine Finset.sum_eq_zero fun k hk => ?_
            rw [Finset.mem_range] at hk
            rw [HahnSeries.coeff_single_of_ne (by omega)]
        have h0 : φ (g - polyToLaurent R Q) = 0 := by
          apply hN
          intro m hm
          rw [HahnSeries.coeff_sub, hQ]
          split
          · rw [sub_self]
          · rename_i h
            rw [sub_zero]
            by_cases hm0 : m ≤ 0
            · apply HahnSeries.coeff_eq_zero_of_lt_order
              omega
            · rw [hg, if_pos (by omega), sub_self]
        rw [map_sub, hpoly, sub_zero] at h0
        simp only [g, map_sub, map_sum, map_smul, smul_eq_mul, sub_eq_zero] at h0
        rw [h0]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      refine ⟨P, main, fun P' hP' => ?_⟩
      ext n
      have h1 : ∀ Q : Polynomial R,
          residue (polyToLaurent R Q * HahnSeries.single ((n:ℤ)+1) 1) = Q.coeff n := by
        intro Q
        conv_lhs => rw [Q.as_sum_range' (max (Q.natDegree+1) (n+1)) (by omega)]
        rw [res_sum, Finset.sum_eq_single n]
        · simp
        · intro k _ hk
          rw [HahnSeries.coeff_single_of_ne (by omega), mul_zero]
        · intro hk
          exact absurd (Finset.mem_range.mpr (by omega)) hk
      rw [← h1 P', ← h1 P, ← hP', ← main]
