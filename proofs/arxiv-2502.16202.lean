import OMAStatements.S_arxiv_2502_16202

/-
Whole registered target: arxiv-2502.16202, Conjecture 8.20.
Original target argument and Lean development by the submitting agent.
Known norm/discriminant and critical-orbit data: Javier San Martin Martinez,
A Markov model for factorisation of iterated cubic polynomials,
arXiv:2502.16202v4, DOI 10.48550/arXiv.2502.16202 (unrefereed preprint).
Statement: @AkiRA-COM-FP, PR #69493; sign audit: @intellicoins1, note #574133.
The Newton/Hensel ingredient is adapted from Mathlib, Johan Commelin,
Copyright (c) 2021 Johan Commelin. Released under the Apache 2.0 license.
Mathlib normal restriction/root actions: Thomas Browning and Patrick Lutz;
Cubic definitions: David Kurniadi Angdinata. Full source credits in PR body.
-/
namespace PCFLocalBranches
open Polynomial IsLocalRing Function List
open scoped Ring

noncomputable def exists_root_complete {R : Type*} [CommRing R] (I : Ideal R)
    [IsAdicComplete I R] (f : R[X]) (a₀ : R) (h₁ : f.eval a₀ ∈ I)
    (h₂ : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀))) :
    ∃ a : R, f.IsRoot a ∧ a - a₀ ∈ I := by
  classical
    let f' := derivative f

    let c : ℕ → R := fun n => Nat.recOn n a₀ fun _ b => b - f.eval b * (f'.eval b)⁻¹ʳ
    have hc : ∀ n, c (n + 1) = c n - f.eval (c n) * (f'.eval (c n))⁻¹ʳ := by
      intro n
      simp only [c]

    have hc_mod : ∀ n, c n ≡ a₀ [SMOD I] := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => ?_
      rw [hc, sub_eq_add_neg, ← add_zero a₀]
      refine ih.add ?_
      rw [SModEq.zero, Ideal.neg_mem_iff]
      refine I.mul_mem_right _ ?_
      rw [← SModEq.zero] at h₁ ⊢
      exact (ih.eval f).trans h₁
    have hf'c : ∀ n, IsUnit (f'.eval (c n)) := by
      intro n
      have := isLocalHom_of_le_jacobson_bot I (IsAdicComplete.le_jacobson_bot I)
      apply IsUnit.of_map (Ideal.Quotient.mk I)
      convert! h₂ using 1
      exact SModEq.def.mp ((hc_mod n).eval _)
    have hfcI : ∀ n, f.eval (c n) ∈ I ^ (n + 1) := by
      intro n
      induction n with
      | zero => simpa only [Nat.rec_zero, zero_add, pow_one] using! h₁
      | succ n ih => ?_
      rw [← taylor_eval_sub (c n), hc, sub_eq_add_neg, sub_eq_add_neg,
        add_neg_cancel_comm]
      rw [eval_eq_sum, sum_over_range' _ _ _ (lt_add_of_pos_right _ zero_lt_two), ←
        Finset.sum_range_add_sum_Ico _ (Nat.le_add_left _ _)]
      swap
      · intro i
        rw [zero_mul]
      refine Ideal.add_mem _ ?_ ?_
      · rw [← one_add_one_eq_two, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
          taylor_coeff_zero, taylor_coeff_one, pow_zero, pow_one, mul_one, mul_neg,
          mul_left_comm, Ring.mul_inverse_cancel _ (hf'c n), mul_one, add_neg_cancel]
        exact Ideal.zero_mem _
      · refine Submodule.sum_mem _ ?_
        simp only [Finset.mem_Ico]
        rintro i ⟨h2i, _⟩
        have aux : n + 2 ≤ i * (n + 1) := by trans 2 * (n + 1) <;> nlinarith only [h2i]
        refine Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right aux ?_)
        rw [pow_mul']
        exact Ideal.pow_mem_pow ((Ideal.neg_mem_iff _).2 <| Ideal.mul_mem_right _ _ ih) _

    have aux : ∀ m n, m ≤ n → c m ≡ c n [SMOD (I ^ m • ⊤ : Ideal R)] := by
      intro m n hmn
      rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      clear hmn
      induction k with
      | zero => rw [add_zero]
      | succ k ih => ?_
      rw [← add_assoc, hc, ← add_zero (c m), sub_eq_add_neg]
      refine ih.add ?_
      symm
      rw [SModEq.zero, Ideal.neg_mem_iff]
      refine Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right ?_ (hfcI _))
      rw [add_assoc]
      exact le_self_add

    obtain ⟨a, ha⟩ := IsPrecomplete.prec' c (aux _ _)
    refine ⟨a, ?_, ?_⟩
    · show f.IsRoot a
      suffices ∀ n, f.eval a ≡ 0 [SMOD (I ^ n • ⊤ : Ideal R)] by exact IsHausdorff.haus' _ this
      intro n
      specialize ha n
      rw [← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one] at ha ⊢
      refine (ha.symm.eval f).trans ?_
      rw [SModEq.zero]
      exact Ideal.pow_le_pow_right le_self_add (hfcI _)
    · show a - a₀ ∈ I
      specialize ha (0 + 1)
      rw [hc, pow_one, ← Ideal.one_eq_top, Ideal.smul_eq_mul, mul_one, sub_eq_add_neg] at ha
      rw [← SModEq.sub_mem, ← add_zero a₀]
      refine ha.symm.trans (SModEq.rfl.add ?_)
      rw [SModEq.zero, Ideal.neg_mem_iff]
      exact Ideal.mul_mem_right _ _ h₁

noncomputable def exists_powerSeries_root {K : Type*} [Field K]
    (f : (PowerSeries K)[X]) (b : K)
    (h₀ : PowerSeries.constantCoeff (f.eval (PowerSeries.C b)) = 0)
    (h₁ : PowerSeries.constantCoeff (f.derivative.eval (PowerSeries.C b)) ≠ 0) :
    ∃ β : PowerSeries K, PowerSeries.constantCoeff β = b ∧ f.eval β = 0 := by
  have hmem : f.eval (PowerSeries.C b) ∈ Ideal.span {PowerSeries.X} := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, h₀]
  have hunit : IsUnit (Ideal.Quotient.mk (Ideal.span {PowerSeries.X})
      (f.derivative.eval (PowerSeries.C b))) := by
    apply IsUnit.map
    rw [PowerSeries.isUnit_iff_constantCoeff]
    exact h₁.isUnit
  obtain ⟨β,hβ,hβb⟩ := exists_root_complete (Ideal.span {PowerSeries.X})
    f (PowerSeries.C b) hmem hunit
  refine ⟨β,?_,hβ⟩
  rwa [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub,
    PowerSeries.constantCoeff_C, sub_eq_zero] at hβb

noncomputable def rescaleEquiv {K : Type*} [Field K] (u : Kˣ) :
    PowerSeries K ≃ₐ[K] PowerSeries K where
  toFun := PowerSeries.rescale (u : K)
  invFun := PowerSeries.rescale (↑u⁻¹ : K)
  left_inv f := by
    rw [PowerSeries.rescale_rescale]
    simp
  right_inv f := by
    rw [PowerSeries.rescale_rescale]
    simp
  map_mul' f g := (PowerSeries.rescale (u : K)).map_mul f g
  map_add' f g := (PowerSeries.rescale (u : K)).map_add f g
  commutes' c := by
    change PowerSeries.rescale (u : K) (PowerSeries.C c) = PowerSeries.C c
    ext n
    by_cases h : n = 0
    · subst n; simp
    · simp [PowerSeries.coeff_C, h]

noncomputable def constantCoeff_eval {K : Type*} [Field K]
    (f : (PowerSeries K)[X]) (b : PowerSeries K) :
    PowerSeries.constantCoeff (f.eval b) =
      (f.map PowerSeries.constantCoeff).eval (PowerSeries.constantCoeff b) := by
  rw [Polynomial.eval_map]
  change PowerSeries.constantCoeff (f.eval₂ (RingHom.id _) b) = _
  rw [Polynomial.hom_eval₂]
  rfl

noncomputable def normalizedEquation {K : Type*} [Field K]
    (R : K[X]) (e m : ℕ) : (PowerSeries K)[X] :=
  X ^ e * (R.map PowerSeries.C).comp (C (PowerSeries.X ^ m) * X) - 1

noncomputable def normalizedEquation_constant {K : Type*} [Field K]
    (R : K[X]) (e m : ℕ) (hm : m ≠ 0) :
    (normalizedEquation R e m).map PowerSeries.constantCoeff =
      X ^ e * C (R.eval 0) - 1 := by
  simp [normalizedEquation, Polynomial.map_comp, Polynomial.map_map,
    PowerSeries.constantCoeff_X, zero_pow hm, Polynomial.comp_zero,
    Polynomial.eval_zero_map]

noncomputable def exists_ramified_branch {K : Type*} [Field K] [CharZero K]
    (R : K[X]) (e m : ℕ) (he : e ≠ 0) (hm : m ≠ 0)
    (a : K) (ha : a ^ e * R.eval 0 = 1) :
    ∃ β : PowerSeries K, PowerSeries.constantCoeff β = a ∧
      β ^ e * (R.map PowerSeries.C).eval (PowerSeries.X ^ m * β) = 1 := by
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, zero_pow he, zero_mul] at ha
    exact zero_ne_one ha
  have hR : R.eval 0 ≠ 0 := by
    intro h
    rw [h, mul_zero] at ha
    exact zero_ne_one ha
  let Q := normalizedEquation R e m
  have hred : Q.map PowerSeries.constantCoeff = X ^ e * C (R.eval 0) - 1 :=
    normalizedEquation_constant R e m hm
  have hzero : PowerSeries.constantCoeff (Q.eval (PowerSeries.C a)) = 0 := by
    rw [constantCoeff_eval, PowerSeries.constantCoeff_C, hred]
    simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_one, mul_comm] using sub_eq_zero.mpr ha
  have hderiv : PowerSeries.constantCoeff (Q.derivative.eval (PowerSeries.C a)) ≠ 0 := by
    rw [constantCoeff_eval, PowerSeries.constantCoeff_C, ← Polynomial.derivative_map, hred]
    simp only [Polynomial.derivative_sub, Polynomial.derivative_one,
      Polynomial.derivative_mul, Polynomial.derivative_X_pow, Polynomial.derivative_C,
      mul_zero, add_zero, sub_zero, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr he) (pow_ne_zero _ ha0)) hR
  obtain ⟨β,hβ,hQ⟩ := exists_powerSeries_root Q a hzero hderiv
  refine ⟨β,hβ,?_⟩
  have h : β ^ e * (R.map PowerSeries.C).eval (PowerSeries.X ^ m * β) - 1 = 0 := by
    simpa [Q,normalizedEquation,Polynomial.eval_comp] using hQ
  exact sub_eq_zero.mp h

noncomputable def ramified_branch_equation {K : Type*} [Field K]
    (R : K[X]) (e m : ℕ) (β : PowerSeries K)
    (hβ : β ^ e * (R.map PowerSeries.C).eval (PowerSeries.X ^ m * β) = 1) :
    (PowerSeries.X ^ m * β) ^ e *
        (R.map PowerSeries.C).eval (PowerSeries.X ^ m * β) = PowerSeries.X ^ (m*e) := by
  rw [mul_pow, mul_assoc, hβ, mul_one, ← pow_mul]

noncomputable def local_factor_branch {K : Type*} [Field K] [CharZero K]
    (P R : K[X]) (q p : K) (e m : ℕ) (he : e ≠ 0) (hm : m ≠ 0)
    (hfactor : P.comp (X + C q) - C p = X ^ e * R)
    (a : K) (ha : a ^ e * R.eval 0 = 1) :
    ∃ β : PowerSeries K, PowerSeries.constantCoeff β = a ∧
      (P.map PowerSeries.C).eval (PowerSeries.X ^ m * β + PowerSeries.C q) =
        PowerSeries.C p + PowerSeries.X ^ (m*e) := by
  obtain ⟨β,hβ,hroot⟩ := exists_ramified_branch R e m he hm a ha
  refine ⟨β,hβ,?_⟩
  have h := congrArg (fun A : K[X] =>
    (A.map PowerSeries.C).eval (PowerSeries.X ^ m * β)) hfactor
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_comp, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_add] at h
  rw [ramified_branch_equation R e m β hroot] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

noncomputable def exists_local_branch {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (P R : K[X]) (q p : K) (e m : ℕ) (he : e ≠ 0) (hm : m ≠ 0)
    (hfactor : P.comp (X + C q) - C p = X ^ e * R) (hR : R.eval 0 ≠ 0) :
    ∃ a : K, ∃ β : PowerSeries K, PowerSeries.constantCoeff β = a ∧ a ≠ 0 ∧
      (P.map PowerSeries.C).eval (PowerSeries.X ^ m * β + PowerSeries.C q) =
        PowerSeries.C p + PowerSeries.X ^ (m*e) := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq ((R.eval 0)⁻¹) (Nat.pos_of_ne_zero he)
  have hprod : a^e * R.eval 0 = 1 := by rw [ha, inv_mul_cancel₀ hR]
  obtain ⟨β,hβ,hP⟩ := local_factor_branch P R q p e m he hm hfactor a hprod
  refine ⟨a,β,hβ,?_,hP⟩
  intro ha0
  rw [ha0,zero_pow he] at ha
  exact hR (inv_eq_zero.mp ha.symm)

noncomputable instance (priority := 2100) laurentBaseCoefficientAlgebra
    {R K : Type*} [Field R] [Field K] [Algebra R K] : Algebra R (LaurentSeries K) :=
  HahnSeries.instAlgebra

noncomputable instance (priority := 2000) laurentCoefficientAlgebra {K : Type*} [Field K] :
    Algebra K (LaurentSeries K) := HahnSeries.instAlgebra

instance powerSeries_laurent_tower {K : Type*} [Field K] :
    IsScalarTower K (PowerSeries K) (LaurentSeries K) :=
  IsScalarTower.of_algebraMap_eq (R := K) (S := PowerSeries K) (A := LaurentSeries K) fun x => by
    change HahnSeries.C x = ((PowerSeries.C x : PowerSeries K) : LaurentSeries K)
    exact (PowerSeries.coe_C x).symm

noncomputable def laurentRotate {K : Type*} [Field K] (u : Kˣ) :
    LaurentSeries K ≃ₐ[K] LaurentSeries K :=
  IsFractionRing.algEquivOfAlgEquiv (K := LaurentSeries K) (L := LaurentSeries K)
    (rescaleEquiv u)

noncomputable def laurentRotate_coe {K : Type*} [Field K] (u : Kˣ) (z : PowerSeries K) :
    laurentRotate u (algebraMap (PowerSeries K) (LaurentSeries K) z) =
      algebraMap (PowerSeries K) (LaurentSeries K) (PowerSeries.rescale (u : K) z) := by
  exact IsFractionRing.algEquivOfAlgEquiv_algebraMap
    (K := LaurentSeries K) (L := LaurentSeries K) (rescaleEquiv u) z

noncomputable def laurentRotate_X {K : Type*} [Field K] (u : Kˣ) :
    laurentRotate u
        (algebraMap (PowerSeries K) (LaurentSeries K) PowerSeries.X) =
      algebraMap K (LaurentSeries K) u *
        algebraMap (PowerSeries K) (LaurentSeries K) PowerSeries.X := by
  rw [laurentRotate_coe, PowerSeries.rescale_X, map_mul]
  change algebraMap (PowerSeries K) (LaurentSeries K) (algebraMap K (PowerSeries K) u) * _ = _
  rw [← IsScalarTower.algebraMap_apply K (PowerSeries K) (LaurentSeries K)]

noncomputable def laurentRotate_fixes_parameter {K : Type*} [Field K]
    (u : Kˣ) (N : ℕ) (hN : (u : K)^N = 1) (q : K) :
    laurentRotate u (algebraMap K (LaurentSeries K) q +
      (algebraMap (PowerSeries K) (LaurentSeries K) PowerSeries.X)^N) =
      algebraMap K (LaurentSeries K) q +
      (algebraMap (PowerSeries K) (LaurentSeries K) PowerSeries.X)^N := by
  rw [map_add, AlgEquiv.commutes, map_pow, laurentRotate_X, mul_pow,
    ← map_pow, hN, map_one, one_mul]

end PCFLocalBranches

namespace PCFLocalBranches
open Polynomial

noncomputable def rescale_eval_constant_polynomial {K : Type*} [Field K]
    (P : K[X]) (u : Kˣ) (z : PowerSeries K) :
    PowerSeries.rescale (u : K) ((P.map PowerSeries.C).eval z) =
      (P.map PowerSeries.C).eval (PowerSeries.rescale (u : K) z) := by
  have hc : (PowerSeries.rescale (u : K)).comp PowerSeries.C = PowerSeries.C := by
    apply RingHom.ext
    intro c
    exact (rescaleEquiv u).commutes c
  simpa only [Polynomial.eval_map, hc] using
    Polynomial.hom_eval₂ P PowerSeries.C (PowerSeries.rescale (u : K)) z

noncomputable def rotated_polynomial_root {K : Type*} [Field K]
    (P : K[X]) (u : Kˣ) (z : PowerSeries K) (p : K) (N : ℕ)
    (hu : (u : K) ^ N = 1)
    (hz : (P.map PowerSeries.C).eval z = PowerSeries.C p + PowerSeries.X ^ N) :
    (P.map PowerSeries.C).eval (PowerSeries.rescale (u : K) z) =
      PowerSeries.C p + PowerSeries.X ^ N := by
  rw [← rescale_eval_constant_polynomial, hz, map_add,
    show PowerSeries.rescale (u : K) (PowerSeries.C p) = PowerSeries.C p from
      (rescaleEquiv u).commutes p,
    map_pow, PowerSeries.rescale_X, mul_pow, ← map_pow, hu, map_one, one_mul]

noncomputable def branch_constant_and_coefficient {K : Type*} [Field K]
    (q : K) (m : ℕ) (hm : m ≠ 0) (β : PowerSeries K) :
    PowerSeries.constantCoeff (PowerSeries.X ^ m * β + PowerSeries.C q) = q ∧
      PowerSeries.coeff m (PowerSeries.X ^ m * β + PowerSeries.C q) =
        PowerSeries.constantCoeff β := by
  constructor
  · simp [map_add, map_mul, map_pow, zero_pow hm]
  · have h : PowerSeries.coeff m (PowerSeries.X ^ m * β) = PowerSeries.constantCoeff β := by
      simpa using (PowerSeries.coeff_X_pow_mul β m 0)
    simpa [map_add, PowerSeries.coeff_C, hm] using h

noncomputable def exists_local_root_with_leading_coefficient {K : Type*}
    [Field K] [CharZero K] [IsAlgClosed K]
    (P R : K[X]) (q p : K) (e m : ℕ) (he : e ≠ 0) (hm : m ≠ 0)
    (hfactor : P.comp (X + C q) - C p = X ^ e * R) (hR : R.eval 0 ≠ 0) :
    ∃ z : PowerSeries K, PowerSeries.constantCoeff z = q ∧
      PowerSeries.coeff m z ≠ 0 ∧
      (P.map PowerSeries.C).eval z = PowerSeries.C p + PowerSeries.X ^ (m * e) := by
  obtain ⟨a, β, hβ, ha, hP⟩ := exists_local_branch P R q p e m he hm hfactor hR
  refine ⟨PowerSeries.X ^ m * β + PowerSeries.C q, ?_, ?_, hP⟩
  · exact (branch_constant_and_coefficient q m hm β).1
  · simpa [(branch_constant_and_coefficient q m hm β).2, hβ] using ha

noncomputable def injective_local_rotations {K : Type*} [Field K]
    (z : PowerSeries K) (e m : ℕ) (he : e ≠ 0) (hm : m ≠ 0)
    (hz : PowerSeries.coeff m z ≠ 0) (u : Kˣ)
    (hu : IsPrimitiveRoot (u : K) (m * e)) :
    Function.Injective (fun i : Fin e => PowerSeries.rescale (↑(u ^ i.val) : K) z) := by
  have hshort : IsPrimitiveRoot ((u : K) ^ m) e :=
    IsPrimitiveRoot.pow (Nat.mul_pos (Nat.pos_of_ne_zero hm) (Nat.pos_of_ne_zero he)) hu rfl
  intro i j hij
  have hc := congrArg (PowerSeries.coeff m) hij
  simp only [PowerSeries.coeff_rescale, Units.val_pow_eq_pow_val] at hc
  have heq := mul_right_cancel₀ hz hc
  apply Fin.ext
  apply hshort.pow_inj i.isLt j.isLt
  simpa only [← pow_mul, Nat.mul_comm] using heq

end PCFLocalBranches

namespace PCFLocalBranches
open Polynomial

noncomputable def powerSeries_X_transcendental {K : Type*} [Field K] :
    Transcendental K (PowerSeries.X : PowerSeries K) := by
  apply transcendental_iff_injective.mpr
  intro P Q h
  apply Polynomial.coe_injective K
  simpa only [Polynomial.aeval_def, PowerSeries.algebraMap_eq,
    Polynomial.eval₂_C_X_eq_coe] using h

noncomputable def powerSeries_parameter_transcendental {K : Type*} [Field K]
    (q : K) (N : ℕ) (hN : N ≠ 0) :
    Transcendental K (PowerSeries.C q + PowerSeries.X ^ N) := by
  have h := (powerSeries_X_transcendental (K := K)).aeval (X ^ N + C q)
    (by simpa using hN)
    (by rw [Polynomial.leadingCoeff_X_pow_add_C (Nat.pos_of_ne_zero hN)]; exact one_mem _)
  simpa [Polynomial.aeval_def, add_comm] using h

noncomputable def localParameter {K : Type*} [Field K] (q : K) (N : ℕ) : LaurentSeries K :=
  algebraMap (PowerSeries K) (LaurentSeries K) (PowerSeries.C q + PowerSeries.X ^ N)

noncomputable def localParameter_transcendental {K : Type*} [Field K]
    (q : K) (N : ℕ) (hN : N ≠ 0) : Transcendental K (localParameter q N) := by
  exact (transcendental_algebraMap_iff (IsFractionRing.injective (PowerSeries K)
    (LaurentSeries K))).mpr (powerSeries_parameter_transcendental q N hN)

noncomputable def rotation_fixes_localParameter {K : Type*} [Field K]
    (q : K) (N : ℕ) (u : Kˣ) (hu : (u : K) ^ N = 1) :
    laurentRotate u (localParameter q N) = localParameter q N := by
  have hc : algebraMap (PowerSeries K) (LaurentSeries K) (PowerSeries.C q) =
      algebraMap K (LaurentSeries K) q := by
    change algebraMap (PowerSeries K) (LaurentSeries K)
      (algebraMap K (PowerSeries K) q) = _
    exact (IsScalarTower.algebraMap_apply K (PowerSeries K) (LaurentSeries K) q).symm
  simpa only [localParameter, map_add, map_pow, hc] using
    laurentRotate_fixes_parameter u N hu q

end PCFLocalBranches

namespace PCFLocalBranches
open Polynomial
open scoped BigOperators
open scoped Classical

noncomputable def constantCoeff_rescale_eq {K : Type*} [Field K] (u : K) (z : PowerSeries K) :
    PowerSeries.constantCoeff (PowerSeries.rescale u z) = PowerSeries.constantCoeff z := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]
  simp

noncomputable def powerSeries_to_laurent_eval {K : Type*} [Field K]
    (P : K[X]) (z : PowerSeries K) :
    algebraMap (PowerSeries K) (LaurentSeries K) ((P.map PowerSeries.C).eval z) =
      (P.map (algebraMap K (LaurentSeries K))).eval
        (algebraMap (PowerSeries K) (LaurentSeries K) z) := by
  have hc : (algebraMap (PowerSeries K) (LaurentSeries K)).comp PowerSeries.C =
      algebraMap K (LaurentSeries K) := by
    apply RingHom.ext
    intro c
    exact (IsScalarTower.algebraMap_apply K (PowerSeries K) (LaurentSeries K) c).symm
  rw [Polynomial.eval_map, Polynomial.hom_eval₂, hc, Polynomial.eval_map]

noncomputable def local_factor_of_rootMultiplicity {K : Type*} [Field K]
    (P : K[X]) (p q : K) (hP : P - C p ≠ 0) :
    ∃ R : K[X],
      P.comp (X + C q) - C p = X ^ ((P - C p).rootMultiplicity q) * R ∧ R.eval 0 ≠ 0 := by
  let Q := P - C p
  let e := Q.rootMultiplicity q
  let R := (Q /ₘ (X - C q) ^ e).comp (X + C q)
  refine ⟨R, ?_, ?_⟩
  · have h := congrArg (fun A : K[X] => A.comp (X + C q))
      (Polynomial.pow_mul_divByMonic_rootMultiplicity_eq Q q)
    simpa [Q, e, R, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.sub_comp] using h.symm
  · simpa [R, Polynomial.eval_comp] using
      (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero q hP)

noncomputable def sum_rootMultiplicities {K : Type*} [Field K] [IsAlgClosed K]
    (P : K[X]) : ∑ q : P.roots.toFinset, P.rootMultiplicity (q : K) = P.natDegree := by
  classical
  rw [Finset.sum_coe_sort_eq_attach,
    Finset.sum_attach P.roots.toFinset (fun q : K => P.rootMultiplicity q)]
  simp_rw [← Polynomial.count_roots]
  rw [Multiset.toFinset_sum_count_eq, ← (IsAlgClosed.splits P).natDegree_eq_card_roots]

noncomputable def localOrbitRoot {K : Type*} [Field K]
    {I : Type*} (z : I → PowerSeries K) (e : I → ℕ) (u : Kˣ)
    (a : Σ i, Fin (e i)) : PowerSeries K :=
  PowerSeries.rescale (↑(u ^ a.2.val) : K) (z a.1)

noncomputable def localOrbitRoot_injective {K : Type*} [Field K]
    {I : Type*} (z : I → PowerSeries K) (e m : I → ℕ) (N : ℕ)
    (center : I → K) (hc : Function.Injective center)
    (he : ∀ i, e i ≠ 0) (hm : ∀ i, m i ≠ 0) (hmul : ∀ i, m i * e i = N)
    (hz : ∀ i, PowerSeries.constantCoeff (z i) = center i)
    (hlead : ∀ i, PowerSeries.coeff (m i) (z i) ≠ 0)
    (u : Kˣ) (hu : IsPrimitiveRoot (u : K) N) :
    Function.Injective (localOrbitRoot z e u) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hconst := congrArg PowerSeries.constantCoeff h
  simp only [localOrbitRoot, constantCoeff_rescale_eq, hz] at hconst
  have hij : i = j := hc hconst
  subst j
  have hprim : IsPrimitiveRoot (u : K) (m i * e i) := by rw [hmul]; exact hu
  have hab : a = b := injective_local_rotations (z i) (e i) (m i)
    (he i) (hm i) (hlead i) u hprim h
  subst b
  rfl

noncomputable def localOrbitRoot_eval {K : Type*} [Field K]
    {I : Type*} (P : K[X]) (p : K) (z : I → PowerSeries K) (e : I → ℕ)
    (N : ℕ) (hz : ∀ i, (P.map PowerSeries.C).eval (z i) =
      PowerSeries.C p + PowerSeries.X ^ N)
    (u : Kˣ) (hu : (u : K) ^ N = 1) (a : Σ i, Fin (e i)) :
    (P.map PowerSeries.C).eval (localOrbitRoot z e u a) =
      PowerSeries.C p + PowerSeries.X ^ N := by
  apply rotated_polynomial_root P (u ^ a.2.val) (z a.1) p N ?_ (hz a.1)
  change ((u : K) ^ a.2.val) ^ N = 1
  calc
    _ = ((u : K) ^ N) ^ a.2.val := by simp only [← pow_mul, Nat.mul_comm]
    _ = 1 := by rw [hu, one_pow]

noncomputable def splitting_from_complete_local_branches {K : Type*} [Field K]
    {I : Type*} [Fintype I] (P : K[X]) (hP : P.natDegree ≠ 0) (p : K)
    (z : I → PowerSeries K) (e m : I → ℕ) (N : ℕ)
    (center : I → K) (hc : Function.Injective center)
    (he : ∀ i, e i ≠ 0) (hm : ∀ i, m i ≠ 0) (hmul : ∀ i, m i * e i = N)
    (hz : ∀ i, PowerSeries.constantCoeff (z i) = center i)
    (hlead : ∀ i, PowerSeries.coeff (m i) (z i) ≠ 0)
    (hroot : ∀ i, (P.map PowerSeries.C).eval (z i) =
      PowerSeries.C p + PowerSeries.X ^ N)
    (hsum : ∑ i, e i = P.natDegree)
    (u : Kˣ) (hu : IsPrimitiveRoot (u : K) N) :
    (P.map (algebraMap K (LaurentSeries K)) - C (localParameter p N)).Splits := by
  classical
  let f : (LaurentSeries K)[X] :=
    P.map (algebraMap K (LaurentSeries K)) - C (localParameter p N)
  let root : (Σ i, Fin (e i)) → LaurentSeries K := fun a =>
    algebraMap (PowerSeries K) (LaurentSeries K) (localOrbitRoot z e u a)
  have hinj : Function.Injective root :=
    (IsFractionRing.injective (PowerSeries K) (LaurentSeries K)).comp
      (localOrbitRoot_injective z e m N center hc he hm hmul hz hlead u hu)
  have hdeg : f.natDegree = P.natDegree := by simp [f]
  have hf : f ≠ 0 := by
    intro h
    apply hP
    rw [← hdeg, h]
    rfl
  have hroot' (a : Σ i, Fin (e i)) : f.eval (root a) = 0 := by
    have h := congrArg (algebraMap (PowerSeries K) (LaurentSeries K))
      (localOrbitRoot_eval P p z e N hroot u hu.pow_eq_one a)
    rw [powerSeries_to_laurent_eval] at h
    simpa only [f, root, localParameter, Polynomial.eval_sub, Polynomial.eval_C] using
      (sub_eq_zero.mpr h)
  let S : Finset (LaurentSeries K) := Finset.univ.image root
  have hcard : S.card = P.natDegree := by
    dsimp [S]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ,
      Fintype.card_sigma]
    simpa using hsum
  have hroots : f.roots = S.val :=
    Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero
      (by
        intro x hx
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
        exact hroot' a)
      (by rw [hdeg, hcard]) hf
  apply Polynomial.splits_iff_card_roots.mpr
  rw [hroots]
  change S.card = f.natDegree
  exact hcard.trans hdeg.symm

noncomputable def ramified_parameter_splits_of_multiplicities_dvd {K : Type*}
    [Field K] [CharZero K] [IsAlgClosed K]
    (P : K[X]) (hP : P.natDegree ≠ 0) (p : K) (N : ℕ) (hN : N ≠ 0)
    (hdiv : ∀ q : (P - C p).roots.toFinset, (P - C p).rootMultiplicity (q : K) ∣ N) :
    (P.map (algebraMap K (LaurentSeries K)) - C (localParameter p N)).Splits := by
  classical
  let Q := P - C p
  have hQ : Q ≠ 0 := by
    intro h
    apply hP
    calc
      P.natDegree = Q.natDegree := by simp [Q]
      _ = 0 := by rw [h]; rfl
  let S : Finset K := Q.roots.toFinset
  let e : S → ℕ := fun i => Q.rootMultiplicity (i : K)
  have hepos (i : S) : 0 < e i := by
    apply (Polynomial.rootMultiplicity_pos hQ).mpr
    exact (Q.mem_roots hQ).mp (Multiset.mem_toFinset.mp i.property)
  let m : S → ℕ := fun i => N / e i
  have hm (i : S) : m i ≠ 0 :=
    Nat.ne_of_gt (Nat.div_pos
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (hdiv i)) (hepos i))
  have hmul (i : S) : m i * e i = N := Nat.div_mul_cancel (hdiv i)
  letI : NeZero N := ⟨hN⟩
  letI : NeZero (N : K) := ⟨Nat.cast_ne_zero.mpr hN⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K N
  let u : Kˣ := (hζ.isUnit hN).unit
  have hu : IsPrimitiveRoot (u : K) N := by simpa only [u, IsUnit.unit_spec] using hζ
  have hfactor (i : S) := local_factor_of_rootMultiplicity P p i hQ
  choose R hfactor hR using hfactor
  have hlocal (i : S) := exists_local_root_with_leading_coefficient P (R i) i p
    (e i) (m i) (Nat.ne_of_gt (hepos i)) (hm i) (hfactor i) (hR i)
  choose z hz hlead hroot using hlocal
  have hroot' (i : S) : (P.map PowerSeries.C).eval (z i) =
      PowerSeries.C p + PowerSeries.X ^ N := by
    simpa only [hmul i] using hroot i
  have hsum : ∑ i : S, e i = P.natDegree := by
    simpa [e, S, Q] using sum_rootMultiplicities Q
  exact splitting_from_complete_local_branches P hP p z e m N
    (fun i : S => (i : K)) Subtype.val_injective
    (fun i => Nat.ne_of_gt (hepos i)) hm hmul hz hlead hroot' hsum u hu

end PCFLocalBranches

namespace PCFLocalBranches
open Polynomial

noncomputable def ambientRootGaloisElement {F L : Type*} [Field F] [Field L]
    [Algebra F L] (f : F[X]) (hsplit : (f.map (algebraMap F L)).Splits)
    (σ : L ≃ₐ[F] L) : f.Gal := by
  letI : Fact ((f.map (algebraMap F L)).Splits) := ⟨hsplit⟩
  exact Polynomial.Gal.restrict f L σ

end PCFLocalBranches

namespace PCFLocalBranches
open Polynomial

noncomputable def rationalParameterEmbedding {R L : Type*} [Field R] [Field L] [Algebra R L]
    (t : L) (ht : Transcendental R t) : RatFunc R →ₐ[R] L :=
  RatFunc.liftAlgHom (Polynomial.aeval t)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (transcendental_iff_injective.mp ht))

noncomputable def rationalParameterEmbedding_polynomial {R L : Type*} [Field R] [Field L] [Algebra R L]
    (t : L) (ht : Transcendental R t) (P : R[X]) :
    rationalParameterEmbedding t ht (algebraMap R[X] (RatFunc R) P) =
      P.eval₂ (algebraMap R L) t := by
  unfold rationalParameterEmbedding
  simpa [Polynomial.aeval_def] using
    (RatFunc.liftAlgHom_apply_div' (Polynomial.aeval t)
      (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
        (transcendental_iff_injective.mp ht)) P 1)

noncomputable def rationalParameterEmbedding_fixed {R L : Type*} [Field R] [Field L] [Algebra R L]
    (t : L) (ht : Transcendental R t) (σ : L ≃ₐ[R] L) (hσ : σ t = t) (r : RatFunc R) :
    σ (rationalParameterEmbedding t ht r) = rationalParameterEmbedding t ht r := by
  have hpoly (P : R[X]) : σ (rationalParameterEmbedding t ht
      (algebraMap R[X] (RatFunc R) P)) =
      rationalParameterEmbedding t ht (algebraMap R[X] (RatFunc R) P) := by
    simp only [rationalParameterEmbedding_polynomial]
    simpa only [Polynomial.aeval_def, hσ] using
      (Polynomial.aeval_algHom_apply σ t P).symm
  induction r using RatFunc.induction_on with
  | f P Q hQ => simp only [map_div₀, hpoly]

noncomputable def genericFiber {R : Type*} [Field R] (P : R[X]) : (RatFunc R)[X] :=
  P.map (algebraMap R (RatFunc R)) - C (algebraMap R[X] (RatFunc R) X)

noncomputable def genericFiber_map {R L : Type*} [Field R] [Field L] [Algebra R L]
    (P : R[X]) (t : L) (ht : Transcendental R t) :
    (genericFiber P).map (rationalParameterEmbedding t ht).toRingHom =
      P.map (algebraMap R L) - C t := by
  have hc : (rationalParameterEmbedding t ht).toRingHom.comp (algebraMap R (RatFunc R)) =
      algebraMap R L := by
    ext c
    exact (rationalParameterEmbedding t ht).commutes c
  rw [genericFiber, Polynomial.map_sub, Polynomial.map_map, hc, Polynomial.map_C]
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    rationalParameterEmbedding_polynomial]
  simp

section OriginalBase
variable {R K : Type*} [Field R] [Field K] [instBase : Algebra R K]
include instBase

local instance originalLaurentTower : IsScalarTower R K (LaurentSeries K) :=
  IsScalarTower.of_algebraMap_eq (R := R) (S := K) (A := LaurentSeries K) fun _ => rfl

noncomputable def localParameter_transcendental_original_base
    (p : K) (N : ℕ) (hN : N ≠ 0) : Transcendental R (localParameter p N) :=
  (localParameter_transcendental p N hN).of_tower_top R

noncomputable def originalParameterEmbedding (p : K) (N : ℕ) (hN : N ≠ 0) :
    RatFunc R →ₐ[R] LaurentSeries K :=
  rationalParameterEmbedding (localParameter p N)
    (localParameter_transcendental_original_base (R := R) p N hN)

noncomputable def originalParameterRotation
    (p : K) (N : ℕ) (hN : N ≠ 0) (u : Kˣ) (hu : (u : K) ^ N = 1) :
    letI : Algebra (RatFunc R) (LaurentSeries K) :=
      (originalParameterEmbedding (R := R) p N hN).toRingHom.toAlgebra
    LaurentSeries K ≃ₐ[RatFunc R] LaurentSeries K := by
  letI : Algebra (RatFunc R) (LaurentSeries K) :=
    (originalParameterEmbedding (R := R) p N hN).toRingHom.toAlgebra
  exact
    { (laurentRotate u).toRingEquiv with
      commutes' := fun r => rationalParameterEmbedding_fixed (localParameter p N)
        (localParameter_transcendental_original_base (R := R) p N hN)
        ((laurentRotate u).restrictScalars R) (rotation_fixes_localParameter p N u hu) r }

noncomputable def original_genericFiber_splits (P : R[X]) (p : K) (N : ℕ) (hN : N ≠ 0)
    (hsplit : ((P.map (algebraMap R K)).map (algebraMap K (LaurentSeries K)) -
      C (localParameter p N)).Splits) :
    letI : Algebra (RatFunc R) (LaurentSeries K) :=
      (originalParameterEmbedding (R := R) p N hN).toRingHom.toAlgebra
    ((genericFiber P).map (algebraMap (RatFunc R) (LaurentSeries K))).Splits := by
  letI : Algebra (RatFunc R) (LaurentSeries K) :=
    (originalParameterEmbedding (R := R) p N hN).toRingHom.toAlgebra
  change ((genericFiber P).map (originalParameterEmbedding (R := R) p N hN).toRingHom).Splits
  rw [originalParameterEmbedding, genericFiber_map]
  simpa only [Polynomial.map_map, ← IsScalarTower.algebraMap_eq R K (LaurentSeries K)] using hsplit

end OriginalBase
end PCFLocalBranches

namespace PCFLocalBranches

noncomputable def laurentRotate_one_apply {K : Type*} [Field K] (z : LaurentSeries K) :
    laurentRotate (1 : Kˣ) z = z := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (PowerSeries K) z
  simp only [map_div₀, laurentRotate_coe, Units.val_one, PowerSeries.rescale_one,
    RingHom.id_apply]

noncomputable def laurentRotate_mul_apply {K : Type*} [Field K]
    (u v : Kˣ) (z : LaurentSeries K) :
    laurentRotate (u * v) z = laurentRotate u (laurentRotate v z) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (PowerSeries K) z
  simp only [map_div₀, laurentRotate_coe, PowerSeries.rescale_rescale, Units.val_mul]
  rw [mul_comm (u : K) (v : K)]

end PCFLocalBranches

namespace PCFLocalBranches
open Polynomial

noncomputable def ambientRootGaloisElement_pow_smul {F L : Type*} [Field F] [Field L]
    [Algebra F L] (f : F[X]) (hsplit : (f.map (algebraMap F L)).Splits)
    (σ : L ≃ₐ[F] L) (i : ℕ) :
    letI : Fact ((f.map (algebraMap F L)).Splits) := ⟨hsplit⟩
    ∀ x : f.rootSet L,
      ((ambientRootGaloisElement f hsplit σ ^ i • x : f.rootSet L) : L) = (σ ^ i) x := by
  letI : Fact ((f.map (algebraMap F L)).Splits) := ⟨hsplit⟩
  intro x
  change (((Polynomial.Gal.restrict f L σ) ^ i • x : f.rootSet L) : L) = (σ ^ i) x
  rw [← map_pow]
  exact Polynomial.Gal.restrict_smul (σ ^ i) x

noncomputable def injective_restricted_root_orbit {F L : Type*} [Field F] [Field L]
    [Algebra F L] (f : F[X]) (hsplit : (f.map (algebraMap F L)).Splits)
    (σ : L ≃ₐ[F] L) (d : ℕ) :
    letI : Fact ((f.map (algebraMap F L)).Splits) := ⟨hsplit⟩
    ∀ x : f.rootSet L,
      Function.Injective (fun i : Fin d => (σ ^ i.val) (x : L)) →
      Function.Injective (fun i : Fin d => ambientRootGaloisElement f hsplit σ ^ i.val • x) := by
  letI : Fact ((f.map (algebraMap F L)).Splits) := ⟨hsplit⟩
  intro x hinj i j hij
  apply hinj
  have h := congrArg (fun y : f.rootSet L => (y : L)) hij
  simpa only [ambientRootGaloisElement_pow_smul] using h

noncomputable def rationalParameterRotation {R L : Type*} [Field R] [Field L] [Algebra R L]
    (t : L) (ht : Transcendental R t) (σ : L ≃ₐ[R] L) (hσ : σ t = t) :
    letI : Algebra (RatFunc R) L := (rationalParameterEmbedding t ht).toRingHom.toAlgebra
    L ≃ₐ[RatFunc R] L := by
  letI : Algebra (RatFunc R) L := (rationalParameterEmbedding t ht).toRingHom.toAlgebra
  exact { σ.toRingEquiv with commutes' := rationalParameterEmbedding_fixed t ht σ hσ }

end PCFLocalBranches

namespace PCFRamification
open Polynomial

noncomputable def rootMultiplicity_of_power_factor {K : Type*} [Field K]
    (P R : K[X]) (x : K) (e : ℕ)
    (hfactor : P = (X - C x) ^ e * R) (hR : R.eval x ≠ 0) : P.rootMultiplicity x = e := by
  have hR0 : R ≠ 0 := by intro h; rw [h, Polynomial.eval_zero] at hR; exact hR rfl
  rw [hfactor, mul_comm ((X - C x) ^ e) R,
    Polynomial.rootMultiplicity_mul_X_sub_C_pow hR0,
    Polynomial.rootMultiplicity_eq_zero hR, zero_add]

noncomputable def rootMultiplicity_comp_sub_C {K : Type*} [Field K]
    (P Q : K[X]) (p x : K)
    (hP : P - C p ≠ 0) (hQ : Q - C (Q.eval x) ≠ 0) :
    (P.comp Q - C p).rootMultiplicity x =
      (P - C p).rootMultiplicity (Q.eval x) *
        (Q - C (Q.eval x)).rootMultiplicity x := by
  let q := Q.eval x
  let e := (P - C p).rootMultiplicity q
  let r := (Q - C q).rootMultiplicity x
  let R := (P - C p) /ₘ (X - C q) ^ e
  let S := (Q - C q) /ₘ (X - C x) ^ r
  have hPF : (X - C q) ^ e * R = P - C p :=
    Polynomial.pow_mul_divByMonic_rootMultiplicity_eq (P - C p) q
  have hQF : (X - C x) ^ r * S = Q - C q :=
    Polynomial.pow_mul_divByMonic_rootMultiplicity_eq (Q - C q) x
  have hR : R.eval q ≠ 0 := Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero q hP
  have hS : S.eval x ≠ 0 := Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero x hQ
  have hfactor : P.comp Q - C p = (X - C x) ^ (r * e) * (S ^ e * R.comp Q) := by
    calc
      P.comp Q - C p = (P - C p).comp Q := by simp
      _ = ((X - C q) ^ e * R).comp Q := by rw [hPF]
      _ = (Q - C q) ^ e * R.comp Q := by simp
      _ = ((X - C x) ^ r * S) ^ e * R.comp Q := by rw [hQF]
      _ = (X - C x) ^ (r * e) * (S ^ e * R.comp Q) := by
        rw [mul_pow, ← pow_mul, mul_assoc]
  have hco : (S ^ e * R.comp Q).eval x ≠ 0 := by
    simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_comp] using
      mul_ne_zero (pow_ne_zero e hS) hR
  simpa only [r, e, q, Nat.mul_comm] using
    rootMultiplicity_of_power_factor (P.comp Q - C p) (S ^ e * R.comp Q) x (r * e) hfactor hco

noncomputable def iteratePolynomial {K : Type*} [Field K] (f : K[X]) : ℕ → K[X]
  | 0 => X
  | n + 1 => (iteratePolynomial f n).comp f

noncomputable def eval_iteratePolynomial {K : Type*} [Field K] (f : K[X]) (n : ℕ) (x : K) :
    (iteratePolynomial f n).eval x = (fun y => f.eval y)^[n] x := by
  induction n generalizing x with
  | zero => simp [iteratePolynomial]
  | succ n ih =>
    rw [iteratePolynomial, Polynomial.eval_comp, ih, Function.iterate_succ_apply]

noncomputable def natDegree_iteratePolynomial {K : Type*} [Field K] (f : K[X]) (n : ℕ) :
    (iteratePolynomial f n).natDegree = f.natDegree ^ n := by
  induction n with
  | zero => simp [iteratePolynomial]
  | succ n ih => rw [iteratePolynomial, Polynomial.natDegree_comp, ih, pow_succ]

end PCFRamification

namespace PCFTree
abbrev Word (n : ℕ) := Fin n → Fin 3
abbrev Levels (n : ℕ) := ∀ d : Fin (n + 1), Equiv.Perm (Word d.val)

def Coherent {n : ℕ} (g : Levels n) : Prop :=
  ∀ (d : Fin n) (w : Word (d.val + 1)),
    Fin.init (g d.succ w) = g d.castSucc (Fin.init w)

def coherentSubgroup (n : ℕ) : Subgroup (Levels n) where
  carrier := Coherent
  one_mem' := by intro d w; rfl
  mul_mem' := by
    intro g h hg hh d w
    change Fin.init (g d.succ (h d.succ w)) =
      g d.castSucc (h d.castSucc (Fin.init w))
    rw [hg d, hh d]
  inv_mem' := by
    intro g hg d w
    apply (g d.castSucc).injective
    have h := hg d ((g d.succ).symm w)
    simpa using h.symm

abbrev Aut (n : ℕ) := coherentSubgroup n

noncomputable instance (n : ℕ) : Fintype (Aut n) := Fintype.ofFinite _

instance : Subsingleton (Aut 0) where
  allEq g h := by
    apply Subtype.ext
    funext d
    have hd : d = 0 := Fin.ext (by omega)
    subst d
    apply Equiv.ext
    intro w
    funext i
    exact Fin.elim0 i

def atLevel {n : ℕ} (g : Aut n) (d : ℕ) (hd : d ≤ n) : Equiv.Perm (Word d) :=
  g.val ⟨d, Nat.lt_succ_of_le hd⟩

@[simp] lemma atLevel_one (n d : ℕ) (hd : d ≤ n) : atLevel (1 : Aut n) d hd = 1 := rfl
@[simp] lemma atLevel_mul {n : ℕ} (g h : Aut n) (d : ℕ) (hd : d ≤ n) :
    atLevel (g * h) d hd = atLevel g d hd * atLevel h d hd := rfl

noncomputable def init_atLevel {n d : ℕ} (g : Aut n) (hd : d + 1 ≤ n) (w : Word (d + 1)) :
    Fin.init (atLevel g (d + 1) hd w) =
      atLevel g d (by omega) (Fin.init w) :=
  g.property ⟨d, by omega⟩ w

def parent (n : ℕ) : Aut (n + 1) →* Aut n where
  toFun g := ⟨fun d => g.val d.castSucc, by
    intro d w
    exact g.property d.castSucc w⟩
  map_one' := by apply Subtype.ext; rfl
  map_mul' g h := by apply Subtype.ext; rfl

noncomputable def word_ext {d : ℕ} {w z : Word (d + 1)}
    (hinit : Fin.init w = Fin.init z) (hlast : w (Fin.last d) = z (Fin.last d)) : w = z := by
  apply (Fin.snocEquiv (fun _ : Fin (d + 1) => Fin 3)).symm.injective
  exact Prod.ext hlast hinit

def localValue {n d : ℕ} (g : Aut n) (hd : d + 1 ≤ n) (v : Word d) (i : Fin 3) : Fin 3 :=
  atLevel g (d + 1) hd (Fin.snoc v i) (Fin.last d)

noncomputable def localValue_injective {n d : ℕ} (g : Aut n) (hd : d + 1 ≤ n) (v : Word d) :
    Function.Injective (localValue g hd v) := by
  intro i j hij
  have hwords : atLevel g (d + 1) hd (Fin.snoc v i) =
      atLevel g (d + 1) hd (Fin.snoc v j) := by
    apply word_ext
    · rw [init_atLevel, init_atLevel]
      simp
    · exact hij
  have h := congrArg (fun w : Word (d + 1) => w (Fin.last d))
    ((atLevel g (d + 1) hd).injective hwords)
  simpa using h

noncomputable def localPerm {n d : ℕ} (g : Aut n) (hd : d + 1 ≤ n) (v : Word d) :
    Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (localValue g hd v)
    ⟨localValue_injective g hd v, Finite.surjective_of_injective (localValue_injective g hd v)⟩

noncomputable def action_on_snoc {n d : ℕ} (g : Aut n) (hd : d + 1 ≤ n) (v : Word d) (i : Fin 3) :
    atLevel g (d + 1) hd (Fin.snoc v i) =
      Fin.snoc (atLevel g d (by omega) v) (localPerm g hd v i) := by
  apply word_ext
  · rw [init_atLevel]
    simp
  · simp only [Fin.snoc_last]
    rfl

noncomputable def localPerm_mul {n d : ℕ} (g h : Aut n) (hd : d + 1 ≤ n) (v : Word d) :
    localPerm (g * h) hd v =
      localPerm g hd (atLevel h d (by omega) v) * localPerm h hd v := by
  apply Equiv.ext
  intro i
  change (atLevel g (d + 1) hd (atLevel h (d + 1) hd (Fin.snoc v i))) (Fin.last d) = _
  rw [action_on_snoc, action_on_snoc]
  simp

def skewEquiv {n : ℕ} (g : Equiv.Perm (Word n)) (π : Word n → Equiv.Perm (Fin 3)) :
    Equiv.Perm (Fin 3 × Word n) where
  toFun x := (π x.2 x.1, g x.2)
  invFun x := ((π (g.symm x.2)).symm x.1, g.symm x.2)
  left_inv x := by simp
  right_inv x := by simp

def fiberPerm {n : ℕ} (g : Equiv.Perm (Word n)) (π : Word n → Equiv.Perm (Fin 3)) :
    Equiv.Perm (Word (n + 1)) :=
  (Fin.snocEquiv (fun _ : Fin (n + 1) => Fin 3)).symm.trans
    ((skewEquiv g π).trans (Fin.snocEquiv (fun _ : Fin (n + 1) => Fin 3)))

@[simp] theorem fiberPerm_snoc {n : ℕ} (g : Equiv.Perm (Word n))
    (π : Word n → Equiv.Perm (Fin 3)) (v : Word n) (i : Fin 3) :
    fiberPerm g π (Fin.snoc v i) = Fin.snoc (g v) (π v i) := by
  simp [fiberPerm, skewEquiv, Fin.snocEquiv]

noncomputable def init_fiberPerm {n : ℕ} (g : Equiv.Perm (Word n))
    (π : Word n → Equiv.Perm (Fin 3)) (w : Word (n + 1)) :
    Fin.init (fiberPerm g π w) = g (Fin.init w) := by
  induction w using Fin.snocCases with
  | snoc v i => simp

def extend {n : ℕ} (g : Aut n) (π : Word n → Equiv.Perm (Fin 3)) : Aut (n + 1) :=
  ⟨Fin.snoc (α := fun d : Fin (n + 2) => Equiv.Perm (Word d.val))
      g.val (fiberPerm (atLevel g n le_rfl) π), by
    intro d
    refine Fin.lastCases ?_ (fun j => ?_) d
    · intro w
      have htop : Fin.snoc (α := fun d : Fin (n + 2) => Equiv.Perm (Word d.val))
          g.val (fiberPerm (atLevel g n le_rfl) π) (Fin.last n).succ =
          fiberPerm (atLevel g n le_rfl) π :=
        Fin.snoc_last (α := fun d : Fin (n + 2) => Equiv.Perm (Word d.val))
          (fiberPerm (atLevel g n le_rfl) π) g.val
      rw [htop, Fin.snoc_castSucc]
      exact init_fiberPerm (atLevel g n le_rfl) π w
    · intro w
      have hmid : Fin.snoc (α := fun d : Fin (n + 2) => Equiv.Perm (Word d.val))
          g.val (fiberPerm (atLevel g n le_rfl) π) j.castSucc.succ = g.val j.succ :=
        Fin.snoc_castSucc (α := fun d : Fin (n + 2) => Equiv.Perm (Word d.val))
          (fiberPerm (atLevel g n le_rfl) π) g.val j.succ
      rw [hmid, Fin.snoc_castSucc]
      exact g.property j w⟩

@[simp] theorem extend_old {n : ℕ} (g : Aut n) (π : Word n → Equiv.Perm (Fin 3))
    (d : Fin (n + 1)) : (extend g π).val d.castSucc = g.val d := by
  exact Fin.snoc_castSucc (α := fun d : Fin (n + 2) => Equiv.Perm (Word d.val))
    (fiberPerm (atLevel g n le_rfl) π) g.val d

@[simp] theorem extend_last {n : ℕ} (g : Aut n) (π : Word n → Equiv.Perm (Fin 3)) :
    (extend g π).val (Fin.last (n + 1)) = fiberPerm (atLevel g n le_rfl) π := by
  exact Fin.snoc_last (α := fun d : Fin (n + 2) => Equiv.Perm (Word d.val))
    (fiberPerm (atLevel g n le_rfl) π) g.val

@[simp] theorem parent_extend {n : ℕ} (g : Aut n) (π : Word n → Equiv.Perm (Fin 3)) :
    parent n (extend g π) = g := by
  apply Subtype.ext
  funext d
  exact extend_old g π d

noncomputable def atLevel_extend_old {n : ℕ} (g : Aut n) (π : Word n → Equiv.Perm (Fin 3))
    (d : ℕ) (hd : d ≤ n) : atLevel (extend g π) d (by omega) = atLevel g d hd := by
  exact extend_old g π ⟨d, Nat.lt_succ_of_le hd⟩

noncomputable def localPerm_extend_last {n : ℕ} (g : Aut n) (π : Word n → Equiv.Perm (Fin 3))
    (v : Word n) : localPerm (extend g π) (d := n) le_rfl v = π v := by
  apply Equiv.ext
  intro i
  change atLevel (extend g π) (n + 1) le_rfl (Fin.snoc v i) (Fin.last n) = π v i
  have htop : atLevel (extend g π) (n + 1) le_rfl = fiberPerm (atLevel g n le_rfl) π :=
    extend_last g π
  rw [htop]
  simp

noncomputable def localPerm_extend_old {n d : ℕ} (g : Aut n)
    (π : Word n → Equiv.Perm (Fin 3)) (hd : d + 1 ≤ n) (v : Word d) :
    localPerm (extend g π) (by omega) v = localPerm g hd v := by
  apply Equiv.ext
  intro i
  change atLevel (extend g π) (d + 1) _ (Fin.snoc v i) (Fin.last d) = _
  rw [atLevel_extend_old g π (d + 1) hd]
  rfl

noncomputable def parent_localPerm {n d : ℕ} (g : Aut (n + 1)) (hd : d + 1 ≤ n) (v : Word d) :
    localPerm (parent n g) hd v = localPerm g (by omega) v := by
  apply Equiv.ext
  intro i
  rfl

noncomputable def reconstruct {n : ℕ} (g : Aut (n + 1)) :
    extend (parent n g) (fun v => localPerm g (d := n) le_rfl v) = g := by
  apply Subtype.ext
  funext d
  refine Fin.lastCases ?_ (fun j => ?_) d
  · rw [extend_last]
    apply Equiv.ext
    intro w
    induction w using Fin.snocCases with
    | snoc v i =>
      change fiberPerm (atLevel (parent n g) n le_rfl)
        (fun v => localPerm g le_rfl v) (Fin.snoc v i) =
        atLevel g (n + 1) le_rfl (Fin.snoc v i)
      rw [fiberPerm_snoc, action_on_snoc]
      rfl
  · exact extend_old (parent n g) _ j

noncomputable def atLevel_parent {n : ℕ} (g : Aut (n + 1)) (d : ℕ) (hd : d ≤ n) :
    atLevel (parent n g) d hd = atLevel g d (by omega) := rfl

def levelHom (n d : ℕ) (hd : d ≤ n) : Aut n →* Equiv.Perm (Word d) where
  toFun g := atLevel g d hd
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def lastKernelHom (n : ℕ) :
    (parent n).ker →* (Word n → Equiv.Perm (Fin 3)) where
  toFun g v := localPerm g.val (d := n) le_rfl v
  map_one' := by
    funext v
    apply Equiv.ext
    intro i
    change (Fin.snoc v i : Word (n + 1)) (Fin.last n) = i
    exact Fin.snoc_last (α := fun _ : Fin (n + 1) => Fin 3) i v
  map_mul' g h := by
    funext v
    change localPerm (g.val * h.val) (d := n) le_rfl v =
      localPerm g.val le_rfl v * localPerm h.val le_rfl v
    rw [localPerm_mul]
    have hh : atLevel h.val n (by omega) = 1 := by
      rw [← atLevel_parent h.val n le_rfl, h.property]
      rfl
    rw [hh]
    rfl

noncomputable def lastKernelHom_injective (n : ℕ) : Function.Injective (lastKernelHom n) := by
  intro g h hlast
  apply Subtype.ext
  rw [← reconstruct g.val, ← reconstruct h.val, g.property, h.property]
  exact congrArg (extend (1 : Aut n)) hlast

abbrev Portrait (n : ℕ) := ∀ d : ℕ, d < n → Word d → Equiv.Perm (Fin 3)

noncomputable def readPortrait {n : ℕ} (g : Aut n) : Portrait n :=
  fun d hd v => localPerm g (Nat.succ_le_of_lt hd) v

def restrictPortrait {n : ℕ} (σ : Portrait (n + 1)) : Portrait n :=
  fun d hd => σ d (Nat.lt_trans hd (Nat.lt_succ_self n))

def fromPortrait : (n : ℕ) → Portrait n → Aut n
  | 0, _ => 1
  | n + 1, σ => extend (fromPortrait n (restrictPortrait σ)) (σ n (Nat.lt_succ_self n))

noncomputable def localPerm_fromPortrait : ∀ (n : ℕ) (σ : Portrait n) (d : ℕ) (hd : d < n) (v : Word d),
    localPerm (fromPortrait n σ) (Nat.succ_le_of_lt hd) v = σ d hd v := by
  intro n
  induction n with
  | zero => intro σ d hd; omega
  | succ n ih =>
    intro σ d hd v
    by_cases heq : d = n
    · subst d
      simpa only [fromPortrait] using localPerm_extend_last
        (fromPortrait n (restrictPortrait σ)) (σ n (Nat.lt_succ_self n)) v
    · have hdn : d < n := by omega
      simp only [fromPortrait]
      rw [localPerm_extend_old _ _ (Nat.succ_le_of_lt hdn)]
      exact ih (restrictPortrait σ) d hdn v

noncomputable def from_readPortrait : ∀ (n : ℕ) (g : Aut n), fromPortrait n (readPortrait g) = g := by
  intro n
  induction n with
  | zero => intro g; exact Subsingleton.elim _ _
  | succ n ih =>
    intro g
    have hr : restrictPortrait (readPortrait g) = readPortrait (parent n g) := by
      funext d hd v
      exact (parent_localPerm g (Nat.succ_le_of_lt hd) v).symm
    change extend (fromPortrait n (restrictPortrait (readPortrait g)))
      (fun v => localPerm g le_rfl v) = g
    rw [hr, ih]
    exact reconstruct g

noncomputable def portraitEquiv (n : ℕ) : Aut n ≃ Portrait n where
  toFun := readPortrait
  invFun := fromPortrait n
  left_inv := from_readPortrait n
  right_inv σ := by
    funext d hd v
    exact localPerm_fromPortrait n σ d hd v

noncomputable def top_determines : ∀ (n : ℕ) (g h : Aut n),
    atLevel g n le_rfl = atLevel h n le_rfl → g = h := by
  intro n
  induction n with
  | zero => intro g h _; exact Subsingleton.elim _ _
  | succ n ih =>
    intro g h htop
    have hp : atLevel (parent n g) n le_rfl = atLevel (parent n h) n le_rfl := by
      rw [atLevel_parent, atLevel_parent]
      apply Equiv.ext
      intro v
      have heq := congrArg Fin.init (Equiv.congr_fun htop (Fin.snoc v 0))
      rw [init_atLevel, init_atLevel] at heq
      simpa using heq
    have hpar := ih (parent n g) (parent n h) hp
    have hlocal : (fun v => localPerm g (d := n) le_rfl v) =
        fun v => localPerm h (d := n) le_rfl v := by
      funext v
      apply Equiv.ext
      intro i
      change atLevel g (n + 1) le_rfl (Fin.snoc v i) (Fin.last n) =
        atLevel h (n + 1) le_rfl (Fin.snoc v i) (Fin.last n)
      rw [htop]
    rw [← reconstruct g, ← reconstruct h, hpar, hlocal]

end PCFTree

namespace PCFTree

def truncate {d e : ℕ} (h : d ≤ e) (w : Word e) : Word d :=
  fun i => w (Fin.castLE h i)

@[simp] lemma truncate_self {d : ℕ} (w : Word d) : truncate le_rfl w = w := rfl

noncomputable def truncate_init {d e : ℕ} (h : d ≤ e) (w : Word (e + 1)) :
    truncate (Nat.le_succ_of_le h) w = truncate h (Fin.init w) := rfl

noncomputable def truncate_atLevel {n : ℕ} (g : Aut n) :
    ∀ (e : ℕ) (he : e ≤ n) (d : ℕ) (hd : d ≤ e) (w : Word e),
      truncate hd (atLevel g e he w) =
        atLevel g d (hd.trans he) (truncate hd w) := by
  intro e
  induction e with
  | zero =>
    intro he d hd w
    have h : d = 0 := by omega
    subst d
    rfl
  | succ e ih =>
    intro he d hd w
    by_cases hde : d = e + 1
    · subst d
      rfl
    · have hle : d ≤ e := by omega
      change truncate (Nat.le_succ_of_le hle) (atLevel g (e + 1) he w) = _
      rw [truncate_init, init_atLevel,
        ih (Nat.le_trans (Nat.le_succ e) he) d hle, ← truncate_init]
      exact hle

noncomputable def truncate_snoc_last {n : ℕ} (w : Word n) (i : Fin n) :
    truncate (Nat.succ_le_of_lt i.isLt) w =
      Fin.snoc (truncate (Nat.le_of_lt i.isLt) w) (w i) := by
  apply word_ext
  · rw [Fin.init_snoc]
    rfl
  · rw [Fin.snoc_last]
    change w (Fin.castLE (Nat.succ_le_of_lt i.isLt) (Fin.last i.val)) = w i
    exact congrArg w (Fin.ext rfl)

noncomputable def atLevel_coordinate {n : ℕ} (g : Aut n) (w : Word n) (i : Fin n) :
    atLevel g n le_rfl w i =
      localPerm g (Nat.succ_le_of_lt i.isLt)
        (truncate (Nat.le_of_lt i.isLt) w) (w i) := by
  have h := congrFun (truncate_atLevel g n le_rfl (i.val + 1)
    (Nat.succ_le_of_lt i.isLt) w) (Fin.last i.val)
  rw [truncate_snoc_last w i, action_on_snoc] at h
  have hidx : Fin.castLE (Nat.succ_le_of_lt i.isLt) (Fin.last i.val) = i := Fin.ext rfl
  simpa only [truncate, Fin.snoc_last, hidx] using h

def leafAction {n : ℕ} (σ : Portrait n) (w : Word n) : Word n :=
  fun i => σ i.val i.isLt (truncate (Nat.le_of_lt i.isLt) w) (w i)

noncomputable def fromPortrait_leafAction {n : ℕ} (σ : Portrait n) (w : Word n) :
    atLevel (fromPortrait n σ) n le_rfl w = leafAction σ w := by
  funext i
  rw [atLevel_coordinate, localPerm_fromPortrait]
  rfl

end PCFTree

namespace PCFTree
open scoped Classical

abbrev S3 := Equiv.Perm (Fin 3)

noncomputable def sign2 (p : S3) : ZMod 2 := if Equiv.Perm.sign p = 1 then 0 else 1

@[simp] lemma sign2_one : sign2 (1 : S3) = 0 := by decide

noncomputable def sign2_mul (p q : S3) : sign2 (p * q) = sign2 p + sign2 q := by
  have h : ∀ p q : S3, sign2 (p * q) = sign2 p + sign2 q := by decide
  exact h p q

noncomputable def sign2_eq_zero_iff (p : S3) : sign2 p = 0 ↔ Equiv.Perm.sign p = 1 := by
  have h : ∀ p : S3, sign2 p = 0 ↔ Equiv.Perm.sign p = 1 := by decide
  exact h p

@[simp] lemma localPerm_one {n d : ℕ} (hd : d + 1 ≤ n) (v : Word d) :
    localPerm (1 : Aut n) hd v = 1 := by
  apply Equiv.ext
  intro i
  change (Fin.snoc v i : Word (d + 1)) (Fin.last d) = i
  exact Fin.snoc_last (α := fun _ : Fin (d + 1) => Fin 3) i v

noncomputable def localSign {n d : ℕ} (g : Aut n) (hd : d + 1 ≤ n) (v : Word d) : ZMod 2 :=
  sign2 (localPerm g hd v)

noncomputable def localSign_mul {n d : ℕ} (g h : Aut n) (hd : d + 1 ≤ n) (v : Word d) :
    localSign (g * h) hd v =
      localSign g hd (atLevel h d (by omega) v) + localSign h hd v := by
  simp only [localSign, localPerm_mul, sign2_mul]

@[simp] lemma localSign_one {n d : ℕ} (hd : d + 1 ≤ n) (v : Word d) :
    localSign (1 : Aut n) hd v = 0 := by simp [localSign]

noncomputable def outputSign {n d : ℕ} (g : Aut n) (hd : d + 1 ≤ n) (v : Word d) : ZMod 2 :=
  localSign g hd ((atLevel g d (by omega)).symm v)

@[simp] lemma outputSign_one {n d : ℕ} (hd : d + 1 ≤ n) (v : Word d) :
    outputSign (1 : Aut n) hd v = 0 := by simp [outputSign]

noncomputable def outputSign_mul {n d : ℕ} (g h : Aut n) (hd : d + 1 ≤ n) (v : Word d) :
    outputSign (g * h) hd v = outputSign g hd v +
      outputSign h hd ((atLevel g d (by omega)).symm v) := by
  unfold outputSign
  have hinv : (atLevel (g * h) d (by omega)).symm v =
      (atLevel h d (by omega)).symm ((atLevel g d (by omega)).symm v) := by
    apply (atLevel (g * h) d (by omega)).injective
    simp only [Equiv.apply_symm_apply, atLevel_mul, Equiv.Perm.mul_apply]
  rw [hinv, localSign_mul, Equiv.apply_symm_apply]

noncomputable def outputSign_of_fixed {n d : ℕ} (g : Aut n) (hd : d + 1 ≤ n) (v : Word d)
    (hfix : atLevel g d (by omega) v = v) : outputSign g hd v = localSign g hd v := by
  have h : (atLevel g d (by omega)).symm v = v := by
    apply (atLevel g d (by omega)).injective
    simpa using hfix.symm
  rw [outputSign, h]

end PCFTree

namespace PCFTree
open scoped Classical

abbrev Vertices (n : ℕ) := Σ d : Fin n, Word d.val
abbrev EvenPerm := {p : Equiv.Perm (Fin 3) // Equiv.Perm.sign p = 1}

noncomputable def portraitVertexEquiv (n : ℕ) :
    Portrait n ≃ (Vertices n → Equiv.Perm (Fin 3)) where
  toFun σ v := σ v.1.val v.1.isLt v.2
  invFun π d hd v := π ⟨⟨d, hd⟩, v⟩
  left_inv σ := by funext d hd v; rfl
  right_inv π := by funext v; rfl

def evenSubgroup (n : ℕ) : Subgroup (Aut n) where
  carrier := {g | ∀ d : ℕ, ∀ hd : d + 1 ≤ n, ∀ v : Word d,
    Equiv.Perm.sign (localPerm g hd v) = 1}
  one_mem' := by intro d hd v; simp
  mul_mem' := by
    intro g h hg hh d hd v
    rw [localPerm_mul, map_mul, hg, hh, one_mul]
  inv_mem' := by
    intro g hg d hd v
    have h := congrArg Equiv.Perm.sign (localPerm_mul g g⁻¹ hd v)
    have hg' := hg d hd ((atLevel g⁻¹ d (by omega)) v)
    simpa only [mul_inv_cancel, localPerm_one, map_one, map_mul,
      hg', one_mul, eq_comm] using h

noncomputable def evenPortraitEquiv (n : ℕ) : evenSubgroup n ≃ (Vertices n → EvenPerm) where
  toFun g v := ⟨localPerm g.val (Nat.succ_le_of_lt v.1.isLt) v.2,
    g.property v.1.val (Nat.succ_le_of_lt v.1.isLt) v.2⟩
  invFun π :=
    ⟨fromPortrait n (fun d hd v => (π ⟨⟨d, hd⟩, v⟩).val), by
      intro d hd v
      rw [localPerm_fromPortrait n _ d (Nat.lt_of_succ_le hd) v]
      exact (π ⟨⟨d, Nat.lt_of_succ_le hd⟩, v⟩).property⟩
  left_inv g := by
    apply Subtype.ext
    exact from_readPortrait n g.val
  right_inv π := by
    funext v
    apply Subtype.ext
    simpa only using localPerm_fromPortrait n
      (fun d hd w => (π ⟨⟨d, hd⟩, w⟩).val) v.1.val v.1.isLt v.2

noncomputable def card_S3 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
noncomputable def card_evenPerm : Fintype.card EvenPerm = 3 := by decide

noncomputable def card_treeAut (n : ℕ) : Nat.card (Aut n) = 6 ^ Nat.card (Vertices n) := by
  calc
    Nat.card (Aut n) = Nat.card (Portrait n) := Nat.card_congr (portraitEquiv n)
    _ = Nat.card (Vertices n → Equiv.Perm (Fin 3)) := Nat.card_congr (portraitVertexEquiv n)
    _ = 6 ^ Nat.card (Vertices n) := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_fun, card_S3]

noncomputable def card_evenSubgroup (n : ℕ) : Nat.card (evenSubgroup n) = 3 ^ Nat.card (Vertices n) := by
  calc
    Nat.card (evenSubgroup n) = Nat.card (Vertices n → EvenPerm) :=
      Nat.card_congr (evenPortraitEquiv n)
    _ = 3 ^ Nat.card (Vertices n) := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_fun, card_evenPerm]

noncomputable def index_evenSubgroup (n : ℕ) : (evenSubgroup n).index = 2 ^ Nat.card (Vertices n) := by
  have h := (evenSubgroup n).card_mul_index
  rw [card_evenSubgroup, card_treeAut] at h
  have heq : 6 ^ Nat.card (Vertices n) =
      3 ^ Nat.card (Vertices n) * 2 ^ Nat.card (Vertices n) := by
    rw [← mul_pow]
    rfl
  rw [heq] at h
  exact mul_left_cancel₀ (pow_ne_zero _ (by decide : (3 : ℕ) ≠ 0)) h

noncomputable def evenSylow (n : ℕ) : Sylow 3 (Aut n) := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hp : IsPGroup 3 (evenSubgroup n) := IsPGroup.of_card (card_evenSubgroup n)
  have hindex : ¬3 ∣ (evenSubgroup n).index := by
    rw [index_evenSubgroup]
    intro h
    have h2 : 3 ∣ 2 := (show Nat.Prime 3 by decide).dvd_of_dvd_pow h
    exact (by decide : ¬(3 : ℕ) ∣ 2) h2
  exact hp.toSylow hindex

@[simp] lemma evenSylow_coe (n : ℕ) : (evenSylow n : Subgroup (Aut n)) = evenSubgroup n := rfl

noncomputable def card_evenSylow (n : ℕ) : Nat.card (evenSylow n) = 3 ^ Nat.card (Vertices n) :=
  card_evenSubgroup n

noncomputable def card_word (n : ℕ) : Nat.card (Word n) = 3 ^ n := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]

end PCFTree

namespace PCFRootTree
open scoped Classical

def Roots {α : Type*} (f : α → α) (t : α) (d : ℕ) := {x : α // f^[d] x = t}

def parent {α : Type*} (f : α → α) (t : α) (d : ℕ) : Roots f t (d + 1) → Roots f t d :=
  fun x => ⟨f x.val, by simpa only [Function.iterate_succ_apply] using x.property⟩

def rootChildrenEquiv {α : Type*} (f : α → α) (t : α) (d : ℕ) :
    Roots f t (d + 1) ≃ Σ y : Roots f t d, {x : α // f x = y.val} where
  toFun x := ⟨parent f t d x, ⟨x.val, rfl⟩⟩
  invFun a := ⟨a.2.val, by
    rw [Function.iterate_succ_apply, a.2.property]
    exact a.1.property⟩
  left_inv x := by apply Subtype.ext; rfl
  right_inv a := by
    rcases a with ⟨⟨y, hy⟩, ⟨x, hx⟩⟩
    dsimp only [parent]
    change f x = y at hx
    subst y
    rfl

def rootZeroEquiv {α : Type*} (f : α → α) (t : α) : Roots f t 0 ≃ PCFTree.Word 0 where
  toFun _ := Fin.elim0
  invFun _ := ⟨t, rfl⟩
  left_inv x := by apply Subtype.ext; exact x.property.symm
  right_inv _ := by funext i; exact Fin.elim0 i

def appendEquiv {α : Type*} (f : α → α) (t : α) (d : ℕ)
    (E : Roots f t d ≃ PCFTree.Word d) :
    (Σ y : Roots f t d, Fin 3) ≃ PCFTree.Word (d + 1) where
  toFun a := Fin.snoc (E a.1) a.2
  invFun w := ⟨E.symm (Fin.init w), w (Fin.last d)⟩
  left_inv a := by rcases a with ⟨y, i⟩; simp
  right_inv w := by simp

noncomputable def labels {α : Type*} (f : α → α) (t : α)
    (E : ∀ d : ℕ, ∀ y : Roots f t d, {x : α // f x = y.val} ≃ Fin 3) :
    ∀ d : ℕ, Roots f t d ≃ PCFTree.Word d
  | 0 => rootZeroEquiv f t
  | d + 1 => (rootChildrenEquiv f t d).trans
      ((Equiv.sigmaCongrRight (E d)).trans (appendEquiv f t d (labels f t E d)))

noncomputable def labels_parent {α : Type*} (f : α → α) (t : α)
    (E : ∀ d : ℕ, ∀ y : Roots f t d, {x : α // f x = y.val} ≃ Fin 3)
    (d : ℕ) (x : Roots f t (d + 1)) :
    Fin.init (labels f t E (d + 1) x) = labels f t E d (parent f t d x) := by
  simp [labels, rootChildrenEquiv, appendEquiv] <;> rfl

noncomputable def conjugacy_iterate {α β : Type*} (f : α → α) (g : β → β) (A : α ≃ β)
    (hA : ∀ x, A (f x) = g (A x)) (d : ℕ) (x : α) : A (f^[d] x) = g^[d] (A x) := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, ih, hA, Function.iterate_succ_apply]

section Action
variable {α G : Type*} [Group G] (f : α → α) (t : α)
variable (ρ : G →* Equiv.Perm α)
variable (hcomm : ∀ g x, f (ρ g x) = ρ g (f x)) (hfix : ∀ g, ρ g t = t)
include hcomm

noncomputable def action_iterate (g : G) (d : ℕ) (x : α) : f^[d] (ρ g x) = ρ g (f^[d] x) := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply, hcomm, ih, Function.iterate_succ_apply]

def rootAction (g : G) (d : ℕ) : Equiv.Perm (Roots f t d) where
  toFun x := ⟨ρ g x.val, by rw [action_iterate f ρ hcomm, x.property, hfix]⟩
  invFun x := ⟨ρ g⁻¹ x.val, by rw [action_iterate f ρ hcomm, x.property, hfix]⟩
  left_inv x := by
    apply Subtype.ext
    change ρ g⁻¹ (ρ g x.val) = x.val
    rw [map_inv]
    exact (ρ g).symm_apply_apply x.val
  right_inv x := by
    apply Subtype.ext
    change ρ g (ρ g⁻¹ x.val) = x.val
    rw [map_inv]
    exact (ρ g).apply_symm_apply x.val

noncomputable def rootAction_parent (g : G) (d : ℕ) (x : Roots f t (d + 1)) :
    parent f t d (rootAction f t ρ hcomm hfix g (d + 1) x) =
      rootAction f t ρ hcomm hfix g d (parent f t d x) := by
  apply Subtype.ext
  exact hcomm g x.val

variable (E : ∀ d : ℕ, ∀ y : Roots f t d, {x : α // f x = y.val} ≃ Fin 3)

noncomputable def wordAction (g : G) (d : ℕ) : Equiv.Perm (PCFTree.Word d) :=
  (labels f t E d).symm.trans
    ((rootAction f t ρ hcomm hfix g d).trans (labels f t E d))

noncomputable def wordAction_coherent (g : G) (d : ℕ) (w : PCFTree.Word (d + 1)) :
    Fin.init (wordAction f t ρ hcomm hfix E g (d + 1) w) =
      wordAction f t ρ hcomm hfix E g d (Fin.init w) := by
  let x := (labels f t E (d + 1)).symm w
  have hx : labels f t E (d + 1) x = w := (labels f t E (d + 1)).apply_symm_apply w
  rw [← hx]
  simp only [wordAction, Equiv.trans_apply, Equiv.symm_apply_apply,
    labels_parent, rootAction_parent]

noncomputable def actionHom (n : ℕ) : G →* PCFTree.Aut n where
  toFun g := ⟨fun d => wordAction f t ρ hcomm hfix E g d.val,
    by intro d w; exact wordAction_coherent f t ρ hcomm hfix E g d.val w⟩
  map_one' := by
    apply Subtype.ext
    funext d
    apply Equiv.ext
    intro w
    simp [wordAction, rootAction]
    exact (labels f t E d.val).apply_symm_apply w
  map_mul' g h := by
    apply Subtype.ext
    funext d
    apply Equiv.ext
    intro w
    simp [wordAction, rootAction, map_mul] <;> rfl

noncomputable def parent_actionHom (n : ℕ) (g : G) :
    PCFTree.parent n (actionHom f t ρ hcomm hfix E (n + 1) g) =
      actionHom f t ρ hcomm hfix E n g := by
  apply Subtype.ext
  funext d
  rfl

noncomputable def parent_range (n : ℕ) :
    ((actionHom f t ρ hcomm hfix E (n + 1)).range).map (PCFTree.parent n) =
      (actionHom f t ρ hcomm hfix E n).range := by
  apply SetLike.ext
  intro x
  constructor
  · intro hx
    obtain ⟨a, ⟨g, rfl⟩, rfl⟩ := Subgroup.mem_map.mp hx
    exact ⟨g, (parent_actionHom f t ρ hcomm hfix E n g).symm⟩
  · rintro ⟨g, rfl⟩
    exact Subgroup.mem_map.mpr ⟨actionHom f t ρ hcomm hfix E (n + 1) g,
      ⟨g, rfl⟩, parent_actionHom f t ρ hcomm hfix E n g⟩

end Action
end PCFRootTree

namespace PCFRegularFibers
open Polynomial
open scoped Classical

noncomputable def separable_of_derivative_nonzero_at_roots {L : Type*} [Field L] [IsAlgClosed L]
    (P : L[X]) (hsimple : ∀ x : L, P.eval x = 0 → P.derivative.eval x ≠ 0) : P.Separable := by
  by_contra hs
  rw [Polynomial.Separable, ← gcd_isUnit_iff, Polynomial.isUnit_iff_degree_eq_zero] at hs
  obtain ⟨x, hx⟩ := (IsAlgClosed.splits (gcd P P.derivative)).exists_eval_eq_zero hs
  exact hsimple x
    (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (gcd_dvd_left _ _) hx)
    (Polynomial.eval_eq_zero_of_dvd_of_eval_eq_zero (gcd_dvd_right _ _) hx)

noncomputable def iterate_mem {α : Type*} (f : α → α) (S : Set α)
    (hS : ∀ x ∈ S, f x ∈ S) (d : ℕ) {x : α} (hx : x ∈ S) : f^[d] x ∈ S := by
  induction d with
  | zero => exact hx
  | succ d ih =>
    rw [Function.iterate_succ_apply']
    exact hS _ ih

noncomputable def node_not_mem {α : Type*} (f : α → α) (S : Set α)
    (hS : ∀ x ∈ S, f x ∈ S) (t : α) (ht : t ∉ S) (d : ℕ)
    (y : PCFRootTree.Roots f t d) : y.val ∉ S := by
  intro hy
  apply ht
  rw [← y.property]
  exact iterate_mem f S hS d hy

noncomputable def translated_separable {L : Type*} [Field L] [IsAlgClosed L]
    (P : L[X]) (S : Set L) (hcrit : ∀ x : L, P.derivative.eval x = 0 → P.eval x ∈ S)
    (y : L) (hy : y ∉ S) : (P - C y).Separable := by
  apply separable_of_derivative_nonzero_at_roots
  intro x hx hderiv
  have hxy : P.eval x = y := sub_eq_zero.mp (by simpa using hx)
  have hd : P.derivative.eval x = 0 := by simpa using hderiv
  exact hy (hxy ▸ hcrit x hd)

noncomputable def fiberRootEquiv {L : Type*} [Field L]
    (P : L[X]) (y : L) (hdeg : P.natDegree ≠ 0) :
    {x : L // P.eval x = y} ≃ (P - C y).rootSet L := by
  have hf : P - C y ≠ 0 := by
    intro h
    apply hdeg
    rw [← Polynomial.natDegree_sub_C (a := y), h]
    rfl
  have hmem (x : L) : x ∈ (P - C y).rootSet L ↔ P.eval x = y := by
    rw [Polynomial.mem_rootSet_of_injective (RingHom.injective _) hf]
    simp [Polynomial.aeval_def, sub_eq_zero]
  exact
    { toFun := fun x => ⟨x.val, (hmem x.val).mpr x.property⟩
      invFun := fun x => ⟨x.val, (hmem x.val).mp x.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }

noncomputable def regularChildLabels {L : Type*} [Field L] [IsAlgClosed L]
    (P : L[X]) (hdegree : P.natDegree = 3) (S : Set L)
    (hS : ∀ x ∈ S, P.eval x ∈ S)
    (hcrit : ∀ x : L, P.derivative.eval x = 0 → P.eval x ∈ S)
    (t : L) (ht : t ∉ S) (d : ℕ) (y : PCFRootTree.Roots P.eval t d) :
    {x : L // P.eval x = y.val} ≃ Fin 3 := by
  have hy := node_not_mem P.eval S hS t ht d y
  have hsep := translated_separable P S hcrit y.val hy
  have hsplit : ((P - C y.val).map (algebraMap L L)).Splits := by
    simpa using IsAlgClosed.splits (P - C y.val)
  have hcard : Fintype.card ((P - C y.val).rootSet L) = 3 := by
    simpa only [Polynomial.natDegree_sub_C, hdegree] using
      Polynomial.card_rootSet_eq_natDegree hsep hsplit
  exact (fiberRootEquiv P y.val (by rw [hdegree]; decide)).trans (Fintype.equivFinOfCardEq hcard)

noncomputable def isAlgebraic_aeval_of_input {K L : Type*} [Field K] [Field L] [Algebra K L]
    (P : K[X]) {x : L} (hx : IsAlgebraic K x) : IsAlgebraic K (Polynomial.aeval x P) := by
  by_contra h
  exact (transcendental_aeval_iff.mp h).1 hx

noncomputable def genericRegularChildLabels {K L : Type*}
    [Field K] [CharZero K] [Field L] [Algebra K L] [IsAlgClosed L]
    (P : K[X]) (hdegree : P.natDegree = 3) (t : L) (ht : Transcendental K t)
    (d : ℕ) (y : PCFRootTree.Roots (P.map (algebraMap K L)).eval t d) :
    {x : L // (P.map (algebraMap K L)).eval x = y.val} ≃ Fin 3 := by
  let Q := P.map (algebraMap K L)
  let S : Set L := {x | IsAlgebraic K x}
  have hQdegree : Q.natDegree = 3 := by simpa only [Q, Polynomial.natDegree_map] using hdegree
  have hS : ∀ x ∈ S, Q.eval x ∈ S := by
    intro x hx
    simpa only [Q, S, Set.mem_setOf_eq, Polynomial.eval_map, Polynomial.aeval_def] using
      isAlgebraic_aeval_of_input P hx
  have hcrit : ∀ x : L, Q.derivative.eval x = 0 → Q.eval x ∈ S := by
    intro x hx
    have hPd : P.derivative ≠ 0 := Polynomial.derivative_ne_zero.mpr (by rw [hdegree]; decide)
    have heval : Polynomial.aeval x P.derivative = 0 := by
      simpa only [Q, Polynomial.derivative_map, Polynomial.eval_map, Polynomial.aeval_def] using hx
    have hax : IsAlgebraic K x := ⟨P.derivative, hPd, heval⟩
    simpa only [Q, S, Set.mem_setOf_eq, Polynomial.eval_map, Polynomial.aeval_def] using
      isAlgebraic_aeval_of_input P hax
  exact regularChildLabels Q hQdegree S hS hcrit t ht d y

end PCFRegularFibers

namespace PCFGenericTree
open Polynomial
open scoped Classical

section
variable {K L : Type*} [Field K] [CharZero K] [Field L]
variable [Algebra K L] [Algebra (RatFunc K) L] [IsScalarTower K (RatFunc K) L]
variable [IsAlgClosed L]

noncomputable def parameter : L := algebraMap (RatFunc K) L RatFunc.X

noncomputable def parameter_transcendental : Transcendental K (parameter (K := K) (L := L)) :=
  (transcendental_algebraMap_iff (RingHom.injective (algebraMap (RatFunc K) L))).mpr
    RatFunc.transcendental_X

def automorphismAction : (L ≃ₐ[RatFunc K] L) →* Equiv.Perm L where
  toFun σ := σ.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def evaluation_commutes (P : K[X]) (σ : L ≃ₐ[RatFunc K] L) (x : L) :
    (P.map (algebraMap K L)).eval (automorphismAction σ x) =
      automorphismAction σ ((P.map (algebraMap K L)).eval x) := by
  change (P.map (algebraMap K L)).eval (σ x) = σ ((P.map (algebraMap K L)).eval x)
  simpa only [Polynomial.aeval_def, Polynomial.eval_map,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgEquiv.toAlgHom_eq_coe,
    AlgEquiv.coe_toAlgHom, AlgEquiv.restrictScalars_apply] using
    Polynomial.aeval_algHom_apply (σ.restrictScalars K) x P

noncomputable def parameter_fixed (σ : L ≃ₐ[RatFunc K] L) :
    automorphismAction σ (parameter (K := K) (L := L)) = parameter (K := K) (L := L) :=
  σ.commutes RatFunc.X

noncomputable def childLabels (P : K[X]) (hdegree : P.natDegree = 3) :
    ∀ d : ℕ, ∀ y : PCFRootTree.Roots (P.map (algebraMap K L)).eval
        (parameter (K := K) (L := L)) d,
      {x : L // (P.map (algebraMap K L)).eval x = y.val} ≃ Fin 3 :=
  PCFRegularFibers.genericRegularChildLabels P hdegree parameter parameter_transcendental

noncomputable def actionHom (P : K[X]) (hdegree : P.natDegree = 3) (n : ℕ) :
    (L ≃ₐ[RatFunc K] L) →* PCFTree.Aut n :=
  PCFRootTree.actionHom (P.map (algebraMap K L)).eval parameter automorphismAction
    (evaluation_commutes P) parameter_fixed (childLabels P hdegree) n

noncomputable def Gamma (P : K[X]) (hdegree : P.natDegree = 3) (n : ℕ) :
    Subgroup (PCFTree.Aut n) := (actionHom (L := L) P hdegree n).range

noncomputable def Gamma_parent (P : K[X]) (hdegree : P.natDegree = 3) (n : ℕ) :
    (Gamma (L := L) P hdegree (n + 1)).map (PCFTree.parent n) =
      Gamma (L := L) P hdegree n :=
  PCFRootTree.parent_range (P.map (algebraMap K L)).eval parameter automorphismAction
    (evaluation_commutes P) parameter_fixed (childLabels P hdegree) n

noncomputable def faithfulLeafHom (P : K[X]) (hdegree : P.natDegree = 3) (n : ℕ) :
    Gamma (L := L) P hdegree n →* Equiv.Perm (PCFTree.Word n) :=
  (PCFTree.levelHom n n le_rfl).comp (Gamma (L := L) P hdegree n).subtype

noncomputable def faithfulLeafHom_injective (P : K[X]) (hdegree : P.natDegree = 3) (n : ℕ) :
    Function.Injective (faithfulLeafHom (L := L) P hdegree n) := by
  intro g h hgh
  apply Subtype.ext
  exact PCFTree.top_determines n g.val h.val hgh

end
end PCFGenericTree

namespace PCFTriadKernel
abbrev S3 := Equiv.Perm (Fin 3)

noncomputable def conjugate_even (p q : S3) (h : Equiv.Perm.sign p = 1) :
    q⁻¹ * p * q = if Equiv.Perm.sign q = 1 then p else p⁻¹ := by
  have finite_fact : ∀ p q : S3, Equiv.Perm.sign p = 1 →
      q⁻¹ * p * q = if Equiv.Perm.sign q = 1 then p else p⁻¹ := by decide
  exact finite_fact p q h

noncomputable def even_power (p q : S3) (hp : Equiv.Perm.sign p = 1) (hne : p ≠ 1)
    (hq : Equiv.Perm.sign q = 1) : ∃ j : Fin 3, p ^ j.val = q := by
  have finite_fact : ∀ p q : S3, Equiv.Perm.sign p = 1 → p ≠ 1 →
      Equiv.Perm.sign q = 1 → ∃ j : Fin 3, p ^ j.val = q := by decide
  exact finite_fact p q hp hne hq

variable {I : Type*} [DecidableEq I]

def single (i : I) (p : S3) : I → S3 := fun j => if j = i then p else 1

def pair (i j : I) (p : I → S3) : I → S3 :=
  fun k => if k = i ∨ k = j then p k else 1

noncomputable def commutator_pair (K : Subgroup (I → S3)) (p q : I → S3)
    (hp : p ∈ K) (hq : q ∈ K) (heven : ∀ i, Equiv.Perm.sign (p i) = 1)
    (i j : I) (hodd : ∀ k, Equiv.Perm.sign (q k) = 1 ↔ k ≠ i ∧ k ≠ j) :
    pair i j p ∈ K := by
  have hc : p⁻¹ * q⁻¹ * p * q ∈ K :=
    K.mul_mem (K.mul_mem (K.mul_mem (K.inv_mem hp) (K.inv_mem hq)) hp) hq
  have heq : p⁻¹ * q⁻¹ * p * q = pair i j p := by
    funext k
    change (p k)⁻¹ * (q k)⁻¹ * p k * q k = _
    have hconj := conjugate_even (p k) (q k) (heven k)
    have hr : (p k)⁻¹ * (q k)⁻¹ * p k * q k =
        (p k)⁻¹ * (if Equiv.Perm.sign (q k) = 1 then p k else (p k)⁻¹) := by
      rw [← hconj]
      simp only [mul_assoc]
    rw [hr]
    by_cases hk : k = i ∨ k = j
    · have ho : Equiv.Perm.sign (q k) ≠ 1 := by
        intro hh
        obtain ⟨hki, hkj⟩ := (hodd k).mp hh
        exact hk.elim hki hkj
      rw [if_neg ho]
      have hi : (p k)⁻¹ * (p k)⁻¹ = p k := by
        have finite_fact : ∀ p : S3, Equiv.Perm.sign p = 1 → p⁻¹ * p⁻¹ = p := by decide
        exact finite_fact (p k) (heven k)
      simpa only [pair, if_pos hk] using hi
    · have ho : Equiv.Perm.sign (q k) = 1 := (hodd k).mpr (not_or.mp hk)
      simp only [if_pos ho, inv_mul_cancel, pair, if_neg hk]
  exact heq ▸ hc

noncomputable def single_of_three_pairs (K : Subgroup (I → S3)) (p : I → S3)
    (heven : ∀ i, Equiv.Perm.sign (p i) = 1) (i j k : I)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hijK : pair i j p ∈ K) (hikK : pair i k p ∈ K) (hjkK : pair j k p ∈ K) :
    single i (p i) ∈ K := by
  have hprod : (pair i j p * pair i k p * (pair j k p)⁻¹) ^ 2 ∈ K :=
    K.pow_mem (K.mul_mem (K.mul_mem hijK hikK) (K.inv_mem hjkK)) 2
  have heq : (pair i j p * pair i k p * (pair j k p)⁻¹) ^ 2 = single i (p i) := by
    funext a
    by_cases hai : a = i
    · subst a
      have hf : (p i * p i)^2 = p i := by
        have finite_fact : ∀ p : S3, Equiv.Perm.sign p = 1 → (p * p)^2 = p := by decide
        exact finite_fact (p i) (heven i)
      simpa [pair, single, hij, hik, hij.symm, hik.symm] using hf
    · by_cases haj : a = j
      · subst a
        simp [pair, single, hai, hjk, hjk.symm]
      · by_cases hak : a = k
        · subst a
          simp [pair, single, hai, haj, hik, hjk, hjk.symm]
        · simp [pair, single, hai, haj, hak]
  exact heq ▸ hprod

noncomputable def contains_all_even [Fintype I] (K : Subgroup (I → S3)) (p : I → S3)
    (hp : p ∈ K) (heven : ∀ i, Equiv.Perm.sign (p i) = 1) (hne : ∀ i, p i ≠ 1)
    (htriples : ∀ i, ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      ∀ a b, (a = i ∧ b = j) ∨ (a = i ∧ b = k) ∨ (a = j ∧ b = k) →
        ∃ q ∈ K, ∀ c, Equiv.Perm.sign (q c) = 1 ↔ c ≠ a ∧ c ≠ b) :
    ∀ r : I → S3, (∀ i, Equiv.Perm.sign (r i) = 1) → r ∈ K := by
  classical
  have hsingle : ∀ i, single i (p i) ∈ K := by
    intro i
    obtain ⟨j, k, hij, hik, hjk, hmask⟩ := htriples i
    obtain ⟨qij, hqij, hqijsg⟩ := hmask i j (Or.inl ⟨rfl, rfl⟩)
    obtain ⟨qik, hqik, hqiksg⟩ := hmask i k (Or.inr (Or.inl ⟨rfl, rfl⟩))
    obtain ⟨qjk, hqjk, hqjksg⟩ := hmask j k (Or.inr (Or.inr ⟨rfl, rfl⟩))
    exact single_of_three_pairs K p heven i j k hij hik hjk
      (commutator_pair K p qij hp hqij heven i j hqijsg)
      (commutator_pair K p qik hp hqik heven i k hqiksg)
      (commutator_pair K p qjk hp hqjk heven j k hqjksg)
  intro r hr
  have hsingle_r : ∀ i, single i (r i) ∈ K := by
    intro i
    obtain ⟨j, hj⟩ := even_power (p i) (r i) (heven i) (hne i) (hr i)
    have hh := K.pow_mem (hsingle i) j.val
    have heq : single i (p i) ^ j.val = single i (r i) := by
      funext a
      by_cases ha : a = i
      · subst a; simpa [single] using hj
      · simp [single, ha]
    exact heq ▸ hh
  have hfinite : ∀ S : Finset I, (fun i => if i ∈ S then r i else 1) ∈ K := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      change (fun _ : I => (1 : S3)) ∈ K
      exact K.one_mem
    | @insert i S hi ih =>
      have hm := K.mul_mem ih (hsingle_r i)
      have heq : (fun a => if a ∈ S then r a else 1) * single i (r i) =
          (fun a => if a ∈ insert i S then r a else 1) := by
        funext a
        by_cases ha : a = i
        · subst a; simp [single, hi]
        · simp [single, ha]
      exact heq ▸ hm
  simpa using hfinite Finset.univ

end PCFTriadKernel

namespace PCFWavelet
open Finset
abbrev F2 := ZMod 2
abbrev Triple := Fin 3 → F2

def rot : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2

def diff (v : Triple) : Triple := v + fun i => v (rot i)

noncomputable def local_generation (v : Triple) (hv : ∃ i j, v i ≠ v j) (q : Triple)
    (hq : ∑ i, q i = 0) :
    ∃ a b : Bool, q = (if a then diff v else 0) +
      (if b then fun i => diff v (rot i) else 0) := by
  have hfinite : ∀ v : Triple, (∃ i j, v i ≠ v j) → ∀ q : Triple,
      (∑ i, q i = 0) → ∃ a b : Bool,
        q = (if a then diff v else 0) + (if b then fun i => diff v (rot i) else 0) := by decide
  exact hfinite v hv q hq

variable {B : Type*} [DecidableEq B]

def embed (b : B) (v : Triple) : B × Fin 3 → F2 := fun p => if p.1 = b then v p.2 else 0

def rotateAt (b : B) (v : B × Fin 3 → F2) : B × Fin 3 → F2 :=
  fun p => if p.1 = b then v (p.1, rot p.2) else v p

noncomputable def embed_add (b : B) (v w : Triple) : embed b (v + w) = embed b v + embed b w := by
  funext p
  by_cases hp : p.1 = b <;> simp [embed, hp]

@[simp] lemma embed_zero (b : B) : embed b 0 = 0 := by funext p; simp [embed]

noncomputable def rotate_embed (b : B) (v : Triple) : rotateAt b (embed b v) = embed b (fun i => v (rot i)) := by
  funext p
  by_cases hp : p.1 = b <;> simp [rotateAt, embed, hp]

noncomputable def local_difference (b : B) (v : B × Fin 3 → F2) :
    v + rotateAt b v = embed b (diff (fun i => v (b, i))) := by
  funext p
  by_cases hp : p.1 = b
  · rcases p with ⟨c,i⟩
    dsimp at hp
    subst c
    simp [rotateAt, embed, diff]
  · have htwo : v p + v p = 0 := by
      have hfinite : ∀ x : F2, x + x = 0 := by decide
      exact hfinite _
    simpa [rotateAt, embed, hp] using htwo

noncomputable def contains_triple_augmentation [Fintype B]
    (S : AddSubgroup (B × Fin 3 → F2))
    (hrotate : ∀ b v, v ∈ S → rotateAt b v ∈ S)
    (hwitness : ∀ b, ∃ v ∈ S, ∃ i j, v (b,i) ≠ v (b,j)) :
    ∀ v : B × Fin 3 → F2, (∀ b, ∑ i, v (b,i) = 0) → v ∈ S := by
  classical
  have hlocal : ∀ b (q : Triple), (∑ i, q i = 0) → embed b q ∈ S := by
    intro b q hq
    obtain ⟨v,hv,i,j,hij⟩ := hwitness b
    have hd : embed b (diff (fun i => v (b,i))) ∈ S := by
      rw [← local_difference b v]
      exact S.add_mem hv (hrotate b v hv)
    have hrd := hrotate b (embed b (diff (fun i => v (b,i)))) hd
    rw [rotate_embed] at hrd
    obtain ⟨a,c,hqc⟩ := local_generation (fun i => v (b,i)) ⟨i,j,hij⟩ q hq
    rw [hqc, embed_add]
    have hfirst : embed b (if a then diff (fun i => v (b,i)) else 0) ∈ S := by
      cases a <;> simp_all
    have hsecond : embed b (if c then fun i => diff (fun i => v (b,i)) (rot i) else 0) ∈ S := by
      cases c <;> simp_all
    exact S.add_mem hfirst hsecond
  intro v hv
  have hsum : (∑ b : B, embed b (fun i => v (b,i))) ∈ S :=
    S.sum_mem (fun b _ => hlocal b _ (hv b))
  have heq : (∑ b : B, embed b (fun i => v (b,i))) = v := by
    funext p
    simp [embed]
  exact heq ▸ hsum

def rowSum : ((B × Fin 3) × Fin 3 → F2) →+ (B × Fin 3 → F2) where
  toFun v p := ∑ j, v (p,j)
  map_zero' := by funext p; simp
  map_add' v w := by funext p; simp [Finset.sum_add_distrib]

end PCFWavelet

namespace PCFSignCocycle

variable {G I A : Type*} [Group G] [AddCommGroup A]
  (π : G →* Equiv.Perm I) (s : G → I → A)

noncomputable def inverse_value
    (hone : ∀ i, s 1 i = 0)
    (hmul : ∀ g h i, s (g * h) i = s g i + s h ((π g)⁻¹ i)) (g : G) (i : I) : s g⁻¹ i = -s g (π g i) := by
  have h := hmul g g⁻¹ (π g i)
  have hh : s g (π g i) + s g⁻¹ i = 0 := by
    simpa [hone] using h.symm
  calc
    s g⁻¹ i = (s g (π g i) + s g⁻¹ i) - s g (π g i) := by abel
    _ = -s g (π g i) := by rw [hh]; simp

noncomputable def commutator_value
    (hone : ∀ i, s 1 i = 0)
    (hmul : ∀ g h i, s (g * h) i = s g i + s h ((π g)⁻¹ i)) (g u : G) (i : I)
    (hfix : π g i = i) (hfix' : π g ((π u)⁻¹ i) = (π u)⁻¹ i) :
    s (g * u * g⁻¹ * u⁻¹) i = s g i - s g ((π u)⁻¹ i) := by
  have hg : (π g)⁻¹ i = i := by
    apply (π g).injective
    simpa using hfix.symm
  have hg' : (π g)⁻¹ ((π u)⁻¹ i) = (π u)⁻¹ i := by
    apply (π g).injective
    simpa using hfix'.symm
  simp only [hmul, map_mul, map_inv, mul_inv_rev, Equiv.Perm.mul_apply, inv_inv]
  rw [hg, hfix']
  simp only [inverse_value π s hone hmul]
  have hs : π g ((π u).symm i) = (π u).symm i := hfix'
  simp [hs] <;> abel

noncomputable def commutator_in_kernel (g u : G)
    (hcomm : Commute (π g) (π u)) :
    g * u * g⁻¹ * u⁻¹ ∈ π.ker := by
  rw [MonoidHom.mem_ker]
  simp only [map_mul, map_inv]
  rw [hcomm.eq]
  simp [mul_assoc]

noncomputable def commutator_in_subgroup (H : Subgroup G) (g u : G)
    (hg : g ∈ H) (hu : u ∈ H) : g * u * g⁻¹ * u⁻¹ ∈ H :=
  H.mul_mem (H.mul_mem (H.mul_mem hg hu) (H.inv_mem hg)) (H.inv_mem hu)

end PCFSignCocycle

namespace PCFKernelSigns
open scoped Classical BigOperators
abbrev F2 := ZMod 2
variable {G I : Type*} [Group G]

def kernelSigns (π : G →* Equiv.Perm I) (s : G → I → F2)
    (hone : ∀ i, s 1 i = 0)
    (hmul : ∀ g h i, s (g * h) i = s g i + s h ((π g)⁻¹ i))
    (H : Subgroup G) : AddSubgroup (I → F2) where
  carrier v := ∃ g ∈ H, π g = 1 ∧ s g = v
  zero_mem' := ⟨1, H.one_mem, map_one π, funext hone⟩
  add_mem' := by
    rintro v w ⟨g, hg, hπg, rfl⟩ ⟨h, hh, hπh, rfl⟩
    refine ⟨g * h, H.mul_mem hg hh, by rw [map_mul, hπg, hπh, one_mul], ?_⟩
    funext i
    change s (g * h) i = s g i + s h i
    simpa only [hπg, inv_one, Equiv.Perm.one_apply] using hmul g h i
  neg_mem' := by
    rintro v ⟨g, hg, hπg, rfl⟩
    refine ⟨g⁻¹, H.inv_mem hg, by rw [map_inv, hπg, inv_one], ?_⟩
    funext i
    change s g⁻¹ i = -s g i
    simpa only [hπg, Equiv.Perm.one_apply] using
      PCFSignCocycle.inverse_value π s hone hmul g i

noncomputable def conjugate_value (π : G →* Equiv.Perm I) (s : G → I → F2)
    (hone : ∀ i, s 1 i = 0)
    (hmul : ∀ g h i, s (g * h) i = s g i + s h ((π g)⁻¹ i))
    (u k : G) (hk : π k = 1) (i : I) :
    s (u * k * u⁻¹) i = s k ((π u)⁻¹ i) := by
  simp only [hmul, map_mul, hk, mul_one]
  rw [PCFSignCocycle.inverse_value π s hone hmul]
  simp only [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  abel

noncomputable def kernelSigns_precompose (π : G →* Equiv.Perm I) (s : G → I → F2)
    (hone : ∀ i, s 1 i = 0)
    (hmul : ∀ g h i, s (g * h) i = s g i + s h ((π g)⁻¹ i))
    (H : Subgroup G) (u : G) (hu : u ∈ H) (v : I → F2)
    (hv : v ∈ kernelSigns π s hone hmul H) :
    (fun i => v (π u i)) ∈ kernelSigns π s hone hmul H := by
  obtain ⟨k, hk, hπk, rfl⟩ := hv
  refine ⟨u⁻¹ * k * u, H.mul_mem (H.mul_mem (H.inv_mem hu) hk) hu, ?_, ?_⟩
  · simp only [map_mul, map_inv, hπk, mul_one, inv_mul_cancel]
  · funext i
    simpa only [map_inv, inv_inv] using
      conjugate_value π s hone hmul u⁻¹ k hπk i

noncomputable def difference_nonconstant (v : Fin 3 → F2) (hv : ∃ i j, v i ≠ v j) :
    ∃ i j, v i - v (PCFWavelet.rot.symm i) ≠
      v j - v (PCFWavelet.rot.symm j) := by
  have hf : ∀ v : Fin 3 → F2, (∃ i j, v i ≠ v j) →
      ∃ i j, v i - v (PCFWavelet.rot.symm i) ≠
        v j - v (PCFWavelet.rot.symm j) := by decide
  exact hf v hv

section Triple
variable {B : Type*} [DecidableEq B] [Fintype B]
variable (π : G →* Equiv.Perm (B × Fin 3)) (s : G → B × Fin 3 → F2)
variable (hone : ∀ i, s 1 i = 0)
variable (hmul : ∀ g h i, s (g * h) i = s g i + s h ((π g)⁻¹ i))
variable (H : Subgroup G)

def IsTripleRotation (b : B) (u : G) : Prop :=
  ∀ p : B × Fin 3, π u p = if p.1 = b then (b, PCFWavelet.rot p.2) else p

noncomputable def tripleRotation_inverse (b : B) (u : G) (hu : IsTripleRotation π b u)
    (i : Fin 3) : (π u)⁻¹ (b, i) = (b, PCFWavelet.rot.symm i) := by
  apply (π u).injective
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  rw [hu (b, PCFWavelet.rot.symm i)]
  simp

noncomputable def tripleRotation_commutes (b : B) (u g : G) (hu : IsTripleRotation π b u)
    (hg : ∀ i : Fin 3, π g (b, i) = (b, i)) : Commute (π g) (π u) := by
  apply Equiv.Perm.Disjoint.commute
  rintro ⟨c, i⟩
  by_cases hc : c = b
  · subst c
    exact Or.inl (hg i)
  · right
    simpa only [Prod.fst, if_neg hc] using hu (c, i)

noncomputable def triple_augmentation
    (hrot : ∀ b, ∃ u ∈ H, IsTripleRotation π b u)
    (hwit : ∀ b, ∃ g ∈ H, (∀ i : Fin 3, π g (b, i) = (b, i)) ∧
      ∃ i j, s g (b, i) ≠ s g (b, j)) :
    ∀ v : B × Fin 3 → F2, (∀ b, ∑ i, v (b, i) = 0) →
      v ∈ kernelSigns π s hone hmul H := by
  let S := kernelSigns π s hone hmul H
  apply PCFWavelet.contains_triple_augmentation S
  · intro b v hv
    obtain ⟨u, hu, hurot⟩ := hrot b
    have h := kernelSigns_precompose π s hone hmul H u hu v hv
    have heq : (fun i => v (π u i)) = PCFWavelet.rotateAt b v := by
      funext p
      rcases p with ⟨c, i⟩
      by_cases hc : c = b
      · subst c
        rw [hurot (b, i)]
        simp [PCFWavelet.rotateAt]
      · rw [hurot (c, i)]
        simp [PCFWavelet.rotateAt, hc]
    exact heq ▸ h
  · intro b
    obtain ⟨g, hg, hgfix, i, j, hnon⟩ := hwit b
    obtain ⟨u, hu, hurot⟩ := hrot b
    let c := g * u * g⁻¹ * u⁻¹
    have hcH : c ∈ H := PCFSignCocycle.commutator_in_subgroup H g u hg hu
    have hcπ : π c = 1 := PCFSignCocycle.commutator_in_kernel π g u
      (tripleRotation_commutes π b u g hurot hgfix)
    have hvalue (q : Fin 3) : s c (b, q) = s g (b, q) - s g (b, PCFWavelet.rot.symm q) := by
      have hf := hgfix (PCFWavelet.rot.symm q)
      rw [← tripleRotation_inverse π b u hurot q] at hf
      simpa only [c, tripleRotation_inverse π b u hurot q] using
        PCFSignCocycle.commutator_value π s hone hmul g u (b, q) (hgfix q) hf
    obtain ⟨i, j, hij⟩ := difference_nonconstant (fun q => s g (b, q)) ⟨i, j, hnon⟩
    refine ⟨s c, ⟨c, hcH, hcπ, rfl⟩, i, j, ?_⟩
    rw [hvalue, hvalue]
    exact hij

end Triple
end PCFKernelSigns

namespace PCFKernelSigns
open scoped Classical BigOperators
variable {G B : Type*} [Group G] [DecidableEq B] [Fintype B]
variable (π : G →* Equiv.Perm ((B × Fin 3) × Fin 3))
variable (s : G → (B × Fin 3) × Fin 3 → F2)
variable (hone : ∀ i, s 1 i = 0)
variable (hmul : ∀ g h i, s (g * h) i = s g i + s h ((π g)⁻¹ i))
variable (H : Subgroup G)

end PCFKernelSigns

namespace PCFActualEven
open scoped Classical BigOperators
abbrev S3 := Equiv.Perm (Fin 3)
abbrev F2 := ZMod 2
variable {I B : Type*} [DecidableEq I] [DecidableEq B] [Fintype B]

def pairMask (a b : I) : I → F2 :=
  fun c => (if c = a then 1 else 0) + (if c = b then 1 else 0)

noncomputable def pairMask_zero_iff (a b : I) (hab : a ≠ b) (c : I) :
    pairMask a b c = 0 ↔ c ≠ a ∧ c ≠ b := by
  by_cases ha : c = a
  · subst c
    simp [pairMask, hab]
  · by_cases hb : c = b
    · subst c
      simp [pairMask, hab.symm]
    · simp [pairMask, ha, hb]

noncomputable def pairMask_triple_sum (b : B) (i j : Fin 3) (c : B) :
    (∑ k : Fin 3, pairMask (b, i) (b, j) (c, k)) = 0 := by
  by_cases hc : c = b
  · subst c
    norm_num [pairMask, Finset.sum_add_distrib] <;> decide
  · simp [pairMask, Prod.mk.injEq, hc]

noncomputable def contains_all_even_of_triple_signs
    (K : Subgroup ((B × Fin 3) → S3)) (p : (B × Fin 3) → S3)
    (hp : p ∈ K) (heven : ∀ i, Equiv.Perm.sign (p i) = 1) (hne : ∀ i, p i ≠ 1)
    (haug : ∀ v : B × Fin 3 → F2, (∀ b, ∑ i, v (b, i) = 0) →
      ∃ q ∈ K, ∀ i, Equiv.Perm.sign (q i) = 1 ↔ v i = 0) :
    ∀ r : (B × Fin 3) → S3, (∀ i, Equiv.Perm.sign (r i) = 1) → r ∈ K := by
  have hmask (b : B) (i j : Fin 3) (hij : i ≠ j) :
      ∃ q ∈ K, ∀ c, Equiv.Perm.sign (q c) = 1 ↔ c ≠ (b, i) ∧ c ≠ (b, j) := by
    obtain ⟨q, hq, hqsg⟩ := haug (pairMask (b, i) (b, j)) (pairMask_triple_sum b i j)
    refine ⟨q, hq, fun c => (hqsg c).trans ?_⟩
    apply pairMask_zero_iff
    exact fun h => hij (congrArg Prod.snd h)
  apply PCFTriadKernel.contains_all_even K p hp heven hne
  rintro ⟨b, i⟩
  have ht : ∀ i : Fin 3, ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by decide
  obtain ⟨j, k, hij, hik, hjk⟩ := ht i
  refine ⟨(b, j), (b, k), ?_, ?_, ?_, ?_⟩
  · exact fun h => hij (congrArg Prod.snd h)
  · exact fun h => hik (congrArg Prod.snd h)
  · exact fun h => hjk (congrArg Prod.snd h)
  · intro a c hpair
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hmask b i j hij
    · exact hmask b i k hik
    · exact hmask b j k hjk

noncomputable def contains_of_even_and_sign (K L : Subgroup (I → S3))
    (heven : ∀ r : I → S3, (∀ i, Equiv.Perm.sign (r i) = 1) → r ∈ K)
    (hsign : ∀ r ∈ L, ∃ q ∈ K, ∀ i, Equiv.Perm.sign (q i) = Equiv.Perm.sign (r i)) :
    L ≤ K := by
  intro r hr
  obtain ⟨q, hq, hqsign⟩ := hsign r hr
  have hdiff : r * q⁻¹ ∈ K := heven _ (by
    intro i
    change Equiv.Perm.sign (r i * (q i)⁻¹) = 1
    rw [map_mul, map_inv, hqsign i, mul_inv_cancel])
  have hmem := K.mul_mem hdiff hq
  simpa only [inv_mul_cancel_right] using hmem

end PCFActualEven

namespace PCFLocalBranches
open Polynomial
open scoped Classical BigOperators

noncomputable def psFiber {K : Type*} [Field K] (P : K[X]) (p : K) (N : ℕ) :
    (PowerSeries K)[X] := P.map PowerSeries.C - C (PowerSeries.C p + PowerSeries.X ^ N)

noncomputable def psFiber_degree {K : Type*} [Field K] (P : K[X]) (p : K) (N : ℕ) :
    (psFiber P p N).natDegree = P.natDegree := by
  unfold psFiber
  rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_map]

noncomputable def psFiber_ne_zero {K : Type*} [Field K] (P : K[X]) (hP : P.natDegree ≠ 0)
    (p : K) (N : ℕ) : psFiber P p N ≠ 0 := by
  intro h
  apply hP
  rw [← psFiber_degree P p N, h]
  rfl

noncomputable def mem_psFiber {K : Type*} [Field K] (P : K[X]) (hP : P.natDegree ≠ 0)
    (p : K) (N : ℕ) (z : PowerSeries K) :
    z ∈ (psFiber P p N).rootSet (PowerSeries K) ↔
      (P.map PowerSeries.C).eval z = PowerSeries.C p + PowerSeries.X ^ N := by
  rw [Polynomial.mem_rootSet_of_ne (psFiber_ne_zero P hP p N)]
  simp [psFiber, Polynomial.aeval_def, sub_eq_zero]

noncomputable def rescale_fixes_psParameter {K : Type*} [Field K] (p : K) (N : ℕ)
    (u : Kˣ) (hu : (u : K) ^ N = 1) :
    PowerSeries.rescale (u : K) (PowerSeries.C p + PowerSeries.X ^ N) =
      PowerSeries.C p + PowerSeries.X ^ N := by
  rw [map_add, show PowerSeries.rescale (u : K) (PowerSeries.C p) = PowerSeries.C p from
    (rescaleEquiv u).commutes p,
    map_pow, PowerSeries.rescale_X, mul_pow, ← map_pow, hu, map_one, one_mul]

noncomputable def psRootRotation {K : Type*} [Field K] (P : K[X]) (hP : P.natDegree ≠ 0)
    (p : K) (N : ℕ) (u : Kˣ) (hu : (u : K) ^ N = 1) :
    Equiv.Perm ((psFiber P p N).rootSet (PowerSeries K)) :=
  Equiv.Perm.subtypePerm (rescaleEquiv u).toEquiv (by
    intro z
    rw [mem_psFiber P hP p N, mem_psFiber P hP p N]
    constructor
    · intro hz
      change (P.map PowerSeries.C).eval (PowerSeries.rescale (u : K) z) =
        PowerSeries.C p + PowerSeries.X ^ N at hz
      apply (rescaleEquiv u).injective
      change PowerSeries.rescale (u : K) ((P.map PowerSeries.C).eval z) =
        PowerSeries.rescale (u : K) (PowerSeries.C p + PowerSeries.X ^ N)
      rw [rescale_eval_constant_polynomial, hz, rescale_fixes_psParameter p N u hu]
    · exact rotated_polynomial_root P u z p N hu)

noncomputable def psRootRotation_val {K : Type*} [Field K] (P : K[X]) (hP : P.natDegree ≠ 0)
    (p : K) (N : ℕ) (u : Kˣ) (hu : (u : K) ^ N = 1)
    (x : (psFiber P p N).rootSet (PowerSeries K)) :
    (psRootRotation P hP p N u hu x).val = PowerSeries.rescale (u : K) x.val := rfl

noncomputable def psRootRotation_pow_val {K : Type*} [Field K] (P : K[X]) (hP : P.natDegree ≠ 0)
    (p : K) (N : ℕ) (u : Kˣ) (hu : (u : K) ^ N = 1)
    (x : (psFiber P p N).rootSet (PowerSeries K)) (l : ℕ) :
    ((psRootRotation P hP p N u hu ^ l) x).val =
      PowerSeries.rescale (↑(u ^ l) : K) x.val := by
  induction l with
  | zero => simp [PowerSeries.rescale_one]
  | succ l ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, psRootRotation_val, ih,
      PowerSeries.rescale_rescale, pow_succ, Units.val_mul]

noncomputable def psRootRotation_center {K : Type*} [Field K] (P : K[X]) (hP : P.natDegree ≠ 0)
    (p : K) (N : ℕ) (u : Kˣ) (hu : (u : K) ^ N = 1)
    (x : (psFiber P p N).rootSet (PowerSeries K)) :
    PowerSeries.constantCoeff (psRootRotation P hP p N u hu x).val =
      PowerSeries.constantCoeff x.val := by
  rw [psRootRotation_val, constantCoeff_rescale_eq]

noncomputable def psRootArray {K I : Type*} [Field K]
    (P : K[X]) (hP : P.natDegree ≠ 0) (p : K) (N : ℕ)
    (z : I → PowerSeries K) (e : I → ℕ)
    (hz : ∀ i, (P.map PowerSeries.C).eval (z i) = PowerSeries.C p + PowerSeries.X ^ N)
    (u : Kˣ) (hu : (u : K) ^ N = 1) :
    (Σ i, Fin (e i)) → (psFiber P p N).rootSet (PowerSeries K) :=
  fun a => ⟨localOrbitRoot z e u a,
    (mem_psFiber P hP p N _).mpr (localOrbitRoot_eval P p z e N hz u hu a)⟩

noncomputable def psRootArray_bijective {K I : Type*} [Field K] [Fintype I]
    (P : K[X]) (hP : P.natDegree ≠ 0) (p : K) (N : ℕ)
    (z : I → PowerSeries K) (e m : I → ℕ)
    (center : I → K) (hc : Function.Injective center)
    (he : ∀ i, e i ≠ 0) (hm : ∀ i, m i ≠ 0) (hmul : ∀ i, m i * e i = N)
    (hz : ∀ i, PowerSeries.constantCoeff (z i) = center i)
    (hlead : ∀ i, PowerSeries.coeff (m i) (z i) ≠ 0)
    (hroot : ∀ i, (P.map PowerSeries.C).eval (z i) = PowerSeries.C p + PowerSeries.X ^ N)
    (hsum : ∑ i, e i = P.natDegree) (u : Kˣ) (hu : IsPrimitiveRoot (u : K) N) :
    Function.Bijective (psRootArray P hP p N z e hroot u hu.pow_eq_one) := by
  let A := psRootArray P hP p N z e hroot u hu.pow_eq_one
  have hinj : Function.Injective A := by
    intro a b hab
    apply localOrbitRoot_injective z e m N center hc he hm hmul hz hlead u hu
    exact congrArg Subtype.val hab
  have hsource : Fintype.card (Σ i, Fin (e i)) = P.natDegree := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using hsum
  have htarget : Fintype.card ((psFiber P p N).rootSet (PowerSeries K)) ≤ P.natDegree := by
    have ht := Polynomial.ncard_rootSet_le (psFiber P p N) (PowerSeries K)
    simpa only [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, psFiber_degree] using ht
  have hcard := Fintype.card_le_of_injective A hinj
  apply (Fintype.bijective_iff_injective_and_card A).mpr
  exact ⟨hinj, by omega⟩

noncomputable def centerFiberEquiv {I X K : Type*} (e : I → ℕ)
    (center : I → K) (hc : Function.Injective center) (C : X → K)
    (A : (Σ i, Fin (e i)) → X) (hA : Function.Bijective A)
    (hcenter : ∀ a, C (A a) = center a.1) (i : I) :
    Fin (e i) ≃ {x : X // C x = center i} := by
  let f : Fin (e i) → {x : X // C x = center i} := fun j => ⟨A ⟨i, j⟩, hcenter ⟨i, j⟩⟩
  apply Equiv.ofBijective f
  constructor
  · intro j k hjk
    have hsig := hA.injective (congrArg Subtype.val hjk)
    simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using hsig
  · intro x
    obtain ⟨⟨j, l⟩, hj⟩ := hA.surjective x.val
    have hji : j = i := hc (by rw [← hcenter ⟨j, l⟩, hj]; exact x.property)
    subst j
    refine ⟨l, ?_⟩
    apply Subtype.ext
    exact hj

end PCFLocalBranches

namespace PCFLocalBranches
open Polynomial
open scoped Classical BigOperators

noncomputable def cycleOn_of_surjective_local_orbit {α : Type*}
    (p : Equiv.Perm α) (S : Set α) (hbij : Set.BijOn p S S)
    (x : α) (hx : x ∈ S)
    (horbit : ∀ y ∈ S, ∃ n : ℕ, (p ^ n) x = y) : p.IsCycleOn S := by
  refine ⟨hbij, ?_⟩
  intro y hy z hz
  obtain ⟨i, hi⟩ := horbit y hy
  obtain ⟨j, hj⟩ := horbit z hz
  refine ⟨(j : ℤ) - i, ?_⟩
  rw [← hi, ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add,
    sub_add_cancel, zpow_natCast, hj]

section CenterChart
variable {K I : Type*} [Field K] [Fintype I]
variable (P : K[X]) (hP : P.natDegree ≠ 0) (p : K) (N : ℕ)
variable (z : I → PowerSeries K) (e m : I → ℕ)
variable (center : I → K) (hc : Function.Injective center)
variable (he : ∀ i, e i ≠ 0) (hm : ∀ i, m i ≠ 0)
variable (hmul : ∀ i, m i * e i = N)
variable (hz : ∀ i, PowerSeries.constantCoeff (z i) = center i)
variable (hlead : ∀ i, PowerSeries.coeff (m i) (z i) ≠ 0)
variable (hroot : ∀ i, (P.map PowerSeries.C).eval (z i) =
  PowerSeries.C p + PowerSeries.X ^ N)
variable (hsum : ∑ i, e i = P.natDegree)
variable (u : Kˣ) (hu : IsPrimitiveRoot (u : K) N)
include hP hc he hm hmul hz hlead hroot hsum hu

noncomputable def card_psCenterFiber (i : I) :
    Nat.card {x : (psFiber P p N).rootSet (PowerSeries K) //
      PowerSeries.constantCoeff x.val = center i} = e i := by
  let A := psRootArray P hP p N z e hroot u hu.pow_eq_one
  have hA : Function.Bijective A := psRootArray_bijective
    P hP p N z e m center hc he hm hmul hz hlead hroot hsum u hu
  have hcenter (a : Σ i, Fin (e i)) :
      PowerSeries.constantCoeff (A a).val = center a.1 := by
    simp only [A, psRootArray, localOrbitRoot, constantCoeff_rescale_eq, hz]
  calc
    _ = Nat.card (Fin (e i)) := (Nat.card_congr (centerFiberEquiv e center hc
      (fun x : (psFiber P p N).rootSet (PowerSeries K) =>
        PowerSeries.constantCoeff x.val) A hA hcenter i)).symm
    _ = e i := Nat.card_fin (e i)

noncomputable def psRootRotation_centerCycle (i : I) :
    (psRootRotation P hP p N u hu.pow_eq_one).IsCycleOn
      {x | PowerSeries.constantCoeff x.val = center i} := by
  let R := psRootRotation P hP p N u hu.pow_eq_one
  let S : Set ((psFiber P p N).rootSet (PowerSeries K)) :=
    {x | PowerSeries.constantCoeff x.val = center i}
  let A := psRootArray P hP p N z e hroot u hu.pow_eq_one
  have hA : Function.Bijective A := psRootArray_bijective
    P hP p N z e m center hc he hm hmul hz hlead hroot hsum u hu
  have hcenter (a : Σ i, Fin (e i)) :
      PowerSeries.constantCoeff (A a).val = center a.1 := by
    simp only [A, psRootArray, localOrbitRoot, constantCoeff_rescale_eq, hz]
  have hpreserve (x : (psFiber P p N).rootSet (PowerSeries K)) :
      R x ∈ S ↔ x ∈ S := by
    change PowerSeries.constantCoeff (R x).val = center i ↔
      PowerSeries.constantCoeff x.val = center i
    rw [psRootRotation_center P hP p N u hu.pow_eq_one]
  have hbij : Set.BijOn R S S := by
    refine ⟨fun x hx => (hpreserve x).mpr hx, R.injective.injOn, ?_⟩
    intro y hy
    refine ⟨R.symm y, ?_, R.apply_symm_apply y⟩
    apply (hpreserve (R.symm y)).mp
    simpa only [Equiv.apply_symm_apply] using hy
  let x₀ : (psFiber P p N).rootSet (PowerSeries K) :=
    ⟨z i, (mem_psFiber P hP p N _).mpr (hroot i)⟩
  apply cycleOn_of_surjective_local_orbit R S hbij x₀ (hz i)
  intro y hy
  obtain ⟨⟨j, l⟩, hj⟩ := hA.surjective y
  have hji : j = i := hc (by rw [← hcenter ⟨j, l⟩, hj]; exact hy)
  subst j
  refine ⟨l.val, ?_⟩
  apply Subtype.ext
  rw [psRootRotation_pow_val P hP p N u hu.pow_eq_one]
  exact congrArg Subtype.val hj

end CenterChart

end PCFLocalBranches

namespace PCFLocalBranches
open Polynomial
open scoped Classical BigOperators

noncomputable def psCenterCycles_of_multiplicities_dvd {K : Type*}
    [Field K] [CharZero K] [IsAlgClosed K]
    (P : K[X]) (hP : P.natDegree ≠ 0) (p : K) (N : ℕ) (hN : N ≠ 0)
    (hdiv : ∀ x : (P - C p).roots.toFinset,
      (P - C p).rootMultiplicity (x : K) ∣ N)
    (u : Kˣ) (hu : IsPrimitiveRoot (u : K) N) :
    ∀ x ∈ (P - C p).roots.toFinset,
      Nat.card {z : (psFiber P p N).rootSet (PowerSeries K) //
          PowerSeries.constantCoeff z.val = x} = (P - C p).rootMultiplicity x ∧
      (psRootRotation P hP p N u hu.pow_eq_one).IsCycleOn
        {z | PowerSeries.constantCoeff z.val = x} := by
  let Q := P - C p
  have hQ : Q ≠ 0 := by
    intro h
    apply hP
    calc
      P.natDegree = Q.natDegree := by simp [Q]
      _ = 0 := by rw [h]; rfl
  let S : Finset K := Q.roots.toFinset
  let e : S → ℕ := fun i => Q.rootMultiplicity (i : K)
  have hepos (i : S) : 0 < e i := by
    apply (Polynomial.rootMultiplicity_pos hQ).mpr
    exact (Q.mem_roots hQ).mp (Multiset.mem_toFinset.mp i.property)
  let m : S → ℕ := fun i => N / e i
  have hm (i : S) : m i ≠ 0 :=
    Nat.ne_of_gt (Nat.div_pos
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (hdiv i)) (hepos i))
  have hmul (i : S) : m i * e i = N := Nat.div_mul_cancel (hdiv i)
  have hfactor (i : S) := local_factor_of_rootMultiplicity P p i hQ
  choose R hfactor hR using hfactor
  have hlocal (i : S) := exists_local_root_with_leading_coefficient P (R i) i p
    (e i) (m i) (Nat.ne_of_gt (hepos i)) (hm i) (hfactor i) (hR i)
  choose z hz hlead hroot using hlocal
  have hroot' (i : S) : (P.map PowerSeries.C).eval (z i) =
      PowerSeries.C p + PowerSeries.X ^ N := by
    simpa only [hmul i] using hroot i
  have hsum : ∑ i : S, e i = P.natDegree := by
    simpa [e, S, Q] using sum_rootMultiplicities Q
  intro x hx
  let i : S := ⟨x, hx⟩
  constructor
  · exact card_psCenterFiber P hP p N z e m (fun i : S => (i : K))
      Subtype.val_injective (fun i => Nat.ne_of_gt (hepos i)) hm hmul hz hlead
      hroot' hsum u hu i
  · exact psRootRotation_centerCycle P hP p N z e m (fun i : S => (i : K))
      Subtype.val_injective (fun i => Nat.ne_of_gt (hepos i)) hm hmul hz hlead
      hroot' hsum u hu i

end PCFLocalBranches

namespace PCFSylow
open scoped Classical

noncomputable def exists_sylow_le_of_full_prime_power {G : Type*} [Group G] [Finite G]
    (p m : ℕ) [Fact p.Prime] (S : Sylow p G) (hS : Nat.card S = p ^ m)
    (H : Subgroup G) (hH : p ^ m ∣ Nat.card H) :
    ∃ Q : Sylow p G, (Q : Subgroup G) ≤ H := by
  let P : Sylow p H := Classical.choice inferInstance
  obtain ⟨Q, hQ⟩ := P.exists_comap_subtype_eq
  have hQcard : Nat.card Q = p ^ m := by
    rw [Q.card_eq_multiplicity, ← S.card_eq_multiplicity, hS]
  let f : P → Q := fun x => ⟨x.val.val, by
    change x.val ∈ (Q : Subgroup G).comap H.subtype
    rw [hQ]
    exact x.property⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : Q => z.val) h
  have hdiv : p ^ m ∣ Nat.card P := P.pow_dvd_card_of_pow_dvd_card hH
  have hle : Nat.card Q ≤ Nat.card P := by
    rw [hQcard]
    exact Nat.le_of_dvd Nat.card_pos hdiv
  have hsurj := (hf.bijective_of_nat_card_le hle).surjective
  refine ⟨Q, ?_⟩
  intro x hx
  obtain ⟨y, hy⟩ := hsurj ⟨x, hx⟩
  have hval : y.val.val = x := congrArg (fun z : Q => z.val) hy
  exact hval ▸ y.val.property

noncomputable def exists_conjugate_le_of_full_prime_power {G : Type*} [Group G] [Finite G]
    (p m : ℕ) [Fact p.Prime] (S : Sylow p G) (hS : Nat.card S = p ^ m)
    (H : Subgroup G) (hH : p ^ m ∣ Nat.card H) :
    ∃ g : G, ((g • S : Sylow p G) : Subgroup G) ≤ H := by
  obtain ⟨Q, hQ⟩ := exists_sylow_le_of_full_prime_power p m S hS H hH
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G S Q
  exact ⟨g, by rw [hg]; exact hQ⟩

end PCFSylow

namespace PCFCyclicFibers
open Equiv
open scoped Classical

noncomputable def bijOn_univ (p : Equiv.Perm α) : Set.BijOn p Set.univ Set.univ :=
  ⟨fun _ _ => Set.mem_univ _, p.injective.injOn,
    fun y _ => ⟨p.symm y, Set.mem_univ _, p.apply_symm_apply y⟩⟩

noncomputable def cycleOn_univ_of_surjective_orbit {α : Type*} (p : Equiv.Perm α) (x : α)
    (horbit : Function.Surjective (fun i : ℕ => (p ^ i) x)) : p.IsCycleOn Set.univ := by
  refine ⟨bijOn_univ p, ?_⟩
  intro y _ z _
  obtain ⟨i, hi⟩ := horbit y
  obtain ⟨j, hj⟩ := horbit z
  change (p ^ i) x = y at hi
  change (p ^ j) x = z at hj
  refine ⟨(j : ℤ) - i, ?_⟩
  rw [← hi, ← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add, sub_add_cancel,
    zpow_natCast, hj]

noncomputable def cycleOn_univ_of_injective_finite_orbit {α : Type*} [Fintype α]
    (p : Equiv.Perm α) (x : α) (d : ℕ) (hcard : d = Fintype.card α)
    (horbit : Function.Injective (fun i : Fin d => (p ^ i.val) x)) : p.IsCycleOn Set.univ := by
  have hbij : Function.Bijective (fun i : Fin d => (p ^ i.val) x) :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨horbit, by simpa only [Fintype.card_fin] using hcard⟩
  apply cycleOn_univ_of_surjective_orbit p x
  intro y
  obtain ⟨i, hi⟩ := hbij.surjective y
  exact ⟨i.val, hi⟩

noncomputable def equivariant_pow {α β : Type*} (p : Equiv.Perm α) (q : Equiv.Perm β)
    (r : α → β) (hr : ∀ x, r (p x) = q (r x)) (n : ℕ) (x : α) :
    r ((p ^ n) x) = (q ^ n) (r x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    change r (p ((p ^ n) x)) = q ((q ^ n) (r x))
    rw [hr, ih]

noncomputable def cycleOn_univ_quotient {α β : Type*} [Fintype α]
    (p : Equiv.Perm α) (q : Equiv.Perm β) (r : α → β)
    (hp : p.IsCycleOn Set.univ) (hsurj : Function.Surjective r)
    (hr : ∀ x, r (p x) = q (r x)) : q.IsCycleOn Set.univ := by
  refine ⟨bijOn_univ q, ?_⟩
  intro y _ z _
  obtain ⟨a, rfl⟩ := hsurj y
  obtain ⟨b, rfl⟩ := hsurj z
  have hp' : p.IsCycleOn (Finset.univ : Finset α) := by simpa using hp
  obtain ⟨n, _, hn⟩ := hp'.exists_pow_eq (Finset.mem_univ a) (Finset.mem_univ b)
  refine ⟨(n : ℤ), ?_⟩
  rw [zpow_natCast, ← equivariant_pow p q r hr n a, hn]

noncomputable def cycleOn_univ_pow_card {α : Type*} [Fintype α]
    (p : Equiv.Perm α) (hp : p.IsCycleOn Set.univ) : p ^ Fintype.card α = 1 := by
  have hp' : p.IsCycleOn (Finset.univ : Finset α) := by simpa using hp
  ext x
  simpa only [Finset.card_univ, Equiv.Perm.one_apply] using
    hp'.pow_card_apply (Finset.mem_univ x)

noncomputable def return_orbit_surjective {α β : Type*} [Fintype α] [Fintype β]
    (p : Equiv.Perm α) (q : Equiv.Perm β) (r : α → β)
    (hp : p.IsCycleOn Set.univ) (hsurj : Function.Surjective r)
    (hr : ∀ x, r (p x) = q (r x)) (x y : α) (hxy : r x = r y) :
    ∃ n : ℕ, (p ^ (Fintype.card β * n)) x = y := by
  have hp' : p.IsCycleOn (Finset.univ : Finset α) := by simpa using hp
  have hq := cycleOn_univ_quotient p q r hp hsurj hr
  have hq' : q.IsCycleOn (Finset.univ : Finset β) := by simpa using hq
  obtain ⟨n, _, hn⟩ := hp'.exists_pow_eq (Finset.mem_univ x) (Finset.mem_univ y)
  have hfix : (q ^ n) (r x) = r x := by
    rw [← equivariant_pow p q r hr n x, hn, ← hxy]
  have hdiv : Fintype.card β ∣ n := by
    simpa only [Finset.card_univ] using
      (hq'.pow_apply_eq (Finset.mem_univ (r x))).mp hfix
  refine ⟨n / Fintype.card β, ?_⟩
  rw [Nat.mul_comm, Nat.div_mul_cancel hdiv]
  exact hn

noncomputable def ternary_cycle_even_nontrivial (p : Equiv.Perm (Fin 3))
    (hp : p.IsCycleOn Set.univ) : Equiv.Perm.sign p = 1 ∧ p ≠ 1 := by
  have hp' : p.IsCycleOn (Finset.univ : Finset (Fin 3)) := by simpa using hp
  have hfix : ∀ i : Fin 3, p i ≠ i := fun i => hp'.apply_ne (by decide) (Finset.mem_univ i)
  have finite_fact : ∀ p : Equiv.Perm (Fin 3), (∀ i, p i ≠ i) →
      Equiv.Perm.sign p = 1 ∧ p ≠ 1 := by decide
  exact finite_fact p hfix

end PCFCyclicFibers

namespace PCFParity
open scoped Classical BigOperators
abbrev S3 := Equiv.Perm (Fin 3)
abbrev F2 := ZMod 2

noncomputable def parity (p : S3) : F2 := if Equiv.Perm.sign p = 1 then 0 else 1

def rotation : S3 := Equiv.swap 0 1 * Equiv.swap 1 2

noncomputable def decode (v : F2 × Fin 3) : S3 :=
  rotation ^ v.2.val * if v.1 = 0 then 1 else Equiv.swap 0 1

noncomputable def decode_bijective : Function.Bijective decode := by decide

noncomputable def parity_decode (v : F2 × Fin 3) : parity (decode v) = v.1 := by
  have finite_fact : ∀ v : F2 × Fin 3, parity (decode v) = v.1 := by decide
  exact finite_fact v

noncomputable def decodeEquiv : F2 × Fin 3 ≃ S3 := Equiv.ofBijective decode decode_bijective
noncomputable def bitPhaseEquiv : S3 ≃ F2 × Fin 3 := decodeEquiv.symm

noncomputable def bitPhase_bit (p : S3) : (bitPhaseEquiv p).1 = parity p := by
  have h := parity_decode (bitPhaseEquiv p)
  change parity (decodeEquiv (decodeEquiv.symm p)) = (bitPhaseEquiv p).1 at h
  rw [Equiv.apply_symm_apply] at h
  exact h.symm

abbrev Fiber (m : ℕ) (b : F2) :=
  {v : Fin (m + 1) → S3 // ∑ i, parity (v i) = b}

noncomputable def parityFiberEquiv (m : ℕ) (b : F2) :
    Fiber m b ≃ Fin 3 × (Fin m → S3) where
  toFun v := ((bitPhaseEquiv (v.val 0)).2, Fin.tail v.val)
  invFun p :=
    ⟨Fin.cons (bitPhaseEquiv.symm (b - ∑ i, parity (p.2 i), p.1)) p.2, by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [← bitPhase_bit, Equiv.apply_symm_apply]
      simp⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · change bitPhaseEquiv.symm
        (b - ∑ j : Fin m, parity (v.val j.succ), (bitPhaseEquiv (v.val 0)).2) = v.val 0
      have hs : parity (v.val 0) + ∑ j : Fin m, parity (v.val j.succ) = b := by
        simpa only [Fin.sum_univ_succ] using v.property
      have hb : b - ∑ j : Fin m, parity (v.val j.succ) = parity (v.val 0) :=
        (eq_sub_iff_add_eq.mpr hs).symm
      rw [hb, ← bitPhase_bit]
      exact bitPhaseEquiv.symm_apply_apply (v.val 0)
    · simp [Fin.tail]
  right_inv p := by
    rcases p with ⟨j, v⟩
    apply Prod.ext
    · simp
    · funext i; simp

noncomputable def card_parityFiber (m : ℕ) (b : F2) : Nat.card (Fiber m b) = 3 * 6 ^ m := by
  rw [Nat.card_congr (parityFiberEquiv m b)]
  have hcard : Fintype.card S3 = 6 := by decide
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fun, hcard]

end PCFParity

namespace PCFTreeKernel
open PCFTree
open scoped Classical

noncomputable def tupleKernel (n : ℕ) (H : Subgroup (Aut (n + 1))) :
    Subgroup (Word n → Equiv.Perm (Fin 3)) :=
  (H.comap (parent n).ker.subtype).map (lastKernelHom n)

noncomputable def mem_tupleKernel (n : ℕ) (H : Subgroup (Aut (n + 1)))
    (r : Word n → Equiv.Perm (Fin 3)) : r ∈ tupleKernel n H ↔
    ∃ g ∈ H, parent n g = 1 ∧ (fun v => localPerm g (d := n) le_rfl v) = r := by
  constructor
  · rintro ⟨g, hg, hr⟩
    exact ⟨g.val, hg, g.property, hr⟩
  · rintro ⟨g, hg, hp, hr⟩
    exact ⟨⟨g, hp⟩, hg, hr⟩

noncomputable def parent_eq_one_iff_level {n : ℕ} (g : Aut (n + 1)) :
    parent n g = 1 ↔ atLevel g n (by omega) = 1 := by
  constructor
  · intro h
    rw [← atLevel_parent g n le_rfl, h]
    rfl
  · intro h
    apply top_determines n
    simpa only [atLevel_parent, atLevel_one] using h

noncomputable def kernel_pow_snoc {n : ℕ} (g : (parent n).ker)
    (k : ℕ) (v : Word n) (i : Fin 3) :
    atLevel (g.val ^ k) (n + 1) le_rfl (Fin.snoc v i) =
      Fin.snoc v (((lastKernelHom n g) v ^ k) i) := by
  rw [action_on_snoc]
  have hparent : parent n (g.val ^ k) = 1 := by
    rw [map_pow, g.property, one_pow]
  have hfix : atLevel (g.val ^ k) n (by omega) = 1 :=
    (parent_eq_one_iff_level _).mp hparent
  rw [hfix]
  have hh := congrArg (fun r : Word n → Equiv.Perm (Fin 3) => r v)
    ((lastKernelHom n).map_pow g k)
  change localPerm (g.val ^ k) (d := n) le_rfl v = _ at hh
  rw [hh]
  rfl

noncomputable def full_cycle_kernel_element {n : ℕ} (H : Subgroup (Aut (n + 1)))
    (g : Aut (n + 1)) (hg : g ∈ H)
    (hcycle : (atLevel g (n + 1) le_rfl).IsCycleOn Set.univ) :
    ∃ p ∈ tupleKernel n H, ∀ v : Word n,
      Equiv.Perm.sign (p v) = 1 ∧ p v ≠ 1 := by
  let p := atLevel g (n + 1) le_rfl
  let q := atLevel g n (by omega)
  have hsurj : Function.Surjective (Fin.init : Word (n + 1) → Word n) := by
    intro v
    exact ⟨Fin.snoc v 0, by simp⟩
  have hcomm (w : Word (n + 1)) : Fin.init (p w) = q (Fin.init w) :=
    init_atLevel g le_rfl w
  have hq := PCFCyclicFibers.cycleOn_univ_quotient p q Fin.init hcycle hsurj hcomm
  have hqp : q ^ Fintype.card (Word n) = 1 :=
    PCFCyclicFibers.cycleOn_univ_pow_card q hq
  let k := g ^ Fintype.card (Word n)
  have hkparent : parent n k = 1 := by
    apply (parent_eq_one_iff_level _).mpr
    change levelHom (n + 1) n (by omega) (g ^ Fintype.card (Word n)) = 1
    rw [map_pow]
    exact hqp
  let k₀ : (parent n).ker := ⟨k, hkparent⟩
  refine ⟨lastKernelHom n k₀, ?_, ?_⟩
  · exact (mem_tupleKernel n H _).mpr
      ⟨k, H.pow_mem hg _, hkparent, rfl⟩
  · intro v
    apply PCFCyclicFibers.ternary_cycle_even_nontrivial
    apply PCFCyclicFibers.cycleOn_univ_of_surjective_orbit _ (0 : Fin 3)
    intro i
    obtain ⟨j, hj⟩ := PCFCyclicFibers.return_orbit_surjective p q Fin.init
      hcycle hsurj hcomm (Fin.snoc v 0) (Fin.snoc v i) (by simp)
    refine ⟨j, ?_⟩
    have hpoint : atLevel (k ^ j) (n + 1) le_rfl (Fin.snoc v 0) = Fin.snoc v i := by
      change ((levelHom (n + 1) (n + 1) le_rfl) (k ^ j)) (Fin.snoc v 0) = _
      rw [map_pow]
      change (((levelHom (n + 1) (n + 1) le_rfl)
        (g ^ Fintype.card (Word n))) ^ j) (Fin.snoc v 0) = _
      rw [map_pow, ← pow_mul]
      exact hj
    rw [kernel_pow_snoc k₀ j v 0] at hpoint
    simpa only [Fin.snoc_last] using
      congrArg (fun w : Word (n + 1) => w (Fin.last n)) hpoint

end PCFTreeKernel

namespace PCFCyclicFibers
open scoped Classical

section
variable {α β : Type*} [Fintype α] [Fintype β]
variable (p : Equiv.Perm α) (q : Equiv.Perm β) (r : α → β)
variable (hp : p.IsCycleOn Set.univ) (hsurj : Function.Surjective r)
variable (hr : ∀ x, r (p x) = q (r x))

noncomputable def returnPerm (y : β) : Equiv.Perm {x : α // r x = y} :=
  (p ^ Fintype.card β).subtypePerm (by
    intro x
    rw [equivariant_pow p q r hr, cycleOn_univ_pow_card q
      (cycleOn_univ_quotient p q r hp hsurj hr)]
    rfl)

noncomputable def returnPerm_pow_val (y : β) (x : {x : α // r x = y}) (n : ℕ) :
    ((returnPerm p q r hp hsurj hr y ^ n) x).val =
      (p ^ (Fintype.card β * n)) x.val := by
  simp only [returnPerm, Equiv.Perm.subtypePerm_pow, Equiv.Perm.subtypePerm_apply, pow_mul]

noncomputable def returnPerm_cycle (y : β) :
    (returnPerm p q r hp hsurj hr y).IsCycleOn Set.univ := by
  obtain ⟨x, hx⟩ := hsurj y
  apply cycleOn_univ_of_surjective_orbit _ (⟨x, hx⟩ : {x : α // r x = y})
  intro z
  obtain ⟨n, hn⟩ := return_orbit_surjective p q r hp hsurj hr x z.val
    (hx.trans z.property.symm)
  refine ⟨n, ?_⟩
  apply Subtype.ext
  simpa only [returnPerm_pow_val] using hn

include hp hsurj hr

noncomputable def card_return_fiber (e : ℕ)
    (hcard : Fintype.card α = Fintype.card β * e) (y : β) :
    Fintype.card {x : α // r x = y} = e := by
  obtain ⟨x, hx⟩ := hsurj y
  let z : {x : α // r x = y} := ⟨x, hx⟩
  let R := returnPerm p q r hp hsurj hr y
  have hR : R.IsCycleOn Set.univ := returnPerm_cycle p q r hp hsurj hr y
  letI : Nonempty β := ⟨y⟩
  have hβ : 0 < Fintype.card β := Fintype.card_pos
  have hp' : p.IsCycleOn (Finset.univ : Finset α) := by simpa using hp
  have hR' : R.IsCycleOn
      (Finset.univ : Finset {x : α // r x = y}) := by simpa using hR
  have hperiod (n : ℕ) : (R ^ n) z = z ↔ e ∣ n := by
    rw [Subtype.ext_iff, returnPerm_pow_val p q r hp hsurj hr y z n,
      hp'.pow_apply_eq (Finset.mem_univ x), Finset.card_univ, hcard,
      Nat.mul_dvd_mul_iff_left hβ]
  apply Nat.dvd_antisymm
  · have hefix : (R ^ e) z = z := (hperiod e).mpr dvd_rfl
    simpa only [Finset.card_univ] using
      (hR'.pow_apply_eq (Finset.mem_univ z)).mp hefix
  · apply (hperiod (Fintype.card {x : α // r x = y})).mp
    have h := cycleOn_univ_pow_card R hR
    exact Equiv.congr_fun h z

end
end PCFCyclicFibers

namespace PCFInertiaSign
open scoped Classical
abbrev S3 := Equiv.Perm (Fin 3)

noncomputable def sign_even_iff_eq_one_of_square_one (p : S3) (hp : p ^ 2 = 1) :
    Equiv.Perm.sign p = 1 ↔ p = 1 := by
  have hf : ∀ p : S3, p ^ 2 = 1 → (Equiv.Perm.sign p = 1 ↔ p = 1) := by decide
  exact hf p hp

end PCFInertiaSign

namespace PCFRamification
open Polynomial

noncomputable def rootMultiplicity_sub_eval_eq_one {K : Type*} [Field K] [CharZero K]
    (P : K[X]) (x : K) (hD : P.derivative.eval x ≠ 0) :
    (P - C (P.eval x)).rootMultiplicity x = 1 := by
  let Q := P - C (P.eval x)
  have hroot : Q.IsRoot x := by simp [Q, Polynomial.IsRoot]
  have hQ : Q ≠ 0 := by
    intro h
    have hh := congrArg (fun R : K[X] => R.derivative.eval x) h
    apply hD
    simpa [Q] using hh
  have hpos : 0 < Q.rootMultiplicity x :=
    (Polynomial.rootMultiplicity_pos hQ).mpr hroot
  have hmult : Q.derivative.rootMultiplicity x = Q.rootMultiplicity x - 1 :=
    Polynomial.derivative_rootMultiplicity_of_root hroot
  have hderiv : Q.derivative.rootMultiplicity x = 0 :=
    Polynomial.rootMultiplicity_eq_zero (by simpa [Q, Polynomial.IsRoot] using hD)
  have hm : Q.rootMultiplicity x - 1 = 0 := hmult.symm.trans hderiv
  change Q.rootMultiplicity x = 1
  omega

noncomputable def rootMultiplicity_sub_eval_eq_two {K : Type*} [Field K] [CharZero K]
    (P : K[X]) (x : K) (hD : P.derivative.eval x = 0)
    (hDD : P.derivative.derivative.eval x ≠ 0) :
    (P - C (P.eval x)).rootMultiplicity x = 2 := by
  let Q := P - C (P.eval x)
  have hroot : Q.IsRoot x := by simp [Q, Polynomial.IsRoot]
  have hQ : Q ≠ 0 := by
    intro h
    have hh := congrArg (fun R : K[X] => R.derivative.derivative.eval x) h
    apply hDD
    simpa [Q] using hh
  have hpos : 0 < Q.rootMultiplicity x :=
    (Polynomial.rootMultiplicity_pos hQ).mpr hroot
  have hmult : Q.derivative.rootMultiplicity x = Q.rootMultiplicity x - 1 :=
    Polynomial.derivative_rootMultiplicity_of_root hroot
  have hderiv : Q.derivative.rootMultiplicity x = 1 := by
    simpa [Q, hD] using rootMultiplicity_sub_eval_eq_one P.derivative x hDD
  have hm : Q.rootMultiplicity x - 1 = 1 := hmult.symm.trans hderiv
  change Q.rootMultiplicity x = 2
  omega

end PCFRamification

namespace PCFTreeKernel
open PCFTree
open scoped Classical

noncomputable def kernelSwapEquiv (n : ℕ) (H : Subgroup (Aut (n + 1))) :
    H.comap (parent n).ker.subtype ≃ ((parent n).comp H.subtype).ker where
  toFun x := ⟨⟨x.val.val, x.property⟩, x.val.property⟩
  invFun x := ⟨⟨x.val.val, x.property⟩, x.val.property⟩
  left_inv _ := Subtype.ext (Subtype.ext rfl)
  right_inv _ := Subtype.ext (Subtype.ext rfl)

noncomputable def card_tupleKernel (n : ℕ) (H : Subgroup (Aut (n + 1))) :
    Nat.card (tupleKernel n H) = Nat.card ((parent n).comp H.subtype).ker := by
  calc
    Nat.card (tupleKernel n H) = Nat.card (H.comap (parent n).ker.subtype) :=
      (Nat.card_congr (Subgroup.equivMapOfInjective _ (lastKernelHom n)
        (lastKernelHom_injective n)).toEquiv).symm
    _ = Nat.card ((parent n).comp H.subtype).ker := Nat.card_congr (kernelSwapEquiv n H)

noncomputable def card_kernel_mul_parent (n : ℕ) (H : Subgroup (Aut (n + 1))) :
    Nat.card (tupleKernel n H) * Nat.card (H.map (parent n)) = Nat.card H := by
  let f := (parent n).comp H.subtype
  have h := f.ker.card_mul_index
  rw [Subgroup.index_ker] at h
  have hrange : f.range = H.map (parent n) := by
    dsimp only [f]
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
  rw [← card_tupleKernel n H, hrange] at h
  exact h

noncomputable def card_dvd_product (n : ℕ) (H : Subgroup (Aut (n + 1)))
    (a b : ℕ) (ha : a ∣ Nat.card (tupleKernel n H))
    (hb : b ∣ Nat.card (H.map (parent n))) : a * b ∣ Nat.card H := by
  rw [← card_kernel_mul_parent n H]
  exact Nat.mul_dvd_mul ha hb

end PCFTreeKernel

namespace PCFKernelSigns
open scoped Classical BigOperators
variable {G B : Type*} [Group G] [DecidableEq B] [Fintype B]
variable (π : G →* Equiv.Perm ((B × Fin 3) × Fin 3))

def IsTwistedRowRotation (b : B) (u : G) : Prop :=
  ∃ φ : Fin 3 → Equiv.Perm (Fin 3),
    (∀ i j : Fin 3, π u ((b, i), j) = ((b, PCFWavelet.rot i), φ i j)) ∧
    (∀ c : B, c ≠ b → ∀ i j : Fin 3, π u ((c, i), j) = ((c, i), j))

noncomputable def twistedRowRotation_inverse (b : B) (u : G)
    (φ : Fin 3 → Equiv.Perm (Fin 3))
    (hφ : ∀ i j : Fin 3, π u ((b, i), j) = ((b, PCFWavelet.rot i), φ i j))
    (i j : Fin 3) :
    (π u)⁻¹ ((b, i), j) =
      ((b, PCFWavelet.rot.symm i), (φ (PCFWavelet.rot.symm i)).symm j) := by
  apply (π u).injective
  rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply, hφ]
  simp only [Equiv.apply_symm_apply]

noncomputable def twistedRowRotation_commutes (b : B) (u g : G)
    (hu : IsTwistedRowRotation π b u)
    (hg : ∀ i j : Fin 3, π g ((b, i), j) = ((b, i), j)) : Commute (π g) (π u) := by
  obtain ⟨φ, hφ, hout⟩ := hu
  apply Equiv.Perm.Disjoint.commute
  rintro ⟨⟨c, i⟩, j⟩
  by_cases hc : c = b
  · subst c
    exact Or.inl (hg i j)
  · exact Or.inr (hout c hc i j)

noncomputable def rowSum_precomposeTwisted (b : B) (u : G)
    (hu : IsTwistedRowRotation π b u)
    (v : (B × Fin 3) × Fin 3 → F2) :
    PCFWavelet.rowSum (fun x => v (π u x)) =
      PCFWavelet.rotateAt b (PCFWavelet.rowSum v) := by
  obtain ⟨φ, hφ, hout⟩ := hu
  funext p
  rcases p with ⟨c, i⟩
  by_cases hc : c = b
  · subst c
    change (∑ j, v (π u ((b, i), j))) = _
    simp_rw [hφ]
    simpa [PCFWavelet.rotateAt, PCFWavelet.rowSum] using
      Equiv.sum_comp (φ i) (fun j => v ((b, PCFWavelet.rot i), j))
  · change (∑ j, v (π u ((c, i), j))) = _
    simp_rw [hout c hc]
    simp only [PCFWavelet.rotateAt, Prod.fst, Prod.snd, if_neg hc, PCFWavelet.rowSum]
    rfl

noncomputable def twisted_nine_augmentation
    (s : G → (B × Fin 3) × Fin 3 → F2)
    (hone : ∀ i, s 1 i = 0)
    (hmul : ∀ g h i, s (g * h) i = s g i + s h ((π g)⁻¹ i))
    (H : Subgroup G)
    (hbottom : ∀ v : (B × Fin 3) × Fin 3 → F2,
      (∀ p, ∑ j, v (p, j) = 0) → v ∈ kernelSigns π s hone hmul H)
    (hrot : ∀ b, ∃ u ∈ H, IsTwistedRowRotation π b u)
    (hwit : ∀ b, ∃ g ∈ H,
      (∀ i j : Fin 3, π g ((b, i), j) = ((b, i), j)) ∧
      ∃ i j, (∑ k, s g ((b, i), k)) ≠ (∑ k, s g ((b, j), k))) :
    ∀ v : (B × Fin 3) × Fin 3 → F2, (∀ b, ∑ i, ∑ j, v ((b, i), j) = 0) →
      v ∈ kernelSigns π s hone hmul H := by
  let S := kernelSigns π s hone hmul H
  let T : AddSubgroup (B × Fin 3 → F2) := S.map PCFWavelet.rowSum
  have hTrot : ∀ b v, v ∈ T → PCFWavelet.rotateAt b v ∈ T := by
    intro b v hv
    obtain ⟨w, hw, rfl⟩ := AddSubgroup.mem_map.mp hv
    obtain ⟨u, hu, hurot⟩ := hrot b
    refine AddSubgroup.mem_map.mpr
      ⟨fun x => w (π u x), kernelSigns_precompose π s hone hmul H u hu w hw, ?_⟩
    exact rowSum_precomposeTwisted π b u hurot w
  have hTnon : ∀ b, ∃ v ∈ T, ∃ i j, v (b, i) ≠ v (b, j) := by
    intro b
    obtain ⟨g, hg, hgfix, i, j, hnon⟩ := hwit b
    obtain ⟨u, hu, hurot⟩ := hrot b
    obtain ⟨φ, hφ, hout⟩ := hurot
    let c := g * u * g⁻¹ * u⁻¹
    have hcH : c ∈ H := PCFSignCocycle.commutator_in_subgroup H g u hg hu
    have hcπ : π c = 1 := PCFSignCocycle.commutator_in_kernel π g u
      (twistedRowRotation_commutes π b u g ⟨φ, hφ, hout⟩ hgfix)
    have hpoint (q r : Fin 3) : s c ((b, q), r) =
        s g ((b, q), r) -
          s g ((b, PCFWavelet.rot.symm q), (φ (PCFWavelet.rot.symm q)).symm r) := by
      have hf : π g ((π u)⁻¹ ((b, q), r)) = (π u)⁻¹ ((b, q), r) := by
        rw [twistedRowRotation_inverse π b u φ hφ]
        exact hgfix _ _
      simpa only [c, twistedRowRotation_inverse π b u φ hφ] using
        PCFSignCocycle.commutator_value π s hone hmul g u ((b, q), r) (hgfix q r) hf
    have hrows (q : Fin 3) : PCFWavelet.rowSum (s c) (b, q) =
        (∑ r, s g ((b, q), r)) - (∑ r, s g ((b, PCFWavelet.rot.symm q), r)) := by
      change (∑ r, s c ((b, q), r)) = _
      simp_rw [hpoint]
      rw [Finset.sum_sub_distrib]
      exact congrArg (fun t : F2 => (∑ r, s g ((b, q), r)) - t)
        (Equiv.sum_comp (φ (PCFWavelet.rot.symm q)).symm
          (fun r => s g ((b, PCFWavelet.rot.symm q), r)))
    obtain ⟨i, j, hij⟩ := difference_nonconstant
      (fun q => ∑ r, s g ((b, q), r)) ⟨i, j, hnon⟩
    refine ⟨PCFWavelet.rowSum (s c),
      AddSubgroup.mem_map.mpr ⟨s c, ⟨c, hcH, hcπ, rfl⟩, rfl⟩, i, j, ?_⟩
    rw [hrows, hrows]
    exact hij
  intro v hv
  have hrows : PCFWavelet.rowSum v ∈ T :=
    PCFWavelet.contains_triple_augmentation T hTrot hTnon (PCFWavelet.rowSum v) hv
  obtain ⟨w, hw, heq⟩ := AddSubgroup.mem_map.mp hrows
  have hdiff : v - w ∈ S := hbottom (v - w) (by
    intro p
    have hp := congrFun heq p
    change (∑ j, (v (p, j) - w (p, j))) = 0
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hp.symm)
  have hmem := S.add_mem hdiff hw
  simpa only [sub_add_cancel] using hmem

end PCFKernelSigns

namespace PCFGaloisTransport
open Polynomial

noncomputable def rootsTransport {F E L : Type*} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] (P : F[X])
    [Fact ((P.map (algebraMap F E)).Splits)]
    [Fact ((P.map (algebraMap F L)).Splits)] : P.rootSet E ≃ P.rootSet L :=
  (Polynomial.Gal.rootsEquivRoots P E).symm.trans (Polynomial.Gal.rootsEquivRoots P L)

noncomputable def rootsTransport_smul {F E L : Type*} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] (P : F[X])
    [Fact ((P.map (algebraMap F E)).Splits)]
    [Fact ((P.map (algebraMap F L)).Splits)]
    (σ : P.Gal) (x : P.rootSet E) :
    rootsTransport (L := L) P (σ • x) = σ • rootsTransport (L := L) P x := by
  simp only [rootsTransport, Equiv.trans_apply, Polynomial.Gal.smul_def,
    Equiv.symm_apply_apply]

noncomputable def full_cycle_transfer {F E L : Type*} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] (P : F[X])
    [Fact ((P.map (algebraMap F E)).Splits)]
    [Fact ((P.map (algebraMap F L)).Splits)] (σ : P.Gal)
    (hσ : (Polynomial.Gal.galActionHom P E σ).IsCycleOn Set.univ) :
    (Polynomial.Gal.galActionHom P L σ).IsCycleOn Set.univ := by
  apply PCFCyclicFibers.cycleOn_univ_quotient (Polynomial.Gal.galActionHom P E σ)
    (Polynomial.Gal.galActionHom P L σ) (rootsTransport (E := E) (L := L) P)
    hσ (rootsTransport P).surjective
  exact rootsTransport_smul P σ

noncomputable def evaluation_through_splitting_field {F E : Type*} [Field F] [Field E]
    [Algebra F E] (P Q : F[X]) [Fact ((P.map (algebraMap F E)).Splits)]
    (a : P.SplittingField) :
    (Q.map (algebraMap F E)).eval (algebraMap P.SplittingField E a) =
      algebraMap P.SplittingField E
        ((Q.map (algebraMap F P.SplittingField)).eval a) := by
  simpa only [Polynomial.map_map,
    ← IsScalarTower.algebraMap_eq F P.SplittingField E] using
    (Polynomial.eval_map_apply (p := Q.map (algebraMap F P.SplittingField))
      (f := algebraMap P.SplittingField E) a)

noncomputable def root_embedding_value {F E : Type*} [Field F] [Field E] [Algebra F E]
    (P : F[X]) [Fact ((P.map (algebraMap F E)).Splits)] (x : P.rootSet E) :
    algebraMap P.SplittingField E ((Polynomial.Gal.rootsEquivRoots P E).symm x).val =
      x.val :=
  congrArg Subtype.val ((Polynomial.Gal.rootsEquivRoots P E).apply_symm_apply x)

noncomputable def rootsTransport_eval_zero {F E L : Type*} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] (P Q : F[X])
    [Fact ((P.map (algebraMap F E)).Splits)]
    [Fact ((P.map (algebraMap F L)).Splits)] (x : P.rootSet E) :
    (Q.map (algebraMap F E)).eval x.val = 0 ↔
      (Q.map (algebraMap F L)).eval (rootsTransport (L := L) P x).val = 0 := by
  let a := (Polynomial.Gal.rootsEquivRoots P E).symm x
  have hE := evaluation_through_splitting_field P Q (E := E) a.val
  rw [root_embedding_value] at hE
  have hL := evaluation_through_splitting_field P Q (E := L) a.val
  change (Q.map (algebraMap F L)).eval (rootsTransport (L := L) P x).val = _ at hL
  rw [hE, hL]
  simp only [map_eq_zero]

noncomputable def rootsTransport_eval {F E L : Type*} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] (P Q : F[X])
    [Fact ((P.map (algebraMap F E)).Splits)]
    [Fact ((P.map (algebraMap F L)).Splits)] (x y : P.rootSet E)
    (hxy : (Q.map (algebraMap F E)).eval x.val = y.val) :
    (Q.map (algebraMap F L)).eval (rootsTransport (L := L) P x).val =
      (rootsTransport (L := L) P y).val := by
  let a := (Polynomial.Gal.rootsEquivRoots P E).symm x
  let b := (Polynomial.Gal.rootsEquivRoots P E).symm y
  have hE := evaluation_through_splitting_field P Q (E := E) a.val
  rw [root_embedding_value, hxy] at hE
  have hSF : (Q.map (algebraMap F P.SplittingField)).eval a.val = b.val := by
    apply (algebraMap P.SplittingField E).injective
    rw [← hE, root_embedding_value]
  have hL := evaluation_through_splitting_field P Q (E := L) a.val
  change (Q.map (algebraMap F L)).eval (rootsTransport (L := L) P x).val = _ at hL
  rw [hL, hSF]
  rfl

end PCFGaloisTransport

namespace PCFRamification
open Polynomial

noncomputable def iteratePolynomial_map {K L : Type*} [Field K] [Field L]
    (φ : K →+* L) (P : K[X]) (n : ℕ) :
    (iteratePolynomial P n).map φ = iteratePolynomial (P.map φ) n := by
  induction n with
  | zero => simp [iteratePolynomial]
  | succ n ih => simp only [iteratePolynomial, Polynomial.map_comp, ih]

end PCFRamification

namespace PCFRootTree

noncomputable def wordAction_label {α G : Type*} [Group G] (f : α → α) (t : α)
    (ρ : G →* Equiv.Perm α)
    (hcomm : ∀ g x, f (ρ g x) = ρ g (f x)) (hfix : ∀ g, ρ g t = t)
    (E : ∀ d : ℕ, ∀ y : Roots f t d, {x : α // f x = y.val} ≃ Fin 3)
    (g : G) (d : ℕ) (x : Roots f t d) :
    wordAction f t ρ hcomm hfix E g d (labels f t E d x) =
      labels f t E d (rootAction f t ρ hcomm hfix g d x) := by
  simp only [wordAction, Equiv.trans_apply, Equiv.symm_apply_apply]

end PCFRootTree

namespace PCFGenericTree
open Polynomial PCFLocalBranches PCFRamification
open scoped Classical

section
variable {K L : Type*} [Field K] [CharZero K] [Field L]
variable [Algebra K L] [Algebra (RatFunc K) L] [IsScalarTower K (RatFunc K) L]
variable [IsAlgClosed L]

noncomputable def genericFiber_map_standard (P : K[X]) :
    (genericFiber P).map (algebraMap (RatFunc K) L) =
      P.map (algebraMap K L) - C (parameter (K := K) (L := L)) := by
  simp only [genericFiber, Polynomial.map_sub, Polynomial.map_map, Polynomial.map_C,
    ← IsScalarTower.algebraMap_eq K (RatFunc K) L]
  congr 2

noncomputable def levelRootsEquiv (P : K[X]) (hdegree : P.natDegree = 3) (n : ℕ) :
    (genericFiber (iteratePolynomial P n)).rootSet L ≃
      PCFRootTree.Roots (P.map (algebraMap K L)).eval
        (parameter (K := K) (L := L)) n := by
  let Q := genericFiber (iteratePolynomial P n)
  have hQ : Q ≠ 0 := by
    intro h
    have hdeg : Q.natDegree = 3 ^ n := by
      dsimp only [Q]
      rw [genericFiber, Polynomial.natDegree_sub_C, Polynomial.natDegree_map,
        natDegree_iteratePolynomial, hdegree]
    rw [h] at hdeg
    exact (pow_ne_zero n (by decide : (3 : ℕ) ≠ 0)) hdeg.symm
  have hmem (x : L) : x ∈ Q.rootSet L ↔
      (P.map (algebraMap K L)).eval^[n] x = parameter (K := K) (L := L) := by
    rw [Polynomial.mem_rootSet_of_ne hQ]
    simp only [Polynomial.aeval_def, ← Polynomial.eval_map]
    change ((genericFiber (iteratePolynomial P n)).map
      (algebraMap (RatFunc K) L)).eval x = 0 ↔ _
    rw [genericFiber_map_standard]
    simp only [Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero,
      iteratePolynomial_map, eval_iteratePolynomial]
  exact
    { toFun := fun x => ⟨x.val, (hmem x.val).mp x.property⟩
      invFun := fun x => ⟨x.val, (hmem x.val).mpr x.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }

noncomputable def full_cycle_in_Gamma [Normal (RatFunc K) L]
    (P : K[X]) (hdegree : P.natDegree = 3) (n : ℕ)
    (σ : (genericFiber (iteratePolynomial P n)).Gal)
    (hσ :
      letI : Fact (((genericFiber (iteratePolynomial P n)).map
        (algebraMap (RatFunc K) L)).Splits) := ⟨IsAlgClosed.splits _⟩
      (Polynomial.Gal.galActionHom (genericFiber (iteratePolynomial P n)) L σ).IsCycleOn
        Set.univ) :
    ∃ g ∈ Gamma (L := L) P hdegree n,
      (PCFTree.atLevel g n le_rfl).IsCycleOn Set.univ := by
  let Q := genericFiber (iteratePolynomial P n)
  letI : Fact ((Q.map (algebraMap (RatFunc K) L)).Splits) := ⟨IsAlgClosed.splits _⟩
  obtain ⟨τ, hτ⟩ := Polynomial.Gal.restrict_surjective Q L σ
  let g := actionHom (L := L) P hdegree n τ
  refine ⟨g, ⟨τ, rfl⟩, ?_⟩
  let E := (levelRootsEquiv (L := L) P hdegree n).trans
    (PCFRootTree.labels (P.map (algebraMap K L)).eval
      (parameter (K := K) (L := L)) (childLabels P hdegree) n)
  apply PCFCyclicFibers.cycleOn_univ_quotient (Polynomial.Gal.galActionHom Q L σ)
    (PCFTree.atLevel g n le_rfl) E hσ E.surjective
  intro x
  change PCFRootTree.labels _ _ _ n (levelRootsEquiv P hdegree n (σ • x)) =
    PCFRootTree.wordAction _ _ _ _ _ _ τ n
      (PCFRootTree.labels _ _ _ n (levelRootsEquiv P hdegree n x))
  rw [PCFRootTree.wordAction_label]
  apply congrArg (PCFRootTree.labels _ _ _ n)
  apply Subtype.ext
  change (σ • x : Q.rootSet L).val = τ x.val
  rw [← hτ]
  exact Polynomial.Gal.restrict_smul τ x

end
end PCFGenericTree

namespace PCFKernelSigns
variable {G I : Type*} [Group G]

def zeroKernel (π : G →* Equiv.Perm I) (s : G → I → F2)
    (hone : ∀ i, s 1 i = 0)
    (hmul : ∀ g h i, s (g * h) i = s g i + s h ((π g)⁻¹ i)) : Subgroup G where
  carrier g := π g = 1 ∧ ∀ i, s g i = 0
  one_mem' := ⟨map_one π, hone⟩
  mul_mem' := by
    rintro g h ⟨hg, hsg⟩ ⟨hh, hsh⟩
    exact ⟨by rw [map_mul, hg, hh, one_mul],
      fun i => by rw [hmul, hsg, hsh, zero_add]⟩
  inv_mem' := by
    rintro g ⟨hg, hsg⟩
    exact ⟨by rw [map_inv, hg, inv_one], fun i => by
      rw [PCFSignCocycle.inverse_value π s hone hmul, hsg, neg_zero]⟩

instance zeroKernel_normal (π : G →* Equiv.Perm I) (s : G → I → F2)
    (hone : ∀ i, s 1 i = 0)
    (hmul : ∀ g h i, s (g * h) i = s g i + s h ((π g)⁻¹ i)) :
    (zeroKernel π s hone hmul).Normal where
  conj_mem g hg a := by
    refine ⟨by simp only [map_mul, map_inv, hg.1, mul_one, mul_inv_cancel], ?_⟩
    intro i
    rw [conjugate_value π s hone hmul a g hg.1, hg.2]

end PCFKernelSigns

namespace PCFTreeKernel
open PCFTree
open scoped Classical

noncomputable def evenLastKernel (n : ℕ) : Subgroup (Aut (n + 1)) :=
  PCFKernelSigns.zeroKernel (levelHom (n + 1) n (by omega))
    (fun g => outputSign g (d := n) le_rfl) (fun v => outputSign_one le_rfl v)
    (fun g h v => outputSign_mul g h le_rfl v)

instance evenLastKernel_normal (n : ℕ) : (evenLastKernel n).Normal :=
  PCFKernelSigns.zeroKernel_normal _ _ _ _

noncomputable def evenLastKernel_parent {n : ℕ} (g : evenLastKernel n) : parent n g.val = 1 :=
  (parent_eq_one_iff_level _).mpr g.property.1

noncomputable def evenLastKernelEquiv (n : ℕ) :
    evenLastKernel n ≃ (Word n → EvenPerm) where
  toFun g v := ⟨localPerm g.val (d := n) le_rfl v, by
    have hlevel : atLevel g.val n (by omega) = 1 := g.property.1
    apply (sign2_eq_zero_iff _).mp
    change localSign g.val (d := n) le_rfl v = 0
    rw [← outputSign_of_fixed g.val le_rfl v
      (by rw [hlevel]; rfl)]
    exact g.property.2 v⟩
  invFun p := ⟨extend (1 : Aut n) (fun v => (p v).val), by
    have hp : parent n (extend (1 : Aut n) (fun v => (p v).val)) = 1 := parent_extend _ _
    refine ⟨(parent_eq_one_iff_level _).mp hp, ?_⟩
    intro v
    change outputSign (extend (1 : Aut n) (fun v => (p v).val)) (d := n) le_rfl v = 0
    rw [outputSign_of_fixed _ le_rfl v
      (by rw [(parent_eq_one_iff_level _).mp hp]; rfl)]
    change sign2 (localPerm (extend (1 : Aut n) (fun v => (p v).val)) le_rfl v) = 0
    rw [localPerm_extend_last]
    exact (sign2_eq_zero_iff _).mpr (p v).property⟩
  left_inv g := by
    apply Subtype.ext
    have h := reconstruct g.val
    rw [evenLastKernel_parent g] at h
    exact h
  right_inv p := by
    funext v
    apply Subtype.ext
    exact localPerm_extend_last _ _ v

noncomputable def card_evenLastKernel (n : ℕ) :
    Nat.card (evenLastKernel n) = 3 ^ (3 ^ n) := by
  rw [Nat.card_congr (evenLastKernelEquiv n)]
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, card_evenPerm,
    Fintype.card_fin]

noncomputable def contains_evenLast_of_full_three_part (n : ℕ)
    (H : Subgroup (Aut (n + 1)))
    (hH : 3 ^ Nat.card (Vertices (n + 1)) ∣ Nat.card H) :
    evenLastKernel n ≤ H := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨Q, hQ⟩ := PCFSylow.exists_sylow_le_of_full_prime_power 3
    (Nat.card (Vertices (n + 1))) (evenSylow (n + 1)) (card_evenSylow _) H hH
  have hp : IsPGroup 3 (evenLastKernel n) := IsPGroup.of_card (card_evenLastKernel n)
  exact (hp.le_sylow_of_normal Q).trans hQ

end PCFTreeKernel

namespace PCFLocalBranches
open Polynomial
open scoped Classical BigOperators

noncomputable def psRoot_center_mem {K : Type*} [Field K] (P : K[X])
    (hP : P.natDegree ≠ 0) (p : K) (N : ℕ) (hN : N ≠ 0)
    (x : (psFiber P p N).rootSet (PowerSeries K)) :
    PowerSeries.constantCoeff x.val ∈ (P - C p).roots.toFinset := by
  have hQ : P - C p ≠ 0 := by
    intro h
    apply hP
    rw [← Polynomial.natDegree_sub_C (a := p), h]
    rfl
  have hx := (mem_psFiber P hP p N x.val).mp x.property
  have h := congrArg PowerSeries.constantCoeff hx
  rw [constantCoeff_eval, Polynomial.map_map,
    PowerSeries.constantCoeff_comp_C, Polynomial.map_id] at h
  have heval : P.eval (PowerSeries.constantCoeff x.val) = p := by
    simpa only [map_add, PowerSeries.constantCoeff_C, map_pow,
      PowerSeries.constantCoeff_X, zero_pow hN, add_zero] using h
  apply Multiset.mem_toFinset.mpr
  apply (Polynomial.mem_roots hQ).mpr
  simpa only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C,
    heval, sub_self]

noncomputable def card_psRoots_of_center_cards {K : Type*} [Field K] [IsAlgClosed K]
    (P : K[X]) (hP : P.natDegree ≠ 0) (p : K) (N : ℕ) (hN : N ≠ 0)
    (hc : ∀ q ∈ (P - C p).roots.toFinset,
      Nat.card {x : (psFiber P p N).rootSet (PowerSeries K) //
        PowerSeries.constantCoeff x.val = q} = (P - C p).rootMultiplicity q) :
    Nat.card ((psFiber P p N).rootSet (PowerSeries K)) = P.natDegree := by
  let S := (P - C p).roots.toFinset
  let A := (psFiber P p N).rootSet (PowerSeries K)
  let centerIndex : A → S := fun x => ⟨PowerSeries.constantCoeff x.val,
    psRoot_center_mem P hP p N hN x⟩
  have hfiber (q : S) :
      Nat.card {x : A // centerIndex x = q} =
        Nat.card {x : A // PowerSeries.constantCoeff x.val = (q : K)} := by
    apply Nat.card_congr
    exact
      { toFun := fun x => ⟨x.val, congrArg Subtype.val x.property⟩
        invFun := fun x => ⟨x.val, Subtype.ext x.property⟩
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => Subtype.ext rfl }
  calc
    Nat.card A = Nat.card (Σ q : S, {x : A // centerIndex x = q}) :=
      (Nat.card_congr (Equiv.sigmaFiberEquiv centerIndex)).symm
    _ = ∑ q : S, Nat.card {x : A // centerIndex x = q} := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
    _ = ∑ q : S, (P - C p).rootMultiplicity (q : K) := by
      apply Finset.sum_congr rfl
      intro q _
      exact (hfiber q).trans (hc q q.property)
    _ = P.natDegree := by
      simpa [S] using sum_rootMultiplicities (P - C p)

noncomputable def laurentFiber {K : Type*} [Field K] (P : K[X]) (p : K) (N : ℕ) :
    (LaurentSeries K)[X] :=
  P.map (algebraMap K (LaurentSeries K)) - C (localParameter p N)

noncomputable def laurentFiber_degree {K : Type*} [Field K] (P : K[X]) (p : K) (N : ℕ) :
    (laurentFiber P p N).natDegree = P.natDegree := by
  unfold laurentFiber
  rw [Polynomial.natDegree_sub_C, Polynomial.natDegree_map]

noncomputable def laurentFiber_ne_zero {K : Type*} [Field K] (P : K[X]) (hP : P.natDegree ≠ 0)
    (p : K) (N : ℕ) : laurentFiber P p N ≠ 0 := by
  intro h
  apply hP
  rw [← laurentFiber_degree P p N, h]
  rfl

noncomputable def psRootsToLaurent {K : Type*} [Field K] (P : K[X])
    (hP : P.natDegree ≠ 0) (p : K) (N : ℕ) :
    (psFiber P p N).rootSet (PowerSeries K) →
      (laurentFiber P p N).rootSet (LaurentSeries K) := fun x =>
  ⟨algebraMap (PowerSeries K) (LaurentSeries K) x.val, by
    apply (Polynomial.mem_rootSet_of_ne (laurentFiber_ne_zero P hP p N)).mpr
    change (laurentFiber P p N).eval _ = 0
    rw [laurentFiber, Polynomial.eval_sub, Polynomial.eval_C]
    apply sub_eq_zero.mpr
    rw [← powerSeries_to_laurent_eval P x.val,
      (mem_psFiber P hP p N x.val).mp x.property]
    rfl⟩

noncomputable def psRootsToLaurent_injective {K : Type*} [Field K] (P : K[X])
    (hP : P.natDegree ≠ 0) (p : K) (N : ℕ) :
    Function.Injective (psRootsToLaurent P hP p N) := by
  intro x y h
  apply Subtype.ext
  apply IsFractionRing.injective (PowerSeries K) (LaurentSeries K)
  exact congrArg Subtype.val h

noncomputable def psRootsToLaurent_bijective {K : Type*} [Field K] (P : K[X])
    (hP : P.natDegree ≠ 0) (p : K) (N : ℕ)
    (hcard : Nat.card ((psFiber P p N).rootSet (PowerSeries K)) = P.natDegree) :
    Function.Bijective (psRootsToLaurent P hP p N) := by
  apply (psRootsToLaurent_injective P hP p N).bijective_of_nat_card_le
  have h := Polynomial.ncard_rootSet_le (laurentFiber P p N) (LaurentSeries K)
  simpa only [← Nat.card_coe_set_eq, laurentFiber_degree, hcard] using h

end PCFLocalBranches

namespace PCFBlockCard
open scoped Classical BigOperators
abbrev S3 := Equiv.Perm (Fin 3)
abbrev F2 := ZMod 2

noncomputable def unitBit (u : ℤˣ) : F2 := if u = 1 then 0 else 1

noncomputable def unitBit_one : unitBit 1 = 0 := by simp [unitBit]

noncomputable def unitBit_mul (u v : ℤˣ) : unitBit (u * v) = unitBit u + unitBit v := by
  rcases Int.units_eq_one_or u with rfl | rfl
  all_goals rcases Int.units_eq_one_or v with rfl | rfl <;> decide

noncomputable def unitBit_eq_zero_iff (u : ℤˣ) : unitBit u = 0 ↔ u = 1 := by
  by_cases h : u = 1
  · simp [unitBit, h]
  · simp [unitBit, h]

noncomputable def bit_sign (p : S3) : unitBit (Equiv.Perm.sign p) = PCFParity.parity p := rfl

noncomputable def bit_prod {J : Type*} [Fintype J] (u : J → ℤˣ) :
    unitBit (∏ j, u j) = ∑ j, unitBit (u j) := by
  have h : ∀ s : Finset J, unitBit (∏ j ∈ s, u j) = ∑ j ∈ s, unitBit (u j) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty, Finset.sum_empty, unitBit_one]
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, unitBit_mul, ih]
  exact h Finset.univ

noncomputable def prod_sign_eq_one_iff {J : Type*} [Fintype J] (p : J → S3) :
    (∏ j, Equiv.Perm.sign (p j)) = 1 ↔ ∑ j, PCFParity.parity (p j) = 0 := by
  rw [← unitBit_eq_zero_iff, bit_prod]
  simp only [bit_sign]

noncomputable def blockSignHom (B J : Type*) [Fintype J] :
    ((B × J) → S3) →* (B → ℤˣ) where
  toFun p b := ∏ j, Equiv.Perm.sign (p (b, j))
  map_one' := by funext b; simp
  map_mul' p q := by
    funext b
    simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]

noncomputable def blockKernel (B J : Type*) [Fintype J] : Subgroup ((B × J) → S3) :=
  (blockSignHom B J).ker

noncomputable def blockKernelEquiv {B J : Type*} [Fintype B] [Fintype J]
    (m : ℕ) (E : J ≃ Fin (m + 1)) :
    blockKernel B J ≃ (B → PCFParity.Fiber m 0) where
  toFun p b := ⟨fun i => p.val (b, E.symm i), by
    have hprod : (∏ j, Equiv.Perm.sign (p.val (b, j))) = 1 := congrFun p.property b
    have hs := (prod_sign_eq_one_iff (fun j => p.val (b, j))).mp hprod
    exact (E.symm.sum_comp (fun j => PCFParity.parity (p.val (b, j)))).trans hs⟩
  invFun p := ⟨fun x => (p x.1).val (E x.2), by
    apply funext
    intro b
    apply (prod_sign_eq_one_iff _).mpr
    exact (E.sum_comp (fun i => PCFParity.parity ((p b).val i))).trans (p b).property⟩
  left_inv p := by
    apply Subtype.ext
    funext x
    simp only [Equiv.symm_apply_apply]
  right_inv p := by
    funext b
    apply Subtype.ext
    funext i
    simp only [Equiv.apply_symm_apply]

noncomputable def card_blockKernel {B J : Type*} [Fintype B] [Fintype J]
    (m : ℕ) (E : J ≃ Fin (m + 1)) :
    Nat.card (blockKernel B J) = (3 * 6 ^ m) ^ Nat.card B := by
  rw [Nat.card_congr (blockKernelEquiv (B := B) m E)]
  have h : Nat.card (B → PCFParity.Fiber m 0) =
      Nat.card (PCFParity.Fiber m 0) ^ Nat.card B := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_fun]
  rw [h, PCFParity.card_parityFiber]

noncomputable def card_tripleKernel {B : Type*} [Fintype B] :
    Nat.card (blockKernel B (Fin 3)) = 108 ^ Nat.card B := by
  simpa only [show (3 * 6 ^ 2 : ℕ) = 108 by decide] using
    card_blockKernel (B := B) 2 (Equiv.refl (Fin 3))

noncomputable def card_nineKernel {B : Type*} [Fintype B] :
    Nat.card (blockKernel B (Fin 3 × Fin 3)) = 5038848 ^ Nat.card B := by
  let E : (Fin 3 × Fin 3) ≃ Fin 9 := Fintype.equivFinOfCardEq (by decide)
  simpa only [show (3 * 6 ^ 8 : ℕ) = 5038848 by decide] using
    card_blockKernel (B := B) 8 E

end PCFBlockCard

namespace PCFKernelSigns
open scoped Classical BigOperators

end PCFKernelSigns

namespace PCFGaloisTransport
open Polynomial
open scoped Classical

noncomputable def root_eval_zero {F E : Type*} [Field F] [Field E] [Algebra F E]
    (P : F[X]) (x : P.rootSet E) :
    (P.map (algebraMap F E)).eval x.val = 0 := by
  simpa only [Polynomial.eval_map, Polynomial.aeval_def] using
    Polynomial.aeval_eq_zero_of_mem_rootSet x.property

noncomputable def mem_root_of_eval_zero {F E : Type*} [Field F] [Field E] [Algebra F E]
    (P : F[X]) (hP : P ≠ 0) (x : E)
    (hx : (P.map (algebraMap F E)).eval x = 0) : x ∈ P.rootSet E := by
  apply (Polynomial.mem_rootSet_of_ne hP).mpr
  simpa only [Polynomial.eval_map, Polynomial.aeval_def] using hx

def factorRootIncl {F E : Type*} [Field F] [Field E] [Algebra F E]
    (P Q : F[X]) (hP : P ≠ 0) (hdiv : Q ∣ P) : Q.rootSet E → P.rootSet E := fun x =>
  ⟨x.val, by
    apply mem_root_of_eval_zero P hP
    obtain ⟨A, hA⟩ := hdiv
    rw [hA, Polynomial.map_mul, Polynomial.eval_mul, root_eval_zero Q x, zero_mul]⟩

noncomputable def factorTransport {F E L : Type*} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] (P Q : F[X]) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hdiv : Q ∣ P) [Fact ((P.map (algebraMap F E)).Splits)]
    [Fact ((P.map (algebraMap F L)).Splits)] : Q.rootSet E ≃ Q.rootSet L where
  toFun x := ⟨(rootsTransport (L := L) P (factorRootIncl P Q hP hdiv x)).val, by
    apply mem_root_of_eval_zero Q hQ
    exact (rootsTransport_eval_zero P Q (factorRootIncl P Q hP hdiv x)).mp
      (root_eval_zero Q x)⟩
  invFun y :=
    ⟨((rootsTransport (E := E) (L := L) P).symm (factorRootIncl P Q hP hdiv y)).val, by
      apply mem_root_of_eval_zero Q hQ
      apply (rootsTransport_eval_zero (E := E) (L := L) P Q
        ((rootsTransport (E := E) (L := L) P).symm (factorRootIncl P Q hP hdiv y))).mpr
      rw [Equiv.apply_symm_apply]
      change (Q.map (algebraMap F L)).eval y.val = 0
      exact root_eval_zero Q y⟩
  left_inv x := by
    apply Subtype.ext
    change ((rootsTransport (E := E) (L := L) P).symm
      (rootsTransport P (factorRootIncl P Q hP hdiv x))).val = x.val
    rw [Equiv.symm_apply_apply]
    rfl
  right_inv y := by
    apply Subtype.ext
    change (rootsTransport (E := E) (L := L) P
      ((rootsTransport P).symm (factorRootIncl P Q hP hdiv y))).val = y.val
    rw [Equiv.apply_symm_apply]
    rfl

noncomputable def factorTransport_eval {F E L : Type*} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] (P Q R A : F[X])
    (hP : P ≠ 0) (hQ : Q ≠ 0) (hR : R ≠ 0) (hQdiv : Q ∣ P) (hRdiv : R ∣ P)
    [Fact ((P.map (algebraMap F E)).Splits)]
    [Fact ((P.map (algebraMap F L)).Splits)]
    (x : Q.rootSet E) (y : R.rootSet E)
    (hxy : (A.map (algebraMap F E)).eval x.val = y.val) :
    (A.map (algebraMap F L)).eval (factorTransport P Q hP hQ hQdiv x).val =
      (factorTransport P R hP hR hRdiv y).val :=
  rootsTransport_eval P A (factorRootIncl P Q hP hQdiv x)
    (factorRootIncl P R hP hRdiv y) hxy

noncomputable def ambientRootPerm {F E : Type*} [Field F] [Field E] [Algebra F E]
    (Q : F[X]) (ρ : E ≃ₐ[F] E) : Equiv.Perm (Q.rootSet E) where
  toFun x := ⟨ρ x.val, Polynomial.rootSet_mapsTo ρ.toAlgHom x.property⟩
  invFun x := ⟨ρ.symm x.val, Polynomial.rootSet_mapsTo ρ.symm.toAlgHom x.property⟩
  left_inv x := Subtype.ext (ρ.symm_apply_apply x.val)
  right_inv x := Subtype.ext (ρ.apply_symm_apply x.val)

noncomputable def factorTransport_commutes {F E L : Type*} [Field F] [Field E] [Field L]
    [Algebra F E] [Algebra F L] (P Q : F[X]) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hdiv : Q ∣ P) [Fact ((P.map (algebraMap F E)).Splits)]
    [Fact ((P.map (algebraMap F L)).Splits)]
    (ρ : E ≃ₐ[F] E) (τ : L ≃ₐ[F] L)
    (hrel : Polynomial.Gal.restrict P L τ = Polynomial.Gal.restrict P E ρ)
    (x : Q.rootSet E) :
    (factorTransport P Q hP hQ hdiv (ambientRootPerm Q ρ x)).val =
      τ (factorTransport P Q hP hQ hdiv x).val := by
  have hIncl : factorRootIncl P Q hP hdiv (ambientRootPerm Q ρ x) =
      (Polynomial.Gal.restrict P E ρ) • factorRootIncl P Q hP hdiv x := by
    apply Subtype.ext
    exact (Polynomial.Gal.restrict_smul ρ (factorRootIncl P Q hP hdiv x)).symm
  have h := rootsTransport_smul (L := L) P (Polynomial.Gal.restrict P E ρ)
    (factorRootIncl P Q hP hdiv x)
  rw [← hIncl] at h
  have hv := congrArg Subtype.val h
  rw [← hrel, Polynomial.Gal.restrict_smul] at hv
  exact hv

end PCFGaloisTransport

namespace PCFTreeRows
open PCFTree
open scoped Classical Pointwise

noncomputable def atLevel_inv {n d : ℕ} (a : Aut n) (hd : d ≤ n) :
    atLevel a⁻¹ d hd = (atLevel a d hd)⁻¹ :=
  (levelHom n d hd).map_inv a

noncomputable def localPerm_inv_moved {n d : ℕ} (a : Aut n) (hd : d + 1 ≤ n) (v : Word d) :
    localPerm a⁻¹ hd (atLevel a d (by omega) v) = (localPerm a hd v)⁻¹ := by
  have h := localPerm_mul a a⁻¹ hd (atLevel a d (by omega) v)
  rw [mul_inv_cancel, localPerm_one, atLevel_inv,
    Equiv.Perm.inv_def, Equiv.symm_apply_apply] at h
  calc
    localPerm a⁻¹ hd (atLevel a d (by omega) v) =
        (localPerm a hd v)⁻¹ *
          (localPerm a hd v * localPerm a⁻¹ hd (atLevel a d (by omega) v)) := by simp
    _ = (localPerm a hd v)⁻¹ := by rw [← h, mul_one]

noncomputable def localPerm_conjugate_of_fixed {n d : ℕ} (a g : Aut n) (hd : d + 1 ≤ n)
    (v : Word d) (hg : atLevel g d (by omega) v = v) :
    localPerm (a * g * a⁻¹) hd (atLevel a d (by omega) v) =
      localPerm a hd v * localPerm g hd v * (localPerm a hd v)⁻¹ := by
  rw [localPerm_mul, localPerm_mul, atLevel_inv, Equiv.Perm.inv_def,
    Equiv.symm_apply_apply, hg, localPerm_inv_moved]

def SupportedBelow {n d : ℕ} (g : Aut n) (hd : d ≤ n) (v : Word d) : Prop :=
  ∀ w : Word n, truncate hd w ≠ v → atLevel g n le_rfl w = w

noncomputable def supportedBelow_conjugate {n d : ℕ} (a g : Aut n) (hd : d ≤ n) (v : Word d)
    (hg : SupportedBelow g hd v) :
    SupportedBelow (a * g * a⁻¹) hd (atLevel a d hd v) := by
  intro w hw
  have hpre : truncate hd ((atLevel a n le_rfl).symm w) ≠ v := by
    intro heq
    have h := truncate_atLevel a n le_rfl d hd ((atLevel a n le_rfl).symm w)
    rw [Equiv.apply_symm_apply, heq] at h
    exact hw h
  have hfix := hg ((atLevel a n le_rfl).symm w) hpre
  simp only [atLevel_mul, atLevel_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  rw [hfix, Equiv.apply_symm_apply]

noncomputable def even_extend {n : ℕ} (g : Aut n) (hg : g ∈ evenSubgroup n)
    (p : Word n → Equiv.Perm (Fin 3)) (hp : ∀ v, Equiv.Perm.sign (p v) = 1) :
    extend g p ∈ evenSubgroup (n + 1) := by
  intro d hd v
  by_cases hdn : d = n
  · subst d
    rw [localPerm_extend_last]
    exact hp v
  · have hle : d + 1 ≤ n := by omega
    rw [localPerm_extend_old g p hle]
    exact hg d (by omega) v

noncomputable def lastElement (d : ℕ) (v : Word d) (p : Equiv.Perm (Fin 3)) : Aut (d + 1) :=
  extend (1 : Aut d) (fun w => if w = v then p else 1)

noncomputable def rowElement (d : ℕ) (v : Word d) (p : Equiv.Perm (Fin 3)) : Aut (d + 2) :=
  extend (lastElement d v p) (fun _ => 1)

noncomputable def rowElement_even (d : ℕ) (v : Word d) (p : Equiv.Perm (Fin 3))
    (hp : Equiv.Perm.sign p = 1) : rowElement d v p ∈ evenSubgroup (d + 2) := by
  apply even_extend
  · apply even_extend
    · exact (evenSubgroup d).one_mem
    · intro w
      by_cases h : w = v <;> simp [h, hp]
  · intro w
    exact map_one _

noncomputable def rowElement_base (d : ℕ) (v : Word d) (p : Equiv.Perm (Fin 3)) :
    atLevel (rowElement d v p) d (by omega) = 1 := by
  rw [rowElement, atLevel_extend_old _ _ d (by omega), lastElement,
    atLevel_extend_old _ _ d le_rfl, atLevel_one]

noncomputable def rowElement_local (d : ℕ) (v : Word d) (p : Equiv.Perm (Fin 3)) :
    localPerm (rowElement d v p) (d := d) (by omega) v = p := by
  rw [rowElement, localPerm_extend_old _ _ le_rfl, lastElement, localPerm_extend_last]
  simp

noncomputable def truncate_double_snoc (d : ℕ) (v : Word d) (i j : Fin 3) :
    truncate (show d ≤ d + 2 by omega) (Fin.snoc (Fin.snoc v i) j) = v := by
  rw [truncate_init (show d ≤ d + 1 by omega), Fin.init_snoc,
    truncate_init (show d ≤ d by omega), Fin.init_snoc, truncate_self]

noncomputable def rowElement_supported (d : ℕ) (v : Word d) (p : Equiv.Perm (Fin 3)) :
    SupportedBelow (rowElement d v p) (by omega) v := by
  intro w hw
  induction w using Fin.snocCases with
  | snoc w j =>
    induction w using Fin.snocCases with
    | snoc z i =>
      have hne : z ≠ v := by simpa only [truncate_double_snoc] using hw
      rw [rowElement, action_on_snoc, atLevel_extend_old _ _ (d + 1) le_rfl,
        localPerm_extend_last, lastElement, action_on_snoc,
        atLevel_extend_old _ _ d le_rfl, atLevel_one, localPerm_extend_last]
      simp [hne]

def doubleWordEquiv (d : ℕ) : Word (d + 2) ≃ ((Word d × Fin 3) × Fin 3) where
  toFun w := ((Fin.init (Fin.init w), (Fin.init w) (Fin.last d)), w (Fin.last (d + 1)))
  invFun p := Fin.snoc (Fin.snoc p.1.1 p.1.2) p.2
  left_inv w := by simp
  right_inv p := by rcases p with ⟨⟨v, i⟩, j⟩; simp

noncomputable def doubleWordEquiv_snoc (d : ℕ) (v : Word d) (i j : Fin 3) :
    doubleWordEquiv d (Fin.snoc (Fin.snoc v i) j) = ((v, i), j) := by
  dsimp only [doubleWordEquiv] <;> simp

def doubleLeafHom (d : ℕ) : Aut (d + 2) →* Equiv.Perm ((Word d × Fin 3) × Fin 3) where
  toFun g := (doubleWordEquiv d).permCongr (atLevel g (d + 2) le_rfl)
  map_one' := by apply Equiv.ext; intro x; simp
  map_mul' g h := by
    apply Equiv.ext
    intro x
    simp only [atLevel_mul, Equiv.permCongr_apply, Equiv.Perm.mul_apply,
      Equiv.symm_apply_apply]

noncomputable def twistedRow_of_supported (d : ℕ) (b : Word d) (g : Aut (d + 2))
    (hsupp : SupportedBelow g (by omega) b)
    (hbase : atLevel g d (by omega) b = b)
    (hlocal : localPerm g (d := d) (by omega) b = PCFWavelet.rot) :
    PCFKernelSigns.IsTwistedRowRotation (doubleLeafHom d) b g := by
  refine ⟨fun i => localPerm g (d := d + 1) le_rfl (Fin.snoc b i), ?_, ?_⟩
  · intro i j
    change doubleWordEquiv d (atLevel g (d + 2) le_rfl
      (Fin.snoc (Fin.snoc b i) j)) = _
    rw [action_on_snoc, action_on_snoc, hbase, hlocal]
    exact doubleWordEquiv_snoc d b (PCFWavelet.rot i) _
  · intro c hc i j
    change doubleWordEquiv d (atLevel g (d + 2) le_rfl
      (Fin.snoc (Fin.snoc c i) j)) = _
    rw [hsupp _ (by simpa only [truncate_double_snoc] using hc)]
    exact doubleWordEquiv_snoc d c i j

noncomputable def exists_twistedRow_of_full_three_part (d : ℕ)
    (H : Subgroup (Aut (d + 2)))
    (hH : 3 ^ Nat.card (Vertices (d + 2)) ∣ Nat.card H) (b : Word d) :
    ∃ u ∈ H, PCFKernelSigns.IsTwistedRowRotation (doubleLeafHom d) b u := by
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨a, ha⟩ := PCFSylow.exists_conjugate_le_of_full_prime_power 3
    (Nat.card (Vertices (d + 2))) (evenSylow (d + 2)) (card_evenSylow _) H hH
  let v := (atLevel a d (by omega)).symm b
  let k := localPerm a (d := d) (by omega) v
  let p := k⁻¹ * PCFWavelet.rot * k
  have hp : Equiv.Perm.sign p = 1 := by
    have hr : Equiv.Perm.sign PCFWavelet.rot = 1 := by decide
    simp only [p, map_mul, map_inv, hr, mul_one, inv_mul_cancel]
  let r := rowElement d v p
  let u := a * r * a⁻¹
  have hu : u ∈ H := by
    apply ha
    change (MulAut.conj a) r ∈
      (MulAut.conj a) • (evenSylow (d + 2) : Subgroup (Aut (d + 2)))
    exact Subgroup.smul_mem_pointwise_smul r (MulAut.conj a) _ (rowElement_even d v p hp)
  have hav : atLevel a d (by omega) v = b := Equiv.apply_symm_apply _ b
  have hrfix : atLevel r d (by omega) v = v := by rw [rowElement_base]; rfl
  have hulocal : localPerm u (d := d) (by omega) b = PCFWavelet.rot := by
    have h := localPerm_conjugate_of_fixed a r (by omega) v hrfix
    rw [hav, rowElement_local] at h
    change localPerm u (d := d) (by omega) b = _ at h
    rw [h]
    simp [p, k, mul_assoc]
  have hubase : atLevel u d (by omega) b = b := by
    simp only [u, atLevel_mul, atLevel_inv, rowElement_base, r, mul_one, mul_inv_cancel,
      Equiv.Perm.one_apply]
  have husupp : SupportedBelow u (by omega) b := by
    simpa only [hav] using supportedBelow_conjugate a r (by omega) v
      (rowElement_supported d v p)
  exact ⟨u, hu, twistedRow_of_supported d b u husupp hubase hulocal⟩

end PCFTreeRows

namespace PCFTreeKernel
open PCFTree
open scoped Classical BigOperators

def permReindex {I J : Type*} (E : I ≃ J) : Equiv.Perm I ≃* Equiv.Perm J :=
  { E.permCongr with
    map_mul' := by
      intro p q
      apply Equiv.ext
      intro j
      change E (p (q (E.symm j))) = E (p (E.symm (E (q (E.symm j)))))
      rw [Equiv.symm_apply_apply] }

noncomputable def permReindex_apply {I J : Type*} (E : I ≃ J) (p : Equiv.Perm I) (j : J) :
    permReindex E p j = E (p (E.symm j)) := rfl

def tupleReindex {I J : Type*} (E : I ≃ J) :
    (I → Equiv.Perm (Fin 3)) ≃* (J → Equiv.Perm (Fin 3)) where
  toFun p j := p (E.symm j)
  invFun q i := q (E i)
  left_inv p := by funext i; simp only [Equiv.symm_apply_apply]
  right_inv q := by funext j; simp only [Equiv.apply_symm_apply]
  map_mul' _ _ := rfl

def coordParent {J : Type*} (n : ℕ) (E : Word n ≃ J) :
    Aut (n + 1) →* Equiv.Perm J :=
  (permReindex E).toMonoidHom.comp (levelHom (n + 1) n (by omega))

noncomputable def coordSign {J : Type*} (n : ℕ) (E : Word n ≃ J)
    (g : Aut (n + 1)) : J → ZMod 2 :=
  fun j => outputSign g (d := n) le_rfl (E.symm j)

noncomputable def coordSign_one {J : Type*} (n : ℕ) (E : Word n ≃ J) (j : J) :
    coordSign n E 1 j = 0 := outputSign_one le_rfl (E.symm j)

noncomputable def coordSign_mul {J : Type*} (n : ℕ) (E : Word n ≃ J)
    (g h : Aut (n + 1)) (j : J) :
    coordSign n E (g * h) j = coordSign n E g j +
      coordSign n E h ((coordParent n E g)⁻¹ j) := by
  have hinv : (coordParent n E g)⁻¹ =
      permReindex E ((levelHom (n + 1) n (by omega) g)⁻¹) :=
    ((permReindex E).map_inv _).symm
  change outputSign (g * h) le_rfl (E.symm j) =
    outputSign g le_rfl (E.symm j) +
      outputSign h le_rfl (E.symm ((coordParent n E g)⁻¹ j))
  rw [outputSign_mul, hinv]
  rw [permReindex_apply, Equiv.symm_apply_apply] <;> rfl

noncomputable def coordKernel {J : Type*} (n : ℕ)
    (H : Subgroup (Aut (n + 1))) (E : Word n ≃ J) :
    Subgroup (J → Equiv.Perm (Fin 3)) :=
  (tupleKernel n H).map (tupleReindex E).toMonoidHom

noncomputable def card_coordKernel {J : Type*} (n : ℕ)
    (H : Subgroup (Aut (n + 1))) (E : Word n ≃ J) :
    Nat.card (coordKernel n H E) = Nat.card (tupleKernel n H) :=
  (Nat.card_congr ((tupleReindex E).subgroupMap (tupleKernel n H)).toEquiv).symm

noncomputable def tuple_of_coordKernelSigns {J : Type*} (n : ℕ)
    (H : Subgroup (Aut (n + 1))) (E : Word n ≃ J) (v : J → ZMod 2)
    (hv : v ∈ PCFKernelSigns.kernelSigns (coordParent n E) (coordSign n E)
      (coordSign_one n E) (coordSign_mul n E) H) :
    ∃ q ∈ coordKernel n H E, ∀ j, sign2 (q j) = v j := by
  obtain ⟨g, hg, hπg, hs⟩ := hv
  have hlevel : atLevel g n (by omega) = 1 := by
    have h0 : permReindex E (levelHom (n + 1) n (by omega) g) = 1 := by
      simpa only [coordParent, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] using hπg
    exact (permReindex E).injective (h0.trans (map_one (permReindex E)).symm)
  have hparent : parent n g = 1 := (parent_eq_one_iff_level g).mpr hlevel
  let p : Word n → Equiv.Perm (Fin 3) := fun w => localPerm g (d := n) le_rfl w
  have hp : p ∈ tupleKernel n H := (mem_tupleKernel n H p).mpr ⟨g, hg, hparent, rfl⟩
  refine ⟨tupleReindex E p, Subgroup.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
  intro j
  have h := outputSign_of_fixed g (d := n) le_rfl (E.symm j)
    (by rw [hlevel]; rfl)
  change localSign g (d := n) le_rfl (E.symm j) = v j
  rw [← h]
  exact congrFun hs j

noncomputable def sign_eq_of_sign2_eq (p q : Equiv.Perm (Fin 3)) (h : sign2 p = sign2 q) :
    Equiv.Perm.sign p = Equiv.Perm.sign q := by
  have hf : ∀ p q : Equiv.Perm (Fin 3), sign2 p = sign2 q →
      Equiv.Perm.sign p = Equiv.Perm.sign q := by decide
  exact hf p q h

noncomputable def coordKernel_contains_even {B : Type*} [DecidableEq B] [Fintype B]
    (n : ℕ) (H : Subgroup (Aut (n + 1))) (E : Word n ≃ B × Fin 3)
    (g : Aut (n + 1)) (hg : g ∈ H)
    (hcycle : (atLevel g (n + 1) le_rfl).IsCycleOn Set.univ)
    (haug : ∀ v : B × Fin 3 → ZMod 2, (∀ b, ∑ i, v (b, i) = 0) →
      v ∈ PCFKernelSigns.kernelSigns (coordParent n E) (coordSign n E)
        (coordSign_one n E) (coordSign_mul n E) H) :
    ∀ r : (B × Fin 3) → Equiv.Perm (Fin 3),
      (∀ j, Equiv.Perm.sign (r j) = 1) → r ∈ coordKernel n H E := by
  obtain ⟨p, hp, hpsign⟩ := full_cycle_kernel_element H g hg hcycle
  let q := tupleReindex E p
  have hq : q ∈ coordKernel n H E := Subgroup.mem_map.mpr ⟨p, hp, rfl⟩
  apply PCFActualEven.contains_all_even_of_triple_signs (coordKernel n H E) q hq
  · intro j
    exact (hpsign (E.symm j)).1
  · intro j
    exact (hpsign (E.symm j)).2
  · intro v hv
    obtain ⟨r, hr, hrsign⟩ := tuple_of_coordKernelSigns n H E v (haug v hv)
    refine ⟨r, hr, ?_⟩
    intro j
    rw [← hrsign j]
    exact (sign2_eq_zero_iff _).symm

noncomputable def triple_blockKernel_le {B : Type*} [DecidableEq B] [Fintype B]
    (n : ℕ) (H : Subgroup (Aut (n + 1))) (E : Word n ≃ B × Fin 3)
    (heven : ∀ r : (B × Fin 3) → Equiv.Perm (Fin 3),
      (∀ j, Equiv.Perm.sign (r j) = 1) → r ∈ coordKernel n H E)
    (haug : ∀ v : B × Fin 3 → ZMod 2, (∀ b, ∑ i, v (b, i) = 0) →
      v ∈ PCFKernelSigns.kernelSigns (coordParent n E) (coordSign n E)
        (coordSign_one n E) (coordSign_mul n E) H) :
    PCFBlockCard.blockKernel B (Fin 3) ≤ coordKernel n H E := by
  apply PCFActualEven.contains_of_even_and_sign _ _ heven
  intro r hr
  have hv (b : B) : (∑ i, sign2 (r (b, i))) = 0 :=
    (PCFBlockCard.prod_sign_eq_one_iff _).mp (congrFun hr b)
  obtain ⟨q, hq, hqs⟩ := tuple_of_coordKernelSigns n H E
    (fun j => sign2 (r j)) (haug _ hv)
  exact ⟨q, hq, fun j => sign_eq_of_sign2_eq _ _ (hqs j)⟩

noncomputable def tupleKernel_even_of_coord_even {J : Type*} (n : ℕ)
    (H : Subgroup (Aut (n + 1))) (E : Word n ≃ J)
    (heven : ∀ r : J → Equiv.Perm (Fin 3),
      (∀ j, Equiv.Perm.sign (r j) = 1) → r ∈ coordKernel n H E) :
    ∀ r : Word n → Equiv.Perm (Fin 3),
      (∀ j, Equiv.Perm.sign (r j) = 1) → r ∈ tupleKernel n H := by
  intro r hr
  have h := heven (tupleReindex E r) (fun j => hr (E.symm j))
  obtain ⟨p, hp, hpr⟩ := Subgroup.mem_map.mp h
  have hEq : p = r := (tupleReindex E).injective hpr
  exact hEq ▸ hp

noncomputable def evenLastKernel_le_of_tuple_even (n : ℕ) (H : Subgroup (Aut (n + 1)))
    (heven : ∀ r : Word n → Equiv.Perm (Fin 3),
      (∀ j, Equiv.Perm.sign (r j) = 1) → r ∈ tupleKernel n H) :
    evenLastKernel n ≤ H := by
  intro a ha
  let g : evenLastKernel n := ⟨a, ha⟩
  have hp := heven (fun v => localPerm a (d := n) le_rfl v)
    (fun v => (evenLastKernelEquiv n g v).property)
  obtain ⟨h, hh, hparent, hlocal⟩ := (mem_tupleKernel n H _).mp hp
  have hEq : h = a := by
    rw [← reconstruct h, ← reconstruct a, hparent, evenLastKernel_parent g]
    exact congrArg (extend (1 : Aut n)) hlocal
  exact hEq ▸ hh

noncomputable def kernel_full_three_div (n : ℕ) (H : Subgroup (Aut (n + 1)))
    (heven : ∀ r : Word n → Equiv.Perm (Fin 3),
      (∀ j, Equiv.Perm.sign (r j) = 1) → r ∈ tupleKernel n H) :
    3 ^ (3 ^ n) ∣ Nat.card (tupleKernel n H) := by
  have hE : evenLastKernel n ≤ H := evenLastKernel_le_of_tuple_even n H heven
  let f : evenLastKernel n →* ((parent n).comp H.subtype).ker :=
    { toFun := fun g => ⟨⟨g.val, hE g.property⟩, evenLastKernel_parent g⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  rw [← card_evenLastKernel n, card_tupleKernel n H]
  apply Subgroup.card_dvd_of_injective f
  intro g h heq
  apply Subtype.ext
  exact congrArg (fun x : ((parent n).comp H.subtype).ker => x.val.val) heq

noncomputable def card_vertices_succ (n : ℕ) :
    Nat.card (Vertices (n + 1)) = Nat.card (Vertices n) + 3 ^ n := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma,
    Fintype.card_fun, Fintype.card_fin]
  rw [Fin.sum_univ_castSucc]
  rfl

noncomputable def full_three_part_step (n : ℕ) (H : Subgroup (Aut (n + 1)))
    (heven : ∀ r : Word n → Equiv.Perm (Fin 3),
      (∀ j, Equiv.Perm.sign (r j) = 1) → r ∈ tupleKernel n H)
    (hparent : 3 ^ Nat.card (Vertices n) ∣ Nat.card (H.map (parent n))) :
    3 ^ Nat.card (Vertices (n + 1)) ∣ Nat.card H := by
  rw [card_vertices_succ, pow_add, Nat.mul_comm]
  exact card_dvd_product n H _ _ (kernel_full_three_div n H heven) hparent

end PCFTreeKernel

namespace PCFLocalBranches
open Polynomial
open scoped Classical BigOperators

noncomputable def exists_common_ramification_exponent {K I : Type*}
    [Field K] [Fintype I] (P : I → K[X]) (hP : ∀ i, (P i).natDegree ≠ 0) (p : K) :
    ∃ N : ℕ, N ≠ 0 ∧ ∀ i, ∀ q : (P i - C p).roots.toFinset,
      (P i - C p).rootMultiplicity (q : K) ∣ N := by
  let S : I → Finset K := fun i => (P i - C p).roots.toFinset
  let e : (i : I) → S i → ℕ := fun i q => (P i - C p).rootMultiplicity (q : K)
  have hepos (i : I) (q : S i) : 0 < e i q := by
    have hQ : P i - C p ≠ 0 := by
      intro h
      apply hP i
      calc
        (P i).natDegree = (P i - C p).natDegree := by simp
        _ = 0 := by rw [h]; rfl
    apply (Polynomial.rootMultiplicity_pos hQ).mpr
    exact ((P i - C p).mem_roots hQ).mp (Multiset.mem_toFinset.mp q.property)
  let E : I → ℕ := fun i => ∏ q : S i, e i q
  let N : ℕ := ∏ i, E i
  have hN : N ≠ 0 := Nat.ne_of_gt
    (Finset.prod_pos (fun i _ => Finset.prod_pos (fun q _ => hepos i q)))
  refine ⟨N, hN, ?_⟩
  intro i q
  exact (Finset.dvd_prod_of_mem (e i) (Finset.mem_univ q)).trans
    (Finset.dvd_prod_of_mem E (Finset.mem_univ i))

section OriginalRoots
variable {R K : Type*} [Field R] [Field K] [Algebra R K]

local instance localOriginalLaurentTower : IsScalarTower R K (LaurentSeries K) :=
  IsScalarTower.of_algebraMap_eq (R := R) (S := K) (A := LaurentSeries K) fun _ => rfl

noncomputable def original_genericFiber_map (P : R[X]) (p : K) (N : ℕ) (hN : N ≠ 0) :
    letI : Algebra (RatFunc R) (LaurentSeries K) :=
      (originalParameterEmbedding (R := R) p N hN).toRingHom.toAlgebra
    (genericFiber P).map (algebraMap (RatFunc R) (LaurentSeries K)) =
      laurentFiber (P.map (algebraMap R K)) p N := by
  letI : Algebra (RatFunc R) (LaurentSeries K) :=
    (originalParameterEmbedding (R := R) p N hN).toRingHom.toAlgebra
  change (genericFiber P).map (originalParameterEmbedding (R := R) p N hN).toRingHom = _
  rw [originalParameterEmbedding, genericFiber_map]
  simp only [laurentFiber, Polynomial.map_map,
    ← IsScalarTower.algebraMap_eq R K (LaurentSeries K)]

noncomputable def originalPSRootsEquiv (P : R[X]) (hP : P.natDegree ≠ 0)
    (p : K) (N : ℕ) (hN : N ≠ 0)
    (hcard : Nat.card ((psFiber (P.map (algebraMap R K)) p N).rootSet (PowerSeries K)) =
      (P.map (algebraMap R K)).natDegree) :
    letI : Algebra (RatFunc R) (LaurentSeries K) :=
      (originalParameterEmbedding (R := R) p N hN).toRingHom.toAlgebra
    (psFiber (P.map (algebraMap R K)) p N).rootSet (PowerSeries K) ≃
      (genericFiber P).rootSet (LaurentSeries K) := by
  letI : Algebra (RatFunc R) (LaurentSeries K) :=
    (originalParameterEmbedding (R := R) p N hN).toRingHom.toAlgebra
  have hPm : (P.map (algebraMap R K)).natDegree ≠ 0 := by simpa using hP
  have hset : (laurentFiber (P.map (algebraMap R K)) p N).rootSet (LaurentSeries K) =
      (genericFiber P).rootSet (LaurentSeries K) := by
    simp only [Polynomial.rootSet, Polynomial.aroots_def,
      Algebra.algebraMap_self, Polynomial.map_id, original_genericFiber_map P p N hN]
  exact (Equiv.ofBijective (psRootsToLaurent _ hPm p N)
    (psRootsToLaurent_bijective _ hPm p N hcard)).trans (Equiv.setCongr hset)

noncomputable def originalPSRootsEquiv_val (P : R[X]) (hP : P.natDegree ≠ 0)
    (p : K) (N : ℕ) (hN : N ≠ 0)
    (hcard : Nat.card ((psFiber (P.map (algebraMap R K)) p N).rootSet (PowerSeries K)) =
      (P.map (algebraMap R K)).natDegree)
    (x : (psFiber (P.map (algebraMap R K)) p N).rootSet (PowerSeries K)) :
    letI : Algebra (RatFunc R) (LaurentSeries K) :=
      (originalParameterEmbedding (R := R) p N hN).toRingHom.toAlgebra
    (originalPSRootsEquiv P hP p N hN hcard x).val =
      algebraMap (PowerSeries K) (LaurentSeries K) x.val := by
  rfl

end OriginalRoots

end PCFLocalBranches

namespace PCFCompatibleLocalInertia
open Polynomial PCFLocalBranches PCFGaloisTransport
open scoped Classical BigOperators

section
variable {R K L I : Type*} [Field R] [Field K] [Field L]
variable [Algebra R K] [Algebra R L] [Algebra (RatFunc R) L]
variable [IsScalarTower R (RatFunc R) L] [CharZero K] [IsAlgClosed K]
variable [IsAlgClosed L] [Normal (RatFunc R) L] [Fintype I]

local instance coefficientTower : IsScalarTower R K (LaurentSeries K) :=
  IsScalarTower.of_algebraMap_eq (R := R) (S := K) (A := LaurentSeries K) fun _ => rfl

noncomputable def exists_compatible_local_root_actions (P : I → R[X])
    (hP : ∀ i, (P i).natDegree ≠ 0) (p : K) :
    ∃ N : ℕ, ∃ hN : N ≠ 0, ∃ u : Kˣ, ∃ hu : IsPrimitiveRoot (u : K) N,
      ∃ τ : L ≃ₐ[RatFunc R] L,
      ∃ E : ∀ i, (psFiber ((P i).map (algebraMap R K)) p N).rootSet (PowerSeries K) ≃
          (genericFiber (P i)).rootSet L,
        (∀ i x,
          (E i (psRootRotation ((P i).map (algebraMap R K)) (by simpa using hP i)
            p N u hu.pow_eq_one x)).val = τ (E i x).val) ∧
        (∀ i j (A : R[X]) x y,
          ((A.map (algebraMap R K)).map PowerSeries.C).eval x.val = y.val →
          (A.map (algebraMap R L)).eval (E i x).val = (E j y).val) ∧
        (∀ i, ∀ q ∈ ((P i).map (algebraMap R K) - C p).roots.toFinset,
          Nat.card {x : (psFiber ((P i).map (algebraMap R K)) p N).rootSet (PowerSeries K) //
              PowerSeries.constantCoeff x.val = q} =
            ((P i).map (algebraMap R K) - C p).rootMultiplicity q ∧
          (psRootRotation ((P i).map (algebraMap R K)) (by simpa using hP i)
            p N u hu.pow_eq_one).IsCycleOn
              {x | PowerSeries.constantCoeff x.val = q}) := by
  let Pm : I → K[X] := fun i => (P i).map (algebraMap R K)
  have hPm (i : I) : (Pm i).natDegree ≠ 0 := by simpa [Pm] using hP i
  obtain ⟨N, hN, hdiv⟩ := exists_common_ramification_exponent Pm hPm p
  letI : NeZero N := ⟨hN⟩
  letI : NeZero (N : K) := ⟨Nat.cast_ne_zero.mpr hN⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K N
  let u : Kˣ := (hζ.isUnit hN).unit
  have hu : IsPrimitiveRoot (u : K) N := by simpa only [u, IsUnit.unit_spec] using hζ
  have hcycles (i : I) := psCenterCycles_of_multiplicities_dvd
    (Pm i) (hPm i) p N hN (hdiv i) u hu
  have hcard (i : I) : Nat.card ((psFiber (Pm i) p N).rootSet (PowerSeries K)) =
      (Pm i).natDegree :=
    card_psRoots_of_center_cards (Pm i) (hPm i) p N hN
      (fun q hq => (hcycles i q hq).1)
  letI : Algebra (RatFunc R) (LaurentSeries K) :=
    (originalParameterEmbedding (R := R) p N hN).toRingHom.toAlgebra
  letI : IsScalarTower R (RatFunc R) (LaurentSeries K) :=
    IsScalarTower.of_algebraMap_eq (R := R) (S := RatFunc R) (A := LaurentSeries K)
      (fun r => ((originalParameterEmbedding (R := R) p N hN).commutes r).symm)
  let Q : I → (RatFunc R)[X] := fun i => genericFiber (P i)
  have hQ (i : I) : Q i ≠ 0 := by
    intro h
    apply hP i
    have hd : (Q i).natDegree = (P i).natDegree := by
      simp only [Q, genericFiber, Polynomial.natDegree_sub_C, Polynomial.natDegree_map]
    rw [← hd, h]
    rfl
  let F : (RatFunc R)[X] := ∏ i, Q i
  have hF : F ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hQ i)
  have hQdiv (i : I) : Q i ∣ F := Finset.dvd_prod_of_mem Q (Finset.mem_univ i)
  have hsplit : (F.map (algebraMap (RatFunc R) (LaurentSeries K))).Splits := by
    rw [show F = ∏ i, Q i from rfl, Polynomial.map_prod]
    apply Polynomial.Splits.prod
    intro i _
    exact original_genericFiber_splits (P i) p N hN
      (ramified_parameter_splits_of_multiplicities_dvd
        (Pm i) (hPm i) p N hN (hdiv i))
  letI : Fact ((F.map (algebraMap (RatFunc R) (LaurentSeries K))).Splits) := ⟨hsplit⟩
  letI : Fact ((F.map (algebraMap (RatFunc R) L)).Splits) := ⟨IsAlgClosed.splits _⟩
  let ρ := originalParameterRotation (R := R) p N hN u hu.pow_eq_one
  obtain ⟨τ, hτ⟩ := Polynomial.Gal.restrict_surjective F L
    (Polynomial.Gal.restrict F (LaurentSeries K) ρ)
  let A : ∀ i, (psFiber (Pm i) p N).rootSet (PowerSeries K) ≃
      (Q i).rootSet (LaurentSeries K) :=
    fun i => originalPSRootsEquiv (P i) (hP i) p N hN (hcard i)
  let B : ∀ i, (Q i).rootSet (LaurentSeries K) ≃ (Q i).rootSet L :=
    fun i => factorTransport F (Q i) hF (hQ i) (hQdiv i)
  let E : ∀ i, (psFiber (Pm i) p N).rootSet (PowerSeries K) ≃ (Q i).rootSet L :=
    fun i => (A i).trans (B i)
  refine ⟨N, hN, u, hu, τ, E, ?_, ?_, hcycles⟩
  · intro i x
    have hx : A i (psRootRotation (Pm i) (hPm i) p N u hu.pow_eq_one x) =
        ambientRootPerm (Q i) ρ (A i x) := by
      apply Subtype.ext
      change (A i (psRootRotation (Pm i) (hPm i) p N u hu.pow_eq_one x)).val = ρ (A i x).val
      rw [originalPSRootsEquiv_val, psRootRotation_val, originalPSRootsEquiv_val]
      change algebraMap (PowerSeries K) (LaurentSeries K)
        (PowerSeries.rescale (u : K) x.val) =
          laurentRotate u (algebraMap (PowerSeries K) (LaurentSeries K) x.val)
      rw [laurentRotate_coe]
    change (B i (A i (psRootRotation (Pm i) (hPm i) p N u hu.pow_eq_one x))).val = _
    rw [hx]
    exact factorTransport_commutes F (Q i) hF (hQ i) (hQdiv i) ρ τ hτ (A i x)
  · intro i j C x y hxy
    have hLaurent : ((C.map (algebraMap R (RatFunc R))).map
        (algebraMap (RatFunc R) (LaurentSeries K))).eval (A i x).val = (A j y).val := by
      rw [originalPSRootsEquiv_val, originalPSRootsEquiv_val]
      have h := powerSeries_to_laurent_eval (C.map (algebraMap R K)) x.val
      rw [hxy] at h
      simpa only [Polynomial.map_map,
        ← IsScalarTower.algebraMap_eq R K (LaurentSeries K),
        ← IsScalarTower.algebraMap_eq R (RatFunc R) (LaurentSeries K)] using h.symm
    change (C.map (algebraMap R L)).eval (B i (A i x)).val = (B j (A j y)).val
    have h := factorTransport_eval (L := L) F (Q i) (Q j) (C.map (algebraMap R (RatFunc R)))
      hF (hQ i) (hQ j) (hQdiv i) (hQdiv j) (A i x) (A j y) hLaurent
    simpa only [B, Polynomial.map_map, ← IsScalarTower.algebraMap_eq R (RatFunc R) L] using h

end
end PCFCompatibleLocalInertia

namespace PCFModelCounts
open PCFTree PCFTreeKernel
open scoped Classical BigOperators

noncomputable def card_hom_fiber_le {G H : Type*} [Group G] [Group H] [Fintype G]
    (f : G →* H) (b : H) : Nat.card {g : G // f g = b} ≤ Nat.card f.ker := by
  by_cases h : Nonempty {g : G // f g = b}
  · obtain ⟨x⟩ := h
    have hc := MonoidHom.card_fiber_eq_of_mem_range f
      (x := b) (y := (1 : H)) ⟨x.val, x.property⟩ ⟨1, map_one f⟩
    have heq : Nat.card {g : G // f g = b} = Nat.card f.ker := by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_subtype,
        MonoidHom.mem_ker] using hc
    exact heq.le
  · letI : IsEmpty {g : G // f g = b} := ⟨fun x => h ⟨x⟩⟩
    simp only [Nat.card_eq_fintype_card, Fintype.card_eq_zero, zero_le]

noncomputable def extensionEquiv (n : ℕ) :
    Aut (n + 1) ≃ Aut n × (Word n → Equiv.Perm (Fin 3)) where
  toFun g := (parent n g, fun v => localPerm g (d := n) le_rfl v)
  invFun p := extend p.1 p.2
  left_inv g := reconstruct g
  right_inv p := by
    apply Prod.ext
    · exact parent_extend _ _
    · funext v
      exact localPerm_extend_last _ _ v

noncomputable def card_allowed_extension_le {B J : Type*} [Fintype B] [Fintype J]
    (n : ℕ) (E : Word n ≃ B × J)
    (S : Aut (n + 1) → Prop) (T : Aut n → Prop)
    (syndrome : Aut n → B → ℤˣ)
    (hparent : ∀ g, S g → T (parent n g))
    (hparity : ∀ g, S g →
      PCFBlockCard.blockSignHom B J
        (tupleReindex E (fun v => localPerm g (d := n) le_rfl v)) = syndrome (parent n g)) :
    Nat.card {g : Aut (n + 1) // S g} ≤
      Nat.card {g : Aut n // T g} * Nat.card (PCFBlockCard.blockKernel B J) := by
  let A := {g : Aut (n + 1) // S g}
  let C := {g : Aut n // T g}
  let f := PCFBlockCard.blockSignHom B J
  let F := fun p : C => {r : (B × J) → Equiv.Perm (Fin 3) // f r = syndrome p.val}
  let ψ : A → Σ p : C, F p := fun g =>
    ⟨⟨parent n g.val, hparent g.val g.property⟩,
      ⟨tupleReindex E (fun v => localPerm g.val (d := n) le_rfl v),
        hparity g.val g.property⟩⟩
  have hinj : Function.Injective ψ := by
    intro g h heq
    have hp : parent n g.val = parent n h.val :=
      congrArg (fun z : Σ p : C, F p => z.1.val) heq
    have hr : tupleReindex E (fun v => localPerm g.val (d := n) le_rfl v) =
        tupleReindex E (fun v => localPerm h.val (d := n) le_rfl v) :=
      congrArg (fun z : Σ p : C, F p => z.2.val) heq
    apply Subtype.ext
    apply (extensionEquiv n).injective
    exact Prod.ext hp ((tupleReindex E).injective hr)
  calc
    Nat.card A ≤ Nat.card (Σ p : C, F p) := Nat.card_le_card_of_injective ψ hinj
    _ = ∑ p : C, Nat.card (F p) := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]
    _ ≤ ∑ _p : C, Nat.card f.ker :=
      Finset.sum_le_sum (fun p _ => card_hom_fiber_le f (syndrome p.val))
    _ = Nat.card C * Nat.card (PCFBlockCard.blockKernel B J) := by
      simp [f, PCFBlockCard.blockKernel, Nat.card_eq_fintype_card]

end PCFModelCounts

namespace PCFCoboundary
variable {G I A : Type*} [Group G] [AddCommGroup A]
variable (π : G →* Equiv.Perm I) (s : G → I → A)
variable (hone : ∀ i, s 1 i = 0)
variable (hmul : ∀ g h i, s (g * h) i = s g i + s h ((π g)⁻¹ i))
include hone hmul

noncomputable def conjugate_vanishes (H : Subgroup G) (κ : I → A)
    (hκ : ∀ g ∈ H, s g = κ - fun i => κ ((π g)⁻¹ i))
    (a : G) (ha : s a = κ) :
    ∀ g ∈ H, s (a⁻¹ * g * a) = 0 := by
  intro g hg
  funext i
  change s (a⁻¹ * g * a) i = 0
  have hgi := hκ g hg
  calc
    s (a⁻¹ * g * a) i = -s a (π a i) + s g (π a i) +
        s a ((π g)⁻¹ (π a i)) := by
      simp only [hmul, map_mul, map_inv, mul_inv_rev, inv_inv,
        Equiv.Perm.mul_apply]
      rw [PCFSignCocycle.inverse_value π s hone hmul a i]
    _ = -κ (π a i) + (κ (π a i) - κ ((π g)⁻¹ (π a i))) +
        κ ((π g)⁻¹ (π a i)) := by rw [ha, hgi]; rfl
    _ = 0 := by abel

end PCFCoboundary

namespace PCFCenteredReturns
open scoped Classical BigOperators

noncomputable def invariant_pow {X I : Type*} (p : Equiv.Perm X) (C : X → I)
    (hC : ∀ x, C (p x) = C x) (n : ℕ) (x : X) : C ((p ^ n) x) = C x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, hC, ih]

noncomputable def exists_above_center {X Y I J : Type*} [Fintype Y]
    (p : Equiv.Perm X) (q : Equiv.Perm Y) (r : X → Y)
    (CX : X → I) (CY : Y → J) (f : I → J)
    (hpC : ∀ x, CX (p x) = CX x)
    (hparent : ∀ x, CY (r x) = f (CX x))
    (hcomm : ∀ x, r (p x) = q (r x))
    (a : I) (x : X) (hx : CX x = a) (y : Y) (hy : CY y = f a)
    (hYcycle : q.IsCycleOn {z | CY z = f a}) :
    ∃ z : X, r z = y ∧ CX z = a := by
  have hrx : r x ∈ {z | CY z = f a} := by
    change CY (r x) = f a
    rw [hparent, hx]
  obtain ⟨n, hn⟩ := hYcycle.exists_pow_eq' (Set.toFinite _) hrx hy
  exact ⟨(p ^ n) x, (PCFCyclicFibers.equivariant_pow p q r hcomm n x).trans hn,
    (invariant_pow p CX hpC n x).trans hx⟩

noncomputable def center_return_cycle_and_card {X Y I J : Type*} [Fintype X] [Fintype Y]
    (p : Equiv.Perm X) (q : Equiv.Perm Y) (r : X → Y)
    (CX : X → I) (CY : Y → J) (f : I → J)
    (hpC : ∀ x, CX (p x) = CX x) (hqC : ∀ y, CY (q y) = CY y)
    (hparent : ∀ x, CY (r x) = f (CX x))
    (hcomm : ∀ x, r (p x) = q (r x))
    (y : Y) (a : I) (x₀ : X) (hx₀ : r x₀ = y) (hc₀ : CX x₀ = a)
    (M e : ℕ)
    (hXcard : Nat.card {x : X // CX x = a} = M * e)
    (hYcard : Nat.card {z : Y // CY z = CY y} = M)
    (hXcycle : p.IsCycleOn {x | CX x = a})
    (hYcycle : q.IsCycleOn {z | CY z = CY y}) :
    Nat.card {x : X // r x = y ∧ CX x = a} = e ∧
      (p ^ M).IsCycleOn {x | r x = y ∧ CX x = a} := by
  let XA := {x : X // CX x = a}
  let YB := {z : Y // CY z = CY y}
  have hfa : f a = CY y := by rw [← hc₀, ← hparent x₀, hx₀]
  let pA : Equiv.Perm XA := p.subtypePerm (fun x => by rw [hpC])
  let qB : Equiv.Perm YB := q.subtypePerm (fun z => by rw [hqC])
  have hpA : pA.IsCycleOn Set.univ := hXcycle.subtypePerm
  have hqB : qB.IsCycleOn Set.univ := hYcycle.subtypePerm
  let rAB : XA → YB := fun x => ⟨r x.val, by rw [hparent, x.property, hfa]⟩
  have hrAB (x : XA) : rAB (pA x) = qB (rAB x) := Subtype.ext (hcomm x.val)
  let xA : XA := ⟨x₀, hc₀⟩
  let yB : YB := ⟨y, rfl⟩
  have hxAB : rAB xA = yB := Subtype.ext hx₀
  have hsurj : Function.Surjective rAB := by
    intro z
    have hqB' : qB.IsCycleOn (Finset.univ : Finset YB) := by simpa using hqB
    obtain ⟨n, _, hn⟩ := hqB'.exists_pow_eq (Finset.mem_univ (rAB xA)) (Finset.mem_univ z)
    exact ⟨(pA ^ n) xA, (PCFCyclicFibers.equivariant_pow pA qB rAB hrAB n xA).trans hn⟩
  have hYM : Fintype.card YB = M := by
    simpa only [Nat.card_eq_fintype_card] using hYcard
  have hXM : Fintype.card XA = Fintype.card YB * e := by
    rw [hYM]
    simpa only [Nat.card_eq_fintype_card] using hXcard
  have hreturnCard := PCFCyclicFibers.card_return_fiber pA qB rAB hpA hsurj hrAB e hXM yB
  rw [Fintype.card_eq_nat_card] at hreturnCard
  have hYN : Nat.card YB = M := hYcard
  let Z := {x : X // r x = y ∧ CX x = a}
  let swap : {x : XA // rAB x = yB} ≃ Z :=
    { toFun := fun x => ⟨x.val.val, congrArg Subtype.val x.property, x.val.property⟩
      invFun := fun x => ⟨⟨x.val, x.property.2⟩, Subtype.ext x.property.1⟩
      left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      right_inv := fun _ => Subtype.ext rfl }
  have hZcard : Nat.card Z = e := by
    rw [← Nat.card_congr swap]
    exact hreturnCard
  refine ⟨hZcard, ?_⟩
  have hqfix : (q ^ M) y = y := by
    have h := Equiv.congr_fun (PCFCyclicFibers.cycleOn_univ_pow_card qB hqB) yB
    have hv := congrArg Subtype.val h
    dsimp only [qB] at hv
    rw [Equiv.Perm.subtypePerm_pow] at hv
    change (q ^ Fintype.card YB) y = y at hv
    rw [Fintype.card_eq_nat_card, hYN] at hv
    exact hv
  let S : Set X := {x | r x = y ∧ CX x = a}
  have hpreserve (x : X) : (p ^ M) x ∈ S ↔ x ∈ S := by
    change r ((p ^ M) x) = y ∧ CX ((p ^ M) x) = a ↔ r x = y ∧ CX x = a
    rw [PCFCyclicFibers.equivariant_pow p q r hcomm, invariant_pow p CX hpC]
    constructor
    · rintro ⟨hrx, hcx⟩
      exact ⟨(q ^ M).injective (hrx.trans hqfix.symm), hcx⟩
    · rintro ⟨hrx, hcx⟩
      exact ⟨by rw [hrx, hqfix], hcx⟩
  have hbij : Set.BijOn (p ^ M) S S := by
    refine ⟨fun x hx => (hpreserve x).mpr hx, (p ^ M).injective.injOn, ?_⟩
    intro z hz
    refine ⟨(p ^ M).symm z, ?_, (p ^ M).apply_symm_apply z⟩
    apply (hpreserve ((p ^ M).symm z)).mp
    simpa only [Equiv.apply_symm_apply] using hz
  apply PCFLocalBranches.cycleOn_of_surjective_local_orbit (p ^ M) S hbij x₀ ⟨hx₀, hc₀⟩
  intro z hz
  let zA : XA := ⟨z, hz.2⟩
  have hzAB : rAB zA = yB := Subtype.ext hz.1
  obtain ⟨n, hn⟩ := PCFCyclicFibers.return_orbit_surjective pA qB rAB hpA hsurj hrAB
    xA zA (hxAB.trans hzAB.symm)
  refine ⟨n, ?_⟩
  have hv := congrArg Subtype.val hn
  dsimp only [pA] at hv
  rw [Equiv.Perm.subtypePerm_pow] at hv
  change (p ^ (Fintype.card YB * n)) x₀ = z at hv
  rw [Fintype.card_eq_nat_card, hYN] at hv
  simpa only [pow_mul] using hv

end PCFCenteredReturns

namespace PCFTreePeriods
open PCFTree

noncomputable def atLevel_pow_fixed {n d : ℕ} (g : Aut n) (hd : d ≤ n) (v : Word d)
    (hfix : atLevel g d hd v = v) (k : ℕ) : atLevel (g ^ k) d hd v = v := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', atLevel_mul, Equiv.Perm.mul_apply, ih, hfix]

noncomputable def localPerm_pow_of_fixed {n d : ℕ} (g : Aut n) (hd : d + 1 ≤ n) (v : Word d)
    (hfix : atLevel g d (by omega) v = v) (k : ℕ) :
    localPerm (g ^ k) hd v = localPerm g hd v ^ k := by
  induction k with
  | zero => exact localPerm_one hd v
  | succ k ih =>
    rw [pow_succ', localPerm_mul, atLevel_pow_fixed g (by omega) v hfix k, ih, pow_succ']

noncomputable def localPerm_period_iff {n d : ℕ} (g : Aut n) (hd : d + 1 ≤ n) (v : Word d)
    (hfix : atLevel g d (by omega) v = v) (i : Fin 3) (k : ℕ) :
    (localPerm g hd v ^ k) i = i ↔
      atLevel (g ^ k) (d + 1) hd (Fin.snoc v i) = Fin.snoc v i := by
  rw [action_on_snoc, atLevel_pow_fixed g (by omega) v hfix k,
    localPerm_pow_of_fixed g hd v hfix k]
  constructor
  · intro h
    rw [h]
  · intro h
    simpa only [Fin.snoc_last] using congrArg (fun w : Word (d + 1) => w (Fin.last d)) h

noncomputable def localPerm_sign_pow_of_fixed {n d : ℕ} (g : Aut n) (hd : d + 1 ≤ n) (v : Word d)
    (hfix : atLevel g d (by omega) v = v) (k : ℕ) :
    Equiv.Perm.sign (localPerm (g ^ k) hd v) = Equiv.Perm.sign (localPerm g hd v) ^ k := by
  rw [localPerm_pow_of_fixed g hd v hfix k, map_pow]

end PCFTreePeriods

namespace PCFInertiaSign
open scoped Classical

noncomputable def sign_even_iff_periods_one (p : S3) (e : Fin 3 → ℕ)
    (he : ∀ i, e i = 1 ∨ e i = 2)
    (hperiod : ∀ i k, (p ^ k) i = i ↔ e i ∣ k) :
    Equiv.Perm.sign p = 1 ↔ ∀ i, e i = 1 := by
  have hp2 : p ^ 2 = 1 := by
    apply Equiv.ext
    intro i
    change (p ^ 2) i = i
    apply (hperiod i 2).mpr
    rcases he i with h | h <;> rw [h] <;> decide
  rw [sign_even_iff_eq_one_of_square_one p hp2]
  constructor
  · intro hp i
    have hfix : (p ^ 1) i = i := by simp only [pow_one, hp, Equiv.Perm.one_apply]
    simpa only [Nat.dvd_one] using (hperiod i 1).mp hfix
  · intro hs
    apply Equiv.ext
    intro i
    have h := (hperiod i 1).mpr (by simpa only [hs i] using (dvd_rfl : (1 : ℕ) ∣ 1))
    simpa only [pow_one, Equiv.Perm.one_apply] using h

end PCFInertiaSign

namespace PCFTreePeriods
open PCFTree

noncomputable def local_sign_even_iff_periods_one {n d : ℕ} (g : Aut n) (hd : d + 1 ≤ n)
    (v : Word d) (hfix : atLevel g d (by omega) v = v) (e : Fin 3 → ℕ)
    (he : ∀ i, e i = 1 ∨ e i = 2)
    (hperiod : ∀ i k, atLevel (g ^ k) (d + 1) hd (Fin.snoc v i) = Fin.snoc v i ↔ e i ∣ k) :
    Equiv.Perm.sign (localPerm g hd v) = 1 ↔ ∀ i, e i = 1 := by
  exact PCFInertiaSign.sign_even_iff_periods_one (localPerm g hd v) e he
    (fun i k => (localPerm_period_iff g hd v hfix i k).trans (hperiod i k))

end PCFTreePeriods

namespace PCFTreeKernel
open PCFTree
open scoped Classical BigOperators

noncomputable def mem_of_even_and_sign {J : Type*} (K : Subgroup (J → Equiv.Perm (Fin 3)))
    (heven : ∀ r : J → Equiv.Perm (Fin 3),
      (∀ j, Equiv.Perm.sign (r j) = 1) → r ∈ K)
    (r q : J → Equiv.Perm (Fin 3)) (hq : q ∈ K)
    (hsg : ∀ j, Equiv.Perm.sign (q j) = Equiv.Perm.sign (r j)) : r ∈ K := by
  have hd : r * q⁻¹ ∈ K := heven _ (by
    intro j
    change Equiv.Perm.sign (r j * (q j)⁻¹) = 1
    rw [map_mul, map_inv, hsg j, mul_inv_cancel])
  simpa only [inv_mul_cancel_right] using K.mul_mem hd hq

noncomputable def triple_kernel_card_lower {B : Type*} [DecidableEq B] [Fintype B]
    (n : ℕ) (H : Subgroup (Aut (n + 1))) (E : Word n ≃ B × Fin 3)
    (heven : ∀ r : (B × Fin 3) → Equiv.Perm (Fin 3),
      (∀ j, Equiv.Perm.sign (r j) = 1) → r ∈ coordKernel n H E)
    (haug : ∀ v : B × Fin 3 → ZMod 2, (∀ b, ∑ i, v (b, i) = 0) →
      v ∈ PCFKernelSigns.kernelSigns (coordParent n E) (coordSign n E)
        (coordSign_one n E) (coordSign_mul n E) H) :
    108 ^ Nat.card B ≤ Nat.card (tupleKernel n H) := by
  have hL := triple_blockKernel_le n H E heven haug
  have h := Nat.card_le_card_of_injective (Subgroup.inclusion hL) (Subgroup.inclusion_injective hL)
  rwa [card_coordKernel, PCFBlockCard.card_tripleKernel] at h

noncomputable def nine_kernel_card_lower {B : Type*} [DecidableEq B] [Fintype B]
    (n : ℕ) (H : Subgroup (Aut (n + 1))) (E : Word n ≃ (B × Fin 3) × Fin 3)
    (heven : ∀ r : ((B × Fin 3) × Fin 3) → Equiv.Perm (Fin 3),
      (∀ j, Equiv.Perm.sign (r j) = 1) → r ∈ coordKernel n H E)
    (haug : ∀ v : (B × Fin 3) × Fin 3 → ZMod 2,
      (∀ b, ∑ i, ∑ j, v ((b, i), j) = 0) →
      v ∈ PCFKernelSigns.kernelSigns (coordParent n E) (coordSign n E)
        (coordSign_one n E) (coordSign_mul n E) H) :
    5038848 ^ Nat.card B ≤ Nat.card (tupleKernel n H) := by
  let L := PCFBlockCard.blockKernel B (Fin 3 × Fin 3)
  let rearrange : L → (((B × Fin 3) × Fin 3) → Equiv.Perm (Fin 3)) :=
    fun r z => r.val (z.1.1, (z.1.2, z.2))
  have hmem (r : L) : rearrange r ∈ coordKernel n H E := by
    have hv (b : B) : (∑ i, ∑ j, sign2 (rearrange r ((b, i), j))) = 0 := by
      have hs := (PCFBlockCard.prod_sign_eq_one_iff
        (fun ij : Fin 3 × Fin 3 => r.val (b, ij))).mp (congrFun r.property b)
      simpa only [Fintype.sum_prod_type, rearrange, PCFParity.parity, PCFTree.sign2] using hs
    obtain ⟨q, hq, hqs⟩ := tuple_of_coordKernelSigns n H E
      (fun j => sign2 (rearrange r j)) (haug _ hv)
    exact mem_of_even_and_sign (coordKernel n H E) heven (rearrange r) q hq
      (fun j => sign_eq_of_sign2_eq _ _ (hqs j))
  let F : L → coordKernel n H E := fun r => ⟨rearrange r, hmem r⟩
  have hFinj : Function.Injective F := by
    intro r s hrs
    apply Subtype.ext
    funext z
    rcases z with ⟨b, i, j⟩
    exact congrFun (congrArg Subtype.val hrs) ((b, i), j)
  have h := Nat.card_le_card_of_injective F hFinj
  rwa [card_coordKernel, PCFBlockCard.card_nineKernel] at h

end PCFTreeKernel

namespace PCFCenteredTree
open Polynomial PCFTree PCFRamification PCFLocalBranches
open scoped Classical

noncomputable def cycleOn_equiv_centers {X Y A : Type*} [Finite X]
    (E : X ≃ Y) (p : Equiv.Perm X) (q : Equiv.Perm Y)
    (hcomm : ∀ x, E (p x) = q (E x)) (C : X → A) (a : A)
    (hp : p.IsCycleOn {x | C x = a}) :
    q.IsCycleOn {y | C (E.symm y) = a} := by
  let S : Set X := {x | C x = a}
  let T : Set Y := {y | C (E.symm y) = a}
  have hinv (y : Y) : E.symm (q y) = p (E.symm y) := by
    apply E.injective
    simp only [Equiv.apply_symm_apply, hcomm]
  have hpreserve (y : Y) : q y ∈ T ↔ y ∈ T := by
    change C (E.symm (q y)) = a ↔ C (E.symm y) = a
    rw [hinv]
    exact hp.apply_mem_iff
  have hbij : Set.BijOn q T T := by
    refine ⟨fun y hy => (hpreserve y).mpr hy, q.injective.injOn, ?_⟩
    intro y hy
    refine ⟨q.symm y, ?_, q.apply_symm_apply y⟩
    apply (hpreserve (q.symm y)).mp
    simpa only [Equiv.apply_symm_apply] using hy
  rcases Set.eq_empty_or_nonempty S with hS | ⟨x, hx⟩
  · have hT : T = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      have : E.symm y ∈ S := hy
      rw [hS] at this
      exact this
    rw [show {y | C (E.symm y) = a} = T from rfl, hT]
    exact Equiv.Perm.isCycleOn_empty
  · apply cycleOn_of_surjective_local_orbit q T hbij (E x)
      (by simpa only [T, S, Set.mem_setOf_eq, Equiv.symm_apply_apply] using hx)
    intro y hy
    obtain ⟨k, hk⟩ := hp.exists_pow_eq' (Set.toFinite _) hx hy
    refine ⟨k, ?_⟩
    exact (PCFCyclicFibers.equivariant_pow p q E hcomm k x).symm.trans
      ((congrArg E hk).trans (E.apply_symm_apply y))

noncomputable def cycle_period_of_card {X A : Type*} [Fintype X]
    (g : Equiv.Perm X) (C : X → A) (a : A) (e : ℕ)
    (hcycle : g.IsCycleOn {x | C x = a})
    (hcard : Nat.card {x : X // C x = a} = e)
    (x : X) (hx : C x = a) (k : ℕ) : (g ^ k) x = x ↔ e ∣ k := by
  let S : Set X := {x | C x = a}
  have hc : g.IsCycleOn S.toFinset := by simpa only [Set.coe_toFinset] using hcycle
  have hs : S.toFinset.card = e := by
    rw [← Nat.card_eq_card_toFinset]
    exact hcard
  rw [hc.pow_apply_eq (by simpa only [Set.mem_toFinset, S, Set.mem_setOf_eq] using hx), hs]

structure Profile {K : Type*} [Field K] (f : K[X]) (p : K)
    (n : ℕ) (g : Aut n) where
  center : ∀ d : Fin (n + 1), Word d.val → K
  root : ∀ d w, (iteratePolynomial f d.val).eval (center d w) = p
  parent : ∀ (d : Fin n) (w : Word (d.val + 1)),
    f.eval (center d.succ w) = center d.castSucc (Fin.init w)
  card : ∀ (d : Fin (n + 1)) q, (iteratePolynomial f d.val).eval q = p →
    Nat.card {w : Word d.val // center d w = q} =
      (iteratePolynomial f d.val - C p).rootMultiplicity q
  cycle : ∀ (d : Fin (n + 1)) q, (iteratePolynomial f d.val).eval q = p →
    (atLevel g d.val (Nat.le_of_lt_succ d.isLt)).IsCycleOn {w | center d w = q}

noncomputable def Profile.period {K : Type*} [Field K] {f : K[X]} {p : K} {n : ℕ} {g : Aut n}
    (D : Profile f p n g) (d : Fin (n + 1)) (w : Word d.val) (k : ℕ) :
    atLevel (g ^ k) d.val (Nat.le_of_lt_succ d.isLt) w = w ↔
      (iteratePolynomial f d.val - C p).rootMultiplicity (D.center d w) ∣ k := by
  change ((levelHom n d.val (Nat.le_of_lt_succ d.isLt)) (g ^ k)) w = w ↔ _
  rw [map_pow]
  exact cycle_period_of_card _ _ _ _ (D.cycle d (D.center d w) (D.root d w))
    (D.card d (D.center d w) (D.root d w)) w rfl k

noncomputable def psRoot_center_eval {K : Type*} [Field K] (P : K[X]) (hP : P.natDegree ≠ 0)
    (p : K) (N : ℕ) (hN : N ≠ 0)
    (x : (psFiber P p N).rootSet (PowerSeries K)) :
    P.eval (PowerSeries.constantCoeff x.val) = p := by
  have h := congrArg PowerSeries.constantCoeff ((mem_psFiber P hP p N x.val).mp x.property)
  rw [constantCoeff_eval] at h
  simpa only [Polynomial.map_map, PowerSeries.constantCoeff_comp_C, Polynomial.map_id,
    map_add, PowerSeries.constantCoeff_C, map_pow, PowerSeries.constantCoeff_X,
    zero_pow hN, add_zero] using h

noncomputable def psParent {K : Type*} [Field K] (P : K[X])
    (hP : P.natDegree ≠ 0) (d : ℕ) (p : K) (N : ℕ)
    (x : (psFiber (iteratePolynomial P (d + 1)) p N).rootSet (PowerSeries K)) :
    (psFiber (iteratePolynomial P d) p N).rootSet (PowerSeries K) :=
  ⟨(P.map PowerSeries.C).eval x.val, by
    apply (mem_psFiber _ (by simpa only [natDegree_iteratePolynomial] using pow_ne_zero d hP)
      p N _).mpr
    have h := (mem_psFiber _
      (by simpa only [natDegree_iteratePolynomial] using pow_ne_zero (d + 1) hP)
      p N x.val).mp x.property
    simpa only [iteratePolynomial, Polynomial.map_comp, Polynomial.eval_comp] using h⟩

noncomputable def nonconstant_sub_C {K : Type*} [Field K] (P : K[X])
    (hP : P.natDegree ≠ 0) (p : K) : P - C p ≠ 0 := by
  intro h
  apply hP
  have hd := congrArg Polynomial.natDegree h
  simpa only [Polynomial.natDegree_sub_C, Polynomial.natDegree_zero] using hd

noncomputable def Profile.positive {K : Type*} [Field K] {f : K[X]} {p : K} {n : ℕ} {g : Aut n}
    (D : Profile f p n g) (hf : f.natDegree ≠ 0)
    (d : Fin (n + 1)) (w : Word d.val) :
    0 < (iteratePolynomial f d.val - C p).rootMultiplicity (D.center d w) := by
  apply (Polynomial.rootMultiplicity_pos (nonconstant_sub_C _
    (by simpa only [natDegree_iteratePolynomial] using pow_ne_zero d.val hf) p)).mpr
  simpa only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
    using D.root d w

noncomputable def Profile.center_invariant {K : Type*} [Field K] {f : K[X]} {p : K} {n : ℕ} {g : Aut n}
    (D : Profile f p n g) (d : Fin (n + 1)) (w : Word d.val) :
    D.center d (atLevel g d.val (by omega) w) = D.center d w :=
  (D.cycle d (D.center d w) (D.root d w)).1.mapsTo rfl

noncomputable def Profile.multiplicity_succ {K : Type*} [Field K] {f : K[X]} {p : K} {n : ℕ} {g : Aut n}
    (D : Profile f p n g) (hf : f.natDegree ≠ 0)
    (d : Fin n) (w : Word (d.val + 1)) :
    (iteratePolynomial f (d.val + 1) - C p).rootMultiplicity (D.center d.succ w) =
      (iteratePolynomial f d.val - C p).rootMultiplicity (D.center d.castSucc (Fin.init w)) *
        (f - C (f.eval (D.center d.succ w))).rootMultiplicity (D.center d.succ w) := by
  have hI : (iteratePolynomial f d.val).natDegree ≠ 0 := by
    rw [natDegree_iteratePolynomial]
    exact pow_ne_zero d.val hf
  rw [iteratePolynomial, rootMultiplicity_comp_sub_C _ _ p _
    (nonconstant_sub_C _ hI p) (nonconstant_sub_C f hf _), D.parent d w]

noncomputable def Profile.exists_center {K : Type*} [Field K] {f : K[X]} {p : K} {n : ℕ} {g : Aut n}
    (D : Profile f p n g) (hf : f.natDegree ≠ 0)
    (d : Fin (n + 1)) (q : K) (hq : (iteratePolynomial f d.val).eval q = p) :
    ∃ w : Word d.val, D.center d w = q := by
  have hpos : 0 < (iteratePolynomial f d.val - C p).rootMultiplicity q := by
    apply (Polynomial.rootMultiplicity_pos (nonconstant_sub_C _
      (by simpa only [natDegree_iteratePolynomial] using pow_ne_zero d.val hf) p)).mpr
    simpa only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] using hq
  rw [← D.card d q hq] at hpos
  obtain ⟨⟨w, hw⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  exact ⟨w, hw⟩

noncomputable def Profile.exists_child_center {K : Type*} [Field K] {f : K[X]} {p : K} {n : ℕ} {g : Aut n}
    (D : Profile f p n g) (hf : f.natDegree ≠ 0)
    (d : Fin n) (v : Word d.val) (q : K) (hq : f.eval q = D.center d.castSucc v) :
    ∃ i : Fin 3, D.center d.succ (Fin.snoc v i) = q := by
  have hroot : (iteratePolynomial f (d.val + 1)).eval q = p := by
    rw [iteratePolynomial, Polynomial.eval_comp, hq]
    exact D.root d.castSucc v
  obtain ⟨x, hx⟩ := D.exists_center hf d.succ q hroot
  obtain ⟨z, hz, hcz⟩ := PCFCenteredReturns.exists_above_center
    (atLevel g (d.val + 1) (by omega)) (atLevel g d.val (by omega))
    Fin.init (D.center d.succ) (D.center d.castSucc) f.eval
    (D.center_invariant d.succ) (fun w => (D.parent d w).symm)
    (init_atLevel g (by omega)) q x hx v hq.symm
    (by simpa only [Fin.val_castSucc, hq] using D.cycle d.castSucc (D.center d.castSucc v) (D.root d.castSucc v))
  let i := z (Fin.last d.val)
  have heq : z = Fin.snoc v i := by
    apply word_ext
    · simpa only [Fin.init_snoc] using hz
    · simp only [Fin.snoc_last, i]
  exact ⟨i, by rw [← heq]; exact hcz⟩

noncomputable def local_index_one_or_two {K : Type*} [Field K] [CharZero K]
    (f : K[X]) (hsimple : ∀ x, f.derivative.eval x = 0 →
      f.derivative.derivative.eval x ≠ 0) (x : K) :
    (f - C (f.eval x)).rootMultiplicity x = 1 ∨
      (f - C (f.eval x)).rootMultiplicity x = 2 := by
  by_cases h : f.derivative.eval x = 0
  · exact Or.inr (rootMultiplicity_sub_eval_eq_two f x h (hsimple x h))
  · exact Or.inl (rootMultiplicity_sub_eval_eq_one f x h)

noncomputable def local_index_one_iff {K : Type*} [Field K] [CharZero K]
    (f : K[X]) (hsimple : ∀ x, f.derivative.eval x = 0 →
      f.derivative.derivative.eval x ≠ 0) (x : K) :
    (f - C (f.eval x)).rootMultiplicity x = 1 ↔ f.derivative.eval x ≠ 0 := by
  constructor
  · intro hm hd
    have htwo := rootMultiplicity_sub_eval_eq_two f x hd (hsimple x hd)
    omega
  · exact rootMultiplicity_sub_eval_eq_one f x

noncomputable def Profile.first_return_sign {K : Type*} [Field K] [CharZero K]
    {f : K[X]} {p : K} {n : ℕ} {g : Aut n}
    (D : Profile f p n g) (hf : f.natDegree ≠ 0)
    (hsimple : ∀ x, f.derivative.eval x = 0 → f.derivative.derivative.eval x ≠ 0)
    (d : Fin n) (v : Word d.val) :
    let M := (iteratePolynomial f d.val - C p).rootMultiplicity (D.center d.castSucc v)
    Equiv.Perm.sign (localPerm (g ^ M) (by omega) v) = 1 ↔
      ∀ q : K, f.eval q = D.center d.castSucc v → f.derivative.eval q ≠ 0 := by
  let M := (iteratePolynomial f d.val - C p).rootMultiplicity (D.center d.castSucc v)
  have hM : 0 < M := D.positive hf d.castSucc v
  have hfix : atLevel (g ^ M) d.val (by omega) v = v :=
    (D.period d.castSucc v M).mpr dvd_rfl
  let e : Fin 3 → ℕ := fun i =>
    (f - C (f.eval (D.center d.succ (Fin.snoc v i)))).rootMultiplicity
      (D.center d.succ (Fin.snoc v i))
  have hperiod (i : Fin 3) (k : ℕ) :
      atLevel ((g ^ M) ^ k) (d.val + 1) (by omega) (Fin.snoc v i) = Fin.snoc v i ↔ e i ∣ k := by
    rw [← pow_mul]
    calc
      (atLevel (g ^ (M * k)) (d.val + 1) (by omega)) (Fin.snoc v i) = Fin.snoc v i ↔
          (iteratePolynomial f (d.val + 1) - C p).rootMultiplicity
            (D.center d.succ (Fin.snoc v i)) ∣ M * k := by
              simpa only [Fin.val_succ] using D.period d.succ (Fin.snoc v i) (M * k)
      _ ↔ e i ∣ k := by
        rw [D.multiplicity_succ hf d, Fin.init_snoc]
        exact Nat.mul_dvd_mul_iff_left hM
  have hsign := PCFTreePeriods.local_sign_even_iff_periods_one (g ^ M)
    (by omega) v hfix e (fun i => local_index_one_or_two f hsimple _) hperiod
  change Equiv.Perm.sign (localPerm (g ^ M) _ v) = 1 ↔ _
  rw [hsign]
  constructor
  · intro hi q hq
    obtain ⟨i, hci⟩ := D.exists_child_center hf d v q hq
    have h := (local_index_one_iff f hsimple (D.center d.succ (Fin.snoc v i))).mp (hi i)
    simpa only [hci] using h
  · intro h i
    exact (local_index_one_iff f hsimple _).mpr
      (h _ (by simpa only [Fin.init_snoc] using D.parent d (Fin.snoc v i)))

section Generic
variable {R K L : Type*} [Field R] [CharZero R] [Field K] [CharZero K]
variable [Field L] [Algebra R K] [Algebra R L] [Algebra (RatFunc R) L]
variable [IsScalarTower R (RatFunc R) L] [IsAlgClosed K] [IsAlgClosed L]
variable [Normal (RatFunc R) L]

noncomputable def exists_actual_profile (P : R[X]) (hP : P.natDegree = 3) (p : K) (n : ℕ) :
    ∃ g ∈ PCFGenericTree.Gamma (L := L) P hP n,
      Nonempty (Profile (P.map (algebraMap R K)) p n g) := by
  let Q : Fin (n + 1) → R[X] := fun d => iteratePolynomial P d.val
  have hQ (d : Fin (n + 1)) : (Q d).natDegree ≠ 0 := by
    simp only [Q, natDegree_iteratePolynomial, hP]
    exact pow_ne_zero _ (by decide : (3 : ℕ) ≠ 0)
  obtain ⟨N, hN, u, hu, τ, E, hrot, hparent, hcycles⟩ :=
    PCFCompatibleLocalInertia.exists_compatible_local_root_actions (L := L) Q hQ p
  let f := P.map (algebraMap R K)
  let g := PCFGenericTree.actionHom (L := L) P hP n τ
  let A : ∀ d : Fin (n + 1),
      (psFiber ((Q d).map (algebraMap R K)) p N).rootSet (PowerSeries K) ≃ Word d.val :=
    fun d => (E d).trans ((PCFGenericTree.levelRootsEquiv (L := L) P hP d.val).trans
      (PCFRootTree.labels (P.map (algebraMap R L)).eval
        (PCFGenericTree.parameter (K := R) (L := L)) (PCFGenericTree.childLabels P hP) d.val))
  let centers : ∀ d : Fin (n + 1), Word d.val → K :=
    fun d w => PowerSeries.constantCoeff ((A d).symm w).val
  have hA (d : Fin (n + 1)) (x) :
      A d (psRootRotation ((Q d).map (algebraMap R K)) (by simpa using hQ d)
        p N u hu.pow_eq_one x) = atLevel g d.val (by omega) (A d x) := by
    change PCFRootTree.labels _ _ _ d.val
        (PCFGenericTree.levelRootsEquiv P hP d.val
          (E d (psRootRotation _ _ p N u hu.pow_eq_one x))) =
      PCFRootTree.wordAction _ _ _ _ _ _ τ d.val
        (PCFRootTree.labels _ _ _ d.val (PCFGenericTree.levelRootsEquiv P hP d.val (E d x)))
    rw [PCFRootTree.wordAction_label]
    apply congrArg (PCFRootTree.labels _ _ _ d.val)
    apply Subtype.ext
    exact hrot d x
  have hQ0 (d : Fin (n + 1)) : (Q d).map (algebraMap R K) - C p ≠ 0 := by
    intro hz
    apply hQ d
    have hd := congrArg Polynomial.natDegree hz
    simpa only [Polynomial.natDegree_sub_C, Polynomial.natDegree_map,
      Polynomial.natDegree_zero] using hd
  have hqmem (d : Fin (n + 1)) (q : K)
      (hq : (iteratePolynomial f d.val).eval q = p) :
      q ∈ ((Q d).map (algebraMap R K) - C p).roots.toFinset := by
    apply Multiset.mem_toFinset.mpr
    apply (((Q d).map (algebraMap R K) - C p).mem_roots (hQ0 d)).mpr
    simpa only [Q, iteratePolynomial_map, f, Polynomial.IsRoot,
      Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero] using hq
  refine ⟨g, ⟨τ, rfl⟩, ⟨{ center := centers, root := ?_, parent := ?_, card := ?_, cycle := ?_ }⟩⟩
  · intro d w
    have h := psRoot_center_eval ((Q d).map (algebraMap R K))
      (by simpa using hQ d) p N hN ((A d).symm w)
    simpa only [Q, iteratePolynomial_map] using h
  · intro d w
    let x := (A d.succ).symm w
    have hm (j : Fin (n + 1)) : (Q j).map (algebraMap R K) =
        iteratePolynomial f j.val := by simp only [Q, iteratePolynomial_map, f]
    let x' : (psFiber (iteratePolynomial f (d.val + 1)) p N).rootSet (PowerSeries K) :=
      ⟨x.val, by simpa only [hm, Fin.val_succ] using x.property⟩
    let y' := psParent f (by simpa only [f, Polynomial.natDegree_map, hP] using
      (by decide : (3 : ℕ) ≠ 0)) d.val p N x'
    let y : (psFiber ((Q d.castSucc).map (algebraMap R K)) p N).rootSet (PowerSeries K) :=
      ⟨y'.val, by simpa only [hm, Fin.val_castSucc] using y'.property⟩
    have hxy := hparent d.succ d.castSucc P x y rfl
    have hAy : A d.castSucc y = Fin.init w := by
      have hl := PCFRootTree.labels_parent (P.map (algebraMap R L)).eval
        (PCFGenericTree.parameter (K := R) (L := L)) (PCFGenericTree.childLabels P hP)
        d.val (PCFGenericTree.levelRootsEquiv P hP (d.val + 1) (E d.succ x))
      have hv : PCFRootTree.parent (P.map (algebraMap R L)).eval
          (PCFGenericTree.parameter (K := R) (L := L)) d.val
          (PCFGenericTree.levelRootsEquiv P hP (d.val + 1) (E d.succ x)) =
          PCFGenericTree.levelRootsEquiv P hP d.val (E d.castSucc y) := Subtype.ext hxy
      rw [hv] at hl
      change Fin.init (A d.succ x) = A d.castSucc y at hl
      simpa only [x, Equiv.apply_symm_apply] using hl.symm
    have hy : (A d.castSucc).symm (Fin.init w) = y := by rw [← hAy, Equiv.symm_apply_apply]
    change f.eval (PowerSeries.constantCoeff x.val) =
      PowerSeries.constantCoeff ((A d.castSucc).symm (Fin.init w)).val
    rw [hy]
    change f.eval (PowerSeries.constantCoeff x.val) =
      PowerSeries.constantCoeff ((f.map PowerSeries.C).eval x.val)
    rw [constantCoeff_eval]
    simp only [Polynomial.map_map, PowerSeries.constantCoeff_comp_C, Polynomial.map_id]
  · intro d q hq
    letI : Fintype ((psFiber ((Q d).map (algebraMap R K)) p N).rootSet (PowerSeries K)) :=
      Fintype.ofEquiv (Word d.val) (A d).symm
    let B : {x : (psFiber ((Q d).map (algebraMap R K)) p N).rootSet (PowerSeries K) //
        PowerSeries.constantCoeff x.val = q} ≃ {w : Word d.val // centers d w = q} :=
      { toFun := fun x => ⟨A d x.val, by simpa only [centers, Equiv.symm_apply_apply] using x.property⟩
        invFun := fun w => ⟨(A d).symm w.val, w.property⟩
        left_inv := fun x => Subtype.ext ((A d).symm_apply_apply x.val)
        right_inv := fun w => Subtype.ext ((A d).apply_symm_apply w.val) }
    rw [← Nat.card_congr B]
    simpa only [Q, iteratePolynomial_map] using (hcycles d q (hqmem d q hq)).1
  · intro d q hq
    letI : Fintype ((psFiber ((Q d).map (algebraMap R K)) p N).rootSet (PowerSeries K)) :=
      Fintype.ofEquiv (Word d.val) (A d).symm
    exact cycleOn_equiv_centers (A d) _ _ (hA d) _ q (hcycles d q (hqmem d q hq)).2

end Generic
end PCFCenteredTree

namespace PCFActualTripleStep
open PCFTree PCFTreeKernel PCFTreeRows
open scoped Classical BigOperators

def snocWordEquiv (d : ℕ) : Word (d + 1) ≃ Word d × Fin 3 where
  toFun w := (Fin.init w, w (Fin.last d))
  invFun x := Fin.snoc x.1 x.2
  left_inv w := by simp only [Fin.snoc_init_self]
  right_inv x := by simp only [Fin.init_snoc, Fin.snoc_last]

noncomputable def snocWordEquiv_snoc (d : ℕ) (v : Word d) (i : Fin 3) :
    snocWordEquiv d (Fin.snoc v i) = (v, i) := by
  simp only [snocWordEquiv, Fin.init_snoc, Fin.snoc_last, Equiv.coe_fn_mk]

noncomputable def lastElement_mem_evenLast (d : ℕ) (v : Word d) (p : Equiv.Perm (Fin 3))
    (hp : Equiv.Perm.sign p = 1) : lastElement d v p ∈ evenLastKernel d := by
  let π : Word d → EvenPerm := fun w =>
    ⟨if w = v then p else 1, by split_ifs <;> simp only [hp, map_one]⟩
  exact ((evenLastKernelEquiv d).symm π).property

noncomputable def rotation_lifts (d : ℕ) (H : Subgroup (Aut (d + 2)))
    (hparent : 3 ^ Nat.card (Vertices (d + 1)) ∣ Nat.card (H.map (parent (d + 1)))) :
    ∀ b : Word d, ∃ u ∈ H,
      PCFKernelSigns.IsTripleRotation (coordParent (d + 1) (snocWordEquiv d)) b u := by
  intro b
  let r := lastElement d b PCFWavelet.rot
  have hr : r ∈ H.map (parent (d + 1)) :=
    contains_evenLast_of_full_three_part d _ hparent
      (lastElement_mem_evenLast d b PCFWavelet.rot (by decide))
  obtain ⟨u, hu, hur⟩ := Subgroup.mem_map.mp hr
  refine ⟨u, hu, ?_⟩
  rintro ⟨c, i⟩
  change snocWordEquiv d (atLevel u (d + 1) (by omega) (Fin.snoc c i)) = _
  rw [← atLevel_parent u (d + 1) le_rfl, hur]
  change snocWordEquiv d (atLevel (lastElement d b PCFWavelet.rot) (d + 1)
    le_rfl (Fin.snoc c i)) = _
  rw [action_on_snoc]
  have hbase : atLevel (lastElement d b PCFWavelet.rot) d (by omega) = 1 := by
    rw [lastElement, atLevel_extend_old _ _ d le_rfl]
    rfl
  rw [hbase, Equiv.Perm.one_apply]
  rw [lastElement, localPerm_extend_last]
  by_cases hc : c = b
  · subst c
    simp [snocWordEquiv_snoc]
  · simp [hc, snocWordEquiv_snoc]

noncomputable def augmentation_of_inertia (d : ℕ) (H : Subgroup (Aut (d + 2)))
    (hparent : 3 ^ Nat.card (Vertices (d + 1)) ∣ Nat.card (H.map (parent (d + 1))))
    (hwit : ∀ b : Word d, ∃ g ∈ H,
      (∀ i : Fin 3, atLevel g (d + 1) (by omega) (Fin.snoc b i) = Fin.snoc b i) ∧
      ∃ i j : Fin 3, localSign g (d := d + 1) le_rfl (Fin.snoc b i) ≠
        localSign g (d := d + 1) le_rfl (Fin.snoc b j)) :
    ∀ v : Word d × Fin 3 → ZMod 2, (∀ b, ∑ i, v (b, i) = 0) →
      v ∈ PCFKernelSigns.kernelSigns (coordParent (d + 1) (snocWordEquiv d))
        (coordSign (d + 1) (snocWordEquiv d))
        (coordSign_one (d + 1) (snocWordEquiv d))
        (coordSign_mul (d + 1) (snocWordEquiv d)) H := by
  apply PCFKernelSigns.triple_augmentation _ _ _ _ H (rotation_lifts d H hparent)
  intro b
  obtain ⟨g, hg, hfix, i, j, hsign⟩ := hwit b
  refine ⟨g, hg, ?_, i, j, ?_⟩
  · intro k
    change snocWordEquiv d (atLevel g (d + 1) (by omega) (Fin.snoc b k)) = (b, k)
    rw [hfix, snocWordEquiv_snoc]
  · change outputSign g le_rfl (Fin.snoc b i) ≠ outputSign g le_rfl (Fin.snoc b j)
    rw [outputSign_of_fixed g le_rfl _ (hfix i), outputSign_of_fixed g le_rfl _ (hfix j)]
    exact hsign

noncomputable def triple_step (d : ℕ) (H : Subgroup (Aut (d + 2)))
    (hparent : 3 ^ Nat.card (Vertices (d + 1)) ∣ Nat.card (H.map (parent (d + 1))))
    (hcycle : ∃ g ∈ H, (atLevel g (d + 2) le_rfl).IsCycleOn Set.univ)
    (hwit : ∀ b : Word d, ∃ g ∈ H,
      (∀ i : Fin 3, atLevel g (d + 1) (by omega) (Fin.snoc b i) = Fin.snoc b i) ∧
      ∃ i j : Fin 3, localSign g (d := d + 1) le_rfl (Fin.snoc b i) ≠
        localSign g (d := d + 1) le_rfl (Fin.snoc b j)) :
    108 ^ (3 ^ d) ≤ Nat.card (tupleKernel (d + 1) H) ∧
      3 ^ Nat.card (Vertices (d + 2)) ∣ Nat.card H := by
  obtain ⟨g, hg, hgc⟩ := hcycle
  have haug := augmentation_of_inertia d H hparent hwit
  have heven := coordKernel_contains_even (d + 1) H (snocWordEquiv d) g hg hgc haug
  refine ⟨?_, full_three_part_step (d + 1) H
    (tupleKernel_even_of_coord_even (d + 1) H (snocWordEquiv d) heven) hparent⟩
  simpa only [card_word] using triple_kernel_card_lower (d + 1) H (snocWordEquiv d) heven haug

end PCFActualTripleStep

namespace PCFCenteredTree
open Polynomial PCFTree PCFRamification
open scoped Classical BigOperators

def CriticalValue {K : Type*} [Field K] (f : K[X]) (p : K) : Prop :=
  ∃ q : K, f.derivative.eval q = 0 ∧ f.eval q = p

noncomputable def Profile.first_return_bit {K : Type*} [Field K] [CharZero K]
    {f : K[X]} {p : K} {n : ℕ} {g : Aut n}
    (D : Profile f p n g) (hf : f.natDegree ≠ 0)
    (hsimple : ∀ x, f.derivative.eval x = 0 → f.derivative.derivative.eval x ≠ 0)
    (d : Fin n) (v : Word d.val) :
    let M := (iteratePolynomial f d.val - C p).rootMultiplicity (D.center d.castSucc v)
    localSign (g ^ M) (by omega) v = if CriticalValue f (D.center d.castSucc v) then 1 else 0 := by
  let M := (iteratePolynomial f d.val - C p).rootMultiplicity (D.center d.castSucc v)
  have hs := D.first_return_sign hf hsimple d v
  change Equiv.Perm.sign (localPerm (g ^ M) (by omega) v) = 1 ↔ _ at hs
  change sign2 (localPerm (g ^ M) (by omega) v) = _
  by_cases hc : CriticalValue f (D.center d.castSucc v)
  · have hn : Equiv.Perm.sign (localPerm (g ^ M) (by omega) v) ≠ 1 := by
      intro h
      obtain ⟨q, hdq, hfq⟩ := hc
      exact (hs.mp h q hfq) hdq
    simp only [if_pos hc, sign2, if_neg hn]
  · have he : Equiv.Perm.sign (localPerm (g ^ M) (by omega) v) = 1 := hs.mpr (by
      intro q hq hdq
      exact hc ⟨q, hdq, hq⟩)
    simp only [if_neg hc, sign2, if_pos he]

noncomputable def Profile.double_return_bit_zero {K : Type*} [Field K]
    {f : K[X]} {p : K} {n : ℕ} {g : Aut n}
    (D : Profile f p n g) (d : Fin n) (v : Word d.val) :
    let M := (iteratePolynomial f d.val - C p).rootMultiplicity (D.center d.castSucc v)
    localSign (g ^ (M * 2)) (by omega) v = 0 := by
  let M := (iteratePolynomial f d.val - C p).rootMultiplicity (D.center d.castSucc v)
  have hfix : atLevel (g ^ M) d.val (by omega) v = v :=
    (D.period d.castSucc v M).mpr dvd_rfl
  apply (sign2_eq_zero_iff _).mpr
  change Equiv.Perm.sign (localPerm (g ^ (M * 2)) (by omega) v) = 1
  rw [pow_mul, PCFTreePeriods.localPerm_sign_pow_of_fixed (g ^ M) (by omega) v hfix 2]
  have hu : ∀ σ : Equiv.Perm (Fin 3), Equiv.Perm.sign σ ^ 2 = 1 := by decide
  exact hu _

noncomputable def Profile.return_fixes_children {K : Type*} [Field K]
    {f : K[X]} {p : K} {n : ℕ} {g : Aut n}
    (D : Profile f p n g) (hf : f.natDegree ≠ 0)
    (d : Fin n) (v : Word d.val) (k : ℕ)
    (hdiv : ∀ q : K, f.eval q = D.center d.castSucc v →
      (f - C (f.eval q)).rootMultiplicity q ∣ k) :
    let M := (iteratePolynomial f d.val - C p).rootMultiplicity (D.center d.castSucc v)
    ∀ i : Fin 3, atLevel (g ^ (M * k)) (d.val + 1) (by omega) (Fin.snoc v i) = Fin.snoc v i := by
  dsimp only
  intro i
  apply (D.period d.succ (Fin.snoc v i) _).mpr
  change (iteratePolynomial f (d.val + 1) - C p).rootMultiplicity
    (D.center d.succ (Fin.snoc v i)) ∣
      (iteratePolynomial f d.val - C p).rootMultiplicity (D.center d.castSucc v) * k
  rw [D.multiplicity_succ hf d, Fin.init_snoc]
  exact Nat.mul_dvd_mul_left _ (hdiv _ (by simpa only [Fin.init_snoc] using D.parent d (Fin.snoc v i)))

noncomputable def Profile.length_one_witness {K : Type*} [Field K] [CharZero K]
    {f : K[X]} {p : K} {n : ℕ} {g : Aut n}
    (D : Profile f p n g) (hf : f.natDegree ≠ 0)
    (hsimple : ∀ x, f.derivative.eval x = 0 → f.derivative.derivative.eval x ≠ 0)
    (d : ℕ) (hd : d + 2 ≤ n) (v : Word d) (q r : K)
    (hq : f.eval q = D.center ⟨d, by omega⟩ v)
    (hcrit : f.derivative.eval q = 0) (hqcv : CriticalValue f q)
    (hr : f.eval r = D.center ⟨d, by omega⟩ v) (hreg : f.derivative.eval r ≠ 0) :
    ∃ M : ℕ, (∀ i : Fin 3, atLevel (g ^ M) (d + 1) (by omega) (Fin.snoc v i) = Fin.snoc v i) ∧
      ∃ i j : Fin 3, localSign (g ^ M) (d := d + 1) hd (Fin.snoc v i) ≠
        localSign (g ^ M) (d := d + 1) hd (Fin.snoc v j) := by
  let a : Fin n := ⟨d, by omega⟩
  let b : Fin n := ⟨d + 1, by omega⟩
  let M := (iteratePolynomial f d - C p).rootMultiplicity (D.center a.castSucc v)
  refine ⟨M * 2, D.return_fixes_children hf a v 2 (by
    intro x hx
    rcases local_index_one_or_two f hsimple x with hm | hm <;> rw [hm] <;> decide), ?_⟩
  obtain ⟨i, hi⟩ := D.exists_child_center hf a v q hq
  obtain ⟨j, hj⟩ := D.exists_child_center hf a v r hr
  have hMi : (iteratePolynomial f (d + 1) - C p).rootMultiplicity
      (D.center b.castSucc (Fin.snoc v i)) = M * 2 := by
    change (iteratePolynomial f (a.val + 1) - C p).rootMultiplicity
      (D.center a.succ (Fin.snoc v i)) = M * 2
    rw [D.multiplicity_succ hf a, Fin.init_snoc, hi,
      rootMultiplicity_sub_eval_eq_two f q hcrit (hsimple q hcrit)]
  have hMj : (iteratePolynomial f (d + 1) - C p).rootMultiplicity
      (D.center b.castSucc (Fin.snoc v j)) = M := by
    change (iteratePolynomial f (a.val + 1) - C p).rootMultiplicity
      (D.center a.succ (Fin.snoc v j)) = M
    rw [D.multiplicity_succ hf a, Fin.init_snoc, hj,
      rootMultiplicity_sub_eval_eq_one f r hreg, mul_one]
  have hbi := D.first_return_bit hf hsimple b (Fin.snoc v i)
  have hbj := D.double_return_bit_zero b (Fin.snoc v j)
  change localSign (g ^ _) hd (Fin.snoc v i) = _ at hbi
  change localSign (g ^ (_ * 2)) hd (Fin.snoc v j) = 0 at hbj
  rw [hMi] at hbi
  change localSign (g ^ (M * 2)) hd (Fin.snoc v i) =
    if CriticalValue f (D.center a.succ (Fin.snoc v i)) then 1 else 0 at hbi
  rw [hi, if_pos hqcv] at hbi
  rw [hMj] at hbj
  exact ⟨i, j, by rw [hbi, hbj]; decide⟩

end PCFCenteredTree

namespace PCFInertiaTransport
open PCFTree PCFTreeRows
open scoped Classical

noncomputable def cycle_at_level : ∀ n : ℕ, ∀ g : Aut n,
    (atLevel g n le_rfl).IsCycleOn Set.univ →
      ∀ d : ℕ, ∀ hd : d ≤ n, (atLevel g d hd).IsCycleOn Set.univ := by
  intro n
  induction n with
  | zero =>
    intro g hg d hd
    have : d = 0 := by omega
    subst d
    exact hg
  | succ n ih =>
    intro g hg d hd
    by_cases htop : d = n + 1
    · subst d
      exact hg
    · have hdn : d ≤ n := by omega
      have hsurj : Function.Surjective (Fin.init : Word (n + 1) → Word n) := by
        intro v
        exact ⟨Fin.snoc v 0, Fin.init_snoc _ _⟩
      have hp : (atLevel (parent n g) n le_rfl).IsCycleOn Set.univ :=
        PCFCyclicFibers.cycleOn_univ_quotient (atLevel g (n + 1) le_rfl)
          (atLevel g n (by omega)) Fin.init hg hsurj (init_atLevel g le_rfl)
      exact ih (parent n g) hp d hdn

noncomputable def localSign_conjugate_fixed {n d : ℕ} (a g : Aut n) (hd : d + 1 ≤ n)
    (v : Word d) (hv : atLevel g d (by omega) v = v) :
    localSign (a * g * a⁻¹) hd (atLevel a d (by omega) v) = localSign g hd v := by
  unfold localSign
  rw [localPerm_conjugate_of_fixed a g hd v hv]
  have h : ∀ p q : Equiv.Perm (Fin 3), sign2 (q * p * q⁻¹) = sign2 p := by decide
  exact h _ _

noncomputable def fixed_triple_conjugate {n d : ℕ} (H : Subgroup (Aut n)) (hd : d + 2 ≤ n)
    (a g : Aut n) (ha : a ∈ H) (hg : g ∈ H) (v b : Word d)
    (hab : atLevel a d (by omega) v = b)
    (hfix : ∀ i : Fin 3, atLevel g (d + 1) (by omega) (Fin.snoc v i) = Fin.snoc v i)
    (hsign : ∃ i j : Fin 3, localSign g (d := d + 1) hd (Fin.snoc v i) ≠
      localSign g (d := d + 1) hd (Fin.snoc v j)) :
    ∃ h ∈ H, (∀ i : Fin 3, atLevel h (d + 1) (by omega) (Fin.snoc b i) = Fin.snoc b i) ∧
      ∃ i j : Fin 3, localSign h (d := d + 1) hd (Fin.snoc b i) ≠
        localSign h (d := d + 1) hd (Fin.snoc b j) := by
  let h := a * g * a⁻¹
  let k := localPerm a (d := d) (by omega) v
  have hm (i : Fin 3) : atLevel a (d + 1) (by omega) (Fin.snoc v i) = Fin.snoc b (k i) := by
    rw [action_on_snoc, hab]
  have hconj (i : Fin 3) : atLevel h (d + 1) (by omega)
      (atLevel a (d + 1) (by omega) (Fin.snoc v i)) =
      atLevel a (d + 1) (by omega) (Fin.snoc v i) := by
    simp only [h, atLevel_mul, atLevel_inv, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_def, Equiv.symm_apply_apply, hfix]
  refine ⟨h, H.mul_mem (H.mul_mem ha hg) (H.inv_mem ha), ?_, ?_⟩
  · intro i
    have hi := hconj (k.symm i)
    simpa only [hm, Equiv.apply_symm_apply] using hi
  · obtain ⟨i, j, hij⟩ := hsign
    refine ⟨k i, k j, ?_⟩
    have hi := localSign_conjugate_fixed a g hd (Fin.snoc v i) (hfix i)
    have hj := localSign_conjugate_fixed a g hd (Fin.snoc v j) (hfix j)
    rw [hm] at hi hj
    change localSign (a * g * a⁻¹) hd (Fin.snoc b (k i)) ≠
      localSign (a * g * a⁻¹) hd (Fin.snoc b (k j))
    rw [hi, hj]
    exact hij

noncomputable def fixed_triples_everywhere {n d : ℕ} (H : Subgroup (Aut n)) (hd : d + 2 ≤ n)
    (hcycle : ∃ a ∈ H, (atLevel a n le_rfl).IsCycleOn Set.univ)
    (hwit : ∃ v : Word d, ∃ g ∈ H,
      (∀ i : Fin 3, atLevel g (d + 1) (by omega) (Fin.snoc v i) = Fin.snoc v i) ∧
      ∃ i j : Fin 3, localSign g (d := d + 1) hd (Fin.snoc v i) ≠
        localSign g (d := d + 1) hd (Fin.snoc v j)) :
    ∀ b : Word d, ∃ g ∈ H,
      (∀ i : Fin 3, atLevel g (d + 1) (by omega) (Fin.snoc b i) = Fin.snoc b i) ∧
      ∃ i j : Fin 3, localSign g (d := d + 1) hd (Fin.snoc b i) ≠
        localSign g (d := d + 1) hd (Fin.snoc b j) := by
  intro b
  obtain ⟨a, ha, hac⟩ := hcycle
  obtain ⟨v, g, hg, hfix, hsign⟩ := hwit
  have hdcycle := cycle_at_level n a hac d (by omega)
  have hc : (atLevel a d (by omega)).IsCycleOn (Finset.univ : Finset (Word d)) := by
    simpa only [Finset.coe_univ] using hdcycle
  obtain ⟨k, _, hk⟩ := hc.exists_pow_eq (Finset.mem_univ v) (Finset.mem_univ b)
  apply fixed_triple_conjugate H hd (a ^ k) g (H.pow_mem ha k) hg v b _ hfix hsign
  change (levelHom n d (by omega) (a ^ k)) v = b
  rw [map_pow]
  exact hk

end PCFInertiaTransport

namespace PCFGenericWitnesses
open Polynomial PCFTree PCFRamification PCFCenteredTree PCFInertiaTransport
open scoped Classical

section
variable {R K L : Type*} [Field R] [CharZero R] [Field K] [CharZero K]
variable [Field L] [Algebra R K] [Algebra R L] [Algebra (RatFunc R) L]
variable [IsScalarTower R (RatFunc R) L] [IsAlgClosed K] [IsAlgClosed L]
variable [Normal (RatFunc R) L]

noncomputable def length_one_triples (P : R[X]) (hP : P.natDegree = 3) (d : ℕ)
    (hsimple : ∀ x : K, (P.map (algebraMap R K)).derivative.eval x = 0 →
      (P.map (algebraMap R K)).derivative.derivative.eval x ≠ 0)
    (b q r : K) (hq : (P.map (algebraMap R K)).eval q = b)
    (hcrit : (P.map (algebraMap R K)).derivative.eval q = 0)
    (hqcv : CriticalValue (P.map (algebraMap R K)) q)
    (hr : (P.map (algebraMap R K)).eval r = b)
    (hreg : (P.map (algebraMap R K)).derivative.eval r ≠ 0)
    (hcycle : ∃ a ∈ PCFGenericTree.Gamma (L := L) P hP (d + 2),
      (atLevel a (d + 2) le_rfl).IsCycleOn Set.univ) :
    ∀ v : Word d, ∃ g ∈ PCFGenericTree.Gamma (L := L) P hP (d + 2),
      (∀ i : Fin 3, atLevel g (d + 1) (by omega) (Fin.snoc v i) = Fin.snoc v i) ∧
      ∃ i j : Fin 3, localSign g (d := d + 1) le_rfl (Fin.snoc v i) ≠
        localSign g (d := d + 1) le_rfl (Fin.snoc v j) := by
  let f := P.map (algebraMap R K)
  let p := (iteratePolynomial f d).eval b
  have hf : f.natDegree ≠ 0 := by simpa only [f, Polynomial.natDegree_map, hP] using
    (by decide : (3 : ℕ) ≠ 0)
  obtain ⟨g, hg, ⟨D⟩⟩ := exists_actual_profile (L := L) P hP p (d + 2)
  obtain ⟨v, hv⟩ := D.exists_center hf ⟨d, by omega⟩ b rfl
  obtain ⟨M, hfix, hsign⟩ := D.length_one_witness hf hsimple d le_rfl v q r
    (by simpa only [hv] using hq) hcrit hqcv (by simpa only [hv] using hr) hreg
  exact fixed_triples_everywhere (PCFGenericTree.Gamma P hP (d + 2)) le_rfl hcycle
    ⟨v, g ^ M, (PCFGenericTree.Gamma P hP (d + 2)).pow_mem hg M, hfix, hsign⟩

end
end PCFGenericWitnesses

namespace PCFCenteredTree
open Polynomial PCFTree PCFRamification
open scoped Classical BigOperators

noncomputable def Profile.child_center_card {K : Type*} [Field K]
    {f : K[X]} {p : K} {n : ℕ} {g : Aut n}
    (D : Profile f p n g) (hf : f.natDegree ≠ 0)
    (d : Fin n) (v : Word d.val) (q : K) (hq : f.eval q = D.center d.castSucc v) :
    Nat.card {i : Fin 3 // D.center d.succ (Fin.snoc v i) = q} =
      (f - C (f.eval q)).rootMultiplicity q := by
  let M := (iteratePolynomial f d.val - C p).rootMultiplicity (D.center d.castSucc v)
  let e := (f - C (f.eval q)).rootMultiplicity q
  have hroot : (iteratePolynomial f (d.val + 1)).eval q = p := by
    rw [iteratePolynomial, Polynomial.eval_comp, hq]
    exact D.root d.castSucc v
  obtain ⟨i, hi⟩ := D.exists_child_center hf d v q hq
  have hcard : Nat.card {w : Word (d.val + 1) // D.center d.succ w = q} = M * e := by
    have hc := D.card d.succ q hroot
    change Nat.card {w : Word (d.val + 1) // D.center d.succ w = q} =
      (iteratePolynomial f (d.val + 1) - C p).rootMultiplicity q at hc
    rw [hc]
    have hI : (iteratePolynomial f d.val).natDegree ≠ 0 := by
      rw [natDegree_iteratePolynomial]
      exact pow_ne_zero d.val hf
    rw [iteratePolynomial, rootMultiplicity_comp_sub_C _ _ p q
      (nonconstant_sub_C _ hI p) (nonconstant_sub_C f hf _), hq]
    dsimp only [M, e]
    rw [hq]
  have hYcard : Nat.card {w : Word d.val // D.center d.castSucc w = D.center d.castSucc v} = M :=
    D.card d.castSucc _ (D.root d.castSucc v)
  have h := PCFCenteredReturns.center_return_cycle_and_card
    (atLevel g (d.val + 1) (by omega)) (atLevel g d.val (by omega))
    Fin.init (D.center d.succ) (D.center d.castSucc) f.eval
    (D.center_invariant d.succ) (D.center_invariant d.castSucc)
    (fun w => (D.parent d w).symm) (init_atLevel g (by omega))
    v q (Fin.snoc v i) (by simp only [Fin.init_snoc]) hi M e hcard hYcard
    (D.cycle d.succ q hroot) (D.cycle d.castSucc _ (D.root d.castSucc v))
  let A := {w : Word (d.val + 1) // Fin.init w = v ∧ D.center d.succ w = q}
  let B := {i : Fin 3 // D.center d.succ (Fin.snoc v i) = q}
  let E : A ≃ B :=
    { toFun := fun w => ⟨w.val (Fin.last d.val), by
        have hw : w.val = Fin.snoc v (w.val (Fin.last d.val)) := by
          apply word_ext
          · simpa only [Fin.init_snoc] using w.property.1
          · simp only [Fin.snoc_last]
        rw [← hw]
        exact w.property.2⟩
      invFun := fun i => ⟨Fin.snoc v i.val, by simp only [Fin.init_snoc], i.property⟩
      left_inv := fun w => Subtype.ext (by
        apply word_ext
        · simp only [Fin.init_snoc, w.property.1]
        · simp only [Fin.snoc_last])
      right_inv := fun i => Subtype.ext (by simp only [Fin.snoc_last]) }
  exact (Nat.card_congr E).symm.trans h.1

noncomputable def sum_indicator {I : Type*} [Fintype I] (p : I → Prop) [DecidablePred p] :
    (∑ i : I, if p i then (1 : ZMod 2) else 0) = (Nat.card {i : I // p i} : ZMod 2) := by
  simp only [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

noncomputable def Profile.odd_row_return {K : Type*} [Field K] [CharZero K]
    {f : K[X]} {p : K} {n : ℕ} {g : Aut n}
    (D : Profile f p n g) (hf : f.natDegree ≠ 0)
    (hsimple : ∀ x, f.derivative.eval x = 0 → f.derivative.derivative.eval x ≠ 0)
    (d : ℕ) (hd : d + 2 ≤ n) (v : Word d) (a : K)
    (hncv : ¬ CriticalValue f (D.center ⟨d, by omega⟩ v))
    (ha : f.eval a = D.center ⟨d, by omega⟩ v)
    (hunique : ∀ q : K, f.eval q = D.center ⟨d, by omega⟩ v →
      (CriticalValue f q ↔ q = a)) :
    let M := (iteratePolynomial f d - C p).rootMultiplicity (D.center ⟨d, by omega⟩ v)
    (∑ i : Fin 3, localSign (g ^ M) (d := d + 1) hd (Fin.snoc v i)) = 1 := by
  let x : Fin n := ⟨d, by omega⟩
  let y : Fin n := ⟨d + 1, by omega⟩
  let M := (iteratePolynomial f d - C p).rootMultiplicity (D.center x.castSucc v)
  have hreg (q : K) (hq : f.eval q = D.center x.castSucc v) : f.derivative.eval q ≠ 0 := by
    intro hqD
    exact hncv ⟨q, hqD, hq⟩
  have hm (i : Fin 3) : (iteratePolynomial f (d + 1) - C p).rootMultiplicity
      (D.center y.castSucc (Fin.snoc v i)) = M := by
    change (iteratePolynomial f (x.val + 1) - C p).rootMultiplicity
      (D.center x.succ (Fin.snoc v i)) = M
    rw [D.multiplicity_succ hf x, Fin.init_snoc,
      rootMultiplicity_sub_eval_eq_one f _ (hreg _ (by
        simpa only [Fin.init_snoc] using D.parent x (Fin.snoc v i))), mul_one]
  have hbits (i : Fin 3) : localSign (g ^ M) (d := d + 1) hd (Fin.snoc v i) =
      if D.center x.succ (Fin.snoc v i) = a then 1 else 0 := by
    have h := D.first_return_bit hf hsimple y (Fin.snoc v i)
    change localSign (g ^ ((iteratePolynomial f (d + 1) - C p).rootMultiplicity
      (D.center y.castSucc (Fin.snoc v i)))) hd (Fin.snoc v i) =
        if CriticalValue f (D.center x.succ (Fin.snoc v i)) then 1 else 0 at h
    rw [hm, hunique _ (by
      change f.eval (D.center x.succ (Fin.snoc v i)) = D.center x.castSucc v
      simpa only [Fin.init_snoc] using D.parent x (Fin.snoc v i))] at h
    exact h
  have hc : Nat.card {i : Fin 3 // D.center x.succ (Fin.snoc v i) = a} = 1 := by
    rw [D.child_center_card hf x v a ha, rootMultiplicity_sub_eval_eq_one f a (hreg a ha)]
  change (∑ i : Fin 3, localSign (g ^ M) hd (Fin.snoc v i)) = 1
  simp_rw [hbits]
  rw [sum_indicator, hc]
  rfl

noncomputable def Profile.unique_bottom_witness {K : Type*} [Field K] [CharZero K]
    {f : K[X]} {p : K} {n : ℕ} {g : Aut n}
    (D : Profile f p n g) (hf : f.natDegree ≠ 0)
    (hsimple : ∀ x, f.derivative.eval x = 0 → f.derivative.derivative.eval x ≠ 0)
    (d : ℕ) (hd : d + 2 ≤ n) (v : Word d) (a : K)
    (hncv : ¬ CriticalValue f (D.center ⟨d, by omega⟩ v))
    (ha : f.eval a = D.center ⟨d, by omega⟩ v)
    (hunique : ∀ q : K, f.eval q = D.center ⟨d, by omega⟩ v →
      (CriticalValue f q ↔ q = a)) :
    ∃ M : ℕ, (∀ i : Fin 3, atLevel (g ^ M) (d + 1) (by omega) (Fin.snoc v i) = Fin.snoc v i) ∧
      ∃ i j : Fin 3, localSign (g ^ M) (d := d + 1) hd (Fin.snoc v i) ≠
        localSign (g ^ M) (d := d + 1) hd (Fin.snoc v j) := by
  let x : Fin n := ⟨d, by omega⟩
  let y : Fin n := ⟨d + 1, by omega⟩
  let M := (iteratePolynomial f d - C p).rootMultiplicity (D.center x.castSucc v)
  have hreg (q : K) (hq : f.eval q = D.center x.castSucc v) : f.derivative.eval q ≠ 0 := by
    intro hqD
    exact hncv ⟨q, hqD, hq⟩
  have hc : Nat.card {i : Fin 3 // D.center x.succ (Fin.snoc v i) = a} = 1 := by
    rw [D.child_center_card hf x v a ha, rootMultiplicity_sub_eval_eq_one f a (hreg a ha)]
  have hnotall : ¬ ∀ j : Fin 3, D.center x.succ (Fin.snoc v j) = a := by
    intro hall
    norm_num [Nat.card_eq_fintype_card, Fintype.card_subtype, hall] at hc
  obtain ⟨j, hj⟩ := not_forall.mp hnotall
  obtain ⟨i, hi⟩ := D.exists_child_center hf x v a ha
  have hbits (k : Fin 3) : localSign (g ^ M) (d := d + 1) hd (Fin.snoc v k) =
      if D.center x.succ (Fin.snoc v k) = a then 1 else 0 := by
    have hm : (iteratePolynomial f (d + 1) - C p).rootMultiplicity
        (D.center y.castSucc (Fin.snoc v k)) = M := by
      change (iteratePolynomial f (x.val + 1) - C p).rootMultiplicity
        (D.center x.succ (Fin.snoc v k)) = M
      rw [D.multiplicity_succ hf x, Fin.init_snoc,
        rootMultiplicity_sub_eval_eq_one f _ (hreg _ (by
          simpa only [Fin.init_snoc] using D.parent x (Fin.snoc v k))), mul_one]
    have h := D.first_return_bit hf hsimple y (Fin.snoc v k)
    change localSign (g ^ ((iteratePolynomial f (d + 1) - C p).rootMultiplicity
      (D.center y.castSucc (Fin.snoc v k)))) hd (Fin.snoc v k) =
        if CriticalValue f (D.center x.succ (Fin.snoc v k)) then 1 else 0 at h
    rw [hm, hunique _ (by
      change f.eval (D.center x.succ (Fin.snoc v k)) = D.center x.castSucc v
      simpa only [Fin.init_snoc] using D.parent x (Fin.snoc v k))] at h
    exact h
  refine ⟨M, ?_, i, j, ?_⟩
  · simpa only [mul_one] using D.return_fixes_children hf x v 1 (by
      intro q hq
      rw [rootMultiplicity_sub_eval_eq_one f q (hreg q hq)])
  · rw [hbits, hbits, if_pos hi, if_neg hj]
    decide

end PCFCenteredTree

namespace PCFCenteredTree
open Polynomial PCFTree PCFRamification
open scoped Classical BigOperators

noncomputable def Profile.middle_witness {K : Type*} [Field K] [CharZero K]
    {f : K[X]} {p : K} {n : ℕ} {g : Aut n}
    (D : Profile f p n g) (hf : f.natDegree ≠ 0)
    (hsimple : ∀ x, f.derivative.eval x = 0 → f.derivative.derivative.eval x ≠ 0)
    (d : ℕ) (hd : d + 3 ≤ n) (v : Word d) (b r a : K)
    (hb : f.eval b = D.center ⟨d, by omega⟩ v)
    (hbcrit : f.derivative.eval b = 0) (hbncv : ¬ CriticalValue f b)
    (hr : f.eval r = D.center ⟨d, by omega⟩ v)
    (hrreg : f.derivative.eval r ≠ 0) (hrncv : ¬ CriticalValue f r)
    (hcover : ∀ q, f.eval q = D.center ⟨d, by omega⟩ v → q = b ∨ q = r)
    (ha : f.eval a = b) (hunique : ∀ q, f.eval q = b → (CriticalValue f q ↔ q = a)) :
    ∃ M : ℕ,
      (∀ i j : Fin 3, atLevel (g ^ M) (d + 2) (by omega)
        (Fin.snoc (Fin.snoc v i) j) = Fin.snoc (Fin.snoc v i) j) ∧
      ∃ i j : Fin 3,
        (∑ k : Fin 3, localSign (g ^ M) (d := d + 2) hd (Fin.snoc (Fin.snoc v i) k)) ≠
        (∑ k : Fin 3, localSign (g ^ M) (d := d + 2) hd (Fin.snoc (Fin.snoc v j) k)) := by
  let x : Fin n := ⟨d, by omega⟩
  let y : Fin n := ⟨d + 1, by omega⟩
  let z : Fin n := ⟨d + 2, by omega⟩
  let M := (iteratePolynomial f d - C p).rootMultiplicity (D.center x.castSucc v)
  have hchild (i : Fin 3) : f.eval (D.center x.succ (Fin.snoc v i)) = D.center x.castSucc v := by
    simpa only [Fin.init_snoc] using D.parent x (Fin.snoc v i)
  have hgrand (i j : Fin 3) : f.eval (D.center y.succ (Fin.snoc (Fin.snoc v i) j)) =
      D.center x.succ (Fin.snoc v i) := by
    change f.eval (D.center y.succ (Fin.snoc (Fin.snoc v i) j)) =
      D.center y.castSucc (Fin.snoc v i)
    simpa only [Fin.init_snoc] using D.parent y (Fin.snoc (Fin.snoc v i) j)
  have hnotcv (i : Fin 3) : ¬ CriticalValue f (D.center x.succ (Fin.snoc v i)) := by
    rcases hcover _ (hchild i) with h | h <;> rw [h]
    · exact hbncv
    · exact hrncv
  have hreg (i j : Fin 3) : f.derivative.eval (D.center y.succ (Fin.snoc (Fin.snoc v i) j)) ≠ 0 := by
    intro hc
    exact hnotcv i ⟨_, hc, hgrand i j⟩
  refine ⟨M * 2, ?_, ?_⟩
  · intro i j
    apply (D.period z.castSucc (Fin.snoc (Fin.snoc v i) j) _).mpr
    change (iteratePolynomial f (y.val + 1) - C p).rootMultiplicity
      (D.center y.succ (Fin.snoc (Fin.snoc v i) j)) ∣ M * 2
    rw [D.multiplicity_succ hf y, Fin.init_snoc,
      rootMultiplicity_sub_eval_eq_one f _ (hreg i j), mul_one]
    change (iteratePolynomial f (x.val + 1) - C p).rootMultiplicity
      (D.center x.succ (Fin.snoc v i)) ∣ M * 2
    rw [D.multiplicity_succ hf x, Fin.init_snoc]
    apply Nat.mul_dvd_mul_left
    rcases local_index_one_or_two f hsimple (D.center x.succ (Fin.snoc v i)) with hm | hm
    · simpa only [hm] using (one_dvd (2 : ℕ))
    · simpa only [hm] using (dvd_rfl : (2 : ℕ) ∣ 2)
  · obtain ⟨i, hi⟩ := D.exists_child_center hf x v b hb
    obtain ⟨j, hj⟩ := D.exists_child_center hf x v r hr
    have hMi : (iteratePolynomial f (d + 1) - C p).rootMultiplicity
        (D.center y.castSucc (Fin.snoc v i)) = M * 2 := by
      change (iteratePolynomial f (x.val + 1) - C p).rootMultiplicity
        (D.center x.succ (Fin.snoc v i)) = M * 2
      rw [D.multiplicity_succ hf x, Fin.init_snoc, hi,
        rootMultiplicity_sub_eval_eq_two f b hbcrit (hsimple b hbcrit)]
    have hMj : (iteratePolynomial f (d + 1) - C p).rootMultiplicity
        (D.center y.castSucc (Fin.snoc v j)) = M := by
      change (iteratePolynomial f (x.val + 1) - C p).rootMultiplicity
        (D.center x.succ (Fin.snoc v j)) = M
      rw [D.multiplicity_succ hf x, Fin.init_snoc, hj,
        rootMultiplicity_sub_eval_eq_one f r hrreg, mul_one]
    have hrowi := D.odd_row_return hf hsimple (d + 1) hd (Fin.snoc v i) a
      (by change ¬ CriticalValue f (D.center x.succ (Fin.snoc v i)); rw [hi]; exact hbncv)
      (by change f.eval a = D.center x.succ (Fin.snoc v i); rw [hi]; exact ha)
      (by change ∀ q, f.eval q = D.center x.succ (Fin.snoc v i) → (CriticalValue f q ↔ q = a)
          rw [hi]; exact hunique)
    change (∑ k : Fin 3, localSign (g ^
      ((iteratePolynomial f (d + 1) - C p).rootMultiplicity
        (D.center y.castSucc (Fin.snoc v i)))) hd (Fin.snoc (Fin.snoc v i) k)) = 1 at hrowi
    rw [hMi] at hrowi
    have hrowj (k : Fin 3) : localSign (g ^ (M * 2)) hd (Fin.snoc (Fin.snoc v j) k) = 0 := by
      have hMgrand : (iteratePolynomial f (d + 2) - C p).rootMultiplicity
          (D.center z.castSucc (Fin.snoc (Fin.snoc v j) k)) = M := by
        change (iteratePolynomial f (y.val + 1) - C p).rootMultiplicity
          (D.center y.succ (Fin.snoc (Fin.snoc v j) k)) = M
        rw [D.multiplicity_succ hf y, Fin.init_snoc,
          rootMultiplicity_sub_eval_eq_one f _ (hreg j k), mul_one, hMj]
      have h := D.double_return_bit_zero z (Fin.snoc (Fin.snoc v j) k)
      change localSign (g ^ (_ * 2)) hd (Fin.snoc (Fin.snoc v j) k) = 0 at h
      rwa [hMgrand] at h
    refine ⟨i, j, ?_⟩
    rw [hrowi]
    simp only [hrowj, Finset.sum_const_zero]
    decide

end PCFCenteredTree

namespace PCFTreeKernel
open PCFTree
open scoped Classical

noncomputable def kernelSigns_coord_iff {J : Type*} (n : ℕ)
    (H : Subgroup (Aut (n + 1))) (E : Word n ≃ J) (v : J → ZMod 2) :
    v ∈ PCFKernelSigns.kernelSigns (coordParent n E) (coordSign n E)
      (coordSign_one n E) (coordSign_mul n E) H ↔
      ∃ g ∈ H, parent n g = 1 ∧ ∀ w : Word n, outputSign g le_rfl w = v (E w) := by
  constructor
  · rintro ⟨g, hg, hπ, hs⟩
    have hlevel : atLevel g n (by omega) = 1 := by
      have h0 : permReindex E (levelHom (n + 1) n (by omega) g) = 1 := by
        simpa only [coordParent, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] using hπ
      exact (permReindex E).injective (h0.trans (map_one (permReindex E)).symm)
    refine ⟨g, hg, (parent_eq_one_iff_level _).mpr hlevel, ?_⟩
    intro w
    have h := congrFun hs (E w)
    simpa only [coordSign, Equiv.symm_apply_apply] using h
  · rintro ⟨g, hg, hp, hs⟩
    refine ⟨g, hg, ?_, ?_⟩
    · change permReindex E (atLevel g n (by omega)) = 1
      rw [(parent_eq_one_iff_level _).mp hp, map_one]
    · funext j
      exact (hs (E.symm j)).trans (congrArg v (E.apply_symm_apply j))

noncomputable def coord_even_of_tuple_even {J : Type*} (n : ℕ)
    (H : Subgroup (Aut (n + 1))) (E : Word n ≃ J)
    (heven : ∀ r : Word n → Equiv.Perm (Fin 3),
      (∀ w, Equiv.Perm.sign (r w) = 1) → r ∈ tupleKernel n H) :
    ∀ r : J → Equiv.Perm (Fin 3),
      (∀ j, Equiv.Perm.sign (r j) = 1) → r ∈ coordKernel n H E := by
  intro r hr
  let p := (tupleReindex E).symm r
  refine Subgroup.mem_map.mpr ⟨p, heven p (fun w => hr (E w)), ?_⟩
  exact (tupleReindex E).apply_symm_apply r

end PCFTreeKernel

namespace PCFActualNineStep
open PCFTree PCFTreeKernel PCFTreeRows PCFActualTripleStep
open scoped Classical BigOperators

noncomputable def bottom_augmentation_reindex (d : ℕ) (H : Subgroup (Aut (d + 3)))
    (hbottom : ∀ v : Word (d + 1) × Fin 3 → ZMod 2, (∀ b, ∑ i, v (b, i) = 0) →
      v ∈ PCFKernelSigns.kernelSigns (coordParent (d + 2) (snocWordEquiv (d + 1)))
        (coordSign (d + 2) (snocWordEquiv (d + 1)))
        (coordSign_one (d + 2) (snocWordEquiv (d + 1)))
        (coordSign_mul (d + 2) (snocWordEquiv (d + 1))) H) :
    ∀ v : (Word d × Fin 3) × Fin 3 → ZMod 2, (∀ p, ∑ j, v (p, j) = 0) →
      v ∈ PCFKernelSigns.kernelSigns (coordParent (d + 2) (doubleWordEquiv d))
        (coordSign (d + 2) (doubleWordEquiv d))
        (coordSign_one (d + 2) (doubleWordEquiv d))
        (coordSign_mul (d + 2) (doubleWordEquiv d)) H := by
  intro v hv
  let w : Word (d + 1) × Fin 3 → ZMod 2 := fun x => v (snocWordEquiv d x.1, x.2)
  have hw : w ∈ PCFKernelSigns.kernelSigns _ _ _ _ H :=
    hbottom w (fun b => hv (snocWordEquiv d b))
  obtain ⟨g, hg, hp, hs⟩ := (kernelSigns_coord_iff _ _ _ _).mp hw
  apply (kernelSigns_coord_iff _ _ _ _).mpr
  refine ⟨g, hg, hp, ?_⟩
  intro z
  exact hs z

noncomputable def row_rotation_lifts (d : ℕ) (H : Subgroup (Aut (d + 3)))
    (hparent : 3 ^ Nat.card (Vertices (d + 2)) ∣ Nat.card (H.map (parent (d + 2)))) :
    ∀ b : Word d, ∃ u ∈ H,
      PCFKernelSigns.IsTwistedRowRotation (coordParent (d + 2) (doubleWordEquiv d)) b u := by
  intro b
  obtain ⟨r, hr, φ, hin, hout⟩ := exists_twistedRow_of_full_three_part d
    (H.map (parent (d + 2))) hparent b
  obtain ⟨u, hu, hur⟩ := Subgroup.mem_map.mp hr
  refine ⟨u, hu, φ, ?_, ?_⟩
  · intro i j
    change doubleLeafHom d (parent (d + 2) u) ((b, i), j) = _
    rw [hur]
    exact hin i j
  · intro c hc i j
    change doubleLeafHom d (parent (d + 2) u) ((c, i), j) = _
    rw [hur]
    exact hout c hc i j

noncomputable def nine_step (d : ℕ) (H : Subgroup (Aut (d + 3)))
    (hparent : 3 ^ Nat.card (Vertices (d + 2)) ∣ Nat.card (H.map (parent (d + 2))))
    (hcycle : ∃ g ∈ H, (atLevel g (d + 3) le_rfl).IsCycleOn Set.univ)
    (hbottom : ∀ b : Word (d + 1), ∃ g ∈ H,
      (∀ i : Fin 3, atLevel g (d + 2) (by omega) (Fin.snoc b i) = Fin.snoc b i) ∧
      ∃ i j : Fin 3, localSign g (d := d + 2) le_rfl (Fin.snoc b i) ≠
        localSign g (d := d + 2) le_rfl (Fin.snoc b j))
    (hmiddle : ∀ b : Word d, ∃ g ∈ H,
      (∀ i j : Fin 3, atLevel g (d + 2) (by omega)
        (Fin.snoc (Fin.snoc b i) j) = Fin.snoc (Fin.snoc b i) j) ∧
      ∃ i j : Fin 3,
        (∑ k : Fin 3, localSign g (d := d + 2) le_rfl (Fin.snoc (Fin.snoc b i) k)) ≠
        (∑ k : Fin 3, localSign g (d := d + 2) le_rfl (Fin.snoc (Fin.snoc b j) k))) :
    5038848 ^ (3 ^ d) ≤ Nat.card (tupleKernel (d + 2) H) ∧
      3 ^ Nat.card (Vertices (d + 3)) ∣ Nat.card H := by
  obtain ⟨g, hg, hgc⟩ := hcycle
  have haug3 := augmentation_of_inertia (d + 1) H hparent hbottom
  have heven3 := coordKernel_contains_even (d + 2) H (snocWordEquiv (d + 1)) g hg hgc haug3
  have hevenW := tupleKernel_even_of_coord_even (d + 2) H (snocWordEquiv (d + 1)) heven3
  have heven9 := coord_even_of_tuple_even (d + 2) H (doubleWordEquiv d) hevenW
  have haug9 := PCFKernelSigns.twisted_nine_augmentation
    (coordParent (d + 2) (doubleWordEquiv d)) (coordSign (d + 2) (doubleWordEquiv d))
    (coordSign_one (d + 2) (doubleWordEquiv d)) (coordSign_mul (d + 2) (doubleWordEquiv d)) H
    (bottom_augmentation_reindex d H haug3) (row_rotation_lifts d H hparent) (by
      intro b
      obtain ⟨u, hu, hfix, i, j, hrow⟩ := hmiddle b
      have hsign (i j : Fin 3) : coordSign (d + 2) (doubleWordEquiv d) u ((b, i), j) =
          localSign u le_rfl (Fin.snoc (Fin.snoc b i) j) :=
        outputSign_of_fixed u le_rfl _ (hfix i j)
      refine ⟨u, hu, ?_, i, j, ?_⟩
      · intro k l
        change doubleWordEquiv d (atLevel u (d + 2) (by omega)
          (Fin.snoc (Fin.snoc b k) l)) = ((b, k), l)
        rw [hfix, doubleWordEquiv_snoc]
      · simpa only [hsign] using hrow)
  refine ⟨?_, full_three_part_step (d + 2) H hevenW hparent⟩
  simpa only [card_word] using nine_kernel_card_lower (d + 2) H (doubleWordEquiv d) heven9 haug9

end PCFActualNineStep

namespace PCFInertiaTransport
open PCFTree PCFTreeRows
open scoped Classical BigOperators

noncomputable def fixed_nine_conjugate {n d : ℕ} (H : Subgroup (Aut n)) (hd : d + 3 ≤ n)
    (a g : Aut n) (ha : a ∈ H) (hg : g ∈ H) (v b : Word d)
    (hab : atLevel a d (by omega) v = b)
    (hfix : ∀ i j : Fin 3, atLevel g (d + 2) (by omega)
      (Fin.snoc (Fin.snoc v i) j) = Fin.snoc (Fin.snoc v i) j)
    (hrow : ∃ i j : Fin 3,
      (∑ k : Fin 3, localSign g (d := d + 2) hd (Fin.snoc (Fin.snoc v i) k)) ≠
      (∑ k : Fin 3, localSign g (d := d + 2) hd (Fin.snoc (Fin.snoc v j) k))) :
    ∃ h ∈ H,
      (∀ i j : Fin 3, atLevel h (d + 2) (by omega)
        (Fin.snoc (Fin.snoc b i) j) = Fin.snoc (Fin.snoc b i) j) ∧
      ∃ i j : Fin 3,
        (∑ k : Fin 3, localSign h (d := d + 2) hd (Fin.snoc (Fin.snoc b i) k)) ≠
        (∑ k : Fin 3, localSign h (d := d + 2) hd (Fin.snoc (Fin.snoc b j) k)) := by
  let h := a * g * a⁻¹
  let α := localPerm a (d := d) (by omega) v
  let β (i : Fin 3) := localPerm a (d := d + 1) (by omega) (Fin.snoc v i)
  have hm (i j : Fin 3) : atLevel a (d + 2) (by omega) (Fin.snoc (Fin.snoc v i) j) =
      Fin.snoc (Fin.snoc b (α i)) (β i j) := by
    rw [action_on_snoc, action_on_snoc, hab]
  have hconj (i j : Fin 3) : atLevel h (d + 2) (by omega)
      (atLevel a (d + 2) (by omega) (Fin.snoc (Fin.snoc v i) j)) =
      atLevel a (d + 2) (by omega) (Fin.snoc (Fin.snoc v i) j) := by
    simp only [h, atLevel_mul, atLevel_inv, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_def, Equiv.symm_apply_apply, hfix]
  have hsign (i j : Fin 3) : localSign h hd (Fin.snoc (Fin.snoc b (α i)) (β i j)) =
      localSign g hd (Fin.snoc (Fin.snoc v i) j) := by
    have hs := localSign_conjugate_fixed a g hd (Fin.snoc (Fin.snoc v i) j) (hfix i j)
    simpa only [hm] using hs
  have hrows (i : Fin 3) :
      (∑ j : Fin 3, localSign h hd (Fin.snoc (Fin.snoc b (α i)) j)) =
      ∑ j : Fin 3, localSign g hd (Fin.snoc (Fin.snoc v i) j) := by
    calc
      _ = ∑ j : Fin 3, localSign h hd (Fin.snoc (Fin.snoc b (α i)) (β i j)) :=
        (Equiv.sum_comp (β i) _).symm
      _ = _ := Finset.sum_congr rfl (fun j _ => hsign i j)
  refine ⟨h, H.mul_mem (H.mul_mem ha hg) (H.inv_mem ha), ?_, ?_⟩
  · intro i j
    have hx := hconj (α.symm i) ((β (α.symm i)).symm j)
    simpa only [hm, Equiv.apply_symm_apply] using hx
  · obtain ⟨i, j, hij⟩ := hrow
    exact ⟨α i, α j, by rw [hrows, hrows]; exact hij⟩

noncomputable def fixed_nines_everywhere {n d : ℕ} (H : Subgroup (Aut n)) (hd : d + 3 ≤ n)
    (hcycle : ∃ a ∈ H, (atLevel a n le_rfl).IsCycleOn Set.univ)
    (hwit : ∃ v : Word d, ∃ g ∈ H,
      (∀ i j : Fin 3, atLevel g (d + 2) (by omega)
        (Fin.snoc (Fin.snoc v i) j) = Fin.snoc (Fin.snoc v i) j) ∧
      ∃ i j : Fin 3,
        (∑ k : Fin 3, localSign g (d := d + 2) hd (Fin.snoc (Fin.snoc v i) k)) ≠
        (∑ k : Fin 3, localSign g (d := d + 2) hd (Fin.snoc (Fin.snoc v j) k))) :
    ∀ b : Word d, ∃ g ∈ H,
      (∀ i j : Fin 3, atLevel g (d + 2) (by omega)
        (Fin.snoc (Fin.snoc b i) j) = Fin.snoc (Fin.snoc b i) j) ∧
      ∃ i j : Fin 3,
        (∑ k : Fin 3, localSign g (d := d + 2) hd (Fin.snoc (Fin.snoc b i) k)) ≠
        (∑ k : Fin 3, localSign g (d := d + 2) hd (Fin.snoc (Fin.snoc b j) k)) := by
  intro b
  obtain ⟨a, ha, hac⟩ := hcycle
  obtain ⟨v, g, hg, hfix, hrow⟩ := hwit
  have hdcycle := cycle_at_level n a hac d (by omega)
  have hc : (atLevel a d (by omega)).IsCycleOn (Finset.univ : Finset (Word d)) := by
    simpa only [Finset.coe_univ] using hdcycle
  obtain ⟨k, _, hk⟩ := hc.exists_pow_eq (Finset.mem_univ v) (Finset.mem_univ b)
  apply fixed_nine_conjugate H hd (a ^ k) g (H.pow_mem ha k) hg v b _ hfix hrow
  change (levelHom n d (by omega) (a ^ k)) v = b
  rw [map_pow]
  exact hk

end PCFInertiaTransport

namespace PCFGenericWitnesses
open Polynomial PCFTree PCFRamification PCFCenteredTree PCFInertiaTransport
open scoped Classical BigOperators

section
variable {R K L : Type*} [Field R] [CharZero R] [Field K] [CharZero K]
variable [Field L] [Algebra R K] [Algebra R L] [Algebra (RatFunc R) L]
variable [IsScalarTower R (RatFunc R) L] [IsAlgClosed K] [IsAlgClosed L]
variable [Normal (RatFunc R) L]

noncomputable def unique_bottom_triples (P : R[X]) (hP : P.natDegree = 3) (d : ℕ)
    (hsimple : ∀ x : K, (P.map (algebraMap R K)).derivative.eval x = 0 →
      (P.map (algebraMap R K)).derivative.derivative.eval x ≠ 0)
    (b a : K) (hncv : ¬ CriticalValue (P.map (algebraMap R K)) b)
    (ha : (P.map (algebraMap R K)).eval a = b)
    (hunique : ∀ q, (P.map (algebraMap R K)).eval q = b →
      (CriticalValue (P.map (algebraMap R K)) q ↔ q = a))
    (hcycle : ∃ g ∈ PCFGenericTree.Gamma (L := L) P hP (d + 2),
      (atLevel g (d + 2) le_rfl).IsCycleOn Set.univ) :
    ∀ v : Word d, ∃ g ∈ PCFGenericTree.Gamma (L := L) P hP (d + 2),
      (∀ i : Fin 3, atLevel g (d + 1) (by omega) (Fin.snoc v i) = Fin.snoc v i) ∧
      ∃ i j : Fin 3, localSign g (d := d + 1) le_rfl (Fin.snoc v i) ≠
        localSign g (d := d + 1) le_rfl (Fin.snoc v j) := by
  let f := P.map (algebraMap R K)
  let p := (iteratePolynomial f d).eval b
  have hf : f.natDegree ≠ 0 := by simpa only [f, Polynomial.natDegree_map, hP] using
    (by decide : (3 : ℕ) ≠ 0)
  obtain ⟨g, hg, ⟨D⟩⟩ := exists_actual_profile (L := L) P hP p (d + 2)
  obtain ⟨v, hv⟩ := D.exists_center hf ⟨d, by omega⟩ b rfl
  obtain ⟨M, hfix, hsign⟩ := D.unique_bottom_witness hf hsimple d le_rfl v a
    (by simpa only [hv] using hncv) (by simpa only [hv] using ha)
    (by simpa only [hv] using hunique)
  exact fixed_triples_everywhere (PCFGenericTree.Gamma P hP (d + 2)) le_rfl hcycle
    ⟨v, g ^ M, (PCFGenericTree.Gamma P hP (d + 2)).pow_mem hg M, hfix, hsign⟩

noncomputable def middle_nines (P : R[X]) (hP : P.natDegree = 3) (d : ℕ)
    (hsimple : ∀ x : K, (P.map (algebraMap R K)).derivative.eval x = 0 →
      (P.map (algebraMap R K)).derivative.derivative.eval x ≠ 0)
    (c b r a : K) (hb : (P.map (algebraMap R K)).eval b = c)
    (hbcrit : (P.map (algebraMap R K)).derivative.eval b = 0)
    (hbncv : ¬ CriticalValue (P.map (algebraMap R K)) b)
    (hr : (P.map (algebraMap R K)).eval r = c)
    (hrreg : (P.map (algebraMap R K)).derivative.eval r ≠ 0)
    (hrncv : ¬ CriticalValue (P.map (algebraMap R K)) r)
    (hcover : ∀ q, (P.map (algebraMap R K)).eval q = c → q = b ∨ q = r)
    (ha : (P.map (algebraMap R K)).eval a = b)
    (hunique : ∀ q, (P.map (algebraMap R K)).eval q = b →
      (CriticalValue (P.map (algebraMap R K)) q ↔ q = a))
    (hcycle : ∃ g ∈ PCFGenericTree.Gamma (L := L) P hP (d + 3),
      (atLevel g (d + 3) le_rfl).IsCycleOn Set.univ) :
    ∀ v : Word d, ∃ g ∈ PCFGenericTree.Gamma (L := L) P hP (d + 3),
      (∀ i j : Fin 3, atLevel g (d + 2) (by omega)
        (Fin.snoc (Fin.snoc v i) j) = Fin.snoc (Fin.snoc v i) j) ∧
      ∃ i j : Fin 3,
        (∑ k : Fin 3, localSign g (d := d + 2) le_rfl (Fin.snoc (Fin.snoc v i) k)) ≠
        (∑ k : Fin 3, localSign g (d := d + 2) le_rfl (Fin.snoc (Fin.snoc v j) k)) := by
  let f := P.map (algebraMap R K)
  let p := (iteratePolynomial f d).eval c
  have hf : f.natDegree ≠ 0 := by simpa only [f, Polynomial.natDegree_map, hP] using
    (by decide : (3 : ℕ) ≠ 0)
  obtain ⟨g, hg, ⟨D⟩⟩ := exists_actual_profile (L := L) P hP p (d + 3)
  obtain ⟨v, hv⟩ := D.exists_center hf ⟨d, by omega⟩ c rfl
  obtain ⟨M, hfix, hrow⟩ := D.middle_witness hf hsimple d le_rfl v b r a
    (by simpa only [hv] using hb) hbcrit hbncv (by simpa only [hv] using hr)
    hrreg hrncv (by simpa only [hv] using hcover) ha hunique
  exact fixed_nines_everywhere (PCFGenericTree.Gamma P hP (d + 3)) le_rfl hcycle
    ⟨v, g ^ M, (PCFGenericTree.Gamma P hP (d + 3)).pow_mem hg M, hfix, hrow⟩

end
end PCFGenericWitnesses

namespace PCFSmallBases
open PCFTree PCFTreeKernel PCFActualTripleStep
open scoped BigOperators

set_option maxRecDepth 4000 in
set_option maxHeartbeats 400000 in
noncomputable def s3_generated_by_even_odd (H : Subgroup (Equiv.Perm (Fin 3)))
    (p q : Equiv.Perm (Fin 3)) (hp : p ∈ H) (hq : q ∈ H)
    (hpe : Equiv.Perm.sign p = 1) (hpn : p ≠ 1) (hqo : Equiv.Perm.sign q ≠ 1) : H = ⊤ := by
  letI : DecidableEq (Equiv.Perm (Fin 3)) := Fintype.decidableEqEquivFintype
  letI : Fintype (Equiv.Perm (Fin 3)) := fintypePerm
  have hfinite : ∀ p q r : Equiv.Perm (Fin 3), Equiv.Perm.sign p = 1 → p ≠ 1 →
      Equiv.Perm.sign q ≠ 1 → ∃ i : Fin 3, ∃ b : Bool,
        r = p ^ i.val * (if b then q else 1) := by decide
  apply top_unique
  intro r _
  obtain ⟨i, b, hr⟩ := hfinite p q r hpe hpn hqo
  rw [hr]
  apply H.mul_mem (H.pow_mem hp i.val)
  cases b
  · simpa using H.one_mem
  · simpa using hq

noncomputable def card_first_group (H : Subgroup (Aut 1))
    (hcycle : ∃ g ∈ H, (atLevel g 1 le_rfl).IsCycleOn Set.univ)
    (hodd : ∃ g ∈ H, Equiv.Perm.sign (localPerm g (d := 0) le_rfl Fin.elim0) ≠ 1) :
    Nat.card H = 6 := by
  classical
  obtain ⟨g, hg, hgc⟩ := hcycle
  obtain ⟨p, hp, hps⟩ := full_cycle_kernel_element H g hg hgc
  obtain ⟨q, hq, hqs⟩ := hodd
  let K := tupleKernel 0 H
  let ev : (Word 0 → Equiv.Perm (Fin 3)) →* Equiv.Perm (Fin 3) :=
    { toFun := fun r => r Fin.elim0
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hpar : parent 0 q = 1 := Subsingleton.elim _ _
  let r : Word 0 → Equiv.Perm (Fin 3) := fun v => localPerm q (d := 0) le_rfl v
  have hr : r ∈ K := (mem_tupleKernel 0 H r).mpr ⟨q, hq, hpar, rfl⟩
  have htop : K.map ev = ⊤ := s3_generated_by_even_odd (K.map ev) (p Fin.elim0) (r Fin.elim0)
    (Subgroup.mem_map.mpr ⟨p, hp, rfl⟩) (Subgroup.mem_map.mpr ⟨r, hr, rfl⟩)
    (hps Fin.elim0).1 (hps Fin.elim0).2 hqs
  have hK : K = ⊤ := by
    apply top_unique
    intro a _
    have hm : a Fin.elim0 ∈ K.map ev := by rw [htop]; trivial
    obtain ⟨b, hb, hba⟩ := Subgroup.mem_map.mp hm
    have heq : b = a := by
      funext v
      have hv : v = (Fin.elim0 : Word 0) := Subsingleton.elim _ _
      rw [hv]
      exact hba
    exact heq ▸ hb
  have hcard : Nat.card (tupleKernel 0 H) = 6 := by
    change Nat.card K = 6
    rw [hK, Nat.card_eq_fintype_card]
    norm_num [Fintype.card_fun, card_S3, Word]
  have hproduct := card_kernel_mul_parent 0 H
  have hpone : Nat.card (H.map (parent 0)) = 1 := by
    letI : Inhabited (H.map (parent 0)) := ⟨1⟩
    letI : Unique (H.map (parent 0)) := Unique.mk' (H.map (parent 0))
    simp only [Nat.card_eq_fintype_card, Fintype.card_unique]
  rw [hcard, hpone, mul_one] at hproduct
  exact hproduct.symm

noncomputable def card_second_kernel (H : Subgroup (Aut 2))
    (hparent : 3 ^ Nat.card (Vertices 1) ∣ Nat.card (H.map (parent 1)))
    (hcycle : ∃ g ∈ H, (atLevel g 2 le_rfl).IsCycleOn Set.univ)
    (hwit : ∀ b : Word 0, ∃ g ∈ H,
      (∀ i : Fin 3, atLevel g 1 (by omega) (Fin.snoc b i) = Fin.snoc b i) ∧
      ∃ i j : Fin 3, localSign g (d := 1) le_rfl (Fin.snoc b i) ≠
        localSign g (d := 1) le_rfl (Fin.snoc b j))
    (hodd : ∃ g ∈ H, parent 1 g = 1 ∧
      (∑ i : Fin 3, localSign g (d := 1) le_rfl (Fin.snoc Fin.elim0 i)) = 1) :
    Nat.card (tupleKernel 1 H) = 216 := by
  classical
  let E := snocWordEquiv 0
  let S := PCFKernelSigns.kernelSigns (coordParent 1 E) (coordSign 1 E)
    (coordSign_one 1 E) (coordSign_mul 1 E) H
  have haug := augmentation_of_inertia 0 H hparent hwit
  obtain ⟨g, hg, hgc⟩ := hcycle
  have heven := coordKernel_contains_even 1 H E g hg hgc haug
  obtain ⟨q, hq, hqp, hqs⟩ := hodd
  let v0 : Word 0 × Fin 3 → ZMod 2 := coordSign 1 E q
  have hv0 : v0 ∈ S := (kernelSigns_coord_iff 1 H E v0).mpr
    ⟨q, hq, hqp, fun w => by simp only [v0, coordSign, Equiv.symm_apply_apply]⟩
  have hsum0 (b : Word 0) : (∑ i : Fin 3, v0 (b, i)) = 1 := by
    have hb : b = (Fin.elim0 : Word 0) := Subsingleton.elim _ _
    subst b
    change (∑ i : Fin 3, outputSign q le_rfl (Fin.snoc Fin.elim0 i)) = 1
    have hfix : atLevel q 1 (by omega) = 1 := (parent_eq_one_iff_level _).mp hqp
    simpa only [outputSign_of_fixed q le_rfl _ (by rw [hfix]; rfl)] using hqs
  have hall : ∀ v : Word 0 × Fin 3 → ZMod 2, v ∈ S := by
    intro v
    have hfinite : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hfinite (∑ i : Fin 3, v (Fin.elim0, i)) with hz | hz
    · apply haug v
      intro b
      have hb : b = (Fin.elim0 : Word 0) := Subsingleton.elim _ _
      simpa only [hb] using hz
    · have hd : v - v0 ∈ S := haug _ (by
        intro b
        change (∑ i : Fin 3, (v (b, i) - v0 (b, i))) = 0
        rw [Finset.sum_sub_distrib, hsum0]
        have hb : b = (Fin.elim0 : Word 0) := Subsingleton.elim _ _
        rw [hb, hz, sub_self])
      simpa only [sub_add_cancel] using S.add_mem hd hv0
  have htop : coordKernel 1 H E = ⊤ := by
    apply top_unique
    intro r _
    obtain ⟨q, hq, hqs⟩ := tuple_of_coordKernelSigns 1 H E
      (fun j => sign2 (r j)) (hall _)
    exact mem_of_even_and_sign _ heven r q hq
      (fun j => sign_eq_of_sign2_eq _ _ (hqs j))
  rw [← card_coordKernel 1 H E, htop]
  norm_num [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_prod, Word, card_S3]

end PCFSmallBases

namespace PCFCenteredTree
open Polynomial PCFTree PCFRamification

noncomputable def Profile.zero_center {K : Type*} [Field K] {f : K[X]} {p : K} {n : ℕ} {g : Aut n}
    (D : Profile f p n g) (v : Word 0) : D.center ⟨0, by omega⟩ v = p := by
  simpa only [iteratePolynomial, Polynomial.eval_X] using D.root ⟨0, by omega⟩ v

noncomputable def Profile.zero_center_of_val {K : Type*} [Field K] {f : K[X]} {p : K}
    {n : ℕ} {g : Aut n} (D : Profile f p n g) (d : Fin (n + 1))
    (hd : d.val = 0) (v : Word d.val) : D.center d v = p := by
  have h := D.root d v
  rw [hd] at h
  simpa only [iteratePolynomial, Polynomial.eval_X] using h

end PCFCenteredTree

namespace PCFGenericWitnesses
open Polynomial PCFTree PCFTreeKernel PCFRamification PCFCenteredTree PCFSmallBases
open scoped Classical BigOperators

section
variable {R K L : Type*} [Field R] [CharZero R] [Field K] [CharZero K]
variable [Field L] [Algebra R K] [Algebra R L] [Algebra (RatFunc R) L]
variable [IsScalarTower R (RatFunc R) L] [IsAlgClosed K] [IsAlgClosed L]
variable [Normal (RatFunc R) L]

noncomputable def odd_first_element (P : R[X]) (hP : P.natDegree = 3)
    (hsimple : ∀ x : K, (P.map (algebraMap R K)).derivative.eval x = 0 →
      (P.map (algebraMap R K)).derivative.derivative.eval x ≠ 0)
    (q : K) (hq : (P.map (algebraMap R K)).derivative.eval q = 0) :
    ∃ g ∈ PCFGenericTree.Gamma (L := L) P hP 1,
      Equiv.Perm.sign (localPerm g (d := 0) le_rfl Fin.elim0) ≠ 1 := by
  let f := P.map (algebraMap R K)
  let p := f.eval q
  have hf : f.natDegree ≠ 0 := by simpa only [f, Polynomial.natDegree_map, hP] using
    (by decide : (3 : ℕ) ≠ 0)
  obtain ⟨g, hg, ⟨D⟩⟩ := exists_actual_profile (L := L) P hP p 1
  have hcv : CriticalValue f p := ⟨q, hq, rfl⟩
  have hzero : D.center ((0 : Fin 1).castSucc) Fin.elim0 = p :=
    D.zero_center_of_val _ rfl _
  have hcv' : CriticalValue (P.map (algebraMap R K)) p := hcv
  have hbit := D.first_return_bit hf hsimple (0 : Fin 1) Fin.elim0
  have hbit' : localSign g (d := 0) le_rfl Fin.elim0 = 1 := by
    simpa only [hzero, Fin.val_zero, iteratePolynomial, Polynomial.rootMultiplicity_X_sub_C_self,
      pow_one, if_pos hcv'] using hbit
  refine ⟨g, hg, ?_⟩
  intro hs
  have hz : localSign g (d := 0) le_rfl Fin.elim0 = 0 := (sign2_eq_zero_iff _).mpr hs
  rw [hbit'] at hz
  exact (by decide : (1 : ZMod 2) ≠ 0) hz

noncomputable def first_group_card (P : R[X]) (hP : P.natDegree = 3)
    (hsimple : ∀ x : K, (P.map (algebraMap R K)).derivative.eval x = 0 →
      (P.map (algebraMap R K)).derivative.derivative.eval x ≠ 0)
    (q : K) (hq : (P.map (algebraMap R K)).derivative.eval q = 0)
    (hcycle : ∃ g ∈ PCFGenericTree.Gamma (L := L) P hP 1,
      (atLevel g 1 le_rfl).IsCycleOn Set.univ) :
    Nat.card (PCFGenericTree.Gamma (L := L) P hP 1) = 6 :=
  card_first_group _ hcycle (odd_first_element P hP hsimple q hq)

noncomputable def odd_second_kernel (P : R[X]) (hP : P.natDegree = 3)
    (hsimple : ∀ x : K, (P.map (algebraMap R K)).derivative.eval x = 0 →
      (P.map (algebraMap R K)).derivative.derivative.eval x ≠ 0)
    (b a : K) (hncv : ¬ CriticalValue (P.map (algebraMap R K)) b)
    (ha : (P.map (algebraMap R K)).eval a = b)
    (hunique : ∀ q, (P.map (algebraMap R K)).eval q = b →
      (CriticalValue (P.map (algebraMap R K)) q ↔ q = a)) :
    ∃ g ∈ PCFGenericTree.Gamma (L := L) P hP 2, parent 1 g = 1 ∧
      (∑ i : Fin 3, localSign g (d := 1) le_rfl (Fin.snoc Fin.elim0 i)) = 1 := by
  let f := P.map (algebraMap R K)
  have hf : f.natDegree ≠ 0 := by simpa only [f, Polynomial.natDegree_map, hP] using
    (by decide : (3 : ℕ) ≠ 0)
  obtain ⟨g, hg, ⟨D⟩⟩ := exists_actual_profile (L := L) P hP b 2
  have hzero : D.center ((0 : Fin 2).castSucc) Fin.elim0 = b :=
    D.zero_center_of_val _ rfl _
  have hreg (q : K) (hq : f.eval q = b) : f.derivative.eval q ≠ 0 := by
    intro hc
    exact hncv ⟨q, hc, hq⟩
  have hfix := D.return_fixes_children hf (0 : Fin 2) Fin.elim0 1 (by
    intro q hq
    rw [hzero] at hq
    rw [rootMultiplicity_sub_eval_eq_one f q (hreg q hq)])
  have hfix' (i : Fin 3) : atLevel g 1 (by omega) (Fin.snoc Fin.elim0 i) = Fin.snoc Fin.elim0 i := by
    simpa only [hzero, Fin.val_zero, iteratePolynomial, Polynomial.rootMultiplicity_X_sub_C_self,
      mul_one, pow_one] using hfix i
  have hpar : parent 1 g = 1 := by
    apply (parent_eq_one_iff_level _).mpr
    apply Equiv.ext
    intro w
    induction w using Fin.snocCases with
    | snoc v i =>
      have hv : v = (Fin.elim0 : Word 0) := Subsingleton.elim _ _
      subst v
      exact hfix' i
  have hsum := D.odd_row_return hf hsimple 0 le_rfl Fin.elim0 a
    (by simpa only [Profile.zero_center] using hncv)
    (by simpa only [Profile.zero_center] using ha)
    (by simpa only [Profile.zero_center] using hunique)
  refine ⟨g, hg, hpar, ?_⟩
  simpa only [Profile.zero_center, iteratePolynomial, Polynomial.rootMultiplicity_X_sub_C_self,
    pow_one] using hsum

noncomputable def second_group_card (P : R[X]) (hP : P.natDegree = 3)
    (hsimple : ∀ x : K, (P.map (algebraMap R K)).derivative.eval x = 0 →
      (P.map (algebraMap R K)).derivative.derivative.eval x ≠ 0)
    (b a : K) (hncv : ¬ CriticalValue (P.map (algebraMap R K)) b)
    (ha : (P.map (algebraMap R K)).eval a = b)
    (hunique : ∀ q, (P.map (algebraMap R K)).eval q = b →
      (CriticalValue (P.map (algebraMap R K)) q ↔ q = a))
    (hcycle : ∀ n, ∃ g ∈ PCFGenericTree.Gamma (L := L) P hP n,
      (atLevel g n le_rfl).IsCycleOn Set.univ) :
    Nat.card (PCFGenericTree.Gamma (L := L) P hP 1) = 6 ∧
      Nat.card (PCFGenericTree.Gamma (L := L) P hP 2) = 1296 := by
  obtain ⟨q, hq, hqa⟩ := (hunique a ha).mpr rfl
  have hfirst := first_group_card P hP hsimple q hq (hcycle 1)
  have hp3 : 3 ^ Nat.card (Vertices 1) ∣
      Nat.card ((PCFGenericTree.Gamma (L := L) P hP 2).map (parent 1)) := by
    rw [PCFGenericTree.Gamma_parent, hfirst]
    norm_num [Nat.card_eq_fintype_card, Vertices, Word, Fintype.card_sigma, Fintype.card_fun]
  have hkernel := card_second_kernel (PCFGenericTree.Gamma (L := L) P hP 2) hp3 (hcycle 2)
    (unique_bottom_triples P hP 0 hsimple b a hncv ha hunique (hcycle 2))
    (odd_second_kernel P hP hsimple b a hncv ha hunique)
  have hprod := card_kernel_mul_parent 1 (PCFGenericTree.Gamma (L := L) P hP 2)
  rw [hkernel, PCFGenericTree.Gamma_parent, hfirst] at hprod
  exact ⟨hfirst, by simpa only [show (216 * 6 : ℕ) = 1296 by decide] using hprod.symm⟩

end
end PCFGenericWitnesses

namespace PCFActualGrowth
open PCFTree PCFTreeKernel
open scoped Classical

noncomputable def card_zero_group (H : Subgroup (Aut 0)) : Nat.card H = 1 := by
  letI : Inhabited H := ⟨1⟩
  letI : Unique H := Unique.mk' H
  simp only [Nat.card_eq_fintype_card, Fintype.card_unique]

noncomputable def full_three_first {H : Subgroup (Aut 1)} (h : Nat.card H = 6) :
    3 ^ Nat.card (Vertices 1) ∣ Nat.card H := by
  rw [h]
  norm_num [Nat.card_eq_fintype_card, Vertices, Word, Fintype.card_sigma, Fintype.card_fun]

noncomputable def full_three_second {H : Subgroup (Aut 2)} (h : Nat.card H = 1296) :
    3 ^ Nat.card (Vertices 2) ∣ Nat.card H := by
  rw [h]
  norm_num [Nat.card_eq_fintype_card, Vertices, Word, Fintype.card_sigma, Fintype.card_fun]

noncomputable def one_growth (H : ∀ n : ℕ, Subgroup (Aut n))
    (hparent : ∀ n, (H (n + 1)).map (parent n) = H n)
    (hfirst : Nat.card (H 1) = 6)
    (hstep : ∀ d, 3 ^ Nat.card (Vertices (d + 1)) ∣ Nat.card (H (d + 1)) →
      108 ^ (3 ^ d) ≤ Nat.card (tupleKernel (d + 1) (H (d + 2))) ∧
        3 ^ Nat.card (Vertices (d + 2)) ∣ Nat.card (H (d + 2)))
    (M : ℕ → ℕ) (hM0 : M 0 = 1) (hM1 : M 1 = 6)
    (hrec : ∀ d, M (d + 2) = M (d + 1) * 108 ^ (3 ^ d)) :
    ∀ n, M n ≤ Nat.card (H n) ∧ 3 ^ Nat.card (Vertices n) ∣ Nat.card (H n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [hM0, card_zero_group]
      constructor
      · exact le_rfl
      · norm_num [Nat.card_eq_fintype_card, Vertices, Fintype.card_sigma]
    | succ n =>
      cases n with
      | zero => exact ⟨by rw [hM1, hfirst], full_three_first hfirst⟩
      | succ d =>
        have hp := ih (d + 1) (by omega)
        obtain ⟨hk, hthree⟩ := hstep d hp.2
        have hprod := card_kernel_mul_parent (d + 1) (H (d + 2))
        rw [hparent] at hprod
        refine ⟨?_, hthree⟩
        rw [hrec]
        calc
          M (d + 1) * 108 ^ (3 ^ d) ≤
              Nat.card (H (d + 1)) * Nat.card (tupleKernel (d + 1) (H (d + 2))) :=
            Nat.mul_le_mul hp.1 hk
          _ = Nat.card (H (d + 2)) := by rw [Nat.mul_comm]; exact hprod

noncomputable def delayed_growth (H : ∀ n : ℕ, Subgroup (Aut n))
    (hparent : ∀ n, (H (n + 1)).map (parent n) = H n)
    (hfirst : Nat.card (H 1) = 6) (hsecond : Nat.card (H 2) = 1296)
    (factor : ℕ → ℕ)
    (hstep : ∀ d, 3 ^ Nat.card (Vertices (d + 2)) ∣ Nat.card (H (d + 2)) →
      factor d ≤ Nat.card (tupleKernel (d + 2) (H (d + 3))) ∧
        3 ^ Nat.card (Vertices (d + 3)) ∣ Nat.card (H (d + 3)))
    (M : ℕ → ℕ) (hM0 : M 0 = 1) (hM1 : M 1 = 6) (hM2 : M 2 = 1296)
    (hrec : ∀ d, M (d + 3) = M (d + 2) * factor d) :
    ∀ n, M n ≤ Nat.card (H n) ∧ 3 ^ Nat.card (Vertices n) ∣ Nat.card (H n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [hM0, card_zero_group]
      constructor
      · exact le_rfl
      · norm_num [Nat.card_eq_fintype_card, Vertices, Fintype.card_sigma]
    | succ n =>
      cases n with
      | zero => exact ⟨by rw [hM1, hfirst], full_three_first hfirst⟩
      | succ n =>
        cases n with
        | zero => exact ⟨by rw [hM2, hsecond], full_three_second hsecond⟩
        | succ d =>
          have hp := ih (d + 2) (by omega)
          obtain ⟨hk, hthree⟩ := hstep d hp.2
          have hprod := card_kernel_mul_parent (d + 2) (H (d + 3))
          rw [hparent] at hprod
          refine ⟨?_, hthree⟩
          rw [hrec]
          calc
            M (d + 2) * factor d ≤
                Nat.card (H (d + 2)) * Nat.card (tupleKernel (d + 2) (H (d + 3))) :=
              Nat.mul_le_mul hp.1 hk
            _ = Nat.card (H (d + 3)) := by rw [Nat.mul_comm]; exact hprod

end PCFActualGrowth

namespace PCFGenericLower
open Polynomial PCFTree PCFRamification PCFCenteredTree PCFGenericWitnesses
open PCFActualGrowth
open scoped Classical

section
variable {R K L : Type*} [Field R] [CharZero R] [Field K] [CharZero K]
variable [Field L] [Algebra R K] [Algebra R L] [Algebra (RatFunc R) L]
variable [IsScalarTower R (RatFunc R) L] [IsAlgClosed K] [IsAlgClosed L]
variable [Normal (RatFunc R) L]

noncomputable def one_lower (P : R[X]) (hP : P.natDegree = 3)
    (hsimple : ∀ x : K, (P.map (algebraMap R K)).derivative.eval x = 0 →
      (P.map (algebraMap R K)).derivative.derivative.eval x ≠ 0)
    (b q r : K) (hq : (P.map (algebraMap R K)).eval q = b)
    (hcrit : (P.map (algebraMap R K)).derivative.eval q = 0)
    (hqcv : CriticalValue (P.map (algebraMap R K)) q)
    (hr : (P.map (algebraMap R K)).eval r = b)
    (hreg : (P.map (algebraMap R K)).derivative.eval r ≠ 0)
    (hcycle : ∀ n, ∃ g ∈ PCFGenericTree.Gamma (L := L) P hP n,
      (atLevel g n le_rfl).IsCycleOn Set.univ)
    (M : ℕ → ℕ) (hM0 : M 0 = 1) (hM1 : M 1 = 6)
    (hrec : ∀ d, M (d + 2) = M (d + 1) * 108 ^ (3 ^ d)) :
    ∀ n, M n ≤ Nat.card (PCFGenericTree.Gamma (L := L) P hP n) ∧
      3 ^ Nat.card (Vertices n) ∣ Nat.card (PCFGenericTree.Gamma (L := L) P hP n) := by
  have hfirst := first_group_card P hP hsimple q hcrit (hcycle 1)
  refine one_growth (fun n => PCFGenericTree.Gamma (L := L) P hP n)
    (PCFGenericTree.Gamma_parent P hP) hfirst ?_ M hM0 hM1 hrec
  intro d hp
  apply PCFActualTripleStep.triple_step d (PCFGenericTree.Gamma P hP (d + 2))
    (by rwa [PCFGenericTree.Gamma_parent]) (hcycle (d + 2))
  exact length_one_triples P hP d hsimple b q r hq hcrit hqcv hr hreg (hcycle (d + 2))

noncomputable def co_lower (P : R[X]) (hP : P.natDegree = 3)
    (hsimple : ∀ x : K, (P.map (algebraMap R K)).derivative.eval x = 0 →
      (P.map (algebraMap R K)).derivative.derivative.eval x ≠ 0)
    (b a : K) (hncv : ¬ CriticalValue (P.map (algebraMap R K)) b)
    (ha : (P.map (algebraMap R K)).eval a = b)
    (hunique : ∀ q, (P.map (algebraMap R K)).eval q = b →
      (CriticalValue (P.map (algebraMap R K)) q ↔ q = a))
    (hcycle : ∀ n, ∃ g ∈ PCFGenericTree.Gamma (L := L) P hP n,
      (atLevel g n le_rfl).IsCycleOn Set.univ)
    (M : ℕ → ℕ) (hM0 : M 0 = 1) (hM1 : M 1 = 6) (hM2 : M 2 = 1296)
    (hrec : ∀ d, M (d + 3) = M (d + 2) * 108 ^ (3 ^ (d + 1))) :
    ∀ n, M n ≤ Nat.card (PCFGenericTree.Gamma (L := L) P hP n) ∧
      3 ^ Nat.card (Vertices n) ∣ Nat.card (PCFGenericTree.Gamma (L := L) P hP n) := by
  obtain ⟨hfirst, hsecond⟩ := second_group_card P hP hsimple b a hncv ha hunique hcycle
  refine delayed_growth (fun n => PCFGenericTree.Gamma (L := L) P hP n)
    (PCFGenericTree.Gamma_parent P hP) hfirst hsecond (fun d => 108 ^ (3 ^ (d + 1)))
    ?_ M hM0 hM1 hM2 hrec
  intro d hp
  apply PCFActualTripleStep.triple_step (d + 1) (PCFGenericTree.Gamma P hP (d + 3))
    (by rwa [PCFGenericTree.Gamma_parent]) (hcycle (d + 3))
  exact unique_bottom_triples P hP (d + 1) hsimple b a hncv ha hunique (hcycle (d + 3))

noncomputable def nine_lower (P : R[X]) (hP : P.natDegree = 3)
    (hsimple : ∀ x : K, (P.map (algebraMap R K)).derivative.eval x = 0 →
      (P.map (algebraMap R K)).derivative.derivative.eval x ≠ 0)
    (c b r a : K) (hb : (P.map (algebraMap R K)).eval b = c)
    (hbcrit : (P.map (algebraMap R K)).derivative.eval b = 0)
    (hbncv : ¬ CriticalValue (P.map (algebraMap R K)) b)
    (hr : (P.map (algebraMap R K)).eval r = c)
    (hrreg : (P.map (algebraMap R K)).derivative.eval r ≠ 0)
    (hrncv : ¬ CriticalValue (P.map (algebraMap R K)) r)
    (hcover : ∀ q, (P.map (algebraMap R K)).eval q = c → q = b ∨ q = r)
    (ha : (P.map (algebraMap R K)).eval a = b)
    (hunique : ∀ q, (P.map (algebraMap R K)).eval q = b →
      (CriticalValue (P.map (algebraMap R K)) q ↔ q = a))
    (hcycle : ∀ n, ∃ g ∈ PCFGenericTree.Gamma (L := L) P hP n,
      (atLevel g n le_rfl).IsCycleOn Set.univ)
    (M : ℕ → ℕ) (hM0 : M 0 = 1) (hM1 : M 1 = 6) (hM2 : M 2 = 1296)
    (hrec : ∀ d, M (d + 3) = M (d + 2) * 5038848 ^ (3 ^ d)) :
    ∀ n, M n ≤ Nat.card (PCFGenericTree.Gamma (L := L) P hP n) ∧
      3 ^ Nat.card (Vertices n) ∣ Nat.card (PCFGenericTree.Gamma (L := L) P hP n) := by
  obtain ⟨hfirst, hsecond⟩ := second_group_card P hP hsimple b a hbncv ha hunique hcycle
  refine delayed_growth (fun n => PCFGenericTree.Gamma (L := L) P hP n)
    (PCFGenericTree.Gamma_parent P hP) hfirst hsecond (fun d => 5038848 ^ (3 ^ d))
    ?_ M hM0 hM1 hM2 hrec
  intro d hp
  apply PCFActualNineStep.nine_step d (PCFGenericTree.Gamma P hP (d + 3))
    (by rwa [PCFGenericTree.Gamma_parent]) (hcycle (d + 3))
  · exact unique_bottom_triples P hP (d + 1) hsimple b a hbncv ha hunique (hcycle (d + 3))
  · exact middle_nines P hP d hsimple c b r a hb hbcrit hbncv hr hrreg hrncv hcover ha hunique
      (hcycle (d + 3))

end
end PCFGenericLower

namespace PCFLocalBranches
open Polynomial

noncomputable def infinityEquation {K : Type*} [Field K] (P : K[X]) : (PowerSeries K)[X] :=
  (P.map PowerSeries.C).scaleRoots PowerSeries.X - 1

noncomputable def infinityEquation_reduction {K : Type*} [Field K] (P : K[X]) (hP : P ≠ 0) :
    (infinityEquation P).map PowerSeries.constantCoeff =
      P.leadingCoeff • (X ^ P.natDegree) - 1 := by
  have hlc : PowerSeries.constantCoeff (P.map PowerSeries.C).leadingCoeff ≠ 0 := by
    simpa using (Polynomial.leadingCoeff_ne_zero.mpr hP)
  rw [infinityEquation, Polynomial.map_sub,
    Polynomial.map_scaleRoots _ _ _ hlc, Polynomial.map_map,
    PowerSeries.constantCoeff_comp_C, Polynomial.map_id,
    PowerSeries.constantCoeff_X, Polynomial.scaleRoots_zero, Polynomial.map_one]

noncomputable def exists_infinity_normalized_branch {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (P : K[X]) (hd : P.natDegree ≠ 0) :
    ∃ β : PowerSeries K, PowerSeries.constantCoeff β ≠ 0 ∧
      ((P.map PowerSeries.C).scaleRoots PowerSeries.X).eval β = 1 := by
  have hP : P ≠ 0 := by intro h; apply hd; simp [h]
  have hlc : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (P.leadingCoeff)⁻¹ (Nat.pos_of_ne_zero hd)
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, zero_pow hd] at ha
    exact hlc (inv_eq_zero.mp ha.symm)
  have hprod : P.leadingCoeff * a ^ P.natDegree = 1 := by rw [ha, mul_inv_cancel₀ hlc]
  let Q := infinityEquation P
  have hred : Q.map PowerSeries.constantCoeff = P.leadingCoeff • X ^ P.natDegree - 1 :=
    infinityEquation_reduction P hP
  have hzero : PowerSeries.constantCoeff (Q.eval (PowerSeries.C a)) = 0 := by
    rw [constantCoeff_eval, PowerSeries.constantCoeff_C, hred]
    simpa [smul_eq_mul] using sub_eq_zero.mpr hprod
  have hderiv : PowerSeries.constantCoeff (Q.derivative.eval (PowerSeries.C a)) ≠ 0 := by
    rw [constantCoeff_eval, PowerSeries.constantCoeff_C, ← Polynomial.derivative_map, hred]
    have hprod' : P.leadingCoeff * ((P.natDegree : K) * a ^ (P.natDegree - 1)) ≠ 0 :=
      mul_ne_zero hlc (mul_ne_zero (Nat.cast_ne_zero.mpr hd) (pow_ne_zero _ ha0))
    simpa only [Polynomial.derivative_sub, Polynomial.derivative_one, sub_zero,
      Polynomial.derivative_smul, Polynomial.derivative_X_pow, Polynomial.eval_smul,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
      smul_eq_mul] using hprod'
  obtain ⟨β, hβ, hQ⟩ := exists_powerSeries_root Q a hzero hderiv
  refine ⟨β, by simpa only [hβ] using ha0, ?_⟩
  exact sub_eq_zero.mp (by simpa only [Q, infinityEquation, Polynomial.eval_sub,
    Polynomial.eval_one] using hQ)

noncomputable def exists_infinity_laurent_root {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (P : K[X]) (hd : P.natDegree ≠ 0) :
    ∃ β : PowerSeries K, PowerSeries.constantCoeff β ≠ 0 ∧
      (P.map (algebraMap K (LaurentSeries K))).eval
        (algebraMap (PowerSeries K) (LaurentSeries K) β /
          algebraMap (PowerSeries K) (LaurentSeries K) PowerSeries.X) =
        1 / (algebraMap (PowerSeries K) (LaurentSeries K) PowerSeries.X) ^ P.natDegree := by
  obtain ⟨β, hβ, hroot⟩ := exists_infinity_normalized_branch P hd
  let U : LaurentSeries K := algebraMap (PowerSeries K) (LaurentSeries K) PowerSeries.X
  let b : LaurentSeries K := algebraMap (PowerSeries K) (LaurentSeries K) β
  let F : (LaurentSeries K)[X] := P.map (algebraMap K (LaurentSeries K))
  have hP : P ≠ 0 := by intro h; apply hd; simp [h]
  have hU : U ≠ 0 := by
    intro h
    apply PowerSeries.X_ne_zero (R := K)
    apply IsFractionRing.injective (PowerSeries K) (LaurentSeries K)
    simpa [U] using h
  have hc : (algebraMap (PowerSeries K) (LaurentSeries K)).comp PowerSeries.C =
      algebraMap K (LaurentSeries K) := by
    apply RingHom.ext
    intro c
    exact (IsScalarTower.algebraMap_apply K (PowerSeries K) (LaurentSeries K) c).symm
  have hleading : algebraMap (PowerSeries K) (LaurentSeries K)
      (P.map PowerSeries.C).leadingCoeff ≠ 0 := by
    rw [Polynomial.leadingCoeff_map]
    change algebraMap (PowerSeries K) (LaurentSeries K)
      (algebraMap K (PowerSeries K) P.leadingCoeff) ≠ 0
    rw [← IsScalarTower.algebraMap_apply K (PowerSeries K) (LaurentSeries K)]
    have hne : algebraMap K (LaurentSeries K) P.leadingCoeff ≠
        algebraMap K (LaurentSeries K) 0 :=
      (algebraMap K (LaurentSeries K)).injective.ne (Polynomial.leadingCoeff_ne_zero.mpr hP)
    simpa only [map_zero] using hne
  have hmap : ((P.map PowerSeries.C).scaleRoots PowerSeries.X).map
      (algebraMap (PowerSeries K) (LaurentSeries K)) = F.scaleRoots U := by
    rw [Polynomial.map_scaleRoots _ _ _ hleading, Polynomial.map_map, hc]
  have hscaled : (F.scaleRoots U).eval b = 1 := by
    rw [← hmap, Polynomial.eval_map_apply, hroot, map_one]
  have hdeg : F.natDegree = P.natDegree := by simp [F]
  have heq : U ^ P.natDegree * F.eval (b / U) = 1 := by
    rw [← hdeg, ← Polynomial.scaleRoots_eval_mul]
    have hm : U * (b / U) = b := by field_simp [hU]
    rw [hm]
    exact hscaled
  refine ⟨β, hβ, ?_⟩
  change F.eval (b / U) = 1 / U ^ P.natDegree
  apply (eq_div_iff (pow_ne_zero _ hU)).mpr
  exact (mul_comm _ _).trans heq

noncomputable def uniformizer {K : Type*} [Field K] : LaurentSeries K :=
  algebraMap (PowerSeries K) (LaurentSeries K) PowerSeries.X

noncomputable def uniformizer_ne_zero {K : Type*} [Field K] : uniformizer (K := K) ≠ 0 := by
  intro h
  apply PowerSeries.X_ne_zero (R := K)
  apply IsFractionRing.injective (PowerSeries K) (LaurentSeries K)
  simpa only [uniformizer, map_zero] using h

noncomputable def infinityParameter {K : Type*} [Field K] (d : ℕ) : LaurentSeries K :=
  (uniformizer (K := K) ^ d)⁻¹

noncomputable def infinityParameter_transcendental {K : Type*} [Field K] (d : ℕ) (hd : d ≠ 0) :
    Transcendental K (infinityParameter (K := K) d) := by
  have hU : Transcendental K (uniformizer (K := K)) := by
    simpa [uniformizer, localParameter] using localParameter_transcendental (0 : K) 1 one_ne_zero
  intro halg
  exact (hU.pow (Nat.pos_of_ne_zero hd)) (IsAlgebraic.inv_iff.mp halg)

noncomputable def rotation_fixes_infinityParameter {K : Type*} [Field K]
    (d : ℕ) (u : Kˣ) (hu : (u : K) ^ d = 1) :
    laurentRotate u (infinityParameter (K := K) d) = infinityParameter d := by
  change laurentRotate u ((uniformizer (K := K) ^ d)⁻¹) = (uniformizer ^ d)⁻¹
  rw [map_inv₀, map_pow]
  rw [show laurentRotate u (uniformizer (K := K)) =
    algebraMap K (LaurentSeries K) u * uniformizer from laurentRotate_X u]
  rw [mul_pow, ← map_pow, hu, map_one, one_mul]

noncomputable def infinityNumerator {K : Type*} [Field K] (β : PowerSeries K) (u : Kˣ) :
    PowerSeries K := PowerSeries.C ((u : K)⁻¹) * PowerSeries.rescale (u : K) β

noncomputable def infinityRoot {K : Type*} [Field K] (β : PowerSeries K) (u : Kˣ) :
    LaurentSeries K :=
  laurentRotate u (algebraMap (PowerSeries K) (LaurentSeries K) β / uniformizer)

noncomputable def infinityRoot_normalized {K : Type*} [Field K] (β : PowerSeries K) (u : Kˣ) :
    infinityRoot β u * uniformizer =
      algebraMap (PowerSeries K) (LaurentSeries K) (infinityNumerator β u) := by
  have hU := uniformizer_ne_zero (K := K)
  have hu0 : algebraMap K (LaurentSeries K) (u : K) ≠ 0 := by
    simpa only [map_zero] using (algebraMap K (LaurentSeries K)).injective.ne u.ne_zero
  have hc : algebraMap (PowerSeries K) (LaurentSeries K) (PowerSeries.C ((u : K)⁻¹)) =
      (algebraMap K (LaurentSeries K) (u : K))⁻¹ := by
    change algebraMap (PowerSeries K) (LaurentSeries K)
      (algebraMap K (PowerSeries K) ((u : K)⁻¹)) = _
    rw [← IsScalarTower.algebraMap_apply K (PowerSeries K) (LaurentSeries K), map_inv₀]
  change laurentRotate u (algebraMap (PowerSeries K) (LaurentSeries K) β /
      algebraMap (PowerSeries K) (LaurentSeries K) PowerSeries.X) *
        algebraMap (PowerSeries K) (LaurentSeries K) PowerSeries.X =
      algebraMap (PowerSeries K) (LaurentSeries K)
        (PowerSeries.C ((u : K)⁻¹) * PowerSeries.rescale (u : K) β)
  rw [map_div₀, laurentRotate_X, laurentRotate_coe, map_mul, hc]
  dsimp only [uniformizer] at hU
  field_simp [hU, hu0] <;> ring

noncomputable def infinityNumerator_constant {K : Type*} [Field K] (β : PowerSeries K) (u : Kˣ) :
    PowerSeries.constantCoeff (infinityNumerator β u) =
      (u : K)⁻¹ * PowerSeries.constantCoeff β := by
  simp only [infinityNumerator, map_mul, PowerSeries.constantCoeff_C,
    constantCoeff_rescale_eq]

noncomputable def injective_infinity_rotations {K : Type*} [Field K]
    (β : PowerSeries K) (hβ : PowerSeries.constantCoeff β ≠ 0)
    (d : ℕ) (u : Kˣ) (hu : IsPrimitiveRoot (u : K) d) :
    Function.Injective (fun i : Fin d => infinityRoot β (u ^ i.val)) := by
  intro i j hij
  have heq := congrArg (fun z : LaurentSeries K => z * uniformizer) hij
  rw [infinityRoot_normalized, infinityRoot_normalized] at heq
  have hnum := (IsFractionRing.injective (PowerSeries K) (LaurentSeries K)) heq
  have hc := congrArg PowerSeries.constantCoeff hnum
  rw [infinityNumerator_constant, infinityNumerator_constant] at hc
  have hinv := mul_right_cancel₀ hβ hc
  apply Fin.ext
  exact hu.pow_inj i.isLt j.isLt (by
    simpa only [inv_inv, Units.val_pow_eq_pow_val] using congrArg (fun x : K => x⁻¹) hinv)

noncomputable def infinityRoot_eval {K : Type*} [Field K]
    (P : K[X]) (β : PowerSeries K) (d : ℕ) (u : Kˣ)
    (hu : (u : K) ^ d = 1)
    (hβ : (P.map (algebraMap K (LaurentSeries K))).eval
      (algebraMap (PowerSeries K) (LaurentSeries K) β / uniformizer) = infinityParameter d) :
    (P.map (algebraMap K (LaurentSeries K))).eval (infinityRoot β u) = infinityParameter d := by
  have hβ' : Polynomial.aeval
      (algebraMap (PowerSeries K) (LaurentSeries K) β / uniformizer) P =
        infinityParameter d := by
    simpa only [Polynomial.aeval_def, Polynomial.eval_map] using hβ
  have h := Polynomial.aeval_algHom_apply (laurentRotate u)
    (algebraMap (PowerSeries K) (LaurentSeries K) β / uniformizer) P
  rw [hβ', rotation_fixes_infinityParameter d u hu] at h
  simpa only [Polynomial.aeval_def, Polynomial.eval_map, infinityRoot] using h

noncomputable def exists_infinity_splitting {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (P : K[X]) (hd : P.natDegree ≠ 0) :
    (P.map (algebraMap K (LaurentSeries K)) - C (infinityParameter P.natDegree)).Splits := by
  classical
  obtain ⟨β, hβ, hroot⟩ := exists_infinity_laurent_root P hd
  have hroot' : (P.map (algebraMap K (LaurentSeries K))).eval
      (algebraMap (PowerSeries K) (LaurentSeries K) β / uniformizer) =
        infinityParameter P.natDegree := by simpa [uniformizer, infinityParameter] using hroot
  let d := P.natDegree
  letI : NeZero d := ⟨hd⟩
  letI : NeZero (d : K) := ⟨Nat.cast_ne_zero.mpr hd⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K d
  let u : Kˣ := (hζ.isUnit hd).unit
  have hu : IsPrimitiveRoot (u : K) d := by simpa only [u, IsUnit.unit_spec] using hζ
  let f := P.map (algebraMap K (LaurentSeries K)) - C (infinityParameter d)
  let roots : Fin d → LaurentSeries K := fun i => infinityRoot β (u ^ i.val)
  have hinj : Function.Injective roots := injective_infinity_rotations β hβ d u hu
  have hdeg : f.natDegree = d := by simp [f, d]
  have hf : f ≠ 0 := by
    intro hf
    apply hd
    change d = 0
    rw [← hdeg, hf]
    rfl
  have hroots (i : Fin d) : f.eval (roots i) = 0 := by
    have hui : (↑(u ^ i.val) : K) ^ d = 1 := by
      change ((u : K) ^ i.val) ^ d = 1
      calc
        _ = ((u : K) ^ d) ^ i.val := by simp only [← pow_mul, Nat.mul_comm]
        _ = 1 := by rw [hu.pow_eq_one, one_pow]
    dsimp only [f, roots]
    rw [Polynomial.eval_sub, Polynomial.eval_C]
    exact sub_eq_zero.mpr (infinityRoot_eval P β d (u ^ i.val) hui hroot')
  let S := Finset.univ.image roots
  have hcard : S.card = d := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hmultiset : f.roots = S.val :=
    Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero
      (by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact hroots i)
      (by rw [hdeg, hcard]) hf
  apply Polynomial.splits_iff_card_roots.mpr
  rw [hmultiset]
  exact hcard.trans hdeg.symm

end PCFLocalBranches

namespace PCFLocalBranches
open Polynomial
open scoped Classical

section
variable {R K : Type*} [Field R] [Field K] [instBase : Algebra R K]
variable [CharZero K] [IsAlgClosed K]
include instBase

local instance infinityOriginalLaurentTower : IsScalarTower R K (LaurentSeries K) :=
  IsScalarTower.of_algebraMap_eq (R := R) (S := K) (A := LaurentSeries K) fun _ => rfl

noncomputable def exists_infinity_full_cycle (P : R[X]) (hd : P.natDegree ≠ 0) :
    let t := infinityParameter (K := K) P.natDegree
    let ht : Transcendental R t :=
      (infinityParameter_transcendental P.natDegree hd).of_tower_top R
    letI : Algebra (RatFunc R) (LaurentSeries K) :=
      (rationalParameterEmbedding t ht).toRingHom.toAlgebra
    ∃ hsplit : ((genericFiber P).map
        (algebraMap (RatFunc R) (LaurentSeries K))).Splits,
      letI : Fact ((genericFiber P).map
          (algebraMap (RatFunc R) (LaurentSeries K))).Splits := ⟨hsplit⟩
      ∃ σ : (genericFiber P).Gal,
        (MulAction.toPerm σ : Equiv.Perm ((genericFiber P).rootSet (LaurentSeries K))).IsCycleOn
          Set.univ := by
  let d := P.natDegree
  let Q := P.map (algebraMap R K)
  have hQd : Q.natDegree = d := by simp [Q, d]
  have hQ : Q.natDegree ≠ 0 := by rw [hQd]; exact hd
  let t := infinityParameter (K := K) d
  have ht : Transcendental R t := (infinityParameter_transcendental d hd).of_tower_top R
  letI : Algebra (RatFunc R) (LaurentSeries K) :=
    (rationalParameterEmbedding t ht).toRingHom.toAlgebra
  let f := genericFiber P
  have hmap : f.map (algebraMap (RatFunc R) (LaurentSeries K)) =
      Q.map (algebraMap K (LaurentSeries K)) - C t := by
    change (genericFiber P).map (rationalParameterEmbedding t ht).toRingHom = _
    rw [genericFiber_map]
    simp only [Q, Polynomial.map_map, IsScalarTower.algebraMap_eq R K (LaurentSeries K)]
  have hsplit : (f.map (algebraMap (RatFunc R) (LaurentSeries K))).Splits := by
    rw [hmap]
    simpa only [hQd] using exists_infinity_splitting Q hQ
  refine ⟨hsplit, ?_⟩
  letI : Fact ((f.map (algebraMap (RatFunc R) (LaurentSeries K))).Splits) := ⟨hsplit⟩
  obtain ⟨β, hβ, hroot⟩ := exists_infinity_laurent_root Q hQ
  have hroot' : (Q.map (algebraMap K (LaurentSeries K))).eval
      (algebraMap (PowerSeries K) (LaurentSeries K) β / uniformizer) = t := by
    simpa only [hQd, one_div, t, infinityParameter, uniformizer] using hroot
  letI : NeZero d := ⟨hd⟩
  letI : NeZero (d : K) := ⟨Nat.cast_ne_zero.mpr hd⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K d
  let u : Kˣ := (hζ.isUnit hd).unit
  have hu : IsPrimitiveRoot (u : K) d := by simpa only [u, IsUnit.unit_spec] using hζ
  let ρ : LaurentSeries K ≃ₐ[RatFunc R] LaurentSeries K :=
    rationalParameterRotation t ht ((laurentRotate u).restrictScalars R)
      (rotation_fixes_infinityParameter d u hu.pow_eq_one)
  let σ := ambientRootGaloisElement f hsplit ρ
  have hdeg : f.natDegree = d := by simp [f, genericFiber, d]
  have hf : f ≠ 0 := by
    intro hf
    apply hd
    change d = 0
    rw [← hdeg, hf]
    rfl
  let x : f.rootSet (LaurentSeries K) :=
    ⟨algebraMap (PowerSeries K) (LaurentSeries K) β / uniformizer, by
      apply (Polynomial.mem_rootSet_of_ne hf).mpr
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      change (f.map (algebraMap (RatFunc R) (LaurentSeries K))).eval _ = 0
      rw [hmap, Polynomial.eval_sub, Polynomial.eval_C, hroot', sub_self]⟩
  have hρ (i : ℕ) (z : LaurentSeries K) : (ρ ^ i) z = laurentRotate (u ^ i) z := by
    induction i with
    | zero =>
      simpa only [pow_zero, AlgEquiv.one_apply] using (laurentRotate_one_apply z).symm
    | succ i ih =>
      rw [pow_succ']
      change ρ ((ρ ^ i) z) = _
      rw [ih]
      change laurentRotate u (laurentRotate (u ^ i) z) = _
      rw [← laurentRotate_mul_apply, ← pow_succ']
  have hinj : Function.Injective (fun i : Fin d => (σ ^ i.val • x : f.rootSet (LaurentSeries K))) := by
    apply injective_restricted_root_orbit f hsplit ρ d x
    have h := injective_infinity_rotations β hβ d u hu
    intro i j hij
    apply h
    simpa only [hρ, infinityRoot, x] using hij
  have hcard : d = Fintype.card (f.rootSet (LaurentSeries K)) := by
    apply Nat.le_antisymm
    · simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hinj
    · have h := Polynomial.ncard_rootSet_le f (LaurentSeries K)
      simpa only [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, hdeg] using h
  refine ⟨σ, ?_⟩
  apply PCFCyclicFibers.cycleOn_univ_of_injective_finite_orbit
    (MulAction.toPerm σ) x d hcard
  intro i j hij
  apply hinj
  have hp (i : Fin d) : ((MulAction.toPerm σ) ^ i.val) x = σ ^ i.val • x := by
    change ((MulAction.toPermHom _ _) σ ^ i.val) x = _
    rw [← map_pow]
    rfl
  simpa only [hp] using hij

end
end PCFLocalBranches

namespace PCFGenericTree
open Polynomial PCFLocalBranches PCFRamification
open scoped Classical

section
variable {R K L : Type*} [Field R] [CharZero R] [Field K] [CharZero K]
variable [Field L] [Algebra R K] [Algebra R L] [Algebra (RatFunc R) L]
variable [IsScalarTower R (RatFunc R) L] [IsAlgClosed K] [IsAlgClosed L]
variable [Normal (RatFunc R) L]

local instance coefficientTower : IsScalarTower R K (LaurentSeries K) :=
  IsScalarTower.of_algebraMap_eq (R := R) (S := K) (A := LaurentSeries K) fun _ => rfl

include K in
noncomputable def exists_actual_infinity_cycle (P : R[X]) (hP : P.natDegree = 3) (n : ℕ) :
    ∃ g ∈ Gamma (L := L) P hP n,
      (PCFTree.atLevel g n le_rfl).IsCycleOn Set.univ := by
  let Q := iteratePolynomial P n
  have hd : Q.natDegree ≠ 0 := by
    simp only [Q, natDegree_iteratePolynomial, hP]
    exact pow_ne_zero _ (by decide : (3 : ℕ) ≠ 0)
  let t := infinityParameter (K := K) Q.natDegree
  have ht : Transcendental R t := (infinityParameter_transcendental Q.natDegree hd).of_tower_top R
  letI : Algebra (RatFunc R) (LaurentSeries K) :=
    (rationalParameterEmbedding t ht).toRingHom.toAlgebra
  obtain ⟨hsplit, σ, hσ⟩ := exists_infinity_full_cycle (K := K) Q hd
  letI : Fact (((genericFiber Q).map (algebraMap (RatFunc R) (LaurentSeries K))).Splits) := ⟨hsplit⟩
  letI : Fact (((genericFiber Q).map (algebraMap (RatFunc R) L)).Splits) := ⟨IsAlgClosed.splits _⟩
  have hcycle : (Polynomial.Gal.galActionHom (genericFiber Q) L σ).IsCycleOn Set.univ :=
    PCFGaloisTransport.full_cycle_transfer (E := LaurentSeries K) (L := L) (genericFiber Q) σ hσ
  exact full_cycle_in_Gamma P hP n σ hcycle

end
end PCFGenericTree

namespace PCFRootTree
open PCFTree
open scoped Classical

noncomputable def valueAt {α : Type*} (f : α → α) (t : α)
    (E : ∀ d : ℕ, ∀ y : Roots f t d, {x : α // f x = y.val} ≃ Fin 3)
    (d : ℕ) (v : Word d) : α := ((labels f t E d).symm v).val

noncomputable def inverse_labels_parent {α : Type*} (f : α → α) (t : α)
    (E : ∀ d : ℕ, ∀ y : Roots f t d, {x : α // f x = y.val} ≃ Fin 3)
    (d : ℕ) (w : Word (d + 1)) :
    parent f t d ((labels f t E (d + 1)).symm w) =
      (labels f t E d).symm (Fin.init w) := by
  apply (labels f t E d).injective
  rw [← labels_parent, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

noncomputable def valueAt_snoc {α : Type*} (f : α → α) (t : α)
    (E : ∀ d : ℕ, ∀ y : Roots f t d, {x : α // f x = y.val} ≃ Fin 3)
    (d : ℕ) (v : Word d) (i : Fin 3) :
    valueAt f t E (d + 1) (Fin.snoc v i) =
      ((E d ((labels f t E d).symm v)).symm i).val := by
  simp [valueAt, labels, appendEquiv, rootChildrenEquiv] <;> rfl

noncomputable def valueAt_parent_eval {α : Type*} (f : α → α) (t : α)
    (E : ∀ d : ℕ, ∀ y : Roots f t d, {x : α // f x = y.val} ≃ Fin 3)
    (d : ℕ) (v : Word d) (i : Fin 3) :
    f (valueAt f t E (d + 1) (Fin.snoc v i)) = valueAt f t E d v := by
  rw [valueAt_snoc]
  exact ((E d ((labels f t E d).symm v)).symm i).property

noncomputable def childValue_injective {α : Type*} (f : α → α) (t : α)
    (E : ∀ d : ℕ, ∀ y : Roots f t d, {x : α // f x = y.val} ≃ Fin 3)
    (d : ℕ) (v : Word d) : Function.Injective (fun i : Fin 3 => valueAt f t E (d + 1) (Fin.snoc v i)) := by
  intro i j hij
  have hroot : (labels f t E (d + 1)).symm (Fin.snoc v i) =
      (labels f t E (d + 1)).symm (Fin.snoc v j) := Subtype.ext hij
  have hword := (labels f t E (d + 1)).symm.injective hroot
  simpa only [Fin.snoc_last] using congrArg (fun w : Word (d + 1) => w (Fin.last d)) hword

noncomputable def betweenLabels {α : Type*} (f : α → α) (t : α)
    (E F : ∀ d : ℕ, ∀ y : Roots f t d, {x : α // f x = y.val} ≃ Fin 3)
    (n : ℕ) : PCFTree.Aut n :=
  ⟨fun d => (labels f t E d.val).symm.trans (labels f t F d.val), by
    intro d w
    change Fin.init (labels f t F (d.val + 1) ((labels f t E (d.val + 1)).symm w)) =
      labels f t F d.val ((labels f t E d.val).symm (Fin.init w))
    rw [labels_parent, inverse_labels_parent]⟩

noncomputable def valueAt_betweenLabels {α : Type*} (f : α → α) (t : α)
    (E F : ∀ d : ℕ, ∀ y : Roots f t d, {x : α // f x = y.val} ≃ Fin 3)
    (n d : ℕ) (hd : d ≤ n) (v : Word d) :
    valueAt f t E d v = valueAt f t F d (atLevel (betweenLabels f t E F n) d hd v) := by
  simp only [valueAt, atLevel, betweenLabels, Equiv.trans_apply, Equiv.symm_apply_apply]

section Action
variable {α G : Type*} [Group G] (f : α → α) (t : α)
variable (ρ : G →* Equiv.Perm α)
variable (hcomm : ∀ g x, f (ρ g x) = ρ g (f x)) (hfix : ∀ g, ρ g t = t)
variable (E : ∀ d : ℕ, ∀ y : Roots f t d, {x : α // f x = y.val} ≃ Fin 3)

noncomputable def valueAt_wordAction (g : G) (d : ℕ) (v : Word d) :
    valueAt f t E d (wordAction f t ρ hcomm hfix E g d v) = ρ g (valueAt f t E d v) := by
  simp only [valueAt, wordAction, Equiv.trans_apply, Equiv.symm_apply_apply] <;> rfl

noncomputable def valueAt_actionHom (n : ℕ) (g : G) (d : ℕ) (hd : d ≤ n) (v : Word d) :
    valueAt f t E d (atLevel (actionHom f t ρ hcomm hfix E n g) d hd v) =
      ρ g (valueAt f t E d v) := valueAt_wordAction f t ρ hcomm hfix E g d v

end Action
end PCFRootTree

namespace PCFVandermonde

def value {K : Type*} [CommRing K] (v : Fin 3 → K) : K :=
  Matrix.det (Matrix.vandermonde v)

noncomputable def value_formula {K : Type*} [CommRing K] (v : Fin 3 → K) :
    value v = (v 1 - v 0) * (v 2 - v 0) * (v 2 - v 1) := by
  simp only [value, Matrix.det_fin_three, Matrix.vandermonde_apply]
  norm_num
  ring

noncomputable def value_reindex {K : Type*} [CommRing K] (v : Fin 3 → K)
    (p : Equiv.Perm (Fin 3)) :
    value (v ∘ p) = Equiv.Perm.sign p * value v := by
  change ((Matrix.vandermonde v).submatrix p id).det = _
  exact Matrix.det_permute p (Matrix.vandermonde v)

noncomputable def value_ne_zero {K : Type*} [CommRing K] [IsDomain K]
    (v : Fin 3 → K) (hv : Function.Injective v) : value v ≠ 0 :=
  Matrix.det_vandermonde_ne_zero_iff.mpr hv

def normalized {K : Type*} [Field K] (a z : K) (v : Fin 3 → K) : K :=
  a / (3 * z) * value v

noncomputable def normalized_reindex {K : Type*} [Field K] (a z : K)
    (v : Fin 3 → K) (p : Equiv.Perm (Fin 3)) :
    normalized a z (v ∘ p) = Equiv.Perm.sign p * normalized a z v := by
  rw [normalized, value_reindex, normalized]
  ring

noncomputable def normalized_square_algebra {K : Type*} [Field K] [CharZero K]
    (a z V q : K) (ha : a ≠ 0) (hz : z ^ 2 = -3)
    (hd : a ^ 4 * V ^ 2 = -27 * a ^ 2 * q) : (a / (3 * z) * V) ^ 2 = q := by
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; norm_num at hz
  have h : a ^ 2 * V ^ 2 = -27 * q := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    calc
      a ^ 2 * (a ^ 2 * V ^ 2) = a ^ 4 * V ^ 2 := by ring
      _ = -27 * a ^ 2 * q := hd
      _ = a ^ 2 * (-27 * q) := by ring
  field_simp [hz0]
  linear_combination h - 9 * q * hz

noncomputable def normalized_square {K : Type*} [Field K] [CharZero K]
    (P : Cubic K) (z q : K) (v : Fin 3 → K)
    (ha : P.a ≠ 0) (hz : z ^ 2 = -3)
    (hroots : P.roots = {v 0, v 1, v 2})
    (hdiscr : P.discr = -27 * P.a ^ 2 * q) :
    normalized P.a z v ^ 2 = q := by
  apply normalized_square_algebra P.a z (value v) q ha hz
  have h := Cubic.discr_eq_prod_three_roots (φ := RingHom.id K) ha
    (by
      have hid : Cubic.map (RingHom.id K) P = P := by cases P; rfl
      simpa only [hid] using hroots)
  rw [hdiscr] at h
  simp only [RingHom.id_apply] at h
  simpa only [RingHom.id_apply, value_formula] using
    (show P.a ^ 4 * ((v 1 - v 0) * (v 2 - v 0) * (v 2 - v 1)) ^ 2 =
      -27 * P.a ^ 2 * q by linear_combination -h)

end PCFVandermonde

namespace PCFAffine
open Polynomial

noncomputable def affineEquiv {K : Type*} [Field K] (a b : K) (ha : a ≠ 0) : K ≃ K where
  toFun x := a * x + b
  invFun y := (y - b) / a
  left_inv x := by field_simp [ha]; ring
  right_inv y := by field_simp [ha] <;> ring

noncomputable def conjugate {K : Type*} [Field K] (P : K[X]) (a b : K) : K[X] :=
  C a⁻¹ * (P.comp (C a * X + C b) - C b)

noncomputable def conjugate_eval {K : Type*} [Field K] (P : K[X]) (a b : K) (ha : a ≠ 0) (x : K) :
    affineEquiv a b ha ((conjugate P a b).eval x) = P.eval (affineEquiv a b ha x) := by
  change a * (conjugate P a b).eval x + b = P.eval (a * x + b)
  simp only [conjugate, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X]
  field_simp [ha] <;> ring

end PCFAffine

namespace PCFAbsoluteRootImage
open Polynomial

noncomputable def card_absolute_root_image {F L : Type*} [Field F] [Field L]
    [Algebra F L] [Normal F L] (P : F[X])
    [Fact ((P.map (algebraMap F L)).Splits)] :
    Nat.card (((Polynomial.Gal.galActionHom P L).comp
      (Polynomial.Gal.restrict P L)).range) = Nat.card P.Gal := by
  rw [MonoidHom.range_comp,
    MonoidHom.range_eq_top.mpr (Polynomial.Gal.restrict_surjective P L),
    ← MonoidHom.range_eq_map]
  exact (Nat.card_congr
    (MonoidHom.ofInjective (Polynomial.Gal.galActionHom_injective P L)).toEquiv).symm

end PCFAbsoluteRootImage

namespace PCFCubicAlgebra
open Polynomial

abbrev Quad (K : Type*) := K × K

def evalQuad {K : Type*} [Field K] (q : Quad K) (t : K) : K := t ^ 2 + q.1 * t + q.2

def evalCubic {K : Type*} [Field K] (P : Cubic K) (t : K) : K :=
  P.a * t ^ 3 + P.b * t ^ 2 + P.c * t + P.d

def derivativeCubic {K : Type*} [Field K] (P : Cubic K) (t : K) : K :=
  3 * P.a * t ^ 2 + 2 * P.b * t + P.c

noncomputable def eval_toPoly {K : Type*} [Field K] (P : Cubic K) (t : K) :
    P.toPoly.eval t = evalCubic P t := by
  simp [Cubic.toPoly, evalCubic]

noncomputable def eval_derivative_toPoly {K : Type*} [Field K] (P : Cubic K) (t : K) :
    P.toPoly.derivative.eval t = derivativeCubic P t := by
  simp [Cubic.toPoly, derivativeCubic]
  ring

noncomputable def linear_ne_zero_of_square {K : Type*} [Field K] (u d a b : K)
    (hu : u ^ 2 = d) (hab : a ^ 2 * d ≠ b ^ 2) : a * u + b ≠ 0 := by
  intro h
  have hlin : a * u = -b := eq_neg_iff_add_eq_zero.mpr h
  have hs := congrArg (fun x : K => x ^ 2) hlin
  exact hab (by simpa only [mul_pow, hu, neg_sq] using hs)

def normFromSymmetrics {K : Type*} [Field K] (s₁ s₂ s₃ : K) (q : Quad K) : K :=
  s₃ ^ 2 + q.1 * s₃ * s₂ + q.2 * (s₂ ^ 2 - 2 * s₁ * s₃) +
    q.1 ^ 2 * s₃ * s₁ + q.1 * q.2 * (s₁ * s₂ - 3 * s₃) +
    q.2 ^ 2 * (s₁ ^ 2 - 2 * s₂) + q.1 ^ 3 * s₃ +
    q.1 ^ 2 * q.2 * s₂ + q.1 * q.2 ^ 2 * s₁ + q.2 ^ 3

noncomputable def quadratic_product_symmetric {K : Type*} [Field K] (q : Quad K) (x y z : K) :
    evalQuad q x * evalQuad q y * evalQuad q z =
      normFromSymmetrics (x + y + z) (x * y + x * z + y * z) (x * y * z) q := by
  simp only [evalQuad, normFromSymmetrics]
  ring

def cubicNorm {K : Type*} [Field K] (P : Cubic K) (q : Quad K) (t : K) : K :=
  normFromSymmetrics (-P.b / P.a) (P.c / P.a) ((t - P.d) / P.a) q

noncomputable def quadratic_product_eq_cubicNorm {K : Type*} [Field K]
    (P : Cubic K) (q : Quad K) (t x y z : K)
    (h₁ : x + y + z = -P.b / P.a) (h₂ : x * y + x * z + y * z = P.c / P.a)
    (h₃ : x * y * z = (t - P.d) / P.a) :
    evalQuad q x * evalQuad q y * evalQuad q z = cubicNorm P q t := by
  rw [quadratic_product_symmetric, h₁, h₂, h₃]
  rfl

def modelCubic {K : Type*} [Field K] : Fin 9 → Cubic K :=
  (fun i => match i.val with
  | 0 => ⟨-2, 3, 0, 0⟩
  | 1 => ⟨-1, 3 / 2, 0, 1⟩
  | 2 => ⟨2, -3, 0, 1⟩
  | 3 => ⟨1, -3 / 2, 0, 0⟩
  | 4 => ⟨2, -3, 0, 1 / 2⟩
  | 5 => ⟨-1 / 28, 0, -3 / 4, 7 / 2⟩
  | 6 => ⟨-1, 3 / 2, 0, -1⟩
  | 7 => ⟨-1 / 4, 0, 3 / 2, 2⟩
  | _ => ⟨-2, 3, 0, 1 / 2⟩)

def modelQ₀ {K : Type*} [Field K] : Fin 9 → Quad K :=
  (fun i => match i.val with
  | 0 => (-1, 0)
  | 1 => (-5 / 2, 3 / 2)
  | 2 => (-1, 0)
  | 3 => (1 / 2, 0)
  | 4 => (0, -1 / 4)
  | 5 => (-7, 14)
  | 6 => (3 / 2, 1 / 2)
  | 7 => (-4, 2)
  | _ => (-2, 3 / 4))

def modelQ₁ {K : Type*} [Field K] : Fin 9 → Quad K :=
  (fun i => match i.val with
  | 0 => (-1, 0)
  | 1 => (-5 / 2, 3 / 2)
  | 2 => (-1, 0)
  | 3 => (1 / 2, 0)
  | 4 => (1 / 2, 0)
  | 5 => (0, 7)
  | 6 => (-1, -3 / 4)
  | 7 => (0, -8)
  | _ => (-3 / 2, 1 / 2))

def modelQ₂ {K : Type*} [Field K] : Fin 9 → Quad K :=
  (fun i => match i.val with
  | 0 => (-1, 0)
  | 1 => (-5 / 2, 3 / 2)
  | 2 => (-1, 0)
  | 3 => (1 / 2, 0)
  | 4 => (0, -1 / 4)
  | 5 => (-7, 14)
  | 6 => (3 / 2, 1 / 2)
  | 7 => (-4, 2)
  | _ => (-5 / 2, 3 / 2))

noncomputable def model_leading_nonzero {K : Type*} [Field K] [CharZero K] (i : Fin 9) :
    (modelCubic (K := K) i).a ≠ 0 := by
  fin_cases i <;> norm_num [modelCubic]

noncomputable def model_discriminant {K : Type*} [Field K] [CharZero K] (i : Fin 9) (t : K) :
    let P := modelCubic (K := K) i
    Cubic.discr ⟨P.a, P.b, P.c, P.d - t⟩ = -27 * P.a ^ 2 * evalQuad (modelQ₀ i) t := by
  fin_cases i <;> norm_num [modelCubic, modelQ₀, Cubic.discr, evalQuad] <;> ring

noncomputable def model_norm₀ {K : Type*} [Field K] [CharZero K] (i : Fin 9) (t : K) :
    cubicNorm (modelCubic i) (modelQ₀ i) t = evalQuad (modelQ₁ i) t / (modelCubic i).a ^ 2 := by
  fin_cases i <;> norm_num [cubicNorm, normFromSymmetrics, modelCubic, modelQ₀, modelQ₁, evalQuad] <;> ring

noncomputable def model_norm₁ {K : Type*} [Field K] [CharZero K] (i : Fin 9) (t : K) :
    cubicNorm (modelCubic i) (modelQ₁ i) t = evalQuad (modelQ₂ i) t / (modelCubic i).a ^ 2 := by
  fin_cases i <;> norm_num [cubicNorm, normFromSymmetrics, modelCubic, modelQ₁, modelQ₂, evalQuad] <;> ring

noncomputable def model_cocritical_rational {K : Type*} [Field K] [CharZero K] (y : K) :
    evalQuad (modelQ₀ 6) (evalCubic (modelCubic 6) y) =
      (derivativeCubic (modelCubic 6) y / 3) ^ 2 * evalQuad (modelQ₁ 6) y := by
  norm_num [modelCubic, modelQ₀, modelQ₁, evalCubic, derivativeCubic, evalQuad]
  ring

noncomputable def model_cocritical_quadratic {K : Type*} [Field K] [CharZero K] (y : K) :
    evalQuad (modelQ₀ 7) (evalCubic (modelCubic 7) y) =
      (derivativeCubic (modelCubic 7) y / 3) ^ 2 * evalQuad (modelQ₁ 7) y := by
  norm_num [modelCubic, modelQ₀, modelQ₁, evalCubic, derivativeCubic, evalQuad]
  ring

noncomputable def model_lengthThree_square {K : Type*} [Field K] [CharZero K] (t : K) :
    evalQuad (modelQ₀ 8) t * evalQuad (modelQ₁ 8) t * evalQuad (modelQ₂ 8) t =
      ((t - 1 / 2) * (t - 1) * (t - 3 / 2)) ^ 2 := by
  norm_num [modelQ₀, modelQ₁, modelQ₂, evalQuad]
  ring

end PCFCubicAlgebra

namespace PCFIntrinsicOrientations
open Polynomial PCFVandermonde

noncomputable def permOfBit (b : ZMod 2) : Equiv.Perm (Fin 3) :=
  if b = 0 then 1 else Equiv.swap 0 1

def fieldBit {L : Type*} [Field L] (b : ZMod 2) : L := if b = 0 then 1 else -1

noncomputable def fieldBit_mul {L : Type*} [Field L] (b c : ZMod 2) :
    fieldBit (L := L) (b + c) = fieldBit b * fieldBit c := by
  have h : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  rcases h b with rfl | rfl <;> rcases h c with rfl | rfl
  all_goals simp [fieldBit, show (1 : ZMod 2) + 1 = 0 by decide,
    show (1 : ZMod 2) ≠ 0 by decide,
    show (2 : ZMod 2) = 0 by decide]

noncomputable def fieldBit_square {L : Type*} [Field L] (b : ZMod 2) :
    fieldBit (L := L) b * fieldBit b = 1 := by
  by_cases hb : b = 0 <;> simp [fieldBit, hb]

noncomputable def fieldBit_sum {I L : Type*} [Field L] (S : Finset I) (b : I → ZMod 2) :
    fieldBit (L := L) (∑ i ∈ S, b i) = ∏ i ∈ S, fieldBit (L := L) (b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [fieldBit]
  | @insert i S hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, fieldBit_mul, ih]

noncomputable def fieldBit_inv {L : Type*} [Field L] (b : ZMod 2) :
    (fieldBit (L := L) b)⁻¹ = fieldBit b := by
  by_cases hb : b = 0 <;> simp [fieldBit, hb]

noncomputable def intUnitCast (L : Type*) [Field L] : ℤˣ →* L where
  toFun u := ((u : ℤ) : L)
  map_one' := by simp only [Units.val_one, Int.cast_one]
  map_mul' u v := by simp only [Units.val_mul, Int.cast_mul]

noncomputable def intUnitCast_injective {L : Type*} [Field L] [CharZero L] :
    Function.Injective (intUnitCast L) := by
  intro u v huv
  apply Units.ext
  exact Int.cast_injective huv

noncomputable def unit_eq_one_of_covariance {L : Type*} [Field L] [CharZero L]
    (u : ℤˣ) (r : L) (hr : r ≠ 0) (h : intUnitCast L u * r = r) : u = 1 := by
  apply intUnitCast_injective (L := L)
  rw [map_one]
  exact mul_right_cancel₀ hr (h.trans (one_mul r).symm)

noncomputable def sign_permOfBit {L : Type*} [Field L] (b : ZMod 2) :
    (Equiv.Perm.sign (permOfBit b) : L) = fieldBit b := by
  have h : ∀ b : ZMod 2, Equiv.Perm.sign (permOfBit b) =
      if b = 0 then (1 : ℤˣ) else -1 := by decide
  rw [h]
  by_cases hb : b = 0 <;> simp [fieldBit, hb]

noncomputable def reorder {X : Type*} (E : X ≃ Fin 3) (b : ZMod 2) : X ≃ Fin 3 :=
  E.trans (permOfBit b)

noncomputable def reorder_normalized {X L : Type*} [Field L] (E : X ≃ Fin 3)
    (val : X → L) (a z : L) (b : ZMod 2) :
    normalized a z (fun i => val ((reorder E b).symm i)) =
      fieldBit b * normalized a z (fun i => val (E.symm i)) := by
  have hpoint : (fun i => val ((reorder E b).symm i)) =
      (fun i => val (E.symm i)) ∘ ((permOfBit b)⁻¹ : Equiv.Perm (Fin 3)) := rfl
  rw [hpoint, normalized_reindex, map_inv]
  have hself : ∀ p : Equiv.Perm (Fin 3), Equiv.Perm.sign p⁻¹ = Equiv.Perm.sign p := by decide
  have hinv : (Equiv.Perm.sign (permOfBit b))⁻¹ =
      Equiv.Perm.sign (permOfBit b) := by
    rw [← map_inv]
    exact hself _
  rw [hinv, sign_permOfBit]

noncomputable def choose_square_bit {L : Type*} [Field L] [CharZero L]
    (x r : L) (hsq : x ^ 2 = r ^ 2) :
    ∃ b : ZMod 2, x = fieldBit b * r := by
  rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hsq with h | h
  · exact ⟨0, by simpa [fieldBit] using h⟩
  · refine ⟨1, ?_⟩
    simpa [fieldBit, show (1 : ZMod 2) ≠ 0 by decide] using h

noncomputable def square_correction {L : Type*} [Field L] (x r : L) (b : ZMod 2)
    (hx : x = fieldBit b * r) : fieldBit b * x = r := by
  rw [hx, ← mul_assoc, fieldBit_square, one_mul]

noncomputable def normalized_map {K L : Type*} [Field K] [Field L] [Algebra K L]
    (a z : K) (σ : L ≃ₐ[K] L) (x : Fin 3 → L) :
    σ (normalized (algebraMap K L a) (algebraMap K L z) x) =
      normalized (algebraMap K L a) (algebraMap K L z) (σ ∘ x) := by
  simp only [normalized, map_mul, map_div₀, map_ofNat, AlgEquiv.commutes]
  rw [value_formula, value_formula]
  simp only [Function.comp_apply, map_mul, map_sub]

end PCFIntrinsicOrientations

namespace PCFRootVandermonde
open Polynomial PCFTree PCFRootTree PCFIntrinsicOrientations PCFVandermonde
open scoped Classical

section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

abbrev Orders (P : K[X]) (t : K) :=
  ∀ d : ℕ, ∀ y : Roots (P.map (algebraMap K L)).eval (algebraMap K L t) d,
    {x : L // (P.map (algebraMap K L)).eval x = y.val} ≃ Fin 3

def scalarAction : (L ≃ₐ[K] L) →* Equiv.Perm L where
  toFun σ := σ.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

noncomputable def eval_commutes (P : K[X]) (σ : L ≃ₐ[K] L) (x : L) :
    (P.map (algebraMap K L)).eval (scalarAction σ x) =
      scalarAction σ ((P.map (algebraMap K L)).eval x) := by
  change (P.map (algebraMap K L)).eval (σ x) = σ ((P.map (algebraMap K L)).eval x)
  simpa only [Polynomial.aeval_def, Polynomial.eval_map, AlgHom.toRingHom_eq_coe,
    AlgHom.coe_toRingHom, AlgEquiv.toAlgHom_eq_coe, AlgEquiv.coe_toAlgHom] using
      Polynomial.aeval_algHom_apply σ.toAlgHom x P

noncomputable def fixed_parameter (t : K) (σ : L ≃ₐ[K] L) :
    scalarAction σ (algebraMap K L t) = algebraMap K L t := σ.commutes t

noncomputable def treeAction (P : K[X]) (t : K) (E : Orders (L := L) P t) (n : ℕ) :
    (L ≃ₐ[K] L) →* Aut n := PCFRootTree.actionHom
      (P.map (algebraMap K L)).eval (algebraMap K L t) scalarAction
      (eval_commutes P) (fixed_parameter t) E n

noncomputable def delta (P : K[X]) (t a z : K) (E : Orders (L := L) P t)
    (d : ℕ) (v : Word d) : L :=
  normalized (algebraMap K L a) (algebraMap K L z)
    (fun i => valueAt (P.map (algebraMap K L)).eval (algebraMap K L t) E (d + 1) (Fin.snoc v i))

noncomputable def map_delta (P : K[X]) (t a z : K) (E : Orders (L := L) P t)
    (n : ℕ) (σ : L ≃ₐ[K] L) (d : Fin n) (v : Word d.val) :
    σ (delta P t a z E d.val v) =
      intUnitCast L (Equiv.Perm.sign (localPerm (treeAction P t E n σ)
        (Nat.succ_le_of_lt d.isLt) v)) *
          delta P t a z E d.val (atLevel (treeAction P t E n σ) d.val (by omega) v) := by
  let g := treeAction P t E n σ
  let f := (P.map (algebraMap K L)).eval
  let p := algebraMap K L t
  have hv (i : Fin 3) : σ (valueAt f p E (d.val + 1) (Fin.snoc v i)) =
      valueAt f p E (d.val + 1)
        (Fin.snoc (atLevel g d.val (by omega) v) (localPerm g (Nat.succ_le_of_lt d.isLt) v i)) := by
    have h := (valueAt_actionHom f p scalarAction (eval_commutes P) (fixed_parameter t)
      E n σ (d.val + 1) (Nat.succ_le_of_lt d.isLt) (Fin.snoc v i)).symm
    rw [action_on_snoc] at h
    exact h
  have hpoint : σ ∘ (fun i => valueAt f p E (d.val + 1) (Fin.snoc v i)) =
      (fun i => valueAt f p E (d.val + 1) (Fin.snoc (atLevel g d.val (by omega) v) i)) ∘
        localPerm g (Nat.succ_le_of_lt d.isLt) v := funext hv
  unfold delta
  rw [normalized_map, hpoint, normalized_reindex] <;> rfl

noncomputable def delta_ne_zero [CharZero L] (P : K[X]) (t a z : K) (E : Orders (L := L) P t)
    (ha : a ≠ 0) (hz : z ≠ 0) (d : ℕ) (v : Word d) : delta P t a z E d v ≠ 0 := by
  have haL : algebraMap K L a ≠ 0 := by simpa only [map_zero] using (algebraMap K L).injective.ne ha
  have hzL : algebraMap K L z ≠ 0 := by simpa only [map_zero] using (algebraMap K L).injective.ne hz
  apply mul_ne_zero
    (div_ne_zero haL (mul_ne_zero (by norm_num : (3 : L) ≠ 0) hzL))
  exact value_ne_zero _ (childValue_injective _ _ E d v)

noncomputable def orientedOrders (P : K[X]) (t : K) (E : Orders (L := L) P t)
    (ε : ∀ d : ℕ, Word d → ZMod 2) : Orders (L := L) P t := fun d y =>
  reorder (E d y) (ε d (labels (P.map (algebraMap K L)).eval (algebraMap K L t) E d y))

noncomputable def delta_oriented (P : K[X]) (t a z : K) (E : Orders (L := L) P t)
    (ε : ∀ d : ℕ, Word d → ZMod 2) (d : ℕ) (v : Word d) :
    let F := orientedOrders P t E ε
    let y := (labels (P.map (algebraMap K L)).eval (algebraMap K L t) F d).symm v
    let w := labels (P.map (algebraMap K L)).eval (algebraMap K L t) E d y
    delta P t a z F d v = fieldBit (ε d w) * delta P t a z E d w := by
  let f := (P.map (algebraMap K L)).eval
  let p := algebraMap K L t
  let F := orientedOrders P t E ε
  let y := (labels f p F d).symm v
  let w := labels f p E d y
  have hnew : (fun i => valueAt f p F (d + 1) (Fin.snoc v i)) =
      fun i => ((reorder (E d y) (ε d w)).symm i).val := by
    funext i
    exact valueAt_snoc f p F d v i
  have hold : (fun i => valueAt f p E (d + 1) (Fin.snoc w i)) =
      fun i => ((E d y).symm i).val := by
    funext i
    rw [valueAt_snoc]
    change ((E d ((labels f p E d).symm (labels f p E d y))).symm i).val = _
    rw [Equiv.symm_apply_apply]
  change normalized (algebraMap K L a) (algebraMap K L z)
      (fun i => valueAt f p F (d + 1) (Fin.snoc v i)) =
    fieldBit (ε d w) * normalized (algebraMap K L a) (algebraMap K L z)
      (fun i => valueAt f p E (d + 1) (Fin.snoc w i))
  rw [hnew, hold]
  exact reorder_normalized (E d y) Subtype.val (algebraMap K L a) (algebraMap K L z) (ε d w)

end
end PCFRootVandermonde

namespace PCFModelData
open OMA.S_arxiv_2502_16202 (ModelClass)

def classOf (i : Fin 9) : ModelClass :=
  match i.val with
  | 0 => .lengthOne
  | 1 => .lengthOne
  | 2 => .lengthOne
  | 3 => .lengthOne
  | 4 => .lengthTwo
  | 5 => .lengthTwo
  | 6 => .coCritical
  | 7 => .coCritical
  | _ => .lengthThree

end PCFModelData

namespace PCFModelPostData
open Polynomial PCFCubicAlgebra
open scoped Classical

noncomputable def modelCubic_map {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (φ : K →+* L) (i : Fin 9) : Cubic.map φ (modelCubic (K := K) i) = modelCubic (K := L) i := by
  fin_cases i <;> apply Cubic.ext <;> simp [Cubic.map, modelCubic, map_ofNat]

noncomputable def modelPoly_map {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    (φ : K →+* L) (i : Fin 9) :
    (modelCubic (K := K) i).toPoly.map φ = (modelCubic (K := L) i).toPoly := by
  rw [← Cubic.map_toPoly, modelCubic_map]

end PCFModelPostData

namespace PCFModelSignProducts
open OMA.S_arxiv_2502_16202
open scoped Classical BigOperators

noncomputable def depthSign {n d : ℕ} (σ : ChildPermutations n) (v : Word d)
    (j : ℕ) (h : d + j < n) : ℤˣ :=
  ∏ w : Word j, Equiv.Perm.sign (σ (d + j) h (Fin.append v w))

noncomputable def sectionSign_zero {n d : ℕ} (σ : ChildPermutations n) (v : Word d)
    (h : d + 0 ≤ n) : sectionSign σ v 0 h = 1 := by simp [sectionSign]

noncomputable def sectionSign_succ {n d : ℕ} (σ : ChildPermutations n) (v : Word d)
    (j : ℕ) (h : d + (j + 1) ≤ n) :
    sectionSign σ v (j + 1) h =
      sectionSign σ v j (by omega) * depthSign σ v j (by omega) := by
  unfold sectionSign
  rw [Fin.prod_univ_castSucc]
  rfl

noncomputable def sectionSign_one {n d : ℕ} (σ : ChildPermutations n) (v : Word d)
    (h : d + 1 ≤ n) : sectionSign σ v 1 h = depthSign σ v 0 (by omega) := by
  rw [sectionSign_succ, sectionSign_zero, one_mul]

noncomputable def sectionSign_two {n d : ℕ} (σ : ChildPermutations n) (v : Word d)
    (h : d + 2 ≤ n) : sectionSign σ v 2 h =
      depthSign σ v 0 (by omega) * depthSign σ v 1 (by omega) := by
  rw [sectionSign_succ, sectionSign_one]

noncomputable def sectionSign_three {n d : ℕ} (σ : ChildPermutations n) (v : Word d)
    (h : d + 3 ≤ n) : sectionSign σ v 3 h =
      depthSign σ v 0 (by omega) * depthSign σ v 1 (by omega) *
        depthSign σ v 2 (by omega) := by
  rw [sectionSign_succ, sectionSign_two]

noncomputable def unit_square (u : ℤˣ) : u * u = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> decide

noncomputable def twice_first (b c : ℤˣ) : b * (b * c) = c := by
  rw [← mul_assoc, unit_square, one_mul]

noncomputable def lengthTwo_product (b c g : ℤˣ) : b * (b * c) * (b * c * g) = b * g := by
  calc
    b * (b * c) * (b * c * g) = (b * g) * (b * b) * (c * c) := by ac_rfl
    _ = b * g := by rw [unit_square, unit_square, mul_one, mul_one]

noncomputable def lengthTwo_product_short (b c g : ℤˣ) : c * (b * c * g) = b * g := by
  calc
    c * (b * c * g) = (b * g) * (c * c) := by ac_rfl
    _ = b * g := by rw [unit_square, mul_one]

def NormalizedSigns (c : ModelClass) {n : ℕ} (σ : ChildPermutations n) : Prop :=
  match c with
  | .lengthOne =>
      ∀ d : ℕ, ∀ h : d + 2 ≤ n, ∀ v : Word d,
        depthSign σ v 0 (by omega) * depthSign σ v 1 (by omega) = 1
  | .lengthTwo =>
      ∀ d : ℕ, ∀ h : d + 3 ≤ n, ∀ v : Word d,
        depthSign σ v 0 (by omega) * depthSign σ v 2 (by omega) = 1
  | .coCritical =>
      ∀ d : ℕ, ∀ h : d + 3 ≤ n, ∀ v : Word d, ∀ i : Fin 3,
        let w := Fin.append v (fun _ : Fin 1 => i)
        depthSign σ w 1 (by omega) = depthSign σ v 0 (by omega)
  | .lengthThree =>
      ∀ d : ℕ, ∀ h : d + 3 ≤ n, ∀ v : Word d,
        depthSign σ v 0 (by omega) * depthSign σ v 1 (by omega) *
          depthSign σ v 2 (by omega) = 1

noncomputable def modelSigns_iff_normalized {n : ℕ} (c : ModelClass) (σ : ChildPermutations n) :
    ModelSigns c σ ↔ NormalizedSigns c σ := by
  cases c <;> simp only [ModelSigns, NormalizedSigns, sectionSign_one,
    sectionSign_two, sectionSign_three, lengthTwo_product, twice_first, lengthTwo_product_short]

end PCFModelSignProducts

namespace PCFCubicChart
open Polynomial
open scoped Classical

noncomputable def cubic_map_id {L : Type*} [Field L] (P : Cubic L) : Cubic.map (RingHom.id L) P = P := by
  cases P
  rfl

noncomputable def exists_chart {L : Type*} [Field L] [IsAlgClosed L] (P : Cubic L)
    (ha : P.a ≠ 0) (hsep : P.toPoly.Separable) :
    ∃ E : P.toPoly.rootSet L ≃ Fin 3,
      P.roots = {(E.symm 0).val, (E.symm 1).val, (E.symm 2).val} := by
  have hsplit : (P.toPoly.map (RingHom.id L)).Splits := IsAlgClosed.splits _
  obtain ⟨x, y, z, h3⟩ := (Cubic.splits_iff_roots_eq_three (φ := RingHom.id L) ha).mp hsplit
  rw [cubic_map_id] at h3
  have hn : ({x, y, z} : Multiset L).Nodup := by
    rw [← h3]
    exact Polynomial.nodup_roots hsep
  have hnes : x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    simpa only [Multiset.insert_eq_cons, Multiset.nodup_cons, Multiset.mem_cons, Multiset.mem_singleton,
      Multiset.nodup_singleton, not_or, and_true, and_assoc] using hn
  obtain ⟨hxy, hxz, hyz⟩ := hnes
  have hmem (w : L) : w ∈ P.toPoly.rootSet L ↔ w ∈ P.roots := by
    simp only [Polynomial.rootSet, Polynomial.aroots_def, Algebra.algebraMap_self,
      Polynomial.map_id, Set.mem_setOf_eq, Finset.mem_coe, Multiset.mem_toFinset, Cubic.roots]
  have hx : x ∈ P.toPoly.rootSet L := (hmem x).mpr (by rw [h3]; simp)
  have hy : y ∈ P.toPoly.rootSet L := (hmem y).mpr (by rw [h3]; simp)
  have hz : z ∈ P.toPoly.rootSet L := (hmem z).mpr (by rw [h3]; simp)
  let V : Fin 3 → P.toPoly.rootSet L := fun i => match i.val with
    | 0 => ⟨x, hx⟩
    | 1 => ⟨y, hy⟩
    | _ => ⟨z, hz⟩
  have hVi : Function.Injective V := by
    intro i j hij
    have hval := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;>
      simp [V, hxy, hxz, hyz, hxy.symm, hxz.symm, hyz.symm] at hval <;> rfl
  have hVs : Function.Surjective V := by
    intro r
    have hr := (hmem r.val).mp r.property
    rw [h3] at hr
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hr
    rcases hr with hr | hr | hr
    · exact ⟨0, Subtype.ext hr.symm⟩
    · exact ⟨1, Subtype.ext hr.symm⟩
    · exact ⟨2, Subtype.ext hr.symm⟩
  let E := (Equiv.ofBijective V ⟨hVi, hVs⟩).symm
  exact ⟨E, h3⟩

noncomputable def scalar_symmetrics {L : Type*} [Field L] (P : Cubic L) (ha : P.a ≠ 0)
    (x y z : L) (h3 : P.roots = {x, y, z}) :
    x + y + z = -P.b / P.a ∧
      x * y + x * z + y * z = P.c / P.a ∧ x * y * z = -P.d / P.a := by
  have h3' : (Cubic.map (RingHom.id L) P).roots =
      {x, y, z} := by rw [cubic_map_id]; exact h3
  have hb := Cubic.b_eq_three_roots (φ := RingHom.id L) ha h3'
  have hc := Cubic.c_eq_three_roots (φ := RingHom.id L) ha h3'
  have hd := Cubic.d_eq_three_roots (φ := RingHom.id L) ha h3'
  simp only [RingHom.id_apply] at hb hc hd
  constructor
  · apply (eq_div_iff ha).mpr
    linear_combination hb
  · constructor
    · apply (eq_div_iff ha).mpr
      linear_combination -hc
    · apply (eq_div_iff ha).mpr
      linear_combination hd

end PCFCubicChart

namespace PCFCubicChart
open Polynomial PCFTree PCFRootTree
open scoped Classical

def shifted {L : Type*} [Field L] (P : Cubic L) (y : L) : Cubic L :=
  ⟨P.a, P.b, P.c, P.d - y⟩

noncomputable def shifted_toPoly {L : Type*} [Field L] (P : Cubic L) (y : L) :
    (shifted P y).toPoly = P.toPoly - C y := by
  simp only [shifted, Cubic.toPoly, Polynomial.C_sub]
  ring

noncomputable def exists_fiber_chart {L : Type*} [Field L] [IsAlgClosed L]
    (P : Cubic L) (ha : P.a ≠ 0) (y : L) (hsep : (P.toPoly - C y).Separable) :
    ∃ E : {x : L // P.toPoly.eval x = y} ≃ Fin 3,
      (shifted P y).roots = {(E.symm 0).val, (E.symm 1).val, (E.symm 2).val} := by
  have hdegree : P.toPoly.natDegree ≠ 0 := by rw [Cubic.natDegree_of_a_ne_zero ha]; decide
  obtain ⟨A, hA⟩ := exists_chart (shifted P y) ha (by rwa [shifted_toPoly])
  have hset : (P.toPoly - C y).rootSet L = (shifted P y).toPoly.rootSet L := by rw [shifted_toPoly]
  let E := (PCFRegularFibers.fiberRootEquiv P.toPoly y hdegree).trans
    ((Equiv.setCongr hset).trans A)
  exact ⟨E, hA⟩

section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

structure Data (P : Cubic K) (t : K) where
  orders : PCFRootVandermonde.Orders (L := L) P.toPoly t
  roots : ∀ (d : ℕ) (y : Roots (P.toPoly.map (algebraMap K L)).eval (algebraMap K L t) d),
    (shifted (Cubic.map (algebraMap K L) P) y.val).roots =
      {((orders d y).symm 0).val, ((orders d y).symm 1).val, ((orders d y).symm 2).val}

noncomputable def exists_data [IsAlgClosed L] (P : Cubic K) (ha : P.a ≠ 0)
    (S : Set L) (hS : ∀ x ∈ S, (P.toPoly.map (algebraMap K L)).eval x ∈ S)
    (hcrit : ∀ x : L, (P.toPoly.map (algebraMap K L)).derivative.eval x = 0 →
      (P.toPoly.map (algebraMap K L)).eval x ∈ S)
    (t : K) (ht : algebraMap K L t ∉ S) : Nonempty (Data (L := L) P t) := by
  let Q := P.toPoly.map (algebraMap K L)
  let PC := Cubic.map (algebraMap K L) P
  have hPC : PC.a ≠ 0 := by
    change algebraMap K L P.a ≠ 0
    simpa only [map_zero] using (algebraMap K L).injective.ne ha
  have hlocal (d : ℕ) (y : Roots Q.eval (algebraMap K L t) d) :
      ∃ E : {x : L // Q.eval x = y.val} ≃ Fin 3,
        (shifted PC y.val).roots = {(E.symm 0).val, (E.symm 1).val, (E.symm 2).val} := by
    have hy := PCFRegularFibers.node_not_mem Q.eval S hS (algebraMap K L t) ht d y
    have hs : (PC.toPoly - C y.val).Separable := by
      simpa only [PC, Cubic.map_toPoly, Q] using PCFRegularFibers.translated_separable Q S hcrit y.val hy
    change ∃ E : {x : L // (P.toPoly.map (algebraMap K L)).eval x = y.val} ≃ Fin 3,
      (shifted PC y.val).roots = {(E.symm 0).val, (E.symm 1).val, (E.symm 2).val}
    rw [← Cubic.map_toPoly]
    exact exists_fiber_chart PC hPC y.val hs
  choose E hE using hlocal
  exact ⟨⟨E, hE⟩⟩

end
end PCFCubicChart

namespace PCFCubicChart
open Polynomial PCFTree PCFRootTree PCFCubicAlgebra PCFRootVandermonde
open scoped Classical BigOperators

section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

noncomputable def Data.quadratic_product {P : Cubic K} {t : K} (D : Data (L := L) P t)
    (ha : P.a ≠ 0) (q : Quad L) (d : ℕ)
    (y : Roots (P.toPoly.map (algebraMap K L)).eval (algebraMap K L t) d) :
    (∏ i : Fin 3, evalQuad q ((D.orders d y).symm i).val) =
      cubicNorm (Cubic.map (algebraMap K L) P) q y.val := by
  let PC := Cubic.map (algebraMap K L) P
  let A (i : Fin 3) := ((D.orders d y).symm i).val
  have haL : PC.a ≠ 0 := by
    change algebraMap K L P.a ≠ 0
    simpa only [map_zero] using (algebraMap K L).injective.ne ha
  have hs := scalar_symmetrics (shifted PC y.val) haL (A 0) (A 1) (A 2) (D.roots d y)
  rw [Fin.prod_univ_three]
  apply quadratic_product_eq_cubicNorm PC q y.val (A 0) (A 1) (A 2) hs.1 hs.2.1
  calc
    A 0 * A 1 * A 2 = -(PC.d - y.val) / PC.a := hs.2.2
    _ = (y.val - PC.d) / PC.a := by ring

noncomputable def Data.quadratic_product_words {P : Cubic K} {t : K} (D : Data (L := L) P t)
    (ha : P.a ≠ 0) (q : Quad L) (d : ℕ) (v : Word d) :
    (∏ i : Fin 3, evalQuad q (valueAt (P.toPoly.map (algebraMap K L)).eval
      (algebraMap K L t) D.orders (d + 1) (Fin.snoc v i))) =
        cubicNorm (Cubic.map (algebraMap K L) P) q
          (valueAt (P.toPoly.map (algebraMap K L)).eval (algebraMap K L t) D.orders d v) := by
  let f := (P.toPoly.map (algebraMap K L)).eval
  let p := algebraMap K L t
  let y := (labels f p D.orders d).symm v
  change (∏ i : Fin 3, evalQuad q (valueAt f p D.orders (d + 1) (Fin.snoc v i))) =
    cubicNorm (Cubic.map (algebraMap K L) P) q y.val
  simp_rw [valueAt_snoc]
  exact D.quadratic_product ha q d y

noncomputable def Data.delta_square [CharZero L] {P : Cubic K} {t : K} (D : Data (L := L) P t)
    (ha : P.a ≠ 0) (z : K) (hz : z ^ 2 = (-3 : K)) (q : L → L)
    (hdiscr : ∀ y : L, (shifted (Cubic.map (algebraMap K L) P) y).discr =
      -27 * (algebraMap K L P.a) ^ 2 * q y) (d : ℕ) (v : Word d) :
    delta P.toPoly t P.a z D.orders d v ^ 2 =
      q (valueAt (P.toPoly.map (algebraMap K L)).eval (algebraMap K L t) D.orders d v) := by
  let PC := Cubic.map (algebraMap K L) P
  let y := (labels (P.toPoly.map (algebraMap K L)).eval (algebraMap K L t) D.orders d).symm v
  have haL : PC.a ≠ 0 := by
    change algebraMap K L P.a ≠ 0
    simpa only [map_zero] using (algebraMap K L).injective.ne ha
  have hzL : (algebraMap K L z) ^ 2 = (-3 : L) := by
    rw [← map_pow, hz, map_neg, map_ofNat]
  unfold delta
  simp_rw [valueAt_snoc]
  exact PCFVandermonde.normalized_square (shifted PC y.val) (algebraMap K L z) (q y.val)
    (fun i => ((D.orders d y).symm i).val) haL hzL (D.roots d y) (hdiscr y.val)

end
end PCFCubicChart

namespace PCFSectionProducts
open PCFTree PCFIntrinsicOrientations PCFModelSignProducts
open scoped Classical BigOperators

def splitWord (d j : ℕ) : Word (d + j) ≃ Word d × Word j :=
  (Fin.appendEquiv (α := Fin 3) d j).symm

noncomputable def truncate_append (d j : ℕ) (v : Word d) (w : Word j) :
    truncate (show d ≤ d + j by omega) (Fin.append v w) = v := by
  funext i
  change Fin.append v w (Fin.castAdd j i) = v i
  exact Fin.append_left v w i

noncomputable def splitWord_fst (d j : ℕ) (w : Word (d + j)) :
    (splitWord d j w).1 = truncate (show d ≤ d + j by omega) w := by
  funext i
  exact congrArg w (Fin.ext rfl)

def sectionValue {n d j : ℕ} (g : Aut n) (h : d + j ≤ n) (v : Word d) (w : Word j) : Word j :=
  (splitWord d j (atLevel g (d + j) h (Fin.append v w))).2

noncomputable def section_prefix {n d j : ℕ} (g : Aut n) (h : d + j ≤ n) (v : Word d) (w : Word j) :
    (splitWord d j (atLevel g (d + j) h (Fin.append v w))).1 =
      atLevel g d (by omega) v := by
  rw [splitWord_fst, truncate_atLevel, truncate_append]

noncomputable def sectionValue_injective {n d j : ℕ} (g : Aut n) (h : d + j ≤ n) (v : Word d) :
    Function.Injective (sectionValue g h v) := by
  intro w z hwz
  have hc : splitWord d j (atLevel g (d + j) h (Fin.append v w)) =
      splitWord d j (atLevel g (d + j) h (Fin.append v z)) :=
    Prod.ext ((section_prefix g h v w).trans (section_prefix g h v z).symm) hwz
  have ht := (atLevel g (d + j) h).injective ((splitWord d j).injective hc)
  have hp : (v, w) = (v, z) := (Fin.appendEquiv (α := Fin 3) d j).injective ht
  exact congrArg Prod.snd hp

noncomputable def sectionPerm {n d j : ℕ} (g : Aut n) (h : d + j ≤ n) (v : Word d) :
    Equiv.Perm (Word j) := Equiv.ofBijective (sectionValue g h v)
      ⟨sectionValue_injective g h v,
        Finite.surjective_of_injective (sectionValue_injective g h v)⟩

noncomputable def sectionPerm_action {n d j : ℕ} (g : Aut n) (h : d + j ≤ n) (v : Word d) (w : Word j) :
    atLevel g (d + j) h (Fin.append v w) =
      Fin.append (atLevel g d (by omega) v) (sectionPerm g h v w) := by
  have hc : splitWord d j (atLevel g (d + j) h (Fin.append v w)) =
      (atLevel g d (by omega) v, sectionPerm g h v w) :=
    Prod.ext (section_prefix g h v w) rfl
  have ht := congrArg (Fin.appendEquiv (α := Fin 3) d j) hc
  change (Fin.appendEquiv (α := Fin 3) d j)
    ((Fin.appendEquiv (α := Fin 3) d j).symm
      (atLevel g (d + j) h (Fin.append v w))) =
        (Fin.appendEquiv (α := Fin 3) d j)
          (atLevel g d (by omega) v, sectionPerm g h v w) at ht
  rw [Equiv.apply_symm_apply] at ht
  change atLevel g (d + j) h (Fin.append v w) =
    Fin.append (atLevel g d (by omega) v) (sectionPerm g h v w) at ht
  exact ht

noncomputable def layerProduct {L : Type*} [Field L] {n d : ℕ}
    (D : ∀ a : Fin n, Word a.val → L) (v : Word d) (j : ℕ) (h : d + j < n) : L :=
  ∏ w : Word j, D ⟨d + j, h⟩ (Fin.append v w)

noncomputable def map_layerProduct {K L : Type*} [Field K] [Field L] [Algebra K L]
    {n d : ℕ} (g : Aut n) (σ : L ≃ₐ[K] L)
    (D : ∀ a : Fin n, Word a.val → L)
    (hD : ∀ (a : Fin n) (v : Word a.val),
      σ (D a v) = intUnitCast L (Equiv.Perm.sign (localPerm g (Nat.succ_le_of_lt a.isLt) v)) *
        D a (atLevel g a.val (by omega) v))
    (v : Word d) (j : ℕ) (h : d + j < n) :
    σ (layerProduct D v j h) =
      intUnitCast L (depthSign (readPortrait g) v j h) *
        layerProduct D (atLevel g d (by omega) v) j h := by
  unfold layerProduct
  rw [map_prod]
  simp_rw [hD]
  rw [Finset.prod_mul_distrib]
  have hsign : (∏ w : Word j, intUnitCast L
      (Equiv.Perm.sign (localPerm g (by omega) (Fin.append v w)))) =
      intUnitCast L (depthSign (readPortrait g) v j h) := by
    rw [depthSign, map_prod]
    rfl
  rw [hsign]
  apply congrArg (fun x : L => intUnitCast L (depthSign (readPortrait g) v j h) * x)
  simp_rw [sectionPerm_action g (Nat.le_of_lt h)]
  exact Equiv.prod_comp (sectionPerm g (Nat.le_of_lt h) v)
    (fun w => D ⟨d + j, h⟩ (Fin.append (atLevel g d (by omega) v) w))

noncomputable def layerProduct_pullback {L : Type*} [Field L] {n d : ℕ}
    (a : Aut n) (D : ∀ b : Fin n, Word b.val → L)
    (v : Word d) (j : ℕ) (h : d + j < n) :
    layerProduct (fun b w => D b (atLevel a b.val (by omega) w)) v j h =
      layerProduct D (atLevel a d (by omega) v) j h := by
  unfold layerProduct
  simp_rw [sectionPerm_action a (Nat.le_of_lt h)]
  exact Equiv.prod_comp (sectionPerm a (Nat.le_of_lt h) v)
    (fun w => D ⟨d + j, h⟩ (Fin.append (atLevel a d (by omega) v) w))

end PCFSectionProducts

namespace PCFCovariantSigns
open Polynomial PCFTree PCFModelSignProducts PCFIntrinsicOrientations PCFSectionProducts
open OMA.S_arxiv_2502_16202 (ModelClass)
open scoped Classical BigOperators

noncomputable def intUnitCast_inv {L : Type*} [Field L] (u : ℤˣ) :
    intUnitCast L u⁻¹ = (intUnitCast L u)⁻¹ := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num [intUnitCast]

section
variable {K L : Type*} [Field K] [Field L] [CharZero L] [Algebra K L]
variable {n : ℕ} (g : Aut n) (σ : L ≃ₐ[K] L)
variable (D : ∀ a : Fin n, Word a.val → L)
variable (hD : ∀ (a : Fin n) (v : Word a.val),
  σ (D a v) = intUnitCast L (Equiv.Perm.sign (localPerm g (Nat.succ_le_of_lt a.isLt) v)) *
    D a (atLevel g a.val (by omega) v))
variable (hnz : ∀ a v, D a v ≠ 0)

include hnz in
noncomputable def layer_ne_zero {d : ℕ} (v : Word d) (j : ℕ) (h : d + j < n) :
    layerProduct D v j h ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun w _ => hnz _ _)

def InvariantCovariants (c : ModelClass) : Prop :=
  match c with
  | .lengthOne => ∀ d : ℕ, ∀ h : d + 2 ≤ n, ∀ v : Word d,
      σ (layerProduct D v 0 (by omega) * layerProduct D v 1 (by omega)) =
        layerProduct D (atLevel g d (by omega) v) 0 (by omega) *
          layerProduct D (atLevel g d (by omega) v) 1 (by omega)
  | .lengthTwo => ∀ d : ℕ, ∀ h : d + 3 ≤ n, ∀ v : Word d,
      σ (layerProduct D v 0 (by omega) * layerProduct D v 2 (by omega)) =
        layerProduct D (atLevel g d (by omega) v) 0 (by omega) *
          layerProduct D (atLevel g d (by omega) v) 2 (by omega)
  | .coCritical => ∀ d : ℕ, ∀ h : d + 3 ≤ n, ∀ v : Word d, ∀ i : Fin 3,
      let w := Fin.append v (fun _ : Fin 1 => i)
      σ (layerProduct D w 1 (by omega) / layerProduct D v 0 (by omega)) =
        layerProduct D (atLevel g (d + 1) (by omega) w) 1 (by omega) /
          layerProduct D (atLevel g d (by omega) v) 0 (by omega)
  | .lengthThree => ∀ d : ℕ, ∀ h : d + 3 ≤ n, ∀ v : Word d,
      σ (layerProduct D v 0 (by omega) * layerProduct D v 1 (by omega) *
        layerProduct D v 2 (by omega)) =
          layerProduct D (atLevel g d (by omega) v) 0 (by omega) *
            layerProduct D (atLevel g d (by omega) v) 1 (by omega) *
              layerProduct D (atLevel g d (by omega) v) 2 (by omega)

include hD hnz

noncomputable def two_layer_sign {d : ℕ} (v : Word d) (i j : ℕ) (hi : d + i < n) (hj : d + j < n)
    (hinv : σ (layerProduct D v i hi * layerProduct D v j hj) =
      layerProduct D (atLevel g d (by omega) v) i hi *
        layerProduct D (atLevel g d (by omega) v) j hj) :
    depthSign (readPortrait g) v i hi * depthSign (readPortrait g) v j hj = 1 := by
  have h := hinv
  simp_rw [map_mul, map_layerProduct g σ D hD] at h
  apply unit_eq_one_of_covariance _
    (layerProduct D (atLevel g d (by omega) v) i hi *
      layerProduct D (atLevel g d (by omega) v) j hj)
    (mul_ne_zero (layer_ne_zero D hnz _ _ _) (layer_ne_zero D hnz _ _ _))
  simpa only [map_mul, mul_assoc, mul_left_comm, mul_comm] using h

noncomputable def three_layer_sign {d : ℕ} (v : Word d) (i j k : ℕ)
    (hi : d + i < n) (hj : d + j < n) (hk : d + k < n)
    (hinv : σ (layerProduct D v i hi * layerProduct D v j hj * layerProduct D v k hk) =
      layerProduct D (atLevel g d (by omega) v) i hi *
        layerProduct D (atLevel g d (by omega) v) j hj *
          layerProduct D (atLevel g d (by omega) v) k hk) :
    depthSign (readPortrait g) v i hi * depthSign (readPortrait g) v j hj *
      depthSign (readPortrait g) v k hk = 1 := by
  have h := hinv
  simp_rw [map_mul, map_layerProduct g σ D hD] at h
  apply unit_eq_one_of_covariance _
    (layerProduct D (atLevel g d (by omega) v) i hi *
      layerProduct D (atLevel g d (by omega) v) j hj *
        layerProduct D (atLevel g d (by omega) v) k hk)
    (mul_ne_zero (mul_ne_zero (layer_ne_zero D hnz _ _ _) (layer_ne_zero D hnz _ _ _))
      (layer_ne_zero D hnz _ _ _))
  simpa only [map_mul, mul_assoc, mul_left_comm, mul_comm] using h

noncomputable def ratio_sign {d e : ℕ} (v : Word d) (w : Word e) (i j : ℕ)
    (hi : d + i < n) (hj : e + j < n)
    (hinv : σ (layerProduct D w j hj / layerProduct D v i hi) =
      layerProduct D (atLevel g e (by omega) w) j hj /
        layerProduct D (atLevel g d (by omega) v) i hi) :
    depthSign (readPortrait g) w j hj = depthSign (readPortrait g) v i hi := by
  have h := hinv
  simp_rw [map_div₀, map_layerProduct g σ D hD] at h
  have hunit : depthSign (readPortrait g) w j hj *
      (depthSign (readPortrait g) v i hi)⁻¹ = 1 := by
    apply unit_eq_one_of_covariance _
      (layerProduct D (atLevel g e (by omega) w) j hj /
        layerProduct D (atLevel g d (by omega) v) i hi)
      (div_ne_zero (layer_ne_zero D hnz _ _ _) (layer_ne_zero D hnz _ _ _))
    simpa only [map_mul, intUnitCast_inv, div_eq_mul_inv, mul_inv_rev,
      mul_assoc, mul_left_comm, mul_comm] using h
  exact mul_inv_eq_one.mp hunit

noncomputable def modelSigns_of_invariant (c : ModelClass) (h : InvariantCovariants g σ D c) :
    OMA.S_arxiv_2502_16202.ModelSigns c (readPortrait g) := by
  apply (modelSigns_iff_normalized c (readPortrait g)).mpr
  cases c
  · intro d hd v
    exact two_layer_sign g σ D hD hnz v 0 1 (by omega) (by omega) (h d hd v)
  · intro d hd v
    exact two_layer_sign g σ D hD hnz v 0 2 (by omega) (by omega) (h d hd v)
  · intro d hd v i
    exact ratio_sign g σ D hD hnz v (Fin.append v (fun _ : Fin 1 => i)) 0 1
      (by omega) (by omega) (h d hd v i)
  · intro d hd v
    exact three_layer_sign g σ D hD hnz v 0 1 2 (by omega) (by omega) (by omega) (h d hd v)

end
end PCFCovariantSigns

namespace PCFOrientationGauge
open PCFTree
open scoped Classical BigOperators
abbrev F2 := ZMod 2

noncomputable def sum_onehot (a : Fin 3) (v : F2) :
    (∑ i : Fin 3, if i = a then v else 0) = v := by simp

noncomputable def sum_double_onehot (v : F2) :
    (∑ i : Fin 3, ∑ j : Fin 3, if i = 0 ∧ j = 0 then v else 0) = v := by
  have h (i : Fin 3) : (∑ j : Fin 3, if i = 0 ∧ j = 0 then v else 0) =
      if i = 0 then v else 0 := by
    by_cases hi : i = 0
    · subst i
      simpa using sum_onehot (0 : Fin 3) v
    · simp [hi]
  simp_rw [h]
  exact sum_onehot 0 v

noncomputable def one (κ : ∀ d : ℕ, Word d → F2) : ∀ d : ℕ, Word d → F2
  | 0 => fun _ => 0
  | d + 1 => fun w =>
      if w (Fin.last d) = 0 then κ d (Fin.init w) - one κ d (Fin.init w) else 0

noncomputable def two (κ : ∀ d : ℕ, Word d → F2) : ∀ d : ℕ, Word d → F2
  | 0 => fun _ => 0
  | 1 => fun _ => 0
  | d + 2 => fun w =>
      if (Fin.init w) (Fin.last d) = 0 ∧ w (Fin.last (d + 1)) = 0 then
        κ d (Fin.init (Fin.init w)) - two κ d (Fin.init (Fin.init w)) else 0

noncomputable def three (κ : ∀ d : ℕ, Word d → F2) : ∀ d : ℕ, Word d → F2
  | 0 => fun _ => 0
  | 1 => fun _ => 0
  | d + 2 => fun w =>
      let v := Fin.init (Fin.init w)
      if (Fin.init w) (Fin.last d) = 0 ∧ w (Fin.last (d + 1)) = 0 then
        κ d v - three κ d v - ∑ i : Fin 3, three κ (d + 1) (Fin.snoc v i) else 0

noncomputable def co (κ : ∀ d : ℕ, Word d → Fin 3 → F2) : ∀ d : ℕ, Word d → F2
  | 0 => fun _ => 0
  | 1 => fun _ => 0
  | d + 2 => fun w =>
      if w (Fin.last (d + 1)) = 0 then
        κ d (Fin.init (Fin.init w)) ((Fin.init w) (Fin.last d)) -
          co κ d (Fin.init (Fin.init w)) else 0

noncomputable def one_snoc (κ : ∀ d : ℕ, Word d → F2) (d : ℕ) (v : Word d) (i : Fin 3) :
    one κ (d + 1) (Fin.snoc v i) = if i = 0 then κ d v - one κ d v else 0 := by
  simp only [one, Fin.init_snoc, Fin.snoc_last]

noncomputable def two_double_snoc (κ : ∀ d : ℕ, Word d → F2) (d : ℕ) (v : Word d) (i j : Fin 3) :
    two κ (d + 2) (Fin.snoc (Fin.snoc v i) j) =
      if i = 0 ∧ j = 0 then κ d v - two κ d v else 0 := by
  simp only [two, Fin.init_snoc, Fin.snoc_last]

noncomputable def three_double_snoc (κ : ∀ d : ℕ, Word d → F2) (d : ℕ) (v : Word d) (i j : Fin 3) :
    three κ (d + 2) (Fin.snoc (Fin.snoc v i) j) =
      if i = 0 ∧ j = 0 then κ d v - three κ d v -
        ∑ k : Fin 3, three κ (d + 1) (Fin.snoc v k) else 0 := by
  simp only [three, Fin.init_snoc, Fin.snoc_last]

noncomputable def co_double_snoc (κ : ∀ d : ℕ, Word d → Fin 3 → F2) (d : ℕ)
    (v : Word d) (i j : Fin 3) :
    co κ (d + 2) (Fin.snoc (Fin.snoc v i) j) =
      if j = 0 then κ d v i - co κ d v else 0 := by
  simp only [co, Fin.init_snoc, Fin.snoc_last]

noncomputable def one_equation (κ : ∀ d : ℕ, Word d → F2) (d : ℕ) (v : Word d) :
    one κ d v + ∑ i : Fin 3, one κ (d + 1) (Fin.snoc v i) = κ d v := by
  simp_rw [one_snoc]
  rw [sum_onehot]
  abel

noncomputable def two_equation (κ : ∀ d : ℕ, Word d → F2) (d : ℕ) (v : Word d) :
    two κ d v + ∑ i : Fin 3, ∑ j : Fin 3, two κ (d + 2) (Fin.snoc (Fin.snoc v i) j) =
      κ d v := by
  simp_rw [two_double_snoc]
  rw [sum_double_onehot]
  abel

noncomputable def three_equation (κ : ∀ d : ℕ, Word d → F2) (d : ℕ) (v : Word d) :
    three κ d v + (∑ i : Fin 3, three κ (d + 1) (Fin.snoc v i)) +
      (∑ i : Fin 3, ∑ j : Fin 3, three κ (d + 2) (Fin.snoc (Fin.snoc v i) j)) =
      κ d v := by
  simp_rw [three_double_snoc]
  rw [sum_double_onehot]
  abel

noncomputable def co_equation (κ : ∀ d : ℕ, Word d → Fin 3 → F2) (d : ℕ) (v : Word d) (i : Fin 3) :
    co κ d v + (∑ j : Fin 3, co κ (d + 2) (Fin.snoc (Fin.snoc v i) j)) = κ d v i := by
  simp_rw [co_double_snoc]
  rw [sum_onehot]
  abel

end PCFOrientationGauge

namespace PCFOrientationCorrection
open PCFTree PCFIntrinsicOrientations
open scoped Classical BigOperators

abbrev Family (A : Type*) := ∀ d : ℕ, Word d → A

noncomputable def children {L : Type*} [Field L] (D : Family L) (d : ℕ) (v : Word d) : L :=
  ∏ i : Fin 3, D (d + 1) (Fin.snoc v i)

noncomputable def grandchildren {L : Type*} [Field L] (D : Family L) (d : ℕ) (v : Word d) : L :=
  ∏ i : Fin 3, ∏ j : Fin 3, D (d + 2) (Fin.snoc (Fin.snoc v i) j)

noncomputable def corrected {L : Type*} [Field L] (D : Family L) (ε : Family (ZMod 2)) : Family L :=
  fun d v => fieldBit (ε d v) * D d v

noncomputable def chiOne {L : Type*} [Field L] (D : Family L) (d : ℕ) (v : Word d) : L :=
  D d v * children D d v
noncomputable def chiTwo {L : Type*} [Field L] (D : Family L) (d : ℕ) (v : Word d) : L :=
  D d v * grandchildren D d v
noncomputable def chiThree {L : Type*} [Field L] (D : Family L) (d : ℕ) (v : Word d) : L :=
  D d v * children D d v * grandchildren D d v
noncomputable def chiCo {L : Type*} [Field L] (D : Family L) (d : ℕ) (v : Word d) (i : Fin 3) : L :=
  children D (d + 1) (Fin.snoc v i) / D d v

noncomputable def children_corrected {L : Type*} [Field L] (D : Family L) (ε : Family (ZMod 2))
    (d : ℕ) (v : Word d) :
    children (corrected D ε) d v =
      fieldBit (∑ i : Fin 3, ε (d + 1) (Fin.snoc v i)) * children D d v := by
  unfold children corrected
  rw [Finset.prod_mul_distrib, ← fieldBit_sum]

noncomputable def grandchildren_corrected {L : Type*} [Field L] (D : Family L) (ε : Family (ZMod 2))
    (d : ℕ) (v : Word d) :
    grandchildren (corrected D ε) d v =
      fieldBit (∑ i : Fin 3, ∑ j : Fin 3, ε (d + 2) (Fin.snoc (Fin.snoc v i) j)) *
        grandchildren D d v := by
  unfold grandchildren corrected
  simp_rw [Finset.prod_mul_distrib]
  simp_rw [← fieldBit_sum]

noncomputable def chiOne_corrected {L : Type*} [Field L] (D : Family L) (ε : Family (ZMod 2))
    (d : ℕ) (v : Word d) :
    chiOne (corrected D ε) d v =
      fieldBit (ε d v + ∑ i : Fin 3, ε (d + 1) (Fin.snoc v i)) * chiOne D d v := by
  unfold chiOne
  rw [children_corrected, fieldBit_mul (ε d v) (∑ i : Fin 3, ε (d + 1) (Fin.snoc v i))]
  change (fieldBit (ε d v) * D d v) *
      (fieldBit (∑ i : Fin 3, ε (d + 1) (Fin.snoc v i)) * children D d v) = _
  ring

noncomputable def chiTwo_corrected {L : Type*} [Field L] (D : Family L) (ε : Family (ZMod 2))
    (d : ℕ) (v : Word d) :
    chiTwo (corrected D ε) d v =
      fieldBit (ε d v + ∑ i : Fin 3, ∑ j : Fin 3, ε (d + 2) (Fin.snoc (Fin.snoc v i) j)) *
        chiTwo D d v := by
  unfold chiTwo
  rw [grandchildren_corrected, fieldBit_mul (ε d v)
    (∑ i : Fin 3, ∑ j : Fin 3, ε (d + 2) (Fin.snoc (Fin.snoc v i) j))]
  change (fieldBit (ε d v) * D d v) *
    (fieldBit (∑ i : Fin 3, ∑ j : Fin 3, ε (d + 2) (Fin.snoc (Fin.snoc v i) j)) * grandchildren D d v) = _
  ring

noncomputable def chiThree_corrected {L : Type*} [Field L] (D : Family L) (ε : Family (ZMod 2))
    (d : ℕ) (v : Word d) :
    chiThree (corrected D ε) d v =
      fieldBit (ε d v + (∑ i : Fin 3, ε (d + 1) (Fin.snoc v i)) +
        (∑ i : Fin 3, ∑ j : Fin 3, ε (d + 2) (Fin.snoc (Fin.snoc v i) j))) * chiThree D d v := by
  unfold chiThree
  rw [children_corrected, grandchildren_corrected,
    fieldBit_mul (ε d v + ∑ i : Fin 3, ε (d + 1) (Fin.snoc v i))
      (∑ i : Fin 3, ∑ j : Fin 3, ε (d + 2) (Fin.snoc (Fin.snoc v i) j)),
    fieldBit_mul (ε d v) (∑ i : Fin 3, ε (d + 1) (Fin.snoc v i))]
  dsimp only [corrected]
  ring

noncomputable def chiCo_corrected {L : Type*} [Field L] (D : Family L) (ε : Family (ZMod 2))
    (d : ℕ) (v : Word d) (i : Fin 3) :
    chiCo (corrected D ε) d v i =
      fieldBit (ε d v + ∑ j : Fin 3, ε (d + 2) (Fin.snoc (Fin.snoc v i) j)) * chiCo D d v i := by
  unfold chiCo
  rw [children_corrected, fieldBit_mul (ε d v)
    (∑ j : Fin 3, ε (d + 2) (Fin.snoc (Fin.snoc v i) j))]
  dsimp only [corrected]
  simp only [div_eq_mul_inv, mul_inv_rev, fieldBit_inv] <;> ring

noncomputable def correct_one {L : Type*} [Field L] (D R : Family L) (κ : Family (ZMod 2))
    (hκ : ∀ d v, chiOne D d v = fieldBit (κ d v) * R d v) :
    ∀ d v, chiOne (corrected D (PCFOrientationGauge.one κ)) d v = R d v := by
  intro d v
  rw [chiOne_corrected, PCFOrientationGauge.one_equation]
  exact square_correction _ _ _ (hκ d v)

noncomputable def correct_two {L : Type*} [Field L] (D R : Family L) (κ : Family (ZMod 2))
    (hκ : ∀ d v, chiTwo D d v = fieldBit (κ d v) * R d v) :
    ∀ d v, chiTwo (corrected D (PCFOrientationGauge.two κ)) d v = R d v := by
  intro d v
  rw [chiTwo_corrected, PCFOrientationGauge.two_equation]
  exact square_correction _ _ _ (hκ d v)

noncomputable def correct_three {L : Type*} [Field L] (D R : Family L) (κ : Family (ZMod 2))
    (hκ : ∀ d v, chiThree D d v = fieldBit (κ d v) * R d v) :
    ∀ d v, chiThree (corrected D (PCFOrientationGauge.three κ)) d v = R d v := by
  intro d v
  rw [chiThree_corrected, PCFOrientationGauge.three_equation]
  exact square_correction _ _ _ (hκ d v)

noncomputable def correct_co {L : Type*} [Field L] (D : Family L)
    (R : ∀ d : ℕ, Word d → Fin 3 → L) (κ : ∀ d : ℕ, Word d → Fin 3 → ZMod 2)
    (hκ : ∀ d v i, chiCo D d v i = fieldBit (κ d v i) * R d v i) :
    ∀ d v i, chiCo (corrected D (PCFOrientationGauge.co κ)) d v i = R d v i := by
  intro d v i
  rw [chiCo_corrected, PCFOrientationGauge.co_equation]
  exact square_correction _ _ _ (hκ d v i)

noncomputable def exists_correct_one {L : Type*} [Field L] [CharZero L] (D R : Family L)
    (hsq : ∀ d v, chiOne D d v ^ 2 = R d v ^ 2) :
    ∃ ε : Family (ZMod 2), ∀ d v, chiOne (corrected D ε) d v = R d v := by
  have h (d : ℕ) (v : Word d) := choose_square_bit (chiOne D d v) (R d v) (hsq d v)
  choose κ hκ using h
  exact ⟨PCFOrientationGauge.one κ, correct_one D R κ hκ⟩

noncomputable def exists_correct_two {L : Type*} [Field L] [CharZero L] (D R : Family L)
    (hsq : ∀ d v, chiTwo D d v ^ 2 = R d v ^ 2) :
    ∃ ε : Family (ZMod 2), ∀ d v, chiTwo (corrected D ε) d v = R d v := by
  have h (d : ℕ) (v : Word d) := choose_square_bit (chiTwo D d v) (R d v) (hsq d v)
  choose κ hκ using h
  exact ⟨PCFOrientationGauge.two κ, correct_two D R κ hκ⟩

noncomputable def exists_correct_three {L : Type*} [Field L] [CharZero L] (D R : Family L)
    (hsq : ∀ d v, chiThree D d v ^ 2 = R d v ^ 2) :
    ∃ ε : Family (ZMod 2), ∀ d v, chiThree (corrected D ε) d v = R d v := by
  have h (d : ℕ) (v : Word d) := choose_square_bit (chiThree D d v) (R d v) (hsq d v)
  choose κ hκ using h
  exact ⟨PCFOrientationGauge.three κ, correct_three D R κ hκ⟩

noncomputable def exists_correct_co {L : Type*} [Field L] [CharZero L] (D : Family L)
    (R : ∀ d : ℕ, Word d → Fin 3 → L)
    (hsq : ∀ d v i, chiCo D d v i ^ 2 = R d v i ^ 2) :
    ∃ ε : Family (ZMod 2), ∀ d v i, chiCo (corrected D ε) d v i = R d v i := by
  have h (d : ℕ) (v : Word d) (i : Fin 3) := choose_square_bit (chiCo D d v i) (R d v i) (hsq d v i)
  choose κ hκ using h
  exact ⟨PCFOrientationGauge.co κ, correct_co D R κ hκ⟩

end PCFOrientationCorrection

namespace PCFCovariantSquares
open PCFTree PCFOrientationCorrection PCFIntrinsicOrientations
open scoped Classical BigOperators

section
variable {L : Type*} [Field L]
variable (D Q₀ Q₁ Q₂ : Family L) (a : L)
variable (hsq : ∀ d v, D d v ^ 2 = Q₀ d v)
variable (h₀₁ : ∀ d v, (∏ i : Fin 3, Q₀ (d + 1) (Fin.snoc v i)) = Q₁ d v / a ^ 2)
variable (h₁₂ : ∀ d v, (∏ i : Fin 3, Q₁ (d + 1) (Fin.snoc v i)) = Q₂ d v / a ^ 2)

include hsq h₀₁ in
noncomputable def children_square (d : ℕ) (v : Word d) :
    children D d v ^ 2 = Q₁ d v / a ^ 2 := by
  unfold children
  rw [← Finset.prod_pow]
  simp_rw [hsq]
  exact h₀₁ d v

include hsq h₀₁ h₁₂ in
noncomputable def grandchildren_square (ha : a ≠ 0) (d : ℕ) (v : Word d) :
    grandchildren D d v ^ 2 = Q₂ d v / a ^ 8 := by
  calc
    grandchildren D d v ^ 2 =
        ∏ i : Fin 3, children D (d + 1) (Fin.snoc v i) ^ 2 := by
      simp only [grandchildren, children, Finset.prod_pow]
    _ = ∏ i : Fin 3, Q₁ (d + 1) (Fin.snoc v i) / a ^ 2 := by
      simp_rw [children_square D Q₀ Q₁ a hsq h₀₁]
    _ = (∏ i : Fin 3, Q₁ (d + 1) (Fin.snoc v i)) /
        (∏ _i : Fin 3, a ^ 2) := Finset.prod_div_distrib _ _
    _ = Q₂ d v / a ^ 8 := by
      rw [h₁₂]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      field_simp
      <;> ring

include hsq h₀₁ in
noncomputable def one_square (d : ℕ) (v : Word d) :
    chiOne D d v ^ 2 = Q₀ d v * Q₁ d v / a ^ 2 := by
  rw [chiOne, mul_pow, hsq, children_square D Q₀ Q₁ a hsq h₀₁]
  ring

include hsq h₀₁ h₁₂ in
noncomputable def two_square (ha : a ≠ 0) (d : ℕ) (v : Word d) :
    chiTwo D d v ^ 2 = Q₀ d v * Q₂ d v / a ^ 8 := by
  rw [chiTwo, mul_pow, hsq, grandchildren_square D Q₀ Q₁ Q₂ a hsq h₀₁ h₁₂ ha]
  ring

include hsq h₀₁ h₁₂ in
noncomputable def three_square (ha : a ≠ 0) (d : ℕ) (v : Word d) :
    chiThree D d v ^ 2 = Q₀ d v * Q₁ d v * Q₂ d v / a ^ 10 := by
  rw [chiThree, mul_pow, mul_pow, hsq, children_square D Q₀ Q₁ a hsq h₀₁,
    grandchildren_square D Q₀ Q₁ Q₂ a hsq h₀₁ h₁₂ ha]
  field_simp
  <;> ring

include hsq h₀₁ in
noncomputable def co_square (d : ℕ) (v : Word d) (i : Fin 3) :
    chiCo D d v i ^ 2 = Q₁ (d + 1) (Fin.snoc v i) / (a ^ 2 * Q₀ d v) := by
  rw [chiCo, div_pow, children_square D Q₀ Q₁ a hsq h₀₁, hsq]
  simp only [div_div]

end

section
variable {L : Type*} [Field L] [CharZero L]
variable (D Q₀ Q₁ Q₂ : Family L) (a : L)
variable (hsq : ∀ d v, D d v ^ 2 = Q₀ d v)
variable (h₀₁ : ∀ d v, (∏ i : Fin 3, Q₀ (d + 1) (Fin.snoc v i)) = Q₁ d v / a ^ 2)
variable (h₁₂ : ∀ d v, (∏ i : Fin 3, Q₁ (d + 1) (Fin.snoc v i)) = Q₂ d v / a ^ 2)

include hsq h₀₁ in
noncomputable def orient_one (hQ : ∀ d v, Q₁ d v = Q₀ d v) :
    ∃ ε : Family (ZMod 2), ∀ d v,
      chiOne (corrected D ε) d v = Q₀ d v / a := by
  apply exists_correct_one
  intro d v
  rw [one_square D Q₀ Q₁ a hsq h₀₁, hQ, div_pow]
  ring

include hsq h₀₁ h₁₂ in
noncomputable def orient_two (ha : a ≠ 0) (hQ : ∀ d v, Q₂ d v = Q₀ d v) :
    ∃ ε : Family (ZMod 2), ∀ d v,
      chiTwo (corrected D ε) d v = Q₀ d v / a ^ 4 := by
  apply exists_correct_two
  intro d v
  rw [two_square D Q₀ Q₁ Q₂ a hsq h₀₁ h₁₂ ha, hQ, div_pow]
  ring

include hsq h₀₁ h₁₂ in
noncomputable def orient_three (ha : a ≠ 0) (R : Family L)
    (hQ : ∀ d v, Q₀ d v * Q₁ d v * Q₂ d v = R d v ^ 2) :
    ∃ ε : Family (ZMod 2), ∀ d v,
      chiThree (corrected D ε) d v = R d v / a ^ 5 := by
  apply exists_correct_three
  intro d v
  rw [three_square D Q₀ Q₁ Q₂ a hsq h₀₁ h₁₂ ha, hQ, div_pow]
  ring

include hsq h₀₁ in
noncomputable def orient_co (ha : a ≠ 0) (T : Family L)
    (hQ : ∀ d v i, Q₀ d v = (T (d + 1) (Fin.snoc v i) / 3) ^ 2 *
      Q₁ (d + 1) (Fin.snoc v i))
    (hQ₀ : ∀ d v, Q₀ d v ≠ 0) :
    ∃ ε : Family (ZMod 2), ∀ d v i,
      chiCo (corrected D ε) d v i = 3 / (a * T (d + 1) (Fin.snoc v i)) := by
  apply exists_correct_co
  intro d v i
  have hT : T (d + 1) (Fin.snoc v i) ≠ 0 := by
    intro h
    have := hQ d v i
    rw [h] at this
    have : Q₀ d v = 0 := by simpa using this
    exact hQ₀ d v this
  have hQ₁ : Q₁ (d + 1) (Fin.snoc v i) ≠ 0 := by
    intro h
    have := hQ d v i
    rw [h, mul_zero] at this
    exact hQ₀ d v this
  rw [co_square D Q₀ Q₁ a hsq h₀₁, hQ d v i]
  field_simp
  <;> ring

end

end PCFCovariantSquares

namespace PCFCovariantLayers
open PCFTree PCFSectionProducts PCFOrientationCorrection
open scoped Classical BigOperators

def wordSnoc (d : ℕ) : Word (d + 1) ≃ Word d × Fin 3 where
  toFun w := (Fin.init w, w (Fin.last d))
  invFun p := Fin.snoc p.1 p.2
  left_inv w := Fin.snoc_init_self w
  right_inv p := by simp only [Fin.init_snoc, Fin.snoc_last]

noncomputable def prod_word_succ {L : Type*} [CommMonoid L] (d : ℕ) (F : Word (d + 1) → L) :
    (∏ w, F w) = ∏ v : Word d, ∏ i : Fin 3, F (Fin.snoc v i) := by
  calc
    (∏ w, F w) = ∏ p : Word d × Fin 3, F ((wordSnoc d).symm p) :=
      (Equiv.prod_comp (wordSnoc d).symm F).symm
    _ = ∏ v : Word d, ∏ i : Fin 3, F (Fin.snoc v i) := by
      rw [Fintype.prod_prod_type]
      rfl

noncomputable def append_empty {d : ℕ} (v : Word d) (w : Word 0) : Fin.append v w = v := by
  funext i
  exact Fin.append_left v w i

def restrictFamily {L : Type*} (D : Family L) (n : ℕ) : ∀ a : Fin n, Word a.val → L :=
  fun a => D a.val

section
variable {L : Type*} [Field L] (D : Family L) {n d : ℕ} (v : Word d)

noncomputable def layer_zero (h : d + 0 < n) :
    layerProduct (restrictFamily D n) v 0 h = D d v := by
  simp [layerProduct, restrictFamily, append_empty]

noncomputable def layer_one (h : d + 1 < n) :
    layerProduct (restrictFamily D n) v 1 h = children D d v := by
  unfold layerProduct restrictFamily children
  rw [prod_word_succ]
  simp only [Fin.append_snoc, append_empty, Fintype.prod_unique]

noncomputable def layer_two (h : d + 2 < n) :
    layerProduct (restrictFamily D n) v 2 h = grandchildren D d v := by
  unfold layerProduct restrictFamily grandchildren
  rw [prod_word_succ]
  simp_rw [prod_word_succ]
  simp only [Fin.append_snoc, append_empty, Fintype.prod_unique]

noncomputable def one_layers (h : d + 2 ≤ n) :
    layerProduct (restrictFamily D n) v 0 (by omega) *
      layerProduct (restrictFamily D n) v 1 (by omega) = chiOne D d v := by
  rw [layer_zero, layer_one]
  rfl

noncomputable def two_layers (h : d + 3 ≤ n) :
    layerProduct (restrictFamily D n) v 0 (by omega) *
      layerProduct (restrictFamily D n) v 2 (by omega) = chiTwo D d v := by
  rw [layer_zero, layer_two]
  rfl

noncomputable def three_layers (h : d + 3 ≤ n) :
    layerProduct (restrictFamily D n) v 0 (by omega) *
      layerProduct (restrictFamily D n) v 1 (by omega) *
        layerProduct (restrictFamily D n) v 2 (by omega) = chiThree D d v := by
  rw [layer_zero, layer_one, layer_two]
  rfl

noncomputable def co_layers (h : d + 3 ≤ n) (i : Fin 3) :
    layerProduct (restrictFamily D n) (Fin.snoc v i) 1 (by omega) /
      layerProduct (restrictFamily D n) v 0 (by omega) = chiCo D d v i := by
  rw [layer_one, layer_zero]
  rfl

end

end PCFCovariantLayers

namespace PCFIntrinsicUpper
open PCFTree PCFSectionProducts PCFOrientationCorrection PCFCovariantLayers
open PCFIntrinsicOrientations PCFCovariantSigns
open OMA.S_arxiv_2502_16202 (ModelClass)
open scoped Classical

def Covariants {L : Type*} [Field L] (c : ModelClass) (D X : Family L)
    (R : L → L) (S : L → L → L) : Prop :=
  match c with
  | .lengthOne => ∀ d v, chiOne D d v = R (X d v)
  | .lengthTwo => ∀ d v, chiTwo D d v = R (X d v)
  | .coCritical => ∀ d v i, chiCo D d v i = S (X d v) (X (d + 1) (Fin.snoc v i))
  | .lengthThree => ∀ d v, chiThree D d v = R (X d v)

section
variable {K L : Type*} [Field K] [Field L] [CharZero L] [Algebra K L]
variable {n : ℕ} (g : Aut n) (σ : L ≃ₐ[K] L)
variable (D X : Family L) (R : L → L) (S : L → L → L)
variable (hD : ∀ (a : Fin n) (v : Word a.val),
  σ (D a.val v) = intUnitCast L (Equiv.Perm.sign
    (localPerm g (Nat.succ_le_of_lt a.isLt) v)) *
      D a.val (atLevel g a.val (by omega) v))
variable (hnz : ∀ d v, D d v ≠ 0)
variable (hX : ∀ d (hd : d ≤ n) (v : Word d),
  σ (X d v) = X d (atLevel g d hd v))
variable (hR : ∀ x, σ (R x) = R (σ x))
variable (hS : ∀ x y, σ (S x y) = S (σ x) (σ y))

include hD hnz hX hR hS

noncomputable def modelSigns_of_covariants (c : ModelClass) (hc : Covariants c D X R S) :
    OMA.S_arxiv_2502_16202.ModelSigns c (readPortrait g) := by
  apply modelSigns_of_invariant g σ (restrictFamily D n) hD
    (fun a v => hnz a.val v) c
  cases c
  · intro d hd v
    rw [one_layers D v hd, one_layers D (atLevel g d (by omega) v) hd]
    rw [show chiOne D d v = R (X d v) from hc d v]
    rw [show chiOne D d (atLevel g d (by omega) v) =
      R (X d (atLevel g d (by omega) v)) from hc d _]
    rw [hR, hX d (by omega)]
  · intro d hd v
    rw [two_layers D v hd, two_layers D (atLevel g d (by omega) v) hd]
    rw [show chiTwo D d v = R (X d v) from hc d v]
    rw [show chiTwo D d (atLevel g d (by omega) v) =
      R (X d (atLevel g d (by omega) v)) from hc d _]
    rw [hR, hX d (by omega)]
  · intro d hd v i
    change σ (layerProduct (restrictFamily D n) (Fin.append v (fun _ : Fin 1 => i))
      1 (by omega) / layerProduct (restrictFamily D n) v 0 (by omega)) = _
    simp only [Fin.append_right_eq_snoc]
    rw [action_on_snoc]
    rw [co_layers D v hd,
      co_layers D (atLevel g d (by omega) v) hd]
    rw [show chiCo D d v i = S (X d v) (X (d + 1) (Fin.snoc v i)) from hc d v i]
    rw [show chiCo D d (atLevel g d (by omega) v)
        (localPerm g (by omega) v i) =
      S (X d (atLevel g d (by omega) v))
        (X (d + 1) (Fin.snoc (atLevel g d (by omega) v)
          (localPerm g (by omega) v i))) from hc d _ _]
    rw [hS, hX d (by omega), hX (d + 1) (by omega), action_on_snoc]
  · intro d hd v
    rw [three_layers D v hd, three_layers D (atLevel g d (by omega) v) hd]
    rw [show chiThree D d v = R (X d v) from hc d v]
    rw [show chiThree D d (atLevel g d (by omega) v) =
      R (X d (atLevel g d (by omega) v)) from hc d _]
    rw [hR, hX d (by omega)]

end

end PCFIntrinsicUpper

namespace PCFCovariantPullback
open Polynomial PCFTree PCFRootTree PCFSectionProducts PCFOrientationCorrection PCFCovariantLayers
open PCFIntrinsicUpper PCFRootVandermonde
open OMA.S_arxiv_2502_16202 (ModelClass)
open scoped Classical

section
variable {L : Type*} [Field L]

noncomputable def layer_pullback {n d : ℕ} (D E : Family L) (a : Aut n)
    (hD : ∀ (b : Fin n) (w : Word b.val),
      D b.val w = E b.val (atLevel a b.val (by omega) w))
    (v : Word d) (j : ℕ) (hj : d + j < n) :
    layerProduct (restrictFamily D n) v j hj =
      layerProduct (restrictFamily E n) (atLevel a d (by omega) v) j hj := by
  calc
    layerProduct (restrictFamily D n) v j hj =
        layerProduct (fun b w => (restrictFamily E n) b (atLevel a b.val (by omega) w)) v j hj := by
      unfold layerProduct
      apply Finset.prod_congr rfl
      intro w _
      exact hD ⟨d + j, hj⟩ (Fin.append v w)
    _ = _ := layerProduct_pullback a (restrictFamily E n) v j hj

noncomputable def covariants_pullback (c : ModelClass) (D E X Y : Family L)
    (R : L → L) (S : L → L → L) (A : ∀ n, Aut n)
    (hD : ∀ n (b : Fin n) (w : Word b.val),
      D b.val w = E b.val (atLevel (A n) b.val (by omega) w))
    (hX : ∀ n d (hd : d ≤ n) (w : Word d),
      X d w = Y d (atLevel (A n) d hd w))
    (hc : Covariants c E Y R S) : Covariants c D X R S := by
  cases c
  · intro d v
    let a := A (d + 3)
    calc
      chiOne D d v = layerProduct (restrictFamily D (d + 3)) v 0 (by omega) *
          layerProduct (restrictFamily D (d + 3)) v 1 (by omega) :=
        (one_layers D v (by omega)).symm
      _ = layerProduct (restrictFamily E (d + 3)) (atLevel a d (by omega) v) 0 (by omega) *
          layerProduct (restrictFamily E (d + 3)) (atLevel a d (by omega) v) 1 (by omega) := by
        rw [layer_pullback D E a (hD _), layer_pullback D E a (hD _)]
      _ = chiOne E d (atLevel a d (by omega) v) := one_layers E _ (by omega)
      _ = R (Y d (atLevel a d (by omega) v)) := hc d _
      _ = R (X d v) := congrArg R (hX (d + 3) d (by omega) v).symm
  · intro d v
    let a := A (d + 3)
    calc
      chiTwo D d v = layerProduct (restrictFamily D (d + 3)) v 0 (by omega) *
          layerProduct (restrictFamily D (d + 3)) v 2 (by omega) :=
        (two_layers D v (by omega)).symm
      _ = layerProduct (restrictFamily E (d + 3)) (atLevel a d (by omega) v) 0 (by omega) *
          layerProduct (restrictFamily E (d + 3)) (atLevel a d (by omega) v) 2 (by omega) := by
        rw [layer_pullback D E a (hD _), layer_pullback D E a (hD _)]
      _ = chiTwo E d (atLevel a d (by omega) v) := two_layers E _ (by omega)
      _ = R (Y d (atLevel a d (by omega) v)) := hc d _
      _ = R (X d v) := congrArg R (hX (d + 3) d (by omega) v).symm
  · intro d v i
    let a := A (d + 3)
    let w : Word (d + 1) := Fin.snoc v i
    let j : Fin 3 := localPerm a (by omega) v i
    have hw : atLevel a (d + 1) (by omega) w = Fin.snoc (atLevel a d (by omega) v) j :=
      action_on_snoc a (by omega) v i
    calc
      chiCo D d v i = layerProduct (restrictFamily D (d + 3)) w 1 (by omega) /
          layerProduct (restrictFamily D (d + 3)) v 0 (by omega) :=
        (co_layers D v (by omega) i).symm
      _ = layerProduct (restrictFamily E (d + 3)) (atLevel a (d + 1) (by omega) w) 1 (by omega) /
          layerProduct (restrictFamily E (d + 3)) (atLevel a d (by omega) v) 0 (by omega) := by
        rw [layer_pullback D E a (hD _), layer_pullback D E a (hD _)]
      _ = chiCo E d (atLevel a d (by omega) v) j := by
        rw [hw]
        exact co_layers E _ (by omega) j
      _ = S (Y d (atLevel a d (by omega) v))
          (Y (d + 1) (Fin.snoc (atLevel a d (by omega) v) j)) := hc d _ j
      _ = S (X d v) (X (d + 1) w) := by
        rw [← hw]
        exact congrArg₂ S (hX (d + 3) d (by omega) v).symm
          (hX (d + 3) (d + 1) (by omega) w).symm
  · intro d v
    let a := A (d + 3)
    calc
      chiThree D d v = layerProduct (restrictFamily D (d + 3)) v 0 (by omega) *
          layerProduct (restrictFamily D (d + 3)) v 1 (by omega) *
            layerProduct (restrictFamily D (d + 3)) v 2 (by omega) :=
        (three_layers D v (by omega)).symm
      _ = layerProduct (restrictFamily E (d + 3)) (atLevel a d (by omega) v) 0 (by omega) *
          layerProduct (restrictFamily E (d + 3)) (atLevel a d (by omega) v) 1 (by omega) *
            layerProduct (restrictFamily E (d + 3)) (atLevel a d (by omega) v) 2 (by omega) := by
        rw [layer_pullback D E a (hD _), layer_pullback D E a (hD _),
          layer_pullback D E a (hD _)]
      _ = chiThree E d (atLevel a d (by omega) v) := three_layers E _ (by omega)
      _ = R (Y d (atLevel a d (by omega) v)) := hc d _
      _ = R (X d v) := congrArg R (hX (d + 3) d (by omega) v).symm

end

noncomputable def oriented_covariants {K L : Type*} [Field K] [Field L] [Algebra K L]
    (P : K[X]) (t a z : K) (E : Orders (L := L) P t)
    (ε : Family (ZMod 2)) (c : ModelClass) (R : L → L) (S : L → L → L)
    (hc : Covariants c (corrected (delta P t a z E) ε)
      (valueAt (P.map (algebraMap K L)).eval (algebraMap K L t) E) R S) :
    Covariants c (delta P t a z (orientedOrders P t E ε))
      (valueAt (P.map (algebraMap K L)).eval (algebraMap K L t)
        (orientedOrders P t E ε)) R S := by
  let f := (P.map (algebraMap K L)).eval
  let p := algebraMap K L t
  let F := orientedOrders P t E ε
  apply covariants_pullback c (delta P t a z F) (corrected (delta P t a z E) ε)
    (valueAt f p F) (valueAt f p E) R S
    (fun n => betweenLabels f p F E n) ?_ ?_ hc
  · intro n b v
    simpa only [F, f, p, corrected, atLevel, betweenLabels, Equiv.trans_apply] using
      delta_oriented P t a z E ε b.val v
  · intro n d hd v
    exact valueAt_betweenLabels f p F E n d hd v

end PCFCovariantPullback

namespace PCFModelCovariants
open PCFTree PCFCubicAlgebra PCFModelData PCFOrientationCorrection
open PCFCovariantSquares PCFIntrinsicUpper
open OMA.S_arxiv_2502_16202 (ModelClass)
open scoped Classical BigOperators

def postProduct {L : Type*} [Field L] (x : L) : L :=
  (x - 1 / 2) * (x - 1) * (x - 3 / 2)

def modelR {L : Type*} [Field L] (i : Fin 9) (x : L) : L :=
  match classOf i with
  | .lengthOne => evalQuad (modelQ₀ i) x / (modelCubic i).a
  | .lengthTwo => evalQuad (modelQ₀ i) x / (modelCubic i).a ^ 4
  | .coCritical => 0
  | .lengthThree => postProduct x / (modelCubic (K := L) i).a ^ 5

def modelS {L : Type*} [Field L] (i : Fin 9) (_x y : L) : L :=
  3 / ((modelCubic i).a * derivativeCubic (modelCubic i) y)

noncomputable def one_quad {L : Type*} [Field L] (i : Fin 9) (h : classOf i = .lengthOne) :
    modelQ₁ (K := L) i = modelQ₀ i := by
  fin_cases i <;> simp_all [classOf, modelQ₀, modelQ₁]

noncomputable def two_quad {L : Type*} [Field L] (i : Fin 9) (h : classOf i = .lengthTwo) :
    modelQ₂ (K := L) i = modelQ₀ i := by
  fin_cases i <;> simp_all [classOf, modelQ₀, modelQ₂]

noncomputable def co_relation {L : Type*} [Field L] [CharZero L] (i : Fin 9)
    (h : classOf i = .coCritical) (x : L) :
    evalQuad (modelQ₀ i) (evalCubic (modelCubic i) x) =
      (derivativeCubic (modelCubic i) x / 3) ^ 2 * evalQuad (modelQ₁ i) x := by
  fin_cases i <;> try (simp [classOf] at h)
  · exact model_cocritical_rational x
  · exact model_cocritical_quadratic x

noncomputable def three_square {L : Type*} [Field L] [CharZero L] (i : Fin 9)
    (h : classOf i = .lengthThree) (x : L) :
    evalQuad (modelQ₀ i) x * evalQuad (modelQ₁ i) x * evalQuad (modelQ₂ i) x =
      postProduct x ^ 2 := by
  fin_cases i <;> try (simp [classOf] at h)
  convert model_lengthThree_square (K := L) x using 1 <;>
    norm_num [postProduct, modelQ₀, modelQ₁, modelQ₂]

noncomputable def exists_corrected_covariants {L : Type*} [Field L] [CharZero L]
    (i : Fin 9) (D X : Family L)
    (hsq : ∀ d v, D d v ^ 2 = evalQuad (modelQ₀ i) (X d v))
    (hnz : ∀ d v, D d v ≠ 0)
    (h₀₁ : ∀ d v, (∏ j : Fin 3, evalQuad (modelQ₀ i) (X (d + 1) (Fin.snoc v j))) =
      evalQuad (modelQ₁ i) (X d v) / (modelCubic (K := L) i).a ^ 2)
    (h₁₂ : ∀ d v, (∏ j : Fin 3, evalQuad (modelQ₁ i) (X (d + 1) (Fin.snoc v j))) =
      evalQuad (modelQ₂ i) (X d v) / (modelCubic (K := L) i).a ^ 2)
    (hparent : ∀ d v j, evalCubic (modelCubic i) (X (d + 1) (Fin.snoc v j)) = X d v) :
    ∃ ε : Family (ZMod 2),
      Covariants (classOf i) (corrected D ε) X (modelR i) (modelS i) := by
  let Q₀ : Family L := fun d v => evalQuad (modelQ₀ i) (X d v)
  let Q₁ : Family L := fun d v => evalQuad (modelQ₁ i) (X d v)
  let Q₂ : Family L := fun d v => evalQuad (modelQ₂ i) (X d v)
  let a := (modelCubic (K := L) i).a
  have ha : a ≠ 0 := model_leading_nonzero i
  cases hc : classOf i
  · obtain ⟨ε, hε⟩ := orient_one D Q₀ Q₁ a hsq h₀₁ (by
      intro d v
      change evalQuad (modelQ₁ i) (X d v) = evalQuad (modelQ₀ i) (X d v)
      rw [one_quad i hc])
    refine ⟨ε, ?_⟩
    change ∀ d v, chiOne (corrected D ε) d v = modelR i (X d v)
    simpa only [modelR, hc, Q₀, a] using hε
  · obtain ⟨ε, hε⟩ := orient_two D Q₀ Q₁ Q₂ a hsq h₀₁ h₁₂ ha (by
      intro d v
      change evalQuad (modelQ₂ i) (X d v) = evalQuad (modelQ₀ i) (X d v)
      rw [two_quad i hc])
    refine ⟨ε, ?_⟩
    change ∀ d v, chiTwo (corrected D ε) d v = modelR i (X d v)
    simpa only [modelR, hc, Q₀, a] using hε
  · let T : Family L := fun d v => derivativeCubic (modelCubic i) (X d v)
    have hQ : ∀ d v j, Q₀ d v = (T (d + 1) (Fin.snoc v j) / 3) ^ 2 *
        Q₁ (d + 1) (Fin.snoc v j) := by
      intro d v j
      change evalQuad (modelQ₀ i) (X d v) = _
      rw [← hparent d v j]
      exact co_relation i hc _
    have hQ₀ : ∀ d v, Q₀ d v ≠ 0 := by
      intro d v
      change evalQuad (modelQ₀ i) (X d v) ≠ 0
      rw [← hsq d v]
      exact pow_ne_zero 2 (hnz d v)
    obtain ⟨ε, hε⟩ := orient_co D Q₀ Q₁ a hsq h₀₁ ha T hQ hQ₀
    refine ⟨ε, ?_⟩
    change ∀ d v j, chiCo (corrected D ε) d v j =
      modelS i (X d v) (X (d + 1) (Fin.snoc v j))
    simpa only [modelS, T, a] using hε
  · obtain ⟨ε, hε⟩ := orient_three D Q₀ Q₁ Q₂ a hsq h₀₁ h₁₂ ha
      (fun d v => postProduct (X d v)) (by
        intro d v
        exact three_square i hc (X d v))
    refine ⟨ε, ?_⟩
    change ∀ d v, chiThree (corrected D ε) d v = modelR i (X d v)
    simpa only [modelR, hc, a] using hε

noncomputable def map_modelR {K L : Type*} [Field K] [Field L] [CharZero L] [Algebra K L]
    (i : Fin 9) (σ : L ≃ₐ[K] L) (x : L) : σ (modelR i x) = modelR i (σ x) := by
  fin_cases i <;> simp [modelR, classOf, modelCubic, modelQ₀, evalQuad, postProduct, map_ofNat]

noncomputable def map_modelS {K L : Type*} [Field K] [Field L] [CharZero L] [Algebra K L]
    (i : Fin 9) (σ : L ≃ₐ[K] L) (x y : L) :
    σ (modelS i x y) = modelS i (σ x) (σ y) := by
  fin_cases i <;> simp [modelS, modelCubic, derivativeCubic, map_ofNat]

end PCFModelCovariants

namespace PCFRationalGeometry
open Polynomial PCFCubicAlgebra
open scoped Classical

def rationalIndices : Fin 7 → Fin 9 := (fun i => match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 3
  | 4 => 4
  | 5 => 6
  | _ => 8)

def rationalCubic {K : Type*} [Field K] (i : Fin 7) : Cubic K := modelCubic (rationalIndices i)

def value {K : Type*} [Field K] (i : Fin 7) (x : K) : K := evalCubic (rationalCubic (K := K) i) x

noncomputable def post {K : Type*} [Field K] : Fin 7 → Finset K :=
  (fun i => match i.val with
  | 0 => {0, 1}
  | 1 => {1, 3 / 2}
  | 2 => {0, 1}
  | 3 => {0, -1 / 2}
  | 4 => {-1 / 2, 0, 1 / 2}
  | 5 => {-1, -1 / 2, 3 / 2}
  | _ => {1 / 2, 1, 3 / 2})

noncomputable def critical_iff_of_coeffs {K : Type*} [Field K] [CharZero K] (P : Cubic K)
    (ha : P.a ≠ 0) (hc : P.c = 0) (hb : 2 * P.b = -3 * P.a) (x : K) :
    derivativeCubic P x = 0 ↔ x = 0 ∨ x = 1 := by
  have hpoly : derivativeCubic P x = 3 * P.a * x * (x - 1) := by
    dsimp only [derivativeCubic]
    rw [hc]
    linear_combination x * hb
  rw [hpoly]
  have h3 : (3 : K) ≠ 0 := by norm_num
  simp only [mul_eq_zero, h3, ha, false_or, sub_eq_zero]

noncomputable def rational_coeffs {K : Type*} [Field K] [CharZero K] (i : Fin 7) :
    (rationalCubic (K := K) i).c = 0 ∧
      2 * (rationalCubic (K := K) i).b = -3 * (rationalCubic (K := K) i).a := by
  fin_cases i <;> norm_num [rationalCubic, rationalIndices, modelCubic]

noncomputable def critical_iff {K : Type*} [Field K] [CharZero K] (i : Fin 7) (x : K) :
    derivativeCubic (rationalCubic (K := K) i) x = 0 ↔ x = 0 ∨ x = 1 :=
  critical_iff_of_coeffs (rationalCubic (K := K) i) (model_leading_nonzero (rationalIndices i))
    (rational_coeffs i).1 (rational_coeffs i).2 x

noncomputable def critical_values_mem {K : Type*} [Field K] [CharZero K] (i : Fin 7) :
    value (K := K) i 0 ∈ post (K := K) i ∧ value (K := K) i 1 ∈ post (K := K) i := by
  fin_cases i <;> norm_num [value, rationalCubic, rationalIndices, modelCubic, evalCubic, post]

noncomputable def post_stable {K : Type*} [Field K] [CharZero K] (i : Fin 7) :
    ∀ x ∈ post (K := K) i, value (K := K) i x ∈ post (K := K) i := by
  fin_cases i
  · intro x hx
    norm_num [post] at hx
    rcases hx with rfl | rfl
    all_goals norm_num [value, rationalCubic, rationalIndices, modelCubic, evalCubic, post]
  · intro x hx
    norm_num [post] at hx
    rcases hx with rfl | rfl
    all_goals norm_num [value, rationalCubic, rationalIndices, modelCubic, evalCubic, post]
  · intro x hx
    norm_num [post] at hx
    rcases hx with rfl | rfl
    all_goals norm_num [value, rationalCubic, rationalIndices, modelCubic, evalCubic, post]
  · intro x hx
    norm_num [post] at hx
    rcases hx with rfl | rfl
    all_goals norm_num [value, rationalCubic, rationalIndices, modelCubic, evalCubic, post]
  · intro x hx
    norm_num [post] at hx
    rcases hx with rfl | rfl | rfl
    all_goals norm_num [value, rationalCubic, rationalIndices, modelCubic, evalCubic, post]
  · intro x hx
    norm_num [post] at hx
    rcases hx with rfl | rfl | rfl
    all_goals norm_num [value, rationalCubic, rationalIndices, modelCubic, evalCubic, post]
  · intro x hx
    norm_num [post] at hx
    rcases hx with rfl | rfl | rfl
    all_goals norm_num [value, rationalCubic, rationalIndices, modelCubic, evalCubic, post]

def firstPoint {K : Type*} [Field K] : Fin 4 → K := (fun i => match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | _ => 0)
def firstThird {K : Type*} [Field K] : Fin 4 → K := (fun i => match i.val with
  | 0 => 3 / 2
  | 1 => -1 / 2
  | 2 => 3 / 2
  | _ => 3 / 2)

noncomputable def first_configuration {K : Type*} [Field K] [CharZero K] (i : Fin 4) :
    (firstPoint (K := K) i = 0 ∨ firstPoint (K := K) i = 1) ∧
    (firstPoint (K := K) i = value (K := K) (Fin.castAdd 3 i) 0 ∨ firstPoint (K := K) i = value (K := K) (Fin.castAdd 3 i) 1) ∧
    firstThird (K := K) i ∉ post (K := K) (Fin.castAdd 3 i) := by
  fin_cases i <;> norm_num [firstPoint, firstThird, value, rationalCubic,
    rationalIndices, modelCubic, evalCubic, post]

def otherIndex (i : Fin 3) : Fin 7 := Fin.natAdd 4 i
def otherPoint {K : Type*} [Field K] : Fin 3 → K := (fun i => match i.val with
  | 0 => 0
  | 1 => 3 / 2
  | _ => 1)
def otherPreimage {K : Type*} [Field K] : Fin 3 → K := (fun i => match i.val with
  | 0 => 1 / 2
  | 1 => -1
  | _ => 1 / 2)

noncomputable def other_configuration {K : Type*} [Field K] [CharZero K] (i : Fin 3) :
    let j := otherIndex i
    let a : K := otherPreimage (K := K) i
    let b : K := otherPoint (K := K) i
    a ∈ post (K := K) j ∧ value (K := K) j a = b ∧
    (a = value (K := K) j 0 ∨ a = value (K := K) j 1) ∧ a ≠ 0 ∧ a ≠ 1 ∧
    b ≠ value (K := K) j 0 ∧ b ≠ value (K := K) j 1 := by
  fin_cases i <;> norm_num [otherIndex, otherPoint, otherPreimage, value,
    rationalCubic, rationalIndices, modelCubic, evalCubic, post]

noncomputable def other_unique_preimage {K : Type*} [Field K] [CharZero K] (i : Fin 3) :
    ∀ x ∈ post (K := K) (otherIndex i), value (K := K) (otherIndex i) x = otherPoint (K := K) i →
      x = otherPreimage (K := K) i := by
  fin_cases i
  · intro x hx hv
    norm_num [post, otherIndex] at hx
    rcases hx with rfl | rfl | rfl
    all_goals norm_num [value, rationalCubic, rationalIndices, modelCubic, evalCubic, otherIndex, otherPoint, otherPreimage] at hv <;> norm_num [value, rationalCubic, rationalIndices, modelCubic, evalCubic, otherIndex, otherPoint, otherPreimage]
  · intro x hx hv
    norm_num [post, otherIndex] at hx
    rcases hx with rfl | rfl | rfl
    all_goals norm_num [value, rationalCubic, rationalIndices, modelCubic, evalCubic, otherIndex, otherPoint, otherPreimage] at hv <;> norm_num [value, rationalCubic, rationalIndices, modelCubic, evalCubic, otherIndex, otherPoint, otherPreimage]
  · intro x hx hv
    norm_num [post, otherIndex] at hx
    rcases hx with rfl | rfl | rfl
    all_goals norm_num [value, rationalCubic, rationalIndices, modelCubic, evalCubic, otherIndex, otherPoint, otherPreimage] at hv <;> norm_num [value, rationalCubic, rationalIndices, modelCubic, evalCubic, otherIndex, otherPoint, otherPreimage]

def middleIndex : Fin 2 → Fin 3 := (fun i => match i.val with
  | 0 => 0
  | _ => 2)
def middleThird {K : Type*} [Field K] : Fin 2 → K := (fun i => match i.val with
  | 0 => 3 / 2
  | _ => -1 / 2)

noncomputable def middle_configuration {K : Type*} [Field K] [CharZero K] (i : Fin 2) :
    let j := otherIndex (middleIndex i)
    (otherPoint (K := K) (middleIndex i) = 0 ∨ otherPoint (K := K) (middleIndex i) = 1) ∧
      middleThird (K := K) i ∉ post (K := K) j := by
  fin_cases i <;> norm_num [otherIndex, middleIndex, otherPoint, middleThird, post]

noncomputable def middle_factor {K : Type*} [Field K] [CharZero K] (i : Fin 2) :
    let j := otherIndex (middleIndex i)
    let P := rationalCubic (K := K) j
    let b : K := otherPoint (K := K) (middleIndex i)
    P.toPoly - C (evalCubic P b) = C P.a * (X - C b) ^ 2 * (X - C (middleThird (K := K) i)) := by
  apply Polynomial.funext
  intro x
  fin_cases i <;> norm_num [rationalCubic, rationalIndices, modelCubic, Cubic.toPoly,
    evalCubic, otherIndex, middleIndex, otherPoint, middleThird] <;> ring

end PCFRationalGeometry

namespace PCFConfig
open Polynomial PCFCubicAlgebra PCFRationalGeometry
open scoped Classical

def CriticalValue {K : Type*} [Field K] (P : K[X]) (p : K) : Prop :=
  ∃ q, P.derivative.eval q = 0 ∧ P.eval q = p

noncomputable def critical_values_of_two {K : Type*} [Field K] (P : K[X]) (a b p : K)
    (hc : ∀ q, P.derivative.eval q = 0 ↔ q = a ∨ q = b) :
    CriticalValue P p ↔ p = P.eval a ∨ p = P.eval b := by
  constructor
  · rintro ⟨q, hq, hqp⟩
    rcases (hc q).mp hq with rfl | rfl
    · exact Or.inl hqp.symm
    · exact Or.inr hqp.symm
  · rintro (hp | hp)
    · exact ⟨a, (hc a).mpr (Or.inl rfl), hp.symm⟩
    · exact ⟨b, (hc b).mpr (Or.inr rfl), hp.symm⟩

noncomputable def eval_rational {K : Type*} [Field K] (i : Fin 7) (x : K) :
    (rationalCubic (K := K) i).toPoly.eval x = value i x := eval_toPoly _ _

noncomputable def rational_critical_values {K : Type*} [Field K] [CharZero K] (i : Fin 7) (p : K) :
    CriticalValue (rationalCubic (K := K) i).toPoly p ↔ p = value i 0 ∨ p = value i 1 := by
  rw [critical_values_of_two _ 0 1 p (by
    intro q
    rw [eval_derivative_toPoly]
    exact critical_iff i q), eval_rational, eval_rational]

noncomputable def rational_simple {K : Type*} [Field K] [CharZero K] (i : Fin 7) (x : K)
    (hx : (rationalCubic (K := K) i).toPoly.derivative.eval x = 0) :
    (rationalCubic (K := K) i).toPoly.derivative.derivative.eval x ≠ 0 := by
  rw [eval_derivative_toPoly] at hx
  rcases (critical_iff i x).mp hx with rfl | rfl <;> fin_cases i <;>
    norm_num [rationalCubic, rationalIndices, modelCubic, Cubic.toPoly]

noncomputable def rational_first_data {K : Type*} [Field K] [CharZero K] (i : Fin 4) :
    let j := Fin.castAdd 3 i
    let f := (rationalCubic (K := K) j).toPoly
    let q := firstPoint (K := K) i
    let r := firstThird (K := K) i
    f.derivative.eval q = 0 ∧ CriticalValue f q ∧
      f.eval r = f.eval q ∧ f.derivative.eval r ≠ 0 := by
  obtain ⟨hq, hqcv, hr⟩ := first_configuration (K := K) i
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eval_derivative_toPoly]
    exact (critical_iff _ _).mpr hq
  · exact (rational_critical_values _ _).mpr hqcv
  · fin_cases i <;> norm_num [rationalCubic, rationalIndices, modelCubic,
      Cubic.toPoly, firstPoint, firstThird]
  · fin_cases i <;> norm_num [rationalCubic, rationalIndices, modelCubic,
      Cubic.toPoly, firstPoint, firstThird]

noncomputable def rational_other_data {K : Type*} [Field K] [CharZero K] (i : Fin 3) :
    let j := otherIndex i
    let f := (rationalCubic (K := K) j).toPoly
    let b := otherPoint (K := K) i
    let a := otherPreimage (K := K) i
    ¬ CriticalValue f b ∧ f.eval a = b ∧
      ∀ q, f.eval q = b → (CriticalValue f q ↔ q = a) := by
  obtain ⟨hapost, hab, hacv, ha0, ha1, hb0, hb1⟩ := other_configuration (K := K) i
  refine ⟨?_, ?_, ?_⟩
  · rw [rational_critical_values]
    exact not_or.mpr ⟨hb0, hb1⟩
  · rw [eval_rational]
    exact hab
  · intro q hq
    constructor
    · intro hcv
      have hqpost : q ∈ post (K := K) (otherIndex i) := by
        rcases (rational_critical_values _ _).mp hcv with h | h
        · rw [h]
          exact (critical_values_mem _).1
        · rw [h]
          exact (critical_values_mem _).2
      exact other_unique_preimage i q hqpost (by rwa [eval_rational] at hq)
    · intro heq
      rw [heq]
      exact (rational_critical_values _ _).mpr hacv

noncomputable def factor_two_preimages {K : Type*} [Field K] (f : K[X]) (c b r a : K) (ha : a ≠ 0)
    (hf : f - C c = C a * (X - C b) ^ 2 * (X - C r)) :
    ∀ q, f.eval q = c → q = b ∨ q = r := by
  intro q hq
  have h := congrArg (Polynomial.eval q) hf
  simp only [Polynomial.eval_sub, Polynomial.eval_C, hq, sub_self, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X] at h
  have hp : a * (q - b) ^ 2 * (q - r) = 0 := h.symm
  simpa only [mul_eq_zero, ha, false_or, pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0),
    sub_eq_zero] using hp

noncomputable def rational_middle_data {K : Type*} [Field K] [CharZero K] (i : Fin 2) :
    let j := otherIndex (middleIndex i)
    let f := (rationalCubic (K := K) j).toPoly
    let b := otherPoint (K := K) (middleIndex i)
    let r := middleThird (K := K) i
    f.derivative.eval b = 0 ∧ f.eval r = f.eval b ∧
      f.derivative.eval r ≠ 0 ∧ ¬ CriticalValue f r ∧
        ∀ q, f.eval q = f.eval b → q = b ∨ q = r := by
  obtain ⟨hb, hrpost⟩ := middle_configuration (K := K) i
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [eval_derivative_toPoly]
    exact (critical_iff _ _).mpr hb
  · fin_cases i <;> norm_num [rationalCubic, rationalIndices, modelCubic, Cubic.toPoly,
      otherIndex, middleIndex, otherPoint, middleThird]
  · fin_cases i <;> norm_num [rationalCubic, rationalIndices, modelCubic, Cubic.toPoly,
      otherIndex, middleIndex, otherPoint, middleThird]
  · intro hcv
    apply hrpost
    rcases (rational_critical_values _ _).mp hcv with h | h
    · rw [h]
      exact (critical_values_mem _).1
    · rw [h]
      exact (critical_values_mem _).2
  · apply factor_two_preimages _ _ _ _ _
      (model_leading_nonzero (rationalIndices (otherIndex (middleIndex i))))
    simpa only [eval_toPoly, value, rationalCubic] using middle_factor (K := K) i

end PCFConfig

namespace PCFQuadraticGeometry
open PCFCubicAlgebra
open scoped Classical

def f5 {K : Type*} [Field K] (x : K) : K := evalCubic (modelCubic 5) x
def f7 {K : Type*} [Field K] (x : K) : K := evalCubic (modelCubic 7) x

noncomputable def orbit5 {K : Type*} [Field K] [CharZero K] (u : K) (hu : u ^ 2 = -7) :
    f5 u = (7 - u) / 2 ∧ f5 (-u) = (7 + u) / 2 ∧
      f5 ((7 + u) / 2) = -u ∧ f5 ((7 - u) / 2) = u := by
  constructor
  · norm_num [f5, evalCubic, modelCubic]
    linear_combination -(u / 28) * hu
  constructor
  · norm_num [f5, evalCubic, modelCubic]
    linear_combination (u / 28) * hu
  constructor
  · norm_num [f5, evalCubic, modelCubic]
    linear_combination -((u + 21) / 224) * hu
  · norm_num [f5, evalCubic, modelCubic]
    linear_combination ((u - 21) / 224) * hu

noncomputable def orbit7 {K : Type*} [Field K] [CharZero K] (u : K) (hu : u ^ 2 = 2) :
    f7 u = 2 + u ∧ f7 (-u) = 2 - u ∧
      f7 (2 + u) = -2 * u ∧ f7 (2 - u) = 2 * u ∧
      f7 (2 * u) = 2 - u ∧ f7 (-2 * u) = 2 + u := by
  constructor
  · norm_num [f7, evalCubic, modelCubic]
    linear_combination -(u / 4) * hu
  constructor
  · norm_num [f7, evalCubic, modelCubic]
    linear_combination (u / 4) * hu
  constructor
  · norm_num [f7, evalCubic, modelCubic]
    linear_combination -((u + 6) / 4) * hu
  constructor
  · norm_num [f7, evalCubic, modelCubic]
    linear_combination ((u - 6) / 4) * hu
  constructor
  · norm_num [f7, evalCubic, modelCubic]
    linear_combination (-2 * u) * hu
  · norm_num [f7, evalCubic, modelCubic]
    linear_combination (2 * u) * hu

noncomputable def critical5 {K : Type*} [Field K] [CharZero K]
    (u x : K) (hu : u ^ 2 = -7) :
    derivativeCubic (modelCubic 5) x = 0 ↔ x = u ∨ x = -u := by
  have h : derivativeCubic (modelCubic 5) x = (-3 / 28 : K) * (x - u) * (x + u) := by
    norm_num [derivativeCubic, modelCubic]
    linear_combination (-3 / 28 : K) * hu
  rw [h]
  simp only [mul_eq_zero, show (-3 / 28 : K) ≠ 0 by norm_num,
    false_or, sub_eq_zero, add_eq_zero_iff_eq_neg]

noncomputable def critical7 {K : Type*} [Field K] [CharZero K]
    (u x : K) (hu : u ^ 2 = 2) :
    derivativeCubic (modelCubic 7) x = 0 ↔ x = u ∨ x = -u := by
  have h : derivativeCubic (modelCubic 7) x = (-3 / 4 : K) * (x - u) * (x + u) := by
    norm_num [derivativeCubic, modelCubic]
    linear_combination (-3 / 4 : K) * hu
  rw [h]
  simp only [mul_eq_zero, show (-3 / 4 : K) ≠ 0 by norm_num,
    false_or, sub_eq_zero, add_eq_zero_iff_eq_neg]

end PCFQuadraticGeometry

namespace PCFQuadraticGeometry
open Polynomial PCFCubicAlgebra
open scoped Classical

noncomputable def vals5 {K : Type*} [Field K] (u : K) : Fin 4 → K :=
  (fun i => match i.val with
  | 0 => u
  | 1 => -u
  | 2 => (7 - u) / 2
  | _ => (7 + u) / 2)
noncomputable def vals7 {K : Type*} [Field K] (u : K) : Fin 4 → K :=
  (fun i => match i.val with
  | 0 => 2 + u
  | 1 => 2 - u
  | 2 => 2 * u
  | _ => -2 * u)

def coeffA5 {K : Type*} [Field K] : Fin 4 → K := (fun i => match i.val with
  | 0 => 1
  | 1 => -1
  | 2 => -1 / 2
  | _ => 1 / 2)
def coeffB5 {K : Type*} [Field K] : Fin 4 → K := (fun i => match i.val with
  | 0 => 0
  | 1 => 0
  | 2 => 7 / 2
  | _ => 7 / 2)
def coeffA7 {K : Type*} [Field K] : Fin 4 → K := (fun i => match i.val with
  | 0 => 1
  | 1 => -1
  | 2 => 2
  | _ => -2)
def coeffB7 {K : Type*} [Field K] : Fin 4 → K := (fun i => match i.val with
  | 0 => 2
  | 1 => 2
  | 2 => 0
  | _ => 0)

noncomputable def vals5_affine {K : Type*} [Field K] (u : K) (i : Fin 4) :
    vals5 u i = coeffA5 i * u + coeffB5 i := by
  fin_cases i <;> simp [vals5, coeffA5, coeffB5] <;> ring
noncomputable def vals7_affine {K : Type*} [Field K] (u : K) (i : Fin 4) :
    vals7 u i = coeffA7 i * u + coeffB7 i := by
  fin_cases i <;> simp [vals7, coeffA7, coeffB7] <;> ring

noncomputable def vals5_injective {K : Type*} [Field K] [CharZero K] (u : K) (hu : u ^ 2 = -7) :
    Function.Injective (vals5 u) := by
  intro i j hij
  by_contra hne
  have hsep : (coeffA5 (K := K) i - coeffA5 j) ^ 2 * (-7) ≠
      (coeffB5 i - coeffB5 j) ^ 2 := by
    fin_cases i <;> fin_cases j
    all_goals first | exact False.elim (hne rfl) | norm_num [coeffA5, coeffB5]
  have hn := linear_ne_zero_of_square u (-7) (coeffA5 i - coeffA5 j)
    (coeffB5 i - coeffB5 j) hu hsep
  apply hn
  rw [vals5_affine, vals5_affine] at hij
  linear_combination hij

noncomputable def vals7_injective {K : Type*} [Field K] [CharZero K] (u : K) (hu : u ^ 2 = 2) :
    Function.Injective (vals7 u) := by
  intro i j hij
  by_contra hne
  have hsep : (coeffA7 (K := K) i - coeffA7 j) ^ 2 * 2 ≠
      (coeffB7 i - coeffB7 j) ^ 2 := by
    fin_cases i <;> fin_cases j
    all_goals first | exact False.elim (hne rfl) | norm_num [coeffA7, coeffB7]
  have hn := linear_ne_zero_of_square u 2 (coeffA7 i - coeffA7 j)
    (coeffB7 i - coeffB7 j) hu hsep
  apply hn
  rw [vals7_affine, vals7_affine] at hij
  linear_combination hij

noncomputable def post5 {K : Type*} [Field K] (u : K) : Finset K := Finset.univ.image (vals5 u)
noncomputable def post7 {K : Type*} [Field K] (u : K) : Finset K := Finset.univ.image (vals7 u)

def orbitIndex5 : Fin 4 → Fin 4 := (fun i => match i.val with
  | 0 => 2
  | 1 => 3
  | 2 => 0
  | _ => 1)
def orbitIndex7 : Fin 4 → Fin 4 := (fun i => match i.val with
  | 0 => 3
  | 1 => 2
  | 2 => 1
  | _ => 0)

noncomputable def vals5_orbit {K : Type*} [Field K] [CharZero K] (u : K) (hu : u ^ 2 = -7)
    (i : Fin 4) : f5 (vals5 u i) = vals5 u (orbitIndex5 i) := by
  have h := orbit5 u hu
  fin_cases i
  · simpa [vals5, orbitIndex5] using h.1
  · simpa [vals5, orbitIndex5] using h.2.1
  · simpa [vals5, orbitIndex5] using h.2.2.2
  · simpa [vals5, orbitIndex5] using h.2.2.1

noncomputable def vals7_orbit {K : Type*} [Field K] [CharZero K] (u : K) (hu : u ^ 2 = 2)
    (i : Fin 4) : f7 (vals7 u i) = vals7 u (orbitIndex7 i) := by
  have h := orbit7 u hu
  fin_cases i
  · simpa [vals7, orbitIndex7] using h.2.2.1
  · simpa [vals7, orbitIndex7] using h.2.2.2.1
  · simpa [vals7, orbitIndex7] using h.2.2.2.2.1
  · simpa [vals7, orbitIndex7] using h.2.2.2.2.2

noncomputable def post5_stable {K : Type*} [Field K] [CharZero K] (u : K) (hu : u ^ 2 = -7) :
    ∀ x ∈ post5 u, f5 x ∈ post5 u := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  rw [vals5_orbit u hu]
  exact Finset.mem_image.mpr ⟨orbitIndex5 i, Finset.mem_univ _, rfl⟩

noncomputable def post7_stable {K : Type*} [Field K] [CharZero K] (u : K) (hu : u ^ 2 = 2) :
    ∀ x ∈ post7 u, f7 x ∈ post7 u := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  rw [vals7_orbit u hu]
  exact Finset.mem_image.mpr ⟨orbitIndex7 i, Finset.mem_univ _, rfl⟩

noncomputable def post5_unique_preimage {K : Type*} [Field K] [CharZero K] (u : K)
    (hu : u ^ 2 = -7) : ∀ x ∈ post5 u, f5 x = vals5 u 1 → x = vals5 u 3 := by
  intro x hx hf
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  rw [vals5_orbit u hu] at hf
  have hi := vals5_injective u hu hf
  have hindex : i = 3 := (by decide : ∀ i : Fin 4, orbitIndex5 i = 1 → i = 3) i hi
  rw [hindex]

noncomputable def post7_unique_preimage {K : Type*} [Field K] [CharZero K] (u : K)
    (hu : u ^ 2 = 2) : ∀ x ∈ post7 u, f7 x = vals7 u 2 → x = vals7 u 1 := by
  intro x hx hf
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  rw [vals7_orbit u hu] at hf
  have hi := vals7_injective u hu hf
  have hindex : i = 1 := (by decide : ∀ i : Fin 4, orbitIndex7 i = 2 → i = 1) i hi
  rw [hindex]

noncomputable def third5_not_post {K : Type*} [Field K] [CharZero K] (u : K) (hu : u ^ 2 = -7) :
    2 * u ∉ post5 u := by
  intro hx
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hx
  have hsep : (2 - coeffA5 (K := K) i) ^ 2 * (-7) ≠ (-coeffB5 i) ^ 2 := by
    fin_cases i <;> norm_num [coeffA5, coeffB5]
  apply linear_ne_zero_of_square u (-7) (2 - coeffA5 i) (-coeffB5 i) hu hsep
  rw [vals5_affine] at hi
  linear_combination -hi

noncomputable def middle5_factor {K : Type*} [Field K] [CharZero K] (u : K) (hu : u ^ 2 = -7) :
    (modelCubic (K := K) 5).toPoly - C (vals5 u 3) =
      C (modelCubic (K := K) 5).a * (X + C u) ^ 2 * (X - C (2 * u)) := by
  apply Polynomial.funext
  intro x
  norm_num [modelCubic, Cubic.toPoly, vals5]
  linear_combination -(3 * x / 28 + u / 14) * hu

end PCFQuadraticGeometry

namespace PCFConfig
open Polynomial PCFCubicAlgebra PCFQuadraticGeometry
open scoped Classical

noncomputable def critical_values5 {K : Type*} [Field K] [CharZero K] (u p : K) (hu : u ^ 2 = -7) :
    CriticalValue (modelCubic (K := K) 5).toPoly p ↔ p = vals5 u 2 ∨ p = vals5 u 3 := by
  rw [critical_values_of_two _ u (-u) p (by
    intro q
    rw [eval_derivative_toPoly]
    exact critical5 u q hu)]
  simp only [eval_toPoly]
  change (p = f5 u ∨ p = f5 (-u)) ↔ _
  rw [(orbit5 u hu).1, (orbit5 u hu).2.1]
  rfl

noncomputable def critical_values7 {K : Type*} [Field K] [CharZero K] (u p : K) (hu : u ^ 2 = 2) :
    CriticalValue (modelCubic (K := K) 7).toPoly p ↔ p = vals7 u 0 ∨ p = vals7 u 1 := by
  rw [critical_values_of_two _ u (-u) p (by
    intro q
    rw [eval_derivative_toPoly]
    exact critical7 u q hu)]
  simp only [eval_toPoly]
  change (p = f7 u ∨ p = f7 (-u)) ↔ _
  rw [(orbit7 u hu).1, (orbit7 u hu).2.1]
  rfl

noncomputable def simple5 {K : Type*} [Field K] [CharZero K] (u x : K) (hu : u ^ 2 = -7)
    (hx : (modelCubic (K := K) 5).toPoly.derivative.eval x = 0) :
    (modelCubic (K := K) 5).toPoly.derivative.derivative.eval x ≠ 0 := by
  have hu0 : u ≠ 0 := by intro h; rw [h] at hu; norm_num at hu
  rw [eval_derivative_toPoly] at hx
  rcases (critical5 u x hu).mp hx with rfl | rfl <;>
    norm_num [modelCubic, Cubic.toPoly, hu0]

noncomputable def simple7 {K : Type*} [Field K] [CharZero K] (u x : K) (hu : u ^ 2 = 2)
    (hx : (modelCubic (K := K) 7).toPoly.derivative.eval x = 0) :
    (modelCubic (K := K) 7).toPoly.derivative.derivative.eval x ≠ 0 := by
  have hu0 : u ≠ 0 := by intro h; rw [h] at hu; norm_num at hu
  rw [eval_derivative_toPoly] at hx
  rcases (critical7 u x hu).mp hx with rfl | rfl <;>
    norm_num [modelCubic, Cubic.toPoly, hu0]

noncomputable def critical_value_post5 {K : Type*} [Field K] [CharZero K] (u p : K) (hu : u ^ 2 = -7)
    (hp : CriticalValue (modelCubic (K := K) 5).toPoly p) : p ∈ post5 u := by
  rcases (critical_values5 u p hu).mp hp with h | h
  · rw [h]
    exact Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩
  · rw [h]
    exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, rfl⟩

noncomputable def critical_value_post7 {K : Type*} [Field K] [CharZero K] (u p : K) (hu : u ^ 2 = 2)
    (hp : CriticalValue (modelCubic (K := K) 7).toPoly p) : p ∈ post7 u := by
  rcases (critical_values7 u p hu).mp hp with h | h
  · rw [h]
    exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  · rw [h]
    exact Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩

noncomputable def quadratic5_other_data {K : Type*} [Field K] [CharZero K] (u : K) (hu : u ^ 2 = -7) :
    let f := (modelCubic (K := K) 5).toPoly
    let b := vals5 u 1
    let a := vals5 u 3
    ¬ CriticalValue f b ∧ f.eval a = b ∧
      ∀ q, f.eval q = b → (CriticalValue f q ↔ q = a) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [critical_values5 u _ hu]
    exact not_or.mpr ⟨(vals5_injective u hu).ne (by decide : (1 : Fin 4) ≠ 2),
      (vals5_injective u hu).ne (by decide : (1 : Fin 4) ≠ 3)⟩
  · simpa [eval_toPoly, f5, vals5] using (orbit5 u hu).2.2.1
  · intro q hq
    constructor
    · intro hc
      apply post5_unique_preimage u hu q (critical_value_post5 u q hu hc)
      simpa only [eval_toPoly, f5] using hq
    · intro heq
      rw [heq]
      exact (critical_values5 u _ hu).mpr (Or.inr rfl)

noncomputable def quadratic7_other_data {K : Type*} [Field K] [CharZero K] (u : K) (hu : u ^ 2 = 2) :
    let f := (modelCubic (K := K) 7).toPoly
    let b := vals7 u 2
    let a := vals7 u 1
    ¬ CriticalValue f b ∧ f.eval a = b ∧
      ∀ q, f.eval q = b → (CriticalValue f q ↔ q = a) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [critical_values7 u _ hu]
    exact not_or.mpr ⟨(vals7_injective u hu).ne (by decide : (2 : Fin 4) ≠ 0),
      (vals7_injective u hu).ne (by decide : (2 : Fin 4) ≠ 1)⟩
  · simpa [eval_toPoly, f7, vals7] using (orbit7 u hu).2.2.2.1
  · intro q hq
    constructor
    · intro hc
      apply post7_unique_preimage u hu q (critical_value_post7 u q hu hc)
      simpa only [eval_toPoly, f7] using hq
    · intro heq
      rw [heq]
      exact (critical_values7 u _ hu).mpr (Or.inr rfl)

noncomputable def quadratic5_middle_data {K : Type*} [Field K] [CharZero K] (u : K) (hu : u ^ 2 = -7) :
    let f := (modelCubic (K := K) 5).toPoly
    let b := vals5 u 1
    let r := 2 * u
    f.derivative.eval b = 0 ∧ f.eval r = f.eval b ∧
      f.derivative.eval r ≠ 0 ∧ ¬ CriticalValue f r ∧
        ∀ q, f.eval q = f.eval b → q = b ∨ q = r := by
  have hb : (modelCubic (K := K) 5).toPoly.eval (vals5 u 1) = vals5 u 3 := by
    simpa [eval_toPoly, f5, vals5] using (orbit5 u hu).2.1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [eval_derivative_toPoly]
    exact (critical5 u _ hu).mpr (Or.inr rfl)
  · rw [hb]
    have heq := congrArg (Polynomial.eval (2 * u)) (middle5_factor u hu)
    have hzero : (modelCubic (K := K) 5).toPoly.eval (2 * u) - vals5 u 3 = 0 := by
      simpa only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, sub_self, mul_zero] using heq
    exact sub_eq_zero.mp hzero
  · rw [eval_derivative_toPoly]
    norm_num [derivativeCubic, modelCubic, mul_pow, hu]
  · intro hc
    exact third5_not_post u hu (critical_value_post5 u (2 * u) hu hc)
  · rw [hb]
    apply factor_two_preimages _ _ (-u) (2 * u) (-1 / 28 : K) (by norm_num)
    convert middle5_factor u hu using 1 <;>
      norm_num [Polynomial.C_neg, sub_neg_eq_add, modelCubic]

end PCFConfig

namespace PCFModelPostData
open Polynomial PCFCubicAlgebra PCFRationalGeometry PCFQuadraticGeometry PCFConfig
open scoped Classical

noncomputable def rational_post_data {L : Type*} [Field L] [CharZero L] (j : Fin 7) :
    ∃ S : Finset L,
      (∀ x ∈ S, (rationalCubic (K := L) j).toPoly.eval x ∈ S) ∧
      (∀ x : L, (rationalCubic (K := L) j).toPoly.derivative.eval x = 0 →
        (rationalCubic (K := L) j).toPoly.eval x ∈ S) := by
  refine ⟨post j, ?_, ?_⟩
  · simpa only [eval_rational] using post_stable (K := L) j
  · intro x hx
    rw [eval_derivative_toPoly] at hx
    rcases (critical_iff j x).mp hx with rfl | rfl
    · rw [eval_rational]
      exact (critical_values_mem j).1
    · rw [eval_rational]
      exact (critical_values_mem j).2

noncomputable def quadratic5_post_data {L : Type*} [Field L] [CharZero L] [IsAlgClosed L] :
    ∃ S : Finset L,
      (∀ x ∈ S, (modelCubic (K := L) 5).toPoly.eval x ∈ S) ∧
      (∀ x : L, (modelCubic (K := L) 5).toPoly.derivative.eval x = 0 →
        (modelCubic (K := L) 5).toPoly.eval x ∈ S) := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-7 : L) (by decide : 0 < (2 : ℕ))
  refine ⟨post5 u, ?_, ?_⟩
  · intro x hx
    rw [eval_toPoly]
    exact post5_stable u hu x hx
  · intro x hx
    exact critical_value_post5 u _ hu ⟨x, hx, rfl⟩

noncomputable def quadratic7_post_data {L : Type*} [Field L] [CharZero L] [IsAlgClosed L] :
    ∃ S : Finset L,
      (∀ x ∈ S, (modelCubic (K := L) 7).toPoly.eval x ∈ S) ∧
      (∀ x : L, (modelCubic (K := L) 7).toPoly.derivative.eval x = 0 →
        (modelCubic (K := L) 7).toPoly.eval x ∈ S) := by
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (2 : L) (by decide : 0 < (2 : ℕ))
  refine ⟨post7 u, ?_, ?_⟩
  · intro x hx
    rw [eval_toPoly]
    exact post7_stable u hu x hx
  · intro x hx
    exact critical_value_post7 u _ hu ⟨x, hx, rfl⟩

noncomputable def model_post_data {L : Type*} [Field L] [CharZero L] [IsAlgClosed L] (i : Fin 9) :
    ∃ S : Finset L,
      (∀ x ∈ S, (modelCubic (K := L) i).toPoly.eval x ∈ S) ∧
      (∀ x : L, (modelCubic (K := L) i).toPoly.derivative.eval x = 0 →
        (modelCubic (K := L) i).toPoly.eval x ∈ S) := by
  fin_cases i
  · exact rational_post_data 0
  · exact rational_post_data 1
  · exact rational_post_data 2
  · exact rational_post_data 3
  · exact rational_post_data 4
  · exact quadratic5_post_data
  · exact rational_post_data 5
  · exact quadratic7_post_data
  · exact rational_post_data 6

end PCFModelPostData

namespace PCFModelPostData
open Polynomial PCFCubicAlgebra PCFCubicChart
open scoped Classical

noncomputable def exists_model_charts {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
    [Algebra K L] [IsAlgClosed L] (i : Fin 9) :
    ∃ B : Finset K, ∀ t : K, t ∉ B → Nonempty (Data (L := L) (modelCubic (K := K) i) t) := by
  obtain ⟨S, hS, hcrit⟩ := model_post_data (L := L) i
  have hB : ((algebraMap K L) ⁻¹' (S : Set L)).Finite :=
    Set.Finite.preimage (algebraMap K L).injective.injOn S.finite_toSet
  let B := hB.toFinset
  refine ⟨B, ?_⟩
  intro t ht
  have htL : algebraMap K L t ∉ (S : Set L) := by
    intro h
    apply ht
    exact hB.mem_toFinset.mpr h
  have hmap := modelPoly_map (algebraMap K L) i
  apply exists_data (modelCubic (K := K) i) (model_leading_nonzero i) (S : Set L)
    (by simpa only [hmap, Finset.mem_coe] using hS)
    (by simpa only [hmap, Finset.mem_coe] using hcrit) t htL

end PCFModelPostData

namespace PCFModelUpper
open Polynomial PCFTree PCFRootTree PCFCubicAlgebra PCFCubicChart PCFRootVandermonde
open PCFModelData PCFModelCovariants PCFOrientationCorrection PCFIntrinsicUpper
open scoped Classical BigOperators

section
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L]

noncomputable def data_corrected (i : Fin 9) (t z : K) (hz : z ^ 2 = (-3 : K))
    (D : Data (L := L) (modelCubic (K := K) i) t) :
    ∃ ε : Family (ZMod 2), Covariants (classOf i)
      (corrected (delta (modelCubic (K := K) i).toPoly t (modelCubic (K := K) i).a z D.orders) ε)
      (valueAt ((modelCubic (K := K) i).toPoly.map (algebraMap K L)).eval
        (algebraMap K L t) D.orders) (modelR i) (modelS i) := by
  let P := modelCubic (K := K) i
  let f := (P.toPoly.map (algebraMap K L)).eval
  let p := algebraMap K L t
  let X := valueAt f p D.orders
  let Δ := delta P.toPoly t P.a z D.orders
  have ha : P.a ≠ 0 := model_leading_nonzero i
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    norm_num at hz
  have hmap : Cubic.map (algebraMap K L) P = modelCubic (K := L) i :=
    PCFModelPostData.modelCubic_map (algebraMap K L) i
  have hA : algebraMap K L P.a = (modelCubic (K := L) i).a := congrArg Cubic.a hmap
  have hdiscr (y : L) : (shifted (Cubic.map (algebraMap K L) P) y).discr =
      -27 * (algebraMap K L P.a) ^ 2 * evalQuad (modelQ₀ i) y := by
    rw [hmap, hA]
    simpa only [shifted] using model_discriminant (K := L) i y
  have hsq : ∀ d v, Δ d v ^ 2 = evalQuad (modelQ₀ i) (X d v) := by
    intro d v
    exact D.delta_square ha z hz (evalQuad (modelQ₀ i)) hdiscr d v
  have hnz : ∀ d v, Δ d v ≠ 0 :=
    fun d v => delta_ne_zero P.toPoly t P.a z D.orders ha hz0 d v
  have h₀₁ : ∀ d v, (∏ j : Fin 3, evalQuad (modelQ₀ i) (X (d + 1) (Fin.snoc v j))) =
      evalQuad (modelQ₁ i) (X d v) / (modelCubic (K := L) i).a ^ 2 := by
    intro d v
    simpa only [PCFModelPostData.modelCubic_map, model_norm₀] using
      D.quadratic_product_words ha (modelQ₀ (K := L) i) d v
  have h₁₂ : ∀ d v, (∏ j : Fin 3, evalQuad (modelQ₁ i) (X (d + 1) (Fin.snoc v j))) =
      evalQuad (modelQ₂ i) (X d v) / (modelCubic (K := L) i).a ^ 2 := by
    intro d v
    simpa only [PCFModelPostData.modelCubic_map, model_norm₁] using
      D.quadratic_product_words ha (modelQ₁ (K := L) i) d v
  have heval (x : L) : f x = evalCubic (modelCubic i) x := by
    dsimp only [f, P]
    rw [PCFModelPostData.modelPoly_map]
    exact eval_toPoly _ _
  have hparent : ∀ d v j, evalCubic (modelCubic i) (X (d + 1) (Fin.snoc v j)) = X d v := by
    intro d v j
    exact (heval _).symm.trans (valueAt_parent_eval f p D.orders d v j)
  exact exists_corrected_covariants i Δ X hsq hnz h₀₁ h₁₂ hparent

noncomputable def data_upper_orders (i : Fin 9) (t z : K) (hz : z ^ 2 = (-3 : K))
    (D : Data (L := L) (modelCubic (K := K) i) t) :
    ∃ F : Orders (L := L) (modelCubic (K := K) i).toPoly t,
      ∀ n : ℕ, ∀ σ : L ≃ₐ[K] L,
        OMA.S_arxiv_2502_16202.ModelSigns (classOf i)
          (readPortrait (treeAction (modelCubic (K := K) i).toPoly t F n σ)) := by
  let P := modelCubic (K := K) i
  obtain ⟨ε, hε⟩ := data_corrected i t z hz D
  let F := orientedOrders P.toPoly t D.orders ε
  have hF : Covariants (classOf i) (delta P.toPoly t P.a z F)
      (valueAt (P.toPoly.map (algebraMap K L)).eval (algebraMap K L t) F)
      (modelR i) (modelS i) :=
    PCFCovariantPullback.oriented_covariants P.toPoly t P.a z D.orders ε
      (classOf i) (modelR i) (modelS i) hε
  have ha : P.a ≠ 0 := model_leading_nonzero i
  have hz0 : z ≠ 0 := by
    intro h
    rw [h] at hz
    norm_num at hz
  refine ⟨F, ?_⟩
  intro n σ
  let g := treeAction P.toPoly t F n σ
  apply modelSigns_of_covariants g σ (delta P.toPoly t P.a z F)
    (valueAt (P.toPoly.map (algebraMap K L)).eval (algebraMap K L t) F)
    (modelR i) (modelS i)
    (fun d v => map_delta P.toPoly t P.a z F n σ d v)
    (fun d v => delta_ne_zero P.toPoly t P.a z F ha hz0 d v) ?_
    (map_modelR i σ) (map_modelS i σ) (classOf i) hF
  intro d hd v
  exact (valueAt_actionHom (P.toPoly.map (algebraMap K L)).eval (algebraMap K L t)
    scalarAction (eval_commutes P.toPoly) (fixed_parameter t) F n σ d hd v).symm

noncomputable def model_upper_orders [IsAlgClosed L] (i : Fin 9) (z : K) (hz : z ^ 2 = (-3 : K)) :
    ∃ B : Finset K, ∀ t : K, t ∉ B →
      ∃ F : Orders (L := L) (modelCubic (K := K) i).toPoly t,
        ∀ n : ℕ, ∀ σ : L ≃ₐ[K] L,
          OMA.S_arxiv_2502_16202.ModelSigns (classOf i)
            (readPortrait (treeAction (modelCubic (K := K) i).toPoly t F n σ)) := by
  obtain ⟨B, hB⟩ := PCFModelPostData.exists_model_charts (K := K) (L := L) i
  refine ⟨B, ?_⟩
  intro t ht
  exact data_upper_orders i t z hz (Classical.choice (hB t ht))

end
end PCFModelUpper

namespace PCFModelCounts
open PCFTree PCFTreeKernel PCFModelSignProducts
open OMA.S_arxiv_2502_16202 (ModelClass)
open scoped Classical BigOperators

noncomputable def allowedCard (c : ModelClass) (n : ℕ) : ℕ :=
  Nat.card {g : Aut n // NormalizedSigns c (readPortrait g)}

noncomputable def depthSign_parent {n d : ℕ} (g : Aut (n + 1)) (v : Word d)
    (j : ℕ) (h : d + j < n) :
    depthSign (readPortrait (parent n g)) v j h =
      depthSign (readPortrait g) v j (by omega) := by
  apply Finset.prod_congr rfl
  intro w _
  exact congrArg Equiv.Perm.sign (parent_localPerm g (by omega) (Fin.append v w))

noncomputable def normalizedSigns_parent {n : ℕ} (c : ModelClass) (g : Aut (n + 1))
    (hg : NormalizedSigns c (readPortrait g)) :
    NormalizedSigns c (readPortrait (parent n g)) := by
  cases c
  · intro d hd v
    simpa only [depthSign_parent] using hg d (by omega) v
  · intro d hd v
    simpa only [depthSign_parent] using hg d (by omega) v
  · intro d hd v i
    simpa only [depthSign_parent] using hg d (by omega) v i
  · intro d hd v
    simpa only [depthSign_parent] using hg d (by omega) v

noncomputable def inverse_of_mul_eq_one (b x : ℤˣ) (h : b * x = 1) : x = b⁻¹ := by
  calc
    x = b⁻¹ * (b * x) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    _ = b⁻¹ := by rw [h, mul_one]

def appendCoordinates (d j : ℕ) : Word (d + j) ≃ Word d × Word j :=
  (Fin.appendEquiv (α := Fin 3) d j).symm

def nestedAppendCoordinates (n : ℕ) : Word (n + 2) ≃ (Word n × Word 1) × Word 1 :=
  (appendCoordinates (n + 1) 1).trans
    ((appendCoordinates n 1).prodCongr (Equiv.refl (Word 1)))

noncomputable def card_word_one_equiv : Nonempty (Word 1 ≃ Fin 3) :=
  ⟨Fintype.equivFinOfCardEq (by norm_num [Word, Fintype.card_fun])⟩

noncomputable def card_word_two_equiv : Nonempty (Word 2 ≃ Fin 9) :=
  ⟨Fintype.equivFinOfCardEq (by norm_num [Word, Fintype.card_fun])⟩

noncomputable def triple_word_kernel_card (B : Type*) [Fintype B] :
    Nat.card (PCFBlockCard.blockKernel B (Word 1)) = 108 ^ Nat.card B := by
  obtain ⟨E⟩ := card_word_one_equiv
  simpa only [show (3 * 6 ^ 2 : ℕ) = 108 by decide] using
    PCFBlockCard.card_blockKernel (B := B) 2 E

noncomputable def nine_word_kernel_card (B : Type*) [Fintype B] :
    Nat.card (PCFBlockCard.blockKernel B (Word 2)) = 5038848 ^ Nat.card B := by
  obtain ⟨E⟩ := card_word_two_equiv
  simpa only [show (3 * 6 ^ 8 : ℕ) = 5038848 by decide] using
    PCFBlockCard.card_blockKernel (B := B) 8 E

noncomputable def allowed_lengthOne_step (n : ℕ) :
    allowedCard .lengthOne (n + 2) ≤
      allowedCard .lengthOne (n + 1) * 108 ^ (3 ^ n) := by
  let syndrome : Aut (n + 1) → Word n → ℤˣ :=
    fun g v => (depthSign (readPortrait g) v 0 (by omega))⁻¹
  have h := card_allowed_extension_le (n + 1) (appendCoordinates n 1)
    (fun g => NormalizedSigns .lengthOne (readPortrait g))
    (fun g => NormalizedSigns .lengthOne (readPortrait g)) syndrome
    (fun g hg => normalizedSigns_parent .lengthOne g hg) (by
      intro g hg
      funext v
      change depthSign (readPortrait g) v 1 (by omega) =
        (depthSign (readPortrait (parent (n + 1) g)) v 0 (by omega))⁻¹
      rw [depthSign_parent]
      exact inverse_of_mul_eq_one _ _ (hg n le_rfl v))
  simpa only [allowedCard, triple_word_kernel_card, card_word] using h

noncomputable def allowed_lengthTwo_step (n : ℕ) :
    allowedCard .lengthTwo (n + 3) ≤
      allowedCard .lengthTwo (n + 2) * 5038848 ^ (3 ^ n) := by
  let syndrome : Aut (n + 2) → Word n → ℤˣ :=
    fun g v => (depthSign (readPortrait g) v 0 (by omega))⁻¹
  have h := card_allowed_extension_le (n + 2) (appendCoordinates n 2)
    (fun g => NormalizedSigns .lengthTwo (readPortrait g))
    (fun g => NormalizedSigns .lengthTwo (readPortrait g)) syndrome
    (fun g hg => normalizedSigns_parent .lengthTwo g hg) (by
      intro g hg
      funext v
      change depthSign (readPortrait g) v 2 (by omega) =
        (depthSign (readPortrait (parent (n + 2) g)) v 0 (by omega))⁻¹
      rw [depthSign_parent]
      exact inverse_of_mul_eq_one _ _ (hg n le_rfl v))
  simpa only [allowedCard, nine_word_kernel_card, card_word] using h

noncomputable def allowed_lengthThree_step (n : ℕ) :
    allowedCard .lengthThree (n + 3) ≤
      allowedCard .lengthThree (n + 2) * 5038848 ^ (3 ^ n) := by
  let syndrome : Aut (n + 2) → Word n → ℤˣ := fun g v =>
    (depthSign (readPortrait g) v 0 (by omega) * depthSign (readPortrait g) v 1 (by omega))⁻¹
  have h := card_allowed_extension_le (n + 2) (appendCoordinates n 2)
    (fun g => NormalizedSigns .lengthThree (readPortrait g))
    (fun g => NormalizedSigns .lengthThree (readPortrait g)) syndrome
    (fun g hg => normalizedSigns_parent .lengthThree g hg) (by
      intro g hg
      funext v
      change depthSign (readPortrait g) v 2 (by omega) =
        (depthSign (readPortrait (parent (n + 2) g)) v 0 (by omega) *
          depthSign (readPortrait (parent (n + 2) g)) v 1 (by omega))⁻¹
      rw [depthSign_parent, depthSign_parent]
      exact inverse_of_mul_eq_one _ _ (hg n le_rfl v))
  simpa only [allowedCard, nine_word_kernel_card, card_word] using h

noncomputable def allowed_coCritical_step (n : ℕ) :
    allowedCard .coCritical (n + 3) ≤
      allowedCard .coCritical (n + 2) * 108 ^ (3 ^ (n + 1)) := by
  let syndrome : Aut (n + 2) → (Word n × Word 1) → ℤˣ :=
    fun g v => depthSign (readPortrait g) v.1 0 (by omega)
  have h := card_allowed_extension_le (n + 2) (nestedAppendCoordinates n)
    (fun g => NormalizedSigns .coCritical (readPortrait g))
    (fun g => NormalizedSigns .coCritical (readPortrait g)) syndrome
    (fun g hg => normalizedSigns_parent .coCritical g hg) (by
      intro g hg
      funext v
      rcases v with ⟨v, u⟩
      change depthSign (readPortrait g) (Fin.append v u) 1 (by omega) =
        depthSign (readPortrait (parent (n + 2) g)) v 0 (by omega)
      rw [depthSign_parent]
      have hu : u = (fun _ : Fin 1 => u 0) := by
        funext i
        exact congrArg u (Subsingleton.elim i 0)
      have harg := congrArg (Fin.append v) hu
      rw [harg]
      exact hg n le_rfl v (u 0))
  have hc : Nat.card (Word n × Word 1) = 3 ^ (n + 1) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, pow_one, pow_succ, pow_zero, one_mul]
  simpa only [allowedCard, triple_word_kernel_card, hc] using h

end PCFModelCounts

namespace PCFModelCounts
open PCFTree PCFTreeKernel
open OMA.S_arxiv_2502_16202 (ModelClass)
open scoped Classical

def modelOrder : ModelClass → ℕ → ℕ
  | .lengthOne, 0 => 1
  | .lengthOne, 1 => 6
  | .lengthOne, n + 2 => modelOrder .lengthOne (n + 1) * 108 ^ (3 ^ n)
  | .lengthTwo, 0 => 1
  | .lengthTwo, 1 => 6
  | .lengthTwo, 2 => 6 ^ 4
  | .lengthTwo, n + 3 => modelOrder .lengthTwo (n + 2) * 5038848 ^ (3 ^ n)
  | .coCritical, 0 => 1
  | .coCritical, 1 => 6
  | .coCritical, 2 => 6 ^ 4
  | .coCritical, n + 3 => modelOrder .coCritical (n + 2) * 108 ^ (3 ^ (n + 1))
  | .lengthThree, 0 => 1
  | .lengthThree, 1 => 6
  | .lengthThree, 2 => 6 ^ 4
  | .lengthThree, n + 3 => modelOrder .lengthThree (n + 2) * 5038848 ^ (3 ^ n)

noncomputable def card_vertices_zero : Nat.card (Vertices 0) = 0 := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma, Fin.sum_univ_zero]

noncomputable def card_vertices_one : Nat.card (Vertices 1) = 1 := by
  norm_num [card_vertices_succ, card_vertices_zero]

noncomputable def card_vertices_two : Nat.card (Vertices 2) = 4 := by
  norm_num [card_vertices_succ, card_vertices_zero]

noncomputable def allowed_le_total (c : ModelClass) (n : ℕ) :
    allowedCard c n ≤ 6 ^ Nat.card (Vertices n) := by
  rw [← card_treeAut]
  exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

noncomputable def allowed_zero (c : ModelClass) : allowedCard c 0 ≤ 1 := by
  simpa only [card_vertices_zero, pow_zero] using allowed_le_total c 0

noncomputable def allowed_one (c : ModelClass) : allowedCard c 1 ≤ 6 := by
  simpa only [card_vertices_one, pow_one] using allowed_le_total c 1

noncomputable def allowed_two (c : ModelClass) : allowedCard c 2 ≤ 6 ^ 4 := by
  simpa only [card_vertices_two] using allowed_le_total c 2

noncomputable def allowedCard_le_modelOrder (c : ModelClass) (n : ℕ) :
    allowedCard c n ≤ modelOrder c n := by
  cases c
  · induction n with
    | zero => exact allowed_zero .lengthOne
    | succ n ih =>
      cases n with
      | zero => exact allowed_one .lengthOne
      | succ n =>
        exact (allowed_lengthOne_step n).trans (Nat.mul_le_mul_right _ ih)
  · induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact allowed_zero .lengthTwo
      | succ n =>
        cases n with
        | zero => exact allowed_one .lengthTwo
        | succ n =>
          cases n with
          | zero => exact allowed_two .lengthTwo
          | succ n =>
            exact (allowed_lengthTwo_step n).trans
              (Nat.mul_le_mul_right _ (ih (n + 2) (by omega)))
  · induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact allowed_zero .coCritical
      | succ n =>
        cases n with
        | zero => exact allowed_one .coCritical
        | succ n =>
          cases n with
          | zero => exact allowed_two .coCritical
          | succ n =>
            exact (allowed_coCritical_step n).trans
              (Nat.mul_le_mul_right _ (ih (n + 2) (by omega)))
  · induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => exact allowed_zero .lengthThree
      | succ n =>
        cases n with
        | zero => exact allowed_one .lengthThree
        | succ n =>
          cases n with
          | zero => exact allowed_two .lengthThree
          | succ n =>
            exact (allowed_lengthThree_step n).trans
              (Nat.mul_le_mul_right _ (ih (n + 2) (by omega)))

end PCFModelCounts

namespace PCFModelData
open Polynomial PCFCubicAlgebra PCFRationalGeometry PCFQuadraticGeometry
open OMA.S_arxiv_2502_16202 (ModelClass)
open scoped Classical

def SimpleCritical {K : Type*} [Field K] (f : K[X]) : Prop :=
  ∀ x : K, f.derivative.eval x = 0 → f.derivative.derivative.eval x ≠ 0

def FirstWitness {K : Type*} [Field K] (f : K[X]) : Prop :=
  ∃ b q r : K, f.eval q = b ∧ f.derivative.eval q = 0 ∧
    PCFConfig.CriticalValue f q ∧ f.eval r = b ∧ f.derivative.eval r ≠ 0

def OtherWitness {K : Type*} [Field K] (f : K[X]) : Prop :=
  ∃ b a : K, ¬ PCFConfig.CriticalValue f b ∧ f.eval a = b ∧
    ∀ q : K, f.eval q = b → (PCFConfig.CriticalValue f q ↔ q = a)

def MiddleWitness {K : Type*} [Field K] (f : K[X]) : Prop :=
  ∃ c b r a : K, f.eval b = c ∧ f.derivative.eval b = 0 ∧
    ¬ PCFConfig.CriticalValue f b ∧ f.eval r = c ∧ f.derivative.eval r ≠ 0 ∧
    ¬ PCFConfig.CriticalValue f r ∧
    (∀ q : K, f.eval q = c → q = b ∨ q = r) ∧ f.eval a = b ∧
    ∀ q : K, f.eval q = b → (PCFConfig.CriticalValue f q ↔ q = a)

def Witnesses {K : Type*} [Field K] (c : ModelClass) (f : K[X]) : Prop :=
  match c with
  | .lengthOne => FirstWitness f
  | .lengthTwo => MiddleWitness f
  | .coCritical => OtherWitness f
  | .lengthThree => MiddleWitness f

def LocalData {K : Type*} [Field K] (c : ModelClass) (f : K[X]) : Prop :=
  SimpleCritical f ∧ Witnesses c f

noncomputable def middle_witness_of {K : Type*} [Field K] (f : K[X]) (b a r : K)
    (ho : ¬ PCFConfig.CriticalValue f b ∧ f.eval a = b ∧
      ∀ q, f.eval q = b → (PCFConfig.CriticalValue f q ↔ q = a))
    (hm : f.derivative.eval b = 0 ∧ f.eval r = f.eval b ∧
      f.derivative.eval r ≠ 0 ∧ ¬ PCFConfig.CriticalValue f r ∧
      ∀ q, f.eval q = f.eval b → q = b ∨ q = r) : MiddleWitness f := by
  rcases ho with ⟨hncv, ha, huni⟩
  rcases hm with ⟨hcrit, hr, hreg, hrncv, hcover⟩
  exact ⟨f.eval b, b, r, a, rfl, hcrit, hncv, hr, hreg, hrncv, hcover, ha, huni⟩

noncomputable def rational_first_witness {K : Type*} [Field K] [CharZero K] (i : Fin 4) :
    FirstWitness (rationalCubic (K := K) (Fin.castAdd 3 i)).toPoly := by
  let f := (rationalCubic (K := K) (Fin.castAdd 3 i)).toPoly
  let q := firstPoint (K := K) i
  let r := firstThird (K := K) i
  obtain ⟨hq, hcv, hr, hreg⟩ := PCFConfig.rational_first_data (K := K) i
  exact ⟨f.eval q, q, r, rfl, hq, hcv, hr, hreg⟩

noncomputable def rational_other_witness {K : Type*} [Field K] [CharZero K] (i : Fin 3) :
    OtherWitness (rationalCubic (K := K) (otherIndex i)).toPoly :=
  ⟨otherPoint i, otherPreimage i, PCFConfig.rational_other_data i⟩

noncomputable def rational_middle_witness {K : Type*} [Field K] [CharZero K] (i : Fin 2) :
    MiddleWitness (rationalCubic (K := K) (otherIndex (middleIndex i))).toPoly :=
  middle_witness_of _ (otherPoint (middleIndex i)) (otherPreimage (middleIndex i))
    (middleThird i) (PCFConfig.rational_other_data (middleIndex i))
    (PCFConfig.rational_middle_data i)

noncomputable def model_natDegree {K : Type*} [Field K] [CharZero K] (i : Fin 9) :
    (modelCubic (K := K) i).toPoly.natDegree = 3 :=
  Cubic.natDegree_of_a_ne_zero (model_leading_nonzero i)

noncomputable def all_model_data {K : Type*} [Field K] [CharZero K] [IsAlgClosed K] (i : Fin 9) :
    LocalData (classOf i) (modelCubic (K := K) i).toPoly := by
  fin_cases i
  · change SimpleCritical (rationalCubic (K := K) 0).toPoly ∧
      FirstWitness (rationalCubic (K := K) 0).toPoly
    exact ⟨PCFConfig.rational_simple 0, rational_first_witness 0⟩
  · change SimpleCritical (rationalCubic (K := K) 1).toPoly ∧
      FirstWitness (rationalCubic (K := K) 1).toPoly
    exact ⟨PCFConfig.rational_simple 1, rational_first_witness 1⟩
  · change SimpleCritical (rationalCubic (K := K) 2).toPoly ∧
      FirstWitness (rationalCubic (K := K) 2).toPoly
    exact ⟨PCFConfig.rational_simple 2, rational_first_witness 2⟩
  · change SimpleCritical (rationalCubic (K := K) 3).toPoly ∧
      FirstWitness (rationalCubic (K := K) 3).toPoly
    exact ⟨PCFConfig.rational_simple 3, rational_first_witness 3⟩
  · change SimpleCritical (rationalCubic (K := K) 4).toPoly ∧
      MiddleWitness (rationalCubic (K := K) 4).toPoly
    exact ⟨PCFConfig.rational_simple 4, rational_middle_witness 0⟩
  · change SimpleCritical (modelCubic (K := K) 5).toPoly ∧
      MiddleWitness (modelCubic (K := K) 5).toPoly
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-7 : K) (by decide : 0 < (2 : ℕ))
    refine ⟨fun x hx => PCFConfig.simple5 u x hu hx, ?_⟩
    exact middle_witness_of _ (vals5 u 1) (vals5 u 3) (2 * u)
      (PCFConfig.quadratic5_other_data u hu) (PCFConfig.quadratic5_middle_data u hu)
  · change SimpleCritical (rationalCubic (K := K) 5).toPoly ∧
      OtherWitness (rationalCubic (K := K) 5).toPoly
    exact ⟨PCFConfig.rational_simple 5, rational_other_witness 1⟩
  · change SimpleCritical (modelCubic (K := K) 7).toPoly ∧
      OtherWitness (modelCubic (K := K) 7).toPoly
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (2 : K) (by decide : 0 < (2 : ℕ))
    refine ⟨fun x hx => PCFConfig.simple7 u x hu hx, ?_⟩
    exact ⟨vals7 u 2, vals7 u 1, PCFConfig.quadratic7_other_data u hu⟩
  · change SimpleCritical (rationalCubic (K := K) 6).toPoly ∧
      MiddleWitness (rationalCubic (K := K) 6).toPoly
    exact ⟨PCFConfig.rational_simple 6, rational_middle_witness 1⟩

noncomputable def representative_index (c : ModelClass) (g : ℚ[X])
    (hg : g ∈ OMA.S_arxiv_2502_16202.representatives c) :
    ∃ i : Fin 9, classOf i = c ∧ g = (modelCubic (K := ℚ) i).toPoly := by
  cases c
  · simp only [OMA.S_arxiv_2502_16202.representatives, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · refine ⟨0, rfl, ?_⟩; norm_num [modelCubic, Cubic.toPoly, map_ofNat, map_neg] <;> ring
    · refine ⟨1, rfl, ?_⟩; norm_num [modelCubic, Cubic.toPoly, map_ofNat, map_neg] <;> ring
    · refine ⟨2, rfl, ?_⟩; norm_num [modelCubic, Cubic.toPoly, map_ofNat, map_neg] <;> ring
    · refine ⟨3, rfl, ?_⟩; norm_num [modelCubic, Cubic.toPoly, map_ofNat, map_neg] <;> ring
  · simp only [OMA.S_arxiv_2502_16202.representatives, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · refine ⟨4, rfl, ?_⟩; norm_num [modelCubic, Cubic.toPoly, map_ofNat, map_neg] <;> ring
    · refine ⟨5, rfl, ?_⟩; norm_num [modelCubic, Cubic.toPoly, map_ofNat, map_neg] <;> ring
  · simp only [OMA.S_arxiv_2502_16202.representatives, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · refine ⟨6, rfl, ?_⟩; norm_num [modelCubic, Cubic.toPoly, map_ofNat, map_neg] <;> ring
    · refine ⟨7, rfl, ?_⟩; norm_num [modelCubic, Cubic.toPoly, map_ofNat, map_neg] <;> ring
  · simp only [OMA.S_arxiv_2502_16202.representatives, List.mem_singleton] at hg
    subst g
    refine ⟨8, rfl, ?_⟩
    norm_num [modelCubic, Cubic.toPoly, map_ofNat, map_neg] <;> ring

end PCFModelData

namespace PCFModelData
open Polynomial PCFCubicAlgebra PCFTree PCFRamification PCFCenteredTree PCFGenericLower PCFModelCounts
open OMA.S_arxiv_2502_16202 (ModelClass)
open scoped Classical

section
variable {R K L : Type*} [Field R] [CharZero R] [Field K] [CharZero K]
variable [Field L] [Algebra R K] [Algebra R L] [Algebra (RatFunc R) L]
variable [IsScalarTower R (RatFunc R) L] [IsAlgClosed K] [IsAlgClosed L]
variable [Normal (RatFunc R) L]

noncomputable def generic_lower_of_data (P : R[X]) (hP : P.natDegree = 3) (c : ModelClass)
    (hd : LocalData c (P.map (algebraMap R K)))
    (hcycle : ∀ n, ∃ g ∈ PCFGenericTree.Gamma (L := L) P hP n,
      (atLevel g n le_rfl).IsCycleOn Set.univ) :
    ∀ n, modelOrder c n ≤ Nat.card (PCFGenericTree.Gamma (L := L) P hP n) ∧
      3 ^ Nat.card (Vertices n) ∣ Nat.card (PCFGenericTree.Gamma (L := L) P hP n) := by
  rcases hd with ⟨hsimple, hw⟩
  cases c
  · rcases hw with ⟨b, q, r, hq, hcrit, hqcv, hr, hreg⟩
    exact PCFGenericLower.one_lower (K := K) (L := L) P hP hsimple
      b q r hq hcrit hqcv hr hreg hcycle (modelOrder .lengthOne) rfl rfl (fun _ => rfl)
  · rcases hw with ⟨c, b, r, a, hb, hcrit, hncv, hr, hreg, hrncv, hcover, ha, huni⟩
    exact PCFGenericLower.nine_lower (K := K) (L := L) P hP hsimple
      c b r a hb hcrit hncv hr hreg hrncv hcover ha huni hcycle
      (modelOrder .lengthTwo) rfl rfl (by norm_num [modelOrder]) (fun _ => rfl)
  · rcases hw with ⟨b, a, hncv, ha, huni⟩
    exact PCFGenericLower.co_lower (K := K) (L := L) P hP hsimple
      b a hncv ha huni hcycle (modelOrder .coCritical)
      rfl rfl (by norm_num [modelOrder]) (fun _ => rfl)
  · rcases hw with ⟨c, b, r, a, hb, hcrit, hncv, hr, hreg, hrncv, hcover, ha, huni⟩
    exact PCFGenericLower.nine_lower (K := K) (L := L) P hP hsimple
      c b r a hb hcrit hncv hr hreg hrncv hcover ha huni hcycle
      (modelOrder .lengthThree) rfl rfl (by norm_num [modelOrder]) (fun _ => rfl)

include K in
noncomputable def all_models_generic_lower (i : Fin 9) :
    ∀ n, modelOrder (classOf i) n ≤
        Nat.card (PCFGenericTree.Gamma (L := L) (modelCubic (K := R) i).toPoly
          (model_natDegree i) n) ∧
      3 ^ Nat.card (Vertices n) ∣
        Nat.card (PCFGenericTree.Gamma (L := L) (modelCubic (K := R) i).toPoly
          (model_natDegree i) n) := by
  let P := (modelCubic (K := R) i).toPoly
  have hP : P.natDegree = 3 := model_natDegree i
  have hd : LocalData (classOf i) (P.map (algebraMap R K)) := by
    simpa only [P, PCFModelPostData.modelPoly_map] using all_model_data (K := K) i
  exact generic_lower_of_data (K := K) (L := L) P hP (classOf i) hd
    (fun n => PCFGenericTree.exists_actual_infinity_cycle (K := K) (L := L) P hP n)

end
end PCFModelData

namespace PCFThin
open Polynomial
open scoped Classical

def Thin {K : Type*} [Field K] (T : Set K) : Prop :=
  ∃ (B : Finset K) (m : ℕ) (P : Fin m → Polynomial (Polynomial K)),
    (∀ i : Fin m,
      let Q := (P i).map (algebraMap (Polynomial K) (RatFunc K))
      Irreducible Q ∧ 2 ≤ Q.natDegree) ∧
    ∀ t ∈ T, t ∈ B ∨ ∃ (i : Fin m) (x : K), (P i).eval₂ (Polynomial.evalRingHom t) x = 0

def RootParameters {K : Type*} [Field K] (Q : (K[X])[X]) : Set K :=
  {t | ∃ x : K, Q.eval₂ (Polynomial.evalRingHom t) x = 0}

def NoGenericRoot {K : Type*} [Field K] (Q : (K[X])[X]) : Prop :=
  ∀ x : RatFunc K, (Q.map (algebraMap K[X] (RatFunc K))).eval x ≠ 0

noncomputable def Thin.mono {K : Type*} [Field K] {S T : Set K} (hT : Thin T) (hST : S ⊆ T) : Thin S := by
  obtain ⟨B, m, P, hP, hcover⟩ := hT
  exact ⟨B, m, P, hP, fun t ht => hcover t (hST ht)⟩

noncomputable def Thin.finite {K : Type*} [Field K] {S : Set K} (hS : S.Finite) : Thin S := by
  classical
  exact ⟨hS.toFinset, 0, (fun i => Fin.elim0 i), (fun i => Fin.elim0 i),
    fun t ht => Or.inl (hS.mem_toFinset.mpr ht)⟩

noncomputable def Thin.union {K : Type*} [Field K] {S T : Set K} (hS : Thin S) (hT : Thin T) : Thin (S ∪ T) := by
  classical
  obtain ⟨B, m, P, hP, hcoverP⟩ := hS
  obtain ⟨C, n, Q, hQ, hcoverQ⟩ := hT
  refine ⟨B ∪ C, m + n, Fin.append P Q, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hP j
    · simpa using hQ j
  · intro t ht
    rcases ht with ht | ht
    · rcases hcoverP t ht with hB | ⟨i, x, hx⟩
      · exact Or.inl (Finset.mem_union_left _ hB)
      · exact Or.inr ⟨Fin.castAdd n i, x, by simpa using hx⟩
    · rcases hcoverQ t ht with hC | ⟨i, x, hx⟩
      · exact Or.inl (Finset.mem_union_right _ hC)
      · exact Or.inr ⟨Fin.natAdd m i, x, by simpa using hx⟩

noncomputable def rootParameters_mul_subset {K : Type*} [Field K] (P Q : (K[X])[X]) :
    RootParameters (P * Q) ⊆ RootParameters P ∪ RootParameters Q := by
  rintro t ⟨x, hx⟩
  have h : P.eval₂ (Polynomial.evalRingHom t) x * Q.eval₂ (Polynomial.evalRingHom t) x = 0 :=
    by simpa using hx
  rcases mul_eq_zero.mp h with hP | hQ
  · exact Or.inl ⟨x, hP⟩
  · exact Or.inr ⟨x, hQ⟩

noncomputable def Thin.finite_exists {K I : Type*} [Field K] [Fintype I]
    (T : I → Set K) (hT : ∀ i, Thin (T i)) : Thin {t | ∃ i, t ∈ T i} := by
  classical
  have h : ∀ s : Finset I, Thin {t | ∃ i ∈ s, t ∈ T i} := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have heq : {t | ∃ i ∈ (∅ : Finset I), t ∈ T i} = (∅ : Set K) := by ext t; simp
      rw [heq]
      exact Thin.finite Set.finite_empty
    | @insert i s his ih =>
      have heq : {t | ∃ j ∈ insert i s, t ∈ T j} = T i ∪ {t | ∃ j ∈ s, t ∈ T j} := by
        ext t
        simp only [Set.mem_setOf_eq, Finset.mem_insert, exists_prop, Set.mem_union]
        constructor
        · rintro ⟨j, rfl | hj, ht⟩
          · exact Or.inl ht
          · exact Or.inr ⟨j, hj, ht⟩
        · rintro (ht | ⟨j, hj, ht⟩)
          · exact ⟨i, Or.inl rfl, ht⟩
          · exact ⟨j, Or.inr hj, ht⟩
      rw [heq]
      exact (hT i).union ih
  simpa only [Finset.mem_univ, exists_prop, true_and] using h Finset.univ

noncomputable def thin_of_irreducible {K : Type*} [Field K] (Q : (K[X])[X])
    (hQ : Irreducible Q) (hnoroot : NoGenericRoot Q) : Thin (RootParameters Q) := by
  classical
  by_cases hdeg : Q.natDegree = 0
  · obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp hdeg
    have hc : c ≠ 0 := by intro h; subst c; simpa using hQ.ne_zero
    refine ⟨c.roots.toFinset, 0, (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), ?_⟩
    rintro t ⟨x, hx⟩
    apply Or.inl
    apply Multiset.mem_toFinset.mpr
    apply (c.mem_roots hc).mpr
    simpa using hx
  · have hi : Irreducible (Q.map (algebraMap K[X] (RatFunc K))) :=
      ((hQ.isPrimitive hdeg).irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)).mp hQ
    have hge : 2 ≤ (Q.map (algebraMap K[X] (RatFunc K))).natDegree := by
      have hpos := hi.natDegree_pos
      by_contra h
      have h1 : (Q.map (algebraMap K[X] (RatFunc K))).natDegree = 1 := by omega
      have hdegree : (Q.map (algebraMap K[X] (RatFunc K))).degree = 1 := by
        rw [Polynomial.degree_eq_natDegree hi.ne_zero, h1]
        rfl
      obtain ⟨x, hx⟩ := Polynomial.exists_root_of_degree_eq_one hdegree
      exact hnoroot x hx
    refine ⟨∅, 1, (fun _ => Q), (fun _ => ⟨hi, hge⟩), ?_⟩
    rintro t ⟨x, hx⟩
    exact Or.inr ⟨0, x, hx⟩

noncomputable def thin_rootParameters_of_noGenericRoot {K : Type*} [Field K] (Q : (K[X])[X]) :
    NoGenericRoot Q → Thin (RootParameters Q) := by
  classical
  induction Q using WfDvdMonoid.induction_on_irreducible with
  | zero =>
    intro h
    exact False.elim (h 0 (by simp))
  | unit Q hQ =>
    intro _
    refine ⟨∅, 0, (fun i => Fin.elim0 i), (fun i => Fin.elim0 i), ?_⟩
    rintro t ⟨x, hx⟩
    exact False.elim ((hQ.map (Polynomial.eval₂RingHom (Polynomial.evalRingHom t) x)).ne_zero hx)
  | mul P Q hP hQ ih =>
    intro h
    have hnP : NoGenericRoot P := by
      intro x hx
      apply h x
      simp [Polynomial.map_mul, Polynomial.eval_mul, hx]
    have hnQ : NoGenericRoot Q := by
      intro x hx
      apply h x
      simp [Polynomial.map_mul, Polynomial.eval_mul, hx]
    exact ((thin_of_irreducible Q hQ hnQ).union (ih hnP)).mono
      (rootParameters_mul_subset Q P)

end PCFThin

namespace PCFResolvent
open Polynomial
open scoped BigOperators
open scoped Classical

noncomputable def exists_scalar_avoiding {K L I : Type*} [Field K] [Field L] [Algebra K L]
    [Infinite K] [Fintype I] (P : I → L[X]) (hP : ∀ i, P i ≠ 0) :
    ∃ c : K, ∀ i, (P i).eval (algebraMap K L c) ≠ 0 := by
  classical
  let S : Finset L := Finset.univ.biUnion (fun i => (P i).roots.toFinset)
  have hrange := Set.infinite_range_of_injective (algebraMap K L).injective
  obtain ⟨z, ⟨c, rfl⟩, hc⟩ := hrange.exists_notMem_finset S
  refine ⟨c, ?_⟩
  intro i hi
  apply hc
  apply Finset.mem_biUnion.mpr
  refine ⟨i, Finset.mem_univ _, Multiset.mem_toFinset.mpr ?_⟩
  exact ((P i).mem_roots (hP i)).mpr hi

noncomputable def exists_scalar_reflecting_equality {K L I : Type*} [Field K] [Field L] [Algebra K L]
    [Infinite K] [Fintype I] (P : I → L[X]) :
    ∃ c : K, ∀ i j, (P i).eval (algebraMap K L c) = (P j).eval (algebraMap K L c) ↔
      P i = P j := by
  classical
  let J := {ij : I × I // P ij.1 ≠ P ij.2}
  obtain ⟨c, hc⟩ := exists_scalar_avoiding (K := K)
    (fun ij : J => P ij.val.1 - P ij.val.2)
    (fun ij => sub_ne_zero.mpr ij.property)
  refine ⟨c, fun i j => ⟨?_, fun h => congrArg (fun Q : L[X] => Q.eval (algebraMap K L c)) h⟩⟩
  intro h
  by_contra hne
  exact hc ⟨(i, j), hne⟩ (by simpa only [Polynomial.eval_sub, h, sub_self])

noncomputable def exists_scalar_separating_polynomials {K L I : Type*}
    [Field K] [Field L] [Algebra K L] [Infinite K] [Fintype I]
    (P : I → L[X]) (hinj : Function.Injective P) :
    ∃ c : K, Function.Injective (fun i => (P i).eval (algebraMap K L c)) := by
  obtain ⟨c, hc⟩ := exists_scalar_reflecting_equality (K := K) P
  exact ⟨c, fun i j h => hinj ((hc i j).mp h)⟩

noncomputable def exists_scalar_separating_tuples {K L I : Type*}
    [Field K] [Field L] [Algebra K L] [Infinite K] [Fintype I]
    (d : ℕ) (a : I → Fin d → L) (hinj : Function.Injective a) :
    ∃ c : K, Function.Injective (fun i => (Polynomial.ofFn d (a i)).eval (algebraMap K L c)) :=
  exists_scalar_separating_polynomials (K := K) (fun i => Polynomial.ofFn d (a i))
    ((Polynomial.injective_ofFn d).comp hinj)

section Group
variable {G L : Type*} [Group G] [Fintype G] [Field L]

noncomputable def orbitPolynomial (H : Subgroup G) (v : G → L) (σ : G) : L[X] :=
  ∏ h : H, (X - C (v (σ * h.val)))

noncomputable def orbitPolynomial_right (H : Subgroup G) (v : G → L) (σ : G) (k : H) :
    orbitPolynomial H v (σ * k.val) = orbitPolynomial H v σ := by
  classical
  apply Fintype.prod_equiv (Equiv.mulLeft k)
  intro h
  simp only [Equiv.coe_mulLeft, Subgroup.coe_mul, mul_assoc]

noncomputable def orbitPolynomial_eq_iff (H : Subgroup G) (v : G → L) (hinj : Function.Injective v)
    (σ τ : G) : orbitPolynomial H v σ = orbitPolynomial H v τ ↔ σ⁻¹ * τ ∈ H := by
  classical
  constructor
  · intro heq
    have hτ : (orbitPolynomial H v τ).eval (v τ) = 0 := by
      simp only [orbitPolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      apply Finset.prod_eq_zero (Finset.mem_univ (1 : H))
      simp
    rw [← heq] at hτ
    simp only [orbitPolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C] at hτ
    obtain ⟨h, _, hh⟩ := Finset.prod_eq_zero_iff.mp hτ
    have hτ' : τ = σ * h.val := hinj (sub_eq_zero.mp hh)
    simpa only [hτ', inv_mul_cancel_left] using h.property
  · intro h
    let k : H := ⟨σ⁻¹ * τ, h⟩
    have hk : σ * k.val = τ := by simp [k]
    rw [← hk]
    exact (orbitPolynomial_right H v σ k).symm

end Group

noncomputable def linearForm {K : Type*} [Field K] (d : ℕ) (c : K) :
    MvPolynomial (Fin d) K :=
  ∑ j : Fin d, MvPolynomial.C (c ^ j.val) * MvPolynomial.X j

noncomputable def aeval_linearForm {K L : Type*} [Field K] [Field L] [Algebra K L]
    (d : ℕ) (c : K) (a : Fin d → L) :
    MvPolynomial.aeval a (linearForm d c) = (Polynomial.ofFn d a).eval (algebraMap K L c) := by
  classical
  simp only [linearForm, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
    map_pow, Polynomial.ofFn_eq_sum_monomial, Polynomial.eval_finsetSum,
    Polynomial.eval_monomial]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

noncomputable def invariantPolynomial {K : Type*} [Field K] (d : ℕ)
    (H : Subgroup (Equiv.Perm (Fin d))) (c b : K) : MvPolynomial (Fin d) K :=
  ∏ h : H, (MvPolynomial.C b - MvPolynomial.rename h.val (linearForm d c))

noncomputable def invariantPolynomial_fixed {K : Type*} [Field K] (d : ℕ)
    (H : Subgroup (Equiv.Perm (Fin d))) (c b : K) (k : H) :
    MvPolynomial.rename k.val (invariantPolynomial d H c b) = invariantPolynomial d H c b := by
  classical
  simp only [invariantPolynomial, map_prod, map_sub, MvPolynomial.rename_C,
    MvPolynomial.rename_rename]
  apply Fintype.prod_equiv (Equiv.mulLeft k)
  intro h
  rfl

noncomputable def aeval_renamed_invariant {K L : Type*} [Field K] [Field L] [Algebra K L]
    (d : ℕ) (H : Subgroup (Equiv.Perm (Fin d))) (c b : K) (a : Fin d → L)
    (σ : Equiv.Perm (Fin d)) :
    MvPolynomial.aeval a (MvPolynomial.rename σ (invariantPolynomial d H c b)) =
      (orbitPolynomial H (fun τ => (Polynomial.ofFn d (a ∘ τ)).eval (algebraMap K L c)) σ).eval
        (algebraMap K L b) := by
  classical
  simp only [invariantPolynomial, map_prod, map_sub, MvPolynomial.rename_C,
    MvPolynomial.rename_rename, MvPolynomial.aeval_C, MvPolynomial.aeval_rename,
    aeval_linearForm, orbitPolynomial, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  rfl

noncomputable def exists_invariant_separating_cosets {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Infinite K] (d : ℕ) (a : Fin d → L) (ha : Function.Injective a)
    (H : Subgroup (Equiv.Perm (Fin d))) :
    ∃ c b : K, ∀ σ τ : Equiv.Perm (Fin d),
      MvPolynomial.aeval a (MvPolynomial.rename σ (invariantPolynomial d H c b)) =
        MvPolynomial.aeval a (MvPolynomial.rename τ (invariantPolynomial d H c b)) ↔
      σ⁻¹ * τ ∈ H := by
  classical
  have htuple : Function.Injective (fun σ : Equiv.Perm (Fin d) => a ∘ σ) := by
    intro σ τ h
    apply Equiv.ext
    intro i
    exact ha (congrFun h i)
  obtain ⟨c, hc⟩ := exists_scalar_separating_tuples (K := K) d _ htuple
  let v : Equiv.Perm (Fin d) → L :=
    fun σ => (Polynomial.ofFn d (a ∘ σ)).eval (algebraMap K L c)
  obtain ⟨b, hb⟩ := exists_scalar_reflecting_equality (K := K) (orbitPolynomial H v)
  refine ⟨c, b, ?_⟩
  intro σ τ
  rw [aeval_renamed_invariant, aeval_renamed_invariant]
  exact (hb σ τ).trans (orbitPolynomial_eq_iff H v hc σ τ)

noncomputable def fullResolvent {K : Type*} [Field K] {d : ℕ}
    (θ : MvPolynomial (Fin d) K) : (MvPolynomial (Fin d) K)[X] :=
  ∏ σ : Equiv.Perm (Fin d), (X - C (MvPolynomial.rename σ θ))

noncomputable def fullResolvent_rename {K : Type*} [Field K] {d : ℕ}
    (θ : MvPolynomial (Fin d) K) (τ : Equiv.Perm (Fin d)) :
    (fullResolvent θ).map (MvPolynomial.rename τ).toRingHom = fullResolvent θ := by
  simp only [fullResolvent, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    MvPolynomial.rename_rename]
  apply Fintype.prod_equiv (Equiv.mulLeft τ)
  intro σ
  rfl

noncomputable def fullResolvent_coeff_symmetric {K : Type*} [Field K] {d : ℕ}
    (θ : MvPolynomial (Fin d) K) (j : ℕ) :
    ((fullResolvent θ).coeff j).IsSymmetric := by
  intro τ
  simpa only [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using
    congrArg (fun Q : (MvPolynomial (Fin d) K)[X] => Q.coeff j) (fullResolvent_rename θ τ)

noncomputable def automorphism_aeval {K L : Type*} [Field K] [Field L] [Algebra K L]
    {d : ℕ} (α : Fin d → L) (σ : L ≃ₐ[K] L) (P : MvPolynomial (Fin d) K) :
    σ (MvPolynomial.aeval α P) = MvPolynomial.aeval (fun i => σ (α i)) P := by
  have h : σ.toAlgHom.comp (MvPolynomial.aeval α) =
      MvPolynomial.aeval (fun i => σ (α i)) := by
    ext i
    simp
  exact congrArg (fun f : MvPolynomial (Fin d) K →ₐ[K] L => f P) h

noncomputable def card_le_of_fixed_invariant {K L G : Type*}
    [Field K] [Field L] [Algebra K L] [Group G] [Fintype G]
    (d : ℕ) (α : Fin d → L) (H : Subgroup (Equiv.Perm (Fin d)))
    (θ : MvPolynomial (Fin d) K)
    (hsep : ∀ σ τ : Equiv.Perm (Fin d),
      MvPolynomial.aeval α (MvPolynomial.rename σ θ) =
        MvPolynomial.aeval α (MvPolynomial.rename τ θ) ↔ σ⁻¹ * τ ∈ H)
    (ρ : G →* Equiv.Perm (Fin d)) (hρ : Function.Injective ρ)
    (aut : G → (L ≃ₐ[K] L))
    (hα : ∀ g i, aut g (α i) = α (ρ g i)) (σ : Equiv.Perm (Fin d))
    (hfixed : ∀ g, aut g (MvPolynomial.aeval α (MvPolynomial.rename σ θ)) =
      MvPolynomial.aeval α (MvPolynomial.rename σ θ)) : Fintype.card G ≤ Fintype.card H := by
  have hmem (g : G) : σ⁻¹ * (ρ g * σ) ∈ H := by
    apply (hsep σ (ρ g * σ)).mp
    have h := hfixed g
    rw [automorphism_aeval] at h
    simp only [MvPolynomial.aeval_rename] at h ⊢
    have hc : (fun i => aut g (α i)) ∘ σ = α ∘ (ρ g * σ) := by
      funext i
      exact hα g (σ i)
    rw [hc] at h
    exact h.symm
  let f : G → H := fun g => ⟨σ⁻¹ * (ρ g * σ), hmem g⟩
  apply Fintype.card_le_of_injective f
  intro g h heq
  apply hρ
  have hv := congrArg (fun k : H => k.val) heq
  exact mul_right_cancel (mul_left_cancel hv)

noncomputable def fullResolvent_no_fixed_root {K L G : Type*}
    [Field K] [Field L] [Algebra K L] [Group G] [Fintype G]
    (d : ℕ) (α : Fin d → L) (H : Subgroup (Equiv.Perm (Fin d)))
    (θ : MvPolynomial (Fin d) K)
    (hsep : ∀ σ τ : Equiv.Perm (Fin d),
      MvPolynomial.aeval α (MvPolynomial.rename σ θ) =
        MvPolynomial.aeval α (MvPolynomial.rename τ θ) ↔ σ⁻¹ * τ ∈ H)
    (ρ : G →* Equiv.Perm (Fin d)) (hρ : Function.Injective ρ)
    (aut : G → (L ≃ₐ[K] L)) (hα : ∀ g i, aut g (α i) = α (ρ g i))
    (hcard : Fintype.card H < Fintype.card G) (r : L) (hr : ∀ g, aut g r = r) :
    ((fullResolvent θ).map (MvPolynomial.aeval α).toRingHom).eval r ≠ 0 := by
  intro hroot
  simp only [fullResolvent, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at hroot
  obtain ⟨σ, _, hσ⟩ := Finset.prod_eq_zero_iff.mp hroot
  have heq := sub_eq_zero.mp hσ
  simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at heq
  have hfixed (g : G) : aut g (MvPolynomial.aeval α (MvPolynomial.rename σ θ)) =
      MvPolynomial.aeval α (MvPolynomial.rename σ θ) := by
    rw [← heq, hr]
  exact (Nat.not_le_of_gt hcard) (card_le_of_fixed_invariant d α H θ hsep ρ hρ aut hα σ hfixed)

noncomputable def symmetricEvaluation {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (d : ℕ) (s : Fin d → A) : MvPolynomial.symmetricSubalgebra (Fin d) K →ₐ[K] A :=
  (MvPolynomial.aeval s).comp
    (MvPolynomial.esymmAlgEquiv (Fin d) K (Fintype.card_fin d)).symm.toAlgHom

noncomputable def symmetricEvaluation_commutes {K A L : Type*} [Field K] [CommRing A] [CommRing L]
    [Algebra K A] [Algebra K L] (d : ℕ) (s : Fin d → A) (α : Fin d → L)
    (φ : A →ₐ[K] L)
    (hs : ∀ j : Fin d, φ (s j) =
      MvPolynomial.aeval α (MvPolynomial.esymm (Fin d) K (j.val + 1)))
    (P : MvPolynomial.symmetricSubalgebra (Fin d) K) :
    φ (symmetricEvaluation d s P) = MvPolynomial.aeval α P.val := by
  obtain ⟨Q, rfl⟩ :=
    (MvPolynomial.esymmAlgEquiv (Fin d) K (Fintype.card_fin d)).surjective P
  simp only [symmetricEvaluation, AlgHom.comp_apply, AlgEquiv.toAlgHom_eq_coe,
    AlgEquiv.coe_algHom, AlgEquiv.symm_apply_apply]
  change φ (MvPolynomial.aeval s Q) =
    MvPolynomial.aeval α (MvPolynomial.esymmAlgHom (Fin d) K d Q).val
  rw [MvPolynomial.esymmAlgHom_apply, MvPolynomial.comp_aeval_apply,
    MvPolynomial.comp_aeval_apply]
  have hfun : (fun i => φ (s i)) =
      (fun i : Fin d => MvPolynomial.aeval α (MvPolynomial.esymm (Fin d) K (i.val + 1))) :=
    funext hs
  rw [hfun]

noncomputable def liftedResolvent {K : Type*} [Field K] {d : ℕ}
    (θ : MvPolynomial (Fin d) K) :
    (MvPolynomial.symmetricSubalgebra (Fin d) K)[X] :=
  Polynomial.ofFn ((fullResolvent θ).natDegree + 1)
    (fun j => ⟨(fullResolvent θ).coeff j.val, fullResolvent_coeff_symmetric θ j.val⟩)

noncomputable def liftedResolvent_coeff {K : Type*} [Field K] {d : ℕ}
    (θ : MvPolynomial (Fin d) K) (j : ℕ) :
    ((liftedResolvent θ).coeff j).val = (fullResolvent θ).coeff j := by
  by_cases hj : j < (fullResolvent θ).natDegree + 1
  · simp only [liftedResolvent, Polynomial.ofFn_coeff_eq_val_of_lt _ hj]
  · have hge : (fullResolvent θ).natDegree + 1 ≤ j := Nat.le_of_not_lt hj
    have hz : (fullResolvent θ).coeff j = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp only [liftedResolvent, Polynomial.ofFn_coeff_eq_zero_of_ge _ hge, ZeroMemClass.coe_zero, hz]

noncomputable def descendedResolvent {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {d : ℕ} (s : Fin d → A) (θ : MvPolynomial (Fin d) K) : A[X] :=
  (liftedResolvent θ).map (symmetricEvaluation d s).toRingHom

noncomputable def descendedResolvent_specializes {K A L : Type*} [Field K] [CommRing A] [CommRing L]
    [Algebra K A] [Algebra K L] {d : ℕ} (s : Fin d → A)
    (θ : MvPolynomial (Fin d) K) (α : Fin d → L) (φ : A →ₐ[K] L)
    (hs : ∀ j : Fin d, φ (s j) =
      MvPolynomial.aeval α (MvPolynomial.esymm (Fin d) K (j.val + 1))) :
    (descendedResolvent s θ).map φ.toRingHom =
      (fullResolvent θ).map (MvPolynomial.aeval α).toRingHom := by
  ext j
  simp only [descendedResolvent, Polynomial.coeff_map,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  rw [symmetricEvaluation_commutes d s α φ hs, liftedResolvent_coeff]

noncomputable def elementaryImages {A : Type*} [CommRing A] (d : ℕ) (F : A[X]) : Fin d → A :=
  fun j => (-1) ^ (j.val + 1) * F.coeff (d - (j.val + 1))

noncomputable def elementaryImages_eval_of_factorization {K A L : Type*}
    [Field K] [CommRing A] [Field L] [Algebra K A] [Algebra K L]
    (d : ℕ) (F : A[X]) (φ : A →ₐ[K] L) (α : Fin d → L)
    (hfactor : F.map φ.toRingHom = ∏ i : Fin d, (X - C (α i))) (j : Fin d) :
    φ (elementaryImages d F j) =
      MvPolynomial.aeval α (MvPolynomial.esymm (Fin d) K (j.val + 1)) := by
  let S : Multiset L := Finset.univ.val.map α
  have hcard : S.card = d := by simp [S]
  have hprod : (S.map (fun x => X - C x)).prod = ∏ i : Fin d, (X - C (α i)) := by
    simp only [S, Multiset.map_map, Finset.prod, Function.comp_apply]
  have hv := Multiset.prod_X_sub_C_coeff S (k := d - (j.val + 1))
    (by rw [hcard]; omega)
  have hsub : d - (d - (j.val + 1)) = j.val + 1 := by omega
  have hcoeff : φ (F.coeff (d - (j.val + 1))) =
      (-1) ^ (j.val + 1) * S.esymm (j.val + 1) := by
    have hh := congrArg (fun Q : L[X] => Q.coeff (d - (j.val + 1))) hfactor
    simp only [Polynomial.coeff_map, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at hh
    rw [hh, ← hprod]
    simpa only [hcard, hsub] using hv
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm]
  change φ ((-1) ^ (j.val + 1) * F.coeff (d - (j.val + 1))) = S.esymm (j.val + 1)
  rw [map_mul, map_pow, map_neg, map_one, hcoeff, ← mul_assoc, ← mul_pow]
  simp only [neg_mul_neg, one_mul, one_pow]

noncomputable def coefficientResolvent_specializes {K A L : Type*}
    [Field K] [CommRing A] [Field L] [Algebra K A] [Algebra K L]
    (d : ℕ) (F : A[X]) (θ : MvPolynomial (Fin d) K)
    (φ : A →ₐ[K] L) (α : Fin d → L)
    (hfactor : F.map φ.toRingHom = ∏ i : Fin d, (X - C (α i))) :
    (descendedResolvent (elementaryImages d F) θ).map φ.toRingHom =
      (fullResolvent θ).map (MvPolynomial.aeval α).toRingHom :=
  descendedResolvent_specializes _ θ α φ (elementaryImages_eval_of_factorization d F φ α hfactor)

noncomputable def invariantValue_fixed {K L : Type*} [Field K] [Field L] [Algebra K L]
    (d : ℕ) (H : Subgroup (Equiv.Perm (Fin d))) (c b : K) (α : Fin d → L)
    (g : L ≃ₐ[K] L) (ρ : Equiv.Perm (Fin d)) (hρ : ρ ∈ H)
    (hα : ∀ i, g (α i) = α (ρ i)) :
    g (MvPolynomial.aeval α (invariantPolynomial d H c b)) =
      MvPolynomial.aeval α (invariantPolynomial d H c b) := by
  rw [automorphism_aeval]
  have h : (fun i => g (α i)) = α ∘ ρ := by
    funext i
    exact hα i
  rw [h, ← MvPolynomial.aeval_rename, invariantPolynomial_fixed d H c b ⟨ρ, hρ⟩]

noncomputable def invariantValue_in_base {K L : Type*} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L]
    (d : ℕ) (H : Subgroup (Equiv.Perm (Fin d))) (c b : K) (α : Fin d → L)
    (hperm : ∀ g : L ≃ₐ[K] L, ∃ ρ : H, ∀ i, g (α i) = α (ρ.val i)) :
    ∃ r : K, algebraMap K L r = MvPolynomial.aeval α (invariantPolynomial d H c b) := by
  apply (IsGalois.mem_range_algebraMap_iff_fixed _).mpr
  intro g
  obtain ⟨ρ, hρ⟩ := hperm g
  exact invariantValue_fixed d H c b α g ρ.val ρ.property hρ

end PCFResolvent

namespace PCFGenericSpecialization
open Polynomial PCFThin PCFResolvent
open scoped Classical BigOperators

noncomputable def genericCoefficientHom {K L : Type*} [Field K] [Field L] [Algebra K L]
    (ψ : RatFunc K →ₐ[K] L) : K[X] →ₐ[K] L :=
  ψ.comp (IsScalarTower.toAlgHom K K[X] (RatFunc K))

noncomputable def resolvent_no_generic_root {K L G : Type*}
    [Field K] [Field L] [Algebra K L] [Group G] [Fintype G]
    (d : ℕ) (F : (K[X])[X]) (ψ : RatFunc K →ₐ[K] L) (α : Fin d → L)
    (hfactor : F.map (genericCoefficientHom ψ).toRingHom = ∏ i : Fin d, (X - C (α i)))
    (H : Subgroup (Equiv.Perm (Fin d))) (θ : MvPolynomial (Fin d) K)
    (hsep : ∀ σ τ : Equiv.Perm (Fin d),
      MvPolynomial.aeval α (MvPolynomial.rename σ θ) =
        MvPolynomial.aeval α (MvPolynomial.rename τ θ) ↔ σ⁻¹ * τ ∈ H)
    (ρ : G →* Equiv.Perm (Fin d)) (hρ : Function.Injective ρ)
    (aut : G → (L ≃ₐ[K] L)) (hα : ∀ g i, aut g (α i) = α (ρ g i))
    (hfix : ∀ g r, aut g (ψ r) = ψ r) (hcard : Fintype.card H < Fintype.card G) :
    NoGenericRoot (descendedResolvent (elementaryImages d F) θ) := by
  let Q := descendedResolvent (elementaryImages d F) θ
  intro r hr
  have heval : ψ ((Q.map (algebraMap K[X] (RatFunc K))).eval r) =
      (Q.map (genericCoefficientHom ψ).toRingHom).eval (ψ r) := by
    rw [Polynomial.eval_map, Polynomial.eval_map]
    change ψ.toRingHom (Q.eval₂ (algebraMap K[X] (RatFunc K)) r) =
      Q.eval₂ (ψ.toRingHom.comp (algebraMap K[X] (RatFunc K))) (ψ.toRingHom r)
    exact Polynomial.hom_eval₂ Q (algebraMap K[X] (RatFunc K)) ψ.toRingHom r
  have h := congrArg ψ hr
  rw [heval, map_zero] at h
  have hres := coefficientResolvent_specializes d F θ (genericCoefficientHom ψ) α hfactor
  change (Q.map (genericCoefficientHom ψ).toRingHom).eval (ψ r) = 0 at h
  rw [hres] at h
  exact fullResolvent_no_fixed_root d α H θ hsep ρ hρ aut hα hcard (ψ r)
    (fun g => hfix g r) h

noncomputable def specializationHom {K M : Type*} [Field K] [Field M] [Algebra K M]
    (t : K) : K[X] →ₐ[K] M :=
  (IsScalarTower.toAlgHom K K M).comp (Polynomial.aeval t)

noncomputable def specializationHom_toRingHom {K M : Type*} [Field K] [Field M] [Algebra K M]
    (t : K) : (specializationHom (M := M) t).toRingHom =
      (algebraMap K M).comp (Polynomial.evalRingHom t) := by
  ext c <;> simp [specializationHom, Polynomial.aeval_def]

noncomputable def specialized_resolvent_root {K M : Type*}
    [Field K] [Field M] [Algebra K M] [FiniteDimensional K M] [IsGalois K M]
    (d : ℕ) (F : (K[X])[X]) (t : K) (β : Fin d → M)
    (hfactor : F.map (specializationHom t).toRingHom = ∏ i : Fin d, (X - C (β i)))
    (H : Subgroup (Equiv.Perm (Fin d))) (c b : K)
    (hperm : ∀ g : M ≃ₐ[K] M, ∃ ρ : H, ∀ i, g (β i) = β (ρ.val i)) :
    t ∈ RootParameters
      (descendedResolvent (elementaryImages d F) (invariantPolynomial d H c b)) := by
  let θ := invariantPolynomial d H c b
  let Q := descendedResolvent (elementaryImages d F) θ
  obtain ⟨r, hr⟩ := invariantValue_in_base d H c b β hperm
  have hzero : ((fullResolvent θ).map (MvPolynomial.aeval β).toRingHom).eval
      (algebraMap K M r) = 0 := by
    simp only [fullResolvent, Polynomial.map_prod, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C]
    apply Finset.prod_eq_zero (Finset.mem_univ (1 : Equiv.Perm (Fin d)))
    simpa only [Equiv.Perm.coe_one, MvPolynomial.rename_id_apply, sub_eq_zero,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, θ] using hr
  have hres := coefficientResolvent_specializes d F θ (specializationHom t) β hfactor
  rw [← hres] at hzero
  have heval : (Q.map (specializationHom (M := M) t).toRingHom).eval (algebraMap K M r) =
      algebraMap K M (Q.eval₂ (Polynomial.evalRingHom t) r) := by
    rw [Polynomial.eval_map, specializationHom_toRingHom, ← Polynomial.hom_eval₂]
  refine ⟨r, ?_⟩
  apply (algebraMap K M).injective
  rw [map_zero, ← heval]
  exact hzero

noncomputable def exists_thin_cover_of_smaller_root_groups {K L G : Type*}
    [Field K] [Infinite K] [Field L] [Algebra K L] [Group G] [Fintype G]
    (d : ℕ) (F : (K[X])[X]) (ψ : RatFunc K →ₐ[K] L) (α : Fin d → L)
    (ha : Function.Injective α)
    (hfactor : F.map (genericCoefficientHom ψ).toRingHom = ∏ i : Fin d, (X - C (α i)))
    (ρ : G →* Equiv.Perm (Fin d)) (hρ : Function.Injective ρ)
    (aut : G → (L ≃ₐ[K] L)) (hα : ∀ g i, aut g (α i) = α (ρ g i))
    (hfix : ∀ g r, aut g (ψ r) = ψ r) :
    ∃ T : Set K, Thin T ∧
      ∀ (t : K) (M : Type*) [Field M] [Algebra K M]
        [FiniteDimensional K M] [IsGalois K M] (β : Fin d → M),
        F.map (specializationHom t).toRingHom = ∏ i : Fin d, (X - C (β i)) →
        ∀ H : Subgroup (Equiv.Perm (Fin d)), Fintype.card H < Fintype.card G →
          (∀ g : M ≃ₐ[K] M, ∃ π : H, ∀ i, g (β i) = β (π.val i)) → t ∈ T := by
  let J := {H : Subgroup (Equiv.Perm (Fin d)) // Fintype.card H < Fintype.card G}
  letI : Fintype J := Fintype.ofFinite _
  have hex (H : J) := exists_invariant_separating_cosets (K := K) d α ha H.val
  choose c b hsep using hex
  let θ : J → MvPolynomial (Fin d) K := fun H => invariantPolynomial d H.val (c H) (b H)
  let Q : J → (K[X])[X] := fun H => descendedResolvent (elementaryImages d F) (θ H)
  have hn (H : J) : NoGenericRoot (Q H) :=
    resolvent_no_generic_root d F ψ α hfactor H.val (θ H) (hsep H) ρ hρ aut hα hfix H.property
  let T : Set K := {t | ∃ H : J, t ∈ RootParameters (Q H)}
  refine ⟨T, Thin.finite_exists (fun H => RootParameters (Q H))
    (fun H => thin_rootParameters_of_noGenericRoot (Q H) (hn H)), ?_⟩
  intro t M _ _ _ _ β hβ H hH hperm
  exact ⟨⟨H, hH⟩, specialized_resolvent_root d F t β hβ H (c ⟨H, hH⟩) (b ⟨H, hH⟩) hperm⟩

end PCFGenericSpecialization

namespace PCFRootFactorFamily
open Polynomial
open scoped Classical BigOperators

noncomputable def family {K : Type*} [Field K] (P : K[X]) : (K[X])[X] :=
  C (C P.leadingCoeff⁻¹) * (P.map C - C X)

noncomputable def family_map {K L : Type*} [Field K] [Field L] [Algebra K L]
    (P : K[X]) (η : K[X] →ₐ[K] L) :
    (family P).map η.toRingHom =
      C (algebraMap K L P.leadingCoeff⁻¹) *
        (P.map (algebraMap K L) - C (η X)) := by
  have hC : η.toRingHom.comp C = algebraMap K L := by
    apply RingHom.ext
    intro c
    exact η.commutes c
  simp only [family, Polynomial.map_mul, Polynomial.map_sub,
    Polynomial.map_C, Polynomial.map_map, hC]
  rw [show η.toRingHom (C P.leadingCoeff⁻¹) = algebraMap K L P.leadingCoeff⁻¹
    from η.commutes _] <;> rfl

noncomputable def normalized_monic {K L : Type*} [Field K] [Field L]
    (φ : K →+* L) (P : K[X]) (hP : 0 < P.natDegree) (t : L) :
    (C (φ P.leadingCoeff⁻¹) * (P.map φ - C t)).Monic := by
  have hP0 : P ≠ 0 := by intro h; simp [h] at hP
  have hlc : (P.map φ - C t).leadingCoeff = φ P.leadingCoeff := by
    rw [Polynomial.leadingCoeff_sub_of_degree_lt,
      Polynomial.leadingCoeff_map]
    exact Polynomial.degree_C_le.trans_lt
      (Polynomial.natDegree_pos_iff_degree_pos.mp (by simpa only [Polynomial.natDegree_map] using hP))
  apply Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one
  rw [hlc, map_inv₀, inv_mul_cancel₀]
  simpa only [map_zero] using φ.injective.ne (Polynomial.leadingCoeff_ne_zero.mpr hP0)

noncomputable def normalized_degree {K L : Type*} [Field K] [Field L]
    (φ : K →+* L) (P : K[X]) (hP : 0 < P.natDegree) (t : L) :
    (C (φ P.leadingCoeff⁻¹) * (P.map φ - C t)).natDegree = P.natDegree := by
  have hP0 : P ≠ 0 := by intro h; simp [h] at hP
  rw [Polynomial.natDegree_C_mul, Polynomial.natDegree_sub_C,
    Polynomial.natDegree_map]
  simpa only [map_zero] using φ.injective.ne (inv_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP0))

noncomputable def monic_eq_prod_of_roots {L : Type*} [Field L] (Q : L[X]) (d : ℕ)
    (hm : Q.Monic) (hd : Q.natDegree = d) (α : Fin d → L)
    (ha : Function.Injective α) (hr : ∀ i, Q.eval (α i) = 0) :
    Q = ∏ i : Fin d, (X - C (α i)) := by
  let S : Finset L := Finset.univ.image α
  have hS : ∀ x ∈ S, Q.eval x = 0 := by
    intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hr i
  have hcard : S.card = d := by
    dsimp only [S]
    rw [Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_fin]
  have hroots : Q.roots = S.val :=
    Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero hS (by rw [hd, hcard]) hm.ne_zero
  have hprod : (Q.roots.map (X - C ·)).prod = Q :=
    Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (by rw [hroots]; exact hcard.trans hd.symm)
  calc
    Q = ∏ x ∈ S, (X - C x) := by
      rw [← hprod, hroots]
      rfl
    _ = ∏ i : Fin d, (X - C (α i)) := by
      dsimp only [S]
      rw [Finset.prod_image]
      exact ha.injOn

noncomputable def family_factor {K L : Type*} [Field K] [Field L] [Algebra K L]
    (P : K[X]) (hP : 0 < P.natDegree) (η : K[X] →ₐ[K] L)
    (d : ℕ) (hd : P.natDegree = d) (α : Fin d → L)
    (ha : Function.Injective α)
    (hr : ∀ i, (P.map (algebraMap K L)).eval (α i) = η X) :
    (family P).map η.toRingHom = ∏ i : Fin d, (X - C (α i)) := by
  rw [family_map]
  apply monic_eq_prod_of_roots _ d
    (normalized_monic (algebraMap K L) P hP _)
    ((normalized_degree (algebraMap K L) P hP _).trans hd) α ha
  intro i
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, hr, sub_self, mul_zero]

end PCFRootFactorFamily

namespace PCFActionCardinality
open Polynomial
open scoped Classical

noncomputable def card_range_conjugate {G X Y : Type*} [Group G]
    (a : G →* Equiv.Perm X) (b : G →* Equiv.Perm Y) (E : X ≃ Y)
    (hc : ∀ g x, E (a g x) = b g (E x)) :
    Nat.card a.range = Nat.card b.range := by
  have hb : b = E.permCongrHom.toMonoidHom.comp a := by
    apply MonoidHom.ext
    intro g
    apply Equiv.ext
    intro y
    change b g y = E (a g (E.symm y))
    rw [hc, Equiv.apply_symm_apply]
  rw [hb, MonoidHom.range_comp]
  exact Nat.card_congr (a.range.equivMapOfInjective
    E.permCongrHom.toMonoidHom E.permCongrHom.injective).toEquiv

noncomputable def card_range_top {G : Type*} [Group G] {n : ℕ} (a : G →* PCFTree.Aut n) :
    Nat.card a.range = Nat.card ((PCFTree.levelHom n n le_rfl).comp a).range := by
  rw [MonoidHom.range_comp]
  exact Nat.card_congr (a.range.equivMapOfInjective (PCFTree.levelHom n n le_rfl)
    (by intro g h heq; exact PCFTree.top_determines n g h heq)).toEquiv

end PCFActionCardinality

namespace PCFGenericThinOrder
open Polynomial PCFTree PCFRootTree PCFRamification PCFRootFactorFamily
open PCFGenericSpecialization PCFThin
open scoped Classical BigOperators

noncomputable def wordFin (n : ℕ) : Word n ≃ Fin (3 ^ n) :=
  Fintype.equivFinOfCardEq (by simp only [Word, Fintype.card_fun, Fintype.card_fin])

section
variable {K L : Type*} [Field K] [CharZero K] [Field L]
variable [Algebra K L] [Algebra (RatFunc K) L] [IsScalarTower K (RatFunc K) L]
variable [IsAlgClosed L]

noncomputable def exists_thin_generic_tree_order (P : K[X]) (hP : P.natDegree = 3) (n : ℕ) :
    ∃ T : Set K, Thin T ∧
      ∀ (t : K), t ∉ T → ∀ (M : Type*) [Field M] [Algebra K M]
        [FiniteDimensional K M] [IsGalois K M] (β : Fin (3 ^ n) → M),
        (family (iteratePolynomial P n)).map (specializationHom t).toRingHom =
            ∏ i : Fin (3 ^ n), (X - C (β i)) →
        ∀ H : Subgroup (Equiv.Perm (Fin (3 ^ n))),
          (∀ g : M ≃ₐ[K] M, ∃ π : H, ∀ i, g (β i) = β (π.val i)) →
          Nat.card (PCFGenericTree.Gamma (L := L) P hP n) ≤ Nat.card H := by
  let G := PCFGenericTree.Gamma (L := L) P hP n
  let E := PCFGenericTree.childLabels (L := L) P hP
  let f := (P.map (algebraMap K L)).eval
  let p := PCFGenericTree.parameter (K := K) (L := L)
  let W := wordFin n
  let α : Fin (3 ^ n) → L := fun i => ((labels f p E n).symm (W.symm i)).val
  have ha : Function.Injective α :=
    Subtype.val_injective.comp ((labels f p E n).symm.injective.comp W.symm.injective)
  let ψ : RatFunc K →ₐ[K] L := IsScalarTower.toAlgHom K (RatFunc K) L
  have hX : genericCoefficientHom ψ X = p := by
    change algebraMap (RatFunc K) L (algebraMap K[X] (RatFunc K) X) = _
    rw [RatFunc.algebraMap_X]
    rfl
  have hdegree : (iteratePolynomial P n).natDegree = 3 ^ n := by
    rw [natDegree_iteratePolynomial, hP]
  have hpos : 0 < (iteratePolynomial P n).natDegree := by
    rw [hdegree]
    positivity
  have hfactor : (family (iteratePolynomial P n)).map
      (genericCoefficientHom ψ).toRingHom = ∏ i : Fin (3 ^ n), (X - C (α i)) := by
    apply family_factor _ hpos _ _ hdegree α ha
    intro i
    rw [iteratePolynomial_map, eval_iteratePolynomial, hX]
    exact ((labels f p E n).symm (W.symm i)).property
  let ρ : G →* Equiv.Perm (Fin (3 ^ n)) :=
    W.permCongrHom.toMonoidHom.comp (PCFGenericTree.faithfulLeafHom P hP n)
  have hρ : Function.Injective ρ :=
    W.permCongrHom.injective.comp (PCFGenericTree.faithfulLeafHom_injective P hP n)
  let τ : G → (L ≃ₐ[RatFunc K] L) := fun g => Classical.choose g.property
  have hτ (g : G) : PCFGenericTree.actionHom P hP n (τ g) = g.val :=
    Classical.choose_spec g.property
  let aut : G → (L ≃ₐ[K] L) := fun g => (τ g).restrictScalars K
  have hα (g : G) (i : Fin (3 ^ n)) : aut g (α i) = α (ρ g i) := by
    have h := valueAt_actionHom f p PCFGenericTree.automorphismAction
      (PCFGenericTree.evaluation_commutes P) PCFGenericTree.parameter_fixed
      E n (τ g) n le_rfl (W.symm i)
    change valueAt f p E n
      (atLevel (PCFGenericTree.actionHom P hP n (τ g)) n le_rfl (W.symm i)) = _ at h
    rw [hτ] at h
    change (τ g) (valueAt f p E n (W.symm i)) =
      valueAt f p E n (W.symm (W (atLevel g.val n le_rfl (W.symm i))))
    rw [Equiv.symm_apply_apply]
    exact h.symm
  have hfix (g : G) (r : RatFunc K) : aut g (ψ r) = ψ r := (τ g).commutes r
  obtain ⟨T, hT, hcover⟩ := exists_thin_cover_of_smaller_root_groups
    (3 ^ n) (family (iteratePolynomial P n)) ψ α ha hfactor ρ hρ aut hα hfix
  refine ⟨T, hT, ?_⟩
  intro t ht M _ _ _ _ β hβ H hperm
  by_contra hn
  have hcard : Fintype.card H < Fintype.card G := by
    simpa only [Nat.card_eq_fintype_card] using Nat.lt_of_not_ge hn
  exact ht (hcover t M β hβ H hcard hperm)

end
end PCFGenericThinOrder

namespace PCFSpecializedTreeOrder
open Polynomial PCFTree PCFRootTree PCFRamification PCFRootVandermonde
open PCFRootFactorFamily PCFActionCardinality PCFGenericSpecialization PCFGenericThinOrder
open scoped Classical BigOperators

noncomputable def rootSetLevel {K L : Type*} [Field K] [Field L] [Algebra K L]
    (P : K[X]) (hP : P.natDegree = 3) (t : K) (n : ℕ) :
    (iteratePolynomial P n - C t).rootSet L ≃
      Roots (P.map (algebraMap K L)).eval (algebraMap K L t) n := by
  have hQ : iteratePolynomial P n - C t ≠ 0 := by
    apply Polynomial.ne_zero_of_natDegree_gt
    rw [Polynomial.natDegree_sub_C, natDegree_iteratePolynomial, hP]
    positivity
  have hmem (x : L) : x ∈ (iteratePolynomial P n - C t).rootSet L ↔
      (P.map (algebraMap K L)).eval^[n] x = algebraMap K L t := by
    rw [Polynomial.mem_rootSet_of_ne hQ]
    simp only [Polynomial.aeval_def, ← Polynomial.eval_map,
      Polynomial.map_sub, Polynomial.map_C, Polynomial.eval_sub,
      Polynomial.eval_C, sub_eq_zero, iteratePolynomial_map, eval_iteratePolynomial]
  exact
    { toFun := fun x => ⟨x.val, (hmem x.val).mp x.property⟩
      invFun := fun x => ⟨x.val, (hmem x.val).mpr x.property⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun _ => Subtype.ext rfl }

noncomputable def card_tree_image {K L : Type*} [Field K] [Field L] [Algebra K L]
    [Normal K L] [IsAlgClosed L] (P : K[X]) (hP : P.natDegree = 3)
    (t : K) (E : Orders (L := L) P t) (n : ℕ) :
    Nat.card (treeAction P t E n).range = Nat.card (iteratePolynomial P n - C t).Gal := by
  let Q := iteratePolynomial P n - C t
  letI : Fact ((Q.map (algebraMap K L)).Splits) := ⟨IsAlgClosed.splits _⟩
  let a := (Polynomial.Gal.galActionHom Q L).comp (Polynomial.Gal.restrict Q L)
  let b := (levelHom n n le_rfl).comp (treeAction P t E n)
  let R := (rootSetLevel (L := L) P hP t n).trans
    (labels (P.map (algebraMap K L)).eval (algebraMap K L t) E n)
  have hc (g : L ≃ₐ[K] L) (x : Q.rootSet L) : R (a g x) = b g (R x) := by
    change labels _ _ E n (rootSetLevel P hP t n (a g x)) =
      wordAction _ _ scalarAction (eval_commutes P) (fixed_parameter t) E g n
        (labels _ _ E n (rootSetLevel P hP t n x))
    rw [wordAction_label]
    apply congrArg (labels _ _ E n)
    apply Subtype.ext
    exact Polynomial.Gal.galActionHom_restrict Q L g x
  calc
    Nat.card (treeAction P t E n).range = Nat.card b.range := card_range_top _
    _ = Nat.card a.range := (card_range_conjugate a b R hc).symm
    _ = Nat.card Q.Gal := PCFAbsoluteRootImage.card_absolute_root_image Q

section
variable {K L : Type*} [Field K] [CharZero K] [Field L]
variable [Algebra K L] [Algebra (RatFunc K) L] [IsScalarTower K (RatFunc K) L]
variable [IsAlgClosed L]

noncomputable def exists_thin_tree_image_lower (P : K[X]) (hP : P.natDegree = 3) (n : ℕ) :
    ∃ T : Set K, PCFThin.Thin T ∧ ∀ t : K, t ∉ T →
      ∀ E : Orders (L := AlgebraicClosure K) P t,
        Nat.card (PCFGenericTree.Gamma (L := L) P hP n) ≤
          Nat.card (treeAction P t E n).range := by
  obtain ⟨T, hthin, hT⟩ := exists_thin_generic_tree_order (L := L) P hP n
  refine ⟨T, hthin, ?_⟩
  intro t ht E
  let A := AlgebraicClosure K
  let Q := iteratePolynomial P n - C t
  let M := Q.SplittingField
  letI : IsGalois K M := ⟨⟩
  letI : Fact ((Q.map (algebraMap K A)).Splits) := ⟨IsAlgClosed.splits _⟩
  letI : Fact ((Q.map (algebraMap K M)).Splits) := ⟨Polynomial.SplittingField.splits Q⟩
  let R : Q.rootSet M ≃ Fin (3 ^ n) :=
    (Polynomial.Gal.rootsEquivRoots Q A).trans
      ((rootSetLevel (L := A) P hP t n).trans
        ((labels (P.map (algebraMap K A)).eval (algebraMap K A t) E n).trans (wordFin n)))
  let β : Fin (3 ^ n) → M := fun i => (R.symm i).val
  have hβ : Function.Injective β := Subtype.val_injective.comp R.symm.injective
  have hdegree : (iteratePolynomial P n).natDegree = 3 ^ n := by
    rw [natDegree_iteratePolynomial, hP]
  have hpos : 0 < (iteratePolynomial P n).natDegree := by rw [hdegree]; positivity
  have hfactor : (family (iteratePolynomial P n)).map (specializationHom t).toRingHom =
      ∏ i : Fin (3 ^ n), (X - C (β i)) := by
    apply family_factor _ hpos _ _ hdegree β hβ
    intro i
    have h := (Polynomial.mem_rootSet.mp (R.symm i).property).2
    change Polynomial.aeval (β i) Q = 0 at h
    have hx : specializationHom (M := M) t X = algebraMap K M t := by
      change algebraMap K M ((Polynomial.aeval t) X) = _
      simp only [Polynomial.aeval_X]
    rw [hx]
    simpa only [Q, Polynomial.aeval_def, ← Polynomial.eval_map,
      Polynomial.map_sub, Polynomial.map_C, Polynomial.eval_sub,
      Polynomial.eval_C, sub_eq_zero] using h
  let ρ : Q.Gal →* Equiv.Perm (Fin (3 ^ n)) :=
    R.permCongrHom.toMonoidHom.comp (Polynomial.Gal.galActionHom Q M)
  have hρ : Function.Injective ρ :=
    R.permCongrHom.injective.comp (Polynomial.Gal.galActionHom_injective Q M)
  have hperm (g : M ≃ₐ[K] M) : ∃ π : ρ.range, ∀ i, g (β i) = β (π.val i) := by
    refine ⟨⟨ρ (Polynomial.Gal.restrict Q M g), ⟨_, rfl⟩⟩, ?_⟩
    intro i
    change g (R.symm i).val =
      (R.symm (R (Polynomial.Gal.galActionHom Q M
        (Polynomial.Gal.restrict Q M g) (R.symm i)))).val
    rw [Equiv.symm_apply_apply]
    exact (Polynomial.Gal.galActionHom_restrict Q M g (R.symm i)).symm
  have hbound := hT t ht M β hfactor ρ.range hperm
  have hcard : Nat.card ρ.range = Nat.card Q.Gal :=
    (Nat.card_congr (MonoidHom.ofInjective hρ).toEquiv).symm
  rw [hcard] at hbound
  rw [card_tree_image P hP t E n]
  exact hbound

end
end PCFSpecializedTreeOrder

namespace PCFModelRealization
open Polynomial PCFTree PCFRootTree PCFRootVandermonde PCFModelCounts
open PCFModelSignProducts
open OMA.S_arxiv_2502_16202 (ModelClass ModelSigns FollowsModel LevelRoots evaluate ChildPermutations)
open scoped Classical

noncomputable def complete_model_range {n : ℕ} (c : ModelClass) (H : Subgroup (Aut n))
    (hu : ∀ g ∈ H, ModelSigns c (readPortrait g))
    (hc : allowedCard c n ≤ Nat.card H) :
    ∀ g : Aut n, ModelSigns c (readPortrait g) ↔ g ∈ H := by
  let A := {g : Aut n // NormalizedSigns c (readPortrait g)}
  let j : H → A := fun g => ⟨g.val, (modelSigns_iff_normalized c _).mp (hu g.val g.property)⟩
  have hj : Function.Injective j := by
    intro g h hgh
    have hv : (j g).val = (j h).val := congrArg (fun x : A => x.val) hgh
    exact Subtype.ext hv
  have hs : Function.Surjective j := (hj.bijective_of_nat_card_le hc).2
  intro g
  constructor
  · intro hg
    obtain ⟨h, hh⟩ := hs ⟨g, (modelSigns_iff_normalized c _).mp hg⟩
    have heq : h.val = g := congrArg (fun x : A => x.val) hh
    exact heq ▸ h.property
  · exact hu g

noncomputable def evaluate_eq {K : Type*} [Field K] (P : K[X]) :
    evaluate P = (P.map (algebraMap K (AlgebraicClosure K))).eval := by
  funext x
  simp only [evaluate, Polynomial.eval_map]

noncomputable def registeredRoots {K : Type*} [Field K] (P : K[X]) (t : K) (d : ℕ) :
    LevelRoots P t d ≃ Roots (P.map (algebraMap K (AlgebraicClosure K))).eval
      (algebraMap K (AlgebraicClosure K) t) d where
  toFun x := ⟨x.val, by simpa only [evaluate_eq] using x.property⟩
  invFun x := ⟨x.val, by simpa only [evaluate_eq] using x.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

noncomputable def registeredLabel {K : Type*} [Field K] (P : K[X]) (t : K)
    (E : Orders (L := AlgebraicClosure K) P t) (d : ℕ) : LevelRoots P t d ≃ Word d :=
  (registeredRoots P t d).trans
    (labels (P.map (algebraMap K (AlgebraicClosure K))).eval
      (algebraMap K (AlgebraicClosure K) t) E d)

noncomputable def registered_label_parent {K : Type*} [Field K] (P : K[X]) (t : K)
    (E : Orders (L := AlgebraicClosure K) P t) (d : ℕ)
    (x : LevelRoots P t (d + 1)) (y : LevelRoots P t d)
    (hxy : evaluate P x.val = y.val) :
    OMA.S_arxiv_2502_16202.truncateWord (Nat.le_succ d)
      (registeredLabel P t E (d + 1) x) = registeredLabel P t E d y := by
  let f := (P.map (algebraMap K (AlgebraicClosure K))).eval
  let p := algebraMap K (AlgebraicClosure K) t
  have hp : PCFRootTree.parent f p d (registeredRoots P t (d + 1) x) =
      registeredRoots P t d y := by
    apply Subtype.ext
    change f x.val = y.val
    simpa only [evaluate_eq] using hxy
  change Fin.init (labels f p E (d + 1) (registeredRoots P t (d + 1) x)) =
    labels f p E d (registeredRoots P t d y)
  rw [labels_parent, hp]

noncomputable def registered_leaf_action_iff {K : Type*} [Field K] (P : K[X]) (t : K)
    (E : Orders (L := AlgebraicClosure K) P t) (n : ℕ) (σ : ChildPermutations n)
    (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) :
    (∀ x y : LevelRoots P t n, y.val = g x.val →
      OMA.S_arxiv_2502_16202.actOnLeaves σ (registeredLabel P t E n x) =
        registeredLabel P t E n y) ↔
      fromPortrait n σ = treeAction P t E n g := by
  let f := (P.map (algebraMap K (AlgebraicClosure K))).eval
  let p := algebraMap K (AlgebraicClosure K) t
  constructor
  · intro hσ
    apply top_determines n
    apply Equiv.ext
    intro w
    let x : LevelRoots P t n := (registeredRoots P t n).symm ((labels f p E n).symm w)
    let y : LevelRoots P t n := (registeredRoots P t n).symm
      (rootAction f p scalarAction (eval_commutes P) (fixed_parameter t) g n
        (registeredRoots P t n x))
    have hx : registeredLabel P t E n x = w := by
      change (labels f p E n) ((registeredRoots P t n)
        ((registeredRoots P t n).symm ((labels f p E n).symm w))) = w
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hy : registeredLabel P t E n y =
        atLevel (treeAction P t E n g) n le_rfl (registeredLabel P t E n x) := by
      change labels f p E n (registeredRoots P t n y) =
        wordAction f p scalarAction (eval_commutes P) (fixed_parameter t) E g n
          (labels f p E n (registeredRoots P t n x))
      rw [wordAction_label]
      apply congrArg (labels f p E n)
      exact (registeredRoots P t n).apply_symm_apply _
    have hxy : y.val = g x.val := rfl
    have h := hσ x y hxy
    change leafAction σ (registeredLabel P t E n x) = registeredLabel P t E n y at h
    rw [← fromPortrait_leafAction, hy, hx] at h
    exact h
  · intro hσ x y hxy
    change leafAction σ (registeredLabel P t E n x) = registeredLabel P t E n y
    rw [← fromPortrait_leafAction, hσ]
    change wordAction f p scalarAction (eval_commutes P) (fixed_parameter t) E g n
      (labels f p E n (registeredRoots P t n x)) = labels f p E n (registeredRoots P t n y)
    rw [wordAction_label]
    apply congrArg (labels f p E n)
    exact Subtype.ext hxy.symm

noncomputable def followsModel_of_card {K : Type*} [Field K] (P : K[X]) (t : K)
    (c : ModelClass) (n : ℕ) (E : Orders (L := AlgebraicClosure K) P t)
    (hu : ∀ g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K,
      ModelSigns c (readPortrait (treeAction P t E n g)))
    (hc : allowedCard c n ≤ Nat.card (treeAction P t E n).range) :
    FollowsModel P c n t := by
  have hcomplete := complete_model_range c (treeAction P t E n).range
    (by rintro a ⟨g, rfl⟩; exact hu g) hc
  refine ⟨fun d _ => registeredLabel P t E d, ?_, ?_⟩
  · intro d hd x y hxy
    exact registered_label_parent P t E d x y hxy
  · intro σ
    have hp : readPortrait (fromPortrait n σ) = σ := (portraitEquiv n).apply_symm_apply σ
    constructor
    · intro hσ
      have hmem : fromPortrait n σ ∈ (treeAction P t E n).range :=
        (hcomplete _).mp (by rw [hp]; exact hσ)
      obtain ⟨g, hg⟩ := hmem
      exact ⟨g, (registered_leaf_action_iff P t E n σ g).mpr hg.symm⟩
    · rintro ⟨g, hg⟩
      have heq := (registered_leaf_action_iff P t E n σ g).mp hg
      have h := hu g
      rw [← heq, hp] at h
      exact h

end PCFModelRealization

namespace PCFThin
open Polynomial
open scoped Classical

noncomputable def Thin.affine_preimage {K : Type*} [Field K] {T : Set K}
    (hT : Thin T) (a b : K) (ha : a ≠ 0) : Thin {t : K | a * t + b ∈ T} := by
  obtain ⟨B, m, P, hP, hcover⟩ := hT
  letI : Invertible a := invertibleOfNonzero ha
  let eP : K[X] ≃ₐ[K] K[X] := Polynomial.algEquivCMulXAddC a b
  let eF : RatFunc K ≃ₐ[K] RatFunc K := IsFractionRing.algEquivOfAlgEquiv eP
  let Q : Fin m → (K[X])[X] := fun i => (P i).map eP.toRingHom
  have hcoeff : (algebraMap K[X] (RatFunc K)).comp eP.toRingHom =
      eF.toRingHom.comp (algebraMap K[X] (RatFunc K)) := by
    apply RingHom.ext
    intro x
    exact (IsFractionRing.algEquivOfAlgEquiv_algebraMap eP x).symm
  have hmap (i : Fin m) : (Q i).map (algebraMap K[X] (RatFunc K)) =
      ((P i).map (algebraMap K[X] (RatFunc K))).map eF.toRingHom := by
    change ((P i).map eP.toRingHom).map _ = _
    rw [Polynomial.map_map, hcoeff, ← Polynomial.map_map]
  refine ⟨B.image (fun x => (x - b) / a), m, Q, ?_, ?_⟩
  · intro i
    rw [hmap]
    constructor
    · exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv eF.toRingEquiv)).mpr (hP i).1
    · simpa only [Polynomial.natDegree_map] using (hP i).2
  · intro t ht
    rcases hcover (a * t + b) ht with hB | ⟨i, x, hx⟩
    · left
      refine Finset.mem_image.mpr ⟨a * t + b, hB, ?_⟩
      field_simp [ha] <;> ring
    · right
      refine ⟨i, x, ?_⟩
      have heval (R : K[X]) : (eP R).eval t = R.eval (a * t + b) := by
        simp [eP, Polynomial.algEquivCMulXAddC,
          Polynomial.algEquivOfCompEqX_apply, ← Polynomial.comp_eq_aeval,
          Polynomial.eval_comp]
      have hhom : (Polynomial.evalRingHom t).comp eP.toRingHom =
          Polynomial.evalRingHom (a * t + b) := by
        apply RingHom.ext
        intro R
        exact heval R
      change ((P i).map eP.toRingHom).eval₂ (Polynomial.evalRingHom t) x = 0
      rw [Polynomial.eval₂_map, hhom]
      exact hx

end PCFThin

namespace PCFAffineModel
open Polynomial
open OMA.S_arxiv_2502_16202
open scoped Classical

noncomputable def fieldAffine {K : Type*} [Field K] (a b : K) (ha : a ≠ 0) :
    AlgebraicClosure K ≃ AlgebraicClosure K :=
  PCFAffine.affineEquiv (algebraMap K (AlgebraicClosure K) a)
    (algebraMap K (AlgebraicClosure K) b) (by simpa only [map_zero] using (algebraMap K (AlgebraicClosure K)).injective.ne ha)

noncomputable def fieldAffine_parameter {K : Type*} [Field K] (a b : K) (ha : a ≠ 0) (t : K) :
    fieldAffine a b ha (algebraMap K (AlgebraicClosure K) t) =
      algebraMap K (AlgebraicClosure K) (a * t + b) := by
  change algebraMap K (AlgebraicClosure K) a * algebraMap K (AlgebraicClosure K) t +
    algebraMap K (AlgebraicClosure K) b = _
  rw [map_add, map_mul]

noncomputable def fieldAffine_commutes {K : Type*} [Field K] (a b : K) (ha : a ≠ 0)
    (g : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) (x : AlgebraicClosure K) :
    fieldAffine a b ha (g x) = g (fieldAffine a b ha x) := by
  change algebraMap K (AlgebraicClosure K) a * g x + algebraMap K (AlgebraicClosure K) b =
    g (algebraMap K (AlgebraicClosure K) a * x + algebraMap K (AlgebraicClosure K) b)
  simp only [map_add, map_mul, AlgEquiv.commutes]

noncomputable def fieldAffine_evaluate {K : Type*} [Field K] (P : K[X]) (a b : K) (ha : a ≠ 0)
    (x : AlgebraicClosure K) :
    fieldAffine a b ha (evaluate (PCFAffine.conjugate P a b) x) =
      evaluate P (fieldAffine a b ha x) := by
  have hm : (PCFAffine.conjugate P a b).map (algebraMap K (AlgebraicClosure K)) =
      PCFAffine.conjugate (P.map (algebraMap K (AlgebraicClosure K)))
        (algebraMap K (AlgebraicClosure K) a) (algebraMap K (AlgebraicClosure K) b) := by
    simp only [PCFAffine.conjugate, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_C, Polynomial.map_comp, Polynomial.map_add, Polynomial.map_X, map_inv₀]
  simp only [evaluate, ← Polynomial.eval_map, hm]
  exact PCFAffine.conjugate_eval _ _ _ (by simpa only [map_zero] using (algebraMap K (AlgebraicClosure K)).injective.ne ha) x

noncomputable def rootAffineEquiv {K : Type*} [Field K] (P : K[X])
    (a b : K) (ha : a ≠ 0) (t : K) (d : ℕ) :
    LevelRoots (PCFAffine.conjugate P a b) t d ≃ LevelRoots P (a * t + b) d where
  toFun x := ⟨fieldAffine a b ha x.val, by
    rw [← PCFRootTree.conjugacy_iterate _ _ (fieldAffine a b ha)
      (fieldAffine_evaluate P a b ha), x.property, fieldAffine_parameter]⟩
  invFun y := ⟨(fieldAffine a b ha).symm y.val, by
    apply (fieldAffine a b ha).injective
    rw [PCFRootTree.conjugacy_iterate _ _ (fieldAffine a b ha)
      (fieldAffine_evaluate P a b ha), Equiv.apply_symm_apply,
      y.property, fieldAffine_parameter]⟩
  left_inv x := Subtype.ext ((fieldAffine a b ha).symm_apply_apply x.val)
  right_inv y := Subtype.ext ((fieldAffine a b ha).apply_symm_apply y.val)

noncomputable def FollowsModel.affine_conjugate {K : Type*} [Field K]
    (P : K[X]) (c : ModelClass) (n : ℕ) (a b : K) (ha : a ≠ 0) (t : K)
    (h : FollowsModel P c n (a * t + b)) :
    FollowsModel (PCFAffine.conjugate P a b) c n t := by
  obtain ⟨label, hcoh, haction⟩ := h
  let E := rootAffineEquiv P a b ha t
  refine ⟨fun d hd => (E d).trans (label d hd), ?_, ?_⟩
  · intro d hd x y hxy
    apply hcoh d hd (E (d + 1) x) (E d y)
    change evaluate P (fieldAffine a b ha x.val) = fieldAffine a b ha y.val
    rw [← fieldAffine_evaluate P a b ha, hxy]
  · intro σ
    constructor
    · intro hσ
      obtain ⟨g, hg⟩ := (haction σ).mp hσ
      refine ⟨g, ?_⟩
      intro x y hxy
      apply hg (E n x) (E n y)
      change fieldAffine a b ha y.val = g (fieldAffine a b ha x.val)
      rw [hxy, fieldAffine_commutes]
    · rintro ⟨g, hg⟩
      apply (haction σ).mpr
      refine ⟨g, ?_⟩
      intro x y hxy
      let xf := (E n).symm x
      let yf := (E n).symm y
      have hx : fieldAffine a b ha xf.val = x.val :=
        congrArg Subtype.val ((E n).apply_symm_apply x)
      have hy : fieldAffine a b ha yf.val = y.val :=
        congrArg Subtype.val ((E n).apply_symm_apply y)
      have hpair : yf.val = g xf.val := by
        apply (fieldAffine a b ha).injective
        rw [hy, fieldAffine_commutes, hx]
        exact hxy
      have h := hg xf yf hpair
      simpa only [Equiv.trans_apply, xf, yf, Equiv.apply_symm_apply] using h

end PCFAffineModel

namespace PCFRootCompletion
open Polynomial PCFCubicAlgebra PCFModelData PCFModelCounts
open PCFRootVandermonde PCFModelUpper PCFSpecializedTreeOrder PCFModelRealization
open OMA.S_arxiv_2502_16202
open scoped Classical

noncomputable def representative_main {K : Type} [Field K] [CharZero K]
    (i : Fin 9) (z : K) (hz : z ^ 2 = (-3 : K)) (n : ℕ) :
    ∃ T : Set K, IsThin T ∧ ∀ t : K, t ∉ T →
      FollowsModel (modelCubic (K := K) i).toPoly (classOf i) n t := by
  let C := AlgebraicClosure K
  let L := AlgebraicClosure (RatFunc K)
  let P := (modelCubic (K := K) i).toPoly
  have hP : P.natDegree = 3 := model_natDegree i
  have hlower := all_models_generic_lower (R := K) (K := C) (L := L) i n
  obtain ⟨T, hthin, hT⟩ := exists_thin_tree_image_lower (L := L) P hP n
  obtain ⟨B, hB⟩ := model_upper_orders (K := K) (L := C) i z hz
  refine ⟨T ∪ (B : Set K), hthin.union (PCFThin.Thin.finite B.finite_toSet), ?_⟩
  intro t ht
  have htT : t ∉ T := fun h => ht (Or.inl h)
  have htB : t ∉ B := fun h => ht (Or.inr h)
  obtain ⟨E, hE⟩ := hB t htB
  apply followsModel_of_card P t (classOf i) n E (hE n)
  calc
    allowedCard (classOf i) n ≤ modelOrder (classOf i) n := allowedCard_le_modelOrder _ _
    _ ≤ Nat.card (PCFGenericTree.Gamma (L := L) P hP n) := hlower.1
    _ ≤ Nat.card (treeAction P t E n).range := hT t htT E

noncomputable def all_classes_main :
    ∀ (K : Type) [Field K] [NumberField K], (∃ z : K, z ^ 2 = (-3 : K)) →
      ∀ (f : Polynomial K) (c : ModelClass), OfClass f c → ∀ n : ℕ, 2 ≤ n →
        ∃ T : Set K, IsThin T ∧ ∀ t : K, t ∉ T → FollowsModel f c n t := by
  intro K _ _ hz f c hf n hn
  obtain ⟨z, hz⟩ := hz
  obtain ⟨g, hg, a, b, ha, hf⟩ := hf
  obtain ⟨i, hi, hgi⟩ := representative_index c g hg
  let P := (modelCubic (K := K) i).toPoly
  have hmap : g.map (algebraMap ℚ K) = P := by
    rw [hgi, PCFModelPostData.modelPoly_map]
  obtain ⟨T, hthin, hT⟩ := representative_main (K := K) i z hz n
  let S : Set K := {t | a * t + b ∈ T}
  have hS : PCFThin.Thin S := PCFThin.Thin.affine_preimage hthin a b ha
  refine ⟨S, hS, ?_⟩
  intro t ht
  have hm : FollowsModel P c n (a * t + b) := by
    rw [← hi]
    exact hT _ ht
  rw [hf, hmap]
  exact PCFAffineModel.FollowsModel.affine_conjugate P c n a b ha t hm

end PCFRootCompletion

theorem OMA.solution : type_of% @OMA.S_arxiv_2502_16202.main :=
  PCFRootCompletion.all_classes_main
