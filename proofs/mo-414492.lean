import OMAStatements.S_mo_414492
import Mathlib

open MvPolynomial

namespace OMA_Helpers
open OMA.S_mo_414492

theorem map_pencil {I : Type} [Fintype I] {d : ℕ} {R S : Type} [CommRing R] [CommRing S]
    (g : R →+* S) (A : I → Sq d R) :
    MvPolynomial.map g (pencil A) = pencil (fun i => (A i).map g) := by
  unfold pencil
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp [map_sum]

theorem key {I : Type} [Fintype I] {d k : ℕ} {F : Type} [Field F]
    (f : MvPolynomial I F) (r : I → Fin (k+1)) (z : Params d r → F) :
    MvPolynomial.map (eval z) (discrepancy f d r) = pencil (products r z) - f := by
  unfold discrepancy
  rw [map_sub, map_pencil, MvPolynomial.map_map]
  have h1 : (eval z).comp (C : F →+* MvPolynomial (Params d r) F) = RingHom.id F := by
    ext x; simp
  rw [h1, MvPolynomial.map_id]
  congr 2
  funext i
  unfold products
  rw [Matrix.map_mul]
  congr 1 <;> ext <;> simp

theorem factor {d : ℕ} {F : Type} [Field F] (A : Matrix (Fin d) (Fin d) F) :
    ∃ B : Matrix (Fin d) (Fin A.rank) F, ∃ C : Matrix (Fin A.rank) (Fin d) F, A = B * C := by
  let V := LinearMap.range A.mulVecLin
  have hV : Module.finrank F V = A.rank := rfl
  let b := Module.finBasisOfFinrankEq F V hV
  have hmem : ∀ c : Fin d, (fun a => A a c) ∈ V := by
    intro c
    refine ⟨Pi.single c 1, ?_⟩
    ext a
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  refine ⟨Matrix.of fun a j => (b j : Fin d → F) a,
    Matrix.of fun j c => b.repr ⟨_, hmem c⟩ j, ?_⟩
  ext a c
  have := congrArg (fun v : V => (v : Fin d → F) a) (b.sum_repr ⟨_, hmem c⟩)
  simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at this
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply]
  rw [← this]
  apply Finset.sum_congr rfl
  intro j _
  ring

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_414492.main := by
  intro F I _ _ _ f d k
  constructor
  · rintro ⟨A, hA, hf⟩
    choose B C hBC using fun i => factor (A i)
    let r : I → Fin (k+1) := fun i => ⟨(A i).rank, by have := hA i; omega⟩
    let z : OMA.S_mo_414492.Params d r → F := fun p => match p with
      | ⟨i, .inl (a, j)⟩ => B i a j
      | ⟨i, .inr (j, b)⟩ => C i j b
    have hprod : OMA.S_mo_414492.products r z = A := by
      funext i
      rw [hBC i]
      rfl
    refine ⟨r, fun h1 => ?_⟩
    have hle : OMA.S_mo_414492.testIdeal f d r ≤ RingHom.ker (eval z) := by
      apply Ideal.span_le.2
      rintro _ ⟨m, -, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker]
      rw [← coeff_map, key, hprod, hf, sub_self, coeff_zero]
    have := hle h1
    rw [RingHom.mem_ker, map_one] at this
    exact one_ne_zero this
  · rintro ⟨r, hr⟩
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _
      (by rwa [Ne, Ideal.eq_top_iff_one] : OMA.S_mo_414492.testIdeal f d r ≠ ⊤)
    obtain ⟨z, hz⟩ := eq_vanishingIdeal_singleton_of_isMaximal F hM
    refine ⟨OMA.S_mo_414492.products r z, fun i => ?_, ?_⟩
    · unfold OMA.S_mo_414492.products
      refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_width _).trans ?_)
      have := (r i).isLt
      omega
    · have h0 : MvPolynomial.map (eval z) (OMA.S_mo_414492.discrepancy f d r) = 0 := by
        ext m
        rw [coeff_map, coeff_zero]
        by_cases hm : m ∈ (OMA.S_mo_414492.discrepancy f d r).support
        · have := hle (Ideal.subset_span ⟨m, hm, rfl⟩)
          rw [hz, mem_vanishingIdeal_singleton_iff] at this
          simpa [MvPolynomial.coe_aeval_eq_eval] using this
        · rw [notMem_support_iff.1 hm, map_zero]
      rw [key] at h0
      exact sub_eq_zero.1 h0
