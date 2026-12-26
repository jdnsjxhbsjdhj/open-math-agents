import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
The fixed field condition descends integral elements to the smaller ring
of integers. Choose a Frobenius element there by the invariant ring theorem.
Pulling back the prime by τ conjugates its Frobenius by τ⁻¹. On the base
field τ acts as an involution, so this pullback sends Q to its image under σ.
-/

open NumberField

set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  classical
  intro L _ _ c A τ F _ hFL σ _ hA _ _ hfix _ hres σO Q hQ
  letI : Algebra F L := (Subfield.inclusion hFL).toAlgebra
  let ι := algebraMap (𝓞 F) (𝓞 L)
  let t := RingOfIntegers.mapRingEquiv τ.toRingEquiv
  have fixed (x : 𝓞 F) (a : A) : a • ι x = ι x := by
    apply RingOfIntegers.ext
    exact (hfix (ι x : L)).mp (x : F).property a.1 a.2
  letI : SMulCommClass A (𝓞 F) (𝓞 L) := by
    constructor
    intro a x y
    change a • (ι x * y) = ι x * (a • y)
    rw [smul_mul', fixed]
  letI : Algebra.IsInvariant (𝓞 F) (𝓞 L) A := by
    constructor
    intro y hy
    have hyF : ((y : L) : ℂ) ∈ F := by
      apply (hfix (y : L)).mpr
      intro g hg
      exact congrArg (fun z : 𝓞 L => (z : L)) (hy ⟨g, hg⟩)
    let x : F := ⟨((y : L) : ℂ), hyF⟩
    have hx : IsIntegral ℤ x := by
      apply (isIntegral_algebraMap_iff (algebraMap F L).injective).mp
      exact y.isIntegral_coe
    exact ⟨⟨x, hx⟩, rfl⟩
  letI : Q.IsMaximal := (Ideal.isPrime_of_prime hQ).isMaximal hQ.ne_zero
  obtain ⟨P, hP, hPQ⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) Q
    ((RingOfIntegers.ker_algebraMap_eq_bot F L).le.trans bot_le)
  change P.comap ι = Q at hPQ
  obtain ⟨a, ha⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 F) A P
  have frob (x : 𝓞 L) : a • x - x ^ Ideal.absNorm (P.comap ι) ∈ P := ha x
  have ht (x : 𝓞 F) : t (ι x) = ι (σO x) := by
    apply RingOfIntegers.ext
    apply Subtype.ext
    exact (hres (x : F)).symm
  have ht₂ (x : 𝓞 F) : t (t (ι x)) = ι x :=
    fixed x ⟨τ * τ, Subgroup.mul_self_mem_of_index_two hA τ⟩
  have hsymm (x : 𝓞 F) : t (ι x) = ι (σO.symm x) := by
    apply t.injective
    rw [ht₂, ht (σO.symm x), RingEquiv.apply_symm_apply]
  let P' := P.comap t
  have hP' : P'.IsMaximal :=
    Ideal.comap_isMaximal_of_surjective t t.surjective (K := P)
  have hPQ' : P'.comap ι = Q.map σO := by
    rw [← Ideal.comap_symm, ← hPQ]
    apply Ideal.ext
    intro x
    change t (ι x) ∈ P ↔ ι (σO.symm x) ∈ P
    rw [hsymm]
  have hn : Ideal.absNorm (P'.comap ι) = Ideal.absNorm (P.comap ι) := by
    rw [hPQ', hPQ]
    exact (Nat.card_congr (Ideal.quotientEquiv Q (Q.map σO) σO rfl).toEquiv).symm
  letI : A.Normal := Subgroup.normal_of_index_eq_two hA
  let b := (MulAut.conjNormal (H := A) τ).symm a
  have hb : b.1 = τ⁻¹ * a.1 * τ := MulAut.conjNormal_symm_apply τ a
  refine ⟨P, P', a, b, hP, hP', hPQ, hPQ', ?_, ?_, hb⟩
  · intro x
    exact ⟨a • x, rfl, frob x⟩
  · intro x
    refine ⟨t.symm (a • t x), ?_, ?_⟩
    · exact (congrArg (fun g : L ≃ₐ[ℚ] L => g (x : L)) hb).symm
    · change t (t.symm (a • t x) - x ^ Ideal.absNorm (P'.comap ι)) ∈ P
      rw [map_sub, RingEquiv.apply_symm_apply, map_pow, hn]
      exact frob (t x)
