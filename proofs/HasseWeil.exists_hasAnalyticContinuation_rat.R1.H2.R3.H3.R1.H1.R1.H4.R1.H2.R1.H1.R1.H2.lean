import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @drdedge

namespace UnramifiedTrace

open scoped WithZero

private lemma sum_nonzero {G M k : Type} [Fintype G] [One G] [MulOneClass M] [Field k]
    (χ : G → M →* k) (hinj : Function.Injective χ) :
    ∃ x : M, (∑ σ : G, χ σ x) ≠ 0 := by
  have hlin : LinearIndependent k (fun σ : G => (χ σ : M → k)) :=
    (linearIndependent_monoidHom M k).comp χ hinj
  by_contra! h
  have hz : (∑ σ : G, (1 : k) • (χ σ : M → k)) = 0 := by
    funext x
    simpa only [one_smul, Finset.sum_apply, Pi.zero_apply] using h x
  exact one_ne_zero (Fintype.linearIndependent_iff.mp hlin (fun _ => (1 : k)) hz 1)

/-- A faithful residue action gives an integral element of trace one, even when
the extension degree is divisible by the residue characteristic. -/
theorem traceOne (F K : Type) [Field F] [Field K] [Algebra F K]
    [FiniteDimensional F K] [IsGalois F K] (v : Valuation K ℤᵐ⁰)
    (hinv : ∀ (σ : K ≃ₐ[F] K) x, v (σ x) = v x)
    (hsep : ∀ σ τ : K ≃ₐ[F] K, σ ≠ τ → ∃ x : K, v x ≤ 1 ∧ v (σ x - τ x) = 1) :
    ∃ α : K, v α ≤ 1 ∧ Algebra.trace F K α = 1 := by
  classical
  let O := v.valuationSubring
  let a (σ : K ≃ₐ[F] K) : O →* O :=
    { toFun := fun x => ⟨σ (x : K), by
        change v (σ (x : K)) ≤ 1
        rw [hinv]
        exact x.property⟩
      map_one' := Subtype.ext (map_one σ)
      map_mul' := fun x y => Subtype.ext (map_mul σ (x : K) (y : K)) }
  let χ (σ : K ≃ₐ[F] K) : O →* IsLocalRing.ResidueField O :=
    (IsLocalRing.residue O).toMonoidHom.comp (a σ)
  have hinj : Function.Injective χ := by
    intro σ τ he
    by_contra hne
    obtain ⟨x, hx, hunit⟩ := hsep σ τ hne
    let y : O := ⟨x, hx⟩
    have hz : IsLocalRing.residue O (a σ y - a τ y) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact DFunLike.congr_fun he y
    have hlt := (Valuation.mem_maximalIdeal_iff (K := K) (v := v) (a := a σ y - a τ y)).mp
      ((IsLocalRing.residue_eq_zero_iff _).mp hz)
    change v (σ x - τ x) < 1 at hlt
    exact hlt.ne hunit
  obtain ⟨x, hx⟩ := sum_nonzero χ hinj
  let t : O := ∑ σ : K ≃ₐ[F] K, a σ x
  have ht : IsLocalRing.residue O t ≠ 0 := by
    unfold t
    rw [map_sum]
    exact hx
  have htr : algebraMap F K (Algebra.trace F K (x : K)) = (t : K) := by
    rw [trace_eq_sum_automorphisms]
    exact (map_sum O.subtype (fun σ : K ≃ₐ[F] K => a σ x) Finset.univ).symm
  have hv : v (algebraMap F K (Algebra.trace F K (x : K))) = 1 := by
    rw [htr]
    refine le_antisymm t.property (le_of_not_gt fun hlt => ht ?_)
    exact (IsLocalRing.residue_eq_zero_iff t).mpr
      ((Valuation.mem_maximalIdeal_iff (K := K) (v := v) (a := t)).mpr hlt)
  have hn : Algebra.trace F K (x : K) ≠ 0 := by
    intro he
    rw [he, map_zero, map_zero] at hv
    exact zero_ne_one hv
  refine ⟨(Algebra.trace F K (x : K))⁻¹ • (x : K), ?_, ?_⟩
  · rw [Algebra.smul_def, map_inv₀, map_mul, map_inv₀, hv, inv_one, one_mul]
    exact x.property
  · rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hn]

end UnramifiedTrace

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 :=
  UnramifiedTrace.traceOne
