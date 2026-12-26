import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H2

open NumberField IsDedekindDomain

theorem count_coe_eq_mult {R : Type*} [CommRing R] [IsDedekindDomain R] {K : Type*} [Field K]
    [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R) {J : Ideal R} (hJ : J ≠ 0) :
    FractionalIdeal.count K v (J : FractionalIdeal (nonZeroDivisors R) K) =
      (multiplicity v.asIdeal J : ℤ) := by
  classical
  rw [FractionalIdeal.count_coe K v hJ]
  rw [Associates.factors_mk _ hJ, Associates.count_some (Associates.irreducible_mk.mpr v.irreducible),
    ← Multiset.count_map_eq_count' _ _ Subtype.val_injective, Associates.map_subtype_coe_factors']
  simp only [Subtype.coe_mk, UniqueFactorizationMonoid.factors_eq_normalizedFactors]
  rw [Multiset.count_map_eq_count' _ _ (Associates.mk_injective (M := Ideal R)),
    HeightOneSpectrum.count_normalizedFactors_eq_multiplicity hJ v]

theorem integral_case (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L]
    (hram : ∀ (p : Ideal (𝓞 K)), p.IsPrime → p ≠ ⊥ →
      ∃ (P : Ideal (𝓞 L)), P.IsPrime ∧ P.LiesOver p ∧
        0 < P.ramificationIdx (𝓞 K) ∧ ¬ (3 ∣ P.ramificationIdx (𝓞 K)))
    (y : 𝓞 K) (hy : y ≠ 0) (J : FractionalIdeal (nonZeroDivisors (𝓞 L)) L)
    (hJ : J ^ 3 = ((Ideal.span {algebraMap (𝓞 K) (𝓞 L) y} : Ideal (𝓞 L)) :
      FractionalIdeal (nonZeroDivisors (𝓞 L)) L)) :
    ∃ I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K,
      I ^ 3 = ((Ideal.span {y} : Ideal (𝓞 K)) : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
  classical
  set Iy : Ideal (𝓞 K) := Ideal.span {y} with hIydef
  have hIy : Iy ≠ ⊥ := by simpa [Iy] using hy
  have hIy0 : (Iy : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ≠ 0 :=
    FractionalIdeal.coeIdeal_ne_zero.mpr hIy
  have hdiv : ∀ v : HeightOneSpectrum (𝓞 K),
      (3 : ℤ) ∣ FractionalIdeal.count K v (Iy : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    intro v
    obtain ⟨P, hP, hPo, he0, he3⟩ := hram v.asIdeal v.isPrime v.ne_bot
    have hP0 : P ≠ ⊥ := by
      rintro rfl
      apply v.ne_bot
      rw [hPo.over]
      exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective _ _)
    let w : HeightOneSpectrum (𝓞 L) := ⟨P, hP, hP0⟩
    have hmap : Iy.map (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ := Ideal.map_ne_bot_of_ne_bot hIy
    have hem := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul (S := 𝓞 L)
      hIy v.irreducible w.irreducible hP0
    rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal P v.ne_bot] at hem
    rw [(FiniteMultiplicity.of_prime_left w.prime hmap).emultiplicity_eq_multiplicity,
      (FiniteMultiplicity.of_prime_left v.prime hIy).emultiplicity_eq_multiplicity,
      ← Nat.cast_mul, Nat.cast_inj] at hem
    have hL : FractionalIdeal.count L w ((Iy.map (algebraMap (𝓞 K) (𝓞 L)) : Ideal (𝓞 L)) :
        FractionalIdeal (nonZeroDivisors (𝓞 L)) L) = 3 * FractionalIdeal.count L w J := by
      rw [hIydef, Ideal.map_span, Set.image_singleton, ← hJ, FractionalIdeal.count_pow]
      push_cast; ring
    rw [count_coe_eq_mult w hmap] at hL
    rw [count_coe_eq_mult v hIy]
    have h3 : 3 ∣ multiplicity v.asIdeal Iy := by
      have h' : (3:ℤ) ∣ ((P.ramificationIdx (𝓞 K) * multiplicity v.asIdeal Iy : ℕ) : ℤ) := by
        rw [← hem]; exact ⟨_, hL⟩
      have h'' : 3 ∣ P.ramificationIdx (𝓞 K) * multiplicity v.asIdeal Iy := by exact_mod_cast h'
      exact ((Nat.Prime.dvd_mul Nat.prime_three).mp h'').resolve_left he3
    exact_mod_cast Int.natCast_dvd_natCast.mpr h3
  let exps : HeightOneSpectrum (𝓞 K) → ℤ := fun v =>
    FractionalIdeal.count K v (Iy : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) / 3
  have hfin : ∀ᶠ v in Filter.cofinite, exps v = 0 := by
    filter_upwards [FractionalIdeal.finite_factors
      (Iy : FractionalIdeal (nonZeroDivisors (𝓞 K)) K)] with v hv
    simp [exps, hv]
  set I : FractionalIdeal (nonZeroDivisors (𝓞 K)) K :=
    ∏ᶠ v : HeightOneSpectrum (𝓞 K),
      (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^ exps v with hIdef
  have hI0 : I ≠ 0 :=
    finprod_induction (p := fun X => X ≠ 0) one_ne_zero (fun _ _ ha hb => mul_ne_zero ha hb)
      (fun v => zpow_ne_zero _ (FractionalIdeal.coeIdeal_ne_zero.mpr v.ne_bot))
  have hcnt : ∀ v, FractionalIdeal.count K v (I ^ 3) =
      FractionalIdeal.count K v (Iy : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
    intro v
    rw [FractionalIdeal.count_pow, hIdef, FractionalIdeal.count_finprod K v exps hfin]
    push_cast
    exact Int.mul_ediv_cancel' (hdiv v)
  refine ⟨I, ?_⟩
  calc I ^ 3 = ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^
          FractionalIdeal.count K v (I ^ 3) :=
        (FractionalIdeal.finprod_heightOneSpectrum_factorization' K (pow_ne_zero 3 hI0)).symm
    _ = ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) ^
          FractionalIdeal.count K v (Iy : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) := by
        simp_rw [hcnt]
    _ = _ := FractionalIdeal.finprod_heightOneSpectrum_factorization' K hIy0

theorem h2_proof : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro K L _ _ _ _ _ hram x hJx
  obtain ⟨J, hJ⟩ := hJx
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective (A := 𝓞 K) (x : K)
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have hbK : algebraMap (𝓞 K) K b ≠ 0 := by simpa using hb0
  have ha : a ≠ 0 := by
    rintro rfl
    apply x.ne_zero
    rw [← hab]; simp
  set y : 𝓞 K := a * b ^ 2 with hydef
  have hy : y ≠ 0 := mul_ne_zero ha (pow_ne_zero _ hb0)
  have hyx : algebraMap (𝓞 K) K y = (x : K) * (algebraMap (𝓞 K) K b) ^ 3 := by
    rw [← hab, hydef, map_mul, map_pow]; field_simp
  have hJ' : (J * FractionalIdeal.spanSingleton _ (algebraMap K L (algebraMap (𝓞 K) K b))) ^ 3 =
      ((Ideal.span {algebraMap (𝓞 K) (𝓞 L) y} : Ideal (𝓞 L)) :
        FractionalIdeal (nonZeroDivisors (𝓞 L)) L) := by
    rw [FractionalIdeal.coeIdeal_span_singleton, mul_pow, hJ, FractionalIdeal.spanSingleton_pow,
      FractionalIdeal.spanSingleton_mul_spanSingleton]
    congr 1
    rw [← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L, IsScalarTower.algebraMap_apply (𝓞 K) K L,
      hyx, map_mul, map_pow]
  obtain ⟨I, hI⟩ := integral_case K L hram y hy _ hJ'
  refine ⟨I * FractionalIdeal.spanSingleton _ (algebraMap (𝓞 K) K b)⁻¹, ?_⟩
  rw [mul_pow, hI, FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.spanSingleton_pow,
    FractionalIdeal.spanSingleton_mul_spanSingleton, hyx]
  congr 1
  field_simp

end OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H2

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1.H2 :=
  OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H2.h2_proof
