import OMAStatements.S_mo_120585
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient

/-!
# Proof of `mo-120585`: Do the Adeles Split?

We prove both halves of `OMA.S_mo_120585.main`:
1. `AdeleSplits ℚ`: the diagonal embedding `ℚˣ →* (NumberField.AdeleRing (𝓞 ℚ) ℚ)ˣ` splits via
   the product of the sign homomorphism at the unique real infinite place and the finite-adele
   prime-valuation homomorphism `x ↦ ∏ᶠ v, p_v ^ (-log (Valued.v (x v)))`.
2. For any number field `K`, if `AdeleSplits K` holds with retraction `s`, then:
   - Every element of `Kˣ` admitting `p`-th roots for arbitrarily large primes `p` lies in
     `NumberField.Units.torsion K` (using `HeightOneSpectrum.mem_integers_of_valuation_le_one`
     and `NumberField.Units.basisUnitLattice`).
   - Every square in `(NumberField.InfiniteAdeleRing K)ˣ` is `n`-divisible for all `n ≥ 1`,
     hence maps into `M`-torsion under `s` (where `M = NumberField.Units.torsionOrder K`).
   - Every integral finite idele `u` (with `Valued.v (u v) = 1` at all `v`) maps into `M`-torsion
     under `s`: for each prime `q`, Newton iteration in `v.adicCompletion K` splits `u` into a
     finitely-supported part at `v ∣ q`, a pointwise `q`-power-torsion part at `v ∤ q`, and a
     global `q`-th power, forcing `(s (1, u)) ^ M` to be a `q`-th power for every prime `q`.
   - Consequently every global unit `u ∈ (𝓞 K)ˣ` satisfies `u ^ (2 * M) = 1`, giving
     `Finite (𝓞 K)ˣ`, and every nonzero ideal `I` of `𝓞 K` is principal (comparing valuations of
     `s (1, x_I) ^ (2 * h * M)` against a generator of `I ^ h`), giving `classNumber K = 1`.
-/

namespace OMA.S_mo_120585

open scoped NumberField WithZero nonZeroDivisors
open IsDedekindDomain

/-! ### Part 1: Splitting for `ℚ` -/

private lemma rat_infinitePlace_isReal (w : NumberField.InfinitePlace ℚ) : w.IsReal := by
  rw [NumberField.InfinitePlace.isReal_iff]
  ext q
  simp

private noncomputable def ratRealHom : NumberField.InfiniteAdeleRing ℚ →+* ℝ :=
  let w₀ : NumberField.InfinitePlace ℚ := (inferInstance : Nonempty _).some
  (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal
    (rat_infinitePlace_isReal w₀)).toRingHom.comp (Pi.evalRingHom _ w₀)

private lemma ratRealHom_algebraMap (q : ℚ) :
    ratRealHom (algebraMap ℚ (NumberField.InfiniteAdeleRing ℚ) q) = (q : ℝ) := by
  simp

private noncomputable def ratSignHom : (NumberField.InfiniteAdeleRing ℚ)ˣ →* ℚˣ where
  toFun x := if 0 < ratRealHom x.1 then 1 else -1
  map_one' := by simp [ratRealHom]
  map_mul' x y := by
    have hx : ratRealHom x.1 ≠ 0 := (x.isUnit.map ratRealHom).ne_zero
    have hy : ratRealHom y.1 ≠ 0 := (y.isUnit.map ratRealHom).ne_zero
    simp only [Units.val_mul, map_mul]
    rcases lt_or_gt_of_ne hx with hx' | hx' <;> rcases lt_or_gt_of_ne hy with hy' | hy'
    · have hxy : 0 < ratRealHom x.1 * ratRealHom y.1 := mul_pos_of_neg_of_neg hx' hy'
      simp [hx'.not_gt, hy'.not_gt, hxy]
    · have hxy : ratRealHom x.1 * ratRealHom y.1 < 0 := mul_neg_of_neg_of_pos hx' hy'
      simp [hx'.not_gt, hy', hxy.not_gt]
    · have hxy : ratRealHom x.1 * ratRealHom y.1 < 0 := mul_neg_of_pos_of_neg hx' hy'
      simp [hx', hy'.not_gt, hxy.not_gt]
    · have hxy : 0 < ratRealHom x.1 * ratRealHom y.1 := mul_pos hx' hy'
      simp [hx', hy', hxy]

private lemma ratSignHom_diag (q : ℚˣ) :
    ratSignHom (Units.map (algebraMap ℚ (NumberField.InfiniteAdeleRing ℚ)).toMonoidHom q) =
      if 0 < (q : ℚ) then 1 else -1 := by
  change (if 0 < ratRealHom (algebraMap ℚ (NumberField.InfiniteAdeleRing ℚ) q.1) then 1 else -1) = _
  rw [ratRealHom_algebraMap]
  by_cases hq : 0 < (q : ℚ)
  · have hqR : (0 : ℝ) < (q : ℝ) := Rat.cast_pos.mpr hq
    simp [hq, hqR]
  · have hqR : ¬ ((0 : ℝ) < (q : ℝ)) := by rwa [Rat.cast_pos]
    simp [hq, hqR]

private noncomputable def ratPrimeGen (v : HeightOneSpectrum (𝓞 ℚ)) : ℕ :=
  (Submodule.IsPrincipal.generator (v.asIdeal.map Rat.ringOfIntegersEquiv.toRingHom)).natAbs

private lemma ratPrimeGen_prime (v : HeightOneSpectrum (𝓞 ℚ)) : (ratPrimeGen v).Prime := by
  let e := Rat.ringOfIntegersEquiv
  let I : Ideal ℤ := v.asIdeal.map e.toRingHom
  have hI_prime : I.IsPrime := Ideal.map_isPrime_of_equiv e
  have hI_ne_bot : I ≠ ⊥ := by
    intro h
    apply v.ne_bot
    have h1 := congr_arg (Ideal.map e.symm.toRingHom) h
    simpa [I, Ideal.map_map] using h1
  let g : ℤ := Submodule.IsPrincipal.generator I
  have hg_span : Ideal.span {g} = I := Submodule.IsPrincipal.span_singleton_generator I
  have hg_ne : g ≠ 0 := by
    intro h0
    apply hI_ne_bot
    rw [← hg_span, h0, Ideal.span_singleton_zero]
  have hg_prime : Prime g := by
    rw [← Ideal.span_singleton_prime hg_ne, hg_span]
    exact hI_prime
  exact Int.prime_iff_natAbs_prime.mp hg_prime

private lemma ratPrimeGen_span (v : HeightOneSpectrum (𝓞 ℚ)) :
    Ideal.span {((ratPrimeGen v : ℕ) : 𝓞 ℚ)} = v.asIdeal := by
  let e := Rat.ringOfIntegersEquiv
  let I : Ideal ℤ := v.asIdeal.map e.toRingHom
  let g : ℤ := Submodule.IsPrincipal.generator I
  have hg_span : Ideal.span {g} = I := Submodule.IsPrincipal.span_singleton_generator I
  have hspan_int : Ideal.span {(g.natAbs : ℤ)} = I := by
    rw [← hg_span, Ideal.span_singleton_eq_span_singleton]
    exact (Int.associated_natAbs g).symm
  have hmap := congr_arg (Ideal.map e.symm.toRingHom) hspan_int
  have hLHS : Ideal.map e.symm.toRingHom (Ideal.span {(g.natAbs : ℤ)}) =
      Ideal.span {((ratPrimeGen v : ℕ) : 𝓞 ℚ)} := by
    rw [Ideal.map_span, Set.image_singleton]
    congr 1
    have hgen : e.symm (g.natAbs : ℤ) = ((ratPrimeGen v : ℕ) : 𝓞 ℚ) := by
      rw [map_natCast]
      rfl
    change ({e.symm (g.natAbs : ℤ)} : Set (𝓞 ℚ)) = _
    rw [hgen]
  have hRHS : Ideal.map e.symm.toRingHom I = v.asIdeal := by
    simp [I, Ideal.map_map]
  rw [← hLHS, ← hRHS]
  exact hmap

private lemma ratPrimeGen_valuation (v w : HeightOneSpectrum (𝓞 ℚ)) :
    w.valuation ℚ (ratPrimeGen v : ℚ) =
      letI := Classical.propDecidable; if v = w then WithZero.exp (-1) else 1 := by
  classical
  have hcoe : (ratPrimeGen v : ℚ) = algebraMap (𝓞 ℚ) ℚ ((ratPrimeGen v : ℕ) : 𝓞 ℚ) := by
    simp
  rw [hcoe, HeightOneSpectrum.valuation_of_algebraMap]
  by_cases hvw : v = w
  · subst hvw
    rw [if_pos rfl]
    have hgen : Ideal.span {((ratPrimeGen v : ℕ) : 𝓞 ℚ)} = v.asIdeal := ratPrimeGen_span v
    have hne : ((ratPrimeGen v : ℕ) : 𝓞 ℚ) ≠ 0 := by
      exact_mod_cast (ratPrimeGen_prime v).ne_zero
    rw [HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity v hne, hgen, multiplicity_self]
    simp
  · rw [if_neg hvw]
    rw [HeightOneSpectrum.intValuation_eq_one_iff]
    intro hmem
    apply hvw
    have hle : v.asIdeal ≤ w.asIdeal := by
      rw [← ratPrimeGen_span v, Ideal.span_singleton_le_iff_mem]
      exact hmem
    exact HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top hle)

private noncomputable def ratPrimeUnit (v : HeightOneSpectrum (𝓞 ℚ)) : ℚˣ :=
  Units.mk0 (ratPrimeGen v : ℚ) (Nat.cast_ne_zero.mpr (ratPrimeGen_prime v).ne_zero)

private lemma ratPrimeUnit_pos (v : HeightOneSpectrum (𝓞 ℚ)) : 0 < (ratPrimeUnit v : ℚ) := by
  change 0 < (ratPrimeGen v : ℚ)
  exact Nat.cast_pos.mpr (ratPrimeGen_prime v).pos

private lemma ratFinite_mulSupport (x : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) :
    (Function.mulSupport fun v : HeightOneSpectrum (𝓞 ℚ) =>
      (ratPrimeUnit v) ^ (-WithZero.log (Valued.v (x.1 v)))).Finite := by
  have hunit := (FiniteAdeleRing.isUnit_iff.mp x.isUnit).2
  refine hunit.subset ?_
  intro v hv
  simp only [Function.mem_mulSupport] at hv
  intro hval
  apply hv
  change Valued.v (x.1 v) = 1 at hval
  simp only [hval, WithZero.log_one, neg_zero, zpow_zero]

private noncomputable def ratFiniteHom : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ →* ℚˣ where
  toFun x := ∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
    (ratPrimeUnit v) ^ (-WithZero.log (Valued.v (x.1 v)))
  map_one' := by
    refine finprod_eq_one_of_forall_eq_one fun v => ?_
    have hv : Valued.v ((1 : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ).1 v) = 1 := by
      change Valued.v (1 : v.adicCompletion ℚ) = 1
      simp
    simp only [hv, WithZero.log_one, neg_zero, zpow_zero]
  map_mul' x y := by
    rw [← finprod_mul_distrib (ratFinite_mulSupport x) (ratFinite_mulSupport y)]
    congr 1
    ext v
    have hx0 : Valued.v (x.1 v) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((FiniteAdeleRing.isUnit_iff.mp x.isUnit).1 v)
    have hy0 : Valued.v (y.1 v) ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr ((FiniteAdeleRing.isUnit_iff.mp y.isUnit).1 v)
    have hmul : (x * y).1 v = x.1 v * y.1 v := rfl
    rw [hmul, map_mul, WithZero.log_mul hx0 hy0, neg_add, zpow_add]

private lemma ratFiniteHom_pos (x : (FiniteAdeleRing (𝓞 ℚ) ℚ)ˣ) : 0 < (ratFiniteHom x : ℚ) := by
  change 0 < ((∏ᶠ v : HeightOneSpectrum (𝓞 ℚ),
    (ratPrimeUnit v) ^ (-WithZero.log (Valued.v (x.1 v))) : ℚˣ) : ℚ)
  rw [finprod_eq_prod _ (ratFinite_mulSupport x), Units.coe_prod]
  refine Finset.prod_pos fun v _ => ?_
  rw [Units.val_zpow_eq_zpow_val]
  exact zpow_pos (ratPrimeUnit_pos v) _

private lemma ratFiniteHom_diag_valuation (q : ℚˣ) (w : HeightOneSpectrum (𝓞 ℚ)) :
    w.valuation ℚ (ratFiniteHom (FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ q) : ℚ) =
      w.valuation ℚ (q : ℚ) := by
  classical
  let x := FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ q
  have hsupp : (Function.mulSupport fun v : HeightOneSpectrum (𝓞 ℚ) =>
      (ratPrimeUnit v) ^ (-WithZero.log (Valued.v (x.1 v)))).Finite := ratFinite_mulSupport x
  change w.valuation ℚ ((∏ᶠ v, (ratPrimeUnit v) ^ (-WithZero.log (Valued.v (x.1 v))) : ℚˣ) : ℚ) = _
  rw [finprod_eq_prod _ hsupp, Units.coe_prod, map_prod]
  have hval : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      w.valuation ℚ (((ratPrimeUnit v) ^ (-WithZero.log (Valued.v (x.1 v))) : ℚˣ) : ℚ) =
        if v = w then w.valuation ℚ (q : ℚ) else 1 := by
    intro v
    rw [Units.val_zpow_eq_zpow_val, map_zpow₀]
    change (w.valuation ℚ (ratPrimeGen v : ℚ)) ^ (-WithZero.log (Valued.v (x.1 v))) = _
    rw [ratPrimeGen_valuation v w]
    by_cases hvw : v = w
    · subst hvw
      rw [if_pos rfl, if_pos rfl]
      have hx : Valued.v (x.1 v) = v.valuation ℚ (q : ℚ) := by
        simpa [x, FiniteAdeleRing.unitEmbedding_apply] using
          HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (q : ℚ)
      rw [hx]
      have hq0 : v.valuation ℚ (q : ℚ) ≠ 0 := (Valuation.ne_zero_iff _).mpr q.ne_zero
      rw [← WithZero.exp_zsmul, smul_eq_mul, mul_neg_one, neg_neg, WithZero.exp_log hq0]
    · rw [if_neg hvw, if_neg hvw, one_zpow]
  simp_rw [hval]
  by_cases hw : w ∈ hsupp.toFinset
  · rw [Finset.prod_ite_eq' hsupp.toFinset w, if_pos hw]
  · rw [Finset.prod_ite_eq' hsupp.toFinset w, if_neg hw]
    rw [Set.Finite.mem_toFinset, Function.mem_mulSupport, not_not] at hw
    have hx : Valued.v (x.1 w) = w.valuation ℚ (q : ℚ) := by
      simpa [x, FiniteAdeleRing.unitEmbedding_apply] using
        HeightOneSpectrum.valuedAdicCompletion_eq_valuation' w (q : ℚ)
    have hq0 : w.valuation ℚ (q : ℚ) ≠ 0 := (Valuation.ne_zero_iff _).mpr q.ne_zero
    by_contra hne
    have hlog : -WithZero.log (Valued.v (x.1 w)) ≠ 0 := by
      rw [hx, neg_ne_zero]
      intro h0
      apply hne
      rw [← WithZero.exp_log hq0, h0, WithZero.exp_zero]
    have hgt : (1 : ℚ) < (ratPrimeUnit w : ℚ) := by
      change (1 : ℚ) < (ratPrimeGen w : ℚ)
      exact_mod_cast (ratPrimeGen_prime w).one_lt
    have hval1 : ((ratPrimeUnit w : ℚ) ^ (-WithZero.log (Valued.v (x.1 w)))) = 1 := by
      simpa [Units.ext_iff] using hw
    rcases lt_or_gt_of_ne hlog with hl | hl
    · have : (ratPrimeUnit w : ℚ) ^ (-WithZero.log (Valued.v (x.1 w))) < 1 := by
        have hlt := zpow_lt_zpow_right₀ hgt hl
        simpa using hlt
      linarith
    · have : 1 < (ratPrimeUnit w : ℚ) ^ (-WithZero.log (Valued.v (x.1 w))) :=
        one_lt_zpow₀ hgt hl
      linarith

private lemma adeleSplits_rat : AdeleSplits ℚ := by
  let s : (NumberField.AdeleRing (𝓞 ℚ) ℚ)ˣ →* ℚˣ :=
    (ratSignHom.comp (Units.map (RingHom.fst _ _).toMonoidHom)) *
      (ratFiniteHom.comp (Units.map (RingHom.snd _ _).toMonoidHom))
  refine ⟨s, ?_⟩
  ext q
  change (ratSignHom (Units.map (algebraMap ℚ (NumberField.InfiniteAdeleRing ℚ)).toMonoidHom q) *
    ratFiniteHom (FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ q) : ℚˣ).1 = (q : ℚ)
  set y : ℚˣ := ratFiniteHom (FiniteAdeleRing.unitEmbedding (𝓞 ℚ) ℚ q)
  have hy_pos : 0 < (y : ℚ) := ratFiniteHom_pos _
  set r : ℚˣ := y * q⁻¹
  have hr_val : ∀ w : HeightOneSpectrum (𝓞 ℚ), w.valuation ℚ (r : ℚ) = 1 := by
    intro w
    change w.valuation ℚ ((y : ℚ) * ((q⁻¹ : ℚˣ) : ℚ)) = 1
    rw [map_mul, ratFiniteHom_diag_valuation, ← map_mul, Units.mul_inv, map_one]
  have hr_mem : (r : ℚ) ∈ (algebraMap (𝓞 ℚ) ℚ).range :=
    HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 ℚ) ℚ (r : ℚ) (fun w => (hr_val w).le)
  have hrinv_mem : ((r⁻¹ : ℚˣ) : ℚ) ∈ (algebraMap (𝓞 ℚ) ℚ).range := by
    refine HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 ℚ) ℚ ((r⁻¹ : ℚˣ) : ℚ) (fun w => ?_)
    have h1 : w.valuation ℚ (r : ℚ) * w.valuation ℚ ((r⁻¹ : ℚˣ) : ℚ) = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    rw [hr_val w, one_mul] at h1
    exact h1.le
  rcases hr_mem with ⟨a, ha⟩
  rcases hrinv_mem with ⟨b, hb⟩
  have hab : a * b = 1 := by
    apply Subtype.ext
    change ((a : ℚ) * (b : ℚ)) = (1 : ℚ)
    rw [show (a : ℚ) = algebraMap (𝓞 ℚ) ℚ a from rfl,
      show (b : ℚ) = algebraMap (𝓞 ℚ) ℚ b from rfl, ha, hb]
    exact_mod_cast Units.mul_inv r
  have ha_unit : IsUnit a := isUnit_iff_exists_inv.mpr ⟨b, hab⟩
  have hr_pm : (r : ℚ) = 1 ∨ (r : ℚ) = -1 := by
    rw [← ha]
    exact Rat.RingOfIntegers.isUnit_iff.mp ha_unit
  rw [ratSignHom_diag q, Units.val_mul]
  have hy_eq : (y : ℚ) = (r : ℚ) * (q : ℚ) := by
    simp [r]
  rcases hr_pm with hr1 | hrn1
  · have hyq : (y : ℚ) = (q : ℚ) := by rw [hy_eq, hr1, one_mul]
    have hq_pos : 0 < (q : ℚ) := by rwa [← hyq]
    simp [hq_pos, hyq]
  · have hyq : (y : ℚ) = -(q : ℚ) := by rw [hy_eq, hrn1, neg_one_mul]
    have hq_neg : (q : ℚ) < 0 := by linarith
    simp [hq_neg.not_gt, hyq]

/-! ### Part 2: Divisibility in `Kˣ` forces torsion -/

private lemma valuation_eq_one_of_infinite_prime_roots {K : Type} [Field K] [NumberField K]
    (α : Kˣ) (hdiv : ∀ N : ℕ, ∃ p : ℕ, p.Prime ∧ N < p ∧ ∃ β : Kˣ, β ^ p = α)
    (v : HeightOneSpectrum (𝓞 K)) : v.valuation K (α : K) = 1 := by
  have hα0 : v.valuation K (α : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr α.ne_zero
  set k : ℤ := WithZero.log (v.valuation K (α : K)) with hk_def
  obtain ⟨p, _, hp_gt, β, hβ⟩ := hdiv k.natAbs
  have hpow : (v.valuation K (β : K)) ^ p = v.valuation K (α : K) := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hβ]
  have hlog : (p : ℤ) * WithZero.log (v.valuation K (β : K)) = k := by
    have h1 := congr_arg WithZero.log hpow
    rw [WithZero.log_pow] at h1
    simpa [hk_def, nsmul_eq_mul] using h1
  have hdvd : p ∣ k.natAbs := by
    have h1 : (p : ℤ) ∣ k := ⟨WithZero.log (v.valuation K (β : K)), hlog.symm⟩
    exact Int.natCast_dvd.mp h1
  have hk0 : k.natAbs = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hp_gt
  have hk_zero : k = 0 := Int.natAbs_eq_zero.mp hk0
  rw [← WithZero.exp_log hα0, ← hk_def, hk_zero, WithZero.exp_zero]

private lemma mem_torsion_of_infinite_prime_roots {K : Type} [Field K] [NumberField K]
    (α : Kˣ) (hdiv : ∀ N : ℕ, ∃ p : ℕ, p.Prime ∧ N < p ∧ ∃ β : Kˣ, β ^ p = α) :
    ∃ u : (𝓞 K)ˣ, (u : K) = (α : K) ∧ u ∈ NumberField.Units.torsion K := by
  have hval : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K (α : K) = 1 :=
    valuation_eq_one_of_infinite_prime_roots α hdiv
  have liftUnit : ∀ x : Kˣ, (∀ v : HeightOneSpectrum (𝓞 K), v.valuation K (x : K) = 1) →
      ∃ u : (𝓞 K)ˣ, (u : K) = (x : K) := by
    intro x hx
    obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K (x : K)
      (fun v => (hx v).le)
    obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K ((x⁻¹ : Kˣ) : K)
      (fun v => by
        have h1 : v.valuation K (x : K) * v.valuation K ((x⁻¹ : Kˣ) : K) = 1 := by
          rw [← map_mul, Units.mul_inv, map_one]
        rw [hx v, one_mul] at h1
        exact h1.le)
    have hab : a * b = 1 := by
      apply Subtype.ext
      change (a : K) * (b : K) = 1
      rw [show (a : K) = algebraMap (𝓞 K) K a from rfl,
        show (b : K) = algebraMap (𝓞 K) K b from rfl, ha, hb]
      exact_mod_cast Units.mul_inv x
    have hba : b * a = 1 := by rw [mul_comm]; exact hab
    exact ⟨⟨a, b, hab, hba⟩, ha⟩
  obtain ⟨u, hu⟩ := liftUnit α hval
  refine ⟨u, hu, ?_⟩
  let B := NumberField.Units.basisUnitLattice K
  let q : NumberField.Units.unitLattice K :=
    ⟨NumberField.Units.logEmbedding K (Additive.ofMul u), ⟨Additive.ofMul u, trivial, rfl⟩⟩
  have hq0 : q = 0 := by
    apply B.repr.injective
    ext i
    rw [map_zero, Finsupp.coe_zero, Pi.zero_apply]
    set c : ℤ := B.repr q i
    obtain ⟨p, hp, hp_gt, β, hβ⟩ := hdiv c.natAbs
    have hβ_val : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K (β : K) = 1 := by
      intro v
      have hβ0 : v.valuation K (β : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr β.ne_zero
      have h1 : (v.valuation K (β : K)) ^ p = 1 := by
        rw [← map_pow, ← Units.val_pow_eq_pow_val, hβ, hval v]
      have h2 := congr_arg WithZero.log h1
      rw [WithZero.log_pow, WithZero.log_one] at h2
      have h3 : (p : ℤ) * WithZero.log (v.valuation K (β : K)) = 0 := by
        simpa [nsmul_eq_mul] using h2
      have hpz : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      have hlog0 : WithZero.log (v.valuation K (β : K)) = 0 := (mul_eq_zero.mp h3).resolve_left hpz
      rw [← WithZero.exp_log hβ0, hlog0, WithZero.exp_zero]
    obtain ⟨w, hw⟩ := liftUnit β hβ_val
    have hwu : w ^ p = u := by
      apply NumberField.Units.coe_injective
      change ((w ^ p : (𝓞 K)ˣ) : K) = (u : K)
      rw [NumberField.Units.coe_pow, show (w : K) = algebraMap (𝓞 K) K w from rfl,
        show (u : K) = algebraMap (𝓞 K) K u from rfl, hw, hu, ← Units.val_pow_eq_pow_val, hβ]
    let qw : NumberField.Units.unitLattice K :=
      ⟨NumberField.Units.logEmbedding K (Additive.ofMul w), ⟨Additive.ofMul w, trivial, rfl⟩⟩
    have hsmul : p • qw = q := by
      apply Subtype.ext
      change p • NumberField.Units.logEmbedding K (Additive.ofMul w) =
        NumberField.Units.logEmbedding K (Additive.ofMul u)
      rw [← map_nsmul, ← hwu]
      rfl
    have hdvd : (p : ℤ) ∣ c := by
      refine ⟨B.repr qw i, ?_⟩
      change B.repr q i = (p : ℤ) * B.repr qw i
      rw [← hsmul, map_nsmul, Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul]
    exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd.mp hdvd) hp_gt)
  have hlog0 : NumberField.Units.logEmbedding K (Additive.ofMul u) = 0 := congr_arg Subtype.val hq0
  have hker : Additive.ofMul u ∈ (NumberField.Units.logEmbedding K).ker := hlog0
  rw [NumberField.Units.dirichletUnitTheorem.logEmbedding_ker] at hker
  exact hker

private lemma pow_torsionOrder_eq_one_of_infinite_prime_roots {K : Type} [Field K] [NumberField K]
    (α : Kˣ) (hdiv : ∀ N : ℕ, ∃ p : ℕ, p.Prime ∧ N < p ∧ ∃ β : Kˣ, β ^ p = α) :
    α ^ (NumberField.Units.torsionOrder K) = 1 := by
  obtain ⟨u, hu, hmem⟩ := mem_torsion_of_infinite_prime_roots α hdiv
  let t : NumberField.Units.torsion K := ⟨u, hmem⟩
  have : Fintype (NumberField.Units.torsion K) := Fintype.ofFinite _
  have ht : t ^ (NumberField.Units.torsionOrder K) = 1 := by
    rw [NumberField.Units.torsionOrder, Nat.card_eq_fintype_card]
    exact pow_card_eq_one
  have hu_pow : u ^ (NumberField.Units.torsionOrder K) = 1 := congr_arg Subtype.val ht
  ext
  rw [Units.val_pow_eq_pow_val, ← hu, ← NumberField.Units.coe_pow, hu_pow,
    NumberField.Units.coe_one, Units.val_one]

/-! ### Part 3: Archimedean squares are divisible -/

private lemma isUnit_of_pow_isUnit {M : Type*} [CommMonoid M] {a : M} {n : ℕ}
    (h : IsUnit (a ^ n)) (hn : n ≠ 0) : IsUnit a := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ'] at h
  exact isUnit_of_mul_isUnit_left h

private lemma infiniteAdele_sq_divisible {K : Type} [Field K] [NumberField K]
    (x : (NumberField.InfiniteAdeleRing K)ˣ) (n : ℕ) (hn : n ≠ 0) :
    ∃ y : (NumberField.InfiniteAdeleRing K)ˣ, y ^ n = x ^ 2 := by
  let e := NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace K
  let x' := Units.mapEquiv e.toMulEquiv x
  have hr_ne : ∀ v : {w : NumberField.InfinitePlace K // w.IsReal}, (x'.1.1 v) ≠ 0 := by
    intro v h0
    have h1 := congr_fun (congr_arg Prod.fst x'.mul_inv) v
    change x'.1.1 v * (x'⁻¹).1.1 v = 1 at h1
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hc_ne : ∀ v : {w : NumberField.InfinitePlace K // w.IsComplex}, (x'.1.2 v) ≠ 0 := by
    intro v h0
    have h1 := congr_fun (congr_arg Prod.snd x'.mul_inv) v
    change x'.1.2 v * (x'⁻¹).1.2 v = 1 at h1
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  let yr : {w : NumberField.InfinitePlace K // w.IsReal} → ℝ :=
    fun v => ((x'.1.1 v) ^ 2) ^ ((1 : ℝ) / (n : ℝ))
  let yc : {w : NumberField.InfinitePlace K // w.IsComplex} → ℂ :=
    fun v => Complex.exp (Complex.log ((x'.1.2 v) ^ 2) / (n : ℂ))
  have hyr_pow : ∀ v, (yr v) ^ n = (x'.1.1 v) ^ 2 := by
    intro v
    have hpos : 0 < (x'.1.1 v) ^ 2 := sq_pos_of_ne_zero (hr_ne v)
    rw [← Real.rpow_natCast (yr v) n, ← Real.rpow_mul hpos.le]
    have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [one_div_mul_cancel hnR, Real.rpow_one]
  have hyc_pow : ∀ v, (yc v) ^ n = (x'.1.2 v) ^ 2 := by
    intro v
    rw [← Complex.exp_nat_mul]
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    rw [mul_div_cancel₀ _ hnC, Complex.exp_log (pow_ne_zero 2 (hc_ne v))]
  have hy_unit : IsUnit (yr, yc) := by
    have hpow_unit : IsUnit ((yr, yc) ^ n) := by
      have heq : (yr, yc) ^ n = (x' ^ 2).1 := by
        ext v
        · exact hyr_pow v
        · exact hyc_pow v
      rw [heq]
      exact (x' ^ 2).isUnit
    exact isUnit_of_pow_isUnit hpow_unit hn
  rcases hy_unit with ⟨y', hy'⟩
  let y := (Units.mapEquiv e.toMulEquiv).symm y'
  refine ⟨y, ?_⟩
  apply (Units.mapEquiv e.toMulEquiv).injective
  rw [map_pow, map_pow]
  have hy_map : Units.mapEquiv e.toMulEquiv y = y' := MulEquiv.apply_symm_apply _ _
  rw [hy_map]
  ext v
  · change (y'.1.1 v) ^ n = (x'.1.1 v) ^ 2
    rw [hy']
    exact hyr_pow v
  · change (y'.1.2 v) ^ n = (x'.1.2 v) ^ 2
    rw [hy']
    exact hyc_pow v

/-! ### Part 4: Newton iteration and integral finite ideles -/

private noncomputable def mkAdeleUnit {K : Type} [Field K] [NumberField K] :
    (NumberField.InfiniteAdeleRing K)ˣ × (FiniteAdeleRing (𝓞 K) K)ˣ ≃*
      (NumberField.AdeleRing (𝓞 K) K)ˣ :=
  MulEquiv.prodUnits.symm

private lemma val_eq_of_sub_lt {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {a b : v.adicCompletion K}
    (hb : Valued.v b = 1) (hab : Valued.v (a - b) < 1) : Valued.v a = 1 := by
  have hle : Valued.v a ≤ 1 := by
    have h1 : a = (a - b) + b := by ring
    rw [h1]
    exact (Valuation.map_add _ _ _).trans (max_le hab.le hb.le)
  have hge : 1 ≤ Valued.v a := by
    by_contra hlt
    push Not at hlt
    have h1 : b = a - (a - b) := by ring
    have hb_lt : Valued.v b < 1 := by
      rw [h1]
      exact (Valuation.map_sub _ _ _).trans_lt (max_lt hlt hab)
    exact hb_lt.ne hb
  exact le_antisymm hle hge

private lemma valued_natCast_le_one {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) (m : ℕ) :
    Valued.v (m : v.adicCompletion K) ≤ 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (Valuation.map_add _ _ _).trans (max_le ih (by simp))

private lemma withZero_lt_one_iff_le_exp_neg_one (a : ℤᵐ⁰) :
    a < 1 ↔ a ≤ WithZero.exp (-1) := by
  cases a with
  | zero => simp
  | coe g =>
    change WithZero.exp (Multiplicative.toAdd g) < WithZero.exp 0 ↔
      WithZero.exp (Multiplicative.toAdd g) ≤ WithZero.exp (-1)
    rw [WithZero.exp_lt_exp, WithZero.exp_le_exp]
    omega

private lemma exists_pow_eq_of_sub_one_lt {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {u : v.adicCompletion K} {n : ℕ}
    (hn : 1 ≤ n) (hu : Valued.v (u - 1) < 1) (hnv : Valued.v (n : v.adicCompletion K) = 1) :
    ∃ y : v.adicCompletion K, Valued.v (y - 1) < 1 ∧ y ^ n = u := by
  let F := v.adicCompletion K
  let step : F → F := fun x => x - (x ^ n - u) / ((n : F) * x ^ (n - 1))
  let x : ℕ → F := Nat.rec 1 (fun _ prev => step prev)
  have hstep : ∀ k : ℕ,
      Valued.v (x k - 1) < 1 ∧
      Valued.v ((x k) ^ n - u) ≤ WithZero.exp (-(k + 1 : ℤ)) ∧
      Valued.v (x (k + 1) - x k) ≤ WithZero.exp (-(k + 1 : ℤ)) := by
    intro k
    induction k with
    | zero =>
      have h1u : Valued.v ((1 : F) ^ n - u) ≤ WithZero.exp (-(0 + 1 : ℤ)) := by
        rw [one_pow, ← neg_sub, Valuation.map_neg]
        simpa using (withZero_lt_one_iff_le_exp_neg_one _).mp hu
      have hstep0 : x (0 + 1) - x 0 = -((1 : F) ^ n - u) / ((n : F) * (1 : F) ^ (n - 1)) := by
        simp [x, step, sub_eq_add_neg, neg_div]
      refine ⟨by simp [x], by simpa [x] using h1u, ?_⟩
      simp only [hstep0, map_div₀, Valuation.map_neg, one_pow, hnv, mul_one, div_one]
      simpa [one_pow] using h1u
    | succ k ih =>
      rcases ih with ⟨hxk_sub, hxk_err, hxk_diff⟩
      have hxk_val : Valued.v (x k) = 1 := val_eq_of_sub_lt v (map_one Valued.v) hxk_sub
      have hxk1_sub : Valued.v (x (k + 1) - 1) < 1 := by
        have h1 : x (k + 1) - 1 = (x (k + 1) - x k) + (x k - 1) := by ring
        rw [h1]
        refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ hxk_sub)
        exact hxk_diff.trans_lt (by
          rw [withZero_lt_one_iff_le_exp_neg_one, WithZero.exp_le_exp]; omega)
      have hxk1_val : Valued.v (x (k + 1)) = 1 := val_eq_of_sub_lt v (map_one Valued.v) hxk1_sub
      let δ : F := -((x k) ^ n - u) / ((n : F) * (x k) ^ (n - 1))
      have hxk1_eq : x (k + 1) = δ + x k := by
        change x k - ((x k) ^ n - u) / ((n : F) * (x k) ^ (n - 1)) = δ + x k
        simp [δ, sub_eq_add_neg, neg_div, add_comm]
      have hden_val : Valued.v ((n : F) * (x k) ^ (n - 1)) = 1 := by
        rw [map_mul, map_pow, hnv, hxk_val, one_pow, mul_one]
      have hden_ne : (n : F) * (x k) ^ (n - 1) ≠ 0 := by
        intro h0
        have h1 := congr_arg (Valued.v : F → ℤᵐ⁰) h0
        rw [hden_val, map_zero] at h1
        exact one_ne_zero h1
      have hδ_val : Valued.v δ = Valued.v ((x k) ^ n - u) := by
        simp [δ, map_div₀, hden_val]
        rw [← neg_sub, Valuation.map_neg]
      have hδ_le : Valued.v δ ≤ WithZero.exp (-(k + 1 : ℤ)) := by
        rw [hδ_val]; exact hxk_err
      have hδ_le_one : Valued.v δ ≤ 1 :=
        hδ_le.trans (by rw [← WithZero.exp_zero, WithZero.exp_le_exp]; omega)
      have hbinom : (x (k + 1)) ^ n - u =
          ∑ j ∈ (Finset.range (n + 1)).filter (fun j => 2 ≤ j),
            δ ^ j * (x k) ^ (n - j) * (n.choose j : F) := by
        rw [hxk1_eq, add_pow]
        have h0mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
        have h1mem : 1 ∈ (Finset.range (n + 1)).erase 0 := by
          simp only [Finset.mem_erase, Finset.mem_range]; omega
        rw [← Finset.add_sum_erase _ _ h0mem, ← Finset.add_sum_erase _ _ h1mem]
        have hfilt : ((Finset.range (n + 1)).erase 0).erase 1 =
            (Finset.range (n + 1)).filter (fun j => 2 ≤ j) := by
          ext j
          simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
          omega
        rw [hfilt]
        have hterm0 : δ ^ 0 * (x k) ^ (n - 0) * (n.choose 0 : F) = (x k) ^ n := by simp
        have hterm1 : δ ^ 1 * (x k) ^ (n - 1) * (n.choose 1 : F) = -((x k) ^ n - u) := by
          simp only [pow_one, Nat.choose_one_right, δ]
          have hmul : (-((x k) ^ n - u) / ((n : F) * (x k) ^ (n - 1))) * (x k) ^ (n - 1) * (n : F) =
              -((x k) ^ n - u) * (((n : F) * (x k) ^ (n - 1)) / ((n : F) * (x k) ^ (n - 1))) := by
            ring
          rw [hmul, div_self hden_ne, mul_one]
        rw [hterm0, hterm1]
        ring
      have herr_next : Valued.v ((x (k + 1)) ^ n - u) ≤ WithZero.exp (-((k + 1 : ℕ) + 1 : ℤ)) := by
        rw [hbinom]
        apply Valuation.map_sum_le
        intro j hj
        have hj2 : 2 ≤ j := (Finset.mem_filter.mp hj).2
        rw [map_mul, map_mul, map_pow, map_pow, hxk_val, one_pow, mul_one]
        have hpow_le : (Valued.v δ) ^ j ≤ (Valued.v δ) ^ 2 := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj2
          rw [pow_add]
          exact mul_le_of_le_one_right' (pow_le_one' hδ_le_one m)
        have hterm_le : (Valued.v δ) ^ j * Valued.v (n.choose j : F) ≤ (Valued.v δ) ^ 2 :=
          (mul_le_mul_of_nonneg_left (valued_natCast_le_one v (n.choose j)) zero_le).trans
            (by rw [mul_one]; exact hpow_le)
        refine hterm_le.trans ?_
        have hsq : (Valued.v δ) ^ 2 ≤ (WithZero.exp (-(k + 1 : ℤ))) ^ 2 :=
          pow_le_pow_left' hδ_le 2
        refine hsq.trans ?_
        rw [← WithZero.exp_nsmul, nsmul_eq_mul, WithZero.exp_le_exp]
        omega
      have hdiff_next : Valued.v (x (k + 2) - x (k + 1)) ≤ WithZero.exp (-((k + 1 : ℕ) + 1 : ℤ)) := by
        have h1 : x (k + 2) - x (k + 1) =
            -((x (k + 1)) ^ n - u) / ((n : F) * (x (k + 1)) ^ (n - 1)) := by
          simp [x, step, sub_eq_add_neg, neg_div]
        rw [h1, map_div₀, Valuation.map_neg, map_mul, map_pow, hnv, hxk1_val, one_pow, mul_one,
          div_one]
        exact herr_next
      exact ⟨hxk1_sub, herr_next, hdiff_next⟩
  have hdiff_ge : ∀ m k : ℕ, k ≤ m → Valued.v (x m - x k) ≤ WithZero.exp (-(k + 1 : ℤ)) := by
    intro m k hkm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    clear hkm
    induction d with
    | zero => simp
    | succ d ih =>
      have hsplit : x (k + (d + 1)) - x k = (x (k + d + 1) - x (k + d)) + (x (k + d) - x k) := by
        rw [← add_assoc]; ring
      rw [hsplit]
      refine (Valuation.map_add _ _ _).trans (max_le ?_ ih)
      exact (hstep (k + d)).2.2.trans (by rw [WithZero.exp_le_exp]; omega)
  have hcauchy : CauchySeq x := by
    rw [Filter.HasBasis.cauchySeq_iff (Valued.hasBasis_uniformity F ℤᵐ⁰)]
    intro γ _
    let γ_emb : ℤᵐ⁰ := MonoidWithZeroHom.ValueGroup₀.embedding γ.1
    have hγ0 : γ_emb ≠ 0 := by
      intro h0
      have h1 : γ.1 = 0 :=
        (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective) (by rw [map_zero]; exact h0)
      exact γ.ne_zero h1
    set m0 : ℤ := WithZero.log γ_emb
    refine ⟨m0.natAbs + 1, fun a ha b hb => ?_⟩
    change Valued.v.restrict (x b - x a) < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding]
    have hle : Valued.v (x b - x a) ≤ WithZero.exp (-(min a b + 1 : ℤ)) := by
      rcases le_total a b with hab | hba
      · rw [min_eq_left hab]; exact hdiff_ge b a hab
      · rw [min_eq_right hba, ← neg_sub, Valuation.map_neg]; exact hdiff_ge a b hba
    refine hle.trans_lt ?_
    change WithZero.exp (-(min a b + 1 : ℤ)) < γ_emb
    rw [← WithZero.exp_log hγ0, WithZero.exp_lt_exp]
    have hmin : m0.natAbs + 1 ≤ min a b := le_min ha hb
    omega
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hpow_lim : Filter.Tendsto (fun k => (x k) ^ n - u) Filter.atTop (nhds (y ^ n - u)) :=
    (hy.pow n).sub tendsto_const_nhds
  have hzero_lim : Filter.Tendsto (fun k => (x k) ^ n - u) Filter.atTop (nhds 0) := by
    rw [Filter.HasBasis.tendsto_right_iff (Valued.hasBasis_nhds_zero F ℤᵐ⁰)]
    intro γ _
    let γ_emb : ℤᵐ⁰ := MonoidWithZeroHom.ValueGroup₀.embedding γ.1
    have hγ0 : γ_emb ≠ 0 := by
      intro h0
      have h1 : γ.1 = 0 :=
        (MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.injective) (by rw [map_zero]; exact h0)
      exact γ.ne_zero h1
    set m0 : ℤ := WithZero.log γ_emb
    rw [Filter.eventually_atTop]
    refine ⟨m0.natAbs + 1, fun k hk => ?_⟩
    change Valued.v.restrict ((x k) ^ n - u) < γ.1
    rw [Valuation.restrict_lt_iff_lt_embedding]
    refine (hstep k).2.1.trans_lt ?_
    change WithZero.exp (-(k + 1 : ℤ)) < γ_emb
    rw [← WithZero.exp_log hγ0, WithZero.exp_lt_exp]
    omega
  have hyn : y ^ n = u := sub_eq_zero.mp (tendsto_nhds_unique hpow_lim hzero_lim)
  have hy_sub : Valued.v (y - 1) < 1 := by
    have hopen : {z : F | Valued.v (z - y) < 1} ∈ nhds y := by
      rw [Valued.mem_nhds]
      refine ⟨1, fun z hz => ?_⟩
      change Valued.v.restrict (z - y) < (1 : _) at hz
      simpa [Valuation.restrict_lt_iff_lt_embedding] using hz
    obtain ⟨k, hk⟩ := (hy.eventually hopen).exists
    have hsplit : y - 1 = (-(x k - y)) + (x k - 1) := by ring
    rw [hsplit]
    exact (Valuation.map_add _ _ _).trans_lt (max_lt (by rw [Valuation.map_neg]; exact hk) (hstep k).1)
  exact ⟨y, hy_sub, hyn⟩

private lemma exists_residue_exponent {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) :
    ∃ N : ℕ, 0 < N ∧ ∀ a : v.adicCompletion K, Valued.v a = 1 → Valued.v (a ^ N - 1) < 1 := by
  have : v.asIdeal.IsMaximal := v.isMaximal
  have : Finite (𝓞 K ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  have : Fintype (𝓞 K ⧸ v.asIdeal)ˣ := Fintype.ofFinite _
  let N : ℕ := Fintype.card (𝓞 K ⧸ v.asIdeal)ˣ
  refine ⟨N, Fintype.card_pos, fun a ha => ?_⟩
  have hdense := HeightOneSpectrum.denseRange_algebraMap (R := 𝓞 K) (K := K) v
  have hopen : {z : v.adicCompletion K | Valued.v (z - a) < 1} ∈ nhds a := by
    rw [Valued.mem_nhds]
    refine ⟨1, fun z hz => ?_⟩
    change Valued.v.restrict (z - a) < (1 : _) at hz
    simpa [Valuation.restrict_lt_iff_lt_embedding] using hz
  have hmem_cl : a ∈ closure (Set.range (algebraMap K (v.adicCompletion K))) := hdense a
  obtain ⟨z, hz, ⟨k, rfl⟩⟩ := mem_closure_iff_nhds.mp hmem_cl _ hopen
  have hk : Valued.v (algebraMap K (v.adicCompletion K) k - a) < 1 := hz
  have hk_val : v.valuation K k = 1 := by
    have hcoe_eq : algebraMap K (v.adicCompletion K) k = (k : v.adicCompletion K) := rfl
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v k, ← hcoe_eq]
    exact val_eq_of_sub_lt v ha hk
  obtain ⟨n, d, hnd⟩ := v.exists_primeCompl_mul_eq_of_integer k hk_val.le
  let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let q : 𝓞 K →+* 𝓞 K ⧸ v.asIdeal := Ideal.Quotient.mk v.asIdeal
  have hd_ne : q d.1 ≠ 0 := by
    intro h0
    exact d.2 ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (q n * (q d.1)⁻¹)
  have hdr : (d.1 : 𝓞 K) * r - n ∈ v.asIdeal := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul]
    change q d.1 * q r - q n = 0
    rw [show q r = q n * (q d.1)⁻¹ from hr, mul_comm (q d.1), mul_assoc, inv_mul_cancel₀ hd_ne,
      mul_one, sub_self]
  have hkr : v.valuation K (k - algebraMap (𝓞 K) K r) < 1 := by
    have hd_val : v.valuation K (algebraMap (𝓞 K) K d.1) = 1 := by
      rw [HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.intValuation_eq_one_iff_mem_primeCompl]
      exact d.2
    have hmul : (k - algebraMap (𝓞 K) K r) * algebraMap (𝓞 K) K d.1 =
        algebraMap (𝓞 K) K (n - d.1 * r) := by
      rw [sub_mul, hnd, map_sub, map_mul, mul_comm (algebraMap (𝓞 K) K r)]
    have hval_mul : v.valuation K ((k - algebraMap (𝓞 K) K r) * algebraMap (𝓞 K) K d.1) < 1 := by
      rw [hmul, HeightOneSpectrum.valuation_of_algebraMap,
        ← neg_sub, Valuation.map_neg, HeightOneSpectrum.intValuation_lt_one_iff_mem]
      exact hdr
    rwa [map_mul, hd_val, mul_one] at hval_mul
  have har : Valued.v (a - algebraMap (𝓞 K) (v.adicCompletion K) r) < 1 := by
    have h1 : a - algebraMap (𝓞 K) (v.adicCompletion K) r =
        -(algebraMap K (v.adicCompletion K) k - a) +
          algebraMap K (v.adicCompletion K) (k - algebraMap (𝓞 K) K r) := by
      rw [map_sub, IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K)]
      ring
    rw [h1]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
    · rw [Valuation.map_neg]; exact hk
    · change Valued.v ((k - algebraMap (𝓞 K) K r : K) : v.adicCompletion K) < 1
      rwa [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  have hr_not_mem : r ∉ v.asIdeal := by
    intro hmem
    have hr_lt : Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) r) < 1 := by
      rw [IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K)]
      change Valued.v ((algebraMap (𝓞 K) K r : K) : v.adicCompletion K) < 1
      rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
        HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
      exact hmem
    have h1 : a = (a - algebraMap (𝓞 K) (v.adicCompletion K) r) +
        algebraMap (𝓞 K) (v.adicCompletion K) r := by ring
    have ha_lt : Valued.v a < 1 := by
      rw [h1]
      exact (Valuation.map_add _ _ _).trans_lt (max_lt har hr_lt)
    exact ha_lt.ne ha
  have hr_pow : Valued.v ((algebraMap (𝓞 K) (v.adicCompletion K) r) ^ N - 1) < 1 := by
    have hqr_ne : q r ≠ 0 := fun h0 => hr_not_mem ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
    have hpow1 : (Units.mk0 (q r) hqr_ne) ^ N = 1 := pow_card_eq_one
    have hmem : r ^ N - 1 ∈ v.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one]
      have h1 : (q r) ^ N = 1 := congr_arg Units.val hpow1
      rw [h1, sub_self]
    have h2 : (algebraMap (𝓞 K) (v.adicCompletion K) r) ^ N - 1 =
        algebraMap (𝓞 K) (v.adicCompletion K) (r ^ N - 1) := by
      rw [map_sub, map_pow, map_one]
    rw [h2, IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K)]
    change Valued.v ((algebraMap (𝓞 K) K (r ^ N - 1) : K) : v.adicCompletion K) < 1
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
      HeightOneSpectrum.valuation_of_algebraMap, HeightOneSpectrum.intValuation_lt_one_iff_mem]
    exact hmem
  have hpow_diff : Valued.v (a ^ N - (algebraMap (𝓞 K) (v.adicCompletion K) r) ^ N) < 1 := by
    have hr_le : Valued.v (algebraMap (𝓞 K) (v.adicCompletion K) r) ≤ 1 := by
      rw [IsScalarTower.algebraMap_apply (𝓞 K) K (v.adicCompletion K)]
      change Valued.v ((algebraMap (𝓞 K) K r : K) : v.adicCompletion K) ≤ 1
      rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
        HeightOneSpectrum.valuation_of_algebraMap]
      exact v.intValuation_le_one r
    have haux : ∀ m : ℕ, Valued.v (a ^ m - (algebraMap (𝓞 K) (v.adicCompletion K) r) ^ m) < 1 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have h1 : a ^ (m + 1) - (algebraMap (𝓞 K) (v.adicCompletion K) r) ^ (m + 1) =
            a ^ m * (a - algebraMap (𝓞 K) (v.adicCompletion K) r) +
              (a ^ m - (algebraMap (𝓞 K) (v.adicCompletion K) r) ^ m) *
                algebraMap (𝓞 K) (v.adicCompletion K) r := by ring
        rw [h1]
        refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ?_)
        · rw [map_mul, map_pow, ha, one_pow, one_mul]; exact har
        · rw [map_mul]
          exact (mul_le_of_le_one_right' hr_le).trans_lt ih
    exact haux N
  have hsplit : a ^ N - 1 =
      (a ^ N - (algebraMap (𝓞 K) (v.adicCompletion K) r) ^ N) +
        ((algebraMap (𝓞 K) (v.adicCompletion K) r) ^ N - 1) := by ring
  rw [hsplit]
  exact (Valuation.map_add _ _ _).trans_lt (max_lt hpow_diff hr_pow)

private lemma sub_one_lt_zpow {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {a : (v.adicCompletion K)ˣ}
    (ha : Valued.v (a.1 - 1) < 1) (z : ℤ) : Valued.v ((a ^ z).1 - 1) < 1 := by
  have ha1 : Valued.v a.1 = 1 := val_eq_of_sub_lt v (map_one Valued.v) ha
  have hnat : ∀ n : ℕ, Valued.v ((a ^ n).1 - 1) < 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : (a ^ (n + 1)).1 - 1 = a.1 ^ n * (a.1 - 1) + ((a ^ n).1 - 1) := by
        simp only [Units.val_pow_eq_pow_val]; ring
      rw [h1]
      refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ ih)
      rw [map_mul, map_pow, ha1, one_pow, one_mul]
      exact ha
  cases z with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    have hinv : (a ^ Int.negSucc n).1 - 1 = -((a ^ (n + 1))⁻¹).1 * ((a ^ (n + 1)).1 - 1) := by
      rw [zpow_negSucc]
      have hmul : ((a ^ (n + 1))⁻¹).1 * (a ^ (n + 1)).1 = 1 := Units.inv_mul _
      linear_combination hmul
    rw [hinv, map_mul, Valuation.map_neg]
    have hval_inv : Valued.v (((a ^ (n + 1))⁻¹).1) = 1 := by
      have h1 : Valued.v (((a ^ (n + 1))⁻¹).1) * Valued.v ((a ^ (n + 1)).1) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      rw [Units.val_pow_eq_pow_val, map_pow, ha1, one_pow, mul_one] at h1
      exact h1
    rw [hval_inv, one_mul]
    exact hnat (n + 1)

private lemma local_split_prime {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {q : ℕ} (hq : q.Prime)
    (hqv : Valued.v (q : v.adicCompletion K) = 1)
    (a : (v.adicCompletion K)ˣ) (ha : Valued.v a.1 = 1) :
    ∃ (e : ℕ) (ζ w : (v.adicCompletion K)ˣ),
      Valued.v ζ.1 = 1 ∧ Valued.v w.1 = 1 ∧ ζ ^ (q ^ e) = 1 ∧ a = ζ * w ^ q := by
  obtain ⟨N, hN_pos, hN⟩ := exists_residue_exponent v
  let e : ℕ := N.factorization q
  let m : ℕ := N / q ^ e
  have hN_eq : q ^ e * m = N := Nat.mul_div_cancel' (Nat.ordProj_dvd N q)
  have hcop : Nat.Coprime q m := by
    have h1 : ¬ q ∣ m := Nat.not_dvd_ordCompl hq hN_pos.ne'
    exact hq.coprime_iff_not_dvd.mpr h1
  have hcop_pow : Nat.Coprime (q ^ e) m := hcop.pow_left e
  let c : ℤ := Nat.gcdA (q ^ e) m
  let d : ℤ := Nat.gcdB (q ^ e) m
  have hbez : (q ^ e : ℤ) * c + (m : ℤ) * d = 1 := by
    have h := Nat.gcd_eq_gcd_ab (q ^ e) m
    rw [hcop_pow.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  have haN : Valued.v ((a ^ N).1 - 1) < 1 := by
    rw [Units.val_pow_eq_pow_val]; exact hN a.1 ha
  let x0 : (v.adicCompletion K)ˣ := a ^ ((m : ℤ) * d)
  have hx0_pow : Valued.v ((x0 ^ (q ^ e)).1 - 1) < 1 := by
    have heq : x0 ^ (q ^ e) = (a ^ N) ^ d := by
      simp only [x0, ← zpow_natCast, ← zpow_mul]
      congr 1
      rw [← hN_eq, Nat.cast_mul]
      ring
    rw [heq]
    exact sub_one_lt_zpow v haN d
  have hqev : Valued.v ((q ^ e : ℕ) : v.adicCompletion K) = 1 := by
    rw [Nat.cast_pow, map_pow, hqv, one_pow]
  obtain ⟨y, hy_sub, hy_pow⟩ := exists_pow_eq_of_sub_one_lt v (Nat.one_le_pow e q hq.pos) hx0_pow hqev
  have hy_val : Valued.v y = 1 := val_eq_of_sub_lt v (map_one Valued.v) hy_sub
  let yu : (v.adicCompletion K)ˣ :=
    Units.mk0 y ((Valuation.ne_zero_iff _).mp (by rw [hy_val]; exact one_ne_zero))
  let ζ : (v.adicCompletion K)ˣ := x0 * yu⁻¹
  have hζ_val : Valued.v ζ.1 = 1 := by
    have hx0_val : Valued.v x0.1 = 1 := by
      rw [Units.val_zpow_eq_zpow_val, map_zpow₀, ha, one_zpow]
    have hyu_inv : Valued.v (yu⁻¹).1 = 1 := by
      rw [Units.val_inv_eq_inv_val, map_inv₀, show yu.1 = y from rfl, hy_val, inv_one]
    rw [Units.val_mul, map_mul, hx0_val, hyu_inv, mul_one]
  have hζ_pow : ζ ^ (q ^ e) = 1 := by
    rw [mul_pow, inv_pow, mul_inv_eq_one]
    apply Units.ext
    simpa [yu] using hy_pow.symm
  let b : (v.adicCompletion K)ˣ := a * ζ⁻¹
  have hb_eq : b = a ^ ((q ^ e : ℤ) * c) * yu := by
    simp only [b, ζ, mul_inv_rev, inv_inv, x0]
    rw [mul_comm yu, ← mul_assoc]
    congr 1
    rw [← zpow_neg, ← zpow_one_add]
    have hexp : (1 : ℤ) + -((m : ℤ) * d) = (q ^ e : ℤ) * c := by linarith
    rw [hexp]
  have hb_m : Valued.v ((b ^ m).1 - 1) < 1 := by
    rw [hb_eq, mul_pow]
    have h1 : Valued.v (((a ^ ((q ^ e : ℤ) * c)) ^ m).1 - 1) < 1 := by
      have heq : (a ^ ((q ^ e : ℤ) * c)) ^ m = (a ^ N) ^ c := by
        simp only [← zpow_natCast, ← zpow_mul]
        congr 1
        rw [← hN_eq, Nat.cast_mul, Nat.cast_pow]
        ring
      rw [heq]
      exact sub_one_lt_zpow v haN c
    have h2 : Valued.v ((yu ^ m).1 - 1) < 1 := by
      simpa using sub_one_lt_zpow v (a := yu) hy_sub (m : ℤ)
    have hval1 : Valued.v (((a ^ ((q ^ e : ℤ) * c)) ^ m).1) = 1 := by
      rw [Units.val_pow_eq_pow_val, Units.val_zpow_eq_zpow_val, map_pow, map_zpow₀, ha, one_zpow,
        one_pow]
    have hsplit : ((a ^ ((q ^ e : ℤ) * c)) ^ m * yu ^ m).1 - 1 =
        ((a ^ ((q ^ e : ℤ) * c)) ^ m).1 * ((yu ^ m).1 - 1) +
          (((a ^ ((q ^ e : ℤ) * c)) ^ m).1 - 1) := by
      simp only [Units.val_mul]; ring
    rw [hsplit]
    refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ h1)
    rw [map_mul, hval1, one_mul]
    exact h2
  let r : ℤ := Nat.gcdA q m
  let t : ℤ := Nat.gcdB q m
  have hbez2 : (q : ℤ) * r + (m : ℤ) * t = 1 := by
    have h := Nat.gcd_eq_gcd_ab q m
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  let b1 : (v.adicCompletion K)ˣ := b ^ ((m : ℤ) * t)
  have hb1_sub : Valued.v (b1.1 - 1) < 1 := by
    have heq : b1 = (b ^ m) ^ t := by
      simp only [b1, ← zpow_natCast, ← zpow_mul]
    rw [heq]
    exact sub_one_lt_zpow v hb_m t
  obtain ⟨z, hz_sub, hz_pow⟩ := exists_pow_eq_of_sub_one_lt v hq.one_le hb1_sub hqv
  have hz_val : Valued.v z = 1 := val_eq_of_sub_lt v (map_one Valued.v) hz_sub
  let zu : (v.adicCompletion K)ˣ :=
    Units.mk0 z ((Valuation.ne_zero_iff _).mp (by rw [hz_val]; exact one_ne_zero))
  let w : (v.adicCompletion K)ˣ := b ^ r * zu
  have hb_val : Valued.v b.1 = 1 := by
    rw [Units.val_mul, map_mul, ha, one_mul, Units.val_inv_eq_inv_val, map_inv₀, hζ_val, inv_one]
  have hw_val : Valued.v w.1 = 1 := by
    rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, hb_val, one_zpow, one_mul]
    exact hz_val
  have hw_pow : w ^ q = b := by
    rw [mul_pow]
    have hzu : zu ^ q = b1 := by apply Units.ext; simpa [zu] using hz_pow
    rw [hzu]
    simp only [b1, ← zpow_natCast, ← zpow_mul, ← zpow_add]
    have hexp : r * (q : ℤ) + (m : ℤ) * t = 1 := by linarith
    rw [hexp, zpow_one]
  refine ⟨e, ζ, w, hζ_val, hw_val, hζ_pow, ?_⟩
  rw [hw_pow]
  simp [b]

private lemma local_root_of_coprime {K : Type} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) {r : ℕ} (hr : r.Prime)
    (hrv : Valued.v (r : v.adicCompletion K) = 1)
    {N : ℕ} (hN : ∀ a : v.adicCompletion K, Valued.v a = 1 → Valued.v (a ^ N - 1) < 1)
    (hcop : Nat.Coprime r N)
    (a : (v.adicCompletion K)ˣ) (ha : Valued.v a.1 = 1) :
    ∃ w : (v.adicCompletion K)ˣ, Valued.v w.1 = 1 ∧ w ^ r = a := by
  let c : ℤ := Nat.gcdA r N
  let d : ℤ := Nat.gcdB r N
  have hbez : (r : ℤ) * c + (N : ℤ) * d = 1 := by
    have h := Nat.gcd_eq_gcd_ab r N
    rw [hcop.gcd_eq_one, Nat.cast_one] at h
    exact h.symm
  have haN : Valued.v ((a ^ N).1 - 1) < 1 := by
    rw [Units.val_pow_eq_pow_val]; exact hN a.1 ha
  let a1 : (v.adicCompletion K)ˣ := (a ^ N) ^ d
  have ha1_sub : Valued.v (a1.1 - 1) < 1 := sub_one_lt_zpow v haN d
  obtain ⟨z, hz_sub, hz_pow⟩ := exists_pow_eq_of_sub_one_lt v hr.one_le ha1_sub hrv
  have hz_val : Valued.v z = 1 := val_eq_of_sub_lt v (map_one Valued.v) hz_sub
  let zu : (v.adicCompletion K)ˣ :=
    Units.mk0 z ((Valuation.ne_zero_iff _).mp (by rw [hz_val]; exact one_ne_zero))
  refine ⟨a ^ c * zu, ?_, ?_⟩
  · rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, ha, one_zpow, one_mul]
    exact hz_val
  · rw [mul_pow]
    have hzu : zu ^ r = a1 := by apply Units.ext; simpa [zu] using hz_pow
    rw [hzu]
    simp only [a1, ← zpow_natCast, ← zpow_mul, ← zpow_add]
    have hexp : c * (r : ℤ) + (N : ℤ) * d = 1 := by linarith
    rw [hexp, zpow_one]

private noncomputable def mkIntegralFiniteIdele {K : Type} [Field K] [NumberField K]
    (f : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ)
    (hf : ∀ v, Valued.v (f v).1 = 1) : (FiniteAdeleRing (𝓞 K) K)ˣ :=
  let a : FiniteAdeleRing (𝓞 K) K :=
    ⟨fun v => (f v).1, Filter.Eventually.of_forall fun v =>
      (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mpr (hf v).le⟩
  let b : FiniteAdeleRing (𝓞 K) K :=
    ⟨fun v => ((f v)⁻¹).1, Filter.Eventually.of_forall fun v =>
      (HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 K) K v).mpr (by
        change Valued.v (((f v)⁻¹).1) ≤ 1
        rw [Units.val_inv_eq_inv_val, map_inv₀, hf v, inv_one])⟩
  ⟨a, b,
    FiniteAdeleRing.ext (R := 𝓞 K) (K := K) fun v => (f v).mul_inv,
    FiniteAdeleRing.ext (R := 𝓞 K) (K := K) fun v => (f v).inv_mul⟩

private lemma mkIntegralFiniteIdele_apply {K : Type} [Field K] [NumberField K]
    (f : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ)
    (hf : ∀ v, Valued.v (f v).1 = 1) (v : HeightOneSpectrum (𝓞 K)) :
    (mkIntegralFiniteIdele f hf).1 v = (f v).1 := rfl

private lemma integral_finite_idele_torsion {K : Type} [Field K] [NumberField K]
    (s : (NumberField.AdeleRing (𝓞 K) K)ˣ →* Kˣ)
    (u : (FiniteAdeleRing (𝓞 K) K)ˣ) (hu : ∀ v, Valued.v (u.1 v) = 1) :
    (s (mkAdeleUnit (1, u))) ^ (NumberField.Units.torsionOrder K) = 1 := by
  let M := NumberField.Units.torsionOrder K
  let sF : (FiniteAdeleRing (𝓞 K) K)ˣ →* Kˣ :=
    s.comp (mkAdeleUnit.toMonoidHom.comp (MonoidHom.inr _ _))
  change (sF u) ^ M = 1
  have hdiv : ∀ N : ℕ, ∃ q : ℕ, q.Prime ∧ N < q ∧ ∃ β : Kˣ, β ^ q = (sF u) ^ M := by
    intro N
    obtain ⟨q, hq_gt, hq⟩ := Nat.exists_infinite_primes (N + 1)
    refine ⟨q, hq, by omega, ?_⟩
    let bad : Set (HeightOneSpectrum (𝓞 K)) :=
      {v | Valued.v (q : v.adicCompletion K) ≠ 1}
    have hbad_fin : bad.Finite := by
      have hfin := HeightOneSpectrum.Support.finite (R := 𝓞 K) ((q : K)⁻¹)
      refine hfin.subset ?_
      intro v hv
      simp only [bad, Set.mem_ofPred_eq] at hv
      have hval : Valued.v (q : v.adicCompletion K) = v.valuation K (q : K) := by
        have hcoe : ((q : K) : v.adicCompletion K) = (q : v.adicCompletion K) := by
          change algebraMap K (v.adicCompletion K) (q : K) = (q : v.adicCompletion K)
          exact map_natCast _ q
        rw [← hcoe, HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
      rw [hval] at hv
      have hle : v.valuation K (q : K) ≤ 1 := by
        have hcoe : (q : K) = algebraMap (𝓞 K) K (q : 𝓞 K) := by simp
        rw [hcoe]; exact v.valuation_le_one (q : 𝓞 K)
      have hlt : v.valuation K (q : K) < 1 := lt_of_le_of_ne hle hv
      have hq0 : v.valuation K (q : K) ≠ 0 :=
        (Valuation.ne_zero_iff _).mpr (Nat.cast_ne_zero.mpr hq.ne_zero)
      show 1 < v.valuation K ((q : K)⁻¹)
      rw [map_inv₀]
      exact one_lt_inv_iff₀.mpr ⟨zero_lt_iff.mpr hq0, hlt⟩
    let uv : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ := fun v =>
      Units.mk0 (u.1 v) ((FiniteAdeleRing.isUnit_iff.mp u.isUnit).1 v)
    have huv_val : ∀ v, Valued.v (uv v).1 = 1 := hu
    classical
    have hsplit_good : ∀ v : HeightOneSpectrum (𝓞 K), v ∉ bad →
        ∃ (e : ℕ) (ζ w : (v.adicCompletion K)ˣ),
          Valued.v ζ.1 = 1 ∧ Valued.v w.1 = 1 ∧ ζ ^ (q ^ e) = 1 ∧ uv v = ζ * w ^ q :=
      fun v hv => local_split_prime v hq (not_not.mp hv) (uv v) (huv_val v)
    let f_bad : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ :=
      fun v => if v ∈ bad then uv v else 1
    let f_tor : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ := fun v =>
      if hv : v ∈ bad then 1 else (hsplit_good v hv).choose_spec.choose
    let f_root : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ := fun v =>
      if hv : v ∈ bad then 1 else (hsplit_good v hv).choose_spec.choose_spec.choose
    have hf_bad_val : ∀ v, Valued.v (f_bad v).1 = 1 := by
      intro v; simp only [f_bad]; split_ifs <;> [exact huv_val v; simp]
    have hf_tor_val : ∀ v, Valued.v (f_tor v).1 = 1 := by
      intro v; simp only [f_tor]; split_ifs with hv
      · simp
      · exact (hsplit_good v hv).choose_spec.choose_spec.choose_spec.1
    have hf_root_val : ∀ v, Valued.v (f_root v).1 = 1 := by
      intro v; simp only [f_root]; split_ifs with hv
      · simp
      · exact (hsplit_good v hv).choose_spec.choose_spec.choose_spec.2.1
    let u_bad := mkIntegralFiniteIdele f_bad hf_bad_val
    let u_tor := mkIntegralFiniteIdele f_tor hf_tor_val
    let u_root := mkIntegralFiniteIdele f_root hf_root_val
    have hu_decomp : u = u_bad * u_tor * u_root ^ q := by
      apply Units.ext
      apply FiniteAdeleRing.ext (R := 𝓞 K) (K := K)
      intro v
      change u.1 v = u_bad.1 v * u_tor.1 v * (u_root.1 v) ^ q
      rw [mkIntegralFiniteIdele_apply, mkIntegralFiniteIdele_apply, mkIntegralFiniteIdele_apply]
      simp only [f_bad, f_tor, f_root]
      by_cases hv : v ∈ bad
      · simp [hv, uv]
      · simp only [hv, ↓reduceDIte, ↓reduceIte, Units.val_one, one_mul]
        have hspec := (hsplit_good v hv).choose_spec.choose_spec.choose_spec.2.2.2
        simpa [uv] using congr_arg Units.val hspec
    have hu_bad_M : (sF u_bad) ^ M = 1 := by
      apply pow_torsionOrder_eq_one_of_infinite_prime_roots
      intro N'
      let B : ℕ := hbad_fin.toFinset.sup fun v => (exists_residue_exponent v).choose
      obtain ⟨r, hr_gt, hr⟩ := Nat.exists_infinite_primes (max (max N' q) B + 1)
      have hr_N' : N' < r := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) (Nat.lt_of_succ_le hr_gt)
      have hr_q : q < r := lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) (Nat.lt_of_succ_le hr_gt)
      have hr_B : B < r := lt_of_le_of_lt (le_max_right _ _) (Nat.lt_of_succ_le hr_gt)
      refine ⟨r, hr, hr_N', ?_⟩
      have hroot_bad : ∀ v : HeightOneSpectrum (𝓞 K),
          ∃ w : (v.adicCompletion K)ˣ, Valued.v w.1 = 1 ∧ w ^ r = f_bad v := by
        intro v
        by_cases hv : v ∈ bad
        · have hrv : Valued.v (r : v.adicCompletion K) = 1 := by
            have hval_r : Valued.v (r : v.adicCompletion K) = v.intValuation (r : 𝓞 K) := by
              have hcoe1 : ((r : K) : v.adicCompletion K) = (r : v.adicCompletion K) := by
                change algebraMap K (v.adicCompletion K) (r : K) = (r : v.adicCompletion K)
                exact map_natCast _ r
              have hcoe2 : (r : K) = algebraMap (𝓞 K) K (r : 𝓞 K) := by simp
              rw [← hcoe1, HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hcoe2,
                HeightOneSpectrum.valuation_of_algebraMap]
            rw [hval_r, HeightOneSpectrum.intValuation_eq_one_iff]
            intro hr_mem
            have hq_mem : (q : 𝓞 K) ∈ v.asIdeal := by
              rw [← HeightOneSpectrum.intValuation_lt_one_iff_mem]
              have hval_q : Valued.v (q : v.adicCompletion K) = v.intValuation (q : 𝓞 K) := by
                have hcoe1 : ((q : K) : v.adicCompletion K) = (q : v.adicCompletion K) := by
                  change algebraMap K (v.adicCompletion K) (q : K) = (q : v.adicCompletion K)
                  exact map_natCast _ q
                have hcoe2 : (q : K) = algebraMap (𝓞 K) K (q : 𝓞 K) := by simp
                rw [← hcoe1, HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hcoe2,
                  HeightOneSpectrum.valuation_of_algebraMap]
              have hq_ne1 : v.intValuation (q : 𝓞 K) ≠ 1 := by rwa [← hval_q]
              exact lt_of_le_of_ne (v.intValuation_le_one _) hq_ne1
            have hcop_rq : Nat.Coprime r q := (hr.coprime_iff_not_dvd).mpr (by
              intro hdvd
              have hle := Nat.le_of_dvd hq.pos hdvd
              omega)
            have h1_mem : (1 : 𝓞 K) ∈ v.asIdeal := by
              have hbez := Nat.gcd_eq_gcd_ab r q
              rw [hcop_rq.gcd_eq_one, Nat.cast_one] at hbez
              have hcast : (1 : 𝓞 K) = (r : 𝓞 K) * (Nat.gcdA r q : 𝓞 K) +
                  (q : 𝓞 K) * (Nat.gcdB r q : 𝓞 K) := by
                exact_mod_cast hbez
              rw [hcast]
              exact v.asIdeal.add_mem (v.asIdeal.mul_mem_right _ hr_mem)
                (v.asIdeal.mul_mem_right _ hq_mem)
            exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1_mem)
          let Nv := (exists_residue_exponent v).choose
          have hNv_spec := (exists_residue_exponent v).choose_spec
          have hNv_le : Nv ≤ B := Finset.le_sup (f := fun v => (exists_residue_exponent v).choose)
            (hbad_fin.mem_toFinset.mpr hv)
          have hcop_rN : Nat.Coprime r Nv := hr.coprime_iff_not_dvd.mpr (by
            intro hdvd
            have hle := Nat.le_of_dvd hNv_spec.1 hdvd
            omega)
          have hfb : f_bad v = uv v := if_pos hv
          rw [hfb]
          exact local_root_of_coprime v hr hrv hNv_spec.2 hcop_rN (uv v) (huv_val v)
        · refine ⟨1, by simp, ?_⟩
          simp [f_bad, hv]
      let w_bad := mkIntegralFiniteIdele (fun v => (hroot_bad v).choose)
        (fun v => (hroot_bad v).choose_spec.1)
      refine ⟨sF w_bad, ?_⟩
      rw [← map_pow]
      congr 1
      apply Units.ext
      apply FiniteAdeleRing.ext (R := 𝓞 K) (K := K)
      intro v
      change (w_bad.1 v) ^ r = u_bad.1 v
      rw [mkIntegralFiniteIdele_apply, mkIntegralFiniteIdele_apply]
      exact congr_arg Units.val (hroot_bad v).choose_spec.2
    have hu_tor_M : (sF u_tor) ^ M = 1 := by
      apply pow_torsionOrder_eq_one_of_infinite_prime_roots
      intro N'
      obtain ⟨r, hr_gt, hr⟩ := Nat.exists_infinite_primes (max N' q + 1)
      have hr_N' : N' < r := lt_of_le_of_lt (le_max_left _ _) (Nat.lt_of_succ_le hr_gt)
      have hr_q : q < r := lt_of_le_of_lt (le_max_right _ _) (Nat.lt_of_succ_le hr_gt)
      refine ⟨r, hr, hr_N', ?_⟩
      have hroot_tor : ∀ v : HeightOneSpectrum (𝓞 K),
          ∃ w : (v.adicCompletion K)ˣ, Valued.v w.1 = 1 ∧ w ^ r = f_tor v := by
        intro v
        by_cases hv : v ∈ bad
        · exact ⟨1, by simp, by simp [f_tor, hv]⟩
        · have hζ_pow : (f_tor v) ^ (q ^ (hsplit_good v hv).choose) = 1 := by
            simp only [f_tor, hv, ↓reduceDIte]
            exact (hsplit_good v hv).choose_spec.choose_spec.choose_spec.2.2.1
          let qe : ℕ := q ^ (hsplit_good v hv).choose
          have hcop_rq : Nat.Coprime r qe := (hr.coprime_iff_not_dvd.mpr (by
            intro hdvd; have := Nat.le_of_dvd hq.pos hdvd; omega)).pow_right _
          let c : ℤ := Nat.gcdA r qe
          let d : ℤ := Nat.gcdB r qe
          have hbez : (r : ℤ) * c + (qe : ℤ) * d = 1 := by
            have h := Nat.gcd_eq_gcd_ab r qe
            rw [hcop_rq.gcd_eq_one, Nat.cast_one] at h
            exact h.symm
          refine ⟨(f_tor v) ^ c, ?_, ?_⟩
          · rw [Units.val_zpow_eq_zpow_val, map_zpow₀, hf_tor_val v, one_zpow]
          · rw [← zpow_natCast, ← zpow_mul]
            have h1 : (f_tor v) ^ ((qe : ℤ) * d) = 1 := by
              rw [zpow_mul, zpow_natCast, hζ_pow, one_zpow]
            calc (f_tor v) ^ (c * (r : ℤ))
                = (f_tor v) ^ (c * (r : ℤ)) * (f_tor v) ^ ((qe : ℤ) * d) := by rw [h1, mul_one]
              _ = (f_tor v) ^ (c * (r : ℤ) + (qe : ℤ) * d) := (zpow_add _ _ _).symm
              _ = (f_tor v) ^ (1 : ℤ) := by congr 1; linarith
              _ = f_tor v := zpow_one _
      let w_tor := mkIntegralFiniteIdele (fun v => (hroot_tor v).choose)
        (fun v => (hroot_tor v).choose_spec.1)
      refine ⟨sF w_tor, ?_⟩
      rw [← map_pow]
      congr 1
      apply Units.ext
      apply FiniteAdeleRing.ext (R := 𝓞 K) (K := K)
      intro v
      change (w_tor.1 v) ^ r = u_tor.1 v
      rw [mkIntegralFiniteIdele_apply, mkIntegralFiniteIdele_apply]
      exact congr_arg Units.val (hroot_tor v).choose_spec.2
    refine ⟨(sF u_root) ^ M, ?_⟩
    rw [hu_decomp, map_mul, map_mul, map_pow, mul_pow, mul_pow, hu_bad_M, hu_tor_M, one_mul,
      one_mul, ← pow_mul, ← pow_mul, mul_comm q M]
  obtain ⟨t, ht_coe, ht_mem⟩ := mem_torsion_of_infinite_prime_roots ((sF u) ^ M) hdiv
  have hsfu_pow : ∃ k : ℕ, 0 < k ∧ (sF u) ^ k = 1 := by
    have ht_fin : ∃ k : ℕ, 0 < k ∧ t ^ k = 1 := isOfFinOrder_iff_pow_eq_one.mp ht_mem
    rcases ht_fin with ⟨k, hk_pos, hk⟩
    refine ⟨M * k, Nat.mul_pos (NumberField.Units.torsionOrder_pos K) hk_pos, ?_⟩
    rw [pow_mul]
    ext
    rw [Units.val_pow_eq_pow_val, ← ht_coe, ← NumberField.Units.coe_pow, hk,
      NumberField.Units.coe_one, Units.val_one]
  rcases hsfu_pow with ⟨k, hk_pos, hk⟩
  have hval1 : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K ((sF u : Kˣ) : K) = 1 := by
    intro v
    have h0 : v.valuation K ((sF u : Kˣ) : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr (sF u).ne_zero
    have h1 : (v.valuation K ((sF u : Kˣ) : K)) ^ k = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, hk, Units.val_one, map_one]
    have h2 := congr_arg WithZero.log h1
    rw [WithZero.log_pow, WithZero.log_one, nsmul_eq_mul] at h2
    have hlog0 : WithZero.log (v.valuation K ((sF u : Kˣ) : K)) = 0 :=
      (mul_eq_zero.mp h2).resolve_left (Nat.cast_ne_zero.mpr hk_pos.ne')
    rw [← WithZero.exp_log h0, hlog0, WithZero.exp_zero]
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K
    ((sF u : Kˣ) : K) (fun v => (hval1 v).le)
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K
    (((sF u)⁻¹ : Kˣ) : K) (fun v => by
      have h1 : v.valuation K ((sF u : Kˣ) : K) * v.valuation K (((sF u)⁻¹ : Kˣ) : K) = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [hval1 v, one_mul] at h1
      exact h1.le)
  have hab : a * b = 1 := by
    apply Subtype.ext
    change (a : K) * (b : K) = 1
    rw [show (a : K) = algebraMap (𝓞 K) K a from rfl,
      show (b : K) = algebraMap (𝓞 K) K b from rfl, ha, hb]
    exact_mod_cast Units.mul_inv (sF u)
  let uK : (𝓞 K)ˣ := ⟨a, b, hab, by rw [mul_comm]; exact hab⟩
  have huK_mem : uK ∈ NumberField.Units.torsion K := by
    rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    refine ⟨k, hk_pos, ?_⟩
    apply NumberField.Units.coe_injective
    change ((uK ^ k : (𝓞 K)ˣ) : K) = ((1 : (𝓞 K)ˣ) : K)
    rw [NumberField.Units.coe_pow, NumberField.Units.coe_one]
    change (a : K) ^ k = 1
    rw [show (a : K) = algebraMap (𝓞 K) K a from rfl, ha]
    rw [← Units.val_pow_eq_pow_val, hk, Units.val_one]
  have : Fintype (NumberField.Units.torsion K) := Fintype.ofFinite _
  have huK_pow : uK ^ M = 1 := by
    have h1 : (⟨uK, huK_mem⟩ : NumberField.Units.torsion K) ^ M = 1 := by
      have hM : M = Fintype.card (NumberField.Units.torsion K) := by
        show NumberField.Units.torsionOrder K = _
        rw [NumberField.Units.torsionOrder, Nat.card_eq_fintype_card]
      rw [hM]
      exact pow_card_eq_one
    exact congr_arg Subtype.val h1
  ext
  rw [Units.val_pow_eq_pow_val, ← ha, show algebraMap (𝓞 K) K a = (uK : K) from rfl,
    ← NumberField.Units.coe_pow, huK_pow, NumberField.Units.coe_one, Units.val_one]

/-! ### Part 5: Consequences `Finite (𝓞 K)ˣ` and `NumberField.classNumber K = 1` -/

private lemma finite_units_of_adeleSplits {K : Type} [Field K] [NumberField K]
    (h : AdeleSplits K) : Finite (𝓞 K)ˣ := by
  rcases h with ⟨s, hs⟩
  let M := NumberField.Units.torsionOrder K
  have hsub : ∀ u : (𝓞 K)ˣ, u ∈ NumberField.Units.torsion K := by
    intro u
    let uK : Kˣ := Units.map (algebraMap (𝓞 K) K).toMonoidHom u
    let u_inf : (NumberField.InfiniteAdeleRing K)ˣ :=
      Units.map (algebraMap K (NumberField.InfiniteAdeleRing K)).toMonoidHom uK
    let u_fin : (FiniteAdeleRing (𝓞 K) K)ˣ := FiniteAdeleRing.unitEmbedding (𝓞 K) K uK
    have hdiag : Units.map (algebraMap K (NumberField.AdeleRing (𝓞 K) K)).toMonoidHom uK =
        mkAdeleUnit (u_inf, u_fin) := by
      ext; rfl
    have hsq : uK ^ 2 = s (mkAdeleUnit (u_inf ^ 2, 1)) * s (mkAdeleUnit (1, u_fin ^ 2)) := by
      have h1 := DFunLike.congr_fun hs (uK ^ 2)
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply] at h1
      rw [← h1, map_pow, hdiag, ← map_pow]
      have hprod : (u_inf, u_fin) ^ 2 = (u_inf ^ 2, 1) * (1, u_fin ^ 2) := by
        ext <;> simp
      rw [hprod, map_mul, map_mul]
    have hinf_M : (s (mkAdeleUnit (u_inf ^ 2, 1))) ^ M = 1 := by
      apply pow_torsionOrder_eq_one_of_infinite_prime_roots
      intro N
      obtain ⟨p, hp_gt, hp⟩ := Nat.exists_infinite_primes (N + 1)
      obtain ⟨y, hy⟩ := infiniteAdele_sq_divisible u_inf p hp.ne_zero
      refine ⟨p, hp, by omega, s (mkAdeleUnit (y, 1)), ?_⟩
      rw [← map_pow, ← map_pow]
      congr 2
      ext
      · change (y ^ p).1 = (u_inf ^ 2).1; rw [hy]
      · simp
    have hfin_val : ∀ v : HeightOneSpectrum (𝓞 K), Valued.v (u_fin.1 v) = 1 := by
      intro v
      have h1 : Valued.v (u_fin.1 v) = v.intValuation u.1 := by
        change Valued.v ((algebraMap (𝓞 K) K u.1 : K) : v.adicCompletion K) = _
        rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation',
          HeightOneSpectrum.valuation_of_algebraMap]
      rw [h1, HeightOneSpectrum.intValuation_eq_one_iff]
      intro hmem
      exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr
        (by simpa using v.asIdeal.mul_mem_right (u⁻¹).1 hmem))
    have hfin_M : (s (mkAdeleUnit (1, u_fin ^ 2))) ^ M = 1 := by
      have hsq_eq : mkAdeleUnit (1, u_fin ^ 2) = (mkAdeleUnit (1, u_fin)) ^ 2 := by
        rw [← map_pow mkAdeleUnit]
        congr 1
        apply Prod.ext <;> simp
      rw [hsq_eq, map_pow, ← pow_mul, mul_comm 2 M, pow_mul,
        integral_finite_idele_torsion s u_fin hfin_val, one_pow]
    have huK_pow : uK ^ (2 * M) = 1 := by
      rw [pow_mul, hsq, mul_pow, hinf_M, hfin_M, one_mul]
    rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    refine ⟨2 * M, Nat.mul_pos (by decide) (NumberField.Units.torsionOrder_pos K), ?_⟩
    apply NumberField.Units.coe_injective
    change ((u ^ (2 * M) : (𝓞 K)ˣ) : K) = ((1 : (𝓞 K)ˣ) : K)
    rw [NumberField.Units.coe_pow, NumberField.Units.coe_one]
    change (uK : K) ^ (2 * M) = 1
    rw [← Units.val_pow_eq_pow_val, huK_pow, Units.val_one]
  exact Finite.of_surjective (fun t : NumberField.Units.torsion K => t.1)
    (fun u => ⟨⟨u, hsub u⟩, rfl⟩)

private lemma classNumber_eq_one_of_adeleSplits {K : Type} [Field K] [NumberField K]
    (h : AdeleSplits K) : NumberField.classNumber K = 1 := by
  rw [NumberField.classNumber_eq_one_iff]
  rcases h with ⟨s, hs⟩
  let M := NumberField.Units.torsionOrder K
  have hM_pos : 0 < M := NumberField.Units.torsionOrder_pos K
  let hh := NumberField.classNumber K
  have hh_pos : 0 < hh := NumberField.classNumber_pos K
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · subst hI
    exact ⟨0, by simp⟩
  · let e : HeightOneSpectrum (𝓞 K) → ℕ :=
      fun v => (Associates.mk v.asIdeal).count (Associates.mk I).factors
    have he_fin : (Function.support e).Finite := by
      have hsupp := Ideal.hasFiniteMulSupport (R := 𝓞 K) hI
      refine hsupp.subset ?_
      intro v hv
      simp only [Function.mem_support] at hv
      simp only [Function.mem_mulSupport, HeightOneSpectrum.maxPowDividing]
      intro hpow1
      have hpow_ne : v.asIdeal ^ e v ≠ ⊤ := by
        intro htop
        have hle : v.asIdeal ^ e v ≤ v.asIdeal := Ideal.pow_le_self hv
        rw [htop] at hle
        exact v.isPrime.ne_top (top_le_iff.mp hle)
      exact hpow_ne (by simpa [Ideal.one_eq_top, e] using hpow1)
    let π : ∀ v : HeightOneSpectrum (𝓞 K), K := fun v =>
      (v.valuation_exists_uniformizer K).choose
    have hπ_val : ∀ v : HeightOneSpectrum (𝓞 K), v.valuation K (π v) = WithZero.exp (-1) :=
      fun v => (v.valuation_exists_uniformizer K).choose_spec
    let xf_raw : FiniteAdeleRing (𝓞 K) K :=
      ⟨fun v => (algebraMap K (v.adicCompletion K) (π v)) ^ (e v),
        by
          filter_upwards [he_fin.compl_mem_cofinite] with v hv
          have he0 : e v = 0 := not_not.mp hv
          rw [he0, pow_zero]
          exact one_mem _⟩
    have hxf_unit : IsUnit xf_raw := by
      rw [FiniteAdeleRing.isUnit_iff]
      refine ⟨fun v => pow_ne_zero (e v) (by
        rw [← Valuation.ne_zero_iff (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)]
        change Valued.v ((π v : K) : v.adicCompletion K) ≠ 0
        rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hπ_val v]
        exact WithZero.exp_ne_zero), ?_⟩
      filter_upwards [he_fin.compl_mem_cofinite] with v hv
      have he0 : e v = 0 := not_not.mp hv
      change Valued.v ((algebraMap K (v.adicCompletion K) (π v)) ^ (e v)) = 1
      rw [he0, pow_zero, map_one]
    let xf : (FiniteAdeleRing (𝓞 K) K)ˣ := hxf_unit.unit
    have hxf_val : ∀ v : HeightOneSpectrum (𝓞 K), Valued.v (xf.1 v) = WithZero.exp (-(e v : ℤ)) := by
      intro v
      change Valued.v (((π v : K) : v.adicCompletion K) ^ (e v)) = _
      rw [map_pow, HeightOneSpectrum.valuedAdicCompletion_eq_valuation', hπ_val v,
        ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one]
    have hI_pow_princ : (I ^ hh).IsPrincipal := by
      let I_nz : (Ideal (𝓞 K))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
      have hpow1 : (ClassGroup.mk0 I_nz) ^ hh = 1 := pow_card_eq_one
      rw [← map_pow, ClassGroup.mk0_eq_one_iff] at hpow1
      simpa [I_nz] using hpow1
    obtain ⟨β, hβ_span⟩ := hI_pow_princ
    have hβ_span' : I ^ hh = Ideal.span {β} := by
      simpa [Submodule.span_singleton_eq_span_singleton] using hβ_span
    have hβ_ne : β ≠ 0 := by
      intro h0
      have hIpow_ne : I ^ hh ≠ ⊥ := pow_ne_zero hh hI
      apply hIpow_ne
      rw [hβ_span', h0, Ideal.span_singleton_zero]
    let βK : Kˣ := Units.mk0 (algebraMap (𝓞 K) K β)
      (by simpa using (FaithfulSMul.algebraMap_injective (𝓞 K) K).ne hβ_ne)
    have hβ_val : ∀ v : HeightOneSpectrum (𝓞 K),
        v.valuation K (βK : K) = WithZero.exp (-(hh * e v : ℤ)) := by
      intro v
      change v.valuation K (algebraMap (𝓞 K) K β) = _
      rw [HeightOneSpectrum.valuation_of_algebraMap,
        HeightOneSpectrum.intValuation_if_neg v hβ_ne, ← hβ_span']
      have hI_ne : Associates.mk I ≠ 0 := Associates.mk_ne_zero.mpr hI
      have hp_irred : Irreducible (Associates.mk v.asIdeal) :=
        Associates.irreducible_mk.mpr (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible
      have hcnt : (Associates.mk v.asIdeal).count (Associates.mk (I ^ hh)).factors = hh * e v := by
        rw [Associates.mk_pow]
        exact Associates.count_pow hI_ne hp_irred hh
      rw [hcnt, Nat.cast_mul]
    let uf : (FiniteAdeleRing (𝓞 K) K)ˣ := xf ^ hh * (FiniteAdeleRing.unitEmbedding (𝓞 K) K βK)⁻¹
    have huf_val : ∀ v : HeightOneSpectrum (𝓞 K), Valued.v (uf.1 v) = 1 := by
      intro v
      change Valued.v ((xf.1 v) ^ hh * ((FiniteAdeleRing.unitEmbedding (𝓞 K) K βK)⁻¹).1 v) = 1
      rw [map_mul, map_pow]
      have hinv : Valued.v (((FiniteAdeleRing.unitEmbedding (𝓞 K) K βK)⁻¹).1 v) =
          (Valued.v ((FiniteAdeleRing.unitEmbedding (𝓞 K) K βK).1 v))⁻¹ := by
        have h1 : Valued.v (((FiniteAdeleRing.unitEmbedding (𝓞 K) K βK)⁻¹).1 v) *
            Valued.v ((FiniteAdeleRing.unitEmbedding (𝓞 K) K βK).1 v) = 1 := by
          rw [← map_mul]
          have h2 : ((FiniteAdeleRing.unitEmbedding (𝓞 K) K βK)⁻¹).1 v *
              (FiniteAdeleRing.unitEmbedding (𝓞 K) K βK).1 v = 1 := by
            have h3 : (FiniteAdeleRing.unitEmbedding (𝓞 K) K βK)⁻¹ *
                FiniteAdeleRing.unitEmbedding (𝓞 K) K βK = 1 := inv_mul_cancel _
            have h4 := congr_arg (fun z : (FiniteAdeleRing (𝓞 K) K)ˣ => z.1 v) h3
            exact h4
          rw [h2, map_one]
        exact eq_inv_of_mul_eq_one_left h1
      rw [hxf_val v, hinv]
      have hβv : Valued.v ((FiniteAdeleRing.unitEmbedding (𝓞 K) K βK).1 v) =
          WithZero.exp (-(hh * e v : ℤ)) := by
        simpa [FiniteAdeleRing.unitEmbedding_apply] using
          (HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v (βK : K)).trans (hβ_val v)
      rw [hβv, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg, mul_inv_cancel₀ WithZero.exp_ne_zero]
    let γ : Kˣ := s (mkAdeleUnit (1, xf))
    let β_inf : (NumberField.InfiniteAdeleRing K)ˣ :=
      Units.map (algebraMap K (NumberField.InfiniteAdeleRing K)).toMonoidHom βK
    have hdiagβ : Units.map (algebraMap K (NumberField.AdeleRing (𝓞 K) K)).toMonoidHom βK =
        mkAdeleUnit (β_inf, FiniteAdeleRing.unitEmbedding (𝓞 K) K βK) := by
      ext; rfl
    have hrel : (mkAdeleUnit (1, xf)) ^ (2 * hh) =
        Units.map (algebraMap K (NumberField.AdeleRing (𝓞 K) K)).toMonoidHom (βK ^ 2) *
          mkAdeleUnit ((β_inf⁻¹) ^ 2, 1) *
          mkAdeleUnit (1, uf ^ 2) := by
      rw [map_pow, hdiagβ, ← map_pow, ← map_pow, ← map_mul, ← map_mul]
      congr 1
      apply Prod.ext
      · change (1 : (NumberField.InfiniteAdeleRing K)ˣ) ^ (2 * hh) = β_inf ^ 2 * (β_inf⁻¹) ^ 2 * 1
        rw [one_pow, mul_one, ← mul_pow, mul_inv_cancel, one_pow]
      · change xf ^ (2 * hh) =
          (FiniteAdeleRing.unitEmbedding (𝓞 K) K βK) ^ 2 * 1 * uf ^ 2
        rw [mul_one, ← mul_pow, show uf = xf ^ hh * (FiniteAdeleRing.unitEmbedding (𝓞 K) K βK)⁻¹ from rfl,
          mul_left_comm, mul_inv_cancel, mul_one, ← pow_mul, mul_comm hh 2]
    have hinf_kill : (s (mkAdeleUnit ((β_inf⁻¹) ^ 2, 1))) ^ M = 1 := by
      apply pow_torsionOrder_eq_one_of_infinite_prime_roots
      intro N
      obtain ⟨p, hp_gt, hp⟩ := Nat.exists_infinite_primes (N + 1)
      obtain ⟨y, hy⟩ := infiniteAdele_sq_divisible β_inf⁻¹ p hp.ne_zero
      refine ⟨p, hp, by omega, s (mkAdeleUnit (y, 1)), ?_⟩
      rw [← map_pow, ← map_pow]
      congr 2
      ext
      · change (y ^ p).1 = ((β_inf⁻¹) ^ 2).1; rw [hy]
      · simp
    have hfin_kill : (s (mkAdeleUnit (1, uf ^ 2))) ^ M = 1 := by
      have hsq_eq : mkAdeleUnit (1, uf ^ 2) = (mkAdeleUnit (1, uf)) ^ 2 := by
        rw [← map_pow]
        congr 1
        apply Prod.ext <;> simp
      rw [hsq_eq, map_pow, ← pow_mul, mul_comm 2 M, pow_mul,
        integral_finite_idele_torsion s uf huf_val, one_pow]
    have hγ_pow : γ ^ (2 * hh * M) = βK ^ (2 * M) := by
      have h1 := congr_arg (fun z => (s z) ^ M) hrel
      simp only [map_pow, map_mul, mul_pow] at h1
      have hsβ := DFunLike.congr_fun hs βK
      simp only [MonoidHom.comp_apply, MonoidHom.id_apply] at hsβ
      rw [hsβ, hinf_kill, hfin_kill, mul_one, mul_one, ← pow_mul, ← pow_mul] at h1
      simpa [γ, mul_assoc] using h1
    have hγ_val : ∀ v : HeightOneSpectrum (𝓞 K),
        v.valuation K (γ : K) = WithZero.exp (-(e v : ℤ)) := by
      intro v
      have hγ0 : v.valuation K (γ : K) ≠ 0 := (Valuation.ne_zero_iff _).mpr γ.ne_zero
      have h1 : (v.valuation K (γ : K)) ^ (2 * hh * M) = (v.valuation K (βK : K)) ^ (2 * M) := by
        rw [← map_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, hγ_pow]
      rw [hβ_val v, ← WithZero.exp_nsmul, nsmul_eq_mul] at h1
      have h2 := congr_arg WithZero.log h1
      rw [WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul] at h2
      have hne0 : (2 * hh * M : ℤ) ≠ 0 := by positivity
      have hlog : WithZero.log (v.valuation K (γ : K)) = -(e v : ℤ) := by
        have h3 : (2 * hh * M : ℤ) * WithZero.log (v.valuation K (γ : K)) =
            (2 * hh * M : ℤ) * (-(e v : ℤ)) := by
          push_cast at h2 ⊢; linarith
        exact mul_left_cancel₀ hne0 h3
      rw [← WithZero.exp_log hγ0, hlog]
    obtain ⟨γ_int, hγ_int⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K
      (γ : K) (fun v => by
        rw [hγ_val v, ← WithZero.exp_zero, WithZero.exp_le_exp]
        omega)
    have hγ_int_ne : γ_int ≠ 0 := by
      intro h0
      apply γ.ne_zero
      rw [← hγ_int, h0, map_zero]
    refine ⟨γ_int, ?_⟩
    have hspan_ne : Ideal.span {γ_int} ≠ ⊥ := by
      rwa [ne_eq, Ideal.span_singleton_eq_bot]
    change I = Ideal.span {γ_int}
    rw [← Ideal.finprod_heightOneSpectrum_factorization hI,
      ← Ideal.finprod_heightOneSpectrum_factorization hspan_ne]
    congr 1
    funext v
    simp only [HeightOneSpectrum.maxPowDividing]
    congr 1
    have hv1 : v.intValuation γ_int = WithZero.exp (-(e v : ℤ)) := by
      rw [← HeightOneSpectrum.valuation_of_algebraMap (K := K)]
      change v.valuation K (algebraMap (𝓞 K) K γ_int) = WithZero.exp (-(e v : ℤ))
      rw [hγ_int, hγ_val v]
    rw [HeightOneSpectrum.intValuation_if_neg v hγ_int_ne] at hv1
    have hv2 := WithZero.exp_injective hv1
    exact_mod_cast (neg_inj.mp hv2).symm

end OMA.S_mo_120585

theorem OMA.solution : type_of% @OMA.S_mo_120585.main :=
  ⟨OMA.S_mo_120585.adeleSplits_rat, fun _ _ _ h =>
    ⟨OMA.S_mo_120585.finite_units_of_adeleSplits h,
      OMA.S_mo_120585.classNumber_eq_one_of_adeleSplits h⟩⟩
