import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_TaylorWiles_Primes.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FrobeniusDensity_DegOneAsymptotic.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FrobeniusDensity_BadPrimes.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/Definitions/Def_FrobeniusDensity_PrimeSums.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_idealSum_ne_top.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_tendsto_sub_one_mul_idealSum_test.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_primeSum_toReal_add_log_isBigO.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_primeSum_eq_degOneSum_add.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_degOneSum_add_log_isBigO.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_summable_degOne_term.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_degOneAsymptotic.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_ArithmeticFunction_sum_moebius_filter_dvd.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_weight_eq.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_sum_moebius_mul_pos.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_ncard_conj_gen_ne_zero_iff.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_stabilizer_eq_zpowers_arithFrobAt.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_ncard_degreeOne_primesOver_under.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_ncard_degreeOne_primesOver_eq_ncard_frobFixed.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_statement_of_degOneAsymptotic.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_FrobeniusDensity_statement.lean
-- Adapted from Fermat's Last Theorem in Lean 4.
-- Copyright 2026 Anthropic, PBC. Apache-2.0.

/-!
# Realising cyclic subgroups by arithmetic Frobenius

Use the pole of the Dedekind zeta function to estimate degree-one primes
in intermediate fields. Cosets fixed by Frobenius count these primes.
Möbius inversion on the divisors of a cyclic subgroup isolates its
generators, even after discarding any prescribed finite set of primes.
-/

section

namespace FrobeniusDensity

open NumberField Ideal

variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

abbrev ratPrimeIdeal (ℓ : ℕ) : Ideal ℤ := Ideal.span {(ℓ : ℤ)}

theorem ratPrimeIdeal_ne_bot {ℓ : ℕ} (hℓ : ℓ.Prime) : ratPrimeIdeal ℓ ≠ ⊥ := by
  rw [Ne, Ideal.span_singleton_eq_bot]
  exact_mod_cast hℓ.ne_zero

instance isMaximal_ratPrimeIdeal (ℓ : ℕ) [Fact ℓ.Prime] : (ratPrimeIdeal ℓ).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.mp Fact.out).irreducible

variable {L}

omit [IsGalois ℚ L] in

theorem finite_quotient_of_ne_bot {Q : Ideal (𝓞 L)} (hQ : Q ≠ ⊥) : Finite (𝓞 L ⧸ Q) :=
  Ring.HasFiniteQuotients.finiteQuotient hQ

omit [IsGalois ℚ L] in

theorem ne_bot_of_liesOver_ratPrimeIdeal {ℓ : ℕ} (hℓ : ℓ.Prime) {Q : Ideal (𝓞 L)}
    [Q.IsPrime] [Q.LiesOver (ratPrimeIdeal ℓ)] : Q ≠ ⊥ :=
  Ideal.ne_bot_of_liesOver_of_ne_bot (ratPrimeIdeal_ne_bot hℓ) Q

variable (L)

def RealizesCyclicAt (σ : L ≃ₐ[ℚ] L) (ℓ : ℕ) : Prop :=
  ∃ _ : ℓ.Prime, ∀ (Q : Ideal (𝓞 L)) (_ : Q.IsPrime) (_ : Q.LiesOver (ratPrimeIdeal ℓ))
    (_ : Finite (𝓞 L ⧸ Q)),
    ∃ k : ℕ, k.Coprime (orderOf σ) ∧ IsConj (σ ^ k) (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q)

def Statement : Prop :=
  ∀ (σ : L ≃ₐ[ℚ] L) (S : Finset ℕ), ∃ ℓ : ℕ, ℓ ∉ S ∧ RealizesCyclicAt L σ ℓ

end FrobeniusDensity

end

section

open scoped NNReal
open Filter Topology Asymptotics

namespace FrobeniusDensity

open NumberField Ideal

section DegOneCount

variable (K : Type*) [Field K] [NumberField K]

open scoped Classical in

noncomputable def degOneCount (ℓ : ℕ) : ℕ :=
  if ℓ.Prime then
    {𝔮 ∈ (ratPrimeIdeal ℓ).primesOver (𝓞 K) | Nat.card ((𝓞 K) ⧸ 𝔮) = ℓ}.ncard
  else 0

end DegOneCount

section AnalyticInput

variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]

def DegOneAsymptotic : Prop :=
  ∀ (H : Subgroup (L ≃ₐ[ℚ] L)) (S₀ : Finset ℕ),
    (∀ s : ℝ, 1 < s → Summable (fun ℓ : ℕ => (if ℓ ∈ S₀ then 0 else
        (degOneCount (FixedPoints.intermediateField H : IntermediateField ℚ L) ℓ : ℝ))
      * (ℓ : ℝ) ^ (-s))) ∧
    (fun s : ℝ => (∑' ℓ : ℕ, (if ℓ ∈ S₀ then 0 else
        (degOneCount (FixedPoints.intermediateField H : IntermediateField ℚ L) ℓ : ℝ))
      * (ℓ : ℝ) ^ (-s)) + Real.log (s - 1)) =O[𝓝[>] 1] (fun _ => (1 : ℝ))

end AnalyticInput

end FrobeniusDensity

end

section

namespace FrobeniusDensity

open NumberField Ideal IsDedekindDomain UniqueFactorizationMonoid

theorem card_quotient_ratPrimeIdeal (ℓ : ℕ) :
    Nat.card (ℤ ⧸ ratPrimeIdeal ℓ) = ℓ := by
  rw [ratPrimeIdeal, Nat.card_congr (Int.quotientSpanNatEquivZMod ℓ).toEquiv, Nat.card_zmod]

theorem card_quotient_under_int {L : Type*} [Field L] [NumberField L] {ℓ : ℕ}
    (Q : Ideal (𝓞 L)) [Q.LiesOver (ratPrimeIdeal ℓ)] :
    Nat.card (ℤ ⧸ Q.under ℤ) = ℓ := by
  rw [← Q.over_def (ratPrimeIdeal ℓ), card_quotient_ratPrimeIdeal]

section Ramified

variable {K : Type*} [Field K] [NumberField K]

lemma finite_setOf_dvd {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    {v : HeightOneSpectrum (𝓞 K) | v.asIdeal ∣ I}.Finite := by
  have hinj : Set.InjOn (fun v : HeightOneSpectrum (𝓞 K) => v.asIdeal)
      {v | v.asIdeal ∣ I} := fun v _ w _ h => HeightOneSpectrum.ext h
  refine Set.Finite.of_finite_image ?_ hinj
  refine (normalizedFactors I).toFinset.finite_toSet.subset ?_
  rintro J ⟨v, hv, rfl⟩
  exact Multiset.mem_toFinset.mpr <|
    (UniqueFactorizationMonoid.mem_normalizedFactors_iff hI).mpr ⟨v.prime, hv⟩

variable (L : Type*) [Field L] [NumberField L]

theorem exists_smul_ne {g : L ≃ₐ[ℚ] L} (hg : g ≠ 1) :
    ∃ x : 𝓞 L, g • x ≠ x := by
  by_contra hcon'
  have hcon : ∀ x : 𝓞 L, g • x = x := fun x => not_not.mp fun h => hcon' ⟨x, h⟩
  refine hg (AlgEquiv.ext fun z => ?_)
  obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := 𝓞 L) (K := L) z
  have hx : g (algebraMap (𝓞 L) L x) = algebraMap (𝓞 L) L x :=
    congrArg (algebraMap (𝓞 L) L) (hcon x)
  have hy' : g (algebraMap (𝓞 L) L y) = algebraMap (𝓞 L) L y :=
    congrArg (algebraMap (𝓞 L) L) (hcon y)
  rw [← hxy, map_div₀, hx, hy', AlgEquiv.one_apply]

theorem finite_setOf_inertia_ne_bot_heightOneSpectrum :
    {v : HeightOneSpectrum (𝓞 L) | v.asIdeal.inertia (L ≃ₐ[ℚ] L) ≠ ⊥}.Finite := by
  classical
  choose x hx using fun g : {g : L ≃ₐ[ℚ] L // g ≠ 1} => exists_smul_ne L g.2
  refine Set.Finite.subset (Set.Finite.biUnion
    (Set.finite_univ (α := {g : L ≃ₐ[ℚ] L // g ≠ 1}))
    (fun g _ => finite_setOf_dvd (I := Ideal.span {g.1 • x g - x g}) ?_)) ?_
  · rw [Ne, Ideal.span_singleton_eq_bot, sub_eq_zero]
    exact hx g
  · intro v hv
    simp only [Set.mem_setOf_eq] at hv
    obtain ⟨g, hgmem, hgne⟩ := (v.asIdeal.inertia (L ≃ₐ[ℚ] L)).bot_or_exists_ne_one.resolve_left hv
    simp only [Set.mem_iUnion, Set.mem_setOf_eq]
    refine ⟨⟨g, hgne⟩, Set.mem_univ _, ?_⟩
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact hgmem (x ⟨g, hgne⟩)

noncomputable def badPrimes : Finset ℕ :=
  insert 0 (insert 1 (((finite_setOf_inertia_ne_bot_heightOneSpectrum L).image
    (fun v => Nat.card (ℤ ⧸ v.asIdeal.under ℤ))).toFinset))

theorem inertia_eq_bot_of_notMem_badPrimes {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hℓbad : ℓ ∉ badPrimes L) (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (ratPrimeIdeal ℓ)] :
    Q.inertia (L ≃ₐ[ℚ] L) = ⊥ := by
  by_contra hcon
  apply hℓbad
  have hQbot : Q ≠ ⊥ := ne_bot_of_liesOver_ratPrimeIdeal hℓ
  refine Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr ?_)))
  rw [Set.Finite.mem_toFinset]
  exact ⟨⟨Q, inferInstance, hQbot⟩, hcon, card_quotient_under_int (ℓ := ℓ) Q⟩

end Ramified

section DegOneCount

variable (K : Type*) [Field K] [NumberField K]

omit [NumberField K] in
theorem degOneCount_of_not_prime {ℓ : ℕ} (hℓ : ¬ ℓ.Prime) : degOneCount K ℓ = 0 := by
  rw [degOneCount, if_neg hℓ]

omit [NumberField K] in
theorem degOneCount_of_prime {ℓ : ℕ} (hℓ : ℓ.Prime) :
    degOneCount K ℓ
      = {𝔮 ∈ (ratPrimeIdeal ℓ).primesOver (𝓞 K) | Nat.card ((𝓞 K) ⧸ 𝔮) = ℓ}.ncard := by
  rw [degOneCount, if_pos hℓ]

end DegOneCount

section Frob

variable {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]

theorem isConj_arithFrobAt_of_liesOver {ℓ : ℕ} (hℓ : ℓ.Prime) (Q₁ Q₂ : Ideal (𝓞 L))
    [Q₁.IsPrime] [Q₂.IsPrime] [Q₁.LiesOver (ratPrimeIdeal ℓ)] [Q₂.LiesOver (ratPrimeIdeal ℓ)] :
    letI : Finite (𝓞 L ⧸ Q₁) := finite_quotient_of_ne_bot (ne_bot_of_liesOver_ratPrimeIdeal hℓ)
    letI : Finite (𝓞 L ⧸ Q₂) := finite_quotient_of_ne_bot (ne_bot_of_liesOver_ratPrimeIdeal hℓ)
    IsConj (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q₁) (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q₂) := by
  letI : Finite (𝓞 L ⧸ Q₁) := finite_quotient_of_ne_bot (ne_bot_of_liesOver_ratPrimeIdeal hℓ)
  letI : Finite (𝓞 L ⧸ Q₂) := finite_quotient_of_ne_bot (ne_bot_of_liesOver_ratPrimeIdeal hℓ)
  exact isConj_arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q₁ Q₂
    ((Q₁.over_def (ratPrimeIdeal ℓ)).symm.trans (Q₂.over_def (ratPrimeIdeal ℓ)))

variable (L)

theorem realizesCyclicAt_of_exists (σ : L ≃ₐ[ℚ] L) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (Q₀ : Ideal (𝓞 L)) [Q₀.IsPrime] [Q₀.LiesOver (ratPrimeIdeal ℓ)]
    (h : ∀ _ : Finite (𝓞 L ⧸ Q₀),
      ∃ k : ℕ, k.Coprime (orderOf σ) ∧ IsConj (σ ^ k) (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q₀)) :
    RealizesCyclicAt L σ ℓ := by
  refine ⟨hℓ, fun Q hQp hQl hQf => ?_⟩
  haveI : Finite (𝓞 L ⧸ Q₀) := finite_quotient_of_ne_bot (ne_bot_of_liesOver_ratPrimeIdeal hℓ)
  obtain ⟨k, hk, hconj⟩ := h ‹_›
  exact ⟨k, hk, hconj.trans (isConj_arithFrobAt_of_liesOver hℓ Q₀ Q)⟩

end Frob

end FrobeniusDensity

end

section

open Ideal NumberField Filter Topology Asymptotics IsDedekindDomain
  UniqueFactorizationMonoid
open scoped ENNReal NNReal

namespace FrobeniusDensity

variable (K : Type*) [Field K] [NumberField K]

noncomputable def normRpow (s : ℝ) (I : Ideal (𝓞 K)) : ℝ≥0∞ :=
  (Ideal.absNorm I : ℝ≥0∞) ^ (-s)

noncomputable def idealSum (s : ℝ) : ℝ≥0∞ :=
  ∑' I : {I : Ideal (𝓞 K) // I ≠ ⊥}, normRpow K s I.1

noncomputable def primeSum (s : ℝ) : ℝ≥0∞ :=
  ∑' v : HeightOneSpectrum (𝓞 K), normRpow K s v.asIdeal

noncomputable def primeSqSum (s : ℝ) : ℝ≥0∞ :=
  ∑' v : HeightOneSpectrum (𝓞 K), normRpow K s v.asIdeal ^ 2

variable {K}

def IsFactoredBy (T : Finset (HeightOneSpectrum (𝓞 K))) (I : Ideal (𝓞 K)) : Prop :=
  I ≠ ⊥ ∧ ∀ v : HeightOneSpectrum (𝓞 K), v.asIdeal ∣ I → v ∈ T

variable (K) in

noncomputable def factoredSum (T : Finset (HeightOneSpectrum (𝓞 K))) (s : ℝ) : ℝ≥0∞ :=
  ∑' I : {I : Ideal (𝓞 K) // IsFactoredBy T I}, normRpow K s I.1

lemma one_le_absNorm {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : 1 ≤ Ideal.absNorm I :=
  Nat.one_le_iff_ne_zero.mpr (fun h => hI (Ideal.absNorm_eq_zero_iff.mp h))

variable (K) in

noncomputable def primeFactors (I : Ideal (𝓞 K)) : Finset (HeightOneSpectrum (𝓞 K)) :=
  if hI : I = ⊥ then ∅ else (finite_setOf_dvd hI).toFinset

variable (K)

theorem exists_prime_liesOver (v : HeightOneSpectrum (𝓞 K)) :
    ∃ ℓ : ℕ, ℓ.Prime ∧ v.asIdeal.LiesOver (ratPrimeIdeal ℓ) := by
  have hJp : (v.asIdeal.under ℤ).IsPrime := Ideal.IsPrime.under ℤ v.asIdeal
  have hmem : (Ideal.absNorm v.asIdeal : ℤ) ∈ v.asIdeal.under ℤ := by
    rw [Ideal.under_def, Ideal.mem_comap, algebraMap_int_eq, map_natCast]
    exact Ideal.absNorm_mem v.asIdeal
  have hJne : v.asIdeal.under ℤ ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot, Int.natCast_eq_zero] at hmem
    exact Nat.one_le_iff_ne_zero.mp (one_le_absNorm v.ne_bot) hmem
  refine ⟨(Submodule.IsPrincipal.generator (v.asIdeal.under ℤ)).natAbs,
    Int.prime_iff_natAbs_prime.mp
      (Submodule.IsPrincipal.prime_generator_of_isPrime _ hJne), ⟨?_⟩⟩
  rw [ratPrimeIdeal, Int.span_natAbs, Ideal.span_singleton_generator]

variable {K}

noncomputable def ratBelow (v : HeightOneSpectrum (𝓞 K)) : ℕ :=
  (exists_prime_liesOver K v).choose

theorem ratBelow_prime (v : HeightOneSpectrum (𝓞 K)) : (ratBelow v).Prime :=
  (exists_prime_liesOver K v).choose_spec.1

instance liesOver_ratBelow (v : HeightOneSpectrum (𝓞 K)) :
    v.asIdeal.LiesOver (ratPrimeIdeal (ratBelow v)) :=
  (exists_prime_liesOver K v).choose_spec.2

variable (K)

noncomputable def degOneSum (S₀ : Finset ℕ) (s : ℝ) : ℝ≥0∞ :=
  ∑' ℓ : ℕ, (if ℓ ∈ S₀ then 0 else (degOneCount K ℓ : ℝ≥0∞)) * (ℓ : ℝ≥0∞) ^ (-s)

noncomputable def cutSum (S₀ : Finset ℕ) (s : ℝ) : ℝ≥0∞ :=
  ∑' ℓ : ℕ, (if ℓ ∈ S₀ then (degOneCount K ℓ : ℝ≥0∞) else 0) * (ℓ : ℝ≥0∞) ^ (-s)

noncomputable def tailSum (s : ℝ) : ℝ≥0∞ :=
  ∑' v : HeightOneSpectrum (𝓞 K),
    if (Ideal.absNorm v.asIdeal).Prime then 0 else normRpow K s v.asIdeal

noncomputable def tailConst : ℝ≥0∞ :=
  ∑' ℓ : ℕ, if ℓ.Prime then ((ℓ : ℝ≥0∞) ^ 2)⁻¹ else 0

noncomputable def idealCount (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}

noncomputable def zetaTerm (s : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else idealCount K n * (n : ℝ) ^ (-s)

end FrobeniusDensity

end

section

open Ideal NumberField Filter Topology Asymptotics IsDedekindDomain
open scoped ENNReal

namespace FrobeniusDensity
open FrobeniusDensity

variable (K : Type*) [Field K] [NumberField K]

lemma zetaTerm_nonneg (s : ℝ) (n : ℕ) : 0 ≤ zetaTerm K s n := by
  unfold zetaTerm
  split
  · exact le_refl 0
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private lemma tendsto_sum_idealCount_div :
    Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) / n) atTop
      (𝓝 (dedekindZeta_residue K)) := by
  simp only [idealCount]
  refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n ↦ ?_
  simp only [Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
  congr
  rw [← add_left_inj 1, ← card_norm_le_eq_card_norm_le_add_one,
    show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
    show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by
      simp [Ideal.absNorm_eq_zero_iff],
    Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
    ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ Ideal.finite_setOf_absNorm_eq k)]
  simp [Set.coe_eq_subtype]

private lemma isBigO_sum_of_tendsto_div :
    (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ))
      =O[atTop] (fun n => (n : ℝ) ^ (1:ℝ)) := by
  simp only [Real.rpow_one]
  rw [isBigO_iff]

  have hbdd : BddAbove (Set.range (fun n : ℕ =>
      (∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) / n)) :=
    (tendsto_sum_idealCount_div K).bddAbove_range
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨max C 0, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.norm_of_nonneg hn'.le,
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)]
  calc ∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)
      = ((∑ k ∈ Finset.Icc 1 n, (idealCount K k : ℝ)) / n) * n := by field_simp
    _ ≤ C * n := mul_le_mul_of_nonneg_right (hC ⟨n, rfl⟩) hn'.le
    _ ≤ max C 0 * n := mul_le_mul_of_nonneg_right (le_max_left _ _) hn'.le

private lemma LSeriesSummable_idealCount {s : ℝ} (hs : 1 < s) :
    LSeriesSummable (fun n => (idealCount K n : ℂ)) s := by
  refine LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := fun n => (idealCount K n : ℝ))
    ?_ (fun n => Nat.cast_nonneg _) zero_le_one (by simpa using hs)
  exact isBigO_sum_of_tendsto_div K

private lemma term_eq_ofReal_zetaTerm (s : ℝ) (n : ℕ) :
    LSeries.term (fun n => (idealCount K n : ℂ)) s n = (zetaTerm K s n : ℂ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [zetaTerm, LSeries.term_zero]
  · rw [LSeries.term_of_ne_zero hn, zetaTerm, if_neg hn]
    have hpos : (0:ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_cpow hpos.le,
      Complex.ofReal_neg, Complex.ofReal_natCast, Complex.cpow_neg, div_eq_mul_inv]

private lemma summable_zetaTerm {s : ℝ} (hs : 1 < s) : Summable (zetaTerm K s) := by
  have h : Summable fun n => ((zetaTerm K s n : ℝ) : ℂ) := by
    refine (LSeriesSummable_idealCount K hs).congr fun n => ?_
    exact term_eq_ofReal_zetaTerm K s n
  exact Complex.summable_ofReal.mp h

private def NormFiber (n : ℕ) : Type _ :=
  {I : {I : Ideal (𝓞 K) // I ≠ ⊥} // Ideal.absNorm I.1 = n}

private noncomputable def normFiberEquiv :
    (Σ n : ℕ, NormFiber K n) ≃ {I : Ideal (𝓞 K) // I ≠ ⊥} where
  toFun p := p.2.1
  invFun I := ⟨Ideal.absNorm I.1, I, rfl⟩
  left_inv p := by rcases p with ⟨n, I, rfl⟩; rfl
  right_inv I := rfl

private lemma tsum_normFiber (s : ℝ) (n : ℕ) :
    ∑' I : NormFiber K n, normRpow K s I.1.1 = ENNReal.ofReal (zetaTerm K s n) := by
  have hconst : ∀ I : NormFiber K n, normRpow K s I.1.1 = (n : ℝ≥0∞) ^ (-s) := fun I => by
    rw [normRpow, I.2]
  rw [tsum_congr hconst, ENNReal.tsum_const]
  rcases eq_or_ne n 0 with rfl | hn
  · have : IsEmpty (NormFiber K 0) := ⟨fun I => I.1.2 (Ideal.absNorm_eq_zero_iff.mp I.2)⟩
    simp [zetaTerm, ENat.card_eq_coe_natCard]
  · have hpos : (0:ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hequiv : NormFiber K n ≃ {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      { toFun := fun I => ⟨I.1.1, I.2⟩
        invFun := fun I => ⟨⟨I.1, fun h => hn (by rw [← I.2, h, Ideal.absNorm_bot])⟩, I.2⟩
        left_inv := fun I => rfl
        right_inv := fun I => rfl }
    have hfin : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = n} :=
      (Ideal.finite_setOf_absNorm_eq n).to_subtype
    have hfin' : Finite (NormFiber K n) := Finite.of_equiv _ hequiv.symm
    rw [zetaTerm, if_neg hn, ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_pos hpos, ENat.card_eq_coe_natCard, Nat.card_congr hequiv]
    simp only [ENNReal.ofReal_natCast, idealCount]
    norm_cast

private lemma tsum_equiv' {α β : Type*} (e : α ≃ β) (f : β → ℝ≥0∞) :
    ∑' a, f (e a) = ∑' b, f b := by
  refine le_antisymm (ENNReal.tsum_comp_le_tsum_of_injective e.injective f) ?_
  simpa using ENNReal.tsum_comp_le_tsum_of_injective e.symm.injective fun a => f (e a)

private lemma idealSum_eq_tsum_zetaTerm (s : ℝ) :
    idealSum K s = ∑' n : ℕ, ENNReal.ofReal (zetaTerm K s n) := by
  rw [idealSum, ← tsum_equiv' (normFiberEquiv K) (fun I => normRpow K s I.1),
    ENNReal.tsum_sigma']
  exact tsum_congr fun n => tsum_normFiber K s n

end FrobeniusDensity

private theorem FrobeniusDensity.idealSum_ne_top (K : Type*) [Field K] [NumberField K] {s : ℝ} (hs : 1 < s) :
    FrobeniusDensity.idealSum K s ≠ ⊤ := by
  rw [FrobeniusDensity.idealSum_eq_tsum_zetaTerm,
    ← ENNReal.ofReal_tsum_of_nonneg (FrobeniusDensity.zetaTerm_nonneg K s)
      (FrobeniusDensity.summable_zetaTerm K hs)]
  exact ENNReal.ofReal_ne_top

end

section

open Ideal NumberField Filter Topology Asymptotics IsDedekindDomain
open scoped ENNReal

namespace FrobeniusDensity
open FrobeniusDensity

variable (K : Type*) [Field K] [NumberField K]

private lemma dedekindZeta_eq_ofReal_tsum (s : ℝ) :
    dedekindZeta K s = ((∑' n, zetaTerm K s n : ℝ) : ℂ) := by
  rw [dedekindZeta, LSeries, Complex.ofReal_tsum]
  exact tsum_congr fun n => term_eq_ofReal_zetaTerm K s n

private lemma idealSum_toReal_eq {s : ℝ} (hs : 1 < s) :
    (idealSum K s).toReal = ∑' n, zetaTerm K s n := by
  rw [idealSum_eq_tsum_zetaTerm,
    ← ENNReal.ofReal_tsum_of_nonneg (zetaTerm_nonneg K s) (summable_zetaTerm K hs),
    ENNReal.toReal_ofReal]
  exact tsum_nonneg (zetaTerm_nonneg K s)

end FrobeniusDensity

open FrobeniusDensity

private theorem FrobeniusDensity.tendsto_sub_one_mul_idealSum_test (K : Type*) [Field K] [NumberField K] :
    Filter.Tendsto (fun s : ℝ => (s - 1) * (FrobeniusDensity.idealSum K s).toReal)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (dedekindZeta_residue K)) := by
  rw [← Filter.tendsto_ofReal_iff]
  refine (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Set.mem_Ioi] at hs
  rw [idealSum_toReal_eq K hs, dedekindZeta_eq_ofReal_tsum]
  push_cast
  ring

end

section

open Ideal NumberField Filter Topology Asymptotics IsDedekindDomain UniqueFactorizationMonoid

open scoped ENNReal NNReal

namespace FrobeniusDensity
open FrobeniusDensity

variable {K : Type*} [Field K] [NumberField K]

private lemma tsum_equiv {α β : Type*} (e : α ≃ β) (f : β → ℝ≥0∞) :
    ∑' a, f (e a) = ∑' b, f b := by
  refine le_antisymm (ENNReal.tsum_comp_le_tsum_of_injective e.injective f) ?_
  simpa using ENNReal.tsum_comp_le_tsum_of_injective e.symm.injective fun a => f (e a)

section normRpow

variable {s : ℝ}

lemma two_le_absNorm (v : HeightOneSpectrum (𝓞 K)) : 2 ≤ Ideal.absNorm v.asIdeal := by
  rw [Nat.two_le_iff]
  exact ⟨fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h),
    fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)⟩

lemma product_one_le_cast_absNorm {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    (1 : ℝ≥0∞) ≤ (Ideal.absNorm I : ℝ≥0∞) := by
  exact_mod_cast one_le_absNorm hI

lemma normRpow_le_one {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hs : 0 ≤ s) : normRpow K s I ≤ 1 := by
  rcases hs.eq_or_lt with rfl | hs
  · simp [normRpow]
  · exact ENNReal.rpow_le_one_of_one_le_of_neg (product_one_le_cast_absNorm hI) (neg_neg_iff_pos.mpr hs)

lemma normRpow_ne_top {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) (hs : 0 ≤ s) : normRpow K s I ≠ ∞ :=
  ((normRpow_le_one hI hs).trans_lt ENNReal.one_lt_top).ne

lemma one_lt_cast_absNorm (v : HeightOneSpectrum (𝓞 K)) :
    (1 : ℝ≥0∞) < (Ideal.absNorm v.asIdeal : ℝ≥0∞) := by
  exact_mod_cast Nat.lt_of_lt_of_le Nat.one_lt_two (two_le_absNorm v)

lemma normRpow_lt_one (v : HeightOneSpectrum (𝓞 K)) (hs : 0 < s) :
    normRpow K s v.asIdeal < 1 :=
  ENNReal.rpow_lt_one_of_one_lt_of_neg (one_lt_cast_absNorm v) (neg_neg_iff_pos.mpr hs)

lemma normRpow_top : normRpow K s (⊤ : Ideal (𝓞 K)) = 1 := by
  simp [normRpow]

lemma normRpow_mul {I J : Ideal (𝓞 K)} :
    normRpow K s (I * J) = normRpow K s I * normRpow K s J := by
  unfold normRpow
  rw [map_mul, Nat.cast_mul, ENNReal.mul_rpow_of_ne_top (by simp) (by simp)]

lemma normRpow_pow {I : Ideal (𝓞 K)} (e : ℕ) :
    normRpow K s (I ^ e) = normRpow K s I ^ e := by
  induction e with
  | zero => simpa using normRpow_top
  | succ n ih => rw [pow_succ, pow_succ, normRpow_mul, ih]

end normRpow

section Factors
lemma mem_primeFactors {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) {v : HeightOneSpectrum (𝓞 K)} :
    v ∈ primeFactors K I ↔ v.asIdeal ∣ I := by
  simp [primeFactors, hI]

lemma isFactoredBy_primeFactors {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    IsFactoredBy (primeFactors K I) I :=
  ⟨hI, fun _ hv => (mem_primeFactors hI).mpr hv⟩

namespace IsFactoredBy
omit [NumberField K] in
private lemma _root_.FrobeniusDensity.IsFactoredBy.mono {T T' : Finset (HeightOneSpectrum (𝓞 K))} (hTT' : T ⊆ T')
    {I : Ideal (𝓞 K)} (hI : IsFactoredBy T I) : IsFactoredBy T' I :=
  ⟨hI.1, fun v hv => hTT' (hI.2 v hv)⟩

end IsFactoredBy
omit [NumberField K] in
lemma isFactoredBy_top (T : Finset (HeightOneSpectrum (𝓞 K))) :
    IsFactoredBy T (⊤ : Ideal (𝓞 K)) := by
  refine ⟨by simp, fun v hv => absurd ?_ v.isPrime.ne_top⟩
  exact top_le_iff.mp (Ideal.le_of_dvd hv)

lemma eq_top_of_isFactoredBy_empty {I : Ideal (𝓞 K)}
    (hI : IsFactoredBy (∅ : Finset (HeightOneSpectrum (𝓞 K))) I) : I = ⊤ := by
  by_contra hne
  obtain ⟨P, hP⟩ := UniqueFactorizationMonoid.exists_mem_normalizedFactors hI.1
    fun h => hne (Ideal.isUnit_iff.mp h)
  obtain ⟨hP1, hP2⟩ := (UniqueFactorizationMonoid.mem_normalizedFactors_iff hI.1).mp hP
  exact absurd (hI.2 ⟨P, Ideal.isPrime_of_prime hP1, hP1.ne_zero⟩ hP2) (Finset.notMem_empty _)

end Factors

section EulerProduct

variable {s : ℝ}

noncomputable def consFactored (v : HeightOneSpectrum (𝓞 K))
    {T : Finset (HeightOneSpectrum (𝓞 K))} (hv : v ∉ T)
    (p : ℕ × {I : Ideal (𝓞 K) // IsFactoredBy T I}) :
    {I : Ideal (𝓞 K) // IsFactoredBy (T.cons v hv) I} := by
  refine ⟨v.asIdeal ^ p.1 * p.2.1, mul_ne_zero (pow_ne_zero _ v.ne_bot) p.2.2.1, fun w hw => ?_⟩
  rcases (Prime.dvd_mul w.prime).mp hw with hw | hw
  · have h1 : w.asIdeal ∣ v.asIdeal := w.prime.dvd_of_dvd_pow hw
    have h2 : w = v := HeightOneSpectrum.ext <|
      associated_iff_eq.mp ((Prime.dvd_prime_iff_associated w.prime v.prime).mp h1)
    simp [h2]
  · exact Finset.mem_cons_of_mem (p.2.2.2 w hw)

lemma consFactored_injective (v : HeightOneSpectrum (𝓞 K))
    {T : Finset (HeightOneSpectrum (𝓞 K))} (hv : v ∉ T) :
    Function.Injective (consFactored v hv) := by
  classical
  have hcount : ∀ (e : ℕ) (J : {I : Ideal (𝓞 K) // IsFactoredBy T I}),
      Multiset.count v.asIdeal (normalizedFactors (v.asIdeal ^ e * J.1)) = e := by
    intro e J
    rw [normalizedFactors_mul (pow_ne_zero _ v.ne_bot) J.2.1, normalizedFactors_pow,
      normalizedFactors_irreducible v.prime.irreducible, Multiset.count_add,
      Multiset.count_nsmul, normalize_eq, Multiset.count_singleton_self, mul_one,
      Multiset.count_eq_zero_of_notMem, add_zero]
    intro hmem
    exact hv (J.2.2 v ((UniqueFactorizationMonoid.mem_normalizedFactors_iff J.2.1).mp hmem).2)
  rintro ⟨e, J⟩ ⟨e', J'⟩ h
  have h' : v.asIdeal ^ e * J.1 = v.asIdeal ^ e' * J'.1 := congrArg Subtype.val h
  have he : e = e' := by rw [← hcount e J, ← hcount e' J', h']
  subst he
  exact Prod.ext rfl (Subtype.ext (mul_left_cancel₀ (pow_ne_zero _ v.ne_bot) h'))

lemma consFactored_surjective (v : HeightOneSpectrum (𝓞 K))
    {T : Finset (HeightOneSpectrum (𝓞 K))} (hv : v ∉ T) :
    Function.Surjective (consFactored v hv) := by
  rintro ⟨I, hI0, hIfac⟩
  have hfin : FiniteMultiplicity v.asIdeal I := .of_prime_left v.prime hI0
  obtain ⟨J, hJ, hvJ⟩ := hfin.exists_eq_pow_mul_and_not_dvd
  have hJ0 : J ≠ ⊥ := by
    rintro rfl
    exact hI0 (by simpa using hJ)
  refine ⟨⟨multiplicity v.asIdeal I, J, hJ0, fun w hw => ?_⟩, Subtype.ext hJ.symm⟩
  have hwI : w.asIdeal ∣ I := hw.trans ((dvd_mul_left J _).trans (dvd_of_eq hJ.symm))
  rcases Finset.mem_cons.mp (hIfac w hwI) with rfl | hmem
  · exact absurd hw hvJ
  · exact hmem

noncomputable def consFactoredEquiv (v : HeightOneSpectrum (𝓞 K))
    {T : Finset (HeightOneSpectrum (𝓞 K))} (hv : v ∉ T) :
    ℕ × {I : Ideal (𝓞 K) // IsFactoredBy T I} ≃
      {I : Ideal (𝓞 K) // IsFactoredBy (T.cons v hv) I} :=
  Equiv.ofBijective _ ⟨consFactored_injective v hv, consFactored_surjective v hv⟩

lemma factoredSum_empty (s : ℝ) :
    factoredSum K (∅ : Finset (HeightOneSpectrum (𝓞 K))) s = 1 := by
  have huniq : ∀ I : {I : Ideal (𝓞 K) // IsFactoredBy ∅ I},
      I = ⟨⊤, isFactoredBy_top ∅⟩ := fun I => Subtype.ext (eq_top_of_isFactoredBy_empty I.2)
  rw [factoredSum, tsum_eq_single (⟨⊤, isFactoredBy_top ∅⟩ : {I : Ideal (𝓞 K) // IsFactoredBy ∅ I})
    (fun b hb => absurd (huniq b) hb)]
  exact normRpow_top

lemma factoredSum_cons (v : HeightOneSpectrum (𝓞 K))
    {T : Finset (HeightOneSpectrum (𝓞 K))} (hv : v ∉ T) (s : ℝ) :
    factoredSum K (T.cons v hv) s =
      (1 - normRpow K s v.asIdeal)⁻¹ * factoredSum K T s := by
  have h1 : factoredSum K (T.cons v hv) s =
      ∑' p : ℕ × {I : Ideal (𝓞 K) // IsFactoredBy T I},
        normRpow K s ((consFactoredEquiv v hv p).1) :=
    (tsum_equiv (consFactoredEquiv v hv) fun I => normRpow K s I.1).symm
  have h2 : ∀ p : ℕ × {I : Ideal (𝓞 K) // IsFactoredBy T I},
      normRpow K s ((consFactoredEquiv v hv p).1) =
        normRpow K s v.asIdeal ^ p.1 * normRpow K s p.2.1 := by
    intro p
    show normRpow K s (v.asIdeal ^ p.1 * p.2.1) = _
    rw [normRpow_mul, normRpow_pow]
  calc factoredSum K (T.cons v hv) s
      = ∑' p : ℕ × {I : Ideal (𝓞 K) // IsFactoredBy T I},
          normRpow K s v.asIdeal ^ p.1 * normRpow K s p.2.1 := by rw [h1]; exact tsum_congr h2
    _ = ∑' (e : ℕ) (J : {I : Ideal (𝓞 K) // IsFactoredBy T I}),
          normRpow K s v.asIdeal ^ e * normRpow K s J.1 :=
        ENNReal.tsum_prod
          (f := fun e (J : {I : Ideal (𝓞 K) // IsFactoredBy T I}) =>
            normRpow K s v.asIdeal ^ e * normRpow K s J.1)
    _ = ∑' e : ℕ, normRpow K s v.asIdeal ^ e * factoredSum K T s := by
          simp_rw [ENNReal.tsum_mul_left]; rfl
    _ = (∑' e : ℕ, normRpow K s v.asIdeal ^ e) * factoredSum K T s := ENNReal.tsum_mul_right
    _ = (1 - normRpow K s v.asIdeal)⁻¹ * factoredSum K T s := by rw [ENNReal.tsum_geometric]

lemma factoredSum_eq_prod (T : Finset (HeightOneSpectrum (𝓞 K))) (s : ℝ) :
    factoredSum K T s = ∏ v ∈ T, (1 - normRpow K s v.asIdeal)⁻¹ := by
  induction T using Finset.cons_induction_on with
  | empty => simpa using factoredSum_empty s
  | cons v T hv ih => rw [factoredSum_cons v hv, ih, Finset.prod_cons]

lemma factoredSum_le_idealSum (T : Finset (HeightOneSpectrum (𝓞 K))) (s : ℝ) :
    factoredSum K T s ≤ idealSum K s := by
  have hinj : Function.Injective
      (fun I : {I : Ideal (𝓞 K) // IsFactoredBy T I} =>
        (⟨I.1, I.2.1⟩ : {I : Ideal (𝓞 K) // I ≠ ⊥})) := by
    rintro ⟨I, hI⟩ ⟨J, hJ⟩ h
    simp only [Subtype.mk.injEq] at h ⊢
    exact h
  exact ENNReal.tsum_comp_le_tsum_of_injective hinj fun I => normRpow K s I.1

lemma idealSum_eq_iSup_factoredSum (s : ℝ) :
    idealSum K s = ⨆ T : Finset (HeightOneSpectrum (𝓞 K)), factoredSum K T s := by
  classical
  refine le_antisymm ?_ (iSup_le fun T => factoredSum_le_idealSum T s)
  rw [idealSum, ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun F => ?_
  set T : Finset (HeightOneSpectrum (𝓞 K)) := F.biUnion fun I => primeFactors K I.1 with hT
  have hmem : ∀ I ∈ F, IsFactoredBy T I.1 := fun I hI =>
    (isFactoredBy_primeFactors I.2).mono (Finset.subset_biUnion_of_mem _ hI)
  have hinj : Function.Injective
      (fun I : F => (⟨I.1.1, hmem I.1 I.2⟩ : {I : Ideal (𝓞 K) // IsFactoredBy T I})) := by
    rintro ⟨⟨I, hI0⟩, hIF⟩ ⟨⟨J, hJ0⟩, hJF⟩ h
    simp only [Subtype.mk.injEq] at h ⊢
    exact h
  calc ∑ I ∈ F, normRpow K s I.1
      = ∑ I ∈ F.attach, normRpow K s I.1.1 := (Finset.sum_attach F _).symm
    _ = ∑' I : F, normRpow K s I.1.1 := by rw [tsum_fintype, Finset.univ_eq_attach]
    _ ≤ ∑' I : {I : Ideal (𝓞 K) // IsFactoredBy T I}, normRpow K s I.1 :=
        ENNReal.tsum_comp_le_tsum_of_injective hinj fun I => normRpow K s I.1
    _ = factoredSum K T s := rfl
    _ ≤ ⨆ T : Finset (HeightOneSpectrum (𝓞 K)), factoredSum K T s :=
        le_iSup (fun T => factoredSum K T s) T

end EulerProduct

section Comparisons

lemma product_primeSum_le_idealSum (s : ℝ) : primeSum K s ≤ idealSum K s := by
  have hinj : Function.Injective
      (fun v : HeightOneSpectrum (𝓞 K) => (⟨v.asIdeal, v.ne_bot⟩ : {I : Ideal (𝓞 K) // I ≠ ⊥})) :=
    fun v w h => HeightOneSpectrum.ext (by simpa using congrArg Subtype.val h)
  exact ENNReal.tsum_comp_le_tsum_of_injective hinj fun I => normRpow K s I.1

lemma primeSqSum_le_idealSum_two {s : ℝ} (hs : 1 ≤ s) : primeSqSum K s ≤ idealSum K 2 := by
  refine le_trans (ENNReal.tsum_le_tsum fun v => ?_) (product_primeSum_le_idealSum (K := K) 2)
  have h1 : normRpow K s v.asIdeal ^ (2 : ℕ) = (Ideal.absNorm v.asIdeal : ℝ≥0∞) ^ (-s * 2) := by
    rw [normRpow, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
    norm_num
  rw [h1, normRpow]
  refine ENNReal.rpow_le_rpow_of_exponent_le (product_one_le_cast_absNorm v.ne_bot) ?_
  nlinarith

lemma one_le_idealSum (s : ℝ) : 1 ≤ idealSum K s := by
  have h : normRpow K s (⊤ : Ideal (𝓞 K)) ≤ idealSum K s :=
    ENNReal.le_tsum (⟨⊤, by simp⟩ : {I : Ideal (𝓞 K) // I ≠ ⊥})
  rwa [normRpow_top] at h

lemma one_le_factoredSum (T : Finset (HeightOneSpectrum (𝓞 K))) (s : ℝ) :
    1 ≤ factoredSum K T s := by
  have h : normRpow K s (⊤ : Ideal (𝓞 K)) ≤ factoredSum K T s :=
    ENNReal.le_tsum (⟨⊤, isFactoredBy_top T⟩ : {I : Ideal (𝓞 K) // IsFactoredBy T I})
  rwa [normRpow_top] at h

lemma factoredSum_toReal_pos {T : Finset (HeightOneSpectrum (𝓞 K))} {s : ℝ}
    (hfin : idealSum K s ≠ ∞) : 0 < (factoredSum K T s).toReal := by
  refine ENNReal.toReal_pos_iff.mpr ⟨lt_of_lt_of_le zero_lt_one (one_le_factoredSum T s), ?_⟩
  exact lt_top_iff_ne_top.mpr fun h => hfin (eq_top_iff.mpr (h ▸ factoredSum_le_idealSum T s))

lemma product_primeSum_ne_top {s : ℝ} (hfin : idealSum K s ≠ ∞) : primeSum K s ≠ ∞ :=
  fun h => hfin (eq_top_iff.mpr (h ▸ product_primeSum_le_idealSum s))

lemma idealSum_toReal_pos {s : ℝ} (hfin : idealSum K s ≠ ∞) : 0 < (idealSum K s).toReal :=
  ENNReal.toReal_pos_iff.mpr
    ⟨lt_of_lt_of_le zero_lt_one (one_le_idealSum s), lt_top_iff_ne_top.mpr hfin⟩

end Comparisons

section LogIneq

lemma le_neg_log_one_sub {x : ℝ} (hx1 : x < 1) : x ≤ -Real.log (1 - x) := by
  have h := Real.log_le_sub_one_of_pos (x := 1 - x) (by linarith)
  linarith

lemma neg_log_one_sub_le {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ x + 2 * x ^ 2 := by
  have h1 : (1 - x)⁻¹ ≤ 1 + x + 2 * x ^ 2 := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  have h2 : (1 + x + 2 * x ^ 2 : ℝ) ≤ Real.exp (x + 2 * x ^ 2) := by
    have := Real.add_one_le_exp (x + 2 * x ^ 2)
    linarith
  have h3 : Real.log (1 - x)⁻¹ ≤ x + 2 * x ^ 2 := by
    calc Real.log (1 - x)⁻¹ ≤ Real.log (Real.exp (x + 2 * x ^ 2)) :=
          Real.log_le_log (inv_pos.mpr (by linarith)) (h1.trans h2)
      _ = x + 2 * x ^ 2 := Real.log_exp _
  rwa [Real.log_inv] at h3

end LogIneq

section LogSandwich

variable {s : ℝ}

lemma normRpow_toReal_nonneg (v : HeightOneSpectrum (𝓞 K)) :
    0 ≤ (normRpow K s v.asIdeal).toReal := ENNReal.toReal_nonneg

lemma normRpow_toReal_le_half (v : HeightOneSpectrum (𝓞 K)) (hs : 1 ≤ s) :
    (normRpow K s v.asIdeal).toReal ≤ 1 / 2 := by
  have h1 : normRpow K s v.asIdeal ≤ (Ideal.absNorm v.asIdeal : ℝ≥0∞) ^ (-1 : ℝ) :=
    ENNReal.rpow_le_rpow_of_exponent_le (product_one_le_cast_absNorm v.ne_bot) (by linarith)
  have h2 : (Ideal.absNorm v.asIdeal : ℝ≥0∞) ^ (-1 : ℝ) ≤ (2 : ℝ≥0∞) ^ (-1 : ℝ) := by
    rw [ENNReal.rpow_neg_one, ENNReal.rpow_neg_one]
    exact ENNReal.inv_le_inv' (by exact_mod_cast two_le_absNorm v)
  have h3 : ((2 : ℝ≥0∞) ^ (-1 : ℝ)).toReal = 1 / 2 := by
    rw [ENNReal.rpow_neg_one]
    simp
  calc (normRpow K s v.asIdeal).toReal
      ≤ ((2 : ℝ≥0∞) ^ (-1 : ℝ)).toReal := by
        refine (ENNReal.toReal_le_toReal ?_ (by simp [ENNReal.rpow_neg_one])).mpr (h1.trans h2)
        exact normRpow_ne_top v.ne_bot (by linarith)
    _ = 1 / 2 := h3

lemma normRpow_toReal_lt_one (v : HeightOneSpectrum (𝓞 K)) (hs : 1 ≤ s) :
    (normRpow K s v.asIdeal).toReal < 1 :=
  lt_of_le_of_lt (normRpow_toReal_le_half v hs) (by norm_num)

lemma toReal_eulerFactor (v : HeightOneSpectrum (𝓞 K)) (hs : 1 ≤ s) :
    ((1 - normRpow K s v.asIdeal)⁻¹).toReal =
      (1 - (normRpow K s v.asIdeal).toReal)⁻¹ := by
  rw [ENNReal.toReal_inv,
    ENNReal.toReal_sub_of_le (normRpow_lt_one v (by linarith)).le (by simp), ENNReal.toReal_one]

lemma log_factoredSum_toReal (T : Finset (HeightOneSpectrum (𝓞 K))) (hs : 1 ≤ s) :
    Real.log ((factoredSum K T s).toReal) =
      ∑ v ∈ T, -Real.log (1 - (normRpow K s v.asIdeal).toReal) := by
  rw [factoredSum_eq_prod, ENNReal.toReal_prod, Real.log_prod]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [toReal_eulerFactor v hs, Real.log_inv]
  · intro v _
    rw [toReal_eulerFactor v hs]
    exact (inv_pos.mpr (by linarith [normRpow_toReal_lt_one v hs])).ne'

lemma sum_normRpow_toReal_le (T : Finset (HeightOneSpectrum (𝓞 K))) (hs : 1 ≤ s)
    (hfin : primeSum K s ≠ ∞) :
    ∑ v ∈ T, (normRpow K s v.asIdeal).toReal ≤ (primeSum K s).toReal := by
  have hne : ∀ v ∈ T, normRpow K s v.asIdeal ≠ ∞ := fun v _ =>
    normRpow_ne_top v.ne_bot (by linarith)
  rw [← ENNReal.toReal_sum hne]
  exact (ENNReal.toReal_le_toReal
    (ENNReal.sum_lt_top.mpr fun v hv => (hne v hv).lt_top).ne hfin).mpr (ENNReal.sum_le_tsum T)

lemma sum_normRpow_sq_toReal_le (T : Finset (HeightOneSpectrum (𝓞 K))) (hs : 1 ≤ s)
    (hfin2 : idealSum K 2 ≠ ∞) :
    ∑ v ∈ T, (normRpow K s v.asIdeal).toReal ^ 2 ≤ (idealSum K 2).toReal := by
  have hne : ∀ v : HeightOneSpectrum (𝓞 K), normRpow K s v.asIdeal ^ (2:ℕ) ≠ ∞ := fun v =>
    ENNReal.pow_ne_top (normRpow_ne_top v.ne_bot (by linarith))
  have hsq : primeSqSum K s ≠ ∞ :=
    fun h => hfin2 (eq_top_iff.mpr (h ▸ primeSqSum_le_idealSum_two hs))
  calc ∑ v ∈ T, (normRpow K s v.asIdeal).toReal ^ 2
      = ∑ v ∈ T, (normRpow K s v.asIdeal ^ (2:ℕ)).toReal := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [ENNReal.toReal_pow]
    _ = (∑ v ∈ T, normRpow K s v.asIdeal ^ (2:ℕ)).toReal :=
        (ENNReal.toReal_sum (fun v _ => hne v)).symm
    _ ≤ (primeSqSum K s).toReal :=
        (ENNReal.toReal_le_toReal
          (ENNReal.sum_lt_top.mpr fun v _ => (hne v).lt_top).ne hsq).mpr
          (ENNReal.sum_le_tsum T)
    _ ≤ (idealSum K 2).toReal :=
        (ENNReal.toReal_le_toReal hsq hfin2).mpr (primeSqSum_le_idealSum_two hs)

theorem primeSum_toReal_le_log_idealSum (hs : 1 ≤ s) (hfin : idealSum K s ≠ ∞) :
    (primeSum K s).toReal ≤ Real.log ((idealSum K s).toReal) := by

  rw [primeSum, ENNReal.tsum_toReal_eq
    (fun v => normRpow_ne_top v.ne_bot (by linarith))]
  refine Real.tsum_le_of_sum_le (fun v => ENNReal.toReal_nonneg) fun T => ?_
  calc ∑ v ∈ T, (normRpow K s v.asIdeal).toReal
      ≤ ∑ v ∈ T, -Real.log (1 - (normRpow K s v.asIdeal).toReal) :=
        Finset.sum_le_sum fun v _ => le_neg_log_one_sub (normRpow_toReal_lt_one v hs)
    _ = Real.log ((factoredSum K T s).toReal) := (log_factoredSum_toReal T hs).symm
    _ ≤ Real.log ((idealSum K s).toReal) := by
        refine Real.log_le_log (factoredSum_toReal_pos hfin)
          ((ENNReal.toReal_le_toReal ?_ hfin).mpr (factoredSum_le_idealSum T s))
        exact fun h => hfin (eq_top_iff.mpr (h ▸ factoredSum_le_idealSum T s))

theorem log_idealSum_le_primeSum_toReal (hs : 1 ≤ s) (hfin : idealSum K s ≠ ∞)
    (hfin2 : idealSum K 2 ≠ ∞) :
    Real.log ((idealSum K s).toReal) ≤
      (primeSum K s).toReal + 2 * (idealSum K 2).toReal := by
  set C : ℝ := (primeSum K s).toReal + 2 * (idealSum K 2).toReal with hC

  have key : ∀ T : Finset (HeightOneSpectrum (𝓞 K)), Real.log ((factoredSum K T s).toReal) ≤ C := by
    intro T
    calc Real.log ((factoredSum K T s).toReal)
        = ∑ v ∈ T, -Real.log (1 - (normRpow K s v.asIdeal).toReal) := log_factoredSum_toReal T hs
      _ ≤ ∑ v ∈ T, ((normRpow K s v.asIdeal).toReal + 2 * (normRpow K s v.asIdeal).toReal ^ 2) :=
          Finset.sum_le_sum fun v _ => neg_log_one_sub_le (normRpow_toReal_nonneg v)
            (normRpow_toReal_le_half v hs)
      _ = (∑ v ∈ T, (normRpow K s v.asIdeal).toReal) +
            2 * ∑ v ∈ T, (normRpow K s v.asIdeal).toReal ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ C := by
          rw [hC]
          have h1 := sum_normRpow_toReal_le T hs (product_primeSum_ne_top hfin)
          have h2 := sum_normRpow_sq_toReal_le T hs hfin2
          linarith

  have hCnonneg : 0 ≤ C := by
    have : (0:ℝ) ≤ (primeSum K s).toReal := ENNReal.toReal_nonneg
    have : (0:ℝ) ≤ (idealSum K 2).toReal := ENNReal.toReal_nonneg
    linarith
  rw [Real.log_le_iff_le_exp (idealSum_toReal_pos hfin)]
  rw [← ENNReal.toReal_ofReal (Real.exp_nonneg C)]
  refine (ENNReal.toReal_le_toReal hfin (by simp)).mpr ?_
  rw [idealSum_eq_iSup_factoredSum]
  refine iSup_le fun T => ?_
  have hTfin : factoredSum K T s ≠ ∞ :=
    fun h => hfin (eq_top_iff.mpr (h ▸ factoredSum_le_idealSum T s))
  rw [← ENNReal.ofReal_toReal hTfin]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Real.exp_log (x := (factoredSum K T s).toReal) (factoredSum_toReal_pos hfin)]
  exact Real.exp_le_exp.mpr (key T)

end LogSandwich

variable (K)

private lemma log_idealSum_add_log_isBigO :
    (fun s : ℝ => Real.log ((idealSum K s).toReal) + Real.log (s - 1)) =O[𝓝[>] 1]
      (fun _ => (1:ℝ)) := by
  have h1 : Tendsto (fun s : ℝ => Real.log ((s - 1) * (idealSum K s).toReal)) (𝓝[>] 1)
      (𝓝 (Real.log (dedekindZeta_residue K))) :=
    (tendsto_sub_one_mul_idealSum_test K).log (dedekindZeta_residue_ne_zero K)
  refine (h1.isBigO_one ℝ).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Set.mem_Ioi] at hs
  rw [Real.log_mul (by linarith) (idealSum_toReal_pos (idealSum_ne_top K hs)).ne']
  ring

private lemma primeSum_sub_log_idealSum_isBigO :
    (fun s : ℝ => (primeSum K s).toReal - Real.log ((idealSum K s).toReal)) =O[𝓝[>] 1]
      (fun _ => (1:ℝ)) := by
  rw [isBigO_one_iff]
  refine isBoundedUnder_of_eventually_le (a := 2 * (idealSum K 2).toReal) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Set.mem_Ioi] at hs
  have hfin := idealSum_ne_top K hs
  have hfin2 := idealSum_ne_top K (by norm_num : (1:ℝ) < 2)
  have hub := primeSum_toReal_le_log_idealSum hs.le hfin
  have hlb := log_idealSum_le_primeSum_toReal hs.le hfin hfin2
  have hC2 : (0:ℝ) ≤ 2 * (idealSum K 2).toReal := by positivity
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

end FrobeniusDensity

open FrobeniusDensity

private theorem FrobeniusDensity.primeSum_toReal_add_log_isBigO (K : Type*) [Field K] [NumberField K] :
    (fun s : ℝ => (FrobeniusDensity.primeSum K s).toReal + Real.log (s - 1))
      =O[nhdsWithin 1 (Set.Ioi 1)] (fun _ => (1:ℝ)) := by
  have h := (primeSum_sub_log_idealSum_isBigO K).add (log_idealSum_add_log_isBigO K)
  refine h.congr' (Eventually.of_forall fun s => by ring) EventuallyEq.rfl

end

section

open Ideal NumberField IsDedekindDomain
open scoped ENNReal

namespace FrobeniusDensity
open FrobeniusDensity

variable (K : Type*) [Field K] [NumberField K]

private def PrimeNormFiber (ℓ : ℕ) : Type _ :=
  {v : HeightOneSpectrum (𝓞 K) // Ideal.absNorm v.asIdeal = ℓ}

private noncomputable def primeNormFiberEquiv :
    (Σ ℓ : ℕ, PrimeNormFiber K ℓ) ≃ HeightOneSpectrum (𝓞 K) where
  toFun p := p.2.1
  invFun v := ⟨Ideal.absNorm v.asIdeal, v, rfl⟩
  left_inv p := by rcases p with ⟨ℓ, v, rfl⟩; rfl
  right_inv v := rfl

private scoped instance (ℓ : ℕ) : Finite (PrimeNormFiber K ℓ) := by
  have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I = ℓ} :=
    (Ideal.finite_setOf_absNorm_eq ℓ).to_subtype
  exact Finite.of_injective
    (fun v => (⟨v.1.asIdeal, v.2⟩ : {I : Ideal (𝓞 K) // Ideal.absNorm I = ℓ}))
    fun v w h => Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val h))

private theorem liesOver_of_absNorm_eq {v : HeightOneSpectrum (𝓞 K)} {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hv : Ideal.absNorm v.asIdeal = ℓ) : v.asIdeal.LiesOver (ratPrimeIdeal ℓ) := by
  refine ⟨?_⟩
  have := Ideal.span_singleton_absNorm (I := v.asIdeal) (by rw [hv]; exact hℓ)
  rw [hv] at this
  exact this

private theorem natCard_primeNormFiber {ℓ : ℕ} (hℓ : ℓ.Prime) :
    Nat.card (PrimeNormFiber K ℓ) = degOneCount K ℓ := by
  rw [degOneCount_of_prime K hℓ, ← Nat.card_coe_set_eq]
  have hcard : ∀ I : Ideal (𝓞 K), Nat.card ((𝓞 K) ⧸ I) = Ideal.absNorm I := fun I =>
    (Submodule.cardQuot_apply _).symm.trans (Ideal.absNorm_apply I).symm
  refine Nat.card_congr ⟨fun v => ⟨v.1.asIdeal, ?_⟩, fun 𝔮 => ⟨⟨𝔮.1, 𝔮.2.1.1, ?_⟩, ?_⟩, ?_, ?_⟩
  · exact ⟨⟨v.1.isPrime, liesOver_of_absNorm_eq K hℓ v.2⟩, (hcard _).trans v.2⟩
  · haveI := 𝔮.2.1.1
    haveI := 𝔮.2.1.2
    exact ne_bot_of_liesOver_ratPrimeIdeal hℓ
  · exact (hcard 𝔮.1).symm.trans 𝔮.2.2
  · intro v; rfl
  · intro 𝔮; rfl

private lemma tsum_reindex {α β : Type*} (e : α ≃ β) (f : β → ℝ≥0∞) :
    ∑' a, f (e a) = ∑' b, f b := by
  refine le_antisymm (ENNReal.tsum_comp_le_tsum_of_injective e.injective f) ?_
  simpa using ENNReal.tsum_comp_le_tsum_of_injective e.symm.injective fun a => f (e a)

private theorem tsum_degOne_eq (s : ℝ) :
    (∑' v : HeightOneSpectrum (𝓞 K),
        if (Ideal.absNorm v.asIdeal).Prime then normRpow K s v.asIdeal else 0)
      = ∑' ℓ : ℕ, (degOneCount K ℓ : ℝ≥0∞) * (ℓ : ℝ≥0∞) ^ (-s) := by
  rw [← tsum_reindex (primeNormFiberEquiv K)
    (fun v => if (Ideal.absNorm v.asIdeal).Prime then normRpow K s v.asIdeal else 0),
    ENNReal.tsum_sigma']
  refine tsum_congr fun ℓ => ?_
  have hfib : ∀ v : PrimeNormFiber K ℓ,
      (if (Ideal.absNorm (primeNormFiberEquiv K ⟨ℓ, v⟩).asIdeal).Prime
        then normRpow K s (primeNormFiberEquiv K ⟨ℓ, v⟩).asIdeal else 0)
      = (if ℓ.Prime then (ℓ : ℝ≥0∞) ^ (-s) else 0) := by
    intro v
    have hv : Ideal.absNorm (primeNormFiberEquiv K ⟨ℓ, v⟩).asIdeal = ℓ := v.2
    rw [normRpow, hv]
  rw [tsum_congr hfib, ENNReal.tsum_const, ENat.card_eq_coe_natCard]
  by_cases hℓ : ℓ.Prime
  · rw [if_pos hℓ, natCard_primeNormFiber K hℓ]
    norm_cast
  · rw [if_neg hℓ, mul_zero, degOneCount_of_not_prime K hℓ, Nat.cast_zero, zero_mul]

end FrobeniusDensity

open FrobeniusDensity

private theorem FrobeniusDensity.primeSum_eq_degOneSum_add (K : Type*) [Field K] [NumberField K] (S₀ : Finset ℕ) (s : ℝ) :
    FrobeniusDensity.primeSum K s =
      FrobeniusDensity.degOneSum K S₀ s + FrobeniusDensity.cutSum K S₀ s +
      FrobeniusDensity.tailSum K s := by
  have hsplit : primeSum K s
      = (∑' v : HeightOneSpectrum (𝓞 K),
          if (Ideal.absNorm v.asIdeal).Prime then normRpow K s v.asIdeal else 0)
        + tailSum K s := by
    rw [primeSum, tailSum, ← ENNReal.tsum_add]
    refine tsum_congr fun v => ?_
    by_cases hv : (Ideal.absNorm v.asIdeal).Prime
    · rw [if_pos hv, if_pos hv, add_zero]
    · rw [if_neg hv, if_neg hv, zero_add]
  rw [hsplit, tsum_degOne_eq, degOneSum, cutSum, ← ENNReal.tsum_add]
  congr 1
  refine tsum_congr fun ℓ => ?_
  by_cases hℓ : ℓ ∈ S₀
  · rw [if_pos hℓ, if_pos hℓ, zero_mul, zero_add]
  · rw [if_neg hℓ, if_neg hℓ, zero_mul, add_zero]

end

section

open Ideal NumberField Filter Topology Asymptotics IsDedekindDomain
open scoped ENNReal

namespace FrobeniusDensity
open FrobeniusDensity

variable (K : Type*) [Field K] [NumberField K]
variable {K}

lemma one_le_cast_absNorm {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    (1 : ℝ≥0∞) ≤ Ideal.absNorm I := by exact_mod_cast one_le_absNorm hI

variable (K)

private lemma primeSum_le_idealSum (s : ℝ) : primeSum K s ≤ idealSum K s := by
  have hinj : Function.Injective
      (fun v : HeightOneSpectrum (𝓞 K) =>
        (⟨v.asIdeal, v.ne_bot⟩ : {I : Ideal (𝓞 K) // I ≠ ⊥})) :=
    fun v w h => HeightOneSpectrum.ext (by simpa using congrArg Subtype.val h)
  exact ENNReal.tsum_comp_le_tsum_of_injective hinj fun I => normRpow K s I.1

private lemma primeSum_ne_top {s : ℝ} (hs : 1 < s) : primeSum K s ≠ ⊤ :=
  ((primeSum_le_idealSum K s).trans_lt (idealSum_ne_top K hs).lt_top).ne

private lemma degOneSum_ne_top (S₀ : Finset ℕ) {s : ℝ} (hs : 1 < s) :
    degOneSum K S₀ s ≠ ⊤ := by
  have h1 : degOneSum K S₀ s ≤ primeSum K s := by
    rw [primeSum_eq_degOneSum_add K S₀ s, add_assoc]
    exact self_le_add_right _ _
  exact (h1.trans_lt (primeSum_ne_top K hs).lt_top).ne

private lemma cutSum_ne_top (S₀ : Finset ℕ) {s : ℝ} (hs : 1 < s) : cutSum K S₀ s ≠ ⊤ := by
  have h1 : cutSum K S₀ s ≤ primeSum K s := by
    rw [primeSum_eq_degOneSum_add K S₀ s]
    exact le_add_self.trans (self_le_add_right _ _)
  exact (h1.trans_lt (primeSum_ne_top K hs).lt_top).ne

private lemma tailSum_ne_top {s : ℝ} (hs : 1 < s) : tailSum K s ≠ ⊤ := by
  have h1 : tailSum K s ≤ primeSum K s := by
    rw [primeSum_eq_degOneSum_add K ∅ s]
    exact le_add_self
  exact (h1.trans_lt (primeSum_ne_top K hs).lt_top).ne

private theorem tailConst_ne_top : tailConst ≠ ⊤ := by
  have hsummable : Summable (fun ℓ : ℕ => if ℓ.Prime then (((ℓ : ℝ) ^ 2)⁻¹) else 0) := by
    refine Summable.of_nonneg_of_le (fun ℓ => ?_) (fun ℓ => ?_)
      (Real.summable_nat_pow_inv.mpr one_lt_two)
    · split <;> positivity
    · split
      · exact le_rfl
      · positivity
  have hpt : ∀ ℓ : ℕ, (if ℓ.Prime then ((ℓ : ℝ≥0∞) ^ 2)⁻¹ else 0)
      = ENNReal.ofReal (if ℓ.Prime then (((ℓ : ℝ) ^ 2)⁻¹) else 0) := by
    intro ℓ
    by_cases hℓ : ℓ.Prime
    · have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ.pos
      rw [if_pos hℓ, if_pos hℓ, ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_pow hℓ0.le, ENNReal.ofReal_natCast]
    · rw [if_neg hℓ, if_neg hℓ, ENNReal.ofReal_zero]
  rw [tailConst, tsum_congr hpt,
    ← ENNReal.ofReal_tsum_of_nonneg (fun ℓ => by split <;> positivity) hsummable]
  exact ENNReal.ofReal_ne_top

private theorem absNorm_eq_pow_inertiaDeg_ratBelow (v : HeightOneSpectrum (𝓞 K)) :
    Ideal.absNorm v.asIdeal
      = ratBelow v ^ ((ratPrimeIdeal (ratBelow v)).inertiaDeg' v.asIdeal) :=
  Ideal.absNorm_eq_pow_inertiaDeg' v.asIdeal (ratBelow_prime v)

private theorem sq_ratBelow_le_absNorm (v : HeightOneSpectrum (𝓞 K))
    (hv : ¬ (Ideal.absNorm v.asIdeal).Prime) :
    ratBelow v ^ 2 ≤ Ideal.absNorm v.asIdeal := by
  have : Fact (ratBelow v).Prime := ⟨ratBelow_prime v⟩
  have h1 : 0 < (ratPrimeIdeal (ratBelow v)).inertiaDeg' v.asIdeal :=
    Ideal.inertiaDeg'_pos (ratPrimeIdeal (ratBelow v)) v.asIdeal
  have h2 : (ratPrimeIdeal (ratBelow v)).inertiaDeg' v.asIdeal ≠ 1 := by
    intro h
    rw [absNorm_eq_pow_inertiaDeg_ratBelow K v, h, pow_one] at hv
    exact hv (ratBelow_prime v)
  calc ratBelow v ^ 2
      ≤ ratBelow v ^ ((ratPrimeIdeal (ratBelow v)).inertiaDeg' v.asIdeal) :=
        Nat.pow_le_pow_right (ratBelow_prime v).pos (by omega)
    _ = Ideal.absNorm v.asIdeal := (absNorm_eq_pow_inertiaDeg_ratBelow K v).symm

private def RatBelowFiber (ℓ : ℕ) : Type _ :=
  {v : HeightOneSpectrum (𝓞 K) // ratBelow v = ℓ}

private theorem liesOver_of_ratBelow_eq {v : HeightOneSpectrum (𝓞 K)} {ℓ : ℕ}
    (h : ratBelow v = ℓ) : v.asIdeal.LiesOver (ratPrimeIdeal ℓ) :=
  h ▸ liesOver_ratBelow v

private noncomputable def ratBelowFiberEquiv :
    (Σ ℓ : ℕ, RatBelowFiber K ℓ) ≃ HeightOneSpectrum (𝓞 K) where
  toFun p := p.2.1
  invFun v := ⟨ratBelow v, v, rfl⟩
  left_inv p := by rcases p with ⟨ℓ, v, rfl⟩; rfl
  right_inv v := rfl

private theorem isEmpty_ratBelowFiber {ℓ : ℕ} (hℓ : ¬ ℓ.Prime) :
    IsEmpty (RatBelowFiber K ℓ) :=
  ⟨fun v => hℓ (v.2 ▸ ratBelow_prime v.1)⟩

private scoped instance (ℓ : ℕ) : Finite (RatBelowFiber K ℓ) := by
  by_cases hℓ : ℓ.Prime
  · have : Fact ℓ.Prime := ⟨hℓ⟩
    have hinj : Function.Injective (fun (v : RatBelowFiber K ℓ) =>
        (⟨v.1.asIdeal, v.1.isPrime, liesOver_of_ratBelow_eq K v.2⟩ :
          ((ratPrimeIdeal ℓ).primesOver (𝓞 K) : Set (Ideal (𝓞 K))))) :=
      fun v w h => Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val h))
    have hfin : Finite ((ratPrimeIdeal ℓ).primesOver (𝓞 K) : Set (Ideal (𝓞 K))) := by
      rw [← IsDedekindDomain.coe_primesOverFinset (ratPrimeIdeal_ne_bot hℓ) (𝓞 K)]
      exact (IsDedekindDomain.primesOverFinset (ratPrimeIdeal ℓ) (𝓞 K)).finite_toSet.to_subtype
    exact Finite.of_injective _ hinj
  · have := isEmpty_ratBelowFiber K hℓ
    infer_instance

private theorem natCard_ratBelowFiber_le {ℓ : ℕ} (hℓ : ℓ.Prime) :
    Nat.card (RatBelowFiber K ℓ) ≤ Module.finrank ℚ K := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hinj : Function.Injective (fun (v : RatBelowFiber K ℓ) =>
      (⟨v.1.asIdeal, v.1.isPrime, liesOver_of_ratBelow_eq K v.2⟩ :
        ((ratPrimeIdeal ℓ).primesOver (𝓞 K) : Set (Ideal (𝓞 K))))) :=
    fun v w h => Subtype.ext (HeightOneSpectrum.ext (congrArg Subtype.val h))
  refine le_trans (Nat.card_le_card_of_injective _ hinj) ?_
  rw [Nat.card_coe_set_eq, ← IsDedekindDomain.coe_primesOverFinset
    (ratPrimeIdeal_ne_bot hℓ) (𝓞 K), Set.ncard_coe_finset]
  exact Ideal.card_primesOverFinset_le_finrank (S := 𝓞 K) (K := ℚ) (L := K)
    (p := ratPrimeIdeal ℓ) (ratPrimeIdeal_ne_bot hℓ)

private lemma tsum_reindex' {α β : Type*} (e : α ≃ β) (f : β → ℝ≥0∞) :
    ∑' a, f (e a) = ∑' b, f b := by
  refine le_antisymm (ENNReal.tsum_comp_le_tsum_of_injective e.injective f) ?_
  simpa using ENNReal.tsum_comp_le_tsum_of_injective e.symm.injective fun a => f (e a)

private theorem tailSum_le {s : ℝ} (hs : 1 ≤ s) :
    tailSum K s ≤ (Module.finrank ℚ K : ℝ≥0∞) * tailConst := by
  have hpt : ∀ v : HeightOneSpectrum (𝓞 K),
      (if (Ideal.absNorm v.asIdeal).Prime then 0 else normRpow K s v.asIdeal)
        ≤ ((ratBelow v : ℝ≥0∞) ^ 2)⁻¹ := by
    intro v
    by_cases hv : (Ideal.absNorm v.asIdeal).Prime
    · rw [if_pos hv]; exact zero_le
    · rw [if_neg hv]
      calc normRpow K s v.asIdeal
          ≤ normRpow K 1 v.asIdeal :=
            ENNReal.rpow_le_rpow_of_exponent_le (one_le_cast_absNorm v.ne_bot)
              (neg_le_neg hs)
        _ = ((Ideal.absNorm v.asIdeal : ℝ≥0∞))⁻¹ := ENNReal.rpow_neg_one _
        _ ≤ ((ratBelow v : ℝ≥0∞) ^ 2)⁻¹ := by
            refine ENNReal.inv_le_inv' ?_
            calc ((ratBelow v : ℝ≥0∞) ^ 2)
                = ((ratBelow v ^ 2 : ℕ) : ℝ≥0∞) := by push_cast; ring
              _ ≤ (Ideal.absNorm v.asIdeal : ℝ≥0∞) :=
                  Nat.cast_le.mpr (sq_ratBelow_le_absNorm K v hv)
  refine le_trans (ENNReal.tsum_le_tsum hpt) ?_
  rw [← tsum_reindex' (ratBelowFiberEquiv K) (fun v => ((ratBelow v : ℝ≥0∞) ^ 2)⁻¹),
    ENNReal.tsum_sigma']
  have hfib : ∀ ℓ : ℕ, ∀ v : RatBelowFiber K ℓ,
      ((ratBelow (ratBelowFiberEquiv K ⟨ℓ, v⟩) : ℝ≥0∞) ^ 2)⁻¹ = ((ℓ : ℝ≥0∞) ^ 2)⁻¹ := by
    intro ℓ v
    have : ratBelow (ratBelowFiberEquiv K ⟨ℓ, v⟩) = ℓ := v.2
    rw [this]
  calc ∑' (ℓ : ℕ) (v : RatBelowFiber K ℓ),
        ((ratBelow (ratBelowFiberEquiv K ⟨ℓ, v⟩) : ℝ≥0∞) ^ 2)⁻¹
      = ∑' ℓ : ℕ, (Nat.card (RatBelowFiber K ℓ) : ℝ≥0∞) * ((ℓ : ℝ≥0∞) ^ 2)⁻¹ := by
        refine tsum_congr fun ℓ => ?_
        rw [tsum_congr (hfib ℓ), ENNReal.tsum_const, ENat.card_eq_coe_natCard]
        norm_cast
    _ ≤ ∑' ℓ : ℕ, (Module.finrank ℚ K : ℝ≥0∞) *
          (if ℓ.Prime then ((ℓ : ℝ≥0∞) ^ 2)⁻¹ else 0) := by
        refine ENNReal.tsum_le_tsum fun ℓ => ?_
        by_cases hℓ : ℓ.Prime
        · rw [if_pos hℓ]
          gcongr
          exact Nat.cast_le.mpr (natCard_ratBelowFiber_le K hℓ)
        · have : Nat.card (RatBelowFiber K ℓ) = 0 :=
            @Nat.card_of_isEmpty _ (isEmpty_ratBelowFiber K hℓ)
          rw [if_neg hℓ, mul_zero, this, Nat.cast_zero, zero_mul]
    _ = (Module.finrank ℚ K : ℝ≥0∞) * tailConst := by
        rw [tailConst, ENNReal.tsum_mul_left]

omit [NumberField K] in
private theorem cutSum_le (S₀ : Finset ℕ) {s : ℝ} (hs : 0 < s) :
    cutSum K S₀ s ≤ ∑ ℓ ∈ S₀, (degOneCount K ℓ : ℝ≥0∞) := by
  have hterm : ∀ ℓ : ℕ, (if ℓ ∈ S₀ then (degOneCount K ℓ : ℝ≥0∞) else 0) * (ℓ : ℝ≥0∞) ^ (-s)
      ≤ (if ℓ ∈ S₀ then (degOneCount K ℓ : ℝ≥0∞) else 0) := by
    intro ℓ
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · rw [degOneCount_of_not_prime K Nat.not_prime_zero]
      simp
    · calc (if ℓ ∈ S₀ then (degOneCount K ℓ : ℝ≥0∞) else 0) * (ℓ : ℝ≥0∞) ^ (-s)
          ≤ (if ℓ ∈ S₀ then (degOneCount K ℓ : ℝ≥0∞) else 0) * 1 := by
            gcongr
            exact ENNReal.rpow_le_one_of_one_le_of_neg (by exact_mod_cast hℓ)
              (neg_neg_iff_pos.mpr hs)
        _ = _ := mul_one _
  calc cutSum K S₀ s
      ≤ ∑' ℓ : ℕ, (if ℓ ∈ S₀ then (degOneCount K ℓ : ℝ≥0∞) else 0) :=
        ENNReal.tsum_le_tsum hterm
    _ = ∑ ℓ ∈ S₀, (if ℓ ∈ S₀ then (degOneCount K ℓ : ℝ≥0∞) else 0) :=
        tsum_eq_sum fun _ hℓ => if_neg hℓ
    _ = ∑ ℓ ∈ S₀, (degOneCount K ℓ : ℝ≥0∞) :=
        Finset.sum_congr rfl fun _ hℓ => if_pos hℓ

omit [NumberField K] in
private theorem sum_degOneCount_ne_top (S₀ : Finset ℕ) :
    (∑ ℓ ∈ S₀, (degOneCount K ℓ : ℝ≥0∞)) ≠ ⊤ :=
  (ENNReal.sum_lt_top.mpr fun _ _ => ENNReal.natCast_lt_top _).ne

omit [NumberField K] in
private theorem toReal_term (S₀ : Finset ℕ) (s : ℝ) (ℓ : ℕ) :
    ((if ℓ ∈ S₀ then 0 else (degOneCount K ℓ : ℝ≥0∞)) * (ℓ : ℝ≥0∞) ^ (-s)).toReal
      = (if ℓ ∈ S₀ then 0 else (degOneCount K ℓ : ℝ)) * (ℓ : ℝ) ^ (-s) := by
  rw [ENNReal.toReal_mul, apply_ite ENNReal.toReal, ENNReal.toReal_zero,
    ENNReal.toReal_natCast, ← ENNReal.toReal_rpow, ENNReal.toReal_natCast]

omit [NumberField K] in
private theorem term_ne_top (S₀ : Finset ℕ) {s : ℝ} (hs : 0 < s) (ℓ : ℕ) :
    (if ℓ ∈ S₀ then 0 else (degOneCount K ℓ : ℝ≥0∞)) * (ℓ : ℝ≥0∞) ^ (-s) ≠ ⊤ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · rw [degOneCount_of_not_prime K Nat.not_prime_zero]
    simp
  · refine ENNReal.mul_ne_top (by split <;> simp) ?_
    exact ((ENNReal.rpow_le_one_of_one_le_of_neg (by exact_mod_cast hℓ)
      (neg_neg_iff_pos.mpr hs)).trans_lt ENNReal.one_lt_top).ne

omit [NumberField K] in
private theorem degOneSum_toReal_eq (S₀ : Finset ℕ) {s : ℝ} (hs : 0 < s) :
    (degOneSum K S₀ s).toReal
      = ∑' ℓ : ℕ, (if ℓ ∈ S₀ then 0 else (degOneCount K ℓ : ℝ)) * (ℓ : ℝ) ^ (-s) := by
  rw [degOneSum, ENNReal.tsum_toReal_eq (term_ne_top K S₀ hs)]
  exact tsum_congr (toReal_term K S₀ s)

private theorem tailSum_toReal_isBigO :
    (fun s : ℝ => (tailSum K s).toReal) =O[𝓝[>] 1] (fun _ => (1 : ℝ)) := by
  rw [isBigO_one_iff]
  refine isBoundedUnder_of_eventually_le
    (a := ((Module.finrank ℚ K : ℝ≥0∞) * tailConst).toReal) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Set.mem_Ioi] at hs
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) tailConst_ne_top) (tailSum_le K hs.le)

omit [NumberField K] in
private theorem cutSum_toReal_isBigO (S₀ : Finset ℕ) :
    (fun s : ℝ => (cutSum K S₀ s).toReal) =O[𝓝[>] 1] (fun _ => (1 : ℝ)) := by
  rw [isBigO_one_iff]
  refine isBoundedUnder_of_eventually_le
    (a := (∑ ℓ ∈ S₀, (degOneCount K ℓ : ℝ≥0∞)).toReal) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Set.mem_Ioi] at hs
  rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_mono (sum_degOneCount_ne_top K S₀)
    (cutSum_le K S₀ (lt_trans zero_lt_one hs))

end FrobeniusDensity

open FrobeniusDensity

private theorem FrobeniusDensity.degOneSum_add_log_isBigO (K : Type*) [Field K] [NumberField K] (S₀ : Finset ℕ) :
    (fun s : ℝ => (∑' ℓ : ℕ, (if ℓ ∈ S₀ then 0 else
        (FrobeniusDensity.degOneCount K ℓ : ℝ)) * (ℓ : ℝ) ^ (-s))
      + Real.log (s - 1)) =O[nhdsWithin 1 (Set.Ioi 1)] (fun _ => (1 : ℝ)) := by
  have h1 := primeSum_toReal_add_log_isBigO K
  have h2 := cutSum_toReal_isBigO K S₀
  have h3 := tailSum_toReal_isBigO K
  refine ((h1.sub h2).sub h3).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [Set.mem_Ioi] at hs
  have hdecomp := congrArg ENNReal.toReal (primeSum_eq_degOneSum_add K S₀ s)
  rw [ENNReal.toReal_add
      (ENNReal.add_ne_top.mpr ⟨degOneSum_ne_top K S₀ hs, cutSum_ne_top K S₀ hs⟩)
      (tailSum_ne_top K hs),
    ENNReal.toReal_add (degOneSum_ne_top K S₀ hs) (cutSum_ne_top K S₀ hs)] at hdecomp
  show (primeSum K s).toReal + Real.log (s - 1) - (cutSum K S₀ s).toReal
      - (tailSum K s).toReal
    = (∑' ℓ : ℕ, (if ℓ ∈ S₀ then 0 else (degOneCount K ℓ : ℝ)) * (ℓ : ℝ) ^ (-s))
      + Real.log (s - 1)
  rw [← degOneSum_toReal_eq K S₀ (lt_trans zero_lt_one hs), hdecomp]
  ring

end

section

open Ideal NumberField IsDedekindDomain
open scoped ENNReal

open FrobeniusDensity

private theorem FrobeniusDensity.summable_degOne_term (K : Type*) [Field K] [NumberField K] (S₀ : Finset ℕ) {s : ℝ} (hs : 1 < s) :
    Summable (fun ℓ : ℕ => (if ℓ ∈ S₀ then 0 else
      (FrobeniusDensity.degOneCount K ℓ : ℝ)) * (ℓ : ℝ) ^ (-s)) :=
  (ENNReal.summable_toReal (degOneSum_ne_top K S₀ hs)).congr (toReal_term K S₀ s)

end

section

open NumberField

private theorem FrobeniusDensity.degOneAsymptotic (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L] :
    FrobeniusDensity.DegOneAsymptotic L := fun H S₀ =>
  ⟨fun _ hs => FrobeniusDensity.summable_degOne_term
      (FixedPoints.intermediateField H : IntermediateField ℚ L) S₀ hs,
    FrobeniusDensity.degOneSum_add_log_isBigO
      (FixedPoints.intermediateField H : IntermediateField ℚ L) S₀⟩

end

section

open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
open ArithmeticFunction Finset

private theorem ArithmeticFunction.sum_moebius_filter_dvd {n m : ℕ} (hn : n ≠ 0) (hm : m ∣ n) :
    ∑ f ∈ n.divisors, ArithmeticFunction.moebius (n / f) * (if m ∣ f then 1 else 0)
      = if m = n then 1 else 0 := by
  have hre : ∑ f ∈ n.divisors, μ (n / f) * (if m ∣ f then 1 else 0)
      = ∑ f ∈ n.divisors, μ f * (if m ∣ n / f then 1 else 0) := by
    rw [← Nat.sum_div_divisors n (fun f => μ f * (if m ∣ n / f then 1 else 0))]
    refine Finset.sum_congr rfl fun f hf => ?_
    rw [Nat.div_div_self (Nat.mem_divisors.mp hf).1 hn]
  rw [hre]
  have hsum : ∑ f ∈ n.divisors, μ f * (if m ∣ n / f then 1 else 0)
      = ∑ f ∈ (n / m).divisors, μ f := by
    rw [← Nat.divisors_filter_dvd_of_dvd hn (Nat.div_dvd_of_dvd hm), Finset.sum_filter]
    refine Finset.sum_congr rfl fun f hf => ?_
    have hfn : f ∣ n := (Nat.mem_divisors.mp hf).1
    have hiff : m ∣ n / f ↔ f ∣ n / m := by
      rw [Nat.dvd_div_iff_mul_dvd hfn, Nat.dvd_div_iff_mul_dvd hm, mul_comm]
    rw [if_congr hiff rfl rfl]
    split <;> simp
  rw [hsum]
  have hsum2 : ∑ d ∈ (n/m).divisors, μ d = if n/m = 1 then 1 else 0 := by
    have h2 : (μ * ζ : ArithmeticFunction ℤ) (n/m) = (1 : ArithmeticFunction ℤ) (n/m) := by
      rw [moebius_mul_coe_zeta]
    rwa [coe_mul_zeta_apply, one_apply] at h2
  rw [hsum2]
  congr 1
  simp only [eq_iff_iff]
  constructor
  · intro h; have := Nat.eq_mul_of_div_eq_right hm h; omega
  · rintro rfl; exact Nat.div_self (Nat.pos_of_ne_zero hn)

end

section

open Finset

namespace FrobeniusDensity

section Weight

variable {G : Type*} [Group G] [Finite G]

private theorem mem_zpowers_pow_div_iff (σ y : G) {f : ℕ} (hf : f ∣ orderOf σ) (hf0 : f ≠ 0) :
    y ∈ Subgroup.zpowers (σ ^ (orderOf σ / f))
      ↔ y ∈ Subgroup.zpowers σ ∧ orderOf y ∣ f := by
  have hn0 : orderOf σ ≠ 0 := (orderOf_pos σ).ne'
  constructor
  · intro hy
    obtain ⟨i, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hy)
    refine ⟨?_, ?_⟩
    · rw [← pow_mul]
      exact Subgroup.pow_mem _ (Subgroup.mem_zpowers σ) _
    · rw [orderOf_dvd_iff_pow_eq_one, ← pow_mul, ← pow_mul]
      have h : orderOf σ / f * (i * f) = orderOf σ * i := by
        rw [show i * f = f * i from mul_comm i f, ← mul_assoc, Nat.div_mul_cancel hf]
      rw [h, pow_mul, pow_orderOf_eq_one, one_pow]
  · rintro ⟨hy, hyf⟩
    obtain ⟨j, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hy)
    have h1 : σ ^ (j * f) = 1 := by
      rw [pow_mul]
      exact orderOf_dvd_iff_pow_eq_one.mp hyf
    have h2 : orderOf σ ∣ j * f := orderOf_dvd_iff_pow_eq_one.mpr h1
    have h3 : orderOf σ / f ∣ j := by
      obtain ⟨c, hc⟩ := h2
      have hfpos : 0 < f := Nat.pos_of_ne_zero hf0
      refine ⟨c, Nat.eq_of_mul_eq_mul_right hfpos ?_⟩
      rw [mul_comm (orderOf σ / f) c, mul_assoc, Nat.div_mul_cancel hf, hc]
      ring
    obtain ⟨c, hc⟩ := h3
    rw [hc, pow_mul]
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _

private theorem sum_moebius_mem_zpowers (σ y : G) :
    ∑ f ∈ (orderOf σ).divisors,
        (ArithmeticFunction.moebius (orderOf σ / f)) *
          (if y ∈ Subgroup.zpowers (σ ^ (orderOf σ / f)) then 1 else 0)
      = if y ∈ Subgroup.zpowers σ ∧ orderOf y = orderOf σ then 1 else 0 := by
  classical
  have hn0 : orderOf σ ≠ 0 := (orderOf_pos σ).ne'
  by_cases hy : y ∈ Subgroup.zpowers σ
  · have hdvd : orderOf y ∣ orderOf σ := orderOf_dvd_of_mem_zpowers hy
    have hcong : ∀ f ∈ (orderOf σ).divisors,
        (ArithmeticFunction.moebius (orderOf σ / f)) *
            (if y ∈ Subgroup.zpowers (σ ^ (orderOf σ / f)) then 1 else 0)
          = (ArithmeticFunction.moebius (orderOf σ / f)) *
              (if orderOf y ∣ f then 1 else 0) := by
      intro f hf
      obtain ⟨hfn, -⟩ := Nat.mem_divisors.mp hf
      have hf0 : f ≠ 0 := by
        rintro rfl
        exact hn0 (Nat.eq_zero_of_zero_dvd hfn)
      congr 1
      rw [if_congr (mem_zpowers_pow_div_iff σ y hfn hf0) rfl rfl]
      simp [hy]
    rw [Finset.sum_congr rfl hcong,
      ArithmeticFunction.sum_moebius_filter_dvd hn0 hdvd]
    simp [hy]
  · have hcong : ∀ f ∈ (orderOf σ).divisors,
        (ArithmeticFunction.moebius (orderOf σ / f)) *
            (if y ∈ Subgroup.zpowers (σ ^ (orderOf σ / f)) then 1 else 0) = 0 := by
      intro f hf
      obtain ⟨hfn, -⟩ := Nat.mem_divisors.mp hf
      have hf0 : f ≠ 0 := by
        rintro rfl
        exact hn0 (Nat.eq_zero_of_zero_dvd hfn)
      have h : y ∉ Subgroup.zpowers (σ ^ (orderOf σ / f)) := fun hmem =>
        hy ((mem_zpowers_pow_div_iff σ y hfn hf0).mp hmem).1
      simp [h]
    rw [Finset.sum_congr rfl hcong]
    simp [hy]

private theorem exists_pow_coprime_eq_of_orderOf_eq {σ y : G} (hmem : y ∈ Subgroup.zpowers σ)
    (hord : orderOf y = orderOf σ) :
    ∃ k : ℕ, k.Coprime (orderOf σ) ∧ σ ^ k = y := by
  obtain ⟨k, rfl⟩ := (Submonoid.mem_powers_iff _ _).mp (mem_powers_iff_mem_zpowers.mpr hmem)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 : orderOf σ = 1 := by simpa using hord.symm
    exact ⟨1, Nat.coprime_one_left _, by simp [orderOf_eq_one_iff.mp h1]⟩
  · refine ⟨k, ?_, rfl⟩
    have h1 : orderOf (σ ^ k) = orderOf σ / Nat.gcd (orderOf σ) k := orderOf_pow' σ hk.ne'
    rw [hord] at h1
    have hgcd : Nat.gcd (orderOf σ) k = 1 := by
      by_contra hne
      have hpos : 0 < Nat.gcd (orderOf σ) k :=
        Nat.pos_of_ne_zero fun h0 => (orderOf_pos σ).ne'
          (Nat.eq_zero_of_gcd_eq_zero_left h0)
      have h4 : 1 < Nat.gcd (orderOf σ) k := lt_of_le_of_ne hpos (Ne.symm hne)
      exact absurd h1.symm (Nat.div_lt_self (orderOf_pos σ) h4).ne
    exact Nat.coprime_comm.mp hgcd

private theorem orderOf_pow_orderOf_div (σ : G) {f : ℕ} (hf : f ∣ orderOf σ) (hf0 : f ≠ 0) :
    orderOf (σ ^ (orderOf σ / f)) = f := by
  have hn0 : orderOf σ ≠ 0 := (orderOf_pos σ).ne'
  have hd0 : orderOf σ / f ≠ 0 :=
    Nat.div_ne_zero_iff.mpr ⟨hf0, Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hf⟩
  rw [orderOf_pow' σ hd0, Nat.gcd_eq_right (Nat.div_dvd_of_dvd hf), Nat.div_div_self hf hn0]

omit [Finite G] in
private theorem ncard_conj_mem_eq_card_mul_ncard (H : Subgroup G) (τ : G) :
    {g : G | g⁻¹ * τ * g ∈ H}.ncard
      = Nat.card H * {x : G ⧸ H | τ • x = x}.ncard := by
  have hpre : {g : G | g⁻¹ * τ * g ∈ H}
      = (QuotientGroup.mk : G → G ⧸ H) ⁻¹' {x : G ⧸ H | τ • x = x} := by
    ext g
    simp only [Set.mem_setOf_eq, Set.mem_preimage]
    have hsmul : τ • (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk (τ * g) :=
      MulAction.Quotient.smul_coe H τ g
    rw [hsmul, QuotientGroup.eq, show (τ * g)⁻¹ * g = (g⁻¹ * τ * g)⁻¹ by group]
    exact (inv_mem_iff).symm
  rw [← Nat.card_coe_set_eq, hpre,
    Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet H _), Nat.card_prod,
    Nat.card_coe_set_eq]

open scoped Classical in
private theorem ncard_eq_sum_indicator {α : Type*} [Fintype α] (p : α → Prop) :
    ({a : α | p a}.ncard : ℤ) = ∑ a : α, (if p a then 1 else 0) := by
  rw [Finset.sum_boole]
  norm_cast
  rw [← Set.ncard_coe_finset (Finset.univ.filter p)]
  congr 1
  ext a
  simp

end Weight

end FrobeniusDensity

open scoped Classical in
private theorem FrobeniusDensity.weight_eq {G : Type*} [Group G] [Finite G] (σ τ : G) :
    ∑ f ∈ (orderOf σ).divisors,
        (ArithmeticFunction.moebius (orderOf σ / f)) *
          ((f : ℤ) * ({x : G ⧸ Subgroup.zpowers (σ ^ (orderOf σ / f)) | τ • x = x}.ncard : ℤ))
      = ({g : G | ∃ k : ℕ, k.Coprime (orderOf σ) ∧ g * σ ^ k * g⁻¹ = τ}.ncard : ℤ) := by
  open FrobeniusDensity in
  have hfin : Fintype G := Fintype.ofFinite G
  have hn0 : orderOf σ ≠ 0 := (orderOf_pos σ).ne'
  have hstep1 : ∀ f ∈ (orderOf σ).divisors,
      (f : ℤ) * ({x : G ⧸ Subgroup.zpowers (σ ^ (orderOf σ / f)) | τ • x = x}.ncard : ℤ)
        = ({g : G | g⁻¹ * τ * g ∈ Subgroup.zpowers (σ ^ (orderOf σ / f))}.ncard : ℤ) := by
    intro f hf
    obtain ⟨hfn, -⟩ := Nat.mem_divisors.mp hf
    have hf0 : f ≠ 0 := by
      rintro rfl
      exact hn0 (Nat.eq_zero_of_zero_dvd hfn)
    have hcard : Nat.card (Subgroup.zpowers (σ ^ (orderOf σ / f))) = f := by
      rw [Nat.card_eq_fintype_card, Fintype.card_zpowers]
      exact orderOf_pow_orderOf_div σ hfn hf0
    rw [ncard_conj_mem_eq_card_mul_ncard, hcard]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun f hf => by rw [hstep1 f hf]]
  have hstep2 : ∀ f ∈ (orderOf σ).divisors,
      (ArithmeticFunction.moebius (orderOf σ / f)) *
          ({g : G | g⁻¹ * τ * g ∈ Subgroup.zpowers (σ ^ (orderOf σ / f))}.ncard : ℤ)
        = ∑ g : G, (ArithmeticFunction.moebius (orderOf σ / f)) *
            (if g⁻¹ * τ * g ∈ Subgroup.zpowers (σ ^ (orderOf σ / f)) then 1 else 0) := by
    intro f _
    rw [ncard_eq_sum_indicator, Finset.mul_sum]
  rw [Finset.sum_congr rfl hstep2, Finset.sum_comm]
  have hstep3 : ∀ g : G,
      ∑ f ∈ (orderOf σ).divisors, (ArithmeticFunction.moebius (orderOf σ / f)) *
          (if g⁻¹ * τ * g ∈ Subgroup.zpowers (σ ^ (orderOf σ / f)) then 1 else 0)
        = if ∃ k : ℕ, k.Coprime (orderOf σ) ∧ g * σ ^ k * g⁻¹ = τ then 1 else 0 := by
    intro g
    rw [sum_moebius_mem_zpowers σ (g⁻¹ * τ * g)]
    congr 1
    simp only [eq_iff_iff]
    constructor
    · rintro ⟨hmem, hord⟩
      obtain ⟨k, hk, hkeq⟩ := exists_pow_coprime_eq_of_orderOf_eq hmem hord
      exact ⟨k, hk, by rw [hkeq]; group⟩
    · rintro ⟨k, hk, hkeq⟩
      have hyk : g⁻¹ * τ * g = σ ^ k := by rw [← hkeq]; group
      refine ⟨hyk ▸ Subgroup.pow_mem _ (Subgroup.mem_zpowers σ) _, ?_⟩
      rw [hyk]
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp only [Nat.coprime_zero_left] at hk
        simp [hk]
      · rw [orderOf_pow' σ hk0.ne', Nat.Coprime.gcd_eq_one (Nat.coprime_comm.mp hk),
          Nat.div_one]
  rw [Finset.sum_congr rfl fun g _ => hstep3 g, ← ncard_eq_sum_indicator]

end

section

open Finset

open scoped Classical in
private theorem FrobeniusDensity.sum_moebius_mul_pos {G : Type*} [Group G] [Finite G] (σ : G) :
    0 < ∑ f ∈ (orderOf σ).divisors,
      (ArithmeticFunction.moebius (orderOf σ / f)) * (f : ℤ) := by
  open FrobeniusDensity in
  have hfin : Fintype G := Fintype.ofFinite G
  have hn0 : orderOf σ ≠ 0 := (orderOf_pos σ).ne'
  have hcard : ∀ f ∈ (orderOf σ).divisors,
      (f : ℤ) = ∑ y : G, (if y ∈ Subgroup.zpowers (σ ^ (orderOf σ / f)) then 1 else 0) := by
    intro f hf
    obtain ⟨hfn, -⟩ := Nat.mem_divisors.mp hf
    have hf0 : f ≠ 0 := by
      rintro rfl
      exact hn0 (Nat.eq_zero_of_zero_dvd hfn)
    rw [← ncard_eq_sum_indicator]
    norm_cast
    have h1 : {y : G | y ∈ Subgroup.zpowers (σ ^ (orderOf σ / f))}.ncard
        = Nat.card (Subgroup.zpowers (σ ^ (orderOf σ / f))) := by
      rw [← Nat.card_coe_set_eq]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun y => Iff.rfl)
    rw [h1, Nat.card_eq_fintype_card, Fintype.card_zpowers]
    exact (orderOf_pow_orderOf_div σ hfn hf0).symm
  calc (0 : ℤ) < if (σ : G) ∈ Subgroup.zpowers σ ∧ orderOf σ = orderOf σ then 1 else 0 := by
        simp [Subgroup.mem_zpowers]
    _ ≤ ∑ y : G, (if y ∈ Subgroup.zpowers σ ∧ orderOf y = orderOf σ then 1 else 0) := by
        refine Finset.single_le_sum (f := fun y : G =>
          (if y ∈ Subgroup.zpowers σ ∧ orderOf y = orderOf σ then (1:ℤ) else 0))
          (fun y _ => by positivity) (Finset.mem_univ σ)
    _ = ∑ y : G, ∑ f ∈ (orderOf σ).divisors, (ArithmeticFunction.moebius (orderOf σ / f)) *
          (if y ∈ Subgroup.zpowers (σ ^ (orderOf σ / f)) then 1 else 0) :=
        Finset.sum_congr rfl fun y _ => (sum_moebius_mem_zpowers σ y).symm
    _ = ∑ f ∈ (orderOf σ).divisors, ∑ y : G, (ArithmeticFunction.moebius (orderOf σ / f)) *
          (if y ∈ Subgroup.zpowers (σ ^ (orderOf σ / f)) then 1 else 0) := Finset.sum_comm
    _ = ∑ f ∈ (orderOf σ).divisors, (ArithmeticFunction.moebius (orderOf σ / f)) * (f : ℤ) := by
        refine Finset.sum_congr rfl fun f hf => ?_
        rw [hcard f hf, Finset.mul_sum]

end

section

private theorem FrobeniusDensity.ncard_conj_gen_ne_zero_iff {G : Type*} [Group G] [Finite G] (σ τ : G) :
    {g : G | ∃ k : ℕ, k.Coprime (orderOf σ) ∧ g * σ ^ k * g⁻¹ = τ}.ncard ≠ 0
      ↔ ∃ k : ℕ, k.Coprime (orderOf σ) ∧ IsConj (σ ^ k) τ := by
  constructor
  · intro hne
    obtain ⟨g, k, hk, hgk⟩ := Set.nonempty_of_ncard_ne_zero hne
    exact ⟨k, hk, isConj_iff.mpr ⟨g, hgk⟩⟩
  · rintro ⟨k, hk, hconj⟩
    obtain ⟨g, hg⟩ := isConj_iff.mp hconj
    exact Set.ncard_ne_zero_of_mem (a := g) ⟨k, hk, hg⟩ (Set.toFinite _)

end

section

open NumberField Ideal
open scoped Pointwise
local instance (priority := 1001) integralAction {L : Type*} [Field L] [NumberField L]
    {G : Type*} [Group G] [MulSemiringAction G L] : MulSemiringAction G (𝓞 L) :=
  NumberField.RingOfIntegers.instMulSemiringAction L
noncomputable section
local instance residueFieldAt {R : Type*} [CommRing R]
    (I : Ideal R) [I.IsMaximal] : Field (R ⧸ I) := Ideal.Quotient.field I

section OrderBound

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
  {G : Type*} [Group G] [MulSemiringAction G S] [SMulCommClass G R S]

open Polynomial in
private theorem card_le_of_forall_pow_eq {K : Type*} [CommRing K] [IsDomain K] [Finite K]
    {n : ℕ} (hn : 1 < n) (h : ∀ x : K, x ^ n = x) : Nat.card K ≤ n := by
  cases nonempty_fintype K
  have hdeg : (X ^ n - X : K[X]).natDegree = n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X, natDegree_X_pow]; exact hn),
      natDegree_X_pow]
  have hne : (X ^ n - X : K[X]) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← hdeg]
  refine card_le_degree_of_subset_roots fun x _ ↦ ?_
  rw [mem_roots hne]
  simp [Polynomial.IsRoot, h x]

private theorem IsArithFrobAt.mk_pow_smul' {σ : G} {Q : Ideal S} (h : IsArithFrobAt R σ Q)
    (m : ℕ) (x : S) :
    Ideal.Quotient.mk Q (σ ^ m • x) =
      Ideal.Quotient.mk Q x ^ Nat.card (R ⧸ Q.under R) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : Ideal.Quotient.mk Q (σ • (σ ^ m • x)) =
        Ideal.Quotient.mk Q (σ ^ m • x) ^ Nat.card (R ⧸ Q.under R) := by
      rw [← map_pow, Ideal.Quotient.eq]
      exact h (σ ^ m • x)
    rw [pow_succ' σ m, mul_smul, h1, ih, ← pow_mul, pow_succ]

private theorem IsArithFrobAt.card_quotient_le_pow' {σ : G} {Q : Ideal S} [Q.IsPrime]
    [Finite (S ⧸ Q)] (h : IsArithFrobAt R σ Q) {m : ℕ} (hm : m ≠ 0) (hσ : σ ^ m = 1) :
    Nat.card (S ⧸ Q) ≤ Nat.card (R ⧸ Q.under R) ^ m := by
  have hq : 1 < Nat.card (R ⧸ Q.under R) := by
    have h1 : Finite (R ⧸ Q.under R) := h.finite_quotient
    have h2 : (Q.under R).IsPrime := Ideal.IsPrime.comap _
    have h3 : Nontrivial (R ⧸ Q.under R) := Ideal.Quotient.nontrivial_iff.mpr h2.ne_top
    exact Finite.one_lt_card
  refine card_le_of_forall_pow_eq (Nat.one_lt_pow hm hq) fun y ↦ ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [← IsArithFrobAt.mk_pow_smul' h m x, hσ, one_smul]

end OrderBound

namespace FrobeniusDensity
open FrobeniusDensity

private theorem isSeparable_residue' {L : Type*} [Field L] [NumberField L] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver (ratPrimeIdeal ℓ)] :
    Algebra.IsSeparable (ℤ ⧸ ratPrimeIdeal ℓ) ((𝓞 L) ⧸ Q) := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hQbot : Q ≠ ⊥ := ne_bot_of_liesOver_ratPrimeIdeal hℓ
  haveI : Finite ((𝓞 L) ⧸ Q) := finite_quotient_of_ne_bot hQbot
  haveI : Finite (ℤ ⧸ ratPrimeIdeal ℓ) :=
    Ring.HasFiniteQuotients.finiteQuotient (ratPrimeIdeal_ne_bot hℓ)
  haveI : Q.IsMaximal := Ideal.IsPrime.isMaximal ‹_› hQbot
  haveI : (ratPrimeIdeal ℓ).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hℓ.ne_zero)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hℓ))).isMaximal (ratPrimeIdeal_ne_bot hℓ)
  exact Algebra.IsAlgebraic.isSeparable_of_perfectField

end FrobeniusDensity

open FrobeniusDensity

private theorem FrobeniusDensity.stabilizer_eq_zpowers_arithFrobAt
    {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Q.LiesOver (FrobeniusDensity.ratPrimeIdeal ℓ)] (hinertia : Q.inertia (L ≃ₐ[ℚ] L) = ⊥) :
    haveI : Finite ((𝓞 L) ⧸ Q) :=
      FrobeniusDensity.finite_quotient_of_ne_bot
        (FrobeniusDensity.ne_bot_of_liesOver_ratPrimeIdeal hℓ)
    MulAction.stabilizer (L ≃ₐ[ℚ] L) Q
      = Subgroup.zpowers (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q) := by
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  have hQbot : Q ≠ ⊥ := ne_bot_of_liesOver_ratPrimeIdeal hℓ
  haveI : Finite ((𝓞 L) ⧸ Q) := finite_quotient_of_ne_bot hQbot
  haveI : Q.IsMaximal := Ideal.IsPrime.isMaximal ‹_› hQbot
  haveI : (ratPrimeIdeal ℓ).IsMaximal :=
    ((Ideal.span_singleton_prime (by exact_mod_cast hℓ.ne_zero)).mpr
      (Int.prime_iff_natAbs_prime.mpr (by simpa using hℓ))).isMaximal (ratPrimeIdeal_ne_bot hℓ)
  haveI : Finite (ℤ ⧸ ratPrimeIdeal ℓ) :=
    Ring.HasFiniteQuotients.finiteQuotient (ratPrimeIdeal_ne_bot hℓ)
  haveI := isSeparable_residue' (L := L) hℓ Q
  have hfrob : IsArithFrobAt ℤ (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q) Q :=
    IsArithFrobAt.arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q
  have hle : Subgroup.zpowers (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q)
      ≤ MulAction.stabilizer (L ≃ₐ[ℚ] L) Q :=
    Subgroup.zpowers_le.mpr hfrob.mem_stabilizer
  have hcard : Nat.card (MulAction.stabilizer (L ≃ₐ[ℚ] L) Q)
      = Module.finrank (ℤ ⧸ ratPrimeIdeal ℓ) ((𝓞 L) ⧸ Q) := by
    rw [Ideal.card_stabilizer_eq_card_inertia_mul_finrank (ratPrimeIdeal ℓ) Q, hinertia]
    simp [Ideal.inertiaDeg_eq_of_isMaximal (ratPrimeIdeal ℓ) Q]
  have hord : Module.finrank (ℤ ⧸ ratPrimeIdeal ℓ) ((𝓞 L) ⧸ Q)
      ≤ orderOf (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q) := by
    have hbound := IsArithFrobAt.card_quotient_le_pow' hfrob
      (orderOf_pos (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q)).ne' (pow_orderOf_eq_one _)
    rw [card_quotient_under_int (ℓ := ℓ) Q, Module.natCard_eq_pow_finrank
      (K := ℤ ⧸ ratPrimeIdeal ℓ) (V := (𝓞 L) ⧸ Q), card_quotient_ratPrimeIdeal] at hbound
    exact (Nat.pow_le_pow_iff_right hℓ.one_lt).mp hbound
  refine (Subgroup.eq_of_le_of_card_ge hle ?_).symm
  rw [hcard, Nat.card_eq_fintype_card, Fintype.card_zpowers]
  exact hord

namespace FrobeniusDensity
open FrobeniusDensity

variable {L : Type*} [Field L] [NumberField L]

private theorem inertia_smul_eq_bot {Q : Ideal (𝓞 L)}
    (hQ : Q.inertia (L ≃ₐ[ℚ] L) = ⊥) (g : L ≃ₐ[ℚ] L) :
    (g • Q).inertia (L ≃ₐ[ℚ] L) = ⊥ := by
  rw [Subgroup.eq_bot_iff_forall] at hQ ⊢
  intro σ hσ
  have h : g⁻¹ * σ * g ∈ Q.inertia (L ≃ₐ[ℚ] L) := by
    intro x
    have hx := hσ (g • x)
    rw [Submodule.mem_toAddSubgroup, Ideal.mem_pointwise_smul_iff_inv_smul_mem, smul_sub] at hx
    simpa [Submodule.mem_toAddSubgroup, mul_smul] using hx
  have h1 := hQ _ h
  rw [show σ = g * (g⁻¹ * σ * g) * g⁻¹ by group, h1]
  group

variable {H : Subgroup (L ≃ₐ[ℚ] L)} {E : IntermediateField ℚ L} [IsGaloisGroup H E L]

private theorem under_smul_of_mem {σ : L ≃ₐ[ℚ] L} (hσ : σ ∈ H) (Q : Ideal (𝓞 L)) :
    (σ • Q).under (𝓞 E) = Q.under (𝓞 E) := by
  rw [show σ • Q = (⟨σ, hσ⟩ : H) • Q from rfl]
  exact Ideal.under_smul (𝓞 E) Q (⟨σ, hσ⟩ : H)

scoped instance : SMulCommClass H (𝓞 E) (𝓞 L) := IsGaloisGroup.commutes

private theorem isArithFrobAt_coe_of_card_eq {Q : Ideal (𝓞 L)} {τ : H}
    (h : IsArithFrobAt (𝓞 E) τ Q)
    (hcard : Nat.card ((𝓞 E) ⧸ Q.under (𝓞 E)) = Nat.card (ℤ ⧸ Q.under ℤ)) :
    IsArithFrobAt ℤ (τ : L ≃ₐ[ℚ] L) Q := by
  intro x
  have hx := h x
  rw [hcard] at hx
  exact hx

private theorem exists_isArithFrobAt_mem {Q : Ideal (𝓞 L)} [Q.IsPrime] (hQ : Q ≠ ⊥)
    (hcard : Nat.card ((𝓞 E) ⧸ Q.under (𝓞 E)) = Nat.card (ℤ ⧸ Q.under ℤ)) :
    ∃ σ : L ≃ₐ[ℚ] L, σ ∈ H ∧ IsArithFrobAt ℤ σ Q := by
  have : Finite ((𝓞 L) ⧸ Q) := finite_quotient_of_ne_bot hQ
  obtain ⟨τ, hτ⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 E) H Q
  exact ⟨(τ : L ≃ₐ[ℚ] L), τ.2, isArithFrobAt_coe_of_card_eq hτ hcard⟩

private theorem mem_of_isArithFrobAt_of_card_eq {Q : Ideal (𝓞 L)} [Q.IsPrime] (hQ : Q ≠ ⊥)
    {σ : L ≃ₐ[ℚ] L} (hσ : IsArithFrobAt ℤ σ Q)
    (hcard : Nat.card ((𝓞 E) ⧸ Q.under (𝓞 E)) = Nat.card (ℤ ⧸ Q.under ℤ))
    (hinertia : Q.inertia (L ≃ₐ[ℚ] L) ≤ H) :
    σ ∈ H := by
  obtain ⟨τ, hτH, hτ⟩ := exists_isArithFrobAt_mem (H := H) (E := E) hQ hcard
  have hmem : σ * τ⁻¹ ∈ Q.inertia (L ≃ₐ[ℚ] L) := hσ.mul_inv_mem_inertia hτ
  simpa using mul_mem (hinertia hmem) hτH

variable {ℓ : ℕ} [IsGalois ℚ L]

private theorem le_card_quotient_under (hℓ : ℓ.Prime) (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Q.LiesOver (ratPrimeIdeal ℓ)] :
    ℓ ≤ Nat.card ((𝓞 E) ⧸ Q.under (𝓞 E)) := by
  haveI h𝔮 : (Q.under (𝓞 E)).LiesOver (ratPrimeIdeal ℓ) := Ideal.LiesOver.tower_bot Q _ _
  have h𝔮bot : Q.under (𝓞 E) ≠ ⊥ :=
    Ideal.ne_bot_of_liesOver_of_ne_bot (ratPrimeIdeal_ne_bot hℓ) _
  have : Finite ((𝓞 E) ⧸ Q.under (𝓞 E)) := finite_quotient_of_ne_bot h𝔮bot
  calc ℓ = Nat.card (ℤ ⧸ (Q.under (𝓞 E)).under ℤ) :=
        (card_quotient_under_int (ℓ := ℓ) (Q.under (𝓞 E))).symm
    _ ≤ Nat.card ((𝓞 E) ⧸ Q.under (𝓞 E)) :=
        Nat.card_le_card_of_injective _ (FaithfulSMul.algebraMap_injective _ _)

open Polynomial in
private theorem residue_card_le_of_forall_pow_eq {K : Type*} [CommRing K] [IsDomain K] [Finite K]
    {n : ℕ} (hn : 1 < n) (h : ∀ x : K, x ^ n = x) : Nat.card K ≤ n := by
  cases nonempty_fintype K
  have hdeg : (X ^ n - X : K[X]).natDegree = n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_X, natDegree_X_pow]; exact hn),
      natDegree_X_pow]
  have hne : (X ^ n - X : K[X]) ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← hdeg]
  refine card_le_degree_of_subset_roots fun x _ ↦ ?_
  rw [mem_roots hne]
  simp [Polynomial.IsRoot, h x]

private theorem exists_isArithFrobAt' {Q : Ideal (𝓞 L)} [Q.IsPrime] (hQ : Q ≠ ⊥) :
    ∃ σ : L ≃ₐ[ℚ] L, IsArithFrobAt ℤ σ Q :=
  have : Finite (𝓞 L ⧸ Q) := finite_quotient_of_ne_bot hQ
  IsArithFrobAt.exists_of_isInvariant ℤ (L ≃ₐ[ℚ] L) Q

private theorem card_under_eq_of_stabilizer_le (hℓ : ℓ.Prime) (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Q.LiesOver (ratPrimeIdeal ℓ)]
    (hstab : MulAction.stabilizer (L ≃ₐ[ℚ] L) Q ≤ H) :
    Nat.card ((𝓞 E) ⧸ Q.under (𝓞 E)) = ℓ := by
  refine le_antisymm ?_ (le_card_quotient_under hℓ Q)
  have hQbot : Q ≠ ⊥ := ne_bot_of_liesOver_ratPrimeIdeal hℓ
  obtain ⟨σ, hσ⟩ := exists_isArithFrobAt' (L := L) hQbot
  have hσH : σ ∈ H := hstab hσ.mem_stabilizer
  haveI h𝔮 : (Q.under (𝓞 E)).LiesOver (ratPrimeIdeal ℓ) := Ideal.LiesOver.tower_bot Q _ _
  have h𝔮bot : Q.under (𝓞 E) ≠ ⊥ :=
    Ideal.ne_bot_of_liesOver_of_ne_bot (ratPrimeIdeal_ne_bot hℓ) _
  have : Finite ((𝓞 E) ⧸ Q.under (𝓞 E)) := finite_quotient_of_ne_bot h𝔮bot
  have hpow : ∀ y : (𝓞 E) ⧸ Q.under (𝓞 E), y ^ ℓ = y := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_pow, eq_comm, Ideal.Quotient.eq, Ideal.mem_comap]
    have hfix : (MulSemiringAction.toAlgHom ℤ (𝓞 L) σ) (algebraMap (𝓞 E) (𝓞 L) x)
        = algebraMap (𝓞 E) (𝓞 L) x := smul_algebraMap (⟨σ, hσH⟩ : H) x
    have hcong := hσ (algebraMap (𝓞 E) (𝓞 L) x)
    rw [card_quotient_under_int (ℓ := ℓ) Q, hfix] at hcong
    simpa using hcong
  exact residue_card_le_of_forall_pow_eq hℓ.one_lt hpow

private theorem stabilizer_le_of_card_under_eq (hℓ : ℓ.Prime) (Q : Ideal (𝓞 L)) [Q.IsPrime]
    [Q.LiesOver (ratPrimeIdeal ℓ)] (hinertia : Q.inertia (L ≃ₐ[ℚ] L) = ⊥)
    (hdeg : Nat.card ((𝓞 E) ⧸ Q.under (𝓞 E)) = ℓ) :
    MulAction.stabilizer (L ≃ₐ[ℚ] L) Q ≤ H := by
  have hQbot : Q ≠ ⊥ := ne_bot_of_liesOver_ratPrimeIdeal hℓ
  haveI : Finite ((𝓞 L) ⧸ Q) := finite_quotient_of_ne_bot hQbot
  rw [stabilizer_eq_zpowers_arithFrobAt hℓ Q hinertia, Subgroup.zpowers_le]
  refine mem_of_isArithFrobAt_of_card_eq (E := E) hQbot
    (IsArithFrobAt.arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q) ?_ (hinertia ▸ bot_le)
  rw [hdeg, card_quotient_under_int (ℓ := ℓ) Q]

variable (E) in
private def restrictPrime (Q₀ : Ideal (𝓞 L)) (x : (L ≃ₐ[ℚ] L) ⧸ H) : Ideal (𝓞 E) :=
  Quotient.liftOn' x (fun g ↦ (g⁻¹ • Q₀).under (𝓞 E)) fun g₁ g₂ hg ↦ by
    have h : g₁⁻¹ * g₂ ∈ H := QuotientGroup.leftRel_apply.mp hg
    show (g₁⁻¹ • Q₀).under (𝓞 E) = (g₂⁻¹ • Q₀).under (𝓞 E)
    rw [show g₂⁻¹ = (g₁⁻¹ * g₂)⁻¹ * g₁⁻¹ by group, mul_smul]
    exact (under_smul_of_mem (inv_mem h) _).symm

private theorem restrictPrime_mk (Q₀ : Ideal (𝓞 L)) (g : L ≃ₐ[ℚ] L) :
    restrictPrime E Q₀ (g : (L ≃ₐ[ℚ] L) ⧸ H) = (g⁻¹ • Q₀).under (𝓞 E) := rfl

private theorem mem_stabilizer_inv_smul_iff (Q₀ : Ideal (𝓞 L)) (g σ : L ≃ₐ[ℚ] L) :
    σ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) (g⁻¹ • Q₀)
      ↔ g * σ * g⁻¹ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) Q₀ := by
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, Subgroup.mem_map_equiv,
    MulAut.conj_symm_apply]
  group

private theorem forall_smul_eq_iff_stabilizer_le (Q₀ : Ideal (𝓞 L)) (g : L ≃ₐ[ℚ] L) :
    (∀ d ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) Q₀, d • (g : (L ≃ₐ[ℚ] L) ⧸ H) = g)
      ↔ MulAction.stabilizer (L ≃ₐ[ℚ] L) (g⁻¹ • Q₀) ≤ H := by
  constructor
  · intro hfix σ hσ
    have hd : g * σ * g⁻¹ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) Q₀ :=
      (mem_stabilizer_inv_smul_iff Q₀ g σ).mp hσ
    have h1 := hfix _ hd
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq,
      show (g * σ * g⁻¹ * g)⁻¹ * g = σ⁻¹ by group] at h1
    simpa using h1
  · intro hle d hd
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq,
      show (d * g)⁻¹ * g = g⁻¹ * d⁻¹ * g by group]
    refine hle ((mem_stabilizer_inv_smul_iff Q₀ g _).mpr ?_)
    rw [show g * (g⁻¹ * d⁻¹ * g) * g⁻¹ = d⁻¹ by group]
    exact inv_mem hd

private theorem exists_mem_smul_eq_of_under_eq (Q Q' : Ideal (𝓞 L)) [Q.IsPrime] [Q'.IsPrime]
    (h : Q.under (𝓞 E) = Q'.under (𝓞 E)) :
    ∃ σ ∈ H, σ • Q = Q' := by
  haveI : Q'.LiesOver (Q.under (𝓞 E)) := ⟨h⟩
  obtain ⟨τ, hτ⟩ := Ideal.exists_smul_eq_of_isGaloisGroup (Q.under (𝓞 E)) Q Q' H
  exact ⟨(τ : L ≃ₐ[ℚ] L), τ.2, hτ⟩

end FrobeniusDensity

open FrobeniusDensity

private theorem FrobeniusDensity.ncard_degreeOne_primesOver_under
    {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    {H : Subgroup (L ≃ₐ[ℚ] L)} {E : IntermediateField ℚ L} [IsGaloisGroup H E L]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (Q₀ : Ideal (𝓞 L)) [Q₀.IsPrime]
    [Q₀.LiesOver (FrobeniusDensity.ratPrimeIdeal ℓ)] (hinertia : Q₀.inertia (L ≃ₐ[ℚ] L) = ⊥) :
    {𝔮 ∈ (FrobeniusDensity.ratPrimeIdeal ℓ).primesOver (𝓞 E) |
      Nat.card ((𝓞 E) ⧸ 𝔮) = ℓ}.ncard
      = {x : (L ≃ₐ[ℚ] L) ⧸ H |
          ∀ d ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) Q₀, d • x = x}.ncard := by
  set S : Set ((L ≃ₐ[ℚ] L) ⧸ H) :=
    {x | ∀ d ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) Q₀, d • x = x} with hS
  set T : Set (Ideal (𝓞 E)) :=
    {𝔮 ∈ (ratPrimeIdeal ℓ).primesOver (𝓞 E) | Nat.card ((𝓞 E) ⧸ 𝔮) = ℓ} with hT
  have hinj : Set.InjOn (restrictPrime E Q₀) S := by
    intro x hx y hy hxy
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective y
    rw [restrictPrime_mk, restrictPrime_mk] at hxy
    obtain ⟨τ, hτH, hτ⟩ := exists_mem_smul_eq_of_under_eq (H := H) (g₁⁻¹ • Q₀) (g₂⁻¹ • Q₀) hxy
    have hd : g₂ * τ * g₁⁻¹ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) Q₀ := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hτ, smul_inv_smul]
    have hfix := hx _ hd
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq] at hfix
    have h2 : τ⁻¹ * g₂⁻¹ * g₁ ∈ H := by
      rw [show τ⁻¹ * g₂⁻¹ * g₁ = (g₂ * τ * g₁⁻¹ * g₁)⁻¹ * g₁ by group]
      exact hfix
    have h3 : g₂⁻¹ * g₁ ∈ H := by
      rw [show g₂⁻¹ * g₁ = τ * (τ⁻¹ * g₂⁻¹ * g₁) by group]
      exact mul_mem hτH h2
    rw [QuotientGroup.eq, show g₁⁻¹ * g₂ = (g₂⁻¹ * g₁)⁻¹ by group]
    exact inv_mem h3
  have himage : restrictPrime E Q₀ '' S = T := by
    ext 𝔮
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
      replace hx : MulAction.stabilizer (L ≃ₐ[ℚ] L) (g⁻¹ • Q₀) ≤ H :=
        (forall_smul_eq_iff_stabilizer_le Q₀ g).mp hx
      rw [restrictPrime_mk]
      refine ⟨⟨inferInstance, Ideal.LiesOver.tower_bot (g⁻¹ • Q₀) _ _⟩, ?_⟩
      exact card_under_eq_of_stabilizer_le hℓ (g⁻¹ • Q₀) hx
    · rintro ⟨⟨h𝔮p, h𝔮l⟩, h𝔮deg⟩
      haveI := h𝔮p
      haveI := h𝔮l
      obtain ⟨⟨Q, hQp, hQl⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) 𝔮
      haveI := hQp
      haveI := hQl
      haveI : Q.LiesOver (ratPrimeIdeal ℓ) := Ideal.LiesOver.trans Q 𝔮 _
      obtain ⟨g, hg⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
        (ratPrimeIdeal ℓ) Q₀ Q (L ≃ₐ[ℚ] L)
      refine ⟨((g⁻¹ : L ≃ₐ[ℚ] L) : (L ≃ₐ[ℚ] L) ⧸ H), ?_, ?_⟩
      · refine (forall_smul_eq_iff_stabilizer_le Q₀ g⁻¹).mpr ?_
        rw [inv_inv, hg]
        refine stabilizer_le_of_card_under_eq (E := E) hℓ Q
          (hg ▸ inertia_smul_eq_bot hinertia g) ?_
        rw [← Q.over_def 𝔮]
        exact h𝔮deg
      · rw [restrictPrime_mk, inv_inv, hg]
        exact (Q.over_def 𝔮).symm
  rw [← himage]
  exact hinj.ncard_image

end

private theorem forall_mem_zpowers_smul_eq_iff {G α : Type*} [Group G] [MulAction G α]
    (σ : G) (x : α) :
    (∀ d ∈ Subgroup.zpowers σ, d • x = x) ↔ σ • x = x := by
  constructor
  · exact fun h ↦ h σ (Subgroup.mem_zpowers σ)
  · intro h d hd
    have : Subgroup.zpowers σ ≤ MulAction.stabilizer G x := Subgroup.zpowers_le.mpr h
    exact this hd

private theorem FrobeniusDensity.ncard_degreeOne_primesOver_eq_ncard_frobFixed
    {L : Type*} [Field L] [NumberField L] [IsGalois ℚ L]
    {H : Subgroup (L ≃ₐ[ℚ] L)} {E : IntermediateField ℚ L} [IsGaloisGroup H E L]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (Q₀ : Ideal (𝓞 L)) [Q₀.IsPrime]
    [Q₀.LiesOver (FrobeniusDensity.ratPrimeIdeal ℓ)] (hinertia : Q₀.inertia (L ≃ₐ[ℚ] L) = ⊥) :
    haveI : Finite ((𝓞 L) ⧸ Q₀) :=
      FrobeniusDensity.finite_quotient_of_ne_bot
        (FrobeniusDensity.ne_bot_of_liesOver_ratPrimeIdeal hℓ)
    {𝔮 ∈ (FrobeniusDensity.ratPrimeIdeal ℓ).primesOver (𝓞 E) |
      Nat.card ((𝓞 E) ⧸ 𝔮) = ℓ}.ncard
      = {x : (L ≃ₐ[ℚ] L) ⧸ H | arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q₀ • x = x}.ncard := by
  haveI : Finite ((𝓞 L) ⧸ Q₀) :=
    FrobeniusDensity.finite_quotient_of_ne_bot
      (FrobeniusDensity.ne_bot_of_liesOver_ratPrimeIdeal hℓ)
  rw [FrobeniusDensity.ncard_degreeOne_primesOver_under (H := H) (E := E) hℓ Q₀ hinertia]
  congr 1
  ext x
  rw [Set.mem_setOf_eq, Set.mem_setOf_eq,
    FrobeniusDensity.stabilizer_eq_zpowers_arithFrobAt hℓ Q₀ hinertia,
    forall_mem_zpowers_smul_eq_iff]

end

section

open Filter Topology Asymptotics NumberField Ideal

namespace FrobeniusDensity
open FrobeniusDensity

private theorem tendsto_log_sub_one :
    Tendsto (fun s : ℝ => Real.log (s - 1)) (𝓝[>] 1) atBot := by
  refine Real.tendsto_log_nhdsGT_zero.comp ?_
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · exact ((continuous_sub_right (1:ℝ)).tendsto' 1 0 (by norm_num)).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simpa [Set.mem_Ioi, sub_pos] using hs

private theorem not_isBigO_one_of_tendsto_atBot {f : ℝ → ℝ}
    (hf : Tendsto f (𝓝[>] (1:ℝ)) atBot) :
    ¬ (f =O[𝓝[>] (1:ℝ)] (fun _ => (1 : ℝ))) := by
  intro hO
  rw [isBigO_one_iff] at hO
  obtain ⟨C, hC⟩ := hO
  simp only [eventually_map] at hC
  have h1 : ∀ᶠ s in 𝓝[>] (1:ℝ), f s < -C - 1 := hf.eventually (eventually_lt_atBot (-C - 1))
  obtain ⟨s, hs1, hs2⟩ := (hC.and h1).exists
  rw [Real.norm_eq_abs] at hs1
  have := abs_le.mp hs1
  linarith [this.1]

end FrobeniusDensity

open FrobeniusDensity

private theorem FrobeniusDensity.statement_of_degOneAsymptotic (L : Type*) [Field L] [NumberField L]
    [IsGalois ℚ L] (hL : FrobeniusDensity.DegOneAsymptotic L) :
    FrobeniusDensity.Statement L := by
  intro σ S
  classical
  set S₀ : Finset ℕ := S ∪ badPrimes L with hS₀
  set E : ℕ → IntermediateField ℚ L := fun f =>
    FixedPoints.intermediateField (Subgroup.zpowers (σ ^ (orderOf σ / f))) with hE
  set c : ℤ := ∑ f ∈ (orderOf σ).divisors,
    (ArithmeticFunction.moebius (orderOf σ / f)) * (f : ℤ) with hc
  have hcpos : 0 < c := sum_moebius_mul_pos σ
  set T : ℕ → ℝ → ℝ := fun f s => ∑' ℓ : ℕ, (if ℓ ∈ S₀ then 0 else
    (degOneCount (E f : IntermediateField ℚ L) ℓ : ℝ)) * (ℓ : ℝ) ^ (-s) with hT
  by_contra hcon

  have hweight : ∀ ℓ : ℕ, ℓ ∉ S₀ →
      ∑ f ∈ (orderOf σ).divisors, (ArithmeticFunction.moebius (orderOf σ / f)) * ((f : ℤ) *
        (degOneCount (E f : IntermediateField ℚ L) ℓ : ℤ)) = 0 := by
    intro ℓ hℓS₀
    by_cases hℓ : ℓ.Prime
    · haveI : Fact ℓ.Prime := ⟨hℓ⟩
      obtain ⟨⟨Q₀, hQ₀p, hQ₀l⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) (ratPrimeIdeal ℓ)
      haveI := hQ₀p
      haveI := hQ₀l
      have hQ₀i : Q₀.inertia (L ≃ₐ[ℚ] L) = ⊥ :=
        inertia_eq_bot_of_notMem_badPrimes L hℓ (fun h => hℓS₀ (Finset.mem_union_right _ h)) Q₀
      haveI : Finite ((𝓞 L) ⧸ Q₀) :=
        finite_quotient_of_ne_bot (ne_bot_of_liesOver_ratPrimeIdeal hℓ)
      have hcnt : ∀ f ∈ (orderOf σ).divisors,
          (degOneCount (E f : IntermediateField ℚ L) ℓ : ℤ)
            = ({x : (L ≃ₐ[ℚ] L) ⧸ Subgroup.zpowers (σ ^ (orderOf σ / f)) |
                arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q₀ • x = x}.ncard : ℤ) := by
        intro f _
        rw [degOneCount_of_prime _ hℓ]
        exact_mod_cast
          ncard_degreeOne_primesOver_eq_ncard_frobFixed
            (H := Subgroup.zpowers (σ ^ (orderOf σ / f))) (E := E f) hℓ Q₀ hQ₀i
      rw [Finset.sum_congr rfl fun f hf => by rw [hcnt f hf]]
      rw [weight_eq σ (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q₀)]
      norm_cast
      by_contra hne
      obtain ⟨k, hk, hconj⟩ :=
        (ncard_conj_gen_ne_zero_iff σ (arithFrobAt ℤ (L ≃ₐ[ℚ] L) Q₀)).mp hne
      exact hcon ⟨ℓ, fun h => hℓS₀ (Finset.mem_union_left _ h),
        realizesCyclicAt_of_exists L σ hℓ Q₀ (fun _ => ⟨k, hk, hconj⟩)⟩
    · rw [Finset.sum_congr rfl fun f _ => by rw [degOneCount_of_not_prime _ hℓ]]
      simp

  have hsummable : ∀ f ∈ (orderOf σ).divisors, ∀ s : ℝ, 1 < s → Summable (fun ℓ : ℕ =>
      (if ℓ ∈ S₀ then 0 else (degOneCount (E f : IntermediateField ℚ L) ℓ : ℝ))
        * (ℓ : ℝ) ^ (-s)) :=
    fun f _ s hs => (hL (Subgroup.zpowers (σ ^ (orderOf σ / f))) S₀).1 s hs
  have hFzero : ∀ s : ℝ, 1 < s →
      ∑ f ∈ (orderOf σ).divisors,
        ((ArithmeticFunction.moebius (orderOf σ / f)) * (f : ℤ) : ℝ) * T f s = 0 := by
    intro s hs
    have hinter : ∑ f ∈ (orderOf σ).divisors,
        ((ArithmeticFunction.moebius (orderOf σ / f)) * (f : ℤ) : ℝ) * T f s
        = ∑' ℓ : ℕ, ∑ f ∈ (orderOf σ).divisors,
            ((ArithmeticFunction.moebius (orderOf σ / f)) * (f : ℤ) : ℝ) *
              ((if ℓ ∈ S₀ then 0 else
                (degOneCount (E f : IntermediateField ℚ L) ℓ : ℝ)) * (ℓ : ℝ) ^ (-s)) := by
      rw [show (∑ f ∈ (orderOf σ).divisors,
          ((ArithmeticFunction.moebius (orderOf σ / f)) * (f : ℤ) : ℝ) * T f s)
          = ∑ f ∈ (orderOf σ).divisors, ∑' ℓ : ℕ,
              ((ArithmeticFunction.moebius (orderOf σ / f)) * (f : ℤ) : ℝ) *
                ((if ℓ ∈ S₀ then 0 else
                  (degOneCount (E f : IntermediateField ℚ L) ℓ : ℝ)) * (ℓ : ℝ) ^ (-s)) from
        Finset.sum_congr rfl fun f _ => tsum_mul_left.symm]
      exact (Summable.tsum_finsetSum
        (fun f hf => ((hsummable f hf s hs).mul_left _))).symm
    rw [hinter]
    refine Eq.trans (tsum_congr fun ℓ => ?_) tsum_zero
    by_cases hℓS₀ : ℓ ∈ S₀
    · simp [hℓS₀]
    · have h := hweight ℓ hℓS₀
      have h2 : ∑ f ∈ (orderOf σ).divisors,
          ((ArithmeticFunction.moebius (orderOf σ / f)) * (f : ℤ) : ℝ) *
            ((if ℓ ∈ S₀ then 0 else
              (degOneCount (E f : IntermediateField ℚ L) ℓ : ℝ)) * (ℓ : ℝ) ^ (-s))
          = (((∑ f ∈ (orderOf σ).divisors,
              (ArithmeticFunction.moebius (orderOf σ / f)) * ((f : ℤ) *
                (degOneCount (E f : IntermediateField ℚ L) ℓ : ℤ)) : ℤ)) : ℝ)
              * (ℓ : ℝ) ^ (-s) := by
        rw [Int.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [if_neg hℓS₀]
        push_cast
        ring
      rw [h2, h, Int.cast_zero, zero_mul]

  have hO : (fun s : ℝ => (∑ f ∈ (orderOf σ).divisors,
      ((ArithmeticFunction.moebius (orderOf σ / f)) * (f : ℤ) : ℝ) * T f s) + (c : ℝ) *
        Real.log (s - 1)) =O[𝓝[>] 1] (fun _ => (1 : ℝ)) := by
    have hsum : ∀ s : ℝ, (∑ f ∈ (orderOf σ).divisors,
        ((ArithmeticFunction.moebius (orderOf σ / f)) * (f : ℤ) : ℝ) * T f s) + (c : ℝ) *
          Real.log (s - 1)
        = ∑ f ∈ (orderOf σ).divisors,
            ((ArithmeticFunction.moebius (orderOf σ / f)) * (f : ℤ) : ℝ) *
              (T f s + Real.log (s - 1)) := by
      intro s
      rw [hc]
      push_cast
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    refine (Asymptotics.IsBigO.sum fun f _ => ?_).congr'
      (Eventually.of_forall fun s => by rw [Finset.sum_apply]; exact (hsum s).symm) EventuallyEq.rfl
    exact ((hL (Subgroup.zpowers (σ ^ (orderOf σ / f))) S₀).2).const_mul_left _
  have hO2 : (fun s : ℝ => (c : ℝ) * Real.log (s - 1)) =O[𝓝[>] 1] (fun _ => (1 : ℝ)) := by
    refine hO.congr' ?_ EventuallyEq.rfl
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Set.mem_Ioi] at hs
    rw [hFzero s hs, zero_add]
  have hO3 : (fun s : ℝ => Real.log (s - 1)) =O[𝓝[>] 1] (fun _ => (1 : ℝ)) := by
    have hcne : (c : ℝ) ≠ 0 := by exact_mod_cast hcpos.ne'
    refine (hO2.const_mul_left (c : ℝ)⁻¹).congr'
      (Eventually.of_forall fun s => ?_) EventuallyEq.rfl
    show ((c : ℝ))⁻¹ * ((c : ℝ) * Real.log (s - 1)) = Real.log (s - 1)
    rw [← mul_assoc, inv_mul_cancel₀ hcne, one_mul]
  exact not_isBigO_one_of_tendsto_atBot tendsto_log_sub_one hO3

end

section

open NumberField

private theorem FrobeniusDensity.statement (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L] :
    FrobeniusDensity.Statement L :=
  FrobeniusDensity.statement_of_degOneAsymptotic L (FrobeniusDensity.degOneAsymptotic L)

end

open NumberField Ideal FrobeniusDensity

namespace CharacterPower

private lemma trace_step {R : Type} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) (n : ℕ) :
    (A ^ (n + 2)).trace = A.trace * (A ^ (n + 1)).trace - A.det * (A ^ n).trace := by
  have sq : A ^ 2 = A.trace • A - A.det • (1 : Matrix (Fin 2) (Fin 2) R) := by
    ext i j
    simp only [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace_fin_two,
      Matrix.det_fin_two, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  have step : A ^ (n + 2) = A.trace • A ^ (n + 1) - A.det • A ^ n := by
    rw [pow_add, sq, Matrix.mul_sub, mul_smul_comm, mul_smul_comm, mul_one, ← pow_succ]
  rw [step, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]

private lemma powers {R : Type} [CommRing R] (A B : Matrix (Fin 2) (Fin 2) R)
    (ht : A.trace = B.trace) (hd : A.det = B.det) (n : ℕ) :
    (A ^ n).trace = (B ^ n).trace := by
  suffices (A ^ n).trace = (B ^ n).trace ∧
      (A ^ (n + 1)).trace = (B ^ (n + 1)).trace from this.1
  induction n with
  | zero => simp [ht]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change (A ^ (n + 2)).trace = (B ^ (n + 2)).trace
    rw [trace_step A n, trace_step B n, ht, hd, ih.2, ih.1]

private lemma trace_conj {G R : Type} [Group G] [CommRing R]
    (ρ : G →* Matrix (Fin 2) (Fin 2) R) {x y : G} (h : IsConj x y) :
    (ρ x).trace = (ρ y).trace := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  rw [map_mul, map_mul, Matrix.trace_mul_cycle, ← map_mul, inv_mul_cancel, map_one, one_mul]

theorem recover (G R : Type) [Group G] [Finite G] [CommRing R]
    (ρ τ : G →* Matrix (Fin 2) (Fin 2) R) (S : Set G)
    (hd : ∀ x : G, ∃ y ∈ S, ∃ k : ℕ, k.Coprime (orderOf x) ∧ IsConj (x ^ k) y)
    (he : ∀ y ∈ S, (ρ y).trace = (τ y).trace ∧ (ρ y).det = (τ y).det) :
    ∀ x : G, (ρ x).trace = (τ x).trace := by
  intro x
  obtain ⟨y, hy, k, hk, hc⟩ := hd x
  obtain ⟨n, hn⟩ := exists_pow_eq_self_of_coprime hk
  have h := hc.pow n
  rw [hn] at h
  obtain ⟨ht, hdet⟩ := he y hy
  rw [trace_conj ρ h, trace_conj τ h, map_pow, map_pow]
  exact powers _ _ ht hdet n

end CharacterPower

/-!
# Inertia and two-dimensional traces

If one action kills an element i, the difference A = ρ i − 1 is orthogonal
to every ρ g under the trace pairing. Polarising the two-dimensional
Cayley–Hamilton identity shows that the kernel of A is invariant. In odd
characteristic A also has square zero, so irreducibility over the original
field already suffices.
-/

namespace TraceInertia

variable {G K : Type} [Group G] [Field K]

private lemma polar {A B : Matrix (Fin 2) (Fin 2) K}
    (ha : A.trace = 0) (hba : (B * A).trace = 0) :
    A * B + B * A = B.trace • A := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at ha hba
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two]
  have two (k : Fin 2) : k = 0 ∨ k = 1 := by omega
  rcases two i with rfl | rfl <;> rcases two j with rfl | rfl
  · linear_combination hba - B 1 1 * ha
  · linear_combination B 0 1 * ha
  · linear_combination B 1 0 * ha
  · linear_combination hba - B 0 0 * ha

private lemma orthogonal (ρ τ : G →* Matrix (Fin 2) (Fin 2) K)
    (he : ∀ g : G, (ρ g).trace = (τ g).trace) (i : G) (hi : τ i = 1) (g : G) :
    (ρ g * (ρ i - 1)).trace = 0 := by
  rw [Matrix.mul_sub, mul_one, Matrix.trace_sub, ← map_mul, he, he, map_mul, hi,
    mul_one, sub_self]

private lemma stable (ρ : G →* Matrix (Fin 2) (Fin 2) K)
    {A : Matrix (Fin 2) (Fin 2) K} (hz : ∀ g : G, (ρ g * A).trace = 0)
    (g : G) (v : Fin 2 → K) (hv : v ∈ LinearMap.ker (Matrix.toLin' A)) :
    (ρ g).mulVec v ∈ LinearMap.ker (Matrix.toLin' A) := by
  have ha : A.trace = 0 := by simpa only [map_one, one_mul] using hz 1
  change A.mulVec v = 0 at hv
  change A.mulVec ((ρ g).mulVec v) = 0
  rw [Matrix.mulVec_mulVec, eq_sub_of_add_eq (polar ha (hz g)), Matrix.sub_mulVec,
    Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, smul_zero, sub_self]

/-- Equal traces imply unipotent inertia even for a reducible first action. -/
theorem unipotent (ρ τ : G →* Matrix (Fin 2) (Fin 2) K) (h2 : (2 : K) ≠ 0)
    (he : ∀ g : G, (ρ g).trace = (τ g).trace) (i : G) (hi : τ i = 1) :
    (ρ i - 1) ^ 2 = 0 := by
  have hz := orthogonal ρ τ he i hi
  have ha : (ρ i - 1).trace = 0 := by simpa only [map_one, one_mul] using hz 1
  have haa : ((ρ i - 1) * (ρ i - 1)).trace = 0 := by
    rw [Matrix.sub_mul, one_mul, Matrix.trace_sub, hz, ha, sub_self]
  have hp := polar ha haa
  rw [ha, zero_smul, ← two_smul K] at hp
  rw [pow_two]
  exact (smul_eq_zero_iff_right h2).mp hp

/-- Transfer trivial inertia to the full irreducible plane. -/
theorem transfer (ρ τ : G →* Matrix (Fin 2) (Fin 2) K) (h2 : (2 : K) ≠ 0)
    (hirr : ∀ W : Submodule K (Fin 2 → K),
      (∀ (g : G) (v : Fin 2 → K), v ∈ W → (ρ g).mulVec v ∈ W) → W = ⊥ ∨ W = ⊤)
    (he : ∀ g : G, (ρ g).trace = (τ g).trace) (i : G) (hi : τ i = 1) :
    ρ i = 1 := by
  apply sub_eq_zero.mp
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [Matrix.zero_mulVec]
  rcases hirr _ (stable ρ (orthogonal ρ τ he i hi)) with hb | ht
  · have hv : (ρ i - 1).mulVec v ∈ LinearMap.ker (Matrix.toLin' (ρ i - 1)) := by
      change (ρ i - 1).mulVec ((ρ i - 1).mulVec v) = 0
      rw [Matrix.mulVec_mulVec, ← pow_two, unipotent ρ τ h2 he i hi, Matrix.zero_mulVec]
    rw [hb] at hv
    exact (Submodule.mem_bot K).mp hv
  · change v ∈ LinearMap.ker (Matrix.toLin' (ρ i - 1))
    rw [ht]
    exact Submodule.mem_top

end TraceInertia

set_option maxHeartbeats 650000 in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1.H3 := by
  intro L _ _ _ l _ hl ρ τ hirr B he
  let G := L ≃ₐ[ℚ] L
  let S : Set G := {g | (ρ g).trace = (τ g).trace ∧ (ρ g).det = (τ g).det}
  have hd (x : G) : ∃ y ∈ S, ∃ k : ℕ, k.Coprime (orderOf x) ∧ IsConj (x ^ k) y := by
    obtain ⟨q, hS, hq, hf⟩ := FrobeniusDensity.statement L x (Finset.range (B + 1))
    letI : Fact q.Prime := ⟨hq⟩
    obtain ⟨⟨Q, hQ, hqQ⟩⟩ := Ideal.nonempty_primesOver (S := 𝓞 L) (ratPrimeIdeal q)
    haveI fin : Finite (𝓞 L ⧸ Q) :=
      finite_quotient_of_ne_bot (ne_bot_of_liesOver_ratPrimeIdeal hq)
    have hb : B < q := by rw [Finset.mem_range] at hS; omega
    exact ⟨arithFrobAt ℤ G Q, he q hq hb Q hQ hqQ fin, hf Q hQ hqQ fin⟩
  have htwo : (2 : ZMod l) ≠ 0 := by
    have h : ((2 : ℕ) : ZMod l) ≠ 0 :=
      fun h => (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hl)
        ((ZMod.natCast_eq_zero_iff 2 l).mp h)
    exact_mod_cast h
  have alltraces := CharacterPower.recover G (ZMod l) ρ τ S hd (fun _ h => h)
  exact ⟨alltraces, TraceInertia.transfer ρ τ htwo hirr alltraces⟩
