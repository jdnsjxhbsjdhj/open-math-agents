import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# Euler products for bounded characters of ideals

Group the norm series by fibres and use the linear asymptotic for the
number of ideals. To recover the Euler product, remove multiples of
one prime at a time. The sieved sums converge to the term at the unit
ideal by dominated convergence.
-/

namespace IdealSeries

open Filter NumberField UniqueFactorizationMonoid
open scoped Classical Topology nonZeroDivisors
noncomputable section

lemma hecke_sum (K : Type) [Field K] [NumberField K] (s : ℝ) (hs : 1 < s) :
    Summable (fun I : (Ideal (𝓞 K))⁰ => (Ideal.absNorm I.1 : ℝ) ^ (-s)) := by
  let C := fun n : ℕ => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℝ)
  have hC (n : ℕ) : 0 ≤ C n := Nat.cast_nonneg _
  have hlim : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, C k) / (n : ℝ)) atTop
      (𝓝 (dedekindZeta_residue K)) := by
    refine ((NumberField.Ideal.tendsto_norm_le_div_atTop₀ K).comp
      tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [C, Function.comp_apply, Nat.cast_le, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Finset.Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by
        simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc n.zero_le,
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have hL : LSeriesSummable (fun n => (C n : ℂ)) (s : ℂ) := by
    refine LSeriesSummable_of_sum_norm_bigO_and_nonneg ?_ hC zero_le_one hs
    exact Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
      (a := dedekindZeta_residue K) (by simpa using hlim)
  unfold LSeriesSummable at hL
  let F := fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ) ^ (-s)
  have hF : Summable F := by
    refine (summable_partition (f := F)
      (s := fun n : ℕ => {I : Ideal (𝓞 K) | Ideal.absNorm I = n})
      (fun I => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (fun I => ⟨Ideal.absNorm I, rfl, fun _ hn => Eq.symm hn⟩)).2 ⟨?_, ?_⟩
    · intro n
      letI : Finite {I : Ideal (𝓞 K) | Ideal.absNorm I = n} :=
        Ideal.finite_setOfPred_absNorm_eq n
      exact Summable.of_finite
    · refine hL.norm.congr fun n => ?_
      letI : Finite {I : Ideal (𝓞 K) | Ideal.absNorm I = n} :=
        Ideal.finite_setOfPred_absNorm_eq n
      trans (∑' _ : {I : Ideal (𝓞 K) // Ideal.absNorm I = n}, (n : ℝ) ^ (-s))
      · rw [LSeries.norm_term_eq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hC n),
          Complex.ofReal_re, tsum_const, nsmul_eq_mul, Real.rpow_neg (Nat.cast_nonneg n)]
        by_cases hn : n = 0
        · simp [hn, Real.zero_rpow (show s ≠ 0 from (zero_lt_one.trans hs).ne')]
        · simp only [if_neg hn, div_eq_mul_inv, C]
      · refine tsum_congr fun I => ?_
        change (n : ℝ) ^ (-s) = (Ideal.absNorm I.1 : ℝ) ^ (-s)
        rw [I.2]
  exact hF.subtype (fun I => I ∈ (Ideal (𝓞 K))⁰)

private def he_sieve {K : Type} [Field K] [NumberField K] (g : Ideal (𝓞 K) → ℂ)
    (S : Finset {P : Ideal (𝓞 K) // P.IsMaximal}) (I : (Ideal (𝓞 K))⁰) : ℂ :=
  if ∀ P ∈ S, ¬ I.1 ≤ P.1 then g I.1 else 0

private lemma he_bound {K : Type} [Field K] [NumberField K] (g : Ideal (𝓞 K) → ℂ)
    (S : Finset {P : Ideal (𝓞 K) // P.IsMaximal}) (I : (Ideal (𝓞 K))⁰) :
    ‖he_sieve g S I‖ ≤ ‖g I.1‖ := by
  unfold he_sieve
  split
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

private lemma he_insert {K : Type} [Field K] [NumberField K] (g : Ideal (𝓞 K) → ℂ)
    (hm : ∀ I J, g (I * J) = g I * g J)
    (hs : Summable (fun I : (Ideal (𝓞 K))⁰ => g I.1))
    (S : Finset {P : Ideal (𝓞 K) // P.IsMaximal})
    (P : {P : Ideal (𝓞 K) // P.IsMaximal}) (hP : P ∉ S) :
    (∑' I, he_sieve g (insert P S) I) = (1 - g P.1) * (∑' I, he_sieve g S I) := by
  haveI : P.1.IsMaximal := P.2
  have hP0 : P.1 ≠ 0 := Ideal.IsMaximal.ne_bot_of_isIntegral_int P.1
  let t : (Ideal (𝓞 K))⁰ → (Ideal (𝓞 K))⁰ :=
    fun I => ⟨P.1 * I.1, mem_nonZeroDivisors_iff_ne_zero.mpr
      (mul_ne_zero hP0 (nonZeroDivisors.coe_ne_zero I))⟩
  have ht : Function.Injective t := by
    intro I J h
    apply Subtype.ext
    exact mul_left_cancel₀ hP0 (congrArg (fun X : (Ideal (𝓞 K))⁰ => X.1) h)
  let f := fun I : (Ideal (𝓞 K))⁰ => he_sieve g S I - he_sieve g (insert P S) I
  have hreindex : (∑' I, f (t I)) = ∑' I, f I := by
    apply ht.tsum_eq (f := f)
    intro I hi
    change f I ≠ 0 at hi
    have hle : I.1 ≤ P.1 := by
      by_contra hn
      apply hi
      simp only [f, he_sieve, Finset.forall_mem_insert, hn, not_false_eq_true,
        true_and, sub_self]
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr hle
    have hJ0 : J ≠ 0 := by
      intro he
      apply nonZeroDivisors.coe_ne_zero I
      rw [hJ, he, mul_zero]
    exact ⟨⟨J, mem_nonZeroDivisors_iff_ne_zero.mpr hJ0⟩, Subtype.ext hJ.symm⟩
  have hcomp (I : (Ideal (𝓞 K))⁰) : f (t I) = g P.1 * he_sieve g S I := by
    have hbad : ¬ ∀ Q ∈ insert P S, ¬ (t I).1 ≤ Q.1 := by
      intro h
      exact h P (Finset.mem_insert_self _ _) Ideal.mul_le_left
    have hgood : (∀ Q ∈ S, ¬ (t I).1 ≤ Q.1) ↔ ∀ Q ∈ S, ¬ I.1 ≤ Q.1 := by
      constructor
      · intro h Q hQ hle
        exact h Q hQ (Ideal.mul_le_right.trans hle)
      · intro h Q hQ hle
        change P.1 * I.1 ≤ Q.1 at hle
        rcases Q.2.isPrime.mul_le.mp hle with hle' | hle'
        · have he : P = Q := Subtype.ext (P.2.eq_of_le Q.2.ne_top hle')
          exact hP (he.symm ▸ hQ)
        · exact h Q hQ hle'
    simp only [f, he_sieve, if_neg hbad, sub_zero, hgood]
    split
    · exact hm _ _
    · rw [mul_zero]
  have hsum (T : Finset {Q : Ideal (𝓞 K) // Q.IsMaximal}) : Summable (he_sieve g T) :=
    Summable.of_norm_bounded (summable_norm_iff.mpr hs) (he_bound g T)
  have he : (∑' I, he_sieve g S I) - (∑' I, he_sieve g (insert P S) I) =
      g P.1 * (∑' I, he_sieve g S I) := by
    rw [← (hsum S).tsum_sub (hsum (insert P S)), ← tsum_mul_left]
    exact hreindex.symm.trans (tsum_congr hcomp)
  linear_combination -he

private lemma he_limit {K : Type} [Field K] [NumberField K] (g : Ideal (𝓞 K) → ℂ)
    (h1 : g 1 = 1) (hs : Summable (fun I : (Ideal (𝓞 K))⁰ => g I.1)) :
    Tendsto (fun S => ∑' I, he_sieve g S I) atTop (𝓝 1) := by
  let F := fun I : (Ideal (𝓞 K))⁰ => if I = 1 then (1 : ℂ) else 0
  have hF : (∑' I, F I) = 1 := by simp [F]
  rw [← hF]
  refine tendsto_tsum_of_dominated_convergence (f := he_sieve g) (g := F)
    (summable_norm_iff.mpr hs) ?_ (Eventually.of_forall (he_bound g))
  intro I
  apply tendsto_const_nhds.congr'
  by_cases hi : I = 1
  · subst I
    refine Eventually.of_forall fun S => ?_
    have hone : ∀ P ∈ S, ¬ (1 : (Ideal (𝓞 K))⁰).1 ≤ P.1 := by
      intro P _ h
      change (1 : Ideal (𝓞 K)) ≤ P.1 at h
      rw [Ideal.one_eq_top] at h
      exact P.2.ne_top (top_unique h)
    change F 1 = he_sieve g S 1
    rw [he_sieve, if_pos hone]
    simpa only [F, if_pos rfl] using! h1.symm
  · have htop : I.1 ≠ ⊤ := by
      intro h
      apply hi
      apply Subtype.ext
      exact h.trans Ideal.one_eq_top.symm
    obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal I.1 htop
    let Q : {P : Ideal (𝓞 K) // P.IsMaximal} := ⟨P, hP⟩
    filter_upwards [eventually_finset_mem_atTop Q] with S hS
    have hbad : ¬ ∀ R ∈ S, ¬ I.1 ≤ R.1 := fun h => h Q hS hle
    simp only [F, if_neg hi, he_sieve, if_neg hbad]

lemma hecke_euler (K : Type) [Field K] [NumberField K] (g : Ideal (𝓞 K) → ℂ)
    (h1 : g 1 = 1) (hm : ∀ I J, g (I * J) = g I * g J)
    (hs : Summable (fun I : (Ideal (𝓞 K))⁰ => g I.1)) :
    ∃ E : ℂ, HasProd (fun P : {P : Ideal (𝓞 K) // P.IsMaximal} => 1 - g P.1) E ∧
      (∑' I : (Ideal (𝓞 K))⁰, g I.1) * E = 1 := by
  let z := ∑' I : (Ideal (𝓞 K))⁰, g I.1
  let W := fun S : Finset {P : Ideal (𝓞 K) // P.IsMaximal} => ∏ P ∈ S, (1 - g P.1)
  have hprod (S : Finset {P : Ideal (𝓞 K) // P.IsMaximal}) :
      (∑' I, he_sieve g S I) = z * W S := by
    induction S using Finset.induction_on with
    | empty => simp [he_sieve, z, W]
    | @insert P S hP ih =>
      rw [he_insert g hm hs S P hP, ih]
      unfold W
      rw [Finset.prod_insert hP]
      ring
  have hl : Tendsto (fun S => z * W S) atTop (𝓝 1) :=
    (he_limit g h1 hs).congr' (Eventually.of_forall hprod)
  have hz : z ≠ 0 := by
    intro h
    have hzero : Tendsto (fun S => z * W S) atTop (𝓝 0) := by
      simp only [h, zero_mul]
      exact tendsto_const_nhds
    exact zero_ne_one (tendsto_nhds_unique hzero hl)
  refine ⟨z⁻¹, ?_, mul_inv_cancel₀ hz⟩
  change Tendsto W atTop (𝓝 z⁻¹)
  simpa only [← mul_assoc, inv_mul_cancel₀ hz, one_mul, mul_one] using hl.const_mul z⁻¹

theorem hecke_euler_product : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro K _ _
  refine ⟨hecke_sum K, ?_⟩
  intro χ hχ1 hm hb s hs
  let g (I : Ideal (𝓞 K)) := χ I * (((Ideal.absNorm I : ℝ) ^ (-s) : ℝ) : ℂ)
  have h1 : g 1 = 1 := by
    simp only [g, hχ1, map_one, Nat.cast_one, Real.one_rpow, Complex.ofReal_one, mul_one]
  have hg (I J : Ideal (𝓞 K)) : g (I*J) = g I * g J := by
    dsimp only [g]
    rw [hm, map_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity),
      Complex.ofReal_mul, mul_mul_mul_comm]
  have hsum : Summable (fun I : (Ideal (𝓞 K))⁰ => g I.1) := by
    refine Summable.of_norm_bounded (hecke_sum K s hs) ?_
    intro I
    dsimp only [g]
    rw [norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
    exact mul_le_of_le_one_left (by positivity) (hb _)
  exact hecke_euler K g h1 hg hsum

end

end IdealSeries

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := IdealSeries.hecke_euler_product
