import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# Weak Frobenius in a cyclotomic compositum

For each subgroup H, count the primes with Frobenius in H. Weight a
prime over p by its absolute residue degree times p^(-s). Over a
degree-one prime of the fixed field the sum of these degrees is |H|,
after excluding primes dividing the discriminant. The other fibres
contribute zero.

The pole of the Dedekind zeta function therefore gives a logarithmic
term with coefficient |H|. Inclusion and exclusion over the proper
cyclic subgroups leaves the number of generators of a prescribed cyclic
subgroup as coefficient. In particular a generator occurs outside any
given finite list of primes.

Choose a cyclotomic field meeting the given number field in maximal
degree. Cyclotomic fields of coprime conductor are then linearly
disjoint from the given field. Apply the preceding result to the
automorphism of the compositum supplied by the tensor product.
-/

namespace WeakFrobenius

open Filter NumberField
open scoped Classical Topology nonZeroDivisors
noncomputable section

open UniqueFactorizationMonoid

/-! ## Prime ideals of higher residue degree -/

abbrev RP (K : Type) [Field K] [NumberField K] := {P : Ideal (𝓞 K) // P.IsMaximal}
abbrev rn {K : Type} [Field K] [NumberField K] (P : RP K) := Ideal.absNorm P.1

lemma ray_norm_ge {K : Type} [Field K] [NumberField K] (P : RP K) : 2 ≤ rn P := by
  haveI : P.1.IsMaximal := P.2
  obtain ⟨p,n,hn,_,hp,he⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.1
  change 2 ≤ Ideal.absNorm P.1
  rw [he]
  exact hp.two_le.trans (Nat.le_self_pow hn.ne' p)

lemma ray_pos {K : Type} [Field K] [NumberField K] (P : RP K) : 0 < rn P :=
  Nat.lt_of_lt_of_le (by decide) (ray_norm_ge P)

private lemma ray_fiber_prime {K : Type} [Field K] [NumberField K] (P : RP K) :
    ∃ p : ℕ, p.Prime ∧ (p : 𝓞 K) ∈ P.1 ∧ p ≤ rn P ∧
      (¬ (rn P).Prime → p ^ 2 ≤ rn P) := by
  letI : P.1.IsMaximal := P.2
  obtain ⟨p, e, he, hmem, hp, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.1
  change rn P = p ^ e at hnorm
  refine ⟨p, hp, hmem, ?_, ?_⟩
  · rw [hnorm]
    exact Nat.le_self_pow he.ne' p
  · intro hn
    have he1 : e ≠ 1 := by
      intro heq
      apply hn
      rwa [hnorm, heq, pow_one]
    rw [hnorm]
    exact Nat.pow_le_pow_right hp.pos (by omega)

-- A product of distinct maximal ideals containing p divides the principal ideal (p).
private lemma ray_fiber_size {K : Type} [Field K] [NumberField K]
    (v : Finset (RP K)) (p : ℕ) (hp : p.Prime)
    (hm : ∀ P ∈ v, (p : 𝓞 K) ∈ P.1) (hl : ∀ P ∈ v, p ≤ rn P) :
    v.card ≤ Module.finrank ℤ (𝓞 K) := by
  have hd : (∏ P ∈ v, P.1) ∣ Ideal.span {(p : 𝓞 K)} := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro P _ Q _ hne
      letI : P.1.IsMaximal := P.2
      letI : Q.1.IsMaximal := Q.2
      exact Ideal.isCoprime_of_isMaximal (fun he => hne (Subtype.ext he))
    · intro P hP
      exact Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr (hm P hP))
  have hn := map_dvd Ideal.absNorm hd
  rw [map_prod, Ideal.absNorm_span_natCast] at hn
  apply (Nat.pow_le_pow_iff_right hp.one_lt).mp
  calc
    p ^ v.card = ∏ _P ∈ v, p := by rw [Finset.prod_const]
    _ ≤ ∏ P ∈ v, rn P := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) hl
    _ ≤ p ^ Module.finrank ℤ (𝓞 K) := Nat.le_of_dvd (pow_pos hp.pos _) hn

private lemma ray_fiber_majorant {K : Type} [Field K] [NumberField K]
    (f : RP K → ℝ) (g : ℕ → ℝ) (hf : ∀ P, 0 ≤ f P) (hg : ∀ n, 0 ≤ g n)
    (hs : Summable g)
    (hbound : ∀ (P : RP K) (p : ℕ), p.Prime → p ≤ rn P →
      (¬ (rn P).Prime → p ^ 2 ≤ rn P) → f P ≤ g p) : Summable f := by
  choose p hp using ray_fiber_prime (K := K)
  let d := Module.finrank ℤ (𝓞 K)
  refine summable_of_sum_le (c := ∑' n : ℕ, (d : ℝ) * g n) hf ?_
  intro u
  have hu : ∀ P ∈ u, p P ∈ u.image p := fun _ hP => Finset.mem_image_of_mem p hP
  rw [← Finset.sum_fiberwise_of_maps_to hu f]
  refine le_trans (Finset.sum_le_sum ?_) ((hs.mul_left (d : ℝ)).sum_le_tsum
    (u.image p) (fun n _ => mul_nonneg (Nat.cast_nonneg _) (hg n)))
  intro q hq
  obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hq
  let v := u.filter fun P => p P = p Q
  have he (P : RP K) (hP : P ∈ v) : p P = p Q := (Finset.mem_filter.mp hP).2
  have hv : v.card ≤ d := by
    refine ray_fiber_size v (p Q) (hp Q).1 ?_ ?_
    · intro P hP
      rw [← he P hP]
      exact (hp P).2.1
    · intro P hP
      rw [← he P hP]
      exact (hp P).2.2.1
  calc
    ∑ P ∈ v, f P ≤ ∑ _P ∈ v, g (p Q) := by
      refine Finset.sum_le_sum fun P hP => ?_
      rw [← he P hP]
      exact hbound P (p P) (hp P).1 (hp P).2.2.1 (hp P).2.2.2
    _ = (v.card : ℝ) * g (p Q) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (d : ℝ) * g (p Q) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hv) (hg _)

lemma ray_ps (K : Type) [Field K] [NumberField K] (s : ℝ) (hs : 1 < s) :
    Summable (fun P : RP K => (rn P : ℝ) ^ (-s)) := by
  refine ray_fiber_majorant (K := K) (fun P => (rn P : ℝ) ^ (-s))
    (fun n : ℕ => (n : ℝ) ^ (-s))
    (fun _ => by positivity) (fun _ => by positivity)
    (Real.summable_nat_rpow.mpr (neg_lt_neg hs)) ?_
  intro P p hp hl _
  exact Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr hp.pos) (Nat.cast_le.mpr hl)
    (neg_nonpos.mpr (zero_le_one.trans hs.le))

lemma ray_composite (K : Type) [Field K] [NumberField K] :
    Summable (fun P : RP K => if (rn P).Prime then (0 : ℝ) else (rn P : ℝ)⁻¹) := by
  refine ray_fiber_majorant (K := K)
    (fun P => if (rn P).Prime then (0 : ℝ) else (rn P : ℝ)⁻¹)
    (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹)
    ?_ (fun _ => by positivity) (Real.summable_nat_pow_inv.mpr (by decide)) ?_
  · intro P
    split
    · exact le_rfl
    · positivity
  · intro P p hp _ hs
    by_cases h : (rn P).Prime
    · rw [if_pos h]
      positivity
    · rw [if_neg h]
      exact inv_anti₀ (pow_pos (Nat.cast_pos.mpr hp.pos) 2) (by exact_mod_cast hs h)

private lemma rayPfinite (K : Type) [Field K] [NumberField K] (X : ℕ) :
    {P : RP K | rn P ≤ X}.Finite :=
  (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) X).preimage
    (show Function.Injective (fun P : RP K => P.1) from Subtype.val_injective).injOn

lemma ray_exclusions (K : Type) [Field K] [NumberField K] (f : Ideal (𝓞 K))
    (hf : f ≠ ⊥) (m : ℕ) (hm : m ≠ 0) :
    Summable (fun P : RP K =>
      if (rn P).Prime ∧ ¬ rn P ∣ m ∧ IsCoprime P.1 f then (0 : ℝ) else (rn P : ℝ)⁻¹) := by
  let X := max m (Ideal.absNorm f)
  let e : RP K → ℝ := fun P => if rn P ≤ X then (rn P : ℝ)⁻¹ else 0
  have he : Summable e := by
    apply summable_of_ne_finset_zero (s := (rayPfinite K X).toFinset)
    intro P hP
    exact if_neg (fun h => hP ((rayPfinite K X).mem_toFinset.mpr h))
  refine Summable.of_nonneg_of_le ?_ ?_ ((ray_composite K).add he)
  · intro P
    split <;> positivity
  intro P
  have he' : 0 ≤ e P := by dsimp [e]; split <;> positivity
  have hP : 0 ≤ (rn P : ℝ)⁻¹ := by positivity
  by_cases hp : (rn P).Prime
  · rw [if_pos hp, zero_add]
    split
    · exact he'
    rename_i hn
    have hx : rn P ≤ X := by
      by_cases hd : rn P ∣ m
      · exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hd).trans (le_max_left _ _)
      have hnc : ¬ IsCoprime P.1 f := fun hc => hn ⟨hp,hd,hc⟩
      have hle : f ≤ P.1 := by
        by_contra h
        apply hnc
        apply Ideal.isCoprime_iff_sup_eq.mpr
        exact (Ideal.isMaximal_def.mp P.2).2 _ (lt_of_le_of_ne le_sup_left (fun e => h (le_sup_right.trans e.ge)))
      have hnorm : 0 < Ideal.absNorm f := Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hf)
      exact (Nat.le_of_dvd hnorm (Ideal.absNorm_dvd_absNorm_of_le hle)).trans (le_max_right _ _)
    exact le_of_eq (if_pos hx).symm
  · simp only [hp, false_and, if_false]
    exact le_add_of_nonneg_right he'

/-! ## Euler product and the logarithmic term -/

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

lemma wf_zeta (K : Type) [Field K] [NumberField K] (s : ℝ) (hs : 1 < s) :
    dedekindZeta K s * (∏' P : RP K, (1 - (((rn P : ℝ) ^ (-s) : ℝ) : ℂ))) = 1 := by
  let g (I : Ideal (𝓞 K)) := (((Ideal.absNorm I : ℝ) ^ (-s) : ℝ) : ℂ)
  have h1 : g 1 = 1 := by simp [g]
  have hm (I J : Ideal (𝓞 K)) : g (I*J) = g I * g J := by
    simp only [g, map_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      Complex.ofReal_mul]
  have hsum : Summable (fun I : (Ideal (𝓞 K))⁰ => g I.1) :=
    (Complex.ofRealCLM.hasSum (hecke_sum K s hs).hasSum).summable
  obtain ⟨E, hE, he⟩ := hecke_euler K g h1 hm hsum
  have h0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hs).ne'
  have hn : Function.support g ⊆ (↑(Ideal (𝓞 K))⁰ : Set (Ideal (𝓞 K))) := by
    intro I hi
    apply mem_nonZeroDivisors_iff_ne_zero.mpr
    rintro rfl
    exact hi (by simp [g, Real.zero_rpow (show -s ≠ 0 by linarith)])
  have hfull : HasSum g (∑' I : (Ideal (𝓞 K))⁰, g I.1) :=
    (hasSum_subtype_iff_of_support_subset hn).mp hsum.hasSum
  have hz : dedekindZeta K s = (∑' I : (Ideal (𝓞 K))⁰, g I.1) := by
    refine Eq.trans ?_ (hfull.tsum_fiberwise Ideal.absNorm).tsum_eq
    unfold dedekindZeta LSeries
    refine tsum_congr fun n => ?_
    let T := {I : Ideal (𝓞 K) // Ideal.absNorm I = n}
    let : Finite T := Ideal.finite_setOfPred_absNorm_eq n
    trans ∑' _I : T, (((n : ℝ)^(-s) : ℝ) : ℂ)
    · rw [LSeries.term_of_ne_zero' h0, tsum_const, nsmul_eq_mul, Complex.ofReal_cpow
        (Nat.cast_nonneg n), Complex.ofReal_neg, Complex.cpow_neg, Complex.ofReal_natCast,
        div_eq_mul_inv]
    · refine tsum_congr fun I => ?_
      unfold g
      rw [I.2]
  rw [hz]
  change _ * (∏' P : RP K, (1 - g P.1)) = 1
  exact (congrArg ((∑' I : (Ideal (𝓞 K))⁰, g I.1) * ·) hE.tprod_eq).trans he

lemma ray_neg_log (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) :
    ‖-Complex.log (1 - z) - z‖ ≤ 2 * ‖z‖ ^ 2 := by
  have hn : ‖-z‖ < 1 := by
    rw [norm_neg]
    exact hz.trans_lt one_half_lt_one
  have hb := Complex.norm_log_one_add_sub_self_le hn
  rw [norm_neg] at hb
  have hi : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (show 0 < 1 - ‖z‖ by linarith)]
    linarith
  have he : -Complex.log (1 - z) - z = -(Complex.log (1 + -z) - -z) := by
    rw [sub_eq_add_neg (1 : ℂ) z]
    ring
  rw [he, norm_neg]
  calc
    _ ≤ ‖z‖ ^ 2 * (1 - ‖z‖)⁻¹ / 2 := hb
    _ ≤ ‖z‖ ^ 2 * 2 / 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hi (sq_nonneg _)) (by norm_num)
    _ = ‖z‖ ^ 2 := by ring
    _ ≤ 2 * ‖z‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by norm_num)

lemma ray_log_cont (z : ℂ) (hz : ‖z‖ ≤ 1 / 2) :
    ContinuousAt Complex.log (1 - z) := by
  apply continuousAt_clog
  rw [sub_eq_add_neg]
  apply Complex.mem_slitPlane_of_norm_lt_one
  rw [norm_neg]
  exact hz.trans_lt one_half_lt_one

lemma wf_prime_log (K : Type) [Field K] [NumberField K] :
    ∃ c : ℝ, Tendsto (fun s : ℝ => (∑' P : RP K, (rn P : ℝ) ^ (-s)) + Real.log (s-1))
      (𝓝[>] 1) (𝓝 c) := by
  let ι := RP K
  let q : ι → ℕ := rn
  let χ : ι → ℂ := fun _ => 1
  have hχ (i : ι) : ‖χ i‖ ≤ 1 := (norm_one (α := ℂ)).le
  have hq (i : ι) : 2 ≤ q i := ray_norm_ge i
  have hs := ray_ps K
  let z : ι → ℝ → ℂ := fun i s => χ i * (((q i : ℝ)^(-s) : ℝ) : ℂ)
  let L : ι → ℝ → ℂ := fun i s => Complex.log (1-z i s)
  let R : ι → ℝ → ℂ := fun i s => -L i s - z i s
  have h2 (i : ι) : 2 ≤ (q i : ℝ) := by exact_mod_cast hq i
  have hp (i : ι) : 0 < (q i : ℝ) := lt_of_lt_of_le (by norm_num) (h2 i)
  have hz (i : ι) (s t : ℝ) (h : t ≤ s) : ‖z i s‖ ≤ (q i : ℝ) ^ (-t) := by
    dsimp [z]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.rpow_nonneg (hp i).le _)]
    exact (mul_le_of_le_one_left (by positivity) (hχ i)).trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_two.trans (h2 i)) (neg_le_neg h))
  have hhalf (i : ι) (s : ℝ) (h : 1 ≤ s) : ‖z i s‖ ≤ 1/2 := by
    refine (hz i s 1 h).trans ?_
    rw [Real.rpow_neg_one,one_div]
    exact inv_anti₀ (by norm_num) (h2 i)
  have hzc (i : ι) : Continuous (z i) := by
    dsimp [z]
    fun_prop (disch := exact (hp i).ne')
  have hLc (i : ι) : ContinuousOn (L i) (Set.Ici 1) := by
    intro s h
    exact ((ray_log_cont _ (hhalf i s h)).comp (f := fun t => 1 - z i t)
      (continuousAt_const.sub (hzc i).continuousAt)).continuousWithinAt
  have hRb (i : ι) (s : ℝ) (h : 1 ≤ s) : ‖R i s‖ ≤ 2 * (q i : ℝ) ^ (-(2 : ℝ)) := by
    refine (ray_neg_log _ (hhalf i s h)).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    have hz' := hz i s 1 h
    rw [Real.rpow_neg_one] at hz'
    rw [Real.rpow_neg (hp i).le, Real.rpow_two, ← inv_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hz' _
  have hRc : ContinuousOn (fun s => ∑' i, R i s) (Set.Ici 1) :=
    continuousOn_tsum (fun i => (hLc i).neg.sub (hzc i).continuousOn)
      ((hs 2 one_lt_two).mul_left 2) hRb
  have hsum (s : ℝ) (h : 1 < s) : Summable (fun i => z i s) :=
    .of_norm_bounded (hs s h) (fun i => hz i s s le_rfl)
  have hLs (s : ℝ) (h : 1 < s) : Summable (fun i => L i s) := by
    simpa only [L, sub_eq_add_neg] using
      Complex.summable_log_one_add_of_summable (hsum s h).neg
  have hrel (s : ℝ) (h : 1 < s) :
      (∑' i, L i s) = -(∑' i, R i s) - ∑' i, z i s := by
    dsimp only [R]
    rw [((hLs s h).neg).tsum_sub (hsum s h),tsum_neg]
    ring
  have hr : Tendsto (fun s => ∑' i, R i s) (𝓝[>] 1) (𝓝 (∑' i, R i 1)) :=
    (hRc 1 Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self
  have hlim := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).norm.log
    (norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr (dedekindZeta_residue_ne_zero K)))
  refine ⟨_, (hlim.sub (Complex.continuous_re.continuousAt.tendsto.comp hr)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs'
  have ht : 1 < s := hs'
  have hexp : dedekindZeta K s * Complex.exp (∑' i, L i s) = 1 := by
    have he := Complex.cexp_tsum_eq_tprod (f := fun i => 1 - z i s)
      (fun i => sub_ne_zero.mpr (ne_of_apply_ne norm (by rw [norm_one]; exact ne_of_gt ((hhalf i s ht.le).trans_lt one_half_lt_one)))) (hLs s ht)
    rw [show (∑' i, L i s) = ∑' i, Complex.log (1 - z i s) from rfl, he]
    simpa only [z, χ, q, one_mul] using wf_zeta K s ht
  have hx : dedekindZeta K s = (Complex.exp (∑' i, L i s))⁻¹ :=
    eq_inv_of_mul_eq_one_left hexp
  change Real.log ‖((s : ℂ) - 1) * dedekindZeta K s‖ - (∑' i, R i s).re = _
  rw [norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (sub_pos.mpr ht).le, hx, norm_inv, Complex.norm_exp,
    Real.log_mul (sub_pos.mpr ht).ne' (by positivity), Real.log_inv, Real.log_exp,
    hrel s ht, Complex.sub_re, Complex.neg_re, Complex.re_tsum (hsum s ht)]
  simp only [z, χ, q, one_mul, Complex.ofReal_re]
  ring

/-! ## Isolating a generator -/

private def wf_cut {G : Type} [Group G] (H : Subgroup G)
    (S : Finset (Subgroup G)) (u : G) : Prop :=
  u ∈ H ∧ ∀ J ∈ S, u ∉ J

private lemma wf_cut_insert {G : Type} [Group G] (H J : Subgroup G)
    (S : Finset (Subgroup G)) (u : G) (w : ℝ) :
    (if wf_cut H (insert J S) u then w else 0) =
      (if wf_cut H S u then w else 0) - (if wf_cut (H ⊓ J) S u then w else 0) := by
  have h1 : wf_cut H (insert J S) u ↔ wf_cut H S u ∧ u ∉ J := by
    simp only [wf_cut, Finset.forall_mem_insert]
    tauto
  have h2 : wf_cut (H ⊓ J) S u ↔ wf_cut H S u ∧ u ∈ J := by
    simp only [wf_cut, Subgroup.mem_inf]
    tauto
  by_cases h : wf_cut H S u <;> by_cases j : u ∈ J <;> simp [h1, h2, h, j]

private lemma wf_cut_limit {X G : Type} [Group G] [Fintype G]
    (τ : X → G) (W : ℝ → X → ℝ) (hs : ∀ s : ℝ, 1 < s → Summable (W s))
    (hh : ∀ H : Subgroup G, ∃ c : ℝ, Tendsto
      (fun s : ℝ => (∑' x, if τ x ∈ H then W s x else 0) +
        (Nat.card H : ℝ) * Real.log (s - 1)) (𝓝[>] 1) (𝓝 c))
    (S : Finset (Subgroup G)) (H : Subgroup G) :
    ∃ c : ℝ, Tendsto (fun s : ℝ =>
      (∑' x, if wf_cut H S (τ x) then W s x else 0) +
      (∑ u : G, if wf_cut H S u then (1 : ℝ) else 0) * Real.log (s - 1))
      (𝓝[>] 1) (𝓝 c) := by
  have hsum (A : Subgroup G) (U : Finset (Subgroup G)) (s : ℝ) (ht : 1 < s) :
      Summable (fun x => if wf_cut A U (τ x) then W s x else 0) := by
    apply (hs s ht).summable_of_eq_zero_or_self
    intro x
    split <;> simp
  induction S using Finset.induction_on generalizing H with
  | empty =>
    have hc : (∑ u : G, if u ∈ H then (1 : ℝ) else 0) = (Nat.card H : ℝ) := by
      rw [Finset.sum_boole, Nat.card_eq_fintype_card]
      exact congrArg (fun n : ℕ => (n : ℝ)) (Fintype.card_subtype (fun u : G => u ∈ H)).symm
    have hcut (u : G) (w : ℝ) :
        (if wf_cut H ∅ u then w else 0) = (if u ∈ H then w else 0) := by
      simp [wf_cut]
    simpa only [hcut, hc] using hh H
  | @insert J S _ ih =>
    obtain ⟨a, ha⟩ := ih H
    obtain ⟨b, hb⟩ := ih (H ⊓ J)
    refine ⟨a - b, (ha.sub hb).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s ht
    simp only [wf_cut_insert H J S, Finset.sum_sub_distrib,
      (hsum H S s ht).tsum_sub (hsum (H ⊓ J) S s ht)]
    ring

lemma wf_generator {X G : Type} [Group G] [Finite G]
    (τ : X → G) (W : ℝ → X → ℝ) (hs : ∀ s : ℝ, 1 < s → Summable (W s))
    (hh : ∀ H : Subgroup G, ∃ c : ℝ, Tendsto
      (fun s : ℝ => (∑' x, if τ x ∈ H then W s x else 0) +
        (Nat.card H : ℝ) * Real.log (s - 1)) (𝓝[>] 1) (𝓝 c))
    (g : G) : ∃ x : X, Subgroup.zpowers (τ x) = Subgroup.zpowers g ∧
      ∃ s : ℝ, 1 < s ∧ W s x ≠ 0 := by
  letI := Fintype.ofFinite G
  let H := Subgroup.zpowers g
  let S := (Finset.univ.image (fun u : G => Subgroup.zpowers u)).filter (fun J => J < H)
  have hg : wf_cut H S g := by
    refine ⟨Subgroup.mem_zpowers _, ?_⟩
    intro J hJ hgJ
    exact (Finset.mem_filter.mp hJ).2.not_ge (Subgroup.zpowers_le.mpr hgJ)
  let d := ∑ u : G, if wf_cut H S u then (1 : ℝ) else 0
  have hd : 0 < d := by
    unfold d
    refine Finset.sum_pos' (fun _ _ => by split <;> simp) ?_
    exact ⟨g, Finset.mem_univ _, by rw [if_pos hg]; exact zero_lt_one⟩
  by_contra hn
  have hz (s : ℝ) (ht : 1 < s) (x : X) : (if wf_cut H S (τ x) then W s x else 0) = 0 := by
    split
    · rename_i hx
      by_contra hne
      refine hn ⟨x, ?_, s, ht, hne⟩
      have hle : Subgroup.zpowers (τ x) ≤ H := Subgroup.zpowers_le.mpr hx.1
      by_contra he
      have hmem : Subgroup.zpowers (τ x) ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem _ (Finset.mem_univ (τ x)), lt_of_le_of_ne hle he⟩
      exact hx.2 _ hmem (Subgroup.mem_zpowers _)
    · rfl
  obtain ⟨c, hc⟩ := wf_cut_limit τ W hs hh S H
  have hfin : Tendsto (fun s : ℝ => d * Real.log (s - 1)) (𝓝[>] 1) (𝓝 c) := by
    refine hc.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s ht
    simp only [hz s ht, tsum_zero, zero_add, d]
  have hsub : Tendsto (fun s : ℝ => s - 1) (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [sub_self] using hi.sub_const 1
    · filter_upwards [self_mem_nhdsWithin] with s ht
      exact sub_pos.mpr (show (1 : ℝ) < s from ht)
  have hneg : Tendsto (fun s : ℝ => d * Real.log (s - 1)) (𝓝[>] 1) atBot :=
    (tendsto_const_mul_atBot_of_pos hd).mpr (Real.tendsto_log_nhdsGT_zero.comp hsub)
  exact not_tendsto_nhds_of_tendsto_atBot hneg c hfin

/-! ## Restriction to prime norms -/

def wfTerm {K : Type} [Field K] [NumberField K] (d : ℕ) (s : ℝ) (P : RP K) : ℝ :=
  if (rn P).Prime ∧ ¬ rn P ∣ d then (rn P : ℝ)^(-s) else 0

lemma wf_sum (K : Type) [Field K] [NumberField K] (d : ℕ) (s : ℝ) (hs : 1 < s) :
    Summable (wfTerm (K := K) d s) := by
  apply (ray_ps K s hs).summable_of_eq_zero_or_self
  intro i
  unfold wfTerm
  split <;> simp

lemma wf_deg (K : Type) [Field K] [NumberField K] (d : ℕ) (hd : d ≠ 0) :
    ∃ c : ℝ, Tendsto (fun s : ℝ => (∑' P : RP K, wfTerm d s P) + Real.log (s-1))
      (𝓝[>] 1) (𝓝 c) := by
  let T (P : RP K) := (rn P).Prime ∧ ¬ rn P ∣ d
  let W (s : ℝ) (P : RP K) := if T P then 0 else (rn P : ℝ)^(-s)
  have hmaj : Summable (W 1) := by
    have hc (I : Ideal (𝓞 K)) : IsCoprime I (⊤ : Ideal (𝓞 K)) :=
      Ideal.isCoprime_iff_sup_eq.mpr (sup_top_eq I)
    simpa only [W, T, hc, and_true, Real.rpow_neg_one] using
      ray_exclusions K ⊤ top_ne_bot d hd
  have hpt (P : RP K) : Continuous (fun s => W s P) := by
    unfold W
    by_cases h : T P
    · simp only [if_pos h]
      exact continuous_const
    · simp only [if_neg h]
      exact continuous_const.rpow continuous_id.neg (fun _ => Or.inl
        (Nat.cast_ne_zero.mpr (ray_pos P).ne'))
  have hdom (P : RP K) (s : ℝ) (hs : s ∈ Set.Ici (1 : ℝ)) : ‖W s P‖ ≤ W 1 P := by
    unfold W
    split
    · simp
    · rw [Real.norm_of_nonneg (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast ray_pos P)
        (neg_le_neg (show 1 ≤ s from hs))
  have hcont : ContinuousOn (fun s => ∑' P, W s P) (Set.Ici 1) :=
    continuousOn_tsum (fun P => (hpt P).continuousOn) hmaj hdom
  obtain ⟨c, hc⟩ := wf_prime_log K
  have hlim : Tendsto (fun s => ∑' P, W s P) (𝓝[>] 1) (𝓝 (∑' P, W 1 P)) :=
    (hcont 1 Set.self_mem_Ici).mono Set.Ioi_subset_Ici_self
  refine ⟨_, (hc.sub hlim).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  have he (P : RP K) : wfTerm d s P = (rn P : ℝ)^(-s) - W s P := by
    unfold wfTerm W T
    split <;> simp
  have hw : Summable (W s) := .of_norm_bounded hmaj (fun P => hdom P s (show 1 ≤ s from le_of_lt hs))
  simp_rw [he, (ray_ps K s hs).tsum_sub hw]
  ring

/-! ## Counting primes over the fixed field -/

private def wf_fiber_equiv {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Algebra K E] (π : RP E → RP K)
    (hπ : ∀ P, (π P).1 = P.1.comap (algebraMap (𝓞 K) (𝓞 E))) (Q : RP K) :
    {P // π P = Q} ≃ Q.1.primesOver (𝓞 E) := by
  letI : Q.1.IsMaximal := Q.2
  exact
    { toFun := fun P => ⟨P.1.1, ⟨P.1.2.isPrime,
        ⟨(congrArg Subtype.val P.2.symm).trans (hπ P.1)⟩⟩⟩
      invFun := fun P => ⟨⟨P.1, Ideal.primesOver.isMaximal P⟩,
        Subtype.ext ((hπ ⟨P.1, Ideal.primesOver.isMaximal P⟩).trans P.2.2.over.symm)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

lemma wf_finite {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Algebra K E] (π : RP E → RP K)
    (hπ : ∀ P, (π P).1 = P.1.comap (algebraMap (𝓞 K) (𝓞 E))) (Q : RP K) :
    Finite {P // π P = Q} := by
  letI : Q.1.IsMaximal := Q.2
  exact Finite.of_injective _ (wf_fiber_equiv π hπ Q).injective

lemma wf_count {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Algebra K E] (π : RP E → RP K)
    (hπ : ∀ P, (π P).1 = P.1.comap (algebraMap (𝓞 K) (𝓞 E))) (e : RP E → ℕ) (Q : RP K)
    (h : ∀ P : RP E, π P = Q →
      P.1.ramificationIdx (𝓞 K) = 1 ∧ P.1.inertiaDeg (𝓞 K) = e P) :
    (∑' P : {P // π P = Q}, (e P.val : ℝ)) = (Module.finrank K E : ℝ) := by
  letI : Q.1.IsMaximal := Q.2
  let f := fun P : Q.1.primesOver (𝓞 E) =>
    ((P.1.ramificationIdx (𝓞 K) * P.1.inertiaDeg (𝓞 K) : ℕ) : ℝ)
  calc
    _ = ∑' P : {P // π P = Q}, f (wf_fiber_equiv π hπ Q P) := by
      refine tsum_congr fun P => ?_
      change (e P.1 : ℝ) =
        ((P.1.1.ramificationIdx (𝓞 K) * P.1.1.inertiaDeg (𝓞 K) : ℕ) : ℝ)
      rw [(h P.1 P.2).1, (h P.1 P.2).2, one_mul]
    _ = ∑' P, f P := (wf_fiber_equiv π hπ Q).tsum_eq f
    _ = (Module.finrank K E : ℝ) := by
      unfold f
      rw [tsum_fintype, ← Nat.cast_sum, Ideal.sum_ramification_inertia_eq_finrank,
        ← IsFractionRing.finrank_eq (𝓞 K) K (𝓞 E) E]

lemma wf_small {K : Type} [Field K] [NumberField K] (Q : RP K) (p : ℕ)
    (hp : p.Prime) (hm : (p : 𝓞 K) ∈ Q.1) (h : ∀ x : 𝓞 K, x - x ^ p ∈ Q.1) :
    rn Q = p := by
  haveI : Q.1.IsMaximal := Q.2
  letI := Ideal.Quotient.field Q.1
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : CharP (𝓞 K ⧸ Q.1) p := by
    apply (CharP.charP_iff_prime_eq_zero hp).mpr
    simpa only [map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr hm
  have hbot : ∀ y : 𝓞 K ⧸ Q.1, y ∈ (⊥ : Subfield (𝓞 K ⧸ Q.1)) := by
    intro y
    apply (Subfield.mem_bot_iff_pow_eq_self (𝓞 K ⧸ Q.1) p).mpr
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx := Ideal.Quotient.eq.mpr (h x)
    rw [map_pow] at hx
    exact hx.symm
  calc
    rn Q = Nat.card (𝓞 K ⧸ Q.1) := rfl
    _ = Nat.card (⊥ : Subfield (𝓞 K ⧸ Q.1)) :=
      (Nat.card_congr (Equiv.subtypeUnivEquiv hbot)).symm
    _ = p := Subfield.card_bot (𝓞 K ⧸ Q.1) p

lemma wf_prime_eq {K : Type} [Field K] [NumberField K] (Q : RP K) (p : ℕ)
    (hp : p.Prime) (hm : (p : 𝓞 K) ∈ Q.1) (h : (rn Q).Prime) :
    rn Q = p := by
  haveI : Q.1.IsMaximal := Q.2
  letI := Ideal.Quotient.field Q.1
  have hp0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  have hq0 := Ideal.Quotient.eq_zero_iff_mem.mpr Q.1.absNorm_mem
  rw [map_natCast] at hp0 hq0
  exact (CharP.ringChar_of_prime_eq_zero h hq0).symm.trans
    (CharP.ringChar_of_prime_eq_zero hp hp0)

lemma wf_unram_abs {E : Type} [Field E] [NumberField E] (P : RP E) (p : ℕ)
    (hp : p.Prime) (hm : (p : 𝓞 E) ∈ P.1) (hd : ¬ p ∣ (NumberField.discr E).natAbs) :
    letI : P.1.IsPrime := P.2.isPrime
    Algebra.IsUnramifiedAt ℤ P.1 := by
  have hp' : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hd' : ¬ (p : ℤ) ∣ NumberField.discr E := by
    rwa [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]
  exact (NumberField.not_dvd_discr_iff_forall_mem E (𝓞 E) hp').mp hd' P.1 P.2.isPrime
    (by simpa only [Int.cast_natCast] using hm)

lemma wf_unram {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K]
    [Algebra K E] (P : RP E) (Q : RP K)
    (hQ : Q.1 = P.1.comap (algebraMap (𝓞 K) (𝓞 E))) (p e : ℕ)
    (hp : p.Prime) (hm : (p : 𝓞 E) ∈ P.1) (hd : ¬ p ∣ (NumberField.discr E).natAbs)
    (hq : rn Q = p) (he : rn P = p^e) :
    P.1.ramificationIdx (𝓞 K) = 1 ∧ P.1.inertiaDeg (𝓞 K) = e := by
  letI : P.1.IsMaximal := P.2
  letI : P.1.LiesOver Q.1 := ⟨hQ⟩
  letI : Algebra.IsUnramifiedAt ℤ P.1 := wf_unram_abs P p hp hm hd
  letI : Algebra.IsUnramifiedAt (𝓞 K) P.1 :=
    Algebra.IsUnramifiedAt.of_restrictScalars ℤ P.1
  refine ⟨Ideal.ramificationIdx_eq_one P.1 (𝓞 K), ?_⟩
  have hn : rn Q ^ P.1.inertiaDeg (𝓞 K) = rn P := Ideal.absNorm_pow_inertiaDeg Q.1 P.1
  rw [hq, he] at hn
  exact Nat.pow_right_injective hp.two_le hn

/-! ## Frobenius and restriction -/

lemma wf_char {E : Type} [Field E] [NumberField E] (P : RP E) (p : ℕ)
    (hp : p.Prime) (hm : (p : 𝓞 E) ∈ P.1) :
    Nat.card (ℤ ⧸ P.1.under ℤ) = p := by
  have hI : P.1.LiesOver (Ideal.span {(p : ℤ)}) :=
    (Ideal.liesOver_span_iff P.2.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr (by simpa using hm)
  rw [← hI.over, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]

lemma wf_choose (E : Type) [Field E] [NumberField E] [IsGalois ℚ E] (P : RP E) :
    ∃ (p e : ℕ) (τ : E ≃ₐ[ℚ] E), p.Prime ∧ (p : 𝓞 E) ∈ P.1 ∧
    rn P = p ^ e ∧ ∀ x : 𝓞 E, τ • x - x ^ p ∈ P.1 := by
  letI : P.1.IsMaximal := P.2
  obtain ⟨p,e,_,hm,hp,hn⟩ := Ideal.exists_prime_and_absNorm_eq_pow P.1
  obtain ⟨τ,hτ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ (E ≃ₐ[ℚ] E) P.1
  refine ⟨p,e,τ,hp,hm,hn,fun x => ?_⟩
  have h : τ • x - x ^ Nat.card (ℤ ⧸ P.1.under ℤ) ∈ P.1 := hτ x
  rwa [wf_char P p hp hm] at h

set_option maxHeartbeats 1000000 in
private lemma wf_relative {L : Type} [Field L] [NumberField L]
    (C : Subgroup (L ≃ₐ[ℚ] L)) (P : RP L) :
    ∃ a : C, ∀ x : 𝓞 L, a • x -
      x ^ Ideal.absNorm (P.1.under (𝓞 (IntermediateField.fixedField C))) ∈ P.1 := by
  let K := IntermediateField.fixedField C
  let ι := algebraMap (𝓞 K) (𝓞 L)
  have fixed (x : 𝓞 K) (a : C) : a • ι x = ι x := by
    apply RingOfIntegers.ext
    exact (IntermediateField.mem_fixedField_iff _ _).mp (x : K).property a.1 a.2
  letI : SMulCommClass C (𝓞 K) (𝓞 L) := by
    constructor
    intro a x y
    change a • (ι x * y) = ι x * (a • y)
    rw [smul_mul', fixed]
  letI : Algebra.IsInvariant (𝓞 K) (𝓞 L) C := by
    constructor
    intro y hy
    have hyK : (y : L) ∈ K := by
      apply (IntermediateField.mem_fixedField_iff _ _).mpr
      intro g hg
      exact congrArg (fun z : 𝓞 L => (z : L)) (hy ⟨g,hg⟩)
    let x : K := ⟨(y : L),hyK⟩
    have hx : IsIntegral ℤ x := by
      apply (isIntegral_algebraMap_iff (algebraMap K L).injective).mp
      exact y.isIntegral_coe
    exact ⟨⟨x, hx⟩, rfl⟩
  letI : P.1.IsMaximal := P.2
  obtain ⟨a, ha⟩ := IsArithFrobAt.exists_of_isInvariant (𝓞 K) C P.1
  exact ⟨a,fun x => ha x⟩

lemma wf_unique {E : Type} [Field E] [NumberField E] (P : RP E) (p : ℕ)
    (hp : p.Prime) (hm : (p : 𝓞 E) ∈ P.1) (hd : ¬ p ∣ (NumberField.discr E).natAbs)
    (σ τ : E ≃ₐ[ℚ] E) (hσ : ∀ x : 𝓞 E, σ • x - x^p ∈ P.1)
    (hτ : ∀ x : 𝓞 E, τ • x - x^p ∈ P.1) : σ = τ := by
  letI : P.1.IsMaximal := P.2
  letI : Algebra.IsUnramifiedAt ℤ P.1 := wf_unram_abs P p hp hm hd
  let F (g : E ≃ₐ[ℚ] E) := (RingOfIntegers.mapRingEquiv g.toRingEquiv).toRingHom.toIntAlgHom
  have H (g : E ≃ₐ[ℚ] E) (h : ∀ x : 𝓞 E, g • x - x^p ∈ P.1) :
      (F g).IsArithFrobAt P.1 := by
    intro x
    rw [wf_char P p hp hm]
    exact h x
  have he := (H σ hσ).eq_of_isUnramifiedAt (H τ hτ) P.1.primeCompl_le_nonZeroDivisors
  have hr : σ.toRingEquiv.toRingHom = τ.toRingEquiv.toRingHom := by
    apply IsFractionRing.ringHom_ext (A := 𝓞 E)
    intro x
    exact congrArg (fun φ : (𝓞 E) →ₐ[ℤ] (𝓞 E) => (φ x : E)) he
  exact AlgEquiv.ext fun x => DFunLike.congr_fun hr x

lemma wf_below {E : Type} [Field E] [NumberField E] (H : Subgroup (E ≃ₐ[ℚ] E))
    (P : RP E) (Q : RP (IntermediateField.fixedField H))
    (hQ : Q.1 = P.1.under (𝓞 (IntermediateField.fixedField H))) (p : ℕ)
    (hp : p.Prime) (hm : (p : 𝓞 E) ∈ P.1) (hd : ¬ p ∣ (NumberField.discr E).natAbs)
    (τ : E ≃ₐ[ℚ] E) (hτ : ∀ x : 𝓞 E, τ • x - x^p ∈ P.1) :
    τ ∈ H ↔ rn Q = p := by
  let K := IntermediateField.fixedField H
  let i := algebraMap (𝓞 K) (𝓞 E)
  constructor
  · intro h
    refine wf_small Q p hp ?_ ?_
    · rw [hQ, Ideal.under_def, Ideal.mem_comap, map_natCast]
      exact hm
    · intro x
      have hf : τ • i x = i x := by
        exact RingOfIntegers.ext ((IntermediateField.mem_fixedField_iff _ _).mp
          (x : K).property τ h)
      rw [hQ, Ideal.under_def, Ideal.mem_comap, map_sub, map_pow]
      simpa only [hf] using hτ (i x)
  · intro h
    obtain ⟨a, ha⟩ := wf_relative H P
    have hv : Ideal.absNorm (P.1.under (𝓞 K)) = p := by rw [← hQ]; exact h
    rw [hv] at ha
    exact (wf_unique P p hp hm hd τ a.val hτ ha).symm ▸ a.property

/-! ## Weighted sums in each fibre -/

def wfWeight {E : Type} [Field E] [NumberField E] (d : ℕ) (p e : RP E → ℕ)
    (s : ℝ) (P : RP E) : ℝ :=
  if p P ∣ d then 0 else (e P : ℝ) * (p P : ℝ) ^ (-s)

set_option maxHeartbeats 1500000 in
lemma wf_fibres {E : Type} [Field E] [NumberField E] (d : ℕ)
    (hd : (NumberField.discr E).natAbs ∣ d)
    (p e : RP E → ℕ) (τ : RP E → (E ≃ₐ[ℚ] E))
    (h : ∀ P, (p P).Prime ∧ (p P : 𝓞 E) ∈ P.1 ∧ rn P = p P ^ e P ∧
      ∀ x : 𝓞 E, τ P • x - x ^ p P ∈ P.1)
    (H : Subgroup (E ≃ₐ[ℚ] E)) (s : ℝ) (hs : 1 < s) :
    Summable (fun P => if τ P ∈ H then wfWeight d p e s P else 0) ∧
    (∑' P, if τ P ∈ H then wfWeight d p e s P else 0) =
      (Nat.card H : ℝ) * ∑' Q : RP (IntermediateField.fixedField H), wfTerm d s Q := by
  let K := IntermediateField.fixedField H
  let π (P : RP E) : RP K := by
    haveI : P.1.IsMaximal := P.2
    exact ⟨P.1.under (𝓞 K), Ideal.IsMaximal.under _ _⟩
  have hπ (P : RP E) : (π P).1 = P.1.comap (algebraMap (𝓞 K) (𝓞 E)) := rfl
  let F (P : RP E) := if τ P ∈ H then wfWeight d p e s P else 0
  have fib (Q : RP K) :
      (∑' P : {P // π P = Q}, F P.val) = (Nat.card H : ℝ) * wfTerm d s Q := by
    have hQ (P : RP E) (hP : π P = Q) : Q.1 = P.1.under (𝓞 K) :=
      congrArg Subtype.val hP.symm
    have hmem (P : RP E) (hP : π P = Q) : (p P : 𝓞 K) ∈ Q.1 := by
      rw [hQ P hP, Ideal.under_def, Ideal.mem_comap, map_natCast]
      exact (h P).2.1
    have hiff (P : RP E) (hP : π P = Q) (hpd : ¬ p P ∣ d) :
        τ P ∈ H ↔ rn Q = p P :=
      wf_below H P Q (hQ P hP) (p P) (h P).1 (h P).2.1
        (fun h' => hpd (dvd_trans h' hd)) (τ P) (h P).2.2.2
    unfold wfTerm
    split
    · rename_i hq
      have he (P : RP E) (hP : π P = Q) : rn Q = p P :=
        wf_prime_eq Q _ (h P).1 (hmem P hP) hq.1
      have hn (P : RP E) (hP : π P = Q) : ¬ p P ∣ d := (he P hP) ▸ hq.2
      have hc := wf_count π hπ e Q (fun P hP => wf_unram P Q (hQ P hP) _ _
        (h P).1 (h P).2.1 (fun h' => hn P hP (dvd_trans h' hd)) (he P hP) (h P).2.2.1)
      rw [← IntermediateField.finrank_fixedField_eq_card H, ← hc, ← tsum_mul_right]
      refine tsum_congr fun P => ?_
      unfold F wfWeight
      rw [if_pos ((hiff P.1 P.2 (hn _ P.2)).mpr (he _ P.2)), if_neg (hn _ P.2), he _ P.2]
    · rename_i hq
      rw [mul_zero]
      trans (∑' _P : {P // π P = Q}, (0 : ℝ))
      swap
      · simp
      refine tsum_congr fun P => ?_
      unfold F wfWeight
      split
      · rename_i hτ
        split
        · rfl
        · rename_i hn
          exact (hq (by rw [(hiff P.1 P.2 hn).mp hτ]; exact ⟨(h P.1).1,hn⟩)).elim
      · rfl
  have hf : Summable F := by
    refine (summable_partition (f := F) (s := fun Q : RP K => {P | π P = Q})
      (fun P => ?_) (fun P => ⟨π P,rfl,fun _ hn => Eq.symm hn⟩)).2 ⟨?_, ?_⟩
    · unfold F wfWeight
      split_ifs <;> positivity
    · intro Q
      letI : Finite {P : RP E | π P = Q} := wf_finite π hπ Q
      exact Summable.of_finite
    · exact ((wf_sum K d s hs).mul_left (Nat.card H : ℝ)).congr fun Q => (fib Q).symm
  refine ⟨hf, ?_⟩
  rw [← (hf.hasSum.tsum_fiberwise π).tsum_eq, ← tsum_mul_left]
  exact tsum_congr fib

/- Weak Frobenius for a cyclic subgroup. The exclusions include the
discriminant, so every surviving Frobenius lift is unique at its prime. -/
set_option maxHeartbeats 1200000 in
lemma wf_weak (E : Type) [Field E] [NumberField E] [IsGalois ℚ E]
    (g : E ≃ₐ[ℚ] E) (m : ℕ) (hm : m ≠ 0) :
    ∃ (P : RP E) (p k : ℕ), p.Prime ∧ (p : 𝓞 E) ∈ P.1 ∧ ¬ p ∣ m ∧
      k.Coprime (orderOf g) ∧ ∀ x : 𝓞 E, (g^k) • x - x ^ p ∈ P.1 := by
  let d := m * (NumberField.discr E).natAbs
  have hd : d ≠ 0 := mul_ne_zero hm (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero E))
  choose p e τ h using wf_choose E
  let W := wfWeight d p e
  have hv := wf_fibres d (dvd_mul_left _ _) p e τ h
  have hsum (s : ℝ) (hs : 1 < s) : Summable (W s) := by
    simpa only [Subgroup.mem_top, if_true] using (hv ⊤ s hs).1
  have hlim (H : Subgroup (E ≃ₐ[ℚ] E)) : ∃ c : ℝ, Tendsto
      (fun s : ℝ => (∑' P, if τ P ∈ H then W s P else 0) +
        (Nat.card H : ℝ) * Real.log (s - 1)) (𝓝[>] 1) (𝓝 c) := by
    obtain ⟨c, hc⟩ := wf_deg (IntermediateField.fixedField H) d hd
    refine ⟨_, (hc.const_mul (Nat.card H : ℝ)).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    unfold W
    rw [(hv H s hs).2, mul_add]
  obtain ⟨P,hp,s,_,hn⟩ := wf_generator τ W hsum hlim g
  have ht : τ P ∈ Subgroup.zpowers g := hp ▸ Subgroup.mem_zpowers (τ P)
  obtain ⟨k,hk⟩ : ∃ k : ℕ, g^k = τ P := mem_powers_iff_mem_zpowers.mpr ht
  refine ⟨P, p P, k, (h P).1, (h P).2.1, ?_, ?_, ?_⟩
  · intro hpm
    exact hn (if_pos (dvd_mul_of_dvd_left hpm _))
  · apply mem_zpowers_pow_iff.mp
    rw [hk, hp]
    exact Subgroup.mem_zpowers _
  · rw [hk]
    exact (h P).2.2.2

/-! ## Cyclotomic fields of coprime conductor -/

lemma wf_disjoint (A : IntermediateField ℚ ℂ) [FiniteDimensional ℚ A] :
    ∃ M : ℕ, 0 < M ∧ ∀ m : ℕ, 0 < m → m.Coprime M →
      ∃ B : IntermediateField ℚ ℂ, IsCyclotomicExtension {m} ℚ B ∧ A.LinearDisjoint B := by
  have hcyc (n : ℕ) : ∃ B : IntermediateField ℚ ℂ, IsCyclotomicExtension {n} ℚ B := by
    exact ⟨_, IntermediateField.isCyclotomicExtension_adjoin_of_exists_isPrimitiveRoot
      {n} ℚ ℂ (fun k _ hk => ⟨_, Complex.isPrimitiveRoot_exp k hk⟩)⟩
  let D : Set ℕ := {d | ∃ n : ℕ, 0 < n ∧ ∃ B : IntermediateField ℚ ℂ,
    IsCyclotomicExtension {n} ℚ B ∧ Module.finrank ℚ ↥(A ⊓ B) = d}
  have hne : D.Nonempty := by
    obtain ⟨B, hB⟩ := hcyc 1
    exact ⟨_, 1, Nat.one_pos, B, hB, rfl⟩
  have hbd : BddAbove D := by
    refine ⟨Module.finrank ℚ A, ?_⟩
    rintro d ⟨n, _, B, _, rfl⟩
    exact IntermediateField.finrank_le_of_le_right (show A ⊓ B ≤ A from inf_le_left)
  obtain ⟨M, hM, C, hC, hmax⟩ := Nat.sSup_mem hne hbd
  refine ⟨M, hM, ?_⟩
  intro m hm hcop
  obtain ⟨B, hB⟩ := hcyc m
  refine ⟨B, hB, ?_⟩
  letI : NeZero M := ⟨hM.ne'⟩
  letI : NeZero m := ⟨hm.ne'⟩
  letI : NeZero (m * M) := ⟨(Nat.mul_pos hm hM).ne'⟩
  letI : IsCyclotomicExtension {M} ℚ C := hC
  letI : IsCyclotomicExtension {m} ℚ B := hB
  letI : FiniteDimensional ℚ C := IsCyclotomicExtension.finite_of_singleton M ℚ C
  letI : FiniteDimensional ℚ B := IsCyclotomicExtension.finite_of_singleton m ℚ B
  have hGal : IsGalois ℚ B := IsCyclotomicExtension.isGalois {m} ℚ B
  have hsup : IsCyclotomicExtension {m * M} ℚ ↥(B ⊔ C) := by
    rw [← hcop.lcm_eq_mul]
    exact @IntermediateField.isCyclotomicExtension_lcm_sup ℚ ℂ _ _ _ m M B C hB hC _ _
  have hBC : B.LinearDisjoint C := by
    letI : IsCyclotomicExtension {m * M} ℚ ↥(B ⊔ C) := hsup
    apply IntermediateField.LinearDisjoint.of_finrank_sup
    rw [IsCyclotomicExtension.Rat.finrank (m * M) ↥(B ⊔ C),
      IsCyclotomicExtension.Rat.finrank m B, IsCyclotomicExtension.Rat.finrank M C,
      Nat.totient_mul hcop]
  have heq : A ⊓ C = A ⊓ (B ⊔ C) := by
    have hle : A ⊓ (B ⊔ C) ≤ A := inf_le_left
    letI : FiniteDimensional ℚ ↥(A ⊓ (B ⊔ C)) :=
      FiniteDimensional.of_injective (IntermediateField.inclusion hle).toLinearMap
        (IntermediateField.inclusion_injective hle)
    apply IntermediateField.eq_of_le_of_finrank_le (inf_le_inf_left A le_sup_right)
    rw [hmax]
    exact le_csSup hbd ⟨m * M, Nat.mul_pos hm hM, B ⊔ C, hsup, rfl⟩
  have hsub : B ⊓ A ≤ A ⊓ C := by
    rw [heq]
    exact le_inf inf_le_right (inf_le_left.trans le_sup_left)
  have hBA : B ⊓ A = ⊥ := by
    apply le_bot_iff.mp
    exact (show B ⊓ A ≤ B ⊓ C from le_inf inf_le_left (hsub.trans inf_le_right)).trans
      hBC.inf_eq_bot.le
  apply IntermediateField.LinearDisjoint.symm
  exact @IntermediateField.LinearDisjoint.of_inf_eq_bot ℚ ℂ _ _ _ B A hGal _ _ hBA

/-! ## Combining the two automorphisms -/

open scoped TensorProduct in
set_option maxHeartbeats 800000 in
lemma wf_tensor (A B : IntermediateField ℚ ℂ) [FiniteDimensional ℚ A] [FiniteDimensional ℚ B]
    (hd : A.LinearDisjoint B) (g : A ≃ₐ[ℚ] A) (h : B ≃ₐ[ℚ] B)
    (ho : orderOf g ∣ orderOf h) :
    ∃ δ : (↥(A ⊔ B) ≃ₐ[ℚ] ↥(A ⊔ B)), orderOf δ = orderOf h ∧
      (∀ x : A, δ (IntermediateField.inclusion (show A ≤ A ⊔ B from le_sup_left) x) =
        IntermediateField.inclusion le_sup_left (g x)) ∧
      (∀ y : B, δ (IntermediateField.inclusion (show B ≤ A ⊔ B from le_sup_right) y) =
        IntermediateField.inclusion le_sup_right (h y)) := by
  let i := IntermediateField.inclusion (show A ≤ A ⊔ B from le_sup_left)
  let j := IntermediateField.inclusion (show B ≤ A ⊔ B from le_sup_right)
  -- Multiplication identifies the tensor product with the compositum.
  let e : (A ⊗[ℚ] B) ≃ₐ[ℚ] ↥(A ⊔ B) :=
    (Subalgebra.LinearDisjoint.mulMap (IntermediateField.linearDisjoint_iff'.mp hd)).trans
      (Subalgebra.equivOfEq _ _ (IntermediateField.sup_toSubalgebra_of_left A B).symm)
  have ei (x : A) : e (x ⊗ₜ[ℚ] (1 : B)) = i x := by
    apply Subtype.ext
    exact mul_one (x : ℂ)
  have ej (y : B) : e ((1 : A) ⊗ₜ[ℚ] y) = j y := by
    apply Subtype.ext
    exact one_mul (y : ℂ)
  let T : ((A ≃ₐ[ℚ] A) × (B ≃ₐ[ℚ] B)) →* ((A ⊗[ℚ] B) ≃ₐ[ℚ] (A ⊗[ℚ] B)) :=
    { toFun := fun p => Algebra.TensorProduct.congr p.1 p.2
      map_one' := Algebra.TensorProduct.congr_refl
      map_mul' := fun p q => Algebra.TensorProduct.congr_trans q.1 p.1 q.2 p.2 }
  let D := e.autCongr.toMonoidHom.comp T
  have di (p : (A ≃ₐ[ℚ] A) × (B ≃ₐ[ℚ] B)) (x : A) : D p (i x) = i (p.1 x) := by
    rw [← ei, ← ei]
    change e (Algebra.TensorProduct.congr p.1 p.2 (e.symm (e (x ⊗ₜ[ℚ] (1 : B))))) = _
    rw [e.symm_apply_apply]
    change e ((p.1 x) ⊗ₜ[ℚ] (p.2 1)) = _
    rw [map_one]
  have dj (p : (A ≃ₐ[ℚ] A) × (B ≃ₐ[ℚ] B)) (y : B) : D p (j y) = j (p.2 y) := by
    rw [← ej, ← ej]
    change e (Algebra.TensorProduct.congr p.1 p.2 (e.symm (e ((1 : A) ⊗ₜ[ℚ] y)))) = _
    rw [e.symm_apply_apply]
    change e ((p.1 1) ⊗ₜ[ℚ] (p.2 y)) = _
    rw [map_one]
  have hinj : Function.Injective D := by
    intro p q hpq
    apply Prod.ext
    · apply AlgEquiv.ext
      intro x
      apply i.injective
      change i (p.1 x) = i (q.1 x)
      rw [← di p, ← di q, hpq]
    · apply AlgEquiv.ext
      intro y
      apply j.injective
      change j (p.2 y) = j (q.2 y)
      rw [← dj p, ← dj q, hpq]
  refine ⟨D (g, h), ?_, di (g, h), dj (g, h)⟩
  rw [orderOf_injective D hinj, Prod.orderOf_mk, Nat.lcm_eq_right_iff_dvd]
  exact ho

/-! ## Restriction to the two subfields -/

lemma wf_pow_restrict {E L : Type} [Field E] [Field L] [CharZero L] [CharZero E] (i : L →ₐ[ℚ] E)
    (σ : E ≃ₐ[ℚ] E) (g : L ≃ₐ[ℚ] L) (h : ∀ x, σ (i x) = i (g x)) (k : ℕ) :
    ∀ x, (σ^k) (i x) = i ((g^k) x) := by
  intro x
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', AlgEquiv.mul_apply, AlgEquiv.mul_apply, ih, h]

lemma wf_pow_root {E : Type} [Field E] [NumberField E] (P : RP E)
    (p m : ℕ) (hp : p.Prime) (hm : (p : 𝓞 E) ∈ P.1) (hd : ¬ p ∣ m)
    (τ : E ≃ₐ[ℚ] E) (hτ : ∀ x : 𝓞 E, τ • x - x^p ∈ P.1)
    {z : E} (hz : z^m = 1) (hn : 0 < m) : τ z = z ^ p := by
  let φ := (RingOfIntegers.mapRingEquiv τ.toRingEquiv).toRingHom.toIntAlgHom
  have hφ : φ.IsArithFrobAt P.1 := by
    intro x
    rw [wf_char P p hp hm]
    exact hτ x
  let y : 𝓞 E := ⟨z,IsIntegral.of_pow (R := ℤ) hn (hz ▸ isIntegral_one)⟩
  have hy : y ^ m = 1 := Subtype.ext hz
  have hm' : (m : 𝓞 E) ∉ P.1 := by
    intro h
    have hI : P.1.LiesOver (Ideal.span {(p : ℤ)}) :=
      (Ideal.liesOver_span_iff P.2.ne_top (Nat.prime_iff_prime_int.mp hp)).mpr (by simpa using hm)
    have h' : (m : ℤ) ∈ P.1.under ℤ := by
      rw [Ideal.under_def, Ideal.mem_comap, map_natCast]
      exact h
    rw [← hI.over, Ideal.mem_span_singleton] at h'
    exact hd (by exact_mod_cast h')
  have h := hφ.apply_of_pow_eq_one hy hm'
  rw [wf_char P p hp hm] at h
  exact congrArg (fun u : 𝓞 E => (u : E)) h

lemma wf_cyclo {E B : Type} [Field E] [NumberField E] [Field B] [NumberField B]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} ℚ B]
    (P : RP E) (p : ℕ) (hp : p.Prime) (hm : (p : 𝓞 E) ∈ P.1) (hd : ¬ p ∣ m)
    (τ : E ≃ₐ[ℚ] E) (hτ : ∀ x : 𝓞 E, τ • x - x^p ∈ P.1)
    (j : B →ₐ[ℚ] E) (b : B ≃ₐ[ℚ] B) (h : ∀ y, τ (j y) = j (b y)) :
    (p : ZMod m) = (IsCyclotomicExtension.Rat.galEquivZMod m B b).val := by
  let ζ := IsCyclotomicExtension.zeta m ℚ B
  have hz : IsPrimitiveRoot ζ m := IsCyclotomicExtension.zeta_spec m ℚ B
  have hpow := wf_pow_root P p m hp hm hd τ hτ
    (show (j ζ)^m = 1 by rw [← map_pow, hz.pow_eq_one, map_one]) (NeZero.pos m)
  have he : ζ^p = ζ^(IsCyclotomicExtension.Rat.galEquivZMod m B b).val.val := by
    apply j.injective
    change j (ζ^p) = j (ζ^(IsCyclotomicExtension.Rat.galEquivZMod m B b).val.val)
    rw [← IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq m B b hz.pow_eq_one]
    rw [map_pow, ← hpow, h]
  have hn := (hz.isOfFinOrder (NeZero.ne m)).pow_eq_pow_iff_modEq.mp he
  rw [← hz.eq_orderOf] at hn
  exact ((ZMod.natCast_eq_natCast_iff _ _ m).mpr hn).trans (ZMod.natCast_zmod_val _)

lemma wf_project {E L : Type} [Field E] [NumberField E] [Field L] [NumberField L]
    (P : RP E) (p : ℕ) (hp : p.Prime) (hm : (p : 𝓞 E) ∈ P.1)
    (τ : E ≃ₐ[ℚ] E) (hτ : ∀ x : 𝓞 E, τ • x - x^p ∈ P.1)
    (i : L →ₐ[ℚ] E) (g : L ≃ₐ[ℚ] L) (h : ∀ y, τ (i y) = i (g y)) :
    ∃ R : RP L, (p : 𝓞 L) ∈ R.1 ∧ ∀ y : 𝓞 L, g • y - y^p ∈ R.1 := by
  letI : P.1.IsMaximal := P.2
  let j := RingOfIntegers.mapRingHom i.toRingHom
  let R := P.1.comap j
  have hR : (p : 𝓞 L) ∈ R := by
    change j (p : 𝓞 L) ∈ P.1
    rwa [map_natCast]
  have hne : R ≠ ⊥ := by
    intro hv
    rw [hv, Ideal.mem_bot] at hR
    exact Nat.cast_ne_zero.mpr hp.ne_zero hR
  have hmax : R.IsMaximal := (Ideal.comap_isPrime j P.1).isMaximal hne
  refine ⟨⟨R,hmax⟩, hR, ?_⟩
  intro y
  have hj : τ • j y = j (g • y) := RingOfIntegers.ext (h (y : L))
  change j (g • y - y^p) ∈ P.1
  rw [map_sub, map_pow, ← hj]
  exact hτ (j y)

lemma wf_fixed {L : Type} [Field L] [NumberField L]
    (C : Subgroup (L ≃ₐ[ℚ] L)) (f : Ideal (𝓞 (IntermediateField.fixedField C)))
    (P : RP L) (p : ℕ) (hp : p.Prime) (hm : (p : 𝓞 L) ∈ P.1) (hd : ¬ p ∣ Ideal.absNorm f)
    (g : C) (hg : ∀ x : 𝓞 L, g • x - x^p ∈ P.1) :
    IsCoprime (P.1.under (𝓞 (IntermediateField.fixedField C))) f ∧
    Ideal.absNorm (P.1.under (𝓞 (IntermediateField.fixedField C))) = p := by
  let K := IntermediateField.fixedField C
  letI : P.1.IsMaximal := P.2
  let Q : RP K := ⟨P.1.under (𝓞 K), Ideal.IsMaximal.under _ _⟩
  let i := algebraMap (𝓞 K) (𝓞 L)
  have hq : rn Q = p := by
    apply wf_small Q p hp
    · change i (p : 𝓞 K) ∈ P.1
      rwa [map_natCast]
    · intro x
      have he : g • i x = i x := RingOfIntegers.ext
        ((IntermediateField.mem_fixedField_iff _ _).mp (x : K).property g.1 g.2)
      change i (x - x^p) ∈ P.1
      rw [map_sub, map_pow]
      simpa only [he] using hg (i x)
  refine ⟨Ideal.isCoprime_iff_sup_eq.mpr ?_, hq⟩
  change Q.1 ⊔ f = ⊤
  by_contra hne
  have hle : f ≤ Q.1 := (le_sup_right : f ≤ Q.1 ⊔ f).trans (Q.2.eq_of_le hne le_sup_left).ge
  exact hd (hq ▸ (show rn Q ∣ Ideal.absNorm f from map_dvd Ideal.absNorm (Ideal.dvd_iff_le.mpr hle)))

set_option maxHeartbeats 2000000 in
lemma wf_combine (A B : IntermediateField ℚ ℂ) [NumberField A] [IsGalois ℚ A]
    [NumberField B] (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} ℚ B]
    (hd : A.LinearDisjoint B) (g : A ≃ₐ[ℚ] A) (a : (ZMod m)ˣ)
    (ho : orderOf g ∣ orderOf a) (v : ℕ) (hv : v ≠ 0) :
    ∃ (P : RP A) (p k : ℕ), p.Prime ∧ (p : 𝓞 A) ∈ P.1 ∧ ¬ p ∣ v ∧
      k.Coprime (orderOf a) ∧ (∀ y : 𝓞 A, (g^k) • y - y ^ p ∈ P.1) ∧
      (p : ZMod m) = (a^k).val := by
  let e := IsCyclotomicExtension.Rat.galEquivZMod m B
  let b := e.symm a
  have hb : orderOf b = orderOf a := e.symm.orderOf_eq a
  obtain ⟨δ, hδ, hg, hb'⟩ := wf_tensor A B hd g b (by rwa [hb])
  let E := A ⊔ B
  letI : NumberField E := { to_charZero := inferInstance,
                             to_finiteDimensional := IntermediateField.finiteDimensional_sup A B }
  have hB : IsGalois ℚ B := IsCyclotomicExtension.isGalois {m} ℚ B
  letI : Normal ℚ E := @IntermediateField.normal_sup ℚ ℂ _ _ _ A B
    (inferInstance : IsGalois ℚ A).to_normal hB.to_normal
  letI : IsGalois ℚ E := IsGalois.mk
  obtain ⟨T,p,k,hp,hm,hpm,hk,hτ⟩ := wf_weak E δ (m*v) (mul_ne_zero (NeZero.ne m) hv)
  let i := IntermediateField.inclusion (show A ≤ E from le_sup_left)
  let j := IntermediateField.inclusion (show B ≤ E from le_sup_right)
  obtain ⟨P,hP,hu⟩ := wf_project T p hp hm (δ^k) hτ i (g^k)
    (wf_pow_restrict i δ g hg k)
  rw [hδ,hb] at hk
  refine ⟨P,p,k,hp,hP,(fun h => hpm (dvd_mul_of_dvd_right h _)),hk,hu,?_⟩
  have hh := wf_cyclo m T p hp hm (fun h => hpm (dvd_mul_of_dvd_left h _))
    (δ^k) hτ j (b^k) (wf_pow_restrict j δ b hb' k)
  change (p : ZMod m) = (e (b ^ k)).val at hh
  rwa [map_pow, show e b = a from e.apply_symm_apply a] at hh

set_option maxHeartbeats 1600000 in
theorem wf_done : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro L _ _ σ
  intro C K f hf
  have hv : Ideal.absNorm f ≠ 0 := fun h => hf (Ideal.absNorm_eq_zero_iff.mp h)
  let A : IntermediateField ℚ ℂ := L.toIntermediateField (fun q => SubfieldClass.ratCast_mem L q)
  letI : NumberField A := inferInstanceAs (NumberField L)
  letI : IsGalois ℚ A := inferInstanceAs (IsGalois ℚ L)
  obtain ⟨M,hM,h⟩ := wf_disjoint A
  refine ⟨M,hM,?_⟩
  intro m hm hc g a ho
  obtain ⟨B,hB,hd⟩ := h m hm hc
  letI : NeZero m := ⟨hm.ne'⟩
  letI : IsCyclotomicExtension {m} ℚ B := hB
  letI : NumberField B := { to_charZero := inferInstance,
                             to_finiteDimensional := IsCyclotomicExtension.finite_of_singleton m ℚ B }
  have hog : orderOf g.val ∣ orderOf a := by rwa [Subgroup.orderOf_coe]
  obtain ⟨P,p,k,hp,hmP,hpm,hk,ht,ha⟩ := wf_combine A B m hd g.val a hog (Ideal.absNorm f) hv
  let R : RP L := P
  obtain ⟨hq,he⟩ := wf_fixed C f R p hp hmP hpm (g^k) ht
  refine ⟨R.1.under (𝓞 K), k, hk, hq, ⟨R.1,R.2,rfl,?_⟩,?_⟩
  · rw [he]
    exact ht
  · rw [he]
    exact ha

end

end WeakFrobenius

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := WeakFrobenius.wf_done
