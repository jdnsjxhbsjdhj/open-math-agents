import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# Reciprocal norms of prime ideals

Prime ideals over a fixed rational prime are bounded in number by the
degree. This also bounds the higher-degree terms at one. To prove
divergence, suppose a finite set of primes has reciprocal tail below
one half. Count all ideals avoiding that set by dividing out one prime
at a time. Restoring each excluded prime costs at most a factor of two,
contradicting the asymptotic count of all ideals.
-/

namespace Ray

open Filter NumberField
open scoped Classical Topology nonZeroDivisors
noncomputable section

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

lemma ray_ideal_div (K : Type) [Field K] [NumberField K] :
    ¬ Summable (fun I : Ideal (𝓞 K) => (Ideal.absNorm I : ℝ)⁻¹) := by
  classical
  intro hs
  let c := dedekindZeta_residue K
  have hc : 0 < c := dedekindZeta_residue_pos K
  let A (X : ℝ) : Set ((Ideal (𝓞 K))⁰) :=
    {I | (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ) ≤ X}
  have hlim : Tendsto (fun X : ℝ => ((A X).ncard : ℝ) / X) atTop (𝓝 c) :=
    NumberField.Ideal.tendsto_norm_le_div_atTop₀ K
  have hs₀ : Summable (fun I : (Ideal (𝓞 K))⁰ => (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)⁻¹) :=
    hs.comp_injective (show Function.Injective (fun I : (Ideal (𝓞 K))⁰ => I.1)
      from Subtype.val_injective)
  have hε : 0 < c / 4 := by positivity
  obtain ⟨S, hS⟩ := summable_iff_vanishing_norm.mp hs₀ (c / 4) hε
  have hlimS : Tendsto (fun X : ℝ => (S.card : ℝ) / X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  obtain ⟨X, hX, hbig, hsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((hlim.eventually_const_lt (show c / 2 < c by linarith)).and
      (hlimS.eventually_lt_const hε))).exists
  have hfin : (A X).Finite := by
    dsimp only [A]
    simp_rw [← Nat.le_floor_iff hX.le]
    exact Ideal.finite_setOfPred_absNorm_le₀ _
  let T := hfin.toFinset
  have htail : ((T \ S).card : ℝ) / X < c / 4 := by
    calc
      _ = ∑ _I ∈ T \ S, X⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      _ ≤ ∑ I ∈ T \ S, (Ideal.absNorm (I : Ideal (𝓞 K)) : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun I hI => inv_anti₀ ?_ ?_
        · exact Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I)
        · exact hfin.mem_toFinset.mp (Finset.mem_sdiff.mp hI).1
      _ < c / 4 := by
        have h := hS (T \ S) Finset.sdiff_disjoint
        rw [Real.norm_eq_abs] at h
        exact (le_abs_self _).trans_lt h
  have hnat : T.card ≤ (T \ S).card + S.card := Finset.card_le_card_sdiff_add_card
  have hcard : (T.card : ℝ) ≤ ((T \ S).card : ℝ) + (S.card : ℝ) := by exact_mod_cast hnat
  have hbound := div_le_div_of_nonneg_right hcard hX.le
  rw [add_div] at hbound
  change c / 2 < ((A X).ncard : ℝ) / X at hbig
  rw [Set.ncard_eq_toFinset_card (A X) hfin] at hbig
  change c / 2 < (T.card : ℝ) / X at hbig
  linarith only [hbig, hbound, hsmall, htail]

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

section PrimeReciprocals

variable {K : Type} [Field K] [NumberField K]

private def rwgt (I : Ideal (𝓞 K)) : ℝ := (Ideal.absNorm I : ℝ)⁻¹

private lemma rwgt_pos (I : Ideal (𝓞 K)) : 0 ≤ rwgt I := by unfold rwgt; positivity

private def rayBox (X : ℕ) (S : Finset (RP K)) : Finset (Ideal (𝓞 K)) :=
  ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) X).toFinset).filter
    (fun I => I ≠ 0 ∧ ∀ P ∈ S, ¬ P.1 ∣ I)

private lemma rayBox_iff (X : ℕ) (S : Finset (RP K)) (I : Ideal (𝓞 K)) :
    I ∈ rayBox X S ↔ Ideal.absNorm I ≤ X ∧ I ≠ 0 ∧ ∀ P ∈ S, ¬ P.1 ∣ I := by
  simp only [rayBox,Finset.mem_filter,Set.Finite.mem_toFinset,Set.mem_setOf_eq]

private def raySum (X : ℕ) (S : Finset (RP K)) : ℝ :=
  ∑ I ∈ rayBox X S, rwgt I

private lemma raySum_nonneg (X : ℕ) (S : Finset (RP K)) : 0 ≤ raySum X S :=
  Finset.sum_nonneg (fun I _ => rwgt_pos I)

private lemma rayMultiples (X : ℕ) (S : Finset (RP K)) (P : RP K) :
    ∑ I ∈ (rayBox X S).filter (fun I => P.1 ∣ I), rwgt I ≤
      (rn P : ℝ)⁻¹ * raySum X S := by
  let B := rayBox X S
  have sub : B.filter (fun I => P.1 ∣ I) ⊆ B.image (fun J => P.1 * J) := by
    intro I hI
    obtain ⟨h, J, rfl⟩ := Finset.mem_filter.mp hI
    obtain ⟨hsize,hn,ha⟩ := (rayBox_iff X S _).mp h
    have hJ : J ≠ 0 := right_ne_zero_of_mul hn
    have hp : 0 < Ideal.absNorm (P.1 * J) :=
      Nat.pos_of_ne_zero (by simpa only [Ne, Ideal.absNorm_eq_zero_iff, Ideal.zero_eq_bot] using hn)
    refine Finset.mem_image.mpr ⟨J, (rayBox_iff X S _).mpr ⟨?_, hJ, ?_⟩,rfl⟩
    · exact (Nat.le_of_dvd hp (map_dvd Ideal.absNorm (dvd_mul_left J P.1))).trans hsize
    · exact fun R hR h => ha R hR (dvd_mul_of_dvd_right h P.1)
  have hn : P.1 ≠ 0 := by
    intro hz
    have e := ray_pos P
    simp [rn,hz] at e
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub (fun I _ _ => rwgt_pos I)).trans ?_
  rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hn h),raySum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro I _
  simp [rwgt,rn,mul_comm]

private lemma ray_restore (X : ℕ) (S : Finset (RP K)) :
    raySum X (∅ : Finset (RP K)) ≤ 2 ^ S.card * raySum X S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert P S hn ih =>
    have hset : rayBox X (insert P S) = (rayBox X S).filter (fun I => ¬ P.1 ∣ I) := by
      ext I
      simp only [rayBox_iff, Finset.forall_mem_insert, Finset.mem_filter]
      tauto
    have ht : (rn P : ℝ)⁻¹ ≤ 1/2 := by
      have hp : 2 ≤ (rn P : ℝ) := by exact_mod_cast ray_norm_ge P
      rw [one_div]
      exact inv_anti₀ (by norm_num) hp
    have hu := (rayMultiples X S P).trans (mul_le_mul_of_nonneg_right ht (raySum_nonneg X S))
    have hw : raySum X S ≤ 2 * raySum X (insert P S) := by
      unfold raySum at *
      rw [hset]
      have he := Finset.sum_filter_add_sum_filter_not (rayBox X S) (fun I => P.1 ∣ I) rwgt
      linarith only [he,hu]
    rw [Finset.card_insert_of_notMem hn, pow_succ, mul_assoc]
    exact ih.trans (mul_le_mul_of_nonneg_left hw (by positivity))

private lemma rayPfinite (K : Type) [Field K] [NumberField K] (X : ℕ) :
    {P : RP K | rn P ≤ X}.Finite :=
  (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) X).preimage
    (show Function.Injective (fun P : RP K => P.1) from Subtype.val_injective).injOn

private lemma ray_tail (X : ℕ) (S : Finset (RP K))
    (htail : ∀ T : Finset (RP K), Disjoint T S → ‖∑ P ∈ T, (rn P : ℝ)⁻¹‖ < 1/2) :
    raySum X S ≤ 2 := by
  let T := (rayPfinite K X).toFinset \ S
  let B := rayBox X S
  have hT : ∑ P ∈ T, (rn P : ℝ)⁻¹ ≤ 1/2 :=
    (le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact (htail T Finset.sdiff_disjoint).le)
  have hx (I : Ideal (𝓞 K)) (hI : I ∈ B) :
      rwgt I ≤ (if I = 1 then 1 else 0) + ∑ P ∈ T, if P.1 ∣ I then rwgt I else 0 := by
    by_cases h : I = 1
    · have hlo : 0 ≤ ∑ P ∈ T, if P.1 ∣ I then rwgt I else 0 :=
        Finset.sum_nonneg (fun P _ => by split; exact rwgt_pos _; exact le_rfl)
      rw [if_pos h]
      exact (le_of_eq (show rwgt I = 1 by simp [h,rwgt])).trans (le_add_of_nonneg_right hlo)
    obtain ⟨M,hM,hsub⟩ := Ideal.exists_le_maximal I (by rwa [← Ideal.one_eq_top])
    let P : RP K := ⟨M,hM⟩
    have hd : P.1 ∣ I := Ideal.dvd_iff_le.mpr hsub
    obtain ⟨hi,hne,hout⟩ := (rayBox_iff X S I).mp hI
    have hpos : 0 < Ideal.absNorm I := Nat.pos_of_ne_zero (by simpa [Ne,Ideal.absNorm_eq_zero_iff] using hne)
    have hmem : P ∈ T := Finset.mem_sdiff.mpr
      ⟨(rayPfinite K X).mem_toFinset.mpr ((Nat.le_of_dvd hpos (map_dvd Ideal.absNorm hd)).trans hi),
        fun hg => hout P hg hd⟩
    rw [if_neg h,zero_add]
    refine le_trans (le_of_eq (show (if P.1 ∣ I then rwgt I else 0) = rwgt I from if_pos hd).symm) ?_
    exact Finset.single_le_sum (f := fun Q : RP K => if Q.1 ∣ I then rwgt I else 0)
      (fun Q _ => by split; exact rwgt_pos _; exact le_rfl) hmem
  have htot := Finset.sum_le_sum hx
  rw [Finset.sum_add_distrib, Finset.sum_comm (s := B) (t := T)] at htot
  have hmain : ∑ I ∈ B, (if I = 1 then (1 : ℝ) else 0) ≤ 1 := by
    rw [Finset.sum_ite_eq']
    split <;> norm_num
  have hrest : ∑ P ∈ T, ∑ I ∈ B, (if P.1 ∣ I then rwgt I else 0) ≤
      (1/2)*raySum X S := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hT (raySum_nonneg X S))
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun P _ => ?_
    rw [← Finset.sum_filter]
    exact rayMultiples X S P
  change raySum X S ≤ _ at htot
  linarith only [htot,hmain,hrest]

lemma ray_prime_div (K : Type) [Field K] [NumberField K] :
    ¬ Summable (fun P : RP K => (rn P : ℝ)⁻¹) := by
  intro hs
  obtain ⟨S,hS⟩ := summable_iff_vanishing_norm.mp hs (1/2) (by norm_num)
  apply ray_ideal_div K
  refine summable_of_sum_le (c := (2 : ℝ)^S.card * 2) rwgt_pos ?_
  intro u
  let X := ∑ I ∈ u, Ideal.absNorm I
  have hsub : u.erase 0 ⊆ rayBox X (∅ : Finset (RP K)) := by
    intro I hi
    obtain ⟨hne,hmem⟩ := Finset.mem_erase.mp hi
    refine (rayBox_iff _ _ _).mpr ⟨Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem,hne,?_⟩
    simp
  change ∑ I ∈ u, rwgt I ≤ _
  have he : ∑ I ∈ u, rwgt I = ∑ I ∈ u.erase 0, rwgt I := by
    by_cases h : 0 ∈ u
    · simpa [rwgt] using (Finset.sum_erase_add u rwgt h).symm
    · rw [Finset.erase_eq_of_notMem h]
  rw [he]
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun I _ _ => rwgt_pos I)).trans
    ((ray_restore X S).trans (mul_le_mul_of_nonneg_left (ray_tail X S hS) (by positivity)))

end PrimeReciprocals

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

theorem ray_estimates : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro K _ _
  exact ⟨ray_ps K, ray_prime_div K, ray_exclusions K⟩

end

end Ray

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H3 := Ray.ray_estimates
