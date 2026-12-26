import OMAReductions.R_Irrational_algebraicIndependent_e_pi_R1_H2_R1
import Mathlib

-- Reused by lts-wiki: OMA.R_Irrational_algebraicIndependent_e_pi_R1_H2_R1.H2 states the same proposition as OMA.R_mo_338884_R1.H1,
-- solved in proofs/mo-338884.R1.H1.lean (LTS 0824946). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/08249460d8b382f9e872efe81d7c7f1977299fb7/proofs/mo-338884.R1.H1.lean (via LTS Wiki)

-- Credit: @longvvy
-- The Lindemann argument below is adapted from the merged proof mo-344265.R1.H1.
-- It uses Galois-invariant subset sums and Mathlib's exponential approximation.

namespace PiTr

open Polynomial

section Galois

variable (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] [IsGalois ℚ K]

lemma rat_of_fixed (x : K) (h : ∀ σ : K ≃ₐ[ℚ] K, σ x = x) : ∃ q : ℚ, (x : ℂ) = q := by
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.1 ((IsGalois.mem_bot_iff_fixed x).2 h)
  exact ⟨q, by rw [← hq]; rfl⟩

variable (R : Finset K)

/-- multiset of nonzero subset sums -/
noncomputable def MK : Multiset K :=
  ((R.powerset.filter (fun S => ∑ x ∈ S, x ≠ 0)).val.map (fun S => ∑ x ∈ S, x))

lemma MK_inv (hR : ∀ σ : K ≃ₐ[ℚ] K, ∀ x ∈ R, σ x ∈ R) (σ : K ≃ₐ[ℚ] K) :
    (MK K R).map σ = MK K R := by
  classical
  set F := R.powerset.filter (fun S => ∑ x ∈ S, x ≠ 0) with hF
  have hinj : Function.Injective (fun S : Finset K => S.image σ) :=
    Finset.image_injective σ.injective
  have hFF : F.image (fun S : Finset K => S.image σ) = F := by
    refine Finset.eq_of_subset_of_card_le (fun T hT => ?_) (Finset.card_image_of_injective _ hinj).ge
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hT
    rw [hF, Finset.mem_filter, Finset.mem_powerset] at hS ⊢
    rw [Finset.sum_image (fun a _ b _ h => σ.injective h), ← map_sum, _root_.map_ne_zero]
    exact ⟨Finset.image_subset_iff.2 fun x hx => hR σ x (hS.1 hx), hS.2⟩
  unfold MK
  rw [← hF, Multiset.map_map]
  conv_rhs => rw [← hFF]
  rw [Finset.image_val_of_injOn (fun a _ b _ h => hinj h), Multiset.map_map]
  refine Multiset.map_congr rfl fun S _ => ?_
  simp only [Function.comp_apply]
  rw [Finset.sum_image (fun a _ b _ h => σ.injective h), map_sum]

lemma coeff_rat (hR : ∀ σ : K ≃ₐ[ℚ] K, ∀ x ∈ R, σ x ∈ R) (n : ℕ) :
    ∃ q : ℚ, (((MK K R).map (fun s => X - C s)).prod.coeff n : ℂ) = q := by
  apply rat_of_fixed
  intro σ
  have h1 : (((MK K R).map (fun s => X - C s)).prod).map (σ : K →+* K) =
      ((MK K R).map (fun s => X - C s)).prod := by
    conv_rhs => rw [← MK_inv K R hR σ]
    simp [Polynomial.map_multiset_prod]
  simpa [Polynomial.coeff_map] using congrArg (coeff · n) h1

lemma sum_rat (hR : ∀ σ : K ≃ₐ[ℚ] K, ∀ x ∈ R, σ x ∈ R) (h : ℤ[X]) :
    ∃ q : ℚ, (((MK K R).map (fun s => aeval s h)).sum : ℂ) = q := by
  apply rat_of_fixed
  intro σ
  rw [map_multiset_sum, Multiset.map_map]
  conv_rhs => rw [← MK_inv K R hR σ, Multiset.map_map]
  congr 1
  exact Multiset.map_congr rfl fun s _ =>
    (aeval_algHom_apply ((σ : K →ₐ[ℚ] K).restrictScalars ℤ) s h).symm

end Galois

lemma int_of_rat_integral (c : ℂ) (q : ℚ) (hq : c = q) (hi : IsIntegral ℤ c) :
    ∃ z : ℤ, c = z := by
  subst hq
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1
    ((isIntegral_algebraMap_iff (R := ℤ) (algebraMap ℚ ℂ).injective (x := q)).1 hi)
  exact ⟨y, by rw [← hy]; simp⟩

lemma norm_sum_le (M : Multiset ℂ) (g : ℂ → ℂ) (b : ℝ) (h : ∀ r ∈ M, ‖g r‖ ≤ b) :
    ‖(M.map g).sum‖ ≤ M.card * b := by
  simpa using (norm_multiset_sum_le (M.map g)).trans
    (Multiset.sum_le_card_nsmul _ b (by simpa using h))

lemma prod_integral (N : ℤ) (M : Multiset ℂ) (h : ∀ r ∈ M, IsIntegral ℤ (N * r)) :
    (M.map (fun r => C (N : ℂ) * X - C ((N : ℂ) * r))).prod ∈
      Polynomial.liftsRing (algebraMap (integralClosure ℤ ℂ) ℂ) := by
  apply Subring.multiset_prod_mem
  intro P hP
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hP
  rw [← Polynomial.lifts_iff_liftsRing, Polynomial.mem_lifts]
  exact ⟨C (N : integralClosure ℤ ℂ) * X - C ⟨N * r, h r hr⟩, by simp⟩

theorem key (M : Multiset ℂ) (k : ℕ) (hk : 0 < k) (N : ℤ) (hN : N ≠ 0)
    (hM0 : ∀ r ∈ M, r ≠ 0)
    (hint : ∀ r ∈ M, IsIntegral ℤ ((N : ℂ) * r))
    (hcoeff : ∀ n, ∃ q : ℚ, ((M.map (fun r => X - C r)).prod.coeff n) = (q : ℂ))
    (hsum : ∀ h : ℤ[X], ∃ q : ℚ, (M.map (fun r => aeval r h)).sum = q)
    (hexp : (M.map Complex.exp).sum = -k) : False := by
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  set Fp : ℂ[X] := (M.map (fun r => C (N : ℂ) * X - C ((N : ℂ) * r))).prod with hFp
  have hFp2 : Fp = C ((N : ℂ) ^ M.card) * (M.map (fun r => X - C r)).prod := by
    simp_rw [hFp, C_mul, ← mul_sub, Multiset.prod_map_mul, Multiset.map_const',
      Multiset.prod_replicate, C_pow]
  have hlift : Fp ∈ Polynomial.lifts (Int.castRingHom ℂ) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    have := prod_integral N M hint
    rw [← Polynomial.lifts_iff_liftsRing, Polynomial.lifts_iff_coeff_lifts, ← hFp] at this
    obtain ⟨y, hy⟩ := this n
    obtain ⟨q, hq⟩ := hcoeff n
    obtain ⟨z, hz⟩ := int_of_rat_integral _ _
      (by rw [hFp2, coeff_C_mul, hq]; push_cast; ring : Fp.coeff n = ((N ^ M.card : ℤ) * q : ℚ))
      (by rw [← hy]; exact y.2)
    exact ⟨z, by rw [hz]; simp⟩
  obtain ⟨f, hf⟩ := hlift
  change f.map (Int.castRingHom ℂ) = Fp at hf
  have hroots : f.aroots ℂ = M := by
    rw [Polynomial.aroots_def, algebraMap_int_eq, hf, hFp2, roots_C_mul _ (pow_ne_zero _ hNc),
      roots_multiset_prod_X_sub_C]
  have hf0 : f.eval 0 ≠ 0 := by
    intro h0
    have h1 : Fp.eval 0 = 0 := by rw [← hf, eval_zero_map, h0, map_zero]
    rw [hFp, eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.map_map] at h1
    obtain ⟨r, hr, h⟩ := Multiset.mem_map.1 h1
    simp at h
    exact h.elim hN (hM0 r hr)
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf0
  set d := f.natDegree
  set m := M.card
  set C0 : ℝ := |(N : ℝ)| ^ d * |c| with hC0
  have hC0nn : 0 ≤ C0 := by positivity
  have hev : ∀ᶠ j in Filter.atTop, (m * C0 + 1) * (C0 ^ j / (j.factorial : ℝ)) < 1 :=
    ((FloorSemiring.tendsto_pow_div_factorial_atTop C0).const_mul _).eventually
      (gt_mem_nhds (by simp))
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.1 hev
  obtain ⟨p, hpge, hpp⟩ := Nat.exists_infinite_primes (L + k + N.natAbs + (eval 0 f).natAbs + 2)
  obtain ⟨n, hn, gp, hgp, hbound⟩ := hc p (by omega) hpp
  set D := p * d - 1 with hD
  obtain ⟨q, hq⟩ := hsum gp
  have hTint : IsIntegral ℤ ((N : ℂ) ^ D * (M.map (fun r => aeval r gp)).sum) := by
    rw [← Multiset.sum_map_mul_left]
    refine IsIntegral.multiset_sum fun x hx => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    rw [aeval_eq_sum_range' (n := D + 1) (by omega) r, Finset.mul_sum]
    refine IsIntegral.sum _ fun j hj => ?_
    have hjD : j ≤ D := by simp at hj; omega
    have h1 : (N : ℂ) ^ D * (gp.coeff j • r ^ j) =
        ((gp.coeff j * N ^ (D - j) : ℤ) : ℂ) * ((N : ℂ) * r) ^ j := by
      rw [zsmul_eq_mul, mul_pow, ← pow_mul_pow_sub (N : ℂ) hjD]
      push_cast
      ring
    rw [h1]
    have h2 : IsIntegral ℤ (((gp.coeff j * N ^ (D - j) : ℤ) : ℂ)) := by
      simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := gp.coeff j * N ^ (D - j))
    exact h2.mul ((hint r hr).pow j)
  obtain ⟨t, ht⟩ := int_of_rat_integral _ (((N ^ D : ℤ) : ℚ) * q)
    (by rw [hq]; push_cast; ring) hTint
  have herr : ‖(M.map (fun r => n • Complex.exp r - p • aeval r gp)).sum‖ ≤
      m * (c ^ p / ((p - 1).factorial : ℝ)) :=
    norm_sum_le M _ _ (fun r hr => hbound (by rw [hroots]; exact hr))
  set Z : ℤ := n * k * N ^ D + p * t with hZ
  have hZc : (Z : ℂ) = -((N : ℂ) ^ D *
      (M.map (fun r => n • Complex.exp r - p • aeval r gp)).sum) := by
    simp_rw [zsmul_eq_mul, nsmul_eq_mul]
    rw [Multiset.sum_map_sub, Multiset.sum_map_mul_left, Multiset.sum_map_mul_left, hexp, hZ]
    push_cast
    rw [← ht]
    ring
  have hZ0 : Z ≠ 0 := by
    intro hZ0
    have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
    rcases hp'.dvd_or_dvd (⟨-t, by linarith⟩ : (p : ℤ) ∣ n * k * N ^ D) with h | h
    · rcases hp'.dvd_or_dvd h with h | h
      · exact hn h
      · have := Nat.le_of_dvd hk (Int.natCast_dvd_natCast.1 h)
        omega
    · have := Nat.le_of_dvd (Int.natAbs_pos.2 hN) (Int.ofNat_dvd_left.1 (hp'.dvd_of_dvd_pow h))
      omega
  have hZ1 : (1 : ℝ) ≤ ‖(Z : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs hZ0
  rw [hZc, norm_neg, norm_mul, norm_pow, Complex.norm_intCast] at hZ1
  have hcp : c ^ p ≤ |c| ^ p := (le_abs_self _).trans_eq (abs_pow c p)
  have hND : |(N : ℝ)| ^ D ≤ |(N : ℝ)| ^ (p * d) :=
    pow_le_pow_right₀ (by exact_mod_cast Int.one_le_abs hN) (by omega)
  have hmain : (1 : ℝ) ≤ m * (C0 * (C0 ^ (p - 1) / ((p - 1).factorial : ℝ))) := by
    have e1 : m * (C0 * (C0 ^ (p - 1) / ((p - 1).factorial : ℝ))) =
        |(N : ℝ)| ^ (p * d) * (m * (|c| ^ p / ((p - 1).factorial : ℝ))) := by
      obtain ⟨j, hj⟩ : ∃ j, p = j + 1 := ⟨p - 1, by omega⟩
      rw [hC0, hj, Nat.add_sub_cancel, mul_comm (j + 1) d, pow_mul]
      ring
    rw [e1]
    exact hZ1.trans (mul_le_mul hND (herr.trans (by gcongr)) (by positivity) (by positivity))
  linarith [hL (p - 1) (by omega),
    (by positivity : (0 : ℝ) ≤ C0 ^ (p - 1) / ((p - 1).factorial : ℝ))]


theorem pi_transcendental : Transcendental ℚ ((Real.pi : ℝ) : ℂ) := by
  intro hpi
  classical
  set α : ℂ := (Real.pi : ℂ) * Complex.I with hα
  have hαint : IsIntegral ℚ α :=
    (hpi.mul (Complex.isIntegral_int_I.tower_top (A := ℚ)).isAlgebraic).isIntegral
  set P := minpoly ℚ α
  have hP0 : P ≠ 0 := minpoly.ne_zero hαint
  set K := IntermediateField.adjoin ℚ (P.rootSet ℂ)
  have hspl : P.IsSplittingField ℚ K :=
    IntermediateField.adjoin_rootSet_isSplittingField (IsAlgClosed.splits _)
  have : FiniteDimensional ℚ K := IsSplittingField.finiteDimensional K P
  have : IsGalois ℚ K := IsGalois.of_separable_splitting_field (minpoly.irreducible hαint).separable
  set R : Finset K := (P.aroots K).toFinset
  have hR : ∀ σ : K ≃ₐ[ℚ] K, ∀ x ∈ R, σ x ∈ R := by
    intro σ x hx
    rw [Multiset.mem_toFinset, mem_aroots] at hx ⊢
    exact ⟨hx.1, by rw [aeval_algHom_apply, hx.2, map_zero]⟩
  have hαK : α ∈ K := IntermediateField.subset_adjoin _ _ (mem_rootSet.2 ⟨hP0, minpoly.aeval ℚ α⟩)
  have hα'R : (⟨α, hαK⟩ : K) ∈ R := by
    rw [Multiset.mem_toFinset, mem_aroots]
    refine ⟨hP0, Subtype.val_injective ?_⟩
    exact (aeval_algebraMap_apply ℂ (⟨α, hαK⟩ : K) P).symm.trans (minpoly.aeval ℚ α)
  obtain ⟨N, hN0, hN⟩ := exists_integral_multiples ℤ ℚ (MK K R).toFinset
  set F := R.powerset.filter (fun S => ∑ x ∈ S, x ≠ 0)
  set M : Multiset ℂ := (MK K R).map (fun s : K => (s : ℂ)) with hM
  set k := (R.powerset.filter (fun S => ¬ (∑ x ∈ S, x ≠ 0))).card with hk
  have hkpos : 0 < k := by
    rw [hk]
    exact Finset.card_pos.2 ⟨∅, by simp⟩
  have hM0 : ∀ r ∈ M, r ≠ 0 := by
    intro r hr
    rw [hM, MK, Multiset.map_map] at hr
    obtain ⟨S, hS, rfl⟩ := Multiset.mem_map.1 hr
    exact fun h0 => (Finset.mem_filter.1 hS).2 (Subtype.val_injective (by simpa using h0))
  have hint : ∀ r ∈ M, IsIntegral ℤ ((N : ℂ) * r) := by
    intro r hr
    rw [hM] at hr
    obtain ⟨s, hs, rfl⟩ := Multiset.mem_map.1 hr
    simpa [Algebra.smul_def] using (hN s (Multiset.mem_toFinset.2 hs)).algebraMap (B := ℂ)
  have hcoeff : ∀ n, ∃ q : ℚ, ((M.map (fun r => X - C r)).prod.coeff n) = (q : ℂ) := by
    intro n
    obtain ⟨q, hq⟩ := coeff_rat K R hR n
    refine ⟨q, ?_⟩
    rw [← hq, ← IntermediateField.algebraMap_apply, ← coeff_map, Polynomial.map_multiset_prod]
    simp [hM]
  have hsum : ∀ h : ℤ[X], ∃ q : ℚ, (M.map (fun r => aeval r h)).sum = q := by
    intro h
    obtain ⟨q, hq⟩ := sum_rat K R hR h
    exact ⟨q, by simpa [hM, IntermediateField.aeval_coe, Function.comp_def] using hq⟩
  have hexp : (M.map Complex.exp).sum = -k := by
    have h0 : ∏ x ∈ R, (1 + Complex.exp (x : ℂ)) = 0 :=
      Finset.prod_eq_zero hα'R (by simp [hα])
    rw [Finset.prod_one_add] at h0
    simp_rw [← Complex.exp_sum, ← AddSubmonoidClass.coe_finsetSum] at h0
    rw [← Finset.sum_filter_add_sum_filter_not R.powerset (fun S => ∑ x ∈ S, x ≠ 0)] at h0
    have h2 : ∑ S ∈ R.powerset.filter (fun S => ¬ (∑ x ∈ S, x ≠ 0)),
        Complex.exp ((∑ x ∈ S, x : K) : ℂ) = k := by
      rw [hk, Finset.card_eq_sum_ones, Nat.cast_sum]
      exact Finset.sum_congr rfl fun S hS => by simp [of_not_not (Finset.mem_filter.1 hS).2]
    have h3 : (M.map Complex.exp).sum = ∑ S ∈ F, Complex.exp ((∑ x ∈ S, x : K) : ℂ) := by
      rw [hM, MK, Multiset.map_map, Multiset.map_map]
      rfl
    linear_combination h3 + h0 - h2
  exact key M k hkpos N hN0 hM0 hint hcoeff hsum hexp

end PiTr

theorem OMA.solution : OMA.R_Irrational_algebraicIndependent_e_pi_R1_H2_R1.H2 := by
  intro h
  exact PiTr.pi_transcendental (h.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ))
