import OMAReductions.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @chrisneeley

open Polynomial
open OMA.S_arxiv_2009_08622

private lemma rat_poly_of_integral_over_int {q : ℚ[X]} {A B : ℤ[X]}
    (h : q ^ 3 + A.map (Int.castRingHom ℚ) * q + B.map (Int.castRingHom ℚ) = 0) :
    ∃ r₀ : ℤ[X], r₀.map (Int.castRingHom ℚ) = q := by
  classical
  -- Clear denominators of q using the product of denominators of its coefficients
  let D : ℕ := ∏ i ∈ q.support, (q.coeff i).den
  have hDpos : 0 < D := Finset.prod_pos fun i _ => (q.coeff i).pos
  have hmul : ∀ i : ℕ, ∃ z : ℤ, (z : ℚ) = (D : ℚ) * q.coeff i := by
    intro i
    by_cases hi : i ∈ q.support
    · have hdvd : (q.coeff i).den ∣ D := Finset.dvd_prod_of_mem _ hi
      obtain ⟨k, hk⟩ := hdvd
      refine ⟨(q.coeff i).num * (k : ℤ), ?_⟩
      have hq : (q.coeff i) * ((q.coeff i).den : ℚ) = ((q.coeff i).num : ℚ) := Rat.mul_den_eq_num _
      rw [hk]
      push_cast
      linear_combination (k : ℚ) * hq.symm
    · rw [Polynomial.notMem_support_iff.mp hi]
      exact ⟨0, by simp⟩
  -- Build an integer polynomial f with f.map ι = C (D : ℚ) * q
  let f : ℤ[X] := ∑ i ∈ q.support, Polynomial.monomial i (Classical.choose (hmul i))
  have hf : f.map (Int.castRingHom ℚ) = Polynomial.C (D : ℚ) * q := by
    ext i
    simp only [f, Polynomial.map_sum, Polynomial.finset_sum_coeff, Polynomial.map_monomial,
      Polynomial.coeff_monomial, Polynomial.coeff_C_mul]
    by_cases hi : i ∈ q.support
    · rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, eq_intCast]
        exact Classical.choose_spec (hmul i)
      · intro j _ hji; simp [hji]
      · intro hni; exact absurd hi hni
    · rw [Polynomial.notMem_support_iff.mp hi, mul_zero, Finset.sum_eq_zero]
      intro j hj
      have hji : j ≠ i := fun heq => hi (heq ▸ hj)
      simp [hji]
  -- Now prove by strong induction on D that if 0 < D and f ∈ ℤ[X] has f.map ι = C D * q, then q ∈ ℤ[X]
  suffices H : ∀ d : ℕ, 0 < d → ∀ g : ℤ[X], g.map (Int.castRingHom ℚ) = Polynomial.C (d : ℚ) * q →
      ∃ r₀ : ℤ[X], r₀.map (Int.castRingHom ℚ) = q from H D hDpos f hf
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hdpos g hg
    by_cases hd1 : d = 1
    · subst hd1
      exact ⟨g, by simpa using hg⟩
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hd1
      obtain ⟨d', hd'⟩ := hpd
      have hd'pos : 0 < d' := by
        rcases Nat.eq_zero_or_pos d' with rfl | hpos
        · simp at hd'; omega
        · exact hpos
      have hd'lt : d' < d := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      -- Show p divides every coefficient of g using g^3 + d^2 A g + d^3 B = 0 in ℤ[X]
      have hpoly_q : (g ^ 3 + Polynomial.C ((d : ℤ) ^ 2) * A * g + Polynomial.C ((d : ℤ) ^ 3) * B).map
          (Int.castRingHom ℚ) = 0 := by
        have hC2 : (Polynomial.C ((d : ℤ) ^ 2)).map (Int.castRingHom ℚ) = Polynomial.C (d : ℚ) ^ 2 := by
          simp
        have hC3 : (Polynomial.C ((d : ℤ) ^ 3)).map (Int.castRingHom ℚ) = Polynomial.C (d : ℚ) ^ 3 := by
          simp
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, hC2, hC3, hg]
        calc (Polynomial.C (d : ℚ) * q) ^ 3 +
              Polynomial.C (d : ℚ) ^ 2 * A.map (Int.castRingHom ℚ) * (Polynomial.C (d : ℚ) * q) +
              Polynomial.C (d : ℚ) ^ 3 * B.map (Int.castRingHom ℚ)
            = Polynomial.C (d : ℚ) ^ 3 *
                (q ^ 3 + A.map (Int.castRingHom ℚ) * q + B.map (Int.castRingHom ℚ)) := by ring
          _ = 0 := by rw [h, mul_zero]
      have hpoly_z : g ^ 3 + Polynomial.C ((d : ℤ) ^ 2) * A * g + Polynomial.C ((d : ℤ) ^ 3) * B = 0 := by
        apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
        simpa using hpoly_q
      haveI : Fact p.Prime := ⟨hp⟩
      have hmod : (g.map (Int.castRingHom (ZMod p))) ^ 3 = 0 := by
        have h0 := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) hpoly_z
        have hdp : (Int.castRingHom (ZMod p)) (d : ℤ) = 0 := by
          simp [hd']
        simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
          Polynomial.map_zero, map_pow, hdp, zero_pow (by decide : 2 ≠ 0),
          zero_pow (by decide : 3 ≠ 0), map_zero, zero_mul, add_zero] at h0
        exact h0
      have hg0 : g.map (Int.castRingHom (ZMod p)) = 0 := by
        have hmul0 : g.map (Int.castRingHom (ZMod p)) *
            (g.map (Int.castRingHom (ZMod p)) * g.map (Int.castRingHom (ZMod p))) = 0 := by
          simpa [pow_succ, pow_zero, mul_assoc] using hmod
        rcases mul_eq_zero.mp hmul0 with h1 | h2
        · exact h1
        · exact (mul_eq_zero.mp h2).elim id id
      have hdiv : ∀ i, (p : ℤ) ∣ g.coeff i := by
        intro i
        have hc := congrArg (fun u => u.coeff i) hg0
        simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast,
          ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
        exact hc
      let g' : ℤ[X] := ∑ i ∈ g.support, Polynomial.monomial i (g.coeff i / (p : ℤ))
      have hg' : Polynomial.C (p : ℤ) * g' = g := by
        ext i
        simp only [g', Polynomial.coeff_C_mul, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial]
        by_cases hi : i ∈ g.support
        · rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte]
            exact Int.mul_ediv_cancel' (hdiv i)
          · intro j _ hji; simp [hji]
          · intro hni; exact absurd hi hni
        · rw [Polynomial.notMem_support_iff.mp hi, Finset.sum_eq_zero, mul_zero]
          intro j hj
          have hji : j ≠ i := fun heq => hi (heq ▸ hj)
          simp [hji]
      have hg'_map : g'.map (Int.castRingHom ℚ) = Polynomial.C (d' : ℚ) * q := by
        have hpq : Polynomial.C (p : ℚ) ≠ 0 := by
          simp [Nat.cast_ne_zero.mpr hp.ne_zero]
        apply mul_left_cancel₀ hpq
        calc Polynomial.C (p : ℚ) * g'.map (Int.castRingHom ℚ)
            = (Polynomial.C (p : ℤ) * g').map (Int.castRingHom ℚ) := by simp
          _ = g.map (Int.castRingHom ℚ) := by rw [hg']
          _ = Polynomial.C (d : ℚ) * q := hg
          _ = Polynomial.C (p : ℚ) * (Polynomial.C (d' : ℚ) * q) := by
              rw [hd']; push_cast; rw [map_mul, mul_assoc]
      exact ih d' hd'lt hd'pos g' hg'_map

theorem OMA.solution : OMA.R_arxiv_2009_08622_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro P hΔ g _ r hroot
  have hr_eq : r ^ 3 + (genericCurve P).a₄ * r + (genericCurve P).a₆ = 0 := by
    have h0 : g.eval r = 0 := hroot
    simpa [g] using h0
  -- Step 1: r is integral over ℚ[X], hence lies in ℚ[X] since ℚ[X] is integrally closed
  have hint : IsIntegral ℚ[X] r := by
    refine ⟨X ^ 3 + C (P.1.map (Int.castRingHom ℚ)) * X + C (P.2.map (Int.castRingHom ℚ)), ?_, ?_⟩
    · refine Monic.def.mpr ?_
      have hd : (X ^ 3 + C (P.1.map (Int.castRingHom ℚ)) * X +
          C (P.2.map (Int.castRingHom ℚ)) : (ℚ[X])[X]).natDegree = 3 := by
        compute_degree!
      rw [Polynomial.leadingCoeff, hd]
      simp [Polynomial.coeff_X_pow]
    · simp only [Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_mul, Polynomial.eval₂_C]
      exact hr_eq
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  -- Step 2: q ∈ ℚ[X] satisfies q^3 + A q + B = 0, hence q ∈ ℤ[X]
  have hq_eq : q ^ 3 + P.1.map (Int.castRingHom ℚ) * q + P.2.map (Int.castRingHom ℚ) = 0 := by
    apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
    simp only [map_add, map_mul, map_pow, map_zero, hq]
    exact hr_eq
  obtain ⟨r₀, hr₀⟩ := rat_poly_of_integral_over_int hq_eq
  refine ⟨r₀, by rw [hr₀, hq], ?_⟩
  -- Step 3: -3 r₀^2 - 4 P.1 ≠ 0, otherwise Δ = 0
  intro hdisc
  apply hΔ
  have hA : (genericCurve P).a₄ = -(3 / 4 : RatFunc ℚ) * r ^ 2 := by
    have h4 : (4 : RatFunc ℚ) * (genericCurve P).a₄ = -(3 : RatFunc ℚ) * r ^ 2 := by
      have h0 := congrArg (fun u : ℤ[X] => algebraMap ℚ[X] (RatFunc ℚ) (u.map (Int.castRingHom ℚ))) hdisc
      simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_neg, Polynomial.map_pow,
        Polynomial.map_ofNat, Polynomial.map_zero, map_sub, map_mul, map_neg, map_pow, map_ofNat,
        map_zero, hr₀, hq] at h0
      change -3 * r ^ 2 - 4 * (genericCurve P).a₄ = 0 at h0
      linear_combination -h0
    linear_combination (1 / 4 : RatFunc ℚ) * h4
  have hB : (genericCurve P).a₆ = -(1 / 4 : RatFunc ℚ) * r ^ 3 := by
    linear_combination hr_eq - r * hA
  change (genericCurve P).Δ = 0
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂,
    WeierstrassCurve.b₄, WeierstrassCurve.b₆, WeierstrassCurve.b₈, genericCurve]
  rw [show algebraMap ℚ[X] (RatFunc ℚ) (P.1.map (Int.castRingHom ℚ)) = -(3 / 4 : RatFunc ℚ) * r ^ 2 from hA,
      show algebraMap ℚ[X] (RatFunc ℚ) (P.2.map (Int.castRingHom ℚ)) = -(1 / 4 : RatFunc ℚ) * r ^ 3 from hB]
  ring
