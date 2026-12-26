import OMAStatements.S_mo_269348
import Mathlib

open Polynomial

namespace OMA_Helpers

lemma clear (q : ℚ[X]) : ∃ d : ℤ, d ≠ 0 ∧ ∃ r : ℤ[X],
    r.map (algebraMap ℤ ℚ) = C (algebraMap ℤ ℚ d) * q := by
  obtain ⟨b, hb⟩ := IsLocalization.integerNormalization_map_to_map (nonZeroDivisors ℤ) q
  refine ⟨b, nonZeroDivisors.coe_ne_zero b, _, hb.trans ?_⟩
  ext i
  simp [Submonoid.smul_def]

lemma bez (p : ℤ[X]) (h : ∀ n : ℕ, 0 < n → ¬ cyclotomic n ℤ ∣ p) (N : ℕ) (hN : 0 < N) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ a b : ℤ[X], a * p + b * (X ^ N - 1) = C m := by
  have hc : IsCoprime (p.map (algebraMap ℤ ℚ)) (X ^ N - 1 : ℚ[X]) := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hN]
    refine IsCoprime.prod_right fun i hi => ?_
    have hi0 : 0 < i := Nat.pos_of_mem_divisors hi
    refine ((cyclotomic.irreducible_rat hi0).coprime_iff_not_dvd.2 ?_).symm
    intro hd
    apply h i hi0
    rw [← map_cyclotomic i (algebraMap ℤ ℚ)] at hd
    exact (Polynomial.map_dvd_map _ (algebraMap ℤ ℚ).injective_int (cyclotomic.monic i ℤ)).1 hd
  obtain ⟨u, v, huv⟩ := hc
  obtain ⟨d, hd, a, ha⟩ := clear u
  obtain ⟨e, he, b, hb⟩ := clear v
  refine ⟨d * e, mul_ne_zero hd he, C e * a, C d * b, ?_⟩
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow,
    map_X, Polynomial.map_one, map_C, ha, hb, C_mul]
  linear_combination (C (algebraMap ℤ ℚ d) * C (algebraMap ℤ ℚ e)) * huv

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_269348.main := by
  intro p
  constructor
  · intro h N hN
    obtain ⟨m, hm, a, b, hab⟩ := OMA_Helpers.bez p h N hN
    refine ⟨m, hm, ?_⟩
    intro G _ s x hx hs
    have h1 := congrArg (fun q => aeval s q x) hab
    simpa [hx, hs] using h1.symm
  · intro h n hn hd
    obtain ⟨m, hm, H⟩ := h n hn
    have hz := Complex.isPrimitiveRoot_exp n hn.ne'
    generalize Complex.exp _ = z at hz
    have hr : aeval z p = 0 := by
      obtain ⟨q, rfl⟩ := hd
      have : aeval z (cyclotomic n ℤ) = 0 := by
        have := hz.isRoot_cyclotomic hn
        rw [← map_cyclotomic n (algebraMap ℤ ℂ), IsRoot.def, eval_map_algebraMap] at this
        exact this
      rw [map_mul, this, zero_mul]
    have := H ℂ (Algebra.lmul ℤ ℂ z) 1 ?_ ?_
    · simp at this
      exact hm this
    · have h2 := aeval_algHom_apply (Algebra.lmul ℤ ℂ) z p
      rw [hr, map_zero] at h2
      have h3 := congrArg (fun f : Module.End ℤ ℂ => f 1) h2
      simpa using h3
    · rw [← map_pow, hz.pow_eq_one]
      simp
