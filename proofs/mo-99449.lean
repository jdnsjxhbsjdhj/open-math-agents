import OMAStatements.S_mo_99449
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_99449

lemma pair_zero (a b l : ℂ) (h0 : -star b = l * a) (h1 : star a = l * b) : a = 0 ∧ b = 0 := by
  have h : a * star a + b * star b = 0 := by linear_combination a * h1 - b * h0
  have h2 : ((Complex.normSq a + Complex.normSq b : ℝ) : ℂ) = 0 := by
    rw [Complex.ofReal_add, ← Complex.mul_conj, ← Complex.mul_conj]
    exact h
  have h3 : Complex.normSq a + Complex.normSq b = 0 := by exact_mod_cast h2
  have ha := Complex.normSq_nonneg a
  have hb := Complex.normSq_nonneg b
  exact ⟨Complex.normSq_eq_zero.mp (by linarith), Complex.normSq_eq_zero.mp (by linarith)⟩

open scoped ComplexOrder in
lemma vec_zero (y : Fin 3 → ℂ) (s : ∑ i, star (y i) * y i = 0) : y = 0 :=
  dotProduct_star_self_eq_zero.mp (by simpa [dotProduct, mul_comm] using s)

lemma coeff_six : MvPolynomial.coeff (Finsupp.single 0 2 + Finsupp.single 1 2)
    ((3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 + 3 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 :
      MvPolynomial (Fin 2) ℤ) * (MvPolynomial.X 0 + MvPolynomial.X 1)) = 6 := by
  have key : ∀ (i j : ℕ) (c : ℤ), (MvPolynomial.C c * (MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j) :
      MvPolynomial (Fin 2) ℤ) =
      MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 j) c := by
    intro i j c
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul, MvPolynomial.C_mul_monomial]
    simp
  have e : ((3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 +
      3 * MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℤ) *
      (MvPolynomial.X 0 + MvPolynomial.X 1)) =
      MvPolynomial.C 3 * (MvPolynomial.X 0 ^ 3 * MvPolynomial.X 1 ^ 1) +
      MvPolynomial.C 6 * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2) +
      MvPolynomial.C 3 * (MvPolynomial.X 0 ^ 1 * MvPolynomial.X 1 ^ 3) := by
    have h3 : (MvPolynomial.C 3 : MvPolynomial (Fin 2) ℤ) = 3 := map_ofNat _ 3
    have h6 : (MvPolynomial.C 6 : MvPolynomial (Fin 2) ℤ) = 6 := map_ofNat _ 6
    rw [h3, h6]; ring
  have n1 : (Finsupp.single 0 3 + Finsupp.single 1 1 : Fin 2 →₀ ℕ) ≠
      Finsupp.single 0 2 + Finsupp.single 1 2 := by
    intro h; have := DFunLike.congr_fun h 0; simp at this
  have n2 : (Finsupp.single 0 1 + Finsupp.single 1 3 : Fin 2 →₀ ℕ) ≠
      Finsupp.single 0 2 + Finsupp.single 1 2 := by
    intro h; have := DFunLike.congr_fun h 0; simp at this
  rw [e, key, key, key, MvPolynomial.coeff_add, MvPolynomial.coeff_add,
    MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial,
    if_neg n1, if_neg n2, if_pos rfl]
  norm_num

end OMA_Helpers

open OMA.S_mo_99449 in
theorem OMA.solution : type_of% @OMA.S_mo_99449.main := by
  intro k z x y
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, by decide, by norm_num⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨by ring, by decide, OMA_Helpers.coeff_six⟩⟩
  · rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨k, by norm_num⟩
  · have : (2 * k) ^ 2 = 4 * k ^ 2 := by ring
    omega
  · rw [Polynomial.coeff_one_add_X_pow]; norm_num [Nat.choose]
  · rw [Polynomial.coeff_one_add_X_pow]; norm_num [Nat.choose]
  · rw [Polynomial.coeff_one_add_X_pow]; norm_num [Nat.choose]
  · funext i; fin_cases i <;> simp [tauS4]
  · intro c; funext i; fin_cases i <;> simp [tauS4]
  · simp [tauS4, Fin.sum_univ_four, Complex.normSq_conj]; ring
  · intro hz lam h
    apply hz
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    obtain ⟨a, b⟩ := OMA_Helpers.pair_zero (z 0) (z 1) lam h0 h1
    obtain ⟨c, d⟩ := OMA_Helpers.pair_zero (z 2) (z 3) lam h2 h3
    funext i; fin_cases i <;> assumption
  · intro _ hy h
    exact hy (Prod.ext_iff.mp h).1
  · intro h
    have h' := congrArg star h
    simp only [cdot3, tauCP2, Fin.sum_univ_three, star_add, star_mul', star_zero] at h' ⊢
    linear_combination -h'
  · refine Prod.ext ?_ ?_ <;> funext i <;> simp [tauCP2]
  · intro c
    refine Prod.ext ?_ ?_ <;> funext i <;> simp [tauCP2]
  · rintro _ hy h lam mu ⟨h1, -⟩
    apply hy
    have e : ∀ i, star (y i) = lam * x i := fun i => congrFun h1 i
    have s : ∑ i, star (y i) * y i = 0 := by
      simp only [e, mul_assoc, ← Finset.mul_sum]
      change lam * cdot3 x y = 0
      rw [h, mul_zero]
    exact OMA_Helpers.vec_zero y s
