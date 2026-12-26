import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Reduction Erdos5.erdos_5.variants.banks_freiberg_maynard.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- of step Erdos5.erdos_5.variants.banks_freiberg_maynard.R2.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2
-- Source: Davenport, Multiplicative Number Theory, Chapters 5 and 28.
-- Credit: @bigdegenenergy

/-!
The step bounds the sum of `|ψ(x, χ)|` over the nonprincipal characters mod `q` of conductor
at most `T` by `T ^ 3 E + T ^ 2 q log x`.

* `H1` is the bound for one character: `|ψ(x, χ)| ≤ T E + q log x`. The primitive character
  `χ*` mod `d = cond χ ≤ T` is nonprincipal, so `ψ(x, χ*) = ∑_a χ*(a) (ψ(x; d, a) - ψ(x)/φ(d))`
  has size at most `φ(d) E ≤ T E`. The characters `χ` and `χ*` differ only at the prime powers
  that divide `q`, whose total weight is at most `ω(q) log x ≤ q log x`.
* `H2` is the count: at most `T ^ 2` characters mod `q` have conductor at most `T`, since each
  one is induced by a character mod some `d ≤ T`.

`main` multiplies the two bounds.
-/

open Real

namespace OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-- One nonprincipal character of conductor at most `T`. -/
def H1 : Prop :=
  ∀ q : ℕ, 0 < q → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ∀ x : ℕ, ∀ T E : ℝ, 1 ≤ T → 0 ≤ E →
    (χ.conductor : ℝ) ≤ T →
    (∀ d : ℕ, 0 < d → (d : ℝ) ≤ T → ∀ a : ℕ, Nat.Coprime a d →
      |(∑ n ∈ (Finset.Icc 1 x).filter (fun n => n % d = a % d),
          ArithmeticFunction.vonMangoldt n) -
        (∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt n) / (d.totient : ℝ)| ≤ E) →
    ‖∑ n ∈ Finset.Icc 1 x, χ (n : ZMod q) * ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)‖ ≤
      T * E + (q : ℝ) * log (x : ℝ)

open scoped Classical in
/-- At most `T ^ 2` characters mod `q` have conductor at most `T`. -/
def H2 : Prop :=
  ∀ q : ℕ, 0 < q → ∀ T : ℝ, 1 ≤ T →
    (((Finset.univ.filter fun χ : DirichletCharacter ℂ q => ¬ T < (χ.conductor : ℝ)).card : ℕ) :
      ℝ) ≤ T ^ 2

open scoped Classical in
theorem main : H1 → H2 →
    OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 q hq x T E hT hE hcls
  have hlog : 0 ≤ log (x : ℝ) := Real.log_natCast_nonneg x
  have hb : 0 ≤ T * E + (q : ℝ) * log (x : ℝ) :=
    add_nonneg (mul_nonneg (by linarith) hE) (mul_nonneg (Nat.cast_nonneg _) hlog)
  have hcard : ((((Finset.univ.filter fun χ : DirichletCharacter ℂ q => χ ≠ 1).filter
      fun χ : DirichletCharacter ℂ q => ¬ T < (χ.conductor : ℝ)).card : ℕ) : ℝ) ≤ T ^ 2 := by
    refine le_trans ?_ (h2 q hq T hT)
    have hs : ((Finset.univ.filter fun χ : DirichletCharacter ℂ q => χ ≠ 1).filter
        fun χ : DirichletCharacter ℂ q => ¬ T < (χ.conductor : ℝ)) ⊆
        Finset.univ.filter fun χ : DirichletCharacter ℂ q => ¬ T < (χ.conductor : ℝ) := by
      intro χ hχ
      rw [Finset.mem_filter] at hχ ⊢
      exact ⟨Finset.mem_univ _, hχ.2⟩
    exact_mod_cast Finset.card_le_card hs
  calc _ ≤ ∑ χ ∈ ((Finset.univ.filter fun χ : DirichletCharacter ℂ q => χ ≠ 1).filter
          fun χ : DirichletCharacter ℂ q => ¬ T < (χ.conductor : ℝ)),
          (T * E + (q : ℝ) * log (x : ℝ)) := by
        apply Finset.sum_le_sum
        intro χ hχ
        rw [Finset.mem_filter, Finset.mem_filter] at hχ
        exact h1 q hq χ hχ.1.2 x T E hT hE (not_lt.mp hχ.2) hcls
    _ = ((((Finset.univ.filter fun χ : DirichletCharacter ℂ q => χ ≠ 1).filter
          fun χ : DirichletCharacter ℂ q => ¬ T < (χ.conductor : ℝ)).card : ℕ) : ℝ) *
          (T * E + (q : ℝ) * log (x : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ T ^ 2 * (T * E + (q : ℝ) * log (x : ℝ)) := mul_le_mul_of_nonneg_right hcard hb
    _ = T ^ 3 * E + T ^ 2 * ((q : ℝ) * log (x : ℝ)) := by ring

end OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_R2_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
