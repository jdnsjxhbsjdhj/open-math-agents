import OMAReductions.R_oeis_a386424_R1_H1_R1

/-!
Split H3 at w = 300.
-/

namespace OMA.R_oeis_a386424_R1_H1_R1_H3_R1

open OMA.S_oeis_a386424 (pp)
open scoped BigOperators
open Finset ArithmeticFunction
open ArithmeticFunction
open scoped BigOperators
open Finset
open Finset
open ArithmeticFunction
open OMA.S_oeis_a386424 (pp)
open scoped BigOperators
open OMA.R_oeis_a386424_R1 (H1)
open OMA.S_oeis_a386424 (pp)
open Powerful26 (pp_eq_pp_sq_iff)
open OMA.S_oeis_a386424 (pp)
open Powerful26 (pp_eq_pp_sq_iff)
open ArithmeticFunction (sigma sigma_one_apply)
open ArithmeticFunction
open OMA.S_oeis_a386424 (pp)
open OMA.R_oeis_a386424_R1 (sigma_odd pp_ne_of not_four_dvd)
open ArithmeticFunction
open OMA.S_oeis_a386424 (pp)

def H1 : Prop :=
  ∀ w k : ℕ, w ≤ 300 → Odd w → 1 < w → ¬ Squarefree w → Odd k → 7 ≤ k →
    Squarefree k → (w^2).Coprime k → 1173 ≤ w.primeFactors.card →
    (∀ p s : ℕ, p.Prime → Odd p → p-1=2^s →
      2*w.factorization p+k.factorization p =
        ∑ q ∈ w.primeFactors.filter (fun q => q ≡ 1 [MOD p]),
          (2*w.factorization q+1).factorization p) →
    sigma 1 (w^2) ≠ w^2*k

def H2 : Prop :=
  ∀ w k : ℕ, 300 < w → Odd w → 1 < w → ¬ Squarefree w → Odd k → 7 ≤ k →
    Squarefree k → (w^2).Coprime k → 1173 ≤ w.primeFactors.card →
    (∀ p s : ℕ, p.Prime → Odd p → p-1=2^s →
      2*w.factorization p+k.factorization p =
        ∑ q ∈ w.primeFactors.filter (fun q => q ≡ 1 [MOD p]),
          (2*w.factorization q+1).factorization p) →
    sigma 1 (w^2) ≠ w^2*k

theorem main : H1 → H2 → OMA.R_oeis_a386424_R1_H1_R1.H3 := by
  intro h1 h2 w k
  by_cases hle : w ≤ 300
  · exact h1 w k hle
  · exact h2 w k (by omega)

end OMA.R_oeis_a386424_R1_H1_R1_H3_R1
