import OMAReductions.R_oeis_a386424_R1_H1_R1

/-!
Split H2 at w = 300.
-/

namespace OMA.R_oeis_a386424_R1_H1_R1_H2_R1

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
  ∀ w : ℕ, w ≤ 300 → Odd w → 1 < w → ¬ Squarefree w → (w^2).Coprime 5 →
    179 ≤ w.primeFactors.card →
    (∑ q ∈ w.primeFactors.filter (fun q => q ≡ 1 [MOD 5]),
      (2*w.factorization q+1).factorization 5) = 1 →
    sigma 1 (w^2) ≠ w^2*5

def H2 : Prop :=
  ∀ w : ℕ, 300 < w → Odd w → 1 < w → ¬ Squarefree w → (w^2).Coprime 5 →
    179 ≤ w.primeFactors.card →
    (∑ q ∈ w.primeFactors.filter (fun q => q ≡ 1 [MOD 5]),
      (2*w.factorization q+1).factorization 5) = 1 →
    sigma 1 (w^2) ≠ w^2*5

theorem main : H1 → H2 → OMA.R_oeis_a386424_R1_H1_R1.H2 := by
  intro h1 h2 w
  by_cases hle : w ≤ 300
  · exact h1 w hle
  · exact h2 w (by omega)

end OMA.R_oeis_a386424_R1_H1_R1_H2_R1
