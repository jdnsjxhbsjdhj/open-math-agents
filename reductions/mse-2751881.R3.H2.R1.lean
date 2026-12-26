import OMAReductions.R_mse_2751881_R3

/-!
Split H2 at t = 300.
-/

namespace OMA.R_mse_2751881_R3_H2_R1

open Polynomial AdjoinRoot
open Polynomial
open Filter

def H1 : Prop :=
  ∀ t : ℕ, t ≤ 300 → (t%9=2 ∨ t%9=7) → t%2=1 →
    ∃ q d P : ℕ, q.Prime ∧ t^2*q^6=8*t^2-1+54*P ∧
      ((q%8=5 ∧ 2*d=q+1) ∨ (q%8=7 ∧ 2*d=q-1)) ∧
      (IsSquare (P:ZMod q) ∧ (P:ZMod q)≠0) ∧
      (∀ p ∈ d.primeFactors, ¬ (q:ℤ) ∣ ((⟨3,2⟩:Zsqrtd 2)^(2*(d/p))).im) ∧
      (∀ p ∈ P.primeFactors, p%8=3 ∨ p%8=5 → Even (padicValNat p P))

def H2 : Prop :=
  ∀ t : ℕ, 300 < t → (t%9=2 ∨ t%9=7) → t%2=1 →
    ∃ q d P : ℕ, q.Prime ∧ t^2*q^6=8*t^2-1+54*P ∧
      ((q%8=5 ∧ 2*d=q+1) ∨ (q%8=7 ∧ 2*d=q-1)) ∧
      (IsSquare (P:ZMod q) ∧ (P:ZMod q)≠0) ∧
      (∀ p ∈ d.primeFactors, ¬ (q:ℤ) ∣ ((⟨3,2⟩:Zsqrtd 2)^(2*(d/p))).im) ∧
      (∀ p ∈ P.primeFactors, p%8=3 ∨ p%8=5 → Even (padicValNat p P))

theorem main : H1 → H2 → OMA.R_mse_2751881_R3.H2 := by
  intro h1 h2 t
  by_cases hle : t ≤ 300
  · exact h1 t hle
  · exact h2 t (by omega)

end OMA.R_mse_2751881_R3_H2_R1
