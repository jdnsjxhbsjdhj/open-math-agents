import OMAReductions.R_mo_262380_R1_H1_R1_H1_R1

/-!
Split H1 at u = 300.
-/

namespace OMA.R_mo_262380_R1_H1_R1_H1_R1_H1_R1

open Finset Polynomial

def H1 : Prop :=
  ∀ u t : ℕ, u ≤ 300 → Odd u → 7≤u → ¬u.Prime → 5≤t → t+2≤u → 2*u.totient≤t^2-1 →
    ¬(cyclotomic u (ZMod 2))^2 ∣ (∑ n ∈ range (t), ∏ j ∈ Icc 1 n, (X : (ZMod 2)[X])*(1+X^j)^2)

def H2 : Prop :=
  ∀ u t : ℕ, 300 < u → Odd u → 7≤u → ¬u.Prime → 5≤t → t+2≤u → 2*u.totient≤t^2-1 →
    ¬(cyclotomic u (ZMod 2))^2 ∣ (∑ n ∈ range (t), ∏ j ∈ Icc 1 n, (X : (ZMod 2)[X])*(1+X^j)^2)

theorem main : H1 → H2 → OMA.R_mo_262380_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 u t
  by_cases hle : u ≤ 300
  · exact h1 u t hle
  · exact h2 u t (by omega)

end OMA.R_mo_262380_R1_H1_R1_H1_R1_H1_R1
