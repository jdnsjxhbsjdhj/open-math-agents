import OMAReductions.R_mo_262380_R1_H1_R1_H1_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_mo_262380_R1_H1_R1_H1_R1_H2_R1

open Finset Polynomial

def H1 : Prop :=
  ∀ p t : ℕ, p ≤ 300 → p.Prime → 7≤p → 5≤t → t+4≤p → 2*p.totient≤t^2-1 →
    p ≤ 12*((p-1-t).factorial*2^(p-t))+40 →
    ¬(cyclotomic p (ZMod 2))^2 ∣ (∑ n ∈ range (t), ∏ j ∈ Icc 1 n, (X : (ZMod 2)[X])*(1+X^j)^2)

def H2 : Prop :=
  ∀ p t : ℕ, 300 < p → p.Prime → 7≤p → 5≤t → t+4≤p → 2*p.totient≤t^2-1 →
    p ≤ 12*((p-1-t).factorial*2^(p-t))+40 →
    ¬(cyclotomic p (ZMod 2))^2 ∣ (∑ n ∈ range (t), ∏ j ∈ Icc 1 n, (X : (ZMod 2)[X])*(1+X^j)^2)

theorem main : H1 → H2 → OMA.R_mo_262380_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 p t
  by_cases hle : p ≤ 300
  · exact h1 p t hle
  · exact h2 p t (by omega)

end OMA.R_mo_262380_R1_H1_R1_H1_R1_H2_R1
