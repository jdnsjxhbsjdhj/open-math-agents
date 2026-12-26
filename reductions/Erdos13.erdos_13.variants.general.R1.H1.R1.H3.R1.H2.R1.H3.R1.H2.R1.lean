import OMAReductions.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1_H3_R1

/-!
Split tail 3 ≤ r at r = 303.
-/

namespace OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ r : ℕ, 3 ≤ r → r ≤ 303 → r < 2^(2^102 : ℕ) → ∀ V C W D : ℕ, 0 < V → 0 < W → ∃ K : ℕ, ∀ (m : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 ((r+1)*m) → m+K < A.card →
    (∀ j < m, m-j < (A.filter fun a => (r+1)*j < a).card) →
    2*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ m →
    (r+1)*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ 2*m →
    m < (24*r*r*(r+1)+1)*(A.filter (fun a => r*a < (r+1)*m)).card →
    m < (3*r+4)*(A.filter (fun a => 3 ∣ a)).card →
    m < (r+2)*(A.filter (fun a => 2 ∣ a)).card →
    m ≤ V*(A.filter (fun a => if r=3 then 4*m < 377916808*a ∧ (5*a ≤ 4*m ∨ (217*a < 200*m ∧ 5 ∣ a))
      else if 11 ≤ r then (r+2)*a ≤ (r+1)*m else ((4*r-1)*(r+1)+1)*a ≤ (4*r-1)*((r+1)*m))).card+C →
    m ≤ W*(A.filter (fun a => a%4=2)).card+D →
    ∃ a ∈ A, ∃ b : Fin r → ℕ, (∀ i, b i ∈ A ∧ a < b i) ∧ a ∣ ∑ i, b i

def H2 : Prop :=
  ∀ r : ℕ, 303 < r → r < 2^(2^102 : ℕ) → ∀ V C W D : ℕ, 0 < V → 0 < W → ∃ K : ℕ, ∀ (m : ℕ) (A : Finset ℕ),
    A ⊆ Icc 1 ((r+1)*m) → m+K < A.card →
    (∀ j < m, m-j < (A.filter fun a => (r+1)*j < a).card) →
    2*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ m →
    (r+1)*(Ioc (r*m) ((r+1)*m) ∩ A).card ≤ 2*m →
    m < (24*r*r*(r+1)+1)*(A.filter (fun a => r*a < (r+1)*m)).card →
    m < (3*r+4)*(A.filter (fun a => 3 ∣ a)).card →
    m < (r+2)*(A.filter (fun a => 2 ∣ a)).card →
    m ≤ V*(A.filter (fun a => if r=3 then 4*m < 377916808*a ∧ (5*a ≤ 4*m ∨ (217*a < 200*m ∧ 5 ∣ a))
      else if 11 ≤ r then (r+2)*a ≤ (r+1)*m else ((4*r-1)*(r+1)+1)*a ≤ (4*r-1)*((r+1)*m))).card+C →
    m ≤ W*(A.filter (fun a => a%4=2)).card+D →
    ∃ a ∈ A, ∃ b : Fin r → ℕ, (∀ i, b i ∈ A ∧ a < b i) ∧ a ∣ ∑ i, b i

theorem main : H1 → H2 → OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 r hlo
  by_cases hle : r ≤ 303
  · exact h1 r hlo hle
  · exact h2 r (by omega)

end OMA.R_Erdos13_erdos_13_variants_general_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1
