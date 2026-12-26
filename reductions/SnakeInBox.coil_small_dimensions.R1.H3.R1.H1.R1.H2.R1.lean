import OMAReductions.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1

/-!
Split tail 50 ≤ n at n = 350.
-/

namespace OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1

open Finset
open SimpleGraph
open Finset SimpleGraph
open scoped Classical
open Finset SimpleGraph
open scoped Classical
open Finset

def H1 : Prop :=
  ∀ n : ℕ, 50 ≤ n → n ≤ 350 → Even n → ∀ p : ℕ → BitVec 6, Function.Periodic p n →
    (∀ s t : ℕ, t<n → t%2=0 → p s=p (s+t) → t=0) →
    (∀ s t : ℕ, t<n → t%2=1 →
      (((p s ^^^ p (s+t)).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ)) ↔ t=1 ∨ t=n-1)) →
    p 0=0 → p 1=0 → p 2=1 → p 3=3 → p 4=7 → p 5=15 → False

def H2 : Prop :=
  ∀ n : ℕ, 350 < n → Even n → ∀ p : ℕ → BitVec 6, Function.Periodic p n →
    (∀ s t : ℕ, t<n → t%2=0 → p s=p (s+t) → t=0) →
    (∀ s t : ℕ, t<n → t%2=1 →
      (((p s ^^^ p (s+t)).toNat ∈ ({0,1,2,4,8,16,32} : Finset ℕ)) ↔ t=1 ∨ t=n-1)) →
    p 0=0 → p 1=0 → p 2=1 → p 3=3 → p 4=7 → p 5=15 → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 350
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_SnakeInBox_coil_small_dimensions_R1_H3_R1_H1_R1_H2_R1
