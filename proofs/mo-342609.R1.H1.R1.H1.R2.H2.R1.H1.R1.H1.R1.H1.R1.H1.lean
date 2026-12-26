import OMAReductions.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1

open Finset

/-- If 5, 7, 11, 13 all lie in the support, the lower window bound fails. -/
lemma window_fails (S : Finset ℕ) (hpos : ∀ p ∈ S, 0 < p)
    (hT : ({5, 7, 11, 13} : Finset ℕ) ⊆ S)
    (hlow : ∏ p ∈ S, (p * p + p + 1) ≤
      (∏ p ∈ S, p) * (∏ p ∈ S, p + ∏ p ∈ S, (p - 1))) : False := by
  have e1 := Finset.prod_sdiff (f := fun p : ℕ => p * p + p + 1) hT
  have e2 := Finset.prod_sdiff (f := fun p : ℕ => p) hT
  have e3 := Finset.prod_sdiff (f := fun p : ℕ => p - 1) hT
  have c1 : ∏ p ∈ ({5, 7, 11, 13} : Finset ℕ), (p * p + p + 1) = 43007013 := by decide +kernel
  have c2 : ∏ p ∈ ({5, 7, 11, 13} : Finset ℕ), p = 5005 := by decide +kernel
  have c3 : ∏ p ∈ ({5, 7, 11, 13} : Finset ℕ), (p - 1) = 2880 := by decide +kernel
  have hR : 0 < ∏ p ∈ S \ {5, 7, 11, 13}, p :=
    Finset.prod_pos fun p hp => hpos p (Finset.mem_sdiff.mp hp).1
  have h3 : ∏ p ∈ S \ {5, 7, 11, 13}, (p - 1) ≤ ∏ p ∈ S \ {5, 7, 11, 13}, p :=
    Finset.prod_le_prod' fun p _ => Nat.sub_le p 1
  have h1 : (∏ p ∈ S \ {5, 7, 11, 13}, p) * (∏ p ∈ S \ {5, 7, 11, 13}, p) ≤
      ∏ p ∈ S \ {5, 7, 11, 13}, (p * p + p + 1) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod' fun p _ => by omega
  simp only [c1, c2, c3] at e1 e2 e3
  rw [← e1, ← e2, ← e3] at hlow
  generalize ∏ p ∈ S \ {5, 7, 11, 13}, (p * p + p + 1) = A at *
  generalize ∏ p ∈ S \ {5, 7, 11, 13}, (p - 1) = C at *
  generalize ∏ p ∈ S \ {5, 7, 11, 13}, p = B at *
  have m : B * C ≤ B * B := Nat.mul_le_mul_left B h3
  have q : 0 < B * B := Nat.mul_pos hR hR
  nlinarith [m, q, h1, hlow]

end OMA.P_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro u hodd _ _ _ _ h5 _ h7 _ h11 _ h13 _ hlow _
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact absurd hodd (by decide)
  refine OMA.P_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1.window_fails u.primeFactors
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos) ?_ hlow
  intro p hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hu0⟩
  · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h7, hu0⟩
  · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h11, hu0⟩
  · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h13, hu0⟩
