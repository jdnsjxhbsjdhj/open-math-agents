import OMAReductions.R_Erdos128_erdos_128_R2_H3_R5_H2_R1
import Mathlib.Tactic

/-! # Four half-weight regions for the paired cube
The 15-site paired cube carries three literal pairs, seven subset labels and
an involution exchanging its two large shores. Its 48 automorphisms allow
one to sort the literal loads. Group the resulting equal-prefix cube words
in eleven nonnegative folded coordinates. A wall with mask m compares the
sum inside that subset to the sum outside; its two closed sides cover all
equalities. Split first at mask 143, then at 167 on its positive side and
346 on its negative side. The four subproblems ask for a real, feasible
half whose induced edge cost is at most 1/50 times total squared on its
whole specified cone. The proof transports it to arbitrary, possibly
unequal finite fibres with missing edges, then rounds the half integrally.
No finite computation is an assumption. Uses @iskamag's merged R2 and
finite rounding of @bigdegenenergy #260573 and @damred #344721. Only the
paired cube is covered here, not the full four-negative or prize theorem. -/
-- Credit: @damred
namespace OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H2_R1
open Finset SimpleGraph
set_option maxHeartbeats 6000000 in
theorem orient {V : Type} [Fintype V] (G : SimpleGraph V) (f : V → Fin 15) (map : ∀u v,G.Adj u v → (((#[32640,10884,21762,6544,26120,1984,30752,43,45,51,53,75,77,83,85] : Array ℕ)[(f u).val]?).getD 0).testBit (f v).val=true) :
 ∃g : V → Fin 15, (∀u v,G.Adj u v → (((#[32640,10884,21762,6544,26120,1984,30752,43,45,51,53,75,77,83,85] : Array ℕ)[(g u).val]?).getD 0).testBit (g v).val=true) ∧ (let w : Fin 15 → ℝ := fun i => ∑v : V, if g v=i then (1:ℝ) else 0; w 2≤ w 1 ∧ w 4≤ w 3 ∧ w 6≤ w 5 ∧ w 4≤ w 2 ∧ w 6≤ w 4) := by
 classical
 let P : Fin 48 → Fin 15 → Fin 15 := fun t i => ((((#[#[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14],#[0,1,2,3,4,6,5,11,12,13,14,7,8,9,10],#[0,1,2,4,3,5,6,9,10,7,8,13,14,11,12],#[0,1,2,4,3,6,5,13,14,11,12,9,10,7,8],#[0,2,1,3,4,5,6,8,7,10,9,12,11,14,13],#[0,2,1,3,4,6,5,12,11,14,13,8,7,10,9],#[0,2,1,4,3,5,6,10,9,8,7,14,13,12,11],#[0,2,1,4,3,6,5,14,13,12,11,10,9,8,7],#[0,1,2,5,6,3,4,7,8,11,12,9,10,13,14],#[0,1,2,5,6,4,3,9,10,13,14,7,8,11,12],#[0,1,2,6,5,3,4,11,12,7,8,13,14,9,10],#[0,1,2,6,5,4,3,13,14,9,10,11,12,7,8],#[0,2,1,5,6,3,4,8,7,12,11,10,9,14,13],#[0,2,1,5,6,4,3,10,9,14,13,8,7,12,11],#[0,2,1,6,5,3,4,12,11,8,7,14,13,10,9],#[0,2,1,6,5,4,3,14,13,10,9,12,11,8,7],#[0,3,4,1,2,5,6,7,9,8,10,11,13,12,14],#[0,3,4,1,2,6,5,11,13,12,14,7,9,8,10],#[0,3,4,2,1,5,6,8,10,7,9,12,14,11,13],#[0,3,4,2,1,6,5,12,14,11,13,8,10,7,9],#[0,4,3,1,2,5,6,9,7,10,8,13,11,14,12],#[0,4,3,1,2,6,5,13,11,14,12,9,7,10,8],#[0,4,3,2,1,5,6,10,8,9,7,14,12,13,11],#[0,4,3,2,1,6,5,14,12,13,11,10,8,9,7],#[0,3,4,5,6,1,2,7,9,11,13,8,10,12,14],#[0,3,4,5,6,2,1,8,10,12,14,7,9,11,13],#[0,3,4,6,5,1,2,11,13,7,9,12,14,8,10],#[0,3,4,6,5,2,1,12,14,8,10,11,13,7,9],#[0,4,3,5,6,1,2,9,7,13,11,10,8,14,12],#[0,4,3,5,6,2,1,10,8,14,12,9,7,13,11],#[0,4,3,6,5,1,2,13,11,9,7,14,12,10,8],#[0,4,3,6,5,2,1,14,12,10,8,13,11,9,7],#[0,5,6,1,2,3,4,7,11,8,12,9,13,10,14],#[0,5,6,1,2,4,3,9,13,10,14,7,11,8,12],#[0,5,6,2,1,3,4,8,12,7,11,10,14,9,13],#[0,5,6,2,1,4,3,10,14,9,13,8,12,7,11],#[0,6,5,1,2,3,4,11,7,12,8,13,9,14,10],#[0,6,5,1,2,4,3,13,9,14,10,11,7,12,8],#[0,6,5,2,1,3,4,12,8,11,7,14,10,13,9],#[0,6,5,2,1,4,3,14,10,13,9,12,8,11,7],#[0,5,6,3,4,1,2,7,11,9,13,8,12,10,14],#[0,5,6,3,4,2,1,8,12,10,14,7,11,9,13],#[0,5,6,4,3,1,2,9,13,7,11,10,14,8,12],#[0,5,6,4,3,2,1,10,14,8,12,9,13,7,11],#[0,6,5,3,4,1,2,11,7,13,9,12,8,14,10],#[0,6,5,3,4,2,1,12,8,14,10,11,7,13,9],#[0,6,5,4,3,1,2,13,9,11,7,14,10,12,8],#[0,6,5,4,3,2,1,14,10,12,8,13,9,11,7]]:Array (Array (Fin 15)))[t.val]?).getD #[])[i.val]?).getD 0
 let B : Fin 48 → Fin 48 := fun t => ((#[0,1,2,3,4,5,6,7,8,10,9,11,12,14,13,15,16,17,20,21,18,19,22,23,32,36,33,37,34,38,35,39,24,26,28,30,25,27,29,31,40,44,42,46,41,45,43,47]:Array (Fin 48))[t.val]?).getD 0
 have rev : ∀t i,P (B t) (P t i)=i := by decide +kernel
 have inv : ∀t i,P t (P (B t) i)=i := by decide +kernel
 let A : Fin 15 → Fin 15 → Bool := fun i j => (((#[32640,10884,21762,6544,26120,1984,30752,43,45,51,53,75,77,83,85] : Array ℕ)[i.val]?).getD 0).testBit j.val
 have eq : ∀t i j,A (P t i) (P t j)=A i j := by decide +kernel
 let w : Fin 15 → ℝ := fun i => ∑v : V, if f v=i then (1:ℝ) else 0
 have picked : ∃ t : Fin 48, w (P t 2)≤ w (P t 1) ∧ w (P t 4)≤ w (P t 3) ∧ w (P t 6)≤ w (P t 5) ∧ w (P t 4)≤ w (P t 2) ∧ w (P t 6)≤ w (P t 4) := by
  by_cases h0:w 2≤ w 1
  · by_cases h1:w 4≤ w 3
    · by_cases h2:w 6≤ w 5
      · by_cases h3:w 4≤ w 2
        · by_cases h4:w 6≤ w 4
          · by_cases h5:w 4≤ w 2
            · refine ⟨0,?_⟩
              change w 2≤ w 1 ∧ w 4≤ w 3 ∧ w 6≤ w 5 ∧ w 4≤ w 2 ∧ w 6≤ w 4
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨16,?_⟩
              change w 4≤ w 3 ∧ w 2≤ w 1 ∧ w 6≤ w 5 ∧ w 2≤ w 4 ∧ w 6≤ w 2
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
          · by_cases h5:w 6≤ w 2
            · refine ⟨8,?_⟩
              change w 2≤ w 1 ∧ w 6≤ w 5 ∧ w 4≤ w 3 ∧ w 6≤ w 2 ∧ w 4≤ w 6
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨32,?_⟩
              change w 6≤ w 5 ∧ w 2≤ w 1 ∧ w 4≤ w 3 ∧ w 2≤ w 6 ∧ w 4≤ w 2
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
        · by_cases h4:w 6≤ w 2
          · by_cases h5:w 2≤ w 4
            · refine ⟨16,?_⟩
              change w 4≤ w 3 ∧ w 2≤ w 1 ∧ w 6≤ w 5 ∧ w 2≤ w 4 ∧ w 6≤ w 2
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨0,?_⟩
              change w 2≤ w 1 ∧ w 4≤ w 3 ∧ w 6≤ w 5 ∧ w 4≤ w 2 ∧ w 6≤ w 4
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
          · by_cases h5:w 6≤ w 4
            · refine ⟨24,?_⟩
              change w 4≤ w 3 ∧ w 6≤ w 5 ∧ w 2≤ w 1 ∧ w 6≤ w 4 ∧ w 2≤ w 6
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨40,?_⟩
              change w 6≤ w 5 ∧ w 4≤ w 3 ∧ w 2≤ w 1 ∧ w 4≤ w 6 ∧ w 2≤ w 4
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
      · by_cases h3:w 4≤ w 2
        · by_cases h4:w 5≤ w 4
          · by_cases h5:w 4≤ w 2
            · refine ⟨1,?_⟩
              change w 2≤ w 1 ∧ w 4≤ w 3 ∧ w 5≤ w 6 ∧ w 4≤ w 2 ∧ w 5≤ w 4
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨17,?_⟩
              change w 4≤ w 3 ∧ w 2≤ w 1 ∧ w 5≤ w 6 ∧ w 2≤ w 4 ∧ w 5≤ w 2
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
          · by_cases h5:w 5≤ w 2
            · refine ⟨10,?_⟩
              change w 2≤ w 1 ∧ w 5≤ w 6 ∧ w 4≤ w 3 ∧ w 5≤ w 2 ∧ w 4≤ w 5
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨36,?_⟩
              change w 5≤ w 6 ∧ w 2≤ w 1 ∧ w 4≤ w 3 ∧ w 2≤ w 5 ∧ w 4≤ w 2
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
        · by_cases h4:w 5≤ w 2
          · by_cases h5:w 2≤ w 4
            · refine ⟨17,?_⟩
              change w 4≤ w 3 ∧ w 2≤ w 1 ∧ w 5≤ w 6 ∧ w 2≤ w 4 ∧ w 5≤ w 2
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨1,?_⟩
              change w 2≤ w 1 ∧ w 4≤ w 3 ∧ w 5≤ w 6 ∧ w 4≤ w 2 ∧ w 5≤ w 4
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
          · by_cases h5:w 5≤ w 4
            · refine ⟨26,?_⟩
              change w 4≤ w 3 ∧ w 5≤ w 6 ∧ w 2≤ w 1 ∧ w 5≤ w 4 ∧ w 2≤ w 5
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨44,?_⟩
              change w 5≤ w 6 ∧ w 4≤ w 3 ∧ w 2≤ w 1 ∧ w 4≤ w 5 ∧ w 2≤ w 4
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
    · by_cases h2:w 6≤ w 5
      · by_cases h3:w 3≤ w 2
        · by_cases h4:w 6≤ w 3
          · by_cases h5:w 3≤ w 2
            · refine ⟨2,?_⟩
              change w 2≤ w 1 ∧ w 3≤ w 4 ∧ w 6≤ w 5 ∧ w 3≤ w 2 ∧ w 6≤ w 3
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨20,?_⟩
              change w 3≤ w 4 ∧ w 2≤ w 1 ∧ w 6≤ w 5 ∧ w 2≤ w 3 ∧ w 6≤ w 2
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
          · by_cases h5:w 6≤ w 2
            · refine ⟨9,?_⟩
              change w 2≤ w 1 ∧ w 6≤ w 5 ∧ w 3≤ w 4 ∧ w 6≤ w 2 ∧ w 3≤ w 6
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨33,?_⟩
              change w 6≤ w 5 ∧ w 2≤ w 1 ∧ w 3≤ w 4 ∧ w 2≤ w 6 ∧ w 3≤ w 2
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
        · by_cases h4:w 6≤ w 2
          · by_cases h5:w 2≤ w 3
            · refine ⟨20,?_⟩
              change w 3≤ w 4 ∧ w 2≤ w 1 ∧ w 6≤ w 5 ∧ w 2≤ w 3 ∧ w 6≤ w 2
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨2,?_⟩
              change w 2≤ w 1 ∧ w 3≤ w 4 ∧ w 6≤ w 5 ∧ w 3≤ w 2 ∧ w 6≤ w 3
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
          · by_cases h5:w 6≤ w 3
            · refine ⟨28,?_⟩
              change w 3≤ w 4 ∧ w 6≤ w 5 ∧ w 2≤ w 1 ∧ w 6≤ w 3 ∧ w 2≤ w 6
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨42,?_⟩
              change w 6≤ w 5 ∧ w 3≤ w 4 ∧ w 2≤ w 1 ∧ w 3≤ w 6 ∧ w 2≤ w 3
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
      · by_cases h3:w 3≤ w 2
        · by_cases h4:w 5≤ w 3
          · by_cases h5:w 3≤ w 2
            · refine ⟨3,?_⟩
              change w 2≤ w 1 ∧ w 3≤ w 4 ∧ w 5≤ w 6 ∧ w 3≤ w 2 ∧ w 5≤ w 3
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨21,?_⟩
              change w 3≤ w 4 ∧ w 2≤ w 1 ∧ w 5≤ w 6 ∧ w 2≤ w 3 ∧ w 5≤ w 2
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
          · by_cases h5:w 5≤ w 2
            · refine ⟨11,?_⟩
              change w 2≤ w 1 ∧ w 5≤ w 6 ∧ w 3≤ w 4 ∧ w 5≤ w 2 ∧ w 3≤ w 5
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨37,?_⟩
              change w 5≤ w 6 ∧ w 2≤ w 1 ∧ w 3≤ w 4 ∧ w 2≤ w 5 ∧ w 3≤ w 2
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
        · by_cases h4:w 5≤ w 2
          · by_cases h5:w 2≤ w 3
            · refine ⟨21,?_⟩
              change w 3≤ w 4 ∧ w 2≤ w 1 ∧ w 5≤ w 6 ∧ w 2≤ w 3 ∧ w 5≤ w 2
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨3,?_⟩
              change w 2≤ w 1 ∧ w 3≤ w 4 ∧ w 5≤ w 6 ∧ w 3≤ w 2 ∧ w 5≤ w 3
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
          · by_cases h5:w 5≤ w 3
            · refine ⟨30,?_⟩
              change w 3≤ w 4 ∧ w 5≤ w 6 ∧ w 2≤ w 1 ∧ w 5≤ w 3 ∧ w 2≤ w 5
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨46,?_⟩
              change w 5≤ w 6 ∧ w 3≤ w 4 ∧ w 2≤ w 1 ∧ w 3≤ w 5 ∧ w 2≤ w 3
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · by_cases h1:w 4≤ w 3
    · by_cases h2:w 6≤ w 5
      · by_cases h3:w 4≤ w 1
        · by_cases h4:w 6≤ w 4
          · by_cases h5:w 4≤ w 1
            · refine ⟨4,?_⟩
              change w 1≤ w 2 ∧ w 4≤ w 3 ∧ w 6≤ w 5 ∧ w 4≤ w 1 ∧ w 6≤ w 4
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨18,?_⟩
              change w 4≤ w 3 ∧ w 1≤ w 2 ∧ w 6≤ w 5 ∧ w 1≤ w 4 ∧ w 6≤ w 1
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
          · by_cases h5:w 6≤ w 1
            · refine ⟨12,?_⟩
              change w 1≤ w 2 ∧ w 6≤ w 5 ∧ w 4≤ w 3 ∧ w 6≤ w 1 ∧ w 4≤ w 6
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨34,?_⟩
              change w 6≤ w 5 ∧ w 1≤ w 2 ∧ w 4≤ w 3 ∧ w 1≤ w 6 ∧ w 4≤ w 1
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
        · by_cases h4:w 6≤ w 1
          · by_cases h5:w 1≤ w 4
            · refine ⟨18,?_⟩
              change w 4≤ w 3 ∧ w 1≤ w 2 ∧ w 6≤ w 5 ∧ w 1≤ w 4 ∧ w 6≤ w 1
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨4,?_⟩
              change w 1≤ w 2 ∧ w 4≤ w 3 ∧ w 6≤ w 5 ∧ w 4≤ w 1 ∧ w 6≤ w 4
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
          · by_cases h5:w 6≤ w 4
            · refine ⟨25,?_⟩
              change w 4≤ w 3 ∧ w 6≤ w 5 ∧ w 1≤ w 2 ∧ w 6≤ w 4 ∧ w 1≤ w 6
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨41,?_⟩
              change w 6≤ w 5 ∧ w 4≤ w 3 ∧ w 1≤ w 2 ∧ w 4≤ w 6 ∧ w 1≤ w 4
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
      · by_cases h3:w 4≤ w 1
        · by_cases h4:w 5≤ w 4
          · by_cases h5:w 4≤ w 1
            · refine ⟨5,?_⟩
              change w 1≤ w 2 ∧ w 4≤ w 3 ∧ w 5≤ w 6 ∧ w 4≤ w 1 ∧ w 5≤ w 4
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨19,?_⟩
              change w 4≤ w 3 ∧ w 1≤ w 2 ∧ w 5≤ w 6 ∧ w 1≤ w 4 ∧ w 5≤ w 1
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
          · by_cases h5:w 5≤ w 1
            · refine ⟨14,?_⟩
              change w 1≤ w 2 ∧ w 5≤ w 6 ∧ w 4≤ w 3 ∧ w 5≤ w 1 ∧ w 4≤ w 5
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨38,?_⟩
              change w 5≤ w 6 ∧ w 1≤ w 2 ∧ w 4≤ w 3 ∧ w 1≤ w 5 ∧ w 4≤ w 1
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
        · by_cases h4:w 5≤ w 1
          · by_cases h5:w 1≤ w 4
            · refine ⟨19,?_⟩
              change w 4≤ w 3 ∧ w 1≤ w 2 ∧ w 5≤ w 6 ∧ w 1≤ w 4 ∧ w 5≤ w 1
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨5,?_⟩
              change w 1≤ w 2 ∧ w 4≤ w 3 ∧ w 5≤ w 6 ∧ w 4≤ w 1 ∧ w 5≤ w 4
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
          · by_cases h5:w 5≤ w 4
            · refine ⟨27,?_⟩
              change w 4≤ w 3 ∧ w 5≤ w 6 ∧ w 1≤ w 2 ∧ w 5≤ w 4 ∧ w 1≤ w 5
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨45,?_⟩
              change w 5≤ w 6 ∧ w 4≤ w 3 ∧ w 1≤ w 2 ∧ w 4≤ w 5 ∧ w 1≤ w 4
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
    · by_cases h2:w 6≤ w 5
      · by_cases h3:w 3≤ w 1
        · by_cases h4:w 6≤ w 3
          · by_cases h5:w 3≤ w 1
            · refine ⟨6,?_⟩
              change w 1≤ w 2 ∧ w 3≤ w 4 ∧ w 6≤ w 5 ∧ w 3≤ w 1 ∧ w 6≤ w 3
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨22,?_⟩
              change w 3≤ w 4 ∧ w 1≤ w 2 ∧ w 6≤ w 5 ∧ w 1≤ w 3 ∧ w 6≤ w 1
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
          · by_cases h5:w 6≤ w 1
            · refine ⟨13,?_⟩
              change w 1≤ w 2 ∧ w 6≤ w 5 ∧ w 3≤ w 4 ∧ w 6≤ w 1 ∧ w 3≤ w 6
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨35,?_⟩
              change w 6≤ w 5 ∧ w 1≤ w 2 ∧ w 3≤ w 4 ∧ w 1≤ w 6 ∧ w 3≤ w 1
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
        · by_cases h4:w 6≤ w 1
          · by_cases h5:w 1≤ w 3
            · refine ⟨22,?_⟩
              change w 3≤ w 4 ∧ w 1≤ w 2 ∧ w 6≤ w 5 ∧ w 1≤ w 3 ∧ w 6≤ w 1
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨6,?_⟩
              change w 1≤ w 2 ∧ w 3≤ w 4 ∧ w 6≤ w 5 ∧ w 3≤ w 1 ∧ w 6≤ w 3
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
          · by_cases h5:w 6≤ w 3
            · refine ⟨29,?_⟩
              change w 3≤ w 4 ∧ w 6≤ w 5 ∧ w 1≤ w 2 ∧ w 6≤ w 3 ∧ w 1≤ w 6
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨43,?_⟩
              change w 6≤ w 5 ∧ w 3≤ w 4 ∧ w 1≤ w 2 ∧ w 3≤ w 6 ∧ w 1≤ w 3
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
      · by_cases h3:w 3≤ w 1
        · by_cases h4:w 5≤ w 3
          · by_cases h5:w 3≤ w 1
            · refine ⟨7,?_⟩
              change w 1≤ w 2 ∧ w 3≤ w 4 ∧ w 5≤ w 6 ∧ w 3≤ w 1 ∧ w 5≤ w 3
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨23,?_⟩
              change w 3≤ w 4 ∧ w 1≤ w 2 ∧ w 5≤ w 6 ∧ w 1≤ w 3 ∧ w 5≤ w 1
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
          · by_cases h5:w 5≤ w 1
            · refine ⟨15,?_⟩
              change w 1≤ w 2 ∧ w 5≤ w 6 ∧ w 3≤ w 4 ∧ w 5≤ w 1 ∧ w 3≤ w 5
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨39,?_⟩
              change w 5≤ w 6 ∧ w 1≤ w 2 ∧ w 3≤ w 4 ∧ w 1≤ w 5 ∧ w 3≤ w 1
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
        · by_cases h4:w 5≤ w 1
          · by_cases h5:w 1≤ w 3
            · refine ⟨23,?_⟩
              change w 3≤ w 4 ∧ w 1≤ w 2 ∧ w 5≤ w 6 ∧ w 1≤ w 3 ∧ w 5≤ w 1
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨7,?_⟩
              change w 1≤ w 2 ∧ w 3≤ w 4 ∧ w 5≤ w 6 ∧ w 3≤ w 1 ∧ w 5≤ w 3
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
          · by_cases h5:w 5≤ w 3
            · refine ⟨31,?_⟩
              change w 3≤ w 4 ∧ w 5≤ w 6 ∧ w 1≤ w 2 ∧ w 5≤ w 3 ∧ w 1≤ w 5
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
            · refine ⟨47,?_⟩
              change w 5≤ w 6 ∧ w 3≤ w 4 ∧ w 1≤ w 2 ∧ w 3≤ w 5 ∧ w 1≤ w 3
              exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith⟩
 obtain ⟨t,sorted⟩:=picked
 let e:Fin 15≃Fin 15:=⟨P t,P (B t),rev t,inv t⟩
 let g:V→ Fin 15:=fun u=>e.symm (f u)
 have back(u:V):P t (g u)=f u:=e.apply_symm_apply _
 refine ⟨g,?_,?_⟩
 · intro u v ed;change A (g u) (g v)=true
   rw[←eq t,back,back];exact map u v ed
 · have count(i:Fin 15):(∑v : V, if g v=i then (1:ℝ) else 0)=w (P t i):=by
    simp only[g,w,Equiv.symm_apply_eq];rfl
   simpa only[count] using sorted

def H1 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (g : V → Fin 15),
 (∀u v,G.Adj u v → (((#[32640,10884,21762,6544,26120,1984,30752,43,45,51,53,75,77,83,85] : Array ℕ)[(g u).val]?).getD 0).testBit (g v).val=true) →
 let w : Fin 15 → ℝ := fun i => ∑v : V, if g v=i then (1:ℝ) else 0
 let group : Fin 15 → Fin 11 := fun i => ((#[10,4,5,6,7,8,9,0,1,2,3,0,1,2,3] : Array (Fin 11))[i.val]?).getD 0
 let z : Fin 11 → ℝ := fun j => ∑i, if group i=j then w i else 0
 let q : ℕ → ℝ := fun m => ∑i : Fin 11, ((if m.testBit i.val then (-1:ℤ) else 1):ℝ)*z i
 (w 2≤ w 1 ∧ w 4≤ w 3 ∧ w 6≤ w 5 ∧ w 4≤ w 2 ∧ w 6≤ w 4) → 0≤ q 143 → 0≤ q 167 → ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2

def H2 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (g : V → Fin 15),
 (∀u v,G.Adj u v → (((#[32640,10884,21762,6544,26120,1984,30752,43,45,51,53,75,77,83,85] : Array ℕ)[(g u).val]?).getD 0).testBit (g v).val=true) →
 let w : Fin 15 → ℝ := fun i => ∑v : V, if g v=i then (1:ℝ) else 0
 let group : Fin 15 → Fin 11 := fun i => ((#[10,4,5,6,7,8,9,0,1,2,3,0,1,2,3] : Array (Fin 11))[i.val]?).getD 0
 let z : Fin 11 → ℝ := fun j => ∑i, if group i=j then w i else 0
 let q : ℕ → ℝ := fun m => ∑i : Fin 11, ((if m.testBit i.val then (-1:ℤ) else 1):ℝ)*z i
 (w 2≤ w 1 ∧ w 4≤ w 3 ∧ w 6≤ w 5 ∧ w 4≤ w 2 ∧ w 6≤ w 4) → 0≤ q 143 → q 167≤0 → ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2

def H3 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (g : V → Fin 15),
 (∀u v,G.Adj u v → (((#[32640,10884,21762,6544,26120,1984,30752,43,45,51,53,75,77,83,85] : Array ℕ)[(g u).val]?).getD 0).testBit (g v).val=true) →
 let w : Fin 15 → ℝ := fun i => ∑v : V, if g v=i then (1:ℝ) else 0
 let group : Fin 15 → Fin 11 := fun i => ((#[10,4,5,6,7,8,9,0,1,2,3,0,1,2,3] : Array (Fin 11))[i.val]?).getD 0
 let z : Fin 11 → ℝ := fun j => ∑i, if group i=j then w i else 0
 let q : ℕ → ℝ := fun m => ∑i : Fin 11, ((if m.testBit i.val then (-1:ℤ) else 1):ℝ)*z i
 (w 2≤ w 1 ∧ w 4≤ w 3 ∧ w 6≤ w 5 ∧ w 4≤ w 2 ∧ w 6≤ w 4) → q 143≤0 → 0≤ q 346 → ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2

def H4 : Prop :=
 ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (g : V → Fin 15),
 (∀u v,G.Adj u v → (((#[32640,10884,21762,6544,26120,1984,30752,43,45,51,53,75,77,83,85] : Array ℕ)[(g u).val]?).getD 0).testBit (g v).val=true) →
 let w : Fin 15 → ℝ := fun i => ∑v : V, if g v=i then (1:ℝ) else 0
 let group : Fin 15 → Fin 11 := fun i => ((#[10,4,5,6,7,8,9,0,1,2,3,0,1,2,3] : Array (Fin 11))[i.val]?).getD 0
 let z : Fin 11 → ℝ := fun j => ∑i, if group i=j then w i else 0
 let q : ℕ → ℝ := fun m => ∑i : Fin 11, ((if m.testBit i.val then (-1:ℤ) else 1):ℝ)*z i
 (w 2≤ w 1 ∧ w 4≤ w 3 ∧ w 6≤ w 5 ∧ w 4≤ w 2 ∧ w 6≤ w 4) → q 143≤0 → q 346≤0 → ∃T:Finset V,T.card=Fintype.card V/2 ∧ 50*(G.induce (T:Set V)).edgeSet.ncard≤(Fintype.card V)^2

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1.H2 := by
 intro a b c d V _ G placement
 obtain ⟨f,map⟩:=placement
 obtain ⟨g,adj,ord⟩:=orient G f map
 let w : Fin 15 → ℝ := fun i => ∑v : V, if g v=i then (1:ℝ) else 0
 let group : Fin 15 → Fin 11 := fun i => ((#[10,4,5,6,7,8,9,0,1,2,3,0,1,2,3] : Array (Fin 11))[i.val]?).getD 0
 let z : Fin 11 → ℝ := fun j => ∑i, if group i=j then w i else 0
 let q : ℕ → ℝ := fun m => ∑i : Fin 11, ((if m.testBit i.val then (-1:ℤ) else 1):ℝ)*z i
 rcases le_total 0 (q 143) with h|h
 · rcases le_total 0 (q 167) with j|j
   · exact a V G g adj ord h j
   · exact b V G g adj ord h j
 · rcases le_total 0 (q 346) with j|j
   · exact c V G g adj ord h j
   · exact d V G g adj ord h j
end OMA.R_Erdos128_erdos_128_R2_H3_R5_H2_R1_H2_R1
