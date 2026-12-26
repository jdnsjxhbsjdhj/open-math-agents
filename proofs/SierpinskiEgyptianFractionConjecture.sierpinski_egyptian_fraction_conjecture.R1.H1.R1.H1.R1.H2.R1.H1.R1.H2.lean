import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H1_R1_H1_R1_H2_R1_H1_R1

/-!
# Four residue classes for Sierpiński's 5/n problem

All four use the same first denominator 26(n+1) for p = 130n+r.
Writing d = 130-r, choose a divisor b of 26 with 130b+1 = kd.
Then t = k(n+1)-b satisfies 130t = kp+1. After removing 1/(26pt)
from 5/p, the remainder k/(26t) splits using k(n+1) = t+b.
No primality conditions are needed for these four classes.
-/

-- Step SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H1.R1.H1.R1.H2.R1.H1.R1
-- Credit: @kumagi

open SierpinskiEgyptianFractionConjecture

private theorem split_remainder (p b c k t : ℕ)
    (hp : 0 < p) (hb : 0 < b) (hc : 0 < c) (ht : 0 < t)
    (h₁ : 130*t = k*p+1) (h₂ : b*c*k = 26*(t+b)) :
    HasSierpinskiDecomposition p := by
  refine ⟨b*c,26*p*t,c*t, Nat.mul_pos hb hc, Nat.mul_pos (Nat.mul_pos (by decide) hp) ht,
    Nat.mul_pos hc ht, ?_⟩
  have e₁ : 130*(t:ℚ) = k*p+1 := by exact_mod_cast h₁
  have e₂ : (b:ℚ)*c*k = 26*(t+b) := by exact_mod_cast h₂
  push_cast
  field_simp
  linarith only [congrArg (fun z : ℚ => (b:ℚ)*c*z) e₁, congrArg (fun z : ℚ => p*z) e₂]

private theorem four_classes {p : ℕ} (h : p % 10 = 1)
    (r : p % 13 = 2 ∨ p % 13 = 3 ∨ p % 13 = 7 ∨ p % 13 = 10) :
    HasSierpinskiDecomposition p := by
  let n := p/130
  have residues : p = 130*n+41 ∨ p = 130*n+81 ∨ p = 130*n+111 ∨ p = 130*n+101 := by
    dsimp [n]
    omega
  rcases residues with e | e | e | e
  · apply split_remainder p 13 (2*n+2) 19 (19*n+6) <;> omega
  · apply split_remainder p 26 (n+1) 69 (69*n+43) <;> omega
  · apply split_remainder p 13 (2*n+2) 89 (89*n+76) <;> omega
  · apply split_remainder p 2 (13*n+13) 9 (9*n+7) <;> omega

theorem OMA.solution : OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro p _ h r
  have done := four_classes (p := p) (by omega) r
  intros
  exact done
