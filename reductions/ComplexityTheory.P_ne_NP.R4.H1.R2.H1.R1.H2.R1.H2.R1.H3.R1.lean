import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reduction ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H3.R1 of step ComplexityTheory.P_ne_NP.R4.H1.R2.H1.R1.H2.R1.H2.R1.H3
-- Credit: @NotoriousPyro

namespace OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H3_R1

/-- Every small circuit has a short-window reader with polynomially related error. -/
def H1 : Prop :=
  let run := fun (g : List (ℕ × ℕ) × ℕ) (x : List Bool) =>
    let w := g.1.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)])
      (false :: true :: x)
    w[g.2]?.getD false
  let pairs := fun j : ℕ => ((2*2^j).primesBelow \ (2^j).primesBelow).offDiag
  let errors := fun (j i : ℕ) (read : ℕ → Bool) =>
    ((pairs j).filter (fun z => z.1.testBit i = z.2.testBit i ∧
      read (z.1*z.2) ≠ z.1.testBit i)).card
  ∃ d : ℕ, ∀ t : ℕ, ∃ N : ℕ, ∀ n ≥ N, let j := n/2
    ∀ i, j/4 ≤ i → i < j/4+j/2+1 →
    ∀ g : List (ℕ × ℕ) × ℕ, g.1.length ≤ n^t →
      ∃ (r w : ℕ) (read : ℕ → Bool),
        r+w ≤ 2*j+2 ∧ w ≤ j/2 ∧
        errors j i (fun m => read (m / 2^r % 2^w)) ≤
          n^d * (errors j i
            (fun m => run g (List.ofFn (fun u : Fin (n+2) => m.testBit u.val))) + 1)

/-- Prime-pair counts eventually dominate every fixed polynomial times 18. -/
def H2 : Prop :=
  let pairs := fun j : ℕ => ((2*2^j).primesBelow \ (2^j).primesBelow).offDiag
  ∀ d : ℕ, ∃ N : ℕ, ∀ n ≥ N,
    18 * n^d < (pairs (n/2)).card

lemma absorption {C E a : ℕ}
    (hC : C ≤ 9*a*(E+1)) (hgrowth : 18*a < C) (hsmall : 18*a*E < C) : False := by
  nlinarith only [hC, hgrowth, hsmall]

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1.H3 := by
  unfold OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1.H3
  simp only
  rintro ⟨d, happrox⟩ hgrowth
  refine ⟨d+2, ?_⟩
  intro t
  rcases happrox t with ⟨N1, happrox⟩
  rcases hgrowth d with ⟨N2, hgrowth⟩
  refine ⟨max N1 (max N2 18), ?_⟩
  intro n hn
  have hn1 : N1 ≤ n := by omega
  have hn2 : N2 ≤ n := by omega
  have hn18 : 18 ≤ n := by omega
  let pairs := fun j : ℕ => ((2*2^j).primesBelow \ (2^j).primesBelow).offDiag
  let run := fun (g : List (ℕ × ℕ) × ℕ) (x : List Bool) =>
    let w := g.1.foldl (fun w p => w ++ [!(w[p.1]?.getD false && w[p.2]?.getD false)])
      (false :: true :: x)
    w[g.2]?.getD false
  let errors := fun (j i : ℕ) (read : ℕ → Bool) =>
    ((pairs j).filter (fun z => z.1.testBit i = z.2.testBit i ∧
      read (z.1*z.2) ≠ z.1.testBit i)).card
  intro i lo hi localHard g hg
  rcases happrox n hn1 i lo hi g hg with ⟨r, w, read, hrw, hw, hwindow⟩
  have hlocal := localHard r w hrw hw read
  let E := errors (n/2) i
    (fun m => run g (List.ofFn (fun u : Fin (n+2) => m.testBit u.val)))
  change (pairs (n/2)).card ≤ n^(d+2) * E
  change errors (n/2) i (fun m => read (m / 2^r % 2^w)) ≤ n^d * (E + 1) at hwindow
  change (pairs (n/2)).card ≤ 9 * errors (n/2) i (fun m => read (m / 2^r % 2^w)) at hlocal
  have hC : (pairs (n/2)).card ≤ 9 * n^d * (E + 1) := by
    simpa only [Nat.mul_assoc] using hlocal.trans (Nat.mul_le_mul_left 9 hwindow)
  have hg := hgrowth n hn2
  change 18 * n^d < (pairs (n/2)).card at hg
  by_contra! hfinal
  have hpow : 18 * n^d ≤ n^(d+2) := by
    rw [pow_add]
    have hs : 18 ≤ n^2 := by nlinarith only [hn18]
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (n^d) hs
  have hsmall : 18 * n^d * E < (pairs (n/2)).card :=
    lt_of_le_of_lt (Nat.mul_le_mul_right E hpow) hfinal
  exact absorption hC hg hsmall

end OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H3_R1
