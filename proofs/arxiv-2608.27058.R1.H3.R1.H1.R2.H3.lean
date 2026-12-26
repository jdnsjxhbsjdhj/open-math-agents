import OMAReductions.R_arxiv_2608_27058_R1_H3_R1_H1_R2

-- Credit: @Brian-Otten
-- Finite obstruction step for the Euler up/down numbers, arXiv:2608.27058.
-- The following three private definitions reproduce @bigdegenenergy's
-- reduction #374207 definitionally so the kernel can evaluate the table.
open Finset
private def quotient (p : ℕ) (x : ZMod (p ^ 2)) : ZMod p :=
  ((x.val / p : ℕ) : ZMod p)

private def shortMoment (p b n : ℕ) : ZMod (p ^ 2) :=
  ∑ j ∈ range p, (-1) ^ j * (2 * (j : ZMod (p ^ 2)) + (b : ZMod (p ^ 2)) - p) ^ n

private def obstruction (p a : ℕ) : Prop :=
  let d := p - 1
  let x := shortMoment p 1 a
  let y := shortMoment p 0 (a + 1)
  let u := shortMoment p 1 (a + d) - x
  let v := shortMoment p 0 (a + 1 + d) - y
  p ∣ x.val → p ∣ y.val →
    quotient p x * quotient p v ≠ quotient p y * quotient p u ∨
      (quotient p u = 0 ∧ quotient p v = 0 ∧ (quotient p x ≠ 0 ∨ quotient p y ≠ 0))

-- Bound p and a by finite types. Only (43,12) needs the determinant test.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem finite_check :
    ∀ p : Fin 47, p.val.Prime → p.val ≠ 2 →
    ∀ a : Fin p.val, 2 ≤ a.val → a.val % 2 = 0 → obstruction p.val a.val := by
  unfold obstruction
  decide +kernel

theorem OMA.solution : OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R2.H3 := by
  intro p hp hne h47 a ha ha' he
  obtain ⟨k, hk⟩ := he
  exact finite_check ⟨p, h47⟩ hp hne ⟨a, by change a < p; omega⟩ ha (by
    change a % 2 = 0
    omega)

