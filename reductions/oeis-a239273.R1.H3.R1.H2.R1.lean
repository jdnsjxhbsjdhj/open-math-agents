import OMAReductions.R_oeis_a239273_R1_H3_R1
import Mathlib

/-!
# Strip increments and a curvature correction

Credit: @Zihanbubu. OEIS A239273, continuing my reduction #357705.
The first condition concerns strips one unit wide at three sizes.
The second only concerns a local stencil at consecutive sizes.
No surface coefficient or corner constant occurs in either test.
Both summability estimates for the tiling counts remain conjectural.
-/

namespace OMA.R_oeis_a239273_R1_H3_R1_H2_R1
open Finset Filter OMA.S_oeis_a239273
open scoped Topology

def H1 : Prop :=
  ∀ F : ℕ → ℝ,
    let d (i : ℕ) := F (i+1)-F i
    Summable (fun n : ℕ => d (4*n)-3*d (2*n)+2*d n) →
    (∃ A : ℝ, Summable (fun i : ℕ => d (i+1)-d i-A)) →
    ∃ c : ℝ, Tendsto (fun n : ℕ => F (4*n)-6*F (2*n)+8*F n) atTop (𝓝 c)

def H2 : Prop :=
  let d (i : ℕ) := Real.log (tilingCount (i+1) : ℝ) - Real.log (tilingCount i : ℝ)
  Summable (fun n : ℕ => d (4*n)-3*d (2*n)+2*d n)

def H3 : Prop :=
  let d (i : ℕ) := Real.log (tilingCount (i+1) : ℝ) - Real.log (tilingCount i : ℝ)
  ∃ A : ℝ, Summable (fun i : ℕ => d (i+1)-d i-A)

set_option maxHeartbeats 800000 in
theorem strips : H1 := by
  intro F d h hg
  obtain ⟨A,g⟩ := hg
  let R (n : ℕ) := F (4*n)-6*F (2*n)+8*F n
  let G (i : ℕ) := d (i+1)-d i-A
  have sub (u : ℕ → ℕ) (hu : Function.Injective u) :
      Summable (fun i => G (u i)) := g.comp_injective hu
  have a := sub (fun n => 4*n) (by intro x y he; dsimp at he; omega)
  have b := sub (fun n => 4*n+1) (by intro x y he; dsimp at he; omega)
  have c := sub (fun n => 4*n+2) (by intro x y he; dsimp at he; omega)
  have e := sub (fun n => 2*n) (by intro x y he; dsimp at he; omega)
  have inc : Summable (fun n => R (n+1)-R n) := by
    refine (((((h.mul_left 4).add (a.mul_left 3)).add (b.mul_left 2)).add c).sub
      (e.mul_left 6)).congr ?_
    intro n
    dsimp only [R,G,d]
    rw [show 4*(n+1)=4*n+4 by omega,show 2*(n+1)=2*n+2 by omega]
    ring
  refine ⟨(∑' n, (R (n+1)-R n)) + R 0, ?_⟩
  have l := inc.hasSum.tendsto_sum_nat.add_const (R 0)
  apply l.congr'
  filter_upwards with n
  rw [sum_range_sub,sub_add_cancel]

theorem main : H1 → H2 → H3 → OMA.R_oeis_a239273_R1_H3_R1.H2 := by
  intro h h₂ h₃
  exact h (fun i => Real.log (tilingCount i : ℝ)) h₂ h₃

end OMA.R_oeis_a239273_R1_H3_R1_H2_R1
