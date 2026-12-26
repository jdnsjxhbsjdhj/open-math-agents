import OMAReductions.R_arxiv_2410_17379_R1

-- Reduction arxiv-2410.17379.R1.H2.R1 of step arxiv-2410.17379.R1.H2
-- Credit: @erubboli

namespace OMA.R_arxiv_2410_17379_R1_H2_R1

open Matrix Metric

/-- A starting pair with small convolution error. The common modulus is read
from the zeroth entry of the second sequence. -/
def H1 : Prop := ∀ n : ℕ, (n+1 < 166 ∨ 300 < n+1) →
  ∃ a b : ZMod (n+1) → ℂ, ‖(a, b)‖ ≤ 1 ∧
    (∀ j, star (a (-j)) = a j) ∧ a 0 = 0 ∧
    (∀ j, j ≠ 0 → ‖a j‖ = ‖b 0‖) ∧ (∀ j, ‖b j‖ = ‖b 0‖) ∧
    ‖(circulant a).mulVec a + (circulant (fun j ↦ star (b (-j)))).mulVec b -
      Pi.single 0 1‖ ≤ 1 / (n + 2 : ℝ)

/-- Strict descent below the starting threshold. No uniform contraction ratio
or bound on the number of iterations is required. -/
def H2 : Prop := ∀ n : ℕ, (n+1 < 166 ∨ 300 < n+1) →
  let err (a b : ZMod (n+1) → ℂ) :=
    ‖(circulant a).mulVec a + (circulant (fun j ↦ star (b (-j)))).mulVec b - Pi.single 0 1‖
  ∀ a b : ZMod (n+1) → ℂ, ‖(a, b)‖ ≤ 1 →
    (∀ j, star (a (-j)) = a j) → a 0 = 0 →
    (∀ j, j ≠ 0 → ‖a j‖ = ‖b 0‖) → (∀ j, ‖b j‖ = ‖b 0‖) →
    0 < err a b → err a b ≤ 1 / (n + 2 : ℝ) →
    ∃ u v : ZMod (n+1) → ℂ, ‖(u, v)‖ ≤ 1 ∧
      (∀ j, star (u (-j)) = u j) ∧ u 0 = 0 ∧
      (∀ j, j ≠ 0 → ‖u j‖ = ‖v 0‖) ∧ (∀ j, ‖v j‖ = ‖v 0‖) ∧ err u v < err a b

lemma closed_all {X ι : Type} [TopologicalSpace X] (P : X → ι → Prop)
    (h : ∀ i, IsClosed {x | P x i}) : IsClosed {x | ∀ i, P x i} := by
  rw [show {x | ∀ i, P x i} = ⋂ i, {x | P x i} by ext; simp]
  exact isClosed_iInter h

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_arxiv_2410_17379_R1.H2 := by
  intro seed descend n hn
  let V := ZMod (n+1) → ℂ
  let S : Set (V × V) := closedBall 0 1 ∩
    ({p | ∀ j, star (p.1 (-j)) = p.1 j} ∩ ({p | p.1 0 = 0} ∩
    ({p | ∀ j, j ≠ 0 → ‖p.1 j‖ = ‖p.2 0‖} ∩ {p | ∀ j, ‖p.2 j‖ = ‖p.2 0‖})))
  have hc : IsCompact S := by
    refine (isCompact_closedBall (0 : V × V) 1).inter_right (IsClosed.inter ?_
      (IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
    · apply closed_all; intro j; exact isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_eq (by fun_prop) continuous_const
    · apply closed_all; intro j
      by_cases hj : j = 0
      · simp [hj]
      · simp only [hj, ne_eq, not_false_eq_true, true_implies]
        exact isClosed_eq (by fun_prop) (by fun_prop)
    · apply closed_all; intro j; exact isClosed_eq (by fun_prop) (by fun_prop)
  let R (p : V × V) := (circulant p.1).mulVec p.1 +
    (circulant (fun j ↦ star (p.2 (-j)))).mulVec p.2 - Pi.single 0 1
  have hr : Continuous R := by
    apply continuous_pi
    intro j
    simp only [R, Pi.sub_apply, Pi.add_apply, mulVec, dotProduct, circulant_apply]
    fun_prop
  obtain ⟨a, b, hab, ha, hz, hma, hmb, hseed⟩ := seed n hn
  have hs : (a, b) ∈ S := ⟨mem_closedBall_zero_iff.mpr hab, ha, hz, hma, hmb⟩
  obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn ⟨_, hs⟩ hr.norm.continuousOn
  have hb : ‖R p‖ ≤ 1 / (n + 2 : ℝ) := (hmin hs).trans hseed
  obtain ⟨hball, hsym, hzero, hfirst, hsecond⟩ := hp
  refine ⟨p.1, p.2, ‖p.2 0‖, hsym, hzero, hfirst, hsecond, sub_eq_zero.mp ?_⟩
  change R p = 0
  by_contra hne
  obtain ⟨u, v, huv, hu, hu0, hmu, hmv, hlt⟩ := descend n hn p.1 p.2
    (mem_closedBall_zero_iff.mp hball) hsym hzero hfirst hsecond (norm_pos_iff.mpr hne) hb
  have hq : (u, v) ∈ S := ⟨mem_closedBall_zero_iff.mpr huv, hu, hu0, hmu, hmv⟩
  exact (not_lt_of_ge (hmin hq)) hlt

end OMA.R_arxiv_2410_17379_R1_H2_R1
