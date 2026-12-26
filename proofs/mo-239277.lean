import OMAStatements.S_mo_239277
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

open OMA.S_mo_239277

theorem OMA.solution : type_of% @OMA.S_mo_239277.main := by
  intro E H K ι _ _ _ _ _ _ _ T σ D B L J C F ht hs hj hp tr
  have hh : Summable (fun i => B (σ i) (σ i)) := by
    refine Summable.of_norm_bounded (hs.mul_left ‖B‖) fun i => ?_
    rw [sq, ← mul_assoc]
    exact B.le_opNorm₂ _ _
  have hn : Summable (fun i => ‖D (σ i)‖^2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ (hs.mul_left (‖D‖^2))
    intro i
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (D.le_opNorm _) 2
  refine ⟨hh, hn, ?_⟩
  intro A G
  have cov (hg : ∀ i, G i = -(D (σ i))) :
      HasSum (fun i => L i (G i)) (-(tr + ∑' i, J i)) := by
    simp_rw [hg, hp]
    exact (hh.hasSum.add hj.hasSum).neg
  constructor
  · rintro ⟨hz,_,he⟩
    have hg (i : ι) : G i = -(D (σ i)) :=
      eq_neg_of_add_eq_zero_left (ht ((hz i).trans (map_zero T).symm))
    refine ⟨hg, ?_⟩
    rw [(cov hg).tsum_eq] at he
    rw [← ht he]
    module
  · rintro ⟨hg,ha⟩
    refine ⟨fun i => by rw [hg, neg_add_cancel, map_zero], (cov hg).summable, ?_⟩
    rw [ha, (cov hg).tsum_eq]
    congr 1
    module
