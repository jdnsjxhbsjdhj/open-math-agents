import OMAReductions.R_Erdos657_erdos_657_variants_higher_dim_R2
import Mathlib

open Filter
open scoped EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos657_erdos_657_variants_higher_dim_R2.H1 := by
  classical
  intro h2 k hk
  choose N hN using h2 k hk
  refine ⟨fun n => (Nat.findGreatest (fun M => ∀ M' ≤ M, N M' ≤ n) n : ℝ), ?_, ?_⟩
  · exact tendsto_natCast_atTop_atTop.comp <| Filter.tendsto_atTop.2 fun M =>
      (eventually_atTop.2 ⟨max M (∑ j ∈ Finset.range (M + 1), N j), fun n hn =>
        Nat.le_findGreatest (le_trans (le_max_left ..) hn) fun M' hM' =>
          (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.2 (Nat.lt_succ_of_le hM'))).trans
            ((le_max_right ..).trans hn)⟩)
  · intro n A hA hiso
    change (↑(Nat.findGreatest (fun M => ∀ M' ≤ M, N M' ≤ n) n) : ℝ) * (n : ℝ) ≤ _
    by_cases hg : Nat.findGreatest (fun M => ∀ M' ≤ M, N M' ≤ n) n = 0
    · simp [hg]
    · have hP := Nat.findGreatest_of_ne_zero rfl hg
      exact_mod_cast hN _ n (hP _ le_rfl) A hA hiso
