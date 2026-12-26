import OMAReductions.R_arxiv_2506_17118_R1_H3_R1
import Mathlib

open Finset in
theorem OMA.solution : OMA.R_arxiv_2506_17118_R1_H3_R1.H2 := by
  intro n k hn hk T hT P hp hc W hw S
  have hs : S.Nonempty := powersetCard_nonempty.2 (by simp [hk])
  let Z (σ : Equiv.Perm (Fin n)) :=
    ∑ I ∈ S, ∑ J ∈ S, if (I.image σ ∩ J).card = k * k / n then W I J else 0
  let M := ∑ I ∈ S, ∑ J ∈ S, W I J
  have h0 : 0 < M := sum_pos (fun _ _ => sum_pos (fun _ _ => hw _ _) hs) hs
  -- every pair (I, J) is counted by some permutation of the cover
  have total : M ≤ ∑ σ ∈ P, Z σ := by
    simp only [M, Z, sum_comm (s := P)]
    gcongr with I hI J hJ
    obtain ⟨σ,hσ,e⟩ := hc I J (mem_powersetCard.1 hI).2 (mem_powersetCard.1 hJ).2
    have := hw I J
    exact (single_le_sum (fun _ _ => by positivity) hσ).trans' (if_pos e).ge
  -- averaging over the at most n(n+1) permutations
  obtain ⟨σ,hσ,h2⟩ := exists_le_of_sum_le (nonempty_of_sum_ne_zero (h0.trans_le total).ne')
    (show ∑ τ ∈ P, M ≤ ∑ τ ∈ P, n * (n + 1) * Z τ by
      rw [sum_const, ← mul_sum, nsmul_eq_mul]; gcongr; exact_mod_cast hp)
  have zp := pos_of_mul_pos_right (h0.trans_le h2) (by positivity)
  have h1 : Z σ ≤ M := sum_le_sum fun I _ => sum_le_sum fun J _ => by split <;> linarith [hw I J]
  have := Real.log_le_log h0 h2
  rw [Real.log_mul (by positivity) zp.ne'] at this
  refine ⟨σ,hσ,abs_le.2 ⟨?_,?_⟩⟩ <;>
    nlinarith [Real.log_le_log zp h1, show 0 < T / n by positivity]
