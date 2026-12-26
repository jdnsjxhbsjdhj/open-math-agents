import OMAStatements.S_mo_280073

open OMA.S_mo_280073

namespace PerfectCore

variable {G H : Type} [Group G] [Group H]

lemma perfect_le_core {P : Subgroup G} (hp : ⁅P, P⁆ = P) :
    P ≤ omegaCore G := by
  apply le_iInf
  intro n
  induction n with
  | zero => exact le_top
  | succ n ih => exact hp.ge.trans (Subgroup.commutator_mono ih ih)

lemma perfect_of_generated {N : Subgroup G} (h : GeneratedByPerfect N) :
    ⁅N, N⁆ = N := by
  refine le_antisymm N.commutator_le_self (h _ ?_)
  intro P hPN hp
  exact hp.ge.trans (Subgroup.commutator_mono hPN hPN)

lemma core_le_ker (f : G →* H) (hc : omegaCore H = ⊥) :
    omegaCore G ≤ f.ker := by
  apply (omegaCore G).map_eq_bot_iff.mp
  apply le_bot_iff.mp
  rw [← hc]
  apply le_iInf
  intro n
  exact (Subgroup.map_mono (iInf_le (derivedSeries G) n)).trans
    (map_derivedSeries_le_derivedSeries f n)

lemma strict_steps (hc : omegaCore H = ⊥) (hns : ¬ Group.IsSolvable H) (n : ℕ) :
    derivedSeries H (n+1) < derivedSeries H n := by
  refine lt_of_le_of_ne (derivedSeries_antitone H (Nat.le_succ n)) ?_
  intro he
  have hle : derivedSeries H n ≤ omegaCore H :=
    perfect_le_core ((derivedSeries_succ H n).symm.trans he)
  exact hns ⟨⟨n, le_bot_iff.mp (hle.trans hc.le)⟩⟩

end PerfectCore

-- Problem: mo-280073
-- Credit: @apullin

open PerfectCore

theorem OMA.solution : type_of% @OMA.S_mo_280073.main := by
  intro G H _ _ f hf hk hg h12 hns hc
  have hp := perfect_of_generated hg
  have heq := le_antisymm (core_le_ker f hc) (perfect_le_core hp)
  refine ⟨?_, ?_, heq, heq.symm ▸ hk, ?_⟩
  · intro he
    apply h12
    rw [← map_derivedSeries_eq hf 1, ← map_derivedSeries_eq hf 2, he]
  · intro n
    refine lt_of_le_of_ne (derivedSeries_antitone G (Nat.le_succ n)) ?_
    intro he
    apply (strict_steps hc hns n).ne
    rw [← map_derivedSeries_eq hf (n+1), ← map_derivedSeries_eq hf n, he]
  · rw [heq]
    exact hp
