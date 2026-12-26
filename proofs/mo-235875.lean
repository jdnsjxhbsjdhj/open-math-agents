import OMAStatements.S_mo_235875

open OMA.S_mo_235875

namespace OMA.P_mo_235875

def atZero (C : DotConfig) : DotConfig :=
  ⟨C.idx, C.countable, fun _ => 0, C.weight⟩

theorem equiv_atZero (C : DotConfig) : DotEquiv C (atZero C) := by
  classical
  let S : Set C.idx := {i | 1 < |C.pos i|}
  let B : DotConfig :=
    ⟨C.idx, C.countable, fun i => if i ∈ S then (C.pos i)⁻¹ else C.pos i, C.weight⟩
  have hCB : DotEquiv C B := by
    apply DotEquiv.invertSubset
    intro i hi hz
    change 1 < |C.pos i| at hi
    rw [hz, abs_zero] at hi
    linarith
  have hB (i : B.idx) : |B.pos i| ≤ 1 := by
    change |if i ∈ S then (C.pos i)⁻¹ else C.pos i| ≤ 1
    split_ifs with hi
    · change 1 < |C.pos i| at hi
      rw [abs_inv]
      exact inv_le_one_of_one_le₀ hi.le
    · change ¬ 1 < |C.pos i| at hi
      exact le_of_not_gt hi
  have hmove : ∃ M : ℝ, ∀ i ∈ (Set.univ : Set B.idx),
      |B.pos i| ≤ M ∧ |(0 : ℝ)| ≤ M :=
    ⟨1, fun i _ => ⟨hB i, by norm_num⟩⟩
  apply DotEquiv.trans hCB
  change DotEquiv B (atZero B)
  simpa only [Set.mem_univ, if_true, atZero] using
    (DotEquiv.moveBounded B Set.univ (fun _ => 0) hmove)

end OMA.P_mo_235875

open OMA.P_mo_235875

theorem OMA.solution : type_of% @OMA.S_mo_235875.main := by
  intro C
  letI : Countable C.idx := C.countable
  obtain ⟨f, hf⟩ := exists_injective_nat C.idx
  let D : DotConfig := ⟨C.idx, C.countable, fun i => (f i : ℝ), C.weight⟩
  have hD : DotEquiv D (atZero C) := equiv_atZero D
  refine ⟨D, (equiv_atZero C).trans hD.symm, fun i => ⟨f i, rfl⟩, ?_, ?_⟩
  · intro i j hij
    apply hf
    change (f i : ℝ) = (f j : ℝ) at hij
    exact_mod_cast hij
  · exact ⟨Equiv.refl C.idx, fun _ => rfl⟩
