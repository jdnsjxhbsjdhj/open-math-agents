import OMAStatements.S_mo_274979
import Mathlib

open OMA.S_mo_274979

theorem OMA.solution : type_of% @OMA.S_mo_274979.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro F
    exact ⟨by rw [F.flip_sign_reversal, F.D1_contracts_C1, mul_zero],
      F.D1_pos_C2plus.le⟩
  · intro F D h₁ h₂
    refine ⟨F.ampleX_implies_baseLocusInR D ⟨h₁, h₂⟩, ?_⟩
    intro hs
    have h := (F.semiAmplePlus_implies_nefPlus D hs).1
    rw [F.flip_sign_reversal] at h
    exact (mul_neg_of_neg_of_pos (neg_lt_zero.mpr F.flipScale_pos) h₁).not_ge h
  · intro F D h₁ h₂
    refine F.amplePlus_implies_semiAmplePlus D ⟨?_, h₂⟩
    rw [F.flip_sign_reversal]
    exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr F.flipScale_pos) h₁
  · let F : Rank2FlipData := {
      D1 := (0, 1)
      C1 := (1, 0)
      C1plus := (-1, 0)
      C2 := (0, 1)
      C2plus := (0, 1)
      flipScale := 1
      flipScale_pos := by decide
      D1_contracts_C1 := by decide
      D1_pos_C2 := by decide
      D1_pos_C2plus := by decide
      flip_sign_reversal := by intro D; simp [pair]
      semiAmplePlus := fun D => 0 ≤ pair D (-1, 0) ∧ 0 ≤ pair D (0, 1)
      semiAmplePlus_implies_nefPlus := fun _ h => h
      amplePlus_implies_semiAmplePlus := fun _ h => ⟨h.1.le, h.2.le⟩
      baseLocusInR := fun _ => True
      ampleX_implies_baseLocusInR := fun _ _ => trivial
    }
    refine ⟨F, (1, 1), (-1, -1), (-1, 1), ?_⟩
    norm_num [F, pair]
