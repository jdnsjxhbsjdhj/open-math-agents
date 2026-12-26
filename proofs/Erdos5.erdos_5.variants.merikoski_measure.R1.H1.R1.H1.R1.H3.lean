import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R1_H1_R1.H3 := by
  intro β hβ ε hε
  have key : ∀ i : Fin 4, ∃ r : ℚ, β i + ((i:ℕ):ℝ)*ε/5 < r ∧ (r:ℝ) < β i + ((i:ℕ):ℝ)*ε/5 + ε/10 :=
    fun i => exists_rat_btwn (by linarith)
  choose q hq using key
  refine ⟨q, ?_, fun i => ?_⟩
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have h1 := (hq i.castSucc).2
    have h2 := (hq i.succ).1
    have h3 : β i.castSucc ≤ β i.succ := hβ (Fin.castSucc_le_succ i)
    rw [Fin.val_castSucc] at h1
    rw [Fin.val_succ] at h2
    push_cast at h2
    have : (q i.castSucc : ℝ) < q i.succ := by linarith
    exact_mod_cast this
  · have := hq i
    have hi : ((i : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (by omega : (i:ℕ) ≤ 3)
    have hi0 : (0:ℝ) ≤ (i:ℕ) := by positivity
    rw [abs_lt]; constructor <;> nlinarith
