import OMAStatements.S_mo_361792

-- Credit: @mjkang-estrella

namespace OMA.S_mo_361792

/-- canonical element with alcove index `m` -/
def g (m : ℤ) : W :=
  if 0 < m then cs.simple 0 * g (1 - m) else if m < 0 then cs.simple 1 * g (-1 - m) else 1
termination_by m.natAbs

theorem g_neg {m : ℤ} (h : m < 0) : g m = cs.simple 1 * g (-1 - m) := by
  rw [g]; simp [h, lt_asymm h]

theorem g_s0 (m : ℤ) : cs.simple 0 * g m = g (1 - m) := by
  obtain h | h := lt_or_ge 0 m
  · rw [g, if_pos h, cs.simple_mul_simple_cancel_left]
  · rw [eq_comm, g, if_pos (by omega : 0 < 1 - m)]; simp

theorem g_s1 (m : ℤ) : cs.simple 1 * g m = g (-1 - m) := by
  obtain h | h := lt_or_ge m 0
  · rw [g_neg h, cs.simple_mul_simple_cancel_left]
  · rw [g_neg (by omega : -1 - m < 0)]; simp

theorem key (ω : List (Fin 2)) : ∃ m, cs.wordProd ω = g m ∧ m.natAbs ≤ ω.length :=
  ω.rec ⟨0, by simp [g], le_rfl⟩ fun i ω ⟨m, h, hm⟩ => by
    rw [cs.wordProd_cons, h, List.length_cons]
    fin_cases i
    exacts [⟨1 - m, g_s0 m, by omega⟩, ⟨-1 - m, g_s1 m, by omega⟩]

theorem exists_g (w : W) : ∃ m, w = g m :=
  (cs.wordProd_surjective w).elim fun ω h => h ▸ (key ω).imp fun _ => And.left

theorem ρ_g (m : ℤ) :
    cs.length (g m) ≤ m.natAbs ∧ ∀ x ∈ Set.Ioo (0 : ℝ) 1, ρ (g m) x ∈ Set.Ioo (m : ℝ) (m + 1) := by
  obtain h | rfl | h := lt_trichotomy m 0
  all_goals first
    | have ⟨h1, h2⟩ := ρ_g (-1 - m); rw [g_neg h]
    | have ⟨h1, h2⟩ := ρ_g (1 - m); rw [g, if_pos h]
    | simp [g]
  all_goals exact ⟨(cs.length_mul_le _ _).trans (by rw [cs.length_simple]; omega), fun x hx => by
    have := h2 x hx
    simp [ρ, gens, pointReflection, -CoxeterMatrix.toCoxeterSystem_simple] at *
    constructor <;> linarith⟩
termination_by m.natAbs

theorem floor_g (m : ℤ) : ⌊ρ (g m) (1 / 2)⌋ = m :=
  have h := (ρ_g m).2 (1 / 2) (by norm_num)
  Int.floor_eq_iff.2 ⟨h.1.le, h.2⟩

theorem length_g (m : ℤ) : cs.length (g m) = m.natAbs := by
  have ⟨ω, h1, h2⟩ := cs.exists_isReduced (g m)
  have ⟨k, h3, h4⟩ := key ω
  rw [← floor_g m, h2, h3, floor_g]
  exact le_antisymm (ρ_g k).1 (h3 ▸ h1.eq ▸ h4)

theorem image_iff (m : ℤ) : ρ (g m) '' Set.Ioo 0 1 ⊆ Set.Ioi 0 ↔ 0 ≤ m :=
  ⟨fun h => floor_g m ▸ Int.floor_nonneg.2 (le_of_lt (h ⟨1 / 2, by norm_num, rfl⟩)),
    fun h _ ⟨x, hx, e⟩ => e ▸ (Int.cast_nonneg h).trans_lt ((ρ_g m).2 x hx).1⟩

end OMA.S_mo_361792

open OMA.S_mo_361792 in
theorem OMA.solution : type_of% @OMA.S_mo_361792.main := by
  refine ⟨fun w => ?_, fun w => ?_, fun n => ⟨g n, ?_, fun w h => ?_⟩⟩
  any_goals obtain ⟨m, rfl⟩ := exists_g w
  any_goals rw [← show m = n by simp only [g_s1, length_g] at h; omega]
  all_goals simp only [image_iff, g_s1, length_g, floor_g] <;> omega
