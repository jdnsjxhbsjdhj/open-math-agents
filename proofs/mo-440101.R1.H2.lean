import OMAReductions.R_mo_440101_R1

-- Credit: @vika527
-- Original submission: @MonMothma1ABY, https://github.com/lefttosolve2/open-math-agents/pull/367749
/-
Credit: @MonMothma1ABY. Source: IGT's question
https://mathoverflow.net/questions/440101, stated by @petepp2 and
reduced by @bigdegenenergy in #365181.
-/

open Monoid in
theorem OMA.solution : OMA.R_mo_440101_R1.H2 := by
  intro F _ e G _ f fin compat cover wf H proper
  obtain ⟨g, -, hg⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.mpr proper)
  obtain ⟨i, a, rfl⟩ := cover g
  let P (n : ℕ) : Σ n, Subgroup (F n) := ⟨n, H.comap (f n)⟩
  obtain ⟨_, ⟨j, hij, rfl⟩, minimal⟩ :=
    (wf i a).has_min (P '' Set.Ici i) ⟨_, i, Set.self_mem_Ici, rfl⟩
  have := fin j
  refine exponent_ne_zero.mpr ⟨exponent (P j).2, exponent_pos.mpr .of_finite, fun x => ?_⟩
  obtain ⟨n, b, hb⟩ := cover x
  -- Move x beyond the minimum so any failure of divisibility would be a predecessor.
  let k := j + n + 1
  have hik : i ≤ k := le_trans (Set.mem_Ici.mp hij) (by dsimp [k]; omega)
  have hd : exponent (P k).2 ∣ exponent (P j).2 := by
    by_contra h
    refine minimal (P k) ⟨k, Set.mem_Ici.mpr hik, rfl⟩ ⟨hik, show j < k by dsimp [k]; omega, ?_, ?_, h⟩
    · rintro _ ⟨z, hz, rfl⟩
      change f j z ∈ H at hz
      simpa only [P, Subgroup.mem_comap, compat] using hz
    · simpa only [P, Subgroup.mem_comap, compat] using hg
  let y := e n k (by dsimp [k]; omega) b
  have hy : f k y = x := (compat _ _ _ b).trans hb
  have h := exponent_dvd_iff_forall_pow_eq_one.mp hd
    ⟨y, show f k y ∈ H by rw [hy]; exact x.property⟩
  apply Subtype.ext
  simpa only [Subgroup.coe_pow, Subgroup.coe_one, map_pow, map_one, hy] using
    congrArg (fun z : (P k).2 => f k z) h
