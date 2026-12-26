import OMAStatements.S_mo_253499

/-!
Source: https://mathoverflow.net/questions/253499
Credit: @Kay0k1

Topological isotopy extension for arbitrary graphs over a real coordinate. A continuous family of vertical shears extends the graph motion, with jointly continuous inverses. No general smooth extension theorem.
-/

open OMA.S_mo_253499

theorem OMA.solution : type_of% @OMA.S_mo_253499.main := by
  intro f h
  have hf (a b : ℝ × ℝ × ℝ → ℝ) (ha : Continuous a) (hb : Continuous b) :
      Continuous (fun z => f (a z) (b z)) := h.comp (ha.prodMk hb)
  refine ⟨fun t z => (z.1, z.2 + (f t z.1 - f 0 z.1)),
    fun t z => (z.1, z.2 - (f t z.1 - f 0 z.1)), ?_, ?_, ?_, ?_, ?_⟩
  · exact continuous_snd.fst.prodMk (continuous_snd.snd.add
      ((hf _ _ continuous_fst continuous_snd.fst).sub (hf _ _ continuous_const continuous_snd.fst)))
  · exact continuous_snd.fst.prodMk (continuous_snd.snd.sub
      ((hf _ _ continuous_fst continuous_snd.fst).sub (hf _ _ continuous_const continuous_snd.fst)))
  · simp
  · simp
  · intros; apply Prod.ext <;> dsimp <;> ring
