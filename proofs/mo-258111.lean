import OMAStatements.S_mo_258111

-- Perplexity GPT-6.3 Astra High shortened the argument in PR #219824.
-- Independently checked by Codex GPT-6.3 Astra.
-- Shortens the trace proof by @cclyles.
-- Trace obstruction: Andreas Thom, https://mathoverflow.net/questions/258111#comment638810_258111
open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_258111.main := by
  rintro n hn A N Q _ _ q ⟨X, p, e⟩
  have : NeZero n := ⟨hn.ne'⟩
  exact (add_pos_of_nonneg_of_pos (p.posSemidef.conjTranspose_mul_mul_same N).trace_nonneg
    q.trace_pos).ne' (by simpa [trace_mul_comm X A] using congrArg trace e)
