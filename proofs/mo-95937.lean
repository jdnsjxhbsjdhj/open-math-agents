import OMAStatements.S_mo_95937

-- Perplexity GPT-6.3 Astra High shortened the argument in PR #88113.
-- Independently checked by Codex GPT-6.3 Astra.
-- Copositivity criterion from alex o.'s source comment, formalized by @etaubman
-- (companion to PR #21335) and @cclyles (PR #25586).
-- Further shortening of #87123: simplify the diagonal test with standard sum lemmas.
-- For the reverse implication, each row and then the full dot product is nonnegative.
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_95937.main := fun n Q a p _ =>
  ⟨fun h i => by
    simpa [mulVec] using h (Pi.single i 1) (by simp [Pi.single_apply, ite_nonneg]),
   fun d x hx => dotProduct_nonneg_of_nonneg hx fun i =>
    dotProduct_nonneg_of_nonneg (fun j => by
      have h := p.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1)
      have e := p.1.apply i j
      simp [mulVec_sub, sub_dotProduct, dotProduct_sub] at h e
      exact sub_nonneg.mpr (by linarith [d i, d j])) hx⟩
