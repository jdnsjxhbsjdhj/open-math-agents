import OMAStatements.S_mo_193575

/-!
Source: https://mathoverflow.net/questions/193575
Credit: @Kay0k1

Rigidity for periodic perturbations of homeomorphisms on a topological additive group, including the three-torus. A continuous real-vector-valued displacement projected by a continuous homomorphism gives an explicit homotopy. No classification of manifolds or general lifting theorem.
-/

open OMA.S_mo_193575

theorem OMA.solution : type_of% @OMA.S_mo_193575.main := by
  intro X V _ _ _ _ _ π u e hp hu
  refine ⟨fun z => e z.2 + π ((1-z.1) • u z.2), ?_, ?_, ?_⟩
  · exact (e.continuous.comp continuous_snd).add (hp.comp
      ((continuous_const.sub continuous_fst).smul (hu.comp continuous_snd)))
  · simp
  · simp
