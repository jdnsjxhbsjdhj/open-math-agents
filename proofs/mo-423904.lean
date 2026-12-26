import OMAStatements.S_mo_423904
import Mathlib

open OMA.S_mo_423904

theorem OMA.solution : type_of% @OMA.S_mo_423904.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) C^infty smoothness of glued transition map
    intro m WU WV φinv f ψ hmap1 hmap2 hφ hf hψ
    exact hψ.comp (hf.comp hφ hmap1) (fun x hx => hmap2 (hmap1 hx))
  · -- (2) Stabilization preserves C^infty diffeomorphisms
    intro E F _ _ _ _ k f g hf hg hgf hfg
    refine ⟨(hf.comp contDiff_fst).prodMk contDiff_snd,
            (hg.comp contDiff_fst).prodMk contDiff_snd,
            fun p => Prod.ext (hgf p.1) rfl,
            fun q => Prod.ext (hfg q.1) rfl⟩
  · -- (3) Stabilization preserves continuous isotopies
    intro E _ k H Hinv f hcont h0 h1 hli hri
    dsimp only
    refine ⟨?_, fun p => Prod.ext (h0 p.1) rfl, fun p => Prod.ext (h1 p.1) rfl,
            fun t p => Prod.ext (hli t p.1) rfl, fun t q => Prod.ext (hri t q.1) rfl⟩
    have hc1 : Continuous (fun q : ℝ × (E × (Fin k → ℝ)) => Function.uncurry H (q.1, q.2.1)) :=
      hcont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    exact hc1.prodMk (continuous_snd.comp continuous_snd)
