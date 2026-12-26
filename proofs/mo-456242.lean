import OMAStatements.S_mo_456242

/- Graph coordinates for lifts of a split filtration over a commutative ring. A submodule projecting bijectively to the first summand and reducing into it modulo a prescribed kernel is uniquely the graph of a linear map valued in that kernel. This describes the filtration chart only, without comparison to deformations of abelian schemes. -/
open OMA.S_mo_456242

theorem OMA.solution : type_of% @OMA.S_mo_456242.main := by
  intro R U V _ _ _ _ _ K L hp hk
  choose f hf using fun u => (hp u).exists
  have eq (u : U) (v : V) (h : (u,v) ∈ L) : f u = v :=
    (hp u).unique (hf u) h
  let g : U →ₗ[R] V := {
    toFun := f
    map_add' := fun x y => eq _ _ (L.add_mem (hf x) (hf y))
    map_smul' := fun a x => eq _ _ (L.smul_mem a (hf x)) }
  refine ⟨g, ⟨fun u => hk _ _ (hf u), ?_⟩, ?_⟩
  · intro u v
    exact ⟨eq u v, fun h => h ▸ (show (u,g u) ∈ L from hf u)⟩
  · intro k h
    apply LinearMap.ext
    intro u
    exact (h.2 u (f u)).mp (hf u)
