import OMAStatements.S_mo_317181
import Mathlib

-- Problem: mo-317181
-- Upstream: https://mathoverflow.net/questions/317181
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open OMA.S_mo_317181 in
theorem OMA.solution : type_of% @OMA.S_mo_317181.main := by
  intro p hp G _ _ M _ _ _ _ _ _ _ X _ _ _ _ _ _ I S q r hs h
  have hr : Away I S r := fun l _ g hg => h.away l (by simp) g hg
  let a : M →+ X := q.liftOfSurjective hs.onto ⟨r, hs.universal r h.cont hr⟩
  have ha (g : G) : a (q g) = r g :=
    q.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hs.onto) _ g
  have hac : Continuous a := by
    apply (Topology.IsQuotientMap.of_surjective_continuous hs.onto hs.cont).continuous_iff.mpr
    rw [show (a : M → X) ∘ q = r from funext ha]
    exact h.cont
  let f : M →ₗ[ℤ_[p]] X :=
    { a with
      map_smul' := fun c x => by
        change a (c • x) = c • a x
        refine PadicInt.denseRange_natCast.induction_on c ?_ fun n => ?_
        · exact isClosed_eq (hac.comp (continuous_id.smul continuous_const))
            (continuous_id.smul continuous_const)
        · simpa only [Nat.cast_smul_eq_nsmul] using a.map_nsmul n x }
  have hf (g : G) : f (q g) = r g := ha g
  have hfs : Function.Surjective f := fun x => (h.onto x).elim fun g hg => ⟨q g, (hf g).trans hg⟩
  let K := inertiaSpan (p := p) I S q
  have hKker : K ≤ LinearMap.ker f :=
    Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr
      (by rintro x ⟨l, _, g, hg, rfl⟩; exact LinearMap.mem_ker.mpr ((hf g).trans (h.away l (by simp) g hg))))
      (isClosed_eq hac continuous_const)
  have : IsClosed (K : Set M) := Submodule.isClosed_topologicalClosure _
  have hrker : r.ker ≤ (K.mkQ.toAddMonoidHom.comp q).ker :=
    h.universal _ (K.continuous_mkQ.comp hs.cont) fun l _ g hg => by
      by_cases hl : l ∈ S
      · exact (Submodule.Quotient.mk_eq_zero K).mpr
          (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨l, hl, g, hg, rfl⟩))
      · exact (congrArg K.mkQ (hs.away l hl g hg)).trans (map_zero _)
  have hker : LinearMap.ker f = K := by
    refine le_antisymm (fun x hx => ?_) hKker
    obtain ⟨g, rfl⟩ := hs.onto x
    exact (Submodule.Quotient.mk_eq_zero K).mp
      (AddMonoidHom.mem_ker.mp (hrker (AddMonoidHom.mem_ker.mpr ((hf g).symm.trans hx))))
  refine ⟨⟨f, hac, hfs, hf, hker⟩, f.rank_le_of_surjective hfs, ?_⟩
  change Module.rank ℤ_[p] M = Module.rank ℤ_[p] X + Module.rank ℤ_[p] K
  rw [← hker]
  exact LinearMap.rank_eq_of_surjective hfs
