import OMAStatements.S_mo_343618

/- Abstract exponential-sequence construction of the intersection cohomology class. Given surjective logarithms, exactness at logarithmic cochains and a comparison map on integral coboundaries killing changes of lift, construct the additive class uniquely. The analytic sheaves and comparison morphism are inputs. -/
open OMA.S_mo_343618

theorem OMA.solution : type_of% @OMA.S_mo_343618.main := by
  intro Z L G I _ _ _ _ inc exp δ sur ex kill
  choose log sectionLaw using sur
  have same (a b : L) (e : exp a = exp b) : δ a = δ b := by
    obtain ⟨z,h⟩ := (ex (a-b)).mp (by rw [map_sub,e,sub_self])
    apply sub_eq_zero.mp
    rw [← map_sub, ← h, kill]
  let c : G →+ I := {
    toFun := fun g => δ (log g)
    map_zero' := by
      exact (same (log 0) 0 (by rw [sectionLaw,map_zero])).trans (map_zero δ)
    map_add' := by
      intro a b
      rw [← map_add]
      apply same
      rw [sectionLaw,map_add,sectionLaw,sectionLaw] }
  have hc : ∀ l, c (exp l) = δ l := fun l => same _ l (sectionLaw _)
  refine ⟨c,hc,?_⟩
  intro f hf
  ext g
  rw [← sectionLaw g]
  exact (hf _).trans (hc _).symm
