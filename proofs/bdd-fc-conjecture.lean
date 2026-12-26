import OMAStatements.S_bdd_fc_conjecture

-- Range-restricted full rules, as in the partial statement by @kent234535.
-- No assumption of a finite ambient type is needed.
open OMA.S_bdd_fc_conjecture

namespace FiniteDomain
variable {Rel α β : Type}

theorem toFinite (D : Inst Rel α) (R : List (FullTGD Rel)) (q : CQ Rel)
    (h : EntailsAll D R q) : EntailsFin D R q :=
  fun M hm => h M hm.1

theorem transport (M : Inst Rel α) (N : Inst Rel β) (f : α → β) (q : CQ Rel)
    (hf : IsHom M N f) (h : SatCQ M q) : SatCQ N q := by
  obtain ⟨σ, hs⟩ := h
  refine ⟨f ∘ σ, fun a ha => ?_⟩
  simpa only [substAtom, List.map_map] using hf _ (hs a ha)

theorem shrink (D : Inst Rel α) (R : List (FullTGD Rel)) (M : Inst Rel α)
    (dom : List α) (hD : ∀ a, D a → ∀ x ∈ a.args, x ∈ dom)
    (hr : ∀ r ∈ R, IsRangeRestricted r) (hm : IsModel D R M) :
    FinModel D R (restrict (fun x => x ∈ dom) M) := by
  refine ⟨⟨fun a ha => ⟨hm.1 a ha, hD a ha⟩, ?_⟩, dom, fun _ ha => ha.2⟩
  intro r hmem σ hb h hh
  refine ⟨hm.2 r hmem σ (fun a ha => (hb a ha).1) h hh, ?_⟩
  -- Every variable used by the head already occurs in a matched body atom.
  intro x hx
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, hbr, hvb⟩ := hr r hmem h hh v hv
  exact (hb b hbr).2 _ (List.mem_map.mpr ⟨v, hvb, rfl⟩)

end FiniteDomain

theorem OMA.solution : type_of% @OMA.S_bdd_fc_conjecture.main := by
  refine ⟨FiniteDomain.toFinite, FiniteDomain.transport, FiniteDomain.shrink, ?_, ?_⟩
  · intro Rel α D R q dom hd hr
    refine ⟨?_, FiniteDomain.toFinite D R q⟩
    intro he M hm
    obtain ⟨σ, hσ⟩ := he _ (FiniteDomain.shrink D R M dom hd hr hm)
    exact ⟨σ, fun a ha => (hσ a ha).1⟩
  · intro Rel α D R q chase k hu hq
    have h : EntailsAll D R q := by
      intro M hm
      obtain ⟨f, hf⟩ := hu M hm
      exact FiniteDomain.transport _ M f q hf hq
    exact ⟨h, FiniteDomain.toFinite D R q h⟩
