import OMAStatements.S_mo_509414

-- Problem: mo-509414
-- Upstream: https://mathoverflow.net/questions/509414
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_509414
open OMA.S_mo_509414 ZFSet

def V : SetStructure := ⟨ZFSet.{0}, fun _ => False, fun x y => x ∈ y⟩

lemma repl (a : ZFSet.{0}) (P : ZFSet.{0} → ZFSet.{0} → Prop)
    (h : ∀ x ∈ a, ∃! y, P x y) :
    ∃ b : ZFSet.{0}, ∀ y, y ∈ b ↔ ∃ x ∈ a, P x y := by
  let f := fun x => Classical.epsilon (P x)
  let _ : Definable₁ f :=
    Definable₁.mk (fun x => Quotient.out (f (mk x)))
      (fun _ => Quotient.out_eq _)
  have hf (x) (hx : x ∈ a) : P x (f x) := Classical.epsilon_spec (h x hx).exists
  refine ⟨image f a, fun y => mem_image.trans ⟨?_, fun ⟨x, hx, hy⟩ => ⟨x, hx, (h x hx).unique (hf x hx) hy⟩⟩⟩
  rintro ⟨x, hx, rfl⟩
  exact ⟨x, hx, hf x hx⟩

lemma model : IsZFA V where
  atomsEmpty _ h := h.elim
  extensionality _ _ _ _ h := ZFSet.ext h
  emptySet := ⟨(∅ : ZFSet.{0}), id, notMem_empty⟩
  pairing a b := ⟨({a, b} : ZFSet.{0}), id, fun _ => mem_pair⟩
  union a _ := ⟨sUnion a, id, fun _ => mem_sUnion⟩
  powerSet a _ := ⟨powerset a, id, fun _ => mem_powerset.trans ⟨fun h => ⟨id, fun _ hz => h hz⟩, fun h _ hz => h.2 _ hz⟩⟩
  infinity := ⟨ZFSet.omega, id, ⟨(∅ : ZFSet.{0}), ⟨id, notMem_empty⟩,
      omega_zero⟩, fun a ha => ⟨(insert a a : ZFSet.{0}), ⟨id, fun _ => mem_insert_iff.trans or_comm⟩,
      omega_succ ha⟩⟩
  separation _ φ v a _ :=
    ⟨ZFSet.sep (fun z => V.realize φ (fun x => x.elim z v)) a, id, fun _ => mem_sep⟩
  foundation a h := mem_wf.has_min {z | V.mem z a} h
  replacement _ φ v a _ h :=
    let ⟨b, hb⟩ := repl a (fun x y => V.realize φ (replacementAssignment v x y)) h
    ⟨b, id, hb⟩

lemma impossible {M : SmallSetStructure} (h : BasicAxioms M) : False := by
  let u := M.dualProject M.emptySet M.emptySet
  have hu (x) : M.mem x u := (h.dualProject _ _).2 x |>.2 (fun _ hx => hx)
  let d := M.dualProject (M.membershipTable u) (M.equalityTable u)
  have hd (x) : M.mem x d ↔ M.mem x x := by
    unfold d
    rw [(h.dualProject _ _).2]
    constructor
    · intro hx
      obtain ⟨a, b, e, hab, _⟩ := ((h.membershipTable u).2 _).1
        (hx x (((h.equalityTable u).2 _).2 ⟨x, rfl, hu x⟩))
      obtain ⟨rfl, rfl⟩ := h.orderedPairInjective _ _ _ _ e
      exact hab
    · intro hx y hy
      obtain ⟨a, e, _⟩ := ((h.equalityTable u).2 _).1 hy
      obtain ⟨rfl, rfl⟩ := h.orderedPairInjective _ _ _ _ e
      exact ((h.membershipTable u).2 _).2 ⟨_, _, rfl, hx, hu _⟩
  let r := M.pseudocomplement d M.emptySet u
  exact iff_not_self (((h.pseudocomplement d M.emptySet u).2 r).trans (by
      dsimp only
      rw [hd, h.emptySet.2, and_iff_left (hu r)]))

end OMA.Aux_mo_509414

open OMA.Aux_mo_509414 in
theorem OMA.solution : type_of% @OMA.S_mo_509414.main :=
  ⟨fun h => h ⊥ (fun _ hm => (impossible hm.1.1).elim) V model.1, fun _ h => h ⊥ (fun _ hm => (impossible hm.1.1).elim) V model⟩
