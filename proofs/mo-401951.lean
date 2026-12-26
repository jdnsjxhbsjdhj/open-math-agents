import OMAStatements.S_mo_401951
open Equiv Fintype OMA.S_mo_401951

-- Fibrewise order isomorphisms glue to the unique lift (Equiv.ofFiberEquiv); a lift preserves order inside a block,
-- so standard and semistandard agree along it, and the tableau map is bijective by the unique lift.
theorem OMA.solution : type_of% @OMA.S_mo_401951.main := by
  have U : UniqueLift := @fun _ _ w v h =>
    let f b := (orderIsoFinOfCardEq (Fiber w b) (h b)).symm.trans (orderIsoFinOfCardEq _ rfl)
    ⟨ofFiberEquiv (f · |>.toEquiv), ⟨fun i => (f _ ⟨i, rfl⟩).2, fun b => ⟨f b, by rintro ⟨_, rfl⟩; rfl⟩⟩,
     fun q l => ext fun i => let ⟨o, k⟩ := l.2 (w i); (k ⟨i, rfl⟩).trans (Subsingleton.elim o (f _) ▸ rfl)⟩
  refine ⟨U, @fun _ _ v R C B r c => ?_, by decide +kernel⟩
  have T (p : Perm _) (l : IsLift (v ∘ p) v p) : standard R C p ↔ semi R C (v ∘ p) := by
    have K i j (h : i < j) : p i < p j ↔ v (p i) ≤ v (p j) :=
      ⟨(B ·.le), fun e => e.lt_or_eq.elim B.reflect_lt fun e =>
        let ⟨o, k⟩ := l.2 _
        (k ⟨i, e⟩).trans_lt (.trans_eq (o.strictMono h) (k ⟨j, rfl⟩).symm)⟩
    grind [standard, semi, p.injective.eq_iff]
  have c (p : Perm _) : contentOK (v ∘ p) v := fun _ => card_congr (p.subtypeEquiv fun _ => .rfl)
  exact ⟨.ofBijective (fun p => ⟨v ∘ p.1, c _, (T _ p.2.2).1 p.2.1⟩)
    ⟨fun a b e => Subtype.ext ((U _ v (c _)).unique (Subtype.mk.inj e ▸ a.2.2) b.2.2), fun ⟨w, c, s⟩ => by
      obtain ⟨p, l, _⟩ := U w v c
      cases funext l.1
      exact ⟨⟨p, (T p l).2 s, l⟩, rfl⟩⟩, fun _ => rfl⟩
