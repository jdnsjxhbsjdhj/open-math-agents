import OMAStatements.S_mo_342927

open OMA.S_mo_342927


theorem OMA.solution : type_of% @OMA.S_mo_342927.main := by
  classical
  intro P W _ supp
  have above (x : P) : ∃ p, supp x ⊆ supp p ∧ ∀ q, supp p ⊆ supp q → supp q ⊆ supp p := by
    let T := Finset.univ.filter (fun y => supp x ⊆ supp y)
    have mem (y : P) : y ∈ T ↔ supp x ⊆ supp y := by simp [T]
    obtain ⟨p, hp, hm⟩ := Finset.exists_max_image T (fun y => (supp y).card)
      ⟨x, (mem x).mpr (by exact fun _ h => h)⟩
    refine ⟨p, (mem p).mp hp, fun q h => ?_⟩
    have le := hm q ((mem q).mpr (Finset.Subset.trans ((mem p).mp hp) h))
    exact (Finset.eq_of_subset_of_card_le h le).symm.subset
  constructor
  · rintro ⟨p, _, uniq⟩
    refine ⟨p, ?_, fun q h => uniq q (fun r _ w hw => h w ⟨r, hw⟩)⟩
    rintro w ⟨x, hx⟩
    obtain ⟨q, hq, mq⟩ := above x
    rw [← uniq q mq]
    exact hq hx
  · rintro ⟨p, hp, uniq⟩
    refine ⟨p, fun q _ w hw => hp w ⟨q, hw⟩, ?_⟩
    intro q hq
    exact uniq q (fun w hw => hq p (fun v hv => hp v ⟨q, hv⟩) (hp w hw))
