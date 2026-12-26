import OMAStatements.S_mo_422688

open OMA.S_mo_422688

private theorem boundary {K : Type} [Field K] (P : Rep K) (h : Projective P)
    (x : P.V) (hx : P.d x = 0) : ∃ y, P.d y = x := by
  obtain ⟨U,_,_,i,r,ri,hi,hr⟩ := h
  have z : (i x).1 = 0 := by
    have t := hi x
    rw [hx,map_zero] at t
    exact (congrArg Prod.snd t).symm
  refine ⟨r ((i x).2,0), ?_⟩
  rw [hr]
  exact (congrArg r (show ((0,(i x).2) : U × U) = i x from Prod.ext z.symm rfl)).trans (ri x)

theorem OMA.solution : type_of% @OMA.S_mo_422688.main := by
  intro K _ n
  have aux (m : ℕ) (M : Rep K) (h : Resolves m M) :
      ∀ x, M.d x = 0 → ∃ y, M.d y = x := by
    induction h with
    | base P hp => exact boundary P hp
    | step M P N i f hp inj sur hi hf he _ ih =>
      intro x hx
      obtain ⟨a,rfl⟩ := sur x
      obtain ⟨b,hb⟩ := (he (P.d a)).mp ((hf a).trans hx)
      have db : N.d b = 0 := inj (by rw [hi,hb,P.sq,map_zero])
      obtain ⟨c,hc⟩ := ih b db
      obtain ⟨u,hu⟩ := boundary P hp (a - i c) (by
        rw [map_sub, ← hi, hc, hb, sub_self])
      refine ⟨f u, ?_⟩
      rw [← hf, hu, map_sub, (he (i c)).mpr ⟨c,rfl⟩, sub_zero]
  refine ⟨fun M h x => ⟨aux n M h x, ?_⟩, ?_⟩
  · rintro ⟨y,rfl⟩
    exact M.sq y
  · intro h
    obtain ⟨y,hy⟩ := aux n (residue K) h (1 : K) rfl
    exact zero_ne_one (show (0 : K) = 1 from hy)
