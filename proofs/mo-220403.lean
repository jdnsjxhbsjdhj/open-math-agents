import OMAStatements.S_mo_220403

/-!
Source: https://mathoverflow.net/questions/220403
Credit: @Kay0k1

Middle intersection form criterion for the inverse images. If the
pullback maps from the two submanifolds are linear isomorphisms
scaling their forms by positive factors and the original forms are
isometric, the signatures agree. This covers degree-one restrictions
with middle cohomology isomorphisms and oriented diffeomorphic bases.
Neither property of the restrictions follows here from the ambient
homotopy equivalence. Signature uses maximal definite frame dimensions.
-/

open OMA.S_mo_220403

theorem OMA.solution : type_of% @OMA.S_mo_220403.main := by
  intro X Y A B _ _ _ _ _ _ _ _ qx qy qa qb d p r c e hc he hd hp hr
  let L := p.symm.trans (d.trans r)
  have transfer (u : A → ℝ) (v : B → ℝ)
      (h : ∀ a, 0 < u a ↔ 0 < v (L a)) : indexSet A u = indexSet B v := by
    ext k
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨L.toLinearMap.comp f, fun x hx => (h _).mp (hf x hx)⟩
    · rintro ⟨f, hf⟩
      refine ⟨L.symm.toLinearMap.comp f, fun x hx => (h _).mpr ?_⟩
      change 0 < v (L (L.symm (f x)))
      rw [L.apply_symm_apply]
      exact hf x hx
  unfold signature
  have rel (a : A) : e * qa a = c * qb (L a) := by
    obtain ⟨x, rfl⟩ := p.surjective a
    simp only [L, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, hp, hr, hd]
    ring
  have pos (a : A) : 0 < qa a ↔ 0 < qb (L a) := by
    rw [← mul_pos_iff_of_pos_left he, rel, mul_pos_iff_of_pos_left hc]
  have neg (a : A) : 0 < -qa a ↔ 0 < -qb (L a) := by
    rw [← mul_pos_iff_of_pos_left he, mul_neg, rel, ← mul_neg, mul_pos_iff_of_pos_left hc]
  rw [transfer qa qb pos, transfer (fun a => -qa a) (fun b => -qb b) neg]
