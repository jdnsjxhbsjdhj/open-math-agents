import OMAStatements.S_mo_438644
import Mathlib

namespace OMA_Helpers

variable {A : Type} [TopologicalSpace A] [AddCommMonoid A] [ContinuousAdd A]

/-- Pointwise sum of loops at zero. -/
def addP (p q : Path (0 : A) 0) : Path (0 : A) 0 where
  toFun t := p t + q t
  continuous_toFun := p.continuous.add q.continuous
  source' := by simp
  target' := by simp

/-- Pointwise sum of homotopies. -/
def addH {p p' q q' : Path (0 : A) 0} (F : p.Homotopy p') (G : q.Homotopy q') :
    (addP p q).Homotopy (addP p' q') where
  toFun x := F x + G x
  continuous_toFun := F.continuous.add G.continuous
  map_zero_left t := by simp [addP]
  map_one_left t := by simp [addP]
  prop' t x hx := by
    rcases hx with rfl | hx
    · simp [addP]
    · rw [Set.mem_singleton_iff] at hx
      subst hx
      simp [addP]

theorem trans_eq (p q : Path (0 : A) 0) :
    p.trans q = addP (p.trans (Path.refl 0)) ((Path.refl 0).trans q) := by
  ext t
  change _ = (p.trans (Path.refl 0)) t + ((Path.refl 0).trans q) t
  simp only [Path.trans_apply]
  split_ifs <;> simp

theorem trans_hom (p q : Path (0 : A) 0) : (p.trans q).Homotopic (addP p q) := by
  rw [trans_eq]
  exact ⟨addH (Path.Homotopy.transRefl p) (Path.Homotopy.reflTrans q)⟩

theorem addP_comm (p q : Path (0 : A) 0) : addP p q = addP q p := by
  ext t
  exact add_comm _ _

theorem comm_hom (p q : Path (0 : A) 0) : (p.trans q).Homotopic (q.trans p) :=
  (trans_hom p q).trans (addP_comm p q ▸ (trans_hom q p).symm)

/-- Translation homotopy coming from a path. -/
def transH {a b : A} (γ : Path (a + b) 0) :
    ((OMA.S_mo_438644.trans A b).comp (OMA.S_mo_438644.trans A a)).Homotopy
      (ContinuousMap.id A) where
  toFun x := γ x.1 + x.2
  continuous_toFun := (γ.continuous.comp continuous_fst).add continuous_snd
  map_zero_left x := by
    simp only [Path.source]
    change a + b + x = b + (a + x)
    rw [add_comm a b, add_assoc]
  map_one_left x := by simp

theorem contr : ContractibleSpace NNReal :=
  (convex_Ici (0 : ℝ)).contractibleSpace ⟨0, le_refl (0 : ℝ)⟩

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_438644.main := by
  refine ⟨?_, ?_, ?_, ?_, OMA_Helpers.contr⟩
  · intro A _ _ _
    constructor
    · intro h a
      obtain ⟨b, ⟨γ⟩⟩ := h a
      exact ⟨⟨OMA.S_mo_438644.trans A a, OMA.S_mo_438644.trans A b,
        ⟨OMA_Helpers.transH γ⟩,
        ⟨OMA_Helpers.transH (γ.cast (add_comm b a) rfl)⟩⟩, rfl⟩
    · intro h a
      obtain ⟨e, he⟩ := h a
      obtain ⟨H⟩ := e.right_inv
      refine ⟨e.invFun 0, ⟨(H.evalAt 0).cast ?_ rfl⟩⟩
      rw [he]
      rfl
  · intro A _ _ _ x y
    induction x using Path.Homotopic.Quotient.ind with | mk p =>
    induction y using Path.Homotopic.Quotient.ind with | mk q =>
    exact Path.Homotopic.Quotient.eq.mpr (OMA_Helpers.comm_hom q p)
  · intro a
    have := OMA_Helpers.contr
    exact PathConnectedSpace.joined a 0
  · rintro ⟨b, hb⟩
    exact one_ne_zero (add_eq_zero.mp hb).1
