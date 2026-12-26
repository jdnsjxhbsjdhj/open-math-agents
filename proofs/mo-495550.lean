import OMAStatements.S_mo_495550
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_495550

/-- The constant dilator 1. -/
def tr : Trace where
  count := fun k => 1 - k
  before := fun _ => False
  effective := (Primrec.nat_sub.comp (Primrec.const 1) Primrec.id).to_comp
  decidableOrder := ⟨fun _ => isFalse id, by simpa using Computable.const false⟩

theorem tr_sub (a : O) : Subsingleton (Term tr a) := by
  have key : ∀ s : Term tr a, s.args = [] := by
    intro s
    have h : s.symbol.val < 1 - s.args.length := s.symbol.isLt
    exact List.length_eq_zero_iff.mp (by omega)
  constructor
  intro s t
  have hs := key s
  have ht := key t
  obtain ⟨xs, h1, h2, i⟩ := s
  obtain ⟨ys, h3, h4, j⟩ := t
  dsimp only at hs ht
  subst hs
  subst ht
  have hi : i.val < 1 := i.isLt
  have hj : j.val < 1 := j.isLt
  have : i = j := Fin.ext (by omega)
  subst this
  rfl

def dil : Dilator where
  toTrace := tr
  wo := fun a =>
    { trichotomous := fun x y _ _ => (tr_sub a).elim x y
      wf := ⟨fun _ => ⟨_, fun _ h => False.elim h⟩⟩ }
  mono := fun _ _ _ _ _ h => h

def tm : Expr dil := ⟨[], List.Pairwise.nil, by simp, ⟨0, Nat.one_pos⟩⟩

theorem common_accum (R : Op) (a : O) (h : a ∈ common R) : accum adm a := by
  have h1 := (h dil).2 tm (by intro x hx; cases hx)
  unfold stages at h1
  rw [WellFounded.fix_eq] at h1
  exact h1.2.1 (fun ⟨_, ht⟩ => ht)

end OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495550.main) := by
  rintro ⟨-, -, h⟩
  obtain ⟨a, ⟨⟨ha, -⟩, hl⟩, hc, -⟩ := h 1 le_rfl
  obtain ⟨b, hba, hb, hadm⟩ := (OMA_Helpers.common_accum _ a hc).2 _ ha
  rcases hadm with h0 | h0
  · exact absurd h0 hb.ne'
  · exact absurd (hl h0) (not_le.mpr hba)
