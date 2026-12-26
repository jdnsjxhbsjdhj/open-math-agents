import OMAStatements.S_mo_97745
import Mathlib

open OMA.S_mo_97745 in
theorem OMA.solution : type_of% @OMA.S_mo_97745.main := by
  have G : ∀ k p, gr2Hodge k p = p / 2 + 1 - (p - k) := fun k p => by
    rw [← Nat.card_Icc]
    refine (Finset.card_bij (fun q _ => q.2.1) ?_ ?_ fun b h => by
      simp at h; exact ⟨(⟨p - b, by omega⟩, ⟨b, by omega⟩), by simp; omega, rfl⟩) <;>
      intros <;> simp at * <;> (try ext) <;> omega
  split_ands <;> intros <;> try ((try simp only [G]); omega)
  unfold gr2Hodge
  rw [← Finset.card_sigma]
  refine Eq.trans (Finset.card_bij (t := .univ) (fun x _ => s(x.2.2, x.2.1)) (by simp) ?_ fun z _ =>
    ⟨⟨z.sup + z.inf, z.sup, z.inf⟩, by simp [z.inf_le_sup]; omega, Sym2.sortEquiv.left_inv z⟩)
    (by simp [Sym2.card])
  rintro ⟨p, a, b⟩ h ⟨q, c, d⟩ g e
  simp at *
  omega
