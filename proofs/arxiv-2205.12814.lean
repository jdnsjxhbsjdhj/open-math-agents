import OMAStatements.S_arxiv_2205_12814

open OMA.S_arxiv_2205_12814

namespace OMA.P_arxiv_2205_12814

theorem rotate_rotate {m n : ℕ} (c : Fin m × Fin n) :
    rotate (rotate c) = c := by
  rcases c with ⟨i, j⟩
  simp [rotate]

theorem rotate_mem {m n : ℕ} (s t : Set (Fin m × Fin n)) (c : Fin m × Fin n)
    (hc : c ∈ poincareDual t \ s) : rotate c ∈ poincareDual s \ t := by
  change (rotate c ∉ t) ∧ (c ∉ s) at hc
  change (rotate (rotate c) ∉ s) ∧ (rotate c ∉ t)
  rw [rotate_rotate]
  exact ⟨hc.2, hc.1⟩

end OMA.P_arxiv_2205_12814

open OMA.P_arxiv_2205_12814

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_12814.main := by
  intro m n lam μ
  let s := cells (m := m) (n := n) lam
  let t := cells (m := m) (n := n) μ
  change Nonempty ((↥(poincareDual t \ s))ᵒᵈ ≃o ↥(poincareDual s \ t))
  refine ⟨{
    toFun := fun c => ⟨rotate c.val, rotate_mem s t c.val c.property⟩
    invFun := fun c => ⟨rotate c.val, rotate_mem t s c.val c.property⟩
    left_inv := fun c => Subtype.ext (rotate_rotate c.val)
    right_inv := fun c => Subtype.ext (rotate_rotate c.val)
    map_rel_iff' := ?_ }⟩
  intro a b
  change (a.val.1.rev ≤ b.val.1.rev ∧ a.val.2.rev ≤ b.val.2.rev) ↔
    (b.val.1 ≤ a.val.1 ∧ b.val.2 ≤ a.val.2)
  simp only [Fin.rev_le_rev]
