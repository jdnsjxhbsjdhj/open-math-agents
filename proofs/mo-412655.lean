import OMAStatements.S_mo_412655
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_412655.main := by
  intro M _ _ N φ E σ sub faith closed adj ran fix moduleE pres onto mult inv
  have test (n : M) (hn : n ∈ N) (x : M) : φ (n*E x) = φ (n*x) := by
    rw [← moduleE n hn, pres]
  constructor
  · intro H x
    have mem : σ (E x) ∈ N := H ▸ (show σ (E x) ∈ σ '' N from ⟨_, ran x, rfl⟩)
    have orth (n : M) (hn : n ∈ N) : φ (n*E (σ x)) = φ (n*σ (E x)) := by
      rw [test n hn]
      obtain ⟨m,hm,rfl⟩ := (show n ∈ σ '' N by rw [H]; exact hn)
      rw [← mult, ← mult, inv, inv, test m hm]
    apply sub_eq_zero.mp
    apply faith
    rw [mul_sub, sub, orth _ (adj _ (closed _ _ (ran _) mem)), sub_self]
  · intro H
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      simpa only [H, fix y hy] using ran (σ y)
    · intro hx
      obtain ⟨y,rfl⟩ := onto x
      exact ⟨E y, ran y, (H y).symm.trans (fix _ hx)⟩
