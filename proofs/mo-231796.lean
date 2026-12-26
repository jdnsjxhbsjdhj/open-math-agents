import OMAStatements.S_mo_231796
import Mathlib
-- Credit: @pankajarm

namespace OMA.X200w1D

open OMA.S_mo_231796

theorem base_eq (x : LimC) (J : Finset ℕ) : (x.1 J).1.1 = (x.1 ∅).1.1 := by
  have := x.2 (Finset.empty_subset J)
  rw [← this]
  rfl

theorem bool_eq (x : LimC) (J : Finset ℕ) :
    (x.1 J).1.2 = if (x.1 ∅).1.1 ∈ J then (x.1 {(x.1 ∅).1.1}).1.2 else false := by
  by_cases hn : (x.1 ∅).1.1 ∈ J
  · rw [if_pos hn]
    have hs : ({(x.1 ∅).1.1} : Finset ℕ) ⊆ J := Finset.singleton_subset_iff.2 hn
    have := x.2 hs
    rw [← this]
    show (x.1 J).1.2 = if (x.1 J).1.1 ∈ ({(x.1 ∅).1.1} : Finset ℕ) then (x.1 J).1.2 else false
    rw [if_pos (by rw [base_eq x J]; exact Finset.mem_singleton_self _)]
  · rw [if_neg hn]
    exact (x.1 J).2 (by rw [base_eq x J]; exact hn)

def toF (x : LimC) : ℕ × Bool := ((x.1 ∅).1.1, (x.1 {(x.1 ∅).1.1}).1.2)

def ofF (p : ℕ × Bool) : LimC :=
  ⟨fun J => ⟨(p.1, if p.1 ∈ J then p.2 else false), fun h => by simp [h]⟩,
    fun {J J'} h => by
      apply Subtype.ext
      show ((p.1, if p.1 ∈ J then (if p.1 ∈ J' then p.2 else false) else false) : ℕ × Bool) =
        (p.1, if p.1 ∈ J then p.2 else false)
      by_cases hJ : p.1 ∈ J
      · rw [if_pos hJ, if_pos hJ, if_pos (h hJ)]
      · rw [if_neg hJ, if_neg hJ]⟩

def eqv : LimC ≃ ℕ × Bool where
  toFun := toF
  invFun := ofF
  left_inv x := by
    apply Subtype.ext
    funext J
    apply Subtype.ext
    show ((x.1 ∅).1.1, if (x.1 ∅).1.1 ∈ J then (x.1 {(x.1 ∅).1.1}).1.2 else false) = (x.1 J).1
    rw [← bool_eq, ← base_eq x J]
  right_inv p := by
    show ((p.1, if p.1 ∈ ({p.1} : Finset ℕ) then p.2 else false) : ℕ × Bool) = p
    simp

theorem sol : type_of% @OMA.S_mo_231796.main := by
  refine ⟨eqv, fun J x => base_eq x J, ?_⟩
  rintro ⟨J, f, _, hf2⟩
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset J
  have h1 := hf2 (eqv.symm (n, true))
  have h2 := hf2 (eqv.symm (n, false))
  rw [Equiv.apply_symm_apply] at h1 h2
  have : limProj J (eqv.symm (n, true)) = limProj J (eqv.symm (n, false)) := by
    apply Subtype.ext
    show ((n, if n ∈ J then true else false) : ℕ × Bool) = (n, if n ∈ J then false else false)
    rw [if_neg hn, if_neg hn]
  rw [this, h2] at h1
  simp at h1

end OMA.X200w1D

theorem OMA.solution : type_of% @OMA.S_mo_231796.main := OMA.X200w1D.sol
