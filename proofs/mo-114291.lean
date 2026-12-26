import OMAStatements.S_mo_114291
import Mathlib

open OMA.S_mo_114291

theorem OMA.solution : type_of% @OMA.S_mo_114291.main := by
  intro p hp G hG d power basic γ B hzero hspan hind x
  choose c hc using fun n (y : γ n) => hspan n y y.property
  let r : ∀ n, γ n := Nat.rec (motive := fun n => γ n) ⟨x, hzero x⟩
    (fun n y => ⟨(B n (c n y))⁻¹ * y.val, hc n y⟩)
  let a : ∀ n, Row p d n := fun n => c n (r n)
  have he : expands B γ x a := by
    intro n
    have hr : (part B a n)⁻¹ * x = (r n).val := by
      induction n with
      | zero => simp [part, r]
      | succ n ih =>
        rw [part, mul_inv_rev, mul_assoc, ih]
    rw [hr]
    exact (r n).property
  refine ⟨a, he, ?_, ?_⟩
  · intro b hb
    have step (n : ℕ) (h : part B b n = part B a n) : b n = a n := by
      apply hind
      have hm := (γ (n+1)).mul_mem (hb (n+1)) ((γ (n+1)).inv_mem (he (n+1)))
      rw [part, part, h] at hm
      convert hm using 1
      group
    have eq (n : ℕ) : part B b n = part B a n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [part, part, ih, step n ih]
    exact funext fun n => step n (eq n)
  · rintro U ⟨N, hN⟩
    exact ⟨N, fun n hn => hN n hn (he n)⟩
