import OMAReductions.R_mo_507809_R1_H1_R1_H1_R1

-- Step mo-507809.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction mo-507809.R1.H1.R1.H1.R1
-- Credit: @seionwon

namespace OMA_mo_507809_R1_H1_R1_H1_R1_H1

private def f (v : ℕ) : ℕ :=
  if v % 3 = 0 then 4 * (v / 3) else 2 * (v / 3) + v % 3 / 2

private def inC (u : ℕ) : Bool :=
  u == 0 || u == 18 || u == 21 || u == 24 || u == 28 || u == 32

private lemma inC_f {u : ℕ} (h : inC u = true) : inC (f u) = true := by
  simp only [inC, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl <;> decide

private lemma inC_iter {u : ℕ} (h : inC u = true) (k : ℕ) : inC (f^[k] u) = true := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact inC_f ih

private lemma all_hit_C : ∀ u < 301, inC (f^[45] u) = true := by decide +kernel

private lemma iter_mul_eq {u p : ℕ} (h : f^[p] u = u) (k : ℕ) : f^[k * p] u = u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, h, ih]

end OMA_mo_507809_R1_H1_R1_H1_R1_H1

open OMA_mo_507809_R1_H1_R1_H1_R1_H1 in
theorem OMA.solution : OMA.R_mo_507809_R1_H1_R1_H1_R1.H1 := by
  intro u hu hper
  obtain ⟨p, hp, hfp⟩ := hper
  change f^[p] u = u at hfp
  have h45 : inC (f^[45] u) = true := all_hit_C u (by omega)
  have h45p : 45 ≤ 45 * p := Nat.le_mul_of_pos_right 45 hp
  have hmem : inC u = true := by
    have h1 := inC_iter h45 (45 * p - 45)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel h45p, iter_mul_eq hfp 45] at h1
    exact h1
  simp only [inC, Bool.or_eq_true, beq_iff_eq] at hmem
  rcases hmem with ((((rfl | rfl) | rfl) | rfl) | rfl) | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
