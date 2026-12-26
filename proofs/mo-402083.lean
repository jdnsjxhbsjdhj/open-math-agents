import OMAStatements.S_mo_402083
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_402083.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G A X _ _ _ _ l f g hl h x
    congr 1
    rw [← Equiv.sum_comp (MulAction.toPerm h) (fun a => f (l a (h • x)))]
    exact Finset.sum_congr rfl fun a _ => by
      rw [MulAction.toPerm_apply, hl]
  · intro G A _ _ _ a
    rw [← Nat.card_prod, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup G a)
  · intro M s hs
    have : (0 : ℝ) < s := by exact_mod_cast hs
    positivity
  · intro s g n hn x hg hx
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h := hg.map_sum_le (t := Finset.univ) (w := fun _ : Fin n => (1 : ℝ) / n) (p := x)
      (fun _ _ => by positivity) (by simp [hn'.ne']) (fun i _ => hx i)
    simp only [smul_eq_mul, ← Finset.mul_sum] at h
    rw [div_eq_inv_mul, div_eq_inv_mul, ← one_div]
    exact h
  · intro n f
    rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sq, Finset.add_sum_erase _ (fun j => f i * f j) (Finset.mem_univ i)]
