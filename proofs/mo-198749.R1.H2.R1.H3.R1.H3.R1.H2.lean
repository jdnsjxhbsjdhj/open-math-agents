import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @TurtlesMaster1

namespace OMA.Sol_mo_198749_R1_H2_R1_H3_R1_H3_R1_H2

private def evalWord {n : ℕ} (a b : Equiv.Perm (Fin n)) : List Bool → Equiv.Perm (Fin n)
  | [] => 1
  | hd :: tl => (if hd then b else a) * evalWord a b tl

private lemma evalWord_mem {n : ℕ} (a b : Equiv.Perm (Fin n)) :
    ∀ word : List Bool, evalWord a b word ∈ Subgroup.closure ({a, b} : Set (Equiv.Perm (Fin n)))
  | [] => Subgroup.one_mem _
  | hd :: tl => by
    cases hd
    · simp only [evalWord, Bool.false_eq_true, ↓reduceIte]
      apply Subgroup.mul_mem
      · exact Subgroup.subset_closure (by simp)
      · exact evalWord_mem a b tl
    · simp only [evalWord, ↓reduceIte]
      apply Subgroup.mul_mem
      · exact Subgroup.subset_closure (by simp)
      · exact evalWord_mem a b tl

private lemma evalWord_apply {n : ℕ} (a b : Equiv.Perm (Fin n)) :
    ∀ (word : List Bool) (x : Fin n),
      evalWord a b word x = word.foldr (fun bit acc => if bit then b acc else a acc) x
  | [], x => by simp [evalWord]
  | hd :: tl, x => by
    cases hd
    · simp only [evalWord, List.foldr, Bool.false_eq_true, ↓reduceIte, Equiv.Perm.mul_apply]
      rw [evalWord_apply a b tl x]
    · simp only [evalWord, List.foldr, ↓reduceIte, Equiv.Perm.mul_apply]
      rw [evalWord_apply a b tl x]

private lemma perm_pow_apply {n : ℕ} (w : Equiv.Perm (Fin n)) (f : Fin n → Fin n)
    (hf : ∀ x, w x = f x) : ∀ (k : ℕ) (x : Fin n), (w ^ k) x = f^[k] x
  | 0, x => by simp
  | k + 1, x => by
    rw [pow_succ, Equiv.Perm.mul_apply, perm_pow_apply w f hf k (w x), hf x,
      Function.iterate_succ_apply]

end OMA.Sol_mo_198749_R1_H2_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro n a b word
  refine ⟨OMA.Sol_mo_198749_R1_H2_R1_H3_R1_H3_R1_H2.evalWord a b word,
    OMA.Sol_mo_198749_R1_H2_R1_H3_R1_H3_R1_H2.evalWord_mem a b word, ?_⟩
  exact OMA.Sol_mo_198749_R1_H2_R1_H3_R1_H3_R1_H2.perm_pow_apply
    (OMA.Sol_mo_198749_R1_H2_R1_H3_R1_H3_R1_H2.evalWord a b word)
    (fun y => word.foldr (fun bit acc => if bit then b acc else a acc) y)
    (OMA.Sol_mo_198749_R1_H2_R1_H3_R1_H3_R1_H2.evalWord_apply a b word)
