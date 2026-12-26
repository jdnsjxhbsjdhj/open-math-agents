import OMAStatements.S_mo_194924
import Mathlib

open OMA.S_mo_194924

namespace MO194924

lemma sig_nil : signature [] = 0 := by
  simp [signature, posCount, negCount]

lemma sig_cons (x : Int) (xs : List Int) :
    signature (x :: xs) = x.sign + signature xs := by
  unfold signature
  rw [posCount, negCount]
  rcases lt_trichotomy x 0 with h | h | h
  · rw [Int.sign_eq_neg_one_of_neg h]
    split_ifs <;> omega
  · subst x
    simp
  · rw [Int.sign_eq_one_of_pos h]
    split_ifs <;> omega

lemma sig_append (xs ys : List Int) :
    signature (xs ++ ys) = signature xs + signature ys := by
  induction xs with
  | nil => simp [sig_nil]
  | cons x xs ih => simp only [List.cons_append, sig_cons, ih, add_assoc]

lemma sig_pair (xs : List Int) : signature (xs ++ negForm xs) = 0 := by
  rw [sig_append]
  unfold negForm
  induction xs with
  | nil => simp [sig_nil]
  | cons x xs ih =>
    simp only [List.map_cons, sig_cons, Int.sign_neg]
    omega

lemma sig_scale (x : Int) (ys : List Int) :
    signature (ys.map (fun y => x * y)) = x.sign * signature ys := by
  induction ys with
  | nil => simp [sig_nil]
  | cons y ys ih => simp only [List.map_cons, sig_cons, Int.sign_mul, ih, mul_add]

lemma sig_tensor (xs ys : List Int) :
    signature (tensorForm xs ys) = signature xs * signature ys := by
  induction xs with
  | nil => simp [tensorForm, sig_nil]
  | cons x xs ih => rw [tensorForm, sig_append, sig_scale, ih, sig_cons, add_mul]

lemma sum_eq {n : Nat} (f : Fin n → Int) : sumFin f = ∑ i, f i := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    rw [sumFin, ih, Fin.sum_univ_castSucc]
    rfl

lemma eval_basis {m n : Nat} (c : Fin m → Fin n → Int) (i : Fin m) (j : Fin n) :
    kroneckerProd c (fun k => if k = i then 1 else 0)
      (fun l => if l = j then 1 else 0) = c i j := by
  simp [kroneckerProd, sum_eq, mul_ite]

lemma eval_cross {m n : Nat} (u a : Fin m → Int) (v b : Fin n → Int) :
    kroneckerProd (crossProd u v) a b = kronecker u a * kronecker v b := by
  simp only [kroneckerProd, kronecker, crossProd, sum_eq]
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

end MO194924

open MO194924

theorem OMA.solution : type_of% @OMA.S_mo_194924.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p1 p2 p3 q1 q2 q3
    refine ⟨rfl, ?_, ?_⟩ <;> simp only [hirzebruchL1, hirzebruchL2, hirzebruchL3] <;> ring
  · intro xs ys
    exact ⟨sig_append xs ys, sig_pair xs, sig_tensor xs ys⟩
  · intro m n c1 c2 h i j
    rw [← eval_basis c1 i j, ← eval_basis c2 i j, h]
  · intro m n lM lN lMN formM formN offDiag hM hN hMN
    have e : lMN = crossProd lM lN := by
      funext i j
      rw [hMN, sig_append, sig_pair, add_zero, sig_tensor, crossProd, hM, hN]
    subst lMN
    exact ⟨fun a b => eval_cross lM a lN b, fun _ _ => rfl⟩
