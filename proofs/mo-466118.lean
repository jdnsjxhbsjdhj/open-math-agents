import OMAStatements.S_mo_466118
import Mathlib

open OMA.S_mo_466118

namespace OMA_Helpers

variable {K : Type} [Field K] (C : CubicalSet) (v : C.Cell 0 → K)

lemma difference (n : Nat) (c : C.Cell (n+1)) (i : Fin (n+1)) :
    vassExt C v n (C.face n i true c) - vassExt C v n (C.face n i false c) =
      vassExt C v (n+1) c := by
  induction n with
  | zero =>
    have h : i = ⟨0, by omega⟩ := by omega
    subst i
    rfl
  | succ n ih =>
    obtain ⟨_ | j, hj⟩ := i
    · rfl
    · have comm := C.face_comm n 0 (j+1) (by omega) hj (by omega)
      conv_rhs => rw [vassExt]
      rw [← ih (C.face (n+1) ⟨0, by omega⟩ true c) ⟨j, by omega⟩,
          ← ih (C.face (n+1) ⟨0, by omega⟩ false c) ⟨j, by omega⟩]
      rw [vassExt, vassExt]
      simp only [comm, Nat.add_sub_cancel]
      ring

lemma averaged [CharZero K] (n : Nat) : iterateDual C v n = vassExt C v n := by
  induction n with
  | zero => funext c; rw [iterateDual, vassExt]
  | succ n ih =>
    funext c
    rw [iterateDual, ih, resolvingDual]
    simp only [difference, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (by exact_mod_cast Nat.succ_ne_zero n)

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_466118.main := by
  intro K _ _ C v n
  refine ⟨averaged C v n, ?_, ?_⟩
  · rw [averaged, IsFiniteType]
  · rw [averaged, IsFiniteType]
    constructor
    · intro h c i
      exact sub_eq_zero.mp ((difference C v n c i).trans (h c))
    · intro h c
      rw [← difference C v n c ⟨0, by omega⟩, h c, sub_self]
