import OMAStatements.S_mo_366704
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_366704

variable {A : Type} [Ring A] [Algebra ℚ A]

theorem comm_flow (a b a' b' : A) (s x s' x' : ℚ) :
    OMA.S_mo_366704.comm (a + s • b + x • (1 : A)) (a' + s' • b' + x' • (1 : A)) =
      OMA.S_mo_366704.comm a a' + s' • OMA.S_mo_366704.comm a b' +
        s • OMA.S_mo_366704.comm b a' + (s * s') • OMA.S_mo_366704.comm b b' := by
  simp only [OMA.S_mo_366704.comm, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one,
    one_mul]
  module

theorem comm_flow_right (a b a' : A) (s x x' : ℚ) :
    OMA.S_mo_366704.comm (a + s • b + x • (1 : A)) (a' + x' • (1 : A)) =
      OMA.S_mo_366704.comm a a' + s • OMA.S_mo_366704.comm b a' := by
  simp only [OMA.S_mo_366704.comm, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one,
    one_mul]
  module

theorem comm_shift (a a' : A) (x x' : ℚ) :
    OMA.S_mo_366704.comm (a + x • (1 : A)) (a' + x' • (1 : A)) =
      OMA.S_mo_366704.comm a a' := by
  simp only [OMA.S_mo_366704.comm, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one,
    one_mul]
  module

theorem comm_flow_left (a b g : A) (s x : ℚ) :
    OMA.S_mo_366704.comm (a + s • b + x • (1 : A)) g =
      OMA.S_mo_366704.comm a g + s • OMA.S_mo_366704.comm b g := by
  simp only [OMA.S_mo_366704.comm, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one,
    one_mul]
  module

theorem comm_shift_left (a g : A) (x : ℚ) :
    OMA.S_mo_366704.comm (a + x • (1 : A)) g = OMA.S_mo_366704.comm a g := by
  simp only [OMA.S_mo_366704.comm, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one,
    one_mul]
  module

theorem comm_swap (a b : A) :
    OMA.S_mo_366704.comm a b = - OMA.S_mo_366704.comm b a := by
  simp only [OMA.S_mo_366704.comm]; abel

theorem flow_sca (c : ℚ) (s : ℤ) (M : N2Modes A) (h : IsN2SCA c M) :
    IsN2SCA c (spectralFlow c s M) := by
  obtain ⟨hLL, hLJ, hJJ, hLp, hLm, hJp, hJm, hpm, h0⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro m n
    simp only [spectralFlow]
    rw [comm_flow, comm_swap (M.J m) (M.L n), hLL, hLJ, hLJ, hJJ, add_comm n m]
    by_cases hk : m + n = 0
    · obtain rfl : n = -m := by omega
      simp only [hk, if_true]
      push_cast
      module
    · simp only [hk, if_false]
      push_cast
      module
  · intro m n
    simp only [spectralFlow]
    rw [comm_flow_right, hLJ, hJJ]
    by_cases hk : m + n = 0
    · obtain rfl : n = -m := by omega
      simp only [hk, if_true]
      push_cast
      module
    · simp only [hk, if_false]
      module
  · intro m n
    simp only [spectralFlow]
    rw [comm_shift, hJJ]
  · intro m r
    simp only [spectralFlow]
    rw [comm_flow_left, hLp, hJp, ← add_assoc]
    module
  · intro m r
    simp only [spectralFlow]
    rw [comm_flow_left, hLm, hJm, ← add_sub_assoc]
    module
  · intro m r
    simp only [spectralFlow]
    rw [comm_shift_left, hJp, ← add_assoc]
  · intro m r
    simp only [spectralFlow]
    rw [comm_shift_left, hJm, ← add_sub_assoc]
  · intro r t k hk
    simp only [spectralFlow]
    rw [hpm (r + s) (t - s) k (by linarith)]
    by_cases h : k = 0
    · subst h
      obtain rfl : t = -r := by push_cast at hk; linarith
      simp only [if_true]
      module
    · simp only [h, if_false]
      module
  · intro r t
    exact ⟨(h0 _ _).1, (h0 _ _).2⟩

theorem conj_sca (c : ℚ) (M : N2Modes A) (h : IsN2SCA c M) :
    IsN2SCA c (conjAut M) := by
  obtain ⟨hLL, hLJ, hJJ, hLp, hLm, hJp, hJm, hpm, h0⟩ := h
  have e1 : ∀ a b : A, OMA.S_mo_366704.comm a (-b) = - OMA.S_mo_366704.comm a b := by
    intro a b; simp only [OMA.S_mo_366704.comm, mul_neg, neg_mul]; abel
  have e2 : ∀ a b : A, OMA.S_mo_366704.comm (-a) b = - OMA.S_mo_366704.comm a b := by
    intro a b; simp only [OMA.S_mo_366704.comm, mul_neg, neg_mul]; abel
  refine ⟨hLL, ?_, ?_, hLm, hLp, ?_, ?_, ?_, fun r t => ⟨(h0 r t).2, (h0 r t).1⟩⟩
  · intro m n
    simp only [conjAut]
    rw [e1, hLJ, smul_neg]
  · intro m n
    simp only [conjAut]
    rw [e1, e2, hJJ, neg_neg]
  · intro m r
    simp only [conjAut]
    rw [e2, hJm, neg_neg]
  · intro m r
    simp only [conjAut]
    rw [e2, hJp]
  · intro r t k hk
    simp only [conjAut]
    have e3 : acomm (M.Gm r) (M.Gp t) = acomm (M.Gp t) (M.Gm r) := by
      simp only [acomm]; abel
    rw [e3, hpm t r k (by linarith)]
    by_cases h : k = 0
    · subst h
      obtain rfl : t = -r := by push_cast at hk; linarith
      simp only [if_true]
      module
    · simp only [h, if_false]
      module

theorem flow_zero (c : ℚ) (M : N2Modes A) : spectralFlow c 0 M = M := by
  cases M
  simp [spectralFlow]

theorem flow_add (c : ℚ) (s t : ℤ) (M : N2Modes A) :
    spectralFlow c s (spectralFlow c t M) = spectralFlow c (s + t) M := by
  simp only [spectralFlow, N2Modes.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext m
    split_ifs <;> push_cast <;> module
  · funext m
    split_ifs <;> push_cast <;> module
  · funext r
    congr 1; push_cast; ring
  · funext r
    congr 1; push_cast; ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_366704.main := by
  intro A _ _ c D s t M
  refine ⟨OMA_Helpers.flow_sca c s M, OMA_Helpers.flow_zero c M,
    OMA_Helpers.flow_add c s t M, OMA_Helpers.conj_sca c M, ?_, ?_⟩
  · cases M
    simp [OMA.S_mo_366704.conjAut]
  · rintro rfl
    simp only [OMA.S_mo_366704.spectralFlow, if_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · module
    · module
    · module
    · ring
    · ring
