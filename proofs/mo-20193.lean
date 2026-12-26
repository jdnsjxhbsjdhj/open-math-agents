import OMAStatements.S_mo_20193
import Mathlib

open OMA.S_mo_20193

namespace OMA_Helpers

theorem endpoint {E S : Type} [Fintype E] [Fintype S] [DecidableEq E] [DecidableEq S]
    (p : E → Equiv.Perm S) (u : Word E) (s : S) (w : S → ℤ) :
    boundary p (lifted p u s) w = w s - w (dest p u s) := by
  induction u generalizing s with
  | nil => simp [boundary, lifted, dest]
  | cons a u ih =>
    rw [dest]
    have h := ih (step p a s)
    unfold boundary at h ⊢
    simp only [lifted, add_mul, Finset.sum_add_distrib, h]
    obtain ⟨e,b⟩ := a
    cases b <;> simp [step, ← Equiv.eq_symm_apply, ite_mul]

theorem transfer (u : Word (Option Bool)) (i : Option Bool) (j : Bool) :
    lifted mono u false i j + lifted mono u true i j = downstairs u i := by
  induction u with
  | nil => simp [lifted, downstairs]
  | cons a u ih =>
    obtain ⟨e,b⟩ := a
    cases e <;> cases b <;> cases j <;>
      simp [lifted, downstairs, step, mono] at ih ⊢ <;> split_ifs <;> omega

theorem hc (v : Bool → Bool → ℤ) : closed mono (handles v) := by
  intro w
  simp [boundary, Fintype.sum_option, handles, mono]

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_20193.main := by
  refine ⟨?_, fun _ _ _ _ _ _ => endpoint, transfer, ?_, hc, ?_, ?_⟩
  · intro E S _ _ _ _ p o r hr
    constructor
    · intro e s w
      have h (k : S) := endpoint p (r k) o w
      simp only [hr, boundary] at h
      simp only [boundary, loop, add_mul, sub_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, h]
      simp [ite_mul]
    · intro z hz i j
      have h := hz (fun k => lifted p (r k) o i j)
      unfold boundary at h
      simp only [loop, mul_add, Finset.sum_add_distrib, h, add_zero]
      simp [mul_ite]
  · intro σ
    have h := σ.injective.ne (by decide : false ≠ true)
    cases hf : σ false <;> cases ht : σ true <;>
      simp [Bool.forall_bool, hf, ht, mono] at h ⊢
  · intro z hz
    have h := hz (fun b => if b then 1 else 0)
    simp [boundary, Fintype.sum_option, mono] at h
    refine ⟨fun i j => z (some i) j, ⟨z none false, 0, ?_⟩, ?_⟩
    · intro i j
      cases i <;> cases j <;> simp [handles, cap]
      omega
    · rintro v ⟨a,b,hv⟩
      funext i j
      simpa [handles, cap] using (hv (some i) j).symm
  · refine ⟨handles (fun _ j => if j then 1 else 0), hc _, ?_⟩
    rintro ⟨a,b,h⟩
    simpa [handles, cap] using h (some false) false
