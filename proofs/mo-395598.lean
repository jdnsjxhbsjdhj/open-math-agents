import OMAStatements.S_mo_395598
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_395598

variable {V : Type} [AddCommGroup V] [Module ℚ V]

lemma obs_eq (Q : LinearMap.BilinForm ℚ V) (h : ∀ x y, Q x y = Q y x) (t x : Pont V) :
    obstruction Q t x = (7 * x.p2 + 5 * Q t.p1 x.p1 - Q x.p1 x.p1) / 360 := by
  simp only [obstruction, hirzebruch, whitney, map_add, LinearMap.add_apply]
  rw [h x.p1 t.p1]
  ring

lemma obs_add (Q : LinearMap.BilinForm ℚ V) (h : ∀ x y, Q x y = Q y x) (t x y : Pont V) :
    obstruction Q t (whitney Q x y) =
      obstruction Q t x + obstruction Q t y + Q x.p1 y.p1 / 72 := by
  simp only [obs_eq Q h, whitney, map_add, LinearMap.add_apply]
  rw [h y.p1 x.p1]
  ring

lemma copies_p1 (Q : LinearMap.BilinForm ℚ V) (x : Pont V) (n : ℕ) :
    Q (copies Q x n).p1 x.p1 = n * Q x.p1 x.p1 := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    simp only [copies, whitney, map_add, LinearMap.add_apply, ih]
    push_cast
    ring

lemma obs_copies (Q : LinearMap.BilinForm ℚ V) (h : ∀ x y, Q x y = Q y x) (t x : Pont V) (n : ℕ) :
    obstruction Q t (copies Q x n) =
      n * obstruction Q t x + (n.choose 2 : ℚ) * Q x.p1 x.p1 / 72 := by
  induction n with
  | zero => simp [copies, obs_eq Q h]
  | succ n ih =>
    have h1 : ((n + 1).choose 2 : ℚ) = n + n.choose 2 := by
      rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]
      push_cast
      ring
    rw [copies, obs_add Q h, ih, copies_p1, h1]
    push_cast
    ring

lemma hyp_apply (x y : ℚ × ℚ) : hyperbolic x y = x.1 * y.2 + x.2 * y.1 := rfl

end OMA_Helpers

open OMA.S_mo_395598 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_395598.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro H _ _ e T u v
    have h : T * ((u - 1) * (v - 1)) = T * (u * v) - T * u - T * v + T := by ring
    rw [h, map_add, map_sub, map_sub]
    ring
  · intro V _ _ Q h t x
    have h2 : obstruction Q t x = 0 → obstruction Q t (whitney Q x x) = Q x.p1 x.p1 / 72 := by
      intro h0
      rw [obs_add Q h, h0]
      ring
    refine ⟨obs_add Q h t x, obs_copies Q h t x, h2, ?_⟩
    intro h0 hpos
    rw [h2 h0]
    constructor
    · intro hq
      by_contra hne
      have := hpos _ hne
      linarith
    · intro hx
      simp [hx]
  · intro a b s
    have hs : ∀ x y, hyperbolic x y = hyperbolic y x := by
      intro x y
      rw [hyp_apply, hyp_apply]
      ring
    refine ⟨1152 * a * b / 7, ?_, ?_⟩
    · rw [obs_eq _ hs]
      simp only [hyp_apply, Prod.fst_zero, Prod.snd_zero]
      ring
    · rw [obs_add _ hs, obs_eq _ hs]
      simp only [hyp_apply, Prod.fst_zero, Prod.snd_zero]
      ring
