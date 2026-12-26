import OMAStatements.S_mo_501427
import Mathlib

-- Problem: mo-501427
-- Upstream: https://mathoverflow.net/questions/501427
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_501427
open OMA.S_mo_501427

lemma sum_eq {d k : Nat} (f : Fin k → Fin d → Int) :
    zVecSum k f = ∑ i, f i := by
  induction k with
  | zero => rw [zVecSum, Fin.sum_univ_zero]; rfl
  | succ k ih =>
    rw [zVecSum, ih, Fin.sum_univ_castSucc]
    rfl

lemma indep {d n : Nat} (v : Fin (n+1) → Fin d → Int) (s : Fin n → Int)
    (h : ZLinIndep (n+1) v) :
    ZLinIndep n (fun i => zVecAdd (v i.succ) (zVecSmul (s i) (v 0))) := by
  intro c hc i
  rw [sum_eq] at hc
  change ∑ j, c j • (v j.succ + s j • v 0) = (0 : Fin d → Int) at hc
  simp only [smul_add, smul_smul, Finset.sum_add_distrib, ← Finset.sum_smul] at hc
  let b : Fin (n+1) → Int := Fin.cons (∑ j, c j * s j) c
  have hb : ∑ j, b j • v j = (0 : Fin d → Int) := by
    rw [Fin.sum_univ_succ, add_comm]
    simpa [b] using hc
  have hh := h b (by rw [sum_eq]; exact hb) i.succ
  simpa [b] using hh

lemma slide {d n : Nat} (L : SympLattice d) (v : Fin (n+1) → Fin d → Int)
    (w : Fin d → Int) (hp : L.ω (v 0) w = 1 ∨ L.ω (v 0) w = -1)
    (hv : ∀ i j, L.ω (v i) (v j) = 0) :
    ∃ u : Fin n → Fin d → Int,
      (∀ i, L.ω (u i) (v 0) = 0 ∧ L.ω (u i) w = 0) ∧
      (∀ i j, L.ω (u i) (u j) = 0) ∧ (ZLinIndep (n+1) v → ZLinIndep n u) := by
  let s := fun i : Fin n => -L.ω (v i.succ) w * L.ω (v 0) w
  let u := fun i : Fin n => zVecAdd (v i.succ) (zVecSmul (s i) (v 0))
  have hz (i : Fin n) (j : Fin (n+1)) : L.ω (u i) (v j) = 0 := by
    simp [u, L.ω_add_left, L.ω_smul_left, hv]
  refine ⟨u, ?_, ?_, indep v s⟩
  · intro i
    refine ⟨hz i 0, ?_⟩
    rcases hp with h | h <;> simp [u, s, L.ω_add_left, L.ω_smul_left, h]
  · intro i j
    change L.ω (zVecAdd _ _) (u j) = 0
    rw [L.ω_add_left, L.ω_smul_left, L.ω_skew (v i.succ), L.ω_skew (v 0),
      hz, hz]
    ring

end OMA.Aux_mo_501427

open OMA.S_mo_501427 OMA.Aux_mo_501427

theorem OMA.solution : type_of% @OMA.S_mo_501427.main := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x y
    have h : ∃ k : Fin 4, iterPerm boundaryPerm k.val x = y := by
      revert x y
      decide
    obtain ⟨k, hk⟩ := h
    exact ⟨k.val, k.isLt, hk⟩
  · decide
  · intro k hk hl
    interval_cases k <;> decide
  · unfold closedSurfaceEuler
    omega
  · intro g hg M hp
    let o : Fin g := ⟨0, hg⟩
    refine ⟨fun i => -M i o * M o o, fun j => -M o j * M o o, rfl, ?_, ?_⟩
    · intro j hj
      rcases hp with h | h <;> simp [applyColSlides, applyRowSlides, hj, o, h]
    · intro i hi
      rcases hp with h | h <;> simp [applyColSlides, applyRowSlides, hi, o, h]
  · intro d g hg L α β hp ha hb
    cases g with
    | zero => omega
    | succ n =>
      change L.ω (α 0) (β 0) = 1 ∨ L.ω (α 0) (β 0) = -1 at hp
      constructor
      · intro x
        let a := L.ω x (β 0) * L.ω (α 0) (β 0)
        let b := -L.ω x (α 0) * L.ω (α 0) (β 0)
        let y := zVecAdd x (zVecAdd (zVecSmul (-a) (α 0)) (zVecSmul (-b) (β 0)))
        have hs : L.ω (β 0) (α 0) = -L.ω (α 0) (β 0) := L.ω_skew _ _
        refine ⟨a, b, y, ?_, ?_, ?_, ?_⟩
        · funext i
          simp only [y, zVecAdd, zVecSmul, Fin.zero_eta]
          ring
        · change L.ω y (α 0) = 0
          rcases hp with h | h <;>
            simp [y, L.ω_add_left, L.ω_smul_left, L.ω_alt, hs, b, h]
        · change L.ω y (β 0) = 0
          rcases hp with h | h <;>
            simp [y, L.ω_add_left, L.ω_smul_left, L.ω_alt, a, h]
        · intro a' b' y' he h₁ h₂
          simp only [Fin.zero_eta] at h₁ h₂
          have e₁ := congrArg (fun z => L.ω z (α 0)) he
          have e₂ := congrArg (fun z => L.ω z (β 0)) he
          simp only [Fin.zero_eta, L.ω_add_left, L.ω_smul_left, L.ω_alt, hs,
            h₁, h₂] at e₁ e₂
          have ea : a' = a := by
            rcases hp with h | h <;> simp [a, e₂, h]
          have eb : b' = b := by
            rcases hp with h | h <;> simp [b, e₁, h]
          refine ⟨ea, eb, ?_⟩
          funext i
          have hi := congrFun he i
          simp only [Fin.zero_eta, zVecAdd, zVecSmul, ea, eb] at hi
          simp only [y, zVecAdd, zVecSmul]
          linear_combination -hi
      · obtain ⟨u, hu, iu, lu⟩ := slide L α (β 0) hp ha
        obtain ⟨v, hv, iv, lv⟩ := slide L β (α 0) (by rw [L.ω_skew]; omega) hb
        exact ⟨u, v, fun i => ⟨(hu i).1, (hu i).2, (hv i).2, (hv i).1⟩,
          fun i j => ⟨iu i j, iv i j⟩, lu, lv⟩
  · intro V G r b bd conn u v hu hv
    let f := fun i => if r i then some i else none
    have path (x z : Fin V) (p : Reachable G.adj x z) :
        Reachable (cappedAdj G r b) (f x) (f z) := by
      induction p with
      | refl => exact .refl _
      | @step x y z e _ ih =>
        cases hx : r x <;> cases hy : r y
        · simpa [f, hx, hy] using ih
        · refine Reachable.step (y := f y) ?_ ih
          simpa [f, hx, hy, cappedAdj] using bd y x hy hx (G.symm _ _ e)
        · refine Reachable.step (y := f y) ?_ ih
          simpa [f, hx, hy, cappedAdj] using bd x y hx hy e
        · refine Reachable.step (y := f y) ?_ ih
          simpa [f, hx, hy, cappedAdj] using e
    simpa [f, hu, hv] using path u v (conn u v)
