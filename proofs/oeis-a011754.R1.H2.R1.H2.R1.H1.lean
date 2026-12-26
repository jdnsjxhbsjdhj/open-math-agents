import OMAReductions.R_oeis_a011754_R1_H2_R1_H2_R1

-- Step oeis-a011754.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a011754.R1.H2.R1.H2.R1
-- Credit: @meat-daemon-404
-- H1 := let E := fun L : List ℕ =>     let d := fun i : Fin L.length =>       (if L.get i = 1 then (1:ℝ) else 0) - (if L.get i = 0 then 1 else 0)     ∑ t : Fin L.length, (∑ i : Fin L.length, d i * d (i + t))^2   ∀ L : List ℕ, 0 < L.length →     (((L.filter (· = 1)).length : ℝ) - ((L.filter (· = 0)).length : ℝ))^4 ≤       (L.length : ℝ) * E L

open Finset

private lemma indicatorCount (L : List ℕ) (b : ℕ) :
    (∑ i : Fin L.length, if L.get i = b then (1 : ℝ) else 0) =
      ((L.filter (· = b)).length : ℝ) := by
  let g := fun x : ℕ => if x = b then (1 : ℝ) else 0
  change (∑ i : Fin L.length, g (L.get i)) = _
  rw [← Fin.sum_ofFn, List.ofFn_comp' L.get g, List.ofFn_get]
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    by_cases h : a = b <;> simp [h, g, add_comm]

-- Each position i sees every other position exactly once as the shift varies.
private lemma corrTotal {m : ℕ} [NeZero m] (d : Fin m → ℝ) :
    (∑ t, ∑ i, d i * d (i + t)) = (∑ i, d i)^2 := by
  have shift (i : Fin m) : (∑ t, d (i + t)) = ∑ t, d t :=
    Equiv.sum_comp (Equiv.addLeft i) d
  rw [sum_comm]
  simp_rw [← mul_sum, shift]
  rw [← sum_mul, sq]

theorem OMA.solution : OMA.R_oeis_a011754_R1_H2_R1_H2_R1.H1 := by
  intro L hL
  let : NeZero L.length := ⟨hL.ne'⟩
  let d := fun i : Fin L.length =>
    (if L.get i = 1 then (1 : ℝ) else 0) - (if L.get i = 0 then 1 else 0)
  let C := fun t : Fin L.length => ∑ i, d i * d (i + t)
  have score : (∑ i, d i) =
      ((L.filter (· = 1)).length : ℝ) - ((L.filter (· = 0)).length : ℝ) := by
    unfold d
    rw [sum_sub_distrib, indicatorCount, indicatorCount]
  have bound : (∑ t, C t)^2 ≤ (L.length : ℝ) * ∑ t, (C t)^2 := by
    simpa only [card_univ, Fintype.card_fin] using
      (sq_sum_le_card_mul_sum_sq (s := univ) (f := C))
  have total : (∑ t, C t) = (∑ i, d i)^2 := corrTotal d
  rw [total, score, ← pow_mul] at bound
  exact bound
