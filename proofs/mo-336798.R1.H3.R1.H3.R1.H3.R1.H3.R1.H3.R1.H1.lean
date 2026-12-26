import OMAReductions.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Step mo-336798.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H1: hypothesis H1 of reduction mo-336798.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1
-- Credit: @istamenkovic

open Finset

/- The entrywise quadratic relation for B gives its row sums from the
diagonal of the ordinary matrix square. Expand the adjacency square
after multiplying by (q+1)^2, keeping the diagonal correction explicit.
The construction is equivariant, so all symmetries lift back to B. -/

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_mo_336798_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro n q B hq hn hd ho hs hm ha
  have hn' : (n : ℤ) = ((q : ℤ)+1)*((q : ℤ)^3+1) := by exact_mod_cast hn
  have hq' : (2 : ℤ) ≤ q := by exact_mod_cast hq
  have hrow (x : Fin n) : ∑ v, B x v = 0 := by
    have he (v : Fin n) : B x v * B v x + ((q : ℤ)-1)*B x v =
        (q : ℤ) + if x = v then ((q : ℤ)^2-1)*((q : ℤ)^2+q) else 0 := by
      rw [hs v x]
      by_cases h : x = v
      · subst v; rw [hd, if_pos rfl]; ring
      · rw [if_neg h]
        rcases ho x v h with h'|h' <;> rw [h'] <;> ring
    have ht := Finset.sum_congr (s₁ := univ) rfl (fun v _ => he v)
    rw [sum_add_distrib, sum_add_distrib, hm, hd, ← mul_sum, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, sum_ite_eq, if_pos (mem_univ _), hn'] at ht
    apply (mul_left_cancel₀ (by omega : (q : ℤ)-1 ≠ 0))
    linear_combination ht
  have hcol (y : Fin n) : ∑ v, B v y = 0 := by
    simp_rw [fun v => hs v y]
    exact hrow y
  let A : Fin n → Fin n → ℤ := fun x y => if B x y = -(q : ℤ) then 1 else 0
  have hdiag (x : Fin n) : A x x = 0 := by
    have he : (q : ℤ)^2 ≠ -(q : ℤ) := by nlinarith
    simp [A, hd, he]
  have hlin (x y : Fin n) : ((q : ℤ)+1)*A x y =
      1-B x y + if x=y then (q : ℤ)^2-1 else 0 := by
    by_cases h : x = y
    · subst y; rw [hdiag, hd, if_pos rfl]; ring
    · rw [if_neg h]
      unfold A
      rcases ho x y h with h'|h' <;> rw [h'] <;> split_ifs <;> omega
  refine ⟨A,hq,hn,?_,hdiag,?_,?_,?_⟩
  · intro x y
    unfold A
    split <;> simp
  · intro x y
    unfold A
    rw [hs x y]
  · intro x y
    let D : ℤ := (q : ℤ)^2-1
    have hterm (v : Fin n) :
        ((q : ℤ)+1)^2 * (A x v * A v y) =
          1-B x v-B v y+B x v * B v y +
          (if x=v then D*(1-B x y) else 0) +
          (if v=y then D*(1-B x y) else 0) +
          (if x=v then (if x=y then D^2 else 0) else 0) := by
      rw [show ((q : ℤ)+1)^2 * (A x v * A v y) =
        (((q : ℤ)+1)*A x v)*(((q : ℤ)+1)*A v y) by ring, hlin, hlin]
      dsimp only [D]
      by_cases h : x=v
      · subst v
        by_cases k : x=y
        · subst y; simp; ring
        · simp [k]; ring
      · by_cases k : v=y
        · subst v; simp [h]; ring
        · simp only [if_neg h, if_neg k]; ring
    have hsum := Finset.sum_congr (s₁ := univ) rfl (fun v _ => hterm v)
    simp only [← mul_sum, sum_add_distrib, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, hrow, hcol, hm, sum_ite_eq, sum_ite_eq',
      mem_univ, if_true, hn'] at hsum
    have hx := hlin x y
    apply mul_left_cancel₀ (show ((q : ℤ)+1)^2 ≠ 0 by positivity)
    dsimp only [D] at hsum
    by_cases h : x = y
    · rw [if_pos h] at hx hsum ⊢
      linear_combination hsum + ((q : ℤ)+1)*((q : ℤ)^2-q+2)*hx
    · rw [if_neg h] at hx hsum ⊢
      linear_combination hsum + ((q : ℤ)+1)*((q : ℤ)^2-q+2)*hx
  · intro σ hσ
    apply ha σ
    intro x y
    have h := hlin (σ x) (σ y)
    simp only [hσ, Equiv.apply_eq_iff_eq] at h
    linarith only [h, hlin x y]
