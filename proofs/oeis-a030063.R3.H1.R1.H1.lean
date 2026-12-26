import OMAReductions.R_oeis_a030063_R3_H1_R1
import Mathlib

/-!
Dujella's gap for a Diophantine quadruple. The norm calculation gives a
dichotomy. If d is small enough, b,c,d must form an Euler triple.
The missing square ad+1 then falls strictly between consecutive squares.
-/

private lemma root {a d : ℤ} (ha : 0 < a) (hd : 0 < d) (h : IsSquare (a*d+1)) :
    ∃ u, 0 < u ∧ u*u = a*d+1 :=
  let ⟨x,hx⟩ := h; ⟨|x|, abs_pos.2 (by rintro rfl; nlinarith), by simp [hx]⟩

theorem OMA.solution : OMA.R_oeis_a030063_R3_H1_R1.H1 := by
  intro a b c d ha hab hbc hcd hr hs ht hx hv hw
  have hb : 0 < b := by omega
  have hc : 0 < c := by omega
  have hd : 0 < d := by omega
  have hp := mul_pos hb hc
  obtain ⟨r,hr,hr'⟩ := root ha hb hr
  obtain ⟨s,hs,hs'⟩ := root ha hc hs
  obtain ⟨t,ht,ht'⟩ := root hb hc ht
  have hbt : b < t := by nlinarith
  obtain ⟨u,hu,hu'⟩ := root ha hd hx
  obtain ⟨v,hv,hv'⟩ := root hb hd hv
  obtain ⟨w,hw,hw'⟩ := root hc hd hw
  by_contra! h
  -- Dujella's gap: if d ≤ 4bc then d = b+c+2t
  have hh1 : (b*c)*(b*d)*(c*d) < (t*t)*(v*v)*(w*w) := by
    rw [ht',hv',hw']
    gcongr <;> omega
  have hh : b*c*d < t*v*w := lt_of_mul_self_lt_mul_self₀ (by positivity) (by linarith)
  have hz : (d-b-c-2*t)*(d-b-c+2*t) = 0 := Int.eq_zero_of_abs_lt_dvd
    (m := b+c+d+2*b*c*d+2*t*v*w) ⟨b+c+d+2*b*c*d-2*t*v*w, by
      linear_combination 4*((v*w)^2-1)*ht' + 4*(b*c+1)*(w^2*hv' + (b*d+1)*hw')⟩
    (abs_lt.2 ⟨by linarith [sq_nonneg (d-b-c), mul_pos hp (show 0 < d-1 by omega)],
      by linarith [mul_le_mul_of_nonneg_right h hd.le,
        mul_pos (show 0 < b+c by omega) (show 0 < 2*d-b-c by omega)]⟩)
  obtain rfl : d = b+c+2*t := by cases mul_eq_zero.1 hz <;> omega
  -- a(b+c+2t)+1 lies strictly between (r+s-1)^2 and (r+s)^2
  have hhi : a*t < r*s := lt_of_mul_self_lt_mul_self₀ (by positivity)
    (by linarith [congr($hr'*$hs'), congr(a*a*$ht'), mul_lt_mul_of_pos_left hab ha, mul_pos ha hc])
  have hlo : (r-1)*(s-1) < a*t := lt_of_mul_self_lt_mul_self₀ (by positivity)
    (by linarith [mul_le_mul (by linarith : (r-1)^2 ≤ a*b) (by linarith : (s-1)^2 ≤ a*c)
                    (sq_nonneg _) (by positivity), congr(a*a*$ht'), mul_pos ha ha])
  have h₁ : u < r+s := lt_of_mul_self_lt_mul_self₀ (by positivity) (by linarith)
  have h₂ : r+s-1 < u := lt_of_mul_self_lt_mul_self₀ hu.le (by linarith)
  omega
