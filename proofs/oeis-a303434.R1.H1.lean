import OMAReductions.R_oeis_a303434_R1

namespace Sun303434

theorem turn (a b : ℤ) (h : (a^2+b^2)%3=1) :
    ∃ u v : ℤ, 625*(a^2+b^2) = u^2+v^2 ∧ u%3=2 ∧ v%3=0 ∧ -u ≤ v ∧ v ≤ u := by
  let P (x y : ℤ) := ∃ u v : ℤ,
    625*(x^2+y^2) = u^2+v^2 ∧ u%3=2 ∧ v%3=0 ∧ -u ≤ v ∧ v ≤ u
  have rotate (x y : ℤ) (hx : x%3=2) (hy : y%3=0) : P x y := by
    have cones :
        (-(25*x) ≤ 25*y ∧ 25*y ≤ 25*x) ∨
        (-(7*x-24*y) ≤ 24*x+7*y ∧ 24*x+7*y ≤ 7*x-24*y) ∨
        (-(-20*x-15*y) ≤ 15*x-20*y ∧ 15*x-20*y ≤ -20*x-15*y) ∨
        (-(-20*x+15*y) ≤ -15*x-20*y ∧ -15*x-20*y ≤ -20*x+15*y) ∨
        (-(7*x+24*y) ≤ -24*x+7*y ∧ -24*x+7*y ≤ 7*x+24*y) := by omega
    rcases cones with h|h|h|h|h
    · exact ⟨25*x,25*y,by ring,by omega,by omega,h⟩
    · exact ⟨7*x-24*y,24*x+7*y,by ring,by omega,by omega,h⟩
    · exact ⟨-20*x-15*y,15*x-20*y,by ring,by omega,by omega,h⟩
    · exact ⟨-20*x+15*y,-15*x-20*y,by ring,by omega,by omega,h⟩
    · exact ⟨7*x+24*y,-24*x+7*y,by ring,by omega,by omega,h⟩
  have sign (x y : ℤ) (hx : x%3≠0) (hy : y%3=0) : P x y := by
    by_cases good : x%3=2
    · exact rotate x y good hy
    · simpa [P] using rotate (-x) y (by omega) hy
  have hres := (((Int.mod_modEq a 3).pow 2).add ((Int.mod_modEq b 3).pow 2)).eq.trans h
  have split : (a%3≠0 ∧ b%3=0) ∨ (b%3≠0 ∧ a%3=0) := by
    have ha0 : 0 ≤ a%3 := by omega
    have ha1 : a%3 < 3 := by omega
    have hb0 : 0 ≤ b%3 := by omega
    have hb1 : b%3 < 3 := by omega
    interval_cases a%3 <;> interval_cases b%3 <;> norm_num at hres <;> norm_num
  rcases split with ⟨ha,hb⟩|⟨hb,ha⟩
  · exact sign a b ha hb
  · simpa [P, add_comm] using sign b a hb ha

end Sun303434

theorem OMA.solution : OMA.R_oeis_a303434_R1.H1 := by
  exact Sun303434.turn
