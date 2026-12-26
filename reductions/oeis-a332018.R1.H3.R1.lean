import OMAReductions.R_oeis_a332018_R1

namespace OMA.R_oeis_a332018_R1_H3_R1
open OMA.S_oeis_a332018 Function

theorem v_lower (p x k : ℕ) (hp : p ≠ 1) (hx : x ≠ 0) (h : p^k ∣ x) :
    k ≤ padicValNat p x :=
  (padicValNat_dvd_iff_le_of_ne_one hp hx).1 h

theorem v_upper (p x k : ℕ) (hp : p ≠ 1) (hx : x ≠ 0) (h : ¬ p^(k+1) ∣ x) :
    padicValNat p x ≤ k := by
  have ht : p^(k+1) ∣ x ↔ k+1 ≤ padicValNat p x := padicValNat_dvd_iff_le_of_ne_one hp hx
  by_contra! hl
  exact h (ht.2 hl)

theorem v3zero (x : ℕ) (hx : x ≠ 0) (hr : x % 3 ≠ 0) :
    padicValNat 3 x = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply v_upper 3 x 0 (by decide) hx
  norm_num
  omega

theorem first_step (t : ℕ) : a (24*t+23) = 30*t+29 := by
  have hgo : ¬ ((24*t+23)%2=0 ∨ (24*t+23)%3=0) := by omega
  have hx : 5*(24*t+23)+1=120*t+116 := by omega
  have hdiv : 2^2 ∣ 120*t+116 := by norm_num; omega
  have hnd : ¬ 2^3 ∣ 120*t+116 := by norm_num; omega
  have hl := v_lower 2 (120*t+116) 2 (by decide) (by omega) hdiv
  have hh := v_upper 2 (120*t+116) 2 (by decide) (by omega) hnd
  have he : padicValNat 2 (120*t+116)=2 := by omega
  have hf := v3zero (120*t+116) (by omega) (by omega)
  simp only [a, if_neg hgo, hx, removeTwoThree, he, hf]
  norm_num
  omega

theorem second_formula (t : ℕ) :
    a (30*t+29) = (150*t+146)/(2^padicValNat 2 (150*t+146)) := by
  have hgo : ¬ ((30*t+29)%2=0 ∨ (30*t+29)%3=0) := by omega
  have hx : 5*(30*t+29)+1=150*t+146 := by omega
  have hf := v3zero (150*t+146) (by omega) (by omega)
  simp [a, if_neg hgo, hx, removeTwoThree, hf]

theorem residue_from_four_small (q r : ℕ) (hr : r < 4)
    (hd : 4 ∣ 600*q+150*r+146) (hnd : ¬ 8 ∣ 600*q+150*r+146) : r=3 := by
  interval_cases r
  · obtain ⟨k,hk⟩ := hd
    omega
  · exact False.elim (hnd ⟨75*q+37, by ring⟩)
  · obtain ⟨k,hk⟩ := hd
    omega
  · rfl

theorem residue_from_four (t : ℕ) (hd : 4 ∣ 150*t+146)
    (hnd : ¬ 8 ∣ 150*t+146) : t%4=3 := by
  have harg : 150*t+146=600*(t/4)+150*(t%4)+146 := by
    calc
      _ = 150*(4*(t/4)+t%4)+146 := congrArg (fun z : ℕ => 150*z+146) (Nat.div_add_mod t 4).symm
      _ = _ := by ring
  apply residue_from_four_small (t/4) (t%4) (Nat.mod_lt _ (by decide))
  · simpa only [← harg] using hd
  · simpa only [← harg] using hnd

theorem mul_div_four (m : ℕ) : (m*2)/4=m/2 := by omega

theorem two_step_classes (t : ℕ) (h : 24*t+23 ≤ a (a (24*t+23))) :
    (t%2=0 ∧ a (a (24*t+23))=75*t+73) ∨
    (t%4=3 ∧ a (a (24*t+23))=(75*t+73)/2) := by
  have hne : 150*t+146 ≠ 0 := by omega
  rw [first_step,second_formula] at h ⊢
  generalize hval : padicValNat 2 (150*t+146) = e at h ⊢
  change 24*t+23 ≤ (150*t+146)/(2^e) at h
  change (t%2=0 ∧ (150*t+146)/(2^e)=75*t+73) ∨
    (t%4=3 ∧ (150*t+146)/(2^e)=(75*t+73)/2)
  have h2 : 2^1 ∣ 150*t+146 := by norm_num; omega
  have he1 : 1 ≤ e := hval ▸ v_lower 2 (150*t+146) 1 (by decide) hne h2
  have hp : 0 < (2:ℕ)^e := by positivity
  have hbound := (Nat.le_div_iff_mul_le hp).mp h
  have he2 : e≤2 := by
    by_contra! hh
    have hb : 8 ≤ (2:ℕ)^e := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hh
    have hc := (Nat.mul_le_mul_left (24*t+23) hb).trans hbound
    omega
  by_cases he : e=1
  · have ht : t%2=0 := by
      by_contra hh
      have hd : 2^2 ∣ 150*t+146 := by norm_num; omega
      have hl : 2 ≤ e := hval ▸ v_lower 2 (150*t+146) 2 (by decide) hne hd
      omega
    left
    refine ⟨ht, ?_⟩
    rw [he]
    norm_num
    omega
  · have he' : e=2 := by omega
    have hl : 2 ≤ padicValNat 2 (150*t+146) := by rw [hval,he']
    have hd : 2^2 ∣ 150*t+146 :=
      (padicValNat_dvd_iff_le_of_ne_one (by decide : (2:ℕ) ≠ 1) hne).2 hl
    have hnd : ¬ 2^3 ∣ 150*t+146 := by
      intro hdiv
      have hv := v_lower 2 (150*t+146) 3 (by decide) hne hdiv
      rw [hval,he'] at hv
      omega
    have ht : t%4=3 := residue_from_four t hd hnd
    right
    refine ⟨ht, ?_⟩
    rw [he']
    change (150*t+146)/4=(75*t+73)/2
    rw [show 150*t+146=(75*t+73)*2 by omega]
    exact mul_div_four _

theorem branch_bound (m n e f : ℕ) (_hn : 0 < n)
    (hmod : ¬ (m%2=0 ∨ m%3=0)) (h2 : 2^e ∣ 5*m+1)
    (h3 : 3^f ∣ 5*m+1) (hbudget : 5*m+1 < n*(2^e*3^f)) : a m < n := by
  have he := v_lower 2 (5*m+1) e (by decide) (by omega) h2
  have hf := v_lower 3 (5*m+1) f (by decide) (by omega) h3
  have hh := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) he)
    (Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) hf)
  have hp : 0 < 2^padicValNat 2 (5*m+1)*3^padicValNat 3 (5*m+1) := by positivity
  simp only [a, if_neg hmod, removeTwoThree]
  exact (Nat.div_lt_iff_lt_mul hp).2 (hbudget.trans_le (Nat.mul_le_mul_left n hh))

theorem third_even_family (u : ℕ) (h : u%3=1) : a (150*u+73) < 48*u+23 := by
  apply branch_bound _ _ 1 2 (by omega) (by omega)
  · norm_num; omega
  · norm_num; omega
  · norm_num; omega

theorem third_odd_family (u : ℕ) (h : u%4=1) : a (150*u+149) < 96*u+95 := by
  apply branch_bound _ _ 3 0 (by omega) (by omega)
  · norm_num; omega
  · simp
  · norm_num; omega

def H1 : Prop := ∀ u : ℕ, 10000 < 48*u+23 → u%3 ≠ 1 →
    ∃ j : ℕ, a^[j] (150*u+73) ≤ 48*u+23

def H2 : Prop := ∀ u : ℕ, 10000 < 96*u+95 → u%4 ≠ 1 →
    ∃ j : ℕ, a^[j] (150*u+149) ≤ 96*u+95

theorem main : H1 → H2 → OMA.R_oeis_a332018_R1.H3 := by
  intro h1 h2 n hn hmod htw
  let t := n/24
  have ht : n=24*t+23 := by omega
  have htw' : 24*t+23 ≤ a (a (24*t+23)) := ht ▸ htw
  rcases two_step_classes t htw' with ⟨hcase, hread⟩ | ⟨hcase, hread⟩
  · let u := t/2
    have hu : t=2*u := by omega
    have hN : n=48*u+23 := by omega
    have hread' : a^[2] n = 150*u+73 := by change a (a n)=_; rw [ht,hread,hu]; omega
    by_cases hgood : u%3=1
    · refine ⟨3,by decide,?_⟩
      rw [show (3:ℕ)=1+2 from rfl, iterate_add_apply, iterate_one, hread',hN]
      exact (third_even_family u hgood).le
    · obtain ⟨j,hj⟩ := h1 u (by omega) hgood
      exact ⟨j+2,by omega,by rw [iterate_add_apply,hread',hN]; exact hj⟩
  · let u := t/4
    have hu : t=4*u+3 := by omega
    have hN : n=96*u+95 := by omega
    have hread' : a^[2] n = 150*u+149 := by change a (a n)=_; rw [ht,hread,hu]; omega
    by_cases hgood : u%4=1
    · refine ⟨3,by decide,?_⟩
      rw [show (3:ℕ)=1+2 from rfl, iterate_add_apply, iterate_one, hread',hN]
      exact (third_odd_family u hgood).le
    · obtain ⟨j,hj⟩ := h2 u (by omega) hgood
      exact ⟨j+2,by omega,by rw [iterate_add_apply,hread',hN]; exact hj⟩

end OMA.R_oeis_a332018_R1_H3_R1
