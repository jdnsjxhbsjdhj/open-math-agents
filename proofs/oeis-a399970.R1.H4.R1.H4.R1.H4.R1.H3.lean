import OMAReductions.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a399970_R1_H4_R1_H4_R1_H4_R1.H3 := by
  intro a b c r s t v U V n m ha ab cg hr hs ht hu hv er es et eu ev vs hm mn nm ratio dv
  zify at hm mn nm
  generalize (m:ℤ) = m, (n:ℤ) = n at *
  have hc : 0<c := by omega
  have hb := ha.trans ab
  have mp : 0 < m := by omega
  have np : 0 < n := by omega
  have uniq {U V : ℤ} (p : 0<U) (q : 0<V) (eq : U^2*c=V^2*c) : U=V :=
    (sq_eq_sq₀ p.le q.le).1 (mul_right_cancel₀ hc.ne' eq)
  rcases vs with one | two
  · have us := uniq hu hs (by rw [eu,es,one]; ring)
    have vt := uniq hv ht (by rw [ev,et,one]; ring)
    refine ⟨v,sq_eq_one_iff.1 one,.inl ⟨rfl,us,vt,?_⟩⟩
    rw [us,vt] at dv
    have bal : n^2-m^2 < 2*(m^2*b-n^2*a) := by
      apply lt_of_mul_lt_mul_left _ mp.le
      nlinarith only [ratio,mul_nonneg (show 0 ≤ a-1 by omega) (mul_nonneg (sq_nonneg n) (sub_nonneg.mpr mn.le)),
        mul_pos (mul_pos (show 0<2*n+m by omega) (sub_pos.mpr mn)) (sub_pos.mpr mn)]
    have dp : 0 < m^2*b-n^2*a := by nlinarith only [bal,mn,hm]
    by_contra! h
    have ddl : 4*(m^2*b-n^2*a) < c := by nlinarith only [h,mul_nonneg ha.le (sq_nonneg n)]
    have km : 4*m^2 < c := by nlinarith only [h,mul_nonneg (sq_nonneg m) (show 0≤b-1 by omega)]
    set R := m*t
    set N := n*s
    have rp : 0<R := mul_pos mp ht
    have nq : 0<N := mul_pos np hs
    have ident : R^2-N^2=c*(m^2*b-n^2*a)-(n^2-m^2) := by
      unfold R N
      linear_combination m^2*et-n^2*es
    have nr : N<R := lt_of_pow_lt_pow_left₀ 2 rp.le (by linarith [mul_nonneg (show 0 ≤ c-2 by omega) dp.le])
    have half : 2*R < c := lt_of_pow_lt_pow_left₀ 2 hc.le (by
      linarith [(show 4*R^2 = 4*m^2*b*c+4*m^2 by unfold R; linear_combination 4*m^2*et),
        mul_le_mul_of_nonneg_right (show 4*m^2*b+1≤c by omega) hc.le])
    rcases sq_eq_one_iff.1 one with rfl|rfl <;>
      have e := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv (by omega) <;>
      linarith [congrArg ((R+N)*·) e, mul_le_mul_of_nonneg_right (show R+N+2 ≤ c by omega) dp.le]
  set w := r*c-s*t
  have l : (r*c)^2-(s*t)^2=c^2-(a+b)*c-1 := by
    rw [mul_pow,mul_pow,er,es,et]
    ring
  have wp : 0<w := sub_pos.2 (lt_of_pow_lt_pow_left₀ 2 (mul_pos hr hc).le (by
    linarith [mul_le_mul_of_nonneg_right (show a+b+1≤c by omega) hc.le]))
  have hw : w^2-1=c*(2*r*w-c+a+b) := by
    unfold w
    linear_combination -l
  have uu : U=r+a*w := uniq hu (by positivity) (by rw [eu,two]; linear_combination a*hw-c*er)
  have vv : V=r+b*w := uniq hv (by positivity) (by rw [ev,two]; linear_combination b*hw-c*er)
  obtain ⟨ε,eps,e⟩ : ∃ ε : ℤ, (ε=1 ∨ ε= -1) ∧ v=ε*w :=
    (sq_eq_sq_iff_eq_or_eq_neg.1 two).elim (fun k => ⟨1,.inl rfl,by linarith⟩) fun k => ⟨-1,.inr rfl,by linarith⟩
  refine ⟨ε,eps,.inr ⟨e,uu,vv,?_⟩⟩
  rw [e,uu,vv] at dv
  have avg : 2*r ≤ a+b := by nlinarith only [er,hr,ha,hb,ab]
  have sep : (n+m)*(b-a)<2*(b*m^2-a*n^2) := by
    have pos : 0 < 2*m^2*n^2-(n+m)*(n^2+n*m+m^2) := by
      nlinarith only [mul_nonneg (pow_nonneg mp.le 3) (sub_nonneg.2 hm),
        mul_pos (mul_pos (pow_pos mp 2) (sub_pos.2 mn)) (show 0<4*m-9 by omega),
        mul_nonneg (sq_nonneg (n-m)) (show 0 ≤ 2*m^2-4*m-n by nlinarith only [hm,nm])]
    apply lt_of_mul_lt_mul_left _ (pow_nonneg mp.le 3)
    linarith only [mul_lt_mul_of_pos_left ratio (show 0<2*m^2-n-m by nlinarith only [hm,nm]),
      mul_pos ha (mul_pos pos (sub_pos.mpr mn))]
  dsimp only
  rw [add_sub_assoc]
  set D := b*m^2-a*n^2
  set E := m*b-n*a
  have ep : 0<E := by
    unfold E
    apply lt_of_mul_lt_mul_left _ (sq_nonneg m)
    nlinarith only [ratio,mul_le_mul_of_nonneg_left (show m^2≤n^2 by nlinarith only [hm,mn])
      (mul_pos ha np).le]
  have he : E+(n-m)*r<D := by
    unfold D E
    linarith only [sep,mul_le_mul_of_nonneg_left avg (sub_nonneg.mpr mn.le)]
  have rp := mul_pos (sub_pos.mpr mn) hr
  have dp : 0<D := by omega
  have up : D+E<2*b*m^2 := by
    unfold D E
    nlinarith only [mul_nonneg hb.le (show 0≤ m^2-m by nlinarith only [hm]),
      mul_pos ha (show 0<n^2+n by positivity)]
  have mod : c ∣ (ε*D+E)^2-(n-m)^2*r^2 := by
    convert dv.linear_comb ⟨_,hw⟩ (-((ε*D+E)*w+(n-m)*r)) (-(ε*D+E)^2) using 1
    · rfl
    unfold D E
    ring
  refine ⟨mod,Int.le_of_dvd ?_ mod,?_⟩ <;> rcases eps with rfl|rfl <;>
    linarith [mul_pos (sub_pos.2 he) (show 0<D-E+(n-m)*r by omega), mul_pos dp ep,
      mul_pos (sub_pos.2 up) (show 0<2*b*m^2+D+E by omega), sq_nonneg ((n-m)*r)]
