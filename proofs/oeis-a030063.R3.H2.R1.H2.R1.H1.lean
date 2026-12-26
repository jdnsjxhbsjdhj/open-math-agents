import OMAReductions.R_oeis_a030063_R3_H2_R1_H2_R1
import Mathlib

/-!
Two half-steps of Pell descent preserve the second coordinate modulo 2d.
The orbit is tracked as (X, l) with Y = 2 d l - 1, so l is read off
directly. Each half-step keeps W above -d, which forces the next l to
stay nonnegative; at l = 0 the point is (1, 0). There is no need to
assume that the norm-one unit is a fundamental unit.
-/

private def step (a d u : ℤ) (p : ℤ × ℤ) :=
  ((2*a*d+1)*p.1+2*a*u*(2*d*p.2-1), (2*a*d+1)*p.2+u*p.1-a)

private def orbit (a d u : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | k+1 => step a d u (orbit a d u k)

private lemma half {a d u : ℤ} (ha : 0 < a) (had : a < d)
    (hu : 0 < u) (hs : u*u = a*d+1) (X Y : ℤ) (hx : 0 < X) (hy : 0 < Y)
    (hn : d*X^2-a*Y^2 = d-a) :
    ∃ Z W, 0 < Z ∧ d*Z^2-a*W^2 = d-a ∧ X = u*Z+a*W ∧ Y = u*W+d*Z ∧
      (d ≤ Y → 0 < W) ∧ -d < W := by
  have hd : 0 < d := by omega
  refine ⟨u*X-a*Y,u*Y-d*X,?_,by linear_combination (d*X^2-a*Y^2)*hs+hn,
    by linear_combination -X*hs,by linear_combination -Y*hs,fun h => ?_,?_⟩ <;>
  nlinarith [mul_pos hu hx,mul_pos ha hy,mul_pos hu hy,mul_pos hd hx,mul_pos hd (mul_pos hu hy)]

private lemma descend {a d u : ℤ} (ha : 0 < a) (had : a < d) (hu : 0 < u)
    (hs : u*u = a*d+1) (X l : ℤ) (hx : 0 < X) (hl : -d < 2*d*l-1)
    (hn : d*X^2-a*(2*d*l-1)^2 = d-a) : ∃ m, orbit a d u m = (X,l) := by
  rcases (show 0 ≤ l by nlinarith).eq_or_lt with rfl|hl
  · obtain rfl : X = 1 := by nlinarith [mul_pos (ha.trans had) hx]
    exact ⟨0,rfl⟩
  have hY : d ≤ 2*d*l-1 := by nlinarith
  obtain ⟨Z,W,hz,hzw,rfl,hy,hw,-⟩ := half ha had hu hs X _ hx (by omega) hn
  obtain ⟨P,Q,hp,hpq,hz',rfl,-,hq⟩ := half ha had hu hs Z W hz (hw hY) hzw
  have hQ : Q = 2*d*(l-Z)-1 := by linear_combination d*hz'-hy-Q*hs
  obtain ⟨m,hm⟩ := descend ha had hu hs P (l-Z) hp (hQ ▸ hq) (hQ ▸ hpq)
  refine ⟨m+1,?_⟩
  simp only [orbit,hm,step,Prod.mk.injEq]
  exact ⟨by linear_combination -P*hs-2*a*u*hQ-u*hz',by linear_combination -hz'-a*hQ⟩
termination_by l.toNat

theorem OMA.solution : OMA.R_oeis_a030063_R3_H2_R1_H2_R1.H1 := by
  intro a d u i l ha had hu hs hi hl he
  obtain ⟨_|m,ho⟩ := descend ha had hu hs (2*a*i+1) l (by positivity) (by nlinarith)
    (by linear_combination 4*a*d*he)
  · exact (hl.ne (congrArg Prod.snd ho)).elim
  refine ⟨fun k => (orbit a d u k).2,m+1,rfl,by simp [orbit,step],fun k => ?_,by omega,
    congrArg Prod.snd ho⟩
  simp only [orbit,step]
  linear_combination 2*a*(2*d*(orbit a d u k).2-1)*hs
