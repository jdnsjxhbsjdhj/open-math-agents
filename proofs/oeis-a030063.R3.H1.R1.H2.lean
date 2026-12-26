import OMAReductions.R_oeis_a030063_R3_H1_R1
import Mathlib

/-!
Plus-sign version of the two-step descent for OEIS A030063.
Here Y = 2dl+1 is 1 modulo 2d and the orbit tracks the pair (X,l).
The intermediate possibility W = u would force 4l(l-a) = 1,
so the descent reaches (1,0).
-/

private def orbit (a d u : ℤ) : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | k+1 => let p := orbit a d u k
    ((2*a*d+1)*p.1+2*a*u*(2*d*p.2+1), (2*a*d+1)*p.2+u*p.1+a)

private lemma half {a d u : ℤ} (ha : 0 < a) (had : a < d)
    (hu : 0 < u) (hs : u*u = a*d+1) (X Y : ℤ) (hx : 0 < X) (hy : d ≤ Y)
    (hn : d*X^2-a*Y^2 = d-a) :
    ∃ Z W, 0 < Z ∧ 0 < W ∧ d*Z^2-a*W^2 = d-a ∧ X = u*Z+a*W ∧ Y = u*W+d*Z := by
  have hd : 0 < d := by omega
  have hY : 0 < Y := by omega
  refine ⟨u*X-a*Y,u*Y-d*X,?_,?_,by linear_combination (d*X^2-a*Y^2)*hs+hn,
    by linear_combination -X*hs,by linear_combination -Y*hs⟩
  · nlinarith [mul_pos hu hx,mul_pos ha hY,
      show (u*X)^2-(a*Y)^2 = X^2+a*(d-a) by linear_combination X^2*hs+a*hn]
  · nlinarith [mul_pos hu hY,mul_pos hd hx,
      show (u*Y)^2-(d*X)^2 = Y^2-d*(d-a) by linear_combination Y^2*hs-d*hn]

private lemma descend {a d u : ℤ} (ha : 0 < a) (had : a < d) (hu : 0 < u)
    (hs : u*u = a*d+1) (t : ℕ) (X l : ℤ) (ht : l.toNat = t)
    (hx : 0 < X) (hl : 0 ≤ l) (hn : d*X^2-a*(2*d*l+1)^2 = d-a) :
    ∃ m : ℕ, orbit a d u m = (X,l) := by
  induction t using Nat.strong_induction_on generalizing X l with
  | h t ih =>
    have hd : 0 < d := by omega
    rcases hl.eq_or_lt with rfl|hl
    · obtain rfl : X = 1 := by nlinarith [mul_pos hd hx]
      exact ⟨0,rfl⟩
    have hud : u < d := by nlinarith
    obtain ⟨Z,W,hz,hw,hzw,hx',hy'⟩ := half ha had hu hs X _ hx (by nlinarith) hn
    have hwid : W-u = d*(2*u*l-X) := by linear_combination d*hx'-u*hy'-W*hs
    have hwbig : d ≤ W := by
      rcases lt_trichotomy (2*u*l-X) 0 with h|h|h
      · nlinarith
      · have := mul_left_cancel₀ hd.ne' (show d*(4*(l*(l-a))) = d*1 by
          linear_combination hn-4*d*l^2*hs+d*(2*u*l+X)*h)
        omega
      · nlinarith
    obtain ⟨P,Q,hp,hq,hpq,hz',hw'⟩ := half ha had hu hs Z W hz hwbig hzw
    obtain rfl : Q = 2*d*(l-Z)+1 := by linear_combination d*hz'-u*hw'-hy'-Q*hs
    obtain ⟨m,hm⟩ := ih _ (by omega) P (l-Z) rfl hp (by nlinarith) hpq
    refine ⟨m+1,Prod.ext ?_ ?_⟩ <;> simp only [orbit,hm]
    · linear_combination -hx'-u*hz'-a*hw'-P*hs
    · linear_combination -hz'

theorem OMA.solution : OMA.R_oeis_a030063_R3_H1_R1.H2 := by
  intro a d u i l ha had hu hs hi hl he
  obtain ⟨_|m,ho⟩ := descend ha had hu hs _ (2*a*i+1) l rfl (by positivity) hl.le
    (by linear_combination 4*a*d*he)
  · injection ho; omega
  refine ⟨fun k => (orbit a d u k).2,m+1,rfl,by simp [orbit],fun k => ?_,by omega,by simp [ho]⟩
  simp only [orbit]
  linear_combination 2*a*(2*d*(orbit a d u k).2+1)*hs
