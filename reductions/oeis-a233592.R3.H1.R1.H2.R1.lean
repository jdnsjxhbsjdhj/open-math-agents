import OMAReductions.R_oeis_a233592_R3_H1_R1
import Mathlib

/-!
# A233592 with larger deficit: a residue obstruction and shorter cutoff

Reduction oeis-a233592.R3.H1.R1.H2.R1. Credit: @MonMothma1ABY.
Source: Stanislav Sykora, https://oeis.org/A233592. The Lean statement is
by Sudharsan Rajendiran (statements/oeis-a233592.lean). This uses my
#365030 and #363048. See also @Mapika (#124488) and @lania980 (#188811).
The finite orbit and polynomial tests are adapted from my companion
reduction #367760. Only the merged parent and Mathlib are imported.

Write B = L²-k. The relation B(q+4) = 4L² gives coprime scales
u,v with B=u²t, q+4=v²t and 2L=uvt. In this branch 5u/2 < v < 2u³t.
Divide (L-1)v by v-u, with quotient a and remainder d. The first step
of the orbit and the cap on the third digit imply that a is the second
digit and 5(v-u)a < 2qd+2u(a+1). In particular 3u < 4d, strengthened
to u < d for v ≥ 4u. This rejects some candidates before iteration.

To bound the time, substitute x=m+m/y in a quadratic vanishing at x.
Divide the new polynomial by -m after clearing y². Scale the original
coefficients by m at the start of each run to keep these steps integral.
The discriminant is preserved under each normalized step. At the start
of a run of digit m its square root is at most m^m. The two coefficient
errors relative to x²-mx-m grow geometrically in at least one direction
from the midpoint. Each run thus has length at most 2m+16. Summation
gives the cutoff (q-(L-1))(q+(L-1)+15).

The two remaining exclusions are open. Each uses a bounded integer
iteration starting with x²-k. A digit exceeding q freezes the polynomial.
-/

namespace ZTime

lemma Quad.raise {P : ℤ × ℤ × ℤ} {x : ℝ} {h H m : ℤ} (hp : (fun (T : ℤ × ℤ × ℤ) (u : ℝ) (D : ℤ) =>
      0 < T.1 ∧ T.2.2 < 0 ∧ (T.1:ℝ)*u^2+T.2.1*u+T.2.2 = 0 ∧
      T.2.1^2-4*T.1*T.2.2 ≤ D^2) P x h)
    (hm : 0 < m) (b : 0 ≤ h) (le : m*h ≤ H) :
    (fun (T : ℤ × ℤ × ℤ) (u : ℝ) (D : ℤ) =>
      0 < T.1 ∧ T.2.2 < 0 ∧ (T.1:ℝ)*u^2+T.2.1*u+T.2.2 = 0 ∧
      T.2.1^2-4*T.1*T.2.2 ≤ D^2) (m*P.1,m*P.2.1,m*P.2.2) x H := by
  obtain ⟨ap,cn,root,dis⟩ := hp
  simp only [Int.cast_mul]
  refine ⟨mul_pos hm ap, mul_neg_of_pos_of_neg hm cn, ?_, ?_⟩
  · linear_combination (m:ℝ)*root
  · nlinarith only [mul_le_mul_of_nonneg_left dis (sq_nonneg m),
      pow_le_pow_left₀ (mul_nonneg hm.le b) le 2]

lemma Quad.go {P : ℤ × ℤ × ℤ} {x y : ℝ} {H m : ℤ} (hp : (fun (T : ℤ × ℤ × ℤ) (u : ℝ) (D : ℤ) =>
      0 < T.1 ∧ T.2.2 < 0 ∧ (T.1:ℝ)*u^2+T.2.1*u+T.2.2 = 0 ∧
      T.2.1^2-4*T.1*T.2.2 ≤ D^2) P x H)
    (hm : 0 < m) (div : m ∣ P.2.2) (yp : 0 < y)
    (st : x = (m:ℝ)+m/y) :
    (fun (T : ℤ × ℤ × ℤ) (u : ℝ) (D : ℤ) =>
      0 < T.1 ∧ T.2.2 < 0 ∧ (T.1:ℝ)*u^2+T.2.1*u+T.2.2 = 0 ∧
      T.2.1^2-4*T.1*T.2.2 ≤ D^2) (-(m*P.1+P.2.1+P.2.2/m), -(2*m*P.1+P.2.1), -m*P.1) y H ∧
    m ∣ -m*P.1 := by
  obtain ⟨ap,cn,root,dis⟩ := hp
  have ex : m*(P.2.2/m)=P.2.2 := Int.mul_ediv_cancel' div
  have em : 0 < (m:ℝ) := by exact_mod_cast hm
  have ex' : (m:ℝ)*↑(P.2.2/m)=P.2.2 := by exact_mod_cast ex
  have z : (P.1:ℝ)*m^2+P.2.1*m+P.2.2 < 0 := by
    have mx : (m:ℝ)<x := by rw [st];exact lt_add_of_pos_right _ (div_pos em yp)
    have px := em.trans mx
    have ac : (P.1:ℝ)*x+P.2.1>0 := by
      apply pos_of_mul_pos_left _ px.le
      nlinarith only [root,show (P.2.2:ℝ)<0 by exact_mod_cast cn]
    nlinarith only [root, mul_pos (sub_pos.mpr mx)
      (add_pos ac (mul_pos (show (0:ℝ)<P.1 by exact_mod_cast ap) em))]
  simp only [Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  refine ⟨⟨?_,mul_neg_of_neg_of_pos (neg_neg_of_pos hm) ap, ?_,?_⟩,
    by rw [neg_mul]; exact dvd_neg.mpr (dvd_mul_right m P.1)⟩
  · have iz : P.1*m^2+P.2.1*m+P.2.2 < 0 := by exact_mod_cast z
    apply pos_of_mul_pos_right _ hm.le
    nlinarith only [ex,iz]
  · apply mul_left_cancel₀ em.ne'
    rw [st] at root
    field_simp at root
    linear_combination -root - y^2 * ex'
  · nlinarith only [dis,congrArg (fun u : ℤ => 4*P.1*u) ex]

end ZTime

namespace ZTime

lemma Quad.size {P : ℤ × ℤ × ℤ} {H m q : ℤ} {x : ℝ}
    (hp : (fun (T : ℤ × ℤ × ℤ) (u : ℝ) (D : ℤ) =>
      0 < T.1 ∧ T.2.2 < 0 ∧ (T.1:ℝ)*u^2+T.2.1*u+T.2.2 = 0 ∧
      T.2.1^2-4*T.1*T.2.2 ≤ D^2) P x H) (ph : 0 ≤ H) (pm : 0 < m) (mq : m ≤ q)
    (lx : 1 ≤ x) (ux : x ≤ 2*(q:ℝ)) :
    |P.2.1+m*P.1| ≤ 3*q*H ∧ |P.2.2+m*P.1| ≤ 3*q*H := by
  obtain ⟨ap,cn,root,dis⟩ := hp
  have bp : |P.2.1| ≤ H := by
    rw [abs_le]
    have le : P.2.1^2 ≤ H^2 := by nlinarith [mul_neg_of_pos_of_neg ap cn]
    constructor <;> nlinarith
  have a : (0:ℝ)<P.1 := by exact_mod_cast ap
  have d : (P.2.1:ℝ)^2-4*P.1*P.2.2 ≤ (H:ℝ)^2 := by exact_mod_cast dis
  have p : (0:ℝ)≤H := by exact_mod_cast ph
  have b : -(H:ℝ) ≤ P.2.1 := by exact_mod_cast (abs_le.mp bp).1
  have e : (2*(P.1:ℝ)*x+P.2.1)^2 ≤ (H:ℝ)^2 := by
    linear_combination d + 4*(P.1:ℝ)*root
  have s : 2*(P.1:ℝ)*x+P.2.1 ≤ H := by nlinarith only [p,e]
  have al : P.1 ≤ H := by
    exact_mod_cast (show (P.1:ℝ) ≤ H by nlinarith only [a,lx,s,b])
  have cl : -(2*q*H) ≤ P.2.2 := by
    have ca : (P.1:ℝ)*x+P.2.1 ≤ H := by nlinarith only [a,lx,s]
    have l : -(2*(q:ℝ)*H) ≤ P.2.2 := by
      nlinarith only [root,mul_le_mul ca ux (show 0 ≤ x by linarith) p]
    exact_mod_cast l
  have ml := mul_le_mul mq al ap.le (pm.le.trans mq)
  have qh : H ≤ q*H := by nlinarith
  have mp := mul_pos pm ap
  rw [abs_le] at bp
  constructor <;> rw [abs_le] <;> constructor <;> linarith

end ZTime

namespace ZTime

lemma Quad.finish {P : ℤ × ℤ × ℤ} {x : ℝ} {H m : ℤ} (hp : (fun (T : ℤ × ℤ × ℤ) (u : ℝ) (D : ℤ) =>
      0 < T.1 ∧ T.2.2 < 0 ∧ (T.1:ℝ)*u^2+T.2.1*u+T.2.2 = 0 ∧
      T.2.1^2-4*T.1*T.2.2 ≤ D^2) P x H)
    (p : 0 < m) (b : (m:ℝ)+1 ≤ x) :
    P.2.1+m*P.1 ≠ 0 ∨ P.2.2+m*P.1 ≠ 0 := by
  by_contra! hz
  have e : (P.2.1:ℝ)+m*P.1 = 0 := by exact_mod_cast hz.1
  have f : (P.2.2:ℝ)+m*P.1 = 0 := by exact_mod_cast hz.2
  have u : (0:ℝ) < m := by exact_mod_cast p
  have a : (0:ℝ)<P.1 := by exact_mod_cast hp.1
  have h : (P.1:ℝ)*(x^2-m*x-m)=0 := by
    linear_combination hp.2.2.1 - x*e - f
  have c := (mul_eq_zero.mp h).resolve_left a.ne'
  nlinarith

lemma Quad.change (P : ℤ × ℤ × ℤ) (m : ℤ) (d : m ∣ P.2.2) :
    -(2*m*P.1+P.2.1)+m*(-(m*P.1+P.2.1+P.2.2/m)) = -((m+1)*(P.2.1+m*P.1)+(P.2.2+m*P.1)) ∧
    -m*P.1+m*(-(m*P.1+P.2.1+P.2.2/m)) = -(m*(P.2.1+m*P.1)+(P.2.2+m*P.1)) := by
  constructor <;> linear_combination -(Int.mul_ediv_cancel' d)

end ZTime


namespace ZBack

variable {w : ℕ → ℤ} {X : ℝ} {n q : ℕ}

/-- Each value lies strictly between its digit and the next integer. -/
private lemma bounds {x : ℕ → ℝ} (last : x n = X)
    (step : ∀ i<n, x i = (w i : ℝ) + (w i : ℝ) / x (i+1))
    (pos : ∀ i<n, 0<w i) (mono : Monotone w)
    (lt : w (n-1)<(q:ℤ)) (lx : (q:ℝ)<X) {i : ℕ} (hi : i<n) :
    (w i : ℝ) < x i ∧ x i < (w i : ℝ)+1 := by
  have hn : 0<n := by omega
  replace hi : i≤n-1 := by omega
  induction hi using Nat.decreasingInduction with
  | self =>
    have hp : (0:ℝ)<w (n-1) := by exact_mod_cast pos _ (by omega)
    have hw : (w (n-1) : ℝ)<X := lt_trans (by exact_mod_cast lt) lx
    rw [step (n-1) (by omega),show n-1+1=n by omega,last]
    exact ⟨lt_add_of_pos_right _ (div_pos hp (hp.trans hw)),
      add_lt_add_right ((div_lt_one (hp.trans hw)).mpr hw) _⟩
  | of_succ i hi ih =>
    have hp : (0:ℝ)<w i := by exact_mod_cast pos i (by omega)
    have hw : (w i : ℝ)<x (i+1) :=
      lt_of_le_of_lt (by exact_mod_cast mono (Nat.le_succ i)) ih.1
    rw [step i (by omega)]
    exact ⟨lt_add_of_pos_right _ (div_pos hp (hp.trans hw)),
      add_lt_add_right ((div_lt_one (hp.trans hw)).mpr hw) _⟩

/-- One matrix update scales the old denominator by the next value,
which is strictly positive. -/
private lemma advance {A B C E a x y z : ℝ} (hy : 0 < y) (hx : x=a+a/y)
    (old : A*x+B = z*(C*x+E) ∧ 0 < C*x+E) :
    (A*a+B)*y+A*a = z*((C*a+E)*y+C*a) ∧ 0 < (C*a+E)*y+C*a := by
  have eq : x*y=a*y+a := by rw [hx,add_mul,div_mul_cancel₀ _ hy.ne']
  have row (u v : ℝ) : (u*a+v)*y+u*a = (u*x+v)*y := by
    linear_combination -u*eq
  rw [row,row,old.1,mul_assoc]
  exact ⟨rfl,mul_pos old.2 hy⟩

/-- The prefix equations identify the first value when the terminal
value is a fixed point for the digit q. -/
lemma orbit {L : ℕ} (pos : ∀ i<n, 0<w i) (mono : Monotone w)
    (lt : w (n-1)<(q:ℤ)) (lx : (q:ℝ)<X) (sq : X^2=(q:ℝ)*(X+1)) :
    let M := (fun (u : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
      (fun i P => (P.1*u i+P.2.1, P.1*u i, P.2.2.1*u i+P.2.2.2, P.2.2.1*u i))) w n
    (q:ℤ)*(L*M.2.2.1-M.1)=2*M.2.1 →
    2*M.1-M.2.1=(L:ℤ)*M.2.2.2 →
    ∃ x : ℕ → ℝ, x 0=(L:ℝ)*X/(X+2) ∧ x n=X ∧
      (∀ i<n, (w i:ℝ)<x i ∧ x i<(w i:ℝ)+1) ∧
      (∀ i<n, x i=(w i:ℝ)+(w i:ℝ)/x (i+1)) := by
  -- Read the word backwards from its terminal value X.
  let x (i : ℕ) := Nat.rec (motive := fun _ => ℝ) X
    (fun j y => (w (n-(j+1)) : ℝ) + (w (n-(j+1)) : ℝ) / y) (n-i)
  have last : x n = X := by simp [x]
  have step (i : ℕ) (hi : i<n) : x i = (w i : ℝ) + (w i : ℝ) / x (i+1) := by
    unfold x
    rw [show n-i=n-(i+1)+1 by omega]
    simp only [show n-(n-(i+1)+1)=i by omega]
  have between (i : ℕ) (hi : i<n) := bounds last step pos mono lt lx hi
  let P := Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))
  have xp : 0 < X := lt_of_le_of_lt (Nat.cast_nonneg q) lx
  have rp (i : ℕ) (hi : i≤n) : 0 < x i := by
    rcases hi.eq_or_lt with h|h
    · rw [h,last]; exact xp
    · exact lt_trans (by exact_mod_cast pos i h) (between i h).1
  have inv (i : ℕ) (hi : i≤n) :
      ((P i).1:ℝ)*x i+(P i).2.1 =
        x 0*(((P i).2.2.1:ℝ)*x i+(P i).2.2.2) ∧
      0 < ((P i).2.2.1:ℝ)*x i+(P i).2.2.2 := by
    induction i with
    | zero => simp [P]
    | succ i ih =>
      have pe : P (i+1) = ((P i).1*w i+(P i).2.1,(P i).1*w i,
          (P i).2.2.1*w i+(P i).2.2.2,(P i).2.2.1*w i) := rfl
      rw [pe]
      push_cast
      exact advance (rp (i+1) hi) (step i hi) (ih (by omega))
  change (q:ℤ)*(L*(P n).2.2.1-(P n).1)=2*(P n).2.1 →
    2*(P n).1-(P n).2.1=(L:ℤ)*(P n).2.2.2 → _
  intro h₁ h₂
  refine ⟨x, ?_, last, between, step⟩
  have a := congrArg (Int.cast : ℤ → ℝ) h₁
  have b := congrArg (Int.cast : ℤ → ℝ) h₂
  push_cast at a b
  obtain ⟨value,den⟩ := inv n le_rfl
  rw [last] at value den
  apply (eq_div_iff (show X+2 ≠ 0 by positivity)).mpr
  apply mul_right_cancel₀ den.ne'
  linear_combination -(X+2)*value +
    (((P n).1:ℝ)-L*(P n).2.2.1)*sq - (X+1)*a + X*b

end ZBack


namespace ZLocal
open ZTime

/-- When both coordinates have the same weak sign, each output has
the opposite weak sign. The first output dominates the input size. -/
lemma grow {m c d x y u v : ℤ} (hm : 2 ≤ m) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hu : u = -((m+1)*x+d*y)) (hv : v = -(c*x+y))
    (cone : (0≤x ∧ 0≤y) ∨ (x≤0 ∧ y≤0)) :
    ((0≤u ∧ 0≤v) ∨ (u≤0 ∧ v≤0)) ∧ |x|+|y| ≤ |u| ∧ m*|x| ≤ |u| := by
  rcases cone with ⟨hx,hy⟩|⟨hx,hy⟩
  · rw [abs_of_nonneg hx,abs_of_nonneg hy]
    have mx := mul_nonneg (by omega : 0 ≤ m) hx
    have cx := mul_nonneg (by omega : 0≤c) hx
    have dy := mul_le_mul_of_nonneg_right hd hy
    refine ⟨Or.inr ⟨by linarith,by linarith⟩,?_,?_⟩ <;> linarith [neg_le_abs u]
  · rw [abs_of_nonpos hx,abs_of_nonpos hy]
    have mx := mul_nonpos_of_nonneg_of_nonpos (by omega : 0 ≤ m) hx
    have cx := mul_nonpos_of_nonneg_of_nonpos (by omega : 0≤c) hx
    have dy := mul_le_mul_of_nonpos_right hd hy
    refine ⟨Or.inl ⟨by linarith,by linarith⟩,?_,?_⟩ <;> linarith [le_abs_self u]

/-- The first step handles a zero initial first coordinate. -/
lemma iterate {m c d : ℤ} {a b : ℕ → ℤ} {k : ℕ}
    (hm : 2 ≤ m) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (nz : a 0 ≠ 0 ∨ b 0 ≠ 0)
    (cone : (0≤a 0 ∧ 0≤b 0) ∨ (a 0≤0 ∧ b 0≤0))
    (rec : ∀ i≤k, a (i+1) = -((m+1)*a i+d*b i) ∧ b (i+1) = -(c*a i+b i)) :
    m^k ≤ |a (k+1)| := by
  have bound (j : ℕ) (hj : j≤k) :
      ((0≤a (j+1) ∧ 0≤b (j+1)) ∨ (a (j+1)≤0 ∧ b (j+1)≤0)) ∧
      m^j ≤ |a (j+1)| := by
    induction j with
    | zero =>
      obtain ⟨u,v⟩ := rec 0 hj
      obtain ⟨sc,size,_⟩ := grow hm hc hd u v cone
      refine ⟨sc,?_⟩
      rw [pow_zero]
      have hpos : 0 < |a 0|+|b 0| := by
        rcases nz with h|h
        · exact add_pos_of_pos_of_nonneg (abs_pos.mpr h) (abs_nonneg _)
        · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr h)
      omega
    | succ j ih =>
      obtain ⟨sc,lb⟩ := ih (by omega)
      obtain ⟨u,v⟩ := rec (j+1) hj
      obtain ⟨sc',_,large⟩ := grow hm hc hd u v sc
      rw [pow_succ']
      exact ⟨sc',(mul_le_mul_of_nonneg_left lb (by omega : 0 ≤ m)).trans large⟩
  exact (bound k le_rfl).2

/-- A nonzero orbit cannot stay in the box for a long time. At
the selected middle index, one sign pattern grows forward and the
other grows backward under the inverse recurrence. -/
lemma cap {m h : ℕ} (hm : 2 ≤ m) (E F : ℕ → ℤ)
    (nz : E 0 ≠ 0 ∨ F 0 ≠ 0)
    (step : ∀ i<h, E (i+1) = -(((m:ℤ)+1)*E i+F i) ∧ F (i+1) = -((m:ℤ)*E i+F i))
    (bd : ∀ i≤h, |E i| ≤ (m:ℤ)^(m+6) ∧ |F i| ≤ (m:ℤ)^(m+6)) :
    h ≤ 2*m+16 := by
  by_contra! long
  let k := m+7
  let t := k+1
  have ht : t+k+1 ≤ h := by unfold t k; omega
  have mi : 2 ≤ (m:ℤ) := by exact_mod_cast hm
  have strict : (m:ℤ)^(m+6) < (m:ℤ)^k := by
    exact pow_lt_pow_right₀ (by omega) (by unfold k; omega)
  have inv (i : ℕ) (hi : i<h) :
      F i = -(((m:ℤ)+1)*F (i+1)+m*(-E (i+1))) ∧
      -E i = -(1*F (i+1)+(-E (i+1))) := by
    obtain ⟨u,v⟩ := step i hi
    rw [u,v]
    constructor <;> ring
  have nonzero (i : ℕ) (hi : i≤h) : E i ≠ 0 ∨ F i ≠ 0 := by
    induction i with
    | zero => exact nz
    | succ i ih =>
      obtain ⟨u,v⟩ := inv i hi
      by_contra! zero
      rw [zero.1,zero.2] at u v
      simp only [mul_zero,neg_zero,add_zero] at u v
      have := ih (by omega)
      omega
  have nt := nonzero t (by omega)
  by_cases same : (0≤E t ∧ 0≤F t) ∨ (E t≤0 ∧ F t≤0)
  · have fg := iterate (a:=fun i => E (t+i)) (b:=fun i => F (t+i)) (k:=k)
      mi (show 1 ≤ (m:ℤ) by omega) (show (1:ℤ) ≤ 1 by decide) nt same
      (by
        intro i hi
        simpa only [←Nat.add_assoc,one_mul] using step (t+i) (by omega))
    rw [←Nat.add_assoc] at fg
    exact strict.not_ge (fg.trans (bd _ ht).1)
  · have bg := iterate (a:=fun i => F (t-i)) (b:=fun i => -E (t-i)) (k:=k)
      mi (show (1:ℤ) ≤ 1 by decide) (show 1 ≤ (m:ℤ) by omega)
      (by simp only [Nat.sub_zero]; omega) (by simp only [Nat.sub_zero]; omega)
      (by
        intro i hi
        have e := inv (t-(i+1)) (by omega)
        rw [show t-(i+1)+1=t-i by unfold t; omega] at e
        exact e)
    exact strict.not_ge (bg.trans (bd _ (by omega)).2)

/-- Over one run the discriminant bound grows by just one factor m. -/
lemma block {m q h : ℕ} (hm : 2 ≤ m) (mq : m < q) (large : q ≤ m^3)
    (x : ℕ → ℝ) (bx : ∀ i ≤ h, 1 ≤ x i ∧ x i ≤ 2*(q:ℝ))
    (last : (m:ℝ)+1 ≤ x h) (st : ∀ i<h, x i = (m:ℝ)+m/x (i+1))
    (P : ℤ × ℤ × ℤ) (good : (fun (T : ℤ × ℤ × ℤ) (u : ℝ) (D : ℤ) =>
      0 < T.1 ∧ T.2.2 < 0 ∧ (T.1:ℝ)*u^2+T.2.1*u+T.2.2 = 0 ∧
      T.2.1^2-4*T.1*T.2.2 ≤ D^2) P (x 0) ((m:ℤ)^m)) :
    h ≤ 2*m+16 ∧ ∃ Q : ℤ × ℤ × ℤ, (fun (T : ℤ × ℤ × ℤ) (u : ℝ) (D : ℤ) =>
      0 < T.1 ∧ T.2.2 < 0 ∧ (T.1:ℝ)*u^2+T.2.1*u+T.2.2 = 0 ∧
      T.2.1^2-4*T.1*T.2.2 ≤ D^2) Q (x h) ((m:ℤ)^(m+1)) := by
  have pm : (0:ℤ) < m := by omega
  have pq : (0:ℤ) < q := by omega
  let H : ℤ := (m:ℤ)^(m+1)
  let advance (T : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
    (-((m:ℤ)*T.1+T.2.1+T.2.2/m), -(2*(m:ℤ)*T.1+T.2.1), -(m:ℤ)*T.1)
  let Q (i : ℕ) := advance^[i] ((m:ℤ)*P.1,(m:ℤ)*P.2.1,(m:ℤ)*P.2.2)
  have step (i : ℕ) : Q (i+1) = advance (Q i) := Function.iterate_succ_apply' _ _ _
  have ok (i : ℕ) (hi : i ≤ h) : (fun (T : ℤ × ℤ × ℤ) (u : ℝ) (D : ℤ) =>
      0 < T.1 ∧ T.2.2 < 0 ∧ (T.1:ℝ)*u^2+T.2.1*u+T.2.2 = 0 ∧
      T.2.1^2-4*T.1*T.2.2 ≤ D^2) (Q i) (x i) H ∧ (m:ℤ) ∣ (Q i).2.2 := by
    induction i with
    | zero =>
      have a : (m:ℤ)*(m:ℤ)^m ≤ H := by
        unfold H
        rw [pow_succ']
      exact ⟨Quad.raise good pm (by positivity) a, dvd_mul_right (m:ℤ) P.2.2⟩
    | succ i ih =>
      rw [step]
      obtain ⟨g,d⟩ := ih (by omega)
      apply Quad.go g pm d (by linarith [(bx _ hi).1])
      simpa using st i hi

  let E (i : ℕ) := (Q i).2.1+(m:ℤ)*(Q i).1
  let F (i : ℕ) := (Q i).2.2+(m:ℤ)*(Q i).1
  have recu (i : ℕ) (hi : i<h) :
      E (i+1) = -(((m:ℤ)+1)*E i+F i) ∧ F (i+1) = -((m:ℤ)*E i+F i) := by
    unfold E F
    rw [step]
    exact Quad.change (Q i) m (ok i hi.le).2
  have nz : E 0 ≠ 0 ∨ F 0 ≠ 0 := by
    by_contra! bad
    have z (i : ℕ) (hi : i ≤ h) : E i = 0 ∧ F i = 0 := by
      induction i with
      | zero => exact bad
      | succ i ih =>
        obtain ⟨e,f⟩ := ih (by omega)
        simpa [e,f] using recu i hi
    obtain ⟨e,f⟩ := z h le_rfl
    have ne : E h ≠ 0 ∨ F h ≠ 0 :=
      Quad.finish (ok h le_rfl).1 pm (by simpa using last)
    exact ne.elim (· e) (· f)
  refine ⟨cap hm E F nz recu ?_, Q h, (ok h le_rfl).1⟩
  intro i hi
  have b := Quad.size (ok i hi).1 (by unfold H; positivity) pm (by exact_mod_cast mq.le)
    (bx i hi).1 (bx i hi).2
  have c : 3*(q:ℤ)*H ≤ (m:ℤ)^(m+6) := by
    have q3 : (q:ℤ) ≤ (m:ℤ)^3 := by exact_mod_cast large
    have m2 : 3 ≤ (m:ℤ)^2 := by nlinarith [show 2 ≤ (m:ℤ) by omega]
    calc
      _ ≤ (m:ℤ)^2*(m:ℤ)^3*H := by unfold H;gcongr
      _ = _ := by unfold H; rw [←pow_add,←pow_add,show 2+3+(m+1)=m+6 by omega]
  exact ⟨b.1.trans c,b.2.trans c⟩

/-- Charge each digit m at most 2m+16 terms. The potential
(q−m)(q+m+15) drops by exactly 2m+16 on the rise m to m+1. -/

lemma total {q n : ℕ} (w : ℕ → ℕ) (x : ℕ → ℝ)
    (mono : Monotone w) (wq : w n = q)
    (small : ∀ i<n, w i < q) (two : 2 ≤ w 0) (large : q ≤ (w 0)^3)
    (bx : ∀ i ≤ n, 1 ≤ x i ∧ x i ≤ 2*(q:ℝ))
    (low : ∀ i ≤ n, (w i:ℝ) ≤ x i)
    (st : ∀ i<n, x i = (w i:ℝ)+w i/x (i+1))
    (i : ℕ) (hi : i ≤ n) (P : ℤ × ℤ × ℤ) (good : (fun (T : ℤ × ℤ × ℤ) (u : ℝ) (D : ℤ) =>
      0 < T.1 ∧ T.2.2 < 0 ∧ (T.1:ℝ)*u^2+T.2.1*u+T.2.2 = 0 ∧
      T.2.1^2-4*T.1*T.2.2 ≤ D^2) P (x i) ((w i:ℤ)^(w i))) :
    n-i ≤ (q-w i)*(q+w i+15) := by
  classical
  by_cases hn : i = n
  · simp [hn]
  have lt := small i (by omega)
  have ex : ∃ j : ℕ, i < j ∧ j ≤ n ∧ w i < w j :=
    ⟨n,by omega,le_rfl,by omega⟩
  let j := Nat.find ex
  obtain ⟨ij,jn,jw⟩ : i < j ∧ j ≤ n ∧ w i < w j := Nat.find_spec ex
  have flat (a : ℕ) (ha : a < j-i) : w (i+a) = w i := by
    apply le_antisymm _ (mono (by omega))
    by_contra! h
    have ia : i < i+a := by
      by_contra! e
      exact (mono e).not_gt h
    exact Nat.find_min ex (show i+a < j by omega) ⟨ia,by omega,h⟩
  have t := two.trans (mono (Nat.zero_le i))
  have l := large.trans (Nat.pow_le_pow_left (mono (Nat.zero_le i)) 3)
  have e : i+(j-i) = j := by omega
  have last : (w i:ℝ)+1 ≤ x (i+(j-i)) := by
    rw [e]
    exact le_trans (by exact_mod_cast (show w i+1 ≤ w j by omega)) (low j jn)
  have step (a : ℕ) (ha : a < j-i) :
      x (i+a) = (w i:ℝ)+w i/x (i+(a+1)) := by
    simpa only [flat a ha, Nat.add_assoc] using st (i+a) (by omega)

  obtain ⟨bound,Q,ok⟩ := block t lt l (fun a => x (i+a))
    (fun a ha => bx _ (by omega)) last step P good
  rw [e] at ok
  have b : (fun (T : ℤ × ℤ × ℤ) (u : ℝ) (D : ℤ) =>
      0 < T.1 ∧ T.2.2 < 0 ∧ (T.1:ℝ)*u^2+T.2.1*u+T.2.2 = 0 ∧
      T.2.1^2-4*T.1*T.2.2 ≤ D^2) Q (x j) ((w j:ℤ)^(w j)) := by
    refine ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.trans ?_⟩
    have pow : (w i:ℤ)^(w i+1) ≤ (w j:ℤ)^(w j) := by
      exact_mod_cast (Nat.pow_le_pow_left jw.le (w i+1)).trans
        (Nat.pow_le_pow_right (by omega) (show w i+1≤w j from jw))
    exact pow_le_pow_left₀ (by positivity) pow _
  have ih := total w x mono wq small two large bx low st j jn Q b
  have jl : w j ≤ q := (mono jn).trans_eq wq
  calc
    _ = (n-j)+(j-i) := by omega
    _ ≤ (q-w j)*(q+w j+15)+(2*w i+16) := Nat.add_le_add ih bound
    _ ≤ (q-w j)*(q+w j+15)+(w j-w i)*(w j+w i+15) := by
      apply Nat.add_le_add_left
      exact (show 2*w i+16 ≤ w j+w i+15 by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
    _ = _ := by
      obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le jw.le
      obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le jl
      rw [show q-w j=v by omega,show w j-w i=u by omega,
        show q-w i=u+v by omega,hv,hu]
      ring
termination_by n-i

end ZLocal


namespace ZLarge

lemma scales {L B q : ℕ} (hl : 6 ≤ L) (hb : 3 ≤ B) (bl : 5*B < 4*L)
    (lg : L < B^2) (sc : B*(q+4)=4*L^2) :
    ∃ u v t : ℕ, 0<u ∧ 0<v ∧ 0<t ∧ Nat.Coprime u v ∧ 2*L=u*v*t ∧
      B=u^2*t ∧ q+4=v^2*t ∧ 5*u<2*v ∧ v<2*u^3*t := by
  let g := Nat.gcd B (2*L)
  let u := B/g
  let v := 2*L/g
  have hg : 0<g := Nat.gcd_pos_of_pos_left _ (by omega : 0<B)
  have gu : g*u=B := Nat.mul_div_cancel' (Nat.gcd_dvd_left B (2*L))
  have gv : g*v=2*L := Nat.mul_div_cancel' (Nat.gcd_dvd_right B (2*L))
  have hu : 0<u := Nat.pos_of_mul_pos_left (gu.symm ▸ (by omega : 0<B) : 0<g*u)
  have hv : 0<v := Nat.pos_of_mul_pos_left (gv.symm ▸ (by omega : 0<2*L) : 0<g*v)
  have cp : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hg
  have eq : u*(q+4)=g*v^2 := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [←mul_assoc,gu,sc,←mul_assoc,←pow_two,←mul_pow,gv]
    ring
  obtain ⟨t,gt⟩ := (cp.pow_right 2).dvd_of_dvd_mul_right
    (show u ∣ g*v^2 from ⟨q+4,eq.symm⟩)
  have ht : 0<t := Nat.pos_of_mul_pos_left (gt ▸ hg : 0<u*t)
  have eL : 2*L=u*v*t := by rw [←gv,gt]; ring
  have eB : B=u^2*t := by rw [←gu,gt]; ring
  refine ⟨u,v,t,hu,hv,ht,cp,eL,eB,?_,?_,?_⟩
  · apply Nat.eq_of_mul_eq_mul_left hu
    rw [eq,gt]
    ring
  · apply Nat.lt_of_mul_lt_mul_left (a := g)
    linarith only [gu,gv,bl]
  · apply Nat.lt_of_mul_lt_mul_left (a := u*t)
    rw [eB] at lg
    linarith only [eL,lg]

end ZLarge


namespace ZLarge

lemma remainder {u v L q t d w : ℕ} (up : 0<u) (tp : 0<t) (hl : 6 ≤ L)
    (b3 : 3 ≤ u^2*t) (b4 : u^2*t ≠ 4) (lv : 2*L=u*v*t) (qv : q+4=v^2*t)
    (bl : 5*u<2*v) (eq : (L-1)*v=(v-u)*w+d) (du : d<v-u)
    (strong : 5*(v-u)*w < 2*q*d+2*u*(w+1)) : 3*u < 4*d ∧ (4*u ≤ v → u < d) := by
  have link : 2*L*v=(q+4)*u := by rw [qv,lv]; ring
  have split : L*v = (v-u)*w+d+v := by
    rw [←eq]
    nlinarith [congrArg (fun x : ℕ => x*v) (show L-1+1=L by omega)]
  have wu : 3*u*w ≤ 2*((v-u)*w) := by
    simpa only [mul_assoc] using Nat.mul_le_mul_right w (show 3*u ≤ 2*(v-u) by omega)
  have lb : 3*u < 4*d := by
    by_contra! small
    have qd := Nat.mul_le_mul_left q small
    linarith only [link,split,wu,strong,qd,small,up,Nat.mul_le_mul_right v hl]
  refine ⟨lb,?_⟩
  intro hu
  by_contra! small
  have wu' : 3*u*w ≤ (v-u)*w :=
    Nat.mul_le_mul_right w (show 3*u ≤ v-u by omega)
  have upper : L < 13 := by
    by_contra! bad
    have qd := Nat.mul_le_mul_left q small
    linarith only [link,split,wu',strong,qd,small,up,Nat.mul_le_mul_right v bad]
  have hvt : 4*u*u ≤ 2*L := by
    rw [lv]
    nlinarith [Nat.mul_le_mul_left u hu,Nat.mul_le_mul_left (u*v) tp]
  have u2 : u ≤ 2 := by
    by_contra! bad
    nlinarith
  have u1 : u=1 := by
    by_contra bad
    have ueq : u=2 := by omega
    subst u
    have h := Nat.mul_le_mul_right t (show 8≤v by omega)
    norm_num at b4
    have ht : 2≤t := by omega
    linarith only [lv,upper,h,ht]
  subst u
  have d1 : d=1 := by omega
  subst d
  norm_num at b3 lv strong
  have v8 : v ≤ 8 := by nlinarith
  interval_cases v <;> norm_num at eq qv lv strong <;> omega

end ZLarge

namespace ZLarge

lemma ratio {X q L u v : ℝ} (pos : 0<X) (sq : X^2=q*(X+1))
    (link : 2*L*v=(q+4)*u) :
    (L-L*X/(X+2))*v = u + u/(X+1) := by
  field_simp
  linear_combination (X+1)*link - u*sq

lemma first_step {L X u v y : ℝ} (ypos : 0<y)
    (ini : L*X/(X+2)=(L-1)+(L-1)/y)
    (rat : (L-L*X/(X+2))*v = u+u/(X+1)) :
    (L-1)*v = (v-u)*y-u/(X+1)*y := by
  have e : (L-L*X/(X+2))*y=y-(L-1) := by
    rw [ini]
    field_simp
    ring
  linear_combination v*e - y*rat

lemma sieve {u v w q y z X : ℝ}
    (up : 0<u) (bl : 5*u<2*v) (wp : 0<w) (qp : 0<q) (lx : q<X)
    (yp : 0<y) (zp : 0<z) (st : y=w+w/z)
    (yu : y<w+1) (cap : 5*z < 2*q) :
    5*(v-u)*w < 2*q*((v-u)*y-u/(X+1)*y-(v-u)*w)+2*u*(w+1) := by
  have split : 5*w < 2*q*(y-w) := by
    rw [st,add_sub_cancel_left]
    field_simp
    exact cap
  have tiny : q*(u/(X+1)*y) < u*(w+1) := by
    calc
      _ < u*y := by
        have xp := qp.trans lx
        field_simp
        nlinarith
      _ < _ := mul_lt_mul_of_pos_left yu up
  have vu : 0 < v-u := by linarith
  linear_combination (v-u)*split + 2*tiny

end ZLarge


namespace ZLarge

/-- The first digit after L-1 is the integer part of (L-1)v/(v-u).
The cap on the next digit bounds the remainder from below. -/
lemma first_residue {u v L q t n : ℕ} {w : ℕ → ℤ} {x : ℕ → ℝ} {X : ℝ}
    (hl : 6 ≤ L) (up : 0<u) (bl : 5*u<2*v) (lv : 2*L=u*v*t)
    (qv : q+4=v^2*t) (hq : 17 ≤ q) (lx : (q:ℝ)<X)
    (sq : X^2=(q:ℝ)*(X+1)) (hn : 5 ≤ n)
    (w0 : w 0=(L:ℤ)-1) (mono : Monotone w) (cap : 5*w 2 ≤ 2*(q:ℤ)-6)
    (init : x 0=(L:ℝ)*X/(X+2)) (bounds : ∀ i<n, (w i:ℝ)<x i ∧ x i<(w i:ℝ)+1)
    (st : ∀ i<n, x i=(w i:ℝ)+w i/x (i+1)) :
    ∃ a : ℕ, (L-1)*v=(v-u)*a+(L-1)*v%(v-u) ∧
      5*(v-u)*a < 2*q*((L-1)*v%(v-u))+2*u*(a+1) := by
  have U : (0:ℝ)<u := by exact_mod_cast up
  have V : 5*(u:ℝ)<2*v := by exact_mod_cast bl
  have Q : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have XP := Q.trans lx
  have E : 2*(L:ℝ)*v=(q+4:ℝ)*u := by
    exact_mod_cast (show 2*L*v=(q+4)*u by rw [lv,qv]; ring)
  have P (i : ℕ) : (0:ℝ)<w i := by
    have e := mono (Nat.zero_le i)
    exact_mod_cast (show 0<w i by omega)
  have Y := (P 1).trans (bounds 1 (by omega)).1
  have Z := (P 2).trans (bounds 2 (by omega)).1
  have ini := st 0 (by omega)
  rw [init,w0] at ini
  push_cast at ini
  have top : 5*x 2 < 2*(q:ℝ) := by
    have b : 5*(w 2:ℝ) ≤ 2*q-6 := by exact_mod_cast cap
    linarith [(bounds 2 (by omega)).2]
  have e := first_step Y ini (ratio XP sq E)
  have s := sieve U V (P 1) Q lx Y Z (st 1 (by omega)) (bounds 1 (by omega)).2 top
  rw [← e] at s

  have s0 : ((v:ℝ)-u)*(w 1:ℝ) < (L-1:ℝ)*v := by
    by_contra! bad
    have a : 5*((v:ℝ)-u)*(w 1:ℝ) > 2*u*((w 1:ℝ)+1) := by
      have f : 1 ≤ (w 1:ℝ) := by
        have g := mono (show 0 ≤ 1 by decide)
        exact_mod_cast (show 1≤w 1 by omega)
      nlinarith only [mul_pos (show 0 < 2*(v:ℝ)-5*u by linarith) (P 1),
        mul_le_mul_of_nonneg_left f U.le,U]
    linarith [mul_nonpos_of_nonneg_of_nonpos Q.le (sub_nonpos.mpr bad)]
  have s1 : ((L:ℝ)-1)*v < ((v:ℝ)-u)*(w 1+1:ℝ) := by
    rw [e]
    have y := (bounds 1 (by omega)).2
    have a := mul_lt_mul_of_pos_left y (show 0 < (v:ℝ)-u by linarith)
    linarith [mul_pos (div_pos U (by positivity : 0<X+1)) Y]
  let a := (w 1).toNat
  have ca : (a:ℝ)=(w 1:ℝ) := by
    have e1 := mono (show 0≤1 by decide)
    exact_mod_cast (Int.toNat_of_nonneg (show 0≤w 1 by omega))
  have cl : ((L-1:ℕ):ℝ)=(L:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have cv : ((v-u:ℕ):ℝ)=(v:ℝ)-u := Nat.cast_sub (by omega)
  have h0 : (v-u)*a < (L-1)*v := by
    exact_mod_cast (show ((v-u:ℕ):ℝ)*a < ((L-1:ℕ):ℝ)*v by rw [ca,cl,cv];exact s0)
  have h1 : (L-1)*v < (v-u)*(a+1) := by
    exact_mod_cast (show ((L-1:ℕ):ℝ)*v < ((v-u:ℕ):ℝ)*(a+1:ℝ) by rw [ca,cl,cv];exact s1)
  let d := (L-1)*v-(v-u)*a
  have hd : d < v-u := by rw [mul_add,mul_one] at h1;unfold d;omega
  have hd' : (L-1)*v = (v-u)*a+d := by unfold d;omega
  have dd : (L-1)*v%(v-u) = d := by
    rw [hd',Nat.mul_add_mod,Nat.mod_eq_of_lt hd]
  have cd : (d:ℝ) = ((L:ℝ)-1)*v-((v:ℝ)-u)*(w 1:ℝ) := by
    unfold d
    rw [Nat.cast_sub h0.le,Nat.cast_mul,Nat.cast_mul,cl,cv,ca]
  refine ⟨a,by rw [dd];exact hd',?_⟩
  rw [dd]
  exact_mod_cast (show 5*((v-u:ℕ):ℝ)*a < 2*(q:ℝ)*d+2*(u:ℝ)*(a+1:ℝ) by
    rw [cv,ca,cd];exact s)

end ZLarge


namespace ZTime

lemma terminal {q L k B : ℕ} (hq : 17 ≤ q) (eq : k+B=L^2) (rel : B*q=4*k) :
    ∃ X : ℝ, (q:ℝ)<X ∧ X < (q:ℝ)+1 ∧ X^2=(q:ℝ)*(X+1) ∧ ((L:ℝ)*X/(X+2))^2=k := by
  have qp : (0:ℝ) < q := by exact_mod_cast (show 0<q by omega)
  let d : ℝ := Real.sqrt ((q:ℝ)^2+4*q)
  have ds : d^2 = (q:ℝ)^2+4*q := Real.sq_sqrt (by positivity)
  have dp : 0 ≤ d := Real.sqrt_nonneg _
  have dl : (q:ℝ) < d := by nlinarith
  have du : d < (q:ℝ)+2 := by nlinarith
  let X : ℝ := ((q:ℝ)+d)/2
  have lx : (q:ℝ) < X := by unfold X;linarith
  have ux : X < (q:ℝ)+1 := by unfold X;linarith
  have sq : X^2 = (q:ℝ)*(X+1) := by unfold X;nlinarith
  refine ⟨X,lx,ux,sq,?_⟩
  have sc : (L:ℝ)^2*q=(k:ℝ)*(q+4) := by
    exact_mod_cast (show L^2*q=k*(q+4) by rw [←eq,add_mul,rel];ring)
  rw [div_pow,mul_pow,div_eq_iff (by have : 0<X := qp.trans lx;positivity)]
  linear_combination ((L:ℝ)^2-k)*sq + (X+1)*sc

lemma data_bounds {k L B q : ℕ} (hl : 6 ≤ L) (hb : 3 ≤ B) (bl : 5*B < 4*L)
    (eq : k+B=L^2) (qb : B*q=4*k) :
    0<k ∧ 4*k ≤ q^2 ∧ q ≤ (L-1)^3 := by
  have h : B < L := by omega
  have kp : 0 < k := by nlinarith
  have ql : 2*L ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0<B)
    nlinarith
  have e : L = L-1+1 := by omega
  have a : 2*L ≤ (L-1)^2 := by nlinarith [show 5 ≤ L-1 by omega]
  have m : 2*L ≤ 3*(L-1) := by omega
  have u : 3*q ≤ 4*k := by nlinarith
  refine ⟨kp, by nlinarith, ?_⟩
  nlinarith only [eq,Nat.zero_le B,u,Nat.mul_le_mul a m]

end ZTime

namespace ZTime

lemma cutoff {k q n : ℕ} (x : ℕ → ℝ) (v : ℕ → ℤ)
    (hk : 0 < k) (hq : 17 ≤ q) (hn : 0 < n) (hs : 4*k ≤ q^2)
    (mono : Monotone v) (two : 3 ≤ v 0) (large : q ≤ (v 0).toNat^3)
    (lt : v (n-1) < (q:ℤ)) (sq0 : (x 0)^2 = k)
    (xn : (q:ℝ)<x n ∧ x n<(q:ℝ)+1)
    (bounds : ∀ i<n, (v i:ℝ)<x i ∧ x i<(v i:ℝ)+1)
    (st : ∀ i<n, x i=(v i:ℝ)+v i/x (i+1)) :
    n ≤ (q-(v 0).toNat)*(q+(v 0).toNat+15) := by
  let w (i : ℕ) := if i<n then (v i).toNat else q
  have low (i : ℕ) : 3 ≤ v i := two.trans (mono (Nat.zero_le i))
  have high (i : ℕ) (hi : i < n) := (mono (show i ≤ n-1 by omega)).trans_lt lt
  have sm (i : ℕ) (hi : i < n) : w i < q := by
    rw [show w i = (v i).toNat from if_pos hi]
    have := high i hi
    omega
  have inc : Monotone w := by
    intro i j ij
    by_cases hj : j<n
    · simp only [w,if_pos hj,if_pos (ij.trans_lt hj)]
      exact Int.toNat_le_toNat (mono ij)
    · rw [show w j=q from if_neg hj]
      by_cases hi : i<n
      · exact (sm i hi).le
      · exact le_of_eq (if_neg hi)
  have endw : w n=q := if_neg (by omega)
  have init : w 0=(v 0).toNat := if_pos hn
  have cast (i : ℕ) (hi : i<n) : (w i:ℝ)=(v i:ℝ) := by
    have e : (w i:ℤ)=v i := by
      rw [show w i=(v i).toNat from if_pos hi]
      exact Int.toNat_of_nonneg (by have := low i;omega)
    exact_mod_cast e
  have b (i : ℕ) (hi : i ≤ n) : (w i:ℝ)<x i ∧ x i<(w i:ℝ)+1 := by
    rcases hi.eq_or_lt with e|e
    · rw [e,endw];exact xn
    · rw [cast i e];exact bounds i e
  have t : 2 ≤ w 0 := by omega
  have l : q ≤ (w 0)^3 := by rwa [init]
  have bx (i : ℕ) (hi : i ≤ n) : 1 ≤ x i ∧ x i ≤ 2*(q:ℝ) := by
    have u : 2 ≤ (w i:ℝ) := by exact_mod_cast t.trans (inc (Nat.zero_le i))
    have vq : (w i:ℝ) ≤ q := by exact_mod_cast ((inc hi).trans_eq endw)
    constructor <;> linarith [(b i hi).1,(b i hi).2]
  have step (i : ℕ) (hi : i < n) : x i=(w i:ℝ)+w i/x (i+1) := by
    rw [cast i hi]; exact st i hi
  have m3 : 3 ≤ w 0 := by omega
  have q2 : (q:ℤ)^2 ≤ ((w 0:ℤ)^(w 0))^2 := by
    exact pow_le_pow_left₀ (by omega)
      (le_trans (by exact_mod_cast l) (pow_le_pow_right₀ (by omega) m3)) _
  have a : 4*(k:ℤ) ≤ ((w 0:ℤ)^(w 0))^2 := le_trans (by exact_mod_cast hs) q2
  have out := ZLocal.total w x inc endw sm t l bx (fun i hi => (b i hi).1.le) step 0
    (Nat.zero_le n) (1,0,-(k:ℤ)) (by
      refine ⟨by simp, by simpa using hk, ?_, ?_⟩
      · simp [sq0]
      · simpa using a)
  simpa only [Nat.sub_zero,init] using out

end ZTime




namespace ZTime

/-- A rational terminal value would give a smaller denominator:
if a X=b then (b−qa)X=qa, and 0<X−q<1. -/
lemma fixed_linear {X : ℝ} {q : ℕ} (lim : (q:ℝ)<X ∧ X<(q:ℝ)+1)
    (sq : X^2=(q:ℝ)*(X+1)) {a b : ℤ} (eq : (a:ℝ)*X=b) : a=0 := by
  have go (t : ℕ) : ∀ a b : ℤ, a.natAbs=t → (a:ℝ)*X=b → a=0 := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro u v hu ev
      by_contra un
      have un' : (u:ℝ) ≠ 0 := by exact_mod_cast un
      let c := v-(q:ℤ)*u
      have ec : (c:ℝ)=(u:ℝ)*(X-q) := by
        unfold c
        push_cast
        rw [←ev]
        ring
      have cn : (c:ℝ) ≠ 0 := by rw [ec]; exact mul_ne_zero un' (sub_pos.mpr lim.1).ne'
      have lt : c.natAbs < t := by
        rw [←hu,Int.natAbs_lt_iff_sq_lt]
        have e : (c:ℝ)^2 < (u:ℝ)^2 := by
          rw [ec,mul_pow]
          exact mul_lt_of_lt_one_right (sq_pos_of_ne_zero un')
            (by nlinarith [lim.1,lim.2])
        exact_mod_cast e
      have rel : (c:ℝ)*X = ((q*u:ℤ):ℝ) := by
        rw [ec]
        push_cast
        linear_combination (u:ℝ)*sq
      exact cn (by exact_mod_cast ih c.natAbs lt c (q*u) rfl rel)
  exact go a.natAbs a b rfl eq

lemma fixed_coeff {X : ℝ} {q : ℕ} {P : ℤ × ℤ × ℤ} {H : ℤ}
    (lim : (q:ℝ)<X ∧ X<(q:ℝ)+1) (sq : X^2=(q:ℝ)*(X+1))
    (good : (fun (T : ℤ × ℤ × ℤ) (u : ℝ) (D : ℤ) =>
      0 < T.1 ∧ T.2.2 < 0 ∧ (T.1:ℝ)*u^2+T.2.1*u+T.2.2 = 0 ∧
      T.2.1^2-4*T.1*T.2.2 ≤ D^2) P X H) : P.2.1+q*P.1=0 ∧ P.2.2+q*P.1=0 := by
  have rel : ((P.2.1+q*P.1:ℤ):ℝ)*X = ((-(P.2.2+q*P.1):ℤ):ℝ) := by
    push_cast
    linear_combination good.2.2.1 - (P.1:ℝ)*sq
  have a := fixed_linear lim sq rel
  rw [a, Int.cast_zero,zero_mul] at rel
  have b : -(P.2.2+q*P.1)=0 := by exact_mod_cast rel.symm
  exact ⟨a,neg_eq_zero.mp b⟩

/-- The integer test reads off the digit from the sign of the quadratic
on nonnegative integers. -/
lemma scan_digit {x : ℝ} {q : ℕ} {P : ℤ × ℤ × ℤ} {H m : ℤ} (hp : (fun (T : ℤ × ℤ × ℤ) (u : ℝ) (D : ℤ) =>
      0 < T.1 ∧ T.2.2 < 0 ∧ (T.1:ℝ)*u^2+T.2.1*u+T.2.2 = 0 ∧
      T.2.1^2-4*T.1*T.2.2 ≤ D^2) P x H)
    (pm : 0 < m) (le : m≤(q:ℤ)) (lim : (m:ℝ)<x ∧ x<(m:ℝ)+1) :
    (Nat.findGreatest (fun t : ℕ => P.1*(t:ℤ)^2+P.2.1*t+P.2.2 ≤ 0) q : ℤ) = m ∧
    ¬ P.1*((q:ℤ)+1)^2+P.2.1*((q:ℤ)+1)+P.2.2 ≤ 0 := by
  have mp : 0 < (m:ℝ) := by exact_mod_cast pm
  have xp := mp.trans lim.1
  have ap : 0 < (P.1:ℝ) := by exact_mod_cast hp.1
  have aux : 0 < (P.1:ℝ)*x+P.2.1 := by
    apply pos_of_mul_pos_left _ xp.le
    nlinarith only [hp.2.2.1,show (P.2.2:ℝ)<0 by exact_mod_cast hp.2.1]
  have sign (t : ℕ) : P.1*(t:ℤ)^2+P.2.1*t+P.2.2 ≤ 0 ↔ (t:ℝ)≤x := by
    have factor : 0 < (P.1:ℝ)*x+P.2.1+P.1*t :=
      add_pos_of_pos_of_nonneg aux (mul_nonneg ap.le (Nat.cast_nonneg t))
    have e : ((P.1*(t:ℤ)^2+P.2.1*t+P.2.2:ℤ):ℝ) =
        ((t:ℝ)-x)*((P.1:ℝ)*x+P.2.1+P.1*t) := by
      push_cast
      linear_combination hp.2.2.1
    rw [← Int.cast_nonpos (R:=ℝ), e]
    constructor
    · intro h
      exact le_of_not_gt (fun t => h.not_gt (mul_pos (sub_pos.mpr t) factor))
    · intro h
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) factor.le
  have eq : (m.toNat:ℝ)=(m:ℝ) := by exact_mod_cast Int.toNat_of_nonneg pm.le
  have dig : Nat.findGreatest (fun t : ℕ => P.1*(t:ℤ)^2+P.2.1*t+P.2.2 ≤ 0) q = m.toNat := by
    apply Nat.findGreatest_eq_iff.mpr
    refine ⟨by omega, fun _ => (sign _).mpr (by rw [eq];exact lim.1.le),?_⟩
    intro t ht _
    have b : (m.toNat:ℝ)+1 ≤ (t:ℝ) := by exact_mod_cast ht
    exact fun h => (lt_of_lt_of_le (by rw [eq];exact lim.2) b).not_ge ((sign t).mp h)
  constructor
  · rw [dig,Int.toNat_of_nonneg pm.le]
  · intro overshoot
    have hi := (sign (q+1)).mp (by push_cast; exact overshoot)
    push_cast at hi
    have mq : (m:ℝ) ≤ q := by exact_mod_cast le
    linarith only [lim.2,mq,hi]

lemma scan_step {x y : ℝ} {q : ℕ} {P : ℤ × ℤ × ℤ} {m : ℤ}
    (hp : ∃ h : ℤ, 0≤h ∧ (fun (T : ℤ × ℤ × ℤ) (u : ℝ) (D : ℤ) =>
      0 < T.1 ∧ T.2.2 < 0 ∧ (T.1:ℝ)*u^2+T.2.1*u+T.2.2 = 0 ∧
      T.2.1^2-4*T.1*T.2.2 ≤ D^2) P x h)
    (pm : 0 < m) (le : m≤(q:ℤ)) (lim : (m:ℝ)<x ∧ x<(m:ℝ)+1)
    (yp : 0<y) (st : x=(m:ℝ)+m/y) :
    let t := Nat.findGreatest (fun t : ℕ => P.1*(t:ℤ)^2+P.2.1*t+P.2.2 ≤ 0) q
    let Q := if P.1*((q:ℤ)+1)^2+P.2.1*((q:ℤ)+1)+P.2.2 ≤ 0 then P else (-((t:ℤ)*((t:ℤ)*P.1)+(t:ℤ)*P.2.1+((t:ℤ)*P.2.2)/(t:ℤ)),
                    -(2*(t:ℤ)*((t:ℤ)*P.1)+(t:ℤ)*P.2.1),-(t:ℤ)*((t:ℤ)*P.1))
    ∃ h : ℤ, 0≤h ∧ (fun (T : ℤ × ℤ × ℤ) (u : ℝ) (D : ℤ) =>
      0 < T.1 ∧ T.2.2 < 0 ∧ (T.1:ℝ)*u^2+T.2.1*u+T.2.2 = 0 ∧
      T.2.1^2-4*T.1*T.2.2 ≤ D^2) Q y h := by
  obtain ⟨h,hn,good⟩ := hp
  obtain ⟨he,safe⟩ := scan_digit good pm le lim
  dsimp only
  rw [if_neg safe,he]
  have raised := Quad.raise good pm hn le_rfl
  exact ⟨m*h,mul_nonneg pm.le hn,(Quad.go raised pm (show m ∣ (m*P.2.2) from dvd_mul_right _ _) yp st).1⟩

/-- A bounded orbit can be tested in integer arithmetic. After the first
hit the real value is fixed, so the test remains exact at any later N.
A digit above q freezes the polynomial instead of applying a clipped digit. -/
lemma reaches {k q n N : ℕ} (x : ℕ→ℝ) (w : ℕ→ℤ) (hk : 0<k) (hq : 0<q)
    (digits : ∀ i<n, 0<w i ∧ w i<(q:ℤ))
    (bounds : ∀ i<n, (w i:ℝ)<x i ∧ x i<(w i:ℝ)+1)
    (st : ∀ i<n, x i = (w i:ℝ)+w i/x (i+1))
    (sq0 : (x 0)^2=(k:ℝ)) (xn : (q:ℝ)<x n ∧ x n<(q:ℝ)+1)
    (sqn : (x n)^2=(q:ℝ)*(x n+1)) (le : n≤N) :
    let P := Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ) ⟨1,0,-(k:ℤ)⟩
      (fun _ P => let m := Nat.findGreatest (fun t : ℕ => P.1*(t:ℤ)^2+P.2.1*t+P.2.2 ≤ 0) q
                  if P.1*((q:ℤ)+1)^2+P.2.1*((q:ℤ)+1)+P.2.2 ≤ 0 then P else (-((m:ℤ)*((m:ℤ)*P.1)+(m:ℤ)*P.2.1+((m:ℤ)*P.2.2)/(m:ℤ)),
                    -(2*(m:ℤ)*((m:ℤ)*P.1)+(m:ℤ)*P.2.1),-(m:ℤ)*((m:ℤ)*P.1))) N
    P.2.1+q*P.1=0 ∧ P.2.2+q*P.1=0 := by
  let P := Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ) ⟨1,0,-(k:ℤ)⟩
      (fun _ P => let m := Nat.findGreatest (fun t : ℕ => P.1*(t:ℤ)^2+P.2.1*t+P.2.2 ≤ 0) q
                  if P.1*((q:ℤ)+1)^2+P.2.1*((q:ℤ)+1)+P.2.2 ≤ 0 then P else (-((m:ℤ)*((m:ℤ)*P.1)+(m:ℤ)*P.2.1+((m:ℤ)*P.2.2)/(m:ℤ)),
                    -(2*(m:ℤ)*((m:ℤ)*P.1)+(m:ℤ)*P.2.1),-(m:ℤ)*((m:ℤ)*P.1)))
  have xp : 0<x n := lt_trans (by exact_mod_cast hq) xn.1
  have pos (i : ℕ) (hi : i≤n) : 0<x i := by
    rcases hi.eq_or_lt with h|h
    · exact h.symm ▸ xp
    · exact lt_trans (by exact_mod_cast (digits i h).1) (bounds i h).1
  have run (i : ℕ) (hi : i≤n) : ∃ h : ℤ, 0≤h ∧ (fun (T : ℤ × ℤ × ℤ) (u : ℝ) (D : ℤ) =>
      0 < T.1 ∧ T.2.2 < 0 ∧ (T.1:ℝ)*u^2+T.2.1*u+T.2.2 = 0 ∧
      T.2.1^2-4*T.1*T.2.2 ≤ D^2) (P i) (x i) h := by
    induction i with
    | zero =>
      have h : 0 < (k:ℤ) := by exact_mod_cast hk
      refine ⟨4*(k:ℤ),by omega,?_⟩
      rw [show P 0 = (1,0,-(k:ℤ)) from rfl]
      dsimp only
      refine ⟨by simp,by omega,?_,?_⟩
      · push_cast
        rw [sq0]
        ring
      · nlinarith
    | succ i ih =>
      exact scan_step (q:=q) (ih (by omega)) (digits i hi).1 (digits i hi).2.le
        (bounds i hi) (pos _ hi) (st i hi)
  have fix : x n=(q:ℝ)+q/x n := by
    field_simp
    linear_combination sqn
  have done : ∃ h : ℤ, 0≤h ∧ (fun (T : ℤ × ℤ × ℤ) (u : ℝ) (D : ℤ) =>
      0 < T.1 ∧ T.2.2 < 0 ∧ (T.1:ℝ)*u^2+T.2.1*u+T.2.2 = 0 ∧
      T.2.1^2-4*T.1*T.2.2 ≤ D^2) (P N) (x n) h := by
    induction N,le using Nat.le_induction with
    | base => exact run n le_rfl
    | succ i hi ih =>
      exact scan_step (q:=q) (m:=(q:ℤ)) ih (by exact_mod_cast hq) le_rfl
        (by simpa using xn) xp (by simpa using fix)
  obtain ⟨_,_,good⟩ := done
  exact fixed_coeff xn sqn good

end ZTime

namespace OMA.R_oeis_a233592_R3_H1_R1_H2_R1

open ZTime ZLarge

/-- The case 5u/2 < v < 4u. -/
def H1 : Prop :=
  ∀ (u v t : ℕ), 0 < u → 0 < v → 0 < t → Nat.Coprime u v →
    5*u < 2*v → v < 2*u^3*t → v < 4*u →
    let L := u*v*t/2
    let B := u^2*t
    let k := L^2-B
    let q := v^2*t-4
    let a := (L-1)*v/(v-u)
    let d := (L-1)*v%(v-u)
    2*L=u*v*t → 6 ≤ L → 3 ≤ B → B ≠ 4 → 17 ≤ q →
    3*u < 4*d → 5*(v-u)*a < 2*q*d+2*u*(a+1) →
    let N := (q-(L-1))*(q+(L-1)+15)
    let P := Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ) ⟨1,0,-(k:ℤ)⟩
      (fun _ P => let m := Nat.findGreatest (fun t : ℕ => P.1*(t:ℤ)^2+P.2.1*t+P.2.2 ≤ 0) q
                  if P.1*((q:ℤ)+1)^2+P.2.1*((q:ℤ)+1)+P.2.2 ≤ 0 then P else (-((m:ℤ)*((m:ℤ)*P.1)+(m:ℤ)*P.2.1+((m:ℤ)*P.2.2)/(m:ℤ)),
                    -(2*(m:ℤ)*((m:ℤ)*P.1)+(m:ℤ)*P.2.1),-(m:ℤ)*((m:ℤ)*P.1))) N
    ¬ (P.2.1+q*P.1=0 ∧ P.2.2+q*P.1=0)

/-- The case 4u ≤ v, with stronger remainder bound. -/
def H2 : Prop :=
  ∀ (u v t : ℕ), 0 < u → 0 < v → 0 < t → Nat.Coprime u v →
    5*u < 2*v → v < 2*u^3*t → 4*u ≤ v →
    let L := u*v*t/2
    let B := u^2*t
    let k := L^2-B
    let q := v^2*t-4
    let a := (L-1)*v/(v-u)
    let d := (L-1)*v%(v-u)
    2*L=u*v*t → 6 ≤ L → 3 ≤ B → B ≠ 4 → 17 ≤ q →
    u < d → 5*(v-u)*a < 2*q*d+2*u*(a+1) →
    let N := (q-(L-1))*(q+(L-1)+15)
    let P := Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ) ⟨1,0,-(k:ℤ)⟩
      (fun _ P => let m := Nat.findGreatest (fun t : ℕ => P.1*(t:ℤ)^2+P.2.1*t+P.2.2 ≤ 0) q
                  if P.1*((q:ℤ)+1)^2+P.2.1*((q:ℤ)+1)+P.2.2 ≤ 0 then P else (-((m:ℤ)*((m:ℤ)*P.1)+(m:ℤ)*P.2.1+((m:ℤ)*P.2.2)/(m:ℤ)),
                    -(2*(m:ℤ)*((m:ℤ)*P.1)+(m:ℤ)*P.2.1),-(m:ℤ)*((m:ℤ)*P.1))) N
    ¬ (P.2.1+q*P.1=0 ∧ P.2.2+q*P.1=0)

theorem main : H1 → H2 → OMA.R_oeis_a233592_R3_H1_R1.H2 := by
  intro low high L B k q n w hl hb b4 bl lg eq qb hq _nd _interval hn w0 mono lt _w1 _w2 upper
    M lin1 lin2 _div1 _div2 _div3 _div4
  obtain ⟨kp,sc,big⟩ := data_bounds hl hb bl eq qb
  obtain ⟨X,lx,ux,sq,first⟩ := terminal hq eq qb
  have pos (i : ℕ) (_ : i<n) : 0<w i := by
    have h := mono (Nat.zero_le i)
    omega
  obtain ⟨x,init,last,bounds,st⟩ := ZBack.orbit (L:=L) pos mono lt lx sq lin1 lin2
  have sq0 : (x 0)^2 = (k:ℝ) := by rw [init];exact first
  have xn : (q:ℝ)<x n ∧ x n<(q:ℝ)+1 := by rw [last];exact ⟨lx,ux⟩
  have sqn : (x n)^2=(q:ℝ)*(x n+1) := by rw [last];exact sq
  have d0 : (w 0).toNat = L-1 := by omega
  have cap := cutoff x w kp hq (by omega) sc mono (by omega)
    (by rw [d0];exact big) lt sq0 xn bounds st
  rw [d0] at cap
  have digs (i : ℕ) (hi : i<n) : 0<w i ∧ w i<(q:ℤ) :=
    ⟨pos i hi,(mono (show i ≤ n-1 by omega)).trans_lt lt⟩
  have hit := reaches x w kp (by omega : 0<q) digs bounds st sq0 xn sqn cap
  have rel : B*(q+4)=4*L^2 := by rw [mul_add,qb,←eq];ring
  obtain ⟨u,v,t,up,vp,tp,cop,lv,bb,qv,vu,ub⟩ := scales hl hb bl lg rel
  obtain ⟨a,de,ineq⟩ := first_residue hl up vu lv qv hq lx sq hn w0 mono upper
    init bounds st
  have small := Nat.mod_lt ((L-1)*v) (show 0<v-u by omega)
  obtain ⟨s1,s2⟩ := remainder up tp hl (by rwa [←bb]) (by rwa [←bb]) lv qv vu de small ineq
  have av : (L-1)*v/(v-u) = a := by
    have md := Nat.mod_add_div ((L-1)*v) (v-u)
    apply Nat.eq_of_mul_eq_mul_left (show 0<v-u by omega)
    omega
  have l : u*v*t/2=L := by omega
  have e : L^2-B = k := by omega
  have f : v^2*t-4 = q := by omega
  rcases lt_or_ge v (4*u) with lo|hi
  · have h := low u v t up vp tp cop vu ub lo
    dsimp only at h
    rw [l,←bb,e,f,av] at h
    exact h lv hl hb b4 hq s1 ineq hit
  · have h := high u v t up vp tp cop vu ub hi
    dsimp only at h
    rw [l,←bb,e,f,av] at h
    exact h lv hl hb b4 hq (s2 hi) ineq hit

end OMA.R_oeis_a233592_R3_H1_R1_H2_R1

