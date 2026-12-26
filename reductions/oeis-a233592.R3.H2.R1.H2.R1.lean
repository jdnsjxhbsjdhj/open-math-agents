import OMAReductions.R_oeis_a233592_R3_H2_R1
import Mathlib

/-!
# A233592, split denominator and odd preperiod

Reduction oeis-a233592.R3.H2.R1.H2.R1. Credit: @MonMothma1ABY.
Source: Stanislav Sykora, https://oeis.org/A233592. Statement by Sudharsan
Rajendiran. This continues my #365130 and #363048 with earlier work by
@SNHazelMak (#334496), @Mapika (#124488), and @lania980 (#188811).
The bounded scan and pair removal adapt my #367760, #367787 and #367876.
Only the merged parent and Mathlib are imported.

Retain a digit exactly when its multiplicity is odd. Since consecutive
equal pairs contribute a scalar to the prefix matrix, the product V
of these retained digits gives the negative determinant after division.
This time the reduced norm equation is D y² − x² = L, with cjL = 2V.

Multiplication by the conjugate of (q+2+c√D)/2 preserves the norm.
The two quotients by 2 are integral on the initial pair by the split
identities, and remain integral under iteration by the quadratic
relation. Choose a representative minimizing |x|. Comparing it to
its image gives 4x² ≤ qL, so 2qjy² ≤ cV. This leaves a finite square
test for each candidate from the scan.

If just one digit occurs to odd multiplicity, V < q. In that case
2jy² < c and x is within one of floor(qy/c), reducing the test to
three offsets per positive y. Both uniform exclusions remain open.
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


namespace SPBack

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
lemma orbit {L W : ℕ} (wp : 0 < W) (pos : ∀ i<n, 0<w i) (mono : Monotone w)
    (lt : w (n-1)<(q:ℤ)) (lx : (q:ℝ)<X) (sq : X^2=(q:ℝ)*(X+1)) :
    let M := (fun (u : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
      (fun i P => (P.1*u i+P.2.1, P.1*u i, P.2.2.1*u i+P.2.2.2, P.2.2.1*u i))) w n
    (q:ℤ)*(L*M.2.2.1-W*M.1)=2*W*M.2.1 →
    W*(2*M.1-M.2.1)=(L:ℤ)*M.2.2.2 →
    ∃ x : ℕ → ℝ, x 0=(L:ℝ)*X/(W*(X+2)) ∧ x n=X ∧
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
  change (q:ℤ)*(L*(P n).2.2.1-W*(P n).1)=2*W*(P n).2.1 →
    W*(2*(P n).1-(P n).2.1)=(L:ℤ)*(P n).2.2.2 → _
  intro h₁ h₂
  refine ⟨x, ?_, last, between, step⟩
  have a := congrArg (Int.cast : ℤ → ℝ) h₁
  have b := congrArg (Int.cast : ℤ → ℝ) h₂
  push_cast at a b
  obtain ⟨value,den⟩ := inv n le_rfl
  rw [last] at value den
  apply (eq_div_iff (show (W:ℝ)*(X+2) ≠ 0 by positivity)).mpr
  apply mul_right_cancel₀ den.ne'
  linear_combination -(W:ℝ)*(X+2)*value +
    ((W:ℝ)*((P n).1:ℝ)-L*(P n).2.2.1)*sq - (X+1)*a + X*b

end SPBack



namespace SPLocal
open ZTime

/-- When both coordinates have the same weak sign, each output has
the opposite weak sign. The first output dominates the input size. -/
lemma grow {m c d x y u v : ℤ} (hm : 1 ≤ m) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hu : u = -((m+1)*x+d*y)) (hv : v = -(c*x+y))
    (cone : (0≤x ∧ 0≤y) ∨ (x≤0 ∧ y≤0)) :
    ((0≤u ∧ 0≤v) ∨ (u≤0 ∧ v≤0)) ∧ |x|+|y| ≤ |u| ∧ (m+1)*|x| ≤ |u| := by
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
    (hm : 1 ≤ m) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (nz : a 0 ≠ 0 ∨ b 0 ≠ 0)
    (cone : (0≤a 0 ∧ 0≤b 0) ∨ (a 0≤0 ∧ b 0≤0))
    (rec : ∀ i≤k, a (i+1) = -((m+1)*a i+d*b i) ∧ b (i+1) = -(c*a i+b i)) :
    (m+1)^k ≤ |a (k+1)| := by
  have bound (j : ℕ) (hj : j≤k) :
      ((0≤a (j+1) ∧ 0≤b (j+1)) ∨ (a (j+1)≤0 ∧ b (j+1)≤0)) ∧
      (m+1)^j ≤ |a (j+1)| := by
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
      exact ⟨sc',(mul_le_mul_of_nonneg_left lb (by omega : 0 ≤ m+1)).trans large⟩
  exact (bound k le_rfl).2

/-- A nonzero orbit cannot stay in the box for a long time. At
the selected middle index, one sign pattern grows forward and the
other grows backward under the inverse recurrence. -/
lemma cap {m h : ℕ} (hm : 1 ≤ m) (E F : ℕ → ℤ)
    (nz : E 0 ≠ 0 ∨ F 0 ≠ 0)
    (step : ∀ i<h, E (i+1) = -(((m:ℤ)+1)*E i+F i) ∧ F (i+1) = -((m:ℤ)*E i+F i))
    (bd : ∀ i≤h, |E i| ≤ ((m:ℤ)+1)^(m+4) ∧ |F i| ≤ ((m:ℤ)+1)^(m+4)) :
    h ≤ 2*m+11 := by
  by_contra! long
  let k := m+5
  let t := k+1
  have ht : t+k+1 ≤ h := by unfold t k; omega
  have mi : 1 ≤ (m:ℤ) := by exact_mod_cast hm
  have strict : ((m:ℤ)+1)^(m+4) < ((m:ℤ)+1)^k := by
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

/-- Over one run the discriminant bound grows by just at most a factor m+1. -/
lemma block {m h : ℕ} (hm : 1 ≤ m)
    (x : ℕ → ℝ) (bx : ∀ i ≤ h, 1 ≤ x i) (digits : ∀ i<h, x i < (m:ℝ)+1)
    (last : (m:ℝ)+1 ≤ x h) (st : ∀ i<h, x i = (m:ℝ)+m/x (i+1))
    (P : ℤ × ℤ × ℤ) (good : (fun (T : ℤ × ℤ × ℤ) (u : ℝ) (D : ℤ) =>
      0 < T.1 ∧ T.2.2 < 0 ∧ (T.1:ℝ)*u^2+T.2.1*u+T.2.2 = 0 ∧
      T.2.1^2-4*T.1*T.2.2 ≤ D^2) P (x 0) (((m:ℤ)+1)^(m+1))) :
    h ≤ 2*m+12 ∧ ∃ Q : ℤ × ℤ × ℤ, (fun (T : ℤ × ℤ × ℤ) (u : ℝ) (D : ℤ) =>
      0 < T.1 ∧ T.2.2 < 0 ∧ (T.1:ℝ)*u^2+T.2.1*u+T.2.2 = 0 ∧
      T.2.1^2-4*T.1*T.2.2 ≤ D^2) Q (x h) (((m:ℤ)+1)^(m+2)) := by
  have pm : (0:ℤ) < m := by omega
  let H : ℤ := ((m:ℤ)+1)^(m+2)
  let advance (T : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
    (-((m:ℤ)*T.1+T.2.1+T.2.2/m), -(2*(m:ℤ)*T.1+T.2.1), -(m:ℤ)*T.1)
  let Q (i : ℕ) := advance^[i] ((m:ℤ)*P.1,(m:ℤ)*P.2.1,(m:ℤ)*P.2.2)
  have step (i : ℕ) : Q (i+1) = advance (Q i) := Function.iterate_succ_apply' _ _ _
  have ok (i : ℕ) (hi : i ≤ h) : (fun (T : ℤ × ℤ × ℤ) (u : ℝ) (D : ℤ) =>
      0 < T.1 ∧ T.2.2 < 0 ∧ (T.1:ℝ)*u^2+T.2.1*u+T.2.2 = 0 ∧
      T.2.1^2-4*T.1*T.2.2 ≤ D^2) (Q i) (x i) H ∧ (m:ℤ) ∣ (Q i).2.2 := by
    induction i with
    | zero =>
      have a : (m:ℤ)*((m:ℤ)+1)^(m+1) ≤ H := by
        unfold H
        rw [show m+2 = (m+1)+1 by omega, pow_succ' ((m:ℤ)+1) (m+1)]
        gcongr; omega
      exact ⟨Quad.raise good pm (by positivity) a, dvd_mul_right (m:ℤ) P.2.2⟩
    | succ i ih =>
      rw [step]
      obtain ⟨g,d⟩ := ih (by omega)
      apply Quad.go g pm d (by linarith [bx _ hi])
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
  refine ⟨?_, Q h, (ok h le_rfl).1⟩
  by_cases zero : h = 0
  · omega
  suffices h-1 ≤ 2*m+11 by omega
  refine cap hm E F nz (fun i hi => recu i (by omega)) ?_
  intro i hi
  have il : i < h := by omega
  have xu : x i ≤ 2*((m:ℤ):ℝ) := by
    push_cast
    linarith [digits i il,show (1:ℝ) ≤ m by exact_mod_cast hm]
  have b := Quad.size (ok i il.le).1 (by unfold H; positivity) pm le_rfl (bx i il.le) xu
  have c : 3*(m:ℤ)*H ≤ ((m:ℤ)+1)^(m+4) := by
    have m2 : 3*(m:ℤ) ≤ ((m:ℤ)+1)^2 := by nlinarith [show 1 ≤ (m:ℤ) by omega]
    calc
      _ ≤ ((m:ℤ)+1)^2*H := mul_le_mul_of_nonneg_right m2 (by unfold H; positivity)
      _ = _ := by unfold H; rw [←pow_add,show 2+(m+2)=m+4 by omega]
  exact ⟨b.1.trans c,b.2.trans c⟩

/-- Charge each digit m at most 2m+12 terms. The potential
(q−m)(q+m+11) drops by exactly 2m+12 on the rise m to m+1. -/

lemma total {q n : ℕ} (w : ℕ → ℕ) (x : ℕ → ℝ)
    (mono : Monotone w) (wq : w n = q)
    (small : ∀ i<n, w i < q) (two : 1 ≤ w 0) (digits : ∀ i<n, x i < (w i:ℝ)+1)
    (bx : ∀ i ≤ n, 1 ≤ x i ∧ x i ≤ 2*(q:ℝ))
    (low : ∀ i ≤ n, (w i:ℝ) ≤ x i)
    (st : ∀ i<n, x i = (w i:ℝ)+w i/x (i+1))
    (i : ℕ) (hi : i ≤ n) (P : ℤ × ℤ × ℤ) (good : (fun (T : ℤ × ℤ × ℤ) (u : ℝ) (D : ℤ) =>
      0 < T.1 ∧ T.2.2 < 0 ∧ (T.1:ℝ)*u^2+T.2.1*u+T.2.2 = 0 ∧
      T.2.1^2-4*T.1*T.2.2 ≤ D^2) P (x i) (((w i:ℤ)+1)^(w i+1))) :
    n-i ≤ (q-w i)*(q+w i+11) := by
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
  have e : i+(j-i) = j := by omega
  have last : (w i:ℝ)+1 ≤ x (i+(j-i)) := by
    rw [e]
    exact le_trans (by exact_mod_cast (show w i+1 ≤ w j by omega)) (low j jn)
  have step (a : ℕ) (ha : a < j-i) :
      x (i+a) = (w i:ℝ)+w i/x (i+(a+1)) := by
    simpa only [flat a ha, Nat.add_assoc] using st (i+a) (by omega)

  obtain ⟨bound,Q,ok⟩ := block t (fun a => x (i+a))
    (fun a ha => (bx _ (by omega)).1) (by
      intro a ha
      simpa only [flat a ha] using digits (i+a) (by omega)) last step P good
  rw [e] at ok
  have b : (fun (T : ℤ × ℤ × ℤ) (u : ℝ) (D : ℤ) =>
      0 < T.1 ∧ T.2.2 < 0 ∧ (T.1:ℝ)*u^2+T.2.1*u+T.2.2 = 0 ∧
      T.2.1^2-4*T.1*T.2.2 ≤ D^2) Q (x j) (((w j:ℤ)+1)^(w j+1)) := by
    refine ⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.trans ?_⟩
    have pow : ((w i:ℤ)+1)^(w i+2) ≤ ((w j:ℤ)+1)^(w j+1) := by
      exact_mod_cast (Nat.pow_le_pow_left (Nat.add_le_add_right jw.le 1) (w i+2)).trans
        (Nat.pow_le_pow_right (by omega) (show w i+2≤w j+1 by omega))
    exact pow_le_pow_left₀ (by positivity) pow _
  have ih := total w x mono wq small two digits bx low st j jn Q b
  have jl : w j ≤ q := (mono jn).trans_eq wq
  calc
    _ = (n-j)+(j-i) := by omega
    _ ≤ (q-w j)*(q+w j+11)+(2*w i+12) := Nat.add_le_add ih bound
    _ ≤ (q-w j)*(q+w j+11)+(w j-w i)*(w j+w i+11) := by
      apply Nat.add_le_add_left
      exact (show 2*w i+12 ≤ w j+w i+11 by omega).trans (Nat.le_mul_of_pos_left _ (by omega))
    _ = _ := by
      obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le jw.le
      obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le jl
      rw [show q-w j=v by omega,show w j-w i=u by omega,
        show q-w i=u+v by omega,hv,hu]
      ring
termination_by n-i

end SPLocal

namespace SPScale
open SykoraSplit

/-- The two linear identities descend after division by any common
factor, so the norm identity also holds for the smaller determinant. -/
lemma primitive_norm {q c j C w t A B : ℕ} {P R Q S g V : ℤ}
    (jp : 0 < j) (wp : 1 < w) (tp : 1 < t) (cp : Nat.Coprime c j)
    (wt : Nat.Coprime w t) (at' : Nat.Coprime A t) (bw : Nat.Coprime B w)
    (qa : q=C*w^2*A) (qb : q+4=C*t^2*B) (ce : c=C*w*t)
    (e1 : (q:ℤ)*((↑(j*t*B : ℕ):ℤ)*Q-w*P)=2*w*R)
    (e2 : (w:ℤ)*(2*P-R)=(↑(j*t*B : ℕ):ℤ)*S)
    (gp : 0<g) (dp : g ∣ P) (dr : g ∣ R) (dq : g ∣ Q) (ds : g ∣ S)
    (det : P*S-R*Q=g^2*V) :
    ∃ b d : ℤ, 2*V = (c:ℤ)*j*(b^2-A*B*d^2) ∧
      2 ∣ ((q:ℤ)+2)*b-((A:ℤ)*B)*c*d ∧ 2 ∣ ((q:ℤ)+2)*d-c*b := by
  obtain ⟨p,rfl⟩ := dp
  obtain ⟨r,rfl⟩ := dr
  obtain ⟨s,rfl⟩ := ds
  obtain ⟨a,rfl⟩ := dq
  have i1 : (q:ℤ)*((↑(j*t*B : ℕ):ℤ)*a-w*p)=2*w*r := by
    apply mul_left_cancel₀ gp.ne'
    linear_combination e1
  have i2 : (w:ℤ)*(2*p-r)=(↑(j*t*B : ℕ):ℤ)*s := by
    apply mul_left_cancel₀ gp.ne'
    linear_combination e2
  have iv : p*s-r*a=V := by
    apply mul_left_cancel₀ (pow_ne_zero 2 gp.ne')
    linear_combination det
  obtain ⟨b,z,hp,hr,hs,e⟩ := integer_factors jp wp cp wt bw qa qb ce i1 i2
  obtain ⟨Y,hQ,hR,hP,hD⟩ := diagonalize tp wt at' qa qb hp hr hs e
  have h := (norms jp qa qb ce hp hs hQ hR hP hD).1
  have eb : 2*b=(w:ℤ)*A*Y+t*B*z := by
    apply mul_left_cancel₀ (show (j:ℤ)≠0 by omega)
    rw [hp] at hP
    linear_combination hP
  rw [hs] at hQ
  have qi : (q:ℤ)=C*w^2*A := by exact_mod_cast qa
  have qf : (q:ℤ)+4=C*t^2*B := by exact_mod_cast qb
  refine ⟨b,a,?_,⟨b-w*A*Y,?_⟩,⟨a-w*z,?_⟩⟩
  · rw [←iv,hD,ce]
    push_cast
    linear_combination -(j:ℤ)*w*t*h
  · rw [ce]
    push_cast
    apply mul_left_cancel₀ (show (2:ℤ)≠0 by decide)
    linear_combination (q:ℤ)*eb - (C:ℤ)*w*t*A*B*hQ + (w:ℤ)*A*Y*qf + (t:ℤ)*B*z*qi
  · rw [ce]
    push_cast
    apply mul_left_cancel₀ (show (2:ℤ)≠0 by decide)
    linear_combination (q:ℤ)*hQ - (C:ℤ)*w*t*eb + (t:ℤ)*Y*qi + (w:ℤ)*z*qf

end SPScale

namespace SPScale
open SykoraSplit

lemma recover {q C w t A B j : ℕ} {P R Q S p z Y : ℤ}
    (qa : q=C*w^2*A) (qb : q+4=C*t^2*B)
    (ep : P=(j:ℤ)*p) (er : R=(j:ℤ)*w*A*Y) (es : S=(w:ℤ)*z)
    (eq : 2*Q-S=(t:ℤ)*Y) (dp : 2*p=(w:ℤ)*A*Y+t*B*z) :
    (q:ℤ)*((↑(j*t*B : ℕ):ℤ)*Q-w*P)=2*w*R ∧
      (w:ℤ)*(2*P-R)=(↑(j*t*B : ℕ):ℤ)*S := by
  have sub : (C:ℤ)*t^2*B-C*w^2*A = 4 := by
    have h : (C:ℤ)*t^2*B=C*w^2*A+4 := by exact_mod_cast (qb.symm.trans (by rw [qa]))
    linarith
  rw [es] at eq
  rw [ep,er,es]
  push_cast
  have e : 2*(C:ℤ)*(t*B*Q-w*p) = 4*Y := by
    linear_combination C*t*B*eq - C*w*dp + Y*sub
  constructor
  · rw [qa]
    push_cast
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    linear_combination (j:ℤ)*w^2*A*e
  · linear_combination (j:ℤ)*w*dp

end SPScale



namespace SPPairs
open Finset

/-- A remaining occurrence was inserted at some earlier index. -/
lemma occurred (u : ℕ → ℤ) (S : ℕ → Finset ℤ) (empty : S 0 = ∅)
    (tog : ∀ i, S (i+1) = if u i ∈ S i then (S i).erase (u i) else insert (u i) (S i))
    (n : ℕ) (d : ℤ) (hd : d ∈ S n) : ∃ j < n, u j = d := by
  induction n with
  | zero => simp [empty] at hd
  | succ n ih =>
    by_cases h : d ∈ S n
    · obtain ⟨j, hj, he⟩ := ih h
      exact ⟨j, Nat.lt_succ_of_lt hj, he⟩
    rw [tog n] at hd
    split at hd
    · exact (h (mem_erase.mp hd).2).elim
    · exact ⟨n, Nat.lt_succ_self n, ((mem_insert.mp hd).resolve_right h).symm⟩

/-- Pair equal consecutive digits. Each removed pair contributes a common
factor to the matrix entries and its square to the product of all digits. -/
lemma compression (u : ℕ → ℤ) (mono : Monotone u) (pos : ∀ i, 0<u i)
    (S : ℕ → Finset ℤ) (empty : S 0 = ∅)
    (tog : ∀ i, S (i+1) = if u i ∈ S i then (S i).erase (u i) else insert (u i) (S i))
    (n : ℕ) :
    let M := (fun (v : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
      (fun i N => (N.1*v i+N.2.1, N.1*v i, N.2.2.1*v i+N.2.2.2, N.2.2.1*v i))) u n
    ∃ g : ℤ, 0 < g ∧ g ∣ M.1 ∧ g ∣ M.2.1 ∧ g ∣ M.2.2.1 ∧ g ∣ M.2.2.2 ∧
      (∏ i ∈ range n, u i) = g^2 * ∏ d ∈ S n, d ∧ (S n).card % 2 = n % 2 := by
  let M := Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i N => (N.1*u i+N.2.1, N.1*u i, N.2.2.1*u i+N.2.2.2, N.2.2.1*u i))
  have step (i : ℕ) : M (i+1) =
      ((M i).1*u i+(M i).2.1, (M i).1*u i,
       (M i).2.2.1*u i+(M i).2.2.2, (M i).2.2.1*u i) := rfl
  change ∃ g : ℤ, 0 < g ∧ g ∣ (M n).1 ∧ g ∣ (M n).2.1 ∧ g ∣ (M n).2.2.1 ∧
    g ∣ (M n).2.2.2 ∧ (∏ i ∈ range n, u i) = g^2 * ∏ d ∈ S n, d ∧
    (S n).card % 2 = n % 2
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => exact ⟨1, by simp [empty]⟩
    | succ i =>
      by_cases hit : u i ∈ S i
      · cases i with
        | zero => simp [empty] at hit
        | succ i =>
          obtain ⟨j, hj, ej⟩ := occurred u S empty tog (i+1) _ hit
          have eq : u (i+1) = u i :=
            le_antisymm (ej ▸ mono (Nat.le_of_lt_succ hj)) (mono (Nat.le_succ _))
          have fresh : u i ∉ S i := by
            intro h
            rw [eq, tog i, if_pos h] at hit
            exact notMem_erase _ _ hit
          have cancel : S (i+1+1) = S i := by
            rw [tog (i+1), if_pos hit, eq, tog i, if_neg fresh, erase_insert fresh]
          obtain ⟨g, hg, ha, hb, hc, hd, prod, par⟩ := ih i (by omega)
          have top := dvd_add (dvd_mul_of_dvd_left ha (u i)) hb
          have bot := dvd_add (dvd_mul_of_dvd_left hc (u i)) hd
          rw [step (i+1), step i, eq, cancel]
          refine ⟨g*u i, mul_pos hg (pos i),
            dvd_add (mul_dvd_mul top dvd_rfl) (mul_dvd_mul ha dvd_rfl),
            mul_dvd_mul top dvd_rfl,
            dvd_add (mul_dvd_mul bot dvd_rfl) (mul_dvd_mul hc dvd_rfl),
            mul_dvd_mul bot dvd_rfl, ?_, by omega⟩
          rw [prod_range_succ, prod_range_succ, eq, prod]
          ring
      · obtain ⟨g, hg, ha, hb, hc, hd, prod, par⟩ := ih i (by omega)
        have top := dvd_mul_of_dvd_left ha (u i)
        have bot := dvd_mul_of_dvd_left hc (u i)
        rw [step i, tog i, if_neg hit]
        refine ⟨g, hg, dvd_add top hb, top, dvd_add bot hd, bot, ?_, ?_⟩
        · rw [prod_range_succ, prod, prod_insert hit]
          ring
        · rw [card_insert_of_notMem hit]
          omega

end SPPairs

namespace ZTime

lemma terminal {q L k W : ℕ} (hq : 17 ≤ q) (wp : 0<W)
    (rel : L^2*q=W^2*k*(q+4)) :
    ∃ X : ℝ, (q:ℝ)<X ∧ X < (q:ℝ)+1 ∧ X^2=(q:ℝ)*(X+1) ∧ ((L:ℝ)*X/(W*(X+2)))^2=k := by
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
  have sc : (L:ℝ)^2*q=(W:ℝ)^2*k*(q+4) := by exact_mod_cast rel
  have xp := qp.trans lx
  rw [div_pow,mul_pow,div_eq_iff (by positivity)]
  linear_combination ((L:ℝ)^2-(W:ℝ)^2*k)*sq + (X+1)*sc

end ZTime

namespace ZTime

lemma cutoff {k q n : ℕ} (x : ℕ → ℝ) (v : ℕ → ℤ)
    (hk : 0 < k) (hq : 17 ≤ q) (hn : 0 < n) (hs : k < ((v 0).toNat+1)^2)
    (mono : Monotone v) (two : 1 ≤ v 0)
    (lt : v (n-1) < (q:ℤ)) (sq0 : (x 0)^2 = k)
    (xn : (q:ℝ)<x n ∧ x n<(q:ℝ)+1)
    (bounds : ∀ i<n, (v i:ℝ)<x i ∧ x i<(v i:ℝ)+1)
    (st : ∀ i<n, x i=(v i:ℝ)+v i/x (i+1)) :
    n ≤ (q-(v 0).toNat)*(q+(v 0).toNat+11) := by
  let w (i : ℕ) := if i<n then (v i).toNat else q
  have low (i : ℕ) : 1 ≤ v i := two.trans (mono (Nat.zero_le i))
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
  have t : 1 ≤ w 0 := by omega
  have bx (i : ℕ) (hi : i ≤ n) : 1 ≤ x i ∧ x i ≤ 2*(q:ℝ) := by
    have u : 1 ≤ (w i:ℝ) := by exact_mod_cast t.trans (inc (Nat.zero_le i))
    have vq : (w i:ℝ) ≤ q := by exact_mod_cast ((inc hi).trans_eq endw)
    constructor <;> linarith [(b i hi).1,(b i hi).2]
  have step (i : ℕ) (hi : i < n) : x i=(w i:ℝ)+w i/x (i+1) := by
    rw [cast i hi]; exact st i hi
  have a : 4*(k:ℤ) ≤ (((w 0:ℤ)+1)^(w 0+1))^2 := by
    have e : 2*((w 0:ℤ)+1) ≤ ((w 0:ℤ)+1)^(w 0+1) := by
      calc
        _ ≤ ((w 0:ℤ)+1)^2 := by nlinarith [show 1 ≤ (w 0:ℤ) by omega]
        _ ≤ _ := pow_le_pow_right₀ (by omega) (by omega)
    have s : (k:ℤ) < ((w 0:ℤ)+1)^2 := by rw [init];exact_mod_cast hs
    nlinarith only [s,pow_le_pow_left₀ (by positivity) e 2]
  have out := SPLocal.total w x inc endw sm t (fun i hi => (b i hi.le).2) bx (fun i hi => (b i hi).1.le) step 0
    (Nat.zero_le n) (1,0,-(k:ℤ)) (by
      refine ⟨by simp, by simpa using hk, ?_, ?_⟩
      · simp [sq0]
      · simpa using a)
  simpa only [Nat.sub_zero,init] using out

end ZTime


namespace SPScale

lemma factors {q c j m s C w t A B a : ℕ} (wp : 1<w) (tp : 1<t)
    (wt : Nat.Coprime w t) (at' : Nat.Coprime A t) (bw : Nat.Coprime B w)
    (qa : q=C*w^2*A) (qb : q+4=C*t^2*B) (ce : c=C*w*t)
    (ma : t*m+a=j*w*A) (ac : C*w*a+2*j=s) :
    q*(q+4)=c^2*(A*B) ∧ c*m+s=j*(q+2) ∧ ¬ c ∣ q ∧ ¬ c ∣ q+4 := by
  have cp : 0<C := by
    by_contra! h
    rw [show C=0 by omega] at qb
    simp at qb
  refine ⟨by rw [qb,qa,ce];ring,?_,?_,?_⟩
  · rw [ce,←ac,qa]
    linear_combination C*w*ma
  · rintro ⟨x,h⟩
    have e : w*A=t*x := by
      apply Nat.eq_of_mul_eq_mul_left (show 0<C*w from mul_pos cp (by omega))
      rw [qa,ce] at h
      linear_combination h
    have one := (wt.mul_left at').symm.eq_one_of_dvd (show t ∣ w*A from ⟨x,e⟩)
    omega
  · rintro ⟨x,h⟩
    have e : t*B=w*x := by
      apply Nat.eq_of_mul_eq_mul_left (show 0<C*t from mul_pos cp (by omega))
      rw [qb,ce] at h
      linear_combination h
    have one := (wt.symm.mul_left bw).symm.eq_one_of_dvd (show w ∣ t*B from ⟨x,e⟩)
    omega

end SPScale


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


lemma scan_step {x y : ℝ} {q : ℕ} {T : (ℤ × ℤ × ℤ) × Finset ℤ} {m : ℤ}
    (hp : ∃ h : ℤ, 0≤h ∧ (fun (T : ℤ × ℤ × ℤ) (u : ℝ) (D : ℤ) =>
      0 < T.1 ∧ T.2.2 < 0 ∧ (T.1:ℝ)*u^2+T.2.1*u+T.2.2 = 0 ∧
      T.2.1^2-4*T.1*T.2.2 ≤ D^2) T.1 x h)
    (pm : 0 < m) (le : m≤(q:ℤ)) (lim : (m:ℝ)<x ∧ x<(m:ℝ)+1)
    (yp : 0<y) (st : x=(m:ℝ)+m/y) :
    let U :=
      let P := T.1
      let m : ℤ := Nat.findGreatest (fun t : ℕ => P.1*(t:ℤ)^2+P.2.1*t+P.2.2 ≤ 0) q
      if P.1*((q:ℤ)+1)^2+P.2.1*((q:ℤ)+1)+P.2.2 ≤ 0 then T else
        ((-(m*(m*P.1)+m*P.2.1+(m*P.2.2)/m), -(2*m*(m*P.1)+m*P.2.1), -m*(m*P.1)),
         if m < (q:ℤ) then (if m ∈ T.2 then T.2.erase m else insert m T.2) else T.2)
    (∃ h : ℤ, 0≤h ∧ (fun (T : ℤ × ℤ × ℤ) (u : ℝ) (D : ℤ) =>
      0 < T.1 ∧ T.2.2 < 0 ∧ (T.1:ℝ)*u^2+T.2.1*u+T.2.2 = 0 ∧
      T.2.1^2-4*T.1*T.2.2 ≤ D^2) U.1 y h) ∧
    U.2 = (if m < (q:ℤ) then (if m ∈ T.2 then T.2.erase m else insert m T.2) else T.2) := by
  obtain ⟨h,hn,good⟩ := hp
  obtain ⟨he,safe⟩ := scan_digit good pm le lim
  dsimp only
  rw [if_neg safe,he]
  have raised := Quad.raise good pm hn le_rfl
  exact ⟨⟨m*h,mul_nonneg pm.le hn,
    (Quad.go raised pm (show m ∣ (m*T.1.2.2) from dvd_mul_right _ _) yp st).1⟩,rfl⟩

/-- Scan the bounded orbit by integer arithmetic, toggling membership for
digits below q. At the terminal point the digit stays q, so the recorded
set is constant. A digit above q freezes the entire state. -/
lemma reaches {k q n N : ℕ} (x : ℕ → ℝ) (w : ℕ → ℤ) (S : ℕ → Finset ℤ)
    (empty : S 0 = ∅)
    (tog : ∀ i, S (i+1) = if w i ∈ S i then (S i).erase (w i) else insert (w i) (S i))
    (hk : 0<k) (hq : 0<q)
    (digits : ∀ i<n, 0<w i ∧ w i<(q:ℤ))
    (bounds : ∀ i<n, (w i:ℝ)<x i ∧ x i<(w i:ℝ)+1)
    (st : ∀ i<n, x i = (w i:ℝ)+w i/x (i+1))
    (sq0 : (x 0)^2=(k:ℝ)) (xn : (q:ℝ)<x n ∧ x n<(q:ℝ)+1)
    (sqn : (x n)^2=(q:ℝ)*(x n+1)) (le : n≤N) :
    let T := Nat.rec (motive:=fun _ => (ℤ × ℤ × ℤ) × Finset ℤ) ((1,0,-(k:ℤ)),∅)
      (fun _ T =>
        let P := T.1
        let m : ℤ := Nat.findGreatest (fun t : ℕ => P.1*(t:ℤ)^2+P.2.1*t+P.2.2 ≤ 0) q
        if P.1*((q:ℤ)+1)^2+P.2.1*((q:ℤ)+1)+P.2.2 ≤ 0 then T else
          ((-(m*(m*P.1)+m*P.2.1+(m*P.2.2)/m), -(2*m*(m*P.1)+m*P.2.1), -m*(m*P.1)),
           if m < (q:ℤ) then (if m ∈ T.2 then T.2.erase m else insert m T.2) else T.2)) N
    T.1.2.1+q*T.1.1=0 ∧ T.1.2.2+q*T.1.1=0 ∧ T.2=S n := by
  let T := Nat.rec (motive:=fun _ => (ℤ × ℤ × ℤ) × Finset ℤ) ((1,0,-(k:ℤ)),∅)
    (fun _ T =>
      let P := T.1
      let m : ℤ := Nat.findGreatest (fun t : ℕ => P.1*(t:ℤ)^2+P.2.1*t+P.2.2 ≤ 0) q
      if P.1*((q:ℤ)+1)^2+P.2.1*((q:ℤ)+1)+P.2.2 ≤ 0 then T else
        ((-(m*(m*P.1)+m*P.2.1+(m*P.2.2)/m), -(2*m*(m*P.1)+m*P.2.1), -m*(m*P.1)),
         if m < (q:ℤ) then (if m ∈ T.2 then T.2.erase m else insert m T.2) else T.2))
  have xp : 0<x n := lt_trans (by exact_mod_cast hq) xn.1
  have pos (i : ℕ) (hi : i≤n) : 0<x i := by
    rcases hi.eq_or_lt with h|h
    · exact h.symm ▸ xp
    · exact lt_trans (by exact_mod_cast (digits i h).1) (bounds i h).1
  have run (i : ℕ) (hi : i≤n) :
      (∃ h : ℤ, 0≤h ∧ (fun (T : ℤ × ℤ × ℤ) (u : ℝ) (D : ℤ) =>
      0 < T.1 ∧ T.2.2 < 0 ∧ (T.1:ℝ)*u^2+T.2.1*u+T.2.2 = 0 ∧
      T.2.1^2-4*T.1*T.2.2 ≤ D^2) (T i).1 (x i) h) ∧ (T i).2=S i := by
    induction i with
    | zero =>
      have h : 0 < (k:ℤ) := by exact_mod_cast hk
      refine ⟨⟨4*(k:ℤ),by omega,?_⟩,empty.symm⟩
      rw [show (T 0).1 = (1,0,-(k:ℤ)) from rfl]
      dsimp only
      refine ⟨by simp,by omega,?_,?_⟩
      · push_cast
        rw [sq0]
        ring
      · nlinarith
    | succ i ih =>
      obtain ⟨ok,same⟩ := ih (by omega)
      obtain ⟨good,new⟩ := scan_step (q:=q) (T:=T i) ok (digits i hi).1 (digits i hi).2.le
        (bounds i hi) (pos _ hi) (st i hi)
      refine ⟨good,new.trans ?_⟩
      rw [if_pos (digits i hi).2,same,tog i]
  have fix : x n=(q:ℝ)+q/x n := by
    field_simp
    linear_combination sqn
  have done : (∃ h : ℤ, 0≤h ∧ (fun (T : ℤ × ℤ × ℤ) (u : ℝ) (D : ℤ) =>
      0 < T.1 ∧ T.2.2 < 0 ∧ (T.1:ℝ)*u^2+T.2.1*u+T.2.2 = 0 ∧
      T.2.1^2-4*T.1*T.2.2 ≤ D^2) (T N).1 (x n) h) ∧ (T N).2=S n := by
    induction N,le using Nat.le_induction with
    | base => exact run n le_rfl
    | succ i hi ih =>
      obtain ⟨good,new⟩ := scan_step (q:=q) (m:=(q:ℤ)) (T:=T i)
        ih.1 (by exact_mod_cast hq) le_rfl (by simpa using xn) xp (by simpa using fix)
      refine ⟨good,new.trans ?_⟩
      rw [if_neg (lt_irrefl _),ih.2]
  obtain ⟨⟨_,_,good⟩,same⟩ := done
  obtain ⟨a,b⟩ := fixed_coeff xn sqn good
  exact ⟨a,b,same⟩

end ZTime


namespace ONeg

lemma small {D a b L : ℤ} (dp : 0 < D) (ap : 2 < a) (bp : 0 < b)
    (un : a^2 - D*b^2 = 4) (lp : 0 < L)
    (ex : ∃ x y : ℤ, D*y^2-x^2 = L ∧ 2 ∣ a*x-D*b*y ∧ 2 ∣ a*y-b*x) :
    ∃ x y : ℤ, D*y^2-x^2 = L ∧ 0 ≤ x ∧ 0 < y ∧ 4*x^2 ≤ (a-2)*L := by
  classical
  have h : ∃ m : ℕ, ∃ x y : ℤ, D*y^2-x^2 = L ∧ 2 ∣ a*x-D*b*y ∧ 2 ∣ a*y-b*x ∧ x.natAbs = m := by
    obtain ⟨x,y,eq,hx,hy⟩ := ex
    exact ⟨_,x,y,eq,hx,hy,rfl⟩
  obtain ⟨x₀,y₀,eq,⟨c,hc⟩,⟨d,hd⟩,hu⟩ := Nat.find_spec h
  let x := |x₀|
  let y := |y₀|
  have norm : D*y^2-x^2 = L := by simpa only [x,y,sq_abs] using eq
  have xp : 0 ≤ x := abs_nonneg _
  have yp : 0 < y := by
    have h0 : y₀ ≠ 0 := by
      intro e
      rw [e] at eq
      nlinarith
    exact abs_pos.mpr h0
  refine ⟨x,y,norm,xp,yp,?_⟩
  -- Taking absolute values preserves both parity conditions.
  have flips (z : ℤ) : ∃ m : ℤ, |z| = z + 2*m := by
    rcases le_total 0 z with hz|hz
    · exact ⟨0, by rw [abs_of_nonneg hz]; ring⟩
    · exact ⟨-z, by rw [abs_of_nonpos hz]; ring⟩
  obtain ⟨m,hm⟩ := flips x₀
  obtain ⟨n,hn⟩ := flips y₀
  let u := c + a*m - D*b*n
  let v := d + a*n - b*m
  have ex1 : a*x-D*b*y = 2*u := by
    unfold x y u
    rw [hm,hn]
    linear_combination hc
  have ey1 : a*y-b*x = 2*v := by
    unfold x y v
    rw [hm,hn]
    linear_combination hd
  -- The transformed pair again satisfies the norm and parity constraints.
  have step : D*v^2-u^2 = L := by
    apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
    linear_combination (D*y^2-x^2)*un + 4*norm + (a*x-D*b*y+2*u)*ex1 - D*(a*y-b*x+2*v)*ey1
  have p1 : a*u-D*b*v = 2*(a*u-x) := by
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    linear_combination -x*un + a*ex1 + D*b*ey1
  have p2 : a*v-b*u = 2*(a*v-y) := by
    apply mul_left_cancel₀ (show (2:ℤ) ≠ 0 by decide)
    linear_combination -y*un + a*ey1 + b*ex1
  have bound : x ≤ |u| := by
    have hmin : Nat.find h ≤ u.natAbs := Nat.find_min' h ⟨u,v,step,⟨_,p1⟩,⟨_,p2⟩,rfl⟩
    rw [← hu] at hmin
    simpa only [x,Int.natCast_natAbs] using
      (show (x₀.natAbs : ℤ) ≤ (u.natAbs : ℤ) by exact_mod_cast hmin)
  have id : (D*b*y)^2 = (a^2-4)*(x^2+L) := by
    rw [show a^2-4 = D*b^2 by linarith only [un], ← norm]
    ring
  have lt : a*x-D*b*y < 2*x := by
    by_contra! bad
    have hle := pow_le_pow_left₀ (by positivity : 0 ≤ D*b*y)
      (show D*b*y ≤ (a-2)*x by linarith only [bad]) 2
    have pos : 0 < (a^2-4)*L := mul_pos (by nlinarith only [ap]) lp
    linarith only [hle,id,pos,mul_nonneg (show 0 ≤ a-2 by omega) (sq_nonneg x)]
  have le : (a+2)*x ≤ D*b*y := by
    rcases le_total 0 u with h0|h0
    · rw [abs_of_nonneg h0] at bound
      linarith only [ex1,bound,lt]
    · rw [abs_of_nonpos h0] at bound
      linarith only [ex1,bound]
  have pa : 0 < a := by omega
  have sq := pow_le_pow_left₀ (by positivity : 0 ≤ (a+2)*x) le 2
  apply le_of_mul_le_mul_left _ (show 0 < a+2 by omega)
  linarith only [sq,id]

end ONeg


namespace ONeg

/-- For a reduced representative of the negative norm, the height
is controlled by the norm and the splitting denominator. -/
lemma bound {q c j D V x y L : ℤ} (qp : 0<q) (cp : 0<c) (jp : 0<j) (yp : 0<y)
    (fac : q*(q+4)=c^2*D) (n : D*y^2-x^2=L) (eq : 2*V=c*j*L)
    (bound : 4*x^2 ≤ q*L) : 2*q*j*y^2 ≤ c*V := by
  apply le_of_mul_le_mul_left _ (show 0 < 2*(q+4) by omega)
  have a := mul_le_mul_of_nonneg_left bound (show 0 ≤ c^2*j by positivity)
  have b := mul_le_mul_of_nonneg_left fac.le (show 0 ≤ 4*j*y^2 by positivity)
  linear_combination a + b + 4*c^2*j*n - c*(q+4)*eq

lemma one {q c j d y : ℤ} (qp : 0<q) (cp : 0<c) (_jp : 0<j) (_yp : 0<y)
    (low : 2*q*j*y^2 ≤ c*d) (hi : d<q) : 2*j*y^2 < c := by
  apply lt_of_mul_lt_mul_left _ qp.le
  nlinarith only [low,mul_lt_mul_of_pos_left hi cp]

end ONeg

namespace ONeg

/-- For a singleton odd support, only three possible x values per y. -/
lemma near {q c j d D L x y : ℤ} (qp : 0<q) (cp : 0<c) (jp : 0<j)
    (xp : 0 ≤ x) (yp : 0<y) (lp : 0<L) (fac : q*(q+4)=c^2*D)
    (n : D*y^2-x^2=L) (eq : 2*d=c*j*L) (hi : d<q) (b : 2*j*y^2<c) :
    ∃ e ∈ Finset.Icc (-1:ℤ) 1, x=q*y/c+e := by
  have low : q*y < c*(x+2) := by
    have sl : c*L < 2*q := by nlinarith [mul_nonneg (mul_nonneg cp.le (show 0 ≤ j-1 by omega)) lp.le]
    have diff : (q*y)^2 - (c*x)^2 < 2*c*q := by
      have h : (q*y)^2 - (c*x)^2 = c*(c*L)-4*q*y^2 := by
        linear_combination y^2*fac + c^2*n
      rw [h]
      nlinarith [show 0 ≤ q*y^2 by positivity]
    by_contra! bad
    have aux : 2*c ≤ q*y-c*x := by linarith
    have aux' : q ≤ q*y+c*x := by nlinarith
    nlinarith [mul_le_mul aux aux' qp.le (by linarith : 0 ≤ q*y-c*x)]
  have up : c*x < (q+2)*y := by
    have h : ((q+2)*y)^2 - (c*x)^2 = c^2*L+4*y^2 := by
      linear_combination y^2*fac + c^2*n
    have h' : 0 < c^2*L+4*y^2 := by positivity
    nlinarith [show 0 < (q+2)*y by positivity]
  have bound : 2*y < c := by nlinarith [mul_nonneg (show 0 ≤ j-1 by omega) (sq_nonneg y)]
  have bot : q*y/c < x+2 := (Int.ediv_lt_iff_lt_mul cp).mpr (by linarith)
  have top : x-1 ≤ q*y/c := (Int.le_ediv_iff_mul_le cp).mpr (by linarith)
  exact ⟨x-q*y/c,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by omega⟩

end ONeg

namespace OMA.R_oeis_a233592_R3_H2_R1_H2_R1
open SPScale ZTime

/-- One digit has odd multiplicity. Test three offsets per candidate y. -/
def H1 : Prop :=
  ∀ q c j D m s : ℕ, 17 ≤ q → 0<j → Nat.Coprime c j →
    ¬ IsSquare D → q*(q+4)=c^2*D → ¬ c ∣ q → ¬ c ∣ q+4 →
    3*j<s → s<c → c*m+s=j*(q+2) → ¬ s ∣ c*m →
    (∀ i ∈ Finset.Icc 1 q,
      i*(s*(q+2)-2*j) ≤ c*m*(q+2) → i*(s*(q+2)-2*j) ≤ c*m*(q+1)) →
    let k := j^2*D
    0 < m → m^2<k → k<(m+1)^2 →
    let N := (q-m)*(q+m+11)
    let T := Nat.rec (motive:=fun _ => (ℤ × ℤ × ℤ) × Finset ℤ) ((1,0,-(k:ℤ)),∅)
      (fun _ T =>
        let P := T.1
        let m : ℤ := Nat.findGreatest (fun t : ℕ => P.1*(t:ℤ)^2+P.2.1*t+P.2.2 ≤ 0) q
        if P.1*((q:ℤ)+1)^2+P.2.1*((q:ℤ)+1)+P.2.2 ≤ 0 then T else
          ((-(m*(m*P.1)+m*P.2.1+(m*P.2.2)/m), -(2*m*(m*P.1)+m*P.2.1), -m*(m*P.1)),
           if m < (q:ℤ) then (if m ∈ T.2 then T.2.erase m else insert m T.2) else T.2)) N
    T.1.2.1+q*T.1.1=0 → T.1.2.2+q*T.1.1=0 →
    T.2.card=1 →
    ¬ ∃ y : ℤ, 0<y ∧ 2*j*y^2<c ∧ ∃ e ∈ Finset.Icc (-1:ℤ) 1,
        2*(∏ d ∈ T.2, d)=(c:ℤ)*j*(D*y^2-(q*y/c+e)^2)

/-- At least three digits have odd multiplicity. Test a finite range of squares. -/
def H2 : Prop :=
  ∀ q c j D m s : ℕ, 17 ≤ q → 0<j → Nat.Coprime c j →
    ¬ IsSquare D → q*(q+4)=c^2*D → ¬ c ∣ q → ¬ c ∣ q+4 →
    3*j<s → s<c → c*m+s=j*(q+2) → ¬ s ∣ c*m →
    (∀ i ∈ Finset.Icc 1 q,
      i*(s*(q+2)-2*j) ≤ c*m*(q+2) → i*(s*(q+2)-2*j) ≤ c*m*(q+1)) →
    let k := j^2*D
    0 < m → m^2<k → k<(m+1)^2 →
    let N := (q-m)*(q+m+11)
    let T := Nat.rec (motive:=fun _ => (ℤ × ℤ × ℤ) × Finset ℤ) ((1,0,-(k:ℤ)),∅)
      (fun _ T =>
        let P := T.1
        let m : ℤ := Nat.findGreatest (fun t : ℕ => P.1*(t:ℤ)^2+P.2.1*t+P.2.2 ≤ 0) q
        if P.1*((q:ℤ)+1)^2+P.2.1*((q:ℤ)+1)+P.2.2 ≤ 0 then T else
          ((-(m*(m*P.1)+m*P.2.1+(m*P.2.2)/m), -(2*m*(m*P.1)+m*P.2.1), -m*(m*P.1)),
           if m < (q:ℤ) then (if m ∈ T.2 then T.2.erase m else insert m T.2) else T.2)) N
    T.1.2.1+q*T.1.1=0 → T.1.2.2+q*T.1.1=0 →
    3 ≤ T.2.card → T.2.card%2=1 →
    let V := ∏ d ∈ T.2, d
    ¬ ((c:ℤ)*j ∣ 2*V ∧ ∃ y : ℤ, 0<y ∧ 2*q*j*y^2 ≤ c*V ∧
        IsSquare ((D:ℤ)*y^2 - 2*V/(c*j)))

lemma sequence (u : ℕ → ℤ) : ∃ S : ℕ → Finset ℤ, S 0 = ∅ ∧
    ∀ i : ℕ, S (i+1) = if u i ∈ S i then (S i).erase (u i) else insert (u i) (S i) := by
  exact ⟨Nat.rec (motive:=fun _ => Finset ℤ) ∅
    (fun i s => if u i ∈ s then s.erase (u i) else insert (u i) s),rfl,fun i => rfl⟩

theorem main : H1 → H2 → OMA.R_oeis_a233592_R3_H2_R1.H2 := by
  intro single many q c j m s C w t A B a d n u p z Y L k hq _d4 wp tp wt at' bw qa qb ce
    jp cp ns mp kl ku gap su ma _md ac _dc _ap _au _dp _du _copA _copD _ratio avoid
    test hn en u0 mono last _left _right M _pp _pz _py _pl ep er es eq dp _prod
    _norm _norm2 _start _end
  have pos (i : ℕ) : 0<u i := by
    have h := mono (Nat.zero_le i)
    omega
  have kp : 0<k := by omega
  have ab : 0 < A*B := by
    by_contra! bad
    have : k=0 := by dsimp [k];rw [show A*B=0 by omega,mul_zero]
    omega
  obtain ⟨fac,ms,nq,nq'⟩ := factors wp tp wt at' bw qa qb ce ma ac
  obtain ⟨e1,e2⟩ := recover qa qb ep er es eq dp
  have sc : (j*t*B)^2*q=w^2*k*(q+4) := by rw [qb,qa];dsimp [k];ring
  obtain ⟨X,lx,ux,sq,first⟩ := terminal hq (by omega : 0<w) sc
  obtain ⟨x,init,xe,bounds,st⟩ := SPBack.orbit (L:=j*t*B) (by omega : 0<w)
    (fun i _ => pos i) mono last lx sq e1 e2
  have sq0 : (x 0)^2 = (k:ℝ) := by rw [init];exact first
  have xn : (q:ℝ)<x n ∧ x n<(q:ℝ)+1 := by rw [xe];exact ⟨lx,ux⟩
  have sqn : (x n)^2=(q:ℝ)*(x n+1) := by rw [xe];exact sq
  have d0 : (u 0).toNat = m := by omega
  have cap := cutoff x u kp hq (by omega) (by rw [d0];exact ku) mono (by omega)
    last sq0 xn bounds st
  rw [d0] at cap

  obtain ⟨S,empty,tog⟩ := sequence u
  obtain ⟨g,gp,gd1,gd2,gd3,gd4,pr,card⟩ := SPPairs.compression u mono pos S empty tog n
  have det : M.1*M.2.2.2-M.2.1*M.2.2.1 = g^2*(-(∏ b ∈ S n, b)) := by
    have h := SykoraSplit.signed_det u n
    dsimp only at h
    rw [en.neg_one_pow,neg_one_mul,pr] at h
    rw [mul_neg]
    exact h
  have norm := primitive_norm jp wp tp cp wt at' bw qa qb ce e1 e2 gp
    gd1 gd2 gd3 gd4 det
  have parity := card.trans (Nat.odd_iff.mp en)
  have digs (i : ℕ) (hi : i<n) : 0<u i ∧ u i<(q:ℤ) :=
    ⟨pos i,(mono (show i ≤ n-1 by omega)).trans_lt last⟩
  obtain ⟨h1,h2,ss⟩ := reaches x u S empty tog kp (by omega : 0<q) digs bounds st sq0 xn sqn cap
  have flt (i : ℕ) (hi : i ∈ Finset.Icc 1 q) :=
    test i (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  have mem (b : ℤ) (hb : b ∈ S n) : 0 < b ∧ b < (q:ℤ) := by
    obtain ⟨i,hi,rfl⟩ := SPPairs.occurred u S empty tog n b hb
    exact digs i hi
  have vp : 0 < ∏ d ∈ S n, d := Finset.prod_pos (fun d hd => (mem d hd).1)
  have qp : 0 < (q:ℤ) := by omega
  have cp' : 0 < (c:ℤ) := by omega
  have jp' : 0 < (j:ℤ) := by omega
  have fi : (q:ℤ)*(q+4)=c^2*((A:ℤ)*B) := by exact_mod_cast fac
  have ap : 0 < (A:ℤ)*B := by exact_mod_cast ab
  obtain ⟨r,h,eqn,rx,ry⟩ := norm
  let E := (A:ℤ)*B*h^2-r^2
  have ed : 2*(∏ d ∈ S n, d)=(c:ℤ)*j*E := by
    dsimp [E]
    linear_combination -eqn
  have ep' : 0 < E := by
    apply pos_of_mul_pos_right (a:=(c:ℤ)*j)
    · rw [← ed]; positivity
    · positivity
  have un : ((q:ℤ)+2)^2-((A:ℤ)*B)*c^2=4 := by linear_combination fi
  obtain ⟨v,y,norm',vx,yp,lim⟩ := ONeg.small ap (by omega : 2<(q:ℤ)+2) cp' un ep'
    ⟨r,h,rfl,rx,ry⟩
  rw [add_sub_cancel_right] at lim
  have yb := ONeg.bound qp cp' jp' yp fi norm' ed lim
  by_cases cs : (S n).card=1
  · have goal := single q c j (A*B) m s hq jp cp ns fac nq nq' gap su ms avoid flt
      mp kl ku h1 h2
    rw [ss] at goal
    push_cast at goal
    apply goal cs
    have lone : ∏ d ∈ S n, d < (q:ℤ) := by
      obtain ⟨b,hb⟩ := Finset.card_eq_one.mp cs
      have hp := (mem b (by rw [hb];simp)).2
      rw [hb,Finset.prod_singleton]
      exact hp
    have small := ONeg.one qp cp' jp' yp yb lone
    obtain ⟨e,he,ev⟩ := ONeg.near qp cp' jp' vx yp ep' fi norm' ed lone small
    exact ⟨y,yp,small,e,he,by rw [←ev,norm',ed]⟩
  · have goal := many q c j (A*B) m s hq jp cp ns fac nq nq' gap su ms avoid flt
      mp kl ku h1 h2
    rw [ss] at goal
    push_cast at goal
    apply goal (by omega) parity
    refine ⟨⟨E,ed⟩,y,yp,yb,v,?_⟩
    rw [ed, Int.mul_ediv_cancel_left _ (by positivity : (c:ℤ)*j≠0)]
    linear_combination norm'

end OMA.R_oeis_a233592_R3_H2_R1_H2_R1
