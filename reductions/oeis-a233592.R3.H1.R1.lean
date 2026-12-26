import OMAReductions.R_oeis_a233592_R3
import Mathlib

/-!
# A233592, the case c dividing q+4

Reduction oeis-a233592.R3.H1.R1. Credit: @MonMothma1ABY.
Stanislav Sykora's conjecture appears in https://oeis.org/A233592.
The Lean statement is by Sudharsan Rajendiran (#87575).
This uses #363048, adapting @Mapika's short-prefix and trace arguments
from #124488. See also @lania980's terminal scaling in #188811.

Write L for one plus the first digit and B for the deficit L²-k.
The scale equations imply Bq=4k. Looking back four digits from the
first fixed point excludes c ≤ 5j. Under that assumption the last
two digits would have to be q-1 and (q-3)/2 in reverse order.
A third-digit estimate and the conjugate recurrence then give a
contradiction, with a separate estimate for a prefix of length five.

Thus 5B < 4L. Deficits 1, 2 and 4 are impossible. In particular,
the argument for 4 uses 5b₂ ≤ 2q-6 and explicit small cases.
The remaining hypotheses involve only integers and a finite word of
unbounded length. For the prefix product M of the matrices
[[wᵢ,wᵢ],[1,0]], the terminal equation reduces to two linear relations
among its four entries. The determinant yields two divisibility tests.

Both residual cases are open. When B² ≤ L the second digit is explicit.
For B² > L integer inequalities locate that digit.
-/

namespace SykoraThin
open OMA.S_oeis_a233592 Sykora

/- The trace and continuant lemmas below are reused from @Mapika's
   reductions/oeis-a233592.R1.lean (Git blob c08c48767f6f083f86590b639e2bff659b00a181).
   See also https://github.com/lefttosolve2/open-math-agents/pull/124488 .
   We specialize SykoraFour.four_to_two and use the first terminal equation
   at length one to obtain the exact scale identity for the given tail q. -/

theorem pure {k:ℕ} (hs:¬IsSquare k) {A B C : ℤ}
    (H : (fun (A B C : ℤ) (x : ℝ) => (A:ℝ)*x^2 + B*x + C=0) A B C (r k 0)) : B=0 ∧ A*k+C=0 := by
  change (A:ℝ)*(Real.sqrt k)^2+B*Real.sqrt k+C=0 at H
  rw [Real.sq_sqrt (by positivity)] at H
  have b0 : B=0 := by
    by_contra h
    apply (irrational_sqrt_natCast_iff.mpr hs).ne_rat ((-(A:ℚ)*k-C)/B)
    push_cast
    apply (eq_div_iff (by exact_mod_cast h : (B:ℝ)≠0)).mpr
    linarith
  rw [b0] at H
  simp only [Int.cast_zero,zero_mul,add_zero] at H
  exact ⟨b0,by exact_mod_cast H⟩

theorem prefix_rel {k : ℕ} (hk : 1 ≤ k) (hs : ¬IsSquare k) (n : ℕ) :
    let M := (fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) (b k) n
    r k 0 * ((M.2.2.1:ℝ)*r k n+M.2.2.2) = (M.1:ℝ)*r k n+M.2.1 := by
  induction n with
  | zero => simp
  | succ i ih =>
    let M := (fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) (b k) i
    let p : ℝ := b k i
    have h : r k (i+1)*(r k i-p)=p :=
      div_mul_cancel₀ _ (sub_ne_zero.mpr ((orbit hk hs i).1.ne_int _))
    change r k 0 * ((M.2.2.1:ℝ)*r k i+M.2.2.2) = (M.1:ℝ)*r k i+M.2.1 at ih
    simp only [Int.cast_add, Int.cast_mul]
    change r k 0 * (((M.2.2.1:ℝ)*p+M.2.2.2)*r k (i+1)+M.2.2.1*p) =
      ((M.1:ℝ)*p+M.2.1)*r k (i+1)+M.1*p
    linear_combination r k (i+1)*ih + ((M.1:ℝ)-r k 0*M.2.2.1)*h

/-- Terminal equations for the final two digits, with the integer matrix stopped
before either. No unknown real or quadratic irrational occurs in either equation. -/
theorem terminal_eqs {k : ℕ} (hk : 1 ≤ k) (hs : ¬IsSquare k) (n : ℕ)
    (per : ∃ p > 0, ∀ i ≥ n+1, b k (i+p)=b k i) :
    let M := (fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) (b k) n
    let t := b k n
    let q := b k (n+1)
    (k:ℤ)*M.2.2.1*(M.2.2.1*t+2*M.2.2.2)=M.1*(M.1*t+2*M.2.1) ∧
    q*((M.1*M.2.2.2+M.2.1*M.2.2.1)*t+2*M.2.1*M.2.2.2)=2*M.1*M.2.2.1*t^2 := by
  let M := (fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) (b k) n
  let t := b k n
  let q := b k (n+1)
  let x := r k 0
  let y := r k (n+1)
  let A : ℝ := M.1
  let B : ℝ := M.2.1
  let C : ℝ := M.2.2.1
  let D : ℝ := M.2.2.2
  have hsq : x^2=(k:ℝ) := Real.sq_sqrt (by positivity)
  have fq := fixed_quad hk hs per
  change ((1:ℤ):ℝ)*y^2+ ((-q : ℤ):ℝ)*y + ((-q:ℤ):ℝ)=0 at fq
  push_cast at fq
  have h := prefix_rel hk hs (n+1)
  simp only [Int.cast_mul,Int.cast_add] at h
  change x*((C*t+D)*y+C*t)=(A*t+B)*y+A*t at h
  have h' : ((x*C-A)*t+x*D-B)*y = (A-x*C)*t := by linarith only [h]
  let h₀ := (x*C-A)*t+x*D-B
  let h₁ := (A-x*C)*t
  change h₀*y=h₁ at h'
  have back : h₁^2-q*h₁*h₀-q*h₀^2=0 := by
    rw [←h']; linear_combination h₀^2*fq
  let H : ℤ := (M.2.2.1*t)^2-q*M.2.2.2*(M.2.2.1*t+M.2.2.2)
  let J : ℤ := q*((M.1*M.2.2.2+M.2.1*M.2.2.1)*t+2*M.2.1*M.2.2.2)-2*M.1*M.2.2.1*t^2
  let K : ℤ := (M.1*t)^2-q*M.2.1*(M.1*t+M.2.1)
  have b0 : (fun (A B C : ℤ) (x : ℝ) => (A:ℝ)*x^2 + B*x + C=0) H J K x := by
    dsimp only [H,J,K]
    push_cast
    dsimp [h₀,h₁,A,B,C,D] at back
    linear_combination back
  have jzero := (pure hs b0).1
  change q*((M.1*M.2.2.2+M.2.1*M.2.2.1)*t+2*M.2.1*M.2.2.2)-2*M.1*M.2.2.1*t^2 = 0 at jzero
  refine ⟨?_,by linarith only [jzero]⟩
  let U := M.1*t+M.2.1
  let V := M.1*t
  let W := M.2.2.1*t+M.2.2.2
  let Z := M.2.2.1*t
  have hvec : x*((W:ℝ)*y+Z)=(U:ℝ)*y+V := by simpa [U,V,W,Z,A,B,C,D] using h
  have square := congrArg (fun z : ℝ => z^2) hvec
  change (x*((W:ℝ)*y+Z))^2=((U:ℝ)*y+V)^2 at square
  rw [mul_pow, hsq] at square
  let I : ℤ := ((k:ℤ)*W^2-U^2)*q+2*((k:ℤ)*W*Z-U*V)
  let G : ℤ := ((k:ℤ)*W^2-U^2)*q+(k:ℤ)*Z^2-V^2
  have eq : (I:ℝ)*y+G=0 := by
    dsimp [I,G]; push_cast
    linear_combination square - ((k:ℝ)*(W:ℝ)^2-(U:ℝ)^2)*fq
  have iz : I=0 := by
    by_contra hn
    apply (orbit hk hs (n+1)).1.ne_rat ((-(G:ℚ))/I)
    push_cast
    apply (eq_div_iff (by exact_mod_cast hn : (I:ℝ)≠0)).mpr
    linarith
  rw [iz] at eq
  have gz : G=0 := by simpa using eq
  have tj : t*((k:ℤ)*M.2.2.1*(M.2.2.1*t+2*M.2.2.2)-M.1*(M.1*t+2*M.2.1))=0 := by
    dsimp [I,G,U,V,W,Z] at iz gz
    linear_combination iz-gz
  have tpos : 1 ≤ t := Int.le_floor.mpr (by simpa using (orbit hk hs n).2)
  exact sub_eq_zero.mp ((mul_eq_zero.mp tj).resolve_left (by omega))
theorem previous_period {k n : ℕ} (hk : 1≤k) (hs : ¬IsSquare k)
    (per : ∃ p > 0, ∀ i≥n+1, b k (i+p)=b k i)
    (he : b k n=b k (n+1)) : ∃ p>0, ∀ i≥n, b k (i+p)=b k i := by
  let a : ℝ := b k n
  have base := periodic_fixed hk hs per
  have rel (i:ℕ) : r k (i+1)*(r k i-(b k i:ℝ))=b k i :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr ((orbit hk hs i).1.ne_int _))
  have x:=rel n
  have y:=rel (n+1)
  rw [base,←he] at y
  have e : r k (n+1)*(r k (n+1)-r k n)=0 := by linear_combination y-x
  have f := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by linarith [(orbit hk hs (n+1)).2]))
  refine ⟨1,by decide,?_⟩
  intro i hi
  have same : r k (i+1)=r k i := by
    induction i,hi using Nat.le_induction with
    | base => exact f
    | succ i hi ih =>
      change (↑⌊r k (i+1)⌋:ℝ)/(r k (i+1)-⌊r k (i+1)⌋)=r k (i+1)
      rw [ih]; exact ih
  exact congrArg Int.floor same
/-- The trace-zero rational family at the fourth digit has no integer radicand
at any allowable first digit m. D is (c+1)(a+1)+1, and the radicand is
m²(c+1)²(D−2)/(c²D). -/
theorem four_regular_impossible (m c a k : ℕ) (hm : 0 < m) (mc : m ≤ c) (ca : c ≤ a) :
    let D := (c+1)*(a+1)+1
    k*c^2*D+2*m^2*(c+1)^2 ≠ m^2*(c+1)^2*D := by
  let D := (c+1)*(a+1)+1
  change k*c^2*D+2*m^2*(c+1)^2 ≠ m^2*(c+1)^2*D
  intro h
  change k*c^2*D+2*m^2*(c+1)^2=m^2*(c+1)^2*D at h
  have cd : D.Coprime (c+1) := by
    dsimp [D]; rw [Nat.add_comm, Nat.mul_comm, Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left _
  have divides : D ∣ 2*m^2*(c+1)^2 := by
    have hh : D ∣ k*c^2*D+2*m^2*(c+1)^2 := by rw [h]; exact dvd_mul_left _ _
    exact (Nat.dvd_add_right (dvd_mul_left D (k*c^2))).mp hh
  obtain ⟨j,hj⟩ := (cd.pow_right 2).dvd_of_dvd_mul_right divides
  have large : m^2<D := by
    dsimp [D]
    have l : m*m ≤ c*a := Nat.mul_le_mul mc (mc.trans ca)
    nlinarith
  have jpos : j≠0 := by rintro rfl; simp at hj;omega
  have jeq : j=1 := by
    by_contra hj1
    have l : D*2 ≤ D*j := Nat.mul_le_mul_left D (by omega)
    omega
  have deq : D=2*m^2 := by simpa [jeq] using hj.symm
  have m1 : 1 ≤ m^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (ne_of_gt hm))
  have he : k*c^2=(m^2-1)*(c+1)^2 := by
    rw [deq] at h
    have hp : 0 < 2*m^2 := by positivity
    apply Nat.eq_of_mul_eq_mul_left hp
    have s : m^2-1+1=m^2 := by omega
    nlinarith only [h,congrArg (fun z : ℕ=>2*m^2*(c+1)^2*z) s]
  have cc : c.Coprime (c+1) := by simp
  have dc : c^2 ∣ m^2-1 := ((cc.pow_left 2).pow_right 2).dvd_of_dvd_mul_right
    (by rw [←he];exact dvd_mul_left _ _)
  have small : m^2-1=0 := by
    by_contra hne
    have := Nat.le_of_dvd (by omega : 0 < m^2-1) dc
    have ss : m^2 ≤ c^2 := Nat.pow_le_pow_left mc 2
    omega
  have : D=2 := by omega
  dsimp [D] at this
  nlinarith
/-- At the first remaining length, the distinguished divisor family is already
impossible over the integers, even without the second terminal equation. -/
theorem first_regular {m c a k : ℕ} (hm : 0 < m) (mc : m ≤ c) (ca : c ≤ a)
    {w : ℕ → ℤ} (w0 : w 0 = m) (w1 : w 1 = c) (w2 : w 2 = a) (t : ℤ) :
    let M:=(fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) w 3
    (|M.1*M.2.2.2-M.2.1*M.2.2.1|)*t=(2*M.2.1*M.2.2.2) → (k:ℤ)*M.2.2.1*(M.2.2.1*t+2*M.2.2.2)=M.1*(M.1*t+2*M.2.1) → False := by
  let M:=(fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) w 3
  change (|M.1*M.2.2.2-M.2.1*M.2.2.1|)*t=(2*M.2.1*M.2.2.2) → (k:ℤ)*M.2.2.1*(M.2.2.1*t+2*M.2.2.2)=M.1*(M.1*t+2*M.2.1) → False
  intro h j
  have A : M.1=(m:ℤ)*(a*c+a+c) := by
    change (((1*(w 0)+0)*(w 1)+(1*(w 0)))*(w 2)+((1*(w 0)+0)*(w 1))) = _
    rw [w0,w1,w2]; ring
  have B : M.2.1=(m:ℤ)*a*(c+1) := by
    change (((1*(w 0)+0)*(w 1)+(1*(w 0)))*(w 2)) = _
    rw [w0,w1,w2]; ring
  have C : M.2.2.1=(c:ℤ)*(a+1) := by
    change (((0*(w 0)+1)*(w 1)+(0*(w 0)))*(w 2)+((0*(w 0)+1)*(w 1))) = _
    rw [w0,w1,w2]; ring
  have D : M.2.2.2=(a:ℤ)*c := by
    change (((0*(w 0)+1)*(w 1)+(0*(w 0)))*(w 2)) = _
    rw [w0,w1,w2]; ring
  have det : M.1*M.2.2.2-M.2.1*M.2.2.1= -((m:ℤ)*c*a) := by rw [A,B,C,D];ring
  have mpos : (0:ℤ) < m := by exact_mod_cast hm
  have cpos : (0:ℤ) < c := by exact_mod_cast (lt_of_lt_of_le hm mc)
  have apos : (0:ℤ) < a := by exact_mod_cast (lt_of_lt_of_le hm (mc.trans ca))
  change (|M.1*M.2.2.2-M.2.1*M.2.2.1|)*t=(2*M.2.1*M.2.2.2) at h
  rw [det,abs_neg,abs_of_nonneg (show 0≤(m:ℤ)*c*a by positivity),B,D] at h
  have te : t=2*(a:ℤ)*(c+1) := by
    apply mul_left_cancel₀ (ne_of_gt (show 0<(m:ℤ)*c*a by positivity))
    linear_combination h
  change (k:ℤ)*M.2.2.1*(M.2.2.1*t+2*M.2.2.2)=M.1*(M.1*t+2*M.2.1) at j
  rw [A,B,C,D,te] at j
  apply four_regular_impossible m c a k hm mc ca
  let X : ℤ := (c+1)*(a+1)+1
  have hj : (k:ℤ)*c^2*X+2*m^2*(c+1)^2 = (m:ℤ)^2*(c+1)^2*X := by
    apply mul_left_cancel₀ (ne_of_gt (show 0 < 2*(a:ℤ)*(a+1) by positivity))
    dsimp [X];linear_combination j
  dsimp [X] at hj
  exact_mod_cast hj
open Polynomial

private theorem integer_root (x:ℚ) (A B:ℤ) (eq:x^2-(A:ℚ)*x+B=0) : ∃ h:ℤ,(h:ℚ)=x := by
  apply (IsIntegrallyClosed.isIntegral_iff (R:=ℤ) (K:=ℚ)).mp
  refine ⟨X^2 + (C (-A)*X+C B), monic_X_pow_add (by compute_degree!),?_⟩
  simp only [eval₂_add,eval₂_pow,eval₂_mul,eval₂_X,eval₂_C]
  change x^2+(((-A:ℤ):ℚ)*x+(B:ℚ))=0
  push_cast
  linear_combination eq

/-- Every integer terminal trace pair on a three-digit positive nondecreasing
prefix has the same two final digits. The initial prefix digit cancels. -/
theorem trace_three (c a t q:ℤ) (cp:0<c) (ca:c≤a) (tp:0<t) (tq:t<q) :
    let b:=2*c+1
    let g:=a*(b+1)
    let L:=g+b
    q*(a*L*t+a*g)=(a*L+b*(a+1)-1)*t^2 →
    t=g ∧ q-t=2*c := by
  intro b g L trace
  let v:=q-t
  have e : (b*(a+1)-1)*t^2-a*L*v*t-a*g*t-a*g*v=0:= by
    dsimp [v];linear_combination -trace
  have ap:0<a:=by omega
  have gp:0<g:=by dsimp [g,b];positivity
  have vp:0<v:=by dsimp [v];omega
  have lp: b<L:=by dsimp [L];omega
  have rn:(t:ℚ)≠0:=by exact_mod_cast tp.ne'
  let x:ℚ := b-(g:ℚ)*v/t
  have row : ((b:ℚ)-x)*t=(g:ℚ)*v:=by dsimp [x];field_simp;ring
  have rel : (t:ℚ)*(x*L-1)=g*((L:ℚ)-x):=by
    dsimp [x]
    field_simp
    have rat : ((b:ℚ)*(a+1)-1)*t^2-a*L*v*t-a*g*t-a*g*v=0 :=by exact_mod_cast e
    dsimp only [L,g] at rat ⊢
    push_cast at rat ⊢
    linear_combination (norm:=ring_nf) ((b:ℚ)+1)*rat
  have obs : (v:ℚ)*(x*L-1)=((b:ℚ)-x)*(L-x):=by
    apply mul_left_cancel₀ (show (g:ℚ)≠0 by exact_mod_cast gp.ne')
    linear_combination (x*L-1)*(-row)+((b:ℚ)-x)*rel
  have square : x^2-((b+L+v*L:ℤ):ℚ)*x+((b*L+v:ℤ):ℚ)=0:=by push_cast;linear_combination -obs
  obtain ⟨h,he⟩:=integer_root x (b+L+v*L) (b*L+v) square
  rw [←he] at row rel obs
  have rr : (b-h)*t=g*v:=by exact_mod_cast row
  have re : t*(h*L-1)=g*(L-h):=by exact_mod_cast rel
  have ob : v*(h*L-1)=(b-h)*(L-h):=by exact_mod_cast obs
  have bh : h<b:=by nlinarith only [rr,mul_pos gp vp,tp, mul_nonpos_of_nonpos_of_nonneg (a:=b-h) (b:=t)]
  have rhs : 0<(b-h)*(L-h):=mul_pos (by omega) (by omega)
  have den : 0<h*L-1:=by rw [←ob] at rhs;exact pos_of_mul_pos_right rhs vp.le
  have Lp:0<L:=by dsimp [L,b];omega
  have hpos:0<h:=by by_contra! no; nlinarith [mul_nonpos_of_nonpos_of_nonneg no Lp.le]
  have budget : h*(b-h)<L:=by
    dsimp [L,g,b] at *
    nlinarith only [cp,sq_nonneg (2*h-(2*c+1)),mul_nonneg (sub_nonneg.mpr ca) (show 0≤c+1 by omega)]
  have h1 : h=1:=by
    by_contra hh
    have hg:1<h:=by omega
    let s:=b-h-h*v
    have hs : s*(h*L-1)=(b-h)*(h^2-1):=by dsimp [s];linear_combination -h*ob
    have pos:(0:ℤ)<(b-h)*(h^2-1):=mul_pos (by omega) (by nlinarith)
    have sl:0<s:=by rw [←hs] at pos;exact pos_of_mul_pos_left pos den.le
    have upper:(b-h)*(h^2-1)<h*L-1:=by nlinarith [mul_pos hpos (sub_pos.mpr budget)]
    nlinarith only [hs,upper,mul_nonneg (show 0 ≤ s-1 by omega) den.le]
  rw [h1] at re ob
  have lg : L-1≠0:=by dsimp [L,b];omega
  have te:t=g:=by apply mul_right_cancel₀ lg;simpa using re
  have ve:v=b-1:=by apply mul_right_cancel₀ lg;simpa using ob
  exact ⟨te,by dsimp [v,b] at ve;omega⟩
private theorem matrix_trace {m c a A B C D t q:ℤ} (hm:0 < m) (mc:m ≤ c) (ca:c≤a)
    (Aeq:A=m*(a*c+a+c)) (Beq:B=m*a*(c+1)) (Ceq:C=c*(a+1)) (Deq:D=a*c)
    (tp:0<t) (tq:t<q) (trace:q*((A*D+B*C)*t+2*B*D)=2*A*C*t^2) :
    (|A*D-B*C|)*t=2*B*D ∧ t=2*a*(c+1) ∧ q-t=2*c := by
  have cp:0<c:=lt_of_lt_of_le hm mc
  have ap:0<a:=lt_of_lt_of_le cp ca
  have e:=trace_three c a t q cp ca tp tq
  dsimp only at e
  have z:=e (by
    apply mul_left_cancel₀ (ne_of_gt (mul_pos hm cp) : m*c ≠ 0)
    rw [Aeq,Beq,Ceq,Deq] at trace
    linear_combination trace)
  have det:A*D-B*C= -(m*c*a):=by rw [Aeq,Beq,Ceq,Deq];ring
  refine ⟨?_,by linarith only [z.1],z.2⟩
  rw [det,abs_neg,abs_of_nonneg (mul_pos (mul_pos hm cp) ap).le,z.1,Beq,Deq]
  ring


/-- Specialization of @Mapika's three_to_two via the trace at length two. -/
lemma three_to_two {k : ℕ} (hk : 1≤k) (hs : ¬IsSquare k)
    (per : ∃ p > 0, ∀ i≥3, b k (i+p)=b k i) : b k 2 = b k 3 := by
  let m := b k 0
  let c := b k 1
  let a := b k 2
  let q := b k 3
  have m0 : 0 < m := digit_pos hk hs 0
  have a0 : 0 < a := digit_pos hk hs 2
  have c0 : 0 < c := digit_pos hk hs 1
  have mono : a ≤ q := digit_mono hk hs (by decide : 2 ≤ 3)
  have trace := (terminal_eqs hk hs 2 per).2
  change q*((((1*m+0)*c+1*m)*((0*m+1)*c)+(1*m+0)*c*((0*m+1)*c+0*m))*a+
    2*((1*m+0)*c)*((0*m+1)*c))=2*((1*m+0)*c+1*m)*((0*m+1)*c+0*m)*a^2 at trace
  change a = q
  by_contra hn
  let v := q-a
  have hv : 0<v := by dsimp [v]; omega
  have e : a*(a-2*c-(2*c+1)*v)=2*c*v := by
    apply mul_left_cancel₀ (ne_of_gt (mul_pos m0 c0))
    dsimp [v]
    linear_combination -trace
  have u : 0<a-2*c-(2*c+1)*v := by
    by_contra! h
    have h1:=mul_nonpos_of_nonneg_of_nonpos a0.le h
    have h2:0<2*c*v:=by positivity
    linarith
  have s:=mul_nonneg a0.le (show 0≤a-2*c-(2*c+1)*v-1 by omega)
  nlinarith

lemma four_eq_three {k:ℕ} (hk:1≤k) (hs:¬IsSquare k)
    (per:∃ p>0,∀ i≥4,b k (i+p)=b k i) : b k 3 = b k 4 := by
  let w:=b k
  let t:=w 3
  let q:=w 4
  have pos:=digit_pos hk hs
  have mon:=digit_mono hk hs
  by_contra equal
  have tq:t<q:=lt_of_le_of_ne (mon (by decide : 3≤4)) equal
  let M:=(fun (x : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
      (fun i N => (N.1*x i+N.2.1, N.1*x i, N.2.2.1*x i+N.2.2.2, N.2.2.1*x i))) w 3
  have rad:= (terminal_eqs hk hs 3 per).1
  have trace:= (terminal_eqs hk hs 3 per).2
  change q*((M.1*M.2.2.2+M.2.1*M.2.2.1)*t+2*M.2.1*M.2.2.2)=2*M.1*M.2.2.1*t^2 at trace
  have mat : M.1=w 0*(w 2*w 1+w 2+w 1) ∧ M.2.1=w 0*w 2*(w 1+1) ∧
      M.2.2.1=w 1*(w 2+1) ∧ M.2.2.2=w 2*w 1 :=by
    change (((1*w 0+0)*w 1+(1*w 0))*w 2+((1*w 0+0)*w 1))=_ ∧
      ((1*w 0+0)*w 1+(1*w 0))*w 2=_ ∧
      (((0*w 0+1)*w 1+(0*w 0))*w 2+((0*w 0+1)*w 1))=_ ∧
      ((0*w 0+1)*w 1+(0*w 0))*w 2=_
    exact ⟨by ring,by ring,by ring,by ring⟩
  have reg:=(matrix_trace (pos 0) (mon (by decide : 0≤1)) (mon (by decide : 1≤2))
    mat.1 mat.2.1 mat.2.2.1 mat.2.2.2 (pos 3) tq trace).1
  let m:=(w 0).toNat
  let c:=(w 1).toNat
  let a:=(w 2).toNat
  have nz (i:ℕ): ((w i).toNat:ℤ)=w i:=Int.toNat_of_nonneg (pos i).le
  have hm:0 < m:=by have h:=nz 0; have p:=pos 0;change 0 < w 0 at p;dsimp [m];omega
  have mc:m ≤ c:=by exact Int.toNat_le_toNat (mon (by decide : 0≤1))
  have ca:c≤a:=by exact Int.toNat_le_toNat (mon (by decide : 1≤2))
  exact False.elim (first_regular (k:=k) hm mc ca (w:=w) (nz 0).symm (nz 1).symm (nz 2).symm t reg rad)

lemma early_tail {k q : ℕ} (hk : 1≤k) (hs : ¬ IsSquare k)
    (tail : ∀ i ≥ 4, b k i = (q:ℤ)) : ∃ M : ℕ, k*q=M^2*(q+4) := by
  have p4 : ∃ p > 0, ∀ i ≥ 4, b k (i+p) = b k i :=
    ⟨1, by decide, fun i hi => (tail _ (by omega)).trans (tail _ hi).symm⟩
  have e3 := four_eq_three hk hs p4
  have p3 := previous_period hk hs (n:=3) p4 e3
  have e2 := three_to_two hk hs p3
  have p2 := previous_period hk hs (n:=2) p3 e2
  have qb : b k 2 = (q:ℤ) := e2.trans (e3.trans (tail 4 (by decide)))
  let m := b k 0
  let a := b k 1
  have hm : 0 < m := digit_pos hk hs 0
  have ha : 0 < a := digit_pos hk hs 1
  obtain ⟨rad,trace⟩ := terminal_eqs hk hs 1 p2
  change (k:ℤ)*(0*m+1)*((0*m+1)*a+2*(0*m)) = (1*m+0)*((1*m+0)*a+2*(1*m)) at rad
  change b k 2 * (((1*m+0)*(0*m)+1*m*(0*m+1))*a+2*(1*m)*(0*m)) =
    2*(1*m+0)*(0*m+1)*a^2 at trace
  rw [qb] at trace
  have qval : (q:ℤ)=2*a := by
    apply mul_left_cancel₀ (ne_of_gt (mul_pos hm ha))
    linear_combination trace
  refine ⟨m.toNat, ?_⟩
  have aux : (k:ℤ)*q = (m.toNat:ℤ)^2*((q:ℤ)+4) := by
    rw [Int.toNat_of_nonneg hm.le, qval]
    linear_combination 2*rad
  exact_mod_cast aux

end SykoraThin

namespace SykoraThin

open OMA.S_oeis_a233592

lemma initial_bounds {k q m j c : ℕ} (hc : 4*j < c) (le : c ≤ 5*j) (jp : 0 < j)
    (hq : 17 ≤ q) (mp : 4 ≤ m) (scale : c*(m+1) = j*(q+4))
    (rad : c^2*k = j^2*(q*(q+4))) :
    b k 0 = (m : ℤ) ∧ (q : ℤ) ≤ 3*b k 1 + 3 ∧
    3/7 < (m : ℝ)/(m + r k 0) ∧
    (m : ℝ)/(m + r k 0) < 1/2 - 1/(3*((q : ℝ)+4)) := by
  have step : (c : ℝ) * (m + 1) = j * ((q : ℝ) + 4) := by exact_mod_cast scale
  have jpos : (0 : ℝ) < j := by exact_mod_cast jp
  have qlo : (17 : ℝ) ≤ q := by exact_mod_cast hq
  have mlo : (4 : ℝ) ≤ m := by exact_mod_cast mp
  have clo : 4*(j : ℝ) < c := by exact_mod_cast hc
  have chi : (c : ℝ) ≤ 5*j := by exact_mod_cast le
  have cpos : (0 : ℝ) < c := by linarith
  have mp1 : 0 < (m : ℝ) + 1 := by positivity
  have qmin : 4*((m : ℝ) + 1) < q + 4 := by
    apply lt_of_mul_lt_mul_left _ jpos.le
    linarith [mul_lt_mul_of_pos_right clo mp1]
  have qmax : (q : ℝ) + 4 ≤ 5*(m + 1) := by
    apply le_of_mul_le_mul_left _ jpos
    linarith [mul_le_mul_of_nonneg_right chi mp1.le]
  -- The scaled radical lies strictly between q + 4/3 and q + 2.
  let v := (c : ℝ) * r k 0 / j
  have vpos : 0 ≤ v := by unfold v; rw [r]; positivity
  have vsq : v^2 = (q : ℝ)*(q+4) := by
    unfold v
    rw [div_pow, mul_pow, r, Real.sq_sqrt (by positivity), div_eq_iff (by positivity)]
    rw [mul_comm ((q : ℝ) * (q + 4))]
    exact_mod_cast rad
  have vlo : (q : ℝ) + 4/3 < v := by nlinarith
  have vhi : v < (q : ℝ) + 2 := by nlinarith
  have lo : (m : ℝ) + 1/3 < r k 0 := by
    apply lt_of_mul_lt_mul_left _ cpos.le
    linarith [(lt_div_iff₀ jpos).mp vlo]
  have hi : r k 0 < (m : ℝ) + 3/5 := by
    apply lt_of_mul_lt_mul_left _ cpos.le
    linarith [(div_lt_iff₀ jpos).mp vhi]
  have fl : b k 0 = (m : ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  have den : 0 < (m : ℝ) + r k 0 := by linarith
  refine ⟨fl, ?_, ?_, ?_⟩
  · have step1 : r k 1 = (m : ℝ) / (r k 0 - m) := by
      change ((b k 0 : ℝ) / (r k 0 - b k 0)) = _
      rw [fl]
      push_cast
      rfl
    have lower : 5 * (m : ℝ) / 3 < r k 1 := by
      rw [step1, lt_div_iff₀ (by linarith : 0 < r k 0 - m)]
      linarith [mul_lt_mul_of_pos_left hi (by linarith : 0 < (m : ℝ))]
    have floor1 : r k 1 < (b k 1 : ℝ) + 1 := Int.lt_floor_add_one _
    have claim : (q : ℝ) < 3 * (b k 1 : ℝ) + 4 := by linarith
    have intClaim : (q : ℤ) < 3 * b k 1 + 4 := by exact_mod_cast claim
    omega
  · rw [lt_div_iff₀ den]
    linarith
  · have diff : 1/2 - (m : ℝ) / (m + r k 0) =
        (r k 0 - m) / (2 * (m + r k 0)) := by
      field_simp
      ring
    rw [lt_sub_comm, diff, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [mul_lt_mul_of_pos_right lo (by positivity : 0 < (q : ℝ) + 4)]

end SykoraThin

namespace SykoraThin

lemma short_gap {q A B C : ℕ} {z Y : ℝ} (hq : 17 ≤ q) (hz : 0 < z)
    (hzq : z * ((q : ℝ) + 1) < 1) (hC : q ≤ 3*C + 3) (cb : C ≤ B)
    (hb : 2*B + 2 ≤ q) (ha : A < q) (hy : 3/4 < Y) (hy' : Y < 1)
    (eq : (A : ℝ) = B * ((q : ℝ) + 1 - A - z) * (1 + Y/C)) :
    A + 1 = q ∧ 2*B + 3 = q := by
  have cp : (0 : ℝ) < C := by exact_mod_cast (show 0 < C by omega)
  have bc : (C : ℝ) ≤ B := by exact_mod_cast cb
  have bp := cp.trans_le bc
  have aq : (A : ℝ) + 1 ≤ q := by exact_mod_cast (show A+1 ≤ q by omega)
  have bq : 2*(B : ℝ) + 2 ≤ q := by exact_mod_cast hb
  have cq : (q : ℝ) ≤ 3*C + 3 := by exact_mod_cast hC
  have yz : 3/4 < (B : ℝ)*Y/C := by
    rw [lt_div_iff₀ cp]
    linarith [mul_lt_mul_of_pos_left hy bp]
  have tiny : z*((B : ℝ) + 3/4) < 1/2 := by
    linarith [mul_le_mul_of_nonneg_left bq hz.le]
  have z1 : z < 1 := by
    nlinarith [mul_pos hz bp]
  have step : (A : ℝ) = ((B : ℝ) + B*Y/C) * ((q : ℝ) + 1 - A - z) := by
    calc
      _ = _ := eq
      _ = _ := by ring
  have lower : ((B : ℝ) + 3/4) * ((q : ℝ) + 1 - A - z) < A := by
    exact (mul_lt_mul_of_pos_right (add_lt_add_right yz (B : ℝ))
      (by linarith : 0 < (q : ℝ) + 1 - A - z)).trans_eq step.symm
  have exactA : A + 1 = q := by
    by_contra bad
    have aq' : (A : ℝ) + 2 ≤ q := by exact_mod_cast (show A+2 ≤ q by omega)
    have gap : 3 - z ≤ (q : ℝ) + 1 - A - z := by linarith
    linarith [mul_le_mul_of_nonneg_left gap (by positivity : 0 ≤ (B : ℝ) + 3/4)]
  have dist : (q : ℝ) + 1 - A - z = 2 - z := by
    have aq' : (A : ℝ) + 1 = q := by exact_mod_cast exactA
    linarith
  rw [dist] at lower step
  have lo : 2*B + 1 < A := by
    exact_mod_cast (show 2*(B : ℝ) + 1 < A by linarith)
  have hi : A < 2*B + 3 := by
    by_contra! bad
    have big : 2*(B : ℝ) + 3 ≤ A := by exact_mod_cast bad
    have pos : 0 < (B : ℝ) + B*Y/C := by linarith
    have upper : (A : ℝ) < ((B : ℝ) + B*Y/C) * 2 :=
      step.trans_lt (mul_lt_mul_of_pos_left (by linarith) pos)
    have yc : 3/2 < (B : ℝ)*Y/C := by linarith
    rw [lt_div_iff₀ cp] at yc
    linarith [mul_lt_mul_of_pos_left hy' bp, aq]
  omega

end SykoraThin

namespace SykoraThin

private lemma remainder {q z : ℝ} (hq : 17 ≤ q) (hz : 0 < z)
    (hzq : z*(q+1) < 1) (ze : z*(q+2-z) = 1) :
    ∃ δ : ℝ, 4 / (5*(q+1)) < δ ∧ δ < 22 / (25*q) ∧
      ((q-3)/2)*(2-z)/(2+((q-3)/2)*z) = (2*q-5)/5 - δ := by
  have qp : 0 < q := by linarith
  have zu : z < 1 := by nlinarith
  have pp : 0 < q-3 := by linarith
  have dn : 0 < 5*q+5-4*z := by linarith
  let δ := (20+(2*q-10)*z)/(5*(5*q+5-4*z))
  have dp : 0 < δ := by
    unfold δ
    have : 0 < 2*q-10 := by linarith
    positivity
  have de : δ * (5*(5*q+5-4*z)) = 20+(2*q-10)*z :=
    div_mul_cancel₀ _ (by positivity)
  refine ⟨δ, (div_lt_iff₀ (by positivity)).mpr ?_, (lt_div_iff₀ (by positivity)).mpr ?_, ?_⟩
  · nlinarith [mul_pos dp hz, mul_pos (by linarith : 0 < 2*q-10) hz]
  · nlinarith [mul_pos dp (by linarith : 0 < 5-4*z)]
  · have alt : ((q-3)/2)*(2-z)/(2+((q-3)/2)*z) =
        (q-3)*(2*q+3-2*z)/(5*q+5-4*z) := by
      apply (div_eq_div_iff (by positivity) dn.ne').mpr
      linear_combination -(q-3)*(q-1)*ze
    rw [alt]
    apply (div_eq_iff dn.ne').mpr
    linear_combination de / 5

private lemma upper {q C D Y δ : ℝ} (hq : 17 ≤ q) (hD : q ≤ 3*D+3)
    (dc : D ≤ C) (ds : δ < 22/(25*q))
    (eq : (2*q-5)/5-C = δ + C/D*Y)
    (hY : Y < 1/2-1/(3*(q+4))) : (2*q-5)/5-C < 3/5 := by
  by_contra! ge
  have qp : 0 < q := by linarith
  have q3 : 0 < q-3 := by linarith
  have dp : 0 < D := by linarith
  have cp : 0 < C := by linarith
  have num : 0 < 2*q-8 := by linarith
  let A := 3*(2*q-8)/(5*(q-3))
  have ub : C/D ≤ A := by
    apply (div_le_div_iff₀ dp (by positivity)).mpr
    nlinarith [mul_nonneg num.le (by linarith : 0 ≤ 3*D-(q-3)),
      mul_nonneg q3.le (by linarith : 0 ≤ 2*q-8-5*C)]
  have est : C/D*Y < A/2-1/(3*(q+4)) := by
    have h : 1 ≤ C/D := (le_div_iff₀ dp).mpr (by linarith)
    nlinarith [mul_lt_mul_of_pos_left hY (div_pos cp dp),
      mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1/(3*(q+4)))]
  have key : 22/(25*q) + (A/2 - 1/(3*(q+4))) < 3/5 := by
    unfold A
    field_simp
    nlinarith
  linarith

private lemma upper' {q C D Y δ : ℝ} (hq : 17 ≤ q) (hD : q ≤ 3*D+3)
    (dc : D ≤ C) (ds : δ < 22/(25*q))
    (eq : (2*q-5)/5-C = δ + C/D*Y) (hY : Y < 1) : (2*q-5)/5-C < 6/5 := by
  by_contra! ge
  have qp : 0 < q := by linarith
  have q3 : 0 < q-3 := by linarith
  have dp : 0 < D := by linarith
  have cp : 0 < C := by linarith
  have num : 0 < 2*q-11 := by linarith
  have ub : C/D ≤ 3*(2*q-11)/(5*(q-3)) := by
    apply (div_le_div_iff₀ dp (by positivity)).mpr
    nlinarith [mul_nonneg num.le (by linarith : 0 ≤ 3*D-(q-3)),
      mul_nonneg q3.le (by linarith : 0 ≤ 2*q-11-5*C)]
  have key : 22/(25*q) + 3*(2*q-11)/(5*(q-3)) < 6/5 := by
    field_simp
    nlinarith
  linarith [mul_lt_mul_of_pos_left hY (div_pos cp dp)]

private lemma exclude_one {q C D Y δ : ℝ} (hq : 17 ≤ q) (dp : 0 < D)
    (dc : D = C ∨ D+1 ≤ C) (dg : 4/(5*(q+1)) < δ) (ds : δ < 22/(25*q))
    (eq : 1 = δ + C/D*Y) (cc : 5*C+10 = 2*q)
    (yl : (q-3)/q < Y) (yu : Y < D/(D+3/7)) : False := by
  have qp : 0 < q := by linarith
  have cp : 0 < C := by linarith
  rcases dc with rfl | gap
  · rw [div_self dp.ne', one_mul] at eq
    have key : 22/(25*q) + D/(D+3/7) < 1 := by
      field_simp
      nlinarith
    linarith
  · have pm : 0 < 2*q-15 := by linarith
    have lo : (2*q-10)/(2*q-15) ≤ C/D := by
      apply (div_le_div_iff₀ pm dp).mpr
      nlinarith
    have lb : (2*q-10)/(2*q-15)*((q-3)/q) < C/D*Y := by
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right lo (div_nonneg (by linarith) qp.le))
      exact mul_lt_mul_of_pos_left yl (div_pos cp dp)
    have pm' : 0 < q*2-15 := by linarith
    have key : 1 < 4/(5*(q+1)) + (2*q-10)/(2*q-15)*((q-3)/q) := by
      field_simp
      nlinarith
    linarith

lemma deep_gap {q C D : ℕ} {z Y : ℝ} (hq : 17 ≤ q) (hz : 0 < z)
    (hzq : z*((q:ℝ)+1)<1) (ze : z*((q:ℝ)+2-z)=1) (hD : q ≤ 3*D+3) (dc : D≤C)
    (rel : (C:ℝ)+(C:ℝ)/D*Y = (((q:ℝ)-3)/2)*(2-z)/(2+(((q:ℝ)-3)/2)*z))
    (hy : (3/7 < Y ∧ Y < 1/2-1/(3*((q:ℝ)+4))) ∨
      (((q:ℝ)-3)/q < Y ∧ Y < (D:ℝ)/(D+3/7))) : False := by
  have qr : (17:ℝ) ≤ q := by exact_mod_cast hq
  have dr : (q:ℝ) ≤ 3*D+3 := by exact_mod_cast hD
  have cr : (D:ℝ) ≤ C := by exact_mod_cast dc
  have dp : 0 < (D:ℝ) := by linarith
  have rat : (1:ℝ) ≤ (C:ℝ)/D := (le_div_iff₀ dp).mpr (by linarith)
  obtain ⟨δ,dg,ds,he⟩ := remainder qr hz hzq ze
  have pos : 0 < δ := lt_trans (by positivity) dg
  have eq : (2*(q:ℝ)-5)/5-C = δ + (C:ℝ)/D*Y := by linarith
  rcases hy with ⟨yl,yu⟩ | ⟨yl,yu⟩
  · have a : 5*C+7 < 2*q := by
      have e : 5*(C:ℝ)+7 < 2*q := by
        linarith [mul_le_mul_of_nonneg_right rat (by linarith : 0 ≤ Y)]
      exact_mod_cast e
    have b : 2*q < 5*C+8 := by
      have e : 2*(q:ℝ) < 5*C+8 := by linarith [upper qr dr cr ds eq yu]
      exact_mod_cast e
    omega
  · have h : (4:ℝ)/5 < ((q:ℝ)-3)/q := (lt_div_iff₀ (by linarith)).mpr (by linarith)
    have a : 5*C+9 < 2*q := by
      have e : 5*(C:ℝ)+9 < 2*q := by
        linarith [mul_le_mul_of_nonneg_right rat (by linarith : 0 ≤ Y)]
      exact_mod_cast e
    have y1 : Y < 1 := lt_trans yu ((div_lt_one (by positivity)).mpr (by linarith))
    have b : 2*q < 5*C+11 := by
      have e : 2*(q:ℝ) < 5*C+11 := by linarith [upper' qr dr cr ds eq y1]
      exact_mod_cast e
    have cc : 5*(C:ℝ)+10 = 2*q := by
      exact_mod_cast (show 5*C+10 = 2*q by omega)
    refine exclude_one qr dp ?_ dg ds (by linarith) cc yl yu
    rcases dc.eq_or_lt with e|lt
    · left; exact_mod_cast e
    · right; exact_mod_cast lt

end SykoraThin

namespace SykoraThin
open OMA.S_oeis_a233592 Sykora A233592Astra BlazysSieve

lemma last_eq {A B C U X z q : ℝ} (pB : 0<B) (pC : 0<C) (pU : 0<U)
    (hit : A=X*(B/(B+C/(C+U)))) (hz : z=q+1-X) :
    A=B*(q+1-A-z)*(1+U/C) := by
  rw [hz]
  have e := hit
  field_simp at e ⊢
  linarith

lemma earlier_eq {A B C D Y z q : ℝ} (pC : 0<C) (pD : 0<D) (pY : 0<Y)
    (pB : 0<B) (pz : 0<z)
    (e : A=B*(q+1-A-z)*(1+(D/(D+Y))/C))
    (ha : A+1=q) (hb : 2*B+3=q) :
    C+C/D*Y= ((q-3)/2)*(2-z)/(2+((q-3)/2)*z) := by
  rw [show (q-3)/2=B by linarith]
  rw [show q+1-A-z=2-z by linarith, show A=2*B+2 by linarith] at e
  field_simp at e ⊢
  linarith
section
variable (y : ℕ → ℕ → ℝ) (y0 : ∀ k, y k 0 = r k 0)
  (ys : ∀ k n, y k (n+1) = (b k n : ℝ) / (b k n + y k n))
include y0 ys

lemma y_late {k q : ℕ} (hk : 1≤k) (hs : ¬ IsSquare k)
    (hq : 17≤q) (b1 : (q:ℤ) ≤ 3*b k 1 + 3) (i : ℕ) :
    ((q:ℝ)-3)/q < y k (i+2) := by
  have p := y_pos y y0 ys hk hs (i+1)
  have u := y_lt_one y y0 ys hk hs i
  have inc := digit_mono hk hs (show 1 ≤ i+1 by omega)
  have bd : (q:ℝ) ≤ 3*(b k (i+1):ℝ)+3 := by
    exact_mod_cast (show (q:ℤ) ≤ 3*b k (i+1)+3 by omega)
  have bp : 0 < (b k (i+1):ℝ) := by exact_mod_cast digit_pos hk hs _
  have qp : 17 ≤ (q:ℝ) := by exact_mod_cast hq
  rw [ys k (i+1)]
  apply (div_lt_div_iff₀ (by linarith : (0:ℝ)<q) (by positivity)).mpr
  nlinarith only [bd,mul_pos (show 0 < (q:ℝ)-3 by linarith) (sub_pos.mpr u)]

lemma y_cases {k q D : ℕ} (hk : 1≤k) (hs : ¬ IsSquare k)
    (hq : 17≤q) (b1 : (q:ℤ) ≤ 3*b k 1 + 3)
    (low : 3/7 < y k 1) (high : y k 1 < 1/2-1/(3*((q:ℝ)+4)))
    (i : ℕ) (d : b k (i+1)=(D:ℤ)) :
    (3/7 < y k (i+1) ∧ y k (i+1) < 1/2-1/(3*((q:ℝ)+4))) ∨
    (((q:ℝ)-3)/q < y k (i+1) ∧ y k (i+1) < (D:ℝ)/(D+3/7)) := by
  cases i with
  | zero => exact Or.inl ⟨low,high⟩
  | succ i =>
    refine Or.inr ⟨y_late y y0 ys hk hs hq b1 i,?_⟩
    have prev : 3/7 < y k (i+1) := by
      cases i with
      | zero => exact low
      | succ j =>
        apply lt_trans _ (y_late y y0 ys hk hs hq b1 j)
        have qp : 17 ≤ (q:ℝ) := by exact_mod_cast hq
        rw [lt_div_iff₀ (by linarith : (0:ℝ)<q)]
        linarith
    have dp : 0 < (D:ℝ) := by
      exact_mod_cast (digit_pos hk hs (i+2)).trans_eq d
    have bp : 0 < (b k (i+1):ℝ) := by exact_mod_cast digit_pos hk hs _
    have le : (b k (i+1):ℝ) ≤ D := by
      exact_mod_cast (digit_mono hk hs (show i+1 ≤ i+2 by omega)).trans_eq d
    rw [ys k (i+1)]
    apply (div_lt_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith only [le,mul_pos dp (sub_pos.mpr prev)]

/-- An obstruction depending only on the first two complete quotients
and the last four digits before the first fixed point. -/
lemma terminal_gap {k q : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k)
    (hq : 17 ≤ q) (b1 : (q:ℤ) ≤ 3*b k 1 + 3)
    (low : 3/7 < y k 1) (high : y k 1 < 1/2-1/(3*((q:ℝ)+4))) (i : ℕ)
    (prev : r k (i+4)^2 ≠ (q:ℝ)*(r k (i+4)+1))
    (hit : r k (i+5)^2 = (q:ℝ)*(r k (i+5)+1)) : False := by
  let A := (b k (i+4)).toNat
  let B := (b k (i+3)).toNat
  let C := (b k (i+2)).toNat
  let D := (b k (i+1)).toNat
  have dA : b k (i+4) = (A:ℤ) := (Int.toNat_of_nonneg (digit_pos hk hs _).le).symm
  have dB : b k (i+3) = (B:ℤ) := (Int.toNat_of_nonneg (digit_pos hk hs _).le).symm
  have dC : b k (i+2) = (C:ℤ) := (Int.toNat_of_nonneg (digit_pos hk hs _).le).symm
  have dD : b k (i+1) = (D:ℤ) := (Int.toNat_of_nonneg (digit_pos hk hs _).le).symm
  have cB : C≤B := by
    have := digit_mono hk hs (show i+2 ≤ i+3 by omega)
    omega
  have dC' : D≤C := by
    have := digit_mono hk hs (show i+1 ≤ i+2 by omega)
    omega
  have bound : q≤3*D+3 := by
    have := digit_mono hk hs (show 1 ≤ i+1 by omega)
    omega
  have cp : (0:ℝ)<C := by exact_mod_cast (show 0<C by omega)
  have dp : (0:ℝ)<D := by exact_mod_cast (show 0<D by omega)
  have bp : (0:ℝ)<B := by exact_mod_cast (show 0<B by omega)
  have ub : 2*B+2 ≤ q := by
    have g : 2*b k (i+3)+2≤(q:ℤ) :=
      gap y y0 ys hk hs (by omega) (i+2) prev hit
    omega
  have qp : (17:ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨lo,hi,_⟩ := root_bounds (orbit hk hs _).2 (by linarith : (0:ℝ)<q) hit
  obtain ⟨lt,ee⟩ := predecessor y y0 ys hk hs prev hit lo hi
  have la : A<q := by omega
  let z := (q:ℝ)+1-r k (i+5)
  have zp : 0<z := by unfold z; linarith
  have ze : z*((q:ℝ)+2-z)=1 := by unfold z; nlinarith only [hit]
  have zq : z*((q:ℝ)+1)<1 := by
    nlinarith only [ze,mul_pos zp (show 0<1-z by unfold z; linarith)]
  have u : 3/4 < y k (i+2) := by
    apply lt_trans _ (y_late y y0 ys hk hs hq b1 i)
    rw [lt_div_iff₀ (by linarith : (0:ℝ)<q)]
    linarith
  have eq : (A:ℝ)=B*((q:ℝ)+1-A-z)*(1+y k (i+2)/C) := by
    apply last_eq bp cp (y_pos y y0 ys hk hs _) (X:=r k (i+5)) _ rfl
    rw [dA,ys k (i+3),ys k (i+2),dB,dC] at ee
    push_cast at ee
    exact ee
  obtain ⟨ea,eb⟩ := short_gap hq zp zq (by omega : q ≤ 3*C+3) cB ub la u
    (y_lt_one y y0 ys hk hs (i+1)) eq
  have ycases := y_cases y y0 ys hk hs hq b1 low high i dD
  apply deep_gap hq zp zq ze bound dC' _ ycases
  rw [ys k (i+1),dD,Int.cast_natCast] at eq
  exact earlier_eq cp dp (y_pos y y0 ys hk hs _) bp zp eq
    (by exact_mod_cast ea) (by exact_mod_cast eb)
end
end SykoraThin

namespace SykoraThin
open OMA.S_oeis_a233592 Sykora A233592Astra BlazysSieve

lemma obstruct {k q m j c : ℕ} (hk : 1≤k) (hs : ¬IsSquare k)
    (hc : 4*j < c) (le : c ≤ 5*j) (jp : 0 < j)
    (hq : 17 ≤ q) (mp : 4 ≤ m) (scale : c*(m+1) = j*(q+4))
    (rad : c^2*k = j^2*(q*(q+4)))
    (tail : ∃ N : ℕ, ∀ i ≥ N, b k i = (q:ℤ))
    (noM : ¬∃ M : ℕ, k*q=M^2*(q+4)) : False := by
  classical
  obtain ⟨first,b1,l,u⟩ := initial_bounds hc le jp hq mp scale rad
  obtain ⟨n,hn⟩ := tail
  have hh : ∃ i : ℕ, r k i ^ 2 = (q:ℝ)*(r k i+1) := by
    have per : ∃ p > 0, ∀ i ≥ n, b k (i+p) = b k i :=
      ⟨1,by decide,fun i hi => by rw [hn _ (by omega),hn _ hi]⟩
    have h := fixed_quad hk hs per
    dsimp only at h
    rw [hn _ le_rfl] at h
    push_cast at h
    exact ⟨n,by linarith⟩
  let N := Nat.find hh
  have hit : r k N ^ 2 = (q:ℝ)*(r k N+1) := Nat.find_spec hh
  have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have len : 5 ≤ N := by
    by_contra! short
    obtain ⟨lo,hi,_⟩ := root_bounds (orbit hk hs _).2 qp hit
    have dig : b k N = q := Int.floor_eq_iff.mpr (by push_cast; exact ⟨lo.le,hi⟩)
    have same : ∀ i, N ≤ i → r k i = r k N := by
      intro i h
      induction i, h using Nat.le_induction with
      | base => rfl
      | succ i _ ih =>
        change (b k i:ℝ)/(r k i-b k i) = r k N
        have bd : b k i = b k N := by unfold b; rw [ih]
        rw [ih,bd,dig,Int.cast_natCast]
        apply (div_eq_iff (sub_ne_zero.mpr lo.ne')).mpr
        nlinarith
    apply noM
    apply early_tail hk hs
    intro i hi
    unfold b
    rw [same i (by omega)]
    exact dig
  obtain ⟨i, e⟩ : ∃ i, N = i+5 := ⟨N-5,by omega⟩
  have prev := Nat.find_min hh (show i+4 < Nat.find hh by change i+4 < N; omega)
  rw [e] at hit
  let y (a : ℕ) (n : ℕ) : ℝ := Nat.rec (motive := fun _ => ℝ) (r a 0)
    (fun l z => (b a l : ℝ) / (b a l + z)) n
  have fy : y k 1 = (m:ℝ)/(m+r k 0) := by
    change (b k 0:ℝ)/(b k 0+r k 0) = _
    rw [first,Int.cast_natCast]
  rw [← fy] at l u
  exact terminal_gap y (fun _ => rfl) (fun _ _ => rfl) hk hs hq b1 l u i prev hit

lemma lower_bounds {q j c m : ℕ} (hj : 0<j) (hc : 4*j<c)
    (le : c≤5*j) (scale : c*(m+1)=j*(q+4)) (dv : c^2 ∣ 4*(q+4)) :
    17 ≤ q ∧ 4 ≤ m := by
  have h : 17 ≤ q := by
    have a := Nat.le_of_dvd (by omega : 0<4*(q+4)) dv
    by_cases hj1 : j=1
    · have e : c = 5 := by omega
      rw [e] at dv
      omega
    have nine : 9 ≤ c := by omega
    have := Nat.pow_le_pow_left nine 2
    omega
  refine ⟨h,?_⟩
  have e : j*(q+4) ≤ j*(5*(m+1)) := by
    rw [← scale]
    nlinarith only [Nat.mul_le_mul_right (m+1) le]
  have := Nat.le_of_mul_le_mul_left e hj
  omega

lemma no_integral_ratio {q j c m k : ℕ} (hj : 0<j) (hc : 4*j<c)
    (scale : c*(m+1) = j*(q+4)) (rad : c^2*k = j^2*(q*(q+4))) :
    ¬∃ M : ℕ, k*q=M^2*(q+4) := by
  rintro ⟨M,hM⟩
  have sq : (c*M)^2=(j*q)^2 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0<q+4 by omega)
    rw [mul_pow,mul_pow, mul_assoc (c^2),← hM,← mul_assoc,rad]
    ring
  have eq := (Nat.pow_left_inj (by decide : (2:ℕ)≠0)).mp sq
  have low : c*m<c*M := by nlinarith only [scale,hc,eq]
  have high : c*M<c*(m+1) := by nlinarith only [scale,hj,eq]
  have := Nat.lt_of_mul_lt_mul_left low
  have := Nat.lt_of_mul_lt_mul_left high
  omega
end SykoraThin

namespace SykoraThin
open OMA.S_oeis_a233592 Sykora A233592Astra BlazysSieve

private lemma cap_rational {q z : ℝ} (hq : 17 ≤ q) (hz : 0 < z)
    (ze : z*(q+2-z)=1) :
    ((q-3)/2)*(2-z)/(2+((q-3)/2)*z) < (2*q-5)/5 := by
  have h : 1 < z*(q+2) := by nlinarith [sq_pos_of_pos hz]
  have p : 0 < q-3 := by linarith
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [hz, mul_lt_mul_of_pos_left h (by linarith : 0 < q-5)]

private lemma late_cap (y : ℕ → ℕ → ℝ) (y0 : ∀ k, y k 0 = r k 0)
    (ys : ∀ k n, y k (n+1) = (b k n : ℝ) / (b k n + y k n))
    {k q : ℕ} (hk : 1 ≤ k) (hs : ¬ IsSquare k)
    (hq : 17 ≤ q) (b1 : (4:ℤ) ≤ b k 1) (i : ℕ)
    (prev : r k (i+4)^2 ≠ (q:ℝ)*(r k (i+4)+1))
    (hit : r k (i+5)^2 = (q:ℝ)*(r k (i+5)+1)) :
    5*b k 2 ≤ 2*(q:ℤ)-6 := by
  by_contra! bad
  let A := (b k (i+4)).toNat
  let B := (b k (i+3)).toNat
  let C := (b k (i+2)).toNat
  let D := (b k (i+1)).toNat
  have dA : b k (i+4) = (A:ℤ) := (Int.toNat_of_nonneg (digit_pos hk hs _).le).symm
  have dB : b k (i+3) = (B:ℤ) := (Int.toNat_of_nonneg (digit_pos hk hs _).le).symm
  have dC : b k (i+2) = (C:ℤ) := (Int.toNat_of_nonneg (digit_pos hk hs _).le).symm
  have dD : b k (i+1) = (D:ℤ) := (Int.toNat_of_nonneg (digit_pos hk hs _).le).symm
  have cB : C≤B := by
    have := digit_mono hk hs (show i+2 ≤ i+3 by omega)
    omega
  have Cbig : 2*q ≤ 5*C+5 := by
    have := digit_mono hk hs (show 2 ≤ i+2 by omega)
    omega
  have Dmin : 4 ≤ D := by
    have := digit_mono hk hs (show 1 ≤ i+1 by omega)
    omega
  have cp : (0:ℝ)<C := by exact_mod_cast (show 0<C by omega)
  have dp : (0:ℝ)<D := by exact_mod_cast (show 0<D by omega)
  have bp : (0:ℝ)<B := by exact_mod_cast (show 0<B by omega)
  have ub : 2*B+2 ≤ q := by
    have g : 2*b k (i+3)+2≤(q:ℤ) :=
      gap y y0 ys hk hs (by omega) (i+2) prev hit
    omega
  have qp : (17:ℝ) ≤ q := by exact_mod_cast hq
  obtain ⟨lo,hi,_⟩ := root_bounds (orbit hk hs _).2 (by linarith : (0:ℝ)<q) hit
  obtain ⟨lt,ee⟩ := predecessor y y0 ys hk hs prev hit lo hi
  have la : A<q := by omega
  let z := (q:ℝ)+1-r k (i+5)
  have zp : 0<z := by unfold z; linarith
  have ze : z*((q:ℝ)+2-z)=1 := by unfold z; nlinarith only [hit]
  have zq : z*((q:ℝ)+1)<1 := by
    nlinarith only [ze,mul_pos zp (show 0<1-z by unfold z; linarith)]
  have u : 3/4 < y k (i+2) := by
    have yd := y_pos y y0 ys hk hs (i+1)
    have yd' := y_lt_one y y0 ys hk hs i
    have d4 : (4:ℝ) ≤ D := by exact_mod_cast Dmin
    rw [ys k (i+1),dD,Int.cast_natCast,lt_div_iff₀ (by positivity)]
    linarith
  have eq : (A:ℝ)=B*((q:ℝ)+1-A-z)*(1+y k (i+2)/C) := by
    apply last_eq bp cp (y_pos y y0 ys hk hs _) (X:=r k (i+5)) _ rfl
    rw [dA,ys k (i+3),ys k (i+2),dB,dC] at ee
    push_cast at ee
    exact ee
  obtain ⟨ea,eb⟩ := short_gap hq zp zq (by omega : q ≤ 3*C+3) cB ub la u
    (y_lt_one y y0 ys hk hs (i+1)) eq
  rw [ys k (i+1),dD,Int.cast_natCast] at eq
  have yp := y_pos y y0 ys hk hs (i+1)
  have rel := earlier_eq cp dp yp bp zp eq (by exact_mod_cast ea) (by exact_mod_cast eb)
  have cap : (C:ℝ) < (2*q-5)/5 := by
    have pos : 0 < (C:ℝ)/D*y k (i+1) := by positivity
    linarith only [pos, rel, cap_rational qp zp ze]
  have lower : 2*(q:ℝ) ≤ 5*C+5 := by exact_mod_cast Cbig
  linarith only [cap, lower]

lemma second_cap {k q : ℕ} (hk : 1≤k) (hs : ¬IsSquare k) (hq : 17≤q)
    (b1 : (4:ℤ) ≤ b k 1) (tail : ∃ N : ℕ, ∀ i ≥ N, b k i = (q:ℤ))
    (noM : ¬∃ M : ℕ, k*q=M^2*(q+4)) : 5*b k 2 ≤ 2*(q:ℤ)-6 := by
  classical
  let N := Nat.find tail
  have eq : ∀ i ≥ N, b k i = (q:ℤ) := Nat.find_spec tail
  have len : 5 ≤ N := by
    by_contra! small
    exact noM (early_tail hk hs (fun i hi => eq i (by omega)))
  obtain ⟨i,e⟩ : ∃ i, N = i+5 := ⟨N-5, by omega⟩
  have fixed := fixed_quad hk hs (i:=N)
    ⟨1, by decide, fun j hj => (eq _ (by omega)).trans (eq _ hj).symm⟩
  dsimp only at fixed
  rw [eq N le_rfl] at fixed
  push_cast at fixed
  have hit : r k N ^ 2 = (q:ℝ)*(r k N+1) := by linarith
  rw [e] at hit
  have prev : r k (i+4)^2 ≠ (q:ℝ)*(r k (i+4)+1) := by
    intro h
    have qp : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
    obtain ⟨lo,hi,_⟩ := root_bounds (orbit hk hs _).2 qp h
    apply Nat.find_min tail (show i+4 < Nat.find tail by change i+4 < N; omega)
    intro j hj
    rcases hj.eq_or_lt with rfl|lt
    · exact Int.floor_eq_iff.mpr (by push_cast; exact ⟨lo.le,hi⟩)
    · exact eq j (by omega)
  let y (a : ℕ) (n : ℕ) : ℝ := Nat.rec (motive := fun _ => ℝ) (r a 0)
    (fun l z => (b a l : ℝ) / (b a l + z)) n
  exact late_cap y (fun _ => rfl) (fun _ _ => rfl) hk hs hq b1 i prev hit

end SykoraThin

namespace SykoraThin

open OMA.S_oeis_a233592

/-- For k one less than a square, the complete quotient stabilizes
at sqrt k + (L-1) after the two leading digits L-1. -/
lemma minus_one {k L q : ℕ} (hL : 1 < L) (hk : k+1 = L^2) (hq : q = 4*k) :
    ¬ ∃ N : ℕ, ∀ i ≥ N, b k i = (q : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, L = m+1 := ⟨L-1, by omega⟩
  have hm : 0 < m := by omega
  have poly : k = m^2 + 2*m := by nlinarith
  let s := r k 0
  have pos : 0 ≤ s := Real.sqrt_nonneg _
  have sq : s^2 = (m : ℝ)^2 + 2*m := by
    unfold s
    rw [r, Real.sq_sqrt (by positivity)]
    exact_mod_cast poly
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  have lo : (m : ℝ) < s := by nlinarith
  have hi : s < (m : ℝ) + 1 := by nlinarith
  have f0 : b k 0 = (m : ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    exact ⟨lo.le, hi⟩
  have step (i : ℕ) : r k (i + 1) = (b k i : ℝ) / (r k i - b k i) := rfl
  have r1 : r k 1 = (s + m) / 2 := by
    rw [step 0, f0]
    push_cast
    change (m : ℝ) / (s - m) = _
    rw [div_eq_iff (sub_ne_zero.mpr lo.ne')]
    nlinarith
  have f1 : b k 1 = (m : ℤ) := by
    apply Int.floor_eq_iff.mpr
    rw [r1]
    push_cast
    constructor <;> linarith
  have fixed (i : ℕ) (hr : r k i = s + m) : b k i = 2 * (m : ℤ) := by
    apply Int.floor_eq_iff.mpr
    rw [hr]
    push_cast
    constructor <;> linarith
  have tail (i : ℕ) : r k (i + 2) = s + m := by
    induction i with
    | zero =>
      rw [step 1, f1, r1]
      push_cast
      rw [div_eq_iff (by linarith : (s + m) / 2 - m ≠ 0)]
      nlinarith
    | succ i ih =>
      rw [show i.succ + 2 = (i + 2) + 1 by omega, step, fixed _ ih, ih]
      push_cast
      rw [div_eq_iff (by linarith : s + m - 2 * m ≠ 0)]
      nlinarith
  rintro ⟨N, hN⟩
  have bad := hN (N+2) (by omega)
  rw [fixed _ (tail N)] at bad
  omega

end SykoraThin

namespace SykoraThin
open OMA.S_oeis_a233592

/-- In the family q = L² − 4 the first two digits are L − 1 and L + 1.
The next quotient already exceeds (2q − 1)/5 once L ≥ 9. -/
lemma four_high {L q : ℕ} (hL : 9 ≤ L) (hq : q+4=L^2) :
    (4:ℤ) ≤ b q 1 ∧ (2:ℤ)*q-5 ≤ 5*b q 2 := by
  have hl : (9:ℝ) ≤ L := by exact_mod_cast hL
  have qe : (q:ℝ)+4 = (L:ℝ)^2 := by exact_mod_cast hq
  have p : 0 ≤ r q 0 := Real.sqrt_nonneg _
  have sq : (r q 0)^2 = (q:ℝ) := Real.sq_sqrt (by positivity)
  have lo : (L:ℝ)-1 < r q 0 := by nlinarith
  have hi : r q 0 < L := by nlinarith
  have b0 : ⌊r q 0⌋ = (L:ℤ)-1 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  have cross : (r q 1 - ((L:ℝ)+1))*(2*L-5) =
      6-((L:ℝ)-1)*(L-r q 0) := by
    have h : r q 1 = ((L:ℝ)-1)/(r q 0-(L-1)) := by
      conv_lhs => rw [r, b0]
      push_cast
      rfl
    have e := (div_eq_iff (by linarith : r q 0-((L:ℝ)-1) ≠ 0)).mp h.symm
    linear_combination -(r q 0 + L - 1) * e - r q 1 * sq - r q 1 * qe
  have fl : 0 < r q 1 - ((L:ℝ)+1) := by
    apply pos_of_mul_pos_left _ (by linarith : 0 ≤ 2*(L:ℝ)-5)
    rw [cross]
    nlinarith [mul_pos (show 0 < (L:ℝ)-r q 0 by linarith) (show 0 < r q 0+1 by linarith)]
  have fu : r q 1 - ((L:ℝ)+1) < 1 := by
    apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ 2*(L:ℝ)-5)
    rw [cross]
    nlinarith
  have b1 : ⌊r q 1⌋ = (L:ℤ)+1 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    constructor <;> linarith
  refine ⟨by unfold b; rw [b1]; omega, ?_⟩
  have fine : 2 < (L:ℝ)*(L-r q 0) := by nlinarith [sq_nonneg ((L:ℝ)-r q 0)]
  have frac : (r q 1 - ((L:ℝ)+1)) * (L*(2*L-5)) < 4*L+2 := by
    rw [mul_left_comm (r q 1 - ((L:ℝ)+1)), cross]
    nlinarith [mul_lt_mul_of_pos_left fine (show 0 < (L:ℝ)-1 by linarith)]
  have large : 2*(q:ℝ)-1 < 5*r q 2 := by
    have h : r q 2 = ((L:ℝ)+1)/(r q 1-(L+1)) := by
      rw [r, b1]
      push_cast
      rfl
    rw [h, ← mul_div_assoc]
    apply (lt_div_iff₀ fl).mpr
    apply lt_of_mul_lt_mul_right _ (by nlinarith : 0 ≤ (L:ℝ)*(2*L-5))
    have poly : (2*(q:ℝ)-1)*(4*L+2) < 5*(L+1)*(L*(2*L-5)) := by
      have qv : (q:ℝ) = (L:ℝ)^2-4 := by linarith
      rw [qv]
      nlinarith [pow_nonneg (show 0 ≤ (L:ℝ)-9 by linarith) 3, sq_nonneg ((L:ℝ)-9)]
    rw [mul_assoc]
    exact (mul_lt_mul_of_pos_left frac (show 0 < 2*(q:ℝ)-1 by nlinarith)).trans poly
  have e : 2*(q:ℝ)-6 < 5*⌊r q 2⌋ := by linarith [Int.lt_floor_add_one (r q 2)]
  unfold b
  have t : (2:ℤ)*q-6 < 5*⌊r q 2⌋ := by exact_mod_cast e
  omega

private lemma bound_step {q i : ℕ} {a : ℤ} {l u x y : ℝ}
    (h : l < r q i ∧ r q i < u) (al : (a:ℝ) < l) (au : u < (a:ℝ)+1)
    (xp : 0 < x) (yp : 0 < y) (hx : x*(u-a) ≤ a) (hy : (a:ℝ) ≤ y*(l-a)) :
    x < r q (i+1) ∧ r q (i+1) < y := by
  have b0 : ⌊r q i⌋ = a := Int.floor_eq_iff.mpr ⟨(al.trans h.1).le,h.2.trans au⟩
  rw [r, b0]
  have de : 0 < r q i - a := sub_pos.mpr (al.trans h.1)
  exact ⟨(lt_div_iff₀ de).mpr ((mul_lt_mul_of_pos_left (sub_lt_sub_right h.2 _) xp).trans_le hx),
    (div_lt_iff₀ de).mpr (hy.trans_lt (mul_lt_mul_of_pos_left (sub_lt_sub_right h.1 _) yp))⟩

private lemma four_32 : 100 < r 32 4 := by
  have h0 : 5.65685424 < r 32 0 ∧ r 32 0 < 5.65685426 := by
    have p : 0 ≤ r 32 0 := Real.sqrt_nonneg _
    have sq : (r 32 0)^2 = 32 := by rw [r, Real.sq_sqrt (by positivity)]; norm_num
    constructor <;> nlinarith
  have h1 : 7.612038 < r 32 1 ∧ r 32 1 < 7.61204 := by
    apply bound_step (a:=5) h0 <;> norm_num
  have h2 : 11.4371 < r 32 2 ∧ r 32 2 < 11.4373 := by
    apply bound_step (a:=7) h1 <;> norm_num
  have h3 : 25.15 < r 32 3 ∧ r 32 3 < 25.18 := by
    apply bound_step (a:=11) h2 <;> norm_num
  have h4 : 100 < r 32 4 ∧ r 32 4 < 180 := by
    apply bound_step (a:=25) h3 <;> norm_num
  exact h4.1

private lemma four_60 : 100 < r 60 4 := by
  have h0 : 7.74596669 < r 60 0 ∧ r 60 0 < 7.74596670 := by
    have p : 0 ≤ r 60 0 := Real.sqrt_nonneg _
    have sq : (r 60 0)^2 = 60 := by rw [r, Real.sq_sqrt (by positivity)]; norm_num
    constructor <;> nlinarith
  have h1 : 9.3837968 < r 60 1 ∧ r 60 1 < 9.3837971 := by
    apply bound_step (a:=7) h0 <;> norm_num
  have h2 : 23.44988 < r 60 2 ∧ r 60 2 < 23.44992 := by
    apply bound_step (a:=9) h1 <;> norm_num
  have h3 : 51.119 < r 60 3 ∧ r 60 3 < 51.126 := by
    apply bound_step (a:=23) h2 <;> norm_num
  have h4 : 100 < r 60 4 ∧ r 60 4 < 460 := by
    apply bound_step (a:=51) h3 <;> norm_num
  exact h4.1

private lemma four_45 (n : ℕ) : b 45 (2+n) = 16 := by
  have p : 0 ≤ r 45 0 := Real.sqrt_nonneg _
  have sq : (r 45 0)^2 = 45 := by rw [r, Real.sq_sqrt (by positivity)]; norm_num
  have h0 : 6 < r 45 0 ∧ r 45 0 < 6.75 := by constructor <;> nlinarith
  have b0 : ⌊r 45 0⌋ = 6 := by apply Int.floor_eq_iff.mpr; norm_num; constructor <;> linarith
  have r1 : r 45 1 = 4 + 2/3*r 45 0 := by
    conv_lhs => rw [r, b0]
    norm_num
    apply (div_eq_iff (by linarith : r 45 0-6 ≠ 0)).mpr
    nlinarith
  have b1 : ⌊r 45 1⌋ = 8 := by apply Int.floor_eq_iff.mpr; norm_num; constructor <;> linarith
  have r2 : r 45 2 = 2*r 45 1 := by
    rw [r, b1]
    norm_num
    apply (div_eq_iff (by linarith : r 45 1-8 ≠ 0)).mpr
    rw [r1]
    nlinarith
  have b2 : ⌊r 45 2⌋ = 16 := by apply Int.floor_eq_iff.mpr; norm_num; constructor <;> linarith
  have fix : r 45 2 ^ 2 = 16*(r 45 2 + 1) := by rw [r2, r1]; nlinarith
  have eq : r 45 (2+n) = r 45 2 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← Nat.add_assoc, r, ih, b2]
      norm_num
      apply (div_eq_iff (by linarith : r 45 2-16 ≠ 0)).mpr
      nlinarith
  unfold b
  rw [eq, b2]

lemma four_small {L q : ℕ} (hL : 6 ≤ L) (hu : L ≤ 8) (hq : q+4=L^2) :
    ¬∃ N : ℕ, ∀ i ≥ N, b q i = (q:ℤ) := by
  rintro ⟨N,hN⟩
  have hs : ¬ IsSquare q := by
    rintro ⟨a,e⟩
    rcases lt_or_ge a L with h|h
    · nlinarith [Nat.succ_le_iff.mpr h]
    · nlinarith
  have jump : 100 < r q 4 → False := by
    intro h
    have b4 : (100:ℤ) ≤ b q 4 := Int.le_floor.mpr (by norm_num; exact h.le)
    have bound := (Sykora.digit_mono (by nlinarith : 1 ≤ q) hs (show 4 ≤ N+4 by omega)).trans_eq
      (hN (N+4) (by omega))
    have : q ≤ 60 := by nlinarith
    omega
  interval_cases L
  · rw [show q = 32 by norm_num at hq; omega] at jump
    exact jump four_32
  · have tail := hN (2+N) (by omega)
    rw [show q = 45 by norm_num at hq; omega, four_45] at tail
    norm_num at tail
  · rw [show q = 60 by norm_num at hq; omega] at jump
    exact jump four_60

end SykoraThin

namespace SykoraThin
open OMA.S_oeis_a233592 Sykora A233592Astra BlazysSieve

lemma normal_form {k q m j c D s : ℕ} (hd : 2 ≤ D) (ns : ¬IsSquare D)
    (jp : 0 < j) (hc : 4*j < c) (mp : 0 < m)
    (rad : k=j^2*D) (fac : q*(q+4)=c^2*D)
    (scale : c*(m+1)=j*(q+4)) (div : c ∣ q+4)
    (se : s+2*j=c) (avoid : ¬ s ∣ c*m)
    (tail : ∃ N : ℕ, ∀ i ≥ N, b k i = (q:ℤ)) :
    1 ≤ k ∧ ¬IsSquare k ∧ (¬∃ M : ℕ, k*q=M^2*(q+4)) ∧
      ∃ B : ℕ, k+B=(m+1)^2 ∧ B*q=4*k ∧ 3 ≤ B ∧ 5*B < 4*(m+1) ∧
        c*B=4*j*(m+1) ∧ 5 ≤ m ∧ 17 ≤ q ∧ 5*b k 2 ≤ 2*(q:ℤ)-6 := by
  have cp : 0 < c := by omega
  have hk : 1 ≤ k := by rw [rad]; exact Nat.mul_pos (by positivity) (by omega)
  have hs : ¬IsSquare k := by
    rintro ⟨x,h⟩
    apply ns
    apply Rat.isSquare_natCast_iff.mp
    refine ⟨(x:ℚ)/j,?_⟩
    have nz : (j:ℚ)≠0 := by positivity
    field_simp
    exact_mod_cast (show D*j^2=x^2 by rw [mul_comm,←rad,h,pow_two x])
  have r : c^2*k = j^2*(q*(q+4)) := by rw [fac,rad]; ring
  have nm := no_integral_ratio jp hc scale r
  have dv : c^2 ∣ 4*(q+4) := by
    have dv1 := pow_dvd_pow_of_dvd div 2
    have dv2 : c^2 ∣ q*(q+4) := ⟨D,fac⟩
    rw [show (q+4)^2=q*(q+4)+4*(q+4) by ring] at dv1
    exact (Nat.dvd_add_iff_right dv2).mpr dv1
  have strict : 5*j < c := by
    by_contra! le
    obtain ⟨hq,hmp⟩ := lower_bounds jp hc le scale dv
    exact obstruct hk hs hc le jp hq hmp scale r tail nm
  have sq : (m+1)^2*q=k*(q+4) := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos cp 2)
    rw [← mul_assoc,← mul_pow,scale,← mul_assoc (c^2) k,r]
    ring
  have kl : k < (m+1)^2 := by
    by_contra! ge
    nlinarith only [Nat.mul_le_mul_right q ge,sq,hk]
  obtain ⟨B,KB⟩ := Nat.exists_eq_add_of_le kl.le
  have bp : 0 < B := by omega
  have bq : B*q=4*k := by rw [KB,add_mul] at sq; nlinarith only [sq]
  have bscale : c*B=4*j*(m+1) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < q+4 by omega)
    have e : B*(q+4)=4*(m+1)^2 := by
      rw [KB,mul_add,bq]
      ring
    rw [mul_assoc c,e]
    calc
      _ = 4*(m+1)*(c*(m+1)) := by ring
      _ = _ := by rw [scale]; ring
  have bound : 5*B < 4*(m+1) := by
    have u : j*(5*B) < j*(4*(m+1)) := by
      nlinarith only [Nat.mul_lt_mul_of_pos_right strict bp,bscale]
    exact Nat.lt_of_mul_lt_mul_left u
  have b3 : 3 ≤ B := by
    by_contra! bad
    rcases (show B=1 ∨ B=2 by omega) with h|h
    · subst B
      rw [one_mul] at bq
      exact minus_one (by omega : 1 < m+1) KB.symm bq tail
    · subst B
      apply avoid
      refine ⟨m+1,?_⟩
      nlinarith only [bscale,congrArg (fun t : ℕ => t*(m+1)) se]
  have m5 : 5 ≤ m := by
    by_contra! bad
    have b : B=3 := by omega
    rw [b] at bq
    interval_cases m <;> norm_num at KB <;> omega
  have hq : 17 ≤ q := by
    have e : j*(5*(m+1)) < j*(q+4) := by
      nlinarith only [scale,Nat.mul_lt_mul_of_pos_right strict (by omega : 0 < m+1)]
    have := Nat.lt_of_mul_lt_mul_left e
    omega
  have km : m^2 < k := by nlinarith only [bound,KB,mp]
  have lo : (4:ℤ) ≤ b k 1 := by
    apply le_trans _ (digit_mono hk hs (Nat.zero_le 1))
    apply Int.le_floor.mpr
    change (↑(4:ℤ):ℝ) ≤ Real.sqrt k
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    push_cast
    exact_mod_cast (show 4^2 ≤ k by nlinarith)
  exact ⟨hk,hs,nm,B,KB.symm,bq,b3,bound,bscale,m5,hq,second_cap hk hs hq lo tail nm⟩
end SykoraThin

namespace SykoraThin
open OMA.S_oeis_a233592 Sykora

lemma normalized_interval {L m c s B j q : ℕ}
    (hl : L=m+1) (cp : 0 < c) (bc : c*B=4*j*L)
    (se : s+2*j=c) (avoid : ¬ s ∣ c*m)
    (test : ∀ A : ℕ, 0 < A → A ≤ q →
      A * (s * (q + 2) - 2 * j) ≤ c * m * (q + 2) →
      A * (s * (q + 2) - 2 * j) ≤ c * m * (q + 1)) :
    ¬ (2*L-B) ∣ 2*L*(L-1) ∧
    ∀ A : ℕ, 0 < A → A ≤ q →
      A*((2*L-B)*(q+2)-B) ≤ 2*L*(L-1)*(q+2) →
      A*((2*L-B)*(q+2)-B) ≤ 2*L*(L-1)*(q+1) := by
  have lm : L-1=m := by omega
  have lp : 0 < 2*L := by omega
  have cs : c*(2*L-B)=2*L*s := by
    rw [Nat.mul_sub,bc,← se]
    exact Nat.sub_eq_of_eq_add (by ring)
  have cw : c*((2*L-B)*(q+2)-B) = 2*L*(s*(q+2)-2*j) := by
    rw [Nat.mul_sub,← mul_assoc,cs,bc,Nat.mul_sub]
    congr 1 <;> ring
  rw [lm]
  refine ⟨?_,?_⟩
  · intro h
    apply avoid
    apply Nat.dvd_of_mul_dvd_mul_left lp
    rw [← cs,show 2*L*(c*m)=c*(2*L*m) by ring]
    exact mul_dvd_mul_left c h
  intro A p u
  have eq (t : ℕ) :
      A*((2*L-B)*(q+2)-B) ≤ 2*L*m*t ↔ A*(s*(q+2)-2*j) ≤ c*m*t := by
    conv_lhs => rw [← mul_le_mul_iff_right₀ cp]
    conv_rhs => rw [← mul_le_mul_iff_right₀ lp]
    rw [mul_left_comm c A, cw]
    ring_nf
  rw [eq,eq]
  exact test A p u

lemma exclude_four {L k q B : ℕ} (hl : 6 ≤ L) (eq : k+B=L^2) (qb : B*q=4*k)
    (cap : 5*b k 2 ≤ 2*(q:ℤ)-6)
    (tail : ∃ N : ℕ, ∀ i ≥ N, b k i = (q:ℤ)) : B≠4 := by
  intro bad
  subst B
  obtain rfl : k=q := by omega
  rcases le_or_gt L 8 with lo|hi
  · exact four_small hl lo eq tail
  · have := (four_high hi eq).2
    omega

lemma first_digit {k m B : ℕ} (lt : 5*B < 4*(m+1)) (p : 0 < B)
    (eq : k+B=(m+1)^2) : b k 0=(m:ℤ) := by
  apply Int.floor_eq_iff.mpr
  change ((m:ℤ):ℝ) ≤ Real.sqrt k ∧ Real.sqrt k < ((m:ℤ):ℝ)+1
  push_cast
  rw [Real.le_sqrt (by positivity) (by positivity),Real.sqrt_lt (by positivity) (by positivity)]
  exact_mod_cast (show m^2 ≤ k ∧ k < (m+1)^2 by constructor <;> nlinarith)

lemma minimal_tail {k q : ℕ} (hk : 1 ≤ k) (hs : ¬IsSquare k)
    (noM : ¬∃ M : ℕ, k*q=M^2*(q+4)) (tail : ∃ N : ℕ, ∀ i ≥ N, b k i = (q:ℤ)) :
    ∃ n : ℕ, 5 ≤ n ∧ (∀ i ≥ n, b k i = (q:ℤ)) ∧ b k (n-1) < (q:ℤ) := by
  classical
  let n := Nat.find tail
  have h : ∀ i ≥ n, b k i = (q:ℤ) := Nat.find_spec tail
  have len : 5 ≤ n := by
    by_contra! bad
    exact noM (early_tail hk hs fun i hi => h i (by omega))
  refine ⟨n,len,h,?_⟩
  apply lt_of_le_of_ne ((digit_mono hk hs (show n-1≤n by omega)).trans_eq (h _ le_rfl))
  intro e
  apply Nat.find_min tail (show n-1 < Nat.find tail by change n-1 < n; omega)
  intro i hi
  rcases eq_or_lt_of_le hi with rfl|h'
  · exact e
  exact h i (by omega)
end SykoraThin

namespace SykoraThin
open OMA.S_oeis_a233592 Sykora

lemma digit_window {k L : ℕ} (hk : 1 ≤ k) (hs : ¬IsSquare k) (hp : 1 < L)
    (dig : b k 0=(L:ℤ)-1) :
    (k:ℤ)*(b k 1)^2 ≤ ((L:ℤ)-1)^2*(b k 1+1)^2 ∧
    ((L:ℤ)-1)^2*(b k 1+2)^2 < (k:ℤ)*(b k 1+1)^2 := by
  have m : (0:ℝ)<L-1 := by exact_mod_cast (show (0:ℤ)<L-1 by omega)
  have f : (0:ℝ)<b k 1 := by exact_mod_cast digit_pos hk hs _
  have x : 0 < r k 0 := lt_of_lt_of_le zero_lt_one (orbit hk hs 0).2
  have e : 0 < r k 0-((L:ℝ)-1) := by
    have := sub_pos.mpr (lt_of_le_of_ne (Int.floor_le (r k 0)) ((orbit hk hs 0).1.ne_int _).symm)
    change 0 < r k 0 - b k 0 at this
    rw [dig] at this
    push_cast at this
    exact this
  have r1 : r k 1=((L:ℝ)-1)/(r k 0-((L:ℝ)-1)) := by
    change (b k 0:ℝ)/(r k 0-b k 0) = _
    rw [dig]; push_cast; rfl
  have down : (b k 1:ℝ) ≤ r k 1 := Int.floor_le _
  have up : r k 1 < (b k 1:ℝ)+1 := Int.lt_floor_add_one _
  rw [r1,le_div_iff₀ e] at down
  rw [r1,div_lt_iff₀ e] at up
  have sq : r k 0 ^ 2=(k:ℝ) := Real.sq_sqrt (by positivity)
  have lower : r k 0 * b k 1 ≤ ((L:ℝ)-1)*(b k 1+1) := by linarith
  have upper : ((L:ℝ)-1)*(b k 1+2) < r k 0 * (b k 1+1) := by linarith
  have lo := pow_le_pow_left₀ (by positivity) lower 2
  have hi := pow_lt_pow_left₀ upper (by positivity) (by decide : (2:ℕ)≠0)
  rw [mul_pow,mul_pow,sq] at lo hi
  exact_mod_cast And.intro lo hi
end SykoraThin

namespace SykoraThin
open OMA.S_oeis_a233592 Sykora

/-- A square scaling gives two linear equations on the integer continuants
of the prefix immediately before a constant tail. -/
lemma scaled_prefix {k q L n : ℕ} (hk : 1 ≤ k) (hs : ¬IsSquare k)
    (hp : 0<q) (sc : L^2*q=k*(q+4)) (tail : ∀ i ≥ n, b k i = (q:ℤ)) :
    let M := (fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) (b k) n
    (q:ℤ)*(L*M.2.2.1-M.1)=2*M.2.1 ∧ 2*M.1-M.2.1=(L:ℤ)*M.2.2.2 := by
  intro M
  let x := r k n
  let y := r k 0
  have fx := fixed_quad hk hs (i:=n)
    ⟨1, by decide, fun i hi => (tail _ (by omega)).trans (tail _ hi).symm⟩
  dsimp only at fx
  rw [tail n le_rfl] at fx
  push_cast at fx
  have hit : x^2 = (q:ℝ)*(x+1) := by unfold x; linarith
  have sq : y^2 = (k:ℝ) := Real.sq_sqrt (by positivity)
  have scale : (L:ℝ)^2*q = (k:ℝ)*(q+4) := by exact_mod_cast sc
  have link : y*(x+2) = (L:ℝ)*x := by
    have qp : 0 < (q:ℝ) := by exact_mod_cast hp
    have xp : 0 < x := qp.trans (A233592Astra.root_bounds (orbit hk hs n).2 qp hit).1
    have yp : 0 < y := zero_lt_one.trans_le (orbit hk hs 0).2
    have eq : (y*(x+2))^2 = ((L:ℝ)*x)^2 := by
      rw [mul_pow, mul_pow, sq]
      linear_combination ((k:ℝ)-L^2)*hit - (x+1)*scale
    apply mul_right_cancel₀ (ne_of_gt (show 0 < y*(x+2)+(L:ℝ)*x by positivity))
    linear_combination eq
  let A := M.1
  let B := M.2.1
  let C := M.2.2.1
  let D := M.2.2.2
  have pref : y*((C:ℝ)*x+D) = (A:ℝ)*x+B := prefix_rel hk hs n
  let a : ℤ := q*(L*C-A)-2*B
  let d : ℤ := L*D-(2*A-B)
  have rel : ((a+d:ℤ):ℝ)*x+(a:ℝ) = 0 := by
    dsimp only [a,d]
    push_cast
    linear_combination (x+2)*pref - ((C:ℝ)*x+D)*link - ((L:ℝ)*C-A)*hit
  have ad : a+d=0 := by
    by_contra h
    apply (orbit hk hs n).1.ne_rat (-(a:ℚ)/(a+d:ℤ))
    push_cast
    apply (eq_div_iff (by exact_mod_cast h : (a:ℝ)+d ≠ 0)).mpr
    push_cast at rel
    change x*((a:ℝ)+d) = -(a:ℝ)
    linarith only [rel]
  rw [ad, Int.cast_zero, zero_mul, zero_add] at rel
  have az : a = 0 := by exact_mod_cast rel
  have dz : d = 0 := by simpa [az] using ad
  exact ⟨sub_eq_zero.mp az, (sub_eq_zero.mp dz).symm⟩

end SykoraThin

namespace SykoraThin

lemma word_div {w : ℕ → ℤ} {n : ℕ} {L q : ℤ} (hn : 1 ≤ n) (first : w 0 = L-1) :
    let M := (fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) w n
    q*(L*M.2.2.1-M.1) = 2*M.2.1 → 2*M.1-M.2.1 = L*M.2.2.2 →
    (L-1) ∣ M.2.2.2 ∧ (L-1) ∣ q*M.2.2.1 := by
  let P := Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))
  have row (i : ℕ) : (L-1) ∣ (P (i+1)).1 ∧ (L-1) ∣ (P (i+1)).2.1 := by
    induction i with
    | zero => simp [P, first]
    | succ i ih =>
      have dh := dvd_mul_of_dvd_left ih.1 (w (i+1))
      exact ⟨dvd_add dh ih.2, dh⟩
  intro M hq hd
  have ab : (L-1) ∣ M.1 ∧ (L-1) ∣ M.2.1 := by
    change (L-1) ∣ (P n).1 ∧ (L-1) ∣ (P n).2.1
    simpa only [Nat.sub_add_cancel hn] using row (n-1)
  have cancel (z : ℤ) (hz : (L-1) ∣ L*z) : (L-1) ∣ z := by
    simpa only [sub_mul, one_mul, sub_sub_cancel] using
      dvd_sub hz (dvd_mul_right (L-1) z)
  constructor
  · apply cancel
    rw [← hd]
    exact dvd_sub (dvd_mul_of_dvd_right ab.1 _) ab.2
  · apply cancel
    rw [show L*(q*M.2.2.1) = q*M.1 + 2*M.2.1 by linear_combination hq]
    exact dvd_add (dvd_mul_of_dvd_right ab.1 _) (dvd_mul_of_dvd_right ab.2 _)

end SykoraThin

namespace SykoraThin

lemma word_div_more {w : ℕ → ℤ} {n : ℕ} {L q : ℤ} (hn : 1 ≤ n) (first : w 0 = L-1)
    (pos : ∀ i < n, 0 < w i) :
    let M := (fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) w n
    q*(L*M.2.2.1-M.1) = 2*M.2.1 → 2*M.1-M.2.1 = L*M.2.2.2 →
    (L-1) ∣ q * ∏ i ∈ Finset.Ico 1 n, w i ∧
    w (n-1) ∣ 2*q*L * ∏ i ∈ Finset.range (n-1), w i := by
  let P := Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))
  have row (i : ℕ) : (L-1) ∣ (P (i+1)).1 ∧ (L-1) ∣ (P (i+1)).2.1 := by
    induction i with
    | zero => simp [P, first]
    | succ i ih =>
      have dh := dvd_mul_of_dvd_left ih.1 (w (i+1))
      exact ⟨dvd_add dh ih.2, dh⟩
  have det (i : ℕ) : (∏ j ∈ Finset.range i, w j) =
      (-1 : ℤ)^i * ((P i).1 * (P i).2.2.2 - (P i).2.1 * (P i).2.2.1) := by
    induction i with
    | zero => simp [P]
    | succ i ih =>
      rw [Finset.prod_range_succ, ih, pow_succ]
      change _ = _ * (((P i).1*w i + (P i).2.1) * ((P i).2.2.1*w i) -
        ((P i).1*w i) * ((P i).2.2.1*w i + (P i).2.2.2))
      ring
  intro M hq hd
  have get (d t : ℤ) (mult : d*d ∣ t*(M.1*M.2.2.2 - M.2.1*M.2.2.1)) :
      d*d ∣ t * ∏ i ∈ Finset.range n, w i := by
    rw [det n, mul_left_comm]
    exact dvd_mul_of_dvd_right mult _
  constructor
  · have ab : (L-1) ∣ M.1 ∧ (L-1) ∣ M.2.1 := by
      change (L-1) ∣ (P n).1 ∧ (L-1) ∣ (P n).2.1
      simpa only [Nat.sub_add_cancel hn] using row (n-1)
    obtain ⟨hD, hC⟩ := word_div hn first hq hd
    have dv := get (L-1) q (by
      rw [mul_sub q, mul_left_comm q M.2.1, ← mul_assoc q M.1]
      exact dvd_sub (mul_dvd_mul (dvd_mul_of_dvd_right ab.1 q) hD)
        (mul_dvd_mul ab.2 hC))
    rw [Finset.prod_range_eq_mul_Ico w hn, first, mul_left_comm] at dv
    exact (mul_dvd_mul_iff_left (first ▸ (pos 0 hn).ne' : L-1 ≠ 0)).mp dv
  · let u := w (n-1)
    have last (i : ℕ) : w i ∣ (P (i+1)).2.1 ∧ w i ∣ (P (i+1)).2.2.2 :=
      ⟨dvd_mul_left _ _, dvd_mul_left _ _⟩
    have bd : u ∣ M.2.1 ∧ u ∣ M.2.2.2 := by
      change u ∣ (P n).2.1 ∧ u ∣ (P n).2.2.2
      simpa only [Nat.sub_add_cancel hn] using last (n-1)
    have hA : u ∣ 2*M.1 := by
      rw [show 2*M.1 = L*M.2.2.2 + M.2.1 by linarith only [hd]]
      exact dvd_add (dvd_mul_of_dvd_right bd.2 L) bd.1
    have hC : u ∣ 2*q*L*M.2.2.1 := by
      rw [show 2*q*L*M.2.2.1 = q*(2*M.1) + 4*M.2.1 by linear_combination 2 * hq]
      exact dvd_add (dvd_mul_of_dvd_right hA q) (dvd_mul_of_dvd_right bd.1 4)
    have dv := get u (2*q*L) (by
      rw [show 2*q*L*(M.1*M.2.2.2 - M.2.1*M.2.2.1) =
        q*L*(2*M.1)*M.2.2.2 - M.2.1*(2*q*L*M.2.2.1) by ring]
      exact dvd_sub (mul_dvd_mul (dvd_mul_of_dvd_right hA _) bd.2) (mul_dvd_mul bd.1 hC))
    have prod : (∏ i ∈ Finset.range n, w i) = u * ∏ i ∈ Finset.range (n-1), w i := by
      simpa only [Nat.sub_add_cancel hn, mul_comm] using Finset.prod_range_succ w (n-1)
    rw [prod, mul_left_comm] at dv
    exact (mul_dvd_mul_iff_left (pos (n-1) (by omega)).ne').mp dv

end SykoraThin

namespace SykoraThin
open OMA.S_oeis_a233592

/-- When the distance B below L² is small, the next digit is determined by
the integer part of B/2. -/
lemma near_square {k L B : ℕ} (hl : 6 ≤ L) (hb : 3 ≤ B) (eq : k+B=L^2)
    (sm : B^2 ≤ L) (h0 : b k 0=(L:ℤ)-1) :
    b k 1=(L:ℤ)-1+↑(B/2 : ℕ) := by
  let x := r k 0
  let t := (L:ℝ)-x
  have lp : (6:ℝ) ≤ L := by exact_mod_cast hl
  have bp : (3:ℝ) ≤ B := by exact_mod_cast hb
  have bs : (B:ℝ)^2 ≤ L := by exact_mod_cast sm
  have sq : x^2+(B:ℝ) = (L:ℝ)^2 := by
    rw [show x^2 = (k:ℝ) from Real.sq_sqrt (by positivity)]
    exact_mod_cast eq
  have xp : 0 ≤ x := Real.sqrt_nonneg _
  have tp : 0 < t := by unfold t; nlinarith
  have tu : t < 1 := by unfold t; nlinarith
  have et : t*((L:ℝ)+x) = B := by unfold t; nlinarith
  have bt : (B:ℝ)*t ≤ 1 := by
    apply le_of_mul_le_mul_left _ (show 0 < (L:ℝ) by linarith)
    have le : (L:ℝ)*t ≤ B := by nlinarith [mul_nonneg tp.le xp]
    nlinarith only [bs, mul_le_mul_of_nonneg_left le (show 0 ≤ (B:ℝ) by linarith)]
  have id : 2*((L:ℝ)-1)*t = B+t^2-2*t := by unfold t; nlinarith
  have bounds : (B:ℝ)/2 ≤ ((L:ℝ)-1)*t/(1-t) ∧
      ((L:ℝ)-1)*t/(1-t) < ((B:ℝ)+1)/2 := by
    constructor
    · rw [le_div_iff₀ (sub_pos.mpr tu)]
      nlinarith only [id, sq_nonneg t,
        mul_nonneg (show 0 ≤ (B:ℝ)-2 by linarith) tp.le]
    · rw [div_lt_iff₀ (sub_pos.mpr tu)]
      nlinarith only [id, bt, mul_pos tp (sub_pos.mpr tu)]
  have val : r k 1 = (L:ℝ)-1+((L:ℝ)-1)*t/(1-t) := by
    change (b k 0:ℝ)/(x-b k 0) = _
    rw [h0, Int.cast_sub, Int.cast_natCast, Int.cast_one, show x-((L:ℝ)-1)=1-t by
      unfold t; ring]
    field_simp [ne_of_gt (sub_pos.mpr tu)]
    ring
  have low : 2*((B/2 : ℕ):ℝ) ≤ B := by exact_mod_cast (show 2*(B/2) ≤ B by omega)
  have high : (B:ℝ) ≤ 2*((B/2 : ℕ):ℝ)+1 := by exact_mod_cast (show B ≤ 2*(B/2)+1 by omega)
  apply Int.floor_eq_iff.mpr
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  rw [val]
  constructor <;> linarith [bounds.1,bounds.2]

end SykoraThin

namespace OMA.R_oeis_a233592_R3_H1_R1
open SykoraThin OMA.S_oeis_a233592 Sykora

/-- For deficits at most the square root of L, the second digit is explicit. -/
def H1 : Prop :=
  ∀ (L B k q n : ℕ) (w : ℕ → ℤ),
    6 ≤ L → 3 ≤ B → B ≠ 4 → 5*B < 4*L → B^2 ≤ L →
    k+B=L^2 → B*q=4*k → 17 ≤ q →
    ¬ (2*L-B) ∣ 2*L*(L-1) →
    (∀ a : ℕ, 0 < a → a ≤ q →
      a*((2*L-B)*(q+2)-B) ≤ 2*L*(L-1)*(q+2) →
      a*((2*L-B)*(q+2)-B) ≤ 2*L*(L-1)*(q+1)) →
    5 ≤ n → w 0=(L:ℤ)-1 → Monotone w → w (n-1) < (q:ℤ) →
    w 1=(L:ℤ)-1+↑(B/2 : ℕ) →
    5*w 2 ≤ 2*(q:ℤ)-6 →
    let M := (fun (u : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
      (fun i P => (P.1*u i+P.2.1, P.1*u i, P.2.2.1*u i+P.2.2.2, P.2.2.1*u i))) w n
    (q:ℤ)*(L*M.2.2.1-M.1)=2*M.2.1 →
    2*M.1-M.2.1=(L:ℤ)*M.2.2.2 →
    ((L:ℤ)-1) ∣ M.2.2.2 → ((L:ℤ)-1) ∣ (q:ℤ)*M.2.2.1 →
    ((L:ℤ)-1) ∣ (q:ℤ) * ∏ i ∈ Finset.Ico 1 n, w i →
    w (n-1) ∣ 2*(q:ℤ)*L * ∏ i ∈ Finset.range (n-1), w i → False

/-- For larger deficits, integer inequalities locate the second digit. -/
def H2 : Prop :=
  ∀ (L B k q n : ℕ) (w : ℕ → ℤ),
    6 ≤ L → 3 ≤ B → B ≠ 4 → 5*B < 4*L → L < B^2 →
    k+B=L^2 → B*q=4*k → 17 ≤ q →
    ¬ (2*L-B) ∣ 2*L*(L-1) →
    (∀ a : ℕ, 0 < a → a ≤ q →
      a*((2*L-B)*(q+2)-B) ≤ 2*L*(L-1)*(q+2) →
      a*((2*L-B)*(q+2)-B) ≤ 2*L*(L-1)*(q+1)) →
    5 ≤ n → w 0=(L:ℤ)-1 → Monotone w → w (n-1) < (q:ℤ) →
    (k:ℤ)*(w 1)^2 ≤ ((L:ℤ)-1)^2*(w 1+1)^2 →
    ((L:ℤ)-1)^2*(w 1+2)^2 < (k:ℤ)*(w 1+1)^2 →
    5*w 2 ≤ 2*(q:ℤ)-6 →
    let M := (fun (u : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
      (fun i P => (P.1*u i+P.2.1, P.1*u i, P.2.2.1*u i+P.2.2.2, P.2.2.1*u i))) w n
    (q:ℤ)*(L*M.2.2.1-M.1)=2*M.2.1 →
    2*M.1-M.2.1=(L:ℤ)*M.2.2.2 →
    ((L:ℤ)-1) ∣ M.2.2.2 → ((L:ℤ)-1) ∣ (q:ℤ)*M.2.2.1 →
    ((L:ℤ)-1) ∣ (q:ℤ) * ∏ i ∈ Finset.Ico 1 n, w i →
    w (n-1) ∣ 2*(q:ℤ)*L * ∏ i ∈ Finset.range (n-1), w i → False

theorem main : H1 → H2 → OMA.R_oeis_a233592_R3.H1 := by
  intro near far q c j D m s hd ns jp _jc _cop fac _cq mp _lo _hi rel avoid test div se hc tail
  have scale : c*(m+1)=j*(q+4) := by nlinarith only [rel,se]
  let k := j^2*D
  obtain ⟨hk,hs,noM,B,eq,bq,b3,bl,bc,m5,hq,cap⟩ :=
    normal_form hd ns jp hc mp (rfl : k=j^2*D) fac scale div se avoid tail
  let L := m+1
  have hl : 6 ≤ L := by dsimp only [L]; omega
  have b4 := exclude_four hl eq bq cap tail
  obtain ⟨nd,interval⟩ := normalized_interval (rfl : L=m+1) (by omega : 0<c) bc se avoid test
  obtain ⟨n,hn,rest,last⟩ := minimal_tail hk hs noM tail
  have h0 : b k 0=(L:ℤ)-1 := by
    rw [first_digit bl (by omega : 0<B) eq]
    simp [L]
  have sc : L^2*q=k*(q+4) := by
    rw [show L^2=k+B from eq.symm,add_mul,bq]; ring
  obtain ⟨e1,e2⟩ := scaled_prefix hk hs (by omega : 0<q) sc rest
  obtain ⟨d1,d2⟩ := word_div (by omega : 1≤n) h0 e1 e2
  obtain ⟨e3,e4⟩ := word_div_more (by omega : 1≤n) h0 (fun i _ => digit_pos hk hs i) e1 e2
  rcases le_or_gt (B^2) L with small|large
  · have d := near_square hl b3 eq small h0
    exact near L B k q n (b k) hl b3 b4 bl small eq bq hq nd interval hn h0
      (digit_mono hk hs) last d cap e1 e2 d1 d2 e3 e4
  · obtain ⟨lo,hi⟩ := digit_window hk hs (by omega : 1<L) h0
    exact far L B k q n (b k) hl b3 b4 bl large eq bq hq nd interval hn h0
      (digit_mono hk hs) last lo hi cap e1 e2 d1 d2 e3 e4

end OMA.R_oeis_a233592_R3_H1_R1
