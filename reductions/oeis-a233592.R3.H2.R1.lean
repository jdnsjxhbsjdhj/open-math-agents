import OMAReductions.R_oeis_a233592_R3
import Mathlib

/-!
# A233592, the case of a split denominator

Reduction oeis-a233592.R3.H2.R1. Credit: @MonMothma1ABY.
Stanislav Sykora's conjecture appears in https://oeis.org/A233592.
Sudharsan Rajendiran provided the Lean statement in #87575.
This uses #363048 and its conjugate argument from @SNHazelMak (#334496).
The short-prefix arguments are adapted from @Mapika (#124488).
See also @lania980's terminal scaling in #188811. The four-digit
estimates developed for the sibling case (#365030) are included here
so the two reductions depend only on their common parent.

Suppose the reduced scale c divides neither q nor q+4.
Remove a common factor C dividing 4. The remaining denominator splits
as w*t with w,t coprime, q=Cw²A and q+4=Ct²B. Looking back four
places before the first constant tail gives s>3j. In particular,
the positive offsets a and d in tm+a=jwA and wm+d=jtB satisfy
td<5wa, and each is coprime to the corresponding modulus.

Let (P,R; Q,S) be the matrix of the prefix, of length n ≥ 5.
The quadratic terminal equation diagonalizes over the integers.
Writing P=jp, S=wz, 2Q−S=tY, and Δ=PS−RQ, we get

    2Δ = jwt (Bz²−AY²) = cj (p²−ABQ²).

The determinant also gives a divisibility test at each endpoint.
The two remaining questions use only integers and the first n digits
of a monotone word. The length is unbounded. The norms are positive
for even n and negative for odd n. Both cases remain open.
-/

namespace SykoraSplitAux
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

end SykoraSplitAux

namespace SykoraSplitAux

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

end SykoraSplitAux

namespace SykoraSplitAux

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

end SykoraSplitAux

namespace SykoraSplitAux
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
end SykoraSplitAux

namespace SykoraSplitAux
open OMA.S_oeis_a233592 Sykora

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
end SykoraSplitAux

namespace SykoraSplitAux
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
end SykoraSplitAux

namespace SykoraSplit

open OMA.S_oeis_a233592

lemma initial_split {k q m j c s : ℕ} (hc : s < c) (sj : 2*j < s) (le : s ≤ 3*j) (jp : 0 < j)
    (hq : 17 ≤ q) (mp : 4 ≤ m) (scale : c*m+s = j*(q+2))
    (rad : c^2*k = j^2*(q*(q+4))) :
    b k 0 = (m : ℤ) ∧ (q : ℤ) ≤ 3*b k 1 + 3 ∧
    3/7 < (m : ℝ)/(m + r k 0) ∧
    (m : ℝ)/(m + r k 0) < 1/2 - 1/(3*((q : ℝ)+4)) := by
  have step : (c : ℝ) * m + s = j * ((q : ℝ) + 2) := by exact_mod_cast scale
  have jpos : (0 : ℝ) < j := by exact_mod_cast jp
  have qlo : (17 : ℝ) ≤ q := by exact_mod_cast hq
  have mlo : (4 : ℝ) ≤ m := by exact_mod_cast mp
  have slo : 2*(j : ℝ) < s := by exact_mod_cast sj
  have shi : (s : ℝ) ≤ 3*j := by exact_mod_cast le
  have sc : (s : ℝ) < c := by exact_mod_cast hc
  have cpos : (0 : ℝ) < c := by linarith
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
  have gap_lo : 4/3 * (j : ℝ) < c * (r k 0 - m) := by
    linarith [(lt_div_iff₀ jpos).mp vlo]
  have gap_hi : (c : ℝ) * (r k 0 - m) < s := by
    linarith [(div_lt_iff₀ jpos).mp vhi]
  have lo : (m : ℝ) < r k 0 := by
    apply lt_of_mul_lt_mul_left _ cpos.le
    linarith
  have hi : r k 0 < (m : ℝ) + 1 := by
    apply lt_of_mul_lt_mul_left _ cpos.le
    linarith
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
    have lower : ((q : ℝ) - 1) / 3 < r k 1 := by
      rw [step1, lt_div_iff₀ (sub_pos.mpr lo)]
      apply lt_of_mul_lt_mul_left _ cpos.le
      have gap : (c : ℝ) * (r k 0 - m) < 3*j := gap_hi.trans_le shi
      linarith [mul_lt_mul_of_pos_left gap (show 0 < (q : ℝ) - 1 by linarith)]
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
    apply lt_of_mul_lt_mul_left _ cpos.le
    linarith [mul_lt_mul_of_pos_right gap_lo (by positivity : 0 < (q : ℝ) + 4)]

end SykoraSplit

namespace SykoraSplit
open SykoraSplitAux OMA.S_oeis_a233592 Sykora A233592Astra BlazysSieve

lemma split_small : ∀ q < 17, ∀ c < 18, 1 ≤ c →
    c^2 ∣ q*(q+4) → c ∣ q ∨ c ∣ q+4 := by
  decide +kernel

lemma excludes_ratio {k q c j : ℕ} (_hc : 0 < c) (cp : c.Coprime j)
    (rad : c^2*k=j^2*(q*(q+4))) (nq : ¬ c ∣ q) :
    ¬ ∃ M : ℕ, k*q=M^2*(q+4) := by
  rintro ⟨M,hM⟩
  have sq : (c*M)^2=(j*q)^2 := by
    apply Nat.eq_of_mul_eq_mul_right (show 0<q+4 by omega)
    rw [mul_pow,mul_pow, mul_assoc (c^2),← hM,← mul_assoc,rad]
    ring
  have eq := (Nat.pow_left_inj (by decide : (2:ℕ)≠0)).mp sq
  exact nq (cp.dvd_of_dvd_mul_left ⟨M,eq.symm⟩)

lemma composite_gap {q j c D m s : ℕ}
    (jp : 0 < j) (cp : c.Coprime j)
    (fac : q*(q+4) = c^2*D)
    (rel : c*m+s=j*(q+2))
    (sl : 2*j < s) (nu : ¬ c ∣ q+4) :
    3*j < s ∨ 3 ≤ j := by
  have two : s+2*j+c*m=j*(q+4) := by nlinarith only [rel]
  have ne : ¬ c ∣ s+2*j := by
    intro d
    apply nu
    apply cp.dvd_of_dvd_mul_left
    rw [← two]
    exact dvd_add d (dvd_mul_right _ _)
  have e : s-2*j+c*m=j*q := by
    have e' : 2*j+(s-2*j)=s := Nat.add_sub_of_le sl.le
    nlinarith only [rel,e']
  have db : c ∣ (s-2*j)*(s+2*j) := by
    have h : c ∣ j*q*(j*(q+4)) := by
      rw [show j*q*(j*(q+4))=j^2*(q*(q+4)) by ring,fac,pow_two c,mul_assoc c]
      exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have p := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right (dvd_mul_right c m) (j*q))).mpr
      (show c ∣ j*q*(s+2*j)+j*q*(c*m) by rw [←mul_add,two]; exact h)
    rw [← e,add_mul] at p
    exact (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left (dvd_mul_right c m) _)).mpr p
  by_contra! bad
  have cop : c.Coprime (s-2*j) := by
    rcases (show s-2*j=1 ∨ s-2*j=j by omega) with p|p
    · rw [p]; exact Nat.coprime_one_right _
    · rw [p]; exact cp
  exact ne (cop.dvd_of_dvd_mul_left db)
end SykoraSplit

namespace SykoraSplit
open SykoraSplitAux OMA.S_oeis_a233592 Sykora A233592Astra BlazysSieve

/-- In the split case the offset must exceed three times the numerator.
Otherwise the previous four digits force an impossible conjugate. -/
lemma third_gap {q c j D k m s : ℕ}
    (hk : 1 ≤ k) (hs : ¬IsSquare k) (hd : 2 ≤ D) (kj : k=j^2*D)
    (jp : 0 < j) (cp : c.Coprime j) (hq : 17 ≤ q)
    (fac : q*(q+4)=c^2*D) (rel : c*m+s=j*(q+2))
    (sl : 2*j < s) (su : s < c) (nu : ¬ c ∣ q+4)
    (tail : ∃ N : ℕ, ∀ i ≥ N, b k i = (q:ℤ))
    (noM : ¬∃ M : ℕ, k*q=M^2*(q+4)) : 3*j < s := by
  by_contra! le
  have j3 := (composite_gap jp cp fac rel sl nu).resolve_left (not_lt.mpr le)
  have rad : c^2*k=j^2*(q*(q+4)) := by rw [fac,kj]; ring
  have mp : 4 ≤ m := by
    by_contra! bad
    have kl : 18 ≤ k := by
      rw [kj]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left j3 2) hd
    have u : j*(q+2)<4*c := by
      nlinarith only [rel,su,Nat.mul_le_mul_left c (show m ≤ 3 by omega)]
    have sq := Nat.pow_lt_pow_left u (by decide : (2:ℕ)≠0)
    have eq : (j*(q+2))^2 = c^2*k+4*j^2 := by rw [rad]; ring
    nlinarith only [eq,sq,Nat.mul_le_mul_left (c^2) kl,Nat.zero_le (j^2)]
  obtain ⟨first,b1,l,u⟩ := initial_split su sl le jp hq mp rel rad
  obtain ⟨N,len,hn,last⟩ := minimal_tail hk hs noM tail
  obtain ⟨i,rfl⟩ : ∃ i, N=i+5 := ⟨N-5,by omega⟩
  have per : ∃ p > 0, ∀ i' ≥ i+5, b k (i'+p) = b k i' :=
    ⟨1,by decide,fun a ha => by rw [hn _ (by omega),hn _ ha]⟩
  have h := fixed_quad hk hs per
  dsimp only at h
  rw [hn _ le_rfl] at h
  push_cast at h
  have hit : r k (i+5)^2=(q:ℝ)*(r k (i+5)+1) := by linarith
  have prev : r k (i+4)^2 ≠ (q:ℝ)*(r k (i+4)+1) := by
    intro he
    obtain ⟨lo,hi,_⟩ := root_bounds (orbit hk hs _).2
      (by exact_mod_cast (by omega : 0<q) : (0:ℝ)<q) he
    have bd : b k (i+4) = q := Int.floor_eq_iff.mpr (by push_cast; exact ⟨lo.le,hi⟩)
    exact (ne_of_lt last) bd
  let y (a : ℕ) (n : ℕ) : ℝ := Nat.rec (motive := fun _ => ℝ) (r a 0)
    (fun l z => (b a l : ℝ) / (b a l + z)) n
  have fy : y k 1 = (m:ℝ)/(m+r k 0) := by
    change (b k 0:ℝ)/(b k 0+r k 0) = _
    rw [first,Int.cast_natCast]
  rw [← fy] at l u
  exact terminal_gap y (fun _ => rfl) (fun _ _ => rfl) hk hs hq b1 l u i prev hit


end SykoraSplit

namespace SykoraSplit

/-- Split the common scale between the two factors differing by four.
First remove gcd(c,q), then remove the gcd of that part with the
remaining cofactor of q+4. -/
lemma split_factors {q c D : ℕ} (cp : 0<c) (fac : q*(q+4)=c^2*D)
    (nq : ¬ c ∣ q) (nu : ¬ c ∣ q+4) :
    ∃ C w t A B : ℕ, C ∣ 4 ∧ 1<w ∧ 1<t ∧ w.Coprime t ∧
      A.Coprime t ∧ B.Coprime w ∧ q=C*w^2*A ∧ q+4=C*t^2*B ∧
      c=C*w*t ∧ D=A*B := by
  obtain ⟨g,t,H,gp,th,ce,qe⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left q cp)
  have tp : 0 < t := Nat.pos_of_mul_pos_right (ce ▸ cp : 0 < t*g)
  have tl : 1 < t := by
    by_contra! le
    have : t = 1 := by omega
    apply nq
    rw [ce,this,one_mul,qe]
    exact dvd_mul_left _ _
  have rel : H*(q+4) = t^2*(g*D) := by
    apply Nat.eq_of_mul_eq_mul_left gp
    calc
      _ = (H*g)*(q+4) := by ring
      _ = q*(q+4) := by rw [← qe]
      _ = _ := by rw [fac,ce]; ring
  obtain ⟨b,be⟩ := (th.pow_left 2).dvd_of_dvd_mul_left
    (show t^2 ∣ H*(q+4) from ⟨g*D,rel⟩)
  obtain ⟨C,w,B,Cp,wb,ge,bb⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left b gp)
  have wp : 0 < w := Nat.pos_of_mul_pos_right (ge ▸ gp : 0 < w*C)
  have ue : q+4=C*t^2*B := by rw [be,bb]; ring
  have cs : c=C*w*t := by rw [ce,ge]; ring
  have wl : 1 < w := by
    by_contra! le
    have : w = 1 := by omega
    apply nu
    refine ⟨t*B, ?_⟩
    rw [ue,cs,this]
    ring
  have wh : H*B = w*D := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < t^2*C by positivity)
    calc
      _ = H*(t^2*(B*C)) := by ring
      _ = H*(q+4) := by rw [← bb,← be]
      _ = _ := by rw [rel,ge]; ring
  obtain ⟨A,ha⟩ := wb.dvd_of_dvd_mul_right (show w ∣ H*B from ⟨D,wh⟩)
  have qs : q=C*w^2*A := by rw [qe,ha,ge]; ring
  have cd : C ∣ 4 := by
    have d : C ∣ q := ⟨w^2*A, by rw [qs]; ring⟩
    apply (Nat.dvd_add_right d).mp
    exact ⟨t^2*B, by rw [ue]; ring⟩
  have ds : D=A*B := by
    apply Nat.eq_of_mul_eq_mul_left wp
    rw [← wh,ha,mul_assoc]
  exact ⟨C,w,t,A,B,cd,wl,tl,
    Nat.Coprime.of_dvd_left ⟨A,ha⟩ th.symm,
    Nat.Coprime.of_dvd_left (show A ∣ H by rw [ha]; exact dvd_mul_left _ _) th.symm,
    wb.symm,qs,ue,cs,ds⟩

end SykoraSplit

namespace SykoraSplit

lemma offsets {q c j m s C w t A B : ℕ}
    (jp : 0 < j) (cp : c.Coprime j) (wt : w.Coprime t)
    (at' : A.Coprime t) (bw : B.Coprime w) (qa : q = C*w^2*A)
    (qb : q+4 = C*t^2*B) (ce : c = C*w*t) (rel : c*m+s = j*(q+2))
    (sl : 3*j < s) (su : s < c) :
    ∃ a d : ℕ, t*m+a = j*w*A ∧ w*m+d = j*t*B ∧ C*w*a+2*j = s ∧ C*t*d = s+2*j ∧
      0 < a ∧ a < t ∧ 0 < d ∧ d < 2*w ∧ a.Coprime t ∧ d.Coprime w ∧ t*d < 5*w*a := by
  have left : C*w*(t*m) + s = C*w*(j*w*A) + 2*j := by
    calc
      _ = c*m+s := by rw [ce]; ring
      _ = _ := rel
      _ = _ := by rw [qa]; ring
  have right : C*t*(w*m) + (s + 2*j) = C*t*(j*t*B) := by
    calc
      _ = c*m+s+2*j := by rw [ce]; ring
      _ = j*(q+4) := by rw [rel]; ring
      _ = _ := by rw [qb]; ring
  have ltA : t*m < j*w*A := lt_of_mul_lt_mul_left
    (by omega : C*w*(t*m) < C*w*(j*w*A)) (Nat.zero_le _)
  have ltB : w*m < j*t*B := lt_of_mul_lt_mul_left
    (by omega : C*t*(w*m) < C*t*(j*t*B)) (Nat.zero_le _)
  obtain ⟨a, ea⟩ := Nat.exists_eq_add_of_le ltA.le
  have ap : 0 < a := by omega
  obtain ⟨d, ed⟩ := Nat.exists_eq_add_of_le ltB.le
  have dp : 0 < d := by omega
  rw [ea, Nat.mul_add] at left
  rw [ed, Nat.mul_add] at right
  have ha : C*w*a + 2*j = s := by omega
  have hd : C*t*d = s + 2*j := by omega
  refine ⟨a, d, ea.symm, ed.symm, ha, hd, ap, ?_, dp, ?_, ?_, ?_, ?_⟩
  · exact lt_of_mul_lt_mul_left (by omega : C*w*a < C*w*t) (Nat.zero_le _)
  · have bound : C*t*d < C*t*(2*w) := by
      rw [show C*t*(2*w) = 2*c by rw [ce]; ring]
      omega
    exact lt_of_mul_lt_mul_left bound (Nat.zero_le _)
  · rw [ce] at cp
    apply (Nat.coprime_mul_left_add_left a t m).mp
    rw [← ea]
    exact (cp.coprime_mul_left.symm.mul_left wt).mul_left at'
  · rw [ce] at cp
    apply (Nat.coprime_mul_left_add_left d w m).mp
    rw [← ed]
    exact (cp.coprime_mul_right.coprime_mul_left.symm.mul_left wt.symm).mul_left bw
  · have bound : C*(t*d) < C*(5*w*a) := by
      rw [show C*(t*d) = C*t*d by ring, show C*(5*w*a) = 5*(C*w*a) by ring]
      omega
    exact lt_of_mul_lt_mul_left bound (Nat.zero_le _)

end SykoraSplit

namespace SykoraSplit
open OMA.S_oeis_a233592 Sykora SykoraSplitAux

/-- A square scaling gives two linear equations on the integer continuants
of the prefix immediately before a constant tail. -/
lemma rational_prefix {k q L w n : ℕ} (hk : 1 ≤ k) (hs : ¬IsSquare k)
    (hp : 0<q) (wp : 0 < w) (sc : L^2*q=w^2*k*(q+4)) (tail : ∀ i ≥ n, b k i = (q:ℤ)) :
    let M := (fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) (b k) n
    (q:ℤ)*(L*M.2.2.1-w*M.1)=2*w*M.2.1 ∧ (w:ℤ)*(2*M.1-M.2.1)=(L:ℤ)*M.2.2.2 := by
  intro M
  let x := r k n
  let y := r k 0
  have fx := fixed_quad hk hs (i:=n)
    ⟨1, by decide, fun i hi => (tail _ (by omega)).trans (tail _ hi).symm⟩
  dsimp only at fx
  rw [tail n le_rfl] at fx
  push_cast at fx
  have hit : x^2 = (q:ℝ)*(x+1) := by unfold x; linarith
  have sq : ((w:ℝ)*y)^2 = (w:ℝ)^2*k := by rw [mul_pow,show y^2 = (k:ℝ) from Real.sq_sqrt (by positivity)]
  have scale : (L:ℝ)^2*q = (w:ℝ)^2*k*(q+4) := by exact_mod_cast sc
  have link : (w:ℝ)*y*(x+2) = (L:ℝ)*x := by
    have qp : 0 < (q:ℝ) := by exact_mod_cast hp
    have xp : 0 < x := qp.trans (A233592Astra.root_bounds (orbit hk hs n).2 qp hit).1
    have yp : 0 < y := zero_lt_one.trans_le (orbit hk hs 0).2
    have eq : ((w:ℝ)*y*(x+2))^2 = ((L:ℝ)*x)^2 := by
      rw [mul_pow _ (x+2), mul_pow (L:ℝ), sq]
      linear_combination ((w:ℝ)^2*k-L^2)*hit - (x+1)*scale
    apply mul_right_cancel₀ (ne_of_gt (show 0 < (w:ℝ)*y*(x+2)+(L:ℝ)*x by positivity))
    linear_combination eq
  let A := M.1
  let B := M.2.1
  let C := M.2.2.1
  let D := M.2.2.2
  have pref : y*((C:ℝ)*x+D) = (A:ℝ)*x+B := prefix_rel hk hs n
  let a : ℤ := q*(L*C-w*A)-2*w*B
  let d : ℤ := L*D-w*(2*A-B)
  have rel : ((a+d:ℤ):ℝ)*x+(a:ℝ) = 0 := by
    dsimp only [a,d]
    push_cast
    linear_combination (w:ℝ)*(x+2)*pref - ((C:ℝ)*x+D)*link - ((L:ℝ)*C-w*A)*hit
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

end SykoraSplit

namespace SykoraSplit

/-- The split scale forces divisors on opposite entries of the prefix
matrix. Cancel them to retain the two primitive integer parameters. -/
lemma integer_factors {q c j C w t A B : ℕ} {P R Q S : ℤ}
    (jp : 0 < j) (wp : 1 < w) (cp : c.Coprime j) (wt : w.Coprime t)
    (bw : B.Coprime w) (qa : q=C*w^2*A) (qb : q+4=C*t^2*B) (ce : c=C*w*t)
    (e1 : (q:ℤ)*((↑(j*t*B : ℕ):ℤ)*Q-w*P)=2*w*R)
    (e2 : (w:ℤ)*(2*P-R)=(↑(j*t*B : ℕ):ℤ)*S) :
    ∃ p r : ℤ, P=(j:ℤ)*p ∧ R=(j:ℤ)*(2*p-t*B*r) ∧ S=(w:ℤ)*r ∧
      (C:ℤ)*t*p=C*w*A*Q+2*r := by
  have wj : w.Coprime j := Nat.Coprime.of_dvd_left
    (show w ∣ c by rw [ce]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _) cp
  have ctj : (C*t).Coprime j := Nat.Coprime.of_dvd_left
    (show C*t ∣ c from ⟨w, by rw [ce]; ring⟩) cp
  have cop := ((wj.mul_right wt).mul_right bw.symm).isCoprime
  obtain ⟨r,sr⟩ := cop.dvd_of_dvd_mul_left
    (show (w:ℤ) ∣ (↑(j*t*B : ℕ):ℤ)*S from ⟨2*P-R,e2.symm⟩)
  have wz : (w:ℤ) ≠ 0 := by omega
  have tz : (t:ℤ) ≠ 0 := by
    have : t ≠ 0 := by rintro rfl; simp at qb
    exact_mod_cast this
  have bz : (B:ℤ) ≠ 0 := by
    have : B ≠ 0 := by rintro rfl; simp at qb
    exact_mod_cast this
  push_cast at e1 e2
  rw [sr] at e2
  have rr : 2*P-R=(j:ℤ)*t*B*r := by
    apply mul_left_cancel₀ wz
    linear_combination e2
  have qi : (q:ℤ)=C*w^2*A := by exact_mod_cast qa
  have qu : (q:ℤ)+4=C*t^2*B := by exact_mod_cast qb
  have balance : (C:ℤ)*t*P=(j:ℤ)*(C*w*A*Q+2*r) := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero tz bz) wz)
    linear_combination -e1 + 2*(w:ℤ)*rr + (j:ℤ)*t*B*Q*qi - (w:ℤ)*P*qu
  have cop' : IsCoprime (j:ℤ) ((C:ℤ)*t) := by
    simpa only [Nat.cast_mul] using ctj.symm.isCoprime
  obtain ⟨p,pp⟩ := cop'.dvd_of_dvd_mul_left
    (show (j:ℤ) ∣ (C:ℤ)*t*P from ⟨_,balance⟩)
  refine ⟨p,r,pp,?_,sr,?_⟩
  · rw [pp] at rr
    linear_combination -rr
  · apply mul_left_cancel₀ (show (j:ℤ) ≠ 0 by omega)
    rw [pp] at balance
    linear_combination balance

end SykoraSplit

namespace SykoraSplit

/-- The coprime split diagonalizes the determinant in the two complementary
factors A and B. The same substitution forces the divisor j w A of R. -/
lemma diagonalize {q C w t A B : ℕ} {j : ℕ} {P R Q S p z : ℤ}
    (tp : 1<t) (wt : w.Coprime t) (at' : A.Coprime t)
    (qa : q=C*w^2*A) (qb : q+4=C*t^2*B)
    (hp : P=(j:ℤ)*p) (hr : R=(j:ℤ)*(2*p-t*B*z)) (hs : S=(w:ℤ)*z)
    (eq : (C:ℤ)*t*p=C*w*A*Q+2*z) :
    ∃ Y : ℤ, 2*Q-S=(t:ℤ)*Y ∧ R=(j:ℤ)*w*A*Y ∧
      2*P=(j:ℤ)*(w*A*Y+t*B*z) ∧
      2*(P*S-R*Q)=(j:ℤ)*w*t*(B*z^2-A*Y^2) := by
  have cn : (C:ℤ) ≠ 0 := by
    have : C ≠ 0 := by rintro rfl; simp at qb
    exact_mod_cast this
  have fac : (C:ℤ)*t^2*B=C*w^2*A+4 := by exact_mod_cast (qb.symm.trans (by rw [qa]))
  have bal : (t:ℤ)*(2*p-t*B*z)=(w:ℤ)*A*(2*Q-S) := by
    apply mul_left_cancel₀ cn
    rw [hs]
    linear_combination 2*eq - z*fac
  have cop : IsCoprime (t:ℤ) ((w:ℤ)*A) := by
    simpa only [Nat.cast_mul] using (wt.mul_left at').symm.isCoprime
  obtain ⟨Y,hy⟩ := cop.dvd_of_dvd_mul_left
    (show (t:ℤ) ∣ (w:ℤ)*A*(2*Q-S) from ⟨_,bal.symm⟩)
  have yr : 2*p-t*B*z=(w:ℤ)*A*Y := by
    apply mul_left_cancel₀ (show (t:ℤ) ≠ 0 by omega)
    rw [hy] at bal
    linear_combination bal
  have re : R=(j:ℤ)*w*A*Y := by rw [hr,yr]; ring
  have pe : 2*P=(j:ℤ)*(w*A*Y+t*B*z) := by
    rw [hp]
    linear_combination (j:ℤ)*yr
  refine ⟨Y,hy,re,pe,?_⟩
  rw [hs] at hy
  rw [re,hs]
  linear_combination (w:ℤ)*z*pe - (j:ℤ)*w*A*Y*hy

end SykoraSplit

namespace SykoraSplit
open OMA.S_oeis_a233592 Sykora

lemma initial_digit {q c j k m s : ℕ} (sl : 2*j < s) (su : s < c)
    (rel : c*m+s=j*(q+2)) (rad : c^2*k=j^2*(q*(q+4))) :
    m^2 < k ∧ k < (m+1)^2 ∧ b k 0=(m:ℤ) := by
  have cp : 0 < c := by omega
  have lo : m^2 < k := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (c^2))
    rw [← mul_pow,rad]
    have l : c*m < j*q := by nlinarith only [sl,rel]
    apply lt_of_lt_of_le (Nat.pow_lt_pow_left l (by decide : (2:ℕ)≠0))
    rw [mul_pow,pow_two q]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
  have hi : k < (m+1)^2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (c^2))
    rw [← mul_pow,rad]
    have h : j*(q+2) < c*(m+1) := by nlinarith only [su,rel]
    apply lt_of_le_of_lt _ (Nat.pow_lt_pow_left h (by decide : (2:ℕ)≠0))
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (by nlinarith)
  refine ⟨lo,hi,Int.floor_eq_iff.mpr ?_⟩
  have eq : r k 0 ^ 2=(k:ℝ) := Real.sq_sqrt (by positivity)
  have pos : 0 ≤ r k 0 := Real.sqrt_nonneg _
  push_cast
  have ll : (m:ℝ)^2 < k := by exact_mod_cast lo
  have uu : (k:ℝ)<((m:ℝ)+1)^2 := by exact_mod_cast hi
  constructor <;> nlinarith

end SykoraSplit

namespace SykoraSplit

lemma signed_det (u : ℕ → ℤ) (n : ℕ) :
    let M := (fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) u n
    M.1*M.2.2.2 - M.2.1*M.2.2.1 = (-1:ℤ)^n * ∏ i ∈ Finset.range n, u i := by
  let P := Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*u i+M.2.1, M.1*u i, M.2.2.1*u i+M.2.2.2, M.2.2.1*u i))
  change (P n).1*(P n).2.2.2 - (P n).2.1*(P n).2.2.1 = _
  induction n with
  | zero => simp [P]
  | succ i ih =>
    rw [Finset.prod_range_succ, pow_succ]
    change ((P i).1*u i + (P i).2.1) * ((P i).2.2.1*u i) -
      ((P i).1*u i) * ((P i).2.2.1*u i + (P i).2.2.2) = _
    linear_combination -u i * ih

lemma prefix_pos (u : ℕ → ℤ) (hu : 1 ≤ u 0) (hm : Monotone u) (n : ℕ) (hn : 5 ≤ n) :
    let M := (fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) u n
    0 < M.2.2.2 ∧ M.2.2.2 < M.2.2.1 ∧ M.2.2.1 ≤ M.1 ∧ 0 < M.2.1 ∧ M.2.1 < M.1 := by
  let P := Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*u i+M.2.1, M.1*u i, M.2.2.1*u i+M.2.2.2, M.2.2.1*u i))
  have pos (i : ℕ) : 0 < u i := lt_of_lt_of_le (by omega : 0 < u 0) (hm (Nat.zero_le i))
  have rows (i : ℕ) :
      let M := P (i+1)
      0 < M.2.2.1 ∧ M.2.2.1 ≤ M.1 ∧ 0 ≤ M.2.2.2 ∧ M.2.2.2 ≤ M.2.1 ∧
        (0 < i → 0 < M.2.2.2) := by
    induction i with
    | zero => simp [P, hu, (pos 0).le]
    | succ i ih =>
      obtain ⟨hc, ca, hd, db, _⟩ := ih
      have pc := mul_pos hc (pos (i+1))
      have le := mul_le_mul_of_nonneg_right ca (pos (i+1)).le
      exact ⟨add_pos_of_pos_of_nonneg pc hd, add_le_add le db, pc.le, le, fun _ => pc⟩
  obtain ⟨i, rfl⟩ : ∃ i : ℕ, n = i + 2 := ⟨n-2, by omega⟩
  obtain ⟨hc, ca, _, db, d⟩ := rows i
  have hd := d (by omega)
  have pc := mul_pos hc (pos (i+1))
  have le := mul_le_mul_of_nonneg_right ca (pos (i+1)).le
  exact ⟨pc, lt_add_of_pos_right _ hd, add_le_add le db, pc.trans_le le,
    lt_add_of_pos_right _ (hd.trans_le db)⟩

end SykoraSplit

namespace SykoraSplit

/-- Compute the norm in the first column and at each endpoint. -/
lemma norms {q c j C w t A B : ℕ} {P R Q S p z Y Δ : ℤ}
    (jp : 0 < j) (qa : q=C*w^2*A) (qb : q+4=C*t^2*B) (ce : c=C*w*t)
    (hp : P=(j:ℤ)*p) (hs : S=(w:ℤ)*z)
    (hQ : 2*Q-S=(t:ℤ)*Y) (hR : R=(j:ℤ)*w*A*Y)
    (hP : 2*P=(j:ℤ)*(w*A*Y+t*B*z)) (hD : 2*Δ=(j:ℤ)*w*t*(B*z^2-A*Y^2)) :
    (C:ℤ)*(p^2-A*B*Q^2)=B*z^2-A*Y^2 ∧
    (c:ℤ)*j*(A*B)*Δ=2*q*P*(P-R)-2*R^2 ∧
    2*(j:ℤ)*w*A*Δ=(t*(j^2*(A*B)):ℤ)*S^2-t*R^2 := by
  have fac : (C:ℤ)*t^2*B=C*w^2*A+4 := by exact_mod_cast (qb.symm.trans (by rw [qa]))
  have qi : (q:ℤ)=C*w^2*A := by exact_mod_cast qa
  have ci : (c:ℤ)=C*w*t := by exact_mod_cast ce
  have e : 2*p=(w:ℤ)*A*Y+t*B*z := by
    apply mul_left_cancel₀ (show (j:ℤ)≠0 by omega)
    rw [hp] at hP
    linear_combination hP
  rw [hs] at hQ
  refine ⟨?_,?_,?_⟩
  · apply mul_left_cancel₀ (by decide : (4:ℤ) ≠ 0)
    linear_combination
      ((C:ℤ)*(2*p+w*A*Y+t*B*z))*e -
      ((C:ℤ)*A*B*(2*Q+w*z+t*Y))*hQ + ((B:ℤ)*z^2-A*Y^2)*fac
  · rw [ci,qi,hR]
    apply mul_left_cancel₀ (by decide : (2:ℤ) ≠ 0)
    linear_combination ((C:ℤ)*w*t*j*A*B)*hD -
      ((C:ℤ)*w^2*A*(2*P-j*w*A*Y+j*t*B*z))*hP -
      ((j:ℤ)^2*w^2*A^2*Y^2)*fac
  · rw [hs,hR]
    linear_combination ((j:ℤ)*w*A)*hD

end SykoraSplit

namespace SykoraSplit

lemma ends (u : ℕ → ℤ) (n : ℕ) (hn : 5 ≤ n) (hu : ∀ i, 0 < u i) (F G : ℤ) :
    let M := (fun (w : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
      (fun i M => (M.1*w i+M.2.1, M.1*w i, M.2.2.1*w i+M.2.2.2, M.2.2.1*w i))) u n
    let Δ := (-1:ℤ)^n * ∏ i ∈ Finset.range n, u i
    (∃ a b : ℤ, F*Δ=a*M.1*(M.1-M.2.1)-b*M.2.1^2) →
    (∃ a b : ℤ, G*Δ=a*M.2.2.2^2-b*M.2.1^2) →
    u 0 ∣ F * ∏ i ∈ Finset.Ico 1 n, u i ∧
    u (n-1) ∣ G * ∏ i ∈ Finset.range (n-1), u i := by
  let P := Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i M => (M.1*u i+M.2.1, M.1*u i, M.2.2.1*u i+M.2.2.2, M.2.2.1*u i))
  have row (i : ℕ) : u 0 ∣ (P (i+1)).1 ∧ u 0 ∣ (P (i+1)).2.1 := by
    induction i with
    | zero => simp [P]
    | succ i ih =>
      have dh := dvd_mul_of_dvd_left ih.1 (u (i+1))
      exact ⟨dvd_add dh ih.2, dh⟩
  have last (i : ℕ) : u i ∣ (P (i+1)).2.1 ∧ u i ∣ (P (i+1)).2.2.2 :=
    ⟨dvd_mul_left _ _, dvd_mul_left _ _⟩
  intro M Δ hF hG
  have one : 1 ≤ n := by omega
  have remove_sign (d t : ℤ) (h : d*d ∣ t*Δ) :
      d*d ∣ t * ∏ i ∈ Finset.range n, u i := by
    have sign : Δ * (-1:ℤ)^n = ∏ i ∈ Finset.range n, u i := by
      unfold Δ
      rw [mul_right_comm, ← mul_pow]
      simp
    rw [← sign, ← mul_assoc]
    exact dvd_mul_of_dvd_left h _
  constructor
  · obtain ⟨a,b,h⟩ := hF
    have ab : u 0 ∣ M.1 ∧ u 0 ∣ M.2.1 := by
      change u 0 ∣ (P n).1 ∧ u 0 ∣ (P n).2.1
      simpa only [Nat.sub_add_cancel one] using row (n-1)
    have dv := remove_sign (u 0) F (by
      rw [h, sq]
      exact dvd_sub (mul_dvd_mul (dvd_mul_of_dvd_right ab.1 a) (dvd_sub ab.1 ab.2))
        (dvd_mul_of_dvd_right (mul_dvd_mul ab.2 ab.2) b))
    rw [Finset.prod_range_eq_mul_Ico u one, mul_left_comm] at dv
    exact (mul_dvd_mul_iff_left (hu 0).ne').mp dv
  · obtain ⟨a,b,h⟩ := hG
    have bd : u (n-1) ∣ M.2.1 ∧ u (n-1) ∣ M.2.2.2 := by
      change u (n-1) ∣ (P n).2.1 ∧ u (n-1) ∣ (P n).2.2.2
      simpa only [Nat.sub_add_cancel one] using last (n-1)
    have dv := remove_sign (u (n-1)) G (by
      rw [h, sq, sq]
      exact dvd_sub (dvd_mul_of_dvd_right (mul_dvd_mul bd.2 bd.2) a)
        (dvd_mul_of_dvd_right (mul_dvd_mul bd.1 bd.1) b))
    have prod : (∏ i ∈ Finset.range n, u i) = u (n-1) * ∏ i ∈ Finset.range (n-1), u i := by
      simpa only [Nat.sub_add_cancel one, mul_comm] using Finset.prod_range_succ u (n-1)
    rw [prod, mul_left_comm] at dv
    exact (mul_dvd_mul_iff_left (hu (n-1)).ne').mp dv

end SykoraSplit

namespace OMA.R_oeis_a233592_R3_H2_R1
open OMA.S_oeis_a233592 Sykora SykoraSplitAux SykoraSplit

/-- Positive norms for even length. -/
def H1 : Prop :=
  ∀ (q c j m s C w t A B a d n : ℕ) (u : ℕ → ℤ) (p z Y L : ℤ),
    let k := j^2*(A*B)
    17 ≤ q → C ∣ 4 → 1 < w → 1 < t → Nat.Coprime w t →
    Nat.Coprime A t → Nat.Coprime B w → q=C*w^2*A → q+4=C*t^2*B →
    c=C*w*t → 0 < j → Nat.Coprime c j → ¬IsSquare (A*B) →
    0 < m → m^2 < k → k < (m+1)^2 → 3*j < s → s < c →
    t*m+a=j*w*A → w*m+d=j*t*B → C*w*a+2*j=s → C*t*d=s+2*j →
    0 < a → a < t → 0 < d → d < 2*w →
    Nat.Coprime a t → Nat.Coprime d w → t*d < 5*w*a →
    ¬ s ∣ c*m →
    (∀ i : ℕ, 0 < i → i ≤ q → i*(s*(q+2)-2*j) ≤ c*m*(q+2) →
      i*(s*(q+2)-2*j) ≤ c*m*(q+1)) →
    5 ≤ n → Even n → u 0=(m:ℤ) → Monotone u → u (n-1) < (q:ℤ) →
    (k:ℤ)*(u 1)^2 ≤ (m:ℤ)^2*(u 1+1)^2 →
    (m:ℤ)^2*(u 1+2)^2 < (k:ℤ)*(u 1+1)^2 →
    let M := (fun (v : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
      (fun i N => (N.1*v i+N.2.1, N.1*v i, N.2.2.1*v i+N.2.2.2, N.2.2.1*v i))) u n
    0 < p → 0 < z → 0 < Y → 0 < L →
    M.1=(j:ℤ)*p → M.2.1=(j:ℤ)*w*A*Y →
    M.2.2.2=(w:ℤ)*z → 2*M.2.2.1-M.2.2.2=(t:ℤ)*Y →
    2*p=(w:ℤ)*A*Y+t*B*z →
    (c:ℤ)*j*L=2*∏ i ∈ Finset.range n, u i →
    p^2=(A:ℤ)*B*M.2.2.1^2+L →
    (B:ℤ)*z^2=(A:ℤ)*Y^2+C*L →
    u 0 ∣ (c:ℤ)*j*(A*B) * ∏ i ∈ Finset.Ico 1 n, u i →
    u (n-1) ∣ 2*(j:ℤ)*w*A * ∏ i ∈ Finset.range (n-1), u i → False

/-- Negative norms for odd length. -/
def H2 : Prop :=
  ∀ (q c j m s C w t A B a d n : ℕ) (u : ℕ → ℤ) (p z Y L : ℤ),
    let k := j^2*(A*B)
    17 ≤ q → C ∣ 4 → 1 < w → 1 < t → Nat.Coprime w t →
    Nat.Coprime A t → Nat.Coprime B w → q=C*w^2*A → q+4=C*t^2*B →
    c=C*w*t → 0 < j → Nat.Coprime c j → ¬IsSquare (A*B) →
    0 < m → m^2 < k → k < (m+1)^2 → 3*j < s → s < c →
    t*m+a=j*w*A → w*m+d=j*t*B → C*w*a+2*j=s → C*t*d=s+2*j →
    0 < a → a < t → 0 < d → d < 2*w →
    Nat.Coprime a t → Nat.Coprime d w → t*d < 5*w*a →
    ¬ s ∣ c*m →
    (∀ i : ℕ, 0 < i → i ≤ q → i*(s*(q+2)-2*j) ≤ c*m*(q+2) →
      i*(s*(q+2)-2*j) ≤ c*m*(q+1)) →
    5 ≤ n → Odd n → u 0=(m:ℤ) → Monotone u → u (n-1) < (q:ℤ) →
    (k:ℤ)*(u 1)^2 ≤ (m:ℤ)^2*(u 1+1)^2 →
    (m:ℤ)^2*(u 1+2)^2 < (k:ℤ)*(u 1+1)^2 →
    let M := (fun (v : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
      (fun i N => (N.1*v i+N.2.1, N.1*v i, N.2.2.1*v i+N.2.2.2, N.2.2.1*v i))) u n
    0 < p → 0 < z → 0 < Y → 0 < L →
    M.1=(j:ℤ)*p → M.2.1=(j:ℤ)*w*A*Y →
    M.2.2.2=(w:ℤ)*z → 2*M.2.2.1-M.2.2.2=(t:ℤ)*Y →
    2*p=(w:ℤ)*A*Y+t*B*z →
    (c:ℤ)*j*L=2*∏ i ∈ Finset.range n, u i →
    (A:ℤ)*B*M.2.2.1^2=p^2+L →
    (A:ℤ)*Y^2=(B:ℤ)*z^2+C*L →
    u 0 ∣ (c:ℤ)*j*(A*B) * ∏ i ∈ Finset.Ico 1 n, u i →
    u (n-1) ∣ 2*(j:ℤ)*w*A * ∏ i ∈ Finset.range (n-1), u i → False

theorem main : H1 → H2 → OMA.R_oeis_a233592_R3.H2 := by
  intro evenCase oddCase q c j D m s hd ns jp jc cp fac cq mp sl su rel avoid test nu nq _nc tail
  have hc : 0 < c := by omega
  have hq : 17 ≤ q := by
    by_contra! h
    exact (split_small q h c (by omega) hc ⟨D,fac⟩).elim nq nu
  obtain ⟨C,w,t,A,B,d4,wp,tp,wt,at',bw,qa,qb,ce,rfl⟩ := split_factors hc fac nq nu
  let k := j^2*(A*B)
  have hk : 1 ≤ k := Nat.mul_pos (by positivity) (by omega)
  have hs : ¬IsSquare k := by
    rintro ⟨x,h⟩
    apply ns
    apply Rat.isSquare_natCast_iff.mp
    refine ⟨(x:ℚ)/j,?_⟩
    have nz : (j:ℚ)≠0 := by positivity
    field_simp
    exact_mod_cast (show (A*B)*j^2=x^2 by rw [mul_comm]; change k=x^2; rw [h,pow_two x])
  have rad : c^2*k=j^2*(q*(q+4)) := by rw [fac]; unfold k; ring
  have noM := excludes_ratio hc cp rad nq
  have gap := third_gap hk hs hd rfl jp cp hq fac rel sl su nu tail noM
  obtain ⟨a,d,ma,md,sa,sd,ap,au,dp,du,ac,dc,ratio⟩ :=
    offsets jp cp wt at' bw qa qb ce rel gap su
  obtain ⟨kl,ku,h0⟩ := initial_digit sl su rel rad
  obtain ⟨n,hn,rest,last⟩ := minimal_tail hk hs noM tail
  have hh : b k 0=((↑(m+1:ℕ)):ℤ)-1 := by simp [h0]
  obtain ⟨lo,hi⟩ := digit_window hk hs (by omega : 1 < m+1) hh
  simp only [Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at lo hi
  have sc : (j*t*B)^2*q=w^2*k*(q+4) := by rw [qb,qa]; unfold k; ring
  let M := (fun (v : ℕ → ℤ) => Nat.rec (motive:=fun _ => ℤ × ℤ × ℤ × ℤ) (1,0,0,1)
    (fun i N => (N.1*v i+N.2.1, N.1*v i, N.2.2.1*v i+N.2.2.2, N.2.2.1*v i))) (b k) n
  obtain ⟨e1,e2⟩ := rational_prefix hk hs (by omega : 0<q) (by omega : 0 < w) sc rest
  obtain ⟨p,z,hp,hr,hz,eq⟩ := integer_factors (P:=M.1) (R:=M.2.1) (Q:=M.2.2.1) (S:=M.2.2.2)
    jp wp cp wt bw qa qb ce e1 e2
  obtain ⟨Y,hQ,hR,hP,hD⟩ := diagonalize tp wt at' qa qb hp hr hz eq
  let V := ∏ i ∈ Finset.range n, b k i
  have vp : 0 < V := Finset.prod_pos fun i _ => digit_pos hk hs i
  have det : M.1*M.2.2.2-M.2.1*M.2.2.1=(-1:ℤ)^n*V := signed_det (b k) n
  rw [det] at hD
  obtain ⟨nn,first,finalEq⟩ := norms jp qa qb ce hp hz hQ hR hP hD
  obtain ⟨f1,f2⟩ := ends (b k) n hn (digit_pos hk hs) ((c:ℤ)*j*(A*B)) (2*(j:ℤ)*w*A)
    ⟨2*q,2,first⟩ ⟨t*(j^2*(A*B)),t,finalEq⟩
  have ep : 2*p=(w:ℤ)*A*Y+t*B*z := by
    apply mul_left_cancel₀ (show (j:ℤ)≠0 by omega)
    rw [hp] at hP
    linear_combination hP
  obtain ⟨sp,sq,qp,_,_⟩ := prefix_pos (b k) (by omega) (digit_mono hk hs) n hn
  change 0 < M.2.2.2 at sp
  change M.2.2.2 < M.2.2.1 at sq
  change M.2.2.1 ≤ M.1 at qp
  have pp : 0 < p := pos_of_mul_pos_right (hp ▸ (sp.trans (sq.trans_le qp)) :
    0 < (j:ℤ)*p) (by positivity)
  have zp : 0 < z := pos_of_mul_pos_right (hz ▸ sp : 0 < (w:ℤ)*z) (by positivity)
  have yp : 0 < Y := pos_of_mul_pos_right (show 0 < (t:ℤ)*Y by rw [← hQ]; omega) (by positivity)
  let H := p^2-(A:ℤ)*B*M.2.2.1^2
  have expr : (c:ℤ)*j*H=2*((-1:ℤ)^n*V) := by
    rw [hD,← nn,ce]
    push_cast
    unfold H
    ring
  rcases Nat.even_or_odd n with e|e
  · rw [e.neg_one_pow,one_mul] at expr
    have pos : 0 < H := pos_of_mul_pos_right (by rw [expr]; positivity : 0 < (c:ℤ)*j*H)
      (by positivity)
    exact evenCase q c j m s C w t A B a d n (b k) p z Y H hq d4 wp tp wt at' bw
      qa qb ce jp cp ns mp kl ku gap su ma md sa sd ap au dp du ac dc ratio avoid test
      hn e h0 (digit_mono hk hs) last lo hi pp zp yp pos hp hR hz hQ ep expr
      (show p^2=(A:ℤ)*B*M.2.2.1^2+H by unfold H; ring)
      (show (B:ℤ)*z^2=A*Y^2+C*H by unfold H; linear_combination -nn) f1 f2
  · rw [e.neg_one_pow,neg_one_mul] at expr
    have prod : (c:ℤ)*j*(-H)=2*V := by linear_combination -expr
    have pos : 0 < -H := pos_of_mul_pos_right (by rw [prod]; positivity : 0 < (c:ℤ)*j*(-H))
      (by positivity)
    exact oddCase q c j m s C w t A B a d n (b k) p z Y (-H) hq d4 wp tp wt at' bw
      qa qb ce jp cp ns mp kl ku gap su ma md sa sd ap au dp du ac dc ratio avoid test
      hn e h0 (digit_mono hk hs) last lo hi pp zp yp pos hp hR hz hQ ep prod
      (show (A:ℤ)*B*M.2.2.1^2=p^2+(-H) by unfold H; ring)
      (show (A:ℤ)*Y^2=B*z^2+C*(-H) by unfold H; linear_combination nn) f1 f2

end OMA.R_oeis_a233592_R3_H2_R1
