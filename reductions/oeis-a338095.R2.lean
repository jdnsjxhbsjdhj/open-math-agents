import OMAStatements.S_oeis_a338095
import Mathlib

-- Reduction oeis-a338095.R2
-- Credit: @StarrySky123123
-- Source: https://oeis.org/A338095 (the positive-count assertion)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/371494
-- The square-difference and pigeonhole arguments adapt my A334147 construction.

/-!
# A dyadic level and short quadratic shifts

The first 1,572,864 indices are proved directly. The rest is reduced
to two assertions about a binary quadratic form on short intervals.

For N=2n+1 take the power A=2^k satisfying 3A^2 ≤ 4N and N < 3A^2.
Write F(p)=2p^2+(A-p)^2. Below 2A^2 let m be the largest p in [A/2,A]
with F(p) ≤ N. Above that threshold use m=A. The hypotheses ask for a
small displacement b from m such that N-F(m-b) is g^2*d with d admitting
a square root of -2. Only the tail hypotheses are open.

The norm lemma represents d by u^2+2v^2 using the pigeonhole principle.
The displacement limits ensure gv ≤ m-b, so all four coordinates are
nonnegative. Their required linear combination is exactly 2A.
-/

namespace OMA.R_oeis_a338095_R2
open OMA.S_oeis_a338095


private theorem square_diff {x y m : ℕ} (hx : x ≤ m) (hy : y ≤ m) :
    ((x : ℤ) - y)^2 ≤ (m : ℤ)^2 := by
  have b : (0:ℤ) ≤ m - ((x:ℤ)-y) := by omega
  have c : (0:ℤ) ≤ m + ((x:ℤ)-y) := by omega
  nlinarith only [mul_nonneg b c]

private theorem small_multiple (d w : ℕ) (hd : 0 < d) (hw : d ∣ w^2+2) :
    ∃ X Y : ℤ, 0 < X^2+2*Y^2 ∧ X^2 ≤ (d:ℤ) ∧ Y^2 ≤ (d:ℤ) ∧ (d:ℤ) ∣ X^2+2*Y^2 := by
  let a := d.sqrt
  let b := d.sqrt
  let F : Fin (a+1) × Fin (b+1) → Fin d :=
    fun ij => ⟨(ij.1.val+w*ij.2.val)%d,Nat.mod_lt _ hd⟩
  have more : Fintype.card (Fin d) < Fintype.card (Fin (a+1) × Fin (b+1)) := by
    simp only [Fintype.card_fin,Fintype.card_prod]
    exact Nat.lt_succ_sqrt d
  obtain ⟨⟨i,j⟩,⟨k,l⟩,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt F more
  let X := (i.val : ℤ)-k.val
  let Y := (j.val : ℤ)-l.val
  refine ⟨X,Y,?_,?_⟩
  · have nxy : X ≠ 0 ∨ Y ≠ 0 := by
      by_contra! z
      apply ne
      exact Prod.ext (Fin.ext (show i.val=k.val by dsimp [X] at z;omega))
        (Fin.ext (show j.val=l.val by dsimp [Y] at z;omega))
    rcases nxy with q|q
    · nlinarith only [sq_pos_of_ne_zero q, sq_nonneg Y]
    · nlinarith only [sq_pos_of_ne_zero q, sq_nonneg X]
  · have xx : X^2 ≤ (a:ℤ)^2 := square_diff (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ k.isLt)
    have yy : Y^2 ≤ (b:ℤ)^2 := square_diff (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ l.isLt)
    have ha : (a:ℤ)^2 ≤ d := by exact_mod_cast (Nat.sqrt_le' d)
    have hb : (b:ℤ)^2 ≤ d := by exact_mod_cast (Nat.sqrt_le' d)
    refine ⟨le_trans xx ha,le_trans yy hb,?_⟩
    have hm : (i.val+w*j.val)%d=(k.val+w*l.val)%d := congrArg Fin.val eq
    have hn : i.val+w*j.val+d*((k.val+w*l.val)/d) =
        k.val+w*l.val+d*((i.val+w*j.val)/d) := by
      have hleft := Nat.mod_add_div (i.val+w*j.val) d
      have := Nat.mod_add_div (k.val+w*l.val) d
      omega
    have hz : (i.val:ℤ)+w*j.val+d*((((k.val+w*l.val)/d):ℕ):ℤ) =
        k.val+(w:ℤ)*l.val+d*((((i.val+w*j.val)/d):ℕ):ℤ) := by exact_mod_cast hn
    have dv : (d:ℤ) ∣ X + w*Y := by
      refine ⟨((i.val+w*j.val)/d:ℕ)-(((k.val+w*l.val)/d:ℕ):ℤ),?_⟩
      rw [mul_sub, mul_sub]
      omega
    have dv' : (d:ℤ) ∣ (w:ℤ)^2+2 := by exact_mod_cast hw
    rw [show X^2+2*Y^2=(X+w*Y)*(X-w*Y)+((w:ℤ)^2+2)*Y^2 by ring]
    obtain ⟨s,hs⟩ := dv
    obtain ⟨r,hr⟩ := dv'
    refine ⟨s*(X-w*Y)+r*Y^2,?_⟩
    rw [hs,hr]
    ring

/-- A square root of -2 suffices to put d in the form u²+2v². -/
theorem of_root {d r : ℕ} (hd : 0 < d) (hr : d ∣ r^2+2) :
    ∃ u v : ℕ, u^2+2*v^2=d := by
  obtain ⟨X,Y,pos,lx,ly,m,eq⟩ := small_multiple d r hd hr
  have dp : (0:ℤ) < d := by omega
  have lo : 1 ≤ m := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos dp.le (show m ≤ 0 by omega)
    omega
  have hi : m ≤ 3 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (show 4 ≤ m by omega) dp.le
    nlinarith only [this,dp,lx,ly,eq]
  have nat (a b : ℤ) (h : a^2+2*b^2=d) :
      ∃ u v : ℕ, u^2+2*v^2=d := by
    refine ⟨a.natAbs,b.natAbs,?_⟩
    have u : (a.natAbs:ℤ)^2+2*(b.natAbs:ℤ)^2=d := by
      rw [Int.natAbs_sq,Int.natAbs_sq];exact h
    exact_mod_cast u
  interval_cases m
  · exact nat X Y (by omega)
  · have ex : X%2=0 := by
      by_contra h
      have e : X^2%2=1 := by
        rw [pow_two,Int.mul_emod,show X%2=1 by omega];decide
      omega
    refine nat Y (X/2) ?_
    rw [← show 2*(X/2)=X by omega] at eq
    nlinarith only [eq]
  · exact nat X 0 (by norm_num;omega)


private theorem count_pos {n x y z w : ℕ} (h : P n x y z w) : 0 < a n := by
  let S : Set (ℕ × ℕ × ℕ × ℕ) := {q | P n q.1 q.2.1 q.2.2.1 q.2.2.2}
  have sub : S ⊆ (Set.Iic (2*n+1)) ×ˢ ((Set.Iic (2*n+1)) ×ˢ
      ((Set.Iic (2*n+1)) ×ˢ (Set.Iic (2*n+1)))) := by
    rintro ⟨u,v,r,s⟩ ⟨eq,_,_⟩
    change u^2 + v^2 + r^2 + s^2=2*n+1 at eq
    have sq (j : ℕ) : j ≤ j^2 := Nat.le_self_pow (by decide) j
    have := sq u
    have := sq v
    have := sq r
    have := sq s
    exact ⟨show u ≤ 2*n+1 by omega,show v ≤ 2*n+1 by omega,show r ≤ 2*n+1 by omega,show s ≤ 2*n+1 by omega⟩
  have f := Set.finite_Iic (2*n+1)
  exact (Set.ncard_pos ((f.prod (f.prod (f.prod f))).subset sub)).mpr ⟨(x,y,z,w),h⟩

/-- Put x=p−b, y=p+b and z=2^k−p. -/
private theorem lift_rep {n k p b w : ℕ} (bp : b ≤ p) (pa : p ≤ 2^k)
    (e : 2*n+1=2*p^2+(2^k-p)^2+2*b^2+w^2) : 0 < a n := by
  apply count_pos (x:=p-b) (y:=p+b) (z:=2^k-p) (w:=w)
  refine ⟨?_,by omega,k+1,Nat.succ_pos _,?_⟩
  · have h : (p-b)^2+(p+b)^2=2*p^2+2*b^2 := by
      obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le bp
      rw [Nat.add_sub_cancel_left]; ring
    rw [h]
    omega
  · rw [pow_succ];omega

private theorem lift_norm {n k p g d r : ℕ} (hd : 0 < d) (hr : d ∣ r^2+2)
    (pa : p ≤ 2^k) (h : g^2*d ≤ 2*p^2)
    (e : 2*n+1=2*p^2+(2^k-p)^2+g^2*d) : 0 < a n := by
  obtain ⟨u,v,rfl⟩ := of_root hd hr
  have z : g^2*(u^2+2*v^2)=2*(g*v)^2+(g*u)^2 := by ring
  have gv : g*v ≤ p := Nat.mul_self_le_mul_self_iff.mp (by
    rw [←pow_two, ←pow_two];omega)
  exact lift_rep gv pa (w:=g*u) (by omega)

/- The first eleven levels are unconditional. Split by the parity of z.
A bit represents half the even part of the partial sum. The square of b
is restricted to the prefix b ≤ p before shifting. -/
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 25000 in
theorem finite (n : ℕ) (hi : n < 1572864) : 0 < a n := by
  let ones (w : ℕ) := (1 <<< w)-1

  let unionBits (f : ℕ → ℕ) (l : List ℕ) :=
    l.foldr (fun i s => f i ||| s) 0

  let squares := unionBits (fun d => 1 <<< (d^2)) (List.range 1025)

  let inner (e a : ℕ) := unionBits (fun p =>
    let z := a-p
    if z%2 = e then (squares &&& ones (p^2+1)) <<< (p^2+z^2/2) else 0)
    (List.range (a+1))

  let pool (e : ℕ) := unionBits (fun k => inner e (2^k)) (List.range 11)

  let assemble (e : ℕ) := unionBits
    (fun j => pool e <<< ((2*j+(1-e))^2/2)) (List.range 888)
  have cv : (assemble 0 ||| assemble 1) &&& ones 1572864 = ones 1572864 := by
    decide +kernel
  have ub (f : ℕ → ℕ) (l : List ℕ) (v : ℕ) :
      (unionBits f l).testBit v=true ↔ ∃ j∈l,(f j).testBit v=true := by
    induction l with
    | nil => simp [unionBits]
    | cons i l ih =>
      change (f i ||| unionBits f l).testBit v=true ↔ _
      rw [Nat.testBit_or,Bool.or_eq_true,ih]
      simp
  have mask (w i : ℕ) : (ones w).testBit i=decide (i < w) := by
    change (((1:ℕ) <<< w)-1).testBit i=_
    rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow_sub_one]
  have sum_parity (z w : ℕ) (hw : z%2+w%2=1) :
      2*(z^2/2)+2*(w^2/2)+1=z^2+w^2 := by
    have red (i : ℕ) : i^2%2=i%2 := by
      rw [pow_two,Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one i with u|u <;> rw [u]
    have := red z
    have := red w
    omega
  have hit (e : ℕ) (be : e ≤ 1) (mem : (assemble e).testBit n=true) : 0 < a n := by
    obtain ⟨j,_,q⟩ := (ub _ _ _).mp mem
    let w := 2*j+(1-e)
    change (pool e <<< (w^2/2)).testBit n=true at q
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at q
    obtain ⟨k,_,v⟩ := (ub _ _ _).mp q.2
    obtain ⟨p,lp,g⟩ := (ub _ _ _).mp v
    have pa : p ≤ 2^k := Nat.le_of_lt_succ (List.mem_range.mp lp)
    let z := 2^k-p
    change (if z%2=e then (squares &&& ones (p^2+1)) <<< (p^2+z^2/2)
      else 0).testBit (n-w^2/2)=true at g
    split at g
    next par =>
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true,decide_eq_true_eq,
        Nat.testBit_and,Bool.and_eq_true,mask,decide_eq_true_eq] at g
      obtain ⟨d,_,b⟩ := (ub _ _ _).mp g.2.1
      change ((1:ℕ) <<< (d^2)).testBit ((n-w^2/2)-(p^2+z^2/2))=true at b
      rw [Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,decide_eq_true_eq] at b
      have dp : d ≤ p := Nat.mul_self_le_mul_self_iff.mp (by rw [←pow_two,←pow_two];omega)
      have t := sum_parity z w (by dsimp [w];omega)
      have zq : n ≥ w^2/2 := q.1
      exact lift_rep dp pa (w:=w) (by change 2*n+1=2*p^2+z^2+2*d^2+w^2;omega)
    next => simp at g
  have e := congrArg (fun t : ℕ => t.testBit n) cv
  rw [Nat.testBit_and,Nat.testBit_or,mask,decide_eq_true hi,Bool.and_true,
    Bool.or_eq_true] at e
  exact e.elim (hit 0 (by decide)) (hit 1 (by decide))

private theorem sub_sq {x y : ℕ} (l : y ≤ x) :
    (x-y)^2+2*x*y=x^2+y^2 := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [Nat.add_sub_cancel_left]
  ring

private theorem level (N : ℕ) (big : 3145728 ≤ N) :
    ∃ k : ℕ, 11 ≤ k ∧ 3*(2^k)^2 ≤ 4*N ∧ N < 3*(2^k)^2 := by
  let j := Nat.log 4 (N/3)
  have hj : 10 ≤ j := Nat.le_log_of_pow_le (by decide) (by norm_num;omega)
  have l : 4^j ≤ N/3 := Nat.pow_log_le_self _ (by omega)
  have u : N/3 < 4^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  refine ⟨j+1,by omega,?_⟩
  rw [← pow_mul,mul_comm (j+1),pow_mul,show (2:ℕ)^2=4 by decide,pow_succ]
  rw [pow_succ] at u
  omega

private theorem centre {A N : ℕ}
    (even : 2 ∣ A) (start : 3*A^2 ≤ 4*N) (stop : N < 2*A^2) :
    ∃ m e : ℕ, A ≤ 2*m ∧ m < A ∧ e+2*A < 6*m+3 ∧
      N=2*m^2+(A-m)^2+e := by
  let F (i : ℕ) := 2*i^2+(A-i)^2
  let m := Nat.findGreatest (fun i => F i ≤ N) A
  have ok : F (A/2) ≤ N := by
    have h := Nat.mul_div_cancel' even
    have e : A-A/2=A/2 := by omega
    unfold F
    rw [e]
    have ss : A^2=4*(A/2)^2 := by
      calc
        A^2 = (2*(A/2))^2 := congrArg (fun v : ℕ => v^2) h.symm
        _ = _ := by ring
    omega
  have low : A/2 ≤ m := Nat.le_findGreatest (by omega) ok
  have fits : F m ≤ N := Nat.findGreatest_spec (P:=fun i => F i ≤ N) (by omega : A/2 ≤ A) ok
  have bd : m ≤ A := Nat.findGreatest_le _
  have l : m < A := by
    by_contra! h
    rw [show m=A by omega] at fits
    simp [F] at fits
    omega
  have last : ¬ F (m+1) ≤ N :=
    Nat.findGreatest_is_greatest (P:=fun i => F i ≤ N) (Nat.lt_succ_self m) l
  refine ⟨m,N-F m,?_,l,?_,(Nat.add_sub_of_le fits).symm⟩
  · have := Nat.mul_div_cancel' even
    omega
  · have e : F (m+1)+2*A=F m+6*m+3 := by
      unfold F
      nlinarith only [sub_sq l.le,sub_sq (show m+1 ≤ A by omega)]
    omega

/-- The short intervals below twice the square of the level.
The shift b is restricted to one sixteenth of A. -/
def H1 : Prop :=
  ∀ k : ℕ, 11 ≤ k →
    let A := 2^k
    ∀ m e : ℕ, A ≤ 2*m → m < A → e+2*A < 6*m+3 → Odd (e+(A-m)^2) →
      ∃ b g d r : ℕ, 16*b ≤ A ∧ 0 < d ∧ d ∣ r^2+2 ∧
        g^2*d+3*b^2+2*A*b=e+6*m*b

/-- The upper interval has a single centre and the same quadratic shifts. -/
def H2 : Prop :=
  ∀ k : ℕ, 11 ≤ k →
    let A := 2^k
    ∀ e : ℕ, e < A^2 → Odd e →
      ∃ b g d r : ℕ, 8*b ≤ A ∧ 0 < d ∧ d ∣ r^2+2 ∧ g^2*d+3*b^2=e+4*A*b


theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338095.main := by
  intro lower upper n
  by_cases sm : n < 1572864
  · exact finite n sm
  let N := 2*n+1
  obtain ⟨k,hk,start,stop⟩ := level N (by dsimp [N];omega)
  let A := 2^k
  change 3*A^2 ≤ 4*N at start
  change N < 3*A^2 at stop
  have a : 2048 ≤ A := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  by_cases side : N < 2*A^2
  · have he : 2 ∣ A := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
      exact ⟨2^j,by dsimp [A];rw [pow_succ,mul_comm]⟩
    obtain ⟨m,e,am,ma,esh,eq⟩ := centre he start side
    have odd : Odd (e+(A-m)^2) := ⟨n-m^2,by dsimp [N] at eq;omega⟩
    obtain ⟨b,g,d,r,bnd,dp,root,res⟩ := lower k hk m e am ma esh odd
    change 16*b ≤ A at bnd
    change g^2*d+3*b^2+2*A*b=e+6*m*b at res
    let p := m-b
    have bp : b+p=m := by dsimp [p];omega
    have pa : p ≤ A := by omega
    have shift : g^2*d ≤ 2*p^2 := by
      have bd : g^2*d ≤ 4*A+3+4*A*b := by
        nlinarith only [res,esh,ma,Nat.mul_le_mul_right b ma.le,Nat.zero_le (b^2)]
      have sq := Nat.pow_le_pow_left (show 7*A ≤ 16*p by omega) 2
      have mul := Nat.mul_le_mul_left A bnd
      have lg := Nat.mul_le_mul_left A a
      nlinarith only [bd,sq,mul,lg,a]
    apply lift_norm dp root pa shift
    change N=2*p^2+(A-p)^2+g^2*d
    have q : m^2=(b+p)^2 := congrArg (fun z : ℕ => z^2) bp.symm
    nlinarith only [eq,res,q,sub_sq ma.le,sub_sq pa,
      congrArg (fun z : ℕ => z*b) bp,congrArg (fun z : ℕ => A*z) bp]
  · let e := N-2*A^2
    have eq : N=2*A^2+e := by unfold e;omega
    have odd : Odd e := ⟨n-A^2,by dsimp [N] at eq;omega⟩
    obtain ⟨b,g,d,r,bnd,dp,root,res⟩ := upper k hk e (by change e < A^2;omega) odd
    change 8*b ≤ A at bnd
    change g^2*d+3*b^2=e+4*A*b at res
    let p := A-b
    have bp : b+p=A := by dsimp [p];omega
    have pa : p ≤ A := by omega
    have tt : N=2*p^2+(A-p)^2+g^2*d := by
      have s : p^2+2*A*b=A^2+b^2 := sub_sq (show b ≤ A by omega)
      rw [show A-p=b by omega]
      nlinarith only [eq,res,s]
    have sq := Nat.pow_le_pow_left (show 7*A ≤ 8*p by omega) 2
    have shift : g^2*d ≤ 2*p^2 := by
      nlinarith only [tt,sq,stop,Nat.zero_le ((A-p)^2),Nat.zero_le (A^2)]
    exact lift_norm dp root pa shift tt

end OMA.R_oeis_a338095_R2
