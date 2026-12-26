import OMAReductions.R_oeis_a399970_R1_H4_R1
import Mathlib
variable {d : ℕ}

theorem qhalf {x : ℕ} (hx : (x:ZMod d)^2=1) : ∃ a : ZMod d, 2*a=1-x := by
  rcases Nat.even_or_odd' d with ⟨k,rfl|rfl⟩
  · have := congrArg (ZMod.castHom (dvd_mul_right 2 k) (ZMod 2)) hx
    rw [map_pow,map_natCast,map_one] at this
    obtain ⟨j,rfl⟩ := ZMod.natCast_eq_one_iff_odd.mp ((ZMod.pow_card (x:ZMod 2)).symm.trans this)
    exact ⟨-j,by push_cast;ring⟩
  have := ZMod.natCast_self (2*k+1)
  push_cast at this
  exact ⟨(k+1)*(1-x),by linear_combination (1-x)*this⟩

open Finset in
theorem qel {I : Type} [Fintype I] [DecidableEq I] [NeZero d] {m : ZMod d} (hm : 4*m=2)
    (P : I → ZMod d) (sqP : ∀ i, P i^2=8*P i) (orth : ∀ i j, i≠j → P i*P j=0)
    (nz : ∀ i j, 2*P i=0 → 2*P j=0 → i=j) :
    2^(Fintype.card I-1) ≤ (univ.filter fun v : ZMod d => v^2=1).card := by
  let U := fun i => 1-m^2*P i
  let A := fun s : Finset I => ∏ i ∈ s, U i
  let S := univ.filter fun i => 2*P i≠0
  have sqU (i : I) : U i^2=1 := by unfold U; linear_combination m^4*sqP i+m^2*P i*(2*m+1)*hm
  have same (i : I) : P i*U i= -P i := by unfold U; linear_combination -(m^2*sqP i)-P i*(2*m+1)*hm
  have diff (i j : I) (h : i≠j) : P i*U j=P i := by unfold U; linear_combination -(m^2*orth i j h)
  have eval (i : I) (s : Finset I) : P i*A s = if i ∈ s then -P i else P i := by
    induction s using Finset.induction_on with
    | empty => simp [A]
    | @insert j s hj ih =>
      rw [show A (insert j s) = U j*A s from prod_insert hj,←mul_assoc]
      by_cases h : i=j
      · subst h
        simp [same,ih,hj]
      simp [diff _ _ h,ih,h]
  have inj : Set.InjOn A ↑S.powerset := by
    intro s hs t ht e
    ext i
    have q := eval i s
    rw [e,eval] at q
    constructor <;> intro h <;> by_contra g <;> rw [if_pos h,if_neg g] at q
    · exact (mem_filter.mp (mem_powerset.mp hs h)).2 (by linear_combination q)
    exact (mem_filter.mp (mem_powerset.mp ht h)).2 (by linear_combination -q)
  have h1 : (univ.filter fun i => ¬2*P i≠0).card ≤ 1 :=
    card_le_one.mpr fun i hi j hj => nz i j (by simpa using hi) (by simpa using hj)
  have h2 : S.card+(univ.filter fun i => ¬2*P i≠0).card = Fintype.card I :=
    card_filter_add_card_filter_not _
  refine (Nat.pow_le_pow_right two_pos (by omega : Fintype.card I-1 ≤ S.card)).trans ?_
  rw [←card_powerset]
  exact card_le_card_of_injOn A (fun s _ => by simp [A,←prod_pow,sqU]) inj

def qsg (a : ZMod d) (i : Bool) := if i then a else -a
def qbl (x y z : ZMod d) (i : Bool×Bool×Bool) := (1+qsg x i.1)*(1+qsg y i.2.1)*(1+qsg z i.2.2)

theorem qsq {x : ZMod d} (hx : x^2=1) (i : Bool) : (1+qsg x i)^2=2*(1+qsg x i) := by
  cases i <;> simp only [qsg,if_true,Bool.false_eq_true,if_false] <;> linear_combination hx

theorem qfl {x : ZMod d} {i j : Bool} (ne : i≠j) : qsg x j = -qsg x i := by
  cases i <;> cases j <;> simp_all [qsg]

theorem qsep {x : ZMod d} (hx : x^2=1) (i j : Bool) (ne : i≠j) : (1+qsg x i)*(1+qsg x j)=0 := by
  rw [qfl ne]
  cases i <;> simp only [qsg,if_true,Bool.false_eq_true,if_false] <;> linear_combination -hx

theorem qhs {x : ℕ} (hx : (x:ZMod d)^2=1) (i : Bool) : ∃ t, 2*t=1+qsg (x:ZMod d) i := by
  obtain ⟨t,ht⟩ := qhalf hx
  cases i
  · exact ⟨t,by simpa [qsg,sub_eq_add_neg] using ht⟩
  exact ⟨1-t,by simp only [qsg,if_true];linear_combination -ht⟩

theorem qL {u v : ZMod d} (w : (1+u)*(1+v)≠0 ∧ (1+u)*(1-v)≠0 ∧ (1-u)*(1+v)≠0 ∧ (1-u)*(1-v)≠0)
    (i j : Bool) : (1+qsg u i)*(1+qsg v j)≠0 := by
  cases i <;> cases j <;> simp only [qsg,Bool.false_eq_true,if_false,if_true,←sub_eq_add_neg] <;> tauto

theorem qS {u v w : ZMod d} (q : (1+u)*(v+w)≠0 ∧ (1+u)*(v-w)≠0 ∧ (1-u)*(v+w)≠0 ∧ (1-u)*(v-w)≠0)
    (i j k : Bool) : (1+qsg u i)*(qsg v j+qsg w k)≠0 := by
  cases i <;> cases j <;> cases k <;> simp only [qsg,Bool.false_eq_true,if_false,if_true] <;> intro e
  · apply q.2.2.1;linear_combination -e
  · apply q.2.2.2;linear_combination -e
  · apply q.2.2.2;linear_combination e
  · apply q.2.2.1;linear_combination e
  · apply q.1;linear_combination -e
  · apply q.2.1;linear_combination -e
  · apply q.2.1;linear_combination e
  · apply q.1;linear_combination e

theorem qO {u v w : ZMod d}
    (op : 1-u*v-u*w+v*w≠0 ∧ 1-u*v+u*w-v*w≠0 ∧ 1+u*v-u*w-v*w≠0 ∧ 1+u*v+u*w+v*w≠0)
    (i j k : Bool) : 1+qsg u i*qsg v j+qsg u i*qsg w k+qsg v j*qsg w k≠0 := by
  obtain ⟨p,q,r,s⟩ := op
  cases i <;> cases j <;> cases k <;> simp only [qsg,Bool.false_eq_true,if_false,if_true] <;>
    intro e <;>
    first
    | exact p (by linear_combination e)
    | exact q (by linear_combination e)
    | exact r (by linear_combination e)
    | exact s (by linear_combination e)

theorem OMA.solution : OMA.R_oeis_a399970_R1_H4_R1.H2 := by
  intro d x y z _ n4 _ _ _ hx hy hz
  dsimp only
  intro a b c f g h op
  obtain ⟨m,hm⟩ : ∃ m : ZMod d, 4*m=2 := by
    obtain ⟨k,j,e⟩ : ∃ k j : ℕ, 4*k=j*d+2 := by
      by_cases b : 2∣d
      · exact ⟨(d+2)/4,1,by omega⟩
      exact ⟨(d+1)/2,2,by omega⟩
    exact ⟨k,by simpa using congrArg (fun w : ℕ => (w:ZMod d)) e⟩
  have forbid (a b : ZMod d) (nz : a≠0) (e : 2*b=a) (q : 4*a=0) : False :=
    nz (by linear_combination m^2*q-b*(2*m+1)*hm+(4*m^2-1)*e)
  have mul {a b : ZMod d} (p : ∃ t,2*t=1+a) (nz : (1+a)*b≠0) (q : 4*((1+a)*b)=0) : False := by
    obtain ⟨t,ht⟩ := p
    exact forbid _ (t*b) nz (by linear_combination b*ht) q
  refine le_trans (by decide) (qel hm (qbl (x:ZMod d) y z) (fun i => ?_) (fun i j e => ?_) ?_)
  · simp only [qbl]
    rw [mul_pow,mul_pow,qsq hx,qsq hy,qsq hz]
    ring
  · simp only [qbl]
    rw [mul_mul_mul_comm,mul_mul_mul_comm (1+qsg (x:ZMod d) i.1)]
    by_cases h : i.1=j.1
    · by_cases g : i.2.1=j.2.1
      · rw [qsep hz _ _ fun w => e (Prod.ext h (Prod.ext g w)),mul_zero]
      rw [qsep hy _ _ g,mul_zero,zero_mul]
    rw [qsep hx _ _ h,zero_mul,zero_mul]
  rintro ⟨i,j,k⟩ ⟨u,v,w⟩ p q
  simp only [qbl] at p q
  rcases eq_or_ne i u with rfl|h1 <;> rcases eq_or_ne j v with rfl|h2 <;>
    rcases eq_or_ne k w with rfl|h3 <;> (try rw [qfl h1] at q) <;> (try rw [qfl h2] at q) <;>
    (try rw [qfl h3] at q) <;> first | rfl | exfalso
  · exact mul (qhs hx i) (qL a i j) (by linear_combination p+q)
  · exact mul (qhs hx i) (qL b i k) (by linear_combination p+q)
  · exact mul (qhs hx i) (qS f i j k) (by linear_combination p-q)
  · exact mul (qhs hy j) (qL c j k) (by linear_combination p+q)
  · exact mul (qhs hy j) (qS g j i k) (by linear_combination p-q)
  · exact mul (qhs hz k) (qS h k i j) (by linear_combination p-q)
  obtain ⟨r,hr⟩ := qhs hx i
  obtain ⟨t,ht⟩ := qhs hz w
  rw [qfl h3] at ht
  exact forbid _ (r*(1+qsg (y:ZMod d) j)-t*(qsg (x:ZMod d) i+qsg (y:ZMod d) j)) (qO op i j k)
    (by linear_combination (1+qsg (y:ZMod d) j)*hr-(qsg (x:ZMod d) i+qsg (y:ZMod d) j)*ht)
    (by linear_combination p+q)
