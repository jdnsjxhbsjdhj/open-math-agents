import OMAStatements.S_mse_833507
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Nat.Factorization.Divisors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Zify
import Mathlib.Data.Nat.Totient

/-!
# The two coprime factors of the Euler component in Sorli's conjecture

Credit: @kimihiro64. The Pell recurrence and the first prime witness
are from our odd perfect number work (PR 292333). The strict totient
estimate comes from our A161942 proof (PR 300645). The proofs needed
here are included directly.

Write k+1=2j, A=sigma(q^(j-1)), B=(q^j+1)/2. Then ABu=n^2.
The second factor either forces the square equation or contributes
a second prime with odd valuation in u. In both cases n is eliminated.
-/

namespace OMA.R_mse_833507_R1
open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace SpecialPrime

set_option maxHeartbeats 9000000 in
theorem repunit {r h : ℕ} (hr : 2 ≤ r) (hh : 0 < h)
    (hs : IsSquare (∑ i ∈ Finset.range (2*h+1), r^i)) : r=3 ∧ h=2 := by
  let orbit (r : ℤ) (n : ℕ) : ℤ × ℤ := Nat.rec (motive := fun _ => ℤ × ℤ)
    (1,1) (fun _ v => ((2*r-1)*v.1 + 2*(r-1)*v.2,2*r*v.1 + (2*r-1)*v.2)) n
  let px (r : ℤ) (n : ℕ) := (orbit r n).1
  let py (r : ℤ) (n : ℕ) := (orbit r n).2

  have nx (r : ℤ) (n : ℕ) :
      px r (n+1) = (2*r-1)*px r n + 2*(r-1)*py r n := by rfl

  have ny (r : ℤ) (n : ℕ) :
      py r (n+1) = 2*r*px r n + (2*r-1)*py r n := by rfl

  have startX (r : ℤ) : px r 0 = 1 := by rfl
  have startY (r : ℤ) : py r 0 = 1 := by rfl

  have pellNorm (r : ℤ) (n : ℕ) :
      r*(px r n)^2 - (r-1)*(py r n)^2 = 1 := by
    induction n with
    | zero => rw [startX,startY];ring
    | succ n ih =>
      rw [nx,ny]
      linear_combination ih

  have longStep (r : ℤ) (m t : ℕ) :
      let u := r*(px r t)^2 + (r-1)*(py r t)^2
      let v := 2*px r t*py r t
      px r (m+(2*t+1)) = u*px r m+(r-1)*v*py r m ∧
      py r (m+(2*t+1)) = r*v*px r m+u*py r m := by
    induction t generalizing m with
    | zero =>
      simp only [mul_zero,zero_add,startX,startY,nx,ny]
      constructor <;> ring
    | succ t ih =>
      obtain ⟨hx,hy⟩ := ih (m+2)
      rw [show m+(2*(t+1)+1) = (m+2)+(2*t+1) by omega,hx,hy]
      simp only [show m+2=m+1+1 by omega,nx,ny]
      constructor <;> ring

  have compose (r : ℤ) (t j : ℕ) :
      let R := r*(px r t)^2
      px r (t+(2*t+1)*j) = px r t * px R j ∧
      py r (t+(2*t+1)*j) = py r t * py R j := by
    induction j with
    | zero => simp [startX,startY]
    | succ j ih =>
      intro R
      obtain ⟨hx,hy⟩ := ih
      have hR : R-1=(r-1)*(py r t)^2 := by unfold R;linarith only [pellNorm r t]
      rw [Nat.mul_succ,← add_assoc,(longStep r _ t).1,(longStep r _ t).2,hx,hy,nx R,ny R,
        show 2*R-1 = R+(R-1) by ring,hR]
      unfold R
      constructor <;> ring

  have posXY {r : ℤ} (hr : 2 ≤ r) (n : ℕ) :
      1 ≤ px r n ∧ 1 ≤ py r n := by
    induction n with
    | zero => simp [startX,startY]
    | succ n ih =>
      rw [nx,ny]
      obtain ⟨h1,h2⟩ := ih
      constructor <;> nlinarith

  have beyond {r : ℤ} (hr : 2 ≤ r) {n : ℕ} (hn : 0 < n) :
      r < px r n := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨h1,h2⟩ := posXY hr a
    rw [nx]
    nlinarith

  have firstResidue {m : ℕ} {r : ℤ} (h : (r:ZMod m)=0) (n : ℕ) :
      (↑(px r n):ZMod m)=(-1)^n*(2*(n:ZMod m)+1) ∧ (↑(py r n):ZMod m)=(-1)^n := by
    induction n with
    | zero => simp [startX,startY]
    | succ n ih =>
      rw [nx,ny]
      push_cast
      rw [ih.1,ih.2,h,pow_succ]
      constructor <;> ring

  have secondResidue {m : ℕ} {r : ℤ} (h : (r:ZMod m)^2=0) (n : ℕ) :
      3*(↑(px r n):ZMod m)=(-1)^n*(2*(n:ZMod m)+1)*(3-2*r*n*(n+1)) ∧
      3*(↑(py r n):ZMod m)=(-1)^n*(3-6*r*n*(n+1)) := by
    induction n with
    | zero => simp [startX,startY]
    | succ n ih =>
      rw [nx,ny]
      push_cast
      rw [pow_succ]
      obtain ⟨hx,hy⟩ := ih
      constructor
      · linear_combination (2*(r:ZMod m)-1)*hx + 2*(r-1)*hy -
          4*(-1:ZMod m)^n*n*(n+1)*(2*n+4)*h
      · linear_combination 2*(r:ZMod m)*hx + (2*r-1)*hy -
          4*(-1:ZMod m)^n*n*(n+1)*(2*n+4)*h

  have lengthDvd {r : ℤ} {p n : ℕ} (h : (p:ℤ) ∣ r) (hd : (p:ℤ) ∣ px r n) :
      p ∣ 2*n+1 := by
    have hh := (firstResidue ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h) n).1
    have hu := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
    rw [hu] at hh
    have h1 := congrArg (fun z => (-1:ZMod p)^n*z) hh
    have hz : (2:ZMod p)*n+1 = 0 := by
      rw [mul_zero,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul] at h1
      exact h1.symm
    exact (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast;exact hz)

  have firstIndex {p n : ℕ} {r : ℤ} (_hp : p.Prime) (ho : Odd p)
      (h : (p:ℤ) ∣ r) (hd : (p:ℤ) ∣ px r n) :
      ∃ j : ℕ, n = p/2 + (2*(p/2)+1)*j := by
    obtain ⟨v,hv⟩ := lengthDvd h hd
    have hodd : Odd v := (Nat.odd_mul.mp (show Odd (p*v) by rw [← hv];exact ⟨n,by ring⟩)).2
    obtain ⟨j,hj⟩ := hodd
    refine ⟨j,?_⟩
    rw [Nat.odd_iff] at ho
    have h1 : 2*(p/2)+1=p := by omega
    rw [h1]
    rw [hj,mul_add,mul_one] at hv
    nlinarith

  have badSquare {p r : ℕ} (hpr : p ∣ r) (hp : p.Prime) (ho : Odd p)
      (hd : (p:ℤ)^2 ∣ px r (p/2)) : p=3 := by
    have h1 : (↑(px r (p/2)):ZMod (p^2))=0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Nat.cast_pow]
      exact hd
    have h2 : ((↑(r:ℤ):ZMod (p^2)))^2=0 := by
      rw [Int.cast_natCast,← Nat.cast_pow,ZMod.natCast_eq_zero_iff]
      exact pow_dvd_pow_of_dvd hpr 2
    have h5 : (p:ZMod (p^2))*r=0 := by
      rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff,pow_two]
      exact mul_dvd_mul_left _ hpr
    have hh := (secondResidue h2 (p/2)).1
    rw [h1,mul_zero,Int.cast_natCast] at hh
    rw [Nat.odd_iff] at ho
    have h3 : 2*(↑(p/2:ℕ):ZMod (p^2))+1=p := by
      have hh' := congrArg (fun n : ℕ => (n:ZMod (p^2))) (show 2*(p/2)+1=p by omega)
      push_cast at hh'
      exact hh'
    rw [h3] at hh
    have hz : (p:ZMod (p^2))*3=0 := by
      have h4 := congrArg (fun z => (-1:ZMod (p^2))^(p/2)*z) hh
      rw [mul_zero,← mul_assoc,← mul_assoc,← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul] at h4
      linear_combination -h4 + 2*(↑(p/2:ℕ):ZMod (p^2))*(↑(p/2:ℕ)+1)*h5
    have hd' : p^2 ∣ p*3 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast;exact hz)
    rw [pow_two] at hd'
    exact (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 3)).mp
      (Nat.dvd_of_mul_dvd_mul_left hp.pos hd')

  have largeFactor {p x : ℕ} (hp : p.Prime) (hx : p < x)
      (hall : ∀ q : ℕ, q.Prime → q ∣ x → q=p) : p^2 ∣ x := by
    have h₁ : 1 < x := hp.one_lt.trans hx
    obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd h₁.ne'
    obtain ⟨b,hb⟩ := (show p ∣ x by rw [← hall q hq hqd];exact hqd)
    have hb' : b ≠ 1 := by intro h;rw [h,mul_one] at hb;omega
    obtain ⟨w,hw,hwd⟩ := Nat.exists_prime_and_dvd hb'
    have he := hall w hw (hwd.trans (by rw [hb];exact dvd_mul_left b p))
    rw [hb,pow_two]
    exact mul_dvd_mul_left _ (he ▸ hwd)

  have firstLarge {p n h : ℕ} {r : ℤ} (hp : p.Prime) (ho : Odd p)
      (hr : (p:ℤ) ≤ r) (hx : px r (p/2) ∣ (n:ℤ)^h)
      (hn : (n:ℤ) ∣ r) : (p:ℤ)^2 ∣ px r (p/2) := by
    have h2 := hp.two_le
    have hlt := hr.trans_lt (beyond (r:=r) (by omega) (show 0 < p/2 by omega))
    let x := (px r (p/2)).toNat
    have he : (x:ℤ) = px r (p/2) := Int.toNat_of_nonneg (by omega)
    rw [← he] at hx hlt ⊢
    have hx' : x ∣ n^h := by exact_mod_cast hx
    suffices p^2 ∣ x by exact_mod_cast this
    apply largeFactor hp (by omega)
    intro q hq hqd
    have hqn := hq.dvd_of_dvd_pow (hqd.trans hx')
    have hqr := dvd_trans (show (q:ℤ) ∣ (n:ℤ) by exact_mod_cast hqn) hn
    have hqp := lengthDvd hqr (show (q:ℤ) ∣ px r (p/2) by rw [← he];exact_mod_cast hqd)
    rw [Nat.odd_iff] at ho
    rw [show 2*(p/2)+1=p by omega] at hqp
    exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp

  have forced {p n i h : ℕ} {r : ℤ} (hp : p.Prime)
      (hr : (p:ℤ) ≤ r) (hpr : (p:ℤ) ∣ r) (hpx : (p:ℤ) ∣ px r i)
      (hx : px r i ∣ (n:ℤ)^h) (hn : (n:ℤ) ∣ r) :
      Odd p ∧ (p:ℤ)^2 ∣ px r (p/2) ∧ ¬(p:ℤ)^2 ∣ r ∧
        ∃ j, i=p/2+(2*(p/2)+1)*j ∧ px (r*px r (p/2)^2) j ∣ (n:ℤ)^h := by
    obtain ⟨b,hb⟩ := lengthDvd hpr hpx
    have ho := (Nat.odd_mul.mp (show Odd (p*b) by rw [← hb];exact ⟨i,by ring⟩)).1
    obtain ⟨j,hj⟩ := firstIndex hp ho hpr hpx
    rw [hj,(compose r (p/2) j).1] at hx
    have hd := firstLarge hp ho hr (dvd_trans (dvd_mul_right _ _) hx) hn
    refine ⟨ho,hd,?_,j,hj,dvd_trans (dvd_mul_left _ _) hx⟩
    intro hd'
    rw [← Nat.cast_pow] at hd hd'
    have ht := lengthDvd hd' hd
    rw [Nat.odd_iff] at ho
    rw [show 2*(p/2)+1=p by omega] at ht
    have hl := Nat.le_of_dvd hp.pos ht
    nlinarith [hp.two_le]

  have pure {r i h : ℕ} (hr : 2 ≤ r) (hh : 0 < h) (he : px r i = (r:ℤ)^h) :
      r=3 ∧ h=2 := by
    have hpr : (r:ℤ) ∣ px r i := by rw [he];exact dvd_pow_self _ hh.ne'
    have hx : px r i ∣ (r:ℤ)^h := by rw [he]
    have hall : ∀ p : ℕ, p.Prime → p ∣ r → p=3 := by
      intro p hp hd
      have hd' : (p:ℤ) ∣ r := by exact_mod_cast hd
      have hl := Nat.le_of_dvd (by omega : 0 < r) hd
      obtain ⟨ho,h2,_⟩ := forced hp (by exact_mod_cast hl) hd' (hd'.trans hpr) hx (dvd_refl _)
      exact badSquare hd hp ho h2
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 by omega)
    have hp3 := hall p hp hd
    subst p
    have hl := Nat.le_of_dvd (by omega : 0 < r) hd
    have hd' : ((3:ℕ):ℤ) ∣ r := by exact_mod_cast hd
    obtain ⟨_,_,hn,j,hj,hxj⟩ := forced hp (by exact_mod_cast hl) hd' (hd'.trans hpr) hx (dvd_refl _)
    have hr3 : r=3 := by
      by_contra hne
      exact hn (by exact_mod_cast largeFactor hp (show 3 < r by omega) hall)
    subst r
    have hj0 : j=0 := by
      by_contra hne
      let R : ℤ := ↑(3:ℕ)*px (↑(3:ℕ)) (3/2)^2
      have hR : R=(3:ℤ)*9^2 := by rfl
      have hlt := beyond (r:=R) (by rw [hR];norm_num) (Nat.pos_of_ne_zero hne)
      have hz : 1 < (px R j).toNat := by omega
      obtain ⟨q,hq,hqd⟩ := Nat.exists_prime_and_dvd hz.ne'
      have he' : (q:ℤ) ∣ px R j := by
        rw [← Int.toNat_of_nonneg (show 0 ≤ px R j by omega)]
        exact_mod_cast hqd
      have hq' : q ∣ 3^h := by exact_mod_cast he'.trans hxj
      have hq3 := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hq')
      subst q
      have hR3 : ((3:ℕ):ℤ) ∣ R := by rw [hR];norm_num
      have hn' := (forced hp (by rw [hR];norm_num) hR3 he' hxj hR3).2.2.1
      exact hn' (by rw [hR];norm_num)
    rw [hj0] at hj
    have hi : i=0+1 := by omega
    rw [hi,nx,startX,startY] at he
    have he' : (3:ℤ)^h=3^2 := by norm_num at he ⊢;exact he.symm
    exact ⟨rfl,(pow_right_strictMono₀ (by decide : (1:ℤ)<3)).injective he'⟩

  have prevPell {r x y : ℕ} (hr : 2 ≤ r) (hx : 1 < x)
      (he : r*x^2 = (r-1)*y^2+1) :
      ∃ a b : ℕ, 0 < a ∧ a < x ∧ r*a^2 = (r-1)*b^2+1 ∧
        x=(2*r-1)*a+2*(r-1)*b ∧ y=2*r*a+(2*r-1)*b := by
    have hr1 : 1 ≤ r := by omega
    have hxy : x < y := by
      by_contra! h
      have h1 := Nat.mul_le_mul_left (r-1) (Nat.pow_le_pow_left h 2)
      have h2 := congrArg (fun z => z*x^2) (Nat.sub_add_cancel hr1)
      nlinarith only [he,h1,h2,hx]
    have hh : (r-1)*(2*x+1)+1 ≤ x^2 := by
      have hd := Nat.mul_le_mul_left (r-1) (Nat.pow_le_pow_left (show x+1 ≤ y from hxy) 2)
      have h2 := congrArg (fun z => z*x^2) (Nat.sub_add_cancel hr1)
      nlinarith only [he,hd,h2]
    have hx2 : 2*(r-1) < x := by
      by_contra! h
      nlinarith only [Nat.mul_le_mul_right x h,hh,Nat.zero_le (r-1)]
    let a := (2*r-1)*x - 2*(r-1)*y
    let b := (2*r-1)*y - 2*r*x
    have ha : 2*(r-1)*y < (2*r-1)*x := by
      have hh' : (2*(r-1)*y)^2 < ((2*r-1)*x)^2 := by
        zify [hr1,show 1 ≤ 2*r by omega] at he hx ⊢
        have ht : 0 < (x:ℤ)^2+4*((r:ℤ)-1) := by
          have hr' : (2:ℤ) ≤ r := by exact_mod_cast hr
          nlinarith
        nlinarith only [ht,congrArg (fun z => (4:ℤ)*((r:ℤ)-1)*z) he]
      exact lt_of_not_ge fun h => hh'.not_ge (Nat.pow_le_pow_left h 2)
    have hb : 2*r*x < (2*r-1)*y := by
      have hh' : (2*r*x)^2 < ((2*r-1)*y)^2 := by
        have hy2 : 2*r ≤ y := by omega
        zify [hr1,show 1 ≤ 2*r by omega] at he hr hy2 ⊢
        nlinarith only [congrArg (fun z => (4:ℤ)*r*z) he,hr,hy2,
          mul_self_le_mul_self (by positivity) hy2,mul_le_mul_of_nonneg_right hr
            (show 0 ≤ (r:ℤ) by positivity)]
      exact lt_of_not_ge fun h => hh'.not_ge (Nat.pow_le_pow_left h 2)
    have hlt : a < x := by
      have hh' := Nat.mul_lt_mul_of_pos_left hxy (show 0 < 2*(r-1) by omega)
      have h1 : (2*r-1)*x = 2*(r-1)*x+x := by rw [show 2*r-1=2*(r-1)+1 by omega];ring
      unfold a
      omega
    refine ⟨a,b,Nat.sub_pos_of_lt ha,hlt,?_⟩
    unfold a b
    zify [hr1,show 1 ≤ 2*r by omega,ha.le,hb.le] at he ⊢
    refine ⟨?_,?_,?_⟩
    · linear_combination he
    · ring
    · ring

  have pellAll {r x y : ℕ} (hr : 2 ≤ r) (hx : 0 < x)
      (he : r*x^2 = (r-1)*y^2+1) : ∃ i : ℕ, px r i = x ∧ py r i = y := by
    induction x using Nat.strong_induction_on generalizing y with
    | h x ih =>
      by_cases h1 : x=1
      · subst x
        rw [one_pow,mul_one] at he
        have hh : (r-1)*y^2=(r-1)*1 := by omega
        have hy := Nat.eq_of_mul_eq_mul_left (by omega : 0 < r-1) hh
        have hy' : y=1 := by nlinarith
        exact ⟨0,by simp [startX],by simp [hy',startY]⟩
      obtain ⟨a,b,ha,hax,hab,hx',hy'⟩ := prevPell hr (by omega : 1 < x) he
      obtain ⟨i,hi,hj⟩ := ih a hax ha hab
      zify [show 1 ≤ r by omega,show 1 ≤ 2*r by omega] at hx' hy'
      exact ⟨i+1,by rw [nx,hi,hj];exact hx'.symm,by rw [ny,hi,hj];exact hy'.symm⟩

  obtain ⟨y,hy⟩ := hs
  have he := geom_sum_mul_add (r-1) (2*h+1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ r),hy,← pow_two,pow_succ r (2*h),mul_comm 2 h,pow_mul] at he
  have hp : r*(r^h)^2 = (r-1)*y^2+1 := by nlinarith only [he]
  obtain ⟨i,hi,_⟩ := pellAll hr (pow_pos (by omega : 0 < r) _) hp
  rw [Nat.cast_pow] at hi
  exact pure hr hh hi

theorem squareRow {p h : ℕ} (hp : p.Prime) (hh : 0 < h)
    (hs : IsSquare (σ 1 (p^(2*h)))) : p=3 ∧ h=2 := by
  rw [sigma_one_apply_prime_pow hp] at hs
  exact repunit hp.two_le hh hs

theorem unmatched {x : ℕ} (hx : 0 < x) (hs : ¬IsSquare x) :
    ∃ q : ℕ, q.Prime ∧ q ∣ x ∧ Odd (x.factorization q) := by
  by_contra! hn
  apply hs
  refine ⟨∏ p ∈ x.primeFactors, p ^ (x.factorization p / 2), ?_⟩
  rw [← Finset.prod_mul_distrib]
  have hp := Nat.prod_factorization_pow_eq_self hx.ne'
  rw [Nat.prod_factorization_eq_prod_primeFactors] at hp
  refine hp.symm.trans (Finset.prod_congr rfl ?_)
  intro p h
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp h
  have he := hn p hp hd
  simp only [Nat.odd_iff] at he
  rw [← pow_add,show x.factorization p / 2 + x.factorization p / 2 = x.factorization p by omega]

theorem fromOdd {x q : ℕ} (ho : Odd (x.factorization q)) : q ∣ x := by
  by_contra h
  rw [Nat.factorization_eq_zero_of_not_dvd h,Nat.odd_iff] at ho
  omega

theorem matchOdd {x y q : ℕ} (hx : 0 < x) (hy : 0 < y) (hs : IsSquare (x*y))
    (ho : Odd (x.factorization q)) : Odd (y.factorization q) := by
  obtain ⟨z,hz⟩ := hs
  have h0 : z ≠ 0 := by intro h;rw [h,mul_zero] at hz;exact (Nat.mul_pos hx hy).ne' hz
  have he := congrArg (fun u : ℕ => u.factorization q) hz
  simp only [Nat.factorization_mul hx.ne' hy.ne',Nat.factorization_mul h0 h0,Finsupp.add_apply] at he
  rw [Nat.odd_iff] at ho ⊢
  omega

theorem oddSigmaOddBase {x : ℕ} (hx : Odd x) :
    Odd (σ 1 x) ↔ Odd (σ 0 x) := by
  rw [sigma_one_apply, sigma_zero_apply, Nat.odd_iff, Nat.odd_iff, Finset.sum_nat_mod]
  have h : ∀ d ∈ x.divisors, d % 2 = 1 :=
    fun d hd => Nat.odd_iff.mp (hx.of_dvd_nat (Nat.mem_divisors.mp hd).1)
  rw [Finset.sum_congr rfl h]
  simp

theorem squareOfOddTau {x : ℕ} (h : Odd (σ 0 x)) : IsSquare x := by
  induction x using Nat.recOnPrimeCoprime with
  | zero => exact ⟨0, by simp⟩
  | prime_pow p i hp =>
    rw [sigma_zero_apply_prime_pow hp, Nat.odd_iff] at h
    exact ⟨p ^ (i / 2), by rw [← pow_add, show i / 2 + i / 2 = i by omega]⟩
  | coprime a b _ _ hab ia ib =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab, Nat.odd_mul] at h
    exact (ia h.1).mul (ib h.2)

theorem oddSigmaSquare {x : ℕ} (hx : x ≠ 0) :
    Odd (σ 0 (x ^ 2)) ∧ Odd (σ 1 (x ^ 2)) := by
  induction x using Nat.recOnPrimeCoprime with
  | zero => contradiction
  | prime_pow p i hp =>
    rw [← pow_mul]
    have ht : Odd (σ 0 (p ^ (i * 2))) := by
      rw [sigma_zero_apply_prime_pow hp, Nat.odd_iff]; omega
    refine ⟨ht, ?_⟩
    rcases hp.eq_two_or_odd with rfl | ho
    · rw [sigma_one_apply_prime_pow hp, Nat.odd_iff]
      have h := geom_sum_mul_add (1 : ℕ) (i * 2 + 1)
      simp only [Nat.reduceAdd, mul_one, pow_succ] at h
      omega
    · exact (oddSigmaOddBase (Nat.odd_iff.mpr ho).pow).mpr ht
  | coprime a b ha hb hab ia ib =>
    have h₁ := ia (by omega)
    have h₂ := ib (by omega)
    rw [mul_pow, isMultiplicative_sigma.map_mul_of_coprime (hab.pow 2 2),
      isMultiplicative_sigma.map_mul_of_coprime (hab.pow 2 2)]
    exact ⟨h₁.1.mul h₂.1, h₁.2.mul h₂.2⟩


theorem primeWitness {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (ho : Odd (a+1))
    (he : ¬(p=3 ∧ a=4)) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ σ 1 (p^a) ∧ Odd ((σ 1 (p^a)).factorization q) := by
  rw [Nat.odd_iff] at ho
  have h2 : a=2*(a/2) := by omega
  have hs : ¬IsSquare (σ 1 (p^a)) := by
    intro h
    rw [h2] at h
    obtain ⟨h3,h4⟩ := squareRow hp (by omega : 0 < a/2) h
    exact he ⟨h3,by omega⟩
  obtain ⟨q,hq,hd,he'⟩ := unmatched (sigma_pos _ _ (pow_ne_zero _ hp.ne_zero)) hs
  have hodd : Odd (σ 1 (p^a)) := by
    rw [h2,mul_comm 2,pow_mul]
    exact (oddSigmaSquare (pow_ne_zero _ hp.ne_zero)).2
  exact ⟨q,hq,hodd.of_dvd_nat hd,hd,he'⟩

theorem blockSum (p t m : ℕ) :
    (∑ i ∈ Finset.range (t*m), p^i) =
      (∑ i ∈ Finset.range m, (p^t)^i) * (∑ i ∈ Finset.range t, p^i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ (fun i => (p^t)^i)]
    simp_rw [pow_add p (t*m)]
    rw [← Finset.mul_sum, add_mul, pow_mul]

theorem halfProduct {p b m : ℕ} (hp : p.Prime) (hm : b+1=2*m) :
    σ 1 (p^b)=(p^m+1)*σ 1 (p^(m-1)) ∧ p+1 ∣ σ 1 (p^b) := by
  rw [sigma_one_apply_prime_pow hp,hm]
  constructor
  · rw [mul_comm 2,blockSum,sigma_one_apply_prime_pow hp,Nat.sub_add_cancel (by omega : 1 ≤ m)]
    simp [Finset.sum_range_succ,add_comm]
  · rw [blockSum]
    have h : (∑ i ∈ Finset.range 2, p^i)=p+1 := by simp [Finset.sum_range_succ,add_comm]
    rw [h]
    exact dvd_mul_left _ _

theorem halfOdd {p b m u y : ℕ} (hp : p.Prime) (hop : Odd p) (hm : b+1=2*m)
    (hy : Odd y) (he : σ 1 (p^b)*u=2*y) :
    Odd m ∧ p ≠ 3 ∧ σ 1 (p^(m-1)) * ((p^m+1)/2) * u = y := by
  obtain ⟨hs,hd⟩ := halfProduct hp hm
  have h2 : 2 ∣ p^m+1 := by have := Nat.odd_iff.mp (show Odd (p^m) from hop.pow);omega
  have h4 : ¬4 ∣ σ 1 (p^b) := by
    intro h
    have h' := dvd_mul_of_dvd_left h u
    rw [he] at h'
    rw [Nat.odd_iff] at hy
    omega
  have h3 : p ≠ 3 := by intro h;apply h4;rw [h] at hd ⊢;exact hd
  rw [hs] at he
  have he' : σ 1 (p^(m-1)) * ((p^m+1)/2) * u = y := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < (2:ℕ))
    rw [← he,← mul_assoc,← mul_assoc,mul_comm 2, mul_assoc _ 2, Nat.mul_div_cancel' h2,
        mul_comm (σ 1 (p^(m-1)))]
  have hodd := (Nat.odd_mul.mp (Nat.odd_mul.mp (he'.symm ▸ hy :
    Odd (σ 1 (p^(m-1)) * ((p^m+1)/2) * u))).1).1
  rw [oddSigmaOddBase hop.pow,sigma_zero_apply_prime_pow hp,Nat.sub_add_cancel (by omega : 1 ≤ m)] at hodd
  exact ⟨hodd,h3,he'⟩

theorem separate {p m q : ℕ} (hp : p.Prime) (hop : Odd p) (hm : 0 < m) (hq : q.Prime)
    (ho : Odd q) (hd : q ∣ σ 1 (p^(m-1))) : ¬q ∣ (p^m+1)/2 := by
  intro h
  have hh := geom_sum_mul_add (p-1) m
  rw [Nat.sub_add_cancel hp.one_lt.le] at hh
  have hd' := dvd_mul_of_dvd_left hd (p-1)
  rw [sigma_one_apply_prime_pow hp,Nat.sub_add_cancel hm] at hd'
  have h1 : q ∣ p^m+1 := by
    have h2 : 2 ∣ p^m+1 := by
      have hh' : Odd (p^m) := hop.pow
      rw [Nat.odd_iff] at hh'
      omega
    rw [← Nat.mul_div_cancel' h2]
    exact dvd_mul_of_dvd_right h _
  rw [← hh,add_assoc] at h1
  have hq2 : q ∣ 2 := (Nat.dvd_add_right hd').mp h1
  have he := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2
  rw [Nat.odd_iff] at ho
  omega

theorem lengthCost {q p m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hm : 1 < m) (hmo : Odd m) (ho : Odd q) (hd : q ∣ σ 1 (p^(m-1))) :
    (q ∣ m ∧ q ∣ p-1) ∨ 2*m.minFac+1 ≤ q := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hd' := hd
  rw [sigma_one_apply_prime_pow hp,Nat.sub_add_cancel hm.le] at hd'
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd'
  push_cast at hz
  by_cases h : (p:ZMod q)=1
  · rw [h] at hz
    left
    refine ⟨(ZMod.natCast_eq_zero_iff _ _).mp (by simpa using hz),?_⟩
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hp.one_lt.le,h,Nat.cast_one,sub_self]
  right
  have he : (p:ZMod q)^m=1 := by
    have h1 := geom_sum_mul (p:ZMod q) m
    rw [hz,zero_mul] at h1
    exact sub_eq_zero.mp h1.symm
  have h0 : (p:ZMod q) ≠ 0 := by
    intro h0
    rw [h0,zero_pow (by omega : m ≠ 0)] at he
    exact zero_ne_one he
  let d := orderOf (p:ZMod q)
  have hdm : d ∣ m := orderOf_dvd_of_pow_eq_one he
  have hdq : d ∣ q-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h0)
  have hd1 : d ≠ 1 := fun e => h (orderOf_eq_one_iff.mp e)
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdm (by omega)
  have hl := Nat.minFac_le_of_dvd (by omega : 2 ≤ d) hdm
  have hd2 : 2*d ∣ q-1 := (Nat.coprime_two_left.mpr (hmo.of_dvd_nat hdm)).mul_dvd_of_dvd_of_dvd
    (by rw [Nat.odd_iff] at ho;omega) hdq
  have hh := Nat.le_of_dvd (by have := hq.two_le;omega : 0 < q-1) hd2
  omega

theorem essential {p b m y u : ℕ} (hp : p.Prime) (hop : Odd p)
    (hm : b+1=2*m) (hm1 : 1 < m) (hy : Odd y) (hs : IsSquare y) (hu : 0 < u)
    (he : σ 1 (p^b)*u=2*y) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ q ∣ y ∧ q ∣ u ∧ Odd (u.factorization q) ∧
      Odd ((σ 1 (p^(m-1))).factorization q) ∧ ¬q ∣ (p^m+1)/2 ∧ m.minFac ≤ q ∧
        ((q ∣ m ∧ q ∣ p-1) ∨ 2*m.minFac+1 ≤ q) := by
  obtain ⟨hmo,hne,h⟩ := halfOdd hp hop hm hy he
  have hml : m-1+1=m := by omega
  obtain ⟨q,hq,ho,hd,hodd⟩ := primeWitness hp (by omega : 0 < m-1)
    (by rw [hml];exact hmo) (fun hh => hne hh.1)
  have hsep := separate hp hop (by omega : 0 < m) hq ho hd
  have ha := sigma_pos 1 _ (pow_ne_zero (m-1) hp.ne_zero)
  have hB : 0 < (p^m+1)/2 := by have := pow_pos hp.pos m;omega
  have hx : Odd ((σ 1 (p^(m-1))*((p^m+1)/2)).factorization q) := by
    rw [Nat.factorization_mul ha.ne' hB.ne',Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hsep,add_zero]
    exact hodd
  have hu' := matchOdd (Nat.mul_pos ha hB) hu (by rwa [h]) hx
  have hdu := fromOdd hu'
  have hq' := lengthCost hp hq hm1 hmo ho hd
  refine ⟨q,hq,ho,by rw [← h];exact dvd_mul_of_dvd_right hdu _,hdu,hu',hodd,hsep,?_,hq'⟩
  rcases hq' with hh|hh
  · exact Nat.minFac_le_of_dvd hq.two_le hh.1
  omega

theorem doubleRow (q b j : ℕ) :
    ∃ c : ℕ, 2*(∑ i ∈ Finset.range (j+1), (1+q*b)^i) =
      (j+1)*(2+j*q*b)+q^2*c := by
  induction j with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨c*(1+q*b)+(j+1)*j*b^2,?_⟩
    rw [Finset.sum_range_succ']
    simp_rw [pow_succ]
    rw [← Finset.sum_mul,pow_zero,mul_add,← mul_assoc,hc]
    ring

theorem stripPrimeLength {q p : ℕ} (hq : q.Prime) (ho : Odd q)
    (hd : q ∣ ∑ i ∈ Finset.range q, p^i) :
    ∃ z : ℕ, q.Coprime z ∧ (∑ i ∈ Finset.range q, p^i) = q*z := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hz : (∑ j ∈ Finset.range q, (p : ZMod q) ^ j) = 0 := by
    have h := (ZMod.natCast_eq_zero_iff (∑ j ∈ Finset.range q, p ^ j) q).mpr hd
    simpa only [Nat.cast_sum, Nat.cast_pow] using h
  have hp : (p:ZMod q) = 1 := by
    have h := geom_sum_mul (p:ZMod q) q
    rw [hz,zero_mul,ZMod.pow_card] at h
    exact sub_eq_zero.mp h.symm
  have hv := congrArg ZMod.val hp
  rw [ZMod.val_natCast,ZMod.val_one] at hv
  let b := p/q
  have hpb : p=1+q*b := by rw [← hv];exact (Nat.mod_add_div _ _).symm
  obtain ⟨z,hz'⟩ := hd
  refine ⟨z,hq.coprime_iff_not_dvd.mpr ?_,hz'⟩
  obtain ⟨c,hc⟩ := doubleRow q b (q-1)
  rw [Nat.sub_add_cancel hq.one_lt.le,← hpb,hz'] at hc
  have hh : 2*z=2+q*((q-1)*b+c) := by
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    calc
      _ = 2*(q*z) := by ring
      _ = _ := hc.trans (by ring)
  intro hd'
  have hh' := dvd_mul_of_dvd_right hd' 2
  rw [hh] at hh'
  have ht : q ∣ 2 := (Nat.dvd_add_left (dvd_mul_right q _)).mp hh'
  have h2 := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ht
  rw [Nat.odd_iff] at ho
  omega

theorem nearDivisor {q p t : ℕ} (hq : q.Prime) (ho : Odd q) (ht : 0 < t)
    (hc : (p:ZMod q) = 1) :
    ∃ d y : ℕ, d ∣ t ∧ q.Coprime y ∧ (∑ i ∈ Finset.range t, p^i) = d*y := by
  induction t using Nat.strong_induction_on generalizing p with
  | h t ih =>
    by_cases hd : q ∣ t
    · obtain ⟨j,hj⟩ := hd
      have hj0 : 0 < j := Nat.pos_of_ne_zero (fun h => by rw [hj,h,mul_zero] at ht;omega)
      have hjt : j < t := by rw [hj];exact lt_mul_of_one_lt_left hj0 hq.one_lt
      have hcj : (↑(p^q):ZMod q) = 1 := by rw [Nat.cast_pow,hc,one_pow]
      obtain ⟨d,y,hd,hy,he⟩ := ih j hjt (p:=p^q) hj0 hcj
      rw [hj,blockSum,he]
      by_cases hv : q ∣ ∑ i ∈ Finset.range q, p^i
      · obtain ⟨z,hz,hz'⟩ := stripPrimeLength hq ho hv
        refine ⟨q*d,y*z,Nat.mul_dvd_mul (dvd_refl q) hd,hy.mul_right hz,?_⟩
        rw [hz'];ring
      exact ⟨d,y*(∑ i ∈ Finset.range q, p^i),hd.trans (dvd_mul_left j q),
        hy.mul_right (hq.coprime_iff_not_dvd.mpr hv),mul_assoc _ _ _⟩
    refine ⟨1,_,one_dvd _,hq.coprime_iff_not_dvd.mpr ?_,(one_mul _).symm⟩
    intro h
    apply hd
    rw [← ZMod.natCast_eq_zero_iff] at h ⊢
    simpa [Nat.cast_sum,hc] using h

theorem shiftGeom {r a : ℕ} (hr : r.Prime) :
    σ 1 (r^(a+1)) = r * σ 1 (r^a) + 1 := by
  rw [sigma_one_apply_prime_pow hr,sigma_one_apply_prime_pow hr,Finset.sum_range_succ']
  simp_rw [pow_succ']
  rw [← Finset.mul_sum,pow_zero]

theorem remainsOne {r : ℕ} (hr : r.Prime) (a : ℕ) :
    (σ 1 (r^a):ZMod r) = 1 := by
  cases a with
  | zero => simp
  | succ a =>
    rw [shiftGeom hr,Nat.cast_add,Nat.cast_mul,
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl r),zero_mul,zero_add,Nat.cast_one]

theorem backPower {r a p b : ℕ} (hr : r.Prime) (ho : Odd r) (ha : 2 ≤ a)
    (hp : p.Prime) (hd : r^a ∣ σ 1 (p^b)) {e : ℕ} (he : σ 1 (r^a) = p^e) :
    r^(a-1) ∣ b+1 ∧ r^a ∣ (b+1)^2 := by
  have h1 : (p:ZMod (r^a))^(b+1) = 1 := by
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [sigma_one_apply_prime_pow hp,Nat.cast_sum] at hh
    simp only [Nat.cast_pow] at hh
    have hg := geom_sum_mul (p:ZMod (r^a)) (b+1)
    rw [hh,zero_mul] at hg
    exact sub_eq_zero.mp hg.symm
  have h2 : (σ 1 (r^a):ZMod (r^a))^(b+1) = 1 := by
    rw [he,Nat.cast_pow,← pow_mul,mul_comm e,pow_mul,h1,one_pow]
  have h3 := geom_sum_mul (σ 1 (r^a):ZMod (r^a)) (b+1)
  rw [h2,sub_self] at h3
  let t := σ 1 (r^(a-1))
  let G := ∑ j ∈ Finset.range (b+1), (σ 1 (r^a))^j
  have h4 : σ 1 (r^a) = r*t+1 := by
    have h := shiftGeom hr (a:=a-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at h
    exact h
  have h5 : r^a ∣ G*(r*t) := by
    rw [← ZMod.natCast_eq_zero_iff]
    have h6 : (σ 1 (r^a):ZMod (r^a))-1 = (↑(r*t:ℕ):ZMod (r^a)) := by
      rw [h4,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
    rw [h6] at h3
    unfold G
    rw [Nat.cast_mul,Nat.cast_sum]
    simp_rw [Nat.cast_pow]
    exact h3
  have htc : r.Coprime t := by
    rw [hr.coprime_iff_not_dvd,← ZMod.natCast_eq_zero_iff]
    have : Fact r.Prime := ⟨hr⟩
    rw [show (t:ZMod r)=1 from remainsOne hr (a-1)]
    exact one_ne_zero
  rw [← mul_assoc] at h5
  have h7 := (htc.pow_left _).dvd_of_dvd_mul_right h5
  have h8 : r^(a-1) ∣ G := by
    apply Nat.dvd_of_mul_dvd_mul_right hr.pos
    rwa [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ a)]
  obtain ⟨d,u,hdu,hco,hg⟩ := nearDivisor hr ho (Nat.succ_pos b) (remainsOne hr a)
  change G=d*u at hg
  rw [hg] at h8
  have h9 := ((hco.pow_left _).dvd_of_dvd_mul_right h8).trans hdu
  refine ⟨h9,?_⟩
  exact (pow_dvd_pow r (by omega : a ≤ (a-1)*2)).trans
    (by rw [pow_mul];exact pow_dvd_pow_of_dvd h9 2)

theorem larger {n : ℕ} (hn : 1 < n) : n < σ 1 n := by
  have h1 : 1 ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩
  have hn' : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _,by omega⟩
  have hi : ({1,n} : Finset ℕ) ⊆ n.divisors := by
    intro x h
    simp at h
    rcases h with rfl|rfl
    · exact h1
    exact hn'
  rw [sigma_one_apply]
  apply lt_of_lt_of_le _ (Finset.sum_le_sum_of_subset (f:=fun d => d) hi)
  rw [Finset.sum_insert (by simpa using hn.ne),Finset.sum_singleton]
  omega

theorem backAll {y p b c : ℕ} (hy : 0 < y) (ho : Odd y) (ht : Odd (σ 0 y))
    (hp : p.Prime) (hd : y ∣ σ 1 (p^b)) (he : σ 1 y ∣ p^c) :
    y ∣ (b+1)^2 := by
  induction y using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow r a hr =>
    by_cases ha : a=0
    · simp [ha]
    have hro : Odd r := ho.of_dvd_nat (dvd_pow_self r ha)
    rw [sigma_zero_apply_prime_pow hr,Nat.odd_iff] at ht
    obtain ⟨e,_,he'⟩ := (Nat.dvd_prime_pow hp).mp he
    exact (backPower hr hro (by omega : 2 ≤ a) hp hd he').2
  | coprime a d ha hd' hc ia ib =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hc,Nat.odd_mul] at ht
    rw [isMultiplicative_sigma.map_mul_of_coprime hc] at he
    rw [Nat.odd_mul] at ho
    exact hc.mul_dvd_of_dvd_of_dvd
      (ia (by omega) ho.1 ht.1 ((dvd_mul_right _ _).trans hd) ((dvd_mul_right _ _).trans he))
      (ib (by omega) ho.2 ht.2 ((dvd_mul_left _ _).trans hd) ((dvd_mul_left _ _).trans he))

theorem smallSquare {p b : ℕ} (hp : 3 ≤ p) (hb : 1 ≤ b) : (b+1)^2 < 2*p^b := by
  induction b, hb using Nat.le_induction with
  | base => rw [pow_one];nlinarith
  | succ b hb ih =>
    rw [pow_succ p]
    nlinarith only [ih,hb,Nat.mul_le_mul_left (p^b) hp, Nat.mul_le_mul hb hb]

theorem strongSpecial {p b y : ℕ} (hp : p.Prime) (hop : Odd p) (hb : Odd b)
    (hy : 0 < y) (hyo : Odd y) (hc : p.Coprime y) (he : (p^b*y).Perfect) :
    ∃ u : ℕ, Odd u ∧ 3 ≤ u ∧ σ 1 y = p^b*u ∧ σ 1 (p^b)*u = 2*y ∧ 3*p^b < 2*y := by
  have hp0 := hp.pos
  have hp3 : 3 ≤ p := by have := hp.two_le;rw [Nat.odd_iff] at hop;omega
  have hb0 : 1 ≤ b := by rw [Nat.odd_iff] at hb;omega
  have h0 : σ 1 (p^b)*σ 1 y = 2*(p^b*y) := by
    have hh := (Nat.perfect_iff_sum_divisors_eq_two_mul
      (by positivity : 0 < p^b*y)).mp he
    rwa [← sigma_one_apply,isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left _)] at hh
  have hcp : (p^b).Coprime (σ 1 (p^b)) := by
    apply Nat.Coprime.pow_left
    rw [hp.coprime_iff_not_dvd,← ZMod.natCast_eq_zero_iff,remainsOne hp]
    have : Fact p.Prime := ⟨hp⟩
    exact one_ne_zero
  have h1 : p^b ∣ σ 1 y := hcp.dvd_of_dvd_mul_left
    (by rw [h0];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  obtain ⟨u,hu⟩ := h1
  have h2 : σ 1 (p^b)*u = 2*y := by
    rw [hu] at h0
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hp0 b)
    exact (Eq.trans (by ring) (h0.trans (by ring)))
  have hbe : 2 ∣ b+1 := by rw [Nat.odd_iff] at hb;omega
  have he2 : 2 ∣ σ 1 (p^b) := by
    rw [← even_iff_two_dvd,← Nat.not_odd_iff_even,oddSigmaOddBase (hop.pow),sigma_zero_apply_prime_pow hp]
    exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hbe)
  have huodd : Odd u := by
    rw [← Nat.not_even_iff_odd,even_iff_two_dvd]
    intro h
    have h4 : 4 ∣ 2*y := h2 ▸ Nat.mul_dvd_mul he2 h
    rw [Nat.odd_iff] at hyo
    omega
  have hlt : p^b < σ 1 (p^b) := larger (one_lt_pow₀ hp.one_lt (by omega))
  have hne : u ≠ 1 := by
    intro hu1
    rw [hu1,mul_one] at hu h2
    have ht := (oddSigmaOddBase hyo).mp (show Odd (σ 1 y) by rw [hu];exact hop.pow)
    have h3 := backAll (b:=b) hy hyo ht hp (by rw [h2];exact dvd_mul_left _ _) (dvd_of_eq hu)
    have h4 : 4 ∣ (b+1)^2 := by rw [pow_two];exact Nat.mul_dvd_mul hbe hbe
    have hc4 : (4:ℕ).Coprime y := by
      simpa only [show (2:ℕ)^2=4 by decide] using (Nat.coprime_two_left.mpr hyo).pow_left 2
    have h5 := Nat.le_of_dvd (by positivity) (hc4.mul_dvd_of_dvd_of_dvd h4 h3)
    have h6 := smallSquare hp3 hb0
    omega
  have hu3 : 3 ≤ u := by rw [Nat.odd_iff] at huodd;omega
  refine ⟨u,huodd,hu3,hu,h2,?_⟩
  rw [← h2,mul_comm 3]
  exact (Nat.mul_le_mul_left _ hu3).trans_lt (Nat.mul_lt_mul_of_pos_right hlt (by omega))

theorem specialBound {p b m y : ℕ} (hp : p.Prime) (hop : Odd p) (hb : Odd b)
    (hy : 0 < y) (hyo : Odd y) (hc : p.Coprime y) (he : (p^b*y).Perfect)
    (hm : b+1=2*m) (hm1 : 1 < m) :
    ∃ u q : ℕ, Odd u ∧ 3 ≤ u ∧ σ 1 y = p^b*u ∧ σ 1 (p^b)*u = 2*y ∧
      q.Prime ∧ Odd q ∧ q ∣ y ∧ q ∣ u ∧ Odd (u.factorization q) ∧
      Odd ((σ 1 (p^(m-1))).factorization q) ∧ ¬q ∣ (p^m+1)/2 ∧
      ((q ∣ m ∧ q ∣ p-1) ∨ 2*m.minFac+1 ≤ q) ∧
      m.minFac ≤ q ∧ m.minFac*p^b < 2*y ∧
      (m.Coprime (p-1) → (2*m.minFac+1)*p^b < 2*y) := by
  obtain ⟨u,hu,hu3,hs,hg,_⟩ := strongSpecial hp hop hb hy hyo hc he
  have hty := (oddSigmaOddBase hyo).mp (show Odd (σ 1 y) by rw [hs];exact hop.pow.mul hu)
  obtain ⟨q,hq,ho,hqy,hqu,hv,hv',hn,hl,hcase⟩ :=
    essential hp hop hm hm1 hyo (squareOfOddTau hty) (by omega) hg
  have hqle := Nat.le_of_dvd (by omega : 0 < u) hqu
  have hlt : p^b < σ 1 (p^b) := larger (one_lt_pow₀ hp.one_lt (by omega))
  have hqbound : q*p^b < 2*y := by
    rw [← hg,mul_comm q]
    exact (Nat.mul_le_mul_left _ hqle).trans_lt (Nat.mul_lt_mul_of_pos_right hlt (by omega))
  refine ⟨u,q,hu,hu3,hs,hg,hq,ho,hqy,hqu,hv,hv',hn,hcase,hl,
    (Nat.mul_le_mul_right _ hl).trans_lt hqbound,?_⟩
  intro hcp
  rcases hcase with ⟨h1,h2⟩|h2
  · have hgcd := Nat.dvd_gcd h1 h2
    rw [hcp.gcd_eq_one] at hgcd
    exact False.elim (hq.ne_one (Nat.eq_one_of_dvd_one hgcd))
  exact (Nat.mul_le_mul_right _ h2).trans_lt hqbound

lemma totientGap {n : ℕ} (hn : 1 < n) : sigma 1 n * n.totient < n*n := by
  have pos : 0 < n := by omega
  let S := n.primeFactors
  let A (p : ℕ) := ∑ j ∈ Finset.range (n.factorization p + 1), p^j
  have pn (p) (hp : p ∈ S) : p.Prime := (Nat.mem_primeFactors.mp hp).1
  have ne : S.Nonempty := ⟨n.minFac,Nat.mem_primeFactors.mpr
    ⟨Nat.minFac_prime (by omega),Nat.minFac_dvd n,pos.ne'⟩⟩
  have fac (p) (hp : p ∈ S) : A p*(p-1)+1=p^n.factorization p*p := by
    have h := geom_sum_mul_add (p-1) (n.factorization p+1)
    rw [Nat.sub_add_cancel (pn p hp).one_lt.le, pow_succ] at h
    exact h
  have hcomp : (∏ p ∈ S, (A p*(p-1))) < ∏ p ∈ S, (p^n.factorization p*p) := by
    apply Finset.prod_lt_prod_of_nonempty _ _ ne
    · intro p hp
      have h := fac p hp
      have ho := (pn p hp).one_lt
      have : 1 < p^n.factorization p*p := by
        exact lt_of_lt_of_le ho (Nat.le_mul_of_pos_left _ (pow_pos (pn p hp).pos _))
      omega
    · intro p hp
      have := fac p hp
      omega
  have hs : sigma 1 n = ∏ p ∈ S, A p := by
    rw [sigma_one_apply,Nat.sum_divisors pos.ne']
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, ← hs] at hcomp
  have hfac : (∏ p ∈ S, p ^ n.factorization p) = n := (Nat.prod_primeFactors_pow_factorization pos.ne').symm
  rw [hfac] at hcomp
  apply Nat.lt_of_mul_lt_mul_right (a:=∏ p ∈ S, p)
  calc
    _ = sigma 1 n * (n.totient * ∏ p ∈ S, p) := by ring
    _ = sigma 1 n * (n * ∏ p ∈ S, (p-1)) := by rw [show n.totient * (∏ p ∈ S, p) = _ from Nat.totient_mul_prod_primeFactors n]
    _ = (sigma 1 n * ∏ p ∈ S, (p-1))*n := by ring
    _ < (n * ∏ p ∈ S, p)*n := Nat.mul_lt_mul_of_pos_right hcomp pos
    _ = _ := by ring

theorem otherOrder {q r j : ℕ} (hr : r.Prime) (ho : Odd r) (hj : 1 < j)
    (hj' : Odd j) (hd : r ∣ (q^j+1)/2) (hq : Odd q) :
    r ∣ q+1 ∨ 2*j.minFac+1 ≤ r := by
  let _ : Fact r.Prime := ⟨hr⟩
  have htwo : 2 ∣ q^j+1 := by have := Nat.odd_iff.mp (show Odd (q^j) from hq.pow); omega
  have hd' : r ∣ q^j+1 := by
    rw [← Nat.mul_div_cancel' htwo]
    exact dvd_mul_of_dvd_right hd _
  have he : ((q : ZMod r)^j)+1=0 := by
    have hh := (ZMod.natCast_eq_zero_iff _ _).mpr hd'
    push_cast at hh
    exact hh
  have hh : (-(q : ZMod r))^j = 1 := by
    rw [hj'.neg_pow,neg_eq_iff_add_eq_zero]
    exact he
  by_cases hb : -(q : ZMod r) = 1
  · left
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one]
    exact neg_eq_iff_add_eq_zero.mp hb
  right
  have hz : -(q : ZMod r) ≠ 0 := by
    intro e
    rw [e,zero_pow (by omega : j ≠ 0)] at hh
    exact zero_ne_one hh
  let d := orderOf (-(q:ZMod r))
  have hdj : d ∣ j := orderOf_dvd_of_pow_eq_one hh
  have hdr : d ∣ r-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz)
  have hd1 : d ≠ 1 := fun h => hb (orderOf_eq_one_iff.mp h)
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdj (by omega)
  have hl := Nat.minFac_le_of_dvd (by omega : 2 ≤ d) hdj
  have hd2 : 2*d ∣ r-1 := (Nat.coprime_two_left.mpr (hj'.of_dvd_nat hdj)).mul_dvd_of_dvd_of_dvd
    (by rw [Nat.odd_iff] at ho;omega) hdr
  have := Nat.le_of_dvd (by have := hr.two_le; omega : 0 < r-1) hd2
  omega

theorem squareModEight {q j : ℕ} (hq : q%4=1) (hj : Odd j) (hs : IsSquare ((q^j+1)/2)) :
    q%8=1 := by
  have sq (v : ℕ) (hv : Odd v) : v^2%8=1 := by
    rw [Nat.odd_iff] at hv
    rw [Nat.pow_mod]
    have h : v%8=1 ∨ v%8=3 ∨ v%8=5 ∨ v%8=7 := by omega
    rcases h with h|h|h|h <;> rw [h]
  have qo : Odd q := Nat.odd_iff.mpr (by omega)
  have hpow : q^j%8=q%8 := by
    obtain ⟨t,ht⟩ := hj
    rw [ht,pow_succ,pow_mul,Nat.mul_mod,Nat.pow_mod (q^2),
      sq _ qo,one_pow,show (1:ℕ)%8=1 by decide,one_mul,Nat.mod_mod]
  obtain ⟨z,hz⟩ := hs
  have hm : z^2%4=0 ∨ z^2%4=1 := by
    rw [Nat.pow_mod]
    have h : z%4=0 ∨ z%4=1 ∨ z%4=2 ∨ z%4=3 := by omega
    rcases h with h|h|h|h <;> rw [h] <;> decide
  rw [← pow_two] at hz
  have := Nat.odd_iff.mp (show Odd (q^j) from qo.pow)
  omega

end SpecialPrime

open SpecialPrime

/-- A square second factor forces the base into one class modulo eight. -/
def H1 : Prop :=
  ∀ q k j u p : ℕ, q.Prime → q%4=1 → k%4=1 → k+1=2*j → Odd j → 1<j →
    let A := σ 1 (q^(j-1))
    let B := (q^j+1)/2
    let Y := A*B*u
    Odd Y → IsSquare Y → q.Coprime Y → Odd u → 3 ≤ u →
    q^k * Y.totient < A*B*Y →
    p.Prime → Odd p → p ∣ A → ¬p ∣ B → p ∣ u →
    Odd (A.factorization p) → Odd (u.factorization p) →
    ((p ∣ j ∧ p ∣ q-1) ∨ 2*j.minFac+1 ≤ p) → j.minFac ≤ p →
    q%8=1 → IsSquare B → p*q^k < 2*Y → σ 1 Y ≠ q^k*u

/-- Otherwise the two primes are distinct, and both must divide the cofactor. -/
def H2 : Prop :=
  ∀ q k j u p : ℕ, q.Prime → q%4=1 → k%4=1 → k+1=2*j → Odd j → 1<j →
    let A := σ 1 (q^(j-1))
    let B := (q^j+1)/2
    let Y := A*B*u
    Odd Y → IsSquare Y → q.Coprime Y → Odd u → 3 ≤ u →
    q^k * Y.totient < A*B*Y →
    p.Prime → Odd p → p ∣ A → ¬p ∣ B → p ∣ u →
    Odd (A.factorization p) → Odd (u.factorization p) →
    ((p ∣ j ∧ p ∣ q-1) ∨ 2*j.minFac+1 ≤ p) → j.minFac ≤ p →
    ¬IsSquare B → ∀ r : ℕ, r.Prime → Odd r → r ≠ p → ¬r ∣ A → r ∣ B →
    Odd (B.factorization r) → Odd (u.factorization r) →
    (r ∣ q+1 ∨ 2*j.minFac+1 ≤ r) →
    p*r ∣ u → p*r*q^k < 2*Y → σ 1 Y ≠ q^k*u

theorem main : H1 → H2 → type_of% @OMA.S_mse_833507.main := by
  intro one two N q k n hN he hq hmod hk cop eq
  by_contra hne
  let j := (k+1)/2
  have hj : k+1=2*j := by dsimp [j]; omega
  have hj1 : 1 < j := by omega
  have ko : Odd k := Nat.odd_iff.mpr (by omega)
  have qo : Odd q := Nat.odd_iff.mpr (by omega)
  rw [eq] at hN he
  have yo : Odd (n^2) := (Nat.odd_mul.mp hN).2
  have cp : q.Coprime (n^2) := cop.pow_right 2
  obtain ⟨u,p,uo,ul,hs,hg,hp,po,_,pu,oup,oap,npb,branch,jp,_,_⟩ :=
    specialBound hq qo ko yo.pos yo cp he hj hj1
  obtain ⟨jo,_,prod⟩ := halfOdd hq qo hj yo hg
  let A := σ 1 (q^(j-1))
  let B := (q^j+1)/2
  let Y := A*B*u
  change Y = n^2 at prod
  have ysq : IsSquare Y := ⟨n,prod.trans (pow_two n)⟩
  have oy : Odd Y := prod.symm ▸ yo
  have cyc : q.Coprime Y := by rw [prod]; exact cp
  have sy : σ 1 Y = q^k*u := by rw [prod]; exact hs
  have hd : p ∣ A := fromOdd oap
  have up : 0 < u := by omega
  have ap : 0 < A := sigma_pos 1 _ (pow_ne_zero _ hq.ne_zero)
  have bp : 0 < B := by dsimp [B]; have := pow_pos hq.pos j; omega
  have size : 1 < Y := lt_of_lt_of_le (show 1 < u by omega)
    (Nat.le_mul_of_pos_left u (Nat.mul_pos ap bp))
  have phi : q^k*Y.totient < A*B*Y := by
    have h := totientGap size
    rw [sy,mul_right_comm] at h
    apply Nat.lt_of_mul_lt_mul_right (a:=u)
    calc
      _ < Y*Y := h
      _ = _ := by unfold Y; ring
  have cost {c : ℕ} (hc : c ∣ u) : c*q^k < 2*Y := by
    rw [prod, ← hg, mul_comm c]
    have less := larger (one_lt_pow₀ hq.one_lt (show k ≠ 0 by omega))
    exact (Nat.mul_le_mul_left _ (Nat.le_of_dvd up hc)).trans_lt (Nat.mul_lt_mul_of_pos_right less up)
  by_cases sq : IsSquare B
  · exact one q k j u p hq hmod hk hj jo hj1 oy ysq cyc uo ul phi hp po hd npb pu oap oup
      branch jp (squareModEight hmod jo sq) sq (cost pu) sy
  obtain ⟨r,hr,rb,obr⟩ := unmatched bp sq
  have ro : Odd r := ((Nat.odd_mul.mp (Nat.odd_mul.mp
    (show Odd (A*B*u) from oy)).1).2).of_dvd_nat rb
  have nra : ¬ r ∣ A := fun ra => separate hq qo (show 0 < j by omega) hr ro ra rb
  have diff : r ≠ p := by rintro rfl; exact npb rb
  have hv : Odd ((A*B).factorization r) := by
    rw [Nat.factorization_mul ap.ne' bp.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd nra,zero_add]
    exact obr
  have our := matchOdd (Nat.mul_pos ap bp) up ysq hv
  have pair : p*r ∣ u :=
    ((Nat.coprime_primes hp hr).mpr diff.symm).mul_dvd_of_dvd_of_dvd pu (fromOdd our)
  exact two q k j u p hq hmod hk hj jo hj1 oy ysq cyc uo ul phi hp po hd npb pu oap oup
    branch jp sq r hr ro diff nra rb obr our (otherOrder hr ro hj1 jo rb qo) pair (cost pair) sy

end OMA.R_mse_833507_R1
