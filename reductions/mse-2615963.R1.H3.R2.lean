import OMAReductions.R_mse_2615963_R1
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.SplitIfs
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.PrimeFin

/-!
# Chebyshev congruence: two exceptional primes for each large divisor

Credit: @kimihiro64. The lower bound 1 < n is retained on both branches.
The finite field calculation and the small-support arguments below come
from merged proofs, with the arithmetic restrictions used simultaneously.
-/

namespace OMA.R_mse_2615963_R1_H3_R2

-- Adapted from @physbuzz, PR 12644, reductions/mse-2615963.R2.lean.
namespace ChebyshevTest
open Finset
open PowerSeries
variable {R : Type*} [CommRing R]

lemma chebSeries_mul (x : R) :
    (mk fun n => (Polynomial.Chebyshev.C R (n:ℤ)).eval x)*(1-C x*X+X^2)=C (2:R)-C x*X := by
  rw [mul_add,mul_sub,mul_one,←mul_assoc]
  ext n
  simp only [map_add,map_sub]
  cases n with
  | zero => simp [coeff_mk,coeff_zero_eq_constantCoeff]
  | succ n =>
    cases n with
    | zero => simp [coeff_mk,coeff_mul_X_pow',coeff_mul_C,coeff_C] <;> ring
    | succ n =>
      rw [show n+1+1=n+2 by omega]
      simp [coeff_mk,coeff_mul_X_pow',coeff_C,Polynomial.Chebyshev.C_add_two]
      <;> ring

lemma indicator_mul {r : ℕ} (hr : 0<r) : (mk (fun n => if r ∣ n then 1 else 0) : PowerSeries R)*(1-X^r)=1 := by
  rw [mul_sub,mul_one]
  ext n
  simp only [map_sub,coeff_mul_X_pow',coeff_mk,coeff_one]
  by_cases zero : n=0
  · subst n; simp [show ¬r≤0 by omega]
  · rw [if_neg zero]
    by_cases h : r≤n
    · obtain ⟨a,e⟩ : ∃ a, n=a+r := ⟨n-r,by omega⟩
      simp [h,e]
    · simp [h,show ¬ r ∣ n from fun dv => h (Nat.le_of_dvd (Nat.pos_of_ne_zero zero) dv)]

end ChebyshevTest

namespace ChebyshevTest
open Finset Polynomial
variable {p : ℕ} [Fact p.Prime]

lemma split_field : (∏ x : (ZMod p), (X-C x)) = X^p-X := by
  have hp := (Fact.out : Nat.Prime p).one_lt
  have hm : (X^p-X : (ZMod p)[X]).Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hp)
  have roots : (X^p-X : (ZMod p)[X]).roots=univ.val := by simpa using FiniteField.roots_X_pow_card_sub_X (ZMod p)
  have card : (X^p-X : (ZMod p)[X]).roots.card=(X^p-X : (ZMod p)[X]).natDegree := by
    rw [roots,FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) hp]; simp
  have e := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm card
  rw [roots] at e
  exact e

lemma log_deriv {K : Type*} [Field K] [Algebra (ZMod p) K] (y : K)
    (hn : y^p-y≠0) : (∑ x : (ZMod p), (y-algebraMap (ZMod p) K x)⁻¹)*(y^p-y)= -1 := by
  classical
  let ev := eval₂RingHom (algebraMap (ZMod p) K) y
  have subst (x : (ZMod p)) : ev (X-C x)=y-algebraMap (ZMod p) K x := by simp [ev]
  have evX : ev X=y := by simp [ev]
  have prod : (∏ x : (ZMod p), (y-algebraMap (ZMod p) K x))=y^p-y := by
    simpa only [map_prod,subst,map_sub,map_pow,evX] using congrArg ev (split_field (p:=p))
  have der := congrArg Polynomial.derivative (split_field (p:=p))
  simp only [derivative_prod_finset,derivative_sub,derivative_X,derivative_C,sub_zero,mul_one,
    derivative_X_pow,ZMod.natCast_self,Polynomial.C_0,zero_mul,zero_sub] at der
  have sum : (∑ x : (ZMod p), ∏ t ∈ univ.erase x, (y-algebraMap (ZMod p) K t))= -1 := by
    simpa only [map_sum,map_prod,subst,map_neg,map_one] using congrArg ev der
  rw [Finset.sum_mul,←sum]
  apply sum_congr rfl
  intro x _
  have e := Finset.mul_prod_erase univ (fun t : (ZMod p) => y-algebraMap (ZMod p) K t) (mem_univ x)
  rw [prod] at e
  have ne : y-algebraMap (ZMod p) K x ≠ 0 := by intro h; rw [h,zero_mul] at e; exact hn e.symm
  rw [←e,inv_mul_cancel_left₀ ne]
end ChebyshevTest

namespace ChebyshevTest
open Finset
variable {p : ℕ} [Fact p.Prime]

lemma rational_identity {K : Type*} [Field K] [Algebra (ZMod p) K] [CharP K p]
    (z : K) (hz : z≠0) (u : 1-z^(p-1)≠0) (v : 1-z^(p+1)≠0)
    (s : (ZMod p) → K) (eqn : ∀ x, s x*(1-algebraMap (ZMod p) K x*z+z^2)=2-algebraMap (ZMod p) K x*z) :
    (∑ x, s x)=(1-z^(p+1))⁻¹-(1-z^(p-1))⁻¹ := by
  let t := z^(p-1)
  have hp := (Fact.out : p.Prime).pos
  have powp : z^p=t*z := by dsimp [t]; rw [←pow_succ, Nat.sub_add_cancel hp]
  have powp1 : z^(p+1)=t*z*z := by rw [pow_succ,powp]
  let y := z+z⁻¹
  let D := y^p-y
  have form : D*(t*z)=(1-t)*(1-t*z*z) := by
    dsimp [D,y]
    rw [add_pow_char,inv_pow,powp]
    have nt : t≠0 := pow_ne_zero _ hz
    field_simp; ring
  rw [powp1] at v ⊢
  change 1-t≠0 at u
  change _ = _-(1-t)⁻¹
  have nd : D≠0 := fun bad => (mul_ne_zero u v) (by rw [←form,bad,zero_mul])
  have deriv := log_deriv (p:=p) y nd
  have pm (x : (ZMod p)) : y-algebraMap (ZMod p) K x≠0 := by
    intro bad
    have xy := sub_eq_zero.mp bad
    have fix : (algebraMap (ZMod p) K x)^p=algebraMap (ZMod p) K x := by
      rw [←map_pow,ZMod.pow_card]
    apply nd
    dsimp [D]; rw [xy,fix,sub_self]
  have each (x : (ZMod p)) : s x=1+((1-z^2)/z)*(y-algebraMap (ZMod p) K x)⁻¹ := by
    have e := eqn x
    have nz := pm x
    field_simp [nz,hz]
    dsimp [y] at *
    field_simp [hz] at *
    linear_combination e
  simp_rw [each]
  rw [sum_add_distrib,←mul_sum]
  simp only [sum_const,card_univ,ZMod.card,nsmul_eq_mul,CharP.cast_eq_zero,zero_mul,zero_add]
  change (∑ x : (ZMod p), (y-algebraMap (ZMod p) K x)⁻¹)*D= -1 at deriv
  have iso : (∑ x : (ZMod p), (y-algebraMap (ZMod p) K x)⁻¹)= -1/D := (eq_div_iff nd).mpr deriv
  rw [iso]
  have finish (a b d w q : K) (ha : a≠0) (hb : b≠0) (hd : d≠0) (hw : w≠0)
      (hprod : d*(q*w)=a*b) (hdiff : a-b= -(1-w^2)*q) :
      (1-w^2)/w*(-1/d)=b⁻¹-a⁻¹ := by
    rw [←one_div,←one_div,div_sub_div _ _ hb ha,div_mul_div_comm]
    apply (div_eq_div_iff (mul_ne_zero hw hd) (mul_ne_zero hb ha)).mpr
    rw [one_mul,mul_one,hdiff,mul_comm b a,←hprod]
    ring
  exact finish _ _ _ _ _ u v nd hz form (by ring)
end ChebyshevTest

namespace ChebyshevTest
open Finset PowerSeries
variable {p : ℕ} [Fact p.Prime]

lemma sum_series : (∑ x : (ZMod p), (PowerSeries.mk fun n => (Polynomial.Chebyshev.C (ZMod p) (n:ℤ)).eval x))= (mk (fun n => if (p+1) ∣ n then 1 else 0) : PowerSeries (ZMod p))-(mk (fun n => if (p-1) ∣ n then 1 else 0) : PowerSeries (ZMod p)) := by
  let chebSeries (x : (ZMod p)) : (PowerSeries (ZMod p)) := mk fun n => (Polynomial.Chebyshev.C (ZMod p) (n:ℤ)).eval x
  let indicatorSeries (r : ℕ) : (PowerSeries (ZMod p)) := mk fun n => if r ∣ n then 1 else 0
  change (∑ x : (ZMod p), chebSeries x)=indicatorSeries (p+1)-indicatorSeries (p-1)
  let emb := algebraMap (PowerSeries (ZMod p)) (FractionRing (PowerSeries (ZMod p)))
  let incl : (ZMod p) →+* (FractionRing (PowerSeries (ZMod p))) := emb.comp PowerSeries.C
  letI : Algebra (ZMod p) (FractionRing (PowerSeries (ZMod p))) := incl.toAlgebra
  letI : CharP (FractionRing (PowerSeries (ZMod p))) p := charP_of_injective_algebraMap (algebraMap (ZMod p) (FractionRing (PowerSeries (ZMod p)))).injective p
  let z := emb (PowerSeries.X : (PowerSeries (ZMod p)))
  have inj : Function.Injective emb := IsFractionRing.injective _ _
  have nz : z≠0 := fun h => PowerSeries.X_ne_zero (R:=(ZMod p)) (inj (by simpa [z] using h))
  have invG (r : ℕ) (hr : 0<r) : emb (indicatorSeries r)*(1-z^r)=1 := by
    simpa only [map_mul,map_sub,map_one,map_pow,z] using congrArg emb (indicator_mul (R:=(ZMod p)) hr)
  have invE (r : ℕ) (hr : 0<r) : emb (indicatorSeries r)=(1-z^r)⁻¹ :=
    eq_inv_of_mul_eq_one_left (invG r hr)
  have nd (r : ℕ) (hr : 0<r) : 1-z^r≠0 := by
    intro h
    have eqn := invG r hr
    rw [h,mul_zero] at eqn
    exact zero_ne_one eqn
  have hp := (Fact.out : p.Prime).one_lt
  apply inj
  rw [map_sum,map_sub,invE _ (by omega),invE _ (by omega)]
  apply rational_identity z nz (nd _ (by omega)) (nd _ (by omega))
  intro x
  change emb (chebSeries x)*(1-emb (C x)*z+z^2)=2-emb (C x)*z
  simpa only [map_sub,map_mul,map_add,map_one,map_pow,map_ofNat,z] using congrArg emb (chebSeries_mul x)

theorem local_sum (m : ℕ) :
    (∑ x : (ZMod p), (Polynomial.Chebyshev.C (ZMod p) (m:ℤ)).eval x)=
    (if p+1 ∣ m then 1 else 0)-(if p-1 ∣ m then 1 else 0) := by
  simpa [coeff_mk] using congrArg (coeff m) (sum_series (p:=p))
end ChebyshevTest

namespace ChebyshevTest
open Finset Polynomial
lemma block_sum (p : ℕ) [NeZero p] (f : ZMod p → ZMod p) (q : ℕ) :
    (∑ k ∈ range (p*q), f (k:ZMod p))=q*∑ x, f x := by
  have one : (∑ k ∈ range p, f (k:ZMod p))=∑ x, f x := by
    rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => f (k:ZMod p))]
    have eqn (i : Fin p) : (i.val:ZMod p)=ZMod.finEquiv p i := by
      cases p with
      | zero => exact (Fin.elim0 i)
      | succ p => exact ZMod.natCast_zmod_val (n:=p+1) i
    simp_rw [eqn]
    exact (ZMod.finEquiv p).toEquiv.sum_comp f
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ,sum_range_add,ih]
    simp only [Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,zero_add,one,Nat.cast_succ]
    ring

lemma cast_raw {n m p : ℕ} [NeZero p] (dv : p ∣ n) : (((∑ k ∈ Finset.range n, (Polynomial.Chebyshev.C ℤ ((m:ℕ):ℤ)).eval (k:ℤ)) : ℤ) : ZMod p)=
    ((n/p:ℕ):ZMod p)*∑ x : ZMod p, (Polynomial.Chebyshev.C (ZMod p) (m:ℤ)).eval x := by
  have point (k : ℕ) : (((Polynomial.Chebyshev.C ℤ (m:ℤ)).eval (k:ℤ):ℤ):ZMod p)=
      (Polynomial.Chebyshev.C (ZMod p) (m:ℤ)).eval (k:ZMod p) := by
    rw [←Polynomial.Chebyshev.map_C (Int.castRingHom (ZMod p)),Polynomial.eval_map]
    simpa using (Polynomial.map_aeval_eq_aeval_map ..)
  push_cast
  simp_rw [point]
  nth_rw 1 [←Nat.mul_div_cancel' dv]
  exact block_sum p (fun x => (Polynomial.Chebyshev.C (ZMod p) (m:ℤ)).eval x) (n/p)

lemma squarefree_dvd_int {n : ℕ} (sn : Squarefree n) (z : ℤ)
    (localdv : ∀ p : ℕ, p.Prime → p ∣ n → (p:ℤ) ∣ z) : (n:ℤ) ∣ z := by
  by_cases zero : z=0
  · simp [zero]
  have abspos : z.natAbs≠0 := by simpa using zero
  rw [←Int.dvd_natAbs,Int.natCast_dvd_natCast,←Nat.prod_primeFactors_of_squarefree sn]
  apply (Nat.prod_primeFactors_dvd_iff abspos).mpr
  intro p hp
  have ⟨pp,pn,_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primeFactors.mpr ⟨pp,Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (localdv p pp pn)),abspos⟩
end ChebyshevTest

namespace ChebyshevTest
open Finset
lemma cast_sum {p n m : ℕ} (hp : p.Prime) (dv : p ∣ n) :
    (((∑ k ∈ Finset.range n, (Polynomial.Chebyshev.C ℤ ((m:ℕ):ℤ)).eval (k:ℤ)) : ℤ) : ZMod p)=((n/p:ℕ):ZMod p)*(((if p+1 ∣ m then 1 else 0)-(if p-1 ∣ m then 1 else 0) : ℤ):ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [cast_raw dv,local_sum]
  split_ifs <;> norm_num

theorem criterion (n : ℕ) : (Int.ModEq (n:ℤ) ((∑ k ∈ Finset.range n, (Polynomial.Chebyshev.C ℤ ((n-1:ℕ):ℤ)).eval (k:ℤ)) : ℤ) (-1)) ↔
    ∀ p : ℕ, p.Prime → p ∣ n → Int.ModEq p ((n/p:ℕ)*((if p+1 ∣ n-1 then 1 else 0)-(if p-1 ∣ n-1 then 1 else 0) : ℤ)) (-1) := by
  have local_iff (p : ℕ) (hp : p.Prime) (dv : p ∣ n) :
      Int.ModEq p (((∑ k ∈ Finset.range n, (Polynomial.Chebyshev.C ℤ ((n-1:ℕ):ℤ)).eval (k:ℤ)) : ℤ)) (-1) ↔ Int.ModEq p ((n/p:ℕ)*((if p+1 ∣ n-1 then 1 else 0)-(if p-1 ∣ n-1 then 1 else 0) : ℤ)) (-1) := by
    rw [←ZMod.intCast_eq_intCast_iff,←ZMod.intCast_eq_intCast_iff]
    simp only [Int.cast_mul,Int.cast_natCast,Int.cast_neg,Int.cast_one]
    rw [cast_sum hp dv]
  constructor
  · intro h p hp dv
    exact (local_iff p hp dv).mp (Int.ModEq.of_dvd (by exact_mod_cast dv) h)
  · intro allp
    have sqf : Squarefree n := by
      apply Nat.squarefree_iff_prime_squarefree.mpr
      intro p hp sq
      obtain ⟨k,eqn⟩ := sq
      have dv : p ∣ n := ⟨p*k,by rw [eqn,mul_assoc]⟩
      have h := allp p hp dv
      rw [←ZMod.intCast_eq_intCast_iff] at h
      have reduce : n/p=p*k := by rw [eqn,mul_assoc,Nat.mul_div_cancel_left _ hp.pos]
      letI : Fact p.Prime := ⟨hp⟩
      simp [reduce] at h
    apply Int.modEq_iff_dvd.mpr
    exact squarefree_dvd_int sqf _ (fun p hp dv => Int.modEq_iff_dvd.mp ((local_iff p hp dv).mpr (allp p hp dv)))

end ChebyshevTest

namespace ChebyshevTest
lemma sign_branches {p n : ℕ} (hp : p.Prime) (dv : p ∣ n) (h : (Int.ModEq (n:ℤ) ((∑ k ∈ Finset.range n, (Polynomial.Chebyshev.C ℤ ((n-1:ℕ):ℤ)).eval (k:ℤ)) : ℤ) (-1))) :
    (p-1 ∣ n-1 ∧ ¬p+1 ∣ n-1 ∧ (p:ℤ) ∣ (n/p:ℕ)-1) ∨
    (p+1 ∣ n-1 ∧ ¬p-1 ∣ n-1 ∧ (p:ℤ) ∣ (n/p:ℕ)+1) := by
  have c := (criterion n).mp h p hp dv
  have notone : ¬ (p:ℤ) ∣ 1 := by exact_mod_cast hp.not_dvd_one
  rw [Int.modEq_iff_dvd] at c
  by_cases a : p+1 ∣ n-1 <;> by_cases b : p-1 ∣ n-1
  · simp [a,b] at c
    exact False.elim (notone (by simpa using c))
  · right
    refine ⟨a,b,?_⟩
    have eqn : (-(1:ℤ))-(n/p:ℕ)*((if p+1 ∣ n-1 then 1 else 0)-(if p-1 ∣ n-1 then 1 else 0) : ℤ) = -(((n/p:ℕ):ℤ)+1) := by simp [a,b]; ring
    rw [eqn,dvd_neg] at c
    exact c
  · left
    refine ⟨b,a,?_⟩
    convert c using 1
    simp [a,b]; ring
  · simp [a,b] at c
    exact False.elim (notone (by simpa using c))

lemma cofactor_constraint {p n : ℕ} (hp : p.Prime) (dv : p ∣ n) (hn : 1<n) (h : (Int.ModEq (n:ℤ) ((∑ k ∈ Finset.range n, (Polynomial.Chebyshev.C ℤ ((n-1:ℕ):ℤ)).eval (k:ℤ)) : ℤ) (-1))) :
    (p:ℤ)*((p:ℤ)-1) ∣ ((n/p:ℕ):ℤ)-1 ∨ (p:ℤ)*((p:ℤ)+1) ∣ ((n/p:ℕ):ℤ)+1 := by
  let q : ℤ := (n/p:ℕ)
  have eqn : (n:ℤ)=p*q := by dsimp only [q]; exact_mod_cast (Nat.mul_div_cancel' dv).symm
  have pp := hp.one_lt
  rcases sign_branches hp dv h with ⟨d,_,dd⟩|⟨d,_,dd⟩
  · left
    have dj : (p:ℤ)-1 ∣ (n:ℤ)-1 := by
      have ie := Int.natCast_dvd_natCast.mpr d
      simpa only [Int.natCast_sub (show 1≤p by omega),Int.natCast_sub (show 1≤n by omega),Int.natCast_one] using ie
    apply IsCoprime.mul_dvd (show IsCoprime (p:ℤ) (p-1) from ⟨1,-1,by ring⟩) dd
    obtain ⟨k,ek⟩ := dj
    exact ⟨k-q,by change q-1=_; rw [eqn] at ek; linarith only [ek]⟩
  · right
    have dj : (p:ℤ)+1 ∣ (n:ℤ)-1 := by
      have ie := Int.natCast_dvd_natCast.mpr d
      simpa only [Int.natCast_add,Int.natCast_sub (show 1≤n by omega),Int.natCast_one] using ie
    apply IsCoprime.mul_dvd (show IsCoprime (p:ℤ) (p+1) from ⟨-1,1,by ring⟩) dd
    obtain ⟨k,ek⟩ := dj
    exact ⟨q-k,by change q+1=_; rw [eqn] at ek; linarith only [ek]⟩

lemma cofactor_large {p n : ℕ} (hp : p.Prime) (dv : p ∣ n) (hn : 1<n) (nc : ¬n.Prime)
    (h : (Int.ModEq (n:ℤ) ((∑ k ∈ Finset.range n, (Polynomial.Chebyshev.C ℤ ((n-1:ℕ):ℤ)).eval (k:ℤ)) : ℤ) (-1))) : p*(p-1)+1 ≤ n/p := by
  have qpos : 1 < n/p := by
    have eqn := Nat.mul_div_cancel' dv
    generalize n/p=q at eqn ⊢
    cases q with
    | zero => simp at eqn; omega
    | succ q =>
      cases q with
      | zero => simp at eqn; exact (nc (eqn ▸ hp)).elim
      | succ q => omega
  have pp := hp.one_lt
  have bound : (p:ℤ)*((p:ℤ)-1)+1 ≤ ((n/p:ℕ):ℤ) := by
    rcases cofactor_constraint hp dv hn h with low|high
    · have := Int.le_of_dvd (by omega : 0<((n/p:ℕ):ℤ)-1) low
      omega
    · have := Int.le_of_dvd (by positivity : 0<((n/p:ℕ):ℤ)+1) high
      nlinarith
  have casted : ((p*(p-1)+1:ℕ):ℤ) ≤ ((n/p:ℕ):ℤ) := by
    simpa only [Int.natCast_add,Int.natCast_mul,Int.natCast_sub (show 1≤p by omega),Int.natCast_one] using bound
  exact_mod_cast casted
end ChebyshevTest

-- Adapted from @eitan654, PR 12847, reductions/mse-2615963.R3.lean.
lemma prime_dvd_of_card_two {n p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hodd : Odd n) (hn : n = p * q)
    (hcond : ((q - 1) ∣ (n - 1) ∧ ¬ ((q + 1) ∣ (n - 1)) ∧ Int.ModEq (q : ℤ) ((n / q : ℕ) : ℤ) 1) ∨
             ((q + 1) ∣ (n - 1) ∧ ¬ ((q - 1) ∣ (n - 1)) ∧ Int.ModEq (q : ℤ) ((n / q : ℕ) : ℤ) (-1))) :
    False := by
  have hdiv : n / q = p := by rw [hn, Nat.mul_div_cancel _ hq.pos]
  rw [hdiv] at hcond
  have hp_odd : Odd p := by
    rcases Nat.even_or_odd p with he | ho
    · exfalso
      have : Even n := by rw [hn]; exact he.mul_right q
      exact Nat.not_even_iff_odd.mpr hodd this
    · exact ho
  have hq_odd : Odd q := by
    rcases Nat.even_or_odd q with he | ho
    · exfalso
      have : Even n := by rw [hn]; exact he.mul_left p
      exact Nat.not_even_iff_odd.mpr hodd this
    · exact ho
  rcases hcond with ⟨_, _, hmod⟩ | ⟨_, _, hmod⟩
  · have hdvd : (q : ℤ) ∣ (p : ℤ) - 1 := Int.modEq_iff_dvd.mp hmod.symm
    have hpos : (0 : ℤ) < (p : ℤ) - 1 := by have := hp.two_le; omega
    have hle := Int.le_of_dvd hpos hdvd
    omega
  · have hdvd : (q : ℤ) ∣ (p : ℤ) + 1 := by
      have := Int.modEq_iff_dvd.mp hmod.symm
      simpa [sub_neg_eq_add] using this
    have hpos : (0 : ℤ) < (p : ℤ) + 1 := by omega
    have hle := Int.le_of_dvd hpos hdvd
    have heq : q = p + 1 := by omega
    obtain ⟨a, ha⟩ := hp_odd
    obtain ⟨b, hb⟩ := hq_odd
    omega

lemma prime_dvd_of_card_three {n p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p < q) (hqr : q < r) (hn : n = p * q * r)
    (hcond : ((r - 1) ∣ (n - 1) ∧ ¬ ((r + 1) ∣ (n - 1)) ∧ Int.ModEq (r : ℤ) ((n / r : ℕ) : ℤ) 1) ∨
             ((r + 1) ∣ (n - 1) ∧ ¬ ((r - 1) ∣ (n - 1)) ∧ Int.ModEq (r : ℤ) ((n / r : ℕ) : ℤ) (-1))) :
    False := by
  have hdiv : n / r = p * q := by rw [hn, Nat.mul_div_cancel _ hr.pos]
  rw [hdiv] at hcond
  have hp2 : 2 ≤ p := hp.two_le
  have hq3 : 3 ≤ q := by omega
  have hr4 : 4 ≤ r := by omega
  have hpq_le : p * q ≤ (r - 2) * (r - 1) := Nat.mul_le_mul (by omega) (by omega)
  rcases hcond with ⟨hd1, _, hmod⟩ | ⟨hd1, _, hmod⟩
  · have h1 : (r : ℤ) ∣ ((p * q : ℕ) : ℤ) - 1 := Int.modEq_iff_dvd.mp hmod.symm
    have h2 : ((r - 1 : ℕ) : ℤ) ∣ ((p * q : ℕ) : ℤ) - 1 := by
      have hd1z : ((r - 1 : ℕ) : ℤ) ∣ ((n - 1 : ℕ) : ℤ) := Int.ofNat_dvd.mpr hd1
      have hcast1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
      have hcast2 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
        have : 1 ≤ n := by rw [hn]; exact Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
        omega
      rw [hcast1, hcast2] at hd1z
      have hsplit : (n : ℤ) - 1 = ((r : ℤ) - 1) * ((p * q : ℕ) : ℤ) + (((p * q : ℕ) : ℤ) - 1) := by
        rw [hn]; push_cast; ring
      rw [hsplit] at hd1z
      rw [hcast1]
      exact (dvd_add_right (dvd_mul_right ((r : ℤ) - 1) _)).mp hd1z
    have hcop : IsCoprime (r : ℤ) ((r - 1 : ℕ) : ℤ) := by
      refine ⟨1, -1, ?_⟩
      have : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
      rw [this]; ring
    have hmul : (r : ℤ) * ((r - 1 : ℕ) : ℤ) ∣ ((p * q : ℕ) : ℤ) - 1 := hcop.mul_dvd h1 h2
    have hpos : (0 : ℤ) < ((p * q : ℕ) : ℤ) - 1 := by
      have : 2 ≤ p * q := by nlinarith
      omega
    have hle := Int.le_of_dvd hpos hmul
    have hcast1 : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
    rw [hcast1] at hle
    have hpq_le_z : ((p * q : ℕ) : ℤ) ≤ ((r : ℤ) - 2) * ((r : ℤ) - 1) := by
      have : ((p * q : ℕ) : ℤ) ≤ (((r - 2) * (r - 1) : ℕ) : ℤ) := Int.ofNat_le.mpr hpq_le
      have h1' : ((r - 2 : ℕ) : ℤ) = (r : ℤ) - 2 := by omega
      have h2' : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
      simpa [Nat.cast_mul, h1', h2'] using this
    nlinarith
  · have h1 : (r : ℤ) ∣ ((p * q : ℕ) : ℤ) + 1 := by
      have := Int.modEq_iff_dvd.mp hmod.symm
      simpa [sub_neg_eq_add] using this
    have h2 : ((r + 1 : ℕ) : ℤ) ∣ ((p * q : ℕ) : ℤ) + 1 := by
      have hd1z : ((r + 1 : ℕ) : ℤ) ∣ ((n - 1 : ℕ) : ℤ) := Int.ofNat_dvd.mpr hd1
      have hcast2 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
        have : 1 ≤ n := by rw [hn]; exact Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
        omega
      rw [hcast2] at hd1z
      have hsplit : (n : ℤ) - 1 = ((r + 1 : ℕ) : ℤ) * ((p * q : ℕ) : ℤ) - (((p * q : ℕ) : ℤ) + 1) := by
        rw [hn]; push_cast; ring
      rw [hsplit] at hd1z
      exact (dvd_sub_right (dvd_mul_right ((r + 1 : ℕ) : ℤ) _)).mp hd1z
    have hcop : IsCoprime (r : ℤ) ((r + 1 : ℕ) : ℤ) := by
      refine ⟨-1, 1, ?_⟩
      push_cast; ring
    have hmul : (r : ℤ) * ((r + 1 : ℕ) : ℤ) ∣ ((p * q : ℕ) : ℤ) + 1 := hcop.mul_dvd h1 h2
    have hpos : (0 : ℤ) < ((p * q : ℕ) : ℤ) + 1 := by omega
    have hle := Int.le_of_dvd hpos hmul
    have hpq_le_z : ((p * q : ℕ) : ℤ) ≤ ((r : ℤ) - 2) * ((r : ℤ) - 1) := by
      have : ((p * q : ℕ) : ℤ) ≤ (((r - 2) * (r - 1) : ℕ) : ℤ) := Int.ofNat_le.mpr hpq_le
      have h1' : ((r - 2 : ℕ) : ℤ) = (r : ℤ) - 2 := by omega
      have h2' : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
      simpa [Nat.cast_mul, h1', h2'] using this
    push_cast at hle
    nlinarith

lemma odd_primes_four_bounds {p1 p2 p3 p4 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (hodd1 : Odd p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4) :
    3 ≤ p1 ∧ 5 ≤ p2 ∧ 7 ≤ p3 ∧ 11 ≤ p4 := by
  have h1 : 3 ≤ p1 := by
    have := hp1.two_le
    obtain ⟨t, ht⟩ := hodd1
    omega
  have h2 : 5 ≤ p2 := by
    have hne4 : p2 ≠ 4 := fun h => by subst h; exact absurd hp2 (by decide)
    omega
  have h3 : 7 ≤ p3 := by
    have hne6 : p3 ≠ 6 := fun h => by subst h; exact absurd hp3 (by decide)
    omega
  have h4 : 11 ≤ p4 := by
    have hne8 : p4 ≠ 8 := fun h => by subst h; exact absurd hp4 (by decide)
    have hne9 : p4 ≠ 9 := fun h => by subst h; exact absurd hp4 (by decide)
    have hne10 : p4 ≠ 10 := fun h => by subst h; exact absurd hp4 (by decide)
    omega
  exact ⟨h1, h2, h3, h4⟩

lemma prime_dvd_of_card_four {n p1 p2 p3 p4 : ℕ}
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp3 : p3.Prime) (hp4 : p4.Prime)
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hodd : Odd n) (hn : n = p1 * p2 * p3 * p4)
    (hc1 : Int.ModEq (p1 : ℤ) ((n / p1 : ℕ) : ℤ) 1 ∨ Int.ModEq (p1 : ℤ) ((n / p1 : ℕ) : ℤ) (-1))
    (hc2 : Int.ModEq (p2 : ℤ) ((n / p2 : ℕ) : ℤ) 1 ∨ Int.ModEq (p2 : ℤ) ((n / p2 : ℕ) : ℤ) (-1))
    (hc3 : Int.ModEq (p3 : ℤ) ((n / p3 : ℕ) : ℤ) 1 ∨ Int.ModEq (p3 : ℤ) ((n / p3 : ℕ) : ℤ) (-1))
    (hc4 : Int.ModEq (p4 : ℤ) ((n / p4 : ℕ) : ℤ) 1 ∨ Int.ModEq (p4 : ℤ) ((n / p4 : ℕ) : ℤ) (-1)) :
    False := by
  have hodd1 : Odd p1 := by
    rcases Nat.even_or_odd p1 with he | ho
    · exfalso
      have : Even n := by rw [hn]; exact ((he.mul_right p2).mul_right p3).mul_right p4
      exact Nat.not_even_iff_odd.mpr hodd this
    · exact ho
  obtain ⟨hb1, hb2, hb3, hb4⟩ := odd_primes_four_bounds hp1 hp2 hp3 hp4 hodd1 h12 h23 h34
  have hsign : ∀ {p m : ℕ},
      (Int.ModEq (p : ℤ) (m : ℤ) 1 ∨ Int.ModEq (p : ℤ) (m : ℤ) (-1)) →
      ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ Int.ModEq (p : ℤ) (e * (m : ℤ)) 1 := by
    intro p m h
    rcases h with h | h
    · exact ⟨1, Or.inl rfl, by simpa using h⟩
    · exact ⟨-1, Or.inr rfl, by simpa using h.neg⟩
  obtain ⟨e1, he1, hm1⟩ := hsign hc1
  obtain ⟨e2, he2, hm2⟩ := hsign hc2
  obtain ⟨e3, he3, hm3⟩ := hsign hc3
  obtain ⟨e4, he4, hm4⟩ := hsign hc4
  set q1 : ℕ := n / p1
  set q2 : ℕ := n / p2
  set q3 : ℕ := n / p3
  set q4 : ℕ := n / p4
  have hd1 : q1 = p2 * p3 * p4 := by
    dsimp [q1]; rw [hn, show p1 * p2 * p3 * p4 = p1 * (p2 * p3 * p4) by ring, Nat.mul_div_cancel_left _ hp1.pos]
  have hd2 : q2 = p1 * p3 * p4 := by
    dsimp [q2]; rw [hn, show p1 * p2 * p3 * p4 = p2 * (p1 * p3 * p4) by ring, Nat.mul_div_cancel_left _ hp2.pos]
  have hd3 : q3 = p1 * p2 * p4 := by
    dsimp [q3]; rw [hn, show p1 * p2 * p3 * p4 = p3 * (p1 * p2 * p4) by ring, Nat.mul_div_cancel_left _ hp3.pos]
  have hd4 : q4 = p1 * p2 * p3 := by
    dsimp [q4]; rw [hn, show p1 * p2 * p3 * p4 = p4 * (p1 * p2 * p3) by ring, Nat.mul_div_cancel_left _ hp4.pos]
  set S : ℤ := e1 * (q1 : ℤ) + e2 * (q2 : ℤ) + e3 * (q3 : ℤ) + e4 * (q4 : ℤ) - 1
  have hS1 : (p1 : ℤ) ∣ S := by
    have hsub : (p1 : ℤ) ∣ e1 * (q1 : ℤ) - 1 := Int.modEq_iff_dvd.mp hm1.symm
    have h2 : (p1 : ℤ) ∣ e2 * (q2 : ℤ) := by
      rw [hd2]; push_cast; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    have h3 : (p1 : ℤ) ∣ e3 * (q3 : ℤ) := by
      rw [hd3]; push_cast; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    have h4 : (p1 : ℤ) ∣ e4 * (q4 : ℤ) := by
      rw [hd4]; push_cast; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    have hrew : S = (e1 * (q1 : ℤ) - 1) + e2 * (q2 : ℤ) + e3 * (q3 : ℤ) + e4 * (q4 : ℤ) := by
      dsimp [S]; ring
    rw [hrew]
    exact dvd_add (dvd_add (dvd_add hsub h2) h3) h4
  have hS2 : (p2 : ℤ) ∣ S := by
    have hsub : (p2 : ℤ) ∣ e2 * (q2 : ℤ) - 1 := Int.modEq_iff_dvd.mp hm2.symm
    have h1 : (p2 : ℤ) ∣ e1 * (q1 : ℤ) := by
      rw [hd1]; push_cast; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    have h3 : (p2 : ℤ) ∣ e3 * (q3 : ℤ) := by
      rw [hd3]; push_cast; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    have h4 : (p2 : ℤ) ∣ e4 * (q4 : ℤ) := by
      rw [hd4]; push_cast; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    have hrew : S = (e2 * (q2 : ℤ) - 1) + e1 * (q1 : ℤ) + e3 * (q3 : ℤ) + e4 * (q4 : ℤ) := by
      dsimp [S]; ring
    rw [hrew]
    exact dvd_add (dvd_add (dvd_add hsub h1) h3) h4
  have hS3 : (p3 : ℤ) ∣ S := by
    have hsub : (p3 : ℤ) ∣ e3 * (q3 : ℤ) - 1 := Int.modEq_iff_dvd.mp hm3.symm
    have h1 : (p3 : ℤ) ∣ e1 * (q1 : ℤ) := by
      rw [hd1]; push_cast; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    have h2 : (p3 : ℤ) ∣ e2 * (q2 : ℤ) := by
      rw [hd2]; push_cast; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    have h4 : (p3 : ℤ) ∣ e4 * (q4 : ℤ) := by
      rw [hd4]; push_cast; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have hrew : S = (e3 * (q3 : ℤ) - 1) + e1 * (q1 : ℤ) + e2 * (q2 : ℤ) + e4 * (q4 : ℤ) := by
      dsimp [S]; ring
    rw [hrew]
    exact dvd_add (dvd_add (dvd_add hsub h1) h2) h4
  have hS4 : (p4 : ℤ) ∣ S := by
    have hsub : (p4 : ℤ) ∣ e4 * (q4 : ℤ) - 1 := Int.modEq_iff_dvd.mp hm4.symm
    have h1 : (p4 : ℤ) ∣ e1 * (q1 : ℤ) := by
      rw [hd1]; push_cast; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have h2 : (p4 : ℤ) ∣ e2 * (q2 : ℤ) := by
      rw [hd2]; push_cast; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have h3 : (p4 : ℤ) ∣ e3 * (q3 : ℤ) := by
      rw [hd3]; push_cast; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    have hrew : S = (e4 * (q4 : ℤ) - 1) + e1 * (q1 : ℤ) + e2 * (q2 : ℤ) + e3 * (q3 : ℤ) := by
      dsimp [S]; ring
    rw [hrew]
    exact dvd_add (dvd_add (dvd_add hsub h1) h2) h3
  have hcop : ∀ {a b : ℕ}, a.Prime → b.Prime → a ≠ b → IsCoprime (a : ℤ) (b : ℤ) :=
    fun ha hb hab => (ha.coprime_iff_not_dvd.mpr fun h => hab ((hb.dvd_iff_eq ha.ne_one).mp h).symm).isCoprime
  have hS12 : (p1 : ℤ) * (p2 : ℤ) ∣ S := (hcop hp1 hp2 (by omega)).mul_dvd hS1 hS2
  have hS123 : (p1 : ℤ) * (p2 : ℤ) * (p3 : ℤ) ∣ S :=
    ((hcop hp1 hp3 (by omega)).mul_left (hcop hp2 hp3 (by omega))).mul_dvd hS12 hS3
  have hSn : (n : ℤ) ∣ S := by
    have hcop123_4 : IsCoprime ((p1 : ℤ) * (p2 : ℤ) * (p3 : ℤ)) (p4 : ℤ) :=
      ((hcop hp1 hp4 (by omega)).mul_left (hcop hp2 hp4 (by omega))).mul_left (hcop hp3 hp4 (by omega))
    have hmul := hcop123_4.mul_dvd hS123 hS4
    rw [hn]; push_cast; exact hmul
  have hS_ne : S ≠ 0 := by
    have hdiv_odd : ∀ d : ℕ, d ∣ n → Odd (n / d) := by
      intro d hd
      rcases Nat.even_or_odd (n / d) with he | ho
      · exfalso
        have : Even n := by rw [← Nat.div_mul_cancel hd]; exact he.mul_right d
        exact Nat.not_even_iff_odd.mpr hodd this
      · exact ho
    have ho1 : Odd q1 := hdiv_odd p1 (by rw [hn]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    have ho2 : Odd q2 := hdiv_odd p2 (by rw [hn]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    have ho3 : Odd q3 := hdiv_odd p3 (by rw [hn]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    have ho4 : Odd q4 := hdiv_odd p4 (by rw [hn]; exact dvd_mul_left _ _)
    have hm2_eq : S % 2 = 1 := by
      obtain ⟨k1, hk1⟩ := ho1
      obtain ⟨k2, hk2⟩ := ho2
      obtain ⟨k3, hk3⟩ := ho3
      obtain ⟨k4, hk4⟩ := ho4
      have hS_eq : S = e1 * (2 * (k1 : ℤ) + 1) + e2 * (2 * (k2 : ℤ) + 1) +
          e3 * (2 * (k3 : ℤ) + 1) + e4 * (2 * (k4 : ℤ) + 1) - 1 := by
        dsimp [S]; rw [hk1, hk2, hk3, hk4]; push_cast; ring
      rw [hS_eq]
      rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl <;>
        rcases he3 with rfl | rfl <;> rcases he4 with rfl | rfl <;> omega
    omega
  obtain ⟨k, hk⟩ := hSn
  have hk_ne : k ≠ 0 := fun h => hS_ne (by rw [hk, h, mul_zero])
  have hn_le_absS : (n : ℤ) ≤ |S| := by
    rw [hk, abs_mul, abs_of_nonneg (Int.natCast_nonneg n)]
    have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
    nlinarith
  have habs_term : ∀ e : ℤ, ∀ m : ℕ, (e = 1 ∨ e = -1) → |e * (m : ℤ)| = (m : ℤ) := by
    intro e m he
    rcases he with rfl | rfl <;> simp [abs_of_nonneg (Int.natCast_nonneg m)]
  have habs_S : |S| ≤ (q1 : ℤ) + (q2 : ℤ) + (q3 : ℤ) + (q4 : ℤ) + 1 := by
    have h1 := abs_sub (e1 * (q1 : ℤ) + e2 * (q2 : ℤ) + e3 * (q3 : ℤ) + e4 * (q4 : ℤ)) 1
    have h2 := abs_add_le (e1 * (q1 : ℤ) + e2 * (q2 : ℤ) + e3 * (q3 : ℤ)) (e4 * (q4 : ℤ))
    have h3 := abs_add_le (e1 * (q1 : ℤ) + e2 * (q2 : ℤ)) (e3 * (q3 : ℤ))
    have h4 := abs_add_le (e1 * (q1 : ℤ)) (e2 * (q2 : ℤ))
    rw [habs_term e1 q1 he1, habs_term e2 q2 he2] at h4
    rw [habs_term e3 q3 he3] at h3
    rw [habs_term e4 q4 he4] at h2
    simp only [abs_one] at h1
    change |e1 * (q1 : ℤ) + e2 * (q2 : ℤ) + e3 * (q3 : ℤ) + e4 * (q4 : ℤ) - 1| ≤ _
    linarith
  have hq1 : 3 * (q1 : ℤ) ≤ (n : ℤ) := by
    have : p1 * q1 = n := Nat.mul_div_cancel' (by rw [hn]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
    have : 3 * q1 ≤ p1 * q1 := Nat.mul_le_mul_right _ hb1
    omega
  have hq2 : 5 * (q2 : ℤ) ≤ (n : ℤ) := by
    have : p2 * q2 = n := Nat.mul_div_cancel' (by rw [hn]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _)
    have : 5 * q2 ≤ p2 * q2 := Nat.mul_le_mul_right _ hb2
    omega
  have hq3 : 7 * (q3 : ℤ) ≤ (n : ℤ) := by
    have : p3 * q3 = n := Nat.mul_div_cancel' (by rw [hn]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _)
    have : 7 * q3 ≤ p3 * q3 := Nat.mul_le_mul_right _ hb3
    omega
  have hq4 : 11 * (q4 : ℤ) ≤ (n : ℤ) := by
    have : p4 * q4 = n := Nat.mul_div_cancel' (by rw [hn]; exact dvd_mul_left _ _)
    have : 11 * q4 ≤ p4 * q4 := Nat.mul_le_mul_right _ hb4
    omega
  have hn_ge : (1155 : ℤ) ≤ (n : ℤ) := by
    have : 3 * 5 * 7 * 11 ≤ p1 * p2 * p3 * p4 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hb1 hb2) hb3) hb4
    rw [hn]; omega
  linarith

lemma prod_orderEmbOfFin {s : Finset ℕ} {k : ℕ} (hk : s.card = k) :
    ∏ i : Fin k, s.orderEmbOfFin hk i = ∏ x ∈ s, x := by
  let e := s.orderEmbOfFin hk
  have hrange : Finset.univ.image (fun i : Fin k => e i) = s := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact Finset.orderEmbOfFin_mem s hk i
    · intro hx
      have hmem : x ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin s hk]
        exact hx
      exact hmem
  conv_rhs => rw [← hrange]
  rw [Finset.prod_image]
  intro a _ b _ hab
  exact e.injective hab

lemma five_le_card_primeFactors {n : ℕ} (hn : 1 < n) (hnp : ¬ n.Prime)
    (hsqf : Squarefree n) (hodd : Odd n)
    (hcond : ∀ p ∈ n.primeFactors,
      ((p - 1) ∣ (n - 1) ∧ ¬ ((p + 1) ∣ (n - 1)) ∧ Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) 1) ∨
      ((p + 1) ∣ (n - 1) ∧ ¬ ((p - 1) ∣ (n - 1)) ∧ Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) (-1))) :
    5 ≤ n.primeFactors.card := by
  have hprod : ∏ p ∈ n.primeFactors, p = n := Nat.prod_primeFactors_of_squarefree hsqf
  by_contra hlt
  have hcases : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨
      n.primeFactors.card = 2 ∨ n.primeFactors.card = 3 ∨ n.primeFactors.card = 4 := by omega
  rcases hcases with hc | hc | hc | hc | hc
  · have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp hc
    rw [hemp, Finset.prod_empty] at hprod
    omega
  · let e := n.primeFactors.orderEmbOfFin hc
    have hpe : e 0 = n := by
      have hp := prod_orderEmbOfFin hc
      rw [hprod, Fin.prod_univ_one] at hp
      exact hp
    have hmem : e 0 ∈ n.primeFactors := Finset.orderEmbOfFin_mem n.primeFactors hc 0
    exact hnp (hpe ▸ Nat.prime_of_mem_primeFactors hmem)
  · let e := n.primeFactors.orderEmbOfFin hc
    have hpe : e 0 * e 1 = n := by
      have hp := prod_orderEmbOfFin hc
      rw [hprod, Fin.prod_univ_two] at hp
      exact hp
    have hm0 := Finset.orderEmbOfFin_mem n.primeFactors hc 0
    have hm1 := Finset.orderEmbOfFin_mem n.primeFactors hc 1
    exact prime_dvd_of_card_two (Nat.prime_of_mem_primeFactors hm0)
      (Nat.prime_of_mem_primeFactors hm1) (e.strictMono (by decide : (0 : Fin 2) < 1))
      hodd hpe.symm (hcond (e 1) hm1)
  · let e := n.primeFactors.orderEmbOfFin hc
    have hpe : e 0 * e 1 * e 2 = n := by
      have hp := prod_orderEmbOfFin hc
      rw [hprod, Fin.prod_univ_three] at hp
      linarith [hp]
    have hm0 := Finset.orderEmbOfFin_mem n.primeFactors hc 0
    have hm1 := Finset.orderEmbOfFin_mem n.primeFactors hc 1
    have hm2 := Finset.orderEmbOfFin_mem n.primeFactors hc 2
    exact prime_dvd_of_card_three (Nat.prime_of_mem_primeFactors hm0)
      (Nat.prime_of_mem_primeFactors hm1) (Nat.prime_of_mem_primeFactors hm2)
      (e.strictMono (by decide : (0 : Fin 3) < 1))
      (e.strictMono (by decide : (1 : Fin 3) < 2))
      hpe.symm (hcond (e 2) hm2)
  · let e := n.primeFactors.orderEmbOfFin hc
    have hpe : e 0 * e 1 * e 2 * e 3 = n := by
      have hp := prod_orderEmbOfFin hc
      rw [hprod, Fin.prod_univ_four] at hp
      linarith [hp]
    have hm0 := Finset.orderEmbOfFin_mem n.primeFactors hc 0
    have hm1 := Finset.orderEmbOfFin_mem n.primeFactors hc 1
    have hm2 := Finset.orderEmbOfFin_mem n.primeFactors hc 2
    have hm3 := Finset.orderEmbOfFin_mem n.primeFactors hc 3
    have drop : ∀ {p : ℕ}, p ∈ n.primeFactors →
        Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) 1 ∨ Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) (-1) := by
      intro p hp
      rcases hcond p hp with ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact Or.inl h
      · exact Or.inr h
    exact prime_dvd_of_card_four (Nat.prime_of_mem_primeFactors hm0)
      (Nat.prime_of_mem_primeFactors hm1) (Nat.prime_of_mem_primeFactors hm2)
      (Nat.prime_of_mem_primeFactors hm3)
      (e.strictMono (by decide : (0 : Fin 4) < 1))
      (e.strictMono (by decide : (1 : Fin 4) < 2))
      (e.strictMono (by decide : (2 : Fin 4) < 3))
      hodd hpe.symm (drop hm0) (drop hm1) (drop hm2) (drop hm3)

open Finset

-- Adapted from @e-zl, PR 134657, reductions/mse-2615963.R3.H2.R1.lean.
private theorem integral {n : ℕ} (hsq : Squarefree n) (hc : ∀ p ∈ n.primeFactors,
    ((p-1) ∣ (n-1) ∧ ¬ (p+1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) 1) ∨
    ((p+1) ∣ (n-1) ∧ ¬ (p-1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) (-1))) :
    (n:ℤ) ∣ (∑ p ∈ n.primeFactors, (if p-1 ∣ n-1 then (1:ℤ) else -1) * (n/p:ℕ)) - 1 := by
  have prodn : (∏ p ∈ n.primeFactors, (p:ℤ)) = n := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
  conv_lhs => rw [← prodn]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hne
    exact ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr (fun hd =>
      hne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mp hd))).isCoprime
  · intro p hp
    have single : Int.ModEq (p:ℤ) ((if p-1 ∣ n-1 then (1:ℤ) else -1) * (n/p:ℕ)) 1 := by
      rcases hc p hp with h|h
      · simpa [h.1] using h.2.2
      · simpa [h.2.1] using h.2.2.neg
    have cross (q : ℕ) (hq : q ∈ n.primeFactors) (hne : q ≠ p) :
        Int.ModEq (p:ℤ) ((if q-1 ∣ n-1 then (1:ℤ) else -1) * (n/q:ℕ)) 0 := by
      have cp := (Nat.prime_of_mem_primeFactors hq).coprime_iff_not_dvd.mpr
        (fun hd => hne ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hq) (Nat.prime_of_mem_primeFactors hp)).mp hd))
      have dv : p ∣ n/q := Nat.dvd_div_of_mul_dvd (cp.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hp))
      have hd : (p:ℤ) ∣ (n/q:ℕ) := by exact_mod_cast dv
      exact Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd _)
    have sum_eq : Int.ModEq (p:ℤ) (∑ q ∈ n.primeFactors, (if q-1 ∣ n-1 then (1:ℤ) else -1) * (n/q:ℕ)) 1 := by
      rw [← Finset.add_sum_erase _ _ hp]
      convert single.add (Int.modEq_zero_iff_dvd.mpr (Finset.dvd_sum fun q hq =>
        Int.modEq_zero_iff_dvd.mp (cross q (mem_erase.mp hq).2 (mem_erase.mp hq).1))) using 1; simp
    exact Int.modEq_iff_dvd.mp sum_eq.symm

/-- No residue class pattern with just one exceptional prime can
support the integral signed reciprocal sum for a large period. -/
theorem twoExceptions {n : ℕ} (hn : 1<n) (hs : Squarefree n) (ho : Odd n)
    (many : 5 ≤ n.primeFactors.card) (s : ℕ → ℤ)
    (sgn : ∀ p, s p = 1 ∨ s p = -1)
    (integer : (n:ℤ) ∣ (∑ p ∈ n.primeFactors, (s p * (n/p:ℕ))) - 1)
    (d : ℕ) (dvd : d ∣ n-1) (large : n.primeFactors.card < d)
    (q : ℕ) (hq : q ∈ n.primeFactors) :
    ∃ p ∈ n.primeFactors, p ≠ q ∧ ¬ Int.ModEq d (p : ℤ) (s p) := by
  classical
  let P := n.primeFactors
  let V := P.erase q
  let r : ℤ := P.card
  let f (p : ℕ) := s p * (n/p:ℕ)
  have r5 : 5 ≤ r := by dsimp only [r,P]; exact_mod_cast many
  have dr : r < (d : ℤ) := by dsimp only [r,P]; exact_mod_cast large
  have ni : 1 < (n : ℤ) := by exact_mod_cast hn
  have vc : (V.card : ℤ) = r - 1 := by
    dsimp [V,r,P]
    rw [Finset.card_erase_of_mem hq,Int.natCast_sub (show 1 ≤ n.primeFactors.card by omega)]
    simp
  have prime (p) (hp : p ∈ P) := Nat.prime_of_mem_primeFactors hp
  have factor (p) (hp : p ∈ P) : (p:ℤ)*(n/p:ℕ)=n := by
    exact_mod_cast Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  have unit : Int.ModEq (d:ℤ) (n:ℤ) 1 := by
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    have h := Int.natCast_dvd_natCast.mpr dvd
    rwa [Int.natCast_sub (by omega : 1 ≤ n),Int.natCast_one] at h
  obtain ⟨t,ht⟩ := integer
  have eq : (∑ p ∈ P, f p) = 1+(n:ℤ)*t := by
    change (∑ p ∈ P, f p) - 1 = (n:ℤ)*t at ht
    omega
  by_contra no
  have good (p) (hp : p ∈ V) : Int.ModEq (d:ℤ) (p:ℤ) (s p) := by
    obtain ⟨ne,h⟩ := Finset.mem_erase.mp hp
    exact Classical.byContradiction (fun bad => no ⟨p,h,ne,bad⟩)
  have sz (p) (hp : p ∈ V) : r ≤ (p:ℤ) := by
    have dvd := Int.modEq_iff_dvd.mp (good p hp).symm
    have pp : (1:ℤ) < p := by exact_mod_cast (prime p (Finset.mem_erase.mp hp).2).one_lt
    have := Int.le_of_dvd (show 0 < (p:ℤ)-s p by rcases sgn p with h|h <;> omega) dvd
    rcases sgn p with h|h <;> omega
  have count (p) (hp : p ∈ P) : (p:ℤ)*|f p| = n := by
    unfold f
    rcases sgn p with h|h
    · rw [h,one_mul,abs_of_nonneg (by positivity)]
      exact factor p hp
    · rw [h,neg_one_mul,abs_neg,abs_of_nonneg (by positivity)]
      exact factor p hp
  have mass : (∑ p ∈ V, |f p|) < n := by
    apply lt_of_mul_lt_mul_left _ (show 0 ≤ r by omega)
    rw [Finset.mul_sum]
    calc
      _ ≤ ∑ _p ∈ V, (n:ℤ) := by
        apply Finset.sum_le_sum
        intro p hp
        exact (mul_le_mul_of_nonneg_right (sz p hp) (abs_nonneg _)).trans
          (count p (Finset.mem_erase.mp hp).2).le
      _ = (r-1)*n := by rw [Finset.sum_const,nsmul_eq_mul,vc]
      _ < r*n := by nlinarith
  have q3 : (3:ℤ) ≤ q := by
    have := (prime q hq).two_le
    have := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors hq))
    omega
  have qbound := (mul_le_mul_of_nonneg_right q3 (abs_nonneg (f q))).trans (count q hq).le
  have split : f q + (∑ p ∈ V, f p) = 1+(n:ℤ)*t :=
    (Finset.add_sum_erase P f hq).trans eq
  have small : -1 ≤ t ∧ t ≤ 1 := by
    have total := Finset.abs_sum_le_sum_abs f P
    rw [eq,← Finset.add_sum_erase P (fun p => |f p|) hq] at total
    change |1+(n:ℤ)*t| ≤ |f q| + ∑ p ∈ V, |f p| at total
    have bounds := abs_le.mp total
    constructor
    · by_contra! h
      have : t ≤ -2 := by omega
      nlinarith [bounds.1]
    · by_contra! h
      have : 2 ≤ t := by omega
      nlinarith [bounds.2]
  have modV : Int.ModEq (d:ℤ) (∑ p ∈ V, f p) (r-1) := by
    have hm (p) (hp : p ∈ V) : Int.ModEq (d:ℤ) (f p) 1 := by
      have z := (good p hp).symm.mul_right (n/p:ℕ)
      rw [factor p (Finset.mem_erase.mp hp).2] at z
      exact z.trans unit
    have z := Int.ModEq.sum (s:=V) (f:=f) (g:=fun _ => (1:ℤ)) hm
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one,vc] using z
  have prodV : (∏ p ∈ V, (p:ℤ)) = (n/q:ℕ) := by
    have h : (∏ p ∈ V, p) = n/q := by
      apply Nat.eq_of_mul_eq_mul_right (prime q hq).pos
      rw [Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hq)]
      exact (Finset.prod_erase_mul P id hq).trans (Nat.prod_primeFactors_of_squarefree hs)
    rw [← Nat.cast_prod,h]
  let b := s q * ∏ p ∈ V, s p
  have bb : b^2=1 := by
    unfold b
    rw [mul_pow,sq_eq_one_iff.mpr (sgn q),one_mul,← Finset.prod_pow]
    exact Finset.prod_eq_one (fun p _ => sq_eq_one_iff.mpr (sgn p))
  have modQ : Int.ModEq (d:ℤ) (f q) b := by
    have z := Int.ModEq.prod (s:=V) (f:=fun p : ℕ => (p:ℤ)) (g:=s) good
    rw [prodV] at z
    exact z.mul_left (s q)
  have both := modQ.add modV
  rw [split] at both
  have last := ((unit.mul_right t).add_left 1).symm.trans both
  rw [one_mul,Int.modEq_iff_dvd] at last
  have bounds := sq_eq_one_iff.mp bb
  have le := Int.le_of_dvd (show 0 < b+(r-1)-(1+t) by omega) last
  omega

/-- The residue-three obstruction, after the joint restrictions. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → Squarefree n → ¬ n.Prime → n%4=3 →
    5 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors,
    ((p-1) ∣ (n-1) ∧ ¬ (p+1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) 1) ∨
    ((p+1) ∣ (n-1) ∧ ¬ (p-1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) (-1))) →
    (∀ p ∈ n.primeFactors, p*(p-1)+1 ≤ n/p) →
    let s := fun p : ℕ => if p-1 ∣ n-1 then (1:ℤ) else -1
    (n:ℤ) ∣ (∑ p ∈ n.primeFactors, (s p * (n/p:ℕ))) - 1 →
    (∀ d : ℕ, d ∣ n-1 → n.primeFactors.card < d →
      ∀ q ∈ n.primeFactors, ∃ p ∈ n.primeFactors, p ≠ q ∧ ¬ Int.ModEq d (p:ℤ) (s p)) →
    False

/-- The residue-one obstruction. In particular the unit is excluded. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → Squarefree n → ¬ n.Prime → n%4=1 →
    5 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors,
    ((p-1) ∣ (n-1) ∧ ¬ (p+1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) 1) ∨
    ((p+1) ∣ (n-1) ∧ ¬ (p-1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) (-1))) →
    (∀ p ∈ n.primeFactors, p*(p-1)+1 ≤ n/p) →
    let s := fun p : ℕ => if p-1 ∣ n-1 then (1:ℤ) else -1
    (n:ℤ) ∣ (∑ p ∈ n.primeFactors, (s p * (n/p:ℕ))) - 1 →
    (∀ d : ℕ, d ∣ n-1 → n.primeFactors.card < d →
      ∀ q ∈ n.primeFactors, ∃ p ∈ n.primeFactors, p ≠ q ∧ ¬ Int.ModEq d (p:ℤ) (s p)) →
    False

theorem main : H1 → H2 → OMA.R_mse_2615963_R1.H3 := by
  intro three one n hn ho hs np h
  have cast : (n:ℤ)-1=((n-1:ℕ):ℤ) := by rw [Int.natCast_sub (by omega),Int.natCast_one]
  rw [cast] at h
  have cond : ∀ p ∈ n.primeFactors,
    ((p-1) ∣ (n-1) ∧ ¬ (p+1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) 1) ∨
    ((p+1) ∣ (n-1) ∧ ¬ (p-1) ∣ (n-1) ∧ Int.ModEq (p:ℤ) (n/p:ℕ) (-1)) := by
    intro p hp
    rcases ChebyshevTest.sign_branches (Nat.prime_of_mem_primeFactors hp)
        (Nat.dvd_of_mem_primeFactors hp) h with ⟨d,u,m⟩|⟨d,u,m⟩
    · exact Or.inl ⟨d,u,(Int.modEq_iff_dvd.mpr m).symm⟩
    · exact Or.inr ⟨d,u,(Int.modEq_iff_dvd.mpr (by simpa only [sub_neg_eq_add] using m :
        (p:ℤ) ∣ (n/p:ℕ) - (-1:ℤ))).symm⟩
  have many := five_le_card_primeFactors hn np hs ho cond
  have large (p) (hp : p ∈ n.primeFactors) : p*(p-1)+1 ≤ n/p :=
    ChebyshevTest.cofactor_large (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp) hn np h
  let s := fun p : ℕ => if p-1 ∣ n-1 then (1:ℤ) else -1
  have integer := integral hs cond
  have ex := twoExceptions hn hs ho many s
    (fun p => by unfold s; split <;> simp) integer
  have cases : n%4=3 ∨ n%4=1 := by have := Nat.odd_iff.mp ho; omega
  rcases cases with h3|h1
  · exact three n hn ho hs np h3 many cond large integer ex
  · exact one n hn ho hs np h1 many cond large integer ex

end OMA.R_mse_2615963_R1_H3_R2
