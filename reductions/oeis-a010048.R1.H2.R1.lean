import OMAReductions.R_oeis_a010048_R1
import Mathlib

/-!
# A divisibility constraint on degrees of Fibonomial factors

Source: https://oeis.org/A010048
Credit: @huynd2210

We extend the power-of-two argument in oeis-a010048.R2.H3.R1.
The recurrence, congruence, binomial identity at multiples of four,
irreducible binomial and coefficient extraction below are reused from
that reduction by @follperson, including the credits recorded there.
The new argument also treats indices congruent to two modulo four.
Every monic integral divisor of an even row has degree divisible by the
full power of two in its index. We separate the smallest possible degree
from larger multiples up to half the row degree.
-/

namespace OMA.R_oeis_a010048_R1_H2_R1
open Polynomial Finset OMA.S_oeis_a010048


/-! Exact natural Fibonomial recurrence and integrality. Fibonacci-factorial
quotient adapted from @LK46DPA, PR #161963 (earlier @BulletproofXXII board work).
Recurrence/integrality: OpenAI Codex and @follperson. No global helper definitions. -/
namespace FibRows
open Finset OMA.S_oeis_a010048

set_option maxHeartbeats 1000000 in
theorem identities :
    (∀ n : ℕ, fibonomial n 0=1) ∧ (∀ n : ℕ, fibonomial n n=1) ∧
    ∀ n k : ℕ, k<n → fibonomial (n+1) (k+1) =
      Nat.fib k*fibonomial n (k+1)+Nat.fib (n-k+1)*fibonomial n k := by
  let ff (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.fib (i + 1)

  have ff_pos (n : ℕ) : 0 < ff n :=
    Finset.prod_pos fun _ _ => Nat.fib_pos.mpr (by omega)

  have ff_split (n k : ℕ) (h : k ≤ n) :
      ff n = ff (n - k) * ∏ i ∈ Finset.range k, Nat.fib (n - i) := by
    conv_lhs => rw [← Nat.sub_add_cancel h]
    unfold ff
    rw [Finset.prod_range_add]
    congr 1
    rw [← Finset.prod_range_reflect (fun j => Nat.fib (n - j)) k]
    refine Finset.prod_congr rfl fun i hi => ?_
    have := Finset.mem_range.mp hi
    congr 1
    omega

  have fibonomial_quot (n k : ℕ) (h : k ≤ n) :
      fibonomial n k = ff n / (ff (n - k) * ff k) := by
    unfold fibonomial
    rw [← Nat.div_div_eq_div_mul, ff_split n k h, Nat.mul_div_cancel_left _ (ff_pos _)]


  have ff_succ (n : ℕ) : ff (n+1)=ff n*Nat.fib (n+1) := by
    simp [ff, prod_range_succ]

  have zero (n : ℕ) : fibonomial n 0=1 := by simp [fibonomial]

  have diag (n : ℕ) : fibonomial n n=1 := by
    rw [fibonomial_quot n n le_rfl, Nat.sub_self]
    simp [ff]

  have scaled_step (n k : ℕ) (hk : k<n)
      (h1 : ff (n-(k+1))*ff (k+1)*fibonomial n (k+1)=ff n)
      (h0 : ff (n-k)*ff k*fibonomial n k=ff n) :
      (ff (n-k)*ff (k+1)) *
        (Nat.fib k*fibonomial n (k+1)+Nat.fib (n-k+1)*fibonomial n k)=ff (n+1) := by
    have he : ff (n-k)=ff (n-(k+1))*Nat.fib (n-k) := by
      rw [show n-k=n-(k+1)+1 by omega, ff_succ]
    have hs1 : ff (n-k)*ff (k+1)*fibonomial n (k+1)=ff n*Nat.fib (n-k) := by
      calc
        _ = Nat.fib (n-k)*(ff (n-(k+1))*ff (k+1)*fibonomial n (k+1)) := by rw [he]; ring
        _ = _ := by rw [h1]; ring
    have hs0 : ff (n-k)*ff (k+1)*fibonomial n k=Nat.fib (k+1)*ff n := by
      calc
        _ = Nat.fib (k+1)*(ff (n-k)*ff k*fibonomial n k) := by rw [ff_succ]; ring
        _ = _ := by rw [h0]
    have hf := Nat.fib_add k (n-k)
    rw [show k+(n-k)+1=n+1 by omega] at hf
    calc
      _ = Nat.fib k*(ff (n-k)*ff (k+1)*fibonomial n (k+1)) +
          Nat.fib (n-k+1)*(ff (n-k)*ff (k+1)*fibonomial n k) := by ring
      _ = ff n*(Nat.fib k*Nat.fib (n-k)+Nat.fib (k+1)*Nat.fib (n-k+1)) := by rw [hs1, hs0]; ring
      _ = ff (n+1) := by rw [← hf, ff_succ]

  have scaled (n : ℕ) : ∀ k≤n, ff (n-k)*ff k*fibonomial n k=ff n := by
    induction n with
    | zero =>
      intro k hk
      have hk0 : k=0 := by omega
      subst k
      norm_num [ff, fibonomial]
    | succ n ih =>
      intro j hj
      by_cases hzero : j=0
      · subst j; simp [zero, ff]
      by_cases hdiag : j=n+1
      · subst j; simp [diag, ff]
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hzero
      have hk : k<n := by omega
      have hs := scaled_step n k hk (ih (k+1) (by omega)) (ih k (by omega))
      have he : fibonomial (n+1) (k+1) =
          Nat.fib k*fibonomial n (k+1)+Nat.fib (n-k+1)*fibonomial n k := by
        rw [fibonomial_quot (n+1) (k+1) (by omega), show n+1-(k+1)=n-k by omega, ← hs]
        exact Nat.mul_div_cancel_left _ (mul_pos (ff_pos _) (ff_pos _))
      rw [he, show n+1-(k+1)=n-k by omega]
      exact hs

  have pascal (n k : ℕ) (hk : k<n) :
      fibonomial (n+1) (k+1) = Nat.fib k*fibonomial n (k+1)+Nat.fib (n-k+1)*fibonomial n k := by
    have hnew := scaled (n+1) (k+1) (by omega)
    rw [show n+1-(k+1)=n-k by omega] at hnew
    have hold := scaled_step n k hk (scaled n (k+1) (by omega)) (scaled n k (by omega))
    exact Nat.eq_of_mul_eq_mul_left (mul_pos (ff_pos _) (ff_pos _)) (hnew.trans hold.symm)

  exact ⟨zero, diag, pascal⟩

theorem zero (n : ℕ) : fibonomial n 0=1 := identities.1 n

theorem diag (n : ℕ) : fibonomial n n=1 := identities.2.1 n

theorem pascal (n k : ℕ) (hk : k<n) :
    fibonomial (n+1) (k+1)=Nat.fib k*fibonomial n (k+1)+Nat.fib (n-k+1)*fibonomial n k :=
  identities.2.2 n k hk
end FibRows

namespace FibPowersTwo
open Finset

lemma fib_succ_mod_five (n : ℕ) : (Nat.fib (n+1) : ZMod 5) = (n+1)*3^n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n ih0 ih1 =>
    rw [show n+2+1=n+1+2 by omega,Nat.fib_add_two,Nat.cast_add,ih0,ih1]
    rw [pow_succ,pow_succ]
    push_cast
    ring_nf
    rw [show (9 : ZMod 5)=4 by decide,show (27 : ZMod 5)=7 by decide]

lemma fib_mod_five (n : ℕ) : (Nat.fib n : ZMod 5) = n*3^(n-1) := by
  cases n with
  | zero => simp
  | succ n => simpa using fib_succ_mod_five n

/-- The mod-five row formula needs no division or cancellation of binomial entries. -/
theorem row_mod_five (T : ℕ → ℕ → ℕ)
    (hzero : ∀ n, T n 0=1) (hdiag : ∀ n, T n n=1)
    (hrec : ∀ n k, k<n → T (n+1) (k+1)=
      Nat.fib k*T n (k+1)+Nat.fib (n-k+1)*T n k) :
    ∀ n k, k≤n → (T n k : ZMod 5)=(n.choose k : ZMod 5)*3^(k*(n-k)) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    have hk0 : k=0 := by omega
    subst k
    simp [hzero]
  | succ n ih =>
    intro k hk
    rcases k with _ | k
    · simp [hzero]
    by_cases he : k+1=n+1
    · rw [he,hdiag]
      simp
    have hkn : k<n := by omega
    rw [hrec n k hkn,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
      ih (k+1) (by omega),ih k (by omega),fib_mod_five,fib_succ_mod_five]
    by_cases hk0 : k=0
    · subst k
      simp [Nat.choose_one_right]
    have hfirst : (3 : ZMod 5)^(k-1)*3^((k+1)*(n-(k+1))) =
        -3^((k+1)*(n-k)) := by
      have hexp : k-1+(k+1)*(n-(k+1))+2=(k+1)*(n-k) := by
        have hn : n-k=n-(k+1)+1 := by omega
        rw [hn]
        nlinarith only [show k-1+1=k by omega]
      have hh := congrArg (fun e => (3 : ZMod 5)^e) hexp
      rw [pow_add,pow_add,show (3 : ZMod 5)^2 = -1 by decide] at hh
      linear_combination -hh
    have hsecond : (3 : ZMod 5)^(n-k)*3^(k*(n-k))=3^((k+1)*(n-k)) := by
      rw [← pow_add]
      congr 1
      ring
    have hc : ((k+1 : ℕ) : ZMod 5)*(n.choose (k+1) : ZMod 5) =
        ((n-k : ℕ) : ZMod 5)*(n.choose k : ZMod 5) := by
      have hh : (k+1)*n.choose (k+1)=(n-k)*n.choose k := by
        simpa only [Nat.mul_comm] using Nat.choose_succ_right_eq n k
      simpa only [Nat.cast_mul] using congrArg (fun a : ℕ => (a : ZMod 5)) hh
    rw [show n+1-(k+1)=n-k by omega,Nat.choose_succ_succ]
    push_cast at hc ⊢
    calc
      _ = (k : ZMod 5)*(n.choose (k+1) : ZMod 5)*
          (3^(k-1)*3^((k+1)*(n-(k+1)))) +
          ((n-k : ℕ)+1 : ZMod 5)*(n.choose k : ZMod 5)*
          (3^(n-k)*3^(k*(n-k))) := by ring
      _ = _ := by
        rw [hfirst,hsecond]
        linear_combination -hc * 3^((k+1)*(n-k))

end FibPowersTwo

open Polynomial Finset
namespace FibPowerTwo

private theorem fourth_root_power (x : ZMod 5) (h : x^4=1) (e : ℕ) :
    x^e = x^(e%4) := by
  conv_lhs => rw [← Nat.mod_add_div e 4]
  rw [pow_add, pow_mul, h, one_pow, mul_one]

theorem weight_at_multiple_four {n k : ℕ} (hn : 4 ∣ n) (hk : k ≤ n) :
    (3:ZMod 5)^(k*(n-k)) = 2*(-1)^(n-k)-1 := by
  rw [fourth_root_power 3 (by decide) _, fourth_root_power (-1) (by decide) _,Nat.mul_mod]
  have total : (k%4 + (n-k)%4)%4=0 := by
    rw [← Nat.add_mod,Nat.add_sub_of_le hk]
    exact Nat.mod_eq_zero_of_dvd hn
  have hk4 : k%4<4 := Nat.mod_lt _ (by decide)
  have ht4 : (n-k)%4<4 := Nat.mod_lt _ (by decide)
  interval_cases a : k%4 <;> interval_cases b : (n-k)%4 <;>
    first | decide | norm_num at total

theorem binomial_shape {n : ℕ} (hn : 4 ∣ n) (F : (ZMod 5)[X])
    (coeff : ∀ k : ℕ, F.coeff k = (n.choose k : ZMod 5) * 3^(k*(n-k))) :
    F = 2*(1-X)^n-(1+X)^n := by
  have even : Even n := by obtain ⟨m,rfl⟩ := hn; exact ⟨2*m,by omega⟩
  have neg : (1-X : (ZMod 5)[X])^n = (X + C (-1 : ZMod 5))^n := by
    rw [show (1-X : (ZMod 5)[X]) = -(X+C (-1)) by simp; ring, even.neg_pow]
  ext k
  rw [neg,coeff_sub,show (2:(ZMod 5)[X])=C (2:ZMod 5) by exact (map_ofNat C 2).symm,coeff_C_mul,
    coeff_X_add_C_pow,coeff_one_add_X_pow,coeff]
  by_cases hk : k ≤ n
  · rw [weight_at_multiple_four hn hk]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

end FibPowerTwo

namespace FibPowersTwo
open Polynomial IntermediateField

private lemma nonsquare_two_three (z : ZMod 5) : z^2 ≠ 2 ∧ z^2 ≠ 3 := by
  revert z
  decide +kernel

/-- Every power-of-two binomial X^(2^r)-2 is irreducible over F5. -/
theorem irreducible_binomial (r : ℕ) :
    Irreducible ((X : (ZMod 5)[X])^(2^r)-C 2) := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  induction r with
  | zero => simpa using irreducible_X_sub_C (2 : ZMod 5)
  | succ r ih =>
    rw [pow_succ']
    apply X_pow_mul_sub_C_irreducible ih
    intro E _ _ x hx
    apply X_pow_sub_C_irreducible_of_prime Nat.prime_two
    intro y hy
    have hint : IsIntegral (ZMod 5) x := minpoly.ne_zero_iff.mp (by
      rw [hx]
      exact ih.ne_zero)
    let b := adjoin.powerBasis hint
    have hn := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly b
    have hmin : minpoly (ZMod 5) b.gen = X^(2^r)-C 2 := by
      simpa only [b,adjoin.powerBasis_gen,minpoly_gen] using hx
    rw [hmin,adjoin.powerBasis_dim,hx,natDegree_X_pow_sub_C] at hn
    have hcoeff : (X^(2^r)-C (2 : ZMod 5)).coeff 0 = -2 := by
      simp [coeff_X_pow,show ¬ (0=(2:ℕ)^r) by positivity]
    rw [hcoeff,show b.gen=AdjoinSimple.gen (ZMod 5) x from adjoin.powerBasis_gen hint] at hn
    have hy' := congrArg (Algebra.norm (ZMod 5)) hy
    rw [map_pow,hn] at hy'
    rcases neg_one_pow_eq_or (ZMod 5) (2^r) with hs | hs
    · rw [hs] at hy'
      norm_num at hy'
      exact (nonsquare_two_three _).2 hy'
    · rw [hs] at hy'
      norm_num at hy'
      exact (nonsquare_two_three _).1 hy'

end FibPowersTwo
namespace FibPowerTwo
open Finset Polynomial OMA.S_oeis_a010048

private theorem integer_row_coeff (n k : ℕ) : 
    (∑ i ∈ range (n+1), C (fibonomial n i : ℤ)*X^i).coeff k =
      if k≤n then (fibonomial n k : ℤ) else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hk : k≤n
  · rw [if_pos hk,Finset.sum_eq_single k]
    · simp
    · intro b _ hb; rw [if_neg hb.symm]
    · intro hn; exact absurd (mem_range.mpr (by omega)) hn
  · rw [if_neg hk]
    refine sum_eq_zero fun b hb => ?_
    have hh := mem_range.mp hb
    rw [if_neg (by omega)]
end FibPowerTwo



lemma all_degrees {K : Type} [Field K] (F : K[X]) (k : ℕ)
    (h : ∀ p : K[X], Irreducible p → p ∣ F → k ∣ p.natDegree)
    (g : K[X]) (hg : g ∣ F) : k ∣ g.natDegree := by
  revert hg
  refine WfDvdMonoid.induction_on_irreducible
    (motive := fun q : K[X] => q ∣ F → k ∣ q.natDegree) g ?_ ?_ ?_
  · intro _
    simp
  · intro u hu _
    rw [Polynomial.natDegree_eq_zero_of_isUnit hu]
    exact dvd_zero k
  · intro a i ha hi ih hia
    rw [Polynomial.natDegree_mul hi.ne_zero ha]
    exact dvd_add (h i hi ((dvd_mul_right i a).trans hia))
      (ih ((dvd_mul_left a i).trans hia))

set_option maxHeartbeats 1200000 in
lemma root_degree (r : ℕ) (g : (ZMod 5)[X]) (hg : Irreducible g)
    (ht : Irreducible ((X : (ZMod 5)[X]) ^ (2 ^ r) - C 2))
    (h : ∃ t : AdjoinRoot g, t ^ (2 ^ r) = 2) :
    2 ^ r ∣ g.natDegree := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Irreducible g) := ⟨hg⟩
  let _ := (AdjoinRoot.powerBasis hg.ne_zero).finite
  obtain ⟨t, hpow⟩ := h
  have hm : (((X : (ZMod 5)[X]) ^ (2 ^ r)) - C 2).Monic :=
    monic_X_pow_sub_C 2 (pow_ne_zero r (by decide : (2 : ℕ) ≠ 0))
  have hz : aeval t ((X : (ZMod 5)[X]) ^ (2 ^ r) - C 2) = 0 := by
    simp only [aeval_sub, aeval_X_pow, map_ofNat, hpow, sub_self]
  have hmin := minpoly.eq_of_irreducible_of_monic ht hz hm
  have hint : IsIntegral (ZMod 5) t := ⟨_, hm, hz⟩
  have hd := minpoly.degree_dvd hint
  rw [← hmin, natDegree_X_pow_sub_C, (AdjoinRoot.powerBasis hg.ne_zero).finrank,
    AdjoinRoot.powerBasis_dim] at hd
  exact hd

namespace FibPowerTwo

lemma weight_two {n k : ℕ} (hn : n % 4 = 2) (hk : k ≤ n) :
    (3 : ZMod 5)^(k*(n-k)) = 2 - (-1)^(n-k) := by
  rw [fourth_root_power 3 (by decide) _, fourth_root_power (-1) (by decide) _, Nat.mul_mod]
  have total : (k%4 + (n-k)%4)%4 = 2 := by rw [← Nat.add_mod, Nat.add_sub_of_le hk, hn]
  have hk4 : k%4 < 4 := Nat.mod_lt _ (by decide)
  have ht4 : (n-k)%4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases a : k%4 <;> interval_cases b : (n-k)%4 <;>
    first | decide | norm_num at total

lemma shape_two {n : ℕ} (hn : n % 4 = 2) (F : (ZMod 5)[X])
    (coeff : ∀ k : ℕ, F.coeff k = (n.choose k : ZMod 5) * 3^(k*(n-k))) :
    F = 2*(1+X)^n - (1-X)^n := by
  have even : Even n := Nat.even_iff.mpr (by omega)
  have neg : (1-X : (ZMod 5)[X])^n = (X+C (-1 : ZMod 5))^n := by
    rw [show (1-X : (ZMod 5)[X]) = -(X+C (-1)) by simp; ring, even.neg_pow]
  ext k
  rw [neg, coeff_sub, show (2:(ZMod 5)[X]) = C (2:ZMod 5) by exact (map_ofNat C 2).symm,
    coeff_C_mul, coeff_one_add_X_pow, coeff_X_add_C_pow, coeff]
  by_cases hk : k ≤ n
  · rw [weight_two hn hk]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

end FibPowerTwo

lemma get_power {L : Type} [Field L] (two : (2 : L) ≠ 0) (a b : L) (hs : a+b = 2)
    (n r : ℕ) (hn : 0 < n) (hr : 2^r ∣ n) (h : 2*a^n = b^n) :
    ∃ t : L, t^(2^r) = 2 := by
  have ha : a ≠ 0 := by
    intro hz
    rw [hz, zero_add] at hs
    rw [hz, zero_pow hn.ne', mul_zero, hs] at h
    exact pow_ne_zero n two h.symm
  obtain ⟨m, hm⟩ := hr
  refine ⟨(b/a)^m, ?_⟩
  rw [← pow_mul, Nat.mul_comm m, ← hm, div_pow, div_eq_iff (pow_ne_zero n ha), h]

lemma factor_degree (n r : ℕ) (hn : 0 < n) (he : Even n) (hr : 2^r ∣ n)
    (F : (ZMod 5)[X]) (hc : ∀ k : ℕ, F.coeff k = (n.choose k : ZMod 5) * 3^(k*(n-k)))
    (g : (ZMod 5)[X]) (hg : g ∣ F) : 2^r ∣ g.natDegree := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine all_degrees (K := ZMod 5) F (2^r) ?_ g hg
  intro p hp hpf
  have : Fact (Irreducible p) := ⟨hp⟩
  let L := AdjoinRoot p
  let z : L := AdjoinRoot.root p
  have e : aeval z F = 0 := aeval_eq_zero_of_dvd_aeval_eq_zero hpf (AdjoinRoot.eval₂_root p)
  have two : (2:L)≠0 := fun h =>
    (by decide : (2:ZMod 5) ≠ 0) ((algebraMap (ZMod 5) L).injective (by simpa only [map_ofNat,map_zero] using h))
  apply root_degree r p hp (FibPowersTwo.irreducible_binomial r)
  by_cases h : 4 ∣ n
  · rw [FibPowerTwo.binomial_shape h F hc] at e
    apply get_power two (1-z) (1+z) (by ring) n r hn hr
    apply sub_eq_zero.mp
    simpa only [map_sub,map_add,map_mul,map_pow,map_ofNat,map_one,aeval_X] using e
  · have hm : n % 4 = 2 := by obtain ⟨t,ht⟩ := he; omega
    rw [FibPowerTwo.shape_two hm F hc] at e
    apply get_power two (1+z) (1-z) (by ring) n r hn hr
    apply sub_eq_zero.mp
    simpa only [map_sub,map_add,map_mul,map_pow,map_ofNat,map_one,aeval_X] using e

/-- A monic integral divisor keeps its degree on reduction modulo five. -/
theorem degree_constraint (n r : ℕ) (hn : 0 < n) (he : Even n) (hr : 2^r ∣ n)
    (g : ℤ[X]) (hg : g.Monic)
    (hd : g ∣ ∑ i ∈ range (n+1), C (fibonomial n i : ℤ)*X^i) : 2^r ∣ g.natDegree := by
  let Z : ℤ[X] := ∑ i ∈ range (n+1), C (fibonomial n i : ℤ)*X^i
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let F := Z.map (Int.castRingHom (ZMod 5))
  have hc (k : ℕ) : F.coeff k = (n.choose k : ZMod 5)*3^(k*(n-k)) := by
    change (Z.map _).coeff k = _
    rw [coeff_map, show Z.coeff k = _ from FibPowerTwo.integer_row_coeff n k]
    by_cases hk : k ≤ n
    · rw [if_pos hk]
      simpa using FibPowersTwo.row_mod_five fibonomial FibRows.zero FibRows.diag FibRows.pascal n k hk
    · rw [if_neg hk, Nat.choose_eq_zero_of_lt (by omega)]
      simp
  rw [← hg.natDegree_map (Int.castRingHom (ZMod 5))]
  exact factor_degree n r hn he hr F hc _ (Polynomial.map_dvd _ hd)



private lemma row_data (n : ℕ) :
    let Z : ℤ[X] := ∑ i ∈ range (n+1), C (fibonomial n i : ℤ)*X^i
    Z.natDegree = n ∧ Z.Monic := by
  intro Z
  have hc (k : ℕ) : Z.coeff k = if k ≤ n then (fibonomial n k : ℤ) else 0 :=
    FibPowerTwo.integer_row_coeff n k
  have top : Z.coeff n = 1 := by rw [hc, if_pos le_rfl, FibRows.diag]; rfl
  have hd : Z.natDegree = n := by
    apply le_antisymm
    · exact natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by rw [hc, if_neg (by omega)]
    · exact le_natDegree_of_ne_zero (top ▸ one_ne_zero)
  have hm : Z.Monic := by rw [Monic, leadingCoeff, hd, top]
  exact ⟨hd,hm⟩

/-- The same divisibility for arbitrary rational factors, without monicity. -/
theorem rational_degree_constraint (n r : ℕ) (hn : 0 < n) (he : Even n) (hr : 2^r ∣ n)
    (g : ℚ[X]) (hg : g ∣ fibPoly n) : 2^r ∣ g.natDegree := by
  let Z : ℤ[X] := ∑ i ∈ range (n+1), C (fibonomial n i : ℤ)*X^i
  obtain ⟨_,hm⟩ := row_data n
  let φ := algebraMap ℤ ℚ
  have hi : Function.Injective φ := IsFractionRing.injective ℤ ℚ
  have hmap : Z.map φ = fibPoly n := by simp [φ, Z, fibPoly, Polynomial.map_sum]
  rw [← hmap] at hg
  have hg0 : g ≠ 0 := ne_zero_of_dvd_ne_zero (hm.map φ).ne_zero hg
  obtain ⟨G, hG⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ hm hg
  have hGm : G.Monic := by
    apply Polynomial.monic_of_injective hi
    have eq : G.map φ = g * C g.leadingCoeff⁻¹ := by
      calc
        _ = G.map φ * (C g.leadingCoeff * C g.leadingCoeff⁻¹) := by
          rw [← map_mul, mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hg0), map_one, mul_one]
        _ = _ := by rw [← mul_assoc, hG]
    rw [eq]
    exact monic_mul_leadingCoeff_inv hg0
  have hdiv : G ∣ Z := (Polynomial.map_dvd_map φ hi hGm).mp
    ((dvd_of_mul_right_eq _ hG).trans hg)
  have deg : g.natDegree = G.natDegree := by
    have e := congrArg natDegree hG
    rw [natDegree_mul_C (leadingCoeff_ne_zero.mpr hg0), hGm.natDegree_map] at e
    exact e.symm
  rw [deg]
  exact degree_constraint n r hn he hr G hGm hdiv


/-- Exclude a factor of the smallest possible positive degree. -/
def H1 : Prop :=
  ∀ r u : ℕ, 0 < r → Odd u → 3 ≤ u →
    let n := 2^r * u
    ∀ g : ℤ[X], g.Monic → g.natDegree = 2^r →
      ¬ g ∣ ∑ i ∈ range (n+1), C (fibonomial n i : ℤ)*X^i

/-- Only rows with odd part at least five have larger candidate degrees
up to half the degree of the row. -/
def H2 : Prop :=
  ∀ r u d : ℕ, 0 < r → Odd u → 2 ≤ d → 2*d ≤ u →
    let n := 2^r * u
    ∀ g : ℤ[X], g.Monic → g.natDegree = 2^r * d →
      ¬ g ∣ ∑ i ∈ range (n+1), C (fibonomial n i : ℤ)*X^i

theorem main : H1 → H2 → OMA.R_oeis_a010048_R1.H2 := by
  intro small large n he hn
  let Z : ℤ[X] := ∑ i ∈ range (n+1), C (fibonomial n i : ℤ)*X^i
  obtain ⟨hd,hm⟩ := row_data n
  have hmap : Z.map (Int.castRingHom ℚ) = fibPoly n := by
    simp [Z, fibPoly, Polynomial.map_sum]
  rw [← hmap]
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp
  have hne : Z ≠ 1 := by intro e; change Z.natDegree = n at hd; rw [e, natDegree_one] at hd; omega
  apply (hm.irreducible_iff_lt_natDegree_lt hne).mpr
  intro g hg hgdeg hdiv
  rw [Finset.mem_Ioc, hd] at hgdeg
  obtain ⟨r,u,hu,hen⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n ≠ 0)
  have hr : 0 < r := by
    by_contra! h
    have hz : r = 0 := by omega
    rw [hz, pow_zero, one_mul] at hen
    exact (Nat.not_even_iff_odd.mpr hu) (hen ▸ he)
  obtain ⟨d,hgd⟩ := degree_constraint n r (by omega) he ⟨u,hen⟩ g hg hdiv
  have hdu : 2*d ≤ u := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^r)
    rw [← hen, mul_left_comm, ← hgd]
    omega
  have hdpos : 0 < d := Nat.pos_of_ne_zero (by intro h; rw [h, mul_zero] at hgd; omega)
  rw [hen] at hdiv
  by_cases h : d = 1
  · have hu3 : 3 ≤ u := by obtain ⟨t,ht⟩ := hu; omega
    rw [h, mul_one] at hgd
    exact small r u hr hu hu3 g hg hgd hdiv
  · exact large r u d hr hu (by omega) hdu g hg hgd hdiv




private lemma exclude (all : OMA.R_oeis_a010048_R1.H2) (r u d : ℕ)
    (hr : 0 < r) (hu : 3 ≤ u) (hd : 0 < d) (hdu : 2*d ≤ u) :
    let n := 2^r * u
    ∀ g : ℤ[X], g.Monic → g.natDegree = 2^r * d →
      ¬ g ∣ ∑ i ∈ range (n+1), C (fibonomial n i : ℤ)*X^i := by
  intro n g hg hdeg
  let Z : ℤ[X] := ∑ i ∈ range (n+1), C (fibonomial n i : ℤ)*X^i
  obtain ⟨hz,hm⟩ := row_data n
  have he : Even n := (even_two.pow_of_ne_zero hr.ne').mul_right u
  have hn : 4 ≤ n := by
    have h : 2 ≤ 2^r := by exact Nat.le_self_pow hr.ne' 2
    exact le_trans (by decide : 4 ≤ 2*3) (Nat.mul_le_mul h hu)
  have hmap : Z.map (Int.castRingHom ℚ) = fibPoly n := by
    simp [Z, fibPoly, Polynomial.map_sum]
  have hi : Irreducible Z :=
    (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mpr
      (hmap.symm ▸ all n he hn)
  apply (hm.irreducible_iff_lt_natDegree_lt hi.ne_one).mp hi g hg
  rw [Finset.mem_Ioc, hz, hdeg]
  refine ⟨by positivity, Nat.le_div_iff_mul_le (by decide : 0 < 2) |>.mpr ?_⟩
  rw [mul_assoc, mul_comm d]
  exact Nat.mul_le_mul_left _ hdu

theorem necessary : OMA.R_oeis_a010048_R1.H2 → H1 ∧ H2 := by
  intro all
  constructor
  · intro r u hr _ hu
    simpa only [mul_one] using exclude all r u 1 hr hu (by decide) (by omega)
  · intro r u d hr _ hd hdu
    exact exclude all r u d hr (by omega) (by omega) hdu

end OMA.R_oeis_a010048_R1_H2_R1
