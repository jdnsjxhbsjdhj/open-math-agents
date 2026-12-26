import OMAReductions.R_oeis_a220848_R2_H3_R1
import Mathlib

/-!
A220848. Inverse recovery from the larger index above the doubled-count boundary.

Credit: @qma951654-ctrl
Thanks to @mradon1337 for the statement, @tongjingqi (#103238) and
@intellicoins1 (#142105) for product estimates, and @PythonProgrammer77
(#296012) for the parent step and the three-term tail bounds.

Here D > 2s, where D and s count the divisors of the smaller and larger
indices m and n. Given only n, s and D we recover m and then its least
prime factor with integer roots, multiplication and division. We prove
the latter reconstruction with an error strictly below 1/5 before rounding.
It uses the top two terms from n and does not evaluate either sequence
value. The two residual tests distinguish the square with odd divisor count
from the even-count case. Neither exclusion is asserted in this file.
-/

namespace OMA.R_oeis_a220848_R2_H3_R1_H2_R1
open Finset OMA.S_oeis_a220848 DivisorSearch

/-- For odd s, write the larger index as x squared. -/
def H1 : Prop := ∀ x D : ℕ,
  let n := x^2
  let s := n.divisors.card
  let m := Nat.nthRoot D (n^s)
  5 ≤ s → Odd s → 2*s < D → 1024 < m → m.divisors.card=D → m < x →
  let U := (m^D).sqrt
  let J := 5*m^2*x^s*(n+1)
  let R := U*n
  let p := (J+R)/(5*R) - (m^2+m)
  p.Prime → p∣m → p=m.minFac →
  let K := 5*R*(m^2+m+p)
  K < J+R → J < K+R → a m ≠ a n

/-- For even s the divisor product of n is n raised to s/2. -/
def H2 : Prop := ∀ n k D : ℕ,
  let m := Nat.nthRoot D (n^(2*k))
  5 ≤ 2*k → n.divisors.card=2*k → 2*(2*k)<D → 1024 < m → m.divisors.card=D → m^2< n →
  let U := (m^D).sqrt
  let J := 5*m^2*n^k*(n+1)
  let R := U*n
  let p := (J+R)/(5*R) - (m^2+m)
  p.Prime → p∣m → p=m.minFac →
  let K := 5*R*(m^2+m+p)
  K < J+R → J < K+R → a m ≠ a n

section
variable {m n s D : ℕ}

lemma square_lt (hm : 1024 < m) (hl : m < n)
    (hc : 2*n.divisors.card < m.divisors.card) (he : a m=a n) : m^2< n := by
  have hn : 0 < n := by omega
  have hp := OMA.T67Bounds.lower m (by omega)
  rw [he] at hp
  by_contra! hk
  rcases hk.eq_or_lt with h|h
  · have hd : m∣n := by rw [h,sq];exact dvd_mul_right _ _
    have ht := card_le_card (Nat.divisors_subset_of_dvd hn.ne' hd)
    omega
  have h1 : (a n)^2≤ m^m.divisors.card := by
    calc
      _ ≤ (n+1)^n.divisors.card := OMA.T67Bounds.upper n hn
      _ ≤ (m^2)^n.divisors.card := Nat.pow_le_pow_left h _
      _ ≤ _ := by rw [←pow_mul];exact Nat.pow_le_pow_right (by omega) hc.le
  exact (not_lt.mpr h1) hp

lemma left_root (hm : 1024 < m) (hl : m < n) (hs : 5 ≤ n.divisors.card)
    (hc : 2*n.divisors.card < m.divisors.card) (he : a m=a n) :
    Nat.nthRoot m.divisors.card (n^n.divisors.card)=m := by
  have hn := square_lt hm hl hc he
  obtain ⟨_,_,_,_,_,_,u,hu,hu1,_⟩ := leading_tail_bounds (by omega : 3≤ m.divisors.card)
  obtain ⟨_,_,_,_,_,_,v,hv,hv0a,hv1,_⟩ := leading_tail_bounds (by omega : 3≤ n.divisors.card)
  have hm0 : 0 < (m:ℝ) := by positivity
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast (show 0< n by omega)
  have hl0 : 2*(m:ℝ)< n := by exact_mod_cast (show 2*m< n by nlinarith)
  have hU : 0< u := pos_of_mul_pos_right (by linarith only [hu1] : 0<(m:ℝ)*u) hm0.le
  have hvu : v< u := by
    apply lt_of_mul_lt_mul_left _ hn0.le
    linarith only [hu1,hv1,mul_lt_mul_of_pos_right hl0 hU]
  have hp : (0:ℝ)<(↑(∏ d∈m.divisors,d):ℝ) := by exact_mod_cast prod_pos (fun _ h => Nat.pos_of_mem_divisors h)
  have ht : (∏ d∈m.divisors,d) < (∏ d∈n.divisors,d) := by
    rw [he] at hu
    have hv0 : 0 < v := pos_of_mul_pos_right (by linarith only [hv0a] : 0<(n:ℝ)*v) hn0.le
    have ha : (↑(∏ d∈m.divisors,d):ℝ) < (↑(∏ d∈n.divisors,d):ℝ) := by
      apply lt_of_mul_lt_mul_right _ (by positivity : 0≤1+v)
      rw [←hv,hu]
      exact mul_lt_mul_of_pos_left (by linarith) hp
    exact_mod_cast ha
  apply Nat.nthRoot_eq_of_le_of_lt
  · rw [←OMA.T67Bounds.product_square,←OMA.T67Bounds.product_square]
    exact Nat.pow_le_pow_left ht.le 2
  exact (OMA.T67Bounds.lower n (by omega)).trans_le
    (he ▸ OMA.T67Bounds.upper m (by omega) : (a n)^2≤(m+1)^m.divisors.card)

lemma estimate {m n p q t U V x y : ℝ}
    (hm : 1024< m) (hn : m^2< n) (hp : 0< p) (hq : 0< q) (ht : p< t)
    (hpt : (p*t)^3≤ m^2) (hqn : q^2≤ n)
    (hU : 0< U) (hV : 0< V) (he : U*(1+x)=V*(1+y))
    (hx : m*x≤2) (hx1 : m+p≤ m^2*x) (hx2 : m^2*x≤ m+p+2*p*t/m)
    (hy : 1≤ n*y) (hy2 : n^2*y≤ n+2*q) :
    5*(U*n)*(m^2+m+p) < 5*m^2*V*(n+1)+U*n ∧
    5*m^2*V*(n+1) < 5*(U*n)*(m^2+m+p)+U*n := by
  have hm0 : 0< m := by linarith
  have hn0 : 0< n := by nlinarith
  have ht0 : 0< t := hp.trans ht
  have hy0 := pos_of_mul_pos_right (show 0< n*y by linarith) hn0.le
  have hx0 : x<1 := by nlinarith
  have hVU : V<2*U := by nlinarith only [he,mul_pos hV hy0,mul_lt_mul_of_pos_left hx0 hU]
  have hp3 : 10*(p*t)< m := by
    apply lt_of_pow_lt_pow_left₀ 3 hm0.le
    linarith only [hpt,mul_lt_mul_of_pos_right (show 1000< m by linarith) (by positivity : 0< m^2)]
  have hq1 : 20*q< n := by
    have hv : 400< n := by nlinarith
    by_contra! h
    linarith only [hqn,pow_le_pow_left₀ hn0.le h 2,mul_lt_mul_of_pos_right hv hn0]
  have hq2 : 10*m^2*V*q< U*n^2 := by
    calc
      _ < 10*n*V*q := by gcongr
      _ < 10*n*(2*U)*q := by gcongr
      _ = U*n*(20*q) := by ring
      _ < U*n*n := by gcongr
      _ = _ := by ring
  have hx3 : m^2*x< m+p+1/5 := by
    have hl : 2*p*t/m<1/5 := by rw [div_lt_iff₀ hm0];linarith only [hp3]
    linarith only [hx2,hl]
  constructor
  · apply lt_of_mul_lt_mul_right _ hn0.le
    linarith only [congrArg (· * (5*m^2*n^2)) he,
      mul_le_mul_of_nonneg_left hx1 (show 0≤5*U*n^2 by positivity),
      mul_le_mul_of_nonneg_left hy2 (show 0≤5*m^2*V by positivity),hq2]
  linarith only [congrArg (· * (5*m^2*n)) he,
    mul_lt_mul_of_pos_left hx3 (show 0<5*U*n by positivity),
    mul_le_mul_of_nonneg_left hy (show 0≤5*m^2*V by positivity)]

lemma narrow {U V : ℕ} (hm : 1024 < m) (hl : m < n) (hs : 5 ≤ n.divisors.card)
    (hc : 2*n.divisors.card < m.divisors.card) (he : a m=a n)
    (hu : (m^m.divisors.card).sqrt=U) (hv : (∏ d∈n.divisors,d)=V) :
    let J := 5*m^2*V*(n+1)
    let R := U*n
    let K := 5*R*(m^2+m+m.minFac)
    (J+R)/(5*R) - (m^2+m)=m.minFac ∧ K < J+R ∧ J < K+R := by
  have hsq := square_lt hm hl hc he
  have hcomp : ¬n.Prime := by
    intro h
    rw [Nat.Prime.divisors h,card_insert_of_notMem (by simpa using h.ne_one.symm),card_singleton] at hs
    omega
  have hU : (∏ d∈m.divisors,d)=U := by
    rw [←hu,←OMA.T67Bounds.product_square,Nat.sqrt_eq']
  have hUp : 0 < U := hU ▸ prod_pos (fun _ h => Nat.pos_of_mem_divisors h)
  have hVp : 0 < V := hv ▸ prod_pos (fun _ h => Nat.pos_of_mem_divisors h)
  obtain ⟨p,t,hp,ht,hp1,hpt,x,hx,_,hx0,hx1,hx2,_⟩ :=
    leading_tail_bounds (by omega : 3 ≤ m.divisors.card)
  obtain ⟨q,_,hq,_,hq1,_,y,hy,hy0,_,_,_,hy2⟩ :=
    leading_tail_bounds (by omega : 3 ≤ n.divisors.card)
  have hqt : q^2 ≤ n := by rw [hq];exact Nat.minFac_sq_le_self (by omega) hcomp
  have hb := small_divisor_product (by omega : 7 ≤ m.divisors.card) hp ht
  rw [he,hU] at hx
  rw [hv] at hy
  have h3 := estimate (m:=(m:ℝ)) (n:=(n:ℝ)) (p:=(p:ℝ)) (t:=(t:ℝ)) (q:=(q:ℝ))
    (by exact_mod_cast hm) (by exact_mod_cast hsq) (by positivity) (by positivity)
    (by exact_mod_cast hpt) (by exact_mod_cast hb) (by exact_mod_cast hqt)
    (by positivity) (by positivity) (hx.symm.trans hy) hx0 hx1 hx2 hy0 hy2
  rw [hp] at h3
  intro J R K
  have hu0 : K < J+R ∧ J < K+R := by
    unfold K J R
    exact_mod_cast h3
  have hr : 0 < R := by
    have hn : 0 < n := by omega
    unfold R;positivity
  have hh : (J+R)/(5*R)=m^2+m+m.minFac := by
    apply le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      unfold K at hu0
      linarith only [hu0.2,hr]
    rw [Nat.le_div_iff_mul_le (by positivity),mul_comm]
    exact hu0.1.le
  exact ⟨by rw [hh];omega,hu0⟩
end

theorem main : H1 → H2 → OMA.R_oeis_a220848_R2_H3_R1.H2 := by
  intro hOdd hEven m n hm hl hs hc he
  have hsq := square_lt hm hl hc he
  have hrt := left_root hm hl hs hc he
  have hp := Nat.minFac_prime (by omega : m≠1)
  have hv := OMA.T67Bounds.product_square n
  have hn : 0 < n := by omega
  rcases Nat.even_or_odd n.divisors.card with h|h
  · obtain ⟨k,hk⟩ := h
    rw [←two_mul] at hk
    have hV : (∏ d∈n.divisors,d)=n^k := by
      rw [hk,mul_comm 2 k,pow_mul] at hv
      exact Nat.mul_self_inj.mp (by simpa only [sq] using hv)
    obtain ⟨eq,lo,hi⟩ := narrow hm hl hs hc he rfl hV
    have R := hEven n k m.divisors.card
    rw [hk] at hrt hs hc
    dsimp only at R
    rw [hrt,eq]
      at R
    exact R hs hk hc hm rfl hsq hp (Nat.minFac_dvd _) rfl lo hi he
  obtain ⟨x,hx⟩ := square_of_odd_divisor_count hn h
  have hh : m < x := lt_of_pow_lt_pow_left' 2 (hsq.trans_eq hx)
  have hV : (∏ d∈n.divisors,d)=x^n.divisors.card := by
    rw [show n^n.divisors.card=(x^n.divisors.card)^2 by
      rw [←pow_mul,mul_comm,pow_mul,←hx]] at hv
    exact Nat.mul_self_inj.mp (by simpa only [sq] using hv)
  obtain ⟨eq,lo,hi⟩ := narrow hm hl hs hc he rfl hV
  subst n
  have R := hOdd x m.divisors.card
  dsimp only at R
  rw [hrt,eq] at R
  exact R hs h hc hm rfl hh hp (Nat.minFac_dvd _) rfl lo hi he

end OMA.R_oeis_a220848_R2_H3_R1_H2_R1
