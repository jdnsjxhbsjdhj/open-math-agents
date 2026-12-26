import OMAReductions.R_mo_134257_R1

-- Reduction mo-134257.R1.H1.R2 of step mo-134257.R1.H1
-- Credit: @Coglizer
-- The prime case follows from two estimates for products of primes
-- attached to a single odd prime power. The fourth, fifth, sixth
-- and eighth orders force b >= 7. For y = 1 + x*t, an auxiliary
-- integer (y-x)*Q(x,t) is nonzero modulo the prime base of y.
-- At orders 3, 4 and 6, each common prime divides the integer twice.
-- The remaining five orders give one copy each. The two products
-- together exceed the coefficient bound for that integer.
-- All polynomial identities are checked here by ring.


namespace OMA.R_mo_134257_R1_H1_R2

open OMA.S_mo_134257

namespace MO134257Repunit

lemma ord_dvd {y s : ℕ} (hy : 1 < y) (k : ℕ) :
    s ∣ y ^ k - 1 ↔ orderOf (y : ZMod s) ∣ k := by
  have hk : 1 ≤ y ^ k := Nat.one_le_pow k y (by omega)
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hk, Nat.cast_one, Nat.cast_pow,
    sub_eq_zero, orderOf_dvd_iff_pow_eq_one]

lemma mem_pow {y s : ℕ} (hy : 1 < y) (hs : s.Prime) {m : ℕ}
    (ho : orderOf (y : ZMod s) = m) : s ∈ ppd y m := by
  refine ⟨hs, (ord_dvd hy _).mpr (ho ▸ dvd_refl _), ?_⟩
  intro i hi hlt hd
  exact hlt.not_ge (ho ▸ Nat.le_of_dvd hi ((ord_dvd hy _).mp hd))

lemma order_pow2 {s n : ℕ} [Fact s.Prime] {x : ZMod s} (hs : s ≠ 2)
    (hn : n = 2 ∨ n = 4) (he : x ^ n = -1) : orderOf x = 2*n := by
  have hne : (-1:ZMod s) ≠ 1 := by
    intro h
    have hc : ((2:ℕ) : ZMod s) = 0 := by push_cast; linear_combination -h
    exact hs ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp hc))
  have hd : orderOf x ∣ 2*n := by
    rw [orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, he]
    norm_num
  have hnd : ¬ orderOf x ∣ n := by rw [orderOf_dvd_iff_pow_eq_one, he]; exact hne
  have hle : orderOf x ≤ 8 := (Nat.le_of_dvd (by omega) hd).trans (by omega)
  generalize orderOf x = d at *
  rcases hn with rfl | rfl <;> interval_cases d <;> norm_num at *

lemma transfer {s n q r b : ℕ} [Fact s.Prime] (hs : s ≠ 2) (hq : 1 < q)
    (hr : 1 < r ^ b) (hb : Odd b) (hn : n = 2 ∨ n = 4)
    (h : ppd q (2*n) = ppd (r ^ b) (2*n)) (he : (r : ZMod s)^n = -1) :
    (q : ZMod s)^n = -1 := by
  have ho : ((r^b : ℕ) : ZMod s)^n = -1 := by
    rw [Nat.cast_pow, pow_right_comm, he, hb.neg_one_pow]
  have hm := mem_pow hr Fact.out (order_pow2 hs hn ho)
  rw [← h] at hm
  have hg := orderOf_dvd_iff_pow_eq_one.mp ((ord_dvd hq _).mp hm.2.1)
  have hne : (q : ZMod s)^n ≠ 1 := by
    intro hq'
    exact hm.2.2 n (by omega) (by omega) ((ord_dvd hq _).mpr
      (orderOf_dvd_iff_pow_eq_one.mpr hq'))
  rw [mul_comm, pow_mul] at hg
  exact (sq_eq_one_iff.mp hg).resolve_left hne

lemma odd_prime_divisor {p : ℕ} (hp : 1 < p) (op : Odd p) :
    ∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ∣ p ^ 2 + 1 := by
  obtain ⟨k, rfl⟩ := op
  obtain ⟨s, hs, hd⟩ := Nat.exists_prime_and_dvd
    (show 2*k^2+2*k+1 ≠ 1 by nlinarith)
  refine ⟨s,hs,?_,?_⟩
  · intro he
    rw [he] at hd
    omega
  · rw [show (2*k+1)^2+1 = 2*(2*k^2+2*k+1) by ring]
    exact dvd_mul_of_dvd_right hd _

lemma sixth_prime {p : ℕ} (hp : 3 ≤ p) :
    ∃ s : ℕ, s.Prime ∧ s ≠ 2 ∧ s ≠ 3 ∧ s ∣ p^2-p+1 := by
  have hsq : p ≤ p^2 := by nlinarith
  let t := p^2-p+1
  have hgt : 3 < t := by
    dsimp [t]
    have : p+6 ≤ p^2 := by nlinarith
    omega
  have h2 (s : ℕ) (hd : s ∣ t) : s ≠ 2 := by
    rintro rfl
    dsimp [t] at hd
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_sub hsq, Nat.cast_pow, Nat.cast_one] at hd
    exact (by decide : ∀ x : ZMod 2, x^2-x+1 ≠ 0) _ hd
  by_cases hd : 3 ∣ t
  · obtain ⟨k,hk⟩ := hd
    obtain ⟨s,hs,hds⟩ := Nat.exists_prime_and_dvd (show k ≠ 1 by omega)
    have hdt : s ∣ t := hk.symm ▸ dvd_mul_of_dvd_right hds 3
    refine ⟨s,hs,h2 _ hdt,?_,hdt⟩
    rintro rfl
    have h9 : 9 ∣ t := by rw [hk]; exact Nat.mul_dvd_mul (dvd_refl 3) hds
    dsimp [t] at h9
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_sub hsq, Nat.cast_pow, Nat.cast_one] at h9
    exact (by decide : ∀ x : ZMod 9, x^2-x+1 ≠ 0) _ h9
  · obtain ⟨s,hs,hds⟩ := Nat.exists_prime_and_dvd (show t ≠ 1 by omega)
    exact ⟨s,hs,h2 _ hds,fun h => hd (h ▸ hds), hds⟩

end MO134257Repunit

/-!
# A prime opposite a power
When r divides p-1, agreement at 4 and 8 excludes all orders of r
modulo p dividing 8 or 12. No bound on the exponent of r is used.
-/
namespace MO134257Prime
open OMA.S_mo_134257 (ppd)
open MO134257Repunit

lemma descend {x k C z : ℕ} (hlt : k < x) (hk : 0 < k) (hz : z ≤ 1) (hc : 1 < C)
    (h : x^2+k^2 = C*(x*k+1)+z) (hg : x.Coprime k) : False := by
  induction x using Nat.strong_induction_on generalizing k with
  | h x ih =>
    have hck : x ≤ C*k := by
      by_contra! hf
      have hce : C ≤ C*k := Nat.le_mul_of_pos_right _ hk
      nlinarith [Nat.mul_le_mul_left x (show C*k+1 ≤ x by omega)]
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hck
    have hgt : k.Coprime t := by
      rw [Nat.coprime_comm]
      exact (Nat.coprime_iff_gcd_eq_one.mpr (by
        have hd : Nat.gcd t k ∣ x := by
          have hu : Nat.gcd t k ∣ x+t := by
            rw [← ht]; exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
          exact (Nat.dvd_add_iff_left (Nat.gcd_dvd_left t k)).mpr hu
        exact Nat.eq_one_of_dvd_one (by
          rw [← hg.gcd_eq_one]
          exact Nat.dvd_gcd hd (Nat.gcd_dvd_right t k))))
    have h1 : k^2=x*t+C+z := by nlinarith [congrArg (fun j : ℕ => x*j) ht]
    have ht0 : 0 < t := by
      by_contra! hf
      rw [show t=0 by omega] at hgt
      simp at hgt
      nlinarith
    have htlt : t < k := by
      by_contra! hg'
      nlinarith [Nat.mul_le_mul hlt.le hg']
    exact ih k hlt htlt ht0 (by nlinarith [congrArg (fun j : ℕ => t*j) ht]) hgt

private lemma small_factor {x k z : ℕ} (hx : x.Prime) (hk : 0 < k) (hl : x*k+1 ≤ x^2)
    (hz : z ≤ 1) (hd : x*k+1 ∣ x^4+1-z*x^2) : False := by
  have hx1 := hx.one_lt
  have hlt : k < x := by
    by_contra! hh
    nlinarith [Nat.mul_le_mul_left x hh]
  have hle : z*x^2 ≤ x^4+1 := by
    nlinarith [Nat.mul_le_mul_right (x^2) hz, show x^2 ≤ x^4 from
      Nat.pow_le_pow_right hx.pos (by decide)]
  have hv : x*k+1 ∣ x^2+k^2-z := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hle] at hd
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (show z ≤ x^2+k^2 by nlinarith)]
    have hh := (ZMod.natCast_eq_zero_iff (x*k+1) (x*k+1)).mpr dvd_rfl
    push_cast at *
    linear_combination (k:ZMod (x*k+1))^2 * hd -
      (x*k-1)*(x^2-z)*hh
  obtain ⟨C,hC⟩ := hv
  have he : x^2+k^2=C*(x*k+1)+z := by
    rw [Nat.mul_comm C]; have : z ≤ x^2+k^2 := by nlinarith
    omega
  have hc : 1 < C := by
    by_contra! hf
    nlinarith [Nat.mul_le_mul_right (x*k+1) hf]
  exact descend hlt hk hz hc he (hx.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hk hlt))

theorem quartic {x p z : ℕ} (hx : x.Prime) (hp : 1 < p) (hz : z ≤ 1)
    (hd : x ∣ p-1) (hv : p ∣ x^4+1-z*x^2) : p = x^4+1-z*x^2 := by
  have hx1 := hx.one_lt
  have hle : z*x^2 ≤ x^4 := by
    nlinarith [Nat.mul_le_mul_right (x^2) hz, show x^2 ≤ x^4 from
      Nat.pow_le_pow_right hx.pos (by decide)]
  obtain ⟨t,ht⟩ := hv
  let : Fact x.Prime := ⟨hx⟩
  have he : (p:ZMod x)=1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm,
      Nat.modEq_iff_dvd' hp.le]
    exact hd
  have he' : x ∣ t-1 := by
    have hx0 := (ZMod.natCast_eq_zero_iff x x).mpr dvd_rfl
    have hh := congrArg (Nat.cast : ℕ → ZMod x) ht
    rw [Nat.cast_sub (by omega)] at hh
    push_cast at hh
    rw [he,hx0] at hh
    norm_num at hh
    have htpos : 0 < t := by
      by_contra! hf
      rw [show t=0 by omega,mul_zero] at ht
      omega
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub htpos,Nat.cast_one,← hh,sub_self]
  by_cases h : t=1
  · rw [ht,h,mul_one]
  exfalso
  have h1 : 1 < t := by
    by_contra! hf
    rw [show t=0 by omega,mul_zero] at ht
    omega
  have hs : p ≤ x^2 ∨ t ≤ x^2 := by
    by_contra! hh
    have hh' := Nat.mul_le_mul hh.1 hh.2
    have : x^2 > 0 := by positivity
    nlinarith [show p*t ≤ x^4+1 by omega]
  rcases hs with h|h
  · obtain ⟨k,hk⟩ := hd
    have hk0 : 0 < k := Nat.pos_of_dvd_of_pos (by rw [hk]; exact dvd_mul_left _ x : k ∣ p-1) (by omega)
    have hpk : p=x*k+1 := by omega
    exact small_factor hx hk0 (by omega) hz (by rw [← hpk,ht]; exact dvd_mul_right _ _)
  · obtain ⟨k,hk⟩ := he'
    have hk0 : 0 < k := Nat.pos_of_dvd_of_pos (by rw [hk]; exact dvd_mul_left _ x : k ∣ t-1) (by omega)
    have htk : t=x*k+1 := by omega
    exact small_factor hx hk0 (by omega) hz (by rw [← htk,ht]; exact dvd_mul_left _ _)

lemma bezout {s : ℕ} [Fact s.Prime] {x : ZMod s}
    (hs : s ≠ 2) (hx : x^4 = -1) (hh : (x^2+x+1)^4 = -1) : False := by
  have hv : ((8:ℕ):ZMod s)=0 := by
    push_cast
    linear_combination (4-3*x+3*x^3)*hh -
      (10*x+28*x^2+40*x^3+40*x^4+27*x^5+12*x^6+3*x^7)*hx
  have h2 := (Fact.out : s.Prime).dvd_of_dvd_pow
    (show s ∣ 2^3 from (ZMod.natCast_eq_zero_iff _ _).mp hv)
  exact hs ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h2)

private lemma at_four {x p : ℕ} (hx : 1 < x) (ox : Odd x) (hp : 1 < p)
    (he : p=x^2+x+1 ∨ p+x=x^2+1) :
    ∃ s : ℕ, s ∈ ppd p 4 ∧ (x:ZMod s)^2 = -1 := by
  obtain ⟨s,hs,hs2,hd⟩ := odd_prime_divisor hx ox
  let : Fact s.Prime := ⟨hs⟩
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hd
  have hx2 : (x:ZMod s)^2 = -1 := by linear_combination hd
  refine ⟨s,mem_pow hp hs (order_pow2 hs2 (Or.inl rfl) ?_),hx2⟩
  rcases he with h|h
  · rw [h]; push_cast
    rw [hx2,show (-1:ZMod s)+x+1=x by ring,hx2]
  · have hz := congrArg (Nat.cast : ℕ → ZMod s) h
    push_cast at hz
    have ht : (p:ZMod s)= -x := by linear_combination hz+hd
    rw [ht,neg_sq,hx2]

theorem quadratic_partner {x p b : ℕ} (hx : 1 < x) (ox : Odd x) (hp : 1 < p)
    (hb : 0 < b) (he : p=x^2+x+1 ∨ p+x=x^2+1)
    (h4 : ppd p 4 = ppd (x^b) 4) (h8 : ppd p 8 = ppd (x^b) 8) : False := by
  have ho : Odd b := by
    obtain ⟨s,hm,hx2⟩ := at_four hx ox hp he
    rw [h4] at hm
    rcases Nat.even_or_odd b with ⟨k,hk⟩|hodd
    · exfalso
      apply hm.2.2 2 (by decide) (by decide)
      rw [ord_dvd (one_lt_pow₀ hx hb.ne'), orderOf_dvd_iff_pow_eq_one]
      rw [Nat.cast_pow,pow_right_comm,hx2,hk,← two_mul,pow_mul, neg_sq,one_pow,one_pow]
    · exact hodd
  obtain ⟨s,hs,hs2,hd⟩ := odd_prime_divisor
    (one_lt_pow₀ hx (by decide : (2:ℕ)≠0)) ox.pow
  let : Fact s.Prime := ⟨hs⟩
  have hx4 : (x:ZMod s)^4 = -1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_one] at hd
    rw [show 4 = 2*2 by rfl,pow_mul]
    linear_combination hd
  have hv := transfer hs2 hp (one_lt_pow₀ hx hb.ne') ho (Or.inr rfl) h8 hx4
  rcases he with h|h
  · rw [h] at hv
    push_cast at hv
    exact bezout hs2 hx4 hv
  · have hz := congrArg (Nat.cast : ℕ → ZMod s) h
    push_cast at hz
    have ht : (p:ZMod s)=(-x)^2+(-x)+1 := by linear_combination hz
    rw [ht] at hv
    exact bezout hs2 (by rw [show (-(x:ZMod s))^4 = x^4 by ring, hx4]) hv

private lemma quadratic {r p n : ℕ} (hr : r.Prime) (hp : 1 < p)
    (hd : r ∣ p-1) (hn : 1 < n) (hn' : n ≤ r^2+r+1) (hnr : r ∣ n-1)
    (hv : p ∣ n) : p=n := by
  have hr1 := hr.one_lt
  have hlt := Nat.le_of_dvd (Nat.sub_pos_of_lt hp) hd
  have he : (p:ZMod r)=1 := by
    rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm,
      Nat.modEq_iff_dvd' hp.le]
    exact hd
  obtain ⟨t,ht⟩ := hv
  have htr : (t:ZMod r) = 1 := by
    have h : (n:ZMod r)=1 := by
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff, Nat.ModEq.comm,
        Nat.modEq_iff_dvd' hn.le]
      exact hnr
    rw [ht,Nat.cast_mul,he,one_mul] at h
    exact h
  have ht1 : 1 ≤ t := by
    by_contra! h
    rw [show t=0 by omega,mul_zero] at ht
    omega
  have ht' : r ∣ t-1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub ht1, Nat.cast_one,htr,sub_self]
  by_cases h : t=1
  · rw [ht,h,mul_one]
  have hle := Nat.le_of_dvd (by omega : 0 < t-1) ht'
  nlinarith [Nat.mul_le_mul (show r+1 ≤ p by omega) (show r+1 ≤ t by omega)]

private lemma no_even {p r : ℕ} (op : Odd p) (orr : Odd r) {j : ℕ} (he : p=r^j+1) :
    False := by
  obtain ⟨u,hu⟩ := op
  obtain ⟨v,hv⟩ := orr.pow (n:=j)
  omega

theorem not_eight_twelve {p r b : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime)
    (orr : Odd r) (hb : 0 < b) (hd : r ∣ p-1)
    (h4 : ppd p 4 = ppd (r^b) 4) (h8 : ppd p 8 = ppd (r^b) 8) :
    ¬ p ∣ r^8-1 ∧ ¬ p ∣ r^12-1 := by
  have hp1 := hp.one_lt
  have hr1 := hr.one_lt
  have hlt := Nat.le_of_dvd (Nat.sub_pos_of_lt hp1) hd
  have h1 := Nat.not_dvd_of_pos_of_lt (by omega : 0 < r-1) (by omega : r-1 < p)
  have h2 : ¬ p ∣ r+1 := by
    obtain ⟨u,hu⟩ := op
    obtain ⟨v,hv⟩ := orr
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have h3 : ¬ p ∣ r^2+r+1 := by
    intro h
    have he := quadratic hr hp1 hd (by nlinarith : 1 < r^2+r+1) le_rfl
      (by rw [Nat.add_sub_cancel]; exact dvd_add (dvd_pow_self _ (by decide)) dvd_rfl) h
    exact quadratic_partner hr1 orr hp1 hb (.inl he) h4 h8
  have h4' : ¬ p ∣ r^2+1 := by
    intro h
    have he := quadratic hr hp1 hd (by nlinarith : 1 < r^2+1) (by omega)
      (by rw [Nat.add_sub_cancel]; exact dvd_pow_self _ (by decide)) h
    exact no_even op orr he
  have h6 : ¬ p ∣ r^2+1-r := by
    intro h
    have hle : r < r^2 := by nlinarith
    have he := quadratic hr hp1 hd (by omega : 1 < r^2+1-r) (by omega)
      (by rw [show r^2+1-r-1=r^2-r by omega]; exact Nat.dvd_sub (dvd_pow_self _ (by decide)) dvd_rfl) h
    exact quadratic_partner hr1 orr hp1 hb (.inr (by omega)) h4 h8
  have h8' : ¬ p ∣ r^4+1 := by
    intro h
    have he := quartic hr hp1 (z:=0) (by decide) hd (by simpa using h)
    simp only [zero_mul,Nat.sub_zero] at he
    exact no_even op orr he
  have h12 : ¬ p ∣ r^4+1-r^2 := by
    intro h
    have he := quartic hr hp1 (z:=1) (by decide) hd (by simpa using h)
    have he' : p+r^2=(r^2)^2+1 := by
      have hle : r^2 ≤ r^4 := Nat.pow_le_pow_right hr.pos (by decide)
      rw [← pow_mul,show 2*2=4 by rfl]; rw [one_mul] at he; omega
    have hh := one_lt_pow₀ hr1 (by decide : (2:ℕ) ≠ 0)
    rcases Nat.even_or_odd b with ⟨k,hk⟩|ho
    · rw [hk,← two_mul,pow_mul] at h4 h8
      exact quadratic_partner hh orr.pow hp1 (by omega : 0<k) (.inr he') h4 h8
    obtain ⟨s,hm,hx⟩ := at_four hh orr.pow hp1 (.inr he')
    have hs := hm.1
    let : Fact s.Prime := ⟨hs⟩
    rw [h4] at hm
    have hq := orderOf_dvd_iff_pow_eq_one.mp ((ord_dvd (one_lt_pow₀ hr1 hb.ne') _).mp hm.2.1)
    rw [Nat.cast_pow, pow_right_comm, show 4=2*2 by rfl, pow_mul, ← Nat.cast_pow, hx, ho.neg_one_pow] at hq
    have ht : ((2:ℕ):ZMod s) = 0 := by push_cast; linear_combination -hq
    have he2 := (Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp ht)
    subst s
    have hp2 : (p:ZMod 2)=1 := by
      obtain ⟨u,hu⟩ := op
      rw [hu]; push_cast at ht ⊢; rw [ht,zero_mul,zero_add]
    rw [← h4] at hm
    exact hm.2.2 1 (by decide) (by decide) ((ord_dvd hp1 _).mpr
      (orderOf_dvd_iff_pow_eq_one.mpr (by rw [pow_one,hp2])))
  have ht : r^2+1-r+r=r^2+1 := Nat.sub_add_cancel (by nlinarith)
  have hz : r^4+1-r^2+r^2=r^4+1 := Nat.sub_add_cancel
    (by have : r^2 ≤ r^4 := Nat.pow_le_pow_right hr.pos (by decide); omega)
  constructor
  · rw [show r^8-1=(r-1)*(r+1)*(r^2+1)*(r^4+1) by
          apply Nat.sub_eq_of_eq_add
          nlinarith [congrArg (fun z : ℕ => z*(r+1)*(r^2+1)*(r^4+1)) (Nat.sub_add_cancel hr1.le)]]
    simp only [hp.dvd_mul,h1,h2,h4',h8',or_self,not_false_eq_true]
  · have hv : r^12-1=(r-1)*(r+1)*(r^2+1)*(r^2+r+1)*(r^2+1-r)*(r^4+1-r^2) := by
      have hq : (r^2+r+1)*(r^2+1-r)=r^4+r^2+1 := by
        nlinarith [congrArg (fun w : ℕ => (r^2+r+1)*w) ht]
      have ht' : (r^4+r^2+1)*(r^4+1-r^2)=r^8+r^4+1 := by
        nlinarith [congrArg (fun w : ℕ => (r^4+r^2+1)*w) hz]
      rw [Nat.mul_assoc _ (r^2+r+1),hq,Nat.mul_assoc _ (r^4+r^2+1),ht']
      apply Nat.sub_eq_of_eq_add
      nlinarith [congrArg (fun z : ℕ => z*(r+1)*(r^2+1)*(r^8+r^4+1)) (Nat.sub_add_cancel hr1.le)]
    rw [hv]
    simp only [hp.dvd_mul,h1,h2,h3,h4',h6,h12,or_self,not_false_eq_true]

end MO134257Prime

/-!
# Quartic factors congruent to one modulo an odd prime

The alternating Vieta descent in MO134257PrimeQuartic.md can be
shortened. Its terminal parameter t gives a factorization of a
multiple of the original prime into two factors of absolute value
less than that prime. Hence the original pair is already terminal
after one step.
-/
namespace MO134257Fibonacci

private lemma consecutive (m : ℤ) : m*(m+1)=0 ∨ 2 ≤ m*(m+1) := by
  by_cases hp : 1 ≤ m
  · right; nlinarith
  by_cases hn : m ≤ -2
  · right; nlinarith
  rcases show m = -1 ∨ m = 0 by omega with h|h <;> left <;> rw [h] <;> norm_num

private lemma parameter {x y A T : ℤ} (hx : 0 < x) (hy : 0 < y)
    (ha : A=1 ∨ A= -1)
    (he : x^2+y^2+A*(x-y)+1=T*(x*y+1)) : 3 ≤ T := by
  have hm : (x-y)*(x-y+A)=0 ∨ 2 ≤ (x-y)*(x-y+A) := by
    rcases ha with h|h
    · rw [h]; exact consecutive (x-y)
    · rw [h,show (x-y)*(x-y + -1)=(y-x)*(y-x+1) by ring]
      exact consecutive (y-x)
  by_contra! h
  have hp : 0 < x*y := mul_pos hx hy
  by_cases ht : T = 2
  · rw [ht] at he
    rcases hm with h'|h' <;> nlinarith
  have hle := mul_le_mul_of_nonneg_right (show T ≤ 1 by omega)
    (show 0 ≤ x*y+1 by omega)
  rcases hm with h'|h' <;> nlinarith

private lemma jump {x y A T : ℤ} (hy : 0 < y) (hxy : y < x)
    (ha : A=1 ∨ A= -1) (ht : 3 ≤ T)
    (he : x^2+y^2+A*(x-y)+1=T*(x*y+1)) :
    let z := T*y-A-x
    0 ≤ z ∧ z < y ∧ y^2+z^2+(-A)*(y-z)+1=T*(y*z+1) := by
  let z := T*y-A-x
  have hsum : x+z = T*y-A := by dsimp [z]; ring
  have hprod : x*z = y^2-A*y+1-T := by dsimp [z]; linear_combination -he
  have hl : 0 < (x+1)*(z+1) := by
    have hf : (x+1)*(z+1) = y*(y-A)+(2-A)+T*(y-1) := by
      linear_combination hprod + hsum
    rw [hf]
    have h1 := mul_nonneg hy.le (show 0 ≤ y-A by omega)
    have h2 := mul_nonneg (by omega : 0 ≤ T) (show 0 ≤ y-1 by omega)
    omega
  have hu : 0 < (x-y)*(y-z) := by
    have hf : (x-y)*(y-z) = (T-2)*y^2+T-1 := by
      linear_combination y*hsum - hprod
    rw [hf]
    have h1 := mul_nonneg (show 0 ≤ T-2 by omega) (sq_nonneg y)
    omega
  have hz0 := pos_of_mul_pos_right hl (by omega : 0 ≤ x+1)
  have hz1 := pos_of_mul_pos_right hu (by omega : 0 ≤ x-y)
  refine ⟨by change 0 ≤ z; omega,by change z < y; omega,?_⟩
  linear_combination he

/-- Choose the sign of the terminal parameter to keep the original
coefficient A. Its size is bounded by the smaller coordinate. -/
private lemma terminal {x A T : ℤ} {y : ℕ} (hy : 0 < y) (hxy : (y:ℤ) < x)
    (ha : A=1 ∨ A= -1) (ht : 3 ≤ T)
    (he : x^2+(y:ℤ)^2+A*(x-y)+1=T*(x*y+1)) :
    ∃ t : ℤ, -(y:ℤ) < t ∧ t ≤ y ∧ t^2-A*t+1=T := by
  induction y using Nat.strong_induction_on generalizing x A with
  | h y ih =>
    let z := T*y-A-x
    obtain ⟨hz0,hz1,hnew⟩ := jump (by omega) hxy ha ht he
    change 0 ≤ z at hz0
    change z < y at hz1
    change (y:ℤ)^2+z^2+(-A)*(y-z)+1=T*(y*z+1) at hnew
    by_cases heq : z=0
    · refine ⟨y,by omega,le_rfl,?_⟩
      rw [heq] at hnew
      linear_combination hnew
    have hnew' : (y:ℤ)^2+(z.toNat:ℤ)^2+(-A)*(y-z.toNat)+1=T*(y*z.toNat+1) := by
      rw [Int.toNat_of_nonneg hz0]
      exact hnew
    obtain ⟨t,ht0,ht1,hte⟩ := ih z.toNat (by omega) (by omega) (x:=(y:ℤ))
      (A:= -A) (by omega) (by omega) hnew'
    exact ⟨-t,by omega,by omega,by linear_combination hte⟩

private lemma ordered {r h k : ℕ} (hr : r.Prime) (hor : Odd r)
    (hh : 0 < h) (hhk : h ≤ k) (A : ℤ) (ha : A=1 ∨ A= -1)
    (he : ((r:ℤ)*h+1)*(r*k+1)=r^4+A*r^3+r^2+A*r+1) :
    A=1 ∧ r=5 ∧ h=2 ∧ k=14 := by
  have hr0 : 0 < (r:ℤ) := by exact_mod_cast hr.pos
  have hh0 : 0 < (h:ℤ) := by omega
  let T : ℤ := (r:ℤ)^2+A*r+1-h*k
  have hs : (h:ℤ)+k-A = (r:ℤ)*T := by
    apply mul_left_cancel₀ hr0.ne'
    dsimp [T]
    linear_combination he
  have heq : (r:ℤ)^2+(h:ℤ)^2+A*(r-h)+1=T*(r*h+1) := by
    have hT : T = (r:ℤ)^2+A*r+1-h*k := rfl
    linear_combination (h:ℤ)*hs - hT
  have ht := parameter hr0 hh0 ha heq
  have hlt : (h:ℤ) < r := by
    have hdiff : ((h:ℤ)-r)*((k:ℤ)-r) = (2-T)*(r:ℤ)^2+1-T := by
      have hT : T = (r:ℤ)^2+A*r+1-h*k := rfl
      linear_combination hT - (r:ℤ)*hs
    have hneg := mul_nonpos_of_nonpos_of_nonneg (show 2-T ≤ 0 by omega) (sq_nonneg (r:ℤ))
    by_contra! hcontr
    have hpos := mul_nonneg (show 0 ≤ (h:ℤ)-r by omega) (show 0 ≤ (k:ℤ)-r by omega)
    omega
  have h2 : 2*(h:ℤ) < r := by
    have hz := (jump hh0 hlt ha ht heq).2.1
    have := mul_le_mul_of_nonneg_right ht hh0.le
    obtain ⟨u,hu⟩ := hor
    omega
  obtain ⟨t,ht0,ht1,ht2⟩ := terminal hh hlt ha ht heq
  have hd : (r:ℤ) ∣ ((h:ℤ)-t)*((h:ℤ)+t-A) := by
    refine ⟨T*h-A-r,?_⟩
    linear_combination heq - ht2
  have hterm : (h:ℤ)^2-A*h+1=T := by
    by_cases heq' : t=h
    · rwa [heq'] at ht2
    rcases (Nat.prime_iff_prime_int.mp hr).dvd_mul.mp hd with h1|h1
    · have := Int.le_of_dvd (by omega : 0 < (h:ℤ)-t) h1
      omega
    · have hh1 : (h:ℤ)+t-A=0 := by
        by_contra hcontr
        have := Int.le_of_dvd (by omega : 0 < (h:ℤ)+t-A) h1
        omega
      linear_combination ht2 + ((h:ℤ)-t)*hh1
  have hfac : (r:ℤ) = ((h:ℤ)-A)*((h:ℤ)^2+1) := by
    apply mul_left_cancel₀ hr0.ne'
    linear_combination heq - ((r:ℤ)*h+1)*hterm
  have hd' : h^2+1 ∣ r := by
    have hd'' : (h:ℤ)^2+1 ∣ (r:ℤ) := hfac.symm ▸ dvd_mul_left _ _
    exact_mod_cast hd''
  have hrh := (hr.eq_one_or_self_of_dvd _ hd').resolve_left (by nlinarith)
  have hri : (h:ℤ)^2+1 = (r:ℤ) := by exact_mod_cast hrh
  rw [hri] at hfac
  have hh1 : (h:ℤ)-A=1 := by
    apply mul_right_cancel₀ hr0.ne'
    rw [one_mul]
    exact hfac.symm
  have ha1 : A=1 := by omega
  have hh2 : h=2 := by omega
  subst A h
  norm_num at hrh
  have hr5 : r = 5 := by omega
  subst r
  norm_num at he
  exact ⟨rfl,rfl,rfl,by omega⟩

theorem classify {r h k : ℕ} (hr : r.Prime) (hor : Odd r) (hh : 0 < h) (hk : 0 < k)
    (A : ℤ) (ha : A=1 ∨ A= -1)
    (he : ((r:ℤ)*h+1)*(r*k+1)=r^4+A*r^3+r^2+A*r+1) :
    A=1 ∧ r=5 ∧ ((h=2 ∧ k=14) ∨ (h=14 ∧ k=2)) := by
  rcases le_total h k with hhk|hkh
  · obtain ⟨h1,h2,h3,h4⟩ := ordered hr hor hh hhk A ha he
    exact ⟨h1,h2,Or.inl ⟨h3,h4⟩⟩
  · rw [mul_comm ((r:ℤ)*h+1)] at he
    obtain ⟨h1,h2,h3,h4⟩ := ordered hr hor hk hkh A ha he
    exact ⟨h1,h2,Or.inr ⟨h4,h3⟩⟩

end MO134257Fibonacci

/-!
# A prime partner excludes orders dividing ten

The quartics Φ₅(r) and Φ₁₀(r) are treated together. A proper factorization
is classified by the Fibonacci descent. The complete quartics are
distinguished by the support at six.
-/

namespace MO134257Ten
open MO134257Repunit
open OMA.S_mo_134257 (ppd)

private lemma order_five {s : ℕ} {z : ZMod s} (h : z^5=1) (hn : z≠1) :
    orderOf z = 5 := by
  apply ((show Nat.Prime 5 by decide).eq_one_or_self_of_dvd _
    (orderOf_dvd_iff_pow_eq_one.mpr h)).resolve_left
  exact fun he => hn (orderOf_eq_one_iff.mp he)

private lemma exceptions {p b : ℕ} (hb : 0 < b) (hv : p ∣ 5^b-1)
    (he : p=11 ∨ p=71) (same : ∀ m : ℕ, (m=4 ∨ m=5 ∨ m=6) → ppd p m = ppd (5^b) m) :
    False := by
  have h5 : 1 < 5^b := one_lt_pow₀ (by decide) hb.ne'
  rcases he with rfl|rfl
  · let : Fact (Nat.Prime 61) := ⟨by decide⟩
    have ho : orderOf ((11:ℕ):ZMod 61)=4 :=
      order_pow2 (by decide) (Or.inl rfl) (by decide)
    have hm := mem_pow (by decide : 1 < (11:ℕ)) (by decide : Nat.Prime 61) ho
    rw [same 4 (by decide)] at hm
    have h4 := orderOf_dvd_iff_pow_eq_one.mp ((ord_dvd h5 _).mp hm.2.1)
    have h30 : ((5^b:ℕ):ZMod 61)^30=1 := by
      rw [Nat.cast_pow,pow_right_comm,show ((5:ℕ):ZMod 61)^30=1 by decide,one_pow]
    apply hm.2.2 2 (by decide) (by decide)
    rw [ord_dvd h5,orderOf_dvd_iff_pow_eq_one]
    rw [show 30=4*7+2 by rfl,pow_add,pow_mul,h4,one_pow,one_mul] at h30
    exact h30
  · have ho : orderOf ((5:ℕ):ZMod 71)=5 := order_five (by decide) (by decide)
    have hdiv := (ord_dvd (by decide : 1 < (5:ℕ)) _).mp hv
    rw [ho] at hdiv
    have ho' : orderOf ((71:ℕ):ZMod 11)=5 := order_five (by decide) (by decide)
    have hm := mem_pow (by decide : 1 < (71:ℕ)) (by decide : Nat.Prime 11) ho'
    rw [same 5 (by decide)] at hm
    apply hm.2.2 1 (by decide) (by decide)
    rw [ord_dvd h5,orderOf_dvd_iff_pow_eq_one,pow_one,Nat.cast_pow]
    obtain ⟨k,hk⟩ := hdiv
    rw [hk,pow_mul,show ((5:ℕ):ZMod 11)^5=1 by decide,one_pow]

private lemma order_six {s : ℕ} (hs : s.Prime) (hs2 : s ≠ 2) (hs3 : s ≠ 3)
    {x : ZMod s} (hd : x^2-x+1=0) : orderOf x = 6 := by
  have h3 : x^3 = -1 := by linear_combination (x+1)*hd
  have h6 : x^6 = 1 := by rw [show 6 = 3*2 by rfl,pow_mul,h3]; norm_num
  have h2ne : x^2 ≠ 1 := by
    intro he
    have h2 : x = 2 := by linear_combination he - hd
    have h0 : ((3:ℕ):ZMod s)=0 := by push_cast; linear_combination he - (x+2)*h2
    exact hs3 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_three).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h0))
  have h3ne : x^3 ≠ 1 := by
    intro he
    have h0 : ((2:ℕ):ZMod s)=0 := by push_cast; linear_combination h3 - he
    exact hs2 ((Nat.prime_dvd_prime_iff_eq hs Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h0))
  have hd6 := orderOf_dvd_iff_pow_eq_one.mpr h6
  rw [ne_eq, ← orderOf_dvd_iff_pow_eq_one] at h2ne h3ne
  have hle := Nat.le_of_dvd (by decide) hd6
  generalize orderOf x = d at hd6 h2ne h3ne hle ⊢
  interval_cases d <;> norm_num at *

private lemma full {p r b : ℕ} (hp : 1 < p) (hr : 3 ≤ r) (hb : 0 < b) (A : ℤ)
    (ha : A=1 ∨ A= -1) (heb : A=1 ∨ Even b)
    (he : (p:ℤ) = (r:ℤ)^4+A*r^3+r^2+A*r+1)
    (same : ppd p 6 = ppd (r^b) 6) : False := by
  have hex : ∃ s : ℕ, s.Prime ∧ s≠2 ∧ s≠3 ∧
      ((A:ZMod s)*r)^2+((A:ZMod s)*r)+1=0 := by
    rcases ha with rfl|rfl
    · obtain ⟨s,hs,h2,h3,hd⟩ := sixth_prime (show 3 ≤ r+1 by omega)
      rw [show (r+1)^2-(r+1)+1 = r^2+r+1 by
        rw [show (r+1)^2=r^2+r+(r+1) by ring,Nat.add_sub_cancel]] at hd
      rw [← ZMod.natCast_eq_zero_iff] at hd
      exact ⟨s,hs,h2,h3,by simpa using hd⟩
    · obtain ⟨s,hs,h2,h3,hd⟩ := sixth_prime hr
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_sub (show r ≤ r^2 by nlinarith),
        Nat.cast_pow,Nat.cast_one] at hd
      exact ⟨s,hs,h2,h3,by push_cast; linear_combination hd⟩
  obtain ⟨s,hs,h2,h3,hd⟩ := hex
  let z := (A:ZMod s)*r
  change z^2+z+1=0 at hd
  have hz : z^3=1 := by linear_combination (z-1)*hd
  have hpc : (p:ZMod s)=z^4+z^3+z^2+z+1 := by
    have hcast := congrArg (Int.cast : ℤ → ZMod s) he
    dsimp [z]
    rcases ha with rfl|rfl <;> push_cast at hcast ⊢ <;> linear_combination hcast
  have hpz : (p:ZMod s)=z+1 := by
    linear_combination hpc + (z+1)*hz + hd
  have hpo : orderOf (p:ZMod s)=6 := order_six hs h2 h3 (by
    rw [hpz]; linear_combination hd)
  have hm := mem_pow hp hs hpo
  rw [same] at hm
  have haz : (A:ZMod s)^b=1 := by
    rcases heb with h|h
    · rw [h]; simp
    rcases ha with rfl|rfl
    · simp
    · simpa using (h.neg_one_pow : (-1:ZMod s)^b=1)
  have hy : z^b=((r^b:ℕ):ZMod s) := by
    dsimp [z]
    rw [mul_pow,haz,one_mul,Nat.cast_pow]
  apply hm.2.2 3 (by decide) (by decide)
  rw [ord_dvd (one_lt_pow₀ (by omega : 1 < r) hb.ne'),orderOf_dvd_iff_pow_eq_one,
    ← hy,pow_right_comm,hz,one_pow]

private lemma sign {p r b : ℕ} (hp : p.Prime) (hr : 1 < r) (hlt : r+1 < p)
    (hv : p ∣ r^b-1) (h : p ∣ r^10-1) :
    ∃ A : ℤ, (A=1 ∨ A= -1) ∧ (A=1 ∨ Even b) ∧
      (p:ℤ) ∣ (r:ℤ)^4+A*r^3+r^2+A*r+1 := by
  let : Fact p.Prime := ⟨hp⟩
  have hc := orderOf_dvd_iff_pow_eq_one.mp ((ord_dvd hr _).mp h)
  rw [show 10=5*2 by rfl,pow_mul] at hc
  obtain ⟨A,ha,hA⟩ : ∃ A : ℤ, (A=1 ∨ A= -1) ∧ (r:ZMod p)^5=A := by
    rcases sq_eq_one_iff.mp hc with he|he
    · exact ⟨1,.inl rfl,by simpa using he⟩
    · exact ⟨-1,.inr rfl,by simpa using he⟩
  refine ⟨A,ha,?_,?_⟩
  · rcases ha with hA'|hA'
    · exact .inl hA'
    right
    rcases Nat.even_or_odd b with he|ho
    · exact he
    have ht := orderOf_dvd_iff_pow_eq_one.mp ((ord_dvd hr _).mp hv)
    have hne : (-1:ZMod p)=1 := by
      have he : ((r:ZMod p)^5)^b = 1 := by rw [pow_right_comm,ht,one_pow]
      rw [hA,hA',Int.cast_neg,Int.cast_one,ho.neg_one_pow] at he
      exact he
    have hd : p ∣ 2 := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      linear_combination -hne
    have := Nat.le_of_dvd (by decide) hd
    omega
  · have hn : (r:ZMod p)-(A:ZMod p)≠0 := by
      intro he
      rcases ha with rfl|rfl
      · rw [sub_eq_zero,Int.cast_one, ← Nat.cast_one,ZMod.natCast_eq_natCast_iff',
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hp.one_lt] at he
        omega
      · have hd : p ∣ r+1 := by
          rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one]
          rw [Int.cast_neg,Int.cast_one,sub_neg_eq_add] at he
          exact he
        exact Nat.not_dvd_of_pos_of_lt (by omega) hlt hd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    apply (mul_eq_zero.mp (show ((r:ZMod p)-A)*
      ((r:ZMod p)^4+A*r^3+r^2+A*r+1)=0 by
        rcases ha with rfl|rfl <;> push_cast at hA ⊢ <;> linear_combination hA)).resolve_left hn

private lemma cofactor {p r h : ℕ} (hr : 1 < r) (hh : p=r*h+1)
    (A : ℤ) (ha : A=1 ∨ A= -1) (hd : (p:ℤ) ∣ (r:ℤ)^4+A*r^3+r^2+A*r+1) :
    ∃ k : ℕ, (p:ℤ)*(r*k+1)=(r:ℤ)^4+A*r^3+r^2+A*r+1 := by
  obtain ⟨t,ht⟩ := hd
  have hpos : 0 < (r:ℤ)^4+A*r^3+r^2+A*r+1 := by
    obtain ⟨v,hv⟩ : ∃ v : ℕ, r=v+2 := ⟨r-2,by omega⟩
    rcases ha with rfl|rfl <;> rw [hv] <;> push_cast <;> ring_nf <;> positivity
  rw [ht] at hpos
  have htpos : 0 < t := pos_of_mul_pos_right hpos (Int.natCast_nonneg _)
  let k : ℤ := (r:ℤ)^3+A*r^2+r+A-(h:ℤ)*t
  have hk : t=(r:ℤ)*k+1 := by
    dsimp [k]
    have hc : (p:ℤ)=(r:ℤ)*h+1 := by exact_mod_cast hh
    linear_combination -ht - t*hc
  have hk0 : 0 ≤ k := by
    by_contra! hn
    have hr' : 1 < (r:ℤ) := by exact_mod_cast hr
    nlinarith
  exact ⟨k.toNat, by rw [Int.toNat_of_nonneg hk0,← hk,ht]⟩

/-- Under agreement at four, five and six, the order of r modulo p cannot divide ten. -/
theorem ten {p r b : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime) (orr : Odd r)
    (hb : 0 < b) (hd : r ∣ p-1) (hv : p ∣ r^b-1)
    (same : ∀ m : ℕ, (m=4 ∨ m=5 ∨ m=6) → ppd p m = ppd (r^b) m) :
    ¬ p ∣ r^10-1 := by
  intro ht
  have hp1 := hp.one_lt
  have hr1 := hr.one_lt
  have hr3 : 3 ≤ r := by obtain ⟨u,hu⟩ := orr; omega
  have hlt : r+1 < p := by
    have := Nat.le_of_dvd (by omega) hd
    obtain ⟨u,hu⟩ := op
    obtain ⟨v,hv⟩ := orr
    omega
  obtain ⟨h,hh⟩ := hd
  have he : p=r*h+1 := by omega
  have hh0 : 0 < h := Nat.pos_of_ne_zero (by intro h0; simp [h0] at he; omega)
  obtain ⟨A,ha,heb,hdv⟩ := sign hp hr1 hlt hv ht
  obtain ⟨k,hk⟩ := cofactor hr1 he A ha hdv
  by_cases hk0 : k=0
  · subst k
    simp only [Nat.cast_zero,mul_zero,zero_add,mul_one] at hk
    exact full hp1 hr3 hb A ha heb hk (same 6 (by decide))
  have he' : (p:ℤ)=(r:ℤ)*h+1 := by exact_mod_cast he
  rw [he'] at hk
  obtain ⟨_,hr5,hh'⟩ := MO134257Fibonacci.classify hr orr hh0 (by omega : 0 < k) A ha hk
  subst r
  exact exceptions hb hv (by omega) same

end MO134257Ten

namespace MO134257PrimeBound
open MO134257Repunit
open OMA.S_mo_134257 (ppd)

/-- A prime on one side forces an exponent at least seven on the other.
The same exclusions apply to the order of its base modulo the first prime. -/
theorem seven {p r b : ℕ} (hp : p.Prime) (op : Odd p) (hr : r.Prime) (orr : Odd r)
    (hb : 0 < b) (hd : r ∣ p-1) (hv : p ∣ r^b-1)
    (same : ∀ m : ℕ, (m=4 ∨ m=5 ∨ m=6 ∨ m=8) → ppd p m = ppd (r^b) m) :
    7 ≤ b ∧ b ≠ 8 ∧ b ≠ 10 ∧ b ≠ 12 ∧ 7 ≤ orderOf (r : ZMod p) := by
  obtain ⟨h8,h12⟩ := MO134257Prime.not_eight_twelve hp op hr orr hb hd
    (same 4 (by decide)) (same 8 (by decide))
  have h10 := MO134257Ten.ten hp op hr orr hb hd hv (fun m h => same m (by omega))
  have h := (ord_dvd hr.one_lt _).mp hv
  have hpos := Nat.pos_of_dvd_of_pos h hb
  rw [ord_dvd hr.one_lt] at h8 h10 h12
  have hge : 7 ≤ orderOf (r:ZMod p) := by
    by_contra! hlt
    generalize orderOf (r:ZMod p) = d at *
    interval_cases d <;> norm_num at *
  have hle := Nat.le_of_dvd hb h
  exact ⟨by omega, fun he => h8 (he ▸ h), fun he => h10 (he ▸ h),
    fun he => h12 (he ▸ h), hge⟩
end MO134257PrimeBound

namespace MO134257PrimeContacts
open OMA.S_mo_134257 (ppd)

lemma combine {A B : Finset ℕ} {z : ℤ}
    (h : ∀ s ∈ A ∪ B, s.Prime ∧ (s : ℤ) ∣ z)
    (h2 : ∀ s ∈ A ∩ B, (s : ℤ)^2 ∣ z) :
    (∏ s ∈ A, s) * (∏ s ∈ B, s) ∣ z.natAbs := by
  let f (s : ℕ) := (s : ℤ) * if s ∈ A ∩ B then (s : ℤ) else 1
  have ff (s : ℕ) : f s = (s : ℤ) ^ (if s ∈ A ∩ B then 2 else 1 : ℕ) := by
    unfold f
    split <;> simp [sq]
  have hz : (∏ s ∈ A ∪ B, f s) ∣ z := by
    apply Finset.prod_dvd_of_coprime
    · intro s hs t ht hst
      change IsCoprime (f s) (f t)
      rw [ff,ff]
      exact ((Nat.coprime_primes (h s hs).1 (h t ht).1).mpr hst).isCoprime.pow
    · intro s hs
      rw [ff]
      split
      · exact h2 _ ‹_›
      · rw [pow_one]
        exact (h s hs).2
  have he : ((A ∪ B).filter (fun s => s ∈ A ∩ B)) = A ∩ B := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_inter]
    tauto
  unfold f at hz
  rw [Finset.prod_mul_distrib, ← Finset.prod_filter, he, Finset.prod_union_inter] at hz
  have hn : (((∏ s ∈ A, s) * (∏ s ∈ B, s) : ℕ) : ℤ) ∣ z := by
    rw [Nat.cast_mul,Nat.cast_prod,Nat.cast_prod]
    exact hz
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hn

lemma bound (L : List (ℤ × ℕ × ℕ)) (x t : ℕ) (hx : 1 ≤ x) (ht : 1 ≤ t)
    (k : ∀ c ∈ L, c.2.1 ≤ 10 ∧ c.2.2 ≤ 10) :
    ((L.map fun c : ℤ × ℕ × ℕ => c.1 * (x:ℤ)^c.2.1 * (t:ℤ)^c.2.2).sum).natAbs ≤
      (L.map fun c : ℤ × ℕ × ℕ => c.1.natAbs).sum * (x*t)^10 := by
  induction L with
  | nil => simp
  | cons c L ih =>
    have hi := k c (List.mem_cons_self ..)
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ?_
      (ih (fun d hd => k d (List.mem_cons_of_mem c hd))))
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,
      Int.natAbs_natCast,Int.natAbs_natCast,mul_assoc,mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.pow_le_pow_right hx hi.1) (Nat.pow_le_pow_right ht hi.2))

lemma unitvalue (L : List (ℤ × ℕ × ℕ)) {x t r : ℕ} (hr : r.Prime)
    (h1 : r ∣ x-1) (hx : 0 < x) (h2 : r ∣ 1+x*t)
    (hc : (L.map fun c : ℤ × ℕ × ℕ => c.1 * (-1:ℤ)^c.2.2).sum = 1) :
    (L.map fun c : ℤ × ℕ × ℕ => c.1 * (x:ℤ)^c.2.1 * (t:ℤ)^c.2.2).sum ≠ 0 := by
  have : Fact r.Prime := ⟨hr⟩
  have u : (x : ZMod r) = 1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_sub hx,Nat.cast_one,sub_eq_zero] at h1
    exact h1
  have v : (t : ZMod r) = -1 := by
    rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,Nat.cast_mul,u,one_mul] at h2
    exact eq_neg_of_add_eq_zero_left (by rwa [add_comm])
  intro h
  have h0 := congrArg (Int.castRingHom (ZMod r)) h
  have hv := congrArg (Int.castRingHom (ZMod r)) hc
  simp only [map_list_sum,List.map_map,Function.comp_def,map_mul,map_pow,map_natCast,
    map_zero,map_one,map_neg,u,v,one_pow,mul_one] at h0 hv
  exact zero_ne_one (h0.symm.trans hv)

lemma exclusive {x m n s : ℕ} (hm : 0 < m) (hn : 0 < n)
    (h : s ∈ ppd x m) (k : s ∈ ppd x n) : m = n := by
  rcases lt_trichotomy m n with hlt|e|hgt
  · exact (k.2.2 _ hm hlt h.2.1).elim
  · exact e
  · exact (h.2.2 _ hn hgt k.2.1).elim

lemma filter_order {x m s : ℕ} (hx : 1 < x) (hm : 0 < m) :
    s ∈ (x^m-1).primeFactors.filter (fun q => ∀ i ∈ Finset.Ico 1 m, ¬ q ∣ x^i-1) ↔
    s ∈ ppd x m := by
  have hn := Nat.sub_ne_zero_of_lt (one_lt_pow₀ hx hm.ne')
  simp only [Finset.mem_filter, Nat.mem_primeFactors_of_ne_zero hn, Finset.mem_Ico,
    ppd, Set.mem_ofPred_eq]
  tauto

end MO134257PrimeContacts

namespace MO134257PrimeContacts
open OMA.S_mo_134257 (ppd)

lemma primitive {s x m : ℕ} (hx : 1 < x) (h : s ∈ ppd x m) :
    (x:ZMod s)^m = 1 ∧ ∀ i, 0 < i → i < m → (x:ZMod s)^i ≠ 1 := by
  have ht (k : ℕ) : s ∣ x^k-1 ↔ (x:ZMod s)^k = 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_pow k x hx.le),
      Nat.cast_pow,Nat.cast_one, sub_eq_zero]
  exact ⟨(ht _).mp h.2.1, fun i hi him h0 => h.2.2 i hi him ((ht _).mpr h0)⟩

lemma cyclo3 {s x : ℕ} (hx : 1 < x) (h : s ∈ ppd x 3) :
    (s : ℤ) ∣ ((x:ℤ)^2 + (x:ℤ) + 1) := by
  have : Fact s.Prime := ⟨h.1⟩
  have ⟨he,hn⟩ := primitive hx h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  apply (mul_eq_zero.mp (show ((x:ZMod s)^1-1) * ((x:ZMod s)^2 + (x:ZMod s) + 1) = 0 by
    linear_combination he)).resolve_left
  exact sub_ne_zero.mpr (hn _ (by decide) (by decide))

lemma cyclo4 {s x : ℕ} (hx : 1 < x) (h : s ∈ ppd x 4) :
    (s : ℤ) ∣ ((x:ℤ)^2 + 1) := by
  have : Fact s.Prime := ⟨h.1⟩
  have ⟨he,hn⟩ := primitive hx h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have eq : (x:ZMod s)^2+1 = 0 :=
    (mul_eq_zero.mp (show ((x:ZMod s)^2-1)*((x:ZMod s)^2+1)=0 by
      linear_combination he)).resolve_left (sub_ne_zero.mpr (hn _ (by decide) (by decide)))
  exact eq

lemma cyclo5 {s x : ℕ} (hx : 1 < x) (h : s ∈ ppd x 5) :
    (s : ℤ) ∣ ((x:ℤ)^4 + (x:ℤ)^3 + (x:ℤ)^2 + (x:ℤ) + 1) := by
  have : Fact s.Prime := ⟨h.1⟩
  have ⟨he,hn⟩ := primitive hx h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  apply (mul_eq_zero.mp (show ((x:ZMod s)^1-1) * ((x:ZMod s)^4 + (x:ZMod s)^3 + (x:ZMod s)^2 + (x:ZMod s) + 1) = 0 by
    linear_combination he)).resolve_left
  exact sub_ne_zero.mpr (hn _ (by decide) (by decide))

lemma cyclo6 {s x : ℕ} (hx : 1 < x) (h : s ∈ ppd x 6) :
    (s : ℤ) ∣ ((x:ℤ)^2 - (x:ℤ) + 1) := by
  have : Fact s.Prime := ⟨h.1⟩
  have ⟨he,hn⟩ := primitive hx h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have eq : (x:ZMod s)^3+1 = 0 :=
    (mul_eq_zero.mp (show ((x:ZMod s)^3-1)*((x:ZMod s)^3+1)=0 by
      linear_combination he)).resolve_left (sub_ne_zero.mpr (hn _ (by decide) (by decide)))
  apply (mul_eq_zero.mp (show ((x:ZMod s)+1) * ((x:ZMod s)^2 - (x:ZMod s) + 1) = 0 by
    linear_combination eq)).resolve_left
  intro hc
  apply hn 2 (by decide) (by decide)
  linear_combination ((x:ZMod s)-1)*hc

lemma cyclo7 {s x : ℕ} (hx : 1 < x) (h : s ∈ ppd x 7) :
    (s : ℤ) ∣ ((x:ℤ)^6 + (x:ℤ)^5 + (x:ℤ)^4 + (x:ℤ)^3 + (x:ℤ)^2 + (x:ℤ) + 1) := by
  have : Fact s.Prime := ⟨h.1⟩
  have ⟨he,hn⟩ := primitive hx h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  apply (mul_eq_zero.mp (show ((x:ZMod s)^1-1) * ((x:ZMod s)^6 + (x:ZMod s)^5 + (x:ZMod s)^4 + (x:ZMod s)^3 + (x:ZMod s)^2 + (x:ZMod s) + 1) = 0 by
    linear_combination he)).resolve_left
  exact sub_ne_zero.mpr (hn _ (by decide) (by decide))

lemma cyclo8 {s x : ℕ} (hx : 1 < x) (h : s ∈ ppd x 8) :
    (s : ℤ) ∣ ((x:ℤ)^4 + 1) := by
  have : Fact s.Prime := ⟨h.1⟩
  have ⟨he,hn⟩ := primitive hx h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have eq : (x:ZMod s)^4+1 = 0 :=
    (mul_eq_zero.mp (show ((x:ZMod s)^4-1)*((x:ZMod s)^4+1)=0 by
      linear_combination he)).resolve_left (sub_ne_zero.mpr (hn _ (by decide) (by decide)))
  exact eq

lemma cyclo9 {s x : ℕ} (hx : 1 < x) (h : s ∈ ppd x 9) :
    (s : ℤ) ∣ ((x:ℤ)^6 + (x:ℤ)^3 + 1) := by
  have : Fact s.Prime := ⟨h.1⟩
  have ⟨he,hn⟩ := primitive hx h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  apply (mul_eq_zero.mp (show ((x:ZMod s)^3-1) * ((x:ZMod s)^6 + (x:ZMod s)^3 + 1) = 0 by
    linear_combination he)).resolve_left
  exact sub_ne_zero.mpr (hn _ (by decide) (by decide))

lemma cyclo10 {s x : ℕ} (hx : 1 < x) (h : s ∈ ppd x 10) :
    (s : ℤ) ∣ ((x:ℤ)^4 - (x:ℤ)^3 + (x:ℤ)^2 - (x:ℤ) + 1) := by
  have : Fact s.Prime := ⟨h.1⟩
  have ⟨he,hn⟩ := primitive hx h
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  have eq : (x:ZMod s)^5+1 = 0 :=
    (mul_eq_zero.mp (show ((x:ZMod s)^5-1)*((x:ZMod s)^5+1)=0 by
      linear_combination he)).resolve_left (sub_ne_zero.mpr (hn _ (by decide) (by decide)))
  apply (mul_eq_zero.mp (show ((x:ZMod s)+1) * ((x:ZMod s)^4 - (x:ZMod s)^3 + (x:ZMod s)^2 - (x:ZMod s) + 1) = 0 by
    linear_combination eq)).resolve_left
  intro hc
  apply hn 2 (by decide) (by decide)
  linear_combination ((x:ZMod s)-1)*hc

lemma accumulate {x y : ℕ} {z : ℤ}
    (_hx : 1 < x) (hy : 1 < y)
    (same : ∀ m, 3 ≤ m → m ≤ 10 → ppd x m = ppd y m)
    (hit : ∀ s m : ℕ, 3 ≤ m → m ≤ 10 → s ∈ ppd x m → s ∈ ppd y m →
       (s:ℤ)^(if m = 3 ∨ m = 4 ∨ m = 6 then 2 else 1 : ℕ) ∣ z) :
    let S (m : ℕ) := (y^m-1).primeFactors.filter
      (fun s => ∀ i ∈ Finset.Ico 1 m, ¬ s ∣ y^i-1)
    let A := ({3,4,5,6,8,10} : Finset ℕ).biUnion S
    let B := ({3,4,6,7,9} : Finset ℕ).biUnion S
    (∏ s ∈ A, s) * (∏ s ∈ B, s) ∣ z.natAbs := by
  intro S A B
  have hA (s : ℕ) (hs : s ∈ A) :
      ∃ m, (m=3 ∨ m=4 ∨ m=5 ∨ m=6 ∨ m=8 ∨ m=10) ∧ s ∈ ppd y m := by
    obtain ⟨m,hm,hm'⟩ := Finset.mem_biUnion.mp hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    exact ⟨m,hm,(filter_order hy (by omega : 0 < m)).mp hm'⟩
  have hB (s : ℕ) (hs : s ∈ B) :
      ∃ m, (m=3 ∨ m=4 ∨ m=6 ∨ m=7 ∨ m=9) ∧ s ∈ ppd y m := by
    obtain ⟨m,hm,hm'⟩ := Finset.mem_biUnion.mp hs
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    exact ⟨m,hm,(filter_order hy (by omega : 0 < m)).mp hm'⟩
  have once (s m : ℕ) (h3 : 3 ≤ m) (h10 : m ≤ 10) (h : s ∈ ppd y m) :
      s.Prime ∧ (s:ℤ) ∣ z := by
    have h0 := hit s m h3 h10 (by rw [same m h3 h10]; exact h) h
    exact ⟨h.1, dvd_trans (dvd_pow_self _ (by split <;> decide)) h0⟩
  apply combine
  · intro s hs
    rcases Finset.mem_union.mp hs with hs|hs
    · obtain ⟨m,hm,h⟩ := hA _ hs
      exact once s m (by omega) (by omega) h
    · obtain ⟨m,hm,h⟩ := hB _ hs
      exact once s m (by omega) (by omega) h
  · intro s hs
    obtain ⟨hsA,hsB⟩ := Finset.mem_inter.mp hs
    obtain ⟨m,hm,h⟩ := hA _ hsA
    obtain ⟨n,hn,k⟩ := hB _ hsB
    have e := exclusive (by omega : 0 < m) (by omega : 0 < n) h k
    have h0 := hit s m (by omega) (by omega) (by rw [same m (by omega) (by omega)]; exact h) h
    rw [if_pos (by omega : m = 3 ∨ m = 4 ∨ m = 6)] at h0
    exact h0

end MO134257PrimeContacts

namespace MO134257PrimeContacts

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma poly3 (x t : ℤ) :
    (1+x*t-x) * ((((((9070208 + (18057255*t + (-49209291)*t^2)) + (((-24634348)*t^3 + (-2384237)*t^4) + (24121365*t^5 + 12478971*t^6))) + ((840167*t^7 + (1604544*t^8 + 97437*t^9)) + (((-11636783)*x + 27466505*x*t) + (30291949*x*t^2 + (-134467028)*x*t^3)))) + ((((-33737495)*x*t^4 + ((-37240529)*x*t^5 + 43277695*x*t^6)) + ((9102013*x*t^7 + (-1282841)*x*t^8) + (307137*x*t^9 + (-33197460)*x^2))) + ((((-73603299)*x^2*t + 47625213*x^2*t^2) + (61287065*x^2*t^3 + (-178811525)*x^2*t^4)) + (((-11197651)*x^2*t^5 + (-89724656)*x^2*t^6) + (29437436*x^2*t^7 + 2172748*x^2*t^8))))) + (((((-1476082)*x^2*t^9 + ((-97437)*x^2*t^10 + 14995822*x^3)) + (((-73585113)*x^3*t + (-164068761)*x^3*t^2) + (150932818*x^3*t^3 + 96180131*x^3*t^4))) + ((((-151034733)*x^3*t^5 + 24966118*x^3*t^6) + ((-114682249)*x^3*t^7 + 10078363*x^3*t^8)) + (((-1142248)*x^3*t^9 + (-404574)*x^3*t^10) + ((-20131144)*x^4 + 89132966*x^4*t)))) + ((((-98723353)*x^4*t^2 + ((-178744129)*x^4*t^3 + 345150690*x^4*t^4)) + ((89794569*x^4*t^5 + (-74445718)*x^4*t^6) + (29027882*x^4*t^7 + (-77969271)*x^4*t^8))) + (((1854021*x^4*t^9 + (-533036)*x^4*t^10) + ((-2602199)*x^5 + 2386924*x^5*t)) + ((231202958*x^5*t^2 + 3025352*x^5*t^3) + ((-30995779)*x^5*t^4 + 505749970*x^5*t^5)))))) + (((((51538783*x^5*t^6 + ((-30616679)*x^5*t^7 + 16301019*x^5*t^8)) + (((-29223695)*x^5*t^9 + 287509*x^5*t^10) + (18234218*x^6 + 50264406*x^6*t))) + ((27325255*x^6*t^2 + (348730667*x^6*t^3 + 159160995*x^6*t^4)) + ((160138417*x^6*t^5 + 507726248*x^6*t^6) + ((-2448110)*x^6*t^7 + (-13509059)*x^6*t^8)))) + (((5136232*x^6*t^9 + ((-4901130)*x^6*t^10 + 6667026*x^7)) + ((74774944*x^7*t + 88122126*x^7*t^2) + (65303168*x^7*t^3 + 332996805*x^7*t^4))) + (((205261350*x^7*t^5 + 238462200*x^7*t^6) + (333571753*x^7*t^7 + (-20215885)*x^7*t^8)) + (((-6007137)*x^7*t^9 + 967404*x^7*t^10) + (13365890*x^8 + 27879506*x^8*t))))) + ((((90770536*x^8*t^2 + (94549714*x^8*t^3 + 68605664*x^8*t^4)) + ((182443888*x^8*t^5 + 137362784*x^8*t^6) + (157193498*x^8*t^7 + 142276784*x^8*t^8))) + ((((-10901903)*x^8*t^9 + (-1413305)*x^8*t^10) + (5234422*x^9 + 35523084*x^9*t)) + ((19561436*x^9*t^2 + 58067439*x^9*t^3) + (53545524*x^9*t^4 + 26381656*x^9*t^5)))) + (((56203802*x^9*t^6 + (45442757*x^9*t^7 + 53444190*x^9*t^8)) + ((35567805*x^9*t^9 + (-1884668)*x^9*t^10) + (5234422*x^10*t + 16922772*x^10*t^2))) + (((26496*x^10*t^3 + 18078735*x^10*t^4) + (8854528*x^10*t^5 + 5445008*x^10*t^6)) + ((6506707*x^10*t^7 + 6166044*x^10*t^8) + (7454128*x^10*t^9 + 3933533*x^10*t^10))))))) =
      (1 + (1*x + 1*x^2))^2 * (((((((-131244481) + 437081847*t) + ((-708786252)*t^2 + ((-566139319)*t^3 + 1391110288*t^4))) + (((-908501655)*t^5 + (335004171*t^6 + 460913207*t^7)) + ((-487719702)*t^8 + (71006340*t^9 + (-256325)*x)))) + ((((-384989438)*x*t + (1210528447*x*t^2 + (-1239756971)*x*t^3)) + ((-982933464)*x*t^4 + (2166517181*x*t^5 + (-1673857427)*x*t^6))) + ((689254189*x*t^7 + (626547744*x*t^8 + (-570670698)*x*t^9)) + (71006340*x*t^10 + (55344417*x^2 + 51324411*x^2*t))))) + (((((-587763547)*x^2*t^2 + 1502768535*x^2*t^3) + ((-1018566731)*x^2*t^4 + ((-775534151)*x^2*t^5 + 1591248035*x^2*t^6))) + (((-1565671245)*x^2*t^7 + (598692227*x^2*t^8 + 348449915*x^2*t^9)) + ((-246059078)*x^2*t^10 + (23636301*x^2*t^11 + (-43565232)*x^3)))) + (((115040256*x^3*t + (25407215*x^3*t^2 + (-581095445)*x^3*t^3)) + (1117642253*x^3*t^4 + ((-468391362)*x^3*t^5 + (-278556949)*x^3*t^6))) + ((783972564*x^3*t^7 + ((-937956306)*x^3*t^8 + 270128728*x^3*t^9)) + (85096824*x^3*t^10 + ((-27752711)*x^3*t^11 + 17727378*x^4)))))) + ((((((-117770432)*x^4*t + 173590262*x^4*t^2) + (4105195*x^4*t^3 + ((-371570949)*x^4*t^4 + 539559289*x^4*t^5))) + (((-115965976)*x^4*t^6 + (26004213*x^4*t^7 + 358188551*x^4*t^8)) + ((-379849290)*x^4*t^9 + (62785882*x^4*t^10 + 9776412*x^4*t^11)))) + (((2337376*x^5 + (65883526*x^5*t + (-120786784)*x^5*t^2)) + (148143551*x^5*t^3 + (16236035*x^5*t^4 + (-150269153)*x^5*t^5))) + ((153448702*x^5*t^6 + ((-9985160)*x^5*t^7 + 72372345*x^5*t^8)) + (136797382*x^5*t^9 + ((-90624683)*x^5*t^10 + 6289564*x^5*t^11))))) + (((((-5234422)*x^6 + (-14585396)*x^6*t) + (56261120*x^6*t^2 + ((-72272059)*x^6*t^3 + 58705128*x^6*t^4))) + ((17569982*x^6*t^5 + ((-31196178)*x^6*t^6 + 19391150*x^6*t^7)) + ((-2516715)*x^6*t^8 + (27906681*x^6*t^9 + 34344816*x^6*t^10)))) + ((((-9751734)*x^6*t^11 + ((-5234422)*x^7*t + (-11688350)*x^7*t^2)) + (16896276*x^7*t^3 + ((-18052239)*x^7*t^4 + 9224207*x^7*t^5))) + ((3409520*x^7*t^6 + ((-1061699)*x^7*t^7 + 340663*x^7*t^8)) + ((-1288084)*x^7*t^9 + (3520595*x^7*t^10 + 3933533*x^7*t^11))))))) + (1 + (1*x + 1*x^2))*(3 + (3*x*t + 1*x^2*t^2)) * ((((24337794 + (-194876175)*t) + (381126558*t^2 + (196202670*t^3 + (-544737021)*t^4))) + ((384840558*t^5 + (-195818440)*t^6) + ((-135456263)*t^7 + (163108082*t^8 + (-23636301)*t^9)))) + (((81442539*x + (-95801577)*x*t) + ((-152477601)*x*t^2 + (600457155*x*t^3 + (-364491736)*x*t^4))) + (((-46747371)*x*t^5 + 282484376*x*t^6) + ((-392232041)*x*t^7 + (123765829*x*t^8 + 4018973*x*t^9))))) + (3 + (3*x*t + 1*x^2*t^2))^2 * ((((7477923 + 18400437*t) + ((-53755857)*t^2 + (-5233671)*t^3)) + ((26746282*t^4 + (-24655406)*t^5) + (29436680*t^6 + (-5967139)*t^7))) + ((((-8366967)*x + 21524718*x*t) + ((-14213740)*x*t^2 + (-39195565)*x*t^3)) + ((42001069*x*t^4 + (-30529064)*x*t^5) + (9783000*x*t^6 + 5591134*x*t^7)))) := by
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma poly4 (x t : ℤ) :
    (1+x*t-x) * ((((((9070208 + (18057255*t + (-49209291)*t^2)) + (((-24634348)*t^3 + (-2384237)*t^4) + (24121365*t^5 + 12478971*t^6))) + ((840167*t^7 + (1604544*t^8 + 97437*t^9)) + (((-11636783)*x + 27466505*x*t) + (30291949*x*t^2 + (-134467028)*x*t^3)))) + ((((-33737495)*x*t^4 + ((-37240529)*x*t^5 + 43277695*x*t^6)) + ((9102013*x*t^7 + (-1282841)*x*t^8) + (307137*x*t^9 + (-33197460)*x^2))) + ((((-73603299)*x^2*t + 47625213*x^2*t^2) + (61287065*x^2*t^3 + (-178811525)*x^2*t^4)) + (((-11197651)*x^2*t^5 + (-89724656)*x^2*t^6) + (29437436*x^2*t^7 + 2172748*x^2*t^8))))) + (((((-1476082)*x^2*t^9 + ((-97437)*x^2*t^10 + 14995822*x^3)) + (((-73585113)*x^3*t + (-164068761)*x^3*t^2) + (150932818*x^3*t^3 + 96180131*x^3*t^4))) + ((((-151034733)*x^3*t^5 + 24966118*x^3*t^6) + ((-114682249)*x^3*t^7 + 10078363*x^3*t^8)) + (((-1142248)*x^3*t^9 + (-404574)*x^3*t^10) + ((-20131144)*x^4 + 89132966*x^4*t)))) + ((((-98723353)*x^4*t^2 + ((-178744129)*x^4*t^3 + 345150690*x^4*t^4)) + ((89794569*x^4*t^5 + (-74445718)*x^4*t^6) + (29027882*x^4*t^7 + (-77969271)*x^4*t^8))) + (((1854021*x^4*t^9 + (-533036)*x^4*t^10) + ((-2602199)*x^5 + 2386924*x^5*t)) + ((231202958*x^5*t^2 + 3025352*x^5*t^3) + ((-30995779)*x^5*t^4 + 505749970*x^5*t^5)))))) + (((((51538783*x^5*t^6 + ((-30616679)*x^5*t^7 + 16301019*x^5*t^8)) + (((-29223695)*x^5*t^9 + 287509*x^5*t^10) + (18234218*x^6 + 50264406*x^6*t))) + ((27325255*x^6*t^2 + (348730667*x^6*t^3 + 159160995*x^6*t^4)) + ((160138417*x^6*t^5 + 507726248*x^6*t^6) + ((-2448110)*x^6*t^7 + (-13509059)*x^6*t^8)))) + (((5136232*x^6*t^9 + ((-4901130)*x^6*t^10 + 6667026*x^7)) + ((74774944*x^7*t + 88122126*x^7*t^2) + (65303168*x^7*t^3 + 332996805*x^7*t^4))) + (((205261350*x^7*t^5 + 238462200*x^7*t^6) + (333571753*x^7*t^7 + (-20215885)*x^7*t^8)) + (((-6007137)*x^7*t^9 + 967404*x^7*t^10) + (13365890*x^8 + 27879506*x^8*t))))) + ((((90770536*x^8*t^2 + (94549714*x^8*t^3 + 68605664*x^8*t^4)) + ((182443888*x^8*t^5 + 137362784*x^8*t^6) + (157193498*x^8*t^7 + 142276784*x^8*t^8))) + ((((-10901903)*x^8*t^9 + (-1413305)*x^8*t^10) + (5234422*x^9 + 35523084*x^9*t)) + ((19561436*x^9*t^2 + 58067439*x^9*t^3) + (53545524*x^9*t^4 + 26381656*x^9*t^5)))) + (((56203802*x^9*t^6 + (45442757*x^9*t^7 + 53444190*x^9*t^8)) + ((35567805*x^9*t^9 + (-1884668)*x^9*t^10) + (5234422*x^10*t + 16922772*x^10*t^2))) + (((26496*x^10*t^3 + 18078735*x^10*t^4) + (8854528*x^10*t^5 + 5445008*x^10*t^6)) + ((6506707*x^10*t^7 + 6166044*x^10*t^8) + (7454128*x^10*t^9 + 3933533*x^10*t^10))))))) =
      (1 + 1*x^2)^2 * (((((((-35765520) + 55735371*t) + (325992321*t^2 + ((-614515886)*t^3 + (-70651407)*t^4))) + ((302877841*t^5 + ((-860669553)*t^6 + 196510161*t^7)) + (174933832*t^8 + ((-14505169)*t^9 + 16268925*x)))) + ((((-108400606)*x*t + (108221497*x*t^2 + 620348073*x*t^3)) + ((-1085277412)*x*t^4 + (241518985*x*t^5 + 242383957*x*t^6))) + (((-1340073067)*x*t^7 + (265639872*x*t^8 + 194790564*x*t^9)) + ((-14505169)*x*t^10 + ((-8264577)*x^2 + 50569387*x^2*t))))) + (((((-257684227)*x^2*t^2 + 226732408*x^2*t^3) + (659160022*x^2*t^4 + ((-888910830)*x^2*t^5 + 680482153*x^2*t^6))) + ((7342718*x^2*t^7 + ((-1058061768)*x^2*t^8 + 176873787*x^2*t^9)) + (106521376*x^2*t^10 + ((-7301303)*x^2*t^11 + 4695744*x^3)))) + ((((-14977446)*x^3*t + (162655415*x^3*t^2 + (-313989938)*x^3*t^3)) + (309430612*x^3*t^4 + (406869685*x^3*t^5 + (-301466883)*x^3*t^6))) + ((789336928*x^3*t^7 + ((-144854755)*x^3*t^8 + (-406009664)*x^3*t^9)) + (44313083*x^3*t^10 + (9726079*x^3*t^11 + 17167708*x^4)))))) + (((((9880068*x^4*t + 11654514*x^4*t^2) + (194327686*x^4*t^3 + ((-244289273)*x^4*t^4 + 238142551*x^4*t^5))) + ((152916210*x^4*t^6 + (27548441*x^4*t^7 + 499735200*x^4*t^8)) + ((-75771677)*x^4*t^9 + ((-91159858)*x^4*t^10 + 4736740*x^4*t^11)))) + ((((-8131468)*x^5 + (31478312*x^5*t + (-19952894)*x^5*t^2)) + (20495709*x^5*t^3 + (115594052*x^5*t^4 + (-105904982)*x^5*t^5))) + ((94465866*x^5*t^6 + (27735441*x^5*t^7 + 67679578*x^5*t^8)) + (191322660*x^5*t^9 + ((-18414456)*x^5*t^10 + (-9280371)*x^5*t^11))))) + (((((-5234422)*x^6 + (-25054240)*x^6*t) + (32884420*x^6*t^2 + ((-38479507)*x^6*t^3 + 22600650*x^6*t^4))) + ((36018396*x^6*t^5 + ((-24377138)*x^6*t^6 + 17267752*x^6*t^7)) + ((-1835389)*x^6*t^8 + (25330513*x^6*t^9 + 41386006*x^6*t^10)))) + ((((-1884668)*x^6*t^11 + ((-5234422)*x^7*t + (-11688350)*x^7*t^2)) + (16896276*x^7*t^3 + ((-18052239)*x^7*t^4 + 9224207*x^7*t^5))) + ((3409520*x^7*t^6 + ((-1061699)*x^7*t^7 + 340663*x^7*t^8)) + ((-1288084)*x^7*t^9 + (3520595*x^7*t^10 + 3933533*x^7*t^11))))))) + (1 + 1*x^2)*(2 + (2*x*t + 1*x^2*t^2)) * ((((29117470 + (-94917598)*t) + ((-201171172)*t^2 + (442531827*t^3 + (-70942173)*t^4))) + (((-105837692)*t^5 + 463207662*t^6) + ((-102154975)*t^7 + ((-86664644)*t^8 + 7301303*t^9)))) + (((5479844*x + 70182222*x*t) + ((-192084561)*x*t^2 + ((-177017058)*x*t^3 + 417106224*x*t^4))) + (((-381102747)*x*t^5 + 104593748*x*t^6) + (272228694*x*t^7 + ((-40328526)*x*t^8 + (-9823516)*x*t^9))))) + (2 + (2*x*t + 1*x^2*t^2))^2 * (((((-3349803) + 38039270*t) + (6785183*t^2 + (-73795529)*t^3)) + ((52537879*t^4 + (-16770273)*t^5) + ((-13316700)*t^6 + 2159989*t^7))) + ((((-11983901)*x + (-11230224)*x*t) + (64756789*x*t^2 + (-19323762)*x*t^3)) + (((-24905516)*x*t^4 + 44630423*x*t^5) + ((-12703449)*x*t^6 + (-881307)*x*t^7)))) := by
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma poly5 (x t : ℤ) :
    (1+x*t-x) * ((((((9070208 + (18057255*t + (-49209291)*t^2)) + (((-24634348)*t^3 + (-2384237)*t^4) + (24121365*t^5 + 12478971*t^6))) + ((840167*t^7 + (1604544*t^8 + 97437*t^9)) + (((-11636783)*x + 27466505*x*t) + (30291949*x*t^2 + (-134467028)*x*t^3)))) + ((((-33737495)*x*t^4 + ((-37240529)*x*t^5 + 43277695*x*t^6)) + ((9102013*x*t^7 + (-1282841)*x*t^8) + (307137*x*t^9 + (-33197460)*x^2))) + ((((-73603299)*x^2*t + 47625213*x^2*t^2) + (61287065*x^2*t^3 + (-178811525)*x^2*t^4)) + (((-11197651)*x^2*t^5 + (-89724656)*x^2*t^6) + (29437436*x^2*t^7 + 2172748*x^2*t^8))))) + (((((-1476082)*x^2*t^9 + ((-97437)*x^2*t^10 + 14995822*x^3)) + (((-73585113)*x^3*t + (-164068761)*x^3*t^2) + (150932818*x^3*t^3 + 96180131*x^3*t^4))) + ((((-151034733)*x^3*t^5 + 24966118*x^3*t^6) + ((-114682249)*x^3*t^7 + 10078363*x^3*t^8)) + (((-1142248)*x^3*t^9 + (-404574)*x^3*t^10) + ((-20131144)*x^4 + 89132966*x^4*t)))) + ((((-98723353)*x^4*t^2 + ((-178744129)*x^4*t^3 + 345150690*x^4*t^4)) + ((89794569*x^4*t^5 + (-74445718)*x^4*t^6) + (29027882*x^4*t^7 + (-77969271)*x^4*t^8))) + (((1854021*x^4*t^9 + (-533036)*x^4*t^10) + ((-2602199)*x^5 + 2386924*x^5*t)) + ((231202958*x^5*t^2 + 3025352*x^5*t^3) + ((-30995779)*x^5*t^4 + 505749970*x^5*t^5)))))) + (((((51538783*x^5*t^6 + ((-30616679)*x^5*t^7 + 16301019*x^5*t^8)) + (((-29223695)*x^5*t^9 + 287509*x^5*t^10) + (18234218*x^6 + 50264406*x^6*t))) + ((27325255*x^6*t^2 + (348730667*x^6*t^3 + 159160995*x^6*t^4)) + ((160138417*x^6*t^5 + 507726248*x^6*t^6) + ((-2448110)*x^6*t^7 + (-13509059)*x^6*t^8)))) + (((5136232*x^6*t^9 + ((-4901130)*x^6*t^10 + 6667026*x^7)) + ((74774944*x^7*t + 88122126*x^7*t^2) + (65303168*x^7*t^3 + 332996805*x^7*t^4))) + (((205261350*x^7*t^5 + 238462200*x^7*t^6) + (333571753*x^7*t^7 + (-20215885)*x^7*t^8)) + (((-6007137)*x^7*t^9 + 967404*x^7*t^10) + (13365890*x^8 + 27879506*x^8*t))))) + ((((90770536*x^8*t^2 + (94549714*x^8*t^3 + 68605664*x^8*t^4)) + ((182443888*x^8*t^5 + 137362784*x^8*t^6) + (157193498*x^8*t^7 + 142276784*x^8*t^8))) + ((((-10901903)*x^8*t^9 + (-1413305)*x^8*t^10) + (5234422*x^9 + 35523084*x^9*t)) + ((19561436*x^9*t^2 + 58067439*x^9*t^3) + (53545524*x^9*t^4 + 26381656*x^9*t^5)))) + (((56203802*x^9*t^6 + (45442757*x^9*t^7 + 53444190*x^9*t^8)) + ((35567805*x^9*t^9 + (-1884668)*x^9*t^10) + (5234422*x^10*t + 16922772*x^10*t^2))) + (((26496*x^10*t^3 + 18078735*x^10*t^4) + (8854528*x^10*t^5 + 5445008*x^10*t^6)) + ((6506707*x^10*t^7 + 6166044*x^10*t^8) + (7454128*x^10*t^9 + 3933533*x^10*t^10))))))) =
      ((1 + 1*x) + (1*x^2 + (1*x^3 + 1*x^4))) * (((((((-55552957) + 134353635*t) + ((-135290916)*t^2 + ((-197780413)*t^3 + 218229448*t^4))) + (((-178296850)*t^5 + (9847901*t^6 + 14279397*t^7)) + (1604544*t^8 + (97437*t^9 + (-8541894)*x)))) + ((((-171972287)*x*t + 468821666*x*t^2) + ((-269035863)*x*t^3 + ((-457639079)*x*t^4 + 593351729*x*t^5))) + (((-479949402)*x*t^6 + (17637635*x*t^7 + 23226698*x*t^8)) + (1716807*x*t^9 + (97437*x*t^10 + 32403609*x^2))))) + (((((-2703895)*x^2*t + (-324240406)*x^2*t^2) + (751756213*x^2*t^3 + ((-233741562)*x^2*t^4 + (-462371566)*x^2*t^5))) + ((842268181*x^2*t^6 + ((-630266039)*x^2*t^7 + 15340930*x^2*t^8)) + (21998156*x^2*t^9 + (112263*x^2*t^10 + (-18266056)*x^3)))) + (((82973168*x^3*t + (33637923*x^3*t^2 + (-373470916)*x^3*t^3)) + (702024334*x^3*t^4 + ((-86677210)*x^3*t^5 + (-193951217)*x^3*t^6))) + ((741190936*x^3*t^7 + ((-479128406)*x^3*t^8 + 8939822*x^3*t^9)) + (11446311*x^3*t^10 + ((-97437)*x^3*t^11 + 14830332*x^4)))))) + ((((((-61237880)*x^4*t + 120752948*x^4*t^2) + (63080411*x^4*t^3 + ((-278577547)*x^4*t^4 + 397635911*x^4*t^5))) + ((2877028*x^4*t^6 + (36471902*x^4*t^7 + 427703518*x^4*t^8)) + ((-213857143)*x^4*t^9 + (2985420*x^4*t^10 + 2380709*x^4*t^11)))) + ((((-2897046)*x^5 + (46063708*x^5*t + (-76214014)*x^5*t^2)) + (92767768*x^5*t^3 + (56888924*x^5*t^4 + (-123474964)*x^5*t^5))) + ((125662044*x^5*t^6 + (8344291*x^5*t^7 + 70196293*x^5*t^8)) + (163415979*x^5*t^9 + ((-52759272)*x^5*t^10 + 471363*x^5*t^11))))) + (((((-5234422)*x^6 + (-19819818)*x^6*t) + (44572770*x^6*t^2 + ((-55375783)*x^6*t^3 + 40652889*x^6*t^4))) + ((26794189*x^6*t^5 + ((-27786658)*x^6*t^6 + 18329451*x^6*t^7)) + ((-2176052)*x^6*t^8 + (26618597*x^6*t^9 + 37865411*x^6*t^10)))) + ((((-5818201)*x^6*t^11 + ((-5234422)*x^7*t + (-11688350)*x^7*t^2)) + (16896276*x^7*t^3 + ((-18052239)*x^7*t^4 + 9224207*x^7*t^5))) + ((3409520*x^7*t^6 + ((-1061699)*x^7*t^7 + 340663*x^7*t^8)) + ((-1288084)*x^7*t^9 + (3520595*x^7*t^10 + 3933533*x^7*t^11))))))) + ((5 + 10*x*t) + (10*x^2*t^2 + (5*x^3*t^3 + 1*x^4*t^4))) * (((((12924633 + (-23259276)*t) + (17216325*t^2 + 34629213*t^3)) + (((-44122737)*t^4 + 40483643*t^5) + (526214*t^6 + (-2687846)*t^7))) + (((8677572*x + (-14629644)*x*t) + ((-675899)*x*t^2 + 27122211*x*t^3)) + (((-32574021)*x*t^4 + (-7514728)*x*t^5) + (24037032*x*t^6 + (-3287671)*x*t^7)))) + ((((2026113*x^2 + (-31831952)*x^2*t) + (10511907*x^2*t^2 + 36091571*x^2*t^3)) + (((-49955045)*x^2*t^4 + 3814030*x^2*t^5) + ((-5206982)*x^2*t^6 + 3351075*x^2*t^7))) + (((19630116*x^3 + (-19218205)*x^3*t) + ((-19336348)*x^3*t^2 + 40471230*x^3*t^3)) + (((-26090952)*x^3*t^4 + (-8481599)*x^3*t^5) + (7946301*x^3*t^6 + (-5771097)*x^3*t^7))))) := by
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma poly6 (x t : ℤ) :
    (1+x*t-x) * ((((((9070208 + (18057255*t + (-49209291)*t^2)) + (((-24634348)*t^3 + (-2384237)*t^4) + (24121365*t^5 + 12478971*t^6))) + ((840167*t^7 + (1604544*t^8 + 97437*t^9)) + (((-11636783)*x + 27466505*x*t) + (30291949*x*t^2 + (-134467028)*x*t^3)))) + ((((-33737495)*x*t^4 + ((-37240529)*x*t^5 + 43277695*x*t^6)) + ((9102013*x*t^7 + (-1282841)*x*t^8) + (307137*x*t^9 + (-33197460)*x^2))) + ((((-73603299)*x^2*t + 47625213*x^2*t^2) + (61287065*x^2*t^3 + (-178811525)*x^2*t^4)) + (((-11197651)*x^2*t^5 + (-89724656)*x^2*t^6) + (29437436*x^2*t^7 + 2172748*x^2*t^8))))) + (((((-1476082)*x^2*t^9 + ((-97437)*x^2*t^10 + 14995822*x^3)) + (((-73585113)*x^3*t + (-164068761)*x^3*t^2) + (150932818*x^3*t^3 + 96180131*x^3*t^4))) + ((((-151034733)*x^3*t^5 + 24966118*x^3*t^6) + ((-114682249)*x^3*t^7 + 10078363*x^3*t^8)) + (((-1142248)*x^3*t^9 + (-404574)*x^3*t^10) + ((-20131144)*x^4 + 89132966*x^4*t)))) + ((((-98723353)*x^4*t^2 + ((-178744129)*x^4*t^3 + 345150690*x^4*t^4)) + ((89794569*x^4*t^5 + (-74445718)*x^4*t^6) + (29027882*x^4*t^7 + (-77969271)*x^4*t^8))) + (((1854021*x^4*t^9 + (-533036)*x^4*t^10) + ((-2602199)*x^5 + 2386924*x^5*t)) + ((231202958*x^5*t^2 + 3025352*x^5*t^3) + ((-30995779)*x^5*t^4 + 505749970*x^5*t^5)))))) + (((((51538783*x^5*t^6 + ((-30616679)*x^5*t^7 + 16301019*x^5*t^8)) + (((-29223695)*x^5*t^9 + 287509*x^5*t^10) + (18234218*x^6 + 50264406*x^6*t))) + ((27325255*x^6*t^2 + (348730667*x^6*t^3 + 159160995*x^6*t^4)) + ((160138417*x^6*t^5 + 507726248*x^6*t^6) + ((-2448110)*x^6*t^7 + (-13509059)*x^6*t^8)))) + (((5136232*x^6*t^9 + ((-4901130)*x^6*t^10 + 6667026*x^7)) + ((74774944*x^7*t + 88122126*x^7*t^2) + (65303168*x^7*t^3 + 332996805*x^7*t^4))) + (((205261350*x^7*t^5 + 238462200*x^7*t^6) + (333571753*x^7*t^7 + (-20215885)*x^7*t^8)) + (((-6007137)*x^7*t^9 + 967404*x^7*t^10) + (13365890*x^8 + 27879506*x^8*t))))) + ((((90770536*x^8*t^2 + (94549714*x^8*t^3 + 68605664*x^8*t^4)) + ((182443888*x^8*t^5 + 137362784*x^8*t^6) + (157193498*x^8*t^7 + 142276784*x^8*t^8))) + ((((-10901903)*x^8*t^9 + (-1413305)*x^8*t^10) + (5234422*x^9 + 35523084*x^9*t)) + ((19561436*x^9*t^2 + 58067439*x^9*t^3) + (53545524*x^9*t^4 + 26381656*x^9*t^5)))) + (((56203802*x^9*t^6 + (45442757*x^9*t^7 + 53444190*x^9*t^8)) + ((35567805*x^9*t^9 + (-1884668)*x^9*t^10) + (5234422*x^10*t + 16922772*x^10*t^2))) + (((26496*x^10*t^3 + 18078735*x^10*t^4) + (8854528*x^10*t^5 + 5445008*x^10*t^6)) + ((6506707*x^10*t^7 + 6166044*x^10*t^8) + (7454128*x^10*t^9 + 3933533*x^10*t^10))))))) =
      (1 + ((-1)*x + 1*x^2))^2 * ((((((17665939 + 5205195*t) + (280456174*t^2 + (160787357*t^3 + (-25685696)*t^4))) + ((703265181*t^5 + (219497749*t^6 + (-387080925)*t^7)) + ((-153182374)*t^8 + ((-5951694)*t^9 + 77231575*x)))) + (((57242302*x*t + (113911209*x*t^2 + 625253875*x*t^3)) + (278433774*x*t^4 + (332545223*x*t^5 + 1393147983*x*t^6))) + ((291777409*x*t^7 + ((-488479932)*x*t^8 + (-169024786)*x*t^9)) + ((-5951694)*x*t^10 + (41601521*x^2 + 159203251*x^2*t))))) + ((((76553337*x^2*t^2 + 193621411*x^2*t^3) + (825949837*x^2*t^4 + (354531005*x^2*t^5 + 735967807*x^2*t^6))) + ((1711111823*x^2*t^7 + (287266215*x^2*t^8 + (-499993429)*x^2*t^9)) + ((-170629330)*x^2*t^10 + ((-6049131)*x^2*t^11 + 4167912*x^3)))) + (((54343568*x^3*t + (203562951*x^3*t^2 + 42297271*x^3*t^3)) + (230887761*x^3*t^4 + (628252426*x^3*t^5 + 235599339*x^3*t^6))) + ((963237336*x^3*t^7 + (1053642938*x^3*t^8 + 68364072*x^3*t^9)) + ((-113998584)*x^3*t^10 + ((-16344423)*x^3*t^11 + (-14798494)*x^4)))))) + ((((((-12794872)*x^4*t + 47025286*x^4*t^2) + (153673135*x^4*t^3 + (18596303*x^4*t^4 + 152836189*x^4*t^5))) + ((275535568*x^4*t^6 + (132699181*x^4*t^7 + 630269515*x^4*t^8)) + (380289014*x^4*t^9 + (3210438*x^4*t^10 + (-11610940)*x^4*t^11)))) + ((((-18600312)*x^5 + ((-34333434)*x^5*t + 10750896*x^5*t^2)) + ((-5774477)*x^5*t^3 + (106638635*x^5*t^4 + (-6195569)*x^5*t^5))) + ((55940150*x^5*t^6 + (59085848*x^5*t^7 + 65030789*x^5*t^8)) + (238119434*x^5*t^9 + (74919341*x^5*t^10 + (-1249108)*x^5*t^11))))) + (((((-5234422)*x^6 + (-35523084)*x^6*t) + (9507720*x^6*t^2 + ((-4686955)*x^6*t^3 + (-13503828)*x^6*t^4))) + ((54466810*x^6*t^5 + ((-17558098)*x^6*t^6 + 15144354*x^6*t^7)) + ((-1154063)*x^6*t^8 + (22754345*x^6*t^9 + 48427196*x^6*t^10)))) + (((5982398*x^6*t^11 + ((-5234422)*x^7*t + (-11688350)*x^7*t^2)) + (16896276*x^7*t^3 + ((-18052239)*x^7*t^4 + 9224207*x^7*t^5))) + ((3409520*x^7*t^6 + ((-1061699)*x^7*t^7 + 340663*x^7*t^8)) + ((-1288084)*x^7*t^9 + (3520595*x^7*t^10 + 3933533*x^7*t^11))))))) + (1 + ((-1)*x + 1*x^2))*(1 + (1*x*t + 1*x^2*t^2)) * (((((-30831300) + (-54866569)*t) + ((-430290374)*t^2 + ((-71780564)*t^3 + 18818163*t^4))) + (((-798340380)*t^5 + (-247197758)*t^6) + (387107455*t^7 + (154786918*t^8 + 6049131*t^9)))) + ((((-69134435)*x + 31264009*x*t) + (80769543*x*t^2 + ((-307143583)*x*t^3 + 129970642*x*t^4))) + ((311274021*x*t^5 + (-581227634)*x*t^6) + ((-495482533)*x*t^7 + ((-53879845)*x*t^8 + 10197855*x*t^9))))) + (1 + (1*x*t + 1*x^2*t^2))^2 * ((((22235569 + 67718629*t) + (100624909*t^2 + (-113641141)*t^3)) + ((4483296*t^4 + 119196564*t^5) + (40178980*t^6 + 813637*t^7))) + ((((-24303553)*x + (-128122870)*x*t) + ((-47070972)*x*t^2 + 1682443*x*t^3)) + (((-197882405)*x*t^4 + (-127160148)*x*t^5) + ((-5255268)*x*t^6 + 4231344*x*t^7)))) := by
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma poly7 (x t : ℤ) :
    (1+x*t-x) * ((((((9070208 + (18057255*t + (-49209291)*t^2)) + (((-24634348)*t^3 + (-2384237)*t^4) + (24121365*t^5 + 12478971*t^6))) + ((840167*t^7 + (1604544*t^8 + 97437*t^9)) + (((-11636783)*x + 27466505*x*t) + (30291949*x*t^2 + (-134467028)*x*t^3)))) + ((((-33737495)*x*t^4 + ((-37240529)*x*t^5 + 43277695*x*t^6)) + ((9102013*x*t^7 + (-1282841)*x*t^8) + (307137*x*t^9 + (-33197460)*x^2))) + ((((-73603299)*x^2*t + 47625213*x^2*t^2) + (61287065*x^2*t^3 + (-178811525)*x^2*t^4)) + (((-11197651)*x^2*t^5 + (-89724656)*x^2*t^6) + (29437436*x^2*t^7 + 2172748*x^2*t^8))))) + (((((-1476082)*x^2*t^9 + ((-97437)*x^2*t^10 + 14995822*x^3)) + (((-73585113)*x^3*t + (-164068761)*x^3*t^2) + (150932818*x^3*t^3 + 96180131*x^3*t^4))) + ((((-151034733)*x^3*t^5 + 24966118*x^3*t^6) + ((-114682249)*x^3*t^7 + 10078363*x^3*t^8)) + (((-1142248)*x^3*t^9 + (-404574)*x^3*t^10) + ((-20131144)*x^4 + 89132966*x^4*t)))) + ((((-98723353)*x^4*t^2 + ((-178744129)*x^4*t^3 + 345150690*x^4*t^4)) + ((89794569*x^4*t^5 + (-74445718)*x^4*t^6) + (29027882*x^4*t^7 + (-77969271)*x^4*t^8))) + (((1854021*x^4*t^9 + (-533036)*x^4*t^10) + ((-2602199)*x^5 + 2386924*x^5*t)) + ((231202958*x^5*t^2 + 3025352*x^5*t^3) + ((-30995779)*x^5*t^4 + 505749970*x^5*t^5)))))) + (((((51538783*x^5*t^6 + ((-30616679)*x^5*t^7 + 16301019*x^5*t^8)) + (((-29223695)*x^5*t^9 + 287509*x^5*t^10) + (18234218*x^6 + 50264406*x^6*t))) + ((27325255*x^6*t^2 + (348730667*x^6*t^3 + 159160995*x^6*t^4)) + ((160138417*x^6*t^5 + 507726248*x^6*t^6) + ((-2448110)*x^6*t^7 + (-13509059)*x^6*t^8)))) + (((5136232*x^6*t^9 + ((-4901130)*x^6*t^10 + 6667026*x^7)) + ((74774944*x^7*t + 88122126*x^7*t^2) + (65303168*x^7*t^3 + 332996805*x^7*t^4))) + (((205261350*x^7*t^5 + 238462200*x^7*t^6) + (333571753*x^7*t^7 + (-20215885)*x^7*t^8)) + (((-6007137)*x^7*t^9 + 967404*x^7*t^10) + (13365890*x^8 + 27879506*x^8*t))))) + ((((90770536*x^8*t^2 + (94549714*x^8*t^3 + 68605664*x^8*t^4)) + ((182443888*x^8*t^5 + 137362784*x^8*t^6) + (157193498*x^8*t^7 + 142276784*x^8*t^8))) + ((((-10901903)*x^8*t^9 + (-1413305)*x^8*t^10) + (5234422*x^9 + 35523084*x^9*t)) + ((19561436*x^9*t^2 + 58067439*x^9*t^3) + (53545524*x^9*t^4 + 26381656*x^9*t^5)))) + (((56203802*x^9*t^6 + (45442757*x^9*t^7 + 53444190*x^9*t^8)) + ((35567805*x^9*t^9 + (-1884668)*x^9*t^10) + (5234422*x^10*t + 16922772*x^10*t^2))) + (((26496*x^10*t^3 + 18078735*x^10*t^4) + (8854528*x^10*t^5 + 5445008*x^10*t^6)) + ((6506707*x^10*t^7 + 6166044*x^10*t^8) + (7454128*x^10*t^9 + 3933533*x^10*t^10))))))) =
      ((1 + (1*x + 1*x^2)) + ((1*x^3 + 1*x^4) + (1*x^5 + 1*x^6))) * ((((((32403609 + 12452943*t) + ((-66718293)*t^2 + (-67384643)*t^3)) + ((2980752*t^4 + 18377550*t^5) + (12478971*t^6 + 840167*t^7))) + (((1604544*t^8 + 97437*t^9) + ((-18266056)*x + 82973168*x*t)) + ((50175283*x*t^2 + (-139267681)*x*t^3) + ((-212215788)*x*t^4 + (-35452056)*x*t^5)))) + ((((25209673*x*t^6 + 19900650*x*t^7) + ((-3651762)*x*t^8 + 1716807*x*t^9)) + ((97437*x*t^10 + 14830332*x^2) + ((-61237880)*x^2*t + 120752948*x^2*t^2))) + (((79617771*x^2*t^3 + (-149686134)*x^2*t^4) + ((-289864301)*x^2*t^5 + (-89376605)*x^2*t^6)) + ((14153226*x^2*t^7 + 14604820*x^2*t^8) + ((-4880304)*x^2*t^9 + (112263*x^2*t^10 + (-2897046)*x^3)))))) + (((((46063708*x^3*t + (-76214014)*x^3*t^2) + (92767768*x^3*t^3 + 66811340*x^3*t^4)) + (((-88264845)*x^3*t^5 + (-215062356)*x^3*t^6) + ((-89030149)*x^3*t^7 + (-3933626)*x^3*t^8))) + (((5572642*x^3*t^9 + (-1992919)*x^3*t^10) + ((-97437)*x^3*t^11 + (-5234422)*x^4)) + (((-19819818)*x^4*t + 44572770*x^4*t^2) + ((-55375783)*x^4*t^3 + (40652889*x^4*t^4 + 30101661*x^4*t^5))))) + (((((-26079649)*x^4*t^6 + (-82936655)*x^4*t^7) + ((-42375602)*x^4*t^8 + (-6663395)*x^4*t^9)) + ((512509*x^4*t^10 + (-307137)*x^4*t^11) + ((-5234422)*x^5*t + (-11688350)*x^5*t^2))) + (((16896276*x^5*t^3 + (-18052239)*x^5*t^4) + (9224207*x^5*t^5 + 3882016*x^5*t^6)) + (((-1892451)*x^5*t^7 + (-13205532)*x^5*t^8) + ((-7795211)*x^5*t^9 + ((-1798539)*x^5*t^10 + (-128462)*x^5*t^11))))))) + ((7 + (21*x*t + 35*x^2*t^2)) + ((35*x^3*t^3 + 21*x^4*t^4) + (7*x^5*t^5 + 1*x^6*t^6))) * ((((((-3333343) + 800616*t) + (2501286*t^2 + 6107185*t^3)) + (((-766427)*t^4 + 820545*t^5) + ((-4977792)*x + ((-992350)*x*t + 13898367*x*t^2)))) + ((((-702379)*x*t^3 + 3570935*x*t^4) + ((-4368094)*x*t^5 + (-7218366)*x^2)) + (((-6051598)*x^2*t + 11156598*x^2*t^2) + (4741904*x^2*t^3 + (940723*x^2*t^4 + 1500440*x^2*t^5))))) + ((((3160349*x^3 + 5450639*x^3*t) + ((-1712417)*x^3*t^2 + 12664064*x^3*t^3)) + ((2049166*x^3*t^4 + (-880269)*x^3*t^5) + ((-7994769)*x^4 + (7273493*x^4*t + 8195856*x^4*t^2)))) + (((2555181*x^4*t^3 + 14238071*x^4*t^4) + ((-1449069)*x^4*t^5 + (-472496)*x^5)) + ((830752*x^5*t + 13546195*x^5*t^2) + (6507127*x^5*t^3 + (5319134*x^5*t^4 + 4061995*x^5*t^5)))))) := by
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma poly8 (x t : ℤ) :
    (1+x*t-x) * ((((((9070208 + (18057255*t + (-49209291)*t^2)) + (((-24634348)*t^3 + (-2384237)*t^4) + (24121365*t^5 + 12478971*t^6))) + ((840167*t^7 + (1604544*t^8 + 97437*t^9)) + (((-11636783)*x + 27466505*x*t) + (30291949*x*t^2 + (-134467028)*x*t^3)))) + ((((-33737495)*x*t^4 + ((-37240529)*x*t^5 + 43277695*x*t^6)) + ((9102013*x*t^7 + (-1282841)*x*t^8) + (307137*x*t^9 + (-33197460)*x^2))) + ((((-73603299)*x^2*t + 47625213*x^2*t^2) + (61287065*x^2*t^3 + (-178811525)*x^2*t^4)) + (((-11197651)*x^2*t^5 + (-89724656)*x^2*t^6) + (29437436*x^2*t^7 + 2172748*x^2*t^8))))) + (((((-1476082)*x^2*t^9 + ((-97437)*x^2*t^10 + 14995822*x^3)) + (((-73585113)*x^3*t + (-164068761)*x^3*t^2) + (150932818*x^3*t^3 + 96180131*x^3*t^4))) + ((((-151034733)*x^3*t^5 + 24966118*x^3*t^6) + ((-114682249)*x^3*t^7 + 10078363*x^3*t^8)) + (((-1142248)*x^3*t^9 + (-404574)*x^3*t^10) + ((-20131144)*x^4 + 89132966*x^4*t)))) + ((((-98723353)*x^4*t^2 + ((-178744129)*x^4*t^3 + 345150690*x^4*t^4)) + ((89794569*x^4*t^5 + (-74445718)*x^4*t^6) + (29027882*x^4*t^7 + (-77969271)*x^4*t^8))) + (((1854021*x^4*t^9 + (-533036)*x^4*t^10) + ((-2602199)*x^5 + 2386924*x^5*t)) + ((231202958*x^5*t^2 + 3025352*x^5*t^3) + ((-30995779)*x^5*t^4 + 505749970*x^5*t^5)))))) + (((((51538783*x^5*t^6 + ((-30616679)*x^5*t^7 + 16301019*x^5*t^8)) + (((-29223695)*x^5*t^9 + 287509*x^5*t^10) + (18234218*x^6 + 50264406*x^6*t))) + ((27325255*x^6*t^2 + (348730667*x^6*t^3 + 159160995*x^6*t^4)) + ((160138417*x^6*t^5 + 507726248*x^6*t^6) + ((-2448110)*x^6*t^7 + (-13509059)*x^6*t^8)))) + (((5136232*x^6*t^9 + ((-4901130)*x^6*t^10 + 6667026*x^7)) + ((74774944*x^7*t + 88122126*x^7*t^2) + (65303168*x^7*t^3 + 332996805*x^7*t^4))) + (((205261350*x^7*t^5 + 238462200*x^7*t^6) + (333571753*x^7*t^7 + (-20215885)*x^7*t^8)) + (((-6007137)*x^7*t^9 + 967404*x^7*t^10) + (13365890*x^8 + 27879506*x^8*t))))) + ((((90770536*x^8*t^2 + (94549714*x^8*t^3 + 68605664*x^8*t^4)) + ((182443888*x^8*t^5 + 137362784*x^8*t^6) + (157193498*x^8*t^7 + 142276784*x^8*t^8))) + ((((-10901903)*x^8*t^9 + (-1413305)*x^8*t^10) + (5234422*x^9 + 35523084*x^9*t)) + ((19561436*x^9*t^2 + 58067439*x^9*t^3) + (53545524*x^9*t^4 + 26381656*x^9*t^5)))) + (((56203802*x^9*t^6 + (45442757*x^9*t^7 + 53444190*x^9*t^8)) + ((35567805*x^9*t^9 + (-1884668)*x^9*t^10) + (5234422*x^10*t + 16922772*x^10*t^2))) + (((26496*x^10*t^3 + 18078735*x^10*t^4) + (8854528*x^10*t^5 + 5445008*x^10*t^6)) + ((6506707*x^10*t^7 + 6166044*x^10*t^8) + (7454128*x^10*t^9 + 3933533*x^10*t^10))))))) =
      (1 + 1*x^4) * (((((((-41825830) + 98421365*t) + (29022329*t^2 + ((-70791498)*t^3 + 172223437*t^4))) + ((16105293*t^5 + (5286851*t^6 + 3584123*t^7)) + (1604544*t^8 + (97437*t^9 + 25660413*x)))) + ((((-127886654)*x*t + 283107449*x*t^2) + (81707159*x*t^3 + ((-165567614)*x*t^4 + 451364863*x*t^5))) + ((28364571*x*t^6 + (4596039*x*t^7 + 3440694*x*t^8)) + (1814244*x*t^9 + (97437*x*t^10 + 26070839*x^2))))) + ((((70329523*x^2*t + (-234375199)*x^2*t^2) + (495866832*x^2*t^3 + (166188074*x^2*t^4 + (-190790909)*x^2*t^5))) + ((767489706*x^2*t^6 + (14173800*x^2*t^7 + (-12539834)*x^2*t^8)) + (5165808*x^2*t^9 + (209700*x^2*t^10 + (-11567192)*x^3)))) + (((47979178*x^3*t + (122749627*x^3*t^2 + (-272998520)*x^3*t^3)) + (510738479*x^3*t^4 + (188007431*x^3*t^5 + (-68364109)*x^3*t^6))) + ((794768941*x^3*t^7 + ((-18947923)*x^3*t^8 + (-17159272)*x^3*t^9)) + (3704693*x^3*t^10 + ((-97437)*x^3*t^11 + 6698864*x^4)))))) + ((((((-40228412)*x^4*t + 77423354*x^4*t^2) + (117368672*x^4*t^3 + ((-199087973)*x^4*t^4 + 310179343*x^4*t^5))) + ((104161934*x^4*t^6 + (62083945*x^4*t^7 + 496064422*x^4*t^8)) + ((-25110651)*x^4*t^9 + ((-8387846)*x^4*t^10 + 967404*x^4*t^11)))) + ((((-8131468)*x^5 + (21009468*x^5*t + (-43329594)*x^5*t^2)) + (54288261*x^5*t^3 + (79489574*x^5*t^4 + (-87456568)*x^5*t^5))) + ((101284906*x^5*t^6 + (25612043*x^5*t^7 + 68360904*x^5*t^8)) + (188746492*x^5*t^9 + ((-11373266)*x^5*t^10 + (-1413305)*x^5*t^11))))) + (((((-5234422)*x^6 + (-25054240)*x^6*t) + (32884420*x^6*t^2 + ((-38479507)*x^6*t^3 + 22600650*x^6*t^4))) + ((36018396*x^6*t^5 + ((-24377138)*x^6*t^6 + 17267752*x^6*t^7)) + ((-1835389)*x^6*t^8 + (25330513*x^6*t^9 + 41386006*x^6*t^10)))) + ((((-1884668)*x^6*t^11 + ((-5234422)*x^7*t + (-11688350)*x^7*t^2)) + (16896276*x^7*t^3 + ((-18052239)*x^7*t^4 + 9224207*x^7*t^5))) + ((3409520*x^7*t^6 + ((-1061699)*x^7*t^7 + 340663*x^7*t^8)) + ((-1288084)*x^7*t^9 + (3520595*x^7*t^10 + 3933533*x^7*t^11))))))) + ((2 + 4*x*t) + (6*x^2*t^2 + (4*x^3*t^3 + 1*x^4*t^4))) * (((((25448019 + (-40182055)*t) + ((-39115810)*t^2 + 23078575*t^3)) + (((-87303837)*t^4 + 4008036*t^5) + (3596060*t^6 + (-1371978)*t^7))) + ((((-23183702)*x + 22287018*x*t) + ((-12410367)*x*t^2 + (-42142945)*x*t^3)) + ((8632854*x*t^4 + (-82947823)*x*t^5) + (5261687*x*t^6 + 880269*x*t^7)))) + (((((-23815758)*x^2 + (-45150651)*x^2*t) + (18669391*x^2*t^2 + 10456504*x^2*t^3)) + (((-21231246)*x^2*t^4 + 5046713*x^2*t^5) + ((-41059136)*x^2*t^6 + 2172177*x^2*t^7))) + (((29880237*x^3 + 7052290*x^3*t) + ((-44171042)*x^3*t^2 + 50038869*x^3*t^3)) + ((9452324*x^3*t^4 + (-6205072)*x^3*t^5) + (3779478*x^3*t^6 + (-8737226)*x^3*t^7))))) := by
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma poly9 (x t : ℤ) :
    (1+x*t-x) * ((((((9070208 + (18057255*t + (-49209291)*t^2)) + (((-24634348)*t^3 + (-2384237)*t^4) + (24121365*t^5 + 12478971*t^6))) + ((840167*t^7 + (1604544*t^8 + 97437*t^9)) + (((-11636783)*x + 27466505*x*t) + (30291949*x*t^2 + (-134467028)*x*t^3)))) + ((((-33737495)*x*t^4 + ((-37240529)*x*t^5 + 43277695*x*t^6)) + ((9102013*x*t^7 + (-1282841)*x*t^8) + (307137*x*t^9 + (-33197460)*x^2))) + ((((-73603299)*x^2*t + 47625213*x^2*t^2) + (61287065*x^2*t^3 + (-178811525)*x^2*t^4)) + (((-11197651)*x^2*t^5 + (-89724656)*x^2*t^6) + (29437436*x^2*t^7 + 2172748*x^2*t^8))))) + (((((-1476082)*x^2*t^9 + ((-97437)*x^2*t^10 + 14995822*x^3)) + (((-73585113)*x^3*t + (-164068761)*x^3*t^2) + (150932818*x^3*t^3 + 96180131*x^3*t^4))) + ((((-151034733)*x^3*t^5 + 24966118*x^3*t^6) + ((-114682249)*x^3*t^7 + 10078363*x^3*t^8)) + (((-1142248)*x^3*t^9 + (-404574)*x^3*t^10) + ((-20131144)*x^4 + 89132966*x^4*t)))) + ((((-98723353)*x^4*t^2 + ((-178744129)*x^4*t^3 + 345150690*x^4*t^4)) + ((89794569*x^4*t^5 + (-74445718)*x^4*t^6) + (29027882*x^4*t^7 + (-77969271)*x^4*t^8))) + (((1854021*x^4*t^9 + (-533036)*x^4*t^10) + ((-2602199)*x^5 + 2386924*x^5*t)) + ((231202958*x^5*t^2 + 3025352*x^5*t^3) + ((-30995779)*x^5*t^4 + 505749970*x^5*t^5)))))) + (((((51538783*x^5*t^6 + ((-30616679)*x^5*t^7 + 16301019*x^5*t^8)) + (((-29223695)*x^5*t^9 + 287509*x^5*t^10) + (18234218*x^6 + 50264406*x^6*t))) + ((27325255*x^6*t^2 + (348730667*x^6*t^3 + 159160995*x^6*t^4)) + ((160138417*x^6*t^5 + 507726248*x^6*t^6) + ((-2448110)*x^6*t^7 + (-13509059)*x^6*t^8)))) + (((5136232*x^6*t^9 + ((-4901130)*x^6*t^10 + 6667026*x^7)) + ((74774944*x^7*t + 88122126*x^7*t^2) + (65303168*x^7*t^3 + 332996805*x^7*t^4))) + (((205261350*x^7*t^5 + 238462200*x^7*t^6) + (333571753*x^7*t^7 + (-20215885)*x^7*t^8)) + (((-6007137)*x^7*t^9 + 967404*x^7*t^10) + (13365890*x^8 + 27879506*x^8*t))))) + ((((90770536*x^8*t^2 + (94549714*x^8*t^3 + 68605664*x^8*t^4)) + ((182443888*x^8*t^5 + 137362784*x^8*t^6) + (157193498*x^8*t^7 + 142276784*x^8*t^8))) + ((((-10901903)*x^8*t^9 + (-1413305)*x^8*t^10) + (5234422*x^9 + 35523084*x^9*t)) + ((19561436*x^9*t^2 + 58067439*x^9*t^3) + (53545524*x^9*t^4 + 26381656*x^9*t^5)))) + (((56203802*x^9*t^6 + (45442757*x^9*t^7 + 53444190*x^9*t^8)) + ((35567805*x^9*t^9 + (-1884668)*x^9*t^10) + (5234422*x^10*t + 16922772*x^10*t^2))) + (((26496*x^10*t^3 + 18078735*x^10*t^4) + (8854528*x^10*t^5 + 5445008*x^10*t^6)) + ((6506707*x^10*t^7 + 6166044*x^10*t^8) + (7454128*x^10*t^9 + 3933533*x^10*t^10))))))) =
      (1 + (1*x^3 + 1*x^6)) * ((((((28967885 + (-8224428)*t) + ((-28894185)*t^2 + (-42666592)*t^3)) + ((14565100*t^4 + 22966527*t^5) + (12478971*t^6 + 840167*t^7))) + (((1604544*t^8 + 97437*t^9) + ((-6332770)*x + 67798996*x*t)) + ((13196371*x*t^2 + (-76887607)*x*t^3) + ((-119902846)*x*t^4 + 591548*x*t^5)))) + ((((51455575*x*t^6 + 20740817*x*t^7) + ((-2047218)*x*t^8 + 1814244*x*t^9)) + ((97437*x*t^10 + 6698864*x^2) + ((-34993990)*x^2*t + 89111704*x^2*t^2))) + (((24661829*x^2*t^3 + (-91450700)*x^2*t^4) + ((-149844925)*x^2*t^5 + (-28077854)*x^2*t^6)) + ((56684090*x^2*t^7 + 12557602*x^2*t^8) + ((-3066060)*x^2*t^9 + (209700*x^2*t^10 + (-8131468)*x^3)))))) + (((((21009468*x^3*t + (-43329594)*x^3*t^2) + (54288261*x^3*t^3 + 25339169*x^3*t^4)) + (((-60489760)*x^3*t^5 + (-107626564)*x^3*t^6) + ((-35101141)*x^3*t^7 + 27654641*x^3*t^8))) + (((2409145*x^3*t^9 + (-1783219)*x^3*t^10) + ((-97437)*x^3*t^11 + (-5234422)*x^4)) + (((-25054240)*x^4*t + 32884420*x^4*t^2) + ((-38479507)*x^4*t^3 + (22600650*x^4*t^4 + 14358234*x^4*t^5))))) + (((((-24584976)*x^4*t^6 + (-37963264)*x^4*t^7) + ((-21508304)*x^4*t^8 + 5486198*x^4*t^9)) + (((-1368147)*x^4*t^10 + (-404574)*x^4*t^11) + ((-5234422)*x^5*t + (-11688350)*x^5*t^2))) + (((16896276*x^5*t^3 + (-18052239)*x^5*t^4) + (9224207*x^5*t^5 + (-200507)*x^5*t^6)) + (((-2405215)*x^5*t^7 + (-5925698)*x^5*t^8) + ((-4633913)*x^5*t^9 + (155190*x^5*t^10 + (-533036)*x^5*t^11))))))) + ((3 + (9*x*t + 18*x^2*t^2)) + ((21*x^3*t^3 + 15*x^4*t^4) + (6*x^5*t^5 + 1*x^6*t^6))) * ((((((-6632559) + 8760561*t) + ((-6771702)*t^2 + 6010748*t^3)) + (((-5649779)*t^4 + 384946*t^5) + ((-4791407)*x + (3457831*x*t + 1839025*x*t^2)))) + ((((-7069682)*x*t^3 + 3272836*x*t^4) + ((-4496556)*x*t^5 + (-9419847)*x^2)) + (((-11529978)*x^2*t + 14651216*x^2*t^2) + (9047630*x^2*t^3 + ((-857528)*x^2*t^4 + 1500440*x^2*t^5))))) + ((((9118955*x^3 + 12938103*x^3*t) + ((-7686122)*x^3*t^2 + 23610378*x^3*t^3)) + (((-709483)*x^3*t^4 + (-1315868)*x^3*t^5) + ((-7853258)*x^4 + (17632850*x^4*t + (-402059)*x^4*t^2)))) + ((((-348115)*x^4*t^3 + 15954739*x^4*t^4) + ((-1480094)*x^4*t^5 + 3610027*x^5)) + ((1343516*x^5*t + 6266361*x^5*t^2) + (3345829*x^5*t^3 + (3365405*x^5*t^4 + 4466569*x^5*t^5)))))) := by
  ring

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
lemma poly10 (x t : ℤ) :
    (1+x*t-x) * ((((((9070208 + (18057255*t + (-49209291)*t^2)) + (((-24634348)*t^3 + (-2384237)*t^4) + (24121365*t^5 + 12478971*t^6))) + ((840167*t^7 + (1604544*t^8 + 97437*t^9)) + (((-11636783)*x + 27466505*x*t) + (30291949*x*t^2 + (-134467028)*x*t^3)))) + ((((-33737495)*x*t^4 + ((-37240529)*x*t^5 + 43277695*x*t^6)) + ((9102013*x*t^7 + (-1282841)*x*t^8) + (307137*x*t^9 + (-33197460)*x^2))) + ((((-73603299)*x^2*t + 47625213*x^2*t^2) + (61287065*x^2*t^3 + (-178811525)*x^2*t^4)) + (((-11197651)*x^2*t^5 + (-89724656)*x^2*t^6) + (29437436*x^2*t^7 + 2172748*x^2*t^8))))) + (((((-1476082)*x^2*t^9 + ((-97437)*x^2*t^10 + 14995822*x^3)) + (((-73585113)*x^3*t + (-164068761)*x^3*t^2) + (150932818*x^3*t^3 + 96180131*x^3*t^4))) + ((((-151034733)*x^3*t^5 + 24966118*x^3*t^6) + ((-114682249)*x^3*t^7 + 10078363*x^3*t^8)) + (((-1142248)*x^3*t^9 + (-404574)*x^3*t^10) + ((-20131144)*x^4 + 89132966*x^4*t)))) + ((((-98723353)*x^4*t^2 + ((-178744129)*x^4*t^3 + 345150690*x^4*t^4)) + ((89794569*x^4*t^5 + (-74445718)*x^4*t^6) + (29027882*x^4*t^7 + (-77969271)*x^4*t^8))) + (((1854021*x^4*t^9 + (-533036)*x^4*t^10) + ((-2602199)*x^5 + 2386924*x^5*t)) + ((231202958*x^5*t^2 + 3025352*x^5*t^3) + ((-30995779)*x^5*t^4 + 505749970*x^5*t^5)))))) + (((((51538783*x^5*t^6 + ((-30616679)*x^5*t^7 + 16301019*x^5*t^8)) + (((-29223695)*x^5*t^9 + 287509*x^5*t^10) + (18234218*x^6 + 50264406*x^6*t))) + ((27325255*x^6*t^2 + (348730667*x^6*t^3 + 159160995*x^6*t^4)) + ((160138417*x^6*t^5 + 507726248*x^6*t^6) + ((-2448110)*x^6*t^7 + (-13509059)*x^6*t^8)))) + (((5136232*x^6*t^9 + ((-4901130)*x^6*t^10 + 6667026*x^7)) + ((74774944*x^7*t + 88122126*x^7*t^2) + (65303168*x^7*t^3 + 332996805*x^7*t^4))) + (((205261350*x^7*t^5 + 238462200*x^7*t^6) + (333571753*x^7*t^7 + (-20215885)*x^7*t^8)) + (((-6007137)*x^7*t^9 + 967404*x^7*t^10) + (13365890*x^8 + 27879506*x^8*t))))) + ((((90770536*x^8*t^2 + (94549714*x^8*t^3 + 68605664*x^8*t^4)) + ((182443888*x^8*t^5 + 137362784*x^8*t^6) + (157193498*x^8*t^7 + 142276784*x^8*t^8))) + ((((-10901903)*x^8*t^9 + (-1413305)*x^8*t^10) + (5234422*x^9 + 35523084*x^9*t)) + ((19561436*x^9*t^2 + 58067439*x^9*t^3) + (53545524*x^9*t^4 + 26381656*x^9*t^5)))) + (((56203802*x^9*t^6 + (45442757*x^9*t^7 + 53444190*x^9*t^8)) + ((35567805*x^9*t^9 + (-1884668)*x^9*t^10) + (5234422*x^10*t + 16922772*x^10*t^2))) + (((26496*x^10*t^3 + 18078735*x^10*t^4) + (8854528*x^10*t^5 + 5445008*x^10*t^6)) + ((6506707*x^10*t^7 + 6166044*x^10*t^8) + (7454128*x^10*t^9 + 3933533*x^10*t^10))))))) =
      ((1 + (-1)*x) + (1*x^2 + ((-1)*x^3 + 1*x^4))) * (((((((-4232131) + 45883647*t) + (93757604*t^2 + ((-28931323)*t^3 + 137960790*t^4))) + ((97821300*t^5 + (2852877*t^6 + 896277*t^7)) + (1604544*t^8 + (97437*t^9 + 43599784*x)))) + ((((-31313241)*x*t + 138376748*x*t^2) + (184028013*x*t^3 + ((-55429421)*x*t^4 + 363722437*x*t^5))) + ((236524638*x*t^6 + ((-31567)*x*t^7 + (-330454)*x*t^8)) + (1911681*x*t^9 + (97437*x*t^10 + 9269225*x^2))))) + ((((93254461*x^2*t + (-78741152)*x^2*t^2) + (260412993*x^2*t^3 + (400044794*x^2*t^4 + (-43740208)*x^2*t^5))) + ((742471959*x^2*t^6 + (424899483*x^2*t^7 + (-32714718)*x^2*t^8)) + ((-1027376)*x^2*t^9 + (307137*x^2*t^10 + (-4868328)*x^3)))) + (((2516344*x^3*t + (188484631*x^3*t^2 + (-138733572)*x^3*t^3)) + (308979584*x^3*t^4 + (413711566*x^3*t^5 + 25862631*x^3*t^6))) + ((852180296*x^3*t^7 + (362492074*x^3*t^8 + (-38879212)*x^3*t^9)) + ((-1405189)*x^3*t^10 + ((-97437)*x^3*t^11 + (-1432604)*x^4)))))) + ((((((-19218944)*x^4*t + 34093760*x^4*t^2) + (171656933*x^4*t^3 + ((-119598399)*x^4*t^4 + 222722775*x^4*t^5))) + ((205446840*x^4*t^6 + (87695988*x^4*t^7 + 564425326*x^4*t^8)) + (163635841*x^4*t^9 + ((-19761112)*x^4*t^10 + (-445901)*x^4*t^11)))) + ((((-13365890)*x^5 + ((-4044772)*x^5*t + (-10445174)*x^5*t^2)) + (15808754*x^5*t^3 + (102090224*x^5*t^4 + (-51438172)*x^5*t^5))) + ((76907768*x^5*t^6 + (42879795*x^5*t^7 + 66525515*x^5*t^8)) + (214077005*x^5*t^9 + (30012740*x^5*t^10 + (-3297973)*x^5*t^11))))) + (((((-5234422)*x^6 + (-30288662)*x^6*t) + (21196070*x^6*t^2 + ((-21583231)*x^6*t^3 + 4548411*x^6*t^4))) + ((45242603*x^6*t^5 + ((-20967618)*x^6*t^6 + 16206053*x^6*t^7)) + ((-1494726)*x^6*t^8 + (24042429*x^6*t^9 + 44906601*x^6*t^10)))) + (((2048865*x^6*t^11 + ((-5234422)*x^7*t + (-11688350)*x^7*t^2)) + (16896276*x^7*t^3 + ((-18052239)*x^7*t^4 + 9224207*x^7*t^5))) + ((3409520*x^7*t^6 + ((-1061699)*x^7*t^7 + 340663*x^7*t^8)) + ((-1288084)*x^7*t^9 + (3520595*x^7*t^10 + 3933533*x^7*t^11))))))) + ((1 + 2*x*t) + (4*x^2*t^2 + (3*x^3*t^3 + 1*x^4*t^4))) * (((((13302339 + (-27826392)*t) + ((-142966895)*t^2 + 4296975*t^3)) + (((-140345027)*t^4 + (-73699935)*t^5) + (9626094*t^6 + (-56110)*t^7))) + ((((-68538906)*x + 69071668*x*t) + (108592135*x*t^2 + (-86067517)*x*t^3)) + ((128808655*x*t^4 + (-48957214)*x*t^5) + ((-31351802)*x*t^6 + 2416473*x*t^7)))) + ((((17002013*x^2 + (-146080124)*x^2*t) + ((-23192627)*x^2*t^2 + 72713683*x^2*t^3)) + (((-128973449)*x^2*t^4 + 27141518*x^2*t^5) + ((-19748542)*x^2*t^6 + (-4710865)*x^2*t^7))) + (((14498920*x^3 + 100751705*x^3*t) + ((-30826328)*x^3*t^2 + 53649760*x^3*t^3)) + ((124417412*x^3*t^4 + (-10883867)*x^3*t^5) + (4022109*x^3*t^6 + (-3836289)*x^3*t^7))))) := by
  ring

end MO134257PrimeContacts

namespace MO134257PrimeContacts
open OMA.S_mo_134257 (ppd)

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 6000 in
lemma hit (x t y : ℕ) (hx : 1 < x) (hy : 1 < y) (hy0 : y=1+x*t)
    (q : ℤ) (hq : q = ((((((9070208 + (18057255*(t:ℤ) + (-49209291)*(t:ℤ)^2)) + (((-24634348)*(t:ℤ)^3 + (-2384237)*(t:ℤ)^4) + (24121365*(t:ℤ)^5 + 12478971*(t:ℤ)^6))) + ((840167*(t:ℤ)^7 + (1604544*(t:ℤ)^8 + 97437*(t:ℤ)^9)) + (((-11636783)*(x:ℤ) + 27466505*(x:ℤ)*(t:ℤ)) + (30291949*(x:ℤ)*(t:ℤ)^2 + (-134467028)*(x:ℤ)*(t:ℤ)^3)))) + ((((-33737495)*(x:ℤ)*(t:ℤ)^4 + ((-37240529)*(x:ℤ)*(t:ℤ)^5 + 43277695*(x:ℤ)*(t:ℤ)^6)) + ((9102013*(x:ℤ)*(t:ℤ)^7 + (-1282841)*(x:ℤ)*(t:ℤ)^8) + (307137*(x:ℤ)*(t:ℤ)^9 + (-33197460)*(x:ℤ)^2))) + ((((-73603299)*(x:ℤ)^2*(t:ℤ) + 47625213*(x:ℤ)^2*(t:ℤ)^2) + (61287065*(x:ℤ)^2*(t:ℤ)^3 + (-178811525)*(x:ℤ)^2*(t:ℤ)^4)) + (((-11197651)*(x:ℤ)^2*(t:ℤ)^5 + (-89724656)*(x:ℤ)^2*(t:ℤ)^6) + (29437436*(x:ℤ)^2*(t:ℤ)^7 + 2172748*(x:ℤ)^2*(t:ℤ)^8))))) + (((((-1476082)*(x:ℤ)^2*(t:ℤ)^9 + ((-97437)*(x:ℤ)^2*(t:ℤ)^10 + 14995822*(x:ℤ)^3)) + (((-73585113)*(x:ℤ)^3*(t:ℤ) + (-164068761)*(x:ℤ)^3*(t:ℤ)^2) + (150932818*(x:ℤ)^3*(t:ℤ)^3 + 96180131*(x:ℤ)^3*(t:ℤ)^4))) + ((((-151034733)*(x:ℤ)^3*(t:ℤ)^5 + 24966118*(x:ℤ)^3*(t:ℤ)^6) + ((-114682249)*(x:ℤ)^3*(t:ℤ)^7 + 10078363*(x:ℤ)^3*(t:ℤ)^8)) + (((-1142248)*(x:ℤ)^3*(t:ℤ)^9 + (-404574)*(x:ℤ)^3*(t:ℤ)^10) + ((-20131144)*(x:ℤ)^4 + 89132966*(x:ℤ)^4*(t:ℤ))))) + ((((-98723353)*(x:ℤ)^4*(t:ℤ)^2 + ((-178744129)*(x:ℤ)^4*(t:ℤ)^3 + 345150690*(x:ℤ)^4*(t:ℤ)^4)) + ((89794569*(x:ℤ)^4*(t:ℤ)^5 + (-74445718)*(x:ℤ)^4*(t:ℤ)^6) + (29027882*(x:ℤ)^4*(t:ℤ)^7 + (-77969271)*(x:ℤ)^4*(t:ℤ)^8))) + (((1854021*(x:ℤ)^4*(t:ℤ)^9 + (-533036)*(x:ℤ)^4*(t:ℤ)^10) + ((-2602199)*(x:ℤ)^5 + 2386924*(x:ℤ)^5*(t:ℤ))) + ((231202958*(x:ℤ)^5*(t:ℤ)^2 + 3025352*(x:ℤ)^5*(t:ℤ)^3) + ((-30995779)*(x:ℤ)^5*(t:ℤ)^4 + 505749970*(x:ℤ)^5*(t:ℤ)^5)))))) + (((((51538783*(x:ℤ)^5*(t:ℤ)^6 + ((-30616679)*(x:ℤ)^5*(t:ℤ)^7 + 16301019*(x:ℤ)^5*(t:ℤ)^8)) + (((-29223695)*(x:ℤ)^5*(t:ℤ)^9 + 287509*(x:ℤ)^5*(t:ℤ)^10) + (18234218*(x:ℤ)^6 + 50264406*(x:ℤ)^6*(t:ℤ)))) + ((27325255*(x:ℤ)^6*(t:ℤ)^2 + (348730667*(x:ℤ)^6*(t:ℤ)^3 + 159160995*(x:ℤ)^6*(t:ℤ)^4)) + ((160138417*(x:ℤ)^6*(t:ℤ)^5 + 507726248*(x:ℤ)^6*(t:ℤ)^6) + ((-2448110)*(x:ℤ)^6*(t:ℤ)^7 + (-13509059)*(x:ℤ)^6*(t:ℤ)^8)))) + (((5136232*(x:ℤ)^6*(t:ℤ)^9 + ((-4901130)*(x:ℤ)^6*(t:ℤ)^10 + 6667026*(x:ℤ)^7)) + ((74774944*(x:ℤ)^7*(t:ℤ) + 88122126*(x:ℤ)^7*(t:ℤ)^2) + (65303168*(x:ℤ)^7*(t:ℤ)^3 + 332996805*(x:ℤ)^7*(t:ℤ)^4))) + (((205261350*(x:ℤ)^7*(t:ℤ)^5 + 238462200*(x:ℤ)^7*(t:ℤ)^6) + (333571753*(x:ℤ)^7*(t:ℤ)^7 + (-20215885)*(x:ℤ)^7*(t:ℤ)^8)) + (((-6007137)*(x:ℤ)^7*(t:ℤ)^9 + 967404*(x:ℤ)^7*(t:ℤ)^10) + (13365890*(x:ℤ)^8 + 27879506*(x:ℤ)^8*(t:ℤ)))))) + ((((90770536*(x:ℤ)^8*(t:ℤ)^2 + (94549714*(x:ℤ)^8*(t:ℤ)^3 + 68605664*(x:ℤ)^8*(t:ℤ)^4)) + ((182443888*(x:ℤ)^8*(t:ℤ)^5 + 137362784*(x:ℤ)^8*(t:ℤ)^6) + (157193498*(x:ℤ)^8*(t:ℤ)^7 + 142276784*(x:ℤ)^8*(t:ℤ)^8))) + ((((-10901903)*(x:ℤ)^8*(t:ℤ)^9 + (-1413305)*(x:ℤ)^8*(t:ℤ)^10) + (5234422*(x:ℤ)^9 + 35523084*(x:ℤ)^9*(t:ℤ))) + ((19561436*(x:ℤ)^9*(t:ℤ)^2 + 58067439*(x:ℤ)^9*(t:ℤ)^3) + (53545524*(x:ℤ)^9*(t:ℤ)^4 + 26381656*(x:ℤ)^9*(t:ℤ)^5)))) + (((56203802*(x:ℤ)^9*(t:ℤ)^6 + (45442757*(x:ℤ)^9*(t:ℤ)^7 + 53444190*(x:ℤ)^9*(t:ℤ)^8)) + ((35567805*(x:ℤ)^9*(t:ℤ)^9 + (-1884668)*(x:ℤ)^9*(t:ℤ)^10) + (5234422*(x:ℤ)^10*(t:ℤ) + 16922772*(x:ℤ)^10*(t:ℤ)^2))) + (((26496*(x:ℤ)^10*(t:ℤ)^3 + 18078735*(x:ℤ)^10*(t:ℤ)^4) + (8854528*(x:ℤ)^10*(t:ℤ)^5 + 5445008*(x:ℤ)^10*(t:ℤ)^6)) + ((6506707*(x:ℤ)^10*(t:ℤ)^7 + 6166044*(x:ℤ)^10*(t:ℤ)^8) + (7454128*(x:ℤ)^10*(t:ℤ)^9 + 3933533*(x:ℤ)^10*(t:ℤ)^10)))))))) :
    ∀ s m : ℕ, 3 ≤ m → m ≤ 10 → s ∈ ppd x m → s ∈ ppd y m →
       (s:ℤ)^(if m = 3 ∨ m = 4 ∨ m = 6 then 2 else 1 : ℕ) ∣
       (1+(x:ℤ)*t-x)*q := by
  intro s m h3 h10 hsx hsy
  rw [hq]
  interval_cases m
  · have ha : (s:ℤ) ∣ (1 + (1*(x:ℤ) + 1*(x:ℤ)^2)) := by
      rw [show (1 + (1*(x:ℤ) + 1*(x:ℤ)^2)) = ((x:ℤ)^2 + (x:ℤ) + 1) by ring]
      exact cyclo3 hx hsx
    have hb : (s:ℤ) ∣ (3 + (3*(x:ℤ)*(t:ℤ) + 1*(x:ℤ)^2*(t:ℤ)^2)) := by
      rw [show (3 + (3*(x:ℤ)*(t:ℤ) + 1*(x:ℤ)^2*(t:ℤ)^2)) = ((y:ℤ)^2 + (y:ℤ) + 1) by rw [hy0]; push_cast; ring]
      exact cyclo3 hy hsy
    rw [poly3]
    exact (show (s:ℤ)^2 ∣ _ from by
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ha 2) _)
        (dvd_mul_of_dvd_left (by rw [sq (s:ℤ)]; exact mul_dvd_mul ha hb) _)) (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hb 2) _))
  · have ha : (s:ℤ) ∣ (1 + 1*(x:ℤ)^2) := by
      rw [show (1 + 1*(x:ℤ)^2) = ((x:ℤ)^2 + 1) by ring]
      exact cyclo4 hx hsx
    have hb : (s:ℤ) ∣ (2 + (2*(x:ℤ)*(t:ℤ) + 1*(x:ℤ)^2*(t:ℤ)^2)) := by
      rw [show (2 + (2*(x:ℤ)*(t:ℤ) + 1*(x:ℤ)^2*(t:ℤ)^2)) = ((y:ℤ)^2 + 1) by rw [hy0]; push_cast; ring]
      exact cyclo4 hy hsy
    rw [poly4]
    exact (show (s:ℤ)^2 ∣ _ from by
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ha 2) _)
        (dvd_mul_of_dvd_left (by rw [sq (s:ℤ)]; exact mul_dvd_mul ha hb) _)) (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hb 2) _))
  · have ha : (s:ℤ) ∣ ((1 + 1*(x:ℤ)) + (1*(x:ℤ)^2 + (1*(x:ℤ)^3 + 1*(x:ℤ)^4))) := by
      rw [show ((1 + 1*(x:ℤ)) + (1*(x:ℤ)^2 + (1*(x:ℤ)^3 + 1*(x:ℤ)^4))) = ((x:ℤ)^4 + (x:ℤ)^3 + (x:ℤ)^2 + (x:ℤ) + 1) by ring]
      exact cyclo5 hx hsx
    have hb : (s:ℤ) ∣ ((5 + 10*(x:ℤ)*(t:ℤ)) + (10*(x:ℤ)^2*(t:ℤ)^2 + (5*(x:ℤ)^3*(t:ℤ)^3 + 1*(x:ℤ)^4*(t:ℤ)^4))) := by
      rw [show ((5 + 10*(x:ℤ)*(t:ℤ)) + (10*(x:ℤ)^2*(t:ℤ)^2 + (5*(x:ℤ)^3*(t:ℤ)^3 + 1*(x:ℤ)^4*(t:ℤ)^4))) = ((y:ℤ)^4 + (y:ℤ)^3 + (y:ℤ)^2 + (y:ℤ) + 1) by rw [hy0]; push_cast; ring]
      exact cyclo5 hy hsy
    rw [poly5]
    exact (show (s:ℤ)^1 ∣ _ from by
      rw [pow_one]
      exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _))
  · have ha : (s:ℤ) ∣ (1 + ((-1)*(x:ℤ) + 1*(x:ℤ)^2)) := by
      rw [show (1 + ((-1)*(x:ℤ) + 1*(x:ℤ)^2)) = ((x:ℤ)^2 - (x:ℤ) + 1) by ring]
      exact cyclo6 hx hsx
    have hb : (s:ℤ) ∣ (1 + (1*(x:ℤ)*(t:ℤ) + 1*(x:ℤ)^2*(t:ℤ)^2)) := by
      rw [show (1 + (1*(x:ℤ)*(t:ℤ) + 1*(x:ℤ)^2*(t:ℤ)^2)) = ((y:ℤ)^2 - (y:ℤ) + 1) by rw [hy0]; push_cast; ring]
      exact cyclo6 hy hsy
    rw [poly6]
    exact (show (s:ℤ)^2 ∣ _ from by
      exact dvd_add (dvd_add (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ha 2) _)
        (dvd_mul_of_dvd_left (by rw [sq (s:ℤ)]; exact mul_dvd_mul ha hb) _)) (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hb 2) _))
  · have ha : (s:ℤ) ∣ ((1 + (1*(x:ℤ) + 1*(x:ℤ)^2)) + ((1*(x:ℤ)^3 + 1*(x:ℤ)^4) + (1*(x:ℤ)^5 + 1*(x:ℤ)^6))) := by
      rw [show ((1 + (1*(x:ℤ) + 1*(x:ℤ)^2)) + ((1*(x:ℤ)^3 + 1*(x:ℤ)^4) + (1*(x:ℤ)^5 + 1*(x:ℤ)^6))) = ((x:ℤ)^6 + (x:ℤ)^5 + (x:ℤ)^4 + (x:ℤ)^3 + (x:ℤ)^2 + (x:ℤ) + 1) by ring]
      exact cyclo7 hx hsx
    have hb : (s:ℤ) ∣ ((7 + (21*(x:ℤ)*(t:ℤ) + 35*(x:ℤ)^2*(t:ℤ)^2)) + ((35*(x:ℤ)^3*(t:ℤ)^3 + 21*(x:ℤ)^4*(t:ℤ)^4) + (7*(x:ℤ)^5*(t:ℤ)^5 + 1*(x:ℤ)^6*(t:ℤ)^6))) := by
      rw [show ((7 + (21*(x:ℤ)*(t:ℤ) + 35*(x:ℤ)^2*(t:ℤ)^2)) + ((35*(x:ℤ)^3*(t:ℤ)^3 + 21*(x:ℤ)^4*(t:ℤ)^4) + (7*(x:ℤ)^5*(t:ℤ)^5 + 1*(x:ℤ)^6*(t:ℤ)^6))) = ((y:ℤ)^6 + (y:ℤ)^5 + (y:ℤ)^4 + (y:ℤ)^3 + (y:ℤ)^2 + (y:ℤ) + 1) by rw [hy0]; push_cast; ring]
      exact cyclo7 hy hsy
    rw [poly7]
    exact (show (s:ℤ)^1 ∣ _ from by
      rw [pow_one]
      exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _))
  · have ha : (s:ℤ) ∣ (1 + 1*(x:ℤ)^4) := by
      rw [show (1 + 1*(x:ℤ)^4) = ((x:ℤ)^4 + 1) by ring]
      exact cyclo8 hx hsx
    have hb : (s:ℤ) ∣ ((2 + 4*(x:ℤ)*(t:ℤ)) + (6*(x:ℤ)^2*(t:ℤ)^2 + (4*(x:ℤ)^3*(t:ℤ)^3 + 1*(x:ℤ)^4*(t:ℤ)^4))) := by
      rw [show ((2 + 4*(x:ℤ)*(t:ℤ)) + (6*(x:ℤ)^2*(t:ℤ)^2 + (4*(x:ℤ)^3*(t:ℤ)^3 + 1*(x:ℤ)^4*(t:ℤ)^4))) = ((y:ℤ)^4 + 1) by rw [hy0]; push_cast; ring]
      exact cyclo8 hy hsy
    rw [poly8]
    exact (show (s:ℤ)^1 ∣ _ from by
      rw [pow_one]
      exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _))
  · have ha : (s:ℤ) ∣ (1 + (1*(x:ℤ)^3 + 1*(x:ℤ)^6)) := by
      rw [show (1 + (1*(x:ℤ)^3 + 1*(x:ℤ)^6)) = ((x:ℤ)^6 + (x:ℤ)^3 + 1) by ring]
      exact cyclo9 hx hsx
    have hb : (s:ℤ) ∣ ((3 + (9*(x:ℤ)*(t:ℤ) + 18*(x:ℤ)^2*(t:ℤ)^2)) + ((21*(x:ℤ)^3*(t:ℤ)^3 + 15*(x:ℤ)^4*(t:ℤ)^4) + (6*(x:ℤ)^5*(t:ℤ)^5 + 1*(x:ℤ)^6*(t:ℤ)^6))) := by
      rw [show ((3 + (9*(x:ℤ)*(t:ℤ) + 18*(x:ℤ)^2*(t:ℤ)^2)) + ((21*(x:ℤ)^3*(t:ℤ)^3 + 15*(x:ℤ)^4*(t:ℤ)^4) + (6*(x:ℤ)^5*(t:ℤ)^5 + 1*(x:ℤ)^6*(t:ℤ)^6))) = ((y:ℤ)^6 + (y:ℤ)^3 + 1) by rw [hy0]; push_cast; ring]
      exact cyclo9 hy hsy
    rw [poly9]
    exact (show (s:ℤ)^1 ∣ _ from by
      rw [pow_one]
      exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _))
  · have ha : (s:ℤ) ∣ ((1 + (-1)*(x:ℤ)) + (1*(x:ℤ)^2 + ((-1)*(x:ℤ)^3 + 1*(x:ℤ)^4))) := by
      rw [show ((1 + (-1)*(x:ℤ)) + (1*(x:ℤ)^2 + ((-1)*(x:ℤ)^3 + 1*(x:ℤ)^4))) = ((x:ℤ)^4 - (x:ℤ)^3 + (x:ℤ)^2 - (x:ℤ) + 1) by ring]
      exact cyclo10 hx hsx
    have hb : (s:ℤ) ∣ ((1 + 2*(x:ℤ)*(t:ℤ)) + (4*(x:ℤ)^2*(t:ℤ)^2 + (3*(x:ℤ)^3*(t:ℤ)^3 + 1*(x:ℤ)^4*(t:ℤ)^4))) := by
      rw [show ((1 + 2*(x:ℤ)*(t:ℤ)) + (4*(x:ℤ)^2*(t:ℤ)^2 + (3*(x:ℤ)^3*(t:ℤ)^3 + 1*(x:ℤ)^4*(t:ℤ)^4))) = ((y:ℤ)^4 - (y:ℤ)^3 + (y:ℤ)^2 - (y:ℤ) + 1) by rw [hy0]; push_cast; ring]
      exact cyclo10 hy hsy
    rw [poly10]
    exact (show (s:ℤ)^1 ∣ _ from by
      rw [pow_one]
      exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _))

end MO134257PrimeContacts

namespace MO134257PrimeContacts
open OMA.S_mo_134257 (ppd)

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 9000 in
lemma witness {x y t r : ℕ} (hx : 1 < x) (hr : r.Prime) (h1 : r ∣ x-1)
    (h2 : r ∣ y) (hxy : x < y) (hy : y=1+x*t) :
    ∃ z : ℤ, z ≠ 0 ∧ z.natAbs < 2^33*y^11 ∧
       ∀ s m : ℕ, 3 ≤ m → m ≤ 10 → s ∈ ppd x m → s ∈ ppd y m →
         (s:ℤ)^(if m = 3 ∨ m = 4 ∨ m = 6 then 2 else 1 : ℕ) ∣ z := by
  let L : List (ℤ × ℕ × ℕ) := [
    (9070208,0,0),(18057255,0,1),(-49209291,0,2),(-24634348,0,3),(-2384237,0,4),(24121365,0,5),
    (12478971,0,6),(840167,0,7),(1604544,0,8),(97437,0,9),(-11636783,1,0),
    (27466505,1,1),(30291949,1,2),(-134467028,1,3),(-33737495,1,4),(-37240529,1,5),(43277695,1,6),
    (9102013,1,7),(-1282841,1,8),(307137,1,9),(-33197460,2,0),(-73603299,2,1),
    (47625213,2,2),(61287065,2,3),(-178811525,2,4),(-11197651,2,5),(-89724656,2,6),(29437436,2,7),
    (2172748,2,8),(-1476082,2,9),(-97437,2,10),(14995822,3,0),(-73585113,3,1),(-164068761,3,2),
    (150932818,3,3),(96180131,3,4),(-151034733,3,5),(24966118,3,6),(-114682249,3,7),(10078363,3,8),
    (-1142248,3,9),(-404574,3,10),(-20131144,4,0),(89132966,4,1),(-98723353,4,2),(-178744129,4,3),
    (345150690,4,4),(89794569,4,5),(-74445718,4,6),(29027882,4,7),(-77969271,4,8),(1854021,4,9),
    (-533036,4,10),(-2602199,5,0),(2386924,5,1),(231202958,5,2),(3025352,5,3),(-30995779,5,4),
    (505749970,5,5),(51538783,5,6),(-30616679,5,7),(16301019,5,8),(-29223695,5,9),(287509,5,10),
    (18234218,6,0),(50264406,6,1),(27325255,6,2),(348730667,6,3),(159160995,6,4),(160138417,6,5),
    (507726248,6,6),(-2448110,6,7),(-13509059,6,8),(5136232,6,9),(-4901130,6,10),(6667026,7,0),
    (74774944,7,1),(88122126,7,2),(65303168,7,3),(332996805,7,4),(205261350,7,5),(238462200,7,6),
    (333571753,7,7),(-20215885,7,8),(-6007137,7,9),(967404,7,10),(13365890,8,0),(27879506,8,1),
    (90770536,8,2),(94549714,8,3),(68605664,8,4),(182443888,8,5),(137362784,8,6),(157193498,8,7),
    (142276784,8,8),(-10901903,8,9),(-1413305,8,10),(5234422,9,0),(35523084,9,1),(19561436,9,2),
    (58067439,9,3),(53545524,9,4),(26381656,9,5),(56203802,9,6),(45442757,9,7),(53444190,9,8),
    (35567805,9,9),(-1884668,9,10),(5234422,10,1),(16922772,10,2),(26496,10,3),
    (18078735,10,4),(8854528,10,5),(5445008,10,6),(6506707,10,7),(6166044,10,8),(7454128,10,9),
    (3933533,10,10)]
  let q : ℤ := (L.map fun c : ℤ × ℕ × ℕ => c.1 * (x:ℤ)^c.2.1 * (t:ℤ)^c.2.2).sum
  have qt : 1 ≤ t := by
    by_contra! h
    rw [show t=0 by omega,mul_zero] at hy
    omega
  have hn : q ≠ 0 := unitvalue L hr h1 (by omega) (by rw [← hy]; exact h2)
    (by unfold L; decide +kernel)
  have hq : q = ((((((9070208 + (18057255*(t:ℤ) + (-49209291)*(t:ℤ)^2)) + (((-24634348)*(t:ℤ)^3 + (-2384237)*(t:ℤ)^4) + (24121365*(t:ℤ)^5 + 12478971*(t:ℤ)^6))) + ((840167*(t:ℤ)^7 + (1604544*(t:ℤ)^8 + 97437*(t:ℤ)^9)) + (((-11636783)*(x:ℤ) + 27466505*(x:ℤ)*(t:ℤ)) + (30291949*(x:ℤ)*(t:ℤ)^2 + (-134467028)*(x:ℤ)*(t:ℤ)^3)))) + ((((-33737495)*(x:ℤ)*(t:ℤ)^4 + ((-37240529)*(x:ℤ)*(t:ℤ)^5 + 43277695*(x:ℤ)*(t:ℤ)^6)) + ((9102013*(x:ℤ)*(t:ℤ)^7 + (-1282841)*(x:ℤ)*(t:ℤ)^8) + (307137*(x:ℤ)*(t:ℤ)^9 + (-33197460)*(x:ℤ)^2))) + ((((-73603299)*(x:ℤ)^2*(t:ℤ) + 47625213*(x:ℤ)^2*(t:ℤ)^2) + (61287065*(x:ℤ)^2*(t:ℤ)^3 + (-178811525)*(x:ℤ)^2*(t:ℤ)^4)) + (((-11197651)*(x:ℤ)^2*(t:ℤ)^5 + (-89724656)*(x:ℤ)^2*(t:ℤ)^6) + (29437436*(x:ℤ)^2*(t:ℤ)^7 + 2172748*(x:ℤ)^2*(t:ℤ)^8))))) + (((((-1476082)*(x:ℤ)^2*(t:ℤ)^9 + ((-97437)*(x:ℤ)^2*(t:ℤ)^10 + 14995822*(x:ℤ)^3)) + (((-73585113)*(x:ℤ)^3*(t:ℤ) + (-164068761)*(x:ℤ)^3*(t:ℤ)^2) + (150932818*(x:ℤ)^3*(t:ℤ)^3 + 96180131*(x:ℤ)^3*(t:ℤ)^4))) + ((((-151034733)*(x:ℤ)^3*(t:ℤ)^5 + 24966118*(x:ℤ)^3*(t:ℤ)^6) + ((-114682249)*(x:ℤ)^3*(t:ℤ)^7 + 10078363*(x:ℤ)^3*(t:ℤ)^8)) + (((-1142248)*(x:ℤ)^3*(t:ℤ)^9 + (-404574)*(x:ℤ)^3*(t:ℤ)^10) + ((-20131144)*(x:ℤ)^4 + 89132966*(x:ℤ)^4*(t:ℤ))))) + ((((-98723353)*(x:ℤ)^4*(t:ℤ)^2 + ((-178744129)*(x:ℤ)^4*(t:ℤ)^3 + 345150690*(x:ℤ)^4*(t:ℤ)^4)) + ((89794569*(x:ℤ)^4*(t:ℤ)^5 + (-74445718)*(x:ℤ)^4*(t:ℤ)^6) + (29027882*(x:ℤ)^4*(t:ℤ)^7 + (-77969271)*(x:ℤ)^4*(t:ℤ)^8))) + (((1854021*(x:ℤ)^4*(t:ℤ)^9 + (-533036)*(x:ℤ)^4*(t:ℤ)^10) + ((-2602199)*(x:ℤ)^5 + 2386924*(x:ℤ)^5*(t:ℤ))) + ((231202958*(x:ℤ)^5*(t:ℤ)^2 + 3025352*(x:ℤ)^5*(t:ℤ)^3) + ((-30995779)*(x:ℤ)^5*(t:ℤ)^4 + 505749970*(x:ℤ)^5*(t:ℤ)^5)))))) + (((((51538783*(x:ℤ)^5*(t:ℤ)^6 + ((-30616679)*(x:ℤ)^5*(t:ℤ)^7 + 16301019*(x:ℤ)^5*(t:ℤ)^8)) + (((-29223695)*(x:ℤ)^5*(t:ℤ)^9 + 287509*(x:ℤ)^5*(t:ℤ)^10) + (18234218*(x:ℤ)^6 + 50264406*(x:ℤ)^6*(t:ℤ)))) + ((27325255*(x:ℤ)^6*(t:ℤ)^2 + (348730667*(x:ℤ)^6*(t:ℤ)^3 + 159160995*(x:ℤ)^6*(t:ℤ)^4)) + ((160138417*(x:ℤ)^6*(t:ℤ)^5 + 507726248*(x:ℤ)^6*(t:ℤ)^6) + ((-2448110)*(x:ℤ)^6*(t:ℤ)^7 + (-13509059)*(x:ℤ)^6*(t:ℤ)^8)))) + (((5136232*(x:ℤ)^6*(t:ℤ)^9 + ((-4901130)*(x:ℤ)^6*(t:ℤ)^10 + 6667026*(x:ℤ)^7)) + ((74774944*(x:ℤ)^7*(t:ℤ) + 88122126*(x:ℤ)^7*(t:ℤ)^2) + (65303168*(x:ℤ)^7*(t:ℤ)^3 + 332996805*(x:ℤ)^7*(t:ℤ)^4))) + (((205261350*(x:ℤ)^7*(t:ℤ)^5 + 238462200*(x:ℤ)^7*(t:ℤ)^6) + (333571753*(x:ℤ)^7*(t:ℤ)^7 + (-20215885)*(x:ℤ)^7*(t:ℤ)^8)) + (((-6007137)*(x:ℤ)^7*(t:ℤ)^9 + 967404*(x:ℤ)^7*(t:ℤ)^10) + (13365890*(x:ℤ)^8 + 27879506*(x:ℤ)^8*(t:ℤ)))))) + ((((90770536*(x:ℤ)^8*(t:ℤ)^2 + (94549714*(x:ℤ)^8*(t:ℤ)^3 + 68605664*(x:ℤ)^8*(t:ℤ)^4)) + ((182443888*(x:ℤ)^8*(t:ℤ)^5 + 137362784*(x:ℤ)^8*(t:ℤ)^6) + (157193498*(x:ℤ)^8*(t:ℤ)^7 + 142276784*(x:ℤ)^8*(t:ℤ)^8))) + ((((-10901903)*(x:ℤ)^8*(t:ℤ)^9 + (-1413305)*(x:ℤ)^8*(t:ℤ)^10) + (5234422*(x:ℤ)^9 + 35523084*(x:ℤ)^9*(t:ℤ))) + ((19561436*(x:ℤ)^9*(t:ℤ)^2 + 58067439*(x:ℤ)^9*(t:ℤ)^3) + (53545524*(x:ℤ)^9*(t:ℤ)^4 + 26381656*(x:ℤ)^9*(t:ℤ)^5)))) + (((56203802*(x:ℤ)^9*(t:ℤ)^6 + (45442757*(x:ℤ)^9*(t:ℤ)^7 + 53444190*(x:ℤ)^9*(t:ℤ)^8)) + ((35567805*(x:ℤ)^9*(t:ℤ)^9 + (-1884668)*(x:ℤ)^9*(t:ℤ)^10) + (5234422*(x:ℤ)^10*(t:ℤ) + 16922772*(x:ℤ)^10*(t:ℤ)^2))) + (((26496*(x:ℤ)^10*(t:ℤ)^3 + 18078735*(x:ℤ)^10*(t:ℤ)^4) + (8854528*(x:ℤ)^10*(t:ℤ)^5 + 5445008*(x:ℤ)^10*(t:ℤ)^6)) + ((6506707*(x:ℤ)^10*(t:ℤ)^7 + 6166044*(x:ℤ)^10*(t:ℤ)^8) + (7454128*(x:ℤ)^10*(t:ℤ)^9 + 3933533*(x:ℤ)^10*(t:ℤ)^10))))))) := by
    simp only [q,L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    ring
  have hnorm : (L.map fun c : ℤ × ℕ × ℕ => c.1.natAbs).sum = 7777614109 := by
    unfold L
    decide +kernel
  have hbound : q.natAbs ≤ 7777614109 * (x*t)^10 := by
    rw [← hnorm]
    exact bound L x t hx.le qt (by unfold L; decide +kernel)
  have hg : 1 + (x:ℤ)*t - x = ((y-x : ℕ):ℤ) := by
    rw [Nat.cast_sub hxy.le,hy]
    push_cast
    ring
  refine ⟨(1+(x:ℤ)*t-x)*q, ?_, ?_, hit x t y hx (by omega) hy q hq⟩
  · rw [hg]
    exact mul_ne_zero (by exact_mod_cast (Nat.sub_pos_of_lt hxy).ne') hn
  · rw [Int.natAbs_mul,hg,Int.natAbs_natCast]
    calc
      (y-x)*q.natAbs ≤ y*(7777614109 * y^10) :=
        Nat.mul_le_mul (Nat.sub_le _ _) (hbound.trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 10)))
      _ = 7777614109 * y^11 := by ring
      _ < 2^33*y^11 := Nat.mul_lt_mul_of_pos_right (by decide) (by exact pow_pos (by omega) 11)

end MO134257PrimeContacts

open OMA.S_mo_134257 (ppd)
open MO134257PrimeContacts

/-- A lower bound on the product of the primes of orders 3, 4, 5, 6, 8 and 10. -/
def H1 : Prop := ∀ r b : ℕ, r.Prime → Odd r → 7 ≤ b →
    let y := r^b
    let S (m : ℕ) := (y^m-1).primeFactors.filter
      (fun s => ∀ i ∈ Finset.Ico 1 m, ¬ s ∣ y^i-1)
    let A := ({3,4,5,6,8,10} : Finset ℕ).biUnion S
    2^34*y^11 ≤ (∏ s ∈ A, s)^2

/-- A lower bound on the product of the primes of orders 3, 4, 6, 7 and 9. -/
def H2 : Prop := ∀ r b : ℕ, r.Prime → Odd r → 7 ≤ b →
    let y := r^b
    let S (m : ℕ) := (y^m-1).primeFactors.filter
      (fun s => ∀ i ∈ Finset.Ico 1 m, ¬ s ∣ y^i-1)
    let B := ({3,4,6,7,9} : Finset ℕ).biUnion S
    2^32*y^11 ≤ (∏ s ∈ B, s)^2

lemma mixed {A B y : ℕ} (ha : 2^34*y^11 ≤ A^2) (hb : 2^32*y^11 ≤ B^2) :
    2^33*y^11 ≤ A*B := by
  apply (Nat.pow_le_pow_iff_left (by decide : (2 : ℕ) ≠ 0)).mp
  calc
    _ = (2^34*y^11)*(2^32*y^11) := by ring
    _ ≤ A^2 * B^2 := Nat.mul_le_mul ha hb
    _ = _ := (mul_pow _ _ _).symm

theorem main : H1 → H2 → OMA.R_mo_134257_R1.H1 := by
  intro ha hb q hq oq r hrmem orr ord L b factors _period hlt hd
  have hr := Nat.prime_of_mem_primeFactors hrmem
  have hrq := (Nat.mem_primeFactors.mp hrmem).2.1
  have hbpos : 0 < b := by
    by_contra! hh
    rw [show b=0 by omega,pow_zero] at hlt
    have := hq.one_lt
    omega
  have hy := hq.one_lt.trans hlt
  by_contra! fail
  have same (m : ℕ) (h3 : 3 ≤ m) (h10 : m ≤ 10) : ppd q m = ppd (r^b) m := by
    ext s
    rw [← filter_order hq.one_lt (by omega : 0 < m),← filter_order hy (by omega : 0 < m)]
    exact Iff.of_eq (congrArg (fun a : Finset ℕ => s ∈ a)
      (fail m (Finset.mem_Icc.mpr ⟨h3,h10⟩)))
  have h7 := (MO134257PrimeBound.seven hq oq hr orr hbpos hrq hd
    (fun m h => same m (by omega) (by omega))).1
  obtain ⟨t,ht⟩ := hd
  have ht0 : r^b=1+q*t := by omega
  obtain ⟨z,hn,hltz,hit⟩ := witness hq.one_lt hr hrq (dvd_pow_self r hbpos.ne') hlt ht0
  have div := accumulate hq.one_lt hy same hit
  exact (not_le.mpr hltz) ((mixed (ha r b hr orr h7) (hb r b hr orr h7)).trans
    (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) div))

end OMA.R_mo_134257_R1_H1_R2
