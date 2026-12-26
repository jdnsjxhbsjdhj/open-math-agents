import OMAReductions.R_OeisA233549_conjecture_2_R1_H2_R1

-- Credit: @kumagi
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/OeisA233549.conjecture_2.R1.H2.R1.lean#L29-L41
-- Credit: @Alewawa (modulo four argument in exact_step)
/-!
A two-term counting identity for the large-prime sieve.
Write m=u²+1 for a row entry, and remove the entries with a prime
divisor at most min(n,u). Count the remaining prime hits in (n,u].
Two distinct hits q<r satisfy u < qr ≤ u², so m/(qr) is again a prime
in (n,u]. Keep precisely the pairs with m ≤ qr². This selects exactly
the pairs ending at the largest hit, so an entry with h positive hits
contributes h-1 pairs. This
also handles repeated factors, since hits are counted without multiplicity.

Theorem row_count computes the exact number of prime values as the survivor
count plus the pair count minus the single count. Theorem exact_step shows
that the two remaining strict inequalities together are necessary as well
as sufficient. Neither estimate is asserted unconditionally.
-/

namespace OMA.R_OeisA233549_conjecture_2_R1_H2_R1_H2_R2
open Finset

/-- Even arguments, with the general quadratic upper bound. -/
def H1 : Prop :=
  ∀ n : ℕ, 10000 < n → n%2 = 0 →
    let B := (n-1)^2/4
    let u (p : ℕ) := p.totient * (n-p).totient
    let S := (range n).filter fun p => p.Prime ∧ ((u p)^2+1).Coprime (primorial (min n (u p)))
    let hits (p : ℕ) := (Ioc n (min B (u p))).filter fun q => q.Prime ∧ q ∣ (u p)^2+1
    let pairs (p : ℕ) := ((hits p) ×ˢ (hits p)).filter fun z =>
      z.1 < z.2 ∧ (u p)^2+1 ≤ z.1*z.2*z.2
    S.Nonempty → (∑ p ∈ S, (hits p).card) < S.card + ∑ p ∈ S, (pairs p).card

/-- Odd arguments, where the upper limit of the prime sums halves. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → n%2 = 1 →
    let B := (n-1)^2/8
    let u (p : ℕ) := p.totient * (n-p).totient
    let S := (range n).filter fun p => p.Prime ∧ ((u p)^2+1).Coprime (primorial (min n (u p)))
    let hits (p : ℕ) := (Ioc n (min B (u p))).filter fun q => q.Prime ∧ q ∣ (u p)^2+1
    let pairs (p : ℕ) := ((hits p) ×ˢ (hits p)).filter fun z =>
      z.1 < z.2 ∧ (u p)^2+1 ≤ z.1*z.2*z.2
    S.Nonempty → (∑ p ∈ S, (hits p).card) < S.card + ∑ p ∈ S, (pairs p).card

/-- Any two hits force a third factor in the same interval. The
third prime may equal one of the two given primes. -/
theorem third_factor {n u q r z : ℕ} (size : u ≤ n^2) (sift : n < (u^2+1).minFac)
    (nq : n < q) (qr : q < r) (ru : r ≤ u) (eq : u^2+1 = q*r*z) :
    n < z ∧ z ≤ u ∧ z.Prime := by
  have lo : u < q*r := by
    have h := Nat.mul_le_mul (show n+1 ≤ q from nq) (show n+1 ≤ r from nq.trans qr)
    nlinarith
  have hi : q*r ≤ u^2 := by rw [sq];exact Nat.mul_le_mul (qr.le.trans ru) ru
  have zu : z ≤ u := by
    by_contra! uz
    have h := Nat.mul_le_mul (show u+1 ≤ q*r by omega) (show u+1 ≤ z by omega)
    nlinarith
  have hz : 1 < z := by
    by_contra! le
    have := Nat.mul_le_mul_left (q*r) le
    omega
  have dz : z ∣ u^2+1 := ⟨q*r,by rw [eq,mul_comm]⟩
  have hm := Nat.minFac_le_of_dvd (Nat.minFac_prime hz.ne').two_le
    ((Nat.minFac_dvd z).trans dz)
  have zn := sift.trans_le hm
  refine ⟨zn.trans_le (Nat.minFac_le (by omega)),zu,?_⟩
  by_contra np
  have sm := Nat.minFac_sq_le_self (by omega : 0 < z) np
  have low := Nat.pow_le_pow_left (show n+1 ≤ z.minFac from zn) 2
  nlinarith

/-- One inequality tests whether the second hit is maximal. -/
theorem largest_iff {n u q r : ℕ} (size : u ≤ n^2) (sift : min n u < (u^2+1).minFac)
    (nq : n < q) (qr : q < r) (ru : r ≤ u)
    (hq : q.Prime) (hr : r.Prime) (dq : q ∣ u^2+1) (dr : r ∣ u^2+1) :
    u^2+1 ≤ q*r*r ↔
      ∀ t : ℕ, n < t → t ≤ u → t.Prime → t ∣ u^2+1 → t ≤ r := by
  have nu := (nq.trans qr).trans_le ru
  rw [min_eq_left nu.le] at sift
  obtain ⟨z,eq⟩ := ((Nat.coprime_primes hq hr).mpr qr.ne).mul_dvd_of_dvd_of_dvd dq dr
  obtain ⟨zn,zu,zp⟩ := third_factor size sift nq qr ru eq
  have pos := Nat.mul_pos hq.pos hr.pos
  constructor
  · intro keep t _ tu ht dt
    by_contra! rt
    rw [eq] at dt
    have nz : ¬t ∣ q*r := by
      rw [ht.dvd_mul,Nat.prime_dvd_prime_iff_eq ht hq,Nat.prime_dvd_prime_iff_eq ht hr]
      omega
    have dz := (ht.dvd_mul.mp dt).resolve_left nz
    have tz := (Nat.prime_dvd_prime_iff_eq ht zp).mp dz
    have hh := Nat.le_of_mul_le_mul_left (eq.symm.trans_le keep) pos
    omega
  · intro last
    rw [eq]
    exact Nat.mul_le_mul_left _ (last z zn zu zp ⟨q*r,by rw [eq,mul_comm]⟩)

theorem one_entry {n u B : ℕ} (hu : 0 < u) (size : u ≤ n^2) (cut : u ≤ B)
    (sift : min n u < (u^2+1).minFac) :
    let hits := (Ioc n (min B u)).filter fun q => q.Prime ∧ q ∣ u^2+1
    let pairs := (hits ×ˢ hits).filter fun z =>
      z.1 < z.2 ∧ u^2+1 ≤ z.1*z.2*z.2
    hits.card + (if Nat.Prime (u^2+1) then 1 else 0) = 1 + pairs.card := by
  intro hits pairs
  have mem (q : ℕ) : q ∈ hits ↔ (n < q ∧ q ≤ u) ∧ q.Prime ∧ q ∣ u^2+1 := by
    simp only [hits,mem_filter,mem_Ioc,min_eq_right cut]
  by_cases ne : hits.Nonempty
  · let m := hits.max' ne
    have mm : m ∈ hits := hits.max'_mem ne
    obtain ⟨⟨_,mu⟩,mp,md⟩ := (mem m).mp mm
    have np : ¬Nat.Prime (u^2+1) := by
      intro pr
      have e := (Nat.prime_dvd_prime_iff_eq mp pr).mp md
      nlinarith
    have last (q : ℕ) (hq : q ∈ hits) : q ≤ m := hits.le_max' q hq
    have pair (q r : ℕ) (hq : q ∈ hits) (hr : r ∈ hits) (qr : q < r) :
        u^2+1 ≤ q*r*r ↔ r = m := by
      obtain ⟨⟨nq,_⟩,qp,dq⟩ := (mem q).mp hq
      obtain ⟨⟨_,ru⟩,rp,dr⟩ := (mem r).mp hr
      rw [largest_iff size sift nq qr ru qp rp dq dr]
      constructor
      · intro h
        exact le_antisymm (last r hr) (h m ((mem m).mp mm).1.1 mu mp md)
      · rintro rfl t nt tu pt dt
        exact last t ((mem t).mpr ⟨⟨nt,tu⟩,pt,dt⟩)
    have ec : pairs.card = (hits.erase m).card := by
      refine card_bij' (fun z _ => z.1) (fun q _ => (q,m)) ?_ ?_ ?_ ?_
      · rintro ⟨q,r⟩ h
        obtain ⟨h,lt,k⟩ := mem_filter.mp h
        obtain ⟨a,b⟩ := mem_product.mp h
        have eq := (pair q r a b lt).mp k
        exact mem_erase.mpr ⟨(show q ≠ m from fun e => (show q < r from lt).ne (e.trans eq.symm)),a⟩
      · intro q h
        obtain ⟨qm,a⟩ := mem_erase.mp h
        have lt := lt_of_le_of_ne (last q a) qm
        exact mem_filter.mpr ⟨mem_product.mpr ⟨a,mm⟩,lt,(pair q m a mm lt).mpr rfl⟩
      · rintro ⟨q,r⟩ h
        obtain ⟨h,lt,k⟩ := mem_filter.mp h
        obtain ⟨a,b⟩ := mem_product.mp h
        exact Prod.ext rfl ((pair q r a b lt).mp k).symm
      · intro q _; rfl
    rw [if_neg np,ec]
    have := card_erase_add_one mm
    omega
  · have empty := not_nonempty_iff_eq_empty.mp ne
    have pr : Nat.Prime (u^2+1) := by
      by_contra np
      have pos : 1 < u^2+1 := by nlinarith
      have le : (u^2+1).minFac ≤ u := by
        have b := Nat.minFac_sq_le_self (by omega : 0 < u^2+1) np
        by_contra! lt
        nlinarith
      exact ne ⟨_,(mem _).mpr ⟨⟨by omega,le⟩,Nat.minFac_prime pos.ne',Nat.minFac_dvd _⟩⟩
    simp [pairs,empty,pr]

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/373726 (survivor, @kumagi)
theorem survivor {n : ℕ} (hn : 1 < n) (y : ℕ) :
    n.Coprime (primorial y) ↔ y < n.minFac := by
  rw [Nat.coprime_iff_gcd_eq_one]
  constructor
  · intro h
    by_contra! le
    have hp := Nat.minFac_prime hn.ne'
    have dv := Nat.dvd_gcd (Nat.minFac_dvd n) (hp.dvd_primorial_iff.mpr le)
    rw [h] at dv
    exact hp.ne_one (Nat.eq_one_of_dvd_one dv)
  · intro h
    by_contra ne
    have hp := Nat.minFac_prime ne
    have dv := Nat.minFac_dvd (n.gcd (primorial y))
    have lo := Nat.minFac_le_of_dvd hp.two_le (dv.trans (Nat.gcd_dvd_left _ _))
    have hi := hp.dvd_primorial_iff.mp (dv.trans (Nat.gcd_dvd_right _ _))
    omega

theorem half_totient (q : ℕ) (even : 2 ∣ q) : 2*q.totient ≤ q := by
  induction q using Nat.strong_induction_on with
  | h q ih =>
    obtain ⟨t,rfl⟩ := even
    by_cases ht : t = 0
    · simp [ht]
    by_cases dv : 2 ∣ t
    · rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two dv]
      have := ih t (by omega) dv
      omega
    · rw [Nat.totient_mul_of_prime_of_not_dvd Nat.prime_two dv]
      have := Nat.totient_le t
      omega

theorem root_bound {n p : ℕ} (hn : 10000 < n) (pn : p < n) (hp : p.Prime) :
    p.totient*(n-p).totient ≤ (n-1)^2/4 ∧
    (n%2 = 1 → p.totient*(n-p).totient ≤ (n-1)^2/8) := by
  rw [Nat.totient_prime hp]
  have pp := hp.two_le
  have sq : 4*(p-1)*(n-p) ≤ (n-1)^2 := by
    have e : n-1 = (p-1)+(n-p) := by omega
    rw [e]
    generalize p-1 = a, n-p = b
    zify
    nlinarith [sq_nonneg ((a:ℤ)-b)]
  constructor
  · have := Nat.mul_le_mul_left (p-1) (Nat.totient_le (n-p))
    rw [mul_assoc] at sq
    omega
  · intro odd
    by_cases h : p = 2
    · subst p
      have le := Nat.totient_le (n-2)
      have b : 8*(n-2) ≤ (n-1)^2 := by
        rw [pow_two]
        exact Nat.mul_le_mul (by omega) (by omega)
      norm_num
      omega
    obtain ⟨i,hi⟩ := hp.odd_of_ne_two h
    have := Nat.mul_le_mul_left (p-1) (half_totient (q:=n-p) (by omega))
    have e : (p-1)*(2*(n-p).totient) = 2*((p-1)*(n-p).totient) := by ring
    rw [mul_assoc] at sq
    omega

/-- The surplus counts exactly the prime entries in the entire row. -/
theorem row_count (n B : ℕ)
    (cut : ∀ p < n, p.Prime → p.totient*(n-p).totient ≤ B) :
    let u (p : ℕ) := p.totient * (n-p).totient
    let S := (range n).filter fun p => p.Prime ∧ ((u p)^2+1).Coprime (primorial (min n (u p)))
    let hits (p : ℕ) := (Ioc n (min B (u p))).filter fun q => q.Prime ∧ q ∣ (u p)^2+1
    let pairs (p : ℕ) := ((hits p) ×ˢ (hits p)).filter fun z =>
      z.1 < z.2 ∧ (u p)^2+1 ≤ z.1*z.2*z.2
    (∑ p ∈ S, (hits p).card) +
      ((range n).filter fun p => p.Prime ∧ Nat.Prime ((u p)^2+1)).card =
      S.card + ∑ p ∈ S, (pairs p).card := by
  intro u S hits pairs
  have eq : ((range n).filter fun p => p.Prime ∧ Nat.Prime ((u p)^2+1)) =
      S.filter fun p => Nat.Prime ((u p)^2+1) := by
    ext p
    simp only [S,mem_filter]
    constructor
    · rintro ⟨pn,pp,hp⟩
      have small : min n (u p) ≤ u p := min_le_right _ _
      refine ⟨⟨pn,pp,?_⟩,hp⟩
      rw [survivor hp.one_lt,hp.minFac_eq]
      nlinarith
    · rintro ⟨⟨pn,pp,_⟩,hp⟩
      exact ⟨pn,pp,hp⟩
  rw [eq]
  have h : ∀ p ∈ S, (hits p).card + (if Nat.Prime ((u p)^2+1) then 1 else 0) =
      1 + (pairs p).card := by
    intro p hp
    obtain ⟨pn,pp,s⟩ := mem_filter.mp hp
    rw [mem_range] at pn
    have pos : 0 < u p := Nat.mul_pos (Nat.totient_pos.mpr pp.pos)
      (Nat.totient_pos.mpr (Nat.sub_pos_of_lt pn))
    have size : u p ≤ n^2 := by
      rw [pow_two]
      exact Nat.mul_le_mul ((Nat.totient_le p).trans pn.le)
        ((Nat.totient_le (n-p)).trans (Nat.sub_le _ _))
    exact one_entry pos size (cut p pn pp) ((survivor (show 1 < (u p)^2+1 by nlinarith) _).mp s)
  have tot := sum_congr rfl h
  rw [sum_add_distrib,sum_add_distrib,sum_boole,sum_const,smul_eq_mul,mul_one] at tot
  exact tot

theorem criterion (n B : ℕ)
    (cut : ∀ p < n, p.Prime → p.totient*(n-p).totient ≤ B) :
    (let u (p : ℕ) := p.totient * (n-p).totient
    let S := (range n).filter fun p => p.Prime ∧ ((u p)^2+1).Coprime (primorial (min n (u p)))
    let hits (p : ℕ) := (Ioc n (min B (u p))).filter fun q => q.Prime ∧ q ∣ (u p)^2+1
    let pairs (p : ℕ) := ((hits p) ×ˢ (hits p)).filter fun z =>
      z.1 < z.2 ∧ (u p)^2+1 ≤ z.1*z.2*z.2
    S.Nonempty → (∑ p ∈ S, (hits p).card) < S.card + ∑ p ∈ S, (pairs p).card) ↔
    ((∃ p < n, p.Prime ∧ min n (p.totient*(n-p).totient) <
      ((p.totient*(n-p).totient)^2+1).minFac) →
      ∃ p < n, p.Prime ∧ Nat.Prime ((p.totient*(n-p).totient)^2+1)) := by
  have identity := row_count n B cut
  dsimp only at identity ⊢
  rw [← identity,Nat.lt_add_right_iff_pos,card_pos]
  simp only [Finset.Nonempty,mem_filter,mem_range]
  apply iff_of_eq
  congr 1
  apply propext
  apply exists_congr
  intro p
  apply and_congr_right
  intro pn
  apply and_congr_right
  intro hp
  have pos := Nat.mul_pos (Nat.totient_pos.mpr hp.pos)
    (Nat.totient_pos.mpr (Nat.sub_pos_of_lt pn))
  exact survivor (by nlinarith) _

theorem main : H1 → H2 → OMA.R_OeisA233549_conjecture_2_R1_H2_R1.H2 := by
  intro even odd n r hn nr _ _ _ hc
  change ∀ a < n, a.Prime → ∃ d ≤ r, d.Prime ∧ d ≤ a.totient*(n-a).totient ∧
    d ∣ (a.totient*(n-a).totient)^2+1 at hc
  change ∀ p < n, p.Prime → ∃ d ≤ r-1, d.Prime ∧ d ≤ p.totient*(n-p).totient ∧
    d ∣ (p.totient*(n-p).totient)^2+1
  intro p pn hp
  let u := p.totient*(n-p).totient
  have pos : 0 < u := Nat.mul_pos (Nat.totient_pos.mpr hp.pos)
    (Nat.totient_pos.mpr (Nat.sub_pos_of_lt pn))
  have ispr := Nat.minFac_prime (show u^2+1 ≠ 1 by nlinarith)
  by_cases low : (u^2+1).minFac ≤ min n u
  · exact ⟨_,by omega,ispr,le_min_iff.mp low |>.2,Nat.minFac_dvd _⟩
  have select : (∃ p < n, p.Prime ∧ min n (p.totient*(n-p).totient) <
      ((p.totient*(n-p).totient)^2+1).minFac) →
      ∃ p < n, p.Prime ∧ Nat.Prime ((p.totient*(n-p).totient)^2+1) := by
    by_cases e : n%2 = 0
    · exact (criterion n ((n-1)^2/4) (fun p pn hp => (root_bound hn pn hp).1)).mp (even n hn e)
    · have o : n%2 = 1 := by omega
      exact (criterion n ((n-1)^2/8) (fun p pn hp => (root_bound hn pn hp).2 o)).mp (odd n hn o)
  obtain ⟨a,an,ap,pr⟩ := select ⟨p,pn,hp,lt_of_not_ge low⟩
  obtain ⟨d,_,dp,du,dv⟩ := hc a an ap
  have eq := (Nat.prime_dvd_prime_iff_eq dp pr).mp dv
  exfalso
  nlinarith

/-- Conversely, the descent step implies both incidence estimates. -/
theorem exact_step : OMA.R_OeisA233549_conjecture_2_R1_H2_R1.H2 ↔ H1 ∧ H2 := by
  refine ⟨?_,fun ⟨h₁,h₂⟩ => main h₁ h₂⟩
  intro descend
  suffices row : ∀ n : ℕ, 10000 < n → (∃ p < n, p.Prime ∧ min n (p.totient*(n-p).totient) <
      ((p.totient*(n-p).totient)^2+1).minFac) →
      ∃ p < n, p.Prime ∧ Nat.Prime ((p.totient*(n-p).totient)^2+1) by
    constructor
    · intro n hn _
      exact (criterion n _ (fun p pn hp => (root_bound hn pn hp).1)).mpr (row n hn)
    · intro n hn o
      exact (criterion n _ (fun p pn hp => (root_bound hn pn hp).2 o)).mpr (row n hn)
  rintro n hn ⟨a,an,ap,good⟩
  by_contra fail
  let u (p : ℕ) := p.totient * (n-p).totient
  let f (p : ℕ) := ((u p)^2+1).minFac
  let S := (range n).filter Nat.Prime
  have least (p : ℕ) (hp : p ∈ S) :
      (f p).Prime ∧ f p ≤ u p ∧ f p ∣ (u p)^2+1 := by
    obtain ⟨i,pr⟩ := mem_filter.mp hp
    rw [mem_range] at i
    have pos : 0 < u p := Nat.mul_pos (Nat.totient_pos.mpr pr.pos)
      (Nat.totient_pos.mpr (Nat.sub_pos_of_lt i))
    have np : ¬Nat.Prime ((u p)^2+1) := fun h => fail ⟨p,i,pr,h⟩
    refine ⟨Nat.minFac_prime (by nlinarith),?_,Nat.minFac_dvd _⟩
    unfold f
    have le := Nat.minFac_sq_le_self (by omega : 0 < (u p)^2+1) np
    by_contra! lt
    nlinarith
  have ha : a ∈ S := mem_filter.mpr ⟨mem_range.mpr an,ap⟩
  obtain ⟨b,hb,top⟩ := exists_max_image S f ⟨a,ha⟩
  obtain ⟨rp,rb,rd⟩ := least b hb
  have nr : n < f b := by
    have le := (least a ha).2.1
    have ab := top a ha
    change min n (u a) < f a at good
    omega
  have small : f b ≤ n^2 := by
    have bn := mem_range.mp (mem_filter.mp hb).1
    rw [pow_two]
    exact rb.trans (Nat.mul_le_mul ((Nat.totient_le b).trans bn.le)
      ((Nat.totient_le (n-b)).trans (Nat.sub_le _ _)))
  -- Adapted from @Alewawa, obstruction_mod_four in the parent reduction.
  have mod4 : f b % 4 = 1 := by
    let _ : Fact (f b).Prime := ⟨rp⟩
    have hz : (u b : ZMod (f b))^2+1 = 0 := by
      rw [← Nat.cast_pow, ← Nat.cast_one, ← Nat.cast_add,ZMod.natCast_eq_zero_iff]
      exact rd
    have := ZMod.mod_four_ne_three_of_sq_eq_neg_one (eq_neg_of_add_eq_zero_left hz)
    obtain ⟨k,hk⟩ := rp.odd_of_ne_two (by omega)
    omega
  have cover := descend n (f b) hn nr small rp mod4
  change (∀ p < n, p.Prime → ∃ d ≤ f b, d.Prime ∧ d ≤ u p ∧ d ∣ (u p)^2+1) →
    ∀ p < n, p.Prime → ∃ d ≤ f b-1, d.Prime ∧ d ≤ u p ∧ d ∣ (u p)^2+1 at cover
  obtain ⟨bn,bp⟩ := mem_filter.mp hb
  obtain ⟨d,lt,pr,_,dv⟩ := cover (fun p pn pp =>
    let h : p ∈ S := mem_filter.mpr ⟨mem_range.mpr pn,pp⟩
    ⟨f p,top p h,least p h⟩) b (mem_range.mp bn) bp
  have le : f b ≤ d := Nat.minFac_le_of_dvd pr.two_le dv
  omega

end OMA.R_OeisA233549_conjecture_2_R1_H2_R1_H2_R2
